"""Completion-only LoRA SFT on locally verified, train-split Verus examples."""

import argparse
import json
import math
from pathlib import Path
import random
import time

import torch
from peft import LoraConfig, get_peft_model
from transformers import AutoModelForCausalLM, AutoTokenizer, set_seed

from godel import digest, messages, provenance, read_jsonl, save_json


def encode(tokenizer, row, max_tokens):
    prefix = tokenizer.apply_chat_template(messages(row["input"]), tokenize=True,
                                           add_generation_prompt=True)
    # Match the exact inference prefix, not a differently rendered full chat.
    answer = tokenizer(row["output"], add_special_tokens=False)["input_ids"] + [tokenizer.eos_token_id]
    if len(prefix) + len(answer) > max_tokens:
        raise ValueError(f"Training sample exceeds context; do not truncate proofs: {row['id']}")
    return prefix + answer, [-100] * len(prefix) + answer


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--config", default="experiment.json")
    parser.add_argument("--train", default="runs/curation-audited/train.jsonl")
    parser.add_argument("--out", default="models/lora-audited")
    args = parser.parse_args()
    config = json.loads(Path(args.config).read_text())
    out = Path(args.out)
    if out.exists():
        raise ValueError(f"Refusing to overwrite checkpoint: {out}")
    rows = read_jsonl(args.train)
    if not rows or any(row["split"] != "train" for row in rows):
        raise ValueError("SFT requires nonempty train-only verified examples")
    set_seed(config["seed"])
    device = "mps" if torch.backends.mps.is_available() else ("cuda" if torch.cuda.is_available() else "cpu")
    dtype = torch.float32 if device == "cpu" else torch.float16
    tokenizer = AutoTokenizer.from_pretrained(config["base_model"], local_files_only=True)
    encoded = [encode(tokenizer, row, config["train_max_tokens"]) for row in rows]
    model = AutoModelForCausalLM.from_pretrained(
        config["base_model"], local_files_only=True, torch_dtype=dtype,
        attn_implementation="sdpa",
    )
    model.config.use_cache = False
    model = get_peft_model(model, LoraConfig(
        r=config["lora_rank"], lora_alpha=config["lora_alpha"],
        target_modules=["q_proj", "v_proj"], lora_dropout=0.05,
        bias="none", task_type="CAUSAL_LM",
    ))
    model.enable_input_require_grads()
    model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
    model.to(device)
    model.train()
    parameters = [parameter for parameter in model.parameters() if parameter.requires_grad]
    optimizer = torch.optim.AdamW(parameters, lr=config["learning_rate"])
    started = time.monotonic()
    losses, step = [], 0
    total_steps = min(config["max_steps"], len(rows) * config["epochs"])
    if total_steps < 1:
        raise ValueError("Training budget must contain at least one step")
    out.mkdir(parents=True)
    metadata = {"config": config, "device": device, "dtype": str(dtype),
                "dataset_sha256": digest(Path(args.train).read_text()),
                "example_ids": [r["id"] for r in rows],
                "trainable_parameters": sum(p.numel() for p in parameters),
                "total_parameters": sum(p.numel() for p in model.parameters()),
                "provenance": provenance(config)}
    save_json(out / "training.json", metadata)
    for epoch in range(config["epochs"]):
        order = list(range(len(encoded)))
        random.Random(config["seed"] + epoch).shuffle(order)
        for index in order:
            ids, labels = encoded[index]
            optimizer.zero_grad(set_to_none=True)
            inputs = torch.tensor([ids], device=device)
            targets = torch.tensor([labels], device=device)
            loss = model(input_ids=inputs, labels=targets).loss
            value = loss.item()
            if not math.isfinite(value):
                raise RuntimeError(f"Non-finite training loss at step {step}: {value}")
            loss.backward()
            norm = torch.nn.utils.clip_grad_norm_(parameters, 1.0, error_if_nonfinite=True)
            optimizer.step()
            step += 1
            record = {"step": step, "epoch": epoch, "id": rows[index]["id"],
                      "loss": value, "grad_norm": norm.item(),
                      "tokens": len(ids), "seconds": time.monotonic() - started}
            losses.append(record)
            with (out / "loss.jsonl").open("a") as stream:
                stream.write(json.dumps(record) + "\n")
            print(json.dumps(record), flush=True)
            if step >= total_steps:
                break
        # Retain one durable adapter after every epoch; no pretend-success on interruption.
        model.save_pretrained(out)
        tokenizer.save_pretrained(out)
        if step >= total_steps:
            break
    metadata.update(steps=step, seconds=time.monotonic() - started,
                    initial_loss=losses[0]["loss"], final_loss=losses[-1]["loss"],
                    status="completed")
    save_json(out / "training.json", metadata)
    merged = model.merge_and_unload()
    merged.config.use_cache = True
    merged.save_pretrained(out / "merged", safe_serialization=True)
    tokenizer.save_pretrained(out / "merged")


if __name__ == "__main__":
    main()
