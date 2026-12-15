"""Reproducible comparisons with immutable run directories; tasks may run concurrently."""

from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict
import json
from pathlib import Path
import random
import shutil
import time

from .core import digest, file_digest, provenance, save_json, write_jsonl
from .engine import Exhausted, InvalidModelOutput, Limits, Session
from .inference import ContextLimit, HostedModel, InferenceError
from .knowledge import Examples, idioms
from .library import Library
from .strategies import METHODS, MODEL_FREE
from .tasks import load_selection


def load_models(config):
    """One pinned hosted client per distinct profile; roles may share a profile."""
    models, meta, clients = {}, {}, {}
    for role in ("planner", "coder"):
        path = str(Path(config["models"][role] or config["models"]["planner"]).resolve())
        if path not in clients:
            profile = json.loads(Path(path).read_text())
            clients[path] = HostedModel(profile, config["request_timeout"],
                                        config.get("inference_concurrency"))
        models[role] = clients[path]
        meta[role] = models[role].meta
    return models, meta


RUNTIME = {"role": "hosted OpenRouter inference pinned to one provider; no fallbacks, no prompt "
                   "transforms; the provider listing is recorded per model",
           "backend": "openrouter"}


def run(config, selection, out, methods):
    if not methods or len(methods) != len(set(methods)) or any(m not in METHODS for m in methods):
        raise ValueError("Select distinct supported search methods")
    limits = Limits(**config["limits"])
    workers = config.get("workers", 1)
    if type(workers) is not int or workers < 1:
        raise ValueError("workers must be a positive integer")
    if type(config["seed"]) is not int or not 0 <= config["seed"] < 2 ** 32:
        raise ValueError("seed must be an unsigned 32-bit integer")
    repeat = config.get("repeat", 0)
    if type(repeat) is not int or repeat < 0:
        raise ValueError("repeat must be a nonnegative integer")
    for key in ("verify_timeout", "request_timeout"):
        if not isinstance(config[key], (int, float)) or not 0 < config[key] < float("inf"):
            raise ValueError(f"{key} must be finite and positive")
    if any(v["args"] for v in config["verifiers"].values()):
        raise ValueError("Primary runs require unrestricted full-file verifier args: []")
    tasks, manifest = load_selection(selection)
    out = Path(out)
    if out.exists():
        raise FileExistsError(out)
    environment = provenance(config)
    library = Library(config["library"], config)
    examples, knowledge = None, {"rag": config.get("rag", {})}
    if config.get("knowledge"):
        examples = Examples(idioms(config["knowledge"]["idioms"]))
        knowledge["idioms_sha256"] = file_digest(config["knowledge"]["idioms"])
        knowledge["example_count"] = len(examples.entries)
    models, model_meta = ({}, {}) if set(methods) <= MODEL_FREE else load_models(config)
    schedule = [(method, task) for task in tasks for method in methods]
    random.Random(config["seed"]).shuffle(schedule)
    meta = {
        **environment, "schema": 1, "status": "running", "selection": manifest,
        "models": model_meta, "library": library.meta, "limits": asdict(limits),
        "methods": methods, "seed": config["seed"], "knowledge": knowledge,
        "schedule": [{"method": m, "id": t["id"]} for m, t in schedule],
        "runtime": RUNTIME,
    }
    out.mkdir(parents=True)
    for path, expected_hash in environment["application_sha256"].items():
        if file_digest(path) != expected_hash:
            raise ValueError(f"Application changed during setup: {path}")
        snapshot = out / "implementation" / path
        snapshot.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, snapshot)
    write_jsonl(out / "tasks.jsonl", tasks)
    save_json(out / "provenance.json", meta)
    meta["workers"] = workers
    save_json(out / "provenance.json", meta)

    def attempt(method, task):
        # Repeats share the frozen seed and schedule; only the per-call sampling seeds move.
        task_seed = (config["seed"] + int(digest(task["id"])[:8], 16)
                     + 1_000_003 * repeat) % (2 ** 32)
        session = Session(config, task, models, library,
                          out / method / digest(task["id"])[:16], limits, task_seed, examples)
        try:
            root = session.evaluate(task["input"])
            if session.solved:
                session.solved = None
                (session.directory / "proof.rs").unlink()
                status = "already_verified_input"
            elif not root.expandable or root.status == "syntax_failed":
                status = "invalid_input"
            else:
                METHODS[method](session, root)
                status = "solved" if session.solved else "unsolved"
                if status == "unsolved" and session.events:
                    reason = session.events[-1]["kind"]
                    if reason in ("unsupported_library_surface", "unproved_subgoal",
                                  "invalid_hierarchy", "invalid_plan", "invalid_candidate"):
                        status = reason
        except Exhausted as error:
            status = str(error)
        except InferenceError as error:
            status = "context_limit" if isinstance(error, ContextLimit) else "inference_error"
            session.event({"kind": "task_error", "error": str(error)})
        except InvalidModelOutput as error:
            status = "invalid_candidate"
            session.event({"kind": "invalid_candidate", "error": str(error)})
        row = session.summary(method, status)
        save_json(session.directory / "summary.json", row)
        return task, row

    results = []
    search_started = time.monotonic()
    try:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futures = [pool.submit(attempt, method, task) for method, task in schedule]
            for future in as_completed(futures):
                task, row = future.result()
                results.append(row)
                write_jsonl(out / "results.jsonl", results)
                print(f"{row['method']}: {task['id']}: {row['status']}", flush=True)
        meta["status"] = "completed"
    except KeyboardInterrupt:
        meta["status"] = "interrupted"
        raise
    finally:
        # Unexpected exceptions propagate naturally, but cannot leave a
        # success-shaped run that a subsequent report would accept.
        if meta["status"] == "running":
            meta["status"] = "failed"
        meta["search_elapsed_seconds"] = time.monotonic() - search_started
        save_json(out / "provenance.json", meta)
    from .reporting import report
    report([out], out / "report")
