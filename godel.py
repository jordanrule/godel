"""Local proof synthesis experiment; inference never loads held-out answers."""

import argparse
from collections import Counter, defaultdict
import csv
import difflib
import hashlib
import json
from pathlib import Path
import random
import re
import subprocess
import time
import urllib.error
import urllib.request

SYSTEM = (
    "You synthesize formally verified Rust/Verus proof IR. Return ONLY the complete "
    "Verus source file, without Markdown or explanations. Preserve all executable "
    "code, function signatures, requires, ensures, spec definitions, and existing "
    "trusted boundaries. Add loop invariants and genuine proof steps. Never add "
    "assume, admit, axioms, external_body, unsafe code, or verification bypasses."
)


def read_jsonl(path):
    with open(path) as stream:
        return [json.loads(line) for line in stream if line.strip()]


def write_jsonl(path, rows):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w") as stream:
        for row in rows:
            stream.write(json.dumps(row, ensure_ascii=True) + "\n")


def save_json(path, value):
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps(value, indent=2) + "\n")


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def file_digest(path):
    with open(path, "rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def normalized(code):
    # Group exact token-like duplicates, not just duplicate filenames.
    return re.sub(r"\s+", "", re.sub(r"//[^\n]*|/\*.*?\*/", "", code, flags=re.S))


def command(args, timeout=60):
    started = time.monotonic()
    try:
        proc = subprocess.run(args, capture_output=True, text=True, timeout=timeout)
        return {"returncode": proc.returncode, "stdout": proc.stdout,
                "stderr": proc.stderr, "seconds": time.monotonic() - started}
    except subprocess.TimeoutExpired as exc:
        def text(value):
            return value.decode(errors="replace") if isinstance(value, bytes) else (value or "")
        return {"returncode": None, "stdout": text(exc.stdout),
                "stderr": text(exc.stderr), "seconds": time.monotonic() - started,
                "timeout": True}


def messages(source, feedback=None):
    user = "Complete the missing Verus proof annotations in this file:\n" + source
    if feedback:
        user += "\nPrevious candidate and verifier feedback (repair without changing the task):\n" + feedback
    return [{"role": "system", "content": SYSTEM}, {"role": "user", "content": user}]


def guard(original, candidate, lynette, timeout):
    before, after = Path(original).read_text(), Path(candidate).read_text()
    # A conservative supplement to Lynette: never allow newly introduced trusted
    # constructs, macros, or attributes even inside proof bodies it may ignore.
    risky = re.compile(
        r"\b(?:assume|admit|axiom|external_body|external|unsafe|proof_from_false|"
        r"assume_specification|cfg|include|include_str|include_bytes|unimplemented|"
        r"todo|panic|exec_allows_no_decreases_clause)\b"
    )
    added = [line[1:] for line in difflib.ndiff(before.splitlines(), after.splitlines())
             if line.startswith("+ ")]
    if any(risky.search(line) for line in added):
        return {"status": "rejected", "stderr": "New trusted construct or bypass in added lines"}
    for pattern in (r"#\s*\[[^\]]*\]", r"\b\w+\s*!"):
        old = Counter(re.findall(pattern, before))
        new = Counter(re.findall(pattern, after))
        if new - old:
            return {"status": "rejected", "stderr": "New attribute or macro (conservative guard)"}
    result = command([lynette, "additions", str(original), str(candidate)], timeout)
    result["status"] = "accepted" if result["returncode"] == 0 else "rejected"
    return result


def verifier_config(config, row):
    suite = row["suite"].removesuffix("-no-lemma")
    settings = config["verifiers"][suite]
    args = list(settings["args"])
    if row["category"] == "ST":
        if not config["storage_args"]:
            return None
        args += config["storage_args"]
    return [settings["binary"], *args]


def verify(config, row, path):
    args = verifier_config(config, row)
    if args is None:
        return {"status": "environment_error", "stderr": "Storage dependency flags not configured"}
    result = command([*args, str(path)], config["verify_timeout"])
    output = result["stdout"] + result["stderr"]
    summary = re.search(r"verification results::\s*(\d+) verified,\s*(\d+) errors", output)
    if summary is None:
        summary = re.search(r"verification results::\s*verified:\s*(\d+)\s+errors:\s*(\d+)", output)
    result["verified"] = int(summary[1]) if summary else 0
    result["errors"] = int(summary[2]) if summary else None
    if result.get("timeout"):
        result["status"] = "timeout"
    elif result["returncode"] == 0 and summary and int(summary[1]) > 0 and int(summary[2]) == 0:
        result["status"] = "verified"
    else:
        result["status"] = "failed"
    return result


def provenance(config):
    repos = ["llama.cpp", "verus", "verus-proof-synthesis"]
    revisions = {repo: command(["git", "-C", repo, "rev-parse", "HEAD"])["stdout"].strip()
                 for repo in repos}
    versions = {}
    for suite, settings in config["verifiers"].items():
        result = command([settings["binary"], "--version"])
        if result["returncode"] != 0:
            raise RuntimeError(f"Verifier unavailable: {result}")
        version = (result["stdout"] + result["stderr"]).strip()
        versions[suite] = {"version": version, "expected_commit": settings["expected_commit"],
                           "matches_paper_pin": settings["expected_commit"][:7] in version,
                           "binary_sha256": file_digest(settings["binary"])}
        z3 = Path(settings["binary"]).resolve().parent / "z3"
        if z3.exists():
            z3_result = command([str(z3), "--version"])
            if z3_result["returncode"] != 0:
                raise RuntimeError(f"Z3 unavailable: {z3_result}")
            versions[suite].update(z3_version=z3_result["stdout"].strip(), z3_sha256=file_digest(z3))
    import platform
    return {"config": config, "repositories": revisions, "verifiers": versions,
            "proof_guard_sha256": file_digest(config["lynette"]),
            "application_sha256": {
                path: file_digest(path) for path in
                ("godel.py", "train.py", "proof-guard/src/main.rs", "proof-guard/Cargo.lock", "requirements.lock")
            },
            "platform": platform.platform(), "python": platform.python_version()}


def prepare(config, directory):
    directory = Path(directory)
    if directory.exists():
        raise ValueError(f"Refusing to overwrite dataset: {directory}")
    directory.mkdir(parents=True)
    rows = []
    for suite, filename in (("Verus-Bench", "tasks.jsonl"),
                            ("VeruSAGE-Bench", "tasks.jsonl"),
                            ("VeruSAGE-Bench-no-lemma", "tasks-no-lemma.jsonl")):
        parent = suite.removesuffix("-no-lemma")
        path = Path(config["benchmark_root"]) / parent / filename
        for task in read_jsonl(path):
            rows.append({"id": suite + "/" + task["task_id"], "suite": suite,
                         "task_id": task["task_id"],
                         "category": task.get("source", task.get("project")),
                         "input": task["task"], "output": task.get("ground_truth")})
    # Union normalized input/answer duplicates and all tasks from the same
    # systems project: reference files can contain other tasks' completed lemmas.
    parents = list(range(len(rows)))

    def find(i):
        while parents[i] != i:
            parents[i] = parents[parents[i]]
            i = parents[i]
        return i

    seen = {}
    for i, row in enumerate(rows):
        keys = [("code", digest(normalized(row["input"])))]
        if row["output"]:
            keys.append(("code", digest(normalized(row["output"]))))
        if row["suite"].startswith("VeruSAGE"):
            keys.append(("project", row["category"]))
        for key in keys:
            if key in seen:
                parents[find(i)] = find(seen[key])
            seen[key] = i
    groups = defaultdict(list)
    for i, row in enumerate(rows):
        groups[find(i)].append(row)
    systems_groups = sorted(
        [(root, members) for root, members in groups.items()
         if any(row["suite"].startswith("VeruSAGE") for row in members)],
        key=lambda item: sorted(row["id"] for row in item[1])[0],
    )
    random.Random(config["seed"]).shuffle(systems_groups)
    project_splits = {}
    for i, (root, members) in enumerate(systems_groups):
        split = "train" if i < 6 else ("validation" if i == 6 else "test")
        project_splits[root] = split
    for root, members in groups.items():
        group = digest("|".join(sorted(row["id"] for row in members)))
        bucket = int(digest(str(config["seed"]) + group)[:8], 16) % 100
        split = project_splits.get(root, "train" if bucket < 70 else ("validation" if bucket < 85 else "test"))
        for row in members:
            row.update(group=group, split=split)
    write_jsonl(directory / "inventory.jsonl", rows)
    write_jsonl(directory / "train-raw.jsonl",
                [row for row in rows if row["split"] == "train" and row["output"]])
    write_jsonl(directory / "heldout.jsonl",
                [{k: v for k, v in row.items() if k != "output"}
                 for row in rows if row["split"] != "train"])
    save_json(directory / "manifest.json", {
        "seed": config["seed"], "counts": dict(Counter((r["suite"] + "/" + r["split"]) for r in rows)),
        "corpus_sha256": digest(Path(directory / "inventory.jsonl").read_text()),
        "split_policy": "70/15/15 algorithm hash; 6/1/2 seeded systems project split; normalized duplicate union",
        "limitations": "Exact normalized dedup is not semantic dedup; pretrained benchmark contamination unknown."
    })
    print((directory / "manifest.json").read_text())


def eligible(config, row, tokenizer, training=False):
    prompt = tokenizer.apply_chat_template(messages(row["input"]), tokenize=True,
                                           add_generation_prompt=True)
    if training:
        completion = tokenizer(row["output"], add_special_tokens=False)["input_ids"]
        return len(prompt) + len(completion) + 1 <= config["train_max_tokens"]
    return len(prompt) + config["max_new_tokens"] + 32 <= config["context_tokens"]


def balanced_order(rows, training=False):
    groups = defaultdict(list)
    for row in rows:
        groups[(row["suite"], row["category"])].append(row)
    for members in groups.values():
        members.sort(key=lambda row: (len(row["input"]) + (len(row["output"]) if training else 0), row["id"]))
    ordered = []
    for index in range(max((len(members) for members in groups.values()), default=0)):
        for key in sorted(groups):
            if index < len(groups[key]):
                ordered.append(groups[key][index])
    return ordered


def curate(config, directory, out):
    from transformers import AutoTokenizer
    tokenizer = AutoTokenizer.from_pretrained(config["base_model"], local_files_only=True)
    rows = read_jsonl(Path(directory) / "train-raw.jsonl")
    rows = balanced_order(rows, training=True)
    selected, audit = [], []
    out = Path(out)
    if out.exists():
        raise ValueError(f"Refusing to overwrite curation: {out}")
    out.mkdir(parents=True)
    save_json(out / "provenance.json", provenance(config))
    for i, row in enumerate(rows):
        if len(selected) >= config["train_examples"]:
            break
        record = {"id": row["id"]}
        if not eligible(config, row, tokenizer, training=True):
            record["status"] = "context_excluded"
        else:
            original, answer = out / f"{i}-input.rs", out / f"{i}-answer.rs"
            original.write_text(row["input"])
            answer.write_text(row["output"])
            safety = guard(original, answer, config["lynette"], config["verify_timeout"])
            result = verify(config, row, answer)
            input_result = verify(config, row, original)
            record.update(safety=safety, verification=result, input_verification=input_result)
            if (safety["status"] == "accepted" and result["status"] == "verified"
                    and input_result["status"] not in ("verified", "environment_error", "timeout")):
                selected.append(row)
                record["status"] = "accepted"
            else:
                record["status"] = "rejected"
        audit.append(record)
        print(row["id"], record["status"], flush=True)
    write_jsonl(out / "train.jsonl", selected)
    write_jsonl(out / "audit.jsonl", audit)
    if not selected:
        raise RuntimeError("No verified, specification-preserving training examples; see audit.jsonl")


def select(config, directory, out, split, full):
    from transformers import AutoTokenizer
    tokenizer = AutoTokenizer.from_pretrained(config["base_model"], local_files_only=True)
    inventory = read_jsonl(Path(directory) / "inventory.jsonl")
    selected, audit = [], []
    out = Path(out)
    if out.exists():
        raise ValueError(f"Refusing to overwrite selection: {out}")
    out.mkdir(parents=True)
    suites = sorted({row["suite"] for row in inventory})
    for suite in suites:
        candidates = [r for r in inventory if r["suite"] == suite and r["split"] == split]
        candidates = balanced_order(candidates)
        count = 0
        limit = config["validation_examples"] if split == "validation" else config["test_examples_per_suite"]
        for row in candidates:
            if not full and count >= limit:
                break
            count += 1
            entry = {k: v for k, v in row.items() if k != "output"}
            entry["suite_total"] = sum(r["suite"] == suite for r in inventory)
            entry["split_total"] = len(candidates)
            entry["context_eligible"] = eligible(config, row, tokenizer)
            index = len(selected)
            original = out / f"{index}-input.rs"
            original.write_text(row["input"])
            input_check = verify(config, row, original)
            if row["output"]:
                reference = out / f"{index}-oracle.rs"
                reference.write_text(row["output"])
                oracle = verify(config, row, reference)
            else:
                oracle = {"status": "unavailable"}
            if oracle["status"] not in ("verified", "unavailable"):
                entry["preflight"] = "environment_error"
            elif input_check["status"] == "verified":
                entry["preflight"] = "already_verified"
            elif input_check["status"] == "environment_error":
                entry["preflight"] = "environment_error"
            elif not entry["context_eligible"]:
                entry["preflight"] = "context_excluded"
            else:
                entry["preflight"] = "ready"
            selected.append(entry)
            audit.append({"id": row["id"], "input": input_check, "oracle": oracle,
                          "preflight": entry["preflight"]})
            print(row["id"], entry["preflight"], flush=True)
    write_jsonl(out / "tasks.jsonl", selected)
    write_jsonl(out / "preflight.jsonl", audit)
    save_json(out / "provenance.json", provenance(config))


def request_json(url, payload, timeout):
    from urllib.parse import urlparse
    if urlparse(url).hostname not in ("127.0.0.1", "localhost", "::1"):
        raise ValueError("Only loopback inference is permitted; source code must remain local")
    req = urllib.request.Request(url, data=json.dumps(payload).encode() if payload is not None else None,
                                 headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as response:
        return json.load(response)


def extract_source(text):
    text = text.strip()
    if "```" in text:
        match = re.search(r"```(?:rust|verus)?\s*\n(.*?)\n```", text, re.S)
        # Accept a single unambiguous program, even if the model explains it.
        # Never select the most successful of multiple programs in one response.
        if not match or text.count("```") != 2:
            raise ValueError("Expected exactly one complete Rust/Verus source block")
        text = match[1]
    if "```" in text:
        raise ValueError("Unexpected nested Markdown")
    if "verus!" not in text and not re.search(r"\b(?:proof|spec)\s+fn\b", text):
        raise ValueError("Response does not contain Verus source")
    return text + "\n"


def evaluate(config, tasks_path, out, endpoint, label, model_file):
    from transformers import AutoTokenizer
    tokenizer = AutoTokenizer.from_pretrained(config["base_model"], local_files_only=True)
    out = Path(out)
    if out.exists():
        raise ValueError(f"Refusing to overwrite run: {out}")
    out.mkdir(parents=True)
    props = request_json(endpoint + "/props", None, config["request_timeout"])
    if Path(props["model_path"]).resolve() != Path(model_file).resolve():
        raise ValueError("The inference server is not serving the specified GGUF checkpoint")
    if props["default_generation_settings"]["n_ctx"] != config["context_tokens"]:
        raise ValueError("Server context differs from the configured experiment context")
    metadata = provenance(config)
    metadata.update(label=label, tasks_sha256=digest(Path(tasks_path).read_text()),
                    model_file=str(model_file),
                    model_sha256=file_digest(model_file), endpoint=endpoint, server_properties=props)
    tasks = read_jsonl(tasks_path)
    metadata["suite_totals"] = {r["suite"]: r["suite_total"] for r in tasks}
    metadata["splits"] = sorted({r["split"] for r in tasks})
    metadata["task_ids"] = [r["id"] for r in tasks]
    metadata["status"] = "running"
    save_json(out / "provenance.json", metadata)
    records = []
    for index, row in enumerate(tasks):
        record = {"id": row["id"], "suite": row["suite"], "category": row["category"],
                  "status": row["preflight"], "attempts": [], "solved": False}
        if row["preflight"] == "ready":
            task_dir = out / str(index)
            task_dir.mkdir()
            original = task_dir / "input.rs"
            original.write_text(row["input"])
            feedback = None
            for attempt in range(config["attempts"]):
                chat = messages(row["input"], feedback)
                prompt = tokenizer.apply_chat_template(chat, tokenize=False, add_generation_prompt=True)
                tokens = tokenizer(prompt, add_special_tokens=False)["input_ids"]
                if len(tokens) + config["max_new_tokens"] + 32 > config["context_tokens"]:
                    record["attempts"].append({"status": "repair_context_excluded"})
                    break
                payload = {"prompt": prompt, "n_predict": config["max_new_tokens"],
                           "temperature": config["temperature"],
                           "seed": config["seed"] + index * config["attempts"] + attempt,
                           "cache_prompt": False, "stop": ["<|EOT|>"]}
                started = time.monotonic()
                try:
                    response = request_json(endpoint + "/completion", payload, config["request_timeout"])
                except (urllib.error.URLError, TimeoutError) as exc:
                    record["attempts"].append({"status": "inference_error", "error": str(exc)})
                    break
                save_json(task_dir / f"{attempt}-response.json", response)
                outcome = {"seconds": time.monotonic() - started,
                           "tokens_predicted": response.get("tokens_predicted"),
                           "tokens_evaluated": response.get("tokens_evaluated")}
                try:
                    code = extract_source(response["content"])
                except ValueError as exc:
                    outcome.update(status="invalid_output", error=str(exc))
                    feedback = str(exc)
                else:
                    candidate = task_dir / f"{attempt}.rs"
                    candidate.write_text(code)
                    safety = guard(original, candidate, config["lynette"], config["verify_timeout"])
                    outcome["safety"] = safety
                    candidate_diff = "".join(difflib.unified_diff(
                        row["input"].splitlines(keepends=True), code.splitlines(keepends=True),
                        fromfile="original.rs", tofile="previous-candidate.rs", n=3,
                    ))
                    if safety["status"] != "accepted":
                        outcome["status"] = "unsafe_edit"
                        feedback = candidate_diff + "\n" + safety.get("stdout", "") + safety.get("stderr", "")
                    else:
                        result = verify(config, row, candidate)
                        outcome.update(status=result["status"], verification=result)
                        feedback = candidate_diff + "\n" + result.get("stdout", "") + result.get("stderr", "")
                    feedback = feedback[-14000:]
                record["attempts"].append(outcome)
                if outcome["status"] == "verified":
                    record["solved"] = True
                    break
            record["status"] = "solved" if record["solved"] else "unsolved"
        records.append(record)
        write_jsonl(out / "results.jsonl", records)
        print(row["id"], record["status"], flush=True)
    metadata["status"] = "completed"
    save_json(out / "provenance.json", metadata)
    report(out)


def report(out):
    out = Path(out)
    rows = read_jsonl(out / "results.jsonl")
    metadata = json.loads((out / "provenance.json").read_text())
    if metadata.get("status") != "completed" or metadata["task_ids"] != [r["id"] for r in rows]:
        raise ValueError("Cannot report an incomplete evaluation as a completed run")
    summaries = []
    for suite in sorted({r["suite"] for r in rows}):
        subset = [r for r in rows if r["suite"] == suite]
        evaluated = [r for r in subset if r["status"] in ("solved", "unsolved")]
        solved = sum(r["solved"] for r in subset)
        first = sum(bool(r["attempts"]) and r["attempts"][0]["status"] == "verified" for r in subset)
        summaries.append({
            "suite": suite, "suite_total": metadata["suite_totals"][suite],
            "selected": len(subset), "evaluated": len(evaluated),
            "evaluation_coverage": len(evaluated) / metadata["suite_totals"][suite],
            "solved": solved, "first_attempt_solved": first,
            "solve_rate_selected": solved / len(subset) if subset else None,
            "solve_rate_evaluated": solved / len(evaluated) if evaluated else None,
            "environment_errors": sum(r["status"] == "environment_error" for r in subset),
            "context_excluded": sum(r["status"] == "context_excluded" for r in subset),
            "already_verified": sum(r["status"] == "already_verified" for r in subset),
            "attempts": sum(len(r["attempts"]) for r in subset),
            "attempt_statuses": dict(Counter(a["status"] for r in subset for a in r["attempts"])),
            "generation_seconds": sum(a.get("seconds", 0) for r in subset for a in r["attempts"]),
        })
    save_json(out / "summary.json", summaries)
    with (out / "summary.csv").open("w") as stream:
        fields = [k for k in summaries[0] if k != "attempt_statuses"] if summaries else ["suite"]
        writer = csv.DictWriter(stream, fieldnames=fields, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(summaries)
    lines = [f"# {metadata['label']}", "",
             "Measured sequential repair solve rates, not independent-sampling pass@k.",
             "Skipped tasks stay in the selected denominator. This is a category-balanced, shortest-first pilot, not a full-suite score.",
             "", "| Suite | Total | Selected | Evaluated | Solved | Rate (selected) | Setup failures | Context excluded |",
             "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for s in summaries:
        lines.append(f"| {s['suite']} | {s['suite_total']} | {s['selected']} | {s['evaluated']} | {s['solved']} | "
                     f"{s['solve_rate_selected']:.1%} | {s['environment_errors']} | {s['context_excluded']} |")
    lines += ["", "Verifier provenance:", ""]
    for suite, settings in metadata["verifiers"].items():
        lines.append(f"- {suite}: `{settings['version']}`; paper pin matched: "
                     f"{settings['matches_paper_pin']}.")
    (out / "report.md").write_text("\n".join(lines) + "\n")
    print((out / "report.md").read_text())


def harvest(config, tasks_path, run_path, out):
    tasks = {r["id"]: r for r in read_jsonl(tasks_path)}
    rows = []
    for index, result in enumerate(read_jsonl(Path(run_path) / "results.jsonl")):
        row = tasks[result["id"]]
        if row["split"] != "train":
            raise ValueError("Refusing to train on held-out model outputs or feedback")
        if result["solved"]:
            attempt = next(i for i, a in enumerate(result["attempts"]) if a["status"] == "verified")
            code = (Path(run_path) / str(index) / f"{attempt}.rs").read_text()
            rows.append({**row, "output": code})
    write_jsonl(out, rows)
    print(f"Harvested {len(rows)} train-only verified samples")


def compare(base, trained, training, out):
    base, trained, out = Path(base), Path(trained), Path(out)
    if out.exists():
        raise ValueError(f"Refusing to overwrite comparison: {out}")
    base_meta = json.loads((base / "provenance.json").read_text())
    trained_meta = json.loads((trained / "provenance.json").read_text())
    for key in ("tasks_sha256", "config", "splits", "verifiers", "proof_guard_sha256", "application_sha256"):
        if base_meta[key] != trained_meta[key]:
            raise ValueError(f"Base and trained runs differ on {key}; comparison would be misleading")
    base_rows = read_jsonl(base / "results.jsonl")
    trained_rows = read_jsonl(trained / "results.jsonl")
    if [r["id"] for r in base_rows] != [r["id"] for r in trained_rows]:
        raise ValueError("Paired comparison requires the same tasks in the same order")
    for metadata, rows in ((base_meta, base_rows), (trained_meta, trained_rows)):
        if metadata.get("status") != "completed" or metadata["task_ids"] != [r["id"] for r in rows]:
            raise ValueError("Cannot publish an incomplete evaluation")
    if any(len(rows) != sum(s["selected"] for s in json.loads((run / "summary.json").read_text()))
           for rows, run in ((base_rows, base), (trained_rows, trained))):
        raise ValueError("Incomplete run or stale summary")
    training_meta = json.loads(Path(training).read_text())
    if training_meta.get("status") != "completed":
        raise ValueError("Cannot publish an incomplete training run as completed")
    out.mkdir(parents=True)
    payload = {"base_provenance": base_meta, "trained_provenance": trained_meta,
               "training": training_meta,
               "base": json.loads((base / "summary.json").read_text()),
               "trained": json.loads((trained / "summary.json").read_text()),
               "paired": {"both_solved": sum(a["solved"] and b["solved"] for a, b in zip(base_rows, trained_rows)),
                          "gained": sum(not a["solved"] and b["solved"] for a, b in zip(base_rows, trained_rows)),
                          "lost": sum(a["solved"] and not b["solved"] for a, b in zip(base_rows, trained_rows))}}
    save_json(out / "comparison.json", payload)
    fields = ["model", "suite", "suite_total", "selected", "evaluated", "solved",
              "first_attempt_solved", "solve_rate_selected", "solve_rate_evaluated",
              "environment_errors", "context_excluded", "already_verified"]
    with (out / "comparison.csv").open("w") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, extrasaction="ignore")
        writer.writeheader()
        for label in ("base", "trained"):
            writer.writerows(dict(model=label, **row) for row in payload[label])
    write_jsonl(out / "per-task.jsonl", [
        {"id": a["id"], "suite": a["suite"], "base": a, "trained": b}
        for a, b in zip(base_rows, trained_rows)])
    lines = ["# Local DeepSeek proof-synthesis pilot", "",
             "**This is a held-out, category-balanced, shortest-first pilot, not a reproduction of full published benchmark scores.**",
             "Sequential verifier-guided repair is measured as solve-within-budget, not independent pass@k.",
             "", "| Model | Suite | Selected / full suite | Evaluated | Solved | First attempt | Setup errors | Context excluded |",
             "|---|---|---:|---:|---:|---:|---:|---:|"]
    for label in ("base", "trained"):
        for row in payload[label]:
            lines.append(f"| {label} | {row['suite']} | {row['selected']} / {row['suite_total']} | "
                         f"{row['evaluated']} | {row['solved']} | {row['first_attempt_solved']} | "
                         f"{row['environment_errors']} | {row['context_excluded']} |")
    lines += ["", f"Paired outcomes: {payload['paired']}.",
              f"Training: {training_meta['steps']} optimizer steps on "
              f"{len(training_meta['example_ids'])} examples, {training_meta['seconds']:.1f} seconds, "
              f"device `{training_meta['device']}`.",
              "Training loss is a diagnostic, not a proof-success metric.",
              "", "Full provenance, settings, hashes, task outcomes, and error categories are in "
              "`comparison.json`, `comparison.csv`, and `per-task.jsonl`. Large models and raw "
              "candidate/Verus logs remain in the local `models/` and `runs/` directories.",
              "Only validated candidates count as solved; already-verified inputs never count as synthesis.",
              "No-lemma tasks lack reference answers; their environment preflight is weaker.",
              "Pretraining contamination is unknown; exact dedup does not rule out semantically similar algorithms."]
    (out / "report.md").write_text("\n".join(lines) + "\n")
    print((out / "report.md").read_text())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--config", default="experiment.json")
    sub = parser.add_subparsers(dest="action", required=True)
    p = sub.add_parser("prepare")
    p.add_argument("--data", default="data/local")
    p = sub.add_parser("curate")
    p.add_argument("--data", default="data/local")
    p.add_argument("--out", default="runs/curation-audited")
    p = sub.add_parser("select")
    p.add_argument("--data", default="data/local")
    p.add_argument("--out", required=True)
    p.add_argument("--split", choices=["train", "validation", "test"], default="test")
    p.add_argument("--full", action="store_true")
    p = sub.add_parser("compare")
    p.add_argument("--base", required=True)
    p.add_argument("--trained", required=True)
    p.add_argument("--training", required=True)
    p.add_argument("--out", required=True)
    p = sub.add_parser("evaluate")
    p.add_argument("--tasks", required=True)
    p.add_argument("--out", required=True)
    p.add_argument("--endpoint", default="http://127.0.0.1:8080")
    p.add_argument("--label", required=True)
    p.add_argument("--model-file", required=True)
    p = sub.add_parser("report")
    p.add_argument("--out", required=True)
    p = sub.add_parser("harvest")
    p.add_argument("--tasks", required=True)
    p.add_argument("--run", required=True)
    p.add_argument("--out", required=True)
    args = parser.parse_args()
    config = json.loads(Path(args.config).read_text())
    if config["attempts"] < 1 or config["max_new_tokens"] < 1:
        raise ValueError("Attempt and generation budgets must be positive")
    if args.action == "prepare":
        prepare(config, args.data)
    elif args.action == "curate":
        curate(config, args.data, args.out)
    elif args.action == "select":
        select(config, args.data, args.out, args.split, args.full)
    elif args.action == "evaluate":
        evaluate(config, args.tasks, args.out, args.endpoint, args.label, args.model_file)
    elif args.action == "report":
        report(args.out)
    elif args.action == "harvest":
        harvest(config, args.tasks, args.run, args.out)
    elif args.action == "compare":
        compare(args.base, args.trained, args.training, args.out)


if __name__ == "__main__":
    main()
