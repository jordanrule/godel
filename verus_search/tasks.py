"""Freeze reference-free, project-family-aware distributed-systems task manifests."""

from collections import Counter
import json
from pathlib import Path
import random

from .core import command, digest, file_digest, read_jsonl, save_json, write_jsonl


FAMILIES = {"AL": "Anvil", "AC": "Anvil", "IR": "IronKV", "NO": "NodeReplication"}
TASK_KEYS = {"id", "suite", "category", "family", "group", "input", "input_sha256", "split", "exposed"}
BENCHMARK_COMMIT = "cbf9c0c6337b224fd8e5b7cb4e01ae65c0f98bc1"


def validate_tasks(rows):
    if not rows:
        raise ValueError("Empty task selection")
    seen = set()
    for row in rows:
        if not isinstance(row, dict) or set(row) != TASK_KEYS:
            raise ValueError("Task manifest must contain exactly the reference-free task schema")
        if (not all(isinstance(row[k], str) and row[k] for k in TASK_KEYS - {"exposed"})
                or row["id"] in seen or FAMILIES.get(row["category"]) != row["family"]
                or row["suite"] not in ("VeruSAGE-Bench", "VeruSAGE-Bench-no-lemma")
                or row["input_sha256"] != digest(row["input"])
                or row["split"] != "development" or row["exposed"] is not True):
            raise ValueError("Invalid/duplicate task, family, source hash, or exposure label")
        seen.add(row["id"])
    return rows


def select(benchmark_root, out, seed=20261202, per_family=None, max_chars=None):
    out = Path(out)
    if out.exists():
        raise FileExistsError(out)
    if per_family is not None and per_family <= 0:
        raise ValueError("per-family must be positive")
    root = Path(benchmark_root)
    revision = command(["git", "-C", str(root), "rev-parse", "HEAD"])
    if revision["returncode"] != 0 or revision["stdout"].strip() != BENCHMARK_COMMIT:
        raise ValueError("Benchmark checkout does not match the pinned commit")
    changes = command(["git", "-C", str(root), "status", "--porcelain", "--", "tasks"])
    if changes["returncode"] != 0 or changes["stdout"].strip():
        raise ValueError("Pinned benchmark input directory is dirty")
    # Read unverified input files only, not tasks.jsonl (which contains answers).
    pool, input_hashes = [], {}
    for path in sorted((root / "tasks").glob("*.rs")):
        category = path.stem.split("__", 1)[0]
        if category not in FAMILIES:
            continue
        source = path.read_text()
        input_hashes[path.name] = digest(source)
        pool.append({"id": "VeruSAGE-Bench/" + path.stem, "suite": "VeruSAGE-Bench",
                     "category": category, "input": source, "group": FAMILIES[category]})
    if not pool:
        raise ValueError("No distributed-systems tasks in inventory")
    available = dict(Counter(FAMILIES[r["category"]] for r in pool))
    if max_chars is not None:
        pool = [r for r in pool if len(r["input"]) <= max_chars]
        if not pool:
            raise ValueError("No tasks fit max-chars")
    selected, rng = [], random.Random(seed)
    for family in sorted(set(FAMILIES.values())):
        members = sorted([r for r in pool if FAMILIES[r["category"]] == family], key=lambda r: r["id"])
        rng.shuffle(members)
        for row in members[:per_family]:
            selected.append({
                "id": row["id"], "suite": row["suite"], "category": row["category"],
                "family": family, "group": row["group"], "input": row["input"],
                "input_sha256": digest(row["input"]), "split": "development", "exposed": True,
            })
    validate_tasks(selected)
    out.mkdir(parents=True)
    write_jsonl(out / "tasks.jsonl", selected)
    save_json(out / "manifest.json", {
        "schema": 1, "benchmark_commit": BENCHMARK_COMMIT,
        "input_files_sha256": digest(json.dumps(input_hashes, sort_keys=True)), "seed": seed,
        "tasks_sha256": file_digest(out / "tasks.jsonl"), "per_family": per_family,
        "available": available, "max_chars": max_chars,
        "eligible": dict(Counter(FAMILIES[r["category"]] for r in pool)),
        "selected": dict(Counter(r["family"] for r in selected)),
        "excluded": "Other domains and overlapping no-lemma variants",
        "exposure": "All selections are development: this repository has used this benchmark before. "
                    "AL/AC are one family. Pretraining contamination is unknown. No new held-out claim.",
    })


def load_selection(directory):
    directory = Path(directory)
    meta = json.loads((directory / "manifest.json").read_text())
    if meta["tasks_sha256"] != file_digest(directory / "tasks.jsonl"):
        raise ValueError("Frozen task manifest changed")
    rows = validate_tasks(read_jsonl(directory / "tasks.jsonl"))
    counts = dict(Counter(r["family"] for r in rows))
    if counts != meta["selected"] or any(
        type(meta["available"].get(family)) is not int or meta["available"][family] < count
        for family, count in counts.items()
    ):
        raise ValueError("Selection coverage does not match the frozen tasks")
    return rows, meta
