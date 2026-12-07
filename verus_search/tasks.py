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


def length_sample(members, count, rng):
    """Equal allocation across short/middle/long rank thirds, without outcome filtering."""
    ordered = sorted(members, key=lambda row: (len(row["input"]), row["id"]))
    bins = [ordered[i * len(ordered) // 3:(i + 1) * len(ordered) // 3] for i in range(3)]
    if count < 3 or count > len(ordered) or any(not group for group in bins):
        raise ValueError("Length-stratified sampling needs at least 3 tasks per family and enough inputs")
    quotas = [count // 3] * 3
    order = rng.sample(range(3), 3)
    remainder = count % 3
    for i in order:
        if remainder and quotas[i] < len(bins[i]):
            quotas[i] += 1
            remainder -= 1
    selected, strata = [], []
    for group, quota in zip(bins, quotas):
        rng.shuffle(group)
        picked = group[:quota]
        selected.extend(picked)
        strata.append({"available": len(group), "selected": len(picked),
                       "min_chars": min(len(r["input"]) for r in group),
                       "max_chars": max(len(r["input"]) for r in group)})
    return selected, strata


def select(benchmark_root, out, seed=20261202, per_family=None, max_chars=None,
           stratify_length=False):
    out = Path(out)
    if out.exists():
        raise FileExistsError(out)
    if per_family is not None and per_family <= 0:
        raise ValueError("per-family must be positive")
    if stratify_length and (per_family is None or per_family < 3 or max_chars is not None):
        raise ValueError("Length stratification requires per-family >= 3 and no max-chars filter")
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
    selected, strata, rng = [], {}, random.Random(seed)
    for family in sorted(set(FAMILIES.values())):
        members = sorted([r for r in pool if FAMILIES[r["category"]] == family], key=lambda r: r["id"])
        if stratify_length:
            members, strata[family] = length_sample(members, per_family, rng)
        else:
            rng.shuffle(members)
            members = members[:per_family]
        for row in members:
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
        "sampling": ("equal-family, equal-length-tertile development sample"
                     if stratify_length else "seeded random within family"),
        "length_strata": strata,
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
