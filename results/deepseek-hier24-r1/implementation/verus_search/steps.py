"""A labeled ledger of every checked proof step, for studying step reuse and caching.

One row per generated candidate the verifier (or guard) judged, with its task, family,
obligation type, method, parent, depth, search phase, instruction, outcome, diagnostic
categories, and whether it lies on the path to a verified full-file solve. Verified helper
lemmas carry their statement and proof text. The ledger is read-only evidence: no search
consumes it, and reusing solved steps across benchmark tasks would be answer harvesting.
"""

from collections import Counter, defaultdict
import json
from pathlib import Path

from .core import file_digest, read_jsonl, save_json
from .focus import function_span


def helper_text(source, name):
    span = function_span(source, name)
    return source[span[0]:span[1]] if span else None


def task_steps(directory, run, method, task, kind):
    events = [json.loads(line) for line in (directory / "events.jsonl").open()]
    proposal, plans, rows = None, {}, []
    for event in events:
        if event["kind"] == "hierarchy_plan":
            plans.update({h["name"]: h["statement"] for h in event["helpers"]})
        if event["kind"] == "proposal":
            proposal = event
        if event["kind"] != "candidate" or event.get("parent_sha256") is None:
            continue
        row = {"run": run, "method": method, "id": task["id"], "family": task["family"],
               "obligation_type": kind, "index": event["index"],
               "sha256": event["source_sha256"], "parent_sha256": event["parent_sha256"],
               "depth": event["depth"], "phase": event["phase"],
               "instruction": proposal["instruction"] if proposal else None,
               "helper": event.get("helper"), "status": event["status"],
               "diagnostic_categories": event.get("diagnostic_categories"),
               "calls_so_far": event["calls"], "on_solution_path": False}
        if event["status"] == "helper_verified" and event.get("helper"):
            source = (directory / f"candidate-{event['index']}.rs").read_text()
            row["helper_statement"] = plans.get(event["helper"])
            row["helper_source"] = helper_text(source, event["helper"])
        rows.append(row)
        proposal = None
    by_hash = {r["sha256"]: r for r in rows}
    for row in rows:
        if row["status"] == "verified":
            node = row
            while node is not None:
                node["on_solution_path"] = True
                node = by_hash.get(node["parent_sha256"])
    return rows


def ledger(runs, out, labels=None):
    out = Path(out)
    if out.exists():
        raise FileExistsError(out)
    rows, sources = [], []
    for run in map(Path, runs):
        meta = json.loads((run / "provenance.json").read_text())
        if meta["status"] != "completed":
            raise ValueError(f"Cannot export an incomplete run: {run}")
        types = {}
        if labels:
            from .obligations import load_labels
            types = load_labels(labels, meta["selection"]["tasks_sha256"])
        tasks = {t["id"]: t for t in read_jsonl(run / "tasks.jsonl")}
        for result in read_jsonl(run / "results.jsonl"):
            from .core import digest
            directory = run / result["method"] / digest(result["id"])[:16]
            rows += task_steps(directory, run.name, result["method"], tasks[result["id"]],
                               types.get(result["id"]))
        sources.append({"run": run.name, "results_sha256": file_digest(run / "results.jsonl")})
    out.mkdir(parents=True)
    with (out / "steps.jsonl").open("w") as stream:
        for row in rows:
            stream.write(json.dumps(row) + "\n")
    helpers = [r for r in rows if r["status"] == "helper_verified"]
    used = [r for r in helpers if r["on_solution_path"]]
    statements = defaultdict(set)
    for r in helpers:
        if r["helper_statement"]:
            statements[(r["id"], " ".join(r["helper_statement"].split()))].add(r["run"])
    summary = {
        "sources": sources, "labels": labels, "steps": len(rows),
        "statuses": dict(Counter(r["status"] for r in rows)),
        "by_obligation_type": {k: dict(Counter(r["status"] for r in rows if r["obligation_type"] == k))
                               for k in sorted({r["obligation_type"] for r in rows if r["obligation_type"]})},
        "solution_path_steps": sum(r["on_solution_path"] for r in rows),
        "helpers_proved": len(helpers), "helpers_on_solution_path": len(used),
        "helper_statements_reproved_in_several_runs": sum(len(v) > 1 for v in statements.values()),
    }
    save_json(out / "summary.json", summary)
    return summary
