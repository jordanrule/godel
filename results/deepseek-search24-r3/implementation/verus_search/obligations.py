"""Rule-based obligation-type labels for selected tasks.

Labels come only from the target function's signature and contract (and whether it is
executable code), never from results or reference proofs. Rules are applied in order;
the first match wins, and its name is stored with the label so every label is auditable.
"""

import json
from pathlib import Path
import re

from .core import file_digest, read_jsonl, save_json
from .focus import find_target, function_span, target_chunk

TYPES = ("temporal/liveness", "invariant preservation", "marshalling", "collection lemma",
         "arithmetic")

COLLECTIONS = r"\b(Seq|Set|Map|Multiset|Vec)\s*<"


def header(chunk, name):
    """Signature and contract only: the text before the body's opening brace."""
    span = function_span(chunk, name, with_open=True)
    return chunk[:span[2]] if span else chunk


def classify(task):
    name = find_target(task["id"], task["input"])
    chunk = target_chunk(task["input"], name)
    head = header(chunk, name)
    executable = re.search(r"\bfn\s+" + re.escape(name), head) and not re.search(
        r"\b(proof|spec)\s+fn\s+" + re.escape(name), head)
    rules = (
        ("state-machine invariant: ensures always(lift_state(..)) from init/next",
         "invariant preservation",
         re.search(r"always\s*\(\s*lift_state", head) and re.search(r"\binit\s*\(", head)),
        ("executable code: loop or data-structure invariants", "invariant preservation",
         executable),
        ("temporal operators", "temporal/liveness",
         re.search(r"\b(leads_to|eventually|later|always|tla_\w+|TempPred|lift_state)\b", head)),
        ("serialization", "marshalling",
         re.search(r"serializ|marshal", name + head, re.I)),
        ("collection types in the signature", "collection lemma",
         re.search(COLLECTIONS, head)),
        ("no collection or temporal structure: integer reasoning", "arithmetic", True),
    )
    for rule, kind, matched in rules:
        if matched:
            return {"id": task["id"], "family": task["family"], "target": name,
                    "obligation_type": kind, "rule": rule}


def label(selection, out):
    selection, out = Path(selection), Path(out)
    if out.exists():
        raise FileExistsError(out)
    tasks = read_jsonl(selection / "tasks.jsonl")
    rows = [classify(task) for task in tasks]
    out.mkdir(parents=True)
    with (out / "labels.jsonl").open("w") as stream:
        for row in rows:
            stream.write(json.dumps(row) + "\n")
    counts = {kind: sum(r["obligation_type"] == kind for r in rows) for kind in TYPES}
    save_json(out / "manifest.json", {
        "selection": str(selection), "tasks_sha256": file_digest(selection / "tasks.jsonl"),
        "rules_sha256": file_digest(Path(__file__)), "types": list(TYPES), "counts": counts,
        "note": "Rule-based from target signatures and contracts; no results or proofs read.",
    })
    return rows


def load_labels(directory, tasks_sha256):
    directory = Path(directory)
    manifest = json.loads((directory / "manifest.json").read_text())
    if manifest["tasks_sha256"] != tasks_sha256:
        raise ValueError("Obligation labels were made for a different task selection")
    return {row["id"]: row["obligation_type"] for row in read_jsonl(directory / "labels.jsonl")}
