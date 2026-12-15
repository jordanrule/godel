"""Sequential one-component development ladder; immutable arms, matched ceilings."""

import copy
import json
from pathlib import Path
import tempfile

from .core import file_digest, save_json
from .reporting import report
from .runner import run
from .tasks import load_selection

FEATURES = {"compiler_feedback", "ast_context", "typed_retrieval", "adaptive_restarts"}


def validate_plan(plan):
    previous, names = {}, set()
    if not plan["arms"] or plan["arms"][0]["features"]:
        raise ValueError("The first experiment arm must be an unmodified control")
    for index, arm in enumerate(plan["arms"]):
        name, features = arm["name"], arm["features"]
        if (not name or not name.replace("-", "").isalnum() or name in names
                or set(features) - FEATURES or any(value is not True for value in features.values())):
            raise ValueError("Invalid arm name, duplicate, or unsupported feature")
        if index and (not previous.keys() <= features.keys() or len(features) != len(previous) + 1):
            raise ValueError("Each successive arm must add exactly one component")
        previous = features
        names.add(name)


def experiment(plan_path, out):
    plan = json.loads(Path(plan_path).read_text())
    validate_plan(plan)
    out = Path(out)
    if out.exists():
        raise FileExistsError(out)
    config = json.loads(Path(plan["base_config"]).read_text())
    if config.get("features"):
        raise ValueError("Experiment base must not enable feature overrides")
    config["library"] = plan["library"]
    load_selection(plan["selection"])
    out.mkdir(parents=True)
    save_json(out / "plan.json", plan)
    save_json(out / "base-config.json", config)
    completed = []
    reference = None
    save_json(out / "progress.json", {"status": "running", "completed": completed})
    try:
        for arm in plan["arms"]:
            settings = {**copy.deepcopy(config), "features": arm["features"]}
            directory = out / arm["name"]
            run(settings, plan["selection"], directory, plan["methods"])
            meta = json.loads((directory / "provenance.json").read_text())
            invariant = {key: meta[key] for key in (
                "application_sha256", "guard_sha256", "selection", "library", "verifiers",
                "models", "limits", "seed")}
            if reference is not None and invariant != reference:
                raise ValueError("Experiment provenance changed between arms; do not compare scores")
            reference = invariant
            if any(file_digest(path) != value for path, value in meta["application_sha256"].items()):
                raise ValueError("Application changed during measurement")
            completed.append(arm["name"])
            save_json(out / "progress.json", {"status": "running", "completed": completed})
        summarize(out)
    except BaseException as error:
        save_json(out / "progress.json", {
            "status": "interrupted" if isinstance(error, KeyboardInterrupt) else "failed",
            "completed": completed, "error": str(error)})
        raise


def summarize(out):
    """Only score a complete, matched ladder; no pooling across changed components."""
    out = Path(out)
    if (out / "comparison.json").exists():
        raise FileExistsError(out / "comparison.json")
    plan = json.loads((out / "plan.json").read_text())
    validate_plan(plan)
    reference = None
    rows = []
    for arm in plan["arms"]:
        directory = out / arm["name"]
        with tempfile.TemporaryDirectory() as temporary:
            checked = Path(temporary) / "report"
            report([directory], checked)
            comparison = json.loads((checked / "comparison.json").read_text())
        if comparison != json.loads((directory / "report/comparison.json").read_text()):
            raise ValueError("Saved experiment report differs from raw run evidence")
        meta = comparison["runs"][0]
        if (meta["status"] != "completed" or meta["config"].get("features", {}) != arm["features"]
                or meta["methods"] != plan["methods"]):
            raise ValueError("Incomplete or mislabeled experiment arm")
        invariant = {key: meta[key] for key in (
            "application_sha256", "guard_sha256", "selection", "library", "verifiers",
            "models", "limits", "seed")}
        invariant["config"] = {k: v for k, v in meta["config"].items() if k != "features"}
        if reference is not None and invariant != reference:
            raise ValueError("Mismatched experiment arms")
        reference = invariant
        for row in comparison["summary"]:
            rows.append({**row, "arm": arm["name"], "features": arm["features"],
                         "search_elapsed_seconds": meta["search_elapsed_seconds"]})
    save_json(out / "comparison.json", {"plan": plan, "summary": rows})
    lines = ["# One-component development ladder", "",
             "Exposed development sample, not held-out or leaderboard results. Each adjacent arm "
             "adds one component; the budgets/model/selection are unchanged. Direct is retained "
             "in every arm. One seed is not statistical evidence of superiority. Generated "
             "validity excludes original checks and is not partial proof credit.", "",
             "| Arm | Method | Solved | Calls | Tokens incl. reservations | Verifier calls | "
             "Logical / unique generated | Task seconds |", "|---|---|---:|---:|---:|---:|---:|---:|"]
    for row in rows:
        lines.append(f"| {row['arm']} | {row['method']} | {row['solved']}/{row['selected']} "
                     f"| {row['calls']} | {row['output_tokens']} | {row['verifier_calls']} "
                     f"| {row['generated_logical_checks']}/{row['generated_checked']} "
                     f"| {row['seconds']:.1f} |")
    lines += ["", "Summed task seconds overlap with two workers. Per-arm end-to-end search time "
              "and per-family/role costs are in comparison.json and each linked report.", ""]
    lines += [f"- [{arm['name']}]({arm['name']}/report/report.md): "
              f"`{json.dumps(arm['features'], sort_keys=True)}`" for arm in plan["arms"]]
    (out / "report.md").write_text("\n".join(lines) + "\n")
    save_json(out / "progress.json", {"status": "completed",
                                     "completed": [arm["name"] for arm in plan["arms"]]})
