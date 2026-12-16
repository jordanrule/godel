"""Portable per-family results and dependency-free SVG comparison plots."""

from collections import Counter
import csv
from html import escape
import json
from pathlib import Path

from .core import file_digest, read_jsonl, save_json
from .tasks import validate_tasks


def compatibility(meta):
    settings = {
        key: meta[key] for key in (
            "selection", "verifiers", "guard_sha256", "application_sha256",
            "library", "limits", "seed",
        )
    }
    settings["timeouts"] = {key: meta["config"][key] for key in ("request_timeout", "verify_timeout")}
    settings["constrained_output"] = meta["config"].get("constrained_output", False)
    settings["serving"] = {key: meta["config"].get(key, default) for key, default in (
        ("workers", 1), ("inference_concurrency", None))}
    settings["context_chars"] = meta["config"].get("rag", {}).get("slice_chars", 24000)
    settings["features"] = meta["config"].get("features", {})
    return settings


def plot(rows, path, metric, title):
    width, height = 850, 90 + 45 * len(rows)
    maximum = max([r[metric] for r in rows] + [1])
    lines = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
             f'viewBox="0 0 {width} {height}" role="img" aria-label="{escape(title)}">',
             '<rect width="100%" height="100%" fill="white"/>',
             f'<text x="20" y="30" font-family="sans-serif" font-size="18">{escape(title)}</text>']
    for index, row in enumerate(rows):
        y = 55 + index * 45
        label = f"{row['run']}/{row['method']}"
        value = row[metric]
        lines += [
            f'<text x="12" y="{y + 18}" font-family="sans-serif" font-size="12">{escape(label)}</text>',
            f'<rect x="310" y="{y}" width="{440 * value / maximum:.2f}" height="26" fill="#2878b5"/>',
            f'<text x="{max(315, 318 + 440 * value / maximum):.2f}" y="{y + 18}" '
            f'font-family="sans-serif" font-size="12">{value:.2f}</text>',
        ]
    path.write_text("\n".join(lines + ["</svg>"]) + "\n")


def report(directories, out, labels=None):
    out = Path(out)
    if out.exists():
        raise FileExistsError(out)
    if not directories:
        raise ValueError("Select at least one completed run")
    summaries, per_task, metadata = [], [], []
    names = [Path(p).name for p in directories]
    if len(names) != len(set(names)):
        raise ValueError("Run directory basenames must be unique")
    for directory in directories:
        directory = Path(directory)
        meta = json.loads((directory / "provenance.json").read_text())
        if meta["status"] != "completed":
            raise ValueError(f"Cannot score an incomplete run: {directory}")
        if metadata and compatibility(meta) != compatibility(metadata[0]):
            raise ValueError("Mismatched tasks, code, library, verifier, seed, or budgets")
        metadata.append(meta)
        rows = read_jsonl(directory / "results.jsonl")
        tasks = validate_tasks(read_jsonl(directory / "tasks.jsonl"))
        if file_digest(directory / "tasks.jsonl") != meta["selection"]["tasks_sha256"]:
            raise ValueError("Run's frozen task hash changed")
        selected = {t["id"]: t["family"] for t in tasks}
        if dict(Counter(selected.values())) != meta["selection"]["selected"]:
            raise ValueError("Run selection counts do not match its provenance")
        expected = {(m, t) for m in meta["methods"] for t in selected}
        if (len(rows) != len(expected) or {(r["method"], r["id"]) for r in rows} != expected
                or any(r["family"] != selected[r["id"]] for r in rows)):
            raise ValueError("Incomplete/duplicate/mismatched per-task results")
        for method in meta["methods"]:
            group = [r for r in rows if r["method"] == method]
            row = {
                "run": directory.name, "method": method, "selected": len(group),
                "solved": sum(r["solved"] for r in group),
                "calls": sum(r["calls"] for r in group),
                "output_tokens": sum(r["output_tokens"] for r in group),
                "verifier_calls": sum(r["verifier_calls"] for r in group),
                "seconds": sum(r["seconds"] for r in group),
                "statuses": dict(Counter(r["status"] for r in group)),
                "candidate_statuses": dict(sum(
                    (Counter(r["candidate_statuses"]) for r in group), Counter())),
                "roles": {role: {
                    key: sum(r["roles"].get(role, {}).get(key, 0) for r in group)
                    for key in ("calls", "prompt_tokens", "completion_tokens", "reasoning_tokens",
                                "reserved_tokens")
                } for role in ("planner", "coder")},
                "families": {f: {
                    "solved": sum(r["solved"] for r in group if r["family"] == f),
                    "selected": sum(r["family"] == f for r in group),
                } for f in sorted({r["family"] for r in group})},
            }
            row["solved_percent"] = 100 * row["solved"] / row["selected"]
            generated = dict(sum((Counter(r.get("generated_candidate_statuses", {}))
                                  for r in group), Counter()))
            row["generated_candidate_statuses"] = generated
            row["generated_checked"] = sum(generated.values())
            row["generated_logical_checks"] = sum(generated.get(status, 0) for status in (
                "proof_failed", "verified", "helper_verified", "timeout"))
            row["generated_logical_percent"] = (
                100 * row["generated_logical_checks"] / row["generated_checked"]
                if row["generated_checked"] else 0)
            row["duplicates"] = sum(r.get("event_counts", {}).get("duplicate", 0) for r in group)
            for key in ("iterations", "proposals", "expanded_states", "sibling_proposals",
                        "rollout_proposals"):
                row[key] = sum(r.get("search", {}).get(key, 0) for r in group)
            row["max_depth"] = max((r.get("search", {}).get("max_depth", 0) for r in group), default=0)
            row["max_fanout"] = max((r.get("search", {}).get("max_fanout", 0) for r in group), default=0)
            for role in ("planner", "coder"):
                for key, value in row["roles"][role].items():
                    row[f"{role}_{key}"] = value
            summaries.append(row)
        per_task.extend([dict(r, run=directory.name) for r in rows])
    types = None
    if labels:
        from .obligations import TYPES, load_labels
        types = load_labels(labels, metadata[0]["selection"]["tasks_sha256"])
        for row in summaries:
            group = [r for r in per_task if r["run"] == row["run"] and r["method"] == row["method"]]
            row["obligation_types"] = {kind: {
                "solved": sum(r["solved"] for r in group if types[r["id"]] == kind),
                "selected": sum(types[r["id"]] == kind for r in group),
            } for kind in TYPES if any(types[r["id"]] == kind for r in group)}
    out.mkdir(parents=True)
    save_json(out / "comparison.json", {"runs": metadata, "summary": summaries, "per_task": per_task,
                                        "obligation_labels": types})
    columns = ["run", "method", "selected", "solved", "solved_percent", "calls",
               "output_tokens", "verifier_calls", "seconds", "iterations", "proposals",
               "expanded_states", "sibling_proposals", "rollout_proposals", "max_depth",
               "max_fanout", "generated_checked", "generated_logical_checks",
               "generated_logical_percent", "duplicates"] + [
                   f"{role}_{key}" for role in ("planner", "coder")
                   for key in ("calls", "prompt_tokens", "completion_tokens", "reserved_tokens")]
    with (out / "comparison.csv").open("w") as stream:
        writer = csv.DictWriter(stream, fieldnames=columns, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(summaries)
    for metric, title in (
        ("solved_percent", "Guarded full-file solves (% of selected development tasks)"),
        ("calls", "Total model calls (planner + coder)"),
        ("output_tokens", "Total generated tokens, including reasoning/reservations"),
        ("verifier_calls", "Total verifier invocations, including input and helper checks"),
        ("seconds", "Total per-task search wall time (seconds)"),
    ):
        plot(summaries, out / f"{metric}.svg", metric, title)
    lines = [
        "# Distributed-systems Verus proof search", "",
        "**Development results, not a held-out benchmark reproduction.**",
        "All selected tasks remain in the denominator, including unsupported, context-limited, "
        "already-verified, timed-out, and inference-error tasks. Only original full-file "
        "AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.",
        "Sequential repair/search success is not independent pass@k. Model pretraining "
        "contamination is unknown. Different model profiles are separate role ablations.",
        "", "| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for row in summaries:
        lines.append(f"| {row['run']} / {row['method']} | {row['solved']}/{row['selected']} "
                     f"| {row['calls']} | {row['output_tokens']} | {row['verifier_calls']} "
                     f"| {row['seconds']:.1f} |")
    lines += ["", "## Model roles", "",
              "| Run | Role | Model ID | Serving | Context |",
              "|---|---|---|---|---:|"]
    for name, meta in zip(names, metadata):
        if not meta["models"]:
            lines.append(f"| {name} | none | model-free baseline | n/a | n/a |")
        for role, details in meta["models"].items():
            profile = details["profile"]
            weights = (f"{profile['backend']}: {profile['provider']} "
                       f"(quantization {profile.get('quantization')}, seed honored "
                       f"{details.get('seed_honored')})")
            lines.append(f"| {name} | {role} | {profile['id']} "
                         f"| {weights} | {profile['context_tokens']} |")
    lines += ["", "## Per-role model work", "",
              "| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |",
              "|---|---|---:|---:|---:|---:|---:|"]
    for row in summaries:
        for role, usage in row["roles"].items():
            lines.append(f"| {row['run']} / {row['method']} | {role} | {usage['calls']} "
                         f"| {usage['prompt_tokens']} | {usage['completion_tokens']} "
                         f"| {usage.get('reasoning_tokens', 0)} | {usage['reserved_tokens']} |")
    lines += ["", "| Run / method | Family | Solved / selected |", "|---|---|---:|"]
    for row in summaries:
        for family, counts in row["families"].items():
            lines.append(f"| {row['run']} / {row['method']} | {family} "
                         f"| {counts['solved']}/{counts['selected']} |")
    if types:
        kinds = [k for k in TYPES if k in set(types.values())]
        lines += ["", "## Method × obligation type", "",
                  f"Rule-based labels from `{labels}` (target signatures and contracts only).", "",
                  "| Run / method | " + " | ".join(kinds) + " |",
                  "|---|" + "---:|" * len(kinds)]
        for row in summaries:
            cells = [row["obligation_types"].get(k, {"solved": 0, "selected": 0}) for k in kinds]
            lines.append(f"| {row['run']} / {row['method']} | "
                         + " | ".join(f"{c['solved']}/{c['selected']}" for c in cells) + " |")
    lines += ["", "## Failures and coverage", ""]
    for row in summaries:
        lines.append(f"- {row['run']} / {row['method']}: `{json.dumps(row['statuses'], sort_keys=True)}`")
        lines.append(f"  Candidate outcomes: `{json.dumps(row['candidate_statuses'], sort_keys=True)}`")
    lines += ["", "## Generated candidate validity", "",
              "Original-input checks are excluded. Logical checks include proof failures, "
              "full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. "
              "This is pipeline validity, not partial proof credit.", "",
              "| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |",
              "|---|---:|---:|---:|---:|"]
    lines += [f"| {r['method']} | {r['generated_checked']} | {r['generated_logical_checks']} "
              f"| {r['generated_logical_percent']:.1f}% | {r['duplicates']} |" for r in summaries]
    lines += ["", "Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout "
              "before the task deadline (`request_timeout`) and other inference failures. "
              "Failed generations retain conservative token reservations when usage is unknown; "
              "admission timeouts and provider context rejections reserve zero generated tokens. "
              "No timed-out generation is silently retried.", ""]
    lines += ["## Sampling and serving", ""]
    for name, meta in zip(names, metadata):
        sampling = meta["selection"].get("sampling", "seeded random within family")
        lines.append(f"- {name}: {sampling}; workers={meta['config'].get('workers', 1)}, "
                     f"inference concurrency={meta['config'].get('inference_concurrency', 'profile default')}.")
    lines.append("Family-balanced samples describe this development selection, not the "
                 "task-weighted full-pool success rate. Context-limited tasks remain selected.")
    lines += ["", "## Coverage of the original distributed-system pool", ""]
    manifest = metadata[0]["selection"]
    for family, count in manifest["selected"].items():
        lines.append(f"- {family}: {count}/{manifest['available'][family]} selected.")
    lines += ["", "## Plots", ""]
    lines += [f"![{name}]({name}.svg)" for name in
              ("solved_percent", "solve-calls", "search-work", "calls", "output_tokens",
               "verifier_calls", "seconds")]
    lines += ["", "## Search behavior", "",
              "Policy iterations have different units: BestFS frontier expansions, MCTS "
              "selection/expansion/rollout cycles, best-of-N restarts, hierarchical "
              "helper/integration attempts, or typed-library candidates. Compare model and "
              "verifier calls for a common cost axis. Branch work counts extra proposal attempts "
              "from a previously proposed source, including duplicates/invalid outputs; it is "
              "not the number of unique verified children.",
              "", "[Per-task search trajectory diagrams](traces.md)", "",
              "| Method | Iterations | Proposals | Extra sibling attempts | Max depth | Max fan-out |",
              "|---|---:|---:|---:|---:|---:|"]
    lines += [f"| {r['method']} | {r['iterations']} | {r['proposals']} "
              f"| {r['sibling_proposals']} | {r['max_depth']} | {r['max_fanout']} |"
              for r in summaries]
    from .trajectories import trajectories
    trajectories(directories, per_task, out)
    (out / "report.md").write_text("\n".join(lines) + "\n")
