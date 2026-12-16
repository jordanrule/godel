"""Observed search work and solve curves; never impute unobserved successes."""

from html import escape
from pathlib import Path

from .core import digest, read_jsonl


COLORS = {
    "verified": "#22863a", "helper_verified": "#56b6c2", "proof_failed": "#d99b18",
    "compiler_failed": "#cb6f31", "syntax_failed": "#cb6f31", "unsafe_edit": "#cf222e",
    "invalid_output": "#8250df", "timeout": "#777777", "duplicate": "#999999",
}


def svg(width, height, title):
    return [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
        f'viewBox="0 0 {width} {height}" role="img" aria-label="{escape(title)}">',
        '<rect width="100%" height="100%" fill="white"/>',
        f'<text x="15" y="27" font-family="sans-serif" font-size="17">{escape(title)}</text>',
    ]


def text(x, y, value, size=12):
    return (f'<text x="{x}" y="{y}" font-family="sans-serif" font-size="{size}">'
            f'{escape(str(value))}</text>')


def save(path, lines):
    path.write_text("\n".join(lines + ["</svg>"]) + "\n")


def solve_curve(rows, path):
    methods = list(dict.fromkeys(r["method"] for r in rows))
    colors = ["#2878b5", "#cf222e", "#22863a", "#8250df", "#a56412"]
    maximum = max([r["calls"] for r in rows] + [1])
    total = max(sum(r["method"] == m for r in rows) for m in methods)
    lines = svg(920, 420, "Full-file solves versus cumulative model-call budget per task")
    for k in range(maximum + 1):
        x = 70 + 550 * k / maximum
        lines += [text(x, 355, k),
                  f'<path d="M{x} 55 V335" stroke="#eeeeee"/>']
    for n in range(total + 1):
        y = 335 - 260 * n / max(1, total)
        lines += [text(35, y + 4, n), f'<path d="M70 {y} H620" stroke="#eeeeee"/>']
    for method, color in zip(methods, colors):
        group = [r for r in rows if r["method"] == method]
        points = []
        for k in range(maximum + 1):
            solved = sum(r["solved"] and r.get("search", {}).get(
                "first_solve", {"calls": r["calls"]})["calls"] <= k for r in group)
            points.append(f"{70 + 550 * k / maximum},{335 - 260 * solved / max(1, total)}")
        lines += [f'<polyline points="{" ".join(points)}" fill="none" stroke="{color}" '
                  f'stroke-width="2.5"/>',
                  text(650, 90 + 28 * methods.index(method), method)]
        lines.append(f'<path d="M630 {86 + 28 * methods.index(method)} h15" stroke="{color}" '
                     'stroke-width="3"/>')
    lines += [text(135, 390, "Planner + coder calls, including failed attempts"),
              text(650, 280, "Unsolved tasks stay censored."),
              text(650, 300, "Zero-call control is separate."),
              text(650, 320, "Overlapping curves may coincide.")]
    save(path, lines)


def work_plot(rows, path):
    methods = list(dict.fromkeys(r["method"] for r in rows))
    metrics = [("proposals", "Proposal attempts"), ("iterations", "Policy iterations"),
               ("sibling_proposals", "Extra proposals from same parent"),
               ("rollout_proposals", "MCTS rollout proposals")]
    lines = svg(1000, 100 + 45 * len(methods) * len(metrics),
                "Observed search work (sums across selected tasks)")
    for block, (key, title) in enumerate(metrics):
        y0 = 60 + block * (45 * len(methods) + 10)
        lines.append(text(15, y0, title, 14))
        values = [sum(r.get("search", {}).get(key, 0) for r in rows if r["method"] == m)
                  for m in methods]
        maximum = max(values + [1])
        for index, (method, value) in enumerate(zip(methods, values)):
            y = y0 + 12 + index * 36
            width = 620 * value / maximum
            lines += [text(20, y + 17, method),
                      f'<rect x="200" y="{y}" width="{width}" height="24" fill="#2878b5"/>',
                      text(210 + width, y + 17, value)]
    save(path, lines)


def trajectory_plot(directory, task, method, out):
    events_path = directory / method / digest(task["id"])[:16] / "events.jsonl"
    if not events_path.is_file():
        return None
    events = read_jsonl(events_path)
    nodes = [e for e in events if e["kind"] in ("candidate", "invalid_candidate", "duplicate")]
    width = max(880, 120 + 125 * len(nodes))
    height = 420
    lines = svg(width, height, f"{method}: {task['id'].removeprefix('VeruSAGE-Bench/')}")
    maximum = max([e.get("depth", 0) for e in nodes] + [1])
    positions = {}
    for index, event in enumerate(nodes):
        x, y = 65 + 125 * index, 80 + 190 * event.get("depth", 0) / maximum
        parent = positions.get(event.get("parent_sha256"))
        if parent:
            lines.append(f'<path d="M{parent[0]} {parent[1]} L{x} {y}" stroke="#bbbbbb" fill="none"/>')
        status = event.get("status", "invalid_output" if event["kind"] == "invalid_candidate"
                           else "duplicate")
        color = COLORS.get(status, "#777777")
        lines += [
            f'<circle cx="{x}" cy="{y}" r="11" fill="{color}"><title>'
            f'{escape(str(event))}</title></circle>',
            text(x - 24, y + 28, f'c{event.get("calls", 0)} / i{event.get("iteration", 0)}', 10),
            text(x - 40, y + 43, status, 10),
            text(x - 40, y + 57, event.get("phase", ""), 10),
        ]
        if event.get("source_sha256"):
            positions[event["source_sha256"]] = (x, y)
    if not nodes:
        lines.append(text(30, 95, "No candidate source: see task status and raw model calls."))
    lines += [text(20, 365, "Left to right: checked source states/output failures; vertical axis: edit depth."),
              text(20, 385, "c = model calls so far; i = policy iteration; edges connect known source parents."),
              text(20, 405, "Green: full solve; cyan: helper only; amber: unproved; red: integrity rejection; purple: invalid output.")]
    out.parent.mkdir(parents=True, exist_ok=True)
    save(out, lines)
    return out


def trajectories(directories, rows, out):
    solve_curve(rows, out / "solve-calls.svg")
    work_plot(rows, out / "search-work.svg")
    links = []
    for directory in directories:
        directory = Path(directory)
        tasks = read_jsonl(directory / "tasks.jsonl")
        group = [r for r in rows if r["run"] == directory.name]
        for row in group:
            task = next(t for t in tasks if t["id"] == row["id"])
            relative = Path("traces") / directory.name / row["method"] / (digest(row["id"])[:16] + ".svg")
            if trajectory_plot(directory, task, row["method"], out / relative):
                links.append(f"| {directory.name} / {row['method']} | {row['id']} "
                             f"| [{row['status']}]({relative.as_posix()}) |")
    (out / "traces.md").write_text(
        "# Observed search trajectories\n\n"
        "Nodes are actual checked candidates or output failures, not imagined tactic steps. "
        "A model call used for planning does not itself produce a proof node. "
        "A helper-only pass is not a solved original task.\n\n"
        "| Run / method | Task | Trace / outcome |\n|---|---|---|\n"
        + "\n".join(links) + "\n")
