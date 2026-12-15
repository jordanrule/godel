"""Generate docs/search-methods.svg: an animated side-by-side sketch of the search methods.

The SVG reveals each method's steps in sync on an 11-second loop (CSS keyframes,
so it animates in GitHub's README image view). With reduced motion the final
frame is shown. The trees are illustrative, not traces from a run.
Run: python3 docs/search-methods.py
"""
from pathlib import Path

W, H, PW, PH, GAP = 960, 600, 300, 262, 15
STEPS, LOOP = 7, 11.0
COL = {"task": "#3b3f45", "open": "#ffffff", "compile": "#a3a8ae", "proof": "#e9a53a",
       "ok": "#2f9e5d", "plan": "#4c6ef5", "edge": "#8a9097", "sel": "#4c6ef5"}
MARK = {"compile": "✗", "proof": "✗", "ok": "✓", "task": "T"}

def node(x, y, kind, label=None, r=11):
    out = [f'<circle cx="{x}" cy="{y}" r="{r}" fill="{COL[kind]}" stroke="#555" stroke-width="1"/>']
    if kind in MARK:
        out.append(f'<text x="{x}" y="{y + 4}" class="m">{MARK[kind]}</text>')
    if label:
        out.append(f'<text x="{x + 16}" y="{y + 4}" class="l" text-anchor="start">{label}</text>')
    return "".join(out)

def plan(x, y, text):
    w = 9 + 6.2 * len(text)
    return (f'<rect x="{x - w / 2}" y="{y - 11}" width="{w}" height="22" rx="6" fill="{COL["plan"]}"/>'
            f'<text x="{x}" y="{y + 4}" class="p">{text}</text>')

def edge(x1, y1, x2, y2, cls="e"):
    return f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" class="{cls}"/>'

def note(x, y, text, anchor="middle", cls="l"):
    return f'<text x="{x}" y="{y}" class="{cls}" text-anchor="{anchor}">{text}</text>'

PANELS = [
    ("direct", "one proposal, no feedback", [
        (0, node(150, 75, "task")),
        (1, edge(150, 86, 150, 139) + node(150, 150, "proof", "proof fails")),
        (2, note(150, 200, "stop: one call")),
    ]),
    ("restart-repair", "repair from errors; restart if stuck", [
        (0, node(40, 130, "task")),
        (1, edge(51, 125, 89, 85) + node(100, 80, "proof") + note(100, 62, "approach A")),
        (2, edge(111, 80, 149, 80, "e r") + node(160, 80, "proof") + note(160, 62, "repair")),
        (3, edge(171, 80, 209, 80, "e r") + node(220, 80, "compile") + note(220, 62, "repair")),
        (4, edge(51, 135, 89, 175, "e d") + node(100, 180, "proof") + note(100, 210, "approach B")),
        (5, edge(111, 180, 149, 180, "e r") + node(160, 180, "proof") + note(160, 210, "repair")),
        (6, edge(171, 180, 209, 180, "e r") + node(220, 180, "ok") + note(220, 210, "repair")),
    ]),
    ("best-of-n", "planner picks N approaches; each tried apart", [
        (0, node(150, 70, "task")),
        (1, edge(150, 81, 150, 96) + plan(150, 107, "plan ×3")),
        (2, edge(150, 118, 70, 149) + edge(150, 118, 150, 149) + edge(150, 118, 230, 149)
            + node(70, 160, "compile") + node(150, 160, "proof") + node(230, 160, "proof")),
        (3, edge(150, 171, 150, 199, "e r") + node(150, 210, "proof")),
        (4, edge(230, 171, 230, 199, "e r") + node(230, 210, "ok")),
    ]),
    ("bestfs", "one global frontier; expand the best node anywhere", [
        (0, node(150, 70, "task") + note(165, 74, "①", "start", "o")),
        (1, edge(144, 80, 96, 110) + edge(156, 80, 204, 110)
            + node(90, 120, "proof") + node(210, 120, "proof")),
        (2, note(70, 124, "②", "end", "o") + edge(84, 130, 66, 160) + edge(96, 130, 114, 160)
            + node(60, 170, "compile") + node(120, 170, "proof")),
        (3, note(230, 124, "③", "start", "o") + edge(210, 131, 210, 159) + node(210, 170, "proof")),
        (4, note(140, 174, "④", "start", "o") + edge(120, 181, 120, 204) + node(120, 215, "ok")),
    ]),
    ("mcts", "select · expand · simulate · backpropagate", [
        (0, node(150, 70, "task") + note(150, 252, "reward: verified 1 · proof fails 0.2 · rejected 0.05", "middle", "s")),
        (1, edge(144, 80, 106, 110, "e sel") + node(100, 120, "proof") + note(60, 96, "select", "middle", "k")),
        (2, edge(96, 131, 84, 159) + node(80, 170, "proof") + note(42, 166, "expand", "middle", "k")),
        (3, edge(80, 181, 80, 209, "e d") + node(80, 215, "proof", r=6) + note(42, 219, "simulate", "middle", "k")),
        (4, '<path d="M98 210 Q125 150 160 82" class="b"/>' + note(124, 160, "+0.2", "start", "k")),
        (5, edge(156, 80, 194, 110, "e sel") + node(200, 120, "proof")
            + edge(204, 131, 216, 159) + node(220, 170, "proof")),
        (6, edge(220, 181, 220, 209, "e d") + node(220, 215, "ok", r=7)
            + '<path d="M238 210 Q262 140 165 74" class="b"/>' + note(258, 150, "+1", "start", "k")),
    ]),
    ("hierarchical", "prove helper lemmas, freeze them, assemble", [
        (0, node(150, 65, "task")),
        (1, edge(150, 76, 150, 89) + plan(150, 100, "plan helpers")),
        (2, edge(130, 111, 90, 139) + edge(170, 111, 210, 139)
            + node(90, 150, "open") + node(210, 150, "open")
            + note(72, 154, "H1", "end") + note(228, 154, "H2", "start")
            + edge(101, 150, 199, 150, "e a") + note(150, 143, "H2 uses H1", "middle", "s")),
        (3, node(90, 150, "ok") + note(90, 176, "frozen", "middle", "k")),
        (4, node(210, 150, "ok") + note(210, 176, "frozen", "middle", "k")),
        (5, edge(96, 186, 142, 207) + edge(204, 186, 158, 207) + node(150, 215, "ok")
            + note(166, 219, "full file", "start")),
    ]),
]

def keyframes():
    css = []
    for s in range(1, STEPS):
        p = s / LOOP * 100
        css.append(f"@keyframes k{s}{{0%,{p:.1f}%{{opacity:0}}{p + 2.5:.1f}%,95%{{opacity:1}}100%{{opacity:0}}}}"
                   f".s{s}{{animation:k{s} {LOOP}s linear infinite}}")
    return "".join(css)

STYLE = f"""
text{{font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Helvetica,Arial,sans-serif;fill:#24292f}}
.t{{font-size:15px;font-weight:600;text-anchor:middle}} .u{{font-size:11.5px;fill:#57606a;text-anchor:middle}}
.l{{font-size:11px;fill:#57606a}} .s{{font-size:10px;fill:#57606a}} .k{{font-size:10.5px;fill:{COL['sel']};font-weight:600}}
.o{{font-size:13px;fill:#24292f}} .m{{font-size:12px;fill:#fff;font-weight:700;text-anchor:middle}}
.p{{font-size:11px;fill:#fff;font-weight:600;text-anchor:middle}}
.e{{stroke:{COL['edge']};stroke-width:1.6}} .r{{stroke-width:2.2}} .d{{stroke-dasharray:4 3}}
.sel{{stroke:{COL['sel']};stroke-width:3}} .a{{stroke-dasharray:3 3;marker-end:url(#arr)}}
.b{{fill:none;stroke:{COL['sel']};stroke-width:1.6;stroke-dasharray:5 3;marker-end:url(#arrb)}}
{keyframes()}
@media (prefers-reduced-motion:reduce){{g{{animation:none!important}}}}
"""

def legend(y):
    items = [("task", "task (original file)"), ("compile", "rejected / does not compile"),
             ("proof", "compiles, proof fails"), ("ok", "verified full file")]
    out, x = [], 40
    for kind, text in items:
        out.append(node(x, y, kind, r=8) + f'<text x="{x + 14}" y="{y + 4}" class="l">{text}</text>')
        x += 195
    out.append(plan(x + 25, y, "planner call"))
    return "".join(out)

def build():
    parts = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
             f'role="img" aria-label="How six proof-search methods spend their calls">',
             f"<style>{STYLE}</style>",
             '<defs><marker id="arr" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto">'
             f'<path d="M0 0L8 4L0 8z" fill="{COL["edge"]}"/></marker>'
             '<marker id="arrb" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto">'
             f'<path d="M0 0L8 4L0 8z" fill="{COL["sel"]}"/></marker></defs>',
             f'<rect width="{W}" height="{H}" fill="#ffffff"/>']
    for i, (title, sub, elems) in enumerate(PANELS):
        x = GAP + (i % 3) * (PW + GAP)
        y = 10 + (i // 3) * (PH + 12)
        parts.append(f'<g transform="translate({x},{y})">'
                     f'<rect width="{PW}" height="{PH}" rx="10" fill="#f6f8fa" stroke="#d0d7de"/>'
                     f'<text x="{PW / 2}" y="24" class="t">{title}</text>'
                     f'<text x="{PW / 2}" y="41" class="u">{sub}</text>')
        for step, svg in elems:
            parts.append(f'<g class="s{step}">{svg}</g>' if step else svg)
        parts.append("</g>")
    parts.append(f'<g transform="translate(0,{H - 22})">{legend(0)}</g></svg>')
    return "\n".join(parts)

Path(__file__).with_suffix(".svg").write_text(build() + "\n")
