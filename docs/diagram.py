"""Shared primitives for the animated README figures in docs/.

Each panel lists (step, svg) pairs. Step 0 is always visible; step k fades in at
k/LOOP of the loop, and all panels advance together. CSS keyframes animate in
GitHub's README image view; with reduced motion the final frame is shown.
"""

COL = {"task": "#3b3f45", "open": "#ffffff", "compile": "#a3a8ae", "proof": "#e9a53a",
       "ok": "#2f9e5d", "plan": "#4c6ef5", "edge": "#8a9097", "sel": "#4c6ef5",
       "cache": "#8250df"}
MARK = {"compile": "✗", "proof": "✗", "ok": "✓", "task": "T"}


def node(x, y, kind, label=None, r=11, mark=None):
    out = [f'<circle cx="{x}" cy="{y}" r="{r}" fill="{COL[kind]}" stroke="#555" stroke-width="1"/>']
    text = mark if mark is not None else MARK.get(kind)
    if text:
        out.append(f'<text x="{x}" y="{y + 4}" class="m">{text}</text>')
    if label:
        out.append(f'<text x="{x + r + 5}" y="{y + 4}" class="l" text-anchor="start">{label}</text>')
    return "".join(out)


def plan(x, y, text, color="plan"):
    w = 9 + 6.2 * len(text)
    return (f'<rect x="{x - w / 2}" y="{y - 11}" width="{w}" height="22" rx="6" fill="{COL[color]}"/>'
            f'<text x="{x}" y="{y + 4}" class="p">{text}</text>')


def edge(x1, y1, x2, y2, cls="e"):
    return f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" class="{cls}"/>'


def note(x, y, text, anchor="middle", cls="l"):
    return f'<text x="{x}" y="{y}" class="{cls}" text-anchor="{anchor}">{text}</text>'


def cache(x, y, w, rows, title="cache"):
    """A dashed purple store with a header and one line per entry; (x, y) is the top-left."""
    h = 26 + 16 * len(rows)
    out = [f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="8" class="c"/>',
           f'<text x="{x + 10}" y="{y + 17}" class="ch">{title}</text>']
    out += [f'<text x="{x + 10}" y="{y + 36 + 16 * i}" class="cr">{row}</text>'
            for i, row in enumerate(rows)]
    return "".join(out)


def keyframes(steps, loop):
    css = []
    for s in range(1, steps):
        p = s / loop * 100
        css.append(f"@keyframes k{s}{{0%,{p:.1f}%{{opacity:0}}{p + 2.5:.1f}%,95%{{opacity:1}}100%{{opacity:0}}}}"
                   f".s{s}{{animation:k{s} {loop}s linear infinite}}")
    return "".join(css)


def style(steps, loop):
    return f"""
text{{font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Helvetica,Arial,sans-serif;fill:#24292f}}
.t{{font-size:15px;font-weight:600;text-anchor:middle}} .u{{font-size:11.5px;fill:#57606a;text-anchor:middle}}
.l{{font-size:11px;fill:#57606a}} .s{{font-size:10px;fill:#57606a}} .k{{font-size:10.5px;fill:{COL['sel']};font-weight:600}}
.o{{font-size:13px;fill:#24292f}} .m{{font-size:12px;fill:#fff;font-weight:700;text-anchor:middle}}
.p{{font-size:11px;fill:#fff;font-weight:600;text-anchor:middle}}
.e{{stroke:{COL['edge']};stroke-width:1.6}} .r{{stroke-width:2.2}} .d{{stroke-dasharray:4 3}}
.sel{{stroke:{COL['sel']};stroke-width:3}} .a{{stroke-dasharray:3 3;marker-end:url(#arr)}}
.b{{fill:none;stroke:{COL['sel']};stroke-width:1.6;stroke-dasharray:5 3;marker-end:url(#arrb)}}
.cw{{fill:none;stroke:{COL['cache']};stroke-width:1.6;stroke-dasharray:5 3;marker-end:url(#arrc)}}
.c{{fill:#fbf7ff;stroke:{COL['cache']};stroke-width:1.4;stroke-dasharray:5 3}}
.ch{{font-size:11px;font-weight:700;fill:{COL['cache']}}} .cr{{font-size:10.5px;fill:#24292f}}
.kc{{font-size:10.5px;fill:{COL['cache']};font-weight:600}}
{keyframes(steps, loop)}
@media (prefers-reduced-motion:reduce){{g{{animation:none!important}}}}
"""


def marker(name, color):
    return (f'<marker id="{name}" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" '
            f'markerHeight="7" orient="auto"><path d="M0 0L8 4L0 8z" fill="{color}"/></marker>')


def build(panels, *, width, height, columns, panel_width, panel_height, gap, legend,
          label, steps, loop):
    parts = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" '
             f'width="{width}" height="{height}" role="img" aria-label="{label}">',
             f"<style>{style(steps, loop)}</style>",
             "<defs>" + marker("arr", COL["edge"]) + marker("arrb", COL["sel"])
             + marker("arrc", COL["cache"]) + "</defs>",
             f'<rect width="{width}" height="{height}" fill="#ffffff"/>']
    for i, (title, sub, elems) in enumerate(panels):
        x = gap + (i % columns) * (panel_width + gap)
        y = 10 + (i // columns) * (panel_height + 12)
        parts.append(f'<g transform="translate({x},{y})">'
                     f'<rect width="{panel_width}" height="{panel_height}" rx="10" fill="#f6f8fa" stroke="#d0d7de"/>'
                     f'<text x="{panel_width / 2}" y="24" class="t">{title}</text>'
                     f'<text x="{panel_width / 2}" y="41" class="u">{sub}</text>')
        for step, svg in elems:
            parts.append(f'<g class="s{step}">{svg}</g>' if step else svg)
        parts.append("</g>")
    parts.append(f'<g transform="translate(0,{height - 22})">{legend}</g></svg>')
    return "\n".join(parts)


def legend(extra=""):
    items = [("task", "task (original file)"), ("compile", "rejected / does not compile"),
             ("proof", "compiles, proof fails"), ("ok", "verified")]
    out, x = [], 40
    for kind, text in items:
        out.append(node(x, 0, kind, r=8) + f'<text x="{x + 14}" y="4" class="l">{text}</text>')
        x += 180
    return "".join(out) + extra.format(x=x)
