"""Generate docs/search-methods.svg: an animated side-by-side sketch of the search methods.

The SVG reveals each method's steps in sync on an 11-second loop (CSS keyframes,
so it animates in GitHub's README image view). With reduced motion the final
frame is shown. The trees are illustrative, not traces from a run.
Run: python3 docs/search-methods.py
"""
from pathlib import Path

import diagram
from diagram import edge, node, note, plan

W, H, PW, PH, GAP = 960, 600, 300, 262, 15
STEPS, LOOP = 7, 11.0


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

LEGEND = diagram.legend(diagram.plan(745, 0, "planner call"))

Path(__file__).with_suffix(".svg").write_text(diagram.build(
    PANELS, width=W, height=H, columns=3, panel_width=PW, panel_height=PH, gap=GAP,
    legend=LEGEND, label="How six proof-search methods spend their calls",
    steps=STEPS, loop=LOOP) + "\n")
