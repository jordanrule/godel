"""Generate docs/proof-caching.svg: where simple caches of checked proof steps can help.

Panels: the verdict cache every method already uses; sharing proved lemmas across
bestfs branches (proposed); keeping proved helpers across hierarchical replanning
(implemented as the `hierarchy_replan` feature); and a cross-family library of labeled
steps (future, held-out families only). The trees are illustrative, not traces.
Run: python3 docs/proof-caching.py
"""
from pathlib import Path

import diagram
from diagram import cache, edge, node, note, plan

W, H, PW, PH, GAP = 960, 580, 460, 250, 13
STEPS, LOOP = 6, 10.0


def lemma(x, y, name="L"):
    """A small verified helper lemma attached to a candidate."""
    return (f'<circle cx="{x}" cy="{y}" r="8" fill="{diagram.COL["ok"]}" stroke="#555"/>'
            f'<text x="{x}" y="{y + 3.5}" class="m" style="font-size:9.5px">{name}</text>')


PANELS = [
    ("verdict cache", "in use today: each checked file is keyed by its hash", [
        (0, node(55, 140, "task")),
        (1, edge(66, 133, 129, 87) + edge(66, 147, 129, 193)
            + node(140, 80, "proof", "a") + node(140, 200, "compile", "b")),
        (2, cache(300, 110, 140, ["a  → proof fails", "b  → rejected"], "verdicts")
            + '<path d="M165 80 Q240 75 296 118" class="cw"/>'
            + '<path d="M165 200 Q240 205 296 162" class="cw"/>'),
        (3, edge(149, 88, 222, 133, "e r") + node(230, 140, "open") + note(230, 145, "=", "middle", "o")
            + note(230, 166, "same file as b")),
        (4, '<path d="M296 140 L246 140" class="cw"/>'
            + note(370, 186, "hit: reuse verdict,", "middle", "kc")
            + note(370, 199, "no verifier call", "middle", "kc")
            + note(230, 236, "MCTS also shares a verdict when two paths reach the same file", "middle", "s")),
    ]),
    ("bestfs: share proved lemmas across branches", "proposed · within one task's search", [
        (0, node(45, 140, "task")),
        (1, edge(56, 133, 129, 97) + edge(56, 147, 129, 183)
            + node(140, 90, "proof", "A") + node(140, 190, "proof", "B")),
        (2, edge(151, 90, 219, 90, "e r") + node(230, 90, "proof") + lemma(248, 74)
            + note(230, 118, "target fails, but lemma L verified")),
        (3, cache(330, 60, 115, ["L: proved lemma"], "lemmas")
            + '<path d="M258 72 Q290 60 326 72" class="cw"/>'),
        (4, '<path d="M380 103 Q360 175 252 188" class="cw"/>' + note(390, 140, "offer L", "start", "kc")),
        (5, edge(151, 190, 229, 190, "e r") + node(240, 190, "ok") + note(240, 220, "B + L verifies")),
    ]),
    ("hierarchical: keep proved helpers when replanning", "implemented: hierarchy_replan", [
        (0, node(40, 140, "task")),
        (1, plan(110, 82, "plan 1") + edge(51, 133, 92, 93)
            + edge(110, 93, 85, 124) + edge(110, 93, 140, 124)
            + node(85, 135, "ok", "H1") + node(140, 135, "proof", "H2")),
        (2, cache(195, 115, 95, ["H1 (frozen)"], "proved")
            + '<path d="M97 150 Q150 185 205 160" class="cw"/>'),
        (3, plan(360, 82, "plan 2") + note(360, 64, "knows H1; H2 failed", "middle", "s")
            + '<path d="M290 128 Q320 105 340 94" class="cw"/>'
            + edge(360, 93, 380, 124) + node(380, 135, "ok", "H3")),
        (4, edge(242, 158, 318, 197) + edge(380, 146, 342, 197) + node(330, 205, "ok", "full file")),
        (5, note(230, 238, "plan 2 adds only what is missing; H1 is never re-proved", "middle", "s")),
    ]),
    ("labeled step library across families", "future · needs a held-out family", [
        (0, note(110, 66, "steps.jsonl (families A, B)", "middle", "kc")),
        (1, cache(20, 76, 180, ["collection: set ↔ map insert ✓",
                                "marshalling: injectivity ✓",
                                "temporal: leads_to step ✓"], "labeled steps")),
        (2, '<path d="M204 118 Q250 105 292 118" class="cw"/>'
            + note(250, 100, "by obligation type", "middle", "kc")),
        (3, node(310, 125, "task") + note(310, 155, "family C task", "middle", "l")
            + note(310, 168, "(held out)", "middle", "s")),
        (4, edge(321, 125, 389, 125, "e r") + node(400, 125, "ok")),
        (5, note(230, 215, "a task's own solution never feeds back into it;", "middle", "s")
            + note(230, 229, "score only on families the library was not built from", "middle", "s")),
    ]),
]

LEGEND = diagram.legend(
    '<rect x="{x}" y="-9" width="40" height="18" rx="5" class="c"/>'
    '<text x="{x}" dx="48" y="4" class="l">cache</text>')

Path(__file__).with_suffix(".svg").write_text(diagram.build(
    PANELS, width=W, height=H, columns=2, panel_width=PW, panel_height=PH, gap=GAP,
    legend=LEGEND, label="Where simple caches of checked proof steps can help",
    steps=STEPS, loop=LOOP) + "\n")
