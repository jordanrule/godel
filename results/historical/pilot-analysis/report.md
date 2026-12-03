# Original pilot attempt analysis

The paired held-out test solved **0/12 for both models**. Learned-example regeneration solved 3/4, separately reported in `../train-sanity/`.

![Attempt outcomes](attempts.svg)

![Repair transitions](transitions.svg)

Repairs reached Verus less often: base 6 to 4, trained 5 to 2 attempts. Guard rejection includes conservative macro filtering and AST parse failures, not just genuinely unsafe edits. These are descriptive counts, not a causal test.

![Training loss](loss.svg)

Loss measures supervised completion prediction, not verified proof quality. This plot uses all 256 recorded steps; learned-example success is not held-out credit.
