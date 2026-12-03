# Targeted local proof-search experiment

**These are exposed development tasks, not a new held-out benchmark score.**
All four configurations share task inputs, guard, verifier pins, quantization, token cap, temperature, and seed. Direct edits use two attempts without retrieval; search adds pinned-library retrieval and branching under a larger fixed budget.
Constrained JSON/anchor decoding: **True**. Decoder changes reuse the same trained weights; they are not another training run.

| Configuration | Tasks | Solved | First attempt | Calls | Seconds |
|---|---:|---:|---:|---:|---:|
| base-edits | 12 | 0 | 0 | 24 | 69.6 |
| base-search | 12 | 0 | 0 | 144 | 488.8 |
| trained-edits | 12 | 0 | 0 | 24 | 114.3 |
| trained-search | 12 | 0 | 0 | 137 | 663.8 |

The primary domain is IR/NO distributed-systems development tasks (including no-lemma tasks); algorithm tasks are a secondary regression check.

| Configuration | Distributed solved / selected | Algorithm solved / selected |
|---|---:|---:|
| base-edits | 0 / 8 | 0 / 4 |
| base-search | 0 / 8 | 0 / 4 |
| trained-edits | 0 / 8 | 0 / 4 |
| trained-search | 0 / 8 | 0 / 4 |

![Solve budget](solve-budget.svg)

![Wall-time budget](solve-time.svg)

![Attempt outcomes](attempts.svg)

![Training loss](loss.svg)

Search success is solve-within-budget, not independent pass@k. Retrieval, branching, and increased calls are bundled here; this experiment does not isolate their causal effects.
Verification counts/errors are search heuristics, not partial proof credit. Only complete guarded Verus passes count.
Training: 144 steps, 36 unique train tasks, 72 initial/repair examples, 541.8 seconds.
Portable JSON includes full provenance and per-attempt diagnostics. Raw source and responses remain in `runs/`.
