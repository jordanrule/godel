# Targeted local proof-search experiment

**These are exposed development tasks, not a new held-out benchmark score.**
All four configurations share task inputs, guard, verifier pins, quantization, token cap, temperature, and seed. Direct edits use two attempts without retrieval; search adds pinned-library retrieval and branching under a larger fixed budget.
Constrained JSON/anchor decoding: **True**. Decoder changes reuse the same trained weights; they are not another training run.
Typed library pre-search: up to 32 candidates / 30 seconds, included inside the same per-task deadline. Library solves use zero model calls but do incur verifier work.

| Configuration | Tasks | Solved | First candidate | Model calls | Seconds |
|---|---:|---:|---:|---:|---:|
| base-edits | 12 | 0 | 0 | 24 | 68.2 |
| base-search | 12 | 7 | 3 | 60 | 270.2 |
| trained-edits | 12 | 0 | 0 | 24 | 95.8 |
| trained-search | 12 | 7 | 3 | 53 | 327.0 |

The primary domain is IR/NO distributed-systems development tasks (including no-lemma tasks); algorithm tasks are a secondary regression check.

| Configuration | Distributed solved / selected | Algorithm solved / selected |
|---|---:|---:|
| base-edits | 0 / 8 | 0 / 4 |
| base-search | 6 / 8 | 1 / 4 |
| trained-edits | 0 / 8 | 0 / 4 |
| trained-search | 6 / 8 | 1 / 4 |

| Configuration | Library-only solves | Verifier calls |
|---|---:|---:|
| base-edits | 0 | 1 |
| base-search | 7 | 36 |
| trained-edits | 0 | 12 |
| trained-search | 7 | 56 |

![Solve budget](solve-budget.svg)

![Wall-time budget](solve-time.svg)

![Attempt outcomes](attempts.svg)

![Training loss](loss.svg)

Search success is solve-within-budget, not independent pass@k. Retrieval, branching, and increased calls are bundled here; this experiment does not isolate their causal effects.
Verification counts/errors are search heuristics, not partial proof credit. Only complete guarded Verus passes count.
Training: 144 steps, 36 unique train tasks, 72 initial/repair examples, 541.8 seconds.
Portable JSON includes full provenance and per-attempt diagnostics. Raw source and responses remain in `runs/`.
