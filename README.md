# Local Verus proof search

**DeepSeek-R1-Distill-Qwen-7B (Q4_K_M)**, served locally with llama.cpp, attempting
Verus/Z3 proofs on distributed-systems tasks. No fine-tuning or second model.

## Measured results -- December 3, 2026

The same **12 tasks**: four each from Anvil, IronKV, and Node Replication.
An initial pass allowed 105 seconds/task/method; an exploratory follow-up used
constrained final JSON and 60 seconds. Compare methods **within** a pass.

| Method | Initial solves | Constrained solves | Constrained model calls | Generated files checked |
|---|---:|---:|---:|---:|
| Best-First | 0/12 | 0/12 | 28 | 7 |
| MCTS | 0/12 | 0/12 | 28 | 7 |
| Best-of-N + repair | 0/12 | 0/12 | 27 | 4 |
| Hierarchical lemmas | 0/12 | 0/12 | 24 | 4 |
| Library-only control | 0/12 | 0/12 | 0 | 40 |

**Finding:** constrained decoding produced more checkable source files, but all
22 neural candidates failed syntax/integrity checks before Z3. Timeouts also
limited search. **This pilot does not establish a ranking of search methods.**
There are no iterations-to-solve to report; unsolved tasks are not partial wins.

![Observed model-call attempts by method](results/r1-ds12-constrained/report/calls.svg)

[Iterations and branching](results/r1-ds12-constrained/report/search-work.svg) ·
[Per-task search trajectories](results/r1-ds12-constrained/report/traces.md) ·
[Solve/call curves](results/r1-ds12-constrained/report/solve-calls.svg) ·
[Full results and caveats](results/README.md)

Both passes used **87.6 minutes of recorded search** on a 36 GiB Apple M3 Pro,
within the two-hour total budget; one model download used 4.36 GiB.
All selected tasks remain in the denominator, including one oversized input.
These are exposed development tasks, not a held-out or whole-suite score.

**[Reproduce results, model/tool pins, and graph definitions](REPRODUCE.md).**
