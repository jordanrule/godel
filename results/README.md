# Qwen3-Coder distributed-systems results

**Local proof synthesis works; these are preliminary development results, not
leaderboard scores or a reliable ranking of search methods.** All current runs
use **Qwen3-Coder-30B-A3B-Instruct, Q4_K_M**, for both planning and coding on an
Apple M3 Pro (36 GB).

The frozen selection contains 24 exposed VeruSAGE-Bench development tasks:
eight each from Anvil, IronKV, and Node Replication, randomly selected after
filtering inputs to at most 12,000 characters. These results do not estimate
full-benchmark coverage. Unknown model pretraining contamination remains possible.

## Measured solves

| Method (with retrieval) | 8-call ceiling | 24-call ceiling |
|---|---:|---:|
| Best-of-N + repair | [2/24 (8.3%)](qwen/best-of-n/report/report.md) | [3/24 (12.5%)](qwen-big/best-of-n/report/report.md) |
| Best-First Search | [2/24 (8.3%)](qwen/bestfs/report/report.md) | [2/24 (8.3%)](qwen-big/bestfs/report/report.md) |
| MCTS | [2/24 (8.3%)](qwen/mcts/report/report.md) | [3/24 (12.5%)](qwen-big/mcts/report/report.md) |
| Hierarchical lemma extraction | [0/24](qwen/hierarchical/report/report.md) | [0/24](qwen-big/hierarchical/report/report.md) |

Additional baselines: [one proof attempt preceded by a planner call](qwen-oneshot/best-of-n/report/report.md)
solved **1/24 (4.2%)**; [8-call Best-of-N without retrieval](qwen/best-of-n-norag/report/report.md)
solved **2/24 (8.3%)**. The first is not an unassisted, vanilla Qwen baseline.

![Preliminary Qwen3-Coder solve rates on 24 development tasks](qwen-preliminary.svg)

All three 8-call searches solved the same two IronKV tasks. At the larger
budget, Best-of-N and MCTS additionally solved Node Replication's
`seq_to_set_equal_rec`. No run solved an Anvil task. Retrieval changed which
tasks Best-of-N solved, but has no demonstrated aggregate benefit here.

## Interpretation and integrity

Every reported solve passed the edit guard and unrestricted full-file Verus/Z3
with exit status 0, nonzero obligations, and zero errors. Helper-only passes
are not solves. Every selected task remains in its run's denominator, including
invalid candidates, context errors, timeouts, and inference failures.

There is one run per setting. The larger setting changes branches, repairs,
output lengths, and wall-time ceilings as well as calls; serving also changed
from one worker/slot to four. Best-of-N, BestFS, and MCTS recorded inference
errors on 1, 11, and 10 tasks respectively at the larger budget, counted as
unsolved. A subsequent raw-event audit found all 22 timed-out calls ended at
the 900-second task deadline, rather than demonstrating a server outage.
Historical reports retain their original labels. These measurements do not
establish statistical superiority or measure a controlled serving speedup.
Sequential search success is not independent-sampling pass@k.

## Frozen 18-task comparison

[`qwen-iteration-v2/`](qwen-iteration-v2/README.md) catalogs the timeout/Anvil
diagnosis and initial implementation. The subsequent
[18-task comparison](qwen-stratified18-v2/README.md) completed with unchanged
frozen settings:

| Method | Solved / selected | Model calls | Verifier calls |
|---|---:|---:|---:|
| Direct | 1/18 (5.6%) | 16 | 29 |
| Best-of-N + repair | 0/18 | 91 | 58 |
| Restart + repair | 0/18 | 86 | 65 |

The sole solve was Node Replication's `element_outside_set`. Two Anvil inputs
exceeded context limits for every method and remain in the denominator. The
two search methods each reached three task deadlines. Generated candidate
failures were dominated by compiler, syntax, and integrity errors.

The new sample covers each family's short/middle/long thirds with no size
filter. Do not compare its percentages directly with the earlier filtered
24-task selection as a controlled regression or improvement. The
[automatic report](qwen-stratified18-v2/report/report.md) retains all 54
task/method outcomes, costs, and trajectories.

## Evidence

Each linked report includes per-family scores, per-role model work, candidate
outcomes, and search-work/trajectory graphs. Run directories retain raw
candidates, prompts/responses, diagnostics, timestamped events, summaries,
and provenance. Unsolved tasks have `first_solve: null`.

Earlier protocol-development pilots remain archived separately in
[`r1-ds12/`](r1-ds12/report/report.md) and
[`r1-ds12-constrained/`](r1-ds12-constrained/report/report.md), with their
original model identities, reports, and implementation snapshots unchanged.
They are not Qwen3-Coder runs and are not pooled with the results above.
[REPRODUCE.md](../REPRODUCE.md#current-qwen3-coder-iteration) documents the new
Qwen iteration separately from historical pilots. Historical Qwen settings are in
[`configs/qwen-p4.json`](../configs/qwen-p4.json) and
[`configs/qwen-big-p4.json`](../configs/qwen-big-p4.json).

The root [README](../README.md) summarizes the current experiment.
