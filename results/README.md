# Run catalog

Results were reset in December 2026. Every run here uses the hosted OpenRouter
path with the run config recorded in its provenance, and is an immutable directory with its own
`provenance.json`, `implementation/` code snapshot, raw per-task events and
report. Never edit or rerun into an existing directory. All task selections are
exposed development data, not held-out sets.

| Run | Sample | Methods | Result |
|---|---|---|---|
| [`dev18-methods-combined`](dev18-methods-combined/README.md) (raw runs `dev18-methods-r1`, `-r2`, `-r3`) | `data/dev18`, 3 repeats, Qwen3-Coder-30B | direct, restart-repair, best-of-n, bestfs, mcts, hierarchical, template-search | 14/378 task-runs, 4 distinct tasks; best-of-n 5/54, restart-repair, bestfs, mcts 3/54 each, others 0; $0.81 |
| [`dev18-search24-combined`](dev18-search24-combined/README.md) (raw runs `dev18-search24-r1`, `-r2`, `-r3`) | `data/dev18`, 3 repeats, Qwen3-Coder-30B, 24-call budget | restart-repair, bestfs, mcts | 11/162 task-runs; bestfs 7/54, restart-repair 3/54, mcts 1/54; $1.76 |
| [`screen-combined`](screen-combined/README.md) (raw runs `screen-<model>-<6\|24>-r1..r3`) | `data/dev18`, 3 repeats, 4 models | direct, best-of-n (6 calls), bestfs (24 calls) | DeepSeek V4.1 Flash 16/17/23 of 54, 11 tasks, $0.67; GLM-5.3-Flash 9/17/19; Qwen4-35B 4/3/4; Qwen3-Coder 1/2/6; $3.53 total |
| [`deepseek-methods-combined`](deepseek-methods-combined/README.md) (raw runs `deepseek-methods-r1`, `-r2`, `-r3`) | `data/dev18`, 3 repeats, DeepSeek V4.1 Flash | direct, restart-repair, best-of-n, bestfs, mcts, hierarchical, template-search | 103/378 task-runs, 11 distinct tasks; restart-repair 24/54, mcts 21, best-of-n 18, bestfs 16, direct 14, hierarchical 10, template 0; $1.00 |
| [`deepseek-recover-combined`](deepseek-recover-combined/README.md) (raw runs `deepseek-recover-r1..r3`; ledger `deepseek-recover-steps`) | `data/dev18`, 3 repeats, DeepSeek, 6 calls, truncation recovery + hierarchy replanning | direct, restart-repair, best-of-n, bestfs, mcts, hierarchical | 125/324 task-runs, 13 distinct tasks; restart-repair 28/54, best-of-n 27, mcts 22, bestfs 20, direct 15, hierarchical 13; $1.12 |
| [`deepseek-search24-combined`](deepseek-search24-combined/README.md) (raw runs `deepseek-search24-r1..r3`; ledger `deepseek-search24-steps`) | `data/dev18`, 3 repeats, DeepSeek, 24 calls | restart-repair, bestfs, mcts (hierarchical arm superseded by a bug; see its README) | restart-repair 30/54, bestfs 29, mcts 27; $1.25 for the valid arms ($1.86 in total) |
| [`deepseek-hier24-combined`](deepseek-hier24-combined/README.md) (raw runs `deepseek-hier24-r1..r3`; ledger `deepseek-hier24-steps`) | `data/dev18`, 3 repeats, DeepSeek, 24 calls, fixed helper proving | hierarchical | 24/54, 8 distinct tasks; $0.56 |
| [`guard-counterfactual`](guard-counterfactual/README.md) | Stored DeepSeek candidates the old macro rule rejected | Offline re-judging, no model calls | 806 rejected → 680 pass the fixed guard, 167 verified full-file proofs; 82 unsolved task-runs had one |
| [`deepseek-guardfix-combined`](deepseek-guardfix-combined/README.md) (raw runs `deepseek-guardfix-r1..r3`; ledger `deepseek-guardfix-steps`) | `data/dev18`, 3 repeats, DeepSeek, 6 calls, fixed guard | direct, restart-repair, best-of-n, bestfs, mcts, hierarchical | 151/324 task-runs, 15 distinct tasks; restart-repair 35/54, mcts 27, bestfs 26, best-of-n 26, direct 21, hierarchical 16; $1.09 |
| [`deepseek-guardfix24-combined`](deepseek-guardfix24-combined/README.md) (raw runs `deepseek-guardfix24-r1..r3`; ledger `deepseek-guardfix24-steps`) | `data/dev18`, 3 repeats, DeepSeek, 24 calls, fixed guard | restart-repair, bestfs, mcts, hierarchical | 143/216 task-runs, 16 distinct tasks; restart-repair 42/54, mcts 37, bestfs 34, hierarchical 30; $1.82 |
| [`deepseek-hierfix24-combined`](deepseek-hierfix24-combined/README.md) (raw runs `deepseek-hierfix24-r1..r3`; ledger `deepseek-hierfix24-steps`) | `data/dev18`, 3 repeats, DeepSeek, 24 calls, first helper-placement fix (superseded: helpers still rejected on impl tasks) | hierarchical, hierarchical-fallback | hierarchical 33/54, hierarchical-fallback 40/54; $0.90 |
| [`deepseek-hierfix24b-combined`](deepseek-hierfix24b-combined/README.md) (raw runs `deepseek-hierfix24b-r1..r3`; ledger `deepseek-hierfix24b-steps`) | `data/dev18`, 3 repeats, DeepSeek, 24 calls, root-level helpers for impl targets | hierarchical, hierarchical-fallback | hierarchical-fallback 43/54, hierarchical 40/54 (restart-repair 42 in `deepseek-guardfix24`; paired p ≥ 0.75); $0.86 |

Obligation-type labels for `data/dev18` are in `data/dev18-obligations`. The
`*-steps` directories are labeled ledgers of every checked proof step
(`python3 -m verus_search steps`); `deepseek-methods-steps` covers the
`deepseek-methods` run.

Each report has per-family scores, per-role model work and cost, candidate
outcomes, and search-work and trajectory graphs. A `proof.rs` file exists only for a
verified full-file solve, and unsolved tasks have `first_solve: null`.
