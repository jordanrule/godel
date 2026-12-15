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

Each report has per-family scores, per-role model work and cost, candidate
outcomes, and search-work and trajectory graphs. A `proof.rs` file exists only for a
verified full-file solve, and unsolved tasks have `first_solve: null`.
