# Run catalog

Results were reset in December 2026. Every run here uses the hosted OpenRouter
path (`configs/qwen-openrouter.json`, or `configs/qwen-openrouter-24.json` for the 24-call budget) and is an immutable directory with its own
`provenance.json`, `implementation/` code snapshot, raw per-task events and
report. Never edit or rerun into an existing directory. All task selections are
exposed development data, not held-out sets.

| Run | Sample | Methods | Result |
|---|---|---|---|
| [`dev18-methods-combined`](dev18-methods-combined/README.md) (raw runs `dev18-methods-r1`, `-r2`, `-r3`) | `data/dev18`, 3 repeats | direct, restart-repair, best-of-n, bestfs, mcts, hierarchical, template-search | 14/378 task-runs, 4 distinct tasks; best-of-n 5/54, restart-repair, bestfs, mcts 3/54 each, others 0; $0.81 |
| [`dev18-search24-combined`](dev18-search24-combined/README.md) (raw runs `dev18-search24-r1`, `-r2`, `-r3`) | `data/dev18`, 3 repeats, 24-call budget | restart-repair, bestfs, mcts | 11/162 task-runs; bestfs 7/54, restart-repair 3/54, mcts 1/54; $1.76 |

Each report has per-family scores, per-role model work and cost, candidate
outcomes, and search-work and trajectory graphs. A `proof.rs` file exists only for a
verified full-file solve, and unsolved tasks have `first_solve: null`.
