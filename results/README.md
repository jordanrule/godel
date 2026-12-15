# Run catalog

Each directory is an immutable run with its own `provenance.json`,
`implementation/` code snapshot, raw per-task events and report. Do not edit or
rerun into an existing directory. Hosted and historical locally served runs are
separate comparisons and are never pooled. All task selections are exposed
development data, not held-out sets. The [README](../README.md) summarizes what
these runs show.

## Current: hosted Qwen3-Coder-30B-A3B (OpenRouter)

| Run | Sample | Methods | Result |
|---|---|---|---|
| [`qwen-openrouter-direct18-v1`](qwen-openrouter-direct18-v1/README.md) | 18 stratified | direct | 0/18, 16 calls, $0.012, 33 s end to end |

## Historical: locally served Qwen3-Coder-30B-A3B (Q4_K_M, Apple M3 Pro)

These runs cannot be repeated with the current code, which no longer has a local
serving path. Each run's `implementation/` directory has the code that produced it.

| Run | Sample | Methods | Result |
|---|---|---|---|
| [`qwen/`](qwen/) | 24 size-filtered (≤12k chars), 8 calls | best-of-n, bestfs, mcts, hierarchical, best-of-n without retrieval | 2, 2, 2, 0, 2 of 24; all solves IronKV |
| [`qwen-big/`](qwen-big/) | same 24, 24 calls | best-of-n, bestfs, mcts, hierarchical | 3, 2, 3, 0 of 24; first Node Replication solve |
| [`qwen-oneshot/`](qwen-oneshot/) | same 24, 1 attempt after a planner call | best-of-n | 1/24 |
| [`qwen-stratified18-v2`](qwen-stratified18-v2/README.md) | 18 stratified, 6 calls | direct, best-of-n, restart-repair | 1, 0, 0 of 18 |
| [`qwen-improvements18-v5`](qwen-improvements18-v5/report.md) | 18 stratified | one-component ladder (direct, restart-repair) | 0–1 of 18 per arm; **canonical ladder** |
| [`qwen-template18-v1`](qwen-template18-v1/report/report.md) | 18 stratified | template-search (no model) | 0/18 |
| `qwen-improvements18-v4` | 18 stratified | ladder | Superseded: same-named impl methods resolved to the wrong AST target |
| `qwen-improvements18-v3` | 18 stratified | ladder | Superseded and incomplete (stopped during the `context` arm) |
| [`qwen-iteration-v2`](qwen-iteration-v2/README.md) | n/a | n/a | Diagnostic catalog: the "inference errors" in `qwen-big` were task deadlines |
| [`local-environment-restoration`](local-environment-restoration/README.md), `qwen-local-restoration-smoke`, `qwen-local-restoration-guided-smoke` | synthetic | n/a | Environment checks; not benchmark results |

## Historical: protocol pilots (DeepSeek-R1-Distill-Qwen-7B)

| Run | Sample | Result |
|---|---|---|
| [`r1-ds12`](r1-ds12/report/report.md) | 12 tasks, 4 per family | 0/12 for every method; no proposal reached Z3 |
| [`r1-ds12-constrained`](r1-ds12-constrained/report/report.md) | same 12, schema-constrained follow-up (development work, not a decoder ablation) | 0/12 for every method |

## Reading a run

Each report has per-family scores, per-role model work, candidate outcomes and
search-work and trajectory graphs. Task directories keep raw candidates,
prompts and responses, diagnostics, `events.jsonl` and `summary.json`. A
`proof.rs` file exists only for a verified full-file solve, and unsolved tasks have
`first_solve: null`. Every reported solve passed the AST guard and unrestricted
full-file Verus with exit status 0, nonzero obligations and zero errors.
