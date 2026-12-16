# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-recover-r2 / direct | 6/18 | 20 | 69338 | 30 | 976.7 |
| deepseek-recover-r2 / restart-repair | 10/18 | 55 | 195260 | 47 | 2374.8 |
| deepseek-recover-r2 / best-of-n | 9/18 | 68 | 228863 | 44 | 2885.8 |
| deepseek-recover-r2 / bestfs | 7/18 | 71 | 231842 | 44 | 2986.3 |
| deepseek-recover-r2 / mcts | 8/18 | 74 | 195610 | 38 | 2562.5 |
| deepseek-recover-r2 / hierarchical | 4/18 | 93 | 269665 | 42 | 3511.7 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-recover-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-recover-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-recover-r2 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-recover-r2 / direct | coder | 20 | 59292 | 69338 | 62283 | 0 |
| deepseek-recover-r2 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-recover-r2 / restart-repair | coder | 55 | 159865 | 195260 | 173006 | 0 |
| deepseek-recover-r2 / best-of-n | planner | 16 | 42078 | 33760 | 29493 | 0 |
| deepseek-recover-r2 / best-of-n | coder | 52 | 166692 | 195103 | 171881 | 0 |
| deepseek-recover-r2 / bestfs | planner | 19 | 49956 | 41518 | 36364 | 0 |
| deepseek-recover-r2 / bestfs | coder | 52 | 147997 | 190324 | 171934 | 0 |
| deepseek-recover-r2 / mcts | planner | 27 | 82502 | 36939 | 30340 | 0 |
| deepseek-recover-r2 / mcts | coder | 47 | 144281 | 158671 | 141207 | 0 |
| deepseek-recover-r2 / hierarchical | planner | 31 | 88791 | 114665 | 101519 | 0 |
| deepseek-recover-r2 / hierarchical | coder | 62 | 173203 | 155000 | 139579 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-recover-r2 / direct | Anvil | 2/6 |
| deepseek-recover-r2 / direct | IronKV | 1/6 |
| deepseek-recover-r2 / direct | NodeReplication | 3/6 |
| deepseek-recover-r2 / restart-repair | Anvil | 4/6 |
| deepseek-recover-r2 / restart-repair | IronKV | 3/6 |
| deepseek-recover-r2 / restart-repair | NodeReplication | 3/6 |
| deepseek-recover-r2 / best-of-n | Anvil | 3/6 |
| deepseek-recover-r2 / best-of-n | IronKV | 2/6 |
| deepseek-recover-r2 / best-of-n | NodeReplication | 4/6 |
| deepseek-recover-r2 / bestfs | Anvil | 2/6 |
| deepseek-recover-r2 / bestfs | IronKV | 2/6 |
| deepseek-recover-r2 / bestfs | NodeReplication | 3/6 |
| deepseek-recover-r2 / mcts | Anvil | 3/6 |
| deepseek-recover-r2 / mcts | IronKV | 2/6 |
| deepseek-recover-r2 / mcts | NodeReplication | 3/6 |
| deepseek-recover-r2 / hierarchical | Anvil | 3/6 |
| deepseek-recover-r2 / hierarchical | IronKV | 0/6 |
| deepseek-recover-r2 / hierarchical | NodeReplication | 1/6 |

## Failures and coverage

- deepseek-recover-r2 / direct: `{"context_limit": 2, "solved": 6, "unsolved": 10}`
  Candidate outcomes: `{"compiler_failed": 4, "proof_failed": 20, "unsafe_edit": 4, "verified": 6}`
- deepseek-recover-r2 / restart-repair: `{"context_limit": 2, "model_budget": 2, "solved": 10, "unsolved": 4}`
  Candidate outcomes: `{"compiler_failed": 11, "proof_failed": 26, "unsafe_edit": 15, "verified": 10}`
- deepseek-recover-r2 / best-of-n: `{"context_limit": 2, "invalid_candidate": 1, "model_budget": 3, "solved": 9, "unsolved": 3}`
  Candidate outcomes: `{"compiler_failed": 13, "proof_failed": 22, "unsafe_edit": 13, "verified": 9}`
- deepseek-recover-r2 / bestfs: `{"context_limit": 2, "invalid_plan": 1, "model_budget": 6, "solved": 7, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 13, "proof_failed": 24, "unsafe_edit": 11, "verified": 7}`
- deepseek-recover-r2 / mcts: `{"context_limit": 2, "model_budget": 4, "solved": 8, "unsolved": 4}`
  Candidate outcomes: `{"compiler_failed": 7, "proof_failed": 23, "syntax_failed": 1, "unsafe_edit": 13, "verified": 8}`
- deepseek-recover-r2 / hierarchical: `{"context_limit": 2, "model_budget": 12, "solved": 4}`
  Candidate outcomes: `{"compiler_failed": 7, "helper_verified": 10, "proof_failed": 21, "syntax_failed": 4, "unsafe_edit": 10, "verified": 4}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 16 | 9 | 56.2% | 0 |
| restart-repair | 44 | 19 | 43.2% | 1 |
| best-of-n | 39 | 14 | 35.9% | 1 |
| bestfs | 37 | 14 | 37.8% | 0 |
| mcts | 34 | 14 | 41.2% | 2 |
| hierarchical | 38 | 18 | 47.4% | 4 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-recover-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
Family-balanced samples describe this development selection, not the task-weighted full-pool success rate. Context-limited tasks remain selected.

## Coverage of the original distributed-system pool

- Anvil: 6/167 selected.
- IronKV: 6/118 selected.
- NodeReplication: 6/29 selected.

## Plots

![solved_percent](solved_percent.svg)
![solve-calls](solve-calls.svg)
![search-work](search-work.svg)
![calls](calls.svg)
![output_tokens](output_tokens.svg)
![verifier_calls](verifier_calls.svg)
![seconds](seconds.svg)

## Search behavior

Policy iterations have different units: BestFS frontier expansions, MCTS selection/expansion/rollout cycles, best-of-N restarts, hierarchical helper/integration attempts, or typed-library candidates. Compare model and verifier calls for a common cost axis. Branch work counts extra proposal attempts from a previously proposed source, including duplicates/invalid outputs; it is not the number of unique verified children.

[Per-task search trajectory diagrams](traces.md)

| Method | Iterations | Proposals | Extra sibling attempts | Max depth | Max fan-out |
|---|---:|---:|---:|---:|---:|
| direct | 18 | 18 | 0 | 1 | 1 |
| restart-repair | 37 | 49 | 19 | 2 | 3 |
| best-of-n | 32 | 44 | 16 | 2 | 3 |
| bestfs | 25 | 42 | 24 | 2 | 3 |
| mcts | 32 | 41 | 14 | 2 | 3 |
| hierarchical | 89 | 63 | 29 | 4 | 4 |
