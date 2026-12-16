# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-guardfix24-r2 / restart-repair | 13/18 | 87 | 313037 | 71 | 2713.6 |
| deepseek-guardfix24-r2 / bestfs | 13/18 | 150 | 470893 | 100 | 4079.8 |
| deepseek-guardfix24-r2 / mcts | 13/18 | 151 | 353643 | 81 | 3085.1 |
| deepseek-guardfix24-r2 / hierarchical | 11/18 | 213 | 599581 | 104 | 4925.4 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-guardfix24-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix24-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-guardfix24-r2 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix24-r2 / restart-repair | coder | 87 | 270748 | 313037 | 275474 | 0 |
| deepseek-guardfix24-r2 / bestfs | planner | 29 | 87532 | 57601 | 48211 | 0 |
| deepseek-guardfix24-r2 / bestfs | coder | 121 | 403443 | 413292 | 363293 | 0 |
| deepseek-guardfix24-r2 / mcts | planner | 59 | 182331 | 97355 | 79921 | 0 |
| deepseek-guardfix24-r2 / mcts | coder | 92 | 317018 | 256288 | 216557 | 0 |
| deepseek-guardfix24-r2 / hierarchical | planner | 34 | 101697 | 129726 | 111784 | 0 |
| deepseek-guardfix24-r2 / hierarchical | coder | 179 | 570381 | 469855 | 408383 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-guardfix24-r2 / restart-repair | Anvil | 3/6 |
| deepseek-guardfix24-r2 / restart-repair | IronKV | 4/6 |
| deepseek-guardfix24-r2 / restart-repair | NodeReplication | 6/6 |
| deepseek-guardfix24-r2 / bestfs | Anvil | 3/6 |
| deepseek-guardfix24-r2 / bestfs | IronKV | 5/6 |
| deepseek-guardfix24-r2 / bestfs | NodeReplication | 5/6 |
| deepseek-guardfix24-r2 / mcts | Anvil | 3/6 |
| deepseek-guardfix24-r2 / mcts | IronKV | 5/6 |
| deepseek-guardfix24-r2 / mcts | NodeReplication | 5/6 |
| deepseek-guardfix24-r2 / hierarchical | Anvil | 3/6 |
| deepseek-guardfix24-r2 / hierarchical | IronKV | 2/6 |
| deepseek-guardfix24-r2 / hierarchical | NodeReplication | 6/6 |

## Failures and coverage

- deepseek-guardfix24-r2 / restart-repair: `{"context_limit": 2, "invalid_candidate": 1, "model_budget": 1, "solved": 13, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 24, "proof_failed": 34, "syntax_failed": 6, "unsafe_edit": 5, "verified": 13}`
- deepseek-guardfix24-r2 / bestfs: `{"context_limit": 2, "model_budget": 3, "solved": 13}`
  Candidate outcomes: `{"compiler_failed": 31, "proof_failed": 56, "syntax_failed": 1, "unsafe_edit": 3, "verified": 13}`
- deepseek-guardfix24-r2 / mcts: `{"context_limit": 2, "model_budget": 3, "solved": 13}`
  Candidate outcomes: `{"compiler_failed": 27, "proof_failed": 41, "syntax_failed": 3, "unsafe_edit": 6, "verified": 13}`
- deepseek-guardfix24-r2 / hierarchical: `{"context_limit": 2, "model_budget": 5, "solved": 11}`
  Candidate outcomes: `{"compiler_failed": 37, "helper_verified": 28, "proof_failed": 28, "syntax_failed": 7, "unsafe_edit": 39, "verified": 11}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| restart-repair | 64 | 30 | 46.9% | 2 |
| bestfs | 86 | 52 | 60.5% | 2 |
| mcts | 72 | 37 | 51.4% | 4 |
| hierarchical | 132 | 50 | 37.9% | 11 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-guardfix24-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| restart-repair | 27 | 70 | 9 | 6 | 4 |
| bestfs | 31 | 92 | 63 | 2 | 4 |
| mcts | 42 | 80 | 24 | 4 | 5 |
| hierarchical | 206 | 179 | 85 | 11 | 21 |
