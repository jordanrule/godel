# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| screen-deepseek-v4.1-flash-6-r1 / direct | 5/18 | 16 | 70023 | 27 | 1049.8 |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | 4/18 | 64 | 263854 | 37 | 4011.7 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| screen-deepseek-v4.1-flash-6-r1 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-deepseek-v4.1-flash-6-r1 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| screen-deepseek-v4.1-flash-6-r1 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-deepseek-v4.1-flash-6-r1 / direct | coder | 16 | 42482 | 70023 | 65564 | 0 |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | planner | 16 | 42365 | 41432 | 36898 | 0 |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | coder | 48 | 147791 | 222422 | 203523 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| screen-deepseek-v4.1-flash-6-r1 / direct | Anvil | 2/6 |
| screen-deepseek-v4.1-flash-6-r1 / direct | IronKV | 0/6 |
| screen-deepseek-v4.1-flash-6-r1 / direct | NodeReplication | 3/6 |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | Anvil | 2/6 |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | IronKV | 0/6 |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | NodeReplication | 2/6 |

## Failures and coverage

- screen-deepseek-v4.1-flash-6-r1 / direct: `{"context_limit": 2, "invalid_candidate": 5, "solved": 5, "unsolved": 6}`
  Candidate outcomes: `{"compiler_failed": 4, "proof_failed": 18, "unsafe_edit": 2, "verified": 5}`
- screen-deepseek-v4.1-flash-6-r1 / best-of-n: `{"context_limit": 2, "invalid_candidate": 6, "invalid_plan": 1, "model_budget": 3, "solved": 4, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 11, "proof_failed": 22, "syntax_failed": 1, "unsafe_edit": 8, "verified": 4}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 11 | 6 | 54.5% | 0 |
| best-of-n | 28 | 9 | 32.1% | 3 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- screen-deepseek-v4.1-flash-6-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| best-of-n | 39 | 51 | 24 | 2 | 3 |
