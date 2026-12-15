# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| screen-glm-5.3-flash-6-r1 / direct | 5/18 | 16 | 48292 | 26 | 381.0 |
| screen-glm-5.3-flash-6-r1 / best-of-n | 5/18 | 72 | 203486 | 44 | 1648.7 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| screen-glm-5.3-flash-6-r1 | planner | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-6-r1 | coder | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| screen-glm-5.3-flash-6-r1 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-glm-5.3-flash-6-r1 / direct | coder | 16 | 40590 | 48292 | 43426 | 0 |
| screen-glm-5.3-flash-6-r1 / best-of-n | planner | 16 | 40574 | 8765 | 3373 | 0 |
| screen-glm-5.3-flash-6-r1 / best-of-n | coder | 56 | 155027 | 194721 | 174754 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| screen-glm-5.3-flash-6-r1 / direct | Anvil | 2/6 |
| screen-glm-5.3-flash-6-r1 / direct | IronKV | 0/6 |
| screen-glm-5.3-flash-6-r1 / direct | NodeReplication | 3/6 |
| screen-glm-5.3-flash-6-r1 / best-of-n | Anvil | 1/6 |
| screen-glm-5.3-flash-6-r1 / best-of-n | IronKV | 1/6 |
| screen-glm-5.3-flash-6-r1 / best-of-n | NodeReplication | 3/6 |

## Failures and coverage

- screen-glm-5.3-flash-6-r1 / direct: `{"context_limit": 2, "invalid_candidate": 4, "solved": 5, "unsolved": 7}`
  Candidate outcomes: `{"compiler_failed": 3, "proof_failed": 18, "unsafe_edit": 4, "verified": 5}`
- screen-glm-5.3-flash-6-r1 / best-of-n: `{"context_limit": 2, "invalid_candidate": 5, "model_budget": 2, "solved": 5, "unsolved": 4}`
  Candidate outcomes: `{"compiler_failed": 16, "proof_failed": 23, "syntax_failed": 3, "unsafe_edit": 8, "verified": 5}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 12 | 6 | 50.0% | 0 |
| best-of-n | 37 | 11 | 29.7% | 0 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- screen-glm-5.3-flash-6-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| best-of-n | 42 | 58 | 26 | 2 | 3 |
