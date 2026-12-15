# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| screen-glm-5.3-flash-6-r3 / direct | 1/18 | 16 | 56013 | 27 | 285.5 |
| screen-glm-5.3-flash-6-r3 / best-of-n | 6/18 | 63 | 179145 | 39 | 994.9 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| screen-glm-5.3-flash-6-r3 | planner | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-6-r3 | coder | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| screen-glm-5.3-flash-6-r3 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-glm-5.3-flash-6-r3 / direct | coder | 16 | 40590 | 56013 | 50832 | 0 |
| screen-glm-5.3-flash-6-r3 / best-of-n | planner | 16 | 40574 | 14033 | 8233 | 0 |
| screen-glm-5.3-flash-6-r3 / best-of-n | coder | 47 | 138909 | 165112 | 147436 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| screen-glm-5.3-flash-6-r3 / direct | Anvil | 1/6 |
| screen-glm-5.3-flash-6-r3 / direct | IronKV | 0/6 |
| screen-glm-5.3-flash-6-r3 / direct | NodeReplication | 0/6 |
| screen-glm-5.3-flash-6-r3 / best-of-n | Anvil | 2/6 |
| screen-glm-5.3-flash-6-r3 / best-of-n | IronKV | 1/6 |
| screen-glm-5.3-flash-6-r3 / best-of-n | NodeReplication | 3/6 |

## Failures and coverage

- screen-glm-5.3-flash-6-r3 / direct: `{"context_limit": 2, "invalid_candidate": 4, "solved": 1, "unsolved": 11}`
  Candidate outcomes: `{"compiler_failed": 6, "proof_failed": 20, "unsafe_edit": 3, "verified": 1}`
- screen-glm-5.3-flash-6-r3 / best-of-n: `{"context_limit": 2, "invalid_candidate": 5, "model_budget": 2, "solved": 6, "unsolved": 3}`
  Candidate outcomes: `{"compiler_failed": 13, "proof_failed": 20, "syntax_failed": 3, "unsafe_edit": 8, "verified": 6}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 12 | 4 | 33.3% | 0 |
| best-of-n | 32 | 9 | 28.1% | 0 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- screen-glm-5.3-flash-6-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| best-of-n | 38 | 49 | 22 | 2 | 3 |
