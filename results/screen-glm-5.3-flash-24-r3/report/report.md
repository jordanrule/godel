# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| screen-glm-5.3-flash-24-r3 / bestfs | 7/18 | 142 | 286522 | 75 | 2276.1 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| screen-glm-5.3-flash-24-r3 | planner | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-24-r3 | coder | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| screen-glm-5.3-flash-24-r3 / bestfs | planner | 32 | 88888 | 19463 | 9115 | 0 |
| screen-glm-5.3-flash-24-r3 / bestfs | coder | 110 | 324334 | 267059 | 217884 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| screen-glm-5.3-flash-24-r3 / bestfs | Anvil | 3/6 |
| screen-glm-5.3-flash-24-r3 / bestfs | IronKV | 1/6 |
| screen-glm-5.3-flash-24-r3 / bestfs | NodeReplication | 3/6 |

## Failures and coverage

- screen-glm-5.3-flash-24-r3 / bestfs: `{"context_limit": 2, "invalid_candidate": 4, "model_budget": 3, "solved": 7, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 35, "proof_failed": 33, "syntax_failed": 7, "unsafe_edit": 19, "verified": 7}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| bestfs | 83 | 23 | 27.7% | 6 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- screen-glm-5.3-flash-24-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| bestfs | 34 | 113 | 81 | 3 | 4 |
