# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| screen-qwen4-35b-6-r1 / direct | 2/18 | 16 | 118696 | 21 | 623.9 |
| screen-qwen4-35b-6-r1 / best-of-n | 2/18 | 50 | 308644 | 24 | 1539.8 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| screen-qwen4-35b-6-r1 | planner | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |
| screen-qwen4-35b-6-r1 | coder | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| screen-qwen4-35b-6-r1 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-qwen4-35b-6-r1 / direct | coder | 16 | 43341 | 118696 | 118109 | 0 |
| screen-qwen4-35b-6-r1 / best-of-n | planner | 16 | 43027 | 75442 | 71133 | 0 |
| screen-qwen4-35b-6-r1 / best-of-n | coder | 34 | 101114 | 233202 | 230481 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| screen-qwen4-35b-6-r1 / direct | Anvil | 1/6 |
| screen-qwen4-35b-6-r1 / direct | IronKV | 0/6 |
| screen-qwen4-35b-6-r1 / direct | NodeReplication | 1/6 |
| screen-qwen4-35b-6-r1 / best-of-n | Anvil | 1/6 |
| screen-qwen4-35b-6-r1 / best-of-n | IronKV | 0/6 |
| screen-qwen4-35b-6-r1 / best-of-n | NodeReplication | 1/6 |

## Failures and coverage

- screen-qwen4-35b-6-r1 / direct: `{"context_limit": 2, "invalid_candidate": 13, "solved": 2, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 2, "proof_failed": 17, "verified": 2}`
- screen-qwen4-35b-6-r1 / best-of-n: `{"context_limit": 2, "invalid_candidate": 9, "invalid_plan": 5, "solved": 2}`
  Candidate outcomes: `{"compiler_failed": 3, "proof_failed": 19, "syntax_failed": 2, "verified": 2}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 3 | 2 | 66.7% | 0 |
| best-of-n | 8 | 4 | 50.0% | 0 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- screen-qwen4-35b-6-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| best-of-n | 30 | 34 | 19 | 2 | 3 |
