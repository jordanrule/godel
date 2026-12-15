# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| screen-qwen3-coder-30b-24-r1 / bestfs | 2/18 | 358 | 140669 | 146 | 992.4 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| screen-qwen3-coder-30b-24-r1 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| screen-qwen3-coder-30b-24-r1 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| screen-qwen3-coder-30b-24-r1 / bestfs | planner | 75 | 213724 | 11383 | 0 | 0 |
| screen-qwen3-coder-30b-24-r1 / bestfs | coder | 283 | 805175 | 129286 | 0 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| screen-qwen3-coder-30b-24-r1 / bestfs | Anvil | 0/6 |
| screen-qwen3-coder-30b-24-r1 / bestfs | IronKV | 1/6 |
| screen-qwen3-coder-30b-24-r1 / bestfs | NodeReplication | 1/6 |

## Failures and coverage

- screen-qwen3-coder-30b-24-r1 / bestfs: `{"context_limit": 2, "model_budget": 14, "solved": 2}`
  Candidate outcomes: `{"compiler_failed": 87, "proof_failed": 57, "syntax_failed": 50, "unsafe_edit": 47, "verified": 2}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| bestfs | 225 | 42 | 18.7% | 58 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- screen-qwen3-coder-30b-24-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| bestfs | 77 | 297 | 222 | 3 | 4 |
