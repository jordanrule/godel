# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24b-r2 / hierarchical | 13/18 | 210 | 648827 | 135 | 8566.0 |
| deepseek-hierfix24b-r2 / hierarchical-fallback | 15/18 | 107 | 341703 | 76 | 4677.0 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-hierfix24b-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24b-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24b-r2 / hierarchical | planner | 32 | 101001 | 137705 | 121565 | 0 |
| deepseek-hierfix24b-r2 / hierarchical | coder | 178 | 648222 | 511122 | 451485 | 0 |
| deepseek-hierfix24b-r2 / hierarchical-fallback | planner | 9 | 29119 | 42151 | 35702 | 0 |
| deepseek-hierfix24b-r2 / hierarchical-fallback | coder | 98 | 349647 | 299552 | 263159 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-hierfix24b-r2 / hierarchical | Anvil | 3/6 |
| deepseek-hierfix24b-r2 / hierarchical | IronKV | 4/6 |
| deepseek-hierfix24b-r2 / hierarchical | NodeReplication | 6/6 |
| deepseek-hierfix24b-r2 / hierarchical-fallback | Anvil | 4/6 |
| deepseek-hierfix24b-r2 / hierarchical-fallback | IronKV | 5/6 |
| deepseek-hierfix24b-r2 / hierarchical-fallback | NodeReplication | 6/6 |

## Failures and coverage

- deepseek-hierfix24b-r2 / hierarchical: `{"context_limit": 2, "model_budget": 3, "solved": 13}`
  Candidate outcomes: `{"compiler_failed": 47, "helper_verified": 45, "proof_failed": 30, "syntax_failed": 1, "unsafe_edit": 3, "verified": 13}`
- deepseek-hierfix24b-r2 / hierarchical-fallback: `{"context_limit": 2, "model_budget": 1, "solved": 15}`
  Candidate outcomes: `{"compiler_failed": 19, "helper_verified": 11, "proof_failed": 31, "syntax_failed": 5, "unsafe_edit": 2, "verified": 15}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| hierarchical | 121 | 71 | 58.7% | 17 |
| hierarchical-fallback | 65 | 40 | 61.5% | 13 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-hierfix24b-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| hierarchical | 183 | 157 | 41 | 13 | 13 |
| hierarchical-fallback | 78 | 85 | 22 | 6 | 13 |
