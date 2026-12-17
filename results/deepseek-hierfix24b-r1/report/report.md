# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24b-r1 / hierarchical | 14/18 | 166 | 486157 | 122 | 6705.0 |
| deepseek-hierfix24b-r1 / hierarchical-fallback | 14/18 | 96 | 280179 | 79 | 3820.4 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-hierfix24b-r1 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24b-r1 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24b-r1 / hierarchical | planner | 25 | 67611 | 103306 | 91183 | 0 |
| deepseek-hierfix24b-r1 / hierarchical | coder | 141 | 458558 | 382851 | 342641 | 0 |
| deepseek-hierfix24b-r1 / hierarchical-fallback | planner | 8 | 20396 | 29776 | 25051 | 0 |
| deepseek-hierfix24b-r1 / hierarchical-fallback | coder | 88 | 277938 | 250403 | 215427 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-hierfix24b-r1 / hierarchical | Anvil | 3/6 |
| deepseek-hierfix24b-r1 / hierarchical | IronKV | 5/6 |
| deepseek-hierfix24b-r1 / hierarchical | NodeReplication | 6/6 |
| deepseek-hierfix24b-r1 / hierarchical-fallback | Anvil | 3/6 |
| deepseek-hierfix24b-r1 / hierarchical-fallback | IronKV | 5/6 |
| deepseek-hierfix24b-r1 / hierarchical-fallback | NodeReplication | 6/6 |

## Failures and coverage

- deepseek-hierfix24b-r1 / hierarchical: `{"context_limit": 2, "model_budget": 2, "solved": 14}`
  Candidate outcomes: `{"compiler_failed": 33, "helper_verified": 39, "proof_failed": 36, "syntax_failed": 1, "verified": 14}`
- deepseek-hierfix24b-r1 / hierarchical-fallback: `{"context_limit": 2, "model_budget": 2, "solved": 14}`
  Candidate outcomes: `{"compiler_failed": 29, "helper_verified": 10, "proof_failed": 26, "syntax_failed": 2, "unsafe_edit": 2, "verified": 14}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| hierarchical | 105 | 72 | 68.6% | 14 |
| hierarchical-fallback | 65 | 33 | 50.8% | 12 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-hierfix24b-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| hierarchical | 150 | 131 | 28 | 10 | 14 |
| hierarchical-fallback | 77 | 85 | 19 | 7 | 11 |
