# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24b-r3 / hierarchical | 13/18 | 185 | 554840 | 119 | 7411.0 |
| deepseek-hierfix24b-r3 / hierarchical-fallback | 14/18 | 85 | 255807 | 71 | 3614.8 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-hierfix24b-r3 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24b-r3 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24b-r3 / hierarchical | planner | 31 | 112283 | 114664 | 99817 | 0 |
| deepseek-hierfix24b-r3 / hierarchical | coder | 154 | 589436 | 440176 | 382731 | 0 |
| deepseek-hierfix24b-r3 / hierarchical-fallback | planner | 9 | 33189 | 44065 | 37551 | 0 |
| deepseek-hierfix24b-r3 / hierarchical-fallback | coder | 76 | 261605 | 211742 | 188349 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-hierfix24b-r3 / hierarchical | Anvil | 3/6 |
| deepseek-hierfix24b-r3 / hierarchical | IronKV | 4/6 |
| deepseek-hierfix24b-r3 / hierarchical | NodeReplication | 6/6 |
| deepseek-hierfix24b-r3 / hierarchical-fallback | Anvil | 4/6 |
| deepseek-hierfix24b-r3 / hierarchical-fallback | IronKV | 4/6 |
| deepseek-hierfix24b-r3 / hierarchical-fallback | NodeReplication | 6/6 |

## Failures and coverage

- deepseek-hierfix24b-r3 / hierarchical: `{"context_limit": 2, "model_budget": 3, "solved": 13}`
  Candidate outcomes: `{"compiler_failed": 34, "helper_verified": 41, "proof_failed": 31, "syntax_failed": 3, "unsafe_edit": 6, "verified": 13}`
- deepseek-hierfix24b-r3 / hierarchical-fallback: `{"context_limit": 2, "model_budget": 2, "solved": 14}`
  Candidate outcomes: `{"compiler_failed": 23, "helper_verified": 6, "proof_failed": 28, "unsafe_edit": 3, "verified": 14}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| hierarchical | 110 | 68 | 61.8% | 17 |
| hierarchical-fallback | 56 | 31 | 55.4% | 7 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-hierfix24b-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| hierarchical | 167 | 142 | 39 | 8 | 12 |
| hierarchical-fallback | 74 | 73 | 19 | 9 | 11 |
