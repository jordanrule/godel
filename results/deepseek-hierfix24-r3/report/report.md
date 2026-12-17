# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24-r3 / hierarchical | 11/18 | 222 | 671259 | 113 | 8435.0 |
| deepseek-hierfix24-r3 / hierarchical-fallback | 14/18 | 101 | 329609 | 78 | 4357.1 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-hierfix24-r3 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24-r3 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24-r3 / hierarchical | planner | 37 | 118278 | 161753 | 142245 | 0 |
| deepseek-hierfix24-r3 / hierarchical | coder | 185 | 610538 | 509506 | 452119 | 0 |
| deepseek-hierfix24-r3 / hierarchical-fallback | planner | 12 | 47326 | 43259 | 36928 | 0 |
| deepseek-hierfix24-r3 / hierarchical-fallback | coder | 89 | 300891 | 286350 | 252529 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-hierfix24-r3 / hierarchical | Anvil | 4/6 |
| deepseek-hierfix24-r3 / hierarchical | IronKV | 1/6 |
| deepseek-hierfix24-r3 / hierarchical | NodeReplication | 6/6 |
| deepseek-hierfix24-r3 / hierarchical-fallback | Anvil | 3/6 |
| deepseek-hierfix24-r3 / hierarchical-fallback | IronKV | 5/6 |
| deepseek-hierfix24-r3 / hierarchical-fallback | NodeReplication | 6/6 |

## Failures and coverage

- deepseek-hierfix24-r3 / hierarchical: `{"context_limit": 2, "invalid_hierarchy": 1, "model_budget": 4, "solved": 11}`
  Candidate outcomes: `{"compiler_failed": 37, "helper_verified": 35, "proof_failed": 30, "syntax_failed": 1, "unsafe_edit": 39, "verified": 11}`
- deepseek-hierfix24-r3 / hierarchical-fallback: `{"context_limit": 2, "model_budget": 2, "solved": 14}`
  Candidate outcomes: `{"compiler_failed": 26, "helper_verified": 7, "proof_failed": 31, "unsafe_edit": 8, "verified": 14}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| hierarchical | 135 | 59 | 43.7% | 18 |
| hierarchical-fallback | 68 | 35 | 51.5% | 5 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-hierfix24-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| hierarchical | 198 | 173 | 78 | 11 | 21 |
| hierarchical-fallback | 70 | 82 | 21 | 7 | 14 |
