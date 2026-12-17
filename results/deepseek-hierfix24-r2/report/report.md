# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24-r2 / hierarchical | 11/18 | 190 | 506020 | 89 | 6325.7 |
| deepseek-hierfix24-r2 / hierarchical-fallback | 13/18 | 106 | 337033 | 75 | 4464.6 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-hierfix24-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24-r2 / hierarchical | planner | 36 | 108238 | 140269 | 122194 | 0 |
| deepseek-hierfix24-r2 / hierarchical | coder | 154 | 504894 | 365751 | 322652 | 0 |
| deepseek-hierfix24-r2 / hierarchical-fallback | planner | 15 | 61505 | 73173 | 62072 | 0 |
| deepseek-hierfix24-r2 / hierarchical-fallback | coder | 91 | 313394 | 263860 | 227608 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-hierfix24-r2 / hierarchical | Anvil | 4/6 |
| deepseek-hierfix24-r2 / hierarchical | IronKV | 2/6 |
| deepseek-hierfix24-r2 / hierarchical | NodeReplication | 5/6 |
| deepseek-hierfix24-r2 / hierarchical-fallback | Anvil | 4/6 |
| deepseek-hierfix24-r2 / hierarchical-fallback | IronKV | 4/6 |
| deepseek-hierfix24-r2 / hierarchical-fallback | NodeReplication | 5/6 |

## Failures and coverage

- deepseek-hierfix24-r2 / hierarchical: `{"context_limit": 2, "model_budget": 5, "solved": 11}`
  Candidate outcomes: `{"compiler_failed": 23, "helper_verified": 28, "proof_failed": 27, "unsafe_edit": 49, "verified": 11}`
- deepseek-hierfix24-r2 / hierarchical-fallback: `{"context_limit": 2, "model_budget": 2, "solved": 13, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 22, "helper_verified": 9, "proof_failed": 31, "syntax_failed": 2, "unsafe_edit": 9, "verified": 13}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| hierarchical | 120 | 49 | 40.8% | 8 |
| hierarchical-fallback | 68 | 36 | 52.9% | 13 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-hierfix24-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| hierarchical | 176 | 151 | 76 | 9 | 21 |
| hierarchical-fallback | 84 | 90 | 29 | 10 | 14 |
