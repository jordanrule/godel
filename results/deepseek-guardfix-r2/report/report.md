# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-guardfix-r2 / direct | 7/18 | 21 | 70739 | 32 | 671.3 |
| deepseek-guardfix-r2 / restart-repair | 10/18 | 50 | 199217 | 49 | 1644.3 |
| deepseek-guardfix-r2 / best-of-n | 11/18 | 63 | 207344 | 48 | 1723.0 |
| deepseek-guardfix-r2 / bestfs | 7/18 | 73 | 246214 | 50 | 2023.2 |
| deepseek-guardfix-r2 / mcts | 10/18 | 73 | 188284 | 47 | 1578.7 |
| deepseek-guardfix-r2 / hierarchical | 7/18 | 84 | 256422 | 51 | 2048.8 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-guardfix-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-guardfix-r2 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix-r2 / direct | coder | 21 | 61117 | 70739 | 64193 | 0 |
| deepseek-guardfix-r2 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix-r2 / restart-repair | coder | 50 | 163681 | 199217 | 178380 | 0 |
| deepseek-guardfix-r2 / best-of-n | planner | 16 | 42117 | 35090 | 30518 | 0 |
| deepseek-guardfix-r2 / best-of-n | coder | 47 | 149054 | 172254 | 148564 | 0 |
| deepseek-guardfix-r2 / bestfs | planner | 20 | 54097 | 28617 | 23406 | 0 |
| deepseek-guardfix-r2 / bestfs | coder | 53 | 161786 | 217597 | 198527 | 0 |
| deepseek-guardfix-r2 / mcts | planner | 31 | 98344 | 53543 | 45957 | 0 |
| deepseek-guardfix-r2 / mcts | coder | 42 | 136611 | 134741 | 117331 | 0 |
| deepseek-guardfix-r2 / hierarchical | planner | 25 | 71039 | 92295 | 81196 | 0 |
| deepseek-guardfix-r2 / hierarchical | coder | 59 | 176711 | 164127 | 144682 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-guardfix-r2 / direct | Anvil | 2/6 |
| deepseek-guardfix-r2 / direct | IronKV | 2/6 |
| deepseek-guardfix-r2 / direct | NodeReplication | 3/6 |
| deepseek-guardfix-r2 / restart-repair | Anvil | 2/6 |
| deepseek-guardfix-r2 / restart-repair | IronKV | 3/6 |
| deepseek-guardfix-r2 / restart-repair | NodeReplication | 5/6 |
| deepseek-guardfix-r2 / best-of-n | Anvil | 3/6 |
| deepseek-guardfix-r2 / best-of-n | IronKV | 4/6 |
| deepseek-guardfix-r2 / best-of-n | NodeReplication | 4/6 |
| deepseek-guardfix-r2 / bestfs | Anvil | 2/6 |
| deepseek-guardfix-r2 / bestfs | IronKV | 1/6 |
| deepseek-guardfix-r2 / bestfs | NodeReplication | 4/6 |
| deepseek-guardfix-r2 / mcts | Anvil | 2/6 |
| deepseek-guardfix-r2 / mcts | IronKV | 5/6 |
| deepseek-guardfix-r2 / mcts | NodeReplication | 3/6 |
| deepseek-guardfix-r2 / hierarchical | Anvil | 2/6 |
| deepseek-guardfix-r2 / hierarchical | IronKV | 0/6 |
| deepseek-guardfix-r2 / hierarchical | NodeReplication | 5/6 |

## Failures and coverage

- deepseek-guardfix-r2 / direct: `{"context_limit": 2, "solved": 7, "unsolved": 9}`
  Candidate outcomes: `{"compiler_failed": 4, "proof_failed": 21, "syntax_failed": 1, "unsafe_edit": 1, "verified": 7}`
- deepseek-guardfix-r2 / restart-repair: `{"context_limit": 2, "invalid_candidate": 1, "model_budget": 4, "solved": 10, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 12, "proof_failed": 27, "syntax_failed": 2, "unsafe_edit": 3, "verified": 10}`
- deepseek-guardfix-r2 / best-of-n: `{"context_limit": 2, "model_budget": 4, "solved": 11, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 14, "proof_failed": 23, "syntax_failed": 2, "unsafe_edit": 4, "verified": 11}`
- deepseek-guardfix-r2 / bestfs: `{"context_limit": 2, "model_budget": 9, "solved": 7}`
  Candidate outcomes: `{"compiler_failed": 17, "proof_failed": 26, "syntax_failed": 1, "unsafe_edit": 1, "verified": 7}`
- deepseek-guardfix-r2 / mcts: `{"context_limit": 2, "model_budget": 6, "solved": 10}`
  Candidate outcomes: `{"compiler_failed": 11, "proof_failed": 26, "syntax_failed": 2, "verified": 10}`
- deepseek-guardfix-r2 / hierarchical: `{"context_limit": 2, "model_budget": 9, "solved": 7}`
  Candidate outcomes: `{"compiler_failed": 10, "helper_verified": 14, "proof_failed": 20, "unsafe_edit": 10, "verified": 7}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 16 | 11 | 68.8% | 0 |
| restart-repair | 36 | 20 | 55.6% | 0 |
| best-of-n | 36 | 17 | 47.2% | 1 |
| bestfs | 34 | 16 | 47.1% | 1 |
| mcts | 31 | 19 | 61.3% | 2 |
| hierarchical | 43 | 24 | 55.8% | 5 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-guardfix-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| restart-repair | 31 | 44 | 13 | 2 | 3 |
| best-of-n | 28 | 42 | 12 | 2 | 3 |
| bestfs | 27 | 44 | 24 | 2 | 3 |
| mcts | 26 | 39 | 8 | 2 | 3 |
| hierarchical | 82 | 57 | 18 | 4 | 4 |
