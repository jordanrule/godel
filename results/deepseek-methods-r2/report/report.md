# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-methods-r2 / direct | 5/18 | 16 | 72567 | 26 | 612.4 |
| deepseek-methods-r2 / restart-repair | 8/18 | 44 | 175243 | 44 | 1423.8 |
| deepseek-methods-r2 / best-of-n | 6/18 | 66 | 261840 | 40 | 2159.8 |
| deepseek-methods-r2 / bestfs | 5/18 | 65 | 227813 | 37 | 1919.9 |
| deepseek-methods-r2 / mcts | 8/18 | 62 | 210487 | 35 | 1717.9 |
| deepseek-methods-r2 / hierarchical | 3/18 | 42 | 127679 | 33 | 1012.5 |
| deepseek-methods-r2 / template-search | 0/18 | 0 | 0 | 42 | 18.0 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-methods-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-methods-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-methods-r2 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-methods-r2 / direct | coder | 16 | 42182 | 72567 | 68071 | 0 |
| deepseek-methods-r2 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-methods-r2 / restart-repair | coder | 44 | 125855 | 175243 | 158667 | 0 |
| deepseek-methods-r2 / best-of-n | planner | 16 | 42078 | 33990 | 29604 | 0 |
| deepseek-methods-r2 / best-of-n | coder | 50 | 145479 | 227850 | 210229 | 0 |
| deepseek-methods-r2 / bestfs | planner | 20 | 55285 | 28634 | 23448 | 0 |
| deepseek-methods-r2 / bestfs | coder | 45 | 130844 | 199179 | 184792 | 0 |
| deepseek-methods-r2 / mcts | planner | 23 | 59553 | 34233 | 28438 | 0 |
| deepseek-methods-r2 / mcts | coder | 39 | 114698 | 176254 | 163590 | 0 |
| deepseek-methods-r2 / hierarchical | planner | 16 | 42630 | 49947 | 43115 | 0 |
| deepseek-methods-r2 / hierarchical | coder | 26 | 68925 | 77732 | 71394 | 0 |
| deepseek-methods-r2 / template-search | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-methods-r2 / template-search | coder | 0 | 0 | 0 | 0 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-methods-r2 / direct | Anvil | 2/6 |
| deepseek-methods-r2 / direct | IronKV | 0/6 |
| deepseek-methods-r2 / direct | NodeReplication | 3/6 |
| deepseek-methods-r2 / restart-repair | Anvil | 3/6 |
| deepseek-methods-r2 / restart-repair | IronKV | 3/6 |
| deepseek-methods-r2 / restart-repair | NodeReplication | 2/6 |
| deepseek-methods-r2 / best-of-n | Anvil | 2/6 |
| deepseek-methods-r2 / best-of-n | IronKV | 1/6 |
| deepseek-methods-r2 / best-of-n | NodeReplication | 3/6 |
| deepseek-methods-r2 / bestfs | Anvil | 2/6 |
| deepseek-methods-r2 / bestfs | IronKV | 1/6 |
| deepseek-methods-r2 / bestfs | NodeReplication | 2/6 |
| deepseek-methods-r2 / mcts | Anvil | 2/6 |
| deepseek-methods-r2 / mcts | IronKV | 2/6 |
| deepseek-methods-r2 / mcts | NodeReplication | 4/6 |
| deepseek-methods-r2 / hierarchical | Anvil | 1/6 |
| deepseek-methods-r2 / hierarchical | IronKV | 1/6 |
| deepseek-methods-r2 / hierarchical | NodeReplication | 1/6 |
| deepseek-methods-r2 / template-search | Anvil | 0/6 |
| deepseek-methods-r2 / template-search | IronKV | 0/6 |
| deepseek-methods-r2 / template-search | NodeReplication | 0/6 |

## Failures and coverage

- deepseek-methods-r2 / direct: `{"context_limit": 2, "invalid_candidate": 5, "solved": 5, "unsolved": 6}`
  Candidate outcomes: `{"compiler_failed": 3, "proof_failed": 18, "unsafe_edit": 3, "verified": 5}`
- deepseek-methods-r2 / restart-repair: `{"context_limit": 2, "invalid_candidate": 3, "solved": 8, "unsolved": 5}`
  Candidate outcomes: `{"compiler_failed": 17, "proof_failed": 19, "syntax_failed": 1, "unsafe_edit": 8, "verified": 8}`
- deepseek-methods-r2 / best-of-n: `{"context_limit": 2, "invalid_candidate": 5, "model_budget": 1, "solved": 6, "unsolved": 4}`
  Candidate outcomes: `{"compiler_failed": 11, "proof_failed": 23, "unsafe_edit": 9, "verified": 6}`
- deepseek-methods-r2 / bestfs: `{"context_limit": 2, "invalid_candidate": 4, "model_budget": 4, "solved": 5, "unsolved": 3}`
  Candidate outcomes: `{"compiler_failed": 12, "proof_failed": 20, "syntax_failed": 1, "unsafe_edit": 9, "verified": 5}`
- deepseek-methods-r2 / mcts: `{"context_limit": 2, "model_budget": 2, "solved": 8, "unsolved": 6}`
  Candidate outcomes: `{"compiler_failed": 6, "proof_failed": 21, "unsafe_edit": 8, "verified": 8}`
- deepseek-methods-r2 / hierarchical: `{"context_limit": 2, "solved": 3, "unproved_subgoal": 13}`
  Candidate outcomes: `{"compiler_failed": 6, "helper_verified": 5, "proof_failed": 19, "unsafe_edit": 5, "verified": 3}`
- deepseek-methods-r2 / template-search: `{"unsolved": 18}`
  Candidate outcomes: `{"compiler_failed": 1, "proof_failed": 41}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 11 | 6 | 54.5% | 0 |
| restart-repair | 35 | 10 | 28.6% | 1 |
| best-of-n | 31 | 12 | 38.7% | 2 |
| bestfs | 29 | 8 | 27.6% | 1 |
| mcts | 25 | 12 | 48.0% | 1 |
| hierarchical | 20 | 10 | 50.0% | 1 |
| template-search | 24 | 24 | 100.0% | 0 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-methods-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| restart-repair | 35 | 46 | 17 | 2 | 3 |
| best-of-n | 41 | 51 | 25 | 2 | 3 |
| bestfs | 22 | 49 | 29 | 2 | 3 |
| mcts | 36 | 41 | 18 | 2 | 3 |
| hierarchical | 41 | 26 | 0 | 5 | 1 |
| template-search | 24 | 0 | 0 | 0 | 0 |
