# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-methods-r3 / direct | 5/18 | 16 | 68929 | 27 | 594.1 |
| deepseek-methods-r3 / restart-repair | 8/18 | 38 | 169784 | 36 | 1386.4 |
| deepseek-methods-r3 / best-of-n | 6/18 | 63 | 243780 | 39 | 1949.3 |
| deepseek-methods-r3 / bestfs | 6/18 | 66 | 244078 | 38 | 2065.4 |
| deepseek-methods-r3 / mcts | 7/18 | 67 | 234548 | 36 | 1911.5 |
| deepseek-methods-r3 / hierarchical | 3/18 | 40 | 132605 | 29 | 1049.0 |
| deepseek-methods-r3 / template-search | 0/18 | 0 | 0 | 42 | 17.4 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-methods-r3 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-methods-r3 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-methods-r3 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-methods-r3 / direct | coder | 16 | 42182 | 68929 | 64812 | 0 |
| deepseek-methods-r3 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-methods-r3 / restart-repair | coder | 38 | 99985 | 169784 | 159628 | 0 |
| deepseek-methods-r3 / best-of-n | planner | 16 | 42078 | 34454 | 29237 | 0 |
| deepseek-methods-r3 / best-of-n | coder | 47 | 136758 | 201326 | 184726 | 8000 |
| deepseek-methods-r3 / bestfs | planner | 20 | 52350 | 29103 | 23950 | 0 |
| deepseek-methods-r3 / bestfs | coder | 46 | 129389 | 214975 | 203268 | 0 |
| deepseek-methods-r3 / mcts | planner | 24 | 65374 | 38449 | 32623 | 0 |
| deepseek-methods-r3 / mcts | coder | 43 | 126155 | 196099 | 184057 | 0 |
| deepseek-methods-r3 / hierarchical | planner | 16 | 42630 | 42933 | 35911 | 0 |
| deepseek-methods-r3 / hierarchical | coder | 24 | 71155 | 89672 | 83549 | 0 |
| deepseek-methods-r3 / template-search | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-methods-r3 / template-search | coder | 0 | 0 | 0 | 0 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-methods-r3 / direct | Anvil | 2/6 |
| deepseek-methods-r3 / direct | IronKV | 0/6 |
| deepseek-methods-r3 / direct | NodeReplication | 3/6 |
| deepseek-methods-r3 / restart-repair | Anvil | 2/6 |
| deepseek-methods-r3 / restart-repair | IronKV | 2/6 |
| deepseek-methods-r3 / restart-repair | NodeReplication | 4/6 |
| deepseek-methods-r3 / best-of-n | Anvil | 2/6 |
| deepseek-methods-r3 / best-of-n | IronKV | 2/6 |
| deepseek-methods-r3 / best-of-n | NodeReplication | 2/6 |
| deepseek-methods-r3 / bestfs | Anvil | 2/6 |
| deepseek-methods-r3 / bestfs | IronKV | 1/6 |
| deepseek-methods-r3 / bestfs | NodeReplication | 3/6 |
| deepseek-methods-r3 / mcts | Anvil | 2/6 |
| deepseek-methods-r3 / mcts | IronKV | 1/6 |
| deepseek-methods-r3 / mcts | NodeReplication | 4/6 |
| deepseek-methods-r3 / hierarchical | Anvil | 1/6 |
| deepseek-methods-r3 / hierarchical | IronKV | 0/6 |
| deepseek-methods-r3 / hierarchical | NodeReplication | 2/6 |
| deepseek-methods-r3 / template-search | Anvil | 0/6 |
| deepseek-methods-r3 / template-search | IronKV | 0/6 |
| deepseek-methods-r3 / template-search | NodeReplication | 0/6 |

## Failures and coverage

- deepseek-methods-r3 / direct: `{"context_limit": 2, "invalid_candidate": 5, "solved": 5, "unsolved": 6}`
  Candidate outcomes: `{"compiler_failed": 3, "proof_failed": 19, "unsafe_edit": 2, "verified": 5}`
- deepseek-methods-r3 / restart-repair: `{"context_limit": 2, "invalid_candidate": 4, "solved": 8, "unsolved": 4}`
  Candidate outcomes: `{"compiler_failed": 8, "proof_failed": 20, "unsafe_edit": 9, "verified": 8}`
- deepseek-methods-r3 / best-of-n: `{"context_limit": 2, "inference_error": 1, "invalid_candidate": 5, "model_budget": 2, "solved": 6, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 14, "proof_failed": 19, "syntax_failed": 2, "unsafe_edit": 8, "verified": 6}`
- deepseek-methods-r3 / bestfs: `{"context_limit": 2, "invalid_candidate": 6, "model_budget": 3, "solved": 6, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 13, "proof_failed": 19, "syntax_failed": 2, "unsafe_edit": 5, "verified": 6}`
- deepseek-methods-r3 / mcts: `{"context_limit": 2, "model_budget": 3, "solved": 7, "unsolved": 6}`
  Candidate outcomes: `{"compiler_failed": 9, "proof_failed": 20, "syntax_failed": 4, "unsafe_edit": 4, "verified": 7}`
- deepseek-methods-r3 / hierarchical: `{"context_limit": 2, "solved": 3, "unproved_subgoal": 13}`
  Candidate outcomes: `{"compiler_failed": 2, "helper_verified": 5, "proof_failed": 19, "unsafe_edit": 4, "verified": 3}`
- deepseek-methods-r3 / template-search: `{"unsolved": 18}`
  Candidate outcomes: `{"compiler_failed": 1, "proof_failed": 41}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 11 | 7 | 63.6% | 0 |
| restart-repair | 27 | 11 | 40.7% | 0 |
| best-of-n | 31 | 8 | 25.8% | 0 |
| bestfs | 27 | 8 | 29.6% | 0 |
| mcts | 26 | 10 | 38.5% | 0 |
| hierarchical | 15 | 10 | 66.7% | 1 |
| template-search | 24 | 24 | 100.0% | 0 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-methods-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| restart-repair | 34 | 40 | 16 | 2 | 3 |
| best-of-n | 38 | 49 | 22 | 2 | 3 |
| bestfs | 22 | 49 | 29 | 2 | 3 |
| mcts | 39 | 45 | 21 | 2 | 3 |
| hierarchical | 39 | 24 | 0 | 3 | 1 |
| template-search | 24 | 0 | 0 | 0 | 0 |
