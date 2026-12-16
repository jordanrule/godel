# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-guardfix-r3 / direct | 7/18 | 20 | 71320 | 32 | 596.2 |
| deepseek-guardfix-r3 / restart-repair | 12/18 | 47 | 171461 | 49 | 1501.6 |
| deepseek-guardfix-r3 / best-of-n | 7/18 | 75 | 257144 | 55 | 2123.9 |
| deepseek-guardfix-r3 / bestfs | 9/18 | 70 | 211348 | 48 | 1733.9 |
| deepseek-guardfix-r3 / mcts | 8/18 | 73 | 191425 | 45 | 1617.4 |
| deepseek-guardfix-r3 / hierarchical | 5/18 | 85 | 259439 | 57 | 2136.6 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-guardfix-r3 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix-r3 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-guardfix-r3 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix-r3 / direct | coder | 20 | 58463 | 71320 | 62182 | 0 |
| deepseek-guardfix-r3 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix-r3 / restart-repair | coder | 47 | 143141 | 171461 | 153855 | 0 |
| deepseek-guardfix-r3 / best-of-n | planner | 16 | 42117 | 34993 | 30263 | 0 |
| deepseek-guardfix-r3 / best-of-n | coder | 59 | 202719 | 222151 | 191143 | 0 |
| deepseek-guardfix-r3 / bestfs | planner | 21 | 56437 | 30130 | 24778 | 0 |
| deepseek-guardfix-r3 / bestfs | coder | 49 | 139081 | 181218 | 159231 | 0 |
| deepseek-guardfix-r3 / mcts | planner | 30 | 88709 | 51106 | 43822 | 0 |
| deepseek-guardfix-r3 / mcts | coder | 43 | 135936 | 140319 | 122999 | 0 |
| deepseek-guardfix-r3 / hierarchical | planner | 25 | 72939 | 92055 | 81075 | 0 |
| deepseek-guardfix-r3 / hierarchical | coder | 60 | 182826 | 167384 | 147185 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-guardfix-r3 / direct | Anvil | 2/6 |
| deepseek-guardfix-r3 / direct | IronKV | 2/6 |
| deepseek-guardfix-r3 / direct | NodeReplication | 3/6 |
| deepseek-guardfix-r3 / restart-repair | Anvil | 3/6 |
| deepseek-guardfix-r3 / restart-repair | IronKV | 4/6 |
| deepseek-guardfix-r3 / restart-repair | NodeReplication | 5/6 |
| deepseek-guardfix-r3 / best-of-n | Anvil | 2/6 |
| deepseek-guardfix-r3 / best-of-n | IronKV | 2/6 |
| deepseek-guardfix-r3 / best-of-n | NodeReplication | 3/6 |
| deepseek-guardfix-r3 / bestfs | Anvil | 3/6 |
| deepseek-guardfix-r3 / bestfs | IronKV | 3/6 |
| deepseek-guardfix-r3 / bestfs | NodeReplication | 3/6 |
| deepseek-guardfix-r3 / mcts | Anvil | 2/6 |
| deepseek-guardfix-r3 / mcts | IronKV | 3/6 |
| deepseek-guardfix-r3 / mcts | NodeReplication | 3/6 |
| deepseek-guardfix-r3 / hierarchical | Anvil | 2/6 |
| deepseek-guardfix-r3 / hierarchical | IronKV | 0/6 |
| deepseek-guardfix-r3 / hierarchical | NodeReplication | 3/6 |

## Failures and coverage

- deepseek-guardfix-r3 / direct: `{"context_limit": 2, "solved": 7, "unsolved": 9}`
  Candidate outcomes: `{"compiler_failed": 7, "proof_failed": 18, "unsafe_edit": 2, "verified": 7}`
- deepseek-guardfix-r3 / restart-repair: `{"context_limit": 2, "model_budget": 2, "solved": 12, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 9, "proof_failed": 28, "syntax_failed": 2, "unsafe_edit": 3, "verified": 12}`
- deepseek-guardfix-r3 / best-of-n: `{"context_limit": 2, "model_budget": 9, "solved": 7}`
  Candidate outcomes: `{"compiler_failed": 26, "proof_failed": 22, "syntax_failed": 2, "unsafe_edit": 3, "verified": 7}`
- deepseek-guardfix-r3 / bestfs: `{"context_limit": 2, "model_budget": 7, "solved": 9}`
  Candidate outcomes: `{"compiler_failed": 14, "proof_failed": 25, "syntax_failed": 6, "unsafe_edit": 1, "verified": 9}`
- deepseek-guardfix-r3 / mcts: `{"context_limit": 2, "model_budget": 8, "solved": 8}`
  Candidate outcomes: `{"compiler_failed": 13, "proof_failed": 24, "syntax_failed": 4, "unsafe_edit": 1, "verified": 8}`
- deepseek-guardfix-r3 / hierarchical: `{"context_limit": 2, "model_budget": 11, "solved": 5}`
  Candidate outcomes: `{"compiler_failed": 14, "helper_verified": 16, "proof_failed": 22, "unsafe_edit": 4, "verified": 5}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 16 | 8 | 50.0% | 0 |
| restart-repair | 36 | 23 | 63.9% | 0 |
| best-of-n | 42 | 12 | 28.6% | 2 |
| bestfs | 37 | 17 | 45.9% | 2 |
| mcts | 32 | 15 | 46.9% | 2 |
| hierarchical | 43 | 26 | 60.5% | 2 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-guardfix-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| restart-repair | 28 | 40 | 10 | 2 | 3 |
| best-of-n | 35 | 56 | 19 | 2 | 3 |
| bestfs | 25 | 45 | 24 | 2 | 3 |
| mcts | 31 | 43 | 13 | 2 | 3 |
| hierarchical | 83 | 61 | 17 | 6 | 4 |
