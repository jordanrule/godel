# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-methods-r1 / direct | 4/18 | 16 | 71507 | 27 | 617.9 |
| deepseek-methods-r1 / restart-repair | 8/18 | 40 | 180842 | 35 | 1466.6 |
| deepseek-methods-r1 / best-of-n | 6/18 | 63 | 248359 | 38 | 2068.1 |
| deepseek-methods-r1 / bestfs | 5/18 | 64 | 224465 | 35 | 1894.4 |
| deepseek-methods-r1 / mcts | 6/18 | 70 | 228465 | 35 | 1883.0 |
| deepseek-methods-r1 / hierarchical | 4/18 | 47 | 152666 | 39 | 1177.5 |
| deepseek-methods-r1 / template-search | 0/18 | 0 | 0 | 42 | 17.8 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-methods-r1 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-methods-r1 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-methods-r1 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-methods-r1 / direct | coder | 16 | 42182 | 71507 | 66908 | 0 |
| deepseek-methods-r1 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-methods-r1 / restart-repair | coder | 40 | 105299 | 172842 | 159899 | 8000 |
| deepseek-methods-r1 / best-of-n | planner | 16 | 42078 | 34541 | 29902 | 0 |
| deepseek-methods-r1 / best-of-n | coder | 47 | 134798 | 213818 | 200446 | 0 |
| deepseek-methods-r1 / bestfs | planner | 20 | 52873 | 30651 | 25251 | 0 |
| deepseek-methods-r1 / bestfs | coder | 44 | 126295 | 193814 | 180447 | 0 |
| deepseek-methods-r1 / mcts | planner | 24 | 63756 | 32179 | 26376 | 0 |
| deepseek-methods-r1 / mcts | coder | 46 | 132430 | 196286 | 182884 | 0 |
| deepseek-methods-r1 / hierarchical | planner | 16 | 42630 | 44802 | 38222 | 0 |
| deepseek-methods-r1 / hierarchical | coder | 31 | 102905 | 99864 | 87744 | 8000 |
| deepseek-methods-r1 / template-search | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-methods-r1 / template-search | coder | 0 | 0 | 0 | 0 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-methods-r1 / direct | Anvil | 2/6 |
| deepseek-methods-r1 / direct | IronKV | 0/6 |
| deepseek-methods-r1 / direct | NodeReplication | 2/6 |
| deepseek-methods-r1 / restart-repair | Anvil | 2/6 |
| deepseek-methods-r1 / restart-repair | IronKV | 2/6 |
| deepseek-methods-r1 / restart-repair | NodeReplication | 4/6 |
| deepseek-methods-r1 / best-of-n | Anvil | 2/6 |
| deepseek-methods-r1 / best-of-n | IronKV | 1/6 |
| deepseek-methods-r1 / best-of-n | NodeReplication | 3/6 |
| deepseek-methods-r1 / bestfs | Anvil | 2/6 |
| deepseek-methods-r1 / bestfs | IronKV | 0/6 |
| deepseek-methods-r1 / bestfs | NodeReplication | 3/6 |
| deepseek-methods-r1 / mcts | Anvil | 2/6 |
| deepseek-methods-r1 / mcts | IronKV | 1/6 |
| deepseek-methods-r1 / mcts | NodeReplication | 3/6 |
| deepseek-methods-r1 / hierarchical | Anvil | 1/6 |
| deepseek-methods-r1 / hierarchical | IronKV | 1/6 |
| deepseek-methods-r1 / hierarchical | NodeReplication | 2/6 |
| deepseek-methods-r1 / template-search | Anvil | 0/6 |
| deepseek-methods-r1 / template-search | IronKV | 0/6 |
| deepseek-methods-r1 / template-search | NodeReplication | 0/6 |

## Failures and coverage

- deepseek-methods-r1 / direct: `{"context_limit": 2, "invalid_candidate": 5, "solved": 4, "unsolved": 7}`
  Candidate outcomes: `{"compiler_failed": 4, "proof_failed": 19, "unsafe_edit": 2, "verified": 4}`
- deepseek-methods-r1 / restart-repair: `{"context_limit": 2, "inference_error": 1, "invalid_candidate": 3, "solved": 8, "unsolved": 4}`
  Candidate outcomes: `{"compiler_failed": 7, "proof_failed": 20, "syntax_failed": 1, "unsafe_edit": 11, "verified": 8}`
- deepseek-methods-r1 / best-of-n: `{"context_limit": 2, "invalid_candidate": 6, "model_budget": 2, "solved": 6, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 11, "proof_failed": 21, "unsafe_edit": 9, "verified": 6}`
- deepseek-methods-r1 / bestfs: `{"context_limit": 2, "invalid_candidate": 4, "model_budget": 4, "solved": 5, "unsolved": 3}`
  Candidate outcomes: `{"compiler_failed": 10, "proof_failed": 20, "syntax_failed": 1, "unsafe_edit": 11, "verified": 5}`
- deepseek-methods-r1 / mcts: `{"context_limit": 2, "model_budget": 3, "solved": 6, "unsolved": 7}`
  Candidate outcomes: `{"compiler_failed": 11, "proof_failed": 18, "unsafe_edit": 11, "verified": 6}`
- deepseek-methods-r1 / hierarchical: `{"context_limit": 2, "inference_error": 1, "solved": 4, "unproved_subgoal": 10, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 6, "helper_verified": 10, "proof_failed": 19, "unsafe_edit": 3, "verified": 4}`
- deepseek-methods-r1 / template-search: `{"unsolved": 18}`
  Candidate outcomes: `{"compiler_failed": 1, "proof_failed": 41}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 11 | 6 | 54.5% | 0 |
| restart-repair | 29 | 11 | 37.9% | 1 |
| best-of-n | 29 | 10 | 34.5% | 1 |
| bestfs | 29 | 8 | 27.6% | 1 |
| mcts | 28 | 7 | 25.0% | 3 |
| hierarchical | 24 | 16 | 66.7% | 2 |
| template-search | 24 | 24 | 100.0% | 0 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-methods-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| restart-repair | 36 | 42 | 18 | 2 | 3 |
| best-of-n | 40 | 49 | 24 | 2 | 3 |
| bestfs | 22 | 48 | 28 | 2 | 3 |
| mcts | 42 | 47 | 23 | 2 | 3 |
| hierarchical | 46 | 31 | 0 | 4 | 1 |
| template-search | 24 | 0 | 0 | 0 | 0 |
