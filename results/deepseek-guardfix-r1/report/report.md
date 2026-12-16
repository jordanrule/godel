# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-guardfix-r1 / direct | 7/18 | 21 | 71532 | 33 | 620.7 |
| deepseek-guardfix-r1 / restart-repair | 13/18 | 42 | 162747 | 46 | 1368.3 |
| deepseek-guardfix-r1 / best-of-n | 8/18 | 70 | 243316 | 50 | 2071.6 |
| deepseek-guardfix-r1 / bestfs | 10/18 | 63 | 194216 | 46 | 1630.0 |
| deepseek-guardfix-r1 / mcts | 9/18 | 71 | 185093 | 44 | 1554.0 |
| deepseek-guardfix-r1 / hierarchical | 4/18 | 88 | 250623 | 54 | 2036.8 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-guardfix-r1 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix-r1 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-guardfix-r1 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix-r1 / direct | coder | 21 | 61117 | 71532 | 63624 | 0 |
| deepseek-guardfix-r1 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix-r1 / restart-repair | coder | 42 | 125657 | 162747 | 144480 | 0 |
| deepseek-guardfix-r1 / best-of-n | planner | 16 | 42117 | 29268 | 24397 | 0 |
| deepseek-guardfix-r1 / best-of-n | coder | 54 | 186926 | 214048 | 189105 | 0 |
| deepseek-guardfix-r1 / bestfs | planner | 18 | 46772 | 25858 | 21443 | 0 |
| deepseek-guardfix-r1 / bestfs | coder | 45 | 126866 | 168358 | 152940 | 0 |
| deepseek-guardfix-r1 / mcts | planner | 28 | 83937 | 46893 | 40243 | 0 |
| deepseek-guardfix-r1 / mcts | coder | 43 | 143013 | 138200 | 117723 | 0 |
| deepseek-guardfix-r1 / hierarchical | planner | 26 | 72926 | 85657 | 74724 | 0 |
| deepseek-guardfix-r1 / hierarchical | coder | 62 | 189762 | 164966 | 145589 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-guardfix-r1 / direct | Anvil | 2/6 |
| deepseek-guardfix-r1 / direct | IronKV | 2/6 |
| deepseek-guardfix-r1 / direct | NodeReplication | 3/6 |
| deepseek-guardfix-r1 / restart-repair | Anvil | 4/6 |
| deepseek-guardfix-r1 / restart-repair | IronKV | 3/6 |
| deepseek-guardfix-r1 / restart-repair | NodeReplication | 6/6 |
| deepseek-guardfix-r1 / best-of-n | Anvil | 2/6 |
| deepseek-guardfix-r1 / best-of-n | IronKV | 1/6 |
| deepseek-guardfix-r1 / best-of-n | NodeReplication | 5/6 |
| deepseek-guardfix-r1 / bestfs | Anvil | 3/6 |
| deepseek-guardfix-r1 / bestfs | IronKV | 3/6 |
| deepseek-guardfix-r1 / bestfs | NodeReplication | 4/6 |
| deepseek-guardfix-r1 / mcts | Anvil | 3/6 |
| deepseek-guardfix-r1 / mcts | IronKV | 2/6 |
| deepseek-guardfix-r1 / mcts | NodeReplication | 4/6 |
| deepseek-guardfix-r1 / hierarchical | Anvil | 2/6 |
| deepseek-guardfix-r1 / hierarchical | IronKV | 0/6 |
| deepseek-guardfix-r1 / hierarchical | NodeReplication | 2/6 |

## Failures and coverage

- deepseek-guardfix-r1 / direct: `{"context_limit": 2, "solved": 7, "unsolved": 9}`
  Candidate outcomes: `{"compiler_failed": 7, "proof_failed": 19, "unsafe_edit": 1, "verified": 7}`
- deepseek-guardfix-r1 / restart-repair: `{"context_limit": 2, "model_budget": 3, "solved": 13}`
  Candidate outcomes: `{"compiler_failed": 7, "proof_failed": 26, "unsafe_edit": 4, "verified": 13}`
- deepseek-guardfix-r1 / best-of-n: `{"context_limit": 2, "invalid_candidate": 1, "model_budget": 7, "solved": 8}`
  Candidate outcomes: `{"compiler_failed": 16, "proof_failed": 26, "unsafe_edit": 3, "verified": 8}`
- deepseek-guardfix-r1 / bestfs: `{"context_limit": 2, "invalid_candidate": 1, "model_budget": 5, "solved": 10}`
  Candidate outcomes: `{"compiler_failed": 11, "proof_failed": 25, "syntax_failed": 2, "unsafe_edit": 2, "verified": 10}`
- deepseek-guardfix-r1 / mcts: `{"context_limit": 2, "model_budget": 6, "solved": 9, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 14, "proof_failed": 21, "syntax_failed": 4, "unsafe_edit": 2, "verified": 9}`
- deepseek-guardfix-r1 / hierarchical: `{"context_limit": 2, "model_budget": 12, "solved": 4}`
  Candidate outcomes: `{"compiler_failed": 17, "helper_verified": 15, "proof_failed": 18, "syntax_failed": 3, "unsafe_edit": 9, "verified": 4}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 16 | 9 | 56.2% | 0 |
| restart-repair | 32 | 22 | 68.8% | 0 |
| best-of-n | 35 | 17 | 48.6% | 1 |
| bestfs | 32 | 18 | 56.2% | 0 |
| mcts | 32 | 13 | 40.6% | 2 |
| hierarchical | 48 | 20 | 41.7% | 1 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-guardfix-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| restart-repair | 28 | 37 | 10 | 2 | 3 |
| best-of-n | 32 | 47 | 16 | 2 | 3 |
| bestfs | 23 | 36 | 18 | 2 | 3 |
| mcts | 31 | 41 | 13 | 2 | 3 |
| hierarchical | 90 | 63 | 20 | 4 | 4 |
