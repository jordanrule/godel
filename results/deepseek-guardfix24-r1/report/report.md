# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-guardfix24-r1 / restart-repair | 14/18 | 75 | 297112 | 57 | 2591.2 |
| deepseek-guardfix24-r1 / bestfs | 11/18 | 189 | 643982 | 110 | 5483.4 |
| deepseek-guardfix24-r1 / mcts | 12/18 | 186 | 445621 | 88 | 3744.5 |
| deepseek-guardfix24-r1 / hierarchical | 9/18 | 232 | 640745 | 111 | 5415.8 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-guardfix24-r1 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix24-r1 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-guardfix24-r1 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix24-r1 / restart-repair | coder | 75 | 237353 | 297112 | 259045 | 0 |
| deepseek-guardfix24-r1 / bestfs | planner | 35 | 121916 | 74431 | 63048 | 0 |
| deepseek-guardfix24-r1 / bestfs | coder | 154 | 625761 | 569551 | 504520 | 0 |
| deepseek-guardfix24-r1 / mcts | planner | 70 | 228091 | 126299 | 106597 | 0 |
| deepseek-guardfix24-r1 / mcts | coder | 116 | 401624 | 319322 | 266422 | 0 |
| deepseek-guardfix24-r1 / hierarchical | planner | 40 | 117273 | 174987 | 155244 | 0 |
| deepseek-guardfix24-r1 / hierarchical | coder | 192 | 641826 | 465758 | 407347 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-guardfix24-r1 / restart-repair | Anvil | 4/6 |
| deepseek-guardfix24-r1 / restart-repair | IronKV | 4/6 |
| deepseek-guardfix24-r1 / restart-repair | NodeReplication | 6/6 |
| deepseek-guardfix24-r1 / bestfs | Anvil | 2/6 |
| deepseek-guardfix24-r1 / bestfs | IronKV | 3/6 |
| deepseek-guardfix24-r1 / bestfs | NodeReplication | 6/6 |
| deepseek-guardfix24-r1 / mcts | Anvil | 3/6 |
| deepseek-guardfix24-r1 / mcts | IronKV | 5/6 |
| deepseek-guardfix24-r1 / mcts | NodeReplication | 4/6 |
| deepseek-guardfix24-r1 / hierarchical | Anvil | 3/6 |
| deepseek-guardfix24-r1 / hierarchical | IronKV | 2/6 |
| deepseek-guardfix24-r1 / hierarchical | NodeReplication | 4/6 |

## Failures and coverage

- deepseek-guardfix24-r1 / restart-repair: `{"context_limit": 2, "solved": 14, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 14, "proof_failed": 29, "syntax_failed": 13, "unsafe_edit": 4, "verified": 14}`
- deepseek-guardfix24-r1 / bestfs: `{"context_limit": 2, "model_budget": 5, "solved": 11}`
  Candidate outcomes: `{"compiler_failed": 40, "proof_failed": 59, "syntax_failed": 6, "unsafe_edit": 7, "verified": 11}`
- deepseek-guardfix24-r1 / mcts: `{"context_limit": 2, "model_budget": 3, "solved": 12, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 36, "proof_failed": 40, "syntax_failed": 4, "unsafe_edit": 10, "verified": 12}`
- deepseek-guardfix24-r1 / hierarchical: `{"context_limit": 2, "model_budget": 7, "solved": 9}`
  Candidate outcomes: `{"compiler_failed": 34, "helper_verified": 30, "proof_failed": 38, "syntax_failed": 5, "unsafe_edit": 36, "verified": 9}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| restart-repair | 56 | 26 | 46.4% | 4 |
| bestfs | 105 | 53 | 50.5% | 2 |
| mcts | 84 | 35 | 41.7% | 10 |
| hierarchical | 134 | 60 | 44.8% | 31 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-guardfix24-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| restart-repair | 27 | 62 | 9 | 6 | 4 |
| bestfs | 38 | 112 | 77 | 3 | 4 |
| mcts | 50 | 96 | 33 | 4 | 5 |
| hierarchical | 222 | 188 | 88 | 12 | 21 |
