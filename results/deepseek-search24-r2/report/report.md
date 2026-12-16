# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-search24-r2 / restart-repair | 9/18 | 100 | 376131 | 63 | 3163.8 |
| deepseek-search24-r2 / bestfs | 10/18 | 155 | 495653 | 82 | 4055.3 |
| deepseek-search24-r2 / mcts | 8/18 | 170 | 484341 | 69 | 4048.7 |
| deepseek-search24-r2 / hierarchical | 9/18 | 248 | 607722 | 85 | 4915.3 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-search24-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-search24-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-search24-r2 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-search24-r2 / restart-repair | coder | 100 | 353800 | 376131 | 326240 | 0 |
| deepseek-search24-r2 / bestfs | planner | 31 | 92249 | 62724 | 52681 | 0 |
| deepseek-search24-r2 / bestfs | coder | 124 | 395202 | 432929 | 381900 | 0 |
| deepseek-search24-r2 / mcts | planner | 56 | 166394 | 106244 | 89467 | 0 |
| deepseek-search24-r2 / mcts | coder | 114 | 364926 | 378097 | 329484 | 0 |
| deepseek-search24-r2 / hierarchical | planner | 43 | 131609 | 162423 | 141761 | 0 |
| deepseek-search24-r2 / hierarchical | coder | 205 | 612715 | 445299 | 396205 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-search24-r2 / restart-repair | Anvil | 3/6 |
| deepseek-search24-r2 / restart-repair | IronKV | 2/6 |
| deepseek-search24-r2 / restart-repair | NodeReplication | 4/6 |
| deepseek-search24-r2 / bestfs | Anvil | 3/6 |
| deepseek-search24-r2 / bestfs | IronKV | 3/6 |
| deepseek-search24-r2 / bestfs | NodeReplication | 4/6 |
| deepseek-search24-r2 / mcts | Anvil | 2/6 |
| deepseek-search24-r2 / mcts | IronKV | 2/6 |
| deepseek-search24-r2 / mcts | NodeReplication | 4/6 |
| deepseek-search24-r2 / hierarchical | Anvil | 3/6 |
| deepseek-search24-r2 / hierarchical | IronKV | 2/6 |
| deepseek-search24-r2 / hierarchical | NodeReplication | 4/6 |

## Failures and coverage

- deepseek-search24-r2 / restart-repair: `{"context_limit": 2, "solved": 9, "unsolved": 7}`
  Candidate outcomes: `{"compiler_failed": 19, "proof_failed": 35, "syntax_failed": 2, "unsafe_edit": 21, "verified": 9}`
- deepseek-search24-r2 / bestfs: `{"context_limit": 2, "model_budget": 3, "solved": 10, "unsolved": 3}`
  Candidate outcomes: `{"compiler_failed": 29, "proof_failed": 43, "unsafe_edit": 28, "verified": 10}`
- deepseek-search24-r2 / mcts: `{"context_limit": 2, "model_budget": 4, "solved": 8, "unsolved": 4}`
  Candidate outcomes: `{"compiler_failed": 29, "proof_failed": 32, "syntax_failed": 4, "unsafe_edit": 28, "verified": 8}`
- deepseek-search24-r2 / hierarchical: `{"context_limit": 2, "model_budget": 7, "solved": 9}`
  Candidate outcomes: `{"compiler_failed": 30, "helper_verified": 23, "proof_failed": 23, "syntax_failed": 4, "unsafe_edit": 52, "verified": 9}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| restart-repair | 68 | 27 | 39.7% | 4 |
| bestfs | 92 | 36 | 39.1% | 1 |
| mcts | 83 | 23 | 27.7% | 3 |
| hierarchical | 123 | 38 | 30.9% | 44 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-search24-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| restart-repair | 39 | 74 | 21 | 6 | 4 |
| bestfs | 33 | 97 | 66 | 3 | 4 |
| mcts | 57 | 89 | 39 | 4 | 5 |
| hierarchical | 242 | 202 | 127 | 8 | 21 |
