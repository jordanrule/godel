# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-search24-r1 / restart-repair | 11/18 | 100 | 362450 | 62 | 3008.8 |
| deepseek-search24-r1 / bestfs | 10/18 | 155 | 450412 | 85 | 3772.7 |
| deepseek-search24-r1 / mcts | 10/18 | 159 | 411979 | 72 | 3471.6 |
| deepseek-search24-r1 / hierarchical | 7/18 | 270 | 697014 | 92 | 5523.3 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-search24-r1 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-search24-r1 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-search24-r1 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-search24-r1 / restart-repair | coder | 100 | 339239 | 362450 | 316108 | 0 |
| deepseek-search24-r1 / bestfs | planner | 30 | 81970 | 53017 | 43949 | 0 |
| deepseek-search24-r1 / bestfs | coder | 125 | 365024 | 397395 | 349263 | 0 |
| deepseek-search24-r1 / mcts | planner | 56 | 173747 | 99460 | 81662 | 0 |
| deepseek-search24-r1 / mcts | coder | 103 | 328564 | 312519 | 270800 | 0 |
| deepseek-search24-r1 / hierarchical | planner | 49 | 147281 | 190988 | 166895 | 0 |
| deepseek-search24-r1 / hierarchical | coder | 221 | 651086 | 506026 | 442149 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-search24-r1 / restart-repair | Anvil | 4/6 |
| deepseek-search24-r1 / restart-repair | IronKV | 2/6 |
| deepseek-search24-r1 / restart-repair | NodeReplication | 5/6 |
| deepseek-search24-r1 / bestfs | Anvil | 3/6 |
| deepseek-search24-r1 / bestfs | IronKV | 3/6 |
| deepseek-search24-r1 / bestfs | NodeReplication | 4/6 |
| deepseek-search24-r1 / mcts | Anvil | 3/6 |
| deepseek-search24-r1 / mcts | IronKV | 2/6 |
| deepseek-search24-r1 / mcts | NodeReplication | 5/6 |
| deepseek-search24-r1 / hierarchical | Anvil | 3/6 |
| deepseek-search24-r1 / hierarchical | IronKV | 1/6 |
| deepseek-search24-r1 / hierarchical | NodeReplication | 3/6 |

## Failures and coverage

- deepseek-search24-r1 / restart-repair: `{"context_limit": 2, "solved": 11, "unsolved": 5}`
  Candidate outcomes: `{"compiler_failed": 20, "proof_failed": 31, "syntax_failed": 5, "unsafe_edit": 21, "verified": 11}`
- deepseek-search24-r1 / bestfs: `{"context_limit": 2, "model_budget": 3, "solved": 10, "unsolved": 3}`
  Candidate outcomes: `{"compiler_failed": 34, "proof_failed": 41, "unsafe_edit": 30, "verified": 10}`
- deepseek-search24-r1 / mcts: `{"context_limit": 2, "model_budget": 2, "solved": 10, "unsolved": 4}`
  Candidate outcomes: `{"compiler_failed": 24, "proof_failed": 38, "syntax_failed": 2, "unsafe_edit": 25, "verified": 10}`
- deepseek-search24-r1 / hierarchical: `{"context_limit": 2, "model_budget": 8, "solved": 7, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 39, "helper_verified": 23, "proof_failed": 23, "syntax_failed": 7, "unsafe_edit": 70, "verified": 7}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| restart-repair | 70 | 25 | 35.7% | 5 |
| bestfs | 97 | 34 | 35.1% | 0 |
| mcts | 81 | 31 | 38.3% | 1 |
| hierarchical | 151 | 36 | 23.8% | 36 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-search24-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| restart-repair | 41 | 77 | 23 | 6 | 4 |
| bestfs | 32 | 100 | 70 | 3 | 4 |
| mcts | 50 | 84 | 32 | 4 | 4 |
| hierarchical | 255 | 223 | 140 | 9 | 21 |
