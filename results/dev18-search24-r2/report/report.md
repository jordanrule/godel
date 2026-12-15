# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| dev18-search24-r2 / restart-repair | 1/18 | 160 | 91806 | 104 | 460.0 |
| dev18-search24-r2 / bestfs | 3/18 | 311 | 134540 | 111 | 744.4 |
| dev18-search24-r2 / mcts | 0/18 | 346 | 113080 | 88 | 661.7 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| dev18-search24-r2 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| dev18-search24-r2 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| dev18-search24-r2 / restart-repair | planner | 0 | 0 | 0 | 0 |
| dev18-search24-r2 / restart-repair | coder | 160 | 471608 | 91806 | 0 |
| dev18-search24-r2 / bestfs | planner | 66 | 197245 | 9661 | 0 |
| dev18-search24-r2 / bestfs | coder | 245 | 736022 | 124879 | 0 |
| dev18-search24-r2 / mcts | planner | 149 | 457998 | 20938 | 0 |
| dev18-search24-r2 / mcts | coder | 197 | 578303 | 92142 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| dev18-search24-r2 / restart-repair | Anvil | 0/6 |
| dev18-search24-r2 / restart-repair | IronKV | 0/6 |
| dev18-search24-r2 / restart-repair | NodeReplication | 1/6 |
| dev18-search24-r2 / bestfs | Anvil | 0/6 |
| dev18-search24-r2 / bestfs | IronKV | 2/6 |
| dev18-search24-r2 / bestfs | NodeReplication | 1/6 |
| dev18-search24-r2 / mcts | Anvil | 0/6 |
| dev18-search24-r2 / mcts | IronKV | 0/6 |
| dev18-search24-r2 / mcts | NodeReplication | 0/6 |

## Failures and coverage

- dev18-search24-r2 / restart-repair: `{"context_limit": 2, "invalid_candidate": 2, "solved": 1, "unsolved": 13}`
  Candidate outcomes: `{"compiler_failed": 60, "proof_failed": 43, "syntax_failed": 15, "unsafe_edit": 15, "verified": 1}`
- dev18-search24-r2 / bestfs: `{"context_limit": 2, "invalid_candidate": 1, "model_budget": 12, "solved": 3}`
  Candidate outcomes: `{"compiler_failed": 65, "proof_failed": 43, "syntax_failed": 63, "unsafe_edit": 42, "verified": 3}`
- dev18-search24-r2 / mcts: `{"context_limit": 2, "model_budget": 14, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 50, "proof_failed": 38, "syntax_failed": 42, "unsafe_edit": 38}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| restart-repair | 116 | 27 | 23.3% | 38 |
| bestfs | 198 | 29 | 14.6% | 44 |
| mcts | 150 | 21 | 14.0% | 43 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- dev18-search24-r2: equal-family, equal-length-tertile development sample; workers=4, inference concurrency=4.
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
| restart-repair | 64 | 162 | 46 | 6 | 4 |
| bestfs | 68 | 257 | 191 | 5 | 4 |
| mcts | 109 | 209 | 98 | 4 | 4 |
