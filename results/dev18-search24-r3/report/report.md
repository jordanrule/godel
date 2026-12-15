# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| dev18-search24-r3 / restart-repair | 1/18 | 135 | 73000 | 80 | 366.7 |
| dev18-search24-r3 / bestfs | 3/18 | 329 | 130499 | 125 | 674.2 |
| dev18-search24-r3 / mcts | 1/18 | 370 | 126183 | 92 | 770.6 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| dev18-search24-r3 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| dev18-search24-r3 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| dev18-search24-r3 / restart-repair | planner | 0 | 0 | 0 | 0 |
| dev18-search24-r3 / restart-repair | coder | 135 | 405469 | 73000 | 0 |
| dev18-search24-r3 / bestfs | planner | 69 | 203523 | 10250 | 0 |
| dev18-search24-r3 / bestfs | coder | 260 | 773988 | 120249 | 0 |
| dev18-search24-r3 / mcts | planner | 160 | 471614 | 23867 | 0 |
| dev18-search24-r3 / mcts | coder | 210 | 596256 | 102316 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| dev18-search24-r3 / restart-repair | Anvil | 0/6 |
| dev18-search24-r3 / restart-repair | IronKV | 0/6 |
| dev18-search24-r3 / restart-repair | NodeReplication | 1/6 |
| dev18-search24-r3 / bestfs | Anvil | 1/6 |
| dev18-search24-r3 / bestfs | IronKV | 1/6 |
| dev18-search24-r3 / bestfs | NodeReplication | 1/6 |
| dev18-search24-r3 / mcts | Anvil | 0/6 |
| dev18-search24-r3 / mcts | IronKV | 1/6 |
| dev18-search24-r3 / mcts | NodeReplication | 0/6 |

## Failures and coverage

- dev18-search24-r3 / restart-repair: `{"context_limit": 2, "invalid_candidate": 1, "solved": 1, "unsolved": 14}`
  Candidate outcomes: `{"compiler_failed": 44, "proof_failed": 35, "syntax_failed": 13, "unsafe_edit": 17, "verified": 1}`
- dev18-search24-r3 / bestfs: `{"context_limit": 2, "model_budget": 12, "solved": 3, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 83, "proof_failed": 39, "syntax_failed": 53, "unsafe_edit": 45, "verified": 3}`
- dev18-search24-r3 / mcts: `{"context_limit": 2, "model_budget": 15, "solved": 1}`
  Candidate outcomes: `{"compiler_failed": 51, "proof_failed": 40, "syntax_failed": 46, "unsafe_edit": 38, "verified": 1}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| restart-repair | 92 | 19 | 20.7% | 40 |
| bestfs | 205 | 25 | 12.2% | 53 |
| mcts | 158 | 24 | 15.2% | 45 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- dev18-search24-r3: equal-family, equal-length-tertile development sample; workers=4, inference concurrency=4.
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
| restart-repair | 63 | 137 | 45 | 5 | 4 |
| bestfs | 71 | 272 | 203 | 3 | 4 |
| mcts | 118 | 224 | 105 | 4 | 5 |
