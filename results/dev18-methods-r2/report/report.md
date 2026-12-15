# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| dev18-methods-r2 / direct | 0/18 | 16 | 12306 | 26 | 74.2 |
| dev18-methods-r2 / restart-repair | 1/18 | 85 | 40574 | 65 | 285.6 |
| dev18-methods-r2 / best-of-n | 2/18 | 92 | 44281 | 59 | 240.4 |
| dev18-methods-r2 / bestfs | 1/18 | 94 | 32134 | 54 | 209.5 |
| dev18-methods-r2 / mcts | 1/18 | 90 | 27540 | 43 | 220.9 |
| dev18-methods-r2 / hierarchical | 0/18 | 33 | 14894 | 22 | 92.2 |
| dev18-methods-r2 / template-search | 0/18 | 0 | 0 | 42 | 18.3 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| dev18-methods-r2 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| dev18-methods-r2 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| dev18-methods-r2 / direct | planner | 0 | 0 | 0 | 0 |
| dev18-methods-r2 / direct | coder | 16 | 40713 | 12306 | 0 |
| dev18-methods-r2 / restart-repair | planner | 0 | 0 | 0 | 0 |
| dev18-methods-r2 / restart-repair | coder | 85 | 251154 | 40574 | 0 |
| dev18-methods-r2 / best-of-n | planner | 16 | 40707 | 2038 | 0 |
| dev18-methods-r2 / best-of-n | coder | 76 | 216812 | 42243 | 0 |
| dev18-methods-r2 / bestfs | planner | 31 | 90796 | 3631 | 0 |
| dev18-methods-r2 / bestfs | coder | 63 | 173929 | 28503 | 0 |
| dev18-methods-r2 / mcts | planner | 39 | 119279 | 4509 | 0 |
| dev18-methods-r2 / mcts | coder | 51 | 140560 | 23031 | 0 |
| dev18-methods-r2 / hierarchical | planner | 16 | 41177 | 5617 | 0 |
| dev18-methods-r2 / hierarchical | coder | 17 | 44845 | 9277 | 0 |
| dev18-methods-r2 / template-search | planner | 0 | 0 | 0 | 0 |
| dev18-methods-r2 / template-search | coder | 0 | 0 | 0 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| dev18-methods-r2 / direct | Anvil | 0/6 |
| dev18-methods-r2 / direct | IronKV | 0/6 |
| dev18-methods-r2 / direct | NodeReplication | 0/6 |
| dev18-methods-r2 / restart-repair | Anvil | 0/6 |
| dev18-methods-r2 / restart-repair | IronKV | 0/6 |
| dev18-methods-r2 / restart-repair | NodeReplication | 1/6 |
| dev18-methods-r2 / best-of-n | Anvil | 0/6 |
| dev18-methods-r2 / best-of-n | IronKV | 1/6 |
| dev18-methods-r2 / best-of-n | NodeReplication | 1/6 |
| dev18-methods-r2 / bestfs | Anvil | 0/6 |
| dev18-methods-r2 / bestfs | IronKV | 0/6 |
| dev18-methods-r2 / bestfs | NodeReplication | 1/6 |
| dev18-methods-r2 / mcts | Anvil | 0/6 |
| dev18-methods-r2 / mcts | IronKV | 0/6 |
| dev18-methods-r2 / mcts | NodeReplication | 1/6 |
| dev18-methods-r2 / hierarchical | Anvil | 0/6 |
| dev18-methods-r2 / hierarchical | IronKV | 0/6 |
| dev18-methods-r2 / hierarchical | NodeReplication | 0/6 |
| dev18-methods-r2 / template-search | Anvil | 0/6 |
| dev18-methods-r2 / template-search | IronKV | 0/6 |
| dev18-methods-r2 / template-search | NodeReplication | 0/6 |

## Failures and coverage

- dev18-methods-r2 / direct: `{"context_limit": 2, "invalid_candidate": 3, "unsolved": 13}`
  Candidate outcomes: `{"compiler_failed": 6, "proof_failed": 20, "syntax_failed": 2, "unsafe_edit": 3}`
- dev18-methods-r2 / restart-repair: `{"context_limit": 2, "invalid_candidate": 1, "solved": 1, "unsolved": 14}`
  Candidate outcomes: `{"compiler_failed": 36, "proof_failed": 28, "syntax_failed": 10, "unsafe_edit": 15, "verified": 1}`
- dev18-methods-r2 / best-of-n: `{"context_limit": 2, "invalid_candidate": 1, "model_budget": 7, "solved": 2, "unsolved": 6}`
  Candidate outcomes: `{"compiler_failed": 29, "proof_failed": 28, "syntax_failed": 13, "unsafe_edit": 10, "verified": 2}`
- dev18-methods-r2 / bestfs: `{"context_limit": 2, "model_budget": 15, "solved": 1}`
  Candidate outcomes: `{"compiler_failed": 27, "proof_failed": 26, "syntax_failed": 11, "unsafe_edit": 14, "verified": 1}`
- dev18-methods-r2 / mcts: `{"context_limit": 2, "model_budget": 14, "solved": 1, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 18, "proof_failed": 24, "syntax_failed": 9, "unsafe_edit": 13, "verified": 1}`
- dev18-methods-r2 / hierarchical: `{"context_limit": 2, "invalid_hierarchy": 3, "unproved_subgoal": 13}`
  Candidate outcomes: `{"compiler_failed": 5, "proof_failed": 17, "syntax_failed": 1, "unsafe_edit": 3}`
- dev18-methods-r2 / template-search: `{"unsolved": 18}`
  Candidate outcomes: `{"compiler_failed": 1, "proof_failed": 41}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 13 | 3 | 23.1% | 0 |
| restart-repair | 72 | 12 | 16.7% | 12 |
| best-of-n | 64 | 13 | 20.3% | 10 |
| bestfs | 61 | 10 | 16.4% | 2 |
| mcts | 47 | 8 | 17.0% | 4 |
| hierarchical | 8 | 0 | 0.0% | 3 |
| template-search | 24 | 24 | 100.0% | 0 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- dev18-methods-r2: equal-family, equal-length-tertile development sample; workers=4, inference concurrency=4.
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
| restart-repair | 50 | 87 | 32 | 2 | 3 |
| best-of-n | 47 | 83 | 31 | 2 | 3 |
| bestfs | 33 | 78 | 47 | 2 | 3 |
| mcts | 41 | 60 | 21 | 2 | 3 |
| hierarchical | 30 | 17 | 0 | 2 | 1 |
| template-search | 24 | 0 | 0 | 0 | 0 |
