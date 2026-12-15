# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| dev18-methods-r1 / direct | 0/18 | 16 | 6906 | 27 | 55.4 |
| dev18-methods-r1 / restart-repair | 0/18 | 85 | 38134 | 73 | 240.8 |
| dev18-methods-r1 / best-of-n | 0/18 | 92 | 44178 | 59 | 244.8 |
| dev18-methods-r1 / bestfs | 0/18 | 96 | 28445 | 53 | 280.7 |
| dev18-methods-r1 / mcts | 1/18 | 90 | 24121 | 43 | 163.4 |
| dev18-methods-r1 / hierarchical | 0/18 | 33 | 19514 | 21 | 118.0 |
| dev18-methods-r1 / template-search | 0/18 | 0 | 0 | 42 | 18.3 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| dev18-methods-r1 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| dev18-methods-r1 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| dev18-methods-r1 / direct | planner | 0 | 0 | 0 | 0 |
| dev18-methods-r1 / direct | coder | 16 | 40713 | 6906 | 0 |
| dev18-methods-r1 / restart-repair | planner | 0 | 0 | 0 | 0 |
| dev18-methods-r1 / restart-repair | coder | 85 | 249692 | 38134 | 0 |
| dev18-methods-r1 / best-of-n | planner | 16 | 40707 | 2266 | 0 |
| dev18-methods-r1 / best-of-n | coder | 76 | 212178 | 41912 | 0 |
| dev18-methods-r1 / bestfs | planner | 32 | 89495 | 4020 | 0 |
| dev18-methods-r1 / bestfs | coder | 64 | 172697 | 24425 | 0 |
| dev18-methods-r1 / mcts | planner | 40 | 113401 | 4779 | 0 |
| dev18-methods-r1 / mcts | coder | 50 | 140148 | 19342 | 0 |
| dev18-methods-r1 / hierarchical | planner | 16 | 41177 | 5909 | 0 |
| dev18-methods-r1 / hierarchical | coder | 17 | 41119 | 13605 | 0 |
| dev18-methods-r1 / template-search | planner | 0 | 0 | 0 | 0 |
| dev18-methods-r1 / template-search | coder | 0 | 0 | 0 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| dev18-methods-r1 / direct | Anvil | 0/6 |
| dev18-methods-r1 / direct | IronKV | 0/6 |
| dev18-methods-r1 / direct | NodeReplication | 0/6 |
| dev18-methods-r1 / restart-repair | Anvil | 0/6 |
| dev18-methods-r1 / restart-repair | IronKV | 0/6 |
| dev18-methods-r1 / restart-repair | NodeReplication | 0/6 |
| dev18-methods-r1 / best-of-n | Anvil | 0/6 |
| dev18-methods-r1 / best-of-n | IronKV | 0/6 |
| dev18-methods-r1 / best-of-n | NodeReplication | 0/6 |
| dev18-methods-r1 / bestfs | Anvil | 0/6 |
| dev18-methods-r1 / bestfs | IronKV | 0/6 |
| dev18-methods-r1 / bestfs | NodeReplication | 0/6 |
| dev18-methods-r1 / mcts | Anvil | 0/6 |
| dev18-methods-r1 / mcts | IronKV | 0/6 |
| dev18-methods-r1 / mcts | NodeReplication | 1/6 |
| dev18-methods-r1 / hierarchical | Anvil | 0/6 |
| dev18-methods-r1 / hierarchical | IronKV | 0/6 |
| dev18-methods-r1 / hierarchical | NodeReplication | 0/6 |
| dev18-methods-r1 / template-search | Anvil | 0/6 |
| dev18-methods-r1 / template-search | IronKV | 0/6 |
| dev18-methods-r1 / template-search | NodeReplication | 0/6 |

## Failures and coverage

- dev18-methods-r1 / direct: `{"context_limit": 2, "unsolved": 16}`
  Candidate outcomes: `{"compiler_failed": 8, "proof_failed": 19, "syntax_failed": 2, "unsafe_edit": 5}`
- dev18-methods-r1 / restart-repair: `{"context_limit": 2, "invalid_candidate": 1, "unsolved": 15}`
  Candidate outcomes: `{"compiler_failed": 41, "proof_failed": 32, "syntax_failed": 5, "unsafe_edit": 10}`
- dev18-methods-r1 / best-of-n: `{"context_limit": 2, "invalid_candidate": 1, "model_budget": 9, "unsolved": 6}`
  Candidate outcomes: `{"compiler_failed": 36, "proof_failed": 23, "syntax_failed": 9, "unsafe_edit": 12}`
- dev18-methods-r1 / bestfs: `{"context_limit": 2, "model_budget": 16}`
  Candidate outcomes: `{"compiler_failed": 30, "proof_failed": 23, "syntax_failed": 16, "unsafe_edit": 11}`
- dev18-methods-r1 / mcts: `{"context_limit": 2, "model_budget": 13, "solved": 1, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 16, "proof_failed": 26, "syntax_failed": 9, "unsafe_edit": 11, "verified": 1}`
- dev18-methods-r1 / hierarchical: `{"context_limit": 2, "invalid_hierarchy": 2, "unproved_subgoal": 14}`
  Candidate outcomes: `{"compiler_failed": 4, "proof_failed": 17, "syntax_failed": 1, "unsafe_edit": 2}`
- dev18-methods-r1 / template-search: `{"unsolved": 18}`
  Candidate outcomes: `{"compiler_failed": 1, "proof_failed": 41}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 16 | 2 | 12.5% | 0 |
| restart-repair | 70 | 15 | 21.4% | 14 |
| best-of-n | 62 | 6 | 9.7% | 10 |
| bestfs | 62 | 6 | 9.7% | 2 |
| mcts | 45 | 10 | 22.2% | 4 |
| hierarchical | 6 | 0 | 0.0% | 2 |
| template-search | 24 | 24 | 100.0% | 0 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- dev18-methods-r1: equal-family, equal-length-tertile development sample; workers=4, inference concurrency=4.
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
| best-of-n | 48 | 85 | 32 | 2 | 3 |
| bestfs | 34 | 80 | 48 | 2 | 3 |
| mcts | 38 | 60 | 20 | 2 | 3 |
| hierarchical | 31 | 17 | 0 | 2 | 1 |
| template-search | 24 | 0 | 0 | 0 | 0 |
