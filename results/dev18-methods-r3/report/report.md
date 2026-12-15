# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| dev18-methods-r3 / direct | 0/18 | 16 | 10166 | 25 | 55.3 |
| dev18-methods-r3 / restart-repair | 2/18 | 83 | 38974 | 66 | 225.3 |
| dev18-methods-r3 / best-of-n | 3/18 | 88 | 44383 | 59 | 240.3 |
| dev18-methods-r3 / bestfs | 2/18 | 88 | 28710 | 50 | 201.5 |
| dev18-methods-r3 / mcts | 1/18 | 92 | 27442 | 45 | 199.6 |
| dev18-methods-r3 / hierarchical | 0/18 | 35 | 17272 | 22 | 96.3 |
| dev18-methods-r3 / template-search | 0/18 | 0 | 0 | 42 | 18.2 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| dev18-methods-r3 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| dev18-methods-r3 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| dev18-methods-r3 / direct | planner | 0 | 0 | 0 | 0 |
| dev18-methods-r3 / direct | coder | 16 | 40713 | 10166 | 0 |
| dev18-methods-r3 / restart-repair | planner | 0 | 0 | 0 | 0 |
| dev18-methods-r3 / restart-repair | coder | 83 | 251440 | 38974 | 0 |
| dev18-methods-r3 / best-of-n | planner | 16 | 40707 | 2404 | 0 |
| dev18-methods-r3 / best-of-n | coder | 72 | 203440 | 41979 | 0 |
| dev18-methods-r3 / bestfs | planner | 30 | 79712 | 3844 | 0 |
| dev18-methods-r3 / bestfs | coder | 58 | 147901 | 24866 | 0 |
| dev18-methods-r3 / mcts | planner | 44 | 132992 | 5197 | 0 |
| dev18-methods-r3 / mcts | coder | 48 | 133658 | 22245 | 0 |
| dev18-methods-r3 / hierarchical | planner | 16 | 41177 | 5643 | 0 |
| dev18-methods-r3 / hierarchical | coder | 19 | 54704 | 11629 | 0 |
| dev18-methods-r3 / template-search | planner | 0 | 0 | 0 | 0 |
| dev18-methods-r3 / template-search | coder | 0 | 0 | 0 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| dev18-methods-r3 / direct | Anvil | 0/6 |
| dev18-methods-r3 / direct | IronKV | 0/6 |
| dev18-methods-r3 / direct | NodeReplication | 0/6 |
| dev18-methods-r3 / restart-repair | Anvil | 0/6 |
| dev18-methods-r3 / restart-repair | IronKV | 1/6 |
| dev18-methods-r3 / restart-repair | NodeReplication | 1/6 |
| dev18-methods-r3 / best-of-n | Anvil | 1/6 |
| dev18-methods-r3 / best-of-n | IronKV | 1/6 |
| dev18-methods-r3 / best-of-n | NodeReplication | 1/6 |
| dev18-methods-r3 / bestfs | Anvil | 0/6 |
| dev18-methods-r3 / bestfs | IronKV | 1/6 |
| dev18-methods-r3 / bestfs | NodeReplication | 1/6 |
| dev18-methods-r3 / mcts | Anvil | 0/6 |
| dev18-methods-r3 / mcts | IronKV | 0/6 |
| dev18-methods-r3 / mcts | NodeReplication | 1/6 |
| dev18-methods-r3 / hierarchical | Anvil | 0/6 |
| dev18-methods-r3 / hierarchical | IronKV | 0/6 |
| dev18-methods-r3 / hierarchical | NodeReplication | 0/6 |
| dev18-methods-r3 / template-search | Anvil | 0/6 |
| dev18-methods-r3 / template-search | IronKV | 0/6 |
| dev18-methods-r3 / template-search | NodeReplication | 0/6 |

## Failures and coverage

- dev18-methods-r3 / direct: `{"context_limit": 2, "invalid_candidate": 1, "unsolved": 15}`
  Candidate outcomes: `{"compiler_failed": 7, "proof_failed": 18, "syntax_failed": 3, "unsafe_edit": 5}`
- dev18-methods-r3 / restart-repair: `{"context_limit": 2, "solved": 2, "unsolved": 14}`
  Candidate outcomes: `{"compiler_failed": 34, "proof_failed": 30, "syntax_failed": 5, "unsafe_edit": 13, "verified": 2}`
- dev18-methods-r3 / best-of-n: `{"context_limit": 2, "invalid_candidate": 1, "model_budget": 8, "solved": 3, "unsolved": 4}`
  Candidate outcomes: `{"compiler_failed": 28, "proof_failed": 28, "syntax_failed": 10, "unsafe_edit": 14, "verified": 3}`
- dev18-methods-r3 / bestfs: `{"context_limit": 2, "model_budget": 14, "solved": 2}`
  Candidate outcomes: `{"compiler_failed": 26, "proof_failed": 22, "syntax_failed": 12, "unsafe_edit": 10, "verified": 2}`
- dev18-methods-r3 / mcts: `{"context_limit": 2, "model_budget": 15, "solved": 1}`
  Candidate outcomes: `{"compiler_failed": 20, "proof_failed": 24, "syntax_failed": 10, "unsafe_edit": 7, "verified": 1}`
- dev18-methods-r3 / hierarchical: `{"context_limit": 2, "invalid_hierarchy": 2, "unproved_subgoal": 14}`
  Candidate outcomes: `{"compiler_failed": 4, "proof_failed": 18, "syntax_failed": 2, "unsafe_edit": 2}`
- dev18-methods-r3 / template-search: `{"unsolved": 18}`
  Candidate outcomes: `{"compiler_failed": 1, "proof_failed": 41}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 15 | 1 | 6.7% | 0 |
| restart-repair | 66 | 15 | 22.7% | 17 |
| best-of-n | 65 | 14 | 21.5% | 4 |
| bestfs | 54 | 7 | 13.0% | 3 |
| mcts | 44 | 8 | 18.2% | 4 |
| hierarchical | 8 | 1 | 12.5% | 3 |
| template-search | 24 | 24 | 100.0% | 0 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- dev18-methods-r3: equal-family, equal-length-tertile development sample; workers=4, inference concurrency=4.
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
| restart-repair | 49 | 85 | 31 | 2 | 3 |
| best-of-n | 47 | 80 | 31 | 2 | 3 |
| bestfs | 32 | 72 | 42 | 2 | 3 |
| mcts | 37 | 61 | 17 | 2 | 3 |
| hierarchical | 33 | 19 | 0 | 2 | 1 |
| template-search | 24 | 0 | 0 | 0 | 0 |
