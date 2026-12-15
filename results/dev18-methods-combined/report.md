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
| dev18-methods-r2 / direct | 0/18 | 16 | 12306 | 26 | 74.2 |
| dev18-methods-r2 / restart-repair | 1/18 | 85 | 40574 | 65 | 285.6 |
| dev18-methods-r2 / best-of-n | 2/18 | 92 | 44281 | 59 | 240.4 |
| dev18-methods-r2 / bestfs | 1/18 | 94 | 32134 | 54 | 209.5 |
| dev18-methods-r2 / mcts | 1/18 | 90 | 27540 | 43 | 220.9 |
| dev18-methods-r2 / hierarchical | 0/18 | 33 | 14894 | 22 | 92.2 |
| dev18-methods-r2 / template-search | 0/18 | 0 | 0 | 42 | 18.3 |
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
| dev18-methods-r1 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| dev18-methods-r1 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| dev18-methods-r2 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| dev18-methods-r2 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| dev18-methods-r3 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| dev18-methods-r3 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |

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
| direct | 16 | 2 | 12.5% | 0 |
| restart-repair | 70 | 15 | 21.4% | 14 |
| best-of-n | 62 | 6 | 9.7% | 10 |
| bestfs | 62 | 6 | 9.7% | 2 |
| mcts | 45 | 10 | 22.2% | 4 |
| hierarchical | 6 | 0 | 0.0% | 2 |
| template-search | 24 | 24 | 100.0% | 0 |
| direct | 13 | 3 | 23.1% | 0 |
| restart-repair | 72 | 12 | 16.7% | 12 |
| best-of-n | 64 | 13 | 20.3% | 10 |
| bestfs | 61 | 10 | 16.4% | 2 |
| mcts | 47 | 8 | 17.0% | 4 |
| hierarchical | 8 | 0 | 0.0% | 3 |
| template-search | 24 | 24 | 100.0% | 0 |
| direct | 15 | 1 | 6.7% | 0 |
| restart-repair | 66 | 15 | 22.7% | 17 |
| best-of-n | 65 | 14 | 21.5% | 4 |
| bestfs | 54 | 7 | 13.0% | 3 |
| mcts | 44 | 8 | 18.2% | 4 |
| hierarchical | 8 | 1 | 12.5% | 3 |
| template-search | 24 | 24 | 100.0% | 0 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- dev18-methods-r1: equal-family, equal-length-tertile development sample; workers=4, inference concurrency=4.
- dev18-methods-r2: equal-family, equal-length-tertile development sample; workers=4, inference concurrency=4.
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
| restart-repair | 50 | 87 | 32 | 2 | 3 |
| best-of-n | 48 | 85 | 32 | 2 | 3 |
| bestfs | 34 | 80 | 48 | 2 | 3 |
| mcts | 38 | 60 | 20 | 2 | 3 |
| hierarchical | 31 | 17 | 0 | 2 | 1 |
| template-search | 24 | 0 | 0 | 0 | 0 |
| direct | 18 | 18 | 0 | 1 | 1 |
| restart-repair | 50 | 87 | 32 | 2 | 3 |
| best-of-n | 47 | 83 | 31 | 2 | 3 |
| bestfs | 33 | 78 | 47 | 2 | 3 |
| mcts | 41 | 60 | 21 | 2 | 3 |
| hierarchical | 30 | 17 | 0 | 2 | 1 |
| template-search | 24 | 0 | 0 | 0 | 0 |
| direct | 18 | 18 | 0 | 1 | 1 |
| restart-repair | 49 | 85 | 31 | 2 | 3 |
| best-of-n | 47 | 80 | 31 | 2 | 3 |
| bestfs | 32 | 72 | 42 | 2 | 3 |
| mcts | 37 | 61 | 17 | 2 | 3 |
| hierarchical | 33 | 19 | 0 | 2 | 1 |
| template-search | 24 | 0 | 0 | 0 | 0 |
