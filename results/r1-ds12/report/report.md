# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| r1-ds12 / bestfs | 0/12 | 24 | 16885 | 12 | 670.4 |
| r1-ds12 / mcts | 0/12 | 28 | 17199 | 12 | 812.3 |
| r1-ds12 / best-of-n | 0/12 | 21 | 16199 | 12 | 697.6 |
| r1-ds12 / hierarchical | 0/12 | 13 | 11408 | 12 | 510.0 |
| r1-ds12 / typed-library | 0/12 | 0 | 0 | 52 | 23.9 |

## Model roles

| Run | Role | Model ID | GGUF SHA256 | Context |
|---|---|---|---|---:|
| r1-ds12 | planner | deepseek-ai/DeepSeek-R1-Distill-Qwen-7B | `731ece8d06dc7eda6f6572997feb9ee1258db0784827e642909d9b565641937b` | 16384 |
| r1-ds12 | coder | deepseek-ai/DeepSeek-R1-Distill-Qwen-7B | `731ece8d06dc7eda6f6572997feb9ee1258db0784827e642909d9b565641937b` | 16384 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| r1-ds12 / bestfs | planner | 12 | 29297 | 5351 | 0 |
| r1-ds12 / bestfs | coder | 12 | 16834 | 6926 | 4608 |
| r1-ds12 / mcts | planner | 15 | 40893 | 7929 | 0 |
| r1-ds12 / mcts | coder | 13 | 27151 | 9270 | 0 |
| r1-ds12 / best-of-n | planner | 12 | 29325 | 5571 | 0 |
| r1-ds12 / best-of-n | coder | 9 | 18763 | 9092 | 1536 |
| r1-ds12 / hierarchical | planner | 12 | 29427 | 10645 | 0 |
| r1-ds12 / hierarchical | coder | 1 | 2314 | 763 | 0 |
| r1-ds12 / typed-library | planner | 0 | 0 | 0 | 0 |
| r1-ds12 / typed-library | coder | 0 | 0 | 0 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| r1-ds12 / bestfs | Anvil | 0/4 |
| r1-ds12 / bestfs | IronKV | 0/4 |
| r1-ds12 / bestfs | NodeReplication | 0/4 |
| r1-ds12 / mcts | Anvil | 0/4 |
| r1-ds12 / mcts | IronKV | 0/4 |
| r1-ds12 / mcts | NodeReplication | 0/4 |
| r1-ds12 / best-of-n | Anvil | 0/4 |
| r1-ds12 / best-of-n | IronKV | 0/4 |
| r1-ds12 / best-of-n | NodeReplication | 0/4 |
| r1-ds12 / hierarchical | Anvil | 0/4 |
| r1-ds12 / hierarchical | IronKV | 0/4 |
| r1-ds12 / hierarchical | NodeReplication | 0/4 |
| r1-ds12 / typed-library | Anvil | 0/4 |
| r1-ds12 / typed-library | IronKV | 0/4 |
| r1-ds12 / typed-library | NodeReplication | 0/4 |

## Failures and coverage

- r1-ds12 / bestfs: `{"context_limit": 1, "inference_error": 3, "invalid_candidate": 5, "invalid_plan": 3}`
  Candidate outcomes: `{"compiler_failed": 2, "proof_failed": 10}`
- r1-ds12 / mcts: `{"context_limit": 1, "unsolved": 11}`
  Candidate outcomes: `{"compiler_failed": 2, "proof_failed": 10}`
- r1-ds12 / best-of-n: `{"context_limit": 1, "inference_error": 1, "invalid_candidate": 6, "invalid_plan": 3, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 2, "proof_failed": 10, "unsafe_edit": 1}`
- r1-ds12 / hierarchical: `{"context_limit": 1, "invalid_hierarchy": 10, "unproved_subgoal": 1}`
  Candidate outcomes: `{"compiler_failed": 2, "proof_failed": 10}`
- r1-ds12 / typed-library: `{"unsolved": 6, "unsupported_library_surface": 5, "verifier_budget": 1}`
  Candidate outcomes: `{"compiler_failed": 8, "proof_failed": 44}`

## Coverage of the original distributed-system pool

- Anvil: 4/167 selected.
- IronKV: 4/118 selected.
- NodeReplication: 4/29 selected.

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
| bestfs | 12 | 12 | 4 | 1 | 3 |
| mcts | 15 | 13 | 3 | 1 | 3 |
| best-of-n | 9 | 9 | 1 | 1 | 2 |
| hierarchical | 2 | 1 | 0 | 1 | 1 |
| typed-library | 41 | 0 | 0 | 0 | 0 |
