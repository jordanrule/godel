# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| r1-ds12-constrained / bestfs | 0/12 | 28 | 22602 | 12 | 628.0 |
| r1-ds12-constrained / mcts | 0/12 | 28 | 23189 | 12 | 639.3 |
| r1-ds12-constrained / best-of-n | 0/12 | 27 | 22137 | 12 | 649.4 |
| r1-ds12-constrained / hierarchical | 0/12 | 24 | 20672 | 12 | 602.2 |
| r1-ds12-constrained / typed-library | 0/12 | 0 | 0 | 52 | 24.7 |

## Model roles

| Run | Role | Model ID | GGUF SHA256 | Context |
|---|---|---|---|---:|
| r1-ds12-constrained | planner | deepseek-ai/DeepSeek-R1-Distill-Qwen-7B | `731ece8d06dc7eda6f6572997feb9ee1258db0784827e642909d9b565641937b` | 16384 |
| r1-ds12-constrained | coder | deepseek-ai/DeepSeek-R1-Distill-Qwen-7B | `731ece8d06dc7eda6f6572997feb9ee1258db0784827e642909d9b565641937b` | 16384 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| r1-ds12-constrained / bestfs | planner | 15 | 29323 | 5076 | 4608 |
| r1-ds12-constrained / bestfs | coder | 13 | 12258 | 3702 | 9216 |
| r1-ds12-constrained / mcts | planner | 15 | 29310 | 5233 | 4608 |
| r1-ds12-constrained / mcts | coder | 13 | 12171 | 4132 | 9216 |
| r1-ds12-constrained / best-of-n | planner | 12 | 29351 | 5363 | 0 |
| r1-ds12-constrained / best-of-n | coder | 15 | 6861 | 2950 | 13824 |
| r1-ds12-constrained / hierarchical | planner | 12 | 29453 | 7126 | 0 |
| r1-ds12-constrained / hierarchical | coder | 12 | 9885 | 2794 | 10752 |
| r1-ds12-constrained / typed-library | planner | 0 | 0 | 0 | 0 |
| r1-ds12-constrained / typed-library | coder | 0 | 0 | 0 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| r1-ds12-constrained / bestfs | Anvil | 0/4 |
| r1-ds12-constrained / bestfs | IronKV | 0/4 |
| r1-ds12-constrained / bestfs | NodeReplication | 0/4 |
| r1-ds12-constrained / mcts | Anvil | 0/4 |
| r1-ds12-constrained / mcts | IronKV | 0/4 |
| r1-ds12-constrained / mcts | NodeReplication | 0/4 |
| r1-ds12-constrained / best-of-n | Anvil | 0/4 |
| r1-ds12-constrained / best-of-n | IronKV | 0/4 |
| r1-ds12-constrained / best-of-n | NodeReplication | 0/4 |
| r1-ds12-constrained / hierarchical | Anvil | 0/4 |
| r1-ds12-constrained / hierarchical | IronKV | 0/4 |
| r1-ds12-constrained / hierarchical | NodeReplication | 0/4 |
| r1-ds12-constrained / typed-library | Anvil | 0/4 |
| r1-ds12-constrained / typed-library | IronKV | 0/4 |
| r1-ds12-constrained / typed-library | NodeReplication | 0/4 |

## Failures and coverage

- r1-ds12-constrained / bestfs: `{"context_limit": 1, "inference_error": 9, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 2, "proof_failed": 10, "syntax_failed": 5, "unsafe_edit": 2}`
- r1-ds12-constrained / mcts: `{"context_limit": 1, "inference_error": 9, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 2, "proof_failed": 10, "syntax_failed": 3, "unsafe_edit": 4}`
- r1-ds12-constrained / best-of-n: `{"context_limit": 1, "inference_error": 9, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 2, "proof_failed": 10, "syntax_failed": 4}`
- r1-ds12-constrained / hierarchical: `{"context_limit": 1, "inference_error": 7, "invalid_hierarchy": 1, "unproved_subgoal": 3}`
  Candidate outcomes: `{"compiler_failed": 2, "proof_failed": 10, "syntax_failed": 2, "unsafe_edit": 2}`
- r1-ds12-constrained / typed-library: `{"unsolved": 6, "unsupported_library_surface": 5, "verifier_budget": 1}`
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
| bestfs | 15 | 13 | 2 | 1 | 2 |
| mcts | 14 | 13 | 2 | 1 | 2 |
| best-of-n | 11 | 15 | 0 | 2 | 1 |
| hierarchical | 22 | 12 | 0 | 2 | 1 |
| typed-library | 41 | 0 | 0 | 0 | 0 |
