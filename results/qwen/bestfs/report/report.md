# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| bestfs / bestfs | 2/24 | 164 | 43635 | 71 | 1991.5 |

## Model roles

| Run | Role | Model ID | GGUF SHA256 | Context |
|---|---|---|---|---:|
| bestfs | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |
| bestfs | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| bestfs / bestfs | planner | 61 | 199679 | 5233 | 0 |
| bestfs / bestfs | coder | 103 | 338455 | 38402 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| bestfs / bestfs | Anvil | 0/8 |
| bestfs / bestfs | IronKV | 2/8 |
| bestfs / bestfs | NodeReplication | 0/8 |

## Failures and coverage

- bestfs / bestfs: `{"model_budget": 18, "solved": 2, "unsolved": 4}`
  Candidate outcomes: `{"compiler_failed": 30, "proof_failed": 39, "syntax_failed": 19, "unsafe_edit": 16, "verified": 2}`

## Coverage of the original distributed-system pool

- Anvil: 8/167 selected.
- IronKV: 8/118 selected.
- NodeReplication: 8/29 selected.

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
| bestfs | 61 | 121 | 60 | 3 | 2 |
