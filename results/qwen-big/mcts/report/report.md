# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| mcts / mcts | 3/24 | 447 | 133871 | 127 | 17023.3 |

## Model roles

| Run | Role | Model ID | GGUF SHA256 | Context |
|---|---|---|---|---:|
| mcts | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |
| mcts | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| mcts / mcts | planner | 191 | 641556 | 29631 | 600 |
| mcts / mcts | coder | 256 | 803035 | 85640 | 18000 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| mcts / mcts | Anvil | 0/8 |
| mcts / mcts | IronKV | 2/8 |
| mcts / mcts | NodeReplication | 1/8 |

## Failures and coverage

- mcts / mcts: `{"inference_error": 10, "model_budget": 10, "solved": 3, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 61, "proof_failed": 63, "syntax_failed": 45, "unsafe_edit": 37, "verified": 3}`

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
| mcts | 134 | 266 | 119 | 4 | 8 |
