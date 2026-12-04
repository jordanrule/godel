# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| best-of-n-norag / best-of-n | 2/24 | 92 | 31754 | 54 | 2432.1 |

## Model roles

| Run | Role | Model ID | GGUF SHA256 | Context |
|---|---|---|---|---:|
| best-of-n-norag | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |
| best-of-n-norag | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| best-of-n-norag / best-of-n | planner | 24 | 31384 | 2722 | 0 |
| best-of-n-norag / best-of-n | coder | 68 | 99164 | 27532 | 1500 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| best-of-n-norag / best-of-n | Anvil | 0/8 |
| best-of-n-norag / best-of-n | IronKV | 2/8 |
| best-of-n-norag / best-of-n | NodeReplication | 0/8 |

## Failures and coverage

- best-of-n-norag / best-of-n: `{"inference_error": 1, "solved": 2, "unsolved": 21}`
  Candidate outcomes: `{"compiler_failed": 12, "proof_failed": 40, "syntax_failed": 7, "unsafe_edit": 24, "verified": 2}`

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
| best-of-n | 45 | 68 | 21 | 2 | 2 |
