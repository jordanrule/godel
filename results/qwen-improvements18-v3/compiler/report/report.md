# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| compiler / direct | 1/18 | 16 | 19277 | 23 | 1699.5 |
| compiler / restart-repair | 0/18 | 26 | 33360 | 23 | 2384.8 |

## Model roles

| Run | Role | Model ID | GGUF SHA256 | Context |
|---|---|---|---|---:|
| compiler | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |
| compiler | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| compiler / direct | planner | 0 | 0 | 0 | 0 |
| compiler / direct | coder | 16 | 12746 | 1277 | 18000 |
| compiler / restart-repair | planner | 0 | 0 | 0 | 0 |
| compiler / restart-repair | coder | 26 | 18277 | 1360 | 32000 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| compiler / direct | Anvil | 0/6 |
| compiler / direct | IronKV | 0/6 |
| compiler / direct | NodeReplication | 1/6 |
| compiler / restart-repair | Anvil | 0/6 |
| compiler / restart-repair | IronKV | 0/6 |
| compiler / restart-repair | NodeReplication | 0/6 |

## Failures and coverage

- compiler / direct: `{"context_limit": 2, "request_timeout": 9, "solved": 1, "unsolved": 6}`
  Candidate outcomes: `{"compiler_failed": 4, "proof_failed": 18, "syntax_failed": 1, "unsafe_edit": 1, "verified": 1}`
- compiler / restart-repair: `{"context_limit": 2, "request_timeout": 10, "wall_time": 6}`
  Candidate outcomes: `{"compiler_failed": 3, "proof_failed": 20, "syntax_failed": 2, "unsafe_edit": 1}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 7 | 2 | 28.6% | 0 |
| restart-repair | 8 | 3 | 37.5% | 2 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; pre-generation admission/template/tokenization timeouts reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- compiler: equal-family, equal-length-tertile development sample; workers=2, inference concurrency=2.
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
| restart-repair | 22 | 28 | 4 | 2 | 3 |
