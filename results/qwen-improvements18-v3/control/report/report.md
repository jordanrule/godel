# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| control / direct | 1/18 | 16 | 16530 | 24 | 1221.6 |
| control / restart-repair | 1/18 | 60 | 35601 | 52 | 2044.7 |

## Model roles

| Run | Role | Model ID | GGUF SHA256 | Context |
|---|---|---|---|---:|
| control | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |
| control | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| control / direct | planner | 0 | 0 | 0 | 0 |
| control / direct | coder | 16 | 20794 | 2530 | 14000 |
| control / restart-repair | planner | 0 | 0 | 0 | 0 |
| control / restart-repair | coder | 60 | 137531 | 21601 | 14000 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| control / direct | Anvil | 0/6 |
| control / direct | IronKV | 0/6 |
| control / direct | NodeReplication | 1/6 |
| control / restart-repair | Anvil | 0/6 |
| control / restart-repair | IronKV | 0/6 |
| control / restart-repair | NodeReplication | 1/6 |

## Failures and coverage

- control / direct: `{"context_limit": 2, "request_timeout": 7, "solved": 1, "unsolved": 8}`
  Candidate outcomes: `{"compiler_failed": 4, "proof_failed": 19, "syntax_failed": 1, "unsafe_edit": 2, "verified": 1}`
- control / restart-repair: `{"context_limit": 2, "request_timeout": 4, "solved": 1, "unsolved": 7, "wall_time": 4}`
  Candidate outcomes: `{"compiler_failed": 19, "deadline_exceeded": 2, "proof_failed": 29, "syntax_failed": 4, "timeout": 1, "unsafe_edit": 7, "verified": 1}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 9 | 3 | 33.3% | 0 |
| restart-repair | 45 | 14 | 31.1% | 8 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; pre-generation admission/template/tokenization timeouts reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- control: equal-family, equal-length-tertile development sample; workers=2, inference concurrency=2.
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
| restart-repair | 40 | 63 | 22 | 2 | 3 |
