# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| compiler / direct | 1/18 | 16 | 9580 | 26 | 499.2 |
| compiler / restart-repair | 0/18 | 81 | 39187 | 65 | 1721.7 |

## Model roles

| Run | Role | Model ID | GGUF SHA256 | Context |
|---|---|---|---|---:|
| compiler | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |
| compiler | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| compiler / direct | planner | 0 | 0 | 0 | 0 |
| compiler / direct | coder | 16 | 40814 | 9580 | 0 |
| compiler / restart-repair | planner | 0 | 0 | 0 | 0 |
| compiler / restart-repair | coder | 81 | 216617 | 31187 | 8000 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| compiler / direct | Anvil | 0/6 |
| compiler / direct | IronKV | 0/6 |
| compiler / direct | NodeReplication | 1/6 |
| compiler / restart-repair | Anvil | 0/6 |
| compiler / restart-repair | IronKV | 0/6 |
| compiler / restart-repair | NodeReplication | 0/6 |

## Failures and coverage

- compiler / direct: `{"context_limit": 2, "invalid_candidate": 2, "solved": 1, "unsolved": 13}`
  Candidate outcomes: `{"compiler_failed": 7, "proof_failed": 18, "syntax_failed": 3, "unsafe_edit": 3, "verified": 1}`
- compiler / restart-repair: `{"context_limit": 2, "invalid_candidate": 2, "unsolved": 10, "wall_time": 4}`
  Candidate outcomes: `{"compiler_failed": 33, "proof_failed": 32, "syntax_failed": 10, "unsafe_edit": 10}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 14 | 2 | 14.3% | 0 |
| restart-repair | 67 | 15 | 22.4% | 8 |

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
| restart-repair | 49 | 83 | 31 | 2 | 3 |
