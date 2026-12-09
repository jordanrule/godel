# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| qwen-template18-v1 / template-search | 0/18 | 0 | 0 | 42 | 16.8 |

## Model roles

| Run | Role | Model ID | GGUF SHA256 | Context |
|---|---|---|---|---:|
| qwen-template18-v1 | none | model-free baseline | n/a | n/a |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| qwen-template18-v1 / template-search | planner | 0 | 0 | 0 | 0 |
| qwen-template18-v1 / template-search | coder | 0 | 0 | 0 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| qwen-template18-v1 / template-search | Anvil | 0/6 |
| qwen-template18-v1 / template-search | IronKV | 0/6 |
| qwen-template18-v1 / template-search | NodeReplication | 0/6 |

## Failures and coverage

- qwen-template18-v1 / template-search: `{"unsolved": 18}`
  Candidate outcomes: `{"compiler_failed": 1, "proof_failed": 41}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| template-search | 24 | 24 | 100.0% | 0 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; pre-generation admission/template/tokenization timeouts reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- qwen-template18-v1: equal-family, equal-length-tertile development sample; workers=2, inference concurrency=2.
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
| template-search | 24 | 0 | 0 | 0 | 0 |
