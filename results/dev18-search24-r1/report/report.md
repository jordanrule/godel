# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| dev18-search24-r1 / restart-repair | 1/18 | 161 | 96660 | 111 | 480.3 |
| dev18-search24-r1 / bestfs | 1/18 | 355 | 143466 | 141 | 788.0 |
| dev18-search24-r1 / mcts | 0/18 | 365 | 116501 | 94 | 716.8 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| dev18-search24-r1 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| dev18-search24-r1 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| dev18-search24-r1 / restart-repair | planner | 0 | 0 | 0 | 0 |
| dev18-search24-r1 / restart-repair | coder | 161 | 530355 | 96660 | 0 |
| dev18-search24-r1 / bestfs | planner | 74 | 223608 | 10740 | 0 |
| dev18-search24-r1 / bestfs | coder | 281 | 853060 | 132726 | 0 |
| dev18-search24-r1 / mcts | planner | 158 | 497285 | 22844 | 0 |
| dev18-search24-r1 / mcts | coder | 207 | 626219 | 93657 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| dev18-search24-r1 / restart-repair | Anvil | 0/6 |
| dev18-search24-r1 / restart-repair | IronKV | 0/6 |
| dev18-search24-r1 / restart-repair | NodeReplication | 1/6 |
| dev18-search24-r1 / bestfs | Anvil | 1/6 |
| dev18-search24-r1 / bestfs | IronKV | 0/6 |
| dev18-search24-r1 / bestfs | NodeReplication | 0/6 |
| dev18-search24-r1 / mcts | Anvil | 0/6 |
| dev18-search24-r1 / mcts | IronKV | 0/6 |
| dev18-search24-r1 / mcts | NodeReplication | 0/6 |

## Failures and coverage

- dev18-search24-r1 / restart-repair: `{"context_limit": 2, "solved": 1, "unsolved": 15}`
  Candidate outcomes: `{"compiler_failed": 63, "proof_failed": 47, "syntax_failed": 10, "unsafe_edit": 20, "verified": 1}`
- dev18-search24-r1 / bestfs: `{"context_limit": 2, "model_budget": 14, "solved": 1, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 102, "proof_failed": 38, "syntax_failed": 51, "unsafe_edit": 47, "verified": 1}`
- dev18-search24-r1 / mcts: `{"context_limit": 2, "model_budget": 15, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 51, "proof_failed": 43, "syntax_failed": 43, "unsafe_edit": 33}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| restart-repair | 123 | 31 | 25.2% | 34 |
| bestfs | 221 | 22 | 10.0% | 56 |
| mcts | 152 | 26 | 17.1% | 51 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- dev18-search24-r1: equal-family, equal-length-tertile development sample; workers=4, inference concurrency=4.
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
| restart-repair | 64 | 163 | 46 | 6 | 4 |
| bestfs | 76 | 295 | 221 | 3 | 4 |
| mcts | 114 | 217 | 101 | 4 | 4 |
