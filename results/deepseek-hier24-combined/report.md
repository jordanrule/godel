# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-hier24-r1 / hierarchical | 8/18 | 241 | 543859 | 74 | 4760.4 |
| deepseek-hier24-r2 / hierarchical | 8/18 | 241 | 608125 | 76 | 5279.6 |
| deepseek-hier24-r3 / hierarchical | 8/18 | 246 | 617238 | 83 | 5357.1 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-hier24-r1 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hier24-r1 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hier24-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hier24-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hier24-r3 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hier24-r3 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-hier24-r1 / hierarchical | planner | 40 | 118232 | 152470 | 133521 | 0 |
| deepseek-hier24-r1 / hierarchical | coder | 201 | 605166 | 391389 | 341492 | 0 |
| deepseek-hier24-r2 / hierarchical | planner | 40 | 117890 | 146760 | 128180 | 0 |
| deepseek-hier24-r2 / hierarchical | coder | 201 | 630383 | 461365 | 403525 | 0 |
| deepseek-hier24-r3 / hierarchical | planner | 41 | 119690 | 165608 | 146403 | 0 |
| deepseek-hier24-r3 / hierarchical | coder | 205 | 666854 | 451630 | 394954 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-hier24-r1 / hierarchical | Anvil | 3/6 |
| deepseek-hier24-r1 / hierarchical | IronKV | 2/6 |
| deepseek-hier24-r1 / hierarchical | NodeReplication | 3/6 |
| deepseek-hier24-r2 / hierarchical | Anvil | 3/6 |
| deepseek-hier24-r2 / hierarchical | IronKV | 2/6 |
| deepseek-hier24-r2 / hierarchical | NodeReplication | 3/6 |
| deepseek-hier24-r3 / hierarchical | Anvil | 3/6 |
| deepseek-hier24-r3 / hierarchical | IronKV | 2/6 |
| deepseek-hier24-r3 / hierarchical | NodeReplication | 3/6 |

## Method × obligation type

Rule-based labels from `data/dev18-obligations` (target signatures and contracts only).

| Run / method | temporal/liveness | invariant preservation | marshalling | collection lemma | arithmetic |
|---|---:|---:|---:|---:|---:|
| deepseek-hier24-r1 / hierarchical | 2/4 | 0/3 | 1/3 | 4/7 | 1/1 |
| deepseek-hier24-r2 / hierarchical | 2/4 | 0/3 | 1/3 | 4/7 | 1/1 |
| deepseek-hier24-r3 / hierarchical | 2/4 | 0/3 | 1/3 | 4/7 | 1/1 |

## Failures and coverage

- deepseek-hier24-r1 / hierarchical: `{"context_limit": 2, "model_budget": 8, "solved": 8}`
  Candidate outcomes: `{"compiler_failed": 24, "helper_verified": 23, "proof_failed": 19, "unsafe_edit": 75, "verified": 8}`
- deepseek-hier24-r2 / hierarchical: `{"context_limit": 2, "model_budget": 8, "solved": 8}`
  Candidate outcomes: `{"compiler_failed": 24, "helper_verified": 20, "proof_failed": 24, "syntax_failed": 5, "unsafe_edit": 64, "verified": 8}`
- deepseek-hier24-r3 / hierarchical: `{"context_limit": 2, "model_budget": 8, "solved": 8}`
  Candidate outcomes: `{"compiler_failed": 28, "helper_verified": 22, "proof_failed": 25, "unsafe_edit": 58, "verified": 8}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| hierarchical | 131 | 33 | 25.2% | 35 |
| hierarchical | 127 | 35 | 27.6% | 40 |
| hierarchical | 123 | 38 | 30.9% | 45 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-hier24-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- deepseek-hier24-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- deepseek-hier24-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| hierarchical | 248 | 202 | 141 | 5 | 21 |
| hierarchical | 243 | 201 | 134 | 7 | 21 |
| hierarchical | 240 | 199 | 129 | 7 | 21 |
