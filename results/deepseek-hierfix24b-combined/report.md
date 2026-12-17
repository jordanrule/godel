# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24b-r1 / hierarchical | 14/18 | 166 | 486157 | 122 | 6705.0 |
| deepseek-hierfix24b-r1 / hierarchical-fallback | 14/18 | 96 | 280179 | 79 | 3820.4 |
| deepseek-hierfix24b-r2 / hierarchical | 13/18 | 210 | 648827 | 135 | 8566.0 |
| deepseek-hierfix24b-r2 / hierarchical-fallback | 15/18 | 107 | 341703 | 76 | 4677.0 |
| deepseek-hierfix24b-r3 / hierarchical | 13/18 | 185 | 554840 | 119 | 7411.0 |
| deepseek-hierfix24b-r3 / hierarchical-fallback | 14/18 | 85 | 255807 | 71 | 3614.8 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-hierfix24b-r1 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24b-r1 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24b-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24b-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24b-r3 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24b-r3 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24b-r1 / hierarchical | planner | 25 | 67611 | 103306 | 91183 | 0 |
| deepseek-hierfix24b-r1 / hierarchical | coder | 141 | 458558 | 382851 | 342641 | 0 |
| deepseek-hierfix24b-r1 / hierarchical-fallback | planner | 8 | 20396 | 29776 | 25051 | 0 |
| deepseek-hierfix24b-r1 / hierarchical-fallback | coder | 88 | 277938 | 250403 | 215427 | 0 |
| deepseek-hierfix24b-r2 / hierarchical | planner | 32 | 101001 | 137705 | 121565 | 0 |
| deepseek-hierfix24b-r2 / hierarchical | coder | 178 | 648222 | 511122 | 451485 | 0 |
| deepseek-hierfix24b-r2 / hierarchical-fallback | planner | 9 | 29119 | 42151 | 35702 | 0 |
| deepseek-hierfix24b-r2 / hierarchical-fallback | coder | 98 | 349647 | 299552 | 263159 | 0 |
| deepseek-hierfix24b-r3 / hierarchical | planner | 31 | 112283 | 114664 | 99817 | 0 |
| deepseek-hierfix24b-r3 / hierarchical | coder | 154 | 589436 | 440176 | 382731 | 0 |
| deepseek-hierfix24b-r3 / hierarchical-fallback | planner | 9 | 33189 | 44065 | 37551 | 0 |
| deepseek-hierfix24b-r3 / hierarchical-fallback | coder | 76 | 261605 | 211742 | 188349 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-hierfix24b-r1 / hierarchical | Anvil | 3/6 |
| deepseek-hierfix24b-r1 / hierarchical | IronKV | 5/6 |
| deepseek-hierfix24b-r1 / hierarchical | NodeReplication | 6/6 |
| deepseek-hierfix24b-r1 / hierarchical-fallback | Anvil | 3/6 |
| deepseek-hierfix24b-r1 / hierarchical-fallback | IronKV | 5/6 |
| deepseek-hierfix24b-r1 / hierarchical-fallback | NodeReplication | 6/6 |
| deepseek-hierfix24b-r2 / hierarchical | Anvil | 3/6 |
| deepseek-hierfix24b-r2 / hierarchical | IronKV | 4/6 |
| deepseek-hierfix24b-r2 / hierarchical | NodeReplication | 6/6 |
| deepseek-hierfix24b-r2 / hierarchical-fallback | Anvil | 4/6 |
| deepseek-hierfix24b-r2 / hierarchical-fallback | IronKV | 5/6 |
| deepseek-hierfix24b-r2 / hierarchical-fallback | NodeReplication | 6/6 |
| deepseek-hierfix24b-r3 / hierarchical | Anvil | 3/6 |
| deepseek-hierfix24b-r3 / hierarchical | IronKV | 4/6 |
| deepseek-hierfix24b-r3 / hierarchical | NodeReplication | 6/6 |
| deepseek-hierfix24b-r3 / hierarchical-fallback | Anvil | 4/6 |
| deepseek-hierfix24b-r3 / hierarchical-fallback | IronKV | 4/6 |
| deepseek-hierfix24b-r3 / hierarchical-fallback | NodeReplication | 6/6 |

## Method × obligation type

Rule-based labels from `data/dev18-obligations` (target signatures and contracts only).

| Run / method | temporal/liveness | invariant preservation | marshalling | collection lemma | arithmetic |
|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24b-r1 / hierarchical | 2/4 | 1/3 | 3/3 | 7/7 | 1/1 |
| deepseek-hierfix24b-r1 / hierarchical-fallback | 2/4 | 1/3 | 3/3 | 7/7 | 1/1 |
| deepseek-hierfix24b-r2 / hierarchical | 2/4 | 0/3 | 3/3 | 7/7 | 1/1 |
| deepseek-hierfix24b-r2 / hierarchical-fallback | 3/4 | 1/3 | 3/3 | 7/7 | 1/1 |
| deepseek-hierfix24b-r3 / hierarchical | 2/4 | 0/3 | 3/3 | 7/7 | 1/1 |
| deepseek-hierfix24b-r3 / hierarchical-fallback | 3/4 | 0/3 | 3/3 | 7/7 | 1/1 |

## Failures and coverage

- deepseek-hierfix24b-r1 / hierarchical: `{"context_limit": 2, "model_budget": 2, "solved": 14}`
  Candidate outcomes: `{"compiler_failed": 33, "helper_verified": 39, "proof_failed": 36, "syntax_failed": 1, "verified": 14}`
- deepseek-hierfix24b-r1 / hierarchical-fallback: `{"context_limit": 2, "model_budget": 2, "solved": 14}`
  Candidate outcomes: `{"compiler_failed": 29, "helper_verified": 10, "proof_failed": 26, "syntax_failed": 2, "unsafe_edit": 2, "verified": 14}`
- deepseek-hierfix24b-r2 / hierarchical: `{"context_limit": 2, "model_budget": 3, "solved": 13}`
  Candidate outcomes: `{"compiler_failed": 47, "helper_verified": 45, "proof_failed": 30, "syntax_failed": 1, "unsafe_edit": 3, "verified": 13}`
- deepseek-hierfix24b-r2 / hierarchical-fallback: `{"context_limit": 2, "model_budget": 1, "solved": 15}`
  Candidate outcomes: `{"compiler_failed": 19, "helper_verified": 11, "proof_failed": 31, "syntax_failed": 5, "unsafe_edit": 2, "verified": 15}`
- deepseek-hierfix24b-r3 / hierarchical: `{"context_limit": 2, "model_budget": 3, "solved": 13}`
  Candidate outcomes: `{"compiler_failed": 34, "helper_verified": 41, "proof_failed": 31, "syntax_failed": 3, "unsafe_edit": 6, "verified": 13}`
- deepseek-hierfix24b-r3 / hierarchical-fallback: `{"context_limit": 2, "model_budget": 2, "solved": 14}`
  Candidate outcomes: `{"compiler_failed": 23, "helper_verified": 6, "proof_failed": 28, "unsafe_edit": 3, "verified": 14}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| hierarchical | 105 | 72 | 68.6% | 14 |
| hierarchical-fallback | 65 | 33 | 50.8% | 12 |
| hierarchical | 121 | 71 | 58.7% | 17 |
| hierarchical-fallback | 65 | 40 | 61.5% | 13 |
| hierarchical | 110 | 68 | 61.8% | 17 |
| hierarchical-fallback | 56 | 31 | 55.4% | 7 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-hierfix24b-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- deepseek-hierfix24b-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- deepseek-hierfix24b-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| hierarchical | 150 | 131 | 28 | 10 | 14 |
| hierarchical-fallback | 77 | 85 | 19 | 7 | 11 |
| hierarchical | 183 | 157 | 41 | 13 | 13 |
| hierarchical-fallback | 78 | 85 | 22 | 6 | 13 |
| hierarchical | 167 | 142 | 39 | 8 | 12 |
| hierarchical-fallback | 74 | 73 | 19 | 9 | 11 |
