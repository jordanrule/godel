# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24-r1 / hierarchical | 11/18 | 197 | 555505 | 87 | 6866.6 |
| deepseek-hierfix24-r1 / hierarchical-fallback | 13/18 | 127 | 376541 | 82 | 4824.6 |
| deepseek-hierfix24-r2 / hierarchical | 11/18 | 190 | 506020 | 89 | 6325.7 |
| deepseek-hierfix24-r2 / hierarchical-fallback | 13/18 | 106 | 337033 | 75 | 4464.6 |
| deepseek-hierfix24-r3 / hierarchical | 11/18 | 222 | 671259 | 113 | 8435.0 |
| deepseek-hierfix24-r3 / hierarchical-fallback | 14/18 | 101 | 329609 | 78 | 4357.1 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-hierfix24-r1 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24-r1 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24-r3 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-hierfix24-r3 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24-r1 / hierarchical | planner | 35 | 108845 | 145672 | 128223 | 0 |
| deepseek-hierfix24-r1 / hierarchical | coder | 162 | 550654 | 409833 | 362015 | 0 |
| deepseek-hierfix24-r1 / hierarchical-fallback | planner | 13 | 52204 | 63240 | 54942 | 0 |
| deepseek-hierfix24-r1 / hierarchical-fallback | coder | 114 | 428590 | 313301 | 268762 | 0 |
| deepseek-hierfix24-r2 / hierarchical | planner | 36 | 108238 | 140269 | 122194 | 0 |
| deepseek-hierfix24-r2 / hierarchical | coder | 154 | 504894 | 365751 | 322652 | 0 |
| deepseek-hierfix24-r2 / hierarchical-fallback | planner | 15 | 61505 | 73173 | 62072 | 0 |
| deepseek-hierfix24-r2 / hierarchical-fallback | coder | 91 | 313394 | 263860 | 227608 | 0 |
| deepseek-hierfix24-r3 / hierarchical | planner | 37 | 118278 | 161753 | 142245 | 0 |
| deepseek-hierfix24-r3 / hierarchical | coder | 185 | 610538 | 509506 | 452119 | 0 |
| deepseek-hierfix24-r3 / hierarchical-fallback | planner | 12 | 47326 | 43259 | 36928 | 0 |
| deepseek-hierfix24-r3 / hierarchical-fallback | coder | 89 | 300891 | 286350 | 252529 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-hierfix24-r1 / hierarchical | Anvil | 3/6 |
| deepseek-hierfix24-r1 / hierarchical | IronKV | 2/6 |
| deepseek-hierfix24-r1 / hierarchical | NodeReplication | 6/6 |
| deepseek-hierfix24-r1 / hierarchical-fallback | Anvil | 3/6 |
| deepseek-hierfix24-r1 / hierarchical-fallback | IronKV | 4/6 |
| deepseek-hierfix24-r1 / hierarchical-fallback | NodeReplication | 6/6 |
| deepseek-hierfix24-r2 / hierarchical | Anvil | 4/6 |
| deepseek-hierfix24-r2 / hierarchical | IronKV | 2/6 |
| deepseek-hierfix24-r2 / hierarchical | NodeReplication | 5/6 |
| deepseek-hierfix24-r2 / hierarchical-fallback | Anvil | 4/6 |
| deepseek-hierfix24-r2 / hierarchical-fallback | IronKV | 4/6 |
| deepseek-hierfix24-r2 / hierarchical-fallback | NodeReplication | 5/6 |
| deepseek-hierfix24-r3 / hierarchical | Anvil | 4/6 |
| deepseek-hierfix24-r3 / hierarchical | IronKV | 1/6 |
| deepseek-hierfix24-r3 / hierarchical | NodeReplication | 6/6 |
| deepseek-hierfix24-r3 / hierarchical-fallback | Anvil | 3/6 |
| deepseek-hierfix24-r3 / hierarchical-fallback | IronKV | 5/6 |
| deepseek-hierfix24-r3 / hierarchical-fallback | NodeReplication | 6/6 |

## Method × obligation type

Rule-based labels from `data/dev18-obligations` (target signatures and contracts only).

| Run / method | temporal/liveness | invariant preservation | marshalling | collection lemma | arithmetic |
|---|---:|---:|---:|---:|---:|
| deepseek-hierfix24-r1 / hierarchical | 2/4 | 0/3 | 1/3 | 7/7 | 1/1 |
| deepseek-hierfix24-r1 / hierarchical-fallback | 2/4 | 1/3 | 2/3 | 7/7 | 1/1 |
| deepseek-hierfix24-r2 / hierarchical | 3/4 | 0/3 | 1/3 | 7/7 | 0/1 |
| deepseek-hierfix24-r2 / hierarchical-fallback | 3/4 | 0/3 | 3/3 | 6/7 | 1/1 |
| deepseek-hierfix24-r3 / hierarchical | 3/4 | 0/3 | 1/3 | 6/7 | 1/1 |
| deepseek-hierfix24-r3 / hierarchical-fallback | 2/4 | 1/3 | 3/3 | 7/7 | 1/1 |

## Failures and coverage

- deepseek-hierfix24-r1 / hierarchical: `{"context_limit": 2, "invalid_hierarchy": 1, "model_budget": 4, "solved": 11}`
  Candidate outcomes: `{"compiler_failed": 26, "helper_verified": 26, "proof_failed": 24, "syntax_failed": 3, "unsafe_edit": 38, "verified": 11}`
- deepseek-hierfix24-r1 / hierarchical-fallback: `{"context_limit": 2, "model_budget": 3, "solved": 13}`
  Candidate outcomes: `{"compiler_failed": 24, "helper_verified": 15, "proof_failed": 30, "syntax_failed": 3, "unsafe_edit": 18, "verified": 13}`
- deepseek-hierfix24-r2 / hierarchical: `{"context_limit": 2, "model_budget": 5, "solved": 11}`
  Candidate outcomes: `{"compiler_failed": 23, "helper_verified": 28, "proof_failed": 27, "unsafe_edit": 49, "verified": 11}`
- deepseek-hierfix24-r2 / hierarchical-fallback: `{"context_limit": 2, "model_budget": 2, "solved": 13, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 22, "helper_verified": 9, "proof_failed": 31, "syntax_failed": 2, "unsafe_edit": 9, "verified": 13}`
- deepseek-hierfix24-r3 / hierarchical: `{"context_limit": 2, "invalid_hierarchy": 1, "model_budget": 4, "solved": 11}`
  Candidate outcomes: `{"compiler_failed": 37, "helper_verified": 35, "proof_failed": 30, "syntax_failed": 1, "unsafe_edit": 39, "verified": 11}`
- deepseek-hierfix24-r3 / hierarchical-fallback: `{"context_limit": 2, "model_budget": 2, "solved": 14}`
  Candidate outcomes: `{"compiler_failed": 26, "helper_verified": 7, "proof_failed": 31, "unsafe_edit": 8, "verified": 14}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| hierarchical | 110 | 44 | 40.0% | 12 |
| hierarchical-fallback | 85 | 41 | 48.2% | 10 |
| hierarchical | 120 | 49 | 40.8% | 8 |
| hierarchical-fallback | 68 | 36 | 52.9% | 13 |
| hierarchical | 135 | 59 | 43.7% | 18 |
| hierarchical-fallback | 68 | 35 | 51.5% | 5 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-hierfix24-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- deepseek-hierfix24-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- deepseek-hierfix24-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| hierarchical | 198 | 163 | 89 | 7 | 21 |
| hierarchical-fallback | 99 | 107 | 37 | 9 | 17 |
| hierarchical | 176 | 151 | 76 | 9 | 21 |
| hierarchical-fallback | 84 | 90 | 29 | 10 | 14 |
| hierarchical | 198 | 173 | 78 | 11 | 21 |
| hierarchical-fallback | 70 | 82 | 21 | 7 | 14 |
