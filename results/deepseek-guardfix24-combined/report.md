# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-guardfix24-r1 / restart-repair | 14/18 | 75 | 297112 | 57 | 2591.2 |
| deepseek-guardfix24-r1 / bestfs | 11/18 | 189 | 643982 | 110 | 5483.4 |
| deepseek-guardfix24-r1 / mcts | 12/18 | 186 | 445621 | 88 | 3744.5 |
| deepseek-guardfix24-r1 / hierarchical | 9/18 | 232 | 640745 | 111 | 5415.8 |
| deepseek-guardfix24-r2 / restart-repair | 13/18 | 87 | 313037 | 71 | 2713.6 |
| deepseek-guardfix24-r2 / bestfs | 13/18 | 150 | 470893 | 100 | 4079.8 |
| deepseek-guardfix24-r2 / mcts | 13/18 | 151 | 353643 | 81 | 3085.1 |
| deepseek-guardfix24-r2 / hierarchical | 11/18 | 213 | 599581 | 104 | 4925.4 |
| deepseek-guardfix24-r3 / restart-repair | 15/18 | 83 | 304205 | 70 | 2668.3 |
| deepseek-guardfix24-r3 / bestfs | 10/18 | 172 | 535941 | 102 | 4686.5 |
| deepseek-guardfix24-r3 / mcts | 12/18 | 186 | 489192 | 89 | 4109.3 |
| deepseek-guardfix24-r3 / hierarchical | 10/18 | 222 | 580273 | 96 | 4851.5 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-guardfix24-r1 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix24-r1 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix24-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix24-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix24-r3 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix24-r3 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-guardfix24-r1 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix24-r1 / restart-repair | coder | 75 | 237353 | 297112 | 259045 | 0 |
| deepseek-guardfix24-r1 / bestfs | planner | 35 | 121916 | 74431 | 63048 | 0 |
| deepseek-guardfix24-r1 / bestfs | coder | 154 | 625761 | 569551 | 504520 | 0 |
| deepseek-guardfix24-r1 / mcts | planner | 70 | 228091 | 126299 | 106597 | 0 |
| deepseek-guardfix24-r1 / mcts | coder | 116 | 401624 | 319322 | 266422 | 0 |
| deepseek-guardfix24-r1 / hierarchical | planner | 40 | 117273 | 174987 | 155244 | 0 |
| deepseek-guardfix24-r1 / hierarchical | coder | 192 | 641826 | 465758 | 407347 | 0 |
| deepseek-guardfix24-r2 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix24-r2 / restart-repair | coder | 87 | 270748 | 313037 | 275474 | 0 |
| deepseek-guardfix24-r2 / bestfs | planner | 29 | 87532 | 57601 | 48211 | 0 |
| deepseek-guardfix24-r2 / bestfs | coder | 121 | 403443 | 413292 | 363293 | 0 |
| deepseek-guardfix24-r2 / mcts | planner | 59 | 182331 | 97355 | 79921 | 0 |
| deepseek-guardfix24-r2 / mcts | coder | 92 | 317018 | 256288 | 216557 | 0 |
| deepseek-guardfix24-r2 / hierarchical | planner | 34 | 101697 | 129726 | 111784 | 0 |
| deepseek-guardfix24-r2 / hierarchical | coder | 179 | 570381 | 469855 | 408383 | 0 |
| deepseek-guardfix24-r3 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix24-r3 / restart-repair | coder | 83 | 305100 | 304205 | 270088 | 0 |
| deepseek-guardfix24-r3 / bestfs | planner | 36 | 110228 | 75446 | 64976 | 0 |
| deepseek-guardfix24-r3 / bestfs | coder | 136 | 458653 | 460495 | 398900 | 0 |
| deepseek-guardfix24-r3 / mcts | planner | 70 | 221955 | 139375 | 118597 | 0 |
| deepseek-guardfix24-r3 / mcts | coder | 116 | 388780 | 349817 | 292865 | 0 |
| deepseek-guardfix24-r3 / hierarchical | planner | 37 | 107456 | 130510 | 111667 | 0 |
| deepseek-guardfix24-r3 / hierarchical | coder | 185 | 598311 | 449763 | 397367 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-guardfix24-r1 / restart-repair | Anvil | 4/6 |
| deepseek-guardfix24-r1 / restart-repair | IronKV | 4/6 |
| deepseek-guardfix24-r1 / restart-repair | NodeReplication | 6/6 |
| deepseek-guardfix24-r1 / bestfs | Anvil | 2/6 |
| deepseek-guardfix24-r1 / bestfs | IronKV | 3/6 |
| deepseek-guardfix24-r1 / bestfs | NodeReplication | 6/6 |
| deepseek-guardfix24-r1 / mcts | Anvil | 3/6 |
| deepseek-guardfix24-r1 / mcts | IronKV | 5/6 |
| deepseek-guardfix24-r1 / mcts | NodeReplication | 4/6 |
| deepseek-guardfix24-r1 / hierarchical | Anvil | 3/6 |
| deepseek-guardfix24-r1 / hierarchical | IronKV | 2/6 |
| deepseek-guardfix24-r1 / hierarchical | NodeReplication | 4/6 |
| deepseek-guardfix24-r2 / restart-repair | Anvil | 3/6 |
| deepseek-guardfix24-r2 / restart-repair | IronKV | 4/6 |
| deepseek-guardfix24-r2 / restart-repair | NodeReplication | 6/6 |
| deepseek-guardfix24-r2 / bestfs | Anvil | 3/6 |
| deepseek-guardfix24-r2 / bestfs | IronKV | 5/6 |
| deepseek-guardfix24-r2 / bestfs | NodeReplication | 5/6 |
| deepseek-guardfix24-r2 / mcts | Anvil | 3/6 |
| deepseek-guardfix24-r2 / mcts | IronKV | 5/6 |
| deepseek-guardfix24-r2 / mcts | NodeReplication | 5/6 |
| deepseek-guardfix24-r2 / hierarchical | Anvil | 3/6 |
| deepseek-guardfix24-r2 / hierarchical | IronKV | 2/6 |
| deepseek-guardfix24-r2 / hierarchical | NodeReplication | 6/6 |
| deepseek-guardfix24-r3 / restart-repair | Anvil | 4/6 |
| deepseek-guardfix24-r3 / restart-repair | IronKV | 5/6 |
| deepseek-guardfix24-r3 / restart-repair | NodeReplication | 6/6 |
| deepseek-guardfix24-r3 / bestfs | Anvil | 3/6 |
| deepseek-guardfix24-r3 / bestfs | IronKV | 3/6 |
| deepseek-guardfix24-r3 / bestfs | NodeReplication | 4/6 |
| deepseek-guardfix24-r3 / mcts | Anvil | 3/6 |
| deepseek-guardfix24-r3 / mcts | IronKV | 4/6 |
| deepseek-guardfix24-r3 / mcts | NodeReplication | 5/6 |
| deepseek-guardfix24-r3 / hierarchical | Anvil | 3/6 |
| deepseek-guardfix24-r3 / hierarchical | IronKV | 2/6 |
| deepseek-guardfix24-r3 / hierarchical | NodeReplication | 5/6 |

## Method × obligation type

Rule-based labels from `data/dev18-obligations` (target signatures and contracts only).

| Run / method | temporal/liveness | invariant preservation | marshalling | collection lemma | arithmetic |
|---|---:|---:|---:|---:|---:|
| deepseek-guardfix24-r1 / restart-repair | 3/4 | 0/3 | 3/3 | 7/7 | 1/1 |
| deepseek-guardfix24-r1 / bestfs | 1/4 | 1/3 | 1/3 | 7/7 | 1/1 |
| deepseek-guardfix24-r1 / mcts | 2/4 | 1/3 | 3/3 | 6/7 | 0/1 |
| deepseek-guardfix24-r1 / hierarchical | 2/4 | 0/3 | 1/3 | 6/7 | 0/1 |
| deepseek-guardfix24-r2 / restart-repair | 2/4 | 0/3 | 3/3 | 7/7 | 1/1 |
| deepseek-guardfix24-r2 / bestfs | 2/4 | 2/3 | 2/3 | 7/7 | 0/1 |
| deepseek-guardfix24-r2 / mcts | 2/4 | 1/3 | 3/3 | 7/7 | 0/1 |
| deepseek-guardfix24-r2 / hierarchical | 2/4 | 0/3 | 1/3 | 7/7 | 1/1 |
| deepseek-guardfix24-r3 / restart-repair | 3/4 | 1/3 | 3/3 | 7/7 | 1/1 |
| deepseek-guardfix24-r3 / bestfs | 2/4 | 0/3 | 2/3 | 6/7 | 0/1 |
| deepseek-guardfix24-r3 / mcts | 2/4 | 0/3 | 3/3 | 7/7 | 0/1 |
| deepseek-guardfix24-r3 / hierarchical | 2/4 | 0/3 | 1/3 | 7/7 | 0/1 |

## Failures and coverage

- deepseek-guardfix24-r1 / restart-repair: `{"context_limit": 2, "solved": 14, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 14, "proof_failed": 29, "syntax_failed": 13, "unsafe_edit": 4, "verified": 14}`
- deepseek-guardfix24-r1 / bestfs: `{"context_limit": 2, "model_budget": 5, "solved": 11}`
  Candidate outcomes: `{"compiler_failed": 40, "proof_failed": 59, "syntax_failed": 6, "unsafe_edit": 7, "verified": 11}`
- deepseek-guardfix24-r1 / mcts: `{"context_limit": 2, "model_budget": 3, "solved": 12, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 36, "proof_failed": 40, "syntax_failed": 4, "unsafe_edit": 10, "verified": 12}`
- deepseek-guardfix24-r1 / hierarchical: `{"context_limit": 2, "model_budget": 7, "solved": 9}`
  Candidate outcomes: `{"compiler_failed": 34, "helper_verified": 30, "proof_failed": 38, "syntax_failed": 5, "unsafe_edit": 36, "verified": 9}`
- deepseek-guardfix24-r2 / restart-repair: `{"context_limit": 2, "invalid_candidate": 1, "model_budget": 1, "solved": 13, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 24, "proof_failed": 34, "syntax_failed": 6, "unsafe_edit": 5, "verified": 13}`
- deepseek-guardfix24-r2 / bestfs: `{"context_limit": 2, "model_budget": 3, "solved": 13}`
  Candidate outcomes: `{"compiler_failed": 31, "proof_failed": 56, "syntax_failed": 1, "unsafe_edit": 3, "verified": 13}`
- deepseek-guardfix24-r2 / mcts: `{"context_limit": 2, "model_budget": 3, "solved": 13}`
  Candidate outcomes: `{"compiler_failed": 27, "proof_failed": 41, "syntax_failed": 3, "unsafe_edit": 6, "verified": 13}`
- deepseek-guardfix24-r2 / hierarchical: `{"context_limit": 2, "model_budget": 5, "solved": 11}`
  Candidate outcomes: `{"compiler_failed": 37, "helper_verified": 28, "proof_failed": 28, "syntax_failed": 7, "unsafe_edit": 39, "verified": 11}`
- deepseek-guardfix24-r3 / restart-repair: `{"context_limit": 2, "solved": 15, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 23, "proof_failed": 32, "syntax_failed": 1, "unsafe_edit": 3, "verified": 15}`
- deepseek-guardfix24-r3 / bestfs: `{"context_limit": 2, "model_budget": 6, "solved": 10}`
  Candidate outcomes: `{"compiler_failed": 44, "proof_failed": 48, "syntax_failed": 8, "unsafe_edit": 7, "verified": 10}`
- deepseek-guardfix24-r3 / mcts: `{"context_limit": 2, "model_budget": 4, "solved": 12}`
  Candidate outcomes: `{"compiler_failed": 29, "proof_failed": 48, "syntax_failed": 6, "unsafe_edit": 11, "verified": 12}`
- deepseek-guardfix24-r3 / hierarchical: `{"context_limit": 2, "model_budget": 6, "solved": 10}`
  Candidate outcomes: `{"compiler_failed": 31, "helper_verified": 24, "proof_failed": 31, "syntax_failed": 3, "unsafe_edit": 35, "verified": 10}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| restart-repair | 56 | 26 | 46.4% | 4 |
| bestfs | 105 | 53 | 50.5% | 2 |
| mcts | 84 | 35 | 41.7% | 10 |
| hierarchical | 134 | 60 | 44.8% | 31 |
| restart-repair | 64 | 30 | 46.9% | 2 |
| bestfs | 86 | 52 | 60.5% | 2 |
| mcts | 72 | 37 | 51.4% | 4 |
| hierarchical | 132 | 50 | 37.9% | 11 |
| restart-repair | 56 | 30 | 53.6% | 7 |
| bestfs | 99 | 41 | 41.4% | 5 |
| mcts | 88 | 43 | 48.9% | 3 |
| hierarchical | 116 | 48 | 41.4% | 34 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-guardfix24-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- deepseek-guardfix24-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- deepseek-guardfix24-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| restart-repair | 27 | 62 | 9 | 6 | 4 |
| bestfs | 38 | 112 | 77 | 3 | 4 |
| mcts | 50 | 96 | 33 | 4 | 5 |
| hierarchical | 222 | 188 | 88 | 12 | 21 |
| restart-repair | 27 | 70 | 9 | 6 | 4 |
| bestfs | 31 | 92 | 63 | 2 | 4 |
| mcts | 42 | 80 | 24 | 4 | 5 |
| hierarchical | 206 | 179 | 85 | 11 | 21 |
| restart-repair | 29 | 65 | 11 | 6 | 4 |
| bestfs | 37 | 112 | 77 | 2 | 4 |
| mcts | 49 | 96 | 32 | 4 | 5 |
| hierarchical | 207 | 174 | 91 | 6 | 21 |
