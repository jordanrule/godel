# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| deepseek-guardfix-r1 / direct | 7/18 | 21 | 71532 | 33 | 620.7 |
| deepseek-guardfix-r1 / restart-repair | 13/18 | 42 | 162747 | 46 | 1368.3 |
| deepseek-guardfix-r1 / best-of-n | 8/18 | 70 | 243316 | 50 | 2071.6 |
| deepseek-guardfix-r1 / bestfs | 10/18 | 63 | 194216 | 46 | 1630.0 |
| deepseek-guardfix-r1 / mcts | 9/18 | 71 | 185093 | 44 | 1554.0 |
| deepseek-guardfix-r1 / hierarchical | 4/18 | 88 | 250623 | 54 | 2036.8 |
| deepseek-guardfix-r2 / direct | 7/18 | 21 | 70739 | 32 | 671.3 |
| deepseek-guardfix-r2 / restart-repair | 10/18 | 50 | 199217 | 49 | 1644.3 |
| deepseek-guardfix-r2 / best-of-n | 11/18 | 63 | 207344 | 48 | 1723.0 |
| deepseek-guardfix-r2 / bestfs | 7/18 | 73 | 246214 | 50 | 2023.2 |
| deepseek-guardfix-r2 / mcts | 10/18 | 73 | 188284 | 47 | 1578.7 |
| deepseek-guardfix-r2 / hierarchical | 7/18 | 84 | 256422 | 51 | 2048.8 |
| deepseek-guardfix-r3 / direct | 7/18 | 20 | 71320 | 32 | 596.2 |
| deepseek-guardfix-r3 / restart-repair | 12/18 | 47 | 171461 | 49 | 1501.6 |
| deepseek-guardfix-r3 / best-of-n | 7/18 | 75 | 257144 | 55 | 2123.9 |
| deepseek-guardfix-r3 / bestfs | 9/18 | 70 | 211348 | 48 | 1733.9 |
| deepseek-guardfix-r3 / mcts | 8/18 | 73 | 191425 | 45 | 1617.4 |
| deepseek-guardfix-r3 / hierarchical | 5/18 | 85 | 259439 | 57 | 2136.6 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| deepseek-guardfix-r1 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix-r1 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix-r3 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| deepseek-guardfix-r3 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| deepseek-guardfix-r1 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix-r1 / direct | coder | 21 | 61117 | 71532 | 63624 | 0 |
| deepseek-guardfix-r1 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix-r1 / restart-repair | coder | 42 | 125657 | 162747 | 144480 | 0 |
| deepseek-guardfix-r1 / best-of-n | planner | 16 | 42117 | 29268 | 24397 | 0 |
| deepseek-guardfix-r1 / best-of-n | coder | 54 | 186926 | 214048 | 189105 | 0 |
| deepseek-guardfix-r1 / bestfs | planner | 18 | 46772 | 25858 | 21443 | 0 |
| deepseek-guardfix-r1 / bestfs | coder | 45 | 126866 | 168358 | 152940 | 0 |
| deepseek-guardfix-r1 / mcts | planner | 28 | 83937 | 46893 | 40243 | 0 |
| deepseek-guardfix-r1 / mcts | coder | 43 | 143013 | 138200 | 117723 | 0 |
| deepseek-guardfix-r1 / hierarchical | planner | 26 | 72926 | 85657 | 74724 | 0 |
| deepseek-guardfix-r1 / hierarchical | coder | 62 | 189762 | 164966 | 145589 | 0 |
| deepseek-guardfix-r2 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix-r2 / direct | coder | 21 | 61117 | 70739 | 64193 | 0 |
| deepseek-guardfix-r2 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix-r2 / restart-repair | coder | 50 | 163681 | 199217 | 178380 | 0 |
| deepseek-guardfix-r2 / best-of-n | planner | 16 | 42117 | 35090 | 30518 | 0 |
| deepseek-guardfix-r2 / best-of-n | coder | 47 | 149054 | 172254 | 148564 | 0 |
| deepseek-guardfix-r2 / bestfs | planner | 20 | 54097 | 28617 | 23406 | 0 |
| deepseek-guardfix-r2 / bestfs | coder | 53 | 161786 | 217597 | 198527 | 0 |
| deepseek-guardfix-r2 / mcts | planner | 31 | 98344 | 53543 | 45957 | 0 |
| deepseek-guardfix-r2 / mcts | coder | 42 | 136611 | 134741 | 117331 | 0 |
| deepseek-guardfix-r2 / hierarchical | planner | 25 | 71039 | 92295 | 81196 | 0 |
| deepseek-guardfix-r2 / hierarchical | coder | 59 | 176711 | 164127 | 144682 | 0 |
| deepseek-guardfix-r3 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix-r3 / direct | coder | 20 | 58463 | 71320 | 62182 | 0 |
| deepseek-guardfix-r3 / restart-repair | planner | 0 | 0 | 0 | 0 | 0 |
| deepseek-guardfix-r3 / restart-repair | coder | 47 | 143141 | 171461 | 153855 | 0 |
| deepseek-guardfix-r3 / best-of-n | planner | 16 | 42117 | 34993 | 30263 | 0 |
| deepseek-guardfix-r3 / best-of-n | coder | 59 | 202719 | 222151 | 191143 | 0 |
| deepseek-guardfix-r3 / bestfs | planner | 21 | 56437 | 30130 | 24778 | 0 |
| deepseek-guardfix-r3 / bestfs | coder | 49 | 139081 | 181218 | 159231 | 0 |
| deepseek-guardfix-r3 / mcts | planner | 30 | 88709 | 51106 | 43822 | 0 |
| deepseek-guardfix-r3 / mcts | coder | 43 | 135936 | 140319 | 122999 | 0 |
| deepseek-guardfix-r3 / hierarchical | planner | 25 | 72939 | 92055 | 81075 | 0 |
| deepseek-guardfix-r3 / hierarchical | coder | 60 | 182826 | 167384 | 147185 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| deepseek-guardfix-r1 / direct | Anvil | 2/6 |
| deepseek-guardfix-r1 / direct | IronKV | 2/6 |
| deepseek-guardfix-r1 / direct | NodeReplication | 3/6 |
| deepseek-guardfix-r1 / restart-repair | Anvil | 4/6 |
| deepseek-guardfix-r1 / restart-repair | IronKV | 3/6 |
| deepseek-guardfix-r1 / restart-repair | NodeReplication | 6/6 |
| deepseek-guardfix-r1 / best-of-n | Anvil | 2/6 |
| deepseek-guardfix-r1 / best-of-n | IronKV | 1/6 |
| deepseek-guardfix-r1 / best-of-n | NodeReplication | 5/6 |
| deepseek-guardfix-r1 / bestfs | Anvil | 3/6 |
| deepseek-guardfix-r1 / bestfs | IronKV | 3/6 |
| deepseek-guardfix-r1 / bestfs | NodeReplication | 4/6 |
| deepseek-guardfix-r1 / mcts | Anvil | 3/6 |
| deepseek-guardfix-r1 / mcts | IronKV | 2/6 |
| deepseek-guardfix-r1 / mcts | NodeReplication | 4/6 |
| deepseek-guardfix-r1 / hierarchical | Anvil | 2/6 |
| deepseek-guardfix-r1 / hierarchical | IronKV | 0/6 |
| deepseek-guardfix-r1 / hierarchical | NodeReplication | 2/6 |
| deepseek-guardfix-r2 / direct | Anvil | 2/6 |
| deepseek-guardfix-r2 / direct | IronKV | 2/6 |
| deepseek-guardfix-r2 / direct | NodeReplication | 3/6 |
| deepseek-guardfix-r2 / restart-repair | Anvil | 2/6 |
| deepseek-guardfix-r2 / restart-repair | IronKV | 3/6 |
| deepseek-guardfix-r2 / restart-repair | NodeReplication | 5/6 |
| deepseek-guardfix-r2 / best-of-n | Anvil | 3/6 |
| deepseek-guardfix-r2 / best-of-n | IronKV | 4/6 |
| deepseek-guardfix-r2 / best-of-n | NodeReplication | 4/6 |
| deepseek-guardfix-r2 / bestfs | Anvil | 2/6 |
| deepseek-guardfix-r2 / bestfs | IronKV | 1/6 |
| deepseek-guardfix-r2 / bestfs | NodeReplication | 4/6 |
| deepseek-guardfix-r2 / mcts | Anvil | 2/6 |
| deepseek-guardfix-r2 / mcts | IronKV | 5/6 |
| deepseek-guardfix-r2 / mcts | NodeReplication | 3/6 |
| deepseek-guardfix-r2 / hierarchical | Anvil | 2/6 |
| deepseek-guardfix-r2 / hierarchical | IronKV | 0/6 |
| deepseek-guardfix-r2 / hierarchical | NodeReplication | 5/6 |
| deepseek-guardfix-r3 / direct | Anvil | 2/6 |
| deepseek-guardfix-r3 / direct | IronKV | 2/6 |
| deepseek-guardfix-r3 / direct | NodeReplication | 3/6 |
| deepseek-guardfix-r3 / restart-repair | Anvil | 3/6 |
| deepseek-guardfix-r3 / restart-repair | IronKV | 4/6 |
| deepseek-guardfix-r3 / restart-repair | NodeReplication | 5/6 |
| deepseek-guardfix-r3 / best-of-n | Anvil | 2/6 |
| deepseek-guardfix-r3 / best-of-n | IronKV | 2/6 |
| deepseek-guardfix-r3 / best-of-n | NodeReplication | 3/6 |
| deepseek-guardfix-r3 / bestfs | Anvil | 3/6 |
| deepseek-guardfix-r3 / bestfs | IronKV | 3/6 |
| deepseek-guardfix-r3 / bestfs | NodeReplication | 3/6 |
| deepseek-guardfix-r3 / mcts | Anvil | 2/6 |
| deepseek-guardfix-r3 / mcts | IronKV | 3/6 |
| deepseek-guardfix-r3 / mcts | NodeReplication | 3/6 |
| deepseek-guardfix-r3 / hierarchical | Anvil | 2/6 |
| deepseek-guardfix-r3 / hierarchical | IronKV | 0/6 |
| deepseek-guardfix-r3 / hierarchical | NodeReplication | 3/6 |

## Method × obligation type

Rule-based labels from `data/dev18-obligations` (target signatures and contracts only).

| Run / method | temporal/liveness | invariant preservation | marshalling | collection lemma | arithmetic |
|---|---:|---:|---:|---:|---:|
| deepseek-guardfix-r1 / direct | 1/4 | 0/3 | 2/3 | 4/7 | 0/1 |
| deepseek-guardfix-r1 / restart-repair | 3/4 | 0/3 | 2/3 | 7/7 | 1/1 |
| deepseek-guardfix-r1 / best-of-n | 1/4 | 0/3 | 0/3 | 7/7 | 0/1 |
| deepseek-guardfix-r1 / bestfs | 2/4 | 0/3 | 2/3 | 6/7 | 0/1 |
| deepseek-guardfix-r1 / mcts | 2/4 | 0/3 | 1/3 | 6/7 | 0/1 |
| deepseek-guardfix-r1 / hierarchical | 1/4 | 0/3 | 0/3 | 3/7 | 0/1 |
| deepseek-guardfix-r2 / direct | 1/4 | 0/3 | 1/3 | 5/7 | 0/1 |
| deepseek-guardfix-r2 / restart-repair | 1/4 | 0/3 | 2/3 | 7/7 | 0/1 |
| deepseek-guardfix-r2 / best-of-n | 2/4 | 0/3 | 3/3 | 6/7 | 0/1 |
| deepseek-guardfix-r2 / bestfs | 1/4 | 0/3 | 0/3 | 6/7 | 0/1 |
| deepseek-guardfix-r2 / mcts | 1/4 | 1/3 | 3/3 | 5/7 | 0/1 |
| deepseek-guardfix-r2 / hierarchical | 1/4 | 0/3 | 0/3 | 5/7 | 1/1 |
| deepseek-guardfix-r3 / direct | 1/4 | 0/3 | 2/3 | 4/7 | 0/1 |
| deepseek-guardfix-r3 / restart-repair | 2/4 | 1/3 | 2/3 | 7/7 | 0/1 |
| deepseek-guardfix-r3 / best-of-n | 1/4 | 0/3 | 1/3 | 5/7 | 0/1 |
| deepseek-guardfix-r3 / bestfs | 2/4 | 0/3 | 3/3 | 4/7 | 0/1 |
| deepseek-guardfix-r3 / mcts | 1/4 | 0/3 | 2/3 | 5/7 | 0/1 |
| deepseek-guardfix-r3 / hierarchical | 1/4 | 0/3 | 0/3 | 4/7 | 0/1 |

## Failures and coverage

- deepseek-guardfix-r1 / direct: `{"context_limit": 2, "solved": 7, "unsolved": 9}`
  Candidate outcomes: `{"compiler_failed": 7, "proof_failed": 19, "unsafe_edit": 1, "verified": 7}`
- deepseek-guardfix-r1 / restart-repair: `{"context_limit": 2, "model_budget": 3, "solved": 13}`
  Candidate outcomes: `{"compiler_failed": 7, "proof_failed": 26, "unsafe_edit": 4, "verified": 13}`
- deepseek-guardfix-r1 / best-of-n: `{"context_limit": 2, "invalid_candidate": 1, "model_budget": 7, "solved": 8}`
  Candidate outcomes: `{"compiler_failed": 16, "proof_failed": 26, "unsafe_edit": 3, "verified": 8}`
- deepseek-guardfix-r1 / bestfs: `{"context_limit": 2, "invalid_candidate": 1, "model_budget": 5, "solved": 10}`
  Candidate outcomes: `{"compiler_failed": 11, "proof_failed": 25, "syntax_failed": 2, "unsafe_edit": 2, "verified": 10}`
- deepseek-guardfix-r1 / mcts: `{"context_limit": 2, "model_budget": 6, "solved": 9, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 14, "proof_failed": 21, "syntax_failed": 4, "unsafe_edit": 2, "verified": 9}`
- deepseek-guardfix-r1 / hierarchical: `{"context_limit": 2, "model_budget": 12, "solved": 4}`
  Candidate outcomes: `{"compiler_failed": 17, "helper_verified": 15, "proof_failed": 18, "syntax_failed": 3, "unsafe_edit": 9, "verified": 4}`
- deepseek-guardfix-r2 / direct: `{"context_limit": 2, "solved": 7, "unsolved": 9}`
  Candidate outcomes: `{"compiler_failed": 4, "proof_failed": 21, "syntax_failed": 1, "unsafe_edit": 1, "verified": 7}`
- deepseek-guardfix-r2 / restart-repair: `{"context_limit": 2, "invalid_candidate": 1, "model_budget": 4, "solved": 10, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 12, "proof_failed": 27, "syntax_failed": 2, "unsafe_edit": 3, "verified": 10}`
- deepseek-guardfix-r2 / best-of-n: `{"context_limit": 2, "model_budget": 4, "solved": 11, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 14, "proof_failed": 23, "syntax_failed": 2, "unsafe_edit": 4, "verified": 11}`
- deepseek-guardfix-r2 / bestfs: `{"context_limit": 2, "model_budget": 9, "solved": 7}`
  Candidate outcomes: `{"compiler_failed": 17, "proof_failed": 26, "syntax_failed": 1, "unsafe_edit": 1, "verified": 7}`
- deepseek-guardfix-r2 / mcts: `{"context_limit": 2, "model_budget": 6, "solved": 10}`
  Candidate outcomes: `{"compiler_failed": 11, "proof_failed": 26, "syntax_failed": 2, "verified": 10}`
- deepseek-guardfix-r2 / hierarchical: `{"context_limit": 2, "model_budget": 9, "solved": 7}`
  Candidate outcomes: `{"compiler_failed": 10, "helper_verified": 14, "proof_failed": 20, "unsafe_edit": 10, "verified": 7}`
- deepseek-guardfix-r3 / direct: `{"context_limit": 2, "solved": 7, "unsolved": 9}`
  Candidate outcomes: `{"compiler_failed": 7, "proof_failed": 18, "unsafe_edit": 2, "verified": 7}`
- deepseek-guardfix-r3 / restart-repair: `{"context_limit": 2, "model_budget": 2, "solved": 12, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 9, "proof_failed": 28, "syntax_failed": 2, "unsafe_edit": 3, "verified": 12}`
- deepseek-guardfix-r3 / best-of-n: `{"context_limit": 2, "model_budget": 9, "solved": 7}`
  Candidate outcomes: `{"compiler_failed": 26, "proof_failed": 22, "syntax_failed": 2, "unsafe_edit": 3, "verified": 7}`
- deepseek-guardfix-r3 / bestfs: `{"context_limit": 2, "model_budget": 7, "solved": 9}`
  Candidate outcomes: `{"compiler_failed": 14, "proof_failed": 25, "syntax_failed": 6, "unsafe_edit": 1, "verified": 9}`
- deepseek-guardfix-r3 / mcts: `{"context_limit": 2, "model_budget": 8, "solved": 8}`
  Candidate outcomes: `{"compiler_failed": 13, "proof_failed": 24, "syntax_failed": 4, "unsafe_edit": 1, "verified": 8}`
- deepseek-guardfix-r3 / hierarchical: `{"context_limit": 2, "model_budget": 11, "solved": 5}`
  Candidate outcomes: `{"compiler_failed": 14, "helper_verified": 16, "proof_failed": 22, "unsafe_edit": 4, "verified": 5}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 16 | 9 | 56.2% | 0 |
| restart-repair | 32 | 22 | 68.8% | 0 |
| best-of-n | 35 | 17 | 48.6% | 1 |
| bestfs | 32 | 18 | 56.2% | 0 |
| mcts | 32 | 13 | 40.6% | 2 |
| hierarchical | 48 | 20 | 41.7% | 1 |
| direct | 16 | 11 | 68.8% | 0 |
| restart-repair | 36 | 20 | 55.6% | 0 |
| best-of-n | 36 | 17 | 47.2% | 1 |
| bestfs | 34 | 16 | 47.1% | 1 |
| mcts | 31 | 19 | 61.3% | 2 |
| hierarchical | 43 | 24 | 55.8% | 5 |
| direct | 16 | 8 | 50.0% | 0 |
| restart-repair | 36 | 23 | 63.9% | 0 |
| best-of-n | 42 | 12 | 28.6% | 2 |
| bestfs | 37 | 17 | 45.9% | 2 |
| mcts | 32 | 15 | 46.9% | 2 |
| hierarchical | 43 | 26 | 60.5% | 2 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- deepseek-guardfix-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- deepseek-guardfix-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- deepseek-guardfix-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| restart-repair | 28 | 37 | 10 | 2 | 3 |
| best-of-n | 32 | 47 | 16 | 2 | 3 |
| bestfs | 23 | 36 | 18 | 2 | 3 |
| mcts | 31 | 41 | 13 | 2 | 3 |
| hierarchical | 90 | 63 | 20 | 4 | 4 |
| direct | 18 | 18 | 0 | 1 | 1 |
| restart-repair | 31 | 44 | 13 | 2 | 3 |
| best-of-n | 28 | 42 | 12 | 2 | 3 |
| bestfs | 27 | 44 | 24 | 2 | 3 |
| mcts | 26 | 39 | 8 | 2 | 3 |
| hierarchical | 82 | 57 | 18 | 4 | 4 |
| direct | 18 | 18 | 0 | 1 | 1 |
| restart-repair | 28 | 40 | 10 | 2 | 3 |
| best-of-n | 35 | 56 | 19 | 2 | 3 |
| bestfs | 25 | 45 | 24 | 2 | 3 |
| mcts | 31 | 43 | 13 | 2 | 3 |
| hierarchical | 83 | 61 | 17 | 6 | 4 |
