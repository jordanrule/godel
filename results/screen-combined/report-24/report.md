# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| screen-deepseek-v4.1-flash-24-r1 / bestfs | 8/18 | 124 | 359358 | 79 | 4007.6 |
| screen-deepseek-v4.1-flash-24-r2 / bestfs | 8/18 | 130 | 434889 | 74 | 4231.9 |
| screen-deepseek-v4.1-flash-24-r3 / bestfs | 7/18 | 112 | 411772 | 57 | 3468.4 |
| screen-glm-5.3-flash-24-r1 / bestfs | 6/18 | 128 | 261185 | 74 | 1225.5 |
| screen-glm-5.3-flash-24-r2 / bestfs | 6/18 | 163 | 371692 | 91 | 1855.3 |
| screen-glm-5.3-flash-24-r3 / bestfs | 7/18 | 142 | 286522 | 75 | 2276.1 |
| screen-qwen3-coder-30b-24-r1 / bestfs | 2/18 | 358 | 140669 | 146 | 992.4 |
| screen-qwen3-coder-30b-24-r2 / bestfs | 3/18 | 290 | 157727 | 117 | 952.3 |
| screen-qwen3-coder-30b-24-r3 / bestfs | 1/18 | 350 | 143766 | 120 | 824.7 |
| screen-qwen4-35b-24-r1 / bestfs | 2/18 | 85 | 492039 | 32 | 2666.5 |
| screen-qwen4-35b-24-r2 / bestfs | 2/18 | 82 | 444244 | 21 | 3038.0 |
| screen-qwen4-35b-24-r3 / bestfs | 0/18 | 63 | 343594 | 24 | 2376.6 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| screen-deepseek-v4.1-flash-24-r1 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-deepseek-v4.1-flash-24-r1 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-deepseek-v4.1-flash-24-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-deepseek-v4.1-flash-24-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-deepseek-v4.1-flash-24-r3 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-deepseek-v4.1-flash-24-r3 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-24-r1 | planner | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-24-r1 | coder | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-24-r2 | planner | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-24-r2 | coder | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-24-r3 | planner | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-24-r3 | coder | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-qwen3-coder-30b-24-r1 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| screen-qwen3-coder-30b-24-r1 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| screen-qwen3-coder-30b-24-r2 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| screen-qwen3-coder-30b-24-r2 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| screen-qwen3-coder-30b-24-r3 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| screen-qwen3-coder-30b-24-r3 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| screen-qwen4-35b-24-r1 | planner | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |
| screen-qwen4-35b-24-r1 | coder | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |
| screen-qwen4-35b-24-r2 | planner | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |
| screen-qwen4-35b-24-r2 | coder | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |
| screen-qwen4-35b-24-r3 | planner | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |
| screen-qwen4-35b-24-r3 | coder | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| screen-deepseek-v4.1-flash-24-r1 / bestfs | planner | 29 | 91107 | 43139 | 35178 | 0 |
| screen-deepseek-v4.1-flash-24-r1 / bestfs | coder | 95 | 307549 | 316219 | 267260 | 0 |
| screen-deepseek-v4.1-flash-24-r2 / bestfs | planner | 30 | 93509 | 54400 | 45587 | 0 |
| screen-deepseek-v4.1-flash-24-r2 / bestfs | coder | 100 | 325293 | 380489 | 335734 | 0 |
| screen-deepseek-v4.1-flash-24-r3 / bestfs | planner | 26 | 71512 | 50818 | 42848 | 0 |
| screen-deepseek-v4.1-flash-24-r3 / bestfs | coder | 86 | 254841 | 352954 | 322274 | 8000 |
| screen-glm-5.3-flash-24-r1 / bestfs | planner | 28 | 80618 | 12499 | 3124 | 0 |
| screen-glm-5.3-flash-24-r1 / bestfs | coder | 100 | 298012 | 248686 | 209616 | 0 |
| screen-glm-5.3-flash-24-r2 / bestfs | planner | 36 | 104127 | 16036 | 4696 | 0 |
| screen-glm-5.3-flash-24-r2 / bestfs | coder | 127 | 387437 | 355656 | 299898 | 0 |
| screen-glm-5.3-flash-24-r3 / bestfs | planner | 32 | 88888 | 19463 | 9115 | 0 |
| screen-glm-5.3-flash-24-r3 / bestfs | coder | 110 | 324334 | 267059 | 217884 | 0 |
| screen-qwen3-coder-30b-24-r1 / bestfs | planner | 75 | 213724 | 11383 | 0 | 0 |
| screen-qwen3-coder-30b-24-r1 / bestfs | coder | 283 | 805175 | 129286 | 0 | 0 |
| screen-qwen3-coder-30b-24-r2 / bestfs | planner | 61 | 182231 | 9307 | 0 | 0 |
| screen-qwen3-coder-30b-24-r2 / bestfs | coder | 229 | 684495 | 148420 | 0 | 0 |
| screen-qwen3-coder-30b-24-r3 / bestfs | planner | 73 | 206387 | 10351 | 0 | 0 |
| screen-qwen3-coder-30b-24-r3 / bestfs | coder | 277 | 786473 | 133415 | 0 | 0 |
| screen-qwen4-35b-24-r1 / bestfs | planner | 26 | 63523 | 136917 | 130363 | 0 |
| screen-qwen4-35b-24-r1 / bestfs | coder | 59 | 142920 | 355122 | 350048 | 0 |
| screen-qwen4-35b-24-r2 / bestfs | planner | 24 | 66036 | 115371 | 109122 | 0 |
| screen-qwen4-35b-24-r2 / bestfs | coder | 58 | 182216 | 328873 | 317627 | 0 |
| screen-qwen4-35b-24-r3 / bestfs | planner | 20 | 54728 | 96678 | 91614 | 0 |
| screen-qwen4-35b-24-r3 / bestfs | coder | 43 | 140440 | 246916 | 238982 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| screen-deepseek-v4.1-flash-24-r1 / bestfs | Anvil | 3/6 |
| screen-deepseek-v4.1-flash-24-r1 / bestfs | IronKV | 2/6 |
| screen-deepseek-v4.1-flash-24-r1 / bestfs | NodeReplication | 3/6 |
| screen-deepseek-v4.1-flash-24-r2 / bestfs | Anvil | 3/6 |
| screen-deepseek-v4.1-flash-24-r2 / bestfs | IronKV | 2/6 |
| screen-deepseek-v4.1-flash-24-r2 / bestfs | NodeReplication | 3/6 |
| screen-deepseek-v4.1-flash-24-r3 / bestfs | Anvil | 2/6 |
| screen-deepseek-v4.1-flash-24-r3 / bestfs | IronKV | 1/6 |
| screen-deepseek-v4.1-flash-24-r3 / bestfs | NodeReplication | 4/6 |
| screen-glm-5.3-flash-24-r1 / bestfs | Anvil | 2/6 |
| screen-glm-5.3-flash-24-r1 / bestfs | IronKV | 1/6 |
| screen-glm-5.3-flash-24-r1 / bestfs | NodeReplication | 3/6 |
| screen-glm-5.3-flash-24-r2 / bestfs | Anvil | 1/6 |
| screen-glm-5.3-flash-24-r2 / bestfs | IronKV | 1/6 |
| screen-glm-5.3-flash-24-r2 / bestfs | NodeReplication | 4/6 |
| screen-glm-5.3-flash-24-r3 / bestfs | Anvil | 3/6 |
| screen-glm-5.3-flash-24-r3 / bestfs | IronKV | 1/6 |
| screen-glm-5.3-flash-24-r3 / bestfs | NodeReplication | 3/6 |
| screen-qwen3-coder-30b-24-r1 / bestfs | Anvil | 0/6 |
| screen-qwen3-coder-30b-24-r1 / bestfs | IronKV | 1/6 |
| screen-qwen3-coder-30b-24-r1 / bestfs | NodeReplication | 1/6 |
| screen-qwen3-coder-30b-24-r2 / bestfs | Anvil | 0/6 |
| screen-qwen3-coder-30b-24-r2 / bestfs | IronKV | 2/6 |
| screen-qwen3-coder-30b-24-r2 / bestfs | NodeReplication | 1/6 |
| screen-qwen3-coder-30b-24-r3 / bestfs | Anvil | 0/6 |
| screen-qwen3-coder-30b-24-r3 / bestfs | IronKV | 1/6 |
| screen-qwen3-coder-30b-24-r3 / bestfs | NodeReplication | 0/6 |
| screen-qwen4-35b-24-r1 / bestfs | Anvil | 1/6 |
| screen-qwen4-35b-24-r1 / bestfs | IronKV | 0/6 |
| screen-qwen4-35b-24-r1 / bestfs | NodeReplication | 1/6 |
| screen-qwen4-35b-24-r2 / bestfs | Anvil | 0/6 |
| screen-qwen4-35b-24-r2 / bestfs | IronKV | 0/6 |
| screen-qwen4-35b-24-r2 / bestfs | NodeReplication | 2/6 |
| screen-qwen4-35b-24-r3 / bestfs | Anvil | 0/6 |
| screen-qwen4-35b-24-r3 / bestfs | IronKV | 0/6 |
| screen-qwen4-35b-24-r3 / bestfs | NodeReplication | 0/6 |

## Failures and coverage

- screen-deepseek-v4.1-flash-24-r1 / bestfs: `{"context_limit": 2, "invalid_candidate": 4, "model_budget": 3, "solved": 8, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 48, "proof_failed": 23, "syntax_failed": 2, "unsafe_edit": 8, "verified": 8}`
- screen-deepseek-v4.1-flash-24-r2 / bestfs: `{"context_limit": 2, "invalid_candidate": 3, "model_budget": 3, "solved": 8, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 35, "proof_failed": 31, "unsafe_edit": 15, "verified": 8}`
- screen-deepseek-v4.1-flash-24-r3 / bestfs: `{"context_limit": 2, "inference_error": 1, "invalid_candidate": 7, "model_budget": 1, "solved": 7}`
  Candidate outcomes: `{"compiler_failed": 22, "proof_failed": 28, "syntax_failed": 7, "unsafe_edit": 13, "verified": 7}`
- screen-glm-5.3-flash-24-r1 / bestfs: `{"context_limit": 2, "invalid_candidate": 5, "model_budget": 2, "solved": 6, "unsolved": 3}`
  Candidate outcomes: `{"compiler_failed": 48, "proof_failed": 20, "syntax_failed": 8, "unsafe_edit": 14, "verified": 6}`
- screen-glm-5.3-flash-24-r2 / bestfs: `{"context_limit": 2, "invalid_candidate": 4, "model_budget": 4, "solved": 6, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 49, "proof_failed": 36, "syntax_failed": 1, "unsafe_edit": 21, "verified": 6}`
- screen-glm-5.3-flash-24-r3 / bestfs: `{"context_limit": 2, "invalid_candidate": 4, "model_budget": 3, "solved": 7, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 35, "proof_failed": 33, "syntax_failed": 7, "unsafe_edit": 19, "verified": 7}`
- screen-qwen3-coder-30b-24-r1 / bestfs: `{"context_limit": 2, "model_budget": 14, "solved": 2}`
  Candidate outcomes: `{"compiler_failed": 87, "proof_failed": 57, "syntax_failed": 50, "unsafe_edit": 47, "verified": 2}`
- screen-qwen3-coder-30b-24-r2 / bestfs: `{"context_limit": 2, "model_budget": 11, "solved": 3, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 68, "proof_failed": 46, "syntax_failed": 45, "unsafe_edit": 40, "verified": 3}`
- screen-qwen3-coder-30b-24-r3 / bestfs: `{"context_limit": 2, "model_budget": 14, "solved": 1, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 78, "proof_failed": 41, "syntax_failed": 64, "unsafe_edit": 56, "verified": 1}`
- screen-qwen4-35b-24-r1 / bestfs: `{"context_limit": 2, "invalid_candidate": 4, "invalid_plan": 8, "model_budget": 2, "solved": 2}`
  Candidate outcomes: `{"compiler_failed": 8, "proof_failed": 22, "syntax_failed": 5, "verified": 2}`
- screen-qwen4-35b-24-r2 / bestfs: `{"context_limit": 2, "invalid_candidate": 5, "invalid_plan": 8, "model_budget": 1, "solved": 2}`
  Candidate outcomes: `{"compiler_failed": 1, "proof_failed": 18, "syntax_failed": 14, "unsafe_edit": 7, "verified": 2}`
- screen-qwen4-35b-24-r3 / bestfs: `{"context_limit": 2, "invalid_candidate": 6, "invalid_plan": 9, "model_budget": 1}`
  Candidate outcomes: `{"compiler_failed": 7, "proof_failed": 17, "syntax_failed": 6, "unsafe_edit": 1}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| bestfs | 71 | 14 | 19.7% | 7 |
| bestfs | 71 | 22 | 31.0% | 5 |
| bestfs | 59 | 18 | 30.5% | 2 |
| bestfs | 78 | 9 | 11.5% | 0 |
| bestfs | 95 | 25 | 26.3% | 2 |
| bestfs | 83 | 23 | 27.7% | 6 |
| bestfs | 225 | 42 | 18.7% | 58 |
| bestfs | 184 | 32 | 17.4% | 42 |
| bestfs | 222 | 25 | 11.3% | 53 |
| bestfs | 19 | 7 | 36.8% | 0 |
| bestfs | 24 | 3 | 12.5% | 0 |
| bestfs | 13 | 0 | 0.0% | 2 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- screen-deepseek-v4.1-flash-24-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-deepseek-v4.1-flash-24-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-deepseek-v4.1-flash-24-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-glm-5.3-flash-24-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-glm-5.3-flash-24-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-glm-5.3-flash-24-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-qwen3-coder-30b-24-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-qwen3-coder-30b-24-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-qwen3-coder-30b-24-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-qwen4-35b-24-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-qwen4-35b-24-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-qwen4-35b-24-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| bestfs | 31 | 98 | 69 | 3 | 4 |
| bestfs | 32 | 103 | 73 | 3 | 4 |
| bestfs | 28 | 87 | 61 | 3 | 4 |
| bestfs | 30 | 102 | 74 | 3 | 4 |
| bestfs | 38 | 131 | 95 | 4 | 4 |
| bestfs | 34 | 113 | 81 | 3 | 4 |
| bestfs | 77 | 297 | 222 | 3 | 4 |
| bestfs | 63 | 240 | 179 | 3 | 4 |
| bestfs | 75 | 291 | 218 | 3 | 4 |
| bestfs | 28 | 61 | 44 | 3 | 4 |
| bestfs | 26 | 59 | 43 | 4 | 4 |
| bestfs | 22 | 44 | 33 | 3 | 4 |
