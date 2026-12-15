# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| screen-deepseek-v4.1-flash-6-r1 / direct | 5/18 | 16 | 70023 | 27 | 1049.8 |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | 4/18 | 64 | 263854 | 37 | 4011.7 |
| screen-deepseek-v4.1-flash-6-r2 / direct | 6/18 | 16 | 73497 | 27 | 828.4 |
| screen-deepseek-v4.1-flash-6-r2 / best-of-n | 6/18 | 63 | 248387 | 40 | 2738.6 |
| screen-deepseek-v4.1-flash-6-r3 / direct | 5/18 | 16 | 71146 | 27 | 744.6 |
| screen-deepseek-v4.1-flash-6-r3 / best-of-n | 7/18 | 60 | 230777 | 37 | 2397.6 |
| screen-glm-5.3-flash-6-r1 / direct | 5/18 | 16 | 48292 | 26 | 381.0 |
| screen-glm-5.3-flash-6-r1 / best-of-n | 5/18 | 72 | 203486 | 44 | 1648.7 |
| screen-glm-5.3-flash-6-r2 / direct | 3/18 | 16 | 49378 | 26 | 240.1 |
| screen-glm-5.3-flash-6-r2 / best-of-n | 6/18 | 68 | 160045 | 47 | 864.6 |
| screen-glm-5.3-flash-6-r3 / direct | 1/18 | 16 | 56013 | 27 | 285.5 |
| screen-glm-5.3-flash-6-r3 / best-of-n | 6/18 | 63 | 179145 | 39 | 994.9 |
| screen-qwen3-coder-30b-6-r1 / direct | 0/18 | 16 | 14582 | 28 | 107.2 |
| screen-qwen3-coder-30b-6-r1 / best-of-n | 1/18 | 88 | 41114 | 60 | 338.0 |
| screen-qwen3-coder-30b-6-r2 / direct | 1/18 | 16 | 11546 | 25 | 63.5 |
| screen-qwen3-coder-30b-6-r2 / best-of-n | 1/18 | 89 | 36140 | 58 | 345.4 |
| screen-qwen3-coder-30b-6-r3 / direct | 0/18 | 16 | 7181 | 30 | 65.1 |
| screen-qwen3-coder-30b-6-r3 / best-of-n | 0/18 | 92 | 52409 | 60 | 407.5 |
| screen-qwen4-35b-6-r1 / direct | 2/18 | 16 | 118696 | 21 | 623.9 |
| screen-qwen4-35b-6-r1 / best-of-n | 2/18 | 50 | 308644 | 24 | 1539.8 |
| screen-qwen4-35b-6-r2 / direct | 1/18 | 16 | 109984 | 22 | 708.8 |
| screen-qwen4-35b-6-r2 / best-of-n | 0/18 | 43 | 307899 | 18 | 2000.0 |
| screen-qwen4-35b-6-r3 / direct | 1/18 | 16 | 119567 | 20 | 808.2 |
| screen-qwen4-35b-6-r3 / best-of-n | 1/18 | 32 | 224887 | 19 | 1619.3 |

## Model roles

| Run | Role | Model ID | Serving | Context |
|---|---|---|---|---:|
| screen-deepseek-v4.1-flash-6-r1 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-deepseek-v4.1-flash-6-r1 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-deepseek-v4.1-flash-6-r2 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-deepseek-v4.1-flash-6-r2 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-deepseek-v4.1-flash-6-r3 | planner | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-deepseek-v4.1-flash-6-r3 | coder | deepseek-ai/DeepSeek-V4.1-Flash-1214 | openrouter: deepinfra/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-6-r1 | planner | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-6-r1 | coder | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-6-r2 | planner | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-6-r2 | coder | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-6-r3 | planner | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-glm-5.3-flash-6-r3 | coder | zai-org/GLM-5.3-Flash | openrouter: parasail/fp8 (quantization fp8, seed honored True) | 1048576 |
| screen-qwen3-coder-30b-6-r1 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| screen-qwen3-coder-30b-6-r1 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| screen-qwen3-coder-30b-6-r2 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| screen-qwen3-coder-30b-6-r2 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| screen-qwen3-coder-30b-6-r3 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| screen-qwen3-coder-30b-6-r3 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | openrouter: amazon-bedrock (quantization unknown, seed honored False) | 262144 |
| screen-qwen4-35b-6-r1 | planner | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |
| screen-qwen4-35b-6-r1 | coder | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |
| screen-qwen4-35b-6-r2 | planner | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |
| screen-qwen4-35b-6-r2 | coder | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |
| screen-qwen4-35b-6-r3 | planner | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |
| screen-qwen4-35b-6-r3 | coder | Qwen/Qwen4-35B-A3B | openrouter: featherless/bf16 (quantization bf16, seed honored True) | 1048576 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Of which reasoning | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|---:|
| screen-deepseek-v4.1-flash-6-r1 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-deepseek-v4.1-flash-6-r1 / direct | coder | 16 | 42482 | 70023 | 65564 | 0 |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | planner | 16 | 42365 | 41432 | 36898 | 0 |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | coder | 48 | 147791 | 222422 | 203523 | 0 |
| screen-deepseek-v4.1-flash-6-r2 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-deepseek-v4.1-flash-6-r2 / direct | coder | 16 | 42482 | 73497 | 67296 | 0 |
| screen-deepseek-v4.1-flash-6-r2 / best-of-n | planner | 16 | 42365 | 34486 | 29987 | 0 |
| screen-deepseek-v4.1-flash-6-r2 / best-of-n | coder | 47 | 134420 | 213901 | 199224 | 0 |
| screen-deepseek-v4.1-flash-6-r3 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-deepseek-v4.1-flash-6-r3 / direct | coder | 16 | 42482 | 71146 | 64735 | 0 |
| screen-deepseek-v4.1-flash-6-r3 / best-of-n | planner | 16 | 42365 | 27911 | 23316 | 0 |
| screen-deepseek-v4.1-flash-6-r3 / best-of-n | coder | 44 | 132306 | 202866 | 188748 | 0 |
| screen-glm-5.3-flash-6-r1 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-glm-5.3-flash-6-r1 / direct | coder | 16 | 40590 | 48292 | 43426 | 0 |
| screen-glm-5.3-flash-6-r1 / best-of-n | planner | 16 | 40574 | 8765 | 3373 | 0 |
| screen-glm-5.3-flash-6-r1 / best-of-n | coder | 56 | 155027 | 194721 | 174754 | 0 |
| screen-glm-5.3-flash-6-r2 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-glm-5.3-flash-6-r2 / direct | coder | 16 | 40590 | 49378 | 44318 | 0 |
| screen-glm-5.3-flash-6-r2 / best-of-n | planner | 16 | 40574 | 18605 | 13215 | 0 |
| screen-glm-5.3-flash-6-r2 / best-of-n | coder | 52 | 138624 | 141440 | 113603 | 0 |
| screen-glm-5.3-flash-6-r3 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-glm-5.3-flash-6-r3 / direct | coder | 16 | 40590 | 56013 | 50832 | 0 |
| screen-glm-5.3-flash-6-r3 / best-of-n | planner | 16 | 40574 | 14033 | 8233 | 0 |
| screen-glm-5.3-flash-6-r3 / best-of-n | coder | 47 | 138909 | 165112 | 147436 | 0 |
| screen-qwen3-coder-30b-6-r1 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-qwen3-coder-30b-6-r1 / direct | coder | 16 | 40989 | 14582 | 0 | 0 |
| screen-qwen3-coder-30b-6-r1 / best-of-n | planner | 16 | 40967 | 2180 | 0 | 0 |
| screen-qwen3-coder-30b-6-r1 / best-of-n | coder | 72 | 210237 | 38934 | 0 | 0 |
| screen-qwen3-coder-30b-6-r2 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-qwen3-coder-30b-6-r2 / direct | coder | 16 | 40989 | 11546 | 0 | 0 |
| screen-qwen3-coder-30b-6-r2 / best-of-n | planner | 16 | 40967 | 2356 | 0 | 0 |
| screen-qwen3-coder-30b-6-r2 / best-of-n | coder | 73 | 208093 | 33784 | 0 | 0 |
| screen-qwen3-coder-30b-6-r3 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-qwen3-coder-30b-6-r3 / direct | coder | 16 | 40989 | 7181 | 0 | 0 |
| screen-qwen3-coder-30b-6-r3 / best-of-n | planner | 16 | 40967 | 2346 | 0 | 0 |
| screen-qwen3-coder-30b-6-r3 / best-of-n | coder | 76 | 219033 | 50063 | 0 | 0 |
| screen-qwen4-35b-6-r1 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-qwen4-35b-6-r1 / direct | coder | 16 | 43341 | 118696 | 118109 | 0 |
| screen-qwen4-35b-6-r1 / best-of-n | planner | 16 | 43027 | 75442 | 71133 | 0 |
| screen-qwen4-35b-6-r1 / best-of-n | coder | 34 | 101114 | 233202 | 230481 | 0 |
| screen-qwen4-35b-6-r2 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-qwen4-35b-6-r2 / direct | coder | 16 | 43341 | 109984 | 109478 | 0 |
| screen-qwen4-35b-6-r2 / best-of-n | planner | 16 | 40197 | 83899 | 79803 | 8000 |
| screen-qwen4-35b-6-r2 / best-of-n | coder | 27 | 81628 | 216000 | 216000 | 0 |
| screen-qwen4-35b-6-r3 / direct | planner | 0 | 0 | 0 | 0 | 0 |
| screen-qwen4-35b-6-r3 / direct | coder | 16 | 43341 | 119567 | 119314 | 0 |
| screen-qwen4-35b-6-r3 / best-of-n | planner | 16 | 43351 | 97133 | 94630 | 0 |
| screen-qwen4-35b-6-r3 / best-of-n | coder | 16 | 49762 | 127754 | 127673 | 0 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| screen-deepseek-v4.1-flash-6-r1 / direct | Anvil | 2/6 |
| screen-deepseek-v4.1-flash-6-r1 / direct | IronKV | 0/6 |
| screen-deepseek-v4.1-flash-6-r1 / direct | NodeReplication | 3/6 |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | Anvil | 2/6 |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | IronKV | 0/6 |
| screen-deepseek-v4.1-flash-6-r1 / best-of-n | NodeReplication | 2/6 |
| screen-deepseek-v4.1-flash-6-r2 / direct | Anvil | 3/6 |
| screen-deepseek-v4.1-flash-6-r2 / direct | IronKV | 0/6 |
| screen-deepseek-v4.1-flash-6-r2 / direct | NodeReplication | 3/6 |
| screen-deepseek-v4.1-flash-6-r2 / best-of-n | Anvil | 2/6 |
| screen-deepseek-v4.1-flash-6-r2 / best-of-n | IronKV | 0/6 |
| screen-deepseek-v4.1-flash-6-r2 / best-of-n | NodeReplication | 4/6 |
| screen-deepseek-v4.1-flash-6-r3 / direct | Anvil | 3/6 |
| screen-deepseek-v4.1-flash-6-r3 / direct | IronKV | 0/6 |
| screen-deepseek-v4.1-flash-6-r3 / direct | NodeReplication | 2/6 |
| screen-deepseek-v4.1-flash-6-r3 / best-of-n | Anvil | 3/6 |
| screen-deepseek-v4.1-flash-6-r3 / best-of-n | IronKV | 1/6 |
| screen-deepseek-v4.1-flash-6-r3 / best-of-n | NodeReplication | 3/6 |
| screen-glm-5.3-flash-6-r1 / direct | Anvil | 2/6 |
| screen-glm-5.3-flash-6-r1 / direct | IronKV | 0/6 |
| screen-glm-5.3-flash-6-r1 / direct | NodeReplication | 3/6 |
| screen-glm-5.3-flash-6-r1 / best-of-n | Anvil | 1/6 |
| screen-glm-5.3-flash-6-r1 / best-of-n | IronKV | 1/6 |
| screen-glm-5.3-flash-6-r1 / best-of-n | NodeReplication | 3/6 |
| screen-glm-5.3-flash-6-r2 / direct | Anvil | 1/6 |
| screen-glm-5.3-flash-6-r2 / direct | IronKV | 1/6 |
| screen-glm-5.3-flash-6-r2 / direct | NodeReplication | 1/6 |
| screen-glm-5.3-flash-6-r2 / best-of-n | Anvil | 3/6 |
| screen-glm-5.3-flash-6-r2 / best-of-n | IronKV | 1/6 |
| screen-glm-5.3-flash-6-r2 / best-of-n | NodeReplication | 2/6 |
| screen-glm-5.3-flash-6-r3 / direct | Anvil | 1/6 |
| screen-glm-5.3-flash-6-r3 / direct | IronKV | 0/6 |
| screen-glm-5.3-flash-6-r3 / direct | NodeReplication | 0/6 |
| screen-glm-5.3-flash-6-r3 / best-of-n | Anvil | 2/6 |
| screen-glm-5.3-flash-6-r3 / best-of-n | IronKV | 1/6 |
| screen-glm-5.3-flash-6-r3 / best-of-n | NodeReplication | 3/6 |
| screen-qwen3-coder-30b-6-r1 / direct | Anvil | 0/6 |
| screen-qwen3-coder-30b-6-r1 / direct | IronKV | 0/6 |
| screen-qwen3-coder-30b-6-r1 / direct | NodeReplication | 0/6 |
| screen-qwen3-coder-30b-6-r1 / best-of-n | Anvil | 1/6 |
| screen-qwen3-coder-30b-6-r1 / best-of-n | IronKV | 0/6 |
| screen-qwen3-coder-30b-6-r1 / best-of-n | NodeReplication | 0/6 |
| screen-qwen3-coder-30b-6-r2 / direct | Anvil | 0/6 |
| screen-qwen3-coder-30b-6-r2 / direct | IronKV | 0/6 |
| screen-qwen3-coder-30b-6-r2 / direct | NodeReplication | 1/6 |
| screen-qwen3-coder-30b-6-r2 / best-of-n | Anvil | 0/6 |
| screen-qwen3-coder-30b-6-r2 / best-of-n | IronKV | 0/6 |
| screen-qwen3-coder-30b-6-r2 / best-of-n | NodeReplication | 1/6 |
| screen-qwen3-coder-30b-6-r3 / direct | Anvil | 0/6 |
| screen-qwen3-coder-30b-6-r3 / direct | IronKV | 0/6 |
| screen-qwen3-coder-30b-6-r3 / direct | NodeReplication | 0/6 |
| screen-qwen3-coder-30b-6-r3 / best-of-n | Anvil | 0/6 |
| screen-qwen3-coder-30b-6-r3 / best-of-n | IronKV | 0/6 |
| screen-qwen3-coder-30b-6-r3 / best-of-n | NodeReplication | 0/6 |
| screen-qwen4-35b-6-r1 / direct | Anvil | 1/6 |
| screen-qwen4-35b-6-r1 / direct | IronKV | 0/6 |
| screen-qwen4-35b-6-r1 / direct | NodeReplication | 1/6 |
| screen-qwen4-35b-6-r1 / best-of-n | Anvil | 1/6 |
| screen-qwen4-35b-6-r1 / best-of-n | IronKV | 0/6 |
| screen-qwen4-35b-6-r1 / best-of-n | NodeReplication | 1/6 |
| screen-qwen4-35b-6-r2 / direct | Anvil | 1/6 |
| screen-qwen4-35b-6-r2 / direct | IronKV | 0/6 |
| screen-qwen4-35b-6-r2 / direct | NodeReplication | 0/6 |
| screen-qwen4-35b-6-r2 / best-of-n | Anvil | 0/6 |
| screen-qwen4-35b-6-r2 / best-of-n | IronKV | 0/6 |
| screen-qwen4-35b-6-r2 / best-of-n | NodeReplication | 0/6 |
| screen-qwen4-35b-6-r3 / direct | Anvil | 0/6 |
| screen-qwen4-35b-6-r3 / direct | IronKV | 0/6 |
| screen-qwen4-35b-6-r3 / direct | NodeReplication | 1/6 |
| screen-qwen4-35b-6-r3 / best-of-n | Anvil | 0/6 |
| screen-qwen4-35b-6-r3 / best-of-n | IronKV | 0/6 |
| screen-qwen4-35b-6-r3 / best-of-n | NodeReplication | 1/6 |

## Failures and coverage

- screen-deepseek-v4.1-flash-6-r1 / direct: `{"context_limit": 2, "invalid_candidate": 5, "solved": 5, "unsolved": 6}`
  Candidate outcomes: `{"compiler_failed": 4, "proof_failed": 18, "unsafe_edit": 2, "verified": 5}`
- screen-deepseek-v4.1-flash-6-r1 / best-of-n: `{"context_limit": 2, "invalid_candidate": 6, "invalid_plan": 1, "model_budget": 3, "solved": 4, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 11, "proof_failed": 22, "syntax_failed": 1, "unsafe_edit": 8, "verified": 4}`
- screen-deepseek-v4.1-flash-6-r2 / direct: `{"context_limit": 2, "invalid_candidate": 3, "solved": 6, "unsolved": 7}`
  Candidate outcomes: `{"compiler_failed": 3, "proof_failed": 18, "syntax_failed": 1, "unsafe_edit": 3, "verified": 6}`
- screen-deepseek-v4.1-flash-6-r2 / best-of-n: `{"context_limit": 2, "invalid_candidate": 4, "model_budget": 2, "solved": 6, "unsolved": 4}`
  Candidate outcomes: `{"compiler_failed": 10, "proof_failed": 24, "unsafe_edit": 8, "verified": 6}`
- screen-deepseek-v4.1-flash-6-r3 / direct: `{"context_limit": 2, "invalid_candidate": 5, "solved": 5, "unsolved": 6}`
  Candidate outcomes: `{"compiler_failed": 4, "proof_failed": 18, "unsafe_edit": 2, "verified": 5}`
- screen-deepseek-v4.1-flash-6-r3 / best-of-n: `{"context_limit": 2, "invalid_candidate": 5, "model_budget": 1, "solved": 7, "unsolved": 3}`
  Candidate outcomes: `{"compiler_failed": 12, "proof_failed": 18, "unsafe_edit": 7, "verified": 7}`
- screen-glm-5.3-flash-6-r1 / direct: `{"context_limit": 2, "invalid_candidate": 4, "solved": 5, "unsolved": 7}`
  Candidate outcomes: `{"compiler_failed": 3, "proof_failed": 18, "unsafe_edit": 4, "verified": 5}`
- screen-glm-5.3-flash-6-r1 / best-of-n: `{"context_limit": 2, "invalid_candidate": 5, "model_budget": 2, "solved": 5, "unsolved": 4}`
  Candidate outcomes: `{"compiler_failed": 16, "proof_failed": 23, "syntax_failed": 3, "unsafe_edit": 8, "verified": 5}`
- screen-glm-5.3-flash-6-r2 / direct: `{"context_limit": 2, "invalid_candidate": 5, "solved": 3, "unsolved": 8}`
  Candidate outcomes: `{"compiler_failed": 5, "proof_failed": 18, "syntax_failed": 1, "unsafe_edit": 2, "verified": 3}`
- screen-glm-5.3-flash-6-r2 / best-of-n: `{"context_limit": 2, "invalid_candidate": 2, "invalid_plan": 1, "model_budget": 5, "solved": 6, "unsolved": 2}`
  Candidate outcomes: `{"compiler_failed": 18, "proof_failed": 23, "syntax_failed": 5, "unsafe_edit": 6, "verified": 6}`
- screen-glm-5.3-flash-6-r3 / direct: `{"context_limit": 2, "invalid_candidate": 4, "solved": 1, "unsolved": 11}`
  Candidate outcomes: `{"compiler_failed": 6, "proof_failed": 20, "unsafe_edit": 3, "verified": 1}`
- screen-glm-5.3-flash-6-r3 / best-of-n: `{"context_limit": 2, "invalid_candidate": 5, "model_budget": 2, "solved": 6, "unsolved": 3}`
  Candidate outcomes: `{"compiler_failed": 13, "proof_failed": 20, "syntax_failed": 3, "unsafe_edit": 8, "verified": 6}`
- screen-qwen3-coder-30b-6-r1 / direct: `{"context_limit": 2, "invalid_candidate": 1, "unsolved": 15}`
  Candidate outcomes: `{"compiler_failed": 10, "proof_failed": 18, "syntax_failed": 2, "unsafe_edit": 3}`
- screen-qwen3-coder-30b-6-r1 / best-of-n: `{"context_limit": 2, "model_budget": 8, "solved": 1, "unsolved": 7}`
  Candidate outcomes: `{"compiler_failed": 30, "proof_failed": 29, "syntax_failed": 6, "unsafe_edit": 14, "verified": 1}`
- screen-qwen3-coder-30b-6-r2 / direct: `{"context_limit": 2, "solved": 1, "unsolved": 15}`
  Candidate outcomes: `{"compiler_failed": 6, "proof_failed": 18, "syntax_failed": 3, "unsafe_edit": 6, "verified": 1}`
- screen-qwen3-coder-30b-6-r2 / best-of-n: `{"context_limit": 2, "model_budget": 8, "solved": 1, "unsolved": 7}`
  Candidate outcomes: `{"compiler_failed": 31, "proof_failed": 26, "syntax_failed": 6, "unsafe_edit": 16, "verified": 1}`
- screen-qwen3-coder-30b-6-r3 / direct: `{"context_limit": 2, "unsolved": 16}`
  Candidate outcomes: `{"compiler_failed": 10, "proof_failed": 20, "syntax_failed": 1, "unsafe_edit": 3}`
- screen-qwen3-coder-30b-6-r3 / best-of-n: `{"context_limit": 2, "model_budget": 8, "unsolved": 8}`
  Candidate outcomes: `{"compiler_failed": 34, "proof_failed": 26, "syntax_failed": 9, "unsafe_edit": 14}`
- screen-qwen4-35b-6-r1 / direct: `{"context_limit": 2, "invalid_candidate": 13, "solved": 2, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 2, "proof_failed": 17, "verified": 2}`
- screen-qwen4-35b-6-r1 / best-of-n: `{"context_limit": 2, "invalid_candidate": 9, "invalid_plan": 5, "solved": 2}`
  Candidate outcomes: `{"compiler_failed": 3, "proof_failed": 19, "syntax_failed": 2, "verified": 2}`
- screen-qwen4-35b-6-r2 / direct: `{"context_limit": 2, "invalid_candidate": 12, "solved": 1, "unsolved": 3}`
  Candidate outcomes: `{"compiler_failed": 3, "proof_failed": 18, "verified": 1}`
- screen-qwen4-35b-6-r2 / best-of-n: `{"context_limit": 2, "inference_error": 1, "invalid_candidate": 9, "invalid_plan": 6}`
  Candidate outcomes: `{"compiler_failed": 1, "proof_failed": 17}`
- screen-qwen4-35b-6-r3 / direct: `{"context_limit": 2, "invalid_candidate": 14, "solved": 1, "unsolved": 1}`
  Candidate outcomes: `{"compiler_failed": 2, "proof_failed": 17, "verified": 1}`
- screen-qwen4-35b-6-r3 / best-of-n: `{"context_limit": 2, "invalid_candidate": 5, "invalid_plan": 10, "solved": 1}`
  Candidate outcomes: `{"compiler_failed": 1, "proof_failed": 17, "verified": 1}`

## Generated candidate validity

Original-input checks are excluded. Logical checks include proof failures, full/helper successes, and verifier timeouts, not compiler/parse/integrity failures. This is pipeline validity, not partial proof credit.

| Method | Unique generated checked | Reached logical verification | Percent | Duplicates |
|---|---:|---:|---:|---:|
| direct | 11 | 6 | 54.5% | 0 |
| best-of-n | 28 | 9 | 32.1% | 3 |
| direct | 13 | 7 | 53.8% | 0 |
| best-of-n | 30 | 13 | 43.3% | 2 |
| direct | 11 | 6 | 54.5% | 0 |
| best-of-n | 26 | 8 | 30.8% | 1 |
| direct | 12 | 6 | 50.0% | 0 |
| best-of-n | 37 | 11 | 29.7% | 0 |
| direct | 11 | 4 | 36.4% | 0 |
| best-of-n | 40 | 12 | 30.0% | 0 |
| direct | 12 | 4 | 33.3% | 0 |
| best-of-n | 32 | 9 | 28.1% | 0 |
| direct | 15 | 1 | 6.7% | 0 |
| best-of-n | 62 | 13 | 21.0% | 10 |
| direct | 16 | 2 | 12.5% | 0 |
| best-of-n | 62 | 10 | 16.1% | 11 |
| direct | 16 | 3 | 18.8% | 0 |
| best-of-n | 65 | 9 | 13.8% | 10 |
| direct | 3 | 2 | 66.7% | 0 |
| best-of-n | 8 | 4 | 50.0% | 0 |
| direct | 4 | 2 | 50.0% | 0 |
| best-of-n | 0 | 0 | 0.0% | 0 |
| direct | 2 | 1 | 50.0% | 0 |
| best-of-n | 1 | 1 | 100.0% | 0 |

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; admission timeouts and provider context rejections reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- screen-deepseek-v4.1-flash-6-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-deepseek-v4.1-flash-6-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-deepseek-v4.1-flash-6-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-glm-5.3-flash-6-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-glm-5.3-flash-6-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-glm-5.3-flash-6-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-qwen3-coder-30b-6-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-qwen3-coder-30b-6-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-qwen3-coder-30b-6-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-qwen4-35b-6-r1: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-qwen4-35b-6-r2: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
- screen-qwen4-35b-6-r3: equal-family, equal-length-tertile development sample; workers=6, inference concurrency=6.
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
| best-of-n | 39 | 51 | 24 | 2 | 3 |
| direct | 18 | 18 | 0 | 1 | 1 |
| best-of-n | 39 | 49 | 23 | 2 | 3 |
| direct | 18 | 18 | 0 | 1 | 1 |
| best-of-n | 37 | 45 | 21 | 2 | 3 |
| direct | 18 | 18 | 0 | 1 | 1 |
| best-of-n | 42 | 58 | 26 | 2 | 3 |
| direct | 18 | 18 | 0 | 1 | 1 |
| best-of-n | 37 | 57 | 22 | 2 | 3 |
| direct | 18 | 18 | 0 | 1 | 1 |
| best-of-n | 38 | 49 | 22 | 2 | 3 |
| direct | 18 | 18 | 0 | 1 | 1 |
| best-of-n | 46 | 80 | 30 | 2 | 3 |
| direct | 18 | 18 | 0 | 1 | 1 |
| best-of-n | 47 | 81 | 31 | 2 | 3 |
| direct | 18 | 18 | 0 | 1 | 1 |
| best-of-n | 48 | 84 | 32 | 2 | 3 |
| direct | 18 | 18 | 0 | 1 | 1 |
| best-of-n | 30 | 34 | 19 | 2 | 3 |
| direct | 18 | 18 | 0 | 1 | 1 |
| best-of-n | 27 | 27 | 18 | 1 | 3 |
| direct | 18 | 18 | 0 | 1 | 1 |
| best-of-n | 16 | 16 | 10 | 1 | 3 |
