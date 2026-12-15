# Hosted direct arm: qwen-openrouter-direct18-v1

**0/18 solved.** First hosted run: Qwen3-Coder-30B-A3B-Instruct via OpenRouter,
pinned to Amazon Bedrock (quantization reported as `unknown`, seeds not honored),
`direct` method only, on the frozen exposed development sample
`data/ds-qwen-stratified18-v2` with the unchanged `qwen-iterate` limits.
Verus `ddc6611` and Z3 4.12.5 were built in a Linux cloud container; the library
index `data/library-qwen-iterate` was rebuilt there (608 entries).

| Measure | Value |
|---|---|
| Statuses | 14 unsolved, 2 `context_limit` (Anvil character ceiling), 2 `invalid_candidate` (output hit the 2,000-token cap; rejected as truncated) |
| Generated candidates reaching logical verification | 2/14 |
| Model calls / prompt tokens / output tokens | 16 / 41,396 / 9,294 |
| Provider-reported cost | $0.0118 |
| Mean call latency | 5.3 s |
| End-to-end search time (4 workers) | 33 s |

This is a **separate comparison** from the historical locally served runs (different
serving, sampler, hardware and verifier build host). Local control `direct`
solved 1/18 (`element_outside_set`); here that task was a compiler failure.
One unseeded sample per task cannot distinguish the two.

The run's automatic report failed after all tasks completed because the
reporter required a GGUF hash; the reporter was fixed and `report/` was
regenerated from the unchanged raw results with `python3 -m verus_search report`.
The `implementation/` snapshot is the code that produced the raw results.
