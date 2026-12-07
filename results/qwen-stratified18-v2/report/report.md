# Distributed-systems Verus proof search

**Development results, not a held-out benchmark reproduction.**
All selected tasks remain in the denominator, including unsupported, context-limited, already-verified, timed-out, and inference-error tasks. Only original full-file AST-guarded Verus passes with nonzero obligations count. Helper-only passes do not.
Sequential repair/search success is not independent pass@k. Model pretraining contamination is unknown. Different model profiles are separate role ablations.

| Run / method | Solved / selected | Calls | Output tokens | Verifier calls | Seconds |
|---|---:|---:|---:|---:|---:|
| qwen-stratified18-v2 / direct | 1/18 | 16 | 6416 | 29 | 327.6 |
| qwen-stratified18-v2 / best-of-n | 0/18 | 91 | 44190 | 58 | 1950.8 |
| qwen-stratified18-v2 / restart-repair | 0/18 | 86 | 41544 | 65 | 1742.4 |

## Model roles

| Run | Role | Model ID | GGUF SHA256 | Context |
|---|---|---|---|---:|
| qwen-stratified18-v2 | planner | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |
| qwen-stratified18-v2 | coder | Qwen/Qwen3-Coder-30B-A3B-Instruct | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` | 16384 |

## Per-role model work

| Run / method | Role | Calls | Prompt tokens | Output tokens | Unknown-usage reservations |
|---|---|---:|---:|---:|---:|
| qwen-stratified18-v2 / direct | planner | 0 | 0 | 0 | 0 |
| qwen-stratified18-v2 / direct | coder | 16 | 41393 | 6416 | 0 |
| qwen-stratified18-v2 / best-of-n | planner | 16 | 41427 | 2290 | 0 |
| qwen-stratified18-v2 / best-of-n | coder | 75 | 196744 | 35900 | 6000 |
| qwen-stratified18-v2 / restart-repair | planner | 0 | 0 | 0 | 0 |
| qwen-stratified18-v2 / restart-repair | coder | 86 | 232572 | 35544 | 6000 |

| Run / method | Family | Solved / selected |
|---|---|---:|
| qwen-stratified18-v2 / direct | Anvil | 0/6 |
| qwen-stratified18-v2 / direct | IronKV | 0/6 |
| qwen-stratified18-v2 / direct | NodeReplication | 1/6 |
| qwen-stratified18-v2 / best-of-n | Anvil | 0/6 |
| qwen-stratified18-v2 / best-of-n | IronKV | 0/6 |
| qwen-stratified18-v2 / best-of-n | NodeReplication | 0/6 |
| qwen-stratified18-v2 / restart-repair | Anvil | 0/6 |
| qwen-stratified18-v2 / restart-repair | IronKV | 0/6 |
| qwen-stratified18-v2 / restart-repair | NodeReplication | 0/6 |

## Failures and coverage

- qwen-stratified18-v2 / direct: `{"context_limit": 2, "solved": 1, "unsolved": 15}`
  Candidate outcomes: `{"compiler_failed": 9, "proof_failed": 19, "syntax_failed": 3, "unsafe_edit": 2, "verified": 1}`
- qwen-stratified18-v2 / best-of-n: `{"context_limit": 2, "model_budget": 7, "unsolved": 6, "wall_time": 3}`
  Candidate outcomes: `{"compiler_failed": 32, "proof_failed": 26, "syntax_failed": 11, "unsafe_edit": 12}`
- qwen-stratified18-v2 / restart-repair: `{"context_limit": 2, "unsolved": 13, "wall_time": 3}`
  Candidate outcomes: `{"compiler_failed": 36, "proof_failed": 29, "syntax_failed": 13, "unsafe_edit": 5}`

Task wall-budget exhaustion (`wall_time`) is distinct from a request timeout before the task deadline (`request_timeout`) and other inference failures. Failed generations retain conservative token reservations when usage is unknown; pre-generation admission/template/tokenization timeouts reserve zero generated tokens. No timed-out generation is silently retried.

## Sampling and serving

- qwen-stratified18-v2: equal-family, equal-length-tertile development sample; workers=2, inference concurrency=2.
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
| best-of-n | 47 | 82 | 31 | 2 | 3 |
| restart-repair | 49 | 88 | 31 | 2 | 3 |
