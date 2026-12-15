# dev18-methods: seven methods × 18 tasks × 3 repeats (hosted)

First run under the hosted setup. Qwen3-Coder-30B-A3B-Instruct via OpenRouter,
pinned to Amazon Bedrock (quantization `unknown`, seeds not honored), using
`configs/qwen-openrouter.json` unchanged (6 calls, 8 verifier calls, 180 s per
task/method). The frozen sample is `data/dev18`: 6 tasks per family, exposed
development data. The three repeats (`dev18-methods-r1..r3`) use an identical
config; with no provider seeds, each repeat is a fresh sample. This directory
holds the combined report generated from the three raw runs.

## Results

Task-runs solved, out of 6 tasks × 3 repeats = 18 per family and 54 total:

| Method | Anvil | IronKV | Node Repl. | Total /54 | Per repeat | Calls | Generated checked | Reached logical check | Cost |
|---|---:|---:|---:|---:|---|---:|---:|---:|---:|
| best-of-n | 1 | 2 | 2 | **5** | 0, 2, 3 | 272 | 191 | 33 (17%) | $0.193 |
| restart-repair | 0 | 1 | 2 | 3 | 0, 1, 2 | 253 | 208 | 42 (20%) | $0.183 |
| bestfs | 0 | 1 | 2 | 3 | 0, 1, 2 | 278 | 177 | 23 (13%) | $0.167 |
| mcts | 0 | 0 | 3 | 3 | 1, 1, 1 | 272 | 136 | 26 (19%) | $0.164 |
| direct | 0 | 0 | 0 | 0 | 0, 0, 0 | 48 | 44 | 6 (14%) | $0.036 |
| hierarchical | 0 | 0 | 0 | 0 | 0, 0, 0 | 101 | 22 | 1 (5%) | $0.071 |
| template-search (no model) | 0 | 0 | 0 | 0 | 0, 0, 0 | 0 | 72 | 72 | $0 |

Solved tasks (repeats solved out of 3):

| Task | Family | What it proves | Solved by |
|---|---|---|---|
| `unbounded_log::element_outside_set` | Node Repl. | set membership lemma | mcts 3, best-of-n 2, bestfs 2, restart-repair 2; direct 0 |
| `verus_extra::lemma_set_map_insert` | IronKV | set/map insert lemma | best-of-n 2, restart-repair 1 |
| `net_sht_v::sht_marshal_data_injective` | IronKV | marshalling injectivity (one call to an existing lemma) | bestfs 1 |
| `len_is_zero_means_count_for_each_value_is_zero` | Anvil | generic multiset lemma, **not** a temporal proof | best-of-n 1 |

Totals: 14 verified task-runs out of 378, 4 distinct tasks, 1,224 model calls,
**$0.81**, about 4.5–5 minutes end to end per repeat with 4 workers.
Final statuses: 160 unsolved, 111 `model_budget`, 41 `unproved_subgoal`,
36 `context_limit` (the same two Anvil inputs for every model method),
14 solved, 9 `invalid_candidate`, 7 `invalid_hierarchy`.

## Verification

All 14 saved `proof.rs` files were rechecked independently after the run
(`recheck.jsonl`): each passes the AST guard against its original input and full-file
Verus with exit status 0, nonzero obligations and zero errors, and each original
input fails verification. The Anvil and marshalling proofs were also read by
hand: they add real proof steps and change no contract.

## Reading the numbers

- **Repeat variance is large.** The same config solved 1, 5 and 8 task-runs
  across the three repeats. One repeat per method would have been misleading.
- **The search methods are statistically tied** (3–5 of 54). Best-of-n is
  ahead by two task-runs, which is not a reliable difference.
- **Search beats one-shot on `element_outside_set`.** Every search method
  solved it in at least 2 of 3 repeats; `direct` never did.
- **Planner-free restart-repair matched the planner-based tree searches,**
  and reached logical checks most often (20%).
- **Hierarchical and template search solved nothing.** Hierarchical plans
  mostly stalled on unprovable helpers (41) or invalid plans (7).
- **Budgets bind.** `model_budget` (6 calls) ended 111 task-runs, so
  bestfs and mcts get roughly one expansion and one rollout.
