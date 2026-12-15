# dev18-search24: do tree searches improve with room to branch?

Restart-repair, bestfs and mcts were rerun on `data/dev18` (18 tasks, three
repeats) with a 4× larger matched budget, `configs/qwen-openrouter-24.json`,
and compared with the same methods at 6 calls in
[`dev18-methods`](../dev18-methods-combined/README.md). Serving was unchanged:
hosted Qwen3-Coder-30B-A3B via OpenRouter, pinned to Amazon Bedrock, no seeds.

| Limit | 6-call run | 24-call run |
|---|---:|---:|
| Model calls / output tokens | 6 / 12,000 | 24 / 48,000 |
| Verifier calls / wall time | 8 / 180 s | 32 / 600 s |
| Branches / depth / repairs / rollout depth | 3 / 3 / 1 / 1 | 4 / 6 / 5 / 2 |

The structural limits had to grow with the call cap, or restart-repair could not
use the extra calls. So this compares two budget settings, not the call count alone.

## Results

Task-runs solved out of 54 (18 tasks × 3 repeats):

| Method | 6 calls | 24 calls | Anvil / IronKV / Node Repl. at 24 | Per repeat at 24 | Calls at 24 | Reached logical check at 24 | Cost at 24 |
|---|---:|---:|---|---|---:|---:|---:|
| bestfs | 3 | **7** | 2 / 3 / 2 | 1, 3, 3 | 995 | 76 / 624 (12%) | $0.693 |
| restart-repair | 3 | 3 | 0 / 0 / 3 | 1, 1, 1 | 456 | 77 / 331 (23%) | $0.368 |
| mcts | 3 | 1 | 0 / 1 / 0 | 0, 0, 1 | 1,081 | 71 / 460 (15%) | $0.698 |

Per-task solves (repeats out of 3), 6 calls → 24 calls:

| Task | Family | restart-repair | bestfs | mcts |
|---|---|---|---|---|
| `element_outside_set` | Node Repl. | 2 → 3 | 2 → 2 | 3 → **0** |
| `sht_marshal_data_injective` | IronKV | 0 → 0 | 1 → 2 | 0 → 1 |
| `lemma_set_map_insert` | IronKV | 1 → 0 | 0 → 1 | 0 → 0 |
| `len_is_zero_means_count_for_each_value_is_zero` (multiset lemma) | Anvil | 0 → 0 | 0 → 2 | 0 → 0 |

Totals: 11 verified task-runs, the same 4 distinct tasks as at 6 calls, 2,532
model calls, **$1.76**, about 8 minutes end to end per repeat with 4 workers.

## Verification

All 11 saved proofs were rechecked independently (`recheck.jsonl`): each passes the AST guard
against its original and full-file Verus (exit 0, nonzero obligations,
zero errors), and each original input fails.

## Interpretation

- **Best-first search is the only method that improved with budget** (3 → 7). It
  solved more tasks more reliably, but found no new ones: the same four short
  collection lemmas, now including the Anvil multiset lemma twice.
- **Restart-repair stayed flat** (3 → 3) at half bestfs's cost, and barely used
  the larger budget: 456 calls over 54 task-runs, about 8 of 24 allowed. Its repair
  chains stop at duplicate, invalid or rejected candidates, so the extra repairs
  rarely happen. About 33% of its candidates repeated an earlier diagnostic in the same
  task, against 52–53% for bestfs and mcts.
- **MCTS got worse** (3 → 1). At 6 calls its first proposal on
  `element_outside_set` verified immediately in 2 of 3 repeats; at 24 calls the
  first proposal failed every time. MCTS then spent 43% of its calls on planner
  calls at every node and rollout step, and 52% of its candidates repeated an earlier
  diagnostic in the same task.
  The change from 3 to 4 planner branches and planner-heavy rollouts are
  confounded here; three repeats cannot separate them.
- **No method reached a new kind of proof.** Anvil temporal/liveness proofs,
  IronKV delegation maps and Node Replication log-range lemmas remain unsolved,
  and the same two Anvil inputs exceed the context ceiling.
- **Per dollar, small budgets win on this sample.** Best-of-n at 6 calls found 5
  solves for $0.19; bestfs at 24 calls found 7 for $0.69.
