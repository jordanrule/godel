# DeepSeek V4.1 Flash: seven methods × dev18 × 3 repeats

This run is the follow-up to the [model screen](../screen-combined/README.md). The
screen's winner, DeepSeek V4.1 Flash (`deepinfra/fp8`, profile
`configs/profiles/deepseek-v4.1-flash-1214-deepinfra.json`), drove all seven
search methods on `data/dev18` (18 tasks, exposed development data). Each
method ran three seeded repeats (`--repeat 1..3`) under
`configs/deepseek-v4.1-flash.json`.

Every method got the same per-task budget:

- 6 model calls, with planner and coder calls counted together
- 8,000 tokens per call, reasoning included
- 48,000 tokens per task
- 8 verifier calls
- 1,800 s

Raw runs are in `deepseek-methods-r1`, `-r2` and `-r3`, and the combined report
is in `report.md`. `analysis.py` regenerates `summary.json` and the tables below
from the raw events.

## Results

Task-runs solved out of 54 (18 tasks × 3 repeats):

| Method | Solved | Per repeat | Anvil / IronKV / NR (of 18 each) | Distinct tasks | Calls | Calls cut off at cap | Logical checks / checked | Cost |
|---|---:|---|---|---:|---:|---:|---|---:|
| **restart-repair** | **24** | 8, 8, 8 | 7 / 7 / 10 | **10** | 121 | 28 | 32 / 91 | $0.16 |
| mcts | 21 | 6, 8, 7 | 6 / 4 / 11 | 9 | 199 | 45 | 29 / 79 | $0.21 |
| best-of-n | 18 | 6, 6, 6 | 6 / 4 / 8 | 7 | 191 | 49 | 30 / 91 | $0.23 |
| bestfs | 16 | 5, 5, 6 | 6 / 2 / 8 | 6 | 195 | 48 | 24 / 85 | $0.21 |
| direct | 14 | 4, 5, 5 | 6 / 0 / 8 | 5 | 48 | 15 | 19 / 33 | $0.07 |
| hierarchical | 10 | 4, 3, 3 | 3 / 2 / 5 | 5 | 128 | 10 | 36 / 59 | $0.13 |
| template-search | 0 | 0, 0, 0 | 0 / 0 / 0 | 0 | 0 | 0 | 72 / 72 | $0 |

In total, 103 of 378 task-runs were solved, covering 11 distinct tasks. The run
made 882 model calls, cost $1.00, and took about 27 minutes of wall time per
repeat.

Checks on the solves:

- An independent recheck of all 103 solves passed (`recheck.jsonl`). Each
  recheck ran the guard against the immutable original, then full-file Verus
  with nonzero obligations, zero errors and exit status 0, and confirmed that
  the original input fails.
- "Logical checks" counts generated candidates that reached Verus's proof
  stage: proof failed, verified or timed out. The remainder were rejected by
  the guard, failed to parse or type-check, or were duplicates of earlier
  candidates.

Failures stay in the denominator:

- **context_limit (6 per method):** two long Anvil controller tasks exceed the
  config's prompt limit. They fail this way in every arm.
- **inference_error (3 in total):** these were connection resets.

Which methods solved each task (out of 3 repeats):

| Task | direct | restart | best-of-n | bestfs | mcts | hier. |
|---|---|---|---|---|---|---|
| AL `leads_to_rank_step_one_usize` | 3 | 3 | 3 | 3 | 3 | 3 |
| AL `len_is_zero_means_count_for_each_value_is_zero` | 3 | 3 | 3 | 3 | 3 | – |
| AL `always_p_or_eventually_q` | – | 1 | – | – | – | – |
| IR `verus_extra::lemma_set_map_insert` | – | 3 | 3 | 2 | 2 | 1 |
| IR `net_sht_v::sht_marshal_data_injective` | – | 3 | – | – | – | 1 |
| IR `marshal_v::lemma_serialize_injective` | – | – | 1 | – | 1 | – |
| IR `marshal_v::lemma_serialization_is_not_a_prefix_of` | – | 1 | – | – | 1 | – |
| NO `rids_match_add_none` | 2 | 3 | 2 | 2 | 3 | 3 |
| NO `rids_match_add_rid` | 3 | 2 | 3 | 3 | 3 | 2 |
| NO `element_outside_set` | 3 | 3 | 3 | 3 | 3 | – |
| NO `LogRangeMatchesQueue_update_change` | – | 2 | – | – | 2 | – |

Seven tasks were never solved by any method or repeat:

- AC `helper_invariants`
- AC `liveness`
- AL `tla_exists_equality`
- IR `delegation_map_v::set`
- IR `seq_is_unique::test_unique`
- NO `cyclicbuffer` wrap-around
- NO `concat_LogRangeNoNodeId`

## Reading

### Against Qwen3-Coder

On the same tasks with Qwen3-Coder-30B, run `dev18-methods` solved 14 of 378
task-runs and 4 distinct tasks. DeepSeek solved 103 of 378 and 11 distinct
tasks, roughly 7× as many, at about the same cost ($1.00 vs $0.81).

The two runs did not use matched budgets:

- Qwen3-Coder ran with 2,000 tokens per call; DeepSeek ran with 8,000 tokens per
  call, reasoning included.
- The matched model comparison is the screen. On the direct, best-of-n and
  bestfs arms, the screen gave the same ordering.

### What the method ranking shows

With a stronger model, repair beats sampling:

- **Restart-repair went from 3 solves to the top at 24**, using the fewest calls
  of any model-driven search: 121, about 2.2 per task-run. A solve usually came
  from one repair of the verifier's actual error. Restart-repair was the only
  method that reliably solved `sht_marshal_data_injective`, and the only one
  to solve `always_p_or_eventually_q` once.
- MCTS came second. On Node Replication it was the most consistent method,
  including the queue-update lemma, which only MCTS and restart-repair solved.
- With Qwen3-Coder, sampling and frontier search (best-of-n, bestfs) beat
  repair. That advantage was mostly compensation for weak single proposals.

### Truncation

About a quarter of planned-search calls hit the 8,000-token cap, mostly while
reasoning:

- best-of-n: 49 of 191 calls
- bestfs: 48 of 195
- mcts: 45 of 199

A capped plan ends the search (status `model_budget` / `invalid_candidate`), so
these methods are under-measured at this cap. Restart-repair and hierarchical
issue fewer long planning calls and lose less to truncation.

### Hierarchical and template-search

**Hierarchical** proves helpers before the main proof. It had the highest
logical-check rate (36 of 59), but 36 task-runs ended as `unproved_subgoal`:
the decomposition is sound but the six-call budget rarely covers both helpers
and final assembly.

**Template-search** is model-free and remains at 0.

### Comparing the direct and best-of-n arms with the screen

The direct and best-of-n arms here used the same config and seeds as the
screen. Direct scored 14 against the screen's 16, and best-of-n scored 18
against 17. These differences are within repeat noise. The provider does not
guarantee deterministic sampling.

## Caveats

- **The reasoning budget is not enforced.** The profile requests a
  4,000-token reasoning budget, but the provider did not enforce it. The
  effective limit is 8,000 tokens per call, reasoning included.
- **Development data.** dev18 is exposed development data, and DeepSeek's
  pretraining contamination is unknown. These are not held-out results.
- **Repeats are not independent samples.** The three repeats are seeded
  reruns, so the per-repeat counts are not independent-sampling pass@k.
- **Model is not a compatibility key.** The reporter checks compatibility on
  selection, verifier, code and limits, but not on the model.
