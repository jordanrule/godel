# Model screen: four models × three methods × dev18 × 3 repeats

Which economical hosted model should drive proof search? Each model ran the same
three method arms on `data/dev18` (18 tasks, exposed development data) with
matched per-task budgets and three seeded repeats (`--repeat 1..3`):

- `direct` and `best-of-n` at 6 calls (`configs/screen/<model>-6.json`)
- `bestfs` at 24 calls (`configs/screen/<model>-24.json`)

| Model | Profile (pinned endpoint) | $/M in / out | Seeds | Reasoning |
|---|---|---|---|---|
| Qwen3-Coder-30B-A3B (baseline) | `amazon-bedrock`, quantization unknown | 0.15 / 0.60 | no | no |
| Qwen4-35B-A3B | `featherless/bf16` | 0.06 / 0.36 | yes | yes |
| DeepSeek V4.1 Flash (1214) | `deepinfra/fp8` | 0.098 / 0.294 | yes | yes |
| GLM-5.3-Flash | `parasail/fp8` | 0.15 / 0.50 | yes | yes |

The budgets were the same for every model: 8,000 tokens per call, including any reasoning;
48,000 / 192,000 tokens per task; 8 / 32 verifier calls; and 1,800 / 5,400 s.
Profiles request a 4,000-token reasoning budget, but **no provider enforced it**.
Completed calls reasoned for up to 7,764 tokens, and every capped call spent all
8,000 tokens on reasoning. In effect, every model got 8,000 tokens per call,
thinking included, and replies cut off at the cap were rejected as invalid.

## Results

Task-runs solved out of 54 (18 tasks × 3 repeats):

| Model | direct (6) | best-of-n (6) | bestfs (24) | Distinct tasks solved | Calls cut off at cap | Cost, all arms |
|---|---:|---:|---:|---:|---:|---:|
| **DeepSeek V4.1 Flash** | **16** | **17** | **23** | **11** | 18–27% | **$0.67** |
| GLM-5.3-Flash | 9 | **17** | 19 | 10 | 15–25% | $0.99 |
| Qwen4-35B-A3B | 4 | 3 | 4 | 4 | 54–81% | $0.95 |
| Qwen3-Coder-30B (baseline) | 1 | 2 | 6 | 4 | ≤2% | $0.93 |

By family (Anvil / IronKV / Node Replication, out of 18 each):

| Model | direct | best-of-n | bestfs |
|---|---|---|---|
| DeepSeek V4.1 Flash | 8 / 0 / 8 | 7 / 1 / 9 | 8 / 5 / 10 |
| GLM-5.3-Flash | 4 / 1 / 4 | 6 / 3 / 8 | 6 / 3 / 10 |
| Qwen4-35B-A3B | 2 / 0 / 2 | 1 / 0 / 2 | 1 / 0 / 3 |
| Qwen3-Coder-30B | 0 / 0 / 1 | 1 / 0 / 1 | 0 / 4 / 2 |

DeepSeek's 11 distinct tasks (task-runs solved across all its arms):
`element_outside_set` 9, `len_is_zero_means_count_for_each_value_is_zero` 9,
`leads_to_rank_step_one_usize` 9, `rids_match_add_rid` 8, `rids_match_add_none` 7,
`always_p_or_eventually_q` 5, `lemma_set_map_insert` 4,
`LogRangeMatchesQueue_update_change` 2, `log_entry_alive_value_wrap_around` 1,
`sht_marshal_data_injective` 1, `lemma_serialization_is_not_a_prefix_of` 1.

Total cost of the screen: **$3.53** for 3,001 model calls.

## Verification

All 121 saved proofs were rechecked independently (`recheck.jsonl`). Each passes the AST guard
against its original input and full-file Verus with exit status 0, nonzero
obligations and zero errors, and each original input fails. The two Anvil temporal proofs were read by
hand. `always_p_or_eventually_q` is a genuine induction over execution suffixes
using the input's own helper lemma. `leads_to_rank_step_one_usize` is a single
quantified call to a helper already in the input. Both inputs are short (2–4k
characters), so these are real but shallow temporal proofs.

## Reading the numbers

- **The model mattered far more than the search method.** One-shot DeepSeek
  (16/54) beats every Qwen3-Coder search, including bestfs at 24 calls (6/54).
- **Search still adds value on top of a strong model.** For DeepSeek, bestfs
  went from 16 to 23 and found IronKV solves that direct never did (5 vs 0). GLM gains most from
  search: from 9 to 17 to 19.
- **Anvil is no longer untouched.** DeepSeek and GLM solve two short Anvil
  `leads_to`/`always` lemmas. The two long Anvil inputs still exceed the context ceiling.
- **Qwen4's result reflects the 8,000-token cap, not necessarily its
  ability.** 54–81% of its calls ran out of tokens while reasoning, and many
  searches ended on a cut-off plan. A larger per-call cap would be a separate comparison.
- **Cut-off replies end searches early.** A truncated plan yields no actions, and a
  truncated proposal is a dead end, so reasoning models often stop with budget left.
  DeepSeek's bestfs used 365 of a possible 1,296 calls.
- **Speed.** Median call time was about 2 s for Qwen3-Coder, 4–11 s for GLM and
  22–50 s for DeepSeek. GLM is the fast alternative.
- **Contamination risk rises with newer models.** VeruSAGE-Bench and the
  Anvil, IronKV and Node Replication sources are public, and 2026 models may have seen the original proofs.
  These are exposed development results, not evidence of held-out ability.
- Two task-runs ended on a network connection reset (`inference_error`). They stay in the
  denominator.

## Files

- `report-6/` and `report-24/` are the automatic combined reports for each budget.
  Raw runs are `results/screen-<model>-<6|24>-r<1..3>`.
- `summary.json` holds the per-model, per-method numbers above, produced by `analysis.py`
  (`python3 results/screen-combined/analysis.py out.json`).
- `recheck.jsonl` is the independent proof recheck.
