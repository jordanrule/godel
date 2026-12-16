# DeepSeek V4.1 Flash with truncation recovery and hierarchical replanning

This run is the same experiment as [`deepseek-methods`](../deepseek-methods-combined/README.md),
with the same model, tasks (`data/dev18`), seeds and per-task budgets: 6 calls,
8,000 tokens per call with reasoning included, 48,000 tokens per task,
8 verifier calls and 1,800 s. Only the code changed. The run config is
`configs/deepseek-v4.1-flash-recover.json`, which sets two features:

- **`truncation_recovery`:** a reply cut off at the 8,000-token cap is kept and
  counted, then retried once with reasoning turned off. In a probe, the
  provider honoured only turning reasoning off; a low reasoning effort and a
  1,000-token reasoning budget both still ran to the cap.
- **`hierarchy_replan`:** when hierarchical search gets a rejected helper reply,
  it retries from the frozen base and passes on the rejection reason. A failed
  helper or a failed assembly leads to a new plan that keeps the proved
  helpers frozen.

Connection resets are now retried like outages; this happened twice. The
change in code makes this a new comparison. The model-free template-search
arm was not rerun, because nothing in it changed.

Raw runs are `deepseek-recover-r1`, `-r2` and `-r3`. The report in `report.md`
includes the method × obligation-type tables. The labelled step ledger is in
[`../deepseek-recover-steps`](../deepseek-recover-steps), and `analysis.py`
regenerates `summary.json`.

## Results

Scores are task-runs solved out of 54 (18 tasks × 3 repeats). "Before" is
`deepseek-methods`.

| Method | Solved (before) | Per repeat | Anvil / IronKV / NR | Distinct tasks (before) | Calls | Capped replies | Recovery retries | Cost |
|---|---:|---|---|---:|---:|---:|---:|---:|
| **restart-repair** | **28** (24) | 10, 10, 8 | 11 / 7 / 10 | **11** (10) | 162 | 34 | 33 | $0.20 |
| **best-of-n** | **27** (18) | 10, 9, 8 | 9 / 7 / 11 | **11** (7) | 203 | 34 | 29 | $0.22 |
| mcts | 22 (21) | 7, 8, 7 | 9 / 4 / 9 | 9 (9) | 216 | 32 | 26 | $0.20 |
| bestfs | 20 (16) | 8, 7, 5 | 7 / 4 / 9 | 9 (6) | 212 | 41 | 31 | $0.20 |
| direct | 15 (14) | 4, 6, 5 | 6 / 2 / 7 | 6 (5) | 62 | 14 | 14 | $0.07 |
| hierarchical | 13 (10) | 5, 4, 4 | 7 / 1 / 5 | 6 (5) | 273 | 18 | 16 | $0.25 |

Totals:

- 125 of 324 model-method task-runs were solved, against 103 before.
- 13 distinct tasks were solved, against 11.
- The run cost $1.12 and took about 43 minutes of wall time per repeat.

All 149 retries without reasoning returned a complete reply. The capped
replies that were not retried hit the call budget first.

### By obligation type

Labels are rule-based, from target signatures and contracts only
(`data/dev18-obligations`). Each cell is task-runs solved out of the type's
task-runs (tasks × 3):

| Method | temporal/liveness /12 | invariant preservation /9 | marshalling /9 | collection lemma /21 | arithmetic /3 |
|---|---:|---:|---:|---:|---:|
| restart-repair | **8** (4) | 0 | **4** (4) | 15 (16) | **1** (0) |
| best-of-n | 6 (3) | 0 | **4** (1) | **17** (14) | 0 |
| mcts | 6 (3) | 0 | 2 (2) | 14 (16) | 0 |
| bestfs | 4 (3) | 0 | 2 (0) | 14 (13) | 0 |
| direct | 3 (3) | 0 | 2 (0) | 10 (11) | 0 |
| hierarchical | 4 (3) | 0 | 0 (1) | 9 (6) | 0 |

Before-values are in parentheses where they differ. One temporal task and one
invariant task are the two long Anvil controller inputs. They fail with
`context_limit` in every arm, but stay in the denominators.

## Reading

- **Truncation recovery helps most where truncation hurt most.**
  - **Best-of-n gained most** (18 → 27): it lost the most whole proposals to the cap.
  - **Bestfs gained 4** (16 → 20). Restart-repair gained 4 and is still first.
  - MCTS and direct barely moved.

  Recovery spends extra calls, so the 6-call budget now binds more often.
  `model_budget` endings rose from 24 to 81 task-runs.
- **Two tasks were solved for the first time, both by restart-repair:**
  - `tla_exists_equality` (Anvil, temporal) in 2 of 3 repeats.
  - The Node Replication cyclic-buffer wrap-around lemma (arithmetic) in 1 repeat.

  I read both proofs by hand. The TLA proof shows both entailments and then
  applies the file's own `temp_pred_equality` lemma. The arithmetic proof
  uses scoped `nonlinear_arith` assertions on `i / b` and `i % b`.
- **Hierarchical search now runs out of budget instead of giving up early.**
  - It made 81 plans and 80 rejected-helper retries, and proved 38 helpers,
    against 20 before.
  - 35 of 54 task-runs ended at the call budget. Only 15 reached assembly,
    of which 13 verified.

  The decomposition loop works, but six calls cannot pay for planning, helpers
  and assembly together. The 24-call run tests the larger budget.
- **Still unsolved:**
  - invariant preservation: the delegation map, `test_unique` and the long Anvil invariant;
  - the `concat_LogRangeNoNodeId` lemma;
  - the long Anvil liveness proof.

## Caveats

- **Same-task gains are not held-out results.** dev18 is exposed development
  data, and DeepSeek's pretraining contamination is unknown.
- **The comparison is against a run with different code.** The baseline is
  `deepseek-methods`. The seeds match, but the provider does not guarantee
  deterministic sampling, so per-repeat differences of 1–2 are noise.
- **Recovery retries are real model calls.** They count against the same
  call, token and time budgets.
