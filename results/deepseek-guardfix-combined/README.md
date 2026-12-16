# Guard macro fix: measured comparison (6 and 24 calls)

These runs repeat [`deepseek-recover`](../deepseek-recover-combined/README.md) (6 calls)
and the 24-call runs ([`deepseek-search24`](../deepseek-search24-combined/README.md)
and [`deepseek-hier24`](../deepseek-hier24-combined/README.md)). Model, tasks,
seeds, configs and features are all the same. The only code change is the
guard fix.

**The fix:** the old guard's macro rule matched any identifier followed by
`!`, so every new `a != b` or `if !x` was rejected as an "unreviewed macro".
The fixed rule matches only real invocations: a name, `!`, then `(`, `[` or
`{`. It ignores Rust keywords, so `if !(x)` is read as negation. Every other
trust check is unchanged. Before running, the 806 stored candidates the old
rule had rejected were re-judged offline; see
[`../guard-counterfactual`](../guard-counterfactual/README.md).

**Runs:**

| Budget | Config | Raw runs | Report | Step ledger |
|---|---|---|---|---|
| 6 calls | `configs/deepseek-v4.1-flash-recover.json` | `deepseek-guardfix-r1..r3` | `report.md` here | `../deepseek-guardfix-steps` |
| 24 calls | `configs/deepseek-v4.1-flash-recover-24.json` | `deepseek-guardfix24-r1..r3` | `../deepseek-guardfix24-combined` | `../deepseek-guardfix24-steps` |

All 151 + 143 solves pass the independent recheck: guard, then full-file Verus
with exit status 0, nonzero obligations and zero errors, and the original
input still fails. The rechecks are in `recheck.jsonl` here and in
`../deepseek-guardfix24-combined/recheck.jsonl`.

## Results

Task-runs solved out of 54 (18 tasks × 3 repeats). "Before" is the same
budget with the old guard.

| Method | 6 calls | Before | 24 calls | Before | Distinct tasks at 24 calls | Cost at 24 calls |
|---|---:|---:|---:|---:|---:|---:|
| **restart-repair** | **35** | 28 | **42** | 30 | **15** | $0.30 |
| mcts | 27 | 22 | 37 | 27 | 13 | $0.42 |
| bestfs | 26 | 20 | 34 | 29 | **15** | $0.52 |
| hierarchical | 16 | 13 | 30 | 24 | 11 | $0.59 |
| best-of-n | 26 | 27 | – | – | – | – |
| direct | 21 | 15 | – | – | – | – |

Totals:

| | 6 calls | 24 calls |
|---|---|---|
| Task-runs solved | **151 of 324** (125 before) | **143 of 216** (110 before) |
| Distinct tasks | **15** (13 before) | **16 of 18** |
| Cost | $1.09 | $1.82 |

At 24 calls, the only tasks never solved are the two long Anvil controller
inputs, which exceed the prompt limit in every arm.

### Guard rejections

At 6 calls, the guard rejected 54 of 597 checked candidates, against 207 of
635 before. Only 20 of those came from the macro rule, against 198. The 20
that remain are real macro invocations, such as `assert_seqs_equal!` and
`matches!`.

### By obligation type

Labels are from `data/dev18-obligations`. Cells are task-runs solved out of
tasks × 3, at 24 calls (6 calls for best-of-n and direct):

| Method | temporal/liveness /12 | invariant preservation /9 | marshalling /9 | collection lemma /21 | arithmetic /3 |
|---|---:|---:|---:|---:|---:|
| restart-repair | **8** | 1 | **9** | **21** | **3** |
| mcts | 6 | 2 | **9** | 20 | 0 |
| bestfs | 5 | **3** | 5 | 20 | 1 |
| hierarchical | 6 | 0 | 3 | 20 | 1 |
| best-of-n (6 calls) | 4 | 0 | 4 | 18 | 0 |
| direct (6 calls) | 3 | 0 | 5 | 13 | 0 |

One temporal task and one invariant task are long Anvil inputs that hit the
context limit in every arm, so at most 11 temporal and 6 invariant task-runs
are reachable.

## Reading

- **The false positive was the largest single obstacle.** Fixing it raised
  every model method except best-of-n by 3–12 task-runs. In the earlier runs,
  correct proofs written with `!=` had been thrown away before the verifier
  saw them.
- **Invariant preservation is no longer zero.**
  - `test_unique` was solved by MCTS, bestfs and restart-repair. The proofs
    add loop invariants over pairs of indices.
  - The delegation map `set` was solved once, by bestfs at 24 calls. The
    proof replaces the benchmark's `arbitrary()` ghost placeholder with
    `self.m@.insert(k, v)` and adds proof blocks for the map and gap
    invariants. Executable code is unchanged, and I read the proof by hand.
  - `concat_LogRangeNoNodeId` is now solved by every method. The usual proof
    is a recursive helper with `decreases b - a`.
- **Restart-repair stays first and cheapest at both budgets.** At 24 calls it
  solves 42 of 54 with 245 calls, against 511–667 for the tree searches.
  Bestfs is the strongest planned search on invariant preservation (3 of a
  reachable 6), and MCTS ties restart-repair on marshalling (9 of 9).
- **Hierarchical gains the most from budget again** (16 → 30), but remains
  last among the searches. 18 of its 54 task-runs still end at the call
  budget.
- **Best-of-n did not move** (27 → 26 at 6 calls). It ended at the call
  budget more often (20 task-runs, against 8). The difference is within
  repeat noise.

## Caveats

- **The guard fix changes what is accepted, so this is a new comparison.**
  Results before and after should be read as a pair, not pooled.
- **These are not held-out results.** dev18 is exposed development data, and
  model contamination is unknown. With 16 of 18 tasks now solved, dev18 is
  close to saturated for these budgets. A larger, newly frozen sample is the
  next step.
- **Per-repeat differences of 1–3 are noise.** The provider does not
  guarantee deterministic sampling.
