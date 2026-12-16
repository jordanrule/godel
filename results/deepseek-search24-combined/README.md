# DeepSeek V4.1 Flash at 24 calls: restart-repair, bestfs, MCTS, hierarchical

This run asks whether planned search overtakes repair once it has room, and
whether hierarchical search can finish when it has the budget to prove helpers
and assemble.

Everything but the budget matches [`deepseek-recover`](../deepseek-recover-combined/README.md):
the same model, tasks (`data/dev18`), seeds and features (`truncation_recovery`,
`hierarchy_replan`). The config is `configs/deepseek-v4.1-flash-recover-24.json`,
with these per-task budgets:

- 24 calls
- 8,000 tokens per call, reasoning included, and 192,000 per task
- 32 verifier calls
- 5,400 s
- branches / depth / repairs / rollout depth of 4 / 6 / 5 / 2

The raw runs are split by method:

- **restart-repair, bestfs and MCTS** are in `deepseek-search24-r1..r3`,
  reported here.
- **Hierarchical** is in [`deepseek-hier24-r1..r3`](../deepseek-hier24-combined).
  It ran on code with one fix, described below.

## Hierarchical was rerun after a bug fix

The hierarchical arm inside `deepseek-search24-r*` is **superseded and must not
be used**. Those directories stay unchanged as raw evidence.

- **The bug:** in that code, if the last retry of a helper was rejected after
  an earlier helper had been proved, the search could return the frozen base
  state and count the new helper as proved without verifying it. This
  happened in 5 task-runs, 2 of them solved.
- **The solves were still genuine full-file proofs**, but this breaks the rule
  that every helper is actually verified.
- **The fix:** it is in `prove_helper`, with a regression test. The arm was
  rerun as `deepseek-hier24`, and the fixed runs show no helper counted as
  proved without a verified candidate.
- **Other methods were unaffected.** The fix changes only `prove_helper`,
  which no other method calls, so the restart-repair, bestfs and MCTS results
  here stand.
- **The 6-call `deepseek-recover` run** never reached the buggy path: every
  `proved_subgoal` there has a verified candidate.

## Results

Scores are task-runs solved out of 54. All 111 + 24 solves passed an
independent recheck: guard, then full-file Verus with exit status 0, nonzero
obligations and zero errors, and confirmation that the original input fails.
The rechecks are in `recheck.jsonl` here and in `../deepseek-hier24-combined/recheck.jsonl`.

| Method | 24 calls | 6 calls (`deepseek-recover`) | Per repeat | Anvil / IronKV / NR | Distinct tasks | Calls | Cost |
|---|---:|---:|---|---|---:|---:|---:|
| **restart-repair** | **30** | 28 | 11, 9, 10 | 11 / 6 / 13 | **11** | 308 | $0.36 |
| bestfs | 29 | 20 | 10, 10, 9 | 9 / 8 / 12 | 10 | 473 | $0.45 |
| mcts | 27 | 22 | 10, 8, 9 | 8 / 6 / 13 | 10 | 500 | $0.44 |
| hierarchical (fixed) | 24 | 13 | 8, 8, 8 | 9 / 6 / 9 | 8 | 728 | $0.56 |

By obligation type (task-runs out of tasks × 3):

| Method | temporal/liveness /12 | invariant preservation /9 | marshalling /9 | collection lemma /21 | arithmetic /3 |
|---|---:|---:|---:|---:|---:|
| restart-repair | **8** | 0 | 3 | 16 | **3** |
| bestfs | 6 | 0 | **5** | **18** | 0 |
| mcts | 5 | 0 | 3 | **18** | 1 |
| hierarchical | 6 | 0 | 3 | 12 | **3** |

Run costs:

- `deepseek-search24`: $1.86. That includes the superseded hierarchical arm
  ($0.61); the three valid arms cost $1.25.
- `deepseek-hier24`: $0.56.

Across the four valid arms, 12 distinct tasks were solved.

## Reading

### Planned search closes most of the gap but does not overtake repair

At 24 calls, bestfs went from 20 to 29 and MCTS from 22 to 27, while
restart-repair went from 28 to 30. Restart-repair is still first, and it is
the cheapest: it used 5.7 calls per task-run, against 8.8 for bestfs and 9.3
for MCTS. It ends a chain when the reply is invalid, so it rarely spends its
whole budget.

Bestfs is now the best method on marshalling (5 of 9) and ties MCTS on
collection lemmas (18 of 21).

### Hierarchical search benefits most from budget

Hierarchical went from 13 to 24, the largest gain of any method. It is the
only method besides restart-repair that solves the arithmetic wrap-around
lemma in 3 of 3 repeats. It does so by proving two helper lemmas, one about
division and one about parity, and assembling them; the proof was read by
hand.

It is also the most expensive at $0.56 and 13.5 calls per task-run. 24 of 54
task-runs still ended at the call budget.

### Helper attempts fail mostly on integrity filters, not on logic

Of the hierarchical helper candidates in `deepseek-hier24`:

- the guard rejected 197 as unsafe edits, 147 of them as "new unreviewed
  attribute or macro";
- 119 repeated an earlier reply;
- 78 replies did not define the requested helper;
- 72 did not compile;
- only 17 compiled but failed to verify.

The guard's macro rule treats `ident !` as a macro. As a result, ordinary
`a != b` and `if !x` expressions in new code are rejected. This false positive
affects every method: about 800 guard rejections across the DeepSeek runs.
It is a correctness issue in the trust check and should be fixed and measured
as its own comparison. See the main README's roadmap.

### Invariant preservation is still never solved

No method solved an invariant-preservation task in any run: the delegation
map `set`, `test_unique`, and the long Anvil invariant, which exceeds the
context limit. The Node Replication `concat_LogRangeNoNodeId` lemma and the
long Anvil liveness proof also remain unsolved.

## Caveats

- **Same-task gains are not held-out results.** dev18 is exposed development
  data, and contamination is unknown.
- **The provider's sampling is not guaranteed to be deterministic** despite
  seeds, so per-repeat differences of 1–2 are noise.
- **The combined `report.md` here still lists the superseded hierarchical
  arm.** Use `../deepseek-hier24-combined/report.md` for hierarchical.
