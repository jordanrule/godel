# Frozen Qwen3-Coder 18-task comparison

**Completed 2026-12-07.** All 54 scheduled task/method attempts completed and
are recorded. This is exposed development data, not a held-out evaluation,
leaderboard submission, or independent-sampling pass@k.

| Method | Solved / selected | Model calls | Output tokens incl. reservations | Verifier calls | Summed task seconds |
|---|---:|---:|---:|---:|---:|
| Direct, no planner/repair | 1/18 (5.6%) | 16 | 6,416 | 29 | 327.6 |
| Planner-based Best-of-N + repair | 0/18 | 91 | 44,190 | 58 | 1,950.8 |
| Diversified restart + repair | 0/18 | 86 | 41,544 | 65 | 1,742.4 |

Best-of-N's calls comprise 16 planner and 75 coder attempts. Restart-repair
uses only coder calls. Each search method's token total includes 6,000
unknown-usage reserved tokens from deadline-interrupted calls. Summed task
seconds include overlapping work with two workers, not end-to-end elapsed time.
Verifier counts include original-input checks, not only generated candidates.

## Frozen protocol

The selection contains six tasks each from Anvil, IronKV, and Node Replication,
two per family's input-length third, with no short-input filter. All 18 tasks
remain in each denominator, including context failures. AL and AC are one family.
The frozen task-file hash is
`8bf668a83ee196b2fea27a80e732837f39bf4d04c86e8f8930525e1b6b327be5`.

The methods used the same Qwen3-Coder-30B-A3B-Instruct Q4_K_M model, 16,384-token
per-slot context, contract-only retrieval, proof guidance, seed `20261207`,
and ceilings: six total model calls, 12,000 generated tokens, eight verifier
calls, and 180 seconds per task/method. Direct intentionally stops after one
coder attempt. Two workers and at most two admitted inference calls were used.
The config, hashes, schedule, runtime properties, and source snapshot are
preserved in [provenance](provenance.json) and `implementation/`.

The source/config/settings were not tuned during the run, and the selected
inputs were not swapped after failures. Unknown model pretraining contamination
remains possible. Family-balanced selection does not estimate a task-weighted
full-benchmark score.

## Outcome and verification

Direct solved Node Replication's
`NO__spec__unbounded_log__element_outside_set`:
[saved proof](direct/62c3c174006924a5/proof.rs),
[summary](direct/62c3c174006924a5/summary.json), and
[guard/verifier evidence](direct/62c3c174006924a5/candidate-1.json).
It passed the immutable-original guard and unrestricted full-file Verus with
exit status 0, one verified obligation, and zero errors. An independent
post-run recheck of the saved proof reproduced these checks.
The proof uses the pre-existing `max_of_set` trusted declaration unchanged;
it does not introduce a new trusted boundary.

No method solved an Anvil or IronKV task. Best-of-N and restart-repair did
not reproduce direct's sole solve, so these repair policies showed no solve
gain on this sample and seed. One run cannot establish general superiority.

## Failures and coverage

Two large Anvil tasks exceeded the configured 32,000-character dependency-context
ceiling for all methods. Their complete dependency slices required 153,448 and
201,408 characters. They were rejected before model generation, not truncated
or replaced, and remain in every denominator.

| Method | Context limits | Task wall deadlines | Model-call budget exhaustion | Other unsolved | Solved |
|---|---:|---:|---:|---:|---:|
| Direct | 2 | 0 | 0 | 15 | 1 |
| Best-of-N | 2 | 3 | 7 | 6 | 0 |
| Restart-repair | 2 | 3 | 0 | 13 | 0 |

No task was labeled as an inference outage or early request timeout. One
Best-of-N response was nonfinal/truncated and was rejected.

Generated candidate outcomes **excluding original-input checks**:

| Method | Verified | Proof failed | Compiler failed | Syntax failed | Unsafe edit |
|---|---:|---:|---:|---:|---:|
| Direct | 1 | 2 | 8 | 3 | 2 |
| Best-of-N | 0 | 9 | 31 | 11 | 12 |
| Restart-repair | 0 | 12 | 35 | 13 | 5 |

These are unique checked generated source files, not all proposals; duplicate,
invalid-output, and interrupted proposals need not create checked candidates.
The automatic report's candidate totals also include original checks.
Common first compiler errors included mismatched types (21 generated files),
missing inferred triggers (8), and use of outer generic parameters in nested
items (8). Error counts are diagnostics, not proof-distance or partial credit.

## Interpretation and next work

The run prioritizes small representative iteration over full-suite evaluation.
Its selection, implementation, retrieval policy, and budgets differ from the
older 24-short-input experiments. **Do not call 1/18 a controlled regression
from 3/24**, pool the scores, or claim a cache/serving speedup.

The evidence supports improving compilation-valid proof generation and
AST-based context compaction before increasing search budgets: most new
candidates failed before a logical proof check, and two selected tasks could
not reach inference. Preserve the existing guards and denominator throughout.

[Full report](report/report.md), [comparison CSV](report/comparison.csv),
[per-task results](results.jsonl), and [trajectory graphs](report/traces.md).
Raw prompts/responses, candidates, diagnostics, and timestamped events remain
beside each task summary.
