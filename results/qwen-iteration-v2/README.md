# Qwen3-Coder iteration v2: implementation and diagnostic catalog

**Subsequent update:** the [environment restoration](../local-environment-restoration/README.md)
resolved the missing prerequisites and froze the 18-task manifest. The account
below preserves the earlier validation state; no benchmark comparison has run.

**2026-12-07: implementation locally validated; fresh benchmark measurement
blocked.** There are no new task solves, leaderboard scores, or measured serving
speedups in this directory. The earlier **3/24** best observed development
result remains unchanged.

## Historical timeout audit

Read-only inspection of all `inference_error` events in the three larger-budget
search runs found:

| Method | Recorded inference errors | Event elapsed range (seconds) | Configured task deadline |
|---|---:|---:|---:|
| Best-of-N + repair | 1 | 900.0051 | 900 |
| BestFS | 11 | 900.0029-900.0049 | 900 |
| MCTS | 10 | 900.0027-900.0054 | 900 |

All 22 events report `timed out` at the task wall ceiling. These are evidence
of **deadline exhaustion mislabeled as inference failure**, not evidence of
a server outage. They do not establish that serving was optimal or that no
queue contention occurred. Historical raw events/reports are unchanged, and
every affected task remains unsolved.

Representative raw evidence:
[Best-of-N](../qwen-big/best-of-n/best-of-n/7b338c608c423e27/events.jsonl),
[BestFS](../qwen-big/bestfs/bestfs/827a57f3260d5b97/events.jsonl),
[MCTS](../qwen-big/mcts/mcts/827a57f3260d5b97/events.jsonl).

## Anvil failure audit

Across the eight Anvil tasks in the historical larger-budget Best-of-N run,
there were **54 generated candidate files**: 20 proof failures, 18 compiler
failures, eight syntax failures, and eight integrity rejections. These counts
exclude the original-input checks, and are not estimates of proof distance.
No Anvil task was solved.

| Observed problem | Evidence | Implementation response |
|---|---|---|
| Repeated nonexistent `vstd::seq_lib::lemma_filter_push` calls | [Compiler diagnostics](../qwen-big/best-of-n/best-of-n/7055131dad30621b/candidate-2.json) | Retrieve contracts using the target and diagnostics; require exact supplied lemma names/types/preconditions; carry failure feedback across restarts. |
| Untyped numeric witness and missing quantifier triggers | [Type diagnostics](../qwen-big/best-of-n/best-of-n/4678acb6298eb86e/candidate-2.json), [trigger diagnostics](../qwen-big/best-of-n/best-of-n/4678acb6298eb86e/candidate-3.json) | Separate compiler repair from logical repair; add typed-witness and quantified-assertion guidance. |
| Assertions of temporal facts without instantiating the premises or establishing witnesses | [Logical diagnostics](../qwen-big/best-of-n/best-of-n/1e2bca83b2967a11/candidate-2.json) | Add execution/index instantiation and existence-before-choose guidance; diversify proof approaches without a planner. |
| Contract/integrity changes and invalid Verus syntax | [Task summaries](../qwen-big/best-of-n/report/report.md) | Preserve the immutable-original guard; restart after unsafe edits and use syntax-specific repairs only on repairable states. |

These are diagnoses from our own generated attempts and verifier outputs,
not benchmark reference proofs. Context slicing was also hardened proactively:
the old two-hop/size-limited slicer could omit dependencies or cut an oversized
target. The replacement keeps complete transitive lexical dependencies or
fails explicitly. This is not a claim that slicing caused failures on the old
short-input selection.

## Implemented changes

- Shared per-endpoint inference admission; actual per-slot context validation;
  separate wall/request timeout statuses, stage/queue timing, conservative
  unknown-usage reservations, and zero reservations for known pre-generation
  failures. No hidden retries.
- Prompt-prefix caching and completion-order persistence. No model or verifier
  results are shared between task/method attempts.
- `direct`: exactly one coder proposal, no planner/repair. `restart-repair`:
  diverse original-source restarts and syntax/compiler/logical/timeout-specific
  repairs. Both retain configured guidance/contracts and full-file verification.
- Target-focused contract retrieval and systems-proof guidance. The iteration
  config disables example retrieval. Run source snapshots are retained.
- Seeded family/length-tertile sampling without short-file exclusion. Sample
  failures remain in the denominator.

## Local validation and blockers

`python3 -m unittest discover -s tests -v` passed **67 tests**, with **six real
Verus fixtures skipped** (73 discovered); [full output](unittest.log) is retained.
Tests cover local HTTP/template/token
accounting, bounded concurrent admission, per-slot mismatch rejection, timeout
classification/reservations, planner-free call counts, original-source restarts,
failure-specific repairs, guard rejection, dependency overflow, deterministic
length sampling, complete-denominator reports, and durable source snapshots.
These are synthetic/unit checks, not benchmark proof results.

The offline pinned guard build could not resolve the missing local `lynette`
dependency at `verus-proof-synthesis/utils/lynette/source/lynette`. The current
checkout also lacks the GGUF/profile, pinned Verus/Z3, library index, benchmark
checkout, and llama.cpp files. An existing loopback Qwen process responds to
health/slot queries but does not restore the missing files or satisfy provenance.
No weights were downloaded, no dependency repositories were modified, no
benchmark evaluation was launched, and the existing server was left untouched.
The user chose to restore these prerequisites separately.

## Next measurement, not yet executed

[`configs/qwen-iterate.json`](../../configs/qwen-iterate.json) and
[the reproduction recipe](../../REPRODUCE.md#current-qwen3-coder-iteration)
define a bounded **18-task** comparison: six tasks per family, two per
input-length third, seed `20261207`, no size filter. The actual manifest has
**not** been frozen because the pinned input checkout is missing.

Compare `direct`, planner-based `best-of-n`, and `restart-repair` under shared
six-call / 12,000-token / eight-verifier-call / 180-second ceilings with two
workers. Direct generation intentionally uses fewer calls. Setup failures,
oversized context, timeouts, and unsupported tasks remain selected. These are
exposed development data with unknown pretraining contamination, not held-out
results or independent-sampling pass@k.
