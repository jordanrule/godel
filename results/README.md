# Distributed-systems results

`r1-ds12/` contains the first DeepSeek-R1-Distill-Qwen-7B proof-search pilot.
`r1-ds12-constrained/` contains the explicitly exploratory final-JSON-schema
follow-up. Each uses the same 12 distributed-systems tasks, four neural search
methods, and a separate model-free library control.

The follow-up has shorter wall/request ceilings and a changed decoder.
Compare search methods within each pass, not pooled across passes. The first
pass's original implementation is retained beside its measured artifacts.

## What happened

**Neither pass solved a task: 0/12 for each of the four neural methods and
the independent library-only control.**

| Neural pipeline observation | Initial pass | Constrained follow-up |
|---|---:|---:|
| Model-call attempts | 86 | 107 |
| Proof-source proposals attempted | 35 | 53 |
| Generated source files reaching the guard | 1 | 22 |
| Rejected for Verus syntax | 0 | 14 |
| Rejected for integrity/structure | 1 | 8 |
| New neural candidates reaching Verus/Z3 | **0** | **0** |
| Solved tasks, any method | 0 | 0 |

The first pass mostly failed final JSON/exact-edit protocols. Final-answer
grammars in the follow-up improved transport/serialization, but not Verus
correctness: generated code used invalid syntax or changed immutable
signatures/contracts. This was not a verifier setup failure; synthetic
guarded proofs pass with the same tools. Timeouts were also common under the
short local budgets. The runtime's reported `inference_error` outcomes here
are timed-out requests, not missing model files or a remote API outage.

The independent library control checked 40 generated sources in each pass;
34 failed proof verification and six failed compilation. Five selected inputs
were outside its narrow supported empty-proof surface. No control solve is
shared with a neural method.

All three project families scored 0/4 in every method/pass. One 159,849-character
Anvil task exceeded the 16,384-token model context and remains in every
denominator. Inputs were not truncated, replaced, or selected after outcomes.

These are **pipeline-level results**, not a useful ranking of BestFS versus
MCTS versus the other search algorithms: neither model configuration produced
an accepted neural proof state to search onward from. Counting original-input
checks as model-generated proof attempts would incorrectly overstate progress.
The generated reports' candidate-status totals include those original checks;
the table above explicitly excludes them.

Output-token totals include conservative reserved caps when a timed-out
request's actual token usage is unavailable. They are not entirely observed
token counts; per-role observed usage and reservations are recorded separately.

## Evidence and graphs

- [Initial report](r1-ds12/report/report.md) and [CSV](r1-ds12/report/comparison.csv).
- [Constrained report](r1-ds12-constrained/report/report.md) and
  [CSV](r1-ds12-constrained/report/comparison.csv).
- [Observed iterations/branching](r1-ds12-constrained/report/search-work.svg),
  [model-call solve curves](r1-ds12-constrained/report/solve-calls.svg), and
  [all per-task trajectory diagrams](r1-ds12-constrained/report/traces.md).
- Each run retains raw source, responses/reasoning, checker diagnostics,
  timestamped events, per-task summaries, provenance, and its exact
  implementation snapshot. Unsolved tasks have `first_solve: null`.

The two passes spent 45.24 and 42.39 minutes respectively in recorded task
search (87.63 minutes combined). Setup/download and documentation work are
outside those task timers but remained within the total two-hour authorization.
The owned model server was stopped after measurement.

The root [README](../README.md) is the short summary.
[REPRODUCE.md](../REPRODUCE.md) contains all setup/run instructions.
Superseded historical results and old fine-tuning data/checkpoints were deleted.
