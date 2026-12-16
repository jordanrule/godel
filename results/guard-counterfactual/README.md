# Guard macro fix: offline re-judging of stored candidates

The guard's macro rule matched any identifier followed by `!`, so new `a != b`
and `if !x` expressions were rejected as "new unreviewed attribute or macro".
The fix (commit "Guard: match only real macro invocations") matches only
macro invocations: a name, `!`, then `(`, `[` or `{`. It excludes Rust
keywords, so `if !(x)` and `return !(x)` are not macros. Every other trust
check is unchanged.

This directory re-judges, offline, every stored candidate that the old rule
rejected in the DeepSeek runs. No model calls were made.

- **Non-helper candidates** go through the fixed guard against the immutable
  original, then full-file Verus with a 60 s timeout.
- **Helper candidates** go through the fixed guard only, because their scoped
  checks depend on search state.

To regenerate, run `python3 results/guard-counterfactual/counterfactual.py OUT.jsonl`
from the repository root.

| Runs | Rejected by the old rule | Pass the fixed guard | Verified full-file proofs |
|---|---:|---:|---:|
| deepseek-methods | 117 | 104 | 60 |
| deepseek-recover | 198 | 160 | 50 |
| deepseek-search24 (all arms) | 344 | 276 | 57 |
| deepseek-hier24 (helpers) | 147 | 140 | n/a |
| **Total** | **806** | **680** | **167** |

**93 task-runs** contain a rejected candidate that is a verified full-file proof.
**82 of them are unsolved** in the recorded runs. They cover six tasks:

| Task | Unsolved task-runs with such a candidate |
|---|---:|
| `lemma_serialize_injective` (IronKV marshalling) | 35 |
| `concat_LogRangeNoNodeId_LogRangeMatchesQueue` (never solved before) | 30 |
| `lemma_serialization_is_not_a_prefix_of` | 11 |
| `always_p_or_eventually_q` | 3 |
| `lemma_set_map_insert` | 2 |
| `test_unique` (invariant preservation, never solved before) | 1 |

I read the `concat_LogRangeNoNodeId` and `test_unique` proofs by hand. They are
genuine:

- **`concat_LogRangeNoNodeId`:** a recursive helper with `decreases b - a`.
- **`test_unique`:** loop invariants and a final `assert forall` over
  `seq_is_unique`.

Each was rejected only for containing `!=`.

This is counterfactual. A search that had accepted such a candidate would
have stopped there, and later steps would have differed, so these counts are
not solve rates. The measured comparison is `deepseek-guardfix` (6 calls)
and `deepseek-guardfix24` (24 calls).
