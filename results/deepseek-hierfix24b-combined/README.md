# Hierarchical search with root-level helpers and attempt-first decomposition (24 calls)

Two hierarchical arms on `data/dev18`, 3 repeats, with
`configs/deepseek-v4.1-flash-recover-24.json` (DeepSeek V4.1 Flash, 24 calls):

- **`hierarchical`** with one infrastructure fix. Helpers for a target nested in
  an `impl` used to be inserted inside the `impl`, and proof-guard rejected every
  one as not root-level (110 of 111 helper attempts on the three impl-nested
  tasks in `deepseek-guardfix24`). They are now appended after the last root
  item of `verus!`, which passes the unchanged `additions` and `extend-helper`
  checks. The plan prompt notes that root-level helpers cannot use `self`/`Self`.
- **`hierarchical-fallback`**, new. One whole-proof attempt with its repair chain
  (identical to restart-repair's first restart); only if it fails, the planner
  sees the failed proof and its diagnostics and decomposes, after which the
  search is `hierarchical`. Each solve logs `solved_phase`.

Restart-repair is compared from `deepseek-guardfix24`. Its code path is unchanged
by these commits, but its implementation snapshot hash differs.

- **Result:** hierarchical 40/54, hierarchical-fallback 43/54; restart-repair 42/54.
- **Recheck:** all 83 solves pass, in `recheck.jsonl`.
- **Cost:** $0.86 ($0.57 hierarchical, $0.29 hierarchical-fallback; restart-repair was $0.30).

| Method (24 calls) | Anvil /18 | IronKV /18 | Node Repl. /18 | **Total /54** | Calls | Output tokens | Verifier calls | Cost |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| restart-repair (`deepseek-guardfix24`) | 11 | 13 | 18 | **42** | 245 | 0.91M | 198 | $0.30 |
| hierarchical, before (`deepseek-guardfix24`) | 9 | 6 | 15 | 30 | 667 | 1.82M | 311 | $0.58 |
| hierarchical, root-level helpers | 9 | 13 | 18 | **40** | 561 | 1.69M | 376 | $0.57 |
| hierarchical-fallback | 11 | 14 | 18 | **43** | 288 | 0.88M | 226 | $0.29 |

## Paired comparisons

Exact two-sided sign-flip permutation test over tasks (solves out of 3 per task),
and a 95% task-clustered bootstrap interval for the difference in task-runs
(`paired.py`, output in `paired.txt`):

| A vs B | Difference | 95% CI | p | Discordant tasks |
|---|---:|---|---:|---:|
| old hierarchical vs restart-repair | −12 | [−21, −4] | 0.031 | 6 |
| hierarchical vs restart-repair | −2 | [−7, 2] | 0.750 | 3 |
| hierarchical-fallback vs restart-repair | +1 | [−3, 6] | 1.000 | 2 |
| hierarchical vs old hierarchical | +10 | [3, 19] | 0.062 | 5 |
| hierarchical-fallback vs hierarchical | +3 | [0, 8] | 0.500 | 2 |

With 18 tasks the test has little power: "not significant" means the
difference is within noise on this sample, not that the methods are equivalent.

## Reading

1. **The gap was mostly infrastructure.** With helpers at root level,
   hierarchical goes from 30 to 40 and wins both impl5 marshalling lemmas 3/3
   (from 0/3). Its helper outcomes go from 110 guard rejections to 5.
2. **Attempt-first decomposition matches restart-repair at the same cost.**
   35 of hierarchical-fallback's 43 solves came from the first attempt, and 8
   from decomposition. Restart-repair spent its remaining budget on 3 more
   restarts; the fallback spent it on plans and helpers, with equal calls
   (288 vs 245) and cost.
3. **Decomposition reaches an invariant proof restarts never found.** The
   delegation-map `set` (an exec function whose ghost map must be maintained)
   is solved by hierarchical-fallback 2/3 and hierarchical 1/3, and by
   restart-repair 0/3. The solves replace the `arbitrary()` ghost placeholders
   with `old_m.insert(k, v)` and prove three helpers: update-in-place preserves
   the key/value correspondence, sorted insertion preserves it, and the gap
   predicate changes exactly around `k`. These were read by hand.
4. **Restart-repair keeps an edge on loop invariants**: `test_unique` 1/3 vs 0/3
   for both hierarchical arms.

These are exposed development tasks; model pretraining contamination is
unknown. Results are sequential search success, not pass@k.
