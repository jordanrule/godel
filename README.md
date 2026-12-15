# Gödel: Proof search for verified systems engineering

This experiment aims to rank proof-search methods for verifiable systems
engineering using local **Qwen3-Coder** for proof generation, repair, and optional
planning. The model proposes Verus proof code, which is checked by Verus/Z3 on
distributed-systems tasks from the benchmarks tracked by the
[Verus Proof Synthesis leaderboard](https://microsoft.github.io/verus-proof-synthesis/).
The focus is Anvil, IronKV, and Node Replication.

## Preliminary results

**Local proofs now succeed, but there is no reliable search-method ranking yet.**
These exploratory runs use **Qwen3-Coder-30B-A3B-Instruct, Q4_K_M**, for both
planning and coding on an Apple M3 Pro (36 GB). The frozen, exposed development
set contains **24 VeruSAGE-Bench tasks**: eight per project, randomly selected
after filtering inputs to at most 12,000 characters. These are not full-benchmark
or held-out results; each reported solve passed the edit guard and full-file Verus/Z3.

| Method (with retrieval) | 8-call ceiling | 24-call ceiling |
|---|---:|---:|
| Best-of-N + repair | 2/24 (8.3%) | 3/24 (12.5%) |
| Best-First Search | 2/24 (8.3%) | 2/24 (8.3%) |
| MCTS | 2/24 (8.3%) | 3/24 (12.5%) |
| Hierarchical lemma extraction | 0/24 | 0/24 |

Two additional baselines: **one proof attempt with a preceding planner call**
solved **1/24 (4.2%)**; **8-call Best-of-N without retrieval** solved
**2/24 (8.3%)**. The first is not an unassisted, vanilla Qwen baseline.

![Preliminary Qwen3-Coder solve rates on 24 development tasks](results/qwen-preliminary.svg)

**What we learned:**
- **More search has limited gains here.** All three 8-call searches solved the
  same two IronKV tasks. At the larger budget, Best-of-N and MCTS also solved
  Node Replication's `seq_to_set_equal_rec`; no run solved an Anvil task.
- **Retrieval has no demonstrated aggregate benefit yet.** Removing the cheat
  sheet, lemma contracts, and proof examples changed which tasks Best-of-N
  solved, but not its total. Example retrieval excludes matching function names
  and normalized postconditions; this is not a guarantee against semantic
  overlap between vstd and benchmark proofs.
- **Decomposition is currently a bottleneck, not a win.** The 8-call hierarchical
  run stopped on 21 unproved subgoals and three invalid decompositions.
- **Task deadlines were mislabeled as inference failures.** All 22 recorded
  inference errors across larger-budget Best-of-N, BestFS, and MCTS occurred
  at the 900-second task deadline. They remain unsolved, but are not evidence
  of a serving outage. The [diagnostic catalog](results/qwen-iteration-v2/README.md)
  records the audit without rewriting historical artifacts.

**Comparison limits:** one run per setting and only 24 development tasks cannot
establish statistical superiority. The larger setting changes branches,
repairs, output lengths, and wall-time ceilings as well as calls. Serving also
changed from one worker/slot to four during this experiment, so these runs are
not a controlled speedup measurement. Inspect the
[8-call run artifacts](results/qwen/),
[larger-budget artifacts](results/qwen-big/), and
[single-attempt artifacts](results/qwen-oneshot/); each includes provenance,
per-task results, and reports with search-work and trajectory graphs.

### Representative 18-task comparison

**The frozen 18-task comparison completed.** Direct generation solved one task;
neither search method solved a task under these ceilings.

| Method | Solved / selected | Model calls | Summed task time |
|---|---:|---:|---:|
| Direct (no planner or repair) | 1/18 (5.6%) | 16 | 5.5 min |
| Planner-based Best-of-N + repair | 0/18 | 91 | 32.5 min |
| Diversified restart + repair | 0/18 | 86 | 29.0 min |

The sole solve was Node Replication's `element_outside_set`; its saved proof
was independently rechecked against the original guard and full-file Verus.
Both large Anvil inputs exceeded the 32,000-character dependency-context ceiling
for every method and remain in each denominator. Best-of-N and restart-repair
each hit three task deadlines; neither recorded an inference outage.
Most generated failures were compiler/syntax/integrity errors rather than
failed logical obligations. More repair calls did not produce more solves here.

This is one exposed development run, not evidence that direct generation is
generally superior. The selection, code, retrieval policy, and ceilings differ
from the earlier 24-task runs, so **1/18 is not a controlled regression from
3/24**. See the [run catalog](results/qwen-stratified18-v2/README.md) and
[complete report](results/qwen-stratified18-v2/report/report.md).

The frozen sample uses **18 development tasks**: six per family, two from
each family's short/middle/long input-length thirds, without a size filter.
It is a practical coverage sample, not a held-out set or a task-weighted estimate
of the full benchmark. The [configuration](configs/qwen-iterate.json) caps each
task/method at six total model calls, 12,000 generated tokens, eight verifier
calls, and 180 seconds, with two workers. Summed task times above include
overlapping work, not end-to-end elapsed time.

## Improvement ladder and template search

**Canonical run: the planned "What's next" components are implemented, and none
improved solves on the frozen 18-task sample.** The cumulative ladder
(`configs/qwen-improvements.json`) adds one component per arm with the same
model, selection, verifier, and per-task ceilings. Results are in
[`results/qwen-improvements18-v5`](results/qwen-improvements18-v5/report.md).

| Arm (cumulative) | direct | restart-repair | Logical-check / unique generated (restart-repair) |
|---|---:|---:|---:|
| control | 1/18 | 0/18 | 13/58 |
| + compiler-specific repair guidance | 1/18 | 0/18 | 15/67 |
| + AST declaration context (contracts, no bodies) | 0/18 | 0/18 | 6/50 |
| + typed retrieval and solver guidance | 0/18 | 0/18 | 5/50 |
| + adaptive restarts | 0/18 | 0/18 | 6/49 |

The only solve, Node Replication's `element_outside_set`, came from direct
generation in the control and compiler arms. The new model-free
**template search** (vstd broadcast-hint enumeration for empty proof bodies)
solved [0/18](results/qwen-template18-v1/report/report.md) with no model calls.
Each run is one development sample with one seed; 0-1 solves cannot rank the
components. Per-arm reports retain candidate outcomes, per-family solves, model
and verifier work, and time.

**Observed effects:** compiler guidance reached more logical checks in
restart-repair but no more solves. AST/typed context and adaptive restarts cut
model work, but did not turn that into proofs, and direct's one solve was lost.
Two Anvil inputs still need 127,000 and 171,000 characters after compaction, so
they remain `context_limit`. After an earlier AST-ambiguity fix (same-named
impl methods now resolve to the exact target), the remaining AST failures are
parse errors in unparseable repair candidates. An earlier run, `qwen-improvements18-v4`,
exposed that ambiguity bug; it is retained as a run with the older code.

## What's next

**The model rarely produces proofs that reach logical verification, and context
changes did not help; improve proposal quality and recoverable failures first.**

- [ ] **Recover from unparseable candidates.** Fall back to the parent's context
  instead of failing AST extraction on invalid repairs, which currently turn
  four restart-repair tasks into `context_limit`; count and report them separately.
- [ ] **Shrink the two huge Anvil contexts.** Prune by module/trait reachability
  from the target's contract, not whole-file identifier closure; fail explicitly
  if required definitions still exceed the ceiling.
- [ ] **Teach the model the failing syntax.** The dominant errors are
  mismatched types, `expected identifier`, and outer-generic capture. Add targeted
  few-shot syntax checks from synthetic fixtures (never benchmark proofs) and
  measure the compiler-failure rate per call before judging solves.
- [ ] **Use `--expand-errors` for localized failures.** This Verus lacks
  counterexample output, so counterexample-guided invariant synthesis is blocked;
  per-subexpression failure locations are the available signal. Treat them as
  diagnostics, not proof distance.
- [ ] **Test search where direct succeeds and fails.** Investigate why
  restart-repair never reproduces direct's `element_outside_set` solve; try
  Best-First or MCTS arms on the same sample under identical ceilings.
- [ ] **Add richer templates.** Extend template search to `reveal`, extensional
  assertions, and `by(nonlinear_arith)` hints, reported as its own model-free arm.
- [ ] **Move beyond one seed.** Re-run with several seeds on a new development
  sample (not held-out) before claiming any component effect.

These are proposed, not demonstrated. [Setup and run instructions](REPRODUCE.md).

## Hosted iteration

A hosted OpenRouter backend for the same Qwen3-Coder-30B-A3B model (pinned to
one provider, no fallbacks or prompt transforms) is available for faster,
low-cost iteration; see [REPRODUCE.md](REPRODUCE.md#hosted-iteration-openrouter).
Hosted runs form a separate comparison and are never pooled with the local
llama.cpp results above. No hosted benchmark run has been reported yet.

## Search methods

We compare the following methods under matched resource ceilings. Each searches
for proofs of existing contracts, rather than changing the executable code or
weakening its specification.
Rows marked **proposed** are not yet implemented; some augment existing search methods rather than replace them.

| Method | How it searches | Relevance to distributed and low-level systems | Main trade-off |
|---|---|---|---|
| **Direct Qwen baseline** | One coder proposal with the shared configured context; no planner or repair. | Separates initial proof generation from gains due to search. | Not a raw, unassisted model baseline when guidance/retrieval is enabled. |
| **Diversified restart + repair** | Uses distinct proof-approach prompts without a planner, restarting from the original and repairing according to failure class. | Targets quantifiers, collection facts, and state invariants without spending calls on repeated planning. | Fixed approaches may miss a useful decomposition; sequential adaptive search, not independent samples. |
| **Best-First Search** | Prioritizes promising candidate proof edits using model priors and verifier feedback. | Can build loop invariants, sequence bounds, or protocol-state arguments incrementally, pursuing the most promising partial proof first. | Efficient when feedback is informative, but can overexploit a plausible dead end; fewer verifier errors need not mean a proof is closer. |
| **Monte Carlo Tree Search (MCTS)** | Balances exploring alternative edits with revisiting promising branches, using bounded rollouts and backpropagated feedback. | Suits coupled obligations where an early invariant or case split only becomes useful after several subsequent proof steps, such as preserving a replicated-state invariant. | Exploration consumes model and verifier calls; sparse success signals and SMT variability make rewards difficult to calibrate. The current implementation uses heuristic rewards, not a trained value model. |
| **Best-of-N + repair** | Tries multiple whole-file proof candidates, repairing each with compiler and verifier diagnostics. | A direct baseline for localized obligations such as arithmetic safety, buffer bounds, or preservation of a function's state invariant. | Simple and parallelizable in principle, but repeated local repairs can stall when several invariants must change together. |
| **Hierarchical subgoal/lemma extraction** | Decomposes a proof into helper lemmas, checks them separately, then integrates them into a full-file proof. | Matches compositional systems reasoning: prove facts about ownership, state transitions, or data structures before using them in a larger protocol argument. | A poor decomposition creates unprovable or irrelevant lemmas; helpers must still discharge the original end-to-end obligation. |
| **Typed-library search (model-free control)** | Searches compatible existing lemma contracts without LLM generation. | Measures how often obligations reduce to known sequence, set, map, or arithmetic facts rather than new systems reasoning. | Cheap and reproducible, but cannot invent missing invariants or domain-specific abstractions. |
| **Retrieval-augmented search** | Supplies relevant lemma contracts and verified usage examples to guide a search policy. | Reuses recurring ownership, collection, and protocol patterns. | Compare retrieval on/off under the same policy; exclude benchmark reference proofs and disclose corpus overlap. |
| **Counterexample-guided invariant synthesis (proposed)** | Uses available failed-obligation models to refine candidate loop or transition invariants. | Targets missing state relationships instead of relying on blind repair. | Requires usable verifier model feedback; an SMT countermodel may describe an underspecified proof state rather than a reachable program bug. |
| **Invariant templates and bounded enumeration** (`template-search`) | Enumerates vstd broadcast-hint templates in empty proof bodies, checked with Verus; no model calls. Richer templates are proposed. | Provides a non-neural baseline for bounds, conservation, disjointness, and monotonicity obligations. | Template coverage limits generality, and combinations can grow rapidly. |

## Status

**Work in progress.** The preliminary results above demonstrate local proof
synthesis, not a leaderboard result or an established ranking of search methods.

[Setup and reproduction instructions](REPRODUCE.md).
