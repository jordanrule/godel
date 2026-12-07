# Gödel: Proof search for verified systems engineering

This experiment aims to rank proof-search methods for verifiable systems
engineering using local **Qwen3-Coder** for proof generation, repair, and optional
planning. The model proposes Verus proof code, which is checked by Verus/Z3 on distributed-systems tasks
from the benchmarks tracked by the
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

## Current iteration: faster sampled development

The next comparison is **implemented but not measured**. Local validation is
cataloged in [results/qwen-iteration-v2/](results/qwen-iteration-v2/README.md);
fresh benchmark runs are blocked until the local GGUF, pinned verifier, guard
dependencies, and library index are restored. No new proof scores or measured
speedups are claimed.

- **Search:** `direct` makes exactly one coder call, with no planner or repair.
  `restart-repair` restarts from the original with diverse proof approaches and
  distinguishes syntax, compiler, logical, and SMT-timeout repairs. Both use
  the same configured guidance/contracts and unchanged full-file guard.
- **Systems reasoning:** prompts emphasize exact lemma contracts, quantifier
  instantiation, justified witnesses, collection equality, and invariant
  preservation. Context slicing follows transitive lexical dependencies and
  fails explicitly if required items cannot fit; it never cuts a target body.
  The new configuration retrieves pinned vstd contracts, not proof examples.
- **Iteration cost:** inference admission is bounded per endpoint, per-slot
  context is checked, and prompt-prefix caching is enabled. Queue/request
  timings and failure stages are recorded; completed tasks are persisted
  without waiting for earlier slow tasks. These changes are not yet a
  measured throughput improvement.

The bounded recipe uses **18 development tasks**: six per family, two from
each family's short/middle/long input-length thirds, without a size filter.
The actual selection manifest has not yet been created. This is a practical
coverage sample, not a held-out set or a task-weighted estimate of the full
benchmark. All selected tasks, including context failures, remain counted.
[The iteration configuration](configs/qwen-iterate.json) caps each task/method
at six total model calls, 12,000 generated tokens, eight verifier calls, and
180 seconds, with two workers. See [the run recipe](REPRODUCE.md#current-qwen3-coder-iteration)
before launching anything.

## Search methods

We compare the following methods under matched resource ceilings. Each searches
for proofs of existing contracts, rather than changing the executable code or
weakening its specification.
Rows marked **proposed** are additional comparisons, not implemented
experimental arms; some augment existing search methods rather than replace them.

| Method | How it searches | Relevance to distributed and low-level systems | Main trade-off |
|---|---|---|---|
| **Direct Qwen baseline** | One coder proposal with the shared configured context; no planner or repair. | Separates initial proof generation from gains due to search. | Not a raw, unassisted model baseline when guidance/retrieval is enabled. Implemented; not yet measured. |
| **Diversified restart + repair** | Uses distinct proof-approach prompts without a planner, restarting from the original and repairing according to failure class. | Targets quantifiers, collection facts, and state invariants without spending calls on repeated planning. | Fixed approaches may miss a useful decomposition; sequential adaptive search, not independent samples. Implemented; not yet measured. |
| **Best-First Search** | Prioritizes promising candidate proof edits using model priors and verifier feedback. | Can build loop invariants, sequence bounds, or protocol-state arguments incrementally, pursuing the most promising partial proof first. | Efficient when feedback is informative, but can overexploit a plausible dead end; fewer verifier errors need not mean a proof is closer. |
| **Monte Carlo Tree Search (MCTS)** | Balances exploring alternative edits with revisiting promising branches, using bounded rollouts and backpropagated feedback. | Suits coupled obligations where an early invariant or case split only becomes useful after several subsequent proof steps, such as preserving a replicated-state invariant. | Exploration consumes model and verifier calls; sparse success signals and SMT variability make rewards difficult to calibrate. The current implementation uses heuristic rewards, not a trained value model. |
| **Best-of-N + repair** | Tries multiple whole-file proof candidates, repairing each with compiler and verifier diagnostics. | A direct baseline for localized obligations such as arithmetic safety, buffer bounds, or preservation of a function's state invariant. | Simple and parallelizable in principle, but repeated local repairs can stall when several invariants must change together. |
| **Hierarchical subgoal/lemma extraction** | Decomposes a proof into helper lemmas, checks them separately, then integrates them into a full-file proof. | Matches compositional systems reasoning: prove facts about ownership, state transitions, or data structures before using them in a larger protocol argument. | A poor decomposition creates unprovable or irrelevant lemmas; helpers must still discharge the original end-to-end obligation. |
| **Typed-library search (model-free control)** | Searches compatible existing lemma contracts without LLM generation. | Measures how often obligations reduce to known sequence, set, map, or arithmetic facts rather than new systems reasoning. | Cheap and reproducible, but cannot invent missing invariants or domain-specific abstractions. |
| **Retrieval-augmented search** | Supplies relevant lemma contracts and verified usage examples to guide a search policy. | Reuses recurring ownership, collection, and protocol patterns. | Compare retrieval on/off under the same policy; exclude benchmark reference proofs and disclose corpus overlap. |
| **Counterexample-guided invariant synthesis (proposed)** | Uses available failed-obligation models to refine candidate loop or transition invariants. | Targets missing state relationships instead of relying on blind repair. | Requires usable verifier model feedback; an SMT countermodel may describe an underspecified proof state rather than a reachable program bug. |
| **Invariant templates and bounded enumeration (proposed)** | Instantiates structured invariant patterns, then checks them with Verus. | Provides a non-neural baseline for bounds, conservation, disjointness, and monotonicity obligations. | Template coverage limits generality, and combinations can grow rapidly. |

## Context and approach

[AutoVerus](https://arxiv.org/abs/2409.13082) explores proof generation,
refinement, and repair for Verus;
[VeruSAGE](https://github.com/microsoft/verus-proof-synthesis/tree/main/verusage)
extends agentic proof synthesis to larger systems projects.
[LeanDojo/ReProver](https://github.com/lean-dojo/ReProver) studies
retrieval-augmented theorem proving in Lean, while
[DeepSeek-Prover-V1.5](https://arxiv.org/abs/2408.08152) combines proof-assistant
feedback with reinforcement learning and MCTS.

This project's distinguishing focus is a **local, inference-only comparison
of search strategies for distributed-systems Verus proofs**, rather than a new
trained prover. It holds the model and verification environment fixed, measures
search trajectories and costs, and includes a model-free library-search control.
Unlike interactive Lean tactic search, its search states are candidate Verus
source files checked by an SMT-backed verifier.

## Status

**Work in progress.** The preliminary results above demonstrate local proof
synthesis, not a leaderboard result or an established ranking of search methods.

[Setup and reproduction instructions](REPRODUCE.md).
