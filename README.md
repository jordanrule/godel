# Gödel: Proof search for verified systems engineering

This experiment aims to rank proof-search methods for verifiable systems
engineering using local **DeepSeek-R1 distills**. Models propose intermediate
Verus proof code, which is checked by Verus/Z3 on distributed-systems tasks
from the benchmarks tracked by the
[Verus Proof Synthesis leaderboard](https://microsoft.github.io/verus-proof-synthesis/).
The focus is Anvil, IronKV, and Node Replication.

## Search methods

We compare the following methods under matched resource ceilings. Each searches
for proofs of existing contracts, rather than changing the executable code or
weakening its specification.
Rows marked **proposed** are additional comparisons, not implemented
experimental arms; some augment existing search methods rather than replace them.

| Method | How it searches | Relevance to distributed and low-level systems | Main trade-off |
|---|---|---|---|
| **Best-First Search** | Prioritizes promising candidate proof edits using model priors and verifier feedback. | Can build loop invariants, sequence bounds, or protocol-state arguments incrementally, pursuing the most promising partial proof first. | Efficient when feedback is informative, but can overexploit a plausible dead end; fewer verifier errors need not mean a proof is closer. |
| **Monte Carlo Tree Search (MCTS)** | Balances exploring alternative edits with revisiting promising branches, using bounded rollouts and backpropagated feedback. | Suits coupled obligations where an early invariant or case split only becomes useful after several subsequent proof steps, such as preserving a replicated-state invariant. | Exploration consumes model and verifier calls; sparse success signals and SMT variability make rewards difficult to calibrate. The current implementation uses heuristic rewards, not a trained value model. |
| **Best-of-N + repair** | Tries multiple whole-file proof candidates, repairing each with compiler and verifier diagnostics. | A direct baseline for localized obligations such as arithmetic safety, buffer bounds, or preservation of a function's state invariant. | Simple and parallelizable in principle, but repeated local repairs can stall when several invariants must change together. |
| **Hierarchical subgoal/lemma extraction** | Decomposes a proof into helper lemmas, checks them separately, then integrates them into a full-file proof. | Matches compositional systems reasoning: prove facts about ownership, state transitions, or data structures before using them in a larger protocol argument. | A poor decomposition creates unprovable or irrelevant lemmas; helpers must still discharge the original end-to-end obligation. |
| **Typed-library search (model-free control)** | Searches compatible existing lemma contracts without LLM generation. | Measures how often obligations reduce to known sequence, set, map, or arithmetic facts rather than new systems reasoning. | Cheap and reproducible, but cannot invent missing invariants or domain-specific abstractions. |
| **Retrieval-augmented search (proposed)** | Supplies relevant lemma contracts and verified usage examples to guide a search policy. | Reuses recurring ownership, collection, and protocol patterns. | Compare retrieval on/off under the same policy; exclude benchmark reference proofs and disclose corpus overlap. |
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

**Work in progress: no comparative research results reported yet.**
Preliminary pipeline diagnostics are retained in [results/](results/README.md);
they do not establish a ranking of proof-search methods or a leaderboard result.

[Setup and reproduction instructions](REPRODUCE.md).
