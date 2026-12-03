# Proof search for distributed systems

This experiment aims to rank proof-search methods for distributed-systems
engineering using local **DeepSeek-R1 distills**. Models propose intermediate
Verus proof code, which is checked by Verus/Z3 on distributed-systems tasks
from the benchmarks tracked by the
[Verus Proof Synthesis leaderboard](https://microsoft.github.io/verus-proof-synthesis/).
The focus is Anvil, IronKV, and Node Replication.

We compare **Best-First Search, Monte Carlo Tree Search, Best-of-N with repair,
and hierarchical subgoal/lemma extraction** under matched resource ceilings.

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
