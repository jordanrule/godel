# Gödel: which proof search works for which systems proofs?

Gödel compares **genuinely different proof-search algorithms** for the Verus
verifier on distributed-systems code. The goal is to learn **which kinds of
search do well on which kinds of proof obligations**, so that further research
can focus where a method shows promise, rather than to top a leaderboard.

Within a comparison, every method uses the same proposal model, hosted through
OpenRouter on one pinned provider, and the same judge: Verus with Z3. Methods
differ only in how they spend a matched budget of model calls, verifier calls
and time. All current results use **DeepSeek V4.1 Flash** (`deepinfra/fp8`). Tasks
come from the three distributed-systems projects in
[VeruSAGE-Bench](https://microsoft.github.io/verus-proof-synthesis/).

## Abstract: what these results point to

*Draft framing for possible papers, from 18 exposed development tasks; every
claim below needs a larger, newly frozen sample before publication.*

Hierarchical proof search (plan helper lemmas, prove and freeze each, then
assemble) is the natural fit for compositional systems proofs, yet in our first
runs it was the weakest search. We find that this gap was **mostly
infrastructure, not algorithm**. Helpers for targets nested in `impl` blocks
were placed where the integrity guard must reject them, so hierarchy never
attempted three of eighteen tasks; fixing placement raises it from 30 to 40 of
54 task-runs at 24 calls (restart-repair: 42). A second change, **attempt first
and decompose only on failure**, with the failed attempt shown to the planner,
reaches 43 of 54 at the same cost as restart-repair. It proves the ghost-map
invariants of an exec function (a delegation-map `set`) in two of three runs,
which restart-repair never did, by three helper lemmas that mirror the proof's
real structure. Three
candidate topics follow:

1. **Integrity filters as a hidden confound in proof-search comparisons.** Two
   conservative-guard artifacts (a macro false positive and helper placement)
   each moved a method by 10 or more of 54 task-runs, more than most algorithmic
   differences. Comparisons should report guard rejections per method and
   re-judge them offline.
2. **Adaptive decomposition for verification of systems code.** Whole-proof
   repair solves most obligations cheaply (35 of 43 fallback solves came from
   the first attempt); decomposition pays off on the tail, especially
   invariant preservation for exec code. When to decompose, and how a failed
   attempt should shape the plan, is an open, measurable question.
3. **Method × obligation-type matrices instead of single leaderboard numbers.**
   Restart-repair keeps an edge on loop invariants, hierarchy on data-structure
   ghost state, tree search on some marshalling and invariant tasks. A
   per-obligation portfolio may beat any single search at equal budget.

## Status (December 2026)

| Area | State |
|---|---|
| Pipeline | Working end to end: hosted inference with reasoning models; recovery of replies cut off at the token cap; AST edit guard; full-file Verus checks; per-task event logs; reports by family and by obligation type; a labeled ledger of every checked proof step. 109 unit and real-Verus/guard fixture tests pass. |
| Methods | Nine implemented (see below). Hierarchical search replans, keeps proved helpers frozen, and places helpers at root level for `impl` targets; `hierarchical-fallback` decomposes only after a failed whole-proof attempt. |
| Results | At 24 calls **hierarchical-fallback solves 43 of 54, restart-repair 42**, hierarchical 40, MCTS 37, bestfs 34. Neither hierarchical arm differs significantly from restart-repair on this sample (paired p ≥ 0.75). 16 of 18 tasks are solved. Every solve was independently rechecked. |
| Main bottlenecks | (1) Two long Anvil inputs exceed the prompt limit and have never been attempted. (2) dev18 is close to saturated at these budgets, so a larger, newly frozen sample is needed to separate methods. (3) Loop invariants (`test_unique`) and one temporal lemma remain rarely solved. |

## Benchmark families

| Family | Project | Typical obligations | Pool | Development sample |
|---|---|---|---:|---:|
| **Anvil** (AL + AC) | Kubernetes controller verification | Temporal logic (`always`, `leads_to`), liveness, controller invariants; very long inputs | 167 | 6 |
| **IronKV** (IR) | Sharded key-value store | Delegation maps, marshalling and serialization injectivity, set/seq lemmas | 118 | 6 |
| **Node Replication** (NO) | Replicated log / NUMA replication | Log ranges, cyclic buffers, seq/set conversions | 29 | 6 |

The frozen development sample (`data/dev18`) takes two tasks
from each family's short, middle and long input-length thirds, with no size
filter. It is **exposed development data**, not a held-out set, and model
pretraining contamination is unknown.

## Search methods

![Animated sketch of six search methods: direct makes one proposal; restart-repair repairs from verifier errors and restarts with a new approach; best-of-n has a planner pick several approaches tried independently; bestfs expands the best node anywhere in one global frontier; MCTS selects, expands, simulates and backpropagates a reward; hierarchical proves and freezes helper lemmas before assembling the full proof.](docs/search-methods.svg)

Each node is a candidate proof that the verifier checked; the trees are
illustrative, not traces from a run (each report's `traces/` has the real ones).
The figure is generated by `docs/search-methods.py`.

| Method | How it searches | Hypothesis about where it should help |
|---|---|---|
| `direct` | One coder proposal; no planner or repair. | Baseline for what search adds. |
| `restart-repair` | Diverse fixed proof approaches, each followed by repairs targeted at the failure class. | Short lemmas where one of a few standard strategies works. |
| `best-of-n` | A planner proposes N whole-proof approaches; each is generated and repaired. | Localized obligations: bounds, arithmetic, single invariants. |
| `bestfs` | Best-first search over proof edits with a global frontier, ordered by planner priors and verifier status. | Proofs built incrementally (invariants, case splits). |
| `mcts` | UCT selection, expansion, bounded rollouts, backpropagated heuristic reward (solve 1, proof failure 0.2, compiler failure 0.05). | Coupled obligations where an early step only pays off later. |
| `hierarchical` | Plans helper lemmas, proves each in isolation and freezes it, then assembles the full proof. If a helper or the assembly fails, it replans and keeps proved helpers frozen. | Compositional proofs: state transitions, protocol invariants. |
| `hierarchical-fallback` | One whole-proof attempt with repairs first; only on failure, decomposes as `hierarchical`, with the failed proof and its diagnostics shown to the planner (after [Hilbert](https://arxiv.org/abs/2509.22819) and [DeepSeek-Prover-V2](https://arxiv.org/abs/2504.21801)). | Easy obligations solved cheaply; decomposition reserved for the hard tail. |
| `template-search` | Model-free: enumerates vstd broadcast-hint templates in empty proof bodies. | Obligations that reduce to library collection facts. |
| `typed-library` | Model-free: tries type-compatible calls to existing lemma contracts. | Same, using direct lemma calls. |
| *Counterexample-guided invariants* (proposed) | Refines invariants from failed-obligation models. | Missing state relationships. Blocked: the pinned Verus does not emit counterexamples. |

## Results

All runs use `data/dev18` with three seeded repeats; figures are task-runs out of
54 (18 tasks × 3 repeats). Every solve was independently rechecked (guard,
full-file Verus, original input fails). See the [run catalog](results/README.md).

### Model

All results below use DeepSeek V4.1 Flash. A short screen of four economical
hosted models chose it on the same tasks and budgets: it solved the most at
the lowest cost
([`results/screen-combined`](results/screen-combined/README.md)).

### Hierarchical search catches up

The latest runs, [`deepseek-hierfix24b`](results/deepseek-hierfix24b-combined/README.md),
rerun only the hierarchical arms at 24 calls after two changes: helpers for a
target inside an `impl` are placed at root level (before, the guard rejected
110 of 111 such helper attempts), and the new `hierarchical-fallback` method.
Restart-repair is from `deepseek-guardfix24`.

| Method (24 calls) | Anvil /18 | IronKV /18 | Node Repl. /18 | **Total /54** | vs restart-repair: diff, 95% CI, p | Cost |
|---|---:|---:|---:|---:|---|---:|
| hierarchical-fallback | 11 | 14 | 18 | **43** | +1, [−3, 6], 1.00 | $0.29 |
| restart-repair | 11 | 13 | 18 | **42** | – | $0.30 |
| hierarchical (root-level helpers) | 9 | 13 | 18 | **40** | −2, [−7, 2], 0.75 | $0.57 |
| hierarchical (before) | 9 | 6 | 15 | 30 | −12, [−21, −4], 0.031 | $0.58 |

Differences are paired over the 18 tasks (exact sign-flip test, task-clustered
bootstrap interval). With 18 tasks, "not significant" means within noise here,
not equivalent. 35 of hierarchical-fallback's 43 solves came from its first
attempt and 8 from decomposition, including 2 of 3 runs of the delegation-map
`set` ghost-map invariants, which restart-repair never solved.

### Method × family

These are the results for all methods, from the
[guard-fix comparison](results/deepseek-guardfix-combined/README.md):
truncation recovery and hierarchical replanning are on
(`configs/deepseek-v4.1-flash-recover*.json`), with the fixed guard. Scores are
task-runs solved out of 18 per family and out of 54 in total, over 18 tasks
and 3 repeats. Before-values in parentheses use the old guard.

| Method | 6 calls: Anvil | IronKV | Node Repl. | **Total** | 24 calls: Anvil | IronKV | Node Repl. | **Total** | Cost at 24 calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| restart-repair | 9 | 10 | 16 | **35** (28) | 11 | 13 | 18 | **42** (30) | $0.30 |
| mcts | 7 | 10 | 10 | 27 (22) | 9 | 14 | 14 | **37** (27) | $0.42 |
| bestfs | 8 | 7 | 11 | 26 (20) | 8 | 11 | 15 | **34** (29) | $0.52 |
| hierarchical | 6 | 0 | 10 | 16 (13) | 9 | 6 | 15 | **30** (24) | $0.59 |
| best-of-n | 7 | 7 | 12 | 26 (27) | – | – | – | – | – |
| direct | 6 | 6 | 9 | 21 (15) | – | – | – | – | – |
| template-search (no model) | 0 | 0 | 0 | 0 | – | – | – | – | – |

Two Anvil tasks never fit in the prompt, so at most 12 of each method's 18
Anvil task-runs are reachable.

Earlier runs, in order:

- [`deepseek-methods`](results/deepseek-methods-combined/README.md): the first
  seven-method run.
- [`deepseek-recover`](results/deepseek-recover-combined/README.md): adds
  truncation recovery and replanning.
- [`deepseek-search24`](results/deepseek-search24-combined/README.md) and
  `deepseek-hier24`: 24 calls with the old guard.
- [`guard-counterfactual`](results/guard-counterfactual/README.md): an
  offline re-judging of what the old guard rejected.

### Method × obligation type

Each task is labeled by rules over its target's signature and contract only
(`data/dev18-obligations`). Cells are task-runs solved out of tasks × 3, at 24
calls (6 calls for best-of-n and direct):

| Method | temporal/liveness /12 | invariant preservation /9 | marshalling /9 | collection lemma /21 | arithmetic /3 |
|---|---:|---:|---:|---:|---:|
| restart-repair | **8** | 1 | **9** | **21** | **3** |
| mcts | 6 | 2 | **9** | 20 | 0 |
| bestfs | 5 | **3** | 5 | 20 | 1 |
| hierarchical | 6 | 0 | 3 | 20 | 1 |
| hierarchical, root-level helpers | 6 | 1 | **9** | **21** | **3** |
| hierarchical-fallback | **8** | 2 | **9** | **21** | **3** |
| best-of-n (6 calls) | 4 | 0 | 4 | 18 | 0 |
| direct (6 calls) | 3 | 0 | 5 | 13 | 0 |

One temporal task and one invariant task are the long Anvil inputs, so at
most 11 temporal and 6 invariant task-runs are reachable.

### What this tells us

1. **An integrity false positive was the largest single obstacle.** The
   guard's macro rule read `a != b` and `if !x` as new macros and rejected
   about 800 candidates, 167 of which were complete, correct proofs. Matching
   only real macro invocations raised the searches by 3–12 task-runs each,
   and no trust check was weakened.
2. **Repair is the strongest and cheapest method at every budget tried.**
   Restart-repair solves 42 of 54 at 24 calls with less than half the calls of
   the tree searches. It is first or tied first on four of the five
   obligation types.
3. **Planned search has a niche in invariant preservation.** Bestfs (3) and
   MCTS (2) produced most of the first invariant-preservation proofs: loop
   invariants for `test_unique`, and once, the ghost-map invariants of the
   delegation map `set`. MCTS ties restart-repair on marshalling.
4. **Hierarchical search was held back by helper placement, not by
   decomposition.** With root-level helpers it rises from 30 to 40 at 24 calls,
   and attempt-first decomposition reaches 43, level with restart-repair at the
   same cost. Decomposition solves the delegation-map `set` invariants in 3
   of 6 hierarchical task-runs; restart-repair never has, and bestfs once.
5. **Truncation recovery matters for sampling methods.** Retrying replies cut
   off at the token cap without reasoning lifted best-of-n from 18 to 27 at
   6 calls.
6. **dev18 is close to saturated.** 16 of 18 tasks are solved, and the other
   two never fit in the prompt. Separating the methods further needs a
   larger, newly frozen sample. These are exposed development tasks, and
   model contamination is unknown.

### Where this would sit on the leaderboard

Not yet anywhere that can be claimed. The
[VeruSAGE study](https://arxiv.org/html/2512.18436v2) reports, on all 849
tasks of eight projects, about 94% for Opus 4.5 and 81% for Sonnet 4.5 with a
hands-off agent, 56% for GPT-5 and 41% for o4-mini at their best agent setting
(figures as reported in search snippets of its tables; check the paper).
Our best arms solve 78–80% of dev18 task-runs, with a 95% task-clustered
interval of about 59–94%. That interval spans everything from GPT-5's level to
just below Opus 4.5, and the number is not comparable in any case:

- dev18 is 18 tasks from three projects, balanced by family, not the full
  pool. A family-balanced score is not a full-pool score.
- Anvil Controller (AC, 63 tasks), the hardest project in the study, is
  represented by two tasks that never fit our prompt; the full pool would
  include all of them as failures until context pruning lands.
- These tasks are exposed development data, the model's pretraining
  contamination is unknown, and budgets and agent setups differ.

What it does suggest is that an economical model ($0.30 per 54 task-runs) with
simple search is in the range of frontier-model agents on these families,
which makes a properly frozen full run worth doing.

## Workflow

Everything runs in a Linux cloud container (or any Linux/macOS machine with
the pinned tools) and can be driven from a phone through Claude Code. Setup and
full commands are in [REPRODUCE.md](REPRODUCE.md).

```bash
python3 -m verus_search doctor --config configs/deepseek-v4.1-flash-recover.json   # tools, library, provider
python3 -u -m verus_search run --config configs/deepseek-v4.1-flash-recover.json \
  --selection data/dev18 \
  --out results/<new-run-name> --methods direct restart-repair bestfs mcts
python3 -m verus_search report --runs results/<new-run-name> --labels data/dev18-obligations \
  --out results/<new-run-name>/report-copy
```

At 6 calls, one method arm over the 18-task sample costs about $0.02 (direct)
to $0.08 (search methods). At 24 calls it costs $0.12–0.19. A six-method
repeat at 6 calls takes about 45 minutes. Add `--repeat N` for a seeded
repeat.

## Toward reusable proof steps

The next methods to explore make complex searches, hierarchical search above
all, **reuse what they have already proved**. The simplest version is a cache
of checked steps:

![Animated sketch of four places a proof-step cache can help: the verdict cache every method uses today; bestfs sharing a lemma proved in one branch with another branch; hierarchical search keeping proved helpers when it replans; and a cross-family library of labeled steps evaluated only on a held-out family.](docs/proof-caching.svg)

| Cache | Scope | State |
|---|---|---|
| **Verdict cache:** file hash → verifier result | One task's search | In use by every method; MCTS also shares verdicts between paths |
| **Proved helpers across replanning** | One hierarchical search | Implemented as `hierarchy_replan` and measured below |
| **Proved lemmas across bestfs branches** | One task's search | Proposed. A lemma verified inside one candidate (even one whose target fails) is offered to sibling branches |
| **Labeled step library** | Across families | Future. It needs a held-out family and must never feed a task's own solution back to it |

To collect the evidence for these, `python3 -m verus_search steps` exports a
ledger of every checked step. Each row has the task's obligation type, the
step's outcome, whether it lies on a solution path, and, for proved helper
lemmas, the statement and proof. The ledgers for the current runs are in
`results/*-steps/`. The figure is generated by `docs/proof-caching.py`.

## Roadmap

The goal is a method × obligation-type matrix that can be trusted, and then
methods that reuse proved steps.

- [x] Run every method on the same sample with three repeats.
- [x] Recover replies cut off at the token cap, and retry connection resets
      (`deepseek-recover`).
- [x] Run restart-repair, bestfs and MCTS at 24 calls (`deepseek-search24`).
- [x] Give hierarchy enough budget, retries and replanning to prove its
      helpers and assemble the full proof (`deepseek-hier24`).
- [x] Label tasks by obligation type and report method × type.
- [x] Fix the guard's macro false positive, measured as its own comparison
      (`guard-counterfactual`, `deepseek-guardfix`, `deepseek-guardfix24`).
- [x] Place hierarchy helpers at root level for `impl` targets, and add
      attempt-first decomposition (`deepseek-hierfix24`, `deepseek-hierfix24b`).
- [ ] **Hierarchy before a full run.** In order of expected value:
      (a) run both hierarchical arms at 6 calls, where hierarchy was weakest
      (16 of 54);
      (b) recursive decomposition: let a failing helper be split again
      instead of only replanning from the top
      ([POETRY](https://arxiv.org/abs/2405.14414),
      [DeepSeek-Prover-V2](https://arxiv.org/abs/2504.21801));
      (c) sketch checking: verify the target with helper stubs before proving
      helpers, so bad plans fail after one verifier call
      ([DSP](https://arxiv.org/pdf/2210.12283)), used only to filter plans and
      never counted;
      (d) keep the lemmas proved inside failed whole-proof attempts as frozen
      helpers for the plan ([Cobblestone](https://arxiv.org/html/2410.19940v3));
      (e) a portfolio that routes by obligation type (restart-repair for loop
      invariants, decomposition for ghost-state invariants), selected on dev18
      and judged only on a new sample.
- [ ] **Full run readiness.** Freeze a new stratified sample (or the full
      AL+AC, IR, NO pool) before comparing, fix the AC context limit, and report
      the full-pool score separately from family-balanced scores.
- [ ] **Share proved lemmas across bestfs branches**, the proposed panel in
      the caching figure. Use the step ledger to check first how often a
      lemma proved in a failed branch would have helped a sibling.
- [ ] **Vary retried helper replies.** 119 helper retries repeated an earlier
      reply. Detect the repeat and change the instruction before spending a
      call.
- [ ] **Target invariant preservation.** Loop and data-structure invariants
      for executable code have only a handful of solves so far, mostly by planned search.
- [ ] **Target the Anvil gap.** Prune context by module reachability so the
      long controller tasks fit, and add temporal-rule templates (`leads_to`
      transitivity, `always` weakening) as hierarchy helpers.
- [ ] **Widen the evidence (next).** dev18 is nearly saturated. Freeze a
      larger stratified sample, for example 12 tasks per family, with more
      tasks per obligation type, and rerun the four searches at 6 and 24
      calls.

## Integrity rules

A task counts as solved only if the candidate passes the AST guard against the
immutable original and then passes **full-file Verus with exit status 0,
nonzero verified obligations and zero errors**. Helper-only passes never count.
Every selected task stays in the denominator, including context-limited,
timed-out, invalid-output and already-verified inputs. Search success is
sequential, not independent pass@k. See [AGENTS.md](AGENTS.md) for the full
rules.

## Repository layout

| Path | Contents |
|---|---|
| `verus_search/` | Search engine (`engine.py`), methods (`strategies.py`), hosted inference, context slicing, Verus checks, reporting |
| `proof-guard/` | Rust AST guard: edit integrity, helper freezing, declaration context |
| `configs/` | `deepseek-v4.1-flash-recover.json` (default; 6 calls) and `-recover-24.json` (24 calls), the earlier configs kept for reproducing past runs, `ladder.json` (one-component ladder), `profiles/` (pinned provider profiles) |
| `data/` | Frozen task selection (`dev18`), its obligation-type labels (`dev18-obligations`) and the vstd contract index |
| `results/` | Immutable run directories; see the [run catalog](results/README.md) |
| `docs/` | README figures (`search-methods.py`, `proof-caching.py`, shared `diagram.py`) |
| `tests/` | Unit tests, mocked hosted-transport tests, real-Verus fixtures |
