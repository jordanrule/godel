# Gödel: which proof search works for which systems proofs?

Gödel compares **genuinely different proof-search algorithms** for the Verus
verifier on distributed-systems code. The goal is to learn **which kinds of
search do well on which kinds of proof obligations**, so that further research
can focus where a method shows promise, rather than to top a leaderboard.

Every method uses the same proposal model, **Qwen3-Coder-30B-A3B-Instruct**
(hosted through OpenRouter), and the same judge: Verus with Z3. Methods differ only in
how they spend a matched budget of model calls, verifier calls and time.
Tasks come from the three distributed-systems projects in
[VeruSAGE-Bench](https://microsoft.github.io/verus-proof-synthesis/).

## Status (December 2026)

| Area | State |
|---|---|
| Pipeline | Working end to end: hosted inference, AST edit guard, full-file Verus checks, per-task event logs, automatic reports. 85 unit and real-Verus fixture tests pass. |
| Methods | Eight implemented (table below); counterexample-guided synthesis is proposed. |
| Results | **First run done:** seven methods × 18 tasks × 3 repeats; 14 verified task-runs, 4 distinct tasks, $0.81. The search methods are statistically tied; direct, hierarchical and template search solved nothing. |
| Main bottleneck | Proposal quality: only 5–20% of generated candidates reach a logical check, and the 6-call budget ends most searches. |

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

| Method | How it searches | Hypothesis about where it should help |
|---|---|---|
| `direct` | One coder proposal; no planner or repair. | Baseline for what search adds. |
| `restart-repair` | Diverse fixed proof approaches, each followed by repairs targeted at the failure class. | Short lemmas where one of a few standard strategies works. |
| `best-of-n` | A planner proposes N whole-proof approaches; each is generated and repaired. | Localized obligations: bounds, arithmetic, single invariants. |
| `bestfs` | Best-first search over proof edits with a global frontier, ordered by planner priors and verifier status. | Proofs built incrementally (invariants, case splits). |
| `mcts` | UCT selection, expansion, bounded rollouts, backpropagated heuristic reward (solve 1, proof failure 0.2, compiler failure 0.05). | Coupled obligations where an early step only pays off later. |
| `hierarchical` | Plans helper lemmas, proves each in isolation and freezes it, then assembles the full proof. | Compositional proofs: state transitions, protocol invariants. |
| `template-search` | Model-free: enumerates vstd broadcast-hint templates in empty proof bodies. | Obligations that reduce to library collection facts. |
| `typed-library` | Model-free: tries type-compatible calls to existing lemma contracts. | Same, using direct lemma calls. |
| *Counterexample-guided invariants* (proposed) | Refines invariants from failed-obligation models. | Missing state relationships. Blocked: the pinned Verus does not emit counterexamples. |

## Results

### Method × family (run `dev18-methods`, December 2026)

Task-runs solved out of 18 per family (6 tasks × 3 repeats), hosted
Qwen3-Coder-30B-A3B, 6 calls per task. Details, costs and the independent
recheck are in [`results/dev18-methods-combined`](results/dev18-methods-combined/README.md).

| Method | Anvil | IronKV | Node Repl. | Total /54 | Reached logical check |
|---|---:|---:|---:|---:|---:|
| best-of-n | 1 | 2 | 2 | **5** | 17% |
| restart-repair | 0 | 1 | 2 | 3 | 20% |
| bestfs | 0 | 1 | 2 | 3 | 13% |
| mcts | 0 | 0 | 3 | 3 | 19% |
| direct | 0 | 0 | 0 | 0 | 14% |
| hierarchical | 0 | 0 | 0 | 0 | 5% |
| template-search (no model) | 0 | 0 | 0 | 0 | n/a |

Solved tasks: Node Replication `element_outside_set` (every search method,
2–3 of 3 repeats; direct 0 of 3), IronKV `lemma_set_map_insert` and
`sht_marshal_data_injective`, and Anvil `len_is_zero_means_count_for_each_value_is_zero`,
which is a generic multiset lemma rather than a temporal proof.

### What this tells us

1. **Search helps, but only on short collection lemmas so far.** Every solve
   is a set, map or multiset lemma, or a one-line call to an existing lemma. Iterating
   with verifier feedback beats one-shot generation on `element_outside_set`.
2. **The search policy matters less than search itself.** Planner-free
   restart-repair matched planner-based bestfs and mcts. With 6 calls the
   tree searches barely branch, so they have not been tested on their own terms.
3. **Anvil's temporal and liveness proofs remain the open domain.** No
   `leads_to`/`always` proof was solved, and two Anvil inputs exceed the
   context ceiling for every model method.
4. **Decomposition and templates do not work yet.** Hierarchical plans stall
   on unprovable or invalid helpers, and broadcast-hint templates alone close nothing.
5. **Single runs mislead.** The same config solved 1, 5 and 8 task-runs in
   three repeats, so method comparisons need repeats and per-task pairing.

Earlier exploratory runs used a different serving setup and were removed in the
reset; they remain in git history at commit `b643932`, and they pointed the same way.

## Workflow

Everything runs in a Linux cloud container (or any Linux/macOS machine with
the pinned tools) and can be driven from a phone through Claude Code. Setup and
full commands are in [REPRODUCE.md](REPRODUCE.md).

```bash
python3 -m verus_search doctor --config configs/qwen-openrouter.json   # tools, library, provider
python3 -u -m verus_search run --config configs/qwen-openrouter.json \
  --selection data/dev18 \
  --out results/<new-run-name> --methods direct restart-repair bestfs mcts
python3 -m verus_search report --runs results/<new-run-name> --out results/<new-run-name>/report-copy
```

A method arm over the 18-task sample costs roughly $0.01 (direct) to $0.15
(search methods) at current provider prices and finishes in minutes.

## Roadmap

Aimed at producing a method × obligation-type matrix that can be trusted:

- [ ] **Raise the compile rate first.** Use a single reply format, fall back to
      the parent's context when AST extraction fails, add syntax few-shots from
      synthetic fixtures, and pre-screen candidates with a scoped
      `--verify-function` check before the full-file check. Track the
      compile rate per call as the main development metric.
- [x] **Run every method on the same sample with the hosted backend**, with
      three repeats (`dev18-methods`).
- [ ] **Give the tree searches room.** Rerun bestfs and mcts against
      restart-repair at larger matched budgets (for example 24 calls), with paired per-task
      comparisons, to test whether branching search beats repair once it can branch.
- [ ] **Label tasks by obligation type** (collection lemma, arithmetic,
      marshalling, invariant preservation, temporal/liveness) and report
      method × type, not only method × family.
- [ ] **Target the Anvil gap.** Prune context by module reachability, and add
      temporal-rule templates (`leads_to` transitivity, `always` weakening)
      as a model-free arm and as hierarchy helpers.
- [ ] **Widen the evidence once the method differences are visible.** Use a larger stratified
      development sample, larger budgets, and stronger models as separately
      reported model-role changes.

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
| `configs/` | `qwen-openrouter.json` (run config), `ladder.json` (one-component ladder), `profiles/` (pinned provider profile) |
| `data/` | Frozen task selection and the vstd contract index |
| `results/` | Immutable run directories (empty after the reset); see the [run catalog](results/README.md) |
| `tests/` | Unit tests, mocked hosted-transport tests, real-Verus fixtures |
