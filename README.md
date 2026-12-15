# Gödel: which proof search works for which systems proofs?

Gödel compares **genuinely different proof-search algorithms** for the Verus
verifier on distributed-systems code. The goal is to learn **which kinds of
search do well on which kinds of proof obligations**, so that further research
can focus where a method shows promise, rather than to top a leaderboard.

Within a comparison, every method uses the same proposal model, hosted through
OpenRouter on one pinned provider, and the same judge: Verus with Z3. Methods
differ only in how they spend a matched budget of model calls, verifier calls
and time. Each model profile is its own comparison. The current default model is
**DeepSeek V4.1 Flash** (`deepinfra/fp8`), chosen by a four-model screen. Tasks
come from the three distributed-systems projects in
[VeruSAGE-Bench](https://microsoft.github.io/verus-proof-synthesis/).

## Status (December 2026)

| Area | State |
|---|---|
| Pipeline | Working end to end: hosted inference, including reasoning models; AST edit guard; full-file Verus checks; per-task event logs; automatic reports. 86 unit and real-Verus fixture tests pass. |
| Methods | Eight implemented (see the table below). Counterexample-guided synthesis is proposed. |
| Results | **Four runs** (December 2026). The model screen picked DeepSeek V4.1 Flash: 7× the solves of the Qwen3-Coder baseline at lower cost. With DeepSeek, all seven methods solved **103 of 378** task-runs across 11 of 18 tasks, and **restart-repair led with 24 of 54**. Total spend so far: $7.10. |
| Main bottleneck | About a quarter of planned-search calls hit the 8,000-token cap while reasoning, which ends the search. Anvil temporal and liveness proofs, delegation maps and log-range lemmas remain unsolved. |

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

All runs use `data/dev18` with three seeded repeats; figures are task-runs out of
54 (18 tasks × 3 repeats). Every solve was independently rechecked (guard,
full-file Verus, original input fails). See the [run catalog](results/README.md).

### Which model? (run `screen`)

Four economical hosted models ran the same three arms on matched budgets:
8,000 tokens per call, reasoning included. Details are in
[`results/screen-combined`](results/screen-combined/README.md).

| Model (pinned endpoint) | direct (6 calls) | best-of-n (6) | bestfs (24) | Distinct tasks | Cost, all arms |
|---|---:|---:|---:|---:|---:|
| **DeepSeek V4.1 Flash** (`deepinfra/fp8`) | **16** | **17** | **23** | **11** | **$0.67** |
| GLM-5.3-Flash (`parasail/fp8`) | 9 | **17** | 19 | 10 | $0.99 |
| Qwen4-35B-A3B (`featherless/bf16`) | 4 | 3 | 4 | 4 | $0.95 |
| Qwen3-Coder-30B (`amazon-bedrock`, baseline) | 1 | 2 | 6 | 4 | $0.93 |

Qwen4 used 54–81% of its calls reasoning until it hit the token cap, so its
score reflects that cap more than the model.

### Method × family with DeepSeek V4.1 Flash (run `deepseek-methods`)

All seven methods at 6 calls, with 8,000 tokens per call and 48,000 per task
(`configs/deepseek-v4.1-flash.json`). Details are in
[`results/deepseek-methods-combined`](results/deepseek-methods-combined/README.md).

| Method | Anvil /18 | IronKV /18 | Node Repl. /18 | Total /54 | Distinct tasks | Calls | Cost | Qwen3-Coder /54 (2k-token calls) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **restart-repair** | 7 | **7** | 10 | **24** | **10** | 121 | $0.16 | 3 |
| mcts | 6 | 4 | **11** | 21 | 9 | 199 | $0.21 | 3 |
| best-of-n | 6 | 4 | 8 | 18 | 7 | 191 | $0.23 | 5 |
| bestfs | 6 | 2 | 8 | 16 | 6 | 195 | $0.21 | 3 |
| direct | 6 | 0 | 8 | 14 | 5 | 48 | $0.07 | 0 |
| hierarchical | 3 | 2 | 5 | 10 | 5 | 128 | $0.13 | 0 |
| template-search (no model) | 0 | 0 | 0 | 0 | 0 | 0 | $0 | 0 |

### Qwen3-Coder runs (baseline)

- **`dev18-methods`:** the seven methods at 6 calls with 2,000-token calls
  solved 14 of 378 task-runs. Best-of-n led with 5.
  [Details](results/dev18-methods-combined/README.md).
- **`dev18-search24`:** at 24 calls, bestfs rose from 3 to 7 of 54,
  restart-repair stayed at 3 and MCTS fell to 1.
  [Details](results/dev18-search24-combined/README.md).

### What this tells us

1. **The model matters more than the method, at first.** With the same tasks and
   budgets, the model choice changed bestfs solves from 6 to 23 and direct from 1
   to 16. A cheap model that reasons (DeepSeek, $0.10/$0.29 per million input/output tokens) beats a larger coding
   model that does not.
2. **With a stronger model, repair beats sampling.** Restart-repair went from
   3 solves with Qwen3-Coder to the top with DeepSeek. It used the fewest calls
   of any search (about 2.2 per task-run) and solved the widest set of tasks.
   With the weaker model, best-of-n and bestfs led because sampling made up for
   weak single proposals.
3. **Methods do separate by family.** MCTS was the most consistent method on Node
   Replication (11 of 18), including a queue-update lemma that only MCTS and
   restart-repair solved. Restart-repair was the only reliable method on
   IronKV marshalling (`sht_marshal_data_injective` 3 of 3). The one temporal
   induction (`always_p_or_eventually_q`) fell once, to restart-repair.
4. **Planned searches are capped by truncation, not by ideas.** About 25% of
   best-of-n, bestfs and MCTS calls hit the 8,000-token cap, mostly while
   reasoning. A truncated plan ends the search, so these methods are
   under-measured. No provider enforced the requested 4,000-token reasoning
   budget.
5. **Decomposition is sound but budget-starved.** Hierarchical had the best
   logical-check rate, but 36 of 54 task-runs ended with an unproved helper.
   Broadcast-hint templates alone still close nothing.
6. **The hard domain remains hard.** Seven tasks were never solved by any model or method:
   - two Anvil controller tasks, which exceed the prompt limit in every arm
   - `tla_exists_equality`
   - IronKV `delegation_map::set` and `test_unique`
   - two Node Replication log and cyclic-buffer lemmas
7. **Repeats are essential.** Per-repeat counts still move by 1–2 per method.
   These are exposed development tasks, and model contamination is unknown.

## Workflow

Everything runs in a Linux cloud container (or any Linux/macOS machine with
the pinned tools) and can be driven from a phone through Claude Code. Setup and
full commands are in [REPRODUCE.md](REPRODUCE.md).

```bash
python3 -m verus_search doctor --config configs/deepseek-v4.1-flash.json   # tools, library, provider
python3 -u -m verus_search run --config configs/deepseek-v4.1-flash.json \
  --selection data/dev18 \
  --out results/<new-run-name> --methods direct restart-repair bestfs mcts
python3 -m verus_search report --runs results/<new-run-name> --out results/<new-run-name>/report-copy
```

With DeepSeek V4.1 Flash, one method arm over the 18-task sample costs about
$0.02 (direct) to $0.08 (search methods) and takes about 4 minutes. A
seven-method repeat takes about 27 minutes. Add `--repeat N` for a seeded
repeat.

## Roadmap

The goal is a method × obligation-type matrix that can be trusted:

- [x] **Run every method on the same sample with the hosted backend**, with
      three repeats (`dev18-methods`).
- [x] **Give the tree searches room** (`dev18-search24`).
- [x] **Screen economical models**, add reasoning-model support, and rerun all
      methods with the winner (`screen`, `deepseek-methods`).
- [ ] **Recover truncated plans.** When a capped planner or coder reply ends a
      search, retry once with a shorter reasoning request instead of ending it,
      and retry connection resets. Report this as a code change, a new
      comparison.
- [ ] **DeepSeek at 24 calls** for restart-repair, bestfs and MCTS, to see
      whether planned search overtakes repair when it has room.
- [ ] **Give hierarchy enough budget** to prove its helpers and assemble the
      full proof.
- [ ] **Label tasks by obligation type** (collection lemma, arithmetic,
      marshalling, invariant preservation, temporal/liveness) and report
      method × type, not only method × family.
- [ ] **Target the Anvil gap.** Prune context by module reachability so the
      long controller tasks fit, and add temporal-rule templates (`leads_to`
      transitivity, `always` weakening) as a model-free arm and as helpers for
      hierarchical search.
- [ ] **Widen the evidence.** Use a larger, newly frozen, stratified
      development sample. Run GLM-5.3-Flash as a second-model check on the
      method ranking. Run Qwen4 with a larger token cap as its own comparison.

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
| `configs/` | `deepseek-v4.1-flash.json` (default; 6 calls) and `-24.json`, `qwen-openrouter*.json` (Qwen3-Coder baseline), `screen/` (model-screen configs), `ladder.json` (one-component ladder), `profiles/` (pinned provider profiles) |
| `data/` | Frozen task selection and the vstd contract index |
| `results/` | Immutable run directories; see the [run catalog](results/README.md) |
| `tests/` | Unit tests, mocked hosted-transport tests, real-Verus fixtures |
