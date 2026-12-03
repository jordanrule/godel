# Local proof search for distributed systems in Verus

**Can inference-time proof search make local DeepSeek-R1 distills useful for
distributed-systems verification?** This repository compares four search methods
over Verus proofs, with Z3 as the verifier backend. DeepSeek-R1 distills plan;
optionally, Qwen3-Coder implements proof steps and repairs compiler/verifier
failures. A single R1 distill can fill both roles.

There is **no fine-tuning, optimizer, adapter, training dataset, or model export
pipeline**. llama.cpp remains only as the local GGUF inference server. The
Python harness has no third-party dependencies.

**Current evidence:** the four-method R1/Qwen harness is implemented, but **no
R1-distill or Qwen3-Coder benchmark results have been measured here yet**. This
redesign was authorized for implementation and local fixture validation only:
no new model downloads or benchmark runs. Historical experiments are not
results for these models.

## What we compare

| Method / CLI name | Search unit | Implementation and trade-off |
|---|---|---|
| Best-First / `bestfs` | Local proof edit | R1 proposes alternative steps; a global priority queue favors the cumulative planner prior, shallower paths, and coarse verifier feedback. Simple, but heuristic ranking can over-exploit a bad direction. |
| UCT MCTS / `mcts` | Local proof edit | Selection, one-child expansion, bounded simulated continuations, and reward backpropagation. Balances exploration and exploitation but spends extra calls on rollouts. |
| Best-of-N + repair / `best-of-n` | Complete file | Up to N distinct planned approaches; generate a full file, repair it a bounded number of times, then restart from the original for the next approach. Easy to reason about; interdependent invariants remain difficult. |
| Subgoal / lemma extraction / `hierarchical` | Helper DAG, then original proof | Plan typed helper statements/dependencies, topologically prove each helper, freeze established helper bodies, then integrate them and verify the original full file. Extra orchestration can pay off for reusable facts. |
| Typed library baseline / `typed-library` | One library lemma application | Deterministic, type-compatible applications of exported pinned-vstd lemmas; no model calls. Narrow surface, useful attribution control. |

These are **source-state searches**, not a Lean/Rocq tactic-state interface.
A step is a localized Verus edit (assertion, lemma call, witness, invariant,
etc.), followed by the AST guard and verifier. A planner instruction is not an
enforced single-tactic AST: the coder may emit multiple proof statements.

MCTS **does not require a trained value model**. This implementation uses UCT
with configurable exploration (`sqrt(2)` by default), uniform first visits in
planner order, and verifier-derived rollout rewards: full success 1.0, a parsed
but failing proof 0.2, compiler failure 0.05, otherwise 0. The optional helper
status has scheduling quality 0.25, but helper-only checks never score as a
solved task. These are deliberately weak scheduling heuristics, **not partial
proof credit**. Error counts are not used as a distance-to-proof metric.

BestFS priority is
`-product(action_priors) + 0.05 * depth - 0.1 * verifier_quality`.
Actions are normalized within each expansion. MCTS backs up the final rollout
reward along the retained tree path; simulated states consume normal budgets
but are not automatically retained as tree children. Cached verifier results
can be reused when expansion later reaches a simulated state.

## Distributed-systems scope

The primary benchmark is the **distributed-systems slice of VeruSAGE-Bench**,
from the pinned [verus-proof-synthesis repository](https://github.com/microsoft/verus-proof-synthesis):

| Project family | Categories | Original tasks |
|---|---|---:|
| Anvil | AL + AC, kept together | 167 |
| IronKV | IR | 118 |
| Node Replication | NO | 29 |
| **Total** | | **314** |

This focuses on state-machine invariants, temporal reasoning, sequences/maps,
replication, and preservation lemmas rather than generic algorithm puzzles.
It is a benchmark slice, not end-to-end verification of an entire deployed
distributed system. Some extracted tasks are small library-style lemmas.

Selection reads only the pinned `tasks/*.rs` **unverified inputs**. It does not
load benchmark answers or index source-project proof bodies. Overlapping
`tasks-no-lemma` variants are excluded from the primary denominator; algorithm,
storage, kernel, allocator, and parser tasks are out of scope.

AL and AC are **one Anvil family**, not independent train/test projects. There
is no train split. All current selections are conservatively labeled
**exposed development data**: this repository has already used parts of these
benchmarks. Changing a seed does not create a fresh held-out evaluation.
Pretraining contamination in downloaded models is also unknown.

For generalization claims, use genuinely new project-family-held-out tasks in a
separately reviewed protocol; the current CLI intentionally does not relabel
these public, previously explored tasks as held-out.

## Layout

```text
verus_search/
  __main__.py       select / lock-model / index / run / report CLI
  tasks.py          reference-free, frozen project-family selection
  inference.py      loopback llama.cpp chat, template, context, model identity
  engine.py         model roles, guarded states, budgets, cache, durable events
  strategies.py     four search policies and model-free control
  library.py        exported pinned-vstd contracts and lexical retrieval
  library_search.py typed lemma application baseline
  core.py           verifier, integrity guard, hashes and artifact helpers
  runner.py         matched runs, schedule, provenance
  reporting.py      JSON / CSV / Markdown and SVG comparisons
configs/            one-model and optional paired-role configurations
proof-guard/        Rust/Verus AST integrity checks
tests/              synthetic search graphs, local HTTP, real Verus fixtures
results/historical/ preserved evidence from the earlier architecture
```

`models/`, `data/`, `runs/`, dependency checkouts, and `.tools/` are local/ignored.
Removing the old training entrypoints does not delete your existing weights,
Python environment, or large dependency directories. They are not used by the
new harness unless explicitly configured.

## Local setup

Run commands from this repository root with **Python 3.11+**. A new environment
needs no pip packages:

```bash
python3.11 -m venv .venv
.venv/bin/python -m verus_search --help
```

The existing local tool installations can be reused. For a fresh machine,
obtain/build these dependency versions using their upstream instructions:

| Component | Pin |
|---|---|
| Benchmark checkout at `verus-proof-synthesis/` | `cbf9c0c6337b224fd8e5b7cb4e01ae65c0f98bc1` |
| llama.cpp at `llama.cpp/` | `ee4671584cbb7da8a281e7ee846c61083fb63f58` |
| Systems Verus at `.tools/verus-systems/` | `ddc66116aa7a844a9e19cc50922fe85c84b8b4a5` |
| Systems Rust toolchain | `1.88.0` |
| Z3 beside the Verus binary | `4.12.5` |
| Guard parser | Git revision in `proof-guard/Cargo.lock`; do not update opportunistically |

Example dependency checkout and runtime build (network/storage required; not
performed automatically by this harness):

```bash
git clone https://github.com/microsoft/verus-proof-synthesis.git
git -C verus-proof-synthesis checkout cbf9c0c6337b224fd8e5b7cb4e01ae65c0f98bc1
git clone https://github.com/ggml-org/llama.cpp.git
git -C llama.cpp checkout ee4671584cbb7da8a281e7ee846c61083fb63f58
cmake -S llama.cpp -B llama.cpp/build -DCMAKE_BUILD_TYPE=Release
cmake --build llama.cpp/build --config Release --target llama-server -j 4
```

For Verus, follow the
[pinned build guide](https://github.com/verus-lang/verus/blob/ddc66116aa7a844a9e19cc50922fe85c84b8b4a5/BUILD.md),
cloning to `.tools/verus-systems`, checking out the commit above, installing its
required Rust toolchain/Z3, and building a release verifier with `vargo`.
The expected binary is
`.tools/verus-systems/source/target-verus/release/verus`; adjust the config
if your layout differs. The harness checks the reported Verus revision and Z3
version and records both binary hashes.

Build the guard after the benchmark checkout (its Lynette dependency is a local
path into that checkout):

```bash
cargo +1.100.0 build --release --locked --manifest-path proof-guard/Cargo.toml
.tools/verus-systems/source/target-verus/release/verus --version
.tools/verus-systems/source/target-verus/release/z3 --version
```

Use the committed lockfile. Rust 1.100 is the known-working guard build
toolchain; it is separate from the verifier's Rust 1.88 toolchain.

### Choose and identify your models

Start with a **DeepSeek-R1-Distill-Qwen-7B** GGUF, or a smaller R1 distill if
memory requires it. This is a feasibility starting point, not a measured model
recommendation. Obtain a compatible GGUF from a source you trust, respecting
its license. **No model is downloaded by any repository command.**

Record the upstream model revision, GGUF publisher/revision, quantization and
license with your experiment. `lock-model` pins the exact local file bytes
(SHA256); the model ID is a user-supplied label, not a cryptographic attestation
of its upstream ancestry.

Replace the example path below with your actual file:

```bash
.venv/bin/python -m verus_search lock-model \
  --file /absolute/path/to/your-r1-distill.gguf \
  --id deepseek-ai/DeepSeek-R1-Distill-Qwen-7B \
  --endpoint http://127.0.0.1:8080 --context 16384 \
  --out models/r1.profile.json
```

In another terminal, serve that **same file** using its embedded chat template:

```bash
llama.cpp/build/bin/llama-server \
  -m /absolute/path/to/your-r1-distill.gguf \
  --alias deepseek-ai/DeepSeek-R1-Distill-Qwen-7B \
  --host 127.0.0.1 --port 8080 \
  --ctx-size 16384 --parallel 1 --no-context-shift --jinja -ngl 99
```

Server startup and model loading are manual. The client checks `/props`,
the pinned server build, the actual GGUF path/hash, alias, single-slot setup,
and per-slot context before a run. It uses `/apply-template` and `/tokenize`
with that server's template, then
`/v1/chat/completions`. It does not reuse the old DeepSeek-Coder tokenizer.
R1 receives a user message rather than an imposed system-role template.
Raw responses, separate `reasoning_content`, and usage are preserved.
Reasoning is never treated as proof code. Truncated/nonfinal responses are
rejected; there is no JSON-only grammar imposed on the reasoning phase.
Prompts that exceed context fail explicitly rather than being silently cut.

**Single-model mode:** `configs/local.json` sets `coder: null`, so the same
R1 server plans, implements and repairs. No second resident model is required.

**Optional pairing:** lock a real Qwen3-Coder GGUF as `models/coder.profile.json`,
serve it on a second loopback endpoint (e.g. port 8081), and use
`configs/paired.json`:

```bash
.venv/bin/python -m verus_search lock-model \
  --file /absolute/path/to/your-qwen3-coder.gguf \
  --id Qwen/Qwen3-Coder-30B-A3B-Instruct \
  --endpoint http://127.0.0.1:8081 --context 16384 \
  --out models/coder.profile.json

llama.cpp/build/bin/llama-server \
  -m /absolute/path/to/your-qwen3-coder.gguf \
  --alias Qwen/Qwen3-Coder-30B-A3B-Instruct \
  --host 127.0.0.1 --port 8081 \
  --ctx-size 16384 --parallel 1 --no-context-shift --jinja -ngl 99
```

Qwen3-Coder's active-parameter count is **not its resident weight size**.
On the original 36 GiB Apple Silicon machine, two models plus KV caches,
Verus/Z3, and the OS may not fit comfortably. A large MoE coder is not
automatically a fast repair model locally. Start with one model; enable
pairing only after checking memory and throughput. There is no automatic
model swapping or hidden fallback to the old 1.3B checkpoint.

Requests stay on loopback, ignore environment HTTP proxies, and reject
redirects. No code is sent to hosted services.

## Reproducible search loop

### 1. Freeze a development selection

For a small, reproducible pilot, sample four tasks per **family** (not four
each from AL and AC):

```bash
.venv/bin/python -m verus_search select \
  --per-family 4 --seed 20261202 --out data/ds-dev-12
```

Omit `--per-family` for the complete 314-task original DS pool:

```bash
.venv/bin/python -m verus_search select --seed 20261202 --out data/ds-dev-all
```

These commands only read input files and write a frozen reference-free task
manifest. They do not perform inference or benchmark verification. The
manifest records the benchmark revision, input-pool hash, sampling seed,
family coverage, source hashes and exposure label. Existing outputs cannot be
overwritten. Freeze the selection before comparing search policies; don't
cherry-pick tasks from one method's successful runs.

### 2. Build the version-matched library index

```bash
.venv/bin/python -m verus_search index \
  --config configs/local.json --out data/library
```

The Rust parser exports public signatures/contracts from an allowlist of the
pinned `vstd` sequence, set, map, multiset and arithmetic modules. No proof
bodies or benchmark solutions are retrieved. Parser, library source and
verifier hashes must match at run time. Rebuild under a new directory and
update `library` in a copied config when changing pins.

### 3. Run all four methods and the model-free control

**The following commands start benchmark experiments** and can consume
substantial local inference time. They are reproduction instructions, not a
claim that these runs have already happened.

```bash
.venv/bin/python -m verus_search run \
  --config configs/local.json --selection data/ds-dev-12 \
  --out runs/r1-dev12-seed20261202
```

Default methods: `bestfs mcts best-of-n hierarchical typed-library`.
For a specific comparison:

```bash
.venv/bin/python -m verus_search run \
  --config configs/paired.json --selection data/ds-dev-12 \
  --methods bestfs mcts best-of-n hierarchical typed-library \
  --out runs/r1-qwen-dev12-seed20261202
```

The deterministic control can also run **without any model profiles/server**:

```bash
.venv/bin/python -m verus_search run \
  --config configs/local.json --selection data/ds-dev-12 \
  --methods typed-library --out runs/library-dev12
```

Each method starts from the original task. There is **no shared library
pre-solve that would silently inflate every neural method's score**. Neural
policies may retrieve the same available contracts, but the control is a
separate arm. Verifier caches are per task/method, not shared across arms.
The task/method execution schedule is seeded and shuffled, then recorded.
Tasks execute sequentially; no benchmark parallelism or continuous batching
is assumed.

### Budgets and fairness

Both configs use these **per selected task, per method** ceilings:

| Resource / control | Default |
|---|---:|
| Planner + coder call attempts combined | 24 |
| Generated tokens combined, including R1 reasoning | 49,152 |
| Maximum output per call | 4,096 |
| Verus invocations, including original-input and helper checks | 48 |
| Search wall time, including guard, inference, retrieval and verification | 600 s |
| Request timeout | 180 s |
| Individual verifier/guard timeout | 30 s |
| Planned alternatives / N / maximum helpers | 3 |
| BestFS/MCTS maximum edit depth | 6 |
| Whole-file/helper/integration repairs after first attempt | 2 |
| MCTS simulated continuation depth | 2 |
| Temperature | 0.6 |

Sampling also explicitly sets top-p 0.95, top-k 40, min-p 0, repetition
penalty 1, and presence/frequency penalties 0; server properties preserve the
remaining runtime defaults. Keep server launch options fixed within a study.

Whichever budget runs out first stops the task. Unused budget is not forced
to be spent: equal ceilings do not mean equal actual cost. Context checks
are local HTTP work; a failed generation request is charged its output-token
reservation if actual server usage is unknown, with reserved versus observed
tokens recorded separately. A locally detected context overflow is known to
precede generation and is charged zero output tokens (but a call attempt).
Guard rejections do not consume a Verus call,
but do consume wall time. Every novel source candidate and checker result is
saved, including rejected candidates.

Model loading, initial GGUF hashing, and library provenance validation happen
before task timing and are not represented as per-task inference cost.
Wall time also includes artifact writes; it is not pure model throughput.
An HTTP timeout cannot guarantee that a server immediately cancels GPU work;
stop/restart a busy server before another controlled experiment if needed.

For a clean role ablation, compare R1-only against R1-planner/Qwen-coder using
the same task manifest, code, verifier/library, seed, quantization of the
shared planner, context and resource ceilings. Record both GGUF hashes;
different coder models are an explicit change, not an isolated search-policy
effect. Compare several **predeclared** seeds rather than selecting the best
one. Tune MCTS exploration/rollout depth or prompts only on development data.

### 4. Inspect and compare results

Each run automatically writes `report/`:

```bash
.venv/bin/python -m verus_search report \
  --runs runs/r1-dev12-seed20261202 runs/r1-qwen-dev12-seed20261202 \
  --out results/ds-dev12-role-comparison
```

The report rejects incomplete runs or mismatches in task selection, seed,
implementation, guard, verifier, library, or budgets. Model-role changes are
allowed as an explicitly labeled run comparison.

Artifacts:

- `report.md`: selected-task success, per-family coverage, failures and plots.
- `comparison.json` / `comparison.csv`: machine-readable method costs/results.
- SVG plots: solved percentage, model calls, generated tokens, verifier calls,
  and wall time.
- Per task: original/candidate `.rs`, raw planner/coder prompts/responses and
  reasoning, guard results, verifier stdout/stderr, durable `events.jsonl`,
  summary, and `proof.rs` only for full-file success.
- Run `provenance.json`: configs, exact models/server properties/templates,
  source/checker/library hashes, schedule, seed, limits, and completion state.

The selected denominator **never shrinks** for unsupported inputs, parse
errors, context limits, inference failures, already-verified inputs, or
timeouts. An already-verified input is separately labeled and not a newly
synthesized proof. Helper-only verification is not a solve. Search/repair
success is not independent-sampling pass@k. Coverage of the 314-task pool is
reported separately from selected-task success.

## What constitutes a valid proof

A successful candidate must:

1. Pass a conservative AST guard against the **immutable original input**:
   preserve executable behavior, all original signatures/contracts, spec
   definitions, declarations, imports, file attributes and trusted boundaries.
   Added functions must be proof functions.
2. Introduce no unreviewed trust bypass, attribute or macro. Reviewed proof
   macros (`seq!`, `set!`, `map!`, `multiset!`, qualified `vstd` forms) and
   `#[trigger]` do not waive the AST checks.
3. Pass the configured pinned **full-file Verus invocation** with exit code 0,
   at least one verified obligation, and zero reported errors.

Hierarchical search temporarily uses
`--verify-root --verify-function godel_subgoal_N` to establish each helper.
During that step all existing function ASTs must remain unchanged, and
exactly the named root-level proof helper may be added. Previously established
helper bodies/signatures are frozen for subsequent steps. Only after a
separate unrestricted full-file pass is the original task solved. Failed
helper statements are not assumed and do not become successful results.

The guard is a **benchmark-integrity filter, not an adversarial sandbox**.
Verifier binaries, library axioms, existing task assumptions and the local
OS remain trusted. Source/diagnostic JSON text is supplied to local models
as data; malformed output is logged/rejected, not quietly repaired into a
success-shaped fallback.

## Local validation without a model or benchmark run

```bash
.venv/bin/python -m unittest discover -s tests -v
```

Tests exercise actual queue traversal, UCT exploration/backpropagation,
simulation accounting, independent restart/repair trajectories, helper DAG
ordering/cycle rejection, role routing, token/call/verifier/time limits,
deduplication, exact edits, R1 reasoning extraction, HTTP/template/context
protocols, immutable task manifests and comparison rejection.

Real-tool fixture tests use small **handwritten synthetic Verus goals**, not
benchmark tasks. They check a failing original, a valid nonlinear proof,
contract/trust/exec mutation rejection, helper immutability, and full
hierarchical assembly. They are explicitly skipped if the guard or pinned
verifier is missing; build those tools to run them. No test downloads models
or performs model inference.

## Historical evidence: why search, not fine-tuning?

The previous architecture used an unrelated **DeepSeek-Coder-1.3B** checkpoint
and local fine-tuning. Its reports and proof files are retained unchanged
under [`results/historical/`](results/historical/); they are **not R1/Qwen
results and not a new held-out score**.

| Historical observation | Result | Interpretation |
|---|---:|---|
| Initial small held-out pilot, base / fine-tuned | 0/12 / 0/12 | No demonstrated generalization benefit |
| Follow-up direct edits, base / fine-tuned | 0/12 / 0/12 | Neither model solved the exposed development sample |
| Typed library-only search | 7/12 | All seven came from library reuse; 6/8 DS and 1/4 algorithm tasks |
| Hybrid library pre-search + either model | 7/12 | No additional neural solves; not evidence of model improvement |

The useful signal was **verified search with the right library facts**, not
weight updates. The seven library proofs and their re-verification evidence
remain in
[`hybrid-final/`](results/historical/hybrid-final/), with older attempt plots in
[`pilot-analysis/`](results/historical/pilot-analysis/). That sample mixed
distributed and algorithm tasks and overlapped previously exposed tasks:
do not compare its percentage directly to a new DS-only selection.

The old base/trained experiment names survive only inside historical artifacts.
Training scripts, their configs/tests, tokenizer dependence and the
PyTorch/PEFT dependency stack have been removed from the active repository.
The original pilot source is recoverable from Git commit `6b43c10`; historical
reports describe their own old commands, not commands supported by the new
CLI. Previously created local model directories are left untouched.

See [`AGENTS.md`](AGENTS.md) for experiment-integrity and reproduction rules.
