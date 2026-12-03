# Godel: local DeepSeek to verified Verus proof IR

This project fine-tunes **DeepSeek-Coder-1.3B-Instruct locally**, exports the merged
LoRA model to GGUF, and evaluates it with **llama.cpp + Verus + Z3**. It targets
both suites in `microsoft/verus-proof-synthesis`: Verus-Bench (150 tasks),
VeruSAGE-Bench (849 tasks), and the additional no-lemma variant (460 tasks,
overlapping the systems suite).

**This is a bounded local pilot, not a claim to reproduce published full-suite
scores.** The portable measured results are in
[`results/pilot/report.md`](results/pilot/report.md), with machine-readable
`comparison.csv`, `comparison.json`, and `per-task.jsonl`. Large checkpoints and
complete execution logs stay locally in `models/` and `runs/`.

**Measured outcome:** neither checkpoint solved a held-out test task under the
locked protocol. All selected tasks were evaluated, with no setup or context
exclusions. This experiment demonstrates local training and verified generation
on learned examples, **not improved held-out benchmark performance**.

| Held-out test suite | Full records | Evaluated per model | Base solved | Fine-tuned solved |
|---|---:|---:|---:|---:|
| Verus-Bench | 150 | 4 | 0 | 0 |
| VeruSAGE-Bench | 849 | 4 | 0 | 0 |
| No-lemma variant | 460, overlapping systems | 4 | 0 | 0 |

The actual MPS LoRA run trained on **64 verified examples for 256 steps / four
epochs in 9.9 minutes**. Mean supervised completion loss fell from 0.2128 in
epoch one to 0.0429 in epoch four, but this did not translate into held-out solves.
The separate [validation comparison](results/validation/report.md) also yielded
0/12 for each model. Three base and one trained validation repair attempts
exceeded context; no validation task was excluded outright.

A strictly **training-set** generation sanity check regenerated **3/4 learned
proofs**, all on the first attempt, accepted by the AST guard and Verus/Z3.
See [its separate report](results/train-sanity/report.md). Those four inputs
were already in SFT; these successes are not held-out benchmark reproduction.

The 24 final test attempts per model failed as follows:

| Test attempt outcome | Base | Fine-tuned |
|---|---:|---:|
| Verus/compiler rejection | 10 | 7 |
| Edit/AST-parse guard rejection | 12 | 16 |
| Invalid response format | 2 | 1 |

Eight trained and two base guard rejections came from the conservative
attribute/macro filter, which can reject legitimate edits such as another use
of an existing `seq!` macro. Rejected candidates were not verified, so these
counts do not establish that every rejected proof was mathematically invalid.
Other failures included changed signatures, malformed syntax, nonexistent
helper functions, missing invariants, and unsatisfied assertions/postconditions.
Neither the model nor the scoring rules were changed after opening final test
outcomes.

## Design and evaluation contract

The intermediate representation is **complete, proof-annotated Verus source**:
executable Rust plus its immutable contracts, spec functions, and synthesized
invariants/lemmas. There is no separate LLVM-style IR or natural-language-to-spec
translator. Benchmark input already defines the program and desired properties.
The generated `.rs` is the inspectable proof IR; Verus translates its verification
conditions to Z3. A model's assertion that a proof is correct is never a reward.

llama.cpp performs inference, **not LoRA training**. This checkout's supported
path is PyTorch/PEFT completion-only supervised fine-tuning on Apple MPS (or CUDA,
or CPU), merging into the original model, then llama.cpp's HF-to-GGUF converter.
Training a full DeepSeek V3/R1 model is not realistic on this 36 GiB Mac. The 1.3B
coder is a pilot choice, not an expectation of frontier proof performance.

The loop is:

1. Inventory all suites, freeze leakage-aware train/validation/test groups.
2. Curate train references: reject already-verified inputs, oversized examples,
   specification-changing answers, and answers that fail real Verus verification.
3. Train LoRA with loss on assistant completion tokens only; never truncate proofs.
4. Merge and quantize base and trained checkpoints identically to Q8_0.
5. Evaluate validation: generate a candidate, check allowed edits, verify, then
   provide diagnostics for a bounded repair attempt. Freeze any model/budget choices.
6. Evaluate the final held-out test inputs once per fixed model; save paired results.
7. For another training round, harvest only verified **train-split** candidates.
   Retrain under a new run name; use validation, not test, to select improvements.

The guard wraps the benchmark's **Lynette AST `additions` checker**, not merely a
regex or a successful verifier exit. The local Rust `proof-guard` also compares
complete, scope-qualified AST signatures: Lynette alone erases proof signatures
and can miss proof-parameter/type/generic changes. The wrapper also freezes
non-function declarations/imports and allows only new **proof** functions,
preventing appended aliases or spec functions from shadowing names in contracts.
Together they preserve signatures, contracts, spec
definitions, executable behavior, and existing non-target items. A conservative
additional guard rejects newly introduced trust/bypass constructs and additional
attributes/macros. This can reject legitimate proofs (for example new trigger
attributes); rejected edits never count as solved. This is a defensive benchmark
filter, not a sandbox for adversarial arbitrary programs.

The reference preflight checks verifier compatibility independently of the LLM.
No-lemma inputs have no supplied answers, so their preflight is weaker. A pass
requires exit code zero **and** a nonempty verification summary with zero errors.
Already-verified inputs are excluded from synthesis credit. A zero-error message
with zero verified obligations is not a pass.

## What the pilot measures

The final configuration fixes a 64-example, 256-step, four-epoch LoRA budget; rank 8,
alpha 16, `q_proj`/`v_proj`, learning rate 0.0002, batch size 1, gradient clipping
1.0, and gradient checkpointing. The training context is 2,048 tokens.
Both evaluation stages use 16,384 context tokens, two sequential attempts,
temperature 0.2, seed 20261202, a 60-second verifier timeout, and a 240-second
inference timeout. Validation allows 8,192 new tokens per attempt
(`experiment.json`); final test allows 1,024 (`experiment-test.json`). The test
cap was fixed before generating any test outcomes to stay within the approved
two-hour pilot: its selected input programs contain only 79-342 tokens.
Both models receive the same budget within each stage; validation and test
scores have different output budgets and should not be pooled.
Four examples per suite are selected for
validation and test, round-robin by category, shortest-first within each category.
The admitted curriculum contains 32 algorithm and 32 systems examples. Diffy is
the largest training category (21 examples); MBPP, Storage, and Vest yielded no
admitted examples in this bounded curation. This is not uniform training coverage.

Algorithm tasks are split by a seeded 70/15/15 hash after normalized input/answer
duplicate grouping. Systems tasks are split **by benchmark project category** (6 train,
1 validation, 2 test), including their no-lemma variants: a reference file may
contain completed lemmas for other tasks from that project. The fixed manifest
contains 110/20/20 algorithm train/validation/test tasks, 639/63/147 systems tasks,
and 367/58/35 no-lemma tasks. No held-out reference answer is sent to the model.
Preflight reads answers only to validate the environment, separately from inference.
These are benchmark `project` IDs, not a transitive repository/dependency-family
split. AL and AC are related Anvil components and may share library proofs;
validation uses AC while AL is in training. The final test projects, IR and NO,
are absent from training. Shared libraries and semantic near-duplicates remain
limitations; do not claim fully repository-family-independent generalization.

Report **solve-within-two-attempts**, first-attempt solves, evaluated coverage,
setup errors, unsafe edits, invalid output, and exclusions. This is **not**
independent-sampling pass@2: attempt two sees feedback from attempt one.
Skipped selected tasks remain in the selected denominator; evaluated-only rates
are separately labeled. Do not extrapolate a shortest-first pilot to all tasks.
Exact normalized dedup does not remove all semantic near-duplicates; DeepSeek's
pretraining exposure to public benchmarks is unknown.

The two suites' upstream papers use different verifier commits. The pilot builds
both exact pins; using a recent single Verus release instead caused reference
failures because mutable-reference semantics changed. That preliminary setup and
warm-up adapter were discarded for the final grouped experiment; final SFT starts
from the original base weights. Training loss alone is not evidence of improved
proof synthesis.

An AST regression caught that proof-parameter preservation gap before final test
evaluation. The final training references were re-curated and the adapter was
retrained from base with the stricter wrapper. Preliminary adapters are not used
in the reported paired test.
Structural checks additionally forbid new imports, types, or spec helpers that
could change contract name resolution. The 24-example warm-up was expanded to
64 verified examples to use more of the approved local pilot budget.

An initial validation run also exposed overly strict response parsing: base
DeepSeek often wraps a single program in prose and a Rust fence. The final
protocol extracts exactly one unambiguous code block, but rejects multiple
programs, and still checks the AST and Verus. This adjustment was made on
validation before final test evaluation; the strict-format run is retained
separately in `runs/base-validation/`.

The first 4,096-context/1,024-output validation protocol excluded every selected
systems task. The final validation protocol uses the model's native 16,384-token context and
an 8,192-token output cap, allowing a complete systems file to be generated.
Selections and all settings were frozen again before final test evaluation.
Repairs can still exceed the context because they include the previous candidate;
the client provides its compact diff instead of duplicating the whole file.
Remaining exclusions are recorded, not silently truncated into apparently valid proofs.

## Reproduce from a clean checkout

Prerequisites: Apple Silicon macOS, Python 3.11, Rustup, a C++ compiler/Xcode command
line tools, Git, curl, and `uv`. CUDA/CPU use the same Python code but require
platform-appropriate PyTorch and Verus/Z3 installations; the download commands
below are specifically for this Mac. Allow roughly 20–30 GiB of **working disk**
for weights, Rust toolchains/builds, and exports. Downloaded data is smaller.
Do not remove or replace preexisting dependency directories.

### 1. Pin dependencies and install Python packages

```bash
git clone https://github.com/ggml-org/llama.cpp.git llama.cpp
git -C llama.cpp checkout ee4671584cbb7da8a281e7ee846c61083fb63f58
git clone https://github.com/verus-lang/verus.git verus
git -C verus checkout b067ab7991d470cf7decffcc73d447d62d50729a
git clone https://github.com/microsoft/verus-proof-synthesis.git verus-proof-synthesis
git -C verus-proof-synthesis checkout cbf9c0c6337b224fd8e5b7cb4e01ae65c0f98bc1
uv venv --python 3.11 .venv
uv pip install --python .venv/bin/python -r requirements.lock
```

`requirements.txt` documents direct dependencies; `requirements.lock` records the
exact installed versions, including transitive packages. Never install an
unbounded latest training stack when attempting a reproduction.

### 2. Build llama.cpp, Lynette, and the two Verus versions

```bash
.venv/bin/cmake -S llama.cpp -B llama.cpp/build \
  -DCMAKE_BUILD_TYPE=Release -DLLAMA_CURL=OFF -DLLAMA_BUILD_TESTS=OFF \
  -DLLAMA_BUILD_EXAMPLES=OFF -DLLAMA_BUILD_UI=OFF
.venv/bin/cmake --build llama.cpp/build \
  --target llama-server llama-quantize -j 6
rustup toolchain install 1.100.0 --profile minimal
cargo +1.100.0 build --release --locked --manifest-path proof-guard/Cargo.toml

mkdir -p .tools
git -C verus worktree add --detach ../.tools/verus-algo \
  33269ac6a0ea33a08109eefe5016c1fdd0ce9fbd
git -C verus worktree add --detach ../.tools/verus-systems \
  ddc66116aa7a844a9e19cc50922fe85c84b8b4a5
curl -fL --retry 2 \
  https://github.com/Z3Prover/z3/releases/download/z3-4.12.5/z3-4.12.5-arm64-osx-11.0.zip \
  -o .tools/z3.zip
unzip .tools/z3.zip -d .tools
cp .tools/z3-4.12.5-arm64-osx-11.0/bin/z3 .tools/verus-algo/source/z3
cp .tools/z3-4.12.5-arm64-osx-11.0/bin/z3 .tools/verus-systems/source/z3
(
  cd .tools/verus-algo/source
  rustup toolchain install
  source ../tools/activate
  CARGO_BUILD_JOBS=4 vargo build --release
)
(
  cd .tools/verus-systems/source
  rustup toolchain install
  source ../tools/activate
  CARGO_BUILD_JOBS=4 vargo build --release
)
git clone https://github.com/microsoft/verified-storage.git .tools/verified-storage
git -C .tools/verified-storage checkout f49f053ab6b28b54b9443503621abd476a58839a
(
  cd .tools/verified-storage/deps_hack
  cargo +1.88.0 build
)
```

Rustup installs the toolchain and compiler-development components specified by
each checkout (Rust 1.76.0 and 1.88.0). `vargo` does not accept the usual `-j` flag:
use `CARGO_BUILD_JOBS`. Storage's dependency crate is built explicitly with Rust
1.88.0; no source-project patch is necessary to build this crate alone on macOS.
`experiment.json` supplies its `-L dependency` and `--extern deps_hack` flags.
Neither benchmark nor its specifications are rewritten for a modern verifier.
The standalone guard uses Rust 1.100.0 and a separately committed `Cargo.lock`
pinning the compatible Verus parser; do not regenerate that lock against an
unbounded current Verus branch.

### 3. Download the pinned model and prepare data

```bash
HF_HUB_DISABLE_XET=1 .venv/bin/python - <<'PY'
from huggingface_hub import snapshot_download
snapshot_download(
    "deepseek-ai/deepseek-coder-1.3b-instruct",
    revision="e063262dac8366fc1f28a4da0ff3c50ea66259ca",
    local_dir="models/base",
    allow_patterns=["*.json", "model.safetensors", "LICENSE"],
)
PY
.venv/bin/python godel.py prepare
.venv/bin/python godel.py curate
.venv/bin/python godel.py select --split validation --out runs/validation-wide
.venv/bin/python godel.py select --split test --out runs/test-wide
```

Outputs are immutable by name: rerunning preparation/curation/selection into an
existing directory raises an error rather than replacing prior evidence. Use
new `--data`/`--out` paths for a new experiment.

Inspect `runs/curation-audited/audit.jsonl` and the selection `preflight.jsonl` before
interpreting scores. Oracle compatibility failures are setup errors, not failed
LLM proofs. The manifest inventories all 1,459 records, including skipped tasks.

### 4. Train and export both models

```bash
.venv/bin/python train.py
.venv/bin/python llama.cpp/convert_hf_to_gguf.py models/base \
  --outfile models/base-f16.gguf --outtype f16
llama.cpp/build/bin/llama-quantize models/base-f16.gguf models/base-q8.gguf Q8_0
.venv/bin/python llama.cpp/convert_hf_to_gguf.py models/lora-audited/merged \
  --outfile models/audited-trained-f16.gguf --outtype f16
llama.cpp/build/bin/llama-quantize models/audited-trained-f16.gguf models/audited-trained-q8.gguf Q8_0
```

`models/lora-audited/` retains the adapter, tokenizer, `loss.jsonl`, training settings,
example IDs, dataset hash, and the merged HF model. Non-finite loss/gradients fail
explicitly. An epoch-complete adapter is saved durably; an interrupted run without
`training.json` status `completed` is not a completed experiment.

### 5. Run validation, then the locked paired test

In one terminal, start the base server:

```bash
llama.cpp/build/bin/llama-server -m models/base-q8.gguf \
  --host 127.0.0.1 --port 8080 -c 16384 -ngl 99 --parallel 1 --no-webui
```

In a second terminal:

```bash
curl -f http://127.0.0.1:8080/health
.venv/bin/python godel.py evaluate --tasks runs/validation-wide/tasks.jsonl \
  --out runs/base-validation-audited --label base-validation --model-file models/base-q8.gguf
```

Stop that server with Ctrl-C. Start it again with
`-m models/audited-trained-q8.gguf` and the **same** other flags. Run:

```bash
.venv/bin/python godel.py evaluate --tasks runs/validation-wide/tasks.jsonl \
  --out runs/trained-validation --label trained-validation --model-file models/audited-trained-q8.gguf
.venv/bin/python godel.py compare --base runs/base-validation-audited \
  --trained runs/trained-validation --training models/lora-audited/training.json \
  --out results/validation
```

Freeze the experiment now. If validation motivates another training round, do it
before opening final test outcomes, under new run/checkpoint names. Restart each
server in turn and evaluate the **same** final test file:

```bash
# With the base server running:
.venv/bin/python godel.py --config experiment-test.json evaluate --tasks runs/test-wide/tasks.jsonl \
  --out runs/base-test --label base-test --model-file models/base-q8.gguf
# With the trained server running:
.venv/bin/python godel.py --config experiment-test.json evaluate --tasks runs/test-wide/tasks.jsonl \
  --out runs/trained-test --label trained-test --model-file models/audited-trained-q8.gguf
.venv/bin/python godel.py --config experiment-test.json compare --base runs/base-test \
  --trained runs/trained-test --training models/lora-audited/training.json \
  --out results/pilot
```

Stop the final server with Ctrl-C after the paired report is written.

The client checks `/props` against the requested GGUF path and records its SHA256,
server defaults, input selection hash, application/guard hashes, suite verifier/Z3 hashes and versions, and
source revisions. It uses the original HF tokenizer's chat template for both
models via llama.cpp's `/completion` endpoint, avoiding chat-template discrepancies.
Candidate source, complete responses, and verifier/guard diagnostics are saved
per task under each run. Inference accepts only loopback URLs.
Measure with one model server at a time and no concurrent training. A preliminary
concurrent run was stopped and retained separately, rather than allowing GPU
contention to bias the base model's timeout-limited score.

`compare` refuses mismatched tasks, verifier provenance, splits, or settings.
Hardware/backend floating-point differences mean the seed does not guarantee
bit-for-bit identical MPS/CUDA/CPU results. Reproduction means the pinned protocol
and auditable measured outcomes, not a promised numerical score.

### 6. Reproduce the separate training-set sanity check

This is a diagnostic, not a tuning round or a held-out score. Select the first
four admitted examples, reusing their verified curation preflight and removing
their answers from the inference input:

```bash
.venv/bin/python - <<'PY'
from collections import Counter
from pathlib import Path
from godel import read_jsonl, write_jsonl
target = Path("runs/train-sanity-tasks.jsonl")
if target.exists():
    raise FileExistsError(target)
rows = read_jsonl("runs/curation-audited/train.jsonl")[:4]
audit = {r["id"]: r for r in read_jsonl("runs/curation-audited/audit.jsonl")}
totals = Counter(r["suite"] for r in read_jsonl("data/local/inventory.jsonl"))
for r in rows:
    assert r["split"] == "train" and audit[r["id"]]["status"] == "accepted"
    assert audit[r["id"]]["input_verification"].get("errors", 0) > 0
    assert audit[r["id"]]["verification"]["status"] == "verified"
write_jsonl(target, [
    {**{k: v for k, v in r.items() if k != "output"},
     "suite_total": totals[r["suite"]], "preflight": "ready"}
    for r in rows
])
PY
# Start the trained server with the same flags as above, then:
.venv/bin/python godel.py --config experiment-test.json evaluate \
  --tasks runs/train-sanity-tasks.jsonl --out runs/trained-train-sanity \
  --label trained-train-sanity --model-file models/audited-trained-q8.gguf
```

Stop the server afterwards. The portable `results/train-sanity/` contains the
recorded summary, per-task verifier diagnostics, and provenance; the generated
proof source remains in `runs/trained-train-sanity/`.

## Extending beyond the pilot

Increase training examples/steps, context, and attempt budgets in a **new** config;
pass it before the subcommand: `godel.py --config larger.json select ...`.
Larger DeepSeek-Coder models can improve capability, but need new model revision,
tokenizer, RAM estimates, exports, and a fair baseline. Keep the test partition
frozen when tuning. Use `select --full --split test` to select **all held-out**
tasks rather than the shortest-first pilot; context/setup exclusions remain
visible. This is not all 999 official tasks: training-overlap tasks are withheld
from honest held-out evaluation. Evaluating `--split train` is allowed only as a
clearly labeled training diagnostic.

For verifier-guided rejection-sampling SFT, evaluate `select --full --split train`
with the current checkpoint, then:

```bash
.venv/bin/python godel.py harvest --tasks runs/train-search/tasks.jsonl \
  --run runs/train-search-eval --out data/verified-rollout-train.jsonl
.venv/bin/python train.py --train data/verified-rollout-train.jsonl \
  --out models/round-two
```

Create `runs/train-search` using `select` and `runs/train-search-eval` using
`evaluate` first. `harvest` rejects **any** held-out row, including unsuccessful
ones. It admits only candidates already accepted by both the guard and Verus;
failed proofs are not positive training targets. This optional additional loop
is implemented, but should not be reported as executed unless its artifacts exist.
The script restarts from the pinned base for each SFT round; combine curated and
harvested **train-only** examples explicitly if retaining the original curriculum.

To pursue full published-score reproduction, use an external training corpus with
no benchmark/project overlap and evaluate every official task with the paper's
protocol, dependencies, verifier pins, context, and budget. The provided pipeline
is a simple generate/repair baseline, **not** a reimplementation of AutoVerus's
multi-stage search or VeruSAGE's repository-level agents. Do not compare its two
attempts to their larger search budgets as equivalent experiments.

## Files and custom instructions

| File | Purpose |
|---|---|
| `experiment.json` | Fixed local pilot parameters and suite-specific verifier flags |
| `experiment-test.json` | Locked paired test protocol; only the output cap differs from validation |
| `godel.py` | Dataset splits, verified curation, selection, repair evaluation, harvesting, reports |
| `train.py` | Completion-only local LoRA training and merged export |
| `proof-guard/` | Signature-preserving Rust AST wrapper and locked parser dependencies |
| `AGENTS.md` | Custom instructions for reproducible, leakage-aware future runs |
| `requirements.lock` | Exact Python environment used locally |
| `results/pilot/` | Portable measured test results |
| `results/validation/` | Separately labeled validation comparison |
| `results/train-sanity/` | Training-set generation diagnostic, never held-out credit |
| `data/local/manifest.json` | Complete inventory counts, hashes, and split policy |
| `runs/` / `models/` | Ignored, persistent raw experiment evidence and checkpoints |

Run pipeline regressions with:

```bash
.venv/bin/python -m unittest discover -s tests -v
```

The AST integration checks require the built `proof-guard` binary. Respect the
upstream repositories' licenses and DeepSeek's model license. No hosted inference
API, paid API key, or third-party source upload is required.
