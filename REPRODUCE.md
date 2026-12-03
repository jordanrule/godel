# Reproducing the distributed-systems proof-search pilot

Results and the experiment's limitations are summarized in [README.md](README.md).
Run commands from the repository root. This is inference-only: no training,
adapter, hosted inference, or benchmark-answer retrieval.

## 1. Dependencies

Use Python **3.11+**; the harness uses only its standard library:

```bash
python3.11 -m venv .venv
.venv/bin/python -m verus_search --help
```

| Dependency | Pinned revision |
|---|---|
| `verus-proof-synthesis/` benchmark and Lynette | `cbf9c0c6337b224fd8e5b7cb4e01ae65c0f98bc1` |
| `llama.cpp/` inference runtime | `ee4671584cbb7da8a281e7ee846c61083fb63f58` |
| `.tools/verus-systems/` verifier | `ddc66116aa7a844a9e19cc50922fe85c84b8b4a5` |
| Verifier Rust toolchain | `1.88.0` |
| Z3 beside the verifier | `4.12.5` |
| Guard Rust toolchain | `1.100.0` |
| Guard parser | Exact Git revision in `proof-guard/Cargo.lock` |

```bash
git clone https://github.com/microsoft/verus-proof-synthesis.git
git -C verus-proof-synthesis checkout cbf9c0c6337b224fd8e5b7cb4e01ae65c0f98bc1
git clone https://github.com/ggml-org/llama.cpp.git
git -C llama.cpp checkout ee4671584cbb7da8a281e7ee846c61083fb63f58
cmake -S llama.cpp -B llama.cpp/build -DCMAKE_BUILD_TYPE=Release
cmake --build llama.cpp/build --config Release --target llama-server -j 4
```

Clone Verus to `.tools/verus-systems/`, check out its pin above, and follow its
[pinned build guide](https://github.com/verus-lang/verus/blob/ddc66116aa7a844a9e19cc50922fe85c84b8b4a5/BUILD.md)
to install its required Rust toolchain, obtain Z3 4.12.5, and build a release
verifier with `vargo`. The configured binary is
`.tools/verus-systems/source/target-verus/release/verus`. Adjust the config if
necessary; changing verifier/library versions defines a different experiment.

Build the AST guard after the benchmark checkout; its Lynette dependency is a
local path into that checkout:

```bash
cargo +1.100.0 build --release --locked --manifest-path proof-guard/Cargo.toml
.tools/verus-systems/source/target-verus/release/verus --version
.tools/verus-systems/source/target-verus/release/z3 --version
```

Do not regenerate the Cargo lockfile against current Verus upstream. The
harness checks Verus/Z3 versions and records binary hashes. Verification uses
the adjacent pinned Z3 explicitly, not an arbitrary `VERUS_Z3_PATH`.

## 2. Obtain the exact model

The measured configuration uses **DeepSeek-R1-Distill-Qwen-7B**, quantized
**Q4_K_M**, with the same model doing both planning and coding/repair.
Qwen3-Coder is not required.

| Artifact | Value |
|---|---|
| GGUF repository | `bartowski/DeepSeek-R1-Distill-Qwen-7B-GGUF` |
| GGUF repository revision | `361004151d4f4f6b446dc5e6d46fbf4422a80d5f` |
| File | `DeepSeek-R1-Distill-Qwen-7B-Q4_K_M.gguf` |
| Size | 4,683,073,504 bytes (4.36 GiB) |
| SHA256 | `731ece8d06dc7eda6f6572997feb9ee1258db0784827e642909d9b565641937b` |

Review the model publisher's license and upstream DeepSeek/Qwen license terms.
This is a third-party quantization identified by its exact bytes; the model ID
is a label, not a cryptographic attestation of the model's training ancestry.
No repository CLI command downloads weights automatically.

```bash
mkdir -p models
curl -fL \
  'https://huggingface.co/bartowski/DeepSeek-R1-Distill-Qwen-7B-GGUF/resolve/361004151d4f4f6b446dc5e6d46fbf4422a80d5f/DeepSeek-R1-Distill-Qwen-7B-Q4_K_M.gguf?download=true' \
  -o models/DeepSeek-R1-Distill-Qwen-7B-Q4_K_M.gguf
shasum -a 256 models/DeepSeek-R1-Distill-Qwen-7B-Q4_K_M.gguf

.venv/bin/python -m verus_search lock-model \
  --file models/DeepSeek-R1-Distill-Qwen-7B-Q4_K_M.gguf \
  --id deepseek-ai/DeepSeek-R1-Distill-Qwen-7B \
  --endpoint http://127.0.0.1:8080 --context 16384 \
  --out models/r1.profile.json
```

`lock-model` hashes an existing local file. It refuses to overwrite a profile.
On the original machine this was the only weight download, within an approved
8 GiB allowance.

## 3. Serve locally

Use the **absolute path** to the same GGUF file and leave this process running
in another terminal:

```bash
llama.cpp/build/bin/llama-server \
  -m /absolute/path/to/godel/models/DeepSeek-R1-Distill-Qwen-7B-Q4_K_M.gguf \
  --alias deepseek-ai/DeepSeek-R1-Distill-Qwen-7B \
  --host 127.0.0.1 --port 8080 \
  --ctx-size 16384 --parallel 1 --no-context-shift --jinja -ngl 99 \
  --reasoning-format deepseek --reasoning-budget 384
```

```bash
curl -fsS http://127.0.0.1:8080/health
```

The pilot ran on Apple Silicon with **36 GiB unified memory** and Metal GPU
offload. The server checks its pinned build, GGUF hash/path, alias, context and
single-slot setup. Exact server properties/template and platform are in the
run provenance.

The client uses llama.cpp's `/apply-template`, `/tokenize` and chat-completions
endpoints; there is no separate tokenizer. All roles use a user message with
the model's embedded template. HTTP proxies and redirects are disabled.
Raw final/reasoning content is retained; `</think>` separates reasoning from
final JSON. A 384-token thinking budget reserves room for a final answer inside
the 1,536-token output cap; it is an intentional inference constraint.
Nonfinal/truncated responses are rejected, not executed.

## 4. Freeze tasks and library

```bash
.venv/bin/python -m verus_search select \
  --per-family 4 --seed 20261203 --out data/ds-r1-12
.venv/bin/python -m verus_search index \
  --config configs/r1-pilot.json --out data/library
```

The selected-task file hash must be:

```text
75865f933a9e418921937f3e4db8b3437c12bd6c7ff00ece3d40fd8d9f1b5fad
```

The primary pool is 314 original distributed-system tasks: 167 Anvil (AL and AC
are one family), 118 IronKV, and 29 Node Replication. The seeded selection takes
four per family. Selection reads only unverified `tasks/*.rs`, not answer JSON
or source-project solutions. No-lemma overlaps and other domains are excluded.
The public, previously explored benchmark is conservatively labeled **exposed
development data**. Unknown model pretraining contamination remains possible.

The pinned library index contains 608 exported `vstd` signatures/contracts from
an allowlist of sequence/set/map/multiset/arithmetic modules. No proof bodies
or benchmark answers are retrieved. Parser, source and verifier hashes are
checked when loading the index.

For a fresh reproduction use new selection/index directories if these already
exist, and point a copied config's `library` field to the new index. Do not edit
a frozen manifest or overwrite an experiment to improve its result.

## 5. Run the comparisons

```bash
.venv/bin/python -u -m verus_search run \
  --config configs/r1-pilot.json --selection data/ds-r1-12 \
  --out results/r1-ds12-reproduction
```

The first pass exposed a protocol bottleneck: no neural proposal passed the
guard and reached Z3. It is retained, not replaced by a silently tuned rerun.
An **exploratory follow-up**, on exactly the same model/tasks/seed, uses final
JSON schemas and a shorter 60-second ceiling to fit the original total
two-hour authorization:

```bash
.venv/bin/python -u -m verus_search run \
  --config configs/r1-constrained.json --selection data/ds-r1-12 \
  --out results/r1-ds12-constrained-reproduction
```

Final-answer schemas constrain the planner/hierarchy shape, enumerated
positive planner priors, and JSON string escaping. Edit-mode decoding selects
one exact unique source anchor (1-4 lines, at most 1,024 characters, or the full
source when at most 8,192 characters). Reasoning before the final answer is
still unconstrained. This narrows the allowed edit representation; the
assembled source must pass the same original-contract guard and full verifier.
Schema validity alone is never proof credit.

The follow-up was designed after observing first-pass failures. It is **not an
independent held-out evaluation or an isolated decoder ablation**: implementation,
output constraints, and wall/request ceilings changed together. Compare search
methods *within* each pass; do not pool their scores or attribute cross-pass
changes solely to decoding.

The first pass's exact Python and guard sources are preserved under
`results/r1-ds12/implementation/`, matching its provenance hashes. Reproduce
that pass using those sources rather than assuming the current implementation
is byte-identical. The current implementation also leaves constrained decoding
off unless the config explicitly enables it.

For an exact first-pass source replay, after setting up the tools/model/data,
use an isolated directory and reuse the built tools via symlinks:

```bash
ROOT="$PWD"
REPLAY=$(mktemp -d)
cp -R "$ROOT/results/r1-ds12/implementation/verus_search" "$REPLAY/verus_search"
ln -s "$ROOT/proof-guard" "$REPLAY/proof-guard"
ln -s "$ROOT/.tools" "$REPLAY/.tools"
ln -s "$ROOT/models" "$REPLAY/models"
ln -s "$ROOT/data" "$REPLAY/data"
(
  cd "$REPLAY" &&
  "$ROOT/.venv/bin/python" -m verus_search run \
    --config "$ROOT/configs/r1-pilot.json" \
    --selection "$ROOT/data/ds-r1-12" \
    --out "$ROOT/results/r1-ds12-exact-replay"
)
```

Both passes' snapshots include the guard source and lockfile; its compiled
binary is shared and unchanged between the two measurements. Rebuilding on a
different platform may change binary hashes, so rebuild its library index too.

The default is four neural methods plus a separate model-free control:
`bestfs mcts best-of-n hierarchical typed-library`. Both model roles resolve to
`models/r1.profile.json`. Tasks/methods execute sequentially in a seeded,
shuffled schedule; each starts from the original input with its own cache.

**Per-task, per-method ceilings** in `configs/r1-pilot.json`:

| Limit | Value |
|---|---:|
| Wall time | 105 seconds |
| Planner + coder call attempts | 8 |
| Generated tokens total, including reasoning | 12,288 |
| Generated tokens per call | 1,536 |
| Verifier invocations, including original/helper checks | 16 |
| Request timeout / verifier timeout | 100 / 10 seconds |
| Alternatives, N, or maximum extracted helpers | 3 |
| Maximum BestFS/MCTS edit depth | 4 |
| Repairs after initial whole-file/helper/integration attempt | 1 |
| MCTS rollout depth / UCT exploration | 1 / sqrt(2) |
| Temperature / top-p / top-k | 0.6 / 0.95 / 40 |
| Min-p / repetition / presence / frequency penalties | 0 / 1 / 0 / 0 |

`configs/r1-constrained.json` changes only the implementation's final-answer
schema flag and the wall/request ceilings to **60 / 55 seconds**; all other
listed limits are retained. The final JSON schema uses enumerated prior values
because the runtime grammar does not enforce arbitrary floating-point bounds.

The original authorization was **two hours total**, including download/setup,
for 12 tasks. These deliberately shallow limits fit that cap; this is not a
high-budget estimate of model capability. Equal ceilings do not imply equal
actual cost. Methods can stop early on invalid output or exhausted branches.
Any tuning based on selected outcomes must remain explicitly labeled
development work, as the constrained follow-up is here.

Model loading, GGUF hashing and provenance setup precede per-task timing.
Artifact writes and local template/count requests are included in wall time.
Requests with unknown output usage reserve the requested token cap; locally
detected context overflows generate zero tokens. Oversized tasks are not
silently truncated or replaced. HTTP cancellation may not instantly stop GPU
work. Verifier timeouts kill the owned Verus/Z3 process group.

## 6. Search and integrity semantics

- **BestFS:** global queue; priority is
  `-product(normalized_action_priors) + 0.05*depth - 0.1*verifier_quality`.
- **MCTS:** UCT selection, one-child expansion, bounded rollout, reward
  backpropagation. Rewards are full solve 1, proof failure 0.2, compiler failure
  0.05, otherwise 0. No trained value model is required.
- **Best-of-N + repair:** plan distinct whole-file approaches, generate/repair
  each trajectory, restart each alternative from the original.
- **Hierarchical:** plan an acyclic helper DAG, prove helpers individually with
  `--verify-root --verify-function godel_subgoal_N`, freeze established helper
  ASTs, then integrate and verify the unrestricted original file.
- **Typed-library control:** enumerate type-compatible available lemma calls;
  no shared pre-solve inflates the neural methods' scores.

These are source-edit searches, not interactive tactic states. An edit may add
several proof statements. Scheduling quality is not partial proof credit or a
distance to a completed proof.

Every candidate must preserve executable code, all original signatures,
contracts/specs, declarations/imports/attributes and trusted boundaries.
The AST guard is conservative, not an adversarial sandbox. **Only a full-file,
guarded Verus pass with exit code 0, nonzero obligations and zero errors is a
solve.** Helper-only passes are never counted as solved tasks.

All 12 selected tasks remain in the denominator, including unsupported
library surfaces, context overflows, already-verified inputs, timeouts,
compiler errors and invalid model output. Search/repair success is not
independent-sampling pass@k or a published whole-suite reproduction.

## 7. Results, graphs, and validation

The run writes an automatic `report/`. Regenerate into a **new** directory:

```bash
.venv/bin/python -m verus_search report \
  --runs results/r1-ds12 --out results/r1-ds12-report-copy
.venv/bin/python -m verus_search report \
  --runs results/r1-ds12-constrained --out results/r1-ds12-constrained-report-copy
.venv/bin/python -m unittest discover -s tests -v
```

Do not pass both experiment directories to one compatibility-checked
comparison: their code, decoder and ceilings intentionally differ.

Reports include CSV/JSON, per-family results, costs, solve-versus-model-call
curves, search-work plots, and per-task trajectory SVGs linked by `traces.md`.
Raw candidates, prompts/responses/reasoning, checker diagnostics and timestamped
`events.jsonl` remain beside each task summary. `proof.rs` exists only for a
full-file success. `search.first_solve` is null for unsolved tasks; they are not
assigned an invented iterations-to-solve value.

Policy iterations mean different things: BestFS frontier expansions, MCTS
tree/rollout cycles, best-of-N restarts, hierarchical helper/integration
attempts, or library candidates. Use model/verifier calls as common cost axes.
Extra sibling attempts count additional proposals from the same source,
including invalid/duplicate attempts, not unique valid tree children.

Reports reject incomplete or incompatible selections, code/library/verifier
hashes, seeds or budgets. Model-role changes must be explicitly identified.
Hardware/runtime floating-point behavior can affect output despite fixed seeds.

Tests use deterministic search graphs, local HTTP fixtures, and small synthetic
Verus goals; real-tool fixtures are skipped if their binaries are absent.
They do not download models. The raw measured run records its exact source
hashes so a later implementation change cannot silently redefine old results.
