# Reproducing local distributed-systems proof search

Results and the experiment's limitations are summarized in [README.md](README.md).
Run commands from the repository root. This is inference-only: no training,
adapter, hosted inference, or benchmark-answer retrieval.

## Current Qwen3-Coder iteration

**Status: the frozen 18-task comparison and the improvement ladder completed.**
The canonical ladder is [results/qwen-improvements18-v5](results/qwen-improvements18-v5/report.md)
(0-1 solves per arm) and the model-free `template-search` run is
[results/qwen-template18-v1](results/qwen-template18-v1/report/report.md) (0/18);
rerun with new output names only.

Direct generation solved 1/18; Best-of-N and restart-repair each solved 0/18.
See the [run catalog](results/qwen-stratified18-v2/README.md) and
[automatic report](results/qwen-stratified18-v2/report/report.md).
The exact model, pinned verifier/Z3, guard, runtime, benchmark inputs, and
contract index are present. The loopback server was restarted from the restored
files and left running with user approval. The first generated synthetic attempt
failed logically; a separate explicitly guided fixture passed full verification.
See the [restoration catalog](results/local-environment-restoration/README.md).

```bash
python3 -m verus_search doctor \
  --config results/qwen-improvements18-v3/base-config.json
```

`doctor` validates tool hashes/versions, the library index, model bytes, server
identity, and actual per-slot context without generating or evaluating proofs.
It fails rather than claiming readiness when a dependency is missing.

Use the dependency revisions in the table below. Once those local tools and
the exact Qwen GGUF are restored, check the model against the measured identity:

| Model artifact | Value |
|---|---|
| ID | `Qwen/Qwen3-Coder-30B-A3B-Instruct` |
| Quantization | `Q4_K_M` |
| GGUF repository / revision | `unsloth/Qwen3-Coder-30B-A3B-Instruct-GGUF` / `b17cb02dd882d5b6ab62fc777ad2995f19668350` |
| File size | 18,556,689,568 bytes (17.3 GiB) |
| SHA256 | `fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad` |

The restored download matches the historical Qwen profile's hash. Model changes
define a separate comparison. Do not silently substitute another quantization
or a hosted endpoint. Review upstream Qwen and quantization publisher license
terms before obtaining weights.

On a new machine, an explicitly authorized download can use:

```bash
mkdir -p models
curl -fL --retry 3 \
  'https://huggingface.co/unsloth/Qwen3-Coder-30B-A3B-Instruct-GGUF/resolve/b17cb02dd882d5b6ab62fc777ad2995f19668350/Qwen3-Coder-30B-A3B-Instruct-Q4_K_M.gguf?download=true' \
  -o models/Qwen3-Coder-30B-A3B-Instruct-Q4_K_M.gguf
echo 'fadc3e5f8d42bf7e894a785b05082e47daee4df26680389817e2093056f088ad  models/Qwen3-Coder-30B-A3B-Instruct-Q4_K_M.gguf' \
  | shasum -a 256 -c -
```

Do not overwrite a completed local model. Budget disk space for both the weights
and build tools, plus a reserve. A server holding deleted weights can retain
their disk storage until it exits; restoring the same pathname does not release
that old mapping. Restart only the identified owned server with approval, never
kill unrelated processes or remove unrelated files to make room.

Serve the restored file with the pinned llama.cpp build:

```bash
llama.cpp/build/bin/llama-server \
  -m "$PWD/models/Qwen3-Coder-30B-A3B-Instruct-Q4_K_M.gguf" \
  --alias Qwen/Qwen3-Coder-30B-A3B-Instruct \
  --host 127.0.0.1 --port 8081 \
  --ctx-size 65536 --parallel 4 --no-context-shift --jinja -ngl 99
```

Do not start a second server over an existing process. Reuse an existing one
only if its model, build, and slot properties match. The client requires
`/props` and `/slots`; enable the slots endpoint if disabled in your server.
**65,536 is the total server context here: each of four slots has 16,384 tokens.**
The locked profile records the per-slot value. Inference admission is limited
to two concurrent calls by the iteration config even though the server has four
slots; this limit is shared by planner/coder clients using the same endpoint
within this run, not by unrelated processes.

Check the restored GGUF's SHA256 against the table before locking it. `lock-model`
records the actual local bytes; it does not itself enforce the historical hash.

```bash
shasum -a 256 models/Qwen3-Coder-30B-A3B-Instruct-Q4_K_M.gguf
python3 -m verus_search lock-model \
  --file models/Qwen3-Coder-30B-A3B-Instruct-Q4_K_M.gguf \
  --id Qwen/Qwen3-Coder-30B-A3B-Instruct \
  --endpoint http://127.0.0.1:8081 --context 16384 --slots 4 \
  --out models/qwen3-coder-p4.profile.json
```

Profiles, selections, indexes, and runs refuse overwrites. If any named output
already exists, inspect it; use a new name and a copied config rather than
mutating frozen artifacts.

### Representative sample and bounded comparison

Freeze **18 exposed development tasks**: six from each project family, two
randomly selected from each family's short/middle/long input-length rank thirds.
AL and AC remain one Anvil family; IR and NO are the other two. There is no
input-length exclusion. Context/setup failures stay in the denominator.
Equal family weighting is intentional for practical coverage, not an estimate
of the full pool's task-weighted solve rate. Length is a coverage proxy, not a
verified difficulty measure; a new seed is not a new held-out set.

The selection is frozen in `data/ds-qwen-stratified18-v2/`; its task-file SHA256 is
`8bf668a83ee196b2fea27a80e732837f39bf4d04c86e8f8930525e1b6b327be5`.
Its 18 source files range from 204 to 202,201 characters; long inputs are retained.
Selection reads only pinned unverified `tasks/*.rs`, never answer JSON or
source-project reference proofs.

```bash
python3 -m verus_search select \
  --per-family 6 --stratify-length --seed 20261207 \
  --out data/ds-qwen-stratified18-v2
python3 -m verus_search index \
  --config configs/qwen-iterate.json --out data/library-qwen-iterate
python3 -u -m verus_search run \
  --config configs/qwen-iterate.json \
  --selection data/ds-qwen-stratified18-v2 \
  --out results/qwen-stratified18-v2 \
  --methods direct best-of-n restart-repair
```

Selection, indexing, and the comparison above have completed in this checkout.
Do not repeat them into the same immutable output directories. An authorized
repeat must use a new named run directory without changing the frozen selection
or settings; do not overwrite or repair an existing result in place.

| Per-task/method ceiling | Value |
|---|---:|
| Wall time | 180 seconds |
| Planner + coder call attempts | 6 |
| Generated tokens total / per coder call | 12,000 / 2,000 |
| Per planner call | 600 tokens |
| Verifier invocations, including original checks | 8 |
| Request timeout / verifier timeout | 120 / 15 seconds |
| Restarts / repairs per restart | 3 / 1 |
| Workers / in-flight inference calls | 2 / 2 |

All three methods share the same model, contracts, guidance, context policy, and
ceilings. `direct` intentionally stops after one coder call; it has no planner
or repair but is **not** a raw model baseline because guidance/contracts remain
enabled. `best-of-n` retains the planner-based baseline. `restart-repair` spends
no planner calls: it tries direct, quantified/witness, and structural approaches
from the original source, with one failure-class-specific repair apiece. It
carries bounded diagnostics from prior restarts, so samples are not independent.
Error counts are never treated as proof distance.

The maximum summed task search allowance is 18 x 3 x 180 = **9,720 seconds
(162 task-minutes)**. Two workers can overlap work, but this is not a guaranteed
81-minute end-to-end ceiling; setup, reporting, and serving contention add cost.
No budget or full-suite expansion is automatic.

The new config disables example retrieval and uses only pinned vstd contracts,
queried by the current target/diagnostics. Local context keeps complete items
through transitive lexical dependency closure, including imports and unknown
items conservatively. This is not a Rust semantic dependency analyzer. A required
item exceeding the explicit character ceiling, or a full rendered prompt
exceeding the actual token context, produces `context_limit` rather than a
truncated task or a replacement task.

Prompt-prefix caching is enabled for faster repeated prefill. Task events retain
queue/request timings and failure stages. A timeout at the task deadline is
`wall_time`; an earlier request timeout is `request_timeout`. Unknown generated
usage reserves the output cap, while known pre-generation timeouts reserve zero.
Timed-out calls are not automatically retried; HTTP cancellation need not
instantly stop GPU work. Admission control is a per-run bound, not a guarantee
that a shared server has no other clients.

Runs retain source snapshots, raw prompts/responses/reasoning, candidates, guard
checks, diagnostics, timestamps, role-specific usage, and an automatic report.
Completed tasks are persisted in completion order without waiting behind a
slow earlier task. A solve still requires the unchanged original-file guard
and unrestricted full-file Verus success with nonzero obligations.

```bash
python3 -m unittest discover -s tests -v
```

The historical failure audit and initially blocked validation are cataloged in
[results/qwen-iteration-v2/](results/qwen-iteration-v2/README.md). Subsequent
successful dependency restoration and real synthetic validation are cataloged in
[results/local-environment-restoration/](results/local-environment-restoration/README.md).
These code/config/context changes define a new development comparison, not
an isolated decoder, cache, or search-policy ablation of the older runs.

### One-component improvement ladder

`configs/qwen-improvements.json` defines an opt-in cumulative ladder on the
**same frozen 18 inputs**, model, seed, verifier, context ceiling, and per-task
ceilings above:

| Arm | Addition to the previous arm |
|---|---|
| `control` | No experimental features; retains the original prompt/retrieval policy |
| `compiler` | Deterministic diagnostic-specific repair guidance |
| `context` | AST declaration extraction; dependency proof/exec contracts without bodies |
| `retrieval` | Joint parameter-type matching, operator/obligation ranking, solver guidance |
| `adaptive` | Direct-matching initial attempt; fresh approach on duplicate/repeated failures |

Both `direct` and `restart-repair` run in every arm. Planner-based Best-of-N is
not repeated in this ladder: the comparison targets the simpler planner-free
policy rather than spending another third of the experiment on planning.
No support model or training is introduced. Adjacent arms add one component;
later effects are conditional on earlier additions, not isolated global effects.

```bash
# On a new checkout only: never replace an existing named index.
python3 -m verus_search index \
  --config configs/qwen-iterate.json --out data/library-qwen-improvements-v3
python3 -m unittest discover -s tests -v
python3 -u -m verus_search experiment \
  --plan configs/qwen-improvements.json --out results/NEW-IMMUTABLE-LADDER
```

The new index contains the same exported pinned vstd contracts, but records the
updated guard binary. An older index deliberately fails provenance validation
with a rebuilt guard; do not mutate a historical index to bypass that check.
The doctor command above uses the resolved base config saved by this ladder,
not the old config's incompatible index. The checked-in selection and result
directories must not be overwritten.

The maximum is five arms x two methods x 18 tasks = **180 task/method attempts**;
per-task ceilings are unchanged. The experiment checks code/library/model/
verifier/selection provenance between arms and refuses a combined report until
every arm is complete. It revalidates saved reports against raw per-task results
and rejects stale or mismatched evidence. Do not edit Python/Rust sources during
a measurement. Each arm retains its own implementation snapshot and report;
the root report compares, but never pools, changed feature settings.

Real synthetic fixtures in `tests/test_improvements.py` cover type mismatches,
missing/invalid triggers, nested generic capture, sequence/set equality,
quantified membership, and nonlinear arithmetic. Scripted repairs exercise the
actual immutable-original guard and pinned verifier; they are regression tests,
not evidence that the model learned or improved. Typed retrieval returns only
indexed names/signatures whose parameter types can be jointly matched to target
parameters. This conservative heuristic is not Rust name resolution or a proof
that a suggested lemma's preconditions hold; generated calls still need Verus.

AST extraction preserves spec bodies, declarations, imports, attributes, and
impl/module scope, and follows conservative identifier references between AST
declarations. It is not semantic Rust dependency resolution. Prompt-only empty
stubs are explicitly labeled and never verified as candidates. Required context
either fits completely or produces `context_limit`; no selected task is dropped.
The two large Anvil inputs still exceed 32,000 characters after compaction.

Generated-candidate validity excludes original-input checks and repeated cached
sources. Reports separately retain proposals, duplicates, diagnostic patterns,
compiler/parse/integrity outcomes, model-role usage, verifier calls, summed task
seconds, and per-arm elapsed search time. Logical-check counts include verifier
timeouts; they are pipeline-validity diagnostics, not partial proof credit or
independent-sampling pass@k.

## Hosted iteration (OpenRouter)

**Status: backend implemented and unit-tested; no hosted benchmark run yet.**
The project owner authorized hosted inference for faster, phone-driven
iteration. `configs/qwen-openrouter.json` keeps every `qwen-iterate` limit and
selection, and swaps only the model serving for
`configs/profiles/qwen3-coder-30b-openrouter.json`:

| Setting | Value |
|---|---|
| Model slug | `qwen/qwen3-coder-30b-a3b-instruct` |
| Pinned provider | `amazon-bedrock` (the only provider listed in December 2026) |
| Quantization reported by OpenRouter | `unknown` (pinned; a change fails startup) |
| Context | 262,144 tokens (must equal the provider listing) |
| Sampling sent | temperature from limits, `top_p` 0.95, `top_k` 40 |
| Not sent (unsupported by the provider) | `seed`, `min_p`, repetition/presence/frequency penalties |
| Routing | `only`/`order` = provider, `allow_fallbacks: false`, `require_parameters: true`, `data_collection: deny`, `transforms: []` |
| Price at listing | $0.15 / $0.60 per million input / output tokens |

What differs from local llama.cpp, and is recorded rather than hidden:

- **A separate comparison.** Different weights precision, chat-template rendering
  and sampler. Never pool hosted with local results or compare them as one ladder.
- **No seeds.** The provider does not honor `seed`, so reruns are not
  reproducible draws; `seed_honored: false` is recorded in run provenance.
- **Context.** The provider applies the chat template and counts tokens. An
  over-length prompt is rejected (zero generation) and becomes `context_limit`;
  nothing is truncated. The character slice ceiling still binds first.
- **Accounting.** Provider `prompt_tokens`/`completion_tokens` (and `cost`) are
  recorded per call. Rate-limit/5xx retries are not model calls; they are
  logged under `client.retries` and still consume the task's wall time.
- **Provenance.** Startup records the provider's endpoint listing (quantization,
  context, supported parameters) instead of a GGUF hash and server commit.
  Any response served by another provider is an inference error.

The API key is never stored in the repository. Set `OPENROUTER_API_KEY`, or in
a Claude Code cloud environment save it as a network secret for `openrouter.ai`
(the profile's `proxy_credential: true` sends a placeholder the proxy replaces).

```bash
python3 -m verus_search doctor --config configs/qwen-openrouter.json
python3 -m verus_search index \
  --config configs/qwen-openrouter.json --out data/library-qwen-iterate
python3 -u -m verus_search run \
  --config configs/qwen-openrouter.json \
  --selection data/ds-qwen-stratified18-v2 \
  --out results/<new-hosted-run-name> --methods direct restart-repair
```

A restart-repair arm on the 18-task sample is roughly 80 calls of about 10k
input tokens, i.e. on the order of $0.15 at the listed price.

## Historical protocol pilots

The remaining sections describe the archived protocol-development pilots.
Their model identities and source snapshots are historical provenance, not
the model recommendation for current work.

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
