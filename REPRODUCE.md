# Running Gödel

[README.md](README.md) summarizes the goal, current status and results. Run
every command from the repository root with Python 3.11+ (standard library only).
Inference is hosted (OpenRouter); Verus, Z3 and the AST guard run locally.

## 1. Pinned tools

| Dependency | Pin |
|---|---|
| `verus-proof-synthesis/` benchmark inputs and Lynette parser | `cbf9c0c6337b224fd8e5b7cb4e01ae65c0f98bc1` |
| `.tools/verus-systems/` Verus | `ddc66116aa7a844a9e19cc50922fe85c84b8b4a5` (reports `0.2025.09.11.ddc6611`) |
| Verus Rust toolchain | `1.88.0` |
| Z3, next to the Verus binary | `4.12.5` |
| Guard Rust toolchain | `1.100.0`; parser revision in `proof-guard/Cargo.lock` |

These directories are git-ignored build inputs. To build them on Linux or macOS:

```bash
git clone https://github.com/microsoft/verus-proof-synthesis.git
git -C verus-proof-synthesis checkout cbf9c0c6337b224fd8e5b7cb4e01ae65c0f98bc1
mkdir -p .tools
git clone https://github.com/verus-lang/verus.git .tools/verus-systems
git -C .tools/verus-systems checkout ddc66116aa7a844a9e19cc50922fe85c84b8b4a5
rustup toolchain install 1.88.0 --profile minimal -c rustfmt -c rustc-dev -c llvm-tools
rustup toolchain install 1.100.0 --profile minimal
(cd .tools/verus-systems/source && ./tools/get-z3.sh \
  && bash -c 'source ../tools/activate && vargo build --release')
cargo +1.100.0 build --release --locked --manifest-path proof-guard/Cargo.toml
```

Build the guard in a shell that has **not** sourced Verus's `activate`, which
replaces `cargo`. A fresh build takes roughly 15–20 minutes on four cores.
In a Claude Code cloud environment, save these steps as the environment's setup
script (prefixed with `cd godel`) so every new session starts ready.

The harness checks Verus/Z3 versions and records binary hashes. Verification
always uses the adjacent pinned Z3. Changing the verifier or library version
defines a different experiment.

## 2. Hosted model access

The run config `configs/qwen-openrouter.json` points both roles (planner and
coder) at `configs/profiles/qwen3-coder-30b-openrouter.json`:

| Setting | Value |
|---|---|
| Model ID / slug | `Qwen/Qwen3-Coder-30B-A3B-Instruct` / `qwen/qwen3-coder-30b-a3b-instruct` |
| Pinned provider | `amazon-bedrock`, the only provider listed in December 2026 |
| Quantization reported | `unknown` (pinned; a change fails startup) |
| Context | 262,144 tokens (must equal the provider listing) |
| Sampling sent | temperature from the config limits, `top_p` 0.95, `top_k` 40 |
| Not sent (unsupported by the provider) | `seed`, `min_p`, repetition/presence/frequency penalties |
| Routing | `only`/`order` = provider, `allow_fallbacks: false`, `require_parameters: true`, `data_collection: deny`, `transforms: []` |
| Price at listing | $0.15 / $0.60 per million input / output tokens |

Provide the API key in one of two ways, and never commit it:

- set `OPENROUTER_API_KEY`, or
- in a Claude Code cloud environment, save it as a network secret for
  `openrouter.ai`. The profile's `proxy_credential: true` sends a placeholder,
  which the proxy replaces.

Startup lists the model's provider endpoints and refuses to run if the pinned
provider is missing or ambiguous, or if its quantization or context changed, or if any
sampling parameter we send is unsupported. The listing is recorded in run
provenance. A response served by any other provider is an inference error.

What this means for measurements:

- **No seeds.** Repeats are fresh samples, not reproducible draws. Provenance
  records `seed_honored: false`. Use several repeats per task for comparisons.
- **No truncation.** The provider applies the chat template and counts tokens.
  Over-length prompts are rejected before generation and become
  `context_limit`. The character slice ceiling (`rag.slice_chars`) usually
  binds first. Outputs that hit `max_tokens` are rejected as invalid.
- **Accounting.** Per-call provider `prompt_tokens`, `completion_tokens` and
  `cost` are stored in `events.jsonl`. Rate-limit and 5xx retries are not model
  calls; they are logged under `client.retries` and still consume task time.
- **Separate comparisons.** A model, provider or quantization change starts
  a new comparison. Historical locally served runs are never pooled with
  hosted runs.

## 3. Tasks and library

The frozen selection `data/ds-qwen-stratified18-v2/` holds 18 tasks: six per
family, two from each family's short/middle/long input-length thirds, with no
size filter (204 to 202,201 characters). Its `tasks.jsonl` SHA256 is
`8bf668a83ee196b2fea27a80e732837f39bf4d04c86e8f8930525e1b6b327be5`.
Selection reads only unverified `tasks/*.rs`, never answer files or
source-project proofs. AL and AC form one Anvil family; no-lemma variants and
non-systems tasks are excluded. The primary pool has 314 tasks: 167 Anvil,
118 IronKV and 29 Node Replication.

`data/library-qwen-iterate/` indexes 608 exported vstd signatures and contracts
(sequence, set, map, multiset and arithmetic modules), never proof bodies or
benchmark answers. The index records parser, source and verifier hashes, and
loading fails if they differ from the local build. To create a new selection or
index, always write to a **new** directory:

```bash
python3 -m verus_search select --per-family 6 --stratify-length \
  --seed <new-seed> --out data/<new-selection>
python3 -m verus_search index --config configs/qwen-openrouter.json \
  --out data/<new-library>
```

A new seed over the same public benchmark is still exposed development data,
not a held-out set.

## 4. Running methods

```bash
python3 -m verus_search doctor --config configs/qwen-openrouter.json
python3 -m unittest discover -s tests -v
python3 -u -m verus_search run --config configs/qwen-openrouter.json \
  --selection data/ds-qwen-stratified18-v2 --out results/<new-run-name> \
  --methods direct restart-repair best-of-n bestfs mcts hierarchical template-search
```

`doctor` validates tool versions and hashes, the library index and the pinned
provider without generating anything. Output directories are immutable: a run
refuses to start if its directory exists.

Per-task, per-method ceilings in `configs/qwen-openrouter.json`:

| Ceiling | Value |
|---|---:|
| Wall time | 180 seconds |
| Planner + coder calls | 6 |
| Generated tokens total / per coder call / per planner call | 12,000 / 2,000 / 600 |
| Verifier invocations, including the original-input check | 8 |
| Request / verifier timeout | 120 / 15 seconds |
| Branches / depth / repairs / rollout depth | 3 / 3 / 1 / 1 |
| UCT exploration constant | √2 |
| Temperature | 0.6 |
| Workers / in-flight inference calls | 4 / 4 |

These budgets are small: at 6 calls, `bestfs` and `mcts` get about one
expansion and one rollout. Raising them requires authorization and starts a
new comparison.

### One-component ladder

`configs/ladder.json` runs `direct` and `restart-repair` over cumulative arms,
each adding exactly one component:

| Arm | Adds |
|---|---|
| `control` | Nothing (baseline prompt and retrieval) |
| `compiler` | Diagnostic-specific repair guidance |
| `context` | AST declaration context (dependency contracts without bodies) |
| `retrieval` | Typed lemma retrieval and solver guidance |
| `adaptive` | Fresh restart on duplicate or repeated diagnostics |

```bash
python3 -u -m verus_search experiment --plan configs/ladder.json \
  --out results/<new-ladder-name>
```

The ladder checks that code, library, model, verifier, selection and budgets
match between arms. It refuses a combined report until every arm completes,
and revalidates saved reports against raw results. Later arms' effects are
conditional on earlier additions.

## 5. Search and integrity semantics

- **BestFS:** global priority queue; priority is
  `-product(normalized_action_priors) + 0.05*depth - 0.1*status_quality`.
- **MCTS:** UCT selection, one-child expansion, bounded rollout and reward
  backpropagation. Rewards: full solve 1, proof failure 0.2, compiler failure
  0.05, otherwise 0. These are scheduling heuristics, not a value model.
- **Best-of-N + repair:** the planner proposes distinct whole-proof approaches;
  each is generated and repaired from the original file.
- **Restart + repair:** fixed diverse approaches without a planner, with
  failure-class-specific repairs.
- **Hierarchical:** plan acyclic helper lemmas, prove each with
  `--verify-root --verify-function godel_subgoal_N`, freeze established helper
  ASTs, then integrate and verify the unrestricted original file.
- **Template search / typed library:** model-free arms that enumerate vstd
  broadcast-hint templates or type-compatible lemma calls. They are separate
  arms, never a hidden pre-solve for other methods.

These are source-edit searches, not interactive tactic states. Status quality and
verifier error counts are not partial credit or distance to a proof.

Every candidate must preserve executable code, original signatures,
contracts, specs, declarations, imports, attributes and trusted boundaries.
The AST guard is a conservative integrity filter, not a sandbox for malicious
code. **Only a guarded, full-file Verus pass with exit status 0, nonzero
obligations and zero errors is a solve.** Helper-only passes never count. All
selected tasks remain in the denominator, including unsupported surfaces,
context limits, already-verified inputs, timeouts, compiler errors and invalid
model output. Sequential search success is not independent pass@k.

## 6. Reports and evidence

Each run writes `report/` automatically. To regenerate a report, always write to a new directory:

```bash
python3 -m verus_search report --runs results/<run> --out results/<run>/report-copy
```

Reports include CSV/JSON summaries, per-family results, per-role model work,
candidate outcomes, solve-versus-call curves, search-work plots and per-task
trajectory SVGs (linked from `traces.md`). Each task directory keeps raw
candidates, prompts and responses, diagnostics, timestamped `events.jsonl` and
`summary.json`. `proof.rs` exists only for a full-file success, and
`search.first_solve` is null for unsolved tasks.

Policy iterations differ by method: BestFS frontier expansions, MCTS
tree/rollout cycles, Best-of-N restarts, hierarchical helper attempts, and
library or template candidates. Use model calls, verifier calls, tokens and cost
as common axes. Reports reject incomplete runs and incompatible code, library,
verifier, selection, seed or budget provenance.

Tests use deterministic search graphs, a mocked hosted transport and small
synthetic Verus goals. Real-tool fixtures are skipped when the binaries are
missing.

## 7. Historical runs

Runs before December 2026 used a locally served quantized Qwen3-Coder (and,
for the earliest pilots, DeepSeek-R1-Distill-Qwen-7B) on an Apple M3 Pro. The
local serving path has been removed from the code. Each historical run directory
keeps its exact configuration in `provenance.json` and the code that produced it
in `implementation/`; reproduce such a run from that snapshot, not from the
current tree. See the [run catalog](results/README.md).
