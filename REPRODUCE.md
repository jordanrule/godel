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

A run config points both roles (planner and coder) at one pinned provider
profile in `configs/profiles/`. Each profile is its own comparison:

| Profile | Model slug | Pinned endpoint | Context | Seeds | Reasoning | $/M in / out |
|---|---|---|---:|---|---|---|
| `deepseek-v4.1-flash-1214-deepinfra.json` (**default**) | `deepseek/deepseek-v4.1-flash-1214` | `deepinfra/fp8` | 1,048,576 | sent | `max_tokens` 4,000 requested | 0.098 / 0.294 |
| `glm-5.3-flash-parasail.json` | `z-ai/glm-5.3-flash` | `parasail/fp8` | 1,048,576 | sent | 4,000 requested | 0.15 / 0.50 |
| `qwen4-35b-a3b-featherless.json` | `qwen/qwen4-35b-a3b` | `featherless/bf16` | 1,048,576 | sent | 4,000 requested | 0.06 / 0.36 |
| `qwen3-coder-30b-openrouter.json` (baseline) | `qwen/qwen3-coder-30b-a3b-instruct` | `amazon-bedrock`, quantization `unknown` | 262,144 | not supported | none | 0.15 / 0.60 |

Run configs:

| Config | Profile | Budget |
|---|---|---|
| `configs/deepseek-v4.1-flash-recover.json` (default) | DeepSeek | 6 calls, 8,000 tokens per call, reasoning included; `truncation_recovery` and `hierarchy_replan` on |
| `configs/deepseek-v4.1-flash-recover-24.json` | DeepSeek | the same at 24 calls |
| `configs/deepseek-v4.1-flash.json` | DeepSeek | 6 calls, no features (the `deepseek-methods` run) |
| `configs/deepseek-v4.1-flash-24.json` | DeepSeek | 24 calls |
| `configs/screen/<model>-6.json` | the screened model | 6 calls, matched across models |
| `configs/screen/<model>-24.json` | the screened model | 24 calls, matched across models |
| `configs/qwen-openrouter.json` | Qwen3-Coder baseline | 6 calls, 2,000 tokens per call |
| `configs/qwen-openrouter-24.json` | Qwen3-Coder baseline | 24 calls |

Every request routes only to the pinned provider, with these settings:

- `only`/`order` set to the pinned provider, `allow_fallbacks: false`
- `require_parameters: true`, `data_collection: deny`, `transforms: []`
- `quantizations` set to the profile's quantization when it is known

When a profile has a `reasoning` budget, it is sent, and the provider's
`reasoning_tokens` are recorded. **Reasoning tokens count as generated
tokens**: they are part of `completion_tokens` and of the per-call cap. In
December 2026, no screened provider actually enforced the requested 4,000-token
reasoning budget. The effective limit is the per-call `max_tokens` (8,000),
reasoning included, and replies cut off at that cap are rejected as invalid.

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

- **Seeds.** Profiles with `send_seed: true` send a per-call seed derived from
  the frozen seed, task and `--repeat N`, so repeats are different seeded
  samples. Providers do not guarantee deterministic sampling, so a rerun with
  the same seed can still differ. The Qwen3-Coder endpoint does not accept
  seeds, and its provenance records `seed_honored: false`. Use several
  repeats per task for comparisons.
- **No truncation.** The provider applies the chat template and counts tokens.
  Over-length prompts are rejected before generation and become
  `context_limit`. The character slice ceiling (`rag.slice_chars`) usually
  binds first. Outputs that hit `max_tokens` are rejected as invalid.
- **Accounting.** Per-call provider `prompt_tokens`, `completion_tokens` and
  `cost` are stored in `events.jsonl`. Rate-limit and 5xx retries are not model
  calls; they are logged under `client.retries` and still consume task time.
- **Separate comparisons.** A model, provider or quantization change starts
  a new comparison.

## 3. Tasks and library

The frozen selection `data/dev18/` holds 18 tasks: six per
family, two from each family's short/middle/long input-length thirds, with no
size filter (204 to 202,201 characters). Its `tasks.jsonl` SHA256 is
`8bf668a83ee196b2fea27a80e732837f39bf4d04c86e8f8930525e1b6b327be5`.
Selection reads only unverified `tasks/*.rs`, never answer files or
source-project proofs. AL and AC form one Anvil family; no-lemma variants and
non-systems tasks are excluded. The primary pool has 314 tasks: 167 Anvil,
118 IronKV and 29 Node Replication.

`data/vstd-index/` indexes 608 exported vstd signatures and contracts
(sequence, set, map, multiset and arithmetic modules), never proof bodies or
benchmark answers. The index records parser, source and verifier hashes, and
loading fails if they differ from the local build. To create a new selection or
index, always write to a **new** directory:

```bash
python3 -m verus_search select --per-family 6 --stratify-length \
  --seed <new-seed> --out data/<new-selection>
python3 -m verus_search index --config configs/deepseek-v4.1-flash-recover.json \
  --out data/<new-library>
```

A new seed over the same public benchmark is still exposed development data,
not a held-out set.

## 4. Running methods

```bash
python3 -m verus_search doctor --config configs/deepseek-v4.1-flash-recover.json
python3 -m unittest discover -s tests -v
python3 -u -m verus_search run --config configs/deepseek-v4.1-flash-recover.json \
  --selection data/dev18 --out results/<new-run-name>-r1 --repeat 1 \
  --methods direct restart-repair best-of-n bestfs mcts hierarchical template-search
```

`doctor` validates tool versions and hashes, the library index and the pinned
provider without generating anything. Output directories are immutable: a run
refuses to start if its directory exists.

The latest hierarchical runs (`deepseek-hierfix24b`) used
`--config configs/deepseek-v4.1-flash-recover-24.json --methods hierarchical
hierarchical-fallback` with `--repeat 1`, `2` and `3`. Paired comparisons against
another run use `results/deepseek-hierfix24b-combined/paired.py PREFIX:method
PREFIX:method`.

`--repeat N` (default 0) shifts every per-call sampling seed while keeping the frozen
selection and schedule; reports combine several repeat directories with
`report --runs a b c`.

Per-task, per-method ceilings in the Qwen3-Coder baseline config
`configs/qwen-openrouter.json`. The DeepSeek and screen configs differ only as
noted below:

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
expansion and one rollout. `configs/qwen-openrouter-24.json` is the larger
matched budget used for `dev18-search24`: 24 calls, 48,000 tokens, 32 verifier calls,
600 s, and branches / depth / repairs / rollout depth of 4 / 6 / 5 / 2.
The DeepSeek and screen 6-call configs keep 6 calls, 8 verifier calls and
branches / depth / repairs / rollout depth of 3 / 3 / 1 / 1. They raise the
token budget to 8,000 tokens per call, planner calls included, and 48,000 per
task. The wall time is 1,800 s, the request timeout 600 s, and workers and
concurrency are 6, because reasoning calls take 20–50 s. Their 24-call
versions use 192,000 tokens, 32 verifier calls, 5,400 s and 4 / 6 / 5 / 2.
Raising budgets requires authorization and starts a new comparison.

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
  ASTs, then integrate and verify the unrestricted original file. With the
  `hierarchy_replan` feature, a rejected helper reply is retried from the
  frozen base with the rejection reason. A helper that cannot be proved, or a
  failed assembly, leads to a new plan instead of ending the search. Proved
  helpers stay frozen, and the planner sees them and the earlier failures. There
  are at most `branches` planning rounds within the call budget.

Run features (`features` in a config; part of the comparison key):

| Feature | Effect |
|---|---|
| `truncation_recovery` | A reply cut off at `max_tokens` by a reasoning profile is kept and counted, then retried once with reasoning disabled (`reasoning: {"enabled": false}`), which is the only reduction the DeepSeek endpoint honoured (low effort and a 1,000-token budget both still ran to the cap). The retry is a real model call against the same budgets. |
| `hierarchy_replan` | Hierarchical retries rejected helpers and replans as described above. |
| `compiler_feedback`, `ast_context`, `typed_retrieval`, `adaptive_restarts` | Ladder components (section 4). |

Connection resets are retried like rate limits and 5xx responses: they are not
counted as model calls, and they are logged under `client.retries`.
- **Template search / typed library:** model-free arms that enumerate vstd
  broadcast-hint templates or type-compatible lemma calls. They are separate
  arms, never a hidden pre-solve for other methods.

These are source-edit searches, not interactive tactic states. Status quality and
verifier error counts are not partial credit or distance to a proof.

The guard's quick text checks run before the AST guard:

- **New trusted constructs** such as `assume`, `admit` or `external_body` are rejected.
- **New attributes** other than `#[trigger]` are rejected.
- **New macro invocations** other than the vstd collection literals are rejected.

A macro invocation is a name, `!`, then `(`, `[` or `{`, where the name is not
a Rust keyword. Ordinary `a != b` and `!x` are not macros. Until the December
2026 guard fix, they were misread as macros; see `results/guard-counterfactual`.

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

### Obligation types and the step ledger

```bash
python3 -m verus_search label --selection data/dev18 --out data/dev18-obligations
python3 -m verus_search report --runs results/<run>-r1 results/<run>-r2 results/<run>-r3 \
  --labels data/dev18-obligations --out results/<run>-combined
python3 -m verus_search steps --runs results/<run>-r1 results/<run>-r2 results/<run>-r3 \
  --labels data/dev18-obligations --out results/<run>-steps
```

`label` assigns each task one obligation type, chosen by ordered rules over the
target's signature and contract only. The types are temporal/liveness, invariant
preservation, marshalling, collection lemma and arithmetic. Each label records
the rule that matched. `data/dev18-obligations` was frozen before the runs that
use it. `report --labels` adds a method × obligation-type table.

`steps` writes `steps.jsonl`, one row per generated candidate the guard or
verifier judged, with these fields:

- task, family, obligation type and method
- parent, depth, phase and instruction
- outcome and diagnostic categories
- whether the candidate lies on the path to a verified full-file solve
- for verified helper lemmas, their statement and proof text

The ledger is evidence for studying step reuse. No search reads it, and feeding
solved steps back into benchmark tasks would be answer harvesting.

Policy iterations differ by method: BestFS frontier expansions, MCTS
tree/rollout cycles, Best-of-N restarts, hierarchical helper attempts, and
library or template candidates. Use model calls, verifier calls, tokens and cost
as common axes. Reports reject incomplete runs and incompatible code, library,
verifier, selection, seed or budget provenance.

Tests use deterministic search graphs, a mocked hosted transport and small
synthetic Verus goals. Real-tool fixtures are skipped when the binaries are
missing.

## 7. Fresh start

Results were reset in December 2026: `results/` starts empty and every new run
uses the hosted path above. Earlier exploratory runs with a different serving setup
are only in git history (commit `b643932`) and are not comparable with new runs.
