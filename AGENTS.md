# Inference-only Verus proof-search experiments

Read `README.md`, `REPRODUCE.md`, `configs/qwen-iterate.json`, and `verus_search/`.
Run from the repository root with Python 3.11+. There is no fine-tuning pipeline.

- Use Qwen3-Coder for proof generation/repair and, where a search method
  requires it, planning. Serve it either locally (llama.cpp, inference runtime
  only) or through the owner-authorized hosted OpenRouter backend
  (`HostedModel`, `configs/qwen-openrouter.json`).
- Do not download models, start benchmark evaluations, or enlarge experimental
  budgets without authorization. Local unit/synthetic Verus fixtures are not
  benchmark experiments. Use existing tools and model files when authorized.
- Local inference stays loopback-only; ignore proxies and disallow redirects.
  Hosted inference is authorized only via `HostedModel`: allowlisted HTTPS
  OpenRouter endpoint, one pinned provider, no fallbacks, no prompt transforms,
  `data_collection: deny`, no redirects, and the key from the environment or
  network proxy, never in the repository. Send nothing to any other hosted
  service. Never mix backends in a run or pool hosted with local results;
  a provider/quantization change defines a new comparison. Hosted spend is a
  budget: do not enlarge it without authorization.
- Honor the server's model-specific chat template and context. Preserve raw
  reasoning/final responses, count generated reasoning tokens, reject
  truncation, and never silently truncate a task to fit context.
- Compare genuine distinct algorithms, not four labels for a repair loop.
  BestFS uses a global frontier; MCTS performs selection, expansion, simulation
  and backpropagation; best-of-N restarts; hierarchy proves and freezes helpers.
- MCTS need not use a trained value model. Document heuristic rewards and UCT
  parameters. Verifier error counts are not proof-distance or partial credit.
- Preserve executable code, original signatures/contracts, specs, declarations,
  imports, attributes and trusted boundaries. Guard every candidate against the
  immutable original. Count only nonzero-obligation, zero-error full-file Verus
  successes with exit status 0. Never count helper-only passes as task solves.
- Hierarchical helpers require an acyclic dependency plan and actual scoped
  verification. Existing functions are frozen during helper addition.
  Established helper bodies remain frozen through final full-file assembly.
- Select only the distributed-system inputs: AL+AC (one Anvil family), IR, NO.
  Do not pool overlapping no-lemma variants or unrelated algorithm tasks into
  the primary denominator. Group whole project families for future holdouts.
- Prefer small frozen family/length-stratified development samples over full
  benchmark runs. Do not filter away long inputs; retain context failures in
  the denominator. A family-balanced score is not a full-pool score.
- Current benchmark selections are exposed development data. Never present a
  new seed as a fresh held-out result. Unknown model pretraining contamination
  must be acknowledged. No train split or benchmark-answer harvesting.
- Read only unverified benchmark inputs. Index exported pinned `vstd`
  signatures/contracts, not benchmark answers or source-project proof bodies.
- Freeze manifests/seeds before comparing methods. Match task selection,
  verifier/library, code, context and per-task budgets; report model-role
  changes separately. Count planner/coder calls together and report per-role
  tokens/calls, verifier work and wall time. No hidden model-free pre-solve.
- Preserve every selected task in the denominator, including unsupported
  surfaces, setup/context errors, already-verified inputs and timeouts.
  Sequential search success is not independent-sampling pass@k.
- Keep immutable named selection/index/run/report directories and durable raw
  artifacts. Fail on mismatched provenance or incomplete comparative reports.
  Do not restore superseded historical results or fine-tuning artifacts.
- Persist real per-task search events and distinguish policy iterations,
  model calls, proposals, sibling attempts, unique checked candidates and
  MCTS rollouts. Never invent iterations-to-solve for unsolved tasks.
- Count generated candidates separately from original-input checks. Preserve
  both measured R1 passes and their source snapshots; label the constrained
  follow-up as development work, not an isolated decoder ablation.
- The guard is a conservative integrity filter, not a malicious-code sandbox.
  Do not weaken trust checks to increase benchmark scores.

Use `python3 -m unittest discover -s tests -v` after pipeline edits. Build with
`cargo +1.100.0 build --release --locked --manifest-path proof-guard/Cargo.toml`.
Format Rust with `cargo +1.88.0 fmt --manifest-path proof-guard/Cargo.toml`.
Real synthetic fixture tests require the built guard and pinned systems Verus.
Do not modify dependency repositories for application-level changes.
