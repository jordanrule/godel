# Verus proof-search method comparison

Read `README.md`, `REPRODUCE.md`, `configs/qwen-openrouter.json`, and `verus_search/`.
Run from the repository root with Python 3.11+. There is no fine-tuning pipeline.

- Generate, repair and plan proofs with a model served through the pinned
  OpenRouter backend (`HostedModel`), using one profile from `configs/profiles/`.
  A profile fixes the model, provider endpoint, quantization, sampling, seed use
  and reasoning budget. Each profile is its own comparison; compare models only
  under matched selection, code and per-task budgets. Count reasoning tokens as
  generated tokens. There is no local model serving path.
- Do not start benchmark evaluations or enlarge experimental budgets (calls,
  tokens, tasks, seeds, spend) without authorization. Unit tests and synthetic
  Verus fixtures are not benchmark experiments.
- Hosted inference uses only the allowlisted HTTPS OpenRouter endpoint, one
  pinned provider, no fallbacks, no prompt transforms, `data_collection: deny`,
  and no redirects. The API key comes from the environment or the network
  proxy, never the repository. Send nothing to any other hosted service.
  A model, provider or quantization change defines a new comparison.
- Never silently truncate a task to fit context: over-length prompts are
  `context_limit`, and length-capped outputs are rejected. Preserve raw
  responses (and any reasoning) and provider token/cost accounting.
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
  Results started fresh in December 2026 with the hosted path; do not restore
  pre-reset results (they remain only in git history) or fine-tuning artifacts.
- Persist real per-task search events and distinguish policy iterations,
  model calls, proposals, sibling attempts, unique checked candidates and
  MCTS rollouts. Never invent iterations-to-solve for unsolved tasks.
- Count generated candidates separately from original-input checks.
- The guard is a conservative integrity filter, not a malicious-code sandbox.
  Do not weaken trust checks to increase benchmark scores.

Use `python3 -m unittest discover -s tests -v` after pipeline edits. Build with
`cargo +1.100.0 build --release --locked --manifest-path proof-guard/Cargo.toml`.
Format Rust with `cargo +1.88.0 fmt --manifest-path proof-guard/Cargo.toml`.
Real synthetic fixture tests require the built guard and pinned systems Verus.
Do not modify dependency repositories for application-level changes.
