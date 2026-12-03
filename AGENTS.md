# Reproducing and extending the local experiment

Read `README.md`, `experiment.json`, `experiment-test.json`, and
`results/pilot/report.md` before changing
an experiment. Run from the repository root with `.venv/bin/python`.

- Keep model inference on loopback; never send repository source to a hosted API.
- Use llama.cpp for GGUF inference, PyTorch/PEFT for LoRA optimization, and the
  suite-specific pinned Verus binaries with Z3 4.12.5 for verification.
- Never alter benchmark executable code, specifications, reference answers, or
  trusted boundaries to improve a score. Require the AST guard and verification.
- Freeze dataset groups and seed before training. Benchmark project categories and their
  no-lemma variants must stay in one split. Never train on validation/test
  answers, candidate outputs, verifier feedback, or few-shot exemplars.
- Curate nontrivial, verified train-only examples. Do not truncate a proof to fit
  a training context. Keep curation audit logs and checkpoint/dataset hashes.
- Tune only on validation. Keep the final test set untouched until choices are
  fixed. Compare base and trained models with identical selected tasks, prompts,
  quantization, context size, seeds, and attempt/token/time budgets.
- Use `experiment.json` for training/validation and `experiment-test.json` for
  the paired test. Their output caps differ; never pool their success rates.
- Preserve raw candidate code, server responses, guard results, and verifier
  stdout/stderr. Distinguish setup errors, timeouts, unsafe edits, invalid output,
  already-verified inputs, and context exclusions.
- Report selected and whole-suite counts, training overlap, and evaluated
  coverage. Sequential repair success is not independent-sampling pass@k.
- Keep training-set sanity checks separate from held-out results. Regenerating
  learned proofs is not benchmark generalization or reproduction.
- Do not present a small pilot or training-set diagnostic as a published
  benchmark reproduction. Pretraining contamination is unknown.
- Never overwrite a run, dataset, or checkpoint. Use a new named output
  directory and regenerate the paired JSON/CSV/Markdown report.

Use `.venv/bin/python -m unittest discover -s tests -v` after pipeline edits.
Build `proof-guard` and run relevant real Verus checks when changing guard behavior. Do not
modify the checked-out dependency repositories for application-level changes.
