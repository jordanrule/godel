# Local DeepSeek proof-synthesis pilot

**This is a held-out, category-balanced, shortest-first pilot, not a reproduction of full published benchmark scores.**
Sequential verifier-guided repair is measured as solve-within-budget, not independent pass@k.

| Model | Suite | Selected / full suite | Evaluated | Solved | First attempt | Setup errors | Context excluded |
|---|---|---:|---:|---:|---:|---:|---:|
| base | VeruSAGE-Bench | 4 / 849 | 4 | 0 | 0 | 0 | 0 |
| base | VeruSAGE-Bench-no-lemma | 4 / 460 | 4 | 0 | 0 | 0 | 0 |
| base | Verus-Bench | 4 / 150 | 4 | 0 | 0 | 0 | 0 |
| trained | VeruSAGE-Bench | 4 / 849 | 4 | 0 | 0 | 0 | 0 |
| trained | VeruSAGE-Bench-no-lemma | 4 / 460 | 4 | 0 | 0 | 0 | 0 |
| trained | Verus-Bench | 4 / 150 | 4 | 0 | 0 | 0 | 0 |

Paired outcomes: {'both_solved': 0, 'gained': 0, 'lost': 0}.
Training: 256 optimizer steps on 64 examples, 591.5 seconds, device `mps`.
Training loss is a diagnostic, not a proof-success metric.

Full provenance, settings, hashes, task outcomes, and error categories are in `comparison.json`, `comparison.csv`, and `per-task.jsonl`. Large models and raw candidate/Verus logs remain in the local `models/` and `runs/` directories.
Only validated candidates count as solved; already-verified inputs never count as synthesis.
No-lemma tasks lack reference answers; their environment preflight is weaker.
Pretraining contamination is unknown; exact dedup does not rule out semantically similar algorithms.
