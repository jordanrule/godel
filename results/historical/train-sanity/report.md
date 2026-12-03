# Training-set generation sanity check

**These are learned training examples, not held-out benchmark successes.**
The unchanged final Q8_0 checkpoint generated proofs for the first four admitted
SFT examples. Its budget was two sequential attempts, 1,024 new tokens per
attempt, and 16,384 context tokens. Reference answers were not supplied during
generation; the preflight was reused from verified, nontrivial curation.

| Training example | Solved | First attempt | First-attempt Verus summary |
|---|---:|---:|---|
| AL: `len_is_zero_means_count_for_each_value_is_zero` | Yes | Yes | 1 verified, 0 errors |
| NR: `lemma_fold_left_push` | Yes | Yes | 1 verified, 0 errors |
| OS: `page_index2page_ptr` | No | No | 2 verified, 1 error |
| CloverBench: `array_copy_strong` | Yes | Yes | 2 verified, 0 errors |

All three successful programs passed the same signature-preserving AST guard.
The unsuccessful task's repair introduced a rejected trust/bypass construct.
The result is **3/4 training examples solved**, all on the first attempt.
It confirms that the local fine-tuning/export/inference/verification path can
regenerate learned proofs, but does not demonstrate generalization. The paired
held-out test remained **0/12 for both base and trained models**.

`summary.csv`, `summary.json`, `results.jsonl`, and `provenance.json` preserve
the measured counts, exact task IDs, verification diagnostics, settings, and
checkpoint/application/verifier hashes. Generated source and complete responses
remain locally under `runs/trained-train-sanity/`.
