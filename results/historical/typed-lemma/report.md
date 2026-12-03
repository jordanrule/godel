# Model-free typed lemma search

**Exposed development tasks, not a new held-out benchmark score. No model calls.**
Candidates apply exported pinned-library proof lemmas to type-compatible variables and quantified binders. This is library reuse, not neural proof discovery.

| Task | Solved | Candidate attempts |
|---|---:|---:|
| VeruSAGE-Bench/IR__seq_is_unique__singleton_seq_to_set_is_singleton_set | True | 13 |
| VeruSAGE-Bench/NO__spec__utils__int_mod_less_than_same | True | 6 |
| VeruSAGE-Bench/IR__verus_extra__lemma_seq_push_to_set | True | 1 |
| VeruSAGE-Bench/NO__spec__unbounded_log__max_of_set | False | 0 |
| VeruSAGE-Bench-no-lemma/IR__verus_extra__map_set_finite_auto | True | 1 |
| VeruSAGE-Bench-no-lemma/NO__spec__unbounded_log__element_outside_set | False | 0 |
| VeruSAGE-Bench-no-lemma/IR__verus_extra__lemma_to_set_union_auto | True | 8 |
| VeruSAGE-Bench-no-lemma/NO__spec__utils__seq_to_set_is_finite | True | 1 |
| Verus-Bench/cloverbench_linear_search2 | False | 0 |
| Verus-Bench/diffy_s1if | False | 0 |
| Verus-Bench/mbpp_task_id_426 | False | 0 |
| Verus-Bench/misc_len_intersect | True | 2 |

**Solved: 7/12 selected tasks.**
Unsupported inputs remain in the selected denominator. Only full AST-guarded Verus passes count. Inputs, candidates, library provenance, and diagnostics are preserved.
