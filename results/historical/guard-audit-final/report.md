# Post-hoc guard precision audit

**Unchanged pilot candidates, newly checked under the reviewed-macro guard. This does not replace the original benchmark scores.**

| Model | Previously macro/attribute-rejected | Newly guard-accepted | Newly verified |
|---|---:|---:|---:|
| base | 2 | 0 | 0 |
| trained | 8 | 3 | 0 |

Full diagnostics and candidate hashes are in `attempts.jsonl`. A reviewed macro allowance is not proof credit; candidates must still pass the structural AST guard and Verus with nonzero verified obligations and zero errors.
