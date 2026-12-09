# One-component development ladder

Exposed development sample, not held-out or leaderboard results. Each adjacent arm adds one component; the budgets/model/selection are unchanged. Direct is retained in every arm. One seed is not statistical evidence of superiority. Generated validity excludes original checks and is not partial proof credit.

| Arm | Method | Solved | Calls | Tokens incl. reservations | Verifier calls | Logical / unique generated | Task seconds |
|---|---|---:|---:|---:|---:|---:|---:|
| control | direct | 1/18 | 16 | 6705 | 32 | 4/16 | 372.5 |
| control | restart-repair | 0/18 | 80 | 38560 | 63 | 13/58 | 1862.1 |
| compiler | direct | 1/18 | 16 | 9580 | 26 | 2/14 | 499.2 |
| compiler | restart-repair | 0/18 | 81 | 39187 | 65 | 15/67 | 1721.7 |
| context | direct | 0/18 | 16 | 5921 | 28 | 0/16 | 312.4 |
| context | restart-repair | 0/18 | 63 | 28625 | 53 | 6/50 | 1276.9 |
| retrieval | direct | 0/18 | 16 | 5626 | 30 | 2/16 | 336.9 |
| retrieval | restart-repair | 0/18 | 67 | 35340 | 48 | 5/50 | 1775.8 |
| adaptive | direct | 0/18 | 16 | 8977 | 28 | 1/14 | 431.4 |
| adaptive | restart-repair | 0/18 | 63 | 28258 | 52 | 6/49 | 1428.4 |

Summed task seconds overlap with two workers. Per-arm end-to-end search time and per-family/role costs are in comparison.json and each linked report.

- [control](control/report/report.md): `{}`
- [compiler](compiler/report/report.md): `{"compiler_feedback": true}`
- [context](context/report/report.md): `{"ast_context": true, "compiler_feedback": true}`
- [retrieval](retrieval/report/report.md): `{"ast_context": true, "compiler_feedback": true, "typed_retrieval": true}`
- [adaptive](adaptive/report/report.md): `{"adaptive_restarts": true, "ast_context": true, "compiler_feedback": true, "typed_retrieval": true}`
