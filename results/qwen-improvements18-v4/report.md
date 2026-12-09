# One-component development ladder

Exposed development sample, not held-out or leaderboard results. Each adjacent arm adds one component; the budgets/model/selection are unchanged. Direct is retained in every arm. One seed is not statistical evidence of superiority. Generated validity excludes original checks and is not partial proof credit.

| Arm | Method | Solved | Calls | Tokens incl. reservations | Verifier calls | Logical / unique generated | Task seconds |
|---|---|---:|---:|---:|---:|---:|---:|
| control | direct | 1/18 | 16 | 7944 | 30 | 4/15 | 374.3 |
| control | restart-repair | 1/18 | 82 | 40447 | 59 | 18/60 | 1578.2 |
| compiler | direct | 1/18 | 16 | 7369 | 27 | 2/15 | 377.3 |
| compiler | restart-repair | 0/18 | 81 | 38759 | 55 | 7/56 | 1671.8 |
| context | direct | 0/18 | 14 | 5661 | 26 | 0/14 | 292.8 |
| context | restart-repair | 0/18 | 59 | 24683 | 55 | 4/49 | 1208.2 |
| retrieval | direct | 0/18 | 14 | 5637 | 27 | 1/14 | 315.8 |
| retrieval | restart-repair | 0/18 | 66 | 34421 | 60 | 8/56 | 1584.6 |
| adaptive | direct | 0/18 | 14 | 8366 | 26 | 0/12 | 408.1 |
| adaptive | restart-repair | 0/18 | 54 | 26169 | 49 | 4/43 | 1276.7 |

Summed task seconds overlap with two workers. Per-arm end-to-end search time and per-family/role costs are in comparison.json and each linked report.

- [control](control/report/report.md): `{}`
- [compiler](compiler/report/report.md): `{"compiler_feedback": true}`
- [context](context/report/report.md): `{"ast_context": true, "compiler_feedback": true}`
- [retrieval](retrieval/report/report.md): `{"ast_context": true, "compiler_feedback": true, "typed_retrieval": true}`
- [adaptive](adaptive/report/report.md): `{"adaptive_restarts": true, "ast_context": true, "compiler_feedback": true, "typed_retrieval": true}`
