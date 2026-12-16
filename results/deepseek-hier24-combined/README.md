# Hierarchical at 24 calls (fixed code)

This is the hierarchical arm of the 24-call DeepSeek comparison, rerun after a
fix to helper proving. It replaces the superseded arm inside
`deepseek-search24-r*`. The results and the reading are in
[`../deepseek-search24-combined/README.md`](../deepseek-search24-combined/README.md).

- **Config:** `configs/deepseek-v4.1-flash-recover-24.json`, the same as the
  other 24-call arms.
- **Code:** the same, except for the `prove_helper` fix.
- **Result:** 24 of 54 task-runs solved (8, 8, 8 per repeat), covering 8
  distinct tasks.
- **Recheck:** all 24 solves pass the independent recheck in `recheck.jsonl`.
- **Cost:** $0.56.
- **Step ledger:** [`../deepseek-hier24-steps`](../deepseek-hier24-steps). It
  records 115 plans and 65 proved helpers, 55 of them on a solution path.
