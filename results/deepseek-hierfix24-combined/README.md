# Hierarchical reruns at 24 calls: partial placement fix (superseded)

This run tested the first fix for hierarchy helpers whose target sits inside an
`impl`: new helpers were moved to just before the enclosing `impl`. That cleared
proof-guard `extend-helper`, but the `additions` check (Lynette) rejects a new
item placed there, so all 153 helper attempts on the three impl-nested tasks
were still rejected. It is kept as the record of that attempt; the corrected
run is [`deepseek-hierfix24b`](../deepseek-hierfix24b-combined/README.md).

- **Config:** `configs/deepseek-v4.1-flash-recover-24.json`, `data/dev18`, 3 repeats.
- **Result:** hierarchical 33/54 (Anvil 11, IronKV 5, Node Repl. 17);
  hierarchical-fallback 40/54 (Anvil 10, IronKV 13, Node Repl. 17).
- **Recheck:** all 73 solves pass, in `recheck.jsonl`.
- **Cost:** $0.90.
