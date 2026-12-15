"""Per-method summary of deepseek-methods-r1..r3 (and the Qwen3-Coder dev18-methods run for contrast)."""
import collections, glob, json, statistics, sys
R = ("r1", "r2", "r3")
M = ["direct", "restart-repair", "best-of-n", "bestfs", "mcts", "hierarchical", "template-search"]
def load(prefix):
    data, fam = collections.defaultdict(dict), {}
    for r in R:
        for row in map(json.loads, open(f"results/{prefix}-{r}/results.jsonl")):
            data[(row["method"], row["id"])][r] = row; fam[row["id"]] = row["family"]
    return data, fam
def method_rows(prefix):
    data, fam = load(prefix); out = {}
    for m in M:
        cost = calls = capped = planner = 0
        for f in glob.glob(f"results/{prefix}-r*/{m}/*/events.jsonl"):
            for l in open(f):
                e = json.loads(l)
                if e["kind"] == "model_call":
                    calls += 1; cost += e["usage"].get("cost") or 0
                    capped += e.get("finish_reason") == "length"; planner += e["role"] == "planner"
        gen = collections.Counter()
        for t in fam:
            for r in R:
                gen.update(data[(m, t)][r]["generated_candidate_statuses"])
        checked = sum(v for k, v in gen.items() if k != "duplicate")
        logical = sum(gen[k] for k in ("proof_failed", "verified", "helper_verified", "timeout"))
        solved = [(t, r) for t in fam for r in R if data[(m, t)][r]["solved"]]
        fams = collections.Counter(fam[t] for t, _ in solved)
        out[m] = {"solved": len(solved), "per_repeat": [sum(1 for t, r in solved if r == x) for x in R],
                  "anvil": fams["Anvil"], "ironkv": fams["IronKV"], "nr": fams["NodeReplication"],
                  "distinct": len({t for t, _ in solved}), "calls": calls, "planner_calls": planner,
                  "capped": capped, "checked": checked, "logical": logical, "cost": cost,
                  "statuses": dict(collections.Counter(data[(m, t)][r]["status"] for t in fam for r in R)),
                  "tasks": dict(collections.Counter(t.split("/")[-1] for t, _ in solved)),
                  "task_seconds": sum(data[(m, t)][r]["seconds"] for t in fam for r in R)}
    return out, fam, data
ds, fam, data = method_rows("deepseek-methods")
for m, v in ds.items():
    print(f"{m:15s} {v['solved']:2d}/54 per {v['per_repeat']} A/I/N {v['anvil']}/{v['ironkv']}/{v['nr']} distinct {v['distinct']:2d} "
          f"calls {v['calls']:4d} (planner {v['planner_calls']}) capped {v['capped']:3d} logical {v['logical']}/{v['checked']} "
          f"cost ${v['cost']:.3f} task-min {v['task_seconds']/60:.0f} {v['statuses']}")
print("total cost $%.3f" % sum(v["cost"] for v in ds.values()))
union = collections.defaultdict(set)
for (m, t), runs in data.items():
    for r, row in runs.items():
        if row["solved"]: union[t].add(m)
print("distinct tasks solved by any method:", len(union))
for t in sorted(fam):
    print(f"  {t.split('/')[-1][:58]:58s} {fam[t]:15s}", {m: ds[m]['tasks'].get(t.split('/')[-1], 0) for m in M if ds[m]['tasks'].get(t.split('/')[-1])} or "-")
if len(sys.argv) > 1:
    json.dump(ds, open(sys.argv[1], "w"), indent=1)
