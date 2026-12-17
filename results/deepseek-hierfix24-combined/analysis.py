"""Per-method summary of <prefix>-r1..r3 from raw events (usage: analysis.py PREFIX [summary.json])."""
import collections, glob, json, sys

PREFIX = sys.argv[1]
R = ("r1", "r2", "r3")
labels = {json.loads(l)["id"]: json.loads(l)["obligation_type"]
          for l in open("data/dev18-obligations/labels.jsonl")}
rows = collections.defaultdict(dict)
for r in R:
    for line in open(f"results/{PREFIX}-{r}/results.jsonl"):
        row = json.loads(line)
        rows[(row["method"], row["id"])][r] = row
methods = list(dict.fromkeys(m for m, _ in rows))
out = {}
for m in methods:
    v = collections.Counter()
    for f in glob.glob(f"results/{PREFIX}-r*/{m}/*/events.jsonl"):
        for line in open(f):
            e = json.loads(line)
            k = e["kind"]
            if k == "model_call":
                v["calls"] += 1
                v["cost"] += e["usage"].get("cost") or 0
                v["capped"] += e.get("finish_reason") == "length"
                v["planner_calls"] += e["role"] == "planner"
                if e.get("reasoning_override"):
                    v["recovery_calls"] += 1
                    v["recovered"] += e.get("finish_reason") == "stop"
                v["resets"] += sum(x["status"] == "connection_reset"
                                   for x in e.get("client", {}).get("retries", []))
            elif k in ("truncation_recovery", "hierarchy_plan", "proved_subgoal",
                       "unproved_subgoal", "helper_retry", "assembly_failed", "invalid_hierarchy"):
                v[k] += 1
    task_runs = [(t, r, row) for (mm, t), runs in rows.items() if mm == m for r, row in runs.items()]
    solved = [(t, r) for t, r, row in task_runs if row["solved"]]
    gen = collections.Counter()
    for _, _, row in task_runs:
        gen.update(row["generated_candidate_statuses"])
    fam = collections.Counter(rows[(m, t)][r]["family"] for t, r in solved)
    kind = collections.Counter(labels[t] for t, _ in solved)
    out[m] = {
        "solved": len(solved), "task_runs": len(task_runs),
        "per_repeat": [sum(1 for _, r in solved if r == x) for x in R],
        "families": dict(fam), "obligation_types": dict(kind),
        "distinct": sorted({t.split("/")[-1] for t, _ in solved}),
        "statuses": dict(collections.Counter(row["status"] for _, _, row in task_runs)),
        "checked": sum(n for s, n in gen.items() if s != "duplicate"),
        "logical": sum(gen[s] for s in ("proof_failed", "verified", "helper_verified", "timeout")),
        "verifier_calls": sum(row["verifier_calls"] for _, _, row in task_runs),
        "task_minutes": sum(row["seconds"] for _, _, row in task_runs) / 60,
        **{k: round(x, 4) if k == "cost" else x for k, x in v.items()},
    }
for m, v in out.items():
    print(f"{m:15s} {v['solved']:2d}/{v['task_runs']} per {v['per_repeat']} fam {v['families']} "
          f"distinct {len(v['distinct'])} calls {v.get('calls',0)} capped {v.get('capped',0)} "
          f"recov {v.get('recovered',0)}/{v.get('recovery_calls',0)} resets {v.get('resets',0)} "
          f"logical {v['logical']}/{v['checked']} cost ${v.get('cost',0):.3f}")
    print("   ", v["obligation_types"], v["statuses"],
          {k: v[k] for k in ("hierarchy_plan", "proved_subgoal", "unproved_subgoal", "helper_retry",
                             "assembly_failed", "invalid_hierarchy") if k in v})
print("total cost $%.3f" % sum(v.get("cost", 0) for v in out.values()))
print("distinct tasks:", len(set().union(*[set(v["distinct"]) for v in out.values()])))
if len(sys.argv) > 2:
    json.dump(out, open(sys.argv[2], "w"), indent=1)
