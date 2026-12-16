"""Re-judge stored candidates the old macro rule rejected, with the fixed guard.
Full-file candidates: new guard, then full-file Verus. Helper candidates: new guard only."""
import glob, json, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, ".")
from verus_search.core import guard, verify

items = []
for f in sorted(glob.glob("./results/deepseek-*-r*/*/*/events.jsonl")):
    d = Path(f).parent
    run = d.parent.parent.name
    for line in open(f):
        e = json.loads(line)
        if (e["kind"] == "candidate" and (e.get("guard") or {}).get("stderr", "")
                .startswith("New unreviewed attribute")):
            items.append((run, d, e))
meta = {}
def judge(item):
    run, d, e = item
    if run not in meta:
        meta[run] = json.loads((d.parent.parent / "provenance.json").read_text())["config"]
    config = {**meta[run], "verify_timeout": 60}
    cand = d / f"candidate-{e['index']}.rs"
    g = guard(d / "input.rs", cand, config["guard"], 60)
    row = {"run": run, "method": d.parent.name, "task": d.name, "index": e["index"],
           "helper": e.get("helper"), "guard": g["status"], "guard_stderr": g.get("stderr", "")[:120]}
    if g["status"] == "accepted" and not e.get("helper"):
        v = verify(config, {"suite": "VeruSAGE-Bench"}, cand, 60)
        row["verify"] = v["status"]
        row["full_solve"] = v["status"] == "verified" and v["returncode"] == 0 and v["verified"] > 0 and v["errors"] == 0
    return row
with ThreadPoolExecutor(4) as pool:
    rows = list(pool.map(judge, items))
Path(sys.argv[1]).write_text("".join(json.dumps(r) + "\n" for r in rows))
import collections
print(len(rows), collections.Counter(r["guard"] for r in rows))
print("full-file:", collections.Counter(r.get("verify") for r in rows if not r["helper"] and r["guard"] == "accepted"))
print("would be solves:", sum(r.get("full_solve", False) for r in rows),
      "tasks:", len({(r["run"], r["method"], r["task"]) for r in rows if r.get("full_solve")}))
print("still rejected because:", collections.Counter(r["guard_stderr"][:60] for r in rows if r["guard"] != "accepted").most_common(5))
