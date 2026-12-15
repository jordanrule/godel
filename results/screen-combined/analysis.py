import json,glob,collections,statistics,sys
R=("r1","r2","r3"); MODELS=["qwen3-coder-30b","qwen4-35b","deepseek-v4.1-flash","glm-5.3-flash"]
ARMS=[("6","direct"),("6","best-of-n"),("24","bestfs")]
out={}
for m in MODELS:
    for b,meth in ARMS:
        rows=[];cost=0;calls=0;capped=0;reason=0;comp=0;secs=[];gen=collections.Counter()
        for r in R:
            d=f"results/screen-{m}-{b}-{r}"
            for row in map(json.loads,open(d+"/results.jsonl")):
                if row["method"]!=meth: continue
                rows.append((r,row))
                for k,v in row["generated_candidate_statuses"].items(): gen[k]+=v
            for f in glob.glob(f"{d}/{meth}/*/events.jsonl"):
                for l in open(f):
                    e=json.loads(l)
                    if e["kind"]=="model_call":
                        calls+=1; cost+=e["usage"].get("cost") or 0; comp+=e["usage"]["completion_tokens"]
                        reason+=e["client"].get("reasoning_tokens",0); capped+=e.get("finish_reason")=="length"; secs.append(e["client"]["seconds"])
        fam=collections.Counter(row["family"] for _,row in rows if row["solved"])
        per=[sum(row["solved"] for rr,row in rows if rr==r) for r in R]
        checked=sum(v for k,v in gen.items() if k!="duplicate"); logical=sum(gen[k] for k in ("proof_failed","verified","helper_verified","timeout"))
        solved_tasks=collections.Counter(row["id"].split("/")[-1] for _,row in rows if row["solved"])
        out[(m,meth)]=dict(n=len(rows),solved=sum(per),per=per,A=fam["Anvil"],I=fam["IronKV"],N=fam["NodeReplication"],calls=calls,cost=cost,
            capped=capped,checked=checked,logical=logical,reason=reason,comp=comp,median_call_s=statistics.median(secs) if secs else 0,
            tasks=solved_tasks,statuses=collections.Counter(row["status"] for _,row in rows))
for (m,meth),v in out.items():
    print(f"{m:20s} {meth:10s} solved {v['solved']:2d}/{v['n']} per {v['per']} A/I/N {v['A']}/{v['I']}/{v['N']} calls {v['calls']:4d} capped {v['capped']:3d} ({100*v['capped']/max(1,v['calls']):.0f}%) logical {v['logical']}/{v['checked']} ({100*v['logical']/max(1,v['checked']):.0f}%) reasoning {100*v['reason']/max(1,v['comp']):.0f}% med call {v['median_call_s']:.0f}s cost ${v['cost']:.3f}")
print()
for m in MODELS:
    allt=collections.Counter()
    for meth in ("direct","best-of-n","bestfs"): allt+=out[(m,meth)]["tasks"]
    print(m, "distinct tasks", len(allt), dict(allt), "| model cost $%.2f"%sum(out[(m,x)]["cost"] for _,x in ARMS))
json.dump({f"{m}|{meth}":{k:(dict(v) if isinstance(v,collections.Counter) else v) for k,v in val.items()} for (m,meth),val in out.items()},
          open(sys.argv[1] if len(sys.argv)>1 else "/dev/null","w"),indent=1)
