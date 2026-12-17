"""Paired task-clustered comparison of two arms: python3 paired.py A_PREFIX:method B_PREFIX:method"""
import glob, json, random, sys, itertools, math

def solves(spec):
    prefix, method = spec.rsplit(":", 1)
    out = {}
    for r in (1, 2, 3):
        for d in glob.glob(f"{prefix}-r{r}/{method}/*/summary.json"):
            s = json.load(open(d))
            out.setdefault(s["id"], []).append(bool(s["solved"]))
    return out

a, b = solves(sys.argv[1]), solves(sys.argv[2])
assert set(a) == set(b) and all(len(v) == 3 for v in a.values()) and all(len(v) == 3 for v in b.values()), "incomplete"
tasks = sorted(a)
diff = [sum(a[t]) - sum(b[t]) for t in tasks]
print(f"A={sys.argv[1]} {sum(map(sum, a.values()))}/54  B={sys.argv[2]} {sum(map(sum, b.values()))}/54  diff={sum(diff)}")
for t, d in zip(tasks, diff):
    if d: print(f"  {d:+d} {t.split('/')[-1]}")
rng = random.Random(0)
boots = sorted(sum(rng.choice(diff) for _ in tasks) for _ in range(20000))
print(f"task-clustered bootstrap 95% CI for A-B task-run solves: [{boots[500]}, {boots[19499]}]")
# exact paired sign-flip permutation test over tasks (two-sided)
nz = [d for d in diff if d]
obs = abs(sum(nz))
count = sum(1 for signs in itertools.product((1, -1), repeat=len(nz))
            if abs(sum(s * d for s, d in zip(signs, nz))) >= obs)
print(f"exact sign-flip permutation p (two-sided, {len(nz)} discordant tasks): {count / 2 ** len(nz):.3f}")
