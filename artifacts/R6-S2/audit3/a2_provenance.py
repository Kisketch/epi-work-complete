# audit3 / a2_provenance.py : where is the 28 Nov audit's "found correct" recorded? (text search, with a control)
import os, re
roots = ["PLAN_GRAPH.md", "BARRIERS.md", "DEAD_ENDS.md", "logs", "formal", "proofs", "research", "artifacts/R6-S2"]
def files():
    for r in roots:
        if os.path.isfile(r): yield r
        for d, _, fs in os.walk(r):
            if "audit3" in d: continue
            for f in fs:
                if f.endswith((".md", ".jsonl", ".log", ".out", ".py", ".txt", ".tex")): yield os.path.join(d, f)
def search(pat):
    out = []
    for f in files():
        for i, l in enumerate(open(f, errors="replace"), 1):
            m = re.search(pat, l)
            if m: out.append("%s:%d: %s" % (f, i, l.strip()[max(0, m.start()-60):m.end()+120]))
    return out
print("== NEW-1 together with 'correct' ==")
for x in search(r"NEW-1.*correct|correct.*NEW-1"): print(x)
print("== ledger entry for the paper audit of 28 Nov ==")
for x in search(r"NEW-1\.\.5 checked"): print(x)
print("== control: string that must be found (verdict sentence in the R9 ledger) ==")
for x in search(r"not from the notes in audit2"): print(x)
print("== control: string that must not be found ==", search(r"NEW-99 found correct"))
print("COMPLETED a2_provenance")
