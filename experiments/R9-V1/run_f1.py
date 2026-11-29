import sys,json,time
assert json.load(open("g0_status.json"))["g0"]=="PASS"
from f1 import *
kmax=int(sys.argv[1]) if len(sys.argv)>1 else 100
t=time.time()
for nm,f in [("odd identity (spec form)",spec_identity_bad),("coefficient form with c=theta/(2sqrt3)",term_bad),("q_2k=q_2k+1-q_2k-1",even_bad)]:
    print(f"exact {nm}: k=0..199, samples=200, mismatches={len(f())}",flush=True)
tot={"pass":0,"viol":0,"inc":0,"eff":0}; mx=0
for S in SAMPLES:
    r=interval_run(S,kmax=kmax); n=kmax+1
    assert r["pass"]+len(r["viol"])+len(r["inc"])==n
    print(f"interval {name(S):22s} k=0..{kmax}: pass={r['pass']} viol={r['viol']} inconclusive={r['inc']} effective(rhs<1/2)={r['eff']} maxbits={r['maxbits']}",flush=True)
    for x in ("pass","eff"): tot[x]+=r[x]
    tot["viol"]+=len(r["viol"]); tot["inc"]+=len(r["inc"]); mx=max(mx,r["maxbits"])
print(f"interval totals: samples={len(SAMPLES)} pairs={len(SAMPLES)*(kmax+1)} {tot} maxbits={mx}")
print(f"seconds={time.time()-t:.2f}"); print("=== DONE run_f1 ===")
