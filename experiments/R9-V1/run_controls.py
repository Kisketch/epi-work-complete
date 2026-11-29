"""Negative controls. Each runs the real checking code with one injected error.
Expectations are read from registry.json, which was written before any run."""
import json,time
assert json.load(open("g0_status.json"))["g0"]=="PASS"
from fractions import Fraction as Fr
import f2_k,f2_l,f1,run_g0
from f2 import samples,compare
from f3 import *
reg=json.load(open("registry.json"))["controls"]; t=time.time(); results={}
def rec(name,must,mustnot,info=""):
    ok=all(must.values()) and not any(mustnot.values())
    results[name]=ok
    print(f"{name}: reported={must} must-not-report={mustnot} extra: {info} => {'MATCHES' if ok else 'DIFFERS FROM REGISTRY'}",flush=True)
# ---- F2 data: recomputed here for every entry ----
S=list(samples(72)); st={N:f2_k.states(N) for N in {s[3] for s in S}}
K=[f2_k.maxres(u,v,N,st[N]) for _,u,v,N in S]
Lv={m:[Fr(f2_l.L_value(u,v,N,m)[0],N) for _,u,v,N in S] for m in ("ok","C1","C2")}
isb0=[(Fr(u,N),Fr(v,N))==(Fr(1,2),Fr(-1,6)) for _,u,v,N in S]
assert any(isb0)
def f2run(L="ok",weights=None,coef=Fr(12),ecoef=Fr(12)):
    c={"eq":0,"odd":0,"even":0}; b=set(); z=0; nz=0; nzn=0
    for (kd,u,v,N),(mo,me),l,ib in zip(S,K,Lv[L],isb0):
        r=compare(f2_k.k_squares(mo,me,N,weights),l,coef,ecoef)
        for x in r: c[x]+=1
        if ib: b|=r
        if l==0: z+=("eq" in r)
        else: nzn+=1; nz+=("eq" in r)
    return c,b,z,nz,nzn
G=list(grid(24)); BD=boundary()
def f3run(phi=PHI,**kw):
    c={}; n=0
    for b in G+BD:
        n+=1
        for x in check(b,b*phi,**kw)[0]: c[x]=c.get(x,0)+1
    return c,n
def at(b,phi=PHI,**kw): return check(b,b*phi,**kw)[0]
co=lambda r: bool(r&{"e_coset+","e_coset-"})
print("baseline F2:",f2run(),"baseline F3:",f3run(),"baseline F1 term:",f1.term_bad())
# C1
p=PHI*2; c,b,*_=f2run("C1"); r=at(Q3(H),p)
rec("C1",{"F2.eq@beta0":"eq" in b,"F3.d@1/2":"d" in r},{},f"F2 {c}; F3 {f3run(p)}; F3@beta0 {sorted(at(B0,p))}; F1 term bad k count={len(f1.term_bad(c=f1.C_C1))}")
# C2
p=f1.C_C2; bad=f1.term_bad(c=p); c,b,*_=f2run("C2"); fc,n=f3run(p); r=at(B0,p)
rec("C2",{"F1.term@k=0":0 in bad,"F3.e_coset@beta0":co(r)},{"F2.eq":c["eq"]>0,"F2.odd":c["odd"]>0,"F2.even":c["even"]>0,"F3.d":fc.get("d",0)>0,"F3.e_union":fc.get("e_union",0)>0},f"F2 entries={len(S)} {c}; F3 n={n} {fc}; F3@beta0 {sorted(r)}; F1 bad k count={len(bad)}/200")
# C3
bad=f1.term_bad(sel=0)
rec("C3",{"F1.term@k=1":1 in bad},{"F1.term@k=0":0 in bad},f"bad k count={len(bad)}/200; good k={[k for k in range(200) if k not in bad]}")
# C4
c,b,z,nz,nzn=f2run(coef=Fr(3),ecoef=Fr(3))
rec("C4",{"F2.eq@beta0":"eq" in b,"F2.eq@every L!=0 sample":nz==nzn>0},{"F2.eq@L=0 samples":z>0},f"L!=0 entries reported {nz}/{nzn}; L=0 entries reported {z}/{len(S)-nzn}; {c}")
# C5
w={1:3,0:12}; gb=run_g0.weight_check(w); c,b,*_=f2run(weights=w)
rec("C5",{"g0.weight":len(gb)>0,"F2.eq@beta0":"eq" in b},{},f"g0 bad n={len(gb)}/401; F2@beta0 {sorted(b)}; F2 {c}")
# C6
c,b,*_=f2run(ecoef=Fr(361*3,100))
rec("C6",{"F2.even@beta0":"even" in b},{},f"F2 {c}; F2@beta0 {sorted(b)}")
# C7
rp=(Fr(1,6),Fr(1,6)); r=at(B0,rep=rp)
rec("C7",{"F3.e_coset@beta0":co(r)},{},f"F3@beta0 {sorted(r)}; F3 {f3run(rep=rp)}")
# E1
r=at(B0,flip=-1); fc,n=f3run(flip=-1)
rec("E1 flip sigma in Xi_1^sigma",{"F3.e_coset@beta0":co(r)},{"F3.d":fc.get("d",0)>0,"F3.e_union":fc.get("e_union",0)>0},f"n={n} {fc}")
# E2
r=at(Q3(H),b0=Q3(H))
rec("E2 use 1/2 in place of beta0 in the beta-side sets",{"F3.f@1/2":"f" in r},{},f"F3@1/2 {sorted(r)}; F3 {f3run(b0=Q3(H))}")
# E3
info={}; allv=True
for nm,cc in (("C1",f1.C_C1),("C2",f1.C_C2)):
    v=[(len(R["viol"]),len(R["inc"])) for R in (f1.interval_run(s,c=cc) for s in f1.SAMPLES)]
    info[nm]={"violations per sample (of 101)":[x[0] for x in v],"inconclusive":sum(x[1] for x in v)}
    allv&=all(x[0]>0 for x in v)
rec("E3 interval check under C1 and under C2",{"at least one rigorous violation for each of the 16 samples":allv},{},info)
# E4
n=0;at0=False
for (kd,u,v,N),(mo,me),l,ib in zip(S,K,Lv["ok"],isb0):
    if f2_k.k_squares(mo,me,N)[2]!=12*l*l:
        n+=1; at0|=ib
rec("E4 parity mismatch in F2 (even-index limsup in place of odd-index limsup, own weight)",{"at least one sample != beta0":n>0},{"beta0 (a miss: both parities give 1/3 there)":at0},f"reported at {n}/{len(S)} entries")
assert set(results)==set(reg)
print("controls matching registry:",sum(results.values()),"of",len(results)); print(f"seconds={time.time()-t:.2f}"); print("=== DONE run_controls ===")
