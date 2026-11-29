import json,sys,time
from fractions import Fraction as Fr
from q3 import *
import f2_k,f2_l
def weight_check(W,nmax=400):
    """delta_n*w_n = 1+(-1)^n thetabar^(n+1), with w_n^2=W[n%2]. Returns the failing n."""
    root={12:Q3(0,2),3:Q3(0,1)}
    a,p,q=cf_sqrt3(nmax); bad=[]; tb=TB
    for n in range(nmax+1):
        e=R3*q[n]-p[n]
        if e.sign()<0: e=-e
        d=e*q[n]; assert d.sign()>0
        r=root[W[n%2]]
        assert r*r==Q3(W[n%2])
        rhs=Q3(1)+(tb if n%2==0 else -tb)
        if not(d*r==rhs and Q3(1)/d==r/rhs): bad.append(n)
        tb=tb*TB
    return bad
def main():
    t=time.time(); fails=0
    a,p,q=cf_sqrt3(400)
    ok=a[0]==1 and all(a[n]==(1 if n%2 else 2) for n in range(1,401))
    print("a_n pattern, n=0..400:",len(a),"terms, ok =",ok); fails+=not ok
    bad=weight_check(f2_k.WEIGHT2)
    print("1/delta_n exact closed form and limit weights, n=0..400: mismatches =",len(bad),"of 401"); fails+=bool(bad)
    print("NOT DONE: literal comparison with proofs/R8-U4a.md (4) (isolation; registry S1)")
    for u,v,N,nm in [(0,0,1,"0"),(1,0,1,"1"),(0,1,1,"r3"),(1,1,1,"1+r3"),(-2,5,1,"-2+5r3"),(3,-1,6,"beta0")]:
        mo,me=f2_k.maxres(u,v,N); K2,o,e=f2_k.k_squares(mo,me,N); m,per=f2_l.L_value(u,v,N); L=Fr(m,N)
        exp=(Fr(1,3),Fr(1,3),Fr(1,3),Fr(1,6)) if nm=="beta0" else (0,0,0,0)
        good=(K2,o,e,L)==exp
        print(f"beta={nm}: K^2={K2} odd^2={o} even^2={e} L={L} ok={good}"); fails+=not good
    st="PASS" if fails==0 else "INVALID"
    json.dump({"g0":st},open("g0_status.json","w"))
    print(f"g0: {st}; failures={fails}; seconds={time.time()-t:.2f}")
    print("=== DONE run_g0 ===")
if __name__=="__main__": main()
