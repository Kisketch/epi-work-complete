#!/usr/bin/env python3
"""Exact U0(b) check on the best state of EVERY R-D restart (data/RD_best_states.txt.gz, copied from run_all's R-D chunk files).
y_n is taken as q_n*beta minus its nearest integer (all tie roundings); m_n is recomputed from y, not read from the state.
K*S_n >= |m_n| <=> K^2 * (C_{n-1}+b_n C_n+C_{n+1})^2 >= Delta m_n^2.  The other (float-screened) R-D evaluations are only
covered by the float check K>=1/3-1e-7 counted in RD_*.out."""
import gzip
from fractions import Fraction as F
from itertools import product
from algB import data
from rd_run import exact
tot=nz=ties=viol=0; n=0; seen={}; mn={}
for line in gzip.open("data/RD_best_states.txt.gz","rt"):
    run,tag,rest=line.rstrip("\n").split(" ",2); a=rest.split(" | "); h=a[0].split(); L,sg=map(int,a[1].split())
    b=list(map(int,a[2].replace("|","").split())); m=list(map(int,a[3].split())); assert len(b)==len(m)==L and h[0]=="R"
    K2,D,ym,y0,L2=exact(b,m,sg); assert abs(float(K2)**.5-float(h[1]))<1e-6
    bb=b*(L2//L); C,tr,Dl=data(tuple(bb)); y=[y0]; prev=ym
    for k in range(L2-1): y.append((bb[k]*y[-1]+prev+(0))%D if k==0 else (bb[k]*y[k]+y[k-1])%D)
    assert (bb[L2-1]*y[L2-1]+y[L2-2 if L2>1 else 0])%D==y0 and y[L2-1]==ym
    S=[C[(k-1)%L2]+bb[k]*C[k]+C[(k+1)%L2] for k in range(L2)]
    assert K2==max(F(Dl*min(v,D-v)**2,(D*C[k])**2) for k,v in enumerate(y))
    c=lambda v:[v] if 2*v<D else ([v-D] if 2*v>D else [v,-v])
    for k in range(L2):
        p3=(y[(k-1)%L2],y[k],y[(k+1)%L2]); ties+=any(2*v==D for v in p3)
        for ya,yb,yc in product(*map(c,p3)):
            q=yc-bb[k]*yb-ya; assert q%D==0; mm=q//D; tot+=1
            if mm: nz+=1; viol+=(K2*S[k]*S[k]<Dl*mm*mm)
    n+=1; seen[run]=seen.get(run,0)+1; mn[run]=min(mn.get(run,K2),K2)
print("states per run:",seen,"| minimum exact K^2 per run:",{k:(str(v) if len(str(v))<40 else "%.9f^2"%float(v)**.5) for k,v in mn.items()})
print("states",n,"defect evaluations",tot,"nonzero",nz,"with ties",ties,"U0(b) violations",viol)
assert viol==0 and all(v==198+0 or v==66+33*4 for v in seen.values())
print("RD-U0B-COMPLETE")
