#!/usr/bin/env python3
"""R8-U5 P0/P1 summary: cross-check algA (torsion) vs algB (defects), third recomputation of K^2, per-family minima."""
import gzip,re,sys
from fractions import Fraction as F
from words import families,all_words
from algB import data
def rd(n): return gzip.open("data/%s.txt.gz"%n,"rt").read().split("\n")
AN,AF,B=rd("algA_N"),rd("algA_F"),rd("algB")
for L,mk in((AN,"ALGA-N-COMPLETE"),(AF,"ALGA-F-COMPLETE"),(B,"ALGB-COMPLETE")):
    assert L[-1]=="" and L[-2].startswith(mk); print("marker:",L[-2])
wd=lambda s:tuple(map(int,s.split(",")))
W=all_words(); Wset=set(W); LIM=2*10**6
# third, independent recomputation of K^2 straight from U3(d) (matrices multiplied as in the statement)
def third(w,N,x,y):
    p=len(w); Cs=[];tr=None
    for j in range(p):
        a,b,c,d=1,0,0,1
        for i in range(p):
            l=w[(j+i)%p]; a,b,c,d=a*l+b,a,c*l+d,c
        Cs.append(c); assert tr in(None,a+d); tr=a+d
    Dl=tr*tr-4*(-1)**p; st=(0,x%N,y%N); s0=st; best=F(0); n=0
    assert (x%N,y%N)!=(0,0)
    while True:
        j,u,v=st; best=max(best,F(Dl*min(v,N-v)**2,(N*Cs[j])**2)); st=((j+1)%p,v,(w[j]*v+u)%N); n+=1
        if st==s0: return best,n
# --- algA N-mode
Amin={}; tot=[0,0,0,0]; E=[]
for l in AN:
    if l[:2]=="W ":
        a,dl,m,c=l[2:].split(" | "); w=wd(a); d,C,N,x,y=map(int,m.split())
        K=F(int(dl)*d*d,(N*C)**2); Amin[w]=(K,N,x,y); cs=list(map(int,c.split())); tot=[s+t for s,t in zip(tot,cs)]
        assert int(dl)==data(w)[2]
    elif l[:2]=="E ": E.append(l)
assert set(Amin)==Wset and len(Amin)==len(W)
U=[l for l in AN if l[:2]=="U "]; assert len(U)==len(W) and {wd(l[2:].split(" | ")[0]) for l in U}==Wset
us=[sum(int(l.split(" | ")[1].split()[i]) for l in U) for i in range(4)]
print("P0 U0(b) on EVERY algA orbit, all tie roundings: defect evaluations",us[0],"nonzero",us[1],"VIOLATIONS",us[2],"; orbits with K<1/3:",us[3])
assert us[2]==0 and us[3]==0
print("algA N=2..60: words",len(W),"orbits",tot[0],"| K^2<1/3:",tot[1]," =1/3:",tot[2]," <4/9:",tot[3])
for w,(K,N,x,y) in Amin.items(): assert third(w,N,x,y)[0]==K
print("third recomputation (Python, from U3 statement) of every word's minimiser: all",len(Amin),"agree")
# --- overlap
AQ={};G={}
for l in AF:
    if l[:2]=="F ": a,b,c=l[2:].split(" | "); AQ.setdefault((wd(a),)+tuple(map(int,b.split())),set()).add(tuple(map(int,c.split())))
    elif l[:2]=="G ": a,b=l[2:].split(" | "); k,D,n=map(int,b.split()); G[(wd(a),k)]=(D,n)
BQ={};H={};orb=[]; Z=sum(l[:2]=="Z " for l in AF+B)
for l in B:
    if l[:2]=="Q ": a,b,c=l[2:].split(" | "); BQ.setdefault((wd(a),)+tuple(map(int,b.split())),set()).add(tuple(map(int,c.split())))
    elif l[:2]=="H ": a,b=l[2:].split(" | "); k,D,no,npt=map(int,b.split()); H[(wd(a),k)]=(D,npt)
    elif l[:2]=="B ":
        a,b,c,d,e=l[2:].split(" | "); k,D=map(int,b.split()); x,y=map(int,d.split()); w=wd(a); K=F(c); orb.append((K,w,k,D,x,y,e))
        t,n=third(w,D,x,y); assert t==K and (k*len(w))%n==0
need={(w,k) for w in W for k in range(1,16//len(w)+1)}
assert set(H)==need; inov={q for q in need if H[q][0]<=LIM}
assert set(G)==inov, (len(G),len(inov))
for q in inov:
    assert G[q][0]==H[q][0]; key=q+(H[q][0],)
    assert AQ.get(key,set())==BQ.get(key,set()),key
    assert G[q][1]==H[q][1]==len(AQ.get(key,set()))
assert all((k[0],k[1]) in inov for k in AQ)
print("algB: (P,k) pairs",len(need),"| overlap pairs (D<=2e6)",len(inov),"| fixed points enumerated by A:",sum(G[q][0] for q in inov)-len(inov),
      "| points K<2/3:",sum(map(len,AQ.values())),"| sets IDENTICAL; det=0 cases:",Z)
print("overlap non-vacuity: pairs with a nonempty set:",len(AQ),"; algB pairs beyond overlap:",len(need)-len(inov))
print("algB orbits K<2/3:",len(orb),"(each re-derived by the third routine); K^2<1/3:",sum(o[0]<F(1,3) for o in orb)," =1/3:",sum(o[0]==F(1,3) for o in orb))
# reversal symmetry, fully on R-A (needed before any use; not used for dedup)
fam=families(); from words import canon
assert all(Amin[w][0]==Amin[canon(tuple(reversed(w)))][0] for w in fam["R-A"])
print("reversal symmetry of min K^2 (N<=60) checked on all of R-A (",len(fam["R-A"]),"words): holds; NOT used for dedup")
def prim(w): return next(w[:i] for i in range(1,len(w)+1) if len(w)%i==0 and w[:i]*(len(w)//i)==w)
Bmin={}
for K,w,k,D,x,y,e in orb:
    if w not in Bmin or K<Bmin[w][0]: Bmin[w]=(K,D,x,y)
for name,S in fam.items():
    best=min((min(Amin[w][0],Bmin.get(w,(F(9),))[0]),w) for w in S); sec=min((min(Amin[w][0],Bmin.get(w,(F(9),))[0]),w) for w in S if prim(w)!=(1,2))
    print("%s words=%d  min K^2=%s at %s ; min excluding powers of (1,2): %s (K~%.6f) at %s"%(name,len(S),best[0],best[1],sec[0],float(sec[0])**.5,sec[1]))
eqw={prim(wd(l[2:].split(" | ")[0])) for l in E}|{prim(o[1]) for o in orb if o[0]==F(1,3)}
print("primitive words attaining K^2=1/3 exactly (A or B):",sorted(eqw))
allK=[(min(Amin[w][0],Bmin.get(w,(F(9),))[0]),w) for w in W if prim(w)==w]; allK.sort()
print("10 lowest primitive words (K^2, K approx, word):")
for K,w in allK[:10]: print("  ",K,"%.9f"%float(K)**.5,w)
# heuristic-step-3 oriented: defect at a letter >=3
d3=sorted((K,w,e) for K,w,k,D,x,y,e in orb if any(int(m) and w[(i+1)%len(w)]>=3 for i,m in enumerate(e.split(","))))
print("lowest algB orbit with a nonzero defect at a letter>=3:",d3[0][0] if d3 else None,"%.6f"%float(d3[0][0])**.5 if d3 else "",d3[0][1:] if d3 else "")
# certificate for the minimiser
w=(1,2)
print("\nCERTIFICATE alpha=[1;1,2,1,2,..]=sqrt3 (a_0=1, h=0, P=(1,2)), N=6, (u,v0)=(3,-1):")
v0,u=-1,3; st=((v0)%6,(u+v0*1)%6); print(" states (s_{n-1},s_n) from n=0:",end=" ")
s=st;out=[]
for n in range(4): out.append((n%2,)+s); s=(s[1],(w[n%2]*s[1]+s[0])%6)
assert s==st; print(out,"period 4; Delta=12, C=(2,1); K^2 =",third(w,6,*st)[0])
assert third(w,6,*st)[0]==F(1,3)
print("\nP1-CROSSCHECK-COMPLETE")
