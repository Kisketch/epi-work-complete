#!/usr/bin/env python3
"""R8-U5 P0 (g0).  Stdlib only.
(1) two independent implementations of U3(d): f1 = matrix products as in the statement (S1_verify_U3_U4.K2_formula);
    f2 = continuants + an explicit list of p_n,q_n mod N (no matrices, algB.data).  Exact Fractions, compared with expected values.
(2) direct check from the definition with OUTWARD-ROUNDED interval arithmetic (integers scaled by 2^PREC, floor/ceil),
    q_n,p_n from the integer recurrence, alpha enclosed via isqrt.  A finite consistency check only; it does not give the limsup.
"""
import sys,io,contextlib
from fractions import Fraction as F
from math import isqrt
from algB import data
with contextlib.redirect_stdout(io.StringIO()): from S1_verify_U3_U4 import K2_formula as f1
def f2(pre,b,N,u,v0):
    h=len(pre)-1;p=len(b);C,tr,Dl=data(tuple(b))
    pq=[(1,0),(pre[0],1)]                     # n=-1,0
    n=0; best=F(0); seen={}
    while True:
        if n>=h:
            s=(u*pq[-1][1]+v0*pq[-1][0])%N; sm=(u*pq[-2][1]+v0*pq[-2][0])%N; j=(n-h)%p
            if (j,sm,s) in seen: assert seen[(j,sm,s)]==h; return best
            seen[(j,sm,s)]=n; best=max(best,F(Dl*min(s,N-s)**2,(N*C[j])**2))
        a=pre[n+1] if n+1<=h else b[(n-h)%p]
        pq.append((a*pq[-1][0]+pq[-2][0],a*pq[-1][1]+pq[-2][1])); n+=1
PREC=12000; ONE=1<<PREC
def fl(a,b): return a//b
def ce(a,b): return -((-a)//b)
def interval(a0,b,D,num,den,beta,nmax):
    """alpha=(num[0]+num[1]sqrt D)/den ; beta=(x+y sqrt D)/z.  returns max over n of enclosures (lo,hi), scaled"""
    r=isqrt(D*ONE*ONE); rl,rh=r,r+1
    def enc(x,y,z):      # (x+y sqrtD)/z, z>0
        lo=x*ONE+(y*rl if y>=0 else y*rh); hi=x*ONE+(y*rh if y>=0 else y*rl); return fl(lo,z),ce(hi,z)
    al,ah=enc(num[0],num[1],den); bl,bh=enc(*beta)
    p1,q1,p0,q0=a0,1,1,0; out=[]
    for n in range(nmax):
        el,eh=q1*al-p1*ONE,q1*ah-p1*ONE
        assert el>0 or eh<0, "precision exhausted"
        if el<0: el,eh=-eh,-el
        tl,th=q1*el,q1*eh
        xl,xh=q1*bl,q1*bh; k=(2*xl+ONE)//(2*ONE)     # nearest integer
        dl,dh=xl-k*ONE,xh-k*ONE
        assert 2*abs(dl)<=ONE and 2*abs(dh)<ONE, "tie/ambiguous rounding"
        if dl<0<dh: lo,hi=0,max(-dl,dh)
        elif dh<=0: lo,hi=-dh,-dl
        else: lo,hi=dl,dh
        out.append((F(fl(lo*ONE,th),ONE),F(ce(hi*ONE,tl),ONE)))
        a=b[n%len(b)]; p0,p1=p1,a*p1+p0; q0,q1=q1,a*q1+q0
    return out
G=[([0],[1],3,1,0,F(5,9),5,(-1,1),2,(1,0,3)),([0],[2],4,1,1,F(1,2),2,(-1,1),1,(0,1,4)),([1],[1,2],6,3,-1,F(1,3),3,(0,1),1,(3,-1,6))]
for bb in range(3,9): D=bb*bb+4; G.append(([0],[bb],D,bb,2,F(bb*bb,D),D,(-bb,1),2,(0,1,D)))
for pre,b,N,u,v0,exp,D,num,den,beta in G:
    a,c=f1(pre,b,N,u,v0)[0],f2(pre,b,N,u,v0); assert a==c==exp
    # beta=(u+v0 alpha)/N as an exact identity in the basis (1,sqrt D)
    assert F(beta[0],beta[2])==F(u,N)+F(v0*num[0],N*den) and F(beta[1],beta[2])==F(v0*num[1],N*den)
    nmax=1000; I=interval(pre[0],b,D,num,den,beta,nmax)
    tail=I[200:]; hi=max(x[1] for x in tail); lo=max(x[0] for x in tail); w=max(x[1]-x[0] for x in tail)
    eps=F(1,10**30)
    # enclosure of the max over 200<=n<1000 brackets sqrt(exp) up to 1e-30 (compare squares, all rational)
    assert (lo-eps)**2<exp<(hi+eps)**2 and w<eps and hi-lo<eps
    print("alpha=[%s;(%s)] N=%d (u,v0)=(%d,%d): f1=f2=%s=expected; interval max_{200<=n<1000} R_n in [sqrt(K^2)-1e-30, +1e-30], max width<1e-30"%(pre[0],",".join(map(str,b)),N,u,v0,a))
import random
rng=random.Random(8); n=0
for _ in range(3000):
    pre=[rng.randrange(-4,5)]+[rng.randrange(1,9) for _ in range(rng.randrange(4))]; b=[rng.choice([1,1,2,3,5,40]) for _ in range(rng.randrange(1,8))]
    N=rng.randrange(2,61);u=rng.randrange(-99,99);v=rng.randrange(-99,99)
    if u%N==0 and v%N==0: continue
    assert f1(pre,b,N,u,v)[0]==f2(pre,b,N,u,v); n+=1
print("f1==f2 on",n,"random (prefix,period,N,u,v0), seed 8")
print("P0-CALIBRATION-COMPLETE: PASS")
