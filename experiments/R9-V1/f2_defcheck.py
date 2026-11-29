"""Separate recheck of the F2 claims directly from the definitions, sharing no code with
f2_k/f2_l/q3/f1. Pure integers. For each listed beta=(u+v r3)/N it evaluates
(||q_n beta||/delta_n)^2 (n=200..439) and ||xi theta^k|| (k=100..219), xi=theta beta/(2 r3),
as rational enclosures obtained from a bracket of sqrt3, with no residues, periods, limit
weights or traces. It then compares the maxima in the window with the F2 values, to 10^-40.
It covers only a finite window: it tests the F2 formulas; it does not prove a limsup."""
import json,time
from fractions import Fraction as Fr
from math import isqrt,floor
T=time.time(); PREC=2400
s=isqrt(3<<(2*PREC)); D=1<<PREC                # s/D < sqrt3 < (s+1)/D
def enc(a,b,c):                                # (a+b sqrt3)/c with integers, c>0 -> scaled integers
    lo,hi=(b*s,b*(s+1)) if b>=0 else (b*(s+1),b*s)
    return (Fr(a*D+lo,c*D),Fr(a*D+hi,c*D))
def nd(iv):                                    # ||.|| of a tiny interval; 1-Lipschitz enclosure
    x=iv[0]; w=iv[1]-iv[0]; f=x-floor(x); d=min(f,1-f)
    return (max(Fr(0),d-w),min(Fr(1,2),d+w))
def cf(nmax):                                  # integer algorithm (m+sqrt3)/d
    m,d,a=0,1,1; A=[1]
    for _ in range(nmax):
        m=d*a-m; d=(3-m*m)//d; a=(1+m)//d; A.append(a)
    return A
A=cf(440); p,q=[1,A[0]],[0,1]
for a in A[1:]: p.append(a*p[-1]+p[-2]); q.append(a*q[-1]+q[-2])
p,q=p[1:],q[1:]
n0,n1=200,440
DEL={}
for n in range(n0,n1):
    e=enc(-p[n],q[n],1)
    if e[1]<0: e=(-e[1],-e[0])
    assert e[0]>0
    DEL[n]=(q[n]*e[0],q[n]*e[1])
TP=[(1,0)]
for _ in range(221): x,y=TP[-1]; TP.append((2*x+3*y,x+2*y))
EPS=Fr(1,10**40)
raw=json.load(open("f2_raw_full.json"))
n=bad=0; maxper=0
for kind,u,v,N,mo,me,m,perK,perL in raw:
    if kind=="grid" and N>12: continue
    n+=1; maxper=max(maxper,perK,2*perL)
    best={0:(Fr(0),Fr(0)),1:(Fr(0),Fr(0))}
    for k in range(n0,n1):
        z=nd(enc(u*q[k],v*q[k],N)); d=DEL[k]
        r=((z[0]/d[1])**2,(z[1]/d[0])**2); b=best[k%2]
        best[k%2]=(max(b[0],r[0]),max(b[1],r[1]))
    bl=(Fr(0),Fr(0))
    for k in range(100,220):
        # xi theta^k = theta^(k+1)(u+v r3)/(2 N r3) = (3V + U r3)/(6N), theta^(k+1)(u+v r3)=U+V r3
        x,y=TP[k+1]; U=x*u+3*y*v; V=x*v+y*u
        z=nd(enc(3*V,U,6*N)); bl=(max(bl[0],z[0]),max(bl[1],z[1]))
    for val,iv in ((Fr(12*mo*mo,N*N),best[1]),(Fr(3*me*me,N*N),best[0]),(Fr(m,N),bl)):
        if not(iv[0]>=val-EPS and iv[1]<=val+EPS):
            bad+=1; print("MISMATCH",kind,u,v,N,str(val),float(iv[0]),float(iv[1]))
print(f"entries rechecked={n}, comparisons={3*n}, mismatches={bad}, tolerance=10^-40")
print(f"largest period among them (in n)={maxper}, window length={n1-n0}; window covers at least one period: {maxper<=n1-n0}")
print(f"seconds={time.time()-T:.2f}"); print("=== DONE f2_defcheck ===")
