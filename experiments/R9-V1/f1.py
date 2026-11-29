"""F1: finite n only (category 4). Intervals have exact Fraction endpoints, so every operation is
exact; the only enclosures are isqrt / integer cube root brackets. No floating point.
Non-torsion samples (none lies in Q(sqrt3)):
 sqrt2: if sqrt2=a+b sqrt3 (a,b rational), squaring forces ab=0, so 2=a^2 or 6=(3b)^2, impossible.
 sqrt5: in the same way, 5=a^2 or 15=(3b)^2, impossible.
 cbrt2: degree 3 over Q (X^3-2 is irreducible), and 3 does not divide 2.
 sqrt2+sqrt3: otherwise sqrt2 would be in Q(sqrt3).
 Negation and adding beta0 (which is in Q(sqrt3)) preserve non-membership."""
from fractions import Fraction as Fr
from math import isqrt
from q3 import *
C_OK=TH/Q3(0,2); C_C1=TH/R3; C_C2=Q3(1)/Q3(0,2)
A,P,Q=cf_sqrt3(402)
def term_bad(kmax=199,c=C_OK,sel=1):
    """q_{2k+sel} = c*theta^k - thetabar^(k+1)/(2sqrt3), the coefficient form of the error formula."""
    bad=[]; a=c; b=TB/Q3(0,2)
    for k in range(kmax+1):
        if not (Q3(Q[2*k+sel])==a-b): bad.append(k)
        a=a*TH; b=b*TB
    return bad
def spec_identity_bad(kmax=199):
    bad=[]; t,s=TH,TB
    for k in range(kmax+1):
        if not (Q3(Q[2*k+1])-(t-s)/Q3(0,2)==Q3(0)): bad.append(k)
        t=t*TH; s=s*TB
    return bad
def even_bad(kmax=199):
    return [k for k in range(kmax+1) if Q[2*k]!=Q[2*k+1]-(Q[2*k-1] if k else 0)]
# ---- intervals (lo,hi) with Fraction endpoints ----
def sq(n,b): r=isqrt(n<<(2*b)); return (Fr(r,1<<b),Fr(r+1,1<<b))
def cb2(b):
    n=2<<(3*b); lo,hi=0,1<<(b+1)
    while hi-lo>1:
        m=(lo+hi)//2
        if m*m*m<=n: lo=m
        else: hi=m
    assert lo**3<=n<(lo+1)**3
    return (Fr(lo,1<<b),Fr(lo+1,1<<b))
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[1],-a[0])
def mul(a,b):
    z=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]); return (min(z),max(z))
def iabs(a):
    if a[0]>=0: return a
    if a[1]<=0: return neg(a)
    return (Fr(0),max(-a[0],a[1]))
def emb(z,r3): return add((z.x,z.x),mul((z.y,z.y),r3))
def dist(x):
    f=x.numerator//x.denominator; y=x-f; return min(y,1-y)
def idist(a):
    """Rigorous range of ||.|| on [lo,hi]: 0 / 1/2 if an integer / half-integer is inside."""
    lo,hi=a; d0,d1=dist(lo),dist(hi)
    ci=-((-lo.numerator)//lo.denominator)<=hi            # ceil(lo)<=hi
    h=lo-Fr(1,2); ch=-((-h.numerator)//h.denominator)+Fr(1,2)<=hi
    return (Fr(0) if ci else min(d0,d1), Fr(1,2) if ch else max(d0,d1))
BASE={"sqrt2":lambda b:sq(2,b),"sqrt5":lambda b:sq(5,b),"cbrt2":cb2,"sqrt2+sqrt3":lambda b:add(sq(2,b),sq(3,b))}
SAMPLES=[(n,s,o) for n in BASE for s in (1,-1) for o in (0,1)]
def name(S): return ("-" if S[1]<0 else "")+"("+S[0]+")"+("+beta0" if S[2] else "")
def beta_iv(S,b):
    z=BASE[S[0]](b)
    if S[1]<0: z=neg(z)
    return add(z,emb(B0,sq(3,b))) if S[2] else z
BITS=[64,128,256,512,1024,2048,4096]
def interval_run(S,c=C_OK,kmax=100):
    res={"pass":0,"viol":[],"inc":[],"eff":0,"maxbits":0}
    ck=c; inv=TH                                          # thetabar^(k+1)=1/theta^(k+1)
    for k in range(kmax+1):
        st=None
        for b in BITS:
            r3=sq(3,b); be=beta_iv(S,b)
            l=idist(mul((Fr(Q[2*k+1]),)*2,be)); m=idist(mul(be,emb(ck,r3)))
            lhs=iabs(add(l,neg(m)))
            t=emb(inv,r3); ab=iabs(be)
            num=mul(ab,(1/t[1],1/t[0])); rhs=mul(num,(1/r3[1],1/r3[0]))
            if lhs[1]<rhs[0]: st="pass"
            elif lhs[0]>=rhs[1]: st="viol"
            if st: break
        res["maxbits"]=max(res["maxbits"],b)
        if st=="pass":
            res["pass"]+=1
        elif st=="viol": res["viol"].append(k)
        else: res["inc"].append(k)
        if rhs[1]<Fr(1,2): res["eff"]+=1
        ck=ck*TH; inv=inv*TH
    return res
