"""Exact Q(sqrt3) arithmetic for g0, F1, F3. NOT used by f2_k.py, f2_l.py, f2_defcheck.py."""
from fractions import Fraction as Fr
from math import isqrt, lcm
class Q3:
    __slots__=("x","y")
    def __init__(s,x=0,y=0): s.x=Fr(x); s.y=Fr(y)
    def __add__(a,b): b=w(b); return Q3(a.x+b.x,a.y+b.y)
    def __sub__(a,b): b=w(b); return Q3(a.x-b.x,a.y-b.y)
    def __neg__(a): return Q3(-a.x,-a.y)
    def __mul__(a,b): b=w(b); return Q3(a.x*b.x+3*a.y*b.y,a.x*b.y+a.y*b.x)
    def inv(a):
        n=a.x*a.x-3*a.y*a.y          # n=0 only for a=0
        return Q3(a.x/n,-a.y/n)
    def __truediv__(a,b): return a*w(b).inv()
    def __eq__(a,b): b=w(b); return a.x==b.x and a.y==b.y
    def __hash__(a): return hash((a.x,a.y))
    def sign(a):
        x,y=a.x,a.y
        if x>=0 and y>=0: return int(x>0 or y>0)
        if x<=0 and y<=0: return -1
        d=x*x-3*y*y                  # opposite signs, d!=0
        return (1 if d>0 else -1) if x>0 else (1 if d<0 else -1)
    def floor(a):
        c=lcm(a.x.denominator,a.y.denominator); p=int(a.x*c); b=int(a.y*c)
        s=isqrt(3*b*b) if b>=0 else -isqrt(3*b*b)-1
        return (p+s)//c              # floor(floor(X)/c)=floor(X/c)
    def __repr__(a): return f"({a.x})+({a.y})r3"
def w(b): return b if isinstance(b,Q3) else Q3(b)
R3=Q3(0,1); TH=Q3(2,1); TB=Q3(2,-1); B0=Q3(Fr(1,2),Fr(-1,6))
def cf_sqrt3(n_max):
    """Continued-fraction algorithm on sqrt3 with exact floors; returns a,p,q for 0..n_max."""
    a=[];x=R3
    for _ in range(n_max+1):
        t=x.floor(); r=x-t
        assert r.sign()>0 and (r-1).sign()<0
        a.append(t); x=Q3(1)/r
    p=[a[0]];q=[1];pm,qm=1,0
    for n in range(n_max):
        pn=a[n+1]*p[n]+pm; qn=a[n+1]*q[n]+qm
        pm,qm=p[n],q[n]; p.append(pn); q.append(qn)
    return a,p,q
