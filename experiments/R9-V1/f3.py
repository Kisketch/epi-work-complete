"""F3: set correspondences. Membership on the beta side and the xi side is coded separately,
each directly from its own definition; neither side calls the other."""
from fractions import Fraction as Fr
from q3 import *
PHI=TH/Q3(0,2)
# beta side: z=x+y r3 is in Lambda iff x and y are integers.
def beta_sets(z,b0=B0):
    s=set()
    if z.x.denominator==1 and z.y.denominator==1: s.add("0")
    for sg,nm in ((1,"+"),(-1,"-")):
        dx=z.x-sg*b0.x; dy=z.y-sg*b0.y
        if dx.denominator==1 and dy.denominator==1: s.add(nm)
    return s
# xi side: z=(U+V r3)/(2 r3) with U,V rational means 2*r3*z=U+V r3, so U=6y, V=2x.
def xi_sets(z,rep=(Fr(1,12),Fr(1,12)),flip=1):
    def in0(x,y): return (6*y)%1==0 and (2*x)%1==0
    s=set()
    if in0(z.x,z.y): s.add("0")
    if in0(z.x-flip*rep[0],z.y-flip*rep[1]): s.add("+")
    if in0(z.x+flip*rep[0],z.y+flip*rep[1]): s.add("-")
    return s
def check(beta,xi,b0=B0,rep=(Fr(1,12),Fr(1,12)),flip=1):
    B=beta_sets(beta,b0); X=xi_sets(xi,rep,flip); r=set()
    if ("0" in B)!=("0" in X): r.add("d")
    for s in "+-":
        if (s in B)!=(s in X): r.add("e_coset"+s)
    if bool(B&{"+","-"})!=bool(X&{"+","-"}): r.add("e_union")
    if len(B)>1 or len(X)>1: r.add("f")
    return r,B,X
H=Fr(1,2)
def boundary():
    base=[B0,-B0,B0*2,B0*3,B0*H,B0+H,B0+Q3(0,H),Q3(H),Q3(0,H),Q3(H,H)]
    return [b+s for b in base for s in (Q3(-1),Q3(0),Q3(1),R3)]
def grid(Nmax):
    for N in range(1,Nmax+1):
        for u in range(-2*N,2*N+1):
            for v in range(-2*N,2*N+1): yield Q3(Fr(u,N),Fr(v,N))
