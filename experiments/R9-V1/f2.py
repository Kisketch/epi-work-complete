"""F2 driver: K side (f2_k) and L side (f2_l) are computed separately and compared as rationals."""
from fractions import Fraction as Fr
import f2_k,f2_l
def samples(Nmax):
    for N in range(1,Nmax+1):
        for u in range(N):
            for v in range(N): yield ("grid",u,v,N)
    for s in (1,-1):
        for i in range(-3,4):
            for j in range(-3,4): yield ("coset%+d"%s,3*s+6*i,-s+6*j,6)
    for N in (1,6):                     # registry S2
        for i in range(-3,4):
            for j in range(-3,4): yield ("lattice",N*i,N*j,N)
def compare(ks,L,coef=Fr(12),ecoef=Fr(12)):
    """Names of the checks that report a mismatch."""
    K2,o,e=ks; r=set()
    if K2!=coef*L*L: r.add("eq")
    if o!=coef*L*L: r.add("odd")
    if e>ecoef*L*L: r.add("even")
    return r
