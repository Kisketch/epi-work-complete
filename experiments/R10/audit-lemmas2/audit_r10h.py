"""Audit checks for section 6 (R10-H) with poles at 0 and nontrivial G_i. Category 4."""
from audit_common import *
from math import lcm
from mpmath import iv, mp
import random
random.seed(606)
mp.dps = iv.dps = 40
KM = 90; SH = 4                                     # Laurent series stored with shift SH: index n <-> z^(n-SH)
def lmul(a, b):                                     # power series product, truncated
    n = min(len(a), len(b)); r = [Fr(0)]*n
    for i, x in enumerate(a):
        if x:
            for j in range(n-i): r[i+j] += x*b[j]
    return r
def ser(num, den, n):                               # num/den as power series, den[0] != 0
    r = []
    for k in range(n):
        v = Fr(num[k]) if k < len(num) else Fr(0)
        v -= sum(Fr(den[j])*r[k-j] for j in range(1, min(k, len(den)-1)+1)); r.append(v/den[0])
    return r
n = KM+1+SH
def expo(beta): return [beta**k/factorial(k) for k in range(n)]
def den(xs):
    D = 1; out = []
    for x in xs: D = lcm(D, x.denominator); out.append(D)
    return out                                       # out[k] = D_k
G1 = [Fr(1)]+[Fr(0)]*(n-1)
Glog = [Fr(0)]+[Fr(-1, k) for k in range(1, n)]
Ggeo = [Fr(1, 2**k) for k in range(n)]
def padmul(poly, f): return lmul([Fr(c) for c in poly]+[Fr(0)]*(n-len(poly)), f)
examples = []
# each: name, beta, V, Q=VU, [R_i=V S_i], [G_i]; F = (Q e^{beta z}+sum R_i G_i)/V
examples.append(("(e^z-1)/z", Fr(1), [0, 1], [1], [[-1]], [G1]))
examples.append(("(e^{z/2}-1-z/2)/z^2", Fr(1, 2), [0, 0, 2], [2], [[-2, -1]], [G1]))
examples.append(("e^{-3z/2}/(2-z)+log(1-z)", Fr(-3, 2), [2, -1], [1], [[2, -1]], [Glog]))
examples.append(("((z-3)e^z + 3/(1-z/2))/z", Fr(1), [0, 1], [-3, 1], [[3]], [Ggeo]))
examples.append(("e^{2z/3}, r=0", Fr(2, 3), [1], [1], [], []))
for name, beta, V, Q, Rs, Gs in examples:
    VF = padmul(Q, expo(beta))
    Gt = [Fr(0)]*n
    for Rp, G in zip(Rs, Gs): Gt = [x+y for x, y in zip(Gt, padmul(Rp, G))]
    tot = [x+y for x, y in zip(VF, Gt)]               # V F
    v = next(i for i, c in enumerate(V) if c)          # order of V at 0
    assert all(x == 0 for x in tot[:v]), name
    Fs = ser(tot[v:], V[v:], KM+1)
    tot = tot[:KM+1]
    DF, DVF = den(Fs), den(tot)
    DG = [den(G[:KM+1]) for G in Gs]
    okdiv = all(DF[k] % DVF[k] == 0 for k in range(KM+1))
    d = len(Q)-1; div2 = True; okformula = True; okpsi = True
    C1 = sum(abs(c)*abs(beta)**(-j) for j, c in enumerate(Q))
    def Psi(k):
        t = Fr(0)
        for j, c in enumerate(Q):
            f = 1
            for i in range(j): f *= (k-i)
            t += c*beta**(-j)*f
        return t
    qk = padmul(Q, expo(beta))
    roots = [k for k in range(KM+1) if Psi(k) == 0]
    for k in range(KM+1):
        okformula &= qk[k] == beta**k*Psi(k)/factorial(k)
        Dl = 1
        for dg in DG: Dl *= dg[k]
        div2 &= (DVF[k]*Dl) % qk[k].denominator == 0
        if k >= 1: okpsi &= abs(Psi(k)) <= C1*Fr(k)**d
        if qk[k] != 0 and k >= 1:
            okpsi &= qk[k].denominator*abs(beta)**k*C1*Fr(k)**d >= factorial(k)       # (6.3)
    k0 = max(roots+[0])+1
    gam = iv.mpf(0)
    for dg in DG: gam += max((iv.log(iv.mpf(dg[m]))/(m+1)).b for m in range(KM+1))
    C2 = 1+abs(iv.log(abs(iv.mpf(beta.numerator)/beta.denominator)))+abs(iv.log(iv.mpf(C1.numerator)/C1.denominator))+d+2*gam
    Cp = max(C2.b, iv.log(iv.mpf(k0)).b)
    bad = sum(1 for k in range(1, KM+1) if not (iv.log(iv.mpf(DF[k])).a >= (k*iv.log(iv.mpf(k))-Cp*k).b))
    ctrl = sum(1 for k in range(1, KM+1) if iv.log(iv.mpf(DF[k])).b < (k*iv.log(iv.mpf(k))+k).a)
    print("%-28s D_k(VF)|D_k(F): %s; nu_k | D_k(VF)Delta_k: %s; (6.2): %s; Psi bound and (6.3): %s; roots of Psi: %s; bound not certified: %d; control C'=-1 fails %d times"
          % (name, okdiv, div2, okformula, okpsi, roots, bad, ctrl))
# control: (6.2) with beta^{+j} instead of beta^{-j} in Psi
Q = [1, 2]; beta = Fr(1, 2)
qk = padmul(Q, expo(beta))
print("control, Psi built with beta^(+j): matches for k=0..20:", all(qk[k] == beta**k*(Q[0]+Q[1]*beta*k)/factorial(k) for k in range(21)), "(expected False)")
# control: dropping Delta_k from the divisibility, with the cancelling example (e^z + sum R_i G_i) chosen so VF loses denominators
trunc = [Fr(1, factorial(k)) for k in range(21)]
D20 = den(trunc)[-1]
Gneg = [-x for x in trunc]
tot = [x+y for x, y in zip(trunc, Gneg)]
print("control, nu_k | D_k(VF) without Delta_k (G=-e^z truncated, so VF=0 up to k=20):", all(den(tot)[k] % trunc[k].denominator == 0 for k in range(21)), "(expected False)")
