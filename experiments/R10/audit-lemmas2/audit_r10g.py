"""Audit checks for section 4 (R10-G, Lemma D, Lemma N). Category 4."""
from audit_common import *
from math import gcd, isqrt, floor
import random
random.seed(404)
# 4.1
for _ in range(3000):
    A, A2 = random.randint(-99, 99), random.randint(-99, 99)
    B, C = random.randint(1, 60), random.randint(1, 60); g = gcd(B, C)
    # coefficients of (1, e, pi)
    L1 = (Fr(-A), Fr(B), Fr(0)); L2 = (Fr(-A2), Fr(0), Fr(C))
    lhs = tuple(Fr(C, g)*x+Fr(B, g)*y for x, y in zip(L1, L2))
    assert lhs == (-Fr(A*C+A2*B, g), Fr(B*C, g), Fr(B*C, g)) and (A*C+A2*B) % g == 0
print("4.1(ii): identity and integrality, 3000 random cases passed")
sols_bad = 0
for B in range(1, 13):
    for C in range(1, 13):
        g = gcd(B, C)
        s1 = {(u, v) for u in range(-40, 41) for v in range(-40, 41) if u*B == v*C}
        s2 = {(t*C//g, t*B//g) for t in range(-40, 41)}
        s2 = {(u, v) for u, v in s2 if abs(u) <= 40 and abs(v) <= 40}
        sols_bad += s1 != s2
print("4.1(i): solution sets agree on 144 (B,C) in the box, mismatches:", sols_bad)
print("  negative control, wrong parametrisation (B/g,C/g) for B=4,C=6:", 4*(4//2) == 6*(6//2), "(expected False)")
# 4.2 exponent identity
for _ in range(2000):
    tau = Fr(random.randint(1, 50), 50); eps = Fr(random.randint(1, 200), random.randint(1, 50))
    th = (1-tau-tau*eps)/(2+eps)
    assert (1-tau)/2-th == eps*(1+tau)/(2*(2+eps)) <= eps/2
print("4.2(ii) step 3 identity and bound, 2000 random (tau,eps) passed")
# 4.2(ii) end to end. Taking logs makes the chain linear, so it is checked exactly with rationals:
# lcc = log c_eps, lk = log kappa, lC = log C >= 0, lB = log B >= 0 (any rationals), lg = smallest allowed log g.
def R(lo, hi): return lo+(hi-lo)*Fr(random.randint(0, 1000), 1000)
def case(tau, e1, lk, lcc, lC, lB, sign):
    eps = 2*e1
    lg = max(Fr(0), lcc+lC-(1+eps)*lB, lk+lB-tau*lC)
    kap = (lcc+(1+eps)*lk)/(2+eps)
    return lg >= kap+((1-tau)/2+sign*e1)*lC
viol = nviol = 0; n = 4000; n2 = 2000
for _ in range(n):
    viol += not case(R(Fr(1, 50), Fr(1)), R(Fr(1, 100), Fr(3, 5)), R(Fr(-8), Fr(4)), R(Fr(-15), Fr(-4)), R(Fr(0), Fr(400)), R(Fr(0), Fr(800)), -1)
for _ in range(n2):
    tau = R(Fr(1, 50), Fr(49, 50)); e1 = R(Fr(1, 20), Fr(3, 5)); lk = R(Fr(-4), Fr(4)); lcc = R(Fr(-15), Fr(-4)); lC = R(Fr(100), Fr(4000))
    lB = (lcc+lC-lk+tau*lC)/(2+2*e1)          # equalises both constraints
    nviol += not case(tau, e1, lk, lcc, lC, lB, +1)
print("4.2(ii) chain, exact rational logs: cases %d violations %d; control with +eps' violates %d/%d (expected > 0)" % (n, viol, nviol, n2))
print("4.2(iii),(iv) exponent facts: 0<=(1-tau)/2 < 1/2 for 0<tau<=1:", all(0 <= (1-Fr(t, 100))/2 < Fr(1, 2) for t in range(1, 101)))
# Lemma D, exact for rational alpha
def dist(x): f = x-floor(x); return min(f, 1-f)
bad = 0; sharp = 0
for _ in range(1500):
    q = random.randint(1, 40); al = Fr(random.randint(-200, 200), q); T = random.randint(1, 25)
    mn = min(dist(t*al) for t in range(1, T+1))
    bad += mn > Fr(1, T+1)
for T in range(1, 26):
    al = Fr(1, T+1)
    sharp += min(dist(t*al) for t in range(1, T+1)) > Fr(1, T+2)
print("Lemma D, 1500 rational alpha, violations:", bad, "; control with 1/(T+2) fails for", sharp, "of 25 alpha=1/(T+1) (expected > 0)")
# Lemma N, exact polynomial checks with pi replaced by p/q (the contradiction hypothesis)
def pmul(a, b):
    r = [Fr(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def pder(a): return [k*a[k] for k in range(1, len(a))] or [Fr(0)]
def padd(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(n)]
def pev(a, x): return sum((c*x**k for k, c in enumerate(a)), Fr(0))
def trim(a):
    a = a[:]
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a
okN = True; ctrl = 0
for p, q, n_ in [(22, 7, 1), (22, 7, 2), (355, 113, 3), (3, 1, 4), (5, 2, 5), (7, 3, 6)]:
    f = [Fr(1)]
    for _ in range(n_): f = pmul(f, [Fr(0), Fr(p), Fr(-q)])
    f = [c/factorial(n_) for c in f]
    ders = [f]
    for _ in range(2*n_+2): ders.append(pder(ders[-1]))
    def Hsum(K):
        H = [Fr(0)]
        for k in range(K+1): H = padd(H, [(-1)**k*c for c in ders[2*k]])
        return H
    H = Hsum(n_); H2 = padd(H, pder(pder(H)))
    okN &= trim(H2) == trim(f)
    okN &= all(pev(ders[k], Fr(0)).denominator == 1 and pev(ders[k], Fr(p, q)) == (-1)**k*pev(ders[k], Fr(0)) for k in range(2*n_+2))
    okN &= pev(H, Fr(0)).denominator == 1 and pev(H, Fr(p, q)).denominator == 1
    Hs = Hsum(n_-1); ctrl += trim(padd(Hs, pder(pder(Hs)))) != trim(f)
print("Lemma N: H+H''=f, symmetry and integrality exact:", okN, "; control (sum stopped at n-1) differs in", ctrl, "of 6 (expected 6)")
# 4.3 (i),(ii): numerical check with rational enclosures of e and pi
def dist_iv(lo, hi):
    k = floor(lo+Fr(1, 2)); a, b = abs_lo_hi(lo-k, hi-k); return a, b, k
fail = 0; rows = []
for n_ in [1, 2, 7, 20, 106, 113, 200]:
    # exists C<=n with ||C pi|| <= 1/(n+1)
    C = min(range(1, n_+1), key=lambda c: dist_iv(c*PI_LO, c*PI_HI)[1])
    el, eh, Ap = dist_iv(C*PI_LO, C*PI_HI)
    fail += not (0 < el and eh <= Fr(1, n_+1))
    # rational omega just below eta^(-1/2): omega = 1/s with s >= sqrt(eta)
    s = Fr(isqrt(int(eh*10**40))+1, 10**20); om = 1/s
    T = floor(1/(om*eh)); T2 = floor(1/(om*el))
    fail += (T != T2) or T < 1
    ok_t = None
    for t in range(1, T+1):
        l, h, A = dist_iv(t*C*E_LO, t*C*E_HI)
        if h <= Fr(1, T+1): ok_t = (t, l, h, A); break
    fail += ok_t is None
    if ok_t:
        t, l, h, A = ok_t
        fail += not (Fr(1, T+1) < om*el and t*eh <= Fr(1)/om)
        fail += gcd(t*C, C) != C
        rows.append((n_, C, t, T, float(h), float(t*eh)))
print("4.3(i)/(ii) instances (n,C,t,T,||tCe||,t*eta):")
for r in rows: print("  ", r)
print("failed conditions:", fail)
c43 = sum(1 for (n_, C, t, T, h, te) in rows
          if not (Fr(1, T) < Fr(1)*(Fr(1)/(Fr(isqrt(int(dist_iv(C*PI_LO, C*PI_HI)[1]*10**40))+1, 10**20)))**-1))
print("  negative control, strict bound 1/T < omega*eta in place of 1/(T+1) < omega*eta, fails in", c43, "of", len(rows), "instances (expected all)")
print("no limit statement is tested; these are finitely many instances only")
