"""Audit, item 7: reverse implication  e+pi != rho  ==>  S_rho  when the Schwarz
upper bound is r^(-M) * sup_{|z|=r}|F| (sup norm, not a coefficientwise l1 bound).

phi = e^z-1-z = z^2 psi,  lam = b(e^z+G)-a,  G = 16 atan(z/5)-4 atan(z/239).
 F = z^(2N) + phi^N [ (z-1) * sum_j (A_j + B_j z) phi^j + q*lam ],  all integers.
 R(1,x,y) = 1 + q (x-2)^N (bx+by-a)  =>  B_{F,rho} = b (d=0, nonzero).
Real solution: q0 = -1/((e-2)^N lam(1)) (needs lam(1) != 0, i.e. e+pi != rho),
 p = -(psi^-N + q0 lam)/(z-1); expand p in {phi^j, z phi^j} and round.

mpmath only FINDS the integers.  The CHECK uses Fractions: exact Taylor coefficients
k<KMAX, Cauchy tail from a rational l1 majorant on |z|=4.  Category 4 (finite rho)."""
from fractions import Fraction as Fr
from mpmath import mp, mpf
mp.dps = 120
KMAX = 160
R = Fr(101, 100)

def mul(a, b, n):
    out = [0*a[0]]*n
    for i, x in enumerate(a[:n]):
        if x == 0: continue
        for j in range(min(len(b), n-i)):
            if b[j] != 0: out[i+j] = out[i+j] + x*b[j]
    return out
def add(a, b): return [x+y for x, y in zip(a, b)]
def scal(c, a): return [c*x for x in a]

fact = [1]
for k in range(1, KMAX+5): fact.append(fact[-1]*k)
EXP = [Fr(1, fact[k]) for k in range(KMAX)]
G = [Fr(0)]*KMAX
for k in range(1, KMAX, 2):
    s = (-1)**((k-1)//2)
    G[k] = Fr(16*s, k*5**k) - Fr(4*s, k*239**k)
# control: G0 = log(1+z(1-z)/5), G0(0)=G0(1)=0 ; (5+z-z^2) G0' = 1-2z
G0 = [Fr(0)]*KMAX
d = [Fr(0)]*KMAX
for k in range(KMAX):
    rhs = Fr(1) if k == 0 else (Fr(-2) if k == 1 else Fr(0))
    d[k] = (rhs - (d[k-1] if k >= 1 else 0) + (d[k-2] if k >= 2 else 0))/5
for k in range(1, KMAX): G0[k] = d[k-1]/k
PHI = EXP[:]; PHI[0] -= 1; PHI[1] -= 1
assert PHI[0] == 0 and PHI[1] == 0

def lam_series(a, b, g=G):
    s = add(scal(Fr(b), EXP), scal(Fr(b), g)); s[0] -= a
    return s
def build(N, q, AB, lam):
    n = KMAX
    phiN = [Fr(0)]*n; phiN[0] = Fr(1)
    for _ in range(N): phiN = mul(phiN, PHI, n)
    inner = scal(Fr(q), lam); pw = [Fr(0)]*n; pw[0] = Fr(1)
    for (A, B) in AB:
        if A or B:
            # (z-1)(A+Bz) = -A + (A-B) z + B z^2
            inner = add(inner, mul([Fr(-A), Fr(A-B), Fr(B)]+[Fr(0)]*(n-3), pw, n))
        pw = mul(pw, PHI, n)
    F = mul(phiN, inner, n); F[2*N] += 1
    return F
# rational upper bounds on |z|=4: e^4<55; |phi|<=e^4-5<50 ; |G|<=16 atanh(4/5)+4 atanh(4/239)
# atanh(4/5)=log 3 < 1.0987 ; atanh(4/239) < 0.0168
E4, PHI4, G4 = Fr(55), Fr(50), Fr(10987*16, 10000)+Fr(4*168, 10000)
def tail_bound(N, q, AB, a, b):
    lam4 = b*(E4+G4)+abs(a)
    s = abs(q)*lam4 + sum(5*(abs(A)+4*abs(B))*PHI4**j for j, (A, B) in enumerate(AB))
    S4 = Fr(4)**(2*N) + PHI4**N*s
    x = R/4
    return S4*x**KMAX/(1-x)
def certify(N, q, AB, a, b, lam, with_tail=True):
    F = build(N, q, AB, lam)
    M = next(k for k, c in enumerate(F) if c != 0)
    sup = sum(abs(c)*R**k for k, c in enumerate(F))
    if with_tail: sup += tail_bound(N, q, AB, a, b)
    return F, M, b*sup/R**M          # rigorous bound for b*|F(1)| (Schwarz)

def find(N, a, b, J=24):
    n = 2*J+2*N+10
    e, pi = mp.e, mp.pi
    lam1 = b*(e+pi)-a
    q0 = -1/((e-2)**N*lam1)
    f2m = lambda c: mpf(c.numerator)/c.denominator
    lam = [f2m(c) for c in lam_series(a, b)[:n]]
    psi = [f2m(c) for c in PHI[2:n+2]]
    inv = [mpf(0)]*n; inv[0] = 1/psi[0]
    for k in range(1, n):
        inv[k] = -sum(psi[i]*inv[k-i] for i in range(1, k+1))/psi[0]
    w = [mpf(0)]*n; w[0] = mpf(1)
    for _ in range(N): w = mul(w, inv, n)
    num = [-(x+q0*y) for x, y in zip(w, lam)]
    # p = num/(z-1): p_k = -(num_0+...+num_k)
    p = []; s = mpf(0)
    for c in num: s += c; p.append(-s)
    ph = [f2m(c) for c in PHI[:n]]
    AB = []; pw = [mpf(0)]*n; pw[0] = mpf(1); res = p[:]
    for j in range(J):
        lead = pw[2*j]
        A = res[2*j]/lead
        res = [x-A*y for x, y in zip(res, pw)]
        B = res[2*j+1]/lead
        sh = [mpf(0)]+pw[:-1]
        res = [x-B*y for x, y in zip(res, sh)]
        AB.append((int(mp.nint(A)), int(mp.nint(B))))
        pw = mul(pw, ph, n)
    while AB and AB[-1] == (0, 0): AB.pop()
    return int(mp.nint(q0)), AB

print("rigorous certificate: B = b, d=0, need  b * r^-M * sup_{|z|=r}|F| < 1 (r=101/100)")
for (a, b) in [(6, 1), (5, 1), (41, 7), (88, 15)]:
    ok = False
    for N in range(4, 26):
        q, AB = find(N, a, b)
        F, M, bd = certify(N, q, AB, a, b, lam_series(a, b))
        if bd < 1:
            ok = True; break
    val = b*(1+q*(mp.e-2)**N*(b*(mp.e+mp.pi)-a))
    print(f"rho={a}/{b}: ok={ok} N={N} ord_0F={M} q={q} terms={len(AB)} bound<{float(bd):.6f}"
          f"  diag b*F(1)={mp.nstr(val,8)}")
    print("   (A_j,B_j) =", AB)
    if (a, b) == (6, 1): keep = (N, q, AB)

print("--- negative controls (must be rejected) ---")
N, q, AB = keep
for dq in (200, -200):
    _, M, bd = certify(N, q+dq, AB, 6, 1, lam_series(6, 1))
    print(f"perturb q by {dq}: bound={float(bd):.4f} rejected={bd >= 1}")
AB2 = [(AB[0][0]+200, AB[0][1])]+AB[1:]
_, M, bd = certify(N, q, AB2, 6, 1, lam_series(6, 1))
print(f"perturb A_0 by 200: bound={float(bd):.4f} rejected={bd >= 1}")
# true relation G0(1)=0 (class y=0): F(1)=1 for ALL integers, so no certificate can exist
import random
random.seed(1)
low = None
for _ in range(20):
    qq = random.randint(-200, 200); ab = [(random.randint(-9, 9), random.randint(-9, 9)) for _ in range(3)]
    F, M, bd = certify(5, qq, ab, 0, 1, scal(Fr(1), G0), with_tail=False)
    bd = float(bd); low = bd if low is None else min(low, bd)
print(f"control G0 (true relation, F(1)=1): min truncated-l1 bound over 20 random choices = {low:.4f} (diagnostic, must be >=1 up to truncation)")
