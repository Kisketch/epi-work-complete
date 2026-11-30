"""Audit checks for section 3 (R10-A): true vanishing identities, exact arithmetic. Category 4."""
from audit_common import *
from math import gcd, lcm
import random
random.seed(303)
def nullvec(rows, n):
    """One rational null vector of rows (list of length-n lists), or None."""
    A = [r[:] for r in rows]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        iv = A[r][c]; A[r] = [x/iv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]; A[i] = [x-f*y for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
        if r == len(A): break
    free = [c for c in range(n) if c not in piv]
    if not free: return None
    v = [Fr(0)]*n
    for c in free: v[c] = Fr(random.randint(1, 3))
    for i, c in enumerate(piv): v[c] = -sum(A[i][f]*v[f] for f in free)
    return v
def G_log(n):  return [Fr(0)]+[Fr(-1, k) for k in range(1, n)]                 # log(1-z)
def G_atan(n): return [Fr(0) if k % 2 == 0 else Fr((-1)**((k-1)//2), k) for k in range(n)]
def G_geo(n):  return [Fr(1, 3**k) for k in range(n)]                          # 1/(1-z/3)
def lcmden(xs):
    D = 1
    for x in xs: D = lcm(D, x.denominator)
    return D
def build(z0, Gs, dP, d, dS, M):
    """Find P,Q,S_i in Z[z] (deg<=dP,d,dS) with P+Q e^{z/z0}+sum S_i G_i = O(z^M)."""
    beta = 1/z0
    ex = [beta**k/factorial(k) for k in range(M)]
    G = [g(M) for g in Gs]
    nv = (dP+1)+(d+1)+len(Gs)*(dS+1)
    rows = []
    for k in range(M):
        row = [Fr(1) if j == k else Fr(0) for j in range(dP+1)]
        row += [ex[k-j] if j <= k else Fr(0) for j in range(d+1)]
        for g in G: row += [g[k-j] if j <= k else Fr(0) for j in range(dS+1)]
        rows.append(row)
    v = nullvec(rows, nv)
    if v is None: return None
    m = lcmden(v); v = [int(x*m) for x in v]
    g0 = 0
    for x in v: g0 = gcd(g0, x)
    v = [x//g0 for x in v]
    P = v[:dP+1]; Q = v[dP+1:dP+d+2]
    return P, Q, G
stats = {"tests": 0, "int_fail": 0, "Y_fail": 0, "bound_fail": 0, "R101_fail": 0, "X0": 0}
neg = {"D=1 breaks D*q_k integrality": 0, "L=M-2 breaks Y integrality": 0}
cases = []
for (a, b) in [(1, 1), (1, 2), (-1, 3), (3, 2), (2, 1), (2, 4), (-5, 3), (7, 5)]:
    for Gs in ([G_log], [G_atan, G_geo], [G_log, G_atan]):
        for (dP, d, dS) in [(3, 1, 2), (4, 2, 3), (5, 0, 4), (2, 3, 4)]:
            M = (dP+1)+(d+1)+len(Gs)*(dS+1)-1
            if M > d: cases.append((a, b, Gs, dP, d, dS, M))
for a, b, Gs, dP, d, dS, M in cases:
    z0 = Fr(a, b)
    r = build(z0, Gs, dP, d, dS, M)
    if r is None: continue
    P, Q, G = r
    while len(Q) > 1 and Q[-1] == 0: Q = Q[:-1]
    if not any(Q): continue
    d = len(Q)-1
    D = lcmden([x for g in G for x in g[:M]])
    beta = 1/z0
    q = [sum((Fr(Q[j])*beta**(k-j)/factorial(k-j) for j in range(min(d, k)+1)), Fr(0)) for k in range(M)]
    stats["tests"] += 1
    if any((D*x).denominator != 1 for x in q): stats["int_fail"] += 1
    if any(x.denominator != 1 for x in q): neg["D=1 breaks D*q_k integrality"] += 1
    L = max(d, M-1)
    Qz = sum(Fr(c)*z0**j for j, c in enumerate(Q))
    T = sum(x*z0**k for k, x in enumerate(q))
    X, Y = D*b**L*Qz, -D*b**L*T
    if X.denominator != 1 or Y.denominator != 1: stats["Y_fail"] += 1
    if (D*b**max(d, M-2)*T).denominator != 1: neg["L=M-2 breaks Y integrality"] += 1
    Emax = D*b**L*max(abs(c) for c in Q)*(d+1)*max(Fr(1), abs(z0))**d
    lo, hi = imul(X, E_LO, E_HI); lo += Y; hi += Y
    alo, ahi = abs_lo_hi(lo, hi)
    if ahi > E_LO*Emax/factorial(M-d): stats["bound_fail"] += 1
    if X == 0: stats["X0"] += 1
    elif factorial(M-d) > 152*E_LO*Emax**3: stats["R101_fail"] += 1
    if abs(X) > Emax: stats["bound_fail"] += 1
print("true vanishing identities tested:", stats)
print("negative controls that fired (count of identities):", neg)
print("  note: 'D=1' works as a control. 'L=M-2' never fired on these identities, so it is NOT a working control here;")
print("  the replacement below uses Q=z^(M-1), P=-z^(M-1), D=1, for which b^(M-1) is needed exactly.")
good = fired = 0; tot = 0
for (a, b) in [(1, 2), (-1, 3), (3, 2), (-5, 3), (7, 5)]:
    for M in range(2, 12):
        z0 = Fr(a, b); d = M-1; tot += 1            # z^(M-1)(e^{beta z}-1) = O(z^M), M > d, q_{M-1}=1
        T = z0**(M-1)
        good += (b**max(d, M-1)*T).denominator == 1
        fired += (b**(M-2)*T).denominator != 1
print("replacement control: stated L gives an integer in %d/%d, L=M-2 fails in %d/%d (expected all)" % (good, tot, fired, tot))

# (3.1)/(F1) tail bound sharpness control with d=0: Q=(M-1)!, P=-(M-1)! * truncated exp, z0=1.
fires = 0; okc = 0
for M in range(2, 15):
    tail_lo = factorial(M-1)*(E_LO-sum(Fr(1, factorial(k)) for k in range(M)))
    tail_hi = factorial(M-1)*(E_HI-sum(Fr(1, factorial(k)) for k in range(M)))
    E0 = factorial(M-1)
    okc += tail_hi <= E_LO*E0/factorial(M)
    fires += tail_lo > E_HI*E0/factorial(M+1)
print("d=0, z0=1, M=2..14: stated bound holds %d/13; with (M+1)! instead it fails %d times (expected > 0)" % (okc, fires))

# (b): log m! >= (1-1/e) c N  for m >= x = cN/log N, c >= e, checked with intervals; and log E <= A N.
from mpmath import iv, mp
mp.dps = iv.dps = 40
bad = 0; badneg = 0; tested = 0
for c in [iv.e, iv.mpf(3), iv.mpf(10), iv.mpf(100), iv.mpf(5000)]:
    for N in [2, 3, 4, 7, 15, 50, 1000, 10**6, 10**12, 10**40]:
        x = c*N/iv.log(iv.mpf(N))
        f = x*iv.log(x)-x
        tested += 1
        bad += not ((f - (1-1/iv.e)*c*N).a >= 0)     # certified by interval arithmetic
for N in [4, 15, 50]:
    c = iv.mpf('0.5'); x = c*N/iv.log(iv.mpf(N)); f = x*iv.log(x)-x
    badneg += f.b < ((1-1/iv.e)*c*N).a
print("(b) step 6: x log x - x >= (1-1/e)cN for c>=e, cases %d, violations %d" % (tested, bad))
print("  negative control c=0.5 violates it in %d of 3 cases (expected > 0)" % badneg)
strict = all((2+t)*N > 1+t+0*N for N in range(1, 50) for t in [Fr(0), Fr(5), Fr(100)])
print("step 8: 1+t+3AN < (2+t+3A)N already for N>=1 (t>=0), since 1+t < 2+t <= (2+t)N:", strict)
badE = 0; ctrlE = 0
for _ in range(3000):
    Gam = iv.mpf(random.uniform(1.01, 20)); Kf = random.uniform(1, 6); K = iv.mpf(Kf); N = random.randint(2, 300)
    b = random.randint(1, 30); z = iv.mpf(random.randint(1, 60))/b
    Mx = int(Kf*N); M = random.randint(1, Mx); d = random.randint(0, M-1)
    mx = iv.log(z) if z.a > 1 else iv.mpf(0)
    A = (K+1)*iv.log(Gam)+K*iv.log(iv.mpf(b))+K+K*mx
    logE = M*iv.log(Gam)+(M-1)*iv.log(iv.mpf(b))+N*iv.log(Gam)+iv.log(iv.mpf(d+1))+d*mx
    badE += not ((A*N - logE).a >= 0)                # certified by interval arithmetic
    # control: drop the N log Gamma contribution of ||Q|| (K instead of K+1), extremal M, d=0
    A2 = A-iv.log(Gam); logE2 = Mx*iv.log(Gam)+(Mx-1)*iv.log(iv.mpf(b))+N*iv.log(Gam)
    ctrlE += (logE2 - A2*N).a > 0
print("step 7: log E <= A N certified on 3000 random parameter sets, not certified:", badE)
print("  negative control with K log Gamma in place of (K+1) log Gamma: certified violations", ctrlE, "(expected > 0)")
