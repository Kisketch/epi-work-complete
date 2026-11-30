# Audit of sections 3 and 4. Category 4 (finite checks), not a proof.
from fractions import Fraction as Fr
from math import factorial, gcd, lcm, floor
import random
from mpmath import iv
iv.prec = 400
random.seed(3)
def ivF(x): x = Fr(x); return iv.mpf(x.numerator)/iv.mpf(x.denominator)
def sure(c): return c is True
def e_enc(n=250):
    s = sum(Fr(1, factorial(k)) for k in range(n+1)); return s, s+Fr(2, factorial(n+1))
def atan_inv(m, n):
    s = sum((Fr((-1)**k, (2*k+1)*m**(2*k+1)) for k in range(n)), Fr(0))
    t = s+Fr((-1)**n, (2*n+1)*m**(2*n+1)); return min(s, t), max(s, t)
def pi_enc(n=300):
    a, b = atan_inv(5, n), atan_inv(239, n//3); return 16*a[0]-4*b[1], 16*a[1]-4*b[0]
E, PI = e_enc(), pi_enc()
assert E[1]-E[0] < Fr(1, 10**200) and 0 < PI[1]-PI[0] < Fr(1, 10**200)
def c_eps(eps): return Fr(1)/(120+32/Fr(eps))

# ---- 3(a): genuine relations P + Q e^{beta z} + sum S_i G_i = O(z^M) ----
def mul(a, b, n):
    r = [Fr(0)]*n
    for i, x in enumerate(a[:n]):
        if x:
            for j, y in enumerate(b[:n-i]): r[i+j] += x*y
    return r
def inv(a, n):
    r = [1/Fr(a[0])]
    for k in range(1, n): r.append(-sum(a[j]*r[k-j] for j in range(1, min(k, len(a)-1)+1))/Fr(a[0]))
    return r
def den(fs, m):
    D = 1
    for f in fs:
        for c in f[:m+1]: D = lcm(D, Fr(c).denominator)
    return D
runs = x0 = x1 = neg_den = neg_L = neg_fact = neg_rel = 0
for it in range(250):
    a = random.choice([1, -1, 2, -3, 5]); b = random.choice([1, 2, 3, 4])   # not nec. reduced
    z0 = Fr(a, b); beta = 1/z0
    d = random.randrange(0, 5); Md = random.randrange(1, 7); M = d+Md; n = M+3
    Q = [Fr(random.randrange(-5, 6)) for _ in range(d)]+[Fr(random.choice([1, -2, 3]))]
    if it % 5 == 0 and d >= 1:    # force Q(z0)=0 : Q=(b z-a)*R
        R = [Fr(random.randrange(-3, 4)) for _ in range(d-1)]+[Fr(1)]
        Q = [Fr(0)]*(d+1)
        for i, c in enumerate(R): Q[i] -= a*c; Q[i+1] += b*c
    r = random.choice([1, 2, 3])
    ex = [beta**k/factorial(k) for k in range(n)]
    QE = mul(Q, ex, n)
    P = [Fr(random.randrange(-9, 10)) for _ in range(n)]           # deg P may exceed M
    S = [[Fr(random.choice([1, -1]))]+[Fr(random.randrange(-3, 4)) for _ in range(n-1)]]
    G = [None]
    for i in range(1, r):
        S.append([Fr(random.randrange(-3, 4)) for _ in range(n)])
        G.append([Fr(random.randrange(-5, 6), random.randrange(1, 6)) for _ in range(n)])
    rhs = [-(x+y) for x, y in zip(P, QE)]
    for i in range(1, r): rhs = [x-y for x, y in zip(rhs, mul(S[i], G[i], n))]
    rhs = [c if k < M else c+random.randrange(1, 9) for k, c in enumerate(rhs)]
    G[0] = mul(rhs, inv(S[0], n), n)
    tot = [x+y for x, y in zip(P, QE)]
    for i in range(r): tot = [x+y for x, y in zip(tot, mul(S[i], G[i], n))]
    assert all(c == 0 for c in tot[:M]) and any(tot[M:])
    D = den(G, M-1); L = max(d, M-1); nQ = max(abs(c) for c in Q)
    assert all((D*QE[k]).denominator == 1 for k in range(M))
    Qz = sum(c*z0**j for j, c in enumerate(Q))
    X = D*b**L*Qz; Y = -D*b**L*sum(QE[k]*z0**k for k in range(M))
    EE = D*b**L*nQ*(d+1)*max(Fr(1), abs(z0))**d
    assert X.denominator == 1 and Y.denominator == 1 and abs(X) <= EE and (X == 0) == (Qz == 0)
    # |Xe+Y| enclosure
    v = sorted([X*E[0]+Y, X*E[1]+Y]); hi = max(abs(v[0]), abs(v[1]))
    if X != 0: assert hi <= E[0]*EE/factorial(M-d)
    else: assert Y*factorial(M-d) <= E[0]*EE and -Y*factorial(M-d) <= E[0]*EE
    if X != 0:
        x1 += 1
        for eps in (Fr(1, 10), Fr(1), Fr(3)):
            assert sure(iv.mpf(factorial(M-d)) <= ivF(E[1])/ivF(c_eps(eps))*iv.exp((2+ivF(eps))*iv.log(ivF(EE))))
    else: x0 += 1
    # q_k formula and tail bound partial sums
    for k in range(M, n):
        assert QE[k] == sum(Q[j]*beta**(k-j)/factorial(k-j) for j in range(d+1))
        assert QE[k]*z0**k == sum(Q[j]*z0**j/factorial(k-j) for j in range(d+1))
    if M >= 2:
        D2 = den(G, M-2)
        neg_den += any((D2*QE[k]).denominator != 1 for k in range(M))
        neg_L += (D*b**(M-2)*sum(QE[k]*z0**k for k in range(M))).denominator != 1
    neg_rel += any((D*QE[k]).denominator != 1 for k in range(M, n))
    if d == 0: neg_fact += (E[0]*EE/factorial(M-d+2) < min(abs(v[0]), abs(v[1])))
    runs += 1
assert x0 and x1 and neg_den and neg_L and neg_fact and neg_rel
print(f"3(a): {runs} relations (r=1..3, deg P,S_i unrestricted, z0 unreduced allowed), X!=0: {x1}, X=0: {x0}; all OK")
print(f"   NEG D_(M-2) instead of D_(M-1): {neg_den}; exponent of b too small: {neg_L}; index >= M not cleared: {neg_rel}; (M-d+2)! instead of (M-d)!: {neg_fact}")

# ---- 3(b): constants, steps 5-8 ----
n6 = n8 = 0
for a, b, Gam, K in [(1, 1, Fr(11, 10), 1), (2, 3, Fr(2), 1), (-5, 2, Fr(4), 3), (1, 7, Fr(101, 100), Fr(3, 2))]:
    lG = iv.log(ivF(Gam)); Ki = ivF(K); lm = iv.log(ivF(max(Fr(1), abs(Fr(a, b)))))
    A = (Ki+1)*lG+Ki*iv.log(b)+Ki+Ki*lm
    c = 2*(2+iv.log(152)+3*A); assert sure(c >= iv.e)
    for N in [2, 3, 4, 5, 7, 10, 15, 16, 30, 100, 1000]:
        lN = iv.log(N); x = c*N/lN
        assert sure(x >= c*iv.e-iv.mpf('1e-50')) and sure(x > 1)
        assert sure(x*iv.log(x)-x >= (1-1/iv.e)*c*N) and sure((1-1/iv.e)*c*N > c*N/2)
        m = int(x.b)+1
        if m < 20000:
            assert sure(iv.log(iv.mpf(factorial(m))) >= c*N/2); n6 += 1
        assert sure(1+iv.log(152)+3*A*N < c*N/2); n8 += 1
        # step 7 at extreme parameters: M=floor(KN), d=min(M-1, floor(KN))
        Mx = floor(K*N)
        for d in {0, Mx//2, Mx-1}:
            if 0 <= d < Mx:
                lE = Mx*lG+(Mx-1)*iv.log(b)+N*lG+iv.log(d+1)+d*lm
                assert sure(lE <= A*N)
bad = False
cc = iv.mpf('0.5')
for N in (2, 3, 10): 
    x = cc*N/iv.log(N); bad |= sure(x*iv.log(x)-x < (1-1/iv.e)*cc*N)
bad8 = sure(1+iv.log(152)+3*iv.mpf(1)*10 > iv.mpf(1)*10/2)
assert bad and bad8
print(f"3(b): step 6 {n6} interval checks (incl. N=2), step 8 {n8}, step 7 extremes OK; NEG c=0.5 (<e) breaks step 6: {bad}; NEG c=1 breaks step 8: {bad8}")

# F1-F3
for m in range(0, 40):
    lo = sum(Fr(1, factorial(i)) for i in range(m, 120))+Fr(2, factorial(120)); assert lo <= E[0]/factorial(m)+Fr(1, 10**150)
for m in range(1, 300): assert sure(iv.log(iv.mpf(factorial(m))) >= m*iv.log(m)-m)
for k in range(1, 400):
    u = iv.mpf(k)/37; assert sure(iv.log(u) <= u/iv.e) or abs(k/37-2.718281828) < 0.03
negF = not all(sure(iv.log(iv.mpf(factorial(m))) >= m*iv.log(m)) for m in range(1, 50))
negF3 = not all(sure(iv.log(iv.mpf(k)/37) <= (iv.mpf(k)/37)/3) for k in range(1, 400))
assert negF and negF3
print("F1-F3 samples OK; NEG log m!>=m log m fails:", negF, "; NEG log u<=u/3 fails:", negF3)

# ---- 4.1 ----
c41 = 0
for B in range(1, 25):
    for C in range(1, 25):
        g = gcd(B, C); sol = {(u, v) for u in range(-30, 31) for v in range(-30, 31) if u*B == v*C}
        par = {(t*C//g, t*B//g) for t in range(-30, 31)}
        assert sol == {s for s in par if max(map(abs, s)) <= 30}
        pos = [s for s in sol if s[0] > 0 and s[1] > 0]
        if pos: assert min(u for u, v in pos) == C//g and min(v for u, v in pos) == B//g
        for A, Ap in ((3, -7), (-11, 5)):
            assert (A*C+Ap*B) % g == 0
            # coordinates (1,e,pi) of both sides of (4.1)
            lhs = (Fr(-A*C, g)-Fr(B*Ap, g), Fr(C*B, g), Fr(B*C, g)); rhs = (-Fr(A*C+Ap*B, g), Fr(B*C, g), Fr(B*C, g))
            assert lhs == rhs
        c41 += 1
neg41 = any({(t*C, t*B) for t in range(-30, 31) if max(abs(t*C), abs(t*B)) <= 30} != {(u, v) for u in range(-30, 31) for v in range(-30, 31) if u*B == v*C} for B, C in [(2, 2), (4, 6)])
assert neg41
print(f"4.1: {c41} pairs exact; NEG solutions t(C,B) without dividing by g incomplete: {neg41}")

# ---- 4.2 ----
idn = 0
for _ in range(2000):
    tau = Fr(random.randrange(1, 101), 100); eps = Fr(random.randrange(1, 1000), 100)
    th = (1-tau-tau*eps)/(2+eps)
    assert (1-tau)/2-th == eps*(1+tau)/(2*(2+eps)) and eps*(1+tau)/(2*(2+eps)) <= eps/2; idn += 1
neg_tau = any(eps*(1+tau)/(2*(2+eps)) > eps/2 for tau in (Fr(8),) for eps in (Fr(1),))
# (4.5): log scale. smallest admissible g for given B,C is max(c C B^{-1-eps}, kappa B C^{-tau}); minimise over B
c45 = neg45 = 0
for tau in (Fr(1, 10), Fr(1, 2), Fr(9, 10), Fr(1)):
  for ep in (Fr(1, 100), Fr(1, 10), Fr(1)):
    for kap in (Fr(1, 1000), Fr(1), Fr(500)):
      eps = 2*ep; ce = iv.log(ivF(c_eps(eps))); lk = iv.log(ivF(kap)); ei = ivF(eps); ti = ivF(tau)
      lkp = (ce+(1+ei)*lk)/(2+ei)
      for lC in (0, 1, 5, 50, 5000):
        lCi = iv.mpf(lC)
        need = lkp+(ivF((1-tau)/2-ep))*lCi
        bal = (ce-lk+(1+ti)*lCi)/(2+ei)         # balancing B
        for sh in (-50, -1, 0, 1, 50):
            lB = bal+sh
            lg = [ce+lCi-(1+ei)*lB, lk+lB-ti*lCi]
            assert sure(lg[0] >= need-iv.mpf('1e-60')) or sure(lg[1] >= need-iv.mpf('1e-60')); c45 += 1
            if sh == 0 and lC == 5000:
                n2 = lkp+ivF((1-tau)/2+ep)*lCi
                neg45 += sure(lg[0] < n2) and sure(lg[1] < n2)
assert neg45
# C>=1 is needed in C^theta >= C^{...}
print(f"4.2(ii): exponent identity {idn} exact; (4.5) real-variable implication {c45} checks (tolerance 1e-60 in log, equality at C=1 balance); NEG exponent +eps' refuted: {neg45}; NEG tau>1 breaks exponent bound: {neg_tau}")
# (iii),(iv): kappa'>1 at small C fails, holds later
def ge(k, ex, C, g): return sure(iv.log(ivF(k))+ivF(ex)*iv.log(iv.mpf(C)) <= iv.log(iv.mpf(g))+iv.mpf('1e-80'))
ok = all(ge(Fr(1, 2), -Fr(1, 10), C, 1) for C in range(1, 200)) and all(ge(Fr(1), (1-t)/2-Fr(1, 10), C, C) for C in range(1, 200) for t in (Fr(1, 10), Fr(1)))
later = ge(Fr(3), -Fr(1, 10), 3**10+1, 1) and ge(Fr(3), Fr(9, 20)-Fr(1, 10), 10, 10)
negs = (not ge(Fr(3), -Fr(1, 10), 2, 1), not ge(Fr(3), Fr(9, 20)-Fr(1, 10), 2, 2))
assert ok and later and all(negs)
print("4.2(iii),(iv): kappa'<=1 all C OK, kappa'=3 for large C OK; NEG kappa'=3 fails at C=2 (consistent with the disclaimers):", negs)

# ---- 4.3 ----
S = 1 << 600
e0, e1 = (E[0]*S).__floor__(), (E[1]*S).__ceil__(); p0, p1 = (PI[0]*S).__floor__(), (PI[1]*S).__ceil__()
def nrm(lo, hi):
    m = (lo+hi+S)//(2*S); a, b = lo-m*S, hi-m*S
    return m, ((a, b) if a > 0 else ((-b, -a) if b < 0 else (0, max(-a, b))))
D_ok = 0
for q in range(1, 60):           # Lemma D, exact, rational alpha
    for p in range(0, q):
        for T in (1, 2, 3, 7, 12, 25):
            best = min(min(Fr(t*p % q, q), 1-Fr(t*p % q, q)) for t in range(1, T+1))
            assert best <= Fr(1, T+1); D_ok += 1
negD = any(min(min(Fr(t*p % q, q), 1-Fr(t*p % q, q)) for t in range(1, T+1)) > Fr(1, T+2) for q in range(2, 10) for p in range(1, q) for T in (1, 2, 3))
assert negD
c431 = 0
for C in range(1, 200):
    _, (elo, ehi) = nrm(C*p0, C*p1); assert elo > 0
    for om in (Fr(1, 2), Fr(1), Fr(2), Fr(10)):
        T1, T2 = floor(Fr(S)/(om*ehi)), floor(Fr(S)/(om*elo)); assert T1 == T2
        T = T1
        if T < 1 or T > 3000: continue
        for t in range(1, T+1):
            _, (a, b) = nrm(t*C*e0, t*C*e1)
            if b*(T+1) <= S: break
        else: raise AssertionError
        assert Fr(1, T+1) < om*Fr(elo, S) and T*Fr(ehi, S) <= 1/om
        assert nrm(t*C*p0, t*C*p1)[1][1] <= T*ehi; c431 += 1
c432 = 0; maxv = []
for n in list(range(1, 60))+[106, 113, 400]:
    (ehi, elo), C = min((nrm(c*p0, c*p1)[1][::-1], c) for c in range(1, n+1))
    assert 0 < elo and ehi*(n+1) <= S
    eta = iv.mpf([1, 1])*iv.mpf([elo, ehi])/S; w = 1/iv.sqrt(eta); T = int((1/(w*eta)).a); assert T == int((1/(w*eta)).b) and T >= 1
    for t in range(1, T+1):
        mA, (a, b) = nrm(t*C*e0, t*C*e1)
        if b*(T+1) <= S: break
    else: raise AssertionError
    Ap = nrm(C*p0, C*p1)[0]
    assert gcd(t*C, C) == C
    assert sure(iv.mpf(b)/S < iv.sqrt(eta)) and sure(t*eta <= iv.sqrt(eta))
    # (4.6) coordinates
    assert (-mA+t*(-Ap), t*C, t*C) == (-(mA+t*Ap), t*C, t*C); c432 += 1
print(f"Lemma D: {D_ok} exact; NEG 1/(T+2) fails: {negD}. 4.3(i): {c431} rigorous checks; 4.3(ii): {c432} values of n")
# 4.3(iii): surrogate with e~ = a/b - pi : b*Lambda integer exactly
for (a, b) in [(6, 1), (41, 7)]:
    for t, C, A, Ap in [(3, 7, 60, 22), (5, 113, 10, 355)]:
        # Lambda = tC*(a/b) - (A+tAp)
        assert (b*(Fr(t*C*a, b)-(A+t*Ap))).denominator == 1
neg43 = (Fr(3*7*41, 7)/2-1).denominator != 1
print("4.3(iii) integrality OK; NEG non-integral multiple detected:", neg43); assert neg43

# Lemma N: Niven
def polymul(a, b):
    r = [Fr(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def der(a): return [i*a[i] for i in range(1, len(a))] or [Fr(0)]
def ev(a, x):
    r = Fr(0)
    for c in reversed(a): r = r*x+c
    return r
def niven(p, q, n, fac, end):
    f = [Fr(1)]
    for _ in range(n): f = polymul(f, [Fr(0), Fr(p), Fr(-q)])
    f = [c/factorial(fac) for c in f]
    ds = [f]
    for _ in range(2*n+2): ds.append(der(ds[-1]))
    good = all(ev(ds[k], 0).denominator == 1 and ev(ds[k], end) == (-1)**k*ev(ds[k], 0) for k in range(2*n+3))
    H = [Fr(0)]*(2*n+1)
    for k in range(n+1):
        for i, c in enumerate(ds[2*k]): H[i] += (-1)**k*c
    H2 = der(der(H)); H2 += [Fr(0)]*(len(f)-len(H2))
    return good and [x+y for x, y in zip(H, H2)] == f and all(c == 0 for c in ds[2*n+2])
cn = 0
for p, q in [(3, 1), (22, 7), (25, 8), (355, 113), (1, 2)]:
    for n in range(1, 9): assert niven(p, q, n, n, Fr(p, q)); cn += 1
nn = (not all(niven(22, 7, n, n+2, Fr(22, 7)) for n in range(1, 5)), not niven(22, 7, 3, 3, Fr(3)))
assert all(nn)
print(f"Lemma N: {cn} cases exact (derivatives, symmetry, H+H''=f); NEG wrong factorial / wrong endpoint detected: {nn}")
print("ALL OK")
