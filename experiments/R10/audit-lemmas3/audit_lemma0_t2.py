# Audit of sections 1, 2, 2.1. Category 4 (finite checks), not a proof.
# Identities/integrality: exact. Inequalities: rational enclosures of e, pi, or mpmath.iv.
# Run note: the first run stopped with an AssertionError at the lemma-0 bound for large j because the
# enclosure of e (80 terms) was too wide; only the number of terms was raised (80 -> 250).
from fractions import Fraction as Fr
from math import factorial, isqrt
from itertools import product
import random
from mpmath import iv
iv.prec = 300
random.seed(1)

def e_enc(n=250):   # width far below the smallest |Q_j e-P_j| used (about 1e-110)
    s = sum(Fr(1, factorial(k)) for k in range(n+1))
    return s, s + Fr(2, factorial(n+1))
def atan_inv(m, n):           # alternating series enclosure of arctan(1/m)
    s = Fr(0)
    for k in range(n): s += Fr((-1)**k, (2*k+1)*m**(2*k+1))
    t = s + Fr((-1)**n, (2*n+1)*m**(2*n+1))
    return min(s, t), max(s, t)
def pi_enc(n=160):
    a, b = atan_inv(5, n), atan_inv(239, n//3)
    return 16*a[0]-4*b[1], 16*a[1]-4*b[0]
E, PI = e_enc(), pi_enc()
assert E[0] < E[1] and PI[0] < PI[1] and E[1]-E[0] < Fr(1, 10**100) and PI[1]-PI[0] < Fr(1, 10**100)
def lin(A, B, C=0, pi=PI):    # rational enclosure of A+Be+C*pi
    lo = A + (B*E[0] if B >= 0 else B*E[1]) + (C*pi[0] if C >= 0 else C*pi[1])
    hi = A + (B*E[1] if B >= 0 else B*E[0]) + (C*pi[1] if C >= 0 else C*pi[0])
    return lo, hi
def absi(I):
    lo, hi = I
    if lo > 0: return lo, hi
    if hi < 0: return -hi, -lo
    return Fr(0), max(-lo, hi)
def ivF(x): return iv.mpf(x.numerator)/iv.mpf(x.denominator)
# self-test: iv conversion of big ints is outward
old = iv.prec; iv.prec = 53
z = iv.mpf(3**200); assert z.a < z.b; iv.prec = old
print("enclosures of e, pi: width < 1e-100; iv outward conversion self-test OK")

# ---- Section 1 ----
# J_j as exact pair (r,s) meaning r+s*e, from int_0^1 x^n e^x dx = M_n, M_n = e - n M_{n-1}
from math import comb
NM = 130
M = [(Fr(-1), Fr(1))]
for n in range(1, NM):
    r, s = M[-1]; M.append((-n*r, 1-n*s))
def J(j):
    r = s = Fr(0)
    for i in range(j+1):
        c = Fr((-1)**i*comb(j, i), factorial(j)); a = M[j+i]; r += c*a[0]; s += c*a[1]
    return r, s
JJ = [J(j) for j in range(60)]
def recur(coef, n=60):
    Q, P = [1, 1], [1, 3]
    for j in range(1, n-1):
        Q.append(coef(j)*Q[j]+Q[j-1]); P.append(coef(j)*P[j]+P[j-1])
    return Q, P
Q, P = recur(lambda j: 4*j+2)
assert JJ[0] == (-1, 1) and JJ[1] == (3, -1)
for j in range(1, 59):
    assert all(JJ[j+1][t] == JJ[j-1][t]-(4*j+2)*JJ[j][t] for t in (0, 1))                  # (1.1)
for j in range(60):
    assert ((-1)**j*JJ[j][0], (-1)**j*JJ[j][1]) == (-P[j], Q[j])                            # (1.2)
for j in range(1, 60):
    assert abs(P[j]*Q[j-1]-P[j-1]*Q[j]) == 2 and Q[j] >= 6**(j-1)                           # step 4, (1.3)
    assert (P[j]*Q[j-1]-P[j-1]*Q[j]) == 2*(-1)**(j-1)
    assert tuple(Q[j]*JJ[j-1][t]+Q[j-1]*JJ[j][t] for t in (0, 1)) == (2, 0)                 # (1.4)
    if j < 59: assert Q[j+1] <= (4*j+3)*Q[j] and Q[j] <= Q[j+1]
Qb, Pb = recur(lambda j: 4*j+1)
neg = any(((-1)**j*JJ[j][0], (-1)**j*JJ[j][1]) != (-Pb[j], Qb[j]) for j in range(60))
assert neg
print("S1 (1.1)-(1.4), determinant: exact for j<60 OK; NEG coefficient 4j+1 detected:", neg)

def c_eps(eps): return Fr(1)/(120+32/eps)
def bound_ok(X, Y, eps, scale=Fr(1)):
    lo = absi(lin(X, Y))[0]
    rhs = ivF(scale*c_eps(eps))*iv.exp(-(1+ivF(eps))*iv.log(iv.mpf(abs(Y))))
    return (ivF(lo) >= rhs) is True
epss = [Fr(1, 100), Fr(1, 4), Fr(1), Fr(5)]
cnt = 0
for Y in list(range(1, 3001)):
    for s in (1, -1):
        n = -s*Y
        base = lin(0, s*Y); m = -(base[0].__floor__())
        for X in (m, m-1):
            lo = absi(lin(X, s*Y))[0]
            for eps in epss:
                assert bound_ok(X, s*Y, eps); cnt += 1
            # (1.5) with the minimal j of step 5
for j in range(60):                      # multiples of convergents and P_j,Q_j
    for t in (1, 2, 3, 7, 50):
        for eps in epss:
            assert bound_ok(-t*P[j], t*Q[j], eps); cnt += 1
def Jlohi(j): return lin(JJ[j][0], JJ[j][1])
k15 = 0
for Y in list(range(1, 400))+[Q[j] for j in range(2, 30)]+[Q[j]//2+1 for j in range(2, 30)]:
    j = next(j for j in range(60) if Y*Jlohi(j)[1] <= Fr(1, 2))
    assert j >= 1 and Y*Jlohi(j-1)[0] > Fr(1, 2) and Q[j] < 4*Y
    m = -(lin(0, Y)[0].__floor__())
    for X in (m, m-1):
        assert absi(lin(X, Y))[0] >= Fr(1, 8*(4*j+3)*Y); k15 += 1
    # step 7
    assert (iv.mpf(4*j+3) <= 15+4*iv.log(iv.mpf(Y))) is True
neg = not bound_ok(-3, 1, Fr(1), Fr(152))       # constant 1 instead of 1/152
neg2 = not all(bound_ok(-P[j], Q[j], Fr(1, 100), 3323) for j in range(20))
assert neg and neg2
print(f"S1 lower bound: {cnt} interval checks OK, (1.5)+steps 6-7: {k15} OK; NEG constants detected: {neg} {neg2}")
print("c_1 =", c_eps(Fr(1)))

# ---- Section 2 (T2) and step 5-7 of 2.1, with surrogate pi~ = -(a0+b0 e)/c0 ----
def phi(v, r):      # r=(a0,b0,c0), relation a0+b0 e+c0 pi~=0
    A, B, C = v; a0, b0, c0 = r
    return c0*A-a0*C, c0*B-b0*C
kern = chk = 0; ident = 0; negk = 0; negpos = 0
for r in [(-7, 2, 2), (-6, 1, 1), (5, -3, 4), (0, 1, 2), (3, 0, 1)]:
    a0, b0, c0 = r
    K = c0+abs(b0)
    for v in product(range(-6, 7), repeat=3):
        X, Y = phi(v, r); A, B, C = v
        # c0*(A+Be+C pi~) = c0A + c0Be - C(a0+b0e): compare (1,e) coordinates
        assert (c0*A-C*a0, c0*B-C*b0) == (X, Y); ident += 1
        inker = (X, Y) == (0, 0)
        cross = (v[1]*r[2]-v[2]*r[1], v[2]*r[0]-v[0]*r[2], v[0]*r[1]-v[1]*r[0])
        assert inker == (cross == (0, 0, 0)); kern += inker
        h = max(map(abs, v))
        if h:
            assert abs(Y) <= K*h
            lo = absi(lin(X, Y))[0]
            for eps in (Fr(1, 2), Fr(3)):
                e2 = eps/2
                rhs = ivF(c_eps(e2))*iv.exp(-(1+ivF(e2))*iv.log(iv.mpf(K*h)))
                good = (ivF(lo) >= rhs) is True
                if not inker: assert good or (Y == 0 and abs(X) >= 1); chk += 1
                else: negk += (not good)
    bad = (r[0]+1, r[1], r[2]); negpos += phi(bad, r) != (0, 0)
assert negk and negpos == 5
for b in range(1, 5):
    for a in range(-5, 6):
        for v in product(range(-3, 4), repeat=3):
            A, B, C = v
            assert (b*A+a*C, b*(B-C)) == phi(v, (-a, b, b))
print(f"T2/2.1 steps 2,3,5,6: kernel exact ({ident} vectors), {chk} interval lower bounds; NEG kernel vectors violate bound: {negk}, perturbed kernel vectors detected: {negpos}")
# explicit H thresholds of steps 4,5,7: just above threshold the two inequalities are incompatible
thr = 0
for K, c0, eps in product((1, 2, 5, 40), (1, 3, 20), (Fr(1, 10), Fr(1, 2), Fr(1), Fr(4))):
    e2 = ivF(eps/2); ce = ivF(c_eps(eps/2))
    logH = (iv.log(c0)+(1+e2)*iv.log(K)-iv.log(ce))/e2
    for d, want in ((Fr(1, 1000), True), (Fr(-1, 1000), False)):
        lH = logH+ivF(d)
        lhs = iv.log(ce)-(1+e2)*(iv.log(K)+lH); rhs = iv.log(c0)-(1+2*e2)*lH
        assert ((lhs > rhs) is True) == want; thr += 1
print(f"T2 step 5 / 2.1 step 7 threshold: {thr} checks, sharp on both sides (below-threshold case is the NEG control)")

# ---- 2.1 : E-T1 step 2 ----
S = 1 << 400
def fx(lo, hi): return (lo*S).__floor__(), (hi*S).__ceil__()
e0, e1 = fx(*E); p0, p1 = fx(*PI)
def norm_enc(lo, hi):     # enclosure (scaled) of distance to nearest integer; interval is tiny
    m = (lo+hi+S)//(2*S)
    a, b = lo-m*S, hi-m*S
    return m, ((a, b) if a > 0 else ((-b, -a) if b < 0 else (0, max(-a, b))))
def dirichlet(lo, hi, T):
    return min((norm_enc(t*lo, t*hi)[1][::-1], t) for t in range(1, T+1))
for n in range(1, 301):
    (hi, lo), t = dirichlet(e0+p0, e1+p1, n)
    assert lo > 0 and hi*(n+1) <= S
al = (S*22)//7; negd = False
(h_, l_), t = dirichlet((S*22)//7, (S*22)//7+1, 10)
negd = (l_ == 0)
assert negd
print("E-T1 step 2: n<=300 nonzero and <=1/(n+1) OK; NEG alpha=22/7 nonvanishing fails:", negd)

# ---- 2.1 : E-T2 steps 8-14 ----
def records(Rmax, q0, q1):
    best = None; lam = {}; arg = {}; undecided = 0
    for R in range(1, Rmax+1):
        for B in range(0, R+1):
            for C in ((range(-R, R+1)) if B == R else (-R, R)):
                if B == 0 and C < 0: continue
                lo = B*e0 + (C*q0 if C >= 0 else C*q1); hi = B*e1 + (C*q1 if C >= 0 else C*q0)
                m, (a, b) = norm_enc(lo, hi)
                if best is None or b < best[0]: best = (a, b, (-m, B, C))
                elif not a > best[1]: undecided += 1
        lam[R] = best[:2]; arg[R] = best[2]
    return lam, arg, undecided
Rm = 400
lam, arg, und = records(Rm, p0, p1)
assert und == 0
for R in range(1, Rm+1): assert 0 < lam[R][0] and lam[R][1]*(R+1)**2 <= S          # (2.5)
Rk = [1]
for R in range(2, Rm+1):
    if lam[R][1] < lam[Rk[-1]][0]: Rk.append(R)
    else: assert lam[R] == lam[Rk[-1]]
kap0 = 1+E[0]+PI[0]
for i, R in enumerate(Rk):
    v = arg[R]; assert max(abs(v[1]), abs(v[2])) == R
for i in range(len(Rk)-1):
    R, R2 = Rk[i], Rk[i+1]; v, w = arg[R], arg[R2]
    assert lam[R2-1] == lam[R]                                                       # (2.6)
    cr = (v[1]*w[2]-v[2]*w[1], v[2]*w[0]-v[0]*w[2], v[0]*w[1]-v[1]*w[0]); assert cr != (0, 0, 0)
    assert lam[R][1]*R2**2 <= S and lam[R2][1]*R2**2 < S                             # step 12
    assert max(map(abs, v+w)) <= kap0*R2                                             # step 13
negr = any(lam[R][1]*(R+1)**2*20 > S for R in lam)
pt = (7*S//2-e1, 7*S//2-e0)          # pi~ = 7/2 - e : linearly dependent
lam2, _, _ = records(12, *pt); negz = any(lam2[R][0] == 0 for R in lam2)
assert negr and negz
print(f"E-T2 steps 8-13: R<={Rm}, records {Rk}, ties/undecided comparisons {und}; all OK")
print("   NEG bound/20 violated:", negr, "; NEG dependent pi~=7/2-e gives lambda not certified >0:", negz)
s14 = 0
for eps in (Fr(1, 10), Fr(1, 2), Fr(9, 10)):
    lk = iv.log(ivF(1+E[0]+PI[0]))
    lr = (1+ivF(eps))*lk/(1-ivF(eps))      # log of threshold R
    for d, want in ((Fr(1, 1000), True), (Fr(-1, 1000), False)):
        x = lr+ivF(d)
        ok = (-2*x <= -(1+ivF(eps))*(lk+x)) is True
        assert ok == want; s14 += 1
eps = Fr(1); lk = iv.log(ivF(1+E[0]+PI[0])); x = iv.mpf(10**6)
negs = (-2*x <= -(1+ivF(eps))*(lk+x)) is not True
assert negs
print(f"E-T2 step 14 threshold: {s14} checks; NEG eps=1 never satisfied (sample):", negs)
print("ALL OK")
