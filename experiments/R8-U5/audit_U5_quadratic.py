#!/usr/bin/env python3
"""R8-U5 Step 4 audit (skeptic), part 3: genuine irrationals alpha in Q(sqrt D), exact signs/floors.
(a) step-1 facts from n=-1 on (negative a_0, a_1=1, q_0=q_1); (b) step 2: integrality of m_n under random
tie-breaking, recovery of (u,w) from a defect-free tail, defects persisting for beta outside Z alpha+Z;
(c) prediction of the proof with NO limit: any finite window holding a defect of letter <=2 with indices
n-2..n+2, or three consecutive defects (with two further indices each side), has max 3 z^2 >= 1; (d) sharpness search.
beta ranges only over Q(alpha) (beta=(u alpha+w)/d).  Category 4."""
from fractions import Fraction as F
from math import isqrt, sqrt, gcd
from collections import Counter
import random, sys
rnd = random.Random(20261129); fails = 0; cnt = Counter(); neg = Counter()
def bad(m):
    global fails
    fails += 1
    if fails <= 20: print("  FAIL", m)
class Z:                                      # u + w sqrt(D)
    __slots__ = ("u", "w", "D")
    def __init__(s, u, w, D): s.u, s.w, s.D = F(u), F(w), D
    def _c(s, o): return o if isinstance(o, Z) else Z(o, 0, s.D)
    def __add__(s, o): o = s._c(o); return Z(s.u+o.u, s.w+o.w, s.D)
    def __sub__(s, o): o = s._c(o); return Z(s.u-o.u, s.w-o.w, s.D)
    def __neg__(s): return Z(-s.u, -s.w, s.D)
    def __mul__(s, o): o = s._c(o); return Z(s.u*o.u+s.w*o.w*s.D, s.u*o.w+s.w*o.u, s.D)
    def inv(s): n = s.u**2-s.D*s.w**2; return Z(s.u/n, -s.w/n, s.D)
    def sign(s):
        a, b = s.u, s.w
        if a >= 0 and b >= 0: return int(a > 0 or b > 0)
        if a <= 0 and b <= 0: return -1
        c = a*a - s.D*b*b
        return (1 if c > 0 else -1) * (1 if a > 0 else -1)
    def floor(s):
        L = s.u.denominator*s.w.denominator; A, B = int(s.u*L), int(s.w*L)
        r = isqrt(B*B*s.D); k = (A + (r if B >= 0 else -r-1))//L
        while (s-k).sign() < 0: k -= 1
        while (s-(k+1)).sign() >= 0: k += 1
        return k
    def abs(s): return s if s.sign() >= 0 else -s
    def __eq__(s, o): o = s._c(o); return s.u == o.u and s.w == o.w
    def fl(s): return float(s.u)+float(s.w)*sqrt(s.D)

def cf(al, N):
    a, c = [], al
    cq = []
    for _ in range(N+2):
        cq.append(c); k = c.floor(); a.append(k); c = (c-k).inv()
    p = {-1: 1, 0: a[0]}; q = {-1: 0, 0: 1}
    for n in range(N+1): p[n+1] = a[n+1]*p[n]+p[n-1]; q[n+1] = a[n+1]*q[n]+q[n-1]
    return a, cq, p, q
alphas = []
for D in (2, 3, 5, 6, 7, 11, 13, 14, 19, 21, 23):
    for _ in range(4):
        alphas.append(Z(F(rnd.randint(-9, 9), rnd.randint(1, 4)), rnd.choice([1, -1])*F(rnd.randint(1, 5), rnd.randint(1, 4)), D))
alphas += [Z(0, 1, 3), Z(0, -1, 3), Z(F(1, 2), F(1, 2), 5), Z(F(-1, 2), F(-1, 2), 5), Z(F(-1, 2), F(1, 2), 5)]
print("(a) step 1")
for al in alphas:
    N = 24; a, cq, p, q = cf(al, N)
    eps = {n: al*q[n]-p[n] for n in range(-1, N+1)}
    e = {n: eps[n]*((-1)**(n % 2)) for n in eps}
    cnt["alpha<0"] += al.sign() < 0; cnt["a_1=1 (q_0=q_1)"] += a[1] == 1; cnt["alpha"] += 1
    if not (eps[-1] == -1 and e[-1] == 1): bad("e_{-1}")
    for n in range(-1, N):
        if e[n].sign() <= 0 or (e[n]-e[n+1]).sign() <= 0: bad("sign/decrease of e_n")
        if p[n+1]*q[n]-p[n]*q[n+1] != (-1)**(n % 2): bad("det")
        if not (e[n+1]*q[n]+e[n]*q[n+1] == 1): bad("(2)")
        neg["(2) with minus"] += not (e[n+1]*q[n]-e[n]*q[n+1] == 1)
        neg["det with (-1)^(n+1)"] += p[n+1]*q[n]-p[n]*q[n+1] != -(-1)**(n % 2)
        neg["eps_n >= 0 without (-1)^n"] += eps[n].sign() <= 0
        if n >= 0:
            if not (cq[n+1]*eps[n]+eps[n-1] == 0): bad("alpha_{n+1}eps_n+eps_{n-1}")
            if not (e[n-1] == e[n]*a[n+1]+e[n+1]): bad("(1)")
            neg["alpha_{n+1}eps_n - eps_{n-1}=0"] += not (cq[n+1]*eps[n]-eps[n-1] == 0)
            neg["(1) with minus"] += not (e[n-1] == e[n]*a[n+1]-e[n+1])
            if a[n+1] < 1 or (cq[n+1]-a[n+1]).sign() <= 0: bad("a_{n+1}>=1, alpha>a")
        if n >= 1:
            v = F(q[n-1], q[n]); x = cq[n+2].inv()
            if not (0 < v <= 1) or x.sign() <= 0 or (x-1).sign() >= 0: bad("x,v range")
            if not ((e[n]*q[n])*(x+a[n+1]+v) == 1): bad("theta_n")
            cnt["v=1"] += v == 1
            neg["v<1 for all n>=1"] += v == 1
            neg["theta_n without v"] += not ((e[n]*q[n])*(x+a[n+1]) == 1)
        cnt["(a) indices"] += 1
print("(b) step 2")
def ys(al, be, N, q):
    y, r = {}, {}
    for n in range(N+1):
        t = be*q[n]; k = t.floor(); d = t-k
        s = (d-F(1, 2)).sign()
        if s == 0: cnt["ties"] += 1; k += rnd.randint(0, 1)
        elif s > 0: k += 1
        r[n] = k; y[n] = t-k
        if (y[n].abs()-F(1, 2)).sign() > 0: bad("|y|<=1/2")
        neg["|y|<=49/100"] += (y[n].abs()-F(49, 100)).sign() > 0
    return y, r
for al in alphas:
    N = 60; a, cq, p, q = cf(al, N)
    for _ in range(4):                       # lattice points
        u, w = rnd.randint(-30, 30), rnd.randint(-30, 30); be = al*u+w
        y, r = ys(al, be, N, q)
        m = {n: r[n-1]+a[n+1]*r[n]-r[n+1] for n in range(1, N)}
        nz = [n for n in m if m[n]]; n0 = (max(nz)+1) if nz else 1
        neg["late defects required for LATTICE beta too"] += sum(m[n] != 0 for n in range(N//2, N)) == 0
        if n0 > N-5: bad("lattice point: defects did not stop"); continue
        det = p[n0-1]*q[n0]-p[n0]*q[n0-1]; assert det in (1, -1)
        U = (r[n0-1]*q[n0]-r[n0]*q[n0-1])*det; Wd = (p[n0-1]*r[n0]-p[n0]*r[n0-1])*det
        if (U, Wd) != (u, w): bad(f"recovery {(U, Wd)} != {(u, w)}")
        neg["recovery with det sign flipped"] += (u, w) != (0, 0) and (-U, -Wd) != (u, w)
        cnt["(b) lattice points recovered"] += 1
    for be in [Z(F(1, 2), 0, al.D), al*F(1, 2), al*F(1, 2)+F(1, 2), Z(F(3, 2), 0, al.D)] + \
              [al*F(rnd.randint(-9, 9), d)+F(1, d) for d in (3, 5, 7)]:
        y, r = ys(al, be, N, q)
        for n in range(1, N):
            mm = y[n+1]-y[n]*a[n+1]-y[n-1]
            if not (mm.w == 0 and mm.u.denominator == 1 and mm.u == r[n-1]+a[n+1]*r[n]-r[n+1]): bad("m_n integral")
            mw = y[n+1]-y[n]*(a[n+1]+1)-y[n-1]
            neg["m_n integral with a_{n+1}+1"] += not (mw.w == 0 and mw.u.denominator == 1)
        late = sum((r[n-1]+a[n+1]*r[n]-r[n+1]) != 0 for n in range(N//2, N))
        cnt["(b) non-lattice beta"] += 1
        if late == 0: bad("non-lattice beta: no late defects in window")
        # on a defect-free stretch the reconstruction identity must hold even off the lattice
        for n0 in range(1, N-1):
            if r[n0+1] == a[n0+1]*r[n0]+r[n0-1]:
                det = p[n0-1]*q[n0]-p[n0]*q[n0-1]
                U = (r[n0-1]*q[n0]-r[n0]*q[n0-1])*det; Wd = (p[n0-1]*r[n0]-p[n0]*r[n0-1])*det
                yj = (be-Wd-al*U)*q[n0+1]+(al*q[n0+1]-p[n0+1])*U
                if not (yj == y[n0+1]): bad("y_j = q_j(beta-w-u alpha)+u eps_j")
                cnt["(b) defect-free steps"] += 1
                ym = (be-Wd-al*U)*q[n0+1]-(al*q[n0+1]-p[n0+1])*U
                neg["y_j = ... - u eps_j"] += not (ym == y[n0+1])
print("(c),(d) finite-window prediction and sharpness search")
res = []
def periodic(word):                          # purely periodic CF, exact in Q(sqrt D)
    A, B, C, E = 1, 0, 0, 1
    for k in word: A, B, C, E = A*k+B, A, C*k+E, C
    # x=(A x+B)/(C x+E) -> C x^2+(E-A)x-B=0
    disc = (E-A)**2+4*B*C; f = 1; d = 2
    while d*d <= disc:
        while disc % (d*d) == 0: disc //= d*d; f *= d
        d += 1
    return Z(F(A-E, 2*C), F(f, 2*C), disc)
words = [(1,), (2,), (3,), (4,), (1, 2), (1, 3), (1, 4), (2, 3), (1, 1, 2), (1, 2, 2), (1, 1, 3), (1, 2, 3), (3, 1, 1, 3), (1, 2, 1, 4), (5,), (1, 6)]
for wd in words:
    al = periodic(wd); N = 64; a, cq, p, q = cf(al, N)
    if tuple(a[:len(wd)]) != wd: bad(f"periodic expansion {wd}")
    th = {n: (al*q[n]-p[n]).abs()*q[n] for n in range(N+1)}
    best = None
    for d in range(2, 9):
        for u in range(d):
            for w in range(d):
                if u == w == 0 or gcd(gcd(u, w), d) != 1: continue
                be = al*F(u, d)+F(w, d); y, r = ys(al, be, N, q)
                z2 = {n: (lambda t: t*t)(y[n]*th[n].inv()) for n in range(N+1)}
                m = {n: r[n-1]+a[n+1]*r[n]-r[n+1] for n in range(1, N)}
                ok = {n: (z2[n]*3-1).sign() >= 0 for n in z2}
                D_ = [n for n in range(6, N-3) if m[n]]
                for n in D_:
                    if a[n+1] <= 2:
                        cnt["(c) windows letter<=2"] += 1
                        if not any(ok[i] for i in range(n-2, n+3)): bad(f"(c) {wd} {(u, w, d)} n={n}")
                        neg["(c) with 1/3 -> 0.34"] += not any((z2[i]-F(34, 100)).sign() >= 0 for i in range(n-2, n+3))
                for l, n, r_ in zip(D_, D_[1:], D_[2:]):
                    cnt["(c) triples"] += 1
                    if not any(ok[i] for i in range(l-2, min(N, r_+2)+1)): bad(f"(c) triple {wd} {(u, w, d)}")
                    neg["(c) triples with 1/3 -> 0.34"] += not any((z2[i]-F(34, 100)).sign() >= 0 for i in range(l-2, min(N, r_+2)+1))
                val = max((z2[n].fl() for n in range(40, N)))**.5
                if best is None or val < best[0]: best = (val, (u, w, d))
    res.append((best[0], wd, best[1]))
    print(f"  period {wd}: smallest late-window max |z_n| over n=40..{N-1}, d<=8: {best[0]:.9f} at (u,w,d)={best[1]}", flush=True)
res.sort(); print("  overall smallest:", res[0], " 1/sqrt3 =", 3**-.5)
if not abs(res[0][0]-3**-.5) < 1e-9: bad("1/sqrt3 not reached by the search")
print("counts:"); [print(f"  {k}: {cnt[k]}") for k in sorted(cnt)]
print("negative controls (each must be >0):")
for k in sorted(neg):
    print(f"  {k}: {neg[k]}")
    if not neg[k]: bad("control "+k)
for k in ("alpha<0", "a_1=1 (q_0=q_1)", "ties", "v=1"):
    if not cnt[k]: bad("no instance: "+k)
print("failures =", fails); print("AUDIT_U5_QUADRATIC DONE", "ALL PASS" if fails == 0 else "FAILURES PRESENT")
sys.exit(fails != 0)
