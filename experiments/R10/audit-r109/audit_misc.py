"""Audit, items 2,3,5,6,8. Parts 1-4 exact; parts 5-8 floating-point diagnostics (cat. 4)."""
from fractions import Fraction as Fr
from math import gcd, log, log1p, exp, tanh, pi, ceil, floor
import random

print("== 1 (exact) Machin points: w(x)=((5+ix)/(5-ix))^8 ((239+ix)/(239-ix))^-2 in {1,-1,i,-i} ==")
def pmul(a, b):
    o = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): o[i+j] += x*y
    return o
def cmulp(A, B):   # complex polys as (re,im)
    r1, r2 = pmul(A[0], B[0]), pmul(A[1], B[1]); i1, i2 = pmul(A[0], B[1]), pmul(A[1], B[0])
    return [x-y for x, y in zip(r1, r2)], [x+y for x, y in zip(i1, i2)]
def cpow(A, n):
    R = ([1], [0])
    for _ in range(n): R = cmulp(R, A)
    return R
def solve(e1, e2):
    # U=(5+ix)^e1 (239-ix)^e2 ; w=U/conj(U); w=1 iff Im U=0; -1 iff Re U=0; +-i iff Re U=+-Im U
    U = cmulp(cpow(([5, 0], [0, 1]), e1), cpow(([239, 0], [0, -1]), e2))
    re, im = U
    res = {}
    for name, P in [("1", im), ("-1", re), ("i", [a-b for a, b in zip(re, im)]), ("-i", [a+b for a, b in zip(re, im)])]:
        while P[-1] == 0: P = P[:-1]
        roots = set()
        if P[0] == 0: roots.add(Fr(0))
        while P[0] == 0: P = P[1:]
        def divs(n):
            n = abs(n); ds = {1}; p = 2; m = n
            while p*p <= m and p < 10**6:
                k = 0
                while m % p == 0: m //= p; k += 1
                if k: ds = {d*p**t for d in ds for t in range(k+1)}
                p += 1
            if m > 1: ds = ds | {d*m for d in ds}
            return ds
        g = 0
        for c in P: g = gcd(g, c)
        P = [c//g for c in P]
        for q in divs(P[-1]):
            for p in divs(P[0]):
                if gcd(p, q) == 1:
                    for s in (1, -1):
                        v = 0
                        for c in reversed(P): v = v*(s*p)+0 if False else v*Fr(s*p, q)+c
                        if v == 0: roots.add(Fr(s*p, q))
        res[name] = sorted(map(str, roots))
    return res
print(" exponents (8,2):", solve(8, 2))
print(" control, wrong exponents (8,1): ", solve(8, 1), " (xi=1 must disappear from '-1')")

print("\n== 2 (exact) number of distinct exponents ip+jq vs m1|p|+m2 q+1 (item 5) ==")
for (m1, m2, p, q) in [(5, 5, 1, 1), (5, 5, 1, 2), (5, 5, 1, 50), (5, 5, 51, 50), (3, 7, -2, 101)]:
    ex = {i*p+j*q for i in range(m1+1) for j in range(m2+1)}
    print(f" m1={m1} m2={m2} xi={p}/{q}: distinct={len(ex)}  formula={m1*abs(p)+m2*q+1}  (m1+1)(m2+1)={(m1+1)*(m2+1)}")

print("\n== 3 (exact) form norm vs product of remainders, n=4 (K=Q(i)) (item 3) ==")
P_, Q_, S_ = (2, 3), (1, -1), (1, 2)
def gm(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def cj(a): return (a[0], -a[1])
def add(a, b): return (a[0]+b[0], a[1]+b[1])
for nm, sgn in (("form norm (tau fixed)", 1), ("product of remainders (tau->-tau)", -1)):
    c = cj(S_); c = (sgn*c[0], sgn*c[1])
    print(f" {nm}: coeff of P-tau cross term = {add(gm(P_, c), gm(S_, cj(P_)))}, of X-tau = {add(gm(Q_, c), gm(S_, cj(Q_)))} (Gaussian (re,im))")

print("\n== 4 (exact) T3 dimension count Delta(2m+3-Delta)/2 >= 2m+1 ==")
bad = [(m, D) for m in range(2, 200) for D in range(2, m+1) if D*(2*m+3-D) < 2*(2*m+1)]
bad1 = [m for m in range(1, 200) if D_ok(m)] if False else [m for m in range(1, 200) if (m+1)*(m+2) < 2*(2*m+1)]
print(" violations 2<=Delta<=m<200:", bad, " no-relation case:", bad1,
      " control Delta=1 violates:", all(1*(2*m+2) < 2*(2*m+1) for m in range(1, 200)))

def g(y, x): # log coth(pi|y|/(4x))
    t = tanh(pi*abs(y)/(4*x))
    return -log(t) if t < 1-1e-12 else 2*exp(-pi*abs(y)/(2*x))
print("\n== 5 (diagnostic) item 2 example: gamma, growth, heights in units T log T ==")
for K in (100, 1000):
    for lT in (1e3, 1e4):
        if lT <= log(16*K)+2: continue
        x = lT-log(16*K); P = ceil(x); Lz = ceil(K*lT)
        gam = sum(g(pi*k, x) for k in range(1, P+1))
        growth = (x/16 + Lz/(16*K))/lT
        kap = 16*P/(Lz*Lz)
        h = kap                       # units T log T
        print(f" K={K} logT={lT:.0e}: gamma/x={gam/x:.4f} gain={gam/lT:.4f} growth={growth:.4f} "
              f"kappa*K^2*logT={kap*K*K*lT:.3f} delta'h={2*Lz*h:.4f}; "
              f"integer-coeff version: eqs/N={P*2*Lz*16/(Lz*Lz):.4f} (<1), but delta'h={2*Lz*P*2*Lz*16/(Lz*Lz):.3g} (control: rejected)")

print("\n== 6 (diagnostic) item 6: iterate extrapolation to a fixed point, all rounds ==")
def rounds(K, lT, C, usedelta=True, R=200, width=12):
    x = lT-log(16*K); P = ceil(x); de = 2*ceil(K*lT) if usedelta else 1
    h = 16*P/(ceil(K*lT)**2)*lT       # h/T
    W = int(width*x)
    t = {k: 0.0 for k in list(range(-W, 0))+list(range(P, P+W))}
    base = {k: sum(g(pi*(k-l), x) for l in range(P)) for k in t}
    ker = {d: g(pi*d, x) if d else log(x+2) for d in range(0, 2*W+P+1)}
    first = None
    for n in range(R):
        act = {l: v for l, v in t.items() if v > 0}
        new = {k: max(0.0, min(1.0, (base[k]+sum(v*ker[abs(k-l)] for l, v in act.items())-C*de*h)/(C*de*lT))) for k in t}
        dlt = max(abs(new[k]-t[k]) for k in t); t = new
        if first is None: first = sum(t.values())
        if dlt < 1e-13: break
    S = sum(t.values()); N = ceil(K*lT)**2/16
    return first, S, n+1, (P+S)/N, sum(1 for v in t.values() if v > 0)/x
for K, lT in ((200, 60), (1000, 60), (200, 100)):
    f, S, n, r, cnt = rounds(K, lT, 1.0)
    print(f" K={K} logT={lT}: first round new/T={f:.5f}, all rounds={S:.5f}, rounds={n}, K*new/T={K*S:.3f}, total/N={r:.2e}, active points/x={cnt:.2f}")
f, S, n, r, cnt = rounds(200, 60, 1.0, usedelta=False)
print(f" control (degree cost dropped): first={f:.3f}, all rounds={S:.3f}, active/x={cnt:.2f} (much larger => iteration can detect growth)")

print("\n== 7 (diagnostic) item 8.1 random search, log-parameters, constants=1; best min ratio ==")
def search(use_der=True, use_deg=True, n=200000, big=60.0):
    random.seed(7); best = (-1e9, None)
    for _ in range(n):
        lS = random.choice([0.0, random.uniform(0.7, 100)]); lTT = random.choice([0.0, random.uniform(0.7, 100)])
        lE = exp(random.uniform(log(0.7), log(100))); lk = -random.uniform(0.7, 60)
        lZ = lTT+2*lS; lN = lZ-lk
        if lN < big: continue
        l0 = random.uniform(0, lN); l1 = lN-l0
        # work with logs: gain = lZ+log lE
        G_ = lZ+log(lE)
        gr = l1+lS+lE
        ld = max(l0, l1+lS) if use_deg else 0.0
        hs = [0.0]
        if lTT > 0 and use_der: hs.append(lk+lTT+log(max(l0, l1, .7)))
        if lS > 0: hs.append(lk+l0+log(max(lS, .7)))
        v = min(G_-gr, G_-ld-max(hs))
        if v > best[0]: best = (v, tuple(round(u, 2) for u in (lS, lTT, lE, lk, l0, l1)))
    return best
print(" full cost, log N>=60:  best log-ratio, (logS,logT,logE,logkappa,logL0,logL1) =", search())
print(" full cost, log N>=120:", search(big=120.0))
print(" control (degree cost dropped), log N>=60:", search(use_deg=False))
