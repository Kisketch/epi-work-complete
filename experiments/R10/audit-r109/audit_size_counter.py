"""Audit, items 4, 5, 8.1. Parts A0 exact; the rest are floating-point DIAGNOSTICS of
main-order estimates (category 4). C = common value used for every implied constant."""
from fractions import Fraction as Fr
from math import comb, ceil, sqrt, log
from mpmath import mp, mpf
mp.dps = 60

print("== A0 (exact): Siegel system + delta extra equations forcing deg B<=0 ==")
def G_series(n):
    g = [Fr(0)]*n
    for k in range(1, n, 2):
        s = (-1)**((k-1)//2); g[k] = Fr(16*s, k*5**k)-Fr(4*s, k*239**k)
    return g
def mul(a, b, n):
    o = [Fr(0)]*n
    for i, x in enumerate(a):
        if x:
            for j in range(n-i): o[i+j] += x*b[j]
    return o
def nullspace(rows, n):
    rows = [r[:] for r in rows]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]
        iv = 1/rows[r][c]; rows[r] = [x*iv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]; rows[i] = [x-f*y for x, y in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    out = []
    for f in (c for c in range(n) if c not in piv):
        v = [Fr(0)]*n; v[f] = Fr(1)
        for i, c in enumerate(piv): v[c] = -rows[i][f]
        out.append(v)
    return out
def Bpoly(v, idx, m1, m2, a, b):
    P = [Fr(0)]*(m1+m2+1)
    for c, (_, i, j) in zip(v, idx):
        if c:
            for s in range(j+1):   # b^(m2-j) x^i (a-bx)^j
                P[i+s] += c*b**(m2-j)*comb(j, s)*a**(j-s)*(-b)**s
    return P
for (L0, m1, m2, M, a, b) in [(3, 2, 2, 12, 6, 1), (5, 2, 2, 20, 41, 7), (4, 3, 2, 20, 6, 1)]:
    idx = [(x, i, j) for x in range(L0+1) for i in range(m1+1) for j in range(m2+1)]
    N, de = len(idx), m1+m2
    e = [Fr(1)]
    for k in range(1, M): e.append(e[-1]/k)
    g = G_series(M); ser = {}
    for i in range(m1+1):
        s = [Fr(1)]+[Fr(0)]*(M-1)
        for _ in range(i): s = mul(s, e, M)
        for j in range(m2+1):
            ser[i, j] = s; s = mul(s, g, M)
    T = [[ser[i, j][k-x] if k >= x else Fr(0) for (x, i, j) in idx] for k in range(M)]
    cols = [Bpoly([Fr(int(t == u)) for u in range(N)], idx, m1, m2, a, b) for t in range(N)]
    Dg = [[cols[t][s] for t in range(N)] for s in range(1, de+1)]
    ns = nullspace(T+Dg, N); ctl = nullspace(T, N)
    okdeg = all(all(c == 0 for c in Bpoly(v, idx, m1, m2, a, b)[1:]) for v in ns)
    nz = sum(Bpoly(v, idx, m1, m2, a, b)[0] != 0 for v in ns)
    cdeg = max(max((s for s, c in enumerate(Bpoly(v, idx, m1, m2, a, b)) if c), default=0) for v in ctl)
    print(f"N={N} M={M} M>L0:{M>L0} delta={de}: dim={len(ns)} >= N-M-delta={N-M-de}:{len(ns)>=N-M-de}"
          f" all deg B<=0:{okdeg}; basis vectors with B!=0: {nz} (heights NOT controlled)"
          f" | control without extra eqs: max deg B={cdeg}")

print("\n== A (diagnostic) 4.1: L0=M/2, m1=m2=m=ceil(K sqrt(log M)), r=2; value/log-scale divided by M ==")
print("columns: gain-growth-h (d=0, needs >0) ; control (same F, d=delta cost C d^2(h+d))")
for C in (1, 10, 100):
    K = 20*C
    for lm in (1e4, 1e6, 1e8):            # lm = log M
        m = ceil(K*sqrt(lm)); de = 2*m
        kappa = 2/((m+1)**2)
        h = 2*C*kappa*lm                  # h/M
        small = (C*de)/mp.e**lm           # O(delta) terms divided by M
        net = mpf(log(2))/2 - h - small
        ctl = mpf(log(2))/2 - h - C*de**2*h
        print(f"C={C} logM={lm:.0e} m={m} net/M={mp.nstr(net,5)}  control d=delta: {mp.nstr(ctl,5)}")

print("\n== B (diagnostic) 4.2: clustered points 1-k/Q, target 1, basis (Q(z-1))^a, d=delta=2 (m1=m2=1) ==")
print("W=P^(A+1), Q=2W, L0=floor(PM/2); gain-growth vs C*delta^2*(h+delta)")
def cluster(C, A, lP, lM):
    """everything divided by P*M*log P"""
    N_over = 2.0                          # N ~ (PM/2)*4 = 2PM -> kappa=1/2
    k = 1/N_over
    h = k/(1-k)*C*(0.5 + (lM + (A+2)*lP)/(mp.e**lP*lP))   # point L0 logP + derivative M(logM+logQ)
    net = A - (A+1)*0.5
    return net, C*4*h
print("C enters twice (measure and height), so A must be >> C^2. First run used only A=50C; those rows are kept as a control.")
for C, A in [(1, 50), (10, 500), (100, 5000), (10, 50*10**2), (100, 50*100**2)]:
    print(f"  [{'A=50C^2' if A == 50*C*C else 'A=50C: too small for large C (control)'}]")
    for lM in (1e2, 1e4, 1e8):
        lP = 2*log(lM)+2*log(100*A)
        net, cost = cluster(C, A, lP, lM)
        print(f"C={C} A={A} logM={lM:.0e} logP={lP:.2f}: (gain-growth)/cost = {mp.nstr(net/cost,5)}")
print("exact-gain check: sum_k log(W/k) >= P log(W/P):")
for P in (10, 100, 1000):
    W = mpf(P)**11
    s = sum(mp.log(W/k) for k in range(1, P+1))
    print(f"  P={P}: gain per zero={mp.nstr(s/P,6)}  (grows like 10 log P; O(1) claim fails)")
print("control, spread points (gain O(1) per zero, kappa>=1/(m1 m2), point height log P):")
for lP in (10, 100, 1000):
    print(f"  logP={lP}: best gain/cost <= C'/{lP} = {1/lP:.4f}*C'  (rejected, as item 4.2 says)")

print("\n== C (diagnostic) item 5: two clusters A=k/H, B=1-k/H, v=0 on A, v=1 on B ==")
def interp_sup(nodes, vals, r=mpf(3)/2, samples=180):
    best = mpf(0)
    for t in range(samples):
        z = r*mp.expjpi(mpf(2*t)/samples); s = mp.mpc(0)
        for i, xi in enumerate(nodes):
            if vals[i]:
                pr = mp.mpc(1)
                for j, xj in enumerate(nodes):
                    if j != i: pr *= (z-xj)/(xi-xj)
                s += vals[i]*pr
        best = max(best, abs(s))
    return best
mp.dps = 400
for n in (2, 4, 6):
    row = []
    for e10 in (3, 6, 12, 24):
        H = mpf(10)**e10
        nodes = [k/H for k in range(1, n+1)]+[1-k/H for k in range(1, n+1)]
        row.append(mp.nstr(interp_sup(nodes, [0]*n+[1]*n), 6))
    print(f"  n={n} per cluster, H=1e3,1e6,1e12,1e24: sampled sup_|z|=1.5 |v| = {row}")
print("control, spread alternating 0/1 nodes on [-1,1]: sup must grow")
for P in (4, 8, 16, 32):
    nodes = [mpf(-1)+mpf(2*k)/(P-1) for k in range(P)]
    print(f"  P={P}: {mp.nstr(interp_sup(nodes, [k%2 for k in range(P)], samples=60), 6)}")
mp.dps = 60
print("balance, H=M, g~log M, V=1, m1=m2=K^2, P=K^4 (fixed!), half the points zeros, kappa=1/4")
for C in (1, 10, 100):
    K = 100*C; P = K**4; de = 2*K*K
    # divided by M log M, M->infinity with K fixed
    h = (1/3)*C*(2+2*P/K**4); gain = P/4
    T_over_M = (gain/2)/(C*de*2)
    need = 2*2                       # (P/2) T >= N = 2PM
    print(f"C={C} K={K}: gain/(C delta h)={gain/(C*de*h):.4g}, T/M={T_over_M:.4g} (needs >={need}) "
          f"-> total zeros reach N:{T_over_M>=need}; P fixed while delta*log(MP)->infinity")
print("NOT counted: arithmetic height/denominators of v_P and G_P (the material does not count them either).")

print("\n== D (diagnostic) 8.1 with the value at ONE target forced to degree 0 ==")
print("T=S, E=100, c=0.005, L1=c S^2, L0=8S/c, Z=S^3; units of S^3")
for lS in (20, 50, 200):
    S = mp.e**lS; c = mpf('0.005'); E = 100
    L1, L0 = c*S**2, 8*S/c
    Z = S**3; D = L0+L1*S
    h = 1000*(S*mp.log(L0+L1)+L0*mp.log(S))
    net = Z*log(E/10) - L1*S*E - L0*mp.log(S*E) - 3*D - h
    ctl = Z*log(E/10) - L1*S*E - (L0+L1*S)*h
    print(f"  logS={lS}: net/S^3={mp.nstr(net/S**3,6)}; control delta*h cost: {mp.nstr(ctl/S**3,6)}")
