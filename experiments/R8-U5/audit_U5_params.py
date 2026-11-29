#!/usr/bin/env python3
"""R8-U5 Step 4 audit (skeptic), part 4: independent optimisation over the REAL parameters.
Step 6: f(x,v)=min(S,S')^2 on (0,1]^2 (letter 2).  Rational interval branch-and-bound proves f<3 on
[0,1]^2 minus a small box about (sqrt3-1,sqrt3-1) (no other critical configuration of step 6);
inside the box the symbolic certificate 3-S(S+S')/2=3(x-v)^2/(2+s)^2 applies (audit_U5_symbolic.py).
Step 7: 1/t* = (1+rho)/(1-p)+(1+rho')/(1-q)-1 on the box of 7.3, exact grid including all vertices,
for each gap type; also what happens for thresholds that 7.3 does not give (controls).
RUN HISTORY: run 1 (audit_U5_params_run1_optimizer_stuck.out) had 1 failure, "optimum": the pattern
search in (x,v) axes stopped at 1.731894 < sqrt3.  Run 2 (audit_U5_params_run2_optimizer_stuck.out)
used s=x+v, d=x-v and failed again (1.731742).  Reason: S=S' is the curved ridge (1+x)(1+v)=3, on
which fixed-rate shrinking stalls.  Run 3 uses a nested search (bisection in v, 1-d search in x).
The tolerance was NEVER changed; both failed search results are still printed.  The numerical search is only illustrative:
the proof-grade statements are the symbolic certificate and the exact interval BB below."""
from fractions import Fraction as F
from itertools import product
import sys
fails = 0
def bad(m):
    global fails
    fails += 1; print("  FAIL", m)
def SSp(x, v):
    s = x+v; return (2+2*s+2*x*v)/(2+s), (10-2*s-2*x*v)/(2+s)
print("step 6: numeric maximisation of min(S,S') by grid refinement")
def search(rot):
    """pattern search; rot=True uses s=x+v, d=x-v (axes along/across the ridge S=S')."""
    A, B, h = (1., 0., 1.) if rot else (.5, .5, .5)
    for _ in range(60):
        pts = []
        for i, k in product(range(-8, 9), repeat=2):
            a, b = A+h*i/8, B+h*k/8
            X, Y = ((a+b)/2, (a-b)/2) if rot else (a, b)
            if 0 < X <= 1 and 0 < Y <= 1: pts.append((min(SSp(X, Y)), a, b, X, Y))
        val, A, B, X, Y = max(pts); h *= .6
    return val, X, Y
print("  [run 1 search, (x,v) axes, FAILED, kept for the record]", search(False))
print("  [run 2 search, (s,d) axes, FAILED, kept for the record]", search(True))
def inner(x):
    """best v for fixed x: S increases and S' decreases in v, so bisect on S-S' (or take an endpoint)."""
    a, b = 0., 1.
    f = lambda v: SSp(x, v)[0]-SSp(x, v)[1]
    if f(1.) <= 0: return min(SSp(x, 1.)), 1.
    if f(0.) >= 0: return min(SSp(x, 0.)), 0.
    for _ in range(60):
        c = (a+b)/2
        if f(c) < 0: a = c
        else: b = c
    return min(SSp(x, a)), a
A, h = .5, .5
for _ in range(40):
    val, cv, cx = max((*inner(X), X) for X in (A+h*i/50 for i in range(-50, 51)) if 0 <= X <= 1)
    A = cx; h *= .5
print(f"  max min(S,S') = {val:.10f} at ({cx:.8f},{cv:.8f}); sqrt3={3**.5:.10f}, sqrt3-1={3**.5-1:.8f}")
if abs(val-3**.5) > 1e-8 or abs(cx-(3**.5-1)) > 1e-4 or abs(cv-(3**.5-1)) > 1e-4: bad("optimum")
# S increasing in x and v (harmonic mean of 1+x,1+v); S' decreasing: S'=12/(2+s)-S.
lo, hi = F(7, 10), F(77, 100)                # excluded box; contains sqrt3-1 (checked exactly)
if not ((lo+1)**2 < 3 < (hi+1)**2): bad("excluded box")
def bb(thr, maxn=200000):
    """prove min(S,S')^2 < thr on [0,1]^2 minus the open excluded box; returns (proved, boxes)."""
    st = [(F(0), F(1), F(0), F(1), 0)]; n = 0
    while st:
        x0, x1, v0, v1, d = st.pop(); n += 1
        if n > maxn or d > 40: return False, n
        if lo <= x0 and x1 <= hi and lo <= v0 and v1 <= hi: continue
        up = min(SSp(x1, v1)[0], SSp(x0, v0)[1])
        if up*up < thr: continue
        if x1-x0 >= v1-v0: mx = (x0+x1)/2; st += [(x0, mx, v0, v1, d+1), (mx, x1, v0, v1, d+1)]
        else: mv = (v0+v1)/2; st += [(x0, x1, v0, mv, d+1), (x0, x1, mv, v1, d+1)]
    return True, n
for thr in (F(3), F(2999, 1000)):
    print(f"  interval BB, min(S,S')^2 < {thr} outside the box [{lo},{hi}]^2:", r := bb(thr))
    if not r[0]: bad("BB")
r = bb(F(27, 10)); print("  negative control (threshold 27/10 must NOT be provable):", r)
if r[0]: bad("BB control")
g = [F(i, 60) for i in range(1, 61)]
if any(min(SSp(x, v))**2 > 3 for x in g for v in g): bad("grid")
c_ = sum(min(SSp(x, v))**2 > F(299, 100) for x in g for v in g); print("  negative control: grid points with min(S,S')^2 > 2.99:", c_)
if not c_: bad("grid control")
print("  boundary 6.1: max S on {min(x,v)<=1/2} grid =", max(SSp(x, v)[0] for x in g for v in g if min(x, v) <= F(1, 2)))
if max(SSp(x, v)[0] for x in g for v in g if min(x, v) <= F(1, 2)) != F(12, 7): bad("12/7")

print("step 7: grid over (rho,sigma,rho',sigma'), gap type = (bound, parity sign)")
def tstar(rh, sg, rp, sp, sj, sk):
    p, q = sj*rh*sg, sk*rp*sp
    return 1/((1+rh)/(1-p)+(1+rp)/(1-q)-1)
types = {"gap=1 (odd)": (F(1, 3), -1), "gap>=2 even": (F(1, 4), 1), "gap>=3 odd": (F(1, 4), -1)}
for (n1, (b1, s1)), (n2, (b2, s2)) in product(types.items(), repeat=2):
    G1 = [b1*F(i, 6) for i in range(7)]; G2 = [b2*F(i, 6) for i in range(7)]   # i=0: limit rho or sigma -> 0
    t = min((tstar(a, b, c, d, s2, s1), tuple(map(str, (a, b, c, d)))) for a in G2 for b in G2 for c in G1 for d in G1)
    print(f"  left {n1:12s} right {n2:12s}: inf t* = {t[0]} at (rho,sigma,rho',sigma')={t[1]}")
    if t[0] < F(3, 5): bad("step 7 box")
t = tstar(*[F(1, 3)]*4, 1, 1); print("  negative control: bounds 1/3 for an even gap would give t* =", t, "(< 3/5)")
if t >= F(3, 5): bad("control")
t = tstar(*[F(1, 2)]*4, 1, 1); print("  negative control: bounds 1/2 (letters 2) would give t* =", t)
if t >= F(3, 5): bad("control")
print("failures =", fails); print("AUDIT_U5_PARAMS DONE", "ALL PASS" if fails == 0 else "FAILURES PRESENT")
sys.exit(fails != 0)
