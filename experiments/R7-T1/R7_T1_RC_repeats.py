"""R7-T1 Step 2, range R-C (repetitions U^n, 2<=n<=6).  Category 4.
Deps: r7_algA.py, r7_algB.py (same dir), numpy; reads R7_T1_RA_top100.txt (output of R-A).
U ranges over the 50 smallest-nu words of R-A (file order: sorted by (nu, W)) plus the
3 recorded optimal words of PLAN_GRAPH R7.4 T6.  A is also run when K<=2*10^6.
"""
import sys, time
from fractions import Fraction
sys.path.insert(0, '.')
from r7_algA import mstar_A
from r7_algB import mstar_B, continuants

t0 = time.time()
Us = []
for line in open('R7_T1_RA_top100.txt'):
    f, w = line.split()
    Us.append(tuple(int(x) for x in w.split(',')))
Us = Us[:50]
for W in [(5, 1, 1, 1, 5), (2, 5, 1, 1, 1, 5, 1, 2, 1), (2, 5, 1, 2, 2, 1, 5, 1, 1, 1, 5, 1, 2, 3, 12, 1)]:
    if W not in Us:
        Us.append(W)
print(f"#U = {len(Us)}")
best = (Fraction(2), None)
nA = 0; abf = []; thr = []; rec = []
lowered = 0; cnt = 0
for U in Us:
    b1 = mstar_B(U); f1 = Fraction(b1[0], b1[1])
    row = []
    for n in range(2, 7):
        W = U * n
        b = mstar_B(W); f = Fraction(b[0], b[1]); cnt += 1
        K = continuants(W)[0]
        if K <= 2 * 10**6:
            a = mstar_A(W); nA += 1
            if a[:3] != b[:3]: abf.append((W, a, b))
        if f < Fraction(2, 3): thr.append((W, b))
        if f < Fraction(891, 1270): rec.append((W, b))
        if f < f1: lowered += 1
        if f < best[0]: best = (f, W, b[2])
        row.append(f"n={n}:{f}(~{float(f):.6f})")
    print(f"U={U} nu(U)={f1}(~{float(f1):.6f}) | " + "  ".join(row))
print(f"words={cnt}; A also on {nA}; A/B mismatches={len(abf)}; nu<2/3: {len(thr)}; nu<891/1270: {len(rec)} {[(w, f'{b[0]}/{b[1]}') for w, b in rec[:10]]}")
print(f"#(U,n) with nu(U^n)<nu(U): {lowered}")
print(f"min nu in R-C: {best[0]} (~{float(best[0]):.6f}) at W={best[1]} r={best[2]}")
print(f"elapsed {time.time()-t0:.1f}s")
