"""R7-T1 Step 2: independent re-check of the record (smallest-nu) words found in this round,
plus a T5 side signal.  Category 4.  Deps: r7_algA.py, r7_algB.py, r7_cert.py (same dir), numpy.
Words below are copied from R7_T1_RD_anneal.out, R7_T1_RF_block_families.out and an exploratory
block scan (they are inputs, not results).
For each word: m*_B(W), m*_B(W^rev) (T3(c) consistency), r7_cert.v_direct(W, witness) (independent
literal evaluation of S.1), and m*_A(W) when K<=4*10^6; margin m* - 2/3 is printed exactly.
"""
import sys
from fractions import Fraction
sys.path.insert(0, '.')
from r7_algA import mstar_A, A_MAX_K
from r7_algB import mstar_B, continuants
from r7_cert import v_direct, Kc

WORDS = [
    (5, 1, 1, 1, 5),
    (2, 5, 1, 1, 1, 5, 1, 2, 1),
    (2, 5, 1, 2, 2, 1, 5, 1, 1, 1, 5, 1, 2, 3, 12, 1),
    (5, 1, 1, 1, 5, 1, 1, 1, 5, 1, 1, 1, 5),
    (5, 1, 1, 1, 3, 1, 1, 1, 5),
    (2, 5, 1, 1, 1, 3, 1, 1, 1, 5, 1, 1),
    (2, 1, 1, 1, 4, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 2),
    (1, 1, 1, 1, 4, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 1),
    (1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1),
    (1, 2, 2, 4, 1, 1, 1, 7, 6, 7, 1, 1, 1, 4, 2, 2, 1),
    (6, 40, 1, 2, 2, 4, 1, 1, 1, 7, 6, 7, 1, 1, 1, 4, 2, 2, 1, 36, 4),
    (155, 1, 6, 40, 1, 2, 2, 4, 1, 1, 1, 7, 6, 7, 1, 1, 1, 4, 2, 2, 1, 36, 4, 1, 5, 1, 1, 6, 1, 262, 115, 905, 3, 723, 5, 5, 618, 1, 1),
]
bad = 0
for W in WORDS:
    K = continuants(W)[0]
    assert K == Kc(W)
    b = mstar_B(W); f = Fraction(b[0], b[1])
    br = mstar_B(W[::-1]); fr = Fraction(br[0], br[1])
    vd = v_direct(W, b[2])
    fa = None
    if K <= A_MAX_K:
        a = mstar_A(W); fa = Fraction(a[0], a[1])
    ok = (fr == f) and (vd == f) and (fa is None or fa == f)
    bad += not ok
    print(f"W={W}\n   l={len(W)} K={K} m*_B={f} (~{float(f):.10f}) witness r={b[2]}\n"
          f"   m*_B(W^rev)={fr}  v_direct(W,r)={vd}  m*_A={fa if fa is not None else 'n/a (K>4e6)'}  consistent={ok}\n"
          f"   m* - 2/3 = {f - Fraction(2, 3)} (~{float(f - Fraction(2, 3)):.6f})")
print("T5 side signal: nu((w,1,w)) == w/(w+1) for w=3..1000 ?")
t5bad = [w for w in range(3, 1001) if Fraction(*mstar_B((w, 1, w))[:2]) != Fraction(w, w + 1)]
print(f"   failures: {t5bad[:10]} (count {len(t5bad)}); nu((1,1,1))={Fraction(*mstar_B((1,1,1))[:2])}, nu((2,1,2))={Fraction(*mstar_B((2,1,2))[:2])}")
print(f"crosscheck inconsistencies: {bad}")
