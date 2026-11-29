"""R7-T1 Step 2, calibration gate (g0).  Category 4 (finite computation).
Deps: r7_algA.py, r7_algB.py, r7_cert.py (same directory), numpy.
Expected values are parsed from the R6 output files (not retyped), except the
five T6 values which are quoted verbatim from PLAN_GRAPH.md R7.4.
"""
import re, sys, time, itertools
from fractions import Fraction
sys.path.insert(0, '.')
from r7_algA import mstar_A
from r7_algB import mstar_B
from r7_cert import v_direct, nu_graph, Kc

t0 = time.time()
fails = 0
def nu_of(W, alg):
    res = alg(W)
    if res is None:
        return Fraction(1), None
    return min(Fraction(1), Fraction(res[0], res[1])), res[2]

def check(label, W, expect, use_A=True):
    global fails
    nb, wb = nu_of(W, mstar_B)
    na, wa = nu_of(W, mstar_A) if (use_A and Kc(W) <= 4 * 10**6) else (None, None)
    ok = (nb == expect) and (na is None or na == expect)
    # independent witness check
    if wb is not None:
        ok = ok and (min(Fraction(1), v_direct(W, wb)) == nb)
    if not ok:
        fails += 1
    print(f"  {label:6s} W={W} K={Kc(W)} expect={expect} B={nb} A={na} witness_B={wb} {'OK' if ok else 'FAIL'}")

print("(1) PLAN_GRAPH R7.4 T6 recorded values")
T6 = [((5, 1, 5), Fraction(5, 6)), ((3, 1, 3), Fraction(3, 4)), ((5, 1, 1, 1, 5), Fraction(12, 17)),
      ((2, 5, 1, 1, 1, 5, 1, 2, 1), Fraction(26, 37)),
      ((2, 5, 1, 2, 2, 1, 5, 1, 1, 1, 5, 1, 2, 3, 12, 1), Fraction(891, 1270))]
for W, e in T6:
    check("T6", W, e)

print("(2) T1b families parsed from experiments/R6-S2/R6_R6-S2_T1b_structure.out")
txt = open('../R6-S2/R6_R6-S2_T1b_structure.out').read()
fam_n = 0
for line in txt.splitlines():
    m = re.match(r'\s*\(w,([0-9,]*)w\):(.*)', line)
    if not m:
        continue
    mid = tuple(int(x) for x in m.group(1).split(',') if x)
    for w, val in re.findall(r'w=(\d+):([0-9/]+)\(', m.group(2)):
        W = (int(w),) + mid + (int(w),)
        check("T1b", W, Fraction(val))
        fam_n += 1
print(f"  family entries checked: {fam_n}")

print("(3) nu = 1 words")
for W in [(), (1,), (1, 1), (2,), (1, 1, 1), (2, 3)]:
    check("one", W, Fraction(1))

print("(4) all-ones l=2..24 parsed from experiments/R6-S2/audit_S7_check.out")
txt = open('../R6-S2/audit_S7_check.out').read()
for l, K, val in re.findall(r'l=\s*(\d+) K=\s*(\d+) m\*=([0-9/]+)', txt):
    W = (1,) * int(l)
    assert Kc(W) == int(K)
    check("ones", W, Fraction(val))

print("(5) nu by the closed-walk definition (r7_cert.nu_graph) vs min(1,m*_B), all words letters<=6, len<=7, K<=90")
cnt = mism = 0
for l in range(0, 8):
    for W in itertools.product(range(1, 7), repeat=l):
        if Kc(W) > 90:
            continue
        g = nu_graph(W)
        nb, _ = nu_of(W, mstar_B)
        cnt += 1
        if g != nb:
            mism += 1
            print("   MISMATCH", W, g, nb)
fails += mism
print(f"  words={cnt} mismatches={mism}")

print(f"g0 RESULT: {'PASS' if fails == 0 else 'FAIL'} (fails={fails}); elapsed {time.time()-t0:.1f}s")
