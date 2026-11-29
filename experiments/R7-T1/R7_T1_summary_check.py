"""R7-T1 Step 2: final summary checks (standard library only; imports no local code).  Category 4.
(1) third independent computation: literal S.1 loop over ALL r=1..K-1 for the record word(s);
(2) end marker / error scan of every .out used in the report;
(3) Colab wall-time estimate for the optional larger run, from the measured R-D2 spec run.
"""
import re, time
from fractions import Fraction as F


def K(s):
    a, b = 1, 0
    for w in s:
        a, b = w * a + b, a
    return a


def brute(W):
    k = K(W); data = [(K(W[:i]), K(W[:i]) * K(W[i + 1:])) for i in range(len(W))]
    best = None
    for r in range(1, k):
        n, d = 0, 1
        for c, D in data:
            x = c * r % k
            x = min(x, k - x)
            if x * d > n * D:
                n, d = x, D
                if best and n * best[1] > best[0] * d:
                    break
        else:
            if best is None or n * best[1] < best[0] * d:
                best = (n, d, r)
    return k, F(best[0], best[1]), best[2]


t0 = time.time()
print("(1) literal brute force over all r (smallest r reaching the minimum)")
for W in [(5, 1, 1, 1, 5), (5, 1, 1, 1, 3, 1, 1, 1, 5),
          (2, 1, 1, 1, 4, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 2),
          (1, 1, 1, 1, 4, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 1)]:
    k, m, r = brute(W)
    print(f"   W={W} K={k} m*={m} (~{float(m):.10f}) r={r}  m*-2/3={m - F(2, 3)} (~{float(m - F(2, 3)):.6f})")
print("(2) output completeness")
marks = {'R7_T1_g0_calibration.out': 'g0 RESULT: PASS', 'R7_T1_RA_exhaustive.out': 'elapsed',
         'R7_T1_RB_large_letters.out': 'elapsed', 'R7_T1_RC_repeats.out': 'elapsed',
         'R7_T1_RD_anneal.out': 'elapsed', 'R7_T1_RD_anneal_ext.out': 'elapsed',
         'R7_T1_RD2_spec.out': 'DONE', 'R7_T1_RD2_records.out': 'DONE',
         'R7_T1_RE_exhaustive_ext.out': 'TOTAL', 'R7_T1_RF_block_families.out': 'elapsed',
         'R7_T1_RG_trend.out': 'DONE', 'R7_T1_audit_resume.out': 'elapsed',
         'R7_T1_final_crosscheck.out': 'crosscheck inconsistencies: 0'}
for f, m in marks.items():
    s = open(f).read(); last = s.rstrip().splitlines()[-1] if s.strip() else ''
    print(f"   {f:34s} complete={m in last}  traceback={'Traceback' in s}")
print("(3) optional Colab run: 50 restarts x 1000000 B calls (random starts, k=50..99)")
el = float(re.search(r'DONE elapsed ([0-9.]+)s', open('R7_T1_RD2_spec.out').read()).group(1))
per = el * 8 / 5000000
print(f"   measured here: {el}s wall, 8 processes, 5000000 B calls -> {per*1000:.3f} ms per call per process")
for n in (2, 8):
    print(f"   {n} processes at that speed: ~{50 * 1000000 * per / n / 3600:.1f} h")
print(f"DONE elapsed {time.time()-t0:.1f}s")
