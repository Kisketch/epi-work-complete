"""R7-T1 Step 2: trend report.  Category 4.  Deps: r7_algA.py, r7_algB.py (same dir), numpy.
(1) exhaustive min nu over words of exact length l whose largest letter is exactly m
    (l=3: m<=40; l=5: m<=12; l=7: m<=6; subsets of R-A, where A==B was checked on every word);
(2) large letter M attached to record words U: (U,M), (M,U), (U,M,U), (M,U,M); A also if K<=2e6.
"""
import sys, time, itertools
from fractions import Fraction
from multiprocessing import Pool
sys.path.insert(0, '.')
from r7_algA import mstar_A
from r7_algB import mstar_B, continuants


def job(t):
    l, amax, first = t
    d = {}
    for tail in itertools.product(range(1, amax + 1), repeat=l - 1):
        W = (first,) + tail
        b = mstar_B(W)
        if b is None:
            continue
        v = (Fraction(b[0], b[1]), W); m = max(W)
        if m not in d or v < d[m]:
            d[m] = v
    return l, d


if __name__ == '__main__':
    t0 = time.time(); agg = {}
    tasks = [(l, a, f) for l, a in ((3, 40), (5, 12), (7, 6)) for f in range(1, a + 1)]
    with Pool(3) as p:
        for l, d in p.imap_unordered(job, tasks):
            for m, v in d.items():
                if (l, m) not in agg or v < agg[(l, m)]:
                    agg[(l, m)] = v
    print("(1) min nu by (length, exact max letter)")
    for (l, m), v in sorted(agg.items()):
        print(f"   l={l} max={m}: {v[0]} (~{float(v[0]):.6f}) W={v[1]}")
    print("(2) large letters attached to record words")
    nA = bad = lower = cnt = 0
    for U in [(5, 1, 1, 1, 5), (5, 1, 1, 1, 3, 1, 1, 1, 5),
              (1, 1, 1, 1, 4, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 1)]:
        fu = Fraction(*mstar_B(U)[:2])
        print(f"   U={U} nu={fu} (~{float(fu):.10f})")
        for name, mk in (("(U,M)", lambda M: U + (M,)), ("(M,U)", lambda M: (M,) + U),
                         ("(U,M,U)", lambda M: U + (M,) + U), ("(M,U,M)", lambda M: (M,) + U + (M,))):
            row = []
            for M in (6, 10, 100, 1000, 10**4, 10**6):
                W = mk(M); b = mstar_B(W); f = Fraction(b[0], b[1]); cnt += 1; lower += f < fu
                if continuants(W)[0] <= 2 * 10**6:
                    nA += 1; bad += tuple(mstar_A(W)[:3]) != tuple(b[:3])
                row.append(f"M={M}:{float(f):.8f}{'<' if f < fu else ('=' if f == fu else '>')}")
            print(f"      {name:8s} " + "  ".join(row))
    print(f"   words={cnt}; strictly below nu(U) (exact): {lower}; A-checked={nA}; A/B mismatches={bad}")
    print(f"DONE elapsed {time.time()-t0:.1f}s")
