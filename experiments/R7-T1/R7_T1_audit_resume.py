"""R7-T1 Step 2: audit of this round's own runs, done after the interruption.  Category 4.
Deps: r7_algB.py, R7_T1_RD_anneal.py, R7_T1_RA_top100.txt (same dir).
(1) canonical R-A top-100 by (nu, W), compared with the file R-C used (heap ties could differ);
(2) replays 4 restarts of R7_T1_RD_anneal.py (1e5 proposals, same seeds) and counts actual
    algorithm-B calls, distinct words, distinct words with K<=2e6, sum of their K, and peak RSS.
"""
import sys, time, itertools, resource, heapq
from fractions import Fraction
from multiprocessing import Pool
sys.path.insert(0, '.')
import r7_algB
from r7_algB import mstar_B, continuants


def top(task):
    amax, l, pre = task
    it = (pre + t for t in itertools.product(range(1, amax + 1), repeat=l - len(pre)))
    return heapq.nsmallest(100, ((Fraction(*mstar_B(W)[:2]), W) for W in it if continuants(W)[0] >= 2))


def replay(k):
    import R7_T1_RD_anneal as RD
    calls = [0]; seen = set(); small = {}
    def wrapped(W):
        calls[0] += 1
        seen.add(hash(W))
        K = continuants(W)[0]
        if K <= 2 * 10**6:
            small[W] = K
        return mstar_B(W)
    RD.mstar_B = wrapped
    out = RD.run((k, 100000))
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024
    return k, calls[0], len(seen), len(small), sum(small.values()), rss, out[1][0]


if __name__ == '__main__':
    t0 = time.time()
    tasks = [(a, l, p) for a, L in ((6, 7), (12, 5), (40, 3)) for l in range(1, L + 1)
             for p in itertools.product(range(1, a + 1), repeat=1)]
    with Pool(4, maxtasksperchild=1) as pool:
        allw = set()
        for r in pool.imap_unordered(top, tasks):
            allw.update(r)
        can = sorted(allw)[:100]
        old = []
        for line in open('R7_T1_RA_top100.txt'):
            f, w = line.split()
            old.append((Fraction(f), tuple(map(int, w.split(',')))))
        print(f"(1) canonical top-100 == file: {can == old}; first 50 equal: {can[:50] == old[:50]}; "
              f"in canonical50 not file50: {[w for f, w in can[:50] if (f, w) not in old[:50]]}", flush=True)
        for k, c, s, ns, sk, rss, best in pool.imap_unordered(replay, [0, 4, 18, 40]):
            print(f"(2) restart k={k}: B calls={c} distinct(hash)={s} distinct K<=2e6: {ns} (sum K={sk}) "
                  f"peakRSS={rss:.0f}MB best={best} (~{float(best):.7f})", flush=True)
    print(f"elapsed {time.time()-t0:.1f}s")
