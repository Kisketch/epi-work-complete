"""R7-T1 Step 2, extension R-E (beyond the spec): exhaustive over longer words, algorithm B only,
plus algorithm A on a deterministic 1-in-500 subsample with K<=2*10^6.  Category 4.
Deps: r7_algA.py, r7_algB.py (same dir), numpy.
Groups (exact length l, all words): letters<=6, l=8,9; letters<=5, l=10; letters<=3, l=11..14;
letters<=2, l=15..20.
Usage: python3 R7_T1_RE_exhaustive_ext.py [nproc]
"""
import sys, time, itertools, heapq
from fractions import Fraction
from multiprocessing import Pool
sys.path.insert(0, '.')
from r7_algA import mstar_A
from r7_algB import mstar_B, continuants

GROUPS = [(6, 8), (6, 9), (5, 10)] + [(3, l) for l in range(11, 15)] + [(2, l) for l in range(15, 21)]
THR = Fraction(2, 3)
REC = Fraction(4270, 6101)   # new record found in this round (W=(5,1,1,1)^3 5); report words below it


def work(task):
    amax, l, prefix = task
    n = 0; nA = 0; abf = []; thr = []; rec = []; top = []
    for tail in itertools.product(range(1, amax + 1), repeat=l - len(prefix)):
        W = prefix + tail
        b = mstar_B(W)
        n += 1
        f = Fraction(b[0], b[1])
        if n % 500 == 0 and continuants(W)[0] <= 2 * 10**6:
            a = mstar_A(W); nA += 1
            if a[:3] != b[:3]: abf.append((W, a, b))
        if f < THR: thr.append((W, b))
        if f < REC: rec.append((W, b))
        if len(top) < 20:
            heapq.heappush(top, (-f, W, b[2]))
        elif f < -top[0][0]:
            heapq.heapreplace(top, (-f, W, b[2]))
    return amax, l, n, nA, abf, thr, rec, [(-x[0], x[1], x[2]) for x in top]


def tasks():
    for amax, l in GROUPS:
        plen = 3 if amax >= 5 else (4 if amax == 3 else 6)
        for prefix in itertools.product(range(1, amax + 1), repeat=plen):
            yield (amax, l, prefix)


if __name__ == '__main__':
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    t0 = time.time()
    agg = {}
    with Pool(nproc) as pool:
        for amax, l, n, nA, abf, thr, rec, top in pool.imap_unordered(work, list(tasks()), chunksize=1):
            A = agg.setdefault((amax, l), dict(n=0, nA=0, abf=[], thr=[], rec=[], top=[]))
            A['n'] += n; A['nA'] += nA; A['abf'] += abf; A['thr'] += thr; A['rec'] += rec; A['top'] += top
    tot_thr = 0
    for key in GROUPS:
        A = agg[key]
        top = sorted(A['top'])[:5]
        tot_thr += len(A['thr'])
        print(f"letters<={key[0]} l={key[1]:2d}: words={A['n']}  A-checked={A['nA']} A/B mismatches={len(A['abf'])}  "
              f"nu<2/3: {len(A['thr'])}  nu<4270/6101: {len(A['rec'])}")
        for f, W, r in top[:3]:
            print(f"      {f} (~{float(f):.8f}) W={W} r={r}")
        for W, b in sorted(A['rec'], key=lambda x: Fraction(x[1][0], x[1][1]))[:5]:
            print(f"      BELOW 4270/6101: {b[0]}/{b[1]} (~{b[0]/b[1]:.8f}) W={W} r={b[2]}")
    print(f"TOTAL nu<2/3 certificates: {tot_thr}; elapsed {time.time()-t0:.1f}s")
