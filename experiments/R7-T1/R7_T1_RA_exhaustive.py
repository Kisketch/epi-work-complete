"""R7-T1 Step 2, range R-A (exhaustive), with A/B cross-check and T3 checks.
Category 4 (finite computation).  Deps: r7_algA.py, r7_algB.py, numpy (same dir).
Groups: (i) letters<=6, len<=7; (ii) letters<=12, len<=5; (iii) letters<=40, len<=3.
No reversal reduction is used.  For every word W with K>=2:
  * m*_A(W) == m*_B(W) and identical smallest witness r in [1, K//2];
  * T3(a): lambda_i = K/(c_i c'_i) == [w_i; w_{i-1},...,w_1] + [0; w_{i+1},...,w_l] (exact);
  * T3(b): coefficient recurrence a_0=0,a_1=1,a_{i+1}=w_i a_i+a_{i-1} gives a_i=c_i, a_{l+1}=K;
  * T3(c): K(W^rev)==K(W) and m*_B(W^rev)==m*_B(W);
  * m*<=1 (so nu = m* for K>=2).
Usage: python3 R7_T1_RA_exhaustive.py [nproc]
"""
import sys, time, itertools, heapq, math
from fractions import Fraction
from multiprocessing import Pool
sys.path.insert(0, '.')
from r7_algA import mstar_A
from r7_algB import mstar_B, continuants

GROUPS = {'i': (6, 7), 'ii': (12, 5), 'iii': (40, 3)}
THR = Fraction(2, 3)
REC = Fraction(891, 1270)


def cf(seq):            # [a0; a1, ..., an] exact, seq non-empty
    x = Fraction(seq[-1])
    for a in reversed(seq[:-1]):
        x = a + 1 / x
    return x


def t3a(W, K, c, cp):
    l = len(W)
    for i in range(1, l + 1):
        lam = Fraction(K, c[i] * cp[i])
        first = cf(list(reversed(W[:i])))          # [w_i; w_{i-1},...,w_1]
        second = Fraction(0) if i == l else 1 / cf(list(W[i:]))  # [0; w_{i+1},...,w_l]
        if lam != first + second:
            return False
    return True


def t3b(W, K, c):
    a_prev, a = 0, 1
    l = len(W)
    for i in range(1, l + 1):
        if a != c[i]:
            return False
        a_prev, a = a, W[i - 1] * a + a_prev
    return a == K


def work(task):
    grp, l, prefix = task
    amax, _ = GROUPS[grp]
    out = dict(n=0, AB_fail=[], T3a_fail=[], T3b_fail=[], T3c_fail=[], gt1=0,
               below_thr=[], below_rec=[], top=[], by_l={}, by_K={})
    rest = l - len(prefix)
    for tail in itertools.product(range(1, amax + 1), repeat=rest):
        W = prefix + tail
        K, c, cp = continuants(W)
        if K < 2:
            continue
        out['n'] += 1
        b = mstar_B(W)
        a = mstar_A(W)
        fb = Fraction(b[0], b[1])
        if (a[0], a[1], a[2]) != (b[0], b[1], b[2]):
            out['AB_fail'].append((W, a, b))
        if not t3a(W, K, c, cp):
            out['T3a_fail'].append(W)
        if not t3b(W, K, c):
            out['T3b_fail'].append(W)
        Wr = W[::-1]
        br = mstar_B(Wr)
        if continuants(Wr)[0] != K or (br[0], br[1]) != (b[0], b[1]):
            out['T3c_fail'].append((W, b, br))
        if fb > 1:
            out['gt1'] += 1
        if fb < THR:
            out['below_thr'].append((W, b))
        if fb < REC:
            out['below_rec'].append((W, b))
        key = (fb, W, b[2], K)
        if len(out['top']) < 120:
            heapq.heappush(out['top'], (-fb, W, b[2], K))
        elif fb < -out['top'][0][0]:
            heapq.heapreplace(out['top'], (-fb, W, b[2], K))
        kb = int(math.log10(K))
        for d, k in ((out['by_l'], len(W)), (out['by_K'], kb)):
            if k not in d or fb < d[k][0]:
                d[k] = (fb, W, b[2])
    return grp, out


def tasks():
    for grp, (amax, lmax) in GROUPS.items():
        for l in range(0, lmax + 1):
            plen = min(l, 2 if grp != 'iii' else 1)
            for prefix in itertools.product(range(1, amax + 1), repeat=plen):
                yield (grp, l, prefix)


if __name__ == '__main__':
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    t0 = time.time()
    agg = {g: dict(n=0, AB_fail=[], T3a_fail=[], T3b_fail=[], T3c_fail=[], gt1=0,
                   below_thr=[], below_rec=[], top=[], by_l={}, by_K={}) for g in GROUPS}
    with Pool(nproc) as pool:
        for grp, o in pool.imap_unordered(work, list(tasks()), chunksize=1):
            A = agg[grp]
            A['n'] += o['n']; A['gt1'] += o['gt1']
            for k in ('AB_fail', 'T3a_fail', 'T3b_fail', 'T3c_fail', 'below_thr', 'below_rec'):
                A[k] += o[k]
            A['top'] += [(-x[0], x[1], x[2], x[3]) for x in o['top']]
            for dk in ('by_l', 'by_K'):
                for k, v in o[dk].items():
                    if k not in A[dk] or v[0] < A[dk][k][0] or (v[0] == A[dk][k][0] and v[1] < A[dk][k][1]):
                        A[dk][k] = v
    allrank = []
    for g, A in agg.items():
        amax, lmax = GROUPS[g]
        print(f"=== group ({g}): letters<=%d, len<=%d ===" % (amax, lmax))
        print(f"  words with K>=2: {A['n']}")
        print(f"  A/B mismatches (value or witness): {len(A['AB_fail'])}  {A['AB_fail'][:5]}")
        print(f"  T3(a) failures: {len(A['T3a_fail'])}  T3(b) failures: {len(A['T3b_fail'])}  T3(c) failures: {len(A['T3c_fail'])} {A['T3c_fail'][:3]}")
        print(f"  words with m*>1: {A['gt1']}")
        print(f"  words with nu < 2/3: {len(A['below_thr'])}  {A['below_thr'][:10]}")
        print(f"  words with nu < 891/1270: {len(A['below_rec'])}")
        for W, b in sorted(A['below_rec'], key=lambda x: Fraction(x[1][0], x[1][1]))[:40]:
            print(f"     nu={b[0]}/{b[1]} (~{b[0]/b[1]:.6f}) W={W} r={b[2]}")
        print("  min nu by length l:")
        for k in sorted(A['by_l']):
            v = A['by_l'][k]; print(f"     l={k:2d}: {v[0]} (~{float(v[0]):.6f}) W={v[1]} r={v[2]}")
        print("  min nu by floor(log10 K):")
        for k in sorted(A['by_K']):
            v = A['by_K'][k]; print(f"     log10K={k}: {v[0]} (~{float(v[0]):.6f}) W={v[1]} r={v[2]}")
        top = sorted(A['top'])[:15]
        print("  15 smallest nu:")
        for fb, W, r, K in top:
            print(f"     {fb} (~{float(fb):.6f}) W={W} K={K} r={r}")
        allrank += A['top']
    allrank = sorted(set((fb, W) for fb, W, r, K in allrank))[:100]
    with open('R7_T1_RA_top100.txt', 'w') as f:
        for fb, W in allrank:
            f.write(f"{fb}\t{','.join(map(str, W))}\n")
    tot_fail = sum(len(A[k]) for A in agg.values() for k in ('AB_fail', 'T3a_fail', 'T3b_fail', 'T3c_fail'))
    print(f"TOTAL words={sum(A['n'] for A in agg.values())} total A/B+T3 failures={tot_fail} "
          f"nu<2/3 certificates={sum(len(A['below_thr']) for A in agg.values())}")
    print(f"overall min nu in R-A: {allrank[0][0]} (~{float(allrank[0][0]):.6f}) at W={allrank[0][1]}")
    print(f"top-100 list written to R7_T1_RA_top100.txt; elapsed {time.time()-t0:.1f}s")
