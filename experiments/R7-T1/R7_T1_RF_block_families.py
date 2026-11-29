"""R7-T1 Step 2, extension R-F (beyond the spec): structured families suggested by the record words,
W = (s_1, B, s_2, B, ..., B, s_n) with a fixed block B of ones and separators s_j.  Category 4.
Deps: r7_algB.py (same dir).  Families:
  (F1) B=(1,1,1), all separator tuples s in {1..8}^n, n<=6;   s in {2..7}^7
  (F2) B=(1,1,1), palindromic s (s_j = s_{n+1-j}) in {1..8}, n=7..10 (length <= 37)
  (F3) B=(1,), (1,1), (1,1,1,1): all s in {1..8}^n, n<=6
Usage: python3 R7_T1_RF_block_families.py [nproc]
"""
import sys, time, itertools
from fractions import Fraction
from multiprocessing import Pool
sys.path.insert(0, '.')
from r7_algB import mstar_B


def mk(s, B):
    W = []
    for i, x in enumerate(s):
        W.append(x)
        if i < len(s) - 1:
            W += list(B)
    return tuple(W)


def job(args):
    name, B, seps = args
    best = None; below = 0
    for s in seps:
        W = mk(s, B)
        b = mstar_B(W)
        f = Fraction(b[0], b[1])
        if f < Fraction(2, 3): below += 1
        if best is None or f < best[0]:
            best = (f, W, b[2])
    return name, best, below, len(seps)


def pal(n, rng):
    h = (n + 1) // 2
    out = []
    for half in itertools.product(rng, repeat=h):
        out.append(half + tuple(reversed(half[:n // 2])))
    return out


if __name__ == '__main__':
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    t0 = time.time()
    jobs = []
    for n in range(2, 7):
        jobs.append((f"F1 B=111 n={n} s<=8", (1, 1, 1), list(itertools.product(range(1, 9), repeat=n))))
    allp = list(itertools.product(range(2, 8), repeat=7))
    for k in range(6):
        jobs.append((f"F1 B=111 n=7 s in 2..7 (part {k})", (1, 1, 1), allp[k::6]))
    for n in range(7, 11):
        jobs.append((f"F2 B=111 palindromic n={n} s<=8", (1, 1, 1), pal(n, range(1, 9))))
    for B in [(1,), (1, 1), (1, 1, 1, 1)]:
        for n in range(2, 7):
            jobs.append((f"F3 B={''.join(map(str, B))} n={n} s<=8", B, list(itertools.product(range(1, 9), repeat=n))))
    tot_below = 0; gbest = None
    with Pool(nproc) as pool:
        for name, best, below, cnt in pool.imap(job, jobs):
            tot_below += below
            if gbest is None or best[0] < gbest[0]: gbest = best
            print(f"{name}: words={cnt} nu<2/3: {below}  min={best[0]} (~{float(best[0]):.8f}) W={best[1]} r={best[2]}", flush=True)
    print(f"TOTAL nu<2/3 certificates: {tot_below}; overall min {gbest[0]} (~{float(gbest[0]):.8f}) W={gbest[1]}")
    print(f"elapsed {time.time()-t0:.1f}s")
