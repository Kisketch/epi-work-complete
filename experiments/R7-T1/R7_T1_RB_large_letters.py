"""R7-T1 Step 2, range R-B (large letters) + T7 signal.  Category 4.
Deps: r7_algA.py, r7_algB.py (same dir), numpy.
 (i)  W=(U,M,V), U,V over all words letters<=5, len<=3 (incl. empty), M in {6,10,20,50,100,1e3,1e4}
 (ii) W=(U,M,V,M',X), U,V,X over letters<=3, len<=2 (incl. empty), M,M' in {10,100,1000}
A is run (and must equal B) on every word with K<=2*10^6.
T7 signal per (U,V): Delta_M=|nu(U,M,V)-min(nu(U),nu(V))|; flag if Delta_1e4>0.01 and Delta_1e4>=Delta_1e3/2.
Usage: python3 R7_T1_RB_large_letters.py [nproc]
"""
import sys, time, itertools
from fractions import Fraction
from multiprocessing import Pool
sys.path.insert(0, '.')
from r7_algA import mstar_A
from r7_algB import mstar_B, continuants

MS1 = [6, 10, 20, 50, 100, 1000, 10000]
MS2 = [10, 100, 1000]
THR = Fraction(2, 3)
REC = Fraction(891, 1270)


def words(amax, lmax):
    return [()] + [w for l in range(1, lmax + 1) for w in itertools.product(range(1, amax + 1), repeat=l)]


def nu(W):
    b = mstar_B(W)
    if b is None:
        return Fraction(1), None, None
    return min(Fraction(1), Fraction(b[0], b[1])), b, continuants(W)[0]


def evalw(W):
    f, b, K = nu(W)
    abfail = None
    usedA = False
    if b is not None and K <= 2 * 10**6:
        a = mstar_A(W)
        usedA = True
        if a[:3] != b[:3]:
            abfail = (W, a, b)
    return f, b, K, usedA, abfail


def job1(U):
    res = []
    for V in words(5, 3):
        row = {}
        for M in MS1:
            W = U + (M,) + V
            row[M] = evalw(W)
        res.append((U, V, row))
    return res


def job2(UV):
    U, V = UV
    res = []
    for X in words(3, 2):
        for M in MS2:
            for M2 in MS2:
                W = U + (M,) + V + (M2,) + X
                res.append((W, evalw(W)))
    return res


if __name__ == '__main__':
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    t0 = time.time()
    base = {W: nu(W)[0] for W in words(5, 3)}
    nA = nAB = 0
    abf = []
    below_thr, below_rec = [], []
    flags = []
    best = (Fraction(2), None, None)
    bestM = {M: (Fraction(2), None) for M in MS1}
    lowered = {M: 0 for M in MS1}     # nu(U,M,V) < min(nu U, nu V)
    maxDelta = {M: (Fraction(0), None) for M in MS1}
    nwords1 = 0
    with Pool(nproc) as pool:
        for res in pool.imap_unordered(job1, words(5, 3), chunksize=1):
            for U, V, row in res:
                mn = min(base[U], base[V])
                for M, (f, b, K, usedA, ab) in row.items():
                    nwords1 += 1
                    nA += usedA
                    if ab: abf.append(ab)
                    W = U + (M,) + V
                    if f < THR: below_thr.append((W, b))
                    if f < REC: below_rec.append((W, b))
                    if f < best[0]: best = (f, W, b)
                    if f < bestM[M][0]: bestM[M] = (f, W)
                    if f < mn: lowered[M] += 1
                    dl = abs(f - mn)
                    if dl > maxDelta[M][0]: maxDelta[M] = (dl, (U, V, f, mn))
                d4 = abs(row[10000][0] - mn); d3 = abs(row[1000][0] - mn)
                if d4 > Fraction(1, 100) and d4 >= d3 / 2:
                    flags.append((U, V, row[1000][0], row[10000][0], mn))
        print("=== R-B(i): (U,M,V), U,V letters<=5 len<=3 (156 words each incl. empty) ===")
        print(f"  words evaluated: {nwords1}; of which K<=2e6 also by A: {nA}; A/B mismatches: {len(abf)} {abf[:3]}")
        print(f"  nu<2/3: {len(below_thr)} {below_thr[:5]};  nu<891/1270: {len(below_rec)} {below_rec[:5]}")
        print(f"  overall min: {best[0]} (~{float(best[0]):.6f}) W={best[1]} r={best[2][2] if best[2] else None}")
        for M in MS1:
            f, W = bestM[M]
            dl, info = maxDelta[M]
            print(f"  M={M:6d}: min nu={f} (~{float(f):.6f}) at W={W};  #(U,V) with nu(U,M,V)<min(nu U,nu V): {lowered[M]};  "
                  f"max Delta={float(dl):.6f} at (U,V)={info[:2] if info else None} nu={info[2] if info else None} min={info[3] if info else None}")
        print(f"  T7 flags (Delta_1e4>0.01 and Delta_1e4>=Delta_1e3/2): {len(flags)}")
        for fl in flags[:30]:
            U, V, a3, a4, mn = fl
            print(f"     U={U} V={V} nu(M=1e3)={a3} (~{float(a3):.5f}) nu(M=1e4)={a4} (~{float(a4):.5f}) min(nuU,nuV)={mn}")
        # R-B(ii)
        nA2 = 0; abf2 = []; best2 = (Fraction(2), None, None); bt2 = []; br2 = []; n2 = 0
        UV = [(U, V) for U in words(3, 2) for V in words(3, 2)]
        for res in pool.imap_unordered(job2, UV, chunksize=1):
            for W, (f, b, K, usedA, ab) in res:
                n2 += 1; nA2 += usedA
                if ab: abf2.append(ab)
                if f < THR: bt2.append((W, b))
                if f < REC: br2.append((W, b))
                if f < best2[0]: best2 = (f, W, b)
        print("=== R-B(ii): (U,M,V,M',X), U,V,X letters<=3 len<=2 (13 words each incl. empty), M,M' in {10,100,1000} ===")
        print(f"  words evaluated: {n2}; of which K<=2e6 also by A: {nA2}; A/B mismatches: {len(abf2)}")
        print(f"  nu<2/3: {len(bt2)};  nu<891/1270: {len(br2)}")
        print(f"  overall min: {best2[0]} (~{float(best2[0]):.6f}) W={best2[1]} r={best2[2][2] if best2[2] else None}")
    print(f"elapsed {time.time()-t0:.1f}s")
