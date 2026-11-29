"""R7-T1 Step 2, range R-D (adversarial search: simulated annealing).  Category 4.
Deps: r7_algB.py (same dir; standard library only) and R7_T1_RA_top100.txt (output of R-A).
For Colab: upload r7_algB.py, R7_T1_RA_top100.txt and this file to one folder, then
   python3 R7_T1_RD_anneal.py <nproc> <restarts> <evals_per_restart>
(defaults 10 50 100000); optional 4th argument k0 (default 0) runs restarts k0..k0+restarts-1.
Seeds: restart k uses random.Random(20261128 + k).
Words: length 1..40, letters 1..1000.  Objective: exact m*(W) (algorithm B), compared as float
for the Metropolis step only; every reported value is the exact Fraction from algorithm B and the
best words are re-verified by the independent checker r7_cert.v_direct in the parent if available.
Moves: change one letter (log-uniform in [1,1000], or +-1); insert a letter; delete a letter;
splice a subword of an R-A top-100 word; reverse a segment.
Starts: restarts k=0..14 start from the five T6 record words (cyclically), the rest from random words.
"""
import sys, time, math, random
from fractions import Fraction
from multiprocessing import Pool
sys.path.insert(0, '.')
from r7_algB import mstar_B, continuants

LMAX, AMAX = 40, 1000
T6 = [(5, 1, 5), (3, 1, 3), (5, 1, 1, 1, 5), (2, 5, 1, 1, 1, 5, 1, 2, 1),
      (2, 5, 1, 2, 2, 1, 5, 1, 1, 1, 5, 1, 2, 3, 12, 1)]
TOP = [tuple(int(x) for x in line.split()[1].split(',')) for line in open('R7_T1_RA_top100.txt')]
REC = Fraction(891, 1270)


def letter(rng):
    return min(AMAX, int(math.exp(rng.uniform(0, math.log(AMAX + 1)))))


def rand_word(rng):
    return tuple(letter(rng) for _ in range(rng.randint(3, LMAX)))


def move(W, rng):
    W = list(W)
    k = rng.random()
    if k < 0.35 and W:                       # change a letter
        i = rng.randrange(len(W))
        if rng.random() < 0.5:
            W[i] = letter(rng)
        else:
            W[i] = max(1, min(AMAX, W[i] + rng.choice((-1, 1))))
    elif k < 0.55 and len(W) < LMAX:         # insert
        W.insert(rng.randint(0, len(W)), letter(rng) if rng.random() < 0.5 else rng.randint(1, 6))
    elif k < 0.70 and len(W) > 1:            # delete
        del W[rng.randrange(len(W))]
    elif k < 0.85:                           # splice a subword of a top-100 word
        src = rng.choice(TOP)
        a = rng.randrange(len(src)); b = rng.randint(a + 1, len(src))
        sub = list(src[a:b])
        i = rng.randint(0, len(W)); j = rng.randint(i, min(len(W), i + len(sub)))
        W = W[:i] + sub + W[j:]
        W = W[:LMAX]
    elif len(W) >= 2:                        # reverse a segment
        a = rng.randrange(len(W)); b = rng.randint(a + 1, len(W))
        W[a:b] = W[a:b][::-1]
    return tuple(W) if W else (rng.randint(1, 6),)


def evaluate(W, cache):
    if W in cache:
        return cache[W]
    if continuants(W)[0] < 2:
        val = (Fraction(1), None)
    else:
        b = mstar_B(W)
        val = (Fraction(b[0], b[1]), b[2])
    if len(cache) > 200000:
        cache.clear()
    cache[W] = val
    return val


def run(args):
    k, nevals = args
    rng = random.Random(20261128 + k)
    cache = {}
    cur = T6[k % 5] if k < 15 else rand_word(rng)
    fcur, _ = evaluate(cur, cache)
    best = (fcur, cur, evaluate(cur, cache)[1])
    low = {}                      # words with nu < 891/1270
    by_l = {}                     # min nu by length
    by_amax = {}                  # min nu by max-letter bucket
    T0, T1 = 0.02, 2e-5
    t0 = time.time()
    for step in range(nevals):
        T = T0 * (T1 / T0) ** (step / max(1, nevals - 1))
        W = move(cur, rng)
        f, r = evaluate(W, cache)
        l = len(W); bk = int(math.log10(max(W)))
        if l not in by_l or f < by_l[l][0]: by_l[l] = (f, W, r)
        if bk not in by_amax or f < by_amax[bk][0]: by_amax[bk] = (f, W, r)
        if f < REC and W not in low and len(low) < 2000:
            low[W] = (f, r)
        if f <= fcur or rng.random() < math.exp(-float(f - fcur) / T):
            cur, fcur = W, f
        if f < best[0]:
            best = (f, W, r)
    return k, best, low, by_l, by_amax, time.time() - t0


if __name__ == '__main__':
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    nrest = int(sys.argv[2]) if len(sys.argv) > 2 else 50
    nev = int(sys.argv[3]) if len(sys.argv) > 3 else 100000
    k0 = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    t0 = time.time()
    allbest = []; low = {}; by_l = {}; by_amax = {}
    with Pool(nproc) as pool:
        for k, best, lw, bl, ba, dt in pool.imap_unordered(run, [(k, nev) for k in range(k0, k0 + nrest)]):
            allbest.append((best[0], k, best[1], best[2]))
            print(f"restart {k:3d}: best nu={best[0]} (~{float(best[0]):.7f}) len={len(best[1])} W={best[1]} r={best[2]} ({dt:.0f}s)", flush=True)
            low.update(lw)
            for d, s in ((by_l, bl), (by_amax, ba)):
                for key, v in s.items():
                    if key not in d or v[0] < d[key][0]: d[key] = v
    allbest.sort()
    print(f"=== R-D summary: {nrest} restarts (k={k0}..{k0+nrest-1}) x {nev} evaluations ===")
    g = allbest[0]
    print(f"global best: nu={g[0]} (~{float(g[0]):.8f}) restart={g[1]} W={g[2]} r={g[3]} K={continuants(g[2])[0]}")
    print(f"restarts reaching nu<2/3: {sum(1 for x in allbest if x[0] < Fraction(2, 3))}")
    print(f"distinct words with nu<891/1270 seen: {len(low)}; with nu<2/3: {sum(1 for v in low.values() if v[0] < Fraction(2, 3))}")
    try:
        from r7_cert import v_direct
        chk = v_direct(g[2], g[3]) if g[3] else None
        print(f"independent r7_cert.v_direct(best W, r) = {chk}  (equal: {chk == g[0]})")
    except ImportError:
        print("r7_cert.py not present; independent check skipped")
    print("min nu by length l (over all evaluated words):")
    for key in sorted(by_l):
        f, W, r = by_l[key]; print(f"   l={key:2d}: {f} (~{float(f):.7f}) W={W} r={r}")
    print("min nu by floor(log10 max letter):")
    for key in sorted(by_amax):
        f, W, r = by_amax[key]; print(f"   bucket {key}: {f} (~{float(f):.7f}) W={W} r={r}")
    print("20 smallest distinct low words:")
    for W, (f, r) in sorted(low.items(), key=lambda x: x[1][0])[:20]:
        print(f"   {f} (~{float(f):.8f}) len={len(W)} W={W} r={r}")
    print(f"elapsed {time.time()-t0:.1f}s")
