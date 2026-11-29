"""R7-T1 Step 2, range R-D, corrected run.  Category 4.
Fixes versus R7_T1_RD_anneal.py (kept unchanged together with its output):
  * the budget counts actual algorithm-B calls (cache hits and K<2 words are not counted);
  * every distinct evaluated word with K<=2*10^6 is also computed by algorithm A (value + witness);
  * evaluations with nu<891/1270 are counted without a cap; the 200 smallest distinct are kept
    (the full list is not stored; it is reproducible from the seeds);
  * each finished restart is appended to a .jsonl checkpoint, so an interrupted run resumes.
Deps (same dir): r7_algA.py, r7_algB.py, r7_cert.py, R7_T1_RD_anneal.py (moves, letters, T6 starts),
R7_T1_RA_top100.txt; numpy.
Usage: python3 R7_T1_RD2_anneal.py <nproc> <restarts> <B_calls_per_restart> <k0> <checkpoint.jsonl>
Seeds: random.Random(20261128 + 10**6 + k).  Starts: k<15 T6 words (cyclic); 15<=k<100 random;
k>=100 the smallest-nu words found earlier in this round (RECORDS, cyclic).
"""
import sys, time, math, random, json, heapq, os
from fractions import Fraction
from multiprocessing import Pool
sys.path.insert(0, '.')
from r7_algA import mstar_A
from r7_algB import mstar_B, continuants
from r7_cert import v_direct
from R7_T1_RD_anneal import move, rand_word, T6, REC, LMAX, AMAX

THR = Fraction(2, 3)
RECORDS = [(1, 1, 1, 1, 4, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 1),
           (1,) * 8 + (4, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 4) + (1,) * 8,
           (2, 1, 1, 1, 4, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 2),
           (1, 2, 2, 4, 1, 1, 1, 7, 6, 7, 1, 1, 1, 4, 2, 2, 1),
           (5, 1, 1, 1, 3, 1, 1, 1, 5)]


def upd(d, k, v):
    if k not in d or v[0] < d[k][0]:
        d[k] = v


def run(args):
    k, budget = args
    t0 = time.time()
    rng = random.Random(20261128 + 10**6 + k)
    cur = T6[k % 5] if k < 15 else (rand_word(rng) if k < 100 else RECORDS[k % 5])
    cache = {}; small = {}; low = {}
    by_l = {}; by_amax = {}
    st = dict(calls=0, props=0, nlow=0, nthr=0)
    best = [None]

    def ev(W):
        if W in cache:
            return cache[W]
        K = continuants(W)[0]
        if K < 2:
            return Fraction(1)
        st['calls'] += 1
        b = mstar_B(W); f = Fraction(b[0], b[1]); v = (f, W, b[2])
        if K <= 2 * 10**6:
            small[W] = b[:3]
        upd(by_l, len(W), v); upd(by_amax, int(math.log10(max(W))), v)
        if best[0] is None or f < best[0][0]:
            best[0] = v
        st['nthr'] += f < THR
        if f < REC:
            st['nlow'] += 1
            low[W] = v
            if len(low) > 2000:
                keep = heapq.nsmallest(200, low.values())
                low.clear(); low.update((x[1], x) for x in keep)
        if len(cache) > 50000:
            cache.clear()
        cache[W] = f
        return f

    fcur = ev(cur)
    T0, T1 = 0.02, 2e-5
    while st['calls'] < budget and st['props'] < 20 * budget:
        st['props'] += 1
        T = T0 * (T1 / T0) ** (st['calls'] / budget)
        W = move(cur, rng)
        f = ev(W)
        if f <= fcur or rng.random() < math.exp(-float(f - fcur) / T):
            cur, fcur = W, f
    bad = [W for W, b in small.items() if tuple(mstar_A(W)[:3]) != tuple(b)]
    enc = lambda v: [str(v[0]), list(v[1]), v[2]]
    return dict(k=k, budget=budget, st=st, nsmall=len(small), bad=bad, best=enc(best[0]),
                by_l={str(a): enc(v) for a, v in by_l.items()},
                by_amax={str(a): enc(v) for a, v in by_amax.items()},
                low=[enc(v) for v in heapq.nsmallest(200, low.values())], sec=round(time.time() - t0))


if __name__ == '__main__':
    nproc, nrest, budget, k0 = map(int, sys.argv[1:5])
    ck = sys.argv[5]
    t0 = time.time()
    res = {}
    if os.path.exists(ck):
        for line in open(ck):
            try:
                o = json.loads(line)
            except ValueError:          # truncated last line of an interrupted run
                continue
            if o['budget'] == budget and k0 <= o['k'] < k0 + nrest:
                res[o['k']] = o
    todo = [(k, budget) for k in range(k0, k0 + nrest) if k not in res]
    print(f"restarts k={k0}..{k0+nrest-1}, budget={budget} B calls each; from checkpoint: {len(res)}; to run: {len(todo)}", flush=True)
    with Pool(nproc) as pool, open(ck, 'a') as fh:
        for o in pool.imap_unordered(run, todo):
            o = json.loads(json.dumps(o)); res[o['k']] = o
            fh.write('\n' + json.dumps(o) + '\n'); fh.flush()
    dec = lambda e: (Fraction(e[0]), tuple(e[1]), e[2])
    by_l = {}; by_amax = {}; low = {}
    for k in sorted(res):
        o = res[k]; b = dec(o['best'])
        print(f"restart {k:3d}: best={b[0]} (~{float(b[0]):.8f}) len={len(b[1])} calls={o['st']['calls']} proposals={o['st']['props']} A-checked={o['nsmall']} ({o['sec']}s)")
        for s, d in ((o['by_l'], by_l), (o['by_amax'], by_amax)):
            for a, v in s.items():
                upd(d, int(a), dec(v))
        low.update((dec(v)[1], dec(v)) for v in o['low'])
    R = list(res.values()); g = min(dec(o['best']) for o in R)
    print("=== SUMMARY ===")
    print(f"complete: {len(res)}/{nrest} restarts; min B calls in a restart={min(o['st']['calls'] for o in R)}; total B calls={sum(o['st']['calls'] for o in R)}")
    print(f"words K<=2e6 checked by A (per-restart distinct, summed)={sum(o['nsmall'] for o in R)}; A/B mismatches={sum(len(o['bad']) for o in R)}")
    print(f"B calls with nu<891/1270: {sum(o['st']['nlow'] for o in R)} (uncapped call count, not distinct words)")
    print(f"B calls with nu<2/3: {sum(o['st']['nthr'] for o in R)}")
    vd = v_direct(g[1], g[2])
    print(f"global best: {g[0]} (~{float(g[0]):.10f}) W={g[1]} r={g[2]} K={continuants(g[1])[0]}; v_direct equal: {vd == g[0]}")
    for name, d in (("length l", by_l), ("floor(log10 max letter)", by_amax)):
        print(f"min nu by {name}:")
        for a in sorted(d):
            print(f"   {a}: {d[a][0]} (~{float(d[a][0]):.8f}) W={d[a][1]} r={d[a][2]}")
    print("10 smallest distinct words:")
    for v in sorted(low.values())[:10]:
        print(f"   {v[0]} (~{float(v[0]):.10f}) W={v[1]} r={v[2]}")
    print(f"DONE elapsed {time.time()-t0:.1f}s")
