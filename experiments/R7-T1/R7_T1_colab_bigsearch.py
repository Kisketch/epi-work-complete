"""R7-T1 large adversarial search: ONE self-contained file (standard library + numpy).  Category 4.
Beyond the R7-T1 spec (all spec ranges were run locally at full scale).
Searches for (W, r) with v(r) < 2/3; |W|<=40, letters 1..1000.  Definitions: PLAN_GRAPH.md S.1.
Run:        python3 R7_T1_colab_bigsearch.py
Self-test:  python3 R7_T1_colab_bigsearch.py --selftest      (run first; must end with SELFTEST PASS)
Options:    --nproc N (default: all cores)  --restarts 250  --budget 200000  --out R7_T1_colab_bigsearch
Seeds:      restart k uses random.Random(77001 + k); k%2==0 random start, k%2==1 record start.
Budget:     counts actual exact m* computations, default 250 x 200000 = 50000000.
Checkpoint: <out>.jsonl, one line per finished restart; rerun the SAME command to resume.
Output:     <out>.out (rewritten at the end) and <out>_certs.jsonl (appended at once, fsync).
Runtime:    ~1.66 ms per m* computation per process on the local machine (R7_T1_summary_check.out):
            ~11.5 h with 2 processes, ~2.9 h with 8; Colab CPU speed not measured.
Counterexample: a line starting with "COUNTEREXAMPLE " (stdout, <out>.out) and the same data in
            <out>_certs.jsonl.  It must still be re-verified locally before T1 is called REFUTED.
Completion: the last line of <out>.out is "COMPLETE 250/250 ..."; anything else is incomplete.
"""
import argparse, heapq, json, math, os, random, sys, time
from fractions import Fraction
from math import gcd
from multiprocessing import Pool
import numpy as np

LMAX, AMAX, A_MAX_K = 40, 1000, 2 * 10**6
REC = Fraction(255, 367)        # smallest nu known before this run
TOP = [tuple(map(int, s.split(','))) for s in """
2,5,1,1,1,5,2 6,1,1,1,5,2,6 6,2,5,1,1,1,6 5,2,5,1,1,1,6 6,1,1,1,5,2,5 4,2,5,1,1,1,6 6,1,1,1,5,2,4
3,2,5,1,1,1,6 6,1,1,1,5,2,3 1,1,5,1,1,1,6 1,5,1,1,1,5,2 2,2,5,1,1,1,6 2,5,1,1,1,5,1 2,5,1,1,1,6
6,1,1,1,5,1,1 6,1,1,1,5,2 6,1,1,1,5,2,2 1,2,5,1,1,1,6 1,5,1,1,1,5,3 2,5,1,1,1,5,3 3,5,1,1,1,5,1
3,5,1,1,1,5,2 3,5,1,1,1,5,3 3,5,1,1,1,6 3,5,1,1,1,6,5 3,5,1,1,1,6,6 5,6,1,1,1,5,3 6,1,1,1,5,2,1
6,1,1,1,5,3 6,6,1,1,1,5,3 6,1,1,1,5,3,6 6,3,5,1,1,1,6 5,3,5,1,1,1,6 6,1,1,1,5,3,5 4,3,5,1,1,1,6
6,1,1,1,5,3,4 3,3,5,1,1,1,6 6,1,1,1,5,3,3 2,3,5,1,1,1,6 6,1,1,1,5,3,2 3,5,1,1,1,6,4 4,6,1,1,1,5,3
1,3,5,1,1,1,6 1,5,1,1,1,5,4 2,5,1,1,1,5,4 3,5,1,1,1,5,4 3,6,1,1,1,5,4 4,5,1,1,1,5,1 4,5,1,1,1,5,2
4,5,1,1,1,5,3 4,5,1,1,1,5,4 4,5,1,1,1,6 4,5,1,1,1,6,3 4,5,1,1,1,6,4 4,5,1,1,1,6,5 4,5,1,1,1,6,6
4,6,1,1,1,5,4 5,6,1,1,1,5,4 6,1,1,1,5,3,1 6,1,1,1,5,4 6,6,1,1,1,5,4 6,1,1,1,5,4,6 6,4,5,1,1,1,6
5,4,5,1,1,1,6 6,1,1,1,5,4,5 4,4,5,1,1,1,6 6,1,1,1,5,4,4 3,4,5,1,1,1,6 6,1,1,1,5,4,3 2,4,5,1,1,1,6
6,1,1,1,5,4,2 1,4,5,1,1,1,6 1,5,1,1,1,5,5 2,5,1,1,1,5,5 3,5,1,1,1,5,5 3,6,1,1,1,5,5 4,5,1,1,1,5,5
4,6,1,1,1,5,5 5,5,1,1,1,5,1 5,5,1,1,1,5,2 5,5,1,1,1,5,3 5,5,1,1,1,5,4 5,5,1,1,1,5,5 5,5,1,1,1,6
5,5,1,1,1,6,3 5,5,1,1,1,6,4 5,5,1,1,1,6,5 5,5,1,1,1,6,6 5,6,1,1,1,5,5 6,1,1,1,5,4,1 6,1,1,1,5,5
6,6,1,1,1,5,5 6,1,1,1,5,5,6 6,5,5,1,1,1,6 5,5,5,1,1,1,6 6,1,1,1,5,5,5 4,5,5,1,1,1,6 6,1,1,1,5,5,4
3,5,5,1,1,1,6 6,1,1,1,5,5,3
""".split()]
RECORDS = [(1, 1, 1, 1, 4, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 1),
           (1,) * 8 + (4, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 4) + (1,) * 8,
           (2, 1, 1, 1, 4, 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 2),
           (1, 2, 2, 4, 1, 1, 1, 7, 6, 7, 1, 1, 1, 4, 2, 2, 1),
           (5, 1, 1, 1, 3, 1, 1, 1, 5), (5, 1, 1, 1, 5, 1, 1, 1, 5, 1, 1, 1, 5)]


def cont(W):
    l = len(W); P = [1]; pm = 0
    for w in W:
        P.append(w * P[-1] + pm); pm = P[-2]
    S = [0] * (l + 2); S[l] = 1
    for j in range(l - 1, -1, -1):
        S[j] = W[j] * S[j + 1] + S[j + 2]
    return P[l], P[:l], S[1:l + 1]          # K, (c_i), (c'_i)


def vpair(K, c, D, r):
    bn, bd = 0, 1
    for ci, Di in zip(c, D):
        x = ci * r % K
        x = min(x, K - x)
        if x * bd > bn * Di:
            bn, bd = x, Di
    return bn, bd


def mstar_B(W):
    """Exact branch and bound (K>=2): returns (num, den, smallest witness r)."""
    K, c, cp = cont(W)
    l = len(W); D = [a * b for a, b in zip(c, cp)]; half = K // 2
    bn, bd = vpair(K, c, D, 1); wit = 1
    stack = [(0, 1, half)]
    while stack:
        i, lo, hi = stack.pop()
        if i == l:
            for r in range(lo, hi + 1):
                n, d = vpair(K, c, D, r)
                if n * bd < bn * d or (n * bd == bn * d and r < wit):
                    bn, bd, wit = n, d, r
            continue
        ci = c[i]; H = min(bn * D[i] // bd, half)
        for s in range((ci * hi + H) // K, -((H - ci * lo) // K) - 1, -1):
            nlo = max(lo, -((H - K * s) // ci)); nhi = min(hi, (K * s + H) // ci)
            if nlo <= nhi:
                stack.append((i + 1, nlo, nhi))
    g = gcd(bn, bd)
    return bn // g, bd // g, wit


def mstar_A(W):
    """Brute force over r=1..K//2 (v(r)=v(K-r)), exact int64, K<=2*10^6."""
    a, b = 1, 0
    for w in W:
        a, b = w * a + b, a
    K = a
    assert 2 <= K <= A_MAX_K
    r = np.arange(1, K // 2 + 1, dtype=np.int64)
    num = np.zeros(r.size, dtype=np.int64); den = np.ones(r.size, dtype=np.int64)
    for i in range(len(W)):
        cc = []
        for seg in (W[:i], W[i + 1:]):
            a, b = 1, 0
            for w in seg:
                a, b = w * a + b, a
            cc.append(a)
        x = cc[0] * r % K; x = np.minimum(x, K - x); Di = cc[0] * cc[1]
        m = x * den > num * Di
        num[m] = x[m]; den[m] = Di
    k = int(np.argmin(num / den))
    while True:                              # exact certification of the float argmin
        bt = np.nonzero(num * int(den[k]) < int(num[k]) * den)[0]
        if bt.size == 0:
            break
        k = int(bt[0])
    n0, d0 = int(num[k]), int(den[k])
    wit = int(r[np.nonzero(num * d0 == n0 * den)[0][0]])
    g = gcd(n0, d0)
    return n0 // g, d0 // g, wit


def v_literal(W, r):
    """Literal S.1 definition with Fractions (shares no code with A/B)."""
    def KK(s):
        x, y = 0, 1                          # K(len -1)=0, K(())=1
        for w in s:
            x, y = y, w * y + x
        return y
    K = KK(W)
    return max(Fraction(min((KK(W[:i]) * r) % K, (-KK(W[:i]) * r) % K), KK(W[:i]) * KK(W[i + 1:]))
               for i in range(len(W)))


def letter(rng):
    return min(AMAX, int(math.exp(rng.uniform(0, math.log(AMAX + 1)))))


def move(W, rng):
    W = list(W); k = rng.random()
    if k < 0.35:
        i = rng.randrange(len(W))
        W[i] = letter(rng) if rng.random() < 0.5 else max(1, min(AMAX, W[i] + rng.choice((-1, 1))))
    elif k < 0.55 and len(W) < LMAX:
        W.insert(rng.randint(0, len(W)), letter(rng) if rng.random() < 0.5 else rng.randint(1, 8))
    elif k < 0.70 and len(W) > 1:
        del W[rng.randrange(len(W))]
    elif k < 0.85:
        src = rng.choice(TOP + RECORDS); a = rng.randrange(len(src)); sub = list(src[a:rng.randint(a + 1, len(src))])
        i = rng.randint(0, len(W)); j = rng.randint(i, min(len(W), i + len(sub)))
        W = (W[:i] + sub + W[j:])[:LMAX]
    elif len(W) >= 2:
        a = rng.randrange(len(W)); b = rng.randint(a + 1, len(W)); W[a:b] = W[a:b][::-1]
    return tuple(W)


def enc(v):
    return [str(v[0]), list(v[1]), str(v[2])]


def dec(e):
    return Fraction(e[0]), tuple(e[1]), int(e[2])


def run(task):
    k, budget, thr, certfile = task
    t0 = time.time(); rng = random.Random(77001 + k)
    cur = RECORDS[(k // 2) % len(RECORDS)] if k % 2 else tuple(letter(rng) for _ in range(rng.randint(3, LMAX)))
    cache, small, low, by_l, certs = {}, {}, {}, {}, []
    calls = props = nlow = nthr = 0; best = None

    def ev(W):
        nonlocal calls, nlow, nthr, best
        if W in cache:
            return cache[W]
        K = cont(W)[0]
        if K < 2:
            return Fraction(1)
        calls += 1
        n, d, r = mstar_B(W); f = Fraction(n, d); v = (f, W, r)
        if K <= A_MAX_K:
            small[W] = (n, d, r)
        if best is None or v < best:
            best = v
        if len(W) not in by_l or v < by_l[len(W)]:
            by_l[len(W)] = v
        if f < thr:
            nthr += 1
            if len(certs) < 20:
                ce = dict(W=list(W), r=str(r), v=str(f), v_literal=str(v_literal(W, r)), k=k)
                certs.append(ce)
                with open(certfile, 'a') as fh:
                    fh.write(json.dumps(ce) + '\n'); fh.flush(); os.fsync(fh.fileno())
                print('COUNTEREXAMPLE ' + json.dumps(ce), flush=True)
        if f < REC:
            nlow += 1; low[W] = v
            if len(low) > 1000:
                keep = heapq.nsmallest(50, low.values()); low.clear(); low.update((x[1], x) for x in keep)
        if len(cache) > 50000:
            cache.clear()
        cache[W] = f
        return f

    fc = ev(cur)
    while calls < budget and props < 20 * budget:
        props += 1
        T = 0.02 * (1e-3) ** (calls / budget)
        W = move(cur, rng); f = ev(W)
        if f <= fc or rng.random() < math.exp(-float(f - fc) / T):
            cur, fc = W, f
    bad = [list(W) for W, b in small.items() if mstar_A(W) != b]
    return dict(k=k, budget=budget, thr=str(thr), calls=calls, props=props, nsmall=len(small), bad=bad,
                nlow=nlow, nthr=nthr, certs=certs, best=enc(best), by_l={str(a): enc(v) for a, v in by_l.items()},
                low=[enc(v) for v in heapq.nsmallest(50, low.values())], sec=round(time.time() - t0, 1))


def campaign(nproc, restarts, budget, out, thr=Fraction(2, 3)):
    ck, certfile = out + '.jsonl', out + '_certs.jsonl'
    res = {}; t0 = time.time()
    if os.path.exists(ck):
        for line in open(ck):
            try:
                o = json.loads(line)
            except ValueError:               # line cut by an interruption
                continue
            if o['budget'] == budget and o['thr'] == str(thr) and o['k'] < restarts:
                res[o['k']] = o
    todo = [(k, budget, thr, certfile) for k in range(restarts) if k not in res]
    print(f"resumed={len(res)} to_run={len(todo)} nproc={nproc}", flush=True)
    with Pool(nproc) as pool, open(ck, 'a') as fh:
        for o in pool.imap_unordered(run, todo):
            res[o['k']] = o
            fh.write('\n' + json.dumps(o) + '\n'); fh.flush(); os.fsync(fh.fileno())
            print(f"restart {o['k']} done ({len(res)}/{restarts}) best={o['best'][0]} calls={o['calls']} "
                  f"A-checked={o['nsmall']} bad={len(o['bad'])} below_thr={o['nthr']} {o['sec']}s", flush=True)
    R = [res[k] for k in sorted(res)]; L = []
    g = min(dec(o['best']) for o in R); by_l = {}; low = {}
    for o in R:
        for a, e in o['by_l'].items():
            v = dec(e); a = int(a)
            if a not in by_l or v < by_l[a]:
                by_l[a] = v
        low.update((dec(e)[1], dec(e)) for e in o['low'])
        for ce in o['certs']:
            L.append('COUNTEREXAMPLE ' + json.dumps(ce))
    L.append(f"threshold={thr} restarts={len(R)} budget={budget} min_calls={min(o['calls'] for o in R)} total_calls={sum(o['calls'] for o in R)}")
    L.append(f"A_checked(K<=2e6, per-restart distinct, summed)={sum(o['nsmall'] for o in R)} AB_mismatches={sum(len(o['bad']) for o in R)}")
    L.append(f"calls_below_threshold={sum(o['nthr'] for o in R)} calls_below_255/367={sum(o['nlow'] for o in R)}")
    L.append(f"best={g[0]} ({float(g[0]):.12f}) W={g[1]} r={g[2]} v_literal_equal={v_literal(g[1], g[2]) == g[0]}")
    L += [f"  l={a}: {by_l[a][0]} ({float(by_l[a][0]):.10f}) W={by_l[a][1]} r={by_l[a][2]}" for a in sorted(by_l)]
    L.append("smallest words below 255/367:")
    L += [f"  {v[0]} ({float(v[0]):.12f}) W={v[1]} r={v[2]}" for v in sorted(low.values())[:30]]
    ok = len(res) == restarts and all(o['calls'] >= budget for o in R) and not any(o['bad'] for o in R)
    L.append(f"{'COMPLETE' if ok else 'INCOMPLETE_OR_INVALID'} {len(res)}/{restarts} restarts; this session {time.time()-t0:.1f}s")
    open(out + '.out', 'w').write('\n'.join(L) + '\n')
    print('\n'.join(L), flush=True)
    return ok, res


def selftest(out):
    cal = [((5, 1, 5), '5/6'), ((3, 1, 3), '3/4'), ((5, 1, 1, 1, 5), '12/17'), ((2, 5, 1, 1, 1, 5, 1, 2, 1), '26/37'),
           ((2, 5, 1, 2, 2, 1, 5, 1, 1, 1, 5, 1, 2, 3, 12, 1), '891/1270'), (RECORDS[0], '255/367'),
           ((1, 1), '1'), ((2,), '1'), ((1, 1, 1), '1'), ((2, 3), '1')]
    ok = True
    for W, e in cal:
        b = mstar_B(W); f = Fraction(b[0], b[1])
        c = f == Fraction(e) == v_literal(W, b[2]) and (cont(W)[0] > A_MAX_K or mstar_A(W) == b)
        ok &= c; print(W, f, 'expected', e, 'OK' if c else 'FAIL')
    rng = random.Random(1); n = 0
    while n < 300:
        W = tuple(rng.randint(1, 12) for _ in range(rng.randint(1, 6)))
        if 2 <= cont(W)[0] <= 200000:
            n += 1; b = mstar_B(W); ok &= mstar_A(W) == b and v_literal(W, b[2]) == Fraction(b[0], b[1])
    print('random A/B/literal comparisons:', n, 'all ok so far:', ok)
    st = out + '_selftest'
    for s in ('.jsonl', '_certs.jsonl', '.out'):
        if os.path.exists(st + s):
            os.remove(st + s)
    c1, r1 = campaign(2, 2, 300, st, Fraction(3, 4))       # raised threshold: certificate path must fire
    certs = [json.loads(x) for x in open(st + '_certs.jsonl')]
    ok &= c1 and len(certs) > 0 and all(v_literal(tuple(x['W']), int(x['r'])) == Fraction(x['v']) < Fraction(3, 4) for x in certs)
    with open(st + '.jsonl', 'a') as fh:
        fh.write('{"k": 2, "trunc')                        # simulated cut line
    c2, r2 = campaign(2, 3, 300, st, Fraction(3, 4))       # must resume 2 and run only k=2
    ok &= c2 and all(r1[k] == r2[k] for k in r1) and len(r2) == 3
    c3, r3 = campaign(2, 3, 300, st, Fraction(3, 4))       # the line after the cut must be readable
    ok &= c3 and r3 == r2
    print('NOTE: COUNTEREXAMPLE lines above come from the test threshold 3/4, not from T1.')
    print('SELFTEST PASS' if ok else 'SELFTEST FAIL')
    return ok


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--selftest', action='store_true')
    ap.add_argument('--nproc', type=int, default=os.cpu_count() or 1)
    ap.add_argument('--restarts', type=int, default=250)
    ap.add_argument('--budget', type=int, default=200000)
    ap.add_argument('--out', default='R7_T1_colab_bigsearch')
    a = ap.parse_args()
    if a.selftest:
        sys.exit(0 if selftest(a.out) else 1)
    sys.exit(0 if campaign(a.nproc, a.restarts, a.budget, a.out)[0] else 1)
