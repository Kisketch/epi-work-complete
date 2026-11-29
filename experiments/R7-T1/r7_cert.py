"""Independent direct checker following PLAN_GRAPH.md S.1 literally.

Self-contained (standard library only); shares no code with r7_algA / r7_algB.
  K() = 1, K(w1) = w1, K(w1..wm) = wm K(w1..w_{m-1}) + K(w1..w_{m-2}), K(len -1) = 0.
  v(r) = max_{1<=i<=l} d_K(c_i r) / (c_i c'_i),   d_K(x) = min_s |x - sK|.
Also: nu_graph(W) = nu by the closed-walk definition of S.1 (small K only).
"""
from fractions import Fraction
from functools import lru_cache


def Kc(seq):
    seq = tuple(seq)
    @lru_cache(maxsize=None)
    def k(m):              # K(w_1..w_m) of seq, m >= -1
        if m == -1:
            return 0
        if m == 0:
            return 1
        return seq[m - 1] * k(m - 1) + k(m - 2)
    return k(len(seq))


def dK(x, K):
    q = x // K
    return min(abs(x - q * K), abs(x - (q + 1) * K))


def v_direct(W, r):
    W = tuple(W)
    K = Kc(W)
    best = Fraction(0)
    for i in range(1, len(W) + 1):
        ci = Kc(W[:i - 1])
        cpi = Kc(W[i:])
        best = max(best, Fraction(dK(ci * r, K), ci * cpi))
    return best


def nu_graph(W):
    """nu(W) by the S.1 closed-walk definition (bottleneck non-trivial cycle)."""
    W = tuple(W)
    K = Kc(W)
    l = len(W)
    sigma = Kc(W[:l - 1]) if l >= 1 else 1
    vc = [v_direct(W, r) if l >= 1 else Fraction(0) for r in range(K)]
    # minimal |t| on edge r -> r2 with t = (r2 - sigma r)/K mod 1, excluding the
    # trivial loop (r=r2=0, t=0), for which the next choice is |t| = 1.
    edges = {}
    for r in range(K):
        for r2 in range(K):
            x = (r2 - sigma * r) % K
            t = Fraction(min(x, K - x), K)
            if r == 0 and r2 == 0:
                t = Fraction(1)
            edges[(r, r2)] = t
    cands = sorted(set(vc) | set(edges.values()))

    def has_cycle(th):
        V = [r for r in range(K) if vc[r] <= th]
        Vs = set(V)
        adj = {r: [r2 for r2 in V if edges[(r, r2)] <= th] for r in V}
        indeg = {r: 0 for r in V}
        for r in V:
            for r2 in adj[r]:
                indeg[r2] += 1
        queue = [r for r in V if indeg[r] == 0]
        seen = 0
        while queue:
            r = queue.pop()
            seen += 1
            for r2 in adj[r]:
                indeg[r2] -= 1
                if indeg[r2] == 0:
                    queue.append(r2)
        return seen < len(V)

    lo, hi = 0, len(cands) - 1
    assert has_cycle(cands[hi])
    while lo < hi:
        mid = (lo + hi) // 2
        if has_cycle(cands[mid]):
            hi = mid
        else:
            lo = mid + 1
    return cands[lo]
