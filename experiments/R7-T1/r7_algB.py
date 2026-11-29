"""R7-T1 algorithm B: exact branch-and-bound for m*(W) (any K).

Self-contained (standard library only). Definitions follow PLAN_GRAPH.md S.1:
  K = K(W); c_i = K(w_1..w_{i-1}); c'_i = K(w_{i+1}..w_l);
  v(r) = max_i d_K(c_i r)/(c_i c'_i);  m*(W) = min_{r != 0 mod K} v(r)  (K >= 2).

Method: v(r) <= tau  <=>  for every i there is an integer s_i with
|c_i r - K s_i| <= tau*c_i*c'_i.  We restrict to 1 <= r <= K//2 (v(r)=v(-r)),
apply the constraints i=1..l left to right, keeping an integer interval of r,
and branch over the admissible s_i.  We additionally clip |c_i r - K s_i| <= K/2
(nearest s), which only removes duplicate branches.  tau starts at v(1) (note
v(1) <= max_i 1/c'_i = 1) and is lowered whenever a better leaf is found.
All arithmetic is exact integer arithmetic.
"""

def continuants(W):
    l = len(W)
    P = [1]          # P[j] = K(w_1..w_j)
    pm = 0
    for w in W:
        nxt = w * P[-1] + pm
        pm = P[-1]
        P.append(nxt)
    S = [0] * (l + 2)  # S[j] = K(w_{j+1}..w_l)
    S[l] = 1
    S[l + 1] = 0
    for j in range(l - 1, -1, -1):
        S[j] = W[j] * S[j + 1] + S[j + 2]
    K = P[l]
    c = [None] + [P[i - 1] for i in range(1, l + 1)]
    cp = [None] + [S[i] for i in range(1, l + 1)]
    return K, c, cp


def v_exact(W, r, data=None):
    """Return (num, den) of v(r) (not reduced)."""
    K, c, cp = data if data else continuants(W)
    bn, bd = 0, 1
    for i in range(1, len(W) + 1):
        x = (c[i] * r) % K
        d = min(x, K - x)
        D = c[i] * cp[i]
        if d * bd > bn * D:
            bn, bd = d, D
    return bn, bd


def mstar_B(W, collect_leq=None):
    """Exact m*(W) for K(W) >= 2.  Returns (num, den, witness_r, nodes).
    Fraction num/den is reduced.  Returns None if K < 2."""
    from math import gcd
    W = tuple(W)
    data = continuants(W)
    K, c, cp = data
    if K < 2:
        return None
    l = len(W)
    D = [None] + [c[i] * cp[i] for i in range(1, l + 1)]
    bn, bd = v_exact(W, 1, data)
    wit = 1
    half = K // 2
    stack = [(0, 1, half)]
    nodes = 0
    while stack:
        i, lo, hi = stack.pop()
        nodes += 1
        if i == l:
            for r in range(lo, hi + 1):
                n_, d_ = v_exact(W, r, data)
                if n_ * bd < bn * d_ or (n_ * bd == bn * d_ and r < wit):
                    bn, bd, wit = n_, d_, r
            continue
        j = i + 1
        cj = c[j]
        H = min((bn * D[j]) // bd, half)
        s_lo = -((-(cj * lo - H)) // K)      # ceil
        s_hi = (cj * hi + H) // K           # floor
        for s in range(s_hi, s_lo - 1, -1):
            a = K * s - H
            b = K * s + H
            nlo = max(lo, -((-a) // cj))
            nhi = min(hi, b // cj)
            if nlo <= nhi:
                stack.append((j, nlo, nhi))
    g = gcd(bn, bd)
    return bn // g, bd // g, wit, nodes


if __name__ == "__main__":
    import time
    for W in [(5, 1, 5), (3, 1, 3), (5, 1, 1, 1, 5), (2, 5, 1, 1, 1, 5, 1, 2, 1),
              (2, 5, 1, 2, 2, 1, 5, 1, 1, 1, 5, 1, 2, 3, 12, 1)]:
        t = time.time()
        print(W, mstar_B(W), round(time.time() - t, 4))
