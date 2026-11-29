"""R7-T1 algorithm A: brute force over all r in Z/K (exact integers, numpy int64).

Self-contained (numpy only); written independently of r7_algB.py.
Continuants are computed from 2x2 matrix products:
  [[w_1,1],[1,0]] ... [[w_m,1],[1,0]] = [[K(w_1..w_m), K(w_1..w_{m-1})],
                                          [K(w_2..w_m), K(w_2..w_{m-1})]].
v(r) = max_i d_K(c_i r)/(c_i c'_i) is computed for every r = 1..K-1 with
exact int64 cross-multiplication (all products < 2^62 for K <= 2*10^6);
the minimum is located via float argmin and then certified exactly
(no r has num*d0 < n0*den).  Valid for K <= A_MAX_K = 4*10^6 (asserted; int64 products stay < 2^63).
"""
import numpy as np
from math import gcd

A_MAX_K = 4 * 10**6   # spec requires A on K <= 2*10^6; 4*10^6 lets A also hit the 16-letter record word (K=2000256)


def _K_matrix(seq):
    a, b, cc, d = 1, 0, 0, 1          # identity
    for w in seq:
        a, b, cc, d = a * w + b, a, cc * w + d, cc
    return a                            # top-left = K(seq); K(())=1


def data_A(W):
    l = len(W)
    K = _K_matrix(W)
    c = [_K_matrix(W[:i - 1]) for i in range(1, l + 1)]
    cp = [_K_matrix(W[i:]) for i in range(1, l + 1)]
    return K, c, cp


def _block(K, c, cp, r):
    num = np.zeros(r.size, dtype=np.int64)
    den = np.ones(r.size, dtype=np.int64)
    for ci, cpi in zip(c, cp):
        x = (ci * r) % K
        d = np.minimum(x, K - x)
        Di = ci * cpi
        m = d * den > num * Di
        num[m] = d[m]
        den[m] = Di
    return num, den


def mstar_A(W, block=1 << 19):
    """Exact m*(W) by brute force over r = 1..K-1 (processed in blocks to bound memory)."""
    W = tuple(W)
    K, c, cp = data_A(W)
    if K < 2:
        return None
    assert K <= A_MAX_K, "algorithm A limited to K <= A_MAX_K"
    n0, d0 = None, None
    blocks = []
    for start in range(1, K, block):
        r = np.arange(start, min(K, start + block), dtype=np.int64)
        num, den = _block(K, c, cp, r)
        k = int(np.argmin(num / den))
        bn, bd = int(num[k]), int(den[k])
        while True:      # exact certification of the block minimum
            better = np.nonzero(num * bd < bn * den)[0]
            if better.size == 0:
                break
            for kk in better:
                if int(num[kk]) * bd < bn * int(den[kk]):
                    bn, bd = int(num[kk]), int(den[kk])
        if n0 is None or bn * d0 < n0 * bd:
            n0, d0 = bn, bd
        blocks.append(start)
    # smallest witness r in 1..K//2 among exact ties (and tie count there)
    wit, nt = None, 0
    for start in blocks:
        if start > K // 2:
            break
        r = np.arange(start, min(K // 2 + 1, start + block), dtype=np.int64)
        num, den = _block(K, c, cp, r)
        ties = r[num * d0 == n0 * den]
        if ties.size:
            if wit is None:
                wit = int(ties.min())
            nt += int(ties.size)
    g = gcd(n0, d0)
    return n0 // g, d0 // g, wit, nt


if __name__ == "__main__":
    for W in [(5, 1, 5), (3, 1, 3), (5, 1, 1, 1, 5), (2, 5, 1, 1, 1, 5, 1, 2, 1),
              (2, 5, 1, 2, 2, 1, 5, 1, 1, 1, 5, 1, 2, 3, 12, 1)]:
        print(W, mstar_A(W))
