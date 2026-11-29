"""R7-T1 prover side result (category 4): an explicit word with m* < 255/367.
NOT used in the proof.  v(r) is computed here directly from the S.1 definition
(exact, self-contained); m* is computed with r7_algB.mstar_B (algorithm B only).
"""
from fractions import Fraction as F
from r7_algB import mstar_B

def cont(w):
    p, q = 0, 1
    for x in w:
        p, q = q, x * q + p
    return q

W = (13,1,1,4,1,1,1,4,1,2,1,3,1,4,1,1,1,4,2,2,1,2,2,4,1,1,1,4,1,3,1,2,1,4,1,1,1,4,1,1,13)
l, K = len(W), cont(W)
num, den, r, nodes = mstar_B(W)
v = F(0)
for i in range(1, l+1):
    ci, cpi = cont(W[:i-1]), cont(W[i:])
    x = ci * r % K
    v = max(v, F(min(x, K - x), ci * cpi))
print("W =", W); print("length", l, "K =", K, "r =", r, "r mod K nonzero:", r % K != 0)
print("v(r) by definition =", v, float(v))
print("m* by algorithm B  =", F(num, den), "nodes", nodes, "equal:", F(num, den) == v)
print("v(r) < 255/367:", v < F(255, 367), " difference 255/367 - v =", F(255, 367) - v, float(F(255,367)-v))
print("v(r) > 2/3:", v > F(2, 3), " v - 2/3 =", float(v - F(2, 3)))
assert v < F(255, 367) and v > F(2, 3) and F(num, den) == v
