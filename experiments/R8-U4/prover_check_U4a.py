#!/usr/bin/env python3
"""R8-U4(a) prover side check (category 4: finite check, NOT part of the proof).

Exact arithmetic in Q(sqrt3): x = a + b*sqrt3 with Fractions; signs, floors and
comparisons are decided with integers only (no floating point anywhere).
All quantities are computed from their definitions (alpha, beta0, the continued
fraction algorithm, nearest integer, theta_n), then compared with the formulas
of proofs/R8-U4a.md.  Standard library only; reads no other file.
Run: python3 prover_check_U4a.py > prover_check_U4a.out
"""
from fractions import Fraction as F
from math import isqrt

NMAX = 300


class Q3:
    """a + b*sqrt(3), a, b rational."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, o):
        o = lift(o); return Q3(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __neg__(self):
        return Q3(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-lift(o))

    def __rsub__(self, o):
        return lift(o) + (-self)

    def __mul__(self, o):
        o = lift(o)
        return Q3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__

    def inv(self):
        n = self.a * self.a - 3 * self.b * self.b
        assert n != 0
        return Q3(self.a / n, -self.b / n)

    def __truediv__(self, o):
        return self * lift(o).inv()

    def __eq__(self, o):
        o = lift(o); return self.a == o.a and self.b == o.b

    def sign(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return 0 if a == 0 and b == 0 else 1
        if a <= 0 and b <= 0:
            return -1
        d = a * a - 3 * b * b          # nonzero: sqrt(3) is irrational
        assert d != 0
        if a > 0:                      # a > 0 > b
            return 1 if d > 0 else -1
        return 1 if d < 0 else -1      # a < 0 < b

    def __lt__(self, o):
        return (self - o).sign() < 0

    def __abs__(self):
        return self if self.sign() >= 0 else -self

    def floor(self):
        # common denominator D: value = (A + B*sqrt3)/D
        D = self.a.denominator * self.b.denominator
        A, B = int(self.a * D), int(self.b * D)
        r = isqrt(3 * B * B)
        k = (A + r) // D if B >= 0 else (A - r - 1) // D
        while not (self - k).sign() >= 0:
            k -= 1
        while (self - (k + 1)).sign() >= 0:
            k += 1
        return k


def lift(x):
    return x if isinstance(x, Q3) else Q3(x)


S3 = Q3(0, 1)
BETA = (3 - S3) / 6
TARGET = S3 / 3                        # 1/sqrt3

fails = {}
count = {}


def check(name, ok, n):
    count[name] = count.get(name, 0) + 1
    if not ok:
        fails.setdefault(name, []).append(n)


assert TARGET * S3 == 1

# continued fraction of sqrt3 by the algorithm, and convergents
a, x = [], S3
for n in range(NMAX + 2):
    t = x.floor()
    a.append(t)
    x = (x - t).inv()
p, q = [a[0], a[1] * a[0] + 1], [1, a[1]]
for n in range(2, NMAX + 2):
    p.append(a[n] * p[-1] + p[-2])
    q.append(a[n] * q[-1] + q[-2])

P6 = [1, 2, 5, 1]
Q2 = [1, 1, 1, 0]
S6 = [2, 1, 4, 5]
TAU = [-1, 1, 1, -1]
ctrl_7, ctrl_resid, ctrl_tau = [], [], []
signs = set()

for n in range(NMAX + 1):
    r = n % 4
    even = n % 2 == 0
    check("partial quotients 1;1,2,1,2,...",
          a[n] == (1 if n == 0 or not even else 2), n)
    check("p_n, q_n >= 1", p[n] >= 1 and q[n] >= 1, n)
    if n >= 1:
        check("q_n >= n (n>=1)", q[n] >= n, n)
    N = p[n] ** 2 - 3 * q[n] ** 2
    check("norm: -2 (n even), +1 (n odd)", N == (-2 if even else 1), n)
    B = p[n] * p[n + 1] - 3 * q[n] * q[n + 1]
    check("B(n,n+1): -1 (n even), +1 (n odd)", B == (-1 if even else 1), n)
    eps = q[n] * S3 - p[n]
    check("sign eps_n = (-1)^n", eps.sign() == (1 if even else -1), n)
    e = abs(eps)
    check("|eps_n| < 1", e < 1, n)
    theta = q[n] * e
    inv_theta = (S3 - e / (2 * q[n])) if even else (2 * S3 + e / q[n])
    check("1/theta_n formula (4)", theta.inv() == inv_theta, n)
    check("theta_n < 6/7 (even), < 3/10 (odd)",
          theta < (F(6, 7) if even else F(3, 10)), n)
    check("p mod 6 and q mod 2 table", p[n] % 6 == P6[r] and q[n] % 2 == Q2[r], n)
    s = 3 * q[n] - p[n]
    check("s_n mod 6 table", s % 6 == S6[r], n)
    z = q[n] * BETA
    check("q_n*beta0 = s_n/6 - eps_n/6", z == F(s, 6) - eps / 6, n)
    # nearest integer from the definition
    k = z.floor()
    d0, d1 = z - k, (k + 1) - z
    check("nearest integer unique", not (d0 == d1), n)
    dist = d0 if d0 < d1 else d1
    tau = TAU[r]
    base = F(1, 3) if even else F(1, 6)
    check("||q_n*beta0|| formula (5)", dist == base + tau * e / 6, n)
    R = dist / theta
    err = R - TARGET
    if even:
        f = tau * S3 * e / 6 - e / (6 * q[n]) - tau * e * e / (12 * q[n])
    else:
        f = tau * S3 * e / 3 + e / (6 * q[n]) + tau * e * e / (6 * q[n])
    check("error formulas (6),(7)", err == f, n)
    check("|R_n - 1/sqrt3| < 1/(2 q_n)", abs(err) < F(1, 2 * q[n]), n)
    # negative controls: each must be violated somewhere
    if not abs(err) < F(1, 7 * q[n]):
        ctrl_7.append(n)
    if s % 6 != S6[(r + 1) % 4]:
        ctrl_resid.append(n)
    if not dist == base - tau * e / 6:
        ctrl_tau.append(n)

print("R8-U4(a) prover side check, exact arithmetic in Q(sqrt3)")
print(f"index range: 0 <= n <= {NMAX}")
print("first values (n, a_n, p_n, q_n, s_n, s_n mod 6):")
for n in range(8):
    s = 3 * q[n] - p[n]
    print("  ", n, a[n], p[n], q[n], s, s % 6)
print("checks (name: cases, failures):")
for name in count:
    print(f"  {name}: {count[name]}, {len(fails.get(name, []))}")
consts = [
    ("25 < 27", 25 < 27), ("48 < 49", 48 < 49),
    ("5/3 - 1/2 = 7/6", F(5, 3) - F(1, 2) == F(7, 6)),
    ("(6/7)(7/24+1/6+1/12) = 13/28 < 1/2",
     F(6, 7) * (F(7, 24) + F(1, 6) + F(1, 12)) == F(13, 28) < F(1, 2)),
    ("(3/10)(7/12+1/6+1/6) = 11/40 < 1/2",
     F(3, 10) * (F(7, 12) + F(1, 6) + F(1, 6)) == F(11, 40) < F(1, 2)),
]
print("constants:")
for name, ok in consts:
    print(f"  {name}: {ok}")
print("negative controls (number of violating n, must be > 0):")
print(f"  bound 1/(7 q_n): {len(ctrl_7)}")
print(f"  residue table shifted by one class: {len(ctrl_resid)}")
print(f"  opposite sign tau in (5): {len(ctrl_tau)}")
ok = (not fails and all(c[1] for c in consts)
      and ctrl_7 and ctrl_resid and ctrl_tau)
print("TOTAL FAILURES:", sum(len(v) for v in fails.values()))
print("RESULT:", "ALL CHECKS PASSED" if ok else "FAILED")
print("=== DONE prover_check_U4a ===")
