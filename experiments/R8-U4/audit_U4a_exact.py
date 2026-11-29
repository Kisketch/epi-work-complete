#!/usr/bin/env python3
"""Independent skeptic audit of R8-U4(a): exact check in Q(sqrt3), no floats.

Everything is computed from the definitions in PLAN_GRAPH S.1 / R8.2 (CF algorithm,
p_n/q_n recurrence, theta_n = q_n |q_n alpha - p_n|, distance to nearest integer by
floor), then compared with the formulas claimed in proofs/R8-U4a.md.
Category 4 (finite computation); corroboration only.
"""
import copy
import sys
from fractions import Fraction as F
from math import isqrt

NMAX = 3000


class Z3:
    """a + b*sqrt(3), a, b rational."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    @staticmethod
    def lift(x):
        return x if isinstance(x, Z3) else Z3(x)

    def __add__(self, o):
        o = Z3.lift(o)
        return Z3(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __neg__(self):
        return Z3(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-Z3.lift(o))

    def __rsub__(self, o):
        return Z3.lift(o) - self

    def __mul__(self, o):
        o = Z3.lift(o)
        return Z3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__

    def inv(self):
        n = self.a * self.a - 3 * self.b * self.b
        if n == 0:
            raise ZeroDivisionError
        return Z3(self.a / n, -self.b / n)

    def sign(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return 1 if (a > 0 or b > 0) else 0
        if a <= 0 and b <= 0:
            return -1
        d = a * a - 3 * b * b          # opposite signs; d != 0 since sqrt3 irrational
        if d == 0:
            raise AssertionError("unexpected zero norm")
        return (1 if a > 0 else -1) if d > 0 else (1 if b > 0 else -1)

    def __abs__(self):
        return -self if self.sign() < 0 else self

    def eq(self, o):
        o = Z3.lift(o)
        return self.a == o.a and self.b == o.b

    def lt(self, o):
        return (self - o).sign() < 0

    def floor(self):
        D = self.a.denominator * self.b.denominator
        A = self.a.numerator * self.b.denominator
        B = self.b.numerator * self.a.denominator
        if B >= 0:
            t = isqrt(3 * B * B)
        else:
            t = -isqrt(3 * B * B) - 1
        f = (A + t) // D
        # self-check of the floor by exact sign tests
        assert (self - f).sign() >= 0 and (self - (f + 1)).sign() < 0
        return f


S3 = Z3(0, 1)
INV_S3 = Z3(0, F(1, 3))
BETA0 = (Z3(3) - S3) * F(1, 6)
assert (INV_S3 * S3).eq(1)


def near(x):
    """(distance to nearest integer, nearest integer, unique?) from the definition."""
    f = x.floor()
    fr = x - f
    up = Z3(1) - fr
    c = (fr - up).sign()
    if c < 0:
        return fr, f, True
    if c > 0:
        return up, f + 1, True
    return fr, f, False


def build(nmax):
    a, al = [], S3
    for _ in range(nmax + 1):
        k = al.floor()
        a.append(k)
        al = (al - k).inv()
    p, q = [a[0]], [1]
    pm, qm = 1, 0
    for n in range(1, nmax + 1):
        pn, qn = a[n] * p[-1] + pm, a[n] * q[-1] + qm
        pm, qm = p[-1], q[-1]
        p.append(pn)
        q.append(qn)
    rows = []
    for n in range(nmax + 1):
        eps = q[n] * S3 - p[n]
        e = abs(eps)
        theta = q[n] * e
        dist, k, uniq = near(q[n] * BETA0)
        itheta = theta.inv()
        rows.append(dict(n=n, a=a[n], p=p[n], q=q[n], eps=eps, e=e, theta=theta,
                         itheta=itheta, dist=dist, k=k, uniq=uniq,
                         R=dist * itheta))
    return rows


# claimed data, as printed in the proof; negative controls mutate a copy of this
CLAIM = dict(
    norm={0: -2, 1: 1},
    cross_even=-1,                     # B(2k,2k+1)
    cross_odd=1,                       # B(2k+1,2k+2)
    pmod=[1, 2, 5, 1], qmod=[1, 1, 1, 0], smod=[2, 1, 4, 5],
    epssign={0: 1, 1: -1},
    kshift=[-2, -1, 2, 1],             # k_n = (s_n + kshift)/6
    tau=[-1, 1, 1, -1],
    ybase=[F(1, 3), F(1, 6), F(-1, 3), F(-1, 6)],   # y_n = ybase - eps_n/6
    c_even=F(-1, 2), c_odd=F(1),       # 1/theta = sqrt3 + c_even e/q ; 2sqrt3 + c_odd e/q
    e6=(F(1, 6), F(-1, 6), F(-1, 12)),  # (6) coefficients
    e7=(F(1, 3), F(1, 6), F(1, 6)),     # (7) coefficients
    errc=F(1, 2),
)


def check(rows, C):
    """Return dict: check name -> list of failing n."""
    bad = {}

    def t(name, ok, n):
        bad.setdefault(name, [])
        if not ok:
            bad[name].append(n)

    for r in rows:
        n, p, q, e, eps = r["n"], r["p"], r["q"], r["e"], r["eps"]
        par, c4 = n % 2, n % 4
        w = F(1, q)
        t("(1) a_n", r["a"] == (1 if n == 0 or par == 1 else 2), n)
        if n + 1 < len(rows):
            r1 = rows[n + 1]
            B = p * r1["p"] - 3 * q * r1["q"]
            t("3.1 cross", B == (C["cross_even"] if par == 0 else C["cross_odd"]), n)
            if n >= 1:
                t("2.3 q_{n+1}>=q_n+1", r1["q"] >= q + 1, n)
        if n >= 1:
            t("2.3 q_n>=n", q >= n, n)
        N = p * p - 3 * q * q
        t("(3) norm", N == C["norm"][par], n)
        t("3.2 eps sign", eps.sign() == C["epssign"][par], n)
        t("3.2 0<e_n<1", e.sign() > 0 and e.lt(1), n)
        t("3.2 eps*(q s3+p)=-N", (eps * (q * S3 + p)).eq(-N), n)
        t("theta_n>0", r["theta"].sign() > 0, n)
        f4 = (S3 + e * (C["c_even"] * w)) if par == 0 else (2 * S3 + e * (C["c_odd"] * w))
        t("(4) 1/theta", r["itheta"].eq(f4), n)
        s = 3 * q - p
        t("4.1 q beta0", (q * BETA0).eq((Z3(s) - eps) * F(1, 6)), n)
        t("4.2 period", n + 4 >= len(rows) or
          ((rows[n + 4]["p"] - p) % 6 == 0 and (rows[n + 4]["q"] - q) % 2 == 0), n)
        t("4.3 p mod 6", p % 6 == C["pmod"][c4], n)
        t("4.3 q mod 2", q % 2 == C["qmod"][c4], n)
        t("4.3 s mod 6", s % 6 == C["smod"][c4], n)
        num = s + C["kshift"][c4]
        t("5 k_n integer", num % 6 == 0, n)
        t("5 k_n is nearest", num % 6 == 0 and num // 6 == r["k"], n)
        t("5 unique nearest", r["uniq"] and r["dist"].lt(F(1, 2)), n)
        y = q * BETA0 - F(num, 6)
        t("5 y_n", y.eq(Z3(C["ybase"][c4]) - eps * F(1, 6)), n)
        tau = C["tau"][c4]
        base = F(1, 3) if par == 0 else F(1, 6)
        t("(5) ||q beta0||", r["dist"].eq(base + e * F(tau, 6)), n)
        c = C["e6"] if par == 0 else C["e7"]
        rhs = S3 * e * (c[0] * tau) + e * (c[1] * w) + e * e * (c[2] * tau * w)
        diff = r["R"] - INV_S3
        t("(6)/(7) error identity", diff.eq(rhs), n)
        if par == 0:
            t("6.3 theta<6/7 | <3/10", r["theta"].lt(F(6, 7)), n)
            t("6.4 q|diff|<13/28 | <11/40", (q * abs(diff)).lt(F(13, 28)), n)
        else:
            t("6.3 theta<6/7 | <3/10", r["theta"].lt(F(3, 10)), n)
            t("6.4 q|diff|<13/28 | <11/40", (q * abs(diff)).lt(F(11, 40)), n)
        t("Thm A.2 bound", abs(diff).lt(C["errc"] * w), n)
    return bad


def dec(x, d=12):
    """floor(x * 10^d) / 10^d printed exactly (truncated towards -inf)."""
    v = (x * 10 ** d).floor()
    sg = "-" if v < 0 else ""
    v = abs(v)
    return f"{sg}{v // 10**d}.{v % 10**d:0{d}d}"


def main():
    print(f"R8-U4(a) skeptic exact audit; n = 0..{NMAX}; no floating point")
    rows = build(NMAX)
    print("q_NMAX has", len(str(rows[-1]["q"])), "digits")
    bad = check(rows, CLAIM)
    fails = 0
    for k, v in bad.items():
        fails += len(v)
        print(f"  {k:32s} {'OK' if not v else 'FAIL at ' + str(v[:5])}")
    print("TOTAL failures:", fails)

    # extremal value of q_n |R_n - 1/sqrt3| (exact comparison)
    best = rows[0]
    bv = rows[0]["q"] * abs(rows[0]["R"] - INV_S3)
    for r in rows[1:]:
        v = r["q"] * abs(r["R"] - INV_S3)
        if bv.lt(v):
            best, bv = r, v
    print(f"max q_n|R_n-1/sqrt3| at n={best['n']}: exact {bv.a} + {bv.b}*sqrt3, trunc {dec(bv)}")
    print("per-n (trunc) R_n, q_n|R_n-1/sqrt3|:")
    for n in list(range(8)) + [20, 21, 22, 23]:
        r = rows[n]
        print(f"  n={n:2d} R={dec(r['R'])} q|diff|={dec(r['q'] * abs(r['R'] - INV_S3))}")
    print("  1/sqrt3 trunc", dec(INV_S3))

    # theta convention: |q a - p| versus distance to nearest integer
    differ = []
    for r in rows:
        d, _, _ = near(r["q"] * S3)
        if not d.eq(r["e"]):
            differ.append(r["n"])
    print("n where |q_n a - p_n| != ||q_n a||:", differ)

    # beta0 coefficients in the basis (1, sqrt3)
    print("beta0 = a + b sqrt3 with a =", BETA0.a, ", b =", BETA0.b,
          "; a integer?", BETA0.a.denominator == 1, "; b integer?", BETA0.b.denominator == 1)

    # all-n periodicity: deterministic finite automaton on residues + parity
    def state(n):
        x, y = rows[n - 1], rows[n]
        return (x["p"] % 6, y["p"] % 6, x["q"] % 2, y["q"] % 2, n % 2)

    def step(s):
        p0, p1, q0, q1, par = s
        an = 2 if par == 1 else 1            # a_{n+1}, n = current index >= 1
        return (p1, (an * p1 + p0) % 6, q1, (an * q1 + q0) % 2, 1 - par)
    s0 = state(1)
    s = s0
    per = 0
    while True:
        s = step(s)
        per += 1
        assert s == state(1 + per)
        if s == s0:
            break
    print("residue automaton from n=1 returns to its start after", per, "steps")

    # negative controls: each must be detected
    def mut(f):
        C = copy.deepcopy(CLAIM)
        f(C)
        return C
    controls = [
        ("NC1 flip tau in class 2", lambda C: C["tau"].__setitem__(2, -1)),
        ("NC2 s residue class 3: 5->4", lambda C: C["smod"].__setitem__(3, 4)),
        ("NC3 error const 1/2 -> 1/8", lambda C: C.__setitem__("errc", F(1, 8))),
        ("NC4 error const 1/2 -> 1/4", lambda C: C.__setitem__("errc", F(1, 4))),
        ("NC5 1/theta even sign flip", lambda C: C.__setitem__("c_even", F(1, 2))),
        ("NC6 cross term sign flip", lambda C: C.__setitem__("cross_even", 1)),
        ("NC7 eps sign flip (odd)", lambda C: C["epssign"].__setitem__(1, 1)),
        ("NC8 k_n shift class 2: 2->-4", lambda C: C["kshift"].__setitem__(2, -4)),
        ("NC9 e^2 sign in (6)", lambda C: C.__setitem__("e6", (F(1, 6), F(-1, 6), F(1, 12)))),
    ]
    undetected = 0
    small = rows[:201]
    for name, f in controls:
        b = check(small, mut(f))
        hit = {k: (len(v), v[:3]) for k, v in b.items() if v}
        undetected += not hit
        print(f"  {name}: {'DETECTED ' + str(hit) if hit else 'NOT DETECTED'}")
    print("undetected negative controls:", undetected)
    ok = fails == 0 and undetected == 0 and per == 4
    print("RESULT:", "ALL CHECKS PASS" if ok else "PROBLEM")
    print("=== AUDIT_U4A_EXACT COMPLETE ===")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
