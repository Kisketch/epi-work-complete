#!/usr/bin/env python3
"""Independent skeptic audit of R8-U4(a): symbolic identities, exact.

Own polynomial ring Q[S, vars, w] with S^2 = 3 and w*q = 1 (no external packages).
Checks the induction step for the norms and, for each of the four residue classes,
the decomposition of y_n, 1/theta_n and R_n - 1/sqrt3. Corroboration only.
"""
import sys
from fractions import Fraction as F


class P:
    """polynomial: {monomial: coeff}, monomial = sorted tuple of (var, exp)."""

    def __init__(self, d=None):
        self.d = {m: c for m, c in (d or {}).items() if c != 0}

    @staticmethod
    def var(v):
        return P({((v, 1),): F(1)})

    @staticmethod
    def lift(x):
        return x if isinstance(x, P) else P({(): F(x)})

    def __add__(self, o):
        o = P.lift(o)
        d = dict(self.d)
        for m, c in o.d.items():
            d[m] = d.get(m, F(0)) + c
        return P(d)
    __radd__ = __add__

    def __neg__(self):
        return P({m: -c for m, c in self.d.items()})

    def __sub__(self, o):
        return self + (-P.lift(o))

    def __rsub__(self, o):
        return P.lift(o) - self

    def __mul__(self, o):
        o = P.lift(o)
        d = {}
        for m1, c1 in self.d.items():
            for m2, c2 in o.d.items():
                e = dict(m1)
                for v, k in m2:
                    e[v] = e.get(v, 0) + k
                c = c1 * c2
                while e.get("S", 0) >= 2:      # S^2 = 3
                    e["S"] -= 2
                    c *= 3
                k = min(e.get("q", 0), e.get("w", 0))   # q*w = 1
                if k:
                    e["q"] -= k
                    e["w"] -= k
                m = tuple(sorted((v, x) for v, x in e.items() if x))
                d[m] = d.get(m, F(0)) + c
        return P(d)
    __rmul__ = __mul__

    def zero(self):
        return not self.d


res = []


def claim(name, expr):
    res.append((name, expr.zero()))
    print(f"  {'OK  ' if expr.zero() else 'FAIL'} {name}")


def control(name, expr):
    det = not expr.zero()
    res.append((name, det))
    print(f"  {'DETECTED' if det else 'NOT DETECTED'} {name}")


V = P.var
S, q, w, e, k = V("S"), V("q"), V("w"), V("e"), V("k")
INV = S * F(1, 3)                           # 1/sqrt3


def main():
    print("ring self-test")
    claim("S*S=3", S * S - 3)
    claim("q*w=1", q * w - 1)
    claim("(1/sqrt3)*sqrt3=1", INV * S - 1)

    print("3.1 induction step (x = index 2k, y = index 2k+1), generic p, q")
    px, qx, py, qy = V("px"), V("qx"), V("py"), V("qy")

    def B(a, b):
        return a[0] * b[0] - 3 * a[1] * b[1]
    x, y = (px, qx), (py, qy)
    z = (2 * py + px, 2 * qy + qx)          # X_{2k+2} = 2 X_{2k+1} + X_{2k}
    u = (z[0] + py, z[1] + qy)              # X_{2k+3} = X_{2k+2} + X_{2k+1}
    claim("N_{2k+2} = 4N_{2k+1} + 4B + N_{2k}", B(z, z) - (4 * B(y, y) + 4 * B(x, y) + B(x, x)))
    claim("B(2k+1,2k+2) = 2N_{2k+1} + B", B(y, z) - (2 * B(y, y) + B(x, y)))
    claim("N_{2k+3} = N_{2k+2} + 2B' + N_{2k+1}", B(u, u) - (B(z, z) + 2 * B(y, z) + B(y, y)))
    claim("B(2k+2,2k+3) = N_{2k+2} + B'", B(z, u) - (B(z, z) + B(y, z)))
    N0, N1, B01 = -2, 1, -1
    n2 = 4 * N1 + 4 * B01 + N0
    b12 = 2 * N1 + B01
    n3 = n2 + 2 * b12 + N1
    b23 = n2 + b12
    print("   values propagated:", (n2, b12, n3, b23))
    res.append(("3.1 fixed point", (n2, n3, b23) == (N0, N1, B01)))
    control("NC-a wrong cross-term sign (-4B)", B(z, z) - (4 * B(y, y) - 4 * B(x, y) + B(x, x)))

    print("3.2 eps*(q sqrt3 + p) = 3q^2 - p^2")
    pp = V("p")
    claim("norm identity", (q * S - pp) * (q * S + pp) - (3 * q * q - pp * pp))

    # class data: residue r of s (centred), sign of eps, tau, |N|
    classes = {0: (2, 1, -1, 2), 1: (1, -1, 1, 1), 2: (-2, 1, 1, 2), 3: (-1, -1, -1, 1)}
    for c, (r, sg, tau, absN) in classes.items():
        print(f"class n = {c} mod 4")
        # p = 3q - s with s = 6k + r
        p = 3 * q - 6 * k - r
        eps = q * S - p
        beta = (3 - S) * F(1, 6)
        claim("q*beta0 - k = r/6 - eps/6", q * beta - k - (F(r, 6) - eps * F(1, 6)))
        ab = F(1, 3) if c % 2 == 0 else F(1, 6)
        ypos = 1 if r > 0 else -1            # sign of y_n (|eps| < 1)
        claim("|y| = base + tau e/6", (F(r, 6) - e * F(sg, 6)) * ypos - (ab + e * F(tau, 6)))
        # 1/theta = (q sqrt3 + p)/(|N| q), p = q sqrt3 - sg*e
        it_def = (q * S + (q * S - e * sg)) * w * F(1, absN)
        it = (S - e * w * F(1, 2)) if c % 2 == 0 else (2 * S + e * w)
        claim("(4) 1/theta", it_def - it)
        R = (ab + e * F(tau, 6)) * it
        rhs = (S * e * F(tau, 6) - e * w * F(1, 6) - e * e * w * F(tau, 12)) if c % 2 == 0 \
            else (S * e * F(tau, 3) + e * w * F(1, 6) + e * e * w * F(tau, 6))
        claim("(6)/(7) R - 1/sqrt3", R - INV - rhs)
        control("NC-b tau flipped", (ab - e * F(tau, 6)) * it - INV - rhs)
        control("NC-c residue r -> r+1", q * beta - k - (F(r + 1, 6) - eps * F(1, 6)))

    print("6.3/6.4 rational constants")
    cs = [("25<27", 25 < 27), ("48<49", 48 < 49),
          ("5/3-1/2=7/6", F(5, 3) - F(1, 2) == F(7, 6)),
          ("6/7*(7/24+1/6+1/12)=13/28<1/2",
           F(6, 7) * (F(7, 24) + F(1, 6) + F(1, 12)) == F(13, 28) < F(1, 2)),
          ("3/10*(7/12+1/6+1/6)=11/40<1/2",
           F(3, 10) * (F(7, 12) + F(1, 6) + F(1, 6)) == F(11, 40) < F(1, 2)),
          ("(7/4)/6=7/24 and (7/4)/3=7/12",
           F(7, 4) / 6 == F(7, 24) and F(7, 4) / 3 == F(7, 12))]
    for nm, ok in cs:
        res.append((nm, ok))
        print(f"  {'OK  ' if ok else 'FAIL'} {nm}")

    bad = [n for n, ok in res if not ok]
    print("checks:", len(res), "failures:", bad)
    print("RESULT:", "ALL CHECKS PASS" if not bad else "PROBLEM")
    print("=== AUDIT_U4A_SYMBOLIC COMPLETE ===")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
