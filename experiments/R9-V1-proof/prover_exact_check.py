"""R9-V1 prover 旁证脚本：在 Q(sqrt3) 中精确核对小下标与恒等式（不用浮点数）。
只检查有限多个下标和有限多个样本 beta，不构成证明；证明稿不依赖本脚本。
负对照：把故意写错的公式送进同一套检查，要求它们被判为不成立。
"""
from fractions import Fraction as F
from math import isqrt
import sys


class Q3:
    """a + b*sqrt3，a、b 为有理数。"""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    @staticmethod
    def c(x):
        return x if isinstance(x, Q3) else Q3(x)

    def __add__(s, o): o = Q3.c(o); return Q3(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return Q3(-s.a, -s.b)
    def __sub__(s, o): return s + (-Q3.c(o))
    def __rsub__(s, o): return Q3.c(o) - s
    def __mul__(s, o): o = Q3.c(o); return Q3(s.a*o.a + 3*s.b*o.b, s.a*o.b + s.b*o.a)
    __rmul__ = __mul__
    def inv(s):
        n = s.a*s.a - 3*s.b*s.b
        return Q3(s.a/n, -s.b/n)
    def __truediv__(s, o): return s * Q3.c(o).inv()
    def __rtruediv__(s, o): return Q3.c(o) * s.inv()
    def __pow__(s, k):
        r = Q3(1)
        for _ in range(k): r = r * s
        return r
    def sign(s):
        """精确符号：比较 a 与 -b*sqrt3。"""
        a, b = s.a, s.b
        if a == 0 and b == 0: return 0
        if a >= 0 and b >= 0: return 1
        if a <= 0 and b <= 0: return -1
        d = a*a - 3*b*b          # 异号情形；sqrt3 无理，故 d != 0
        assert d != 0
        return (1 if d > 0 else -1) if a > 0 else (1 if d < 0 else -1)
    def __eq__(s, o): o = Q3.c(o); return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b))
    def __lt__(s, o): return (s - o).sign() < 0
    def __le__(s, o): return (s - o).sign() <= 0
    def __abs__(s): return s if s.sign() >= 0 else -s
    def floor(s):
        # 精确 floor：取公分母 D，x = (A + B*sqrt3)/D，先取整数近似再校正
        D = s.a.denominator * s.b.denominator
        A, B = int(s.a*D), int(s.b*D)
        r = isqrt(3*B*B)
        m = (A + (r if B >= 0 else -r)) // D
        while Q3(m) <= s: m += 1
        m -= 1
        while s < Q3(m): m -= 1
        assert Q3(m) <= s and s < Q3(m + 1)
        return m
    def __repr__(s): return f"({s.a})+({s.b})*sqrt3"


R3 = Q3(0, 1)
TH = Q3(2, 1)
TAU = Q3(2, -1)
B0 = (3 - R3) / 6
XI0 = (1 + R3) / 12


def dist(x):
    m = x.floor()
    u, v = x - m, Q3(m + 1) - x
    return u if u <= v else v


def phi(b): return TH * b / (2 * R3)
def in_Lambda(x): return x.a.denominator == 1 and x.b.denominator == 1
def in_Xi0(x): return in_Lambda(x * (2 * R3))


results = []


def check(name, ok, expect=True):
    good = (bool(ok) == expect)
    results.append(good)
    tag = "POS" if expect else "NEG-CONTROL"
    print(f"[{'ok' if good else 'FAIL'}] {tag} {name}: evaluated to {bool(ok)}")


N = 60   # 下标 n = 0..N
KM = N // 2

# 1. 连分数算法
x, a = R3, []
for n in range(N + 1):
    a.append(x.floor())
    x = 1 / (x - a[-1])
check(f"a_0=1, a_odd=1, a_even>=2 = 2 for n<={N}",
      a[0] == 1 and all(a[n] == (1 if n % 2 else 2) for n in range(1, N + 1)))

# 2. p_n, q_n 及闭式
p, q = {-1: 1, 0: a[0]}, {-1: 0, 0: 1}
for n in range(N):
    p[n+1] = a[n+1]*p[n] + p[n-1]
    q[n+1] = a[n+1]*q[n] + q[n-1]
print("first (n, p_n, q_n):", [(n, p[n], q[n]) for n in range(-1, 7)])


def S(j): return (TH**j - TAU**j) / (2*R3)
def U(j): return (TH**j + TAU**j) / 2


ks_odd = [k for k in range(KM) if 2*k + 1 <= N]
ks_even = [k for k in range(KM + 1) if 2*k <= N]
check("theta*tau=1, theta^2=4theta-1, tau^2=4tau-1, (sqrt3-1)^2=2tau",
      TH*TAU == 1 and TH**2 == 4*TH - 1 and TAU**2 == 4*TAU - 1 and (R3 - 1)**2 == 2*TAU)
check("q_{2k+1}=S_{k+1}, p_{2k+1}=U_{k+1}",
      all(S(k+1) == q[2*k+1] and U(k+1) == p[2*k+1] for k in ks_odd))
check("even closed forms of q_{2k}, p_{2k}",
      all(((R3+1)*TH**k + (R3-1)*TAU**k)/(2*R3) == q[2*k] and
          ((R3+1)*TH**k - (R3-1)*TAU**k)/2 == p[2*k] for k in ks_even))
check("q_{2k}=q_{2k+1}-q_{2k-1} (k>=0, with q_{-1}=0)",
      all(q[2*k] == q[2*k+1] - q[2*k-1] for k in ks_odd))

# 3. delta_n
delta = {n: q[n]*abs(q[n]*R3 - p[n]) for n in range(N + 1)}
check("delta_n > 0", all(d.sign() > 0 for d in delta.values()))
check("delta_{2k+1}=(1-tau^{2k+2})/(2sqrt3)",
      all(delta[2*k+1] == (1 - TAU**(2*k+2))/(2*R3) for k in ks_odd))
check("delta_{2k}=(1+tau^{2k+1})/sqrt3",
      all(delta[2*k] == (1 + TAU**(2*k+1))/R3 for k in ks_even))

# 4. 样本 beta 上的恒等式与不等式
samples = [Q3(F(i, 7), F(j, 5)) for i in range(-3, 4) for j in range(-3, 4)] + [B0, -B0, Q3(0), Q3(1), R3]
check("q_{2k+1}b - phi(b)theta^k = -tau^{k+1} b/(2sqrt3)",
      all(q[2*k+1]*b - phi(b)*TH**k == -(TAU**(k+1))*b/(2*R3) for b in samples for k in range(8)))
check("||q_{2k}b|| <= ||q_{2k+1}b|| + ||q_{2k-1}b||",
      all(dist(q[2*k]*b) <= dist(q[2*k+1]*b) + dist(q[2*k-1]*b) for b in samples for k in range(8)))
lam = [u*R3 + v for u in range(-3, 4) for v in range(-3, 4)]
check("beta in Lambda: ||q_n beta|| <= |u||q_n sqrt3 - p_n|",
      all(dist(q[n]*b) <= abs(b.b)*abs(q[n]*R3 - p[n]) for b in lam for n in range(12)))

# 5. (d)(e)(f)
check("phi(beta0) = (1+sqrt3)/12", phi(B0) == XI0)
grid = [Q3(F(i, 6), F(j, 6)) for i in range(-9, 10) for j in range(-9, 10)]
check("(d) on grid", all(in_Xi0(phi(b)) == in_Lambda(b) for b in grid))
for sg in (1, -1):
    check(f"(e) on grid, sigma={sg}",
          all(in_Xi0(phi(b) - sg*XI0) == in_Lambda(b - sg*B0) for b in grid))
    check(f"grid meets both sides of (e), sigma={sg}",
          any(in_Lambda(b - sg*B0) for b in grid) and any(not in_Lambda(b - sg*B0) for b in grid))
check("theta*Lambda and tau*Lambda inside Lambda (samples)",
      all(in_Lambda(TH*b) and in_Lambda(TAU*b) for b in lam))
check("beta0 = 1/2 - sqrt3/6 and 2beta0 = 1 - sqrt3/3, neither in Lambda",
      B0 == Q3(F(1, 2), F(-1, 6)) and 2*B0 == Q3(1, F(-1, 3))
      and not in_Lambda(B0) and not in_Lambda(2*B0))

# 6. 负对照：错误断言必须被判为 False
check("WRONG exponent delta_{2k+1}=(1-tau^{2k+1})/(2sqrt3)",
      all(delta[2*k+1] == (1 - TAU**(2*k+1))/(2*R3) for k in ks_odd), expect=False)
check("WRONG sign delta_{2k}=(1-tau^{2k+1})/sqrt3",
      all(delta[2*k] == (1 - TAU**(2*k+1))/R3 for k in ks_even), expect=False)
check("WRONG index q_{2k+1}=S_k", all(S(k) == q[2*k+1] for k in ks_odd), expect=False)
check("WRONG partial quotients (parities swapped)",
      all(a[n] == (2 if n % 2 else 1) for n in range(1, N + 1)), expect=False)
check("WRONG phi without theta: q_{2k+1}b - (b/(2sqrt3))theta^k = -tau^{k+1}b/(2sqrt3)",
      all(q[2*k+1]*b - (b/(2*R3))*TH**k == -(TAU**(k+1))*b/(2*R3)
          for b in samples for k in range(8)), expect=False)
check("WRONG sign-swapped (e): phi(b)-XI0 in Xi0 iff b+beta0 in Lambda",
      all(in_Xi0(phi(b) - XI0) == in_Lambda(b + B0) for b in grid), expect=False)
check("WRONG claim 6*beta0 not in Lambda", not in_Lambda(6*B0), expect=False)
check("WRONG inequality ||q_{2k}b|| <= ||q_{2k+1}b||",
      all(dist(q[2*k]*b) <= dist(q[2*k+1]*b) for b in samples for k in range(8)), expect=False)

print(f"checks: {len(results)}, as expected: {sum(results)}")
print("scope: finite indices and finite samples only; not a proof")
if all(results):
    print("PROVER_EXACT_CHECK_DONE ALL_AS_EXPECTED")
else:
    print("PROVER_EXACT_CHECK_DONE WITH_FAILURES")
    sys.exit(1)
