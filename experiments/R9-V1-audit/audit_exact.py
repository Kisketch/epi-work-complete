"""R9-V1 Step 4 audit, exact checks only (int/Fraction in Q(sqrt3); no floats).
Finite evidence (category 4); it does not prove the limsup statements for all real beta.
Does not import or read any other project file."""
from fractions import Fraction as F
from math import isqrt
import random, sys

class Q3:                      # a + b*sqrt3
    __slots__ = ("a", "b")
    def __init__(s, a, b=0): s.a, s.b = F(a), F(b)
    def _c(o): return o if isinstance(o, Q3) else Q3(o)
    def __add__(s, o): o = Q3._c(o); return Q3(s.a+o.a, s.b+o.b)
    def __neg__(s): return Q3(-s.a, -s.b)
    def __sub__(s, o): return s + (-Q3._c(o))
    def __mul__(s, o): o = Q3._c(o); return Q3(s.a*o.a+3*s.b*o.b, s.a*o.b+s.b*o.a)
    __radd__ = __add__; __rmul__ = __mul__
    def inv(s):
        n = s.a*s.a-3*s.b*s.b; return Q3(s.a/n, -s.b/n)
    def __truediv__(s, o): return s*Q3._c(o).inv()
    def __eq__(s, o): o = Q3._c(o); return s.a == o.a and s.b == o.b
    def sign(s):
        sa, sb = (s.a > 0)-(s.a < 0), (s.b > 0)-(s.b < 0)
        if sa == sb or sb == 0: return sa
        if sa == 0: return sb
        d = s.a*s.a-3*s.b*s.b
        return sa if d > 0 else sb
    def __le__(s, o): return (s-o).sign() <= 0
    def __abs__(s): return -s if s.sign() < 0 else s
    def floor(s):
        D = s.a.denominator*s.b.denominator
        A, B = int(s.a*D), int(s.b*D)
        r = isqrt(3*B*B) if B >= 0 else -isqrt(3*B*B)-1
        m = (A+r)//D
        while (s-m).sign() < 0: m -= 1
        while (s-(m+1)).sign() >= 0: m += 1
        return m
    def norm(s):               # distance to nearest integer
        f = s-s.floor(); g = Q3(1)-f
        return f if f <= g else g

def pw(x, n):
    r = Q3(1)
    for _ in range(n): r = r*x
    return r
R3 = Q3(0, 1); TH = Q3(2, 1); TAU = Q3(2, -1)
C = TH/(2*R3); B0 = Q3(F(1, 2), F(-1, 6)); XB = Q3(F(1, 12), F(1, 12))
isL = lambda y: y.a.denominator == 1 and y.b.denominator == 1
isX0 = lambda x: isL(2*R3*x)

fails, ncs = 0, []
def ok(name, cond, n):
    global fails
    good = bool(cond) and n > 0
    fails += not good
    print(f"{'PASS' if good else 'FAIL'}  {name}  (effective n={n})")
def nc(name, caught, info=""):
    global fails
    ncs.append(bool(caught)); fails += not caught
    print(f"{'CAUGHT' if caught else 'MISSED'}  NC: {name} {info}")

# 1. continued fraction: integer algorithm for sqrt(D), independent of the proof's argument
def cf(D, N):
    a0 = isqrt(D); m, d, a = 0, 1, a0; out = [a]
    for _ in range(N):
        m = d*a-m; d = (D-m*m)//d; a = (a0+m)//d; out.append(a)
    return out
KM = 60; N = 2*KM+3
a = cf(3, N)
pat = [1]+[1 if n % 2 else 2 for n in range(1, N+1)]
ok("CF of sqrt3 matches (4.1)", a == pat, len(a))
nc("CF of sqrt2 against the same pattern", cf(2, N) != pat)

p = {-1: 1, 0: a[0]}; q = {-1: 0, 0: 1}
for n in range(N):
    p[n+1] = a[n+1]*p[n]+p[n-1]; q[n+1] = a[n+1]*q[n]+q[n-1]
P = [pw(TH, j) for j in range(KM+3)]; T = [pw(TAU, j) for j in range(KM+3)]
K = range(KM+1)

# 2. closed forms, adjacent relation, delta
ok("(5.2) q,p odd", all(Q3(q[2*k+1]) == (P[k+1]-T[k+1])/(2*R3) and Q3(p[2*k+1]) == (P[k+1]+T[k+1])/2 for k in K), len(K))
ok("(5.3) q,p even", all(Q3(q[2*k]) == (Q3(1,1)*P[k]+Q3(-1,1)*T[k])/(2*R3) and Q3(p[2*k]) == (Q3(1,1)*P[k]-Q3(-1,1)*T[k])/2 for k in K), len(K))
ok("(5.4) q_2k=q_2k+1-q_2k-1, k>=0", all(q[2*k] == q[2*k+1]-q[2*k-1] for k in K), len(K))
dl = lambda n: Q3(q[n])*abs(Q3(-p[n], q[n]))
ok("delta odd formula and >0", all(dl(2*k+1) == (Q3(1)-T[k+1]*T[k+1])/(2*R3) and dl(2*k+1).sign() > 0 for k in K), len(K))
ok("delta even formula and >0", all(dl(2*k) == (Q3(1)+T[k]*T[k]*TAU)/R3 and dl(2*k).sign() > 0 for k in K), len(K))
ok("signs: odd q*sqrt3-p=-tau^(k+1), even=(sqrt3-1)tau^k", all(Q3(-p[2*k+1], q[2*k+1]) == -T[k+1] and Q3(-p[2*k], q[2*k]) == Q3(-1,1)*T[k] for k in K), len(K))
nc("delta even with exponent 2k instead of 2k+1", any(dl(2*k) != (Q3(1)+T[k]*T[k])/R3 for k in K))

# 3. (a): both sides are linear in beta, so checking the coefficient covers every real beta for each k
def coef(c, e, n): return all(Q3(q[n(k)])-c*P[e(k)] == -(T[k+1]/(2*R3)) for k in K)
ok("(a) coefficient q_2k+1 - c*theta^k = -tau^(k+1)/(2sqrt3)", coef(C, lambda k: k, lambda k: 2*k+1), len(K))
nc("(a) theta missing from phi", not coef(Q3(1)/(2*R3), lambda k: k, lambda k: 2*k+1))
nc("(a) parity shift: q_2k paired with theta^k", not coef(C, lambda k: k, lambda k: 2*k))
nc("(a) exponent shift: theta^(k+1)", not coef(C, lambda k: k+1, lambda k: 2*k+1))

# 4. beta=(r+s*sqrt3)/m: q_n*beta = (r*q_n+s*p_n)/m + (s/m)(q_n*sqrt3-p_n), and the last term -> 0.
#    (p_n,q_n) mod m is purely periodic, so each parity limsup is the exact maximum over a period.
def branch(r, s, m):
    nz = lambda x: F(min(x % m, -x % m), m)
    p0, q0, p1, q1 = 1 % m, 0, 1 % m, 1 % m     # (p_-1,q_-1,p_0,q_0) mod m
    st = (p0, q0, p1, q1); E = O = F(0)
    while True:
        E = max(E, nz(r*q1+s*p1))
        p2, q2 = p1+p0, q1+q0; O = max(O, nz(r*q2+s*p2))
        p3, q3 = 2*p2+p1, 2*q2+q1
        p0, q0, p1, q1 = p2 % m, q2 % m, p3 % m, q3 % m
        if (p0, q0, p1, q1) == st: return E, O
tot = viol = zero = strict = one = 0
for m in range(1, 25):
    for r in range(m):
        for s in range(m):
            E, O = branch(r, s, m); tot += 1
            viol += E > 2*O; zero += O == 0; strict += 0 < E < 2*O; one += E > O
ok("(b)/(c) periodic classes m<=24: even max <= 2*odd max", viol == 0, tot)
print(f"      classes with odd max 0: {zero}; with 0<even<2*odd: {strict}; with even>odd: {one}")
ok("zero case present", zero > 0, zero)
nc("(b) with factor 1 in place of 2 (even max <= odd max)", one > 0, f"violations={one}")
E, O = branch(3, -1, 6); print(f"      beta_0: even max={E}, odd max={O}, K/sqrt3={max(E, 2*O)}")

rng = random.Random(20261129); S = []
for _ in range(40):
    m = rng.randint(1, 30); S.append(Q3(F(rng.randint(-60, 60), m), F(rng.randint(-60, 60), m)))
S += [Q3(0), B0, -B0, Q3(5, -7)]
KS = range(13); n1 = bad1 = n2 = bad2 = single = n3 = bad3 = 0
for be in S:
    xi = C*be; nm = lambda n: (Q3(q[n])*be).norm()
    for k in KS:
        n1 += 1; bad1 += not (abs(nm(2*k+1)-(xi*P[k]).norm()) <= abs(be)*T[k+1]/(2*R3))
        n2 += 1; bad2 += not (nm(2*k) <= nm(2*k+1)+nm(2*k-1))
        single += not (nm(2*k) <= nm(2*k+1))
ok("(a) | ||q_2k+1 b||-||xi theta^k|| | <= |b|tau^(k+1)/(2sqrt3)", bad1 == 0, n1)
ok("(9.1) exact triangle bound incl. k=0", bad2 == 0, n2)
nc("(9.1) with the q_2k-1 term dropped", single > 0, f"violations={single}")
for u in range(-4, 5):
    for v in range(-4, 5):
        for n in range(12):
            n3 += 1; bad3 += not ((Q3(q[n])*Q3(v, u)).norm() <= abs(Q3(u)*Q3(-p[n], q[n])))
ok("(c) Lambda: ||q_n b|| <= |u||q_n sqrt3-p_n|", bad3 == 0, n3)

# 5. (d),(e): decide both sides independently from coordinates, separately for each sigma
G = [Q3(F(i, 12), F(j, 12)) for i in range(-24, 25) for j in range(-24, 25)]
def cmpD(c): return sum(isX0(c*y) != isL(y) for y in G)
def cmpE(c, sg, flip=1): return sum(isX0(c*y-Q3(sg)*XB) != isL(y-Q3(flip*sg)*B0) for y in G)
inX = lambda x: isX0(x-XB) or isX0(x+XB)
inB = lambda y: isL(y-B0) or isL(y+B0)
def cmpU(c): return sum(inX(c*y) != inB(y) for y in G)
pos = [sum(isL(y) for y in G), sum(isL(y-B0) for y in G), sum(isL(y+B0) for y in G)]
ok("(d) both directions", cmpD(C) == 0 and 0 < pos[0] < len(G), len(G))
for sg, ps in ((1, pos[1]), (-1, pos[2])):
    ok(f"(e) sigma={sg:+d} both directions (positives={ps})", cmpE(C, sg) == 0 and 0 < ps < len(G), len(G))
print(f"      members of Lambda: {pos[0]}")
ok("(12.1) phi(beta_0)=(1+sqrt3)/12 exactly", C*B0 == XB, 1)
lat = [(u, v) for u in range(-10, 11) for v in range(-10, 11)]
ok("(11.2) theta and tau on u*sqrt3+v", all(TH*Q3(v, u) == Q3(3*u+2*v, 2*u+v) and TAU*Q3(v, u) == Q3(2*v-3*u, 2*u-v) for u, v in lat), len(lat))
for sg in (1, -1):
    mm = cmpE(C, sg, -1); nc(f"(e) sigma negated, sigma={sg:+d}", mm > 0, f"mismatches={mm}")
c0 = Q3(1)/(2*R3)
for sg in (1, -1):
    mm = cmpE(c0, sg); nc(f"(e) theta missing, sigma={sg:+d}", mm > 0, f"mismatches={mm}")
print(f"      INFO theta missing: (d) mismatches={cmpD(c0)}, union-only (e) mismatches={cmpU(c0)}, "
      f"(e) with sigma swapped mismatches={cmpE(c0, 1, -1)},{cmpE(c0, -1, -1)}")

# 6. (f): difference tests plus direct overlap counts on both sides
ok("(f) beta_0, -beta_0, 2beta_0 not in Lambda", not (isL(B0) or isL(-B0) or isL(2*B0)), 3)
ok("(f) XB, -XB, 2XB not in Xi_0", not (isX0(XB) or isX0(-XB) or isX0(2*XB)), 3)
ok("(f) no grid point lies in two beta-side cosets", all(isL(y)+isL(y-B0)+isL(y+B0) <= 1 for y in G), sum(pos))
XG = [C*y for y in G]
hit = sum(isX0(x) or inX(x) for x in XG)
ok("(f) no image point lies in two Xi-side cosets", all(isX0(x)+isX0(x-XB)+isX0(x+XB) <= 1 for x in XG), hit)
nc("(f) 2*beta not in Lambda test on beta=1/2", isL(2*Q3(F(1, 2))))

print(f"negative controls caught: {sum(ncs)}/{len(ncs)}; failures: {fails}")
print("AUDIT_EXACT COMPLETE" if fails == 0 else "AUDIT_EXACT COMPLETE WITH FAILURES")
sys.exit(fails != 0)
