# R11 skeptic audit, N2 arithmetic lower bound.
# Claim checked: for 0!=P in Z[x], deg P<=n: max_[0,1]|P| >= s0^(-n).  If also P>=0: int P >= s0^(-n)/(n+1)^2,
# so Lambda(P) >= 3 s0^(-n)/(n+1)^2.  With psi(N)=log d_N >= A N - ..., A>log s0: d_(n-1) Lambda(P) -> infinity.
# The general proof is on paper; this file checks its finite ingredients (category 4) and certifies constants (iv).
from fractions import Fraction as F
from math import gcd, comb
import mpmath as mp
from mpmath import iv
iv.dps = 40; mp.mp.dps = 40
def mul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i+j] += x*y
    return r
def add(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(n)]
def ev(P, x):
    r = 0
    for c in reversed(P): r = r*x+c
    return r
def step(Q, num, den):                # den^m * Q(num/den)
    m = len(Q)-1; r = [0]; dp = [[1]]; np_ = [[1]]
    for _ in range(m): dp.append(mul(dp[-1], den)); np_.append(mul(np_[-1], num))
    for j, c in enumerate(Q): r = add(r, [c*t for t in mul(np_[j], dp[m-j])])
    while r[-1] == 0: r.pop()
    return r
num, den = [0, 1, -1], [1, -3, 3]     # u(x)=x(1-x)/(1-3x+3x^2)
Qs = [[-1, 2]]
for k in range(7): Qs.append(step(Qs[-1], num, den))
print("[1] Q_0=2x-1, Q_(k+1)=D^(2^k) Q_k(u): degree, a_(k+1)=3^(2^k)Q_k(-1/3), 2^k sign changes in (0,1)")
def changes(Q, M):
    N = 1 << M; c = 0; last = None
    for t in range(N+1):
        # exact integer evaluation of N^deg * Q(t/N)
        r = 0; p = 1
        d = len(Q)-1
        r = 0
        for j in range(d, -1, -1): r = r*t+Q[j]*(N**(d-j))
        s = (r > 0)-(r < 0)
        if s:
            if last is not None and s != last: c += 1
            last = s
    return c
for k, Q in enumerate(Qs):
    lead = True if k == 0 else (F(Q[-1]) == 3**(2**(k-1))*ev(Qs[k-1], F(-1, 3)))
    ch = changes(Q, min(7+k, 11)) if k <= 5 else None
    print("  k=%d deg=%d (%s) lead ok=%s sign changes=%s |a_k|^(1/2^k)=%s" % (k, len(Q)-1, len(Q)-1 == 2**k, lead, ch, mp.nstr(mp.mpf(abs(Q[-1]))**(mp.mpf(1)/2**k), 12)))
print("  orbit of 1/2 under u:", end=" ")
x = F(1, 2); orb = [x]
for _ in range(3): x = x*(1-x)/(1-3*x+3*x*x); orb.append(x)
print(orb, "=> never returns to 1/2, so Q_j,Q_k (j!=k) share no root")
def gcd_deg_mod(a, b, p):
    a = [c % p for c in a]; b = [c % p for c in b]
    def tr(z):
        while z and z[-1] == 0: z.pop()
        return z
    a, b = tr(a), tr(b)
    while b:
        iv_ = pow(b[-1], -1, p)
        while len(a) >= len(b):
            q = a[-1]*iv_ % p; s = len(a)-len(b)
            for i, c in enumerate(b): a[i+s] = (a[i+s]-q*c) % p
            tr(a)
            if not a: break
        a, b = b, a
    return len(a)-1
p = 2**61-1
print("  pairwise gcd degrees mod 2^61-1 (k<=7), lead coeffs nonzero mod p:",
      set(gcd_deg_mod(Qs[i], Qs[j], p) for i in range(8) for j in range(i)), all(Q[-1] % p for Q in Qs))
print("  NEG control: gcd(Q_3, Q_3*(x^2+1)) degree mod p =", gcd_deg_mod(mul(Qs[3], [1, 0, 1]), Qs[3], p), "(coprimality test detects a common factor)")
# run 1 (audit_n2_bound.run1_control_failed.out): the wrong map 2x(1-x)/D still pulled (0,1) back into (0,1),
# so it was not a control, and the "rejected" text was hard-coded.  Replaced by a map whose image misses 1/2.
b2 = step([-1, 2], [0, 1, -1], [1])
ch = changes(b2, 10)
print("  NEG control: map x(1-x) (image [0,1/4]): deg", len(b2)-1, "sign changes in (0,1):", ch, "| all roots in (0,1)?", ch == len(b2)-1)

print("[2] constants (outward rounded)")
y = iv.mpf(-1)/3; s = iv.log(3); K = 80
for j in range(K):
    Dy = 1-3*y+3*y*y; s += iv.log(Dy)/iv.mpf(2)**(j+1); y = y*(1-y)/Dy
s += iv.mpf([0, 1])/iv.mpf(2)**K       # tail <= 2^-K log D(y_K), and D(y_K)<e
logs0 = s/2
A = iv.log(2)/2+iv.log(3)/3+iv.log(5)/5-iv.log(30)/30
print("  log s0 in [%s, %s], s0 ~ %s" % (mp.nstr(mp.mpf(logs0.a), 15), mp.nstr(mp.mpf(logs0.b), 15), mp.nstr(mp.exp(mp.mpf(logs0.a)), 12)))
print("  Chebyshev A in [%s, %s]; A-log s0 >= %s ; A > log s0: %s ; log 2 > log s0 (cheap bound d_n>=2^(n-1) enough?): %s"
      % (mp.nstr(mp.mpf(A.a), 15), mp.nstr(mp.mpf(A.b), 15), mp.nstr(mp.mpf(A.a-logs0.b), 8), A.a > logs0.b, iv.log(2).a > logs0.b))
print("  required saving against d_(n-1)=e^((1+o(1))n) [uses PNT]: e^(theta n), theta=1-log s0 ~", mp.nstr(1-mp.mpf(logs0.b), 8))
h = lambda t: t-t//2-t//3-t//5+t//30
print("  h(t) values over one period 0..29:", sorted(set(h(t) for t in range(30))), "| h(t+30)=h(t):", all(h(t+30) == h(t) for t in range(300)))
print("  NEG control without the /30 term:", sorted(set(t-t//2-t//3-t//5 for t in range(90))))

print("[3] uniform bound for d_(n-1) Lambda(P), all n>=3")
# psi(N) >= A(N-29) - log(2 pi N)/2 - 1/36 for N>=30 (Stirling with remainder 0<r<1/(12m), m=floor(N/30))
def f(n):  # lower bound for log of 3 d_(n-1) s0^-n /(n+1)^2 from the explicit inequality
    N = n-1
    return iv.log(3)+A*(N-29)-iv.log(2*iv.pi*N)/2-iv.mpf(1)/36-n*logs0-2*iv.log(n+1)
from math import isqrt
NM = 4000
sv = bytearray([1])*(NM+1); psi = [iv.mpf(0)]*(NM+1); inc = {}
for q in range(2, NM+1):
    if sv[q]:
        for t in range(q*q, NM+1, q): sv[t] = 0
        w = q
        while w <= NM: inc[w] = q; w *= q
cur = iv.mpf(0); okpsi = True
for N in range(1, NM+1):
    if N in inc: cur = cur+iv.log(inc[N])
    psi[N] = cur
    if N >= 30: okpsi &= cur.a >= (A*(N-29)-iv.log(2*iv.pi*N)/2-iv.mpf(1)/36).b
print("  explicit psi lower bound holds for 30<=N<=%d: %s" % (NM, okpsi))
best = None
for n in range(3, NM+1):
    b1 = iv.mpf(3)/(n*(n+1)); b2 = iv.exp(iv.log(3)+psi[n-1]-n*logs0-2*iv.log(n+1))
    v = max(b1.a, b2.a)
    if best is None or v < best[0]: best = (v, n)
print("  min over 3<=n<=%d of max(3/(n(n+1)), 3 d_(n-1) s0^-n/(n+1)^2) >= %s at n=%d" % (NM, mp.nstr(mp.mpf(best[0]), 8), best[1]))
fn = f(NM); der = A-logs0-iv.mpf(1)/(2*(NM-1))-iv.mpf(2)/(NM+1)
print("  n>%d: log-bound f(%d) >= %s, f' >= %s >0 and increasing => stays above" % (NM, NM, mp.nstr(mp.mpf(fn.a), 8), mp.nstr(mp.mpf(der.a), 8)))

print("[4] spot checks of max|P|>=s0^-n and max P<=(n+1)^2 int P")
fac = [[0, 1], [1, -1], [-1, 2], [1, -5, 5], [1, -6, 6, 0][:3]]
viol = 0; tests = 0; worst = None; viol2 = 0
for a in range(0, 13, 2):
    for c in range(0, 7, 2):
        for d in range(0, 5, 2):
            P = [1]
            for _ in range(a): P = mul(P, [0, 1, -1])
            for _ in range(c): P = mul(P, [-1, 2])
            for _ in range(d): P = mul(P, [1, -5, 5])
            n = len(P)-1
            if n == 0: continue
            g = max(abs(ev(P, F(t, 240))) for t in range(241))   # exact lower estimate of the max
            lo = iv.mpf(g.numerator)/iv.mpf(g.denominator); rate = -iv.log(lo)/n
            tests += 1
            if not lo.a >= iv.exp(-n*logs0).b: viol += 1
            if worst is None or rate.b > worst[0]: worst = (rate.b, (a, c, d))
            I = sum(F(q, k+1) for k, q in enumerate(P))
            if g > (n+1)**2*I: viol2 += 1
print("  tests", tests, "| sup violations", viol, "| L1 violations", viol2, "| largest -log(max)/n =", mp.nstr(mp.mpf(worst[0]), 8), worst[1], "< log s0")
n = 10; T0, T1 = [1], [-1, 2]
for _ in range(n-1): T0, T1 = T1, add([2*t for t in mul([-1, 2], T1)], [-t for t in T0])
print("  NEG control (rational coefficients): monic shifted Chebyshev deg 10, max=2^-19 =", 2.0**-19, "< s0^-10 =", mp.nstr(mp.exp(-10*mp.mpf(logs0.b)), 6), "| leading coeff of T*_10 =", T1[-1], "=2^19:", T1[-1] == 2**19)
print("  NEG control (constant 1 instead of (n+1)^2): P=x^4: max 1 <= int = 1/5 ?", F(1) <= F(1, 5))

print("[5] diagnostic only, no asymptotic claim; size of the true multiplier: 4 int P/(1+x^2)=m+u*pi with P=(x(1-x))^(4k) (pi-part only, no e-condition)")
def lcm1(n):
    r = 1
    for k in range(1, n+1): r = r*k//gcd(r, k)
    return r
for k in (2, 5, 10, 20):
    P = [0]*(4*k)+[(-1)**j*comb(4*k, j) for j in range(4*k+1)]
    R = P[:]; S = [0]*(len(P)-2)
    for j in range(len(P)-1, 1, -1): S[j-2] = R[j]; R[j-2] -= R[j]; R[j] = 0
    u, v = R[0], R[1]; m = 4*sum(F(c, j+1) for j, c in enumerate(S))
    q = m.denominator; X, Y = m.numerator, q*u; gg = gcd(X, Y)
    n = 8*k
    print("  k=%d n=%d v=%d: log(d_(n-1))/n=%.4f  log(q_int)/n=%.4f  log(q_int/gcd)/n=%.4f  vs log s0=%.4f" %
          (k, n, v, float(mp.log(lcm1(n-1)))/n, float(mp.log(q))/n, float(mp.log(mp.mpf(q)/gg))/n, float(mp.mpf(logs0.a))))
