# Lemma 0: exact identities in Q[x] and Q+Qe; inequalities via rational enclosure of e and mpmath.iv
from fractions import Fraction as Fr
from math import factorial, comb
from mpmath import iv
iv.dps = 80
fails = []; neg = []
def chk(name, ok):
    print(("PASS " if ok else "FAIL ") + name)
    if not ok: fails.append(name)
def control(name, detected):
    print(("DETECTED " if detected else "MISSED ") + "negative control: " + name)
    if not detected: neg.append(name)
# e enclosure: e in (S, S+ 1/(n!*n)) with S = sum_{i<=n}1/i!
n = 260
S = sum(Fr(1, factorial(i)) for i in range(n + 1))
e_lo, e_hi = S, S + Fr(1, factorial(n) * n)
# polynomials as lists of Fractions
def pmul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return r
def padd(a, b, s=1):
    m = max(len(a), len(b)); a = a + [Fr(0)] * (m - len(a)); b = b + [Fr(0)] * (m - len(b))
    r = [x + s * y for x, y in zip(a, b)]
    while r and r[-1] == 0: r.pop()
    return r
def der(a): return [i * a[i] for i in range(1, len(a))]
def f(j):
    r = [Fr(1)]
    for _ in range(j): r = pmul(r, [Fr(0), Fr(1), Fr(-1)])
    return [c / factorial(j) for c in r]
Jmax = 40
fs = [f(j) for j in range(Jmax + 2)]
def ident(shift):
    return all(padd(der(der(fs[j + 1])), padd(fs[j - 1], [(4 * j + shift) * c for c in fs[j]], -1), -1) == []
               for j in range(1, Jmax + 1))
chk(f"f''_(j+1)=f_(j-1)-(4j+2)f_j, 1<=j<={Jmax} (exact)", ident(2))
control("4j+2 replaced by 4j+1", not ident(1))
chk("f_(j+1), f'_(j+1) vanish at 0 and 1 for j>=1",
    all(sum(p) == 0 and p[0] == 0 for j in range(1, Jmax + 1) for p in (fs[j + 1], der(fs[j + 1]))))
control("f'_1 vanishes at 0 (j=0 boundary)", der(fs[1])[0] != 0)
# moments: int x^n e^x = u + v e ; m_0=(-1,1), m_n = e - n m_(n-1)
mom = [(Fr(-1), Fr(1))]
for k in range(1, 2 * Jmax + 5):
    a, b = mom[-1]; mom.append((-k * a, 1 - k * b))
J = []
for j in range(Jmax + 1):
    J.append((sum(c * mom[i][0] for i, c in enumerate(fs[j])), sum(c * mom[i][1] for i, c in enumerate(fs[j]))))
def seq(x0, x1, N, shift=2):
    r = [x0, x1]
    for j in range(1, N): r.append((4 * j + shift) * r[-1] + r[-2])
    return r
BIG = 100
Q = seq(1, 1, BIG); P = seq(1, 3, BIG)
chk(f"(1.2) Q_j e-P_j=(-1)^j J_j from independent moments, 0<=j<={Jmax} (exact in Q+Qe)",
    all(((-1) ** j * J[j][0], (-1) ** j * J[j][1]) == (-P[j], Q[j]) for j in range(Jmax + 1)))
Qb = seq(1, 1, BIG, 1)
control("(1.2) with recurrence 4j+1", any((-1) ** j * J[j][1] != Qb[j] for j in range(Jmax + 1)))
W = [None] + [P[j] * Q[j - 1] - P[j - 1] * Q[j] for j in range(1, BIG)]
chk("W_1=2, W_(j+1)=-W_j for j<BIG", W[1] == 2 and all(W[j + 1] == -W[j] for j in range(1, BIG - 1)))
chk("(1.3) and monotonicity", all(Q[j] >= 6 ** (j - 1) and Q[j + 1] <= (4 * j + 3) * Q[j] and Q[j + 1] >= Q[j]
    for j in range(1, BIG)) and Q[1] == Q[0])
chk("(1.4) Q_j J_(j-1)+Q_(j-1)J_j=2 exact in Q+Qe, j<=Jmax",
    all((Q[j] * J[j-1][0] + Q[j-1] * J[j][0], Q[j] * J[j-1][1] + Q[j-1] * J[j][1]) == (2, 0) for j in range(1, Jmax + 1)))
def Jenc(j):
    s = (-1) ** j
    v = sorted([s * (Q[j] * e_lo - P[j]), s * (Q[j] * e_hi - P[j])]); return v[0], v[1]
JE = [Jenc(j) for j in range(BIG)]
chk("J_j>0 and strictly decreasing for j<BIG (rigorous enclosure)",
    all(JE[j][0] > 0 for j in range(BIG)) and all(JE[j + 1][1] < JE[j][0] for j in range(BIG - 1)))
chk("2<e<3, J_0>1", e_lo > 2 and e_hi < 3 and JE[0][0] > 1)
# lower bounds
def absL(X, Y):
    v = sorted([X + Y * e_lo, X + Y * e_hi])
    return Fr(0) if v[0] <= 0 <= v[1] else min(abs(v[0]), abs(v[1]))
def jY(Y):
    j = 0
    while not (Y * JE[j][1] <= Fr(1, 2)):
        assert Y * JE[j][0] > Fr(1, 2)  # undecidable case would stop the script
        j += 1
    return j
big = set()
for j in range(2, 70):
    for m in (1, 2, 3): big.add(m * Q[j])
    big.add(Q[j] + Q[j - 1]); big.add(Q[j] - Q[j - 1]); big.add((Q[j] + Q[j - 1]) // 2); big.add((Q[j] - Q[j - 1]) // 2)
big = sorted(b for b in big if b > 0)
Ys = list(range(1, 20001)) + big
def fl(Y): return (Y * e_lo).numerator // (Y * e_lo).denominator
ok15 = okj = okhalf = True; worst = None
for Y in Ys:
    j = jY(Y); okj &= (j >= 1 and Q[j] < 4 * Y)
    a = fl(Y)
    for X in (-a, -a - 1):
        L = absL(X, Y)
        ok15 &= L * 8 * (4 * j + 3) * Y >= 1
        okhalf &= L * 2 * Q[j + 1] >= 1
        t = L * Y
        if worst is None or t < worst[0]: worst = (t, Y, X)
chk(f"j>=1 and Q_j<4|Y| on {len(Ys)} values of Y (up to about 10^{len(str(big[-1]))-1})", okj)
chk("step 5: |L|>=1/(2Q_(j+1))", okhalf)
chk("(1.5)", ok15)
print("smallest tested |X+Ye|*|Y| ~", float(worst[0]), "at Y with", len(str(worst[1])), "digits")
def ivf(x): return iv.mpf(x.numerator) / iv.mpf(x.denominator)
def bound(Y, eps, c): return c * iv.exp(-(1 + eps) * iv.log(iv.mpf(Y)))
sub = list(range(1, 1500)) + big
for num, den in ((1, 100), (1, 10), (1, 1), (10, 1)):
    ep = iv.mpf(num) / den; c = 1 / (120 + 32 / ep)
    ok = ok7 = True
    for Y in sub:
        a = fl(Y); lhs = min(absL(-a, Y), absL(-a - 1, Y))
        ok &= bool(ivf(lhs).a >= bound(Y, ep, c).b)
        ok7 &= bool((iv.mpf(4 * jY(Y) + 3)).b <= ((15 + 4 / ep) * iv.exp(ep * iv.log(iv.mpf(Y)))).a)
    chk(f"Lemma 0 bound, eps={num}/{den} (iv)", ok)
    chk(f"step 7 4j+3<=(15+4/eps)|Y|^eps, eps={num}/{den} (iv)", ok7)
bad = any(ivf(min(absL(-fl(Y), Y), absL(-fl(Y) - 1, Y))).b < bound(Y, iv.mpf(1), iv.mpf(1)).a for Y in sub)
control("c_1 replaced by 1", bool(bad))
chk("c_1=1/152 (exact)", Fr(1) / (120 + 32) == Fr(1, 152))
chk("log2<1, log6>1 (iv)", iv.log(2).b < 1 and iv.log(6).a > 1)
print("SUMMARY fails:", fails, " missed controls:", neg)
