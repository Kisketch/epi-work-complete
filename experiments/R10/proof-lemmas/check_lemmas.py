"""R10-lemmas 的有限检验（类别 4；不能代替证明）。
用法（在仓库根目录）：python3 experiments/R10/proof-lemmas/check_lemmas.py
精确部分用 int/Fraction，e 用有理区间包住；标“高精度浮点”的部分用 mpmath（非区间算术）。
NC = 负对照：故意改错后应检出至少一次失败。
"""
from fractions import Fraction as Fr
from math import gcd, factorial, comb, isqrt
import mpmath as mp

mp.mp.dps = 120
fails = 0


def report(name, bad, total):
    global fails
    if bad:
        fails += 1
    print(f"[{'OK' if bad == 0 else 'FAIL'}] {name}: 不满足 {bad} / 检验 {total}")


def nc(name, bad, total):
    global fails
    if bad == 0:
        fails += 1
    print(f"[{'NC-detected' if bad else 'NC-NOT-DETECTED'}] {name}: 不满足 {bad} / 检验 {total}")


# e 的有理区间：0 < e - sum_{i<=n} 1/i! < 2/(n+1)!
n_e = 120
Elo = sum(Fr(1, factorial(i)) for i in range(n_e + 1))
Ehi = Elo + Fr(2, factorial(n_e + 1))


def abs_lo(X, Y):
    """|X+Ye| 的严格下界。"""
    a, b = X + Y * Elo, X + Y * Ehi
    lo, hi = min(a, b), max(a, b)
    if lo > 0:
        return lo
    if hi < 0:
        return -hi
    return Fr(0)


def abs_hi(X, Y):
    return max(abs(X + Y * Elo), abs(X + Y * Ehi))


print("== 引理 0 ==")
Qc, Pc = [1, 1], [1, 3]
for j in range(1, 30):
    Qc.append((4 * j + 2) * Qc[j] + Qc[j - 1])
    Pc.append((4 * j + 2) * Pc[j] + Pc[j - 1])


def poly_mul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for k, y in enumerate(b):
            r[i + k] += x * y
    return r


def fj(j):
    r = [Fr(1)]
    for _ in range(j):
        r = poly_mul(r, [Fr(0), Fr(1), Fr(-1)])
    return [x / factorial(j) for x in r]


def ode_bad(shift):
    bad = 0
    for j in range(1, 13):
        up = fj(j + 1)
        dd = [k * (k - 1) * up[k] for k in range(2, len(up))]
        lo, mid = fj(j - 1), fj(j)
        rhs = [(lo[k] if k < len(lo) else 0) - (4 * j + 2 + shift) * (mid[k] if k < len(mid) else 0)
               for k in range(len(dd))]
        bad += dd != rhs
    return bad


report("f_{j+1}''=f_{j-1}-(4j+2)f_j, 1<=j<=12", ode_bad(0), 12)
nc("同上，4j+2 改为 4j+3", ode_bad(1), 12)
report("|P_j Q_{j-1}-P_{j-1}Q_j|=2", sum(abs(Pc[j] * Qc[j - 1] - Pc[j - 1] * Qc[j]) != 2 for j in range(1, 30)), 29)
report("Q_j>=6^{j-1}, Q_{j+1}<=(4j+3)Q_j (1<=j<=28)",
       sum(not (Qc[j] >= 6 ** (j - 1) and Qc[j + 1] <= (4 * j + 3) * Qc[j]) for j in range(1, 29)), 28)
report("(-1)^j(Q_j e-P_j)>0 且严格递减 (0<=j<=25)",
       sum(not (min((-1) ** j * (Qc[j] * Elo - Pc[j]), (-1) ** j * (Qc[j] * Ehi - Pc[j])) > abs_hi(-Pc[j + 1], Qc[j + 1])
                and abs_lo(-Pc[j + 1], Qc[j + 1]) > 0) for j in range(26)), 26)

YM = 20000
cnt = bad_sharp = bad1 = bad_c = 0
for Y in range(1, YM + 1):
    j = 0
    while abs_hi(-Pc[j], Qc[j]) * Y > Fr(1, 2):
        j += 1
    f = (Y * Elo).__floor__()
    for X in (-f, -f - 1):
        cnt += 1
        lo = abs_lo(X, Y)
        bad_sharp += not (lo * 8 * (4 * j + 3) * Y >= 1)
        bad1 += not (lo * 152 * Y * Y >= 1)        # eps=1
        bad_c += not (lo * 2 * Y >= 1)              # 负对照
report(f"|X+Ye|>=1/(8(4j+3)Y), 1<=Y<={YM}, 最近的两个 X", bad_sharp, cnt)
report("|X+Ye|>=Y^{-2}/152（eps=1，c_1=1/(120+32)=1/152）", bad1, cnt)
nc("|X+Ye|>=1/(2Y)", bad_c, cnt)
badl, tot = 0, 0
for eps in (mp.mpf(1) / 10, mp.mpf(1) / 4, mp.mpf(1) / 2, mp.mpf(1), mp.mpf(3)):
    for Y in [1, 2, 3, 5, 7, 10 ** 2, 10 ** 5, 10 ** 20, 10 ** 60]:
        tot += 1
        j_max = 1 + mp.log(4 * Y) / mp.log(6)
        badl += not (4 * j_max + 3 <= (15 + 4 / eps) * mp.mpf(Y) ** eps)
report("4j+3<=(15+4/eps)Y^eps 的放缩（高精度浮点）", badl, tot)

print("== T2 的恒等式与核 ==")
bad = tot = 0
for a in range(-6, 7):
    for b in range(1, 6):
        tot += 1
        bad += (b * (-a) + a * b, b * (b - b)) != (0, 0)
report("(-a,b,b) 在核中", bad, tot)
badk = totk = badwrong = 0
for a in range(-4, 5):
    for b in range(1, 5):
        for A in range(-8, 9):
            for B in range(-4, 5):
                for C in range(-4, 5):
                    inker = (b * A + a * C == 0) and (b * (B - C) == 0)
                    par = (A * b == -a * C) and (B == C)       # (A,B,C)=(C/b)(-a,b,b)
                    wrong = (A * b == a * C) and (B == C)
                    totk += 1
                    badk += inker != par
                    badwrong += inker != wrong
report("核 = Q(-a,b,b) 与整向量的交", badk, totk)
nc("核改为 Q(a,b,b)", badwrong, totk)

print("== R10-A ==")
# 只检验整性计算、尾项恒等式和两个界：取任意 Q，D 取 q_0..q_{M-1} 的公分母。
# 没有构造满足消失条件的 P,S,G，因此不检验“由消失条件得到 D q_k 为整数”这一步，也不检验引理的结论。
import random
rnd = random.Random(20261129)
bad = tot = badnc = 0
for z0 in (Fr(1), Fr(-1), Fr(1, 2), Fr(3, 2), Fr(-5, 3)):
    b = z0.denominator
    beta = 1 / z0
    for _ in range(30):
        d = rnd.randint(0, 6)
        M = d + rnd.randint(1, 8)
        Q = [rnd.randint(-9, 9) for _ in range(d)] + [rnd.choice([-3, -1, 1, 2])]
        q = [sum(Q[j] * beta ** (k - j) / factorial(k - j) for j in range(min(d, k) + 1)) for k in range(M)]
        D = 1
        for x in q:
            D = D * x.denominator // gcd(D, x.denominator)
        Lx = M - 1
        X = D * Fr(b) ** Lx * sum(Q[j] * z0 ** j for j in range(d + 1))
        Yv = -D * Fr(b) ** Lx * sum(q[k] * z0 ** k for k in range(M))
        E = D * b ** Lx * max(abs(x) for x in Q) * (d + 1) * max(Fr(1), abs(z0)) ** d
        tot += 1
        ok = X.denominator == 1 and Yv.denominator == 1 and abs(X) <= E
        hi = max(abs(X * Elo + Yv), abs(X * Ehi + Yv))
        bad += not (ok and hi * factorial(M - d) <= Elo * E)
        badnc += not (hi * 100 * factorial(M - d + 2) <= Elo * E)
report("X,Y 为整数，|X|<=E，|Xe+Y|<=eE/(M-d)!", bad, tot)
nc("余项界改为 eE/(100(M-d+2)!)", badnc, tot)
Ns = list(range(2, 200)) + [10 ** k for k in range(3, 13)]


def step_bad(c):
    r = 0
    for N in Ns:
        x = c * N / mp.log(N)
        m = mp.ceil(x)
        r += not (mp.loggamma(m + 1) >= c * mp.mpf(N) / 2)
    return r


report("log m!>=cN/2，m=ceil(cN/log N)，c=e（高精度浮点）", step_bad(mp.e), len(Ns))
nc("同上，c=1/10", step_bad(mp.mpf(1) / 10), len(Ns))

print("== R10-G ==")
bad = tot = badnc = 0
for B in range(1, 31):
    for C in range(1, 31):
        g = gcd(B, C)
        for u in range(-35, 36):
            for v in (u * B // C,) if u * B % C == 0 else ():
                tot += 1
                bad += not (u % (C // g) == 0 and v == (u // (C // g)) * (B // g))
        for A, A1 in ((3, 5), (-7, 2)):
            tot += 1
            bad += not ((A * C + A1 * B) % g == 0 and (C // g) * B == B * C // g == (B // g) * C
                        and (C // g) * A + (B // g) * A1 == (A * C + A1 * B) // g)
            badnc += not ((C // g) * A + (B // g) * A1 == (A * B + A1 * C) // g)
report("uB=vC 的解与合成公式", bad, tot)
nc("常数项改为 (AB+A'C)/g", badnc, 1800)
bad = tot = badnc = 0
for t in range(1, 21):
    tau = Fr(t, 20)
    for e1 in range(1, 41):
        eps = Fr(e1, 20)
        diff = (1 - tau) / 2 - (1 - tau - tau * eps) / (2 + eps)
        tot += 1
        bad += not (diff == eps * (1 + tau) / (2 * (2 + eps)) and diff <= eps / 2)
        badnc += not (diff <= eps / 8)
report("指数差 = eps(1+tau)/(2(2+eps)) <= eps/2", bad, tot)
nc("指数差 <= eps/8", badnc, tot)
bad = tot = badnc = 0
for num, den in ((355, 113), (1264, 465), (1, 7), (577, 408), (12345, 6789)):
    al = Fr(num, den)
    for T in range(1, 61):
        dist = min(abs(t * al - round(t * al)) for t in range(1, T + 1))
        tot += 1
        bad += dist > Fr(1, T + 1)
        badnc += dist > Fr(1, 4 * (T + 1))
report("Dirichlet 1/(T+1)（有理 alpha）", bad, tot)
nc("Dirichlet 界改为 1/(4(T+1))", badnc, tot)

print("== pi 无理性证明中的整性 ==")
bad = tot = badnc = 0
for p, q in ((22, 7), (355, 113), (3, 1), (25, 8)):
    for n in range(1, 6):
        f = [Fr(0)] * n + [Fr(comb(n, i) * p ** (n - i) * (-q) ** i, factorial(n)) for i in range(n + 1)]
        x0 = Fr(p, q)
        for k in range(2 * n + 1):
            d0 = factorial(k) * f[k]
            dp = sum(Fr(factorial(i), factorial(i - k)) * f[i] * x0 ** (i - k) for i in range(k, 2 * n + 1))
            tot += 1
            bad += not (d0.denominator == 1 and dp == (-1) ** k * d0)
            badnc += dp != d0
report("f^{(k)}(0) 为整数，f^{(k)}(p/q)=(-1)^k f^{(k)}(0)", bad, tot)
nc("去掉符号 (-1)^k", badnc, tot)

print("== C-3 ==")
K = 60
s = []
re, im = 1, 0
for k in range(K + 1):
    s.append(im)
    re, im = -re - im, re - im     # 乘以 -1+i
Fc = [Fr(0)] + [Fr(4 * s[k], k * factorial(k)) for k in range(1, K + 1)]


def odeF(c1):
    """z F''' + (2+2z)F'' + (c1+2z)F' 的系数（可由前 K 项确定的阶数）。"""
    r = 0
    for m in range(0, K - 2):
        v = (m + 2) * (m + 1) * m * Fc[m + 2] if m >= 1 else Fr(0)
        v += 2 * (m + 2) * (m + 1) * Fc[m + 2]
        v += 2 * (m + 1) * m * Fc[m + 1] if m >= 1 else 0
        v += c1 * (m + 1) * Fc[m + 1]
        v += 2 * m * Fc[m] if m >= 1 else 0
        r += v != 0
    return r


report("zF'''+(2+2z)F''+(2+2z)F'=0 的系数", odeF(2), K - 2)
nc("2F' 改为 3F'", odeF(3), K - 2)
bad = tot = 0
l = 1
prim = 1
badP = badL = badsmall = 0
LM = 3000
sieve = [True] * (LM + 1)
for p in range(2, isqrt(LM) + 1):
    if sieve[p]:
        for x in range(p * p, LM + 1, p):
            sieve[x] = False
for n in range(1, LM + 1):
    l = l * n // gcd(l, n)
    if n >= 2 and sieve[n]:
        prim *= n
    badP += prim > 4 ** n
    badL += l > 16 ** n
    badsmall += l > 2 ** n
    if n <= K:
        tot += 1
        bad += not (all((l * factorial(j) * Fc[j]).denominator == 1 for j in range(1, n + 1))
                    and (factorial(n) * Fc[n]) ** 2 <= Fr(16 * 2 ** n))
report("|a_k|^2<=16*2^k 且 lcm(1..k) 清 a_0..a_k 的分母", bad, tot)
report(f"素数积 <= 4^n, 1<=n<={LM}", badP, LM)
report(f"lcm(1..n) <= 16^n, 1<=n<={LM}", badL, LM)
nc("lcm(1..n) <= 2^n", badsmall, LM)


def F_num(N):
    tot = mp.mpf(0)
    z = mp.mpf(N)
    term = mp.mpf(1)
    re, im = mp.mpf(1), mp.mpf(0)
    for k in range(1, 900):
        term = term * z / k
        re, im = -re - im, re - im
        tot += 4 * im * term / k
    return tot


b1 = b2 = n1 = n2 = 0
for N in range(1, 41):
    diff = mp.pi - F_num(N)
    ee = mp.exp(-N) / N
    r = diff / (2 * mp.sqrt(2) * ee) - mp.sin(N + mp.pi / 4)
    b1 += abs(diff) > 4 * ee
    b2 += abs(r) > mp.sqrt(2) / N
    n1 += abs(diff) > 2 * ee
    n2 += abs(diff / (2 * mp.sqrt(2) * ee) - mp.sin(N)) > mp.sqrt(2) / N
report("|pi-F(N)|<=4e^{-N}/N, N<=40（高精度浮点）", b1, 40)
report("|r_N|<=sqrt2/N, N<=40（高精度浮点）", b2, 40)
nc("常数 4 改为 2", n1, 40)
nc("相位 pi/4 改为 0", n2, 40)
sv = [abs(mp.sin(N + mp.pi / 4)) for N in range(1, 3002)]
report("相邻整数中至少一个 |sin(N+pi/4)|>=sin(1/2), N<=3000",
       sum(max(sv[i], sv[i + 1]) < mp.sin(mp.mpf(1) / 2) for i in range(3000)), 3000)
nc("阈值改为 sin(1.4)", sum(max(sv[i], sv[i + 1]) < mp.sin(mp.mpf('1.4')) for i in range(3000)), 3000)
report("1/2-1/48=23/48 且 2/9<(23/48)^2",
       int(not (Fr(1, 2) - Fr(1, 48) == Fr(23, 48) and Fr(2, 9) < Fr(23, 48) ** 2)), 1)

print("== R10-H ==")


# 只检验系数公式、|Psi| 的界和单个系数的分母下界；没有检验含 U,S_i,G_i 的整除关系。


def lead(k, Q, beta, sign):
    v = Fr(0)
    for j, qj in enumerate(Q):
        ff = 1
        for i in range(j):
            ff *= k - i
        v += qj * beta ** (sign * j) * ff
    return v


bad = tot = badnc = bdn = ndn = 0
for beta in (Fr(1), Fr(-2), Fr(3, 2), Fr(1, 5)):
    for Q in ([1, -1], [0, 0, 3], [2, 0, -5, 1]):
        d = len(Q) - 1
        C1 = sum(abs(Fr(Q[j])) * abs(beta) ** (-j) for j in range(d + 1))
        for k in range(0, 60):
            r = sum(Q[j] * beta ** (k - j) / factorial(k - j) for j in range(min(d, k) + 1))
            psi = lead(k, Q, beta, -1)
            tot += 1
            bad += r != beta ** k * psi / factorial(k)
            badnc += r != beta ** k * lead(k, Q, beta, 1) / factorial(k)
            if k >= 1 and psi != 0:
                ndn += 1
                bdn += not (abs(psi) <= C1 * k ** d and
                            r.denominator >= Fr(factorial(k)) / (C1 * abs(beta) ** k * k ** d))
report("[z^k](Qe^{beta z})=beta^k Psi(k)/k!", bad, tot)
report("|Psi(k)|<=C_1 k^d 与既约分母下界（只计 k>=1 且 Psi(k)≠0）", bdn, ndn)
nc("beta^{-j} 改为 beta^{j}", badnc, tot)

print("总计未通过项（含未检出的负对照）:", fails)
