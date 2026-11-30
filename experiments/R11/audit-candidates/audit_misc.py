# R11 skeptic audit: I2, I4, I5, I6, I10, I11, N1, section 3.3, and a Poisson-summation test idea.
# Exact where marked exact; mp comparisons are diagnostic only. Category 4.
from fractions import Fraction as F
from math import factorial, comb, gcd, log
import mpmath as mp
mp.mp.dps = 40
print("[I2] Siegel row heights; leading coefficients of the standard upper bound in units of n log n (no n!/j! scaling)")
B = [1]; row = [1]
for n in range(400):
    nr = [row[-1]]
    for x in row: nr.append(nr[-1]+x)
    row = nr; B.append(row[0])
for k in (50, 100, 200, 400):
    raw = max(mp.log(mp.mpf(factorial(k)//factorial(k-j)*B[k-j])) for j in range(k+1))
    scl = max(mp.log(mp.mpf(comb(k, j)*B[k-j])) for j in range(k+1))
    print("  k=%d: log(max raw row entry)/(k log k)=%s ; with n!/j! scaling %s" % (k, mp.nstr(raw/(k*mp.log(k)), 5), mp.nstr(scl/(k*mp.log(k)), 5)))
print("  rho : candidate 1+kappa*rho | unscaled, row-weighted kappa*rho/2   (kappa=rho/(2-rho); tail gain needs rho>1)")
for r in (F(11, 10), F(3, 2), F(19, 10)):
    k = r/(2-r); print("  %s : %s | %s  (>1/2: %s)" % (r, 1+k*r, k*r/2, k*r/2 > F(1, 2)))
print("[I4] exact: k^(2k+1)/gcd((k!)^2,k^(2k+1)); general lower bound 2k log k - 2k*sum_{p|k} log p/(p-1)")
def primes_of(k):
    r = []; p = 2
    while k > 1:
        if k % p == 0:
            r.append(p)
            while k % p == 0: k //= p
        p += 1
    return r
okb = True; mn = None; non = True
for k in range(3, 401):
    D = k**(2*k+1); d = D//gcd(factorial(k)**2, D); ld = mp.log(d)
    lb = 2*k*mp.log(k)-2*k*sum(mp.log(p)/(p-1) for p in primes_of(k))
    okb &= ld >= lb
    v = ld/(k*mp.log(k))
    if k >= 50 and (mn is None or v < mn[0]): mn = (v, k)
    if len(primes_of(k)) == 1 and primes_of(k)[0] == k and d != k**(2*k-1): non = False
print("  bound holds 3<=k<=400:", okb, "| prime k gives exactly k^(2k-1):", non, "| min log(den)/(k log k) for 50<=k<=400:", mp.nstr(mn[0], 6), "at k=", mn[1])
k = 210; D = k**(2*k+1); print("  NEG control: 'cost is the full k^(2k+1)' true at k=210?", gcd(factorial(k)**2, D) == 1)
print("[I5] e sqrt(pi) - (2e E1 + A) =", mp.nstr(mp.e*mp.sqrt(mp.pi)-2*mp.e*mp.quad(lambda x: mp.exp(-x*x), [0, 1])-mp.quad(lambda t: mp.exp(-t)/mp.sqrt(1+t), [0, 1, 5, 20, 100, 200]), 3),
      "| NEG (drop factor 2):", mp.nstr(mp.e*mp.sqrt(mp.pi)-mp.e*mp.quad(lambda x: mp.exp(-x*x), [0, 1])-mp.quad(lambda t: mp.exp(-t)/mp.sqrt(1+t), [0, 1, 5, 20, 100, 200]), 3))
print("[I6] F_r(z)=(r-e^z-G(z))/(1-z), G(z)=sum_k t_k z^k (radius 2, G(1)=pi): coefficients r - partial sums.")
t = [F(2)]
for k in range(130): t.append(t[-1]*F(k+1, 2*k+3))
es = [F(1, factorial(k)) for k in range(131)]
def coef(r, n): return r-sum(mp.mpf(x.numerator)/x.denominator for x in t[:n+1])-sum(mp.mpf(x.numerator)/x.denominator for x in es[:n+1])
for nm, r in (("r=e+pi (the value making H hold)", mp.e+mp.pi), ("NEG control r=e+pi+1e-6", mp.e+mp.pi+mp.mpf(10)**-6)):
    print("  %s: |a_n|^(1/n) at n=40,80,120:" % nm, [mp.nstr(abs(coef(r, n))**(mp.mpf(1)/n), 6) for n in (40, 80, 120)])
den = 1; res = []
for n in range(121):
    for x in (t[n], es[n]): den = den*x.denominator//gcd(den, x.denominator)
    if n in (40, 80, 120): res.append((n, mp.nstr(mp.log(den)/n, 6)))
print("  log(common denominator of first n coefficients)/n:", res, "(grows: n! denominators; contrast radius gain -> log 2 =", mp.nstr(mp.log(2), 5), ")")
print("[I10] exact c_n = e/pi * int P(x)e^{ix}(1+x^2)^(-n-1) (residue at i); every nonzero q*c_n in Z[i] has |.|>=1")
def gm(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def cn(P, n):  # 2i * coefficient of w^n in P(i+w) e^{iw} (2i+w)^(-n-1)
    ip = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    a = []
    for m in range(n+1):
        s = (F(0), F(0))
        for k in range(m, len(P)):
            q = ip[(k-m) % 4]; s = (s[0]+P[k]*comb(k, m)*q[0], s[1]+P[k]*comb(k, m)*q[1])
        a.append(s)
    b = [(F(ip[m % 4][0], factorial(m)), F(ip[m % 4][1], factorial(m))) for m in range(n+1)]
    inv = (F(0), F(-1, 2))                         # 1/(2i)
    base = (F(1), F(0))
    for _ in range(n+1): base = gm(base, inv)
    c = []
    cur = base
    for m in range(n+1):
        co = (-1)**m*comb(n+m, m); c.append((cur[0]*co, cur[1]*co)); cur = gm(cur, inv)
    tot = (F(0), F(0))
    for x in range(n+1):
        for y in range(n+1-x):
            w = gm(gm(a[x], b[y]), c[n-x-y]); tot = (tot[0]+w[0], tot[1]+w[1])
    return gm(tot, (0, 2))
allok = True
for P, n in (([1], 0), ([1], 1), ([1, 0, 2], 2), ([0, 3, 0, 0, 1], 3)):
    c = cn(P, n); q = 1
    for x in c: q = q*x.denominator//gcd(q, x.denominator)
    z = (q*c[0], q*c[1]); allok &= (z[0]**2+z[1]**2 >= 1)
    x0 = mp.mpf(60)
    num = mp.quad(lambda x: mp.polyval([mp.mpf(a) for a in P[::-1]], x)*mp.exp(1j*x)/(1+x*x)**(n+1), mp.linspace(-60, 60, 61))
    print("  P=%s n=%d: c=(%s,%s) q=%d ; truncated quad - c*pi/e = %s" % (P, n, c[0], c[1], q, mp.nstr(abs(num-mp.mpc(mp.mpf(c[0].numerator)/c[0].denominator, mp.mpf(c[1].numerator)/c[1].denominator)*mp.pi/mp.e), 3)))
print("  |q c|>=1 in all tests:", allok, "| NEG control: q=1 already clears c for all tests?", all(all(x.denominator == 1 for x in cn(P, n)) for P, n in (([1], 1), ([1, 0, 2], 2))))
print("[I11] t_k sum to pi: pi - partial(120) =", mp.nstr(mp.pi-sum(mp.mpf(x.numerator)/x.denominator for x in t[:121]), 3))
def poly_solution(rhs, maxd):   # R(k+1)-(k+1)R(k)=rhs, deg R<=maxd, exact linear algebra
    rows = maxd+2; M = [[F(0)]*(maxd+1)+[F(rhs[i]) if i < len(rhs) else F(0)] for i in range(rows)]
    for d in range(maxd+1):
        for j in range(d+1): M[j][d] += comb(d, j)
        M[d][d] -= 1; M[d+1][d] -= 1
    r = 0
    for c in range(maxd+1):
        p = next((i for i in range(r, rows) if M[i][c]), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; pv = M[r][c]; M[r] = [x/pv for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c]: f = M[i][c]; M[i] = [x-f*y for x, y in zip(M[i], M[r])]
        r += 1
    return not any(all(x == 0 for x in m[:-1]) and m[-1] != 0 for m in M)
print("  polynomial R for rhs k+1 (deg<=12) exists:", poly_solution([1, 1], 12), "| NEG control rhs -k (R=1, the summable term -k/(k+1)!):", poly_solution([0, -1], 12))
print("[N1] lattice Z w1+Z i w1 (g2=4,g3=0): w1=2*int_1^oo dx/sqrt(4x^3-4x), eta1=(pi^2/(3 w1))E2(i)")
w1 = mp.gamma(mp.mpf(1)/4)**2/(2*mp.sqrt(2*mp.pi)); w1q = 2*mp.quad(lambda s: 1/mp.sqrt(1-s**4), [0, 1])
q = mp.exp(-2*mp.pi); E2 = 1-24*mp.nsum(lambda n: n*q**n/(1-q**n), [1, 60])
E4 = 1+240*mp.nsum(lambda n: n**3*q**n/(1-q**n), [1, 60])
print("  w1 difference (quad vs Gamma):", mp.nstr(w1-w1q, 3), "| g2 - 4 =", mp.nstr(4*mp.pi**4/(3*w1**4)*E4-4, 3), "| eta1*w1 - pi =", mp.nstr(mp.pi**2/3*E2-mp.pi, 3),
      "| NEG (E2 replaced by 1):", mp.nstr(mp.pi**2/3-mp.pi, 4))
print("[3.3] item 6: Q_0=Q_1=1; first j with Q_(j+1)=(4j+3)Q_j and first strict j")
Q = [1, 1]
for j in range(1, 60): Q.append((4*j+2)*Q[j]+Q[j-1])
print("  equality at j in", [j for j in range(1, 59) if Q[j+1] == (4*j+3)*Q[j]], "; <= for 1<=j<59:", all(Q[j+1] <= (4*j+3)*Q[j] for j in range(1, 59)), "; NEG control '<' for all j:", all(Q[j+1] < (4*j+3)*Q[j] for j in range(1, 59)))
print("[3.3] item 8: |(1+-sqrt21)/2| =", mp.nstr(abs((1-mp.sqrt(21))/2), 6), mp.nstr((1+mp.sqrt(21))/2, 6))
print("[B] Poisson test: sum_n 1/(1+4 pi^2 n^2) - (e+1)/(2(e-1)) =", mp.nstr(1+2*mp.nsum(lambda n: 1/(1+4*mp.pi**2*n**2), [1, mp.inf])-(mp.e+1)/(2*(mp.e-1)), 3),
      "| function (1/2y)... strictly monotone in y, so equality at y=r-e is equivalent to y=pi (paper)")
