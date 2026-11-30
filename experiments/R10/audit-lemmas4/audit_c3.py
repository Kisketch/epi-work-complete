# C-3: coefficients, ODE, (E2), Lemma P, integral identity, (d),(e),(f); standard estimates F1-F4
from fractions import Fraction as Fr
from math import factorial, lcm, comb
from mpmath import iv
iv.dps = 120
fails = []; neg = []
def chk(name, ok):
    print(("PASS " if ok else "FAIL ") + name)
    if not ok: fails.append(name)
def control(name, d):
    print(("DETECTED " if d else "MISSED ") + "negative control: " + name)
    if not d: neg.append(name)
def ivf(x): return iv.mpf(x.numerator)/iv.mpf(x.denominator)
K = 120
s = []; re, im = 1, 0
for k in range(K+3): s.append(im); re, im = -re-im, re-im
# (a): Cauchy product of exp(-t) and sin t, independent of the Gaussian-integer formula
ex = [Fr((-1)**k, factorial(k)) for k in range(K+1)]
sn = [Fr((-1)**((k-1)//2), factorial(k)) if k % 2 else Fr(0) for k in range(K+1)]
pr = [sum(ex[i]*sn[k-i] for i in range(k+1)) for k in range(K+1)]
chk(f"e^-t sin t coefficients = s_k/k!, k<={K} (exact), s_0=0, s_1=1", all(pr[k] == Fr(s[k], factorial(k)) for k in range(K+1)) and s[:2] == [0, 1])
control("(a) with Re instead of Im", pr[0] != 1)
F = [Fr(0)]+[4*pr[k]/k for k in range(1, K+1)]   # integrate pr[k] t^(k-1) termwise
chk("F coefficients = 4 s_k/(k k!) (exact)", all(F[k] == Fr(4*s[k], k*factorial(k)) for k in range(1, K+1)))
def ode(c0, c1):
    d = lambda a: [i*a[i] for i in range(1, len(a))]
    F1 = d(F); F2 = d(F1); F3 = d(F2)
    sh = lambda a, k: a[k-1] if k >= 1 else 0
    return all(sh(F3, k)+2*F2[k]+2*sh(F2, k)+c0*F1[k]+c1*sh(F1, k) == 0 for k in range(K-4))
chk("(5.1) on coefficients 0..K-5 (exact)", ode(2, 2)); control("(5.1) with F' coefficient 2+z", not ode(2, 1))
L = [1]
for k in range(1, 5001): L.append(lcm(L[-1], k))
ok = True
for k in range(K+1):
    a = [F[j]*factorial(j) for j in range(k+1)]
    ok &= abs(a[k]) <= 16**(k+1) and a[k]**2 <= 16*2**k and L[k] <= 16**(k+1) and all((L[k]*x).denominator == 1 for x in a)
chk(f"(E2) with C=16, k<={K} (exact)", ok)
control("(E2) with d_k=k", any((k*F[j]*factorial(j)).denominator != 1 for k in range(2, 12) for j in range(1, k+1)))
# Lemma P
def isp(p): return p > 1 and all(p % q for q in range(2, int(p**.5)+1))
prim = 1; ok1 = ok2 = True; okb = False
for m in range(1, 5001):
    if isp(m): prim *= m
    ok1 &= prim <= 4**m; ok2 &= L[m] <= 16**m; okb |= L[m] > 2**m
chk("Lemma P both bounds, n<=5000 (exact)", ok1 and ok2); control("lcm(1..n)<=2^n", okb)
chk("binom(2m+1,m)<=4^m and prod of primes in (m+1,2m+1] divides it, m<=300 (exact)",
    all(comb(2*m+1, m) <= 4**m and all(comb(2*m+1, m) % p == 0 for p in range(m+2, 2*m+2) if isp(p)) for m in range(1, 301)))
control("prime range started at m+1 inclusive", any(isp(m+1) and comb(2*m+1, m) % (m+1) for m in range(1, 301)))
chk("sqrt(n) log n<=n log 4, n<=5000 (iv), log2>=1/2>1/e", all((iv.sqrt(n)*iv.log(n)).b <= (n*iv.log(4)).a for n in range(2, 5001)) and iv.log(2).a >= 0.5 and (1/iv.e).b < 0.5)
# F(N): partial sum with tail |4 s_k/(k k!)N^k| <= 4 (2N)^k/k!, k>T>=4N: tail <= 8 (2N)^(T+1)/(T+1)!
def FN(N):
    T = 12*N+250; t = Fr(1); tot = Fr(0); r, i = 1, 0
    for k in range(1, T+1):
        r, i = -r-i, r-i; t = t*N/k; tot += Fr(4*i, k)*t
    tail = Fr(8*(2*N)**(T+1), factorial(T+1)); x = ivf(tot); y = ivf(tail)
    return iv.mpf([(x-y).a, (x+y).b])
diff = {}
for N in range(1, 61): diff[N] = iv.pi-FN(N)
okd = oke = oks = True; cd = ce = False
for N, D in diff.items():
    sc = iv.exp(iv.mpf(N))*N
    okd &= bool(abs(D*sc).b <= 4); cd |= bool(abs(D*sc).a > 1)
    r = D*sc/(2*iv.sqrt(2))-iv.sin(N+iv.pi/4); R = abs(r)*N
    oke &= bool(R.b <= iv.sqrt(2).a); oks &= bool(R.b <= 1); ce |= bool(R.a > 0.1)
chk("(d), 1<=N<=60 (rigorous iv)", okd); control("(d) with constant 1", cd)
chk("(e), 1<=N<=60 (rigorous iv)", oke); control("(e) with 0.1/N", ce)
print("extra: blind-derivation bound |r_N|<=1/N on 1<=N<=60:", oks)
chk("(c) consequence: pi-F(60) lies within 4e^-60/60 (rigorous iv)", bool(abs(diff[60]).b <= (4*iv.exp(iv.mpf(-60))/60).a))
control("(c) with pi/4 replaced by pi/3", bool(abs(4*iv.pi/3-FN(60)).a > (4*iv.exp(iv.mpf(-60))/60).b))
chk("(f) conclusion directly: for 3<=N<=59 one of pi-F(N), pi-F(N+1) is certified nonzero", all(abs(diff[N]).a > 0 or abs(diff[N+1]).a > 0 for N in range(3, 60)))
chk("(f) sin lower bound for neighbours, 1<=N<=5000 (iv)", all(max(abs(iv.sin(N+iv.pi/4)).a, abs(iv.sin(N+1+iv.pi/4)).a) >= iv.sin(iv.mpf(0.5)).b for N in range(1, 5001)))
control("(f) sin(1/2) replaced by sin(6/10)", any(max(abs(iv.sin(N+iv.pi/4)).b, abs(iv.sin(N+1+iv.pi/4)).b) < iv.sin(iv.mpf(6)/10).a for N in range(1, 5001)))
chk("(f) rational comparisons 1/2-1/48=23/48, 2*16^2<23^2 (exact)", Fr(1, 2)-Fr(1, 2)**3/6 == Fr(23, 48) and 2*256 < 529)
control("(f) comparison at N=2 would be sqrt2/2<23/48", not (Fr(2, 4) < Fr(23, 48)**2))
# step 6 algebra and step 4 quotient bound
ok = True; w = False
for a in range(-24, 25):
    if a:
        x = iv.mpf(a)/4; lhs = abs(iv.exp(x)-1-x)
        ok &= bool(lhs.b <= (x*x/2*iv.exp(abs(x))).a); w |= bool(lhs.a > (x*x/2).b)
chk("|e^x-1-x|<=x^2/2 e^|x| on grid (iv)", ok); control("same without e^|x|", w)
chk("(5.3) at x=N,s=1: Im(e^((-1+i)N)/(1-i)) matches (sqrt2/2)e^-N sin(N+pi/4), N<=20 (iv overlap, width<1e-90)",
    all((lambda z: z.a <= 0 <= z.b and z.delta < 1e-90)((iv.cos(N)+iv.sin(N))/2-iv.sqrt(2)/2*iv.sin(N+iv.pi/4)) for N in map(iv.mpf, range(1, 21))))
# F1-F4
e_iv = iv.e
chk("F1 (partial sums + tail, m<=40), F2 (m<=300), F3 (grid), F4", all((ivf(sum(Fr(1, factorial(i)) for i in range(m, m+80))+Fr(2, factorial(m+80)))).b <= (e_iv/factorial(m)).a for m in range(1, 41))
    and all(iv.log(iv.mpf(factorial(m))).a >= (m*iv.log(m)-m).b for m in range(1, 301))
    and all(iv.log(iv.mpf(k)/10).b <= (iv.mpf(k)/10/e_iv).a for k in range(1, 500)) and iv.pi.a > 2)
print("note: F1 at m=0 and F3 at u=e are equalities; they are checked on paper, not by strict interval comparison")
control("F1 with 1/m! instead of e/m!", sum(Fr(1, factorial(i)) for i in range(3, 20)) > Fr(1, 6))
print("SUMMARY fails:", fails, " missed controls:", neg)
