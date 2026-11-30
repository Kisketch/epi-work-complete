# Audit of sections 5 and 6. Category 4 (finite checks), not a proof.
# Identities/divisibility: exact. Inequalities: rational enclosures or mpmath.iv.
# Run note: the first run stopped because one section-6 example was built wrongly (S1=-(1+z)/z^2 left a
# nonzero z^1 coefficient, so F was not a power series; the hypothesis guard rejected it). It now uses
# S1=-(1+z)/(z^2(1-z)); the bad example is kept as a NEG control of the guard. The index-shift NEG control
# was then required only when no pole at 0 is cleared: for (e^z-1)/z, D_(k-1)=k! really does clear 1/k!.
# Second run: that per-case requirement was still wrong. For U=(5-z)/(2-z) the control also fires 0 times
# (Delta_k contains lcm(1..k) and compensates). The control is now required in at least one case and the
# number of cases in which it fires is printed; it is insensitive in the other cases.
# In all runs the positive checks reached had 0 violations; only test construction/control criteria changed.
# The "log D_k<k log k+k" marker (a too-strong bound is false) is required in at least one case, not all.
from fractions import Fraction as Fr
from math import factorial, gcd, lcm, isqrt
from mpmath import iv
iv.prec = 600
def sure(c): return c is True
def ivF(x): x = Fr(x); return iv.mpf(x.numerator)/iv.mpf(x.denominator)
def ivI(lo, hi): return iv.mpf([ivF(lo).a, ivF(hi).b])
def atan_inv(m, n):
    s = sum((Fr((-1)**k, (2*k+1)*m**(2*k+1)) for k in range(n)), Fr(0))
    t = s+Fr((-1)**n, (2*n+1)*m**(2*n+1)); return min(s, t), max(s, t)
def pi_enc(n=200):
    a, b = atan_inv(5, n), atan_inv(239, n//3); return 16*a[0]-4*b[1], 16*a[1]-4*b[0]
PI = pi_enc(); assert 0 < PI[1]-PI[0] < Fr(1, 10**150)
def e_enc(n=150):
    s = sum(Fr(1, factorial(k)) for k in range(n+1)); return s, s+Fr(2, factorial(n+1))
E = e_enc()

# ---- 5(a),(b) ----
KM = 300
s, z = [], (1, 0)
for k in range(KM): s.append(z[1]); z = (-z[0]-z[1], z[0]-z[1])      # times (-1+i)
assert s[:5] == [0, 1, -2, 2, 0]
# e^{-t} sin t by Cauchy product
for k in range(120):
    c = sum(Fr((-1)**(k-j), factorial(k-j))*Fr((-1)**((j-1)//2), factorial(j)) for j in range(1, k+1, 2))
    assert c == Fr(s[k], factorial(k))
F = [Fr(0)]+[Fr(4*s[k], k*factorial(k)) for k in range(1, KM)]
def D(f): return [i*f[i] for i in range(1, len(f))]
F1 = D(F); F2 = D(F1); F3 = D(F2)
def ode(p, q, n=KM-5):    # z F''' + (2+p z)F'' + (2+q z)F'
    g = lambda f, i: f[i] if i >= 0 else 0
    return [g(F3, i-1)+2*F2[i]+p*g(F2, i-1)+2*F1[i]+q*g(F1, i-1) for i in range(n)]
okode = not any(ode(2, 2)); negode = any(ode(1, 2)) and any(ode(2, 1))
assert okode and negode
d = 1; prim = 1; isp = lambda n: n > 1 and all(n % q for q in range(2, isqrt(n)+1))
negd = 0
for k in range(0, KM):
    ak = Fr(4*s[k], k) if k else Fr(0)
    if k: d = lcm(d, k)
    assert F[k]*factorial(k) == ak and ak.numerator**2 <= (16*2**k)*ak.denominator**2 and abs(ak) <= 16**(k+1) and d <= 16**(k+1)
    assert s[k]**2 <= 2**k
    if k < 120:
        assert all((d*(Fr(4*s[j], j))).denominator == 1 for j in range(1, k+1))
        if k >= 2: negd += any(((d//2 if d % 2 == 0 else d)//3*Fr(4*s[j], j)).denominator != 1 for j in range(1, k+1))
assert negd
d = 1; neg3 = neg2 = False
for n in range(1, 2501):
    d = lcm(d, n)
    if isp(n): prim *= n
    assert prim <= 4**n and d <= 16**n
    neg2 |= prim > 2**n; neg3 |= d > 2**n
    if n >= 3 and n % 2 and n < 400:
        m = (n-1)//2; b = factorial(n)//(factorial(m)*factorial(m+1)); assert b <= 4**m
        assert all(b % p == 0 for p in range(m+2, n+1) if isp(p))
    if n < 400:
        assert sure(iv.sqrt(n)*iv.log(n) <= n*iv.log(4)) or n == 1
        r = 1; big = 1
        for p in range(2, n+1):
            if isp(p):
                a = 1
                while p**(a+1) <= n: a += 1
                r *= p**a
                if p*p > n: assert a == 1
        assert r == d
assert neg2 and neg3
print(f"5(a),(b): coefficients, ODE (5.1), E2 bounds, lcm denominators OK; NEG wrong ODE: {negode}; NEG smaller denominators fail: {negd}")
print(f"Lemma P: n<=2500 exact (lcm factorisation and binomial step n<400); NEG base 2 fails for primorial/lcm: {neg2} {neg3}")

# ---- 5(c)-(h) ----
def F_enc(N):   # rational enclosure of F(N): alternating signs not used, absolute tail bound
    K = 12*N+200; S = Fr(0); t = Fr(1); z = (1, 0)
    for k in range(1, K+1):
        z = (-z[0]-z[1], z[0]-z[1]); t = t*N/k; S += Fr(4*z[1], k)*t
    # |term_k| <= 4*(2N)^k/k!, ratio <= 2N/(K+1) <= 1/2 for k>=K
    assert 4*N <= K+1
    R = 8*Fr((2*N)**(K+1), factorial(K+1)); return S-R, S+R
iv_pi = ivI(*PI); c4 = neg_d = neg_e = neg_c = 0; better = True; signs = []
NMAX = 60
for N in range(1, NMAX+1):
    lo, hi = F_enc(N); dl, dh = PI[0]-hi, PI[1]-lo
    assert dl > 0 or dh < 0                        # nonzero certified for each tested N
    diff = ivI(dl, dh); eN = iv.exp(iv.mpf(-N))
    assert sure(abs(diff) <= 4*eN/N)                                                    # (d), (c)
    pref = 2*iv.sqrt(2)*eN/N; r = diff/pref-iv.sin(N+iv_pi/4)
    assert sure(abs(r) <= iv.sqrt(2)/N); better &= sure(abs(r) <= iv.mpf(1)/N)          # (e)
    neg_e += sure(abs(r) > iv.mpf(1)/(10*N))
    neg_d += sure(abs(diff) > eN/N)
    # wrong prefactor 3.9 in F
    neg_c += sure(abs(iv_pi-ivI(lo, hi)*39/40) > 4*eN/N)
    # (5.3), s=1
    q = iv.exp(iv.mpf(-N))/2*(iv.sin(N)+iv.cos(N)); q2 = iv.sqrt(2)/2*eN*iv.sin(N+iv_pi/4)
    assert sure(abs(q-q2) < iv.mpf('1e-120')); c4 += 1
assert neg_e and neg_d and neg_c
print(f"5(c)-(e): N<={NMAX}, {c4} rigorous checks; (1/N version also true in range: {better}); NEG bound e^-N/N: {neg_d}, r_N<=1/(10N): {neg_e}, prefactor 3.9: {neg_c}")
assert 2*16**2 == 512 and 23**2 == 529 and Fr(1, 2)-Fr(1, 48) == Fr(23, 48)
assert sure(iv.sin(iv.mpf(1)/2) >= ivF(Fr(23, 48))) and sure(iv.sqrt(2)/3 < ivF(Fr(23, 48)))
negf2 = sure(iv.sqrt(2)/2 > iv.sin(iv.mpf(1)/2)); alone = 0
for N in range(3, 3001):
    a, b = abs(iv.sin(N+iv_pi/4)), abs(iv.sin(N+1+iv_pi/4)); h = iv.sin(iv.mpf(1)/2)
    assert sure(a >= h) or sure(b >= h)
    alone += sure(a < h)
assert negf2 and alone
print(f"5(f): adjacent-integer step N=3..3000 OK; NEG same constants at N'=2 fail: {negf2}; NEG single-integer version fails {alone} times")
hc = 0; ng = 0
for a, b in [(6, 1), (41, 7), (-3, 2), (100, 17)]:
    # (g)/(h) with surrogate e~=a/b-pi: |a-b e~-bF| = b|pi-F| <= rhs, so (R10.2) fails for all tested N
    for N in range(1, 31):
        lo, hi = F_enc(N); rhs = 4*b*iv.exp(iv.mpf(-N))/N
        assert sure(b*abs(ivI(PI[0]-hi, PI[1]-lo)) <= rhs)
        real = abs(ivI(a-b*E[1]-b*hi, a-b*E[0]-b*lo))
        if N >= 20: assert sure(real > rhs); hc += 1
        if N == 1: ng += sure(real <= rhs)
print(f"5(g),(h): surrogate (dependent) case and true e for N=20..30: {hc} checks OK; NEG (R10.2) not for every N (fails at N=1 in {ng} cases)")
assert ng

# ---- 6 ----
KH = 160
def mulc(a, b, n):
    r = [Fr(0)]*n
    for i, x in enumerate(a[:n]):
        if x:
            for j, y in enumerate(b[:n-i]):
                if y: r[i+j] += x*y
    return r
def run(name, beta, V, Q, Rs, Gs, gammas, check=True):
    """VF = Q e^{beta z} + sum R_i G_i; V may vanish at 0 to order v (poles of U,S_i)."""
    n = KH+10; ex = [Fr(1)]
    for k in range(1, n): ex.append(ex[-1]*beta/k)
    qe = mulc([Fr(c) for c in Q], ex, n); VF = qe[:]
    for R, G in zip(Rs, Gs):
        t = mulc([Fr(c) for c in R], G, n); VF = [x+y for x, y in zip(VF, t)]
    v = next(i for i, c in enumerate(V) if c)
    assert all(c == 0 for c in VF[:v]), "F not a power series"
    V0 = V[v:]; num = VF[v:]; f = []
    for k in range(KH+1):
        f.append((num[k]-sum(V0[j]*f[k-j] for j in range(1, min(k, len(V0)-1)+1)))/V0[0])
    dq = len(Q)-1
    def Psi(x):
        r = Fr(0); ff = 1
        for j, c in enumerate(Q):
            r += c*beta**(-j)*ff; ff *= (x-j)
        return r
    C1 = sum(abs(c)*abs(beta)**(-j) for j, c in enumerate(Q))
    k0 = 1+max([k for k in range(0, 3*KH) if Psi(k) == 0], default=0)
    C2 = 1+abs(iv.log(ivF(abs(beta))))+abs(iv.log(ivF(C1)))+dq+2*sum(gammas, iv.mpf(0))
    lk0 = iv.log(k0); Cp = C2 if sure(C2 >= lk0) else lk0
    DF = DV = Dl = 1; Ds = [1]*len(Gs); negdiv = 0; viol = 0; DFm1 = 1
    for k in range(0, KH+1):
        DFprev = DF
        DF = lcm(DF, f[k].denominator); DV = lcm(DV, VF[k].denominator)
        Ds = [lcm(x, G[k].denominator) for x, G in zip(Ds, Gs)]
        Dl = 1
        for x, g in zip(Ds, gammas):
            Dl *= x
            if check: assert sure(iv.log(x) <= g*(k+1)) or x == 1
        rho = qe[k]
        assert rho == beta**k/factorial(k)*Psi(k) and DF % DV == 0
        if k >= 1: assert abs(Psi(k)) <= C1*k**dq
        nu = rho.denominator
        assert (DV*Dl) % nu == 0
        negdiv += (DFprev*Dl) % nu != 0
        if k >= k0:
            assert rho != 0 and nu >= Fr(factorial(k))/(C1*abs(beta)**k*k**dq) and nu <= DF*Dl
        if k >= 1:
            good = sure(iv.log(DF) >= k*iv.log(k)-Cp*k-iv.mpf('1e-100'))
            if check: assert good, (name, k)
            viol += not good
            strong = sure(iv.log(DF) < k*iv.log(k)+k)
    last = [k for k in range(1, KH+1) if Psi(k) == 0]
    print(f"   {name}: deg Q={dq}, k0={k0}, Psi zeros {last}, r={len(Gs)}, order of pole cleared {v}; violations {viol}; index-shifted divisor fails {negdiv}; log D_k<k log k+k at k={KH}: {strong}")
    if last: assert all(qe[k] == 0 for k in last)     # k0 is needed: step 6 is false at these k
    return viol, negdiv, strong, v
n = KH+10
one = [Fr(1)]+[Fr(0)]*(n-1)
logs = [Fr(0)]+[Fr(1, k) for k in range(1, n)]             # -log(1-z), D_k=lcm(1..k)<=16^k
geo = [Fr(1, 3**k) for k in range(n)]                      # 1/(1-z/3), D_k=3^k
l16, l3 = iv.log(16), iv.log(3)
print("6: R10-H checks, 0<=k<=160")
res = []
res.append(run("F=e^z (r=0)", Fr(1), [1], [1], [], [], []))
res.append(run("F=(e^z-1)/z (poles, r=1)", Fr(1), [0, 1], [1], [[-1]], [one], [iv.mpf(0)]))
res.append(run("U=1/(z^2(1-z)), S1=-(1+z)/(z^2(1-z))", Fr(1), [0, 0, 1, -1], [1], [[-1, -1]], [one], [iv.mpf(0)]))
guard = False
try: run("bad", Fr(1), [0, 0, 1, -1], [1], [[-1, 0, 1]], [one], [iv.mpf(0)])
except AssertionError as ex_: guard = str(ex_) == "F not a power series"
assert guard; print("   NEG example with uncancelled pole rejected by hypothesis guard:", guard)
res.append(run("U=(5-z)/(2-z), beta=1, S1=1/(2-z),S2=z", Fr(1), [2, -1], [5, -1], [[1], [0, 2, -1]], [logs, geo], [l16, l3]))
res.append(run("beta=6/5, Q=3-7z+2z^3, logs+geo", Fr(6, 5), [1, 4], [3, -7, 0, 2], [[2, 1], [1, -1]], [logs, geo], [l16, l3]))
res.append(run("beta=-1/2, Psi(x)=6-2x", Fr(-1, 2), [3], [6, 1], [[1]], [logs], [l16]))
assert all(x[0] == 0 for x in res) and any(x[1] > 0 for x in res) and any(x[2] for x in res)
# NEG: G=e^z violates log D_m(G)=O(m+1); F = e^z - e^z + geo has D_k=3^k
ex = [Fr(1, factorial(k)) for k in range(n)]
v, _, _, _ = run("NEG G1=e^z (growth hypothesis false)", Fr(1), [1], [1], [[-1], [1]], [ex, geo], [iv.mpf(0), l3], check=False)
assert v > 0
print("   NEG growth hypothesis dropped -> bound violated for", v, "values of k")
print(f"   NEG index-shifted divisor D_(k-1)(F) in place of D_k(F): detected in {sum(x[1] > 0 for x in res)} of {len(res)} cases (insensitive in the rest)")
print(f"   NEG too-strong bound k log k+k refuted at k={KH} in {sum(x[2] for x in res)} of {len(res)} cases")
print("ALL OK")
