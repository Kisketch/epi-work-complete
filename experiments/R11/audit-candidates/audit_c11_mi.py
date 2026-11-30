# R11 skeptic audit: C11 control, MI. Exact Gaussian-integer coefficients; iv only where stated; the rest diagnostic. Category 4.
from math import comb, factorial
from fractions import Fraction as F
import mpmath as mp
from mpmath import iv
mp.mp.dps = 40
def gmul(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
N = 1200
# y' = -i h' y, EGF: y_{n+1} = -i sum C(n,k) h'_k y_{n-k}
def series(hp, N):
    y = [(1, 0)]
    row = [1]
    for n in range(N):
        re = im = 0
        for k in range(n+1):
            w = row[k]*hp(k); t = y[n-k]
            re += w*t[0]; im += w*t[1]
        y.append((im, -re))
        row = [1]+[row[j]+row[j+1] for j in range(n)]+[1]
    return y
T = series(lambda k: 1, N)      # g' = -i e^z g
G = series(lambda k: k, N)      # G~' = -i z e^z G~
print("[1] exact Gaussian-integer coefficients, n<=%d" % N)
def stir(n):
    S = [1]
    for m in range(n): S = [(S[j-1] if j else 0)+(j*S[j] if j < len(S) else 0) for j in range(len(S)+1)]
    return S
def touch(n):
    r = [0, 0]; pw = [(1, 0), (0, -1), (-1, 0), (0, 1)]
    for k, s in enumerate(stir(n)): r[0] += s*pw[k % 4][0]; r[1] += s*pw[k % 4][1]
    return tuple(r)
print("  T_n(-i) from Stirling numbers equals ODE recursion for n<=40:", all(touch(n) == T[n] for n in range(41)))
print("  first T_n(-i):", T[:6], "\n  first G~ coeffs:", G[:6])
# independent exponential: exp(-i*h), h_n = n-1 (n>=2)
NN = 40; h = [F(0), F(0)]+[F(n-1, factorial(n)) for n in range(2, NN+1)]
pw = [(F(1), F(0))]+[(F(0), F(0))]*NN; tot = [list(x) for x in pw]; cur = [(F(1), F(0))]+[(F(0), F(0))]*NN
for m in range(1, NN//2+1):
    nw = []
    for n in range(NN+1):
        re = sum(cur[j][0]*h[n-j] for j in range(n+1)); im = sum(cur[j][1]*h[n-j] for j in range(n+1))
        nw.append((im/m, -re/m))
    cur = nw
    for n in range(NN+1): tot[n][0] += cur[n][0]; tot[n][1] += cur[n][1]
print("  exp(-i h) with h_n=n-1 (n>=2) matches G~ for n<=%d:" % NN, all(tot[n][0]*factorial(n) == G[n][0] and tot[n][1]*factorial(n) == G[n][1] for n in range(NN+1)))
print("  (z-1)e^z+1 coefficients n-1, with n=0,1 -> 0:", [int((n-1)+(n == 0)) for n in range(6)])
def cs(a, M):
    s = mp.mpc(0)
    for n in range(M): s += mp.mpc(a[n][0], a[n][1])/mp.factorial(n)
    return s
print("[2] value at 1. Tail: |coeff_n| <= [z^n/n!] exp(h), and that coefficient is <= n! M(2)/2^n, M(2)=exp(h(2)).")
for nm, a, hv, target in (("g", T, mp.e**2-1, mp.exp(-1j*(mp.e-1))), ("G~", G, mp.e**2+1, mp.exp(-1j))):
    M = 400; tail = mp.exp(hv)*mp.mpf(2)**(1-M)
    print("  %s: |partial sum(400) - target| = %s, tail bound %s" % (nm, mp.nstr(abs(cs(a, M)-target), 3), mp.nstr(tail, 3)))
print("  NEG control: |G~(1) - exp(-i(e-1))| =", mp.nstr(abs(cs(G, 400)-mp.exp(-1j*(mp.e-1))), 6), "(not small)")
print("[3] growth of coefficients (diagnostic)")
B = [1]; row = [1]
for n in range(N):      # Bell via triangle
    nr = [row[-1]]
    for x in row: nr.append(nr[-1]+x)
    row = nr; B.append(row[0])
lg = lambda a: mp.log(mp.sqrt(mp.mpf(a[0])**2+mp.mpf(a[1])**2)) if a != (0, 0) else mp.ninf
def smooth(a, n): return max(lg(a[j])-mp.log(mp.factorial(j)) for j in range(n-5, n+1))
print("  n | max over last 6 of log|c_j/j!|: g, G~, Bell | (G~-g)/n | asymptotic scale loglog n/log n")
for n in (50, 100, 200, 400, 800, 1200):
    a, b = smooth(T, n), smooth(G, n); c = max(mp.log(mp.mpf(B[j]))-mp.log(mp.factorial(j)) for j in range(n-5, n+1))
    print("  %4d | %s  %s  %s | %s | %s" % (n, mp.nstr(a, 8), mp.nstr(b, 8), mp.nstr(c, 8), mp.nstr((b-a)/n, 5), mp.nstr(mp.log(mp.log(n))/mp.log(n), 5)))
ex = [n for n in range(2, N+1) if G[n][0]**2+G[n][1]**2 > B[n]**2]
print("  n with |coeff_n(G~)| > Bell(n): count %d, first %s, last %s (so a hypothesis |c_n|<=B_n excludes G~)" % (len(ex), ex[:3], ex[-1:]))
print("  |T_n(-i)| <= Bell(n) for all n<=%d: %s" % (N, all(t[0]**2+t[1]**2 <= b*b for t, b in zip(T, B))))
print("[4] line z=x+i*pi/2 used in the elementary independence proof: log|g|=e^x, log|G~|=(x-1)e^x")
for x in (1, 3, 5):
    z = mp.mpc(x, mp.pi/2); 
    print("  x=%d: Re(-i(e^z-1))-e^x = %s ; Re(-i((z-1)e^z+1))-(x-1)e^x = %s" % (x, mp.nstr((-1j*(mp.exp(z)-1)).real-mp.exp(x), 3), mp.nstr((-1j*((z-1)*mp.exp(z)+1)).real-(x-1)*mp.exp(x), 3)))
print("[5] MI: which theta is direction I?  surrogate x=q+theta (theta=+-pi): exp(-i(x-1)) = e^{-i theta} e^{-i(q-1)}")
q = mp.mpf(22)/7
for th, nm in ((-mp.pi, "theta=-pi"), (mp.pi, "theta=+pi"), (mp.atan2(4, 3), "theta=arg(3+4i)")):
    x = q+th
    print("  %s: |exp(-i(x-1)) - conj(e^{i th}) e^{-i(q-1)}| = %s ; x+pi-q = %s ; x-pi-q = %s" %
          (nm, mp.nstr(abs(mp.exp(-1j*(x-1))-mp.exp(-1j*th)*mp.exp(-1j*(q-1))), 3), mp.nstr(x+mp.pi-q, 6), mp.nstr(x-mp.pi-q, 6)))
print("  => e+pi in Q corresponds to theta=-pi; theta=+pi corresponds to e-pi in Q. (NEG control: the +pi row has x+pi-q != 0.)")
# roots of unity in Q(i): powers of (3+4i)/5 never +-1,+-i : 5-adic check exact
# run 1 (audit_c11_mi.run1_bad_last_line.out) printed a "divisible by 5" flag that was only a copy of the first flag; now computed.
z = (1, 0); hit = False; div5 = False
for n in range(1, 60):
    z = gmul(z, (3, 4))
    if z in ((5**n, 0), (-5**n, 0), (0, 5**n), (0, -5**n)): hit = True
    if z[0] % 5 == 0 and z[1] % 5 == 0: div5 = True
print("  (3+4i)^n = unit*5^n for some 1<=n<60:", hit, "| both parts divisible by 5 for some n:", div5)
z = gmul((3, 4), (3, -4)); print("  NEG control: (3+4i)(3-4i) =", z, "is divisible by 5:", z[0] % 5 == 0 and z[1] % 5 == 0)
