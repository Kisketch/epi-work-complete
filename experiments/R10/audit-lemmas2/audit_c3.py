"""Audit checks for section 5 (C-3). Exact rationals / rigorous enclosures. Category 4."""
from audit_common import *
from math import lcm
from mpmath import iv, mp
mp.dps = iv.dps = 80
KM = 260
s = []; z = (1, 0)                         # powers of -1+i as Gaussian integers
for k in range(KM+1):
    s.append(z[1]); z = (-z[0]-z[1], z[0]-z[1])
# (a) Cauchy product of e^{-t} and sin t, exact
em = [Fr((-1)**k, factorial(k)) for k in range(KM+1)]
sn = [Fr(0) if k % 2 == 0 else Fr((-1)**((k-1)//2), factorial(k)) for k in range(KM+1)]
okA = all(sum(em[j]*sn[k-j] for j in range(k+1)) == Fr(s[k], factorial(k)) for k in range(121))
print("(a) [t^k] e^{-t} sin t = s_k/k!, k<=120:", okA, " s_0, s_1 =", s[0], s[1])
F = [Fr(0)]+[Fr(4*s[k], k*factorial(k)) for k in range(1, KM+1)]
def der(a): return [k*a[k] for k in range(1, len(a))]
F1, F2, F3 = der(F), der(der(F)), der(der(der(F)))
def ode(c0, c1):
    # coefficients of z F''' + (2 + c1 z) F'' + (2 + 2 z) F' ; c0 is the constant term in the F'' coefficient
    out = []
    for n in range(200):
        v = (F3[n-1] if n else 0)+c0*F2[n]+(c1*F2[n-1] if n else 0)+2*F1[n]+(2*F1[n-1] if n else 0)
        out.append(v)
    return out
print("(5.1) coefficients z^0..z^199 all zero:", not any(ode(2, 2)), "; control (2+z)F'' all zero:", not any(ode(2, 1)), "(expected False)")
# (E2) and Lemma P
d = 1; bad = []; primor = 1; badP = []; ctrlP = 0; ctrlL = 0; NM = 3000
sieve = [True]*(NM+1)
for p in range(2, int(NM**.5)+1):
    if sieve[p]:
        for m in range(p*p, NM+1, p): sieve[m] = False
for n in range(1, NM+1):
    d = lcm(d, n)
    if n > 1 and sieve[n]: primor *= n
    if d > 16**n: bad.append(n)
    if primor > 4**n: badP.append(n)
    ctrlP += primor > 2**n; ctrlL += d > 2**n
print("Lemma P n<=%d: lcm>16^n at %s, primorial>4^n at %s; controls with 2^n fail: primorial %d times, lcm %d times (expected > 0)" % (NM, bad, badP, ctrlP, ctrlL))
d = 1; okE2 = True; ctrlE2 = 0
for k in range(0, KM+1):
    if k: d = lcm(d, k)
    a = Fr(0) if k == 0 else Fr(4*s[k], k)
    okE2 &= abs(a) <= 16**(k+1) and d <= 16**(k+1) and all((d*Fr(4*s[j], j)).denominator == 1 for j in range(1, k+1))
    if k: ctrlE2 += a.denominator != 1
print("(E2) with C=16, k<=%d:" % KM, okE2, "; control d_k=1 fails for", ctrlE2, "indices (expected > 0)")
print("(E2) recorded max |a_k| ratio a_k^2 <= 16*2^k:", all(Fr(4*s[k], k)**2 <= 16*2**k for k in range(1, KM+1)))
# (c)-(f): rigorous enclosure of F(N); |s_k| <= 2^{k/2} <= 2^k; for K >= 4N the terms 4 (2N)^k/(k k!) have ratio <= 1/2
def Fenc(N, K=KM):
    assert K >= 4*N
    v = sum(F[k]*Fr(N)**k for k in range(1, K+1))
    tail = 2*Fr(4*(2*N)**(K+1), (K+1)*factorial(K+1))
    return v-tail, v+tail
def to_iv(x): return iv.mpf(x.numerator)/x.denominator
Nmax = 40; vd = ve = v1 = 0; cd = 0; wide = 0; nz = {}
for N in range(1, Nmax+1):
    lo, hi = Fenc(N); a, b = PI_LO-hi, PI_HI-lo
    if b-a > Fr(1, 10**45): wide += 1
    D = iv.mpf([to_iv(a).a, to_iv(b).b])
    scale = iv.exp(-iv.mpf(N))/N
    vd += not (abs(D).b <= (4*scale).a)
    cd += abs(D).a > scale.b                # control: constant 1 instead of 4
    r = D/(2*iv.sqrt(iv.mpf(2))*scale)-iv.sin(N+iv.pi/4)
    ve += not (abs(r).b <= (iv.sqrt(iv.mpf(2))/N).a)
    v1 += not (abs(r).b <= (iv.mpf(1)/N).a)
    nz[N] = (a > 0 or b < 0)
print("enclosures of pi-F(N) wider than 1e-45 (N<=%d):" % Nmax, wide)
print("(d) |pi-F(N)|<=4e^{-N}/N, N<=%d, not certified:" % Nmax, vd, "; control with constant 1 certified false for", cd, "N (expected > 0)")
print("(e) |r_N|<=sqrt2/N not certified:", ve, "; sharper |r_N|<=1/N not certified:", v1)
print("(e) control: with sin(N) in place of sin(N+pi/4), certified violations of sqrt2/N:",
      sum(1 for N in range(1, Nmax+1) for (lo, hi) in [Fenc(N)]
          if abs(iv.mpf([to_iv(PI_LO-hi).a, to_iv(PI_HI-lo).b])/(2*iv.sqrt(iv.mpf(2))*iv.exp(-iv.mpf(N))/N)-iv.sin(iv.mpf(N))).a > (iv.sqrt(iv.mpf(2))/N).b), "(expected > 0)")
print("(f) pi-F(N) or pi-F(N+1) nonzero, N=3..%d:" % (Nmax-1), all(nz[N] or nz[N+1] for N in range(3, Nmax)), "; nonzero certified for all N<=%d:" % Nmax, all(nz.values()))
print("(f) constants: 2*16^2=%d < 23^2=%d; sin(1/2) >= 23/48:" % (2*256, 23**2), iv.sin(iv.mpf(1)/2).a > (iv.mpf(23)/48).b,
      "; sqrt2/3 < 23/48:", (iv.sqrt(iv.mpf(2))/3).b < (iv.mpf(23)/48).a, "; control sqrt2/2 < 23/48:", (iv.sqrt(iv.mpf(2))/2).b < (iv.mpf(23)/48).a, "(expected False)")
print("(f) max_{k in {N,N+1}} |sin(k+pi/4)| >= sin(1/2), N=1..2000, not certified:",
      sum(1 for N in range(1, 2001) if max(abs(iv.sin(N+iv.pi/4)).a, abs(iv.sin(N+1+iv.pi/4)).a) < iv.sin(iv.mpf(1)/2).b),
      "; control, single N below sin(1/2):", sum(1 for N in range(1, 2001) if abs(iv.sin(N+iv.pi/4)).b < iv.sin(iv.mpf(1)/2).a), "(expected > 0)")
