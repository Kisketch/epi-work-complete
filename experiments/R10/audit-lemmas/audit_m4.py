# Material 4 (C-3). Category 4 only.
from fractions import Fraction as Fr
from math import factorial, lcm
from mpmath import iv, mp
iv.dps = 700; mp.dps = 30
PI = iv.pi
def up(x): return mp.mpf(x.b)
def lo(x): return mp.mpf(x.a)

# (a) coefficients: Im((-1+i)^k)/(k k!) vs exact integration of the product series e^{-t} sin t
KM = 60
im = []; re_, im_ = 1, 0
for k in range(KM+1):
    im.append(im_); re_, im_ = -re_-im_, re_-im_       # multiply by (-1+i)
imn = []; u_, v_ = 1, 0
for k in range(KM+1):
    imn.append(v_); u_, v_ = u_-v_, u_+v_                # Im((1+i)^k), negative control
ex = [Fr((-1)**k, factorial(k)) for k in range(KM+1)]
sn = [Fr(0) if k % 2 == 0 else Fr((-1)**((k-1)//2), factorial(k)) for k in range(KM+1)]
pr = [sum(ex[j]*sn[k-j] for j in range(k+1)) for k in range(KM+1)]
f = [Fr(0)]+[4*pr[k]/k for k in range(1, KM+1)]
print("(a) coefficients k=1..60 agree:", all(f[k] == Fr(4*im[k], k*factorial(k)) for k in range(1, KM+1)),
      "| NEG Im((1+i)^k) agrees:", all(f[k] == Fr(4*imn[k], k*factorial(k)) for k in range(1, KM+1)))
# (b) ODE zF'''+(2+2z)F''+(2+2z)F'=0, and E-function arithmetic: |k! f_k| <= 4*2^{k/2}/k, lcm(1..k)*k! f_k integral
def c(k): return f[k] if 0 <= k <= KM else Fr(0)
def ode(al):
    r = []
    for n in range(KM-3):
        F1 = (n+1)*c(n+1); F1p = n*c(n)
        F2 = (n+2)*(n+1)*c(n+2); F2p = (n+1)*n*c(n+1)
        zF3 = (n+2)*(n+1)*n*c(n+2)
        r.append(zF3+2*F2+2*F2p+al*F1+2*F1p)
    return all(x == 0 for x in r)
print("(b) ODE coefficients vanish:", ode(2), "| NEG with 3F' instead of 2F':", ode(3))
print("    size and lcm(1..k) denominators:", all((factorial(k)*f[k])**2 <= Fr(16*2**k, k*k) and
      (lcm(*range(1, k+1))*factorial(k)*f[k]).denominator == 1 for k in range(1, KM+1)))

# (c) F(N) by exact partial sum + geometric tail (ratio <= 1.42N/(K+1) <= 1/2); check the two bounds
def F(N):
    K = 8*N+400; s = Fr(0); a, b = 1, 0; t = Fr(1)
    for k in range(1, K+1):
        a, b = -a-b, a-b; t = t*N/k
        s += Fr(4*b, k)*t
    # |term_k| <= 4 (1.42N)^k/(k k!), ratio <= 1.42N/(k+1) <= 1/2
    tail = 2*Fr(4)*Fr(142*N, 100)**(K+1)/((K+1)*factorial(K+1))
    x = iv.mpf(s.numerator)/s.denominator; e = iv.mpf(tail.numerator)/tail.denominator
    return x + iv.mpf([-1, 1])*e
b1 = b2 = n1 = n2 = n3 = und = 0; NM = 60
for N in range(1, NM+1):
    R = PI-F(N); w = iv.exp(iv.mpf(-N))/N
    b1 += not (up(abs(R)) <= lo(4*w)); n1 += lo(abs(R)) > up(2*w)
    q = R/(2*iv.sqrt(iv.mpf(2))*w)
    for ph, which in ((PI/4, 2), (iv.mpf(0), 3)):
        dlt = abs(q-iv.sin(N+ph)); bd = iv.sqrt(iv.mpf(2))/N
        if which == 2: b2 += not (up(dlt) <= lo(bd))
        else: n3 += lo(dlt) > up(bd)
    n2 += lo(abs(q-iv.sin(N+PI/4))) > up(iv.mpf(1)/(20*N))
print("(c) N=1..%d: |pi-F(N)|<=4e^-N/N failures:" % NM, b1, "| NEG constant 2 violated:", n1)
print("    |(pi-F)N e^N/(2 sqrt2) - sin(N+pi/4)| <= sqrt2/N failures:", b2,
      "| NEG 1/(20N) violated:", n2, "| NEG phase 0 violated:", n3)

# (d) adjacent integers
iv.dps = 50
P4 = iv.pi/4; thr = iv.sin(iv.mpf(1)/2); thr2 = iv.sin(iv.mpf(14)/10)
s = [abs(iv.sin(n+P4)) for n in range(1, 5002)]
print("(d) N=1..5000: pairs with max |sin| < sin(1/2):", sum(not (max(lo(s[i]), lo(s[i+1])) >= up(thr)) for i in range(5000)),
      "| NEG threshold sin(1.4) fails for", sum(max(up(s[i]), up(s[i+1])) < lo(thr2) for i in range(5000)), "pairs")
