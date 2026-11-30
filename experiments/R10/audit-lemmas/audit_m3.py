# Material 3 (R10-G). Category 4 only.
from fractions import Fraction as Fr
from math import gcd
from mpmath import iv, mp
iv.dps = 120; mp.dps = 120
PI = iv.pi; E = iv.exp(iv.mpf(1))
def dist(x):                               # interval for ||x||, nearest integer certified
    n = int(mp.nint((mp.mpf(x.a)+mp.mpf(x.b))/2)); r = x - n
    assert r.b < 0.5 and r.a > -0.5
    return abs(r), n

# (1) minimal multipliers and identity
bad = neg = idb = idneg = 0
for B in range(1, 61):
    for C in range(1, 61):
        g = gcd(B, C)
        u = next(u for u in range(1, C+1) if (u*B) % C == 0); v = u*B//C
        bad += (u, v) != (C//g, B//g); neg += (u, v) != (B//g, C//g)
        for A, A2 in ((3, -5), (0, 7)):
            # constant terms of (C/g)(Be-A)+(B/g)(C pi-A')
            c0 = -(C//g)*A-(B//g)*A2
            idb += Fr(c0) != -Fr(A*C+A2*B, g) or (C//g)*B != B*C//g or (B//g)*C != B*C//g
            idneg += Fr(c0) != -Fr(A*B+A2*C, g)
print("(1) minimality failures:", bad, "| NEG swapped multipliers:", neg,
      "| identity failures:", idb, "| NEG AB+A'C:", idneg)

# (2) exponent: from C<=g B^{1+eps}, B<=g C^tau: g >= C^{(1-tau(1+eps))/(2+eps)}; loss = eps(1+tau)/(2(2+eps)) <= eps/2
bad = neg = 0
for i in range(1, 41):
    tau = Fr(i, 40)
    for k in range(1, 41):
        eps = Fr(k, 40); ex = (1-tau*(1+eps))/(2+eps)
        bad += (1-tau)/2-ex != eps*(1+tau)/(2*(2+eps)) or (1-tau)/2-ex > eps/2
        neg += ex < (1-tau)/2            # i.e. the epsilon' cannot be dropped
print("(2) exponent failures:", bad, "| NEG (epsilon'=0) failures:", neg, "of 1600")

# (3) Dirichlet construction; g=gcd(tC,C)=C. C chosen with ||C pi|| ~ C^{-tau}, tau<1 (non-convergent choice)
def find_C(lo, tau):
    best = None
    for C in range(lo, lo+4000):
        eta, n = dist(C*PI); r = abs(float(mp.log(mp.mpf(eta.b)))/float(mp.log(C))+tau)
        if best is None or r < best[0]: best = (r, C, eta, n)
    return best[1:]
print("(3) C, tau_eff, omega, T, t, g=gcd(tC,C), u|Le|, v|Lpi|, ||tC(e+pi)||")
ok = True; neg3 = 0
for lo in (10**3, 10**5, 10**7, 10**9):
    C, eta, A2 = find_C(lo, 0.6)
    om = iv.mpf(int(round(float(1/mp.mpf(eta.b))**0.5)))
    q = 1/(om*eta); T = int(mp.floor(q.a)); assert T == int(mp.floor(q.b)) and T >= 1
    bound = iv.mpf(1)/(T+1)
    t = next(t for t in range(1, T+1) if dist(t*C*E)[0].b <= bound.a)
    Le, _ = dist(t*C*E); Lp = eta; g = gcd(t*C, C)
    s1 = (C//g)*Le; s2 = ((t*C)//g)*Lp
    tot, _ = dist(t*C*(E+PI))
    ok &= s1.b < (om*eta).a and s2.b <= (1/om).b and tot.b <= (om*eta+1/om).b and dist(t*C*PI)[0].b <= (T*eta).b
    neg3 += not any(dist(s*C*E)[0].b <= (bound/20).a for s in range(1, T+1))
    print("   ", C, round(-float(mp.log(mp.mpf(eta.b)))/float(mp.log(C)), 3), int(mp.mpf(om.a)), T, t, g,
          *[mp.nstr(mp.mpf(w.b), 4) for w in (s1, s2, tot)])
print("    inequalities hold:", ok, "| NEG bound 1/(20(T+1)) not attained in", neg3, "of 4 cases")
print("    degenerate C=0: ||0*pi|| =", mp.nstr(mp.mpf(dist(0*PI)[0].b), 4))
