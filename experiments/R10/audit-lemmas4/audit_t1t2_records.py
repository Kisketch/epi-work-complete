# T2 / section 2.1: exact linear algebra; minimal points with rigorous integer enclosures of e and pi
from fractions import Fraction as Fr
from math import factorial
import random
from mpmath import iv
iv.dps = 60
random.seed(20261129)
fails = []; neg = []
def chk(name, ok):
    print(("PASS " if ok else "FAIL ") + name)
    if not ok: fails.append(name)
def control(name, detected):
    print(("DETECTED " if detected else "MISSED ") + "negative control: " + name)
    if not detected: neg.append(name)
def cross(u, v): return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
# --- T2 / step 5-6: general relation a0+b0 e+c0 pi=0 (T2 is (a0,b0,c0)=(-a,b,b))
def phi(v, r): return (r[2]*v[0]-r[0]*v[2], r[2]*v[1]-r[1]*v[2])
def phi_t2(v, a, b): return (b*v[0]+a*v[2], b*(v[1]-v[2]))
ok = True; okT = True; okk = True; okb = True
for _ in range(4000):
    r = (random.randint(-30, 30), random.randint(-30, 30), random.randint(1, 30))
    v = tuple(random.randint(-50, 50) for _ in range(3)); X, Y = phi(v, r)
    # c0*(A+Be+Cpi) with c0 pi=-a0-b0 e ; compare constant and e-coefficients
    ok &= (X == r[2]*v[0]-v[2]*r[0] and Y == r[2]*v[1]-v[2]*r[1])
    # independent numeric-free test: pick rational e-value s, define pi:=(-a0-b0 s)/c0
    s = Fr(random.randint(-99, 99), random.randint(1, 99)); p = (-r[0]-r[1]*s)/r[2]
    ok &= r[2]*(v[0]+v[1]*s+v[2]*p) == X+Y*s
    a, b = random.randint(-30, 30), random.randint(1, 30); X2, Y2 = phi_t2(v, a, b); p2 = Fr(a, b)-s
    okT &= b*(v[0]+v[1]*s+v[2]*p2) == X2+Y2*s
    w = tuple(random.randint(-4, 4) for _ in range(3))
    okk &= ((phi(w, r) == (0, 0)) == (cross(w, r) == (0, 0, 0))); k = random.randint(-5, 5)
    okk &= phi(tuple(k*x for x in r), r) == (0, 0) and phi_t2((-a*k, b*k, b*k), a, b) == (0, 0)
    h = max(map(abs, v)); okb &= abs(Y) <= (r[2]+abs(r[1]))*h and abs(Y2) <= 2*b*h
chk("(2.3) identity on 4000 random cases (exact, specialising e to a rational)", ok)
chk("(2.1) identity on 4000 random cases (exact)", okT)
chk("kernel of phi_0/phi is the stated line on samples (exact)", okk)
chk("|Y| bounds in (2.2),(2.4) on samples (exact)", okb)
a, b, s, v = 3, 2, Fr(5, 7), (1, 2, 5)
control("phi with sign error Y=b(B+C)", b*(v[0]+v[1]*s+v[2]*(Fr(a, b)-s)) != (b*v[0]+a*v[2]) + b*(v[1]+v[2])*s)
# --- rigorous enclosures
n = 120; e_lo = sum(Fr(1, factorial(i)) for i in range(n+1)); e_hi = e_lo + Fr(1, factorial(n)*n)
def atan_inv(q, terms):  # alternating series: consecutive partial sums bracket the value
    t = Fr(0); parts = []
    for i in range(terms):
        t += Fr((-1)**i, (2*i+1)*q**(2*i+1)); parts.append(t)
    return min(parts[-2:]), max(parts[-2:])
a5, a239 = atan_inv(5, 160), atan_inv(239, 60)
pi_lo, pi_hi = 16*a5[0]-4*a239[1], 16*a5[1]-4*a239[0]
K = 256; SC = 1 << K
def flo(x): return x.numerator*SC // x.denominator
E, PI = flo(e_lo), flo(pi_lo)
chk("scaled e,pi are within 2 units of the enclosures", flo(e_hi) <= E+1 and flo(pi_hi) <= PI+1)
# e in [E,E+2]/SC and pi in [PI,PI+2]/SC, so a value computed for (B,C) has error <= 2(|B|+|C|)/SC
def records(Rmax, Epar, PIpar):
    best = None; recs = []; lam_ok = True; und = False
    for R in range(1, Rmax+1):
        err = 4*R
        cand = [(R, c) for c in range(-R, R+1)] + [(x, R) for x in range(-R+1, R)]  # up to overall sign
        for B, C in cand:
            t = (B*Epar + C*PIpar) % SC
            m = min(t, SC-t)
            if best is None or m < best[0] - 2*err - (4*Rmax):
                A = -((B*Epar+C*PIpar) // SC) if t == m else -((B*Epar+C*PIpar) // SC) - 1
                best = (m, (A, B, C), R)
            elif abs(m-best[0]) <= 2*err+4*Rmax: und = True
        if recs and recs[-1][1] == best[1]: pass
        else: recs.append(best)
        if not ((best[0]+err)*(R+1)**2 <= SC): lam_ok = False
        if best[0] <= err: return recs, lam_ok, und, True
    return recs, lam_ok, und, False
Rmax = 1200
recs, lam_ok, und, zero = records(Rmax, E, PI)
recs = [r for r in recs]
chk(f"0<lambda(R)<=(R+1)^-2 for R<={Rmax} (rigorous integers)", lam_ok and not zero)
chk("no undecidable comparison between distinct values", not und)
print("records R_k:", [r[2] for r in recs])
print("records v_k:", [r[1] for r in recs])
pairs = list(zip(recs, recs[1:]))
chk("nu(v_k)=R_k", all(max(abs(v[1]), abs(v[2])) == R for _, v, R in recs))
chk("values strictly decrease", all(y[0] + 8*Rmax < x[0] for x, y in pairs))
chk("consecutive records are linearly independent (exact cross product)", all(cross(x[1], y[1]) != (0, 0, 0) for x, y in pairs))
chk("both values <= R_(k+1)^-2 (rigorous)", all((x[0]+4*Rmax)*y[2]**2 <= SC and (y[0]+4*Rmax)*y[2]**2 <= SC for x, y in pairs))
kap_lo = 1 + e_lo + pi_lo
chk("heights <= kappa_0 R_(k+1) (rigorous)", all(max(map(abs, w)) <= kap_lo*y[2] for x, y in pairs for w in (x[1], y[1])))
kap = 1 + iv.e + iv.pi
for num, den in ((1, 10), (1, 4), (1, 2)):
    ep = iv.mpf(num)/den; out = []; cons = True
    for x, y in pairs:
        R = iv.mpf(y[2]); thr = iv.exp((1-ep)*iv.log(R)); rhs = iv.exp((1+ep)*iv.log(kap))
        cond = bool(thr.a >= rhs.b); out.append(cond)
        lhs2 = iv.exp(-2*iv.log(R)); rhs2 = iv.exp(-(1+ep)*iv.log(kap*R))
        cons &= (cond == bool(lhs2.b <= rhs2.a))
    chk(f"step 14: the two forms of the inequality agree on all pairs, eps={num}/{den}; holds at pairs {out}", cons)
# negative controls
_, _, _, z2 = records(40, E, (E + SC))      # 'pi' replaced by 1+e: dependent
control("dependent triple (pi:=1+e) gives lambda=0", z2)
control("bound (R+1)^-2 replaced by (R+1)^-2/20", any((r[0]-4*Rmax)*20*(r[2]+1)**2 > SC for r in recs))
control("linear independence test accepts v and 2v", cross(recs[0][1], tuple(2*x for x in recs[0][1])) == (0, 0, 0))
print("SUMMARY fails:", fails, " missed controls:", neg)
