"""Audit checks for section 2 (T1, T2). Category 4: exact algebra on random instances."""
from audit_common import *
import random
random.seed(202)
# Represent a + b*e as (a,b), treating e as a formal symbol. Under b0*(e+pi)=a0, pi = a0/b0 - e.
def check(a0, b0, v):
    A, B, C = v
    Lam = (Fr(A)+C*Fr(a0, b0), Fr(B)-C)           # A + B e + C pi
    X, Y = b0*A+a0*C, b0*(B-C)
    return (b0*Lam[0], b0*Lam[1]) == (X, Y)
cnt = 0
for _ in range(5000):
    a0, b0 = random.randint(-60, 60), random.randint(1, 60)
    v = [random.randint(-200, 200) for _ in range(3)]
    assert check(a0, b0, v); cnt += 1
print("(2.1) b*Lambda = X+Y e, exact, random cases passed:", cnt)
def phi(a0, b0, v): return (b0*v[0]+a0*v[2], b0*(v[1]-v[2]))
ker_ok = all(phi(a0, b0, (-a0, b0, b0)) == (0, 0) for a0 in range(-20, 21) for b0 in range(1, 20))
print("(-a,b,b) in ker phi:", ker_ok)
# rank of phi over Q is 2 (a 2x2 minor is b^2 != 0): columns (A,B): det [[b,0],[0,b]] = b^2
print("rank phi = 2 (minor b^2 != 0), hence dim ker = 1:", all(b0*b0 != 0 for b0 in range(1, 100)))
# brute force: integer vectors with small height; every independent pair has at least one non-kernel member
def indep(u, w):
    return any(u[i]*w[j]-u[j]*w[i] for i in range(3) for j in range(i+1, 3))
bad = 0; pairs = 0
for a0 in range(-3, 4):
    for b0 in range(1, 4):
        ker = [v for v in ((x, y, z) for x in range(-6, 7) for y in range(-6, 7) for z in range(-6, 7))
               if any(v) and phi(a0, b0, v) == (0, 0)]
        for i in range(len(ker)):
            for j in range(i+1, len(ker)):
                pairs += 1
                bad += indep(ker[i], ker[j])
print("independent pairs inside ker phi (height<=6):", bad, "of", pairs, "kernel pairs (expected 0)")
print("  negative control, (-a,b,-b) in ker phi for all cases:", all(phi(a0, b0, (-a0, b0, -b0)) == (0, 0) for a0 in range(-5, 6) for b0 in range(1, 6)), "(expected False)")
# Step 5 exponent bookkeeping, exact in exponents: c*(2b)^(-1-e/2) H^(-1-e/2) <= b H^(-1-e)  <=>  H^(e/2) <= b (2b)^(1+e/2)/c
for e2 in [Fr(1, 3), Fr(1), Fr(5, 2)]:
    assert (-1-e2/2) - (-1-e2) == e2/2
print("step 5: exponent difference (-1-eps/2)-(-1-eps)=eps/2 checked for sample eps")
# Independent observation used in the report: if 1,e,pi are Q-independent, T2 hypotheses hold for any 0<eps<1.
# The numerical illustration (not a proof): successive minimal points of |A+Be+Cpi| with max(|B|,|C|)=N.
from mpmath import mp
mp.dps = 60
E, PI = mp.e, mp.pi
best = None; mins = []
for N in range(1, 161):
    cand = None
    for B in range(0, N+1):
        for C in range(-N, N+1):
            if max(B, abs(C)) != N: continue
            x = B*E+C*PI; A = -int(mp.nint(x)); L = abs(A+x)
            if cand is None or L < cand[0]: cand = (L, (A, B, C))
    if best is None or cand[0] < best:
        best = cand[0]; mins.append((N, cand[0], cand[1]))
print("minimal points with max(|B|,|C|)<=160 (N, |Lambda|, v):")
for N, L, v in mins: print("  ", N, mp.nstr(L, 5), v)
print("largest N_{k+1}^2 * |Lambda_k| (Dirichlet bounds this by 1):", mp.nstr(max(mins[i][1]*mins[i+1][0]**2 for i in range(len(mins)-1)), 6))
print("consecutive minimal points linearly independent:", all(indep(mins[i][2], mins[i+1][2]) for i in range(len(mins)-1)))
