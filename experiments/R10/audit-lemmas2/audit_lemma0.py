"""Audit checks for section 1 (Lemma 0). Category 4: finite checks, not a proof."""
from audit_common import *
import random
random.seed(101)
def J_exact(j):
    """J_j = int_0^1 (x(1-x))^j/j! e^x dx as (r,s) meaning r + s e, exact."""
    from math import comb
    # int_0^1 x^n e^x dx = r_n + s_n e, I_0 = -1 + e, I_n = e - n I_{n-1}
    I = [(Fr(-1), Fr(1))]
    for n in range(1, 2*j+1):
        r, s = I[-1]; I.append((-n*r, 1-n*s))
    R = S = Fr(0)
    for i in range(j+1):
        c = Fr(comb(j, i)*(-1)**i, factorial(j))
        R += c*I[j+i][0]; S += c*I[j+i][1]
    return R, S
N = 40
P, Q = [1, 3], [1, 1]
for j in range(1, N): P.append((4*j+2)*P[j]+P[j-1]); Q.append((4*j+2)*Q[j]+Q[j-1])
Js = [J_exact(j) for j in range(N+1)]
ok12 = all(Js[j] == ((-1)**j*-P[j], (-1)**j*Q[j]) for j in range(N+1) if j < N+1 and j < len(P))
print("(1.2) J_j = (-1)^j (Q_j e - P_j) exactly, j=0..%d: %s" % (len(P)-1, ok12))
ok11 = all(Js[j+1][0] == Js[j-1][0]-(4*j+2)*Js[j][0] and Js[j+1][1] == Js[j-1][1]-(4*j+2)*Js[j][1] for j in range(1, N))
print("(1.1) J_{j+1}=J_{j-1}-(4j+2)J_j exactly, j=1..%d: %s" % (N-1, ok11))
bad11 = all(Js[j+1][0] == Js[j-1][0]-(4*j+1)*Js[j][0] for j in range(1, N))
print("  negative control, factor 4j+1 instead of 4j+2 holds:", bad11, "(expected False)")
okW = all(abs(P[j]*Q[j-1]-P[j-1]*Q[j]) == 2 for j in range(1, N))
ok13 = all(Q[j] >= 6**(j-1) and Q[j+1] <= (4*j+3)*Q[j] for j in range(1, N))
print("determinant |W_j|=2:", okW, " (1.3):", ok13)
def Jiv(j):
    r, s = Js[j]; lo, hi = imul(s, E_LO, E_HI); return r+lo, r+hi
ok14 = all((lambda a, b: (lambda lo, hi: lo <= 2 <= hi and hi-lo < Fr(1, 10**60))(
        Q[j]*a[0]+Q[j-1]*b[0], Q[j]*a[1]+Q[j-1]*b[1]))(Jiv(j-1), Jiv(j)) for j in range(1, 26))
exact14 = all((Q[j]*Js[j-1][0]+Q[j-1]*Js[j][0], Q[j]*Js[j-1][1]+Q[j-1]*Js[j][1]) == (2, 0) for j in range(1, N))
print("(1.4) Q_j J_{j-1}+Q_{j-1}J_j = 2: exact", exact14, " enclosure (j<=25)", ok14)
pos = all(Jiv(j)[0] > 0 and Jiv(j+1)[1] < Jiv(j)[0] for j in range(0, 24))
print("J_j>0 and strictly decreasing, j=0..24 (enclosures):", pos)
print("Step 1 facts: J_0>1:", Jiv(0)[0] > 1, " J_1=3-e:", Js[1] == (3, -1), " 2<e<3<6 (so log2<1<log6):", 2 < E_LO and E_HI < 3)

# Step 7: 4j+3 <= 15+4 log Y whenever 6^{j-1} < 4Y, i.e. via exp: (4j-12)/4 = j-3 <= log Y
# equivalently e^{j-3} <= Y for the smallest admissible integer Y = floor(6^{j-1}/4)+1
bad = [j for j in range(1, 200) if E_HI**max(0, j-3) > 6**(j-1)//4+1]
print("Step 7: e^(j-3) <= smallest integer Y with 6^(j-1)<4Y, j=1..199, violations:", bad)

# The lemma: |X+Ye| >= c_eps Y^(-1-eps), eps = p/q rational, exact powers.
def lower_dist(Y):
    lo, hi = Y*E_LO, Y*E_HI
    n = (lo.numerator*2+lo.denominator)//(2*lo.denominator)  # nearest integer to Y*e
    best = None
    for X in (n-1, n, n+1):
        a, _ = abs_lo_hi(lo-X, hi-X)
        best = a if best is None or a < best else best
    return best
def holds(Y, p, q, K=None):
    # L*Y*K >= Y^(-eps) with K=120+32/eps; raise to q: (L*Y*K)^q * Y^p >= 1
    K = Fr(120)+Fr(32*q, p) if K is None else K
    L = lower_dist(Y)
    z = L*Y*K
    if z >= 1: return True
    return z**q * Fr(Y)**p >= 1
eps_list = [(1, 1), (1, 2), (1, 10), (1, 50), (3, 1), (10, 1)]
viol = {}
for p, q in eps_list:
    viol["%d/%d" % (p, q)] = sum(0 if holds(Y, p, q) else 1 for Y in range(1, 4001))
print("Lemma 0 on Y=1..4000, violations by eps:", viol)
Ys = sorted({abs(a*Q[j]+b*Q[j+1]) for j in range(0, 24) for a in range(-3, 4) for b in range(-3, 4)} - {0})
# structured Y built from the convergent denominators; the enclosure of e is narrower than 1e-100
viol2 = {"%d/%d" % (p, q): sum(0 if holds(Y, p, q) else 1 for Y in Ys) for p, q in eps_list}
print("Lemma 0 on %d structured Y up to %.2e, violations:" % (len(Ys), float(max(Ys))), viol2)
m = min((lower_dist(Y)*Y*Y, Y) for Y in range(1, 4001))
print("min over Y<=4000 of |X+Ye| Y^2 = %.6f at Y=%d (c_1=1/152=%.6f)" % (float(m[0]), m[1], 1/152))
print("  negative control, constant 0.29 in place of 1/152 (eps=1), violations on Y<=4000:",
      sum(0 if holds(Y, 1, 1, Fr(100, 29)) else 1 for Y in range(1, 4001)), "(expected > 0)")
print("identity 8(15+4/eps) = 120+32/eps and c_1=1/152:", all(8*(15+4/Fr(p, q)) == 120+32/Fr(p, q) for p, q in eps_list), 120+32 == 152)
