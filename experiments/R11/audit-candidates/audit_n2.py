# R11 skeptic audit, N2: identity, two linear conditions, small n, d_{n+1} / d_{n-1} bounds.
# Exact arithmetic for identities and positivity; mpmath.iv (outward rounding) for inequalities.
# Finite computation = category 4.
from fractions import Fraction as F
from math import comb, gcd, factorial
from itertools import product
import mpmath as mp
from mpmath import iv
iv.dps = 40; mp.mp.dps = 40
E, PI = iv.exp(iv.mpf(1)), iv.pi
def ivq(q): return iv.mpf(q.numerator)/iv.mpf(q.denominator)
def lcm1(n):
    r = 1
    for k in range(1, n+1): r = r*k//gcd(r, k)
    return r
def e_part(P):            # int_0^1 P e^x = al + A e
    al = A = 0; ck, ak = -1, 1
    for k, c in enumerate(P):
        if k: ck, ak = -k*ck, 1-k*ak
        al += c*ck; A += c*ak
    return al, A
def div(P):               # P=(1+x^2)S+u+vx
    R = list(P); S = [0]*max(0, len(P)-2)
    for k in range(len(P)-1, 1, -1):
        S[k-2] = R[k]; R[k-2] -= R[k]; R[k] = 0
    R += [0, 0]
    return S, R[0], R[1]
def integ(P): return sum((F(c, k+1) for k, c in enumerate(P)), F(0))

print("[1] e-coefficient of x^k equals (-1)^k D_k, constant (-1)^(k+1) k!")
D = [1, 0]
for k in range(2, 31): D.append((k-1)*(D[-1]+D[-2]))
ok = True; okn = True
for k in range(31):
    al, A = e_part([0]*k+[1])
    ok &= (A == (-1)**k*D[k] and al == (-1)**(k+1)*factorial(k))
    # independent: int x^k e^x = sum_j 1/(j!(k+j+1)), tail after J terms < 2/J!
    J = 60; s = sum(F(1, factorial(j)*(k+j+1)) for j in range(J))
    iv.dps = 80
    lhs = ivq(s)+iv.mpf([0, 1])*2/iv.mpf(factorial(J)); rhs = al+A*iv.exp(iv.mpf(1))
    okn &= not (rhs.b < lhs.a or rhs.a > lhs.b)
    iv.dps = 40
print("  exact k<=30:", ok, "| independent series enclosure overlaps:", okn)
print("  NEG control (D_k without sign) agrees for all k:", all(e_part([0]*k+[1])[1] == D[k] for k in range(31)))

print("[2] division identity and int 4P/(1+x^2) = 4 int S + u pi + 2 v log2 (mp.quad is diagnostic only)")
import random; random.seed(1)
okd = True; worst = mp.mpf(0)
for _ in range(50):
    n = random.randint(2, 12); P = [random.randint(-9, 9) for _ in range(n+1)]
    S, u, v = div(P)
    R = [0]*(n+1)
    for j, c in enumerate(S): R[j] += c; R[j+2] += c
    R[0] += u; R[1] += v
    okd &= R == P
    okd &= u == sum(c*[1, 0, -1, 0][k % 4] for k, c in enumerate(P)) and v == sum(c*[0, 1, 0, -1][k % 4] for k, c in enumerate(P))
    q = mp.quad(lambda x: 4*mp.polyval(P[::-1], x)/(1+x*x), [0, 1]); Is = integ(S)
    worst = max(worst, abs(q-(4*mp.mpf(Is.numerator)/Is.denominator+u*mp.pi+2*v*mp.log(2))))
print("  exact division and u=Re P(i), v=Im P(i):", okd, "| max quad difference:", mp.nstr(worst, 3))

print("[3] small degree: solutions of v=0, A=u")
for n in range(0, 4):
    sols = [P for P in product(range(-3, 4), repeat=n+1) if P[-1] and div(list(P))[2] == 0 and e_part(P)[1] == div(list(P))[1]]
    print("  deg", n, "count in box |c|<=3:", len(sols), "sample", sols[:2])

def nonneg(P, depth=0):
    """exact Bernstein certificate: True (>=0), False (negative value found), None (undecided)"""
    n = len(P)-1
    b = [sum(F(comb(i, j), comb(n, j))*P[j] for j in range(i+1)) for i in range(n+1)]
    def rec(b, d):
        if b[0] < 0 or b[-1] < 0: return False
        if min(b) >= 0: return True
        if d == 0: return None
        L = [b[0]]; R = [b[-1]]; c = b
        while len(c) > 1:
            c = [(x+y)/2 for x, y in zip(c, c[1:])]; L.append(c[0]); R.append(c[-1])
        a = rec(L, d-1)
        if a is False: return False
        z = rec(R[::-1], d-1)
        if z is False: return False
        return True if a and z else None
    return rec(b, 14)

print("[4] P>=0 on [0,1], deg 3..6, all solutions with |c3..c6|<=2 and least admissible c0")
cnt = und = 0; m1 = m2 = None; bad = 0; diff = 0
for c3, c4, c5, c6 in product(range(-2, 3), repeat=4):
    if (c3, c4, c5, c6) == (0, 0, 0, 0): continue
    tail = [c3-c5, c3-4*c4+22*c5-133*c6, c3, c4, c5, c6]
    while tail[-1] == 0: tail.pop()
    n = len(tail)
    if n < 3: raise SystemExit("unexpected degree")
    # least c0: start from float estimate minus 2
    mn = min(sum(c*(t/400)**(k+1) for k, c in enumerate(tail)) for t in range(401))
    c0 = int(-mn)-2
    while True:
        r = nonneg([c0]+tail)
        if r: break
        if r is None: und += 1
        c0 += 1
    P = [c0]+tail
    al, A = e_part(P); S, u, v = div(P)
    if not (v == 0 and A == u): bad += 1
    Lam = al+ivq(4*integ(S))+A*(E+PI)
    if Lam.a <= 0: bad += 1
    a1 = lcm1(n+1)*Lam; a2 = lcm1(n-1)*Lam*n*(n+1)
    if a1.a < 3 or a2.a < 3: bad += 1
    if (lcm1(n+1)*integ(P)).denominator != 1: diff += 1
    cnt += 1
    if m1 is None or a1.a < m1[0]: m1 = (a1.a, P)
    if m2 is None or a2.a < m2[0]: m2 = (a2.a, P)
print("  polynomials:", cnt, "undecided tests skipped:", und, "violations:", bad, "denominator failures:", diff)
print("  min d_(n+1) Lambda >=", mp.nstr(mp.mpf(m1[0]), 8), m1[1])
print("  min n(n+1) d_(n-1) Lambda >=", mp.nstr(mp.mpf(m2[0]), 8), m2[1])

# run 1 (audit_n2.run1_control_failed.out): the [5] box was too small (minimum 3.18), so the control did not fire.
# Larger box; floats only pre-select, the final value is an interval enclosure.
print("[5] NEG control: drop P>=0 and search for 0<d_(n+1)|Lambda|<3")
best = None; s_ep = float(mp.e+mp.pi)
for c3, c4, c5, c6 in product(range(-3, 4), repeat=4):
    base = [0, c3-c5, c3-4*c4+22*c5-133*c6, c3, c4, c5, c6]
    while base and base[-1] == 0: base.pop()
    n = len(base)-1
    if n < 3: continue
    al, A = e_part(base); S, u, v = div(base); I4 = 4*integ(S); d = lcm1(n+1)
    for c0 in range(-60, 61):
        # adding c0 changes (alpha, A) by (-c0, c0)
        L = abs(al-c0+float(I4)+(A+c0)*s_ep)*d
        if best is None or L < best[0]: best = (L, [c0]+base[1:])
P = best[1]; n = len(P)-1; al, A = e_part(P); S, u, v = div(P)
L = (al+ivq(4*integ(S))+A*(E+PI))*lcm1(n+1)
print("  P =", P, "v=0 and A=u:", v == 0 and A == u, "| d_(n+1) Lambda in [%s, %s]" % (mp.nstr(mp.mpf(L.a), 8), mp.nstr(mp.mpf(L.b), 8)),
      "| nonneg:", nonneg(P), "| nonzero and |.|<3 (control fires):", bool((L.a > 0 or L.b < 0) and -3 < L.a and L.b < 3))
print("[6] NEG control: P=x^2 has A,u,v =", e_part([0, 0, 1])[1], div([0, 0, 1])[1:], "(rejected since A!=u)")

print("[7] weight bound e^x+4/(1+x^2)>=3 on [0,1] by interval subdivision; control weight w_c")
mn = min((iv.exp(iv.mpf([t, t+1])/200)+4/(1+(iv.mpf([t, t+1])/200)**2)).a for t in range(200))
print("  certified lower bound:", mp.nstr(mp.mpf(mn), 6), ">=3:", mn >= 3)
for rho in (4, 3):
    w1 = rho-1-E
    print("  rho=%d: rho>1+e: %s ; w_c(1)=rho-1-e >0: %s" % (rho, bool((rho-1-E).a > 0), bool(w1.a > 0)))
print("  int w_c = rho-1-(e-1) = rho-e (exact)")
