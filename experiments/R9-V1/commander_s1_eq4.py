# LOG-ONLY / NON-CANONICAL / DO NOT CITE
# Commander's completion of g0 item S1 (R9-V1 Step 2): compare eq. (4) of proofs/R8-U4a.md with
# 1/delta_n computed from the definition, exactly in Q(sqrt3), for 0 <= n <= 400.
# Standalone: it imports no project code. Finite check (category 4), not a proof.
from fractions import Fraction as F

def mul(x, y): return (x[0]*y[0] + 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def inv(x):
    n = x[0]*x[0] - 3*x[1]*x[1]
    return (x[0]/n, -x[1]/n)
def sign(x):                      # exact sign of a + b*sqrt3
    a, b = x
    if a >= 0 and b >= 0: return int(a > 0 or b > 0)
    if a <= 0 and b <= 0: return -1
    d = a*a - 3*b*b
    return ((d > 0) - (d < 0)) * (1 if a > 0 else -1)
def neg(x): return (-x[0], -x[1])
def add(x, y): return (x[0]+y[0], x[1]+y[1])
def scal(c, x): return (c*x[0], c*x[1])
S3 = (F(0), F(1))

def a(n): return 1 if n == 0 or n % 2 == 1 else 2      # sqrt3 = [1; 1, 2, 1, 2, ...]

def run(even_c=F(-1, 2), odd_c=F(1)):
    """Count n in 0..400 where eq. (4), with the given e_n/q_n coefficients, fails."""
    p0, q0, p1, q1 = 1, 0, a(0), 1
    tb = (F(2), F(-1)); tbpow = tb                     # tb = 2 - sqrt3; tbpow = tb^(2k+1) at n = 2k
    tbpow2 = mul(tb, tb)                               # tb^(2k+2) at n = 2k+1
    bad4 = bad_skeptic = cnt = 0
    for n in range(0, 401):
        if n > 0: p0, q0, p1, q1 = p1, q1, a(n)*p1 + p0, a(n)*q1 + q0
        eps = (F(-p1), F(q1))
        e = eps if sign(eps) > 0 else neg(eps)
        inv_delta = inv(scal(F(q1), e))                # 1/delta_n from delta_n = q_n |q_n sqrt3 - p_n|
        lead, c = (S3, even_c) if n % 2 == 0 else (scal(F(2), S3), odd_c)
        if add(lead, scal(c / q1, e)) != inv_delta: bad4 += 1
        # Skeptic's formulas: delta_2k = (1 + tb^(2k+1))/sqrt3, delta_(2k+1) = (1 - tb^(2k+2))/(2 sqrt3)
        if n % 2 == 0:
            d = mul(add((F(1), F(0)), tbpow), inv(S3)); tbpow = mul(tbpow, mul(tb, tb))
        else:
            d = mul(add((F(1), F(0)), neg(tbpow2)), inv(scal(F(2), S3))); tbpow2 = mul(tbpow2, mul(tb, tb))
        if d != scal(F(q1), e): bad_skeptic += 1
        cnt += 1
    return cnt, bad4, bad_skeptic

cnt, bad4, bs = run()
print("terms checked:", cnt, "| eq. (4) mismatches:", bad4, "| skeptic formula mismatches:", bs)
c1, w1, _ = run(even_c=F(1, 2))        # wrong sign in the even case
c2, w2, _ = run(odd_c=F(-1))           # wrong sign in the odd case
print("negative control, even sign flipped: mismatches", w1, "of", c1, "(expected 201, every even n)")
print("negative control, odd sign flipped: mismatches", w2, "of", c2, "(expected 200, every odd n)")
assert cnt == 401 and bad4 == 0 and bs == 0 and w1 == 201 and w2 == 200
print("=== DONE commander_s1_eq4: ALL PASS ===")
