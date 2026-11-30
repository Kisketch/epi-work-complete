# Independent recount of section 2.1 records: for each R recompute lambda(R) shell minima by a different method, with an evaluation counter.
from fractions import Fraction as Fr
from math import factorial
import time
t0 = time.time()
n = 120; e_lo = sum(Fr(1, factorial(i)) for i in range(n+1))
def at(q, N): return sum(Fr((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(N))
pi_ap = 16*at(5, 160)-4*at(239, 60)
K = 200; SC = 1 << K; HALF = SC >> 1
E = int(e_lo*SC); P = int(pi_ap*SC)
Rmax = 600; count = 0
shell = [None]*(Rmax+1)
# full half-plane enumeration (C>0, or C=0 and B>0) instead of shell enumeration
for C in range(0, Rmax+1):
    for B in range(-Rmax, Rmax+1):
        if C == 0 and B <= 0: continue
        count += 1
        x = (B*E + C*P + HALF) % SC - HALF
        a = -x if x < 0 else x
        nu = max(abs(B), C)
        if shell[nu] is None or a < shell[nu][0]: shell[nu] = (a, B, C)
expected = ((2*Rmax+1)**2-1)//2
print("evaluations", count, "expected", expected, "PASS" if count == expected else "FAIL")
lam = []; cur = None
for R in range(1, Rmax+1):
    if cur is None or shell[R][0] < cur[0]: cur = shell[R]+(R,)
    lam.append(cur)
recs = []
for R, c in enumerate(lam, 1):
    if not recs or recs[-1][3] != c[3]: recs.append(c)
print("records R_k", [r[3] for r in recs])
print("records (B,C)", [(r[1], r[2]) for r in recs])
ERR = 8*Rmax
print("(2.5)", "PASS" if all(0 < lam[R-1][0]-ERR and (lam[R-1][0]+ERR)*(R+1)**2 <= SC for R in range(1, Rmax+1)) else "FAIL")
print("(2.6) lambda(R_(k+1)-1)=lambda(R_k)", "PASS" if all(lam[y[3]-2] == x for x, y in zip(recs, recs[1:])) else "FAIL")
print("control (2.6) off by one lambda(R_(k+1))=lambda(R_k):", "DETECTED" if all(lam[y[3]-1] != x for x, y in zip(recs, recs[1:])) else "MISSED")
print("control count with C=0,B<=0 not removed:", "DETECTED" if (2*Rmax+1)*(Rmax+1) != count else "MISSED")
print("elapsed %.2f s" % (time.time()-t0))
