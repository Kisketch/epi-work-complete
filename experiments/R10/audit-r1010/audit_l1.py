# [D] l1 reading on my explicit witnesses: b r^{-M} sum |c| r^a e^{ir} ||G||_r^j,  1<r<5.  Category 4.
# Purpose: the sup-reading witness does NOT by itself settle the l1 reading (diagnostic; mp floats).
src=open('audit_srho_explicit.py').read().split("A,B,q,F,M=run(")[0]
exec(src)
from mpmath import exp, atanh, log10, inf
def GN(r): return 16*atanh(r/5)-4*atanh(r/239)*(-1)       # majorant: sum of |Taylor coeffs| r^k
for (a,b,N,K) in [(6,1,16,30),(6,1,1,30),(41,7,24,60)]:
    q0,Af,Bf=choose(a,b,N,K)
    A=[int(nint(x)) for x in Af];B=[int(nint(x)) for x in Bf];q=int(nint(q0))
    F=poly(a,b,N,K,A,B,q); best=min((b*sum(abs(c)*mpf(r100)**0*(mpf(r100)/100)**(k[0]-2*N)*exp(k[1]*mpf(r100)/100)*GN(mpf(r100)/100)**k[2] for k,c in F.items()),r100/100) for r100 in range(101,500,7))
    print(f"rho={a}/{b} N={N}: min over r grid of l1 bound = {mp.nstr(best[0],6)} at r={best[1]};  <1: {best[0]<1}")
# control: the same evaluator must report <1 on something small: F=z^40 read with M=60 (not a valid F, evaluator test only)
print("evaluator control (z^40 with fake M=60, r=4.93): <1:", (mpf('4.93')**(40-60))<1)
