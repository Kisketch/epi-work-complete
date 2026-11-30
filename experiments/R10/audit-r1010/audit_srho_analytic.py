# Strict (outward-rounded mpmath.iv) checks of the analytic constants in my proof of
#   e+pi != rho  ==>  S_rho (sup reading, d=0).     Category 4 (constants only).
# phi=e^z-1-z=z^2 psi, psi(z)=int_0^1 (1-t)e^{tz}dt.
from mpmath import iv
iv.dps = 40
def Phi(x): return iv.exp(x)-1-x           # real argument
def minphi_lower(Rs, n):
    """rigorous lower bound for min |phi| on |z|=R : mesh + Lipschitz (|phi'|<=e^R-1)"""
    R = iv.mpf(Rs); best=None; arg=None
    for k in range(n+1):                   # upper half circle; conjugation symmetry
        th = iv.pi*k/n
        x, y = R*iv.cos(th), R*iv.sin(th)
        ex = iv.exp(x)
        re = ex*iv.cos(y)-1-x; im = ex*iv.sin(y)-y
        a = iv.sqrt(re**2+im**2).a
        if best is None or a < best: best, arg = a, k
    slack = (iv.exp(R)-1)*R*iv.pi/(2*n)    # any point is within half an arc step of a node
    return (iv.mpf(best)-slack).a, arg
r = iv.mpf(101)/100
phir = Phi(r); psir = phir/r**2
print("phi(r), r=1.01  in", phir)
print("sup|psi| on |z|<=r = psi(r) in", psir)
print("CHECK phi(r)<1:", phir.b < 1, " psi(r)<1:", psir.b < 1)
print("CHECK R=1.55 < pi/2 (=> Re psi>0 on |z|<=R => psi has no zero):", (iv.mpf('1.55')-iv.pi/2).b < 0)
n = 2000
lo, k = minphi_lower('1.55', n)
print("R=1.55: rigorous min|phi| >=", lo, "(mesh argmin k/n =", k, "/", n, "; k=n is z=-R)")
print("CHECK min_{|z|=R}|phi| > phi(r):", (iv.mpf(lo)-phir).a > 0)
print("--- negative controls (each must print False) ---")
print("NEG1 R=1.50, phi(-R) > phi(r)?", (Phi(-iv.mpf('1.5'))-phir).a > 0, Phi(-iv.mpf('1.5')))
r2 = iv.mpf('1.15')
print("NEG2 r=1.15, phi(r) < 1?", Phi(r2).b < 1, Phi(r2))
print("NEG3 R=1.60 < pi/2 ?", (iv.mpf('1.60')-iv.pi/2).b < 0)
