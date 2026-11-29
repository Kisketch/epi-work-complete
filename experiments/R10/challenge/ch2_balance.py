"""R10 route challenge, test 2 (category 4 / heuristic bookkeeping; NOT a theorem).

(a) Scheme W: functions w, X=e^w, E=exp(e^w) at w_k = i*pi*k, where (w,X,E)=(i pi k,(-1)^k,e^{+-1}).
    It uses e^{i pi}=-1.  Under e+pi in Q all values and derivatives lie in Q(i,e).
    Leading-order bookkeeping (logs): multiplicity T at k=-K..K (B=2K+1 points), degrees L1,L2,L3,
    half-plane Re w<c, growth L3*e^c + L2*c, Cauchy loss T log T, coefficient height cost
    (BT/(N-BT))*T log T with N=L1*L2*L3 > B*T, degree in e: D=(L1-1)+(L3-1), size h=T log T+log H.
    Generous contradiction test: ratio = (net smallness)/(D*h) must exceed 1 (constant 1, not Gelfond's).
(b) Green-function check: total gain of zeros i*pi*k in {Re w<c} is ~2c per unit multiplicity,
    and needs K of size ~c.
(c) Scheme P: polynomial forms sum c z^a e^{iz} G^j (0<=i,j<=m), one point, Siegel only.
    Checks that SIZES can be balanced once m >> log n, so size is not what fails there.
"""
from math import log, pi, exp, sqrt
from functools import lru_cache
GRID=sorted({int(2*1.5**i) for i in range(0,22)})   # 2 .. ~10^4, wide enough that optima are interior
@lru_cache(maxsize=None)
def gcache(c,K): return green_halfplane(c,K) if K>0 else log(2*c)

def green_halfplane(c,K):
    # zeros at i*pi*k, 0<|k|<=K, evaluated at w=0; plus the zero at 0 (local term log(2c))
    s=sum(log(abs(complex(2*c,pi*k))/(pi*k)) for k in range(1,K+1))*2
    return s+log(2*c)

print("(b) gain per unit multiplicity in the half-plane, compared with 2c")
for c in (2.0,5.0,10.0,20.0,40.0):
    row=[]
    for mult in (0.25,1,4,16,64):
        K=max(1,int(mult*c)); row.append(f"K={K}:{green_halfplane(c,K):.3f}")
    print(f" c={c:5.1f} 2c={2*c:6.1f}  "+"  ".join(row))

print("\n(a) scheme W: best generous ratio over a grid (needs >1 along T->infinity)")
def best(logT):
    best=(-9,None)
    # all quantities divided by T
    for Kf in (0,0.1,0.35,0.5,0.75,1,1.5,2,4):
        K=int(Kf*logT); B=2*K+1
        for L1 in GRID:
            for L3 in GRID:
                D=(L1-1)+(L3-1)
                for cf in (0.6,0.8,0.9,1.0):
                    c=cf*(logT-log(L3))
                    if c<=1: continue
                    gain=gcache(c,K)
                    grow=L3*exp(c-logT)
                    for lam in (1.5,3,5,10,30,100):   # N = lam*B*T
                        L2=lam*B/(L1*L3)                    # L2/T
                        logH=logT/(lam-1)
                        net=gain-grow-L2*c-logT-logH
                        r=net/(D*(logT+logH))
                        if r>best[0]: best=(r,(K,L1,L3,round(cf,2),lam))
    return best
for e10 in (6,12,25,50,100,200,400):
    lt=e10*log(10); r,par=best(lt)
    print(f" T=10^{e10:<3d}: max ratio={r:8.4f}   ratio*sqrt(log T)={r*sqrt(lt):8.3f}   at (K,L1,L3,cfrac,lambda)={par}")

print("\n(c) scheme P: G=16atan(z/5)-4atan(z/239), z=1, radius 5; M=x*n, r=4.5")
print("    test: (M-n)log r - logH >  C*(2m)*(logH+log n+2m*log(2m)) for C=1 (size only; NON-VANISHING NOT INCLUDED)")
def schemeP(n,m,x):
    M=x*n; N=(n+1)*(m+1)**2
    if N<=M: return None
    Lrow=log(M)+log(5*239)+1+log(m+1)+log(m+2)      # crude per-k row cost, includes k!, G-denominators
    logH=M*(M*Lrow+3*m)/(N-M)+log(N)   # +3m per row: size of e^{iz}G^j coefficients
    lhs=(M-n)*log(4.5)-logH-(4.5+3.4)*m-log(N)   # e^{4.5m} and sup|G|^m on |z|=4.5 (<e^{3.4}, checked below)
    return lhs/(2*m*(logH+log(n+1)+2*m*log(2*m))), logH/n
for n in (10**5,10**8,10**12,10**16):
    for f in (0.5,2,8,32,128,512):
        m=int(f*log(n))
        rb=max((schemeP(n,m,x) or (-9,0))+(x,) for x in (1.2,1.5,2,3,4))
        print(f"  n=10^{round(log(n)/log(10))} m={m:4d}: best size ratio={rb[0]:8.3f} (x={rb[2]}, logH/n={rb[1]:.3f})")

from mpmath import mp, mpf, atan, mpc, expj
mp.dps=20
sup=max(abs(16*atan(4.5*expj(2*mp.pi*k/2000)/5)-4*atan(4.5*expj(2*mp.pi*k/2000)/239)) for k in range(2000))
print("sampled sup|G| on |z|=4.5:",mp.nstr(sup,8)," e^3.4 =",mp.nstr(mp.e**3.4,8)," (sampling only)")
print("Category 4: heuristic bookkeeping only; neither feasibility nor impossibility is proved.")
