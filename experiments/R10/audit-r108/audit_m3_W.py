"""Audit, material 3. [A],[B] exact/numeric identity checks; [C] Green sums (floating, diagnostic);
[D],[E] DIAGNOSTIC leading-order inequalities with sample constants. Category 4 only.

Family tested in [D] (T->oo): x=log T-log(16K), P=ceil(x), L0=L2=ceil(K log T), L1=floor(T/16).
Extrapolation target: a NEW point next to the block, derivative order t (t=0 first).
One equation per zero (the material's own N>>PT); the cost of expanding in Z[i][theta] is
modelled by taking unknown coefficients in Z[i][theta] of degree <=L0+L2:
equations/unknowns <= 2*PT/N, value degree <= 2(L0+L2)."""
from mpmath import mp, mpf
from math import comb
mp.dps=40
# [A] exact derivatives of e^{iw} exp(j e^w): (d/dw) maps c*z^n -> c*(n z^n + j z^{n+1}) after factoring exp(jz)
def coeffs(i,j,t):
    c={i:1}
    for _ in range(t):
        d={}
        for n,v in c.items():
            if n*v: d[n]=d.get(n,0)+n*v
            if j*v: d[n+1]=d.get(n+1,0)+j*v
        c=d
    return c
bad=0;cnt=0;neg=0;negn=0
for i in range(0,7):
    for j in range(0,5):
        for t in range(0,26):
            S=sum(abs(v) for v in coeffs(i,j,t).values()); cnt+=1
            if S>(i+j+t)**t: bad+=1
            if t>=6 and j>=1:
                negn+=1
                if S*S>(i+j+t)**t: neg+=1      # S > (i+j+t)^(t/2)
print("[A] sum|coef| <= (i+j+t)^t : cases",cnt,"failures",bad)
print("[A] NEG bound (i+j+t)^(t/2): fails in",neg,"of",negn,"cases with t>=6,j>=1")
f=lambda w: mp.exp(2*w)*mp.exp(3*mp.exp(w))
for k in (0,1,2):
    w0=mp.mpc(0,mp.pi*k); z=(-1)**k
    num=mp.diff(f,w0,4); c=coeffs(2,3,4)
    print("[A] k=%d order 4 derivative vs exact formula, err=%s"%(k,mp.nstr(abs(num-sum(v*z**n for n,v in c.items())*mp.exp(3*z)),3)))
# [B] R10-W : f0 = exp(e^{2w}-1); derivative operator on polynomials in z=e^w times f0: n z^n + 2 z^{n+2}
def c0(t):
    c={0:1}
    for _ in range(t):
        d={}
        for n,v in c.items():
            if n: d[n]=d.get(n,0)+n*v
            d[n+2]=d.get(n+2,0)+2*v
        c=d
    return c
f0=lambda w: mp.exp(mp.exp(2*w)-1)
for k in (0,1,3):
    w0=mp.mpc(0,mp.pi*k)
    print("[B] k=%d: f0^(t)(i pi k), t=0..5, exact ints %s, max err %s"%(k,[sum(c0(t).values()) for t in range(6)],
      mp.nstr(max(abs(mp.diff(f0,w0,t)-sum(c0(t).values())) for t in range(6)),3)))
w0=mp.mpc(0,mp.pi/2)
print("[B] NEG at i pi/2: f0 =",mp.nstr(f0(w0),8),"(e^{-2}, not 1)")
# [C] Green sums
def gam(x,P):
    s=mpf(0)
    for k in range(1,P+1): s+=mp.log(mp.coth(mp.pi**2*k/(4*x)))
    return s
viol=0;neg=0;n=0
for x in (2,3,5,10,20,40,80,160):
    for P in (1,2,3,5,10,20,50,100,400):
        if P>6*x+10: continue
        g=gam(mpf(x),P); n+=1
        two=2*g
        if not(g<mpf(x)/2 and two<x and g<P*mp.log(x+2)): viol+=1
        if P>=x and not(g<mpf(x)/4): neg+=1
print("[C] one-sided sum < x/2, two-sided < x, sum < P log(x+2): tests",n,"violations",viol)
print("[C] NEG claim one-sided sum < x/4 for P>=x: violated",neg,"times (expected >0)")
print("[C] P=x: gamma/x =",[ (x,mp.nstr(gam(mpf(x),x)/x,5)) for x in (10,40,160,640)])
# [D],[E]
def sysW(lT,K,C,c1,orderT=False):
    T=mp.e**lT; x=lT-mp.log(16*K); 
    if x<2: return None
    P=int(mp.ceil(x)); L=mp.ceil(K*lT); L1=mp.floor(T/16); N=(L+1)**2*(L1+1)
    kap=2*P*T/N
    if kap>mpf(1)/2: return None
    side=L*mp.log(mp.pi*(P+1)+10*x+10)           # |w|^{L0} contribution (values, growth majorant)
    row=c1*(T*mp.log(T+L1+L)+side+mp.log(N)+2*L)
    h=kap/(1-kap)*row+mp.log(N)+2*L
    hv=h+(c1*T*lT if orderT else 0)+side+2*L       # height of the value
    g=gam(x,P) ; gain=T*g
    grow=h+L1*x+L*mp.e**x+side+mp.log(N)
    if orderT: grow+=T*lT-T*mp.log(x)
    de=4*L
    meas=C*de*(hv+de)
    return dict(T=T,x=x,P=P,L=L,N=N,kap=kap,h=h,gain=gain,grow=grow,meas=meas,de=de,ok=gain>grow+meas,
                side=side,row=row)
def tmax(r,lT,C,c1):
    lo,hi=mpf(0),r['T']
    def ok(t):
        cost=c1*t*(lT+mp.log(2)) 
        return C*r['de']*(r['h']+cost+r['side']+2*r['L']+r['de'])+r['grow']+cost<=r['gain']
    if not ok(lo): return mpf(0)
    for _ in range(400):
        m=(lo+hi)/2
        if ok(m): lo=m
        else: hi=m
    return lo
print("[D] order t=0 at a new point (no derivative height, no Cauchy loss)")
for (C,c1) in ((1,1),(5,2)):
    K=8192*C*c1
    for lT in (200,500,2000):
        r=sysW(mpf(lT),mpf(K),C,c1)
        t=tmax(r,mpf(lT),C,c1)
        print("   C=%d c1=%d logT=%d x=%s P=%d L0=L2=%s kappa=%s gamma/x=%s grow/gain=%s meas/gain=%s balanced=%s h/(T logT)=%s tmax/T=%s P*tmax/N=%s"%(
          C,c1,lT,mp.nstr(r['x'],5),r['P'],mp.nstr(r['L'],8),mp.nstr(r['kap'],3),mp.nstr(r['gain']/r['T']/r['x'],4),
          mp.nstr(r['grow']/r['gain'],4),mp.nstr(r['meas']/r['gain'],4),r['ok'],mp.nstr(r['h']/(r['T']*lT),3),
          mp.nstr(t/r['T'],3),mp.nstr(r['P']*t/r['N'],3)))
print("[D] L2*e^x/(T*x) and L1/T: both must stay bounded:",
      [(lT,mp.nstr(mp.ceil(8192*lT)*mp.e**(lT-mp.log(16*8192))/(mp.e**lT*(lT-mp.log(16*8192))),4)) for lT in (200,2000)],"1/16")
print("[E] NEG (i) K=1:",[ (lT,(lambda r: None if r is None else r['ok'])(sysW(mpf(lT),mpf(1),1,1))) for lT in (200,2000)])
print("[E] NEG (ii) same family but target order t=T (the material's h>>T log T):",
      [(lT,sysW(mpf(lT),mpf(8192),1,1,True)['ok']) for lT in (200,500,2000)])
