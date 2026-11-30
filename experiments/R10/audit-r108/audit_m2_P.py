"""Audit, material 2. [A]-[D] exact rational arithmetic unless stated; [E],[F] DIAGNOSTIC
evaluation of leading-order inequalities with sample constants. Category 4 only."""
from fractions import Fraction as Fr
from math import lcm, comb, log
from mpmath import mp, mpf
mp.dps=40
K=60
def ser_div(a,b,n):
    q=[]
    for k in range(n):
        s=Fr(a[k]) if k<len(a) else Fr(0)
        for i in range(1,min(k,len(b)-1)+1): s-=b[i]*q[k-i]
        q.append(s/b[0])
    return q
# [A] G0 = log(1+z(1-z)/5) from the log series
g=[Fr(0)]*(K+1)
for n in range(1,K+1):
    for i in range(n+1):
        k=n+i
        if k<=K: g[k]+=Fr((-1)**(n-1+i)*comb(n,i),n*5**n)
d=ser_div([1,-2],[5,1,-1],K)
print("[A] G0'=(1-2z)/(5+z-z^2) matches log series up to k=%d:"%K, all(d[k]==(k+1)*g[k+1] for k in range(K)))
def test(den): return [k for k in range(1,K+1) if any((g[i]*den(k)).denominator!=1 for i in range(1,k+1))]
L=lambda k: lcm(*range(1,k+1)) if k>=1 else 1
print("[A] failures of D_k | 5^k lcm(1..k):",test(lambda k:5**k*L(k)))
print("[A] NEG 5^(k-1) lcm(1..k), #failing k:",len(test(lambda k:5**(k-1)*L(k))))
print("[A] NEG 5^k only (no lcm), #failing k:",len(test(lambda k:5**k)))
# expansion at 1: G0'(1+w) = (-1-2w)/(5-w-w^2); compare with -(G0')(-w)
d1=ser_div([-1,-2],[5,-1,-1],K)
print("[A] Taylor at 1 rational, symmetric G0(1+w)=G0(-w):",all(d1[k]==-((-1)**k)*d[k] for k in range(K)))
print("[A] radius (sqrt21-1)/2 =",mp.nstr((mp.sqrt(21)-1)/2,12),"; G0(0),G0(1) =",g[0],mp.log(1+mpf(1)*(1-1)/5))
# [B] Machin
G=lambda z:16*mp.atan(z/5)-4*mp.atan(z/239)
print("[B] |G(1)-pi| =",mp.nstr(abs(G(mpf(1))-mp.pi),3),"; NEG |16atan(1/5)-4atan(1/238)-pi| =",
      mp.nstr(abs(16*mp.atan(mpf(1)/5)-4*mp.atan(mpf(1)/238)-mp.pi),3))
# Taylor coefficients of G at 1: G'(1+w)=80/(26+2w+w^2)-956/(57122+2w+w^2)
a=ser_div([80],[26,2,1],8); b=ser_div([956],[57122,2,1],8)
ex=[None]+[(a[k]-b[k])/(k+1) for k in range(8)]
nu=mp.taylor(G,1,8)
print("[B] max err of rational Taylor coeffs of G at 1, k=1..8:",mp.nstr(max(abs(nu[k]-mpf(ex[k].numerator)/ex[k].denominator) for k in range(1,9)),3))
# denominators of G^j up to order k (Machin at 0)
gm=[Fr(0)]*(K+1)
for k in range(1,K+1,2):
    s=(-1)**((k-1)//2); gm[k]=Fr(16*s,k*5**k)-Fr(4*s,k*239**k)
def mul(u,v,n):
    r=[Fr(0)]*(n+1)
    for i,x in enumerate(u):
        if x:
            for j in range(n+1-i):
                if v[j]: r[i+j]+=x*v[j]
    return r
pw=[Fr(1)]+[Fr(0)]*K; worst=0
for j in range(1,11):
    pw=mul(pw,gm,K); den=1
    for c in pw: den=lcm(den,c.denominator)
    worst=max(worst,log(den)/(K*(log(j+1)+1)))
print("[B] diag: max_j<=10 log D_%d(G^j)/(k(log(j+1)+1)) = %.3f (includes log(5*239)=%.3f per k)"%(K,worst,log(1195)))
# [C] height growth when dividing by (z-1)^s : (z^4-1)^s / (z-1)^s = (1+z+z^2+z^3)^s
def pmul(u,v):
    r=[0]*(len(u)+len(v)-1)
    for i,x in enumerate(u):
        if x:
            for j,y in enumerate(v): r[i+j]+=x*y
    return r
print("[C] dividing by (z-1)^s: degree L0=4s, log(height quotient/height dividend)/L0")
q=[1]; s=0
for s in range(1,81):
    q=pmul(q,[1,1,1,1])
    if s in (10,40,80): print("    s=%d L0=%d  %.4f"%(s,4*s,(log(max(q))-log(comb(s,s//2)))/(4*s)))
print("[C] contrast s=0 (no division): growth 0")
# [D] zero-estimate comparison is over C; T'=0 gives rational F: trivial linear algebra, no script.

# ---------- leading-order inequalities ----------
g0=mp.log(mpf(5)/4)      # lower bound for Green function of |z|<2 between points of the unit disc
lr=mp.log(2); Gmax=16*mp.atanh(mpf(2)/5)+4*mp.atanh(mpf(2)/239)
def system(M,P,m,L0,C,c1):
    """P points in |z|<=1 (P>1: rational points, log height <= log(P+1)), order M each,
       ONE rational equation per zero (the material's own count Z=PM)."""
    N=(L0+1)*(m+1)**2; Z=P*M; de=2*m
    if 2*Z>N: return None
    row=c1*(M*mp.log(M)+M*mp.log(2*m+2)+(L0*mp.log(P+1) if P>1 else 0))
    h=Z/(N-Z)*(row+mp.log(N))+mp.log(N)
    per=lr if P==1 else g0
    gain=per*Z
    grow=h+L0*lr+2*m+m*mp.log(Gmax+1)+mp.log(N)
    meas=C*de*(h+3*de+mp.log(N))
    return dict(N=N,Z=Z,h=h,gain=gain,grow=grow,meas=meas,de=de,ok=gain>grow+meas)
def Tmax(r,M,C,c1):
    lo,hi=mpf(0),M*10**6   # cap scales with M (a fixed 1e400 cap corrupted the M=1e1000 rows in run 1)
    f=lambda t:C*r['de']*(r['h']+c1*t*mp.log(t+M)+3*r['de']+mp.log(r['N']))+r['grow']<=r['gain']
    if not f(lo): return mpf(0)
    for _ in range(1400):
        mid=(lo+hi)/2
        if f(mid): lo=mid
        else: hi=mid
    return lo
print("[E] one point: m=K log M, kappa set by L0=M/8")
for (C,c1) in ((1,1),(10,3)):
    for e in (30,100,300):
        M=mpf(10)**e; m=mp.ceil(200*C*c1*mp.log(M)); r=system(M,1,m,mp.floor(M/8),C,c1)
        T=Tmax(r,M,C,c1)
        print("   C=%d c1=%d M=1e%d balanced=%s Z/N*delta*logM=%s (Z+T)/N=%s"%(C,c1,e,r['ok'],
              mp.nstr(r['Z']/r['N']*r['de']*mp.log(M),4),mp.nstr((r['Z']+T)/r['N'],3)))
M=mpf(10)**100; r=system(M,1,mpf(3),mp.floor(M/2),1,1)
print("[E] NEG m=3 fixed, L0=M/2: balanced =",None if r is None else r['ok'],"(expected False)")
print("[F] P points, L0=M, m=K log M, P=floor((m+1)^2/2): claim 'balance forces Z/N << 1/(delta log M)'")
for (C,c1) in ((1,1),(10,3)):
    for e in (30,100,300,1000):
        M=mpf(10)**e; K0=400*C*c1; m=mp.ceil(K0*mp.log(M)); P=mp.floor((m+1)**2/2)
        r=system(M,P,m,M,C,c1); T=Tmax(r,M,C,c1)
        print("   C=%d c1=%d M=1e%d P/M=%s balanced=%s Z/N=%s Z/N*delta*logM=%s T/M=%s T*delta*logM/M=%s (Z+P*T)/N=%s"%(
          C,c1,e,mp.nstr(P/M,2),r['ok'],mp.nstr(r['Z']/r['N'],5),mp.nstr(r['Z']/r['N']*r['de']*mp.log(M),4),
          mp.nstr(T/M,4),mp.nstr(T*r['de']*mp.log(M)/M,4),mp.nstr((r['Z']+P*T)/r['N'],4)))
M=mpf(10)**300; m=mp.ceil(mp.log(M)/4); r=system(M,mp.floor((m+1)**2/2),m,M,1,1)
print("[F] NEG m=log(M)/4 (K too small), same P rule: balanced =",r['ok'],"(expected False)")
