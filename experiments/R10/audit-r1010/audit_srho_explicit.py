# RUN 2. Reason for change: in run 1 (audit_srho_explicit_run1.py/.out) control NEG4 (rho=6,N=1) was
# NOT a negative control -- N=1 also certifies rho=6 (bound 0.29<1). Kept here as an observation; the
# failing control is now rho=41/7, N=1. A dead line was removed. No change to any checked formula.
# Exact-rational certificate for explicit F from my S_rho construction (d=0). Category 4.
# F = z^{2N} + (x-1-z)^N [ (z-1) p~(z,x) + q( b(x+y) - a ) ],  x=e^z, y=G(z)
# p~ = sum_{k<=K} (A_k + B_k z)(x-1-z)^k,  A_k,B_k,q integers.
# Floating point (mp) is used ONLY to choose the integers; all checks below are exact
# (Fraction), the final bound = Taylor l1 partial sum + Cauchy tail, both upper bounds.
import sys, time
from fractions import Fraction as Fr
from math import comb, factorial
from mpmath import mp, mpf, nint
mp.dps = 120
def G_exact(T):
    g=[Fr(0)]*T
    for k in range(1,T,2):
        s=(-1)**((k-1)//2)
        g[k]=Fr(16*s,k*5**k)-Fr(4*s,k*239**k)
    return g
def mul(a,b,T):
    c=[a[0]*0]*T
    for i,x in enumerate(a[:T]):
        if x==0: continue
        for j in range(min(len(b),T-i)): c[i+j]+=x*b[j]
    return c
def choose(a,b,N,K):
    T=2*K+6
    psi=[mpf(1)/factorial(k+2) for k in range(T)]
    inv=[mpf(0)]*T; inv[0]=1/psi[0]
    for n in range(1,T): inv[n]=-sum(psi[k]*inv[n-k] for k in range(1,n+1))/psi[0]
    pw=[mpf(1)]+[mpf(0)]*(T-1)
    for _ in range(N): pw=mul(pw,inv,T)
    ge=G_exact(T)
    lam=[b*(mpf(1)/factorial(k)+mpf(ge[k].numerator)/ge[k].denominator) for k in range(T)]; lam[0]-=a
    lam1=b*(mp.e+mp.pi)-a
    q0=-1/((mp.e-2)**N*lam1)
    num=[pw[n]+q0*lam[n] for n in range(T)]
    p=[]; s=mpf(0)                      # -(num)/(z-1) = num/(1-z): partial sums
    for n in range(T): s+=num[n]; p.append(s)
    phi=[mpf(0),mpf(0)]+psi[:T-2]
    rem=p[:]; P=[mpf(1)]+[mpf(0)]*(T-1); A=[];B=[]
    for k in range(K+1):                # triangular: phi^k ~ z^{2k}/2^k
        lead=P[2*k]; ak=rem[2*k]/lead
        for n in range(T): rem[n]-=ak*P[n]
        zP=[mpf(0)]+P[:-1]; bk=rem[2*k+1]/zP[2*k+1]
        for n in range(T): rem[n]-=bk*zP[n]
        A.append(ak);B.append(bk); P=mul(P,phi,T)
    return q0,A,B
def poly(a,b,N,K,A,B,q):
    """F as dict {(i_z,i_x,i_y):int}"""
    F={}
    def add(c,iz,ix,iy):
        if c: F[(iz,ix,iy)]=F.get((iz,ix,iy),0)+c
    def add_phi(n,c,dz,dx,dy):          # c*z^dz x^dx y^dy*(x-1-z)^n
        for i in range(n+1):
            for j in range(n-i+1):
                add(c*comb(n,i)*comb(n-i,j)*(-1)**(n-i), dz+j, dx+i, dy)
    add(1,2*N,0,0)
    for k in range(K+1):
        add_phi(N+k,-A[k],0,0,0); add_phi(N+k,A[k]-B[k],1,0,0); add_phi(N+k,B[k],2,0,0)
    add_phi(N,-q*a,0,0,0); add_phi(N,q*b,0,1,0); add_phi(N,q*b,0,0,1)
    return {k:v for k,v in F.items() if v}
def taylor_from_monomials(F,T):
    ge=G_exact(T); out=[Fr(0)]*T
    for key in {(i,j) for (_,i,j) in F}:
        i,j=key
        s=[Fr(i**n,factorial(n)) for n in range(T)]
        for _ in range(j): s=mul(s,ge,T)
        for (iz,ii,jj),c in F.items():
            if (ii,jj)==key:
                for n in range(iz,T): out[n]+=c*s[n-iz]
    return out
def g_series(a,b,N,K,A,B,q,T):
    psi=[Fr(1,factorial(k+2)) for k in range(T)]
    phi=[Fr(0),Fr(0)]+psi[:T-2]
    acc=[Fr(0)]*T
    for k in range(K,-1,-1):
        acc=mul(phi,acc,T); acc[0]+=A[k]; acc[1]+=B[k]
    br=[(acc[n-1] if n else 0)-acc[n] for n in range(T)]
    ge=G_exact(T)
    for n in range(T): br[n]+=q*b*(Fr(1,factorial(n))+ge[n])
    br[0]-=q*a
    for _ in range(N): br=mul(psi,br,T)
    br[0]+=1
    return br
def up_exp(m,terms=60):                 # rational upper bound for e^m, integer m<=4
    s=sum(Fr(m**k,factorial(k)) for k in range(terms))
    return s+2*Fr(m**terms,factorial(terms))
def cert(a,b,N,K,A,B,q,T):
    r=Fr(101,100); R2=4
    g=g_series(a,b,N,K,A,B,q,T)
    part=sum(abs(g[n])*r**n for n in range(T))
    E=up_exp(R2); ph=E-1-R2; ps=ph/R2**2
    GM=Fr(16*4,5)/(1-Fr(16,25))+Fr(4*4,239)/(1-Fr(16,239**2))
    maj=1+ps**N*((R2+1)*sum((abs(A[k])+abs(B[k])*R2)*ph**k for k in range(K+1))+abs(q)*(b*(E+GM)+abs(a)))
    t=r/R2; tail=maj*t**T/(1-t)
    return part+tail, tail, g
def A_line(F,a,b,m2=1):
    """b^{m2} A_F(x, a/b - x) as coefficient dict, exact"""
    from collections import defaultdict
    out=defaultdict(Fr)
    for (iz,i,j),c in F.items():
        for l in range(j+1):
            out[i+l]+=c*comb(j,l)*(-1)**l*Fr(a,b)**(j-l)*b**m2
    return {k:v for k,v in out.items() if v}
def run(a,b,N,K,T):
    t0=time.time()
    q0,Af,Bf=choose(a,b,N,K)
    A=[int(nint(x)) for x in Af];B=[int(nint(x)) for x in Bf];q=int(nint(q0))
    bound,tail,g=cert(a,b,N,K,A,B,q,T)
    print(f"rho={a}/{b} N={N} K={K} T={T} q={q}  b*(sup upper bound)={float(b*bound):.6f}  (b*tail={float(b*tail):.2e})  <1: {b*bound<1}")
    F=poly(a,b,N,K,A,B,q)
    dz=max(k[0] for k in F);dx=max(k[1] for k in F);dy=max(k[2] for k in F)
    print(f"   monomials={len(F)} deg_z={dz} deg_x={dx} deg_y={dy} log10 H(F)={len(str(max(abs(v) for v in F.values())))-1}")
    print("   EXACT b*A_F(x,a/b-x) =",{k:str(v) for k,v in A_line(F,a,b).items()})
    M=2*N; tt=taylor_from_monomials(F,M+6)
    print("   EXACT ord_0 F >= 2N:",all(c==0 for c in tt[:M])," Taylor(F)/z^{2N} agrees with g-series on 6 coeffs:",tt[M:M+6]==g[:6], " g(0)=",float(g[0]))
    print(f"   time {time.time()-t0:.1f}s"); sys.stdout.flush()
    return A,B,q,F,M
A,B,q,F,M=run(6,1,16,30,150)
print("--- negative controls ---")
b0,_,_=cert(6,1,16,30,A,B,0,150); print("NEG1 q=0 (then F(1)=1): bound<1?",b0<1,float(b0))
b1,_,_=cert(6,1,16,30,A,B,-q,150); print("NEG2 q->-q: bound<1?",b1<1,f"{float(b1):.3e}")
F2=dict(F); kk=next(k for k in F2 if k[0]==0); F2[kk]+=1
print("NEG3 one coefficient +1, ord_0>=2N?",all(c==0 for c in taylor_from_monomials(F2,M)))
def small(a,b,N):
    q0,Af,Bf=choose(a,b,N,30)
    return b*cert(a,b,N,30,[int(nint(x)) for x in Af],[int(nint(x)) for x in Bf],int(nint(q0)),150)[0]
v=small(6,1,1); print("OBS  rho=6, N=1: bound =",float(v)," <1?",v<1,"(not a negative control)")
v=small(41,7,1); print("NEG4 rho=41/7, N=1 (psi^N too weak to kill rounding errors): bound =",float(v)," <1?",v<1)
print("A_F on the WRONG line rho'=5 (must not be constant): #coeffs =",len(A_line(F,5,1)))
print("--- second rho from the listed four ---")
run(41,7,24,60,220)
