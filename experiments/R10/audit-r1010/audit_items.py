# RUN 2. Reasons: (a) in run 1 the item-2 control "M=e^{P} size (P=200,M=1e200)" was not negative for C=1
# (log M was not >> A*P*log P); replaced by P=10, M=1e250. (b) low-order W sampled only K<=400, where the
# theta-coefficient d^1 margin is negative (model constant 3 in the height); K=2000, 10000 added to test
# "K large enough". Formulas unchanged. Run 1 kept as audit_items_run1.py/.out
# Part B items 1,2,3,5,6,7,9. Category 4.
# [E] = exact integer/rational arithmetic.  [D] = floating DIAGNOSTIC of a leading-order MODEL
# (constants C written in the code; sample points listed); proves nothing asymptotically.
from fractions import Fraction as Fr
from math import log, sqrt, ceil, floor, pi, e, tanh
from random import Random
def hdr(s): print("\n=== "+s)

hdr("ITEM 1 [D] P with deg B<=0: upper bound for log(b^{m2}|F(1)|)/M ; r=4, per-equation log height = 3 M log M, b=7")
def P_model(M,K,compress=True,C0=10.0,m=None):
    L0=M//2; m=m or ceil(K*log(M)); N=(L0+1)*(m+1)**2; dl=2*m
    eqs=M+(dl if compress else 0)
    h=eqs/(N-eqs)*(3*M*log(M)+log(N)); up=m*log(7)+log(N)+h+dl*log(60)-(M-L0)*log(4)
    cost=0 if compress else C0*dl**2*(h+dl+log(N))
    return (up+cost)/M
for M in (10**4,10**6,10**8,10**12): print(" M=%.0e"%M,"deg0,K=3: %.4f"%P_model(M,3),"| NEG d=delta with d^2 measure: %.1f"%P_model(M,3,False),"| NEG m1=m2=1, deg0: %.3f"%P_model(M,3,True,m=1))

hdr("ITEM 2 [E]/[D] points 1-k/Q, Q=2P^{A+1}, target 1")
def gain_min_exact(P,A,r):      # exact: Blaschke ratio (r^2-xi)/(r(1-xi)) >= P^A ?
    Q=2*P**(A+1); return all((r*r-(1-Fr(k,Q)))/(r*Fr(k,Q))>=P**A for k in range(1,P+1))
print(" [E] gain>=A log P for all k: P=20,A=5,r=2:",gain_min_exact(20,5,Fr(2)),"; r=4:",gain_min_exact(20,5,Fr(4)),"; NEG r=101/100:",gain_min_exact(20,5,Fr(101,100)),"(bound needs 2(r^2-1)/r>=1 up to lower order)")
def item2(P,M,A,C,rebased=True,r=2.0):
    Z=P*M; L0=Z//2; N=4*(L0+1); d=2; lQ=log(2)+(A+1)*log(P)
    per=(L0*log(P)+M*lQ if rebased else (L0+M)*lQ)+3*M*log(M+1)
    h=Z/(N-Z)*(per+log(N))
    growth=L0*(lQ+log(r+1)) if rebased else L0*log(r)
    gain=Z*(A*log(P)+log(2*(r*r-1)/r))
    return (gain-growth-h-log(N)-d*log(60)-C*d*d*(h+d+log(N)))/(Z*log(P))   # >0 = balanced
for C in (1,10): print(" [D] C=%d margin/(PM log P):"%C,[(P,A,round(item2(P,P,A,C),2)) for P,A in ((10**3,100),(10**6,100),(10**6,200))],
      "| NEG A=1:",round(item2(10**6,10**6,1,C),2),"| NEG log M >> A P log P fails balance (P=10,M=1e250,A=100):",round(item2(10,10**250,100,C),2),"| original basis, A=200:",round(item2(10**6,10**6,200,C,False),2))
print(" [D] original basis, very small measure constant C=0.05, A=200:",round(item2(10**6,10**6,200,0.05,False),2)," (sign depends on C => constants must be compared)")

hdr("ITEM 3 [E] interpolation v(k/M)=0, v(1-k/M)=1, 0<=k<p0 : l1 norm of coefficients (exact, shown as float)")
def interp(xs,ys):
    n=len(xs); c=list(map(Fr,ys))
    for j in range(1,n):
        for i in range(n-1,j-1,-1): c[i]=(c[i]-c[i-1])/(xs[i]-xs[i-j])
    p=[Fr(0)]
    for i in range(n-1,-1,-1):
        q=[Fr(0)]+p
        for t in range(len(p)): q[t]-=xs[i]*p[t]
        q[0]+=c[i]; p=q
    return p
def ev(p,x):
    s=Fr(0)
    for a in reversed(p): s=s*x+a
    return s
def herm(p0):  # smoothstep: v = C int_0^x t^{p0-1}(1-t)^{p0-1}
    from math import comb
    c=[Fr(0)]*(2*p0)
    for j in range(p0): c[p0+j]=Fr((-1)**j*comb(p0-1,j),p0+j)
    s=sum(c); return [a/s for a in c]
p0=8; H=herm(p0); nH=sum(abs(a) for a in H)
for M in (50,500,5000,50000):
    xs=[Fr(k,M) for k in range(p0)]+[1-Fr(k,M) for k in range(p0)]; ys=[0]*p0+[1]*p0
    v=interp(xs,ys); v+= [Fr(0)]*(2*p0-len(v))
    ok=all(ev(v,x)==y for x,y in zip(xs,ys)); den=1
    from math import lcm
    for a in v: den=lcm(den,a.denominator)
    print(f"  P=16 M={M}: values exact {ok}, l1={float(sum(map(abs,v))):.1f} (Hermite {float(nH):.1f}), l1 dist={float(sum(abs(a-b) for a,b in zip(v,H))):.3g}, log(common denominator)/log M={log(den)/log(M):.1f}")
ys2=[k%2 for k in range(p0)]+[1]*p0; print("  NEG alternating 0/1 inside the cluster at 0 (no Hermite limit): l1 for M=50,500:",["%.3g"%float(sum(map(abs,interp([Fr(k,M) for k in range(p0)]+[1-Fr(k,M) for k in range(p0)],ys2)))) for M in (50,500)])
def item3(K,M_log,C,cluster=True):  # units of M log M ; N=2PM, L0~2M, target order 2M (total zeros P*2M=N)
    P=K**4; dl=2*K*K; perd=3+2     # 3 M log M (derivatives) + L0 log(height M)=2 M log M
    h=1.0*perd; gain=(P/2-1)*(1-log(P)/M_log) if cluster else P/M_log*1.0
    return gain-C*dl*(h+3*2+2)
print(" [D] d^1 margin/(M log M), log M=1e4:",[(K,C,round(item3(K,1e4,C))) for K,C in ((30,1),(100,1),(100,10))],"| NEG gain O(1) per zero:",round(item3(100,1e4,1,False)))
print(" [D] old requirement P>=delta*log(MP)? K=100, log M=1e4:",100**4>=2*100**2*(1e4+log(100**4)),"; K=100, log M=1e6:",100**4>=2*100**2*(1e6),"(fails for M large with K fixed, while the margin stays >0)")
print("     margin at log M=1e6:",round(item3(100,1e6,1)))

hdr("ITEM 5 [D] T=S,E=100,L1=c S^2,L0=8S/c,c=0.005, coefficients Z[i][theta], Delta=delta, one target with deg 0; margin/S^3")
def item5(S,compress=True,C=1.0,T=None,E=100.0):
    c=0.005; T=T or S; L1=c*S*S; L0=8*S/c; R=S*E; D=sqrt(1+pi*pi)*S
    Z=T*S*S; N=(L0+1)*(L1+1); dl=L1*S+L0; Delta=dl
    unk=2*N*(Delta+1); eqs=2*Z*(Delta+dl+1)+(2*(Delta+dl+1) if compress else 0)
    if eqs>=unk: return float('nan')
    per=T*log(L1+L0+3)+(L0+T)*log(20*S)+L0*log(7)+log(unk)
    h=eqs/(unk-eqs)*per
    gain=Z*log((R*R-D*D)/(R*D)); growth=L1*R+L0*log(R)+Delta+log(unk)
    cost=L0*log(7*20*S) if compress else C*(Delta+dl)*(h+dl)
    return (gain-growth-h-cost)/S**3
print("  deg0:",[(S,round(item5(S),3)) for S in (10**2,10**3,10**4,10**5)]); print("  NEG cost d=delta (d^1, C=1):",[(S,"%.3g"%item5(S,False)) for S in (10**3,10**4)])
print("  NEG E=2000 (growth):",[(S,round(item5(S,E=2000.0),3)) for S in (10**4,10**5)])

hdr("ITEM 6 [E] number of distinct exponents ip+jq vs min{(m1+1)(m2+1), m1|p|+m2 q+1}")
R=Random(1); bad=0; strict=0; naive=0
from math import gcd
for _ in range(20000):
    p=R.randint(1,12)*R.choice((1,-1)); q=R.randint(1,12)
    if gcd(p,q)>1: continue
    m1,m2=R.randint(1,12),R.randint(1,12)
    n=len({i*p+j*q for i in range(m1+1) for j in range(m2+1)}); bd=min((m1+1)*(m2+1),m1*abs(p)+m2*q+1)
    bad+=n>bd; strict+=n<bd; naive+=n>m1+m2+1
print("  violations of the bound:",bad,"; cases strictly below it (so it is only an upper bound):",strict,"; NEG bound m1+m2+1 violated:",naive)

hdr("ITEM 7 / low-order W [D] x=log T-log(16K), P=ceil x, L0=L2=ceil(K log T), L1=floor(T/16); units T log T")
def logcoth(u): return -log(tanh(u))
def W(lT,K):
    x=lT-log(16*K); P=ceil(x); L=ceil(K*lT)
    ratio_int=16*P*(2*L+1)/(L*L)                 # integer coeffs: PT(L0+L2+1)/(L0 L1 L2)
    kap=16*P/(L*L)
    gam=sum(logcoth(pi*pi*j/(4*x)) for j in range(1,P+1))   # next point, t=0
    growth=(x/16+L*(1/(16*K))/1.0)/lT            # L1 x + L2 e^x, e^x=T/(16K), over T log T
    return x,P,L,ratio_int,kap,gam/lT,growth
for lT,K in ((1e3,100),(1e4,100),(1e5,100),(1e4,400),(1e4,2000),(1e5,2000),(1e5,10000)):
    x,P,L,ri,kap,g,gr=W(lT,K); C=1
    h_int=3*ri/max(1e-9,1-ri); h_th=3*kap/(1-kap)
    print(f"  logT={lT:.0e} K={K}: eqs/N(int)={ri:.4f} vs 32/K={32/K:.4f}; gain={g:.3f} growth={gr:.3f}; "
          f"margins: theta-coeffs d^1 {g-gr-h_th-C*4*L*h_th:.3f}; NEG int-coeffs d^1 {g-gr-h_int-C*2*L*h_int:.3g}; int-coeffs, one value deg 0 {g-gr-h_int:.3f}")

hdr("ITEM 9 [D] Green-kernel sum and multi-round growth in the d^1 model (delta' log T * t_j <= eta * sum_k n_k g(j-k), own point log(x+2))")
for x in (10,100,1000): print("  x=%d: sum_{j!=0} logcoth(pi^2|j|/4x)/x = %.4f"%(x,2*sum(logcoth(pi*pi*j/(4*x)) for j in range(1,int(20*x)))/x))
def rounds(lT,K,nr=40,dprime=None,eta=1.0):
    x=lT-log(16*K); P=ceil(x); dp=dprime or 2*K*lT; W=int(8*x)
    g=[log(x+2)]+[logcoth(pi*pi*j/(4*x)) for j in range(1,2*W+P+2)]
    n=[0.0]*(2*W+P)
    for k in range(W,W+P): n[k]=1.0            # units of T
    Z=sum(n); hist=[]
    base=n[:]
    for _ in range(nr):
        G=[sum(n[k]*g[abs(j-k)] for k in range(len(n)) if n[k]) for j in range(len(n))]
        n=[max(n[j],min(1e6,base[j]+eta*G[j]/(dp*lT))) for j in range(len(n))]; hist.append((sum(n)-Z)/Z)
    return hist,dp
for K in (2,10):
    h,dp=rounds(60,K,12); print(f"  logT=60 K={K}: S/Z after rounds 1,2,12 = {h[0]:.2e},{h[1]:.2e},{h[-1]:.2e};  S/(T/K) = {h[-1]*ceil(60-log(16*K))*K:.3f}")
h,dp=rounds(60,2,12,dprime=0.5); print("  NEG delta'=0.5 (no delta'->infinity): S/Z rounds 1,2,12 = %.2e,%.2e,%.2e"%(h[0],h[1],h[-1]))
