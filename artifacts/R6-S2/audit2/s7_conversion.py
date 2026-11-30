# audit2 s7: finite exact check (cat. 4) of the conversion formula quoted in Subsec. 1.1:
#  K_{sqrt3}(beta) = 2 sqrt3 limsup ||xi Omega^k||, Omega=2+sqrt3, xi=Omega beta/(2 sqrt3).
# For beta=(u+v sqrt3)/N: q_n beta = (u q_n + v p_n)/N + v eps_n/N -> periodic residues; 1/theta -> sqrt3 (n even), 2sqrt3 (n odd).
# xi Omega^k: q_{2k+1}-formula is NOT used; xi Omega^k + conj is rational (trace), conj part -> 0.
from fractions import Fraction as Fr
def d(x): x=x%1; return min(x,1-x)
def K_over_sqrt3(u,v,N):           # K/sqrt3 exact
    p=[1,2];q=[1,1]
    L=24*N+8
    P=p[:];Q=q[:]
    for n in range(2,2*12*N*2+50):
        a=2 if n%2==0 else 1
        P.append(a*P[-1]+P[-2]);Q.append(a*Q[-1]+Q[-2])
    best=Fr(0); seen=set(); n=0
    while True:
        st=(n%2,P[n]%N,Q[n]%N,P[n+1]%N,Q[n+1]%N)
        if st in seen: break
        seen.add(st)
        x=d(Fr(u*Q[n]+v*P[n],N)); best=max(best,x*(1 if n%2==0 else 2)); n+=1
    return best
def mul(a,b): return (a[0]*b[0]+3*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def L_(u,v,N,with_omega=True):
    # xi = Omega*beta/(2 sqrt3) ; 1/(2sqrt3)=sqrt3/6
    z=mul((Fr(u,N),Fr(v,N)),(Fr(0),Fr(1,6)))
    if with_omega: z=mul(z,(Fr(2),Fr(1)))
    # trace sequence t_k = 2*rational part of xi Omega^k ; ||xi Omega^k|| - ||t_k|| -> 0
    t0=2*z[0]; z1=mul(z,(Fr(2),Fr(1))); t1=2*z1[0]
    seen=set();best=Fr(0);a,b=t0%1,t1%1
    while (a,b) not in seen:
        seen.add((a,b)); best=max(best,d(a)); a,b=b,(4*b-a)%1
    return best
cnt=mis=0; neg=0
for N in range(2,16):
    for u in range(N):
        for v in range(N):
            if (u,v)==(0,0): continue
            cnt+=1
            k=K_over_sqrt3(u,v,N)     # K = k*sqrt3
            if k!=2*L_(u,v,N): mis+=1
            if k!=2*L_(u,v,N,False)*1 and k!=0: pass
            if k!=4*L_(u,v,N): neg+=1
print("torsion points",cnt,"mismatches",mis," NEG CONTROL factor 4 sqrt3 mismatches",neg)
print("beta-hat=(3-sqrt3)/6: K/sqrt3 =",K_over_sqrt3(3,-1,6),"(1/3 means K=1/sqrt3)")
print("COMPLETED s7_conversion (finite check, not a proof)")
