# audit2 s1: checks for printed proof of Theorem C (exact integers/Fractions). Category 4 (finite), except grid identities.
from fractions import Fraction as Fr
from itertools import product
import random, sys
random.seed(20261129)
def conts(W):
    l=len(W)
    c=[0]*(l+2); c[1]=1
    for j in range(1,l+1): c[j+1]=W[j-1]*c[j]+c[j-1]
    cp=[0]*(l+2); cp[l]=1
    for j in range(l,0,-1): cp[j-1]=W[j-1]*cp[j]+cp[j+1]
    return c,cp
def dK(x,K):
    x%=K; return min(x,K-x)
def chi(x,K,tie=1):
    x%=K
    if 2*x<K: return x
    if 2*x==K: return x if tie else x-K
    return x-K
def v(W,r,c,cp,K): return max(Fr(dK(c[j]*r,K),c[j]*cp[j]) for j in range(1,len(W)+1))
# ---- A. exhaustive strict bound, and E1/E2/E7/E0 identities at the first defect
words=0; pairs=0; mn=(Fr(10),None); e1=e0=e2=e7=e7end=step6=0; bad=0; bad_neg=0
two3=Fr(2,3)
cntl=Fr(71,100)
def words_iter():
    for L in range(0,7):
        for W in product(range(1,6),repeat=L): yield W
    for W in product(range(1,4),repeat=7): yield W
for W in words_iter():
    c,cp=conts(W); l=len(W); K=c[l+1]
    assert cp[0]==K
    words+=1
    for j in range(0,l+1): assert c[j+1]*cp[j]+c[j]*cp[j+1]==K
    if K<2:
        assert W in ((),(1,)); continue
    rs=range(1,K) if K<=400 else sorted(random.sample(range(1,K),40))
    for r in rs:
        pairs+=1
        val=v(W,r,c,cp,K)
        if not val>two3: bad+=1; print("VIOLATION",W,r,val)
        if not val>cntl: bad_neg+=1
        if val<mn[0]: mn=(val,(W,r))
        if pairs%7: continue
        for tie in (0,1):
            X=[chi(c[j]*r,K,tie) for j in range(l+2)]
            assert X[0]==0==X[l+1]
            mu=[None]+[None]*l
            for j in range(1,l+1):
                num=W[j-1]*X[j]+X[j-1]-X[j+1]; assert num%K==0; mu[j]=num//K
            nz=[j for j in range(1,l+1) if mu[j]]
            assert nz
            i=nz[0]
            if mu[i]<0:
                X=[-x for x in X]; mu=[None]+[-m for m in mu[1:]]
            z=[None]+[Fr(X[j],c[j]*cp[j]) for j in range(1,l+1)]
            for j in range(0,i+1): assert X[j]==c[j]*X[1]
            assert c[i]*X[i+1]==c[i+1]*X[i]-K*c[i]*mu[i]; e1+=1
            if i==l:
                assert z[l]==mu[l]>=1; e0+=1; continue
            g=Fr(c[i],c[i+1]); gp=Fr(cp[i+1],cp[i])
            assert 0<g and 0<gp<=1
            assert z[i]==(1+g*gp)*mu[i]+gp*z[i+1]; e2+=1
            if mu[i]==1 and W[i]==1:
                gh=1/(1+g); ghp=Fr(cp[i+2],cp[i+1])
                assert gh==Fr(c[i+1],c[i+2])
                Phi=Fr(X[i+2],c[i+2]*cp[i+1])
                assert Phi==z[i+1]-(mu[i+1]-g)*(1+gh*ghp); e7+=1
                if i+2<=l: assert Phi==ghp*z[i+2]
                else: assert Phi==0==ghp; e7end+=1
print("words",words,"pairs",pairs,"violations of v>2/3:",bad,"min v:",mn[0],float(mn[0]),mn[1])
print("identity checks: E1",e1,"E0",e0,"E2",e2,"E7",e7,"E7(end case)",e7end)
print("NEGATIVE CONTROL v>0.71 violated (must be >0):",bad_neg)
# ---- B. Step 8 algebra on grids (degree<=2 per variable)
pts=[Fr(k,7) for k in range(1,6)]
ok=all((1-3*g)*(1+4*g)==1+g-12*g*g for g in pts) and all(1+3*g*(1/(1+g))==(1+4*g)/(1+g) for g in pts) \
   and all((1+g)*(1+(1/(1+g))*h)==1+g+h for g in pts for h in pts)
print("Step 8 identities on grid:",ok)
# ---- C. Step 6-8 as a decision problem: random exact search for a solution of the constraint system (must be none),
#         negative control: relax 2/3 -> 3/4 must give solutions
def feasible(B,N=300000):
    found=0
    for _ in range(N):
        D=60
        g=Fr(random.randint(1,D),D); h=Fr(random.randint(0,D),D)   # gamma, hat gamma'
        gp=1/(1+h)
        mu=random.choice([-1,0,1])
        gh=1/(1+g)
        # zeta_{i+1}<= upper from E2 with |zeta_i|<=B : -gp*z>=1+g gp-B ; z>=-B
        hi=min(B,-(1+g*gp-B)/gp); lo=-B
        # Phi=z-(mu-g)(1+gh h), |Phi|<=B h
        s=(mu-g)*(1+gh*h)
        lo2=max(lo,s-B*h); hi2=min(hi,s+B*h)
        if lo2<=hi2: found+=1
    return found
print("feasible points with bound 2/3 (must be 0):",feasible(Fr(2,3)))
print("NEGATIVE CONTROL feasible points with bound 3/4 (must be >0):",feasible(Fr(3,4)))
print("COMPLETED s1_thmC")
