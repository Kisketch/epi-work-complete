"""R10 route challenge, test 3 (category 4: finite / numerical checks only).
(1) B-3: conjugate-averaged gain for log(1+z) at z=zeta_n^k-1.
(2) determinant identity det[1/(x_a-b)!] = prod a! / prod x_a!, x_a=M-r+a (leading-order index of e-lattice).
(3) exact type-II Pade for (e^z, G) at z=1, G=16atan(z/5)-4atan(z/239): integer q, ||q e||, ||q pi||.
(4) e: a_{n+1} loglog q_n / log q_n and log q_n / n (two CF tests discussed in the report).
"""
from fractions import Fraction as Fr
from math import factorial, gcd, log, pi
from mpmath import mp, mpf, catalan, tan, log as mlog, nstr, nint, quad, e as E, pi as PI
mp.dps=30
print("(1) average over k of 2 log tan(theta_k/4), theta_k=2 pi k/n in (0,pi) (pure-log Pade rate per degree)")
for n in (10,100,1000,10000):
    v=[2*mlog(tan(2*PI*k/n/4)) for k in range(1,(n+1)//2)]
    print("  n=%d mean=%s"%(n,nstr(sum(v)/len(v),10)))
print("  limit -8*Catalan/pi =",nstr(-8*catalan/PI,10))
print("  Schwarz-type average (1/(n-1)) sum_k log(1/|zeta^k-1|) = -log(n)/(n-1):")
for n in (10,1000,10000):
    s=sum(-mlog(2*mp.sin(PI*k/n)) for k in range(1,n))/(n-1)
    print("   n=%d computed=%s predicted=%s"%(n,nstr(s,10),nstr(-mlog(n)/(n-1),10)))

def det(A):
    A=[r[:] for r in A]; d=Fr(1); n=len(A)
    for c in range(n):
        p=next((i for i in range(c,n) if A[i][c]!=0),None)
        if p is None: return Fr(0)
        if p!=c: A[c],A[p]=A[p],A[c]; d=-d
        d*=A[c][c]
        for i in range(c+1,n):
            f=A[i][c]/A[c][c]
            if f: A[i]=[x-f*y for x,y in zip(A[i],A[c])]
    return d
ok=True
for M in range(2,15):
    for r in range(1,M//2+1):
        D=det([[Fr(1,factorial(M-r+a-b)) for b in range(r)] for a in range(r)])
        num=1; den=1
        for a in range(r): num*=factorial(a); den*=factorial(M-r+a)
        ok&=(abs(D)==Fr(num,den))
print("(2) identity holds for 2<=M<=14, 1<=r<=M/2:",ok)

print("(3) type-II Pade: deg Q,P1,P2<=2n, Q e^z-P1, Q G-P2 = O(z^{3n+1}); z=1")
def nullvec(A,nc):
    A=[r[:] for r in A]; piv=[]; rk=0
    for c in range(nc):
        p=next((i for i in range(rk,len(A)) if A[i][c]!=0),None)
        if p is None: continue
        A[rk],A[p]=A[p],A[rk]; iv=1/A[rk][c]; A[rk]=[x*iv for x in A[rk]]
        for i in range(len(A)):
            if i!=rk and A[i][c]!=0:
                f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[rk])]
        piv.append(c); rk+=1
    free=[c for c in range(nc) if c not in piv]
    v=[Fr(0)]*nc; v[free[0]]=Fr(1)
    for i,c in enumerate(piv): v[c]=-A[i][free[0]]
    return v,len(free)
mp.dps=400
for n in range(1,11):
    K=3*n+1
    ec=[Fr(1,factorial(k)) for k in range(K)]
    gc=[Fr(0) if k%2==0 else Fr((-1)**((k-1)//2),k)*(Fr(16,5**k)-Fr(4,239**k)) for k in range(K)]
    rows=[]
    for s in (ec,gc):
        for k in range(2*n+1,3*n+1):
            rows.append([s[k-j] for j in range(2*n+1)])
    v,nf=nullvec(rows,2*n+1)
    q=sum(v); p1=sum(sum(v[j]*ec[k-j] for j in range(min(k,2*n)+1)) for k in range(2*n+1))
    p2=sum(sum(v[j]*gc[k-j] for j in range(min(k,2*n)+1)) for k in range(2*n+1))
    m=1
    for x in (q,p1,p2): m=m*x.denominator//gcd(m,x.denominator)
    a,b,c=int(q*m),int(p1*m),int(p2*m); g=gcd(gcd(a,b),c); a//=g;b//=g;c//=g
    e1=abs(a*E-b); e2=abs(a*PI-c)
    print("  n=%2d nullity=%d log|q|=%9.3f log|q e-p|=%9.3f log|q pi-p'|=%9.3f"%(n,nf,float(mlog(abs(a))),float(mlog(e1)),float(mlog(e2))))

print("(4) e = [2;1,2,1,1,4,1,...]")
mp.dps=30
def a_e(i):
    if i==0: return 2
    return 2*((i+1)//3) if i%3==2 else 1
q0,q1=0,1  # q_{-1}=0,q_0=1
for i in range(0,30002):
    an=a_e(i+1)
    if i in (31,301,3001,30001):
        lq=float(mlog(mpf(q1)))
        print("  n=%d a_{n+1}=%d  a_{n+1}loglog q_n/log q_n=%.5f   log q_n/n=%.5f"%(i,an,an*log(lq)/lq,lq/i))
    q0,q1=q1,an*q1+q0
print("All of the above is category 4.")
