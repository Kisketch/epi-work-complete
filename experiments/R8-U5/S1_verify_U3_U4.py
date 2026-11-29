#!/usr/bin/env python3
"""R8-U5 step 1: check R8-U3 and R8-U4(a) against the DEFINITIONS, in exact Q(sqrt D) arithmetic.
Stdlib only; no floats in any check.

For each (prefix a_0..a_h, period b, N, u, v0):
  alpha  built as an element of Q(sqrt Delta) from the fixed point of the period matrix, then prefix applied;
         its CF expansion is RE-DERIVED by exact floors and compared with the given partial quotients;
  beta = (u + v0 alpha)/N ; lattice test: coefficients of beta in the basis (1, alpha) integral or not;
  q_n,p_n from the recurrence; theta_n = q_n|q_n alpha - p_n| and ||q_n beta|| by exact floor, n = 0..n_max;
  E1 | ||q_n beta|| - d_N(s_n)/N | <= |v0 eps_n|/N          (exact)
  E2 | 1/theta_n - lambda_j | <= 1/K(a_{h+1..n})^2, n>h     (exact)
  E3 state (j,s_{n-1},s_n) purely periodic from n = h, period found from the bijection and re-checked
  E4 |R_n - lambda_j d/N| <= lambda_j|v0 eps_n|/N + (d/N+|v0 eps_n|/N)/K^2   (exact; consequence of E1,E2)
  E5 K^2 = max Delta d^2/(N^2 C_j^2); trace independent of j; lambda_j = difference of the fixed points.
E1, E2 have elementary proofs valid for every n, with error -> 0; the finite checks test the bookkeeping.
"""
import random
from fractions import Fraction as F
from math import isqrt, gcd

class Q:
    """x + y*sqrt(D), x,y Fraction, D>0 a nonsquare integer"""
    __slots__=("x","y","D")
    def __init__(s,x,y,D): s.x=F(x); s.y=F(y); s.D=D
    def c(s,o): return o if isinstance(o,Q) else Q(o,0,s.D)
    def __add__(s,o): o=s.c(o); return Q(s.x+o.x,s.y+o.y,s.D)
    __radd__=__add__
    def __neg__(s): return Q(-s.x,-s.y,s.D)
    def __sub__(s,o): return s+(-s.c(o))
    def __rsub__(s,o): return s.c(o)-s
    def __mul__(s,o): o=s.c(o); return Q(s.x*o.x+s.D*s.y*o.y, s.x*o.y+s.y*o.x, s.D)
    __rmul__=__mul__
    def inv(s):
        n=s.x*s.x-s.D*s.y*s.y
        return Q(s.x/n,-s.y/n,s.D)
    def __truediv__(s,o): return s*s.c(o).inv()
    def __rtruediv__(s,o): return s.c(o)*s.inv()
    def sign(s):
        a,b=s.x,s.y
        sa=(a>0)-(a<0); sb=(b>0)-(b<0)
        if sb==0: return sa
        if sa==0 or sa==sb: return sb
        t=a*a-s.D*b*b
        return sa if t>0 else sb
    def __abs__(s): return s if s.sign()>=0 else -s
    def __le__(s,o): return (s-o).sign()<=0
    def floor(s):
        # exact: start from an isqrt-based guess, then correct by exact sign tests
        den=s.x.denominator*s.y.denominator
        X=s.x.numerator*s.y.denominator; Y=s.y.numerator*s.x.denominator
        r=isqrt(Y*Y*s.D); r = r if Y>=0 else -r-1
        k=(X+r)//den
        while (s-k).sign()<0: k-=1
        while (s-(k+1)).sign()>=0: k+=1
        return k
    def dist(s):
        fr=s-s.floor(); o=1-fr
        return fr if fr<=o else o

def matmul(A,B):
    return ((A[0][0]*B[0][0]+A[0][1]*B[1][0],A[0][0]*B[0][1]+A[0][1]*B[1][1]),
            (A[1][0]*B[0][0]+A[1][1]*B[1][0],A[1][0]*B[0][1]+A[1][1]*B[1][1]))

def period_data(b):
    p=len(b); Cs=[]; trs=set(); Ms=[]
    for j in range(p):
        M=((1,0),(0,1))
        for i in range(p): M=matmul(M,((b[(j+i)%p],1),(1,0)))
        Ms.append(M); Cs.append(M[1][0]); trs.add(M[0][0]+M[1][1])
        assert M[0][0]*M[1][1]-M[0][1]*M[1][0]==(-1)**p
    assert len(trs)==1
    D=trs.pop()**2-4*(-1)**p
    assert isqrt(D)**2!=D
    return Ms,Cs,D

def K2_formula(prefix,b,N,u,v0):
    """U3(d) value, exact Fraction, plus the cycle of states starting at n=h"""
    h=len(prefix)-1; p=len(b); Ms,Cs,D=period_data(b)
    pp,qq,p1,q1=1,0,prefix[0],1
    for a in prefix[1:]: pp,p1=p1,a*p1+pp; qq,q1=q1,a*q1+qq
    st=(0,(u*qq+v0*pp)%N,(u*q1+v0*p1)%N); st0=st; cyc=[]
    while True:
        cyc.append(st); j,x,y=st
        st=((j+1)%p,y,(b[j]*y+x)%N)
        if st==st0: break
        assert len(cyc)<=p*N*N
    return max(F(D*min(s,N-s)**2,N*N*Cs[j]**2) for j,_,s in cyc),cyc,Cs,D

def check(prefix,b,N,u,v0,nper=3,nmin=30):
    assert N>=2 and not(u%N==0 and v0%N==0)
    h=len(prefix)-1; p=len(b); Ms,Cs,D=period_data(b)
    K2,cyc,_,_=K2_formula(prefix,b,N,u,v0)
    # fixed points of M_0 (E5)
    for j,((A,B),(C,E)) in enumerate(Ms):
        r1=Q(F(A-E,2*C),F(1,2*C),D); r2=Q(F(A-E,2*C),-F(1,2*C),D)
        for r in (r1,r2):
            z=C*r*r+(E-A)*r-B
            assert z.x==0 and z.y==0
        assert (r1-1).sign()>0 and r2.sign()<0 and (r2+1).sign()>0   # reduced: Galois
        d=r1-r2; assert d.x==0 and d.y==F(1,C)                         # lambda_j = sqrt(Delta)/C_j
        # r1 = [b_j; b_{j+1},...], -r2 = [0; b_{j-1}, b_{j-2},...] : re-expand exactly for 2p digits
        t=r1
        for i in range(2*p): f=t.floor(); assert f==b[(j+i)%p]; t=1/(t-f)
        t=-1/r2
        for i in range(2*p): f=t.floor(); assert f==b[(j-1-i)%p]; t=1/(t-f)
    ((A,B),(C,E))=Ms[0]; al=Q(F(A-E,2*C),F(1,2*C),D)
    for a in reversed(prefix): al=a+1/al
    nmax=max(nmin,h+nper*min(len(cyc),40)+2)
    digs=list(prefix)+[b[i%p] for i in range(nmax+1)]
    t=al
    for k in range(nmax): f=t.floor(); assert f==digs[k],("CF",k); t=1/(t-f)
    beta=(u+v0*al)/N
    # lattice test in the basis (1,alpha): beta = cu + cv*alpha, unique since alpha irrational
    cv=beta.y/al.y; cu=beta.x-cv*al.x
    assert (cu,cv)==(F(u,N),F(v0,N)) and not(cu.denominator==1 and cv.denominator==1)   # (a)
    pm,qm,pn,qn=1,0,prefix[0],1
    Kc0,Kc1=0,1   # continuant of a_{h+1..n}: K(empty)=1
    Rmax_tail=None; ncheck=0
    for n in range(0,nmax):
        eps=qn*al-pn; th=qn*abs(eps); dist=(qn*beta).dist(); R=dist/th
        if n>=h:
            j=(n-h)%p; s=(u*qn+v0*pn)%N
            assert cyc[(n-h)%len(cyc)]==(j,(u*qm+v0*pm)%N,s)              # (b) E3
            d=min(s,N-s); lam=Q(0,F(1,Cs[j]),D)
            e1=abs(v0*eps)/N
            assert abs(dist-F(d,N))<=e1                                      # E1
            if n>h:
                k2=F(1,Kc1**2)
                assert abs(1/th-lam)<=k2                                     # (c) E2
                assert abs(R-lam*F(d,N))<=lam*e1+(F(d,N)+e1)*k2              # E4
                ncheck+=1
            Kc0,Kc1=Kc1,digs[n+1]*Kc1+Kc0
        a=digs[n+1]; pm,pn=pn,a*pn+pm; qm,qn=qn,a*qn+qm
    return K2,cyc,Cs,D,ncheck

def main():
    print("== U4(a): alpha=sqrt3=[1;1,2,1,2,...], beta0=(3-sqrt3)/6 ==")
    s3=Q(0,1,3); t=s3; dg=[]
    for _ in range(40): f=t.floor(); dg.append(f); t=1/(t-f)
    assert dg[0]==1 and dg[1:]==[1,2]*19+[1]; print("CF(sqrt3) first 40 digits exact:",dg[:7],"... OK; period identity: 1/(sqrt3-1)=(1+sqrt3)/2, 1/((1+sqrt3)/2-1)=1+sqrt3")
    a1=1/(s3-1); assert (a1.x,a1.y)==(F(1,2),F(1,2)); a2=1/(a1-1); assert (a2.x,a2.y)==(1,1); a3=1/(a2-2); assert (a3.x,a3.y)==(F(1,2),F(1,2))
    K2,cyc,Cs,D,nc=check([1],[1,2],6,3,-1,nmin=200)
    print("U3 formula: K^2 =",K2,"cycle",cyc,"C_j",Cs,"Delta",D,"; exact checks over",nc,"indices"); assert K2==F(1,3)
    for j,_,s in cyc:
        d=min(s,6-s); print("  state j=%d a=%d s=%d d=%d: 3*Delta*d^2=%d  N^2*C^2=%d"%(j,[1,2][j],s,d,3*D*d*d,36*Cs[j]**2)); assert 3*D*d*d==36*Cs[j]**2
    # formula-free check from the definition, in Q(sqrt3): both parity classes of R_n squeeze to 1/sqrt3
    beta=(3-s3)/6; pm,qm,pn,qn=1,0,1,1; third=Q(0,F(1,3),3)
    for n in range(0,400):
        th=qn*abs(qn*s3-pn); R=(qn*beta).dist()/th
        # Bound DERIVED from E4, here K(a_1..a_n)=q_n: lambda_j|eps_n|/6 <= 2sqrt3/(6 q_{n+1}) < 0.58/q_n, plus
        # (1/3+1/6)/q_n^2 <= 0.25/q_n for q_n>=2; total < 1/q_n.  (A first draft asserted 4/q_n^2: wrong order,
        # the numerator error |v0 eps_n|/N is only O(1/q_n).  That run failed; the bound was re-derived, not tuned.)
        if n>=2: assert abs(R-third)<=F(1,qn)
        a=1 if n%2==0 else 2
        pm,pn=pn,a*pn+pm; qm,qn=qn,a*qn+qm
    print("from definition: |R_n - 1/sqrt3| <= 1/q_n for all 2<=n<400 (exact sign tests) OK")
    print("\n== P0 values by U3 + exact definition checks ==")
    for pre,b,N,u,v,e in [([0],[1],3,1,0,F(5,9)),([0],[2],4,1,1,F(1,2)),([1],[1,2],6,3,-1,F(1,3))]:
        K2,cyc,Cs,D,nc=check(pre,b,N,u,v,nmin=60); print(pre,b,N,(u,v),"K^2=",K2,"expected",e,"idx checked",nc); assert K2==e
    for bb in range(3,9):
        N=bb*bb+4; u,v=bb,2          # 1/sqrt(b^2+4) = (b+2 alpha_b)/(b^2+4), since sqrt(b^2+4)=2 alpha_b+b
        K2,cyc,Cs,D,nc=check([0],[bb],N,u,v,nmin=60)
        al=Q(F(-bb,2),F(1,2),N); be=(u+v*al)/N; assert (be*Q(0,1,N)).x==1 and (be*Q(0,1,N)).y==0
        print("b=%d beta=1/sqrt(%d): K^2=%s expected %s"%(bb,N,K2,F(bb*bb,N))); assert K2==F(bb*bb,N)
    print("\n== random stress (seed 20261129): prefixes h=0..4 incl. a0<0, p<=6, N<=40, ties, N|u or N|v0, gcd(u,v0,N)>1 ==")
    rng=random.Random(20261129); tot=0; ties=0; odd=0; hs={}; g1=0; zd=0
    for _ in range(1500):
        h=rng.randrange(5); pre=[rng.randrange(-5,6)]+[rng.choice([1,1,2,3,7,50]) for _ in range(h)]
        b=[rng.choice([1,1,2,2,3,4,9,40]) for _ in range(rng.randrange(1,7))]
        N=rng.randrange(2,41); u=rng.randrange(-60,61); v=rng.randrange(-60,61)
        if rng.random()<.15: u=N*rng.randrange(-2,3)
        elif rng.random()<.15: v=N*rng.randrange(-2,3)
        if u%N==0 and v%N==0: continue
        if rng.random()<.1: b=b+b     # non-primitive period must give the same value
        K2,cyc,Cs,D,nc=check(pre,b,N,u,v,nper=1,nmin=h+12)
        tot+=1; odd+=len(b)%2; hs[h]=hs.get(h,0)+1; ties+=any(2*s==N for _,_,s in cyc); g1+=gcd(gcd(u,v),N)>1
        if len(b)%2==0 and b[:len(b)//2]*2==b:
            assert K2_formula(pre,b[:len(b)//2],N,u,v)[0]==K2; zd+=1
    print("samples",tot,"odd p",odd,"h histogram",dict(sorted(hs.items())),"with ties s=N/2:",ties,"gcd(u,v0,N)>1:",g1,"non-primitive periods:",zd)
    print("lattice negative control (N|u, N|v0): K formula must give only state (.,0,0):",
          all(s==0 for _,x,s in K2_formula([1],[1,2],5,10,-5)[1]))
    print("\nS1-COMPLETE-MARKER: U3 (a)-(d) and U4(a) all exact checks passed")
if __name__=="__main__": main()
