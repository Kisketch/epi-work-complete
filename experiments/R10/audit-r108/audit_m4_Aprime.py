"""Audit, material 4. [A],[B],[D] exact arithmetic; [C] interval arithmetic (mpmath.iv); Category 4."""
from fractions import Fraction as Fr
from math import lcm, factorial, gcd
import random
from mpmath import mp, iv
random.seed(1084); iv.dps=220; mp.dps=60
def pmul(a,b):
    r=[Fr(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def pdivmod(a,b):
    a=a[:];q=[Fr(0)]*max(1,len(a)-len(b)+1)
    for k in range(len(a)-len(b),-1,-1):
        c=a[k+len(b)-1]/b[-1]; q[k]=c
        for j,y in enumerate(b): a[k+j]-=c*y
    return q,a[:len(b)-1]
cyc={}
def Phi(n):
    if n in cyc: return cyc[n]
    p=[Fr(-1)]+[Fr(0)]*(n-1)+[Fr(1)]
    for d in range(1,n):
        if n%d==0: p=pdivmod(p,Phi(d))[0]
    while len(p)>1 and p[-1]==0: p.pop()
    cyc[n]=p; return p
# [A] products
def vm(n):  # exp(Lambda(n))
    for p in range(2,n+1):
        if n%p==0:
            while n%p==0:n//=p
            return p if n==1 else 1
N=120
badp=[n for n in range(2,N+1) if sum(Phi(n))!=vm(n)]
def prodall(n):
    r=Fr(1)
    for d in range(2,n+1):
        if n%d==0: r*=sum(Phi(d))
    return r
print("[A] prod_{k=1}^{n-1}|1-zeta^k| = n for 2<=n<=%d, failures:"%N,[n for n in range(2,N+1) if prodall(n)!=n])
print("[A] primitive conjugates: Phi_n(1)=exp(Lambda(n)), failures:",badp)
print("[A] NEG claim primitive product = n: fails for",sum(1 for n in range(2,N+1) if sum(Phi(n))!=n),"of",N-1,"values of n")
# field K=Q(zeta_n), elements as coefficient lists mod Phi_n (power basis = Z-basis of O_K)
class F:
    def __init__(s,n): s.n=n; s.f=Phi(n); s.d=len(s.f)-1
    def red(s,a):
        a=list(a)+[Fr(0)]*max(0,s.d+1-len(a))
        r=pdivmod(a,s.f)[1]; return r+[Fr(0)]*(s.d-len(r))
    def mul(s,a,b): return s.red(pmul(a,b))
    def add(s,a,b): return [x+y for x,y in zip(a,b)]
    def sc(s,c,a): return [c*x for x in a]
    def one(s): return s.red([Fr(1)])
    def zeta(s): return s.red([Fr(0),Fr(1)])
    def inv(s,a):
        d=s.d; cols=[]
        e=s.one(); 
        for j in range(d):
            b=[Fr(0)]*d; b[j]=Fr(1); cols.append(s.mul(a,b))
        M=[[cols[j][i] for j in range(d)]+[e[i]] for i in range(d)]
        for c in range(d):
            pv=next(i for i in range(c,d) if M[i][c]); M[c],M[pv]=M[pv],M[c]
            q=M[c][c]; M[c]=[v/q for v in M[c]]
            for i in range(d):
                if i!=c and M[i][c]:
                    t=M[i][c]; M[i]=[u-t*v for u,v in zip(M[i],M[c])]
        return [M[i][d] for i in range(d)]
    def aut(s,a,k):
        r=[Fr(0)]*(s.n)
        for i,x in enumerate(a): r[(i*k)%s.n]+=x
        return s.red(r)
    def embs(s): return [k for k in range(1,s.n) if gcd(k,s.n)==1]
def isint(a): return all(x.denominator==1 for x in a)
def ivabs(a,n,k):
    re=iv.mpf(0);im=iv.mpf(0)
    for i,x in enumerate(a):
        if x:
            th=2*iv.pi*((i*k)%n)/n; c=iv.mpf(x.numerator)/x.denominator
            re+=c*iv.cos(th); im+=c*iv.sin(th)
    return re,im
def mod(re,im): return iv.sqrt(re*re+im*im)
E1=iv.exp(1)
Qs=[1,1];Ps=[1,3]
while len(Qs)<400:
    j=len(Qs)-1; Qs.append((4*j+2)*Qs[-1]+Qs[-2]); Ps.append((4*j+2)*Ps[-1]+Ps[-2])
print("[B] P_jQ_{j-1}-Q_jP_{j-1} = (-1)^{j-1}*2 (equivalent to Q_jJ_{j-1}+Q_{j-1}J_j=2), j<400:",
      all(Ps[j]*Qs[j-1]-Qs[j]*Ps[j-1]==2*(-1)**(j-1) for j in range(1,400)),
      "; NEG with 1 instead of 2:",all(Ps[j]*Qs[j-1]-Qs[j]*Ps[j-1]==(-1)**(j-1) for j in range(1,400)))
def J(j):
    r=abs(Qs[j]*E1-Ps[j]); return r
st=dict(cases=0,intfail=0,noD_coef=0,noD_X0=0,bX=0,bL=0,bj=0,hyp=0,hyp_bad=0,nonzero=0,tight_neg=0,Sn0=0)
for n in (2,3,4,5,8,12):
    K=F(n); z=K.add(K.zeta(),K.sc(Fr(-1),K.one())); be=K.inv(z)
    for rep in range(14):
        M=random.randint(1,9); d=random.randint(0,min(M-1,3))
        Q=[[Fr(random.randint(-2,2)) for _ in range(K.d)] for _ in range(d+1)]
        Q[d][0]=Fr(random.choice([-1,1])) if not any(Q[d]) else Q[d][0]
        Sdeg=random.randint(0,3); usS=rep%3!=0
        S=[[Fr(random.randint(-2,2)) if usS else Fr(0) for _ in range(K.d)] for _ in range(Sdeg+1)]
        ebz=[K.one()]
        for k in range(1,M): ebz.append(K.sc(Fr(1,k),K.mul(ebz[-1],be)))
        G=[Fr(0)]+[Fr((-1)**(k-1),k) for k in range(1,M)]
        T=[];W=[]
        for k in range(M):
            t=K.sc(Fr(0),K.one()); w=t
            for i in range(0,min(k,d)+1): t=K.add(t,K.mul(Q[i],ebz[k-i]))
            for i in range(0,min(k,Sdeg)+1): w=K.add(w,K.sc(G[k-i],S[i]))
            T.append(t);W.append(w)
        L=1
        for t,w in zip(T,W):
            for x in K.add(t,w): L=lcm(L,x.denominator)
        # scale by L: now P=-(T+SG truncated) has coefficients in O_K, hypothesis holds
        Q=[K.sc(Fr(L),q) for q in Q]; T=[K.sc(Fr(L),t) for t in T]
        D=lcm(*range(1,M)) if M>1 else 1
        zp=[K.one()]
        for k in range(1,M+1): zp.append(K.mul(zp[-1],z))
        Qz=K.sc(Fr(0),K.one()); Tz=Qz
        for i,q in enumerate(Q): Qz=K.add(Qz,K.mul(q,zp[i]))
        for i,t in enumerate(T): Tz=K.add(Tz,K.mul(t,zp[i]))
        X=K.sc(Fr(D),Qz);Y=K.sc(Fr(-D),Tz)
        st['cases']+=1; st['Sn0']+=usS
        if not(isint(X) and isint(Y) and all(isint(K.sc(Fr(D),t)) for t in T)): st['intfail']+=1
        if not all(isint(t) for t in T): st['noD_coef']+=1
        if not isint(Tz): st['noD_X0']+=1
        nq=max(mod(*ivabs(q,n,k)).b for q in Q for k in K.embs())
        Eb=iv.mpf(D)*iv.mpf(nq)*(d+1)*2**d
        m=M-d
        for k in K.embs():
            xr,xi=ivabs(X,n,k); yr,yi=ivabs(Y,n,k)
            if not mod(xr,xi).a<=Eb.b: st['bX']+=1
            lhs=mod(xr*E1+yr,xi*E1+yi)
            if not lhs.a<=(E1*Eb/factorial(m)).b: st['bL']+=1
            if lhs.a>(E1*Eb/factorial(m+3)).b: st['tight_neg']+=1
        j=1
        while not (Eb*J(j)).b<=0.25: j+=1
        if not((Qs[j]<(8*Eb).b) and (Qs[j+1]<(8*(4*j+3)*Eb).b)): st['bj']+=1
        nz=any(Qz); st['nonzero']+=nz
        if (8*E1*(4*j+3)*Eb*Eb/factorial(m)).b<=0.5:
            st['hyp']+=1; st['hyp_bad']+=nz
print("[C] R10-A' exact/interval tests:",st)
print("    intfail,bX,bL,bj,hyp_bad must be 0. noD_coef/noD_X0 = cases where D is really needed (neg. control: omit D).")
print("    tight_neg = embeddings where replacing (M-d)! by (M-d+3)! is false (neg. control).")
print("    hyp = cases meeting the final size hypothesis; if 0, the final implication is NOT tested (proof only).")
# [D] "norm" versus product of the small conjugate remainders; y stands for tau=2*pi*i/n
def polyprod(K,fs):
    r={(0,0):K.one()}
    for A,B,C in fs:
        s={}
        for (i,j),c in r.items():
            for (a,b),v in (((0,0),A),((1,0),B),((0,1),C)):
                key=(i+a,j+b); val=K.mul(c,v); s[key]=K.add(s[key],val) if key in s else val
        r=s
    return r
for n in (5,7,8):
    K=F(n); A,B,C=[[Fr(random.randint(-3,3)) for _ in range(K.d)] for _ in range(3)]
    C[1]+=Fr(1)
    ks=K.embs(); lift=lambda k:k if 2*k<=n else k-n
    formal=polyprod(K,[(K.aut(A,k),K.aut(B,k),K.aut(C,k)) for k in ks])
    remain=polyprod(K,[(K.aut(A,k),K.aut(B,k),K.sc(Fr(lift(k)),K.aut(C,k))) for k in ks])
    rat=lambda p: sum(1 for v in p.values() if any(v[1:]))
    tr=K.sc(Fr(0),K.one())
    for k in ks: tr=K.add(tr,K.sc(Fr(lift(k)),K.aut(C,k)))
    print("[D] n=%d: formal norm prod(A^s+B^s x+C^s y): non-rational coeffs %d; product of remainders (y -> k_s y, since log zeta^k = k*tau): %d of %d; trace coeff of tau rational: %s"%(
        n,rat(formal),rat(remain),len(remain),not any(tr[1:])))
