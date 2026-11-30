"""Audit, material 1 (criteria). Category 4: finite checks only.
[A] exact: D'(m,Delta) formula, rank test mod p, D'>=2m+1; negative control Delta=1.
[B] exact: T2 needs linear independence of the two forms (kernel example).
[C] DIAGNOSTIC floats: minimal points of A+B e+C pi, heights max(|B|,|C|)<=X."""
import math, random
random.seed(108)
def binom2(k): return (k+2)*(k+1)//2 if k>=0 else 0
p=1000003
def rank_mod(rows):
    rows=[r[:] for r in rows]; rk=0; nc=len(rows[0])
    for c in range(nc):
        piv=next((i for i in range(rk,len(rows)) if rows[i][c]%p),None)
        if piv is None: continue
        rows[rk],rows[piv]=rows[piv],rows[rk]
        inv=pow(rows[rk][c],p-2,p); rows[rk]=[v*inv%p for v in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]%p:
                f=rows[i][c]; rows[i]=[(a-f*b)%p for a,b in zip(rows[i],rows[rk])]
        rk+=1
    return rk
bad=0;n=0
for m in range(1,61):
    if binom2(m)<2*m+1: bad+=1
    for D in range(2,m+1):
        n+=1
        d=binom2(m)-binom2(m-D)
        if 2*d!=D*(2*m+3-D) or d<2*m+1: bad+=1
print("[A] (m,Delta) pairs m<=60:",n,"failures:",bad)
rb=0;rn=0
for m in range(2,8):
    mons=[(i,j) for i in range(m+1) for j in range(m+1-i)]; idx={q:k for k,q in enumerate(mons)}
    for D in range(2,m+1):
        P={(i,j):random.randint(-5,5) for i in range(D+1) for j in range(D+1-i)}; P[(D,0)]=1
        rows=[]
        for a in range(m-D+1):
            for b in range(m-D+1-a):
                r=[0]*len(mons)
                for (i,j),c in P.items(): r[idx[(i+a,j+b)]]+=c
                rows.append(r)
        rn+=1
        if len(mons)-rank_mod(rows)!=D*(2*m+3-D)//2: rb+=1
print("[A] random rank tests (mod p):",rn,"failures:",rb)
print("[A] NEG control Delta=1 (P1 false): pairs m=2..60 with D'<2m+1:",
      sum(1 for m in range(2,61) if binom2(m)-binom2(m-1)<2*m+1),"of 59 (expected 59)")
# [B] pi = rho + sigma e with rho=2, sigma=1/3 (formal): b=3, form (A,B,C)->(b(A+C rho), b(B+C sigma))
def img(v): A,B,C=v; return (3*A+6*C, 3*B+C)
v=(-6,-1,3)
print("[B] images of v and 2v (dependent pair):",img(v),img(tuple(2*t for t in v)),
      "-> both zero, so independence of the pair is needed")
w=(1,0,0)
print("[B] NEG/positive contrast, independent w:",img(w),"nonzero")
# [C]
X=500
best=10.0; pts=[]
shell={}
for B in range(0,X+1):
    for C in range(-X,X+1):
        if B==0 and C<=0: continue
        h=max(B,abs(C)); s=B*math.e+C*math.pi; A=-round(s); L=abs(s+A)
        if h not in shell or L<shell[h][0]: shell[h]=(L,(A,B,C))
for h in sorted(shell):
    L,v=shell[h]
    if L<best: best=L; pts.append((h,L,v))
def cross(u,v): return (u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
dep=sum(1 for a,b in zip(pts,pts[1:]) if cross(a[2],b[2])==(0,0,0))
mx=max(a[1]*b[0]**2 for a,b in zip(pts,pts[1:])); 
mx3=max(a[1]*b[0]**3 for a,b in zip(pts,pts[1:]))
print("[C] X<=%d minimal points: %d, dependent adjacent pairs: %d"%(X,len(pts),dep))
print("[C] max L_i*X_{i+1}^2 = %.4f (expected <=1)"%mx)
print("[C] NEG control exponent 3: max L_i*X_{i+1}^3 = %.1f (bound <=1 violated: %s)"%(mx3,mx3>1))
