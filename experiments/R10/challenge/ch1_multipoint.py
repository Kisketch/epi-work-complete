"""R10 route challenge, test 1 (category 4: finite exact checks, proves nothing in general).

Multi-point type-I Pade P+Q*exp(beta z)+S*G with RATIONAL coefficients, extra node xi in Q*.
exp(beta*xi) is transcendental (Lindemann), so over Q a T-jet condition at xi splits:
 case A: G has rational jet at xi      -> conditions for Q and for P+SG are separate
 case B: G(xi) transcendental, jets of G' rational -> 'structural' vanishing (1,e^.,G(xi)
         treated as formally independent) splits in three.
We treat the transcendental values as formal variables and compute exact ranks over Q.
Claim A: solutions = {(z-xi)^T | Q and P+SG=O((z-xi)^T)}; rank over Q = 2T (T per split part).
Claim B: solutions = {(z-xi)^T divides P,Q,S}; rank = 3T, i.e. no gain after division.
Negative control: if e^{beta xi} is (wrongly) replaced by a rational number, rank is only T.
"""
from fractions import Fraction as Fr
from math import comb, factorial

def rank(rows):
    rows=[r[:] for r in rows]; rk=0
    if not rows: return 0
    for c in range(len(rows[0])):
        p=next((i for i in range(rk,len(rows)) if rows[i][c]!=0),None)
        if p is None: continue
        rows[rk],rows[p]=rows[p],rows[rk]
        inv=1/rows[rk][c]
        for i in range(rk+1,len(rows)):
            if rows[i][c]!=0:
                f=rows[i][c]*inv
                rows[i]=[a-f*b for a,b in zip(rows[i],rows[rk])]
        rk+=1
    return rk

def shift(a,xi,k):            # [t^k] of (xi+t)^a
    return Fr(comb(a,k))*xi**(a-k) if k<=a else Fr(0)

def conj_jet(a,xi,ser,T):     # jet of (xi+t)^a * ser(t)
    return [sum(shift(a,xi,i)*ser[k-i] for i in range(k+1)) for k in range(T)]

def run(n,T,xi,beta,gser,formalG,fake=None):
    e=[beta**k/Fr(factorial(k)) for k in range(T)]
    one=[Fr(1)]+[Fr(0)]*(T-1)
    cols=[]   # each column: vector (part1 | part_e | part_G)
    for a in range(n+1):
        cols.append(conj_jet(a,xi,one,T)+[Fr(0)]*(2*T))
    for a in range(n+1):
        q=conj_jet(a,xi,e,T)
        if fake is None: cols.append([Fr(0)]*T+q+[Fr(0)]*T)
        else: cols.append([fake*x for x in q]+[Fr(0)]*(2*T))
    for a in range(n+1):
        rat=conj_jet(a,xi,gser,T)
        g=conj_jet(a,xi,one,T) if formalG else [Fr(0)]*T
        cols.append(rat+[Fr(0)]*T+g)
    rows=[list(r) for r in zip(*cols)]
    return rank(rows)

def jet_binom(xi,T):   # (1-z)^{-1/1} = 1/(1-z): rational jet at xi != 1 (G rational, still a valid test)
    return [Fr(1)/(1-xi)**(k+1) for k in range(T)]
def jet_atan(xi,T):    # atan(z)-atan(xi): jets of 1/(1+z^2) integrated, value left formal
    d=[Fr(0)]*T
    den=[1+xi*xi,2*xi,Fr(1)]
    for k in range(T):
        s=Fr(1) if k==0 else Fr(0)
        for i in (1,2):
            if k-i>=0: s-=den[i]*d[k-i]
        d[k]=s/den[0]
    return [Fr(0)]+[d[k]/(k+1) for k in range(T-1)]

ok=True
for xi in (Fr(1),Fr(1,2),Fr(-2),Fr(3,5)):
    for beta in (Fr(1),Fr(1,2),Fr(-3)):
        for n,T in ((3,2),(5,4),(7,6)):
            rB=run(n,T,xi,beta,jet_atan(xi,T),True)
            okB=(rB==3*T)
            if xi!=1:
                rA=run(n,T,xi,beta,jet_binom(xi,T),False)
                rC=run(n,T,xi,beta,jet_binom(xi,T),False,fake=Fr(3))
                okA=(rA==2*T); okC=(rC==T)
            else: rA=rC=None; okA=okC=True
            ok&=okA and okB and okC
            print(f"xi={xi} beta={beta} n={n} T={T}: rankA={rA} (2T={2*T}) rankB={rB} (3T={3*T}) control={rC} (T={T})")
print("ALL CLAIMS MATCH:",ok)
print("Category 4. The general statement needs the short argument (Lindemann), not this table.")
