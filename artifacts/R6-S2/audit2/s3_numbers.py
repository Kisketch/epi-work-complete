# audit2 s3: exact recomputation of numbers in Sec. 11.2 (own code; nothing imported from experiments/). Category 4.
from fractions import Fraction as Fr
from itertools import product
import heapq
def conts(W):
    l=len(W); c=[0]*(l+2); c[1]=1
    for j in range(1,l+1): c[j+1]=W[j-1]*c[j]+c[j-1]
    cp=[0]*(l+2); cp[l]=1
    for j in range(l,0,-1): cp[j-1]=W[j-1]*cp[j]+cp[j+1]
    return c,cp,c[l+1]
def vv(W,r):
    c,cp,K=conts(W)
    return max(Fr(min(c[j]*r%K,-c[j]*r%K),c[j]*cp[j]) for j in range(1,len(W)+1))
def mstar(W):
    # integer arithmetic: compare products with common denominator-free max via early exit
    c,cp,K=conts(W); l=len(W)
    best=None;arg=[]
    cc=[(c[j],c[j]*cp[j]) for j in range(1,l+1)]
    bn,bd=10**9,1
    for r in range(1,K//2+1):       # v(r)=v(-r)
        mn,md=0,1; ok=True
        for cj,d in cc:
            x=cj*r%K
            if 2*x>K: x=K-x
            if x*md>mn*d:
                mn,md=x,d
                if mn*bd>bn*md: ok=False;break
        if ok:
            if mn*bd<bn*md: bn,bd=mn,md; arg=[r]
            elif mn*bd==bn*md: arg.append(r)
    return Fr(bn,bd),arg,K
words=set()
for L in range(0,6):
    for W in product(range(1,6),repeat=L): words.add(W)
for L in range(0,11):
    for W in product((1,2),repeat=L): words.add(W)
for W in [(),(1,),(1,1),(2,),(1,1,1),(2,3),(5,1,5)]: words.add(W)
print("number of words:",len(words))
res={}; K2=0; Kmax=0; le60=0
for W in words:
    c,cp,K=conts(W); Kmax=max(K,Kmax)
    if K<=60: le60+=1
    if K==1: res[W]=Fr(1); continue
    K2+=1
    m,_,_=mstar(W); res[W]=min(Fr(1),m)
print("K>=2:",K2,"max K:",Kmax,"K<=60:",le60)
print("nu<1:",sum(v<1 for v in res.values()),"nu=1:",sum(v==1 for v in res.values()))
mn=min(res.values()); print("min:",mn,[W for W in res if res[W]==mn],"K=",conts((5,1,1,1,5))[2])
print("nu<1/4:",sum(v<Fr(1,4) for v in res.values())," any <=2/3:",any(v<=Fr(2,3) for v in res.values()))
for W in [(),(1,),(1,1),(2,),(1,1,1),(2,3),(5,1,5),(3,1,3)]: print(W,res[W],"K",conts(W)[2])
print("(5,1,5): v(5)=",vv((5,1,5),5),"sigma=",conts((5,1))[2],"loop label dist:",min(abs(Fr(5-6*5,35)-s) for s in (-1,0,1)))
fam={w:min(Fr(1),mstar((w,1,w))[0]) for w in list(range(1,13))+[16,20,25,30,40]}
print("(w,1,w): w=1,2:",fam[1],fam[2]," rest w/(w+1):",all(fam[w]==Fr(w,w+1) for w in fam if w>2))
# independent: brute-force nu via graph (min bottleneck cycle) for K<=12, all words in table
def nu_graph(W):
    c,cp,K=conts(W); l=len(W); sig=c[l] if l else 1
    v=[vv(W,r) if l else Fr(0) for r in range(K)]
    E=[]
    for r in range(K):
        for s in range(K):
            x=Fr(s-sig*r,K)%1
            for t in {x,x-1}:
                if r==s==0 and t==0: continue
                E.append((max(abs(t),v[r],v[s]),r,s,False))
    E.append((Fr(1),0,0,False)); E.append((Fr(0),0,0,True))
    vals=sorted({e[0] for e in E if not e[3]})
    for B in vals:
        adj=[[] for _ in range(K)]
        nt=[]
        for w,r,s,tr in E:
            if w<=B:
                adj[r].append(s)
                if not tr: nt.append((r,s))
        for (r,s) in nt:
            seen={s};st=[s]
            while st:
                x=st.pop()
                for y in adj[x]:
                    if y not in seen: seen.add(y);st.append(y)
            if r in seen: return B
cnt=mis=0
for W in words:
    if conts(W)[2]<=14:
        cnt+=1
        if nu_graph(W)!=res[W]: mis+=1; print("MISMATCH",W)
print("graph brute force K<=14:",cnt,"words, mismatches",mis)
W16=(2,5,1,2,2,1,5,1,1,1,5,1,2,3,12,1)
m,a,K=mstar(W16); print("W16 len",len(W16),"K=",K,"m*=",m,float(m),"argmin",a,"<12/17:",m<Fr(12,17))
W41=(13,1,1,4,1,1,1,4,1,2,1,3,1,4,1,1,1,4,2,2,1,2,2,4,1,1,1,4,1,3,1,2,1,4,1,1,1,4,1,1,13)
c,cp,K=conts(W41); r=2844860150286
v=vv(W41,r); print("W41 len",len(W41),"K=",K,K==571221679158823,"r%K!=0:",r%K!=0,"v(r)=",v,v==Fr(149729481594,215600073119),float(v),">2/3:",v>Fr(2,3),"<0.7:",v<Fr(7,10),"<891/1270:",v<Fr(891,1270))
from decimal import Decimal,getcontext
getcontext().prec=20; print("decimals:",Decimal(149729481594)/Decimal(215600073119),Decimal(891)/Decimal(1270))
print("NEGATIVE CONTROL: v(r+1) for W41 =",float(vv(W41,r+1)),"(must differ)")
print("COMPLETED s3_numbers")
