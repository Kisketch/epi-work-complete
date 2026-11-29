"""Word families R-A, R-B, R-C of the R8-U5 spec.  Dedup by CYCLIC SHIFT ONLY (no reversal, no primitivity reduction)."""
from itertools import product
def canon(w):
    w=tuple(w); return min(w[i:]+w[:i] for i in range(len(w)))
def necklaces(A,p):
    # words that are their own minimal rotation
    for w in product(range(1,A+1),repeat=p):
        if w[0]!=min(w): continue
        if canon(w)==w: yield w
def RA():
    S=set()
    for A,P in ((6,6),(12,4),(40,2)):
        for p in range(1,P+1): S.update(necklaces(A,p))
    return S
def RB():
    S=set()
    for A,P in ((2,12),(4,8)):
        for p in range(1,P+1): S.update(necklaces(A,p))
    return S
def RC():
    S=set()
    def add(w): S.add(canon(w)); S.add(canon(tuple(reversed(w))))
    for a in range(3,201):
        add((a,1,1,1)); add((a,1,2,1))
        for c in range(1,13):
            add((a,1,c,1)); add((a,1,c,1,1)); add((a,c))
    for a in list(range(3,13))+[20,50,100,1000]:
        for l in range(1,6):          # U of length 1..5, letters <=4
            for U in product(range(1,5),repeat=l): add((a,)+U)
        add((a,))                     # U empty
    return S
def families():
    return {"R-A":RA(),"R-B":RB(),"R-C":RC()}
def all_words():
    F=families(); return sorted(set().union(*F.values()),key=lambda w:(len(w),w))
if __name__=="__main__":
    F=families()
    for k,v in F.items(): print(k,len(v))
    W=all_words(); print("union",len(W)); print("(P,k) pairs with kp<=16:",sum(16//len(w) for w in W))
