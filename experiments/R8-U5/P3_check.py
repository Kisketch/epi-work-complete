#!/usr/bin/env python3
"""Independent checker for P3_gen.py certificates.  Integers only (no Fraction, no float); does not import the generator.
Checks: 3 num^2 < den^2 and 3 num < 2 den; roots are exactly {T} u {1..A0-1}; every split has exactly 3(B-1)+1 children
(letters 1..B-1 times defects 0,1,-1, then the closed child); every leaf triple satisfies the strict integer inequality.
theta upper bounds recomputed differently: lower bound of [0;l_1..l_k+t], t in {0} u {1 or 1/B}, via continuant pairs.
"""
import sys,json,gzip,hashlib
sys.setrecursionlimit(10000)
def lower(ls,cap):           # cap=(cn,cd): tail t in [0,cn/cd]; returns (num,den), the minimum of the two endpoint values
    best=None
    for tn,td in ((0,1),cap):
        n,d=tn,td
        for l in reversed(ls): n,d=d,l*d+n
        if best is None or n*best[1]<best[0]*d: best=(n,d)
    return best
class Chk:
    def __init__(s,a,tn,td,A0,B): s.a,s.tn,s.td,s.A0,s.B=a,tn,td,A0,B; s.leaves=s.splits=s.empty=0; s.depth=0; s.minslack=None
    def strip(s,i,Rl,Ll,cr,cl):
        """index i -> centre (cn,cd), half (hn,hd)"""
        T=s.a is None; letters={}
        if not T: letters[0]=s.a
        for j,(l,_) in enumerate(Rl,1): letters[j]=l
        for j,(l,_) in enumerate(Ll,1): letters[-j]=l
        hi=len(Rl)+1; lo=-len(Ll)-1
        if T and i==0: return (0,1),(s.tn,s.td*s.A0)
        right=[letters[k] for k in range(i+1,hi)]; capR=(1,s.B) if cr else (1,1)
        xn,xd=lower(right,capR) if i<hi else (0,1)
        if T: left=[letters[k] for k in range(i-1,0,-1)]; capL=(1,s.A0)
        else: left=[letters[k] for k in range(i-1,lo,-1)] if i>lo else []; capL=(1,s.B) if cl else (1,1)
        vn,vd=lower(left,capL) if (T or i>lo) else (0,1)
        if i in letters: base=letters[i]
        elif i==hi: base=s.B if cr else 1
        else: base=s.B if cl else 1
        if i not in letters and base==s.B: hn,hd=s.tn,s.td*s.B      # same weak bound theta<1/B as the generator
        else: hn,hd=s.tn*xd*vd, s.td*(base*xd*vd+xn*vd+vn*xd)       # tau/(base+x+v)
        if T and i==1:                                              # y_1 in [R0,h], R0=(td-tn)/(2 td)
            rn,rd=s.td-s.tn,2*s.td
            if hn*rd<rn*hd: return None
            return (rn*hd+hn*rd,2*rd*hd),(hn*rd-rn*hd,2*rd*hd)
        return (0,1),(hn,hd)
    def forms(s,Rl,Ll,idx):
        f={0:(1,0,0),1:(0,1,0)}
        if s.a is not None: f[-1]=(-s.a,1,-1)
        for j,(l,m) in enumerate(Rl,1): f[j+1]=tuple(l*f[j][q]+f[j-1][q]+(m if q==2 else 0) for q in range(3))
        for j,(l,m) in enumerate(Ll,1): f[-j-1]=tuple(f[-j+1][q]-l*f[-j][q]-(m if q==2 else 0) for q in range(3))
        return f[idx]
    def leaf(s,t,Rl,Ll,cr,cl):
        s.leaves+=1; s.depth=max(s.depth,len(Rl)+len(Ll))
        if t==[]:
            assert s.a is None and s.strip(1,Rl,Ll,cr,cl) is None,"bad empty leaf"; s.empty+=1; return
        assert len(t)==3 and t[0]<t[1]<t[2] and t[2]<=len(Rl)+1 and t[0]>=(0 if s.a is None else -len(Ll)-1),"bad triple"
        f=[s.forms(Rl,Ll,i) for i in t]; g=[s.strip(i,Rl,Ll,cr,cl) for i in t]; assert None not in g
        e=[f[1][0]*f[2][1]-f[1][1]*f[2][0], f[2][0]*f[0][1]-f[2][1]*f[0][0], f[0][0]*f[1][1]-f[0][1]*f[1][0]]
        assert all(sum(e[q]*f[q][c] for q in range(3))==0 for c in (0,1))
        den=1
        for (cn,cd),(hn,hd) in g: den*=cd*hd; assert cd>0 and hd>0 and hn>=0
        lhs=0; rhs=0
        for q in range(3):
            (cn,cd),(hn,hd)=g[q]; lhs+=e[q]*(f[q][2]*den-cn*(den//cd)); rhs+=abs(e[q])*hn*(den//hd)
        assert abs(lhs)>rhs,"triple does not certify infeasibility"
    def walk(s,t,Rl,Ll,cr,cl):
        assert t!="FAIL","undecided node"
        if t and t[0] in("R","L"):
            s.splits+=1; side,ch=t; assert len(t)==2 and len(ch)==3*(s.B-1)+1,"incomplete split"
            if side=="R": assert not cr,"closed side split"
            else: assert s.a is not None and not cl,"illegal left split"
            k=0
            for l in range(1,s.B):
                for m in (0,1,-1):
                    if side=="R": s.walk(ch[k],Rl+[(l,m)],Ll,cr,cl)
                    else: s.walk(ch[k],Rl,Ll+[(l,m)],cr,cl)
                    k+=1
            if side=="R": s.walk(ch[k],Rl,Ll,True,cl)
            else: s.walk(ch[k],Rl,Ll,cr,True)
        else: s.leaf(t,Rl,Ll,cr,cl)
def check(lines,quiet=False):
    H=json.loads(lines[0]); (tn,td),A0,B=H["tau"],H["A0"],H["B"]
    assert 0<tn<td and 3*tn*tn<td*td and 3*tn<2*td and A0>=2 and B>=2,"bad parameters"
    seen=[]; L=S=E=D=0
    for l in lines[1:]:
        a,t=json.loads(l); assert a is None or (isinstance(a,int) and 1<=a<A0); seen.append(a)
        c=Chk(a,tn,td,A0,B); c.walk(t,[],[],False,a is None); L+=c.leaves;S+=c.splits;E+=c.empty;D=max(D,c.depth)
    assert len(seen)==A0 and set(seen)=={None}|set(range(1,A0)),"roots incomplete"
    return tn,td,A0,B,len(seen),S,L,E,D
def main():
    for fn in sys.argv[1:]:
        lines=gzip.open(fn,"rt").read().split("\n")
        assert lines[-1]==""; lines=lines[:-1]
        r=check(lines); print("%s sha256 %s: VALID tau=%d/%d A0=%d B=%d roots=%d splits=%d leaves=%d (empty-interval %d) maxdepth=%d"%((fn.split("/")[-1],hashlib.sha256(open(fn,"rb").read()).hexdigest()[:16])+r),flush=True)
        # negative tests on this certificate
        def rejected(ls):
            try: check(ls); return False
            except AssertionError: return True
        H=json.loads(lines[0]); bad1=lines[:-1]
        i2=next(i for i in range(1,len(lines)) if json.loads(lines[i])[0]==2); o=json.loads(lines[i2]); o[1][1]=o[1][1][:-1]
        bad2=lines[:i2]+[json.dumps(o)]+lines[i2+1:]
        # invalid by construction: at the root of a=2 the only triple is (-1,0,1) and it does not certify (the node is a split).
        # (A first draft replaced a deep leaf by [-1,0,1]; for tau=1/2,11/20,57/100 that is a genuinely VALID certificate there,
        #  so acceptance was correct and the test was wrong, not the checker.)
        o=json.loads(lines[i2]); assert o[1][0] in("R","L"); o[1]=[-1,0,1]; bad3=lines[:i2]+[json.dumps(o)]+lines[i2+1:]
        bad4=[json.dumps({"tau":[578,1000],"A0":H["A0"],"B":H["B"]})]+lines[1:]
        print("   negative tests rejected: missing root %s, missing child %s, invalid triple %s, tau=578/1000 %s"%tuple(map(rejected,(bad1,bad2,bad3,bad4))))
        assert all(map(rejected,(bad1,bad2,bad3,bad4)))
    print("P3-CHECK-COMPLETE")
if __name__=="__main__": main()
