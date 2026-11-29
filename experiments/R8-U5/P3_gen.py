#!/usr/bin/env python3
"""R8-U5 P3 certificate GENERATOR (exact Fractions; floats only guess which triple to try first).
Claim for tau<1/sqrt3 rational: no alpha irrational and beta with |y_i| <= tau*theta_i for all large i has a nonzero defect infinitely often.
Case C(a), 1<=a<A0: defect m_0=1 (sign symmetry) at index 0 (relative), letter a.  unknowns (y_0,y_1).
   y_{-1}=y_1-a y_0-1;  right eq. at i>=1: y_{i+1}=l_i y_i+y_{i-1}+m_i;  left eq. at i<=-1: y_{i-1}=y_{i+1}-l_i y_i-m_i.
Case T (a>=A0): |a y_0|<=tau a theta_0<tau, so |y_1|+|y_{-1}|>1-tau, so one side has |y_{+-1}|>=R0:=(1-tau)/2.  z_j=(-1)^j y_{-j}
   obeys the right-hand recurrence with mirrored theta bounds, so it is enough to refute  y_1>=R0, |y_0|<=tau/A0  on the right side.
Branching: reveal the next letter on one side: l in 1..B-1 with defect in {-1,0,1} (|m|<3tau<2), or "l>=B" (side closed: theta<1/B, tail in [0,1/B]).
theta_i = 1/(l_i+x_i+v_i) is bounded above with lower bounds of x_i,v_i (unknown tails in [0,1]).  Leaf certificate = indices r<s<t:
   e_r F_r+e_s F_s+e_t F_t = I (linear forms in the 2 unknowns, e = 2x2 minors) and |I - sum e*centre| > sum |e| halfwidth.
Tree encoding: leaf [r,s,t] ; leaf [] = interval for y_1 empty (case T) ; split ["R"|"L", [children...]] in the order
   (l=1:m=0,1,-1),(l=2:...),...,(l=B-1:...),closed.   Output: one JSON line per root, gzip.
"""
import sys,json,gzip,time,os
from fractions import Fraction as F
from multiprocessing import Pool
def lowtail(ls,closed,B):
    vals=[]
    for t in (F(0),F(1,B) if closed else F(1)):
        v=t
        for l in reversed(ls): v=1/(l+v)
        vals.append(v)
    return min(vals)
class Gen:
    def __init__(s,a,tau,A0,B,maxd): s.a,s.tau,s.A0,s.B,s.maxd=a,tau,A0,B,maxd; s.nodes=s.leaves=0; s.deep=0; s.fail=[]
    def strips(s,L,R,cl,cr):
        """list of (index, form(p,q,c), centre, half); None if the y_1-interval is empty"""
        T=s.a is None; forms={0:(1,0,0),1:(0,1,0)}; let={}
        if not T: forms[-1]=(-s.a,1,-1); let[0]=s.a
        for j,(l,m) in enumerate(R):
            u,w=forms[j+1],forms[j]; forms[j+2]=(l*u[0]+w[0],l*u[1]+w[1],l*u[2]+w[2]+m); let[j+1]=l
        for j,(l,m) in enumerate(L):
            u,w=forms[-j-1],forms[-j]; forms[-j-2]=(w[0]-l*u[0],w[1]-l*u[1],w[2]-l*u[2]-m); let[-j-1]=l
        hi=len(R)+1; lo=0 if T else -len(L)-1; out=[]
        for i in range(lo,hi+1):
            if T and i==0: h=s.tau/s.A0
            else:
                x=lowtail([let[k] for k in range(i+1,hi)],cr,s.B) if i<hi else F(0)
                if i==lo: v=F(0)
                elif T: v=lowtail([let[k] for k in range(i-1,0,-1)],True,s.A0)
                else: v=lowtail([let[k] for k in range(i-1,lo,-1)],cl,s.B)
                if i in let: h=s.tau/(let[i]+x+v)
                elif (i==hi and cr) or (i==lo and cl): h=s.tau/s.B
                else: h=s.tau/(1+x+v)
            c=F(0)
            if T and i==1:
                R0=(1-s.tau)/2
                if h<R0: return None
                c=(R0+h)/2; h=(h-R0)/2
            out.append((i,forms[i],c,h))
        return out
    def cert(s,S):
        if S is None: return []
        fl=[(f,float(c),float(h)) for _,f,c,h in S]; cand=[]
        n=len(S)
        for i in range(n):
            for j in range(i+1,n):
                for k in range(j+1,n):
                    (a,ca,ha),(b,cb,hb),(d,cd,hd)=fl[i],fl[j],fl[k]
                    ea=b[0]*d[1]-b[1]*d[0]; eb=d[0]*a[1]-d[1]*a[0]; ed=a[0]*b[1]-a[1]*b[0]
                    I=ea*(a[2]-ca)+eb*(b[2]-cb)+ed*(d[2]-cd); W=abs(ea)*ha+abs(eb)*hb+abs(ed)*hd
                    if abs(I)>W*(1-1e-9): cand.append((abs(I)/W if W>0 else 1e9,i,j,k))
        for _,i,j,k in sorted(cand,reverse=True)[:5]:
            (_,a,ca,ha),(_,b,cb,hb),(_,d,cd,hd)=S[i],S[j],S[k]
            ea=b[0]*d[1]-b[1]*d[0]; eb=d[0]*a[1]-d[1]*a[0]; ed=a[0]*b[1]-a[1]*b[0]
            I=ea*(a[2]-ca)+eb*(b[2]-cb)+ed*(d[2]-cd)
            if abs(I)>abs(ea)*ha+abs(eb)*hb+abs(ed)*hd: return [S[i][0],S[j][0],S[k][0]]
        return None
    def rec(s,L,R,cl,cr):
        s.nodes+=1; c=s.cert(s.strips(L,R,cl,cr))
        if c is not None: s.leaves+=1; s.deep=max(s.deep,len(L)+len(R)); return c
        if (cl and cr) or len(L)+len(R)>=s.maxd or len(s.fail)>=5: s.fail.append((L,R,cl,cr)); return "FAIL"
        right=(not cr) and (cl or len(R)<=len(L)); ch=[]
        for l in range(1,s.B):
            for m in (0,1,-1):
                ch.append(s.rec(L,R+[(l,m)],cl,cr) if right else s.rec(L+[(l,m)],R,cl,cr))
        ch.append(s.rec(L,R,cl,True) if right else s.rec(L,R,True,cr))
        return ["R" if right else "L",ch]
def job(x):
    a,tn,td,A0,B,maxd=x; t=time.time(); g=Gen(a,F(tn,td),A0,B,maxd); tree=g.rec([],[],a is None,False)
    return a,tree,g.nodes,g.leaves,g.deep,g.fail,time.time()-t
def main():
    tn,td,A0,B,maxd,out=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),sys.argv[6]
    assert 3*tn*tn<td*td and 3*tn<2*td
    jobs=[(a,tn,td,A0,B,maxd) for a in [None]+list(range(1,A0))]; tot=[0,0,0]; bad=0
    with Pool(int(os.environ.get("R8_JOBS","11"))) as p, gzip.open(out,"wt") as g:
        g.write(json.dumps({"tau":[tn,td],"A0":A0,"B":B})+"\n")
        for a,tree,n,l,d,f,t in p.imap(job,jobs,chunksize=1):
            print("tau=%d/%d a=%s nodes=%d leaves=%d depth=%d fails=%d %.1fs"%(tn,td,"a>=%d"%A0 if a is None else a,n,l,d,len(f),t),flush=True)
            for x in f[:3]: print("   UNDECIDED",x,flush=True)
            bad+=len(f); tot[0]+=n; tot[1]+=l; tot[2]=max(tot[2],d); g.write(json.dumps([a,tree],separators=(",",":"))+"\n")
    print("P3-GEN-COMPLETE tau=%d/%d A0=%d B=%d nodes=%d leaves=%d maxdepth=%d undecided=%d"%(tn,td,A0,B,*tot,bad))
if __name__=="__main__": main()
