#!/usr/bin/env python3
"""Algorithm B for R8-U5 (defect enumeration).  Python big integers only.  Independent of algA.c:
C_j are obtained as theta-ratios from the recurrence (continuant of the period minus its first letter), Delta from the
trace continuants; torsion points are never enumerated.

For word P (period p), L = k p <= 16: find all m in {-1,0,1}^L, m != 0, whose L-periodic y (y_{n+1}=b_n y_n + y_{n-1} + m_n,
b_n = letter attached to index n, i.e. a_{n+1}) satisfies |y_n|<=1/2 and |y_n| < (2/3) theta_n for all n (theta_n = C_n/sqrt(Delta)).
 |m|<=1 suffices: |m_n| <= K S_n and S_n < 3 (R8-U0(b)), so K < 2/3 forces |m_n| < 2.
Pruning 1: m_n != 0 needs S_n > 3/2:  4 (C_{n-1}+b_n C_n+C_{n+1})^2 > 9 Delta.
Pruning 2: y_n = A_n Y0 + B_n Y1 + P_n (integers A,B,P; Y0=y_0, Y1=y_1).  For r<s<t eliminate (Y0,Y1):
   e_r y_r + e_s y_s + e_t y_t = I,  e_r=A_sB_t-A_tB_s, e_s=A_tB_r-A_rB_t, e_t=A_rB_s-A_sB_r, I = same combination of P.
   Strict bounds give 3 sqrt(Delta)|I| < 2 (|e_r|C_r+|e_s|C_s+|e_t|C_t) =: 2J, else prune: prune iff 9 Delta I^2 >= 4 J^2.
   (In the plane, by Helly, such triples decide feasibility of a family of strips; here we only use the sound direction.)
   Window: t = newest index, r<s among the previous WIN indices.
Leaf: exact periodic solution by solving the integer 2x2 closing system; every bound re-tested exactly.
Output orbits are canonicalised on the torus; ties |y|=1/2 therefore merge.
"""
import sys
from fractions import Fraction as F
WIN=7
def cont(w):
    a,b=0,1          # K of length -1, 0
    for x in w: a,b=b,x*b+a
    return b
def data(P):
    p=len(P)
    C=[cont([P[(j+i)%p] for i in range(1,p)]) for j in range(p)]
    tr=cont(P)+(cont(P[1:-1]) if p>=2 else 0)
    return C,tr,tr*tr-4*(-1)**p
def search(P,k,stats=None):
    p=len(P); L=k*p; C,tr,Dl=data(P)
    b=[P[n%p] for n in range(L+2)]; c=[C[n%p] for n in range(L+2)]
    allowed=[4*(c[(n-1)%p]+b[n]*c[n]+c[(n+1)%p])**2>9*Dl for n in range(p)]
    # positions: equation n (1<=n<=L) gives y_{n+1}; unknowns y_0,y_1
    A=[1,0];B=[0,1]
    for n in range(1,L+1): A.append(b[n]*A[n]+A[n-1]); B.append(b[n]*B[n]+B[n-1])
    # closing: y_L = y_0, y_{L+1} = y_1
    a11,a12,a21,a22=A[L]-1,B[L],A[L+1],B[L+1]-1
    det=a11*a22-a12*a21; D=abs(det)
    if det==0: return D,None
    res={}
    if not any(allowed): return D,res
    trip=[]           # per t: list of (r,s,er,es,et,4J^2)
    for t in range(L+2):
        l=[]
        for r in range(max(0,t-WIN),t):
            for s in range(r+1,t):
                er=A[s]*B[t]-A[t]*B[s]; es=A[t]*B[r]-A[r]*B[t]; et=A[r]*B[s]-A[s]*B[r]
                l.append((r,s,er,es,et,4*(abs(er)*c[r]+abs(es)*c[s]+abs(et)*c[t])**2))
        trip.append(l)
    Pn=[0]*(L+2); nodes=0; D9=9*Dl; m=[0]*(L+1)
    def leaf():
        if not any(m[1:]): return
        r1,r2=-Pn[L],-Pn[L+1]
        x0=r1*a22-a12*r2; x1=a11*r2-a21*r1
        if det<0: x0,x1=-x0,-x1
        y=[x0,x1]
        for n in range(1,L): y.append(b[n]*y[n]+y[n-1]+m[n]*D)
        assert b[L]*y[L]+y[L-1]+m[L]*D==y[1] and y[L]==y[0]
        for n in range(L):
            if 2*abs(y[n])>D or D9*y[n]*y[n]>=4*D*D*c[n]*c[n]: return
        K2=max(F(Dl*y[n]*y[n],D*D*c[n]*c[n]) for n in range(L))
        # exact check of U0(b): K >= |m_n|/S_n at every nonzero defect
        for n in range(1,L+1):
            if m[n]: assert K2*(c[(n-1)%p]+b[n]*c[n]+c[(n+1)%p])**2>=Dl
        # state (y_{-1},y_0) mod 1, phase 0 -> matches algA's (s_{n-1},s_n)
        pts={((y[(i-1)%L])%D,y[i]%D) for i in range(0,L,p)}
        res[min(pts)]=(K2,tuple(m[1:]),pts)
    def dfs(n):
        nonlocal nodes
        for mm in ((0,1,-1) if allowed[n%p] else (0,)):
            nodes+=1
            v=b[n]*Pn[n]+Pn[n-1]+mm; t=n+1; Pn[t]=v; ok=True
            for r,s,er,es,et,J in trip[t]:
                I=er*Pn[r]+es*Pn[s]+et*v
                if D9*I*I>=J: ok=False;break
            if ok:
                m[n]=mm
                if n==L: leaf()
                else: dfs(n+1)
    dfs(1)
    if stats is not None: stats[0]+=nodes
    return D,res
def line(P):
    out=[]; st=[0]
    for k in range(1,16//len(P)+1):
        D,res=search(P,k,st); w=",".join(map(str,P))
        if res is None: out.append("Z %s | %d"%(w,k)); continue
        for rep,(K2,m,pts) in sorted(res.items()):
            out.append("B %s | %d %d | %s | %d %d | %s"%(w,k,D,K2,rep[0],rep[1],",".join(map(str,m))))
            for q in sorted(pts): out.append("Q %s | %d %d | %d %d"%(w,k,D,q[0],q[1]))
        out.append("H %s | %d %d %d %d"%(w,k,D,len(res),sum(len(v[2]) for v in res.values())))
    return out,st[0]
def main():
    import os,time,random
    from multiprocessing import Pool
    from words import all_words
    W=all_words()
    if sys.argv[1]=="--sample":
        ns=int(sys.argv[2]); rng=random.Random(20261129); by={}
        for w in W: by.setdefault(len(w),[]).append(w)
        for p in sorted(by):
            s=rng.sample(by[p],min(ns,len(by[p]))); t=time.time(); nd=0
            for w in s: nd+=line(w)[1]
            dt=time.time()-t; print("p=%2d words=%6d sample=%3d nodes=%9d %.2fs -> layer %.0f core-s"%(p,len(by[p]),len(s),nd,dt,dt/len(s)*len(by[p])),flush=True)
        return
    out=sys.argv[1]; parts=out+".parts"; os.makedirs(parts,exist_ok=True); random.Random(2).shuffle(W)
    ch=[W[i:i+64] for i in range(0,len(W),64)]
    todo=[(i,ch[i],"%s/%05d.txt"%(parts,i)) for i in range(len(ch)) if not os.path.exists("%s/%05d.txt"%(parts,i))]
    t=time.time()
    with Pool(int(os.environ.get("R8_JOBS","11"))) as pool:
        for _ in pool.imap_unordered(work,todo): pass
    tot=0
    with open(out,"w") as g:
        for i in range(len(ch)):
            for l in open("%s/%05d.txt"%(parts,i)):
                if l.startswith("NODES"): tot+=int(l.split()[1])
                else: g.write(l)
        g.write("ALGB-COMPLETE words=%d chunks=%d nodes=%d wall=%.0fs\n"%(len(W),len(ch),tot,time.time()-t))
    print(open(out).read()[-100:])
def work(a):
    import os
    i,ws,f=a; o=[]; n=0
    for w in ws: l,s=line(w); o+=l; n+=s
    open(f+".tmp","w").write("\n".join(o)+"\nNODES %d\n"%n); os.rename(f+".tmp",f)
if __name__=="__main__": main()
