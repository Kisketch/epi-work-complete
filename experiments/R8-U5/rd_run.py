#!/usr/bin/env python3
"""R-D driver.  Spec: p<=40, letters 1..1000 log-uniform, starts = perturbed (1,2)-words / periodised R7 best words / random,
>=50 restarts, >=1e5 ACTUAL evaluations each (an evaluation = one full float evaluation of one (word, defects, sign); no cache).
Every restart's best is recomputed EXACTLY (big integers); verdict uses exact K^2 only.  Resumable (OUT.parts)."""
import sys,os,subprocess,hashlib,random,time
from fractions import Fraction as F
from concurrent.futures import ThreadPoolExecutor
from algB import cont,data
here=os.path.dirname(os.path.abspath(__file__)); src=open(here+"/rd.c","rb").read()
SEED=20261129
R7=[(13,1,1,4,1,1,1,4,1,2,1,3,1,4,1,1,1,4,2,2,1,2,2,4,1,1,1,4,1,3,1,2,1,4,1,1,1,4,1,1,13),   # length 41: truncated to 40 letters (p<=40)
    (2,1,1,1,4,1,1,1,3,1,1,1,3,1,1,1,4,1,1,1,2),(2,1,5,1,1,1,5,1,2),(2,5,1,1,1,5,2),(6,1,1,1,5,2,6)]
def exact(b,m,sg):
    """exact K^2 of the (2-)periodic solution; returns (K2,D,y0,y1 numerators,L2) ; asserts non-lattice"""
    b=list(b)*(2 if sg<0 else 1); m=list(m)+([-x for x in m] if sg<0 else []); L=len(b)
    C,tr,Dl=data(tuple(b))
    A,B,P=[1,0],[0,1],[0,0]                 # y_n = A y_0 + B y_1 + P ; y_{n+1}=b_n y_n+y_{n-1}+m_n
    for n in range(1,L+1): A.append(b[n%L]*A[n]+A[n-1]);B.append(b[n%L]*B[n]+B[n-1]);P.append(b[n%L]*P[n]+P[n-1]+m[n%L])
    a,c,d,e=A[L]-1,B[L],A[L+1],B[L+1]-1; det=a*e-c*d; assert det!=0
    y0,y1=-P[L]*e+c*P[L+1],-a*P[L+1]+d*P[L]; D=det
    if D<0: D,y0,y1=-D,-y0,-y1
    y=[y0,y1]
    for n in range(1,L): y.append(b[n]*y[n]+y[n-1]+m[n]*D)
    assert y[L]==y[0] and b[0]*y[L]+y[L-1]+m[0]*D==y[1]
    dist=[min(v%D,D-v%D) for v in y[:L]]
    assert any(dist),"lattice"
    return max(F(Dl*q*q,(D*C[n])**2) for n,q in enumerate(dist)),D,y[L-1]%D,y0%D,L
def starts(mode,r,rng):
    k=r%3; lt=lambda: int(2.718281828459045**(rng.random()*6.9087))
    if k==0:
        L=2*rng.randrange(1,21); b=[1,2]*(L//2); m=[(0 if i%2==0 else (1 if (i//2)%2 else -1)) for i in range(L)]; sg=-1 if (L//2)%2 else 1
        for _ in range(rng.randrange(1,4)): i=rng.randrange(L); b[i]=rng.choice([1,2,3,4,lt()])
    elif k==1:
        b=list(R7[(r//3)%len(R7)])[:40]; L=len(b); m=[rng.choice([-1,0,1]) for _ in range(L)]; sg=rng.choice([1,-1])
    else:
        L=rng.randrange(1,41); b=[lt() for _ in range(L)]; m=[rng.choice([-1,0,0,1]) for _ in range(L)]; sg=rng.choice([1,-1])
    return b,m,sg,["perturbed(1,2)","R7-word","random"][k]
def main():
    out,NE=sys.argv[1],int(sys.argv[2]); RES=[int(x) for x in sys.argv[3].split(",")]; PS=sys.argv[4]   # restarts for modes 0..4; PS=0: log-uniform letters (spec)
    assert NE>=10**5 and RES[0]>=50
    exe=os.path.join(os.environ.get("R8_BUILD","/tmp"),"rd_"+hashlib.sha256(src).hexdigest()[:12])
    if not os.path.exists(exe): subprocess.check_call(["gcc","-O2","-o",exe,here+"/rd.c","-lm"])
    # calibration of float evaluator and exact routine against known exact values
    for b,m,sg,e in (([2,1],[1,0],-1,F(1,3)),([1,2,1,2,1,3],[0,1,0,-1,0,1],-1,F(3120,8303)),([1,3],[0,1],-1,F(3,7))):
        assert exact(b,m,sg)[0]==e
        o=subprocess.run([exe,"1","1","0"],input="%d %d %s %s"%(len(b),sg," ".join(map(str,b))," ".join(map(str,m))),text=True,capture_output=True).stdout
        assert abs(float(o.split()[1])**2-float(e))<1e-11
    parts=out+".parts"; os.makedirs(parts,exist_ok=True); tag=hashlib.sha256(src+b"%d"%NE+PS.encode()).hexdigest()[:8]; jobs=[]
    for mode,n in enumerate(RES):
        for r in range(n):
            rng=random.Random(SEED*1000+mode*10000+r); jobs.append((mode,r,SEED+mode*10000+r)+starts(mode,r,rng))
    def run(j):
        mode,r,seed,b,m,sg,kind=j; f="%s/%s_%d_%03d.txt"%(parts,tag,mode,r)
        if not os.path.exists(f):
            o=subprocess.run([exe,str(seed),str(NE),str(mode),PS],input="%d %d %s %s"%(len(b),sg," ".join(map(str,b))," ".join(map(str,m))),text=True,capture_output=True)
            assert o.returncode==0 and o.stdout.endswith("END\n"),(j,o)
            open(f+".tmp","w").write(o.stdout); os.rename(f+".tmp",f)
        a=open(f).read().split("\n")[0].split(" | "); h=a[0].split(); L,s=map(int,a[1].split()); bb=list(map(int,a[2].replace("|","").split())); mm=list(map(int,a[3].split()))
        assert len(bb)==len(mm)==L and int(h[2])>=NE
        if float(h[1])>=9: return (F(81),mode,r,kind,bb,mm,s,int(h[2]),int(h[3]),None)
        K2,D,_,_,L2=exact(bb,mm,s); assert abs(float(K2)**.5-float(h[1]))<1e-6
        return (K2,mode,r,kind,bb,mm,s,int(h[2]),int(h[3]),L2)
    t=time.time()
    with ThreadPoolExecutor(int(os.environ.get("R8_JOBS","11"))) as ex: R=list(ex.map(run,jobs))
    names=["unrestricted","not a power of (1,2)","defect at a letter>=3","contains a letter>=10","two adjacent defects"]
    with open(out,"w") as g:
        g.write("rd.c sha256 %s seed %d evals/restart>=%d restarts %s P(letter drawn from 1..4)=%s (otherwise log-uniform 1..1000) wall %.0fs\n"%(hashlib.sha256(src).hexdigest()[:16],SEED,NE,RES,PS,time.time()-t))
        g.write("total actual evaluations %d ; evaluations with float K<1/3-1e-7 (would signal a bug in U0/U1 or the code): %d\n"%(sum(x[7] for x in R),sum(x[8] for x in R)))
        for mode in range(len(RES)):
            S=sorted((x for x in R if x[1]==mode),key=lambda x:x[0])
            if not S: continue
            ok=[x for x in S if x[0]<80]
            g.write("\nmode %d (%s): restarts %d (with a feasible state: %d); exact K^2<1/3: %d, =1/3: %d, kinds %s\n"%(mode,names[mode],len(S),len(ok),sum(x[0]<F(1,3) for x in S),sum(x[0]==F(1,3) for x in S),
                    {k:sum(x[3]==k for x in S) for k in ("perturbed(1,2)","R7-word","random")}))
            for x in ok[:4]: g.write("  K~%.9f K^2=%s start=%s L=%d sg=%d b=%s m=%s\n"%(float(x[0])**.5,x[0] if len(str(x[0]))<60 else "(exact, %d digits)"%len(str(x[0].denominator)),x[3],len(x[4]),x[6],x[4],x[5]))
            for k in ("perturbed(1,2)","R7-word","random"):
                T=[x for x in ok if x[3]==k]
                if T: g.write("    from %-14s best %.9f  median %.9f\n"%(k,float(T[0][0])**.5,float(T[len(T)//2][0])**.5))
        bad=[x for x in R if x[0]<F(1,3)]
        for x in bad: g.write("REFUTATION-CANDIDATE %r\n"%(x,))
        g.write("\nRD-COMPLETE: exact certificates with K^2<1/3: %d\n"%len(bad))
    print(open(out).read())
if __name__=="__main__": main()
