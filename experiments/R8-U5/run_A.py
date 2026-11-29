#!/usr/bin/env python3
"""Driver for algA.c.  usage: run_A.py N|F OUT [--sample k]   (resumable: finished chunks kept in OUT.parts/)"""
import sys,os,subprocess,hashlib,time,random
from concurrent.futures import ThreadPoolExecutor
from words import all_words
mode,out=sys.argv[1],sys.argv[2]
here=os.path.dirname(os.path.abspath(__file__))
exe=os.path.join(os.environ.get("R8_BUILD","/tmp"),"algA_"+hashlib.sha256(open(here+"/algA.c","rb").read()).hexdigest()[:12])
if not os.path.exists(exe): subprocess.check_call(["gcc","-O2","-o",exe,here+"/algA.c"])
W=all_words()
if "--sample" in sys.argv:
    k=int(sys.argv[sys.argv.index("--sample")+1]); rng=random.Random(20261129)
    by={}
    for w in W: by.setdefault(len(w),[]).append(w)
    for p in sorted(by):
        s=rng.sample(by[p],min(k,len(by[p]))); t=time.time()
        subprocess.run([exe,mode],input="".join("%d %s\n"%(len(w)," ".join(map(str,w))) for w in s),text=True,stdout=subprocess.DEVNULL)
        dt=time.time()-t; print("p=%2d words=%6d sample=%4d %.3fs  -> layer %.1f core-s"%(p,len(by[p]),len(s),dt,dt/len(s)*len(by[p])),flush=True)
    sys.exit()
parts=out+".parts"; os.makedirs(parts,exist_ok=True)
random.Random(1).shuffle(W); ch=[W[i:i+100] for i in range(0,len(W),100)]
def run(i):
    f="%s/%05d.txt"%(parts,i)
    if os.path.exists(f): return
    r=subprocess.run([exe,mode],input="".join("%d %s\n"%(len(w)," ".join(map(str,w))) for w in ch[i]),text=True,capture_output=True)
    assert r.returncode==0 and r.stdout.endswith("DONE\n"),(i,r.stdout[-200:],r.stderr)
    open(f+".tmp","w").write(r.stdout); os.rename(f+".tmp",f)
t=time.time()
with ThreadPoolExecutor(int(os.environ.get("R8_JOBS","11"))) as ex: list(ex.map(run,range(len(ch))))
with open(out,"w") as g:
    for i in range(len(ch)):
        for l in open("%s/%05d.txt"%(parts,i)):
            if l!="DONE\n": g.write(l)
    g.write("ALGA-%s-COMPLETE words=%d chunks=%d wall=%.0fs\n"%(mode,len(W),len(ch),time.time()-t))
print(open(out).read()[-120:])
