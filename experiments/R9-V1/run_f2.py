import sys,json,time
assert json.load(open("g0_status.json"))["g0"]=="PASS"
from f2 import *
Nmax=int(sys.argv[1]); tag=sys.argv[2]
t=time.time(); raw=[]; cnt={}; mis={"eq":0,"odd":0,"even":0}; first=[]; distinct=set()
Lz=0;Lnz=0;eveneq=0;zero_notlat=0; lat=0; curN=None; st={}; pK=pL=0
for kind,u,v,N in samples(Nmax):
    if N not in st: st[N]=f2_k.states(N)
    if kind=="grid" and N!=curN:
        curN=N
        if N%12==0:
            json.dump(raw,open(f"f2_raw_{tag}.json","w")); print(f"N={N} reached, entries={len(raw)}, seconds={time.time()-t:.1f}",flush=True)
    mo,me=f2_k.maxres(u,v,N,st[N]); m,per=f2_l.L_value(u,v,N)
    ks=f2_k.k_squares(mo,me,N); L=Fr(m,N); r=compare(ks,L)
    for x in r: mis[x]+=1
    if r and len(first)<5: first.append((kind,u,v,N,[str(z) for z in ks],str(L),sorted(r)))
    isl=(u%N==0 and v%N==0)
    cnt[kind]=cnt.get(kind,0)+1; distinct.add((Fr(u,N),Fr(v,N))); lat+=isl
    if L==0: Lz+=1; zero_notlat+=(not isl)
    else: Lnz+=1
    eveneq+=(L!=0 and ks[2]==12*L*L)
    pK=max(pK,len(st[N])); pL=max(pL,per)
    if isl: assert ks==(0,0,0) and L==0
    raw.append([kind,u,v,N,mo,me,m,len(st[N]),per])
json.dump(raw,open(f"f2_raw_{tag}.json","w"))
print("entries by kind:",cnt,"total=",len(raw),"distinct beta=",len(distinct))
print("mismatches:",mis,"first:",first)
print(f"entries with L=0: {Lz} (lattice entries={lat}; L=0 but not in Lambda={zero_notlat}); L!=0: {Lnz}; equality in (b) with L!=0: {eveneq}")
print(f"largest K period={pK}, largest L period={pL}")
print(f"seconds={time.time()-t:.2f}"); print("=== DONE run_f2 ===")
