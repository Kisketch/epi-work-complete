import sys,json,time
assert json.load(open("g0_status.json"))["g0"]=="PASS"
from f3 import *
Nmax=int(sys.argv[1]); t=time.time(); rc=0
def run(label,pairs):
    n=0; mis={}; pos={}; inv=0
    for b,x in pairs:
        n+=1; r,B,X=check(b,x)
        for z in r: mis[z]=mis.get(z,0)+1
        for z in B: pos["beta"+z]=pos.get("beta"+z,0)+1
        for z in X: pos["xi"+z]=pos.get("xi"+z,0)+1
        if not(b*PHI==x and Q3(0,2)*x/TH==b): inv+=1
    print(f"{label}: samples={n} mismatches={mis} non-inverse={inv} positives={dict(sorted(pos.items()))}",flush=True)
    return pos,(not mis and not inv)
P=[run("forward",((b,b*PHI) for b in grid(Nmax))),run("reverse",((Q3(0,2)*x/TH,x) for x in grid(Nmax))),run("boundary",((b,b*PHI) for b in boundary()))]
keys=["beta0","beta+","beta-","xi0","xi+","xi-"]
print("every set has a positive sample (forward and reverse):",all(p.get(k,0)>0 for p,_ in P[:2] for k in keys))
print("boundary sets:",{str(b):sorted(check(b,b*PHI)[1]) for b in boundary() if check(b,b*PHI)[1]})
# (f): two cosets of a subgroup are equal or disjoint, so one representative decides each pair.
x1=Q3(Fr(1,12),Fr(1,12))
print("(f) beta0 in Lambda:","0" in beta_sets(B0),"; 2beta0 in Lambda:","0" in beta_sets(B0*2),"; xi1 in Xi0:","0" in xi_sets(x1),"; 2xi1 in Xi0:","0" in xi_sets(x1*2))
print("phi(beta0) =",B0*PHI,"; (1+r3)/12 =",x1)
print("all clean:",all(ok for _,ok in P)); print(f"seconds={time.time()-t:.2f}"); print("=== DONE run_f3 ===")
