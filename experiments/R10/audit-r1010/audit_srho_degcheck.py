# Why is deg_z F = 2N-1 although the construction contains the monomial z^{2N}? (run1 anomaly)
import io,contextlib,re
src=open('audit_srho_explicit_run1.py').read().split("A,B,q,F,M=run(")[0]
exec(src)
for (a,b,N,K) in [(6,1,16,30),(41,7,24,60)]:
    q0,Af,Bf=choose(a,b,N,K)
    A=[int(nint(x)) for x in Af];B=[int(nint(x)) for x in Bf];q=int(nint(q0))
    last=max(k for k in range(K+1) if A[k] or B[k])
    print("rho",a,b,"N",N,"last nonzero k",last)
    for k in range(max(0,last-3),last+3):
        print("  k",k,"a_k",mp.nstr(Af[k],8),"b_k",mp.nstr(Bf[k],8),"->",A[k],B[k])
    F=poly(a,b,N,K,A,B,q)
    print("  coeff of z^{2N}x^0y^0 in F:",F.get((2*N,0,0),0),
          "; contribution of p~-part:",(-1)**(N+last)*B[last] if N+last+2==2*N else None,"(+1 from z^{2N})")
    print("  max total degree in (z,x) :",max(i+j for i,j,_ in F), " all total degree-2N terms:",{k:v for k,v in F.items() if k[0]+k[1]==2*N and k[0]>=2*N-2})
