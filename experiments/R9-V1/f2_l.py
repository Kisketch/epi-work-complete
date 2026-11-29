"""L side of F2. Uses only xi, theta and traces. No p_n, q_n; imports nothing from the K side.

Derivation. xi in Q(sqrt3), xib its conjugate, t_k=Tr(xi theta^k)=xi theta^k + xib thetabar^k.
0<thetabar<1, so |xi theta^k - t_k| = |xib| thetabar^k -> 0; ||.|| is 1-Lipschitz, hence
L(xi)=limsup ||t_k||. theta is a root of X^2-4X+1, so t_{k+2}=4t_{k+1}-t_k.
For beta=(u+v sqrt3)/N and xi=theta beta/(2 sqrt3):  t_0=(u+2v)/N, t_1=(4u+7v)/N,
so N is a common denominator for every t_k (induction). (t_k,t_{k+1}) mod 1 lies in a finite
set, and its step matrix has determinant 1, so the sequence is purely periodic. A periodic
sequence takes its maximum infinitely often, so limsup = max over one period.
t_0 and t_1 are computed from the definition and the closed forms above are asserted."""
from fractions import Fraction as Fr
def mul(a,b): return (a[0]*b[0]+3*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
THETA=(Fr(2),Fr(1))
INV2R3=(Fr(0),Fr(1,6))                # 1/(2 sqrt3)=sqrt3/6
FACTOR={"ok":mul(THETA,INV2R3),"C1":mul((Fr(2),Fr(0)),mul(THETA,INV2R3)),"C2":INV2R3}
assert mul(INV2R3,(Fr(0),Fr(2)))==(1,0)
def L_value(u,v,N,mode="ok",direct=4):
    xi=mul(FACTOR[mode],(Fr(u,N),Fr(v,N)))
    z=xi; tr=[]
    for k in range(direct):           # direct traces, from the definition
        tr.append(2*z[0]); z=mul(z,THETA)
    for k in range(direct-2): assert tr[k+2]==4*tr[k+1]-tr[k]
    if mode=="ok": assert tr[0]==Fr(u+2*v,N) and tr[1]==Fr(4*u+7*v,N)
    A=tr[0]*N; B=tr[1]*N
    assert A.denominator==1 and B.denominator==1      # N is a common denominator
    a0=int(A)%N; b0=int(B)%N
    a,b=a0,b0; m=0; per=0
    while True:
        r=min(a,N-a)
        if r>m: m=r
        a,b=b,(4*b-a)%N; per+=1
        if (a,b)==(a0,b0): break
        assert per<=N*N
    return m,per                      # L = m/N
