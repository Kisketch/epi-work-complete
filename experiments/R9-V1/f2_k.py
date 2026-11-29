"""K side of F2. Integers only; uses the recurrence of p_n,q_n. Imports nothing from the L side.

Derivation. Put eps_n = q_n*sqrt3 - p_n, so eps_n -> 0. For beta=(u+v*sqrt3)/N,
  q_n*beta = (u*q_n + v*p_n)/N + v*eps_n/N,
and ||.|| is 1-Lipschitz, so ||q_n beta|| = ||(u q_n+v p_n)/N|| + o(1).
Periodicity: for n>=0 the step n->n+1 uses a_{n+1}, which depends only on n mod 2
(1 if n+1 is odd, 2 if n+1 is even; checked from the CF algorithm in g0 for n<=400, and
for all n because sqrt3 has complete quotients x_1=(1+sqrt3)/2, x_2=1+sqrt3, x_3=x_1).
The step is invertible mod N (determinant -1), so the state
(n mod 2, q_{n-1},q_n,p_{n-1},p_n mod N) returns to its initial value: pure periodicity.
Weights: p_{2k+1}+q_{2k+1}sqrt3=theta^(k+1) and p_{2k}+q_{2k}sqrt3=(1+sqrt3)theta^k
(same recurrence x_{k+1}=4x_k-x_{k-1}, same two initial values) give
  delta_{2k+1}=(1-thetabar^(2k+2))/(2sqrt3), delta_{2k}=(1+thetabar^(2k+1))/sqrt3,
so 1/delta_n -> 2sqrt3 (n odd), sqrt3 (n even). A periodic sequence times a convergent
positive weight has limsup = limit weight * maximum over one period, for each parity."""
from fractions import Fraction as Fr
WEIGHT2={1:12,0:3}                    # squared limit of 1/delta_n, indexed by n mod 2
def states(N):
    s0=(0,0%N,1%N,1%N,1%N)            # n=0: q_-1=0,q_0=1,p_-1=1,p_0=1
    s=s0; out=[]
    while True:
        out.append((s[0],s[2],s[4]))  # parity, q_n, p_n mod N
        a=1 if s[0]==0 else 2         # a_{n+1}
        s=(1-s[0],s[2],(a*s[2]+s[1])%N,s[4],(a*s[4]+s[3])%N)
        if s==s0: break
        assert len(out)<=10**6
    assert len(out)%2==0
    return out
def maxres(u,v,N,st=None):
    """(max over odd n, max over even n) of ||(u q_n+v p_n)/N||, times N."""
    m={0:0,1:0}
    for par,q,p in (st or states(N)):
        r=(u*q+v*p)%N; r=min(r,N-r)
        if r>m[par]: m[par]=r
    return m[1],m[0]
def k_squares(mo,me,N,weight2=None):
    W=weight2 or WEIGHT2
    o=Fr(W[1]*mo*mo,N*N); e=Fr(W[0]*me*me,N*N)
    return max(o,e),o,e               # K^2, odd limsup^2, even limsup^2
