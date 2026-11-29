# Material 5 (R10-H). Category 4 only.
from fractions import Fraction as Fr
from math import factorial, lcm, log
KM = 90
def mul(p, s): return [sum(p[i]*s[k-i] for i in range(min(len(p)-1, k)+1)) for k in range(len(s))]
def Dseq(s):
    r = []; x = 1
    for v in s: x = lcm(x, Fr(v).denominator); r.append(x)
    return r
def Psi(Q, beta, k):
    t = Fr(0); ff = 1
    for j, qj in enumerate(Q):
        t += qj*beta**(-j)*ff; ff *= (k-j)
    return t
tot = okc = okd = okD = okp = 0; negpsi = negdiv = 0; zeros = []
negden = 0; ratios = []
glog = [Fr(0)]+[Fr(1, k) for k in range(1, KM+1)]
for beta in (Fr(1), Fr(2, 3), Fr(-5, 2), Fr(6)):
    e = [beta**k/factorial(k) for k in range(KM+1)]
    # F = U e^{beta z} + S1*G1 + S2*G2, VF = Q e^{beta z} + Gt; cases given by (V, Q, V*S1, V*S2)
    for V, Q, W1, W2 in (
            ([0, 1], [1], [-1], [0]),            # U=1/z, S1=-1/z, G1=1/(1-z): pole at 0 cancels
            ([4], [1, -1], [0], [4]),            # U=(1-z)/4, S2=1, G2=-log(1-z)
            ([0, 6], [6, 0, 5], [-6], [0, 7])):  # U=(6+5z^2)/(6z), S1=-1/z, S2=7/6
        g1 = [Fr(1)]*(KM+1)
        Gt = [x+y for x, y in zip(mul(W1, g1), mul(W2, glog))]
        Qe = mul(Q, e)
        VF = [x+y for x, y in zip(Qe, Gt)]
        s0 = next(i for i, v in enumerate(V) if v)
        assert all(v == 0 for v in VF[:s0])      # F is a power series
        n = len(VF)-s0; F = [Fr(v, V[s0]) for v in VF[s0:]]   # these V are monomials
        assert mul(V, F+[Fr(0)]*s0)[:n] == VF[:n]
        DF, DVF, DG, DGs = Dseq(F), Dseq(VF), Dseq(Gt), Dseq([x for x in glog])
        for k in range(n):
            tot += 1
            ps = Psi(Q, beta, k); coef = beta**k*ps/factorial(k)
            okc += coef == Qe[k]
            negpsi += beta**k*Psi(Q, 1/beta, k)/factorial(k) != Qe[k]
            okD += DF[k] % DVF[k] == 0 and DGs[k] % DG[k] == 0
            negdiv += DVF[k] % DF[k] != 0
            if ps == 0: zeros.append((str(beta), tuple(Q), k)); okd += 1; okp += 1; continue
            den = Qe[k].denominator
            okd += den >= Fr(factorial(k))/(abs(beta)**k*abs(ps))
            okp += (DVF[k]*DG[k]) % den == 0
            negden += DG[k] % den != 0
        k = n-1; ratios.append(round((k*log(k)-log(DF[k]))/k, 3))
print("cases:", tot, "| coefficient = beta^k Psi(k)/k!:", okc, "| denominator lower bound:", okd)
print("D_k(VF)|D_k(F) and D_k(Gt)|lcm:", okD, "| denominator | D_k(VF)D_k(Gt):", okp)
print("Psi(k)=0 at:", zeros)
print("NEG beta^{+j} in Psi detected:", negpsi, "| NEG D_k(F)|D_k(VF) fails:", negdiv,
      "| NEG denominator | D_k(Gt) alone fails:", negden)
print("(k log k - log D_k(F))/k at last k, 12 examples:", ratios)
Dg = Dseq(glog); print("NEG U=0 (F=-log(1-z)): same quantity at k=%d:" % KM, round((KM*log(KM)-log(Dg[KM]))/KM, 3),
      "; k=10:", round((10*log(10)-log(Dg[10]))/10, 3))
