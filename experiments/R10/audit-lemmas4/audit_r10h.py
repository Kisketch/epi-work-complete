# R10-H: full chain on examples with poles, exact; final bound by iv
# RUN 2. Run 1 is kept as audit_r10h_run1.py/.out. Run 1 MISSED the control 'without Delta_k': in its examples nu_k divides
# D_k(F) anyway. Run 2 adds F=e^z-z^5/120 (r=1, G=z^5/120, S=-1), where G cancels a denominator at index 5.
# The label of the U=0 control was also corrected (it tests C'=2, not 5); its computation is unchanged.
from fractions import Fraction as Fr
from math import factorial, lcm, gcd
from mpmath import iv
iv.dps = 50
fails = []; neg = []
def chk(name, ok):
    print(("PASS " if ok else "FAIL ") + name)
    if not ok: fails.append(name)
def control(name, d):
    print(("DETECTED " if d else "MISSED ") + "negative control: " + name)
    if not d: neg.append(name)
KM = 160; PAD = 6; LEN = KM+PAD+2
def pmul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def trim(a):
    a = a[:]
    while a and a[-1] == 0: a.pop()
    return a
def laurent(num, den):  # (valuation, coefficients)
    vn = next(i for i, x in enumerate(num) if x); vd = next(i for i, x in enumerate(den) if x)
    n, d = num[vn:], den[vd:]; out = []
    for k in range(LEN):
        t = Fr(n[k] if k < len(n) else 0)-sum(d[j]*out[k-j] for j in range(1, min(k, len(d)-1)+1)); out.append(t/d[0])
    return vn-vd, out
def mulser(L, G):
    v, a = L
    return v, [sum(a[i]*G[k-i] for i in range(k+1)) for k in range(LEN)]
def pdiv(a, b):  # exact division of integer polynomials over Q
    a = [Fr(x) for x in a]; q = [Fr(0)]*max(1, len(a)-len(b)+1)
    for i in range(len(a)-len(b), -1, -1):
        q[i] = a[i+len(b)-1]/b[-1]
        for j, y in enumerate(b): a[i+j] -= q[i]*y
    assert all(x == 0 for x in a); return q
LC = [1]
for k in range(1, LEN): LC.append(lcm(LC[-1], k))
lg = [Fr(0)]+[Fr(1, k) for k in range(1, LEN)]
G_a = [Fr(1)]+lg[1:]                                   # 1-log(1-z)
G_b = [Fr(1, 2)**k/(2*k+1) for k in range(LEN)]
def Dlist(f):
    o = []; d = 1
    for k in range(KM+1): d = lcm(d, f[k].denominator); o.append(d)
    return o
def run(name, beta, U, Ss, Gs):
    E = [beta**k/factorial(k) for k in range(LEN)]
    parts = [mulser(laurent(*U), E)]+[mulser(laurent(*S), G) for S, G in zip(Ss, Gs)]
    tot = {}
    for v, a in parts:
        for k, x in enumerate(a): tot[v+k] = tot.get(v+k, Fr(0))+x
    polar = all(tot[i] == 0 for i in tot if i < 0); has_pole = any(v < 0 for v, _ in parts)
    Fs = [tot.get(k, Fr(0)) for k in range(KM+1)]
    V = [1]
    for _, den in [U]+Ss: V = pmul(V, den)
    Q = trim([int(x) for x in pmul(pdiv(V, trim(U[1])), U[0])])
    Rs = [trim([int(x) for x in pmul(pdiv(V, trim(S[1])), S[0])]) for S in Ss]
    V = trim(V); d = len(Q)-1
    cp = lambda p, f, k: sum(p[j]*f[k-j] for j in range(min(k, len(p)-1)+1))
    VF = [cp(V, Fs, k) for k in range(KM+1)]; GT = [sum((cp(R, G, k) for R, G in zip(Rs, Gs)), Fr(0)) for k in range(KM+1)]
    rho = [cp(Q, E, k) for k in range(KM+1)]
    ff = lambda x, j: 1 if j == 0 else (x-j+1)*ff(x, j-1)
    Psi = [sum(Q[j]*beta**(-j)*ff(k, j) for j in range(d+1)) for k in range(KM+1)]
    DF, DV = Dlist(Fs), Dlist(VF); DG = [Dlist(G) for G in Gs]
    De = []
    for k in range(KM+1):
        p = 1
        for g in DG: p *= g[k]
        De.append(p)
    ok = polar and all(VF[k] == rho[k]+GT[k] and DF[k] % DV[k] == 0 and (De[k]*GT[k]).denominator == 1 and
        rho[k] == beta**k/factorial(k)*Psi[k] for k in range(KM+1))
    roots = [k for k in range(KM+1) if Psi[k] == 0]; k0 = max([1]+[r+1 for r in roots])
    C1 = sum(abs(Q[j])*abs(beta)**(-j) for j in range(d+1))
    ok &= all(abs(Psi[k]) <= C1*k**d for k in range(1, KM+1))
    for k in range(k0, KM+1):
        nu = rho[k].denominator
        ok &= nu >= Fr(factorial(k))/(C1*abs(beta)**k*k**d) and (DV[k]*De[k]) % nu == 0 and nu <= DF[k]*De[k]
    ivf = lambda x: iv.mpf(Fr(x).numerator)/iv.mpf(Fr(x).denominator)
    gam = sum((max((iv.log(iv.mpf(g[m]))/(m+1)).b for m in range(KM+1)) for g in DG), iv.mpf(0))
    C2 = 1+abs(iv.log(ivf(abs(beta))))+abs(iv.log(ivf(C1)))+d+2*gam
    lk0 = iv.log(iv.mpf(k0)) if k0 > 1 else iv.mpf(0); Cp = max(iv.mpf(C2).b, iv.mpf(lk0).b)
    okf = all(iv.log(iv.mpf(DF[k])).a >= (k*iv.log(iv.mpf(k))-Cp*k).b if DF[k] > 1 else (k*iv.log(iv.mpf(k))-Cp*k).b <= 0 for k in range(1, KM+1))
    chk(f"{name}: steps 1-6, k<={KM} (exact); pole={has_pole}, d={d}, roots of Psi in range={roots}, k0={k0}", ok)
    chk(f"{name}: final bound with the computed C' (iv), gamma fitted on k<={KM} only", okf)
    return dict(rho=rho, DF=DF, De=De, Fs=Fs, VF=VF, k0=k0)
A = run("simple pole, r=1", Fr(2, 3), ([1, 1], [0, 1, -2]), [([-1], [0, 1])], [G_a])
B = run("r=0, root of Psi at 3", Fr(1), ([-3, 1], [1]), [], [])
C = run("r=2, beta<0, no pole", Fr(-5, 2), ([1, 0, 2], [3, 1]), [([1, 1], [1, -1]), ([2], [1, 0, 5])], [G_a, G_b])
# double pole: U=1/z^2, S1=-1/z^2 with G1=1+z+... (1-log(1-z) has the same two first coefficients as e^z)
Dd = run("double pole, r=1", Fr(1), ([1], [0, 0, 1]), [([-1], [0, 0, 1])], [G_a])
G_c = [Fr(0)]*LEN; G_c[5] = Fr(1, 120)
Ec = run("cancelling example F=e^z-z^5/120", Fr(1), ([1], [1]), [([-1], [1])], [G_c])
print("run-1 examples where nu_k does not divide D_k(F):", sum(1 for r in (A, C, Dd) for k in range(r['k0'], KM+1) if r['DF'][k] % r['rho'][k].denominator))
print("cancelling example at k=5: nu, D_5(F), Delta_5 =", Ec['rho'][5].denominator, Ec['DF'][5], Ec['De'][5])
control("step 6 without Delta_k: nu_k | D_k(F)", any(r['DF'][k] % r['rho'][k].denominator for r in (A, C, Dd, Ec) for k in range(r['k0'], KM+1)))
control("single-coefficient denominator of F instead of D_k for clearing VF", any((r['Fs'][k].denominator*r['VF'][k]).denominator != 1 for r in (A, C) for k in range(1, 60)))
control("Psi(k)!=0 for every k>=1 (k0=1) in the r=0 example", B['rho'][3] == 0)
# U=0: conclusion must fail (F=log series) -> log D_k stays linear
bad = Dlist([lg[k] for k in range(LEN)])
control("U=0 (F=-log(1-z)): the bound k log k-2k fails at some k<=160", any(iv.log(iv.mpf(bad[k])).b < (k*iv.log(iv.mpf(k))-2*k).a for k in range(2, KM+1)))
# a non-cancelled pole is detected
v, a = laurent([1], [0, 1]); control("uncancelled pole (U=1/z, r=0) is seen as a nonzero polar part", v < 0 and a[0] != 0)
print("SUMMARY fails:", fails, " missed controls:", neg)
