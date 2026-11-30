# R10-A: genuine vanishing relations built by exact linear algebra
# RUN 3. Run 2 is kept as audit_r10a_run2.py/.out. Its diagnosis (item 1 below) was NOT confirmed: both b=101 controls were
# still MISSED. Run 3 measures 101-adic valuations of Q_j in the solved relations, and moves the b-power controls to exact
# relations with freely chosen Q (S=1, P=0, G:=-Q e^(beta z) as a formal series). For Y the control needs d=M-1:
# q_k z0^k=sum_j Q_j z0^j/(k-j)! only needs b^d at primes not dividing D, and the proof claims sufficiency of b^L, not minimality.
# The two run-2 controls are reported below as 'measured', not counted as controls.
# --- header of run 2 (its diagnosis was refuted) ---
# RUN 2. Run 1 is kept unchanged as audit_r10a_run1.py/.out. Changes and reasons:
#  1. Run 1 MISSED the control on the power of b. All its b were 1,2,3,6, and D_(M-1) is divisible by powers of 2 and 3,
#     which can hide a missing factor b. Run 2 tests that diagnosis, adds z0=3/101 (101 does not divide D_(M-1)),
#     and controls both X (power d-1) and Y (power M-2).
#  2. The step-7 test in run 1 only required 'no certified violation'; run 2 requires a certified inequality.
from fractions import Fraction as Fr
from math import factorial, lcm
from mpmath import iv
iv.dps = 60
fails = []; neg = []
def chk(name, ok):
    print(("PASS " if ok else "FAIL ") + name)
    if not ok: fails.append(name)
def control(name, d):
    print(("DETECTED " if d else "MISSED ") + "negative control: " + name)
    if not d: neg.append(name)
n = 200; e_lo = sum(Fr(1, factorial(i)) for i in range(n+1)); e_hi = e_lo + Fr(1, factorial(n)*n)
def nullvec(rows, ncol):
    rows = [r[:] for r in rows]; piv = []; r = 0
    for c in range(ncol):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]; iv0 = rows[r][c]; rows[r] = [x/iv0 for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]; rows[i] = [x-f*y for x, y in zip(rows[i], rows[r])]
        piv.append(c); r += 1
        if r == len(rows): break
    out = []
    for fc in [c for c in range(ncol) if c not in piv]:
        v = [Fr(0)]*ncol; v[fc] = Fr(1)
        for i, c in enumerate(piv): v[c] = -rows[i][fc]
        out.append(v)
    return out
LEN = 60
Glog = [Fr(0)]+[Fr(1, k) for k in range(1, LEN)]
Gatan = [Fr((-1)**((k-1)//2), k) if k % 2 else Fr(0) for k in range(LEN)]
Gbin = [Fr(1)]
for k in range(1, LEN): Gbin.append(Gbin[-1]*Fr(2*k-1, 2*k))   # (1-z)^(-1/2)
def D(Gs, m): return lcm(*[G[k].denominator for G in Gs for k in range(m+1)])
def relation(a, b, Gs, p, d, s):
    z0 = Fr(a, b); beta = 1/z0
    ex = [beta**k/factorial(k) for k in range(LEN)]
    unk = (p+1)+(d+1)+len(Gs)*(s+1); M = unk-1
    cols = []
    for i in range(p+1): cols.append([Fr(int(k == i)) for k in range(M)])
    for i in range(d+1): cols.append([ex[k-i] if k >= i else Fr(0) for k in range(M)])
    for G in Gs:
        for i in range(s+1): cols.append([G[k-i] if k >= i else Fr(0) for k in range(M)])
    rows = [[c[k] for c in cols] for k in range(M)]
    for v in nullvec(rows, unk):
        den = lcm(*[x.denominator for x in v]); v = [int(x*den) for x in v]
        Qp = v[p+1:p+1+d+1]
        while Qp and Qp[-1] == 0: Qp.pop()
        if Qp:
            S = [v[p+d+2+i*(s+1):p+d+2+(i+1)*(s+1)] for i in range(len(Gs))]
            return v[:p+1], Qp, S, M
    return None
def test(a, b, Gs, p, d, s, label):
    rel = relation(a, b, Gs, p, d, s)
    if rel is None: print("SKIP (no Q!=0)", label); return None
    P, Q, S, M = rel; z0 = Fr(a, b); beta = 1/z0; dd = len(Q)-1
    q = [sum(Q[j]*beta**(k-j)/factorial(k-j) for j in range(min(dd, k)+1)) for k in range(M+1)]
    rest = [(P[k] if k < len(P) else 0) + sum(S[i][j]*Gs[i][k-j] for i in range(len(Gs)) for j in range(min(k, len(S[i])-1)+1)) for k in range(M)]
    ok = all(q[k]+rest[k] == 0 for k in range(M)) and M > dd
    Dm = D(Gs, M-1); L = max(dd, M-1)
    ok &= all((Dm*q[k]).denominator == 1 for k in range(M))
    X = Dm*b**L*sum(Q[j]*z0**j for j in range(dd+1)); Y = -Dm*b**L*sum(q[k]*z0**k for k in range(M))
    ok &= X.denominator == 1 and Y.denominator == 1
    nq = max(map(abs, Q)); Ee = Dm*b**L*nq*(dd+1)*max(Fr(1), abs(z0))**dd
    ends = sorted([X*e_lo+Y, X*e_hi+Y]); up = max(abs(ends[0]), abs(ends[1])); lo = Fr(0) if ends[0] <= 0 <= ends[1] else min(map(abs, ends))
    ok &= abs(X) <= Ee and up <= e_lo*Ee/factorial(M-dd)
    # tail identity (3.1): compare with partial sums + explicit remainder sum_j |Q_j z0^j| * e/(T-j)!
    Tt = M+40; part = Dm*b**L*sum(Q[j]*z0**j/factorial(k-j) for k in range(M, Tt) for j in range(dd+1) if k >= j)
    rem = Dm*b**L*sum(abs(Q[j]*z0**j) for j in range(dd+1))*3/factorial(Tt-dd)
    ok &= ends[0]-rem <= part <= ends[1]+rem
    r101 = None
    if X != 0: r101 = bool(Fr(factorial(M-dd)) <= e_lo*152*Ee**3); ok &= r101 and lo > 0
    chk(f"{label}: d={dd} M={M} X!=0:{X!=0} step1-4 (exact/rigorous), (R10.1) eps=1: {r101}", ok)
    return dict(a=a, q=q, D=Dm, M=M, Q=Q, dd=dd, z0=z0, b=b, L=L)
res = []
for (a, b) in ((1, 1), (-2, 3), (5, 2), (4, 6), (3, 101)):
    for Gs, nm in (([Glog], "log"), ([Gatan, Gbin], "atan,binom"), ([Glog, Gatan, Gbin], "3 functions")):
        for p, d, s in ((4, 0, 4), (3, 3, 3), (0, 5, 4)):
            r = test(a, b, Gs, p, d, s, f"z0={a}/{b} {nm} (p,d,s)=({p},{d},{s})")
            if r: res.append(r)
print("relations tested:", len(res))
control("D_(M-1) replaced by 1", any(any(x.denominator != 1 for x in r['q'][:r['M']]) for r in res))
control("coefficient q_M cleared by D_(M-1) (one index too far)", any((r['D']*r['q'][r['M']]).denominator != 1 for r in res))
def Xp(r, p, D): return D*Fr(r['b'])**p*sum(r['Q'][j]*r['z0']**j for j in range(r['dd']+1))
def Yp(r, p, D): return D*Fr(r['b'])**p*sum(r['q'][k]*r['z0']**k for k in range(r['M']))
small = [r for r in res if r['b'] in (2, 3, 6) and r['dd'] >= 1]; big = [r for r in res if r['b'] == 101]
print("diagnosis, b in {2,3,6}, d>=1: cases", len(small),
      "; b^(d-1) nonintegral with D:", sum(Xp(r, r['dd']-1, r['D']).denominator != 1 for r in small),
      "; nonintegral without D:", sum(Xp(r, r['dd']-1, 1).denominator != 1 for r in small))
chk("101 does not divide D_(M-1) in the b=101 relations", len(big) > 0 and all(r['D'] % 101 for r in big))
def v101(x):
    x = Fr(x); n = 0
    if x == 0: return None
    while x.numerator % 101 == 0: x /= 101; n += 1
    while x.denominator % 101 == 0: x *= 101; n -= 1
    return n
print("measured: run-2 control on X nonintegral in", sum(r['dd'] >= 1 and Xp(r, r['dd']-1, r['D']).denominator != 1 for r in big), "cases; on Y in", sum(Yp(r, r['M']-2, r['D']).denominator != 1 for r in big), "cases")
for r in big: print("measured: d", r['dd'], "v_101(Q_j) =", [v101(x) for x in r['Q']], " v_101(Q(z0)) =", v101(sum(x*r['z0']**k for k, x in enumerate(r['Q']))))
chk("measured valuations explain the missed X control: v_101(Q_j)>=j for every nonzero Q_j in all b=101 relations", all(v101(x) is None or v101(x) >= k for r in big for k, x in enumerate(r['Q'])))
def synth(Q, M, a=3, b=101):
    z0 = Fr(a, b); be = 1/z0; d = len(Q)-1; assert M > d
    q = [sum(Q[j]*be**(k-j)/factorial(k-j) for j in range(min(d, k)+1)) for k in range(M)]
    G_ = [-x for x in q]; Dm = lcm(*[x.denominator for x in G_]); L = max(d, M-1)   # P=0, S=1
    X = lambda p: Dm*Fr(b)**p*sum(Q[j]*z0**j for j in range(d+1)); Y = lambda p: -Dm*Fr(b)**p*sum(q[k]*z0**k for k in range(M))
    return d, Dm, L, X, Y
good = True; cx = cy = 0; tot = 0
for d in range(1, 8):
    for M in (d+1, d+2, d+9):
        dd, Dm, L, X, Y = synth([1]*(d+1), M); tot += 1
        good &= Dm % 101 != 0 and X(L).denominator == 1 and Y(L).denominator == 1
        cx += X(d-1).denominator != 1
        if M == d+1: cy += Y(M-2).denominator != 1
chk(f"X,Y integral with b^L in {tot} exact relations with free Q, z0=3/101, 101 not dividing D", good)
print("control counts: X with b^(d-1) nonintegral:", cx, "of", tot, "; Y with b^(M-2), d=M-1, nonintegral:", cy, "of 7")
control("free-Q relations: X with b^(d-1)", cx == tot)
control("free-Q relations, d=M-1: Y with b^(M-2)=b^(L-1)", cy == 7)
# boundary: X=0 really occurs?  Q(z0)=0 example: Q=(z-1), z0=1, r=1, G = the series -(z-1)e^z: S=1, P=0 (M arbitrary)
G = [-( (Fr(1, factorial(k-1)) if k else 0) - Fr(1, factorial(k))) for k in range(LEN)]
M = 30; chk("X=0 branch is attained: (z-1)e^z+G=0, z0=1, M=30", all((Fr(1, factorial(k-1)) if k else 0)-Fr(1, factorial(k))+G[k] == 0 for k in range(M)))
# (b) step 6: log m! >= cN/2, m=ceil(cN/log N), any c>=e
def viol(cs, Ns):
    bad = []
    for c in cs:
        ci = iv.e if c == 'e' else iv.mpf(c)
        for N in Ns:
            x = ci*N/iv.log(N); m = int(x.b)+1 if int(x.a) != int(x.b) else int(x.a)+1
            lf = iv.log(iv.mpf(factorial(m)))
            if not (lf.a >= (ci*N/2).b): bad.append((c, N))
    return bad
Ns = list(range(2, 400))+[500, 1000, 2000, 5000]
b1 = viol(['e', 5, 20], Ns)
chk("step 6 log m!>=cN/2 for c in {e,5,20} and the listed N (iv)", b1 == [])
control("step 6 with c=1 (<e)", len(viol([1], Ns)) > 0)
ok = all((iv.log(iv.log(N))).b <= (iv.log(N)/iv.e).a and (iv.log(N)).b <= (iv.mpf(N)/iv.e).a for N in Ns if N != 3) 
chk("loglogN<=logN/e, logN<=N/e on listed N (iv; N=3 checked separately)", ok and iv.log(3).b <= (iv.mpf(3)/iv.e).a and iv.log(iv.log(3)).b <= (iv.log(3)/iv.e).a)
chk("step 6: 1-1/e >= 1/2 (iv)", (1-1/iv.e).a >= 0.5)
# step 7-8 symbolic coefficient check on random parameters (iv)
import random
random.seed(7); ok = okc = True
for _ in range(2000):
    Kk = iv.mpf(random.randint(1, 5)); lG = iv.log(iv.mpf(random.randint(11, 60))/10); b = random.randint(1, 9); a = random.choice([-1, 1])*random.randint(1, 9)
    N = random.randint(2, 500); lz = iv.log(iv.mpf(max(abs(a), b))/b)
    M = random.randint(1, int(Kk.a)*N); d = random.randint(0, M-1)
    Au = (Kk+1)*lG + Kk*iv.log(b) + Kk + Kk*lz
    logE = M*lG + (M-1)*iv.log(b) + N*lG + iv.log(d+1) + d*lz
    ok &= bool(logE.b <= (Au*N).a)
    c = 2*(2+iv.log(152)+3*Au)
    ok &= bool((1+iv.log(152)+3*Au*N).b < (c*N/2).a)
    okc &= bool((1+iv.log(152)+3*Au*N).b < ((3*Au)*N).a)
chk("steps 7-8: worst-case log E<=A N and final strict inequality, 2000 random parameter sets (iv)", ok)
control("step 8 constant without 2+log152", not okc)
print("SUMMARY fails:", fails, " missed controls:", neg)
