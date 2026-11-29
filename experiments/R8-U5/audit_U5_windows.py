#!/usr/bin/env python3
"""R8-U5 Step 4 audit (skeptic), part 2: exact (Fraction) window tests with a VARIABLE threshold.
Window = letters a_1..a_L and a tail complete quotient T=alpha_{L+1}>1, so q_n (q_0=1) and
e_n (e_{-1}=1) are exact.  y is ANY real sequence with y_{i+1}=a_{i+1}y_i+y_{i-1}+m_i (m prescribed),
so nothing depends on the (false) hypothesis tau<1/sqrt3.  For a set I of indices the exact
t*(I)=min over the 2 free parameters of max_{i in I}|z_i| is computed with the dual formula on
all triples (Helly in R^2); the minimiser is reconstructed, so every instance is non-vacuous.
General-t versions tested:
  T4  |m_n|<=t S_n                       T5  letter 1, m_n!=0  => t>=3/5
  T6a letter 2, m_n!=0, min(x,v)<=1/2 => t>=7/12
  T6b letter 2, a_n=a_{n+2}=1, m_{n+-1}=0, m_n!=0 => 3t^2>=1
  T6c letter <=2, m_n!=0, ANY m_{n+-1} in -2..2, five-point window => 3t^2>=1
  T7  l<n<r consecutive defects, letters>=3, t<7/3 => G,H<1, G<=t/3, H<=t/3, t>=3/5
  T8  three consecutive defects, arbitrary letters, window [l-2,r+2] => 3t^2>=1
Category 4 (finite computation).
RUN HISTORY: run 1 (audit_U5_windows_run1_failed_control.out) had 1 failure: the negative control
"T7 with 3/5 -> 61/100" was not triggered (smallest sampled t* was 0.610761), i.e. the sampling did
not reach the tight end of step 7.  The threshold was kept; targeted tight windows were added.
Also changed after run 1: T7 perturbations now move (z_l,z_r) directly (run 1 wasted ~55% of them at
t>=7/3) and are counted per branch; the (1,2)-periodic test starts deeper in the word (at shallow
indices v is far from sqrt3-1); the (11) sign-flip control was simplified.
Run 2 (audit_U5_windows_run2_vacuous_perturbations.out) printed ALL PASS, but it must NOT be used for
the T7 perturbations: an auditor bug (constant terms cl[2], cr[2] missing from the targets) put all
17280 perturbed samples at t>=7/3, so they tested nothing.  Run 3 fixes this and fails
if any gap branch has no non-vacuous perturbed sample.
Run 4 (current .out): added the missing negative controls ((1),(2),(4),(5),(7),(8),(12), S_n bounds,
T4, 6.2, T6b perturbed, T6c, 7.4, T8); the "letters 2" control now uses distinct windows."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
import random, sys
rnd = random.Random(8052026)
fails = 0; cnt = Counter(); mn = {}; neg = Counter()
def bad(msg):
    global fails
    fails += 1
    if fails <= 20: print("  FAIL", msg)
def track(k, t):
    cnt[k] += 1
    if k not in mn or t < mn[k]: mn[k] = t

class Win:
    def __init__(s, letters, T):
        s.a = [None] + list(letters); L = s.L = len(letters)
        al = [None]*(L+2); al[L+1] = F(T)
        for n in range(L, 0, -1): al[n] = s.a[n] + 1/al[n+1]
        s.al = al; s.q = {-1: 0, 0: 1}; s.e = {-1: F(1)}
        for n in range(0, L): s.q[n+1] = s.a[n+1]*s.q[n] + s.q[n-1]
        for n in range(0, L+1): s.e[n] = s.e[n-1]/al[n+1]
    def th(s, n): return s.q[n]*s.e[n]

def affine(W, m, lo, hi):
    """z_i as (A,B,C) in the parameters (y_lo, y_{lo+1})."""
    y = {lo: (F(1), F(0), F(0)), lo+1: (F(0), F(1), F(0))}
    for i in range(lo+1, hi):
        y[i+1] = tuple(W.a[i+1]*y[i][k] + y[i-1][k] + (m.get(i, 0) if k == 2 else 0) for k in range(3))
    return y
def solve(W, y, I):
    f = {i: tuple(c/W.th(i) for c in y[i]) for i in I}
    best = None
    for tr in combinations(I, 3):
        A = [f[i] for i in tr]
        lam = [A[1][0]*A[2][1]-A[2][0]*A[1][1], A[2][0]*A[0][1]-A[0][0]*A[2][1], A[0][0]*A[1][1]-A[1][0]*A[0][1]]
        D = sum(l*c[2] for l, c in zip(lam, A)); t = abs(D)/sum(map(abs, lam))
        if best is None or t > best[0]: best = (t, A, lam, D)
    t, A, lam, D = best
    sg = lambda r: (r > 0) - (r < 0)
    tg = [sg(l)*sg(D)*t for l in lam]
    d = A[0][0]*A[1][1]-A[1][0]*A[0][1]
    r0, r1 = tg[0]-A[0][2], tg[1]-A[1][2]
    u, w = (r0*A[1][1]-r1*A[0][1])/d, (A[0][0]*r1-A[1][0]*r0)/d
    z = {i: f[i][0]*u+f[i][1]*w+f[i][2] for i in I}
    if max(map(abs, z.values())) != t: bad("LP primal/dual mismatch")   # certifies optimality
    return t, u, w
def evaluate(y, u, w): return {i: c[0]*u+c[1]*w+c[2] for i, c in y.items()}

def letter(mode):
    if mode == 0: return rnd.randint(1, 3)
    if mode == 1: return rnd.randint(1, 8)
    return rnd.choice([1, 1, 2, 3, 3, 4, 10, 1000, 10**9])
def tail(): return 1 + rnd.choice([F(rnd.randint(1, 99), 100), F(1, 10**6), F(10**6), F(rnd.randint(1, 50))])

# ---- T1-T4: CF identities, S_n, identities with random m (also |m|=2)
for _ in range(1500):
    W = Win([letter(rnd.randrange(3)) for _ in range(rnd.randint(8, 16))], tail())
    for n in range(0, W.L):
        if W.e[n-1] != W.a[n+1]*W.e[n] + (W.e[n+1]): bad("(1)")
        if W.q[n]*W.e[n+1] + W.q[n+1]*W.e[n] != 1: bad("(2)")
        cnt["(1),(2)"] += 1
        neg["(1) with -e_{n+1}"] += W.e[n-1] != W.a[n+1]*W.e[n] - W.e[n+1]
        neg["(2) with minus"] += W.q[n]*W.e[n+1] - W.q[n+1]*W.e[n] != 1
    m = {i: rnd.randint(-2, 2) for i in range(1, W.L)}
    y = evaluate(affine(W, m, 0, W.L), F(rnd.randint(-99, 99), 50), F(rnd.randint(-99, 99), 50))
    Pp = lambda i: W.e[i]*y[i+1] + W.e[i+1]*y[i]
    Qq = lambda i: (-1)**i*(W.q[i+1]*y[i] - W.q[i]*y[i+1])
    for n in range(1, W.L):
        a, x, v = W.a[n+1], W.e[n+1]/W.e[n], F(W.q[n-1], W.q[n])
        assert 0 < x < 1 and 0 < v <= 1
        cnt["v=1 endpoint"] += (v == 1); cnt["x>0.99"] += (x > F(99, 100))
        S = W.th(n-1) + a*W.th(n) + W.th(n+1)
        if S != (a + a*(x+v) + 2*x*v)/(a+x+v): bad("(4)")
        if not S < 3: bad("S<3")
        neg["(4) with xv instead of 2xv"] += S != (a + a*(x+v) + x*v)/(a+x+v)
        neg["S_n<3 -> 29/10"] += S >= F(29, 10)
        neg["S_n<=5/3 (letter 1) -> 8/5"] += a == 1 and S > F(8, 5)
        neg["(8) P jump with wrong sign"] += Pp(n)-Pp(n-1) != -m[n]*W.e[n]
        neg["(8) Q jump with wrong sign"] += Qq(n)-Qq(n-1) != (-1)**n*m[n]*W.q[n]
        neg["(7) with -Q_i"] += y[n] != Pp(n)*W.q[n] - Qq(n)*(-1)**n*W.e[n]
        if a == 1 and S > F(5, 3): bad("S(a=1)")
        track(f"max S_n, letter {a if a < 3 else '>=3'}", -S)
        t = max(abs(y[i])/W.th(i) for i in (n-1, n, n+1))
        if abs(m[n]) > t*S: bad("T4")
        if Pp(n)-Pp(n-1) != m[n]*W.e[n] or Qq(n)-Qq(n-1) != -(-1)**n*m[n]*W.q[n]: bad("(8)")
        for tt in (n, n+1):
            if y[tt] != Pp(n)*W.q[tt] + Qq(n)*(-1)**tt*W.e[tt]: bad("(7)")
        cnt["(4),(7),(8)"] += 1

# ---- T5/T6: defect with letter 1 or 2, exact optimum, plus random perturbations of the optimum
def local(W, n, m, rad):
    lo, hi = n-rad, n+rad
    y = affine(W, m, lo, hi)
    return y, solve(W, y, list(range(lo, hi+1)))
for _ in range(6000):
    pre = [letter(rnd.randrange(3)) for _ in range(rnd.randint(3, 7))]
    post = [letter(rnd.randrange(3)) for _ in range(rnd.randint(3, 7))]
    c = rnd.choice([1, 2, 2])
    if c == 2 and rnd.random() < .5: pre[-1] = 1; post[0] = 1
    if rnd.random() < .3:                       # near-critical: period (1,2)
        k = rnd.randint(1, 8); pre = pre + [2, 1]*k; post = [1, 2]*k + post; c = 2
    W = Win(pre+[c]+post, tail()); n = len(pre)   # a_{n+1}=c
    x, v = W.e[n+1]/W.e[n], F(W.q[n-1], W.q[n])
    md = rnd.choice([1, -1])
    y, (t, u, w) = local(W, n, {n: md}, 1)
    S = W.th(n-1)+c*W.th(n)+W.th(n+1)
    if t != 1/S: bad("three-point optimum is 1/S_n")
    if 1 > t*S: bad("T4 at the optimum")
    neg["T4 with S_n -> 99/100 S_n"] += 1 > t*S*F(99, 100)
    if c == 2: neg["6.2 neighbours without x,v>1/2"] += not (W.a[n] == 1 and W.a[n+2] == 1)
    if c == 1:
        if t < F(3, 5): bad("T5")
        track("T5 letter 1", t)
        neg["T5 with 3/5 -> 7/10"] += t < F(7, 10)
    elif min(x, v) <= F(1, 2):
        if t < F(7, 12): bad("T6a")
        track("T6a letter 2, min(x,v)<=1/2", t)
        neg["T6a with 7/12 -> 3/5"] += t < F(3, 5)
    else:
        if not (W.a[n] == 1 and W.a[n+2] == 1): bad("6.2 neighbours")
        track("6.1 letter 2, x,v>1/2 (3-point)", t)
    if c == 2 and W.a[n] == 1 and W.a[n+2] == 1 and 2 <= n and n+2 <= W.L:
        y, (t, u, w) = local(W, n, {n: md}, 2)
        Sp = W.th(n+2)+W.th(n-2)+4*W.th(n)
        if S+Sp != 12/(2+x+v): bad("(5)")
        neg["(5) with 10"] += S+Sp != 10/(2+x+v)
        Y = evaluate(y, u, w)
        if md != Y[n+2]+Y[n-2]-4*Y[n]: bad("6.3 identity")
        neg["6.3 with -4 -> -3"] += md != Y[n+2]+Y[n-2]-3*Y[n]
        if t < 1/Sp or t < 1/S or 3*t*t < 1: bad("T6b")
        track("T6b letter 2, sides 1,1", t)
        if 3*t*t < 1+F(1, 1000): cnt["T6b near-critical 3t^2<1.001"] += 1
        neg["T6b with 1 -> 1001/1000"] += 3*t*t < 1+F(1, 1000)
        # perturb the optimum: general-t statement with t slightly larger
        y2 = evaluate(y, u+F(rnd.randint(-9, 9), 10**3), w+F(rnd.randint(-9, 9), 10**3))
        t2 = max(abs(y2[i])/W.th(i) for i in y2)
        if 3*t2*t2 < 1: bad("T6b perturbed")
        neg["T6b perturbed, 1 -> 11/10"] += 3*t2*t2 < F(11, 10)
    if n+2 <= W.L:
        for mm, mp in product(range(-2, 3), repeat=2):
            y, (t, u, w) = local(W, n, {n: md, n-1: mm, n+1: mp}, 2)
            if 3*t*t < 1: bad("T6c")
            neg["T6c with 1 -> 1001/1000"] += 3*t*t < F(1001, 1000)
            track(f"T6c letter {c}, neighbours m=({'0' if mm == 0 else '*'},{'0' if mp == 0 else '*'})", t)

# ---- T7: three consecutive defects with letters >=3; every gap class and every sign combination
def big(): return rnd.choice([3, 3, 3, 4, 5, 10**6])
used = Counter(); usedp = Counter(); used23 = Counter(); par = Counter()
br = Counter(); tmin7 = {}; maxratio = Counter()
cls = lambda g: "1" if g == 1 else ("2" if g == 2 else (">=3 odd" if g % 2 else ">=4 even"))
gaps = [1, 2, 3, 4, 5, 6]
for k, j in product(gaps, repeat=2):
    for sl, sn, sr in product((1, -1), repeat=3):
        for rep in range(30):
            mid = lambda g: [rnd.choice([1, 1, 2, letter(rnd.randrange(3))]) for _ in range(g-1)]
            pre = [letter(rnd.randrange(3)) for _ in range(rnd.randint(3, 4))]
            post = [letter(rnd.randrange(3)) for _ in range(3)]
            lt = [big(), big(), big()]
            if rep % 3 == 0: lt = [3, rnd.choice([3, 10**6]), 3]
            mk, mj = mid(k), mid(j)
            if rep % 5 == 0: mk, mj = [1]*(k-1), [1]*(j-1)
            if rep % 5 == 1:                       # tight end: gap 1 -> 3,BIG,3 ; gap 2 -> middle letter 1
                B = 10**6
                lt = [3, (B if k == j == 1 else 3), 3]; mk, mj = [1]*(k-1), [1]*(j-1)
                pre = [1, 1, B]; post = [B, 1, 1]
            W = Win(pre+[lt[0]]+mk+[lt[1]]+mj+[lt[2]]+post, tail())
            l = len(pre); n = l+k; r = n+j
            assert (W.a[l+1], W.a[n+1], W.a[r+1]) == tuple(lt)
            m = {l: sl, n: sn, r: sr}
            rho, sig = W.e[r]/W.e[n], F(W.q[n], W.q[r])
            rhop, sigp = F(W.q[l], W.q[n]), W.e[n]/W.e[l]
            bj, bk = (F(1, 3) if j == 1 else F(1, 4)), (F(1, 3) if k == 1 else F(1, 4))
            if max(rho, sig) > bj or max(rhop, sigp) > bk: bad("7.3")
            neg["7.3 with 1/3,1/4 -> 3/10,1/5"] += max(rho, sig) > (F(3, 10) if j == 1 else F(1, 5))
            for nm, val, g in (("rho", rho, j), ("sigma", sig, j), ("rho'", rhop, k), ("sigma'", sigp, k)):
                maxratio[(nm, "gap=1" if g == 1 else "gap>=2")] = max(maxratio[(nm, "gap=1" if g == 1 else "gap>=2")], val)
            y = affine(W, m, l-1, r+1)            # m_l, m_r enter y_{l+1}.. via y_{l-1}, y_{r+1}
            I = [l, n, r]
            t, u, w = solve(W, y, I)
            p, q = (-1)**j*rho*sig, (-1)**k*rhop*sigp
            if 1/t != (1+rho)/(1-p) + (1+rhop)/(1-q) - 1: bad("closed form for t*")
            neg["closed form, p -> -p"] += 1/t != (1+rho)/(1+p) + (1+rhop)/(1-q) - 1
            key = (cls(k), cls(j)); br[(key, (sl, sn, sr))] += 1
            if key not in tmin7 or t < tmin7[key]: tmin7[key] = t
            for trial in range(3):
                uu, ww = u, w
                if trial:
                    cl = [c/W.th(l) for c in y[l]]; cr = [c/W.th(r) for c in y[r]]
                    tl = cl[0]*u+cl[1]*w+cl[2]+F(rnd.randint(-50, 50), 100)
                    tr_ = cr[0]*u+cr[1]*w+cr[2]+F(rnd.randint(-50, 50), 100)
                    dd = cl[0]*cr[1]-cr[0]*cl[1]; b0, b1 = tl-cl[2], tr_-cr[2]
                    uu, ww = (b0*cr[1]-b1*cl[1])/dd, (cl[0]*b1-cr[0]*b0)/dd
                Y = evaluate(y, uu, ww)
                tt = max(abs(Y[i])/W.th(i) for i in I)
                Z = {i: sn*Y[i]/W.th(i) for i in I}                 # normalise m_n=+1: flip everything
                Pn = sn*(W.e[n]*Y[n+1]+W.e[n+1]*Y[n]); Qm = sn*(-1)**(n-1)*(W.q[n]*Y[n-1]-W.q[n-1]*Y[n])
                G, H = Pn/W.e[n], (-1)**n*Qm/W.q[n]
                if Z[n] != G+H-1: bad("(11)")
                if G != rho*(Z[r]+(-1)**j*(1-H)*sig): bad("(12)")
                if H != rhop*((-1)**k*Z[l]+(-1)**k*(1-G)*sigp): bad("(13)")
                neg["(13) with (-1)^k -> (-1)^j"] += H != rhop*((-1)**j*Z[l]+(-1)**j*(1-G)*sigp)
                neg["(11) without flipping when m_n=-1"] += (sn == -1 and -Z[n] != (-G)+(-H)-1)
                M = max(abs(G), abs(H))
                if 8*M > 3*tt+1: bad("7.4")
                neg["7.4 with 8M<=tt+1/4"] += 8*M > tt+F(1, 4)
                neg["(12) with wrong sign of (-1)^j"] += G != rho*(Z[r]-(-1)**j*(1-H)*sig)
                if tt < F(7, 3):
                    used[key] += 1; usedp[key] += trial > 0; used23[key] += tt < F(2, 3); par[((-1)**k, (-1)**j, sl, sn, sr)] += 1
                    cnt["T7 instances t<7/3"] += 1; cnt["T7 instances t<2/3"] += tt < F(2, 3)
                    if not (G < 1 and H < 1 and G <= tt/3 and H <= tt/3 and tt >= F(3, 5)): bad("T7")
                    neg["7.5 with t/3 -> t/4"] += max(G, H) > tt/4
                    neg["T7 with 3/5 -> 61/100"] += tt < F(61, 100)
                else: cnt["T7 instances t>=7/3 (not used)"] += 1
# negative control: middle/outer defect letters 2 must break 7.3
seen2 = set()
for _ in range(200):                           # distinct random windows only (runs 1-3 repeated ONE window)
    wl = tuple([letter(1) for _ in range(2)] + [2, 2, 2] + [letter(1) for _ in range(3)])
    if wl in seen2: continue
    seen2.add(wl); W = Win(wl, F(3, 2)); neg["7.3 for defect letters 2 (distinct windows)"] += F(W.q[2], W.q[3]) > F(1, 3)

# ---- T8: mixed letters (1,2,>=3 at defects), arbitrary gaps, whole window [l-2,r+2]
for _ in range(2500):
    k, j = rnd.choice([1, 1, 2, 3, 4]), rnd.choice([1, 1, 2, 3, 4])
    mode = rnd.randrange(3)
    W = Win([letter(mode) for _ in range(2+k+j+6)], tail())
    l = 3; n = l+k; r = n+j
    m = {i: rnd.choice([1, -1]) for i in (l, n, r)}
    if r+2 > W.L: continue
    y = affine(W, m, l-2, r+2)
    t, u, w = solve(W, y, list(range(l-2, r+3)))
    if 3*t*t < 1: bad("T8")
    ls = [W.a[i+1] for i in (l, n, r)]
    track("T8 defect letters: " + ("all>=3" if min(ls) >= 3 else "mixed" if max(ls) >= 3 else "all<=2"), t)
# T8 on (1,2)-periodic words with alternating defects: tends to 1/sqrt3 from above
for K in (2, 3, 4, 5, 6):
    st = 5+4*K
    W = Win([1, 2]*(st+K+4), F(1) + F(7, 10)); sgn = 1; m = {}
    idx = [i for i in range(st, st+2*K+2) if W.a[i+1] == 2]
    for i in idx: m[i] = sgn; sgn = -sgn
    y = affine(W, m, idx[0]-2, idx[-1]+2)
    t, u, w = solve(W, y, list(range(idx[0]-2, idx[-1]+3)))
    if 3*t*t < 1: bad("T8 periodic")
    neg["T8 with 1 -> 1+1e-6 (periodic windows)"] += 3*t*t < 1+F(1, 10**6)
    last = float(3*t*t-1); print(f"  (1,2)^inf, start index {st}, {len(idx)} alternating defects: 3t*^2-1 = {float(3*t*t-1):.3e}")
    track("T8 (1,2)-periodic, alternating defects", t)

if not 0 <= last < 1e-9: bad("periodic optimum does not approach 1/sqrt3")
print("instance counts / minimal exact t* (for 'max S_n' rows the stored value is -S_n):")
for k in sorted(cnt): print(f"  {k}: n={cnt[k]}" + (f", extreme={abs(float(mn[k])):.9f}" if k in mn else ""))
print("T7 branches (gap class of l-n, gap class of n-r): number of sign combinations, min instances per combination, min t*, non-vacuous instances t<7/3, of which t<2/3, of which perturbed")
for a, b in product(["1", "2", ">=3 odd", ">=4 even"], repeat=2):
    ns = [br[((a, b), s)] for s in product((1, -1), repeat=3)]
    print(f"  ({a:8s},{b:8s}): {sum(x > 0 for x in ns)}/8, {min(ns)}, {float(tmin7[(a, b)]):.6f}, {used[(a, b)]}, {used23[(a, b)]}, {usedp[(a, b)]}")
    if usedp[(a, b)] == 0: bad("no non-vacuous PERTURBED instance")
    if used[(a, b)] == 0: bad("no non-vacuous instance")
    if min(ns) == 0: bad("empty branch")
print("T7 non-vacuous instances over the 32 combinations (parity k, parity j, m_l, m_n, m_r): number present",
      len(par), "min", min(par.values()))
if len(par) != 32: bad("missing parity/sign combination")
print("largest ratios seen:", {f"{k[0]} {k[1]}": f"{float(v):.6f}" for k, v in maxratio.items()})
print("negative controls (number of violations detected; each must be >0):")
for k in sorted(neg):
    print(f"  {k}: {neg[k]}")
    if neg[k] == 0 : bad("negative control not triggered: "+k)
print("1/sqrt3 ~", 3**-0.5, "| failures =", fails)
print("AUDIT_U5_WINDOWS DONE", "ALL PASS" if fails == 0 else "FAILURES PRESENT")
sys.exit(fails != 0)
