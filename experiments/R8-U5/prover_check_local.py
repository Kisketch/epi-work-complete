#!/usr/bin/env python3
"""R8-U5 prover check (category 4, side evidence only; proofs/R8-U5.md does not use it).

Exact Fraction arithmetic throughout; no floats are used in any test.
alpha is replaced by a long finite continued fraction, and only indices far from
its end are tested, so x = e_{n+1}/e_n lies in (0,1) as in the proof. Steps 1-7
of the proof are local: they use the recurrences and integer defects only.
Three sources of sequences y:
  (S1) y_n = q_n*beta - round(q_n*beta) for random rational beta;
  (S2) y built from prescribed defects m_i in {-1,0,1} placed on chosen letters,
       with zero growing part on the right (P_end = 0) and zero Q on the left.
  (S3) words equal or close to (1,2)^k, defects on letters 2 (or on letters >=3),
       plus a small random homogeneous solution A*q_i + B*eps_i. This targets the
       critical case of step 6; the perturbation covers y not coming from any beta.
Negative controls: the thresholds of LOC1-LOC3 are raised to 7/10, 3/5 (squared: 9/25)
and 2/3 and the number of violations is printed; it must be > 0 for each.
Checked, each with its own counter:
  identities (1)(2)(3)(4), (5) with theta_{n+-2}, (7)(8), (11)(12)(13);
  ratio bounds 7.3;
  LOC1: defect at a letter 1           => max|z| over n-1..n+1 >= 3/5
  LOC2a: defect at a letter 2          => max|z| over n-1..n+1 >= 7/12, or
        x,v>1/2 and both neighbour letters are 1
  LOC2b: defect at a letter 2, both neighbour letters 1, m_{n+-1}=0
        => 3*(max|z| over n-2..n+2)^2 >= 1
  LOC3: consecutive defects l<n<r, all on letters >=3, |m_n|=1
        => max(|z_l|,|z_n|,|z_r|) >= 3/5
LOC1-LOC3 are the contrapositives of steps 5, 6 and 7.
"""
import random, sys
from fractions import Fraction as F
from collections import Counter

rng = random.Random(20261129)
cnt, bad, ctl = Counter(), Counter(), Counter()
minv = {}

def chk(name, ok, info=None):
    cnt[name] += 1
    if not ok:
        bad[name] += 1
        if bad[name] <= 3:
            print("FAIL", name, info)

def build(a):                       # a[0..L], alpha = [a0;a1..aL]
    L = len(a) - 1
    p, q = {-1: 1, 0: a[0]}, {-1: 0, 0: 1}
    for n in range(L):
        p[n+1] = a[n+1]*p[n] + p[n-1]; q[n+1] = a[n+1]*q[n] + q[n-1]
    al = F(p[L], q[L])
    eps = {n: q[n]*al - p[n] for n in range(-1, L+1)}
    return p, q, {n: abs(t) for n, t in eps.items()}, eps, al

def test(a, q, e, eps, y, lo, hi, tag):
    th = {n: q[n]*e[n] for n in range(0, hi+3)}
    z = {n: y[n]/th[n] for n in range(lo-2, hi+3)}
    m = {}
    for n in range(lo-1, hi+2):
        t = y[n+1] - a[n+1]*y[n] - y[n-1]
        chk("m integer", F(t).denominator == 1, n); m[n] = int(t)
    P = {i: e[i]*y[i+1] + e[i+1]*y[i] for i in range(lo-2, hi+2)}
    Q = {i: (-1)**i*(q[i+1]*y[i] - q[i]*y[i+1]) for i in range(lo-2, hi+2)}
    for n in range(lo, hi+1):
        A, x, v = a[n+1], e[n+1]/e[n], F(q[n-1], q[n])
        chk("(1)(2)", e[n-1] == A*e[n]+e[n+1] and q[n]*e[n+1]+q[n+1]*e[n] == 1
            and eps[n] == (-1)**n*e[n])
        chk("(3)(4)", th[n] == 1/(A+x+v) and th[n+1] == x*(A+v)*th[n]
            and th[n-1] == v*(A+x)*th[n]
            and th[n-1]+A*th[n]+th[n+1] == (A+A*(x+v)+2*x*v)/(A+x+v))
        chk("(7)", all(y[j] == P[n]*q[j]+Q[n]*eps[j] for j in (n, n+1)))
        chk("(8)", P[n]-P[n-1] == m[n]*e[n] and Q[n]-Q[n-1] == -(-1)**n*m[n]*q[n])
        if A == 2 and a[n] == 1 and a[n+2] == 1:
            S = th[n-1]+2*th[n]+th[n+1]; S2 = th[n-2]+4*th[n]+th[n+2]
            chk("(5)", th[n+2] == (3+v)*(1-x)*th[n] and th[n-2] == (1-v)*(3+x)*th[n]
                and S+S2 == 12/(2+x+v) and S <= (2+x+v)/2)
        if m[n]:
            M3 = max(abs(z[i]) for i in (n-1, n, n+1))
            if A == 1:
                chk("LOC1", M3 >= F(3, 5), (tag, n)); rec("LOC1", M3)
                ctl["LOC1 < 7/10"] += M3 < F(7, 10)
            if A == 2:
                ok = 2*x > 1 and 2*v > 1 and a[n] == 1 and a[n+2] == 1
                chk("LOC2a M3>=7/12" if M3 >= F(7, 12) else "LOC2a M3<7/12",
                    M3 >= F(7, 12) or ok, (tag, n))
                if a[n] == 1 and a[n+2] == 1 and m[n-1] == 0 == m[n+1]:
                    M5 = max(abs(z[i]) for i in range(n-2, n+3))
                    chk("LOC2b", 3*M5*M5 >= 1, (tag, n)); rec("LOC2b", M5)
                    ctl["LOC2b < 3/5"] += M5 < F(3, 5)
    D = [n for n in range(lo, hi+1) if m[n]]
    for l, n, r in zip(D, D[1:], D[2:]):
        sg = m[n]
        if abs(sg) != 1:
            continue
        G, H = sg*P[n]/e[n], sg*(-1)**n*Q[n-1]/q[n]
        j, k = r-n, n-l
        rho, sig, rhop, sigp = e[r]/e[n], F(q[n], q[r]), F(q[l], q[n]), e[n]/e[l]
        zl, zn, zr = sg*z[l], sg*z[n], sg*z[r]
        chk("(11)(12)(13)", zn == G+H-1 and G == rho*(zr+(-1)**j*(1-H)*sig)
            and H == rhop*((-1)**k*zl+(-1)**k*(1-G)*sigp))
        if min(a[l+1], a[n+1], a[r+1]) >= 3:
            b, c = (F(1, 3) if j == 1 else F(1, 4)), (F(1, 3) if k == 1 else F(1, 4))
            chk("7.3", rho <= b and sig <= b and rhop <= c and sigp <= c)
            M = max(abs(zl), abs(zn), abs(zr))
            chk("LOC3 j=%s k=%s" % (min(j, 3), min(k, 3)), M >= F(3, 5), (tag, l, n, r))
            rec("LOC3", M)
            ctl["LOC3 < 2/3"] += M < F(2, 3)

def rec(name, val):
    if name not in minv or val < minv[name]:
        minv[name] = val

def letters(L, mode):
    if mode == 0:
        return [0]+[rng.choice([1, 1, 1, 2, 2, 3, 4, 5]) for _ in range(L)]
    if mode == 1:
        return [0]+[(1, 2)[i % 2] if rng.random() < .93 else rng.randint(1, 4) for i in range(L)]
    if mode == 2:
        return [0]+[(1, 3)[i % 2] if rng.random() < .9 else rng.randint(1, 5) for i in range(L)]
    return [0]+[rng.choice([1, 1, 2, 3, 10, 100, 10**6]) for _ in range(L)]

def s1(mode):
    L = 44; a = letters(L, mode); p, q, e, eps, al = build(a)
    beta = F(rng.randrange(1, 10**30), 10**30+57)
    if rng.random() < .5:
        N = rng.randint(2, 12); beta = (rng.randint(0, N-1) + rng.randint(0, N-1)*al)/N
    y = {}
    for n in range(0, L+1):
        t = q[n]*beta; y[n] = t - round(t)
    test(a, q, e, eps, y, 3, 34, "S1 mode %d" % mode)

def s2(mode, minletter):
    L = 44; a = letters(L, mode); p, q, e, eps, al = build(a)
    idx = [n for n in range(4, 34) if a[n+1] >= minletter]
    dens = rng.choice([.3, .6, 1.0]); sgn = rng.choice([0, 1])
    s = 1; m = {}
    for n in idx:
        if rng.random() < dens:
            m[n] = rng.choice([1, -1]) if sgn else s
            s = -s
    # y_i = P_i q_i + Q_i eps_i, with P_i = -sum_{k>i} m_k e_k, Q_i = -sum_{k<=i} (-1)^k m_k q_k
    P = {i: -sum((mk*e[k] for k, mk in m.items() if k > i), F(0)) for i in range(0, 40)}
    Q = {i: -sum(((-1)**k*mk*q[k] for k, mk in m.items() if k <= i), 0) for i in range(0, 40)}
    y = {i: P[i]*q[i]+Q[i]*eps[i] for i in range(0, 40)}
    for n in range(1, 38):
        chk("S2 construction", y[n+1]-a[n+1]*y[n]-y[n-1] == m.get(n, 0))
    test(a, q, e, eps, y, 3, 34, "S2 mode %d min %d" % (mode, minletter))

def s3(pure):
    L = 44; a = [0]+[(1, 2)[(i+pure) % 2] for i in range(L)]
    if pure >= 2:
        for _ in range(rng.randint(1, 3)):
            a[rng.randint(1, L)] = rng.randint(1, 4)
    p, q, e, eps, al = build(a)
    lo_let = rng.choice([2, 2, 3])
    s = 1; m = {}
    for n in range(4, 36):
        if a[n+1] >= lo_let:
            m[n] = s; s = -s
    if rng.random() < .3 and m:
        m[rng.choice(sorted(m))] = 0
    P = {i: -sum((mk*e[k] for k, mk in m.items() if k > i), F(0)) for i in range(0, 40)}
    Q = {i: -sum(((-1)**k*mk*q[k] for k, mk in m.items() if k <= i), 0) for i in range(0, 40)}
    c = rng.randint(10, 30); sc = F(rng.choice([0, 0, 1, 10]), 100)
    A = sc*F(rng.randint(-100, 100), 100)*e[c]; B = sc*F(rng.randint(-100, 100), 100)*q[c]
    y = {i: (P[i]+A)*q[i]+(Q[i]+B)*eps[i] for i in range(0, 40)}
    test(a, q, e, eps, y, 3, 34, "S3 pure %d" % pure)

T = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
for t in range(T):
    s1(t % 4)
    s2(t % 4, (1, 2, 3, 3)[rng.randrange(4)])
    s3(t % 4)
print("trials per source:", T)
for k in sorted(cnt):
    print("%-24s checked %8d  failures %d" % (k, cnt[k], bad[k]))
for k in sorted(minv):
    print("min of exact max|z| seen in %s: ~%.9f (decimal for display only)" % (k, float(minv[k])))
for k in ("LOC1 < 7/10", "LOC2b < 3/5", "LOC3 < 2/3"):
    print("negative control, raised threshold: %-12s violations %d (must be > 0)" % (k, ctl[k]))
print("TOTAL failures:", sum(bad.values()))
print("PROVER-CHECK-COMPLETE")
