"""R9-V1 audit2: exact checks for steps 1-4, general Lemma 5.1, and identities of steps 7,10,11.
Stdlib only, no floats; finite checks only (category 4)."""
from fractions import Fraction as F
from math import isqrt, lcm
from itertools import product
import random, sys
rnd = random.Random(20261129)

def mul(x, y): return (x[0]*y[0]+3*x[1]*y[1], x[0]*y[1]+x[1]*y[0])
def add(x, y): return (x[0]+y[0], x[1]+y[1])
def sub(x, y): return (x[0]-y[0], x[1]-y[1])
def scl(t, x): return (t*x[0], t*x[1])
def inv(x):
    n = x[0]*x[0]-3*x[1]*x[1]; return (x[0]/n, -x[1]/n)
def flo(x):
    d = lcm(F(x[0]).denominator, F(x[1]).denominator); A, B = int(x[0]*d), int(x[1]*d)
    r = isqrt(3*B*B); return (A+(r if B >= 0 else -r-1))//d
ONE, TH, TA, S3 = (F(1), F(0)), (F(2), F(1)), (F(2), F(-1)), (F(0), F(1))

def le(x, y):
    a, b = y[0]-x[0], y[1]-x[1]
    if a >= 0 and b >= 0: return True
    if a <= 0 and b <= 0: return False
    t = a*a-3*b*b
    return t > 0 if a > 0 else t < 0
def ab(x): return x if le((0, 0), x) else scl(-1, x)
def norm(x):
    m = flo(x); lo, hi = sub(x, (m, 0)), sub((m+1, 0), x)
    return lo if le(lo, hi) else hi
def rq(): return (F(rnd.randint(-60, 60), rnd.randint(1, 12)), F(rnd.randint(-60, 60), rnd.randint(1, 12)))
NS = [(rq(), rq()) for _ in range(600)]+[((F(i, 2), F(0)), (F(j, 2), F(0))) for i in range(-3, 4) for j in range(-3, 4)]

# eventually periodic rational sequences: (pre, per)
def val(s, k): return s[0][k] if k < len(s[0]) else s[1][(k-len(s[0])) % len(s[1])]
def ls(s): return max(s[1])
def comb(f, s, t):
    n = max(len(s[0]), len(t[0])); P = lcm(len(s[1]), len(t[1]))
    return ([f(val(s, k), val(t, k)) for k in range(n)], [f(val(s, n+k), val(t, n+k)) for k in range(P)])
def rs(): return ([F(rnd.randint(-9, 9), 4) for _ in range(rnd.randint(0, 5))], [F(rnd.randint(-9, 9), 4) for _ in range(rnd.randint(1, 6))])
SEQ = [(rs(), rs()) for _ in range(800)]

def j01_descent(P):
    r = [a*(a-b)-b*(3*b-a) == a*a-P["dsc"]*b*b for a in range(1, 30) for b in range(1, 30)]
    return len(r), r.count(False), ""
def j02_id14(P):
    r = [mul(TH, TA) == ONE, add(TH, TA) == (4, 0), sub(TH, TA) == scl(2, S3),
         mul(TH, TH) == sub(scl(4, TH), ONE), mul(TA, TA) == sub(scl(4, TA), ONE),
         sub(TH, ONE) == (1, 1), sub(ONE, TA) == (-1, 1), mul((1, 1), (-1, 1)) == (2, 0),
         mul((-1, 1), (-1, 1)) == scl(P["sq"], TA), flo(S3) == 1, flo(TA) == 0]
    return len(r), r.count(False), ""
def j03_min(P):
    t = bad = 0
    for x, _ in NS:
        m = flo(x); brute = None
        for j in range(m-3, m+5):
            v = ab(sub(x, (j, 0)))
            if brute is None or le(v, brute): brute = v
        n = norm(x); t += 3
        bad += (n != brute)+(not le(n, (F(1, 2), 0)))+(not le(n, ab(x)))
    return t, bad, ""
def j04_tri(P):
    t = bad = eq = 0
    for x, y in NS:
        l, r = norm(add(x, y)), add(norm(x), norm(y)); eq += l == r
        dif = ab(sub(norm(x), norm(y))); nd = norm(sub(x, y))
        chk = [(le(l, r) if not P["tri_eq"] else l == r), le(dif, nd), le(nd, ab(sub(x, y))),
               norm(scl(-1, x)) == norm(x), norm(add(x, (7, 0))) == norm(x)]
        t += 5; bad += chk.count(False)
    return t, bad, f"equality cases in (2.3):{eq}"
def j05_shift(P):
    bad = sum(ls(([F(9)]+s[0], s[1])) != ls(s) for s, _ in SEQ)
    return len(SEQ), bad, "prepended value 9 exceeds every term"
def j06_subadd(P):
    bad = st = 0
    for s, t in SEQ:
        l, r = ls(comb(lambda x, y: x+y, s, t)), ls(s)+ls(t); st += l < r
        bad += not (l == r if P["add_eq"] else l <= r)
    return len(SEQ), bad, f"strict cases:{st}"
def j07_scale(P):
    t = bad = z = 0
    for s, _ in SEQ:
        for k in P["scales"]:
            t += 1; z += k == 0
            bad += max(k*x for x in s[1]) != k*ls(s)
    return t, bad, f"c=0 cases:{z}"
def j08_weight(P):
    t = bad = 0
    for s, _ in SEQ[:200]:
        M = max(abs(x) for x in s[0]+s[1])
        for k, w in product(range(12), (F(0), F(1), F(7, 4))):
            wk = w+F((-1)**k, k+1); x = val(s, k); t += 1
            bad += abs(wk*x-w*x) > M*abs(wk-w)
    return t, bad, "pointwise bound used in (3.6), includes w=0 and negative w_k"
def j09_parity(P):
    bad = ev = od = 0
    for e, o in SEQ:
        n = max(len(e[0]), len(o[0])); Pm = lcm(len(e[1]), len(o[1]))
        z = ([v for k in range(n) for v in (val(e, k), val(o, k))], [v for k in range(n, n+Pm) for v in (val(e, k), val(o, k))])
        E, O = ls(e), ls(o); ev += E > O; od += O > E
        bad += ls(z) != (E if P["par_even_only"] else max(E, O))
    return len(SEQ), bad, f"E>O:{ev} O>E:{od}"
def j10_complete_quotients(P):
    x, t, bad = S3, 0, 0
    for n in range(60):
        a = flo(x); rem = sub(x, (a, 0)); t += 2
        exp = S3 if n == 0 else ((F(1, 2), F(1, 2)) if n % 2 else (F(1), F(1)))
        bad += (x != exp)+(a != (1 if n == 0 or n % 2 else P["a_even"]))
        x = inv(rem)
    return t, bad, ""
def j11_lemma51(P):
    t = bad = 0
    for _ in range(200):
        X = [F(rnd.randint(-20, 20), 3), F(rnd.randint(-20, 20), 3)]
        for _ in range(42): X.append(P["tr"]*X[-1]-X[-2])
        r = {-1: X[0], 0: X[1]-X[0]}
        for n in range(80): r[n+1] = (1 if n % 2 == 0 else 2)*r[n]+r[n-1]
        for k in range(40):
            t += 2; bad += (r[2*k-1] != X[k])+(r[2*k] != X[k+1]-X[k])
    return t, bad, "200 random initial pairs"
def j12_small(P):
    """(6.1) integrality/positivity; line 192 identity; (7.1); inverse of phi; (11.1); (11.3)."""
    t = bad = 0; pp, qq = [1, 1], [0, 1]
    for n in range(60):
        a = 1 if n % 2 == 0 else 2; pp.append(a*pp[-1]+pp[-2]); qq.append(a*qq[-1]+qq[-2])
    t += 61; bad += sum(x <= 0 for x in qq[1:])
    phi = lambda b: mul(mul(TH, b), inv((F(0), F(2))))
    for n in range(1, 40):
        for u, v in product(range(-3, 4), repeat=2):
            t += 1
            lhs = scl(qq[n], (F(v), F(u)))
            rhs = add(scl(u, (F(-pp[n]), F(qq[n]))), (F(u*pp[n]+P["vs"]*v*qq[n]), F(0)))
            bad += lhs != rhs
    for x, y in NS[:200]:
        for s in (1, -1):
            t += 1; bad += phi(sub(x, scl(s, y))) != sub(phi(x), scl(s, phi(y)))
        t += 1; bad += mul(mul((F(0), F(2)), TA), phi(x)) != x
    for u, v in product(range(-4, 5), repeat=2):
        t += 1; bad += mul((F(0), F(2)), mul((F(u), F(v)), inv((F(0), F(2))))) != (u, v)
    return t, bad, ""
CH = [j01_descent, j02_id14, j03_min, j04_tri, j05_shift, j06_subadd, j07_scale, j08_weight, j09_parity,
      j10_complete_quotients, j11_lemma51, j12_small]
BASE = dict(dsc=3, sq=2, tri_eq=False, add_eq=False, scales=(F(0), F(1, 3), F(5)), par_even_only=False, a_even=2, tr=4, vs=1)
MUT = [("L01 descent identity with a^2=2b^2", dict(dsc=2)), ("L02 (sqrt3-1)^2=tau", dict(sq=1)),
       ("L03 (2.3) as equality", dict(tri_eq=True)), ("L04 (3.3) as equality", dict(add_eq=True)),
       ("L05 (3.5) with negative c", dict(scales=(F(-1),))), ("L06 (3.7) even branch only", dict(par_even_only=True)),
       ("L07 a_{2k}=1", dict(a_even=1)), ("L08 trace 3 recurrence in Lemma 5.1", dict(tr=3)),
       ("L09 line 192 sign of v q_n", dict(vs=-1))]
def run(P):
    o = []
    for f in CH:
        try: o.append((f.__name__, *f(P), None))
        except Exception as ex: o.append((f.__name__, 0, 0, "", repr(ex)))
    return o
print("R9-V1 audit2 lemma checks; python", sys.version.split()[0])
ok = True
for n, t, b, note, e in run(BASE):
    g = e is None and t > 0 and b == 0; ok &= g
    print(f"{'PASS' if g else 'FAIL'} {n}: valid={t} failures={b} {note} {e or ''}")
print("== negative controls (exceptions not counted) ==")
alld = True
for title, d in MUT:
    r = run({**BASE, **d}); det = [f"{n}({b}/{t})" for n, t, b, _, e in r if e is None and b]
    er = [f"{n}:{e}" for n, t, b, _, e in r if e]; alld &= bool(det)
    print(f"{title} | detected by: {', '.join(det) or 'NONE'} | all other checks miss it | errors: {', '.join(er) or 'none'}")
print("baseline all pass:", ok); print("every control detected:", alld)
print("AUDIT_LEMMAS_COMPLETE")
