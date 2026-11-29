"""R9-V1 audit2: exact side checks + negative-control matrix (stdlib only, no floats).
Finite checks only (category 4); they do not replace the proof."""
from fractions import Fraction as F
from math import isqrt, lcm
import sys

# ---------- exact Q(sqrt3): x = a + b*sqrt3 ----------
class Q:
    __slots__ = ("a", "b")
    def __init__(s, a=0, b=0): s.a, s.b = F(a), F(b)
    def __add__(s, o): o = c(o); return Q(s.a+o.a, s.b+o.b)
    def __sub__(s, o): o = c(o); return Q(s.a-o.a, s.b-o.b)
    def __neg__(s): return Q(-s.a, -s.b)
    def __mul__(s, o): o = c(o); return Q(s.a*o.a+3*s.b*o.b, s.a*o.b+s.b*o.a)
    def inv(s):
        n = s.a*s.a-3*s.b*s.b; return Q(s.a/n, -s.b/n)
    def __truediv__(s, o): return s*c(o).inv()
    def __eq__(s, o): o = c(o); return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b))
    def sign(s):
        a, b = s.a, s.b
        if a >= 0 and b >= 0: return int(a > 0 or b > 0)
        if a <= 0 and b <= 0: return -1
        t = a*a-3*b*b            # opposite signs; t != 0
        return (1 if t > 0 else -1) if a > 0 else (1 if t < 0 else -1)
    def __le__(s, o): return (s-o).sign() <= 0
    def __lt__(s, o): return (s-o).sign() < 0
    def abs(s): return -s if s.sign() < 0 else s
    def floor(s):
        d = lcm(s.a.denominator, s.b.denominator)
        A, B = int(s.a*d), int(s.b*d)
        r = isqrt(3*B*B); fb = r if B >= 0 else -r-1
        return (A+fb)//d
def c(x): return x if isinstance(x, Q) else Q(x)
S3, TH, TA = Q(0, 1), Q(2, 1), Q(2, -1)
def pw(x, n):
    r = Q(1)
    for _ in range(n): r = r*x
    return r
def norm(x):
    m = x.floor(); lo, hi = x-m, Q(m+1)-x
    return lo if lo <= hi else hi
def rnorm(r):
    f = r-(r.numerator//r.denominator); return min(f, 1-f)
def isint(q): return q.denominator == 1
def in_lam(x): return isint(x.a) and isint(x.b)

# ---------- ground truth: integer sqrt CF algorithm (independent of (4.1)) ----------
N = 420
def true_cf(n):
    m, d, a = 0, 1, isqrt(3); out = [a]
    for _ in range(n):
        m = d*a-m; d = (3-m*m)//d; a = (isqrt(3)+m)//d; out.append(a)
    return out
CF = true_cf(N)
p, q = {-1: 1, 0: CF[0]}, {-1: 0, 0: 1}
for n in range(N):
    p[n+1] = CF[n+1]*p[n]+p[n-1]; q[n+1] = CF[n+1]*q[n]+q[n-1]
POW_TH = [Q(1)]; POW_TA = [Q(1)]
for _ in range(N): POW_TH.append(POW_TH[-1]*TH); POW_TA.append(POW_TA[-1]*TA)

BASE = dict(
    cf=lambda n: 1 if n == 0 or n % 2 == 1 else 2,
    shift=1,                              # q_{2k+1}=S_{k+shift}
    sgn54=-1,                             # q_{2k}=q_{2k+1}+sgn*q_{2k-1}
    lim_odd=Q(1)/(Q(2)*S3), lim_even=Q(1)/S3,
    w_odd=F(2), w_even=F(1),              # 1/lim in units of sqrt3
    phi=lambda b: TH*b/(Q(2)*S3),
    coef=F(2), bcoef=F(2), bstrict=False, # units of sqrt3
    norm=norm, rnorm=rnorm,
    beta0=Q(F(1, 2), F(-1, 6)), xirep=Q(F(1, 12), F(1, 12)), xisig=1,
    xiden=Q(2)*S3, stmt_patch=None)

# ---------- samples ----------
GRID = [Q(F(i, 12), F(j, 12)) for i in range(-12, 13) for j in range(-12, 13)]
EXTRA = [Q(F(i, d), F(j, d)) for d in (5, 7, 11) for i in range(d) for j in range(d)]
B0 = Q(F(1, 2), F(-1, 6))
COS = [Q(v, u)+(B0*s) for s in (0, 1, -1) for u in range(-3, 4) for v in range(-3, 4)]
BETAS = list(dict.fromkeys(GRID+EXTRA+COS))
SMALL = BETAS[::17]+COS[::9]

# ---------- exact limsups for beta in Q(sqrt3) ----------
def k_side(b, P):
    """q_n*b = r_n + b.b*(q_n*sqrt3-p_n), r_n=b.a*q_n+b.b*p_n: purely periodic mod 1."""
    d = lcm(b.a.denominator, b.b.denominator)
    odd, even, st0, n = [], [], None, 0
    while True:
        st = (p[n] % d, q[n] % d, p[n+1] % d, q[n+1] % d)
        if n == 0: st0 = st
        elif st == st0: break
        even.append(P["rnorm"](b.a*q[n]+b.b*p[n])); odd.append(P["rnorm"](b.a*q[n+1]+b.b*p[n+1]))
        n += 2
        if n+1 > N: raise RuntimeError("period not closed")
    return max(odd), max(even), n
def l_side(b, P):
    """xi*theta^k = T_k - xi'*tau^k, T_k = trace rational, T_{k+2}=4T_{k+1}-T_k: purely periodic mod 1."""
    xi = P["phi"](b); t0, t1 = 2*xi.a, 2*(xi*TH).a
    f = lambda t: t-(t.numerator//t.denominator)
    s0 = (f(t0), f(t1)); s, vals = s0, []
    for _ in range(5000):
        vals.append(P["rnorm"](s[0])); s = (s[1], f(4*s[1]-s[0]))
        if s == s0: return max(vals)
    raise RuntimeError("period not closed")

# ---------- checks: each returns (valid samples, failures, note) ----------
def k01_verbatim(P):
    st = open("proofs/R9-V1-statement.md", "rb").read()
    pr = open("proofs/R9-V1.md", "rb").read()
    if P["stmt_patch"]: pr = P["stmt_patch"](pr)
    b, e = b"<!-- BEGIN-VERBATIM-STATEMENT -->\n", b"<!-- END-VERBATIM-STATEMENT -->"
    if pr.count(b) != 1 or pr.count(e) != 1: return 1, 1, "markers"
    body = pr.split(b)[1].split(e)[0]
    return len(st), int(body != st), f"bytes copy={len(body)} stmt={len(st)}"
def k02_cf(P):
    return N+1, sum(P["cf"](n) != CF[n] for n in range(N+1)), ""
def k03_closed(P):
    t = bad = 0
    for k in range(200):
        j = k+P["shift"]
        a, b = POW_TH[j], POW_TA[j]
        chk = [(a-b)/(Q(2)*S3) == q[2*k+1], (a+b)/Q(2) == p[2*k+1],
               ((S3+1)*POW_TH[k]+(S3-1)*POW_TA[k])/(Q(2)*S3) == q[2*k],
               ((S3+1)*POW_TH[k]-(S3-1)*POW_TA[k])/Q(2) == p[2*k]]
        t += 4; bad += chk.count(False)
    return t, bad, ""
def k04_rel54(P):
    r = [q[2*k] == q[2*k+1]+P["sgn54"]*q[2*k-1] for k in range(200)]
    return len(r), r.count(False), f"k=0 alone passes={r[0]}"
def k05_delta(P):
    t = bad = 0
    for k in range(100):
        do = Q(q[2*k+1])*(Q(q[2*k+1])*S3-p[2*k+1]).abs()
        de = Q(q[2*k])*(Q(q[2*k])*S3-p[2*k]).abs()
        chk = [do == (Q(1)-POW_TA[2*k+2])/(Q(2)*S3), de == (Q(1)+POW_TA[2*k+1])/S3,
               do.sign() > 0, de.sign() > 0,
               (do-P["lim_odd"]).abs() <= POW_TA[2*k+1], (de-P["lim_even"]).abs() <= POW_TA[2*k+1]]
        t += len(chk); bad += chk.count(False)
    return t, bad, ""
def k06_diff(P):
    t = bad = 0
    for b in SMALL:
        for k in range(25):
            t += 1
            bad += not (Q(q[2*k+1])*b-P["phi"](b)*POW_TH[k] == -(b*POW_TA[k+1])/(Q(2)*S3))
    return t, bad, f"betas={len(SMALL)}"
_cache = {}
def main_data(P):
    key = (P["phi"], P["rnorm"])
    if key not in _cache: _cache[key] = [(b, *k_side(b, P), l_side(b, P)) for b in BETAS]
    return _cache[key]
def k07a_odd(P):
    r = [(P["w_odd"]*o == P["coef"]*L, L) for b, o, e, n, L in main_data(P)]
    return len(r), sum(not x for x, _ in r), f"L>0:{sum(L > 0 for _, L in r)} L=0:{sum(L == 0 for _, L in r)}"
def k07b_even(P):
    bad = eq = eqpos = 0; D = main_data(P)
    for b, o, e, n, L in D:
        lhs, rhs = P["w_even"]*e, P["bcoef"]*L
        eq += lhs == rhs; eqpos += lhs == rhs and L > 0
        bad += not (lhs < rhs if P["bstrict"] else lhs <= rhs)
    return len(D), bad, f"equality:{eq} (with L>0:{eqpos})"
def k07c_full(P):
    D = main_data(P)
    bad = sum(max(P["w_odd"]*o, P["w_even"]*e) != P["coef"]*L for b, o, e, n, L in D)
    lam = [x for x in D if in_lam(x[0])]
    bad += sum(x[1] != 0 or x[2] != 0 or x[4] != 0 for x in lam)
    return len(D), bad, f"Lambda samples:{len(lam)} max n-period:{max(x[3] for x in D)}"
def k08_triangle(P):
    t = bad = 0; nm = P["norm"]
    for b in SMALL:
        for k in range(15):
            t += 1
            bad += not (nm(Q(q[2*k])*b) <= nm(Q(q[2*k+1])*b)+nm(Q(q[2*k-1])*b))
    return t, bad, "includes k=0 (q_{-1}=0)"
def in_xi0(x, P): return in_lam(x*P["xiden"])
def in_xi1(x, s, P): return in_xi0(x-P["xirep"]*(s*P["xisig"]), P)
def k09_d(P):
    r = [(in_xi0(P["phi"](b), P), in_lam(b)) for b in BETAS]
    return len(r), sum(x != y for x, y in r), f"true:{sum(y for _, y in r)} false:{sum(not y for _, y in r)}"
def k10_e_sigma(P):
    t = bad = tr = 0
    for b in BETAS:
        for s in (1, -1):
            y = in_lam(b-P["beta0"]*s); t += 1; tr += y
            bad += in_xi1(P["phi"](b), s, P) != y
    return t, bad, f"true:{tr} false:{t-tr}"
def k11_e_union(P):
    bad = tr = 0
    for b in BETAS:
        y = any(in_lam(b-P["beta0"]*s) for s in (1, -1)); tr += y
        bad += any(in_xi1(P["phi"](b), s, P) for s in (1, -1)) != y
    return len(BETAS), bad, f"true:{tr} false:{len(BETAS)-tr}"
def k12_disjoint(P):
    b0 = P["beta0"]; bad = sum(in_lam(x) for x in (b0, -b0, b0*2)); hit = 0
    for b in BETAS:
        m = [in_lam(b), in_lam(b-b0), in_lam(b+b0)]
        x = P["phi"](b); mx = [in_xi0(x, P), in_xi1(x, 1, P), in_xi1(x, -1, P)]
        hit += any(m); bad += (sum(m) > 1)+(sum(mx) > 1)
    return 3+2*len(BETAS), bad, f"betas in some class:{hit}"
def k13_phib0(P):
    return 1, int(P["phi"](P["beta0"]) != P["xirep"]*P["xisig"]), ""
def k14_unit(P):
    bad = t = 0
    for u in range(-5, 6):
        for v in range(-5, 6):
            t += 2
            bad += TH*Q(v, u) != Q(3*u+2*v, 2*u+v)
            bad += TA*Q(v, u) != Q(2*v-3*u, 2*u-v)
    return t, bad, "includes the basis, so linear identity"
def k15_reduction(P):
    """links the periodic rational values used in k07 to the true exact values."""
    t = bad = 0
    for b in SMALL:
        xi = P["phi"](b); xc = Q(xi.a, -xi.b)
        for n in range(0, 30):
            r = b.a*q[n]+b.b*p[n]
            e1 = (Q(b.b)*(Q(q[n])*S3-p[n])).abs()
            bad += not ((P["norm"](Q(q[n])*b)-P["rnorm"](r)).abs() <= e1)
            T = 2*(xi*POW_TH[n]).a
            bad += not ((P["norm"](xi*POW_TH[n])-P["rnorm"](T)).abs() <= (xc*POW_TA[n]).abs())
            t += 2
    return t, bad, ""
CHECKS = [k01_verbatim, k02_cf, k03_closed, k04_rel54, k05_delta, k06_diff, k07a_odd, k07b_even,
          k07c_full, k08_triangle, k09_d, k10_e_sigma, k11_e_union, k12_disjoint, k13_phib0, k14_unit, k15_reduction]

def flip(pr):
    i = pr.index(b"BEGIN-VERBATIM"); j = pr.index(b"\\le2\\sqrt3", i)
    return pr[:j]+b"\\ge2\\sqrt3"+pr[j+len(b"\\le2\\sqrt3"):]
def frac(x): return x-x.floor()
def rfrac(r): return r-(r.numerator//r.denominator)
MUT = [
 ("M01 copied statement: (b) <= flipped to >= ", dict(stmt_patch=flip)),
 ("M02 partial quotients phase swapped", dict(cf=lambda n: 1 if n == 0 else (2 if n % 2 else 1))),
 ("M03 closed form index off by one (S_k)", dict(shift=0)),
 ("M04 (5.4) wrong sign", dict(sgn54=1)),
 ("M05 even delta limit 1/(2sqrt3), weight 2", dict(lim_even=Q(1)/(Q(2)*S3), w_even=F(2))),
 ("M06 coefficient in (a),(c) sqrt3 not 2sqrt3", dict(coef=F(1))),
 ("M07 phi without theta", dict(phi=lambda b: b/(Q(2)*S3))),
 ("M08 (b) strict <", dict(bstrict=True)),
 ("M09 (b) bound sqrt3*L", dict(bcoef=F(1))),
 ("M10 fractional part instead of ||.||", dict(norm=frac, rnorm=rfrac)),
 ("M11 sigma swapped in Xi_1^sigma", dict(xisig=-1)),
 ("M12 beta0=(3+sqrt3)/6", dict(beta0=Q(F(1, 2), F(1, 6)))),
 ("M13 Xi_0 denominator sqrt3", dict(xiden=S3)),
 ("M14 degenerate beta0=1 in Lambda", dict(beta0=Q(1), xirep=TH/(Q(2)*S3))),
]
NULL = ("N01 null: beta0 -> beta0+2sqrt3 (same coset)", dict(beta0=B0+Q(0, 2)))

def run(P):
    out = []
    for f in CHECKS:
        try: t, bad, note = f(P); out.append((f.__name__, t, bad, note, None))
        except Exception as ex: out.append((f.__name__, 0, 0, "", repr(ex)))
    return out

print("R9-V1 audit2 exact checks; python", sys.version.split()[0])
print(f"beta samples={len(BETAS)} (grid {len(GRID)}, extra {len(EXTRA)}, coset {len(COS)}, deduplicated); small={len(SMALL)}; CF depth={N}")
print("\n== baseline ==")
base = run(BASE); ok = True
for name, t, bad, note, err in base:
    good = err is None and bad == 0 and t > 0
    ok &= good
    print(f"{'PASS' if good else 'FAIL'} {name}: valid={t} failures={bad} {note} {err or ''}")
print("\n== negative controls (an exception is NOT counted as detection) ==")
alld = True
for title, d in MUT+[NULL]:
    res = run({**BASE, **d})
    det = [f"{n}({bad}/{t})" for n, t, bad, _, err in res if err is None and bad]
    errs = [f"{n}:{err}" for n, t, bad, _, err in res if err]
    miss = [n for n, t, bad, _, err in res if err is None and not bad]
    if title.startswith("M"): alld &= bool(det)
    print(f"{title}\n   detected by: {', '.join(det) or 'NONE'}\n   missed by: {', '.join(miss)}\n   errors: {', '.join(errs) or 'none'}")
print("\nbaseline all pass:", ok)
print("every M-control detected by at least one check:", alld)
print("AUDIT_EXACT_COMPLETE")
