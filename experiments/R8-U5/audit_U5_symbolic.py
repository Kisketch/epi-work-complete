#!/usr/bin/env python3
"""R8-U5 Step 4 audit (skeptic), part 1: exact symbolic identities + statement diff.
Only the stdlib. Polynomials over Q; a rational-function identity is tested by
cross-multiplication. EVERY identity has a deliberately wrong mutant that must be rejected."""
from fractions import Fraction as F
import sys, pathlib
ROOT = pathlib.Path(__file__).resolve().parents[2]
fails = 0; nid = 0; nneg = 0

class P:
    __slots__ = ("d",)
    def __init__(s, d=None): s.d = {k: v for k, v in (d or {}).items() if v != 0}
    @staticmethod
    def c(x): return x if isinstance(x, P) else P({(): F(x)})
    def __add__(s, o):
        o = P.c(o); r = dict(s.d)
        for k, v in o.d.items(): r[k] = r.get(k, 0) + v
        return P(r)
    __radd__ = __add__
    def __neg__(s): return P({k: -v for k, v in s.d.items()})
    def __sub__(s, o): return s + (-P.c(o))
    def __rsub__(s, o): return P.c(o) - s
    def __mul__(s, o):
        o = P.c(o); r = {}
        for k1, v1 in s.d.items():
            for k2, v2 in o.d.items():
                m = dict(k1)
                for a, b in k2: m[a] = m.get(a, 0) + b
                k = tuple(sorted(m.items())); r[k] = r.get(k, 0) + v1 * v2
        return P(r)
    __rmul__ = __mul__
    def zero(s): return not s.d

class R:  # rational function num/den
    def __init__(s, n, d=1): s.n, s.d = P.c(n), P.c(d); assert not s.d.zero()
    @staticmethod
    def c(x): return x if isinstance(x, R) else R(x)
    def __add__(s, o): o = R.c(o); return R(s.n*o.d + o.n*s.d, s.d*o.d)
    __radd__ = __add__
    def __neg__(s): return R(-s.n, s.d)
    def __sub__(s, o): return s + (-R.c(o))
    def __rsub__(s, o): return R.c(o) - s
    def __mul__(s, o): o = R.c(o); return R(s.n*o.n, s.d*o.d)
    __rmul__ = __mul__
    def __truediv__(s, o): o = R.c(o); return R(s.n*o.d, s.d*o.n)
    def __rtruediv__(s, o): return R.c(o) / s
    def __eq__(s, o): o = R.c(o); return (s.n*o.d - o.n*s.d).zero()
def V(*names): return [R(P({((n, 1),): F(1)})) for n in names]

def ident(name, lhs, rhs, bad):
    global fails, nid, nneg
    ok = (lhs == rhs); neg = not (lhs == bad)
    nid += 1; nneg += 1
    if not ok or not neg: fails += 1
    print(f"  [{'ok' if ok else 'FAIL'}] {name} ; mutant {'rejected' if neg else 'ACCEPTED(!)'}")
def check(name, cond):
    global fails
    if not cond: fails += 1
    print(f"  [{'ok' if cond else 'FAIL'}] {name}")

print("A. statement: PLAN_GRAPH R8-U5 bullet head vs proofs/R8-U5.md lines 7-9")
pg = (ROOT/"PLAN_GRAPH.md").read_text(encoding="utf-8").splitlines()
pf = (ROOT/"proofs/R8-U5.md").read_text(encoding="utf-8").splitlines()
i0 = next(i for i, l in enumerate(pg) if l.startswith("- **R8-U5（一致下界猜想"))
pgt = [l.strip() for l in pg[i0:i0+3]]
pft = [l[2:].strip() for l in pf[6:9]]
check("3 statement lines identical (after removing '> ' and indentation)", pgt == pft)
check("negative control: a changed constant is detected", pgt != [l.replace("sqrt3", "sqrt2") for l in pft])

print("B. step 1 (theta formulas) : q_n,q_{n-1},e_n,e_{n+1},a free; q_{n+1}=a q_n+q_{n-1}, e_{n-1}=a e_n+e_{n+1}")
a, q, qm, e, ep = V("a", "q", "qm", "e", "ep")
qp = a*q + qm; em = a*e + ep
x, v = ep/e, qm/q; W = q*ep + qp*e           # (2) says W = 1
ident("theta_n = W/(a+x+v)", q*e, W/(a+x+v), W/(a+x-v))
ident("theta_{n+1}=x(a+v)theta_n", qp*ep, x*(a+v)*q*e, x*(a+x)*q*e)
ident("theta_{n-1}=v(a+x)theta_n", qm*em, v*(a+x)*q*e, v*(a+v)*q*e)
ident("W_n = W_{n-1} (so (2) propagates)", q*ep + qp*e, qm*e + q*em, qm*e - q*em)

print("C. steps 4-6, x,v,a free")
x, v, a = V("x", "v", "a"); s = x + v
S = (v*(a+x) + a + x*(a+v))/(a+x+v)
ident("(4) S_n", S, (a + a*s + 2*x*v)/(a+s), (a + a*s + x*v)/(a+s))
th1 = 1/(1+s); S1 = (v*(1+x) + 1 + x*(1+v))*th1
ident("step5: 5/3-S_n", F(5,3)-S1, (2*(1-x*v)+2*(x-x*v)+2*(v-x*v))/(3*(1+s)),
      (2*(1-x*v)+2*(x-x*v)-2*(v-x*v))/(3*(1+s)))
th = 1/(2+s); S2 = (v*(2+x) + 2 + x*(2+v))*th
ident("6.1: 12/7-S_n", F(12,7)-S2, (10-2*x-2*v-14*x*v)/(7*(2+s)), (10-2*x-2*v-7*x*v)/(7*(2+s)))
ident("[indep] S_n(a=2) = harmonic mean of 1+x,1+v", S2, 2/(1/(1+x)+1/(1+v)), 2/(1/(1+x)+1/v))
check("[indep] harmonic mean is increasing in x,v; value at (1/2,1) is 12/7",
      F(2)/(1/F(3,2)+1/F(2)) == F(12,7) and F(2)/(1/F(3,2)+1/F(2)) != F(11,7))
Sp = (4 + (3+v)*(1-x) + (1-v)*(3+x))*th
ident("6.3: S'_n", Sp, (10-2*s-2*x*v)*th, (10-2*s+2*x*v)*th)
ident("(5) S_n+S'_n = 12/(2+s)", S2+Sp, 12*th, 10*th)
ident("6.4: (2+s)/2 - S_n = (x-v)^2/(2(2+s))", (2+s)/2 - S2, (x-v)*(x-v)*th/2, (x-v)*(x-v)*th)
ident("[indep cert] 3 - S_n(S_n+S'_n)/2 = 3(x-v)^2/(2+s)^2", 3 - S2*(S2+Sp)/2,
      3*(x-v)*(x-v)*th*th, 3*(x+v)*(x+v)*th*th)
ym2, y0, yp2, yp1, ym1 = V("ym2", "y0", "yp2", "yp1", "ym1")
ident("6.3: m_n = y_{n+2}+y_{n-2}-4y_n  (y_{n+2}=y_{n+1}+y_n, y_{n-2}=y_n-y_{n-1})",
      yp1-2*y0-ym1, (yp1+y0)+(y0-ym1)-4*y0, (yp1+y0)+(y0-ym1)-3*y0)

print("D. step 7, both parities of i")
for sg in (1, -1):                            # sg = (-1)^i
    a, q, qm, e, ep, yi, yp, ym = V("a","q","qm","e","ep","yi","yp","ym")
    qp = a*q + qm; em = a*e + ep; W = q*ep + qp*e
    Pi = e*yp + ep*yi; Qi = sg*(qp*yi - q*yp)
    Pm = em*yi + e*ym; Qm = -sg*(q*ym - qm*yi)
    m = yp - a*yi - ym
    ident(f"(7) t=i   sg={sg:+d}  (times W, (2): W=1)", Pi*q + Qi*(sg*e), W*yi, -W*yi)
    ident(f"(7) t=i+1 sg={sg:+d}", Pi*qp + Qi*(-sg*ep), W*yp, W*yi)
    ident(f"(8) P jump sg={sg:+d}", Pi-Pm, m*e, -m*e)
    ident(f"(8) Q jump sg={sg:+d}", Qi-Qm, -sg*m*q, sg*m*q)
for sn in (1, -1):
  for sj in (1, -1):
    for sk in (1, -1):
        G, H, en, qn, er, qr, ql, el = V("G","H","en","qn","er","qr","ql","el")
        # definitions: P_n = G e_n ; (-1)^n Q_{n-1} = H q_n ; jumps with m_n = 1
        Pn = G*en; Qnm = sn*H*qn; Pnm = Pn - en; Qn = Qnm - sn*qn
        rho, sig, rhop, sigp = er/en, qn/qr, ql/qn, en/el
        zn = (Pn*qn + Qn*(sn*en))/(qn*en)
        zr = (Pn*qr + Qn*(sn*sj*er))/(qr*er)
        zl = (Pnm*ql + Qnm*(sn*sk*el))/(ql*el)
        t = f"(sn,sj,sk)=({sn:+d},{sj:+d},{sk:+d})"
        ident("(11) "+t, zn, G+H-1, G+H+1)
        ident("(12) "+t, G, rho*(zr + sj*(1-H)*sig), rho*(zr - sj*(1-H)*sig))
        ident("(13) "+t, H, rhop*(sk*zl + sk*(1-G)*sigp), rhop*(sk*zl - sk*(1-G)*sigp))

print("E. [independent of 7.4-7.6] exact three-point minimum for step 7")
# F_n=G+H-1, F_r=rho z_r=G+pH-p, F_l=(-1)^k rho' z_l=qG+H-q; p=(-1)^j rho sig, q=(-1)^k rho' sig'
p, q, G, H, rh, rp = V("p","q","G","H","rh","rp")
Fn, Fr, Fl = G+H-1, G+p*H-p, q*G+H-q
ident("elimination: (1-pq)F_n-(1-q)F_r-(1-p)F_l = -(1-p)(1-q)",
      (1-p*q)*Fn - (1-q)*Fr - (1-p)*Fl, -(1-p)*(1-q), (1-p)*(1-q))
ident("((1-pq)+rho(1-q)+rho'(1-p))/((1-p)(1-q)) = (1+rho)/(1-p)+(1+rho')/(1-q)-1",
      ((1-p*q)+rh*(1-q)+rp*(1-p))/((1-p)*(1-q)), (1+rh)/(1-p)+(1+rp)/(1-q)-1,
      (1+rh)/(1-p)+(1+rp)/(1-q)+1)
print("   => for |p|,|q|<1: 1 <= t*((1+rho)/(1-p)+(1+rho')/(1-q)-1).")
print("   j=1: p<0, rho<=1/3 => term <= 4/3.  j>=2: rho<=1/4, p<=1/16 => term <= (5/4)/(15/16) = 4/3.")
check("(5/4)/(15/16) = 4/3, 4/3+4/3-1 = 5/3, so t >= 3/5",
      F(5,4)/F(15,16) == F(4,3) and 1/(2*F(4,3)-1) == F(3,5))
check("negative control: j>=2 with rho,sigma<=1/3 would give 3/2 > 4/3",
      F(4,3)/F(8,9) == F(3,2) and F(3,2) > F(4,3))

print("F. constants: 3*tau^2<1 gives (c*tau)^2 < c^2/3")
for c, b in ((F(3), F(2)), (F(5,3), F(1)), (F(12,7), F(1))):
    check(f"({c})^2/3 = {c*c/3} < ({b})^2", c*c/3 < b*b)
check("25/9/3=25/27, 144/49/3=144/147; 8M<=3tau+1<3", F(25,27) == F(5,3)**2/3 and F(144,147) == F(12,7)**2/3)
check("negative control: 7/4 in place of 12/7 fails", not (F(7,4)**2/3 < 1))
check("1/3 < (3/5)^2", F(1,3) < F(9,25))

print("G. critical point in Q(sqrt3): pairs (u,w) = u+w*sqrt3")
def mul(a, b): return (a[0]*b[0]+3*a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def inv(a): n = a[0]**2-3*a[1]**2; return (a[0]/n, -a[1]/n)
X = (F(-1), F(1))                             # x=v=sqrt3-1
add = lambda a, b: (a[0]+b[0], a[1]+b[1]); sc = lambda c, a: (c*a[0], c*a[1])
ss = sc(2, X); xv = mul(X, X); den = inv(add((F(2), F(0)), ss))
Sc = mul(add(add((F(2), F(0)), sc(2, ss)), sc(2, xv)), den)
Spc = mul(add(add((F(10), F(0)), sc(-2, ss)), sc(-2, xv)), den)
check(f"x=v=sqrt3-1: S_n = S'_n = sqrt3 exactly (got {Sc}, {Spc})", Sc == Spc == (0, 1))
# x=v & S=S' <=> x^2+2x-2=0; only root in (0,1] is sqrt3-1
x1, = V("x")
ident("x=v: S'-S = -4(x^2+2x-2)/(2+2x)", (10-4*x1-2*x1*x1)/(2+2*x1)-(2+4*x1+2*x1*x1)/(2+2*x1),
      -4*(x1*x1+2*x1-2)/(2+2*x1), -4*(x1*x1+2*x1-1)/(2+2*x1))
print(f"identities={nid}, mutants rejected where required={nneg}, failures={fails}")
print("AUDIT_U5_SYMBOLIC DONE", "ALL PASS" if fails == 0 else "FAILURES PRESENT")
sys.exit(fails != 0)
