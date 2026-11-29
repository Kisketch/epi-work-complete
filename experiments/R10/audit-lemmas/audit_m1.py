# Material 1 (T1/T2) + self-contained effective bound for |X+Ye|. Category 4 only.
from fractions import Fraction as Fr
from math import factorial, gcd
from itertools import product

def e_enclosure(K):                       # s < e < s + 2/(K+1)!
    s = sum(Fr(1, factorial(i)) for i in range(K+1))
    return s, s + Fr(2, factorial(K+1))
elo, ehi = e_enclosure(60)

# (a) recurrence data P_j, Q_j; det = +-2
P, Q = [1, 3], [1, 1]
J = 40
for j in range(1, J):
    P.append((4*j+2)*P[j]+P[j-1]); Q.append((4*j+2)*Q[j]+Q[j-1])
dets = [P[j]*Q[j-1]-P[j-1]*Q[j] for j in range(1, J+1)]
print("(a) |det|=2 for j=1..%d:" % J, all(abs(x) == 2 for x in dets))

# (b) polynomial identity f_{j+1}'' = f_{j-1} - (4j+2) f_j, f_j=(x(1-x))^j/j!
def mul(a, b):
    r = [Fr(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for k, y in enumerate(b): r[i+k] += x*y
    return r
def f(j):
    r = [Fr(1)]
    for _ in range(j): r = mul(r, [0, Fr(1), Fr(-1)])
    return [x/factorial(j) for x in r]
def d(a): return [k*a[k] for k in range(1, len(a))]
def comb(a, b, s):
    n = max(len(a), len(b)); a = a+[Fr(0)]*(n-len(a)); b = b+[Fr(0)]*(n-len(b))
    r = [x+s*y for x, y in zip(a, b)]
    while r and r[-1] == 0: r.pop()
    return r
def chk(shift):
    return [comb(d(d(f(j+1))), comb(f(j-1), f(j), -(4*j+shift)), -1) == [] for j in range(1, 21)]
print("(b) identity j=1..20:", all(chk(2)), "| NEG shift 4j+3 fails:", not any(chk(3)))

# (c) explicit bound: J_j=|Q_j e-P_j|; j minimal with |Y|J_j<=1/2; claim |X+Ye| >= 1/(8(4j+3)|Y|)
def iabs(lo, hi): return (max(lo, -hi, 0), max(abs(lo), abs(hi)))
Jlo, Jhi = [], []
for j in range(12):
    l, h = iabs(Q[j]*elo-P[j], Q[j]*ehi-P[j]); Jlo.append(l); Jhi.append(h)
ok = True; neg = 0; worst = None
for Y in range(1, 20001):
    j = 0
    while not Y*Jhi[j] <= Fr(1, 2):
        assert Y*Jlo[j] > Fr(1, 2)        # decision is rigorous
        j += 1
    c = (Y*elo + Fr(1, 2)).__floor__()
    X = -c
    L = iabs(X+Y*elo, X+Y*ehi)[0]
    if not L >= Fr(1, 8*(4*j+3)*Y): ok = False
    if not L >= Fr(1, 2*Y): neg += 1
print("(c) bound verified for Y=1..20000 (nearest X):", ok, "| NEG bound 1/(2Y) violated by", neg, "values of Y")

# (d) T2: image map and kernel
def img(A, B, C, a, b): return (b*A+a*C, b*(B-C))
def para(u, v): return all(u[i]*v[j] == u[j]*v[i] for i, j in ((0,1),(0,2),(1,2)))
good = True; negk = 0; n = 0
for a, b in ((86, 15), (-3, 2), (0, 1), (6, 4), (5, 1)):
    for v in product(range(-12, 13), repeat=3):
        n += 1
        inker = img(*v, a, b) == (0, 0)
        if inker != para(v, (-a, b, b)): good = False
        if inker != para(v, (a, b, b)): negk += 1
print("(d) kernel == span(-a,b,b) on", n, "vectors:", good, "| NEG span(a,b,b) mismatches:", negk)
# identity b*Lambda = (bA+aC)+b(B-C)e, checked as polynomial in e (two rational test points suffice for degree 1)
bad = 0; badneg = 0
for a, b in ((86, 15), (-3, 2), (7, 5)):
    for v in product(range(-4, 5), repeat=3):
        for E in (Fr(19, 7), Fr(-5, 3)):
            A, B, C = v; X, Yc = img(A, B, C, a, b)
            lhs = b*(A + B*E + C*(Fr(a, b)-E))
            bad += lhs != X + Yc*E
            badneg += lhs != X + b*(B+C)*E
print("(d') identity failures:", bad, "| NEG with B+C failures:", badneg)
# (e) image with zero e-coefficient: not covered by irr(e)=2 itself, only by |X|>=1
print("(e) example of nonzero image with Y=0:", img(1, 1, 1, 86, 15))
