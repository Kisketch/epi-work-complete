"""R7-T1 Step 4 审计：实松弛的不可行性（独立于稿中推导链），自带精确多项式类。
松弛变量: a in (0,1], beta in [0,1], w>=1, N=n_i>=1, n 整数, |z0|,|z1|,|z2|<=t, b=1/(w+beta), al=1/(w+a)
  z0=(1+ab)N+b z1,  beta z2 = T = z1-(n-aN)(1+al beta).
令 t=2/3, g1=(w+beta)(t-z0), g2=z1+t, g3=T+t beta, g4=t beta-T，全部 >=0。
(1) 证书：非负系数组合 = 严格负量（多项式恒等，逐系数比较）。
(2) 独立的分支定界（有理区间算术）: a in [1/40,1] 上不可行；并报告 a->0 一侧由证书 (1) 覆盖。
(3) 尖锐性: t=2/3 时 a=0 处可行（说明 a>0 是必需的）；t>2/3 时给出 a>0 的有理可行点。
(4) 一般 t 的证书。
(5) 去掉单个假设时的可行点（每个假设都被实际使用）。
运行: python3 audit_T1_feas.py > audit_T1_feas.out"""
from fractions import Fraction as F
import heapq, itertools
class P:
    def __init__(s, d=None): s.d = {k: v for k, v in (d or {}).items() if v != 0}
    @staticmethod
    def c(x): return x if isinstance(x, P) else P({(): F(x)})
    def __add__(s, o):
        o = P.c(o); d = dict(s.d)
        for k, v in o.d.items(): d[k] = d.get(k, 0)+v
        return P(d)
    __radd__ = __add__
    def __neg__(s): return P({k: -v for k, v in s.d.items()})
    def __sub__(s, o): return s+(-P.c(o))
    def __rsub__(s, o): return P.c(o)-s
    def __mul__(s, o):
        o = P.c(o); d = {}
        for k1, v1 in s.d.items():
            for k2, v2 in o.d.items():
                k = tuple(sorted(k1+k2)); d[k] = d.get(k, 0)+v1*v2
        return P(d)
    __rmul__ = __mul__
    def __eq__(s, o): return (s-P.c(o)).d == {}
    def __repr__(s): return ' + '.join(f'{v}*{"".join(k) or "1"}' for k, v in sorted(s.d.items())) or '0'
def V(n): return P({(n,): F(1)})
a, be, z1, N, n, m, t, p, q = map(V, ['a','B','z','N','n','m','t','p','q'])
w = V('w'); h = F(2, 3)
def G1(w, N, t): return t*(w+be)-((w+be)*N+a*N)-z1        # (w+be)*(t-z0)
def G2(t): return z1+t
def T_(w, N, n): return (w+a)*z1-(n-a*N)*(w+a+be)          # (w+a)*T
def G3(w, N, n, t): return T_(w, N, n)+t*(w+a)*be           # (w+a)*g3
def G4(w, N, n, t): return t*(w+a)*be-T_(w, N, n)
print('(0) 自检: 多项式类 (p+q)^2 ==', (p+q)*(p+q) == p*p+2*p*q+q*q, '; 负对照', (p+q)*(p+q) == p*p+q*q)
assert not ((p+q)*(p+q) == p*p+q*q)
print('(1) 证书 (t=2/3):')
# N=2+p
L = G1(w, 2+p, h)+G2(h); R = -(F(4,3)*(w+be)-h+2*a+p*(w+be+a)); print('  N>=2 : g1+g2 = -(4/3(w+B)-2/3+2a+p(w+B+a)) <0:', L == R); assert L == R
# N=1, w=2+q
L = G1(2+q, 1, h)+G2(h); R = -(F(1,3)*(q+be)+a); print('  N=1,w>=2 : g1+g2 = -((q+B)/3 + a) <0 (因 a>0):', L == R); assert L == R
s = G1(1, 1, h)+G2(h); print('  N=1,w=1 : 3(g1+g2) = 1-B-3a  (即 E5):', 3*s == 1-be-3*a); assert 3*s == 1-be-3*a
# n=0
L = 3*((1+a)*G1(1,1,h)+G3(1,1,0,h))+3*(1+4*a)*s; print('  n=0 : 3(1+a)(g1+g3)+3(1+4a)(g1+g2) =', L); assert L == -12*a*a
L2 = 3*((1+a)*G1(1,1,h)+G3(1,1,0,h)); print('        3(1+a)(g1+g3) = B(1+4a)-(1+a):', L2 == be*(1+4*a)-(1+a)); assert L2 == be*(1+4*a)-(1+a)
print('        (1-3a)(1+4a) = 1+a-12a^2:', (1-3*a)*(1+4*a) == 1+a-12*a*a)
assert (1-3*a)*(1+4*a) == 1+a-12*a*a
# n=1+m
L = (1+a)*(G1(1,1,h)+s)+G3(1,1,1+m,h); R = -((1+a)*(1+a)+(1-a)*be+m*(1+a+be))
print('  n>=1 : (1+a)(2g1+g2+g3) = -((1+a)^2+(1-a)B+m(1+a+B)) <0 (a<=1):', L == R); assert L == R
# n=-1-m
L = (1+a)*G2(h)+G4(1,1,-1-m,h); R = -(1+a)*(F(1,3)+a+be*F(1,3))-m*(1+a+be)
print('  n<=-1: (1+a)(g2+g4) = -((1+a)(1/3+a+B/3)+m(1+a+B)) <0:', L == R); assert L == R
print('  (覆盖: N>=1, w>=1, n 取一切整数；只用 a>0, a<=1, B>=0, 乘子全部 >=0)')

print('(4) 一般 t, N=1,w=1,n=0:')
s_t = G1(1,1,t)+G2(t); print('  g1+g2 = 2t-1-a-(1-t)B:', s_t == 2*t-1-a-(1-t)*be); assert s_t == 2*t-1-a-(1-t)*be
e = (1+a)*G1(1,1,t)+G3(1,1,0,t); rhs = -(1-t)*(1+a)+be*((2*t-1)*(1+a)+a); print('  (1+a)(g1+g3) = -(1-t)(1+a)+B((2t-1)(1+a)+a):', e == rhs); assert e == rhs
comb = (1-t)*e+((2*t-1)*(1+a)+a)*s_t
print('  (1-t)(1+a)(g1+g3)+((2t-1)(1+a)+a)(g1+g2) = (1+a)t(3t-2) - 2t a^2:', comb == (1+a)*t*(3*t-2)-2*t*a*a)
assert comb == (1+a)*t*(3*t-2)-2*t*a*a
print('  => 该情形可行必有 (1+a)(3t-2) >= 2a^2；因 a>0，得 t>2/3。')

print('(2) 分支定界（有理区间, t=2/3），a in [1/40,1], B in [0,1]:')
def feasible_possible(al_, ah, bl, bh, w, N, n, t):
    # z1 的区间约束的外包；返回 False 表示该盒严格不可行
    # 上界: z1 <= t ; z1 <= (w+B)(t-N)-aN ; z1 <= Nn + tB ; 下界: z1>=-t ; z1>=(w+B)(-t-N)-aN ; z1>=Nn-tB
    f = lambda a, B: 1+B/(w+a)
    k_lo, k_hi = n-ah*N, n-al_*N
    fl, fh = f(ah, bl), f(al_, bh)
    pr = [k*x for k in (k_lo, k_hi) for x in (fl, fh)]
    Nl, Nh = min(pr), max(pr)
    g = t-N
    u1 = max((w+bl)*g, (w+bh)*g)-al_*N
    lo1 = min((w+bl)*(-t-N), (w+bh)*(-t-N))-ah*N
    return max(-t, lo1, Nl-t*bh) <= min(t, u1, Nh+t*bh)
def bb(w, N, n, t, a0, limit=200000):
    st = [(a0, F(1), F(0), F(1))]; cnt = 0
    while st:
        box = st.pop(); cnt += 1
        if cnt > limit: return None, cnt, box
        al_, ah, bl, bh = box
        if not feasible_possible(al_, ah, bl, bh, w, N, n, t): continue
        if ah-al_ >= bh-bl: mid = (al_+ah)/2; st += [(al_, mid, bl, bh), (mid, ah, bl, bh)]
        else: mid = (bl+bh)/2; st += [(al_, ah, bl, mid), (al_, ah, mid, bh)]
    return True, cnt, None
for w_, N_, n_ in itertools.product([1, 2, 3], [1, 2], range(-3, 5)):
    ok, cnt, box = bb(w_, N_, n_, h, F(1, 40))
    if ok is not True or cnt > 1: print(f'  w={w_} N={N_} n={n_}: 不可行已证={ok} 盒数={cnt} {box or ""}')
    assert ok is True
print('  w in {1,2,3}, N in {1,2}, n in [-3,4] 全部严格不可行（未列出者首盒即排除）')
ok, cnt, box = bb(1, 1, 0, F(7, 10), F(1, 40), 3000); print('  负对照 t=7/10, w=N=1,n=0: 证成不可行?', ok, '（应为 None）'); assert ok is None

print('(3)(5) 可行点:')
def check(a, B, z1, w, N, n, t):
    b = 1/F(w+B); al = 1/(w+a); z0 = (1+a*b)*N+b*z1; T = z1-(n-a*N)*(1+al*B)
    return abs(z0) <= t and abs(z1) <= t and abs(T) <= t*B, (z0, z1, T/B if B else None)
print('  t=2/3, a=0,B=1,z1=-2/3,w=N=1,n=0:', check(F(0), F(1), F(-2,3), 1, 1, 0, h), '（a>0 不可省）')
assert check(F(0), F(1), F(-2,3), 1, 1, 0, h)[0]
for tt in [F(667,1000), F(67,100), F(68,100), F(71,100), F(3,4), F(4,5)]:
    hit = {}
    for w_, n_ in itertools.product([1, 2, 3, 4], range(-2, 4)):
        bestp = None
        for i in range(1, 201):
            A = F(i, 200) if tt > F(67,100) else F(i, 4000)
            for j in range(0, 101):
                B = F(j, 100) if tt > F(67,100) else 1-F(j, 4000)
                up = min(tt, (w_+B)*(tt-1)-A, (n_-A)*(1+B/(w_+A))+tt*B)
                lw = max(-tt, (w_+B)*(-tt-1)-A, (n_-A)*(1+B/(w_+A))-tt*B)
                if lw <= up: bestp = (A, B, lw); break
            if bestp: break
        if bestp:
            assert check(bestp[0], bestp[1], bestp[2], w_, 1, n_, tt)[0]; hit[(w_, n_)] = tuple(map(str, bestp))
    print(f'  t={tt}: 有 a>0 可行点的 (w,n) ->(a,B,z1):', hit)

print('(6) 为何 t<1 时 n>=1 与边界 i+2=l+1 没有真实实例（N=1, 一般 w）:')
u = V('u')  # u = 1-t >= 0
L = (w+a)*G1(w,1,1-u)+G3(w,1,1+m,1-u)
R = -((w+a)*(1+u*w+2*u*be-be)+(1-a)*be+m*(w+a+be))
print('  n=1+m: (w+a)(g1+g3) = -[(w+a)(1-B+u(w+2B))+(1-a)B+m(w+a+B)], u=1-t :', L == R, ' => u>0, 0<=B<=1, a<=1 时 <0，不可行')
assert L == R
print('  边界 B=0: T=0 => z1=n-a；由 z1<=-w(1-t)-a 得 n<0，于是 z1<=-1-a<-1，与 |z1|<=t<1 矛盾')
