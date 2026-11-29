"""R7-T1 Step 4 审计：对真实数据核对证明的每一步，阈值 2/3 换成参数 t。
对每个 (W, r≢0) 取 t := v(r)（最苛刻的 t）。若 t<1，则证明第 4–8 步的“一般 t 版本”都必须成立：
 S4  i<=l-1
 S6a n_i=1
 E3t -b z1 >= 1-t+ab          E4t b(t-a) >= 1-t
 E5t w+beta <= (t-a)/(1-t)    E6t z1 <= -(w+beta)(1-t)-a
 E7w T = z1-(n-a n_i)(1+al*beta), al=1/(w+a)   (w=w_{i+1})
 E8t |T| <= t beta
 各情形的合并不等式:
  n>=1 : t beta >= (w+beta)(1-t)+a+(n-a)(1+al beta)
  n==0 : (w+beta)(1-t) <= t beta + a al beta
  n<=-1: (a-n)(1+al beta)-t <= t beta   (一般 t 下同样由 z1>=-t 得到)
t>=1 时只核对恒等式 (E0)(E1)(E2)(E7)(E8 的恒等部分)。平局的两种取法都跑。类别 4。
运行: python3 audit_T1_chain.py > audit_T1_chain.out"""
import itertools, sys, random
from fractions import Fraction as F
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')

def cont(x):
    a, b = 0, 1
    for w in x: a, b = b, w*b + a
    return b
def cc(W):
    l = len(W)
    return [0]+[cont(W[:j-1]) for j in range(1, l+2)], [cont(W[j:]) for j in range(l+1)]+[0]

TH = [F(2,3), F(17,25), F(69,100), F(695,1000), F(7,10), F(71,100), F(3,4), F(4,5), F(9,10), F(999,1000)]
def centered(x, K, tie):
    x %= K
    if 2*x == K: return x if tie == 0 else x-K
    return x if 2*x < K else x-K

def run(W, mutate=False):
    c, cp = cc(W); K = c[-1]; l = len(W); S = Counter(); best = None
    if K < 2: return S, best
    w_ = (None,)+tuple(W)
    for r in range(1, K):
        ties = any(2*((c[j]*r) % K) == K for j in range(1, l+1))
        vr = max(F(min((c[j]*r) % K, -(c[j]*r) % K), c[j]*cp[j]) for j in range(1, l+1))
        assert vr > F(2,3), ('COUNTEREXAMPLE', W, r, vr)
        if best is None or vr < best[0]: best = (vr, W, r, K)
        modes = [0] if not ties else [0, 1, 2, 3]
        for mode in modes:
            S['runs'] += 1
            if ties: S['runs_with_tie'] += 1
            rnd = random.Random(1000*r+mode)
            X = [centered(c[j]*r, K, mode if mode < 2 else rnd.randint(0, 1)) for j in range(l+2)]
            assert X[0] == 0 and X[l+1] == 0
            n = [None]*(l+1)
            for j in range(1, l+1):
                num = w_[j]*X[j]+X[j-1]-X[j+1]
                assert num % K == 0; n[j] = num//K
            nz = [j for j in range(1, l+1) if n[j]]
            assert nz; i = nz[0]
            if n[i] < 0:
                X = [-x for x in X]; n = [None]+[-y for y in n[1:]]; S['signflip'] += 1
                # 换号后仍是 -r 的合法中心代表元
                for j in range(l+2):
                    assert (X[j]+c[j]*r) % K == 0 and abs(X[j]) == min((c[j]*r) % K, (-c[j]*r) % K)
            N = n[i]; assert N >= 1
            z = [None]+[F(X[j], c[j]*cp[j]) for j in range(1, l+1)]
            for j in range(i+1): assert X[j] == c[j]*X[1]
            assert c[i]*X[i+1] == c[i+1]*X[i]-K*c[i]*N; S['E1'] += 1
            S['i=1'] += (i == 1)
            if i == l:
                assert z[l] == N and vr >= 1; S['E0(i=l)'] += 1
                continue
            a, b = F(c[i], c[i+1]), F(cp[i+1], cp[i]); w = w_[i+1]; be = F(cp[i+2], cp[i+1])
            assert 0 < a <= 1 and 0 < b <= 1 and 0 <= be <= 1 and 1/b == w+be
            assert z[i] == (1+a*b)*N + b*z[i+1]; S['E2'] += 1
            m = n[i+1]; al = F(c[i+1], c[i+2]); assert al == 1/(w+a)
            T = F(X[i+2], c[i+2]*cp[i+1])
            al_used = F(1) if mutate else al
            if T != z[i+1]-(m-a*N)*(1+al_used*be):
                S['E7_FAIL'] += 1; assert mutate
            else: S['E7'] += 1
            if i+2 <= l: assert T == be*z[i+2]; S['E8 inner'] += 1
            else: assert i+2 == l+1 and T == 0 and be == 0; S['E8 boundary'] += 1
            if be == 1: S['beta=1'] += 1
            if a == 1: S['a=1'] += 1
            if b == 1: S['b=1'] += 1
            if mutate: continue
            t = vr
            # 任意 t（含 t>=1）、任意 N=n_i 的线性版本：使每个分支与边界都有真实实例
            z1 = z[i+1]
            assert -b*z1 >= (1+a*b)*N-t and t*b >= (1+a*b)*N-t
            assert z1 <= (w+be)*(t-N)-a*N and abs(T) <= t*be
            if m >= 1: lab = 'n>=1'
            elif m == 0: lab = 'n=0'
            else: lab = 'n<=-1'
            if m >= 0: assert -t*be <= (w+be)*(t-N)-a*N-(m-a*N)*(1+al*be)   # E6+E7+E8 下界
            else: assert -t+(a*N-m)*(1+al*be) <= t*be                          # z1>=-t + E7 + E8 上界
            S['任意t '+lab] += 1
            if N == 1 and w == 1: S['任意t N=w=1 '+lab] += 1
            if i+2 == l+1:
                S['任意t 边界 i+2=l+1 '+lab] += 1
                assert z1 == m-a*N          # beta=0: T=0
            if t < 1:
                z1 = z[i+1]
                assert N == 1
                assert -b*z1 >= 1-t+a*b
                assert b*(t-a) >= 1-t
                assert w+be <= (t-a)/(1-t)
                assert z1 <= -(w+be)*(1-t)-a
                assert abs(T) <= t*be
                if m >= 1:
                    case = 'n>=1'; assert t*be >= (w+be)*(1-t)+a+(m-a)*(1+al*be)
                elif m == 0:
                    case = 'n=0'; assert (w+be)*(1-t) <= t*be + a*al*be
                else:
                    case = 'n<=-1'; assert (a-m)*(1+al*be)-t <= t*be
                S['t<1 total'] += 1; S['t<1 '+case] += 1; S[f't<1 w_(i+1)={w}'] += 1
                S['t<1 boundary i+2=l+1'] += (i+2 == l+1)
                S['t<1 tie'] += ties
                for th in TH:
                    if t <= th:
                        S[f'inst v<={th}'] += 1
                        S[f'inst v<={th} {case} w={w}'] += 1
    return S, best

def words():
    for l, M, KM in [(1,60,60),(2,14,260),(3,9,260),(4,7,260),(5,6,220),(6,3,200),(7,3,120),(8,2,200)]:
        for W in itertools.product(range(1, M+1), repeat=l):
            if 2 <= cont(W) <= KM: yield W
    # 低值词（由 audit_T1_search 找到，若有）
    try:
        for line in open(__file__.replace('audit_T1_chain.py', 'audit_T1_lowwords.txt')):
            if line.strip(): yield tuple(int(x) for x in line.split())
    except FileNotFoundError: pass

if __name__ == '__main__':
    tot = Counter(); bl = []; cnt = 0
    with Pool() as p:
        for S, b in p.imap_unordered(run, words(), chunksize=20):
            tot.update(S); cnt += 1
            if b: bl.append(b)
    bl = sorted(set(bl))[:12]
    print('词数', cnt)
    for k in sorted(tot): print(f'  {k}: {tot[k]}')
    print('最低的 min_r v(r)：')
    for b in bl: print('  ', b[0], f'~{float(b[0]):.6f}', 'W=', b[1], 'r=', b[2], 'K=', b[3])
    # 负对照：把 E7 中 alpha 改成 1，检验器应报错
    m = Counter()
    for W in itertools.product(range(1, 4), repeat=4): m.update(run(W, True)[0])
    print('负对照（E7 中 alpha->1）: 失败数', m['E7_FAIL'], '仍相等', m['E7']); assert m['E7_FAIL'] > 0
