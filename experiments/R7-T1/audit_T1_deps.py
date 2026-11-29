"""R7-T1 Step 4 审计：(A) 陈述逐字比对；(B) R6-S7 步 0-2、推论 2 的独立有限核对。
类别 4。全部精确整数/有理数。nu(W) 按 PLAN_GRAPH S.1 的图定义直接算（阈值 + 强连通分量），不使用推论 2。
运行: python3 audit_T1_deps.py > audit_T1_deps.out"""
import os, itertools
from fractions import Fraction as F
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
pg = open(os.path.join(ROOT, 'PLAN_GRAPH.md'), encoding='utf8').read().split('\n')
pf = open(os.path.join(ROOT, 'proofs', 'R7-T1.md'), encoding='utf8').read().split('\n')
src = [l for l in pg if l.startswith('- **R7-T1（间隙猜想')]
assert len(src) == 1
k = pg.index(src[0]); want = [pg[k], pg[k+1]]
got = [l[2:] for l in pf if l.startswith('> - **R7-T1') or l.startswith('>   - **阈值来源')]
print('(A) 逐字一致:', got == want, '行数', len(got))
assert got == want

def cont(x):                       # S.1 右递推，长度 0 为 1
    a, b = 0, 1                    # K(长度 -1), K(长度 0)
    for w in x: a, b = b, w*b + a
    return b
def cc(W):
    """c_j, c'_j, 0<=j<=l+1，逐个按定义重算（不用 (R)(L)）"""
    l = len(W)
    c = [0] + [cont(W[:j-1]) for j in range(1, l+2)]
    cp = [cont(W[j:]) for j in range(0, l+1)] + [0]
    return c, cp
def dK(x, K): x %= K; return min(x, K-x)
def vert(r, W, c, cp, K):
    return max([F(dK(c[i]*r, K), c[i]*cp[i]) for i in range(1, len(W)+1)], default=F(0))

def has_nontrivial_cycle(K, vc, sig, tau):
    """代价 <= tau 的子图中是否有不全由平凡环组成的闭途径"""
    V = [r for r in range(K) if vc[r] <= tau]
    Vs = set(V)
    if 0 in Vs and tau >= 1: return True          # 0 处 t=±1 的自环
    adj = {r: [s for s in V if F(dK(s - sig*r, K), K) <= tau] for r in V}
    for r in V:                                   # 自环
        if r != 0 and r in adj[r]: return True
    # 去掉平凡自环后找有向圈（Kahn 拓扑排序）
    indeg = {r: 0 for r in V}
    for r in V:
        for s in adj[r]:
            if s != r: indeg[s] += 1
    st = [r for r in V if indeg[r] == 0]; seen = 0
    while st:
        r = st.pop(); seen += 1
        for s in adj[r]:
            if s != r:
                indeg[s] -= 1
                if indeg[s] == 0: st.append(s)
    return seen < len(V)

def nu_direct(W):
    c, cp = cc(W); K = c[-1]; l = len(W)
    sig = c[l] if l >= 1 else 1
    vc = [vert(r, W, c, cp, K) for r in range(K)]
    cand = sorted(set([x for x in vc if x <= 1] + [F(d, K) for d in range(K//2+1)] + [F(1)]))
    lo, hi = 0, len(cand)-1                        # 单调，二分
    while lo < hi:
        m = (lo+hi)//2
        if has_nontrivial_cycle(K, vc, sig, cand[m]): hi = m
        else: lo = m+1
    return cand[lo], (min(vc[1:]) if K >= 2 else None), K

ident = 0; words = 0; k1 = []; mn = None; by_len = {}
for l in range(0, 7):
    for W in itertools.product(range(1, 6), repeat=l):
        c, cp = cc(W); K = c[-1]
        assert c[1] == 1 and cp[0] == K and cp[l] == 1
        assert all(x >= 1 for x in c[1:]) and all(x >= 1 for x in cp[:l+1])
        for j in range(1, l+1):
            assert c[j+1] == W[j-1]*c[j] + c[j-1]; assert cp[j-1] == W[j-1]*cp[j] + cp[j+1]; ident += 2
        for j in range(0, l+1):
            assert c[j+1]*cp[j] + c[j]*cp[j+1] == K; ident += 1
print('(B1) (N)(R)(L)(Sp) 从定义核对通过，(R)+(L)+(Sp) 等式数', ident)
for l in range(0, 8):
    for W in itertools.product(range(1, 6), repeat=l):
        c, cp = cc(W); K = c[-1]
        if K > 45: continue
        nu, ms, K = nu_direct(W); words += 1; by_len[l] = by_len.get(l, 0)+1
        if K == 1: k1.append(W); assert nu == 1
        else: assert nu == min(F(1), ms), (W, nu, ms)
        assert nu > F(2, 3)
        if mn is None or nu < mn[0]: mn = (nu, W, K)
print('(B2) 图定义直接算 nu: 词数', words, '按长度', by_len, '; nu==min(1,m*) 全部成立; K=1 的词', k1)
print('     最小 nu', mn, '; 全部 nu > 2/3')
for W in [(), (1,), (1,1), (5,1,5), (5,1,1,1,5)]:
    print('     nu', W, nu_direct(W))
