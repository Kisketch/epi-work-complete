"""R10-lemmas 2.1 节极小点构造的有限检验（类别 4；不能代替证明）。
用法（在仓库根目录）：python3 experiments/R10/proof-lemmas/check_t2_records.py
用 mpmath 高精度浮点（60 位），不是区间算术。NC = 负对照：应检出至少一次失败。
只检查 R<=RMAX；不检验极限、P1 或“从某个 k 起 |Lambda|<=H^{-1-eps}”。
"""
import mpmath as mp

mp.mp.dps = 60
RMAX = 300
E, PI = mp.e, mp.pi


def best(B, C):
    x = B * E + C * PI
    A = -int(mp.nint(x))
    return abs(A + x), (A, B, C)


lam, lam_v = [None] * (RMAX + 1), [None] * (RMAX + 1)
cur, curv = mp.inf, None
for R in range(1, RMAX + 1):
    # max(|B|,|C|)=R 的 (B,C)，只取每对 +-v 中的一个
    cand = [(R, C) for C in range(-R, R + 1)] + [(B, R) for B in range(-R + 1, R)]
    for B, C in cand:
        d, v = best(B, C)
        if d < cur:
            cur, curv = d, v
    lam[R], lam_v[R] = cur, curv

bad = sum(lam[R] > mp.mpf(1) / (R + 1) ** 2 for R in range(1, RMAX + 1))
nc1 = sum(lam[R] > mp.mpf(1) / (8 * (R + 1) ** 2) for R in range(1, RMAX + 1))
print(f"lambda(R)<=1/(R+1)^2, 1<=R<={RMAX}: 不满足 {bad} / 检验 {RMAX}")
print(f"NC lambda(R)<=1/(8(R+1)^2): 不满足 {nc1} / 检验 {RMAX}")

rec = [1]
for R in range(2, RMAX + 1):
    if lam[R] < lam[rec[-1]]:
        rec.append(R)
print("记录值 R_k:", rec)
print("v_k:", [lam_v[R] for R in rec])

nu_bad = dep = b1 = b2 = hbad = nc2 = nc3 = 0
for R in rec:
    v = lam_v[R]
    nu_bad += max(abs(v[1]), abs(v[2])) != R
for k in range(len(rec) - 1):
    r, s = rec[k], rec[k + 1]
    v, w = lam_v[r], lam_v[s]
    cross = (v[1] * w[2] - v[2] * w[1], v[2] * w[0] - v[0] * w[2], v[0] * w[1] - v[1] * w[0])
    dep += cross == (0, 0, 0)
    b1 += lam[r] > mp.mpf(1) / s ** 2
    b2 += lam[s] > mp.mpf(1) / s ** 2
    H = (1 + E + PI) * s
    hbad += max(map(abs, v)) > H or max(map(abs, w)) > H
    nc2 += max(map(abs, w)) > s                      # 漏掉常数项的大小
    nc3 += lam[r] > mp.mpf(1) / s ** 3
n = len(rec) - 1
print(f"max(|B|,|C|)(v_k)=R_k: 不满足 {nu_bad} / 检验 {len(rec)}")
print(f"相邻 v_k, v_(k+1) 线性相关的对数: {dep} / 检验 {n}（没有单独的负对照）")
print(f"|Lambda(v_k)|<=R_(k+1)^-2: 不满足 {b1} / 检验 {n}")
print(f"|Lambda(v_(k+1))|<=R_(k+1)^-2: 不满足 {b2} / 检验 {n}")
print(f"h(v_k),h(v_(k+1))<=(1+e+pi)R_(k+1): 不满足 {hbad} / 检验 {n}")
print(f"NC h(v_(k+1))<=R_(k+1): 不满足 {nc2} / 检验 {n}")
print(f"NC |Lambda(v_k)|<=R_(k+1)^-3: 不满足 {nc3} / 检验 {n}")
