# 待审材料（从 PLAN_GRAPH.md 的 R10 节逐字摘录，未改写）

## 材料 1：判据

### R10.0 通行标准

设整系数线性形式 $\Lambda_n=A_n+B_ne+C_n\pi$，$H_n:=\max(|A_n|,|B_n|,|C_n|)$。下面任何一条都足以推出方向 I：

- **(T1)** $B_n=C_n$，$\Lambda_n\ne0$ 对无穷多 $n$ 成立，并且沿这些 $n$ 有 $\Lambda_n\to0$。
- **(T2)** 存在 $\varepsilon>0$ 和无穷多个 $n$，每个 $n$ 有**两个线性无关**的整系数形式，高都不超过 $H_n$（$H_n\to\infty$），绝对值都不超过 $H_n^{-1-\varepsilon}$。理由：若 $e+\pi=a/b$（$b\ge1$），则 $b\Lambda=(bA+aC)+b(B-C)e$。这个映射把形式映到 $1,e$ 的整系数形式，核为 $(-a,b,b)$ 张成的一维空间，所以两个形式中至少有一个的像非零；像的高为 $O(H_n)$，与 $\operatorname{irr}(e)=2$（Paper 1 lem:mue）矛盾。

每个候选都要同时交代四项：分母（整性）、系数大小、余项大小、非零性。只逼近 $e$ 或只逼近 π 的形式不能直接用，见 R10.2 的引理 R10-G。

## 材料 2：R10-A

- **引理 R10-A（strategist 推导，未经 skeptic 复核）**。固定 $z_0=a/b\in\mathbb Q^*$（$b\ge1$），$\beta=1/z_0$，以及常数 $\Gamma>1$、$K\ge1$。设 $G\in\mathbb Q[[z]]$ 满足 $D_m(G)\le\Gamma^{m+1}$（$m\ge0$；$D_m$ 的定义同 M1a）。存在只依赖 $z_0,\Gamma,K$ 的常数 $c$，使下面的结论对一切 $N\ge2$ 成立：设 $P,Q,S\in\mathbb Z[z]$，$Q\not\equiv0$，$d=\deg Q\le KN$，$\lVert Q\rVert_\infty\le\Gamma^N$，$P+Qe^{\beta z}+SG=O(z^M)$，$1\le M\le KN$。若 $M-d\ge cN/\log N$，则 $Q(z_0)=0$，即取值后的形式**不含 $e$**。对 $P,S$ 的次数和系数大小没有限制；把 $SG$ 换成 $\sum_iS_iG_i$（$D_m$ 取这些 $G_i$ 的公分母）时，结论同样成立。
  1. **整性**：记 $q_k=[z^k](Qe^{\beta z})$，$D=D_{M-1}(G)$。当 $k<M$ 时，$q_k=-P_k-[z^k](SG)\in D^{-1}\mathbb Z$。令 $T=\sum_{k<M}q_kz^k$，$L=\max(d,M-1)$，$X=Db^LQ(z_0)$，$Y=-Db^LT(z_0)$，则 $X,Y\in\mathbb Z$。
  2. **余项**：因为 $\beta z_0=1$，$Xe+Y=Db^L\sum_{k\ge M}q_kz_0^k$，且 $|q_kz_0^k|\le\lVert Q\rVert_\infty\sum_{j\le\min(d,k)}|z_0|^j/(k-j)!$。由 $\sum_{i\ge m}1/i!\le e/m!$，记 $E:=Db^L\lVert Q\rVert_\infty(d+1)\max(1,|z_0|)^d$，则（此时 $M>d$）$|X|\le E$，且 $|Xe+Y|\le eE/(M-d)!$。
  3. **非零性**：若 $X\ne0$，由 $\operatorname{irr}(e)=2$ 得 $|Xe+Y|\ge c_\varepsilon|X|^{-1-\varepsilon}\ge c_\varepsilon E^{-1-\varepsilon}$。于是得到**不要求系数为指数级的形式**：
     $$X=0\quad\text{或}\quad(M-d)!\le(e/c_\varepsilon)\,E^{2+\varepsilon}.\tag{R10.1}$$
  4. 在引理的条件下 $\log E=O(N)$，而 $M-d\ge cN/\log N$ 时，对充分大的 $N$ 有 $\log(M-d)!\ge(c/2)N$。取 $c$ 充分大，就排除 $X\ne0$；再增大 $c$，使小的 $N$ 不满足条件（因为 $M-d\le KN$）。

## 材料 3：R10-G

- **引理 R10-G（两个单源形式的合成；strategist 推导，未经 skeptic 复核）**。设 $\Lambda^{(e)}=Be-A$，$\Lambda^{(\pi)}=C\pi-A'$，$B,C\ge1$，$g=\gcd(B,C)$。
  1. 要使两个系数相等，最小的整数乘数是 $C/g$ 和 $B/g$：$\Lambda=\frac Cg\Lambda^{(e)}+\frac Bg\Lambda^{(\pi)}=\frac{BC}g(e+\pi)-\frac{AC+A'B}g$。只用三角不等式证明 $\Lambda\to0$，需要 $\frac Cg|\Lambda^{(e)}|\to0$ 和 $\frac Bg|\Lambda^{(\pi)}|\to0$。
  2. 已知 $|\Lambda^{(e)}|\ge c_\varepsilon B^{-1-\varepsilon}$。若所用的 π 形式只有 $|\Lambda^{(\pi)}|\ge cC^{-\tau}$ 的质量（$0<\tau\le1$），则 $C\ll gB^{1+\varepsilon}$，$B\ll gC^{\tau}$，于是 $g\gg C^{(1-\tau)/2-\varepsilon'}$。因此 $\tau<1$ 时需要**多项式级的公因子**，而目前对 π 形式系数与 $Q_j$ 的公因子没有任何下界。$\tau=1$（连分数级别）时，就归结为 Paper 1 的判据 $ghs/q\to\infty$（prop:signed-round）或 strip 条件（cor:strip-escape），见 B13、B14、D16。
  3. **单靠放大乘数，可以保证小，但不能保证非零**：任取整数 $C$，记 $\eta=\lVert C\pi\rVert>0$，再取 $\omega>0$ 使 $T=\lfloor1/(\omega\eta)\rfloor\ge1$。由 Dirichlet 定理，存在 $1\le t\le T$ 使 $\lVert tCe\rVert\le1/(T+1)<\omega\eta$，同时 $\lVert tC\pi\rVert\le T\eta\le1/\omega$。让 $\eta\to0$，$\omega\to\infty$，且 $\omega\eta\to0$，就得到 $\lVert tC(e+\pi)\rVert\to0$。所以在 T1 中，整性和小都可以免费得到，全部困难在**非零性**。

## 材料 4：C-3

- **C-3 新检查的变体：用 E-函数在无穷远处的极限表示 π**（记录中没有；本轮在本地检索 `Si(z)`、连接常数、Stokes 时，只找到 trial notes 的情形 C）
  - **π 输入（初等）**：令 $F(z)=4\int_0^z\frac{e^{-t}\sin t}t\,dt=4\sum_{k\ge1}\frac{\operatorname{Im}((-1+i)^k)}{k\cdot k!}z^k$。由系数可知，它是 E-函数。由 $\int_0^\infty e^{-t}\frac{\sin t}t\,dt=\frac\pi4$ 得，对每个整数 $N\ge1$，$|\pi-F(N)|\le4e^{-N}/N$。
  - **余项何时非零**：$\pi-F(N)=\dfrac{2\sqrt2\,e^{-N}}N\bigl(\sin(N+\tfrac\pi4)+O(1/N)\bigr)$。在任意两个相邻整数中，至少有一个使 $|\sin(N+\frac\pi4)|\ge\sin\frac12$，所以 $\pi-F(N)\ne0$ 对无穷多个 $N$ 成立。
  - **推论**：若 $e+\pi=a/b$（$b\ge1$），则对每个 $N\ge1$，有 $|a-be-bF(N)|=b|\pi-F(N)|\le4be^{-N}/N$。这里的系数固定，余项是指数级，并且对无穷多个 $N$ 非零。
  - **仍缺的输入**：对每对 $(a,b)$（$b\ge1$），要有无穷多个 $N$ 使
    $$|a-be-bF(N)|>4be^{-N}/N.\tag{R10.2}$$
    (R10.2) 与方向 I **等价**：如果它成立，就与上面的推论矛盾；反过来，若 $e+\pi\ne a/b$，则左边趋于 $|a-b(e+\pi)|>0$，而右边趋于 0。因此它是**类别 3 的等价改写**（B10），不能说成更接近证明。

## 材料 5：R10-H

- **引理 R10-H（M1b 分母部分的推广；strategist 推导，未经 skeptic 复核）**。设 $\beta\in\mathbb Q^*$，$U,S_i\in\mathbb Q(z)$，$U\ne0$，有限个 $G_i\in\mathbb Q[[z]]$ 满足 $\log D_m(G_i)=O(m)$。若 $F=Ue^{\beta z}+\sum_iS_iG_i$ 在 0 处可展开为幂级数，则 $\log D_k(F)\ge k\log k-O(k)$，所以 $\tau(F)=\infty$。
  - 推导：取非零的 $V\in\mathbb Z[z]$ 清去 $U,S_i$ 的分母，则 $VF=Qe^{\beta z}+\widetilde G$，其中 $0\ne Q\in\mathbb Z[z]$，$D_k(VF)\mid D_k(F)$，$\log D_k(\widetilde G)=O(k)$。$Qe^{\beta z}$ 的第 $k$ 个系数等于 $\beta^k\Psi(k)/k!$，其中 $\Psi(X)=\sum_jQ_j\beta^{-j}X(X-1)\cdots(X-j+1)\ne0$。当 $k$ 充分大时 $\Psi(k)\ne0$，因此该系数的分母至少为 $k!\,e^{-O(k)}$；这个分母又整除 $D_k(VF)D_k(\widetilde G)$。
