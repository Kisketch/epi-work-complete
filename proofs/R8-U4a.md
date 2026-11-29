# R8-U4(a) 证明稿：$\mathcal K_{\sqrt3}\bigl((3-\sqrt3)/6\bigr)=1/\sqrt3$

> 角色：prover（R8）。日期：2026-11-29。**旁支，与 $e+\pi$ 的无理性无关。** 是否成立由隔离的 skeptic 判定。

## 陈述（逐字，PLAN_GRAPH.md §R8.3 的完整 R8-U4 条目）

> - **R8-U4（$\sqrt3$ 处的取值；候选，需文献核查）**。取 $\alpha=\sqrt3=[1;\overline{1,2}]$。
>   - (a) $\beta_0:=(3-\sqrt3)/6\notin\mathbb Z\alpha+\mathbb Z$，且 $\mathcal K_{\sqrt3}(\beta_0)=1/\sqrt3$。因此 $\kappa_*\le c^*(\sqrt3)\le1/\sqrt3$。
>   - (b) $c^*(\sqrt3)\ge1/\sqrt3$，所以 $c^*(\sqrt3)=1/\sqrt3$，并且能取到。
>   - strategist 推导要点（不是证明，**须先由代码精确核验**）：在 U3 中取 $N=6$，$(u,v_0)=(3,-1)$。预期 $|y_n|$ 在 $a_{n+1}=1$ 处趋于 $1/3$，在 $a_{n+1}=2$ 处趋于 $1/6$，两处的代价相等。(b) 用 U0：分别在 $a=1$ 和 $a=2$ 处计算 $S_n$ 的极限，预期较大的一个是 $\sqrt3$。
>   - 若 (a) 成立，则 $\kappa_*\ge2/3$ 为**假**，因为 $1/3<4/9$。因此本轮**不**为“$\kappa_*\ge2/3$”立节点。只有 (a) 经代码核验并通过审计后，总控才能把这条路线记入 DEAD_ENDS。
>   - **内部去重**：Paper 1 也用到 $[\overline{1,2}]$ 的轨道（remark “A nonconstant-period example”），但那里研究的是二次数轨道逼近谱 $\mathcal L_\tau$，不是沿收敛分母的 $\mathcal K_\alpha$；两者关系**未做换算**，不得混用。仓库内只对 √3 的几种写法做了 grep（`artifacts/`、`research/`、`proofs/`、`paper1_e_plus_pi/`、`paper2_spectral_gap_dimension/`、`epi_formal/EpiFormal/` 的 .md/.tex/.lean），没有找到 $c^*(\sqrt3)$；没有检索其他写法。**没有为 $\sqrt3$ 或 $1/\sqrt3$ 做外部检索。**

**本稿的范围.** 没有修改陈述。本稿**只证明 (a)**，包括 (a) 末句由定义直接得到的上界 $\kappa_*\le c^*(\sqrt3)\le1/\sqrt3$。具体内容是下面的定理 A。

- 本稿**不**证明 (b)，也**不**断言 $c^*(\sqrt3)=1/\sqrt3$ 或 $\kappa_*=1/\sqrt3$。这些都需要下界；R8-U5 正在审计，本稿没有引用。
- 条目里的其他子条目（推导要点、$\kappa_*\ge2/3$ 的后果与处理方式、内部去重）不是待证命题，本稿既不证明，也不作为依据。

**定理 A.** 令 $\alpha=\sqrt3$，$\beta_0=(3-\sqrt3)/6$。记号同 PLAN_GRAPH.md §S.1、§R8.2：$p_n/q_n$ 是 α 的正则连分数收敛分数，$\varepsilon_n=q_n\alpha-p_n$，$\theta_n=q_n|\varepsilon_n|$，$R_n=\lVert q_n\beta_0\rVert/\theta_n$。则：
1. $\beta_0\notin\mathbb Z\sqrt3+\mathbb Z$；
2. 对**每个** $n\ge0$，$\displaystyle\Bigl|R_n-\frac1{\sqrt3}\Bigr|<\frac1{2q_n}$；
3. $\lim_{n\to\infty}R_n$ 存在且等于 $1/\sqrt3$，因此 $\mathcal K_{\sqrt3}(\beta_0)=1/\sqrt3$；
4. $\kappa_*\le c^*(\sqrt3)\le1/\sqrt3$。

原条目没有要求第 2 项的误差界，这是按总控要求加上的。

## 依赖

- **上游节点**：无。没有使用 R8-U0、U1、U3、U5，也没有使用任何 P3 证书。
- **外部定理**：无。$\sqrt3$ 的无理性在步 1 中证明；连分数只用算法定义和 $p_n,q_n$ 的递推定义，不用收敛定理。
- **数值**：证明不依赖任何计算输出。有限的剩余类检查全部写在步 4 的表中。用到的有理常数都在步 6 中精确推导。
  - 旁证（类别 4，不进入证明）：`experiments/R8-U4/prover_check_U4a.py` 与同名 `.out`（末尾有完成标记）。脚本只用标准库，在 $\mathbb Q(\sqrt3)$ 中精确运算，不用浮点，也不读取任何文件。它按定义（连分数算法、最近整数、$\theta_n$）计算 $0\le n\le300$ 的各量，再核对 (1)、(3)–(7)、2.3、3.2、步 4 的表和 4.1 的恒等式、最近整数的唯一性、6.3 与定理 A 第 2 项，0 处失败（$q_n\ge n$ 只在 $n\ge1$ 时核对）。三个负对照（误差界改为 $1/(7q_n)$、剩余类表错开一列、(5) 中 $\tau_n$ 反号）都报出了违反。

## 证明

### 步 1（$\sqrt3$ 无理，以及 $\beta_0\notin\mathbb Z\sqrt3+\mathbb Z$）

**1.1.** 设 $\sqrt3=a/b$，其中 $a,b\in\mathbb Z_{\ge1}$ 且 $\gcd(a,b)=1$。则 $a^2=3b^2$，所以 $3\mid a^2$。因为 3 是素数，所以 $3\mid a$。写 $a=3a'$，得 $b^2=3a'^2$，因此 $3\mid b$。这与 $\gcd(a,b)=1$ 矛盾，所以 $\sqrt3\notin\mathbb Q$。

**1.2.** $1,\sqrt3$ 在 $\mathbb Q$ 上线性无关：设 $x+y\sqrt3=0$，$x,y\in\mathbb Q$。若 $y\ne0$，则 $\sqrt3=-x/y\in\mathbb Q$，与 1.1 矛盾。所以 $y=0$，进而 $x=0$。

**1.3.** 设 $\beta_0=u\sqrt3+v$，$u,v\in\mathbb Z$。由 $\beta_0=\frac12-\frac16\sqrt3$ 得
$$\Bigl(v-\tfrac12\Bigr)+\Bigl(u+\tfrac16\Bigr)\sqrt3=0.$$
由 1.2，$v=\frac12$，与 $v\in\mathbb Z$ 矛盾。因此 $\beta_0\notin\mathbb Z\sqrt3+\mathbb Z$，这就是定理 A 第 1 项。

### 步 2（连分数、递推与初值）

**2.1.** 由 $1<3<4$ 得 $1<\sqrt3<2$。从 $\alpha_0=\sqrt3$ 开始，按算法 $a_n=\lfloor\alpha_n\rfloor$，$\alpha_{n+1}=1/(\alpha_n-a_n)$ 计算：
- $a_0=1$，$\alpha_1=\dfrac1{\sqrt3-1}=\dfrac{\sqrt3+1}2$。因为 $1<\sqrt3<2$，所以 $1<\alpha_1<\frac32$，$a_1=1$。
- $\alpha_2=\dfrac1{(\sqrt3+1)/2-1}=\dfrac2{\sqrt3-1}=\sqrt3+1$。因为 $2<\alpha_2<3$，所以 $a_2=2$。
- $\alpha_3=\dfrac1{(\sqrt3+1)-2}=\dfrac1{\sqrt3-1}=\alpha_1$。

$\alpha_{n+1}$ 只由 $\alpha_n$ 决定，所以由 $\alpha_3=\alpha_1$ 归纳得 $\alpha_{n+2}=\alpha_n$（$n\ge1$）。因此 $\sqrt3=[1;\overline{1,2}]$，即
$$a_0=1,\qquad a_n=1\ (n\ge1\text{ 为奇数}),\qquad a_n=2\ (n\ge2\text{ 为偶数}).\tag{1}$$

**2.2.** 由 $p_{-1}=1$，$q_{-1}=0$，$p_0=a_0=1$，$q_0=1$，以及 $a_1=1$，得 $p_1=a_1p_0+p_{-1}=2$，$q_1=a_1q_0+q_{-1}=1$。对 $k\ge0$，由 (1)，$X=p$ 和 $X=q$ 都满足
$$X_{2k+2}=2X_{2k+1}+X_{2k},\qquad X_{2k+3}=X_{2k+2}+X_{2k+1}.\tag{2}$$
由 (2) 依次算出：

| $n$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| $p_n$ | 1 | 2 | 5 | 7 | 19 | 26 |
| $q_n$ | 1 | 1 | 3 | 4 | 11 | 15 |

**2.3.** $p_0,p_1,q_0,q_1\ge1$，(2) 的系数都是正整数，所以归纳得 $p_n,q_n\ge1$（$n\ge0$）。对 $n\ge1$，$q_{n+1}=a_{n+1}q_n+q_{n-1}\ge q_n+1$。由 $q_1=1$ 归纳得 $q_n\ge n$（$n\ge1$），所以 $q_n\to\infty$。

### 步 3（范数、$\varepsilon_n$ 与 $\theta_n$）

**3.1（范数）.** 令 $B(m,n):=p_mp_n-3q_mq_n$。它关于下标 $m,n$ 对称，对 $(p_m,q_m)$ 和 $(p_n,q_n)$ 各自线性。令 $N_n:=B(n,n)=p_n^2-3q_n^2$。断言：对每个 $k\ge0$，
$$N_{2k}=-2,\qquad N_{2k+1}=1,\qquad B(2k,2k+1)=-1.\tag{3}$$
- $k=0$：由 2.2 的表，$N_0=1-3=-2$，$N_1=4-3=1$，$B(0,1)=1\cdot2-3\cdot1\cdot1=-1$。
- 设 (3) 对 $k$ 成立。把 (2) 代入，用双线性与对称性展开：
  - $N_{2k+2}=4N_{2k+1}+4B(2k,2k+1)+N_{2k}=4-4-2=-2$；
  - $B(2k+1,2k+2)=2N_{2k+1}+B(2k,2k+1)=2-1=1$；
  - $N_{2k+3}=N_{2k+2}+2B(2k+1,2k+2)+N_{2k+1}=-2+2+1=1$；
  - $B(2k+2,2k+3)=N_{2k+2}+B(2k+1,2k+2)=-2+1=-1$。

  所以 (3) 对 $k+1$ 也成立。

每个 $n\ge0$ 恰好是某个 $2k$ 或 $2k+1$（$k\ge0$），所以 (3) 给出了所有 $N_n$。

**3.2（符号与大小）.** 对 $n\ge0$，$\varepsilon_n(q_n\sqrt3+p_n)=3q_n^2-p_n^2=-N_n$，并且由 2.3，$q_n\sqrt3+p_n\ge\sqrt3+1>2$。记 $e_n:=|\varepsilon_n|$。由 (3)：
- $n$ 为偶数时，$\varepsilon_n=\dfrac2{q_n\sqrt3+p_n}>0$，即 $\varepsilon_n=e_n$；
- $n$ 为奇数时，$\varepsilon_n=-\dfrac1{q_n\sqrt3+p_n}<0$，即 $\varepsilon_n=-e_n$。

在两种情形中都有 $0<e_n<1$（$n\ge0$）。

**3.3（$\theta_n$ 的精确公式）.** 由 3.2，$e_n=|N_n|/(q_n\sqrt3+p_n)$。把 $p_n=q_n\sqrt3-\varepsilon_n$ 代入，得
$$\frac1{\theta_n}=\frac1{q_ne_n}=\frac{q_n\sqrt3+p_n}{|N_n|q_n}=\frac{2\sqrt3-\varepsilon_n/q_n}{|N_n|}.$$
再代入 $|N_n|$ 的值和 $\varepsilon_n$ 的符号：
$$\frac1{\theta_n}=\sqrt3-\frac{e_n}{2q_n}\ (n\text{ 为偶数}),\qquad\frac1{\theta_n}=2\sqrt3+\frac{e_n}{q_n}\ (n\text{ 为奇数}).\tag{4}$$

### 步 4（$q_n\beta_0$ 与剩余类表）

**4.1.** 令 $s_n:=3q_n-p_n\in\mathbb Z$。由 $q_n\sqrt3=p_n+\varepsilon_n$，
$$q_n\beta_0=\frac{3q_n-q_n\sqrt3}6=\frac{3q_n-p_n-\varepsilon_n}6=\frac{s_n}6-\frac{\varepsilon_n}6.$$
$3q_n\bmod6$ 只依赖 $q_n\bmod2$，所以 $s_n\bmod6$ 由 $p_n\bmod6$ 和 $q_n\bmod2$ 决定。

**4.2（周期）.** 断言：对一切 $n\ge0$，$p_{n+4}\equiv p_n\pmod6$，$q_{n+4}\equiv q_n\pmod2$。
- 初值：由 2.2 的表，$p_4=19\equiv1=p_0$，$p_5=26\equiv2=p_1\pmod6$；$q_4=11\equiv1=q_0$，$q_5=15\equiv1=q_1\pmod2$。所以断言对 $n=0,1$ 成立。
- 归纳：设 $n\ge1$，断言对 $n-1$ 和 $n$ 成立。由 (1)，$n+1\ge2$ 时 $a_{n+5}=a_{n+1}$。因此模 6 有 $p_{n+5}=a_{n+5}p_{n+4}+p_{n+3}\equiv a_{n+1}p_n+p_{n-1}=p_{n+1}$。把 $p$ 换成 $q$、模 6 换成模 2，这串等式和同余逐项成立，所以 $q_{n+5}\equiv q_{n+1}\pmod2$。断言对 $n+1$ 成立。

**4.3（表）.** 每个 $n\ge0$ 恰好与 $0,1,2,3$ 中的一个模 4 同余。由 4.2，$p_n\bmod6$ 和 $q_n\bmod2$ 等于该代表元处的值，这些值取自 2.2 的表。所以下表的四列穷尽了所有 $n\ge0$：

| $n\bmod4$ | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| $p_n\bmod6$ | 1 | 2 | 5 | 1 |
| $q_n\bmod2$ | 1 | 1 | 1 | 0 |
| $s_n\bmod6$ | 2 | 1 | 4 | 5 |
| $\varepsilon_n$ | $e_n$ | $-e_n$ | $e_n$ | $-e_n$ |

$s_n\bmod6$ 一行依次为 $3-1=2$，$3-2=1$，$3-5=-2\equiv4$，$0-1=-1\equiv5$。最后一行来自 3.2（$n\bmod4$ 的奇偶与 $n$ 相同）。

### 步 5（最近整数与 $\lVert q_n\beta_0\rVert$）

对每个 $n\ge0$，按 $n\bmod4$ 用下表定义 $k_n$，并令 $y_n:=q_n\beta_0-k_n$。由 4.3 中的 $s_n\bmod6$，四行中的 $k_n$ 都是整数。$y_n$ 一列由 4.1 和 4.3 中 $\varepsilon_n$ 的符号得到。

| $n\bmod4$ | $k_n$ | $y_n$ | $\lvert y_n\rvert$ | $\tau_n$ |
|---|---|---|---|---|
| 0 | $(s_n-2)/6$ | $\frac13-\frac{e_n}6$ | $\frac13-\frac{e_n}6$ | $-1$ |
| 1 | $(s_n-1)/6$ | $\frac16+\frac{e_n}6$ | $\frac16+\frac{e_n}6$ | $+1$ |
| 2 | $(s_n+2)/6$ | $-\frac13-\frac{e_n}6$ | $\frac13+\frac{e_n}6$ | $+1$ |
| 3 | $(s_n+1)/6$ | $-\frac16+\frac{e_n}6$ | $\frac16-\frac{e_n}6$ | $-1$ |

$|y_n|$ 一列用到 $0<e_n<1$：在 $n\equiv0$ 的行中，$\frac13-\frac{e_n}6>\frac16>0$；在 $n\equiv3$ 的行中，$\frac16-\frac{e_n}6>0$。

由 $0<e_n<1$，在四行中都有 $|y_n|<\frac13+\frac16=\frac12$。对整数 $k\ne k_n$，$|q_n\beta_0-k|\ge|k-k_n|-|y_n|\ge1-|y_n|>\frac12>|y_n|$。所以对**每个** $n\ge0$，$k_n$ 是 $q_n\beta_0$ 唯一的最近整数，没有平局，并且 $\lVert q_n\beta_0\rVert=|y_n|$。用表中的符号 $\tau_n$ 写成
$$\lVert q_n\beta_0\rVert=\frac13+\frac{\tau_ne_n}6\ (n\text{ 为偶数}),\qquad\lVert q_n\beta_0\rVert=\frac16+\frac{\tau_ne_n}6\ (n\text{ 为奇数}).\tag{5}$$

### 步 6（误差公式与误差界）

把 (4)、(5) 相乘得到 $R_n$。下面用到 $\frac13\cdot\sqrt3=\frac16\cdot2\sqrt3=\frac1{\sqrt3}$。

**6.1（$n$ 为偶数）.** $R_n=\Bigl(\dfrac13+\dfrac{\tau_ne_n}6\Bigr)\Bigl(\sqrt3-\dfrac{e_n}{2q_n}\Bigr)$。展开得
$$R_n-\frac1{\sqrt3}=\frac{\tau_n\sqrt3\,e_n}6-\frac{e_n}{6q_n}-\frac{\tau_ne_n^2}{12q_n}.\tag{6}$$

**6.2（$n$ 为奇数）.** $R_n=\Bigl(\dfrac16+\dfrac{\tau_ne_n}6\Bigr)\Bigl(2\sqrt3+\dfrac{e_n}{q_n}\Bigr)$。展开得
$$R_n-\frac1{\sqrt3}=\frac{\tau_n\sqrt3\,e_n}3+\frac{e_n}{6q_n}+\frac{\tau_ne_n^2}{6q_n}.\tag{7}$$

**6.3（常数）.** 由 $25<27$ 得 $\frac53<\sqrt3$；由 $48<49$ 得 $\sqrt3<\frac74$。又由 2.3 和 3.2，$q_n\ge1$，$0<e_n<1$。代入 (4)：
- $n$ 为偶数时，$\dfrac1{\theta_n}>\dfrac53-\dfrac12=\dfrac76$，所以 $\theta_n<\dfrac67$；
- $n$ 为奇数时，$\dfrac1{\theta_n}>2\sqrt3>\dfrac{10}3$，所以 $\theta_n<\dfrac3{10}$。

**6.4（误差界）.** 在 (6)、(7) 中取绝对值，用三角不等式和 $|\tau_n|=1$，再乘以 $q_n$，并用 $q_ne_n=\theta_n$。下面各式中，$\sqrt3<\frac74$ 和 $e_n<1$ 都给出严格不等式。
- $n$ 为偶数时：
$$q_n\Bigl|R_n-\frac1{\sqrt3}\Bigr|\le\theta_n\Bigl(\frac{\sqrt3}6+\frac1{6q_n}+\frac{e_n}{12q_n}\Bigr)<\frac67\Bigl(\frac7{24}+\frac16+\frac1{12}\Bigr)=\frac67\cdot\frac{13}{24}=\frac{13}{28}<\frac12.$$
- $n$ 为奇数时：
$$q_n\Bigl|R_n-\frac1{\sqrt3}\Bigr|\le\theta_n\Bigl(\frac{\sqrt3}3+\frac1{6q_n}+\frac{e_n}{6q_n}\Bigr)<\frac3{10}\Bigl(\frac7{12}+\frac16+\frac16\Bigr)=\frac3{10}\cdot\frac{11}{12}=\frac{11}{40}<\frac12.$$

每个 $n\ge0$ 都属于其中一种情形，所以定理 A 第 2 项对**一切 $n\ge0$** 成立，不需要排除开头的下标。

### 步 7（极限与上界）

**7.1.** 由步 6，$|R_n-1/\sqrt3|<1/(2q_n)$；由 2.3，$q_n\to\infty$。因此 $R_n\to1/\sqrt3$。这个极限包括偶数和奇数两个子列：
- $n$ 为偶数时（$a_{n+1}=1$），由 (4)、(5)，$\lVert q_n\beta_0\rVert\to\frac13$，$1/\theta_n\to\sqrt3$；
- $n$ 为奇数时（$a_{n+1}=2$），由 (4)、(5)，$\lVert q_n\beta_0\rVert\to\frac16$，$1/\theta_n\to2\sqrt3$。

这里用到 $e_n=\theta_n/q_n<1/q_n\to0$（由 6.3，$\theta_n<1$）。收敛数列的 limsup 等于它的极限，所以
$$\mathcal K_{\sqrt3}(\beta_0)=\limsup_{n\to\infty}R_n=\lim_{n\to\infty}R_n=\frac1{\sqrt3}.$$
这就是定理 A 第 3 项。

**7.2.** 由步 1，$\beta_0\notin\mathbb Z\sqrt3+\mathbb Z$，所以 $\beta_0$ 属于定义 $c^*(\sqrt3)$ 时取下确界的集合。因此 $c^*(\sqrt3)\le\mathcal K_{\sqrt3}(\beta_0)=1/\sqrt3$。由 1.1，$\sqrt3\in\mathbb R\setminus\mathbb Q$，再由 $\kappa_*=\inf\{c^*(\alpha):\alpha\in\mathbb R\setminus\mathbb Q\}$ 得 $\kappa_*\le c^*(\sqrt3)$。两式合起来就是定理 A 第 4 项。

定理 A 的第 1、3、4 项就是 R8-U4(a)。$\blacksquare$

## [GAP] 清单

无。

## 本证明没有做到什么

- **没有证明 U4(b)**，没有给出 $c^*(\sqrt3)$ 或 $\kappa_*$ 的任何下界，所以**没有**得到 $c^*(\sqrt3)=1/\sqrt3$ 或 $\kappa_*=1/\sqrt3$。下确界是否由 $\beta_0$ 取到，也没有证明。
- 只处理了 $\alpha=\sqrt3$ 和 $\beta=\beta_0$ 这一对，没有证明 R8-U3 的一般公式。
- 没有对其他节点（包括 U5、U7）的状态或陈述作任何断言。
- 没有做新颖性判断，也没有做文献检索。
- 没有做 Lean 形式化。旁证脚本只核对了有限范围（类别 4）。
- 与 $e+\pi$ 的无理性无关。
