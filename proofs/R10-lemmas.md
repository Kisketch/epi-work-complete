# R10 分析引理的证明稿

**状态：未通过审计。** 本文件中的结果都不判定 $e+\pi$ 是否有理；这仍是公开问题。

**类别（AGENTS.md §2）。** 下面两类等价性都属于**类别 3**：(R10.2) 与方向 I 的等价性；2.1 节中 T1、T2 前提的存在性与有关命题的等价性。把这些前提的存在性当作目标，不降低原问题的难度。其余各条，包括 T1、T2 两个蕴含式，都按**类别 5** 记录。

类别 5 所复核和整理的推导来自 `experiments/R10/audit-lemmas/material.md`。补全证明时，还参考了 `experiments/R10/audit-lemmas/report.md`：引理 0 参考了附录 A（material.md 只把所需的 $\operatorname{irr}(e)=2$ 当作已知），C-3 的方程 (5.1) 和公分母估计参考了 4-a。这两处都在本文件中给出证明。引理 D、N、P 是补全推导所用的经典结论，文献出处未核到，证明也写在本文件中。类别 5 各条同样没有降低原问题的难度。2.1 节的等价性来自 `experiments/R10/audit-lemmas2/returned_report.md` 的第 4 条意见，证明写在 2.1 节。

没有做新颖性检索，不声称任何一条是新结果。文中的数值常数都有推导；有限检验见末尾，属于类别 4，证明不依赖它们。

## 约定与所用的标准事实

**约定。**
- $\log$ 是自然对数，$\lVert x\rVert:=\min_{m\in\mathbb Z}|x-m|$。多项式 $Q=\sum_jQ_jz^j$ 的 $\lVert Q\rVert_\infty:=\max_j|Q_j|$。这两个记号按自变量是实数还是多项式区分。
- $[z^k]f$ 是（形式 Laurent）级数 $f$ 的第 $k$ 个系数。$O(z^M)$ 表示次数小于 $M$ 的系数都为零的幂级数。
- 方向 I：对一切 $a\in\mathbb Z$ 和整数 $b\ge1$，都有 $b(e+\pi)\ne a$。
- **最小公分母**：设 $f_1,\dots,f_r\in\mathbb Q[[z]]$（$r\ge1$），$k\ge0$。$D_k(f_1,\dots,f_r)$ 是使 $D\cdot[z^\ell]f_i\in\mathbb Z$（$1\le i\le r$，$0\le\ell\le k$）成立的最小正整数 $D$。
  - 它就是所涉及的有限个系数的既约分母（取正）的最小公倍数。因此，若正整数 $D'$ 也能清去这些分母，则 $D_k(f_1,\dots,f_r)\mid D'$。记这个性质为 **(DIV)**。特别地，存在某个不超过 $B$ 的公分母，当且仅当最小公分母不超过 $B$。

**直接使用、不另证明的标准事实。**
- **S1（代数与初等数论）**：实数的四则运算、序、绝对值和三角不等式；非负实数的平方根的存在性；取整的基本性质；非零整数的绝对值至少为 1；良序原理和数学归纳法；非空有限实数集有最小元；整除、最大公因子和最小公倍数的基本性质（包括：对整数 $x,y,v$，若 $x,y$ 互素且 $x\mid vy$，则 $x\mid v$）；素因子分解的存在唯一性；若有理数 $r$ 的既约分母是 $v$，$m$ 是整数，且 $mr\in\mathbb Z$，则 $v\mid m$；向量空间的维数，以及 $2\times2$ 齐次线性方程组在行列式非零时只有零解；非零 $d$ 次多项式在 $\mathbb Q$ 中至多有 $d$ 个根；二项式定理和二项式系数的整性。
- **S2（形式级数）**：$\mathbb Q((z))$ 是域；$\mathbb Q(z)$ 通过在 0 处的 Laurent 展开嵌入 $\mathbb Q((z))$，这个嵌入保持加法和乘法。
- **S3（分析）**：极限的基本性质（含夹逼定理）；微积分基本定理、单调性的导数判别（包括：在区间上导数恒为零的函数是常数）、分部积分和换元积分；求导的四则运算法则和链式法则；积分的线性和保序性，以及：若函数在有界闭区间 $[\alpha,\beta]$（$\alpha<\beta$）上连续，在 $(\alpha,\beta)$ 内为正，则它在 $[\alpha,\beta]$ 上的积分为正；反常积分的线性、绝对值不等式和比较判别法；非负项二重级数可以交换求和次序；收敛半径为正的幂级数在收敛圆盘内绝对收敛，可以逐项求导和积分，收敛圆盘内的系数唯一；收敛的非负项级数可以逐项比较；整函数的幂级数与多项式相乘时，系数由 Cauchy 乘积给出，在每个点都收敛到乘积的值。
- **S4（初等函数）**：对复数 $x$，$e^x=\sum_{n\ge0}x^n/n!$，及其加法公式和 Euler 公式；对实数 $x,y$，$|e^{x+iy}|=e^x$；对复数 $\lambda$，$(e^{\lambda t})'=\lambda e^{\lambda t}$；$e^x$（$x\in\mathbb R$）和 $\log x$（$x>0$）互为反函数，都严格递增，正实数的实数幂和对数的运算律成立，$(\log x)'=1/x$（$x>0$），且 $x\to+\infty$ 时 $\log x\to\infty$；对固定的实数 $\sigma>0$，$x\to+\infty$ 时 $x^\sigma\to\infty$，$xe^{-\sigma x}\to0$，$e^{-\sigma x}\to0$；对每个实数 $x$，$x^n/n!\to0$；$\log x\le x-1$（$x>0$）；$\sin'=\cos$，$\cos'=-\sin$（对实变量和复变量都成立）；对实数 $x$，$|\sin x|\le1$；$\sin0=\sin\pi=0$，$\cos0=1$，$\cos\pi=-1$；$\arctan'x=1/(1+x^2)$，$\arctan1=\pi/4$，$\sin\frac\pi4=\cos\frac\pi4=\frac{\sqrt2}2$，$x\to+\infty$ 时 $\arctan x\to\pi/2$；$\pi$ 是 $\sin$ 的最小正零点，$\pi/2$ 是 $\cos$ 的最小正零点；$\sin$ 在 $(0,\pi)$ 上为正，在 $[0,\pi/2]$ 上严格递增，并且 $|\sin|$ 以 $\pi$ 为周期、是偶函数；对实数 $t$，$|\sin t|\le|t|$；$x\ge0$ 时 $\cos x\ge1-x^2/2$，$\sin x\ge x-x^3/6$；$\sin(x+y)=\sin x\cos y+\cos x\sin y$。

由 S1、S3 和 S4 得到下面几个常用估计：
- **(F1)** 对整数 $m\ge0$，$\sum_{i\ge m}1/i!\le e/m!$。当 $i\ge m$ 时，$\binom im\ge1$，即 $i!\ge m!\,(i-m)!$。对 $i$ 求和即得。
- **(F2)** 对整数 $m\ge1$，$\log m!\ge m\log m-m$。因为 $e^m\ge m^m/m!$。
- **(F3)** 对实数 $u>0$，$\log u\le u/e$。对 $u/e$ 用 $\log x\le x-1$ 即得。
- **(F4)** $\pi>2$。在 $[0,1]$ 上 $\cos x\ge1-x^2/2\ge1/2>0$，所以 $\cos$ 的最小正零点 $\pi/2$ 大于 1。

---

## 1. 引理 0

### 陈述

对每个实数 $\varepsilon>0$，令
$$c_\varepsilon:=\frac1{120+32/\varepsilon}>0.$$
则对一切整数 $X$ 和一切非零整数 $Y$，都有
$$|X+Ye|\ge c_\varepsilon|Y|^{-1-\varepsilon}.$$
特别地，$c_1=1/152$。

### 依赖

S1、S3、S4。没有上游节点，也没有外部专门定理。

### 证明

**步骤 1（定义）。** 对整数 $j\ge0$，令
$$f_j(x)=\frac{(x(1-x))^j}{j!},\qquad J_j=\int_0^1f_j(x)e^x\,dx.$$
在 $(0,1)$ 上 $f_j>0$，所以 $J_j>0$。在 $(0,1)$ 上 $0<x(1-x)\le1/4$，所以 $f_{j+1}/f_j=x(1-x)/(j+1)<1$，于是 $J_{j+1}<J_j$。

由 $\int_0^1e^x\,dx=e-1$、$\int_0^1xe^x\,dx=1$ 和 $\int_0^1x^2e^x\,dx=e-2$，得 $J_0=e-1$，$J_1=3-e$。因为 $J_1>0$，所以 $e<3$；由指数级数得 $e>2$。于是 $J_0>1$，$\log2<1$，$\log6>1$。

**步骤 2（递推）。** 设 $j\ge1$，$w=x(1-x)$，则 $w'=1-2x$，$w''=-2$，$(w')^2=1-4w$。因此
$$f_{j+1}'=\frac{w^jw'}{j!},\qquad
f_{j+1}''=\frac{w^{j-1}(1-4w)}{(j-1)!}-\frac{2w^j}{j!}.$$
由 $\dfrac{4w^j}{(j-1)!}=4j\,f_j$ 得 $f_{j+1}''=f_{j-1}-(4j+2)f_j$。

$f_{j+1}$ 和 $f_{j+1}'$ 都含因子 $w^j$（$j\ge1$），所以在 $0$ 和 $1$ 处都为零。分部积分两次，边界项都为零，所以 $J_{j+1}=\int_0^1f_{j+1}''e^x\,dx$，即
$$J_{j+1}=J_{j-1}-(4j+2)J_j.\tag{1.1}$$

**步骤 3（整数序列）。** 令 $Q_0=Q_1=1$，$P_0=1$，$P_1=3$，并对 $j\ge1$ 令 $X_{j+1}=(4j+2)X_j+X_{j-1}$，其中 $X=P$ 或 $Q$。记 $\delta_j=Q_je-P_j$。由步骤 1，$\delta_0=J_0$，$\delta_1=-J_1$。

令 $\delta_j'=(-1)^jJ_j$。将 (1.1) 乘以 $(-1)^{j+1}$，得 $\delta'_{j+1}=\delta'_{j-1}+(4j+2)\delta'_j$（$j\ge1$）。$\delta_j$ 满足同一递推，且两者的前两项相等。由归纳法，
$$Q_je-P_j=(-1)^jJ_j\qquad(j\ge0).\tag{1.2}$$

$Q_j$ 都是正整数。当 $j\ge1$ 时，$Q_{j+1}=(4j+2)Q_j+Q_{j-1}\ge6Q_j$；又 $Q_1=Q_0$，所以 $(Q_j)_{j\ge0}$ 不减，并且
$$Q_j\ge6^{j-1},\qquad Q_{j+1}\le(4j+3)Q_j\qquad(j\ge1).\tag{1.3}$$

**步骤 4（行列式）。** 对 $j\ge1$，令 $W_j=P_jQ_{j-1}-P_{j-1}Q_j$，则 $W_1=3-1=2$。代入递推，含 $4j+2$ 的两项相消，得 $W_{j+1}=P_{j-1}Q_j-P_jQ_{j-1}=-W_j$，所以 $|W_j|=2$。另外，
$$Q_j\delta_{j-1}-Q_{j-1}\delta_j=-Q_jP_{j-1}+Q_{j-1}P_j=W_j.$$
由 (1.2)，左边等于 $(-1)^{j-1}(Q_jJ_{j-1}+Q_{j-1}J_j)$，括号中的两项都为正。取绝对值得
$$Q_jJ_{j-1}+Q_{j-1}J_j=2,\qquad J_{j-1}\le\frac2{Q_j}\qquad(j\ge1).\tag{1.4}$$
由 (1.3) 和 (1.4)，$J_j\to0$。

**步骤 5（下界）。** 设 $X,Y\in\mathbb Z$，$Y\ne0$，$L=X+Ye$。因为 $J_i\to0$，所以存在使 $|Y|J_i\le1/2$ 的 $i\ge0$；取最小的一个，记为 $j$。由 $J_0>1$ 和 $|Y|\ge1$ 得 $j\ge1$。

考虑整数 $Q_iX+P_iY$（$i\in\{j,j+1\}$）。这是关于 $(X,Y)$ 的两个线性式，其行列式为 $Q_jP_{j+1}-P_jQ_{j+1}=W_{j+1}\ne0$。因为 $(X,Y)\ne(0,0)$，所以至少有一个 $i$ 使 $Q_iX+P_iY\ne0$。取定这样的 $i$。由
$$Q_iX+P_iY=Q_iL-Y(Q_ie-P_i)$$
和 (1.2)，并用 $J_i\le J_j$，得
$$1\le Q_i|L|+|Y|J_i\le Q_i|L|+\tfrac12.$$
$Q$ 不减，所以 $Q_i\le Q_{j+1}$，从而 $|L|\ge1/(2Q_i)\ge1/(2Q_{j+1})$。

**步骤 6（用 $|Y|$ 表示）。** 由 $j$ 的最小性，$|Y|J_{j-1}>1/2$。再由 (1.4) 得 $|Y|>1/(2J_{j-1})\ge Q_j/4$，即 $Q_j<4|Y|$。结合 (1.3) 和步骤 5，
$$|X+Ye|\ge\frac1{2(4j+3)Q_j}\ge\frac1{8(4j+3)|Y|}.\tag{1.5}$$

**步骤 7（代入 $\varepsilon$）。** 由 $6^{j-1}\le Q_j<4|Y|$ 和 $\log6>1$，得 $j\le1+\log(4|Y|)$。又 $\log4=2\log2<2$，所以
$$4j+3\le7+4\log4+4\log|Y|\le15+4\log|Y|.$$
对 $|Y|^\varepsilon$ 使用 $\log u\le u$（由 $\log u\le u-1$ 得到），得 $\log|Y|\le|Y|^\varepsilon/\varepsilon$。又 $|Y|^\varepsilon\ge1$，所以 $4j+3\le(15+4/\varepsilon)|Y|^\varepsilon$。代入 (1.5)，并用 $8(15+4/\varepsilon)=120+32/\varepsilon$，即得结论。$\square$

---

## 2. 判据 T1 和 T2

### 陈述

**T1。** 设 $\mathcal N$ 是由正整数组成的无限集。对每个 $n\in\mathcal N$，设 $A_n,B_n\in\mathbb Z$，$\Lambda_n=A_n+B_n(e+\pi)\ne0$。若沿 $n\in\mathcal N$ 有 $\Lambda_n\to0$，则方向 I 成立。（这里 $e$ 和 $\pi$ 的系数相等。）

**T2。** 设 $\varepsilon>0$，$\mathcal N$ 是由正整数组成的无限集。对每个 $n\in\mathcal N$，设 $\mathcal H_n\ge1$ 是实数，且沿 $\mathcal N$ 有 $\mathcal H_n\to\infty$。假设对每个 $n\in\mathcal N$，有两个在 $\mathbb Q$ 上线性无关的整系数向量
$$v_n^{(i)}=(A_n^{(i)},B_n^{(i)},C_n^{(i)})\in\mathbb Z^3\qquad(i=1,2).$$
记 $\Lambda_n^{(i)}=A_n^{(i)}+B_n^{(i)}e+C_n^{(i)}\pi$，$h(v_n^{(i)})=\max(|A_n^{(i)}|,|B_n^{(i)}|,|C_n^{(i)}|)$。再假设对 $i=1,2$，
$$h(v_n^{(i)})\le\mathcal H_n,\qquad|\Lambda_n^{(i)}|\le\mathcal H_n^{-1-\varepsilon}.$$
则方向 I 成立。

这里 $h(v_n^{(i)})$ 是单个形式的高；$\mathcal H_n$ 是两个形式共用的高上界，不要求等于其中任何一个高，也不要求是最小的上界。

### 依赖

引理 0、S1、S3、S4（实数幂的运算律和极限）。

### T1 的证明

1. 假设方向 I 不成立，则存在 $a\in\mathbb Z$ 和整数 $b\ge1$，使 $b(e+\pi)=a$。
2. 对每个 $n\in\mathcal N$，$b\Lambda_n=bA_n+aB_n$ 是非零整数，所以 $|\Lambda_n|\ge1/b$。这与沿 $\mathcal N$ 有 $\Lambda_n\to0$ 矛盾。$\square$

### T2 的证明

1. 假设方向 I 不成立，取 $a\in\mathbb Z$ 和整数 $b\ge1$，使 $b\pi=a-be$。$a,b,\varepsilon$ 都不依赖 $n$。
2. 对 $v=(A,B,C)\in\mathbb Q^3$，令
   $$\phi(v)=(X,Y):=(bA+aC,\ b(B-C)).$$
   这是 $\mathbb Q$-线性映射，把整向量映为整向量。若 $\Lambda=A+Be+C\pi$，则
   $$b\Lambda=bA+bBe+C(a-be)=X+Ye.\tag{2.1}$$
3. 若 $\phi(v)=0$，则 $B=C$ 且 $A=-aC/b$，所以 $v=(C/b)(-a,b,b)$。反过来，$\phi(-a,b,b)=(-ab+ab,0)=0$。因此 $\ker\phi=\mathbb Q(-a,b,b)$，是一维空间。两个线性无关的向量不能都属于它，所以对每个 $n\in\mathcal N$，可以取 $i_n\in\{1,2\}$，使 $(X_n,Y_n)=\phi(v_n^{(i_n)})\ne(0,0)$。由 (2.1) 和假设，
   $$|X_n+Y_ne|\le b\mathcal H_n^{-1-\varepsilon},\qquad|Y_n|\le b(|B_n^{(i_n)}|+|C_n^{(i_n)}|)\le2b\mathcal H_n.\tag{2.2}$$
4. **$Y_n=0$ 的情形。** 此时 $X_n$ 是非零整数，所以 $1\le|X_n|\le b\mathcal H_n^{-1-\varepsilon}$，即 $\mathcal H_n\le b^{1/(1+\varepsilon)}$。
5. **$Y_n\ne0$ 的情形。** 令 $\varepsilon'=\varepsilon/2$，$c_{\varepsilon'}$ 取引理 0 中的常数。由引理 0 和 (2.2)，
   $$c_{\varepsilon'}(2b\mathcal H_n)^{-1-\varepsilon/2}\le|X_n+Y_ne|\le b\mathcal H_n^{-1-\varepsilon},$$
   即 $\mathcal H_n^{\varepsilon/2}\le b\,(2b)^{1+\varepsilon/2}/c_{\varepsilon'}$。
6. 步骤 4 和 5 中的两个上界都只依赖 $b$ 和 $\varepsilon$，所以 $\mathcal H_n$（$n\in\mathcal N$）有界。这与沿 $\mathcal N$ 有 $\mathcal H_n\to\infty$ 矛盾。$\square$

### 2.1 前提的存在性（类别 3）

这一节只讨论“存在满足前提的形式列”这个命题。**下面的等价性都属于类别 3，不降低原问题的难度。** 证明中没有构造出无条件满足 T1 或 T2 全部前提的形式列。

P1 指 $\pi\notin\mathbb Q+\mathbb Qe$。

#### 陈述

**(E-T1)** 下面两条等价：
- 存在满足 T1 全部前提的 $\mathcal N$ 和 $(A_n,B_n)_{n\in\mathcal N}$；
- 方向 I 成立。

**(E-T2)** 固定实数 $\varepsilon$，$0<\varepsilon<1$。下面三条等价：
- 存在满足 T2 全部前提（取这个 $\varepsilon$）的 $\mathcal N$、$\mathcal H_n$ 和 $v_n^{(1)},v_n^{(2)}$（$n\in\mathcal N$）；
- $1,e,\pi$ 在 $\mathbb Q$ 上线性无关；
- P1 成立。

此外，对每个 $\varepsilon>0$（包括 $\varepsilon\ge1$），第一条都能推出第二条。$\varepsilon\ge1$ 时，这里不断言反方向。P1 能推出方向 I；这里不断言反方向。

#### 依赖

引理 0、引理 D（在 4.3 中证明，证明只用 S1，不依赖本节或 T1、T2）、T1、S1、S3、S4（实数幂的运算律和极限）。

#### (E-T1) 的证明

1. 第一条推出第二条，这就是 T1。
2. 假设方向 I 成立，则 $\alpha:=e+\pi$ 是无理数。对每个 $n\ge1$，将引理 D 用于 $\alpha$ 和 $T=n$，得到整数 $B_n$，使 $1\le B_n\le n$，$\lVert B_n\alpha\rVert\le1/(n+1)$。取整数 $A_n$，使 $|A_n+B_n\alpha|=\lVert B_n\alpha\rVert$，并令 $\Lambda_n=A_n+B_n\alpha$。因为 $\alpha$ 是无理数，且 $B_n\ne0$，所以 $\Lambda_n\ne0$。又 $|\Lambda_n|\le1/(n+1)\to0$。取 $\mathcal N$ 为全体正整数，T1 的全部前提就都成立。$\square$

#### (E-T2) 的证明：线性无关与 P1

3. 若 P1 不成立，则 $\pi=x+ye$（$x,y\in\mathbb Q$）。这给出 $1,e,\pi$ 的一个非平凡有理线性关系，其中 $\pi$ 的系数是 $1$。反过来，设 $1,e,\pi$ 线性相关。乘以公分母，得到不全为零的整数 $a_0,b_0,c_0$，使 $a_0+b_0e+c_0\pi=0$。若 $c_0=0$，则 $a_0+b_0e=0$。由引理 0，$b_0\ne0$ 时 $|a_0+b_0e|>0$，所以 $b_0=0$，进而 $a_0=0$，矛盾。因此 $c_0\ne0$，$\pi=-a_0/c_0-(b_0/c_0)e\in\mathbb Q+\mathbb Qe$，即 P1 不成立。所以第二条和第三条等价。
4. 若方向 I 不成立，则 $\pi=a/b-e\in\mathbb Q+\mathbb Qe$，P1 不成立。因此 P1 能推出方向 I。

#### (E-T2) 的证明：第一条推出第二条（对每个 $\varepsilon>0$）

5. 设第一条成立，但 $1,e,\pi$ 在 $\mathbb Q$ 上线性相关。由步骤 3，存在整数 $a_0,b_0,c_0$ 使 $a_0+b_0e+c_0\pi=0$，$c_0\ne0$；必要时同时改变三个数的符号，可设 $c_0\ge1$。这三个数都不依赖 $n$。对 $v=(A,B,C)\in\mathbb Q^3$，令
   $$\phi_0(v)=(X,Y):=(c_0A-a_0C,\ c_0B-b_0C).$$
   $\phi_0$ 是 $\mathbb Q$-线性映射，把整向量映为整向量。若 $\Lambda=A+Be+C\pi$，则由 $c_0\pi=-a_0-b_0e$ 得
   $$c_0\Lambda=c_0A+c_0Be-C(a_0+b_0e)=X+Ye.\tag{2.3}$$
6. 若 $\phi_0(v)=0$，则 $A=a_0C/c_0$，$B=b_0C/c_0$，所以 $v=(C/c_0)(a_0,b_0,c_0)$。反过来，$\phi_0(a_0,b_0,c_0)=0$。因此 $\ker\phi_0=\mathbb Q(a_0,b_0,c_0)$，是一维空间。两个线性无关的向量不能都属于它，所以对每个 $n\in\mathcal N$，可以取 $i_n\in\{1,2\}$，使 $(X_n,Y_n)=\phi_0(v_n^{(i_n)})\ne(0,0)$。由 (2.3) 和 T2 的前提，
   $$|X_n+Y_ne|\le c_0\mathcal H_n^{-1-\varepsilon},\qquad|Y_n|\le(c_0+|b_0|)\mathcal H_n.\tag{2.4}$$
7. 若 $Y_n=0$，则 $X_n$ 是非零整数，所以 $1\le c_0\mathcal H_n^{-1-\varepsilon}$，即 $\mathcal H_n\le c_0^{1/(1+\varepsilon)}$。若 $Y_n\ne0$，对引理 0 取参数 $\varepsilon/2$。由 (2.4)，
   $$c_{\varepsilon/2}\bigl((c_0+|b_0|)\mathcal H_n\bigr)^{-1-\varepsilon/2}\le|X_n+Y_ne|\le c_0\mathcal H_n^{-1-\varepsilon},$$
   即 $\mathcal H_n^{\varepsilon/2}\le c_0(c_0+|b_0|)^{1+\varepsilon/2}/c_{\varepsilon/2}$。两种情形的上界都只依赖 $b_0,c_0,\varepsilon$，所以 $\mathcal H_n$（$n\in\mathcal N$）有界。这与沿 $\mathcal N$ 有 $\mathcal H_n\to\infty$ 矛盾。因此第二条成立。

#### (E-T2) 的证明：第二条推出第一条（$0<\varepsilon<1$）

以下假设 $1,e,\pi$ 在 $\mathbb Q$ 上线性无关。对 $v=(A,B,C)\in\mathbb Z^3$，记 $\Lambda(v)=A+Be+C\pi$，$\nu(v)=\max(|B|,|C|)$。由线性无关性，只要 $v\ne0$，就有 $\Lambda(v)\ne0$。

8. **（最小值存在）** 对整数 $R\ge1$，令
   $$\lambda(R)=\min\{|\Lambda(v)|:v\in\mathbb Z^3,\ 1\le\nu(v)\le R\}.$$
   满足 $1\le\max(|B|,|C|)\le R$ 的整数对 $(B,C)$ 只有有限多个，且至少有一个。对其中每一对，当 $A$ 取遍整数时，$|A+Be+C\pi|$ 在最接近 $-(Be+C\pi)$ 的整数处取得最小值。因此 $\lambda(R)$ 是有限个数的最小值，能够取到。能取到最小值的 $v$ 都不为零，所以 $\lambda(R)>0$。集合随 $R$ 增大，所以 $\lambda$ 不增。
9. **（上界）** 考虑按标号计的 $(R+1)^2+1$ 个点：$\{Be+C\pi\}$（$0\le B,C\le R$）和 $1$，其中 $\{x\}=x-\lfloor x\rfloor\in[0,1)$。它们都在 $[0,1]$ 中。将这些点按大小排列，相等的点任意排列。$(B,C)=(0,0)$ 对应的点是 $0$，其他点都不小于它；最后一个点是 $1$。相邻点的 $(R+1)^2$ 个间隔之和为 $1$，所以有一个间隔 $\ell\le(R+1)^{-2}<1$。
   - 若两端是由不同的 $(B,C)$ 和 $(B',C')$ 给出的小数部分，则 $(B'-B)e+(C'-C)\pi$ 与 $\ell$ 或 $-\ell$ 相差一个整数。因此存在 $A\in\mathbb Z$，使 $v=(A,B'-B,C'-C)$ 满足 $1\le\nu(v)\le R$ 和 $|\Lambda(v)|=\ell$。
   - 若右端是 $1$，左端由 $(B,C)$ 给出，则 $(B,C)\ne(0,0)$；否则 $\ell=1$，矛盾。此时 $Be+C\pi$ 与 $-\ell$ 相差一个整数，所以存在 $A\in\mathbb Z$，使 $v=(A,B,C)$ 满足 $1\le\nu(v)\le R$ 和 $|\Lambda(v)|=\ell$。

   因此
   $$0<\lambda(R)\le(R+1)^{-2}\qquad(R\ge1).\tag{2.5}$$
10. **（记录值与极小点）** 令 $R_1=1$。取定 $R_k$ 后，由 (2.5)，$\lambda(R)\to0$，而 $\lambda(R_k)>0$，所以存在 $R>R_k$ 使 $\lambda(R)<\lambda(R_k)$；取最小的这样的 $R$ 作为 $R_{k+1}$。于是 $(R_k)_{k\ge1}$ 是严格递增的整数列，所以 $R_k\to\infty$；并且 $\lambda(R_{k+1})<\lambda(R_k)$。由 $R_{k+1}$ 的最小性和 $\lambda$ 不增，对每个满足 $R_k\le R\le R_{k+1}-1$ 的整数 $R$，都有 $\lambda(R)=\lambda(R_k)$。特别地，
    $$\lambda(R_{k+1}-1)=\lambda(R_k)\qquad(k\ge1).\tag{2.6}$$
    对每个 $k\ge1$，由步骤 8，可取 $v_k\in\mathbb Z^3$，使 $1\le\nu(v_k)\le R_k$，$|\Lambda(v_k)|=\lambda(R_k)$。**此时 $\nu(v_k)=R_k$**：$k=1$ 时由 $R_1=1$ 得到。设 $k\ge2$。若 $\nu(v_k)\le R_k-1$，则由 $\lambda$ 的定义和 (2.6)，$\lambda(R_k)=|\Lambda(v_k)|\ge\lambda(R_k-1)=\lambda(R_{k-1})$，与 $\lambda(R_k)<\lambda(R_{k-1})$ 矛盾。
11. **（相邻极小点线性无关）** 假设对某个 $k\ge1$，$v_k$ 和 $v_{k+1}$ 在 $\mathbb Q$ 上线性相关。两个向量都不为零，所以存在 $\rho\in\mathbb Q^*$，使 $v_{k+1}=\rho v_k$。比较 $\nu$ 的值，得 $|\rho|=R_{k+1}/R_k>1$。因为 $\Lambda$ 是线性的，且 $\Lambda(v_k)\ne0$，所以
    $$\lambda(R_{k+1})=|\Lambda(v_{k+1})|=|\rho||\Lambda(v_k)|>|\Lambda(v_k)|=\lambda(R_k),$$
    与 $\lambda(R_{k+1})<\lambda(R_k)$ 矛盾。因此 $v_k$ 和 $v_{k+1}$ 线性无关。
12. **（两个形式都小）** 由 (2.6) 和 (2.5)（取 $R=R_{k+1}-1\ge R_k\ge1$），
    $$|\Lambda(v_k)|=\lambda(R_{k+1}-1)\le R_{k+1}^{-2}.$$
    又有 $|\Lambda(v_{k+1})|=\lambda(R_{k+1})\le(R_{k+1}+1)^{-2}<R_{k+1}^{-2}$。
13. **（共用的高上界）** 令 $\kappa_0=1+e+\pi$，$\mathcal H_k=\kappa_0R_{k+1}$。设 $v=(A,B,C)\in\{v_k,v_{k+1}\}$，则 $\nu(v)\le R_{k+1}$，且由步骤 12，$|\Lambda(v)|\le1\le R_{k+1}$。因此
    $$|A|\le|\Lambda(v)|+|B|e+|C|\pi\le(1+e+\pi)R_{k+1}=\mathcal H_k.$$
    又 $|B|,|C|\le R_{k+1}\le\mathcal H_k$，所以 $v_k$ 和 $v_{k+1}$ 的高都不超过 $\mathcal H_k$。并且 $\mathcal H_k\ge1$，$\mathcal H_k\to\infty$。
14. **（指数）** 不等式 $R_{k+1}^{-2}\le\mathcal H_k^{-1-\varepsilon}=(\kappa_0R_{k+1})^{-1-\varepsilon}$ 等价于 $R_{k+1}^{1-\varepsilon}\ge\kappa_0^{1+\varepsilon}$。因为 $0<\varepsilon<1$，且 $R_{k+1}\to\infty$，所以存在只依赖 $\varepsilon$ 和序列 $(R_k)$ 的 $k_0\ge1$，使这个不等式对所有 $k\ge k_0$ 成立。取 $\mathcal N=\{k:k\ge k_0\}$，并对 $k\in\mathcal N$ 取 $v_k^{(1)}=v_k$，$v_k^{(2)}=v_{k+1}$，$\mathcal H_k=\kappa_0R_{k+1}$。由步骤 11–13 和这里的不等式，T2 的全部前提都成立。$\square$

---

## 3. 引理 R10-A

### 陈述

设 $z_0\in\mathbb Q^*$，$\beta=1/z_0$。设 $r\ge1$，$G_1,\dots,G_r\in\mathbb Q[[z]]$。对 $m\ge0$，令 $D_m:=D_m(G_1,\dots,G_r)$ 为“约定”中的最小公分母，即清去每个 $G_i$ 在下标 $0,\dots,m$ 处的系数分母的最小正整数。$r=1$ 就是只有一个 $G$ 的情形。

**(a)（不限制系数增长的形式）** 把 $z_0$ 写成 $z_0=a/b$，其中 $a\in\mathbb Z$，$b$ 是正整数，不要求既约。设 $P,Q,S_1,\dots,S_r\in\mathbb Z[z]$，$Q\ne0$，$d=\deg Q$，$M$ 是整数，且
$$P+Qe^{\beta z}+\sum_{i=1}^rS_iG_i=O(z^M),\qquad\boldsymbol{M>d}.$$
记
$$L=\max(d,M-1),\quad X=D_{M-1}b^LQ(z_0),\quad E=D_{M-1}b^L\lVert Q\rVert_\infty(d+1)\max(1,|z_0|)^d.$$
则 $X\in\mathbb Z$，并且对每个 $\varepsilon>0$ 和引理 0 中的 $c_\varepsilon$，
$$X=0\quad\text{或}\quad(M-d)!\le\frac e{c_\varepsilon}\,E^{2+\varepsilon}.\tag{R10.1}$$
由于 $D_{M-1}b^L\ne0$，$X=0$ 等价于 $Q(z_0)=0$。

**(b)** 另设实数 $\Gamma>1$、$K\ge1$。存在只依赖 $z_0,\Gamma,K$ 的常数 $c>0$，使下面的结论对每个整数 $N\ge2$ 成立。设 $D_m\le\Gamma^{m+1}$ 对一切 $m\ge0$ 成立，$P,Q,S_i\in\mathbb Z[z]$，$Q\ne0$，$d=\deg Q\le KN$，$\lVert Q\rVert_\infty\le\Gamma^N$，$M$ 是满足 $1\le M\le KN$ 的整数，并且 $P+Qe^{\beta z}+\sum_iS_iG_i=O(z^M)$。若
$$M-d\ge\frac{cN}{\log N},$$
则 $Q(z_0)=0$，**即取值后 $e$ 的系数 $Q(z_0)$ 为零**。

(a) 和 (b) 都不限制 $P,S_i$ 的次数和系数大小，也不要求 $G_i$ 在 $z_0$ 处收敛。它们不说明 $S_i(z_0)G_i(z_0)$（在有定义时）与 $e$ 有什么关系。

### 依赖

引理 0、(F1)–(F3)、S1–S4。

### (a) 的证明

1. **（整性）** 记 $D=D_{M-1}$，$q_k=[z^k](Qe^{\beta z})\in\mathbb Q$。因为 $M>d\ge0$，所以 $M\ge1$，$D_{M-1}$ 有定义。对 $0\le k<M$，由消失条件，
   $$q_k=-[z^k]P-\sum_{i=1}^r[z^k](S_iG_i).$$
   $S_i$ 的系数是整数，$[z^k](S_iG_i)$ 只用到 $G_i$ 在下标 $0,\dots,k\le M-1$ 处的系数，所以 $Dq_k\in\mathbb Z$。

   令 $T=\sum_{k=0}^{M-1}q_kz^k$，$Y=-Db^LT(z_0)$。因为 $L\ge d$，所以对 $0\le j\le d$，$b^Lz_0^j=a^jb^{L-j}\in\mathbb Z$，从而 $X\in\mathbb Z$。因为 $L\ge M-1$，所以对 $0\le k\le M-1$，$b^Lz_0^k=a^kb^{L-k}\in\mathbb Z$。再由 $Dq_k\in\mathbb Z$ 得 $Y\in\mathbb Z$。

2. **（尾项恒等式）** $Q(z)e^{\beta z}$ 是整函数，它的幂级数 $\sum_kq_kz^k$ 在 $z_0$ 处收敛。因为 $\beta z_0=1$，所以 $Q(z_0)e=\sum_{k\ge0}q_kz_0^k$，从而
   $$Xe+Y=Db^L\sum_{k\ge M}q_kz_0^k.\tag{3.1}$$

3. **（尾项的上界）** 设 $k\ge M$。因为 $M>d$，所以 $q_k=\sum_{j=0}^dQ_j\beta^{k-j}/(k-j)!$。由 $\beta z_0=1$ 得
   $$q_kz_0^k=\sum_{j=0}^d\frac{Q_jz_0^j}{(k-j)!}.$$
   取绝对值后，对 $k\ge M$ 求和。各项非负，可以交换求和次序；再由 (F1) 和 $M-j\ge M-d$，
   $$\sum_{k\ge M}|q_kz_0^k|\le\lVert Q\rVert_\infty\sum_{j=0}^d|z_0|^j\sum_{i\ge M-j}\frac1{i!}
   \le\lVert Q\rVert_\infty(d+1)\max(1,|z_0|)^d\,\frac e{(M-d)!}.$$
   结合 (3.1)，得 $|Xe+Y|\le eE/(M-d)!$。由 $|Q(z_0)|\le\lVert Q\rVert_\infty(d+1)\max(1,|z_0|)^d$ 得 $|X|\le E$。

4. **（下界）** 设 $X\ne0$。在引理 0 中，常数项取 $Y$，$e$ 的非零系数取 $X$。再用 $|X|\le E$，得
   $$c_\varepsilon E^{-1-\varepsilon}\le c_\varepsilon|X|^{-1-\varepsilon}\le|Xe+Y|\le\frac{eE}{(M-d)!}.$$
   整理后即得 (R10.1)。$\square$

### (b) 的证明

5. **（常数的选取顺序）** 常数按下面的顺序选取，后一项只使用前面已经取定的量：
   - 取 $\varepsilon=1$，引理 0 给出 $c_1=1/152$；
   - 取 $z_0=a/b$ 的既约表示，其中 $b\ge1$；
   - 令 $\mathcal A:=(K+1)\log\Gamma+K\log b+K+K\log\max(1,|z_0|)$；
   - 令 $c:=\max\bigl(e,\ 2(2+\log152+3\mathcal A)\bigr)$。

   $\mathcal A$ 和 $c$ 只依赖 $z_0,\Gamma,K$，与 $N,P,Q,S_i,M,r$ 和 $G_i$ 无关。下面没有使用“$N$ 充分大”的条件。

6. **（$m=M-d$ 的阶乘的下界）** 设 $N\ge2$，且 (b) 的条件全部成立。令 $x=cN/\log N$，$m=M-d$。由 (F3)，$\log N\le N/e$，所以 $x\ge ce\ge1$。于是整数 $m\ge x\ge1$，特别地 $M>d$，(a) 的前提成立。

   函数 $t\log t-t$ 在 $[1,\infty)$ 上的导数为 $\log t\ge0$，所以不减。由 (F2)，
   $$\log m!\ge m\log m-m\ge x\log x-x=x(\log N+\log c-\log\log N-1).$$
   因为 $c\ge e$，所以 $\log c-1\ge0$。对 $u=\log N>0$ 用 (F3)，得 $\log\log N\le(\log N)/e$。因此
   $$\log m!\ge x\Bigl(1-\frac1e\Bigr)\log N=\Bigl(1-\frac1e\Bigr)cN\ge\frac c2N,$$
   最后一步用到 $e>2$。

7. **（$E$ 的上界）** 因为 $M>d$，所以 $L=M-1\le KN$。又有 $D_{M-1}\le\Gamma^M\le\Gamma^{KN}$，$\lVert Q\rVert_\infty\le\Gamma^N$，$\log(d+1)\le d\le KN$。所以
   $$\log E\le KN\log\Gamma+KN\log b+N\log\Gamma+KN+KN\log\max(1,|z_0|)=\mathcal AN.$$

8. **（结论）** 假设 $X\ne0$。取 $\varepsilon=1$，由 (R10.1) 和步骤 7，
   $$\log m!\le1+\log152+3\log E\le1+\log152+3\mathcal AN<(2+\log152+3\mathcal A)N\le\frac c2N,$$
   其中严格不等号只需 $N\ge1$；本处 $N\ge2$。这与步骤 6 矛盾。所以 $X=0$，由 (a) 得 $Q(z_0)=0$。$\square$

---

## 4. 引理 R10-G

### 4.1 第 1 点

**陈述。** 设 $A,A',B,C\in\mathbb Z$，$B,C\ge1$，$g=\gcd(B,C)$，$\Lambda^{(e)}=Be-A$，$\Lambda^{(\pi)}=C\pi-A'$。

(i) 方程 $uB=vC$ 的全部整数解是 $(u,v)=t\,(C/g,B/g)$，$t\in\mathbb Z$。其中分量都为正的解里，$(C/g,B/g)$ 的两个分量同时最小。

(ii) $\dfrac{AC+A'B}g\in\mathbb Z$，并且
$$\frac Cg\Lambda^{(e)}+\frac Bg\Lambda^{(\pi)}=\frac{BC}g(e+\pi)-\frac{AC+A'B}g.\tag{4.1}$$

**依赖。** S1。

**证明。**
1. 记 $B=gB_1$，$C=gC_1$，则 $\gcd(B_1,C_1)=1$。$uB=vC$ 等价于 $uB_1=vC_1$。若这个等式成立，则 $C_1\mid uB_1$。由互素得 $C_1\mid u$，写成 $u=tC_1$。代入并约去 $C_1\ge1$，得 $v=tB_1$。反过来，每个 $(tC_1,tB_1)$ 都满足方程。两个分量都为正等价于 $t\ge1$，此时两个分量都在 $t=1$ 处取得最小值。这就是 (i)。
2. $g\mid C$ 且 $g\mid B$，所以 $g\mid AC+A'B$。把两个形式的定义代入 (4.1) 左边并展开，即得右边。这就是 (ii)。$\square$

### 4.2 第 2 点

**设定。** 固定一族 $e$ 形式 $\mathcal E\subset\mathbb Z\times\mathbb Z_{\ge1}$，其中 $(A,B)$ 表示 $Be-A$。例如，取引理 0 证明的步骤 3 中的序列，令 $\mathcal E=\{(P_j,Q_j):j\ge0\}$。再固定 $0<\tau\le1$、$\kappa>0$ 和一族 $\pi$ 形式 $\mathcal P\subset\mathbb Z\times\mathbb Z_{\ge1}$，其中 $(A',C)$ 表示 $C\pi-A'$，并假设
$$|C\pi-A'|\ge\kappa C^{-\tau}\qquad\text{对每个 }(A',C)\in\mathcal P\text{ 成立}.\tag{4.2}$$
$\tau,\kappa$ 对整个 $\mathcal P$ 一致。设 $(A_n,B_n)\in\mathcal E$，$(A_n',C_n)\in\mathcal P$（$n\ge1$），并且 $C_n\to\infty$。记 $g_n=\gcd(B_n,C_n)$，$\Lambda_n^{(e)}=B_ne-A_n$，$\Lambda_n^{(\pi)}=C_n\pi-A_n'$。

**“三角不等式的证法”**在这里只指下面这种做法：对每个 $n$，取整数对 $(u_n,v_n)\ne(0,0)$ 使 $u_nB_n=v_nC_n$，并证明
$$|u_n|\,|\Lambda_n^{(e)}|+|v_n|\,|\Lambda_n^{(\pi)}|\to0.\tag{4.3}$$
由此可得 $u_n\Lambda_n^{(e)}+v_n\Lambda_n^{(\pi)}\to0$。利用两项相消的证法不在讨论范围内。

**陈述。**

(i) 若 (4.3) 对某一列这样的 $(u_n,v_n)$ 成立，则它对 $(C_n/g_n,B_n/g_n)$ 也成立。后者等价于
$$\frac{C_n}{g_n}|\Lambda_n^{(e)}|\to0\quad\text{且}\quad\frac{B_n}{g_n}|\Lambda_n^{(\pi)}|\to0.\tag{4.4}$$

(ii) 若 (4.4) 成立，则对每个 $\varepsilon'>0$，存在只依赖 $\varepsilon',\kappa$ 的常数 $\kappa'>0$，以及 $n_0\ge1$，使
$$g_n\ge\kappa'\,C_n^{(1-\tau)/2-\varepsilon'}\qquad(n\ge n_0).\tag{4.5}$$
常数 $\kappa'$ 与 $n$ 和 $C_n$ 无关；$n_0$ 可以依赖所取的序列。若 $\tau<1$，取 $0<\varepsilon'<(1-\tau)/2$，则由 $C_n\to\infty$ 得 $g_n\to\infty$，而且增长速度至少是 $C_n$ 的一个固定正幂。

(iii) 设 $\tau=1$，则 (4.5) 的指数是 $-\varepsilon'$。对任意固定的 $\varepsilon'>0$ 和 $\kappa'>0$（包括 (ii) 中的 $\kappa'$，它可以大于 1），存在只依赖 $\varepsilon',\kappa'$ 和序列 $(C_n)$ 的 $n_1\ge1$，使得对一切 $n\ge n_1$，不论 (4.4) 是否成立，都有
$$\kappa'C_n^{-\varepsilon'}\le1\le g_n.$$
若 $\kappa'\le1$，则可取 $n_1=1$，即上式对所有 $n\ge1$ 成立。因此，(4.5) 从某个 $n$ 起可以由平凡下界 $g_n\ge1$ 推出；(ii) 中“存在 $n_0$，使 (4.5) 对 $n\ge n_0$ 成立”这个结论，没有给出超出 $g_n\ge1$ 的信息。若 $\kappa'>1$，这里不断言上式对所有 $n\ge1$ 成立。

(iv) 设对每个 $n\ge1$ 都有 $B_n=t_nC_n$，其中 $t_n\ge1$ 是整数，则对每个 $n\ge1$ 都有 $g_n=C_n$。对任意固定的 $\varepsilon'>0$ 和 $\kappa'>0$（包括 (ii) 中的 $\kappa'$），存在只依赖 $\tau,\varepsilon',\kappa'$ 和序列 $(C_n)$ 的 $n_1\ge1$，使得对一切 $n\ge n_1$，不论 (4.4) 是否成立，(4.5) 中的不等式都成立。若 $\kappa'\le1$，则可取 $n_1=1$，即这个不等式对所有 $n\ge1$ 成立。因此，对这样的序列，(ii) 中“存在 $n_0$，使 (4.5) 对 $n\ge n_0$ 成立”这个结论不构成额外限制。若 $\kappa'>1$，这里不断言 (4.5) 对所有 $n\ge1$ 成立。

以上各条没有给出 $g_n$ 的无条件非平凡下界，也没有说 (4.5) 足以推出 (4.4)。

**依赖。** 引理 0、4.1、S1、S3、S4（实数幂的运算律和极限）。

**证明。**
1. **(i)** 由 4.1(i)，$(u_n,v_n)=t_n(C_n/g_n,B_n/g_n)$，其中 $t_n\in\mathbb Z$。因为 $(u_n,v_n)\ne(0,0)$，所以 $|t_n|\ge1$。把 $(u_n,v_n)$ 换成 $(C_n/g_n,B_n/g_n)$ 后，(4.3) 左边变为原来的 $1/|t_n|$，所以仍趋于 0。两个非负数列之和趋于 0，当且仅当两个数列都趋于 0：和趋于 0 时，两个数列都夹在 0 与和之间；反方向由极限的加法得到。
2. **(ii)** 令 $\varepsilon=2\varepsilon'$，$c_\varepsilon$ 取引理 0 中的常数。由 (4.4)，可取 $n_0$，使 $n\ge n_0$ 时，两个乘积都不超过 1。设 $n\ge n_0$，并略去下标 $n$。对 $|Be-A|$ 用引理 0，对 $\pi$ 形式用 (4.2)，得
   $$c_\varepsilon\,C\,B^{-1-\varepsilon}\le C|\Lambda^{(e)}|\le g,\qquad\kappa\,B\,C^{-\tau}\le B|\Lambda^{(\pi)}|\le g.$$
   于是 $C\le c_\varepsilon^{-1}gB^{1+\varepsilon}$，$B\le\kappa^{-1}gC^\tau$。把后一式代入前一式，
   $$C\le c_\varepsilon^{-1}\kappa^{-1-\varepsilon}\,g^{2+\varepsilon}\,C^{\tau(1+\varepsilon)},\qquad\text{即}\qquad
   g\ge(c_\varepsilon\kappa^{1+\varepsilon})^{1/(2+\varepsilon)}\,C^{(1-\tau-\tau\varepsilon)/(2+\varepsilon)}.$$
3. 记 $\theta=(1-\tau-\tau\varepsilon)/(2+\varepsilon)$。由 $\tau\le1$，
   $$\frac{1-\tau}2-\theta=\frac{(1-\tau)(2+\varepsilon)-2(1-\tau-\tau\varepsilon)}{2(2+\varepsilon)}=\frac{\varepsilon(1+\tau)}{2(2+\varepsilon)}\le\frac\varepsilon2=\varepsilon'.$$
   因为 $C\ge1$，所以 $C^\theta\ge C^{(1-\tau)/2-\varepsilon'}$。取 $\kappa'=(c_\varepsilon\kappa^{1+\varepsilon})^{1/(2+\varepsilon)}$，即得 (4.5)。因为 $\varepsilon=2\varepsilon'$，所以 $\kappa'$ 只依赖 $\varepsilon',\kappa$。当 $\tau<1$ 且 $0<\varepsilon'<(1-\tau)/2$ 时，(4.5) 的指数为正，所以由 $C_n\to\infty$ 得 $g_n\to\infty$。
4. **(iii)** 因为 $\varepsilon'>0$ 且 $C_n\to\infty$，所以 $\kappa'C_n^{-\varepsilon'}\to0$。因此，存在只依赖 $\varepsilon',\kappa'$ 和 $(C_n)$ 的 $n_1$，使得 $n\ge n_1$ 时 $\kappa'C_n^{-\varepsilon'}\le1\le g_n$。若 $\kappa'\le1$，由 $C_n\ge1$ 得，对每个 $n\ge1$ 都有 $\kappa'C_n^{-\varepsilon'}\le1\le g_n$，所以可取 $n_1=1$。证明没有用到 (4.4)。
5. **(iv)** $g_n=\gcd(t_nC_n,C_n)=C_n$。令 $\sigma=1-\bigl((1-\tau)/2-\varepsilon'\bigr)=(1+\tau)/2+\varepsilon'>0$。由于 $g_n=C_n$，(4.5) 中的不等式等价于 $\kappa'\le C_n^{\sigma}$。因为 $C_n\to\infty$，所以存在只依赖 $\tau,\varepsilon',\kappa'$ 和 $(C_n)$ 的 $n_1$，使这个不等式对一切 $n\ge n_1$ 成立。若 $\kappa'\le1$，由 $C_n\ge1$ 得，对每个 $n\ge1$ 都有 $\kappa'\le1\le C_n^\sigma$，所以可取 $n_1=1$。证明没有用到 (4.4)。$\square$

### 4.3 第 3 点

**引理 D（Dirichlet）。** 对任意 $\alpha\in\mathbb R$ 和整数 $T\ge1$，存在整数 $t$，使 $1\le t\le T$ 且 $\lVert t\alpha\rVert\le1/(T+1)$。

**引理 N。** $\pi$ 是无理数。

**陈述。**

(i) 设 $C$ 是**正整数**，$\eta=\lVert C\pi\rVert$。则 $\eta>0$。设 $\omega>0$ 满足 $T:=\lfloor1/(\omega\eta)\rfloor\ge1$，则存在整数 $t$，使 $1\le t\le T$，并且
$$\lVert tCe\rVert\le\frac1{T+1}<\omega\eta,\qquad\lVert tC\pi\rVert\le T\eta\le\frac1\omega.$$

(ii) 存在正整数序列 $C_n,t_n$ 和整数序列 $A_n,A_n'$（$n\ge1$），使 $\Lambda_n^{(e)}=t_nC_ne-A_n$ 和 $\Lambda_n^{(\pi)}=C_n\pi-A_n'$ 满足：$B_n=t_nC_n$ 时，$g_n=\gcd(B_n,C_n)=C_n$；4.1(i) 中的最小正乘数是 $(1,t_n)$；并且 $|\Lambda_n^{(e)}|\to0$，$t_n|\Lambda_n^{(\pi)}|\to0$。因此
$$\Lambda_n:=\Lambda_n^{(e)}+t_n\Lambda_n^{(\pi)}=t_nC_n(e+\pi)-(A_n+t_nA_n')\to0.\tag{4.6}$$
$\Lambda_n$ 是 $e$ 和 $\pi$ 的系数相等的整系数形式。

(iii) (ii) **没有**证明 $\Lambda_n\ne0$ 对无穷多个 $n$ 成立。若存在 $a\in\mathbb Z$ 和整数 $b\ge1$ 使 $b(e+\pi)=a$，则对 (ii) 中的任何序列，从某个 $n$ 起都有 $\Lambda_n=0$。

**依赖。** 引理 D 和 N（都在下面证明）、4.1、S1、S3、S4。

**引理 D 的证明。** 考虑 $[0,1]$ 中按标号计的 $T+2$ 个点：$\{j\alpha\}$（$0\le j\le T$）和 $1$。这里 $\{x\}=x-\lfloor x\rfloor\in[0,1)$。将它们按大小排列，相等的点任意排列。$\{0\alpha\}=0$，且所有 $\{j\alpha\}<1$，所以最小值是 0，最后一个点是 1。相邻点的 $T+1$ 个间隔之和为 1，所以有一个间隔 $\ell\le1/(T+1)$。
- 若这个间隔的两端是 $\{i\alpha\}$ 和 $\{j\alpha\}$（$i\ne j$），取 $t=|i-j|$，则 $1\le t\le T$。$t\alpha$ 与 $\ell$ 或 $-\ell$ 相差一个整数，所以 $\lVert t\alpha\rVert\le\ell$。
- 若右端是 1，左端是 $\{i\alpha\}$，则 $i\ne0$；否则 $\ell=1>1/(T+1)$。取 $t=i$，得 $\lVert t\alpha\rVert\le1-\{i\alpha\}=\ell$。$\square$

**引理 N 的证明。** 假设 $\pi=p/q$，其中 $p,q$ 是正整数。对 $n\ge1$，令
$$f(x)=\frac{x^n(p-qx)^n}{n!},\qquad H=\sum_{k=0}^n(-1)^kf^{(2k)}.$$
1. 把 $f$ 写成 $\frac1{n!}\sum_{i=n}^{2n}\gamma_ix^i$，其中 $\gamma_i\in\mathbb Z$。若 $k<n$ 或 $k>2n$，则 $f^{(k)}(0)=0$；若 $n\le k\le2n$，则 $f^{(k)}(0)=k!\gamma_k/n!\in\mathbb Z$。将 $\pi=p/q$ 代入定义得 $f(\pi-x)=f(x)$，所以 $f^{(k)}(\pi)=(-1)^kf^{(k)}(0)\in\mathbb Z$。因此 $H(0),H(\pi)\in\mathbb Z$。
2. $f$ 的次数是 $2n$，所以 $f^{(2n+2)}=0$，从而 $H+H''=f$。于是 $(H'\sin x-H\cos x)'=(H''+H)\sin x=f\sin x$，所以
   $$I_n:=\int_0^\pi f(x)\sin x\,dx=H(\pi)+H(0)\in\mathbb Z.$$
3. 在 $(0,\pi)$ 上，$0<x<\pi$，$0<p-qx<p$，$0<\sin x\le1$，所以 $0<f(x)\sin x\le(\pi p)^n/n!$。因此 $0<I_n\le\pi(\pi p)^n/n!$。当 $n\to\infty$ 时，右边趋于 0。所以 $n$ 充分大时 $0<I_n<1$，与 $I_n\in\mathbb Z$ 矛盾。$\square$

**(i)–(iii) 的证明。**
1. **(i)** 若 $\eta=0$，则 $C\pi\in\mathbb Z$。由于 $C\ge1$，这意味着 $\pi\in\mathbb Q$，与引理 N 矛盾。所以 $\eta>0$。对 $\alpha=Ce$ 和 $T$ 用引理 D，得到整数 $t$，使 $1\le t\le T$ 且 $\lVert tCe\rVert\le1/(T+1)$。由 $T+1>1/(\omega\eta)$ 得 $1/(T+1)<\omega\eta$。取整数 $A'$，使 $|C\pi-A'|=\eta$，则 $|tC\pi-tA'|=t\eta$。所以 $\lVert tC\pi\rVert\le t\eta\le T\eta\le1/\omega$。
2. **(ii)** 对每个 $n\ge1$，将引理 D 用于 $\alpha=\pi$ 和 $T=n$，得到正整数 $C_n\le n$，使 $\eta_n:=\lVert C_n\pi\rVert\le1/(n+1)$。由引理 N，$\eta_n>0$。令 $\omega_n=\eta_n^{-1/2}$，则 $\omega_n\to\infty$，$\omega_n\eta_n=\eta_n^{1/2}\to0$。又 $\omega_n\eta_n<1$，所以 $T_n=\lfloor1/(\omega_n\eta_n)\rfloor\ge1$。由 (i) 取得 $t_n$。
   - 取整数 $A_n$ 和 $A_n'$，使 $|t_nC_ne-A_n|=\lVert t_nC_ne\rVert$，$|C_n\pi-A_n'|=\eta_n$。则
     $$|\Lambda_n^{(e)}|<\omega_n\eta_n\to0,\qquad t_n|\Lambda_n^{(\pi)}|=t_n\eta_n\le T_n\eta_n\le\frac1{\omega_n}\to0.$$
   - 令 $B_n=t_nC_n$，则 $g_n=\gcd(t_nC_n,C_n)=C_n$。由 4.1(i)，最小正乘数为 $(C_n/g_n,B_n/g_n)=(1,t_n)$。把两个形式的定义代入，得到 (4.6) 中的等式；再由三角不等式得到其中的极限。
3. **(iii)** 若 $b(e+\pi)=a$，则 $b\Lambda_n=t_nC_na-b(A_n+t_nA_n')\in\mathbb Z$。因为 $\Lambda_n\to0$，所以 $n$ 充分大时 $|b\Lambda_n|<1$，从而 $\Lambda_n=0$。$\square$

---

## 5. C-3：用 $F(N)$ 逼近 $\pi$

### 陈述

令
$$F(z)=4\int_0^z\frac{e^{-t}\sin t}t\,dt,$$
其中被积函数在 $t=0$ 处取极限值 $1$。对 $k\ge0$，记 $s_k=\operatorname{Im}((-1+i)^k)$，则 $s_k\in\mathbb Z$。

**(a)（系数）** $F$ 是整函数，并且 $F(z)=4\displaystyle\sum_{k\ge1}\frac{s_k}{k\cdot k!}z^k$。

**(b)（E-函数条件）** 本文件使用下面的定义。**定义 E**：设 $f=\sum_{k\ge0}\frac{a_k}{k!}z^k$，其中 $a_k\in\mathbb Q$。如果它满足下面两条，就称 $f$ 满足定义 E：
- (E1) $f$ 满足一个非零的齐次线性微分方程，方程的系数属于 $\mathbb Q[z]$；
- (E2) 存在常数 $\mathcal C\ge1$ 和正整数序列 $(d_k)_{k\ge0}$，使得对每个 $k\ge0$，都有 $|a_k|\le\mathcal C^{k+1}$，$d_k\le\mathcal C^{k+1}$，并且 $d_ka_0,\dots,d_ka_k\in\mathbb Z$。

$F$ 满足定义 E。(E1) 中的方程可取为
$$zF'''+(2+2z)F''+(2+2z)F'=0,\tag{5.1}$$
(E2) 中可取 $\mathcal C=16$。定义 E 与文献中“E-函数”定义的关系见 [GAP-1]。

**(c)（积分）** $\displaystyle\int_0^\infty\frac{e^{-t}\sin t}t\,dt=\frac\pi4$。

**(d)（尾项界）** 对每个整数 $N\ge1$，$|\pi-F(N)|\le4e^{-N}/N$。

**(e)（渐近式及误差界）** 对每个整数 $N\ge1$，
$$\pi-F(N)=\frac{2\sqrt2\,e^{-N}}N\Bigl(\sin\bigl(N+\tfrac\pi4\bigr)+r_N\Bigr),\qquad|r_N|\le\frac{\sqrt2}N.$$

**(f)（非零）** 对每个整数 $N\ge3$，$\pi-F(N)$ 与 $\pi-F(N+1)$ 中至少有一个非零。因此 $\pi-F(N)\ne0$ 对无穷多个 $N$ 成立。

**(g)（推论）** 若 $a\in\mathbb Z$ 和整数 $b\ge1$ 满足 $e+\pi=a/b$，则对每个整数 $N\ge1$，
$$|a-be-bF(N)|=b|\pi-F(N)|\le\frac{4be^{-N}}N,\tag{5.2}$$
并且左边对无穷多个 $N$ 非零。

**(h)（与方向 I 等价，类别 3）** 考虑下面的命题：对每个 $a\in\mathbb Z$ 和每个整数 $b\ge1$，存在无穷多个整数 $N\ge1$，使
$$|a-be-bF(N)|>\frac{4be^{-N}}N.\tag{R10.2}$$
这个命题**当且仅当**方向 I 成立时成立。这是**类别 3 的等价改写**，没有降低原问题的难度。

以上各条不断言 $F(N)$ 是有理数或无理数，也没有给出 $F(N)$ 的有理逼近。没有证明 $F(N)$ 是有理数，因此这里不能把 (5.2) 的左边当作固定分母的整系数形式。

### 依赖

引理 P（在下面证明，用到 (F3)）、(F4)、S1、S3、S4。不依赖引理 0 和 $\pi$ 的无理性。

**引理 P。** 对每个整数 $n\ge1$，$\prod_{p\le n}p\le4^n$（$p$ 取遍素数，空积为 1），并且 $\operatorname{lcm}(1,\dots,n)\le16^n$。

### 引理 P 的证明

1. **（素数乘积）** 对 $n$ 用强归纳法。$n=1$ 时乘积是 $1$，$n=2$ 时是 $2$，不等式都成立。设 $n\ge3$，且结论对所有更小的正整数成立。
   - 若 $n$ 是偶数，则 $n$ 不是素数。乘积与 $n-1$ 时相同，所以不超过 $4^{n-1}\le4^n$。
   - 若 $n=2m+1$（$m\ge1$），设素数 $p$ 满足 $m+1<p\le2m+1$。$p$ 整除 $(2m+1)!$，但不整除 $m!(m+1)!$，所以 $p$ 整除 $\binom{2m+1}m$。这些素数两两不同，它们的乘积也整除这个二项式系数。又因为 $\binom{2m+1}m=\binom{2m+1}{m+1}$ 是 $2^{2m+1}=\sum_i\binom{2m+1}i$ 中两个不同位置上的项，所以 $\binom{2m+1}m\le4^m$。由于 $m+1<n$，归纳假设给出 $\prod_{p\le n}p\le4^{m+1}\cdot4^m=4^{2m+1}$。
2. **（最小公倍数）** $\operatorname{lcm}(1,\dots,n)=\prod_{p\le n}p^{\alpha_p}$，其中 $\alpha_p$ 是使 $p^{\alpha}\le n$ 的最大整数 $\alpha$。
   - 若 $p>\sqrt n$ 且 $p\le n$，则 $p^2>n$，所以 $\alpha_p=1$。由步骤 1，这些素数因子的乘积不超过 $4^n$。
   - 若 $p\le\sqrt n$，则 $p^{\alpha_p}\le n$。这样的 $p$ 至多有 $\sqrt n$ 个，所以这些因子的乘积不超过 $n^{\sqrt n}$。
   - 在 $\log x\le x-1$ 中取 $x=1/2$，得 $\log2\ge1/2$。又 $e>2$（由指数级数），所以 $\log2>1/e$。令 $x=\sqrt n$，由 (F3) 得 $\log x\le x/e\le x\log2$。因此 $\sqrt n\log n=2x\log x\le2x^2\log2=n\log4$，即 $n^{\sqrt n}\le4^n$。

   所以 $\operatorname{lcm}(1,\dots,n)\le4^n\cdot4^n=16^n$。$\square$

### (a)–(h) 的证明

1. **(a)** 因为 $-1+i$ 的幂都属于 $\mathbb Z[i]$，所以 $s_k\in\mathbb Z$，且 $s_0=0$。对复数 $t$，由 Euler 公式，
   $$e^{-t}\sin t=\frac{e^{(-1+i)t}-e^{(-1-i)t}}{2i}=\sum_{k\ge0}\frac{(-1+i)^k-(-1-i)^k}{2i\,k!}t^k=\sum_{k\ge1}\frac{s_k}{k!}t^k.$$
   这个级数在整个 $\mathbb C$ 上收敛，所以 $e^{-t}\sin t/t=\sum_{k\ge1}s_kt^{k-1}/k!$ 是整函数。它在 $0$ 处的值为 $s_1=1$。逐项积分即得 (a)。

2. **(b)，(E1)** 令 $u=zF'=4e^{-z}\sin z$。则 $u'=4e^{-z}(\cos z-\sin z)$，$u''=-8e^{-z}\cos z$，所以 $u''+2u'+2u=0$。将 $u'=F'+zF''$ 和 $u''=2F''+zF'''$ 代入，得
   $$zF'''+2F''+2F'+2zF''+2zF'=0.$$
   这就是 (5.1)，其中 $F'''$ 的系数 $z$ 不为零。

3. **(b)，(E2)** 由 (a)，$a_0=0$，且当 $k\ge1$ 时 $a_k=4s_k/k$。因为 $|s_k|\le|-1+i|^k=2^{k/2}$，所以对每个 $k\ge0$，$|a_k|\le4\cdot2^{k/2}\le16^{k+1}$。令 $d_0=1$；当 $k\ge1$ 时，令 $d_k=\operatorname{lcm}(1,\dots,k)$。对 $1\le j\le k$，由 $j\mid d_k$ 得 $d_ka_j=4s_jd_k/j\in\mathbb Z$。由引理 P，$d_k\le16^k\le16^{k+1}$；$k=0$ 时也有 $d_0=1\le16$。所以可取 $\mathcal C=16$。

4. **(c)** 对 $s>0$，令 $I(s)=\int_0^\infty e^{-st}\frac{\sin t}t\,dt$。由 $|\sin t/t|\le1$，这个积分绝对收敛，且 $|I(s)|\le1/s$。
   - **求导。** 对实数 $x$，由指数级数得 $|e^x-1-x|\le\frac{x^2}2e^{|x|}$，因为当 $n\ge2$ 时 $n!\ge2\,(n-2)!$。设 $0<|h|<s$。取 $x=-ht$，得
     $$\left|\frac{e^{-ht}-1}h+t\right|\le\frac{|h|t^2}2e^{|h|t}.$$
     将两边乘以 $e^{-st}|\sin t|/t$，并用 $|\sin t|\le1$，得
     $$\left|\frac{I(s+h)-I(s)}h+\int_0^\infty e^{-st}\sin t\,dt\right|\le\frac{|h|}2\int_0^\infty te^{-(s-|h|)t}\,dt=\frac{|h|}{2(s-|h|)^2}.$$
     当 $h\to0$ 时，右边趋于 0，所以 $I'(s)=-\int_0^\infty e^{-st}\sin t\,dt$。
   - **求值。** 当 $s>0$、$x\ge0$ 时，$e^{(-s+i)t}/(-s+i)$ 是 $e^{(-s+i)t}$ 的原函数，且当 $t\to\infty$ 时趋于 0，所以
     $$\int_x^\infty e^{-st}\sin t\,dt=\operatorname{Im}\frac{e^{(-s+i)x}}{s-i}.\tag{5.3}$$
     取 $x=0$，得 $I'(s)=-1/(1+s^2)$。所以 $I(s)+\arctan s$ 在 $(0,\infty)$ 上是常数。令 $s\to\infty$，由 $|I(s)|\le1/s$ 得这个常数等于 $\pi/2$。因此 $I(1)=\pi/2-\pi/4=\pi/4$，这就是 (c)。

5. **(d)** 由 (c) 和 $F$ 的定义，
   $$\pi-F(N)=4\int_N^\infty\frac{e^{-t}\sin t}t\,dt.\tag{5.4}$$
   当 $t\ge N$ 时，被积函数的绝对值不超过 $e^{-t}/N$，所以 $|\pi-F(N)|\le\frac4N\int_N^\infty e^{-t}\,dt=4e^{-N}/N$。

6. **(e)** 在 (5.3) 中取 $s=1$、$x=N$。因为 $1/(1-i)=(1+i)/2$，所以
   $$\int_N^\infty e^{-t}\sin t\,dt=\frac{e^{-N}}2(\sin N+\cos N)=\frac{\sqrt2}2e^{-N}\sin\bigl(N+\tfrac\pi4\bigr),$$
   最后一步用到 $\sin\frac\pi4=\cos\frac\pi4=\frac{\sqrt2}2$。记
   $$\rho_N=\int_N^\infty e^{-t}\sin t\Bigl(\frac1t-\frac1N\Bigr)dt.$$
   当 $t\ge N$ 时，$\left|\frac1t-\frac1N\right|=\frac{t-N}{tN}\le\frac{t-N}{N^2}$，所以
   $$|\rho_N|\le\frac1{N^2}\int_N^\infty(t-N)e^{-t}\,dt=\frac{e^{-N}}{N^2}.$$
   由 (5.4)，$\pi-F(N)=\frac{2\sqrt2e^{-N}}N\sin(N+\frac\pi4)+4\rho_N$。令 $r_N=\dfrac{4\rho_NNe^N}{2\sqrt2}=\sqrt2\,\rho_NNe^N$，则 $|r_N|\le\sqrt2/N$，这就是 (e)。

7. **(f)** 对实数 $x$，记 $\operatorname{d}(x)=\min_{m\in\mathbb Z}|x-m\pi|\in[0,\pi/2]$。由 $|\sin|$ 的周期性和偶性，$|\sin x|=\sin\operatorname{d}(x)$。
   - **相邻的两个整数。** 假设 $\operatorname{d}(N+\frac\pi4)<\frac12$ 且 $\operatorname{d}(N+1+\frac\pi4)<\frac12$。取整数 $m_1,m_2$，使 $|N+\frac\pi4-m_1\pi|<\frac12$，$|N+1+\frac\pi4-m_2\pi|<\frac12$。记 $m=m_2-m_1$，则 $|1-m\pi|<1$。但若 $m=0$，左边等于 1；若 $m\ge1$，由 (F4)，左边等于 $m\pi-1\ge\pi-1>1$；若 $m\le-1$，左边等于 $1+|m|\pi>1$。这三种情形都不可能。

     所以存在 $N'\in\{N,N+1\}$，使 $\operatorname{d}(N'+\frac\pi4)\ge\frac12$。$\sin$ 在 $[0,\pi/2]$ 上递增，且由 (F4) 有 $\frac12<\frac\pi2$，所以 $|\sin(N'+\frac\pi4)|\ge\sin\frac12$。
   - **误差项。** 由 $\sin x\ge x-x^3/6$ 得 $\sin\frac12\ge\frac12-\frac1{48}=\frac{23}{48}$。设 $N\ge3$，则 $N'\ge3$，由 (e) 得 $|r_{N'}|\le\sqrt2/3$。因为 $2\cdot16^2=512<529=23^2$，所以 $\sqrt2<23/16$，即 $\sqrt2/3<23/48$。因此 $|\sin(N'+\frac\pi4)|>|r_{N'}|$，由 (e) 得 $\pi-F(N')\ne0$。

   对 $N=3,5,7,\dots$ 使用这个结论。集合 $\{N,N+1\}$ 两两不相交，所以有无穷多个整数 $N'$ 使 $\pi-F(N')\ne0$。

8. **(g)** 由 $e+\pi=a/b$ 得 $a-be=b\pi$，所以 $a-be-bF(N)=b(\pi-F(N))$。再由 (d) 和 (f)，得到上界和非零性。

9. **(h)**
   - **(R10.2) 推出方向 I。** 假设 (h) 中的命题成立，而方向 I 不成立。取 $a,b$ 使 $e+\pi=a/b$。由 (g)，对每个 $N\ge1$，(R10.2) 都不成立。这与命题矛盾。
   - **方向 I 推出 (R10.2)。** 假设方向 I 成立。任取 $a\in\mathbb Z$ 和整数 $b\ge1$，则 $\Delta:=|a-b(e+\pi)|>0$。由 (d)，$F(N)\to\pi$，所以当 $N\to\infty$ 时，(R10.2) 左边趋于 $\Delta>0$，右边趋于 0。因此对所有充分大的 $N$，(R10.2) 都成立；特别地，它对无穷多个 $N$ 成立。$\square$

---

## 6. 引理 R10-H

### 陈述

对 $f\in\mathbb Q[[z]]$ 和 $k\ge0$，$D_k(f)$ 是“约定”中的**最小**公分母，即使 $D\cdot[z^\ell]f\in\mathbb Z$ 对 $0\le\ell\le k$ 都成立的最小正整数 $D$。本文件定义
$$\tau(f):=\limsup_{k\to\infty}\frac{\log D_k(f)}k\in[0,\infty],$$
其中 $k$ 取正整数。这里不声称它就是 CDT 使用的定义；CDT 的原文**未核到**。

设 $\beta\in\mathbb Q^*$，$r\ge0$，$U,S_1,\dots,S_r\in\mathbb Q(z)$，$U\ne0$，$G_1,\dots,G_r\in\mathbb Q[[z]]$。$r=0$ 时，所有对 $i$ 的和都是 0。假设每个 $G_i$ 都满足 $\log D_m(G_i)=O(m+1)$（$m\ge0$），即存在 $\gamma_i\ge0$，使 $\log D_m(G_i)\le\gamma_i(m+1)$ 对一切 $m\ge0$ 成立。把 $U,S_i$ 在 $0$ 处展开为 Laurent 级数；它们可以在 $0$ 处有极点。假设
$$F:=Ue^{\beta z}+\sum_{i=1}^rS_iG_i\in\mathbb Q((z))$$
属于 $\mathbb Q[[z]]$。则存在常数 $C'\ge0$，它只依赖 $\beta,U,S_1,\dots,S_r,G_1,\dots,G_r$，使
$$\log D_k(F)\ge k\log k-C'k\qquad(k\ge1).$$
因此，按上面的定义，$\tau(F)=\infty$。

### 依赖

(DIV)、(F2)、S1、S2、S3、S4。

### 证明

1. **（清去分母，包括极点）** 取非零的 $V\in\mathbb Z[z]$，使 $VU,VS_1,\dots,VS_r$ 都属于 $\mathbb Z[z]$。例如，把 $U,S_i$ 都写成整系数多项式之商，取各分母之积。记 $Q=VU$，$R_i=VS_i$。因为 $U,V\ne0$，所以 $Q\ne0$。在 $\mathbb Q((z))$ 中用 $V$ 乘 $F$ 的定义式，得
   $$VF=Qe^{\beta z}+\widetilde G,\qquad\widetilde G=\sum_{i=1}^rR_iG_i.\tag{6.1}$$
   因为 $F\in\mathbb Q[[z]]$，所以 (6.1) 中的各项都属于 $\mathbb Q[[z]]$。即使 $U$ 或 $S_i$ 在 $0$ 处有极点，这也成立。

2. **（整除关系）** 对 $0\le\ell\le k$，$[z^\ell](VF)$ 是 $[z^0]F,\dots,[z^\ell]F$ 的整系数线性组合。所以 $D_k(F)$ 能清去 $VF$ 在下标 $0,\dots,k$ 处的系数分母。由 (DIV)，$D_k(VF)\mid D_k(F)$。这里需要清去**从 0 到 $k$ 的所有系数**的分母。

   令 $\Delta_k=\prod_{i=1}^rD_k(G_i)$；$r=0$ 时，$\Delta_k=1$。对 $0\le\ell\le k$，$[z^\ell](R_iG_i)$ 是 $G_i$ 在下标 $0,\dots,\ell$ 处的系数的整系数线性组合，所以 $\Delta_k[z^\ell]\widetilde G\in\mathbb Z$。令 $\gamma=\sum_{i=1}^r\gamma_i$，则 $\log\Delta_k\le\gamma(k+1)$。

3. **（系数公式）** 设 $d=\deg Q$，$Q=\sum_{j=0}^dQ_jz^j$。记 $(x)_0=1$；当 $j\ge1$ 时，$(x)_j=x(x-1)\cdots(x-j+1)$。令
   $$\Psi(x)=\sum_{j=0}^dQ_j\beta^{-j}(x)_j\in\mathbb Q[x].$$
   对整数 $k\ge0$，当 $j\le k$ 时，$(k)_j=k!/(k-j)!$；当 $j>k$ 时，$(k)_j=0$。因此
   $$\varrho_k:=[z^k](Qe^{\beta z})=\sum_{j=0}^{\min(d,k)}\frac{Q_j\beta^{k-j}}{(k-j)!}=\frac{\beta^k}{k!}\Psi(k).\tag{6.2}$$

4. **（$\Psi$ 只有有限个根）** $(x)_j$ 是 $j$ 次首一多项式，所以 $\Psi$ 的次数恰为 $d$，首项系数为 $Q_d\beta^{-d}\ne0$。于是 $\Psi$ 是非零多项式，至多有 $d$ 个有理根。因此存在整数 $k_0\ge1$，使得对每个整数 $k\ge k_0$，都有 $\Psi(k)\ne0$。

5. **（$\Psi$ 的上界）** 令 $C_1=\sum_{j=0}^d|Q_j||\beta|^{-j}>0$。对整数 $k\ge1$，$0\le(k)_j\le k^j\le k^d$（$0\le j\le d$），所以 $|\Psi(k)|\le C_1k^d$。

6. **（既约分母）** 设 $k\ge k_0$。由 (6.2) 和步骤 4，$\varrho_k\ne0$。写成既约形式 $\varrho_k=\mu_k/\nu_k$，其中 $\mu_k\in\mathbb Z\setminus\{0\}$，$\nu_k\ge1$，$\gcd(\mu_k,\nu_k)=1$。因为 $|\mu_k|\ge1$，所以由 (6.2) 和步骤 5，
   $$\nu_k\ge\frac1{|\varrho_k|}=\frac{k!}{|\beta|^k|\Psi(k)|}\ge\frac{k!}{C_1|\beta|^kk^d}.\tag{6.3}$$
   由 (6.1)，$\varrho_k=[z^k](VF)-[z^k]\widetilde G$。两边乘以 $D_k(VF)\Delta_k$ 后，右边是整数，所以既约分母 $\nu_k\mid D_k(VF)\Delta_k$。再由步骤 2，$\nu_k\le D_k(VF)\Delta_k\le D_k(F)\Delta_k$。

7. **（合并）** 设 $k\ge k_0$。由 (6.3)、(F2) 和步骤 2，
   $$\log D_k(F)\ge k\log k-k-k|\log|\beta||-|\log C_1|-d\log k-\gamma(k+1).$$
   由 $k\ge1$ 得 $\log k\le k$，$|\log C_1|\le k|\log C_1|$，$k+1\le2k$。令
   $$C_2=1+|\log|\beta||+|\log C_1|+d+2\gamma,$$
   则当 $k\ge k_0$ 时，$\log D_k(F)\ge k\log k-C_2k$。

8. **（小的 $k$ 和 $\tau$）** 令 $C'=\max(C_2,\log k_0)$。若 $1\le k<k_0$，则 $k\log k-C'k\le0\le\log D_k(F)$。所以对每个 $k\ge1$，结论都成立。两边除以 $k$，得 $\log D_k(F)/k\ge\log k-C'\to\infty$，所以 $\tau(F)=\infty$。$\square$

---

## [GAP] 清单

- **[GAP-1]（第 5 节 (b)，E-函数的定义）**：定义 E 写出了本文件所用的条件，但没有打开并核对文献中 E-函数定义的原文，因此**未核到**。缺少的是定义 E 与文献定义之间的对照，包括系数域、增长和公分母条件，以及微分方程的要求。第 5 节证明了 $F$ 满足定义 E；在核对原文之前，不能据此断言 $F$ 满足某篇文献中的 E-函数定义。第 5 节 (a) 和 (c)–(h) 不依赖这一点。

其他步骤没有标记 [GAP]。它们使用本文件中的证明，以及开头列出的标准事实 S1–S4；S1–S4 没有另附文献出处。

**说明（不是证明步骤的缺口）**：CDT 原文中 $\tau$ 的定义**未核到**。第 6 节只使用该节写明的 $\tau$ 定义；陈述和证明都不使用 CDT 的定义或定理。

## 有限检验（类别 4，不能代替证明）

- 脚本：`experiments/R10/proof-lemmas/check_lemmas.py`（除 2.1 节外的各项）和 `check_t2_records.py`（2.1 节）
- 输出：`experiments/R10/proof-lemmas/check_lemmas.out` 和 `check_t2_records.out`
- 覆盖范围：
  - 引理 0：有限范围内的 $f_{j+1}''$ 恒等式、$|W_j|=2$、(1.3)、$(-1)^j(Q_je-P_j)$ 的正性和递减性；对 $1\le Y\le20000$ 和每个 $Y$ 对应的两个最接近 $-Ye$ 的整数 $X$，检验 (1.5) 和 $\varepsilon=1$ 时的下界。以上使用精确有理数，涉及 $e$ 时用有理区间。步骤 7 的放缩用高精度浮点检验；
  - T2：有限个参数下的核；
  - 2.1 节：用高精度浮点（不是区间算术）对 $R\le300$ 检验 (2.5) 中的上界，并检验该范围内的 7 个极小点和 6 对相邻极小点，包括 $\nu(v_k)=R_k$、线性无关性、两式的上界和高的上界；
  - R10-A：对任意选取的 $Q$ 检验整性计算和两个界，其中 $D$ 取 $q_0,\dots,q_{M-1}$ 的公分母；步骤 6 的 $\log m!\ge cN/2$ 只对 $c=e$、$m=\lceil cN/\log N\rceil$ 和有限个 $N$ 用高精度浮点检验；
  - R10-G：有限范围内 4.1(i) 中整数解的形式、4.1(ii)、4.2 步骤 3 的指数差、有理 $\alpha$ 的引理 D，以及引理 N 步骤 1 中 $f$ 在 $0$ 和 $p/q$ 处的导数；
  - C-3：使用 (a) 的系数公式（没有另外检验这个公式），对有限个系数检验方程 (5.1)，并在 $k\le60$ 时检验 $|a_k|\le4\cdot2^{k/2}$ 和公分母；在 $n\le3000$ 时检验引理 P 的两个界；检验 (f) 中的有理数比较。(d) 和 (e) 的界（$N\le40$），以及 (f) 中相邻整数的正弦下界（$1\le N\le3000$），用高精度浮点检验，不是区间算术；
  - R10-H：系数公式、$\Psi$ 的界和单个系数的分母下界。
- 上面没有列出的陈述和步骤都没有检验，包括：T1；T2 中除 $\ker\phi$ 以外的步骤；2.1 节的 (E-T1)、(E-T2) 中第二条与第三条的等价性、P1 推出方向 I、(E-T2) 第一条推出第二条的论证，以及步骤 14；R10-A 中由消失条件推出 $Dq_k\in\mathbb Z$ 的步骤、(R10.1) 和 (b) 的结论；4.1(i) 的最小性；4.2(i)、(4.5) 和 4.2(iii)(iv)；4.3(i)–(iii)；第 5 节 (c)、(f) 的非零结论、(g) 和 (h)；R10-H 中含 $U,S_i,G_i$ 的整除关系和最终下界。有限检验也不能验证任何极限结论。

## 没有做到什么

1. 没有证明 $e+\pi$ 是有理数，也没有证明它是无理数。没有无条件地验证 T1 或 T2 的前提对任何一列具体形式成立。2.1 节中的构造分别假设了方向 I 或 $1,e,\pi$ 线性无关；这些等价性属于类别 3，不降低原问题的难度。没有证明 P1，也没有证明方向 I 能推出 P1。$\varepsilon\ge1$ 时，没有证明 $1,e,\pi$ 线性无关能推出满足 T2 前提的形式列存在。
2. R10-A 只适用于所述的单点形式和增长条件。在 (a) 的条件下，若 $X\ne0$，则 (R10.1) 中的不等式对每个 $\varepsilon>0$ 成立。在 (b) 中除 $M-d\ge cN/\log N$ 以外的条件下，若 $X\ne0$（即 $Q(z_0)\ne0$），则 $M-d<cN/\log N$；若还有 $M>d$，则 (R10.1) 中的不等式也对每个 $\varepsilon>0$ 成立。$X\ne0$ 时，本文件没有给出其他限制。它没有涵盖其他构造，也没有说明取值后的其他项与 $e$ 的关系。没有证明 (b) 中 $N/\log N$ 的阶或常数 $c$ 最优。
3. R10-G 第 2 点只给出“三角不等式的证法”成立时的必要条件，只适用于该处设定的形式族；没有给出充分条件。第 3 点没有证明所构造的形式非零。
4. C-3 没有证明 (R10.2)。(R10.2) 与方向 I 等价，属于类别 3。没有确定 $F(N)$ 是有理数还是无理数，也没有构造满足整性要求的逼近。
5. R10-H 只给出本文件定义的 $D_k$ 的下界。没有把这里的 $\tau$ 与 CDT 的定义对照，也没有得出关于 CDT 定理的结论。
6. 没有做文献检索，也没有判断新颖性。没有做 Lean 形式化。本文件没有通过独立审计。
