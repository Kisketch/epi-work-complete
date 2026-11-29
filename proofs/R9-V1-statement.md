### R9.1 R9-V1 的正式陈述

**记号。**
- $\lVert x\rVert:=\min_{m\in\mathbb Z}|x-m|$（$x\in\mathbb R$）。$\limsup_{n\to\infty}$ 取遍全部整数 $n\ge0$；$\limsup_{k\to\infty}$ 与 $\lim_{k\to\infty}$ 取遍全部整数 $k\ge0$。
- $[a_0;a_1,a_2,\dots]$ 是 $\sqrt3$ 的正则连分数。$p_{-1}=1$，$q_{-1}=0$，$p_0=a_0$，$q_0=1$；对每个 $n\ge0$，$p_{n+1}=a_{n+1}p_n+p_{n-1}$，$q_{n+1}=a_{n+1}q_n+q_{n-1}$。
- $\delta_n:=q_n\lvert q_n\sqrt3-p_n\rvert$（$n\ge0$）。因为 $\sqrt3$ 无理，所以 $\delta_n>0$。对 $\beta\in\mathbb R$，$\mathcal K_{\sqrt3}(\beta):=\limsup_{n\to\infty}\lVert q_n\beta\rVert/\delta_n$。（$\delta_n$ 就是 §S.1 的 $\theta_n$；改名是为了避免与下面的幂 $\theta^k$ 混淆。）
- $\theta:=2+\sqrt3$，$\theta^k$ 是它的 $k$ 次幂。对 $\xi\in\mathbb R$，$L(\xi):=\limsup_{k\to\infty}\lVert\xi\theta^k\rVert$。
- $\varphi:\mathbb R\to\mathbb R$，$\varphi(\beta):=\dfrac{\theta\beta}{2\sqrt3}$。
- $\Lambda:=\mathbb Z\sqrt3+\mathbb Z=\{u\sqrt3+v:u,v\in\mathbb Z\}$，$\beta_0:=\dfrac{3-\sqrt3}6$。
- $\Xi_0:=\Bigl\{\dfrac{u+v\sqrt3}{2\sqrt3}:u,v\in\mathbb Z\Bigr\}$。对 $\sigma\in\{1,-1\}$，$\Xi_1^{\sigma}:=\Bigl\{\sigma\dfrac{1+\sqrt3}{12}+x:x\in\Xi_0\Bigr\}$。$\Xi_1:=\Xi_1^{1}\cup\Xi_1^{-1}$。

**命题 R9-V1。** $\varphi$ 是 $\mathbb R$ 到 $\mathbb R$ 的双射。对**每个** $\beta\in\mathbb R$，令 $\xi:=\varphi(\beta)$，则：
- (a)（奇数指标 $n=2k+1$ 对应指数 $k$，$k\ge0$）$\lim_{k\to\infty}(q_{2k+1}\beta-\xi\theta^k)=0$，并且 $\limsup_{k\to\infty}\lVert q_{2k+1}\beta\rVert/\delta_{2k+1}=2\sqrt3\,L(\xi)$。
- (b)（偶数指标 $n=2k$，$k\ge0$）$\limsup_{k\to\infty}\lVert q_{2k}\beta\rVert/\delta_{2k}\le2\sqrt3\,L(\xi)$。
- (c) $\mathcal K_{\sqrt3}(\beta)=2\sqrt3\,L(\xi)$。两边都是有限非负实数，**包括等于 0 的情形**；因此 $\mathcal K_{\sqrt3}(\beta)=0\iff L(\xi)=0$。若 $\beta\in\Lambda$，则两边都等于 0。本命题不断言其逆命题。
- (d) $\xi\in\Xi_0\iff\beta\in\Lambda$。
- (e) 对每个 $\sigma\in\{1,-1\}$，$\xi\in\Xi_1^{\sigma}\iff\beta\in\sigma\beta_0+\Lambda$。因此 $\xi\in\Xi_1\iff\beta\in(\beta_0+\Lambda)\cup(-\beta_0+\Lambda)$。

此外：
- (f) $\Lambda$、$\beta_0+\Lambda$、$-\beta_0+\Lambda$ 两两不相交；$\Xi_0$、$\Xi_1^{1}$、$\Xi_1^{-1}$ 也两两不相交。
