# PLAN_GRAPH：引理拆解 DAG

> 由 strategist 维护，总控每轮落盘。状态取值只有五种：`L0_CONJECTURE`、`L1_TESTED`、`L2_AUDITED`、`L3_FORMALIZED`、`REFUTED`。
> **全图同一时刻恰好有一个瓶颈标记**（即方括号包裹的 BOTTLENECK 字样，只出现在“当前主攻”一节）。边 `A --> B` 表示“A 被用于证明 B”；虚线 `A -.-> B` 表示“A 只为 B 提供证据或校准，不参与证明”。
> 既有结果的状态映射：仓库中经 CI 构建并通过公理门禁的结果记为 `L3_FORMALIZED`；只有纸面双检的记为 `L2_AUDITED`。

## 节点表

| ID | 命题（简述；R6 节点的精确陈述见下节） | 方向 | 状态 | 类别（AGENTS §2） | 依据 / 文件 |
|---|---|---|---|---|---|
| ROOT | 判定 $e+\pi\in\mathbb Q$ | — | `L0_CONJECTURE`（公开问题） | — | PROBLEM.md |
| N-I0 | 方向 I：$e+\pi\notin\mathbb Q$ | I | `L0_CONJECTURE` | — | — |
| N-R0 | 方向 R：存在 $a/b$ 使 $e+\pi=a/b$（Schanuel ⇒ 假） | R | `L0_CONJECTURE` | — | PROBLEM.md §0、B11；有限排除已饱和（D17） |
| K1 | P1 $\iff$ $\{1,e,\pi\}$ 在 $\mathbb Q$ 上线性无关（THM-0001） | I | `L3_FORMALIZED` | 3 | `RationalSpan.lean` |
| K2 | $\mathcal L$ 上的二分：$z\in\mathcal L\iff j\lVert Q_jz\rVert\to0$；否则 $\limsup\ge1/4$（THM-0003） | I | `L3_FORMALIZED` | 5 | `Classification.lean` |
| K3 | 常数 1/4 尖锐且可达（THM-0005） | I | `L3_FORMALIZED` | 1 的候选（仅负搜索） | `KappaSharp.lean` |
| K4 | $P_j/Q_j\to e$；$(e-1)/2=[0;1,6,10,\dots]$（R5 命题 9） | — | `L2_AUDITED`（Lean 只核了 (i)） | 5 | artifacts/THM-0005/paper_draft.tex |
| N6 | P1 核心：$\pi\notin\mathbb Q+\mathbb Qe$ | I | `L0_CONJECTURE` | — | R1–R4 盲攻 9 条路线均失败（D1–D8）；R6 判定受 B1/B16 阻挡 |
| R6-N1 | 度量 strip 律：未命中 strip $(j,B)$ 的 $x$ 测度 $\le4B^2/j$；几乎所有 $x$ 对每个 $B$ 都命中无穷多个 strip | Toy（度量） | `L0_CONJECTURE` | 待定（预期 5 或 1 的候选；新颖性未查） | 本文件 §R6 节点 |
| R6-N2 | LW 校准推论：$x\in\{e^{\sqrt2},\cos1\}$ 满足 $\forall B$：$Bx\notin\mathcal L$、$\limsup_j j\lVert BQ_jx\rVert\ge1/4$、阶乘数字不最终为常数 | Toy T1 | `L0_CONJECTURE` | 5（经典定理加项目结果的推论） | 本文件 §R6 节点 |
| R6-N3 | Nesterenko 对照：$e^\pi+\pi$ 超越（由 $\pi,e^\pi$ 代数无关推出） | Toy T2 | `L0_CONJECTURE`（文献结果，原文未核） | 5 | Paper 1 引 Nesterenko1996 |
| R6-N4 | $e$ 尺度通用性检验：π 的 $Q_j$ 尺度统计与已知答案对照、随机对照不可区分，并与 $r-e$ 对照可区分（有限范围；**以 Step 2 修正规格为准**） | Toy T1 / I（证据） | `L1_TESTED`（R6 Step 2 skeptic：MINOR_FIX，修正规格下 PASS） | 4 | 本文件 §R6 节点；原证伪测试见“当前主攻”中的历史记录 |
| R6-S1 | 块 Hurwitz 数的局部化引理：$\mathcal K_\alpha(\beta)<\infty$ 时，误差在大指标处趋于 0，块内误差由规范标签 $r_k\in\mathbb Z/K(W)$ 决定，KL 权重有显式极限 | 旁支（S） | `L3_FORMALIZED`（2026-11-27：Lean `R6S2.S1_all` 等，S1(a)–(d) 全部；CI 运行 46110437346 siege 门禁通过；公理只含 [propext, Classical.choice, Quot.sound]） | 5（预期） | 本文件 §R6 旁支轨 |
| R6-S2 | 块 Hurwitz 数的 KL 尖锐常数：$c^*(\alpha)=\nu(W)$（有限图上的极小极大值），且可达 | 旁支（S） | `L3_FORMALIZED`（2026-11-27：Lean `R6S2.main : StatementR6S2`；语句对齐 10 项全部等价；CI 运行 46110437346（head 46d1a36）全量构建 9399 jobs，siege 门禁 16 条定理通过；公理只含 [propext, Classical.choice, Quot.sound]） | 1 的候选（仅本地负搜索） | 本文件 §R6 旁支轨；历史记录：R6-S2 主攻 |
| R6-S7 | 连续子组合引理：对一切块词 $W$（$K(W)\ge2$），$m^*:=\min_{r\ne0}v(r)\ge1/2$；从而 $K\ge2$ 时 $\nu(W)=\min(1,m^*)$，$K=1$ 时 $\nu=1$，对一切 $W$ 有 $\nu(W)\ge1/2$ | 旁支（S） | `L3_FORMALIZED`（2026-11-27：经两轮隔离审计后达到 L2；随后完成 Lean 形式化：`EpiFormal/R6S7Mstar.lean`，命题 1 与推论 2 的组合部分；语句对齐逐项等价；本地 `lake build` 与 `#print axioms` 由总控复跑，结果为 [propext, Classical.choice, Quot.sound]，没有项目自加公理；已接入 CI siege 门禁，等待 CI 运行号） | 无条件；属类别 1 还是 5 待新颖性核查（可能是连续子经典事实的改写） | proofs/R6-S7-mstar.md；experiments/R6-S2/reaudit_S7_* |
| R6-S3 | 非普适性：存在块词 $W$ 使 $\nu(W)<1$ | 旁支（S） | `L0_CONJECTURE` | 依赖 S2；具体 $\nu(W)$ 值为有限精确计算 | 本文件 §R6 旁支轨 |
| R6-S4 | $\inf_W\nu(W)=1/4$？（KL 常数 1/4 在块 Hurwitz 类中是否尖锐） | 旁支（S），开放 | `REFUTED`（2026-11-28 总控：字面陈述“inf_W ν=1/4”被 R6-S7 否定，因为 ν(W)≥1/2，Lean `R6S7.nu_ge_half`，L3；精确下确界问题转入 R7-T1/T2） | 若证出为 1 的候选 | 本文件 §R6 旁支轨 |
| R6-S5 | 经典 Hurwitz 常数推论：$c^*(e^{1/m})=c^*(\tanh(1/m))=c^*(\tan(1/m))=1$ | 旁支（S） | `L0_CONJECTURE` | 5 | 本文件 §R6 旁支轨 |
| R6-S6 | THM-0006 阈值 1 的尖锐与可达（设定对账；Paper 2 已在 $A_j\ge2$ 设定下陈述） | 旁支（S） | `L0_CONJECTURE` | 5（低优先级） | 本文件 §R6 旁支轨；D18 |
| R7-T1 | **间隙猜想**：对一切有限词 $W$，$\nu(W)\ge2/3$（改进 R6-S7 的 1/2）；R7 瓶颈，2026-11-29 移交 R8-U5 | 旁支（S） | `L3_FORMALIZED`（2026-11-29：证明稿首审 PASSED_L2；Lean `R7T1.main`、`main_simple`（≥2/3）与 `main_strict`（逐词 >2/3）；CI 运行 46243212499（head 866f9d6）全量构建和 siege 门禁通过，14 条定理的公理恰为 [propext, Classical.choice, Quot.sound]；文献：第一轮负搜索未见先例，B23 未清） | 若证出为 1 的候选（仅负搜索；B23 未清） | 本文件 §R7 旁支轨 |
| R7-T2 | 非可达性：$\nu_{\inf}:=\inf_W\nu(W)$ 不被任何有限词取到 | 旁支（S），开放 | `L0_CONJECTURE` | 若证出为 1 的候选；有限计算不能判定 | 本文件 §R7 旁支轨 |
| R7-T3 | Perron 型改写与反转不变性：$K/(c_ic_i')=[w_i;w_{i-1},\dots,w_1]+[0;w_{i+1},\dots,w_\ell]$；$m^*(W)$ 等于模 1 Dirichlet 解群上的极小极大；$\nu(W)=\nu(W^{\rm rev})$ | 旁支（S），工具引理 | `L0_CONJECTURE` | 5（预期；可能是连续子经典事实） | 本文件 §R7 旁支轨 |
| R7-T4 | 多块词推广：块词取自有限集 $F$、$A_k\to\infty$ 时 $c^*(\alpha)=\min(1,\min_{U\in F_\infty}m^*(U))$ 且可达（覆盖 $e^{2/m}$ 型，展开式未核到） | 旁支（S） | `L0_CONJECTURE` | 1 的候选（仅负搜索；B21 未清） | 本文件 §R7 旁支轨 |
| R7-T5 | $(w,1,w)$ 族：$w\ge3$ 时 $\nu((w,1,w))=w/(w+1)$；$w\in\{1,2\}$ 时 $\nu=1$ | 旁支（S） | `L0_CONJECTURE` | 5（初等；预期） | 本文件 §R7 旁支轨 |
| R7-T6 | R6-S3 的有限证书：Lean `decide +kernel` 证 $\nu((5,1,5))=5/6$，与 `R6S2.main` 合成得“$W=(5,1,5)$ 的块 Hurwitz 数 $c^*=5/6<1$” | 旁支（S） | `L0_CONJECTURE` | 4 的证书化（非普适性本身为 5/1 候选，依赖 R6-S2） | 本文件 §R7 旁支轨 |
| R7-T7 | 大字母解耦（Toy T5）：对一切有限词 $U,V$，$\lim_{M\to\infty}\nu((U,M,V))$ 存在且等于 $\min(\nu(U),\nu(V))$ | 旁支（S），Toy | `L0_CONJECTURE` | 5 或 1 的候选（未定） | 本文件 §R7 旁支轨 |
| R8-U0 | 缺陷判据与单指标恒等式：$\beta\in\mathbb Z\alpha+\mathbb Z\iff$ 缺陷 $m_n$ 最终为 0；三项 $\theta$ 的和有显式公式 | 旁支（S），工具引理 | `L0_CONJECTURE` | 5（预期） | 本文件 §R8 旁支轨 |
| R8-U1 | 一切无理数 $c^*(\alpha)\ge1/3$（只改引理 0 步 0.2 的常数） | 旁支（S） | `L0_CONJECTURE` | 待定（简单的常数改进，预期 5） | 本文件 §R8 旁支轨 |
| R8-U2 | 一切无理数 $c^*(\alpha)\le1$ | 旁支（S） | `L0_CONJECTURE` | 待定（预期 5） | 本文件 §R8 旁支轨 |
| R8-U3 | 最终周期 α 与挠点 β 的精确公式：$\mathcal K_\alpha(\beta)$ 是有限个代数数的最大值，与 $1/\sqrt3$ 的比较化为整数不等式 | 旁支（S），工具引理 | `L1_TESTED`（2026-11-29 R8 Step 2：独立推导，并按定义精确核对 1451 组样本；升 L2 仍须正式证明和单独审计） | 5（预期） | 本文件 §R8 旁支轨 |
| R8-U4 | $c^*(\sqrt3)=1/\sqrt3$，由 $\beta=(3-\sqrt3)/6$ 取到；从而 $\kappa_*\le1/\sqrt3$ | 旁支（S） | `L3_FORMALIZED`（2026-11-29：(a) PASSED_L2；Lean `R8.U4a`、`cstarReal_sqrt3`、`kappaStar_eq`、`pin_U4a`、`pin_kappa`；CI 运行 46258792789；文献：√3 处的取值应按 Akiyama–Kaneko 推论 4.2 的推论处理，换算**未审计**，建议类别 5） | **建议** 5（换算 R9-V1 未审计，AK 原文未人工核对；最终类别未定） | 本文件 §R8 旁支轨；备注见 §R9.5 |
| R8-U5 | **一致下界猜想**：对一切无理 α，$c^*(\alpha)\ge1/\sqrt3$；R8 瓶颈，2026-11-29 移交 R9-V1 | 旁支（S） | `L3_FORMALIZED`（2026-11-29：首审 PASSED_L2（步 6 不算完全盲审）；Lean `R8.U5_irrational`、`pin_U5`，临界情形由 `R8.Sol.letter_two` 机器检查；CI 运行 46258792789（head 0fc25fb）的全量构建和 siege 门禁通过；文献：R8 专项负搜索未见一致下界的先例，B21、B23 未清） | 候选（需文献核查） | 本文件 §R8 旁支轨；备注见 §R9.5；历史记录：R8-U5 主攻 |
| R8-U6 | 后备：对一切无理 α，$c^*(\alpha)\ge1/2$（U5 的较弱形式） | 旁支（S） | `L0_CONJECTURE` | 候选（需文献核查） | 本文件 §R8 旁支轨；备注见 §R9.5 |
| R8-U7 | $\kappa_*$ 与 $\nu_{\inf}$：(a) $\kappa_*\le\nu_{\inf}$；(b) 若 U4 的上界成立，则 $\kappa_*<\nu_{\inf}$ | 旁支（S） | `L0_CONJECTURE` | 待定（既有结果与 U4 的合成） | 本文件 §R8 旁支轨 |
| R8-U8 | Akiyama–Kaneko 换算：$\mathcal K_{\alpha_b}(\beta)=\sqrt{b^2+4}\,\limsup_n\lVert\xi\theta^n\rVert$；以其推论 4.4 为条件，$b\ge3$ 时 $c^*(\alpha_b)=b/\sqrt{b^2+4}$ | 旁支（S） | `L0_CONJECTURE` | 5（预期；原文待核） | 本文件 §R8 旁支轨；备注见 §R9.5 |
| R8-U9 | 常数部分商 $b=1,2$：$c^*([0;\overline1])=\sqrt5/3$，$c^*([0;\overline2])=1/\sqrt2$ | 旁支（S） | `L0_CONJECTURE` | 待定（需文献核查） | 本文件 §R8 旁支轨；备注见 §R9.5 |
| R8-U10 | U5 的 Toy T7：部分商最终都属于 $\{1,2\}$ 时，$c^*(\alpha)\ge1/\sqrt3$ | 旁支（S），Toy | `L0_CONJECTURE` | 待定（需文献核查） | 本文件 §R8 旁支轨 |
| R9-V1 | 换算（不依赖 AK）：$\theta=2+\sqrt3$、$\xi=\theta\beta/(2\sqrt3)$ 时，对每个实数 β，$\mathcal K_{\sqrt3}(\beta)=2\sqrt3\,\limsup_k\lVert\xi\theta^k\rVert$；并给出 $\Xi_0$、$\Xi_1^{\pm1}$ 与三个陪集的对应；**当前瓶颈** | 旁支（S） | `L2_AUDITED`（2026-11-29：首审 MINOR_FIX，只改依赖说明；第 1/3 轮修补后由全新审计员复审，PASSED_L2；未形式化；限制见“R9 Step 4 记录（第 2 次审计）”） | 3（审计员建议；只证明换算，不降低难度；Step 1 曾预期为 5） | proofs/R9-V1.md；本文件 §R9.1；experiments/R9-V1-audit2/ |
| R9-V2 | **条件节点**：R9-V1 + H_AK ⇒ $c^*(\sqrt3)=1/\sqrt3$，且取等点恰为 $\pm\beta_0+\mathbb Z\sqrt3+\mathbb Z$（只用于文献归属和补充信息） | 旁支（S） | `L0_CONJECTURE` | 2（以 H_AK 为条件；H_AK 仅经转述核到，原文待人工核对） | 本文件 §R9.3、§R9.4 |

## R6 节点的精确陈述（R6 Step 1 strategist，2026-11-27）

记号：$Q_j$ 按 PROBLEM.md §1；$\lVert\cdot\rVert$ 为到最近整数的距离。对实数 $x$ 和正整数 $q$，“$q$ 是 $x$ 的收敛分母”指 $q$ 是 $x$ 的正则连分数某个收敛分数的分母。对整数 $B\ge1$ 和 $j>2B^2$，**strip** 定义为 $S(j,B):=[2BQ_j,\ jQ_j/B]$（Paper 1 thm:adaptive-strip）。若 $x$ 的某个收敛分母落在 $S(j,B)$ 中，就说 $x$ **命中** strip $(j,B)$。

- **R6-N1（Toy／度量，L0）**。(a) 对任意整数 $B\ge1$ 和 $j>2B^2$：$\lambda\{x\in[0,1):x\text{ 不命中 }S(j,B)\}\le4B^2/j$，其中 $\lambda$ 为 Lebesgue 测度。(b) 对 Lebesgue 几乎所有 $x$，对一切 $B\ge1$，$x$ 命中无穷多个 strip $(j,B)$。
  - 思路提示（不是证明）：若不命中，则存在收敛分母 $d<2BQ_j$，其下一个收敛分母 $>jQ_j/B$，于是 $\lVert dx\rVert<B/(jQ_j)$；对 $q<2BQ_j$ 做并集估计即得 (a)。(b) 由 (a) 与 $\limsup$ 事件的反向 Fatou 不等式得到。
  - 用途：给 R6-N4 的统计量 $S2$ 提供严格的参考上界。它**不涉及 π**。
- **R6-N2（Toy T1，L0）**。设 $x\in\{e^{\sqrt2},\cos1\}$，则对一切整数 $B\ge1$：(a) $Bx\notin\mathcal L$；(b) $\limsup_j j\lVert BQ_jx\rVert\ge1/4$；(c) 对一切 $k\in\mathbb Z$，$\limsup_n\lvert n\{n!x\}-k\rvert\ge1$，特别地 $x$ 的阶乘进制数字不最终为常数；(d) 把 π 换成 $x$ 后，$D_j(B)\ne0$ 对所有充分大的 $j$ 成立。
  - 推导链（不是证明）：Lindemann–Weierstrass（指数 $\{0,1,\sqrt2\}$ 或 $\{0,1,i,-i\}$）推出 $1,e,x$ 在 $\mathbb Q$ 上线性无关，由此得 $x\notin\mathbb Q+\mathbb Qe$；再分别用 prop:rational-span 与 K2 得 (a)(b)，用 Paper 1 thm:factorial-quantization 得 (c)，用 Escape.lean 的等价式（Paper 1 自报）得 (d)。
- **R6-N3（Toy T2，L0，文献）**。$\pi$ 与 $e^\pi$ 在 $\mathbb Q$ 上代数无关，因此 $e^\pi+\pi$ 超越。
  - 书目信息只来自 Paper 1 的 bibitem Nesterenko1996（Sb. Math. 187 (1996), 1319–1348），**原文页码与定理编号未核到**。本节点只用来标定“B1 在 Toy 中被什么桥接替代”，不连到 ROOT。
- **R6-N4（Toy T1 ／方向 I 证据，L0）**。取参数 $J=2000$、$N=4000$、$B_{\max}=30$、窗口 $W=(1000,2000]$、$W'=(2000,4000]$。定义
  - $E_j(B;x)=j\lVert BQ_jx\rVert$；
  - $H_j(B;x)=1$ 当且仅当 $x$ 命中 strip $(j,B)$（只对 $2B^2<1000$ 的 $B$ 计算）；
  - $\Phi_n(x)=\lfloor(n+1)\{n!\cdot(-x)\}\rfloor$。由 Paper 1 thm:factorial-quantization（取 $k=1$），$e+x\in\mathbb Q\iff\Phi_n(x)=1$ 最终成立；
  - $S1_B(x)=\#\{j\in W:E_j(B;x)<1/4\}$；
  - $S2_B(x)=\#\{j\in W:H_j(B;x)=0\}$；
  - $S3(x)=\#\{n\in W':\Phi_n(x)=1\}$；
  - $S4_B(x)$ 为 $\{BQ_jx\}$（$j\in W$）相对 $[0,1)$ 均匀分布的 Kolmogorov–Smirnov 统计量。

  **命题**：对 $x=\pi$，不出现硬签名 (r1)，也不出现软签名 (r2)（定义见“当前主攻”）。换言之，在上述有限范围内，π 的 $e$ 尺度统计与已知答案对照、随机参考集不可区分，并与 $r-e$ 阳性对照明显不同。若通过，属**类别 4**，只是证据。

## Toy Models（R6 Step 1）

| Toy | 替换 | 保留的困难 | 丢掉的困难 | Toy 中的结论 | 能否迁回原问题 |
|---|---|---|---|---|---|
| **T1（主）** | $\pi\to x\in\{e^{\sqrt2},\cos1\}$ | B13/B8：$x$ 的 CF 或稀疏尺度结构（就我们所知）同样未知（**负搜索未做**）；B14：同样只有测度型信息；问题形态相同（$x\notin\mathbb Q-e$？） | B1：$e$ 与 $x$ 同属 LW 的覆盖范围，即代数点处指数值的 $\overline{\mathbb Q}$-张成 | $x\notin\mathbb Q+\mathbb Qe$（LW），从而得到 R6-N2 的全部稀疏事实 | **不能**。π 不在 LW 框架内（B2、B4）。教训：B8/B13 完全保留时问题仍然可解，因此 B8 不是本质障碍，本质障碍是 B1（见 B17） |
| T2 | $e\to e^\pi$ | 指数型常数与 π 的加法关系问题；$e^\pi$ 的 CF 同样未知 | B1：模形式在 CM 点 $\tau=i$ 处给出桥接 | $e^\pi+\pi$ 超越（R6-N3，文献） | **不能**。$e$ 对应的 $\tau=i/(2\pi)$ 不是 CM 点（B18，D14） |
| T0（对照） | $\pi\to\log2$ 等其他周期 | B1 完整保留 | — | $e+\log2$ 的状态**未核到**，预期同样公开 | 保留 B1 的 Toy 不会更容易。本表据此只用“丢掉 B1”的 Toy 来定位障碍 |

## R6 路线（每条都附障碍通行证；拿不出通行证的路线未列入）

**路线 A：校准与 $e$ 尺度通用性检验（节点 R6-N1、R6-N2、R6-N4）**
- PASS(B13/B8)：不要求证明 π 的稀疏下界。稀疏事实只在已知答案的对照常数上**作为 LW 的推论**取得（N2），对 π 只做预注册的有限统计（N4）。
- PASS(B14)：不使用任何测度型输入。
- PASS(B16)：通过显式的 $r-e$ 阳性对照，检验统计量确实能把 π 与 $\mathbb Q-e$ 区分开（在有限范围内）。
- **不绕过 B1**：本路线不推进 ROOT。它的产出是战略校准（B17 的经验面）和类别 4 证据。

**路线 B：T2 障碍定位（节点 R6-N3，配合 D14）**
- PASS(B1)：仅在 Toy 中成立，靠 CM 桥接绕过；PASS(B4)：Nesterenko 方法不需要 E-函数。
- 对原问题不通行（B18）。产出是把 B1 的“缺口位置”精确到“非 CM 点处的两点联合超越次数下界”。

**NOT-REPEAT 逐条声明**

| Dn | 路线 A 与之差异 | 路线 B 与之差异 |
|---|---|---|
| D1 LW/HL | 不从 $e^{iS}=-e^{ie}$ 出发；LW 只用在对照常数 $x$ 上，不用在 π 上 | 不用 LW |
| D2 Baker | 不把 $e$ 写成对数 | 同左 |
| D3 Siegel–Shidlovskii | 不寻找取值 π 的 E-函数 | 同左 |
| D4 Nesterenko（π 三元组） | 不用 | D4 想从 $e+\pi\in\mathbb Q$ 导出矛盾；路线 B 只在 Toy 中**复现**已知结论，并明确记录迁移失败（D14），不再尝试导出矛盾 |
| D5 联合 Padé | 不构造逼近系统 | 同左 |
| D6 Schanuel(1,iπ) | 无条件，不引用猜想 | 同左 |
| D7 $Q_j$ 稀疏 limsup | 不尝试证明 $\limsup_j j\lVert BQ_j\pi\rVert>1/8$；对 π 只做有限统计，并加入 D7 没有的**已知答案对照** | 不用 |
| D8 格/Minkowski | 不重述线性无关 | 同左 |
| D9 阶乘窗口 | 不尝试证明 $\{n!\pi\}\le1/2$ 无穷多次；$S3$ 只作有限统计 | 不用 |
| D10 Niven 核 | 不用积分 | 同左 |
| D11 乘积分母 | 不组合收敛分数 | 同左 |
| D12 预期为假的条件 | 不以 $\operatorname{irr}(\pi)>2$ 等为目标 | 同左 |
| D13 逐项测度论证 | 不用测度上界 | 同左 |
| D14 一般 $q$ 的 Nesterenko | 不用 | 本身就是 D14 的记录方，不再重复推导 |
| D15 留数恒等式 | 不用 | 不用 |
| D16 Padé 填 strip | 不用 π 的 Padé 逼近，strip 只作统计量 | 不用 |
| D17 方向 R 有限排除 | 不扩大分母界。π 的统计在 $j\in(1000,2000]$、$B\le30$ 上做，并有 LW 对照与随机参考集，这是 Paper 1 的 $B\le20$、$j\le80$ 基线里没有的对照设计 | 不用 |

## R6 旁支轨（2026-11-27 R6 旁支 Step 1 strategist；依据 PROBLEM.md §4b）

> **旁支节点与 $e+\pi$ 的无理性无关**，不推进 ROOT、N6、P1。下文凡标“strategist 推导/手算”的内容都是纸面启发，**未经 skeptic 复核，未用代码验证，不得引用为结果**。凡标“作者自报 Lean”的内容，本轮**未复跑**（AGENTS.md §5）。

### S.0 候选方向去重（本地负搜索）

**检索范围**：仅限本仓库。包括 `paper2_spectral_gap_dimension/paper2_spectral_gap_dimension.tex` 的摘要与定理列表；spin-off 2E（`spinoff_full_convergent_and_even_hurwitz_20261125/`）的摘要、定理列表与 thm:full-spectra 全文；`epi_formal/EpiFormal/` 下 GeneralDichotomy、ThresholdAttained、KappaSharp、FullSpectrumDiscrete、FullConvergentSpectrum、SpectralGap、SignedClusters、DefectFibres、QuarterPoint*、GeneralGrowingRec/Dim、Golden*、GeneralEndpointRigidity 的声明与模块说明（grep）；`registry/results.csv`；Paper 1 中 Hurwitz / Komatsu 相关段落。**未做任何外部文献检索**（strategist 无联网工具）。

| 候选 | 结论 | 依据 |
|---|---|---|
| (a) 一般 $a_j\to\infty$ 下 THM-0006 阈值 1 是否尖锐 | **已被覆盖，不作为新目标。** Paper 2 thm:growing-rec-spectrum 对任意 $A_j\ge2$、$A_j\to\infty$ 的递推给出全谱 $\mathbb Z_{\ge0}\cup\{\infty\}$，可推出阈值 1 尖锐且可达（作者自报 Lean Layer A，未复跑）。只剩设定对账（THM-0006 允许 $a_j\ge1$、任意初值、格 $L_D$；Paper 2 用 $A_j\ge2$、格 $L_G$），记为 R6-S6，类别 5，低优先级 | Paper 2 摘要；`GeneralGrowingDim.lean`；D18 |
| (b) THM-0005 的极值集合 | **已被覆盖，不作为新目标。** Paper 2 thm:trichotomy 与 `FullSpectrumDiscrete.lean`（`unsigned_exact_limit_iff_defect_binary`、`signed_exact_limit_set_countable`、`dimH_signed_exact_limit_set_zero`）、`GaugeLiminfComplete.lean` 已经刻画：$\Lambda\le1/4\iff$ 缺陷最终取值于 $\{-1,0,1\}$；精确极限 $1/4\iff$ 缺陷最终取值于 $\{\pm1\}$；有符号极限集是 $L$ 的单个陪集；临界 gauge 与维数 0（均为作者自报 Lean，未复跑） | 同上；D18 |
| (c) R6-N1、R6-N2 | 保留 `L0_CONJECTURE`，旁支优先级**低**。N1 是初等并集估计（类别 5，可能经典，新颖性未查），Lean 可做但价值小。N2 是 LW 的直接推论（类别 5）；Lean 需要 Lindemann–Weierstrass，Mathlib 现状**未核到**，若改用项目 `Axioms.lean` 中声明的公理，则只能达到“项目自加公理”层级 | 本文件 §R6 节点 |
| (d) 沿**全部**收敛分母的 KL 尖锐常数，对象是“块 Hurwitz 型”α | **选为旁支主线（R6-S1…S5）。** 2E 只做了 $\alpha=e$（块词 $W=(1,1)$），Paper 2 只做了没有有界块（$W=\varnothing$）且用 $A_j$ 归一化的情形。一般块词 $W$ 的常数在仓库中未见 | 2E thm:full-spectra；本地 grep |

**潜在先例（未核到，阻碍类别 1 表述，见 B21）**：Paper 1 引用 Komatsu~1999（J. Théor. Nombres Bordeaux 11, 331–344；书目只来自 Paper 1 bibitem，原文未打开）研究 Hurwitz 型连分数的非齐次常数 $M(\theta,\phi)$。按 Paper 1 的转述，那是对**所有** $q$ 取的 $\liminf$ 型常数，而本支研究的是沿收敛分母、按 $\theta_n$ 归一化的 $\limsup$ 型常数。两者关系**未核到**。

### S.1 记号

- **连续子**：对有限词 $W=(w_1,\dots,w_\ell)\in\mathbb Z_{\ge1}^\ell$（$\ell\ge0$），$K()=1$，$K(w_1)=w_1$，$K(w_1,\dots,w_m)=w_mK(w_1,\dots,w_{m-1})+K(w_1,\dots,w_{m-2})$，并约定长度为 $-1$ 的连续子为 0。记 $K:=K(W)$；对 $1\le i\le\ell$，$c_i:=K(w_1,\dots,w_{i-1})$，$c_i':=K(w_{i+1},\dots,w_\ell)$。若 $\ell\ge1$，记 $\sigma:=c_\ell=K(w_1,\dots,w_{\ell-1})$（由行列式恒等式，$\gcd(\sigma,K)=1$）；若 $\ell=0$，则 $K=1$，$\sigma:=1$。
- $d_K(x):=\min_{s\in\mathbb Z}|x-sK|$（$x\in\mathbb Z$）。
- **块 Hurwitz 数**：$\alpha=[a_0;a_1,\dots,a_N,A_1,W,A_2,W,A_3,\dots]$，其中 $N\ge0$，$a_0\in\mathbb Z$，$a_1,\dots,a_N\in\mathbb Z_{\ge1}$，$A_k\in\mathbb Z_{\ge1}$，$A_k\to\infty$，$W$ 是固定的有限词。**大指标**按位置定义：$n_k:=N+(k-1)(\ell+1)$（$k\ge1$），于是 $a_{n_k+1}=A_k$，$n_{k+1}=n_k+\ell+1$。（多个块词周期交替的情形，如 $e^{2/m}$，记为扩展 S2′，本轮不立节点。）
- $p_n/q_n$ 为 α 的正则连分数收敛分数，$\theta_n:=q_n\lvert q_n\alpha-p_n\rvert$。**KL 泛函**：$\mathcal K_\alpha(\beta):=\limsup_n\lVert q_n\beta\rVert/\theta_n\in[0,\infty]$；**KL 尖锐常数**：$c^*(\alpha):=\inf_{\beta\notin\mathbb Z\alpha+\mathbb Z}\mathcal K_\alpha(\beta)$。
- **已知下界**：按 `artifacts/THM-0005/paper_draft.tex` 对 KL 1991 Thm 1 的引述（项目读过全文），$\beta\in\alpha\mathbb Z+\mathbb Z\iff$ 对充分大的 $n$ 有 $\lVert q_n\beta\rVert\le\theta_n/4$。因此对一切无理 α 都有 $c^*(\alpha)\ge1/4$。
- **局部图 $G_W$**：顶点集为 $\mathbb Z/K$。顶点代价 $v(r):=\max_{1\le i\le\ell}d_K(c_ir)/(c_ic_i')$（$\ell=0$ 时 $v\equiv0$）。从 $r$ 到 $r'$ 的边带一个实数 $t$，要求 $t\equiv(r'-\sigma r)/K\pmod 1$；边代价为 $\lvert t\rvert$。**平凡环**指顶点 0 处 $t=0$ 的自环。
- $\nu(W):=\min$，取遍所有**不全由平凡环组成**的有向闭路 $C$，被最小化的量是 $C$ 上顶点代价与边代价的最大值。因为顶点 0 处 $t=\pm1$ 的自环是非平凡闭路，所以 $\nu(W)\le1$。$\nu(W)$ 是一个有限的组合量：只需考虑 $\lvert t\rvert\le1$ 的边。

### S.2 节点的精确陈述（全部 `L0_CONJECTURE`；方向记为 S，表示旁支）

- **R6-S1（局部化引理；预期类别 5）**。设 α 是块 Hurwitz 数（块词 $W$），$\beta\in\mathbb R$，$\mathcal K_\alpha(\beta)<\infty$。记 $y_n:=q_n\beta-\operatorname{round}(q_n\beta)$，$t_k:=A_ky_{n_k}$。定义 β 的**规范标签** $r_k=r_k(\beta):=\operatorname{round}(K\,y_{n_k+1})\bmod K\in\mathbb Z/K$（$k\ge1$；round 平局时任取一个最近整数，与 $y_n$ 的约定相同；下列结论对任何平局取法都成立）。(b)(c)(d) 中的 $r_k$ 与“标签”一律指规范标签。则：
  - (a) $y_{n_k}\to0$；$A_k\theta_{n_k}\to1$；对 $1\le i\le\ell$，$1/\theta_{n_k+i}\to K/(c_ic_i')$。
  - (b) 规范标签 $r_k$ 满足：对 $1\le i\le\ell$，$\lvert y_{n_k+i}\rvert-d_K(c_ir_k)/K\to0$；$(t_k)$ 有界，并且 $\operatorname{dist}\bigl(t_{k+1}-(r_{k+1}-\sigma r_k)/K,\ \mathbb Z\bigr)\to0$。
  - (c) $\beta\in\mathbb Z\alpha+\mathbb Z\iff$ 最终规范标签 $r_k=0$ 且 $t_k\to0$。
  - (d)（实现）对任意序列 $(r_k)_{k\ge0}$，$r_k\in\mathbb Z/K$（$r_0$ 属于给定数据，只用于约束 $\tau_1$），和任意有界实数序列 $(\tau_k)_{k\ge1}$，$\tau_k\in(r_k-\sigma r_{k-1})/K+\mathbb Z$，存在 β，使其规范标签最终等于 $r_k$（即 $r_k(\beta)=r_k$ 对充分大的 $k$ 成立），且 $t_k-\tau_k\to0$。
  - 推导要点（strategist 推导，不是证明）：$\mathcal K<\infty$ 推出大指标处 $\lvert y\rvert\ll1/A_k\to0$。块内部分商有界，$y$ 满足带整数缺陷的正则连分数递推，于是 $y_{n_k+\ell+1}=K(W)\,y_{n_k+1}+O(y_{n_k})-(\text{整数})$，由此 $y_{n_k+1}\approx r_k/K$，并且 $y_{n_k+i}\equiv c_ir_k/K\pmod1$。KL 权重的极限由完全商与逆序连续子计算，再用连续子分裂恒等式 $K(W)=c_iK(w_i,\dots,w_\ell)+K(w_1,\dots,w_{i-2})c_i'$ 化简。技术上类似 THM-0006 (B) 与 2E thm:full-spectra 的证明。
- **R6-S2（KL 尖锐常数的极小极大公式；1 的候选；R6 旁支瓶颈，2026-11-28 移交 R7-T1，见“历史记录：R6-S2 主攻”）**。对一切块 Hurwitz 数 α（单个块词 $W$，$A_k\to\infty$），$c^*(\alpha)=\nu(W)$，并且下确界可达：存在 $\beta\notin\mathbb Z\alpha+\mathbb Z$，使 $\mathcal K_\alpha(\beta)=\nu(W)$。特别地，$c^*(\alpha)$ 只依赖 $W$，与 $(A_k)$ 以及首段 $a_0,\dots,a_N$ 无关；并且 $1/4\le\nu(W)\le1$。
  - 校准（必须成立，否则 S1/S2 有错）：$\nu(\varnothing)=\nu((1))=\nu((1,1))=1$。$W=\varnothing$ 的情形对应 Paper 2 thm:growing-rec-spectrum（KL 比值与 $A_j\lVert Q_jx\rVert$ 等价），$W=(1,1)$ 的情形对应 2E thm:full-spectra(iii)（$\alpha=e$ 时初始谱隙为 $(0,1)$），两者都是作者自报 Lean，未复跑。
- **R6-S3（非普适性；依赖 S2；单个 $\nu(W)$ 是有限精确计算）**。存在块词 $W$ 使 $\nu(W)<1$。strategist 手算提示：$W=(5,1,5)$、$r=5$ 的零跳轨道 $\{r,\sigma r,\dots\}$ 上，顶点代价的最大值**可能** $<1$。这只是心算，**未用代码验证，不得引用**，交 skeptic 计算。若 S3 为假，即对一切 $W$ 都有 $\nu(W)=1$，则 S2 化为“在块 Hurwitz 类上 $c^*\equiv1$”，仍是 1 的候选，而且同样有意义。
- **R6-S4（开放问题；若证出为 1 的候选）**。$\inf_W\nu(W)=1/4$ 是否成立？若成立，则 KL 常数 $1/4$（limsup 形式）作为 $\inf_\alpha c^*(\alpha)$ 是尖锐的，并且由块 Hurwitz 数显式实现；若 $\inf_W\nu(W)>1/4$，则得到这一类上的一致改进。有限范围的最小值只是类别 4 证据，不能判定下确界。
- **R6-S5（经典常数推论；类别 5）**。若 S2 成立，则 $c^*(e^{1/m})=1$（$m\ge2$，$W=(1,1)$）、$c^*(\tanh(1/m))=1$（$W=\varnothing$）、$c^*(\tan(1/m))=1$（$W=(1)$）。所需的连分数展开中，$e^{1/m}=[1;\overline{(2k+1)m-1,1,1}]$ 只出自 Paper 1 的转述（原始出处**未核到**）；$\tanh(1/m)=[0;m,3m,5m,\dots]$ 与 $\tan(1/m)=[0;m-1,1,3m-2,1,5m-2,1,\dots]$ 的原始出处同样**未核到**，需要自证（可仿 R5 prop:input 的 Hermite 积分法）或核对原文后引用。
- **R6-S6（THM-0006 阈值 1 的尖锐性对账；类别 5；低优先级）**。在假设 (H) 下（$a_j\ge1$、$a_j\to\infty$、$D\ne0$）：存在 $z\notin L_D$ 使 $a_j\lVert Q_jz\rVert\to1$；并且 $\{\limsup_ja_j\lVert Q_jz\rVert:z\in\mathbb R\}=\mathbb Z_{\ge0}\cup\{\infty\}$。用途：关闭 `paper_draft.tex` 中“threshold 1 … not shown to be sharp”的备注，但必须注明 Paper 2 已在 $A_j\ge2$ 设定下陈述同一结论。Lean 方案：把 `ThresholdAttained.apprSeq_tendsto_of_defect_const` 与 KappaSharp 的构造推广到 `GeneralDichotomy.Data`。

### S.3 Toy / 校准

| Toy | 内容 | 用途 |
|---|---|---|
| T3（已知答案校准） | $W=\varnothing$（Paper 2）、$W=(1,1)$（2E，$\alpha=e$）、$W=(1)$（$\tan$ 型，strategist 推导预期为 1） | S2 的公式必须在这几种情形输出 1；不符则 S1/S2 有错，或者 2E/Paper 2 的自报结果有错，两者都要上报 |
| T4（边界） | 有界型 α（例如黄金比），没有大指标 | 不在 S1/S2 的范围内（B20）。Paper 1 §8 的黄金比常数（`GoldenOrbitRigidity.lean`）研究的泛函与 $\mathcal K_\alpha$ 的关系**未核到**，不得混用 |

### S.4 路线 C（旁支：块 Hurwitz 数的 KL 尖锐常数；节点 R6-S1→S2→S3/S4/S5，另有独立的 S6）

- PASS(B1): N/A（旁支，不连 ROOT）。
- PASS(B2–B7, B11, B13–B16, B18, B19): N/A。这些障碍只挡通往 ROOT/P1 的路线，路线 C 不涉及 π 或 $e+\pi$。
- PASS(B10): 路线 C 不是 ROOT 的等价改写，而是关于任意实数 β 的独立定理；对外不得写成“更接近 $e+\pi$”。
- PASS(B17): 不把 S 节点当作 π 的稀疏事实来源。它们对具体常数只有在已知 $\beta\notin\mathbb Z\alpha+\mathbb Z$ 时才有内容。
- PASS(B20): 只处理 $A_k\to\infty$ 且块词固定的情形。此时大指标处误差趋于 0，块内可以解耦。有界型 α 不在范围内。
- PASS(B21): 在 Komatsu 1999 与 Stewart 1981 全文核对之前，冻结“类别 1”的字样，对外只写“1 的候选，仅负搜索”。
- PASS(B22): Lean 目标是抽象的数字序列定理（只用连分数递推，不需要超越性输入，做法仿 `GeneralDichotomy`）。具体常数的推论 S5 延后处理。

| Dn | 路线 C 与之差异 |
|---|---|
| D1–D6、D8、D10–D16 | N/A：不涉及 π、ROOT 或 P1 的任何构造 |
| D7 $Q_j$ 稀疏 limsup | 不对 π 作任何 $Q_j$ 尺度断言；对象是任意 β 与块 Hurwitz 数 α |
| D9 阶乘窗口 | 不用 |
| D17 有限排除 | 不做分母排除；有限计算只用于证伪 S2 |
| D18 重做 (a)(b) | S2 研究的是沿**全部**收敛分母、对一般块词 $W$ 的 KL 常数，Paper 2 只覆盖 $W=\varnothing$，2E 只覆盖 $W=(1,1)$；(a)(b) 已覆盖的部分不重做，S6 明示只是对账 |

## R7 旁支轨（2026-11-28 R7 Step 1 strategist；依据 PROBLEM.md §4b）

> **旁支节点与 $e+\pi$ 的无理性无关**，不推进 ROOT、N6、P1。下文凡标“strategist 推导”的内容都是纸面启发，**未经 skeptic 复核，未用代码验证，不得引用为结果**。凡引用的具体数值（$5/6$、$3/4$、$12/17$、$26/37$、$891/1270$、$(w,1,w)$ 与 $(w,1,1,1,w)$ 的值）都**抄自**已有输出文件 `experiments/R6-S2/R6_R6-S2_T1_nu_table.out`、`R6_R6-S2_T1b_structure.out`、`R6_R6-S2_T1c_mstar_search.out`、`audit_S7_check.out`，本轮没有重算，也没有心算任何新数值。

### R7.0 主轨复核（一句）

自 R6 人工检查点 2 以来，仓库新增的数学只有旁支 R6-S1/S2/S7 与论文稿，均不涉及 π；**没有任何新信息触及 B1**（也不触及 B16、B18、B19），主轨继续暂停。本轮不提出主轨路线，因此不存在与 D1–D17 重复的问题。

### R7.1 R6 旁支节点现状对账（状态一律不改）

- **R6-S3**：现有依据只是有限精确计算（类别 4）。R7-T6 是它的证书化路线。
- **R6-S4**：其字面问题“$\inf_W\nu(W)=1/4$？”已被 R6-S7（`L3_FORMALIZED`，$\nu\ge1/2$）否定回答。精确值问题由 R7-T1、R7-T2 接续。状态改动留给总控决定，本轮不改。
- **R6-S5**：仍被 B22 挡住；R7-T4 若成立，会把它的抽象部分推广到多块词情形，但具体常数的展开式仍未核到。
- **R6-S6**：低优先级，不变。

### R7.2 记号（在 §S.1 基础上补充）

- 对 $K(W)\ge2$ 的词，$m^*(W):=\min_{r\in\mathbb Z/K,\ r\ne0}v(r)$（同 R6-S7）。**约定**：$K(W)=1$（即 $W\in\{\varnothing,(1)\}$）时令 $m^*(W):=+\infty$。在此约定下，R6-S7(ii) 可写成：对一切 $W$，$\nu(W)=\min(1,m^*(W))$。
- $\nu_{\inf}:=\inf_W\nu(W)$，取遍一切有限正整数词（含空词）。由 R6-S7，$\nu_{\inf}\ge1/2$。
- 对 $x\in\mathbb R/\mathbb Z$，$\lVert x\rVert$ 表示到 0 的距离。$W^{\rm rev}:=(w_\ell,\dots,w_1)$。
- $\lambda_i(W):=K/(c_ic_i')$，$1\le i\le\ell$（即 R6-S1(a) 中块内 KL 权重的极限）。

### R7.3 节点的精确陈述（全部 `L0_CONJECTURE`；方向记为 S）

- **R7-T1（间隙猜想；若证出为 1 的候选；R7 瓶颈，2026-11-29 移交 R8-U5）**。对一切有限词 $W=(w_1,\dots,w_\ell)$，$\ell\ge0$，$w_i\in\mathbb Z_{\ge1}$，都有 $\nu(W)\ge2/3$。由 R6-S7(ii)，这等价于：对一切 $K(W)\ge2$ 的 $W$，$m^*(W)\ge2/3$。与 R6-S2 合并后可得：对一切块 Hurwitz 数 α，$c^*(\alpha)\ge2/3$。
  - **阈值来源（诚实说明）**：$2/3$ 不是推导出来的。它只是低于全部已记录值的一个“简单分数”：已记录的最小值 $891/1270$ 抄自 T1c 输出，那里给出的十进制约值为 0.7016。这一猜想被证伪不算损失，见“当前主攻”。
- **R7-T2（非可达性；开放；有限计算不能判定）**。对每个有限词 $W$，都存在有限词 $W'$ 使 $\nu(W')<\nu(W)$；等价地，$\nu_{\inf}$ 不被取到。
  - 伴随问题（不立节点，只由证伪测试收集信号）：$\nu_{\inf}=1/2$ 是否成立，即 R6-S7 的 1/2 是否尖锐。
- **R7-T3（Perron 型改写与反转不变性；预期类别 5；工具引理）**。设 $\ell\ge1$。
  - (a) 对 $1\le i\le\ell$，$\lambda_i(W)=[w_i;w_{i-1},\dots,w_1]+[0;w_{i+1},\dots,w_\ell]$。约定：$i=1$ 时第一项为 $w_1$；$i=\ell$ 时第二项为 0。
  - (b) 令 $X(W):=\{x\in(\mathbb R/\mathbb Z)^{\ell+2}:x_0=0,\ x_{\ell+1}=0,\ x_{i+1}=w_ix_i+x_{i-1}\ (1\le i\le\ell)\}$。则 $X(W)=\{(c_ir/K\bmod1)_{0\le i\le\ell+1}:r\in\mathbb Z/K\}$，这里沿用 R6-S7 证明中的约定 $c_0=0$、$c_{\ell+1}=K$。并且 $v(r)=\max_{1\le i\le\ell}\lambda_i(W)\,\lVert c_ir/K\rVert$。因此 $K\ge2$ 时，$m^*(W)=\min_{x\in X(W)\setminus\{0\}}\max_{1\le i\le\ell}\lambda_i(W)\lVert x_i\rVert$。
  - (c) $K(W^{\rm rev})=K(W)$；$K\ge2$ 时 $m^*(W^{\rm rev})=m^*(W)$；对一切 $W$，$\nu(W^{\rm rev})=\nu(W)$。
  - strategist 推导要点（不是证明）：(a) 由分裂恒等式 $c_{i+1}c_i'+c_ic_{i+1}'=K$（R6-S7 Step 2）两边除以 $c_ic_i'$，再用连续子比值等于有限连分数这一标准事实。(b) 由 $x_1$ 自由、递推线性，以及边界条件 $Kx_1\equiv0$。(c) 由 $c_i(W^{\rm rev})=c'_{\ell+1-i}(W)$，以及 R6-S7 Step 4 的同余对偶（乘以 $\lambda$ 是 $\mathbb Z/K$ 的双射）。
  - 用途：(b) 把 $m^*$ 写成“有限词上、Dirichlet 边界、挠点非齐次”的 Perron/Lagrange 型量，这是 B23 的来源，也是 T1 证明的建议框架；(c) 可以让搜索空间减半，但只能在证伪测试先在全量范围上核过 (c) 之后才使用。
- **R7-T4（多块词推广；1 的候选，仅负搜索；B21 未清）**。
  - 设定：$F$ 是有限词的有限集合，$(W_k)_{k\ge1}$ 满足 $W_k\in F$；$\alpha=[a_0;a_1,\dots,a_N,A_1,W_1,A_2,W_2,\dots]$，其中 $N\ge0$，$a_0\in\mathbb Z$，$a_i\ge1$，$A_k\in\mathbb Z_{\ge1}$，$A_k\to\infty$。大指标按位置定义：$n_1:=N$，$n_{k+1}:=n_k+\ell(W_k)+1$。记 $F_\infty:=\{U\in F:\ W_k=U\text{ 对无穷多个 }k\}$。
  - 结论：$c^*(\alpha)=\min\bigl(1,\ \min_{U\in F_\infty}m^*(U)\bigr)$（按 R7.2 的约定），并且下确界可达。
  - 特例：$F=\{W\}$ 时，结论即 R6-S2 与 R6-S7(ii) 的合并。推论：这一类上 $c^*\ge1/2$。
  - 覆盖范围：周期交替（$W_k=U_{k\bmod p}$），以及“全部非常数项趋于 ∞”的 Hurwitz 型连分数。$e^{2/m}$ 的展开是否属于此型，**未核到**（B22），只能作条件例子。
  - strategist 推导要点（不是证明）：
    - 下界：若标签无穷多次非零，代价 $\ge m^*(W_k)$；若标签最终为零而 $t_k\not\to0$，则 $t_k$ 最终取整数，代价 $\ge1$。
    - 上界：只在某个 $U^*\in F_\infty$ 的块上放非零标签 $r^*$，其余块放 0，$t$ 取最近代表元，代价 $\le\max(m^*(U^*),1/2)$。
    - 证明需要把 S1(b)(d) 推广到“逐块变化的标签空间 $\mathbb Z/K(W_k)$”。块间约束的确切形式**须由 prover 重新推导**；strategist 猜测其形式为 $t_{k+1}\equiv r_{k+1}/K(W_{k+1})-\sigma(W_k)r_k/K(W_k)\pmod1$，但**未核**。
- **R7-T5（$(w,1,w)$ 族；预期类别 5）**。对整数 $w\ge3$，$\nu((w,1,w))=w/(w+1)$；并且 $\nu((1,1,1))=\nu((2,1,2))=1$。
  - 证据：T1b 输出对 $w\in\{1,\dots,12,16,20,25,30,40\}$ 记录了与此一致的值（类别 4）。
  - 证明形态：对一般 $w$ 给出显式见证 $r$（上界）与对一切 $r\ne0$ 的下界。两者都只涉及 3 个指标上的初等不等式。
  - Lean：对一般 $w$ 的证明预期可用 `omega`/`nlinarith`，具体 $w$ 可用 `decide +kernel`。
- **R7-T6（R6-S3 的有限证书；类别 4 的证书化）**。在 Lean 中证明 `R6S7.nu [5, 1, 5] = 5/6`，只用 `decide +kernel` 或普通证明，**禁止 `native_decide`**（它会引入 `Lean.ofReduceBool`）。再与 `R6S2.main` 合成：对一切 `X : BH` 且 `X.W = [5, 1, 5]`，`cstar X.a = 5/6`；从而得到 $\exists W:\nu(W)<1$。公理须只含 [propext, Classical.choice, Quot.sound]。若 R7-T5 先完成，T6 就是它在 $w=5$ 的特例。
- **R7-T7（大字母解耦；Toy T5；5 或 1 的候选）**。对一切有限词 $U,V$（可为空），$\lim_{M\to\infty}\nu((U,M,V))$ 存在，并等于 $\min(\nu(U),\nu(V))$。
  - 这是 R7-T4 的“有限词投影”：大字母 $M$ 在有限词内部扮演 $A_k$ 的角色。
  - 若成立，说明加入大字母不能把 $\nu$ 压到组成部分以下。这样，T1 与 T2 的搜索可以合理地集中在有界字母表上。若不成立，则大字母区域正是 $\nu_{\inf}$ 的来源，必须重点搜索。

### R7.4 Toy / 校准

| Toy | 内容 | 保留的困难 | 丢掉的困难 | 能否迁回 |
|---|---|---|---|---|
| T5（大字母解耦，节点 R7-T7） | $W=(U,M,V)$，$M\to\infty$ | B24：多个指标之间的耦合仍在 $U$、$V$ 内部完整保留 | $U$、$V$ 之间的耦合（$M$ 大时预期解耦） | 只能迁回“搜索策略”：T7 成立则 $\nu_{\inf}$ 可在有界字母表上逼近；不能迁回 T1 的证明 |
| T6（已知答案校准） | 已记录值 $\nu((5,1,5))=5/6$、$\nu((3,1,3))=3/4$、$\nu((5,1,1,1,5))=12/17$、$m^*((2,5,1,1,1,5,1,2,1))=26/37$、$\nu$(T1c 的 16 字母词)$=891/1270$，以及 T1b 的族表 | — | — | R7 的任何新脚本必须先逐一复现这些值，否则判 INVALID |

### R7.5 路线 D（旁支：$\nu$ 的精确下确界、族公式与多块词推广；节点 R7-T1…T7）

- PASS(B1–B7, B11, B13–B16, B18, B19): N/A。路线 D 不涉及 π 或 $e+\pi$。
- PASS(B10): 不是 ROOT 的改写；T1/T2/T3/T5/T7 是关于连续子的纯有限组合命题，T4 是关于任意 β 的独立定理。
- PASS(B17): 不把任何节点当作 π 的稀疏事实来源。
- PASS(B20): T4 只处理 $A_k\to\infty$、块词取自**有限**集合（块长有界）的情形；有界型 α 与块长无界的情形不在范围内。T1/T2/T3/T5/T7 不涉及 α。
- PASS(B21): T4 与 Komatsu 一系（Hurwitzian θ 的 liminf 型非齐次常数）方法相近，对外只写“1 的候选，仅负搜索”，不写“新”。
- PASS(B22): T4 是抽象数字序列定理，$e^{2/m}$ 只作条件例子；不把任何未核展开式写成已证。
- PASS(B23): T1/T2/T5/T7 在完成针对非齐次 Lagrange/Markov 谱与非齐次二元二次型极小值的文献检索之前，冻结一切类别 1 字样。T3 预先按类别 5 处理。
- PASS(B24): T1 的证明不得只细化 R6-S7 Step 6 的单指标论证，必须同时用至少两个相邻指标（例如 Step 6 的 $j$ 与 $j-1$，经 R6-S7 Step 1 的递推 (R)(L) 联系），或者用 T3(b) 的整体结构。这条由 prover 落实。T2 不交给数值判定，数值只提供信号。

| Dn | 路线 D 与之差异 |
|---|---|
| D1–D17 | N/A：不涉及 π、ROOT、P1，不做分母排除 |
| D18 重做 Paper 2 / 2E | Paper 2 只含 $W=\varnothing$，2E 只含 $W=(1,1)$ 与递推恒等式 thm:even-hurwitz（不含常数）；两者都没有 $m^*$、$\nu$、$\nu_{\inf}$ 或多块词常数（prior_art.md a.1、a.2）。T4 的 $F=\{W\}$ 特例即 R6-S2，不重做 |
| D19 流程 | 所有 R7 证明稿只放承重链；解释与修补记录另放 `proofs/R7-Tk-remarks.md`（不入审计）；修补遵守 D-5 |

## R8 旁支轨（2026-11-29 R8 Step 1 strategist；依据 PROBLEM.md §4b）

> **旁支节点与 $e+\pi$ 的无理性无关**，不推进 ROOT、N6、P1。下文凡标“strategist 推导”的内容都是纸面符号推导，**未经 skeptic 复核，未用代码验证，不得引用为结果**。本轮没有做数值计算；文中的十进制数都抄自已有输出，并注明出处。

### R8.0 主轨复核（一句）

自 R7 以来新增的内容只有旁支 R7-T1 的形式化与第一轮文献核查，两者都不涉及 π；**没有任何新信息触及 B1**（也不触及 B16、B18、B19），主轨继续暂停，本轮不提出主轨路线。

### R8.1 剩余 R7 节点的评估（状态一律不改）

| 对象 | 评估 | 是否选为瓶颈 |
|---|---|---|
| $\nu_{\inf}$ 的精确值 | 已知 $2/3\le\nu_{\inf}\le149729481594/215600073119$（下界来自 R7-T1，L3；上界是类别 4，抄自“R7 Step 4 结果”，十进制约 0.694478）。目前没有候选值；R7 Step 4 又指出只看局部松弛约束时临界值就是 $2/3$ | 否：没有可以证伪的精确陈述 |
| R7-T2 非可达性 | 有限计算不能判定（B24(ii)） | 否：不满足“先证伪”的要求 |
| R7-T3 反转与 Perron 改写 | 工具引理，673011 个词上 0 处失败（类别 4），预期类别 5 | 否：风险低 |
| R7-T4 多块词 | 风险中等：块间约束的形式须重新推导。其余部分是推广已有的 L3 论证，以工程量为主 | 否：可作 R8 之后的并行候选 |
| R7-T5、T6 | 初等族公式和有限证书，风险低 | 否 |
| R7-T7 | 只是极限陈述，没有一致性（R7 Step 2 规格更正 1、2） | 否：不影响一切无理数的问题 |

### R8.2 记号（在 §S.1、§R7.2 基础上补充）

- **对象**：α 为任意无理数，$[a_0;a_1,\dots]$ 是它的正则连分数，$\varepsilon_n:=q_n\alpha-p_n$；$\theta_n$、$\mathcal K_\alpha$、$c^*$ 同 §S.1。$R_n:=\lVert q_n\beta\rVert/\theta_n$，所以 $\mathcal K_\alpha(\beta)=\limsup_nR_n$。
- **一致常数**：$\kappa_*:=\inf\{c^*(\alpha):\alpha\in\mathbb R\setminus\mathbb Q\}$。下确界能否取到，不包含在定义中。
- **缺陷**：$y_n:=q_n\beta-\operatorname{round}(q_n\beta)$（平局时任取），所以 $|y_n|=\lVert q_n\beta\rVert$。对 $n\ge1$，$m_n:=y_{n+1}-a_{n+1}y_n-y_{n-1}\in\mathbb Z$（由 $q_n$ 的递推）。
- **局部参数**（$n\ge1$）：$a:=a_{n+1}$，$x:=1/\alpha_{n+2}=[0;a_{n+2},a_{n+3},\dots]\in(0,1)$，$v:=q_{n-1}/q_n=[0;a_n,\dots,a_1]\in(0,1]$。这里的 $\alpha_{n+2}$ 是完全商。

### R8.3 节点的精确陈述（全部 `L0_CONJECTURE`；方向记为 S）

- **R8-U0（缺陷判据与单指标恒等式；工具引理；预期类别 5）**。设 α 无理，$\beta\in\mathbb R$。
  - (a) $\beta\in\mathbb Z\alpha+\mathbb Z\iff$ 存在 $n_0$，使 $m_n=0$ 对一切 $n\ge n_0$ 成立。
  - (b) 对一切 $n\ge1$，$S_n:=\theta_{n-1}+a_{n+1}\theta_n+\theta_{n+1}=\dfrac{a+a(x+v)+2xv}{a+x+v}<3$。因此若 $m_n\ne0$，则 $\max(R_{n-1},R_n,R_{n+1})\ge|m_n|/S_n$。
  - (c) 3 是 $S_n$ 的上确界（α 取遍无理数，$n$ 取遍 $n\ge1$），但取不到（见 B25）。
  - strategist 推导要点（不是证明）：(a) 的“⇐”就是引理 0 的 0.3–0.4，这两步不用 $\theta_n/4$ 假设；“⇒”由 $\beta=u\alpha+v'$（$u,v'\in\mathbb Z$）时 $y_n=u\varepsilon_n$ 最终成立得到。(b) 用 $\theta_n=1/(a+x+v)$、$\theta_{n+1}=x(a+v)\theta_n$、$\theta_{n-1}=v(a+x)\theta_n$ 与 D2。

- **R8-U1（1/3 下界；前置引理；待定，预期类别 5）**。
  - (i) 对一切无理 α 和 $\beta\in\mathbb R$：若存在 $N$，使得对一切 $n\ge N$ 都有 $\lVert q_n\beta\rVert\le\theta_n/3$（**用 $\le$**），则 $\beta\in\mathbb Z\alpha+\mathbb Z$。
  - (ii) 因此对一切无理 α 和 $\beta\notin\mathbb Z\alpha+\mathbb Z$，有无穷多个 $n$ 使 $R_n>1/3$，于是 $\mathcal K_\alpha(\beta)\ge1/3$，$c^*(\alpha)\ge1/3$，$\kappa_*\ge1/3$。这里**不能**写成严格号：各项的严格不等号取 limsup 和 inf 后不再保留。
  - **能否从引理 0 直接得到：能，这只是简单的常数改进。** 只改步 0.2：由 D2，$\theta_{n+1}$、$a_{n+1}\theta_n$、$\theta_{n-1}$ 都**严格**小于 1，所以 $|m_n|\le S_n/3<1$；0.1、0.3、0.4 不变。现行 Lean `lemma0` 写的是 $1/4$ 与严格号，不能直接当作 1/3 引用。这条论证的常数上限就是 1/3（B25）。若 U5 成立，U1(ii) 就被 U5 推出。

- **R8-U2（一致上界 1；待定，预期类别 5）**。对一切无理 α（不要求部分商有界），$c^*(\alpha)\le1$。
  - strategist 推导要点（不是证明）：取增长足够快的 $(n_k)$，令 $\beta=\sum_k\varepsilon_{n_k}$。由对称关系 D3，$q_n\beta$ 模 1 同余于 $\varepsilon_n\sum_{n_k\le n}q_{n_k}+q_n\sum_{n_k>n}\varepsilon_{n_k}$。预期 $R_{n_k}\to1$ 且 $\limsup_nR_n=1$。若 $\beta\in\mathbb Z\alpha+\mathbb Z$，则 $R_n\to0$，矛盾。

- **R8-U3（周期–挠点精确公式；工具引理；预期类别 5）**。设 $\alpha=[a_0;a_1,\dots,a_h,\overline{b_0,\dots,b_{p-1}}]$，$h\ge0$，$p\ge1$，即 $n\ge h$ 时 $a_{n+1}=b_{(n-h)\bmod p}$。设 $N\ge2$，$(u,v_0)\in\mathbb Z^2$ 且 $(u,v_0)\not\equiv(0,0)\pmod N$，$\beta:=(u+v_0\alpha)/N$。下标 $j$ 一律模 $p$。定义
  - $M_j:=\prod_{i=0}^{p-1}\begin{pmatrix}b_{j+i}&1\\1&0\end{pmatrix}$（$i$ 从左到右递增），$C_j$ 为 $M_j$ 的左下角元，$\Delta:=(\operatorname{tr}M_j)^2-4(-1)^p$（与 $j$ 无关），$\lambda_j:=\sqrt\Delta/C_j$；
  - $s_n:=(uq_n+v_0p_n)\bmod N$，状态 $\Sigma_n:=((n-h)\bmod p,\ s_{n-1},\ s_n)$（$n\ge h$；$p_{-1}=1$，$q_{-1}=0$）。

  则：
  - (a) $\beta\notin\mathbb Z\alpha+\mathbb Z$；
  - (b) $(\Sigma_n)_{n\ge h}$ 是纯周期的；
  - (c) 当 $n\to\infty$ 且 $(n-h)\bmod p=j$ 时，$1/\theta_n\to\lambda_j=[b_j;b_{j+1},\dots]+[0;b_{j-1},b_{j-2},\dots]$；
  - (d) $\mathcal K_\alpha(\beta)=\max\lambda_j\,d_N(s)/N$，取遍一个周期内的所有状态 $(j,\cdot,s)$；因此 $\mathcal K_\alpha(\beta)<1/\sqrt3$ 当且仅当对周期内**每个**状态都有整数不等式 $3\Delta\,d_N(s)^2<N^2C_j^2$。

  - strategist 推导要点（不是证明）：$q_n\beta=(uq_n+v_0p_n)/N+v_0\varepsilon_n/N$，后一项趋于 0；每个转移矩阵的行列式都是 $\pm1$，所以状态映射是有限集上的双射；$\lambda_j$ 由 $M_j$ 的两个不动点之差得到。
  - **用途与限度**：每个周期–挠点对都给出 $c^*(\alpha)$ 的**严格上界**，从而也是 $\kappa_*$ 的上界，全过程不需要浮点或数值极限。它**不给下界**：挠点只是全部 β 的一部分（B27）。

- **R8-U4（$\sqrt3$ 处的取值；候选，需文献核查）**。取 $\alpha=\sqrt3=[1;\overline{1,2}]$。
  - (a) $\beta_0:=(3-\sqrt3)/6\notin\mathbb Z\alpha+\mathbb Z$，且 $\mathcal K_{\sqrt3}(\beta_0)=1/\sqrt3$。因此 $\kappa_*\le c^*(\sqrt3)\le1/\sqrt3$。
  - (b) $c^*(\sqrt3)\ge1/\sqrt3$，所以 $c^*(\sqrt3)=1/\sqrt3$，并且能取到。
  - strategist 推导要点（不是证明，**须先由代码精确核验**）：在 U3 中取 $N=6$，$(u,v_0)=(3,-1)$。预期 $|y_n|$ 在 $a_{n+1}=1$ 处趋于 $1/3$，在 $a_{n+1}=2$ 处趋于 $1/6$，两处的代价相等。(b) 用 U0：分别在 $a=1$ 和 $a=2$ 处计算 $S_n$ 的极限，预期较大的一个是 $\sqrt3$。
  - 若 (a) 成立，则 $\kappa_*\ge2/3$ 为**假**，因为 $1/3<4/9$。因此本轮**不**为“$\kappa_*\ge2/3$”立节点。只有 (a) 经代码核验并通过审计后，总控才能把这条路线记入 DEAD_ENDS。
  - **内部去重**：Paper 1 也用到 $[\overline{1,2}]$ 的轨道（remark “A nonconstant-period example”），但那里研究的是二次数轨道逼近谱 $\mathcal L_\tau$，不是沿收敛分母的 $\mathcal K_\alpha$；两者关系**未做换算**，不得混用。仓库内只对 √3 的几种写法做了 grep（`artifacts/`、`research/`、`proofs/`、`paper1_e_plus_pi/`、`paper2_spectral_gap_dimension/`、`epi_formal/EpiFormal/` 的 .md/.tex/.lean），没有找到 $c^*(\sqrt3)$；没有检索其他写法。**没有为 $\sqrt3$ 或 $1/\sqrt3$ 做外部检索。**

- **R8-U5（一致下界猜想；R8 瓶颈，2026-11-29 移交 R9-V1；候选，需文献核查）**。对**每个**无理数 α 和**每个** $\beta\in\mathbb R\setminus(\mathbb Z\alpha+\mathbb Z)$，
  $$\mathcal K_\alpha(\beta)=\limsup_{n\to\infty}\frac{\lVert q_n\beta\rVert}{q_n\lvert q_n\alpha-p_n\rvert}\ \ge\ \frac1{\sqrt3}.$$
  等价地，对一切无理 α 有 $c^*(\alpha)\ge1/\sqrt3$，即 $\kappa_*\ge1/\sqrt3$。对 α 没有任何附加条件，部分商有界或无界都包括在内。
  - 若 U4(a) 与 U5 都成立，则 $\kappa_*=1/\sqrt3$，且在 $\alpha=\sqrt3$、$\beta=\beta_0$ 处取到。这个等式是推论，不另立节点。
  - **不依赖 Akiyama–Kaneko 换算**（U8），也不依赖 U1、U4。若 U5 为假，U4 仍可能成立。
  - **阈值来源（诚实说明）**：$1/\sqrt3$ 来自 U4 的候选证书，以及下面未审的局部启发，不是从数据拟合的。即使启发有误，U4(a) 若成立，仍给出 $\kappa_*\le1/\sqrt3$。
  - strategist 启发（**不是证明，未审**；供 prover 参考，也供 skeptic 攻击）。反设最终有 $|y_n|\le\tau\theta_n$，$\tau<1/\sqrt3$。由 U0(a)，有无穷多个 $n$ 使 $m_n\ne0$。
    1. $a=1$ 时，用 U0(b) 看 $S_n$ 能否排除缺陷。
    2. $a=2$ 时，先由 $S_n$ 推出两侧邻字母都是 1；这两处不能有缺陷，所以 $y_{n+2}=y_{n+1}+y_n$，$y_{n-2}=y_n-y_{n-1}$。于是得到第二个约束：$|m_n|\le\tau S'_n$，其中 $S'_n:=(a+2)\theta_n+\theta_{n+2}+\theta_{n-2}$，并且 $S_n+S'_n=\dfrac{4a+4}{a+x+v}$。再与 $a=2$ 时的 $S_n\le(x+v+2)/2$ 合并，预期恰好得到 $\tau\ge1/\sqrt3$。
    3. $a\ge3$ 时，分别按两侧的邻字母分情形，预期要用到 $|i-n|\le3$ 的约束。**这一步最没有把握**：情形多，字母无界，两侧也可能不对称。

- **R8-U6（后备下界 1/2；候选，需文献核查）**。对一切无理 α，$c^*(\alpha)\ge1/2$。U5 蕴含 U6。只有 U5 被证伪、且没有小于 $1/2$ 的证书时，它才成为下一个瓶颈候选。$1/2$ 只是自然的中间阈值，没有推导依据。

- **R8-U7（$\kappa_*$ 与 $\nu_{\inf}$ 的关系；待定）**。
  - (a) $\kappa_*\le\nu_{\inf}$。依据：对每个有限词 $W$，取 $A_k=k$，就得到一个块 Hurwitz 数；由 R6-S2（L3），它的 $c^*=\nu(W)$。然后对 $W$ 取下确界。
  - (b) 若 U4(a) 成立，则 $\kappa_*\le1/\sqrt3<2/3\le\nu_{\inf}$，所以 $\kappa_*<\nu_{\inf}$。最后一个不等号来自 R7-T1（L3）。
  - **不成立或未证的方向**：
    - $\nu_{\inf}\le\kappa_*$ 没有证明；若 U4(a) 成立，它就为假，于是 $\kappa_*=\nu_{\inf}$ 也为假。
    - $\kappa_*$ 的下界（包括 U5）只能推出 $\nu_{\inf}$ 的同一下界，而 R7-T1 已经给出更强的 $2/3$。
    - $\nu_{\inf}$ 的下界推不出 $\kappa_*$ 的下界：R7-T1 的步 3–4 用到左边界 $X_0=0$ 来取“第一个非零缺陷”，一般无理数没有这样的边界（B26）。

- **R8-U8（Akiyama–Kaneko 换算；独立节点；预期类别 5）**。对整数 $b\ge1$，令 $\theta:=\frac{b+\sqrt{b^2+4}}2$，$\theta_2:=-1/\theta$，$\alpha_b:=[0;\overline b]=1/\theta$。下面 $\theta_n$ 始终是 KL 归一化量，$\theta^n$ 是幂。
  - (a) $\beta\mapsto\xi:=\frac{\theta\beta}{\theta-\theta_2}$ 是 $\mathbb R\to\mathbb R$ 的双射，且对一切 β，$\mathcal K_{\alpha_b}(\beta)=\sqrt{b^2+4}\,\limsup_{n\to\infty}\lVert\xi\theta^n\rVert$。
  - (b) 记 $X_0:=\frac1{\theta-\theta_2}\mathbb Z[\theta]$，则 $\xi\in X_0\iff\beta\in\mathbb Z\alpha_b+\mathbb Z$。
  - (c) **条件陈述**：对每个 $b\ge3$，若 Akiyama–Kaneko 推论 4.4 的原文确实给出：对一切 $\xi\notin X_0$ 有 $\limsup_n\lVert\xi\theta^n\rVert\ge b/(b^2+4)$，且某个这样的 ξ 取到等号，则 $c^*(\alpha_b)=b/\sqrt{b^2+4}$。
  - **审计时须对照原文核对**：
    - $\mathcal L(\theta)$ 中 ξ 的取值范围、$n$ 的范围，以及 limsup 的定义；
    - 条件是 $\theta>3$ 还是 $\ge3$，以及它与 $b$ 的对应关系；
    - $X_0$、$X_1$ 的定义，以及 $\theta_2$ 的符号；
    - 推论 4.4 取等的条件；
    - v6 对定理 2.2 的勘误是否影响定理 4.3 和推论 4.4。

    现有内容来自 WebFetch 转述，原文**未逐字核到**。(a)(b) 不依赖该文，可以单独审计。附录 A 的数值（类别 4）只检查了 $b=3..8$ 的一个 β，不检验下界。

- **R8-U9（常数部分商 $b=1,2$；待定，需文献核查）**。
  - (a) $c^*([0;\overline1])=\sqrt5/3$，由 $\beta=1/3$ 取到；(b) $c^*([0;\overline2])=1/\sqrt2$，由 $\beta=(1+\alpha_2)/4$ 取到。
  - strategist 推导要点（不是证明）：下界用 U0(b)：这里 $S_n\to(b+2)/\sqrt{b^2+4}$。上界用 U3，分别取 $N=3$ 和 $N=4$。
  - 检索报告记录，Akiyama–Kaneko v6 的开放问题 (1) 列出了 $(1+\sqrt5)/2$ 与 $1+\sqrt2$。**具体问的是什么，未核到**，它可能是整个谱或最小极限点，而不是这里的最小值。因此**不得**说 U9 解决了该问题。

- **R8-U10（Toy T7；待定，需文献核查）**。若 α 无理，且对充分大的 $n$ 有 $a_n\in\{1,2\}$，则 $c^*(\alpha)\ge1/\sqrt3$。它是 U5 的特例，对应启发步 1–2。若 U4 成立，则常数 $1/\sqrt3$ 在这一类中取到。

### R8.4 哪些数可以作为 $\kappa_*$ 的界

| 常数 | 现状与依据 | 能否证伪、怎样证伪 |
|---|---|---|
| $1/4$（下界） | 已证：Lean `cstar_ge_quarter_irrational`（L3） | — |
| $1/3$（下界） | U1，未审；单指标论证的常数上限就是它（B25），但这不说明 $\kappa_*=1/3$ | 找到 $\mathcal K<1/3$ 的证书即可否定 |
| $1/2$（下界） | U6，后备，没有推导依据 | 同上，阈值换成 $1/2$ |
| $1/\sqrt3$（上、下界） | 上界见 U4(a)，未审；下界见 U5（瓶颈），未审 | 上界直接核验；下界由 $\mathcal K<1/\sqrt3$ 的整数证书否定 |
| $2/3$（下界） | 若 U4(a) 成立即为假；在 U4 核验前只标“受候选证书威胁” | U4 的整数核验 |
| $149729481594/215600073119$（上界，约 0.694478） | 由 R6-S2、R6-S7（L3）与一次精确计算（类别 4）得到；数值抄自“R7 Step 4 结果”。它是上界，只用到 $\nu(W)\le v(r)$，不需要该值就是 $m^*$ | — |

- **常数部分商能否给出更好的上界？不能。** 若 U8(c) 成立，则 $b\ge3$ 时 $c^*(\alpha_b)^2=b^2/(b^2+4)\ge9/13>1/3$；若 U9 成立，则 $b=1,2$ 时平方值分别为 $5/9$ 和 $1/2$，也都大于 $1/3$。所以在这些条件下，常数部分商类的所有 $c^*$ 都大于 $1/\sqrt3$，不会改进 U4 的上界。仅凭 U8 或 U9 的换算，也得不到**一切**无理数的下界。
- **部分商有界的周期连分数能否给出严格上界？能。** 用 U3 的整数比较即可，不需要浮点。但要**确定**某个周期 α 的 $c^*$，还需对所有 β 给出下界（例如 U4(b) 的单指标论证，或经过审计的窗口证书）。

### R8.5 Toy / 校准

| Toy | 内容 | 保留的困难 | 丢掉的困难 | 能否迁回 |
|---|---|---|---|---|
| T7（节点 R8-U10） | 部分商最终都属于 $\{1,2\}$ | B26：没有左边界，两侧都必须耦合；U5 的候选临界结构 $\overline{1,2}$ 也在其中 | B27 中的字母无界，以及启发步 3 的 $a\ge3$ 情形 | 部分可以：字母 1、2 的局部论证可用于 U5，但 $a\ge3$ 必须另证 |
| T8（已知答案校准） | U9（$b=1,2$）、U4(a)（$\sqrt3$），以及附录 A 在 $b=3..8$、$\beta=1/\sqrt{b^2+4}$ 处的数值 | — | — | U9、U4 尚未审计，所以只能检查脚本与推导是否一致。两者不一致时必须**两边都查**，不得默认脚本正确 |

### R8.6 路线 E（旁支：一切无理数的一致 KL 常数；节点 R8-U0…U10）

- PASS(B1–B7, B11, B13–B16, B18, B19): N/A。路线 E 不涉及 π 或 $e+\pi$。（B8、B9、B12 已被取代，分别由 B13、B14、B15 覆盖。）
- PASS(B10): 路线 E 不是 ROOT 的改写，对外不得写成“更接近 $e+\pi$”。
- PASS(B17): 不把 U 节点当作 π 的稀疏事实来源。
- PASS(B20): 不把大部分商当作解耦点，也不要求存在大部分商。U5 在**每个**非零缺陷附近取有限窗口，窗口外的影响全部放进 $x,v\in[0,1]$，因此有界型 α 也在范围内。U3 处理有界周期 α 时用的是精确公式，不用解耦。
- PASS(B21): U1、U2、U4、U5、U6、U8–U10 都涉及 KL 常数，KL 1991 原文尚未取得，对外只写“待定”或“候选（需文献核查）”。第一轮检索查过 1/4 能否改进，没有找到来源；**没有**专门检索 $1/\sqrt3$、$\sqrt3$ 或一切无理数的最优常数。
- PASS(B22): 不需要 $e^{1/m}$ 等具体常数的展开。U3、U4、U9 使用的连分数都是直接给定的周期展开；$\sqrt3=[1;\overline{1,2}]$ 由 prover 用二次方程自证。
- PASS(B23): 沿用 `research/r7_prior_work_20261129.md` 的检索范围和未取得清单。有限连续子方向检索较弱，Barnes–Swinnerton-Dyer、Cusick–Flahive、Dubickas 等来源没有读。U4、U5 的检索还应补充 $x^2-4x+1$（$2+\sqrt3$）相关的 $\limsup\lVert\xi\theta^n\rVert$ 文献；两种泛函的对应关系要先推导，这一步还没有做。
- PASS(B24): (i) U5 不用单指标论证，在 $a=2$ 处至少耦合 5 个指标（$|i-n|\le2$）。(ii) 有限搜索只用来寻找反例；任何下界都必须来自证明，或来自 B27 所要求的严格窗口证书。
- PASS(B25): U5 同时使用 $S_n$ 与相邻字母给出的约束；U1 不打算超过 1/3。
- PASS(B26): U5 不假设有第一个非零缺陷，也不使用 $X_0=0$。它只用“有无穷多个非零缺陷”（U0(a)），并且两侧都允许有缺陷。
- PASS(B27): 搜索、严格上界和严格下界分三部分报告（见“当前主攻”）；字母无界的情形用闭区间参数统一处理；临界点 $\tau=1/\sqrt3$ 处必须使用符号证明。

| Dn | 路线 E 与之差异 |
|---|---|
| D1–D6、D8、D10–D16 | N/A：不涉及 π、ROOT 或 P1，也不使用其中的构造 |
| D7 $Q_j$ 稀疏 limsup | 不对 π 或 $e$ 的稀疏子列作断言；对象是任意 α 的**全部**收敛分母，以及任意 $\beta\notin\mathbb Z\alpha+\mathbb Z$ |
| D9 阶乘窗口 | 不用 |
| D17 有限排除 | 不排除分母；有限计算只用于寻找 U5 的反例，或在明确的假设下给出局部严格界 |
| D18 重做 Paper 2 / 2E | 已覆盖的是 $W=\varnothing$、$W=(1,1)$ 和增长部分商；路线 E 研究一切无理数上的下确界与有界周期 α，不重做这些结果 |
| D19 流程 | 证明稿只放承重证明链，解释另放 `proofs/R8-Uk-remarks.md`；修补遵守 D-5 |
| D20 $\inf_W\nu(W)=1/4$ | 立节点前先核对了已形式化的界：$1/\sqrt3>1/4$，与 `cstar_ge_quarter_irrational` 不冲突；$1/\sqrt3<2/3$，与块 Hurwitz 类的 R7-T1 也不冲突。U5 的对象是 $\kappa_*$，不是 $\inf_W\nu(W)$ |

## R9 旁支轨（2026-11-29 R9 Step 1 strategist；依据 PROBLEM.md §4b）

> **与 $e+\pi$ 的无理性无关**，不推进 ROOT、N6、P1；没有触及 B1 的新信息，主轨继续暂停。本轮只处理 Akiyama–Kaneko（下称 AK，arXiv:1911.06170）推论 4.2 与 $c^*(\sqrt3)$ 的换算，目的是确定**文献归属**。
> 本轮没有做数值计算，没有联网，也没有引入新书目。AK 的内容全部抄自 `research/r8_prior_work_20261129.md`（下称 R8 报告）中的**转述**。凡标“strategist 推导”的内容都未经审计。
> **给总控**：审计 R9-V1 时，只把 §R9.1 和证明稿交给审计员。§R9.2 及之后各节、“当前主攻”、R8 报告都含推导思路，不得附上，也不要让审计员去读整个条目（R8-U5 的审计曾因此不算完全盲审）。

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

### R9.2 R9-V1 的推导思路（strategist 推导，不是证明；**不得交给审计员**）

- **类别与依赖**：方向 S，状态 `L0_CONJECTURE`，预期类别 5（与 U8 相同）。V1 只改写泛函，不给出任何下界，**不依赖 AK、R8-U3 或 R8-U5**。$\sqrt3=[1;\overline{1,2}]$、初值和 $\delta_n$ 的公式可参考 proofs/R8-U4a.md 步 2–3；证明稿应自证，或明确引用并注明该稿的状态。
- **写法和下标**：记 $\bar\theta:=2-\sqrt3=1/\theta$。预期 $q_{2k+1}=(\theta^{k+1}-\bar\theta^{k+1})/(2\sqrt3)$（$k\ge0$），与 $q_1=1$、$q_3=4$ 相符。因此 $q_{2k+1}\beta-\xi\theta^k=-\bar\theta^{k+1}\beta/(2\sqrt3)$，$\xi=\theta\beta/(2\sqrt3)$ 正好让 $n=2k+1$ 对应指数 $k$。若改用 $\xi'=\beta/(2\sqrt3)$，则 $n=2k+1$ 对应指数 $k+1$。
- **错一个 θ，limsup 查不出来**：$\xi'\theta^{k+1}=\xi\theta^k$，所以 $L(\xi')=L(\xi)$。又因为 $\theta\,\Xi_0=\Xi_0$，而乘以 θ 会**交换** $\Xi_1^{1}$ 与 $\Xi_1^{-1}$，所以并集形式的 (e) 也不变。只有 (a) 的逐项对应和逐陪集的 (e) 能发现这个错误，所以 V1 把这两条都写进了陈述。
- **权**：由 R8-U4a 式 (4)，$1/\delta_n$ 在奇数指标处趋于 $2\sqrt3$，在偶数指标处趋于 $\sqrt3$。
- **偶数指标**：因为 $a_{2k+1}=1$，所以 $q_{2k}=q_{2k+1}-q_{2k-1}$（$k\ge0$，其中 $q_{-1}=0$），于是 $\limsup_k\lVert q_{2k}\beta\rVert\le2L(\xi)$。乘以 $\sqrt3$ 就是 (b) 的上界。由 R8-U4a 步 7.1，$\beta_0$ 处 (b) 取等号，**没有余量**。
- **集合**：$\mathbb Z[\sqrt3]=\mathbb Z+\mathbb Z\sqrt3$，θ 是其中的单位。再用 $\theta\beta_0=(3+\sqrt3)/6=2\sqrt3\cdot(1+\sqrt3)/12$。
- **最可能出错的地方**：(b) 中的系数 2；(e) 中的 σ；把 (c) 在 0 处的情形误写成“$\mathcal K=0\iff\beta\in\Lambda$”（这需要 KL 型结果，不属于纯换算）。

### R9.3 R9-V2 的正式陈述（`L0_CONJECTURE`；方向 S；**条件节点，类别 2**）

沿用 §R9.1 的记号。**假设 H_AK** 是下面三条的合取。每一条都标：**仅经转述核到，原文待人工核对**。

- **(AK-1)** 对每个 $\xi\in\mathbb R\setminus\Xi_0$，$L(\xi)\ge1/6$。〔转述来源：推论 4.2 的第一个下界 $1/(2+b)$，取 $b=4$；仅经转述核到，原文待人工核对〕
- **(AK-2)** 对每个 $\xi\in\mathbb R\setminus(\Xi_0\cup\Xi_1)$，$L(\xi)\ge1/5$。〔转述来源：推论 4.2 的第二个下界 $1/(1+b)$，取 $b=4$；仅经转述核到，原文待人工核对〕
- **(AK-3)** 对每个 $\xi\in\Xi_1$，$L(\xi)=1/6$。〔转述来源：**定理 4.1** 把 $X_n$ 定义为 limsup **等于** $p_n/q_n$ 的全体 ξ，其中 $p_1/q_1=1/(2+b)$，再与推论 4.2 给出的 $X_1$ 合用。推论 4.2 本身是否写出这个等号，转述没有说明；仅经转述核到，原文待人工核对〕

**转述中的集合与上面记号的对应**（同样待人工核对）：$b=4$ 时，$\theta$ 是 $x^2-4x+1$ 的大根，$\theta_2=2-\sqrt3$，$\theta-\theta_2=2\sqrt3$，$b^2-4=12$。转述中的 $X_0=\frac1{\theta-\theta_2}\mathbb Z[\theta]$ 读作 $\Xi_0$；$X_1=\pm\frac{\theta-1}{b^2-4}+X_0$ 读作 $\Xi_1$，其中 ± 表示两个陪集的并。

**命题 R9-V2（条件命题）。** 若 R9-V1 与 H_AK 都成立，则：
- (i) 对每个 $\beta\in\mathbb R\setminus\Lambda$，$\mathcal K_{\sqrt3}(\beta)\ge1/\sqrt3$，因此 $c^*(\sqrt3)\ge1/\sqrt3$。（只用 V1 和 AK-1。）
- (ii) 对每个 $\beta\in(\beta_0+\Lambda)\cup(-\beta_0+\Lambda)$，$\beta\notin\Lambda$ 且 $\mathcal K_{\sqrt3}(\beta)=1/\sqrt3$，因此 $c^*(\sqrt3)\le1/\sqrt3$。（只用 V1 和 AK-3。）
- (iii) 对每个 $\beta\in\mathbb R\setminus\bigl(\Lambda\cup(\beta_0+\Lambda)\cup(-\beta_0+\Lambda)\bigr)$，$\mathcal K_{\sqrt3}(\beta)\ge\dfrac{2\sqrt3}5>\dfrac1{\sqrt3}$。（只用 V1 和 AK-2。）
- (iv) $c^*(\sqrt3)=1/\sqrt3$，并且 $\{\beta\in\mathbb R\setminus\Lambda:\mathcal K_{\sqrt3}(\beta)=1/\sqrt3\}=(\beta_0+\Lambda)\cup(-\beta_0+\Lambda)$。

**不在结论中的内容**：
- (iii) 只说明对 $\beta\notin\Lambda$，$\mathcal K_{\sqrt3}(\beta)$ 不落在开区间 $(1/\sqrt3,\,2\sqrt3/5)$ 内。H_AK **推不出** $2\sqrt3/5$ 能否取到，所以**不得**把它写成“次小值”。
- 谱的其他离散值和极限点 $\sqrt3-1$ 都要用到定理 4.1 的其余内容，不在 H_AK 中，V2 不作断言。
- V2 只涉及 $\alpha=\sqrt3$，推不出 R8-U5，也推不出 $\kappa_*\ge1/\sqrt3$；取等点的唯一性只在 $\sqrt3$ 处成立，不是对所有 $(\alpha,\beta)$ 成立。

**与 R8-U4 的关系**：R8-U4（`L3_FORMALIZED`）已经**不依赖 AK** 证明 $c^*(\sqrt3)=1/\sqrt3$，并证明 $\beta_0$ 取到这个值。其中 (b) 的下界在 Lean 中来自 R8-U5（`cstarReal_sqrt3` 使用 `cstarReal_ge`），所以它不依赖 AK，但**依赖 U5**。V2 不改变 U4 的陈述、证明和状态，只用于两件事：说明取值与可取到性的**文献归属**；在 H_AK 成立时，补充取等陪集和上面的空隙。这两项补充信息都没有形式化。
- 蕴含式“V1 + H_AK ⇒ V2”可以审计，但审计通过只说明**推理**正确，不能说明 H_AK 就是 AK 原文的内容。归属结论和类别调整都要等人工核对原文；届时 V2 的类别由总控重新确定（预期 5）。

### R9.4 H_AK 中尚不明确的前提（交人工核对 AK 正式发表版）

| 编号 | 还不明确的内容 | 对 V2 的影响 |
|---|---|---|
| P1 | 推论 4.2 自己的假设：是否沿用定理 4.1 的 $\theta>3$ 和 $\theta_2>0$，以及 $b$ 的范围。摘要写 $\theta\ge3$，定理写 $\theta>3$ | $2+\sqrt3>3$，所以两种条件都满足；但仍须确认推论确实包括 $b=4$ |
| P2 | 推论 4.2 中 ξ 的范围。转述只在 $\mathcal L(\theta)$ 和定理 4.1 的 $X_n$ 处写了 $\xi\in\mathbb R$，没有单独说明推论 4.2 | 若 ξ 的范围更小，AK-1、AK-2 就不是对全体实数成立，(i)(iii)(iv) 都推不出来 |
| P3 | $\lVert\cdot\rVert$ 的定义、limsup 中指数的范围，以及 θ、θ₂ 是不是大根及其共轭。原文用 α 表示底，R8 报告改写成 θ | 起点改变有限项不影响 limsup；其他差异须逐项核对，防止符号替换出错 |
| P4 | $\mathbb Z[\theta]$ 是否指 $\{u+v\theta:u,v\in\mathbb Z\}$ | 决定 $X_0$ 是否等于 $\Xi_0$ |
| P5 | $\pm\frac{\theta-1}{b^2-4}+X_0$ 是否指两个陪集的并，以及分子、分母和符号 | 决定 $X_1$ 是否等于 $\Xi_1$，从而影响取等点 |
| P6 | AK-3 的出处：推论 4.2 的 $X_1$ 是否就是定理 4.1 的 $X_1$，后者是否由**等号**定义，以及 $p_1/q_1$ 是否等于 $1/(2+b)$ | 缺少 AK-3 时，V2 只剩 (i)(iii) 和“取等点**只能**在两个陪集中”，不能说 AK 给出取等。R8-U4(a) 可以证明 $\beta_0$ 处取等，但这不是 AK 的结论 |
| P7 | 两个下界是 $\ge$ 还是 $>$，以及是否取到。若原文是严格号，还要看它是否对每个 ξ 都成立 | 目前按转述采用 $\ge$；$1/5$ 能否取到不在 H_AK 中 |
| P8 | v6 对定理 2.2 的勘误是否影响 §4（一次转述说不影响，但没有逐行核对）；正式发表版与 v6 是否一致；三次转述可能来自同一份 TeX，不算独立来源 | 核对之前不得说“AK 已证明” |

**没有为其他 $b$ 立节点（即不立 R9-V3）**：R8 报告 §2.3 的推广（$b\ge4$，$\alpha=[1;\overline{1,b-2}]$）仍是**未审线索**，不得引用。它除了要重复 V1 的全部换算，还需要 P1–P8 对一般 $b$ 成立；其中偶数指标的论证需要 $2/(b-2)\le1$，即 $b\ge4$，不适用于 $b=3$（黄金比情形）。$x^2-bx-1$ 一族由 R8-U8 处理，不受本轮影响。

### R9.5 R8 节点的备注更新（只追加；陈述、证明和状态都不变）

> 这些备注单独放在这里，**没有**写进 §R8.3 的条目，因为 proofs/R8-U4a.md 和 proofs/R8-U5.md 逐字抄录了对应条目。备注与 §R8 旧文字不一致时，以备注为准；旧文字保留，供追溯。

- **R8-U4**：**建议类别 5**，但**换算（R9-V1）尚未审计，AK 原文也没有人工核对**，所以类别还没有最终确定。§R8.3 标题中的“候选，需文献核查”是旧标签。条目末尾“没有为 $\sqrt3$ 或 $1/\sqrt3$ 做外部检索”也已过时：R8 报告做了第二轮检索，并找到了 AK 推论 4.2。U4 仍是项目自己的证明，不得写成新结果。
- **R8-U5**：状态保持 `L3_FORMALIZED`，类别只写**“候选（需文献核查）”**，文献归属未定。瓶颈标记移交 R9-V1，不影响 U5 的陈述和状态。V1、V2 都不涉及一切无理数，所以不改变 U5 的归属。
- **R8-U6**：条目说 $1/2$“没有推导依据”，§R8.4 的表也这样写。R8 报告 §3.1 给出了一个线索：若内部记录对 Stewart 判据的**第三手**转述准确，则对**有界型** α 有 $c^*(\alpha)\ge1/2$（推导**未审计**，Stewart 与 KL 原文都未核到）。因此 $1/2$ 在有界型上**有未核实的文献线索**，但对一切无理数，这条线索没有给出依据。U5（L3）蕴含 U6；本轮不改 U6 的状态。
- **R8-U8**：
  - 审计清单中的部分项目已有**转述**：ξ 取遍全体实数；$n\to\infty$；定理 4.3 写 $\theta>3$，摘要写 $\ge3$，R8 报告推导（未审）它对应 $b\ge3$；$X_1=\pm\frac{\theta}{4+b^2}+X_0$；取等来自定理 4.3 中 $X_n$ 的等号定义。清单原来只说由推论 4.4 取等，来源不同，须分开核对。
  - v6 勘误是否影响 §4，也只有一次转述说不影响。以上内容都**不能代替人工核对**，U8(c) 仍是条件陈述。
  - U8 处理 $x^2-bx-1$，V1 处理 $x^2-4x+1$。两者是不同的换算，不能互相代替审计。
- **R8-U9**：
  - 条目转述开放问题 (1) 时漏了 $(3+\sqrt5)/2$，还写着“具体问的是什么，未核到”。R8 报告 §2.1 的**转述**是：能否把定理 4.1、4.3、7.3 推广到 $\theta\le3$ 的 $(3+\sqrt5)/2$、$(1+\sqrt5)/2$、$1+\sqrt2$。
  - U9 只涉及最小值，没有给出谱的离散部分，所以仍然**不得**说它解决了该问题。
  - AK 的假设不包括 $b=1,2$。$b=2$ 时用推论 4.4 的公式外推，数值恰好与 U9 相同，但这不是先例。U9 的类别仍为“待定”。

**与 R8 报告核对时发现的不一致**（只列出，没有改动旧文字）：

| 位置 | 旧文字 | R8 报告或仓库现状 | 处理 |
|---|---|---|---|
| “R8 形式化与文献核查”中的 AK 条目 | 说 AK 推论 4.2 给出 $\beta_0$ 取等和“次小值” | 按转述，推论 4.2 只给出两个下界；取等来自定理 4.1 对 $X_n$ 的等号定义；$2\sqrt3/5$ 能否取到不由推论 4.2 给出 | 以 §R9.3 为准 |
| R8 报告 §2.2 的结论与 §6（不改） | “R8-U4(a)(b) 都能由 AK 推出”；U4 可“完全化归为 AK 推论 4.2” | 若只用转述中的推论 4.2，得不到取等；还需要定理 4.1（AK-3） | 见 §R9.4 的 P6 |
| §R8.6 PASS(B21) | “没有专门检索 $1/\sqrt3$、$\sqrt3$ 或一切无理数的最优常数” | 第二轮检索已经查过这些词（仍是负搜索，不完整） | 见 BARRIERS 的 B21 补充说明 |
| §R8.6 PASS(B23) | $x^2-4x+1$ 对应的泛函换算“还没有做” | R8 报告 §2.2 有未审推导，现已立为 R9-V1 | 仍然未审，不得引用 |
| 边（mermaid） | 只有 U0→U4、U3→U4，没有 U5→U4 | 已形式化的 U4(b) 用到 U5；U4(a) 的证明不用 U0 或 U3 | 只记录，没有改动 R8 的边，由总控决定 |
| BARRIERS 的 B23 | 把 Pinner 与 Paudel–Pinner 列为“未打开” | R7、R8 两份报告都有阅读记录（转述），但与 $\mathcal K_\alpha$ 的换算仍未定 | 见 BARRIERS 的 B23 补充说明；B23 **未清** |
| DEAD_ENDS 的 D21 | 注明“未形式化” | U4(a) 已在 Lean 中形式化（L3） | 本轮不改 DEAD_ENDS，由总控决定是否追加说明 |
| `research/r7_prior_work_20261129.md` §2.1（不改） | 漏了定理 4.1、推论 4.2 和 $(3+\sqrt5)/2$ | R8 报告 §6 已列出这一遗漏 | 引用时以 R8 报告为准，仍须人工核对原文 |

### R9.6 路线 F（旁支：$\sqrt3$ 处的文献归属；节点 R9-V1、R9-V2）

以下通行证和不重复声明**同时适用于 V1 和 V2**；只适用于其中一个节点时会单独写明。
- PASS(B1–B7, B11, B13–B16, B18, B19): N/A。路线 F 不涉及 π 或 $e+\pi$。（B8、B9、B12 已分别由 B13、B14、B15 取代。）
- PASS(B10): V1 是泛函的等价改写，V2 只处理文献归属。两者都不降低 ROOT 或 U5 的难度，对外不得写成“更接近 $e+\pi$”。
- PASS(B17): N/A。不把 V1、V2 当作 π 的稀疏事实来源。
- PASS(B20): 不使用大部分商或块间解耦。V1 只用 $\sqrt3$ 的显式二次递推，所以有界型不构成障碍。
- PASS(B21): 不作新颖性主张。V1 不依赖文献；V2 把 AK 的内容全部写成显式假设，并由人工核对原文。KL、Stewart 和 Komatsu 等缺口**没有因此清除**。
- PASS(B22): 不需要 $e^{1/m}$ 等具体常数的展开。$\sqrt3=[1;\overline{1,2}]$ 由证明稿自证，或引用 proofs/R8-U4a.md 步 2。
- PASS(B23): 不使用“类别 1”的表述。V1 只核对 $\sqrt3$ 处这一种换算，不能排除其他先例。
- PASS(B24): (i) N/A：V1 不给下界，V2 的下界来自 H_AK，不来自单指标论证。(ii) 有限检查只用来寻找 V1 的反例，不能代替 limsup 的证明，也不能检验 H_AK。
- PASS(B25): N/A。路线 F 不研究一切无理数的三角不等式常数。
- PASS(B26): 不使用左边界，也不把 $\sqrt3$ 处的结论推广到其他 α 或 $\nu_{\inf}$。
- PASS(B27): 有限 $n$ 的核对、挠点的精确周期计算和 limsup 的证明分开报告；不使用有限段的最大值判断 limsup。

| Dn | 路线 F 与之差异 |
|---|---|
| NOT-REPEAT(D1–D6, D8, D10–D16) | N/A：不涉及 π、ROOT 或 P1，也不使用其中的构造 |
| NOT-REPEAT(D7) | 研究 $\sqrt3$ 的**全部**收敛分母，不对 $e$ 的 $Q_j$ 或 π 作断言 |
| NOT-REPEAT(D9) | 不用阶乘窗口 |
| NOT-REPEAT(D17) | 不排除分母；有限计算只用来检验换算 |
| NOT-REPEAT(D18) | 不重做 Paper 2 / 2D / 2E 的谱或阈值结果；α 固定为 $\sqrt3$，部分商有界 |
| NOT-REPEAT(D19) | V1 的正式陈述（§R9.1）与推导思路（§R9.2）分开；证明稿只放承重内容，修补遵守 D-5 |
| NOT-REPEAT(D20) | 不提出下确界猜想；$1/\sqrt3$ 与已形式化的 U4、U5 相符，也不涉及 $\inf_W\nu(W)$ |
| NOT-REPEAT(D21) | 不主张大于 $1/\sqrt3$ 的一致下界。V2(iii) 中的 $2\sqrt3/5$ 只在 $\alpha=\sqrt3$ 处排除三个陪集之后成立，不是对所有 $\beta\notin\Lambda$ 成立的下界，也不是一致下界 |

## 边

```mermaid
graph TD
  K4 --> K2
  K2 --> K3
  K1 --> N6
  K2 --> N6
  N6 --> N-I0
  N-I0 --> ROOT
  N-R0 --> ROOT
  K1 --> R6-N2
  K2 --> R6-N2
  R6-N1 -.-> R6-N4
  R6-N2 -.-> R6-N4
  R6-N4 -.-> N6
  R6-N3
  R6-S1 --> R6-S2
  R6-S2 --> R6-S3
  R6-S2 --> R6-S4
  R6-S2 --> R6-S5
  CAL[Paper 2 W=∅ / Paper 2E W=1,1] -.-> R6-S2
  THM0006[THM-0006] --> R6-S6
  R6-S7 --> R7-T1
  R7-T3 -.-> R7-T1
  R7-T3 --> R7-T5
  R7-T3 --> R7-T7
  R7-T1 -.-> R7-T2
  R7-T7 -.-> R7-T2
  R7-T7 -.-> R7-T1
  R6-S1 --> R7-T4
  R6-S7 --> R7-T4
  R7-T7 -.-> R7-T4
  R6-S2 --> R7-T6
  R7-T5 --> R7-T6
  R7-T6 --> R6-S3
  R7-T4 --> R6-S5
  R8-U0 --> R8-U1
  R8-U0 --> R8-U4
  R8-U3 --> R8-U4
  R8-U0 --> R8-U5
  R8-U0 --> R8-U10
  R8-U10 -.-> R8-U5
  R8-U4 -.-> R8-U5
  R8-U5 --> R8-U6
  R8-U0 --> R8-U9
  R8-U3 --> R8-U9
  R8-U8
  R8-U2
  R6-S2 --> R8-U7
  R7-T1 --> R8-U7
  R8-U4 --> R8-U7
  R9-V1 --> R9-V2
  R8-U4 -.-> R9-V2
```

（R9 补注：R9-V1、V2 同属旁支子图，**不连 ROOT、N6、P1**。V2 还需要外部假设 H_AK，它不是节点。U4 → V2 用虚线，因为 U4 只用来对照 V2 的取值和 $\beta_0$ 处取等，不参与 V2 的证明。V1、V2 都不指向 U4 或 U5，不改变它们的证明依赖。）
（R8 补注：R8-U* 同属旁支子图，**不连 ROOT、N6、P1**。U5 的证明只需要 U0，不需要 U1、U4 或 U8。U10 是 U5 的特例，它的局部论证可能被 U5 使用，但 U10 本身推不出 U5，所以用虚线。U4 → U5 用虚线，因为 U4 只提供阈值，不参与证明。U5 → U6 表示 U5 蕴含 U6；若 U5 为假，U6 须单独证明。U4 → U7 只用于 U7(b)。U2、U8 目前是独立节点；U8(c) 以未核原文的定理为条件。）
（R7 补注：R7-T* 同属旁支子图，**不连 ROOT、N6、P1**。R7-T5 → R7-T6 表示 T5 若先完成则 T6 是其特例；T6 也可以不经 T5 直接完成。R6-S1 → R7-T4 表示需要 S1 在逐块变化词上的推广，而不是直接引用。R7-T4 → R6-S5 只覆盖抽象部分，具体常数仍受 B22 阻挡。）
（R6-N3 是孤立的 Toy 节点，不连到 ROOT。R6-N4 → N6 是虚线：只提供证据，不参与证明。R6-S* 是旁支子图，**不连 ROOT、N6、P1**；CAL 是已知答案校准（作者自报 Lean，未复跑），只作虚线。R6-S4 除 S2 外还需要一族 $W$ 的渐近分析，这条边只表示依赖 S2。）

## 当前主攻

- `[BOTTLENECK]`：**R9-V1**（换算：对**每个** $\beta\in\mathbb R$，令 $\theta=2+\sqrt3$、$\xi=\theta\beta/(2\sqrt3)$，则 $\mathcal K_{\sqrt3}(\beta)=2\sqrt3\,\limsup_k\lVert\xi\theta^k\rVert$；并逐陪集给出集合对应；完整陈述见 §R9.1；方向：旁支 S；状态 `L2_AUDITED`，2026-11-29 触发人工检查点 3，等用户决定下一步；2026-11-29 R9 Step 1 strategist 从 R8-U5 移交，R8-U5 保留 `L3_FORMALIZED`，它的文献归属仍未定）。陈述不依赖 AK。

**选择理由（Hardest-Case First）**
1. **它是 V2 中唯一能由项目自己证明的部分。** H_AK 是否与原文一致，只能由人核对（§R9.4），不能用证明或计算代替。V2 的推理本身很短，所以在项目能做的工作中，风险集中在 V1。
2. **如实说明：V1 的数学风险较低。** 它是初等换算。按用户限定的范围，本轮只在 V1 与 V2 之间选择，没有重新排列旧节点（T2、T4 等）的优先级，也不表示 V1 比它们更难。V1 最脆弱的地方是没有余量的 (b)（在 $\beta_0$ 处取等号）、(e) 中的 σ，以及容易错一位的下标。
3. **两种结果都有用。** 若 V1 通过，V2 就只剩人工核对。若 V1 被证伪，R8 报告 §2.2 的换算就不成立，“建议类别 5”也要重新评估；但 R8-U4 的证明不受影响。

障碍通行证和 NOT-REPEAT 声明见 §R9.6。

**证伪测试（交给 skeptic，在 `experiments/R9-V1/` 中实现；strategist 没有做任何数值计算）**

这些检查分为三类，结论必须分开写：**F1 有限 $n$ 的核对**、**F2 挠点处的精确 limsup**、**F3 集合对应的精确核对**。前两类都**不能**证明对每个实数 β 的 limsup 等式；F3 的有限样本也不能代替 (d)(e) 的证明。记 $\bar\theta:=2-\sqrt3$。下文的“精确”指用整数或 `Fraction` 在 $\mathbb Q(\sqrt3)$ 中计算，元素写成 $x+y\sqrt3$；比较大小时用整数判断符号，不用浮点。

- **g0 校准（任一项失败即判 INVALID，脚本和推导都要查）**
  - 从连分数算法出发，精确生成 $0\le n\le400$ 的 $a_n,p_n,q_n,\delta_n$。核对 $a_0=1$，正奇数下标处为 1，正偶数下标处为 2；再核对 $1/\delta_n$ 与 proofs/R8-U4a.md 式 (4) 完全相等。
  - 取 $\beta\in\{0,1,\sqrt3,1+\sqrt3,-2+5\sqrt3\}$：$\mathcal K^2=0$，$L=0$。
  - 取 $\beta=\beta_0$：$\mathcal K^2=1/3$，$L=1/6$；奇数、偶数指标各自的 limsup 的平方都等于 $1/3$。期望值来自 R8-U4(a) 和 R8 报告的 A2 项；后者未经审计，只作对照。
- **F1 有限 $n$ 的核对（类别 4；不能推出 limsup）**
  - 对每个 $0\le k\le199$，精确核对 $q_{2k+1}-(\theta^{k+1}-\bar\theta^{k+1})/(2\sqrt3)=0$。这个等式不含 β；乘以 β 后，就得到所有实数 β 在这些 $k$ 处的逐项误差公式。
  - 对每个 $0\le k\le199$，精确核对 $q_{2k}=q_{2k+1}-q_{2k-1}$（$q_{-1}=0$）。
  - **非挠点样本**：$\beta\in\{\sqrt2,\sqrt5,\sqrt[3]2,\sqrt2+\sqrt3\}$，再加上它们的相反数，以及每个数加上 $\beta_0$ 的结果。skeptic 须用一句话证明每个样本都不在 $\mathbb Q(\sqrt3)$ 中。**有理数和有限小数都是挠点，不能充当非挠点。**
  - 用严格区间算术，对每个非挠点和每个 $0\le k\le100$ 核对**留有余量**的不等式 $\bigl|\lVert q_{2k+1}\beta\rVert-\lVert\xi\theta^k\rVert\bigr|<|\beta|\,\bar\theta^{k+1}/\sqrt3$。右边是逐项误差的 2 倍。**不要**用误差本身作上界：$\lVert\cdot\rVert$ 分段线性，斜率为 $\pm1$，此时两边常常恰好相等，区间无法判定。
    - 误差随 $k$ 指数衰减，精度必须随 $k$ 提高，直到区间能够判定。达到预先登记的精度上限仍不能判定时，记为 INCONCLUSIVE。区间跨过整数或半整数时，也必须给出 $\lVert\cdot\rVert$ 的严格包络。
    - 不单独用区间核对 $\lVert q_{2k}\beta\rVert\le\lVert q_{2k+1}\beta\rVert+\lVert q_{2k-1}\beta\rVert$：它由上面的精确恒等式和三角不等式直接得到，而且常常取等号。
  - 有限段上的最大值只能作描述，**不得**用来估计或判定 limsup。
- **F2 挠点处的精确 limsup（类别 4；只覆盖列出的挠点）**
  - **样本**：$\beta=(u+v\sqrt3)/N$，$1\le N\le72$，$0\le u,v<N$。$N=1$ 和约分后落在 $\Lambda$ 中的格点都保留，用来检查 0 的情形。另外对 $\beta_0$、$-\beta_0$ 各加上 $i+j\sqrt3$（$-3\le i,j\le3$），直接检查两个陪集的代表元。
  - **K 侧**：用 $(n\bmod2,\,q_{n-1},q_n,p_{n-1},p_n\bmod N)$ 的周期和极限权，精确计算 $\mathcal K^2$，并**分别**给出奇数、偶数指标的 limsup。这个方法与 R8-U3 有关，而 U3 还没有通过 L2，所以脚本说明中要独立推导周期性和极限权；F2 的结果不算证明。
  - **L 侧**：**不得**调用 K 侧代码或 $q_n$。令 $t_k:=\operatorname{Tr}(\xi\theta^k)\in\mathbb Q$，也就是它与共轭之和。由 skeptic 推导 $t_k$ 的公分母和模 1 周期，并在脚本中用断言检查。因为共轭项趋于 0，所以 $L(\xi)$ 等于一个周期内 $\lVert t_k\rVert$ 的最大值；skeptic 须写出这一步的理由。
  - **判定量**（都用有理数精确比较）：$\mathcal K^2=12L^2$；奇数指标 limsup 的平方等于 $12L^2$；偶数指标 limsup 的平方不超过 $12L^2$。
- **F3 集合对应（精确；类别 4）**
  - 把 $\Xi_0$、$\Xi_1^{\pm1}$、$\Lambda$、$\pm\beta_0+\Lambda$ 的成员判断都化为 $1,\sqrt3$ 的系数是否为整数，直接按定义编写。ξ 侧和 β 侧的判断函数要分开写，不能让一侧调用另一侧。
  - **正向**：$\beta=(u+v\sqrt3)/N$，$1\le N\le24$，$-2N\le u,v\le2N$；由 β 算出 $\xi=\theta\beta/(2\sqrt3)$，逐个核对 (d) 和 (e)，并分别检查 $\sigma=1,-1$。**反向**：在同样的范围内取 ξ，由 $\beta=2\sqrt3\,\xi/\theta$ 算回 β，再核对一遍，同时核对两个映射互逆。
  - **边界样本**：$\pm\beta_0$、$2\beta_0$、$3\beta_0$、$\beta_0/2$、$\beta_0+\frac12$、$\beta_0+\frac{\sqrt3}2$、$\frac12$、$\frac{\sqrt3}2$、$\frac{1+\sqrt3}2$，各加 $-1,0,1,\sqrt3$。按定义判断它们属于哪个集合，不预设结果。
  - 对所有样本核对 (f)：任何样本都不能同时属于两个集合。每个集合都至少要有一个正样本，否则判 INVALID。
- **负对照（须在运行前登记；实际报出的检查必须与下表一致，否则判 INVALID，脚本和推导都要查）**

  | 编号 | 故意引入的错误 | 必须报出 | 不应报出，或不能用来判断 |
  |---|---|---|---|
  | C1 | 把 ξ 的因子错写为 $\theta/\sqrt3$（是正确值的 2 倍） | F2 在 $\beta_0$ 处；F3 在 $\beta=1/2$ 处 | — |
  | C2 | 去掉 θ，用 $\xi'=\beta/(2\sqrt3)$，仍让 $n=2k+1$ 对应指数 $k$（指数错开一位） | F1 的逐项公式在 $k=0$ 处；F3 的**逐陪集**检查在 $\beta_0$ 处 | F2 的 limsup 等式、(d) 和**并集**形式的 (e) 都**不应**报出，原因见 §R9.2；若报出，说明脚本或推导有误 |
  | C3 | 用 $q_{2k}$ 代替 $q_{2k+1}$，仍与指数 $k$ 对应 | F1 的逐项公式在 $k=1$ 处（$q_2\ne q_3$） | $k=0$ 处因为 $q_0=q_1$，不会报出，不能用它作唯一样本 |
  | C4 | 把公式中的 $2\sqrt3$ 改成 $\sqrt3$（平方后由 12 变为 3） | F2 在 $\beta_0$ 处，以及其他 $L\ne0$ 的样本 | $L=0$ 的格点不会报出，说明只用格点不能检验系数 |
  | C5 | 交换奇数和偶数指标的极限权 | g0 的权核对；F2 在 $\beta_0$ 处 | — |
  | C6 | 把 (b) 的系数 $2\sqrt3$ 改成 $\frac{19}{10}\sqrt3$ | F2 的偶数指标检查在 $\beta_0$ 处 | — |
  | C7 | 把 $\Xi_1^\sigma$ 的代表元 $\sigma(1+\sqrt3)/12$ 错写成 $\sigma(1+\sqrt3)/6$ | F3 在 $\beta_0$ 处 | — |
- **判定**
  - **INVALID**：g0 失败，或任何一个负对照与登记表不符。修正后用新的文件名重跑，原来的失败输出保留。
  - **REFUTED**：F1、F2、F3 中出现不符时，先用第三个按定义编写的短脚本重算；若不符来自 F2，还要复查周期和迹的推导。确认 V1 不成立后，才判 `REFUTED`，交总控记入 DEAD_ENDS，并回到 Step 1。不得自行改动 V1 的陈述后继续。
  - **PASS**：g0、F1 的精确检查、F2 和 F3 全部为 0 处不符，负对照全部符合登记表；F1 的区间检查没有违反，INCONCLUSIVE 的样本逐个列出，而且不算在 PASS 的范围内。若某个非挠点的全部检查都是 INCONCLUSIVE，就不能说这个样本通过。PASS 后，V1 升为 `L1_TESTED`（类别 4）。
- **运行环境**：只在本机运行，不用 Colab。本次检查了本机的 `python3`：版本 3.13.5，有 mpmath 1.4.1，没有 python-flint 和 sympy。不要安装软件包：精确计算只用标准库；区间计算可用标准库整数平方根、立方根构造有理区间，也可用 `mpmath.iv`，但要说明怎样保证包络严格。先用小范围试跑并记录实测用时，再跑完整范围。**目前没有实测数据，不预估耗时。** 若要缩小范围，先报告总控，并把未完成的部分标为“未完成”。脚本和输出都留在 `experiments/R9-V1/`，输出末尾要有完成标记。脚本须独立编写，不得复制 R8 报告附录 A；只能在完成后拿两者的结果作对照。
- **没做到什么、最可能在哪里失败**
  - 即使 PASS，也没有证明任意实数 β 处的 limsup 等式；这需要 prover 写出证明，再由全新隔离的 skeptic 审计。
  - 这些测试**完全不检验** H_AK。V2 最可能的问题是 P2（ξ 的范围）和 P5、P6（$X_1$ 的含义以及等号出处）。
  - V1 最可能出错的是偶数指标的系数、σ 和错一位的下标；只比较 limsup，查不出 C2 这类错误。
  - V1、V2 都不给出一切无理数的下界，不解决 U5 的文献归属，也不涉及 $e+\pi$。B21、B23 **没有清除**，Stewart 1981 仍是缺口。

### 历史记录：R8-U5 主攻（2026-11-29 起；2026-11-29 R9 Step 1 移交 R9-V1，R8-U5 保留 `L3_FORMALIZED`）

- 原瓶颈：**R8-U5**（一致下界猜想：对**每个**无理数 α 和**每个** $\beta\in\mathbb R\setminus(\mathbb Z\alpha+\mathbb Z)$，$\limsup_n\lVert q_n\beta\rVert/(q_n|q_n\alpha-p_n|)\ge1/\sqrt3$；方向：旁支 S；状态 `L3_FORMALIZED`；2026-11-29 R8 Step 1 strategist 从 R7-T1 移交，R7-T1 保留 `L3_FORMALIZED`）。陈述是无条件的，不依赖 Akiyama–Kaneko 换算（U8）。以下为原选择理由与原证伪测试，仅作记录，原文未改。

**选择理由（Hardest-Case First）**
1. **范围最大，最容易被证伪。** U5 对 α 没有限制，部分商有界或无界都包括在内。只要一个周期–挠点对满足 $\mathcal K<1/\sqrt3$，就能用整数证书否定它；词长、字母和 $N$ 都有很大的搜索空间。U5 把下界定在 U4 的候选上界上，中间没有余量。
2. **两种结果都有用。** 若 U5 与 U4(a) 都成立，则 $\kappa_*=1/\sqrt3$。若 U5 被证伪，反例证书本身就是 $\kappa_*$ 的更小严格上界；此时若没有 $\mathcal K<1/2$ 的证书，就考虑 U6。
3. **为什么不选 1/3（U1）。** U1 只改引理 0 步 0.2 的一个常数，风险很低。由 B25，单指标论证最多得到 1/3，所以 U1 既不能检验 U5，也不能说明 $\kappa_*$ 是多少。U1 可以列为**前置引理**：它与 U0 共用论证，成本低，即使 U5 失败也能独立审计。但 U5 的证明**只需要 U0(a)**，不需要 U1；若 U5 成立，U1(ii) 就成为推论。
4. **为什么不选剩余的 R7 节点。** 见 R8.1：$\nu_{\inf}$ 没有候选值，T2 不能用有限计算判定，T3、T5、T6 风险低，T4 以工程量为主，T7 不涉及一切无理数。
5. **先验判断。** 启发步 1–2 看来可行，步 3（$a\ge3$）没有把握。因此只能说 U5 **可能成立，但不确定**，不给概率。

**证伪测试（交给 skeptic，在 `experiments/R8-U5/` 中实现；strategist 没有做任何数值计算）**

证伪测试分三部分：P1 是**有限**搜索，P2 给出**严格上界**，P3 给出**严格下界**。三部分的结论必须分开报告，不得互相替代。

- **P0 校准（g0；任一项失败即判 INVALID，且脚本和推导都要查）**
  - 对 U3 的公式，用两个互相独立的脚本实现，逐一计算下列各组的 $\max\Delta d_N(s)^2/(N^2C_j^2)$（即 $\mathcal K^2$，用 `Fraction`），再与预期值精确比较：
    - $([0;\overline1],\,N=3,\,(1,0))$，预期 $5/9$（U9）；
    - $([0;\overline2],\,N=4,\,(1,1))$，预期 $1/2$（U9）；
    - $([1;\overline{1,2}],\,N=6,\,(3,-1))$，预期 $1/3$（U4(a)）。
  - 对 $b=3..8$，把 $\beta=1/\sqrt{b^2+4}$ 写成 $(u+v_0\alpha_b)/N$（由 skeptic 推导），用 U3 精确核对 $\mathcal K^2=b^2/(b^2+4)$。这只核对该点的取值，不使用 U8(c)。附录 A 的十进制数只作对照。
  - 在 P1 的每个样本上核对 U0(b)：对每个非零缺陷 $m_n$，用精确代数比较核对 $\mathcal K\ge|m_n|/S$，其中 $S$ 取该处 $S_n$ 的周期极限。若发现 $\mathcal K<1/3$，先判脚本或 U0/U1 有误，不直接报反例。
  - **另写一个直接核对脚本**：对以上各组，用整数递推得到 $q_n,p_n$，用 Arb 或等价的向外舍入区间算术计算一段很长的 $n$ 上的 $R_n$。这只是对公式的有限核对，**不能**用来推出 limsup；极限只能由 U3 给出。
- **P1 有限搜索（只能找反例）**
  - **要算的量**：对每个周期词 $P=(b_0,\dots,b_{p-1})$、每个 $N$ 和每个非零轨道，精确计算 $\mathcal K^2$，并检查是否对每个状态都有 $3\Delta d_N(s)^2<N^2C_j^2$。
  - **两套算法**：
    - A（挠点枚举）：对每个 $N$，枚举 $(\mathbb Z/N)^2\setminus\{0\}$ 中的状态轨道。
    - B（缺陷枚举）：取周期 $L=kp$，由 $m_n$ 的周期序列精确解出周期 $y_n$，并核对 $|y_n|\le1/2$，以保证 $m_n$ 与 U3 中的缺陷一致；$|y_n|=1/2$ 时要枚举两种取整。若要求 $\mathcal K<2/3$，由 U0(b) 可知最终 $|m_n|<2$，所以只需枚举 $m_n\in\{-1,0,1\}$；skeptic 应先核对这一步。
    - 两者搜索的范围不同，因此只在重叠部分比较：对满足 $|\det(M_0^k-I)|\le2\cdot10^6$ 的 $(P,k)$，A 必须**完整枚举** $M_0^k$ 在 $(\mathbb R/\mathbb Z)^2$ 上的非零不动点（即 $(M_0^k-I)z\in\mathbb Z^2$ 的解），B 必须完整枚举 $L=kp$ 的缺陷序列；两边列出的、满足 $\mathcal K<2/3$ 的轨道集合必须完全相同，否则判 INVALID。$\det(M_0^k-I)=0$ 的组单独列出，不能跳过。
  - **参数范围**：
    - R-A：字母 $\le6$、$p\le6$；字母 $\le12$、$p\le4$；字母 $\le40$、$p\le2$。
    - R-B：字母属于 $\{1,2\}$、$p\le12$；字母 $\le4$、$p\le8$。
    - R-C（针对启发步 3）：$(a,1,c,1)$、$(a,1,1,1)$、$(a,1,c,1,1)$、$(a,1,2,1)$、$(a,b)$ 及其反转，其中 $3\le a\le200$，$b,c\le12$；另外取 $(a,U)$，其中 $U$ 是字母 $\le4$、长度 $\le5$ 的词，$a\in\{3,\dots,12,20,50,100,1000\}$。
    - R-D（对抗搜索）：$p\le40$，字母 1–1000（对数均匀取样），起点包括 $\overline{1,2}$ 的扰动、R7 最优词的周期化和随机词；至少 50 次重启，每次至少 $10^5$ 次**实际评估**（缓存命中不计），种子写入脚本。
    - R-A 至 R-C 中，每个 $P$ 都在算法 A 中取 $2\le N\le60$；并在算法 B 中取所有满足 $kp\le16$ 的 $k\ge1$。算法 B 可以剪枝，但剪枝条件必须用精确算术，并写明理由。R-D 优化时可用浮点预筛，但报告的值必须精确重算。
    - 只能用**循环移位**去重。反转对称性须先在 R-A 上全量核对，之后才可使用。
  - **判定**：若某个证书满足 $3\Delta d_N(s)^2<N^2C_j^2$（对每个状态），先用第三个短脚本按 U3 的定义重算。U3 尚未审计时，标为 `REFUTED-PENDING(U3)`；U3 通过审计后，才能正式判 U5 **REFUTED**。同时报告最小 $\mathcal K^2$，以及是否低于 $1/4$（对应 U6）。等于 $1/\sqrt3$ 不算反例。
  - **没有找到证书**只说明在上述范围内没有反例，属于类别 4，**不能**推出 $\kappa_*\ge1/\sqrt3$。
- **P2 严格上界**
  - U4(a)：用 U3 的整数等式核对 $\mathcal K^2=1/3$；不得用小数近似代替等号。
  - U3 通过审计后，每个 P1 证书都给出**严格**上界 $\kappa_*\le\mathcal K$。输出 $(a_0..a_h;P;N;u,v_0)$、完整的状态周期、$\Delta$ 和各 $C_j$，以便独立复核。U3 通过之前，这些只能称为候选上界。
- **P3 严格下界（可选；不是判 U5 为 `L1_TESTED` 的必要条件）**
  - **要算的量**：给定有理数 $\tau_0$ 和窗口半径 $h\in\{1,2,3,4\}$，判断局部系统是否不可行。变量为 $y_{n-h},\dots,y_{n+h}$ 和整数缺陷 $m_i$（$|i-n|\le h-1$，且 $m_n\ne0$，由对称性取 $m_n\ge1$）。约束为递推和 $|y_i|\le\tau_0\theta_i$。窗口右端和左端的连分数尾部在闭区间 $[0,1]$ 内任取。由 $\theta_i<1$、$a_{i+1}\theta_i<1$ 和 $\tau_0<2/3$，得 $|m_i|\le1$。
  - **阈值**：$\tau_0\in\{1/2,\,11/20,\,57/100,\,577/1000\}$。每个值都要先用整数核对 $3\,\mathrm{num}^2<\mathrm{den}^2$。$\tau_0$ 越接近 $1/\sqrt3$，划分越细、计算越慢，这些阈值也不能代替 $1/\sqrt3$。
  - **字母无界时的处理**：
    - $a_{n+1}=a<A_0$ 逐个处理；$a\ge A_0$ 用 $\omega=1/a\in[0,1/A_0]$ 统一处理，变量换成 $t=ay_n$，并给出各 $\theta_i$ 的有理表达式。$A_0$ 由 skeptic 选定并写明。
    - 其他位置的字母也不能截断。大于 $B_0$ 的字母用尾部闭区间（例如 $x\in[0,1/B_0]$）表示，去掉该字母之后的约束；去掉约束只会扩大可行集，因此不影响不可行性证明的正确性。
  - **如何得到严格区间界**：用有理数端点划分参数盒。在每个盒子上，用精确有理数区间算术（或 Arb 向外舍入）求 $\theta_i$ 的**上界** $\bar\theta_i$，并把约束放宽为 $|y_i|\le\tau_0\bar\theta_i$。字母和缺陷固定后，这是一个线性系统；每个不可行的盒子都要有**有理数 Farkas 证书**，由另一个只用整数运算的脚本检查。还要用程序检查所有盒子、字母和缺陷情形是否**完整覆盖**。浮点 LP 只能用来猜 Farkas 系数，不能作为证据。
  - **能够得出的结论**：若 U0(a) 和“局部窗口归约”（由 prover 写出并审计）都成立，且某个 $\tau_0$ 的完整证书通过核查，则对一切无理 α 有 $c^*(\alpha)\ge\tau_0$，即 $\kappa_*\ge\tau_0$，这是计算机辅助的**严格**下界。理由是：若 $\mathcal K_\alpha(\beta)<\tau_0$，则对充分大的 $n$ 都有 $|y_n|\le\tau_0\theta_n$。有限个窗口通过，并不等于对一切无理数成立，除非覆盖检查也通过。
  - **不能得出的结论**：
    - 某个窗口**可行**，只说明这个 $h$ 不够；它不是 U5 的反例，因为这个局部解不一定能延拓为真实的 $(\alpha,\beta)$。
    - 若 U4(a) 成立，则 $\tau_0\ge1/\sqrt3$ 时系统必然可行，所以不能要求证书在这里通过。
    - 对每个固定的 $\tau_0<1/\sqrt3$ 都有证书，合起来才能推出 $\kappa_*\ge1/\sqrt3$；有限个 $\tau_0$ 做不到。临界情形（预期在 $a=2$、$x=v=\sqrt3-1$ 附近）仍需**符号证明**。
  - **可证伪的预期（不作判定）**：strategist 猜测 $h=3$ 时，对上述每个 $\tau_0$ 都不可行。若 $h=3$ 可行，就要报告可行的 $(a,x,v,m)$ 区域，它可能就是启发步 3 的漏洞，也可用作 R-D 的新起点。
- **算力与耗时**：R-A 至 R-D 和 P3 的大部分计算可以放到 Colab 上运行。**目前没有实测数据，因此不估计小时数。** 先在**实际使用的 Colab 机器**上按（字母上限、$p$、$N$、$kp$、$h$）分层做固定种子的试跑；记录每层的评估次数、总用时、进程数和脚本哈希，再按每层总任务数推算总耗时，写入 `.out`。不得使用本机速度。过去已有教训：R7 的搜索按本机速度估计约 11.5 小时，按 Colab 实测推算约 30.9 小时（见 `experiments/R7-T1/COLAB_RUN.md`）。若推算超过 6 小时，先报告总控，再按 R-D、R-C、R-B 的顺序缩减；未完成的层标为“未完成”，不得并入 PASS 的范围。运行时输出要保存在会话结束后仍可取得的位置。
- **PASS 条件**：g0 通过；A、B 在重叠部分一致；P1 在已完成的范围内没有证书；U4(a) 的整数检查通过。此时 U5 升为 `L1_TESTED`（类别 4），并列出未完成的层。若 U4(a) 失败，先停止，检查 U3 和 U4，再决定是否继续使用 $1/\sqrt3$ 作阈值。
- **没做到什么、最可能在哪里失败**：
  - P1 不能证明 U5，也不能排除更长的周期、更大的 $N$ 或非周期的 $(\alpha,\beta)$。
  - 最可能失败的地方是启发步 3：缺陷处 $a\ge3$、左右两侧不对称，或者相邻位置同时出现缺陷。
  - $a=2$ 且一侧邻字母 $\ge2$ 时余量可能很小，需要精确比较。
  - 即使得到 $\kappa_*=1/\sqrt3$，也**不能**确定 $\nu_{\inf}$，**不能**给出每个 α 的 $c^*$，**不涉及** π 或 $e+\pi$。新颖性仍受 B21、B23 限制。

### 历史记录：R7-T1 主攻（2026-11-28 起；2026-11-29 R8 Step 1 移交 R8-U5，R7-T1 保留 `L3_FORMALIZED`）

- 原瓶颈：**R7-T1**（间隙猜想：对一切有限词 $W$，$\nu(W)\ge2/3$；方向：旁支 S；状态 `L3_FORMALIZED`；2026-11-28 R7 Step 1 strategist 从 R6-S2 移交）。以下为原选择理由与原证伪测试，仅作记录，原文未改。

**选择理由（Hardest-Case First）**
1. **最可能被证伪。**
   - 已记录的最小值随词长增加而持续下降：$12/17$（5 字母）、$26/37$（9 字母）、$891/1270$（16 字母），均抄自输出文件。
   - 已做的随机与局部搜索只覆盖字母 $\le12$、词长 $\le16$（T1b、T1c 脚本）；字母更大的只有 T1b 中几个特殊族（字母至 40）。大字母区域基本没有测过。
   - B24 指出，R6-S7 的单指标论证在局部是紧的，没有任何结构性理由排除接近 1/2 的值。
   - 因此 $2/3$ 这一阈值可能被更长或含大字母的词击穿。
2. **两种结局都改变路线。** 若 PASS 并被证出，块 Hurwitz 类（T4 成立时还包括多块词类）上一致有 $c^*\ge2/3$，严格改进论文推论 $c^*\ge1/2$。若 REFUTED，就转向伴随问题“$\nu_{\inf}=1/2$？”，并以击穿词族为线索构造逼近 1/2 的族。
3. **其余节点风险更低或依赖它。** T3 是代数恒等式；T5 已有 17 个值吻合；T6 是有限证书；T4 是 L3 机制的推广，风险中等但以工程量为主；T7 是 Toy，与 T1 共用一次实验。
4. **先验判断：不确定，大约对半。** 阈值不是由数据拟合得出，证伪它不算损失。

**证伪测试（交给 skeptic，在 `experiments/R7-T1/` 中实现；strategist 未做任何数值计算）**
- **要算的量**：对每个被测词 $W$（$K\ge2$），精确计算 $m^*(W)$ 与 $\nu(W)=\min(1,m^*(W))$，并输出见证 $r$。只允许整数或 `fractions.Fraction` 精确算术。浮点只能在 R-D 中用于预筛，任何报告值都必须精确重算。
- **两套独立实现**：
  - A：对 $r\in\mathbb Z/K$ 暴力枚举，用于 $K\le2\cdot10^6$ 的词。
  - B：剪枝或区间算法，适用于任意 $K$。例如利用 $v(r)<\tau$ 必须满足的“单指标约束”$\lVert c_ir/K\rVert<\tau/\lambda_i$，从约束最紧的指标开始枚举候选 $r$。
  - 在全部 $K\le2\cdot10^6$ 的被测词上，A 与 B 必须逐一相等，否则判 INVALID。
- **校准门槛 (g0)**（任一不满足即判 INVALID）：
  - 复现 R7.4 T6 表中的全部已记录值；
  - 复现 T1b 输出中 $(w,1,w)$ 与 $(w,1,1,1,w)$ 两族的全部值；
  - 复现 $\nu=1$ 对 $\varnothing,(1),(1,1),(2),(1,1,1),(2,3)$。
- **范围**（R-A 与 R-D 计算量大，**建议在 Colab 上运行**，多核并行。参考：R6 的 T1c 搜索规模远小于 R-D，单机已耗时 660.4 s，见其输出文件）：
  - **R-A（穷举）**：三组。(i) 字母 $\le6$、长度 $\le7$ 的全部词；(ii) 字母 $\le12$、长度 $\le5$ 的全部词；(iii) 字母 $\le40$、长度 $\le3$ 的全部词。R-A **不得**用反转对称性约简；反转对称性 T3(c) 恰恰要在 R-A 上全量核对。
  - **R-B（大字母，同时检验 T7）**：两组。(i) $(U,M,V)$，其中 $U,V$ 取遍字母 $\le5$、长度 $\le3$ 的全部词（含空词），$M\in\{6,10,20,50,100,10^3,10^4\}$；(ii) $(U,M,V,M',X)$，其中 $U,V,X$ 取遍字母 $\le3$、长度 $\le2$ 的全部词（含空词），$M,M'\in\{10,100,10^3\}$。
  - **R-C（重复）**：$U^n$，$2\le n\le6$。$U$ 取 R-A 中 $\nu$ 最小的 50 个词，再加 T6 表中的 3 个已记录最优词。
  - **R-D（对抗搜索）**：模拟退火或局部搜索，词长 $\le40$，字母范围 1–1000（对数均匀取样）。
    - 移动：改一个字母；插入或删除一个字母；拼接 R-A 前 100 名中的一个子词；反转一段。
    - 起点：T6 表中的最优词，以及随机词。
    - 规模：至少 50 次重启，每次至少 $10^5$ 次评估；种子写入脚本。
- **判定**：
  - **REFUTED（T1）**：找到 $K\ge2$ 的 $W$ 与 $r\ne0$，使得用一个独立的短脚本按 §S.1 的定义直接精确计算出 $v(r)<2/3$。一个证书就够。之后 T1 记入 DEAD_ENDS，伴随问题“$\nu_{\inf}=1/2$？”成为瓶颈候选，交 strategist。
  - **T3 判定**：对 R-A 中的每个 $(W,i)$ 精确核对 T3(a)，对 R-A 中的每个 $W$ 核对 $\nu(W)=\nu(W^{\rm rev})$。任一处不符即判 T3 REFUTED。
  - **T7 信号**：对 R-B(i) 的每个 $(U,V)$，记 $\Delta_M:=\lvert\nu((U,M,V))-\min(\nu(U),\nu(V))\rvert$。若 $\Delta_{10^4}>0.01$ 且 $\Delta_{10^4}\ge\Delta_{10^3}/2$，就把 T7 标为“被击穿候选”，交 strategist。这只是信号，不是证明。
  - **只报告、不判定**：
    - 低于已记录水平的词，即 $\nu(W)<891/1270$ 的全部词；
    - 按词长 $\ell$ 与 $K$ 分档的最小 $\nu$（T2 的趋势信号）；
    - R-B 中大字母是否压低 $\nu$。
  - **PASS**：(g0) 满足，A/B 一致，且没有 $\nu<2/3$ 的证书。此时 R7-T1 升为 `L1_TESTED`（类别 4）。随后 prover 按 PASS(B24) 写证明，要求至少耦合两个指标。
- **它没做到什么**：即便 PASS，也只是有限范围的证据，不能排除更长或字母更大的词；$\nu_{\inf}$ 的精确值与 T2 都不会被判定；新颖性受 B23 阻挡；不涉及 π 或 $e+\pi$。

### 历史记录：R6-S2 主攻（2026-11-27 起；2026-11-28 R7 Step 1 移交 R7-T1，R6-S2 保留 `L3_FORMALIZED`）

- 原瓶颈：**R6-S2**（块 Hurwitz 数的 KL 尖锐常数公式 $c^*(\alpha)=\nu(W)$；方向：旁支 S；状态 `L3_FORMALIZED`（2026-11-27，CI 46110437346）；2026-11-27 R6 旁支 Step 1 strategist 从 R6-N4 移交）。以下为原选择理由与原证伪测试，仅作记录。
  - 2026-11-27 strategist 重构：第 1 版证明稿修补预算用尽（4 次 MINOR_FIX，证明链内无缺口）。瓶颈标记**不移动**，审计对象改为第 2 版（承重链版），陈述按 D-2 精确化，预算与止损见 §“R6-S2 路线重构”D-4。

**选择理由（Hardest-Case First）**
1. S2 是旁支主线的核心，同时承担 S1（局部化）与一个有限极小极大问题两部分风险。它一旦被证伪，S3、S4、S5 全部失去依据。
2. S2 **确实可能被证伪**，而且有三个独立的证伪口：(i) 若某个 $W$ 算出 $\nu(W)<1/4$，就与 KL 1991 Thm 1 冲突，说明局部化有错；(ii) 若 $\nu((1,1))\ne1$，就与 2E 的自报结果冲突；(iii) 若端到端数值中出现 $\mathcal K$ 低于 $\nu(W)$ 的 β，局部图就漏掉了约束。另外，strategist 手算提示，“$c^*\equiv1$”这一自然外推（来自 $e$ 与 $W=\varnothing$）可能对 $W=(5,1,5)$ 不成立（S3）。这正是最脆弱的地方。
3. 价值：若 S2 通过并被证出，它统一了 Paper 2（$W=\varnothing$）与 2E（$W=(1,1)$），给出 KL 常数依赖块结构的显式公式，并且可以在 Lean 中作为抽象数字序列定理形式化（不需要超越性输入）；具体 $W$ 的 $\nu(W)$ 可以用 `decide` 在有限数据上核验。若改用 `native_decide`，会引入额外的 `Lean.ofReduceBool` 依赖，需要在公理层级中单列。
4. 先验判断：S1 的局部化（预期类别 5）大概率成立。S2 的公式整体**风险中等**，最可能的失误是 $\nu$ 的定义漏掉了块间耦合约束。S3 的方向**不确定**。

**证伪测试（交给 skeptic，在 `experiments/R6-S2/` 中实现；strategist 未做任何数值计算）**
- **T1（精确有限计算，检验 $\nu$ 本身与校准）**
  - 范围 R1：$0\le\ell\le5$、各项取自 $\{1,\dots,5\}$ 的全部块词 $W$。范围 R2：$\ell\le10$、各项取自 $\{1,2\}$ 的全部块词。另加显式列表 $E=\{\varnothing,(1),(1,1),(2),(1,1,1),(2,3),(5,1,5)\}$。
  - 要算的量：对每个 $W$，按 S.1 的定义计算 $\nu(W)$。必须用精确有理算术（整数交叉相乘或 `fractions.Fraction`），并输出达到 $\nu(W)$ 的见证闭路。另外单独输出零跳部分 $\nu_0(W):=\min_{r\ne0}\max_{j\ge0}v(\sigma^jr)$。
  - 校准门槛 (g1)：$\nu(\varnothing)=\nu((1))=\nu((1,1))=1$，必须精确相等。若不成立，先审脚本（判 INVALID）；若脚本经审核无误，判 **REFUTED**，并把 2E 标为需要复审。
  - KL 门槛 (g2)：所有计算到的 $W$ 都要满足 $\nu(W)\ge1/4$（精确比较）。若有任何 $\nu(W)<1/4$，判 **REFUTED**。
- **T2（端到端：零跳闭路，独立于局部图模型）**
  - 对象：$W\in E\cup\{T1\text{ 在 }R1\cup R2\text{ 上的 argmin}\}$。构造 $\alpha_W:=[0;A_1,W,A_2,W,\dots]$，取 $A_k=10k$，$k\le45$。
  - 对全部 $(a,b)\in\{0,\dots,K-1\}^2\setminus\{(0,0)\}$，令 $\beta_{a,b}:=(a+b\alpha_W)/K$，计算 $R_n(a,b):=\lVert q_n\beta_{a,b}\rVert/\theta_n$，$n$ 取遍第 31–40 块（含大指标）。其中 $\lVert q_n\beta\rVert$ 用 $aq_n+bp_n$ 模 $K$ 的精确余数，再加 $b(q_n\alpha-p_n)/K$ 的修正。
  - “有限型”对：在第 31–40 块的所有大指标处都有 $aq_{n_k}+bp_{n_k}\equiv0\pmod K$。
  - 判定：令 $m_2(W):=\min$ 取遍有限型对的 $\max_nR_n(a,b)$。若 $\lvert m_2(W)-\nu_0(W)\rvert>0.02$，判 **REFUTED**。
- **T3（对抗搜索，独立于标签模型）**
  - 对同一组 $W$，用全序列缺陷递推 $n_{n+1}=a_{n+1}n_n+n_{n-1}+m_n$ 生成 β，取 $\beta:=n_N/q_N$，$N$ 为第 45 块末。缺陷 $m_n\in\{-2,\dots,2\}$，只允许出现在第 31–38 块。生成方式有两种：(i) 随机稀疏，密度取 0.02 和 0.1，各 5000 个样本；(ii) 局部搜索（爬山法），目标是最小化第 30–40 块上的 $\max_nR_n$，每个 $W$ 跑 200 次重启。
  - 判定：若某个缺陷不全为零的样本满足 $\max_nR_n<\nu(W)-0.02$，判 **REFUTED**。
- **精度**：工作精度取 $2\log_{10}q_{N+1}+100$ 位；再在 1.5 倍精度下全部重算，所有报告值必须一致到 $10^{-10}$，否则判 **INVALID**。
- **判 PASS**：(g1)(g2) 成立，T2、T3 都没有触发 REFUTED。此时 S2 升为 `L1_TESTED`，只是类别 4 证据。同时报告：$\nu$ 的完整表；全部 $\nu(W)<1$ 的 $W$（回答 S3 在有限范围内的情况）；范围内 $\nu$ 的最小值与 argmin（S4 的数据，不能判定下确界）。随后 prover 的任务是 S1 与 S2 的严格证明。
- **它没做到什么**：即便 PASS，也只是有限范围的证据，不是证明；不涉及 π 或 $e+\pi$；只覆盖单个块词（多词周期的扩展 S2′ 未覆盖，例如 $e^{2/m}$）；有界型 α 不在范围内；新颖性只做了本地负搜索，Komatsu 一系文献未读（B21）。

### 历史记录：R6-N4 主攻（R6 Step 1–2；2026-11-27 R6 旁支 Step 1 移交 R6-S2，N4 保留 `L1_TESTED`）

- 原瓶颈：**R6-N4**（$e$ 尺度通用性检验；方向：Toy T1 ／方向 I 证据；状态 `L1_TESTED`（Step 2））。以下为原选择理由与原证伪测试，仅作记录。

**选择理由（诚实说明）**
1. **本轮没有找到能绕过 B1 的路线。** 所有通向 ROOT 的节点（N6、N-I0）都被 B1/B16 挡住，而且无法用数值证伪。方向 R 的节点已被 Paper 1 的有限排除做到饱和（D17）。按 strategist.md 的字面标准（“最可能被证伪”），本轮**没有**既能推进 ROOT、又有实际证伪风险的节点。
2. 因此退而采用“失败代价最高”的原则：本轮的核心战略结论是 B17，即 B8 族路线被 B1 支配，π 在 $e$ 尺度上不带可利用的结构。R6-N4 是唯一一个一旦失败就会推翻这一结论的可检验节点。若 π 的统计显著偏离对照，就意味着 π 在 $e$ 尺度上有结构，D7/D9 以及方向 R 的启发式都必须重估。
3. **先验判断：预期通过**（不是因为它最可能被证伪才选它）。通过后只得到类别 4 证据，不推进 ROOT。
4. PASS(B13/B14/B16) 见路线 A；它不绕过 B1。

**证伪测试（交给 skeptic，在 `experiments/R6-N4/` 中实现；strategist 未做任何数值计算）**
- **对象**：π；LW 对照 $e^{\sqrt2}$、$\cos1$；代数对照 $\sqrt2$；阳性对照 $x_r=r-e$，$r\in\{6,\ 11/2,\ 17/3\}$（分母 $B_r=1,2,3$）；参考集 $\mathcal R$：400 个伪随机实数，在 $(3,4)$ 上均匀，用固定种子生成，种子写入脚本。
- **参数**：$J=2000$，$W=(1000,2000]$；$S1$、$S4$ 取 $B\in\{1,\dots,30\}$；$S2$ 只取满足 $2B^2<1000$ 的 $B$，具体列表由脚本输出；$N=4000$，$W'=(2000,4000]$。
- **要算的量**：对每个对象和每个 $B$，计算 $S1_B$、$S2_B$、$S3$、$S4_B$（定义见 R6-N4），以及 R6-N1 给出的参考上界 $\sum_{j\in W}4B^2/j$（由脚本计算）。
- **精度**：工作精度由脚本取 $\log_{10}(30\,Q_{J+1})$ 与 $\log_{10}((N+1)!)$ 中的较大者，再加 200 位保护位；然后在 1.5 倍精度下全部重算，所有整数统计量必须逐项一致，否则判 **INVALID**。
- **有效性门槛**（任一不满足即判 **INVALID**，此时不得判 REFUTED，应修脚本）：
  - (v1) 每个阳性对照 $x_r$ 都显示签名 (iii)；并且在 $B=B_r$ 及其不超过 30 的倍数上显示签名 (i)，在其中满足 $2B^2<1000$ 的 $B$ 上还显示签名 (ii)；
  - (v2) 先定义**留一出界计数**：对任一对象 $y$，$O(y)$ 是全部统计量（$S1_B,S2_B,S4_B$ 对所有适用的 $B$，再加 $S3$）中，$y$ 的取值严格落在 $\mathcal R\setminus\{y\}$ 的经验区间 $[\min,\max]$ 之外的个数。要求 $O(e^{\sqrt2})$、$O(\cos1)$、$O(\sqrt2)$ 都不超过 $\max_{y\in\mathcal R}O(y)$。这一门槛由参考集自身校准，阈值不预设数值。
- **判 REFUTED**（R6-N4 被击穿，回 Step 1，并把“π 在 $e$ 尺度上有结构”的线索交总控）：
  - (r1) 硬签名，任一出现即可：(i) 存在 $B\le30$，使 $E_j(B;\pi)<1/4$ 对 $W$ 中全部 $j$ 成立；(ii) 存在满足 $2B^2<1000$ 的 $B$，使 $H_j(B;\pi)=0$ 对 $W$ 中全部 $j$ 成立；(iii) $\Phi_n(\pi)=1$ 对 $W'$ 中全部 $n$ 成立。若出现 (r1)，必须先与 Paper 1 prop:farey-gap、prop:denominator-bounds 交叉核对；如有矛盾，优先怀疑脚本。
  - (r2) 软签名：$O(\pi)>\max_{y\in\mathcal R}O(y)$；或者 $S3(\pi)$ 严格落在 $\mathcal R$ 的经验 $[\min,\max]$ 之外，同时 $S3(\pi)$ 不小于该区间上端。后一条只针对“数字 1 过多”的方向，因为只有这个方向指向 $e+\pi\in\mathbb Q$。
- **判 PASS**：(v1)、(v2) 满足，且 (r1)、(r2) 都不出现。此时升级为 `L1_TESTED`，属类别 4。随后 prover 的任务是：给出 R6-N1、R6-N2 的严格证明，并把 N4 的硬签名部分写成区间算术证书。
- **它没做到什么**：即便通过，也只是有限范围的证据，对 $B>30$、$j>2000$ 都没有约束，也不推进 ROOT 或 N6。分母排除的强度远低于 Paper 1 已有的 $10^{500018}$，因此不得表述为新的有限排除成果。

## R6 Step 2 结果（skeptic，2026-11-27；证据：experiments/R6-N4/）

- **VERDICT: MINOR_FIX**。按原规格执行，结论为 INVALID，而且与 π 无关。最小修正后，(v1)(v2*) 均满足，(r1)(r2) 均未出现，判 PASS。节点**只升到 `L1_TESTED`**（类别 4）。
- **规格修正**（以下为现行规格）：
  1. **精度**：改为 $\max(\log_{10}(30Q_{J+1}),\log_{10}((N+1)!),2\log_{10}(JQ_J))+200$，实际为 14082 位；1.5 倍精度复核用 21123 位。原规格的 12877 位不足以把连分数可靠展开到 $JQ_J$。
  2. **(v2\*)**：把 $\sqrt2$ 从 (v2) 中移出，改作“有界部分商”对照。原因：当 $B\le14$ 时，$S2_B(\sqrt2)=0$ 是定理，因为 $q_{k+1}/q_k<2.5\le j/(2B^2)$，所以 (v2) 原本必然不满足。备选 (v2\*\*) 用 $2^{1/3}$ 代替 $\sqrt2$，同样 PASS，但 $2^{1/3}$ 的“通用性”只是猜想，因此以 v2\* 为准。
  3. **(r1)(ii) 的解释**：签名 (ii) 不专属于分母 $B$，只说明连分数是 Hurwitz 型或 $e$ 型，**不能**作为 $B(e+\pi)\in\mathbb Z$ 的证据。只有签名 (i) 专属于 $B$。
  4. **表述限定**：“不可区分”只对所选统计量成立。$S3$ 有盲区：$\cos1$ 在 $W'$ 上的阶乘数字全部属于 $\{0,n\}$，结构极强，但 $S3(\cos1)=0$ 仍落在参考区间内。
  5. **R6-N1 的适用范围**：参考上界 $\sum_{j\in W}4B^2/j$ 只在 $B\le18$ 时有意义；当 $B\ge19$ 时它超过 1000，失去约束力。
  6. **前提余量**：thm:adaptive-strip 的前提 $|Q_je-P_j|<1/(2jQ_j)$ 在 $W$ 上已逐项核过，但余量极小，$\max\log_{10}(2jQ_j|\delta_j|)=-0.0001$。之后任何引用都必须有对一切 $j$ 成立的严格证明。
- **π 的结果**：$O(\pi)=1$，唯一出界项为 $S2_9=163$，参考集最大值为 158；参考集 $\max O=6$；$S3(\pi)=2\in[0,4]$。$e^{\sqrt2}$、$\cos1$ 的 $O$ 都是 0。全部 83 个统计量在两种精度下逐项一致。
- **信息量（skeptic 评估）**：对方向 R、方向 I 都几乎为零。唯一产出是 B17 的经验校准：就所选统计量而言，π 在 $e$ 尺度上与随机数和 LW 对照无异。

## R6 旁支 Step 2 结果（skeptic，2026-11-27；证据：experiments/R6-S2/）

- **VERDICT: MINOR_FIX**。在有限范围内没有找到反例，与 KL 1991 Thm 1（转述见 THM-0005 note）、Paper 2、2E 都不冲突。R6-S2 升为 **`L1_TESTED`**（类别 4）。
- **规格修正**：
  - (M1) T3 的判据应为“$\beta\ne0$”，即 $N_N\ne0$，用精确整数判定。“缺陷不全为零”的写法会因为恒等式 $G_j=a_{j+2}G_{j+1}+G_{j+2}$ 产生假 REFUTED。
  - (M2) 新增 T2′：任意标签闭路的端到端实现，覆盖 $\nu<\nu_0$ 的跳跃闭路。T2 原本只检验零跳轨道。
  - (M3) T2 只在 $\sigma$ 轨道长度不超过窗口块数时有效。
  - (M4) 提示：g1 在 $K\le2$ 时几乎是空检验。
- **定义审查**：
  - $\nu$ 良定义，下确界可取到；
  - 取整平局 $d=K/2$ 不影响结果；
  - 块间耦合只有 $t_k\equiv(r_k-\sigma r_{k-1})/K\pmod1$；
  - 例外集合 $\beta\notin\mathbb Z\alpha+\mathbb Z$ 与 KL 的设定一致；
  - “可达”依赖 S1(d)。
- **数值（类别 4）**：
  - 在 5890 个词上精确计算 $\nu(W)$。其中 791 个（$K\le60$）用独立暴力算法交叉验证，0 处不符。
  - $\nu(5,1,5)=5/6$，**由代码确认**；有 5733/5890 个词满足 $\nu<1$。
  - 范围内最小值是 $12/17$，在 $W=(5,1,1,1,5)$ 处取得；扩展搜索的最小值约 $0.7016$。
  - $(w,1,w)$ 族给出 $\nu=w/(w+1)$（$w\ge3$）。
  - T2、T2′、T3 的端到端结果与 $\nu$ 吻合，偏差不超过 0.008，且随 $A$ 增大而缩小。
- **结构性发现（待 strategist 纳入 DAG）**：记 $m^*:=\min_{r\ne0}v(r)$。若 $m^*\ge1/2$，则 $\nu(W)=\min(1,m^*)$。范围内全部词都满足 $m^*\ge1/2$。若能**证明** $m^*\ge1/2$，则组合层面 $\inf_W\nu\ge1/2$；在 S2 成立的前提下，块 Hurwitz 类上一致有 $c^*\ge1/2>1/4$。

## R6 旁支 Step 4 记录（进行中）

- **R6-S7（$m^*\ge1/2$，由 prover 主动提出，尚未由 strategist 正式入图）**：proofs/R6-S7-mstar.md。
  - 隔离 skeptic 的结论是 **MINOR_FIX**：逐步论证成立；对 10950 个词做精确检验，0 处失败；对抗搜索得到的最小值为 $m^*=26/37\approx0.7027$。
  - 漏洞共 4 条：(L) 与分裂恒等式引用了未审的 R6-S2.md；$K=1$ 的情形未自证；闭路读法引用 (C3)；$\theta_n$ 的约定未写明。
  - 第 1/3 轮修补进行中。证据：experiments/R6-S2/audit_S7_check.py。
- **R6-S2**：隔离 skeptic 审计进行中（因会话中断而续跑）。
  - （后续，2026-11-27 strategist 补记）第 1 版证明稿共经 4 次隔离审计（首审与 3 次复审），结论都是 MINOR_FIX，3 轮修补预算已用尽。历次审计的漏洞与修补原文保留在账本 `logs/ledger/ledger-R6.jsonl`（R6-S2 各行）、`experiments/R6-S2/audit_S2_*`、`reaudit_S2_*`、`reaudit2_S2_*`、`reaudit3_S2_*` 以及证明稿的修补记录中。处理决定见下节。

## R6-S2 路线重构（strategist，2026-11-27；修补预算用尽后的 Step 1 重构）

### 诊断（定位依据：账本 R6-S2 各行与 proofs/R6-S2.md 的节结构；strategist 未审数学）

- 4 位隔离审计员都没有在证明链 §0–§7 中报出**缺口**（MAJOR_GAP）或反例（REFUTED）。证明链中出现过的真实问题只有两类，都已修正并经下一轮复审核过：一是陈述层面的定义（规范标签，已由 strategist 写入陈述）；二是退化情形 $\beta\in\mathbb Z$ 下的局部严格不等号（第 2 轮复审 m1/m2，在 §5.4、§5.5，第 3 轮修补改为 $\le$）。
- 其余发现集中在**不承重的附注**上：第 1 轮修补为回应“一致性”意见在 §8 新增了 $\tau_{\max}$ 界，第 2 轮复审判它为假（反例 $W=(1,9,9)$）；第 3 轮复审的 n1（§8“有限偏移”第 2 小条：把只在模 1 下成立的关系写成实数等式，反例 $W=(1,1)$、$\beta=\alpha/2$）与 n2（§8“取整平局”第 2 小条：“$y_{n_k}$ 远离 $\pm1/2$”在 $k\ge k_1$ 处无依据）也都在 §8。
- 机制：每轮修补都在附注中追加解释性文字，而附注不在证明链上、却在审计范围内，于是成为下一轮审计的主要发现来源。继续原地修补无法收敛，因为修补本身在生产新的待审陈述。
- 证明链内仅剩的一条是 n3（§5.6 中 $r_0$ 是否属于给定数据）。它问的是 S1(d) 的量词范围，属于陈述层面，应由 strategist 在陈述中定死，不应由 prover 在正文里解释。

### 决策：方案 (a) 范围重构，附带两处陈述精确化；不拆分节点

**D-1 审计对象重定义。** R6-S2 的待审对象改为“第 2 版证明稿（承重链版）”，仍放在 `proofs/R6-S2.md`。它只保留：§0 陈述（按本图现行版本重新逐字抄录）与 §0.4 的处理说明、§1 依赖、§2–§7 证明链、[GAP] 清单、“本证明没有做到什么”。下列内容**原文照搬**移入新文件 `proofs/R6-S2-remarks.md`，不改一字：
  - §8 全节（含 n1、n2 所在小条与 (E1)–(E4₀) 一致性讨论）；
  - §9 全节（R1 校准手算、R2、R3）；
  - §5.5 末尾的“附注（不属于对陈述的证明……）”及其子条；
  - §7.3 中指向 proofs/R6-S7-mstar.md 的子条（“另一条独立的纯组合路线……本证明**不依赖**它”；其中“同为待审稿”的说法已过时，R6-S7 现为 `L3_FORMALIZED`，照搬时不改，由文件头说明）；
  - 文末“修补记录（第 1 轮）”“（第 2 轮）”“（第 3 轮）”三节。
  - `proofs/R6-S2-remarks.md` 的文件头必须写明：“**不入审计，不得引用**。本文件内容未经审计，其中已知含有被审计判为错误或无依据的陈述：§8‘有限偏移’第 2 小条（第 3 轮复审 n1，作为实数等式为假，反例 $W=(1,1)$、$\beta=\alpha/2$）；§8‘取整平局’第 2 小条中‘$y_{n_k}$ 也远离 $\pm1/2$’（n2，无依据）；第 1 轮修补记录 M4 中以 $8K\tau_{\max}$ 写的界（第 2 轮复审 m1，为假，已在第 2 轮修补记录中更正）。这些内容只作历史保留，不作更正。”
- **D-2 陈述精确化（strategist，本次已写入 §S.1 与 §S.2）。** 两处都只是把唯一合理的读法写进陈述，没有放宽：
  - **n3**：S1(d) 改为“对任意序列 $(r_k)_{k\ge0}$（$r_0$ 属于给定数据，只用于约束 $\tau_1$）和任意有界实数序列 $(\tau_k)_{k\ge1}$……”。理由：原文中 $\tau_1$ 的约束 $(r_1-\sigma r_0)/K+\mathbb Z$ 必须用到 $r_0$，所以 $r_0$ 只能是给定数据（§7.2 步 8 也正是这样取 $r_0:=r^0$）。结论“最终”与“$t_k-\tau_k\to0$”是渐近的，与单个 $r_0$、$\tau_1$ 无关，因此各种读法内容等价。陈述只更明确，没有更弱。
  - **I3**：§S.1 的块 Hurwitz 数条目改为“大指标按位置定义：$n_k:=N+(k-1)(\ell+1)$”，并写明 $N\ge0$、$a_0\in\mathbb Z$、$a_1,\dots,a_N\in\mathbb Z_{\ge1}$（正则连分数本来就有的要求）。理由：原文“由 $a_{n_k+1}=A_k$ 定义”在 $A_k$ 与其他部分商数值相等时不唯一；按位置理解是 α 的展示式本身规定的读法，也是证明稿 §2.1 一直使用的约定（I3）。这样做后，I3 不再是待裁决的解释性约定。R6-S7 的陈述只涉及 $K,c_i,c_i',\sigma,v$，不涉及 α 与 $n_k$，不受影响。
  - **I2**（“闭路”指闭途径还是简单圈）**不改陈述**：证明链内的引理 C3 证明两种读法给出同一个 $\nu(W)$，这一点在审计范围内，由 skeptic 裁决。
- **D-3 不得新增数学。** prover 的第 2 版只允许下列机械改动，**任何**其他改动都不允许：
  1. 删除 D-1 所列的块（它们原文移入 remarks 文件）；
  2. 证明链中凡指向被移出内容的指针（已定位：§0.1 prover 注中的“见 §1 与 §9 R2”、§0.3 中的“见本文 §9 备注 R1 的手算核对”、§1 中提到 §9 R1 / R3 的三处、§5.6“给定数据”下“§8 用到的两种代替写法见那里”、“本证明没有做到什么”中的“它们只在 R1 中作为校准对照提及”），只能删除指针或改写为“见 `proofs/R6-S2-remarks.md`（不入审计）”，不得补写被指内容；
  3. §0.1–§0.3 按本图现行版本重新逐字抄录（反映 D-2 的两处改动）；§0.4 把 I3 改为“已写入陈述”（与 I1 的处理方式相同），I2 保持原样；[GAP] 清单的说明段与“本证明没有做到什么”中“I2、I3 待裁决”的提法同步改为只提 I2；
  4. §5.6“给定数据”一行后加一句：“$r_0$ 属于 S1(d) 陈述中的给定数据（见 §0.2）。”——这是 n3 的全部回应；
  5. 文件头的角色说明改为“第 2 版（范围重构，2026-11-27），修补历史见 `proofs/R6-S2-remarks.md`”。
  - prover 必须附一张**移出清单**：每个被移出块的原起止行号与 remarks 文件中的位置；并附一个比对脚本（放 `experiments/R6-S2/scope_v2_diff_check.py`），机械核对：(i) remarks 文件正文（去掉文件头）等于被移出块按原顺序的拼接；(ii) 第 2 版与第 1 版的差异只落在上面 1–5 项。脚本不涉及数学。
  - 若 prover 在操作中认为某个被移出块实际承重（证明链某一步离开它就不成立），必须停下，返回 `SCOPE-OBJECTION: <哪一步依赖哪一块>`，不得自行补写。strategist 的定位结论是：证明链对被移出内容只有上面第 2 项所列的“见……”式引用，没有一处把它们当作推理步骤。这一定位仅基于交叉引用检索，未审数学，因此由审计员最终判定。

### 为什么这是重构而不是第 4 轮修补

1. **改的是审计对象，不是证明内容。** 第 1–3 轮修补都是针对审计意见改写或补写数学文字；本次不对任何一条审计意见作数学修补。n1、n2 不被“修好”，而是连同错误标注原样隔离；n3 在陈述层面由 strategist 解决。证明链 §2–§7 的数学文字一字不改（D-3 第 4 项只是对陈述的指引）。
2. **改的是产生错误的流程。** 新增门禁 D-5（见下）禁止在待审文件中新增附注，切断“修补→新附注→新发现”的循环。原地再修第 4 轮做不到这一点。
3. **审计对象的陈述也变了**（D-2），必须由一个从未见过第 1 版的全新审计员按新陈述整篇审计。这与“把第 1 版的漏洞再补一次”性质不同。

### 为什么不选方案 (b) 拆分节点

- 发现从来不是分布在“下界”或“上界”某一边：n1、n2 在 §8，与方向无关。拆分不消除根源，两个子节点会各自继承附注问题。
- 两个方向共享 §2–§6 的全部引理（引理 A、B、0、S1、C）。拆分后要么重复审计这些引理，要么另立第三个节点，审计开销至少翻倍。
- 上界与可达依赖 S1(d)（§5.6），而 $T_{\max}$、$\tau_{\max}$ 的附注恰好集中在 §5.6 与 §8 的交界处，拆分只会把问题原样带进 R6-S2b。
- **保留为预案**：若第 2 版审计报出只落在一侧（例如只在 §7.2 或 §5.6）的证明链内问题，而另一侧干净，再考虑拆出干净的一侧单独升级。

### D-4 新的审计预算与止损

- 第 2 版审计按协议 Step 4 重新计数：修补最多 **3 轮**（不计入第 1 版已用的 3 轮）。
- **一次性**：本次范围重构对 R6-S2 只能用一次。第 2 版若再次用完预算仍未 `PASSED_L2`，或任一审计给出 REFUTED / MAJOR_GAP 且 3 轮内修不好，就判定路线 C 在 S2 处**受阻**，计入人工检查点 2，不得再以“范围调整”续命。
- 审计员只拿到陈述与第 2 版正文（协议 Step 4：只附目标命题与证明文本），**不提供** `proofs/R6-S2-remarks.md`，也不提供第 1 版的审计记录。审计员若认为证明链缺了被移出的某块才能成立，这属于正常的证明链内发现（MAJOR_GAP 或 MINOR_FIX），照常处理。

### D-5 第 2 版修补门禁（新增，长期有效）

- 修补只能逐条回应审计清单中的条目，改动必须落在被点名的位置。
- 待审文件中**禁止新增**附注、备注、“一致性”讨论、修补记录或任何“不属于证明”的文字。确有必要的解释写入 `proofs/R6-S2-remarks.md`（同样不入审计）。修补记录也写在那里。
- 每轮修补后，总控用 `git diff --word-diff` 核对改动只落在被点名的位置，再派发全新审计员。

### 是否计入人工检查点 2：**不计入**（确认总控的初步看法）

- 检查点 2 的条件是主攻路线“在瓶颈节点撞上**本质障碍**”。本质障碍指数学层面的阻断（即 BARRIERS.md 意义下的障碍），表现为 REFUTED、反例，或修不好的 MAJOR_GAP。R6-S2 的情况都不是：4 次审计没有 REFUTED，没有 MAJOR_GAP；证明链 §0–§7 在最终复审中没有缺口；有限检验与端到端数值（Step 2，类别 4）全部通过。耗尽预算的原因是附注层面的流程问题。
- 因此本次**不向 BARRIERS.md 追加障碍**（这不是数学障碍）。流程失败另记为 DEAD_ENDS D19（流程记录，不是数学失败）。
- 计数现状：R6 中被判定“在瓶颈撞上本质障碍”的主攻路线为 0 条（路线 A 的 R6-N4 是通过 `L1_TESTED` 后按计划移交，不是受阻）。按 D-4，即便第 2 版最终受阻，也只计 1 条，尚不触发检查点 2。

### 它没做到什么

- 没有给出任何新的数学，也没有对证明链做任何审计判断：“§0–§7 无缺口”只是转述 4 次审计的结论，第 2 版是否通过仍由全新审计员决定。
- 被移出的附注里的错误（n1、n2）**没有被更正**，只是被隔离并标注。若今后需要这些附注中的内容（例如一致性界 (E1)–(E4₀)，或格元素平移对 $y_n$ 的影响），必须另立节点、另行证明与审计。
- 移出后，第 2 版不再包含 $\nu(\varnothing)=\nu((1))=\nu((1,1))=1$ 的手算校准（原 §9 R1）。这一校准不属于 S2 的待证命题，数值上已由 Step 2 的 T1 精确计算确认（类别 4）。
- 不影响 R6-S7（`L3_FORMALIZED`）：它的陈述与形式化不涉及 α、$n_k$ 或 S1(d)。

## R6-S2 v2 审计结果（2026-11-27；证据：experiments/R6-S2/v2audit_S2_*）

- **VERDICT: PASSED_L2**。审计由全新隔离的 skeptic 执行，只读现行陈述和 v2 正文。
  - §0 与陈述逐字一致；43 处严格不等号逐一判定。
  - 精确整数检验 520 组，S1(c) 精确检验 3000 组，ν 与 C3 检验 507 个词，端到端检验 14 个情形，均 0 失败。
  - I2 被接受，不构成对陈述的修改。
- 编辑性建议（不阻断，按 D-5 不在待审文件中新增附注，留待成文时处理）：
  - 在 §6 补写校准值 ν(∅)=ν((1))=ν((1,1))=1 的证明（已用精确计算核实）；
  - 第 247 行补充 k=1 时为空和的说明；
  - D3 中 n=0 用到 D(m,−1)，需点明；
  - 外部标签指针（D-1..D-5 等）不承载数学内容。
- **推论**：R6-S2（L2）与 R6-S7（L3）合并得到 **块 Hurwitz 类上 c\*(α)≥1/2**。合并后的结论只达到 L2，因为 R6-S2 尚未形式化。
- **人工检查点 3**：核心瓶颈首次通过 L2_AUDITED，循环暂停，等待用户决定下一阶段。

## R7 Step 2 结果（skeptic，2026-11-28；证据：experiments/R7-T1/）

- **VERDICT: MINOR_FIX**。在已测范围内没有找到 $v(r)<2/3$ 的证书。R7-T1 升为 `L1_TESTED`。这是**类别 4** 的有限计算，不证明 T1，也没有确定 $\nu_{\inf}$。B23（新颖性）未清。
- **目前最小值**：$W=(1,1,1,1,4,1,1,1,3,1,1,1,3,1,1,1,4,1,1,1,1)$，$K=346081$，$r=9175$，$m^*=255/367\approx0.69482$，比 $2/3$ 高 $31/1101$。总控另写代码对全部剩余类复算，结果一致。此前的最小值 $891/1270$ 已过时。
- **范围**：规格内的 R-A 至 R-D 已完成。凡 $K\le2\cdot10^6$ 的被测词都用两套算法核对，0 处不一致。R-E、R-F、旧 R-D 及其 ext 在规格之外，只作补充证据。
- **规格更正**（以下更正优先于 R7.3、R7.4 中的原文）：
  1. T7 只是 $M\to\infty$ 的极限陈述。对有限的 $M$，“加入大字母不能把 $\nu$ 压到组成部分以下”**不成立**：取 $U=(5,1,1,1,5)$，有 $\nu(U)=12/17$，而 $\nu(U,6,U)\approx0.703636$，更小。
  2. “T7 成立则 $\nu_{\inf}$ 可在有界字母表上逼近”**推不出来**，因为 T7 没有一致性。此说法作废。
  3. 后续搜索应包括 R-E 的长度范围和 R-F 的分隔块词族。$255/367$ 来自规格外的 R-F，规格内的 R-D 没有找到它。
  4. R-D 的“评估”指实际计算 $m^*$ 的次数，不含缓存命中。旧 R-D 及其 ext 中的 “100000 distinct” 是存储上限，**不得引用**。
  5. “报告全部低于 $891/1270$ 的词”改为报告计数和最小的若干个。
  6. $K\ge2$ 时 $m^*\le v(1)\le1$，所以 $\nu=m^*$；$\min(1,\cdot)$ 只在 $K=1$ 时起作用。
- **趋势**：字母 $\le6$ 的穷举最小值在长度 3–9 依次为 $3/4,3/4,12/17,64/91,26/37,26/37,153/220$。更长的词只有上界，不能由此判断极限，也不能判断 T2。
- **T3、T5、T7**：T3 在 673011 个词上 0 处失败（其中 (b) 只核对了系数递推）。T5 在 $w=3..1000$ 上全部吻合。T7 在所测范围内没有击穿标记。以上都不是证明。
- **可选的规格外搜索**：`R7_T1_colab_bigsearch.py`，共 250 次重启，每次 200000 次计算，在 Colab 上运行。

## R7 Step 4 结果（2026-11-28；证据：proofs/R7-T1.md、experiments/R7-T1/audit_T1_*）

- **VERDICT: PASSED_L2**（全新隔离 skeptic，首审，没有阻断性漏洞）。R7-T1 升为 `L2_AUDITED`，触发**人工检查点 3**。
- **已证的陈述**：$K(W)\ge2$ 且 $r\not\equiv0\pmod K$ 时，$v(r)>2/3$。由 R6-S7 推论 2，对每个有限词 $W$ 有 $\nu(W)>2/3$。再由 R6-S2，单块词的块 Hurwitz 数满足 $c^*(\alpha)=\nu(W)>2/3$。
- **不能推出的结论**：严格号是逐词的，取下确界只得到 $\nu_{\inf}\ge2/3$。没有证明 $\nu_{\inf}>2/3$，没有证明 $2/3$ 尖锐，也没有证明 R7-T2。
- **依赖**：R6-S7 步 0–2 与推论 2（L3）；R6-S2（L3）只用于关于 $c^*$ 的推论。没有外部定理，没有有限穷举。证明不用 R7-T3，所以边 `R7-T3 --> R7-T1` 改为虚线。
- **独立证书**：skeptic 另给出一组符号恒等式，与证明稿路线不同，可供形式化使用（见 `audit_T1_feas.out`）。
- **局部方法的限度**：只看局部松弛约束，$a\to0$、$\beta\to1$ 时临界值就是 $2/3$；在测试过的几个大于 $2/3$ 的 $t$ 上都有可行点。所以要证明更大的一致下界，需要更多的词结构信息。**这不说明 $\nu_{\inf}=2/3$**。
- **数据覆盖**：审计所用的 $t<1$ 真实实例都落在最紧的情形，$(2/3,0.695]$ 内没有实例。其他情形由对任意 $t$ 成立的线性版本和符号恒等式检验。
- **不阻断的建议**：(O1) 证明中的局部量 $\alpha$ 与块 Hurwitz 数 $\alpha$ 重名，形式化或成文时改名；(O2) prover 脚本报告的词数和剩余类数未经审计员核对，证明不依赖这些数字。
- **已知最小值更新（类别 4，prover 计算）**：一个 41 字母的词给出 $v(r)=149729481594/215600073119\approx0.694478$，$K=571221679158823$，$r=2844860150286$。$v(r)$ 按定义精确算出；“它就是该词的 $m^*$”只有算法 B 一处依据。这个值取代 $255/367$。
- **Colab 搜索：未完成（2/250）**。两次已完成的重启都没有低于 $2/3$ 的值。按实测速度，全程约需 30.9 小时。证明通过审计后，总控主动停止了搜索，它**不得**作为完整搜索引用。
- **新颖性**：没有做文献检索，B23 未清。类别未定，不得写“新”，也不得写“负搜索未见”。本结果与 $e+\pi$ 无关。

## R7-T1 形式化与文献核查第一轮（2026-11-29；证据：formal/R7_T1.log、research/r7_prior_work_20261129.md）

- **R7-T1 升为 `L3_FORMALIZED`**：CI 运行 46243212499（head 866f9d6），PR #12 已合并。步 5–8 在 Lean 中改用审计证书，与证明稿的路线不同，所以这几步的书面论证没有逐行形式化，仍以 L2 审计为据。
- **单块词推论**：$c^*(\alpha)>2/3$，Lean `R7T1.cstar_gt`，同一次 CI 运行。严格号对每个数分别成立，不能带到下确界。
- **文献（第一轮，负搜索）**：没有找到 R6-S7、R7-T1 的先例，**不等于不存在先例**。B23、B21 **未清**：有限连续子方向检索较弱；MathSciNet、zbMATH、KL 1991 原文等未取得。检索报告建议写“1 的候选，仅负搜索”，类别仍待定。
- **必须讨论的已有结果**：Akiyama–Kaneko（arXiv:1911.06170）。经**未审计**的换算，得 $c^*([0;\overline b])=b/\sqrt{b^2+4}$（$b\ge3$）。该类与块 Hurwitz 类不相交。定理内容来自 WebFetch 转述，引用前须对照原文。因此**不得**写“首次得到尖锐 KL 常数”。artifacts/R6-S2/paper_draft.tex 尚未讨论此文，投稿前必须补上。
- **未审线索（尚无节点，不得引用）**：引理 0 的论证似乎给出一切无理数的 $c^*(\alpha)\ge1/3$。审计前不得使用此结论，也不得把“$1/4\to2/3$”写成对最佳已知下界的改进，或把 $1/4$ 写成最好的一般下界。下一步由 strategist 立节点，并按协议先证伪、再证明、再审计。

## R8 Step 2 结果（skeptic，2026-11-29；证据：experiments/R8-U5/）

- **VERDICT: MINOR_FIX**。没有找到 R8-U5 的反例。R8-U5 升为 `L1_TESTED`（**类别 4**，不是证明）；R8-U3 也升为 `L1_TESTED`。
- **U3 与 U4(a)**：都通过了 skeptic 的独立推导和精确核验，但两者都**没有**经过正式证明和单独审计。U4 的状态仍为 `L0_CONJECTURE`：只核验了 (a)，而 $c^*(\sqrt3)=1/\sqrt3$ 还需要 U5 的下界。总控另写代码，用 $\mathbb Q(\sqrt3)$ 精确运算核对了 $2\le n\le300$ 时 $|R_n-1/\sqrt3|\le1/q_n$，0 处违反。这是有限核对，不能代替极限证明。
- **P1 搜索**：R-A/B/C 共 48992 个词（按循环移位去重）。算法 A 对 $2\le N\le60$ 跑完；算法 B 对 140221 个 $(P,k)$ 跑完。两者都没有 $\mathcal K^2<1/3$ 的轨道，在重叠部分中 $\mathcal K<2/3$ 的 96 个点完全一致。
- **R-D 较弱**：它在排除 (1,2) 的幂时没有找回穷举得到的约 $0.612999$，只作补充证据。
- **等号与次小值**：R-A/B/C 中取到 $1/\sqrt3$ 的本原词只有 (1,2)；R-D 最优状态中也只有 (1,2) 及其重复。尾部为 (1,2) 的 α 都与 $\sqrt3$ 在 $GL_2(\mathbb Z)$ 意义下等价。R-A/B/C 中的次小值是 $\mathcal K^2=3120/8303$，词为 (1,2,1,2,1,3)。这些都不排除搜索范围外的其他情形，也不能说明唯一性或存在间隙。
- **规格更正**（优先于原规格）：
  - (F1) 必须精确核对 U0(b) 的样本是：算法 A 在 $N\le60$ 的全部轨道、算法 B 保留的轨道，以及 R-D 每次重启的最优状态。其他 R-D 评估只做浮点预筛，不得说成“每个 P1 样本都精确核对过”。
  - (F2) R-D 的“评估”指对一个（词、缺陷序列、周期符号）做一次完整计算，不是对一个词的全部 β 求最小。重抽字母用对数均匀分布，另有 ±1 变异；偏向小字母的版本单独列为附加测试。
  - (F3) R7 的 41 字母词在 $p\le40$ 的限制下截去末尾一个字母。另加的较短低值词单独列出。
- **P3（可选，已做，但未审计）**：最大阈值为 $577/1000$，比 $1/\sqrt3\approx0.57735$ 略小。机器证书通过了 skeptic 自己写的检查器，4 项损坏测试都被拒绝。但 U0(a)、窗口归约和覆盖论证**都未经审计**，所以 $\kappa_*\ge577/1000$ 和 U6 目前都**不得引用**。即使审计全部通过，也推不出 U5：临界点需要符号证明。没有按固定的 $h=1..4$ 检验，所以“$h=3$ 不可行”仍未检验。
- **没有覆盖**：非周期的 α 或 β；R-A/B/C 之外的词（R-D 只抽样）；$N>60$ 时只覆盖算法 B 能找到的部分。搜索得到的最小值只是 $c^*(\alpha)$ 的上界。
- **新颖性**：本轮没有做检索，B21、B23 未清。与 $e+\pi$ 无关。

## R8 Step 4 结果（2026-11-29；证据：proofs/R8-U5.md、proofs/R8-U4a.md、experiments/R8-U5/audit_U5_*、experiments/R8-U4/audit_U4a_*）

- **R8-U5：PASSED_L2**（首审，没有必须修改的问题），升为 `L2_AUDITED`，触发**人工检查点 3**。对每个无理数 α 和每个 $\beta\notin\mathbb Z\alpha+\mathbb Z$，有 $\mathcal K_\alpha(\beta)\ge1/\sqrt3$。证明不用上游节点、外部定理、计算或有限穷举。
- **R8-U4(a)：PASSED_L2**。取 $\beta_0=(3-\sqrt3)/6$，有 $\mathcal K_{\sqrt3}(\beta_0)=1/\sqrt3$。证明不依赖 U3 或 U5。
- **两者合并**（直接推论，没有另派审计员）：$\kappa_*=\inf_\alpha c^*(\alpha)=1/\sqrt3$；$c^*(\sqrt3)=1/\sqrt3$，由 $\beta_0$ 取到；$\kappa_*$ 在 $\alpha=\sqrt3$ 处取到。因此 $1/\sqrt3$ 是对一切无理数都成立的最佳常数，引理 0 给出的 $1/4$ 不是最佳常数。合并结论只达到 L2。
- **隔离情况（如实记录）**：U5 的审计员在自己推导之前，看到了同一条目中的 strategist 启发，其中有步 6 的思路和 $S_n+S'_n$ 的公式。原因是总控把审计员指向了含有启发的整个条目。因此没有余量的步 6 **不算完全盲审**。审计员还在标题和 git 记录中看到了 Step 2 的截断摘要，没有把它当作依据。之后它用启发中没有的恒等式 $3-S_n(S_n+S'_n)/2=3(x-v)^2/(2+s)^2$ 和精确分支定界做了验证。总控另写代码，用证明稿给出的公式核对了这个恒等式。这只核对了代数，**不能代替盲审**。若需要严格盲审，应另派全新的 skeptic，只给去掉启发的陈述和证明稿；也可以用 Lean 形式化做机器检查。
- **实验说明**：不是每一项检查都有负对照，缺少的项目见审计员的最终报告。窗口脚本第 2 次虽然显示 `ALL PASS`，但扰动样本全部无效，这次的扰动结果**不得引用**；最终版已修正，并加了防止空检验的守卫。失败或无效的 4 份输出已保留，第 3 次窗口输出没有单独存档。
- **步 7 的另一条验证**：$1/t^*=(1+\rho)/(1-p)+(1+\rho')/(1-q)-1$，所以 $t^*\ge3/5$。它不用 7.4–7.6，但仍用到 7.1–7.3。
- **没有证明**：等号情形的唯一性，以及 $1/\sqrt3$ 之上是否有间隙；其他 α 的 $c^*(\alpha)$；$\nu_{\inf}$。P3 证书和 U3 仍未审计，U5 不依赖它们。U0、U1、U6、U10 的状态不变，要不要调整由 strategist 处理。
- **与 R7 的关系**：R7-T1 只适用于单块词的块 Hurwitz 类，仍然成立。D21 仍然有效。
- **论文**：artifacts/R6-S2/paper_draft.tex 在 Scope 一节把“$1/4$ 对一切无理数是否最佳”列为开放问题。上述 L2 结果给出否定回答，但论文未改。改稿前应先做文献核查，并决定是否先形式化。
- **新颖性**：本轮没有检索，B21、B23 未清。类别只写“候选（需文献核查）”，不得写“新”“首次”。与 $e+\pi$ 的无理性无关。

## R8 形式化与文献核查（2026-11-29；证据：formal/R8.log、research/r8_prior_work_20261129.md）

- **R8-U4、R8-U5 升为 `L3_FORMALIZED`**：CI 运行 46258792789（head 0fc25fb），全量构建 9405 jobs，siege 门禁通过。总控在日志中逐条核对了 47 条 R8 结果，公理都恰为 [propext, Classical.choice, Quot.sound]。PR #14 已合并。$\kappa_*=c^*(\sqrt3)=1/\sqrt3$ 及能取到，也已形式化。
- **重要先例：Akiyama–Kaneko（arXiv:1911.06170）推论 4.2，取 $b=4$、$\theta=2+\sqrt3$。** 按报告 §2.2 的换算（**未审计**），它给出 $c^*(\sqrt3)=1/\sqrt3$、$\beta_0$ 取等，并给出 √3 处的取等陪集和次小值，比 R8-U4 更强。第一轮检索（research/r7_prior_work_20261129.md）漏掉了这一推论。
  - 所以 $c^*(\sqrt3)=1/\sqrt3$ 和取等点**不得**写成新结果；建议类别为 5。
  - 上界 $\kappa_*\le1/\sqrt3$ 也可由 AK 推出。AK **没有**推出对一切无理数的下界，所以不能写成“AK 证明了 $\kappa_*=1/\sqrt3$”。
  - AK 的内容来自 WebFetch 转述，正式引用前须由人对照原文。
- **一致下界（R8-U5）**：没有找到先例。这**只是负搜索**，不等于不存在先例。建议类别为“1 的候选”，最终类别未定。若把“$1/\sqrt3$ 是最佳一致常数”作为候选新内容，依据只有 U5。
- **首要文献缺口：Stewart 1981 定理 3。** 目前只有 KL Remark 3 的内部转述（logs/evidence/Q-R3-01_stewart.md）。若转述准确，有界型时似乎可推出 $c^*\ge1/2$（推导**未审计**）。这个常数小于 $1/\sqrt3$，但原文没有核到，不能排除原文另有更强的结论。**因此不得写“此前最好的下界是 1/4”。** KL 1991 原文、MathSciNet 和 zbMATH 在本轮也没有核到。B21、B23 **未清**。
- **待审计**：$\theta=2+\sqrt3$ 的换算，以及报告中的推广（$b\ge4$ 时 $c^*([1;\overline{1,b-2}])$ 的公式）。审计前都**不得引用**。没有解决 AK 列出的开放问题，$b=1,2$ 的下界也没有核验。
- **论文待改（尚未改）**：(1) R6-S2 稿要讨论 AK（常数部分商类，以及审计后的 √3 换算）；(2) 删去“1/4 是否为最佳一致常数”这个开放问题，并准确说明 R7、R8 的结果；(3) 上述限制要同步写入摘要、引言、先例和局限各节。投稿前还要人工核对 Stewart、KL 和 AK 原文。
- 与 $e+\pi$ 的无理性无关。

## 总控更正（2026-11-29，针对“R8 形式化与文献核查”一节；原文保留）

该节写道，AK 推论 4.2 给出“√3 处的取等陪集和次小值”。这一说法**过头**，以本条为准。以下内容都只来自转述，换算也未审计：
- 推论 4.2 在转述中只给出两个**下界**。要说明哪些 β 取等，还要用**定理 4.1**（见 R9-V2 的 AK-3 和 P6）。
- 取等的两个陪集之外，V2 只能给出 $\mathcal K_{\sqrt3}(\beta)\ge2\sqrt3/5$。这个值能否取到，H_AK 没有说明，所以**不能称为“次小值”**。极限点 $\sqrt3-1$ 也不在 H_AK 中。
- 该节和账本中 R8-PRIOR-ART 一条，把取等点只归给推论 4.2，也按本条更正。账本只追加，原条目保留。
- 以上只影响文献归属，不影响 Lean 已证明的 $c^*(\sqrt3)=1/\sqrt3$（R8-U4）。

## R9 Step 2 结果（2026-11-29；证据：experiments/R9-V1/）

- **skeptic 裁决：MINOR_FIX**。没有找到 R9-V1 的反例，陈述不用改。7 个登记的负对照（C1–C7）都由预定的检查报出；补充的 E1–E4 也都符合预期。
- **S1**：g0 要求与 R8-U4a 式 (4) 比较，而总控的派发说明禁止 skeptic 读取其他证明稿，两项要求互相冲突，所以 skeptic 没有完成这一项。总控随后补做：用独立的精确 $\mathbb Q(\sqrt3)$ 代码，对 $0\le n\le400$ 的 401 项核对式 (4)，并核对 skeptic 自行推导的公式，0 处不符。两个负对照分别在全部 201 个偶数项和 200 个奇数项报错（`commander_s1_eq4.py` 和 `.out`）。补做由总控完成，**不是** skeptic 的独立核验。
- **状态**：补做后，规格的必需检查全部完成，R9-V1 升为 `L1_TESTED`（**类别 4**，不是证明）。
- **规格更正**：(S2) F2 加入 98 条非平凡的格点记录，原网格中的格点全是 $\beta=0$；(S3) 增加 E1–E4；(S4) “符合登记”指必须报出的都报出，而且不应报出的在指定范围内不报出；(S5) 非挠点共 16 个，包括相反数及各自加 $\beta_0$；(S6) 右端 $\ge1/2$ 的区间不等式恒成立，不算有效样本。
- **漏检边界**：去掉 θ 时，F2、(d) 和并集形式的 (e) 全部漏检；奇偶错配在 $k=0$ 漏检；E4 在 $\beta_0$ 处漏检。因此 F1、逐陪集检查和不同的 β 都不能省。
- **没有覆盖**：任意实数 β 处的 limsup 等式；非挠点只核对了有限个 $k$；H_AK 和 R9-V2 都没有检验。
- **隔离**：skeptic 说明，一条过宽的 grep 显示了 PLAN_GRAPH 中的部分截断行，包括 U8 换算式的开头，但没有显示 §R9.2 的正文；它没有使用这些片段。F2 规格本身提示了迹和周期的方法。Step 4 的审计员只会收到纯陈述文件和证明稿。
- **存档**：`f2_raw_full.json`（约 5.3 MB）没有提交，可用 `run_f2.py 72 full` 重新生成；`f2_defcheck.py` 需要它。提交的 `.out` 保留了结果摘要。

## R9 Step 4 记录（第 1 次审计，2026-11-29；证据：experiments/R9-V1-audit/）

- **VERDICT: MINOR_FIX**。审计员没有发现数学漏洞或反例，并逐行确认了 φ 的双射性和 (a)–(f) 的每一条。唯一必须修改的是 M1：证明稿第 35 行的依赖说明漏列了正文用到的标准事实，只需改文字。R9-V1 **仍为 `L1_TESTED`**；第 1/3 轮修补后，另派全新的审计员复审。
- **仍不算完全盲审（总控失误）**：总控的检查清单透露了路线，包括相邻奇数下标估计、系数 $2\sqrt3$、$\theta\Lambda=\Lambda$ 和 $2\beta_0\notin\Lambda$。审计员指出，这些步骤虽由自己推导，但路线不是独立发现的。自动带入的提交标题也透露了之前的结果。复审时只给通用的检查要求，不再列出证明用到的步骤。
- **顺序**：审计员称，05:25:48 写完盲推并记录哈希，05:25:50 才打开证明稿，中断前已经读完证明并运行了脚本。盲推文件的现有哈希与审计员的记录和总控恢复审计前的记录一致。时间和哈希都来自审计员自己的记录，**不能独立证明**先后顺序。
- **精确检查（类别 4）**：精确脚本 12/12 个负对照、文本脚本 1 个负对照都已检出；漏乘 θ 仍只能由逐 σ 的检查发现。有限检查不能证明任意实数 β 的 limsup 等式。首次文本输出的行号错误已由审计员修正并留档。

## R9 Step 4 记录（第 2 次审计，2026-11-29；证据：proofs/R9-V1.md、experiments/R9-V1-audit2/）

- **VERDICT: PASSED_L2**，没有必须修改的地方。R9-V1 升为 `L2_AUDITED`，**建议类别 3**（换算、等价改写），不是类别 1。被审版本的 sha256 以 `b95a67d25b5b9e2309c6a4a4` 开头，陈述文件以 `da820622` 开头；总控确认两者都是当前版本，升级时没有改动证明稿。
- **V1 没做到什么**：
  - 它只证明换算，不依赖 AK，也不证明 AK 的任何结论。R9-V2 仍为 `L0_CONJECTURE`、类别 2；P1–P8 仍要人工对照 AK 原文。在此之前，不能把 $\sqrt3$ 的取值写成“由 AK 推出”。
  - (c) 的逆命题既没有声称，也没有证明。V1 没有形式化，也没有做新颖性检索。B21、B23 都**未清**。V1 不涉及 $e+\pi$。
- **隔离**：任务说明只给出纯陈述、证明稿和通用要求。审计员认为没有透露具体的证明步骤；但 limsup、下标平移、初值和零值等通用检查项略有提示，这些内容从陈述中也能看出。自动带入的提交标题仍透露了之前的结果（“L1_TESTED, no counterexample”），总控无法屏蔽。
- **顺序**：审计员自报盲推在 16:36:28–16:37:15（UTC）完成，16:37:18 首次读证明稿。盲推文件的哈希与审计员自己的记录一致，但时间和哈希都出自审计员，**不能独立证明**先后顺序。
- **盲推的范围**：盲推直接使用了 $\sqrt3$ 的无理性、坐标的唯一性、limsup 的若干性质和 $\lVert\cdot\rVert$ 的基本事实。最后一项漏列在盲推文件的“未推导”清单里，审计员在报告中补上。这些事实是在读证明稿之后逐行核对的，不属于盲推。
- **精确检查（类别 4）**：0 处失败。`audit_exact` 的 14 种错误和 `audit_lemmas` 的 9 种错误都已检出。没有覆盖的部分：
  - j03、j05、j08 没有负对照；(3.1)、(3.4)、(11.1) 没有专门的脚本。
  - 预期结果没有事先存档；947 个 β 样本模 Λ 只有 336 类。
  - 有限检查不能证明任意实数 β 处的 limsup 等式。
- **总控核对 prover 脚本**（审计员没有查看，请总控代查）：证明稿第 260–261 行引用的两个脚本和 `.out` 都存在，描述与代码一致。重跑的退出码都是 0，输出与已提交的 `.out` 逐字节相同。这是总控的核对，**不是**审计员的独立核验；证明不依赖这些脚本。
- **可选的文字修改（还没有做）**：改写证明稿第 60 行，更新第 3 行和第 256 行的审计状态，补上类别。证明稿的这两行仍写着“待审计”，状态以本文件为准。任何改动都会使被审版本的哈希失效，以后修改时要另行记录。
- **检查点**：V1 是瓶颈节点，首次达到 L2，触发人工检查点 3。用户决定之前，不启动 R9-V2、形式化或论文修改。

## 论文修订记录（2026-11-29；artifacts/R6-S2/paper_draft.tex）

- **用户决定**：R9-V1 达到 L2、触发检查点 3 后，用户选择“更新论文”。R9 Step 4（第 2 次审计）一节所说的“用户决定之前，不启动论文修改”到此结束。R9-V2 和 V1 的形式化仍未启动。PR #16 的 3 项 CI 检查都已通过，已合并（f092e3b）。
- **改动**：新增定理 C（R7-T1）、定理 D（R8-U5、R8-U4a 及两者的合并推导）和 AK 先例讨论。删去“1/4 是否最佳”和“1/2 是否尖锐”两个开放问题。√3 的取值既不归给 AK，也不称为新结果。初稿版本的 sha256 以 `661e5330` 开头（提交 3a2228b）。
- **隔离审计：VERDICT: MINOR_FIX**（证据：artifacts/R6-S2/audit2/。裁决来自审计员的报告，audit2/ 的笔记没有写明最终裁决）。审计员没有发现定理 C、推论 `cor:twothirds`、定理 D 和注记 `rem:no-extension` 的印刷证明有漏洞。必须修改的 10 处都是文字或状态表述：
  1. 类别写得比记录强；2. Stewart 的风险写窄了；3. 误述 2026-11-28 的审计；4. 关于无理性的说法过宽；5. Lean 路线不准确；6. 检索范围写大了；7. 摘要漏了限制；8. “Step 9”有歧义；9. 来源归属不准；10. “defect”的用法不一致。
- **审计的限制**：
  - 不是盲推。审计员事先看过定理陈述和源证明的状态，包括步 6 审计不算完全盲审；先后顺序由审计员自报，哈希不能独立证明。
  - 脚本检查都是类别 4。定理 C 在 K>400 时每个词只抽查 40 个剩余类；D(i) 步 6 没有端到端脚本，“Γ 略大于 1/√3”的负对照没有做。
  - 没有重建 Lean，没有通读 PLAN_GRAPH，没有逐行对照旧的源稿全文，PDF 也没有目视检查。有些步骤在读 README 后补做，第 1、3 条修改因此扩大，第 8、9、10 条由建议改为必改。
- **第 1/3 轮修补**：除第 9 条外，都由原作者修改，包括采纳的可选项。总控把同样的类别措辞用于定理 A（B21 未清），并缩小了第 4 条。第 9 条的建议措辞仍然过宽，作者没有改，总控按作者的建议改写；总控还把正文中的 NEW 编号换成具体条目。总控逐处看过作者的 diff：定理陈述未改，证明中只有“defect”的措辞改动，§2–§7 只改了一处注释。复审结果见下一条。
- **第 1 轮修补的复审：VERDICT: MINOR_FIX**（证据：artifacts/R6-S2/audit3/review.md，裁决已写在文件中）。全新的复审员看了 `661e5330` 到 `1f890d31` 的全部 43 处改动，没有发现数学问题。这**不是**证明的重新审计，复审员没有打开 proofs/。6 处必改：审计经过与出处（R1–R3）、“defect patterns”没有定义（R4）、README 的编译数字和说明（R5、R6）。R4 推翻了总控“不用改”的判断。复审员形成初步意见前看过 README 的修改清单，后来又看了本节的旧记录，所以不完全独立。
- **第 2/3 轮修补**：论文逐字采用复审员的 R1–R4、O1、O2；脚本确认结果与复审员的建议稿逐字节相同（sha256 以 `889c46bb` 开头）。README 按 R5、R6、O4 修改。定理陈述和证明没有改动。新的论文措辞由复审员撰写，没有再由他人复审；README 的改动也没有复审。**论文没有取得 PASSED_L2，状态仍是 `PAPER_DRAFT`。** 总控没有再派复审：两次审查都没有发现证明问题，而第二次的多数问题是修补时新写或改写的审计说明（参照 D19）。本机编译 3 遍：37 页，0 错误，0 警告，0 overfull。
- **未完成**：投稿前的人工核对（AK、Stewart、KL 原文，以及 MathSciNet 和 zbMATH）、作者信息、AI 使用声明、(F1)–(F3) 的教科书出处和 e 展开的出处。B21、B23 仍未清。与 $e+\pi$ 的无理性无关。

## R10 主轨复核（2026-11-29 R10 Step 1 strategist；依据 PROBLEM.md §0–§4，§4b 允许回到主轨）

> **状态：已完成（ROUTE: NONE）；strategist 推导，未经 skeptic 复核。**[见 R10.10 第 7 条更正][见 R10.8 第 10 条更正] 本节按“每查完一个候选就追加一项”的方式写成。本节结论只说明**所查的路线或构造**不通，不是一般性的不可能定理。没有做数值计算，没有联网，没有引入新书目；标“凭记忆”的文献内容一律**未核到**，不得引用为定理。瓶颈标记未移动。

### R10.0 通行标准

设整系数线性形式 $\Lambda_n=A_n+B_ne+C_n\pi$，$H_n:=\max(|A_n|,|B_n|,|C_n|)$。下面任何一条都足以推出方向 I：[见 R10.8 第 1 条更正]

- **(T1)** $B_n=C_n$，$\Lambda_n\ne0$ 对无穷多 $n$ 成立，并且沿这些 $n$ 有 $\Lambda_n\to0$。
- **(T2)** 存在 $\varepsilon>0$ 和无穷多个 $n$，每个 $n$ 有**两个线性无关**的整系数形式，高都不超过 $H_n$（$H_n\to\infty$），绝对值都不超过 $H_n^{-1-\varepsilon}$。理由：若 $e+\pi=a/b$（$b\ge1$），则 $b\Lambda=(bA+aC)+b(B-C)e$。这个映射把形式映到 $1,e$ 的整系数形式，核为 $(-a,b,b)$ 张成的一维空间，所以两个形式中至少有一个的像非零；像的高为 $O(H_n)$，与 $\operatorname{irr}(e)=2$（Paper 1 lem:mue）矛盾。[见 R10.8 第 1 条更正]

每个候选都要同时交代四项：分母（整性）、系数大小、余项大小、非零性。只逼近 $e$ 或只逼近 π 的形式不能直接用，见 R10.2 的引理 R10-G。

### R10.1 情形 A：混合形式 $P+Qe^z+SG$，$M\le2n+O(1)$

- **要证明什么**：构造次数不超过 $n$、在 0 处阶数 $M\le2n+O(1)$ 的混合形式，取值后满足 T1 或 T2。
- **需要的 π 输入**：G-函数 $G$，且 $G(z_0)\in\mathbb Q+\mathbb Q^*\pi$；同时指数函数取 $e^{\beta z}$，$\beta z_0=1$，使它在同一点取值 $e$。前一项已有实例，例如 $4\arctan z$ 在 $z_0=1$ 处（收敛圆边界上）；以及 $16\arctan(z/5)-4\arctan(z/239)$ 在 $z_0=1$ 处（Machin 公式，见 Paper 1）。**缺的是**同时满足四项要求的系统。trial notes 在 $z_0=1/5$ 处的数值测的是 $e^{1/5}$ 和 $4\arctan(1/5)$，不是 $e$ 和 π。
- **引理 R10-A（strategist 推导，未经 skeptic 复核）**。固定 $z_0=a/b\in\mathbb Q^*$（$b\ge1$），$\beta=1/z_0$，以及常数 $\Gamma>1$、$K\ge1$。设 $G\in\mathbb Q[[z]]$ 满足 $D_m(G)\le\Gamma^{m+1}$（$m\ge0$；$D_m$ 的定义同 M1a）。[见 R10.8 第 8 条更正]存在只依赖 $z_0,\Gamma,K$ 的常数 $c$，使下面的结论对一切 $N\ge2$ 成立：设 $P,Q,S\in\mathbb Z[z]$，$Q\not\equiv0$，$d=\deg Q\le KN$，$\lVert Q\rVert_\infty\le\Gamma^N$，$P+Qe^{\beta z}+SG=O(z^M)$，$1\le M\le KN$。若 $M-d\ge cN/\log N$，则 $Q(z_0)=0$，即取值后的形式**不含 $e$**。[见 R10.8 第 8 条更正]对 $P,S$ 的次数和系数大小没有限制；把 $SG$ 换成 $\sum_iS_iG_i$（$D_m$ 取这些 $G_i$ 的公分母）时，结论同样成立。
  1. **整性**：记 $q_k=[z^k](Qe^{\beta z})$，$D=D_{M-1}(G)$。当 $k<M$ 时，$q_k=-P_k-[z^k](SG)\in D^{-1}\mathbb Z$。令 $T=\sum_{k<M}q_kz^k$，$L=\max(d,M-1)$，$X=Db^LQ(z_0)$，$Y=-Db^LT(z_0)$，则 $X,Y\in\mathbb Z$。
  2. **余项**：因为 $\beta z_0=1$，$Xe+Y=Db^L\sum_{k\ge M}q_kz_0^k$，且 $|q_kz_0^k|\le\lVert Q\rVert_\infty\sum_{j\le\min(d,k)}|z_0|^j/(k-j)!$。由 $\sum_{i\ge m}1/i!\le e/m!$，记 $E:=Db^L\lVert Q\rVert_\infty(d+1)\max(1,|z_0|)^d$，则（此时 $M>d$）$|X|\le E$，且 $|Xe+Y|\le eE/(M-d)!$。
  3. **非零性**：若 $X\ne0$，由 $\operatorname{irr}(e)=2$ 得 $|Xe+Y|\ge c_\varepsilon|X|^{-1-\varepsilon}\ge c_\varepsilon E^{-1-\varepsilon}$。于是得到**不要求系数为指数级的形式**：
     $$X=0\quad\text{或}\quad(M-d)!\le(e/c_\varepsilon)\,E^{2+\varepsilon}.\tag{R10.1}$$
  4. 在引理的条件下 $\log E=O(N)$，而 $M-d\ge cN/\log N$ 时，对充分大的 $N$ 有 $\log(M-d)!\ge(c/2)N$。取 $c$ 充分大，就排除 $X\ne0$；再增大 $c$，使小的 $N$ 不满足条件（因为 $M-d\le KN$）。
- **四项平衡（情形 A 在这里失效）**
  - **系数为指数级**（$\log\lVert Q\rVert_\infty=O(N)$）：若 $\deg Q\le n$、$M=2n+O(1)$，则 $M-d\ge n-O(1)$，满足引理条件，所以 $B=0$。此时只剩 $1,\pi$ 的形式，T1 不可能（$B=C=0$ 时 $\Lambda=A$ 是整数，趋于 0 就只能等于 0）；T2 也不可能（两个无关的 $1,\pi$ 形式，其系数行列式的绝对值至少为 1，但由两式得到的上界是 $O(H^{-\varepsilon})$）。[见 R10.8 第 5 条更正]
  - **系数为阶乘级**：若 $X\ne0$，由 (R10.1) 得 $\log E\ge(\tfrac12-o(1))(M-d)\log(M-d)$。在 $M-d\asymp N$ 时，额外的代价是 $N\log N$ 量级，只能由 $\lVert Q\rVert_\infty$ 承担，因为 $D$ 和 $b^L$ 都只有 $e^{O(N)}$。另一方面，$G$ 的收敛半径 $\rho$ 有限，在固定圆 $|z|=r<\rho$ 上用 Schwarz 引理，只能得到 $e^{-O(M)}$ 的缩小；当 $M=O(N)$ 时，这抵消不了阶乘级的 $\max_{|z|=r}|R|$。若只有 $Q$ 是阶乘级、$S$ 仍是指数级，则得到的上界至多是 $e^{-O(N)}$，不满足 T2；若要满足 T1，还要求 $Q(z_0)$ 有阶乘级的抵消。没有这样的构造。[见 R10.8 第 5 条更正]
  - **非零性**：在这一族里没有已证的非零性结果（例如两个无关形式的行列式非零）。
- **没有关闭的部分**：[见 R10.8 第 6 条更正](i) $M-d<cN/\log N$，即 $\deg Q$ 几乎等于 $M$。此时余项中 $j$ 接近 $d$ 的项没有阶乘级的缩小，$b^d|z_0|^M\ge b^{-cN/\log N}$，所以直接估计至多带来 $e^{O(N/\log N)}$ 的收益。没有给出构造，也没有证明不可能。(ii) $Q(z_0)$ 的阶乘级抵消，以及 $\max|R|$ 的异常抵消。(iii) 多点 Padé（在 $0$ 以外的点也有零点）、type II 逼近，以及使用 $G$ 在收敛圆外的延拓。引理只用到 $0$ 处的阶数，所以**没有**排除这些情形。
- **B16 迁移检验**：引理本身与 π 无关。若某个构造真的满足 T1 或 T2，它对 $r-e$ 不能照搬，因为这要求 $r-e$ 也是 $G$-函数值，相当于 $e\in\mathbf G$（公开，预期为假，B16 ④）。所以迁移检验**通过**；失败的原因是四项平衡，而不是 B16。
- **结论**：没有通行证，不立节点。新障碍写成 B28，死路写成 D22；与 B7、D5 的关系：它们只说“没有耦合系统”，B28 给出这一族中的具体代价。M1a 只控制 $Q$ 的首项系数，引理 R10-A 说明取值后 $e$ 的系数为零，且覆盖 $M\approx2n$。

### R10.2 情形 B：变尺度求值点 $z_n\to0$，或积分核重整化

- **要证明什么**：用 $z_n\to0$ 处的小余项，或用重新加权的积分核，得到满足 T1 或 T2 的形式。
- **需要的 π 输入**：在每个 $z_n$ 处，既有 $\beta_nz_n=1$（得到的值才是 $e$），又有 $G_n(z_n)\in\mathbb Q+\mathbb Q^*\pi$；或者对 $e$ 和 π 都成立、非零性可证的核。两者都没有找到。
- **B-1 直接取 $z_n=z_0/n$**：得到的是 $e^{z_0/n}$ 和 $G(z_0/n)$，它们随 $n$ 变化，不是 $1,e,\pi$ 的形式。把 $e$ 写成 $(e^{1/n})^n$，得到的是 $e^{1/n}$ 的 $n$ 次多项式，不是线性形式。[见 R10.8 第 4 条更正]若固定 $G=\arctan$，且 $z_n$ 为有理数，则只有 $z_n\in\{0,\pm1\}$ 时 $\arctan z_n\in\mathbb Q\pi$（经典结果，凭记忆，**未核到**），因此不能取非零的 $z_n\to0$。
- **B-2 同时缩放**（$e^{nz}$ 和 $G(nz)$ 在 $z=z_0/n$ 处取值，$\beta z_0=1$ 时前者写作 $e^{\beta nz}$）：令 $w=nz$，$P(z)=P(w/n)$，再乘以 $n^N$（$N\ge\max(\deg P,\deg Q,\deg S)$），就得到在固定点 $w=z_0$ 处取值的整系数形式，阶数 $M$ 和各次数都不变。因此这**不是新的形式族**，只是固定点族的一个子族。(R10.1) 仍然适用，其中 $\lVert Q\rVert_\infty$ 改为清分母之后的值，$n^N$ 计入系数代价。在 $n\asymp N$ 时，这一项是 $e^{N\log N}$ 量级，所以 (R10.1) 不再排除 $X\ne0$；但 $G$ 在 $w$ 坐标中的半径没有变大，R10.1 中“阶乘级系数”一侧的困难仍在。
- **B-3 让 $G_n$ 随 $n$ 变化，且收敛半径趋于无穷**（固定在 $w=1$ 取值，$e^w$ 不变）：
  - 若 $G_n(w)=g(w/\beta_n)$，其半径随 $\beta_n$ 增大，Schwarz 的收益也会增大，但 $D_M(G_n)$ 要付出 $\beta_n^M$ 级的分母，按 (R10.1) 计入 $E$。**引理本身不排除** $\log\beta_n\asymp\log N$ 的情形。
  - 失败在于没有 π 输入：需要 $g(1/\beta_n)\in\mathbb Q+\mathbb Q^*\pi$，而 $1/\beta_n\to0$。记录中没有这样的固定 $g$ 和有理点列。使用参数都趋于 0 的 Machin 型公式时，项数和系数大小都没有可用的界（**未核到**）。
  - 可用的是代数点：$\zeta_n=e^{2\pi i/n}$，$z_n=\zeta_n-1\to0$，$\log(1+z_n)=2\pi i/n$，$\beta_n=1/z_n$。但次数是 $\varphi(n)\to\infty$，而且只有靠近 1 的那部分共轭 $\zeta_n^k$ 使 $|\zeta_n^k-1|$ 趋于 0，其余共轭没有小余项，有的还在 $\log(1+z)$ 的收敛圆外。取范数得到的是 $e,\pi$ 的多项式，不是线性形式；取迹仍是线性的，但不会变小。[见 R10.8 第 4 条更正]所以失败在余项大小，非零性也没有结果。
  - **未做**：在 $\log\beta_n\asymp\log N$ 时，对这一族做完整的 Siegel/覆盖体积估计，以检验“分母代价与余项收益”的主项平衡。这一步没有结论，不计入上述理由；见 R10.7 的测试 S2。
- **B-4 积分核重整化**
  - **可分离的核**：$\int f_n(x)\bigl(u_ne^x+w_n/(1+x^2)\bigr)dx$ 就是 $u_n\Lambda^{(e)}+w_n\Lambda^{(\pi)}$，即两个单源形式的组合，归结为引理 R10-G。[见 R10.8 第 4 条更正]Paper 1 的候选 $1+\int_0^1(e^x+4/(1+x^2))dx$ 也属于这一类。
  - **不可分离的核**（例如 $\int_0^1f_n(x)e^x/(1+x^2)\,dx$）：会引入指数积分在复代数点处的新值。没有已知理由能把它们消去，或说明它们落在 $\mathbb Q+\mathbb Qe+\mathbb Q\pi$ 中（这里**没有**证明它们与 $1,e,\pi$ 线性无关）。沿整条实轴积分的留数型核由 B19 挡住。Niven 型核由 B5 挡住。
- **引理 R10-G（两个单源形式的合成；strategist 推导，未经 skeptic 复核）**。设 $\Lambda^{(e)}=Be-A$，$\Lambda^{(\pi)}=C\pi-A'$，$B,C\ge1$，$g=\gcd(B,C)$。
  1. 要使两个系数相等，最小的整数乘数是 $C/g$ 和 $B/g$：$\Lambda=\frac Cg\Lambda^{(e)}+\frac Bg\Lambda^{(\pi)}=\frac{BC}g(e+\pi)-\frac{AC+A'B}g$。只用三角不等式证明 $\Lambda\to0$，需要[见 R10.9 第 9 条更正] $\frac Cg|\Lambda^{(e)}|\to0$ 和 $\frac Bg|\Lambda^{(\pi)}|\to0$。
  2. 已知 $|\Lambda^{(e)}|\ge c_\varepsilon B^{-1-\varepsilon}$。若所用的 π 形式只有 $|\Lambda^{(\pi)}|\ge cC^{-\tau}$ 的质量（$0<\tau\le1$），则 $C\ll gB^{1+\varepsilon}$，$B\ll gC^{\tau}$，于是 $g\gg C^{(1-\tau)/2-\varepsilon'}$。因此 $\tau<1$ 时需要**多项式级的公因子**，而目前对 π 形式系数与 $Q_j$ 的公因子没有任何下界。[见 R10.8 第 8 条更正]$\tau=1$（连分数级别）时，就归结为 Paper 1 的判据 $ghs/q\to\infty$（prop:signed-round）或 strip 条件（cor:strip-escape），见 B13、B14、D16。[见 R10.8 第 8 条更正]
  3. **单靠放大乘数，可以保证小，但不能保证非零**：任取整数 $C$，[见 R10.8 第 8 条更正]记 $\eta=\lVert C\pi\rVert>0$，再取 $\omega>0$ 使 $T=\lfloor1/(\omega\eta)\rfloor\ge1$。由 Dirichlet 定理，存在 $1\le t\le T$ 使[见 R10.9 第 9 条更正] $\lVert tCe\rVert\le1/(T+1)<\omega\eta$，同时 $\lVert tC\pi\rVert\le T\eta\le1/\omega$。让 $\eta\to0$，$\omega\to\infty$，且 $\omega\eta\to0$，就得到 $\lVert tC(e+\pi)\rVert\to0$。所以在 T1 中，整性和小都可以免费得到，全部困难在**非零性**。[见 R10.9 第 9 条更正]
  4. **B16 迁移检验**：第 3 点对任意实数对 $(x,y)$（$y\notin\mathbb Q$）都成立，把 π 换成 $r-e$ 后一字不改；但在 $r=a/b$ 时，只要 $b\mid tC$ 且两边误差足够小，相应的形式就恒为 0。所以只用这些信息的论证推不出方向 I。
- **B16 迁移检验（B-1 至 B-3）**：若有真正的 π 取值公式，就不能照搬到 $r-e$，检验可以通过；但没有得到满足四项要求的构造。B-4 的可分离核只用近似质量，检验**不通过**。[见 R10.8 第 4 条更正]
- **结论**：没有通行证，不立节点。B-2 并入 D22；B-4 的可分离核与 D5、D11、D16 重复，只写交叉引用（B7、B13、B14、B16、B19）。引理 R10-G 是对 D11“需要相消或公分母节省”的具体说明，不另立障碍。

### R10.3 情形 C：Borel / 逆 Borel 变换

- **C-1 Borel 变换**（$e^z\mapsto1/(1-z)$，$\arctan z\mapsto$ 收敛半径为 0 的 Gevrey-1 级数）：变换后的两个级数仍然不是同一类型，前者是有理函数，后者处处发散。π 变成发散级数的某种和，不是收敛幂级数在代数点的值。没有已知定理能同时处理这两类值（**未核到**）。没有 π 输入，路线不通。
- **C-2 逆 Borel 变换**（$\arctan z\mapsto\operatorname{Si}(z)$）：$e^z$ 和 $\operatorname{Si}(z)$ 都是 E-函数，但 π 不是 $\operatorname{Si}$ 在代数点的已知值，只作为 $\operatorname{Si}(+\infty)=\pi/2$ 出现。因此 Siegel–Shidlovskii 定理不能给出关于 π 的结论（B4、D3）。把 $\operatorname{Si}(x)$ 写成 $\pi/2-f(x)\cos x-g(x)\sin x$，会增加新的常数 $f(x),g(x)$，它们是发散级数的和，同样没有已知定理可用。
- **C-3 新检查的变体：用 E-函数在无穷远处的极限表示 π**（记录中没有；本轮在本地检索 `Si(z)`、连接常数、Stokes 时，只找到 trial notes 的情形 C）
  - **π 输入（初等）**：令 $F(z)=4\int_0^z\frac{e^{-t}\sin t}t\,dt=4\sum_{k\ge1}\frac{\operatorname{Im}((-1+i)^k)}{k\cdot k!}z^k$。由系数可知，它是 E-函数。由 $\int_0^\infty e^{-t}\frac{\sin t}t\,dt=\frac\pi4$ 得，对每个整数 $N\ge1$，$|\pi-F(N)|\le4e^{-N}/N$。
  - **余项何时非零**：$\pi-F(N)=\dfrac{2\sqrt2\,e^{-N}}N\bigl(\sin(N+\tfrac\pi4)+O(1/N)\bigr)$。在任意两个相邻整数中，至少有一个使 $|\sin(N+\frac\pi4)|\ge\sin\frac12$，所以 $\pi-F(N)\ne0$ 对无穷多个 $N$ 成立。
  - **推论**：若 $e+\pi=a/b$（$b\ge1$），则对每个 $N\ge1$，有 $|a-be-bF(N)|=b|\pi-F(N)|\le4be^{-N}/N$。这里的系数固定，余项是指数级，并且对无穷多个 $N$ 非零。
  - **仍缺的输入**：对每对 $(a,b)$（$b\ge1$），要有无穷多个 $N$ 使
    $$|a-be-bF(N)|>4be^{-N}/N.\tag{R10.2}$$
    (R10.2) 与方向 I **等价**：如果它成立，就与上面的推论矛盾；反过来，若 $e+\pi\ne a/b$，则左边趋于 $|a-b(e+\pi)|>0$，而右边趋于 0。因此它是**类别 3 的等价改写**（B10），不能说成更接近证明。
  - **失效步骤**：要证明 (R10.2)，需要在**增长的点** $z=N$ 处得到对 $N$ 一致的下界。
    - 对固定的 $N$，即使 Siegel–Shidlovskii 定理可用（还须先检查 $1,e^{z/N},F(z)$ 的函数无关性，以及 $z=N$ 是否为允许的点），也只能得到线性无关性，常数依赖于 $N$，不给出 (R10.2)。
    - 若在 0 处使用 Taylor 型或 Padé 型构造，为了让 $|z|\le N$ 上的余项开始变小，阶数 $k$ 必须满足 $k\gg N$，这时清分母 $k!$ 的代价至少是 $e^{cN\log N}$。按这种估计，这类方法在点 $N$ 处的下界通常只有 $e^{-cN\log N}$，它远小于所需的 $e^{-N}$。这一点与经典的 $\lVert e^N\rVert$ 下界问题类似：已知下界是 $e^{-cN\log N}$ 型，而 $e^{-cN}$ 型仍是公开问题（**凭记忆，未核到**）。这只是类比，不是难度等价。
    - 把 $F$ 换成 $\int_0^z e^{-\omega t}(\cdots)dt/t$ 型的变体，只会改变衰减率的常数，不会消除上面的 $\log N$ 因子。
  - **四项平衡**：系数大小（固定）和余项大小（$e^{-N}/N$）都没有问题，余项对无穷多个 $N$ 非零也已说明；但 $F(N)$ 不是有理数，所以**没有整性**。[见 R10.8 第 7 条更正]要恢复整性，就要用有理数或 Padé 型逼近代替 $F(N)$，而这正是需要付出 $k!$ 代价的步骤。
  - **B16 迁移检验**：若要把 π 换成 $r-e$，就需要一个 E-函数 $F_1$，使 $F_1(N)\to r-e$，误差为 $O(e^{-N}/N)$，而且 $F_1$ 不依赖于 $e$ 的值。（若允许系数取 $\mathbb Q(e)$ 中的数，取常数函数 $r-e$ 就行，但它不是 E-函数，因为系数不是代数数。）是否存在这样的 $F_1$，**未知**。因此，这里使用的 π 性质比“测度型”性质更强，但没有证明 $r-e$ 不具备这一性质。检验结果为**未定**，不能算通过。
- **结论**：没有通行证，不立节点。C-1、C-2 并入 B4、D3，只写交叉引用。C-3 的失效原因是增长点处的一致下界，这与 B4、B14 都不同，写为 B29 和 D23。

### R10.4 R-H：混合 E/G 函数与算术全纯界（CDT）

- **要证明什么**：由 $e+\pi\in\mathbb Q$ 得到一个额外的、满足分母条件和延拓条件的函数，再与 CDT 型全纯界矛盾。M1b 只处理单个函数 $\alpha e^{\beta z}+G$。CDT 定理的确切前提本轮**没有重新核对**，以下只使用 trial notes 中转述的条件 $\tau=\limsup_N(\log D_N)/N<\infty$。[见 R10.9 第 9 条更正]
- **引理 R10-H（M1b 分母部分的推广；strategist 推导，未经 skeptic 复核）**。设 $\beta\in\mathbb Q^*$，$U,S_i\in\mathbb Q(z)$，$U\ne0$，有限个 $G_i\in\mathbb Q[[z]]$ 满足 $\log D_m(G_i)=O(m)$。若 $F=Ue^{\beta z}+\sum_iS_iG_i$ 在 0 处可展开为幂级数，则 $\log D_k(F)\ge k\log k-O(k)$，所以 $\tau(F)=\infty$。[见 R10.8 第 8 条更正]
  - 推导：取非零的 $V\in\mathbb Z[z]$ 清去 $U,S_i$ 的分母，则 $VF=Qe^{\beta z}+\widetilde G$，其中 $0\ne Q\in\mathbb Z[z]$，$D_k(VF)\mid D_k(F)$，$\log D_k(\widetilde G)=O(k)$。$Qe^{\beta z}$ 的第 $k$ 个系数等于 $\beta^k\Psi(k)/k!$，其中 $\Psi(X)=\sum_jQ_j\beta^{-j}X(X-1)\cdots(X-j+1)\ne0$。当 $k$ 充分大时 $\Psi(k)\ne0$，因此该系数的分母至少为 $k!\,e^{-O(k)}$；这个分母又整除 $D_k(VF)D_k(\widetilde G)$。
- **分开使用各个函数也不行**：$(1,e^{\beta z},G)$ 的任意 $\mathbb Q(z)$-线性组合只要含 $e^{\beta z}$，就有 $\tau=\infty$。若去掉所有含 $e^{\beta z}$ 的函数，剩下的就是 G 型函数，$e$ 就只能作为它们的值或连接常数出现。已查的记录中没有 $e$ 的这种表示。若要让 $e$ 作为 $\mathbf G$ 中的值出现，就需要 $e\in\mathbf G$，它预期为假（B16 ④、B15）。连接常数所在的环是否一定包含在 $\mathbf G$ 中，**未核到**。
- **假设 $e+\pi=r$ 能否给出额外的收敛性**：取 $f=r-e^z-G$，$G(1)=\pi$（例如上面的 Machin 型 $G$，收敛半径大于 1）。此时 $f(1)=0$，所以 $f/(1-z)$ 的收敛半径也大于 1。但由引理 R10-H，它的 $\tau=\infty$，所以不满足所转述的 CDT 条件。从分母和大小看也没有矛盾：系数大小只有几何级衰减，而分母是阶乘级。仅凭系数非零时“分母乘绝对值至少为 1”，得不到矛盾。
- **需要的 π 输入**：$G$ 在代数点取 π 的值，这一项已有。**缺少的是**能同时容许阶乘级分母和有限收敛半径的全纯界。记录中没有这样的已证定理；负搜索的范围只有本仓库，没有查外部文献。
- **B16 迁移检验**：把 π 换成 $r-e$，就要求 $r-e$ 也能作为某个 $G$-函数在代数点的值，即 $e\in\mathbf G$，它公开且预期为假。所以检验可以通过；失败在分母条件。
- **结论**：没有通行证，不立节点。M1b 及其推广写为 D24；障碍与 B28 同源，都是 $k!$ 分母与有限收敛半径的错配，只写交叉引用，不另立障碍。这里只说明所转述的单变量分母条件不适用，**不排除**多变量、不同分母归一化或新的混合型定理。

### R10.5 Paper 1 §expected-false 与 §“Surviving targets”

下表中的候选都没有通行证。“同构于旧条目”的只写交叉引用，不重复立项。

| 候选 | 能推出什么 | 需要的 π 输入及其状态 | B16 迁移检验（π 换成 $r-e$） | 失效步骤 | Bk / Dn |
|---|---|---|---|---|---|
| “π 不是 Hurwitz 数” | 推出方向 I（实际上同时排除四种组合） | 未证；Paper 1 说明连 π 的部分商是否无界也未知 | 该性质对 $r-e$ 为假，可以区分 | 没有可用的 π 连分数结构定理；这是充分条件，不是等价改写 | B13、B15、B17 |
| $\pi\notin\mathbf E$ | 推出 P1，以及四种组合都超越 | 未证 | 对 $r-e$ 为假，可以区分 | 没有已知的非成员性证明；由 $\mathbf E\cap\mathbf G=\overline{\mathbb Q}$ 推出它属于类别 2 | B4、D3 |
| $e\notin\mathbf G$（对偶形式） | 推出 P1（$\pi\in\mathbf G$，且 $\mathbf G$ 是环，$\overline{\mathbb Q}\subset\mathbf G$） | $\pi\in\mathbf G$ 已证（Paper 1 引 FR2014，原文未核）；$e\notin\mathbf G$ 未证 | 这就是 B16 ④ | 没有已知的非成员性证明 | B4、B16 |
| $1/\pi\in\mathbf E$，配合 FR2026 的受限单位定理 | 推出 $e\pm\pi$ 都超越 | $1/\pi\in\mathbf E$ 未证；受限单位定理是未审预印本，**类别 2** | 在该预印本定理下，$1/(r-e)\notin\mathbf E$，可以区分 | 若 $\mathbf E\cap\mathbf G=\overline{\mathbb Q}$，由 $1/\pi\in\mathbf G$ 可知 $1/\pi\notin\mathbf E$，所以前提预期为假，与 B15 相同 | B4、B15 |
| $\operatorname{irr}(\pi)>2$；Flint Hills 级数发散；$\pi\in S$ | 前两项推出方向 I；第三项还要借助 Bertolin2026（未审，**类别 2**） | 都未证，且预期为假 | $r-e$ 的测度为 2，前两项可以区分；第三项也可以区分，但只在该预印本条件下成立 | 前提预期为假 | B15、D12 |
| $D_j(B)\ne0$（最终或无穷多次）[见 R10.8 第 7 条更正] | 与方向 I 等价 | 未证 | 对 $x=r-e$ 取合适的 $B$ 时为假（EscapeBoundary，作者自报，未复跑） | 等价改写，没有 π 专属输入 | B10、B13、D7 |
| $R_j\delta_j>0$ 无穷多次；[见 R10.8 第 7 条更正]$\lVert BQ_j\pi\rVert\ge\varepsilon_B$ 无穷多次（对每个 $B$） | 推出方向 I | 未证；Paper 1 的符号统计是类别 4，没有显示偏差 | 对合适的 $B$，都可区分 | 没有 π 在 $Q_j$ 尺度上的分布或下界 | B13、B17、D7 |
| $\{n!\pi\}\le1/2$ 无穷多次；阶乘数字 | 前者推出方向 I；数字不最终恒为 1 与方向 I 等价（Paper 1 thm:factorial-quantization，取 $x=-\pi$、$k=1$） | 未证 | 对 $r-e$ 为假 | $\{n!\pi\}$ 的分布未知 | B13、D9 |
| adaptive strip；两个既约见证；同号形式的奇偶条件 | 各自的无穷多次条件推出方向 I | 未证，需要 π 连分数分母的无穷子列信息 | 各条件对 $r-e$ 不能无穷多次成立 | 只有有限窗口中的计算（类别 4）；奇偶条件已解决非零性，但没有解决何时无穷多次出现 | B13、B14、D11、D16、D17；R10-G |
| $c_\varphi(\pi)=0$ | 推出 π 不是非退化的有理仿射像 $(A+Ce)/B$（$C\ne0$），从而推出方向 I | 未证；按 Paper 1 引用的 Bugeaud 结果，它等价于 π 的连分数中有任意长的全 1 段 | 按 cor:golden-bound，$c_\varphi(r-e)>0$，可以区分 | 没有任意长全 1 段的证明 | B13、B17 |
| 若 $e^{\pi^2}$ 代数，则 $e,\pi$ 代数无关（Brownawell/Waldschmidt，Paper 1 行 269；原文未核到） | 若其前提成立，则推出方向 I | $e^{\pi^2}$ 是代数数：未证；Schanuel 猜想预期它为假 | 若 $\pi=r-e$ 且定理成立，则 $e^{(r-e)^2}$ 超越；没有与之冲突的已证结论 | 结论依赖预期为假的前提 | B1、B15、D12 |
| Nesterenko 定理的推论 | 若 $e,e^e,\Gamma(1/4)$ 代数相关，则推出方向 I | 相关性未证，预期为假 | 就是 B16 ③ | 没有矛盾 | B15、B16、B18、D4、D14 |

测度平移（thm:translation）、四指数、Mahler 分类和四个桥恒等式都已有明确记录，分别并入 B14 与 D13、B1、B16、B19 与 D15，本轮没有新信息。

### R10.6 记录以外的思路

- **C-3 的极限表示**：已在 R10.3 检查，写为 B29、D23。
- **用 Dirichlet 定理合成**：已在 R10-G 第 3、4 点检查。小和整性都能保证，但非零性与原问题相同，不通过 B16。[见 R10.9 第 9 条更正]
- **小超越次数判据**（取 $x=1$ 和 $y=1,i\pi$）：在 $e+\pi\in\mathbb Q$ 的假设下，$e^{xy}$ 和 $xy$ 都落在 $\mathbb Q(e,i)$ 中。按记忆中的经典判据，在参数个数为 $d\times\ell$ 时，要得到超越次数至少为 2，一般需要 $d\ell\ge d+\ell$，$2\times2$ 时还可能需要额外条件。这里是 $1\times2$，不满足条件（判据**未核到**）。补成 $2\times2$ 时，加入 $x=i\pi$ 会产生 $e^{-\pi^2}$，又回到上表的 $e^{\pi^2}$ 条件。因此没有新的通行证，归入 B1，不另立条目。[见 R10.8 第 3 条更正]

### R10.7 汇总

**结论：本轮没有可立的主攻路线。**[见 R10.8 第 10 条更正] 没有立 R10-Nk 节点，瓶颈标记留在 R9-V1（`L2_AUDITED`，等用户决定），节点表和边都没有改。ROOT、N-I0、N6 的状态不变，$e+\pi$ 的有理性仍是公开问题。引理 R10-A、R10-G、R10-H 都只分析所列构造的限制，不降低原问题的难度；它们未经审计，暂不归类为新结果。(R10.2) 是类别 3。

**没有排除的情形**[见 R10.8 第 6 条更正]（不是路线，目前都没有通行证；若要重启，必须先给出 π 输入和四项平衡）：
1. R10.1 的 (i)–(iii)，特别是多点 Padé、type II 逼近，以及 $\deg Q$ 几乎等于 $M$ 的情形；
2. B-3 中 $\log\beta_n\asymp\log N$ 的情形，但须先找到在 $1/\beta_n$ 处取 $\mathbb Q+\mathbb Q^*\pi$ 中的值的 $G$-函数；
3. 对具体的 $F$ 和固定的 $(a,b)$ 证明 (R10.2)，而不是对一般线性形式证明一致下界；[见 R10.8 第 6 条更正]
4. 能同时容许阶乘级分母和有限收敛半径的新定理。

**交给 skeptic 的复核与证伪测试**（脚本放在 `experiments/R10/`；strategist 没有计算；结果属类别 4，不能代替对推导的审计）
- **S1（R10-A，优先级最高）**：先独立重推 (R10.1)，[见 R10.8 第 8 条更正]重点检查 $T$ 的整性、$|q_kz_0^k|$ 的界、$X=0$ 的情形和 $c$ 的一致性。再取 $z_0\in\{1,1/2,1/5,2\}$，$G\in\{4\arctan z,\ 16\arctan(z/5)-4\arctan(z/239),\ -\log(1-z),\ (1-4z)^{-1/2}\}$，$N=4,\dots,12$，$M\in\{\lfloor3N/2\rfloor,2N,2N+2\}$，次数都不超过 $N$；用精确线性代数和 LLL 求 $Q\not\equiv0$ 的整系数形式。引理只用到形式幂级数，不要求 $G$ 在 $z_0$ 处收敛。检查时，若 $M\le\deg Q$，则只检查整性；否则还检查其余各项。用精确有理数核对整性 $X,Y\in\mathbb Z$ 和 $|X|\le E$，用严格区间算术核对 $|Xe+Y|\le eE/(M-d)!$；并记录 $X$ 是否为 0，以及 $\log E/\log(M-d)!$。
  - **判定**：任何一次整性或不等式不成立，先用独立脚本复算，确认后判引理推导 REFUTED。有限的 $N$ 不能否定含未知常数 $c$ 的渐近结论，也不能证明它；$X\ne0$ 本身不是反例。负对照：把 $D_{M-1}(G)$ 改成 1，对至少一个 $G$ 的测试必须失去整性，否则测试没有区分力，判 INVALID。
- **S2（B-3，只作诊断）**：取 $G_n(w)=4\arctan(w/\beta_n)$，$\beta_n\in\{1,N,N^2\}$，$N=4,\dots,12$，$M\in\{2N,\lfloor5N/2\rfloor\}$。$\beta_n>1$ 时 $G_n(1)$ 不是 π，这里只用它检验分母与余项的平衡。记录 LLL 得到的 $\log H$、$\log|R(1)|$ 和 $\log E$。这个测试没有预设结论，既不能立节点，也不能证明不可能。
- **S3（R10-G、C-3、R10-H）**：独立重推 R10-G 第 2、3 点；重推 C-3 的积分恒等式、尾项界、渐近式和 (R10.2) 的等价性，并用区间算术对 $1\le N\le200$ 核对 $|\pi-F(N)|\le4e^{-N}/N$，一次不成立就判该界 REFUTED；重推 R10-H，[见 R10.8 第 8 条更正]重点检查 $U$ 有极点、$\beta$ 为负或非整数的情形。对 $e^{z}/(1-z)+4\arctan z$ 等样本在 $k\le200$ 上精确计算 $\log D_k$，只作描述。

**没做到什么**：没有证明或否定 $e+\pi\in\mathbb Q$，没有证明上述路线的任何一般不可能定理，没有做外部文献检索，也没有核对“凭记忆”的文献。最可能出错的是 R10-A 中“阶乘级系数”一侧的四项平衡（只是对已知估计的分析，不是下界定理），以及 C-3 对增长点方法的评估。

### R10.8 第 1 轮修订（2026-11-29 strategist）[见 R10.10 第 1–7 条更正]

> **状态：已完成（ROUTE: UNRESOLVED）；strategist 推导，未经 skeptic 复核。**[见 R10.9 第 11 条更正] 依据：`experiments/R10/challenge/returned_report.md`（MAJOR_GAP）和 `experiments/R10/audit-lemmas/report.md`（五份都是 MINOR_FIX）。两份报告中的推导同样未经审计，不当作定理。原文保留，只加标注。本轮没有做数值计算，没有联网；引用的数值都抄自上述报告，属类别 4。R10-A、R10-G、R10-H、C-3 的完整证明留给 prover 修补。

**第 1 条（更正 R10.0：判据）**。以下的 $e$ 的测度指：对次数 $\le m$、高 $\le H$ 的整系数多项式 $B$，若 $B(e)\ne0$，则 $|B(e)|\ge c(m,\varepsilon)H^{-m-\varepsilon}$。$m=1$ 时由 $\operatorname{irr}(e)=2$ 和常数项的情形得到；$m\ge2$ 时为经典结果，但原文**未核到**。
- **T1**：陈述不变，[见 R10.9 第 3 条更正]与方向 I **等价**（反方向用 Dirichlet 定理）。
- **T2**：两个形式共用一个高上界 $\mathcal H_n\to\infty$。[见 R10.9 第 3 条更正]像 $(X,Y)\ne0$ 中若 $Y=0$，则 $|X|\ge1$，直接与 $b|\Lambda|\to0$ 矛盾；若 $Y\ne0$，才用 $\operatorname{irr}(e)=2$。
- **T2′**：无穷多个**单个**形式满足 $0<|\Lambda_n|\le H_n^{-1-\varepsilon}$，$H_n\to\infty$。若 $\pi=\rho+\sigma e$（$\rho,\sigma\in\mathbb Q$），代入后的像非零，同上得到矛盾。T2 和 T2′ 都与 P1 **等价**：若 P1 成立，Dirichlet 定理给出 $|\Lambda|\ll H^{-2}$ 的非零形式，即 T2′；相邻的两个极小点线性无关，并且共用后一个的高作为上界时，都满足 $\ll\mathcal H^{-2}$，即 T2。
- **T3$_m$**（固定 $m\ge1$）：存在 $\varepsilon>0$ 和无穷多个 $A_n\in\mathbb Z[x,y]$，总次数 $\le m$，高 $\le H_n\to\infty$，且 $0<|A_n(e,\pi)|\le H_n^{-m-\varepsilon}$。
  - T3$_m$ ⇒ P1：若 $\pi=\rho+\sigma e$，公分母为 $b$，则 $B(x)=b^mA(x,\rho+\sigma x)$ 是次数 $\le m$ 的整系数多项式，$B(e)\ne0$，再用上述测度。$m\ge2$ 时依赖未核的测度。
  - P1 ⇒ T3$_m$：取次数 $\le m$ 的单项式在 $(e,\pi)$ 处的值，其 $\mathbb Q$-张成的维数记为 $D'$。若没有次数 $\le m$ 的关系，$D'=\frac{(m+1)(m+2)}2\ge2m+1$；若最低次关系的次数为 $\Delta$（$2\le\Delta\le m$），则 $D'=\frac{\Delta(2m+3-\Delta)}2\ge2m+1$。在一组基上用抽屉原理，得到指数至少为 $2m$ 的非零值，$2m\ge m+1$。
  - 所以 T3$_m$ 与 P1 等价（$m\ge2$ 时以未核测度为条件）。
- **$m$ 随 $n$ 增长时**，需要对次数一致的测度，例如 $|B(e)|\ge\exp(-C\deg B\cdot(\log H(B)+\deg B))$ 型，**未核到**。下文写 $\delta$ 为次数，$h$ 为系数高的对数；由抽屉原理，这类下界的主项不可能优于约 $\exp(-\delta h)$。[见 R10.9 第 3 条更正]
- 所有判据都是**类别 3**。抽屉原理能给出小值，但不能证明它们在 $e+\pi\in\mathbb Q$ 的假设下非零，所以直接假设非零也属于类别 3。“一个候选不是线性形式”或“不满足某个充分判据”，都**不能**单独作为排除理由。

**第 2 条（补充 R10.1：候选 P）**
- **构造**：$L_0\ge1$，$m_1,m_2\ge1$，$\delta=m_1+m_2$；
  $$F(z)=\sum_{a\le L_0}\sum_{i\le m_1}\sum_{j\le m_2}c_{aij}z^ae^{iz}G(z)^j,\quad c_{aij}\in\mathbb Z,\quad N\asymp L_0m_1m_2,\quad \operatorname{ord}_0F\ge M=\kappa N.$$
  取 $G=16\arctan(z/5)-4\arctan(z/239)$：$G'\in\mathbb Q(z)$，$G(1)=\pi$，收敛半径为 5。记 $A_F(x,y)=\sum c_{aij}x^iy^j$，则 $A_F\in\mathbb Z[x,y]$，且 $F(1)=A_F(e,\pi)$。
- **四项与测度**（$r<5$ 固定，$c,C$ 为正常数，每次出现时可以不同；只列主项，并设 $\log m_1$、$\log m_2$ 都是 $O(\log M)$）
  - **分母**：$e^{iz}$ 给出 $k!$；$G^j$ 的公分母对数为 $O(k\log(m_2+1)+k)$，$j$ 和 $k$ 的界也都要计入。每个方程的代价按 $\ll M\log M$ 估计。
  - **系数高**：取 $\kappa\le1/2$ 时，Siegel 给出 $h\ll\kappa M\log M$。
  - **余项**：$\log|F(1)|\le h-(M-L_0)\log r+O(\delta+\log N)$。要使零点带来的增益超过多项式因子的增长，需要 $M>L_0$，即 $\kappa m_1m_2\gg1$。
  - **测度**：在 $\pi=\rho-e$ 的假设下（$\rho=a/b=e+\pi$，以免和半径 $r$ 混淆），$B(x)=b^{m_2}A_F(x,\rho-x)$ 的次数 $\le\delta$，高的对数为 $h+O(\delta+\log N)$。若采用第 1 条中的增长次数测度，平衡要求 $M\gg C\delta(h+\delta)$[见 R10.9 第 4 条更正]（$C$ 取足够大），其中与系数高有关的部分是 $\kappa\ll1/(\delta\log M)$，另一部分是 $\delta^2\ll M$。
  - 合起来，需要 $\frac{m_1m_2}{m_1+m_2}\gg\log M$，所以 $\min(m_1,m_2)\gg\log M$。适当取参数可以满足（与质疑报告中的例子相符；该例是类别 4，并假设测度常数为 1）。因此**大小可以平衡，失败点在非零性**，前提是上述测度成立。
- **$A_F(e,\pi)=0$ 的含义**：若 $e+\pi=\rho$，由 $e$ 超越得 $A_F(x,\rho-x)\equiv0$，即 $x+y-\rho$ 在 $\mathbb Q[x,y]$ 中整除 $A_F$。平衡条件成立时，小余项与测度下界不相容，所以这不是偶然情形，而是**假设迫使**该值为零。它只说明 $F(1)=0$，不说明 $F\equiv0$。
- **在 1 处外推**：$G$ 在 1 处的各阶 Taylor 系数，除常数项外都是有理数。所以 $F^{(t)}(1)/t!$ 在清分母后是 $A_{F,t}(e,\pi)$，次数仍 $\le\delta$。代入 $\rho-e$ 后，高的代价增加到 $h+O(t\log M)$，按所用估计，分母这一项的主项是 $t\log t$。0 处有 $M$ 阶零点，1 处有 $t$ 阶零点，所以增益只有 $O(M+t)$。只要 $\delta(h+t\log t+t\log M)\ll M+t$，就能逐阶得到 $F^{(t)}(1)=0$。因此这一论证最多给出 $T\ll M/(\delta\log M)\ll M$。在 1 处新增零点不会自我放大，因为每一阶的新代价约为 $\delta\log M$，而新增益只有 $O(1)$。
- **与零点估计比较**：[见 R10.10 第 1 条更正]对任意非负整数 $M',T'$，只要 $M'+T'\le N-1$，线性代数就给出非零的 $F$，使 0 处和 1 处的阶数分别至少为 $M',T'$。因此任何**只依赖 $M+T$ 和 $N$** 的正确零点估计，都只能在 $M+T\ge N$ 时给出矛盾。但平衡条件给出 $(M+T)/N\le(1+o(1))\kappa\ll1/(\delta\log M)\to0$。**按这组 Siegel、Schwarz 和测度估计，两组参数不能同时满足。** 这里甚至还没有用到可能更弱的已知零点估计（**未核到**）。
- **多个线性无关的小解**：[见 R10.10 第 1 条更正]令 $V=\{F:\operatorname{ord}_0F\ge M\}$。所用的 Siegel/Bombieri–Vaaler 型估计只控制基向量对数高的总和 $S\ll M^2\log M$（原文**未核到**），不保证 $V$ 有一组**全都很小**的基。
  - 在假设下，若 $F$ 在 1 处的形式展开沿直线 $x+y=\rho$ 的首个非零阶数为 $t$，则由上述估计 $h_F\gg M/\delta-O(t\log M)$。每个 $t$ 至多有 $\delta+1$ 个这样的维数，所以这个论证能得到的总高下界至多是 $O(M\cdot T)=O\bigl(M^2/(\delta\log M)\bigr)$，远小于所用的上界 $S\ll M^2\log M$。按这组估计，斜率型计数也没有矛盾。
  - 当 $L_0m_1\gg M$ 时，$V$ 中有 $F=P(z,e^z)\ne0$。除以 $z-1$ 的适当幂次后（不改变在 0 处的阶数），得到 $P(1,e)\ne0$。所以 $V$ **不会**全部落在“沿直线为零”的子空间中。缺口只在高：这样的 $F$ 按 Siegel 估计高得多，$h\ll M^2\log M/(L_0m_1)$。[见 R10.9 第 1 条更正]没有找到同时满足小高和非零的 $F$。
- **更多求值点和更一般的 $G$**：[见 R10.10 第 2 条更正][见 R10.9 第 1、5 条更正]$G$ 的收敛半径有限时，每个零点的增益是 $O(1)$，每一阶的代价约为 $\delta\log M$。若在 $P$ 个点都取 $M$ 阶零点，并把总零点数 $Z=PM$ 计入 Siegel 估计，则平衡仍要求 $Z/N\ll1/(\delta\log M)$。一次外推在每个新点至多给出 $T\ll M/(\delta\log M)$ 阶。若新点数量与 $P$ 同阶，总零点数仍远小于 $N$。若新点远多于 $P$，需要这些点都有共同的增益下界，并且 $G$ 的值都在 $\overline{\mathbb Q(e,\pi)}$ 中；目前没有找到这样的构造，但**没有排除**。
- **对照引理 R10-P（strategist 推导，未经 skeptic 复核）**：[见 R10.9 第 9 条更正]令 $G_0(z)=\log\bigl(1+\tfrac{z(1-z)}5\bigr)\in\mathbb Q[[z]]$。
  1. $D_k(G_0)\mid5^k\operatorname{lcm}(1,\dots,k)$（$k\ge1$）；$G_0'=\frac{1-2z}{5+z-z^2}\in\mathbb Q(z)$。奇点只有 $\frac{1\pm\sqrt{21}}2$，所以收敛半径为 $\frac{\sqrt{21}-1}2>1$。它在 1 处的各阶 Taylor 系数都是有理数，而且 $G_0(0)=G_0(1)=0$。
  2. $z,e^z,G_0$ 在 $\mathbb C$ 上代数无关：若有非零多项式关系，绕一个奇点的单值性会把 $G_0$ 变成 $G_0+2\pi ik$，$z,e^z$ 不变。把它看作 $Y$ 的多项式，就有无穷多个根，所以各系数为零；再用 $e^z$ 在 $\mathbb C(z)$ 上超越即得。Machin 型 $G$ 同理。
  3. $G_0(1)=0$ 是**真关系**，所以 $\mathbb Q(e,G_0(1))$ 的超越次数是 1。把直线 $x+y=\rho$ 换成 $y=0$，上面的外推仍成立；此时 $A_F(x,0)$ 的次数是 $\le m_1$，测度代价不会更大。因此，如果论证在常数未指定的情况下，只使用收敛半径大于 1、$D_k=e^{O(k)}$、$G'$ 为有理函数、代数无关性、Siegel/Schwarz 估计、$e$ 的测度，以及只依赖这些数据的零点或斜率估计，而且同样适用于这两个 $G$ 和两条直线，它就会在对照例中推出假结论。所以这类论证**不可能**给出方向 I。这是“函数侧”的 B16 迁移检验，写为 B30。
  4. **没有排除**依赖具体半径、具体分母常数、更精细的 $S$，或 $G(1)=\pi$ 的其他性质的论证。对照直线是 $y=0$ 而不是 $x+y=\rho$，所以使用关系本身的差别（例如只对后者成立的性质）的论证也不受影响。
- **结论（P）**[见 R10.10 第 1、2 条更正][见 R10.9 第 1、4、5 条更正]
  - **参数不行**：Siegel 构造加上在 1 处外推，再使用零点估计或上述斜率型计数，按列出的估计有相差对数幂以上的缺口；常数未指定、对两个 $G$ 一致适用的论证则由 B30 排除。
  - **没有找到方法**：证明小高的 $A_F$ 沿直线 $x+y=\rho$ 不恒为零，或者利用 $G$ 的具体常数。前者若直接假设成立，就是类别 3。
  - 因此没有通行证，不立节点；列为 D25（只覆盖上述做法）。

**第 3 条（更正 R10.6：候选 W）**。R10.6 关于“小超越次数判据”的结论撤回：不满足一个（未核到的）充分判据，不能作为排除理由；补成 $2\times2$ 时也只查了 $x=i\pi$。其他补法没有穷尽，状态为**未排除，没有构造**。
- **构造**：$f(w)=R(w,e^w,\exp(e^w))$，$R\in\mathbb Z[x_0,x_1,x_2]$，各变量的次数 $\le L_0,L_1,L_2$（都 $\ge1$），$N\asymp L_0L_1L_2$。取 $P$ 个相邻的点 $i\pi k$，每点取重数 $T$。
- **$e^{i\pi}=-1$ 的用处**：在这些点，$e^w=\pm1$，所以 $\exp(e^w)=e^{\pm1}$。$d/dw$ 保持 $\mathbb Z[w,e^w,\exp(e^w)]$，因此所有导数值都在 $\mathbb Q(i,\pi,e)$ 中。在 $e+\pi=\rho$ 的假设下，它们都在 $\mathbb Q(i,e)$ 中，乘以 $e$ 的适当幂次后，就得到关于 $e$ 的多项式，次数为 $\delta'\ll L_0+L_2$。这里确实用到了 π 的性质，把 π 换成任意实数并不成立。令 $z=e^w$，它就是函数 $\log z,z,e^z$ 在不同分支上的点 $z=\pm1$ 处的情形。
- **四项与测度**（$c,C$ 为正常数，每次出现时可以不同；只列主项；设 $x\ge2$）：在带形 $|\operatorname{Re}w|\le x$ 上估计。
  - **计数和系数**：$N\gg PT$（Siegel 的前提）；这里还没有计入系数在 $\mathbb Z[i][\theta]$ 中展开时的次数代价。
  - **增长**：对数增长的主项为 $L_1x+L_2e^x$，再加上 $L_0$ 项和系数高；后两项只会使平衡更难。
  - **零点增益**：总增益记为 $T\gamma$。带形 Green 函数为 $\log\coth\frac{\pi|y|}{4x}$，对 $y=\pi k$ 求和，得到 $\gamma\ll\min(x,\,P\log(x+2))$。在已有零点处外推更高阶导数时，还要付出 Cauchy 估计的 $T\log T$ 损失。因此增长上需要 $L_1x+L_2e^x\ll T\gamma$。
  - **分母和高**：不除以 $t!$ 时没有阶乘级分母，但 $T$ 阶导数值的高和 Cauchy 损失都有 $T\log T$ 项；除以 $t!$ 后，代价移到分母，主项不变。按这组估计，$h\gg T\log T$。[见 R10.9 第 2 条更正]
  - **测度与非零性**：即使采用最有利的 $|B(e)|\ge\exp(-C\delta'h)$ 型测度（原文**未核到**；见第 1 条），也需要 $T\gamma\gg\delta'h$，才能得到新的零点。这里得到的首先是“在假设下必须为零”；要推出矛盾，还需要零点估计，或者另行证明非零（**没有找到**）。
- **主阶的参数冲突**[见 R10.10 第 1、5 条更正][见 R10.9 第 2、4 条更正]（固定上述常数，$T\to\infty$）：
  1. 由增长和 $\gamma\ll x$，$e^x\ll Tx$，所以 $x\le(1+o(1))\log T$。另外，$T\gamma\gg\delta'T\log T$ 给出 $\gamma\gg\delta'\log T$。于是 $\delta'\ll1$，$L_0,L_2\ll1$。
  2. 由增长，$L_1\ll T\gamma/x\ll T$。代入 $L_0L_1L_2\gg PT$，得到 $P\ll L_0L_2\ll1$。
  3. 因此 $\gamma\ll P\log(x+2)\ll\log\log T$，与第 1 步的 $\gamma\gg\log T$ 矛盾。
  - 当 $T$ 有界时，$e^x\ll Tx$ 使 $x$ 有界，所以 $\gamma$ 以及 $L_1,L_2$ 有界；再用 $h\ge1$ 和 $T\gamma\gg\delta'h$，可知 $\delta'$、$h$ 也有界，$N$ 和高都不会趋于无穷。所以不能得到渐近论证。
  - 改用 $D=e^{-w}\,d/dw$ 时，只是改成 $\log z,z,e^z$ 的导数，没有改变上述主阶估计。**这只排除了所列的带形估计、普通高估计和阶数选择**，没有排除其他区域、系数相消、精细高估计或新的构造。这个推导不依赖质疑报告的有限网格；网格结果属类别 4，只说明所试的参数不行。
- **对照引理 R10-W（strategist 推导，未经 skeptic 复核）**：把 $\exp(e^w)$ 换成 $f_0(w)=\exp(e^{2w}-1)$，求值点仍为 $i\pi k$。此时 $e^{2w}=1$，$f_0=1$，$f_0'=2e^{2w}f_0$，所以所有导数值都在 $\mathbb Q(i\pi)$ 中。令 $z=e^w$，$w,e^w,f_0(w)$ 对应 $\log z,z,\exp(z^2-1)$。用与 R10-P 第 2 点相同的单值性论证，可证它们代数无关。真实的值域的超越次数是 1；带形中的增长从 $e^x$ 变成 $e^{2x}$，所以只影响 $x$ 的常数倍；值的次数代价从 $O(L_0+L_2)$ 降到 $O(L_0)$。
  - 如果论证在常数未指定的情况下，对这两个系统都适用，并由此得到“值域的超越次数至少为 2”，它就会在对照例中推出假结论。使用 $e$ 的专属测度时，对照例要改用 π 的测度，两者**不能直接互换**；所以这一点没有覆盖所有使用 $e$ 的测度的论证。主阶的参数冲突是另一个独立的失效理由。
- **结论（W）**：[见 R10.10 第 1、5 条更正][见 R10.9 第 2、4、6 条更正]按所列估计，没有可用的参数，也没有找到非零性方法，所以没有通行证，不立节点。列为 D26（只覆盖上述做法）。对常数不敏感的论证也受到 B30 的限制；依赖常数、其他区域或其他零点估计的做法**未排除，没有方法**。

**第 4 条（更正 R10.2：B-1、B-3、B-4）**
- **B-1**：“只是 $e^{1/n}$ 的多项式，不是线性形式”**不是**排除理由。
  - 令 $y=e^{1/n}$。固定 $n$ 时，$A+By+C\pi$ 在 $\pi=\rho-y^n$ 的假设下变成 $y$ 的 $n$ 次多项式。若采用 $|B(y)|\gg H^{-n-\varepsilon}$ 型测度（**未核到**），则需要非零形式的余项 $\ll H^{-n-\varepsilon'}$，其中 $\varepsilon'>\varepsilon$。$n\ge2$ 时，所需指数大于三个数的 Dirichlet 指数 2，所以抽屉原理不能保证这样的余项存在。这不是不可能性的证明。$n$ 增长时，还需要关于次数一致的测度。
  - 求值点的问题仍在：$G(z_0/n)$ 不是已知的 π 值。若另选一个点取 π，就不再是原来的单点变尺度构造。状态：**未排除；没有构造**。
- **B-3，有理尺度**：由于缺少满足 $g(1/\beta_n)\in\mathbb Q+\mathbb Q^*\pi$ 的 $g$ 和点列，目前没有具体构造。质疑报告对 $\beta_n=N^\theta$ 的代价和增益估计，以及增加函数后可以平衡大小的说法，都是未审估计。状态：**未排除；缺 π 输入**，即使补上，也还需要非零性。
- **B-3，代数点 $z_n=\zeta_n-1$**（$n\ge2$）：
  - “其余共轭没有小余项，取迹不会变小”**撤回**。质疑报告给出的纯 log Padé 数值平均增益为负，所以平均来看，共轭可能也有几何级增益。圆盘估计的平均增益取决于 $|\zeta_n^k-1|$ 的几何平均：由 $\prod_{k=1}^{n-1}|1-\zeta_n^k|=n$，其对数平均为 $\log n/(n-1)\to0$（只对本原共轭取平均时也是 $o(1)$），因此平均没有 $\log n$ 级增益。不能由此推出没有任何共轭的余项很小，也不能推出迹不变小。范数得到的是 $e,\pi$ 的多项式，按 T3 仍可考虑，[见 R10.9 第 3 条更正]但要付出次数 $\varphi(n)$ 以及相应测度的代价。
  - **数域版本 R10-A′（strategist 推导，未经 skeptic 复核）**：设 $K=\mathbb Q(\zeta_n)$，$P,Q,S\in O_K[z]$，$Q\not\equiv0$，$G=\log(1+z)$，$\beta=1/z_n$，$P+Qe^{\beta z}+SG=O(z^M)$，$d=\deg Q<M$，$D=\operatorname{lcm}(1,\dots,M-1)$（$M=1$ 时 $D=1$）。令 $\lVert Q\rVert$ 为 $Q$ 的系数在所有共轭下绝对值的最大值，$E=D\lVert Q\rVert(d+1)2^d\ge1$。取 $X=DQ(z_n)$，$Y=-DT(z_n)$，其中 $T$ 是 $Qe^{\beta z}$ 的前 $M$ 项之和，则 $X,Y\in O_K$。对**每个**嵌入 $\sigma$，$|X^\sigma|\le E$，$|X^\sigma e+Y^\sigma|\le eE/(M-d)!$。
    取最小的 $j\ge1$ 使 $EJ_j\le1/4$（$J_j,P_j,Q_j$ 见 PROBLEM.md §1）。由 $Q_jJ_{j-1}+Q_{j-1}J_j=2$ 和 $EJ_{j-1}>1/4$，得 $Q_j<8E$，$Q_{j+1}<8(4j+3)E$。若 $8e(4j+3)E^2/(M-d)!\le1/2$，则对 $i=j,j+1$，代数整数 $XP_i+YQ_i=Q_i(Xe+Y)-X(Q_ie-P_i)$ 的所有共轭的绝对值都小于 1，所以等于 0。两个方程线性无关，故 $X=Y=0$。
    由 $J_j$ 的阶乘级衰减，$j=O(\log(2+E))$。所以，在 $d,M=O(N)$、$\log\lVert Q\rVert=O(N)$ 和 $M-d\ge cN/\log N$ 下，只要 $c$ 足够大，就有 $Q(z_n)=0$，而且 $c$ **不依赖于 $n$**。这里没有假设 $G$ 的级数在每个共轭点收敛。
  - 所以在这个范围内，$e$ 的系数为零，**不需要**再用“共轭余项”来排除。在阶乘级系数的情形，平均增益没有 $\log n$ 级的补偿，而且还要付出次数代价，但没有证明混合形式的余项不小。$M-d<cN/\log N$ 和阶乘级系数的情形都**未排除**。
- **B-4**：可分离核只归入 R10-G 的第 1 点，并说明三角不等式可能不够；第 2 点仅在满足其限制时适用。两个尾项仍可能相消。不可分离核会产生新值，但没有证明它们不能消去。状态：**未排除，没有找到非零小形式**。R10.2 第 4 点中的“检验不通过”只适用于只使用近似质量和 Dirichlet 定理的论证，不适用于所有可分离核。

**第 5 条（更正 R10.1）**
- **$B=0$**：原文的“T2 也不可能”仅对**两个无关**形式成立。单个非零形式若满足 T2′，由 $\operatorname{irr}(\pi)$ 的定义得到 $\operatorname{irr}(\pi)>2$（$C\ne0$，且高趋于无穷），它确实推出方向 I，但预期为假，归入 B15、D12。
- **T1**：$B=C\ne0$ 只要求 $Q(z_0)=S(z_0)\ne0$，这是一个线性方程，“需要阶乘级抵消、没有这样的构造”**不能**作为排除理由。设 $X=Db^LQ(z_0)$，并且 $L$ 取得足够大，可以同时清去 $P,Q,S$ 和两段截断的分母。e 尾项和 G 尾项乘以 $Db^L$ 后，分别等于 $Xe+Y$ 和 $X\pi+Y'$，其中 $Y,Y'\in\mathbb Z$。
  - 若两条尾项分别趋于 0，就得到同一个乘数 $X$ 下的 e 形式与 π 形式之和，回到 R10-G 第 3 点：小不能保证非零。[见 R10.9 第 9 条更正]
  - 若只有两条尾项之和趋于 0，则逐项估计没有结论，**未排除**。
- 指数级系数且 $M-d\ge cN/\log N$ 的情形仍由 R10-A 处理，但正确结论是**取值后 $e$ 的系数为零**，而不是表达式“不含 $e$”（见第 8 条）。候选 P 说明：R10.1 只处理 $G$ 的一次项，不能代表一般的混合形式。

**第 6 条（四类未排除情形）**
1. **多点**：设 $\xi\in\overline{\mathbb Q}^*$，$\beta\in\overline{\mathbb Q}^*$，且 $P,Q,S$ 的系数都是代数数。若 $G$ 在 $\xi$ 处的各阶 Taylor 系数都代数，由 Lindemann 定理，$T$ 阶零点迫使 $(z-\xi)^T\mid Q$，且 $P+SG=O((z-\xi)^T)$，与质疑报告一致；此时零点没有给 e 部分带来额外的耦合。若 $G(\xi)$ 超越、其余各阶 Taylor 系数代数，则形式零点会使三个系数都被 $(z-\xi)^T$ 整除；非形式零点需要 $1,e^{\beta\xi},G(\xi)$ 在 $\overline{\mathbb Q}$ 上线性相关。状态：**未排除；没有构造**（特殊零点，以及不满足上述 Taylor 系数条件的 $G$）。
   **type II**：$qe-p_1$ 和 $q\pi-p_2$ 都趋于 0，而且有三个线性无关的整数向量 $(q,p_1,p_2)$，就可以保证至少一个和非零，从而满足 T1。把 R10-A 中的 $D$ 换成 e 形式所需的公分母后，(R10.1) 仍成立。指数级 $E$ 且 $M_1-d\ge cN/\log N$ 时，公共系数为零。为了使 e 误差趋于 0，又需要 $(M_1-d)!$ 大于 $E$，因此只剩窗口，尚未排除。阶乘级系数下，常用的 $G$ 尾项估计不够；这同样不是误差下界。对角系统 $n=1..10$ 的误差很大，但只是类别 4。状态：窗口、高度更精细的格，以及尾项相消都**未排除；没有构造**。
   **$\deg Q$ 几乎等于 $M$**：若 $d\ge M$，写成 $Q=Q_0+z^MQ_1$（$\deg Q_0<M$），则 $R=R_0+z^MQ_1e^{\beta z}$，其中 $R_0=P+Q_0e^{\beta z}+SG=O(z^M)$。$z^MQ_1e^{\beta z}$ 在 0 处自动有 $M$ 阶零点，所以零点阶数本身不说明 $z_0^MQ_1(z_0)e$ 很小；如果总余项很小，就需要它与 $R_0(z_0)$ 相消，或者 $Q_1(z_0)$ 本身合适。$M-cN/\log N<d<M$ 时，最高的几项也有同样的问题。质疑报告指出存在短向量，因此格体积平均不能排除这些情形。状态：**未排除；没有构造，也没有非零性**。
2. **B-3**：见第 4 条。有理尺度缺少 π 取值公式，按未审估计可以平衡大小，但没有非零性；代数点在指数级系数、$M-d\ge cN/\log N$ 时由 R10-A′ 处理，其余情形**未排除**。S2 没有运行。
3. **(R10.2)**：若只对固定的 $(a,b)$ 证明它对无穷多个 $N$ 成立，只能排除一个分数；若对所有 $(a,b)$ 证明，就等价于方向 I（类别 3）。状态：**未排除，缺少无穷多次成立的下界，没有方法**。R10.7 第 3 点已加注。
4. **新的混合型定理**：仅有 $k!$ 型分母和解析延拓，还不足以推出有限性或可数性。例如 $\sum\varepsilon_kz^k/k!$（$\varepsilon_k\in\{0,1\}$）给出不可数多个指数型不超过 1 的整函数，它们的分母都整除 $k!$；加上固定的 $G$ 后，也有不可数多个函数。因此还需要 ODE、多点值或其他条件。若希望得到“$E(1)+G(1)=0$ 推出两值代数”，即使只用于所需的函数，也不会降低原问题的难度；一般形式与 $\mathbf E\cap\mathbf G=\overline{\mathbb Q}$ 型猜想有关（类别 2；具体等价关系**未核到**）。状态：**没有定理，没有方法，不排除将来出现新定理**。

**第 7 条（更正 R10.5 和 R10.3）**
- **$D_j$ 一行**：量词应为“**对每个 $B\ge1$**，$D_j(B)\ne0$ 对无穷多个 $j$ 成立”。对每个 $B$，它与“对所有充分大的 $j$ 成立”等价（Paper 1 的结果；Lean 为作者自报，未复跑）。$R_j$ 一行中的前一项也应加上“对每个 $B\ge1$”。
- **新增的充分条件（连分数）**：$\liminf_n(\log q_n(\pi))/n<\infty$ 推出 P1。若 P1 为假，则 $\pi=r+se$（$r,s\in\mathbb Q$，$s\ne0$），它是 Hurwitz 数（Paper 1 引 Perron/Stambul，**原文未核**），部分商中有正比例的项至少线性增长，所以 $(\log q_n)/n\to\infty$，矛盾。
  - 这个条件是**充分条件，没有证明与方向 I 等价**；P1 成立时，该比值仍可能趋于无穷。按 Lévy 型典型行为，预期它为真（**未核到**），所以 B15 不适用；但目前没有关于 π 的证明，归入 B13、B17。它对 $r-e$ 为假，可以区分。没有通行证，列为待补输入，不是路线。
- **C-3**：“$F(N)$ 不是有理数，所以没有整性”缺少证明，**撤回**。正确的说法是：没有证明 $F(N)$ 有理，所以不能把 $|a-be-bF(N)|$ 当作固定分母的整系数形式，目前也没有恢复整性的逼近。如果某个 $F(N)$ 恰为有理数，也只得到单个有理逼近，不能自动推出矛盾。E-函数的 ODE 验证和公分母估计由 prover 按审计意见补全。

**第 8 条（引理中影响路线判断的表述；完整证明待 prover 修补）**
- **R10-A / B28**：(R10.1) 的前提是 $M>d$。结论应为“$e$ 的系数 $Q(z_0)$ 为零”，不是“不含 $e$”；没有说明 $S(z_0)G(z_0)$ 与 $e$ 无关，也不要求级数在 $z_0$ 处收敛。证明前须补全 $\operatorname{irr}(e)=2$ 的出处或自足证明。
- **R10-G**：第 2 点只适用于[见 R10.9 第 9 条更正]**给定的 e 形式族**（例如 $B=Q_j$）、$C\to\infty$、统一的隐含常数，并且只用三角不等式；$\tau<1$ 时的公因子要求也仅限这一范围。取 $B=tC$（第 3 点的构造）时，$g=C$，所以不存在这样的公因子障碍。原文“没有任何下界”撤回：平凡下界 $g\ge1$ 始终成立，本材料没有给出非平凡下界。“$\tau=1$ 就归结为”撤回，改为“$\tau=1$ 时，本估计没有信息；可参见 prop:signed-round、cor:strip-escape 和 B13、B14、D16”。第 3 点中 $C$ 必须是**正**整数。
- **R10-H**：为得到 $D_k(VF)\mid D_k(F)$，这里必须取 $D_k(F)$ 为 $0\le\ell\le k$ 各系数的**最小**公分母。M1a 只要求某个公分母，没有要求最小；不能写成“定义同 M1a”。$\tau(F)$ 定义为 $\limsup_{k\to\infty}k^{-1}\log D_k(F)$（$k\ge1$）。[见 R10.9 第 9 条更正]条件 $O(m)$ 改为 $O(m+1)$。若 CDT 原文使用不同的归一化，需要另行核对；目前**未核到**。
- **T2**：两个形式须有共同的高上界，并处理像中 $e$ 的系数为零的情形，见第 1 条。

**第 9 条（对质疑报告 5 个问题的回应）**

| 问题 | 回应 | 位置 |
|---|---|---|
| 1. R10.6 和 W | **同意**原排除理由不足。已补 W，按所列估计有主阶参数冲突；[见 R10.9 第 2 条更正]其他 $2\times2$ 补法未排除，没有构造 | 第 3 条 |
| 2. 判据过窄；漏了 P | **同意**。已加入 T2′、T3，并补上 T3 与 P1 的等价关系（$m\ge2$ 时以未核测度为条件）；已检查 P、B-1、B-3 | 第 1、2、4 条 |
| 3. $B=0$ 和 T1 | **同意**两处都有问题。$B=0$ 时单个好的逼近归入预期为假的 $\operatorname{irr}(\pi)>2$；T1 的线性条件并不难，尾项相消仍未排除 | 第 5 条 |
| 4. B-3 的共轭 | **同意**原文过强。平均没有 $\log n$ 级增益，但不排除几何增益。另加 R10-A′，以 $c$ 不依赖 $n$ 的方式处理指数级系数、$M-d\ge cN/\log N$ 的情形 | 第 4 条 |
| 5. $D_j(B)$ 的量词 | **同意**，补上“对每个 $B\ge1$” | 第 7 条 |

**需要限定的地方**：[见 R10.9 第 1、2、4 条更正]P 和 W 的大小计算使用 Siegel 上界和给定的测度形式，不能当作高或余项的下界；ch2 的有限网格不能证明主阶结论，本节使用独立的主阶推导。

**第 10 条（修订后的总判断）**：**ROUTE: UNRESOLVED，取代“ROUTE: NONE”。**[见 R10.10 第 7 条更正][见 R10.9 第 10、11 条更正] 没有候选拿到通行证，没有立节点，瓶颈标记仍在 R9-V1。P 和 W 所列的标准做法都有具体失效理由，[见 R10.9 第 1、2、10 条更正]但不能排除其他做法。仍有一些情形既没有通行证，也没有覆盖全部参数的失效理由，特别是 R10.1/type II 的窗口、两条尾项相消、B-3 的其余情形，以及依赖具体常数的论证。“没有找到构造”不等于排除，所以不能写 NONE。

**优先交给 skeptic**
- **U1**：复核 R10-P 的对照关系，以及“常数未指定、对两个 $G$ 都适用”的限制；再独立检查 P 的 Siegel 高、外推阶数和零点估计的参数。找到一组满足所有量词的参数，就推翻“参数不行”。
- **U2**：[见 R10.9 第 2 条更正]复核 W 的带形 Green 函数、$T\log T$ 代价和主阶冲突，以及 R10-W 的范围。找出符合同一组估计且 $T\to\infty$ 的参数，就推翻冲突。
- **U3**：复核 R10-A′ 对所有嵌入的界，以及 $c$ 对 $n$ 的一致性。
- **U4（type II / 窗口）**：取 $z_0=1$，$e^z$ 和 R10-P 中的 $G_0$、Machin 型 $G$；$d=4,\dots,12$，$M_1-d\in\{1,2,3\}$，$M_2-d\in\{\lfloor d/2\rfloor,d\}$。用精确格算法求 $Qe^z=P_1+O(z^{M_1})$、$QG=P_2+O(z^{M_2})$ 的整系数 $Q$，其中 $P_1$ 为整系数多项式，$P_2$ 的公分母须如实计入。记录系数高、两个误差、整数向量的秩和非零性；用区间算术计算误差。它只作诊断，有限结果不能升级为渐近结论。若找到一族有通用参数和非零性证明，才可以考虑重新立路线。

**仍缺的文献输入（都未核到）**：$e$ 关于次数一致的超越测度（以及 T3$_m$ 所需的固定次数版本）；对 $z,e^z,G$ 和 $w,e^w,\exp(e^w)$ 适用的零点估计和所需的代数无关性判据；Siegel/Bombieri–Vaaler 估计的原文；Perron/Stambul 的 Hurwitz 数定理和 Lévy 定理；CDT 定理的前提和归一化；$\mathbf E,\mathbf G$ 猜想的准确表述。补全文献**不会**自动提供非零性。

### R10.9 第 2 轮修订（2026-11-29 strategist）[见 R10.10 第 1–7 条更正]

> **状态：已完成（ROUTE: UNRESOLVED）；strategist 推导，未经 skeptic 复核。** 依据：`experiments/R10/audit-r108/returned_report.md`（R10.8 第 1–4 条的裁决是 REFUTED：推翻的是两条路线排除理由，没有引理被推翻）和 `research/r10_mainline_literature_20261129.md`（定理陈述都是转述，**没有对照原文**）。审计中的反例没有再次经过独立审计，以下只采用我重新推导过的部分。没有做数值计算，没有联网；脚本结果仍属类别 4。

**第 1 条（审计问题 1、5：更正 R10.8 第 2 条的 P）**
- **同意问题 1，撤回多点排除。** 这里暂时按理想化模型计算：每个零点一个方程，所有点都在单位圆盘内，每个零点在各目标点的增益都有正的统一下界。$Z=PM$ 个零点的总增益是 $\asymp PM$，不是 $\asymp M$。[见 R10.10 第 2 条更正]若 $h\ll(Z/N)M\log M$ 且其他高代价不占主导，则在 $\exp(-C\delta(h+\delta))$ 型测度（未核到，下称 **d¹ 测度**）下，平衡条件应为 $Z/N\ll P/(\delta\log M)$；在新点外推的阶数应为 $T\ll PM/(\delta\log M)$。[见 R10.10 第 2 条更正]
- **反例核对**：取 $L_0=M$，$m_1=m_2=m=\lceil K\log M\rceil$，$P=\lfloor(m+1)^2/2\rfloor$，$K$ 足够大，则 $Z/N\approx1/2$，$PM\asymp m^2M\gg mM\log M\asymp\delta h$；点高代价 $L_0\log P\ll M\log M$，增长代价 $O(L_0+\delta)$ 也较小；还可使 $T/M$ 大于任意给定的常数。所以原来的“新点与 $P$ 同阶时，总零点数仍远小于 $N$”为假。这只推翻理想化模型中的条件推断；它没有给出实际点列或非零小值，**不是失败路线**。
- **单点结论**（有 $M-L_0\gg M$ 的限定）仍有效。**多点改为：未排除，没有构造。** 第 4 条检查能否实现。
- **同意问题 5**：在纯 $e^z$ 的构造中，除以 $(z-1)^s$ 后，高的上界还要加上 $O(L_0)$，应为 $h\ll M^2\log M/(L_0m_1)+L_0$。“没有找到小高且非零的 $F$”不变；它不是高的下界。

**第 2 条（审计问题 2、3：更正 R10.8 第 3 条的 W）**
- **同意问题 2，撤回“所列估计下没有可用参数”。** 只有外推约 $T$ 阶导数，或 $\kappa=PT/N\asymp1$ 时，才能按 $h\gg T\log T$ 计算代价。在新点只取 $t=0$ 时，不付该点的导数高和 Cauchy 损失，Siegel 系数高按 $h\ll\kappa T\log T$ 加低阶项计算。
- **反例核对**：取 $x=\log T-\log(16K)$，$P=\lceil x\rceil$，$L_0=L_2=\lceil K\log T\rceil$，$L_1=\lfloor T/16\rfloor$，$K$ 足够大。此时 $\kappa\asymp(K^2\log T)^{-1}$，$h\ll T/K^2$ 加低阶项，$\delta'h\ll(T\log T)/K$，而总增益 $\asymp T\log T$；增长和计数条件也满足。因此**在 d¹ 测度下，大小可以平衡**。这不给出非零小值，也不给出零点矛盾，不是失败路线。
- 系数取自 $\mathbb Z[i][\theta]$ 且次数 $\ll L_0+L_2$ 时，上述计数只多常数倍。若只用整系数，并把每个条件算作 $\gg\delta'$ 个方程，反例中的计数就不能照搬。[见 R10.10 第 5 条更正]我没有进一步核对审计给出的 $\gamma^2\gg Px\log T$，所以不引用它作为结论。
- **同意问题 3**：论证中使用的是所选的次数界 $\delta'\asymp L_0+L_2$，不能只由 $\delta'\ll L_0+L_2$ 推出 $L_0,L_2\ll1$；当 $x<2$ 时也有 $\gamma=O(1)$。D26 只保留 $t\asymp T$ 或 $\kappa\asymp1$ 时的冲突。引用 B30 时要保留 R10-W 的限制：论证必须同时适用于两个系统，并推出值域的超越次数至少为 2；使用 $e$ 专属测度的论证不在其范围内。

**第 3 条（审计问题 4、6：判据、B-3，以及外部输入）**
- **完整的 T1**：设 $\Lambda_n=A_n+B_n(e+\pi)$，$A_n,B_n\in\mathbb Z$。若 $\Lambda_n\ne0$ 对无穷多个 $n$ 成立，且沿这些 $n$ 有 $\Lambda_n\to0$，则 $e+\pi\notin\mathbb Q$。T1 与方向 I 等价。
- **完整的 T2**：存在固定的 $\varepsilon>0$、无穷多个 $n$ 和 $\mathcal H_n\to\infty$，使每个这样的 $n$ 都有两个**线性无关**的整系数形式 $\Lambda_{n,1},\Lambda_{n,2}$，高都 $\le\mathcal H_n$，且 $|\Lambda_{n,i}|\le\mathcal H_n^{-1-\varepsilon}$。没有线性无关性时，两个像可能都为零；像中 $e$ 的系数为零的情形按 R10.8 第 1 条处理。T2′ 仍只要求单个非零形式。“约 $\exp(-\delta h)$”只在固定 $\delta$、$h\to\infty$ 时用作主项说明，**不能**当作对增长的 $\delta$ 一致的最优性定理。
- **同意问题 6**：令 $z=\zeta_n-1$，$\tau=2\pi i/n$，$\log(1+z)=\tau$。在共轭点 $z^{\sigma_k}=\zeta_n^k-1$，取适当分支时，余项中的对数是 $k\tau$；但线性形式的形式共轭把 $\tau$ 固定，只对系数作用。所以余项的乘积通常**不是**线性形式的范数，也不一定有有理系数，不能直接把共轭点的增益用于范数或迹。若使用形式范数，它的系数可能在 $\mathbb Q[e,i\pi]$ 中，[见 R10.10 第 5 条更正]还须先化成 $\mathbb Z[x,y]$ 的多项式，才能使用 T3。R10-A′ 只用 e 部分的所有嵌入，**不受影响**；B-3 的其余情形仍为未排除。
- **未核外部输入补全**：
  - 除文献报告已列出的内容外，还包括：$\operatorname{irr}(e)=2$ 的引用原文；Dirichlet/Minkowski 定理和极小点性质；B-1 使用的 $e^{1/n}$ 测度；Siegel/Bombieri–Vaaler 估计的精确形式；$e$ 的超越性、Schwarz 引理、Chebyshev 界等标准结果的原文。
  - `audit-lemmas` 和 prover 稿给出了 $\operatorname{irr}(e)\le2$ 的自足证明，但 prover 稿**尚在审计**，不能当作已通过。固定次数测度只有转述；Waldschmidt 1978 Cor. 3.9 没有读到。
  - CDT 2510.04156 Thm 2.1（转述）使用 $\operatorname{lcm}$ 型分母、$\tau(b)$ 和全纯映射 φ 的条件。这里的 $\tau(b)$ **不等于** R10-H 定义的 limsup。R10-H 给出的 $k!e^{-O(k)}$ 型分母下界，只说明这类函数不满足转述中的有限个 lcm 因子条件；允许的多项式因子也不能补上阶乘。它不排除其他全纯界。
  - 零点估计（转述）中，$d_x$ 是函数变量的**总次数**，系统还要满足 D-property。候选 P 的 $d_x\asymp\delta$，不能把 $N\asymp L_0m_1m_2$ 直接当作定理给出的上界。P 和 W 在各点的 D-property、奇点以及代数无关性等前提都**未核到**。
  - $\mathbf E\cap\mathbf G=\overline{\mathbb Q}$ 仍只是**猜想**。

**第 4 条（d² 测度对 P、W 的影响）**。文献转述的 Nesterenko–Waldschmidt Thm 4(2) 给出 $|B(e)|\ge\exp(-Cd^2(\log L(B)+d))$（下称 **d² 测度**），比 d¹ 的次数因子弱。$L(B)\le(d+1)H(B)$ 给出 $\log L\le h+O(\log d)$。Waldschmidt 1978 Cor. 3.9 没有读到，因此不能说没有更强的界。以下用 Siegel **上界**代替系数高，只检查这一组标准估计，不给出 $h$ 的下界，也不排除异常小解或更精细的估计。
1. **单点 P：确认总控的观察。**[见 R10.10 第 1 条更正] 由 $M>L_0$ 和 $N=(L_0+1)(m_1+1)(m_2+1)$，得 $\kappa(m_1+1)(m_2+1)\ge1$。代入 $h\asymp\kappa M\log M$ 后，大小条件要求 $\kappa\delta^2\log M\ll1$；但 $(m_1+1)(m_2+1)\le(\delta+2)^2/4$，所以 $\log M\ll(1+2/\delta)^2$（$\delta\ge2$），在 $M$ 很大时矛盾。因此，这套 Siegel/Schwarz 参数在 d² 下**不行**；d¹ 下的大小平衡不变。
2. **理想化多点 P**：[见 R10.10 第 2 条更正]设固定圆盘中有 $P$ 个相异有理点，总增益至多是 $O(PM)$，增长还要求 $L_0\ll PM$。所以 $\kappa=PM/N\gg1/(m_1m_2)\gg1/\delta^2$。
   - 导数高给出 $h\gg\kappa M\log M$（这里把 Siegel 上界作为所用的代价），因此 $\delta^2h\gg M\log M$；平衡要求 $P\gg\log M$。
   - 当 $P$ 大时，取值点中有正比例的点的对数高 $\gg\log P$。按标准清分母方式，$z^a$（$a\le L_0$）贡献代价 $h\gg\kappa L_0\log P\asymp PM\log P/(m_1m_2)$。于是 $\delta^2h\gg PM\log P$，平衡要求 $\log P\ll1$。两个条件不能同时满足。
   - 所以，即使允许理想化的一零点一方程和有理点列，这套 d² 参数也**不行**；在 d¹ 下，大小仍可平衡。这里的 $\kappa L_0\log P$ 是标准估计的代价，不是异常小解的高的下界。
3. **低阶 W（$t=0$）**：[见 R10.10 第 1 条更正]沿用带形估计。$L_1\ll T\gamma/x\ll T$，$L_0L_1L_2=PT/\kappa$，所以 $\delta'^2\gg L_0L_2\gg P/\kappa$。代入 $h\asymp\kappa T\log T$，得到 $\delta'^2h\gg PT\log T$。总增益满足 $T\gamma\ll PT\log(x+2)$，且增长条件在 $x$ 大时给出 $x\ll\log T$。因此 d² 的平衡要求 $\log T\ll\log\log T$，在 $T$ 很大时矛盾；$x$ 有界时更不可能。所以这套参数在 d² 下**不行**，在 d¹ 下仍可取审计的参数。
4. 这三条结论分别针对[见 R10.10 第 1、2 条更正]**单点**、**有理多点**和**低阶 W**，不能互相替代。若 Cor. 3.9 或别的来源给出足够接近 d¹ 的界，或者系数高的估计更精细，这些情形都要重新检查。

**第 5 条（多点 P：点列、方程数和非零性）**
- **固定 $e^z$ 时的点**：设 $\xi\in\overline{\mathbb Q}$。若 $e^\xi$ 在 $\mathbb Q(e)$ 上代数，由 Lindemann–Weierstrass 定理，$1,\xi$ 必须在 $\mathbb Q$ 上线性相关，所以 $\xi\in\mathbb Q$。若 $\xi=p/q$ 为既约分数、$p\ne0$、$y=e^{1/q}$，则 $[\mathbb Q(y):\mathbb Q(e)]=q$。
  - 在 $e+\pi=\rho$ 且 $G(\xi)=\sigma\pi+\alpha$（$\sigma,\alpha\in\overline{\mathbb Q}$）时，可将 $\pi$ 换成 $\rho-y^q$，把每个导数值写成 $y$ 的多项式，再展开为次数 $<q$ 的 $\mathbb Q(e)$-坐标。$\sigma,\alpha$ 的域扩张次数也须计入。
  - 若只取整系数，一个值为零是 $y$ 的多项式恒等式，通常给出约 $m_1|p|+m_2q+1$ 个方程；[见 R10.10 第 5 条更正]若使用次数 $\asymp\delta$ 的 $\mathbb Z[\theta]$ 系数，可以在固定的 $q$（以及固定的系数域）下，把每个零点的平均代价降为 $O(q)$ 个 $\mathbb Q(e)$-方程。$\xi=1$ 时，后一种做法只需 $O(1)$ 倍的计数；$\xi=0$ 时，值本身是有理数。$q\to\infty$ 时，“一零点一方程”通常不成立，测度还要付出相应的扩张次数代价。[见 R10.10 第 5 条更正]
  - **尚未证明**：若只要求 $G(\xi)\in\overline{\mathbb Q(e,\pi)}$，就无法排除 $G(\xi)$ 与 π 的非线性代数关系；这里需要额外的代数无关性结果。
- **固定 Machin 型 $G$ 时，已知线性取值的有理点只有有限个**：若 $G(\xi)=\sigma\pi+\alpha$，$\xi\in\mathbb Q\setminus\{0\}$，$\sigma,\alpha\in\overline{\mathbb Q}$，由 Baker 定理，首先有 $\alpha=0$。若 $\arctan(\xi/5)$、$\arctan(\xi/239)$ 和 $\pi$ 在 $\mathbb Q$ 上无关，则矛盾。若它们张成二维空间，Baker 定理使 $\mathbb Q$-关系与上述关系成比例，所以 $\sigma\in\mathbb Q$；若张成一维，则两个有理正切值迫使 $\xi=0$。因此
  $$\left(\frac{5+i\xi}{5-i\xi}\right)^8\left(\frac{239+i\xi}{239-i\xi}\right)^{-2}=e^{i\sigma\pi}$$
  是 $\mathbb Q(i)$ 中的单位根，只能是 $\pm1,\pm i$。左边是 $\xi$ 的非常值有理函数，所以只有有限个有理解。（Baker 定理和 Niven 型结论都按标准形式使用，原文**未核到**。）这**没有排除**未知的非线性代数值、其他 $G$ 或其他分支。
- **允许 $e^{v_P(z)}$ 随 $P$ 变化**：[见 R10.10 第 2 条更正]固定 $r>1$，点 $|\xi_k|\le1$，$v_P$ 在 $|z|\le r$ 的邻域内全纯，$v_P(\xi_k)\in\mathbb Z\cap[-V,V]$，且这些值不全相等。记 $B_P=\sup_{|z|\le r}|v_P(z)|$。
  - 某个值至少取到 $P/(2V+1)$ 次。把 Blaschke 因子用于 $v_P$ 减去这个值，并在一个取另一整数值的点处求值，可得
    $$B_P+V\ge\vartheta^{-P/(2V+1)},\qquad\vartheta=\frac{2r}{r^2+1}<1.$$
  - 现在使用这类点的 d¹ 平衡。总零点数达到 $N$ 的估计要求 $P\gg\delta\log(MP)$，而次数 $\delta\gg m_1V$（这里假定值域中的最大整数确实使用了 $m_1V$ 的次数）。又由点高代价，$m_1,m_2\gg\log P$。因此，当隐含常数合适且参数充分大时，$P/(2V+1)\gg m_1\log(MP)$，右边的常数足以使 $B_P+V\ge(MP)^2$。由于 $V\le P$，这使 $B_P\gg PM$。若按 $m_1B_P\ll PM$ 控制增长，就发生矛盾。
  - 所以，在**固定圆盘、整数值、按上确界控制增长，并且靠总零点数达到 $N$ 来求矛盾**的做法中，换成 $v_P$ 也没有可用参数。若 $V$ 太大，不能保证给出所用的次数，这一步就要另算；**没有**把它当作对所有 $v_P$ 的定理。它也没有排除非零性更好的 $F$、不同的增长估计、移动圆盘、较少的总零点或其他函数族。对应的 $G_P$ 也还没有给出统一的分母、取值和增长构造。
- **小解是否必然沿假设直线为零**：
  - 在 d¹ 下，如果每个目标点的导数值都能化为 $e$（或 $e^{1/q}$）的多项式，并且大小确实平衡，那么该点的测度会**迫使这些多项式恒为零**。在 $\xi=1$ 处，它们沿直线 $x+y=\rho$ 为零；在其他点处，则沿相应的参数曲线为零，不一定是同一条直线。
  - 在 d² 的这组参数下，大小不平衡，因此不能得出这一点。即使在 d¹ 下，也**没有证明所有小解一定如此**；$V$ 中有高较大的 $F$ 沿直线不为零。现有估计只排除某些小且非零的情形，不能产生这样的 $F$。
  - 如果能把 $F$ 沿目标曲线的非零性写成仅关于整系数和零点阶数的性质，并与大小估计一起证明，就可以重启；直接断言小且非零的值存在，仍是类别 3。
- **多点 P 的分类**：d¹ 测度未核，固定点列和与之相容的 $G$ **缺输入**；$v_P$ 的上述具体做法**参数不行**；[见 R10.10 第 2 条更正]其余小且非零的构造**没有找到方法**。一般状态仍为**未排除，没有构造**。

**第 6 条（低阶 W：一个零值能给什么，以及能外推多少）**
- 令 $\theta=e$，系数取自 $\mathbb Z[i][\theta]$。一个新点的值，在 $e+\pi=\rho$ 下给出 $\mathbb Z[i][\theta]$ 中的一个多项式；当它必须为零时，所有普通系数都必须为零。但在系数域 $K=\mathbb Q(i,e)$ 中，这仍然只是函数 $f$ 在该点的**一个 $K$-线性条件**，只得到一个零点。展开成约 $L_0+L_2$ 个 $\mathbb Q(i)$-条件，不能在只按 $f$ 的零点计数时再算一次，因为 $f$ 也有约 $L_0+L_2$ 倍的 $\mathbb Q(i)$ 未知数。使用更精细的系数结构，还需要另外的定理。
- 对第 2 条的例子，在 d¹ 下，[见 R10.10 第 5 条更正]外推到阶数 $t$ 还需 $\delta't\log T\ll T\gamma$，所以 $t\ll T/(K\log T)$。旧零点只对 $O(x)$ 个相邻新点提供同阶增益，因此新增零点总数至多为 $O(T/K)$。旧零点总数 $Z\asymp T\log T$，而 $N\asymp K^2T\log^2T$，所以总零点数 $\ll N/(K^2\log T)$。在这一尺度上，新零点之间的增益只有 $O(T/K)$，仍远小于更远的新点所需的 $\delta'h\asymp(T\log T)/K$。所以这套参数也不能通过逐次外推到更远的点来累积到 $N$ 个零点。
- 对这类 d¹ 大小平衡，[见 R10.10 第 5 条更正]由 $L_0L_2\gg P/\kappa$ 和 $\delta'h\ll T\gamma$ 可得 $\kappa\ll\gamma^2/(P\log^2T)$；再用 $\gamma\ll\min(x,P\log(x+2))$、$x\ll\log T$，有 $\kappa\ll(\log\log T)/\log T\to0$（$x$ 有界时也趋于 0）。任意 $N-1$ 个 $K$-线性零点条件都有非零解，所以只按零点总数得到矛盾时，至少要有 $N$ 个零点。在一轮外推的范围内（$P\gg1$，新点数 $O(P+x)$，且每个新点使用上述代价），$(Z+Z_{\mathrm{new}})/N\to0$；由此没有得到零点估计的矛盾。**这没有涵盖任意多轮或更精细的外推**，只有前一项所给例子的后续外推也作了检查。
- 即使零点估计的前提都已核实，[见 R10.10 第 5 条更正]且其上界达到线性代数允许的最优形式，也不能由**这一组一轮外推参数**推出矛盾。若能证明某个足够小的普通值沿假设曲线不恒为零，就不需要累积零点；但目前没有这样的证明。
- **分类**：d¹ 测度未核，[见 R10.10 第 1、5 条更正]非零性**缺输入**；d² 的上述标准大小估计**参数不行**；d¹ 下一轮外推的零点总数**参数不行**；直接证明小值非零**没有找到方法**。W 的其他区域、代价和外推方式仍**未排除，没有构造**。

**第 7 条（精确的缺失命题与通行证检查）**
- 对给定的 $\rho=a/b\in\mathbb Q$，定义单点命题 $\mathsf S_\rho$：[见 R10.10 第 3 条更正]存在 $G$ 为上述 Machin 型函数的整系数 $F$，设 $B_{F,\rho}(x)=b^{m_2}A_F(x,\rho-x)$，$d=\deg B_{F,\rho}\le\delta$，$L=\max(3,L(B_{F,\rho}))$。要求 $B_{F,\rho}\not\equiv0$，并且由 $\operatorname{ord}_0F$、$F$ 的系数和严格 Schwarz 估计得到的 $b^{m_2}|F(1)|$ 的**上界**小于 $\exp(-C_0d^2(\log L+d))$。$C_0$ 取核实后的 N–W 显式常数。$d=0$ 时，须直接用非零整数的绝对值至少为 1；N–W 只用于 $d\ge1$。
  - 在给出具体 $F$ 时，这是可以验证或推翻的代数条件加不等式。若 N–W 定理核实，$\mathsf S_\rho$ 就推出 $e+\pi\ne\rho$；**每个 $\rho$ 只需一个合适的 $F$**，不要求 $N\to\infty$。对每个 $\rho$ 都证明 $\mathsf S_\rho$，就推出方向 I。反向关系**未定**。[见 R10.10 第 3 条更正]直接枚举有限个 $\rho$ 只是类别 4。
  - 另有纯符号的非零性缺口：证明某个小 $F$ 的 $A_F(x,\rho-x)\not\equiv0$。它本身不等价于方向 I，[见 R10.10 第 3 条更正]但只有与小余项和测度一起使用，才可能推出方向 I。我没有找到能同时给出两者的构造。
- **PASS(B1)：没有。** 没有给出联系 $e$ 和 π、从而保证 $B_{F,\rho}\not\equiv0$ 的理由。**PASS(B28/B30)：没有。** 标准单点 d² 参数不平衡；[见 R10.10 第 1 条更正]对常数不敏感的证法还会落入对照例。N–W 原文未核，所以目前 $\mathsf S_\rho$ 的推论带有文献条件；没有引用猜想。**不能立节点**，这也不是从有限搜索得出的普遍不可能性。
- **多点和 W 的相应命题**：[见 R10.10 第 3 条更正]对于每个 $\rho$，须给出一组满足原文前提的点（多点 P）或带形参数（W），以及一个沿**该点的参数曲线**不恒为零的值；其严格 Schwarz 上界要小于核实后的 d² 下界。对多点 P，若值域是 $\overline{\mathbb Q(e)}$ 或 $\mathbb Q(e^{1/q})$，须使用相应的代数数域扩张和测度，不能直接套用整系数 N–W 定理。对 W，要正确处理 $\mathbb Z[i][\theta]$ 系数和 $e$ 的负幂，或取范数并计入代价。补上这些步骤后，“对每个 ρ 都有这样的值”会推出方向 I；反向未定。小值不是只由抽屉原理选出，否则非零性仍归类别 3。上述命题都没有通行证。

**第 8 条（新方向）**
1. **在格点 $\mathbb Z+i\pi\mathbb Z$ 上使用 $z,e^z$**[见 R10.10 第 4 条更正]（不是 P 或 W；使用 $e^{i\pi}=-1$）。
   - **构造**：$f(z)=\sum_{a\le L_0}\sum_{b\le L_1}c_{ab}z^ae^{bz}$，$L_0,L_1\ge1$。在 $u+i\pi v$（$0\le u,v<S$）处取 $T$ 阶零点。令 $N\asymp L_0L_1$，$Z=TS^2=\kappa N$，$\kappa\le1/2$。在 $e+\pi=\rho$ 下，各值都在 $\mathbb Q(i,e)$ 中，次数 $\delta\asymp L_0+L_1S$。这里 Siegel 的条件计数使用 $\mathbb Z[i][\theta]$ 系数，只影响所用的常数。
   - **最有利的 d¹ 大小检查**：设 $R=SE$、$E\ge2$，按目标点外推阶数为 0 计算。固定隐含常数，参数趋于无穷。使用增长代价 $L_1R+L_0\log R$；当 $T\ge2$ 时，使用导数高 $h\gg\kappa T\log(L_0+L_1)$；当 $S\ge2$ 时，也使用点高 $h\gg\kappa L_0\log(S+1)$。以上都是**所选标准估计的代价**，不是 $h$ 的普遍下界。平衡还要求 $Z\log E\gg\delta h$。
     1. 由 $L_1$ 项的增长，$SE/\log E\ll\kappa L_0$。由 $\delta\ge L_1S$ 和点高，$S\log(S+1)\ll\log E$；$S=1$ 时也有 $S\ll\log E$。
     2. 若 $T\ge2$，由 $\delta\ge L_0$ 和导数高，$S^2\log E\gg\kappa L_0\log(L_0+L_1)\gg(SE/\log E)\log(L_0+L_1)$。结合 $S\ll\log E$，得到 $\log^3E\gg E\log(L_0+L_1)$。所以 $E$ 和 $\log(L_0+L_1)$ 有界，参数不能趋于无穷。
     3. 若 $T=1$，则 $Z=S^2$。由增长，$E/\log E\ll S/L_1\ll\log E$，所以 $E$ 和 $S$ 有界，从而总增益有界；由 $L_0h\ll1$、$h\ge1$ 得 $L_0$ 有界，再由增长得 $L_1$ 有界。这样也没有渐近的非零小值。
   - 所以在这套标准估计下，连 d¹ 的大小条件也**不满足**，d² 也没有改善。**没有排除**异常小解、精细的高估计、$E<2$ 的构造、其他点集或不同的外推方案。零点估计不是这条路线目前的瓶颈，也没有为它补充新的证明。它与小超越次数判据中的 $1\times2$ 情形有关，但这里是直接检查参数，不是用“判据不适用”来排除。以 **D27（仅此做法）**记录；没有通行证。
2. **π 的对数尺度逼近**[见 R10.10 第 4 条更正]（不是 P、W 变体）：令
   $$q\lVert qx\rVert\frac{\log q}{\log\log q}\quad(q\ge16).$$
   由 `audit-lemmas` 附录 A 和 $j\ll\log q/\log\log q$ 得：若 $x=r+se$，$r,s\in\mathbb Q$，$s\ne0$，则该量的 $\liminf$ 大于 0。这里用到的证明尚在另一份 prover 稿的审计流程中，不作为已审定理。
   - 所以若能证明 $\liminf_{q\to\infty}q\lVert q\pi\rVert\log q/\log\log q=0$，就推出 P1。它是 P1 的**充分条件，没有证明它与 P1 或方向 I 等价**。
   - 由 Khinchin 型判据，几乎所有实数都有该 $\liminf=0$，预期 π 也是如此（**未核到**）。它预期为真，能将 π 与每个 $r+se$ 区分，**不能**以 B15 排除。普通的无理性指数看不到这种 log 尺度，所以 B14 不能单独关闭它。
   - 但需要 π 有一列足够大的部分商；连 π 的部分商是否无界也未知（Paper 1；未重新核对）。目前没有 π 专属的证明，**没有找到方法**，归入 B13、B17，没有通行证。
3. **π 的一元多项式**：[见 R10.10 第 4 条更正]使用 $\zeta(2)=\pi^2/6$ 的 Apéry 型形式等 π 专属构造，可以得到 $A_n\in\mathbb Z[y]$。若固定 $k\ge1$，有无穷多个 $A_n$，次数 $\le k$，高 $\le H_n\to\infty$，且 $0<|A_n(\pi)|\le H_n^{-k-\varepsilon}$，则代入任一 $\pi=r+se$，并使用 $e$ 的固定 $k$ 次测度，可以推出 P1（$k\ge2$ 时依赖转述的测度）。它要求 $w_k(\pi)>k$，与典型预期 $w_k(\pi)=k$ 相反（**未核到**）。因此，指数层面的路线属于 B15、D12，不是新路线；这不排除利用对数尺度或其他 π 专属性质。对于 $\zeta(2)$ 本身，$k=2$ 时，由 $a\zeta(2)-b$ 得到 $A(y)=ay^2-6b$，需要指数大于 2；如果只知道 $\operatorname{irr}(\zeta(2))\ge2$，并不能推出这一点。
   - 这些方向**没有找到通行证**，所以不立节点。

**第 9 条（更正 R10-G、R10-H 和 CDT 的表述）**
- **接受 STATEMENT-CHANGE-REQUEST**，路线记录采用下面的表述；这不代表 `proofs/R10-lemmas.md` 已经通过审计。
  1. **第 1 点**：只保留代数恒等式和最小正整数乘数 $\frac Cg,\frac Bg$。
  2. **第 2 点**：[见 R10.10 第 5 条更正]固定 e 形式族 $\mathcal E$ 和满足统一下界 $|\Lambda^{(\pi)}|\ge cC^{-\tau}$（$0<\tau\le1$）的 π 形式族 $\mathcal P$，并取 $C_n\to\infty$。“三角不等式的证法”指：取整数对 $(u_n,v_n)\ne(0,0)$，使 $u_nB_n=v_nC_n$，并证明 $|u_n||\Lambda_n^{(e)}|+|v_n||\Lambda_n^{(\pi)}|\to0$。这时可以约去公共倍数，只检查最小乘数；$g_n$ 的下界只适用于该证法和给定的形式族，且隐含常数对 $n$ 一致。$\tau=1$ 时，它没有给出超出平凡下界 $g_n\ge1$ 的信息。
  3. **第 3 点**：取正整数 $C_n$，使 $\eta_n=\lVert C_n\pi\rVert\to0$，再由 Dirichlet 定理取 $t_n$。存在整系数形式 $\Lambda_n=t_nC_n(e+\pi)-K_n$，使 $\Lambda_n\to0$。**该构造没有证明 $\Lambda_n$ 非零。若 $b(e+\pi)=a$，则 $b\Lambda_n\in\mathbb Z$，且 $b\Lambda_n\to0$，所以 $\Lambda_n$ 最终恒为零。** 原来的“整性和小都可以免费得到，全部困难在非零性”撤回，因为这一句没有证明，而且不能概括其他路线。
- **R10-H**：保留 D24 中“分母条件不适用”的结论，但依据改为转述的 CDT 定理所要求的 $\operatorname{lcm}$ 型分母，**不再**把该定理的 $\tau(b)$ 等同于 R10-H 定义的 $\tau(F)$。具体前提和发表版仍未核。
- **B30**：R10-P 在单点情形的对照范围不变。在 d² 下，只有论证仍同时适用于目标和对照，并使用同样的数据时，B30 才适用。对于多点情形，R10-P 只提供 $\xi=0,1$ 两个有相应取值性质的点，不能自动覆盖其他点、随 $P$ 变化的 $G_P,v_P$ 或其测度。R10-W 仍只覆盖第 2 条所列的论证。B30 不能当作普遍的不可能定理。

**第 10 条（缺口表，替换 R10.8 第 10 条的总判断）**[见 R10.10 第 6 条更正]：下表只总结已检查的情形，**不是穷尽列表，也不是不可能定理**。“来源”只说明信息出处，不代表定理已核。

| 缺少的命题或输入 | 与方向 I / P1 的关系 | 已知来源及状态 | 目前推不动的原因 | 什么新信息值得重启 |
|---|---|---|---|---|
| 关于次数一致的 d¹ 测度 |[见 R10.10 第 6 条更正] 是只关于 $e$ 的辅助命题，**关系未定**；单独不推出方向 I 或 P1 | N–W 转述只有 d²；Waldschmidt Cor. 3.9 未核 | d² 下，单点 P、有理多点 P 和低阶 W 的所列大小估计都不平衡 | 核实更强的测度，或用新的高估计在 d² 下恢复平衡 |
| 单点 $\mathsf S_\rho$ |[见 R10.10 第 3、6 条更正] 每个 $\rho$ 都成立时，以 N–W 为条件推出方向 I；反向和与 P1 的关系**未定** | 第 7 条；没有构造 | 标准 d² 大小不平衡，也没有同时得到小值和非零性的办法；没有 PASS(B1/B30) | 一个高异常小且沿直线不恒为零的构造，或对具体 $G$ 有效的新高估计 |
| 多点 P 的点列和小且非零的 $F$ |[见 R10.10 第 6 条更正] 各点须给出合法的测度矛盾，对每个 $\rho$ 成立时推出方向 I；反向和与 P1 的关系**未定** | 理想化 d¹ 参数有审计反例；Machin 型 $G$ 的线性取值只有有限个有理点（待审） | 固定函数时没有足够多的已知点，并有 $q$ 次扩张代价；d² 参数不平衡；所列 $v_P$ 总零点方法不可行；没有非零性 | 新的合法函数和点列、准确的方程数与测度代价，以及小且非零的证明 |
| 低阶 W 的小且非零值或额外零点 |[见 R10.10 第 6 条更正] 对每个 $\rho$ 给出合法的测度矛盾时推出方向 I；反向和与 P1 的关系**未定** | d¹ 下大小可平衡；d² 的所列大小估计不可行；零点估计前提未核 | 一轮外推的总零点数远少于 $N$，一个零点不能按展开后的系数个数重复计算 | 绕过总零点数的非零性证明，或更有效的测度、高或外推估计 |
| type II 窗口中的两个趋于 0 的误差，以及三个无关向量 | 满足 T1 时推出方向 I，反向通过这里的构造**未定**；与 P1 的关系未定 | (R10.1) 留下窗口；对角系统只有类别 4 结果 | 没有同时给出分母、误差和三个无关向量 | 显式窗口系统和完整的四项估计 |
| R10.1 窗口和 T1 尾项相消中的无穷多个非零小形式 | 满足 T1 时与方向 I 等价；满足 T2′ 时与 P1 等价（类别 3）。具体窗口构造的反向**未定** | R10-A 只排除指数级系数、阶数差足够大时 $e$ 的系数非零；窗口和相消未排除 | 逐项估计不控制相消，也没有非零性；不能把抽屉原理当作非零证明 | 显式相消、可验证的非零行列式，以及同一组参数下的系数和余项界 |
| 可用的特殊多点关系，包括 $P$、$Q$、$S$ 在这些点处的非零性 | 视所用判据而定；与 I、P1 的关系**未定** | 特殊零点要求 $1,e^\xi,G(\xi)$ 的相应线性相关；没有构造 | 没有合法关系，也没有相应的非零性 | 有具体的特殊点、系数域和误差估计 |
| B-3 中 $1/\beta_n\to0$ 处的 π 值；或代数点的非零小形式 | 配合合适的判据才可能推出方向 I，反向和与 P1 的关系**未定** | R10-A′ 只处理指数级系数、阶数差足够大的代数点；有理点没有 π 值 | 有理点缺输入；代数点的形式范数不等于尾项乘积，剩余情形没有非零性 | 准确的 π 取值公式，或同时控制形式共轭、系数和非零性的构造 |
| B-1、不可分离核或其他混合构造中的小且非零值 | 若满足 T1 则推出方向 I；若满足合适的 T2′ 或 T3，则推出 P1；从方向 I 或 P1 到所需的特定构造，反向**未定** | B-1 的 $e^{1/n}$ 测度未核；不可分离核产生新值 | 没有合适的 π 值或消去新值的方法，也没有非零性 | 对 $1,e,\pi$ 的准确恒等式、逼近质量和非零性证明 |
| (R10.2) 对每个 $(a,b)$ 都有无穷多次下界 | **与方向 I 等价（类别 3）**；P1 蕴含方向 I，但从方向 I 推出 P1 **未定** | C-3 的 $F(N)$；固定一对只排除一个分数 | 增长点处的所需下界仍未知，不能把 $F(N)$ 当作已证有理数 | 针对这个 $F$，对所有 $(a,b)$ 都无穷多次成立的下界，而不是仅对固定分数 |
| 能处理 E/G 混合分母的算术全纯定理，以及用它导出的矛盾 | 一般定理与 I、P1 的关系**未定**；具体矛盾若覆盖所有相应参数，才可能推出它们 | CDT 转述要求 lcm 型分母；$\mathbf E\cap\mathbf G=\overline{\mathbb Q}$ 只是猜想 | 没有已核的定理同时处理 $k!$ 型分母和所需值 | 前提已核的混合型定理，并证明它确实作用于一个与假设有关的函数 |
| $\pi\notin\mathbf E$ 或 $e\notin\mathbf G$ | 两者都推出 P1；反向**未定** | 都未证；由 $\mathbf E\cap\mathbf G=\overline{\mathbb Q}$ 推出时属类别 2 | 没有非成员性技术；猜想不能当作已证输入 | 独立证明任一非成员性，或可验证的新判据 |
| $1/\pi\in\mathbf E$，并使用 FR2026 的受限单位定理 | 结论推出方向 I（$e\pm\pi$ 超越）；是否推出 P1 及反向**未定** | 前提未证且预期为假；FR2026 是未审预印本，**类别 2** | 前提与 E/G 交集猜想相冲突，单位定理也未核 | 只有前提得到独立证明且预印本通过审查，才考虑重启 |
| 给出无穷多个沿线条件的 π 连分数信息（如 strip、双见证、同号形式） | 所列足够强的条件推出方向 I；是否推出 P1 **未定**，反向一般未定 | Paper 1 的判据和有限结果；没有无穷多次成立的证明 | 没有 π 在 $Q_j$ 尺度的输入 | π 连分数中满足准确条件的无穷子列 |
| 每个 $B\ge1$ 的 $D_j(B)\ne0$ 无穷多次；或 $n\{-n!\pi\}\not\to1$ | **都与方向 I 等价（类别 3）**；P1 蕴含它们，反向未定 | Paper 1；Lean 为作者自报，未复跑 | 没有 π 在这些尺度上的非零输入 | 不是有限检查，而是对每个 $B$ 或无穷多个 $n$ 的证明 |
| π 的 $\log q_n/n$ 有限下极限 | **推出 P1**；P1 推出它未证 | R10.8 第 7 条；Hurwitz 数定理和 Lévy 型预期未核 | 没有控制 π 的连分数增长 | 可用的有界比率子列 |
| $\liminf q\lVert q\pi\rVert\log q/\log\log q=0$ | **推出 P1**，反向**未定** | 第 8 条；需核实 $e$ 的 log 尺度下界；预期由几乎处处行为支持，但不是关于 π 的证明 | 没有足够大的部分商 | π 部分商足够大的无穷子列 |
| 每个 $k$ 的 $w_k(\pi)$ 都大于 $k$，或对某个固定 $k$ 有这一结论 |[见 R10.10 第 6 条更正] 固定 $k$ 的陈述**推出 P1**（$k\ge2$ 时依赖未核测度）；与 P1 的反向**未定** | 典型预期相反，未核到；对普通指数适用 B15 | 没有证明，且预期为假 | 只有得到与典型预期相反的独立证明时才重启 |
| 在 $\mathbb Z+i\pi\mathbb Z$ 上的标准参数中得到可用的小值 |[见 R10.10 第 6 条更正] 不等于方向 I 或 P1；若对相应假设都能推出矛盾，才可能推出它们，反向**未定** | 第 8 条；目前即使在 d¹ 下，这组估计也不平衡 | 增长、次数和高代价互相冲突；没有通行证 | 改变高或外推估计，或给出异常小且非零的解 |
| 用 P、W 或 $1\times2$ 方法推出 $\operatorname{trdeg}_{\mathbb Q}\mathbb Q(e,\pi)\ge2$ | **强于 P1 和方向 I**；[见 R10.10 第 6 条更正]反向**未定** | 与 $\text{Schanuel}(1,i\pi)$ 在超越次数结论上等价；目前未证，引用猜想属类别 2 | 还缺零点、非零性、测度或其他输入，不能用未证超越次数下界循环论证 | 独立的代数无关性定理或可核实的新方法 |

**第 11 条（第 2 轮总判断）**[见 R10.10 第 6、7 条更正]：**ROUTE: UNRESOLVED**。P、W 和 $1\times2$ 的若干标准参数不可行，但 d¹ 测度未核、P/W 的其他小且非零构造未排除，窗口、尾项相消、B-3 和其他混合构造也没有完整的失效理由。没有候选通过通行证，因此**没有立节点，也没有移交瓶颈**；瓶颈仍在 R9-V1。D27 只记录第 8 条中经参数推导的具体 $1\times2$ 做法，**不**包括审计给出的 P/W 反例。

**优先交给 skeptic**[见 R10.10 第 6 条更正]：
- **V1**：先核对 d² 的三个计算，再分别复核单点、多点和低阶 W；任一组满足所述上界和计数的参数趋于无穷，就推翻对应的“参数不行”。
- **V2**：检查多点的 Baker 线性取值结论、$q$ 次扩张代价，以及 $v_P$ 的 Blaschke 估计和次数假设；给出满足所有前提的点列，就推翻固定函数的线性取值或 $v_P$ 失效理由中的相应部分。
- **V3**：逐项检查 $\mathbb Z[i][\theta]$ 中的一个零点为什么仍只有一个 $K$-条件，以及低阶 W 的多轮累积和 $\kappa$ 上界；检查 $1\times2$ 的增长和高代价是否遗漏参数。

**第 3 轮最该补的一处**[见 R10.10 第 7 条更正]：先独立审计 V1 和 V2，特别是有理多点 P 的点高代价和点列实现；同时从原文核对 d² 定理和 Waldschmidt Cor. 3.9，避免把转述的测度当作定理。若得到更强的测度，也不能只据此立路线，还必须检查点列和非零性。

### R10.10 第 3 轮修订（最后一轮；2026-11-29 strategist）

> [见 R10.11：最终审计为 MINOR_FIX，剩余问题见 R10.11 C 节]

> **状态：已完成（最后一轮；ROUTE: UNRESOLVED）；strategist 推导，未经 skeptic 复核。** 依据：`experiments/R10/audit-r109/returned_report.md`（R10.9 的裁决是 REFUTED）。**R10.8 和 R10.9 中与本节冲突的内容，都以本节为准。** 被推翻的是若干排除理由和 $\mathsf S_\rho$ 的“反向未定”；“ROUTE: UNRESOLVED”和“没有通行证”没有被推翻，也没有推出方向 I、P1 或可行路线。
> 本节只撤回、收窄或更正旧表述，**不新增估计、构造或路线**。引用审计的反例和推导时，都标为“**skeptic 推导，未经第二次审计**”（下文简称 **[SK]**），不当作定理。我核对过各项反例的主要步骤，没有发现错误，但这不能代替第二次审计。没有有争议的条目。脚本结果属类别 4；本轮没有计算，没有联网。

**第 1 条（更正 R10.9 第 4.1、4.3、7 条，以及 R10.8 第 2、3 条的相应结论）**。测度中的次数是 $d=\deg B$，$\delta$（W 中为 $\delta'$）只是它的上界，不能当作实际代价。
- **收窄**：R10.9 第 4.1、4.3 条的“参数不行”只在**明确假设 $d\asymp\delta$（W 中为 $d\asymp\delta'$）**，并使用文中标准估计时保留。R10.8 中以 $\delta$ 或 $\delta'$ 计算测度代价的参数冲突也加上同样的限制。不能说候选 P 或 W 整体“参数不行”；两者仍为**未排除，没有构造，缺非零性**。第 7 条“标准单点 d² 参数不平衡”也只在这一限定下成立。
- [SK]：P 中可以加约 $\delta$ 个方程，把 $\deg B$ 压到 $\le0$，在同一套主阶估计下不再需要测度；W 可以对一个目标值加 $O(\delta')$ 个方程，再清分母。**W 的这部分只有主阶推导，没有脚本。**
- 这种做法几乎等于要求该值为零，只剩一个常数；$B\ne0$ 仍未证。它只用来撤回过宽的排除理由，**不算进展**，也不是候选路线。

**第 2 条（更正 R10.9 第 1、4.2、5 条，以及 R10.8 第 2 条的“更多求值点”）**
- **撤回**：“固定圆盘中总增益至多为 $O(PM)$”不能由圆盘固定推出。R10.9 第 1 条的“总增益 $\asymp PM$”还缺增益**上界**；R10.8 的“每个零点的增益是 $O(1)$”也一样。
- **收窄**：第 1 条的多点平衡式和外推阶数，只在把总增益 $\asymp PM$（上下界都有）和 $d\asymp\delta$ 列为前提时成立。第 4.2 条的参数冲突，只在同时假设总增益 $O(PM)$、$d\asymp\delta$ 和使用标准清分母代价时保留。第 5 条的 $v_P$ 参数冲突，还须假设每个零点在目标点的增益为 $O(1)$，并保留原有的次数和增长假设。Blaschke 下界本身不受影响。
- [SK]：靠近目标点的点列可以使每点的增益无界，换基后理想化 d² 大小可以平衡；若保留原基，主阶估计也不能排除，须比较常数。对 $v_P$，两簇点的例子满足旧文所列的大小和总零点条件，所以“$P\gg\delta\log(MP)$”不能在没有增益上界时使用。
- 这些反例**没有处理实际 $e^z$ 的 $Q$ 次域扩张**（$Q$ 是该例点列的公分母），**也没有计入 $v_P$、$G_P$ 的算术高**。它们只用来撤回排除理由，不是可用路线。多点 P 整体仍为**未排除，没有构造**。

**第 3 条（更正 R10.9 第 7 条的 $\mathsf S_\rho$）**。旧文没有定义“严格 Schwarz 估计得到的上界”，必须区分两种读法。一般情形下，从 $\mathsf S_\rho$ 推出 $e+\pi\ne\rho$ 仍以 N–W 为条件；$d=0$ 时不用 N–W，因为 $B$ 是非零整数。
- **sup 读法**：上界取 $b^{m_2}r^{-M}\sup_{|z|=r}|F|$，$r>1$ 可以取。[SK]：$e+\pi\ne\rho\Rightarrow\mathsf S_\rho$，而且可取 $d=0$，这个方向不用 N–W。反向推导**未经第二次审计**。在这一推导的条件下：
  - “$\forall\rho\in\mathbb Q$，$\mathsf S_\rho$”与方向 I **等价，归类别 3**，其中 $\mathsf S_\rho\Rightarrow e+\pi\ne\rho$ 一般以 N–W 为条件；限定 $d=0$ 时，两个方向都不用 N–W。
  - P1 ⇒ 方向 I ⇒ $\forall\rho\,\mathsf S_\rho$；反过来，$\forall\rho\,\mathsf S_\rho\Rightarrow$ P1 **未定**。
- **逐系数 $\ell^1$ 读法**：反向仍**未定**；正向的条件不变。
- **“反向未定”在 sup 读法下撤回；“不等价于方向 I”一类说法改为“未证明等价”，且不适用于 sup 读法。** 两种读法都**没有降低原问题的难度，$\mathsf S_\rho$ 不能当作主攻目标**，也没有通行证。脚本只排除 $\rho=6,5,41/7,88/15$ 这四个值，属类别 4；**不扩大有限枚举**。
- 第 7 条末尾关于多点 P 和 W 的相应命题，同样没有定义上界。由于没有核对它们的反向关系，只能写**反向未定，缺输入，没有通行证**，不能说它们比方向 I 更容易证明。

**第 4 条（更正 R10.9 第 8 条和 D27）**
- **8.1**：只在目标值的次数代价按 $\delta$ 计算，并使用所列标准估计时成立；加上这一前提后，按审计意见，结论也适用于 $S_1\times S_2$ 矩形（[SK]）。[SK]：把一个目标值压到 0 次后，大小可以平衡，但非零性仍缺。因此 D27 **不排除**次数压到 0、其他次数代价或其他高估计。这条路线整体为**未排除，没有找到方法**；压次数不算进展。
- **8.2**：若 P1 为假，则 $\pi=r+se$。$s=0$ 时 $\pi$ 有理，所以须先用 π 的无理性排除；$s\ne0$ 时才用 $e$ 的对数尺度下界。结论仍只是 P1 的**充分条件**，反向未定，**缺输入**。
- **8.3**：这里的指数指 $|A(\pi)|\le H^{-2-\varepsilon}$（$k=2$）。只用 $a\zeta(2)-b$ 时，它相当于要求 $\operatorname{irr}(\zeta(2))>3$，不能与 $\operatorname{irr}(\zeta(2))\ge2$ 混为一谈。其余限制不变。

**第 5 条（其余意见）**
- **第 2 条**：改用整系数后，[SK] 给出方程数/$N\approx32/K$，$K$ 大时 Siegel 引理仍可使用。“反例中的计数就不能照搬”改为：该例中不成立的是 $\delta'h$ 的大小平衡，不是方程计数。
- **第 3 条**：形式范数的**系数是有理数**；可能落在 $\mathbb Q[e,i\pi]$ 中的是它的**值**。关于尾项乘积与形式范数不同的更正仍保留。审计没有在 T1、T2 和 R10-A′ 的核对中发现错误，但这不表示它们已经升级状态。
- **第 5 条的方程数**：整系数情形下，方程数是不同指数 $ip+jq$ 的个数，至多为
  $$\min\{(m_1+1)(m_2+1),\ m_1|p|+m_2q+1\}.$$
  只有固定 $q$ 时，原来的 $\mathbb Z[\theta]$ 计数才按所列常数使用。若改用 $\mathbb Z[e^{1/q}]$ 系数，$q$ 增大时仍可做到一零点一条件，但代价转到次数和测度。因此“$q\to\infty$ 时‘一零点一方程’通常不成立”撤回。
- **第 6 条**：“$O(x)$ 个点有同阶增益”不足以推出新增零点的总和，须对 Green 核求和。按原文的推导，“新增零点总数至多为 $O(T/K)$”“新零点之间的增益为 $O(T/K)$”“不能通过逐次外推到更远的点来累积到 $N$ 个零点”，以及一轮外推的相应结论，都**撤回**。一个零点对应一个 $K$-条件，这一点不变。替代依据仅为审计结论：**在其所列 d¹ 模型中，任意多轮也到不了 $N$ 个零点（skeptic 推导，未经第二次审计）**。这里不再延伸，也不把它用于次数压到 0、其他模型或整个 W。
- **第 9 条**：9.2 须写明 $B_n\ne0$、$C_n\ne0$（采用 prover 的设定时，$B_n,C_n\ge1$）。在该设定、统一下界以及第 9.2 条的三角不等式证法下，$g_n$ 的下界为：对每个 $\varepsilon'>0$，有 $\kappa'>0$ 和 $n_0$，使
  $$g_n\ge\kappa'C_n^{(1-\tau)/2-\varepsilon'}\qquad(n\ge n_0).$$
  $\kappa'$ 与 $n$ 无关。此式抄自 prover 稿，不代表该稿已经通过审计。9.3 没有改动。
- **未核输入**：全部外部定理的原文都未核到。旧文没有标明的还有：第 1 条多项式除法的高估计；第 5 条 $\mathbb Z[\theta]$ 版的 Siegel 引理；8.2 使用的 π 无理性的引用原文；$\mathbf E,\mathbf G$ 的环性质，以及 $\pi\in\mathbf G$、$1/\pi\in\mathbf G$。N–W 的常数、长度约定和 $d\ge1$ 的前提也须核对原文；Siegel/Bombieri–Vaaler 还须核对用于 $\mathbb Z[i][\theta]$ 时的陈述。
  - 影响范围按审计记录如下：N–W 影响第 4、7 条及 $\mathsf S_\rho$ 的一般正向；d¹ 影响第 1、2、5、6、8 条；固定次数测度影响 8.3；Siegel/Bombieri–Vaaler 和 Schwarz 影响全部大小结论；LW、Baker、Niven 影响第 5 条；零点估计影响第 6 条；CDT 和 R10-H 影响第 3、9 条；Khinchin 型判据只影响 8.2 的预期。
  - 审计没有取得定义或原文，所以没有核对 $D_j(B)$、$F(N)$、type II 窗口、沿线判据和 FR2026；这些行仍为**未核**。

**第 6 条（更正缺口表和 R10.9 第 11 条；不重写整表）**。下面的行号从 R10.9 缺口表的第一条数据行算起。

| 旧表位置 | 更正 |
|---|---|
| 第 1 行，d¹ 测度 | “单独不推出”改为“**未证明能推出**方向 I 或 P1”。d² 的参数冲突只在第 1、2 条所列前提下成立；压次数后的 $B\ne0$ 构造不需要 d¹ 测度，但 $B\ne0$ 仍未证 |
| 第 2 行，单点 $\mathsf S_\rho$ | 按第 3 条区分两种读法：sup 读法下，“∀ρ”与方向 I 等价，**类别 3**，反向推导为 [SK]，正向一般以 N–W 为条件；$\ell^1$ 读法的反向**未定**。**不再作为主攻目标** |
| 第 3 行，多点 P | d² 冲突须假设 $d\asymp\delta$、总增益 $O(PM)$ 和标准清分母；$v_P$ 冲突还须假设每个零点的增益为 $O(1)$。多点 P 整体**未排除，没有构造**，并且**缺输入** |
| 第 4 行，低阶 W | d² 冲突只在 $d\asymp\delta'$ 时成立，d¹ 的多轮结论只按第 5 条引用；整体**未排除，缺非零性**，没有找到方法 |
| $1\times2$ 行 | 冲突只在目标次数代价为 $\delta$ 且使用标准估计时成立；其他代价**未排除，没有找到方法** |
| $\mathbf E/\mathbf G$ 各行 | 补上第 5 条列出的未核输入；逻辑关系以这些输入为条件 |
| $D_j(B)$、(R10.2)/$F(N)$、type II 窗口、沿线判据、FR2026 | 审计未核，不能说整张表已经通过审计 |
| $w_k$ 行 | 若只用 $a\zeta(2)-b$，按第 4 条的指数更正；一般 $w_k$ 行的其他限定不变 |
| trdeg 行 | “强于”只表示**蕴含** P1 和方向 I，不表示已经证明反向不成立 |

- R10.9 第 11 条中“P、W 和 $1\times2$ 的若干标准参数不可行”只按第 1、2、4 条的限定保留。“优先交给 skeptic”和“第 3 轮最该补的一处”由本节取代，不再开第 4 轮。旧表其他行只在原有限定和未核范围内保留，不作为已审结论。
- 审计认可的 $n\{-n!\pi\}\not\to1\Leftrightarrow$ 方向 I 等表中推导，也只是 **[SK]**；没有改变其原来的类别或难度。

**第 7 条（最终汇总）：ROUTE: UNRESOLVED。** 没有候选拿到通行证，没有立节点，瓶颈仍在 R9-V1。这既不是不可能定理，也不表示更接近证明方向 I 或 P1。
1. **缺少能真正推进问题的输入**
   - 首要缺口是一个联系 $e$ 与 $\pi$、并能在假设关系下**证明取值或相应形式非零**的定理、恒等式或构造。P、W、$1\times2$、type II 和各种混合形式，目前都没有这种非零性输入。
   - 多点 P 还缺合法点列，以及实际域扩张和全部算术高的代价；type II 和尾项相消还缺可验证的非零形式和余项控制；B-3 的有理尺度还缺 π 取值公式。
   - 测度和零点估计原文仍未核。核实它们可以确定工具的适用范围，但**未证明能单独解决问题**。连分数增长或对数尺度的 π 专属结论也是缺失输入；这些条件是 P1 的充分条件，不是已证事实。
2. **不再当作主攻目标的类别 3 改写**：sup 读法下的“∀ρ $\mathsf S_\rho$”；T1、T2、T2′（T3 在 $m\ge2$ 时依赖未核测度）；对所有 $(a,b)$ 的 (R10.2)；$D_j(B)$ 和阶乘判据，以及 P1 已有的等价形式。只有新的证明输入才有意义；换一种写法，或者直接假设小且非零的值，都不算进展。
3. **值得重启的条件**：至少出现一项**可独立核实**的新定理、精确恒等式或显式构造，并能说明如何使用 π 专属信息和绕过相应障碍。例如：
   - 联系 $e$ 与 $\pi$，并证明相关取值非零的定理或恒等式；
   - 合法的多点或 type II 构造，同时给出整性或域代价、余项，以及无条件的非零性证明；
   - 足以推出 P1 的 π 连分数结论，或前提能够核实、并能作用于具体混合函数的新定理。

   单独核实一个更强的 $e$ 测度，只能触发对相关记录的复核，不能自动立路线。**只再调整参数、增加有限计算、扩大 $\mathsf S_\rho$ 的枚举、压低次数而不证明 $B\ne0$，或把判据换一种等价写法，都不算重启条件。**
4. **结束方式**：第 3 轮已用完。复审若仍发现问题，只记录剩余缺口，停止逐条修补，**不开第 4 轮**。

### R10.11 最终审计记录（2026-11-29 总控；只记录审计结论，没有新增推导）

> **总状态：ROUTE: UNRESOLVED。没有候选拿到通行证，没有立节点，瓶颈标记仍在 R9-V1（`L2_AUDITED`，状态不变）。** 三轮修订已用完，不再逐条修补。下面是剩余问题，不是待办修订。
> **没有证明 $e+\pi$ 有理或无理，也没有推出 P1；$e+\pi$ 仍是公开问题。这不是不可能定理，也不表示更接近证明。**

**A. R10.10 的最终审计：`MINOR_FIX`，不是 PASSED_L2**（`experiments/R10/audit-r1010/returned_report.md`；待审材料 sha256 以 `954c67a9265ae6c3` 开头）。第 1 条为 PASSED_L2，第 2–7 条为 MINOR_FIX。送审的上一轮审计意见中，第 1、3、7、8、10–12 项为 PASSED_L2，其余为 MINOR_FIX；反例和结论在所写范围内成立。审计没有发现推翻 UNRESOLVED 或“没有通行证”的反例。这位 skeptic 看过上一轮的问题和推导要点，与其他审计隔离，但**不是盲审**。

**B. $\mathsf S_\rho$ 的最终状态（类别 3）**
- 在 **sup 读法**下（$r>1$ 可取，存在 $F,M,r$，上界取 $b^{m_2}r^{-M}\sup_{|z|=r}|F|$），审计补全了 $e+\pi\ne\rho\Rightarrow\mathsf S_\rho$ 的证明，并且可取 $d=0$。限定 $d=0$ 时，两个方向逐 $\rho$ 等价，都不用 N–W。对一般的 $\mathsf S_\rho$，正向（$\mathsf S_\rho\Rightarrow e+\pi\ne\rho$）仍须满足审计写明的 N–W 条件，其原文未核。因此，“$\forall\rho\,\mathsf S_\rho$”是**类别 3 的等价改写**，其中从一般的 $\mathsf S_\rho$ 推出方向 I 以 N–W 为条件；它没有降低难度。$\forall\rho\,\mathsf S_\rho\Rightarrow$ P1 仍未定。
- 这个证明来自审计意见，不是正式证明稿，也没有形式化。若另要求 $M>L_0$，反向未证；若限定 $r$ 为固定值，只证了 $1<r\le1.01$ 的情形。审计还给出：对其写明的 **$\ell^1$ 上界**，同参数下 $\ell^1$ 的条件推出 sup 的条件；$\ell^1$ 读法下，从 $e+\pi\ne\rho$ 推出 $\mathsf S_\rho$ 仍未定。

**C. 没有再修补的问题（按审计报告的编号）**
1. 第 7 条说的缺口，准确来说是缺少**同时小且非零**的构造：有些族已有 $B\ne0$，难点在于足够小。各条重启条件都须包含余项界；所需输入须是**无条件的**，而且不能是等价改写。只有猜想、只有小值，或只有非零性，都不够。
2. 第 3、6 条没有写全 $\mathsf S_\rho$ 的量词、限制、$\ell^1$ 公式和 $\ell^1\Rightarrow\mathrm{sup}$；常数 $C_0$ 未核，$d\ge1$ 的阈值未定。若多点 P 允许单点集，sup 读法的反向已由 B 节推出；第 3、6 条中的“反向未定”还须写明采用哪种读法，以及是否要求至少两个点。
3. 第 2、6 条中关于 $v_P$ 的结论还须写明 $d\asymp\delta$ 和标准点高代价。目标次数可能小于 $\delta$。D25、D26 也受 $d\asymp\delta$（W 为 $\delta'$）的限制。
4. 第 4 条中的矩形结论须写明按 $\delta\asymp L_0+L_1S_1$ 计算次数代价。$S_1=1$ 且目标 $u=0$ 时，次数只含 $L_0$，审计另行证明仍有冲突；$S_2=1$ 且目标 $v=0$ 时不含 $L_0$，原证明不适用。压低次数的例子须取 $S\to\infty$，并使用 $\mathbb Z[i][\theta]$ 系数。
5. 第 5 条撤回 W 的原证明是对的，但连原结论一起撤回就过头了。审计用 Green 求和给出了 $S\ll Z/\delta'\ll T/K$ 和后续增益的上界，适用范围是 $d\asymp\delta'$ 的主阶 d¹ 模型。$\delta'\to\infty$ 还须用到 $\kappa\ll(\log\log T)/\log T$。这是审计推导，不是正式证明，也不能推广到压低次数或其他模型。
6. 第 5 条的方程数须限定 $\sigma,\alpha\in\mathbb Q$，否则还须计入域次数。所列公式给出的是形式方程数；独立方程至多有这么多。
7. 第 7 条中的 $D_j(B)$、(R10.2) 和 $F(N)$ 各项，须注明这次审计没有核对。
8. 审计反例的增益界须限定为 $r\ge(1+\sqrt{17})/4$，更小的 $r$ 须减小常数；大小平衡还须满足 $\log M\ll A\cdot P\log P$。B 节采用的是补全后的证明，不是上一轮的简要推导。

以上问题只需补充前提、限定或更正文字，没有改变总状态。理想化反例只推翻相应的排除理由，**不能证明任何路线可行**；$v_P$ 的例子计入公分母后，可能不再成立。

**D. 分析引理稿**：`proofs/R10-lemmas.md` 的最终审计为 `PASSED_L2`，**只适用于** sha256 `098518a4d2cca201f253abc3112f1b67efe6343c29ec40eb07e1089e9a74cfca`（`experiments/R10/audit-lemmas4/returned_report.md`）。
- 它不是节点，没有形式化，也不支持任何节点升级。稿子中“没有通过审计”的旧文字没有改，是为了保持审计时的版本；修改该文件后，不得继续引用这次裁决。
- T1、T2 的前提存在性分别等价于方向 I 和 P1（T2 固定 $0<\varepsilon<1$），都属于**类别 3**。R10-G 第 3 点没有证明非零性。GAP-1（没有核对 E-函数的文献定义）仍在，只影响能否称 $F$ 为文献意义上的 E-函数。文献、新颖性和 CDT 定义都未核对。
- 总控把主要陈述与 R10 各节对照过，没有发现冲突；这不是独立审计。

**E. 其他未核或未审内容**：除上述内容外，R10.0–R10.7、R10.8 第 5–10 条及路线文件中的其他陈述，没有全部经过独立审计；审计只覆盖各报告列出的范围。文献核查的定理内容都是转述。N–W、Waldschmidt 1978 Cor. 3.9、零点估计、CDT 等原文未核对；脚本都属类别 4。具体范围和过程见 `logs/ledger/ledger-R10.jsonl` 及各审计报告。

**F. 停止与重启**：本轮在这里停止。不因为再调参数、增加有限计算、压低次数而不证明 $B\ne0$，或换一种等价写法，就重新开始。只有出现符合 R10.10 第 7 条、并按 C.1 补充限制后的**可独立核实**的新定理、精确恒等式或显式构造，才重新检查通行证。核实更强的 $e$ 测度只触发复核，不自动立路线。

## R11 主轨检索记录（2026-11-29，总控；依据 PROBLEM.md §0–§4 和 R10.11 F 节）

> **结论：ROUTE: NONE，只适用于本轮检查的候选；独立审计为 `MINOR_FIX`。** 没有候选通过筛选，没有立节点，瓶颈标记仍在 R9-V1。**没有证明 $e+\pi$ 有理或无理，也没有推出 P1；这不是不可能定理。** R10 的总状态 `UNRESOLVED` 不变；R11 没有重新审查 R10 未排除的情形。
> 本节由总控整理审计结论，没有新增推导。[SK11] 指本轮 skeptic 的推导，**没有经过第二次审计，也没有形式化**。

### R11.1 过程和材料
- **独立构思和筛选**：`experiments/R11/candidates.md`（sha256 以 `0630d01b9274c0fd` 开头）。strategist 没有参与过 R10；11 条独立思路在读障碍文件之前写好，读后又加了 4 条。总控核对过，冻结部分的哈希与记录一致，但哈希不能证明写作时没有受到影响；自动附带的项目记录事先已被看到。
- **筛选标准**（派发 strategist 时给出，送审材料没有写出，审计员无法核对 G4、G5）：G1，用具体的定理、恒等式或构造联系 e 和 π，并写明是已证还是猜想；G2，论证使用 π 的专属信息，换成 r−e 或相应对照后不能照样成立；G3，结果足够小，并有独立于结论的非零理由，或给出另一种不等价于结论的矛盾；G4，不重复旧障碍和死路，不靠调参数、等价改写、猜想、未审预印本或有限计算；G5，有精确命题、可以推出方向 I 的完整推理、反例测试和 Toy Model。依次检查，在第一处失效就停止。
- **审计**：`experiments/R11/audit-candidates/returned_report.md`，`MINOR_FIX`。第一次审计因用量上限中断，没有裁决或留下文件；同一 skeptic 恢复后全部重做。它看过候选的推理，所以不是盲审；材料本身也写明 ROUTE: NONE。4 个脚本由总控复跑，输出逐字节一致（类别 4）；I1、N3、N4 和 ℚ[x] 判据没有脚本。
- **新输入检索**：`research/r11_new_inputs_20261129.md`。没有条目被评为“可能满足”R10.11 F 节和 C.1；其中 N8 因公式没有读到，标为“无法判断”。这只是**负搜索**，定理陈述都没有核对原文，检索和勘误核查也没有达到项目标准。为避免影响审计，这份报告没有交给 skeptic。

### R11.2 筛选结果（第一处失效）
以下 N1–N4 指 `candidates.md` 中的编号，**不是**文献报告中的 N1–N10。

| 编号 | 失效位置 |
|---|---|
| I1 高次二元多项式 | G1：没有构造；其存在性与方向 I 等价（类别 3）。从存在性推出方向 I，需要 e 的测度；$d\ge2$ 的测度未核，$d=1$ 可以用引理 0 |
| I2 Touchard 级数 | G3：没有得到小且非零的结果；固定 r 时，所需的存在性仍与否定所得关系等价。失败的只是所列标准估计 |
| I3 模 S 变换；I7 小超越次数 | G3：分别与 D14/B18、D4/B16 相近。相关下界未核，只能说“未核到所需的下界” |
| I4 Stirling | G3：没有可用的大小估计，也没有非零理由 |
| I5 E/Э 值 | G3：否定所得等式只是等价改写（该公式要求 $r>e$） |
| I6 混合全纯界 | G1：没有准确的混合界。即使有，所用函数仍有 $n!$ 分母（D24） |
| I8 多 realization | G1：依赖指数周期猜想型输入（类别 2） |
| I9 计点 | G3：只排除所列曲线 |
| I10 留数 | G3：清分母后的非零值不会趋于 0（D15） |
| I11 方向 R 的证书 | G1：没有给出 $a/b$ 或恒等式；只排除所列超几何证书，且用到未核的相似类分解结论 |
| N1 CM 周期 | G3：所考虑的超越次数路线没有核到所需的下界 3；假设方向 R 时，已知上下界都是 2，其中下界依赖未核的 Chudnovsky 定理 |
| N2 正权公共积分 | G3：非零性可证，但没有使它变小的构造；见 R11.3 |
| N3 e 的测度迁移 | G2：对 $r-e$ 同样成立 |
| N4 分圆层 | G3：没有使用 e 的专属信息，也没有矛盾 |

审计另外检查了 N2 的双多项式版、N1、I6 和一个 Poisson 求和恒等式，都没有通过五关。Poisson 恒等式只是等价改写（类别 3）。

### R11.3 N2（正权公共积分）的限定结论（[SK11]）
- **恒等式和条件**：设 $P\in\mathbb Z[x]$，$\deg P=n\ge2$，$u=\operatorname{Re}P(i)$，$v=\operatorname{Im}P(i)$，$A$ 是 $\int_0^1Pe^x\,dx$ 中 e 的系数。若 $v=0$、$A=u$，则
  $$\Lambda(P)=\int_0^1P(x)\Bigl(e^x+\frac4{1+x^2}\Bigr)dx$$
  中 e 和 π 的系数相等。若再有 $P\ge0$（在 $[0,1]$ 上）且 $P\not\equiv0$，则 $\Lambda(P)>0$。满足这些条件的非零 $P$ 至少有 $\deg P\ge3$（审计：$n=1,2$ 无解）。若把常数 $P$ 也列入（此时条件自动成立），它只适用于 $d_{n+1}$ 的界。
- **排除范围**：审计证明 $\Lambda(P)\ge3s_0^{-n}/(n+1)^2$，$s_0\approx2.37684$。因此 $d_{n+1}\Lambda(P)\ge3$；对每个 $n\ge3$，$d_{n-1}\Lambda(P)\ge1/290$，且随 $n\to\infty$ 趋于 ∞。所以，用 $d_{n+1}$ 或 $d_{n-1}$ 清分母，都不能使结果趋于 0；更一般地，任何至少为 $n^2s_0^n$ 的固定正倍数的乘子也不行。相对于 $d_{n-1}$ 须节省约 $e^{0.134n}$ 的说法还用到素数定理，原文未核。脚本用区间算术核对了常数和 $1/290$，其余有限检查只属类别 4；渐近结论来自推导。
- **没有排除的情形**：
  - 更小的乘子（包括实际最小公分母）以及其他权函数或高维积分。只允许正整数乘子时，是否存在趋于 0 的序列**未定**。
  - 若允许约去公因子（本原乘子），问题清分母后与 $P\in\mathbb Q[x]$ 的版本等价，后者的存在性 ⇔ 对一切 $s\in\mathbb Q\setminus(2/e,4)$，$\pi-se\notin\mathbb Q$。P1 推出它，它推出方向 I（$s=-1$），但它与方向 I 是否等价**未定**。所以，若排除了所有这样的构造，就会**否定 P1**；这些条件也不能当作较弱的输入。
  - 若 P 变号或只在部分区间为正，就失去了这里的非零理由，所列论证只剩下 sup 下界。审计指出，某些固定正权仍可得到积分下界，但清分母代价须重新计算；退化权和高维情形不适用。
- **这是限定范围的排除，不是对正权积分的一般不可能定理，也没有判断新颖性。** 构造整系数多项式的相关文献未核对。以 D28 记录。

### R11.4 C11 和 MI
- **C11**（$\tilde G(z)=\exp(-i((z-1)e^z+1))$，$\tilde G(1)=e^{-i}$）：审计给出了系数、方程、取值和代数无关性的推导。它只说明：同时适用于 C11 和 $g(z)=\exp(-i(e^z-1))$、且结论为“值不在 $\mathbb Q(i)^*\exp(\mathbb Q(i))$ 中”的论证会在 C11 上出错。增长的可比范围以审计报告为准；两个函数的 $\log M(r)$ 增长不同。它不排除使用 g 的具体增长或算术性质、$\alpha=-1$ 以及 $g(0)=1$ 的论证，也不排除利用 $h(1)=e-1$ 的论证。**C11 没有排除整条 Touchard 路线**，也不替代 B30。
- **MI**（对一切 $\alpha\in\mathbb Q(i)^*$、$\beta\in\mathbb Q(i)$，$g(1)\ne\alpha e^\beta$）：它**等价于** $e\notin\mathbb Q+\Theta$，$\Theta=\{\theta\in\mathbb R:e^{i\theta}\in\mathbb Q(i)\}$，这个等价属于**类别 3**。取 **$\theta=-\pi$** 得方向 I（$\theta=\pi$ 对应 $e-\pi\notin\mathbb Q$，原稿写反）。以未证的 MI 推出方向 I 属于**类别 2**，反向未定；MI 与 P1 的关系也未知。它没有绕过 B1，不是主攻目标。$\Theta\cap\mathbb Q\pi=\frac\pi2\mathbb Z$。

### R11.5 停止与重启
- 本轮在这里停止。最需要的仍是：联系 e 和 π，并能在**适当清分母后给出足够小且可证非零结果**的已证定理、恒等式或显式构造；也可以是不靠小值、但能独立推出矛盾的同类输入。
- **R10.11 F 节和 C.1 的重启条件仍未满足。** N2 还缺更小的清分母乘子，以及与它配套的小值构造，单独节省分母还不够。文献报告中的 N5（Diaz 的测度）读到原文后，只触发对相关测度记录的复核。N8 的公式读到后，只用于判断它是否适用。文献报告中 N1 的递推只是把两个逼近拼在一起；即使复算通过，也不会单独触发重启。
- 重新检查前，应补完本轮未达标的文献检索和勘误核查。没有新输入时，不再为了得到候选而重复筛选。

## 变更记录
- 2026-11-27：初版（R6 bootstrap，总控整理既有结果；不含新数学）。
- 2026-11-27（R6 Step 1 strategist）：新增节点 R6-N1…N4，全部为 `L0_CONJECTURE`；新增 Toy T0/T1/T2、路线 A/B 及其 PASS/NOT-REPEAT 声明；以 R6-N4 替换瓶颈占位说明，全图只保留一个瓶颈标记，并把文件头规则中的字面标记改写为文字描述，避免出现两个标记；N6、N-R0 的依据栏补注 B1/B16 与 D17；新增虚线边语义。本轮判断：没有能绕过 B1 的路线，瓶颈按“失败代价最高”选取，理由见“当前主攻”。
- 2026-11-27（R6 Step 2 总控落盘）：R6-N4 升为 `L1_TESTED`（修正规格下 PASS，类别 4），记录 6 项规格修正；瓶颈标记不变。
- 2026-11-27 R6 旁支 Step 1 strategist：依 PROBLEM.md §4b 开旁支轨。新增 §“R6 旁支轨”（候选去重表、记号、精确陈述、Toy T3/T4、路线 C 及其 PASS/NOT-REPEAT 声明），节点 R6-S1…S6 全部为 `L0_CONJECTURE`；节点表与 mermaid 加入旁支子图（不连 ROOT）。瓶颈标记由 R6-N4 移交 R6-S2，N4 保留 `L1_TESTED`，原理由与原证伪测试移入“历史记录”小节；全图仍只有一个瓶颈标记。去重结论：候选 (a)(b) 已被 Paper 2 / FullSpectrumDiscrete 等覆盖（作者自报 Lean，未复跑），记为 D18，只保留对账节点 S6。R6-N1、N2 降为低优先级。新颖性只做本地负搜索，未做外部检索。
- 2026-11-27（R6 旁支 Step 2 总控落盘）：R6-S2 升为 `L1_TESTED`；记录 M1–M4 与 $m^*\ge1/2$ 的结构性发现。
- 2026-11-27 R6 旁支 Step 4：按审计 M2 定义规范标签；仅定义精确化，不改其余内容。R6-S1 陈述新增定义 $r_k=r_k(\beta):=\operatorname{round}(K\,y_{n_k+1})\bmod K$（平局任取最近整数，结论对任何取法成立；与 proofs/R6-S2.md §0.4 I1、§5.2 一致），(b)(c)(d) 改为引用规范标签，节点表 R6-S1 摘要同步改为“规范标签”。R6-S2 陈述不含“标签”，未改。假设、量词、常数与其余结论均未动；S1 仍为 `L0_CONJECTURE`。proofs/R6-S2.md §0.2 的逐字抄录需由 prover 同步。
- 2026-11-27（R6 旁支 Step 4 总控落盘）：新增节点 R6-S7（由 prover 提出，经隔离审计两轮），状态 `L2_AUDITED`；推论 $c^*\ge1/2$ 以 R6-S2 为条件（类别 2）。派发 formalizer。
- 2026-11-27（总控）：R6-S7 升为 `L3_FORMALIZED`。推论 3（$c^*\ge1/2$）以 R6-S2 为条件，没有形式化。
- 2026-11-27（R6 旁支 Step 4 后 strategist 路线重构）：R6-S2 第 1 版证明稿 4 次审计均为 MINOR_FIX，3 轮修补用尽。决定采用范围重构（方案 a），不拆分节点；新增 §“R6-S2 路线重构”（诊断、D-1 至 D-5、不选 (b) 的理由、检查点 2 判断、没做到什么）。陈述精确化两处：§S.1 块 Hurwitz 数条目的大指标改为按位置定义 $n_k:=N+(k-1)(\ell+1)$，并写明 $N\ge0$、$a_0\in\mathbb Z$、$a_1,\dots,a_N\ge1$（原证明稿 I3）；S1(d) 明确 $(r_k)_{k\ge0}$、$r_0$ 属于给定数据、$(\tau_k)_{k\ge1}$（第 3 轮复审 n3）。两处都是把唯一合理读法写进陈述，未放宽假设、量词、常数或结论。节点表 R6-S1、R6-S2 状态栏加注；状态值不变（S1 `L0_CONJECTURE`，S2 `L1_TESTED`），瓶颈标记不动。判断：本次不计入人工检查点 2（非数学障碍），不追加 BARRIERS；DEAD_ENDS 追加流程记录 D19。
- 2026-11-27（总控）：R6-S1、R6-S2 升为 `L2_AUDITED`（v2 审计 PASSED_L2）；触发人工检查点 3。
- 2026-11-27（总控）：R6-S1、R6-S2 升为 `L3_FORMALIZED`（CI 运行 46110437346；PR #8 已合并为 c76ed08）。块 Hurwitz 类上 $c^*\ge1/2$ 现为 L3，由 R6-S2 与 R6-S7 两者合并得到。
- 2026-11-28（R7 Step 1 strategist）：
  - 主轨复核：没有新信息绕过 B1，主轨继续暂停，未提出主轨路线。
  - 新增 §“R7 旁支轨”（主轨复核、R6 旁支节点对账、记号补充、精确陈述、Toy T5/T6、路线 D 及其 PASS/NOT-REPEAT 声明）。新增节点 R7-T1…T7，全部为 `L0_CONJECTURE`；节点表与 mermaid 加入 R7 子图（不连 ROOT）。
  - 瓶颈标记由 R6-S2 移交 R7-T1（间隙猜想 $\nu\ge2/3$），全图仍只有一个瓶颈标记。R6-S2 的原选择理由与原证伪测试移入“历史记录：R6-S2 主攻”小节，原文未改。
  - R6 各节点状态未改。R7.1 中注明：R6-S4 的字面问题已被 R6-S7 否定回答，是否改状态由总控决定。
  - BARRIERS 追加 B23（新颖性：Perron/非齐次 Lagrange 型结构）、B24（单指标论证天花板，以及有限搜索不能判定下确界）。DEAD_ENDS 未改。
  - 本轮没有做任何数值计算；文中数值都抄自 `experiments/R6-S2/` 的已有输出文件。
- 2026-11-28（总控）：R6-S4 标 `REFUTED`（被 R6-S7 否定）；R7 Step 1 完成，瓶颈为 R7-T1。
- 2026-11-28（总控）：R7-T1 升为 `L1_TESTED`（类别 4）；最小值更新为 $255/367$；记录 6 项规格更正。
- 2026-11-28（总控）：R7-T1 升为 `L2_AUDITED`（首审 PASSED_L2），触发人工检查点 3；边 R7-T3→R7-T1 改为虚线；Colab 搜索在 2/250 处停止，记为未完成。
- 2026-11-29（总控）：R7-T1 升为 `L3_FORMALIZED`（CI 46243212499，PR #12）；记录第一轮文献核查。B21、B23 仍未清。
- 2026-11-29 R8 Step 1 strategist：
  - 主轨复核：没有触及 B1 的新信息，主轨继续暂停，未提出主轨路线。
  - 新增 §“R8 旁支轨”（剩余 R7 节点评估、记号、精确陈述、候选常数、Toy T7/T8、路线 E 及其 PASS/NOT-REPEAT 声明），新增节点 R8-U0…U10，全部为 `L0_CONJECTURE`；节点表和 mermaid 加入 R8 子图（不连 ROOT）。
  - 瓶颈标记由 R7-T1 移交 R8-U5（一切无理数 $c^*\ge1/\sqrt3$），全图仍只有一个瓶颈标记。R7-T1 的原选择理由与原证伪测试移入“历史记录：R7-T1 主攻”，文字未改；只有节点表和 R7.3 中的“当前瓶颈”标签改为已移交，陈述、状态和类别都未改。proofs/R7-T1.md 中逐字抄录的标签没有同步修改。
  - 1/3 线索立为前置引理 U1（常数改进），没有选作瓶颈。U4（$\sqrt3$ 的候选取值）、U9 和 U5 的启发都是未审的符号推导；U4(a) 若核验通过，“$\kappa_*\ge2/3$”即为假，因此没有为它立节点。
  - Akiyama–Kaneko 换算立为独立的条件节点 U8，U5 不依赖它。
  - BARRIERS 追加 B25–B27；DEAD_ENDS 未改。没有做数值计算，没有做外部检索，没有引入新书目；新颖性范围沿用第一轮检索报告。
- 2026-11-29（总控）：R8-U5、R8-U3 升为 `L1_TESTED`（类别 4 / 待正式证明）；记录规格更正 F1–F3；P3 结论未审计，不得引用。
- 2026-11-29（总控）：R8-U4 的 (a) 部分通过审计（PASSED_L2），得 $\kappa_*\le c^*(\sqrt3)\le1/\sqrt3$；节点整体仍为 L0，等 U5 的审计结果。新增 DEAD_ENDS D21。
- 2026-11-29（总控）：R8-U5 升为 `L2_AUDITED`（首审 PASSED_L2；步 6 不算完全盲审，已记录），R8-U4 升为 `L2_AUDITED`；合并得 $\kappa_*=1/\sqrt3$（L2）。触发人工检查点 3。
- 2026-11-29（总控）：R8-U4、R8-U5 升为 `L3_FORMALIZED`（CI 46258792789，PR #14）；记录 AK 推论 4.2 的先例（换算未审）和 Stewart 1981 的文献缺口。
- 2026-11-29 R9 Step 1 strategist：
  - 范围只有 AK 推论 4.2 与 $c^*(\sqrt3)$ 的换算。新增 §“R9 旁支轨”、节点 R9-V1（不依赖 AK 的换算）和 R9-V2（以 H_AK 为条件，类别 2），都是 `L0_CONJECTURE`；节点表和 mermaid 已同步，不连 ROOT。没有立 R9-V3，理由见 §R9.4。
  - V1 的正式陈述（§R9.1）与推导思路（§R9.2）分开；审计时只给前者和证明稿。
  - 瓶颈标记由 R8-U5 移交 R9-V1，全图仍只有一个。R8-U5 保持 `L3_FORMALIZED`，文献归属未定。原选择理由与原证伪测试移入“历史记录：R8-U5 主攻”，文字未改。节点表和 §R8.3 中，只把 U5 的“当前瓶颈”标签改为已移交；proofs/R8-U5.md 中逐字抄录的标签没有同步修改。
  - R8-U4、U6、U8、U9 的陈述和状态未改。U4 在节点表中的类别改为“建议 5”，并注明换算未审计、AK 原文未人工核对；U5 仍只写“候选（需文献核查）”。备注集中写在 §R9.5，没有写入 §R8.3，避免与证明稿的逐字抄录不一致。
  - **发现的不一致**（没有静默覆盖，§R9.5 逐条说明处理方式）：
    - U4 的旧标签和“没有做外部检索”；U6 与 §R8.4 的“没有推导依据”；U8 审计清单中的取等出处；U9 漏掉 $(3+\sqrt5)/2$，以及开放问题“未核到”；
    - “R8 形式化与文献核查”把取等和“次小值”都归给推论 4.2。按转述，取等来自定理 4.1，而 $2\sqrt3/5$ 能否取到不由推论 4.2 给出。R8 报告 §2.2、§6 也把取等归给推论 4.2；报告未改；
    - §R8.6 的 PASS(B21)、PASS(B23) 没有反映第二轮检索和未审的换算；边中没有 U5→U4；BARRIERS 的 B23 仍把 Pinner 与 Paudel–Pinner 列为“未打开”；DEAD_ENDS 的 D21 仍写“未形式化”；R7 报告漏掉了推论 4.2。
  - BARRIERS：只为 B21、B23 追加说明，两条都**未清**。DEAD_ENDS、research/、论文稿和 proofs/ 都没有改。没有写证明，没有做数值计算，没有联网，也没有引入新书目。
- 2026-11-29（总控）：更正“AK 给出次小值”等过头的说法；V1 的纯陈述逐字另存为 proofs/R9-V1-statement.md，供隔离审计使用。
- 2026-11-29（总控）：补做 S1 后，R9-V1 升为 `L1_TESTED`（类别 4）；记录规格更正 S2–S6。
- 2026-11-29（总控）：R9-V1 第 1 次审计为 MINOR_FIX（只需改依赖说明）；记录总控检查清单泄露路线，仍不算完全盲审。
- 2026-11-29（总控）：R9-V1 第 2 次审计为 PASSED_L2，升为 `L2_AUDITED`（建议类别 3），触发人工检查点 3；R9-V2 仍为 L0，B21、B23 未清。
- 2026-11-29（总控）：用户选择更新论文。论文修订稿的隔离审计为 MINOR_FIX，没有发现证明漏洞，10 处文字需改；第 1/3 轮修补已做，待复审。
- 2026-11-29（总控）：论文第 1 轮修补的复审为 MINOR_FIX，没有发现数学问题；第 2/3 轮逐字采用复审员的文字。论文仍为 `PAPER_DRAFT`，没有取得 PASSED_L2。
- 2026-11-29 R10 Step 1 strategist（主轨）：新增 §“R10 主轨复核”，逐项检查 trial notes 情形 A、B、C，R-H，Paper 1 的两节，以及记录以外的思路。没有候选拿到通行证，没有立节点；瓶颈标记仍在 R9-V1（`L2_AUDITED`），节点表、边和旧文字都没有改。BARRIERS 追加 B28、B29，DEAD_ENDS 追加 D22–D24；引理 R10-A、R10-G、R10-H 和 C-3 的推导都待 skeptic 复核。没有做数值计算，没有联网，没有引入新书目；Brownawell/Waldschmidt 的条件结果转引自 Paper 1，原文未核。
- 2026-11-29 R10 第 1 轮修订 strategist：回应 MAJOR_GAP。原文保留，只加标注；新增 §R10.8，补充 T2′、T3 和候选 P、W，更正 B-1、B-3、T1、$B=0$、量词和引理适用范围，并加入 R10-A′、R10-P、R10-W。没有候选拿到通行证，但仍有情形没有完整的失效理由，所以路线判断由 NONE 改为 **UNRESOLVED**。没有立节点，瓶颈标记未移动；新增 B30、D25、D26，B28、B29、D22–D24 加更正标注。全部推导待 skeptic 复核；没有做数值计算，没有联网。
- 2026-11-29 R10 第 2 轮修订 strategist：回应 R10.8 审计的 REFUTED。接受 6 个问题，撤回多点 P 和低阶 W 的排除；用 d² 型测度（转述，未核原文）重算单点 P、多点 P 和低阶 W；检查点列、非零性和两类对 π 有特殊要求的新方向；采用 R10-G 的新表述，并列出缺口表。新增 §R10.9 和 D27；B14、B30、D24–D26 只加说明和标注。没有通行证，没有立节点，瓶颈未移动；路线仍为 **UNRESOLVED**。全部推导待 skeptic 复核；没有做数值计算，没有联网。
- 2026-11-29 R10 第 3 轮修订（最后一轮）strategist：回应 R10.9 审计的 REFUTED。只撤回、收窄和更正表述，没有新增估计、构造、路线、Bk 或 Dn。sup 读法下，“∀ρ $\mathsf S_\rho$”归类别 3（反向为 skeptic 推导，未经第二次审计）；P、W、多点、$v_P$ 和 D25–D27 的参数结论只在明确的前提下保留。路线仍为 **UNRESOLVED**，没有通行证，瓶颈未移动；R10.10 取代 R10.8、R10.9 中冲突的内容，不再开第 4 轮。
- 2026-11-29（总控）：记录 R10 最终审计（§R10.11）：R10.10 为 MINOR_FIX，剩余问题不再修补；ROUTE: UNRESOLVED，没有立节点，瓶颈标记未移动；sup 读法下的 $\mathsf S_\rho$ 为类别 3（从一般的 $\mathsf S_\rho$ 推出 $e+\pi\ne\rho$ 以 N–W 为条件）。`proofs/R10-lemmas.md` 的 PASSED_L2 只适用于所记哈希。没有新增推导或数值计算。
- 2026-11-29（总控）：新增 §“R11 主轨检索记录”。15 条候选都没有过关（ROUTE: NONE，审计为 MINOR_FIX），新输入检索没有找到“可能满足”的条目（负搜索），重启条件未满足；没有立节点，瓶颈标记未移动。N2 的限定排除记为 D28（[SK11]，未经第二次审计）。
- 2026-11-30（总控 R12）：部署 open-math-research-skills v3.3.0（原布局保留，tests 10 OK）并清理误放碎片；运行 11 智能体深挖工作流（6 survey + 3 attacks + critic + final，158 tool uses，0 errors），全量返回存档于 research/r12_workflow_full.json，汇总见 research/r12_deep_dive_summary.md，账本 logs/ledger/ledger-R12.jsonl。结论：Paper 1 未证 e+π 有理/无理；主轨 ROUTE: NONE（R10 UNRESOLVED、R11 CLOSED_NONE 不变）；瓶颈不变（主轨 B1，旁支标记 R9-V1 L2）。没有新增 Bk/Dn，没有升级/降级任何节点，没有立新节点；本轮无新增推导、无新计算、无联网新检索、无复跑。
