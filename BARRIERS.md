# BARRIERS：$e+\pi$ 有理性问题的根本障碍

> 由 strategist 维护，总控每轮落盘。**每条新策略都必须写明它绕过了哪一条 Bk、怎样绕过**（CLAUDE.md 硬门禁 2）。只能追加；作废的条目标 `[SUPERSEDED by Bk]`，不删除。
> 初版（2026-11-27）从仓库既有记录整理而来：logs/evidence/Q-R1-04.md（9 条路线）、Paper 1 §obstructions / §feasibility、logs/CAMPAIGN_SUMMARY.md。

| 编号 | 障碍 | 精确内容 | 被它挡住的路线 | 来源 |
|---|---|---|---|---|
| B1 | **e–π 关系空白** | 现有已证定理（Lindemann–Weierstrass、Baker、Nesterenko、Siegel–Shidlovskii）都不控制 $e$ 与 $\pi$ 之间的代数关系，“$e+\pi\in\mathbb Q$”恰好落在这块空白里 | 几乎全部；Nesterenko 矛盾挖掘的 7 条路径 | Paper 1 §feasibility；Q-R1-04 #4 |
| B2 | **指数位置错配** | Hermite–Lindemann 需要“代数点处的指数”。从 $e^{iS}=-e^{ie}$ 出发，右边指数 $ie$ 是超越数，定理不提供任何信息 | LW / Hermite–Lindemann | Paper 1 Route C；Q-R1-04 #1 |
| B3 | **$e$ 不是已知的代数对数** | Baker 理论处理 $\beta_0+\sum\beta_j\log\alpha_j$（$\alpha_j,\beta_j$ 代数）；$e=\log\alpha$ 等价于 $e^e$ 代数，而这本身是公开问题 | Baker 线性型 | Paper 1 Route C；Q-R1-04 #2 |
| B4 | **E-函数值缺口** | 没有已知的 E-函数在代数点取值 $\pi$；$\pi\notin\mathbf E$ 是猜想 | Siegel–Shidlovskii；E/G 条件链 | Q-R1-04 #3；Paper 1 §expected-false |
| B5 | **核函数缺口（Niven 型）** | 端点整性对任意有理端点 $a/b$ 都成立，但没有在 $e+\pi$ 处为零、且导数算术可控的核：$\sin(e+\pi)=-\sin e\ne0$；改用 $\sin(\pi x/\alpha)$ 会引入 $(1+e/\pi)^2$ 的幂，整性崩溃 | Niven / Beukers 积分 | Paper 1 Route B |
| B6 | **方向错误（上界 vs 下界）** | Niven/Beukers 型积分给出无理性证明或逼近**上**界（积分趋于 0）；P1 路线需要的是沿稀疏子列的**下**界 | 积分正性 | Paper 1 §feasibility “Integral positivity” |
| B7 | **联合逼近缺口** | 直接组合 $e$ 与 $\pi$ 的收敛分数，三角不等式误差上界 $\ge2$；没有耦合的 Padé 系统，也没有非零性和分母估计 | 联合 Padé；Route D | Paper 1 Route D；Q-R1-04 #5 |
| B8 | [SUPERSEDED by B13] **$Q_j$ 递推的常数天花板** | 沿 $e$ 的 $Q_j$ 递推，对 $z\notin\mathcal L$ 只能保证 $\limsup j\lVert Q_jz\rVert\ge1/4$，而且 1/4 尖锐可达（THM-0005）；只用该递推的论证无法给出更多。要排除 $\pi\in\mathcal L$ 型关系，需要一个关于 $\pi$ 的子列分布事实（例如 $\{n!\pi\}$ 或 $\lVert BQ_j\pi\rVert$ 的下界），而这类事实与 $\{(3/2)^n\}$ 同难度 | Q_j 稀疏 limsup 路线；阶乘窗口路线 | THM-0005；Paper 1 Route A；Q-R1-04 #7 |
| B9 | [SUPERSEDED by B14] **无理性测度类型不对** | $\mu(\pi)$ 的上界（以及未核实的 $\mu(\pi)=2$）控制的是**所有**分母上的最坏情况，非有效，给不出 B8 所需的子列下界 | 测度路线；$\operatorname{irr}(\pi)>2$；Flint Hills | Paper 1 §feasibility、§conclusion |
| B10 | **等价改写不降难度** | P1 $\iff$ $\{1,e,\pi\}$ 线性无关（THM-0001）、阶乘–Cantor 判据、格 / Minkowski 重述，都只是换坐标 | 格方法；判据形式化 | Q-R1-04 #8；THM-0001 |
| B11 | **方向 R 与猜想冲突** | Schanuel 猜想 ⇒ $e,\pi$ 代数无关 ⇒ $e+\pi$ 超越。方向 R 的证明必须否证 Schanuel 猜想；任何“构造 $a/b$”的尝试都必须先过有限排除（类别 4）的数值门槛 | 方向 R 的一切构造 | PROBLEM.md §0（类别 2 推理） |
| B12 | [SUPERSEDED by B15] **预期为假的必要条件不能当攻击路线** | $\operatorname{irr}(\pi)>2$、Flint Hills 级数发散、$\pi\in S$ 都预期为**假**，沿它们推进不会产生矛盾 | 这三条“充分条件”路线 | Paper 1 §conclusion |

## R6 Step 1 strategist 复核追加（2026-11-27）

**复核结论**：B1–B7、B10、B11 无实质错误，保留原文。B4 可再补一句对偶形式（$e\notin\mathbf G$ 同样足以推出结论，同样未证），已并入 B16 的迁移表，不单独作废 B4。B8、B9、B12 各有一处错误或歧义，已标 `[SUPERSEDED]`，修正版为 B13–B15。B16–B19 是新增的遗漏障碍。

凡标“strategist 推导”的内容，都是纸面分析，**未经 skeptic 审核**；凡标“Paper 1 自报”的 Lean 结论，本轮**未复跑**（AGENTS.md §5）。

| 编号 | 障碍 | 精确内容 | 被它挡住的路线 | 来源 |
|---|---|---|---|---|
| B13 | **$Q_j$ 尺度的 π 专属下界缺失**（修正 B8） | 由 THM-0003（K2），对任意 $z$：$z\notin\mathcal L\iff j\lVert Q_jz\rVert\not\to0\iff\limsup_j j\lVert Q_jz\rVert\ge1/4$；THM-0005 说明 1/4 尖锐可达。配合 prop:rational-span，P1 $\iff\forall B\ge1\ \exists c_B>0$：$\lVert BQ_j\pi\rVert\ge c_B/j$ 对无穷多 $j$ 成立。这是**等价改写（类别 3）**，不是降难度。要证它，必须提供一个关于 π 在稀疏尺度 $BQ_j$ 上的下界事实，而这类事实对 π 全部未知。**B8 的两处修正**：(a) 阶乘窗口 $\{n!\pi\}$ 只针对斜率 $-1$（即 $e+\pi\notin\mathbb Q$，Paper 1 thm:factorial-quantization 取 $k=1$），不针对整个 $\mathcal L$ 或 P1；(b) “与 $\{(3/2)^n\}$ 同难度”只是启发式类比（Paper 1 也只这样表述），**并无已证的难度等价**，不得当定理引用 | D7、D9；一切“先证 π 的稀疏下界”路线 | THM-0003/0005；Paper 1 §lean-escape、thm:factorial-quantization；strategist 复核 |
| B14 | **测度信息的尺度错配**（修正 B9） |[见 R10.9 第 8 条更正] 任何形如 $\operatorname{irr}(\pi)\le\mu_0$ 的结论（Paper 1 引 ZZ2020 的 $\mu_0\approx7.1032$；即便是未核实的 $\mu_0=2$）只能给出 $\lVert q\pi\rVert\ge q^{1-\mu_0-\varepsilon}$（$q$ 充分大）。这是 $q$ 的**多项式**衰减；而 B13 要求在 $q=BQ_j$ 处有 $\gg1/j$。由递推 $Q_{j+1}<(4j+3)Q_j$ 且 $Q_j$ 至少指数增长（Paper 1 §lean-escape），$j$ 相对 $\log Q_j$ 只是次线性增长，所以无论 $\mu_0$ 取何值、有效与否，测度型下界都远小于所需量。**B9 的错误**：原文“非有效”被当成障碍的原因。已发表上界是否有效，本条**未核到**，而且与障碍无关；真正的原因是尺度与类型不对。另外，测度结论对 $r-e$ 同样成立（见 B16），本来就无法把 π 与 $\mathbb Q-e$ 分开。对 adaptive strip（Paper 1 thm:adaptive-strip）同理：它需要在指定尺度上有**收敛分数级**质量的 π 逼近，Padé 型 $q^{-\tau}$（$\tau<1$）不够（D16） | 测度路线；$\operatorname{irr}(\pi)$ 上界程序；用 Padé 逼近填 strip（D16） | Paper 1 §feasibility、§lean-escape “three-route survey”、thm:measure-reduction；strategist 推导 |
| B15 | **逻辑方向：预期为真的必要条件驳不倒**（修正 B12） | B12 把 $\operatorname{irr}(\pi)>2$、Flint Hills 级数发散、$\pi\in S$ 称作“预期为假的**必要**条件”，这是**标签方向错误**。正确表述有两种，彼此等价：(i) 它们是方向 I 的**充分**条件，且预期为**假**，所以无法证明；(ii) 等价地，它们的否定（$\operatorname{irr}(\pi)=2$、级数收敛、$\pi\notin S$）是“$e+\pi\in\mathbb Q$”的**必要**条件，且预期为**真**，所以无法被驳倒、导不出矛盾。可用的必要条件必须在导出矛盾的方向上预期为假，例如“π 是 Hurwitz 数”“$\pi\in\mathbf E$”“$e\in\mathbf G$”，但它们都被 B4/B13/B16 挡住。另外，$\pi\in S$ 一支依赖未审预印本 Bertolin2026，属**类别 2** | D12 | Paper 1 §expected-false、§“Surviving targets”；strategist 复核 |
| B16 | **可数集分离 / 迁移障碍** | 方向 I $\iff\pi\notin\mathbb Q-e$；P1 $\iff\pi\notin\mathbb Q+\mathbb Qe$。两者都是可数集。证明必须用到某个性质 $\mathsf P$，满足 $\mathsf P(\pi)$ 为真，且对**每个** $x=r-e$（或 $r+se$）$\mathsf P(x)$ 为假。**迁移检验**：把 π 的每个已证性质搬到 $r-e$ 上看——① $\operatorname{irr}(\pi)\le7.1032$ 对应 $\operatorname{irr}(r-e)=2$，已知为真，无用；② π 超越对应 $r-e$ 超越，已知为真，无用；③ Nesterenko（π、$e^\pi$、$\Gamma(1/4)$ 代数无关）对应“$e,e^e,\Gamma(1/4)$ 代数无关”（Paper 1 prop:nest-transfer），公开且**预期为真**，导不出矛盾；④ $\pi\in\mathbf G$（Paper 1 引 FR2014）对应 $e\in\mathbf G$，公开且**预期为假**（由 $\mathbf E\cap\mathbf G=\overline{\mathbb Q}$ 猜想推出）。④ 是一根“好杠杆”，但被 B4 的对偶挡住：没有任何已知技术能证明某个具体数 $\notin\mathbf G$。另有 EscapeBoundary.lean（Paper 1 自报，未复跑）：把 π 换成 $A/B-e$ 后，递推、取整等通用条件仍然成立，因而这类条件不能单独推出结论 | 一切只输入“通用性”或“测度型”信息的路线；D7、D9、D13 族 | Paper 1 lem:invariance、lem:mue、prop:nest-transfer、§expected-false、§lean-escape；strategist 推导 |
| B17 | **校准障碍：稀疏 / CF 尺度事实只作为“输出”出现** | Toy T1（见 PLAN_GRAPH）：对 $x\in\{e^{\sqrt2},\cos1\}$，Lindemann–Weierstrass 给出 $1,e,x$ 线性无关，再经 THM-0003 推出 $\forall B:\limsup_j j\lVert BQ_jx\rVert\ge1/4$（R6-N2）。可见这类稀疏事实可以作为线性无关定理的**推论**得到。但在项目记录中，我们没有见到哪个非 Hurwitz 型经典常数，其 $Q_j$ 尺度或 CF 尺度事实是**直接**从它自身的解析定义证出来的（**文献负搜索未做**，检索范围仅限本仓库 Paper 1/2 与 logs/evidence）。推论：B8/B13 族路线要成功，就得成为稀疏事实的**新来源**；它们在信息上被 B1 型工具支配。B8 不是本质障碍，只是 B1 的症状 | D7、D9、cor:strip-escape 一族作为“主攻”的资格 | strategist 推导（Toy T1）；THM-0003；LW（经典，本条未核原文页码） |
| B18 | **CM 点障碍（Nesterenko 机制）** | Nesterenko 方法通过 Ramanujan 函数 $P,Q,R$ 在 $q=e^{2\pi i\tau}$ 处的值工作；只有在 CM 点（如 $\tau=i$）这些值才能用 π、$\Gamma(1/4)$ 表示。若要让 $e$ 出现，须取 $q=e^{-1}$，即 $\tau=i/(2\pi)$，这不是 CM 点，此时 $P,Q,R$ 的值是新的未知常数。$E_2$ 的拟模变换把 $q=e^{-1}$ 与 $q'=e^{-4\pi^2}$ 用含 π 的系数联系起来，但假设 $e+\pi\in\mathbb Q$ 只能让这两点联合生成域的超越次数至多降 1；单点下界（每点 $\ge3$，一般 $q$ 形式据通行表述，**原文未核到**）推不出矛盾。要产生矛盾，需要两点联合的下界，其强度接近 Schanuel 型 | D4 的一般 $q$ 推广（D14） | strategist 推导；Paper 1 引 Nesterenko1996（原文未核到） |
| B19 | **乘性分离（留数型指数周期）** | 形如 $\int_{\mathbb R}R(x)e^{iax}\,dx$ 的恒等式（$R\in\overline{\mathbb Q}(x)$，$a\in\overline{\mathbb Q}$；含实轴极点的主值情形同理）由留数定理等于 $2\pi i\sum\operatorname{Res}$，而每个留数都落在 $\overline{\mathbb Q}[e^{ia\beta}]$ 中（$\beta$ 为极点）。所以 π 只作为**整体乘因子**出现，这类恒等式只能约束 $\pi\cdot(\text{指数值})$ 型乘积，不能约束 $e+\pi$ 型加法关系。Paper 1 的 bridge 4（$\int_0^\infty\cos x/(1+x^2)dx=\pi/(2e)$）正是这一类 | D15；bridge-identity 路线的整个留数类 | strategist 推导（留数定理；未审）；Paper 1 §sub:bridges |


## R6 旁支 Step 1 strategist 追加（2026-11-27；旁支轨，PROBLEM.md §4b）

以下障碍只针对旁支路线 C（PLAN_GRAPH §R6 旁支轨），与 ROOT 无关；均为 strategist 纸面分析，未经 skeptic 复核。

| 编号 | 障碍 | 精确内容 | 被它挡住的路线 | 来源 |
|---|---|---|---|---|
| B20 | **有界型解耦失效** | R6-S1 的局部化要求大部分商 $A_k\to\infty$，块词取自固定的有限集。此时大指标处误差 $\ll1/A_k\to0$，块内误差可由有限标签描述。对有界型 α（如黄金比），没有大指标，块与块之间不解耦，$c^*(\alpha)$ 成为一个无限状态问题。块长无界的情形同样不适用。Paper 1 §8 的黄金比常数（`GoldenOrbitRigidity.lean`）研究的泛函与 $\mathcal K_\alpha$ 的关系**未核到** | 把 R6-S2 推广到一切无理 α；用 S2 回答“对一切 α 有 $c^*(\alpha)\ge1$ 吗” | strategist 推导 |
| B21 | **文献先例未核（新颖性障碍）** | Hurwitz 型连分数的非齐次逼近常数已有专门文献：Paper 1 bibitem 列有 Komatsu 1999（J. Théor. Nombres Bordeaux 11, 331–344）等多篇，原文均**未核到**。按 Paper 1 的转述，那里研究的是对所有 $q$ 的 $\liminf$ 型常数 $M(\theta,\phi)$，与本支沿收敛分母的 $\limsup$ 型 KL 常数是否等价或可互推，**未核到**。Stewart 1981 全文同样未取得 | R6-S2、S3、S4 的“类别 1”表述 | Paper 1 §Hurwitz 文献段（行 806–815）；THM-0005 paper_draft 的 Scope 一节 |
| B22 | **具体常数的连分数输入缺失** | $e^{1/m}$、$\tanh(1/m)$、$\tan(1/m)$ 的正则连分数展开在本仓库中没有形式化（本地 grep `EpiFormal/` 未见对应声明；Mathlib 现状**未核到**），原始出处也**未核到**。只有 $e$ 与 $(e-1)/2$ 的展开在仓库中有证明（R5 prop:input 为纸面证明；`FullConvergentSpectrum.lean` 为作者自报 Lean） | R6-S5 的严格证明与 Lean 化（S1/S2 本身不受影响，它们是抽象数字序列定理） | 本地 grep；Paper 1 行 1264 |

## R7 Step 1 strategist 追加（2026-11-28；旁支轨，PROBLEM.md §4b）

以下障碍只针对旁支路线 D（PLAN_GRAPH §R7 旁支轨），与 ROOT 无关。两条都是 strategist 纸面分析，未经 skeptic 复核；书目字段一律**未核到**。B1–B22 均未改动。

| 编号 | 障碍 | 精确内容 | 被它挡住的路线 | 来源 |
|---|---|---|---|---|
| B23 | **新颖性：Perron / 非齐次 Lagrange 型结构** | 按 R7-T3(a)(b)（strategist 推导，未审），块内权重 $\lambda_i(W)=K/(c_ic_i')$ 恰好是 Perron 局部表达式 $[w_i;w_{i-1},\dots]+[0;w_{i+1},\dots]$ 的有限词版本。经典理论中，Lagrange 谱的值就是这一表达式沿 $i$ 取上确界。$m^*(W)$ 则是“模 1 Dirichlet 解群中的非零挠点”上 $\max_i\lambda_i\lVert x_i\rVert$ 的极小值，形态上属于非齐次 Lagrange/Markov 型问题。与之相近、可能已经覆盖 $\nu_{\inf}$、$(w,1,w)$ 族公式或 $m^*\ge1/2$ 的文献方向有：非齐次不定二元二次型的极小值（Barnes–Swinnerton-Dyer 一系，以及 Cusick–Flahive 专著的相关章节；均凭记忆列出，**作者、卷、页与内容全部未核到**），以及 prior_art.md b.2 第 2 条中已定位、但未打开的 Pinner 与 Paudel–Pinner 关于非齐次常数 $\rho(\alpha)$ 的工作。在完成专门检索之前，不能判断 R7 的组合结论是否只是经典结果换了写法 | R7-T1、T2、T5、T7（以及 R6-S7）的类别 1 表述 | strategist 推导（R7-T3）；prior_art.md (b.2) #2、(c) 末条；论文稿 Scope 节“No literature search was made for $m^*(W)\ge1/2$” |
| B24 | **单指标论证的天花板；有限搜索不能判定下确界** | (i) R6-S7 Step 6 只选一个指标 $j$（满足 $c_j\le2\lvert u\rvert<c_{j+1}$），把该处代价下界写成 $\lvert u\rvert/c_j\ge1/2$。论证中没有任何一步排除等号情形 $c_j=2\lvert u\rvert$（strategist 对证明的读法，未审），所以只细化这一个指标的论证，不可能得到高于 1/2 的常数。要改进 1/2（R7-T1），必须同时耦合至少两个指标，例如经递推 (R)(L) 把 $j$ 与 $j-1$ 联系起来，或者使用整体结构（R7-T3(b)）。(ii) 有限词集合无限，有限搜索只能给出 $\nu_{\inf}$ 的**上**界与反例证书，既不能证实 T1，也不能判定 T2（非可达性）或 $\nu_{\inf}$ 的精确值 | 只细化 R6-S7 Step 6 的 T1 证明；用数值“确定”$\nu_{\inf}$ 或判定 T2 | strategist 读 artifacts/R6-S2/paper_draft.tex §thmB Step 6；R6-S7 证明 |

## R8 Step 1 strategist 追加（2026-11-29；旁支轨，PROBLEM.md §4b）

以下障碍只针对旁支路线 E（PLAN_GRAPH §R8 旁支轨），与 ROOT 无关。三条都是 strategist 纸面分析，未经 skeptic 复核，没有使用代码验证。B1–B24 均未改动。

| 编号 | 障碍 | 精确内容 | 被它挡住的路线 | 来源 |
|---|---|---|---|---|
| B25 | **一切无理数：单指标三角不等式的上限是 1/3** | 引理 0 型论证只在一个缺陷处使用 $1\le\lvert m_n\rvert\le\tau S_n$，其中 $S_n=\theta_{n-1}+a_{n+1}\theta_n+\theta_{n+1}$。strategist 推导（R8-U0(b)(c)）：$S_n<3$，但上确界为 3。例如 $\alpha=[0;A_1,1,A_2,1,\dots]$、$A_k\to\infty$ 时，在大部分商处 $S_n\to3$。因此，只看单个指标、不使用邻近递推约束的论证最多得到 $\tau=1/3$。**这只说明方法有上限，不说明 $\kappa_*=1/3$**：上例属于块词 $(1)$ 的块 Hurwitz 类，由 R6-S2 与 $\nu((1))=1$ 得 $c^*(\alpha)=1$ | 只改引理 0 常数就想超过 1/3 的路线 | strategist 推导；proofs/R6-S2.md 引理 0、D2；research/r7_prior_work_20261129.md §2.2 |
| B26 | **有限词的左边界不能搬到一般无理数** | R7-T1 的步 3–4 依赖 $X_0=0$：由此可以取**第一个**非零缺陷，并且该缺陷左侧恰有 $X_j=c_jX_1$。对一般 $(\alpha,\beta)$，若 $\beta\notin\mathbb Z\alpha+\mathbb Z$，则有无穷多个非零缺陷（R8-U0(a)），但一般无法在左侧得到零边界；β 的有限初始段也不能提供这样的边界。反过来，把双侧结构截成有限词，会引入端点代价，所以也不能由 $\kappa_*$ 的上界推出 $\nu_{\inf}$ 的同一上界。若 R8-U4(a) 通过审计，则 $\kappa_*\le1/\sqrt3<2/3\le\nu_{\inf}$，于是“把 2/3 搬到一切无理数”在**陈述层面**就是假的，不只是证明方法不适用 | 把 R7-T1 直接推广到一切无理数；假设 $\kappa_*=\nu_{\inf}$ | strategist 推导；proofs/R7-T1.md 步 3–4；PLAN_GRAPH R8-U4、R8-U7 |
| B27 | **一致常数：有限计算、局部证书与临界点的限制** | (i) 周期–挠点证书（R8-U3，待审）只给 $\kappa_*$ 的**上界**。本项目没有证明周期–挠点对足以逼近 $\kappa_*$，所以没有找到更小的证书**不能**给出下界。(ii) 局部窗口**不可行**可以给下界，但必须有审计过的归约、严格区间或精确算术、对所有参数的完整覆盖，以及对无界字母的闭区间处理。局部窗口**可行**不给出反例，因为局部解不一定能延拓。(iii) 若 R8-U4(a) 成立，则 $\tau\ge1/\sqrt3$ 时任何这样的窗口都可行。有限个 $\tau_0<1/\sqrt3$ 的证书只能得到 $\kappa_*\ge\max\tau_0$，不能得到 $\kappa_*\ge1/\sqrt3$，后者需要符号论证。(iv) 用浮点数计算 $\max_{n\le M}R_n$，既不能确定 limsup，也不能确定不等式是否严格 | 用有限搜索或浮点计算“确定” $\kappa_*$；把局部窗口可行当作 U5 的反例 | strategist 推导 |

## R9 Step 1 strategist 追加说明（2026-11-29；只补充 B21、B23，原文未改，没有新增障碍）

以下内容来自 `research/r8_prior_work_20261129.md`（第二轮检索，下称 R8 报告），都是**转述**或**未审计**的推导，不能代替人工核对原文。**B21、B23 都没有清除。** 与 $e+\pi$ 的无理性无关。

- **B21 补充**
  - **已找到先例线索**：按转述，Akiyama–Kaneko（AK，arXiv:1911.06170）推论 4.2 取 $b=4$、$\theta=2+\sqrt3$，再经换算，可得到 $c^*(\sqrt3)$ 的下界 $1/\sqrt3$；结合定理 4.1 对 $X_n$ 的等号定义，还可得到取值和取等点。因此 R8-U4 的**建议类别为 5**。换算（PLAN_GRAPH R9-V1）**未审计**；AK 原文没有人工核对，前提中的疑点见 PLAN_GRAPH §R9.4。AK 没有给出一切无理数的下界，所以这条先例**不涉及** R8-U5 的一致下界。
  - **Stewart 1981 仍是首要缺口**：全文没有取得。内部记录（Stewart → KL Remark 3 → `logs/evidence/Q-R3-01_stewart.md`，**第三手**）中的判据若转述准确，似乎能在**有界型**上推出 $c^*\ge1/2$（推导未审计）。$1/2$ 小于 $1/\sqrt3$，但原文可能还有更强的常数、一般 α 的结论或最优性说明，目前无法排除。因此**不得**写“此前最好的下界是 1/4”，R8-U5 的类别仍是“候选（需文献核查）”。
  - KL 1991 原文仍未取得，MathSciNet、zbMATH 和 Google Scholar 仍未检索；AK 的被引列表也没有查到（OpenAlex 返回 429）。第二轮检索没有处理本条原来列出的 Komatsu 各篇。
- **B23 补充**
  - B23 原文把 Pinner 与 Paudel–Pinner 列为“未打开”的来源，这一点**已过时**。第一轮检索（R7 报告）已读过 Pinner 的 arXiv:1603.06178，以及 Paudel–Pinner 的 arXiv:2301.12270 和 2301.08825（都是全文转述）。1603.06178 给出 $M(\alpha,\gamma)=\liminf_{\lvert n\rvert\to\infty}\lvert n\rvert\lVert n\alpha-\gamma\rVert$ 和 $\rho(\alpha)=\sup_\gamma M$；R7 报告把这三篇都归为不同泛函，与 $\mathcal K_\alpha$ 的换算关系**未定**。
  - R7 报告只读了 Pinner 的 arXiv:1603.06179 的摘要；第二轮检索读了正文（转述，没有读到末尾），核到其非齐次 Lagrange 谱是 $M$ 的取值集合，并处理**负**连分数的周期二情形。它与 $\mathcal K_\alpha$ 的泛函不同，能否换算仍**未定**。
  - 还查了 Dubickas 型和线性递推型的 $\limsup\lVert\xi\theta^n\rVert$ 下界：Dubickas 2006 只看了题录和摘要；Chen–Ye–Zheng（arXiv:2604.14036）按转述推不出 $c^*(\sqrt3)$，也推不出一致下界。
  - AK 给出的是 $\sqrt3$ 处的先例线索，不是 R7-T1、T2、T5、T7 的先例，也不说明 B23 所列的其他经典文献没有相关结果。三距离和有限连续子方向的检索仍然较弱；Barnes–Swinnerton-Dyer、Cusick–Flahive、Rockett–Szüsz 等仍未读。
  - 即使 R9-V1 通过审计，也只核对了 $\sqrt3$ 处的一种换算，**不能**据此清除 B23。
- **与旧记录的不一致**：R7 第一轮报告（`research/r7_prior_work_20261129.md`，未改）漏掉了 AK 定理 4.1、推论 4.2，以及开放问题中的 $(3+\sqrt5)/2$。PLAN_GRAPH 中需要更正的旧说法见该文件 §R9.5。

## R10 Step 1 strategist 追加（2026-11-29；主轨）

以下两条都是 strategist 纸面推导，**未经 skeptic 复核**，没有使用代码验证，也没有新增书目。它们只说明所列构造的限制，不是一般性的不可能定理。B1–B27 均未改动。完整推导见 PLAN_GRAPH §R10。

| 编号 | 障碍 | 精确内容 | 被它挡住的路线 | 来源 |
|---|---|---|---|---|
| B28 | **单点混合 E/G 形式的系数代价** |[见 R10.8 第 8 条更正] 取 $\beta z_0=1$，$P+Qe^{\beta z}+SG=O(z^M)$，$d=\deg Q<M$，$G$ 的公分母 $D_m$ 至多指数增长。引理 R10-A：若 $\lVert Q\rVert_\infty$ 也至多是指数级，$d,M=O(N)$，且 $M-d\ge cN/\log N$，则 $Q(z_0)=0$，取值后的形式不含 $e$。[见 R10.8 第 8 条更正]一般地，$Q(z_0)=0$ 或 $(M-d)!\ll_\varepsilon E^{2+\varepsilon}$（(R10.1)，$E$ 包含 $D_{M-1}$、$b^L$ 和 $\lVert Q\rVert_\infty$）。所以当 $M-d\asymp N$ 且 $e$ 的系数非零时，要付出阶乘级的系数代价；而 $G$ 的收敛半径有限，当 $M=O(N)$ 时，固定圆上的 Schwarz 估计只能得到 $e^{-O(N)}$ 的收益。后一句是对已知估计方法的分析，**不是**余项的下界定理。**没有覆盖** $M-d<cN/\log N$、$Q(z_0)$ 或余项的异常抵消、多点 Padé、type II 逼近和 $G$ 的延拓。本条是 B7 在这一族中的定量化，不替代 B7 | D22；R-H 中的 $k!$ 分母与有限半径错配与本条同源（D24） | strategist 推导（R10.1、R10.2、R10.4）；M1a、M1b；Paper 1 lem:mue |
| B29 | **极限表示缺少增长点处的一致下界** |[见 R10.8 第 7 条更正] $F(z)=4\int_0^ze^{-t}\frac{\sin t}t\,dt$ 是 E-函数，且 $\lvert\pi-F(N)\rvert\le4e^{-N}/N$。因此，排除 $e+\pi=a/b$（$b\ge1$）等价于证明 $\lvert a-be-bF(N)\rvert>4be^{-N}/N$ 对无穷多个 $N$ 成立（类别 3）。对固定代数点成立的定性线性无关结论，不给出对增长点 $z=N$ 一致的下界。在 0 处的 Taylor/Padé 构造要付出 $k!$（$k\gg N$）的代价，按这种估计通常只得到 $e^{-cN\log N}$ 的下界，小于所需的 $e^{-N}$。它与 $\lVert e^N\rVert$ 的下界问题类似，但这只是**凭记忆、未核到**的类比，不是难度等价 | D23；把 π 写成 E-函数在无穷远处的极限，再使用固定点定理的路线 | strategist 推导（R10.3） |

### R10 第 1 轮修订追加（2026-11-29 strategist；主轨）

以下是 strategist 推导，**未经 skeptic 复核**。B28、B29 的原文保留，更正如下：
- **B28**：$D_m$ 可取任意公分母；结论是**取值后 $e$ 的系数 $Q(z_0)$ 为零**，不是“不含 $e$”，也没有说明 $S(z_0)G(z_0)$ 与 $e$ 无关。(R10.1) 的前提是 $M>d$。它只处理给出的单点一次混合形式，不能直接套用于 P 或 type II；type II 须用相应的公分母，数域形式见 R10-A′。尾项相消、窗口和异常高形式仍未排除。
- **B29**：所需的一致性只到无穷多次满足 (R10.2) 的强度，不是所有 $N$ 的一致线性形式下界。没有证明 $F(N)$ 是无理数，只是没有恢复整性的逼近。对固定分数 $a/b$ 证明只能排除该分数；对所有 $(a,b)$ 证明才与方向 I 等价（类别 3）。

| 编号 | 障碍 | 精确内容 | 被它挡住的路线 | 来源 |
|---|---|---|---|---|
| B30 | **函数侧的迁移对照（常数未指定的论证）** |[见 R10.9 第 9 条更正] 对 P，$G_0=\log(1+z(1-z)/5)$ 满足：公分母至多指数增长，收敛半径大于 1，$G_0'\in\mathbb Q(z)$，在 1 处的各阶 Taylor 系数有理，且 $z,e^z,G_0$ 代数无关；同时 $G_0(1)=0$ 是真关系。对 W，以 $\exp(e^{2w}-1)$ 代替 $\exp(e^w)$，在 $w=i\pi k$ 处的各阶导数值都在 $\mathbb Q(i\pi)$ 中，所以值域的真实超越次数为 1。因此，若论证在**常数未指定**时对目标和对照**同样适用**，并据此推出相应关系不可能（P），或值域的超越次数至少为 2（W），就会在对照例中推出假结论。**范围**：它不排除依赖具体半径、分母常数、高、具体关系或其他专属性质的论证；W 中若使用 $e$ 的专属测度，不能直接迁移到 π。它也不说明一切耦合 Padé 路线不可能 | D25、D26 中的相应论证 | strategist 推导（R10-P、R10-W；PLAN_GRAPH §R10.8 第 2、3 条） |

### R10 第 2 轮修订追加（2026-11-29 strategist；主轨）

以下是 strategist 推导，**未经 skeptic 复核**；没有新增障碍，原文都保留。
- **B14 说明**：[见 R10.10 第 4 条更正]普通的无理性指数仍无法区分 π 与 $r-e$。但在对数尺度上，若 $e$ 的相应下界最终核实，$\liminf q\lVert q\pi\rVert\log q/\log\log q=0$ 会推出 P1；这一条件预期为真，但没有关于 π 的证明。因此 B14 **不能单独排除**对数尺度的输入；目前的缺口是 π 的大部分商，归入 B13、B17。见 PLAN_GRAPH §R10.9 第 8 条。
- **B30 范围**：单点 P 的对照没有变化。d² 测度的论证只有在对目标和对照同样适用时，才受它限制。多点情形中，$G_0$ 只提供 0、1 两个有相应性质的点，不能覆盖一般点列、随 $P$ 变化的函数族或测度。W 的对照只覆盖同时适用于两个系统、且推出“值域的超越次数至少为 2”的论证；使用 $e$ 专属测度的论证不在范围内。B30 不说明 P、W 或其他混合构造普遍不可能。

### R10 第 3 轮修订追加（最后一轮；2026-11-29 strategist；主轨）

以下是 strategist 推导，**未经 skeptic 复核**；没有新增障碍，原文保留。标 **[SK]** 的内容是 skeptic 推导，未经第二次审计。
- **B14 说明的更正**：使用对数尺度条件推出 P1 时，须先用 π 的无理性排除 $\pi=r+se$ 中 $s=0$ 的情形；该定理的引用原文未核。条件本身仍没有关于 π 的证明，反向未定。
- **B1、B10 与 $\mathsf S_\rho$ 的关系**：sup 读法下，“∀ρ $\mathsf S_\rho$”与方向 I 等价，归类别 3（反向为 [SK]，正向一般以 N–W 为条件；限定 $d=0$ 时两个方向都不用 N–W）。$\ell^1$ 读法的反向未定。两种读法都没有绕过 B1，也没有降低难度。
- **B28、B30**：不能与“$d\asymp\delta$”等没有声明的前提合并，用来排除整个 P、W 或多点 P。次数压到 0 的做法几乎等于要求取值为零，$B\ne0$ 仍未证，不算进展。见 PLAN_GRAPH §R10.10。

## R11 审计更正（2026-11-29，总控整理）

以下更正由 strategist 提出，skeptic 核对后建议采纳，其中 B14、B19 有限定（`experiments/R11/audit-candidates/returned_report.md`）。原文保留；引用这些条目时，以更正为准。没有新增 Bk。

- **B3 更正**：方向 R 推出 $e=r+i\log(-1)$（取 $\log(-1)=i\pi$），这属于 $\beta_0+\beta_1\log\alpha_1$ 型。只写“需要 $e=\log\alpha$”不够准确。排除 e 属于这**整类**数，比方向 I 更强。
- **B6 更正**：“方向错误”只适用于**稀疏下界路线**。T1 型路线需要的是清分母后同时小且非零的形式；N2 在哪一步失效，见 PLAN_GRAPH R11.3。
- **B14 更正**：递推不等式应写成 $Q_{j+1}\le(4j+3)Q_j$（$j=1$ 时取等号）。不影响该条结论。
- **B19 更正**：须注明 $a$ 是实代数数，且积分收敛或主值存在；半直线积分只有在能化成全直线积分时才适用。
- **B30 核对**：所列符号计算没有发现错误，但本轮没有重新证明代数无关性，B30 原来的适用范围不变。C11 的范围见 PLAN_GRAPH R11.4，不能替代或扩大 B30。

## 变更记录
- 2026-11-27：初版 B1–B12（R6 bootstrap，由总控从仓库记录整理；尚未经 strategist 复核）。
- 2026-11-27（R6 Step 1 strategist）：复核 B1–B12。B8、B9、B12 标 `[SUPERSEDED]`，修正版为 B13（阶乘判据只针对斜率 −1；“同难度”降为启发式）、B14（“非有效”不是障碍原因，改为尺度与类型错配）、B15（必要/充分条件的标签方向更正，并标出 $\pi\in S$ 一支属类别 2）。新增 B16（可数集分离/迁移）、B17（校准，来自 Toy T1）、B18（CM 点）、B19（乘性分离）。B16–B19 中的推导均为纸面分析，待 skeptic 复核。
- 2026-11-27 R6 旁支 Step 1 strategist：新增 B20（有界型解耦失效）、B21（Hurwitz 非齐次常数文献先例未核）、B22（具体常数连分数输入缺失），只针对旁支路线 C，与 ROOT 无关；B1–B19 未改动。
- 2026-11-28（R7 Step 1 strategist）：新增 B23（Perron / 非齐次 Lagrange 型结构带来的新颖性障碍，书目未核到）与 B24（单指标论证天花板；有限搜索不能判定下确界）。两条都只针对旁支路线 D，与 ROOT 无关；B1–B22 未改动。
- 2026-11-29 R8 Step 1 strategist：新增 B25（单指标论证的上限 1/3）、B26（有限词左边界不能迁移）、B27（有限计算、局部证书与临界点的限制）。三条都只针对旁支路线 E，与 ROOT 无关，待 skeptic 复核；B1–B24 未改动。
- 2026-11-29 R9 Step 1 strategist：只为 B21、B23 追加说明（AK 推论 4.2 的 $\sqrt3$ 先例线索、Stewart 1981 仍是缺口、第二轮检索的范围），两条都**未清**。记录与旧文字的不一致：B23 把 Pinner 与 Paudel–Pinner 列为“未打开”，这一点已过时（两轮报告都有阅读记录）；R7 报告漏掉了推论 4.2。B1–B27 的原文都未改，没有新增 Bk。
- 2026-11-29 R10 Step 1 strategist（主轨）：新增 B28（单点混合 E/G 形式的系数代价）、B29（极限表示缺少增长点处的一致下界），待 skeptic 复核；B1–B27 未改动。其他候选只与旧条目交叉引用，见 PLAN_GRAPH §R10。
- 2026-11-29 R10 第 1 轮修订 strategist：为 B28、B29 加更正标注和说明，新增范围有限的 B30。原文未删改，全部推导待 skeptic 复核。路线判断改为 UNRESOLVED，见 PLAN_GRAPH §R10.8。
- 2026-11-29 R10 第 2 轮修订 strategist：限定 B14、B30 的适用范围，没有新增 Bk；原文未删改，全部推导待 skeptic 复核。路线仍为 UNRESOLVED，见 PLAN_GRAPH §R10.9。
- 2026-11-29 R10 第 3 轮修订（最后一轮）strategist：只更正 B14 的说明，以及 B1、B10、B28、B30 在 R10 中的引用范围；没有新增 Bk，原文未删改。路线仍为 UNRESOLVED，见 PLAN_GRAPH §R10.10。
- 2026-11-29（总控）：按 R11 审计建议追加 B3、B6、B14、B19 的更正和 B30 的核对说明；没有删改原文，也没有新增 Bk。
