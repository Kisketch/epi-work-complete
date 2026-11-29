<!-- LOG-ONLY / NON-CANONICAL / DO NOT CITE -->
# R8 先例核查（R8-U4、U5、U8、U9）

> **LOG-ONLY / NON-CANONICAL / DO NOT CITE.** 检索记录，任何字段都不得直接抄入论文书目。
> 日期：2026-11-29。按 AGENTS.md §3 与 `.claude/skills/novelty-check/SKILL.md` 执行，安全规则优先。本文接续 `research/r7_prior_work_20261129.md`（下称 R7 报告）。
> **与 $e+\pi$ 的无理性无关。** 本文不改任何节点状态。标“本会话推导”的内容**未经审计**。

**总判断（一句）**：结果 (2) 中的 $c^*(\sqrt3)=1/\sqrt3$ 以及 $\beta_0=(3-\sqrt3)/6$ 取等，可由 Akiyama–Kaneko 推论 4.2（$b=4$，$\theta=2+\sqrt3$）经初等换算推出，**应按已有结果的推论处理**；对**一切**无理数的下界 (1) 没有找到先例（**只是负搜索**），但 Stewart 1981 的全文没有取得，而内部记录转述的 Stewart 判据已经在有界型上给出 $c^*\ge1/2$。

**读取方式的限制**：WebFetch 返回的是小模型的转述，**不是原文**。定理号、假设和常数都来自转述，正式引用前须由人对照原页。Akiyama–Kaneko 的关键陈述分别从 v6 HTML（两次提问）和 ar5iv 得到，三次转述一致；但它们可能源自同一份 TeX，不算独立来源。ar5iv 对应哪一版，未核到。

---

## 1. 对照表

| 结果 | 类别 | 核查状态 | 与已有文献关系 | 依据 |
|---|---|---|---|---|
| (1) 对一切无理 α 和 $\beta\notin\mathbb Z\alpha+\mathbb Z$，$\mathcal K_\alpha(\beta)\ge1/\sqrt3$ | **建议**：1 的候选（仅负搜索），不能直接定为类别 1 | 负搜索未找到先例；Stewart 1981 未取得 | KL 的常数是 1/4。Stewart 判据（第三手转述）在有界型上给出 1/2，弱于 $1/\sqrt3$。$\sqrt3$ 处的下界可由 AK 推出 | §2、§3.1、§4 |
| (2a) $c^*(\sqrt3)=1/\sqrt3$，$\beta_0$ 取等 | **建议**：5 | 有先例（经换算）。AK 经转述核到；换算是本会话推导，**未审计** | AK 推论 4.2 的 $b=4$ 情形；$X_1$ 恰好对应 $\pm\beta_0+\mathbb Z\sqrt3+\mathbb Z$ | §2、附录 A（A、B 组） |
| (2b) $\kappa_*=1/\sqrt3$，即 $1/\sqrt3$ 是一致的最佳常数 | **建议**：1 的候选，但只因为含有 (1) | 负搜索未找到先例 | 上界 $\kappa_*\le1/\sqrt3$ 是 (2a) 的推论，不是新内容 | §2、§6 |
| (3) $c^*([0;\overline b])=b/\sqrt{b^2+4}$（$b\ge3$） | **建议**：5 | 推论 4.4 经转述核到；换算未审计 | AK 推论 4.4 | §2.4、附录 A（D 组） |
| $c^*([0;\overline1])=\sqrt5/3$，$c^*([0;\overline2])=1/\sqrt2$ | 保持“待定” | 没有找到先例（负搜索）；只核对了两个给定点的值，**没有检验下界** | AK 定理要求 $\theta>3$，**不覆盖**这两种情形 | §2.4、附录 A（E 组） |
| 本会话推导：$\alpha=\theta-(b-2)=[1;\overline{1,b-2}]$ 且 $b\ge4$ 时，$c^*(\alpha)=\sqrt{(b-2)/(b+2)}$ | 5（由 AK 推出） | **未审计** | AK 推论 4.2；$b=4$ 即 (2a) | §2.3、附录 A（C 组） |

**没做到**：没有证明不存在先例；没有读到 AK 的原始 PDF；没有取得 Stewart 1981，也没有重读 KL 1991；没有查 MathSciNet、zbMATH 或 Google Scholar；没有审计 (1) 的证明，也没有复跑 Lean。

---

## 2. 关键发现：Akiyama–Kaneko 覆盖 $\theta=2+\sqrt3$

### 2.1 文献内容（转述）

- **书目**：Shigeki Akiyama、Hajime Kaneko，*Multiplicative analogue of Markoff-Lagrange spectrum and Pisot numbers*，arXiv:1911.06170。摘要页：v1 2019-11-14，v6 2021-06-20；备注写将发表于 Advances in Mathematics，v6 是定理 2.2 陈述的勘误。Kaneko–Steiner（arXiv:2310.05454，ar5iv 转述）写作 *Adv. Math.* 380 (2021)，这是**二手**信息。页码、文章号和期刊 DOI **未核到**（摘要页列出的是 arXiv DOI）。
- **对象**：$\mathcal L(\theta)=\{\limsup_{n\to\infty}\lVert\xi\theta^n\rVert:\xi\in\mathbb R\}$（原文用 α 表示底，这里改写成 θ，以免与本项目的 α 混淆）。§1.2 的二次单位有两族：$x^2-bx+1$（$b\ge3$，$\theta_2=1/\theta>0$）和 $x^2-bx-1$（$b\ge1$，$\theta_2=-1/\theta<0$）。
- **假设**：摘要写 $\theta\ge3$。定理 4.1、4.3 写 $\theta>3$，并分别要求 $\theta_2>0$ 和 $\theta_2<0$。前一族相当于 $b\ge4$，后一族相当于 $b\ge3$（本会话推导；二次单位不会等于 3）。$2+\sqrt3>3$，满足定理 4.1 的假设。
- **定理 4.1（$\theta_2>0$）**：$p_0=0,p_2=1,q_0=1,q_2=1+b$，偶数项满足 $X_{2n+2}=bX_{2n}-X_{2n-2}$，奇数项是两侧偶数项之和。$p_n/q_n$ 严格递增并趋于 $1/(1+\theta)$；在 $[0,1/(1+\theta)]$ 中，谱恰好由这些值和极限点组成。$X_n$ 是使 limsup **等于** $p_n/q_n$ 的全体 $\xi\in\mathbb R$。
- **推论 4.2（$\theta_2>0$）**：$X_0=\frac1{\theta-\theta_2}\mathbb Z[\theta]$，$X_1=\pm\frac{\theta-1}{b^2-4}+X_0$。$\xi\notin X_0$ 时 limsup $\ge1/(2+b)$；$\xi\notin X_0\cup X_1$ 时 limsup $\ge1/(1+b)$。
- **推论 4.4（$\theta_2<0$）**：$X_0$ 的形式相同，$X_1=\pm\frac{\theta}{4+b^2}+X_0$；两个下界分别为 $b/(4+b^2)$ 和 $b/(3+b^2)$。
- **开放问题 (1)**：问定理 4.1、4.3、7.3 能否推广到 $\theta\le3$ 的 $(3+\sqrt5)/2$、$(1+\sqrt5)/2$、$1+\sqrt2$。**不得**说 R8-U9 解决了它：U9 只涉及最小值，没有给出谱的离散部分。
- **v6 勘误**：只涉及整数底的定理 2.2。一次转述说 §4 引用定理 2.1 和 2.3，不依赖定理 2.2；这一点没有逐行核对。

### 2.2 换算（本会话推导，未审计）

取 $\alpha=\sqrt3=[1;\overline{1,2}]$，$\theta=2+\sqrt3$，$\theta_2=2-\sqrt3=1/\theta$，$b=4$，$\theta-\theta_2=2\sqrt3$。记 $\lambda_n:=1/(q_n\lVert q_n\alpha\rVert)$；$n$ 充分大时，它等于 KL 记号中的 $1/\theta_n$。（$\theta_n$ 与幂 $\theta^n$ 无关。）

1. 由初值 $q_1=1$、$q_3=4$ 和 $q_{2k+3}=4q_{2k+1}-q_{2k-1}$，得 $q_{2k+1}=(\theta^{k+1}-\theta_2^{k+1})/(2\sqrt3)$（$k\ge0$）。
2. 令 $\xi=\theta\beta/(2\sqrt3)$，这是 $\mathbb R$ 上的双射。则 $q_{2k+1}\beta-\xi\theta^k=-\theta_2^{k+1}\beta/(2\sqrt3)\to0$。令 $L=\limsup_{k\to\infty}\lVert\xi\theta^k\rVert$，则 $\limsup_k\lVert q_{2k+1}\beta\rVert=L$。
3. $\lambda_{2k+1}\to2\sqrt3$，$\lambda_{2k}\to\sqrt3$（见 proofs/R8-U4a.md 式 (4)）。
4. 因为 $a_{2k+1}=1$，所以 $q_{2k}=q_{2k+1}-q_{2k-1}$（$k\ge1$），从而 $\limsup_k\lVert q_{2k}\beta\rVert\le2L$。偶数指标的贡献不超过 $\sqrt3\cdot2L$，恰好等于奇数指标的贡献。
5. 因此**对每个** $\beta\in\mathbb R$，
   $$\mathcal K_{\sqrt3}(\beta)=2\sqrt3\,\limsup_{k\to\infty}\lVert\xi\theta^k\rVert .$$

逐项对照：

| 项 | 本项目（$\alpha=\sqrt3$） | AK（$b=4$） | 核对 |
|---|---|---|---|
| 变量 | $\beta\in\mathbb R$ | $\xi\in\mathbb R$ | $\xi=\theta\beta/(2\sqrt3)$ 是双射 |
| 排除集 | $\mathbb Z\sqrt3+\mathbb Z$ | $X_0=\frac1{2\sqrt3}\mathbb Z[\theta]$ | θ 是单位，且 $\mathbb Z[2+\sqrt3]=\mathbb Z+\mathbb Z\sqrt3$，所以两边**恰好对应** |
| 极限 | 沿全部 $n$ 取 limsup | 沿全部 $k$ 取 limsup | 奇数指标对应 AK；偶数指标由第 4 步控制 |
| 归一化 | $\lambda_n\lVert q_n\beta\rVert$ | 无 | 乘以 $2\sqrt3$ |
| 最小值 | $1/\sqrt3$ | $1/6$ | $2\sqrt3\cdot\frac16=1/\sqrt3$ |
| 取等集 | $\pm\beta_0+\mathbb Z\sqrt3+\mathbb Z$ | $X_1=\pm\frac{\theta-1}{12}+X_0$ | $\theta\beta_0=2\sqrt3\cdot\frac{\theta-1}{12}$（精确核对） |

**结论**：在 AK 的转述准确、上述换算通过审计的前提下：
- R8-U4(a)(b) 都能由 AK 推出，不需要 U5。
- 在 $\alpha=\sqrt3$ 这一处，AK 的结论比 (2a) **更强**：取等集恰好是 $\pm\beta_0$ 的两个陪集，其余值都 $\ge2\sqrt3/5$，极限点是 $2\sqrt3/(1+\theta)=\sqrt3-1$。这只是 $\sqrt3$ 处的唯一性，**不是**对所有 $(\alpha,\beta)$ 的唯一性。
- AK 没有讨论变动的部分商，也没有对 α 取一致下界，所以**推不出** (1)。

### 2.3 可推广的范围（本会话推导，未审计）

设 $b\ge4$，$\theta$ 是 $x^2-bx+1$ 的大根，$\alpha=\theta-(b-2)=[1;\overline{1,b-2}]$，$\xi=\theta\beta/(\theta-\theta_2)$。同样的论证给出 $\mathcal K_\alpha(\beta)=\sqrt{b^2-4}\,\limsup_k\lVert\xi\theta^k\rVert$。
- 奇数指标的权趋于 $\sqrt{b^2-4}$，偶数指标的权趋于 $\sqrt{b^2-4}/(b-2)$。偶数指标的贡献最多是奇数指标的 $2/(b-2)$ 倍；$b\ge4$ 时这个比值 $\le1$。
- 因此 $c^*(\alpha)=\sqrt{(b-2)/(b+2)}$。平方 $1-4/(b+2)$ 随 $b$ 递增，所以在这一族中 $b=4$ 给出最小值 $1/\sqrt3$。
- $b=3$ 对应黄金比。这时 $2/(b-2)=2>1$，上述论证失效，AK 的假设 $\theta>3$ 也不满足。附录 A 的 C 组在该点得到 $K^2=4/5\ne1/5$，与此一致。

### 2.4 常数部分商：对 (3) 和 R8-U8 审计项的核对

- **换算**（沿用 R7 报告 §2.1，本会话重新推导，未审计）：$q_n=(\theta^{n+1}-\theta_2^{n+1})/(\theta-\theta_2)$，$\xi=\theta\beta/(\theta-\theta_2)$，$\lambda_n\to\sqrt{b^2+4}$。所以 $\mathcal K=\sqrt{b^2+4}\,\limsup\lVert\xi\theta^n\rVert$，排除集也恰好对应。由推论 4.4，$b\ge3$ 时 $c^*=b/\sqrt{b^2+4}$。
- **取等点**：$X_1$ 的生成元 $\theta/(b^2+4)$ 对应 $\beta=1/\sqrt{b^2+4}$。附录 A 的 D 组精确核对了 $b=3,\dots,10$；下界仍只来自 AK。
- **R8-U8 审计清单**：ξ 取遍全体实数；$n\to\infty$；定理写 $\theta>3$，摘要写 $\ge3$；$X_0$、$X_1$ 和 $\theta_2$ 的符号见 §2.1；取等由定理 4.3 中 $X_n$ 的等号定义得到。以上都来自**转述**，U8(c) 仍须由人核对原文。
- **$b=1,2$**：落在 AK 定理的假设之外。在 R8-U9 给出的点上，$K^2$ 分别为 $5/9$ 和 $1/2$。用推论 4.4 的公式外推，得到的平方值分别为 $1/5$（与 $5/9$ 不同）和 $1/2$（与 U9 相同）。$b=2$ 时数值相同，**不表示** AK 覆盖了这一情形。

### 2.5 $\sqrt3$ 处的下界是初等的

1/(b+2) 也可以由经典的缺陷论证得到（本会话推导，未审计）：设 $\xi\theta^k=w_k+y_k$，其中 $w_k$ 是最近整数。因为 $\xi\theta^k$ 满足 $x_{k+1}-bx_k+x_{k-1}=0$，所以 $y_{k+1}-by_k+y_{k-1}$ 是整数。若它有无穷多次不为 0，就有 $\limsup|y_k|\ge1/(b+2)$。若它最终恒为 0，应能推出 $\xi\in X_0$；这一步没有展开。这里的 $b+2$ 就是 $x^2-bx+1$ 的长度。相关的 $1/L(P)$ 型下界见 §4.2，但它们的假设**不覆盖**所有 $\xi\notin X_0$。

---

## 3. 内部先例

### 3.1 最重要的内部线索：Stewart 判据给出 1/2

- `logs/evidence/Q-R3-01_stewart.md` L3 转述了 KL Remark 3 对 Stewart 定理 3 的引述：有界型 α 满足 $\beta\in\alpha\mathbb Z+\mathbb Z\iff\limsup(2\lVert q_n\beta\rVert-\theta_n)\le0$。这是**第三手**转述（Stewart → KL → 内部记录）。本会话没有核到 KL 或 Stewart 的原文。
- **推论（本会话推导，未审计）**：若转述准确，则对有界型 α 和 $\beta\notin\mathbb Z\alpha+\mathbb Z$，存在 $\delta>0$ 和无穷多个 $n$，使 $2\lVert q_n\beta\rVert\ge\theta_n+\delta$。因为 $\theta_n<1$，所以 $\lVert q_n\beta\rVert/\theta_n>\frac12+\frac\delta2$，从而 $\mathcal K_\alpha(\beta)>1/2$，$c^*(\alpha)\ge1/2$（取下确界后不保留严格号）。
- **与 (1) 比较**：
  - 在有界型上，$1/\sqrt3>1/2$，所以 (1) 的常数更大。这时 $\theta_n$ 有正下界，(1) 能推出 Stewart 判据中非平凡的方向。
  - 转述只限于有界型，没有涉及部分商无界的 α，也没有说明常数是否最优。
- **影响**：论文**不能**写成“已知最好的一般下界是 1/4，现在改进到 $1/\sqrt3$”而不提 Stewart。`artifacts/R6-S2/paper_draft.tex` L121–124 只说 KL 把一个有界型陈述归于 Stewart，没有写出内容；PLAN_GRAPH §R8.3 的 U6 条目说 1/2 “没有推导依据”。两处都应由总控复核。R7 报告也没有提到这一点。

### 3.2 其他内部位置

| 位置（当前行号） | 内容 | 判断 |
|---|---|---|
| Paper 1 `paper1_e_plus_pi/01_main_paper/paper1_e_plus_pi.tex` L2071–2075（定义）、L2232–2242（$[\overline{1,2}]$ 的例子，通读） | $\mathcal L_\tau(x)$ 是沿 τ 的轨道（二次数 γ）取 $h(\gamma)\lvert x-\gamma\rvert$ 得到的**全部有限极限**，$h(\gamma)=2/\lvert\gamma-\gamma'\rvert$。例子给出 $x=(1+e)/6$ 时的谱 | **归一化和对象都不同**：x 固定，逼近数是二次数，研究的是极限点集合。本项目固定 α，沿收敛分母看 β，取 limsup 后再对 β 取下确界。两处都出现判别式 12，只因为 $(1+\sqrt3)/2$ 与 $\sqrt3$ 属于同一轨道。没有找到换算，所以按“内容不同、可换算性**未定**”处理，不是先例 |
| Paper 1 L1036–1048、L1978–2053、L2213–2230、L2245–2251（通读） | 黄金比与金属比轨道的极限谱，值形如 $\lvert1-m/\sqrt{a^2+4}\rvert$ | 同上。都出现 $\sqrt{a^2+4}$，**不能**据此认定两者相同 |
| Paper 2 `paper2_spectral_gap_dimension/paper2_spectral_gap_dimension.tex` L307–346（通读） | 引述 KL 的 1/4 判据，并比较 $e$ 与 $(e+1)/2$ 的归一化。L325 写明子列 $(Q_j)$ 上按 $Q_j\lvert Q_je-P_j\rvert$ 归一化后 limsup $\ge1/2$ | **较弱的背景**。这里的 1/2 来自子列和 $\Lambda$ 换算，不是对一切无理数的常数。`split/src_sections/` 中 `intro-2A.tex` L105、`intro-shared.tex` L148、`sec-preface.tex` L325、`frontmatter.tex` L290 等处相同；伴随论文 `Phase2_revised.tex` L236–270 也有相同文字 |
| Paper 2 thm:growing-rec-spectrum（L2624 起，读到 (iii) 开头） | $A_j\to\infty$ 时谱为 $\mathbb Z_{\ge0}\cup\{\infty\}$ | **无关**于 $\sqrt3$；只给出另一类 α 的 $c^*=1$，弱于 (1) 的全称量词 |
| 2E `.../paper2E_full_convergent_and_even_hurwitz.tex` L97–102、L121–131（通读） | 引述 KL 的泛函；$\alpha=e$ 时有谱隙 $(0,1)$ | **特例**（另一个 α）。L100–101 写泛函在“thin set”之外大于 1/4：排除集应写明是 $\mathbb Z+\mathbb Z\alpha$，而取 limsup 后只保证 $\ge1/4$。措辞应复核 |
| 2D `.../paper2D_critical_supercritical_exact.tex` L387（grep 命中；论文整体沿用 prior_art.md） | 出现 $\max(\frac13,\dots)$ | **无关**，是另一个量的估计 |
| `artifacts/R6-S2/paper_draft.tex` L82、L115–119、L232–236、L553–575、L1153–1154；`proofs/R6-S2.md` L141–143；`R6S2Localize.lean` L231、L327 | 对一切无理数 $c^*\ge1/4$；论文 Scope 把 1/4 是否最佳列为开放 | 比 (1) **弱** |
| `proofs/R6-S7-mstar.md` L18、L122；`proofs/R7-T1.md`；`R7T1Cstar.lean` L18 | 块 Hurwitz 类上 $c^*\ge1/2$，后来加强到 $>2/3$ | 只适用于**另一类** α，不与 $\kappa_*=1/\sqrt3$ 矛盾（B26） |
| `logs/evidence/Q-R2-05_fulltext_KL_Larcher_Philipp.md` | 自述由用户提供 PDF 并读了全文：KL 定理 1 的常数是 1/4，没有最优性主张或例子；Larcher 引理 1 的常数是 $1/(4K)$，没有尖锐性 | 支持“KL 没有讨论最优性”。PDF 不在仓库中，本会话**无法复核** |
| `research/kahane_q6_addendum_20261125.md` L32；`verification/kahane_and_blr_audit_20261125.md` L20 | $3^{-1/2}\approx0.57735$ | **数值碰巧相同**：这里是 Kahane 问题中单一项的底数 |
| `research/r7_prior_work_20261129.md` §2.2 | 对一切无理数 $c^*\ge1/3$（未审） | 比 (1) **弱** |
| `epi_formal/EpiFormal/R8U5Lower.lean`、`R8U4Sqrt3.lean`、`R8Kappa.lean` | (1)、(2) 本身的形式化 | 是本结果，不算先例。HEAD 写明 CI 待定，本会话**未复跑** |

**检索方法与更正**：
- 最初几次 grep 有零命中与已知内容矛盾（例如漏掉 THM-0005 中的 Larcher，以及 Paper 1 L618 的 1/3）。查明这里的 `grep` 是 shell 包装函数；其中一次还用 `2>/dev/null` 隐藏了报错。因此**这些零命中一律不作为负证据**。
- 改用 Python `re`，每组正则先通过正对照。扫描 456 个文件，范围是 `paper1_e_plus_pi/{01_main_paper,02_companion_paper}`、`paper2_spectral_gap_dimension`（含 2D、2E、`split/`）、`research/`、`artifacts/`、`proofs/`、`epi_formal/EpiFormal/`、`registry/`、`verification/`、`papers/`、`logs/` 中的 .tex/.md/.lean/.csv/.txt/.jsonl。排除文件路径中的 R8 文件、R7 报告、`historical_versions`、`ResidueCertGen`、`drafts_v3` 和 `.lake`。
- 模式共 11 组：√3 的多种写法（含 0.577、$3^{-1/2}$）；$\sqrt{12}$ 与判别式 12；$\overline{1,2}$、$\overline{2,1}$、1,2,1,2；$2+\sqrt3$ 与 $x^2-4x+1$；1/3；“每个/一切无理数”；Stewart；$\limsup(2\lVert q_n\beta\rVert-\cdot)$；Akiyama、Dubickas、Conze、Bugeaud、Vandehey；3120/8303 与 0.613；Markov/Lagrange 谱。
- 1/3 组有 95 条命中，我只看了前 45 条（其中形如 $m^{1/3}$ 的指数行被过滤）；没有看到 KL 常数。最初用固定字符串搜索的 1/3 命中也看过。$2+\sqrt3$ 组的 20 条都是误匹配（$2+3L$ 一类）。1/2 只用 grep 查过，没有用 Python 复查。
- Paper 1 的 `05_research_process`、`06_historical_versions` 等目录没有用 Python 重扫；grep 在其中只命中了与主稿相同的例子。没有查 PDF，也没有搜索图片中的公式。
- **结论（负搜索）**：除 R8 自己的文件外，没有找到等于或强于 (1) 的结果，也没有找到 $c^*(\sqrt3)$ 或 (1,2) 周期的 KL 常数。

---

## 4. 外部检索记录

“转述”指由 WebFetch 的小模型转述。除 OpenAlex 一次失败外，表中所列页面都实际打开过。

### 4.1 KL 判据及相邻文献（方向 a）

| 打开的 URL | 读到的范围与核对到的字段 | 转述 | 与 (1)–(3) 的关系 |
|---|---|---|---|
| https://ar5iv.labs.arxiv.org/html/1209.3798 | 前 100000 / 159264 字符，针对引理 2.1–2.4（题录见 R7 报告） | 引理 2.2(1)：若最终有 $\inf_{0\le\lvert j\rvert<q_n}\lVert\beta-j\alpha\rVert<\frac12\lVert q_{n+1}\alpha\rVert$，则 $\beta\in\mathbb Z\alpha+\mathbb Z$；没有声称 1/2 最优。引理 2.4 是 1/4 判据，没有谈最优性 | 引理 2.4 是**同一泛函**的 1/4，弱于 (1)。引理 2.2 的 1/2 属于**另一个量**，与 Stewart 的 1/2 无关，不得混用 |
| https://ar5iv.labs.arxiv.org/html/math/0605250 | 字符 0–200000 / 203465，只查 Stewart、KL、Larcher（题录见 R7 报告） | 说 Stewart 在 1981 年把 Veech 的结果从 $s=1/2$ 推广到一切 $s\in(0,1)$，并提到 $\lVert b_ns\rVert\to0$ 型条件。转述中没有 $\limsup(2\lVert q_n\beta\rVert-\theta_n)$，参考文献条目也未核到 | **不能**佐证 §3.1 的判据 |
| https://research.jku.at/en/publications/a-convergence-problem-connected-with-continued-fractions/ | 题录：Gerhard Larcher，*A convergence problem connected with continued fractions*，Proc. AMS 103(3)，718–722，1988，DOI 10.1090/S0002-9939-1988-0947645-2；页面没有摘要 | 没有定理 | 只核对题录；内容见 §3.2 的内部记录 |
| https://arxiv.org/html/2509.25628 | S. Pitcyn、N. Moshchevitin，*A note on general isolation result in Diophantine Approximation*；页面转述为 v4、2026-11-05。页面没有给出截断提示 | 没有 KL 泛函；其中的 1/4 是技术参数 | **无关**。搜索摘要把 KL 引理误归到检索结果中，这个页面并没有该引理 |

### 4.2 $\limsup\lVert\xi\theta^n\rVert$ 与线性递推（方向 c、e）

| 打开的 URL | 读到的范围与核对到的字段 | 转述 | 与 (1)–(3) 的关系 |
|---|---|---|---|
| https://arxiv.org/abs/1911.06170 ；https://arxiv.org/html/1911.06170v6 ；https://ar5iv.labs.arxiv.org/html/1911.06170 | 摘要页；v6 的 0–100000（提问两次）和 100000 至末尾；ar5iv 前 100000 / 148086 | 见 §2.1 | **(2a) 和 (3) 的先例**（经换算，未审计），不覆盖 (1) |
| https://arxiv.org/abs/2604.14036 ；https://arxiv.org/html/2604.14036 | Zhangchi Chen、Zihao Ye、Weizhe Zheng，*Distribution modulo one of linear recurrent sequences*；v1 2026-04-15，v2 2026-08-31。HTML 页面提问两次，没有截断提示 | 定理 1.3：在若干代数条件下 $\limsup\lVert x_k\rVert\ge1/L(R)$。定理 1.8：$x_k=y_k+z_k$，$y_k$ 有界、$z_k\in\mathbb Z$，若 $(z_k)$ **不是线性递推**，则 $\limsup\lvert y_k\rvert\ge1/L(R)$。没有一般的最优性主张；转述说没有提到 AK | $R=x^2-4x+1$ 时界是 1/6。对 $\xi\notin\mathbb Q(\theta)$，换算后得到 $\mathcal K\ge1/\sqrt3$（本会话推导，未审计）。$\beta_0$ 处的整数部分是线性递推，所以定理 1.8 不覆盖它。方法相近，但**既推不出** $c^*(\sqrt3)$，**也推不出** (1) |
| https://www.cambridge.org/core/journals/bulletin-of-the-london-mathematical-society/article/abs/arithmetical-properties-of-powers-of-algebraic-numbers/FEEB0604ABD90433E394B14205EA56EB | 题录：Artūras Dubickas，*Arithmetical Properties of Powers of Algebraic Numbers*，Bull. LMS 38(1)，70–80，2006，DOI 10.1112/S0024609305017728；摘要转述。没有打开全文 | 比较 $\{\xi\alpha^n\}$ 最大、最小极限点的间距（ξ 为正实数，α>1 为代数数）；页面没有给出常数 | $\limsup\lVert\xi\alpha^n\rVert\ge1/L(P)$ 以及 Pisot/Salem 时要求 $\xi\notin\mathbb Q(\alpha)$，**只来自搜索摘要**，原文未核到。若准确，它不覆盖 $\beta_0$ |
| https://arxiv.org/abs/2310.05454 ；https://ar5iv.labs.arxiv.org/html/2310.05454 | Hajime Kaneko、Wolfgang Steiner，*Markoff-Lagrange spectrum of one-sided shifts*；v1 2023-10-09；转述没有截断提示 | 把 $\limsup\lVert xq^n\rVert$ 的谱用于整数底 $q$（命题 10） | **不覆盖**二次单位，也没有解决 AK 的开放问题 (1) |
| https://ar5iv.labs.arxiv.org/html/1406.0518 ；https://ar5iv.labs.arxiv.org/html/1112.6142 | V. Zhuravleva，*Diophantine approximations with Pisot numbers*（题名和作者由页面核到）；后者题录见 R7 报告。没有截断提示 | 主要研究 inf/liminf 及其上界；Dubickas 的定理 E 研究 $\{\xi\alpha^n\}$ 的 limsup 与 liminf 之差。没有提到 $2+\sqrt3$；Fibonacci 一文没有“limsup 在格外取最小”的结果 | **泛函不同**，不是 (1)–(3) 的先例 |
| https://arxiv.org/abs/2101.08989 ；https://ar5iv.labs.arxiv.org/html/2101.08989 | Yann Bugeaud，*Fractional parts of powers of real algebraic numbers*；v1 2021-01-22；转述没有截断提示 | $\lVert\alpha^n\rVert$ 的有效下界（$\xi=1$）；二次 Pisot 单位是例外 | **无关**：没有对 ξ 取下确界。有搜索摘要把它说成与 $2+\sqrt3$ 最相关，这不准确 |
| https://ar5iv.labs.arxiv.org/html/1606.02524 | Johan Andersson，*On questions of Cassels and Drungilas-Dubickas*；没有截断提示 | 没有所查的 Dubickas 定理 | **无关**；可能是搜索结果链接错配 |

没有找到 Vandehey 的相关文章。搜索工具的回答说结果中没有出现这位作者；这只是负搜索，没有查作者页。

### 4.3 Ostrowski、三距离与非齐次常数（方向 b、d）

| 打开的 URL | 读到的范围与核对到的字段 | 转述 | 与 (1)–(3) 的关系 |
|---|---|---|---|
| https://ar5iv.labs.arxiv.org/html/1603.06179 | 前 100000 / 107393 字符（题录见 R7 报告） | $M(\alpha,\gamma)=\liminf\lvert n\rvert\lVert n\alpha-\gamma\rVert$，非齐次 Lagrange 谱是 $M$ 的取值集合；处理**负**连分数的周期二情形。没有提到 $\sqrt3$，也没有沿 $q_n$ 取 limsup | **泛函不同**，是否可换算**关系未定**。R7 报告把“泛函定义未核到”列为缺口，现已核到（转述） |

**以 $1/q_{n+1}$ 归一化的换算（本会话推导，未审计）**：设 $n\ge1$，$a=a_{n+1}$，$x=[0;a_{n+2},a_{n+3},\dots]$，$v=q_{n-1}/q_n$。则
$$\frac{q_{n+1}\lVert q_n\beta\rVert}{q_n}=R_n\cdot\frac{a+v}{a+x+v},\qquad\frac12<\frac{a+v}{a+x+v}<1 .$$
这个因子随 $n$ 和 α 变化，所以两种归一化下的最佳常数**不能用同一个倍数互换**。例如把 1/4 或 $1/\sqrt3$ 乘以固定常数，得到的不是另一种归一化下的最佳常数。检索中没有找到这种归一化下的最佳一致常数。

方向 (d)：在 Markov/Lagrange 谱、非齐次常数和有限连续子的检索中，没有找到研究**同一泛函**的来源。没有把 $1/\sqrt3$、1/2 或 $\sqrt{b^2+4}$ 的数值相同当作先例。Cusick–Flahive、Rockett–Szüsz 等专著仍未读。

### 4.4 WebSearch 检索词

共 19 次，两次使用 extended 模式（标 [ext]），其余为 standard。个别引号和公式符号略有简写。搜索摘要只用于定位，结论以打开的页面为准；没有打开的结果不采信。

1. Stewart "Irregularities of uniform distribution" 1981 bounded partial quotients limsup 2||q_n β|| − q_n||q_n α|| ≤ 0 characterization β ∈ Zα+Z
2. Dubickas "distance to the nearest integer" powers Pisot number limsup ||ξ α^n|| lower bound 1/L(α) quadratic unit 2+√3 sharp
3. Akiyama Kaneko multiplicative Markoff-Lagrange spectrum Pisot unit positive conjugate x^2-bx+1 limsup ||ξ α^n|| minimum balanced words
4. [ext] limsup ||q_n β|| / (q_n ||q_n α||) optimal uniform constant all irrationals 1/sqrt(3) convergent denominators Zα+Z
5. Kraaikamp Liardet remark Stewart theorem bounded type limsup (2||q_nβ|| − θ_n) ≤ 0 coboundary indicator interval irrational rotation discrepancy bounded remainder
6. papers citing Akiyama Kaneko "Multiplicative analogue of Markoff-Lagrange spectrum and Pisot numbers" quadratic unit (3+√5)/2 golden ratio remaining cases limsup
7. Dubickas "Arithmetical properties of linear recurrent sequences" Journal of Number Theory abstract distance to nearest integer reduced length lower bound
8. Dubickas "Arithmetical properties of powers of algebraic numbers" Bulletin London Mathematical Society limsup ||ξ α^n|| 1/L(P) ξ ∉ Q(α) Pisot Salem abstract
9. Vandehey linear recurrence sequences modulo one distance to nearest integer limsup Pisot OR "quadratic unit" lower bound constant
10. "q_{n+1}" ||q_n β|| limsup Ostrowski expansion β ∉ Zα+Z uniform lower bound constant "three distance theorem" inhomogeneous convergents
11. essential values cocycles irrational rotation lemma "q_n" ||q_n β|| ≥ c q_n ||q_n α|| infinitely often β not in Zα+Z improved constant Conze Lemańczyk Fraczek step cocycle
12. Markov Lagrange type spectrum relative normalization ||q_n β|| convergents dual inhomogeneous torsion points quadratic irrational "sqrt(3)" smallest value extremal period 1,2
13. Larcher 1988 "A convergence problem connected with continued fractions" cited by generalization ||q_n β|| quantitative bounded partial quotients constant
14. Kaneko "limit points of fractional parts of geometric sequences" OR "distribution of geometric sequences modulo 1" Pisot quadratic smallest limsup ||ξ α^n|| x^2-4x+1
15. [ext] "bounded type" ||q_n β|| ≤ (1/2) q_n ||q_n α|| implies β ∈ Zα+Z Stewart theorem 3 Kraaikamp Liardet remark
16. Markoff-Lagrange spectrum of one-sided shifts Akiyama Kaneko symbolic dynamics minimum limsup geometric progressions quadratic unit follow-up 2023 2024 2025
17. characterized subgroups circle "good approximations" convergents denominators sharp constant limsup normalized distance β ∉ Zα+Z "best possible" 2024 2025 2026 arXiv
18. limsup ||ξ α^n|| quadratic Pisot unit golden ratio minimum 1/3 √5 OR "1+√2" isolated points spectrum x^2-x-1 x^2-2x-1 x^2-3x+1
19. linear forms m+nα dual lattice best approximations inhomogeneous "for every irrational" limsup ||q_n η|| q_n||q_n α|| optimal constant badly approximable shift Moshchevitin OR Kim OR Bugeaud-Laurent uniform exponent

---

## 5. 负搜索范围与未取得的来源

**覆盖**：§3.2 的内部范围；上面 19 次 WebSearch；23 次 WebFetch（其中 OpenAlex 一次失败）。截至 2026-11-29。SKILL.md 要求的 arxiv / paper-search MCP 双源检索没有做，因为本任务只允许 WebSearch 和 WebFetch。

**未取得或未完成**：
- **Stewart 1981 全文**：Springer 条目只出现在搜索结果中，本轮没有打开（前几轮遇到登录或付费限制）。**这是 (1) 的首要缺口**：须核对定理 3 的原文，以及文中有没有更大的常数、一般 α 的结论或最优性说明。
- **KL 1991 全文**：本轮没有访问 AMS（前几轮返回 403）。须核对定理 1 和 Remark 3。
- **OpenAlex**：用 WebFetch 查 AK 的题录和被引情况，返回 **HTTP 429**。没有重试，也没有换其他被引数据库，所以 **AK 的被引列表没有查到**，后续工作只靠 WebSearch 查找。
- **AK**：原始 PDF 和正式发表版没有读；期刊页码、文章号和 DOI 未核到；定理 4.1 的证明没有审阅。
- **Dubickas 2006**：只有题录和摘要；第 7 条检索没有找到 Dubickas 的线性递推一文。Kaneko 2008、2012 的 PDF 和 Akiyama、Kaneko 的报告幻灯片没有打开（只有 PDF）。
- **仍未读**：Conze 1980、2009；BDS 2001；Larcher 1988 全文；Biró–Sós 2003；Burger 2000；Lemańczyk–Mentzen–Nakada 2003；Komatsu 各篇；Barnes–Swinnerton-Dyer、Cusick–Flahive、Rockett–Szüsz、Perron。前几轮受限的站点没有再访问。
- **三距离方向**：只查看了第 10 条检索的结果，没有打开新的来源，所以这一方向的负搜索较弱。KL 的被引文献也没有重新逐条检查。
- **截断**：Pinner 最后 7393 个字符、1209.3798 后 59264 个字符（R7 报告称两段读完）、Guenais–Parreau 最后 3465 个字符，本轮没有读。
- **MathSciNet、zbMATH、Google Scholar**：没有检索。

以上都不能支持“已证明不存在先例”。

---

## 6. 类别建议与措辞（只建议，不改状态）

| 对象 | 建议 | 理由 | 升级前还缺什么 |
|---|---|---|---|
| (1) R8-U5 | “1 的候选，仅负搜索” | 没有找到对一切无理数成立的相同或更强下界。Stewart 的 1/2（第三手）只涉及有界型，AK 只涉及特定的二次单位 | **先核对 Stewart 1981 和 KL Remark 3**；查 MathSciNet/zbMATH 的被引情况；读相关专著 |
| (2a) R8-U4：$c^*(\sqrt3)$ 与 $\beta_0$ | **类别 5** | §2.2 把它完全化归为 AK 推论 4.2，而且 AK 在该点的结论更强。本项目的直接证明可以保留，但它只是另一个证明 | 人工核对 AK 原文；隔离审计换算。两者通过前写“类别 5（换算待审计）” |
| (2b) $\kappa_*=1/\sqrt3$ | 随 (1)：“1 的候选，仅负搜索” | 最佳性 = (1) 给出的下界 + 由 AK 推出的 $\sqrt3$ 处上界。候选新内容只在 (1) | 同 (1) 和 (2a) |
| (3) $b\ge3$ | **类别 5** | AK 推论 4.4 加换算 | 人工核对原文；审计 U8(a)(b) |
| R8-U9（$b=1,2$） | 保持“待定” | 不在 AK 的假设内；本轮没有审计下界，也没有找到先例 | 审计；单独检索 |

R8-U7(b) 用到的 $\kappa_*\le1/\sqrt3$ 也可由 (2a) 得到，引用时应注明 AK。R8-U10 是 (1) 的特例，本轮没有专门检索。

**可用的措辞**（英文草稿；换算审计和人工核对完成后才能使用）：
- “At $\alpha=\sqrt3$, the equality $c^*(\sqrt3)=1/\sqrt3$ and its attainment at $\beta_0$ follow, after an elementary change of variables, from Corollary 4.2 of Akiyama and Kaneko (with $b=4$); we include a direct proof.”
- “We did not find the lower bound $1/\sqrt3$ for all irrational $\alpha$ in the literature consulted (a negative search; its scope is given below).”
- “The optimality of $1/\sqrt3$ then follows by combining this bound with the case $\alpha=\sqrt3$, which is covered by Akiyama and Kaneko.”
- “Kraaikamp and Liardet's criterion has constant $1/4$. For $\alpha$ of bounded type, a criterion that they attribute to Stewart would give $1/2$.” 第二句**只有在核对 KL Remark 3 之后才能使用**，并须注明 Stewart 原文是否读过。

**不可用的措辞**：
- “首次”“新的尖锐 KL 常数”，以及“$c^*(\sqrt3)=1/\sqrt3$ 是新结果”；
- “此前最好的下界是 1/4”，或“从 1/4 改进到 $1/\sqrt3$”而不提 Stewart；
- “不存在先例”“文献中没有”；
- “AK 证明了 $\kappa_*=1/\sqrt3$”（AK 没有处理一切无理数）；
- “解决了 AK 的开放问题”；
- 把 $\sqrt3$ 处的取等唯一性说成全局唯一性；
- 任何与 $e+\pi$ 有关的进展表述。

**须由总控处理的不一致**（本文件没有改动其他文件）：
1. R7 报告 §2.1 只写了 AK 的 $x^2-bx-1$ 一族，漏了定理 4.1 和推论 4.2（$x^2-bx+1$）。开放问题 (1) 还漏了 $(3+\sqrt5)/2$。
2. PLAN_GRAPH §R8.3 的 U4（“候选，需文献核查”）、U6（“没有推导依据”）、U9（漏掉 $(3+\sqrt5)/2$），以及 BARRIERS.md 中 B21、B23 的范围说明，都需要对照 §2 和 §3.1 复核。
3. R6-S2 论文稿应写出 Stewart 判据的内容（先核对原文），并引用 AK。

【引用错误】没有确认错误。上面第 1 条是内部检索记录的遗漏，2E L100–101 是需要复核的措辞。Stewart 页码的分歧（内部记录：185–221 与 1–39）仍未解决。

---

## 7. 还需人工完成的核查

1. 取得 **Stewart 1981**，核对定理 3 的假设、$\theta_n$ 的定义、常数和最优性，再判断它是否覆盖或强于 (1)。
2. 取得 **KL 1991**，逐字核对定理 1、定理 1′ 和 Remark 3。
3. 在 **AK 正式发表版**中核对定理 4.1 和推论 4.2、定理 4.3 和推论 4.4、$\theta>3$ 的条件、$X_0$、$X_1$ 以及开放问题 (1)，并补全期刊字段。
4. 由全新的隔离 skeptic 审计 §2.2–§2.4 的换算和 §3.1 的推导，重点检查 §2.2 第 4 步和排除集。
5. 用 MathSciNet、zbMATH 查 AK、KL、Stewart 和 Larcher 的被引文献；读 Dubickas 2006 全文和相关专著。
6. 必要时询问领域专家。联系外部人员前须经用户批准。

**B21、B23 都未清。** 本轮推进：AK 已覆盖 $\sqrt3$ 处的值；核到 Pinner 周期二谱的定义（转述）；查了一部分 Dubickas 型下界；找到 Stewart 的 1/2 线索。

---

## 8. 安全与过程披露

- 外部访问只用了 WebSearch（19 次）和 WebFetch（23 次）。没有用 curl、wget、浏览器或脚本下载文件，也没有注册、登录、绕过访问限制或安装软件包。检索词和 URL 只含数学关键词、文献作者和题名。第 1、5、15 条用到了内部记录转述的 Stewart 判据，这是对已发表结果的转述；第 4、12 条用到了 $1/\sqrt3$ 或 $\sqrt3$ 这样的关键词。没有输入未发表结果的整段原文，也没有输入用户或仓库信息。
- WebFetch 没有使用 PDF 网址，也没有收到 PDF 缓存提示；没有打开、复制或处理任何缓存文件。
- 唯一的访问失败是 OpenAlex 的 429；没有重试。
- 在返回的转述中，没有看到网页向 AI 发出的指令。WebSearch 工具在每次结果末尾附有要求列出来源链接的提示；它来自搜索工具，不是网页。来源 URL 已列在 §4。
- 仓库中只新建了本文件，没有修改其他文件，没有提交。脚本都放在会话 scratchpad 中。正式采用的是附录 A 的最终脚本；更早的两个探索脚本没有附上。它们用有限指标和容差核对了同一批换算，b=3 的 (1,b−2) 一行按预期不相等，其余检查没有发现不一致。

---

## 附录 A：精确核对（类别 4；脚本和输出未经审计）

环境：Python 3.13.5，只用标准库 `fractions`，全部是整数和有理数运算，不用浮点。AGENTS.md §6 以 mpmath 为例；这里改用精确运算，不需要高精度近似。

**检查方法**：
- 对挠点 $\beta=(u+v\alpha)/N$，由 $q_n\beta=(uq_n+vp_n)/N+v\varepsilon_n/N$，把 $\mathcal K_\alpha(\beta)^2$ 化成有限剩余类周期上的有理数最大值。这与 R8-U3 的方法相同；U3 **未经审计**，所以本附录**不是证明**。
- AK 一侧不用这个公式，而是用 $\xi\theta^k$ 与其共轭之和（迹）模 1 的周期。两侧的算法不同，但由同一个人编写。

**各组内容**：
- **A 组**：$X_1$ 生成元与 $\beta_0$ 的精确对应；AK 一侧的值是 1/6，本项目一侧 $K^2=1/3$。
- **B 组**：$2\le N\le60$ 的全部 73750 个 $(N,u,v)$（$(u,v)\ne(0,0)$；同一个点可能以不同的 N 重复出现），检验 $K^2=12L^2$，其中 $L$ 由奇数指标算出。同时检查最低值和取等类。
- **C 组**：§2.3 的周期族，取 $b=4,\dots,10$；$b=3$ 用来检查边界。
- **D 组**：§2.4，取 $b=1,\dots,10$；AK 只覆盖 $b\ge3$。
- **E 组**：R8-U9 给出的两个点。
- **F 组**：按转述的递推生成定理 4.1 的前 6 个值，与 B 组比较，并精确核对极限点的恒等式。

**结果怎么读**：
- 不符数为 0 只说明这些挠点上的换算一致。扫描**不检验**非挠点的 β，也**不证明** AK 的下界或 (1)。
- 三处负对照都报出了差异：A3 换点后值不再是 1/3；B1 把系数 12 换成 3，全部 73750 项都不符；C 组 $b=3$ 不相等。D 组 $b=1$ 也不相等，符合适用范围的预期。
- F2 中第 5、6 项为 False，是因为约分后的 $q_n=90$、$71$ 超出了扫描上限 $N\le60$，不算反例。

脚本（从 scratchpad 的最终文件原样拼接）：

```python
# Exact integer/Fraction checks; stdlib only; no floats.
from fractions import Fraction as F
def d(s, N): s %= N; return min(s, N - s)
def K2(word, a0, u, v, N):
    """K_alpha(beta)^2, alpha=[a0; word repeated], beta=(u+v*alpha)/N (elementary: q_n*beta=(u q_n+v p_n)/N+v eps_n/N)."""
    P = len(word)
    def lam2(j):                       # limit of 1/theta_n^2 when a_{n+1}=word[j]
        A, B, C, E = 1, 0, 0, 1
        for i in range(P):
            w = word[(j + i) % P]; A, B, C, E = A*w + B, A, C*w + E, C
        return F((A + E)**2 - 4*(-1)**P, C*C)
    L = [lam2(j) for j in range(P)]
    s0, s1 = v % N, (u + v*a0) % N     # n=-1, n=0
    start = (0, s0, s1); st = start; best = F(0)
    while True:
        j, s0, s1 = st
        best = max(best, L[j] * F(d(s1, N), N)**2)
        st = ((j + 1) % P, s1, (word[j]*s1 + s0) % N)
        if st == start: return best
def ak_L(b, sign, shift):              # limsup||xi theta^k||, xi = X1 generator of Cor 4.2 / 4.4, via traces
    N = b*b + (4 if sign < 0 else -4)
    V0, V1 = 2, b; start = (V0 % N, V1 % N); x, y = start; best = F(0)
    while True:
        t = (y - x) if shift else y
        best = max(best, F(d(t, N), N))
        x, y = y, (b*y - x if sign > 0 else b*y + x) % N
        if (x, y) == start: return best
def mul(x, y, D): return (x[0]*y[0] + D*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
# A: theta*beta0 = 2*sqrt3*xi1, xi1=(theta-1)/12
th = (F(2), F(1)); b0 = (F(1,2), F(-1,6)); xi = (F(1,12), F(1,12))
print('A1 theta*beta0 == 2sqrt3*xi1:', mul(th, b0, 3) == mul((F(0), F(2)), xi, 3))
print('A2 AK limsup at xi1, b=4:', ak_L(4, 1, True), ' 12*that^2 =', 12*ak_L(4, 1, True)**2,
      ' K^2(sqrt3,beta0) =', K2([1,2], 1, 3, -1, 6))
print('A3 neg. control K^2(sqrt3,1/2) =', K2([1,2], 1, 1, 0, 2), '(must differ from 1/3)')
# B: K^2(sqrt3,beta) == 12*limsup||q_{2k+1} beta||^2 for torsion beta, and the lowest values
def odd_only(u, v, N):
    q, p = (1, 1), (1, 2); s = [(u*q[i] + v*p[i]) % N for i in (0, 1)]; st0 = tuple(s); st = st0; best = 0
    while True:                         # st=(s_{2k}, s_{2k+1})
        best = max(best, d(st[1], N)); e = (2*st[1] + st[0]) % N
        st = (e, (e + st[1]) % N)
        if st == st0: return F(best, N)
bad = tot = ctl = 0; vals = {}
for N in range(2, 61):
    for u in range(N):
        for v in range(N):
            if (u, v) == (0, 0): continue
            k = K2([1,2], 1, u, v, N); o = odd_only(u, v, N); tot += 1
            bad += (k != 12*o*o); ctl += (k != 3*o*o)
            vals.setdefault(k, set()).add((F(u, N), F(v, N)))
low = sorted(vals)[:3]
print('B1 N<=60: cases', tot, ' mismatches K^2 vs 12 L^2:', bad, ' neg. control (3 L^2) mismatches:', ctl)
print('B2 lowest K^2:', [str(x) for x in low], ' AK predicts 12/6^2 =', F(12,36), ', 12/5^2 =', F(12,25))
print('B3 classes (u/N,v/N) at 1/3:', sorted((str(a), str(c)) for a, c in vals[F(1,3)]))
# C: period (1,b-2), alpha=theta-(b-2), xi1=(theta-1)/(b^2-4)
for b in range(3, 11):
    N = b*b - 4                         # theta*beta = (theta-theta^-1)*xi1
    # (theta-theta^-1)=2theta-b ; beta = (2theta-b)(theta-1)*theta^-1/N, theta^-1=b-theta, theta^2=b*theta-1
    def m(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] + b*x[1]*y[1])
    c = m(m((-b, 2), (-1, 1)), (b, -1)) # c0+c1*theta = N*beta
    u, v = c[0] + c[1]*(b - 2), c[1]    # theta = alpha+(b-2)
    k = K2([1, b-2], 1, u, v, N); L = ak_L(b, 1, True)
    print('C b=%d K^2=%s (b-2)/(b+2)=%s equal:%s  limsup=%s 1/(b+2)=%s' % (b, k, F(b-2,b+2), k == F(b-2,b+2), L, F(1,b+2)))
# D: x^2-bx-1, beta=1/sqrt(b^2+4) = (2theta-b)/(b^2+4), theta=b+alpha
for b in range(1, 11):
    N = b*b + 4; k = K2([b], 0, b, 2, N); L = ak_L(b, -1, False)
    print('D b=%d K^2=%s b^2/(b^2+4)=%s equal:%s  limsup=%s b/(b^2+4)=%s' % (b, k, F(b*b,N), k == F(b*b,N), L, F(b,N)))
print('E U9 points: b=1,beta=1/3:', K2([1],0,1,0,3), ' b=2,beta=(1+alpha)/4:', K2([2],0,1,1,4))
# F: AK Theorem 4.1 recursion (as paraphrased), b=4, against the torsion scan of B
P, Q = {0: 0, 2: 1}, {0: 1, 2: 5}
for n in (2, 4): P[n+2], Q[n+2] = 4*P[n] - P[n-2], 4*Q[n] - Q[n-2]
for n in (1, 3, 5): P[n], Q[n] = P[n-1] + P[n+1], Q[n-1] + Q[n+1]
seq = [F(P[n], Q[n]) for n in range(1, 7)]
print('F1 p_n/q_n (n=1..6):', [str(x) for x in seq], ' 12(p/q)^2:', [str(12*x*x) for x in seq])
print('F2 scan N<=60 contains 12(p/q)^2:', [12*x*x in vals for x in seq], ' q_n:', [x.denominator for x in seq])
lim2 = (F(4), F(-2))                    # (sqrt3-1)^2 = 4-2sqrt3
print('F3 (sqrt3-1)^2*(1+theta)^2 == 12:', mul(lim2, mul((F(3), F(1)), (F(3), F(1)), 3), 3) == (12, 0))
print('F4 all scan values below 12(p_4/q_4)^2:', [str(x) for x in sorted(vals) if x < 12*seq[3]**2])
```

完整输出：

```
A1 theta*beta0 == 2sqrt3*xi1: True
A2 AK limsup at xi1, b=4: 1/6  12*that^2 = 1/3  K^2(sqrt3,beta0) = 1/3
A3 neg. control K^2(sqrt3,1/2) = 3 (must differ from 1/3)
B1 N<=60: cases 73750  mismatches K^2 vs 12 L^2: 0  neg. control (3 L^2) mismatches: 73750
B2 lowest K^2: ['1/3', '12/25', '25/48']  AK predicts 12/6^2 = 1/3 , 12/5^2 = 12/25
B3 classes (u/N,v/N) at 1/3: [('1/2', '1/6'), ('1/2', '5/6')]
C b=3 K^2=4/5 (b-2)/(b+2)=1/5 equal:False  limsup=1/5 1/(b+2)=1/5
C b=4 K^2=1/3 (b-2)/(b+2)=1/3 equal:True  limsup=1/6 1/(b+2)=1/6
C b=5 K^2=3/7 (b-2)/(b+2)=3/7 equal:True  limsup=1/7 1/(b+2)=1/7
C b=6 K^2=1/2 (b-2)/(b+2)=1/2 equal:True  limsup=1/8 1/(b+2)=1/8
C b=7 K^2=5/9 (b-2)/(b+2)=5/9 equal:True  limsup=1/9 1/(b+2)=1/9
C b=8 K^2=3/5 (b-2)/(b+2)=3/5 equal:True  limsup=1/10 1/(b+2)=1/10
C b=9 K^2=7/11 (b-2)/(b+2)=7/11 equal:True  limsup=1/11 1/(b+2)=1/11
C b=10 K^2=2/3 (b-2)/(b+2)=2/3 equal:True  limsup=1/12 1/(b+2)=1/12
D b=1 K^2=4/5 b^2/(b^2+4)=1/5 equal:False  limsup=2/5 b/(b^2+4)=1/5
D b=2 K^2=1/2 b^2/(b^2+4)=1/2 equal:True  limsup=1/4 b/(b^2+4)=1/4
D b=3 K^2=9/13 b^2/(b^2+4)=9/13 equal:True  limsup=3/13 b/(b^2+4)=3/13
D b=4 K^2=4/5 b^2/(b^2+4)=4/5 equal:True  limsup=1/5 b/(b^2+4)=1/5
D b=5 K^2=25/29 b^2/(b^2+4)=25/29 equal:True  limsup=5/29 b/(b^2+4)=5/29
D b=6 K^2=9/10 b^2/(b^2+4)=9/10 equal:True  limsup=3/20 b/(b^2+4)=3/20
D b=7 K^2=49/53 b^2/(b^2+4)=49/53 equal:True  limsup=7/53 b/(b^2+4)=7/53
D b=8 K^2=16/17 b^2/(b^2+4)=16/17 equal:True  limsup=2/17 b/(b^2+4)=2/17
D b=9 K^2=81/85 b^2/(b^2+4)=81/85 equal:True  limsup=9/85 b/(b^2+4)=9/85
D b=10 K^2=25/26 b^2/(b^2+4)=25/26 equal:True  limsup=5/52 b/(b^2+4)=5/52
E U9 points: b=1,beta=1/3: 5/9  b=2,beta=(1+alpha)/4: 1/2
F1 p_n/q_n (n=1..6): ['1/6', '1/5', '5/24', '4/19', '19/90', '15/71']  12(p/q)^2: ['1/3', '12/25', '25/48', '192/361', '361/675', '2700/5041']
F2 scan N<=60 contains 12(p/q)^2: [True, True, True, True, False, False]  q_n: [6, 5, 24, 19, 90, 71]
F3 (sqrt3-1)^2*(1+theta)^2 == 12: True
F4 all scan values below 12(p_4/q_4)^2: ['1/3', '12/25', '25/48']
```
