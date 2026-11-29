<!-- LOG-ONLY / NON-CANONICAL / DO NOT CITE -->
# R7-T1 / R6-S7 先例核查（清理 B23 第一轮）

> **LOG-ONLY / NON-CANONICAL / DO NOT CITE.** 检索记录，任何字段都不得直接抄入论文书目。
> 日期：2026-11-29。按 AGENTS.md §3 与 `.claude/skills/novelty-check/SKILL.md` 执行，接续 `artifacts/R6-S2/prior_art.md`，不重复其中已有的检索。
> **与 $e+\pi$ 的无理性无关。** 本文件不改任何节点状态。§2 中标为“本会话推导”的内容**未经审计**，不得当作结果引用。

**总判断（一句）**：在下述范围内，没有找到有限词不等式 R6-S7、R7-T1 的先例（**只是负搜索**），但找到一个换算后与 $c^*$ 直接相关的先例：Akiyama–Kaneko 的结果给出 $c^*([0;\overline b])=b/\sqrt{b^2+4}$（$b\ge3$；换算未审），它与块 Hurwitz 类不相交；没有文献说 1/4 已对一切无理数改进或已证最优，不过项目自己的引理 0 看来稍作修改就能得到 1/3（**未审**）。

**读取方式的限制**：WebFetch 由一个小模型转述页面，不是逐字原文。下文“全文（部分）”指转述覆盖了所列部分；定理号和常数都来自转述。正式引用前须由人对照原页。

---

## 1. 对照表

| 结果 | 类别 | 核查状态 | 与已有文献关系 | 依据 |
|---|---|---|---|---|
| R6-S7：$m^*\ge1/2$ | 建议保持“1 或 5 未定” | 负搜索未找到先例 | 内部已被 R7-T1 严格蕴含；外部未见相同陈述 | §3、§4.4 |
| R7-T1：逐词 $m^*>2/3$ | 建议写“1 的候选，仅负搜索”；B23 未清 | 负搜索未找到先例 | 外部未见相同陈述；与 Akiyama–Kaneko 的关系未定（§2.3） | §3、§4.4 |
| 推论：单块词块 Hurwitz 类 $c^*=\nu(W)>2/3$ | 建议写“1 的候选，仅负搜索” | 负搜索未找到先例 | 不得说成“首次得到尖锐 KL 常数”；必须讨论 Akiyama–Kaneko；$W=\varnothing$、$W=(1,1)$ 已有内部特例 | §2.1、§3 |
| $c^*([0;\overline b])=b/\sqrt{b^2+4}$（$b\ge3$） | 5（由文献推出的换算） | 定理经转述核到；换算是**本会话推导，未审**，数值见附录 | 来自 Akiyama–Kaneko 定理 4.3、推论 4.4 | §2.1、附录 A |
| 对一切无理数 $c^*\ge1/3$ | 未定（初等；可能是 5） | **本会话推导，未审** | 检索中未见，负搜索 | §2.2 |
| KL 的 1/4 判据 | 5 | 两处二手陈述核到，KL 原文未取得 | 归属未清（§4.1） | §4.1 |

**没做到**：没有证明不存在先例；没有取得 KL 原文；没有确定一切无理数的最优常数；没有查 MathSciNet 或 zbMATH。

【引用错误】本轮没有发现（没有系统审计各论文的参考文献）。需要注意：Bumby–Flahive 一文，arXiv 全文转述只列 2 位作者，prior_art.md 记录的 Crossref 列 3 位，**仍未核清**。

---

## 2. 关键发现

### 2.1 Akiyama–Kaneko：常数部分商情形的尖锐常数

**来源**：arXiv:1911.06170（摘要页；ar5iv 只读前 100000 字符；v6 HTML 分两段读到页尾）。
- **陈述（转述）**：$\mathcal L(\theta)=\{\limsup_n\lVert\xi\theta^n\rVert:\xi\in\mathbb R\}$。设 $\theta>3$ 是 $x^2-bx-1$ 的大根，另一根 $\theta_2<0$。定理 4.3 刻画了 $\mathcal L(\theta)\cap[0,b/(1+\theta^2)]$。推论 4.4：$X_0=\frac1{\theta-\theta_2}\mathbb Z[\theta]$，$X_1=\pm\frac{\theta}{b^2+4}+X_0$；若 $\xi\notin X_0$，则 $\limsup\lVert\xi\theta^n\rVert\ge b/(b^2+4)$。“$X_1$ 上取等”由 $X_1$ 的定义推出，附录 A 数值检查了一个代表点。
- **范围**：$\theta>3$ 等价于 $b\ge3$（本会话推导）。摘要写 $\alpha\ge3$，定理写 $\alpha>3$；在这一族中两者没有区别。v6 的开放问题 (1) 列出 $(1+\sqrt5)/2$ 与 $1+\sqrt2$，即 $b=1,2$。本轮没有找到后续解决。
- **书目**：Shigeki Akiyama、Hajime Kaneko，*Multiplicative analogue of Markoff-Lagrange spectrum and Pisot numbers*；v1 2019-11-14，v6 2021-06-20；备注写明将发表于 Advances in Mathematics，v6 对定理 2.2 有勘误。卷、页与期刊 DOI **未核到**。

**归一化对照（本会话推导，未审）**：

| 项 | 本项目 | Akiyama–Kaneko | 对应 |
|---|---|---|---|
| 序列 | $\alpha=[0;\overline b]=1/\theta$，$q_n=\frac{\theta^{n+1}-\theta_2^{n+1}}{\theta-\theta_2}$ | $\theta^n$ | $\xi=\frac{\theta\beta}{\theta-\theta_2}$ 是 $\mathbb R$ 上的双射，且 $q_n\beta-\xi\theta^n=-\frac{\theta_2^{n+1}\beta}{\theta-\theta_2}\to0$ |
| 归一化 | $1/\theta_n=[b;b,\dots]+q_{n-1}/q_n$（$\theta_n$ 是 KL 记号，不是 $\theta^n$） | 无 | $1/\theta_n\to\theta+1/\theta=\sqrt{b^2+4}$ |
| 排除集 | $\mathbb Z\alpha+\mathbb Z$ | $X_0$ | $\theta$ 是单位，$\xi\in X_0\iff\beta\in\mathbb Z[\theta]=\mathbb Z\alpha+\mathbb Z$ |
| 泛函 | $\mathcal K_\alpha(\beta)$ | $\limsup\lVert\xi\theta^n\rVert$ | $\mathcal K_\alpha(\beta)=\sqrt{b^2+4}\,\limsup\lVert\xi\theta^n\rVert$ |

所以 $b\ge3$ 时 $c^*([0;\overline b])=b/\sqrt{b^2+4}$，在 $\beta=1/\sqrt{b^2+4}$ 处达到。它大于 $2/3$（等价于 $5b^2>16$）。**判断**：对结果 (3) 而言，这是**另一类 α** 的先例。该类为有界型（见 B20），块 Hurwitz 类要求 $A_k\to\infty$，两类不相交，所以它既不蕴含我们的推论，也不被其蕴含。

### 2.2 1/4 对一切无理数能否改进

- **文献**：没有找到改进到 1/3、1/2、2/3 或其他常数的来源，也没有找到证明 1/4 最优的来源（负搜索）。找到的两处二手陈述都只写 1/4（§4.1）。
- **本会话推导（未审，没有节点）**：`artifacts/R6-S2/paper_draft.tex` 引理 0 的证明（L553 起）看来可以直接给出 1/3。
  - 设对充分大的 $n$ 有 $\lVert q_n\beta\rVert\le\theta_n/3$。用同一组记号，$|m_n|\le\frac13(\theta_{n+1}+a_{n+1}\theta_n+\theta_{n-1})$。
  - 由 (D2)，括号中三项都严格小于 1，所以 $|m_n|<1$，即 $m_n=0$。其余步骤不变，得到 $\beta\in\mathbb Z\alpha+\mathbb Z$。
  - 因此若审计通过，一切无理数都有 $c^*(\alpha)\ge1/3$，1/4 就不是一致的最优常数。KL 原文是否已指出这一点，**未核到**。
- **影响**：审计之前，不要写“从 1/4 改进到 2/3”或“1/4 是已知最好的一般下界”。一般下界能否达到 1/2 或 2/3，仍未解决：R7-T1 的证明依赖左边界 $X_0=0$（步 3–4），不能直接搬到一般无理数。
- **建议**：由总控决定是否立节点，走 skeptic → prover → 全新隔离 skeptic 的流程。

### 2.3 与有限词结果的关系：未定

$m^*(W)$ 是 Dirichlet 边界（$x_0=x_{\ell+1}=0$）下的有限极小极大；Akiyama–Kaneko 处理常系数递推的单侧序列与双侧极限词（平衡词、Christoffel 词）。两者递推相同，边界不同。$W=(b,\dots,b)$ 时两者能否互推，**关系未定**。定理 4.3 没有给出变部分商的情形。

---

## 3. 内部先例

grep 范围：`paper1_e_plus_pi/`、`paper2_spectral_gap_dimension/`（含 2D、2E、`split/`）、`papers/`、`research/`、`artifacts/`、`epi_formal/`、`registry/`、`verification/`；各组检索的目录和扩展名（.tex/.md/.lean/.csv/.txt 的子集）不同，没有查 PDF。第一次检索因 zsh 通配符报错，没有结果，已重跑。检索词分四组：(a) continuant、连续子；(b) Lagrange/Markov 谱、Perron 公式、Cusick、Pinner 等；(c) Kraaikamp、Liardet；(d) 分数 2/3。1/3 与“一切无理数”另在较小范围内查过。Paper 2 与 2E 的逐定理对照沿用 prior_art.md，本轮只通读了下表标“通读”的段落。

| 位置 | 内容 | 判断 |
|---|---|---|
| `proofs/R7-T1.md` L27 起（通读） | 命题 A：$v(r)>2/3$ | **推广** R6-S7 命题 1（`proofs/R6-S7-mstar.md` L16）；R6-S7 因此不宜单独作新颖性主张 |
| `epi_formal/EpiFormal/R7T1Gap.lean` L293、L334；`R7T1Cstar.lean` L18 | `propA`、`main_strict`、`cstar_gt` | **相同**（同一结果的形式化）。HEAD 866f9d6 写明 CI 待定；**本会话未复跑**。PLAN_GRAPH 仍写“未形式化”，请总控对账 |
| `artifacts/R6-S2/paper_draft.tex` L547–580（通读）；`proofs/R6-S2.md` L139–143；`R6S2Localize.lean` L216–231 | 引理 0 与 $c^*\ge1/4$ | 一般 α 的**较弱**下界；未见写成 1/3（见 §2.2） |
| Paper 2 L296–341（通读）；`split/src_sections/intro-2A.tex` L87 起、`intro-shared.tex` L130 起 | KL 1/4 判据与归一化比较 | 背景，无有限词结果 |
| Paper 2 thm:growing-rec-spectrum（L2624）；`split/src_sections/sec-growing.tex` L39 起 | $W=\varnothing$ | $c^*$ 推论的**特例**（沿用 prior_art.md） |
| 2E thm:full-spectra（L246）、thm:even-hurwitz（L366）；`FullConvergentSpectrum.lean` | $W=(1,1)$、$\alpha=e$；块边界递推 | 前者是**特例**，后者**无关**（沿用 prior_art.md；Lean 为作者自报，未复跑） |
| 2D L237–241（通读） | 连续子的镜像恒等式与拼接不等式 | **无关**；只是标准工具 |
| Paper 1 L961–968、L1007（通读） | 后缀连续子 $\ge F_{t+1}$ 等 | **无关**；没有剩余类上的极小极大 |
| Paper 1 L1038–1050（通读） | 黄金比轨道常数 $c_\varphi$ | **未见等价**：它是对二次数轨道逼近的 liminf；与 $\mathcal K_\alpha$ 的换算未做 |
| `DigitTailBound.lean` L31、L36 | 连续子 $\ge$ Fibonacci 数、$\ge$ 每个字母 | **无关** |
| `research/`、`artifacts/THM-0005`、`THM-0006` | THM-0005 读到 L55–125（含定理陈述与 KL 转述）；其余只看 grep 命中或沿用 prior_art.md | 后两者为 $W=\varnothing$ 的特例；`research/` 中没有相关结果 |

**结论**：除 R7 自己的文件外，没有找到 $m^*(W)$ 的相同、更强或等价结果（负搜索）。`Conze`、`Akiyama`、`Dubickas` 只在主论文与伴随论文目录、Paper 2（主稿、2D/2E、`split/`）、`artifacts/`、`research/`、`verification/` 与 BARRIERS.md 中查过（.tex/.md），没有命中相关引用。

---

## 4. 外部检索记录

“转述”指由 WebFetch 的小模型转述。每行第一列是实际打开的页面。

### 4.1 KL 判据及其被引文献

| 打开的 URL | 核对到的字段与读到的范围 | 定理转述 | 与结果的关系 |
|---|---|---|---|
| https://api.crossref.org/works/10.1090/S0002-9939-1991-1062392-7 | 题录：Cor Kraaikamp, Pierre Liardet，*Good approximations and continued fractions*，Proc. AMS 112，303–309，1991，期号 2，DOI 10.1090/s0002-9939-1991-1062392-7；Crossref 计被引 26，列 5 条参考文献（含 Larcher、Stewart） | 题录无定理 | 原文未取得 |
| https://api.openalex.org/works?filter=cites:W2010916804&sort=publication_date:desc&per-page=50&select=id,title,publication_year,doi | 题名列表：共 39 条；本会话逐条看了题名 | — | 从中追查了若干篇。prior_art.md 按题名与摘要判断它们不涉及**尖锐** KL 常数，本轮读到的部分与此一致；需要补充的是，其中两篇（下面两行）**陈述了** 1/4 判据 |
| https://arxiv.org/abs/1707.06080 ；https://ar5iv.labs.arxiv.org/html/1707.06080 | J.-P. Conze, M. Lemańczyk，*Centralizer and liftable centralizer of special flows over rotations*；v1 2017-07-19；相关 DOI 10.1088/1361-6544/aac6ab（期刊名、卷页未核到）。全文分两段读到页尾 | Lemma 2.3（不附证明，引 KL 1991 与 Conze 2009）：若最终 $\lVert q_n\beta\rVert\le\frac14q_n\lVert q_n\alpha\rVert$，则 $\beta\in\mathbb Z\alpha+\mathbb Z$。式 (24) 定义 $c_n(\beta)=\lVert q_n\beta\rVert/(q_n\lVert q_n\alpha\rVert)$ | **泛函相同**，$\limsup c_n(\beta)=\mathcal K_\alpha(\beta)$（$n$ 充分大时 $q_n\lVert q_n\alpha\rVert=\theta_n$）。没有改进，也没有谈最优性 |
| https://ar5iv.labs.arxiv.org/html/1209.3798 | J.-P. Conze, A. Piękniewska，*On multiple ergodicity of affine cocycles over irrational rotations*。全文分两段读到页尾 | Lemma 2.4 给出同一个 1/4 判据，不附证明，引 [Co80]、[La88]、[KrLi91]、[Co09]；有界型且 $\lVert q_n\beta\rVert\to0$ 时也有 $\beta\in\mathbb Z\alpha+\mathbb Z$ | 同上。**归属线索**：哪篇最先写出 1/4，未核到 |
| https://ar5iv.labs.arxiv.org/html/2011.03786 | P. Das, K. Bose，*Statistically characterized subgroups of the circle (II): continued fractions*。全文转述 | 引 Larcher 定理 1（有界部分商）和 KL 定理 1′（$\beta\in\mathbb Z\alpha+\mathbb Z\iff\lVert q_n\beta\rVert=o(\theta_n)$），没有定量常数 | KL 定理 1′ 的二手佐证 |
| https://ar5iv.labs.arxiv.org/html/1302.3075 | J.-P. Conze, J. Marco，*Remarks on step cocycles over rotations, centralizers and coboundaries*。全文转述 | $\lVert q_n\beta\rVert$ 与 Ostrowski 数字比值同阶，没有尖锐常数 | 相关背景 |
| https://ar5iv.labs.arxiv.org/html/math/0605250 | 题名与作者取自搜索结果：Guénais–Parreau，arXiv:math/0605250（摘要页未打开）。页面文字分三段读到页尾，但转述没有覆盖命题 1 的附录证明，也没有给出书目 | $\lVert q_nx\rVert$ 的可和性与趋零子群；Lemma 1 用到 1/2、1/4，但它们是 Ostrowski 数字的唯一性条件 | 归一化不同，没有看到 $c^*$ 型常数；附录**未核到** |
| https://ar5iv.labs.arxiv.org/html/0807.1455 | M. Beiglböck，*Strong characterizing sequences of countable groups*。全文转述 | 存在**某个**刻画序列，群外点的 limsup 距离 $\ge1/6$ | **不同**：序列可选，没有 $\theta_n$ 归一化 |
| https://arxiv.org/abs/2608.23801 ；https://arxiv.org/html/2608.23801 | P. Leonetti，*Complexity and Polishability of characterized subgroups on the unit circle*；2026-08-24。全文前 100000 字符 | 没有定量比较常数 | 无关；后 70962 字符**未读** |
| https://arxiv.org/abs/2501.15905 ；https://arxiv.org/html/2501.15905v1 | N. Chevallier, J.-P. Conze，*Ergodicity of cocyles over 2-dimensional rotations*；2025-01-27。前 100000 字符 | 没有 KL 型判据 | 无关；后 55026 字符**未读** |
| https://www.numdam.org/item/BSMF_1980__108__441_0 | Conze，*Ergodicité d'une transformation cylindrique*，Bull. SMF 108 (1980)，441–456，DOI 10.24033/bsmf.1928，MR 83e:28014，Zbl 0462.28013。只有题录 | — | PDF 是扫描件，WebFetch 没有返回可读文字，所以**未读** |

二手书目（只取自上述文献的参考文献表，原始页面未打开）：Conze 2009，*Recurrence, ergodicity and invariant measures for cocycles over a rotation*，Contemp. Math. 485，45–70；Larcher 1988，*A convergence problem connected with continued fractions*，Proc. AMS 103，718–722。两篇全文均未读。

### 4.2 Ostrowski 展开与非齐次逼近

| 打开的 URL | 核对到的字段与读到的范围 | 定理转述 | 与结果的关系 |
|---|---|---|---|
| https://arxiv.org/abs/2106.10712 ；https://arxiv.org/html/2106.10712v14 | Avraham Bourla，*Ostrowski Numeration, Alternating Expansions and Inhomogeneous Linear Approximation*；v1 2021-06-20，v14 2026-10-04。全文分两段（0–100000、100000–末尾） | 定理 4.1、4.2、5.1、5.4、5.9 与推论 5.6、5.7、5.12、5.14：整数与实数的 Ostrowski 展开，以及 $\lVert m\alpha-\beta\rVert$ 的单侧最优或前后向双侧逼近 | **不是先例**：它用 $m\alpha$ 逼近 β，没有 $\lVert q_n\beta\rVert/\theta_n$ 的 limsup 常数。书目转述中没有 Liardet（“Kraaikamp”只作为 Dajani–Kraaikamp 的作者出现）。第 6 节处理有理斜率的商恒等式，不是剩余类的极小极大 |
| https://arxiv.org/abs/1603.06178 ；https://ar5iv.labs.arxiv.org/html/1603.06178 | Chris Pinner，*Lower bounds on the two-sided inhomogeneous approximation constant*；v1 2016-03-20。全文分两段，含参考文献 | $M(\alpha,\gamma)=\liminf_{\lvert n\rvert\to\infty}\lvert n\rvert\lVert n\alpha-\gamma\rVert$，$\rho(\alpha)=\sup_\gamma M$；给出 $\rho$ 的下界 | **不同泛函**；换算关系未定。$\rho\le1/4$（Minkowski）与 KL 的 1/4 含义不同，不要混用 |
| https://ar5iv.labs.arxiv.org/html/2301.12270 | B. Paudel, C. Pinner，*An upper bound on the Inhomogeneous Approximation Constants*。全文转述 | 负连分数的 $R$ 为奇数时，给出 $\rho(\alpha)$ 的尖锐上界 | 同上 |
| https://ar5iv.labs.arxiv.org/html/2301.08825 | 同两位作者，*Bounding the Largest Inhomogeneous Approximation Constant*。全文转述 | 对 $R\ge3$ 给出 $\rho(\alpha)$ 的下界 | 同上 |
| https://arxiv.org/abs/1603.06179 | C. Pinner，*On the inhomogeneous spectrum of period two quadratics*；2016-03-20。仅摘要 | 完整刻画周期二二次数的非齐次谱，直到第一个极限点 | 摘要没有定义“非齐次谱”，泛函**未核到**；与周期词可能相关，**关系未定** |
| https://ar5iv.labs.arxiv.org/html/0710.0399 | R. T. Bumby, M. E. Flahive，*Inhomogeneous Diophantine approximation of some Hurwitzian numbers*。全文转述 | $L(\theta,\phi)=\liminf_{\lvert q\rvert\to\infty}\lvert q\rvert\lVert q\theta-\phi\rVert$（双侧）。定理 2.1、2.3、2.5 把它与收敛分子分母模 $n$ 的剩余类联系起来；式 (6) 是 Perron 型公式 $1/(q_i\lVert q_i\theta\rVert)=[b_{i+1};\dots]+[0;b_i,\dots]$；定理 3.3 推广 Komatsu 猜想 | **补上 B21 的一个缺口**：$L$ 是对全部整数的 liminf，**泛函不同**。Perron 权重与我们相同，但没有剩余类上的 $\max_i$ 极小极大；能否互推，**关系未定** |
| https://arxiv.org/abs/0710.0677 ；https://ar5iv.labs.arxiv.org/html/0710.0677 | 同两位作者，*The divided cell algorithm and the inhomogeneous Lagrange and Markoff spectra*；2007-10-03；MSC 11J70, 11J06, 11H16。摘要与全文转述 | 用 divided cell 算法处理二元非齐次型，取遍全部格点；转述中没有数值常数，也没有挠点定理 | 方法相邻，没有相同的极小极大。Barnes–Swinnerton-Dyer、Barnes、Pitman、Cusick–Flahive 出现在参考文献中，**原文均未读** |

### 4.3 $\limsup\lVert\xi\theta^n\rVert$ 谱

| 打开的 URL | 核对到的字段与读到的范围 | 定理转述 | 与结果的关系 |
|---|---|---|---|
| https://arxiv.org/abs/1911.06170 ；https://ar5iv.labs.arxiv.org/html/1911.06170 ；https://arxiv.org/html/1911.06170v6 | 见 §2.1；v6 分两段读到页尾 | 见 §2.1 | (3) 在常数部分商类上的**先例**（换算未审）；与 (1)(2) 的关系未定 |
| https://arxiv.org/abs/2204.10510 ；https://arxiv.org/html/2204.10510v5 | S. Akiyama, T. Kamae, H. Kaneko，*Exponential Diophantine approximation and symbolic dynamics*；v1 2022-04-22，v5 2025-01-29。全文转述 | 双曲多项式的谱是闭集；0 孤立当且仅当多项式双曲；定理 5 的显式最小极限点要求多项式扩张 | $x^2-bx-1$ 不是扩张的，定理 5 不适用；没有连分数分母，也没有变部分商的尖锐常数 |
| https://arxiv.org/abs/1112.6142 | V. Zhuravleva，*Diophantine approximations with Fibonacci numbers*；2011-12-28。仅摘要 | 对 $\lVert F_n\alpha\rVert$ 的 inf 与 liminf、$\lVert\varphi^n\alpha\rVert$ 的 liminf 给出最优**上界** | **不同**：是 inf/liminf 的上界，不是 limsup 的下界。不给出 $c^*$ |

Dubickas 的 $1/L(P)$ 型下界、Kaneko 的相关文章和 Zhuravleva 的 arXiv:1406.0518 只在搜索结果中出现，**没有打开**。按搜索摘要，Dubickas 型方法可能与 §2.2 的论证相近（未核到），下一轮应当读。

### 4.4 有限连续子（结果 (1)、(2)）

检索词见下面第 8、10、16、17、26、27 条（第 8 条只涉及 Perron 公式与非齐次谱）。命中的主要是 Zaremba 猜想、Kan 的连续子极值、Dedekind 和的大小、三距离定理、三对角矩阵逆的公式与 Markov/Lagrange 谱。**除第 8 条带出的 arXiv:0710.0677（见 §4.2）外，其余命中都没有打开，只看了搜索结果。** 其中没有看到对非零剩余类的加权极小极大不等式，所以这一方向的负搜索比较弱。

检索线索（本会话观察，未审）：$c_ic_i'/K$ 形如三对角矩阵逆的对角元，可换用 tridiagonal inverse、discriminant group、Hirzebruch–Jung 等词检索；第 16 条只试了一次。

### 4.5 WebSearch 检索词

共执行 35 次检索（下面 31 个编号，其中第 29 条含 5 次）。标 [ext] 的 4 次使用 extended 模式，其余为 standard。以下去掉了部分引号与公式符号，个别措辞略有简写；编号不代表执行顺序。

1. Kraaikamp Liardet "Good approximations and continued fractions" improvement constant characterize Zα+Z ||q_n β|| limsup optimal constant
2. [ext] "Kraaikamp" "Liardet" theorem ||q_n β|| "1/4" q_n||q_n α|| improve constant sharp characterizing sequence convergent denominators subgroup circle
3. Biró Deshouillers Sós "Good approximation and characterization of subgroups of R/Z" quantitative constant ||q_n β|| convergent denominators
4. Beresnevich Haynes Velani Ostrowski expansion sums of reciprocals fractional parts "q_n" gamma inhomogeneous explicit constants lower bound norm n alpha - gamma Ostrowski digits
5. Cobeli 2009 lemma "q_n" β ∈ Zα+Z continued fraction denominators "Kraaikamp" "Liardet" "1/4" lemma Littlewood OR "Co09"（“Cobeli”是第 2 条的搜索摘要给出的误配；1707.06080 的书目表明 Co09 是 Conze 2009）
6. limsup "c_n(β)" OR "||q_n β||/(q_n ||q_n α||)" lower bound β not in Zα+Z centralizer special flows over rotations Kraaikamp Liardet improvement constant
7. Conze 2009 "Recurrence, ergodicity and invariant measures for cocycles over a rotation" lemma ||q_n β|| ≤ c q_n||q_n α|| implies β ∈ Zα+Z
8. dynamical inhomogeneous Lagrange spectrum Markov spectrum inhomogeneous minima indefinite binary quadratic forms Perron formula doubly infinite continued fraction torsion points rational points spectrum gap
9. Guenais Parreau eigenvalues of transformations arising from irrational rotations and step functions, ||q_n β|| a_{n+1} characterization Zα+Z series condition Ostrowski convergent denominators constant
10. continuants inequality residue "modulo" continuant finite continued fraction min max ||q_i a/q|| convergent denominators of rational number lower bound all residues
11. [ext] Conze "Recurrence, ergodicity and invariant measures for cocycles over a rotation" HAL OR arXiv full text β denominators Zα+Z lemma step function irrational rotation
12. "Kraaikamp" "Liardet" 1991 q_n Zα+Z lemma ergodic cocycle rotation "1/4" OR "1/2" OR "1/8" ‖q_nβ‖ improved lemma Merrill Oren step function
13. J.-P. Conze 1980 "Ergodicité d'une transformation cylindrique" Bull. Soc. Math. France 108 numdam
14. Larcher "A convergence problem connected with continued fractions" Proc. Amer. Math. Soc. 103 1988 ||q_n β|| → 0 bounded partial quotients
15. Cusick Rockett Szüsz "On inhomogeneous Diophantine approximation" J. Number Theory liminf n||nα-γ|| continued fraction algorithm constant
16. inverse of tridiagonal matrix continuants discriminant group diagonal entries K_{i-1}K'_{i+1}/K lower bound distance nearest integer nonzero element cyclic quotient singularity continued fraction
17. three distance theorem continued fraction rational a/q minimax over residues "q_i" weighted max nearest integer distance Dedekind sums best lattice points Zaremba index lower bound convergents denominators multiples
18. Moshchevitin inhomogeneous approximation "convergent denominators" OR "denominators of convergents" ||q_n η|| Khintchine constant badly approximable shift lower bound optimal constant
19. characterized subgroups of the circle group continued fraction denominators quantitative "Kraaikamp" "Liardet" theorem constant rate of convergence ||q_n x|| survey Dikranjan Di Santo
20. [ext] "β ∈ Zα + Z" if and only if ‖q_nβ‖ ≤ "1/2" OR "1/3" OR "2/3" q_n‖q_nα‖ for all large n sharp constant Larcher Kraaikamp Liardet generalization
21. Veech Kronecker-Weyl theorem modulo 2 ||q_k θ|| convergent denominators criterion β ∈ Zα+Z Ostrowski expansion b_k/a_{k+1} quantitative
22. Stewart 1981 "Irregularities of uniform distribution" theorem bounded partial quotients ||q_n β|| → 0 implies β ∈ Zα+Z characterization
23. Burger "On Simultaneous Diophantine Approximation in the Vector Space Q+Qα" Journal of Number Theory 2000 abstract convergents ||q_n β||
24. Frączek Lemańczyk "Smooth singular flows in dimension 2 with the minimal self-joining property" OR Aaronson "Invariant measures and asymptotics for some skew products" Kraaikamp Liardet ||q_nβ|| lemma constant
25. "Semisimple extensions of irrational rotations" Lemańczyk Mentzen Nakada Studia Math 2003 ||q_n β|| q_n||q_n α|| lemma β ∉ Zα+Z
26. Kan continuants inequality "continuant" residues finite continued fraction rational points ||K_i x|| nonzero residue class lower bound "nearest integer" lemma Zaremba conjecture Korobov
27. Dedekind sums continued fraction convergents minimax residues modulo q "max" "min" sawtooth continuants bound over nonzero residues
28. Dubickas distance to nearest integer linear recurrence sequence limsup ||ξ α^n|| lower bound Pisot number constant 1/L(P) sharp golden ratio Fibonacci
29. 以下各条都与 limsup 谱有关：
    - limsup ||F_n x|| Fibonacci numbers nearest integer smallest limsup x not in Z+Zφ optimal constant linear recurrence "nearest integer"
    - Akiyama Kaneko "Multiplicative analogue of Markoff-Lagrange spectrum" quadratic units limsup ||ξ α^n|| minimum limit point discrete part sequel cited by Markoff-Lagrange spectrum of one-sided shifts
    - Markoff-Lagrange spectrum limsup ||ξ α^n|| golden ratio (1+√5)/2 OR 1+√2 minimum limit point quadratic unit remaining cases Kaneko Akiyama open problem solved
    - [ext] limsup ||q_n β|| spectrum "denominators of the convergents" Markoff-Lagrange type spectrum irrational rotation balanced words minimum value β not in Z+Zα
    - Zhuravleva Diophantine approximations Fibonacci numbers Pisot linear recurrences limsup OR liminf ||F_n α|| "Akiyama" "Thurston" OR "Kaneko" sharp constants quadratic recurrence x^2-bx-1
30. Cusick Flahive "The Markoff and Lagrange spectra" inhomogeneous chapter OR Rockett Szüsz "Continued Fractions" inhomogeneous approximation constant 1/32 convergent denominators theorem
31. Komatsu inhomogeneous diophantine approximation Hurwitzian continued fraction convergent residues modulo M(θ,φ) explicit value n^2 limsup of ||q_n φ||

---

## 5. 负搜索范围与未取得的来源

**覆盖**：上述内部范围；35 次 WebSearch；§4 各页面；Crossref 题录 1 条；OpenAlex 被引列表 1 份。截至 2026-11-29。SKILL.md 要求的 arxiv / paper-search MCP 双源检索没有做；按本任务的规定，只用了 WebSearch 与 WebFetch。

**未取得**：
- **KL 1991 原文**：AMS 页面 403。定理 1 的原文、是否讨论最优性、是否已有更大常数，均未核到。THM-0005 草稿自称读过全文，并称其中没有尖锐性例子，也没有声称 1/4 最优；本会话无法复核。
- **Conze 1980**：扫描 PDF 没有可读文字。**Conze 2009**：作者主页连接失败（Socket is closed），没有重试。**Larcher 1988**：AMS 返回 403 之后没有再访问该站。
- **BDS 2001**：core.ac.uk 返回 403，Lemma 4.1 仍未核到。core.ac.uk 上另一篇非齐次逼近文章（编号 328818424，题名与作者未核到）也返回 403。
- **ResearchGate 的 KL 页面**：403。**Stewart 1981**：本轮只搜索；上一轮遇到登录要求。
- **Lemańczyk–Mentzen–Nakada 2003**：PDF 没有返回可读文字。
- **未打开**：Komatsu 各篇全文（只有搜索结果）；Cusick–Rockett–Szüsz 1994、Cusick–Flahive、Rockett–Szüsz、Barnes 与 Swinnerton-Dyer、Pitman、Perron；Moshchevitin 的论文；Beck–Chen–Yang、Veech；Burger 2000、Biró–Sós 2003；Frączek–Lemańczyk 2008、Aaronson 等 2002；Dubickas、Kaneko、Zhuravleva 1406.0518；被引列表中的其余文章。
- **MathSciNet、zbMATH、Google Scholar**：没有检索。

以上都不能支持“已证明不存在先例”。

---

## 6. 类别建议（不改状态）

| 对象 | 建议 | 理由 | 还缺什么 |
|---|---|---|---|
| R6-S7 | 保持“1 或 5 未定”；成文时作为 R7-T1 的较弱前身 | 已被 R7-T1 严格蕴含；外部负搜索 | 与 R7-T1 相同 |
| R7-T1 | “1 的候选，仅负搜索”，**不能直接定为类别 1** | 范围内没有相同陈述；但证明初等，有限连续子方向的外部检索较弱，关键专著未读 | 有限词方向的专门检索；Cusick–Flahive、Rockett–Szüsz、Barnes–Swinnerton-Dyer；§2.3 的关系 |
| $c^*$ 推论（单块词块 Hurwitz 类） | “1 的候选，仅负搜索” | 没有找到该类的先例；但常数部分商类已有尖锐值，$W=\varnothing$ 与 $W=(1,1)$、$\alpha=e$ 有内部特例 | KL 原文；Komatsu 与 Pinner 泛函的关系；§2.1 换算的审计；§2.2 的 1/3 审计 |

**成文注意**（总控决定）：讨论 $c^*$ 时，引用 Akiyama–Kaneko，以及 Conze–Lemańczyk、Conze–Piękniewska 对 1/4 判据的陈述（引用前由人核对原页）。“第一个尖锐 KL 常数”不要写。§2.2 审计之前，也不要把“1/4 → 2/3”写成对最佳已知下界的改进。

---

## 7. B23 与 B21 的剩余项

**B23：未清。**
- 已推进：确认 Pinner、Paudel–Pinner 与 Bumby–Flahive 的 $M$/$L$ 是对全部整数的 liminf；读完 Bourla，不是先例；新增 Akiyama–Kaneko 谱这一方向。
- 未清：(i) §2.3 的关系；(ii) Barnes–Swinnerton-Dyer、Cusick–Flahive、Rockett–Szüsz、Perron 原文；(iii) Pinner 的周期二谱（1603.06179）正文；(iv) Dubickas 型下界；(v) MathSciNet 与 zbMATH；(vi) 有限连续子方向的进一步检索。

**B21：未清。**
- 已推进：Bumby–Flahive 的 $L$ 定义已核到（转述），它与 KL 泛函不同，两者没有已知的换算。
- 未清：Komatsu 各篇的定理公式；两种泛函能否互推；Bumby–Flahive 的作者名单；Stewart 1981；KL 原文；1/4 判据的归属（Conze 1980、Larcher 1988、KL 1991、Conze 2009）。

---

## 8. 安全与过程披露

- 没有使用 curl、wget、浏览器或脚本下载文件；网络访问只有 WebSearch 与 WebFetch。没有登录，也没有绕过访问限制。检索词与 URL 中没有个人信息。
- **PDF**：对 4 个 PDF 网址调用过 WebFetch。numdam 的 Conze 1980（1.2MB）和 umk.pl 的 Lemańczyk–Mentzen–Nakada（248.3KB）被它**自动缓存**到会话的 tool-results 目录；本会话没有打开、复制或处理缓存文件，返回的文字也不可读，没有使用。core.ac.uk 的两个 PDF 在同一批并行调用中返回 403，没有缓存。
- **403 与失败**：AMS、core.ac.uk（2 次）、ResearchGate 返回 403，雷恩大学主页连接失败。这些站点都没有再次访问。
- **网页中的指令样文字**：OpenAlex API 的返回中有一段提示，按转述是建议 AI 代理用邮箱申请 API key（没有拿到逐字原文）。**没有照做**，也没有提供任何邮箱。
- 只新建了本文件；没有修改其他文件，没有提交。脚本只写在会话 scratchpad 中。

---

## 附录 A：§2.1 归一化换算的数值检查（类别 4）

**只检查**在 $\beta=1/\sqrt{b^2+4}$ 处比值是否趋于 $b/\sqrt{b^2+4}$，$b=3,\dots,8$；**不检验**下界，下界只来自推论 4.4。本环境没有 mpmath，也没有安装新包，改用 Python 3.13.5 标准库 `decimal`（400 位）。

第一次运行只取 $n\ge101$，预设容差 $10^{-60}$；$b=3$ 一行返回 **False**，其余为 True。我没有放宽容差，而是增加 $n\ge131$ 的窗口并打印偏差。$b=3$ 的偏差从 1.8E-55 降到 5.4E-70，与余项指数衰减一致，说明第一次的 False 只是窗口取得太早。下面是第二版脚本及其完整输出。

```python
from decimal import Decimal as Dm, getcontext
getcontext().prec = 400
for b in range(3, 9):
    s = Dm(b*b + 4).sqrt()
    beta, alpha = 1/s, 2/(b + s)        # alpha = 1/theta = [0; b, b, ...]
    q0, q1, p0, p1, r = 1, b, 0, 1, []
    for n in range(1, 160):
        t = q1*abs(q1*alpha - p1)       # theta_n (KL)
        x = q1*beta
        r.append(abs(x - x.to_integral_value())/t)
        q0, q1, p0, p1 = q1, b*q1 + q0, p1, b*p1 + p0
    for w in (100, 130):                # r[w:] means n >= w+1
        m = max(r[w:])
        print(b, 'n>=%d' % (w+1), str(m)[:17], str(b/s)[:17], '%.1E' % abs(m - b/s), abs(m - b/s) < Dm(10)**-60)
```

```
3 n>=101 0.832050294337843 0.832050294337843 1.8E-55 False
3 n>=131 0.832050294337843 0.832050294337843 5.4E-70 True
4 n>=101 0.894427190999915 0.894427190999915 6.6E-67 True
4 n>=131 0.894427190999915 0.894427190999915 1.8E-84 True
5 n>=101 0.928476690885259 0.928476690885259 2.8E-76 True
5 n>=131 0.928476690885259 0.928476690885259 2.7E-96 True
6 n>=101 0.948683298050513 0.948683298050513 3.8E-84 True
6 n>=131 0.948683298050513 0.948683298050513 2.9E-106 True
7 n>=101 0.961523947640823 0.961523947640823 6.3E-91 True
7 n>=131 0.961523947640823 0.961523947640823 7.9E-115 True
8 n>=101 0.970142500145331 0.970142500145331 7.3E-97 True
8 n>=131 0.970142500145331 0.970142500145331 2.0E-116 True
```
