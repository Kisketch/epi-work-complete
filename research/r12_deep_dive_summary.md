# R12 深挖汇总（2026-11-30；workflow wf_be4ad37f-e1b，11 智能体，158 tool uses，0 errors）

> 全量返回存档：`research/r12_workflow_full.json`。账本：`logs/ledger/ledger-R12.jsonl`。本轮没有新增推导、没有跑新计算、没有联网检索新文献、没有复跑 Lean/`#print axioms`、没有复跑证书；所有结论都是对已落盘材料的复述与综合。状态文件除本节记录外未改：没有新增 Bk/Dn，没有升级/降级任何节点，瓶颈标记仍在 R9-V1。

## 0. skill 部署

- 已部署 `Kisketch/open-math-research-skills` v3.3.0（`c407d7d`），原布局保留（`notes/` + `skills/` + `scripts/` + `tests/`，约 1.5M），位于 `open-math-research-skills/`。
- `py -I tests/test_suite.py` 10 tests OK；`pattern_triage.py match` 可跑。
- 曾误将 9 个 `math-*` 碎片拷入 `.claude/skills/` 与 `.agents/skills/`，已清理；两目录恢复原状（本项目技能与 Lean 官方快照技能不受影响）。

## 1. 一句总判断

**Paper 1 没有证明 e+π 有理，也没有证明无理；主轨无可用路线（ROUTE: NONE，R10 为 UNRESOLVED，R11 为 CLOSED_NONE）；当前瓶颈：主轨是 B1（e–π 关系空白），旁支标记仍在 R9-V1（L2_AUDITED，与 ROOT 无关）。**

## 2. 逐项对照表（AGENTS.md §7 口径）

| 结果 | 类别 | 核查状态 | 与已有文献关系 | 依据 |
|---|---|---|---|---|
| 仿射窗口周期、digit-shift、gcd-converse、黄金轨道有限谱、迹密度 | 声称 1，候选（禁写“新结果”） | 纸面互核，本轮未复跑 Lean；B21/B23 未清 | 若成立且新颖则为新结果，但与 ROOT 无关 | Paper 1 主论文；BARRIERS.md B21/B23 |
| R6-S2 `c*(α)=ν(W)` 且可达（`1/4≤ν≤1`） | 1 候选（仅本地负搜索） | L3（CI 46110437346，全量 9399 jobs，公理仅 base；本轮未复跑） | 块 Hurwitz 类，与 e+π 无关 | proofs/R6-S2.md；formal/R6_S2_main.lean |
| R6-S7 `m*≥1/2`，故一切 W `ν≥1/2`；R6-S4（inf=1/4）被此 REFUTED | 1 候选（仅本地负搜索） | L3（两轮隔离审计 + Lean，同基公理；本轮未复跑） | 常数不尖锐（已知最小约 0.7016），与 ROOT 无关 | proofs/R6-S7-mstar.md |
| R7-T1 一切 W `ν(W)≥2/3`（逐词严格 `>`） | 1 候选（仅本地负搜索） | L3（首审 PASSED_L2 + Lean R7T1；CI 46243212499；本轮未复跑） | 块 Hurwitz 类 `c*≥2/3`；尖锐性与 T2 未证 | proofs/R7-T1.md |
| R8-U5 一切无理数 `κ*≥1/√3`；R8-U4a 合成 `κ*=c*(√3)=1/√3`（β₀ 取到） | 1 候选（仅本地负搜索） | L3（Lean + letter_two 机器检查；CI 46258792789；本轮未复跑） | 每个 α 的 `c*` 未定、`ν_inf` 未定；与 e+π 无关 | proofs/R8-U5.md；proofs/R8-U4a.md |
| Schanuel(1,iπ)⇒e,π 独立⇒e+π 超越；Bertolin + π∈S；1/π∈E | 2 条件 | 仅文本逻辑检查 | 标准条件推论，非进展 | PROBLEM.md §0；Paper 1 条件节 |
| P1⟺{1,e,π} 线性无关；e+π∈ℚ⟺`n{-n!π}→1`；Dj/Rj/adaptive-strip/测度约化/cf-transducer | 3 等价改写 | 纸面成立；EscapeBoundary Lean 作者自报，本轮未复跑 | 重定坐标，未降难度 | PROBLEM.md EQ1–EQ4；THM-0001/0003 |
| R9-V1（θ=2+√3 换算 `K_√3=2√3·L(ξ)` + 陪集对应） | 3 换算（审计员建议） | L2_AUDITED（两次 PASSED_L2，未形式化；H_AK 未人核） | √3 处换算，与 ROOT/N6/P1 无关 | proofs/R9-V1-statement.md；proofs/R9-V1.md；experiments/R9-V1/ |
| R9-V2（V1 + H_AK ⇒ (i)–(iv)） | 2 条件 | L0（H_AK 仅转述；P1–P8 待人核 AK 原文） | 文献归属用，不改变 U4/U5 状态 | PLAN_GRAPH §R9.3–R9.4 |
| 分母界 q≥1e500018；q≤1000 区间；Farey 间隙 b<3635695100；B≤20, j≤80 | 4 有限排除 | Paper 自报，本轮未复算 | 只反映计算长度，非 π 专属性质；D17 已饱和 | Paper 1 分母界节；DEAD_ENDS.md D17 |
| 路线 A–D 障碍审计、4 桥排除、排除图、Meiburg Flint-Hills 个例、Alekseyev 方向修正 | 5 文献/审计 | 结构 skim，本轮未核原文 | 有用负地图，非证明 | Paper 1 相关章节 |

## 3. 当前瓶颈（诚实口径）

- **主轨瓶颈是 B1**（e–π 关系空白），不是 R9-V1。R10（UNRESOLVED，参数冲突族 D22–D28，只适用于所列构造）与 R11（NONE，仅适用于所查 15 候选）都不改变此判断。
- **旁支瓶颈标记仍在 R9-V1**（L2_AUDITED，建议类别 3），等用户决定（人工检查点 3延续）：V1 只做 √3 处换算与文献归属，不降低 U5 难度、不涉及 e+π、不改变 U4/U5 的证明状态。
- R8-U5（一致下界 `1/√3`）与 R8-U4a（√3 处上界与取到）合成 `κ*=1/√3`，但 B21/B23 未清（Stewart 1981、KL 1991、Komatsu、Pinner/Paudel-Pinner 换算、Barnes–Swinnerton-Dyer/Cusick–Flahive 未读；AK P1–P8 未人核），故一律禁写类别 1。
- 红队结论：V1(a)–(f)、U5 不等式、T1 不等式、U4a 上界在本轮文本核对中没有发现反例；但 V2 的等号/取等轨迹（AK-3 出处 P6）、ξ 范围（P2）、± 陪集（P4/P5）均为 REFUTED-conditional，必须先人核 AK 原文；R9-V1(b) 系数 2 无余量，不得加强；“T1⇒κ*≥2/3” 的外推被 U4a 反例否决（B26）。

## 4. 破局路线（hardest-case first；三线均不连 ROOT/N6/P1，不作任何 e+π 断言）

1. **[formalizer] R9-V1 形式化 + V2 人核闭环**（唯一能独立闭环的 L2→L3）：形式化 `proofs/R9-V1-statement.md` (a)–(f)，目标 `R9V1.main` 零 sorry、公理仅 base、过 CI siege 升 L3；V2 只证蕴含式 `V1+H_AK⇒(i)–(iv)`，H_AK 保持假设；F1/F2/F3 精确证书为门禁；B21/B23 明确不清、不作类别 1。成本：中。
2. **[prover+skeptic] R7-T2 `ν_inf=2/3` 非可达性**：`∀W ν(W)>2/3` 已有，构造显式词列 `W_k` 使 `ν↓2/3`；任何 `ν≤2/3` 精确证书即 REFUTE T1 并连带杀死本路线；失败预算 5 轮，两轮无陪集级下降即止损转 T4/U9。成本：高风险高回报。
3. **[strategist+human] B21/B23 新颖性清算 + T4 多块词**：补 Pinner/Paudel-Pinner 换算判定、Stewart 1981、Komatsu、Barnes–Swinnerton-Dyer/Cusick–Flahive 检索；人核 AK arXiv:1911.06170 正式版 P1–P8；T4 证 `c*=min(1,min m*)` 且可达，U2/U9 作校准束。成本：中大。

重启主轨的条件仍是 R10.11 F 节 + C.1（联系 e 与 π、清分母后小且可证非零的已证输入，或不等价于结论的独立矛盾），本轮六类主轨候选（Schanuel 实例、μ(π)>2、新加法恒等式、E/G 非成员性、Nesterenko 两点、Padé 耦合）逐项确认均未通过，不立新节点。

## 5. 没做到什么

- 未重跑 `lake build` / `#print axioms`：全部 L3 结论仍是作者自报 + CI 号引用。
- 未重跑 python-flint/mpmath 证书与分母界。
- 未打开 ZZ2020、Baker/Roth、Nesterenko1996、Komatsu、Stewart1981、KL1991、AK 原文、Bertolin2026、Fischler-Rivoal2026、OpenAI μ=2、Meiburg2022 等原文；书目字段一律未核到。
- 未读 Paper 2 全文；未做联网新文献检索。
- 未跑 R7-T2/T4/U2/U9 与 R9-V1 F1–F3 新反例搜索；未做新隔离 skeptic 重审。
