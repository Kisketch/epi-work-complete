# audit3 notes (in progress)
- sha256 of current paper_draft.tex verified = 1f890d31...; old 3a2228b = 661e5330...

## Stage 1: own view from the diff, abstract, intro, 1.1, Sec. 10.4-end, and README
(Written before opening audit2/, ledgers, PLAN_GRAPH. CLAUDE.md, memory index, commit titles and the task
text were injected before this. README "Repair round 1" list was read together with the paper, so my view was NOT
formed independently of the author's list of corrections.)
Points to check in the sources:
 P1 intro l.171-173: does D5 say theta_n := q_n||q_n alpha||? does D5 contain c*>=1/4?
 P2 l.371-374 R9-V1 audit history vs PLAN_GRAPH + ledger
 P3 l.350 Stewart wording vs r8 report
 P4 l.422 "abstracts queried for only 7" vs prior_art.md l.121
 P5 l.465-468, l.2317-2330 categories vs PLAN_GRAPH table, r7/r8 reports
 P6 "defect" (mu_j) consistency in Sec. 8, 9, numerics
 P7 (F3) really gives uniqueness?
 P8 Lean names abs_eps_rec, q_mul_abs_eps, Sys.params, Sys.S_eq; which of Step 1 facts come from where
 P9 "Step 9 of the proof of Prop upper" - where is Step 9?
 P10 scope item "Internal audit of this version": title says "this version", the audit covered 661e5330; what
     exactly had the auditor seen (audit2/)? "no gap in the printed proofs" - scope?
 P11 other audits (R7-T1, R8-U4a): were they also not fully blind?
 P12 2026-11-28 audit: what exactly is recorded as found correct?

## Stage 2 (after opening audit2/, audit_*, PLAN_GRAPH records, ledger-R6/R9, r7/r8 reports, D5)
 P1 ok (D5 l.60-72 contains the definition of theta_n; general-alpha deduction/comparison not in that summary;
    D5's comparison remark l.102-111 compares the definitions only for (e-1)/2 -> optional at most)
 P2 ok vs PLAN_GRAPH "R9 Step 4" (1st, 2nd) and ledger-R9 l.5, l.7
 P3 ok vs r8 report l.197; P4 ok vs prior_art l.121; Larcher ok vs r8 l.137
 P5 A: node-table l.24; C: r7 l.19-20, 204-205; D(i): node l.42, R9.5 l.487, r8 l.215 -> new wording ok
 P9 ok (Step 9 is in the proof of prop:upper)
 TO DO: audit2/06 says old l.463-765, 799-1131, 1974-2048 were read, NEW-5 maths re-derived -> compare with
        "No such finding is recorded separately ..." (l.2339) and "checked only in one internal audit" (l.124, l.272-273)

## Stage 3 (after audit2/, ledger-R6 l.24, ledger-R9 l.8-10, Lean files, the numerics script)
Findings so far:
 A  scope item l.2342, 2347, 2356, 2297: title and "This text was covered by" / "audit of this version" - the audit
    covered version 661e5330, not the present text (which contains later corrections).
 B  verdict provenance: l.2336-2337 and l.2347-2348 cite audit_* / audit2 for the verdict; neither contains it
    (grep: no verdict in audit_*; ledger-R9 l.9 and PLAN_GRAPH say the audit2 verdict is only in the auditor's
    report). "It is recorded as finding ..." names no source; the only record found is the drafting agent's
    README (7a68b8a). ledger-R6 l.24 only says "NEW-1..5 checked".
 C  l.2339 "No such finding is recorded separately for ... the two editorial additions": audit2/06 records
    "NEW-5 maths re-derived ok" and reading l.463-765, 799-1131, 1974-2048 (contains rem:theta-conv 499,
    NEW-5 640/943, rem:lean-route 1052, ex:calib 1974 ... ex:e 2038-2048). Also l.124, l.272-273 "checked only in
    one internal audit" is not true any more.
 D  l.2116 "defect patterns": a third, undefined meaning (README says so itself)
 E  README: rem:W-empty missing from the "no such finding" list (l.209, 231); "given in full" (l.195)
 F  l.2263-2264: S_eq is (U4), not (U3) (README says so; optional)
 G  l.350: "stronger lower bounds" lost its object ("for KL_alpha(beta)") (optional)

---
# 最终裁决与完整发现清单

VERDICT: MINOR_FIX

对象：paper_draft.tex 当前版（1f890d31…）相对 3a2228b（661e5330…）的全部改动，以及 README（sha256 1c9b9b60…）的改动。
这是对改动的复审，不是对证明的重新审计。没有发现数学问题：20 个陈述环境去掉注释后逐字相同（a1_checks）；
证明里的改动只有 μ_j 的命名和 §9 Step 2 的标题。原先要求的修补基本都已正确落实；下面这些问题仍要改。

## 必须修改
行号都是当前版行号。R1–R4、O1、O2 的旧串与新串逐字写在 a3_proposed.py 里。每个旧串恰好出现 1 次。
副本编译 3 次，结果为 0 错误、0 LaTeX 警告、0 overfull、12 underfull。

R1（l.2342、2347–2348、2356、2297 注释）：标题和“This text was covered by”都说审计对象是当前版。实际审计的是 661e5330，
  当前版还含有审计后的修改。括号里的 audit2 也不含裁决：PLAN_GRAPH 和 ledger-R9 l.9 都写明裁决只来自审计员的报告。
  “the printed proofs”没有说明范围，账本只写了定理 C、D、cor:twothirds 和 rem:no-extension。替换文字见 R1a–R1d。
R2（l.2337–2340）：
  (i) 所引的 audit_* 既没有裁决，也没有“found correct”这一结论。账本 ledger-R6 l.24 有 MINOR_FIX，但只写“NEW-1..5 checked”。
      “found correct”只出现在起草者写的 README 里（7a68b8a 及以后），审计员的报告不在仓库。现在的写法会让人以为 audit_* 就是依据。
  (ii) “No such finding is recorded … the two editorial additions”没有限定为 11 月 28 日的审计。audit2/06 记载：逐行读了旧
      l.463–765、799–1131、1974–2048，“no gap found”，两处编辑性补充“re-derived ok”，rem:lean-route 没有对照 Lean。
      脚本确认这些条目都在上述范围内。替换文字见 R2。
R3（l.124、l.273）：“checked only in one internal audit”已不属实，因为 audit2/06 也读了 prop:W-empty 的推导。见 R3a、R3b。
R4（l.2115–2116）：“defect patterns”与第 10 条修掉的是同一类问题。它用的是第三种含义，而且正文没有定义；README l.199 也承认它与
  §8、§9 的含义不同。脚本里 m_n 是 (F1) 递推的整数扰动（脚本头部说明）。见 R4。
R5（README l.22）：“gives the same results”不属实。661e5330 有 10 条 underfull（都是 hbox）；当前版有 12 条（10 条 hbox、2 条 vbox）。
  把 “the version after repair round 1 gives the same results” 换成
  “the version after repair round 1, sha256 prefix `1f890d31`, gives the same results except for 12 underfull-box
  messages: 10 `\hbox` and 2 `\vbox`”。后续再改稿，要重新编译并更新这些数字。
R6（README 与论文、记录不一致）：
  l.4：“(`audit2/`; verdict MINOR_FIX)” → “(notes and scripts in `audit2/`; the verdict, MINOR_FIX, is in the auditor's
      report and `logs/ledger/ledger-R9.jsonl`, not in the notes)”
  l.36：“no audit separate from the audit of this version” → “no audit separate from the 2026-11-29 audit of version `661e5330`”
  l.195：“The audit record of R9-V1 is given in full” → “Both audits of R9-V1 are now summarised”
      （论文没有写盲推的范围，也没有写有限检查的限制）
  l.199 整段 → “**Use of "defect" elsewhere.** Round 1 left the older phrase "finitely supported defect patterns" in the
      numerics subsection. There, the script's defects are integer perturbations of the recurrence in (F1), not defects
      in the sense of Section 8 or 9. The text now says this.”（与 R4 一起改）
  l.209 从 “(`audit_*`; verdict” 到 “two editorial additions).” → “(scripts and outputs: `audit_*`; changes made
      afterwards). The verdict, MINOR_FIX, is in `logs/ledger/ledger-R6.jsonl`, not in those files. The auditor's
      report is not in the repository. Since commit 7a68b8a, this README has said that the audit found NEW-1 to NEW-4
      correct (Example `ex:e` as a conditional statement). For that audit, no such finding is recorded separately for
      Remark `rem:W-empty` or for NEW-5 (Remark `rem:lean-route` and the two editorial additions). According to
      `audit2/06_notes_readme_and_old.md`, the audit of 2026-11-29 also read the passages containing NEW-1 to NEW-5
      and found no gap. It re-derived the two editorial additions, but did not check `rem:lean-route` against the Lean file.”
      （论文把 rem:W-empty 列为没有单独结论，README 没有列。）
  l.231：“No such finding is recorded for NEW-5.” → “For that audit, no such finding is recorded separately for
      Remark `rem:W-empty` or for NEW-5; see "Audit status" above.”
  README l.194 是第 1 轮的历史记录，可以保留；第 2 轮的改动另行记录。

## 可选建议（不影响裁决）
O1（l.2263–2264）：Sys.params 只有 θ_n 公式的乘积形式；Sys.S_eq 对应 (U4) 的和（docstring 写作“(4)”），不是 (U3)。
   Lean 里没有单独给出 θ_{n±1} 的公式。README 第 5 条已说明，论文可以写得更准确（新串见 O1）。
O2（l.350）：“stronger lower bounds”删掉了原来的宾语；可以补回 “for $\KL_\alpha(\beta)$”（新串见 O2）。
O3（l.2175–2176）：可以补一句，译文由 11 月 29 日的审计覆盖。现有句子只说源证明的审计，字面无误。
O4（README l.184）：“suggestions that have not been adopted or are incomplete”有歧义：不完整的是文献核查，不是建议；
   定理 A 引用的是节点表，不是检索报告。
O5：scope 或 README 可以提一句，11 月 29 日审计的脚本都是类别 4，先后顺序由审计员自报。论文没有说那次是盲推，所以不是必改。
O6：README 表中的第 11 条不在审计的 10 条必改之内；定理 A 的措辞和第 4 条的缩小来自总控（见 PLAN_GRAPH）。可以注明。

## 逐块裁决（43 块；行号为当前版）
| # | 行 | 内容 | 裁决 | 依据 |
|---|---|---|---|---|
| 1,2,3 | 5–6; 43–44; 51 | 文件头注释 | 通过 | README；论文 scope |
| 4,7,8,10 | 100; 212; 244; 298 | NEW-14、6、7–9、12 注释 | 通过 | 论文 scope |
| 5 | 135–137 | 摘要补充检索限制 | 通过 | prior_art (c)；l.434、442–450 |
| 6 | 171–173 | D5 摘要的归属 | 通过 | D5 l.60–72、102–111 |
| 9 | 290–291 | 不声称的内容 | 通过 | §10 Step 1.1 证明了 √3 无理 |
| 11 | 350–351 | Stewart | 通过（O2） | r8 l.197；BARRIERS B21 补充 |
| 12 | 371–374 | R9-V1 的两次审计 | 通过（只是摘要，见 R6） | PLAN_GRAPH 两次 R9 Step 4 记录；ledger-R9 l.5、l.7 |
| 13 | 422 | 只查了 7 条摘要 | 通过 | prior_art l.121 |
| 14 | 441 | “清单不完整” | 通过 | r7、r8 的缺口清单（grep） |
| 15 | 465–467 | D(i) 的状态 | 通过 | 节点表 l.42；§R9.5；r8 l.18、215 |
| 16 | 509 | NEW-1 注释 | 通过 | a1：§2–§7 只有这一处改动 |
| 17,19,21–23 | 1142; 1354; 1722; 1943; 1968 | NEW-6 至 NEW-10 注释 | 通过 | 同上 |
| 18 | 1184 | 命名 μ_j 为 defect | 通过；另见 R4 | §8 Step 2–3；D(i) 在 l.1482 另有定义 |
| 20 | 1439 | Step 2 标题 | 通过 | 与 Claim 一致 |
| 24 | 1971 | 引用 (F3) | 通过 | l.625–628 |
| 25 | 1977–1978 | 第 9 节意义下的 defect | 通过 | l.1482 |
| 26–29 | 1985; 2049; 2088; 2127 | NEW-2、4、11、13 注释 | 通过 | — |
| 30 | 2261–2264 | Lean Step 1 的归属 | 通过（O1） | R8U5Lower、R8U5Local；R6S2Kl（q_succ、det、eps_sign 等） |
| 31 | 2270 | Step 9 指明出处 | 通过 | l.1035 在 prop:upper 的证明中 |
| 32 | 2291 | 只提 e+π 和 π | 通过 | 同第 9 块 |
| 33 | 2297 | 注释引用旧标题 | R1d | — |
| 34 | 2317–2318 | 定理 A 的类别 | 通过 | 节点表 l.24；B21 |
| 35 | 2320–2324 | C、cor、D(i) 的类别 | 通过 | r7 l.19–20、204–205；节点表 l.30、42；r8 l.215 |
| 36 | 2328–2329 | κ_* | 通过 | r8 l.217 |
| 37 | 2336–2342 | 11 月 28 日的审计；新标题 | **R2、R1a** | ledger-R6 l.24；README 7a68b8a；audit2/06；a1、a2 |
| 38 | 2347–2351 | 11 月 29 日的审计 | **R1b** | audit2；ledger-R9 l.9；PLAN_GRAPH l.1064 起 |
| 39 | 2353–2354 | Step 6 审计不算完全盲审 | 通过 | PLAN_GRAPH l.1000；ledger-R8 l.5–6；ledger-R7 l.5 |
| 40 | 2356 | D(iii) | **R1c** | ledger-R8 l.6 |
| 41,42 | 2375–2376; 2382–2383 | TODO 注释 | 通过 | — |
| 43 | 2398 | Larcher 的来源 | 通过 | r8 l.137 |

未改动但要改的相关文字：l.124、l.273（R3）；l.2115–2116（R4）。

## 审计史描述不准确或可能误导的地方
R1（被审版本、裁决出处、证明范围）、R2（依据和范围）、R3（“只有一次”）、R6（README 的 l.4、36、195、209、231）。
l.513–514、1989–1990、1996 只说做过一次 11 月 28 日的审计，没有说“只有”，属实。O3、O5 是可选补充。

## LaTeX
当前版：3 次退出码都是 0；36 页；0 错误、0 LaTeX 警告、0 未定义、0 重复标签、0 overfull、12 underfull（10 hbox + 2 vbox）。
旧版 661e5330：36 页；0 错误、0 LaTeX 警告、0 overfull、10 underfull（都是 hbox）。
check_tex.py：退出码 0，RESULT OK，10 条警告，都是没有被引用的标签。没有看 PDF 的版面。

## 没有核查
- 没有重审证明。当前版只读了 l.1–530、612–670、1015–1060、1061–1080、1140–1235、1352–1500、1555–1580，以及 1936 至文末；
  其余部分没有通读，只用脚本核对了陈述环境。
- 没有重新核对未改动的书目和 AK、Komatsu、Pinner 等文献的内容；r7、r8 报告、BARRIERS 和 PLAN_GRAPH 只读了相关条目，没有通读；没有打开 proofs/ 下的源证明和 R9-V1 的证明稿。
- 没有重建 Lean，没有重新核实 CI。Lean 只读了 R8U5Lower l.1–66 和 R8U5Local 中与第 30 块有关的部分，另查了几个声明的位置；formal/R8.log 只做了检索。
- 没有重跑数值实验、audit2 脚本或 11 月 28 日的审计脚本。audit2 读了 00–06 的笔记、04 的 .utc 和 s1、s2、s4 的 .out，其余文件只搜索了裁决字样。
- 没有重新核对 README 中未改动的改名表、来源表和“逐字节相同”的说法（只核对了 661e5330 与当前版之间的差异）。
- a1、a2 是有限的文本检查（类别 4）。“没有找到记录”只针对搜索过的目录和文件类型，不证明不存在。git 历史只看了 README 和论文的几个旧版本。

## 隔离披露
读取顺序：
1. 自动注入：CLAUDE.md、记忆索引、git 状态和提交标题（含 R9-V1 复审 PASSED_L2）；以及任务说明（含上一轮要求修改的事实）。
2. 核对哈希、查看目录和论文的 git log，然后读 AGENTS.md 和 skeptic.md；之后看全部改动块。
3. 同一批调用中读了论文 l.1–420、l.1936 至文末，以及**整份 README，包括第 1 轮修改清单和各项说明**。看完后才写下第一阶段笔记。
   所以我的初步意见受了作者清单的影响，不是独立形成的；尤其 R4 直接受 README 中 defect 一段的提示。
4. 接着读论文相关段落、D5、prior_art 以及 r7、r8 报告的相关部分，然后读 PLAN_GRAPH（**含上一轮审计记录，即“论文修订记录”**）和账本；
   之后才读 11 月 28 日的审计文件和 audit2 笔记。因此在打开 audit2 之前，我已经知道上一轮的裁决、10 条必改和“裁决不在 audit2”这一限制。
   R1 的裁决出处来自这条记录；R2(ii)、R3 来自对照 audit2/06 的范围；R5 来自重新编译。
5. 最后看 Lean 文件、数值脚本和 BARRIERS，并写了 a1–a3。
偏离与说明：
- 在查看改动之前建了 review.md（只有开头几行）。第一阶段笔记写于读完 README 之后。
- 对 PLAN_GRAPH 的宽泛 grep 显示了与本次复审无关的行，包括 R7、R8 的 strategist 提示和 §R9.2 的部分内容；没有用它们审查证明。
- 有一次带 --include=*.md 的 grep 被 zsh 拒绝，没有输出；改用 a2 完成了同样的检索。
- 没有上网、下载、安装或派发子智能体；只用了只读 git 命令；没有修改已有文件。
- scratchpad 中只用了 audit3_tex 目录：旧稿副本、两个版本和建议稿的编译输出，以及 check.out；没有看同级的其他内容。

review.md COMPLETED
