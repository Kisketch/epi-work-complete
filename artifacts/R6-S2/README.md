# artifacts/R6-S2 — paper draft (NON-CANONICAL)

**Status:** non-canonical draft, not for citation or submission. Written 2026-11-28; revised 2026-11-29.
**Audit status of the 2026-11-29 revision (NEW-6 to NEW-14):** one isolated internal audit on 2026-11-29 (notes and scripts in `audit2/`; the verdict, MINOR_FIX, is in the auditor's report and `logs/ledger/ledger-R9.jsonl`, not in the notes) covered version `661e5330`. A fresh reviewer then reviewed the round 1 corrections (`audit3/`; verdict MINOR_FIX). **The round 2 corrections have not been reviewed** (see "Repair round 2" below). There has been no external review.
**Unrelated to e+π:** nothing here bears on the irrationality of e+π or of π.

## Files

| File | Contents |
|---|---|
| `paper_draft.tex` | amsart LaTeX draft: "Sharp Kraaikamp–Liardet constants for block-Hurwitz continued fractions and a uniform lower bound" |
| `check_tex.py` | static checker: `\ref`/`\label`, `\cite`/`\bibitem`, environment pairing, brace/`$`/`\[ \]` balance, placeholder and NEW-k listing |
| `prior_art.md` | LOG-ONLY record of the 2026-11-28 prior-art check |
| `audit_*.py`, `audit_*.out` | scripts and outputs of the isolated audit of the **2026-11-28** version (not of this revision) |
| `audit2/` | notes, scripts and outputs of the isolated audit of version `661e5330` (2026-11-29); not edited by the author |
| `compile_colab.log` | compile record of the 2026-11-28 version |
| `README.md` | this file |

## Compilation and static checks

- **2026-11-28 version** (commit 7a68b8a): compiled on Colab (`compile_colab.log`): 18 pages, 0 errors, 0 warnings. The same source compiled locally on 2026-11-29 gives 0 errors, 0 overfull boxes and 18 pages.
- **2026-11-29 revision** (version `661e5330`; the version after repair round 1, sha256 prefix `1f890d31`, gives the same results except for 12 underfull-box messages: 10 `\hbox` and 2 `\vbox`; the version after repair round 2, sha256 prefix `889c46bb`, has 37 pages, the same 12 underfull-box messages, and otherwise the same results): compiled locally, `pdflatex` run 3 times with `-interaction=nonstopmode -no-shell-escape` (pdfTeX 3.141592653-2.6-1.40.26, TeX Live 2025/dev/Debian). Result: 36 pages, 0 errors, 0 undefined references or citations, 0 multiply defined labels, 0 overfull boxes, and 10 underfull-box messages. All packages were already installed. The PDF was not copied into the repository. There was no PDF viewer or renderer on the machine, so the layout was checked **only from the log**, not by eye.
- `python3 artifacts/R6-S2/check_tex.py artifacts/R6-S2/paper_draft.tex`: RESULT OK, 0 errors. There are 10 warnings, all for section, subsection or lemma labels that are never referenced.

## Results in the draft and where they come from

| Draft | Content | Source (only these) | Status of the source |
|---|---|---|---|
| Thm A (`thm:A`) | c\*(α)=ν(W), attained; depends only on W; 1/4 ≤ ν ≤ 1 | PLAN_GRAPH.md S.2 R6-S2; proofs/R6-S2.md v2 §2–§7 | L3_FORMALIZED (CI 46110437346) |
| Lemma S1 (`lem:S1`) | localization (a)–(d) | PLAN_GRAPH.md S.2 R6-S1; proofs/R6-S2.md §5 | L3_FORMALIZED (CI 46110437346) |
| Thm B (`thm:B`) | m\* ≥ 1/2; ν=min(1,m\*) (K≥2), ν=1 (K=1) | PLAN_GRAPH.md row R6-S7; proofs/R6-S7-mstar.md | L3_FORMALIZED (CI 46011329540) |
| Thm C (`thm:C`), Section 8 | (i) v(r) > 2/3 for K≥2 and r≠0; (ii) ν(W) > 2/3 for each W, hence inf_W ν(W) ≥ 2/3 (not strict) | proofs/R7-T1.md Steps 1–9 | L3_FORMALIZED (CI 46243212499). Lean uses a certificate for Steps 5–8; the written argument of those steps rests on the L2 audit |
| Cor `cor:twothirds` | c\*(α)=ν(W) > 2/3 for each block-Hurwitz α (single block word); the infimum over all of them is ≥ 2/3 | proofs/R7-T1.md Step 9 (with Thm A); the infimum sentence was added here | Lean `R7T1.cstar_gt` (same CI run); the infimum sentence is not a separate Lean theorem |
| Thm D(i) (`thm:D`), Section 9 | K_α(β) ≥ 1/√3 for every irrational α and every β ∉ Zα+Z, so c\*(α) ≥ 1/√3 | proofs/R8-U5.md Steps 1–8 | L3_FORMALIZED (CI 46258792789). The audit of Step 6 was not fully blind; Lean `R8.Sol.letter_two` checks that case |
| Thm D(ii), Subsections 10.1–10.3 | at √3 and β̂=(3−√3)/6: \|R_n − 1/√3\| < 1/(2q_n) for every n≥0; K = 1/√3 | proofs/R8-U4a.md Steps 1–7.1 | L3_FORMALIZED (CI 46258792789) |
| Thm D(iii), Subsection 10.4 | c\*(√3)=1/√3, attained at β̂; κ_\*=1/√3, attained at √3 | combination written here (NEW-9) from R8-U5 Step 8 and R8-U4a Step 7.2 | no audit separate from the 2026-11-29 audit of version `661e5330`; Lean `R8.cstarReal_sqrt3`, `cstarReal_sqrt3_attained`, `kappaStar_eq`, `kappaStar_attained_sqrt3` |
| §11.2 numerics | ν(5,1,5)=5/6, the 5890-word table and others; v(r) of a 41-letter word | experiments/R6-S2/\*.out; experiments/R7-T1/prover_record.out | category 4 (finite exact computation) |
| Conversion formula at √3 (Subsection 1.1 only) | K_{√3}(β) = 2√3·limsup‖ξ(2+√3)^k‖, ξ=(2+√3)β/(2√3) | proofs/R9-V1-statement.md (c) | L2_AUDITED, suggested category 3, not formalized. The proof is not reproduced, and no proof here uses it |

`proofs/R6-S2-remarks.md` was **not** used (it is marked "not audited, must not be cited"). Project node R9-V2 (`L0_CONJECTURE`) was **not** used either. The older draft `artifacts/THM-0005/paper_draft.tex` is used for style, for four bibliography entries (KL, Larcher, BDS, Stewart), and for its Proposition 9 (expansion of (e−1)/2) as an input. The Larcher entry was updated in this revision.

## Revision of 2026-11-29

This section describes version `661e5330`. Later changes are listed under "Repair round 1".

### What did not change

A script compared the old and new files. The following parts are **byte-identical**, including all cross-references, so **no cross-reference edits were made in them**: the statements of Theorems A and B; Section 2 (definitions); Section 3 (preliminaries); Section 4 (Lemma 0 and Corollary `cor:0`); Section 5 (Lemma S1 and its proof); Section 6 (proof of Theorem A); Section 7 (proof of Theorem B); and the text from Example `ex:calib` to Remark `rem:W-empty` (NEW-2, NEW-3). NEW-1 and NEW-5 lie in Sections 2–6.

The only change in NEW-4 (Example `ex:e`) is the line-break hint `\allowbreak` inside the displayed digits of e. It does not change the printed symbols. The wider section number ("Example 11.4") had made the line about 5.7pt too long. The audit of 2026-11-29 noted this change when it compared the versions.

### New material

| Label | Content |
|---|---|
| NEW-6 | Theorem C; Corollary `cor:twothirds`, which **replaces** `cor:half`; Section 8 (`sec:thmC`), with the paragraphs "What is used" and "Logical order" (Theorem B(i) → B(ii) → C(ii); Theorem C(i) uses neither part of Theorem B) |
| NEW-7 | Theorem D(i) and Section 9 (`sec:thmD`) |
| NEW-8 | Theorem D(ii) and Subsections 10.1–10.3 (`subsec:sqrt3-cf`, `subsec:sqrt3-res`, `subsec:sqrt3-limit`) |
| NEW-9 | Theorem D(iii) and Subsection 10.4 (`subsec:combine`) |
| NEW-10 | Remark `rem:no-extension` (why 2/3 does not extend to all irrational numbers) |
| NEW-11 | Numerics: the 41-letter word, and the changed wording about 891/1270 |
| NEW-12 | Subsection `subsec:prior`, and the bibliography (`AK` added; `Larcher` and `Stewart` notes changed) |
| NEW-13 | Lean section: Theorems C and D, alignment, and the "not machine-checked" list |
| NEW-14 | Title, abstract, introduction, scope, classification and TODO comments |

Sections 8, 9 and 10 are new, so the examples are now Section 11, the Lean section is Section 12 and the scope section is Section 13.

### Existing text that was changed or removed, and why

| Place | Change | Reason |
|---|---|---|
| Title | "…and a uniform lower bound" added; short title changed | Theorem D was added |
| Abstract | "A theorem of Kraaikamp and Liardet implies c\*≥1/4" removed. (The introduction and Subsection 1.1 still say it.) | Next to 1/√3 it could be read as improving a record. Stewart 1981 was not read, so no such comparison is made |
| Abstract, Theorem C paragraph and elsewhere | the statement and consequences of c\* ≥ 1/2 were replaced by > 2/3 for each α (the infimum is only ≥ 2/3). Theorem B still contains ν ≥ 1/2 | Theorem C |
| Introduction, "Background" | the roles of Lemma 0 and `cor:0` added, with a note that this is not a comparison with earlier bounds | to show there is no circularity, and to avoid implying a record |
| Subsection 1.1 title | "Prior art and novelty" → "Prior art" | the paper makes no novelty claim |
| Scope item title | "Novelty rests on a negative search" → "Comparisons with the literature rest on negative searches" | same reason |
| Subsection 1.1 and Scope | "no literature search" for m\* ≥ 1/2 removed | **no longer true**: the R7 search covered it. It found no precedent, but it was weak for finite continuants, and the text says so |
| Subsection 1.1 | Pinner and Paudel–Pinner no longer "not opened"; Bourla no longer "not read"; Bumby–Flahive no longer "not read" | **no longer true**: the R7 and R8 searches read them as paraphrases. The functionals differ, or the relation is undetermined |
| Subsection 1.1, "Not searched or not obtained" | now covers all three searches | the 2026-11-29 searches |
| Subsection 1.1 | "No result of P2, P2E or D5 is used in the proofs of Theorems A and B" → "Theorems A–D" | checked: Sections 8–10 do not use them |
| Numerics | "Whether inf ν(W) exceeds 1/2 is open" removed. 891/1270 is now only an example, compared with the table minimum 12/17. Upper bound 149729481594/215600073119 added | Theorem C; newer record. The table minimum stays as a statement about that table |
| Scope | "Is 1/2 sharp?" replaced by the bounds 2/3 ≤ inf ν(W) ≤ 149729481594/215600073119 (the upper bound is category 4). The question whether 1/4 is sharp over all irrational α was removed | Theorem C, and Theorem D |
| Scope, "Nothing about π or e+π" | Theorem D added to the description of what the theorems are about. The disclaimer about e+π and π was unchanged in `661e5330`; see item 4 of "Repair round 1" | Theorem D covers all irrational α, not only block-Hurwitz numbers |
| Scope, "Single block word" | now limited to Theorem A and `cor:twothirds` | same reason |
| Lean, "not machine-checked" | the item on `cor:half` removed | **no longer true**: `R7T1.cstar_gt` proves the replacement corollary |
| Lean, "Statement alignment" heading | now names the records for each theorem | it named only the R6-S2 blueprint |
| `Larcher` entry | initial, DOI and source note added; the "not re-checked" note removed | the R8 report records these fields as checked on the JKU record page (via a paraphrase) |
| `Stewart` entry | "content of its Theorem 3 is known only third-hand" added | R8 report; logs/evidence/Q-R3-01_stewart.md |
| TODO comments | updated; they now list the AK, Stewart and KL checks and the audit status. An AI-use TODO was added | current state |

### Renamings (source → paper)

**Section 8 (proofs/R7-T1.md).** Step numbers and equation numbers (E0)–(E8) are the same as in the source. (R), (L), (Sp), c_j, c'_j, ℓ, w_j, K, r, v(r) and i keep their names.

| Source | Paper | Why |
|---|---|---|
| X_j | χ_j | X is a generic recurrence sequence in Lemma A |
| z_j | ζ_j | z, z_k are used |
| n_j; n (= n_{i+1}) | μ_j; μ | n_k are the big indices; n is a general index |
| T | Φ | T_k, T_max are used |
| hypothesis (H) | (HC) | to distinguish it from (HD) |
| a = c_i/c_{i+1} | γ | a_n |
| b = c'_{i+1}/c'_i | γ′ | b is used in other places |
| α = 1/(1+a) = c_{i+1}/c_{i+2} | γ̂ | α is the number |
| β = c'_{i+2}/c'_{i+1} | γ̂′ | β is the approximated number |

**Section 9 (proofs/R8-U5.md).** The step numbers, including 1.1–7.6, are the same. Equations (1)–(13) became (U1)–(U13). These keep their names and meanings: α, β, α_n, a_n, p_n, q_n, ε_n, θ_n, ρ_n, y_n, m_n, S_n, S′_n, u, "defect" and "letter". H is also kept in Step 7; only the hypothesis (H) is renamed.

| Source | Paper | Why |
|---|---|---|
| e_n = \|ε_n\| | h_n | e, e_k and e_{k,i} are used |
| τ (threshold) | Γ | τ_k are edge labels |
| hypothesis (H) | (HD) | to distinguish it from (HC) and from H |
| N (Step 3) | n̄ | N is the length of the initial segment |
| n_0 (Step 2) | ñ | n_k are the big indices; n_0 is used in Corollary `cor:0` |
| w (integer, Step 2) | v | w_i are letters. Lemma 0 uses (u, v) for the same pair |
| index j of the linear system and sequences (Step 2) | i | one index name throughout the step |
| a = a_{n+1} | written out as a_{n+1} | a is used for other things |
| x = e_{n+1}/e_n | φ (`\varphi`) | x_k, x_i |
| v = q_{n−1}/q_n | ψ | v(r) |
| s = x+v | Ψ | s_k |
| z_n | Z_n | z, z_k |
| l, r (neighbouring defects) | n⁻, n⁺ | ℓ; r is a residue |
| t (index in (7)) | j | t labels edges |
| P_i, Q_i | U_i, V_i | P_n^{(k)}, P_j, Q_j |
| G | F | G_W |
| M = max(\|G\|,\|H\|) | Δ | M_k |
| j = r−n; k = n−l | d₊; d₋ | generic indices; k numbers the blocks |
| ρ, σ, ρ′, σ′ | ω₁, ω₂, ω′₁, ω′₂ | ρ_n, and σ in the graph |

**Section 10 (proofs/R8-U4a.md).** The step numbers are the same. Equations (1)–(7) became (X1)–(X7). Source Step 7.1 is Step 7 here, and Step 7.2 moved to Subsection 10.4. R_n, B(m,n), X (meaning p or q), u, v, ε_n, θ_n and y_n keep their names. The source calls its result "Theorem A"; here it is Theorem D(ii), plus the upper bounds in (iii).

| Source | Paper | Why |
|---|---|---|
| β_0 | β̂ | β_0 is another point in Proposition `prop:W-empty` |
| a/b, a′ (Step 1.1) | m/m′, m″ | a_n; a, b are vertices in Section 6 |
| x, y (Step 1.2) | λ₁, λ₂ | x_k, y_n |
| k (Steps 2–3, index 2k) | j | k numbers the blocks |
| e_n | h_n | as in Section 9 |
| N_n | 𝒩_n (`\mathcal N_n`) | N |
| s_n = 3q_n − p_n | I_n | s_k |
| k_n (nearest integer) | ρ_n | ρ_n has this meaning in Lemma 0 |
| k (another integer, Step 5) | m | k numbers the blocks |
| τ_n (sign) | sg_n | τ_k |

**Subsection 1.1 (proofs/R9-V1-statement.md and the AK paraphrase).** The base θ (for example 2+√3) became Ω, because of θ_n. δ_n in R9-V1 is θ_n here, and L(ξ) is written out as a limsup. The polynomial x²−bx+1 uses b, as in the report.

`κ_*` keeps its project name; it is not the κ of [D5], and the introduction says so. The macro `\sg` was added to the preamble. The sources use other symbols not listed here only in remarks and evidence sections, which were not translated.

### Detail added, moved or left out compared with the sources

No step of the proofs was left out, and no PROOF-ISSUE was found in the source proofs.

- **Added in Section 8:** "What is used" and "Logical order"; the note that Theorem C(i) implies Theorem B(i); inf_W ν(W) ≥ 2/3 as part of the theorem (the source says this in its section on what the proof does not do); and the infimum sentence of the corollary, with its one-line proof.
- **Added in Section 9:** an introduction that says which earlier results are not used. Step 2 also says explicitly that the linear system has integer coefficients.
- **Added in Section 10:** the statement that its Steps 1–7 use no earlier result; Subsection 10.4 (NEW-9), where neither source states the equalities; and Remark `rem:no-extension`. The remark's claim that √3 is not block-Hurwitz uses the unbounded A_k and the uniqueness of the regular expansion.
- **Not translated:**
  - the equivalence "ν ≥ 2/3 for all W ⇔ m\* ≥ 2/3 whenever K ≥ 2" in R7-T1 Step 9;
  - the equivalence with κ_\* ≥ 1/√3 in R8-U5 Step 8 (only the implication needed for Theorem D(iii) is used, in Subsection 10.4);
  - the sources' remarks on numerical evidence.
- **Moved:** R8-U4a Step 7.2 (the upper bounds) is now in Subsection 10.4.

### Literature wording used

- **Akiyama–Kaneko (arXiv:1911.06170):** known only through machine-generated paraphrases, with no human comparison. **The paper makes no attribution of the √3 value, and it makes no novelty claim for c\*(√3)=1/√3 or its attainment.** The conversion (R9-V1) is described with its status. The combined deduction (R9-V2) is described as neither written out nor audited. The wording suggested in Section 6 of the R8 report was not used. Journal volume, pages and DOI were not checked, so they are not given.
- **Theorem D(i):** "not found in the literature consulted (a negative search only)". Status: "Candidate, pending a literature check. A search report suggested 'category-1 candidate (negative search only)'; this has not been adopted, and the final category is undetermined." The optimality of 1/√3 depends on the value at √3, and no novelty is claimed for that value.
- **Stewart 1981:** known third-hand only. The paper may contain stronger lower bounds (possibly as large as, or larger than, 1/√3), results for general α, or statements about optimality; we could not determine this. Its criterion and anything derived from it are not stated, and the draft makes no comparison with earlier lower bounds.
- **Theorem B:** category 1 or 5, undetermined. **Theorem C and `cor:twothirds`:** "Final category undetermined; the search report suggested 'category-1 candidate (negative search only)', but the literature check is incomplete." The search was negative, and weak for finite continuants.
- **Category of Theorem D(ii) and of the value at √3:** category 5 has been suggested; the final category is undetermined.

### Numerical statements

- For the 41-letter word, W, K, r and v(r) were copied from `experiments/R7-T1/prover_record.out`; the decimal 0.694478 comes from PLAN_GRAPH.md "R7 Step 4 结果". v(r) is exact by definition. "v(r) = m\*(W)" rests on algorithm B alone and is labelled that way. The upper bound on inf ν(W) uses only ν(W) = min(1, m\*(W)) ≤ v(r).
- The unfinished R7 Colab search (2 of 250 restarts) is not cited.
- The author of this revision also recomputed K and v(r), and spot-checked the displayed identities as printed here, with exact arithmetic. These scripts are in the session's temporary directory, not in the repository. They are finite checks (category 4), not an audit.

## Repair round 1 after the internal audit (2026-11-29)

**A fresh reviewer reviewed these corrections (`audit3/`; verdict MINOR_FIX); see "Repair round 2".** The audit covered version `661e5330` (commit 3a2228b) and returned MINOR_FIX. It reported no mathematical gap in the printed proofs of Theorems C and D, Corollary `cor:twothirds` and Remark `rem:no-extension`. It was not a blind derivation: the auditor had seen the theorem statements and the status of the source proofs. No theorem statement changed in this round, and no new mathematics was added. The only changes inside proofs are the wording changes in item 10.

| Item | Correction in `paper_draft.tex` |
|---|---|
| 1 | Categories of Theorems A, C and D(i), of `cor:twothirds` and of κ_\* reworded (end of Subsection 1.1, and "Classification" in the scope section). For D(i), the search report's suggestion is described as not adopted. For Theorem C, its suggestion is quoted, and the text says that the literature check is incomplete. For Theorem A, the entry in the node table (not a search report) is quoted, and the text says the same. Theorem B is unchanged (1 or 5, undetermined). The README agrees. |
| 2 | Stewart 1981: what the paper may contain is stated more broadly (Subsection 1.1 and the TODO comment; also in the README). |
| 3 | The description of the 2026-11-28 audit was rewritten (scope section, "Parts checked only internally"). It no longer says that the audit found NEW-5 correct. The README agrees. The coordinator then replaced the printed labels NEW-1 to NEW-5, which readers can't look up, with references to the items themselves. |
| 4 | "What is not claimed" and "Nothing about π or e+π" now refer only to π and e+π. |
| 5 | Lean section: where the facts of Step 1 of Section 9 are proved. Checked against `R8U5Lower.lean` and `R8U5Local.lean`. `Sys.params` is the product form of the formula for θ_n. `Sys.S_eq` is the summed form used for (U4), so it does not state the formulas for θ_{n±1} separately. |
| 6 | Search of 28 November: "abstracts where available" → "abstracts queried for only 7" (`prior_art.md`, line 121). |
| 7 | Abstract: added that the search was weak for the finite-word inequalities, and that the full text of Kraaikamp and Liardet was not opened in these searches. |
| 8 | Lean section: "Step 9" → Step 9 of the proof of Proposition `prop:upper`. |
| 9 | **Applied by the coordinator with different wording.** The auditor's sentence was too broad: the deduction of c\*(α) ≥ 1/4 and the comparison of the two definitions of θ_n are not in the summary in [D5]. The text now says that only the descriptions of KL's Theorem 1 and of the works of Larcher, BDS and Stewart repeat that summary, and that the other two points are added here. |
| 10 | "Defect": μ_j is now called the defect at j (Section 8, Step 2); the title of Step 2 in Section 9 now says "infinitely many n with m_n ≠ 0"; Remark `rem:no-extension` refers to the meaning in Section 9. |
| 11 | Scope item "Not audited in this version" renamed "Internal audit of this version", and its description of the audit replaced. The sentence about Theorem D(iii) now says "no audit separate from the audit of this version". The comments on NEW-6 to NEW-14 and the TODO comment were updated. The README agrees. |
| Optional | `rem:no-extension` cites (F3) for uniqueness. Both audits of R9-V1 are now summarised (Subsection 1.1). The list of sources not searched or not obtained is marked as incomplete. The Larcher entry names research.jku.at. The scope section repeats that the check of Step 6 in the audit for D(i) was not fully blind. The comments on NEW-1, NEW-2 and NEW-4, and the comment introducing NEW-1 to NEW-5, agree with the text. |

**Sections 2–7.** The only change is the comment on NEW-1 in Section 2 ("not audited" → "audit status: Section sec:scope"), which is not printed. Everything printed in Sections 2–7 is unchanged.

**Use of "defect" elsewhere.** Round 1 left the older phrase "finitely supported defect patterns" in the numerics subsection. There, the script's defects are integer perturbations of the recurrence in (F1), not defects in the sense of Section 8 or 9. The text now says this.

## Repair round 2 after the review of round 1 (2026-11-29)

A fresh reviewer (`audit3/review.md`, verdict MINOR_FIX) checked all 43 changes between versions `661e5330` and `1f890d31` and reported no mathematical problem. This was a review of the changes, not a new audit of the proofs.

- **Paper:** the coordinator applied the reviewer's replacements R1-R4, O1 and O2 exactly. A script confirmed that the result (sha256 prefix `889c46bb`) is byte-identical to the file that `audit3/a3_proposed.py` makes from version `1f890d31`. They correct the description of the audits, define the script's "defects" in the numerics subsection, and make the sentence on (U3)/(U4) in Lean and the sentence on Stewart more precise.
- **README:** the coordinator made the changes in R5, R6 and O4 and wrote this section.
- **Not reviewed:** the paper's new wording was written by the reviewer, and nobody else has reviewed it. No one has reviewed the README changes. No theorem statement or proof changed in this round.
- **Suggestions not applied:** O3, O5 and O6. O5 would add that the script checks in the 2026-11-29 audit are category 4 and that the order of its work is self-reported; both are true, and both are in PLAN_GRAPH.md.

## Earlier material: NEW-1 to NEW-5

- **NEW-1** Remark `rem:theta-conv`: for n ≥ 1, θ_n = q_n‖q_nα‖ (agrees with KL's normalisation).
- **NEW-2** Example `ex:calib`: ν((1,1))=1 computed from Theorem B(ii). (The value is also the Lean theorem `R6S2.nu_one_one`.)
- **NEW-3** Proposition `prop:W-empty` and its proof: for α=(e−1)/2 (W=∅, N=1, A_k=4k+2), c\*(α)=1, 4j+2 < 1/θ_j < 4j+4, limsup_j j‖Q_j z‖ = K_α(z)/4, hence κ=1/4, attained (agrees with THM-0005). It uses Proposition 9(ii) of the THM-0005 draft as an input. Remark `rem:W-empty` comments on it.
- **NEW-4** Example `ex:e`: c\*(e)=1, **conditional** on the classical expansion e=[2;1,2,1,1,4,1,1,6,…] (not proved here; source not verified).
- **NEW-5** Two editorial additions requested by the v2 audit (D(m,−1)=q_m in Lemma D3; "for k=1 the sum is empty" in (d3)) and Remark `rem:lean-route` (comparison with the Lean proof route, from formal/R6_S2_blueprint.md §7.3).

**Audit status.** NEW-1 to NEW-5 were covered by one isolated internal audit on 2026-11-28 (scripts and outputs: `audit_*`; changes made afterwards). The verdict, MINOR_FIX, is in `logs/ledger/ledger-R6.jsonl`, not in those files. The auditor's report is not in the repository. Since commit 7a68b8a, this README has said that the audit found NEW-1 to NEW-4 correct (Example `ex:e` as a conditional statement). For that audit, no such finding is recorded separately for Remark `rem:W-empty` or for NEW-5 (Remark `rem:lean-route` and the two editorial additions). According to `audit2/06_notes_readme_and_old.md`, the audit of 2026-11-29 also read the passages containing NEW-1 to NEW-5 and found no gap. It re-derived the two editorial additions, but did not check `rem:lean-route` against the Lean file. There has been no external review. The comments in the `.tex` file that still said "not audited" now refer to the scope section.

## Revision after the isolated audit (2026-11-28, VERDICT MINOR_FIX) — history

All 14 audit items and the 3 overfull boxes reported by the Colab trial compile (commit 7860a03: 18 pages, 0 errors, 0 undefined references) were addressed. No mathematical content was changed then. The changes were:
- bibliography notes: Larcher, BDS and Stewart;
- formalization status of [D5] Prop. 9;
- negative-search coverage (located-but-unopened items; Bourla listed separately; both updated on 2026-11-29, see above);
- the "all cases other than W=∅ and α=e" wording;
- the Komatsu attribution;
- the NEW-1 citations;
- "conditional on the expansion of e";
- the `decide +kernel` naming;
- "CI records; builds not re-run" in the abstract and introduction;
- "for K(W)≥2" in the abstract;
- the category labels;
- the ν((…)) notation;
- separate Theorem A/B environments, with no duplicate lemma names;
- the wording of "β fixed" in Section 5;
- the NEW-5 items added to the unaudited list;
- the overfull boxes (display for the long word, `align*` for the Lean statement, display for the axiom list).

That audit is recorded as finding NEW-1 to NEW-4 correct (NEW-4 as a conditional statement). For that audit, no such finding is recorded separately for Remark `rem:W-empty` or for NEW-5; see "Audit status" above.

## Prior art of 2026-11-28 (kept)

- W=∅ is a special case of Paper 2 `thm:growing-rec-spectrum` (full spectrum; stronger there) and of THM-0005 (single instance (e−1)/2) / THM-0006 (lower-bound half).
- W=(1,1), α=e is a special case of 2E `thm:full-spectra` (full spectrum). The weight limit in S1(a) matches 2E `thm:full-identities`.
- 2E `thm:even-hurwitz` is only a block-boundary recurrence identity, with no KL constant.
- The bound 1/4 for every irrational α is in KL 1991, as read in [D5]. Only its bibliographic fields were checked.
- Komatsu 1999 (JTNB 11(2), 331–344, doi:10.5802/jtnb.254): a different functional (liminf over all q) with related methods. No conversion was found or proved.

## Remaining placeholders and TODOs (none filled in)

- `% PLACEHOLDER-BIB` (Section 3, "Standard facts", and the end of the bibliography): a textbook reference for (F1)–(F3). Not verified.
- `% PLACEHOLDER-BIB` (Example `ex:e` and the end of the bibliography): a verified original source for e=[2;1,2,1,1,4,1,1,6,…]. Not verified.
- Author data (`[Author name]`, affiliation, e-mail), acknowledgements, MSC codes, keywords and an AI-use statement.
- A human comparison of Akiyama–Kaneko (the arXiv original and the published version) with the paraphrases, followed by a decision on attributing the value at √3. Its journal fields and the list of works citing it are also missing.
- The full text of Stewart 1981 (Theorem 3), which may contain stronger lower bounds (possibly as large as, or larger than, 1/√3), results for general α, or statements about optimality; KL 1991 (Theorem 1 and Remark 3); Komatsu's theorem formulas.
- MathSciNet and zbMATH searches, and a dedicated search on finite continuants.
- A review of the corrections in "Repair round 1" (not done yet), external review, and a human check of all proofs.

## Not done

- No review of the corrections made after the 2026-11-29 audit, and no external review of any part.
- No visual check of the PDF layout.
- No literature search during this revision (no web access). All prior-art information comes from the project's internal reports. They are all negative searches.
- Lean builds were not re-run. CI run numbers, job counts and axiom lists come from formal/R6_S2.log, formal/R6_S7.log, formal/R7_T1.log and formal/R8.log.
