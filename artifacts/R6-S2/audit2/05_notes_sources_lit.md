# audit2 / 05 notes after step 2 and while doing step 5 (README.md not read)
Sources: R7-T1 steps 1-9, R8-U5 steps 1-8, R8-U4a steps 1-7.1 vs paper Secs 8-10: faithful; renamings as listed; nothing weakened.
 Thm C(ii) adds nothing beyond step 9; R7-T1's equivalence omitted (disclosed). D(iii) = U4a 7.2 + U5 step 8, order argument only.
Candidate findings:
 F1 l.457-459, 2308-2309: D(i) "recorded as category-1 candidate". Records: node table R8-U5, R9.5 and BARRIERS B21 suppl. say ONLY
    "candidate (literature check needed)"; category 1 is a suggestion in the R8 report / PLAN R8 section. Cautious reading applies.
 F2 l.344-347: Stewart risk described as bounded type & ">1/4" only. B21 suppl.: may contain stronger constant, general alpha or optimality.
 F3 l.414-415 (old text): "abstracts where available" for the 39 entries; prior_art.md (c): 7 abstract queries only.
 F4 l.2320 (old text): "no external review, which found them correct" garbled.
 O: R9-V1 two audits (1st MINOR_FIX); Larcher "record page of the author's university" = research.jku.at; non-exhaustive list; rem:no-ext (F3).
2026-11-29T17:14:10Z

# Final findings list BEFORE reading README.md
Required: 
 F1 D(i) category wording vs node table/R9.5/B21 (l.457-458; 2308-2309; follows l.2313).
 F2 Stewart risk too narrow (l.344-346): may also have stronger constants (incl. >= 1/sqrt3), general alpha, optimality.
 F3 "abstracts where available" (l.414-415) vs 7 abstract queries (prior_art.md c).
 F4 garbled audit sentence l.2320 ("no external review, which found them correct"); also ledger: audit verdict MINOR_FIX, 14 items, fixed.
 F5 l.285-286 "nothing here concerns ... the irrationality of any constant": false literally (Sec. 10 Step 1.1 proves sqrt3 irrational);
    same for l.2278-2279 ("or of any other constant").
 F6 l.2252 "CF facts of Step 1 come from the modules for Theorem A": (U1),(U2) are proved in R8U5Lower (abs_eps_rec, q_mul_abs_eps),
    (U3) in R8U5Local (Sys.params, Sys.S_eq); contradicts l.2169.
 F7 abstract l.130-134: weak search for finite-word inequalities and unread KL full text are missing
    (PLAN "R8 formalisation" item (3): limits must be in abstract, intro, prior art, limitations).
Optional: intro l.168 "These sentences repeat..." ; "defect" undefined in Sec. 8 / two usages; l.2258 "Step 9" now ambiguous;
 rem:no-extension cite (F3); R_tendsto not mentioned; R9-V1 two audits; Larcher "author's university"; "Not searched" list not exhaustive;
 NEW-1..4 comments still say "not audited"; KL bibitem says only 28 Nov check.
LaTeX: 3 runs exit 0, 36 pages, 0 LaTeX warnings, 0 overfull, 10 underfull; check_tex RESULT OK (10 unused labels).
2026-11-29T17:17:24Z
