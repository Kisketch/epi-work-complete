# audit2 / 06 notes after README.md (step 7) and after reading old lines 799-1012
README vs paper: consistent (36 pages, 10 underfull, byte-identical old parts confirmed by s5, renaming tables match). One mismatch:
 README "That audit found NEW-1 to NEW-4 correct"; old README (7b86f4e) says the same and adds NEW-5 to the UNAUDITED list. Paper
 l.2317-2320 says the audit found all listed items, incl. NEW-5 (rem:lean-route, D(m,-1), empty sum), correct -> F4 widened.
 README l.164/166 (category wording) must follow F1.
F1 widened: R7.5 PASS(B23) freezes category-1 wording for R7-T1 until the B23 searches are done; B23 not cleared. Node table row says
 "if proved, candidate for 1 (negative search only; B23 open)". Conflict -> cautious wording also for Thm C and cor:twothirds.
Added required: "These sentences repeat..." l.168; "Step 9" l.2258; term "defect" (l.1169/1184 undefined; l.1430 vs l.1473).
Old proofs: read line by line 463-765, 799-1131, 1974-2048 (byte-identical to 7b86f4e except \allowbreak): no gap found; NEW-5 maths
 (D(m,-1)=q_m; empty sum for k=1) re-derived ok. Old STATEMENTS compared with R6-S2.md 0.1-0.3 and R6-S7-mstar.md: same.
 NOT compared line by line with the rest of R6-S2.md / R6-S7-mstar.md. rem:lean-route not checked against R6S2Main.lean.
Old version (7b86f4e = blob of 7a68b8a) compiled here: 18 pages, 0 overfull: README claim confirmed.
2026-11-29T17:18:54Z
