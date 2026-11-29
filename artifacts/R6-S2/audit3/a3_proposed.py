# audit3 / a3_proposed.py : apply the proposed replacements to a COPY of the paper (each old string must occur
# exactly once) and write it to the build dir. Nothing in the repository is edited.
# usage: python3 -I artifacts/R6-S2/audit3/a3_proposed.py <build dir>
import sys
t = open("artifacts/R6-S2/paper_draft.tex").read()
REP = [
("R1a", r"\item \textbf{Internal audit of this version.} The text", r"\item \textbf{Internal audit of the text added on 29 November.} The text"),
("R1b", r"""bibliography. This text was covered by one isolated internal audit on 29 November 2026 (artifacts/R6-S2/audit2;
verdict MINOR\_FIX). The audit found no mathematical gap in the printed proofs. It was not""",
r"""bibliography. An earlier version of this text (sha256 prefix \texttt{661e5330}) was covered by one isolated internal
audit on 29 November 2026 (notes and scripts in artifacts/R6-S2/audit2). The verdict, MINOR\_FIX, comes from the
auditor's report and is recorded in the project ledger; the notes do not state it. The audit found no mathematical
gap in the printed proofs of Theorems~\ref{thm:C} and~\ref{thm:D}, Corollary~\ref{cor:twothirds} and
Remark~\ref{rem:no-extension}. It was not"""),
("R1c", r"no audit separate from the audit of this version, but", r"no audit separate from the audit of 29 November described above, but"),
("R1d", r"""% "Classification", "Internal audit of this version" and""", r"""% "Classification", "Internal audit of the text added on 29 November" and"""),
("R2", r"""(artifacts/R6-S2/audit\_*; verdict MINOR\_FIX; changes made afterwards). It is recorded as finding Remark~\ref{rem:theta-conv},
Example~\ref{ex:calib}, Proposition~\ref{prop:W-empty} and Example~\ref{ex:e} correct (the last as a
conditional statement). No such finding is recorded separately for Remark~\ref{rem:W-empty}, or for
Remark~\ref{rem:lean-route} and the two editorial additions. There""",
r"""(scripts and outputs in artifacts/R6-S2/audit\_*; changes made afterwards). The verdict, MINOR\_FIX, is recorded in
the project ledger, not in those files. The auditor's report is not in the repository; the drafting agent's
README says that the audit found Remark~\ref{rem:theta-conv}, Example~\ref{ex:calib},
Proposition~\ref{prop:W-empty} and Example~\ref{ex:e} correct (the last as a conditional statement). For that
audit, no such finding is recorded separately for Remark~\ref{rem:W-empty}, or for Remark~\ref{rem:lean-route} and
the two editorial additions. According to its notes, the audit of 29 November (next item) also read the passages
that contain all of these and found no gap. It re-derived the two editorial additions, but did not check
Remark~\ref{rem:lean-route} against the Lean file. There"""),
("R3a", r"(by a short derivation given here, checked only in one internal audit)", r"(by a short derivation given here, checked only in internal audits)"),
("R3b", r"has been checked only in one internal audit).", r"has been checked only in internal audits)."),
("R4", r"""random and hill-climbing searches over finitely supported
defect patterns found no value""",
r"""random and hill-climbing searches over finitely supported
integer perturbations of the recurrence in (F1) (the script calls them defects; this is not the meaning of
``defect'' in Section~\ref{sec:thmC} or~\ref{sec:thmD}) found no value"""),
("O1", r"and the counterpart of (U3) is in" + "\n" + r"\texttt{R8U5Local} (\texttt{Sys.params}, \texttt{Sys.S\_eq}). Also,",
r"and \texttt{R8U5Local} has the formula for $\theta_n$ in (U3) in product form (\texttt{Sys.params}) and" + "\n" +
r"the sum in (U4) (\texttt{Sys.S\_eq}), but no separate formulas for $\theta_{n\pm1}$. Also,"),
("O2", r"paper may contain stronger lower bounds (possibly", r"paper may contain stronger lower bounds for $\KL_\alpha(\beta)$ (possibly"),
]
for k, o, n in REP:
    c = t.count(o); print(k, "occurrences of old string:", c); assert c == 1
    t = t.replace(o, n)
print("control, absent string count:", t.count("THIS STRING IS NOT IN THE PAPER"))
open(sys.argv[1] + "/proposed.tex", "w").write(t)
print("COMPLETED a3_proposed")
