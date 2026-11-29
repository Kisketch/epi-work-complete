import EpiFormal.R7T1Gap
import EpiFormal.R6S2Main

/-!
# R7-T1, last sentence: `c*(α) ≥ 2/3` (in fact `> 2/3`) for block Hurwitz numbers

Combines `R7T1.main_strict` with R6-S2 (`R6S2.main : c*(α) = ν(W)`). The objects `R6S2.BH`,
`R6S2.cstar`, `R6S2.KL`, `R6S2.lattice` are reused, not redefined. The result covers block
Hurwitz numbers with a single block word `W` (the scope of R6-S2) only; the strict inequality
holds for each number separately and gives no strict bound on the infimum over all of them.

No proof-escape tactics, no project axioms.
-/

namespace R7T1

/-- For every block Hurwitz number `α`: `c*(α) > 2/3`. -/
theorem cstar_gt (X : R6S2.BH) : ENNReal.ofReal (2 / 3) < R6S2.cstar X.a := by
  have h := (main_strict X.W X.hW).1
  rw [(R6S2.main X).1]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) h)).2 h

/-- The last sentence of R7-T1 as stated: `c*(α) ≥ 2/3` for every block Hurwitz number `α`. -/
theorem cstar_ge (X : R6S2.BH) : ENNReal.ofReal (2 / 3) ≤ R6S2.cstar X.a :=
  (cstar_gt X).le

/-- Sanity: the corollary applies to the concrete datum `BH.example11` (`W = (1,1)`, `A_k = k`). -/
theorem sanity_cstar_example11 :
    ENNReal.ofReal (2 / 3) < R6S2.cstar R6S2.BH.example11.a :=
  cstar_gt R6S2.BH.example11

end R7T1

#print axioms R7T1.cstar_gt
#print axioms R7T1.cstar_ge
#print axioms R7T1.sanity_cstar_example11
