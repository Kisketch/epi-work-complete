import EpiFormal.R7T1Cstar
/-! Audit entry for R7-T1 (`ν(W) ≥ 2/3`) and its corollary `c*(α) ≥ 2/3`. Each line must print
only `[propext, Classical.choice, Quot.sound]` (or a subset). -/
#print axioms R7T1.propA
#print axioms R7T1.propA_int
#print axioms R7T1.main
#print axioms R7T1.main_simple
#print axioms R7T1.main_strict
#print axioms R7T1.mstar_gt
#print axioms R7T1.nu_ge_iff_mstar_ge
#print axioms R7T1.main_iff_mstar
#print axioms R7T1.two_thirds_mem_lowerBounds
#print axioms R7T1.sanity_propA_instance
#print axioms R7T1.sanity_empty_word
#print axioms R7T1.cstar_gt
#print axioms R7T1.cstar_ge
#print axioms R7T1.sanity_cstar_example11

/-! ## Statement pins

For R7-T1, the definitions `nu`, `nuSimple`, `costSet`, `costSetSimple`, `cost`, `allTrivial`,
`vcost`, `vterm`, `cc`, `cc'`, `dK` are unfolded literally; `contK` is pinned by its recursion
and `ClosedWalk` (a structure) by its constructor and its edge field. For the corollary, `cstar`,
`KL`, `lattice` are unfolded; `BH`, `alpha`, `q`, `theta`, `dist0` are the R6-S2 objects, whose
alignment belongs to the R6-S2 audit. -/

/-- The vertex cost, fully unfolded: the maximum over `0 ≤ i < ℓ` (with base value `0`) of
`min(a, K - a) / (c_i c'_i)`, where `a` is the residue of `c_i r` modulo `K = K(W)`,
`c_i = K(w_1..w_i)` and `c'_i = K(w_{i+2}..w_ℓ)` (0-indexed `i`). -/
abbrev PinV (W : List ℕ) (r : ZMod (R6S7.revK W.reverse)) : ℚ :=
  ((List.range W.length).map (fun i =>
    ((min ((((R6S7.revK (W.take i).reverse : ℕ) : ℤ) * (r.val : ℤ) : ℤ) :
          ZMod (R6S7.revK W.reverse)).val
        (R6S7.revK W.reverse - (((R6S7.revK (W.take i).reverse : ℕ) : ℤ) * (r.val : ℤ) : ℤ).cast
          (R := ZMod (R6S7.revK W.reverse)).val) : ℕ) : ℚ) /
      ((R6S7.revK (W.take i).reverse : ℚ) * (R6S7.revK (W.drop (i + 1)).reverse : ℚ)))).foldr
    max 0

-- continuant: the three defining equations of PLAN_GRAPH S.1 (they determine it)
example : R6S7.contK [] = 1 := rfl
example (a : ℕ) : R6S7.contK [a] = a := rfl
example (l : List ℕ) (a b : ℕ) :
    R6S7.contK (l ++ [a, b]) = b * R6S7.contK (l ++ [a]) + R6S7.contK l :=
  R6S7.contK_append_two l a b
example (W : List ℕ) : R6S7.contK W = R6S7.revK W.reverse := rfl
example (W : List ℕ) : R6S7.sigma W =
    if W.length = 0 then 1 else R6S7.contK W.dropLast := rfl
example (W : List ℕ) (r : ZMod (R6S7.contK W)) : R6S7.vcost W r = PinV W r := rfl

-- a closed walk is exactly: a length `L ≥ 1`, vertices, real labels, and the edge congruences
example (W : List ℕ) (L : ℕ) (hL : 0 < L) (vert : Fin L → ZMod (R6S7.contK W)) (t : Fin L → ℝ)
    (edge : ∀ i, ∃ n : ℤ, t i = (((vert (finRotate L i)).val : ℝ)
      - (R6S7.sigma W : ℝ) * ((vert i).val : ℝ)) / (R6S7.contK W : ℝ) + n) :
    R6S7.ClosedWalk W := ⟨L, hL, vert, t, edge⟩
example (W : List ℕ) (C : R6S7.ClosedWalk W) (i : Fin C.L) :
    ∃ n : ℤ, C.t i = (((C.vert (finRotate C.L i)).val : ℝ)
      - (R6S7.sigma W : ℝ) * ((C.vert i).val : ℝ)) / (R6S7.contK W : ℝ) + n := C.edge i

/-- Pin of Proposition A. -/
example : ∀ W : List ℕ, (∀ a ∈ W, 1 ≤ a) → 2 ≤ R6S7.revK W.reverse →
    ∀ r : ZMod (R6S7.revK W.reverse), r ≠ 0 → (2 : ℚ) / 3 < PinV W r := R7T1.propA

/-- **Pin of R7-T1** (PLAN_GRAPH §R7.3), closed-walk reading, with `ν`, the costs and the
nontriviality condition unfolded. -/
example : ∀ W : List ℕ, (∀ a ∈ W, 1 ≤ a) →
    (2 : ℝ) / 3 ≤ sInf {x : ℝ | ∃ C : R6S7.ClosedWalk W,
      ¬ (∀ i, C.vert i = 0 ∧ C.t i = 0) ∧
      Finset.univ.sup' ⟨⟨0, C.hL⟩, Finset.mem_univ _⟩
        (fun i => max ((PinV W (C.vert i) : ℚ) : ℝ) |C.t i|) = x} := R7T1.main

/-- Pin of R7-T1, simple-cycle reading. -/
example : ∀ W : List ℕ, (∀ a ∈ W, 1 ≤ a) →
    (2 : ℝ) / 3 ≤ sInf {x : ℝ | ∃ C : R6S7.ClosedWalk W, Function.Injective C.vert ∧
      ¬ (∀ i, C.vert i = 0 ∧ C.t i = 0) ∧
      Finset.univ.sup' ⟨⟨0, C.hL⟩, Finset.mem_univ _⟩
        (fun i => max ((PinV W (C.vert i) : ℚ) : ℝ) |C.t i|) = x} := R7T1.main_simple

/-- The `sInf` in `ν(W)` is a minimum (no junk value of `sInf`): for every word of positive
integers, `ν(W)` (both readings) is the least element of the set of costs. -/
example (W : List ℕ) (hW : ∀ a ∈ W, 1 ≤ a) :
    IsLeast (R6S7.costSet W) (R6S7.nu W) ∧
    IsLeast (R6S7.costSetSimple W) (R6S7.nuSimple W) := by
  rcases Nat.lt_or_ge (R6S7.contK W) 2 with h | h
  · have hK1 := R6S7.contK_pos W hW
    obtain ⟨a, b, c, d⟩ := R6S7.cor2_K_eq_one W (by omega)
    rw [b, d]; exact ⟨a, c⟩
  · obtain ⟨a, b, c, d⟩ := R6S7.cor2_K_ge_two W hW h
    rw [b, d]; exact ⟨a, c⟩

/-- Pin of the corollary, with `c*(α)` unfolded. -/
example : ∀ X : R6S2.BH, ENNReal.ofReal (2 / 3) ≤
    ⨅ β ∈ ({β : ℝ | ∃ u v : ℤ, β = u * R6S2.alpha X.a + v})ᶜ,
      Filter.limsup (fun n => ENNReal.ofReal
        (R6S2.dist0 ((R6S2.q X.a n : ℝ) * β) / R6S2.theta X.a n)) Filter.atTop :=
  R7T1.cstar_ge
example : ∀ X : R6S2.BH, ENNReal.ofReal (2 / 3) < R6S2.cstar X.a := R7T1.cstar_gt
