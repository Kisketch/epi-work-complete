import EpiFormal.R8Kappa
/-! Audit entry for R8-U5 and R8-U4 (with the combined result `κ_* = 1/√3`). Each `#print axioms`
line must be exactly `[propext, Classical.choice, Quot.sound]`. -/
-- step 5, step 6 (letter 2, no slack), step 7 (three consecutive defects)
#print axioms R8.alg_letter_one
#print axioms R8.alg_letter_two_sides
#print axioms R8.alg_letter_two
#print axioms R8.alg_three
#print axioms R8.Sol.letter_one
#print axioms R8.Sol.letter_two
#print axioms R8.Sol.letter_ge_three
#print axioms R8.Sol.three_defects
#print axioms R8.Sol.defects_finite
-- step 1, step 2, sequence form of U5
#print axioms R8.sys_of_isCF
#print axioms R8.mem_lattice_of_defects
#print axioms R8.mem_lattice_of_le
#print axioms R8.KL_ge
#print axioms R8.cstar_ge
-- √3
#print axioms R8.a3_isCF
#print axioms R8.alpha_a3
#print axioms R8.beta0_notMem
#print axioms R8.R_bound
#print axioms R8.KL_beta0
-- alignment with irrational numbers
#print axioms R8.cfDigits_spec
#print axioms R8.eq_cfDigits
#print axioms R8.cfDigits_isCF
#print axioms R8.alpha_cfDigits
#print axioms R8.irrational_alpha
#print axioms R8.cfEquiv
#print axioms R8.cstarReal_eq
#print axioms R8.cstarReal_unfold
#print axioms R8.kappaStar_eq_sequences
-- U5 for irrational numbers, U4, combined result, sanity checks
#print axioms R8.U5_irrational
#print axioms R8.U5_irrational_any
#print axioms R8.cstarReal_ge
#print axioms R8.kappaStar_ge
#print axioms R8.cfDigits_sqrt3
#print axioms R8.U4a
#print axioms R8.U4a_upper
#print axioms R8.cstarReal_sqrt3
#print axioms R8.cstarReal_sqrt3_attained
#print axioms R8.kappaStar_eq
#print axioms R8.kappaStar_attained_sqrt3
#print axioms R8.kappaStar_attained
#print axioms R8.KL_isLeast
#print axioms R8.sanity_hypotheses
#print axioms R8.sanity_U5
#print axioms R8.sanity_constant

/-! ## Pins, part 1: every definition used in the statements -/

open Filter Topology

section Definitions

variable (a : ℕ → ℤ) (x β : ℝ) (n : ℕ)

example : R6S2.IsCF a = ∀ n, 1 ≤ n → 1 ≤ a n := rfl

-- `q_n`: initial values and recurrence, which determine the sequence
example : R6S2.q a 0 = 1 := rfl
example : R6S2.q a 1 = a 1 := R6S2.q_one a
example : R6S2.q a (n+2) = a (n+2) * R6S2.q a (n+1) + R6S2.q a n := rfl

-- `p_n`: initial values and recurrence, which determine the sequence
example : R6S2.p a 0 = a 0 := rfl
example : R6S2.p a 1 = a 1 * a 0 + 1 := R6S2.p_one a
example : R6S2.p a (n+2) = a (n+2) * R6S2.p a (n+1) + R6S2.p a n := rfl

-- `alpha a`: its defining series, and the fact that it is `lim p_n/q_n`
example : R6S2.alpha a =
    (a 0 : ℝ) + ∑' j, (-1 : ℝ) ^ j / ((R6S2.q a j : ℝ) * R6S2.q a (j+1)) := rfl
example (ha : ∀ n, 1 ≤ n → 1 ≤ a n) :
    Tendsto (fun n => (R6S2.p a n : ℝ) / R6S2.q a n) atTop (𝓝 (R6S2.alpha a)) :=
  R6S2.tendsto_conv ha

example : R6S2.theta a n =
    (R6S2.q a n : ℝ) * |(R6S2.q a n : ℝ) * R6S2.alpha a - R6S2.p a n| := rfl

-- `‖x‖`: the definition, and the fact that it is the minimum of `|x - k|` over integers `k`
example : R6S2.dist0 x = |x - round x| := rfl
example : IsLeast {d | ∃ k : ℤ, d = |x - k|} (R6S2.dist0 x) := R6S2.dist0_isLeast x

example : R6S2.lattice x = {β | ∃ u v : ℤ, β = u * x + v} := rfl

example : R6S2.KL a β = limsup (fun n => ENNReal.ofReal
    (|(R6S2.q a n : ℝ) * β - round ((R6S2.q a n : ℝ) * β)| /
      ((R6S2.q a n : ℝ) * |(R6S2.q a n : ℝ) * R6S2.alpha a - R6S2.p a n|))) atTop := rfl

example : R6S2.cstar a =
    ⨅ β ∈ ({β : ℝ | ∃ u v : ℤ, β = u * R6S2.alpha a + v})ᶜ, R6S2.KL a β := rfl

-- the regular continued fraction algorithm
example : R6S2.cfSeq x 0 = x := rfl
example : R6S2.cfSeq x (n+1) = 1 / (R6S2.cfSeq x n - ⌊R6S2.cfSeq x n⌋) := rfl
example : R8.cfDigits x n = ⌊R6S2.cfSeq x n⌋ := rfl

example : R8.cstarReal x = R6S2.cstar (fun m => ⌊R6S2.cfSeq x m⌋) := rfl
example : R8.kappaStar = ⨅ x ∈ {x : ℝ | Irrational x},
    R6S2.cstar (fun m => ⌊R6S2.cfSeq x m⌋) := rfl

example : R8.a3 n = if n = 0 then 1 else if n % 2 = 1 then 1 else 2 := rfl
example : R8.beta0 = (3 - √3) / 6 := rfl

end Definitions

/-! ## Pins, part 2: the three statements without any project definition

`z`, `P`, `Q` are **arbitrary** functions satisfying, for each irrational `x`, the equations of
the regular continued fraction algorithm and of the convergents:
`z_0 = x`, `z_{m+1} = 1/(z_m - ⌊z_m⌋)`, `a_m = ⌊z_m⌋`, `q_0 = 1`, `q_1 = a_1`, `p_0 = a_0`,
`p_1 = a_1 a_0 + 1`, and `X_{n+2} = a_{n+2} X_{n+1} + X_n` for `X = p, q`. -/

/-- the equations of the algorithm and of the convergents (an abbreviation for the hypotheses
below; it mentions no project definition) -/
abbrev PinCF (x : ℝ) (z : ℕ → ℝ) (P Q : ℕ → ℤ) : Prop :=
  z 0 = x ∧ (∀ m, z (m+1) = 1 / (z m - ⌊z m⌋)) ∧
  Q 0 = 1 ∧ Q 1 = ⌊z 1⌋ ∧ (∀ n, Q (n+2) = ⌊z (n+2)⌋ * Q (n+1) + Q n) ∧
  P 0 = ⌊z 0⌋ ∧ P 1 = ⌊z 1⌋ * ⌊z 0⌋ + 1 ∧ (∀ n, P (n+2) = ⌊z (n+2)⌋ * P (n+1) + P n)

/-- `limsup_n ‖q_n β‖ / (q_n |q_n x - p_n|)`, in `ℝ≥0∞` (it mentions no project definition) -/
noncomputable abbrev PinKL (x : ℝ) (P Q : ℕ → ℤ) (β : ℝ) : ENNReal :=
  limsup (fun n => ENNReal.ofReal
    (|(Q n : ℝ) * β - round ((Q n : ℝ) * β)| / ((Q n : ℝ) * |(Q n : ℝ) * x - P n|))) atTop

/-- the equations determine `P` and `Q`, and they are the sequences used in `R6S2.KL` -/
theorem pinCF_unique {x : ℝ} {z : ℕ → ℝ} {P Q : ℕ → ℤ} (h : PinCF x z P Q) :
    Q = R6S2.q (R8.cfDigits x) ∧ P = R6S2.p (R8.cfDigits x) := by
  obtain ⟨z0, zs, Q0, Q1, Qs, P0, P1, Ps⟩ := h
  have hd : ∀ m, R8.cfDigits x m = ⌊z m⌋ := R8.cfDigits_spec x z z0 zs
  have hq : ∀ n, Q n = R6S2.q (R8.cfDigits x) n ∧ Q (n+1) = R6S2.q (R8.cfDigits x) (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨Q0, by rw [R6S2.q_one, hd]; exact Q1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : R6S2.q (R8.cfDigits x) (n+2) = R8.cfDigits x (n+2) *
        R6S2.q (R8.cfDigits x) (n+1) + R6S2.q (R8.cfDigits x) n := rfl
      rw [e, hd, ← ih.1, ← ih.2]; exact Qs n
  have hp : ∀ n, P n = R6S2.p (R8.cfDigits x) n ∧ P (n+1) = R6S2.p (R8.cfDigits x) (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [R6S2.p_zero, hd]; exact P0, by rw [R6S2.p_one, hd, hd]; exact P1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : R6S2.p (R8.cfDigits x) (n+2) = R8.cfDigits x (n+2) *
        R6S2.p (R8.cfDigits x) (n+1) + R6S2.p (R8.cfDigits x) n := rfl
      rw [e, hd, ← ih.1, ← ih.2]; exact Ps n
  exact ⟨funext fun n => (hq n).1, funext fun n => (hp n).1⟩

/-- for irrational `x`, the definition-free functional is `R6S2.KL` -/
theorem pinKL_eq {x : ℝ} (hx : Irrational x) {z : ℕ → ℝ} {P Q : ℕ → ℤ} (h : PinCF x z P Q)
    (β : ℝ) : PinKL x P Q β = R6S2.KL (R8.cfDigits x) β := by
  obtain ⟨rfl, rfl⟩ := pinCF_unique h
  unfold R6S2.KL R6S2.theta R6S2.dist0
  rw [R8.alpha_cfDigits hx]

/-- the equations have a solution for every real `x`, so the pins below are not vacuous -/
example (x : ℝ) : ∃ z P Q, PinCF x z P Q :=
  ⟨R6S2.cfSeq x, R6S2.p (R8.cfDigits x), R6S2.q (R8.cfDigits x), rfl, fun _ => rfl, rfl,
    R6S2.q_one _, fun _ => rfl, rfl, R6S2.p_one _, fun _ => rfl⟩

/-- **Pin of R8-U5** (PLAN_GRAPH §R8.3), for every irrational `x` and every
`β ∈ ℝ ∖ (ℤx + ℤ)`, with everything written out. -/
theorem pin_U5 : ∀ x : ℝ, Irrational x → ∀ β : ℝ, (¬ ∃ u v : ℤ, β = u * x + v) →
    ∀ (z : ℕ → ℝ) (P Q : ℕ → ℤ),
    (z 0 = x ∧ (∀ m, z (m+1) = 1 / (z m - ⌊z m⌋)) ∧
      Q 0 = 1 ∧ Q 1 = ⌊z 1⌋ ∧ (∀ n, Q (n+2) = ⌊z (n+2)⌋ * Q (n+1) + Q n) ∧
      P 0 = ⌊z 0⌋ ∧ P 1 = ⌊z 1⌋ * ⌊z 0⌋ + 1 ∧
      (∀ n, P (n+2) = ⌊z (n+2)⌋ * P (n+1) + P n)) →
    ENNReal.ofReal (1 / √3) ≤ limsup (fun n => ENNReal.ofReal
      (|(Q n : ℝ) * β - round ((Q n : ℝ) * β)| /
        ((Q n : ℝ) * |(Q n : ℝ) * x - P n|))) atTop := by
  intro x hx β hβ z P Q h
  exact (R8.U5_irrational x hx β hβ).trans (pinKL_eq hx h β).ge

/-- **Pin of R8-U4(a)**, with everything written out. -/
theorem pin_U4a : (¬ ∃ u v : ℤ, (3 - √3) / 6 = u * √3 + v) ∧
    ∀ (z : ℕ → ℝ) (P Q : ℕ → ℤ),
    (z 0 = √3 ∧ (∀ m, z (m+1) = 1 / (z m - ⌊z m⌋)) ∧
      Q 0 = 1 ∧ Q 1 = ⌊z 1⌋ ∧ (∀ n, Q (n+2) = ⌊z (n+2)⌋ * Q (n+1) + Q n) ∧
      P 0 = ⌊z 0⌋ ∧ P 1 = ⌊z 1⌋ * ⌊z 0⌋ + 1 ∧
      (∀ n, P (n+2) = ⌊z (n+2)⌋ * P (n+1) + P n)) →
    limsup (fun n => ENNReal.ofReal
      (|(Q n : ℝ) * ((3 - √3) / 6) - round ((Q n : ℝ) * ((3 - √3) / 6))| /
        ((Q n : ℝ) * |(Q n : ℝ) * √3 - P n|))) atTop = ENNReal.ofReal (1 / √3) :=
  ⟨R8.U4a.1, fun _ _ _ h => (pinKL_eq R8.irrational_sqrt3 h _).trans R8.U4a.2⟩

/-- **Pin of the combined result**, with everything written out: `κ_* = 1/√3`, and it is the
value of `c*` at `√3`, where it is attained by `β₀ = (3 - √3)/6`. -/
theorem pin_kappa : ∀ (z : ℝ → ℕ → ℝ) (P Q : ℝ → ℕ → ℤ),
    (∀ x : ℝ, Irrational x → z x 0 = x ∧ (∀ m, z x (m+1) = 1 / (z x m - ⌊z x m⌋)) ∧
      Q x 0 = 1 ∧ Q x 1 = ⌊z x 1⌋ ∧ (∀ n, Q x (n+2) = ⌊z x (n+2)⌋ * Q x (n+1) + Q x n) ∧
      P x 0 = ⌊z x 0⌋ ∧ P x 1 = ⌊z x 1⌋ * ⌊z x 0⌋ + 1 ∧
      (∀ n, P x (n+2) = ⌊z x (n+2)⌋ * P x (n+1) + P x n)) →
    (⨅ x ∈ {x : ℝ | Irrational x}, ⨅ β ∈ ({β : ℝ | ∃ u v : ℤ, β = u * x + v})ᶜ,
      limsup (fun n => ENNReal.ofReal
        (|(Q x n : ℝ) * β - round ((Q x n : ℝ) * β)| /
          ((Q x n : ℝ) * |(Q x n : ℝ) * x - P x n|))) atTop) = ENNReal.ofReal (1 / √3) ∧
    Irrational √3 ∧
    (⨅ β ∈ ({β : ℝ | ∃ u v : ℤ, β = u * √3 + v})ᶜ,
      limsup (fun n => ENNReal.ofReal
        (|(Q √3 n : ℝ) * β - round ((Q √3 n : ℝ) * β)| /
          ((Q √3 n : ℝ) * |(Q √3 n : ℝ) * √3 - P √3 n|))) atTop) = ENNReal.ofReal (1 / √3) ∧
    (¬ ∃ u v : ℤ, (3 - √3) / 6 = u * √3 + v) ∧
    limsup (fun n => ENNReal.ofReal
      (|(Q √3 n : ℝ) * ((3 - √3) / 6) - round ((Q √3 n : ℝ) * ((3 - √3) / 6))| /
        ((Q √3 n : ℝ) * |(Q √3 n : ℝ) * √3 - P √3 n|))) atTop = ENNReal.ofReal (1 / √3) := by
  intro z P Q h
  have hc : ∀ x : ℝ, Irrational x → (⨅ β ∈ ({β : ℝ | ∃ u v : ℤ, β = u * x + v})ᶜ,
      PinKL x (P x) (Q x) β) = R8.cstarReal x := by
    intro x hx
    unfold R8.cstarReal R6S2.cstar R6S2.lattice
    rw [R8.alpha_cfDigits hx]
    exact iInf_congr (fun β => iInf_congr (fun _ => pinKL_eq hx (h x hx) β))
  refine ⟨?_, R8.irrational_sqrt3, ?_, pin_U4a.1, pin_U4a.2 _ _ _ (h _ R8.irrational_sqrt3)⟩
  · rw [← R8.kappaStar_eq]
    exact iInf_congr (fun x => iInf_congr (fun hx => hc x hx))
  · rw [← R8.cstarReal_sqrt3]
    exact hc _ R8.irrational_sqrt3

-- the pins themselves
#print axioms pin_U5
#print axioms pin_U4a
#print axioms pin_kappa

/-! ## Pins, part 3: the theorems of the modules have exactly these statements -/

example : ∀ a : ℕ → ℤ, (∀ n, 1 ≤ n → 1 ≤ a n) → ∀ β : ℝ,
    β ∉ {β : ℝ | ∃ u v : ℤ, β = u * R6S2.alpha a + v} →
    ENNReal.ofReal (1 / √3) ≤ limsup (fun n => ENNReal.ofReal
      (R6S2.dist0 ((R6S2.q a n : ℝ) * β) / R6S2.theta a n)) atTop := R8.KL_ge
example : ∀ x : ℝ, Irrational x → ENNReal.ofReal (1 / √3) ≤ R8.cstarReal x := R8.cstarReal_ge
example : ∀ n : ℕ, |R6S2.dist0 ((R6S2.q R8.a3 n : ℝ) * ((3 - √3) / 6)) / R6S2.theta R8.a3 n
    - 1 / √3| < 1 / (2 * (R6S2.q R8.a3 n : ℝ)) := R8.R_bound
example : ∀ x : ℝ, Irrational x → ∀ a : ℕ → ℤ, ((∀ n, 1 ≤ n → 1 ≤ a n) ∧ R6S2.alpha a = x) ↔
    a = R8.cfDigits x := fun _ hx _ =>
  ⟨fun h => R8.eq_cfDigits h.1 h.2, fun h => h ▸ ⟨R8.cfDigits_isCF hx, R8.alpha_cfDigits hx⟩⟩
example : ∀ a : ℕ → ℤ, (∀ n, 1 ≤ n → 1 ≤ a n) → Irrational (R6S2.alpha a) :=
  fun _ ha => R8.irrational_alpha ha
example : R8.kappaStar = ENNReal.ofReal (1 / √3) := R8.kappaStar_eq
example : ∃ x : ℝ, Irrational x ∧ R8.cstarReal x = R8.kappaStar :=
  ⟨√3, R8.kappaStar_attained_sqrt3⟩
