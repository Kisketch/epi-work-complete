import EpiFormal.R8U5Lower
import EpiFormal.R8U4Sqrt3

/-!
# R8: alignment with irrational numbers, and `κ_* = 1/√3`

`R6S2.KL` and `R6S2.cstar` take a sequence of partial quotients; R8-U5 and `κ_*` are about
irrational numbers. This module makes the passage explicit and proves that it loses nothing.

* `cfDigits x` is the output of the regular continued fraction algorithm on `x`
  (`⌊cfSeq x m⌋`, `cfSeq` from `R6S2Localize`);
* (i) `cfDigits_isCF`, `alpha_cfDigits`: for irrational `x` it is a regular continued fraction
  with value `x`;
* (ii) `eq_cfDigits`: it is the **only** one; so "for `cfDigits x`" and "for every `a` with
  `IsCF a` and `alpha a = x`" are the same statement (`U5_irrational`, `U5_irrational_any`);
* (iii) `irrational_alpha`: `IsCF a` implies that `alpha a` is irrational. `cfEquiv` packages
  (i)–(iii) as a bijection;
* (iv) `cstarReal x = c*(x)` and `kappaStar = inf {c*(x) : x irrational}`;
  `kappaStar_eq_sequences` says that the infimum over sequences is the same.

Main results: `U5_irrational`, `cstarReal_ge`, `U4a`, `cstarReal_sqrt3`, `kappaStar_eq`,
`kappaStar_attained`. Nothing is claimed about uniqueness of the extremal pair, about a gap
above `1/√3`, or about `c*(x)` for any other `x`. No proof-escape tactics, no project axioms.
-/

open Filter Topology

namespace R8

open R6S2

/-! ## Part 1. Continued fractions of irrational numbers -/

/-- the partial quotients given by the regular continued fraction algorithm on `x` -/
noncomputable def cfDigits (x : ℝ) : ℕ → ℤ := fun m => ⌊cfSeq x m⌋

/-- the algorithm, stated without `cfSeq`: `cfDigits x m = ⌊x_m⌋` for the sequence determined by
`x_0 = x`, `x_{m+1} = 1/(x_m - ⌊x_m⌋)` -/
theorem cfDigits_spec (x : ℝ) (z : ℕ → ℝ) (h0 : z 0 = x)
    (hs : ∀ m, z (m+1) = 1 / (z m - ⌊z m⌋)) (m : ℕ) : cfDigits x m = ⌊z m⌋ := by
  have h : ∀ m, cfSeq x m = z m := by
    intro m
    induction m with
    | zero => exact h0.symm
    | succ m ih =>
      rw [hs m, ← ih]; rfl
  rw [← h m]; rfl

/-- the complete quotients of `alpha a` are the iterates of the algorithm -/
theorem cfSeq_alpha {a : ℕ → ℤ} (ha : IsCF a) (m : ℕ) : cfSeq (alpha a) m = cq a m := by
  induction m with
  | zero => exact (cq_zero a).symm
  | succ m ih =>
    obtain ⟨h1, h2⟩ := (cf_algorithm ha).2 m
    rw [h2]
    change 1 / (cfSeq (alpha a) m - ⌊cfSeq (alpha a) m⌋) = _
    rw [ih, h1]

/-- (ii) **uniqueness**: a regular continued fraction with value `x` is `cfDigits x` -/
theorem eq_cfDigits {a : ℕ → ℤ} (ha : IsCF a) {x : ℝ} (h : alpha a = x) : a = cfDigits x := by
  funext m
  have h1 := ((cf_algorithm ha).2 m).1
  rw [← cfSeq_alpha ha m, h] at h1
  exact h1.symm

/-- (i) for irrational `x`, `cfDigits x` is a regular continued fraction -/
theorem cfDigits_isCF {x : ℝ} (hx : Irrational x) : IsCF (cfDigits x) := by
  obtain ⟨a, ha, hax⟩ := exists_isCF_alpha x hx
  rw [← eq_cfDigits ha hax]; exact ha

/-- (i) for irrational `x`, the value of `cfDigits x` is `x` -/
theorem alpha_cfDigits {x : ℝ} (hx : Irrational x) : alpha (cfDigits x) = x := by
  obtain ⟨a, ha, hax⟩ := exists_isCF_alpha x hx
  rw [← eq_cfDigits ha hax]; exact hax

/-- (iii) the value of a regular (infinite) continued fraction is irrational -/
theorem irrational_alpha {a : ℕ → ℤ} (ha : IsCF a) : Irrational (alpha a) := by
  rintro ⟨r, hr⟩
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hev := (q_tendsto ha).eventually_gt_atTop (r.den : ℝ)
  obtain ⟨n, hn⟩ := hev.exists
  -- `ε_n · den r` is an integer with absolute value in `(0, 1)`
  have hval : alpha a * r.den = r.num := by
    rw [← hr]; exact_mod_cast Rat.mul_den_eq_num r
  have hint : eps a n * r.den = ((q a n * r.num - p a n * r.den : ℤ) : ℝ) := by
    simp only [eps]; push_cast; rw [← hval]; ring
  have hpos : 0 < |eps a n| := by
    rw [abs_eps_eq ha n]; exact one_div_pos.2 (den_pos ha n)
  have hq0 := qR_pos ha (n+1)
  have hle : (q a n : ℝ) ≤ q a (n+1) := by exact_mod_cast q_mono_succ ha n
  have hlt : |eps a n * r.den| < 1 := by
    rw [abs_mul, abs_of_pos hd]
    have h1 := mul_lt_mul_of_pos_right (abs_eps_lt ha n) hd
    have h2 : 1 / (q a (n+1) : ℝ) * r.den ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one hq0]; linarith
    linarith
  rw [hint] at hlt
  have h0 : q a n * r.num - p a n * r.den = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  rw [h0, Int.cast_zero] at hint
  rcases mul_eq_zero.1 hint with h | h
  · rw [h, abs_zero] at hpos; exact lt_irrefl _ hpos
  · exact hd.ne' h

/-- (i)–(iii) together: regular continued fractions are in bijection with irrational numbers,
by `a ↦ alpha a` and `x ↦ cfDigits x` -/
noncomputable def cfEquiv : {a : ℕ → ℤ // IsCF a} ≃ {x : ℝ // Irrational x} where
  toFun a := ⟨alpha a.1, irrational_alpha a.2⟩
  invFun x := ⟨cfDigits x.1, cfDigits_isCF x.2⟩
  left_inv a := Subtype.ext (eq_cfDigits a.2 rfl).symm
  right_inv x := Subtype.ext (alpha_cfDigits x.2)

/-- (iv) `c*(x)` for a real number `x` (used for irrational `x`): `c*` of its regular continued
fraction -/
noncomputable def cstarReal (x : ℝ) : ENNReal := cstar (cfDigits x)

/-- (iv) `κ_* = inf {c*(x) : x ∈ ℝ ∖ ℚ}`, in `ℝ≥0∞` -/
noncomputable def kappaStar : ENNReal := ⨅ x ∈ {x : ℝ | Irrational x}, cstarReal x

/-- `c*(x)` does not depend on how the continued fraction of `x` is presented -/
theorem cstarReal_eq {a : ℕ → ℤ} (ha : IsCF a) {x : ℝ} (h : alpha a = x) :
    cstarReal x = cstar a := by
  rw [cstarReal, ← eq_cfDigits ha h]

/-- `c*(x)` in terms of `x` only: for irrational `x`, the infimum over `β ∉ ℤx + ℤ` of
`limsup_n ‖q_nβ‖ / (q_n |q_n x - p_n|)`, with `p_n/q_n` the convergents of `x` -/
theorem cstarReal_unfold {x : ℝ} (hx : Irrational x) :
    cstarReal x = ⨅ β ∈ (lattice x)ᶜ, limsup (fun n => ENNReal.ofReal
      (dist0 ((q (cfDigits x) n : ℝ) * β) /
        ((q (cfDigits x) n : ℝ) * |(q (cfDigits x) n : ℝ) * x - p (cfDigits x) n|))) atTop := by
  unfold cstarReal cstar KL theta
  rw [alpha_cfDigits hx]

/-- the infimum over irrational numbers equals the infimum over regular continued fractions -/
theorem kappaStar_eq_sequences : kappaStar = ⨅ a ∈ {a : ℕ → ℤ | IsCF a}, cstar a := by
  apply le_antisymm
  · refine le_iInf₂ (fun a ha => ?_)
    rw [← cstarReal_eq ha rfl]
    exact iInf₂_le (alpha a) (irrational_alpha ha)
  · exact le_iInf₂ (fun x hx => iInf₂_le (cfDigits x) (cfDigits_isCF hx))

/-! ## Part 2. R8-U5 for irrational numbers -/

/-- **R8-U5**: for every irrational `x` and every real `β ∉ ℤx + ℤ`, `𝒦_x(β) ≥ 1/√3` -/
theorem U5_irrational (x : ℝ) (hx : Irrational x) (β : ℝ) (hβ : β ∉ lattice x) :
    ENNReal.ofReal (1 / √3) ≤ KL (cfDigits x) β :=
  KL_ge _ (cfDigits_isCF hx) β (by rw [alpha_cfDigits hx]; exact hβ)

/-- R8-U5 for **every** regular continued fraction `a` with value `x` (by (ii) there is exactly
one when `x` is irrational) -/
theorem U5_irrational_any (x : ℝ) (a : ℕ → ℤ) (ha : IsCF a) (hax : alpha a = x) (β : ℝ)
    (hβ : β ∉ lattice x) : ENNReal.ofReal (1 / √3) ≤ KL a β :=
  KL_ge a ha β (by rw [hax]; exact hβ)

/-- R8-U5, equivalent form: `c*(x) ≥ 1/√3` for every irrational `x` -/
theorem cstarReal_ge (x : ℝ) (hx : Irrational x) : ENNReal.ofReal (1 / √3) ≤ cstarReal x :=
  cstar_ge _ (cfDigits_isCF hx)

/-- R8-U5, equivalent form: `κ_* ≥ 1/√3` -/
theorem kappaStar_ge : ENNReal.ofReal (1 / √3) ≤ kappaStar :=
  le_iInf₂ (fun x hx => cstarReal_ge x hx)

/-! ## Part 3. R8-U4 and the combined result -/

/-- the regular continued fraction algorithm on `√3` returns `[1; 1, 2, 1, 2, …]` -/
theorem cfDigits_sqrt3 : cfDigits √3 = a3 := (eq_cfDigits a3_isCF alpha_a3).symm

/-- **R8-U4(a)**: `β₀ = (3 - √3)/6 ∉ ℤ√3 + ℤ` and `𝒦_{√3}(β₀) = 1/√3` -/
theorem U4a : (3 - √3) / 6 ∉ lattice √3 ∧
    KL (cfDigits √3) ((3 - √3) / 6) = ENNReal.ofReal (1 / √3) :=
  ⟨beta0_notMem, by rw [cfDigits_sqrt3]; exact KL_beta0⟩

/-- R8-U4(a), last sentence: `κ_* ≤ c*(√3) ≤ 1/√3` (proved without the lower bound) -/
theorem U4a_upper : kappaStar ≤ cstarReal √3 ∧ cstarReal √3 ≤ ENNReal.ofReal (1 / √3) := by
  refine ⟨iInf₂_le (√3) irrational_sqrt3, ?_⟩
  rw [cstarReal_eq a3_isCF alpha_a3, ← KL_beta0]
  refine iInf₂_le beta0 ?_
  rw [alpha_a3]; exact beta0_notMem

/-- **R8-U4(b)**: `c*(√3) = 1/√3` -/
theorem cstarReal_sqrt3 : cstarReal √3 = ENNReal.ofReal (1 / √3) :=
  le_antisymm U4a_upper.2 (cstarReal_ge _ irrational_sqrt3)

/-- R8-U4(b), attainment: the infimum defining `c*(√3)` is attained at `β₀ = (3 - √3)/6` -/
theorem cstarReal_sqrt3_attained : (3 - √3) / 6 ∉ lattice √3 ∧
    KL (cfDigits √3) ((3 - √3) / 6) = cstarReal √3 :=
  ⟨U4a.1, U4a.2.trans cstarReal_sqrt3.symm⟩

/-- **Combined result**: `κ_* = 1/√3` -/
theorem kappaStar_eq : kappaStar = ENNReal.ofReal (1 / √3) :=
  le_antisymm (U4a_upper.1.trans U4a_upper.2) kappaStar_ge

/-- `κ_*` is attained, at `x = √3` -/
theorem kappaStar_attained_sqrt3 : Irrational √3 ∧ cstarReal √3 = kappaStar :=
  ⟨irrational_sqrt3, cstarReal_sqrt3.trans kappaStar_eq.symm⟩

/-- `1/√3` is the **least** value of `c*(x)` over irrational `x` -/
theorem kappaStar_attained : IsLeast {c | ∃ x : ℝ, Irrational x ∧ c = cstarReal x}
    (ENNReal.ofReal (1 / √3)) :=
  ⟨⟨√3, irrational_sqrt3, cstarReal_sqrt3.symm⟩, by
    rintro c ⟨x, hx, rfl⟩; exact cstarReal_ge x hx⟩

/-- `1/√3` is the **least** value of `𝒦_x(β)` over irrational `x` and `β ∉ ℤx + ℤ` -/
theorem KL_isLeast : IsLeast {c | ∃ x β : ℝ, Irrational x ∧ β ∉ lattice x ∧
    c = KL (cfDigits x) β} (ENNReal.ofReal (1 / √3)) :=
  ⟨⟨√3, (3 - √3) / 6, irrational_sqrt3, U4a.1, U4a.2.symm⟩, by
    rintro c ⟨x, β, hx, hβ, rfl⟩; exact U5_irrational x hx β hβ⟩

/-- non-vacuity: a concrete irrational number and a concrete `β` satisfying the hypotheses of
`U5_irrational` -/
theorem sanity_U5 : Irrational √3 ∧ (3 - √3) / 6 ∉ lattice √3 ∧
    ENNReal.ofReal (1 / √3) ≤ KL (cfDigits √3) ((3 - √3) / 6) :=
  ⟨irrational_sqrt3, U4a.1, U5_irrational _ irrational_sqrt3 _ U4a.1⟩

/-- the constant is a positive finite number (so the statements are not about `0` or `∞`) -/
theorem sanity_constant : (0 : ℝ) < 1 / √3 ∧ (1 / √3) ^ 2 = 1 / 3 ∧
    ENNReal.ofReal (1 / √3) ≠ 0 ∧ ENNReal.ofReal (1 / √3) ≠ ⊤ := by
  have h : (0 : ℝ) < 1 / √3 := by positivity
  refine ⟨h, by rw [div_pow, sqrt3_sq, one_pow], ?_, ENNReal.ofReal_ne_top⟩
  exact (ENNReal.ofReal_pos.2 h).ne'

end R8

#print axioms R8.cfDigits_spec
#print axioms R8.cfSeq_alpha
#print axioms R8.eq_cfDigits
#print axioms R8.cfDigits_isCF
#print axioms R8.alpha_cfDigits
#print axioms R8.irrational_alpha
#print axioms R8.cfEquiv
#print axioms R8.cstarReal_eq
#print axioms R8.cstarReal_unfold
#print axioms R8.kappaStar_eq_sequences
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
#print axioms R8.sanity_U5
#print axioms R8.sanity_constant
