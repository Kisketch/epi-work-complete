import EpiFormal.R8U5Local
import EpiFormal.R6S2Localize

/-!
# R8-U5, sequence form: `𝒦_α(β) ≥ 1/√3` for every `α = [a_0; a_1, …]` and every `β ∉ ℤα + ℤ`

`proofs/R8-U5.md`, steps 1–3 and 8. The objects `IsCF`, `q`, `p`, `alpha`, `eps`, `theta`,
`dist0`, `lattice`, `KL`, `cstar` are those of `EpiFormal.R6S2Kl` (reused, not redefined).

* step 1: `sys_of_isCF` (the relations of `R8.Sys` for `q_n`, `|q_n α - p_n|`);
* step 2: `mem_lattice_of_defects` (if the defects of some choice of integers `ρ_n` with
  `|q_n β - ρ_n| ≤ 1/2` vanish from some index on, then `β ∈ ℤα + ℤ`). This is the second half
  (0.3–0.4) of the proof of `R6S2.lemma0`, proved here separately because `lemma0` itself has the
  hypothesis `‖q_nβ‖ < θ_n/4`, which is not available here;
* step 3: `mem_lattice_of_le` (reduction to `R8.Sol`), `KL_ge` (the `limsup` in `ℝ≥0∞`).

The only hypothesis on the sequence is `IsCF`. No proof-escape tactics, no project axioms.
-/

open Filter Topology

namespace R8

open R6S2

variable {a : ℕ → ℤ}

/-- (1): `e_n = a_{n+2} e_{n+1} + e_{n+2}` -/
theorem abs_eps_rec (ha : IsCF a) (n : ℕ) :
    |eps a n| = a (n+2) * |eps a (n+1)| + |eps a (n+2)| := by
  have hq : (q a (n+2) : ℝ) = a (n+2) * q a (n+1) + q a n := by exact_mod_cast q_succ a (n+1)
  have hp : (p a (n+2) : ℝ) = a (n+2) * p a (n+1) + p a n := by exact_mod_cast p_succ a (n+1)
  have e : eps a (n+2) = a (n+2) * eps a (n+1) + eps a n := by
    simp only [eps]; rw [hq, hp]; ring
  rw [eps_sign ha (n+2), eps_sign ha (n+1), eps_sign ha n, pow_succ, pow_succ] at e
  have hs := neg_one_pow_sq n
  linear_combination (-(-1 : ℝ) ^ n) * e
    + (a (n+2) * |eps a (n+1)| + |eps a (n+2)| - |eps a n|) * hs

/-- (2): `q_n e_{n+1} + q_{n+1} e_n = 1` -/
theorem q_mul_abs_eps (ha : IsCF a) (n : ℕ) :
    (q a n : ℝ) * |eps a (n+1)| + q a (n+1) * |eps a n| = 1 := by
  have hd : (p a (n+1) : ℝ) * q a n - p a n * q a (n+1) = (-1) ^ n := by
    exact_mod_cast det a n
  have e : (q a (n+1) : ℝ) * eps a n - q a n * eps a (n+1) = (-1) ^ n := by
    simp only [eps]; linear_combination hd
  rw [eps_sign ha (n+1), eps_sign ha n, pow_succ] at e
  have hs := neg_one_pow_sq n
  linear_combination (-1 : ℝ) ^ n * e
    + (1 - (q a n : ℝ) * |eps a (n+1)| - q a (n+1) * |eps a n|) * hs

/-- step 1: the relations used by the local argument, for **every** regular continued fraction -/
theorem sys_of_isCF (ha : IsCF a) : Sys a (fun n => (q a n : ℝ)) (fun n => |eps a n|) where
  letter := ha
  Qpos := qR_pos ha
  Epos n := by
    show 0 < |eps a n|
    rw [abs_eps_eq ha n]; exact one_div_pos.2 (den_pos ha n)
  Qmono n := by exact_mod_cast q_mono_succ ha n
  Qrec n := by exact_mod_cast q_succ a (n+1)
  Erec := abs_eps_rec ha
  unit := q_mul_abs_eps ha

/-- **Step 2**: let `ρ_n` be integers with `|q_n β - ρ_n| ≤ 1/2` for all `n ≥ n₀`, satisfying
the recurrence of `q_n` from `n₀` on. Then `β ∈ ℤα + ℤ`. -/
theorem mem_lattice_of_defects (ha : IsCF a) (β : ℝ) (ρ : ℕ → ℤ) (n0 : ℕ)
    (hρ : ∀ n, n0 ≤ n → |(q a n : ℝ) * β - ρ n| ≤ 1 / 2)
    (hrec : ∀ n, n0 ≤ n → ρ (n+2) = a (n+2) * ρ (n+1) + ρ n) : β ∈ lattice (alpha a) := by
  obtain ⟨s, hsdef⟩ : ∃ s : ℤ, s = (-1) ^ n0 := ⟨_, rfl⟩
  have hdet : p a (n0+1) * q a n0 - p a n0 * q a (n0+1) = s := by rw [hsdef]; exact det a n0
  have hs : s * s = 1 := by rw [hsdef, ← mul_pow]; simp
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = s * (ρ (n0+1) * q a n0 - ρ n0 * q a (n0+1)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = s * (ρ n0 * p a (n0+1) - ρ (n0+1) * p a n0) := ⟨_, rfl⟩
  have hb : ∀ j, ρ (n0+j) = u * p a (n0+j) + v * q a (n0+j) ∧
      ρ (n0+j+1) = u * p a (n0+j+1) + v * q a (n0+j+1) := by
    intro j
    induction j with
    | zero =>
      simp only [add_zero]
      constructor
      · rw [hu, hv]; linear_combination (-s * ρ n0) * hdet + (-ρ n0) * hs
      · rw [hu, hv]; linear_combination (-s * ρ (n0+1)) * hdet + (-ρ (n0+1)) * hs
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hr := hrec (n0+j) (by omega)
      have hp : p a (n0+j+2) = a (n0+j+2) * p a (n0+j+1) + p a (n0+j) := p_succ a (n0+j+1)
      have hq : q a (n0+j+2) = a (n0+j+2) * q a (n0+j+1) + q a (n0+j) := q_succ a (n0+j+1)
      rw [show n0 + (j + 1) + 1 = n0 + j + 2 by ring, hr, hp, hq, ih.1, ih.2]
      ring
  by_contra hcon
  have hne : β - u * alpha a - v ≠ 0 := fun h0 => hcon ⟨u, v, by linarith⟩
  have hc : 0 < |β - u * alpha a - v| := abs_pos.2 hne
  have hev := (q_tendsto ha).eventually_gt_atTop ((1 / 2 + |(u : ℝ)|) / |β - u * alpha a - v|)
  obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_ge_atTop n0)).exists
  obtain ⟨j, rfl⟩ : ∃ j, n = n0 + j := ⟨n - n0, by omega⟩
  have hyn := hρ (n0+j) hn2
  have hqpos := qR_pos ha (n0+j)
  have heps1 : |eps a (n0+j)| ≤ 1 := by
    have h1 := abs_eps_lt ha (n0+j)
    have h2 : (1 : ℝ) ≤ q a (n0+j+1) := by exact_mod_cast q_pos ha (n0+j+1)
    have h3 : 1 / (q a (n0+j+1) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h2
    linarith
  have key : (q a (n0+j) : ℝ) * (β - u * alpha a - v) =
      ((q a (n0+j) : ℝ) * β - ρ (n0+j)) - u * eps a (n0+j) := by
    rw [(hb j).1]; simp only [eps]; push_cast; ring
  have hbd : (q a (n0+j) : ℝ) * |β - u * alpha a - v| ≤ 1 / 2 + |(u : ℝ)| := by
    rw [← abs_of_pos hqpos, ← abs_mul, key]
    refine (abs_sub _ _).trans (add_le_add hyn ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) heps1
  rw [div_lt_iff₀ hc] at hn1
  linarith

/-- Steps 2–7 combined: if `‖q_nβ‖ ≤ τ θ_n` for all `n ≥ N`, where `0 < τ` and `3τ² < 1`, then
`β ∈ ℤα + ℤ`. -/
theorem mem_lattice_of_le (ha : IsCF a) (β τ : ℝ) (h0 : 0 < τ) (hτ : 3 * τ ^ 2 < 1) (N : ℕ)
    (h : ∀ n, N ≤ n → dist0 ((q a n : ℝ) * β) ≤ τ * theta a n) : β ∈ lattice (alpha a) := by
  let ρ : ℕ → ℤ := fun n => round ((q a n : ℝ) * β)
  let y : ℕ → ℝ := fun n => (q a n : ℝ) * β - ρ n
  let m : ℕ → ℤ := fun k => -ρ (k+2) + a (k+2) * ρ (k+1) + ρ k
  have s : Sol a (fun n => (q a n : ℝ)) (fun n => |eps a n|) y m τ N :=
    { sys := sys_of_isCF ha
      hm := fun k => by
        have e : (q a (k+2) : ℝ) = a (k+2) * q a (k+1) + q a k := by
          exact_mod_cast q_succ a (k+1)
        simp only [y, m]
        rw [e]; push_cast; ring
      h0 := h0
      hτ := hτ
      H := h }
  obtain ⟨M, hM⟩ := s.defects_finite
  refine mem_lattice_of_defects ha β ρ M (fun n _ => abs_sub_round _) (fun n hn => ?_)
  have := hM n hn
  simp only [m] at this
  linarith

/-- **R8-U5, sequence form.** For every regular continued fraction `a` and every real `β`
outside `ℤα + ℤ` (`α = alpha a`), `𝒦_α(β) = limsup_n ‖q_nβ‖/θ_n ≥ 1/√3`. -/
theorem KL_ge (a : ℕ → ℤ) (ha : IsCF a) (β : ℝ) (hβ : β ∉ lattice (alpha a)) :
    ENNReal.ofReal (1 / √3) ≤ KL a β := by
  by_contra hcon
  obtain ⟨T, hT1, hT2⟩ := exists_between (not_le.1 hcon)
  have hTtop : T ≠ ⊤ := ne_top_of_lt hT2
  have hT0 : T ≠ 0 := (lt_of_le_of_lt bot_le hT1).ne'
  have hτ0 : 0 < T.toReal := ENNReal.toReal_pos hT0 hTtop
  have h3 : (0 : ℝ) < √3 := by positivity
  have hτ1 : T.toReal < 1 / √3 := (ENNReal.lt_ofReal_iff_toReal_lt hTtop).1 hT2
  have hτ2 : 3 * T.toReal ^ 2 < 1 := by
    rw [lt_div_iff₀ h3] at hτ1
    have hsq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    have h1 : 0 < T.toReal * √3 := mul_pos hτ0 h3
    calc 3 * T.toReal ^ 2 = (T.toReal * √3) ^ 2 := by rw [mul_pow, hsq]; ring
      _ < 1 := by nlinarith
  have hev := eventually_lt_of_limsup_lt hT1 (by isBoundedDefault)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine hβ (mem_lattice_of_le ha β T.toReal hτ0 hτ2 N (fun n hn => ?_))
  have h := (ENNReal.ofReal_lt_iff_lt_toReal
    (div_nonneg (dist0_nonneg _) (theta_pos ha n).le) hTtop).1 (hN n hn)
  rw [div_lt_iff₀ (theta_pos ha n)] at h
  exact h.le

/-- R8-U5 for `c*`: `c*(α) ≥ 1/√3` -/
theorem cstar_ge (a : ℕ → ℤ) (ha : IsCF a) : ENNReal.ofReal (1 / √3) ≤ cstar a :=
  le_iInf₂ (fun β hβ => KL_ge a ha β hβ)

end R8

#print axioms R8.abs_eps_rec
#print axioms R8.q_mul_abs_eps
#print axioms R8.sys_of_isCF
#print axioms R8.mem_lattice_of_defects
#print axioms R8.mem_lattice_of_le
#print axioms R8.KL_ge
#print axioms R8.cstar_ge
