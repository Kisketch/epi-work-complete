import EpiFormal.R6S7Mstar

/-!
# R8-U5, local core (`proofs/R8-U5.md`, steps 4–7)

Everything here is about real sequences satisfying the continued-fraction relations (`Sys`); no
limit is taken, and no hypothesis is made on the size or on the periodicity of the letters.

Indexing: the manuscript's index `n ≥ 1` is `k + 1` here (`k : ℕ`), so the defect `m_n` is `m k`
and its letter `a_{n+1}` is `A (k+2)`.

* step 5 (letter 1): `alg_letter_one`, `Sys.letter_one`;
* step 6 (letter 2, the case without slack): 6.1 `alg_letter_two_sides`, the identity (5)
  `alg_identity5`, 6.4 `alg_letter_two`; assembled in `Sys.letter_two`;
* step 7 (three consecutive defects, letters `≥ 3`): 7.1 `Sys.rebuild_left`,
  `Sys.rebuild_right`, `Sys.jump_P`, `Sys.jump_R`; 7.3 `Sys.ratio_E`, `Sys.ratio_Q`;
  7.4–7.6 `alg_three`; assembled in `Sys.three_defects`;
* conclusion: `Sys.defects_finite`.

No proof-escape tactics, no project axioms.
-/

namespace R8

/-! ## Part 1. Pure algebra -/

/-- consequences of `3τ² < 1` used in the proof (manuscript, step 3) -/
theorem tau_facts {τ : ℝ} (h0 : 0 < τ) (h : 3 * τ ^ 2 < 1) :
    3 * τ < 2 ∧ 5 * τ < 3 ∧ 12 * τ < 7 := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- step 5: for the letter `1`, `S ≤ 5/3` -/
theorem alg_letter_one {x v t : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (ht : t * (1 + x + v) = 1) : (1 + (x + v) + 2 * x * v) * t ≤ 5 / 3 := by
  have hD : 0 < 1 + x + v := by linarith
  have e : t = 1 / (1 + x + v) := by field_simp; linarith
  rw [e, mul_one_div, div_le_div_iff₀ hD (by norm_num)]
  nlinarith [mul_nonneg hx0.le (sub_nonneg.2 hv1), mul_nonneg hv0.le (sub_nonneg.2 hx1)]

/-- step 6.1: for the letter `2`, `τ S ≥ 1` forces `x > 1/2` and `v > 1/2` -/
theorem alg_letter_two_sides {x v t τ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hv0 : 0 < v)
    (hv1 : v ≤ 1) (ht : t * (2 + x + v) = 1) (h0 : 0 < τ) (hτ : 3 * τ ^ 2 < 1)
    (hS : 1 ≤ τ * ((2 + 2 * (x + v) + 2 * x * v) * t)) : 1 / 2 < x ∧ 1 / 2 < v := by
  have hD : 0 < 2 + x + v := by linarith
  have e : t = 1 / (2 + x + v) := by field_simp; linarith
  have h12 := (tau_facts h0 hτ).2.2
  have key : ¬ (14 * (x * v) + 2 * x + 2 * v ≤ 10) := by
    intro hle
    have hSle : (2 + 2 * (x + v) + 2 * x * v) * t ≤ 12 / 7 := by
      rw [e, mul_one_div, div_le_div_iff₀ hD (by norm_num)]
      nlinarith
    have := mul_le_mul_of_nonneg_left hSle h0.le
    linarith
  constructor
  · by_contra hx
    have hx' := not_lt.1 hx
    apply key
    nlinarith [mul_nonneg hv0.le (sub_nonneg.2 hx'), mul_nonneg hx0.le (sub_nonneg.2 hv1)]
  · by_contra hv
    have hv' := not_lt.1 hv
    apply key
    nlinarith [mul_nonneg hx0.le (sub_nonneg.2 hv'), mul_nonneg hv0.le (sub_nonneg.2 hx1)]

/-- identity (5): `S + S' = 12/(2+s)`, written as `12 t` with `t = θ_n = 1/(2+s)` -/
theorem alg_identity5 (x v t : ℝ) :
    (2 + 2 * (x + v) + 2 * x * v) * t + (10 - 2 * (x + v) - 2 * x * v) * t = 12 * t := by ring

/-- step 6.4, **the case without slack**: `τ S ≥ 1` and `τ S' ≥ 1` contradict `3τ² < 1`.
The proof is the one of the manuscript: `2 + s ≤ 6τ` and `S ≤ (2+s)/2` give `1 ≤ 3τ²`. -/
theorem alg_letter_two {x v t τ : ℝ} (hx0 : 0 < x) (hv0 : 0 < v)
    (ht : t * (2 + x + v) = 1) (h0 : 0 < τ) (hτ : 3 * τ ^ 2 < 1)
    (hS : 1 ≤ τ * ((2 + 2 * (x + v) + 2 * x * v) * t))
    (hS' : 1 ≤ τ * ((10 - 2 * (x + v) - 2 * x * v) * t)) : False := by
  have hD : 0 < 2 + x + v := by linarith
  have ht0 : 0 < t := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hD.le
    linarith
  have h1 : 2 ≤ 12 * (τ * t) := by
    have := alg_identity5 x v t
    nlinarith
  have h2 : 2 + x + v ≤ 6 * τ := by
    have h := mul_le_mul_of_nonneg_right h1 hD.le
    have e : 12 * (τ * t) * (2 + x + v) = 12 * τ := by linear_combination 12 * τ * ht
    rw [e] at h
    linarith
  have h3 : (2 + 2 * (x + v) + 2 * x * v) * t ≤ (2 + x + v) / 2 := by
    have hp : 2 + 2 * (x + v) + 2 * x * v ≤ (2 + x + v) ^ 2 / 2 := by
      nlinarith [sq_nonneg (x - v)]
    have h := mul_le_mul_of_nonneg_right hp ht0.le
    have e : (2 + x + v) ^ 2 / 2 * t = (2 + x + v) / 2 := by
      linear_combination (2 + x + v) / 2 * ht
    rw [e] at h
    exact h
  have h4 := mul_le_mul_of_nonneg_left h3 h0.le
  have h5 := mul_le_mul_of_nonneg_left h2 h0.le
  nlinarith

/-- one side of 7.5: `G ≤ τ/3`. `s` is the sign `(-1)^j`; either `j = 1` (`s = -1`, ratios
`≤ 1/3`) or `j ≥ 2` (any sign, ratios `≤ 1/4`). -/
theorem alg_side {G H z zn ρ σ s τ : ℝ} (hρ0 : 0 < ρ) (hσ0 : 0 < σ)
    (hs : s = 1 ∨ s = -1)
    (hc : (s = -1 ∧ ρ ≤ 1 / 3 ∧ σ ≤ 1 / 3) ∨ (ρ ≤ 1 / 4 ∧ σ ≤ 1 / 4)) (h0 : 0 < τ)
    (hz : |z| ≤ τ) (hzn : |zn| ≤ τ) (hn : zn = G + H - 1) (hH : H < 1)
    (hG : G = ρ * (z + s * (1 - H) * σ)) : G ≤ τ / 3 := by
  have hz2 := (abs_le.1 hz).2
  have hzn1 := (abs_le.1 hzn).1
  have hH' : 0 < 1 - H := by linarith
  have hpos : 0 < (1 - H) * σ := mul_pos hH' hσ0
  rcases hc with ⟨rfl, hρ, -⟩ | ⟨hρ, hσ⟩
  · have h1 : z + -1 * (1 - H) * σ ≤ τ := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hρ0.le
    have h3 := mul_le_mul_of_nonneg_right hρ h0.le
    linarith
  · have h1 : z + s * (1 - H) * σ ≤ τ + (1 - H) * σ := by
      rcases hs with rfl | rfl <;> linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hρ0.le
    have h3 : (1 - H) * σ ≤ (1 - H) * (1 / 4) := mul_le_mul_of_nonneg_left hσ hH'.le
    have h4 := mul_le_mul_of_nonneg_right hρ (by linarith : 0 ≤ τ + (1 - H) * σ)
    linarith

/-- bound used in 7.4 -/
theorem alg_abs {G H z ρ σ s τ : ℝ} (hρ0 : 0 < ρ) (hσ0 : 0 < σ) (hs : s = 1 ∨ s = -1)
    (hρ : ρ ≤ 1 / 3) (hσ : σ ≤ 1 / 3) (hz : |z| ≤ τ)
    (hG : G = ρ * (z + s * (1 - H) * σ)) : |G| ≤ 1 / 3 * (τ + (1 + |H|) / 3) := by
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have h1 : |1 - H| ≤ 1 + |H| := by
    have := abs_sub (1 : ℝ) H; rwa [abs_one] at this
  have h2 : |z + s * (1 - H) * σ| ≤ τ + (1 + |H|) / 3 := by
    refine (abs_add_le _ _).trans (add_le_add hz ?_)
    rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos hσ0]
    have := mul_le_mul h1 hσ hσ0.le (by positivity)
    linarith
  rw [hG, abs_mul, abs_of_pos hρ0]
  exact mul_le_mul hρ h2 (abs_nonneg _) (by norm_num)

/-- 7.4–7.6: the three identities (11)–(13) with the bounds of 7.3 are contradictory -/
theorem alg_three {G H zl zn zr ρ σ s ρ' σ' s' τ : ℝ}
    (hρ0 : 0 < ρ) (hσ0 : 0 < σ) (hρ0' : 0 < ρ') (hσ0' : 0 < σ')
    (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hc : (s = -1 ∧ ρ ≤ 1 / 3 ∧ σ ≤ 1 / 3) ∨ (ρ ≤ 1 / 4 ∧ σ ≤ 1 / 4))
    (hc' : (s' = -1 ∧ ρ' ≤ 1 / 3 ∧ σ' ≤ 1 / 3) ∨ (ρ' ≤ 1 / 4 ∧ σ' ≤ 1 / 4))
    (h0 : 0 < τ) (hτ : 3 * τ ^ 2 < 1) (hzl : |zl| ≤ τ) (hzn : |zn| ≤ τ) (hzr : |zr| ≤ τ)
    (hn : zn = G + H - 1) (hG : G = ρ * (zr + s * (1 - H) * σ))
    (hH : H = ρ' * (s' * zl + s' * (1 - G) * σ')) : False := by
  obtain ⟨h3, h5, -⟩ := tau_facts h0 hτ
  have b : ρ ≤ 1 / 3 ∧ σ ≤ 1 / 3 := by
    rcases hc with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact ⟨by linarith, by linarith⟩
  have b' : ρ' ≤ 1 / 3 ∧ σ' ≤ 1 / 3 := by
    rcases hc' with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact ⟨by linarith, by linarith⟩
  have hzl' : |s' * zl| ≤ τ := by
    rcases hs' with rfl | rfl
    · simpa using hzl
    · simpa using hzl
  have aG := alg_abs hρ0 hσ0 hs b.1 b.2 hzr hG
  have aH := alg_abs hρ0' hσ0' hs' b'.1 b'.2 hzl' hH
  have hG1 : G < 1 := by linarith [le_abs_self G]
  have hH1 : H < 1 := by linarith [le_abs_self H]
  have gG := alg_side hρ0 hσ0 hs hc h0 hzr hzn hn hH1 hG
  have gH := alg_side hρ0' hσ0' hs' hc' h0 hzl' hzn (by rw [hn]; ring) hG1 hH
  linarith [(abs_le.1 hzn).1]

/-! ## Part 2. Sequences -/

/-- The continued-fraction facts used by the local argument: `A` are the partial quotients,
`Q n = q_n` and `E n = e_n = |q_n α - p_n|`. (`Erec` is (1) and `unit` is (2).) The instance for
an arbitrary continued fraction is `R8.sys_of_isCF` in `R8U5Lower`. -/
structure Sys (A : ℕ → ℤ) (Q E : ℕ → ℝ) : Prop where
  letter : ∀ n, 1 ≤ n → 1 ≤ A n
  Qpos : ∀ n, 0 < Q n
  Epos : ∀ n, 0 < E n
  Qmono : ∀ n, Q n ≤ Q (n+1)
  Qrec : ∀ n, Q (n+2) = A (n+2) * Q (n+1) + Q n
  Erec : ∀ n, E n = A (n+2) * E (n+1) + E (n+2)
  unit : ∀ n, Q n * E (n+1) + Q (n+1) * E n = 1

namespace Sys

variable {A : ℕ → ℤ} {Q E : ℕ → ℝ}

theorem letter_ge (h : Sys A Q E) (n : ℕ) : (1 : ℝ) ≤ A (n+1) := by
  exact_mod_cast h.letter (n+1) (by omega)

theorem E_step (h : Sys A Q E) (n : ℕ) : E (n+1) + E (n+2) ≤ E n := by
  have h1 := h.Erec n
  have h2 := h.letter_ge (n+1)
  nlinarith [h.Epos (n+1)]

theorem E_anti (h : Sys A Q E) : Antitone E :=
  antitone_nat_of_succ_le (fun n => by linarith [h.E_step n, h.Epos (n+2)])

theorem Q_mono (h : Sys A Q E) : Monotone Q := monotone_nat_of_le_succ h.Qmono

theorem Q_step (h : Sys A Q E) (n : ℕ) : Q (n+1) + Q n ≤ Q (n+2) := by
  have h1 := h.Qrec n
  have h2 := h.letter_ge (n+1)
  nlinarith [h.Qpos (n+1)]

/-- local parameters (1.4) at the manuscript's index `k+1`: `x = e_{k+2}/e_{k+1}`,
`v = q_k/q_{k+1}` and `θ = q_{k+1} e_{k+1}`, with formula (3) in product form -/
theorem params (h : Sys A Q E) (k : ℕ) : ∃ x v : ℝ, 0 < x ∧ x ≤ 1 ∧ 0 < v ∧ v ≤ 1 ∧
    E (k+2) = x * E (k+1) ∧ Q k = v * Q (k+1) ∧
    (Q (k+1) * E (k+1)) * (A (k+2) + x + v) = 1 := by
  have hQ := h.Qpos (k+1)
  have hE := h.Epos (k+1)
  have e1 : E (k+2) = E (k+2) / E (k+1) * E (k+1) := (div_mul_cancel₀ _ hE.ne').symm
  have e2 : Q k = Q k / Q (k+1) * Q (k+1) := (div_mul_cancel₀ _ hQ.ne').symm
  refine ⟨E (k+2) / E (k+1), Q k / Q (k+1), div_pos (h.Epos _) hE,
    (div_le_one hE).2 (h.E_anti (by omega)), div_pos (h.Qpos _) hQ,
    (div_le_one hQ).2 (h.Qmono k), e1, e2, ?_⟩
  have hu := h.unit (k+1)
  have hq := h.Qrec k
  have e3 : Q (k+1) * E (k+1) * (A (k+2) + E (k+2) / E (k+1) + Q k / Q (k+1)) =
      Q (k+1) * E (k+1) * A (k+2) + Q (k+1) * (E (k+2) / E (k+1) * E (k+1))
        + E (k+1) * (Q k / Q (k+1) * Q (k+1)) := by ring
  rw [e3, ← e1, ← e2]
  rw [show k + 1 + 1 = k + 2 by ring, hq] at hu
  linear_combination hu

/-- (4) in terms of the local parameters: `S = (a + a(x+v) + 2xv) θ` -/
theorem S_eq (h : Sys A Q E) (k : ℕ) {x v : ℝ} (hx : E (k+2) = x * E (k+1))
    (hv : Q k = v * Q (k+1)) :
    Q k * E k + A (k+2) * (Q (k+1) * E (k+1)) + Q (k+2) * E (k+2) =
      (A (k+2) + A (k+2) * (x + v) + 2 * x * v) * (Q (k+1) * E (k+1)) := by
  rw [h.Erec k, h.Qrec k, hx, hv]; ring

end Sys

/-- The data of the argument from step 3 on: `m` is the sequence of integer defects of `y`
(`m k` is the manuscript's `m_{k+1}`), and (H) holds from `N` on. -/
structure Sol (A : ℕ → ℤ) (Q E y : ℕ → ℝ) (m : ℕ → ℤ) (τ : ℝ) (N : ℕ) : Prop where
  sys : Sys A Q E
  hm : ∀ k, (m k : ℝ) = y (k+2) - A (k+2) * y (k+1) - y k
  h0 : 0 < τ
  hτ : 3 * τ ^ 2 < 1
  H : ∀ n, N ≤ n → |y n| ≤ τ * (Q n * E n)

namespace Sol

variable {A : ℕ → ℤ} {Q E y : ℕ → ℝ} {m : ℕ → ℤ} {τ : ℝ} {N : ℕ}

/-- the sign change of step 7 -/
theorem neg (s : Sol A Q E y m τ N) :
    Sol A Q E (fun n => -y n) (fun n => -m n) τ N where
  sys := s.sys
  hm k := by push_cast; rw [s.hm k]; ring
  h0 := s.h0
  hτ := s.hτ
  H n hn := by rw [abs_neg]; exact s.H n hn

/-- (4): `|m_n| ≤ τ S_n` -/
theorem abs_m_le (s : Sol A Q E y m τ N) (k : ℕ) (hk : N ≤ k) :
    |(m k : ℝ)| ≤ τ * (Q k * E k + A (k+2) * (Q (k+1) * E (k+1)) + Q (k+2) * E (k+2)) := by
  have hA : (0 : ℝ) ≤ A (k+2) := le_trans zero_le_one (s.sys.letter_ge (k+1))
  have h1 := abs_le.1 (s.H k hk)
  have h2 := abs_le.1 (s.H (k+1) (by omega))
  have h3 := abs_le.1 (s.H (k+2) (by omega))
  have h4 := mul_le_mul_of_nonneg_left h2.1 hA
  have h5 := mul_le_mul_of_nonneg_left h2.2 hA
  rw [s.hm k, abs_le]
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

/-- step 4: every defect from `N` on is `0` or `±1` -/
theorem m_abs_le_one (s : Sol A Q E y m τ N) (k : ℕ) (hk : N ≤ k) : |m k| ≤ 1 := by
  obtain ⟨x, v, hx0, hx1, hv0, hv1, hx, hv, ht⟩ := s.sys.params k
  have h1 := s.abs_m_le k hk
  rw [s.sys.S_eq k hx hv] at h1
  have hA : (1 : ℝ) ≤ A (k+2) := s.sys.letter_ge (k+1)
  set t := Q (k+1) * E (k+1) with htdef
  have ht0 : 0 < t := mul_pos (s.sys.Qpos _) (s.sys.Epos _)
  have hS : (A (k+2) + A (k+2) * (x + v) + 2 * x * v) * t ≤ 3 := by
    have e : (A (k+2) + A (k+2) * (x + v) + 2 * x * v) * t =
        3 - ((A (k+2) * (1 - x) + A (k+2) * (1 - v) + (x + v + 2 * (x + v - x * v))) * t) := by
      linear_combination (3 : ℝ) * ht
    have h2 : 0 ≤ A (k+2) * (1 - x) + A (k+2) * (1 - v) + (x + v + 2 * (x + v - x * v)) := by
      have a1 := mul_nonneg (le_trans zero_le_one hA) (sub_nonneg.2 hx1)
      have a2 := mul_nonneg (le_trans zero_le_one hA) (sub_nonneg.2 hv1)
      have a3 := mul_nonneg hx0.le (sub_nonneg.2 hv1)
      linarith
    rw [e]; linarith [mul_nonneg h2 ht0.le]
  have h3 := mul_le_mul_of_nonneg_left hS s.h0.le
  have h4 := (tau_facts s.h0 s.hτ).1
  have h5 : |(m k : ℝ)| < 2 := by linarith
  have h6 : |m k| < 2 := by exact_mod_cast h5
  omega

/-- **Step 5**: an index with letter `1` is not a defect. -/
theorem letter_one (s : Sol A Q E y m τ N) (k : ℕ) (hk : N ≤ k) (hA : A (k+2) = 1) :
    m k = 0 := by
  obtain ⟨x, v, hx0, hx1, hv0, hv1, hx, hv, ht⟩ := s.sys.params k
  have h1 := s.abs_m_le k hk
  rw [s.sys.S_eq k hx hv] at h1
  rw [hA, Int.cast_one] at h1 ht
  rw [one_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (alg_letter_one hx0 hx1 hv0 hv1 ht) s.h0.le
  have h3 := (tau_facts s.h0 s.hτ).2.1
  have h4 : |(m k : ℝ)| < 1 := by linarith
  have h5 : |m k| < 1 := by exact_mod_cast h4
  exact Int.abs_lt_one_iff.1 h5

/-- **Step 6** (the case without slack): an index with letter `2` is not a defect. The index is
`j + 1`, i.e. the manuscript's `n = j + 2 ≥ N + 2`. -/
theorem letter_two (s : Sol A Q E y m τ N) (j : ℕ) (hj : N ≤ j) (hA : A (j+3) = 2) :
    m (j+1) = 0 := by
  by_contra hne
  have hAR : (A (j+1+2) : ℝ) = 2 := by
    rw [show j + 1 + 2 = j + 3 by ring, hA]; norm_num
  obtain ⟨x, v, hx0, hx1, hv0, hv1, hx, hv, ht⟩ := s.sys.params (j+1)
  have hm1 : (1 : ℝ) ≤ |(m (j+1) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hS := hm1.trans (s.abs_m_le (j+1) (by omega))
  rw [s.sys.S_eq (j+1) hx hv] at hS
  rw [hAR] at hS ht
  simp only [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring] at hx hv hS ht
  -- 6.1
  obtain ⟨hx2, hv2⟩ := alg_letter_two_sides hx0 hx1 hv0 hv1 ht s.h0 s.hτ hS
  have hE2 := s.sys.Epos (j+2)
  have hQ2 := s.sys.Qpos (j+2)
  -- 6.2: both neighbouring letters are 1
  have hAr : A (j+4) = 1 := by
    have h1 : (A (j+4) : ℝ) < 2 := by
      by_contra hn
      have hn' := not_lt.1 hn
      have e := s.sys.Erec (j+2)
      simp only [show j + 2 + 1 = j + 3 by ring, show j + 2 + 2 = j + 4 by ring] at e
      have h4 := s.sys.Epos (j+4)
      have h5 := mul_le_mul_of_nonneg_right hn' (s.sys.Epos (j+3)).le
      have h6 : 1 / 2 * E (j+2) < E (j+3) := by
        rw [hx]; exact mul_lt_mul_of_pos_right hx2 hE2
      linarith
    have h2 : A (j+4) < 2 := by exact_mod_cast h1
    have h3 := s.sys.letter (j+4) (by omega)
    omega
  have hAl : A (j+2) = 1 := by
    have h1 : (A (j+2) : ℝ) < 2 := by
      by_contra hn
      have hn' := not_lt.1 hn
      have e := s.sys.Qrec j
      have h4 := s.sys.Qpos j
      have h5 := mul_le_mul_of_nonneg_right hn' (s.sys.Qpos (j+1)).le
      have h6 : 1 / 2 * Q (j+2) < Q (j+1) := by
        rw [hv]; exact mul_lt_mul_of_pos_right hv2 hQ2
      linarith
    have h2 : A (j+2) < 2 := by exact_mod_cast h1
    have h3 := s.sys.letter (j+2) (by omega)
    omega
  have hmr : m (j+2) = 0 := s.letter_one (j+2) (by omega) hAr
  have hml : m j = 0 := s.letter_one j hj hAl
  -- 6.3: the second constraint
  have er := s.hm (j+2)
  have el := s.hm j
  have en := s.hm (j+1)
  simp only [show j + 2 + 1 = j + 3 by ring, show j + 2 + 2 = j + 4 by ring,
    show j + 1 + 1 = j + 2 by ring] at er el en
  rw [hmr, hAr] at er
  rw [hml, hAl] at el
  rw [hA] at en
  push_cast at er el en
  have hm2 : (m (j+1) : ℝ) = y (j+4) + y j - 4 * y (j+2) := by linarith
  have hb : |(m (j+1) : ℝ)| ≤
      τ * (Q (j+4) * E (j+4) + Q j * E j + 4 * (Q (j+2) * E (j+2))) := by
    have b0 := abs_le.1 (s.H j hj)
    have b2 := abs_le.1 (s.H (j+2) (by omega))
    have b4 := abs_le.1 (s.H (j+4) (by omega))
    rw [hm2, abs_le]
    constructor <;> linarith [b0.1, b0.2, b2.1, b2.2, b4.1, b4.2]
  have q3 := s.sys.Qrec (j+1)
  have q4 := s.sys.Qrec (j+2)
  have q2 := s.sys.Qrec j
  have e0 := s.sys.Erec j
  have e1 := s.sys.Erec (j+1)
  have e2 := s.sys.Erec (j+2)
  simp only [show j + 2 + 1 = j + 3 by ring, show j + 2 + 2 = j + 4 by ring,
    show j + 1 + 1 = j + 2 by ring, hA, hAr, hAl] at q2 q3 q4 e0 e1 e2
  push_cast at q2 q3 q4 e0 e1 e2
  have Q4 : Q (j+4) = (3 + v) * Q (j+2) := by rw [q4, q3, hv]; ring
  have Q0 : Q j = (1 - v) * Q (j+2) := by linear_combination -q2 - hv
  have E4 : E (j+4) = (1 - x) * E (j+2) := by linear_combination -e2 - hx
  have E0 : E j = (3 + x) * E (j+2) := by rw [e0, e1, hx]; ring
  have hS'eq : Q (j+4) * E (j+4) + Q j * E j + 4 * (Q (j+2) * E (j+2)) =
      (10 - 2 * (x + v) - 2 * x * v) * (Q (j+2) * E (j+2)) := by
    rw [Q4, Q0, E4, E0]; ring
  rw [hS'eq] at hb
  -- 6.4
  exact alg_letter_two hx0 hv0 ht s.h0 s.hτ hS (hm1.trans hb)

/-- summary of steps 5 and 6: every defect `k ≥ N + 1` (the manuscript's `n ≥ N + 2`) has a
letter `≥ 3` -/
theorem letter_ge_three (s : Sol A Q E y m τ N) (k : ℕ) (hk : N + 1 ≤ k) (hne : m k ≠ 0) :
    3 ≤ A (k+2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := s.sys.letter (j+1+2) (by omega)
  have h2 : A (j+1+2) ≠ 1 := fun h => hne (s.letter_one (j+1) (by omega) h)
  have h3 : A (j+1+2) ≠ 2 := fun h => hne (s.letter_two j (by omega) h)
  omega

end Sol

/-! ## Part 3. Step 7 -/

/-- `P_i = e_i y_{i+1} + e_{i+1} y_i` -/
def Pc (E y : ℕ → ℝ) (i : ℕ) : ℝ := E i * y (i+1) + E (i+1) * y i
/-- `Q_i = (-1)^i (q_{i+1} y_i - q_i y_{i+1})` of the manuscript (renamed, `Q n` is `q_n` here) -/
def Rc (Q y : ℕ → ℝ) (i : ℕ) : ℝ := (-1) ^ i * (Q (i+1) * y i - Q i * y (i+1))

theorem neg_one_pow_sq (i : ℕ) : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by
  rw [← mul_pow]; norm_num

namespace Sys

variable {A : ℕ → ℤ} {Q E : ℕ → ℝ}

/-- (7), `t = i` -/
theorem rebuild_left (h : Sys A Q E) (y : ℕ → ℝ) (i : ℕ) :
    y i = Pc E y i * Q i + Rc Q y i * ((-1) ^ i * E i) := by
  have hu := h.unit i
  have hs := neg_one_pow_sq i
  unfold Pc Rc
  linear_combination (-y i) * hu - (Q (i+1) * y i - Q i * y (i+1)) * E i * hs

/-- (7), `t = i + 1` -/
theorem rebuild_right (h : Sys A Q E) (y : ℕ → ℝ) (i : ℕ) :
    y (i+1) = Pc E y i * Q (i+1) + Rc Q y i * ((-1) ^ (i+1) * E (i+1)) := by
  have hu := h.unit i
  have hs := neg_one_pow_sq i
  unfold Pc Rc
  rw [pow_succ]
  linear_combination (-y (i+1)) * hu + (Q (i+1) * y i - Q i * y (i+1)) * E (i+1) * hs

/-- (8), first half: `P_{k+1} - P_k = m_{k+1} e_{k+1}` -/
theorem jump_P (h : Sys A Q E) {y : ℕ → ℝ} {μ : ℝ} (k : ℕ)
    (hm : μ = y (k+2) - A (k+2) * y (k+1) - y k) :
    Pc E y (k+1) = Pc E y k + μ * E (k+1) := by
  unfold Pc
  simp only [show k + 1 + 1 = k + 2 by ring]
  linear_combination (-E (k+1)) * hm - y (k+1) * h.Erec k

/-- (8), second half: `Q_{k+1} - Q_k = -(-1)^{k+1} m_{k+1} q_{k+1}` -/
theorem jump_R (h : Sys A Q E) {y : ℕ → ℝ} {μ : ℝ} (k : ℕ)
    (hm : μ = y (k+2) - A (k+2) * y (k+1) - y k) :
    Rc Q y (k+1) = Rc Q y k - (-1) ^ (k+1) * μ * Q (k+1) := by
  unfold Rc
  simp only [show k + 1 + 1 = k + 2 by ring]
  rw [pow_succ]
  linear_combination (-(-1) ^ k * Q (k+1)) * hm - (-1) ^ k * y (k+1) * h.Qrec k

/-- 7.3 for the `e`-ratio: from a later index `i+d+1` with letter `≥ 3` after it.
`d = 0`: `3 e_{i+1} ≤ e_i`; `d ≥ 1`: `4 e_{i+d+1} ≤ e_i`. -/
theorem ratio_E (h : Sys A Q E) (i d : ℕ) (hA : 3 ≤ A (i+d+2)) :
    3 * E (i+d+1) ≤ E (i+d) ∧ (1 ≤ d → 4 * E (i+d+1) ≤ E i) := by
  have hAR : (3 : ℝ) ≤ A (i+d+2) := by exact_mod_cast hA
  have h3 : 3 * E (i+d+1) ≤ E (i+d) := by
    have e := h.Erec (i+d)
    have h1 := mul_le_mul_of_nonneg_right hAR (h.Epos (i+d+1)).le
    linarith [h.Epos (i+d+2)]
  refine ⟨h3, fun hd => ?_⟩
  have h1 := h.E_step i
  have h2 : E (i+d) ≤ E (i+1) := h.E_anti (by omega)
  have h4 : E (i+d+1) ≤ E (i+2) := h.E_anti (by omega)
  linarith

/-- 7.3 for the `q`-ratio: the letter after index `i+1` is `≥ 3`.
`d = 0`: `3 q_{i+1} ≤ q_{i+2}`; `d ≥ 1`: `4 q_{i+1} ≤ q_{i+d+2}`. -/
theorem ratio_Q (h : Sys A Q E) (i d : ℕ) (hA : 3 ≤ A (i+2)) :
    3 * Q (i+1) ≤ Q (i+2) ∧ (1 ≤ d → 4 * Q (i+1) ≤ Q (i+d+2)) := by
  have hAR : (3 : ℝ) ≤ A (i+2) := by exact_mod_cast hA
  have h3 : 3 * Q (i+1) ≤ Q (i+2) := by
    have e := h.Qrec i
    have h1 := mul_le_mul_of_nonneg_right hAR (h.Qpos (i+1)).le
    linarith [h.Qpos i]
  refine ⟨h3, fun hd => ?_⟩
  have h1 := h.Q_step (i+1)
  have h2 : Q (i+1+2) ≤ Q (i+d+2) := h.Q_mono (by omega)
  simp only [show i + 1 + 1 = i + 2 by ring] at h1
  linarith

end Sys

namespace Sol

variable {A : ℕ → ℤ} {Q E y : ℕ → ℝ} {m : ℕ → ℤ} {τ : ℝ} {N : ℕ}

/-- (9): between two consecutive defects the coefficients are constant -/
theorem coeff_const (s : Sol A Q E y m τ N) (i : ℕ) : ∀ d,
    (∀ k, i < k → k ≤ i + d → m k = 0) →
      Pc E y (i+1+d) = Pc E y (i+1) ∧ Rc Q y (i+1+d) = Rc Q y (i+1)
  | 0, _ => ⟨rfl, rfl⟩
  | (d+1), hz => by
    obtain ⟨h1, h2⟩ := coeff_const s i d (fun k hk hk' => hz k hk (by omega))
    have hm0 : m (i+1+d) = 0 := hz _ (by omega) (by omega)
    have hk := s.hm (i+1+d)
    have jP := s.sys.jump_P (i+1+d) hk
    have jR := s.sys.jump_R (i+1+d) hk
    rw [hm0] at jP jR
    push_cast at jP jR
    refine ⟨?_, ?_⟩
    · rw [show i + 1 + (d + 1) = i + 1 + d + 1 by ring, jP, h1]; ring
    · rw [show i + 1 + (d + 1) = i + 1 + d + 1 by ring, jR, h2]; ring

/-- **Step 7** with `m_n = 1`. The three defects are `l`, `n = l+d'+1`, `r = n+d+1`
(so `k = d'+1`, `j = d+1` in the manuscript); nothing is assumed on `m_l`, `m_r`. -/
theorem three_defects_one (s : Sol A Q E y m τ N) (l n r d d' : ℕ) (hl : N ≤ l)
    (hn : n = l + d' + 1) (hr : r = n + d + 1)
    (z1 : ∀ k, l < k → k < n → m k = 0) (z2 : ∀ k, n < k → k < r → m k = 0)
    (Al : 3 ≤ A (l+2)) (An : 3 ≤ A (n+2)) (Ar : 3 ≤ A (r+2)) (hmn : m n = 1) : False := by
  have S := s.sys
  -- positivity and (H) at the three defects
  have El := S.Epos (l+1); have En := S.Epos (n+1); have Er := S.Epos (r+1)
  have Ql := S.Qpos (l+1); have Qn := S.Qpos (n+1); have Qr := S.Qpos (r+1)
  have bound : ∀ i, N ≤ i → |y i / (Q i * E i)| ≤ τ := by
    intro i hi
    have hp : 0 < Q i * E i := mul_pos (S.Qpos i) (S.Epos i)
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact s.H i hi
  -- (8) at `n`
  have hk := s.hm n
  have jP := S.jump_P n hk
  have jR := S.jump_R n hk
  rw [hmn] at jP jR
  push_cast at jP jR
  -- (9)
  obtain ⟨cP, cR⟩ := s.coeff_const l d' (fun k h1 h2 => z1 k h1 (by omega))
  obtain ⟨cP', cR'⟩ := s.coeff_const n d (fun k h1 h2 => z2 k h1 (by omega))
  rw [show l + 1 + d' = n by omega] at cP cR
  rw [show n + 1 + d = r by omega] at cP' cR'
  -- (7) at the three defects
  have yn := S.rebuild_left y (n+1)
  have yr := S.rebuild_right y r
  have yl := S.rebuild_left y (l+1)
  rw [cP', cR'] at yr
  rw [← cP, ← cR] at yl
  have sn := neg_one_pow_sq (n+1)
  have sl := neg_one_pow_sq (l+1)
  -- signs
  have hsr : ((-1 : ℝ) ^ (r+1)) = (-1) ^ (d+1) * (-1) ^ (n+1) := by
    rw [← pow_add]; congr 1; omega
  have hsl : ((-1 : ℝ) ^ (n+1)) = (-1) ^ (d'+1) * (-1) ^ (l+1) := by
    rw [← pow_add]; congr 1; omega
  have hsl' : ((-1 : ℝ) ^ (l+1)) = (-1) ^ (d'+1) * (-1) ^ (n+1) := by
    rw [hsl, ← mul_assoc, neg_one_pow_sq, one_mul]
  have sd := neg_one_pow_sq (d+1)
  have sd' := neg_one_pow_sq (d'+1)
  set P0 := Pc E y n with hP0
  set R0 := Rc Q y n with hR0
  set σn : ℝ := (-1) ^ (n+1) with hσn
  set G : ℝ := P0 / E (n+1) + 1 with hG
  set H : ℝ := σn * R0 / Q (n+1) with hH
  have eP0 : P0 = (G - 1) * E (n+1) := by rw [hG]; field_simp; ring
  have eR0 : R0 = σn * (H * Q (n+1)) := by
    rw [hH, div_mul_cancel₀ _ Qn.ne', ← mul_assoc, sn, one_mul]
  -- (11)
  have i11 : y (n+1) / (Q (n+1) * E (n+1)) = G + H - 1 := by
    rw [div_eq_iff (mul_pos Qn En).ne', yn, jP, jR, eP0, eR0]
    linear_combination (H - 1) * Q (n+1) * E (n+1) * sn
  -- (12)
  have i12 : G = E (r+1) / E (n+1) * (y (r+1) / (Q (r+1) * E (r+1))
      + (-1) ^ (d+1) * (1 - H) * (Q (n+1) / Q (r+1))) := by
    have hy : y (r+1) = G * E (n+1) * Q (r+1)
        + (-1) ^ (d+1) * (H - 1) * Q (n+1) * E (r+1) := by
      rw [yr, jP, jR, eP0, eR0, hsr]
      linear_combination (-1) ^ (d+1) * (H - 1) * Q (n+1) * E (r+1) * sn
    rw [hy]
    field_simp
    ring
  -- (13)
  have i13 : H = Q (l+1) / Q (n+1) * ((-1) ^ (d'+1) * (y (l+1) / (Q (l+1) * E (l+1)))
      + (-1) ^ (d'+1) * (1 - G) * (E (n+1) / E (l+1))) := by
    have hy : y (l+1) = (G - 1) * E (n+1) * Q (l+1)
        + (-1) ^ (d'+1) * H * Q (n+1) * E (l+1) := by
      rw [yl, eP0, eR0, hsl']
      linear_combination (-1) ^ (d'+1) * H * Q (n+1) * E (l+1) * sn
    have e1 : (-1) ^ (d'+1) * (y (l+1) / (Q (l+1) * E (l+1)))
        + (-1) ^ (d'+1) * (1 - G) * (E (n+1) / E (l+1)) = H * Q (n+1) / Q (l+1) := by
      rw [hy]
      field_simp
      linear_combination H * Q (n+1) * E (l+1) * sd'
    rw [e1]
    field_simp
  -- 7.3
  have sgn : ∀ i : ℕ, ((-1 : ℝ) ^ i = 1 ∨ (-1 : ℝ) ^ i = -1) := fun i => neg_one_pow_eq_or ℝ i
  have rE := S.ratio_E (n+1) d (by rw [show n + 1 + d + 2 = r + 2 by omega]; exact Ar)
  have rQ := S.ratio_Q n d An
  have rE' := S.ratio_E (l+1) d' (by rw [show l + 1 + d' + 2 = n + 2 by omega]; exact An)
  have rQ' := S.ratio_Q l d' Al
  rw [show n + 1 + d + 1 = r + 1 by omega] at rE
  rw [show n + d + 2 = r + 1 by omega] at rQ
  rw [show l + 1 + d' + 1 = n + 1 by omega] at rE'
  rw [show l + d' + 2 = n + 1 by omega] at rQ'
  have hc : ((-1 : ℝ) ^ (d+1) = -1 ∧ E (r+1) / E (n+1) ≤ 1 / 3 ∧ Q (n+1) / Q (r+1) ≤ 1 / 3) ∨
      (E (r+1) / E (n+1) ≤ 1 / 4 ∧ Q (n+1) / Q (r+1) ≤ 1 / 4) := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · left
      have h1 := rE.1
      have h2 := rQ.1
      rw [show n + 1 + d = n + 1 by omega] at h1
      rw [show n + 2 = r + 1 by omega] at h2
      refine ⟨by rw [hd]; norm_num, ?_, ?_⟩
      · rw [div_le_iff₀ En]; linarith
      · rw [div_le_iff₀ Qr]; linarith
    · right
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ En]; linarith [rE.2 hd]
      · rw [div_le_iff₀ Qr]; linarith [rQ.2 hd]
  have hc' : ((-1 : ℝ) ^ (d'+1) = -1 ∧ Q (l+1) / Q (n+1) ≤ 1 / 3 ∧
      E (n+1) / E (l+1) ≤ 1 / 3) ∨
      (Q (l+1) / Q (n+1) ≤ 1 / 4 ∧ E (n+1) / E (l+1) ≤ 1 / 4) := by
    rcases Nat.eq_zero_or_pos d' with hd | hd
    · left
      have h1 := rE'.1
      have h2 := rQ'.1
      rw [show l + 1 + d' = l + 1 by omega] at h1
      rw [show l + 2 = n + 1 by omega] at h2
      refine ⟨by rw [hd]; norm_num, ?_, ?_⟩
      · rw [div_le_iff₀ Qn]; linarith
      · rw [div_le_iff₀ El]; linarith
    · right
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ Qn]; linarith [rQ'.2 hd]
      · rw [div_le_iff₀ El]; linarith [rE'.2 hd]
  -- 7.4–7.6
  exact alg_three (div_pos Er En) (div_pos Qn Qr) (div_pos Ql Qn) (div_pos En El)
    (sgn _) (sgn _) hc hc' s.h0 s.hτ (bound (l+1) (by omega)) (bound (n+1) (by omega))
    (bound (r+1) (by omega)) i11 i12 i13

/-- **Step 7**: three consecutive defects `l < n < r` with `l ≥ N + 1` (the manuscript's
`l ≥ N + 2`) are impossible. -/
theorem three_defects (s : Sol A Q E y m τ N) (l n r : ℕ) (hl : N + 1 ≤ l) (hln : l < n)
    (hnr : n < r) (z1 : ∀ k, l < k → k < n → m k = 0) (z2 : ∀ k, n < k → k < r → m k = 0)
    (ml : m l ≠ 0) (mn : m n ≠ 0) (mr : m r ≠ 0) : False := by
  have Al := s.letter_ge_three l hl ml
  have An := s.letter_ge_three n (by omega) mn
  have Ar := s.letter_ge_three r (by omega) mr
  have h1 := abs_le.1 (s.m_abs_le_one n (by omega))
  have e1 : n = l + (n - l - 1) + 1 := by omega
  have e2 : r = n + (r - n - 1) + 1 := by omega
  rcases (by omega : m n = 1 ∨ m n = -1) with hmn | hmn
  · exact s.three_defects_one l n r _ _ (by omega) e1 e2 z1 z2 Al An Ar hmn
  · exact s.neg.three_defects_one l n r _ _ (by omega) e1 e2
      (fun k a b => by simp [z1 k a b]) (fun k a b => by simp [z2 k a b]) Al An Ar
      (by simp [hmn])

/-- an infinite set of defects contains a next defect after any index -/
theorem next_defect (hinf : ∀ M, ∃ k, M ≤ k ∧ m k ≠ 0) (i : ℕ) :
    ∃ n, i < n ∧ m n ≠ 0 ∧ ∀ k, i < k → k < n → m k = 0 := by
  classical
  have hex : ∃ k, i < k ∧ m k ≠ 0 := by
    obtain ⟨k, hk, hm⟩ := hinf (i+1)
    exact ⟨k, by omega, hm⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k h1 h2 => ?_⟩
  by_contra hne
  exact Nat.find_min hex h2 ⟨h1, hne⟩

/-- **Conclusion of steps 4–7**: under (H), only finitely many defects are nonzero. -/
theorem defects_finite (s : Sol A Q E y m τ N) : ∃ M, ∀ k, M ≤ k → m k = 0 := by
  by_contra hcon
  have hinf : ∀ M, ∃ k, M ≤ k ∧ m k ≠ 0 := by
    intro M
    by_contra hM
    refine hcon ⟨M, fun k hk => ?_⟩
    by_contra hne
    exact hM ⟨k, hk, hne⟩
  obtain ⟨l, hl, ml⟩ := hinf (N+1)
  obtain ⟨n, hln, mn, z1⟩ := next_defect hinf l
  obtain ⟨r, hnr, mr, z2⟩ := next_defect hinf n
  exact s.three_defects l n r hl hln hnr z1 z2 ml mn mr

end Sol

end R8

#print axioms R8.tau_facts
#print axioms R8.alg_letter_one
#print axioms R8.alg_letter_two_sides
#print axioms R8.alg_identity5
#print axioms R8.alg_letter_two
#print axioms R8.alg_side
#print axioms R8.alg_abs
#print axioms R8.alg_three
#print axioms R8.Sys.params
#print axioms R8.Sys.S_eq
#print axioms R8.Sol.m_abs_le_one
#print axioms R8.Sol.letter_one
#print axioms R8.Sol.letter_two
#print axioms R8.Sol.letter_ge_three
#print axioms R8.Sys.rebuild_left
#print axioms R8.Sys.rebuild_right
#print axioms R8.Sys.jump_P
#print axioms R8.Sys.jump_R
#print axioms R8.Sys.ratio_E
#print axioms R8.Sys.ratio_Q
#print axioms R8.Sol.coeff_const
#print axioms R8.Sol.three_defects_one
#print axioms R8.Sol.three_defects
#print axioms R8.Sol.next_defect
#print axioms R8.Sol.defects_finite
