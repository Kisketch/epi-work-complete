import EpiFormal.R6S2Localize

/-!
# R8-U4(a): `𝒦_{√3}((3 - √3)/6) = 1/√3`, for the sequence `[1; 1, 2, 1, 2, …]`

`proofs/R8-U4a.md`. `a3` is the sequence of partial quotients (1) of the manuscript. This module
proves `IsCF a3`, `alpha a3 = √3`, `β₀ ∉ ℤ√3 + ℤ`, the explicit error bound
`|R_n - 1/√3| < 1/(2 q_n)` for **every** `n ≥ 0` (`R_bound`, Theorem A.2), and
`KL a3 β₀ = 1/√3` (`KL_beta0`, Theorem A.3). That `a3` is the output of the regular continued
fraction algorithm on `√3` is `R8.cfDigits_sqrt3` in `R8Kappa`.

No lower bound for other `β` is used here. No proof-escape tactics, no project axioms.
-/

open Filter Topology

namespace R8

open R6S2

/-- partial quotients of `√3 = [1; 1, 2, 1, 2, …]` -/
def a3 (n : ℕ) : ℤ := if n = 0 then 1 else if n % 2 = 1 then 1 else 2

/-- `β₀ = (3 - √3)/6` -/
noncomputable def beta0 : ℝ := (3 - √3) / 6

theorem a3_isCF : IsCF a3 := by
  intro n _
  unfold a3
  split_ifs <;> norm_num

theorem a3_odd (k : ℕ) : a3 (2*k+1) = 1 := by
  unfold a3; rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem a3_even (k : ℕ) : a3 (2*k+2) = 2 := by
  unfold a3; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem sqrt3_sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

/-- `5/3 < √3 < 7/4` (6.3) -/
theorem sqrt3_bounds : (5 : ℝ) / 3 < √3 ∧ √3 < 7 / 4 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem irrational_sqrt3 : Irrational √3 := by
  exact_mod_cast Nat.prime_three.irrational_sqrt

/-- `[1; 1, 2, 1, 2, …] = √3` -/
theorem alpha_a3 : alpha a3 = √3 := by
  have h0 := cq_rec a3_isCF 0
  have h1 := cq_rec a3_isCF 1
  have h2 := cq_rec a3_isCF 2
  have ht : tail a3 3 = tail a3 1 := by
    funext j
    simp only [tail, a3, show 3 + j ≠ 0 by omega, show 1 + j ≠ 0 by omega, ite_false,
      show (3 + j) % 2 = (1 + j) % 2 by omega]
  have h3 : cq a3 3 = cq a3 1 := by rw [cq, cq, ht]
  have e0 : (a3 0 : ℝ) = 1 := by simp [a3]
  have e1 : (a3 1 : ℝ) = 1 := by simp [a3]
  have e2 : (a3 2 : ℝ) = 2 := by simp [a3]
  have c1 : (1 : ℝ) ≤ cq a3 1 := cq_ge_one a3_isCF 1 le_rfl
  have c2 : (1 : ℝ) ≤ cq a3 2 := cq_ge_one a3_isCF 2 (by norm_num)
  rw [cq_zero, e0] at h0
  rw [e1] at h1
  rw [h3, e2] at h2
  set c := cq a3 1 with hc
  set d := cq a3 2 with hd
  have m1 : c * d = d + 1 := by rw [h1]; field_simp
  have m2 : c * d = 2 * c + 1 := by
    have : d * c = 2 * c + 1 := by rw [h2]; field_simp
    linarith
  have hq : 2 * c ^ 2 - 2 * c - 1 = 0 := by
    have hd' : d = 2 * c := by linarith
    rw [hd'] at m1; linarith
  have hx : (alpha a3 - 1) * c = 1 := by
    rw [h0]; field_simp; ring
  have hpos : 0 ≤ alpha a3 := by
    rw [h0]; positivity
  have hsq : alpha a3 ^ 2 = 3 := by
    have hc0 : c ≠ 0 := by positivity
    have h : (alpha a3 ^ 2 - 3) * c ^ 2 = 0 := by
      have e : alpha a3 * c = 1 + c := by linarith
      have : (alpha a3 * c) ^ 2 = (1 + c) ^ 2 := by rw [e]
      linarith
    have := (mul_eq_zero.1 h).resolve_right (pow_ne_zero 2 hc0)
    linarith
  rw [← hsq, Real.sqrt_sq hpos]

/-- Theorem A.1: `β₀ ∉ ℤ√3 + ℤ` -/
theorem beta0_notMem : beta0 ∉ lattice √3 := by
  rintro ⟨u, v, h⟩
  unfold beta0 at h
  have hne : ((6 * u + 1 : ℤ) : ℝ) ≠ 0 := by
    have : (6 * u + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have e : √3 * ((6 * u + 1 : ℤ) : ℝ) = ((3 - 6 * v : ℤ) : ℝ) := by push_cast; linarith
  have e' : √3 = (((3 - 6 * v : ℤ) : ℚ) / ((6 * u + 1 : ℤ) : ℚ) : ℚ) := by
    push_cast
    rw [eq_div_iff (by push_cast at hne; exact hne)]
    push_cast at e; exact e
  exact irrational_sqrt3 ⟨_, e'.symm⟩

/-- step 3.1 and 4.2–4.3 of the manuscript in one induction: the norms and the residues at the
indices `4k` and `4k+1` -/
theorem pq_a3 (k : ℕ) :
    (p a3 (4*k) ^ 2 - 3 * q a3 (4*k) ^ 2 = -2 ∧ p a3 (4*k+1) ^ 2 - 3 * q a3 (4*k+1) ^ 2 = 1 ∧
      p a3 (4*k) * p a3 (4*k+1) - 3 * (q a3 (4*k) * q a3 (4*k+1)) = -1) ∧
    (p a3 (4*k) % 6 = 1 ∧ q a3 (4*k) % 2 = 1 ∧ p a3 (4*k+1) % 6 = 2 ∧
      q a3 (4*k+1) % 2 = 1) := by
  induction k with
  | zero => simp [p_zero, q_zero, p_one, q_one, a3]
  | succ k ih =>
    obtain ⟨⟨n0, n1, b⟩, r1, r2, r3, r4⟩ := ih
    have A2 : a3 (4*k+2) = 2 := by
      rw [show 4*k+2 = 2*(2*k)+2 by ring]; exact a3_even _
    have A3 : a3 (4*k+3) = 1 := by
      rw [show 4*k+3 = 2*(2*k+1)+1 by ring]; exact a3_odd _
    have A4 : a3 (4*k+4) = 2 := by
      rw [show 4*k+4 = 2*(2*k+1)+2 by ring]; exact a3_even _
    have A5 : a3 (4*k+5) = 1 := by
      rw [show 4*k+5 = 2*(2*k+2)+1 by ring]; exact a3_odd _
    have p2 : p a3 (4*k+2) = 2 * p a3 (4*k+1) + p a3 (4*k) := by
      rw [← A2]; exact p_succ a3 (4*k+1)
    have q2 : q a3 (4*k+2) = 2 * q a3 (4*k+1) + q a3 (4*k) := by
      rw [← A2]; exact q_succ a3 (4*k+1)
    have p3 : p a3 (4*k+3) = p a3 (4*k+2) + p a3 (4*k+1) := by
      have := p_succ a3 (4*k+2); rw [A3, one_mul] at this; exact this
    have q3 : q a3 (4*k+3) = q a3 (4*k+2) + q a3 (4*k+1) := by
      have := q_succ a3 (4*k+2); rw [A3, one_mul] at this; exact this
    have p4 : p a3 (4*k+4) = 2 * p a3 (4*k+3) + p a3 (4*k+2) := by
      rw [← A4]; exact p_succ a3 (4*k+3)
    have q4 : q a3 (4*k+4) = 2 * q a3 (4*k+3) + q a3 (4*k+2) := by
      rw [← A4]; exact q_succ a3 (4*k+3)
    have p5 : p a3 (4*k+5) = p a3 (4*k+4) + p a3 (4*k+3) := by
      have := p_succ a3 (4*k+4); rw [A5, one_mul] at this; exact this
    have q5 : q a3 (4*k+5) = q a3 (4*k+4) + q a3 (4*k+3) := by
      have := q_succ a3 (4*k+4); rw [A5, one_mul] at this; exact this
    rw [show 4*(k+1) = 4*k+4 by ring, show 4*k+4+1 = 4*k+5 by ring]
    have P4 : p a3 (4*k+4) = 8 * p a3 (4*k+1) + 3 * p a3 (4*k) := by rw [p4, p3, p2]; ring
    have Q4 : q a3 (4*k+4) = 8 * q a3 (4*k+1) + 3 * q a3 (4*k) := by rw [q4, q3, q2]; ring
    have P5 : p a3 (4*k+5) = 11 * p a3 (4*k+1) + 4 * p a3 (4*k) := by rw [p5, p4, p3, p2]; ring
    have Q5 : q a3 (4*k+5) = 11 * q a3 (4*k+1) + 4 * q a3 (4*k) := by rw [q5, q4, q3, q2]; ring
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [P4, Q4]; linear_combination 9 * n0 + 64 * n1 + 48 * b
    · rw [P5, Q5]; linear_combination 16 * n0 + 121 * n1 + 88 * b
    · rw [P4, Q4, P5, Q5]; linear_combination 12 * n0 + 88 * n1 + 65 * b
    · rw [P4]; omega
    · rw [Q4]; omega
    · rw [P5]; omega
    · rw [Q5]; omega

/-- step 4 of the manuscript: the four residue classes of `n` modulo `4`, i.e. the norm
`p_n² - 3q_n²`, the parity of `n` and the residue of `s_n = 3q_n - p_n` modulo `6` -/
theorem classes (n : ℕ) :
    (Even n ∧ p a3 n ^ 2 - 3 * q a3 n ^ 2 = -2 ∧
      ((3 * q a3 n - p a3 n) % 6 = 2 ∨ (3 * q a3 n - p a3 n) % 6 = 4)) ∨
    (Odd n ∧ p a3 n ^ 2 - 3 * q a3 n ^ 2 = 1 ∧
      ((3 * q a3 n - p a3 n) % 6 = 1 ∨ (3 * q a3 n - p a3 n) % 6 = 5)) := by
  obtain ⟨k, i, hi, rfl⟩ : ∃ k i, i < 4 ∧ n = 4*k+i :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  obtain ⟨⟨n0, n1, b⟩, r1, r2, r3, r4⟩ := pq_a3 k
  have A2 : a3 (4*k+2) = 2 := by
    rw [show 4*k+2 = 2*(2*k)+2 by ring]; exact a3_even _
  have A3 : a3 (4*k+3) = 1 := by
    rw [show 4*k+3 = 2*(2*k+1)+1 by ring]; exact a3_odd _
  have p2 : p a3 (4*k+2) = 2 * p a3 (4*k+1) + p a3 (4*k) := by
    rw [← A2]; exact p_succ a3 (4*k+1)
  have q2 : q a3 (4*k+2) = 2 * q a3 (4*k+1) + q a3 (4*k) := by
    rw [← A2]; exact q_succ a3 (4*k+1)
  have p3 : p a3 (4*k+3) = 3 * p a3 (4*k+1) + p a3 (4*k) := by
    have := p_succ a3 (4*k+2); rw [A3, one_mul, pp_succ, p2] at this; rw [this]; ring
  have q3 : q a3 (4*k+3) = 3 * q a3 (4*k+1) + q a3 (4*k) := by
    have := q_succ a3 (4*k+2); rw [A3, one_mul, qq_succ, q2] at this; rw [this]; ring
  interval_cases i
  · left
    refine ⟨⟨2*k, by ring⟩, n0, Or.inl ?_⟩
    simp only [add_zero]; omega
  · right
    exact ⟨⟨2*k, by ring⟩, n1, Or.inl (by omega)⟩
  · left
    refine ⟨⟨2*k+1, by ring⟩, ?_, Or.inr ?_⟩
    · rw [p2, q2]; linear_combination n0 + 4 * n1 + 4 * b
    · rw [p2, q2]; omega
  · right
    refine ⟨⟨2*k+1, by ring⟩, ?_, Or.inr ?_⟩
    · rw [p3, q3]; linear_combination n0 + 9 * n1 + 6 * b
    · rw [p3, q3]; omega

theorem p_a3_pos (n : ℕ) : 0 ≤ p a3 n := by
  have h : ∀ n, 0 ≤ p a3 n ∧ 0 ≤ p a3 (n+1) := by
    intro n
    induction n with
    | zero => simp [p_zero, p_one, a3]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : p a3 (n+2) = a3 (n+2) * p a3 (n+1) + p a3 n := p_succ a3 (n+1)
      have h1 := a3_isCF (n+2) (by omega)
      rw [e]
      exact add_nonneg (mul_nonneg (by omega) ih.2) ih.1
  exact (h n).1

/-- 4.1: if `3q - p = 6k + c`, then `q β₀ - k = c/6 - ε/6` -/
theorem q_beta0 (n : ℕ) (k c : ℤ) (h : 3 * q a3 n - p a3 n = 6 * k + c) :
    (q a3 n : ℝ) * beta0 - k = (c - eps a3 n) / 6 := by
  have hR : 3 * (q a3 n : ℝ) - p a3 n = 6 * k + c := by exact_mod_cast h
  simp only [eps, beta0, alpha_a3]
  linarith

/-- algebra of 6.1–6.4, `n` even: `e = |ε_n|`, `q = q_n`, `|τ| = 1` and `1/θ_n = w - e/(2q)`,
i.e. `e (2 q w - e) = 2` -/
theorem bound_even {w Q e τ : ℝ} (hw : w ^ 2 = 3) (hw1 : 5 / 3 < w) (hw2 : w < 7 / 4)
    (hQ : 1 ≤ Q) (he0 : 0 < e) (he1 : e < 1) (hτ : τ = 1 ∨ τ = -1)
    (hn : e * (2 * Q * w - e) = 2) :
    |(1 / 3 + τ * e / 6) / (Q * e) - 1 / w| < 1 / (2 * Q) := by
  have hQ0 : 0 < Q := by linarith
  have hw0 : 0 < w := by linarith
  have hθ : 7 * (Q * e) < 6 := by nlinarith [mul_pos hQ0 he0]
  have heθ : e ≤ Q * e := by nlinarith
  have hinv : 1 / (Q * e) = w - e / (2 * Q) := by
    field_simp
    linarith
  have hw' : 1 / w = w / 3 := by
    field_simp; linarith
  have e1 : (1 / 3 + τ * e / 6) / (Q * e) - 1 / w =
      (τ * w * (Q * e) / 6 - e / 6 - τ * e ^ 2 / 12) / Q := by
    rw [div_eq_mul_one_div (1 / 3 + τ * e / 6), hinv, hw']
    field_simp
    ring
  rw [e1, abs_div, abs_of_pos hQ0, show 1 / (2 * Q) = (1 / 2) / Q by field_simp]
  apply div_lt_div_of_pos_right _ hQ0
  have h1 : w * (Q * e) < 7 / 4 * (Q * e) := mul_lt_mul_of_pos_right hw2 (mul_pos hQ0 he0)
  have h2 : 0 < w * (Q * e) := mul_pos hw0 (mul_pos hQ0 he0)
  have h3 : e ^ 2 < e := by nlinarith
  have h4 : 0 < e ^ 2 := by positivity
  rw [abs_lt]
  rcases hτ with rfl | rfl <;> constructor <;> linarith

/-- algebra of 6.1–6.4, `n` odd: `1/θ_n = 2w + e/q`, i.e. `e (2 q w + e) = 1` -/
theorem bound_odd {w Q e τ : ℝ} (hw : w ^ 2 = 3) (hw1 : 5 / 3 < w) (hw2 : w < 7 / 4)
    (hQ : 1 ≤ Q) (he0 : 0 < e) (he1 : e < 1) (hτ : τ = 1 ∨ τ = -1)
    (hn : e * (2 * Q * w + e) = 1) :
    |(1 / 6 + τ * e / 6) / (Q * e) - 1 / w| < 1 / (2 * Q) := by
  have hQ0 : 0 < Q := by linarith
  have hw0 : 0 < w := by linarith
  have hθ : 10 * (Q * e) < 3 := by nlinarith [mul_pos hQ0 he0]
  have heθ : e ≤ Q * e := by nlinarith
  have hinv : 1 / (Q * e) = 2 * w + e / Q := by
    field_simp
    linarith
  have hw' : 1 / w = w / 3 := by
    field_simp; linarith
  have e1 : (1 / 6 + τ * e / 6) / (Q * e) - 1 / w =
      (τ * w * (Q * e) / 3 + e / 6 + τ * e ^ 2 / 6) / Q := by
    rw [div_eq_mul_one_div (1 / 6 + τ * e / 6), hinv, hw']
    field_simp
    ring
  rw [e1, abs_div, abs_of_pos hQ0, show 1 / (2 * Q) = (1 / 2) / Q by field_simp]
  apply div_lt_div_of_pos_right _ hQ0
  have h1 : w * (Q * e) < 7 / 4 * (Q * e) := mul_lt_mul_of_pos_right hw2 (mul_pos hQ0 he0)
  have h2 : 0 < w * (Q * e) := mul_pos hw0 (mul_pos hQ0 he0)
  have h3 : e ^ 2 < e := by nlinarith
  have h4 : 0 < e ^ 2 := by positivity
  rw [abs_lt]
  rcases hτ with rfl | rfl <;> constructor <;> linarith

/-- **Theorem A.2**: `|R_n - 1/√3| < 1/(2 q_n)` for **every** `n ≥ 0` -/
theorem R_bound (n : ℕ) : |dist0 ((q a3 n : ℝ) * beta0) / theta a3 n - 1 / √3|
    < 1 / (2 * (q a3 n : ℝ)) := by
  have hw := sqrt3_sq
  obtain ⟨hw1, hw2⟩ := sqrt3_bounds
  have hQ : (1 : ℝ) ≤ q a3 n := by exact_mod_cast q_pos a3_isCF n
  have hP : (0 : ℝ) ≤ p a3 n := by exact_mod_cast p_a3_pos n
  have hE : eps a3 n = q a3 n * √3 - p a3 n := by rw [eps, alpha_a3]
  have hsign := eps_sign a3_isCF n
  have he0 : 0 < |eps a3 n| := by
    rw [abs_eps_eq a3_isCF n]; exact one_div_pos.2 (den_pos a3_isCF n)
  have he1 : |eps a3 n| < 1 := by
    have h1 := abs_eps_lt a3_isCF n
    have h2 : (1 : ℝ) ≤ q a3 (n+1) := by exact_mod_cast q_pos a3_isCF (n+1)
    have h3 : 1 / (q a3 (n+1) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h2
    linarith
  rw [theta_eq_mul]
  set e := |eps a3 n| with hedef
  -- the nearest integer, in all four classes: a witness `k` with `|q β₀ - k| = d < 1/2`
  have near : ∀ k : ℤ, |(q a3 n : ℝ) * beta0 - k| ≤ 1 / 2 →
      dist0 ((q a3 n : ℝ) * beta0) = |(q a3 n : ℝ) * beta0 - k| := fun k hk =>
    (near_abs_eq_dist0 _ k hk).symm
  rcases classes n with ⟨hev, hN, hs⟩ | ⟨hodd, hN, hs⟩
  · rw [hev.neg_one_pow, one_mul] at hsign
    have hNR : (p a3 n : ℝ) ^ 2 - 3 * (q a3 n : ℝ) ^ 2 = -2 := by exact_mod_cast hN
    have hn : e * (2 * (q a3 n : ℝ) * √3 - e) = 2 := by
      rw [← hsign, hE]; linear_combination (q a3 n : ℝ) ^ 2 * hw - hNR
    rcases hs with hs | hs
    · obtain ⟨k, hk⟩ : ∃ k, 3 * q a3 n - p a3 n = 6 * k + 2 :=
        ⟨(3 * q a3 n - p a3 n) / 6, by omega⟩
      have hy := q_beta0 n k 2 hk
      rw [hsign] at hy
      push_cast at hy
      have hd : |(q a3 n : ℝ) * beta0 - k| = 1 / 3 + (-1) * e / 6 := by
        rw [hy, abs_of_pos (by linarith)]; ring
      rw [near k (by rw [hd]; linarith), hd]
      exact bound_even hw hw1 hw2 hQ he0 he1 (Or.inr rfl) hn
    · obtain ⟨k, hk⟩ : ∃ k, 3 * q a3 n - p a3 n = 6 * k + (-2) :=
        ⟨(3 * q a3 n - p a3 n) / 6 + 1, by omega⟩
      have hy := q_beta0 n k (-2) hk
      rw [hsign] at hy
      push_cast at hy
      have hd : |(q a3 n : ℝ) * beta0 - k| = 1 / 3 + 1 * e / 6 := by
        rw [hy, abs_of_neg (by linarith)]; ring
      rw [near k (by rw [hd]; linarith), hd]
      exact bound_even hw hw1 hw2 hQ he0 he1 (Or.inl rfl) hn
  · rw [hodd.neg_one_pow, neg_one_mul] at hsign
    have hNR : (p a3 n : ℝ) ^ 2 - 3 * (q a3 n : ℝ) ^ 2 = 1 := by exact_mod_cast hN
    have he : e = p a3 n - q a3 n * √3 := by linarith
    have hn : e * (2 * (q a3 n : ℝ) * √3 + e) = 1 := by
      rw [he]; linear_combination hNR - (q a3 n : ℝ) ^ 2 * hw
    rcases hs with hs | hs
    · obtain ⟨k, hk⟩ : ∃ k, 3 * q a3 n - p a3 n = 6 * k + 1 :=
        ⟨(3 * q a3 n - p a3 n) / 6, by omega⟩
      have hy := q_beta0 n k 1 hk
      rw [hsign] at hy
      push_cast at hy
      have hd : |(q a3 n : ℝ) * beta0 - k| = 1 / 6 + 1 * e / 6 := by
        rw [hy, abs_of_pos (by linarith)]; ring
      rw [near k (by rw [hd]; linarith), hd]
      exact bound_odd hw hw1 hw2 hQ he0 he1 (Or.inl rfl) hn
    · obtain ⟨k, hk⟩ : ∃ k, 3 * q a3 n - p a3 n = 6 * k + (-1) :=
        ⟨(3 * q a3 n - p a3 n) / 6 + 1, by omega⟩
      have hy := q_beta0 n k (-1) hk
      rw [hsign] at hy
      push_cast at hy
      have hd : |(q a3 n : ℝ) * beta0 - k| = 1 / 6 + (-1) * e / 6 := by
        rw [hy, abs_of_neg (by linarith)]; ring
      rw [near k (by rw [hd]; linarith), hd]
      exact bound_odd hw hw1 hw2 hQ he0 he1 (Or.inr rfl) hn

/-- Theorem A.3, first half: `R_n → 1/√3` -/
theorem R_tendsto : Tendsto (fun n => dist0 ((q a3 n : ℝ) * beta0) / theta a3 n) atTop
    (𝓝 (1 / √3)) := by
  have h1 : Tendsto (fun n => 1 / (2 * (q a3 n : ℝ))) atTop (𝓝 0) := by
    have := ((q_tendsto a3_isCF).const_mul_atTop (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop
    refine this.congr (fun n => ?_)
    simp [one_div]
  have h0 : Tendsto (fun n => dist0 ((q a3 n : ℝ) * beta0) / theta a3 n - 1 / √3) atTop
      (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun n => abs_nonneg _) (fun n => (R_bound n).le) h1
  simpa using h0.add_const (1 / √3)

/-- **R8-U4(a)** (Theorem A.3) for the sequence `a3`: `𝒦(β₀) = 1/√3`, where `𝒦` is the `limsup`
in `ℝ≥0∞` of `R6S2.KL` -/
theorem KL_beta0 : KL a3 beta0 = ENNReal.ofReal (1 / √3) :=
  (ENNReal.tendsto_ofReal R_tendsto).limsup_eq

/-- non-vacuity of the hypotheses of `R8.KL_ge`: a concrete regular continued fraction with
irrational value, and a concrete `β` outside its lattice -/
theorem sanity_hypotheses : IsCF a3 ∧ Irrational (alpha a3) ∧ beta0 ∉ lattice (alpha a3) := by
  rw [alpha_a3]
  exact ⟨a3_isCF, irrational_sqrt3, beta0_notMem⟩

end R8

#print axioms R8.a3_isCF
#print axioms R8.sqrt3_bounds
#print axioms R8.irrational_sqrt3
#print axioms R8.alpha_a3
#print axioms R8.beta0_notMem
#print axioms R8.pq_a3
#print axioms R8.classes
#print axioms R8.q_beta0
#print axioms R8.bound_even
#print axioms R8.bound_odd
#print axioms R8.R_bound
#print axioms R8.R_tendsto
#print axioms R8.KL_beta0
#print axioms R8.sanity_hypotheses
