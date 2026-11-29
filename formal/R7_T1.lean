import EpiFormal.R6S7Mstar

/-!
# R7-T1: `ν(W) ≥ 2/3` for every finite word (in fact `ν(W) > 2/3`, word by word)

Formalizes steps 1–9 of `proofs/R7-T1.md` except the last sentence of step 9 (the transfer to
`c*(α)`, see `EpiFormal.R7T1Cstar`). All objects (`contK`, `cc`, `cc'`, `dK`, `vterm`, `vcost`,
`ClosedWalk`, `nu`, `nuSimple`, `mstar`) are those of `EpiFormal.R6S7Mstar`; none is redefined.

Difference from the written proof: the local contradiction (steps 5–8) is replaced by a
division-free integer version (`local_cert`) of the auditor's independent certificate
(`experiments/R7-T1/audit_T1_feas.py`, part (1)). It uses the integer `x = X_1`, for which
`X_j = c_j x` (`j ≤ i`, step 3), and only the upper bound of (H) at index `i`, the lower bound at
`i+1`, and both bounds at `i+2`. Steps 1–4 and 9 follow the written proof.

Scope: the strict inequality holds for each word separately. Nothing here says that the infimum
of `ν(W)` over all words is larger than `2/3`, that `2/3` is sharp, or that the infimum is not
attained (R7-T2).

No proof-escape tactics, no project axioms.
-/

namespace R7T1

open R6S7

/-! ## Part 1. Local certificate

Dictionary: `P = c_i`, `Q = c_{i+1}`, `D = c'_{i+1}`, `E = c'_{i+2}`, `w = w_{i+1}`,
`N = n_i`, `n = n_{i+1}`, `x = X_1`. Then `c'_i = wD + E`, `c_{i+2} = wQ + P`,
`K = Q(wD+E) + PD` by (Sp), `X_i = Px`, `X_{i+1} = Qx - KN` and
`X_{i+2} = (wQ+P)x - K(wN+n)`. -/

/-- The three local constraints are contradictory (steps 5–8, division-free). -/
theorem local_cert (P Q D E w N n x K : ℤ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hD : 1 ≤ D) (hE : 0 ≤ E)
    (hw : 1 ≤ w) (hN : 1 ≤ N) (hK : K = Q * (w * D + E) + P * D)
    (h1 : 3 * x ≤ 2 * (w * D + E))
    (h2 : -(2 * (Q * D)) ≤ 3 * (Q * x - K * N))
    (h3l : -(2 * ((w * Q + P) * E)) ≤ 3 * ((w * Q + P) * x - K * (w * N + n)))
    (h3u : 3 * ((w * Q + P) * x - K * (w * N + n)) ≤ 2 * ((w * Q + P) * E)) : False := by
  have hPD : 1 ≤ P * D := by nlinarith
  have hQD : 1 ≤ Q * D := by nlinarith
  have hQE : 0 ≤ Q * E := by positivity
  have hPE : 0 ≤ P * E := by positivity
  have hwQD : Q * D ≤ Q * D * w := by nlinarith
  have hKpos : 1 ≤ K := by rw [hK]; nlinarith
  -- `Q * h1 + h2`
  have h12 : 3 * (K * N) ≤ 2 * (Q * (w * D + E)) + 2 * (Q * D) := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℤ) ≤ Q)
    linarith
  -- `n_i = 1`
  have hN1 : N = 1 := by
    by_contra hne
    have hN2 : 2 ≤ N := by omega
    have : K * 2 ≤ K * N := mul_le_mul_of_nonneg_left hN2 (by linarith)
    rw [hK] at this h12
    linarith
  subst hN1
  -- `w_{i+1} = 1`
  have hw1 : w = 1 := by
    by_contra hne
    have hw2 : 2 ≤ w := by omega
    have : Q * D * 2 ≤ Q * D * w := mul_le_mul_of_nonneg_left hw2 (by linarith)
    rw [hK] at h12
    linarith
  subst hw1
  -- (E5)
  have hE5 : Q * E + 3 * (P * D) ≤ Q * D := by rw [hK] at h12; linarith
  rcases lt_trichotomy n 0 with hn | hn | hn
  · -- `n ≤ -1`
    have hn' : 1 + n ≤ 0 := by omega
    have hQP : 0 ≤ Q + P := by linarith
    have e1 : K * (1 + n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hn'
    -- `(Q + P) * h2 + Q * h3u`
    have a1 := mul_le_mul_of_nonneg_left h2 hQP
    have a2 := mul_le_mul_of_nonneg_left h3u (by linarith : (0 : ℤ) ≤ Q)
    have a3 : Q * (K * (1 + n)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) e1
    have key : (Q + P) * (3 * K - 2 * (Q * D) - 2 * (Q * E)) ≤ 0 := by linarith
    have : 0 < (Q + P) * (3 * K - 2 * (Q * D) - 2 * (Q * E)) := by
      apply mul_pos (by linarith)
      rw [hK]; linarith
    linarith
  · -- `n = 0`
    subst hn
    have a1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℤ) ≤ Q + P)
    -- `(Q + P) * h1 + h3l`
    have hB : Q * D + P * D ≤ Q * E + 4 * (P * E) := by rw [hK] at h3l; linarith
    have b1 := mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℤ) ≤ Q)
    have b2 := mul_le_mul_of_nonneg_left hE5 (by linarith : (0 : ℤ) ≤ Q + 4 * P)
    have : 0 < P * (P * D) := by nlinarith
    linarith
  · -- `n ≥ 1`
    have a1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℤ) ≤ Q + P)
    have e1 : K * 1 ≤ K * n := mul_le_mul_of_nonneg_left (by omega) (by linarith)
    have hED : E ≤ D := by
      by_contra hlt
      have : Q * D ≤ Q * E := mul_le_mul_of_nonneg_left (by omega) (by linarith)
      linarith
    have hPED : P * E ≤ P * D := mul_le_mul_of_nonneg_left hED (by linarith)
    rw [hK] at h3l e1
    linarith

/-! ## Part 2. Abstract core (steps 2–8), with the sequences of `R6S7` -/

section Core

variable (ℓ : ℕ) (w c d : ℕ → ℕ)

/-- Step 3 (induction): while the defects vanish, `X_j = c_j X_1`. -/
theorem core_lin (hc0 : c 0 = 0) (hc1 : c 1 = 1)
    (hcR : ∀ j, j < ℓ → c (j + 2) = w (j + 1) * c (j + 1) + c j)
    (K : ℤ) (X n : ℕ → ℤ) (hX0 : X 0 = 0)
    (hX : ∀ j, j < ℓ → X (j + 2) = w (j + 1) * X (j + 1) + X j - K * n (j + 1))
    (k : ℕ) (hk : k ≤ ℓ) (hn : ∀ j, j < k → n (j + 1) = 0) :
    ∀ j, j ≤ k → X j = c j * X 1 ∧ X (j + 1) = c (j + 1) * X 1 := by
  intro j
  induction j with
  | zero => intro _; simp [hX0, hc0, hc1]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨h2, ?_⟩
    rw [hX j (by omega), hn j (by omega), hcR j (by omega), h1, h2]
    push_cast; ring

/-- Steps 4–8: the first nonzero defect cannot be positive. `n j` is the defect `n_j` of the
proof (`1 ≤ j ≤ ℓ`), and `k + 1` is the index `i` of the proof. -/
theorem core_pos (hw : ∀ j, j < ℓ → 1 ≤ w (j + 1)) (hc0 : c 0 = 0) (hc1 : c 1 = 1)
    (hcR : ∀ j, j < ℓ → c (j + 2) = w (j + 1) * c (j + 1) + c j)
    (hd0 : d (ℓ + 1) = 0) (hd1 : d ℓ = 1)
    (hdL : ∀ j, j < ℓ → d j = w (j + 1) * d (j + 1) + d (j + 2))
    (X n : ℕ → ℤ) (hX0 : X 0 = 0) (hXl : X (ℓ + 1) = 0)
    (hX : ∀ j, j < ℓ →
      X (j + 2) = w (j + 1) * X (j + 1) + X j - (c (ℓ + 1) : ℤ) * n (j + 1))
    (H : ∀ j, 1 ≤ j → j ≤ ℓ → 3 * |X j| ≤ 2 * ((c j : ℤ) * d j))
    (k : ℕ) (hk : k < ℓ) (hn : ∀ j, j < k → n (j + 1) = 0) (hnk : 1 ≤ n (k + 1)) : False := by
  have cpos := core_c_pos ℓ w c hw hc1 hcR
  have dpos := core_d_pos ℓ w d hw hd1 hdL
  have split := core_split ℓ w c d hcR hd0 hd1 hdL
  obtain ⟨hk0, hk1⟩ := core_lin ℓ w c hc0 hc1 hcR _ X n hX0 hX k hk.le hn k le_rfl
  have cP : (1 : ℤ) ≤ c (k + 1) := by exact_mod_cast cpos k hk.le
  have cQ : (1 : ℤ) ≤ c (k + 2) := by exact_mod_cast cpos (k + 1) hk
  have cR : (c (k + 2) : ℤ) = w (k + 1) * c (k + 1) + c k := by exact_mod_cast hcR k hk
  -- (E1): `X_{i+1} = c_{i+1} X_1 - K n_i`
  have hE1 : X (k + 2) = c (k + 2) * X 1 - (c (ℓ + 1) : ℤ) * n (k + 1) := by
    rw [hX k hk, hk0, hk1, cR]; ring
  -- (H) at `i`, divided by `c_i`
  have hHi : 3 * X 1 ≤ 2 * (d (k + 1) : ℤ) := by
    have h := H (k + 1) (by omega) hk
    rw [hk1] at h
    have h' := le_abs_self ((c (k + 1) : ℤ) * X 1)
    have : (c (k + 1) : ℤ) * (3 * X 1) ≤ c (k + 1) * (2 * (d (k + 1) : ℤ)) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  rcases Nat.lt_or_ge (k + 1) ℓ with hkl | hkl
  · -- `i + 1 ≤ ℓ`: local certificate
    have cRD : (c (k + 3) : ℤ) = w (k + 2) * c (k + 2) + c (k + 1) := by
      exact_mod_cast hcR (k + 1) hkl
    have dL : (d (k + 1) : ℤ) = w (k + 2) * d (k + 2) + d (k + 3) := by
      exact_mod_cast hdL (k + 1) hkl
    have hSp : (c (ℓ + 1) : ℤ) = c (k + 2) * d (k + 1) + c (k + 1) * d (k + 2) := by
      exact_mod_cast (split (k + 1) hk).symm
    have hD : (1 : ℤ) ≤ d (k + 2) := by exact_mod_cast dpos (k + 2) hkl
    have hwk : (1 : ℤ) ≤ w (k + 2) := by exact_mod_cast hw (k + 1) hkl
    have hH2 := (abs_le.1 (show |3 * X (k + 2)| ≤ 2 * ((c (k + 2) : ℤ) * d (k + 2)) by
      rw [abs_mul]; simpa using H (k + 2) (by omega) hkl)).1
    -- (E8): (H) at `i + 2`, or `X_{ℓ+1} = 0 = c'_{ℓ+1}`
    have hH3 : |3 * X (k + 3)| ≤ 2 * ((c (k + 3) : ℤ) * d (k + 3)) := by
      rcases Nat.lt_or_ge (k + 2) ℓ with h | h
      · rw [abs_mul]; simpa using H (k + 3) (by omega) h
      · obtain rfl : ℓ = k + 2 := by omega
        rw [hXl, hd0]; simp
    have hX3 : X (k + 3) = (w (k + 2) * c (k + 2) + c (k + 1) : ℤ) * X 1
        - (c (ℓ + 1) : ℤ) * (w (k + 2) * n (k + 1) + n (k + 2)) := by
      rw [hX (k + 1) hkl, hE1, hk1]; ring
    rw [hX3, cRD] at hH3
    rw [hE1] at hH2
    rw [dL] at hHi hSp
    obtain ⟨h3l, h3u⟩ := abs_le.1 hH3
    exact local_cert _ _ _ _ _ _ _ _ _ cP cQ hD (by positivity) hwk hnk hSp hHi hH2 h3l h3u
  · -- step 4: `i = ℓ` is impossible, since then `X_1 = n_ℓ ≥ 1` but `3 X_1 ≤ 2 c'_ℓ = 2`
    obtain rfl : ℓ = k + 1 := by omega
    rw [hXl] at hE1
    have hx : X 1 = n (k + 1) := by
      have : (c (k + 2) : ℤ) * X 1 = c (k + 2) * n (k + 1) := by linarith
      exact mul_left_cancel₀ (by linarith) this
    rw [hd1] at hHi
    push_cast at hHi
    omega

/-- Steps 2–8, abstract form: some `j` with `d_K(c_j r) / (c_j c'_j) > 2/3`. -/
theorem core_gap (hw : ∀ j, j < ℓ → 1 ≤ w (j + 1)) (hc0 : c 0 = 0) (hc1 : c 1 = 1)
    (hcR : ∀ j, j < ℓ → c (j + 2) = w (j + 1) * c (j + 1) + c j)
    (hd0 : d (ℓ + 1) = 0) (hd1 : d ℓ = 1)
    (hdL : ∀ j, j < ℓ → d j = w (j + 1) * d (j + 1) + d (j + 2))
    (K : ℕ) (hK : c (ℓ + 1) = K) (hK2 : 2 ≤ K) (r : ZMod K) (hr : r ≠ 0) :
    ∃ j, 1 ≤ j ∧ j ≤ ℓ ∧
      (2 : ℚ) / 3 < (dK K ((c j : ℤ) * (r.val : ℤ)) : ℚ) / ((c j : ℚ) * (d j : ℚ)) := by
  subst hK
  have : NeZero (c (ℓ + 1)) := ⟨by omega⟩
  have cpos := core_c_pos ℓ w c hw hc1 hcR
  have dpos := core_d_pos ℓ w d hw hd1 hdL
  by_contra hcon
  push Not at hcon
  -- step 2: central representatives `X_j = c_j r - s_j K`; by (R) the defect
  -- `n_j = (w_j X_j + X_{j-1} - X_{j+1}) / K` is `s_{j+1} - w_j s_j - s_{j-1}` (see `hX`)
  have hex : ∀ j, ∃ s : ℤ, (dK (c (ℓ + 1)) ((c j : ℤ) * (r.val : ℤ)) : ℤ) =
      |(c j : ℤ) * (r.val : ℤ) - s * (c (ℓ + 1) : ℤ)| := fun j =>
    (dK_isLeast (c (ℓ + 1)) (by omega) _).1
  choose s hs using hex
  set X : ℕ → ℤ := fun j => (c j : ℤ) * (r.val : ℤ) - s j * (c (ℓ + 1) : ℤ) with hXdef
  set n : ℕ → ℤ := fun j => s (j + 1) - w j * s j - s (j - 1) with hndef
  have hX0 : X 0 = 0 := by
    have h := hs 0
    rw [hc0] at h
    simp only [dK, Nat.cast_zero, zero_mul, Int.cast_zero, ZMod.val_zero, Nat.zero_min] at h
    have := abs_eq_zero.1 h.symm
    simp only [hXdef, hc0, Nat.cast_zero, zero_mul]
    exact this
  have hXl : X (ℓ + 1) = 0 := by
    have h := hs (ℓ + 1)
    have hz : ((((c (ℓ + 1) : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ZMod (c (ℓ + 1))) = 0 := by
      push_cast; simp
    rw [dK_eq_dZ, hz] at h
    simp only [dZ, ZMod.val_zero, Nat.zero_min, Nat.cast_zero] at h
    exact abs_eq_zero.1 h.symm
  have hX : ∀ j, j < ℓ →
      X (j + 2) = w (j + 1) * X (j + 1) + X j - (c (ℓ + 1) : ℤ) * n (j + 1) := by
    intro j hj
    have e : (c (j + 2) : ℤ) = w (j + 1) * c (j + 1) + c j := by exact_mod_cast hcR j hj
    simp only [hXdef, hndef, Nat.add_sub_cancel]
    rw [e]; ring
  -- (H)
  have H : ∀ j, 1 ≤ j → j ≤ ℓ → 3 * |X j| ≤ 2 * ((c j : ℤ) * d j) := by
    intro j h1 h2
    have h := hcon j h1 h2
    have hcj : 1 ≤ c j := by
      have := cpos (j - 1) (by omega); rwa [show j - 1 + 1 = j by omega] at this
    have hdj : 1 ≤ d j := dpos j h2
    have hpos : (0 : ℚ) < (c j : ℚ) * (d j : ℚ) := by positivity
    rw [div_le_iff₀ hpos] at h
    have hq : (3 : ℚ) * (dK (c (ℓ + 1)) ((c j : ℤ) * (r.val : ℤ)) : ℚ)
        ≤ 2 * ((c j : ℚ) * d j) := by linarith
    have hz : (3 : ℤ) * (dK (c (ℓ + 1)) ((c j : ℤ) * (r.val : ℤ)) : ℤ)
        ≤ 2 * ((c j : ℤ) * d j) := by exact_mod_cast hq
    rwa [hs j] at hz
  -- `X_1 ≡ r ≢ 0`
  have hX1 : X 1 ≠ 0 := by
    intro h
    apply hr
    have h' : (((r.val : ℤ) - s 1 * (c (ℓ + 1) : ℤ) : ℤ) : ZMod (c (ℓ + 1))) = 0 := by
      have e : (r.val : ℤ) - s 1 * (c (ℓ + 1) : ℤ) = X 1 := by simp [hXdef, hc1]
      rw [e, h, Int.cast_zero]
    push_cast at h'
    simpa using h'
  -- step 3: some defect is nonzero; take the first one
  have hne : ∃ k, k < ℓ ∧ n (k + 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h := (core_lin ℓ w c hc0 hc1 hcR _ X n hX0 hX ℓ le_rfl hall ℓ le_rfl).2
    rw [hXl] at h
    rcases mul_eq_zero.1 h.symm with h0 | h0
    · have : c (ℓ + 1) = 0 := by exact_mod_cast h0
      omega
    · exact hX1 h0
  classical
  obtain ⟨hkl, hnk⟩ := Nat.find_spec hne
  have hmin : ∀ j, j < Nat.find hne → n (j + 1) = 0 := by
    intro j hj
    by_contra h
    exact Nat.find_min hne hj ⟨by omega, h⟩
  rcases lt_or_gt_of_ne hnk with hneg | hposn
  · -- replace `(X, n)` by `(-X, -n)`
    refine core_pos ℓ w c d hw hc0 hc1 hcR hd0 hd1 hdL (fun j => -X j) (fun j => -n j)
      (by simp [hX0]) (by simp [hXl]) ?_ ?_ (Nat.find hne) hkl ?_ ?_
    · intro j hj
      have := hX j hj
      rw [this]; ring
    · intro j h1 h2
      simp only [abs_neg]
      exact H j h1 h2
    · intro j hj
      simp [hmin j hj]
    · omega
  · exact core_pos ℓ w c d hw hc0 hc1 hcR hd0 hd1 hdL X n hX0 hXl hX H (Nat.find hne) hkl hmin
      hposn

end Core

/-! ## Part 3. Proposition A -/

/-- **Proposition A.** For every block word `W` (positive letters) with `K(W) ≥ 2` and every
nonzero `r ∈ ℤ/K`, `v(r) > 2/3`. -/
theorem propA (W : List ℕ) (hW : ∀ a ∈ W, 1 ≤ a) (hK : 2 ≤ contK W)
    (r : ZMod (contK W)) (hr : r ≠ 0) : (2 : ℚ) / 3 < vcost W r := by
  obtain ⟨hw, hc0, hc1, hcR, hd0, hd1, hdL, hcK, hcc, hdd⟩ := link W hW
  obtain ⟨j, hj1, hj2, hj⟩ := core_gap W.length (wseq W) (cseq W) (dseq W) hw hc0 hc1 hcR
    hd0 hd1 hdL (contK W) hcK hK r hr
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [hcc i, hdd i (by omega)] at hj
  refine hj.trans_le ?_
  apply le_foldr_max
  exact List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩

/-- Proposition A for an integer `r` with `r ≢ 0 (mod K)`, in terms of the single terms
`d_K(c_i r)/(c_i c'_i)` (`i` is 0-indexed). -/
theorem propA_int (W : List ℕ) (hW : ∀ a ∈ W, 1 ≤ a) (hK : 2 ≤ contK W)
    (r : ℤ) (hr : ¬ (contK W : ℤ) ∣ r) :
    ∃ i, i < W.length ∧ (2 : ℚ) / 3 <
      (dK (contK W) ((cc W i : ℤ) * r) : ℚ) / ((cc W i : ℚ) * (cc' W i : ℚ)) := by
  have hr' : (r : ZMod (contK W)) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hℓ : 1 ≤ W.length := by
    rcases W with _ | ⟨a, W⟩
    · simp [contK_nil] at hK
    · simp
  obtain ⟨i, hi, he⟩ := (vcost_isGreatest W hℓ (r : ZMod (contK W))).1
  refine ⟨i, hi, ?_⟩
  rw [← vterm_lift W (by omega) _ r rfl i, ← he]
  exact propA W hW hK _ hr'

/-! ## Part 4. R7-T1 (step 9) -/

/-- Step 9, `K(W) ≥ 2`: `m*(W) > 2/3`. -/
theorem mstar_gt (W : List ℕ) (hW : ∀ a ∈ W, 1 ≤ a) (hK : 2 ≤ contK W) :
    (2 : ℝ) / 3 < mstar W := by
  obtain ⟨⟨r, hr, he⟩, -⟩ := mstar_isLeast W hK
  rw [he]
  have := propA W hW hK r hr
  calc (2 : ℝ) / 3 = (((2 : ℚ) / 3 : ℚ) : ℝ) := by norm_num
    _ < _ := by exact_mod_cast this

/-- What the proof gives, word by word: `ν(W) > 2/3`, for both readings of `ν`.
This does **not** bound the infimum over all words away from `2/3`. -/
theorem main_strict (W : List ℕ) (hW : ∀ a ∈ W, 1 ≤ a) :
    (2 : ℝ) / 3 < nu W ∧ (2 : ℝ) / 3 < nuSimple W := by
  have hK1 := contK_pos W hW
  rcases Nat.lt_or_ge (contK W) 2 with h | h
  · obtain ⟨-, h1, -, h2⟩ := cor2_K_eq_one W (by omega)
    rw [h1, h2]; norm_num
  · obtain ⟨-, h1, -, h2⟩ := cor2_K_ge_two W hW h
    have := mstar_gt W hW h
    rw [h1, h2]
    exact ⟨lt_min (by norm_num) this, lt_min (by norm_num) this⟩

/-- **R7-T1** (statement of PLAN_GRAPH §R7.3, closed-walk reading of `ν`): `ν(W) ≥ 2/3` for
every finite word `W` of positive integers (the empty word included). -/
theorem main (W : List ℕ) (hW : ∀ a ∈ W, 1 ≤ a) : (2 : ℝ) / 3 ≤ nu W :=
  (main_strict W hW).1.le

/-- **R7-T1**, simple-cycle reading of `ν`. -/
theorem main_simple (W : List ℕ) (hW : ∀ a ∈ W, 1 ≤ a) : (2 : ℝ) / 3 ≤ nuSimple W :=
  (main_strict W hW).2.le

/-- The equivalence in the statement of R7-T1. It is proved from R6-S7, Corollary 2, only
(not from `propA`), and holds for any threshold `t ≤ 1`. -/
theorem nu_ge_iff_mstar_ge (t : ℝ) (ht : t ≤ 1) :
    (∀ W : List ℕ, (∀ a ∈ W, 1 ≤ a) → t ≤ nu W) ↔
    (∀ W : List ℕ, (∀ a ∈ W, 1 ≤ a) → 2 ≤ contK W → t ≤ mstar W) := by
  constructor
  · intro h W hW hK
    have := h W hW
    rw [(cor2_K_ge_two W hW hK).2.1] at this
    exact this.trans (min_le_right _ _)
  · intro h W hW
    have hK1 := contK_pos W hW
    rcases Nat.lt_or_ge (contK W) 2 with hK | hK
    · rw [(cor2_K_eq_one W (by omega)).2.1]; exact ht
    · rw [(cor2_K_ge_two W hW hK).2.1]; exact le_min ht (h W hW hK)

/-- The equivalence sentence of R7-T1 at the threshold `2/3`. -/
theorem main_iff_mstar :
    (∀ W : List ℕ, (∀ a ∈ W, 1 ≤ a) → (2 : ℝ) / 3 ≤ nu W) ↔
    (∀ W : List ℕ, (∀ a ∈ W, 1 ≤ a) → 2 ≤ contK W → (2 : ℝ) / 3 ≤ mstar W) :=
  nu_ge_iff_mstar_ge _ (by norm_num)

/-- `2/3` is a lower bound of `{ν(W)}` over all finite words of positive integers. (So the
infimum is at least `2/3`; nothing more is claimed about it.) -/
theorem two_thirds_mem_lowerBounds :
    (2 : ℝ) / 3 ∈ lowerBounds {x : ℝ | ∃ W : List ℕ, (∀ a ∈ W, 1 ≤ a) ∧ x = nu W} := by
  rintro x ⟨W, hW, rfl⟩
  exact main W hW

/-! ## Part 5. Sanity: the hypotheses of Proposition A are satisfiable -/

/-- Proposition A applied to `W = (5,1,1,1,5)`, `r = 12` (where `v(r) = 12/17`, see
`R6S7.sanity_extremal`): all hypotheses hold together. -/
theorem sanity_propA_instance :
    (∀ a ∈ ([5, 1, 1, 1, 5] : List ℕ), 1 ≤ a) ∧ 2 ≤ contK [5, 1, 1, 1, 5] ∧
    (12 : ZMod (contK [5, 1, 1, 1, 5])) ≠ 0 ∧ (2 : ℚ) / 3 < vcost [5, 1, 1, 1, 5] 12 :=
  have h1 : ∀ a ∈ ([5, 1, 1, 1, 5] : List ℕ), 1 ≤ a := by decide
  have h2 : 2 ≤ contK [5, 1, 1, 1, 5] := by decide
  have h3 : (12 : ZMod (contK [5, 1, 1, 1, 5])) ≠ 0 := by decide
  ⟨h1, h2, h3, propA _ h1 h2 12 h3⟩

/-- The empty word is covered by R7-T1. -/
theorem sanity_empty_word : (2 : ℝ) / 3 ≤ nu [] := main [] (by simp)

end R7T1

#print axioms R7T1.local_cert
#print axioms R7T1.core_pos
#print axioms R7T1.core_gap
#print axioms R7T1.propA
#print axioms R7T1.propA_int
#print axioms R7T1.mstar_gt
#print axioms R7T1.main_strict
#print axioms R7T1.main
#print axioms R7T1.main_simple
#print axioms R7T1.nu_ge_iff_mstar_ge
#print axioms R7T1.main_iff_mstar
#print axioms R7T1.two_thirds_mem_lowerBounds
#print axioms R7T1.sanity_propA_instance
#print axioms R7T1.sanity_empty_word
