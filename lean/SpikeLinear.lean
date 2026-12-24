import SpikeFilter

/-! # The overlap of the linear estimate: deterministic part -/

set_option linter.unusedSectionVars false

open Module
open scoped RealInnerProductSpace

namespace AdaptiveSpike

variable {d : ℕ}

/-- The discounted sum of the directions of the spike. -/
noncomputable def cone (l : ℝ) (xv : ℕ → Vec d) (k : ℕ) : Vec d := ∑ i ∈ Finset.range k, (1 / l) ^ i • xv i

/-- The sum of the powers of `l²`. -/
noncomputable def gsum (l : ℝ) (T : ℕ) : ℝ := ∑ j ∈ Finset.range (T + 1), (l ^ 2) ^ j

/-- The linear estimate before normalization. -/
noncomputable def linear (l : ℝ) (f : ℕ → Vec d) (T : ℕ) : Vec d := ∑ j ∈ Finset.range (T + 1), l ^ j • f j

lemma cone_reflect {l : ℝ} (hl : 0 < l) (xv : ℕ → Vec d) (j : ℕ) :
    ∑ i ∈ Finset.range j, (l * l ^ i) • xv (j - 1 - i) = l ^ j • cone l xv j := by
  rw [cone, Finset.smul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [smul_smul, show j - 1 - (j - 1 - i) = i by omega]
  congr 1
  obtain ⟨m, hm⟩ : ∃ m, j = i + 1 + m := ⟨j - i - 1, by omega⟩
  rw [show j - 1 - i = m by omega, hm, one_div, inv_pow]
  field_simp; ring

namespace Filt

variable {l y D : ℝ} {T : ℕ} {S : Vec d →ₗ[ℝ] Vec d} {v u : Vec d} {xv xu f : ℕ → Vec d}
  (h : Filt l y D T S v u xv xu f)
include h

lemma cone_diff {j : ℕ} (hj : j ≤ T) : l ^ j * ‖cone l xv (T + 1) - cone l xv j‖ ≤ y := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  have e : cone l xv (T + 1) - cone l xv j = ∑ m ∈ Finset.Ico j (T + 1), (1 / l) ^ m • xv m :=
    (Finset.sum_Ico_eq_sub _ (by omega)).symm
  rw [e]
  have e1 : ∀ m ∈ Finset.Ico j (T + 1), ‖(1 / l) ^ m • xv m‖ ≤ (1 / l) ^ j := by
    intro m hm
    have hm := Finset.mem_Ico.1 hm
    rw [norm_smul, h.ov.norm (by omega), mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact pow_le_pow_of_le_one (by positivity) (by rw [div_le_one b3]; exact h.l1.le) (by omega)
  calc _ ≤ l ^ j * (((T + 1 - j : ℕ) : ℝ) * (1 / l) ^ j) := by
        gcongr
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum e1).trans_eq ?_)
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ = ((T + 1 - j : ℕ) : ℝ) * (l * (1 / l)) ^ j := by rw [mul_pow]; ring
    _ ≤ y := by
        rw [mul_one_div_cancel b3.ne', one_pow, mul_one]
        have h3 : ((T + 1 - j : ℕ) : ℝ) ≤ (T + 1 : ℕ) := by exact_mod_cast (by omega : T + 1 - j ≤ T + 1)
        push_cast at h3
        linarith [h.Ty]

lemma sum_pow : ∑ j ∈ Finset.range (T + 1), l ^ j ≤ y * l ^ T := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  refine (Finset.sum_le_sum fun j hj => h.pow_le (by have := Finset.mem_range.1 hj; omega)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  gcongr
  push_cast; exact h.Ty

/-- **The linear estimate is almost a combination of two orthogonal vectors.** -/
lemma linear_close : ‖linear l f T - (linear l xu T + (disc l S v u T * gsum l T) • cone l xv (T + 1))‖
    ≤ y ^ 24 / D * l ^ T := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  set ν := y ^ 6 / D with hν
  set G := disc l S v u T with hG
  have hG1 : |G| ≤ ν * y := h.disc_le le_rfl
  have e0 : (G * gsum l T) • cone l xv (T + 1) = ∑ j ∈ Finset.range (T + 1), (G * (l ^ 2) ^ j) • cone l xv (T + 1) := by
    rw [gsum, Finset.mul_sum, Finset.sum_smul]
  have e1 : linear l f T - (linear l xu T + (G * gsum l T) • cone l xv (T + 1))
      = ∑ j ∈ Finset.range (T + 1), (l ^ j • (f j - (xu j + ∑ i ∈ Finset.range j, (l * (l ^ i * G)) • xv (j - 1 - i)))
          - (G * (l ^ 2) ^ j) • (cone l xv (T + 1) - cone l xv j)) := by
    rw [e0, linear, linear, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e2 : ∑ i ∈ Finset.range j, (l * (l ^ i * G)) • xv (j - 1 - i) = (G * l ^ j) • cone l xv j := by
      rw [mul_smul, ← cone_reflect b3, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]; congr 1; ring
    have e3 : l ^ j * (G * l ^ j) = G * (l ^ 2) ^ j := by ring
    rw [e2, smul_sub, smul_add, smul_smul, e3, smul_sub]; abel
  have e4 : ∀ j ∈ Finset.range (T + 1), ‖l ^ j • (f j - (xu j + ∑ i ∈ Finset.range j,
      (l * (l ^ i * G)) • xv (j - 1 - i))) - (G * (l ^ 2) ^ j) • (cone l xv (T + 1) - cone l xv j)‖
        ≤ ν * (y ^ 16 + y ^ 2) * l ^ j := by
    intro j hj
    have hj : j ≤ T := by have := Finset.mem_range.1 hj; omega
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos b3 j),
      abs_of_pos (pow_pos (pow_pos b3 2) j)]
    calc _ = l ^ j * ‖f j - (xu j + ∑ i ∈ Finset.range j, (l * (l ^ i * G)) • xv (j - 1 - i))‖
          + |G| * l ^ j * (l ^ j * ‖cone l xv (T + 1) - cone l xv j‖) := by ring
      _ ≤ l ^ j * (ν * y ^ 16) + ν * y * l ^ j * y := by
          gcongr
          · exact h.iterate_close hj
          · exact h.cone_diff hj
      _ = _ := by ring
  rw [e1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum e4).trans ?_)
  rw [← Finset.mul_sum]
  calc _ ≤ ν * (y ^ 16 + y ^ 2) * (y * l ^ T) := by gcongr; exact h.sum_pow
    _ = ν * (y ^ 17 + y ^ 3) * l ^ T := by ring
    _ ≤ ν * y ^ 18 * l ^ T := by
        gcongr
        have h7 : y ^ 3 ≤ y ^ 17 := pow_le_pow_right₀ b2 (by norm_num)
        have h8 : y ^ 18 = y * y ^ 17 := by ring
        have h9 : 0 < y ^ 17 := by positivity
        nlinarith [h.y10]
    _ = _ := by rw [hν]; ring

end Filt

/-- The final comparison, for real numbers: `P` and `M` are the parts of the estimate, `e` the error. -/
lemma ratio_core {R A g p L N O κ₁ κ₂ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hA : 0 < A)
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hp : p = wval R (R ^ 2 * (g ^ 2 * A)))
    (hN : N ≤ A + (g * A) ^ 2 / R + κ₁ * L ^ 2) (hO : (g * A) ^ 2 - κ₂ * L ^ 2 ≤ O)
    (hN0 : L ^ 2 / 2 ≤ N) : (p - 2 * (κ₁ + κ₂)) * N ≤ O := by
  have h1 : p = R * (g ^ 2 * A) / (R + g ^ 2 * A) := by
    rw [hp, wval]
    have h2 : 0 < R + g ^ 2 * A := by positivity
    field_simp
  have h2 : 0 < R + g ^ 2 * A := by positivity
  have h3 : p * (A + (g * A) ^ 2 / R) = (g * A) ^ 2 := by rw [h1]; field_simp
  have h4 : p ≤ 1 := by
    rw [h1, div_le_one h2]
    have : 0 ≤ g ^ 2 * A := by positivity
    nlinarith
  have h5 : 0 ≤ p := by rw [h1]; positivity
  have h6 : p * N ≤ (g * A) ^ 2 + κ₁ * L ^ 2 := by
    calc p * N ≤ p * (A + (g * A) ^ 2 / R + κ₁ * L ^ 2) := by gcongr
      _ = (g * A) ^ 2 + p * (κ₁ * L ^ 2) := by rw [mul_add, h3]
      _ ≤ (g * A) ^ 2 + 1 * (κ₁ * L ^ 2) := by gcongr
      _ = _ := by rw [one_mul]
  have h7 : (κ₁ + κ₂) * L ^ 2 ≤ 2 * (κ₁ + κ₂) * N := by nlinarith
  linarith

lemma top_le_one {l : ℝ} (hl : 0 < l) : top l ≤ 1 := by
  rw [top, div_le_one (by positivity)]; linarith

namespace Filt

variable {l y D : ℝ} {T : ℕ} {S : Vec d →ₗ[ℝ] Vec d} {v u : Vec d} {xv xu f : ℕ → Vec d}
  (h : Filt l y D T S v u xv xu f)
include h

lemma top_facts : 0 < top l ∧ 1 / top l ≤ y ^ 2 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  have h1 : 1 < l ^ 2 := by nlinarith [h.l1]
  refine ⟨top_pos h1, ?_⟩
  have h2 : 1 / top l = 1 / (l - 1) * (l * (l / (l + 1))) := by
    rw [top, one_div_div, show l ^ 2 - 1 = (l - 1) * (l + 1) by ring]; field_simp
  have h3 : l / (l + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  rw [h2]
  calc _ ≤ y * (y * 1) := by gcongr; exact h.gap; exact h.ly
    _ = _ := by ring

lemma norm_linear : ‖linear l xu T‖ ^ 2 = gsum l T := by
  rw [linear, ← real_inner_self_eq_norm_sq, sum_inner, gsum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [inner_smul_left, h.ou.inner_sum (Finset.mem_range.1 hj)]
  simp only [conj_trivial]; ring

lemma norm_cone : ‖cone l xv (T + 1)‖ ^ 2 ≤ 1 / top l := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  have h1 : 1 < l ^ 2 := by nlinarith [h.l1]
  have h0 : 0 < l ^ 2 := by positivity
  have h2 : ‖cone l xv (T + 1)‖ ^ 2 = ∑ i ∈ Finset.range (T + 1), (1 / l ^ 2) ^ i := by
    rw [cone, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inner_smul_left, h.ov.inner_sum (Finset.mem_range.1 hj)]
    simp only [conj_trivial]
    rw [← mul_pow]; congr 1; field_simp
  have h3 : 1 / l ^ 2 < 1 := by rw [div_lt_one h0]; exact h1
  have h4 : top l = 1 - 1 / l ^ 2 := by rw [top]; field_simp
  rw [h2, h4, one_div (1 - 1 / l ^ 2), ← tsum_geometric_of_lt_one (by positivity) h3]
  exact (summable_geometric_of_lt_one (by positivity) h3).sum_le_tsum _ fun _ _ => by positivity

lemma cone_inner : ⟪cone l xv (T + 1), v⟫ = 1 := by
  rw [cone, sum_inner, Finset.sum_eq_single 0]
  · rw [inner_smul_left, h.x0, real_inner_self_eq_norm_sq, h.nv]; simp
  · intro i hi h0
    rw [inner_smul_left, ← h.x0, h.ov.ne (Finset.mem_range.1 hi) (by omega) h0, mul_zero]
  · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0

lemma gsum_le : gsum l T ≤ y * (l ^ T) ^ 2 ∧ (l ^ T) ^ 2 ≤ gsum l T := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  constructor
  · rw [gsum]
    have e : ∀ j ∈ Finset.range (T + 1), (l ^ 2) ^ j ≤ (l ^ T) ^ 2 := fun j hj => by
      have hj := Finset.mem_range.1 hj
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (h.pow_le (by omega)) 2
    refine (Finset.sum_le_sum e).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    gcongr
    push_cast; exact h.Ty
  · have e : (l ^ T) ^ 2 = (l ^ 2) ^ T := by ring
    rw [e, gsum]
    exact Finset.single_le_sum (f := fun j => (l ^ 2) ^ j) (fun j _ => by positivity)
      (Finset.mem_range.2 (by omega))

lemma inner_basis {j i : ℕ} (hj : j ≤ T) (hi : i ≤ T) : |⟪xu j, xv i⟫| ≤ 4 * (y ^ 6 / D) := by
  have h1 := h.hw j hj
  have h2 := h.hz i hi
  have h3 := h.hc j hj i hi
  have h4 : ‖xu j‖ = 1 := h.ou.norm (by omega)
  have h5 : ‖xv i‖ = 1 := h.ov.norm (by omega)
  have h6 := h.small (n := 6) (by norm_num)
  have e : ⟪xu j, xv i⟫ = ⟪wave S j u, wave S i v⟫ - ⟪wave S j u - xu j, wave S i v⟫
      - ⟪xu j, wave S i v - xv i⟫ := by rw [inner_sub_left, inner_sub_right]; ring
  have h7 : ‖wave S i v‖ ≤ 2 := by
    calc _ = ‖(wave S i v - xv i) + xv i‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have h8 : |⟪wave S j u - xu j, wave S i v⟫| ≤ y ^ 6 / D * 2 :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h7 (norm_nonneg _) h.pos.2.2.2.2.2.le)
  have h9 : |⟪xu j, wave S i v - xv i⟫| ≤ y ^ 6 / D := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [h4, one_mul]; exact h2
  rw [e]
  refine (abs_sub _ _).trans ?_
  have h10 := abs_sub ⟪wave S j u, wave S i v⟫ ⟪wave S j u - xu j, wave S i v⟫
  linarith

lemma linear_inner : |⟪linear l xu T, v⟫| ≤ 4 * (y ^ 6 / D) * (y * l ^ T) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  rw [linear, sum_inner]
  have e : ∀ j ∈ Finset.range (T + 1), |⟪l ^ j • xu j, v⟫| ≤ 4 * (y ^ 6 / D) * l ^ j := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have h1 := h.inner_basis (show j ≤ T by omega) (Nat.zero_le T)
    rw [h.x0] at h1
    rw [inner_smul_left, abs_mul]
    simp only [conj_trivial]
    rw [abs_of_pos (pow_pos b3 j), mul_comm]
    gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum e).trans ?_)
  rw [← Finset.mul_sum]
  gcongr
  exact h.sum_pow

lemma linear_cone : |⟪linear l xu T, cone l xv (T + 1)⟫| ≤ 4 * (y ^ 6 / D) * (y ^ 2 * l ^ T) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  rw [cone, inner_sum]
  have e : ∀ i ∈ Finset.range (T + 1), |⟪linear l xu T, (1 / l) ^ i • xv i⟫| ≤ 4 * (y ^ 6 / D) * (y * l ^ T) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [inner_smul_right, abs_mul, abs_of_pos (by positivity : 0 < (1 / l) ^ i)]
    have h1 : (1 / l) ^ i ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one b3]; exact h.l1.le)
    refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ?_
    rw [linear, sum_inner]
    have e : ∀ j ∈ Finset.range (T + 1), |⟪l ^ j • xu j, xv i⟫| ≤ 4 * (y ^ 6 / D) * l ^ j := fun j hj => by
      have hj := Finset.mem_range.1 hj
      have h1 := h.inner_basis (show j ≤ T by omega) (show i ≤ T by omega)
      rw [inner_smul_left, abs_mul]
      simp only [conj_trivial]
      rw [abs_of_pos (pow_pos b3 j), mul_comm]
      gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum e).trans ?_)
    rw [← Finset.mul_sum]
    gcongr
    exact h.sum_pow
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum e).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc _ ≤ y * (4 * (y ^ 6 / D) * (y * l ^ T)) := by gcongr; push_cast; exact h.Ty
    _ = _ := by ring

end Filt

end AdaptiveSpike
