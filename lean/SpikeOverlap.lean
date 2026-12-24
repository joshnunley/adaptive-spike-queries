import SpikeLinear

/-! # The overlap of the linear estimate on a good event -/

set_option linter.unusedSectionVars false

open Module
open scoped RealInnerProductSpace

namespace AdaptiveSpike

variable {d : ℕ}

/-- Two vectors at distance `e`: the squared norms differ by little. -/
lemma sq_close {E : Type*} [NormedAddCommGroup E] {q p : E} {e m : ℝ} (h1 : ‖q - p‖ ≤ e) (h2 : ‖p‖ ≤ m)
    (he : 0 ≤ e) : |‖q‖ ^ 2 - ‖p‖ ^ 2| ≤ e * (2 * m + e) := by
  have h3 := abs_norm_sub_norm_le q p
  have h4 : |‖q‖ - ‖p‖| ≤ e := h3.trans h1
  have h5 : ‖q‖ ≤ m + e := by linarith [(abs_le.1 h4).2]
  rw [show ‖q‖ ^ 2 - ‖p‖ ^ 2 = (‖q‖ - ‖p‖) * (‖q‖ + ‖p‖) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖q‖ + ‖p‖)]
  exact mul_le_mul h4 (by linarith) (by positivity) he

namespace Filt

variable {l y D : ℝ} {T : ℕ} {S : Vec d →ₗ[ℝ] Vec d} {v u : Vec d} {xv xu f : ℕ → Vec d}
  (h : Filt l y D T S v u xv xu f)
include h

lemma amp_le : |disc l S v u T * gsum l T| ≤ y ^ 9 * l ^ T := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  have h1 := h.disc_le le_rfl
  have h2 := h.gsum_le.1
  have h3 : 0 ≤ gsum l T := (by positivity : (0:ℝ) ≤ (l ^ T) ^ 2).trans h.gsum_le.2
  rw [abs_mul, abs_of_nonneg h3]
  calc _ ≤ y ^ 6 / D * y * (y * (l ^ T) ^ 2) := by gcongr
    _ = y ^ 8 / D * l ^ T * l ^ T := by ring
    _ ≤ y ^ 8 / D * l ^ T * (y * D) := by gcongr; exact h.lT
    _ = _ := by field_simp

/-- The model of the estimate. -/
lemma model_norm : |‖linear l xu T + (disc l S v u T * gsum l T) • cone l xv (T + 1)‖ ^ 2
    - (gsum l T + (disc l S v u T * gsum l T) ^ 2 * ‖cone l xv (T + 1)‖ ^ 2)| ≤ y ^ 18 / D * (l ^ T) ^ 2 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  set M := disc l S v u T * gsum l T with hM
  have h1 := h.amp_le
  have h2 := h.linear_cone
  have e : ‖linear l xu T + M • cone l xv (T + 1)‖ ^ 2
      - (gsum l T + M ^ 2 * ‖cone l xv (T + 1)‖ ^ 2) = 2 * M * ⟪linear l xu T, cone l xv (T + 1)⟫ := by
    rw [norm_add_sq_real, h.norm_linear, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  rw [e, abs_mul, abs_mul, abs_two]
  calc _ ≤ 2 * (y ^ 9 * l ^ T) * (4 * (y ^ 6 / D) * (y ^ 2 * l ^ T)) := by gcongr
    _ = 8 * (y ^ 17 / D * (l ^ T) ^ 2) := by ring
    _ ≤ y * (y ^ 17 / D * (l ^ T) ^ 2) := by gcongr; linarith [h.y10]
    _ = _ := by ring

lemma model_size : ‖linear l xu T + (disc l S v u T * gsum l T) • cone l xv (T + 1)‖ ≤ y ^ 11 * l ^ T := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  obtain ⟨t1, t2⟩ := h.top_facts
  have h1 := h.amp_le
  have h2 : ‖linear l xu T‖ ≤ y * l ^ T := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [h.norm_linear, mul_pow]
    refine h.gsum_le.1.trans ?_
    gcongr
    exact le_self_pow₀ b2 (by norm_num)
  have h3 : ‖cone l xv (T + 1)‖ ≤ y :=
    (abs_le_of_sq_le_sq' (h.norm_cone.trans t2) b1.le).2
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc _ ≤ y * l ^ T + y ^ 9 * l ^ T * y := by gcongr
    _ = (y + y ^ 10) * l ^ T := by ring
    _ ≤ y ^ 11 * l ^ T := by
        gcongr
        have h5 : y ≤ y ^ 10 := le_self_pow₀ b2 (by norm_num)
        have h6 : y ^ 11 = y * y ^ 10 := by ring
        nlinarith [h.y10]

/-- The size of the linear estimate. -/
lemma linear_norm : |‖linear l f T‖ ^ 2 - (gsum l T + (disc l S v u T * gsum l T) ^ 2 * ‖cone l xv (T + 1)‖ ^ 2)|
    ≤ y ^ 37 / D * (l ^ T) ^ 2 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  have hL : 0 < l ^ T := by positivity
  have hclose := h.linear_close
  have hmodel := h.model_norm
  have hsize := h.model_size
  set q := linear l f T
  set P := linear l xu T
  set V := cone l xv (T + 1)
  set M := disc l S v u T * gsum l T with hM
  set L := l ^ T
  set κ := y ^ 24 / D with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := h.small (by norm_num)
  have hq2 : |‖q‖ ^ 2 - ‖P + M • V‖ ^ 2| ≤ y ^ 36 / D * L ^ 2 := by
    refine (sq_close hclose hsize (by positivity)).trans ?_
    calc _ ≤ κ * L * (2 * (y ^ 11 * L) + 1 * L) := by gcongr
      _ = κ * (2 * y ^ 11 + 1) * L ^ 2 := by ring
      _ ≤ κ * y ^ 12 * L ^ 2 := by
          gcongr
          have h5 : 1 ≤ y ^ 11 := one_le_pow₀ b2
          have h6 : y ^ 12 = y * y ^ 11 := by ring
          nlinarith [h.y10]
      _ = _ := by rw [hκ]; ring
  have hsum : y ^ 36 / D * L ^ 2 + y ^ 18 / D * L ^ 2 ≤ y ^ 37 / D * L ^ 2 := by
    rw [← add_mul]
    gcongr
    have h0 : y ^ 18 / D ≤ y ^ 36 / D := by gcongr; norm_num
    calc y ^ 36 / D + y ^ 18 / D ≤ y ^ 36 / D + y ^ 36 / D := by linarith
      _ = 2 * (y ^ 36 / D) := by ring
      _ ≤ y * (y ^ 36 / D) := by gcongr; linarith [h.y10]
      _ = _ := by ring
  have e : ‖q‖ ^ 2 - (gsum l T + M ^ 2 * ‖V‖ ^ 2) = (‖q‖ ^ 2 - ‖P + M • V‖ ^ 2)
      + (‖P + M • V‖ ^ 2 - (gsum l T + M ^ 2 * ‖V‖ ^ 2)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

lemma linear_large : (l ^ T) ^ 2 / 2 ≤ ‖linear l f T‖ ^ 2 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  have h1 := (abs_le.1 h.linear_norm).1
  have h3 : 0 ≤ (disc l S v u T * gsum l T) ^ 2 * ‖cone l xv (T + 1)‖ ^ 2 := by positivity
  have h4 := h.gsum_le.2
  have h5 : y ^ 37 / D ≤ 1 / 2 := by
    have h6 := h.small (n := 38) (by norm_num)
    have h7 : y * (y ^ 37 / D) = y ^ 38 / D := by ring
    have h8 : 0 < y ^ 37 / D := by positivity
    nlinarith [h.y10]
  have h9 : y ^ 37 / D * (l ^ T) ^ 2 ≤ 1 / 2 * (l ^ T) ^ 2 := by gcongr
  linarith

/-- **The overlap of the linear estimate.** -/
theorem overlap : linear l f T ≠ 0 ∧ (wval (top l) (top l ^ 2 * (disc l S v u T ^ 2 * gsum l T)) - y ^ 40 / D)
    * ‖linear l f T‖ ^ 2 ≤ ⟪linear l f T, v⟫ ^ 2 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  obtain ⟨t1, t2⟩ := h.top_facts
  have hL : 0 < l ^ T := by positivity
  have hA : 0 < gsum l T := lt_of_lt_of_le (by positivity) h.gsum_le.2
  have hclose := h.linear_close
  have hnorm := h.linear_norm
  have hamp := h.amp_le
  have hcone := h.norm_cone
  have hin := h.linear_inner
  set q := linear l f T
  set P := linear l xu T
  set V := cone l xv (T + 1)
  set M := disc l S v u T * gsum l T with hM
  set L := l ^ T
  set κ := y ^ 24 / D with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := h.small (by norm_num)
  have p : ∀ m n : ℕ, m ≤ n → y ^ m / D ≤ y ^ n / D := fun m n hmn => by gcongr
  have hN : ‖q‖ ^ 2 ≤ gsum l T + M ^ 2 / top l + y ^ 37 / D * L ^ 2 := by
    have h1 := (abs_le.1 hnorm).2
    have h3 : M ^ 2 * ‖V‖ ^ 2 ≤ M ^ 2 / top l := by
      rw [div_eq_mul_one_div]; gcongr
    linarith
  have hN0 : L ^ 2 / 2 ≤ ‖q‖ ^ 2 := h.linear_large
  have hO : M ^ 2 - y ^ 37 / D * L ^ 2 ≤ ⟪q, v⟫ ^ 2 := by
    have e : ⟪q, v⟫ - M = ⟪q - (P + M • V), v⟫ + ⟪P, v⟫ := by
      rw [inner_sub_left, inner_add_left, inner_smul_left, h.cone_inner]
      simp only [conj_trivial, mul_one]; ring
    have h1 : |⟪q, v⟫ - M| ≤ 2 * κ * L := by
      rw [e]
      have h2 : |⟪q - (P + M • V), v⟫| ≤ κ * L := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [h.nv, mul_one]; exact hclose
      have h3 : 4 * (y ^ 6 / D) * (y * L) ≤ κ * L := by
        calc _ = 4 * (y ^ 7 / D * L) := by ring
          _ ≤ y * (y ^ 7 / D * L) := by gcongr; linarith [h.y10]
          _ = y ^ 8 / D * L := by ring
          _ ≤ _ := by rw [hκ]; exact mul_le_mul_of_nonneg_right (p _ _ (by norm_num)) hL.le
      refine (abs_add_le _ _).trans ?_
      linarith
    have h4 : M ^ 2 - 2 * |M| * |⟪q, v⟫ - M| ≤ ⟪q, v⟫ ^ 2 := by
      have h5 : ⟪q, v⟫ ^ 2 = M ^ 2 + 2 * (M * (⟪q, v⟫ - M)) + (⟪q, v⟫ - M) ^ 2 := by ring
      have h6 := neg_abs_le (M * (⟪q, v⟫ - M))
      rw [abs_mul] at h6
      nlinarith [sq_nonneg (⟪q, v⟫ - M)]
    have h7 : 2 * |M| * |⟪q, v⟫ - M| ≤ y ^ 37 / D * L ^ 2 := by
      calc _ ≤ 2 * (y ^ 9 * L) * (2 * κ * L) := by gcongr
        _ = 4 * (y ^ 33 / D * L ^ 2) := by rw [hκ]; ring
        _ ≤ y * (y ^ 33 / D * L ^ 2) := by gcongr; linarith [h.y10]
        _ = y ^ 34 / D * L ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (p _ _ (by norm_num)) (by positivity)
    linarith
  have key := ratio_core t1 (top_le_one b3) hA (by positivity : 0 ≤ y ^ 37 / D) (by positivity : 0 ≤ y ^ 37 / D)
    rfl hN hO hN0
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, norm_zero] at hN0
    have : 0 < L ^ 2 := by positivity
    linarith
  · refine le_trans ?_ key
    gcongr
    calc 2 * (y ^ 37 / D + y ^ 37 / D) = 4 * (y ^ 37 / D) := by ring
      _ ≤ y * (y ^ 37 / D) := by gcongr; linarith [h.y10]
      _ = y ^ 38 / D := by ring
      _ ≤ _ := p _ _ (by norm_num)

end Filt

end AdaptiveSpike
