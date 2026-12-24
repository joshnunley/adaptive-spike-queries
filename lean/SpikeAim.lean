import SpikeGood

/-! # When the linear estimate exceeds a level -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The direction that the uniform start is compared with. It depends on the spike and the noise only. -/
noncomputable def aim (l : ℝ) (T : ℕ) (v : Vec d) (W : Flat d) : Vec d :=
  ∑ i ∈ Finset.range (T + 1), (1 / l) ^ i • wave (actL W) i v

lemma measurable_wave (v : Vec d) (i : ℕ) : Measurable fun W : Flat d => wave (actL W) i v := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => exact measurable_const
    | 1 => exact Measurable.act' measurable_id measurable_const
    | k + 2 => exact (Measurable.act' measurable_id (ih (k + 1) (by omega))).sub (ih k (by omega))

lemma measurable_aim (l : ℝ) (T : ℕ) (v : Vec d) : Measurable (aim l T v) := by
  unfold aim
  exact Finset.measurable_sum _ fun j _ => (measurable_wave v j).const_smul ((1 / l) ^ j)

lemma disc_aim {W : Flat d} (hW : (actL W).IsSymmetric) (l : ℝ) (T : ℕ) (v u : Vec d) :
    disc l (actL W) v u T = ⟪u, aim l T v W⟫ := by
  rw [disc, aim, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, wave_symm hW]

lemma top_gsum {l : ℝ} (hl : 1 < l) (T : ℕ) : top l * gsum l T = (l ^ 2) ^ T - 1 / l ^ 2 := by
  have h1 : l ^ 2 ≠ 1 := by nlinarith
  have h2 : l ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h1
  have h3 : l ^ 2 ≠ 0 := by positivity
  rw [gsum, geom_sum_eq h1, top, pow_succ]
  field_simp
  ring

lemma cone_gsum {l : ℝ} (hl : 1 < l) {xv : ℕ → Vec d} {T : ℕ} (h : Ortho xv (T + 1)) :
    ‖cone l xv (T + 1)‖ ^ 2 * (l ^ 2) ^ T = gsum l T := by
  have h0 : 0 < l := by linarith
  have h2 : ‖cone l xv (T + 1)‖ ^ 2 = ∑ i ∈ Finset.range (T + 1), (1 / l ^ 2) ^ i := by
    rw [cone, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inner_smul_left, h.inner_sum (Finset.mem_range.1 hj)]
    simp only [conj_trivial]
    rw [← mul_pow]; congr 1; field_simp
  rw [h2, gsum, Finset.sum_mul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  obtain ⟨m, hm⟩ : ∃ m, T = j + m := ⟨T - j, by omega⟩
  rw [show T + 1 - 1 - j = m by omega, hm, pow_add (l ^ 2) j m]
  have h3 : (1 / l ^ 2) ^ m * (l ^ 2) ^ m = 1 := by
    rw [← mul_pow, one_div_mul_cancel (by positivity), one_pow]
  linear_combination (l ^ 2) ^ j * h3

namespace FWin

variable {l ρ y : ℝ} {T : ℕ} (h : FWin l ρ y d T)
include h

lemma tiny {n : ℕ} (hn : n ≤ 190) : y ^ n / √(d : ℝ) ≤ 1 / y ^ 2 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  rw [b4, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ b2 (by omega)

/-- Distance of the direction from the discounted sum of the basis. -/
lemma aim_dist {v : Vec d} (hv : ‖v‖ = 1) {W : Flat d} (hb : Bounded ρ W)
    (h1 : Entries T (2 * y ^ 2 / √d) v W) : ‖aim l T v W - cone l (krylov v W) (T + 1)‖ ≤ y ^ 7 / √d := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have hl0 : 0 < l := by linarith [h.l1]
  have hsd : 0 < √(d : ℝ) := by rw [b4]; positivity
  have e3 : aim l T v W - cone l (krylov v W) (T + 1) = ∑ i ∈ Finset.range (T + 1), (1 / l) ^ i • (wave (actL W) i v - krylov v W i) := by
    rw [aim, cone, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
  have e4 : ∀ i ∈ Finset.range (T + 1), ‖(1 / l) ^ i • (wave (actL W) i v - krylov v W i)‖ ≤ y ^ 6 / √d := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h3 : (1 / l) ^ i ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one hl0]; exact h.l1.le)
    exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans (h.basis_close hv hb h1 (by omega))
  rw [e3]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum e4).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc _ ≤ y * (y ^ 6 / √d) := by gcongr; push_cast; exact h.Ty
    _ = _ := by ring

/-- The size of the direction. -/
lemma aim_size {v : Vec d} (hv : ‖v‖ = 1) {W : Flat d} (hb : Bounded ρ W)
    (h1 : Entries T (2 * y ^ 2 / √d) v W) :
    (1 - 1 / y) * (l ^ 2) ^ T ≤ top l ^ 2 * ‖aim l T v W‖ ^ 2 * gsum l T := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have hl0 : 0 < l := by linarith [h.l1]
  have hsd : 0 < √(d : ℝ) := by rw [b4]; positivity
  have ho : Ortho (krylov v W) (T + 1) := (krylov_ortho v W).mono (by omega)
  have hA : 0 < (l ^ 2) ^ T := by positivity
  have hl2 : 1 < l ^ 2 := by nlinarith [h.l1]
  have hA1 : 1 ≤ (l ^ 2) ^ T := one_le_pow₀ hl2.le
  have ht := top_pos hl2
  have ht1 := top_le_one hl0
  have e1 := top_gsum h.l1 T
  have e2 := cone_gsum h.l1 ho
  set V := cone l (krylov v W) (T + 1) with hV
  have hg : 0 < gsum l T := by
    have h3 : 1 / l ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact hl2
    exact pos_of_mul_pos_right (by rw [e1]; linarith) ht.le
  have hdist : ‖aim l T v W - V‖ ≤ y ^ 7 / √d := h.aim_dist hv hb h1
  have hgy : gsum l T ≤ y * (l ^ 2) ^ T := by
    rw [gsum]
    refine (Finset.sum_le_sum fun j hj => pow_le_pow_right₀ hl2.le
      (show j ≤ T by have := Finset.mem_range.1 hj; omega)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    gcongr; push_cast; exact h.Ty
  have hVy : ‖V‖ ≤ y := by
    refine (abs_le_of_sq_le_sq' ?_ b1.le).2
    have h3 : ‖V‖ ^ 2 * (l ^ 2) ^ T ≤ y * (l ^ 2) ^ T := e2.trans_le hgy
    exact (le_of_mul_le_mul_right h3 hA).trans (le_self_pow₀ b2 two_ne_zero)
  have h4 := (abs_le.1 (sq_close hdist hVy (by positivity))).1
  have h5 : y ^ 7 / √d * (2 * y + y ^ 7 / √d) ≤ y ^ 9 / √d := by
    have h6 := h.tiny (n := 7) (by norm_num)
    have h7 : 1 / y ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ b2
    calc _ ≤ y ^ 7 / √d * y ^ 2 := by gcongr; nlinarith [h.y10]
      _ = _ := by ring
  have h8 : ‖V‖ ^ 2 - y ^ 9 / √d ≤ ‖aim l T v W‖ ^ 2 := by linarith
  -- the main term
  have h9 : top l ^ 2 * ‖V‖ ^ 2 * gsum l T * (l ^ 2) ^ T = ((l ^ 2) ^ T - 1 / l ^ 2) ^ 2 := by
    rw [← e1]; linear_combination top l ^ 2 * gsum l T * e2
  have h10 : (l ^ 2) ^ T - 2 ≤ top l ^ 2 * ‖V‖ ^ 2 * gsum l T := by
    have h11 : 1 / l ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hl2.le
    have h12 : 0 < 1 / l ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hA
    rw [h9]
    nlinarith
  have h13 : 2 ≤ 1 / y ^ 2 * (l ^ 2) ^ T := by
    have h14 : y ^ 399 ≤ (l ^ 2) ^ T := by
      have := h.low
      rw [b3] at this
      refine le_of_mul_le_mul_left ?_ b1
      calc y * y ^ 399 = y ^ 400 := by ring
        _ ≤ _ := this
    calc (2 : ℝ) ≤ y := by linarith [h.y10]
      _ ≤ y ^ 397 := le_self_pow₀ b2 (by norm_num)
      _ = 1 / y ^ 2 * y ^ 399 := by field_simp
      _ ≤ _ := by gcongr
  have h15 : top l ^ 2 * (y ^ 9 / √d) * gsum l T ≤ 1 / y ^ 2 * (l ^ 2) ^ T := by
    calc _ ≤ 1 ^ 2 * (y ^ 9 / √d) * (y * (l ^ 2) ^ T) := by gcongr
      _ = y ^ 10 / √d * (l ^ 2) ^ T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.tiny (n := 10) (by norm_num)) hA.le
  have h16 : top l ^ 2 * (‖V‖ ^ 2 - y ^ 9 / √d) * gsum l T ≤ top l ^ 2 * ‖aim l T v W‖ ^ 2 * gsum l T := by gcongr
  have h17 : 2 * (1 / y ^ 2) ≤ 1 / y := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) b1]; nlinarith [h.y10]
  have h18 : 2 * (1 / y ^ 2) * (l ^ 2) ^ T ≤ 1 / y * (l ^ 2) ^ T := by gcongr
  linarith

/-- **When the start is large enough in the right direction, the estimate exceeds the level.** -/
theorem exceeds {v u : Vec d} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) {W : Flat d} (hb : Bounded ρ W)
    (h1 : Entries T (2 * y ^ 2 / √d) v W) (h2 : Entries T (2 * y ^ 2 / √d) u W)
    (h3 : ∀ j ≤ T, ∀ k ≤ T, |⟪u, wave (actL W) j (wave (actL W) k v)⟫| ≤ y ^ 6 / √d)
    {η κ s : ℝ} (hη : 0 < η) (hηR : η < top l) (hκ : 0 < κ) (hκy : κ * (1 + 1 / y) ≤ 1 - 1 / y)
    (hs : s ^ 2 * (κ ^ 2 * (l ^ 2) ^ T) = lev (top l) η * d)
    (hη' : η + 1 / y < wval (top l) (lev (top l) η / κ))
    (hlarge : s ^ 2 * ‖aim l T v W‖ ^ 2 ≤ (1 + y / √d) * (d * ⟪u, aim l T v W⟫ ^ 2)) :
    linear l (fun j => wave (actL (W + l • tens v v)) j u) T ≠ 0 ∧
      η < ⟪unitize (linear l (fun j => wave (actL (W + l • tens v v)) j u) T), v⟫ ^ 2 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have hdr : (0 : ℝ) < d := by exact_mod_cast b5
  obtain ⟨k1, k2⟩ := (h.filt hv hu hb h1 h2 h3).overlap
  refine ⟨k1, ?_⟩
  have hsize := h.aim_size hv hb h1
  rw [disc_aim hb.1] at k2
  set g := aim l T v W
  set q := linear l (fun j => wave (actL (W + l • tens v v)) j u) T
  set G := ⟪u, g⟫
  have hl0 : 0 < l := by linarith [h.l1]
  have hA : 0 < (l ^ 2) ^ T := by positivity
  have ht := top_pos (show 1 < l ^ 2 by nlinarith [h.l1])
  have hL := lev_pos hη hηR
  set Λ := lev (top l) η
  have hg : 0 ≤ gsum l T := by unfold gsum; positivity
  have h1y : 0 < 1 - 1 / y := by
    have : 0 < κ * (1 + 1 / y) := by positivity
    linarith
  have h4 : 1 + y / √d ≤ 1 + 1 / y := by
    have h5 := h.tiny (n := 1) (by norm_num)
    rw [pow_one] at h5
    have h6 : 1 / y ^ 2 ≤ 1 / y := by gcongr; exact le_self_pow₀ b2 two_ne_zero
    linarith
  have h7 : Λ * d * ‖g‖ ^ 2 ≤ κ ^ 2 * (l ^ 2) ^ T * ((1 + 1 / y) * (d * G ^ 2)) := by
    rw [← hs]
    calc s ^ 2 * (κ ^ 2 * (l ^ 2) ^ T) * ‖g‖ ^ 2 = κ ^ 2 * (l ^ 2) ^ T * (s ^ 2 * ‖g‖ ^ 2) := by ring
      _ ≤ κ ^ 2 * (l ^ 2) ^ T * ((1 + y / √d) * (d * G ^ 2)) := by gcongr
      _ ≤ _ := by gcongr
  have h8 : Λ * ‖g‖ ^ 2 ≤ κ ^ 2 * (l ^ 2) ^ T * ((1 + 1 / y) * G ^ 2) := by
    refine le_of_mul_le_mul_right ?_ hdr
    linarith
  set P := top l ^ 2 * (G ^ 2 * gsum l T) with hP
  have hP0 : 0 ≤ P := by positivity
  have h9 : Λ * (1 - 1 / y) * (l ^ 2) ^ T ≤ κ * (1 - 1 / y) * P * (l ^ 2) ^ T := by
    calc _ = Λ * ((1 - 1 / y) * (l ^ 2) ^ T) := by ring
      _ ≤ Λ * (top l ^ 2 * ‖g‖ ^ 2 * gsum l T) := by gcongr
      _ = top l ^ 2 * gsum l T * (Λ * ‖g‖ ^ 2) := by ring
      _ ≤ top l ^ 2 * gsum l T * (κ ^ 2 * (l ^ 2) ^ T * ((1 + 1 / y) * G ^ 2)) := by gcongr
      _ = κ * (κ * (1 + 1 / y)) * P * (l ^ 2) ^ T := by rw [hP]; ring
      _ ≤ _ := by gcongr
  have h10 : Λ / κ ≤ P := by
    rw [div_le_iff₀ hκ]
    refine le_of_mul_le_mul_right ?_ (mul_pos h1y hA)
    linarith
  have h11 : wval (top l) (Λ / κ) ≤ wval (top l) P := wval_mono ht (by positivity) h10
  have h12 := h.tiny (n := 40) (by norm_num)
  have h13 : 1 / y ^ 2 ≤ 1 / y := by gcongr; exact le_self_pow₀ b2 two_ne_zero
  have hq : 0 < ‖q‖ := norm_pos_iff.2 k1
  have h14 : η * ‖q‖ ^ 2 < ⟪q, v⟫ ^ 2 := by
    refine lt_of_lt_of_le ?_ k2
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  rw [unitize, inner_smul_left, mul_pow]
  simp only [conj_trivial]
  rw [inv_pow, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
  exact h14

end FWin

end AdaptiveSpike
