import SpikeOverlap

/-! # One coordinate of a uniform point on the sphere -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

lemma sphere_apply {S : Set (Vec d)} (hS : MeasurableSet S) :
    sphereLaw (Vec d) S = stdGaussian (Vec d) {n | unitize n ∈ S} := by
  rw [sphereLaw, Measure.map_apply measurable_unitize hS]; rfl

/-- A uniform point rarely has a large coordinate. -/
lemma sphere_small (hd : 0 < d) {g : Vec d} {c G : ℝ} (hc : 0 < c) (hg : ‖g‖ ≤ G) :
    sphereLaw (Vec d) {u | c < |⟪u, g⟫|} ≤ ENNReal.ofReal (384 / d + 2 * G ^ 2 / (c ^ 2 * d)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdr
  have hdd : √(d : ℝ) * √d = d := Real.mul_self_sqrt hdr.le
  rw [sphere_apply (measurableSet_lt measurable_const (by fun_prop))]
  have h1 := std_norm_cheb hd (half_pos hsd)
  have h2 := markov_tail (stdGaussian (Vec d)) (F := fun n => ⟪g, n⟫ ^ 2) (by fun_prop)
    (show 0 < c ^ 2 * d / 2 by positivity) (C := G ^ 2)
    ((std_second g).le.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have h3 := meas_or _ (by positivity) (by positivity) h1 h2
  refine (measure_mono fun n hn => ?_).trans (h3.trans_eq ?_)
  · have hn : c < |⟪unitize n, g⟫| := hn
    change √(d : ℝ) / 2 * √d ≤ |‖n‖ ^ 2 - d| ∨ c ^ 2 * d / 2 ≤ ⟪g, n⟫ ^ 2
    by_contra hcon
    obtain ⟨k1, k2⟩ := not_or.1 hcon
    have k1 := (abs_lt.1 (not_le.1 k1)).1
    have k2 := not_le.1 k2
    have hn0 : 0 < ‖n‖ ^ 2 := by nlinarith
    rw [unitize, inner_smul_left, abs_mul] at hn
    simp only [conj_trivial, abs_inv, abs_norm] at hn
    have hn1 : 0 < ‖n‖ := by
      rcases (norm_nonneg n).eq_or_lt with h | h
      · rw [← h] at hn0; norm_num at hn0
      · exact h
    rw [inv_mul_eq_div, lt_div_iff₀ hn1] at hn
    have h4 : (c * ‖n‖) ^ 2 < |⟪n, g⟫| ^ 2 := pow_lt_pow_left₀ hn (by positivity) two_ne_zero
    rw [sq_abs, mul_pow, real_inner_comm] at h4
    have h5 : c ^ 2 * (d / 2) ≤ c ^ 2 * ‖n‖ ^ 2 := by gcongr; nlinarith
    linarith
  · congr 1
    rw [div_pow, Real.sq_sqrt hdr.le]
    field_simp; ring

/-- One coordinate of a uniform point is at least as spread out as a normal variable. -/
lemma sphere_large (hd : 0 < d) (g : Vec d) {s X : ℝ} (hs : 0 ≤ s) (hX : 0 < X) :
    gaussianReal 0 1 {r | s < |r|}
      ≤ sphereLaw (Vec d) {u | s ^ 2 * ‖g‖ ^ 2 ≤ (1 + X / √d) * (d * ⟪u, g⟫ ^ 2)}
        + ENNReal.ofReal (96 / X ^ 2) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdr
  have hdd : √(d : ℝ) * √d = d := Real.mul_self_sqrt hdr.le
  have mS : MeasurableSet {u : Vec d | s ^ 2 * ‖g‖ ^ 2 ≤ (1 + X / √d) * (d * ⟪u, g⟫ ^ 2)} :=
    measurableSet_le measurable_const (by fun_prop)
  rcases eq_or_ne g 0 with h0 | h0
  · have : {u : Vec d | s ^ 2 * ‖g‖ ^ 2 ≤ (1 + X / √d) * (d * ⟪u, g⟫ ^ 2)} = univ := by
      ext u; simp [h0]
    rw [this, measure_univ]
    exact prob_le_one.trans le_self_add
  have hg : 0 < ‖g‖ := norm_pos_iff.2 h0
  have mR : MeasurableSet {r : ℝ | s < |r|} := measurableSet_lt measurable_const (by fun_prop)
  have mT : MeasurableSet {r : ℝ | s * ‖g‖ < |r|} := measurableSet_lt measurable_const (by fun_prop)
  have e1 : gaussianReal 0 1 {r | s < |r|} = stdGaussian (Vec d) {n | s * ‖g‖ < |⟪g, n⟫|} := by
    have h2 := lintegral_std_inner g ({r : ℝ | s * ‖g‖ < |r|}.indicator 1) (measurable_one.indicator mT)
    have m2 : MeasurableSet {n : Vec d | s * ‖g‖ < |⟪g, n⟫|} := measurableSet_lt measurable_const (by fun_prop)
    rw [← lintegral_indicator_one mR, ← lintegral_indicator_one m2]
    refine Eq.trans (lintegral_congr fun r => ?_) h2.symm
    have h3 : s * ‖g‖ < |‖g‖ * r| ↔ s < |r| := by
      rw [abs_mul, abs_norm, mul_comm]; exact mul_lt_mul_iff_right₀ hg
    simp only [indicator, mem_ofPred_eq, h3, Pi.one_apply]
  rw [e1, sphere_apply mS]
  refine (measure_mono (t := {n | unitize n ∈ {u : Vec d | s ^ 2 * ‖g‖ ^ 2 ≤ (1 + X / √d) * (d * ⟪u, g⟫ ^ 2)}}
    ∪ {n | X * √d ≤ |‖n‖ ^ 2 - d|}) fun n hn => ?_).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (std_norm_cheb hd hX)))
  have hn : s * ‖g‖ < |⟪g, n⟫| := hn
  by_cases h2 : X * √d ≤ |‖n‖ ^ 2 - d|
  · exact Or.inr h2
  · left
    have h2 := (abs_lt.1 (not_le.1 h2)).2
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [inner_zero_right, abs_zero] at hn
      have : 0 ≤ s * ‖g‖ := by positivity
      linarith
    have hn1 : 0 < ‖n‖ := norm_pos_iff.2 hn0
    change s ^ 2 * ‖g‖ ^ 2 ≤ (1 + X / √d) * (d * ⟪unitize n, g⟫ ^ 2)
    rw [unitize, inner_smul_left]
    simp only [conj_trivial]
    have h3 : (s * ‖g‖) ^ 2 ≤ ⟪g, n⟫ ^ 2 := by
      rw [← sq_abs ⟪g, n⟫]; exact pow_le_pow_left₀ (by positivity) hn.le 2
    have h4 : (1 + X / √d) * (d * (‖n‖⁻¹ * ⟪n, g⟫) ^ 2) = (d + X * √d) / ‖n‖ ^ 2 * ⟪g, n⟫ ^ 2 := by
      rw [real_inner_comm n g]
      have h5 : (1 + X / √d) * d = d + X * √d := by
        field_simp
        linear_combination (-X) * hdd
      calc _ = (1 + X / √d) * d / ‖n‖ ^ 2 * ⟪n, g⟫ ^ 2 := by field_simp
        _ = _ := by rw [h5]
    rw [h4, ← mul_pow]
    have h6 : 1 ≤ (d + X * √d) / ‖n‖ ^ 2 := by
      rw [one_le_div (by positivity)]; linarith
    calc _ ≤ ⟪g, n⟫ ^ 2 := h3
      _ = 1 * ⟪g, n⟫ ^ 2 := (one_mul _).symm
      _ ≤ _ := by gcongr

end AdaptiveSpike
