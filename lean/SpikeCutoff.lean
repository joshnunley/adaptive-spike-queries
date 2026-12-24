import SpikeCeiling
import SpikeRegime

/-! # The limiting law of the overlap, and the upper bound uniformly over all horizons -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

/-- The probability that the limiting overlap `W = R B G² / (R³ + B G²)` exceeds `η`, for the highest
overlap `R` and the budget `B`. -/
noncomputable def capProb (R B η : ℝ) : ℝ≥0∞ := gaussianReal 0 1 {g | η < wval R (B * g ^ 2)}

/-- The value of `B G²` at which the limiting overlap equals `η`. -/
noncomputable def lev (R η : ℝ) : ℝ := R ^ 3 * η / (R - η)

section Level

variable {R : ℝ}

lemma lev_pos {η : ℝ} (hη : 0 < η) (hηR : η < R) : 0 < lev R η := by
  have h1 : 0 < R - η := by linarith
  have h2 : 0 < R := by linarith
  unfold lev; positivity

lemma lt_wval {η u : ℝ} (hη : 0 < η) (hηR : η < R) (hu : 0 ≤ u) : η < wval R u ↔ lev R η < u := by
  have h1 : 0 < R - η := by linarith
  have h2 : 0 < R := by linarith
  rw [wval, lev, mul_div_assoc', lt_div_iff₀ (by positivity), div_lt_iff₀ h1]
  constructor <;> intro h <;> linarith

lemma wval_lev {η : ℝ} (hη : 0 < η) (hηR : η < R) : wval R (lev R η) = η := by
  have h1 : R - η ≠ 0 := by linarith
  have h2 : 0 < R := by linarith
  have h3 : R ^ 3 + R ^ 3 * η / (R - η) = R ^ 4 / (R - η) := by field_simp; ring
  rw [wval, lev, h3]
  field_simp

lemma capProb_eq {η B : ℝ} (hη : 0 < η) (hηR : η < R) (hB : 0 ≤ B) :
    capProb R B η = gaussianReal 0 1 {g | lev R η < B * g ^ 2} := by
  unfold capProb
  congr 1
  ext g
  exact lt_wval hη hηR (by positivity)

lemma level_abs {L B g : ℝ} (hL : 0 < L) (hB : 0 < B) : L < B * g ^ 2 ↔ √(L / B) < |g| := by
  rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt_sqrt_iff (by positivity), div_lt_iff₀ hB, mul_comm]

lemma capProb_mono (hR : 0 < R) {B B' η η' : ℝ} (hB : 0 ≤ B) (hBB : B ≤ B') (hη : η' ≤ η) :
    capProb R B η ≤ capProb R B' η' := by
  refine measure_mono fun g hg => ?_
  have hg : η < wval R (B * g ^ 2) := hg
  have h1 : wval R (B * g ^ 2) ≤ wval R (B' * g ^ 2) := wval_mono hR (by positivity) (by gcongr)
  exact lt_of_le_of_lt hη (hg.trans_le h1)

end Level

/-- Two nearby thresholds for a normal variable. -/
lemma gauss_shell {κ X s : ℝ} (hκ : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) (hX : 0 < X) (hs : 0 ≤ s) :
    gaussianReal 0 1 {g | κ * s < |g|} ≤ gaussianReal 0 1 {g | s < |g|}
      + ENNReal.ofReal (4 * (1 - κ) * X + 16 / X ^ 2) := by
  have h0 : 0 ≤ 1 - κ := by linarith
  by_cases hsX : X ≤ s
  · have h1 : gaussianReal 0 1 {g | κ * s < |g|} ≤ ENNReal.ofReal (16 / X ^ 2) := by
      refine (measure_mono fun g hg => ?_).trans ((gauss_cheb (half_pos hX)).trans_eq ?_)
      · have hg : κ * s < |g| := hg
        have : X / 2 ≤ κ * s := by nlinarith
        exact lt_of_le_of_lt this hg
      · congr 1; field_simp; norm_num
    refine h1.trans (le_add_left (ENNReal.ofReal_le_ofReal ?_))
    have : 0 ≤ 4 * (1 - κ) * X := by positivity
    linarith
  · have hsX : s < X := not_le.1 hsX
    refine le_trans (b := gaussianReal 0 1 {g | s < |g|} + ENNReal.ofReal (4 * (1 - κ) * X)) ?_
      (add_le_add_right (ENNReal.ofReal_le_ofReal (by
        have : 0 ≤ 16 / X ^ 2 := by positivity
        linarith)) _)
    rcases eq_or_lt_of_le hκ1 with h | h
    · subst h; simp
    · have hθ : 0 < (1 - κ) * X := by nlinarith
      have hsub : {g : ℝ | κ * s < |g|} ⊆ {g | s < |g|} ∪ (Ico (κ * s) (s + (1 - κ) * X)
          ∪ Ico (-s) (-(κ * s) + (1 - κ) * X)) := by
        intro g hg
        have hg : κ * s < |g| := hg
        by_cases h1 : s < |g|
        · exact Or.inl h1
        · right
          have h1 := not_lt.1 h1
          rcases le_total 0 g with h2 | h2
          · rw [abs_of_nonneg h2] at hg h1
            exact Or.inl ⟨hg.le, by linarith⟩
          · rw [abs_of_nonpos h2] at hg h1
            exact Or.inr ⟨by linarith, by linarith⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl
        ((measure_union_le _ _).trans ((add_le_add (gauss_interval_le _ _)
          (gauss_interval_le _ _)).trans ?_))))
      have h2 : (1 - κ) * s ≤ (1 - κ) * X := by gcongr
      have h3 : 0 ≤ (1 - κ) * s := by positivity
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The limiting tail is uniformly continuous** in the threshold. -/
lemma capProb_shift {R η ε : ℝ} (hη : 0 < η) (hηR : η < R) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < η ∧ ∀ B : ℝ, 0 ≤ B → capProb R B (η - ζ) ≤ capProb R B η + ENNReal.ofReal ε := by
  have hR : 0 < R := by linarith
  obtain ⟨X, hX1, hX⟩ : ∃ X : ℝ, 1 ≤ X ∧ 16 / X ^ 2 ≤ ε / 2 := by
    refine ⟨32 / ε + 1, by linarith [show 0 < 32 / ε by positivity], ?_⟩
    have h1 : 0 < 32 / ε := by positivity
    rw [div_le_iff₀ (by positivity)]
    calc (16 : ℝ) = ε / 2 * (32 / ε) := by field_simp; norm_num
      _ ≤ ε / 2 * (32 / ε + 1) ^ 2 := by gcongr; nlinarith
  obtain ⟨κ, hκ, hκ1, hκε⟩ : ∃ κ : ℝ, 1 / 2 ≤ κ ∧ κ < 1 ∧ 4 * (1 - κ) * X ≤ ε / 2 := by
    refine ⟨1 - min (1 / 2) (ε / (8 * X)), by linarith [min_le_left (1 / 2) (ε / (8 * X))],
      by have : 0 < min (1 / 2) (ε / (8 * X)) := lt_min (by norm_num) (by positivity)
         linarith, ?_⟩
    calc 4 * (1 - (1 - min (1 / 2) (ε / (8 * X)))) * X = 4 * min (1 / 2) (ε / (8 * X)) * X := by ring
      _ ≤ 4 * (ε / (8 * X)) * X := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  have hcont : ContinuousAt (lev R) η := by
    unfold lev
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith)
  have hL := lev_pos hη hηR
  have hκ2 : κ ^ 2 * lev R η < lev R η := by
    have : κ ^ 2 < 1 := by nlinarith
    nlinarith
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hκ2))
  refine ⟨min (r / 2) (η / 2), by positivity, by linarith [min_le_right (r / 2) (η / 2)], fun B hB => ?_⟩
  set ζ := min (r / 2) (η / 2) with hζ
  have hζ0 : 0 < ζ := by positivity
  have hζη : ζ ≤ η / 2 := min_le_right _ _
  have h1 : κ ^ 2 * lev R η < lev R (η - ζ) := hr (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hζ0]
    linarith [min_le_left (r / 2) (η / 2)])
  rw [capProb_eq (by linarith) (by linarith) hB, capProb_eq hη hηR hB]
  rcases eq_or_lt_of_le hB with h | hB
  · have h2 : {g : ℝ | lev R (η - ζ) < B * g ^ 2} = ∅ := by
      ext g
      simp only [← h, zero_mul, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (lev_pos (by linarith) (by linarith)).le
    rw [h2, measure_empty]; exact zero_le
  · simp only [level_abs hL hB]
    have h2 : gaussianReal 0 1 {g | lev R (η - ζ) < B * g ^ 2}
        ≤ gaussianReal 0 1 {g | κ * √(lev R η / B) < |g|} := measure_mono fun g hg => by
      have hg : lev R (η - ζ) < B * g ^ 2 := hg
      have h3 : κ ^ 2 * lev R η < B * g ^ 2 := h1.trans hg
      have h4 := (level_abs (by positivity) hB).1 h3
      have h5 : √(κ ^ 2 * lev R η / B) = κ * √(lev R η / B) := by
        rw [mul_div_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (show 0 ≤ κ by linarith)]
      rw [h5] at h4
      exact h4
    refine h2.trans ((gauss_shell hκ hκ1.le (show 0 < X by linarith) (Real.sqrt_nonneg _)).trans ?_)
    gcongr
    linarith

end AdaptiveSpike
