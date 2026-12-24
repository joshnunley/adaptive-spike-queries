import SpikeBase
import Mathlib.Probability.CDF

/-! # Quantile coupling with the standard normal law -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace AdaptiveSpike

lemma continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0) :
    Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h := (cdf μ).measure_singleton x
  rw [measure_cdf, hμ, eq_comm, ENNReal.ofReal_eq_zero] at h
  have h2 := (monotone_cdf μ).leftLim_le (le_refl x)
  linarith

lemma cdf_level (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : μ {r | cdf μ r ≤ p} = ENNReal.ofReal p := by
  have hc := continuous_cdf μ hμ
  obtain ⟨r, hr⟩ : ∃ r, cdf μ r = p :=
    mem_range_of_exists_le_of_exists_ge hc
      (((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp0)).exists.imp fun _ h => h.le)
      (((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp1)).exists.imp fun _ h => h.le)
  set A := {r | cdf μ r ≤ p} with hA
  have hne : A.Nonempty := ⟨r, hr.le⟩
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp1)).exists
  have hbdd : BddAbove A := ⟨b, fun y hy => by
    by_contra h
    exact absurd (hb.trans_le (monotone_cdf μ (not_le.1 h).le)) (not_lt.2 hy)⟩
  have hcl : IsClosed A := isClosed_le hc continuous_const
  have hs : sSup A ∈ A := hcl.csSup_mem hne hbdd
  have hAe : A = Iic (sSup A) := by
    ext y
    exact ⟨fun hy => le_csSup hbdd hy, fun hy => (monotone_cdf μ hy).trans hs⟩
  have hsp : cdf μ (sSup A) = p :=
    le_antisymm hs (hr ▸ monotone_cdf μ (le_csSup hbdd hr.le))
  rw [hAe, ← ofReal_cdf, hsp]

lemma cdf_interior (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0) :
    ∀ᵐ r ∂μ, 0 < cdf μ r ∧ cdf μ r < 1 := by
  have h0 : μ {r | cdf μ r ≤ 0} = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
    rw [zero_add]
    by_cases hε1 : ε < 1
    · have hr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' (hε1.trans ENNReal.one_lt_top).ne
      have hr1 : ε.toReal < 1 := by
        rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hε1
      refine (measure_mono fun r hr' => ?_).trans ((cdf_level μ hμ hr hr1).trans_le ?_)
      · exact (show cdf μ r ≤ 0 from hr').trans hr.le
      · rw [ENNReal.ofReal_toReal (hε1.trans ENNReal.one_lt_top).ne]
    · exact prob_le_one.trans (not_lt.1 hε1)
  have h1 : μ {r | 1 ≤ cdf μ r} = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
    rw [zero_add]
    by_cases hε1 : ε < 1
    · have hr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' (hε1.trans ENNReal.one_lt_top).ne
      have hr1 : ε.toReal < 1 := by
        rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hε1
      have hm : MeasurableSet {r | cdf μ r ≤ 1 - ε.toReal} :=
        measurableSet_le (monotone_cdf μ).measurable measurable_const
      have h2 := prob_compl_eq_one_sub (μ := μ) hm
      rw [cdf_level μ hμ (by linarith) (by linarith)] at h2
      refine (measure_mono fun r hr' => ?_).trans (h2.trans_le ?_)
      · have : 1 ≤ cdf μ r := hr'
        simp only [mem_compl_iff, mem_ofPred_eq, not_le]; linarith
      · rw [ENNReal.ofReal_sub _ hr.le, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal (hε1.trans ENNReal.one_lt_top).ne]
        exact tsub_le_iff_left.2 (by rw [tsub_add_cancel_of_le hε1.le])
    · exact prob_le_one.trans (not_lt.1 hε1)
  rw [ae_iff]
  refine measure_mono_null (fun r hr => ?_) (measure_union_null h0 h1)
  simp only [mem_ofPred_eq, not_and_or, not_lt] at hr
  exact hr

/-- The mass of a short interval under the standard normal law. -/
lemma gauss_interval {M η y z : ℝ} (hy : -(M + 1) ≤ y) (hz : z ≤ M + 1)
    (hyz : z = y + η) (hη : 0 < η) :
    η * (Real.exp (-(M + 1) ^ 2 / 2) / 3) ≤ cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) y := by
  have h1 := (cdf (gaussianReal 0 1)).measure_Ioc y z
  rw [measure_cdf] at h1
  have hle : y ≤ z := by linarith
  have h2 : ENNReal.ofReal (η * (Real.exp (-(M + 1) ^ 2 / 2) / 3)) ≤ gaussianReal 0 1 (Ioc y z) := by
    rw [gaussianReal_apply _ one_ne_zero]
    calc _ = ∫⁻ _ in Ioc y z, ENNReal.ofReal (Real.exp (-(M + 1) ^ 2 / 2) / 3) := by
          rw [setLIntegral_const, Real.volume_Ioc, mul_comm η,
            ENNReal.ofReal_mul (by positivity)]
          congr 2; linarith
      _ ≤ _ := by
          refine setLIntegral_mono (by fun_prop) fun x hx => ENNReal.ofReal_le_ofReal ?_
          rw [gaussianPDFReal]
          have h3 : √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) ≤ 3 := by
            rw [Real.sqrt_le_left (by norm_num)]
            have := Real.pi_le_four
            push_cast; linarith
          have h4 : 0 < √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
            have := Real.pi_pos
            apply Real.sqrt_pos.2; push_cast; linarith
          have h5 : -(M + 1) ^ 2 / 2 ≤ -(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) := by
            push_cast
            have : x ^ 2 ≤ (M + 1) ^ 2 := sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
            linarith
          rw [div_eq_inv_mul]
          gcongr
  rw [h1] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (monotone_cdf _ hle))).1 h2

/-- **Quantile coupling.** A law without atoms on the line is mapped to the standard normal law by a
measurable function that moves most points by a small amount if the two laws are close. -/
theorem quantile_coupling (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0) :
    ∃ τ : ℝ → ℝ, Measurable τ ∧ μ.map τ = gaussianReal 0 1 ∧
      ∀ ε M η : ℝ, 0 < η → η ≤ 1 →
        (∀ r, |cdf μ r - cdf (gaussianReal 0 1) r| ≤ ε) →
        ε < η * (Real.exp (-(M + 1) ^ 2 / 2) / 3) →
        μ {r | η < |τ r - r|} ≤ μ {r | M < |r|} := by
  have hg : ∀ x, gaussianReal 0 1 {x} = 0 := fun x => by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton x
  set F := cdf μ with hF
  set G := cdf (gaussianReal 0 1) with hG
  have hGc : Continuous G := continuous_cdf _ hg
  have hGm : StrictMono G := fun y z hyz => by
    have h1 := gauss_interval (M := |y| + |z|) (η := z - y) (y := y) (z := z)
      (by linarith [neg_abs_le y, abs_nonneg z]) (by linarith [le_abs_self z, abs_nonneg y])
      (by ring) (by linarith)
    have h2 : 0 < (z - y) * (Real.exp (-(|y| + |z| + 1) ^ 2 / 2) / 3) :=
      mul_pos (by linarith) (by positivity)
    linarith
  have hex : ∀ p : ℝ, 0 < p ∧ p < 1 → ∃ x, G x = p := fun p hp =>
    mem_range_of_exists_le_of_exists_ge hGc
      (((tendsto_cdf_atBot _).eventually (gt_mem_nhds hp.1)).exists.imp fun _ h => h.le)
      (((tendsto_cdf_atTop _).eventually (lt_mem_nhds hp.2)).exists.imp fun _ h => h.le)
  classical
  let τ : ℝ → ℝ := fun r => if h : 0 < F r ∧ F r < 1 then (hex _ h).choose else 0
  have hτ : ∀ r, 0 < F r ∧ F r < 1 → G (τ r) = F r := fun r h => by
    have : τ r = (hex _ h).choose := dif_pos h
    rw [this]; exact (hex _ h).choose_spec
  have hτ0 : ∀ r, ¬(0 < F r ∧ F r < 1) → τ r = 0 := fun r h => dif_neg h
  have hFm : Measurable F := (monotone_cdf μ).measurable
  have hin : MeasurableSet {r | 0 < F r ∧ F r < 1} :=
    (measurableSet_lt measurable_const hFm).inter (measurableSet_lt hFm measurable_const)
  have hτm : Measurable τ := by
    refine measurable_of_Iic fun x => ?_
    have : τ ⁻¹' Iic x = ({r | 0 < F r ∧ F r < 1} ∩ {r | F r ≤ G x})
        ∪ ({r | 0 < F r ∧ F r < 1}ᶜ ∩ {_r | (0 : ℝ) ≤ x}) := by
      ext r
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
      by_cases h : 0 < F r ∧ F r < 1
      · simp only [h, and_self, true_and, not_true_eq_false, false_and, or_false]
        rw [← hτ r h, hGm.le_iff_le]
      · simp only [h, false_and, not_false_eq_true, true_and, false_or, hτ0 r h]
    rw [this]
    exact (hin.inter (measurableSet_le hFm measurable_const)).union
      (hin.compl.inter (MeasurableSet.const _))
  refine ⟨τ, hτm, ?_, ?_⟩
  · have := Measure.isProbabilityMeasure_map (μ := μ) hτm.aemeasurable
    refine Measure.eq_of_cdf _ _ ?_
    ext x
    have hGx : 0 < G x ∧ G x < 1 := by
      constructor
      · have h1 := hGm (show x - 1 < x by linarith)
        exact (cdf_nonneg _ _).trans_lt h1
      · have h1 := hGm (show x < x + 1 by linarith)
        exact h1.trans_le (cdf_le_one _ _)
    have h1 : (μ.map τ) (Iic x) = ENNReal.ofReal (G x) := by
      rw [Measure.map_apply hτm measurableSet_Iic, ← cdf_level μ hμ hGx.1 hGx.2]
      refine measure_congr ?_
      filter_upwards [cdf_interior μ hμ] with r hr
      refine propext ?_
      change τ r ≤ x ↔ F r ≤ G x
      rw [← hτ r hr, hGm.le_iff_le]
    rw [cdf_eq_real, measureReal_def, h1, ENNReal.toReal_ofReal hGx.1.le]
  · intro ε M η hη hη1 hε hεη
    refine measure_mono_ae ?_
    filter_upwards [cdf_interior μ hμ] with r hr hmove
    change M < |r|
    by_contra hM
    have hM := abs_le.1 (not_lt.1 hM)
    have hmove : η < |τ r - r| := hmove
    have h1 := abs_le.1 (hε r)
    have h2 := hτ r hr
    rcases lt_abs.1 hmove with h3 | h3
    · have h4 := gauss_interval (M := M) (η := η) (y := r) (z := r + η) (by linarith [hM.1])
        (by linarith [hM.2]) rfl hη
      have h5 := hGm (show r + η < τ r by linarith)
      linarith
    · have h4 := gauss_interval (M := M) (η := η) (y := r - η) (z := r) (by linarith [hM.1])
        (by linarith [hM.2]) (by ring) hη
      have h5 := hGm (show τ r < r - η by linarith)
      linarith

end AdaptiveSpike
