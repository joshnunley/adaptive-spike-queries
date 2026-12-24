import SpikeCompare

/-! # The optimal power in the limit experiment -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Set
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

/-- The probability that a standard normal variable is at least `c`. -/
noncomputable def tailProb (c : ℝ) : ℝ≥0∞ := gaussianReal 0 1 {z | c ≤ z}

/-- The power of the test `c ≤ N + b G²`, for independent standard normal `N` and `G`. -/
noncomputable def limitPower (b c : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, gaussianReal 0 1 {z | c ≤ z + b * t ^ 2} ∂(gaussianReal 0 1)

lemma measurableSet_ge (c : ℝ) : MeasurableSet {z : ℝ | c ≤ z} := measurableSet_le measurable_const measurable_id

/-- Shifting a normal variable. -/
lemma gauss_shift (θ : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (θ * z - θ ^ 2 / 2)) * F z ∂(gaussianReal 0 1)
      = ∫⁻ z, F (z + θ) ∂(gaussianReal 0 1) := by
  have h1 : ∫⁻ z, F (z + θ) ∂(gaussianReal 0 1) = ∫⁻ z, F z ∂(gaussianReal θ 1) := by
    have := gaussianReal_map_add_const (μ := 0) (v := 1) θ
    rw [zero_add] at this
    rw [← this, lintegral_map hF (by fun_prop)]
  rw [h1, gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hF]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc]
  congr 1
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

/-- The likelihood ratio is that of `N + b G²`. -/
lemma mixLR_spec (b : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, mixLR b z * F z ∂(gaussianReal 0 1)
      = ∫⁻ t, ∫⁻ z, F (z + b * t ^ 2) ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := by
  have h1 : ∀ z, mixLR b z * F z = ∫⁻ t, ENNReal.ofReal (Real.exp (b * t ^ 2 * z
      - (b * t ^ 2) ^ 2 / 2)) * F z ∂(gaussianReal 0 1) := fun z => by
    rw [mixLR, lintegral_mul_const _ (by fun_prop)]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  exact lintegral_congr fun t => gauss_shift _ F hF

lemma mixLR_power (b c : ℝ) :
    ∫⁻ z, mixLR b z * {z : ℝ | c ≤ z}.indicator 1 z ∂(gaussianReal 0 1) = limitPower b c := by
  have mi : Measurable ({z : ℝ | c ≤ z}.indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_ge c)
  rw [mixLR_spec b _ mi, limitPower]
  refine lintegral_congr fun t => ?_
  rw [← lintegral_indicator_one (measurableSet_le (by fun_prop) (by fun_prop))]
  rfl

lemma mixLR_mono {b : ℝ} (hb : 0 ≤ b) : Monotone (mixLR b) := fun z z' h =>
  lintegral_mono fun t => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
    have : b * t ^ 2 * z ≤ b * t ^ 2 * z' := mul_le_mul_of_nonneg_left h (by positivity)
    linarith))

lemma mixLR_lt_top (b z : ℝ) : mixLR b z < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (z ^ 2 / 2)))
    fun t => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) ?_
  · nlinarith [sq_nonneg (b * t ^ 2 - z)]
  · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top

/-- **The optimal test for a single observation**, for tests that depend on more than the
observation `o`. -/
theorem neyman {X : Type*} [MeasurableSpace X] {ν : Measure X} {o : X → ℝ}
    (ho : Measurable o)
    (hl : ∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ x, F (o x) ∂ν = ∫⁻ z, F z ∂(gaussianReal 0 1))
    {b : ℝ} (hb : 0 ≤ b) (c : ℝ) {φ : X → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1) :
    ∫⁻ x, φ x * mixLR b (o x) ∂ν + mixLR b c * tailProb c
      ≤ limitPower b c + mixLR b c * ∫⁻ x, φ x ∂ν := by
  have mi : Measurable ({z : ℝ | c ≤ z}.indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_ge c)
  have mL := measurable_mixLR b
  have h1 : tailProb c = ∫⁻ x, {z : ℝ | c ≤ z}.indicator 1 (o x) ∂ν := by
    rw [hl _ mi, lintegral_indicator_one (measurableSet_ge c)]; rfl
  have h2 : limitPower b c = ∫⁻ x, mixLR b (o x) * {z : ℝ | c ≤ z}.indicator 1 (o x) ∂ν := by
    rw [← mixLR_power, hl (fun z => mixLR b z * {z : ℝ | c ≤ z}.indicator 1 z) (by fun_prop)]
  rw [h1, h2, ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ hφ,
    ← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun x => ?_
  by_cases hx : c ≤ o x
  · obtain ⟨m, hm⟩ := le_iff_exists_add.1 (mixLR_mono hb hx)
    simp only [indicator, mem_ofPred_eq, hx, if_true, Pi.one_apply, mul_one, hm]
    calc φ x * (mixLR b c + m) + mixLR b c = mixLR b c + φ x * m + mixLR b c * φ x := by ring
      _ ≤ mixLR b c + 1 * m + mixLR b c * φ x := by gcongr; exact hφ1 x
      _ = _ := by ring
  · simp only [indicator, mem_ofPred_eq, hx, if_false, mul_zero, add_zero, zero_add]
    rw [mul_comm]
    exact mul_le_mul_left (mixLR_mono hb (not_le.1 hx).le) _

lemma limitPower_mono {b b' : ℝ} (h : b ≤ b') (c : ℝ) : limitPower b c ≤ limitPower b' c :=
  lintegral_mono fun t => measure_mono fun z (hz : c ≤ z + b * t ^ 2) => by
    have : b * t ^ 2 ≤ b' * t ^ 2 := by gcongr
    exact hz.trans (by linarith)

lemma limitPower_zero (c : ℝ) : limitPower 0 c = tailProb c := by
  simp [limitPower, tailProb]

lemma limitPower_le_one (b c : ℝ) : limitPower b c ≤ 1 := by
  refine (lintegral_mono fun t => prob_le_one).trans ?_
  simp

lemma gauss_interval_le (x y : ℝ) : gaussianReal 0 1 (Ico x y) ≤ ENNReal.ofReal (y - x) := by
  rw [gaussianReal_apply _ one_ne_zero]
  calc _ ≤ ∫⁻ _ in Ico x y, 1 := by
        refine lintegral_mono fun z => ?_
        rw [gaussianPDF, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal]
        have h1 : 1 ≤ √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
          rw [Real.one_le_sqrt, NNReal.coe_one, mul_one]
          linarith [Real.two_le_pi]
        have h2 : Real.exp (-(z - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff, NNReal.coe_one]
          have := sq_nonneg (z - 0)
          linarith
        exact mul_le_one₀ (inv_le_one_of_one_le₀ h1) (Real.exp_pos _).le h2
    _ = _ := by rw [setLIntegral_one, Real.volume_Ico]

/-- The limiting power is Lipschitz in the signal. -/
lemma limitPower_lip {b b' : ℝ} (h : b ≤ b') (c : ℝ) :
    limitPower b' c ≤ limitPower b c + ENNReal.ofReal (b' - b) := by
  have h1 : ∀ t : ℝ, gaussianReal 0 1 {z | c ≤ z + b' * t ^ 2}
      ≤ gaussianReal 0 1 {z | c ≤ z + b * t ^ 2} + ENNReal.ofReal (b' - b) * ENNReal.ofReal (t ^ 2) := by
    intro t
    have h2 : {z | c ≤ z + b' * t ^ 2} ⊆ {z | c ≤ z + b * t ^ 2} ∪ Ico (c - b' * t ^ 2) (c - b * t ^ 2) := by
      intro z (hz : c ≤ z + b' * t ^ 2)
      by_cases h3 : c ≤ z + b * t ^ 2
      · exact Or.inl h3
      · exact Or.inr ⟨by linarith, by linarith [not_le.1 h3]⟩
    refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
    gcongr
    refine (gauss_interval_le _ _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_right _ (by fun_prop), lintegral_const_mul _ (by fun_prop), gauss_second, mul_one]
  rfl

/-- The limiting power tends to one for a strong signal. -/
lemma limitPower_large {M δ b c : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hb : c + M ≤ b * δ ^ 2)
    (hb0 : 0 ≤ b) :
    1 ≤ limitPower b c + ENNReal.ofReal (2 * δ + 2 * Real.exp (-M ^ 2 / 2)) := by
  have h1 : ∀ t : ℝ, 1 ≤ gaussianReal 0 1 {z | c ≤ z + b * t ^ 2}
      + ((Ico (-δ) δ).indicator 1 t + ENNReal.ofReal (2 * Real.exp (-M ^ 2 / 2))) := by
    intro t
    by_cases ht : t ∈ Ico (-δ) δ
    · rw [indicator_of_mem ht, Pi.one_apply, ← add_assoc]
      exact le_add_right (le_add_left le_rfl)
    · rw [indicator_of_notMem ht, zero_add]
      have h2 : δ ^ 2 ≤ t ^ 2 := by
        rw [mem_Ico, not_and_or, not_le, not_lt] at ht
        rcases ht with h | h
        · nlinarith
        · nlinarith
      have h3 : (univ : Set ℝ) ⊆ {z | c ≤ z + b * t ^ 2} ∪ {r | M < |r|} := by
        intro z _
        by_cases h4 : M < |z|
        · exact Or.inr h4
        · refine Or.inl ?_
          have h5 := (abs_le.1 (not_lt.1 h4)).1
          have h6 : b * δ ^ 2 ≤ b * t ^ 2 := mul_le_mul_of_nonneg_left h2 hb0
          change c ≤ z + b * t ^ 2
          linarith
      calc (1 : ℝ≥0∞) = gaussianReal 0 1 univ := measure_univ.symm
        _ ≤ _ := (measure_mono h3).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (gauss_tail hM)))
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂(gaussianReal 0 1) := by simp
    _ ≤ _ := lintegral_mono h1
    _ = limitPower b c + (gaussianReal 0 1 (Ico (-δ) δ)
        + ENNReal.ofReal (2 * Real.exp (-M ^ 2 / 2))) := by
      have mi : Measurable ((Ico (-δ) δ).indicator (1 : ℝ → ℝ≥0∞)) :=
        measurable_one.indicator measurableSet_Ico
      rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop),
        lintegral_indicator_one measurableSet_Ico, lintegral_const, measure_univ, mul_one]
      rfl
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      gcongr
      refine (gauss_interval_le _ _).trans (le_of_eq ?_)
      congr 1; ring

/-- Uniformly in the signal, the limiting power is close to one once the signal is strong. -/
lemma limitPower_one (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ b, B ≤ b → 1 ≤ limitPower b c + ENNReal.ofReal ε := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ 2 * Real.exp (-M ^ 2 / 2) ≤ ε / 2 := by
    have h1 : Filter.Tendsto (fun M : ℝ => 2 * Real.exp (-M ^ 2 / 2)) Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun M : ℝ => -M ^ 2 / 2) Filter.atTop Filter.atBot := by
        have h3 : Filter.Tendsto (fun M : ℝ => M ^ 2 / 2) Filter.atTop Filter.atTop :=
          (Filter.tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
        refine (Filter.tendsto_neg_atTop_atBot.comp h3).congr fun M => ?_
        simp only [Function.comp]; ring
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul 2
    obtain ⟨M, h2, h3⟩ := ((h1.eventually (ge_mem_nhds (half_pos hε))).and
      (Filter.eventually_ge_atTop 0)).exists
    exact ⟨M, h3, h2⟩
  have hδ : 0 < (ε / 4) ^ 2 := by positivity
  refine ⟨(|c| + M + 1) / (ε / 4) ^ 2, by positivity, fun b hb => ?_⟩
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  refine (limitPower_large (M := M) (δ := ε / 4) (b := b) (c := c) hM0 (by positivity) ?_ hb0).trans ?_
  · rw [div_le_iff₀ hδ] at hb
    linarith [le_abs_self c]
  · gcongr
    linarith

/-- Every level in `(0, 1)` is attained by a threshold. -/
lemma exists_threshold {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : ∃ c, tailProb c = ENNReal.ofReal α := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hc := continuous_cdf (gaussianReal 0 1) (fun x => measure_singleton x)
  obtain ⟨r, hr⟩ : ∃ r, cdf (gaussianReal 0 1) r = 1 - α :=
    mem_range_of_exists_le_of_exists_ge hc
      (((tendsto_cdf_atBot (gaussianReal 0 1)).eventually
        (gt_mem_nhds (by linarith : (0 : ℝ) < 1 - α))).exists.imp fun _ h => h.le)
      (((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
        (lt_mem_nhds (by linarith : 1 - α < 1))).exists.imp fun _ h => h.le)
  refine ⟨r, ?_⟩
  have h2 : gaussianReal 0 1 (Iic r) = ENNReal.ofReal (1 - α) := by
    rw [← hr, ofReal_cdf]
  have h3 : gaussianReal 0 1 (Iio r) = ENNReal.ofReal (1 - α) := by
    rw [← h2]; exact measure_congr Iio_ae_eq_Iic
  have h4 : tailProb r = gaussianReal 0 1 (Iio r)ᶜ := by
    rw [compl_Iio]; rfl
  rw [h4, prob_compl_eq_one_sub measurableSet_Iio, h3, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by linarith)]
  congr 1; ring

end AdaptiveSpike
