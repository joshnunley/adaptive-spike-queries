import SpikeMoments
import SpikeQuantile

/-! # The length of a Gaussian vector is almost normal -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Set
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The unnormalized density of the length of a Gaussian vector in dimension `h`. -/
noncomputable def chiWeight (h : ℕ) (r : ℝ) : ℝ := r ^ (h - 1) * Real.exp (-(1 / 2) * r ^ 2)

@[fun_prop]
lemma measurable_chiWeight (h : ℕ) : Measurable (chiWeight h) := by unfold chiWeight; fun_prop

lemma radial_law [Nontrivial E] : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ F : ℝ → ℝ≥0∞, Measurable F →
    ∫⁻ z, F ‖z‖ ∂(stdGaussian E)
      = c * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (chiWeight (finrank ℝ E) r) * F r := by
  refine ⟨(volume : Measure E).toSphere univ * ENNReal.ofReal (gaussNorm E)⁻¹,
    ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top, fun F hF => ?_⟩
  rw [lintegral_std _ (by fun_prop), lintegral_polar _ (by fun_prop)]
  have h1 : ∀ v : Metric.sphere (0 : E) 1,
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1))
        * (ENNReal.ofReal (gaussDensity (r • (v : E))) * F ‖r • (v : E)‖)
      = ENNReal.ofReal (gaussNorm E)⁻¹
        * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (chiWeight (finrank ℝ E) r) * F r := fun v => by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    have hv : ‖r • (v : E)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; simp
    have hg := (gaussNorm_pos (E := E)).le
    simp only [hv, gaussDensity, chiWeight]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  simp_rw [h1]
  rw [lintegral_const, mul_comm, mul_assoc]

end Radial

/-- Comparison of two laws whose densities are almost proportional on a set of almost full
measure. -/
lemma ratio_compare {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {g φ : ℝ → ℝ} (hg : Measurable g) (hφ : Measurable φ)
    {I : Set ℝ} (hI : MeasurableSet I)
    (hμ : ∀ A, MeasurableSet A → A ⊆ I → μ A = c * ∫⁻ r in A, ENNReal.ofReal (g r))
    (hν : ∀ A, MeasurableSet A → ν A = ∫⁻ r in A, ENNReal.ofReal (φ r))
    {K δ p q : ℝ} (hK : 0 < K) (hδ : 0 ≤ δ)
    (hlo : ∀ r ∈ I, K * Real.exp (-δ) * φ r ≤ g r) (hhi : ∀ r ∈ I, g r ≤ K * Real.exp δ * φ r)
    (hp : μ.real Iᶜ ≤ p) (hq : ν.real Iᶜ ≤ q) {A : Set ℝ} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ p + q + 2 * δ := by
  have key : ∀ A, MeasurableSet A → ν.real A ≤ μ.real A + (p + q + 2 * δ) := by
    intro A hA
    set κ := c.toReal * K with hκ
    have hκ0 : 0 ≤ κ := by positivity
    have h1 : κ * Real.exp (-δ) * ν.real (A ∩ I) ≤ μ.real (A ∩ I) := by
      have h2 : ENNReal.ofReal (κ * Real.exp (-δ)) * ν (A ∩ I) ≤ μ (A ∩ I) := by
        rw [hμ _ (hA.inter hI) inter_subset_right, hν _ (hA.inter hI), hκ, mul_assoc,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc, mul_assoc,
          ← lintegral_const_mul _ (by fun_prop)]
        gcongr c * ?_
        refine setLIntegral_mono (by fun_prop) fun r hr => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hlo r hr.2)
      have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
    have h4 : μ.real I ≤ κ * Real.exp δ := by
      have h2 : μ I ≤ ENNReal.ofReal (κ * Real.exp δ) * ν I := by
        rw [hμ _ hI subset_rfl, hν _ hI, hκ, mul_assoc,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc, mul_assoc,
          ← lintegral_const_mul (ENNReal.ofReal (K * Real.exp δ)) (by fun_prop)]
        gcongr c * ?_
        refine setLIntegral_mono (by fun_prop) fun r hr => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hhi r hr)
      have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _)) h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
      refine h3.trans ?_
      exact mul_le_of_le_one_right (by positivity) measureReal_le_one
    have h5 : 1 - p ≤ μ.real I := by
      have := probReal_add_probReal_compl (μ := μ) hI
      linarith
    have h6 : 1 - p - 2 * δ ≤ κ * Real.exp (-δ) := by
      have h7 : κ * Real.exp (-δ) = κ * Real.exp δ * Real.exp (-(2 * δ)) := by
        rw [mul_assoc κ, ← Real.exp_add]; ring_nf
      have h8 : 1 - 2 * δ ≤ Real.exp (-(2 * δ)) := by
        have := Real.add_one_le_exp (-(2 * δ)); linarith
      have h9 : Real.exp (-(2 * δ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hp0 : 0 ≤ p := measureReal_nonneg.trans hp
      rw [h7]
      by_cases h10 : p ≤ 1
      · calc 1 - p - 2 * δ ≤ (1 - p) * (1 - 2 * δ) := by nlinarith
          _ ≤ (1 - p) * Real.exp (-(2 * δ)) := by
              have : 0 ≤ 1 - p := by linarith
              gcongr
          _ ≤ _ := by gcongr; linarith
      · have : 0 ≤ κ * Real.exp δ * Real.exp (-(2 * δ)) := by positivity
        linarith
    have h11 : ν.real A ≤ ν.real (A ∩ I) + q := by
      have h12 : ν.real A ≤ ν.real ((A ∩ I) ∪ Iᶜ) :=
        measureReal_mono (fun r hr => by by_cases h : r ∈ I <;> simp [hr, h])
      exact h12.trans ((measureReal_union_le _ _).trans (by linarith))
    have h13 : μ.real (A ∩ I) ≤ μ.real A := measureReal_mono inter_subset_left
    have h14 : (1 - p - 2 * δ) * ν.real (A ∩ I) ≤ κ * Real.exp (-δ) * ν.real (A ∩ I) := by
      gcongr
    have h15 : ν.real (A ∩ I) ≤ 1 := measureReal_le_one
    have h16 : 0 ≤ ν.real (A ∩ I) := measureReal_nonneg
    have hp0 : 0 ≤ p := measureReal_nonneg.trans hp
    have h17 : (p + 2 * δ) * ν.real (A ∩ I) ≤ (p + 2 * δ) * 1 := by gcongr
    linarith
  rw [abs_le]
  constructor
  · linarith [key A hA]
  · have h1 := key Aᶜ hA.compl
    have h2 := probReal_add_probReal_compl (μ := μ) hA
    have h3 := probReal_add_probReal_compl (μ := ν) hA
    linarith

/-- The logarithm of the ratio of the two densities. -/
lemma chi_ratio {h : ℕ} (hh : 0 < h) {r v : ℝ} (hr : r = √h * (1 + v)) (hv : -1 < v) :
    chiWeight h r = √h ^ (h - 1) * Real.exp (-(h / 2 : ℝ)) * Real.exp (-(r - √h) ^ 2)
      * Real.exp (h * (Real.log (1 + v) - v + v ^ 2 / 2) - Real.log (1 + v)) := by
  have hv0 : 0 < 1 + v := by linarith
  have h1 : (1 + v) ^ (h - 1) = Real.exp ((h - 1 : ℝ) * Real.log (1 + v)) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hv0, ← Real.rpow_natCast, Nat.cast_sub hh]
    simp
  have h2 : √(h : ℝ) ^ 2 = h := Real.sq_sqrt (Nat.cast_nonneg h)
  rw [chiWeight, hr, mul_pow, h1, mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  congr 2
  have h3 : (√(h : ℝ) * (1 + v)) ^ 2 = h * (1 + v) ^ 2 := by rw [mul_pow, h2]
  have h4 : (√(h : ℝ) * (1 + v) - √h) ^ 2 = h * v ^ 2 := by
    rw [show √(h : ℝ) * (1 + v) - √h = √h * v by ring, mul_pow, h2]
  rw [h3, h4]; ring

lemma log_third {v : ℝ} (hv : |v| ≤ 1 / 2) : |Real.log (1 + v) - v + v ^ 2 / 2| ≤ 2 * |v| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -v) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  have h2 : |v| ^ (2 + 1) / (1 - |v|) ≤ 2 * |v| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ |v| ^ 3 := by positivity
    norm_num
    nlinarith
  refine (le_of_eq ?_).trans (h.trans h2)
  congr 1; norm_num; ring

lemma log_first {v : ℝ} (hv : |v| ≤ 1 / 2) : |Real.log (1 + v)| ≤ 2 * |v| := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -v) (by rw [abs_neg]; linarith) 0
  simp only [Finset.sum_range_zero, abs_neg, sub_neg_eq_add, zero_add, pow_one] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg v]

section Length

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma std_norm_cheb' {h : ℕ} (hh : 0 < h) (hE : finrank ℝ E = h) {X : ℝ} (hX : 0 < X) :
    stdGaussian E {z | X * √h ≤ |‖z‖ ^ 2 - h|} ≤ ENNReal.ofReal (96 / X ^ 2) := by
  subst hE
  refine le_trans (le_of_eq ?_) (std_norm_cheb hh hX)
  rw [← stdGaussian_map (stdOrthonormalBasis ℝ E).repr, Measure.map_apply
    (stdOrthonormalBasis ℝ E).repr.continuous.measurable
    (measurableSet_le (by fun_prop) (by fun_prop))]
  congr 1
  ext z
  simp only [mem_ofPred_eq, mem_preimage, LinearIsometryEquiv.norm_map]

lemma length_tail {h : ℕ} (hh : 0 < h) (hE : finrank ℝ E = h) {M : ℝ} (hM : 0 < M) :
    stdGaussian E {z | M < |‖z‖ - √h|} ≤ ENNReal.ofReal (96 / M ^ 2) := by
  refine (measure_mono fun z hz => ?_).trans (std_norm_cheb' hh hE hM)
  have hz : M < |‖z‖ - √h| := hz
  have hhs : √(h : ℝ) ^ 2 = h := Real.sq_sqrt (Nat.cast_nonneg h)
  change M * √h ≤ |‖z‖ ^ 2 - h|
  have h1 : ‖z‖ ^ 2 - h = (‖z‖ - √h) * (‖z‖ + √h) := by
    rw [show (‖z‖ - √h) * (‖z‖ + √h) = ‖z‖ ^ 2 - √h ^ 2 by ring, hhs]
  have h2 : 0 ≤ ‖z‖ + √h := by positivity
  rw [h1, abs_mul, abs_of_nonneg h2]
  have h3 : √h ≤ ‖z‖ + √h := by linarith [norm_nonneg z]
  gcongr

/-- The length of a standard Gaussian vector is almost normal, with a polynomial error in all
events. -/
theorem chi_normal {h : ℕ} (hh : 0 < h) (hE : finrank ℝ E = h) {M : ℝ} (hM : 1 ≤ M)
    (hMh : 2 * M ≤ √h) {A : Set ℝ} (hA : MeasurableSet A) :
    |((stdGaussian E).map norm).real A - (gaussianReal (√h) (1 / 2)).real A|
      ≤ 97 / M ^ 2 + 8 * M ^ 3 / √h := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by rw [hE]; exact hh)
  have : IsProbabilityMeasure ((stdGaussian E).map norm) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  obtain ⟨c, hc, hF⟩ := radial_law (E := E)
  rw [hE] at hF
  have hs : 0 < √(h : ℝ) := by linarith
  have hhs : √(h : ℝ) ^ 2 = h := Real.sq_sqrt (Nat.cast_nonneg h)
  set I := {r : ℝ | |r - √h| ≤ M} with hI
  have hIm : MeasurableSet I := measurableSet_le (by fun_prop) (by fun_prop)
  have hI0 : I ⊆ Ioi 0 := fun r hr => by
    have := (abs_le.1 (show |r - √h| ≤ M from hr)).1
    change 0 < r; linarith
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by push_cast; ring
  have hvar : (1 / 2 : ℝ≥0) ≠ 0 := by positivity
  have hpi := Real.pi_pos
  have hmain := ratio_compare (μ := (stdGaussian E).map norm) (ν := gaussianReal (√h) (1 / 2)) hc
    (measurable_chiWeight h) (measurable_gaussianPDFReal (√h) (1 / 2)) hIm (fun A hA hAI => by
      rw [← lintegral_indicator_one hA, lintegral_map (by fun_prop) (by fun_prop),
        hF _ (by fun_prop)]
      congr 1
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hA]
      refine lintegral_congr fun r => ?_
      by_cases hr : r ∈ A
      · simp [hr, hI0 (hAI hr)]
      · simp [hr])
    (fun A _ => gaussianReal_apply _ hvar A)
    (K := √h ^ (h - 1) * Real.exp (-(h / 2 : ℝ)) * √(2 * Real.pi * (1 / 2)))
    (δ := 4 * M ^ 3 / √h) (p := 96 / M ^ 2) (q := 1 / M ^ 2) (by positivity) (by positivity)
    (fun r hr => ?_) (fun r hr => ?_) ?_ ?_ hA
  · refine hmain.trans (le_of_eq ?_); ring
  all_goals try
    have hr' : |r - √h| ≤ M := hr
    set v := (r - √h) / √h with hv
    have hrv : r = √h * (1 + v) := by rw [hv]; field_simp; ring
    have hv1 : |v| ≤ M / √h := by rw [hv, abs_div, abs_of_pos hs]; gcongr
    have hv2 : |v| ≤ 1 / 2 := hv1.trans (by rw [div_le_iff₀ hs]; linarith)
    have hvl : -1 < v := by linarith [(abs_le.1 hv2).1]
    have hδ : |h * (Real.log (1 + v) - v + v ^ 2 / 2) - Real.log (1 + v)| ≤ 4 * M ^ 3 / √h := by
      have h1 : |(h : ℝ) * (Real.log (1 + v) - v + v ^ 2 / 2)| ≤ h * (2 * (M / √h) ^ 3) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
        gcongr
        exact (log_third hv2).trans (by gcongr)
      have h2 : (h : ℝ) * (2 * (M / √h) ^ 3) = 2 * M ^ 3 / √h := by
        nth_rewrite 1 [← hhs]; field_simp
      have h3 : |Real.log (1 + v)| ≤ 2 * M ^ 3 / √h := by
        refine (log_first hv2).trans ?_
        have h4 : M ≤ M ^ 3 := by nlinarith [sq_nonneg M]
        calc 2 * |v| ≤ 2 * (M / √h) := by gcongr
          _ ≤ 2 * (M ^ 3 / √h) := by gcongr
          _ = _ := by ring
      calc _ ≤ 2 * M ^ 3 / √h + 2 * M ^ 3 / √h := (abs_sub _ _).trans (by linarith)
        _ = _ := by ring
    have hpdf : gaussianPDFReal (√h) (1 / 2) r
        = (√(2 * Real.pi * (1 / 2)))⁻¹ * Real.exp (-(r - √h) ^ 2) := by
      rw [gaussianPDFReal, hhalf]; congr 2; ring
    rw [chi_ratio hh hrv hvl, hpdf]
    have hsp : 0 < √(2 * Real.pi * (1 / 2)) := by positivity
  · calc _ = √h ^ (h - 1) * Real.exp (-(h / 2 : ℝ)) * Real.exp (-(r - √h) ^ 2)
          * Real.exp (-(4 * M ^ 3 / √h)) := by field_simp
      _ ≤ _ := by gcongr; exact (abs_le.1 hδ).1
  · calc _ ≤ √h ^ (h - 1) * Real.exp (-(h / 2 : ℝ)) * Real.exp (-(r - √h) ^ 2)
          * Real.exp (4 * M ^ 3 / √h) := by gcongr; exact (abs_le.1 hδ).2
      _ = _ := by field_simp
  · rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [Measure.map_apply (by fun_prop) hIm.compl]
    refine le_trans (measure_mono fun z hz => ?_) (length_tail hh hE (by linarith))
    simpa [hI] using hz
  · rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have h1 := meas_ge_le_variance_div_sq (μ := gaussianReal (√h) (1 / 2)) (X := id)
      (memLp_id_gaussianReal' 2 (by simp)) (c := M) (by linarith)
    rw [variance_id_gaussianReal, hhalf] at h1
    simp only [id, integral_id_gaussianReal] at h1
    refine le_trans (measure_mono fun r hr => ?_) (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    · have h2 : ¬ |r - √h| ≤ M := hr
      exact (not_le.1 h2).le
    · gcongr; norm_num

end Length

end AdaptiveSpike
