import SpikeBase

/-! # Gaussian vectors: density, shifts and volume preserving linear maps -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal NNReal RealInnerProductSpace

namespace AdaptiveSpike

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The normalizing constant of the standard Gaussian density. -/
noncomputable def gaussNorm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  (Real.pi / (1 / 2)) ^ (finrank ℝ E / 2 : ℝ)

lemma gaussNorm_pos : 0 < gaussNorm E := by unfold gaussNorm; positivity

/-- The standard Gaussian density. -/
noncomputable def gaussDensity (x : E) : ℝ := (gaussNorm E)⁻¹ * Real.exp (-(1 / 2) * ‖x‖ ^ 2)

lemma gaussDensity_nonneg (x : E) : 0 ≤ gaussDensity x := by
  have := gaussNorm_pos (E := E); unfold gaussDensity; positivity

@[fun_prop]
lemma measurable_gaussDensity : Measurable (gaussDensity (E := E)) := by
  unfold gaussDensity; fun_prop

lemma integrable_gaussDensity : Integrable (gaussDensity (E := E)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (1 / 2 : ℂ))
    (by norm_num) 0 0
  have h2 := h.re.const_mul (gaussNorm E)⁻¹
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussDensity, zero_mul, add_zero]
  congr 1
  rw [show (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2) = ((-(1 / 2) * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
  exact (Complex.exp_ofReal_re _)

/-- The standard Gaussian measure has its usual density. -/
theorem std_density :
    stdGaussian E = volume.withDensity fun x => ENNReal.ofReal (gaussDensity x) := by
  have hfin : IsFiniteMeasure ((volume : Measure E).withDensity
      fun x => ENNReal.ofReal (gaussDensity x)) :=
    isFiniteMeasure_withDensity_ofReal integrable_gaussDensity.2
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (by simp)]
  have hb : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) hb Complex.I t
  have hc : ((Real.pi : ℂ) / (1 / 2)) ^ ((finrank ℝ E : ℂ) / 2) = (gaussNorm E : ℂ) := by
    unfold gaussNorm
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [hc] at h
  have h3 : ∀ x : E, (ENNReal.ofReal (gaussDensity x)).toReal • Complex.exp (⟪x, t⟫ * Complex.I)
      = ((gaussNorm E)⁻¹ : ℂ) * Complex.exp (-(1 / 2) * ‖x‖ ^ 2 + Complex.I * ⟪t, x⟫) := by
    intro x
    rw [ENNReal.toReal_ofReal (gaussDensity_nonneg x), Complex.exp_add]
    simp only [gaussDensity, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_exp]
    rw [real_inner_comm x t]
    push_cast
    ring_nf
  simp_rw [h3]
  rw [integral_const_mul, h]
  have hne : (gaussNorm E : ℂ) ≠ 0 := by exact_mod_cast (gaussNorm_pos (E := E)).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  congr 1
  rw [Complex.I_sq]; ring

lemma lintegral_std (F : E → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂(stdGaussian E) = ∫⁻ x, ENNReal.ofReal (gaussDensity x) * F x := by
  rw [std_density, lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop) hF]
  rfl

/-- Translation of the standard Gaussian. -/
theorem lintegral_std_shift (s : E) (F : E → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F (x + s) ∂(stdGaussian E)
      = ∫⁻ x, ENNReal.ofReal (Real.exp (⟪s, x⟫ - ‖s‖ ^ 2 / 2)) * F x ∂(stdGaussian E) := by
  rw [lintegral_std _ (by fun_prop), lintegral_std _ (by fun_prop)]
  rw [← lintegral_add_right_eq_self
    (fun x => ENNReal.ofReal (gaussDensity x)
      * (ENNReal.ofReal (Real.exp (⟪s, x⟫ - ‖s‖ ^ 2 / 2)) * F x)) s]
  refine lintegral_congr fun x => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussDensity_nonneg _)]
  congr 2
  unfold gaussDensity
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm s x]
  ring

theorem lintegral_std_exp (s : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (⟪s, x⟫ - ‖s‖ ^ 2 / 2)) ∂(stdGaussian E) = 1 := by
  have h := lintegral_std_shift s (fun _ : E => 1) measurable_const
  simpa using h.symm

/-- The change of variables for a linear map of determinant one. -/
theorem lintegral_std_linear (B : E →ₗ[ℝ] E) (hB : LinearMap.det B = 1) (F : E → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ x, F x ∂(stdGaussian E) = ∫⁻ x, ENNReal.ofReal (gaussDensity (B x)) * F (B x) := by
  have hBc : Continuous B := B.continuous_of_finiteDimensional
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E)
    (f := B) (by rw [hB]; norm_num)
  rw [hB] at hmap
  simp only [inv_one, abs_one, ENNReal.ofReal_one, one_smul] at hmap
  rw [lintegral_std _ hF]
  conv_lhs => rw [← hmap]
  rw [lintegral_map (by fun_prop) hBc.measurable]

end AdaptiveSpike
