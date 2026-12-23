import SpikeGauss

/-! # The uniform law on the unit sphere and its image under a volume preserving linear map -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace AdaptiveSpike

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Divide by the norm. The zero vector is sent to itself. -/
noncomputable def unitize (x : E) : E := ‖x‖⁻¹ • x

@[fun_prop]
lemma measurable_unitize : Measurable (unitize (E := E)) := by unfold unitize; fun_prop

lemma norm_unitize {x : E} (hx : x ≠ 0) : ‖unitize x‖ = 1 := by
  rw [unitize, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

lemma unitize_smul {c : ℝ} (hc : 0 < c) (x : E) : unitize (c • x) = unitize x := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [unitize, unitize, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1; field_simp

lemma unitize_unit {x : E} (hx : ‖x‖ = 1) : unitize x = x := by simp [unitize, hx]

/-- The uniform law on the unit sphere: a standard Gaussian vector divided by its norm. -/
noncomputable def sphereLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] : Measure E :=
  (stdGaussian E).map unitize

instance : IsProbabilityMeasure (sphereLaw E) :=
  Measure.isProbabilityMeasure_map measurable_unitize.aemeasurable

lemma lintegral_sphereLaw (F : E → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ v, F v ∂(sphereLaw E) = ∫⁻ x, F (unitize x) ∂(stdGaussian E) := by
  rw [sphereLaw, lintegral_map hF measurable_unitize]

lemma std_ne_zero [Nontrivial E] : ∀ᵐ x ∂(stdGaussian E), x ≠ 0 := by
  rw [std_density]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  exact compl_mem_ae_iff.2 (measure_singleton 0)

lemma sphereLaw_norm [Nontrivial E] : ∀ᵐ v ∂(sphereLaw E), ‖v‖ = 1 := by
  rw [sphereLaw, ae_map_iff measurable_unitize.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)]
  filter_upwards [std_ne_zero] with x hx using norm_unitize hx

/-- The uniform law is invariant under every orthogonal map. -/
theorem sphereLaw_map (O : E ≃ₗᵢ[ℝ] E) : (sphereLaw E).map O = sphereLaw E := by
  have h : (O ∘ unitize : E → E) = unitize ∘ O := by
    ext x; simp [unitize, O.norm_map]
  rw [sphereLaw, Measure.map_map O.continuous.measurable measurable_unitize, h,
    ← Measure.map_map measurable_unitize O.continuous.measurable, stdGaussian_map]

/-- Polar coordinates for nonnegative functions. -/
theorem lintegral_polar [Nontrivial E] (H : E → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ x, H x = ∫⁻ v : Metric.sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * H (r • (v : E)))
        ∂((volume : Measure E).toSphere) := by
  have mp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have h1 : ∫⁻ x, H x = ∫⁻ x : ({0}ᶜ : Set E), H x ∂((volume : Measure E).comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl,
      setLIntegral_congr (t := univ) (by simp [ae_eq_univ]), setLIntegral_univ]
  have h2 : ∀ x : ({0}ᶜ : Set E), H x =
      (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) => H ((p.2 : ℝ) • (p.1 : E)))
        (homeomorphUnitSphereProd E x) := by
    intro x
    have hx : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ hx]
  have hm : Measurable fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) =>
      H ((p.2 : ℝ) • (p.1 : E)) := by fun_prop
  rw [h1]
  simp_rw [h2]
  rw [mp.lintegral_comp hm, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun v => ?_
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_subtype_comap measurableSet_Ioi]
  rfl

/-- The radial Gaussian integral. -/
lemma lintegral_radial (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * ENNReal.ofReal (Real.exp (-(1 / 2) * (r * c) ^ 2))
      = ENNReal.ofReal ((c ^ (n + 1))⁻¹) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * ENNReal.ofReal (Real.exp (-(1 / 2) * r ^ 2)) := by
  have key : ∀ b : ℝ, 0 < b →
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ n) * ENNReal.ofReal (Real.exp (-b * r ^ 2))
        = ENNReal.ofReal (b ^ (-((n : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2)) := by
    intro b hb
    have hn : (-1 : ℝ) < n := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)
    rw [← integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2) hn hb,
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_rpow_mul_exp_neg_mul_rpow hn (by norm_num) hb)]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_natCast, Real.rpow_two]
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
      have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
      simp only [Pi.zero_apply]; positivity
  have h1 : ∀ r : ℝ, -(1 / 2 : ℝ) * (r * c) ^ 2 = -(c ^ 2 / 2) * r ^ 2 := by intro r; ring
  simp_rw [h1]
  rw [key _ (by positivity), key _ (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2 : (c ^ 2 / 2 : ℝ) ^ (-((n : ℝ) + 1) / 2)
      = (c ^ (n + 1))⁻¹ * (1 / 2 : ℝ) ^ (-((n : ℝ) + 1) / 2) := by
    rw [show (c ^ 2 / 2 : ℝ) = c ^ 2 * (1 / 2) by ring, Real.mul_rpow (by positivity) (by norm_num)]
    congr 1
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le, ← Real.rpow_natCast c (n + 1),
      ← Real.rpow_neg hc.le]
    congr 1; push_cast; ring
  rw [h2]; ring

/-- The projective image of the uniform law under a linear map of determinant one. Here `B` is the
inverse of the map that is applied. -/
theorem sphereLaw_projective [Nontrivial E] (B A : E →ₗ[ℝ] E) (hB : LinearMap.det B = 1)
    (hAB : ∀ x, A (B x) = x) (F : E → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ v, F (unitize (A v)) ∂(sphereLaw E)
      = ∫⁻ v, ENNReal.ofReal ((‖B v‖ ^ finrank ℝ E)⁻¹) * F v ∂(sphereLaw E) := by
  have hAm : Measurable A := A.continuous_of_finiteDimensional.measurable
  have hBm : Measurable B := B.continuous_of_finiteDimensional.measurable
  have hn : finrank ℝ E - 1 + 1 = finrank ℝ E := Nat.sub_add_cancel finrank_pos
  have hBne : ∀ v : E, v ≠ 0 → B v ≠ 0 := by
    intro v hv h; apply hv; rw [← hAB v, h, map_zero]
  rw [lintegral_sphereLaw _ (by fun_prop), lintegral_sphereLaw _ (by fun_prop)]
  have h1 : ∀ᵐ x ∂(stdGaussian E), F (unitize (A (unitize x))) = F (unitize (A x)) := by
    filter_upwards [std_ne_zero] with x hx
    rw [show A (unitize x) = ‖x‖⁻¹ • A x by simp [unitize],
      unitize_smul (inv_pos.2 (norm_pos_iff.2 hx))]
  rw [lintegral_congr_ae h1, lintegral_std_linear B hB (fun x => F (unitize (A x))) (by fun_prop)]
  simp_rw [hAB]
  rw [lintegral_std _ (by fun_prop), lintegral_polar _ (by fun_prop), lintegral_polar _ (by fun_prop)]
  refine lintegral_congr fun v => ?_
  have hv : ‖(v : E)‖ = 1 := by simp
  have hv0 : (v : E) ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hc : 0 < ‖B v‖ := norm_pos_iff.2 (hBne _ hv0)
  have hu : ∀ r : ℝ, r ∈ Ioi (0 : ℝ) → unitize (r • (v : E)) = v := fun r hr => by
    rw [unitize_smul hr, unitize_unit hv]
  have hg := (gaussNorm_pos (E := E)).le
  have e1 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
        (ENNReal.ofReal (gaussDensity (B (r • (v : E)))) * F (unitize (r • (v : E))))
      = ENNReal.ofReal (gaussNorm E)⁻¹ * F v *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
          ENNReal.ofReal (Real.exp (-(1 / 2) * (r * ‖B v‖) ^ 2)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [hu r hr, map_smul, gaussDensity, norm_smul, Real.norm_of_nonneg (le_of_lt hr),
      ENNReal.ofReal_mul (by positivity)]
    ring
  have e2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
        (ENNReal.ofReal (gaussDensity (r • (v : E))) *
          (ENNReal.ofReal ((‖B (unitize (r • (v : E)))‖ ^ finrank ℝ E)⁻¹) * F (unitize (r • (v : E)))))
      = ENNReal.ofReal (gaussNorm E)⁻¹ * F v * (ENNReal.ofReal ((‖B v‖ ^ finrank ℝ E)⁻¹) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
          ENNReal.ofReal (Real.exp (-(1 / 2) * r ^ 2))) := by
    rw [← mul_assoc, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [hu r hr, gaussDensity, norm_smul, Real.norm_of_nonneg (le_of_lt hr), hv, mul_one,
      ENNReal.ofReal_mul (by positivity)]
    ring
  rw [e1, e2, lintegral_radial _ hc, hn]

/-- A composition of shears has determinant one. The queries `x i` are orthogonal to the later
directions `q j`, `i ≤ j`. -/
theorem det_shear (x q : ℕ → E) (l : ℝ) (T : ℕ) (h : ∀ i j, i ≤ j → j < T → ⟪x i, q j⟫ = 0) :
    LinearMap.det (LinearMap.id - ∑ j ∈ Finset.range T,
      l • (LinearMap.toSpanSingleton ℝ E (q j)).comp (innerSL ℝ (x j)).toLinearMap) = 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    have ih := ih fun i j hij hj => h i j hij (by omega)
    set M := LinearMap.id - ∑ j ∈ Finset.range T,
      l • (LinearMap.toSpanSingleton ℝ E (q j)).comp (innerSL ℝ (x j)).toLinearMap with hM
    have hq : M (q T) = q T := by
      rw [hM]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply]
      rw [Finset.sum_eq_zero, sub_zero]
      intro j hj
      have := h j T (by simp at hj; omega) (by omega)
      simp [this]
    have hstep : LinearMap.id - ∑ j ∈ Finset.range (T + 1),
        l • (LinearMap.toSpanSingleton ℝ E (q j)).comp (innerSL ℝ (x j)).toLinearMap
        = M.comp (LinearMap.transvection (innerSL ℝ (x T)).toLinearMap (-(l • q T))) := by
      ext y
      rw [LinearMap.comp_apply, LinearMap.transvection.apply, map_add, map_smul, map_neg, map_smul,
        hq, hM, Finset.sum_range_succ]
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, smul_neg]
      rw [smul_comm l]
      abel
    rw [hstep, LinearMap.det_comp, ih, LinearMap.transvection.det]
    simp [h T T le_rfl (by omega), inner_smul_right]

end AdaptiveSpike
