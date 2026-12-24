import SpikeErrors

/-! # The average over the spike as an average over a white Gaussian vector -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

lemma measurable_logLR (x n : ℕ → Vec d) (l : ℝ) (T : ℕ) : Measurable fun v => logLR x n l v T := by
  unfold logLR; fun_prop

/-- **White hidden vector.** The likelihood ratio averaged over a uniform spike is the average of
`exp ell` over a standard Gaussian vector. -/
theorem Track.average_eq {T : ℕ} {x n f : ℕ → Vec d} (h : Track T x n f) (hd : 0 < d) (l : ℝ) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (logLR x n l v T)) ∂(sphereLaw (Vec d))
      = ∫⁻ g, ENNReal.ofReal (Real.exp (ell x n f l T g)) ∂(stdGaussian (Vec d)) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  set A := hid x (fun j => f (2 * j + 1)) l T with hA
  set B := unhid x (fun j => f (2 * j + 1)) l T with hB
  have hxq : ∀ i j, i ≤ j → j < T → ⟪x i, f (2 * j + 1)⟫ = 0 := fun i j hij hj => h.xq hij hj
  have hAB : ∀ y, A (B y) = y := fun y => hid_unhid hxq y
  have hBA : ∀ y, B (A y) = y := fun y => by
    have h1 : A * B = 1 := LinearMap.ext hAB
    have h2 := _root_.mul_eq_one_comm.1 h1
    exact congrArg (fun C : Vec d →ₗ[ℝ] Vec d => C y) h2
  have hAm : Measurable A := A.continuous_of_finiteDimensional.measurable
  have hBm : Measurable B := B.continuous_of_finiteDimensional.measurable
  have mL := measurable_logLR x n l T
  have hA0 : ∀ y, y ≠ 0 → A y ≠ 0 := fun y hy h0 => hy (by rw [← hBA y, h0, map_zero])
  have hB0 : ∀ y, y ≠ 0 → B y ≠ 0 := fun y hy h0 => hy (by rw [← hAB y, h0, map_zero])
  have key := sphereLaw_projective B A (det_unhid hxq) hAB (fun v =>
    ENNReal.ofReal (‖B v‖ ^ finrank ℝ (Vec d)) * ENNReal.ofReal (Real.exp (logLR x n l v T)))
    (by fun_prop)
  have h1 : ∫⁻ v, ENNReal.ofReal ((‖B v‖ ^ finrank ℝ (Vec d))⁻¹)
        * (ENNReal.ofReal (‖B v‖ ^ finrank ℝ (Vec d)) * ENNReal.ofReal (Real.exp (logLR x n l v T)))
        ∂(sphereLaw (Vec d))
      = ∫⁻ v, ENNReal.ofReal (Real.exp (logLR x n l v T)) ∂(sphereLaw (Vec d)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [sphereLaw_norm (E := Vec d)] with v hv
    have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; norm_num at hv
    have hp : 0 < ‖B v‖ ^ finrank ℝ (Vec d) := pow_pos (norm_pos_iff.2 (hB0 v hv0)) _
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hp).le, inv_mul_cancel₀ hp.ne']
    simp
  rw [h1] at key
  rw [← key, lintegral_sphereLaw _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [std_ne_zero (E := Vec d)] with g hg
  have hn : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hAn : 0 < ‖A g‖ := norm_pos_iff.2 (hA0 g hg)
  have hu : unitize (A (unitize g)) = unitize (A g) := by
    rw [show A (unitize g) = ‖g‖⁻¹ • A g by simp [unitize], unitize_smul (inv_pos.2 hn)]
  have hBu : ‖B (unitize (A g))‖ = (‖A g‖ / ‖g‖)⁻¹ := by
    rw [unitize, map_smul, hBA, norm_smul, norm_inv, norm_norm, inv_div]; field_simp
  have hr : 0 < ‖A g‖ / ‖g‖ := by positivity
  rw [hu, hBu, finrank_euclideanSpace_fin, ← ENNReal.ofReal_mul (by positivity), ell, ← hA]
  congr 1
  rw [Real.exp_sub, inv_pow, mul_comm, div_eq_mul_inv]
  congr 2
  rw [← Real.log_pow, Real.exp_log (by positivity)]

end AdaptiveSpike
