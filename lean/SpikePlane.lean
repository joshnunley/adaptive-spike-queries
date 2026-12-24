import SpikeLaw
import SpikeRotation

/-! # The uniform law tilted by a quadratic form -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

lemma iso_of_norm (L : Vec d →ₗ[ℝ] Vec d) (h : ∀ v, ‖L v‖ = ‖v‖) :
    ∃ O : Vec d ≃ₗᵢ[ℝ] Vec d, ∀ v, O v = L v :=
  ⟨LinearIsometry.toLinearIsometryEquiv ⟨L, h⟩ rfl, fun _ => rfl⟩

/-- Two orthonormal eigenvectors. -/
structure Eig (S : Vec d →ₗ[ℝ] Vec d) (p q : Vec d) (θ φ : ℝ) : Prop where
  sym : S.IsSymmetric
  np : ‖p‖ = 1
  nq : ‖q‖ = 1
  pq : ⟪p, q⟫ = 0
  ep : S p = θ • p
  eq : S q = φ • q

namespace Eig

variable {S : Vec d →ₗ[ℝ] Vec d} {p q : Vec d} {θ φ : ℝ} (h : Eig S p q θ φ)
include h

/-- Move the two coordinates: the norm and the quadratic form. -/
lemma move (v : Vec d) (α β : ℝ) :
    ‖v + α • p + β • q‖ ^ 2 = ‖v‖ ^ 2 + ((⟪p, v⟫ + α) ^ 2 - ⟪p, v⟫ ^ 2) + ((⟪q, v⟫ + β) ^ 2 - ⟪q, v⟫ ^ 2) ∧
      ⟪v + α • p + β • q, S (v + α • p + β • q)⟫ = ⟪v, S v⟫
        + θ * ((⟪p, v⟫ + α) ^ 2 - ⟪p, v⟫ ^ 2) + φ * ((⟪q, v⟫ + β) ^ 2 - ⟪q, v⟫ ^ 2) := by
  have pp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.np]; norm_num
  have qq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.nq]; norm_num
  have qp : ⟪q, p⟫ = 0 := by rw [real_inner_comm]; exact h.pq
  have pv := real_inner_comm v p
  have qv := real_inner_comm v q
  have e1 : ⟪p, S v⟫ = θ * ⟪p, v⟫ := by rw [← h.sym p v, h.ep, inner_smul_left]; rfl
  have e2 : ⟪q, S v⟫ = φ * ⟪q, v⟫ := by rw [← h.sym q v, h.eq, inner_smul_left]; rfl
  constructor
  · rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, pp, qq, h.pq, qp, pv, qv,
      conj_trivial]
    ring
  · simp only [map_add, map_smul, h.ep, h.eq, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      pp, qq, h.pq, qp, pv, qv, e1, e2, conj_trivial]
    ring

lemma coords (v : Vec d) (α β : ℝ) : ⟪p, v + α • p + β • q⟫ = ⟪p, v⟫ + α ∧ ⟪q, v + α • p + β • q⟫ = ⟪q, v⟫ + β := by
  have pp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.np]; norm_num
  have qq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.nq]; norm_num
  have qp : ⟪q, p⟫ = 0 := by rw [real_inner_comm]; exact h.pq
  simp only [inner_add_right, inner_smul_right, pp, qq, h.pq, qp, mul_one, mul_zero, add_zero, and_self]

/-- A linear map that moves the two coordinates. -/
lemma shift_map (α β : Vec d →ₗ[ℝ] ℝ) (hn : ∀ v, (⟪p, v⟫ + α v) ^ 2 + (⟪q, v⟫ + β v) ^ 2 = ⟪p, v⟫ ^ 2 + ⟪q, v⟫ ^ 2) :
    ∃ O : Vec d ≃ₗᵢ[ℝ] Vec d, ∀ v, O v = v + α v • p + β v • q := by
  have hL : ∀ v, (LinearMap.id + α.smulRight p + β.smulRight q : Vec d →ₗ[ℝ] Vec d) v = v + α v • p + β v • q := fun v => rfl
  obtain ⟨O, hO⟩ := iso_of_norm (LinearMap.id + α.smulRight p + β.smulRight q) fun v => by
    have h1 := (h.move v (α v) (β v)).1
    rw [hL]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [h1]; linarith [hn v]
  exact ⟨O, fun v => (hO v).trans (hL v)⟩

/-- The rotation in the plane of the two eigenvectors. -/
lemma spin (t : ℝ) : ∃ O : Vec d ≃ₗᵢ[ℝ] Vec d, ∀ v,
    ⟪p, O v⟫ = turnX ⟪p, v⟫ ⟪q, v⟫ t ∧ ⟪q, O v⟫ = turnY ⟪p, v⟫ ⟪q, v⟫ t ∧
      ⟪O v, S (O v)⟫ = ⟪v, S v⟫ + (θ - φ) * (turnX ⟪p, v⟫ ⟪q, v⟫ t ^ 2 - ⟪p, v⟫ ^ 2) := by
  have cs := Real.sin_sq_add_cos_sq t
  have hsum : ∀ x z : ℝ, turnX x z t ^ 2 + turnY x z t ^ 2 = x ^ 2 + z ^ 2 := fun x z => by
    unfold turnX turnY; linear_combination (x ^ 2 + z ^ 2) * cs
  obtain ⟨O, hO⟩ := h.shift_map
    ((Real.cos t - 1) • (innerₛₗ ℝ p : Vec d →ₗ[ℝ] ℝ) + Real.sin t • (innerₛₗ ℝ q : Vec d →ₗ[ℝ] ℝ))
    ((Real.cos t - 1) • (innerₛₗ ℝ q : Vec d →ₗ[ℝ] ℝ) - Real.sin t • (innerₛₗ ℝ p : Vec d →ₗ[ℝ] ℝ)) fun v => by
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, innerₛₗ_apply_apply, smul_eq_mul]
      linear_combination (⟪p, v⟫ ^ 2 + ⟪q, v⟫ ^ 2) * cs
  refine ⟨O, fun v => ?_⟩
  have h1 := h.coords v (turnX ⟪p, v⟫ ⟪q, v⟫ t - ⟪p, v⟫) (turnY ⟪p, v⟫ ⟪q, v⟫ t - ⟪q, v⟫)
  have h2 := (h.move v (turnX ⟪p, v⟫ ⟪q, v⟫ t - ⟪p, v⟫) (turnY ⟪p, v⟫ ⟪q, v⟫ t - ⟪q, v⟫)).2
  have h3 := hsum ⟪p, v⟫ ⟪q, v⟫
  have h4 : O v = v + (turnX ⟪p, v⟫ ⟪q, v⟫ t - ⟪p, v⟫) • p + (turnY ⟪p, v⟫ ⟪q, v⟫ t - ⟪q, v⟫) • q := by
    rw [hO]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, innerₛₗ_apply_apply, smul_eq_mul]
    have a1 : (Real.cos t - 1) * ⟪p, v⟫ + Real.sin t * ⟪q, v⟫ = turnX ⟪p, v⟫ ⟪q, v⟫ t - ⟪p, v⟫ := by
      unfold turnX; ring
    have a2 : (Real.cos t - 1) * ⟪q, v⟫ - Real.sin t * ⟪p, v⟫ = turnY ⟪p, v⟫ ⟪q, v⟫ t - ⟪q, v⟫ := by
      unfold turnY; ring
    rw [a1, a2]
  simp only [add_sub_cancel] at h1 h2
  rw [h4]
  refine ⟨h1.1, h1.2, ?_⟩
  rw [h2]; linear_combination φ * h3

/-- The reflection of the second eigenvector. -/
lemma mirror : ∃ O : Vec d ≃ₗᵢ[ℝ] Vec d, ⟪q, O q⟫ = -1 ∧
    ∀ v, ⟪q, O v⟫ = -⟪q, v⟫ ∧ (∀ w, ⟪q, w⟫ = 0 → ⟪w, O v⟫ = ⟪w, v⟫) ∧ ⟪O v, S (O v)⟫ = ⟪v, S v⟫ := by
  obtain ⟨O, hO⟩ := h.shift_map 0 ((-2 : ℝ) • (innerₛₗ ℝ q : Vec d →ₗ[ℝ] ℝ)) fun v => by
    simp only [LinearMap.zero_apply, LinearMap.smul_apply, innerₛₗ_apply_apply, smul_eq_mul]
    ring
  have h4 : ∀ v, O v = v + (0 : ℝ) • p + (-⟪q, v⟫ - ⟪q, v⟫) • q := fun v => by
    rw [hO]
    simp only [LinearMap.zero_apply, LinearMap.smul_apply, innerₛₗ_apply_apply, smul_eq_mul]
    rw [show -2 * ⟪q, v⟫ = -⟪q, v⟫ - ⟪q, v⟫ by ring]
  have h5 : ∀ v, ⟪q, O v⟫ = -⟪q, v⟫ := fun v => by
    rw [h4, (h.coords v 0 (-⟪q, v⟫ - ⟪q, v⟫)).2]; ring
  refine ⟨O, ?_, fun v => ⟨h5 v, fun w hw => ?_, ?_⟩⟩
  · rw [h5, real_inner_self_eq_norm_sq, h.nq]; norm_num
  · rw [h4, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm q w, hw]; ring
  · rw [h4, (h.move v 0 (-⟪q, v⟫ - ⟪q, v⟫)).2]; ring

end Eig

/-- The exponent: a quadratic form at the direction of `v`. -/
noncomputable def expo (K : ℝ) (S : Vec d →ₗ[ℝ] Vec d) (v : Vec d) : ℝ := K / 2 * ⟪unitize v, S (unitize v)⟫

lemma norm_unitize_le (v : Vec d) : ‖unitize v‖ ≤ 1 := by
  by_cases h : v = 0
  · simp [unitize, h]
  · exact (norm_unitize h).le

lemma measurable_expo (K : ℝ) (S : Vec d →ₗ[ℝ] Vec d) : Measurable (expo K S) := by
  have h1 : Measurable S := S.continuous_of_finiteDimensional.measurable
  unfold expo
  exact ((measurable_unitize.inner (h1.comp measurable_unitize)).const_mul _)

lemma expo_bound (K : ℝ) (S : Vec d →ₗ[ℝ] Vec d) : ∃ C, ∀ v, |expo K S v| ≤ C := by
  refine ⟨|K / 2| * ‖S.toContinuousLinearMap‖, fun v => ?_⟩
  rw [expo, abs_mul]
  gcongr
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 := norm_unitize_le v
  have h2 : ‖S (unitize v)‖ ≤ ‖S.toContinuousLinearMap‖ * ‖unitize v‖ := S.toContinuousLinearMap.le_opNorm _
  calc _ ≤ 1 * (‖S.toContinuousLinearMap‖ * 1) := by
        refine mul_le_mul h1 (h2.trans ?_) (norm_nonneg _) zero_le_one
        gcongr
    _ = _ := by ring

/-- The total mass of the tilted law. -/
noncomputable def mass (K : ℝ) (S : Vec d →ₗ[ℝ] Vec d) : ℝ := ∫ v, Real.exp (expo K S v) ∂(sphereLaw (Vec d))

lemma integrable_expo (K : ℝ) (S : Vec d →ₗ[ℝ] Vec d) :
    Integrable (fun v => Real.exp (expo K S v)) (sphereLaw (Vec d)) := by
  obtain ⟨C, hC⟩ := expo_bound K S
  refine Integrable.of_bound (measurable_expo K S).exp.aestronglyMeasurable (Real.exp C) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC v))

lemma mass_pos (K : ℝ) (S : Vec d →ₗ[ℝ] Vec d) : 0 < mass K S := by
  obtain ⟨C, hC⟩ := expo_bound K S
  have h1 : ∫ _, Real.exp (-C) ∂(sphereLaw (Vec d)) ≤ mass K S := by
    refine integral_mono (integrable_const _) (integrable_expo K S) fun v => ?_
    exact Real.exp_le_exp.2 (abs_le.1 (hC v)).1
  rw [integral_const] at h1
  simp only [probReal_univ, one_smul] at h1
  exact (Real.exp_pos _).trans_le h1

/-- The uniform law with density proportional to the exponential of the quadratic form. -/
noncomputable def tilted (K : ℝ) (S : Vec d →ₗ[ℝ] Vec d) : Measure (Vec d) :=
  (sphereLaw (Vec d)).withDensity fun v => ENNReal.ofReal (Real.exp (expo K S v - Real.log (mass K S)))

lemma tilted_integral (K : ℝ) (S : Vec d →ₗ[ℝ] Vec d) (f : Vec d → ℝ) :
    ∫ v, f v ∂(tilted K S) = ∫ v, f v * Real.exp (expo K S v - Real.log (mass K S)) ∂(sphereLaw (Vec d)) := by
  rw [tilted, integral_withDensity_eq_integral_toReal_smul
    ((measurable_expo K S).sub_const _).exp.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

lemma exp_norm (K : ℝ) (S : Vec d →ₗ[ℝ] Vec d) (v : Vec d) :
    Real.exp (expo K S v - Real.log (mass K S)) = Real.exp (expo K S v) / mass K S := by
  rw [Real.exp_sub, Real.exp_log (mass_pos K S)]

instance (K : ℝ) (S : Vec d →ₗ[ℝ] Vec d) : IsProbabilityMeasure (tilted K S) := by
  constructor
  rw [tilted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · simp only [exp_norm]
    rw [integral_div, ← mass, div_self (mass_pos K S).ne', ENNReal.ofReal_one]
  · simp only [exp_norm]; exact (integrable_expo K S).div_const _
  · exact Eventually.of_forall fun v => (Real.exp_pos _).le

lemma integral_sphere_rot (O : Vec d ≃ₗᵢ[ℝ] Vec d) (f : Vec d → ℝ) (hf : Measurable f) :
    ∫ v, f (O v) ∂(sphereLaw (Vec d)) = ∫ v, f v ∂(sphereLaw (Vec d)) := by
  have h := integral_map (μ := sphereLaw (Vec d)) O.continuous.measurable.aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [sphereLaw_map O] at h
  exact h.symm

end AdaptiveSpike
