import SpikePlane

/-! # Mixed moments of the tilted uniform law -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ} {S : Vec d →ₗ[ℝ] Vec d} {K : ℝ}

lemma expo_rot {O : Vec d ≃ₗᵢ[ℝ] Vec d} (hO : ∀ v, ⟪O v, S (O v)⟫ = ⟪v, S v⟫) (v : Vec d) :
    expo K S (O v) = expo K S v := by
  rw [expo, expo, unitize_rot, hO]

lemma tilted_rot {O : Vec d ≃ₗᵢ[ℝ] Vec d} (hO : ∀ v, ⟪O v, S (O v)⟫ = ⟪v, S v⟫) {f : Vec d → ℝ}
    (hf : Measurable f) : ∫ v, f (O v) ∂(tilted K S) = ∫ v, f v ∂(tilted K S) := by
  have h1 := integral_sphere_rot O (fun v => f v * Real.exp (expo K S v - Real.log (mass K S)))
    (hf.mul ((measurable_expo K S).sub_const _).exp)
  simp only [expo_rot hO] at h1
  rw [tilted_integral, tilted_integral]
  exact h1

lemma coord_measurable (p : Vec d) : Measurable fun v : Vec d => ⟪p, unitize v⟫ :=
  measurable_const.inner measurable_unitize

lemma coord_le {p : Vec d} (hp : ‖p‖ ≤ 1) (v : Vec d) : |⟪p, unitize v⟫| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_one₀ hp (norm_nonneg _) (norm_unitize_le v)

namespace Eig

variable {p q : Vec d} {θ φ : ℝ} (h : Eig S p q θ φ)
include h

lemma bessel (w : Vec d) : ⟪p, w⟫ ^ 2 + ⟪q, w⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
  have h1 := (h.move w (-⟪p, w⟫) (-⟪q, w⟫)).1
  have h2 := sq_nonneg ‖w + (-⟪p, w⟫) • p + (-⟪q, w⟫) • q‖
  rw [h1] at h2
  simp only [add_neg_cancel] at h2
  linarith

/-- The rotation argument bounds the mixed moment of two coordinates. -/
lemma pair_bound (hK : 0 ≤ K) (hφ : φ ≤ θ) :
    K * (θ - φ) * ∫ v, ⟪p, unitize v⟫ ^ 2 * ⟪q, unitize v⟫ ^ 2 ∂(tilted K S) ≤ 1 := by
  have mp := coord_measurable p
  have mq := coord_measurable q
  choose O hO using h.spin
  have hu : ∀ t v, unitize (O t v) = O t (unitize v) := fun t v => unitize_rot (O := O t) v
  refine rotated_bound (mul_nonneg hK (sub_nonneg.2 hφ)) (fun v => ⟪p, unitize v⟫) (fun v => ⟪q, unitize v⟫)
    (fun w => (h.bessel _).trans (pow_le_one₀ (norm_nonneg _) (norm_unitize_le w))) mp mq fun t => ?_
  refine rotated_law (ν := sphereLaw (Vec d)) (K * (θ - φ)) (fun v => ⟪p, unitize v⟫) (fun v => ⟪q, unitize v⟫)
    (fun v => expo K S v - Real.log (mass K S) - K * (θ - φ) * ⟪p, unitize v⟫ ^ 2 / 2) (fun t v => O t v) mp mq
    ((((measurable_expo K S).sub_const _)).sub (((mp.pow_const 2).const_mul _).div_const 2))
    (fun t w => ?_) (fun t w => ?_) (fun t w => ?_) (fun t f hf => integral_sphere_rot (O t) f hf)
    (fun f _ => ?_) t
  · rw [hu, (hO t _).1]
  · rw [hu, (hO t _).2.1]
  · rw [expo, hu, (hO t _).2.2, (hO t _).1, expo]; ring
  · rw [tilted_integral]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [sub_add_cancel]

/-- Mixed moments that are odd in one coordinate vanish. -/
lemma cross_zero {r : Vec d} (hr : ⟪q, r⟫ = 0) :
    ∫ v, ⟪p, unitize v⟫ ^ 2 * (⟪q, unitize v⟫ * ⟪r, unitize v⟫) ∂(tilted K S) = 0 := by
  obtain ⟨O, -, hO⟩ := h.mirror
  have hm : Measurable fun v : Vec d => ⟪p, unitize v⟫ ^ 2 * (⟪q, unitize v⟫ * ⟪r, unitize v⟫) :=
    ((coord_measurable p).pow_const 2).mul ((coord_measurable q).mul (coord_measurable r))
  have h1 := tilted_rot (K := K) (O := O) (fun v => (hO v).2.2) hm
  have h2 : ∀ v, ⟪p, unitize (O v)⟫ ^ 2 * (⟪q, unitize (O v)⟫ * ⟪r, unitize (O v)⟫)
      = -(⟪p, unitize v⟫ ^ 2 * (⟪q, unitize v⟫ * ⟪r, unitize v⟫)) := fun v => by
    rw [unitize_rot, (hO _).1, (hO _).2.1 r hr, (hO _).2.1 p (by rw [real_inner_comm]; exact h.pq)]; ring
  simp only [h2, integral_neg] at h1
  linarith

end Eig

/-- An orthonormal basis of eigenvectors whose value at `i₀` exceeds the others by `g`. -/
structure Gap (S : Vec d →ₗ[ℝ] Vec d) (b : OrthonormalBasis (Fin d) ℝ (Vec d)) (θ : Fin d → ℝ) (i₀ : Fin d)
    (g : ℝ) : Prop where
  sym : S.IsSymmetric
  eig : ∀ i, S (b i) = θ i • b i
  pos : 0 < g
  gap : ∀ i, i ≠ i₀ → g ≤ θ i₀ - θ i

namespace Gap

variable {b : OrthonormalBasis (Fin d) ℝ (Vec d)} {θ : Fin d → ℝ} {i₀ : Fin d} {g : ℝ} (h : Gap S b θ i₀ g)
include h

lemma pair {i j : Fin d} (hij : i ≠ j) : Eig S (b i) (b j) (θ i) (θ j) :=
  ⟨h.sym, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij, h.eig i, h.eig j⟩

/-- **The mixed moment of the leading coordinate and of any orthogonal direction is small.** -/
lemma moment (hK : 0 < K) {s : Vec d} (h0 : ⟪b i₀, s⟫ = 0) (hs : ‖s‖ ≤ 1) :
    ∫ v, ⟪b i₀, unitize v⟫ ^ 2 * ⟪s, unitize v⟫ ^ 2 ∂(tilted K S) ≤ 1 / (K * g) := by
  have hg := h.pos
  set m : Fin d → Fin d → ℝ := fun i j =>
    ∫ v, ⟪b i₀, unitize v⟫ ^ 2 * (⟪b i, unitize v⟫ * ⟪b j, unitize v⟫) ∂(tilted K S) with hm
  have hb : ∀ i v, |⟪b i, unitize v⟫| ≤ 1 := fun i v => coord_le (b.orthonormal.1 i).le v
  have hint : ∀ i j, Integrable (fun v => ⟪b i₀, unitize v⟫ ^ 2 * (⟪b i, unitize v⟫ * ⟪b j, unitize v⟫))
      (tilted K S) := fun i j => by
    refine Integrable.of_bound (((coord_measurable _).pow_const 2).mul
      ((coord_measurable _).mul (coord_measurable _))).aestronglyMeasurable 1 (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (hb i₀ v)) (by positivity)
      (mul_le_one₀ (hb i v) (abs_nonneg _) (hb j v))
  have e1 : ∀ v, ⟪b i₀, unitize v⟫ ^ 2 * ⟪s, unitize v⟫ ^ 2
      = ∑ i, ∑ j, ⟪s, b i⟫ * ⟪s, b j⟫ * (⟪b i₀, unitize v⟫ ^ 2 * (⟪b i, unitize v⟫ * ⟪b j, unitize v⟫)) := by
    intro v
    rw [← b.sum_inner_mul_inner s (unitize v), sq (∑ i, _), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h0' : ⟪s, b i₀⟫ = 0 := by rw [real_inner_comm]; exact h0
  have e2 : ∀ i j, ⟪s, b i⟫ * ⟪s, b j⟫ * m i j ≤ if i = j then ⟪s, b i⟫ ^ 2 * (1 / (K * g)) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      by_cases hi : i = i₀
      · subst hi; rw [h0']; simp
      · have k1 := (h.pair (Ne.symm hi)).pair_bound hK.le (by linarith [h.gap i hi])
        have k2 : m i i = ∫ v, ⟪b i₀, unitize v⟫ ^ 2 * ⟪b i, unitize v⟫ ^ 2 ∂(tilted K S) := by
          simp only [hm, sq]
        have k3 : 0 ≤ m i i := by rw [k2]; exact integral_nonneg fun v => by positivity
        have k4 : K * g * m i i ≤ 1 := by
          refine le_trans ?_ k1
          rw [← k2]
          gcongr
          exact h.gap i hi
        rw [← sq]
        gcongr
        rw [le_div_iff₀ (by positivity)]; linarith
    · by_cases hi : i = i₀
      · subst hi; rw [h0']; simp
      · have k1 := (h.pair (Ne.symm hi)).cross_zero (K := K) (r := b j) (b.orthonormal.2 hij)
        rw [show m i j = 0 from k1, mul_zero]
  calc _ = ∑ i, ∑ j, ⟪s, b i⟫ * ⟪s, b j⟫ * m i j := by
        simp only [e1]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ ≤ ∑ i, ∑ j, if i = j then ⟪s, b i⟫ ^ 2 * (1 / (K * g)) else 0 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => e2 i j
    _ = (∑ i, ⟪s, b i⟫ ^ 2) * (1 / (K * g)) := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
    _ ≤ 1 * (1 / (K * g)) := by
        gcongr
        have k1 := b.sum_inner_mul_inner s s
        rw [real_inner_self_eq_norm_sq] at k1
        have k2 : ∑ i, ⟪s, b i⟫ ^ 2 = ‖s‖ ^ 2 := by
          rw [← k1]
          exact Finset.sum_congr rfl fun i _ => by rw [sq, real_inner_comm s (b i)]
        rw [k2]; exact pow_le_one₀ (norm_nonneg _) hs
    _ = _ := one_mul _

/-- **A set on which both coordinates are large has small weight.** -/
theorem weight (hK : 0 < K) {s : Vec d} (h0 : ⟪b i₀, s⟫ = 0) (hs : ‖s‖ ≤ 1) {A : Set (Vec d)} (hA : MeasurableSet A)
    {c : ℝ} (hc : 0 < c) (hle : ∀ v ∈ A, c ≤ ⟪b i₀, unitize v⟫ ^ 2 * ⟪s, unitize v⟫ ^ 2) :
    ∫⁻ v, A.indicator (fun v => ENNReal.ofReal (Real.exp (expo K S v))) v ∂(sphereLaw (Vec d))
      ≤ ENNReal.ofReal (1 / (K * g) / c)
        * ∫⁻ v, ENNReal.ofReal (Real.exp (expo K S v)) ∂(sphereLaw (Vec d)) := by
  have hm : Measurable fun v : Vec d => ⟪b i₀, unitize v⟫ ^ 2 * ⟪s, unitize v⟫ ^ 2 :=
    ((coord_measurable _).pow_const 2).mul ((coord_measurable _).pow_const 2)
  have hint : Integrable (fun v => ⟪b i₀, unitize v⟫ ^ 2 * ⟪s, unitize v⟫ ^ 2) (tilted K S) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (coord_le (b.orthonormal.1 i₀).le v)) (by positivity)
      (pow_le_one₀ (abs_nonneg _) (coord_le hs v))
  have h1 : tilted K S A ≤ ENNReal.ofReal (1 / (K * g) / c) := by
    refine (measure_mono hle).trans (markov_tail _ hm hc ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun v => by positivity)]
    exact ENNReal.ofReal_le_ofReal (h.moment hK h0 hs)
  have h2 : ∫⁻ v, ENNReal.ofReal (Real.exp (expo K S v)) ∂(sphereLaw (Vec d)) = ENNReal.ofReal (mass K S) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_expo K S)
      (Eventually.of_forall fun v => (Real.exp_pos _).le)).symm
  have h3 : ∫⁻ v, A.indicator (fun v => ENNReal.ofReal (Real.exp (expo K S v))) v ∂(sphereLaw (Vec d))
      = ENNReal.ofReal (mass K S) * tilted K S A := by
    rw [tilted, withDensity_apply _ hA, lintegral_indicator hA,
      ← lintegral_const_mul _ ((measurable_expo K S).sub_const _).exp.ennreal_ofReal]
    refine lintegral_congr fun v => ?_
    rw [exp_norm, ← ENNReal.ofReal_mul (mass_pos K S).le, mul_div_cancel₀ _ (mass_pos K S).ne']
  rw [h2, h3, mul_comm]
  gcongr

end Gap

end AdaptiveSpike
