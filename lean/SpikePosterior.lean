import SpikeTest

open MeasureTheory Finset
noncomputable section
namespace AdaptiveSpike

/-- Pointwise mixed fourth moment estimate on the sphere. -/
theorem moment_split {r x y : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    y ≤ (2/r)*(x*y)+(if x < r/2 then 1 else 0) := by
  split
  · exact hy1.trans (le_add_of_nonneg_left (by positivity))
  · rename_i h
    rw [add_zero, ← mul_assoc]
    exact le_mul_of_one_le_left hy ((by rw [div_mul_eq_mul_div,le_div_iff₀ hr]; linarith) :
      1 ≤ 2/r*x)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem posterior_cap {r g : ℝ} (hr : 0 < r) (hg : 0 < g) (X Y : Ω → ℝ)
    (hx : ∀ w, 0 ≤ X w) (hy : ∀ w, 0 ≤ Y w) (hy1 : ∀ w, Y w ≤ 1)
    (yi : Integrable Y μ) (xyi : Integrable (fun w => X w * Y w) μ)
    (ti : Integrable (fun w => if X w < r/2 then (1:ℝ) else 0) μ)
    (rotation : g * (∫ w, X w*Y w ∂μ) ≤ 1) :
    (∫ w, Y w ∂μ) ≤ 2/r * (1/g) + (∫ w, if X w < r/2 then (1:ℝ) else 0 ∂μ) := by
  have hm := integral_mono yi ((xyi.const_mul (2/r)).add ti)
    (fun w => moment_split hr (hx w) (hy w) (hy1 w))
  simp only [Pi.add_apply] at hm
  rw [integral_add (xyi.const_mul (2/r)) ti, integral_const_mul] at hm
  apply hm.trans
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hg).mpr rotation) (by positivity)) _

theorem weighted_cap {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C)
    (q m : ι → ℝ) (hq : ∑ i, q i ^ 2 ≤ 1) (hm : ∀ i, m i ≤ C) :
    ∑ i, q i^2*m i ≤ C := by
  calc
    _ ≤ ∑ i, q i^2*C := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (sq_nonneg _)
    _ = (∑ i, q i^2)*C := (sum_mul _ _ _).symm
    _ ≤ C := mul_le_of_le_one_left hC hq

theorem posterior_transfer {x y w r : ℝ}
    (hx : |x+y| ≤ 1) (hy : |x| ≤ 1) :
    |(x+y)^2-r*w^2| ≤ 2 * |y| + |x^2-r*w^2| := by
  rw [show (x+y)^2-r*w^2 = ((x+y)+x)*y + (x^2-r*w^2) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (by linarith only [hx,hy])) (abs_nonneg _)) _

theorem spectral_constant {l : ℝ} (h : 1 < l) :
    -1/(l^2*(-1/(l^2-1))) = ceiling (l^2) := by
  have hn : 0 < l^2-1 := by nlinarith
  have hp : 0 < l := by linarith
  unfold ceiling
  field_simp

end AdaptiveSpike

#print axioms AdaptiveSpike.moment_split
#print axioms AdaptiveSpike.posterior_cap
#print axioms AdaptiveSpike.weighted_cap
#print axioms AdaptiveSpike.posterior_transfer
#print axioms AdaptiveSpike.spectral_constant
