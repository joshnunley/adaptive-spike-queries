import SpikePosterior
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace AdaptiveSpike

def turnX (x y t : ℝ) := x * cos t + y * sin t
def turnY (x y t : ℝ) := y * cos t - x * sin t

def tilt (g x y t : ℝ) :=
  turnX x y t * turnY x y t * exp (g * ((turnX x y t)^2 - x^2)/2)

def velocity (g x y t : ℝ) :=
  let u := turnX x y t
  let v := turnY x y t
  (v^2 - u^2 + g * (u^2*v^2)) * exp (g * (u^2 - x^2)/2)

theorem tilt_derivative (g x y t : ℝ) :
    HasDerivAt (tilt g x y) (velocity g x y t) t := by
  have dx : HasDerivAt (turnX x y) (turnY x y t) t := by
    unfold turnX turnY
    convert ((hasDerivAt_cos t).const_mul x).add ((hasDerivAt_sin t).const_mul y) using 1 <;> first | rfl | ring
  have dy : HasDerivAt (turnY x y) (-turnX x y t) t := by
    unfold turnX turnY
    convert ((hasDerivAt_cos t).const_mul y).sub ((hasDerivAt_sin t).const_mul x) using 1 <;> first | rfl | ring
  have dz := ((((dx.pow 2).sub_const (x^2)).const_mul g).div_const 2).exp
  unfold tilt velocity
  convert (dx.mul dy).mul dz using 1 <;> first | rfl | (simp only [Pi.pow_apply, Pi.mul_apply]; ring)

theorem velocity_bound {x y g : ℝ} (hg : 0 ≤ g) (hs : x^2 + y^2 ≤ 1) (t : ℝ) :
    ‖velocity g x y t‖ ≤ (1+g) * exp (g/2) := by
  have sq : (turnX x y t)^2 + (turnY x y t)^2 ≤ 1 := by
    unfold turnX turnY
    have h := Real.sin_sq_add_cos_sq t
    linear_combination hs + (x^2+y^2)*h
  have u := sq_nonneg (turnX x y t)
  have v := sq_nonneg (turnY x y t)
  have he : (turnX x y t)^2 * (turnY x y t)^2 ≤ 1 :=
    mul_le_one₀ (by linarith) v (by linarith)
  unfold velocity
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · rw [abs_le]
    constructor <;> linarith only [u,v,sq,hg,mul_nonneg hg (mul_nonneg u v),
      mul_le_mul_of_nonneg_left he hg]
  · exact exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hg (by linarith [sq_nonneg x])) (by norm_num))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The input is the finite-angle rotation identity for two coordinates
of the tilted sphere. Differentiation and the moment equation follow. -/
theorem rotation_moment {g : ℝ} (hg : 0 ≤ g) (X Y : Ω → ℝ)
    (hs : ∀ w, X w ^ 2 + Y w ^ 2 ≤ 1) (hx : Measurable X) (hy : Measurable Y)
    (invariance : ∀ t, (∫ w, tilt g (X w) (Y w) t ∂μ) = ∫ w, X w * Y w ∂μ) :
    g * (∫ w, X w ^ 2 * Y w ^ 2 ∂μ) = ∫ w, X w ^ 2 - Y w ^ 2 ∂μ := by
  let F := fun t w => tilt g (X w) (Y w) t
  let V := fun t w => velocity g (X w) (Y w) t
  have hm : ∀ t, AEStronglyMeasurable (F t) μ := by
    intro t
    apply Measurable.aestronglyMeasurable
    unfold F tilt turnX turnY
    fun_prop
  have h0 : Integrable (F 0) μ := by
    apply Integrable.of_bound (hm 0) 1
    filter_upwards with w
    simp [F,tilt,turnX,turnY]
    have h := hs w
    nlinarith [sq_abs (X w),sq_abs (Y w),sq_nonneg (|X w|-|Y w|)]
  have hm' : AEStronglyMeasurable (V 0) μ := by
    apply Measurable.aestronglyMeasurable
    unfold V velocity turnX turnY
    fun_prop
  have diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=Set.univ) (μ:=μ) (F:=F) (F':=V) (x₀:=(0:ℝ))
    (bound:=fun _ => (1+g)*exp (g/2))
    univ_mem (Eventually.of_forall hm) h0 hm'
    (Eventually.of_forall (fun w t _ => velocity_bound hg (hs w) t))
    (integrable_const _) (Eventually.of_forall (fun w t _ => tilt_derivative g (X w) (Y w) t))
  have zero : (∫ w, V 0 w ∂μ) = 0 := by
    have h := diff.2
    change HasDerivAt (fun t => ∫ w, tilt g (X w) (Y w) t ∂μ) _ _ at h
    simp_rw [invariance] at h
    exact h.unique (hasDerivAt_const _ _)
  have hxy : Integrable (fun w => X w ^ 2 * Y w ^ 2) μ := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with w
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_one₀ (by linarith [hs w,sq_nonneg (Y w)]) (sq_nonneg _)
      (by linarith [hs w,sq_nonneg (X w)])
  have hsub : Integrable (fun w => X w ^ 2 - Y w ^ 2) μ := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hs w,sq_nonneg (Y w),sq_nonneg (X w)]
  rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub (hxy.const_mul _) hsub,← zero]
  apply integral_congr_ae
  filter_upwards with w
  simp [V,velocity,turnX,turnY]
  ring

omit [IsProbabilityMeasure μ] in
/-- In the eigenbasis the log density is a term invariant under this
plane rotation, plus g times the square of the first coordinate over two.
The base law is invariant under the rotation. -/
theorem rotated_law {ν : Measure Ω} (g : ℝ) (X Y H : Ω → ℝ) (R : ℝ → Ω → Ω)
    (hx : Measurable X) (hy : Measurable Y) (hh : Measurable H)
    (hr : ∀ t w, X (R t w) = turnX (X w) (Y w) t)
    (hs : ∀ t w, Y (R t w) = turnY (X w) (Y w) t)
    (hu : ∀ t w, H (R t w) = H w)
    (base : ∀ t (f : Ω → ℝ), Measurable f → (∫ w, f (R t w) ∂ν) = ∫ w, f w ∂ν)
    (density : ∀ f : Ω → ℝ, Measurable f →
      (∫ w, f w ∂μ) = ∫ w, f w * exp (H w + g * X w ^ 2 / 2) ∂ν) (t : ℝ) :
    (∫ w, tilt g (X w) (Y w) t ∂μ) = ∫ w, X w * Y w ∂μ := by
  have hm : Measurable (fun w => tilt g (X w) (Y w) t) := by
    unfold tilt turnX turnY
    fun_prop
  rw [density _ hm,density (fun w => X w * Y w) (by fun_prop),← base t (fun w => X w * Y w *
    exp (H w + g * X w ^ 2 / 2)) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with w
  simp only [tilt,hr,hs,hu,mul_assoc,← exp_add]
  ring_nf

theorem rotated_bound {g : ℝ} (hg : 0 ≤ g) (X Y : Ω → ℝ)
    (hs : ∀ w, X w ^ 2 + Y w ^ 2 ≤ 1) (hx : Measurable X) (hy : Measurable Y)
    (invariance : ∀ t, (∫ w, tilt g (X w) (Y w) t ∂μ) = ∫ w, X w * Y w ∂μ) :
    g * (∫ w, X w ^ 2 * Y w ^ 2 ∂μ) ≤ 1 := by
  rw [rotation_moment hg X Y hs hx hy invariance]
  have hsub : Integrable (fun w => X w ^ 2 - Y w ^ 2) μ := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hs w,sq_nonneg (Y w),sq_nonneg (X w)]
  have h := integral_mono hsub (integrable_const (1:ℝ)) (fun w => by
    dsimp only; linarith [hs w,sq_nonneg (Y w)])
  simpa using h

end AdaptiveSpike

#print axioms AdaptiveSpike.tilt_derivative
#print axioms AdaptiveSpike.velocity_bound
#print axioms AdaptiveSpike.rotation_moment
#print axioms AdaptiveSpike.rotated_law
#print axioms AdaptiveSpike.rotated_bound
