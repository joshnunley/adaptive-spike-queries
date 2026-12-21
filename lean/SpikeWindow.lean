import SpikeTest
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Real
noncomputable section
namespace AdaptiveSpike

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Work under the null law of the scalar simulator. L is the likelihood
and φ the conditional probability of the selected alarm. -/
theorem interval_bound {φ X : Ω → ℝ} {θ z q tail : ℝ} (ht : 0 ≤ θ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hi : Integrable φ μ)
    (hl : Integrable (fun x => φ x * exp (θ*X x - θ^2/2)) μ)
    (hu : Integrable (fun x => if z < X x then exp (θ*X x - θ^2/2) else 0) μ)
    (hnull : (∫ x, φ x ∂μ) ≤ q)
    (hshift : (∫ x, if z < X x then exp (θ*X x - θ^2/2) else 0 ∂μ) ≤ tail) :
    (∫ x, φ x * exp (θ*X x - θ^2/2) ∂μ) ≤ exp (z^2/2)*q + tail := by
  have h := transfer_probability (b:=exp (z^2/2)) hi hu hl
    (fun x => cap_point (hφ x).1 (hφ x).2 (exp_pos _).le (exp_pos _).le
      (z < X x) (fun h => likelihood_cap ht (le_of_not_gt h)))
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hnull (exp_pos _).le) hshift)

/-- Integrated bound for the chosen strength. Both the null prefix
error and the cost of the later interval are included in B. -/
theorem uniform_bound [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    {s ε B : ℝ} (hi : Integrable f μ)
    (hm : MeasurableSet {w | 1-ε < s*g w^2}) (hu : ∀ w, f w ≤ 1)
    (hl : ∀ w, s*g w^2 ≤ 1-ε → f w ≤ B) :
    (∫ w, f w ∂μ) ≤ B + (1-B)*μ.real {w | 1-ε < s*g w^2} := by
  let S := {w | 1-ε < s*g w^2}
  let h := S.indicator (fun _ => (1:ℝ))
  have ih : Integrable h μ := (integrable_const (1:ℝ)).indicator hm
  have he : ∫ w, h w ∂μ = μ.real S := by
    unfold h
    rw [integral_indicator hm, setIntegral_const]
    simp [S]
  rw [show μ.real {w | 1-ε < s*g w^2} = ∫ w, h w ∂μ from he.symm]
  refine mix_upper hi ih ?_
  intro w
  by_cases hw : w ∈ S
  · rw [show h w = 1 from Set.indicator_of_mem hw _]
    linarith [hu w]
  · rw [show h w = 0 from Set.indicator_of_notMem hw _]
    simpa using hl w (le_of_not_gt hw)

end AdaptiveSpike

#print axioms AdaptiveSpike.interval_bound
#print axioms AdaptiveSpike.uniform_bound
