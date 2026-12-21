import SpikeSequential

open MeasureTheory
noncomputable section
namespace AdaptiveSpike

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {φ ψ L : Ω → ℝ} {b : ℝ}

/-- Randomized likelihood test. Supply the common reference measure and
the likelihood ratio. No assumption on the distribution of the statistic. -/
theorem threshold (hb : 0 ≤ b)
    (hp : Integrable φ μ) (hq : Integrable ψ μ)
    (hpl : Integrable (fun x => φ x*L x) μ)
    (hql : Integrable (fun x => ψ x*L x) μ)
    (size : ∫ x, φ x ∂μ ≤ ∫ x, ψ x ∂μ)
    (sign : ∀ x, (φ x-ψ x)*(L x-b) ≤ 0) :
    (∫ x, φ x*L x ∂μ) ≤ ∫ x, ψ x*L x ∂μ := by
  have h := integral_mono (hpl.add (hq.mul_const b)) (hql.add (hp.mul_const b))
    (show (fun x => φ x*L x)+(fun x => ψ x*b) ≤ (fun x => ψ x*L x)+(fun x => φ x*b)
      from fun x => by simp only [Pi.add_apply]; nlinarith only [sign x])
  simp only [Pi.add_apply] at h
  rw [integral_add hpl (hq.mul_const b),integral_add hql (hp.mul_const b),
      integral_mul_const,integral_mul_const] at h
  linarith only [h,mul_le_mul_of_nonneg_right size hb]

/-- Transfer a small null probability through a truncated likelihood.
Here tail represents the remaining shifted mass. -/
theorem transfer_probability {tail : Ω → ℝ}
    (hp : Integrable φ μ) (ht : Integrable tail μ)
    (hpl : Integrable (fun x => φ x*L x) μ)
    (h : ∀ x, φ x*L x ≤ b * φ x + tail x) :
    (∫ x, φ x*L x ∂μ) ≤ b*(∫ x, φ x ∂μ) + ∫ x, tail x ∂μ := by
  have s := integral_mono hpl ((hp.const_mul b).add ht) h
  simp only [Pi.add_apply] at s
  rwa [integral_add (hp.const_mul b) ht,integral_const_mul] at s

/-- Weighted average of rejection probabilities over the amplitudes.
The bound is expressed in terms of the comparison event's complement. -/
theorem mix_upper [IsProbabilityMeasure μ] {h : Ω → ℝ} {α : ℝ}
    (hp : Integrable φ μ) (hh : Integrable h μ)
    (hb : ∀ x, φ x ≤ α + (1-α)*h x) :
    (∫ x, φ x ∂μ) ≤ α + (1-α)*(∫ x, h x ∂μ) := by
  have s := integral_mono hp ((integrable_const α).add (hh.const_mul (1-α))) hb
  simp only [Pi.add_apply] at s
  rw [integral_add (integrable_const α) (hh.const_mul (1-α)), integral_const,
    integral_const_mul] at s
  simpa using s

theorem cap_point {f l b : ℝ} (hf : 0 ≤ f) (hf1 : f ≤ 1) (hl : 0 ≤ l) (hb : 0 ≤ b)
    (h : Prop) [Decidable h] (hc : ¬ h → l ≤ b) :
    f*l ≤ b*f + (if h then l else 0) := by
  split
  · nlinarith only [mul_nonneg hb hf, mul_le_of_le_one_left hl hf1]
  · rename_i hh
    rw [add_zero,mul_comm b]
    exact mul_le_mul_of_nonneg_left (hc hh) hf

end AdaptiveSpike

#print axioms AdaptiveSpike.threshold
#print axioms AdaptiveSpike.transfer_probability
#print axioms AdaptiveSpike.mix_upper
#print axioms AdaptiveSpike.cap_point
