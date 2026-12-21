import SpikeScore

open Finset Real
noncomputable section
namespace AdaptiveSpike

/-- In the active frame, let u be the queried coefficient and z the sum
of squares on all unqueried coordinates. The scaled shifts are diagonal,
old active entries and radial length, in that order. -/
theorem shift_energy {ι : Type*} [Fintype ι] (l u : ℝ) (v : ι → ℝ) :
    (l*u^2/√2)^2 + (∑ i, (l*u*v i)^2) + (l^2*u^2/√2)^2 =
      bill (l^2) (u^2+∑ i, v i^2) (u^2) := by
  have he : ∑ i, (l*u*v i)^2 = (l*u)^2 * ∑ i, v i^2 := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => mul_pow _ _ _)
  rw [he,div_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold bill
  ring

theorem difference_product {a b x y M δ : ℝ} (hm : 0 ≤ M)
    (ha : |a| ≤ M) (hy : |y| ≤ M) (hu : |a-x| ≤ δ) (hv : |b-y| ≤ δ) :
    |a*b-x*y| ≤ 2*M*δ := by
  rw [show a*b-x*y = a*(b-y)+(a-x)*y by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hd := (abs_nonneg _).trans hv
  have h1 := mul_le_mul ha hv (abs_nonneg _) hm
  have h2 := mul_le_mul hu hy (abs_nonneg _) hd
  linarith only [h1,h2]

/-- Discounting a deterministic list error on any common history. -/
theorem propagation {a : ℝ} (ha : 1 < a) (e : ℕ → ℝ) (C : ℝ)
    (n : ℕ) (h : ∀ i < n, e (i+1) ≤ a * e i + C) :
    e n ≤ a^n * e 0 + C * ∑ i ∈ range n, a^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := mul_le_mul_of_nonneg_left (ih (fun i hi => h i (by omega)))
      (zero_le_one.trans ha.le)
    refine (h n (by omega)).trans ?_
    rw [sum_range_succ,pow_succ]
    have he := sum_identity a n
    linarith only [ht, congrArg (fun z => C*z) he]

/-- Quadratic error estimate used when summing the odds increments. -/
theorem cross_term {x y δ : ℝ} (hd : 0 < δ) :
    |(x+y)^2-x^2| ≤ δ*x^2 + (1+1/δ)*y^2 := by
  rw [abs_le]
  constructor
  · field_simp
    nlinarith only [sq_nonneg (δ*x+y),mul_nonneg hd.le (sq_nonneg y)]
  · field_simp
    nlinarith only [sq_nonneg (δ*x-y)]

/-- A bound for conditional first-disagreement arguments. p is the
cumulative discrepancy, d the new unconditional error allowance. -/
theorem disagreement (p d : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, p (i+1) ≤ p i + d i) :
    p n ≤ p 0 + ∑ i ∈ range n, d i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← add_assoc]
    exact (h n (by omega)).trans
      (add_le_add_left (ih fun i hi => h i (by omega)) _)

end AdaptiveSpike

#print axioms AdaptiveSpike.shift_energy
#print axioms AdaptiveSpike.difference_product
#print axioms AdaptiveSpike.propagation
#print axioms AdaptiveSpike.cross_term
#print axioms AdaptiveSpike.disagreement
