import SpikeEnergy

noncomputable section
namespace AdaptiveSpike

/-- Sum of pairwise products of a finite list, using traces. -/
def pair (T Q : ℝ) := (T^2-Q)/2

theorem append_one (T Q : ℝ) : pair (T+1) (Q+1) = pair T Q + T := by
  unfold pair
  ring

/-- Splitting off the queried coordinate of variance u. The remaining block
has trace T and squared Frobenius norm Q. The cross column has norm² v. -/
theorem split_pair (T Q u v : ℝ) :
    pair (u+T) (u^2+2*v+Q) = pair T Q + (u*T-v) := by
  unfold pair
  ring

theorem update_pair {a T Q : ℝ} (ha : 1 ≤ a) (hminor : 0 ≤ pair T Q) (u v : ℝ) :
    pair (a*u+1+T) ((a*u+1)^2+2*(a*v)+Q) ≤
    a*pair (u+T) (u^2+2*v+Q)+T := by
  rw [split_pair,split_pair]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hminor]

theorem split_spectrum {x y T Q : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x)
    (ht : 0 ≤ T) (hr : 0 ≤ pair T Q) :
    y^2 ≤ pair (x+(y+T)) (x^2+(y^2+Q)) := by
  unfold pair at *
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hy, hr,
    mul_nonneg (hy.trans hxy) ht, mul_nonneg hy ht]

theorem pair_nonneg {ι : Type*} [Fintype ι] {x : ι → ℝ} (h : ∀ i, 0 ≤ x i) :
    0 ≤ pair (∑ i, x i) (∑ i, x i ^ 2) := by
  unfold pair
  apply div_nonneg _ (by norm_num)
  apply sub_nonneg.mpr
  rw [sq,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => h j) hi) (h i)

/-- Deterministic envelope from the covariance recurrence, with a uniform
bound C j a^j for the trace contributions at date j. -/
theorem area_bound {a C : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ C) (F : ℕ → ℝ)
    (zero : F 0 = 0)
    (step : ∀ i : ℕ, F (i+1) ≤ a*F i + C*(i+1)*a^(i+1)) (n : ℕ) :
    F n ≤ C*n^2*a^n := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    refine (step n).trans ?_
    push_cast
    have h : 0 ≤ a := by linarith
    calc
      _ ≤ a*(C*n^2*a^n) + C*(n+1)*a^(n+1) := by gcongr
      _ = C*((n:ℝ)^2+(n+1))*a^(n+1) := by rw [pow_succ]; ring
      _ ≤ _ := by
        have hh : (n:ℝ)^2+(n+1) ≤ (n+1:ℝ)^2 := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hc) (by positivity)

theorem variance_bound {a : ℝ} (ha : 1 < a) (m : ℕ → ℝ)
    (zero : m 0 ≤ 1) (step : ∀ j : ℕ, m (j+1) ≤ a * max 1 (m j) + 1) (n : ℕ) :
    m n ≤ a^n / ceiling a := by
  have h : 0 < a := by linarith
  have d : 0 < a-1 := by linarith
  have haux (i : ℕ) : 1 ≤ (a^(i+1)-1)/(a-1) := by
    rw [le_div_iff₀ d, pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ ha.le (n:=i)) h.le]
  have b (j : ℕ) : m j ≤ (a^(j+1)-1)/(a-1) := by
    induction j with
    | zero => exact zero.trans (haux 0)
    | succ j ih =>
      refine (step j).trans ?_
      apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
        (max_le (haux j) ih) h.le) 1)
      apply le_of_eq
      rw [pow_succ a (j+1)]
      field_simp
      ring
  apply (b n).trans
  unfold ceiling
  rw [div_div_eq_mul_div,pow_succ]
  exact div_le_div_of_nonneg_right (by linarith) d.le

end AdaptiveSpike

#print axioms AdaptiveSpike.append_one
#print axioms AdaptiveSpike.split_pair
#print axioms AdaptiveSpike.update_pair
#print axioms AdaptiveSpike.split_spectrum
#print axioms AdaptiveSpike.pair_nonneg
#print axioms AdaptiveSpike.area_bound
#print axioms AdaptiveSpike.variance_bound
