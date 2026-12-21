import SpikeExposure

open Finset
noncomputable section
namespace AdaptiveSpike

variable {a x y : ℝ}

theorem step_diff (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℝ) :
    step a x - step a y = a*(x-y)/((1+x)*(1+y)) := by
  unfold step share
  field_simp
  ring

theorem step_bound (ha : 0 ≤ a) (hx : 0 ≤ x) :
    0 ≤ step a x ∧ step a x ≤ a ∧ step a x ≤ a*x := by
  unfold step share
  refine ⟨by positivity, mul_le_of_le_one_right ha ?_,
    mul_le_mul_of_nonneg_left (div_le_self hx (by linarith)) ha⟩
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem step_error {e : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 0 ≤ e) (h : x-y ≤ e) : step a x - step a y ≤ a*e := by
  rw [step_diff hx hy, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h ha).trans
    (le_mul_of_one_le_right (by positivity) (by nlinarith))

theorem translate {q : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y = x+q) :
    |step a x + a*q - step a y| ≤ a * |q| * (x+y) := by
  have hd : 0 < (1+x)*(1+y) := by positivity
  have h1 : 0 ≤ 1-1/((1+x)*(1+y)) := sub_nonneg.mpr
    ((div_le_one hd).mpr (by nlinarith))
  have h2 : 1-1/((1+x)*(1+y)) ≤ x+y := by
    rw [sub_le_comm, le_div_iff₀ hd]
    nlinarith only [sq_nonneg x, sq_nonneg y, mul_nonneg hx hy,
      mul_nonneg (sq_nonneg x) hy, mul_nonneg hx (sq_nonneg y)]
  rw [show step a x + a*q - step a y = step a x - step a y + a*q by ring,
    step_diff hx hy,show x-y = -q by linarith,
    show a*(-q)/((1+x)*(1+y)) + a*q = a*q*(1-1/((1+x)*(1+y))) by ring,
    abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

def orbit (a c : ℝ) : ℕ → ℝ
  | 0 => c
  | n+1 => step a (orbit a c n)

theorem exact_orbit (ha : 0 ≤ a) (hx : 0 ≤ x) (n : ℕ) :
    orbit a x n = a^n*x / (1+x*∑ i ∈ range n, a^i) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have h : 0 ≤ ∑ i ∈ range n, a^i := sum_nonneg fun _ _ => by positivity
    rw [orbit,ih,sum_range_succ,pow_succ]
    unfold step share
    field_simp
    ring

theorem exact_share (ha : 0 ≤ a) (hx : 0 ≤ x) (n : ℕ) :
    share (orbit a x n) = a^n*x / (1+x*∑ i ∈ range (n+1), a^i) := by
  have h : 0 ≤ ∑ i ∈ range n, a^i := sum_nonneg fun _ _ => by positivity
  rw [exact_orbit ha hx, sum_range_succ]
  unfold share
  field_simp
  ring

theorem sum_identity (a : ℝ) (n : ℕ) :
    (a-1)*(∑ i ∈ range n, a^i) = a^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem shift_start {p r : ℝ} (ha : 1 < a) (hr : r ≤ p) (hp : p < 1) :
    odds p + (odds p - a*r)/(a-1) = (odds p-r)/ceiling a ∧
    0 ≤ (odds p-r)/ceiling a := by
  have h : 0 < a := by linarith
  have hh : 0 < a-1 := by linarith
  refine ⟨?_, div_nonneg (sub_nonneg.mpr (hr.trans ?_)) (by unfold ceiling; positivity)⟩
  · unfold ceiling
    field_simp
    ring
  · unfold odds
    rw [le_div_iff₀ (by linarith)]
    nlinarith only [sq_nonneg p]

end AdaptiveSpike

#print axioms AdaptiveSpike.step_diff
#print axioms AdaptiveSpike.step_bound
#print axioms AdaptiveSpike.step_error
#print axioms AdaptiveSpike.translate
#print axioms AdaptiveSpike.exact_orbit
#print axioms AdaptiveSpike.exact_share
#print axioms AdaptiveSpike.sum_identity
#print axioms AdaptiveSpike.shift_start
