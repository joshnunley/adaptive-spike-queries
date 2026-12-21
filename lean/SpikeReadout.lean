import SpikeExposure

open Finset Real
noncomputable section
namespace AdaptiveSpike

def clip (u : ℝ) := min 1 (max 0 u)

theorem clip_error {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (y : ℝ) :
    |clip y - x| ≤ |y-x| := by
  unfold clip
  rcases le_total y 0 with h|h
  · rw [max_eq_left h,min_eq_right zero_le_one,abs_le]
    constructor <;> linarith [neg_le_abs (y-x)]
  · rw [max_eq_right h]
    rcases le_total y 1 with g|g
    · rw [min_eq_right g]
    · rw [min_eq_left g,abs_le]
      constructor <;> linarith [le_abs_self (y-x)]

theorem sqrt_error {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (√x - √y)^2 ≤ |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [sq_sqrt hx,sq_sqrt hy,
      mul_nonneg (sqrt_nonneg x) (sub_nonneg.mpr (sqrt_le_sqrt h))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [sq_sqrt hx,sq_sqrt hy,
      mul_nonneg (sqrt_nonneg y) (sub_nonneg.mpr (sqrt_le_sqrt h))]

/-- Reconstruct the final squared coordinate when its diagonal was not queried. -/
theorem read_last {H L p : ℝ} (b : ℝ) (he : L = H+b^2) :
    project p H b - p = (L-H)*(1-p)/L := by
  rw [he,add_sub_cancel_left,mul_comm (b^2)]
  unfold project
  ring

theorem last_error {H L p q : ℝ} (hd : 0 ≤ H) (hh : H ≤ L) (hl : 0 < L)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (d : ℝ) :
    |(L-d)*(1-q)/L - (L-H)*(1-p)/L| ≤ |H-d| / L + |p-q| := by
  have hb : (L-H)/L ≤ 1 := (div_le_one hl).mpr (by linarith)
  rw [show (L-d)*(1-q)/L - (L-H)*(1-p)/L =
    (H-d)/L*(1-q) + ((L-H)/L)*(p-q) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_div,abs_of_pos hl,abs_of_nonneg (sub_nonneg.mpr hq1),
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hh) hl.le)]
  exact add_le_add (mul_le_of_le_one_right (by positivity) (by linarith))
    (mul_le_of_le_one_left (abs_nonneg _) hb)

theorem common_sign {x y g l : ℝ} (hp : |g| < l * |x|) (hy : y = l*x+g) :
    0 < x*y := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hp
    exact mul_pos (lt_of_le_of_ne h (by rintro rfl; simp at hp; exact not_lt.mpr (abs_nonneg g) hp))
      (by linarith [neg_le_abs g])
  · rw [abs_of_nonpos h] at hp
    exact mul_pos_of_neg_of_neg (lt_of_le_of_ne h (by rintro rfl; simp at hp; exact not_lt.mpr (abs_nonneg g) hp))
      (by linarith [le_abs_self g])

/-- Approximate the nonzero signed projection and normalize the readout. -/
theorem read_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hy : y ≠ 0) :
    ‖x‖ - 2*‖x-y‖ ≤ inner ℝ x (‖y‖⁻¹ • y) := by
  have hh : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖(‖y‖⁻¹ : ℝ) • y‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),inv_mul_cancel₀ hh.ne']
  have h := abs_real_inner_le_norm (x-y) ((‖y‖⁻¹ : ℝ) • y)
  rw [hu,inner_sub_left] at h
  have ht : inner ℝ y (‖y‖⁻¹ • y) = ‖y‖ := by
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  rw [ht] at h
  linarith [(abs_le.mp h).1,norm_le_norm_sub_add x y]

end AdaptiveSpike

#print axioms AdaptiveSpike.clip_error
#print axioms AdaptiveSpike.sqrt_error
#print axioms AdaptiveSpike.read_last
#print axioms AdaptiveSpike.last_error
#print axioms AdaptiveSpike.common_sign
#print axioms AdaptiveSpike.read_direction
