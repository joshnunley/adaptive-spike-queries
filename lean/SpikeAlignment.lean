import SpikeSequential

noncomputable section
namespace AdaptiveSpike

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unnormalised vector of coefficients in (15), in the basis of
diagonal and radial scores. Update by discounting the earlier terms. -/
def scoreVec (D F : ℕ → E) (g : ℝ) : ℕ → E
  | 0 => 0
  | n+1 => (1/g^2) • scoreVec D F g n + (D n + g • F n)

variable (D F : ℕ → E) {g h q B : ℝ}

theorem discount_error (hg : 1 ≤ g) (hh : 1 ≤ h) :
    |1/g^2 - 1/h^2| ≤ 2*|g-h| := by
  have hgp : 0 < g := by linarith
  have hhp : 0 < h := by linarith
  rw [show 1/g^2 - 1/h^2 = (h-g)*((g+h)/(g^2*h^2)) by field_simp; ring,
      abs_mul,abs_sub_comm h g,abs_of_pos (by positivity : 0 < (g+h)/(g^2*h^2)),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (div_le_iff₀ (by positivity)).mpr
  have hg' := mul_le_mul_of_nonneg_left hh hgp.le
  have hh' := mul_le_mul_of_nonneg_right hg hhp.le
  nlinarith only [hg',hh',mul_le_mul_of_nonneg_left
    (one_le_mul_of_one_le_of_one_le hg hh) (mul_pos hgp hhp).le]

theorem weight_cap (hd : ∀ n, ‖D n‖ ≤ 1) (hf : ∀ n, ‖F n‖ ≤ 1)
    (hg : 1 ≤ g) (hgq : 1/g^2 ≤ q)
    (hb : 0 ≤ B) (hs : q*B + (1+g) ≤ B) (n : ℕ) :
    ‖scoreVec D F g n‖ ≤ B := by
  induction n with
  | zero => simpa [scoreVec] using hb
  | succ n ih =>
    have hp : 0 < g := by linarith
    rw [scoreVec]
    apply (norm_add_le _ _).trans
    apply le_trans _ hs
    refine add_le_add ?_ ((norm_add_le _ _).trans (add_le_add (hd n) ?_))
    · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul hgq ih (norm_nonneg _) (le_trans (by positivity) hgq)
    · rw [norm_smul,Real.norm_of_nonneg hp.le]
      exact mul_le_of_le_one_right hp.le (hf n)

/-- Uniform in the number of dates. B bounds the norm at h, and
C can be (2B + 1)/(1-q) for a common discount cap q < 1. -/
theorem weight_lipschitz (hf : ∀ n, ‖F n‖ ≤ 1)
    (hg : 1 ≤ g) (hh : 1 ≤ h) (hgq : 1/g^2 ≤ q)
    (hm : ∀ n, ‖scoreVec D F h n‖ ≤ B)
    {C : ℝ} (hc : 0 ≤ C) (hs : q*C + 2*B + 1 ≤ C) (n : ℕ) :
    ‖scoreVec D F g n - scoreVec D F h n‖ ≤ C * |g-h| := by
  induction n with
  | zero => simp only [scoreVec,sub_self,norm_zero]; exact mul_nonneg hc (abs_nonneg _)
  | succ n ih =>
    have iden : scoreVec D F g (n+1) - scoreVec D F h (n+1) =
        (1/g^2) • (scoreVec D F g n - scoreVec D F h n) +
        (1/g^2-1/h^2) • scoreVec D F h n + (g-h) • F n := by
      rw [scoreVec,scoreVec,smul_sub,sub_smul,sub_smul]; abel
    rw [iden]
    apply (norm_add_le _ _).trans
    apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
    simp only [norm_smul,Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : 0 ≤ 1/g^2)]
    have h1 := mul_le_mul hgq ih (norm_nonneg _) (le_trans (by positivity) hgq)
    have h2 := mul_le_mul (discount_error hg hh) (hm n) (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (hf n) (abs_nonneg (g-h))
    nlinarith only [h1,h2,h3,mul_le_mul_of_nonneg_right hs (abs_nonneg (g-h))]

/-- The current diagonal is a fresh unit coordinate. -/
theorem weight_floor (n : ℕ) (hd : ‖D n‖ = 1)
    (hprev : inner ℝ (D n) (scoreVec D F g n) = 0)
    (hrad : inner ℝ (D n) (F n) = 0) :
    1 ≤ ‖scoreVec D F g (n+1)‖ := by
  have h := real_inner_le_norm (D n) (scoreVec D F g (n+1))
  rw [hd,one_mul] at h
  apply le_trans _ h
  rw [scoreVec,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
      hprev,hrad,real_inner_self_eq_norm_sq,hd]
  norm_num

/-- Normalizing two coefficient vectors of norm at least one can
lose at most half their squared distance in inner product. -/
theorem normalized_alignment {x y : E} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    1 - ‖x-y‖^2/2 ≤ inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) := by
  have xp : 0 < ‖x‖ := by linarith
  have yp : 0 < ‖y‖ := by linarith
  rw [real_inner_smul_left,real_inner_smul_right]
  rw [← mul_assoc,← mul_inv,inv_mul_eq_div]
  apply (le_div_iff₀ (mul_pos xp yp)).mpr
  have k := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hx hy)
      (sq_nonneg ‖x-y‖)
  nlinarith only [k, sq_nonneg (‖x‖-‖y‖),norm_sub_sq_real x y]

end AdaptiveSpike

#print axioms AdaptiveSpike.discount_error
#print axioms AdaptiveSpike.weight_cap
#print axioms AdaptiveSpike.weight_lipschitz
#print axioms AdaptiveSpike.weight_floor
#print axioms AdaptiveSpike.normalized_alignment
