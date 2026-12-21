import SpikeIterate

open Finset
noncomputable section
namespace AdaptiveSpike

/-- Exact norm of the full ideal weight vector for T pairs of scores,
squared and multiplied by 2dR². -/
theorem weight_norm {a : ℝ} (ha : 1 < a) (T : ℕ) :
    ceiling a * (∑ i ∈ range T, (a+a^2)*(a^2)^i) = (a^T)^2 - 1 := by
  rw [← mul_sum, ← mul_assoc]
  have h : 0 < a := by linarith
  rw [show ceiling a * (a+a^2) = a^2-1 by unfold ceiling; field_simp; ring]
  rw [sum_identity,← pow_mul,← pow_mul,Nat.mul_comm]

theorem chain_entry {a : ℝ} (ha : 1 < a) (k : ℕ) :
    ceiling a * (∑ i ∈ range (k+1), a^i) = a^k * (1-1/a^(k+1)) := by
  have h := zero_lt_one.trans ha
  unfold ceiling
  rw [div_mul_eq_mul_div,sum_identity,pow_succ]
  field_simp

theorem hidden_energy {a x u e : ℝ} {n k : ℕ} (ha : 1 < a) (hx : 0 ≤ x)
    (bound : x ≤ a^k / ceiling a) (p : Path a x n u e) :
    e * ceiling a^2 ≤ (a^(k+n))^2 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hr : 0 < ceiling a := div_pos (by linarith) ha0
  obtain ⟨hu,hux,he⟩ := energy_bound ha hx p
  have hm : u*ceiling a ≤ a^(k+n) := by
    calc
      _ ≤ a^n*x*ceiling a := mul_le_mul_of_nonneg_right hux hr.le
      _ ≤ a^n*a^k := by rw [mul_assoc]; gcongr; exact (le_div_iff₀ hr).mp bound
      _ = _ := by rw [pow_add,mul_comm]
  calc
    _ ≤ u^2 * ceiling a^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [he,sq_nonneg x]) (sq_nonneg _)
    _ = (u*ceiling a)^2 := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hu hr.le) hm _

/-- Chebyshev evaluation in the spike normalization. -/
def cheb (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => z
  | n+2 => z*cheb z (n+1)-cheb z n

theorem polynomial {l : ℝ} (hl : 1 < l) (n : ℕ) :
    cheb (l+1/l) n = (l^(n+1)-(1/l)^(n+1))/(l-1/l) := by
  have h : 0 < l := by linarith
  have hn : l-1/l ≠ 0 := ne_of_gt
    (sub_pos.mpr ((div_lt_iff₀ h).mpr (by nlinarith)))
  induction n using Nat.twoStepInduction with
  | zero => simp only [cheb,Nat.zero_add,pow_one,div_self hn]
  | one =>
    rw [cheb,eq_div_iff hn]
    ring
  | more n ih jh =>
    rw [cheb,jh,ih,← mul_div_assoc,← sub_div]
    congr 1
    rw [pow_succ l (n+2),pow_succ (1/l) (n+2),pow_succ l (n+1),pow_succ (1/l) (n+1)]
    field_simp
    ring

end AdaptiveSpike

#print axioms AdaptiveSpike.weight_norm
#print axioms AdaptiveSpike.chain_entry
#print axioms AdaptiveSpike.hidden_energy
#print axioms AdaptiveSpike.polynomial
