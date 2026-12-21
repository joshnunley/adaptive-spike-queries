import SpikeSequential
import Mathlib.Topology.Order.IntermediateValue

open Finset
noncomputable section
namespace AdaptiveSpike

/-- Equally spaced dates with exact real-valued crossing. Only the
endpoint gap and continuity are needed. -/
theorem matching_dates {l h : ℝ} (lh : l ≤ h)
    (f : ℝ → ℝ) (cont : ContinuousOn f (Set.Icc l h))
    {k m n : ℕ} (left : ↑(k+n*m) ≤ f l) (right : f h ≤ ↑k) :
    ∀ i : Fin n, ∃ r ∈ Set.Icc l h, f r = ↑(k+(i.val+1)*m) := by
  intro i
  have hi := Nat.mul_le_mul_right m i.isLt
  have low : k ≤ k+(i.val+1)*m := by omega
  have high : k+(i.val+1)*m ≤ k+n*m := Nat.add_le_add_left hi k
  exact intermediate_value_Icc' lh cont
    ⟨right.trans (by exact_mod_cast low), le_trans (by exact_mod_cast high) left⟩

/-- Differences of a first-alarm CDF on adjacent windows. No
independence between the decisions at different dates is assumed. -/
theorem rare_interval (P : ℕ → ℝ) {α : ℝ} (hp : ∀ i, 0 ≤ P i)
    (level : ∀ i, P i ≤ α) (k m n : ℕ) (hn : 0 < n) :
    ∃ i < n, P (k+(i+1)*m) - P (k+i*m) ≤ α / n := by
  let F := fun i => P (k+i*m)
  have hsum : ∑ i ∈ range n, (F (i+1)-F i) ≤ α := by
    rw [sum_range_sub]
    exact (sub_le_self _ (hp _)).trans (level _)
  by_contra! bad
  have h := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne')
    (fun i hi => bad i (mem_range.mp hi))
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  rw [sum_const,nsmul_eq_mul,card_range,mul_div_cancel₀ _ hpos.ne'] at h
  exact (not_lt_of_ge hsum) h

/-- The matching date really is the first crossing, and the shift m
products earlier has the factor a⁻ᵐ. -/
theorem first_crossing {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    {m t : ℕ} (hm : m ≤ t) :
    (∀ i < t, b * a^i < b * a^t) ∧ b*a^(t-m) = b*a^t / a^m := by
  constructor
  · exact fun _ hi => mul_lt_mul_of_pos_left (pow_lt_pow_right₀ ha hi) hb
  have he : 0 < a := by linarith
  apply (eq_div_iff (by positivity : a^m ≠ 0)).mpr
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hm]

end AdaptiveSpike

#print axioms AdaptiveSpike.matching_dates
#print axioms AdaptiveSpike.rare_interval
#print axioms AdaptiveSpike.first_crossing
