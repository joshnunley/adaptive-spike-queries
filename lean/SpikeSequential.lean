import SpikeEnergy

open Finset Real
noncomputable section
namespace AdaptiveSpike

/-- Disjoint first-alarm windows. The caller supplies their probabilities. -/
theorem scarce {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ) {α : ℝ}
    (h : ∑ i, p i ≤ α) : ∃ i, p i ≤ α / Fintype.card ι := by
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  by_contra! hn
  have hf := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset ι).Nonempty)
    (fun i _ => hn i)
  rw [sum_const, nsmul_eq_mul,card_univ,mul_div_cancel₀ _ hc.ne'] at hf
  exact (not_lt_of_ge h) hf

/-- Exact null size and deadline power with an independent time-zero alarm. -/
theorem calibrate {α q : ℝ} (hq : 0 ≤ q) (h : q ≤ α) (ha : α < 1) :
    let r := (α-q)/(1-q)
    0 ≤ r ∧ r ≤ 1 ∧ r+(1-r)*q = α ∧ 0 ≤ α-r ∧ α-r ≤ q := by
  dsimp
  have hv : 0 < 1-q := by linarith
  have hp : 0 ≤ (α-q)/(1-q) := div_nonneg (sub_nonneg.mpr h) hv.le
  have hu : (α-q)/(1-q) ≤ 1 := (div_le_one hv).mpr (by linarith)
  have he : (α-q)/(1-q)+(1-(α-q)/(1-q))*q = α := by field_simp; ring
  refine ⟨hp,hu,he,?_,?_⟩
  · nlinarith only [he,mul_nonneg (sub_nonneg.mpr hu) hq]
  · nlinarith only [he,mul_nonneg hp hq]

theorem mix_power (α p : ℝ) : (1-p)*α+p = α+(1-α)*p := by ring

/-- Bound on the normal shift likelihood below a cutoff z. -/
theorem likelihood_cap {θ x z : ℝ} (ht : 0 ≤ θ) (hx : x ≤ z) :
    exp (θ*x-θ^2/2) ≤ exp (z^2/2) := by
  apply exp_le_exp.mpr
  nlinarith only [sq_nonneg (z-θ),mul_le_mul_of_nonneg_left hx ht]

theorem likelihood_order {θ x z : ℝ} (ht : 0 ≤ θ) (hx : x ≤ z) :
    exp (θ*x-θ^2/2) ≤ exp (θ*z-θ^2/2) :=
  exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left hx ht) _)

/-- If θ ≤ (1-ε)u then a standard normal innovation must clear εu/2
to get past the truncation point (1-ε/2)u. -/
theorem score_gap {θ u ε n : ℝ} (ht : θ ≤ (1-ε)*u) (h : (1-ε/2)*u < n+θ) :
    ε*u/2 < n := by linarith

theorem deadline {u b s r g ε : ℝ} (hu : 0 < u) (hs : s*u ≤ b)
    (hr : 0 ≤ r) (hg : 1+ε ≤ s*g^2) (he : 1+ε/2 ≤ r*(1+ε)) :
    (1+ε/2)*u ≤ r*b*g^2 := by
  calc
    _ ≤ r*(1+ε)*u := mul_le_mul_of_nonneg_right he hu.le
    _ ≤ r*(s*g^2)*u := by gcongr
    _ = r*(s*u)*g^2 := by ring
    _ ≤ _ := by gcongr

theorem aligned_weights {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    inner ℝ x y = 1-‖x-y‖^2/2 := by
  rw [norm_sub_sq_real,hx,hy]
  ring

end AdaptiveSpike

#print axioms AdaptiveSpike.scarce
#print axioms AdaptiveSpike.calibrate
#print axioms AdaptiveSpike.mix_power
#print axioms AdaptiveSpike.likelihood_cap
#print axioms AdaptiveSpike.likelihood_order
#print axioms AdaptiveSpike.score_gap
#print axioms AdaptiveSpike.deadline
#print axioms AdaptiveSpike.aligned_weights
