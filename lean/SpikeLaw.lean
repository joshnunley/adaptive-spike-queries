import SpikeLower

/-! # Theorem 2, the largest probability of a large overlap -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

/-- **Theorem 2, the tail of the best squared overlap.** Let `l > 1` and `0 < η < top l = 1 - l⁻²`.
Uniformly over all horizons `T`, and up to an error that vanishes with the dimension:

* for a uniform spike, no unit vector chosen after `T` adaptive products has squared overlap above `η`
  with probability larger than `capProb (top l) (l ^ (2 * T) / d) η`, the probability that
  `W_T = R * B_T * G ^ 2 / (R ^ 3 + B_T * G ^ 2)` exceeds `η`;
* some algorithm with one estimate reaches this probability for every fixed spike. -/
theorem tail_law {l η ε : ℝ} (hl : 1 < l) (hη : 0 < η) (hηR : η < top l) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ T,
      (∀ (A : Algorithm d) (q : Estimate A), ∫⁻ v, q.exceed T l v η ∂(sphereLaw (Vec d))
        ≤ capProb (top l) ((l ^ 2) ^ T / d) η + ENNReal.ofReal ε) ∧
      ∃ (A : Algorithm d) (q : Estimate A), ∀ v : Vec d, ‖v‖ = 1 →
        capProb (top l) ((l ^ 2) ^ T / d) η ≤ q.exceed T l v η + ENNReal.ofReal ε := by
  obtain ⟨D₁, h1⟩ := exceed_upper hl hη hηR hε
  obtain ⟨D₂, h2⟩ := exceed_lower hl hη hηR hε
  refine ⟨max (max D₁ D₂) 1, fun d hd T => ⟨h1 d (by omega) T, ?_⟩⟩
  have hd0 : 0 < d := by omega
  exact ⟨chebAlg d, chebEst hd0 l (min T (cut l d)), h2 d (by omega) hd0 T⟩

end AdaptiveSpike
