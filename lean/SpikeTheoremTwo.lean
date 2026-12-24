import SpikeEigenLaw

/-! # Theorem 2

`tail_law` is the statement for one level. This file adds the mean squared overlap and the same two
statements for the leading eigenline of the spiked matrix. -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- **Theorem 2, the mean.** Uniformly over all horizons `T`, the largest mean squared overlap with the
spike is the mean of `W_T = R B_T G² / (R³ + B_T G²)`, up to `ε`. The upper bound holds on average over a
uniform spike, and one estimate attains it for every fixed spike. -/
theorem mean_law {l ε : ℝ} (hl : 1 < l) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ T,
      (∀ (A : Algorithm d) (q : Estimate A), ∫⁻ v, q.overlap T l v ∂(sphereLaw (Vec d))
        ≤ meanVal (top l) ((l ^ 2) ^ T / d) + ENNReal.ofReal ε) ∧
      ∃ (A : Algorithm d) (q : Estimate A), ∀ v : Vec d, ‖v‖ = 1 →
        meanVal (top l) ((l ^ 2) ^ T / d) ≤ q.overlap T l v + ENNReal.ofReal ε := by
  obtain ⟨D₁, h1⟩ := mean_upper hl hε
  obtain ⟨D₂, h2⟩ := mean_lower hl hε
  refine ⟨max (max D₁ D₂) 1, fun d hd T => ⟨h1 d (by omega) T, ?_⟩⟩
  have hd0 : 0 < d := by omega
  exact ⟨chebAlg d, chebEst hd0 l (min T (cut l d)), h2 d (by omega) hd0 T⟩

/-- The limiting probability does not drop when the level rises a little. -/
lemma capProb_rise {R η ε : ℝ} (hη : 0 < η) (hηR : η < R) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ η + ζ < R ∧ ∀ B : ℝ, 0 ≤ B → capProb R B η ≤ capProb R B (η + ζ) + ENNReal.ofReal ε := by
  have hR : 0 < R := by linarith
  have hL := lev_pos hη hηR
  obtain ⟨κ, hκ, hκ1, hκs⟩ := shell_factor hε
  have hκ0 : 0 < κ := by linarith
  have hκ2 : κ ^ 2 < 1 := by nlinarith
  have hgap : η < wval R (lev R η / κ ^ 2) := by
    rw [lt_wval hη hηR (by positivity), lt_div_iff₀ (by positivity)]
    nlinarith
  have htop : wval R (lev R η / κ ^ 2) < R := wval_lt hR (by positivity)
  refine ⟨(wval R (lev R η / κ ^ 2) - η) / 2, by linarith, by linarith, fun B hB => ?_⟩
  rcases hB.eq_or_lt with rfl | hB
  · have : {g : ℝ | lev R η < 0 * g ^ 2} = ∅ := by
      ext g; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, zero_mul]; exact hL.le
    rw [capProb_eq hη hηR le_rfl, this, measure_empty]; exact zero_le
  · rw [capProb_eq hη hηR hB.le]
    simp only [level_abs hL hB]
    have e : √(lev R η / B) = κ * (√(lev R η / B) / κ) := by field_simp
    rw [e]
    refine (hκs _ (by positivity)).trans (add_le_add (measure_mono fun g hg => ?_) le_rfl)
    have hg : √(lev R η / B) / κ < |g| := hg
    have h1 : lev R η / B / κ ^ 2 < g ^ 2 := by
      rw [← sq_abs g]
      calc _ = (√(lev R η / B) / κ) ^ 2 := by rw [div_pow, Real.sq_sqrt (by positivity)]
        _ < _ := by gcongr
    have h2 : lev R η / κ ^ 2 ≤ B * g ^ 2 := by
      calc _ = B * (lev R η / B / κ ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    have h3 := wval_mono hR (by positivity) h2
    change η + (wval R (lev R η / κ ^ 2) - η) / 2 < wval R (B * g ^ 2)
    linarith

/-- The limiting probability for the leading eigenline: `W_T / R` is larger than `η`. -/
noncomputable def eigProb (R B η : ℝ) : ℝ≥0∞ := gaussianReal 0 1 {g | η < wval R (B * g ^ 2) / R}

/-- The limiting mean for the leading eigenline, the mean of `W_T / R`. -/
noncomputable def eigMean (R B : ℝ) : ℝ≥0∞ := ∫⁻ g, ENNReal.ofReal (wval R (B * g ^ 2) / R) ∂(gaussianReal 0 1)

lemma eigProb_eq {R : ℝ} (hR : 0 < R) (B η : ℝ) : eigProb R B η = capProb R B (R * η) := by
  unfold eigProb capProb
  congr 1
  ext g
  change η < wval R (B * g ^ 2) / R ↔ R * η < wval R (B * g ^ 2)
  rw [lt_div_iff₀ hR, mul_comm]

theorem eigen_upper {l η ε : ℝ} (hl : 1 < l) (hη : 0 < η) (hη1 : η < 1) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ T, ∀ (A : Algorithm d) (q : Estimate A),
      ∫⁻ v, q.leadExceed T l v η ∂(sphereLaw (Vec d))
        ≤ eigProb (top l) ((l ^ 2) ^ T / d) η + ENNReal.ofReal ε := by
  have hR := top_pos (show 1 < l ^ 2 by nlinarith)
  have hε3 : 0 < ε / 3 := by positivity
  have hRη : 0 < top l * η := by positivity
  have hRη1 : top l * η < top l := by nlinarith
  obtain ⟨ζ, hζ0, hζη, hζ⟩ := capProb_shift hRη hRη1 hε3
  obtain ⟨D₁, h1⟩ := exceed_upper hl (show 0 < top l * η - ζ by linarith) (by linarith) hε3
  obtain ⟨D₂, h2⟩ := slip_prob hl hζ0 hε3
  refine ⟨max (max D₁ D₂) 1, fun d hd T A q => ?_⟩
  have hd0 : 0 < d := by omega
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  rw [q.leadExceed_trial hd0, eigProb_eq hR]
  have k1 : {p | η < q.lead T l p}
      ⊆ {p | top l * η - ζ < q.score T l p} ∪ {p | ζ < |q.score T l p - top l * q.lead T l p|} := by
    intro p hp
    by_cases hs : ζ < |q.score T l p - top l * q.lead T l p|
    · exact Or.inr hs
    · left
      have hp : η < q.lead T l p := hp
      have h3 := (abs_le.1 (not_lt.1 hs)).1
      have h4 : top l * η < top l * q.lead T l p := by gcongr
      change top l * η - ζ < q.score T l p
      linarith
  have k2 := h1 d (by omega) T A q
  rw [q.exceed_trial] at k2
  refine (measure_mono k1).trans ((measure_union_le _ _).trans ((add_le_add (k2.trans
    (add_le_add (hζ _ (by positivity)) le_rfl)) (q.lead_trial hd0 (h2 d (by omega)) T)).trans_eq ?_))
  rw [add_assoc, add_assoc, ← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add hε3.le (by positivity)]
  congr 2; ring

theorem eigen_core_lower {l η ε : ℝ} (hl : 1 < l) (hη : 0 < η) (hη1 : η < 1) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, 0 < d → ∀ T, ∀ v : Vec d, ‖v‖ = 1 →
      eigProb (top l) ((l ^ 2) ^ T / d) η ≤ leadCore l (min T (cut l d)) v η + ENNReal.ofReal ε := by
  have hR := top_pos (show 1 < l ^ 2 by nlinarith)
  have hε3 : 0 < ε / 3 := by positivity
  have hRη : 0 < top l * η := by positivity
  have hRη1 : top l * η < top l := by nlinarith
  obtain ⟨ζ, hζ0, hζη, hζ⟩ := capProb_rise hRη hRη1 hε3
  obtain ⟨D₁, h1⟩ := core_lower hl (show 0 < top l * η + ζ by linarith) hζη hε3
  obtain ⟨D₂, h2⟩ := slip_prob hl hζ0 hε3
  refine ⟨max D₁ D₂, fun d hd hd0 T v hv => ?_⟩
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  set B := (l ^ 2) ^ T / d
  set T₁ := min T (cut l d)
  have k1 : capProb (top l) B (top l * η + ζ)
      ≤ ∫⁻ w, coreExceed l T₁ w (top l * η + ζ) ∂(sphereLaw (Vec d)) + ENNReal.ofReal (ε / 3) := by
    have k0 : ∀ᵐ w ∂(sphereLaw (Vec d)), capProb (top l) B (top l * η + ζ)
        ≤ coreExceed l T₁ w (top l * η + ζ) + ENNReal.ofReal (ε / 3) := by
      filter_upwards [sphereLaw_norm (E := Vec d)] with w hw
      exact h1 d (by omega) hd0 T w hw
    have := lintegral_mono_ae k0
    rw [lintegral_add_right _ measurable_const] at this
    simpa using this
  have k2 := core_transfer hd0 hl hζ0 (h2 d (by omega)) T₁ hη
  rw [leadCore_average hd0 l T₁ hv] at k2
  rw [eigProb_eq hR]
  refine (hζ B (by positivity)).trans ((add_le_add (k1.trans (add_le_add k2 le_rfl)) le_rfl).trans_eq ?_)
  rw [add_assoc, add_assoc, ← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add hε3.le (by positivity)]
  congr 2; ring

theorem eigen_lower {l η ε : ℝ} (hl : 1 < l) (hη : 0 < η) (hη1 : η < 1) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ hd : 0 < d, ∀ T, ∀ v : Vec d, ‖v‖ = 1 →
      eigProb (top l) ((l ^ 2) ^ T / d) η
        ≤ (chebEst hd l (min T (cut l d))).leadExceed T l v η + ENNReal.ofReal ε := by
  obtain ⟨D, h⟩ := eigen_core_lower hl hη hη1 hε
  exact ⟨D, fun d hd hd0 T v hv => (h d hd hd0 T v hv).trans
    (add_le_add (leadCore_le hd0 l (min_le_left T (cut l d)) v hη) le_rfl)⟩

/-- **Theorem 2 for the leading eigenline, the tail.** Uniformly over all horizons `T`, the largest
probability that the squared overlap with the leading eigenline exceeds `η` is the probability that
`W_T / R` exceeds `η`, up to `ε`. -/
theorem eigen_tail_law {l η ε : ℝ} (hl : 1 < l) (hη : 0 < η) (hη1 : η < 1) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ T,
      (∀ (A : Algorithm d) (q : Estimate A), ∫⁻ v, q.leadExceed T l v η ∂(sphereLaw (Vec d))
        ≤ eigProb (top l) ((l ^ 2) ^ T / d) η + ENNReal.ofReal ε) ∧
      ∃ (A : Algorithm d) (q : Estimate A), ∀ v : Vec d, ‖v‖ = 1 →
        eigProb (top l) ((l ^ 2) ^ T / d) η ≤ q.leadExceed T l v η + ENNReal.ofReal ε := by
  obtain ⟨D₁, h1⟩ := eigen_upper hl hη hη1 hε
  obtain ⟨D₂, h2⟩ := eigen_lower hl hη hη1 hε
  refine ⟨max (max D₁ D₂) 1, fun d hd T => ⟨h1 d (by omega) T, ?_⟩⟩
  have hd0 : 0 < d := by omega
  exact ⟨chebAlg d, chebEst hd0 l (min T (cut l d)), h2 d (by omega) hd0 T⟩

theorem eigen_mean_upper {l ε : ℝ} (hl : 1 < l) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ T, ∀ (A : Algorithm d) (q : Estimate A),
      ∫⁻ v, q.leadOverlap T l v ∂(sphereLaw (Vec d))
        ≤ eigMean (top l) ((l ^ 2) ^ T / d) + ENNReal.ofReal ε := by
  have hR := top_pos (show 1 < l ^ 2 by nlinarith)
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨m, δ, hδ, hm, hδε, hi⟩ := exists_grid one_pos hε3
  obtain ⟨D₁, h1⟩ := common_bound fun i him => eigen_upper hl (hi i him).1 (hi i him).2 hε3
  refine ⟨max D₁ 1, fun d hd T A q => ?_⟩
  have hd0 : 0 < d := by omega
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  rw [q.leadOverlap_trial hd0]
  have hle : ∀ p, q.lead T l p ≤ 1 := fun p => leadOv_le_one hd0 _ (q.unit _ _)
  refine (mean_le (P := trial (sphereLaw (Vec d)) A) (P' := gaussianReal 0 1) (ε₁ := ε / 3) (ε₂ := 0)
    (q.measurable_lead hd0 T l) ((measurable_wval (top l) ((l ^ 2) ^ T / d)).div_const (top l)) (ae_of_all _ hle)
    (fun g => div_nonneg (wval_nonneg hR (by positivity)) hR.le) hδ.le hε3.le le_rfl hm le_rfl
    (fun i him => ?_) ?_).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith)))
  · rw [← q.leadExceed_trial hd0]
    exact h1 d (by omega) i him T A q
  · have : {p | 1 + δ < q.lead T l p} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      linarith [hle p]
    rw [this, measure_empty]; exact zero_le

theorem eigen_mean_from_tail {l ε : ℝ} (hl : 1 < l) (hε : 0 < ε) (A : ∀ d, Algorithm d)
    (E : ∀ d, 0 < d → ℕ → Estimate (A d))
    (h : ∀ η, 0 < η → η < 1 → ∀ ε, 0 < ε → ∃ D : ℕ, ∀ d ≥ D, ∀ hd : 0 < d, ∀ T, ∀ v : Vec d, ‖v‖ = 1 →
      eigProb (top l) ((l ^ 2) ^ T / d) η ≤ (E d hd T).leadExceed T l v η + ENNReal.ofReal ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ hd : 0 < d, ∀ T, ∀ v : Vec d, ‖v‖ = 1 →
      eigMean (top l) ((l ^ 2) ^ T / d) ≤ (E d hd T).leadOverlap T l v + ENNReal.ofReal ε := by
  have hR := top_pos (show 1 < l ^ 2 by nlinarith)
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨m, δ, hδ, hm, hδε, hi⟩ := exists_grid one_pos hε3
  obtain ⟨D₂, h2⟩ := common_bound fun i him => h _ (hi i him).1 (hi i him).2 _ hε3
  refine ⟨D₂, fun d hd hd0 T v hv => ?_⟩
  set q := E d hd0 T with hq
  have e1 : q.leadOverlap T l v = ∫⁻ p, ENNReal.ofReal (q.lead T l p) ∂(trial (Measure.dirac v) (A d)) := by
    rw [← q.leadOverlap_trial hd0, lintegral_dirac]
  rw [e1]
  have hlt : ∀ g : ℝ, wval (top l) ((l ^ 2) ^ T / d * g ^ 2) / top l ≤ 1 := fun g => by
    rw [div_le_one hR]; exact (wval_lt hR (by positivity)).le
  refine (mean_le (P := gaussianReal 0 1) (P' := trial (Measure.dirac v) (A d)) (ε₁ := ε / 3) (ε₂ := 0)
    ((measurable_wval (top l) ((l ^ 2) ^ T / d)).div_const (top l)) (q.measurable_lead hd0 T l)
    (ae_of_all _ hlt) (fun p => leadOv_nonneg hd0 _ _)
    hδ.le hε3.le le_rfl hm le_rfl (fun i him => ?_) ?_).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith)))
  · rw [← q.leadExceed_trial hd0, lintegral_dirac]
    exact h2 d hd i him hd0 T v hv
  · have : {g : ℝ | 1 + δ < wval (top l) ((l ^ 2) ^ T / d * g ^ 2) / top l} = ∅ := by
      ext g
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      linarith [hlt g]
    rw [this, measure_empty]; exact zero_le

theorem eigen_mean_lower {l ε : ℝ} (hl : 1 < l) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ hd : 0 < d, ∀ T, ∀ v : Vec d, ‖v‖ = 1 →
      eigMean (top l) ((l ^ 2) ^ T / d)
        ≤ (chebEst hd l (min T (cut l d))).leadOverlap T l v + ENNReal.ofReal ε :=
  eigen_mean_from_tail hl hε chebAlg (fun _ hd T => chebEst hd l (min T (cut l _)))
    fun _ hη hη1 _ hε => eigen_lower hl hη hη1 hε

/-- **Theorem 2 for the leading eigenline, the mean.** Uniformly over all horizons `T`, the largest mean
squared overlap with the leading eigenline is the mean of `W_T / R`, up to `ε`. -/
theorem eigen_mean_law {l ε : ℝ} (hl : 1 < l) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ T,
      (∀ (A : Algorithm d) (q : Estimate A), ∫⁻ v, q.leadOverlap T l v ∂(sphereLaw (Vec d))
        ≤ eigMean (top l) ((l ^ 2) ^ T / d) + ENNReal.ofReal ε) ∧
      ∃ (A : Algorithm d) (q : Estimate A), ∀ v : Vec d, ‖v‖ = 1 →
        eigMean (top l) ((l ^ 2) ^ T / d) ≤ q.leadOverlap T l v + ENNReal.ofReal ε := by
  obtain ⟨D₁, h1⟩ := eigen_mean_upper hl hε
  obtain ⟨D₂, h2⟩ := eigen_mean_lower hl hε
  refine ⟨max (max D₁ D₂) 1, fun d hd T => ⟨h1 d (by omega) T, ?_⟩⟩
  have hd0 : 0 < d := by omega
  exact ⟨chebAlg d, chebEst hd0 l (min T (cut l d)), h2 d (by omega) hd0 T⟩

end AdaptiveSpike
