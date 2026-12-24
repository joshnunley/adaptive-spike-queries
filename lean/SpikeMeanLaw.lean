import SpikeMean

/-! # Theorem 2, the law of the mean squared overlap -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The mean of the limiting overlap `W = R B G² / (R³ + B G²)`. -/
noncomputable def meanVal (R B : ℝ) : ℝ≥0∞ := ∫⁻ g, ENNReal.ofReal (wval R (B * g ^ 2)) ∂(gaussianReal 0 1)

lemma measurable_wval (R B : ℝ) : Measurable fun g : ℝ => wval R (B * g ^ 2) := by
  unfold wval; fun_prop

lemma common_bound {m : ℕ} {P : ℕ → ℕ → Prop} (h : ∀ i < m, ∃ D, ∀ d ≥ D, P i d) :
    ∃ D, ∀ d ≥ D, ∀ i < m, P i d := by
  induction m with
  | zero => exact ⟨0, fun d _ i hi => absurd hi (by omega)⟩
  | succ m ih =>
    obtain ⟨D₁, h1⟩ := ih fun i hi => h i (by omega)
    obtain ⟨D₂, h2⟩ := h m (by omega)
    refine ⟨max D₁ D₂, fun d hd i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
    · exact h1 d (by omega) i h3
    · exact h2 d (by omega)

lemma exists_grid {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ (m + 1) * δ = R ∧ 2 * δ ≤ ε ∧ ∀ i < m, 0 < ((i : ℕ) + 1) * δ ∧ ((i : ℕ) + 1) * δ < R := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * R / ε)
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have e : ((m : ℝ) + 1) * (R / (m + 1)) = R := by field_simp
  refine ⟨m, R / (m + 1), by positivity, e, ?_, fun i hi => ⟨by positivity, ?_⟩⟩
  · rw [div_lt_iff₀ hε] at hm
    rw [← mul_div_assoc, div_le_iff₀ hm1]; nlinarith
  · have hi' : (i : ℝ) < m := by exact_mod_cast hi
    have h0 : 0 < R / (m + 1) := by positivity
    calc ((i : ℝ) + 1) * (R / (m + 1)) < ((m : ℝ) + 1) * (R / (m + 1)) := by gcongr
      _ = R := e

namespace Estimate

variable {A : Algorithm d} (q : Estimate A)

/-- The estimate, as a random variable. -/
noncomputable def guess (T : ℕ) (l : ℝ) (p : (Vec d × A.Ω) × Flat d) : Vec d :=
  q.out p.1.2 (A.replies T (p.2 + l • tens p.1.1 p.1.1) p.1.2)

lemma measurable_spiked (l : ℝ) : Measurable fun p : (Vec d × A.Ω) × Flat d => p.2 + l • tens p.1.1 p.1.1 := by
  have mt : Measurable fun p : (Vec d × A.Ω) × Flat d => tens p.1.1 p.1.1 :=
    Measurable.tens' (by fun_prop) (by fun_prop)
  exact measurable_snd.add (mt.const_smul l)

lemma measurable_guess (T : ℕ) (l : ℝ) : Measurable (q.guess T l) := by
  have h1 : Measurable fun p : (Vec d × A.Ω) × Flat d => A.replies T (p.2 + l • tens p.1.1 p.1.1) p.1.2 :=
    Measurable.comp (g := fun p : A.Ω × Flat d => A.replies T p.2 p.1)
      (f := fun p : (Vec d × A.Ω) × Flat d => (p.1.2, p.2 + l • tens p.1.1 p.1.1))
      (A.measurable_replies T) (measurable_fst.snd.prodMk (measurable_spiked l))
  exact Measurable.comp (g := fun p : A.Ω × (ℕ → Vec d) => q.out p.1 p.2)
    (f := fun p : (Vec d × A.Ω) × Flat d => (p.1.2, A.replies T (p.2 + l • tens p.1.1 p.1.1) p.1.2))
    q.meas (measurable_fst.snd.prodMk h1)

/-- The squared overlap with the leading eigenline of the spiked matrix. -/
noncomputable def lead (T : ℕ) (l : ℝ) (p : (Vec d × A.Ω) × Flat d) : ℝ :=
  leadOv (p.2 + l • tens p.1.1 p.1.1) (q.guess T l p)

lemma measurable_lead (hd : 0 < d) (T : ℕ) (l : ℝ) : Measurable (q.lead T l) :=
  Measurable.comp (g := fun p : Flat d × Vec d => leadOv p.1 p.2)
    (f := fun p : (Vec d × A.Ω) × Flat d => (p.2 + l • tens p.1.1 p.1.1, q.guess T l p))
    (measurable_leadOv hd) ((measurable_spiked l).prodMk (q.measurable_guess T l))

/-- After any number of products the two squared overlaps are proportional. -/
lemma lead_trial {l δ ε : ℝ} (hd : 0 < d)
    (h : ∀ Q : Flat d → Vec d, Measurable Q → (∀ Y, ‖Q Y‖ = 1) →
      ∫⁻ v, goeFlat d {W | δ < slip l v (W + l • tens v v) (Q (W + l • tens v v))} ∂(sphereLaw (Vec d))
        ≤ ENNReal.ofReal ε) (T : ℕ) :
    trial (sphereLaw (Vec d)) A {p | δ < |q.score T l p - top l * q.lead T l p|} ≤ ENNReal.ofReal ε := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  have mS : MeasurableSet {p | δ < |q.score T l p - top l * q.lead T l p|} := by
    have m1 : Measurable fun p => q.score T l p - top l * q.lead T l p :=
      (q.measurable_score T l).sub ((q.measurable_lead hd T l).const_mul _)
    exact measurableSet_lt measurable_const m1.abs
  have mF : Measurable fun p : Vec d × A.Ω =>
      goeFlat d {W | (p, W) ∈ {p | δ < |q.score T l p - top l * q.lead T l p|}} :=
    measurable_measure_prodMk_left mS
  rw [trial_apply _ mS, lintegral_lintegral_swap mF.aemeasurable]
  refine (lintegral_mono fun ω => ?_).trans_eq (b := ∫⁻ _, ENNReal.ofReal ε ∂A.ρ) (by simp)
  have mr : Measurable fun Y : Flat d => A.replies T Y ω :=
    (A.measurable_replies T).comp (measurable_const.prodMk measurable_id)
  exact h (fun Y => q.out ω (A.replies T Y ω)) (q.meas.comp (measurable_const.prodMk mr)) fun Y => q.unit ω _

end Estimate

/-- **No algorithm has a larger mean squared overlap.** -/
theorem mean_upper {l ε : ℝ} (hl : 1 < l) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ T, ∀ (A : Algorithm d) (q : Estimate A),
      ∫⁻ v, q.overlap T l v ∂(sphereLaw (Vec d)) ≤ meanVal (top l) ((l ^ 2) ^ T / d) + ENNReal.ofReal ε := by
  have hl0 : 0 < l := by linarith
  have hR := top_pos (show 1 < l ^ 2 by nlinarith)
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨m, δ, hδ, hm, hδε, hi⟩ := exists_grid hR hε3
  obtain ⟨D₁, h1⟩ := common_bound fun i him => exceed_upper hl (hi i him).1 (hi i him).2 hε3
  obtain ⟨D₂, h2⟩ := slip_prob hl hδ hε3
  refine ⟨max (max D₁ D₂) 1, fun d hd T A q => ?_⟩
  have hd0 : 0 < d := by omega
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  rw [q.overlap_trial]
  refine (mean_le (P := trial (sphereLaw (Vec d)) A) (P' := gaussianReal 0 1) (ε₁ := ε / 3) (ε₂ := ε / 3)
    (q.measurable_score T l) (measurable_wval (top l) ((l ^ 2) ^ T / d))
    (q.score_le_one sphereLaw_norm T l) (fun g => wval_nonneg hR (by positivity)) hδ.le hε3.le hε3.le hm
    (top_le_one hl0) (fun i him => ?_) ?_).trans ?_
  · rw [← q.exceed_trial]
    exact h1 d (by omega) i him T A q
  · refine (measure_mono fun p hp => ?_).trans (q.lead_trial hd0 (h2 d (by omega)) T)
    have hp : top l + δ < q.score T l p := hp
    have k1 : q.lead T l p ≤ 1 := leadOv_le_one hd0 _ (q.unit _ _)
    have k2 : top l * q.lead T l p ≤ top l * 1 := by gcongr
    exact (show δ < q.score T l p - top l * q.lead T l p by linarith).trans_le (le_abs_self _)
  · refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))

/-- Estimates that reach the largest probabilities at all levels reach the largest mean. -/
theorem mean_from_tail {l ε : ℝ} (hl : 1 < l) (hε : 0 < ε) (A : ∀ d, Algorithm d)
    (E : ∀ d, 0 < d → ℕ → Estimate (A d))
    (h : ∀ η, 0 < η → η < top l → ∀ ε, 0 < ε → ∃ D : ℕ, ∀ d ≥ D, ∀ hd : 0 < d, ∀ T, ∀ v : Vec d, ‖v‖ = 1 →
      capProb (top l) ((l ^ 2) ^ T / d) η ≤ (E d hd T).exceed T l v η + ENNReal.ofReal ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ hd : 0 < d, ∀ T, ∀ v : Vec d, ‖v‖ = 1 →
      meanVal (top l) ((l ^ 2) ^ T / d) ≤ (E d hd T).overlap T l v + ENNReal.ofReal ε := by
  have hl0 : 0 < l := by linarith
  have hR := top_pos (show 1 < l ^ 2 by nlinarith)
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨m, δ, hδ, hm, hδε, hi⟩ := exists_grid hR hε3
  obtain ⟨D₁, h1⟩ := common_bound fun i him => h _ (hi i him).1 (hi i him).2 _ hε3
  refine ⟨D₁, fun d hd hd0 T v hv => ?_⟩
  set q := E d hd0 T
  have e1 : q.overlap T l v = ∫⁻ p, ENNReal.ofReal (q.score T l p) ∂(trial (Measure.dirac v) (A d)) := by
    rw [← q.overlap_trial, lintegral_dirac]
  rw [e1]
  have hlt : ∀ g : ℝ, wval (top l) ((l ^ 2) ^ T / d * g ^ 2) < top l := fun g => wval_lt hR (by positivity)
  refine (mean_le (P := gaussianReal 0 1) (P' := trial (Measure.dirac v) (A d)) (ε₁ := ε / 3) (ε₂ := 0)
    (measurable_wval (top l) ((l ^ 2) ^ T / d)) (q.measurable_score T l)
    (ae_of_all _ fun g => (hlt g).le.trans (top_le_one hl0)) (fun p => sq_nonneg _) hδ.le hε3.le le_rfl hm
    (top_le_one hl0) (fun i him => ?_) ?_).trans ?_
  · rw [← q.exceed_trial, lintegral_dirac]
    exact h1 d hd i him hd0 T v hv
  · have : {g : ℝ | top l + δ < wval (top l) ((l ^ 2) ^ T / d * g ^ 2)} = ∅ := by
      ext g
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      linarith [hlt g]
    rw [this, measure_empty]; exact zero_le
  · refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))

/-- One estimate reaches the largest mean squared overlap for every spike. -/
theorem mean_lower {l ε : ℝ} (hl : 1 < l) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ hd : 0 < d, ∀ T, ∀ v : Vec d, ‖v‖ = 1 →
      meanVal (top l) ((l ^ 2) ^ T / d)
        ≤ (chebEst hd l (min T (cut l d))).overlap T l v + ENNReal.ofReal ε :=
  mean_from_tail hl hε chebAlg (fun _ hd T => chebEst hd l (min T (cut l _)))
    fun _ hη hηR _ hε => exceed_lower hl hη hηR hε

end AdaptiveSpike
