import SpikeFull

/-! # Theorem 2, the mean squared overlap -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

section Grid

/-- The number of levels of the grid below `x`, times the step. -/
noncomputable def steps (δ x : ℝ) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, if (i + 1) * δ < x then δ else 0

lemma steps_le {δ x : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ x) (m : ℕ) : steps δ x m ≤ x ∧ steps δ x m ≤ m * δ := by
  induction m with
  | zero => simp [steps, hx]
  | succ m ih =>
    have e : steps δ x (m + 1) = steps δ x m + if (m + 1) * δ < x then δ else 0 := Finset.sum_range_succ _ _
    rw [e]
    push_cast
    split_ifs with h
    · exact ⟨by linarith [ih.2], by linarith [ih.2]⟩
    · exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

lemma le_steps {δ x : ℝ} (m : ℕ) : x ≤ δ + steps δ x m + max 0 (x - (m + 1) * δ) := by
  induction m with
  | zero => simp only [steps, Finset.range_zero, Finset.sum_empty]; push_cast; linarith [le_max_right 0 (x - (0 + 1) * δ)]
  | succ m ih =>
    have e : steps δ x (m + 1) = steps δ x m + if (m + 1) * δ < x then δ else 0 := Finset.sum_range_succ _ _
    refine ih.trans ?_
    rw [e]
    push_cast
    have h0 := le_max_left 0 (x - (m + 1 + 1) * δ)
    have h1 := le_max_right 0 (x - (m + 1 + 1) * δ)
    split_ifs with h
    · rcases max_choice 0 (x - (m + 1) * δ) with h2 | h2 <;> rw [h2] <;> linarith
    · rw [max_eq_left (by linarith [not_lt.1 h])]; linarith

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {P : Measure α} {P' : Measure β}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma steps_integral {X : α → ℝ} (hX : Measurable X) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    ∫⁻ a, ENNReal.ofReal (steps δ (X a) m) ∂P
      = ∑ i ∈ Finset.range m, ENNReal.ofReal δ * P {a | ((i : ℕ) + 1) * δ < X a} := by
  have e : ∀ a, ENNReal.ofReal (steps δ (X a) m)
      = ∑ i ∈ Finset.range m, {a | ((i : ℕ) + 1) * δ < X a}.indicator (fun _ => ENNReal.ofReal δ) a := fun a => by
    rw [steps, ENNReal.ofReal_sum_of_nonneg fun i _ => by split_ifs <;> simp [hδ]]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [indicator, mem_ofPred_eq]
    split_ifs <;> simp
  have ms : ∀ i : ℕ, MeasurableSet {a | ((i : ℕ) + 1) * δ < X a} := fun i => measurableSet_lt measurable_const hX
  simp only [e]
  rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (ms i)]
  exact Finset.sum_congr rfl fun i _ => lintegral_indicator_const (ms i) _

/-- Compare two means through the tails on a grid. -/
lemma mean_le {X : α → ℝ} {X' : β → ℝ} (hX : Measurable X) (hX' : Measurable X') (h1 : ∀ᵐ a ∂P, X a ≤ 1)
    (h0 : ∀ b, 0 ≤ X' b) {δ R ε₁ ε₂ : ℝ} (hδ : 0 ≤ δ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) {m : ℕ}
    (hR : (m + 1) * δ = R) (hR1 : R ≤ 1)
    (tail : ∀ i < m, P {a | ((i : ℕ) + 1) * δ < X a} ≤ P' {b | ((i : ℕ) + 1) * δ < X' b} + ENNReal.ofReal ε₁)
    (high : P {a | R + δ < X a} ≤ ENNReal.ofReal ε₂) :
    ∫⁻ a, ENNReal.ofReal (X a) ∂P ≤ ∫⁻ b, ENNReal.ofReal (X' b) ∂P' + ENNReal.ofReal (2 * δ + ε₁ + ε₂) := by
  have mH : MeasurableSet {a | R + δ < X a} := measurableSet_lt measurable_const hX
  have s0 : ∀ x, 0 ≤ steps δ x m := fun x => Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hδ]
  have k1 : ∀ᵐ a ∂P, ENNReal.ofReal (X a) ≤ ENNReal.ofReal (2 * δ) + ENNReal.ofReal (steps δ (X a) m)
      + {a | R + δ < X a}.indicator (fun _ => 1) a := by
    filter_upwards [h1] with a ha
    by_cases h : R + δ < X a
    · rw [indicator_of_mem (show a ∈ {a | R + δ < X a} from h)]
      refine le_trans ?_ le_add_self
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ha
    · rw [indicator_of_notMem (show a ∉ {a | R + δ < X a} from h), add_zero,
        ← ENNReal.ofReal_add (by positivity) (s0 _)]
      refine ENNReal.ofReal_le_ofReal ((le_steps (δ := δ) m).trans ?_)
      rw [hR]
      have : max 0 (X a - R) ≤ δ := max_le hδ (by linarith [not_lt.1 h])
      linarith
  have mS : Measurable fun a => ENNReal.ofReal (steps δ (X a) m) := by
    unfold steps
    exact (Finset.measurable_sum _ fun i _ => Measurable.ite (measurableSet_lt measurable_const hX)
      measurable_const measurable_const).ennreal_ofReal
  have mA : Measurable fun a => ENNReal.ofReal (2 * δ) + ENNReal.ofReal (steps δ (X a) m) := measurable_const.add mS
  have k2 : ∑ i ∈ Finset.range m, ENNReal.ofReal δ * P {a | ((i : ℕ) + 1) * δ < X a}
      ≤ ∑ i ∈ Finset.range m, ENNReal.ofReal δ * P' {b | ((i : ℕ) + 1) * δ < X' b} + ENNReal.ofReal ε₁ := by
    calc _ ≤ ∑ i ∈ Finset.range m, (ENNReal.ofReal δ * P' {b | ((i : ℕ) + 1) * δ < X' b}
            + ENNReal.ofReal δ * ENNReal.ofReal ε₁) := Finset.sum_le_sum fun i hi => by
          rw [← mul_add]; gcongr; exact tail i (Finset.mem_range.1 hi)
      _ = _ + ∑ i ∈ Finset.range m, ENNReal.ofReal δ * ENNReal.ofReal ε₁ := Finset.sum_add_distrib
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : (m : ℝ) * δ ≤ 1 := by linarith
          calc (m : ℝ) * (δ * ε₁) = m * δ * ε₁ := by ring
            _ ≤ 1 * ε₁ := by gcongr
            _ = ε₁ := one_mul _
  have k3 : ∫⁻ b, ENNReal.ofReal (steps δ (X' b) m) ∂P' ≤ ∫⁻ b, ENNReal.ofReal (X' b) ∂P' :=
    lintegral_mono fun b => ENNReal.ofReal_le_ofReal (steps_le hδ (h0 b) m).1
  rw [steps_integral hX' hδ] at k3
  calc _ ≤ _ := lintegral_mono_ae k1
    _ = ENNReal.ofReal (2 * δ) + (∑ i ∈ Finset.range m, ENNReal.ofReal δ * P {a | ((i : ℕ) + 1) * δ < X a})
        + P {a | R + δ < X a} := by
        rw [lintegral_add_left mA, lintegral_add_left measurable_const,
          steps_integral hX hδ, lintegral_indicator_const mH, one_mul]
        simp
    _ ≤ ENNReal.ofReal (2 * δ) + (∫⁻ b, ENNReal.ofReal (X' b) ∂P' + ENNReal.ofReal ε₁) + ENNReal.ofReal ε₂ := by
        gcongr
        exact k2.trans (add_le_add k3 le_rfl)
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) hε₂, ENNReal.ofReal_add (by positivity) hε₁]; ring

end Grid

namespace Estimate

variable {A : Algorithm d} (q : Estimate A)

/-- The joint law of the spike, the coin and the noise. -/
noncomputable def _root_.AdaptiveSpike.trial (μ : Measure (Vec d)) (A : Algorithm d) :
    Measure ((Vec d × A.Ω) × Flat d) := (μ.prod A.ρ).prod (goeFlat d)

instance (μ : Measure (Vec d)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (trial μ A) := by
  unfold trial; infer_instance

lemma trial_integral (μ : Measure (Vec d)) [SFinite μ] {F : (Vec d × A.Ω) × Flat d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(trial μ A) = ∫⁻ v, ∫⁻ ω, ∫⁻ W, F ((v, ω), W) ∂(goeFlat d) ∂A.ρ ∂μ := by
  rw [trial, lintegral_prod _ hF.aemeasurable, lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]

lemma trial_apply (μ : Measure (Vec d)) [SFinite μ] {S : Set ((Vec d × A.Ω) × Flat d)} (hS : MeasurableSet S) :
    trial μ A S = ∫⁻ v, ∫⁻ ω, goeFlat d {W | ((v, ω), W) ∈ S} ∂A.ρ ∂μ := by
  rw [← lintegral_indicator_one hS, trial_integral μ (measurable_one.indicator hS)]
  refine lintegral_congr fun v => lintegral_congr fun ω => ?_
  exact lintegral_indicator_one (hS.preimage (measurable_const.prodMk measurable_id))

/-- The squared overlap with the spike, as a random variable. -/
noncomputable def score (T : ℕ) (l : ℝ) (p : (Vec d × A.Ω) × Flat d) : ℝ :=
  ⟪q.out p.1.2 (A.replies T (p.2 + l • tens p.1.1 p.1.1) p.1.2), p.1.1⟫ ^ 2

lemma measurable_score (T : ℕ) (l : ℝ) : Measurable (q.score T l) := q.measurable_inner T l

lemma exceed_trial (μ : Measure (Vec d)) [SFinite μ] (T : ℕ) (l η : ℝ) :
    ∫⁻ v, q.exceed T l v η ∂μ = trial μ A {p | η < q.score T l p} :=
  (trial_apply μ (measurableSet_lt measurable_const (q.measurable_score T l))).symm

lemma overlap_trial (μ : Measure (Vec d)) [SFinite μ] (T : ℕ) (l : ℝ) :
    ∫⁻ v, q.overlap T l v ∂μ = ∫⁻ p, ENNReal.ofReal (q.score T l p) ∂(trial μ A) :=
  (trial_integral μ (q.measurable_score T l).ennreal_ofReal).symm

lemma score_le_one {μ : Measure (Vec d)} [SFinite μ] (hμ : ∀ᵐ v ∂μ, ‖v‖ = 1) (T : ℕ) (l : ℝ) :
    ∀ᵐ p ∂(trial μ A), q.score T l p ≤ 1 := by
  have h1 : ∀ᵐ p ∂(trial μ A), ‖p.1.1‖ = 1 := by
    have m : MeasurableSet {p : (Vec d × A.Ω) × Flat d | ¬ ‖p.1.1‖ = 1} :=
      (measurableSet_eq_fun (measurable_fst.fst.norm) measurable_const).compl
    change trial μ A {p | ¬ ‖p.1.1‖ = 1} = 0
    rw [trial_apply μ m]
    have h2 : ∀ᵐ v ∂μ, ∫⁻ _ : A.Ω, goeFlat d {_W : Flat d | ¬ ‖v‖ = 1} ∂A.ρ = 0 := by
      filter_upwards [hμ] with v hv
      simp [hv]
    exact (lintegral_congr_ae h2).trans (by simp)
  filter_upwards [h1] with p hp
  have h2 := abs_real_inner_le_norm (q.out p.1.2 (A.replies T (p.2 + l • tens p.1.1 p.1.1) p.1.2)) p.1.1
  rw [q.unit, hp, one_mul] at h2
  rw [score, ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2

end Estimate

end AdaptiveSpike
