import SpikeGauss

/-! # Infinite sequences of independent draws, and refreshing one of them -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AdaptiveSpike

variable {S : Type*} [MeasurableSpace S]

/-- Independent draws from `μ`, indexed by the dates. -/
noncomputable abbrev draws (μ : Measure S) [IsProbabilityMeasure μ] : Measure (ℕ → S) :=
  Measure.infinitePi fun _ => μ

variable (μ : Measure S) [IsProbabilityMeasure μ]

@[fun_prop]
lemma measurable_update_pair (j : ℕ) :
    Measurable fun p : (ℕ → S) × S => Function.update p.1 j p.2 := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : i = j
  · subst h; simpa using measurable_snd
  · simp only [Function.update_of_ne h]; fun_prop

/-- Replacing the draw at one date by an independent copy does not change the law. -/
theorem draws_update (j : ℕ) :
    ((draws μ).prod μ).map (fun p => Function.update p.1 j p.2) = draws μ := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (by fun_prop) (.pi s.countable_toSet fun i _ => ht i)]
  by_cases hj : j ∈ s
  · have : (fun p : (ℕ → S) × S => Function.update p.1 j p.2) ⁻¹' Set.pi s t
        = (Set.pi (s.erase j) t) ×ˢ t j := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_erase, Set.mem_sdiff,
        Finset.mem_coe, Set.mem_singleton_iff]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, by simpa using h j hj⟩
        simpa [Function.update_of_ne hi.2] using h i hi.1
      · rintro ⟨h1, h2⟩ i hi
        by_cases hij : i = j
        · subst hij; simpa using h2
        · simpa [Function.update_of_ne hij] using h1 i ⟨hi, hij⟩
    rw [this, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i), mul_comm,
      Finset.mul_prod_erase s (fun i => μ (t i)) hj]
  · have : (fun p : (ℕ → S) × S => Function.update p.1 j p.2) ⁻¹' Set.pi s t
        = (Set.pi s t) ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Set.mem_univ, and_true]
      refine forall₂_congr fun i hi => ?_
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [Function.update_of_ne hij]
    rw [this, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i), measure_univ, mul_one]

theorem lintegral_draws_update (j : ℕ) (F : (ℕ → S) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ n, F n ∂(draws μ) = ∫⁻ n, ∫⁻ z, F (Function.update n j z) ∂μ ∂(draws μ) := by
  conv_lhs => rw [← draws_update μ j]
  rw [lintegral_map hF (by fun_prop), lintegral_prod _ (by fun_prop)]

/-- `f` depends only on the draws before date `j`. -/
def Before {β : Type*} (j : ℕ) (f : (ℕ → S) → β) : Prop :=
  ∀ n n', (∀ i < j, n i = n' i) → f n = f n'

lemma Before.mono {β : Type*} {f : (ℕ → S) → β} {i j : ℕ} (h : Before i f) (hij : i ≤ j) :
    Before j f := fun n n' hn => h n n' fun k hk => hn k (hk.trans_le hij)

lemma Before.update {β : Type*} {f : (ℕ → S) → β} {j k : ℕ} (h : Before j f) (hk : j ≤ k)
    (n : ℕ → S) (z : S) : f (Function.update n k z) = f n :=
  h _ _ fun i hi => Function.update_of_ne (by omega) _ _

lemma Before.comp {β γ : Type*} {f : (ℕ → S) → β} {j : ℕ} (h : Before j f) (g : β → γ) :
    Before j (fun n => g (f n)) := fun n n' hn => congrArg g (h n n' hn)

lemma Before.comp₂ {β γ δ : Type*} {f : (ℕ → S) → β} {f' : (ℕ → S) → γ} {j : ℕ} (h : Before j f)
    (h' : Before j f') (g : β → γ → δ) : Before j (fun n => g (f n) (f' n)) :=
  fun n n' hn => by simp only [h n n' hn, h' n n' hn]

lemma before_const {β : Type*} (j : ℕ) (b : β) : Before j (fun _ : ℕ → S => b) := fun _ _ _ => rfl

lemma before_eval {i j : ℕ} (h : i < j) : Before j (fun n : ℕ → S => n i) := fun _ _ hn => hn i h

lemma before_sum {ι β : Type*} [AddCommMonoid β] (s : Finset ι) {j : ℕ} {f : ι → (ℕ → S) → β}
    (h : ∀ i ∈ s, Before j (f i)) : Before j (fun n => ∑ i ∈ s, f i n) :=
  fun n n' hn => Finset.sum_congr rfl fun i hi => h i hi n n' hn

/-- The draw at date `j` is independent of everything that depends on earlier draws. -/
theorem lintegral_draws_fresh {β : Type*} [MeasurableSpace β] (j : ℕ) (f : (ℕ → S) → β)
    (hf : Before j f) (hfm : Measurable f) (G : β × S → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ n, G (f n, n j) ∂(draws μ) = ∫⁻ n, ∫⁻ z, G (f n, z) ∂μ ∂(draws μ) := by
  rw [lintegral_draws_update μ j _ (by fun_prop)]
  refine lintegral_congr fun n => lintegral_congr fun z => ?_
  rw [hf.update le_rfl, Function.update_self]

end AdaptiveSpike
