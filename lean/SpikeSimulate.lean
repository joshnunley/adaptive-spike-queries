import Mathlib.Probability.Kernel.CondDistrib
import SpikeTesting

/-! # Theorem 1: transcripts are simulated from a single normal observation -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

/-- A change of density by a small shift moves expectations by at most the shift. -/
lemma shift_le {X : Type*} [MeasurableSpace X] {ν : Measure X} {o : X → ℝ} (ho : Measurable o)
    (hl : ∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ x, F (o x) ∂ν = ∫⁻ z, F z ∂(gaussianReal 0 1))
    {θ : ℝ} (hθ : 0 ≤ θ) {φ : X → ℝ≥0∞} (hφ1 : ∀ x, φ x ≤ 1) :
    ∫⁻ x, φ x * ENNReal.ofReal (Real.exp (θ * o x - θ ^ 2 / 2)) ∂ν
      ≤ ∫⁻ x, φ x ∂ν + ENNReal.ofReal θ := by
  set S : Set ℝ := {z : ℝ | θ / 2 ≤ z} with hS
  have mS : MeasurableSet S := measurableSet_ge _
  have mi : Measurable (S.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator mS
  set L : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (θ * z - θ ^ 2 / 2)) with hL
  have mL : Measurable L := by fun_prop
  have h1 : ∀ x, φ x * L (o x) + S.indicator 1 (o x) ≤ φ x + L (o x) * S.indicator 1 (o x) := by
    intro x
    by_cases hx : o x ∈ S
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      have h2 : 1 ≤ L (o x) := by
        have hx : θ / 2 ≤ o x := hx
        rw [hL, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
        nlinarith
      obtain ⟨m, hm⟩ := le_iff_exists_add.1 h2
      rw [hm]
      calc φ x * (1 + m) + 1 = φ x + (1 + φ x * m) := by ring
        _ ≤ φ x + (1 + 1 * m) := by gcongr; exact hφ1 x
        _ = _ := by rw [one_mul]
    · rw [Set.indicator_of_notMem hx, add_zero, mul_zero, add_zero]
      have h2 : L (o x) ≤ 1 := by
        have hx : o x < θ / 2 := not_le.1 hx
        rw [hL, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
        nlinarith
      exact mul_le_of_le_one_right' h2
  have h2 := lintegral_mono (μ := ν) h1
  have mLi : Measurable fun x => L (o x) * S.indicator 1 (o x) := by fun_prop
  have mio : Measurable fun x => S.indicator (1 : ℝ → ℝ≥0∞) (o x) := by fun_prop
  rw [lintegral_add_right _ mio, lintegral_add_right _ mLi, hl _ mi,
    hl (fun z => L z * S.indicator 1 z) (by fun_prop), gauss_shift θ _ mi,
    lintegral_indicator_one mS] at h2
  have h3 : ∫⁻ z, S.indicator (1 : ℝ → ℝ≥0∞) (z + θ) ∂(gaussianReal 0 1)
      ≤ gaussianReal 0 1 S + ENNReal.ofReal θ := by
    have h4 : ∀ z, S.indicator (1 : ℝ → ℝ≥0∞) (z + θ)
        = {z : ℝ | θ / 2 ≤ z + θ}.indicator 1 z := fun z => rfl
    simp_rw [h4]
    rw [lintegral_indicator_one (measurableSet_le measurable_const (by fun_prop))]
    have h5 : {z : ℝ | θ / 2 ≤ z + θ} ⊆ S ∪ Set.Ico (-(θ / 2)) (θ / 2) := by
      intro z (hz : θ / 2 ≤ z + θ)
      by_cases h6 : θ / 2 ≤ z
      · exact Or.inl h6
      · exact Or.inr ⟨by linarith, not_le.1 h6⟩
    refine (measure_mono h5).trans ((measure_union_le _ _).trans ?_)
    gcongr
    refine (gauss_interval_le _ _).trans (le_of_eq ?_)
    congr 1; ring
  refine (ENNReal.add_le_add_iff_right (measure_ne_top (gaussianReal 0 1) S)).1 (h2.trans ?_)
  calc _ ≤ ∫⁻ x, φ x ∂ν + (gaussianReal 0 1 S + ENNReal.ofReal θ) := by gcongr
    _ = _ := by ring

/-- For a small signal, the likelihood ratio of a single observation is negligible. -/
lemma mixLR_le {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {o : X → ℝ}
    (ho : Measurable o)
    (hl : ∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ x, F (o x) ∂ν = ∫⁻ z, F z ∂(gaussianReal 0 1))
    {b : ℝ} (hb : 0 ≤ b) {φ : X → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1) :
    ∫⁻ x, φ x * mixLR b (o x) ∂ν ≤ ∫⁻ x, φ x ∂ν + ENNReal.ofReal b := by
  have h1 : ∀ x, φ x * mixLR b (o x) = ∫⁻ t, φ x * ENNReal.ofReal (Real.exp (b * t ^ 2 * o x
      - (b * t ^ 2) ^ 2 / 2)) ∂(gaussianReal 0 1) := fun x => by
    rw [mixLR, lintegral_const_mul _ (by fun_prop)]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  calc _ ≤ ∫⁻ t, (∫⁻ x, φ x ∂ν + ENNReal.ofReal b * ENNReal.ofReal (t ^ 2)) ∂(gaussianReal 0 1) := by
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.ofReal_mul hb]
        exact shift_le ho hl (by positivity) hφ1
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ (by fun_prop), gauss_second]
        simp

/-- The law of a single observation changes little with the signal. -/
lemma mixLR_near {b b' : ℝ} (h : b ≤ b') {F : ℝ → ℝ≥0∞} (hF : Measurable F) (hF1 : ∀ z, F z ≤ 1) :
    ∫⁻ z, F z * mixLR b' z ∂(gaussianReal 0 1)
        ≤ ∫⁻ z, F z * mixLR b z ∂(gaussianReal 0 1) + ENNReal.ofReal (b' - b) := by
  have h0 : ∀ c, ∫⁻ z, F z * mixLR c z ∂(gaussianReal 0 1)
      = ∫⁻ t, ∫⁻ z, F (z + c * t ^ 2) ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := fun c => by
    rw [← mixLR_spec c F hF]; simp_rw [mul_comm (F _)]
  rw [h0, h0]
  have h1 : ∀ t : ℝ, ∫⁻ z, F (z + b' * t ^ 2) ∂(gaussianReal 0 1)
      ≤ ∫⁻ z, F (z + b * t ^ 2) ∂(gaussianReal 0 1)
        + ENNReal.ofReal (b' - b) * ENNReal.ofReal (t ^ 2) := by
    intro t
    have h2 := shift_le (ν := gaussianReal 0 1) (o := id) measurable_id (fun _ _ => rfl)
      (θ := (b' - b) * t ^ 2) (mul_nonneg (by linarith) (sq_nonneg t))
      (φ := fun z => F (z + b * t ^ 2)) fun z => hF1 _
    have h3 := gauss_shift ((b' - b) * t ^ 2) (fun z => F (z + b * t ^ 2)) (by fun_prop)
    simp only [id] at h2
    simp_rw [mul_comm (F _)] at h2
    rw [h3] at h2
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine le_trans (le_of_eq ?_) h2
    refine lintegral_congr fun z => ?_
    congr 1; ring
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_right _ (by fun_prop), lintegral_const_mul _ (by fun_prop), gauss_second, mul_one]

section Joint

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {q : ℕ → Ω → (ℕ → Vec d) → Vec d}
  (hq : ∀ j, Measurable fun p : Ω × (ℕ → Vec d) => q j p.1 p.2)
include hq

lemma measurable_axis_joint (j : ℕ) :
    Measurable fun p : Ω × (ℕ → Vec d) => axis (fun j => q j p.1) j p.2 := by
  have h1 := measurable_simR (α := Ω × (ℕ → Vec d)) (X := fun j p r => dir (fun j => q j p.1) j r)
    (c := fun p => p.2) (fun j => Measurable.comp
      (g := fun p : Ω × (ℕ → Vec d) => dir (fun j => q j p.1) j p.2)
      (f := fun p : (Ω × (ℕ → Vec d)) × (ℕ → Vec d) => (p.1.1, p.2)) (measurable_dir hq j)
      (by fun_prop)) measurable_snd j
  exact Measurable.comp (g := fun p : Ω × (ℕ → Vec d) => dir (fun j => q j p.1) j p.2)
    (f := fun p : Ω × (ℕ → Vec d) => (p.1, simR (dir (fun j => q j p.1)) p.2 j)) (measurable_dir hq j)
    (measurable_fst.prodMk h1)

lemma measurable_fresh_joint (T : ℕ) :
    Measurable fun p : Ω × (ℕ → Vec d) => fresh (fun j => q j p.1) T p.2 := by
  have h1 := measurable_simR (α := Ω × (ℕ → Vec d)) (X := fun j p r => dir (fun j => q j p.1) j r)
    (c := fun p => p.2) (fun j => Measurable.comp
      (g := fun p : Ω × (ℕ → Vec d) => dir (fun j => q j p.1) j p.2)
      (f := fun p : (Ω × (ℕ → Vec d)) × (ℕ → Vec d) => (p.1.1, p.2)) (measurable_dir hq j)
      (by fun_prop)) measurable_snd T
  exact Measurable.comp (g := fun p : Ω × (ℕ → Vec d) => (build (fun j => q j p.1) p.2 T).2)
    (f := fun p : Ω × (ℕ → Vec d) => (p.1, simR (dir (fun j => q j p.1)) p.2 T))
    (measurable_build hq T).snd (measurable_fst.prodMk h1)

lemma measurable_obsOf (l : ℝ) (K T : ℕ) (b : ℝ) :
    Measurable fun p : Ω × ((ℕ → Vec d) × ℝ) => obsOf (fun j => q j p.1) l K T b p.2 := by
  have hx := measurable_axis_joint hq
  have hn : ∀ j, Measurable fun p : Ω × (ℕ → Vec d) => p.2 j := fun j => by fun_prop
  have hf : ∀ i, Measurable fun p : Ω × (ℕ → Vec d) =>
      frame (fun j => axis (fun j => q j p.1) j p.2) p.2 i := fun i =>
    measurable_gs (a := fun p : Ω × (ℕ → Vec d) =>
      interleave (fun j => axis (fun j => q j p.1) j p.2) p.2) (fun i => by
        unfold interleave
        split_ifs
        · exact hx _
        · exact hn _) i
  have he : Measurable fun p : Ω × (ℕ → Vec d) => lead (fun j => axis (fun j => q j p.1) j p.2)
      (frame (fun j => axis (fun j => q j p.1) j p.2) p.2) l K :=
    measurable_lead (x := fun (p : Ω × (ℕ → Vec d)) j => axis (fun j => q j p.1) j p.2)
      (f := fun p => frame (fun j => axis (fun j => q j p.1) j p.2) p.2) hx hf l K
  have hc : ∀ j, Measurable fun p : Ω × (ℕ → Vec d) => cutFrame (axis fun j => q j p.1) j p.2 := by
    intro j
    refine measurable_pi_iff.2 fun i => ?_
    unfold cutFrame
    split_ifs
    · exact hf i
    · exact measurable_const
  have hA : ∀ j, Measurable fun p : Ω × (ℕ → Vec d) => incA (axis fun j => q j p.1)
      (fun j n => frame (fun j => axis (fun j => q j p.1) j n) n j) (cutFrame (axis fun j => q j p.1))
      (fun j => 2 * j + 1) l (fun n => lead (fun j => axis (fun j => q j p.1) j n)
        (frame (fun j => axis (fun j => q j p.1) j n) n) l K) j p.2 := by
    intro j
    have h1 := Measurable.coef' (x := fun (p : Ω × (ℕ → Vec d)) j => axis (fun j => q j p.1) j p.2)
      (f := fun p => frame (fun j => axis (fun j => q j p.1) j p.2) p.2) hx (fun i => hf _) he l j
    have h2 := Measurable.scoreVecAt' (x := fun (p : Ω × (ℕ → Vec d)) j => axis (fun j => q j p.1) j p.2)
      (f := fun p => frame (fun j => axis (fun j => q j p.1) j p.2) p.2) hx (fun i => hf _) he l j
    have h3 : Measurable fun p : Ω × (ℕ → Vec d) => newY (cutFrame (axis fun j => q j p.1))
        (fun j => 2 * j + 1) p.2 j :=
      (measurable_tau _).comp (Measurable.resid' (hc j) (hn j) (2 * j + 1)).norm
    have h4 := Measurable.inner (𝕜 := ℝ) (hn j) h2
    unfold incA gain
    fun_prop
  have hV : ∀ j, Measurable fun p : Ω × (ℕ → Vec d) => incV (axis fun j => q j p.1)
      (fun j n => frame (fun j => axis (fun j => q j p.1) j n) n j) l
      (fun n => lead (fun j => axis (fun j => q j p.1) j n)
        (frame (fun j => axis (fun j => q j p.1) j n) n) l K) j p.2 := fun j =>
    Measurable.gainVar' (x := fun (p : Ω × (ℕ → Vec d)) j => axis (fun j => q j p.1) j p.2)
      (f := fun p => frame (fun j => axis (fun j => q j p.1) j p.2) p.2) hx (fun i => hf _) he l j
  have ht : Measurable fun p : Ω × ((ℕ → Vec d) × ℝ) => (p.1, p.2.1) := by fun_prop
  have hA' := Finset.measurable_sum (Finset.Ico K T) fun j _ => (hA j).comp ht
  have hV' := Finset.measurable_sum (Finset.Ico K T) fun j _ => (hV j).comp ht
  unfold obsOf obs padded total
  exact (hA'.add ((Real.continuous_sqrt.measurable.comp (measurable_const.sub hV')).mul
    (measurable_snd.comp measurable_snd))).div_const b

end Joint

section Simulation

variable {d : ℕ}

/-- The law of the coin and the replies when the matrix has the law of `W`. -/
noncomputable def Algorithm.nullLaw (A : Algorithm d) (T : ℕ) : Measure (A.Ω × (ℕ → Vec d)) :=
  (A.ρ.prod (goeFlat d)).map fun p => (p.1, A.replies T p.2 p.1)

/-- The law of the coin and the replies when the matrix has the law of `W + l • v vᵀ`, with a uniform
spike `v`. -/
noncomputable def Algorithm.spikedLaw (A : Algorithm d) (T : ℕ) (l : ℝ) :
    Measure (A.Ω × (ℕ → Vec d)) :=
  ((sphereLaw (Vec d)).prod (A.ρ.prod (goeFlat d))).map fun p =>
    (p.2.1, A.replies T (p.2.2 + l • tens p.1 p.1) p.2.1)

/-- The law of the observation `N + b G²`, for independent standard normal `N` and `G`. -/
noncomputable def mixLaw (b : ℝ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun p => p.1 + b * p.2 ^ 2

instance (b : ℝ) : IsProbabilityMeasure (mixLaw b) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

lemma lintegral_mixLaw (b : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z ∂(mixLaw b) = ∫⁻ z, mixLR b z * F z ∂(gaussianReal 0 1) := by
  rw [mixLaw, lintegral_map hF (by fun_prop), lintegral_prod_symm _ (by fun_prop), mixLR_spec b F hF]

/-- Two laws give each event the same probability up to `ε`. -/
def CloseLaws {S : Type*} [MeasurableSpace S] (μ ν : Measure S) (ε : ℝ) : Prop :=
  ∀ E : Set S, MeasurableSet E → μ E ≤ ν E + ENNReal.ofReal ε ∧ ν E ≤ μ E + ENNReal.ofReal ε

lemma Algorithm.measurable_null (A : Algorithm d) (T : ℕ) :
    Measurable fun p : A.Ω × Flat d => (p.1, A.replies T p.2 p.1) :=
  measurable_fst.prodMk (A.measurable_replies T)

lemma Algorithm.measurable_spiked (A : Algorithm d) (T : ℕ) (l : ℝ) :
    Measurable fun p : Vec d × (A.Ω × Flat d) => (p.2.1, A.replies T (p.2.2 + l • tens p.1 p.1) p.2.1) := by
  have mt : Measurable fun p : Vec d × (A.Ω × Flat d) => tens p.1 p.1 :=
    Measurable.tens' (by fun_prop) (by fun_prop)
  exact Measurable.comp (g := fun p : A.Ω × Flat d => (p.1, A.replies T p.2 p.1))
    (f := fun p : Vec d × (A.Ω × Flat d) => (p.2.1, p.2.2 + l • tens p.1 p.1)) (A.measurable_null T)
    (by fun_prop)

/-- The test that rejects on an event. -/
noncomputable def eventTest (A : Algorithm d) {E : Set (A.Ω × (ℕ → Vec d))} (hE : MeasurableSet E) :
    Decision A where
  reject ω r := E.indicator 1 (ω, r)
  meas := measurable_one.indicator hE
  le_one _ _ := Set.indicator_le_self' (fun _ _ => zero_le) _

lemma nullLaw_apply (A : Algorithm d) (T : ℕ) {E : Set (A.Ω × (ℕ → Vec d))} (hE : MeasurableSet E) :
    A.nullLaw T E = (eventTest A hE).level T := by
  have mi : Measurable (E.indicator (1 : A.Ω × (ℕ → Vec d) → ℝ≥0∞)) := measurable_one.indicator hE
  rw [← lintegral_indicator_one hE, Algorithm.nullLaw, lintegral_map mi (A.measurable_null T)]
  exact lintegral_prod _ (mi.comp (A.measurable_null T)).aemeasurable

lemma spikedLaw_apply (A : Algorithm d) (T : ℕ) (l : ℝ) {E : Set (A.Ω × (ℕ → Vec d))}
    (hE : MeasurableSet E) :
    A.spikedLaw T l E = ∫⁻ v, (eventTest A hE).power T l v ∂(sphereLaw (Vec d)) := by
  have mi : Measurable (E.indicator (1 : A.Ω × (ℕ → Vec d) → ℝ≥0∞)) := measurable_one.indicator hE
  have mc := mi.comp (A.measurable_spiked T l)
  rw [← lintegral_indicator_one hE, Algorithm.spikedLaw, lintegral_map mi (A.measurable_spiked T l)]
  refine (lintegral_prod _ mc.aemeasurable).trans (lintegral_congr fun v => ?_)
  exact lintegral_prod _ (mc.comp measurable_prodMk_left).aemeasurable

end Simulation

end AdaptiveSpike
