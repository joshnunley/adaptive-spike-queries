import SpikeClock

/-! # The tail of the normal law, and a normal test that is slightly mistuned -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

namespace AdaptiveSpike

/-- The normal tail is smaller than `exp (-u² / 2)` by a factor that vanishes. -/
lemma tail_mills {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) :
    tailProb u ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / 2) * (η + Real.exp (-u * η))) := by
  set F : ℝ → ℝ≥0∞ := fun z => {z : ℝ | u ≤ z}.indicator 1 z
    * ENNReal.ofReal (Real.exp (-(u * z - u ^ 2 / 2))) with hF
  have mi : Measurable ({z : ℝ | u ≤ z}.indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_ge u)
  have mF : Measurable F := by fun_prop
  have h1 := gauss_shift u F mF
  have h2 : ∀ z, ENNReal.ofReal (Real.exp (u * z - u ^ 2 / 2)) * F z = {z : ℝ | u ≤ z}.indicator 1 z := by
    intro z
    rw [hF]
    simp only
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  simp_rw [h2] at h1
  rw [lintegral_indicator_one (measurableSet_ge u)] at h1
  rw [tailProb, h1]
  have h3 : ∀ z, F (z + u) ≤ (Set.Ico 0 η).indicator (fun _ => ENNReal.ofReal (Real.exp (-u ^ 2 / 2))) z
      + ENNReal.ofReal (Real.exp (-u ^ 2 / 2) * Real.exp (-u * η)) := by
    intro z
    rw [hF]
    simp only
    by_cases hz : u ≤ z + u
    · have hz0 : 0 ≤ z := by linarith
      rw [Set.indicator_of_mem (s := {z : ℝ | u ≤ z}) hz, Pi.one_apply, one_mul]
      have h4 : -(u * (z + u) - u ^ 2 / 2) = -u ^ 2 / 2 + -u * z := by ring
      rw [h4, Real.exp_add]
      by_cases h5 : z < η
      · rw [Set.indicator_of_mem (s := Set.Ico 0 η) ⟨hz0, h5⟩]
        refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
        nlinarith
      · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
        have h6 : -u * z ≤ -u * η := by nlinarith [not_lt.1 h5]
        gcongr
    · rw [Set.indicator_of_notMem (s := {z : ℝ | u ≤ z}) hz, zero_mul]
      exact zero_le
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator_const measurableSet_Ico]
  simp only [lintegral_const, measure_univ, mul_one]
  have h7 := gauss_interval_le 0 η
  rw [sub_zero] at h7
  calc _ ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) * ENNReal.ofReal η
        + ENNReal.ofReal (Real.exp (-u ^ 2 / 2) * Real.exp (-u * η)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1; ring

/-- The lower tail after a shift. -/
lemma tilt_low (θ c : ℝ) :
    ∫⁻ x, {x : ℝ | x ≤ c}.indicator 1 x * tiltLR θ x ∂(gaussianReal 0 1) = tailProb (θ - c) := by
  have mS : MeasurableSet {x : ℝ | x ≤ c} := measurableSet_le measurable_id measurable_const
  have mi : Measurable ({x : ℝ | x ≤ c}.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator mS
  have h := gauss_shift θ _ mi
  simp_rw [mul_comm]
  refine Eq.trans h ?_
  have h4 : ∀ x, {x : ℝ | x ≤ c}.indicator (1 : ℝ → ℝ≥0∞) (x + θ)
      = {x : ℝ | x + θ ≤ c}.indicator 1 x := fun x => by
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  simp_rw [h4]
  rw [lintegral_indicator_one (measurableSet_le (by fun_prop) measurable_const)]
  have h5 := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h5
  rw [tailProb, ← h5, Measure.map_apply measurable_neg (measurableSet_ge _), h5]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor <;> intro h <;> linarith

section Mistuned

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {o o' : X → ℝ}
  (mo : Measurable o) (mo' : Measurable o')
  (hl : ∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ x, F (o x) ∂ν = ∫⁻ z, F z ∂(gaussianReal 0 1))
include mo mo' hl

/-- A test based on `o'` detects a shift of `o` if the two are close under the null law. -/
lemma mistuned_fixed {θ u z₀ : ℝ} (hθ : 0 ≤ θ) :
    1 ≤ ∫⁻ x, {x | u < o' x}.indicator 1 x * tiltLR θ (o x) ∂ν + tailProb (θ - u - 1)
      + ENNReal.ofReal (Real.exp ((θ + z₀) ^ 2 / 2)) * ν {x | 1 < o x - o' x} + tailProb z₀ := by
  have mt : Measurable fun x => tiltLR θ (o x) := by unfold tiltLR; fun_prop
  have m1 : MeasurableSet {x | u < o' x} := measurableSet_lt measurable_const mo'
  have m2 : MeasurableSet {x | 1 < o x - o' x} := measurableSet_lt measurable_const (by fun_prop)
  have m3 : MeasurableSet {z : ℝ | z ≤ u + 1} := measurableSet_le measurable_id measurable_const
  have i1 : Measurable ({x | u < o' x}.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator m1
  have i2 : Measurable ({x | 1 < o x - o' x}.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator m2
  have i3 : Measurable ({z : ℝ | z ≤ u + 1}.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator m3
  have h1 : ∫⁻ x, tiltLR θ (o x) ∂ν = 1 := by
    rw [hl (fun z => tiltLR θ z) (by unfold tiltLR; fun_prop), lintegral_tilt]
  have h2 : ∀ x, tiltLR θ (o x) ≤ {x | u < o' x}.indicator 1 x * tiltLR θ (o x)
      + {z : ℝ | z ≤ u + 1}.indicator 1 (o x) * tiltLR θ (o x)
      + {x | 1 < o x - o' x}.indicator 1 x * tiltLR θ (o x) := by
    intro x
    rw [← add_mul, ← add_mul]
    refine le_mul_of_one_le_left' ?_
    by_cases a1 : u < o' x
    · rw [Set.indicator_of_mem (s := {x | u < o' x}) a1, Pi.one_apply, add_assoc]
      exact le_self_add
    · by_cases a2 : o x ≤ u + 1
      · rw [Set.indicator_of_mem (s := {z : ℝ | z ≤ u + 1}) a2, Pi.one_apply]
        exact le_add_right le_add_self
      · have a3 : 1 < o x - o' x := by linarith [not_lt.1 a1, not_le.1 a2]
        rw [Set.indicator_of_mem (s := {x | 1 < o x - o' x}) a3, Pi.one_apply]
        exact le_add_self
  have h3 := lintegral_mono (μ := ν) h2
  have n1 : Measurable fun x => {x | u < o' x}.indicator (1 : X → ℝ≥0∞) x * tiltLR θ (o x) := i1.mul mt
  have n3 : Measurable fun x => {z : ℝ | z ≤ u + 1}.indicator (1 : ℝ → ℝ≥0∞) (o x) * tiltLR θ (o x) :=
    (i3.comp mo).mul mt
  have n4 : Measurable fun x => {x | 1 < o x - o' x}.indicator (1 : X → ℝ≥0∞) x * tiltLR θ (o x) :=
    i2.mul mt
  rw [h1, lintegral_add_right _ n4, lintegral_add_right _ n3,
    hl (fun z => {z : ℝ | z ≤ u + 1}.indicator 1 z * tiltLR θ z) (by unfold tiltLR; fun_prop),
    tilt_low] at h3
  have h4 := tilt_cap (ν := ν) (o := o) hl hθ (z := θ + z₀) (φ := {x | 1 < o x - o' x}.indicator 1) i2
    (Set.indicator_le_self' fun _ _ => zero_le)
  rw [lintegral_indicator_one m2, add_sub_cancel_left] at h4
  refine h3.trans ?_
  rw [show θ - (u + 1) = θ - u - 1 by ring, add_assoc _ (ENNReal.ofReal _ * _) _]
  gcongr

/-- The same for the mixture over the hidden normal variable. -/
lemma mistuned {b u z₀ lo hi : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z₀) {H : Set ℝ} (mH : MeasurableSet H)
    (h1 : ∀ t ∈ H, lo ≤ b * t ^ 2) (h2 : ∀ t ∈ H, b * t ^ 2 ≤ hi) :
    gaussianReal 0 1 H ≤ ∫⁻ x, {x | u < o' x}.indicator 1 x * mixLR b (o x) ∂ν
      + (tailProb (lo - u - 1) + ENNReal.ofReal (Real.exp ((hi + z₀) ^ 2 / 2))
        * ν {x | 1 < o x - o' x} + tailProb z₀) := by
  have m1 : MeasurableSet {x | u < o' x} := measurableSet_lt measurable_const mo'
  have i1 : Measurable ({x | u < o' x}.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator m1
  rw [mix_swap ν mo i1 b]
  set E := tailProb (lo - u - 1) + ENNReal.ofReal (Real.exp ((hi + z₀) ^ 2 / 2))
        * ν {x | 1 < o x - o' x} + tailProb z₀ with hE
  have h3 : ∀ t, H.indicator 1 t ≤ ∫⁻ x, {x | u < o' x}.indicator 1 x * tiltLR (b * t ^ 2) (o x) ∂ν + E := by
    intro t
    by_cases ht : t ∈ H
    · rw [Set.indicator_of_mem ht, Pi.one_apply]
      have hθ : 0 ≤ b * t ^ 2 := by positivity
      have hh := h2 t ht
      have hl' := h1 t ht
      refine (mistuned_fixed mo mo' hl hθ (u := u) (z₀ := z₀)).trans ?_
      rw [hE, add_assoc, add_assoc, add_assoc]
      gcongr
      exact tailProb_anti (by linarith)
    · rw [Set.indicator_of_notMem ht]; exact zero_le
  have h4 := lintegral_mono (μ := gaussianReal 0 1) h3
  rw [lintegral_indicator_one mH, lintegral_add_right _ measurable_const] at h4
  simpa using h4

end Mistuned

end AdaptiveSpike
