import SpikePad

/-! # Comparison of a likelihood ratio with a Gaussian one -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Set
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

/-- The likelihood ratio of `N + b G²` against `N` for a hidden standard normal `G`. -/
noncomputable def mixLR (b z : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (Real.exp (b * t ^ 2 * z - (b * t ^ 2) ^ 2 / 2)) ∂(gaussianReal 0 1)

lemma measurable_mixLR (b : ℝ) : Measurable (mixLR b) :=
  Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ =>
    ENNReal.ofReal (Real.exp (b * p.2 ^ 2 * p.1 - (b * p.2 ^ 2) ^ 2 / 2))) (by fun_prop)

section Compare

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
  {K T : ℕ} {A v : ℕ → (ℕ → S) → ℝ} {b : ℝ}

/-- The sum of the increments. -/
noncomputable def total (A : ℕ → (ℕ → S) → ℝ) (K T : ℕ) (n : ℕ → S) : ℝ :=
  ∑ j ∈ Finset.Ico K T, A j n

lemma measurable_total {A : ℕ → (ℕ → S) → ℝ} (hA : ∀ j, Measurable (A j)) (K T : ℕ) :
    Measurable (total A K T) := Finset.measurable_sum _ fun j _ => hA j

/-- The increments completed by an independent normal variable `s`, divided by the standard
deviation. -/
noncomputable def padded (A v : ℕ → (ℕ → S) → ℝ) (K T : ℕ) (b : ℝ) (p : (ℕ → S) × ℝ) : ℝ :=
  (total A K T p.1 + √(b ^ 2 - total v K T p.1) * p.2) / b

/-- The Gaussian exponent. -/
noncomputable def gexp (A v : ℕ → (ℕ → S) → ℝ) (K T : ℕ) (G : (ℕ → S) × E → ℝ) (p : (ℕ → S) × E) :
    ℝ := G p ^ 2 * total A K T p.1 - G p ^ 4 * total v K T p.1 / 2

variable (h : Incr μ K T A v b)
include h

lemma measurable_padded : Measurable (padded A v K T b) := by
  have h1 := measurable_total h.Am K T
  have h2 := measurable_total h.vm K T
  unfold padded; fun_prop

/-- The completed sum is exactly standard normal. -/
theorem padded_law (hb : 0 < b) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ n, ∫⁻ s, F (padded A v K T b (n, s)) ∂(gaussianReal 0 1) ∂(draws μ)
      = ∫⁻ r, F r ∂(gaussianReal 0 1) := by
  have h1 := h.padding μ (fun p => F (p.2 / b)) (by fun_prop) (fun r n n' _ => rfl)
  refine h1.trans ?_
  simp only [Real.sqrt_sq hb.le, mul_div_cancel_left₀ _ hb.ne', lintegral_const, measure_univ,
    mul_one]

variable {G : (ℕ → S) × E → ℝ} (hG : Measurable G)
  (hGn : ∀ n, ∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ g, F (G (n, g)) ∂ν = ∫⁻ r, F r ∂(gaussianReal 0 1))
  (hGb : ∀ g, Before K fun n => G (n, g))
include hG

lemma measurable_gexp : Measurable (gexp A v K T G) := by
  have h1 := measurable_total h.Am K T
  have h2 := measurable_total h.vm K T
  unfold gexp; fun_prop

include hGn

/-- The Gaussian likelihood ratio is that of a single observation. -/
theorem gexp_single (hb : 0 < b) (φ : (ℕ → S) → ℝ≥0∞) :
    ∫⁻ n, ∫⁻ g, φ n * ENNReal.ofReal (Real.exp (gexp A v K T G (n, g))) ∂ν ∂(draws μ)
      = ∫⁻ n, ∫⁻ s, φ n * mixLR b (padded A v K T b (n, s)) ∂(gaussianReal 0 1) ∂(draws μ) := by
  refine lintegral_congr fun n => ?_
  have h1 := hGn n (fun t => φ n * ENNReal.ofReal (Real.exp (t ^ 2 * total A K T n
    - t ^ 4 * total v K T n / 2))) (by fun_prop)
  have h2 : ∀ g, φ n * ENNReal.ofReal (Real.exp (gexp A v K T G (n, g)))
      = φ n * ENNReal.ofReal (Real.exp (G (n, g) ^ 2 * total A K T n
        - G (n, g) ^ 4 * total v K T n / 2)) := fun g => rfl
  simp_rw [h2]
  rw [h1]
  have mp := measurable_padded h
  have h3 : ∀ s, φ n * mixLR b (padded A v K T b (n, s)) = ∫⁻ t, φ n * ENNReal.ofReal (Real.exp
      (b * t ^ 2 * padded A v K T b (n, s) - (b * t ^ 2) ^ 2 / 2)) ∂(gaussianReal 0 1) := fun s => by
    rw [mixLR, lintegral_const_mul _ (by fun_prop)]
  simp_rw [h3]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun t => ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  congr 1
  have h4 := pad_exp (θ := t ^ 2) (α := total A K T n) (V := total v K T n) (b := b) (h.sum n)
  rw [show t ^ 4 * total v K T n / 2 = (t ^ 2) ^ 2 * total v K T n / 2 by ring, ← h4]
  refine lintegral_congr fun s => ?_
  congr 2
  rw [padded]; field_simp

include hGb

lemma gexp_tail (M : ℝ) (hM : 0 ≤ M) :
    ∫⁻ p, {p | M < |G p|}.indicator 1 p * ENNReal.ofReal (Real.exp (gexp A v K T G p))
      ∂((draws μ).prod ν) ≤ ENNReal.ofReal (2 * Real.exp (-M ^ 2 / 2)) := by
  have mg := measurable_gexp h hG
  have hS : MeasurableSet {p : (ℕ → S) × E | M < |G p|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have mi : Measurable ({p : (ℕ → S) × E | M < |G p|}.indicator (1 : (ℕ → S) × E → ℝ≥0∞)) :=
    measurable_one.indicator hS
  have hR : MeasurableSet {r : ℝ | M < |r|} := measurableSet_lt measurable_const (by fun_prop)
  have mr : Measurable ({r : ℝ | M < |r|}.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hR
  have hrw : ∀ n g, {p : (ℕ → S) × E | M < |G p|}.indicator (1 : (ℕ → S) × E → ℝ≥0∞) (n, g)
      = {r : ℝ | M < |r|}.indicator 1 (G (n, g)) := fun n g => rfl
  rw [lintegral_prod_symm _ (by fun_prop)]
  have h1 : ∀ g, ∫⁻ n, {p : (ℕ → S) × E | M < |G p|}.indicator 1 (n, g)
        * ENNReal.ofReal (Real.exp (gexp A v K T G (n, g))) ∂(draws μ)
      = ∫⁻ n, {r : ℝ | M < |r|}.indicator 1 (G (n, g)) ∂(draws μ) := fun g => by
    have h2 := h.exp_mart μ (θ := fun n => G (n, g) ^ 2)
      (ψ := fun n => {r : ℝ | M < |r|}.indicator 1 (G (n, g))) (by fun_prop) (by fun_prop)
      ((hGb g).comp fun t => t ^ 2) ((hGb g).comp _)
    rw [← h2]
    refine lintegral_congr fun n => ?_
    rw [hrw, gexp]
    congr 3
    simp only [total]; ring
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have h3 : ∀ n, ∫⁻ g, {r : ℝ | M < |r|}.indicator 1 (G (n, g)) ∂ν
      = gaussianReal 0 1 {r | M < |r|} := fun n => by
    rw [hGn n _ mr, lintegral_indicator_one hR]
  simp_rw [h3]
  rw [lintegral_const, measure_univ, mul_one]
  exact gauss_tail hM

lemma gexp_square (M : ℝ) :
    ∫⁻ p, ({p | |G p| ≤ M}.indicator 1 p * ENNReal.ofReal (Real.exp (gexp A v K T G p))) ^ (2 : ℝ)
      ∂((draws μ).prod ν) ≤ ENNReal.ofReal (Real.exp (M ^ 4 * b ^ 2)) := by
  have mg := measurable_gexp h hG
  have mA := measurable_total h.Am K T
  have mv := measurable_total h.vm K T
  have hS : MeasurableSet {p : (ℕ → S) × E | |G p| ≤ M} := measurableSet_le (by fun_prop) measurable_const
  have mi : Measurable ({p : (ℕ → S) × E | |G p| ≤ M}.indicator (1 : (ℕ → S) × E → ℝ≥0∞)) :=
    measurable_one.indicator hS
  have h0 : ∀ p : (ℕ → S) × E, ({p | |G p| ≤ M}.indicator 1 p
        * ENNReal.ofReal (Real.exp (gexp A v K T G p))) ^ (2 : ℝ)
      ≤ ENNReal.ofReal (Real.exp (M ^ 4 * b ^ 2)) * ENNReal.ofReal (Real.exp
        ((2 * G p ^ 2) * total A K T p.1 - (2 * G p ^ 2) ^ 2 * total v K T p.1 / 2)) := fun p => by
    by_cases hp : |G p| ≤ M
    · have hV0 : 0 ≤ total v K T p.1 := Finset.sum_nonneg fun j _ => h.v0 j _
      have hVb : total v K T p.1 ≤ b ^ 2 := h.sum p.1
      have hM4 : G p ^ 4 ≤ M ^ 4 := by
        have : |G p| ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hp 4
        rwa [← abs_pow, abs_of_nonneg (by positivity)] at this
      rw [indicator_of_mem (show p ∈ {p | |G p| ≤ M} from hp), Pi.one_apply, one_mul,
        ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h5 : G p ^ 4 * total v K T p.1 ≤ M ^ 4 * b ^ 2 := by gcongr
      rw [gexp]; linarith
    · rw [indicator_of_notMem (show p ∉ {p | |G p| ≤ M} from hp), zero_mul,
        ENNReal.zero_rpow_of_pos (by norm_num)]
      exact bot_le
  refine (lintegral_mono h0).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_prod_symm _ (by fun_prop)]
  have h1 : ∀ g, ∫⁻ n, ENNReal.ofReal (Real.exp ((2 * G (n, g) ^ 2) * total A K T n
      - (2 * G (n, g) ^ 2) ^ 2 * total v K T n / 2)) ∂(draws μ) = 1 := fun g => by
    have h2 := h.exp_mart μ (θ := fun n => 2 * G (n, g) ^ 2) (ψ := fun _ => 1) (by fun_prop)
      (by fun_prop) ((hGb g).comp fun t => 2 * t ^ 2) (before_const _ _)
    simpa [total] using h2
  simp_rw [h1]
  simp

/-- **Comparison.** If the exponent of a likelihood ratio `D` exceeds the Gaussian exponent, up to a
small error, outside a set of small probability, then the integrals of a bounded function against the
two likelihood ratios are close. -/
theorem compare_lower {D : (ℕ → S) × E → ℝ≥0∞} (hD : Measurable D)
    (hD1 : ∫⁻ p, D p ∂((draws μ).prod ν) = 1) {B : Set ((ℕ → S) × E)} {δ ε M : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M)
    (hB : ((draws μ).prod ν) B ≤ ENNReal.ofReal δ)
    (hle : ∀ p ∉ B, ENNReal.ofReal (Real.exp (gexp A v K T G p - ε)) ≤ D p)
    {φ : (ℕ → S) → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ n, φ n ≤ 1) :
    ∫⁻ n, ∫⁻ g, φ n * ENNReal.ofReal (Real.exp (gexp A v K T G (n, g))) ∂ν ∂(draws μ)
      ≤ ∫⁻ n, ∫⁻ g, φ n * D (n, g) ∂ν ∂(draws μ)
        + ENNReal.ofReal (2 * ε + 2 * Real.exp (-M ^ 2 / 2) + √δ * Real.exp (M ^ 4 * b ^ 2 / 2)) := by
  have mg := measurable_gexp h hG
  set P := (draws μ).prod ν with hP
  set D₂ : (ℕ → S) × E → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (gexp A v K T G p)) with hD₂
  have mD₂ : Measurable D₂ := by fun_prop
  set B' := toMeasurable P B
  have hB' : MeasurableSet B' := measurableSet_toMeasurable _ _
  have hBB : B ⊆ B' := subset_toMeasurable _ _
  have hPB : P B' ≤ ENNReal.ofReal δ := (measure_toMeasurable B).trans_le hB
  have hT : MeasurableSet {p : (ℕ → S) × E | M < |G p|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hC : MeasurableSet {p : (ℕ → S) × E | |G p| ≤ M} :=
    measurableSet_le (by fun_prop) measurable_const
  have mT : Measurable ({p : (ℕ → S) × E | M < |G p|}.indicator (1 : (ℕ → S) × E → ℝ≥0∞)) :=
    measurable_one.indicator hT
  have mC : Measurable ({p : (ℕ → S) × E | |G p| ≤ M}.indicator (1 : (ℕ → S) × E → ℝ≥0∞)) :=
    measurable_one.indicator hC
  have mB : Measurable (B'.indicator (1 : (ℕ → S) × E → ℝ≥0∞)) := measurable_one.indicator hB'
  have hexp : Real.exp ε ≤ 1 + 2 * ε := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := ε) (by rwa [abs_of_nonneg hε])
    have h2 := (abs_le.1 h1).2
    nlinarith
  have point : ∀ p, φ p.1 * D₂ p ≤ φ p.1 * D p + ENNReal.ofReal (2 * ε) * D p
      + {p | M < |G p|}.indicator 1 p * D₂ p
      + B'.indicator 1 p * ({p | |G p| ≤ M}.indicator 1 p * D₂ p) := fun p => by
    by_cases hp : p ∈ B'
    · by_cases hpM : |G p| ≤ M
      · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ {p | |G p| ≤ M} from hpM)]
        simp only [Pi.one_apply, one_mul]
        refine le_trans ?_ le_add_self
        exact mul_le_of_le_one_left bot_le (hφ1 _)
      · rw [indicator_of_mem (show p ∈ {p | M < |G p|} from not_le.1 hpM)]
        simp only [Pi.one_apply, one_mul]
        refine le_trans ?_ le_self_add
        refine le_trans ?_ le_add_self
        exact mul_le_of_le_one_left bot_le (hφ1 _)
    · refine le_trans ?_ le_self_add
      refine le_trans ?_ le_self_add
      have h1 := hle p fun hb => hp (hBB hb)
      have h2 : D₂ p ≤ ENNReal.ofReal (1 + 2 * ε) * D p := by
        calc D₂ p = ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp (gexp A v K T G p - ε)) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hD₂]; ring_nf
          _ ≤ _ := by gcongr
      calc φ p.1 * D₂ p ≤ φ p.1 * (ENNReal.ofReal (1 + 2 * ε) * D p) := by gcongr
        _ = φ p.1 * D p + φ p.1 * (ENNReal.ofReal (2 * ε) * D p) := by
            rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]; ring
        _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left bot_le (hφ1 _))
  have i1 : ∫⁻ p, {p | M < |G p|}.indicator 1 p * D₂ p ∂P
      ≤ ENNReal.ofReal (2 * Real.exp (-M ^ 2 / 2)) := gexp_tail h hG hGn hGb M hM
  have i2 : ∫⁻ p, B'.indicator 1 p * ({p | |G p| ≤ M}.indicator 1 p * D₂ p) ∂P
      ≤ ENNReal.ofReal (√δ * Real.exp (M ^ 4 * b ^ 2 / 2)) := by
    have hpq : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq mB.aemeasurable
      (mC.mul mD₂).aemeasurable).trans ?_
    have h1 : ∫⁻ p, B'.indicator (1 : (ℕ → S) × E → ℝ≥0∞) p ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal δ := by
      refine le_trans (le_of_eq ?_) hPB
      rw [← lintegral_indicator_one hB']
      refine lintegral_congr fun p => ?_
      by_cases hp : p ∈ B' <;> simp [hp]
    have h2 := gexp_square h hG hGn hGb M
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine mul_le_mul' ?_ ?_
    · refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg hδ (by norm_num), Real.sqrt_eq_rpow]
    · refine (ENNReal.rpow_le_rpow h2 (by norm_num)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
      congr 2; ring
  have mφ : Measurable fun p : (ℕ → S) × E => φ p.1 := hφ.comp measurable_fst
  have j1 : ∫⁻ n, ∫⁻ g, φ n * D₂ (n, g) ∂ν ∂(draws μ) = ∫⁻ p, φ p.1 * D₂ p ∂P :=
    (lintegral_prod (fun p : (ℕ → S) × E => φ p.1 * D₂ p) (by fun_prop)).symm
  have j2 : ∫⁻ n, ∫⁻ g, φ n * D (n, g) ∂ν ∂(draws μ) = ∫⁻ p, φ p.1 * D p ∂P :=
    (lintegral_prod (fun p : (ℕ → S) × E => φ p.1 * D p) (by fun_prop)).symm
  rw [j2]
  refine (j1.trans_le (lintegral_mono point)).trans ?_
  rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop),
    lintegral_add_right _ (by fun_prop), lintegral_const_mul _ hD, hD1, mul_one,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ← add_assoc, ← add_assoc]
  gcongr

end Compare

end AdaptiveSpike
