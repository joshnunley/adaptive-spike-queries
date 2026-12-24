import SpikeMonitor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Asymptotics for the deadlines -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

namespace AdaptiveSpike

/-- The scale `u_d = √(2 log log d)` of the detection threshold. -/
noncomputable def bar (d : ℕ) : ℝ := √(2 * Real.log (Real.log d))

/-- The first date at which the signal reaches `s * u_d`. -/
noncomputable def dueDate (s l : ℝ) (d : ℕ) : ℕ := sInf {t : ℕ | s * bar d ≤ signal l d t}

lemma tendsto_logd : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_loglog : Tendsto (fun d : ℕ => Real.log (Real.log d)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_logd

lemma tendsto_bar : Tendsto bar atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_loglog.const_mul_atTop two_pos)

/-- Powers of the logarithm are negligible. -/
lemma log_small (c C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, C * Real.exp (c * Real.log (Real.log d)) ≤ η * scale d := by
  have h1 := (isLittleO_log_rpow_rpow_atTop c (show (0 : ℝ) < 1 / 400 by norm_num)).const_mul_left C
  have h2 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (h1.def hη)
  filter_upwards [h2, tendsto_logd.eventually_gt_atTop 0, eventually_gt_atTop 0] with d h3 h4 h5
  have h6 : Real.log (d : ℝ) ^ c = Real.exp (c * Real.log (Real.log d)) := by
    rw [Real.rpow_def_of_pos h4]; ring_nf
  rw [h6, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h3
  exact (le_abs_self _).trans h3

/-- Exponential decay in `log log d`. -/
lemma loglog_decay {c : ℝ} (hc : 0 < c) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, C * (Real.log (Real.log d) + 1) ^ 2 * Real.exp (-c * Real.log (Real.log d)) ≤ η := by
  have h1 : Tendsto (fun L : ℝ => C * (L + 1) ^ 2 * Real.exp (-c * L)) atTop (𝓝 0) := by
    have h2 : ∀ n : ℕ, Tendsto (fun L : ℝ => L ^ n * Real.exp (-c * L)) atTop (𝓝 0) := fun n => by
      have h3 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n c hc
      refine h3.congr fun L => ?_
      rw [Real.rpow_natCast]
    have h4 := (((h2 2).add ((h2 1).const_mul 2)).add (h2 0)).const_mul C
    simp only [mul_zero, add_zero] at h4
    refine h4.congr fun L => ?_
    ring
  exact tendsto_loglog.eventually (h1.eventually (ge_mem_nhds hη))

lemma tailProb_small {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ c ≥ C, tailProb c ≤ ENNReal.ofReal ε := by
  obtain ⟨M, hM, h1⟩ := exists_tail hε
  refine ⟨M + 1, fun c hc => (tailProb_anti hc).trans ?_⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h1)
  have h2 : {z : ℝ | M + 1 ≤ z} ⊆ {r : ℝ | M < |r|} := fun z (hz : M + 1 ≤ z) => by
    have h3 : M < |z| := by linarith [le_abs_self z]
    exact h3
  exact (measure_mono h2).trans (gauss_tail hM)

/-- The values of the hidden normal variable near the boundary have small probability. -/
lemma boundary_small {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (gaussianReal 0 1).real {t | 1 - δ < s * t ^ 2}
      ≤ (gaussianReal 0 1).real {t | 1 + δ < s * t ^ 2} + ε := by
  refine ⟨min (1 / 2) (s * ε ^ 2 / 32), by positivity, by
    linarith [min_le_left (1 / 2 : ℝ) (s * ε ^ 2 / 32)], ?_⟩
  set δ := min (1 / 2 : ℝ) (s * ε ^ 2 / 32) with hδ
  have h0 : 0 < δ := by positivity
  have h1 : δ ≤ 1 / 2 := min_le_left _ _
  have h2 : δ ≤ s * ε ^ 2 / 32 := min_le_right _ _
  set x := √((1 - δ) / s) with hx
  set w := √(2 * δ / s) with hw
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hx2 : s * x ^ 2 = 1 - δ := by
    rw [hx, Real.sq_sqrt (div_nonneg (by linarith) hs.le)]; field_simp
  have hw2 : s * w ^ 2 = 2 * δ := by rw [hw, Real.sq_sqrt (by positivity)]; field_simp
  have hw3 : 4 * w ≤ ε := by
    have h3 : (4 * w) ^ 2 ≤ ε ^ 2 := by
      have h4 : s * (4 * w) ^ 2 ≤ s * ε ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left h4 hs
    exact (abs_le_of_sq_le_sq' h3 hε.le).2
  have key : ∀ t : ℝ, 0 ≤ t → 1 - δ < s * t ^ 2 → s * t ^ 2 ≤ 1 + δ → x < t ∧ t < x + 2 * w := by
    intro t ht h3 h4
    constructor
    · by_contra h5
      have h5 := not_lt.1 h5
      have h6 : t ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ht h5 2
      nlinarith
    · by_contra h5
      have h5 := not_lt.1 h5
      have h6 : (x + 2 * w) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
      have h7 : x ^ 2 + 4 * w ^ 2 ≤ t ^ 2 := by nlinarith [mul_nonneg hx0 hw0.le]
      nlinarith
  have hsub : {t : ℝ | 1 - δ < s * t ^ 2} ⊆ {t | 1 + δ < s * t ^ 2} ∪
      (Set.Ico x (x + 2 * w) ∪ Set.Ico (-(x + 2 * w)) (-x)) := by
    intro t (ht : 1 - δ < s * t ^ 2)
    by_cases h3 : 1 + δ < s * t ^ 2
    · exact Or.inl h3
    · refine Or.inr ?_
      rcases le_total 0 t with h4 | h4
      · obtain ⟨h5, h6⟩ := key t h4 ht (not_lt.1 h3)
        exact Or.inl ⟨h5.le, h6⟩
      · obtain ⟨h5, h6⟩ := key (-t) (by linarith) (by rwa [neg_sq]) (by rw [neg_sq]; exact not_lt.1 h3)
        exact Or.inr ⟨by linarith, by linarith⟩
  have hi : ∀ y z : ℝ, y ≤ z → (gaussianReal 0 1).real (Set.Ico y z) ≤ z - y := fun y z hyz =>
    ENNReal.toReal_le_of_le_ofReal (by linarith) (gauss_interval_le y z)
  have h8 := hi x (x + 2 * w) (by linarith)
  have h9 := hi (-(x + 2 * w)) (-x) (by linarith)
  have h10 := (measureReal_mono (μ := gaussianReal 0 1) hsub).trans (measureReal_union_le _ _)
  have h11 := measureReal_union_le (μ := gaussianReal 0 1) (Set.Ico x (x + 2 * w))
    (Set.Ico (-(x + 2 * w)) (-x))
  linarith

end AdaptiveSpike
