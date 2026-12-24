import SpikeLength
import SpikeFresh

/-! # Predictable Gaussian increments, padded to a fixed variance -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

lemma lintegral_scale (s : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ r, F (s * r) ∂(gaussianReal 0 1) = ∫⁻ r, F r ∂(gaussianReal 0 (Real.toNNReal (s ^ 2))) := by
  have h : (gaussianReal 0 1).map (fun r => s * r) = gaussianReal 0 (Real.toNNReal (s ^ 2)) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg s)]
  rw [← h, lintegral_map hF (by fun_prop)]

/-- The sum of two independent normal variables. -/
lemma lintegral_add_gauss {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ r, ∫⁻ s, F (√u * r + √v * s) ∂(gaussianReal 0 1) ∂(gaussianReal 0 1)
      = ∫⁻ r, F (√(u + v) * r) ∂(gaussianReal 0 1) := by
  have h1 : ∀ r, ∫⁻ s, F (√u * r + √v * s) ∂(gaussianReal 0 1)
      = ∫⁻ s, F (√u * r + s) ∂(gaussianReal 0 (Real.toNNReal (√v ^ 2))) := fun r =>
    lintegral_scale (√v) (fun s => F (√u * r + s)) (by fun_prop)
  simp_rw [h1]
  have h2 := lintegral_scale (√u)
    (fun r => ∫⁻ s, F (r + s) ∂(gaussianReal 0 (Real.toNNReal (√v ^ 2))))
    (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => F (p.1 + p.2)) (by fun_prop))
  have h3 := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := Real.toNNReal (√u ^ 2))
    (v₂ := Real.toNNReal (√v ^ 2))
  have h4 : ∫⁻ r, ∫⁻ s, F (r + s) ∂(gaussianReal 0 (Real.toNNReal (√v ^ 2)))
        ∂(gaussianReal 0 (Real.toNNReal (√u ^ 2)))
      = ∫⁻ r, F r ∂((gaussianReal 0 (Real.toNNReal (√u ^ 2))).conv
          (gaussianReal 0 (Real.toNNReal (√v ^ 2)))) := by
    rw [Measure.conv, lintegral_map hF (by fun_prop),
      lintegral_prod (fun p : ℝ × ℝ => F (p.1 + p.2)) (by fun_prop)]
  rw [h2, h4, h3, lintegral_scale (√(u + v)) F hF]
  congr 2
  · simp
  · rw [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sq_sqrt (by positivity), Real.toNNReal_add hu hv]

/-- A normal variable obtained from the known part of a Gaussian vector and from its length. -/
theorem gain_law {d k : ℕ} {f : ℕ → Vec d} (hf : Ortho f k) {w : Vec d} (hw : resid f k w = 0)
    {τ : ℝ → ℝ} (hτ : Measurable τ)
    (hτl : (stdGaussian (Vec d)).map (fun z => τ ‖resid f k z‖) = gaussianReal 0 1)
    (c : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F (⟪z, w⟫ + c * τ ‖resid f k z‖) ∂(stdGaussian (Vec d))
      = ∫⁻ r, F (√(‖w‖ ^ 2 + c ^ 2) * r) ∂(gaussianReal 0 1) := by
  have hr : ∀ z, ⟪z, w⟫ = ⟪w, z - resid f k z⟫ := fun z => by
    rw [inner_sub_right, ← resid_symm, hw, inner_zero_left, sub_zero, real_inner_comm]
  have mr : Measurable fun z : Vec d => resid f k z :=
    Measurable.resid' measurable_const measurable_id k
  have h1 := lintegral_std_split hf (fun p => F (⟪w, p.1⟫ + c * τ ‖p.2‖)) (by fun_prop)
  dsimp only at h1
  simp_rw [← hr] at h1
  rw [h1]
  have h2 : ∀ z : Vec d, ∫⁻ z', F (⟪z, w⟫ + c * τ ‖resid f k z'‖) ∂(stdGaussian (Vec d))
      = ∫⁻ s, F (⟪z, w⟫ + c * s) ∂(gaussianReal 0 1) := fun z => by
    rw [← hτl, lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [h2, real_inner_comm w]
  rw [lintegral_std_inner w (fun r => ∫⁻ s, F (r + c * s) ∂(gaussianReal 0 1))
    (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => F (p.1 + c * p.2)) (by fun_prop))]
  have h3 := lintegral_add_gauss (sq_nonneg ‖w‖) (sq_nonneg c) F hF
  rw [← h3]
  refine lintegral_congr fun r => ?_
  rw [Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq_eq_abs]
  rcases abs_cases c with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h4]
  have h5 := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h5
  conv_lhs => rw [← h5]
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp

section Padding

variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

/-- `A j` is a normal variable with variance `v j` given the draws before `j`, for the dates `j` from
`K` to `T`, where `v j` depends only on these draws and the sum of the variances is at most `b ^ 2`. -/
structure Incr (K T : ℕ) (A v : ℕ → (ℕ → S) → ℝ) (b : ℝ) : Prop where
  KT : K ≤ T
  Am : ∀ j, Measurable (A j)
  vm : ∀ j, Measurable (v j)
  Ab : ∀ j, K ≤ j → j < T → Before (j + 1) (A j)
  vb : ∀ j, K ≤ j → j < T → Before j (v j)
  v0 : ∀ j n, 0 ≤ v j n
  sum : ∀ n, ∑ j ∈ Finset.Ico K T, v j n ≤ b ^ 2
  law : ∀ j, K ≤ j → j < T → ∀ n, ∀ F : ℝ → ℝ≥0∞, Measurable F →
      ∫⁻ z, F (A j (Function.update n j z)) ∂μ = ∫⁻ r, F (√(v j n) * r) ∂(gaussianReal 0 1)

/-- **Padding.** An independent normal variable completes the sum of the increments to a normal
variable with variance `b ^ 2`, independent of the draws before `K`. -/
theorem Incr.padding {K T : ℕ} {A v : ℕ → (ℕ → S) → ℝ} {b : ℝ} (h : Incr μ K T A v b)
    (F : (ℕ → S) × ℝ → ℝ≥0∞) (hF : Measurable F) (hFb : ∀ r, Before K fun n => F (n, r)) :
    ∫⁻ n, ∫⁻ s, F (n, ∑ j ∈ Finset.Ico K T, A j n + √(b ^ 2 - ∑ j ∈ Finset.Ico K T, v j n) * s)
        ∂(gaussianReal 0 1) ∂(draws μ)
      = ∫⁻ n, ∫⁻ s, F (n, √(b ^ 2) * s) ∂(gaussianReal 0 1) ∂(draws μ) := by
  obtain ⟨hKT, hAm, hvm, hAb, hvb, hv0, hsum, hlaw⟩ := h
  have hsm : ∀ m, m ≤ T → ∀ n, ∑ j ∈ Finset.Ico K m, v j n ≤ b ^ 2 := fun m hm n =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hm)
      fun j _ _ => hv0 j n).trans (hsum n)
  have mA : ∀ m, Measurable fun n => ∑ j ∈ Finset.Ico K m, A j n := fun m =>
    Finset.measurable_sum _ fun j _ => hAm j
  have mv : ∀ m, Measurable fun n => ∑ j ∈ Finset.Ico K m, v j n := fun m =>
    Finset.measurable_sum _ fun j _ => hvm j
  have key : ∀ m, K ≤ m → m ≤ T →
      ∫⁻ n, ∫⁻ s, F (n, ∑ j ∈ Finset.Ico K m, A j n + √(b ^ 2 - ∑ j ∈ Finset.Ico K m, v j n) * s)
        ∂(gaussianReal 0 1) ∂(draws μ)
      = ∫⁻ n, ∫⁻ s, F (n, √(b ^ 2) * s) ∂(gaussianReal 0 1) ∂(draws μ) := by
    intro m hKm
    induction m, hKm using Nat.le_induction with
    | base => intro _; simp
    | succ m hKm ih =>
      intro hm
      rw [← ih (by omega)]
      have mG : Measurable fun n => ∫⁻ s, F (n, ∑ j ∈ Finset.Ico K (m + 1), A j n
          + √(b ^ 2 - ∑ j ∈ Finset.Ico K (m + 1), v j n) * s) ∂(gaussianReal 0 1) := by
        have := mA (m + 1)
        have := mv (m + 1)
        exact Measurable.lintegral_prod_right' (f := fun p : (ℕ → S) × ℝ =>
          F (p.1, ∑ j ∈ Finset.Ico K (m + 1), A j p.1
            + √(b ^ 2 - ∑ j ∈ Finset.Ico K (m + 1), v j p.1) * p.2)) (by fun_prop)
      rw [lintegral_draws_update μ m _ mG]
      refine lintegral_congr fun n => ?_
      have hA' : ∀ z, ∑ j ∈ Finset.Ico K (m + 1), A j (Function.update n m z)
          = ∑ j ∈ Finset.Ico K m, A j n + A m (Function.update n m z) := fun z => by
        rw [Finset.sum_Ico_succ_top hKm]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
        exact (hAb j h1 (by omega)).update (by omega) n z
      have hv' : ∀ z, ∑ j ∈ Finset.Ico K (m + 1), v j (Function.update n m z)
          = ∑ j ∈ Finset.Ico K m, v j n + v m n := fun z => by
        rw [Finset.sum_Ico_succ_top hKm]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
          exact (hvb j h1 (by omega)).update (by omega) n z
        · exact (hvb m hKm (by omega)).update le_rfl n z
      have hF' : ∀ z r, F (Function.update n m z, r) = F (n, r) := fun z r =>
        (hFb r).update hKm n z
      simp_rw [hA', hv', hF']
      set α := ∑ j ∈ Finset.Ico K m, A j n
      set β := ∑ j ∈ Finset.Ico K m, v j n
      have hle : β + v m n ≤ b ^ 2 := by
        have := hsm (m + 1) hm n
        rwa [Finset.sum_Ico_succ_top hKm] at this
      rw [hlaw m hKm (by omega) n (fun x => ∫⁻ s, F (n, α + x + √(b ^ 2 - (β + v m n)) * s)
        ∂(gaussianReal 0 1)) (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ =>
          F (n, α + p.1 + √(b ^ 2 - (β + v m n)) * p.2)) (by fun_prop))]
      have h1 := lintegral_add_gauss (hv0 m n) (sub_nonneg.2 hle) (fun x => F (n, α + x))
        (by fun_prop)
      rw [show v m n + (b ^ 2 - (β + v m n)) = b ^ 2 - β by ring] at h1
      rw [← h1]
      refine lintegral_congr fun r => lintegral_congr fun s => ?_
      rw [add_assoc]
  exact key T hKT le_rfl

/-- The normal moment generating function. -/
lemma lintegral_exp_gauss (c : ℝ) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (c * s - c ^ 2 / 2)) ∂(gaussianReal 0 1) = 1 := by
  have h1 : ∀ s : ℝ, Real.exp (c * s - c ^ 2 / 2) = Real.exp (-(c ^ 2 / 2)) * Real.exp (c * s) :=
    fun s => by rw [← Real.exp_add]; ring_nf
  have h2 := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) c
  have h3 : ∫ s, Real.exp (c * s) ∂(gaussianReal 0 1) = Real.exp (c ^ 2 / 2) := by
    simpa [mgf] using h2
  rw [← ofReal_integral_eq_lintegral_ofReal, ENNReal.ofReal_eq_one]
  · simp_rw [h1]
    rw [integral_const_mul, h3, ← Real.exp_add]; simp
  · simp_rw [h1]
    exact (integrable_exp_mul_gaussianReal c).const_mul _
  · exact ae_of_all _ fun _ => (Real.exp_pos _).le

/-- Completing the exponential. -/
lemma pad_exp {θ α V b : ℝ} (hV : V ≤ b ^ 2) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (θ * (α + √(b ^ 2 - V) * s) - θ ^ 2 * b ^ 2 / 2))
        ∂(gaussianReal 0 1) = ENNReal.ofReal (Real.exp (θ * α - θ ^ 2 * V / 2)) := by
  have h1 : ∀ s : ℝ, ENNReal.ofReal (Real.exp (θ * (α + √(b ^ 2 - V) * s) - θ ^ 2 * b ^ 2 / 2))
      = ENNReal.ofReal (Real.exp (θ * α - θ ^ 2 * V / 2))
        * ENNReal.ofReal (Real.exp (θ * √(b ^ 2 - V) * s - (θ * √(b ^ 2 - V)) ^ 2 / 2)) := fun s => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_pow,
      Real.sq_sqrt (sub_nonneg.2 hV)]
    congr 2; ring
  simp_rw [h1]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_gauss, mul_one]

/-- **The exponential martingale.** -/
theorem Incr.exp_mart {K T : ℕ} {A v : ℕ → (ℕ → S) → ℝ} {b : ℝ} (h : Incr μ K T A v b)
    {θ : (ℕ → S) → ℝ} {ψ : (ℕ → S) → ℝ≥0∞} (hθ : Measurable θ) (hψ : Measurable ψ)
    (hθb : Before K θ) (hψb : Before K ψ) :
    ∫⁻ n, ψ n * ENNReal.ofReal (Real.exp (θ n * ∑ j ∈ Finset.Ico K T, A j n
        - θ n ^ 2 * (∑ j ∈ Finset.Ico K T, v j n) / 2)) ∂(draws μ) = ∫⁻ n, ψ n ∂(draws μ) := by
  have h1 := h.padding μ (fun p => ψ p.1 * ENNReal.ofReal (Real.exp (θ p.1 * p.2
    - θ p.1 ^ 2 * b ^ 2 / 2))) (by fun_prop) (fun r n n' hn => by
      simp only [hθb n n' hn, hψb n n' hn])
  have h2 : ∀ n, ∫⁻ s, ψ n * ENNReal.ofReal (Real.exp (θ n * (√(b ^ 2) * s)
      - θ n ^ 2 * b ^ 2 / 2)) ∂(gaussianReal 0 1) = ψ n := fun n => by
    rw [lintegral_const_mul _ (by fun_prop)]
    have := pad_exp (θ := θ n) (α := 0) (V := 0) (b := b) (sq_nonneg b)
    simp only [zero_add, sub_zero, mul_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one] at this
    rw [this, mul_one]
  have h3 : ∀ n, ∫⁻ s, ψ n * ENNReal.ofReal (Real.exp (θ n * (∑ j ∈ Finset.Ico K T, A j n
        + √(b ^ 2 - ∑ j ∈ Finset.Ico K T, v j n) * s) - θ n ^ 2 * b ^ 2 / 2)) ∂(gaussianReal 0 1)
      = ψ n * ENNReal.ofReal (Real.exp (θ n * ∑ j ∈ Finset.Ico K T, A j n
        - θ n ^ 2 * (∑ j ∈ Finset.Ico K T, v j n) / 2)) := fun n => by
    rw [lintegral_const_mul _ (by fun_prop), pad_exp (h.sum n)]
  dsimp only at h1
  simp_rw [h2, h3] at h1
  exact h1

end Padding

end AdaptiveSpike
