import SpikeTheoremOne

/-! # Tilts of transcripts at two dates -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

/-- The likelihood ratio of a normal variable with mean `θ`. -/
noncomputable def tiltLR (θ z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ * z - θ ^ 2 / 2))

@[fun_prop]
lemma measurable_tilt : Measurable fun p : ℝ × ℝ => tiltLR p.1 p.2 := by unfold tiltLR; fun_prop

lemma mixLR_tilt (b z : ℝ) : mixLR b z = ∫⁻ t, tiltLR (b * t ^ 2) z ∂(gaussianReal 0 1) := rfl

lemma lintegral_tilt (θ : ℝ) : ∫⁻ z, tiltLR θ z ∂(gaussianReal 0 1) = 1 := lintegral_exp_gauss θ

lemma tilt_tail (θ z : ℝ) :
    ∫⁻ x, {x : ℝ | z ≤ x}.indicator 1 x * tiltLR θ x ∂(gaussianReal 0 1) = tailProb (z - θ) := by
  have mi : Measurable ({x : ℝ | z ≤ x}.indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_ge z)
  have h := gauss_shift θ _ mi
  simp_rw [mul_comm]
  refine Eq.trans h ?_
  have h4 : ∀ x, {x : ℝ | z ≤ x}.indicator (1 : ℝ → ℝ≥0∞) (x + θ)
      = {x : ℝ | z - θ ≤ x}.indicator 1 x := fun x => by
    simp only [Set.indicator, Set.mem_ofPred_eq, sub_le_iff_le_add, Pi.one_apply]
  simp_rw [h4]
  rw [lintegral_indicator_one (measurableSet_ge _)]; rfl

/-- A tilt moves the expectation of an event by at most a factor, up to a normal tail. -/
lemma tilt_cap {X : Type*} [MeasurableSpace X] {ν : Measure X} {o : X → ℝ}
    (hl : ∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ x, F (o x) ∂ν = ∫⁻ z, F z ∂(gaussianReal 0 1))
    {θ z : ℝ} (hθ : 0 ≤ θ) {φ : X → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ≤ 1) :
    ∫⁻ x, φ x * tiltLR θ (o x) ∂ν
      ≤ ENNReal.ofReal (Real.exp (z ^ 2 / 2)) * ∫⁻ x, φ x ∂ν + tailProb (z - θ) := by
  have mi : Measurable ({x : ℝ | z ≤ x}.indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_ge z)
  have h1 : ∀ x, φ x * tiltLR θ (o x) ≤ ENNReal.ofReal (Real.exp (z ^ 2 / 2)) * φ x
      + {x : ℝ | z ≤ x}.indicator 1 (o x) * tiltLR θ (o x) := by
    intro x
    by_cases hx : z ≤ o x
    · rw [Set.indicator_of_mem (s := {x : ℝ | z ≤ x}) hx, Pi.one_apply]
      exact le_add_left (mul_le_mul_left (hφ1 x) _)
    · rw [Set.indicator_of_notMem (s := {x : ℝ | z ≤ x}) hx, zero_mul, add_zero, mul_comm]
      unfold tiltLR
      gcongr
      have hx := (not_le.1 hx).le
      nlinarith [sq_nonneg (z - θ), mul_le_mul_of_nonneg_left hx hθ]
  refine (lintegral_mono h1).trans ?_
  have m1 : Measurable fun x => ENNReal.ofReal (Real.exp (z ^ 2 / 2)) * φ x := by fun_prop
  have m2 : Measurable fun x => {x : ℝ | z ≤ x}.indicator (1 : ℝ → ℝ≥0∞) x * tiltLR θ x := by
    unfold tiltLR; fun_prop
  rw [lintegral_add_left m1, lintegral_const_mul _ hφ, hl _ m2, tilt_tail]

section Early

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
  {K T : ℕ} {A v : ℕ → (ℕ → S) → ℝ} {b : ℝ}

lemma Incr.tail (h : Incr μ K T A v b) {T₀ : ℕ} (h0 : K ≤ T₀) (h1 : T₀ ≤ T) : Incr μ T₀ T A v b :=
  { h with
    KT := h1
    Ab := fun j hj hj' => h.Ab j (h0.trans hj) hj'
    vb := fun j hj hj' => h.vb j (h0.trans hj) hj'
    sum := fun n => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left h0)
      fun j _ _ => h.v0 j n).trans (h.sum n)
    law := fun j hj hj' => h.law j (h0.trans hj) hj' }

lemma tilt_padded (h : Incr μ K T A v b) (hb : 0 < b) (θ : ℝ) (n : ℕ → S) :
    ∫⁻ s, tiltLR θ (padded A v K T b (n, s)) ∂(gaussianReal 0 1)
      = ENNReal.ofReal (Real.exp (θ / b * total A K T n - (θ / b) ^ 2 * total v K T n / 2)) := by
  refine Eq.trans ?_ (pad_exp (θ := θ / b) (α := total A K T n) (h.sum n))
  refine lintegral_congr fun s => ?_
  rw [tiltLR, padded]
  congr 2
  simp only [total]
  field_simp

/-- **Tilts of early events.** The final observation tilts an event of the first `T₀` draws only by the
part of the signal that is available at date `T₀`. -/
theorem Incr.early (h : Incr μ K T A v b) (hb : 0 < b) {T₀ : ℕ} {b₀ : ℝ} (h₀ : Incr μ K T₀ A v b₀)
    (hb₀ : 0 < b₀) (hT : T₀ ≤ T) {ψ : (ℕ → S) → ℝ≥0∞} (hψ : Measurable ψ) (hψ1 : ∀ n, ψ n ≤ 1)
    (hψb : Before T₀ ψ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ p, ψ p.1 * tiltLR θ (padded A v K T b p) ∂((draws μ).prod (gaussianReal 0 1))
      ≤ ∫⁻ n, ψ n ∂(draws μ) + ENNReal.ofReal (θ * (b₀ / b)) := by
  have hKT := h₀.KT
  have mt := measurable_tilt
  have key : ∀ {T : ℕ} {b : ℝ} (h : Incr μ K T A v b) (hb : 0 < b) (θ : ℝ),
      ∫⁻ p, ψ p.1 * tiltLR θ (padded A v K T b p) ∂((draws μ).prod (gaussianReal 0 1))
        = ∫⁻ n, ψ n * ENNReal.ofReal (Real.exp (θ / b * total A K T n
          - (θ / b) ^ 2 * total v K T n / 2)) ∂(draws μ) := by
    intro T b h hb θ
    have mp := measurable_padded h
    have mt' : Measurable fun p : (ℕ → S) × ℝ => tiltLR θ (padded A v K T b p) :=
      mt.comp (measurable_const.prodMk mp)
    rw [lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun n => ?_
    rw [← tilt_padded h hb, lintegral_const_mul (ψ n) (f := fun s => tiltLR θ (padded A v K T b (n, s)))
      (mt'.comp measurable_prodMk_left)]
  have hbefore : Before T₀ fun n => ψ n * ENNReal.ofReal (Real.exp (θ / b * total A K T₀ n
      - (θ / b) ^ 2 * total v K T₀ n / 2)) := by
    have h1 : Before T₀ (total A K T₀) := before_sum _ fun j hj => by
      have hj := Finset.mem_Ico.1 hj
      exact (h₀.Ab j hj.1 hj.2).mono (by omega)
    have h2 : Before T₀ (total v K T₀) := before_sum _ fun j hj => by
      have hj := Finset.mem_Ico.1 hj
      exact (h₀.vb j hj.1 hj.2).mono (by omega)
    intro n n' hn
    simp only [hψb n n' hn, h1 n n' hn, h2 n n' hn]
  have mA : Measurable (total A K T₀) := measurable_total h.Am K T₀
  have mv : Measurable (total v K T₀) := measurable_total h.vm K T₀
  have h3 := (h.tail hKT hT).exp_mart μ (θ := fun _ => θ / b) measurable_const
    (ψ := fun n => ψ n * ENNReal.ofReal (Real.exp (θ / b * total A K T₀ n
      - (θ / b) ^ 2 * total v K T₀ n / 2))) (by fun_prop) (before_const _ _) hbefore
  have h4 : ∀ (f : ℕ → (ℕ → S) → ℝ) n, total f K T n = total f K T₀ n + ∑ j ∈ Finset.Ico T₀ T, f j n :=
    fun f n => (Finset.sum_Ico_consecutive _ hKT hT).symm
  have h5 : ∫⁻ p, ψ p.1 * tiltLR θ (padded A v K T b p) ∂((draws μ).prod (gaussianReal 0 1))
      = ∫⁻ p, ψ p.1 * tiltLR (θ * (b₀ / b)) (padded A v K T₀ b₀ p) ∂((draws μ).prod (gaussianReal 0 1)) := by
    rw [key h hb, key h₀ hb₀, show θ * (b₀ / b) / b₀ = θ / b by field_simp, ← h3]
    refine lintegral_congr fun n => ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, h4, h4]
    congr 3; ring
  rw [h5]
  have h6 := shift_le (ν := (draws μ).prod (gaussianReal 0 1)) (o := padded A v K T₀ b₀)
    (measurable_padded h₀) (fun F hF => by
      exact (lintegral_prod _ (hF.comp (measurable_padded h₀)).aemeasurable).trans
        (padded_law h₀ hb₀ F hF)) (θ := θ * (b₀ / b)) (by positivity) (φ := fun p => ψ p.1) fun p => hψ1 _
  refine h6.trans ?_
  gcongr
  rw [lintegral_prod _ (by fun_prop)]
  simp

end Early

section Cut

variable {d : ℕ}

lemma build_agree (q : ℕ → (ℕ → Vec d) → Vec d) (r : ℕ → Vec d) {i j k : ℕ} (h : i < j) (hk : j ≤ k) :
    (build q r k).2 i = (build q r j).2 i := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have h1 : i ≠ k := by omega
    rw [build]
    simp only [Function.update_of_ne h1, ih]

lemma build_zero (q : ℕ → (ℕ → Vec d) → Vec d) (r : ℕ → Vec d) {i j : ℕ} (h : j ≤ i) :
    (build q r j).2 i = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 : i ≠ j := by omega
    rw [build]
    simp only [Function.update_of_ne h1, ih (by omega)]

/-- The replies before an earlier date. -/
lemma fresh_cut (q : ℕ → (ℕ → Vec d) → Vec d) (n : ℕ → Vec d) {T₀ T : ℕ} (h : T₀ ≤ T) :
    (fun i => if i < T₀ then fresh q T n i else 0) = fresh q T₀ n := by
  funext i
  split_ifs with hi
  · rw [fresh, build_agree q _ hi h, fresh]
    have h1 := build_before q T₀ (simR (dir q) n T) (simR (dir q) n T₀) fun j hj =>
      simR_agree (dir q) n (hj.trans_le h) hj
    exact congrFun (congrArg Prod.snd h1) i
  · rw [fresh, build_zero q _ (not_lt.1 hi)]

lemma fresh_before (q : ℕ → (ℕ → Vec d) → Vec d) (T : ℕ) : Before T (fresh q T) := fun n n' hn => by
  have h : simR (dir q) n T = simR (dir q) n' T := simR_before (dir q) T n n' hn
  rw [fresh, fresh, h]

end Cut

/-- **Two dates.** In the window at date `T`, the observation of `compare_both` tilts events of the
replies up to an earlier date `T₀` only by the signal at date `T₀`. -/
theorem compare_dates {a₀ l₁ l : ℝ} {d T T₀ : ℕ} (h : Window a₀ l₁ l d T) (h₀ : Window a₀ l₁ l d T₀)
    (hT : T₀ ≤ T) :
    ∃ K, ∀ q : ℕ → (ℕ → Vec d) → Vec d, (∀ j, Measurable (q j)) →
      Measurable (obsOf q l K T (signal l d T)) ∧
      (∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ p, F (obsOf q l K T (signal l d T) p)
        ∂((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1)) = ∫⁻ r, F r ∂(gaussianReal 0 1)) ∧
      (∀ M : ℝ, 0 ≤ M → ∀ φ : (ℕ → Vec d) → ℝ≥0∞, Measurable φ → (∀ n, φ n ≤ 1) →
        ∫⁻ n, φ n * avgLR (axis q) l T n ∂(draws (stdGaussian (Vec d)))
          ≤ ∫⁻ p, φ p.1 * mixLR (signal l d T) (obsOf q l K T (signal l d T) p)
            ∂((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1))
            + ENNReal.ofReal (rate a₀ l₁ d (signal l d T) M)) ∧
      ∀ ψ : (ℕ → Vec d) → ℝ≥0∞, Measurable ψ → (∀ n, ψ n ≤ 1) → Before T₀ ψ → ∀ θ : ℝ, 0 ≤ θ →
        ∫⁻ p, ψ p.1 * tiltLR θ (obsOf q l K T (signal l d T) p)
            ∂((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1))
          ≤ ∫⁻ n, ψ n ∂(draws (stdGaussian (Vec d)))
            + ENNReal.ofReal (θ * (signal l d T₀ / signal l d T)) := by
  obtain ⟨K, hK0, hKy, hK⟩ := compare_both h
  refine ⟨K, fun q hq => ?_⟩
  obtain ⟨mo, hlaw, hcmp⟩ := hK q hq
  refine ⟨mo, hlaw, fun M hM φ hφ hφ1 => (hcmp M hM φ hφ hφ1).2, fun ψ hψ hψ1 hψb θ hθ => ?_⟩
  have key : ∀ {T : ℕ}, Window a₀ l₁ l d T → Incr (stdGaussian (Vec d)) K T
      (incA (axis q) (fun j n => frame (fun j => axis q j n) n j) (cutFrame (axis q)) (fun j => 2 * j + 1) l
        (fun n => lead (fun j => axis q j n) (frame (fun j => axis q j n) n) l K))
      (incV (axis q) (fun j n => frame (fun j => axis q j n) n j) l
        (fun n => lead (fun j => axis q j n) (frame (fun j => axis q j n) n) l K)) (signal l d T) := by
    intro T h
    have hTd : T ≤ d := by have := h.dT; omega
    have hKT : K ≤ T := ((pow_lt_pow_iff_right₀ h.l1).1 (hKy.trans_lt h.T1)).le
    have hxo : ∀ n, Ortho (fun j => axis q j n) T := fun n => (axis_ortho q n).mono hTd
    exact (flow_any h.dT (measurable_axis hq) (axis_before q) hxo).incr
      (aim_any h.dT (measurable_axis hq) (axis_before q) hxo hKT hK0 h.l1.le) h.l1
      (signal_bound (T := T) h.l1 h.d0)
  exact (key h).early (signal_pos h.l1 h.d0) (key h₀) (signal_pos h₀.l1 h₀.d0) hT hψ hψ1 hψb hθ

end AdaptiveSpike
