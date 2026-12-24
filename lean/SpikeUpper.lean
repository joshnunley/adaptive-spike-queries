import SpikeRates
import SpikeNeyman

/-! # The largest power of an adaptive algorithm: the upper bound -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Set
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

/-- The signal strength `b_T = λ ^ (2T) / √(2 d R³)`, with `R = 1 - 1 / λ²`. -/
noncomputable def signal (l : ℝ) (d T : ℕ) : ℝ := (l ^ 2) ^ T / √(2 * d * (1 - 1 / l ^ 2) ^ 3)

section Signal

variable {l : ℝ} {d T : ℕ}

lemma signal_pos (hl : 1 < l ^ 2) (hd : 0 < d) : 0 < signal l d T := by
  have h1 : 0 < 1 - 1 / l ^ 2 := by rw [sub_pos, div_lt_one (by linarith)]; exact hl
  have h2 : (0 : ℝ) < d := by exact_mod_cast hd
  have h3 : 0 < l ^ 2 := by linarith
  unfold signal
  positivity

lemma signal_mono (hl : 1 < l ^ 2) {T' : ℕ} (h : T ≤ T') : signal l d T ≤ signal l d T' := by
  unfold signal
  gcongr
  exact hl.le

/-- The conditional variance of the score is at most `b_T²`. -/
lemma signal_bound (hl : 1 < l ^ 2) (hd : 0 < d) :
    l ^ 2 / (2 * (l ^ 2 - 1) * d) * mseq (l ^ 2) T ^ 2 ≤ signal l d T ^ 2 := by
  have h2 : (0 : ℝ) < d := by exact_mod_cast hd
  generalize ha : l ^ 2 = a at *
  have h0 : 0 < a := by linarith
  have h1 : 0 < a - 1 := by linarith
  have h3 : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one h0]; exact hl
  have h4 := mseq_le hl T
  have h5 := mseq_pos h0.le T
  rw [signal, ha, div_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ a / (2 * (a - 1) * d) * (a / (a - 1) * a ^ T) ^ 2 := by gcongr
    _ = _ := by
      rw [show 1 - 1 / a = (a - 1) / a by field_simp]
      field_simp

end Signal

section Average

variable {d : ℕ}

lemma measurable_transcript {q : ℕ → (ℕ → Vec d) → Vec d} (hq : ∀ j, Measurable (q j)) (T : ℕ) :
    Measurable fun M : Flat d => run q M T := by
  have h := measurable_run (α := Unit) (q := fun j _ => q j)
    (fun j => (hq j).comp measurable_snd) T
  exact Measurable.comp (g := fun p : Unit × Flat d => run q p.2 T)
    (f := fun r => ((), r)) h (measurable_const.prodMk measurable_id)

lemma measurable_fresh {q : ℕ → (ℕ → Vec d) → Vec d} (hq : ∀ j, Measurable (q j)) (T : ℕ) :
    Measurable (fresh q T) := by
  have h := (measurable_build (α := Unit) (q := fun j _ => q j)
    (fun j => (hq j).comp measurable_snd) T).snd
  exact (Measurable.comp (g := fun p : Unit × (ℕ → Vec d) => (build q p.2 T).2)
    (f := fun r => ((), r)) h (measurable_const.prodMk measurable_id)).comp
    (measurable_simR (exposure_dir hq).meas' measurable_id T)

lemma Measurable.logLR' {α : Type*} [MeasurableSpace α] {x n : α → ℕ → Vec d} {v : α → Vec d}
    (hx : ∀ j, Measurable fun a => x a j) (hn : ∀ j, Measurable fun a => n a j) (hv : Measurable v)
    (l : ℝ) (T : ℕ) : Measurable fun a => logLR (x a) (n a) l (v a) T := by
  have h3 : ∀ j, Measurable fun a => ⟪x a j, v a⟫ := fun j => Measurable.inner (𝕜 := ℝ) (hx j) hv
  have h4 : ∀ j, Measurable fun a => ⟪n a j, x a j⟫ := fun j =>
    Measurable.inner (𝕜 := ℝ) (hn j) (hx j)
  have h5 : ∀ j, Measurable fun a => ⟪resid (x a) (j + 1) (n a j), v a⟫ := fun j =>
    Measurable.inner (𝕜 := ℝ) (Measurable.resid' (measurable_pi_iff.2 hx) (hn j) (j + 1)) hv
  unfold logLR
  fun_prop

/-- The replies under the null hypothesis, from fresh columns. -/
lemma null_fresh (hd : 0 < d) {q : ℕ → (ℕ → Vec d) → Vec d} (hq : ∀ j, Measurable (q j))
    {T : ℕ} (hT : T ≤ d) (F : (ℕ → Vec d) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F (run q W T) ∂(goeFlat d) = ∫⁻ n, F (fresh q T n) ∂(draws (stdGaussian (Vec d))) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  obtain ⟨v, hv⟩ := exists_norm_eq (Vec d) zero_le_one
  have h := spiked_reduction hd q hq hT 0 hv F hF
  simpa [logLR] using h

/-- The replies under the spiked model with a uniform spike, from fresh columns. -/
lemma spiked_fresh (hd : 0 < d) {q : ℕ → (ℕ → Vec d) → Vec d} (hq : ∀ j, Measurable (q j))
    {T : ℕ} (hT : T ≤ d) (l : ℝ) (F : (ℕ → Vec d) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ v, ∫⁻ W, F (run q (W + l • tens v v) T) ∂(goeFlat d) ∂(sphereLaw (Vec d))
      = ∫⁻ n, F (fresh q T n) * avgLR (axis q) l T n ∂(draws (stdGaussian (Vec d))) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  have mL := Measurable.logLR' (α := (ℕ → Vec d) × Vec d) (x := fun p j => axis q j p.1)
    (n := fun p => p.1) (v := fun p => p.2) (fun j => (measurable_axis hq j).comp measurable_fst)
    (fun j => (measurable_pi_apply j).comp measurable_fst) measurable_snd l T
  have mF := hF.comp (measurable_fresh hq T)
  have h1 : ∀ᵐ v ∂(sphereLaw (Vec d)), ∫⁻ W, F (run q (W + l • tens v v) T) ∂(goeFlat d)
      = ∫⁻ n, ENNReal.ofReal (Real.exp (logLR (fun j => axis q j n) n l v T)) * F (fresh q T n)
          ∂(draws (stdGaussian (Vec d))) := by
    filter_upwards [sphereLaw_norm (E := Vec d)] with v hv
    exact spiked_reduction hd q hq hT l hv F hF
  have m2 : Measurable fun p : (ℕ → Vec d) × Vec d => ENNReal.ofReal (Real.exp
      (logLR (fun j => axis q j p.1) p.1 l p.2 T)) * F (fresh q T p.1) :=
    (Real.measurable_exp.comp mL).ennreal_ofReal.mul (mF.comp measurable_fst)
  have m3 := m2.comp measurable_swap
  refine (lintegral_congr_ae h1).trans ((lintegral_lintegral_swap ?_).trans ?_)
  · exact m3.aemeasurable
  refine lintegral_congr fun n => ?_
  have m4 := measurable_logLR (fun j => axis q j n) n l T
  rw [lintegral_mul_const _ (by fun_prop), mul_comm, avgLR]

end Average

/-- The bound on the error of the comparison with a single observation. -/
noncomputable def rate (a₀ l₁ : ℝ) (d : ℕ) (b M : ℝ) : ℝ :=
  4000 * (cst a₀ l₁ ^ 12 / scale d) + 2 * Real.exp (-M ^ 2 / 2)
    + 11 / scale d * Real.exp (M ^ 4 * b ^ 2 / 2)

/-- The conditions on the dimension, the strength and the horizon. -/
structure Window (a₀ l₁ l : ℝ) (d T : ℕ) : Prop where
  a1 : 1 < a₀
  l0 : 0 < l
  la : a₀ ≤ l ^ 2
  ll : l ≤ l₁
  big : 2000 * cst a₀ l₁ ^ 12 ≤ scale d
  Ty : (T : ℝ) ≤ scale d
  T1 : scale d ^ 80 < (l ^ 2) ^ T
  T2 : (l ^ 2) ^ T ≤ scale d ^ 202

/-- The normal observation of an adaptive algorithm. -/
noncomputable def obsOf {d : ℕ} (q : ℕ → (ℕ → Vec d) → Vec d) (l : ℝ) (K T : ℕ) (b : ℝ) :
    (ℕ → Vec d) × ℝ → ℝ :=
  obs (axis q) (fun j n => frame (fun j => axis q j n) n j) (cutFrame (axis q)) (fun j => 2 * j + 1) l
    (fun n => lead (fun j => axis q j n) (frame (fun j => axis q j n) n) l K) K T b

section Window

variable {a₀ l₁ l : ℝ} {d T : ℕ}

lemma Window.l1 (h : Window a₀ l₁ l d T) : 1 < l ^ 2 := lt_of_lt_of_le h.a1 h.la

lemma Window.y1 (h : Window a₀ l₁ l d T) : 100 ≤ scale d := by
  obtain ⟨c1, -⟩ := cst_facts h.a1 h.l0 h.la h.ll
  have := le_self_pow₀ (by linarith : 1 ≤ cst a₀ l₁) (by norm_num : 12 ≠ 0)
  linarith [h.big]

lemma Window.dT (h : Window a₀ l₁ l d T) : 2 * T ≤ d := by
  have h1 := h.y1
  have h2 : scale d ^ 2 ≤ scale d ^ 400 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [scale_pow] at h2
  have h3 : (2 * T : ℝ) ≤ d := by nlinarith [h.Ty]
  exact_mod_cast h3

lemma Window.d0 (h : Window a₀ l₁ l d T) : 0 < d := by
  have h1 := h.y1
  have h2 : 0 < scale d ^ 400 := by positivity
  rw [scale_pow] at h2
  exact_mod_cast h2

/-- **Comparison of an adaptive algorithm with a single observation.** Under the null hypothesis the
observation `obsOf` is exactly normal, and the average likelihood ratio of the algorithm is at least
that of a single observation, up to an error that vanishes with the dimension. -/
theorem compare_any (h : Window a₀ l₁ l d T) :
    ∃ K, 0 < K ∧ (l ^ 2) ^ K ≤ scale d ^ 80 ∧ ∀ q : ℕ → (ℕ → Vec d) → Vec d,
      (∀ j, Measurable (q j)) →
      Measurable (obsOf q l K T (signal l d T)) ∧
      (∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ p, F (obsOf q l K T (signal l d T) p)
        ∂((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1)) = ∫⁻ r, F r ∂(gaussianReal 0 1)) ∧
      ∀ M : ℝ, 0 ≤ M → ∀ φ : (ℕ → Vec d) → ℝ≥0∞, Measurable φ → (∀ n, φ n ≤ 1) →
        ∫⁻ p, φ p.1 * mixLR (signal l d T) (obsOf q l K T (signal l d T) p)
            ∂((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1))
          ≤ ∫⁻ n, φ n * avgLR (axis q) l T n ∂(draws (stdGaussian (Vec d)))
            + ENNReal.ofReal (rate a₀ l₁ d (signal l d T) M) := by
  obtain ⟨K, hK0, hKT, -, hKy, hr, hP⟩ := params_exist h.a1 rfl h.big h.l0 h.la h.ll h.Ty h.T1.le h.T2
  have hb := signal_pos (T := T) h.l1 h.d0
  have hbb := signal_bound (T := T) h.l1 h.d0
  have hr1 : 1 ≤ 4 * K * √(pseq (l ^ 2) K) + 2 := by
    have : 0 ≤ 4 * K * √(pseq (l ^ 2) K) := by positivity
    linarith
  refine ⟨K, hK0, hKy, fun q hq => ?_⟩
  have hTd : T ≤ d := by have := h.dT; omega
  have hxo : ∀ n, Ortho (fun j => axis q j n) T := fun n => (axis_ortho q n).mono hTd
  have hflow := flow_any h.dT (measurable_axis hq) (axis_before q) hxo
  have haim := aim_any h.dT (measurable_axis hq) (axis_before q) hxo hKT hK0 h.l1.le
  have hinc := hflow.incr haim h.l1 hbb
  have mo : Measurable (obsOf q l K T (signal l d T)) := measurable_padded hinc
  have mL := measurable_mixLR (signal l d T)
  refine ⟨mo, fun F hF => ?_, fun M hM φ hφ hφ1 => ?_⟩
  · rw [lintegral_prod _ (by fun_prop)]
    exact padded_law hinc hb F hF
  · obtain ⟨hp, he⟩ := hP _ _ M hr1 hr hb hM
    rw [lintegral_prod _ (by fun_prop)]
    refine (hflow.single_lower haim hp (coupled_scale hflow (by linarith [h.y1]) h.Ty) hinc
      (avg_mass h.d0 q hq hTd l) hφ hφ1).trans ?_
    gcongr
    exact he

/-- The comparison in the other direction. -/
theorem flip_compare {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : X → ℝ≥0∞}
    {B : Y → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B) (hA1 : ∫⁻ x, A x ∂μ = 1)
    (hB1 : ∫⁻ y, B y ∂ν = 1) {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ y, g y ≤ 1) {ε : ℝ≥0∞}
    (h : ∫⁻ x, (1 - f x) * A x ∂μ ≤ ∫⁻ y, (1 - g y) * B y ∂ν + ε) :
    ∫⁻ y, g y * B y ∂ν ≤ ∫⁻ x, f x * A x ∂μ + ε := by
  have h1 : ∫⁻ x, (1 - f x) * A x ∂μ + ∫⁻ x, f x * A x ∂μ = 1 := by
    rw [← lintegral_add_left (by fun_prop)]
    refine (lintegral_congr fun x => ?_).trans hA1
    rw [← add_mul, tsub_add_cancel_of_le (hf1 x), one_mul]
  have h2 : ∫⁻ y, (1 - g y) * B y ∂ν + ∫⁻ y, g y * B y ∂ν = 1 := by
    rw [← lintegral_add_left (by fun_prop)]
    refine (lintegral_congr fun y => ?_).trans hB1
    rw [← add_mul, tsub_add_cancel_of_le (hg1 y), one_mul]
  have h3 : ∫⁻ y, (1 - g y) * B y ∂ν ≠ ∞ := fun h0 => by
    rw [h0, top_add] at h2; exact ENNReal.top_ne_one h2
  refine (ENNReal.add_le_add_iff_left h3).1 ?_
  calc _ = ∫⁻ x, (1 - f x) * A x ∂μ + ∫⁻ x, f x * A x ∂μ := by rw [h2, h1]
    _ ≤ (∫⁻ y, (1 - g y) * B y ∂ν + ε) + ∫⁻ x, f x * A x ∂μ := by gcongr
    _ = _ := by ring

lemma mixLR_one (b : ℝ) : ∫⁻ z, mixLR b z ∂(gaussianReal 0 1) = 1 := by
  have := mixLR_spec b (fun _ => 1) measurable_const
  simpa using this

lemma measurable_avgLR {q : ℕ → (ℕ → Vec d) → Vec d} (hq : ∀ j, Measurable (q j)) (l : ℝ) (T : ℕ) :
    Measurable (avgLR (axis q) l T) := by
  have mL := Measurable.logLR' (α := (ℕ → Vec d) × Vec d) (x := fun p j => axis q j p.1)
    (n := fun p => p.1) (v := fun p => p.2) (fun j => (measurable_axis hq j).comp measurable_fst)
    (fun j => (measurable_pi_apply j).comp measurable_fst) measurable_snd l T
  exact Measurable.lintegral_prod_right' (f := fun p : (ℕ → Vec d) × Vec d => ENNReal.ofReal (Real.exp
      (logLR (fun j => axis q j p.1) p.1 l p.2 T))) (Real.measurable_exp.comp mL).ennreal_ofReal

/-- **Comparison of an adaptive algorithm with a single observation**, in both directions. -/
theorem compare_both (h : Window a₀ l₁ l d T) :
    ∃ K, 0 < K ∧ (l ^ 2) ^ K ≤ scale d ^ 80 ∧ ∀ q : ℕ → (ℕ → Vec d) → Vec d,
      (∀ j, Measurable (q j)) →
      Measurable (obsOf q l K T (signal l d T)) ∧
      (∀ F : ℝ → ℝ≥0∞, Measurable F → ∫⁻ p, F (obsOf q l K T (signal l d T) p)
        ∂((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1)) = ∫⁻ r, F r ∂(gaussianReal 0 1)) ∧
      ∀ M : ℝ, 0 ≤ M → ∀ φ : (ℕ → Vec d) → ℝ≥0∞, Measurable φ → (∀ n, φ n ≤ 1) →
        ∫⁻ p, φ p.1 * mixLR (signal l d T) (obsOf q l K T (signal l d T) p)
            ∂((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1))
          ≤ ∫⁻ n, φ n * avgLR (axis q) l T n ∂(draws (stdGaussian (Vec d)))
            + ENNReal.ofReal (rate a₀ l₁ d (signal l d T) M) ∧
        ∫⁻ n, φ n * avgLR (axis q) l T n ∂(draws (stdGaussian (Vec d)))
          ≤ ∫⁻ p, φ p.1 * mixLR (signal l d T) (obsOf q l K T (signal l d T) p)
            ∂((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1))
            + ENNReal.ofReal (rate a₀ l₁ d (signal l d T) M) := by
  obtain ⟨K, hK0, hKy, hK⟩ := compare_any h
  refine ⟨K, hK0, hKy, fun q hq => ?_⟩
  obtain ⟨mo, hlaw, hcmp⟩ := hK q hq
  have mL := measurable_mixLR (signal l d T)
  have hTd : T ≤ d := by have := h.dT; omega
  refine ⟨mo, hlaw, fun M hM φ hφ hφ1 => ⟨hcmp M hM φ hφ hφ1, ?_⟩⟩
  refine flip_compare (f := fun p : (ℕ → Vec d) × ℝ => φ p.1) (by fun_prop)
    (measurable_avgLR hq l T) ?_ (avg_mass h.d0 q hq hTd l) (by fun_prop) hφ (fun p => hφ1 _) hφ1
    (hcmp M hM (fun n => 1 - φ n) (by fun_prop) fun n => tsub_le_self)
  rw [hlaw _ mL, mixLR_one]

/-- **Upper bound on the power** of an adaptive randomized algorithm in the testing window. -/
theorem power_window (h : Window a₀ l₁ l d T) {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] {q : ℕ → Ω → (ℕ → Vec d) → Vec d}
    (hq : ∀ j ω, Measurable (q j ω)) {φ : Ω → (ℕ → Vec d) → ℝ≥0∞}
    (hφ : ∀ ω, Measurable (φ ω)) (hφ1 : ∀ ω r, φ ω r ≤ 1) (c : ℝ)
    (hlev : ∫⁻ ω, ∫⁻ W, φ ω (run (fun j => q j ω) W T) ∂(goeFlat d) ∂ρ ≤ tailProb c) (M : ℝ)
    (hM : 0 ≤ M) :
    ∫⁻ ω, ∫⁻ v, ∫⁻ W, φ ω (run (fun j => q j ω) (W + l • tens v v) T) ∂(goeFlat d)
        ∂(sphereLaw (Vec d)) ∂ρ
      ≤ limitPower (signal l d T) c + ENNReal.ofReal (rate a₀ l₁ d (signal l d T) M) := by
  obtain ⟨K, -, -, hK⟩ := compare_both h
  have hTd : T ≤ d := by have := h.dT; omega
  have hb := signal_pos (T := T) h.l1 h.d0
  set b := signal l d T
  set ε := ENNReal.ofReal (rate a₀ l₁ d b M)
  have h1 : ∀ ω, ∫⁻ v, ∫⁻ W, φ ω (run (fun j => q j ω) (W + l • tens v v) T) ∂(goeFlat d)
        ∂(sphereLaw (Vec d)) + mixLR b c * tailProb c
      ≤ (limitPower b c + ε)
        + mixLR b c * ∫⁻ W, φ ω (run (fun j => q j ω) W T) ∂(goeFlat d) := by
    intro ω
    obtain ⟨mo, hlaw, hcmp⟩ := hK (fun j => q j ω) fun j => hq j ω
    have mf := (hφ ω).comp (measurable_fresh (fun j => hq j ω) T)
    have h2 := (hcmp M hM _ mf fun n => hφ1 ω _).2
    have h3 := neyman mo hlaw hb.le c (φ := fun p => φ ω (fresh (fun j => q j ω) T p.1))
      (mf.comp measurable_fst) fun p => hφ1 ω _
    rw [spiked_fresh h.d0 (fun j => hq j ω) hTd l _ (hφ ω), null_fresh h.d0 (fun j => hq j ω) hTd _
      (hφ ω)]
    have h4 : ∫⁻ p, φ ω (fresh (fun j => q j ω) T p.1)
          ∂((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1))
        = ∫⁻ n, φ ω (fresh (fun j => q j ω) T n) ∂(draws (stdGaussian (Vec d))) := by
      refine (lintegral_prod _ ?_).trans ?_
      · exact (mf.comp measurable_fst).aemeasurable
      · simp
    rw [h4] at h3
    calc _ ≤ (∫⁻ p, φ ω (fresh (fun j => q j ω) T p.1) * mixLR b (obsOf (fun j => q j ω) l K T b p)
            ∂((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1)) + ε)
            + mixLR b c * tailProb c := by gcongr; exact h2
      _ = (∫⁻ p, φ ω (fresh (fun j => q j ω) T p.1) * mixLR b (obsOf (fun j => q j ω) l K T b p)
            ∂((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1)) + mixLR b c * tailProb c)
            + ε := by ring
      _ ≤ (limitPower b c + mixLR b c * ∫⁻ n, φ ω (fresh (fun j => q j ω) T n)
            ∂(draws (stdGaussian (Vec d)))) + ε := by gcongr
      _ = _ := by ring
  have h5 := lintegral_mono (μ := ρ) h1
  have hk : mixLR b c ≠ ∞ := (mixLR_lt_top b c).ne
  have ht : mixLR b c * tailProb c ≠ ∞ :=
    ENNReal.mul_ne_top hk (measure_ne_top _ _)
  rw [lintegral_add_right _ measurable_const, lintegral_add_left measurable_const,
    lintegral_const, lintegral_const, measure_univ, mul_one, mul_one] at h5
  refine (ENNReal.add_le_add_iff_right ht).1 (h5.trans ?_)
  rw [lintegral_const_mul' _ _ hk]
  gcongr

end Window

end AdaptiveSpike
