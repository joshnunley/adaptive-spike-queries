import SpikeRegime

/-! # Theorem 1: the optimal power of a test based on adaptive matrix products -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

/-- An adaptive randomized algorithm: it draws a coin `ω` of law `ρ`, and its query at date `j` is a
measurable function of the coin and of the replies before date `j`. -/
structure Algorithm (d : ℕ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  ρ : Measure Ω
  [prob : IsProbabilityMeasure ρ]
  query : ℕ → Ω → (ℕ → Vec d) → Vec d
  meas : ∀ j, Measurable fun p : Ω × (ℕ → Vec d) => query j p.1 p.2

attribute [instance] Algorithm.space Algorithm.prob

variable {d : ℕ}

/-- The replies of the algorithm to its first `T` queries, on the matrix `M`. -/
noncomputable def Algorithm.replies (A : Algorithm d) (T : ℕ) (M : Flat d) (ω : A.Ω) : ℕ → Vec d :=
  run (fun j => A.query j ω) M T

/-- A randomized test: the probability of rejection after a transcript. -/
structure Decision (A : Algorithm d) where
  reject : A.Ω → (ℕ → Vec d) → ℝ≥0∞
  meas : Measurable fun p : A.Ω × (ℕ → Vec d) => reject p.1 p.2
  le_one : ∀ ω r, reject ω r ≤ 1

/-- The probability that the test rejects the null hypothesis when it is true: the matrix is a draw `W`
of the Gaussian orthogonal ensemble. -/
noncomputable def Decision.level {A : Algorithm d} (φ : Decision A) (T : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ W, φ.reject ω (A.replies T W ω) ∂(goeFlat d) ∂A.ρ

/-- The probability that the test rejects when the matrix is `W + l • v vᵀ`. -/
noncomputable def Decision.power {A : Algorithm d} (φ : Decision A) (T : ℕ) (l : ℝ) (v : Vec d) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ W, φ.reject ω (A.replies T (W + l • tens v v) ω) ∂(goeFlat d) ∂A.ρ

lemma Algorithm.measurable_replies (A : Algorithm d) (T : ℕ) :
    Measurable fun p : A.Ω × Flat d => A.replies T p.2 p.1 :=
  measurable_run (α := A.Ω) (q := A.query) A.meas T

lemma Decision.measurable_power {A : Algorithm d} (φ : Decision A) (T : ℕ) (l : ℝ) :
    Measurable fun p : (Vec d × A.Ω) × Flat d =>
      φ.reject p.1.2 (A.replies T (p.2 + l • tens p.1.1 p.1.1) p.1.2) := by
  have mt : Measurable fun p : (Vec d × A.Ω) × Flat d => tens p.1.1 p.1.1 :=
    Measurable.tens' (by fun_prop) (by fun_prop)
  have h1 : Measurable fun p : (Vec d × A.Ω) × Flat d =>
      A.replies T (p.2 + l • tens p.1.1 p.1.1) p.1.2 :=
    Measurable.comp (g := fun p : A.Ω × Flat d => A.replies T p.2 p.1)
      (f := fun p : (Vec d × A.Ω) × Flat d => (p.1.2, p.2 + l • tens p.1.1 p.1.1))
      (A.measurable_replies T) (by fun_prop)
  exact Measurable.comp (g := fun p : A.Ω × (ℕ → Vec d) => φ.reject p.1 p.2)
    (f := fun p : (Vec d × A.Ω) × Flat d => (p.1.2, A.replies T (p.2 + l • tens p.1.1 p.1.1) p.1.2))
    φ.meas ((measurable_snd.comp measurable_fst).prodMk h1)

/-- The power averaged over a uniform spike. -/
lemma Decision.average {A : Algorithm d} (φ : Decision A) (T : ℕ) (l : ℝ) :
    ∫⁻ v, φ.power T l v ∂(sphereLaw (Vec d)) = ∫⁻ ω, ∫⁻ v, ∫⁻ W,
      φ.reject ω (A.replies T (W + l • tens v v) ω) ∂(goeFlat d) ∂(sphereLaw (Vec d)) ∂A.ρ := by
  have h := Measurable.lintegral_prod_right' (ν := goeFlat d) (φ.measurable_power T l)
  exact lintegral_lintegral_swap h.aemeasurable

/-- The test that ignores the replies from date `T` on. -/
noncomputable def Decision.restrict {A : Algorithm d} (φ : Decision A) (T : ℕ) : Decision A where
  reject ω r := φ.reject ω fun i => if i < T then r i else 0
  meas := by
    have h1 : Measurable fun p : A.Ω × (ℕ → Vec d) => fun i => if i < T then p.2 i else 0 := by
      refine measurable_pi_iff.2 fun i => ?_
      split_ifs
      · fun_prop
      · exact measurable_const
    exact Measurable.comp (g := fun p : A.Ω × (ℕ → Vec d) => φ.reject p.1 p.2)
      (f := fun p : A.Ω × (ℕ → Vec d) => (p.1, fun i => if i < T then p.2 i else 0)) φ.meas (measurable_fst.prodMk h1)
  le_one ω r := φ.le_one ω _

lemma Decision.restrict_replies {A : Algorithm d} (φ : Decision A) {T T' : ℕ} (h : T ≤ T') (M : Flat d)
    (ω : A.Ω) : (φ.restrict T).reject ω (A.replies T' M ω) = φ.reject ω (A.replies T M ω) := by
  simp only [Decision.restrict, Algorithm.replies]
  rw [run_truncate _ M h]

lemma Decision.restrict_level {A : Algorithm d} (φ : Decision A) {T T' : ℕ} (h : T ≤ T') :
    (φ.restrict T).level T' = φ.level T := by
  simp only [Decision.level, φ.restrict_replies h]

lemma Decision.restrict_power {A : Algorithm d} (φ : Decision A) {T T' : ℕ} (h : T ≤ T') (l : ℝ)
    (v : Vec d) : (φ.restrict T).power T' l v = φ.power T l v := by
  simp only [Decision.power, φ.restrict_replies h]

lemma Decision.power_le_one {A : Algorithm d} (φ : Decision A) (T : ℕ) (l : ℝ) (v : Vec d) :
    φ.power T l v ≤ 1 := by
  refine (lintegral_mono fun ω => lintegral_mono fun W => φ.le_one ω _).trans ?_
  simp

/-- **Theorem 1, upper bound.** Uniformly over strengths in a compact range above the threshold and over
all horizons, no adaptive test of level `P(N ≥ c)` has average power above `P(N + b_T G² ≥ c) + ε`. -/
theorem testing_upper {a₀ : ℝ} (ha₀ : 1 < a₀) (l₁ c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ l, 0 < l → a₀ ≤ l ^ 2 → l ≤ l₁ → ∀ T, ∀ (A : Algorithm d) (φ : Decision A),
      φ.level T ≤ tailProb c → ∫⁻ v, φ.power T l v ∂(sphereLaw (Vec d))
        ≤ limitPower (signal l d T) c + ENNReal.ofReal ε := by
  obtain ⟨B, hB0, hB⟩ := limitPower_one c hε
  obtain ⟨M, hM0, D₁, hD₁⟩ := rate_small a₀ l₁ (max B ε) (half_pos hε)
  obtain ⟨D₂, hD₂⟩ := regimes l₁ B ha₀ (half_pos hε)
  refine ⟨max D₁ D₂, fun d hd l hl0 hl hl₁ T A φ hφ => ?_⟩
  obtain ⟨hd0, hreg⟩ := hD₂ d ((le_max_right _ _).trans hd)
  obtain ⟨r1, r2⟩ := hreg l hl0 hl hl₁ T
  have hl1 : 1 < l ^ 2 := by linarith
  have key : ∀ T' : ℕ, Window a₀ l₁ l d T' → signal l d T' ≤ max B ε → ∀ ψ : Decision A,
      ψ.level T' ≤ tailProb c → ∫⁻ v, ψ.power T' l v ∂(sphereLaw (Vec d))
        ≤ limitPower (signal l d T') c + ENNReal.ofReal (ε / 2) := by
    intro T' hw hs ψ hψ
    rw [ψ.average]
    refine (power_window hw A.ρ (q := A.query) (φ := ψ.reject) (fun j ω => ?_) (fun ω => ?_) ψ.le_one c
      hψ M hM0).trans ?_
    · exact Measurable.comp (g := fun p : A.Ω × (ℕ → Vec d) => A.query j p.1 p.2)
        (f := fun r => (ω, r)) (A.meas j) (by fun_prop)
    · exact Measurable.comp (g := fun p : A.Ω × (ℕ → Vec d) => ψ.reject p.1 p.2)
        (f := fun r => (ω, r)) ψ.meas (by fun_prop)
    · gcongr
      exact hD₁ d ((le_max_left _ _).trans hd) _ (signal_pos hl1 hd0).le hs
  by_cases h1 : (l ^ 2) ^ T ≤ scale d ^ 80
  · obtain ⟨T', hT', hw, hs⟩ := r1 h1
    have h2 := key T' hw (hs.trans (by linarith [le_max_right B ε])) (φ.restrict T)
      (by rw [φ.restrict_level hT']; exact hφ)
    simp only [φ.restrict_power hT'] at h2
    refine h2.trans ?_
    have h3 := limitPower_lip (signal_pos (T := T') hl1 hd0).le c
    have h4 := limitPower_mono (signal_pos (T := T) hl1 hd0).le c
    calc _ ≤ (limitPower (signal l d T) c + ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 2) := by
          gcongr
          refine h3.trans (add_le_add h4 (ENNReal.ofReal_le_ofReal (by linarith)))
      _ = _ := by rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  · by_cases h2 : signal l d T ≤ B
    · refine (key T (r2 (not_le.1 h1) h2) (h2.trans (le_max_left _ _)) φ hφ).trans ?_
      gcongr
      linarith
    · have h3 := hB _ (not_le.1 h2).le
      refine le_trans ?_ h3
      refine (lintegral_mono fun v => φ.power_le_one T l v).trans ?_
      simp

/-- The Lanczos algorithm with a uniform start. -/
noncomputable def lanczos (d : ℕ) : Algorithm d where
  Ω := Vec d
  ρ := sphereLaw (Vec d)
  query j u r := lan u j r
  meas j := measurable_lan j

/-- The test that rejects when the statistic of the Lanczos algorithm is at least `c`. -/
noncomputable def lanczosTest (d : ℕ) (l : ℝ) (K T : ℕ) (c : ℝ) : Decision (lanczos d) where
  reject u r := {z : ℝ | c ≤ z}.indicator 1 (lanStat l K T u r)
  meas := (measurable_one.indicator (measurableSet_ge c)).comp (measurable_lanStat l K T)
  le_one _ _ := Set.indicator_le_self' (fun _ _ => zero_le) _

/-- The test that rejects with a fixed probability. -/
noncomputable def coinTest (A : Algorithm d) (p : ℝ≥0∞) (hp : p ≤ 1) : Decision A where
  reject _ _ := p
  meas := measurable_const
  le_one _ _ := hp

lemma lanczos_window {a₀ l₁ l : ℝ} {T : ℕ} (h : Window a₀ l₁ l d T) (c : ℝ) :
    ∃ K, (lanczosTest d l K T c).level T = tailProb c ∧ ∀ M : ℝ, 0 ≤ M → ∀ v : Vec d, ‖v‖ = 1 →
      limitPower (signal l d T) c ≤ (lanczosTest d l K T c).power T l v
        + ENNReal.ofReal (rate a₀ l₁ d (signal l d T) M + cst a₀ l₁ / scale d) := by
  obtain ⟨K, -, -, -, h2, h3⟩ := kry_compare h
  have hd0 := h.d0
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd0)
  set F : ℝ → ℝ≥0∞ := {z : ℝ | c ≤ z}.indicator 1 with hF
  have mF : Measurable F := measurable_one.indicator (measurableSet_ge c)
  have hF1 : ∀ z, F z ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le)
  have hout : ∀ (u : Vec d) (M : Flat d), F (lanOut l K T u M)
      = (lanczosTest d l K T c).reject u ((lanczos d).replies T M u) := fun u M => by
    unfold lanOut; rfl
  have hy1 : 1 ≤ scale d := by linarith [h.y1]
  have hC0 : 0 ≤ cst a₀ l₁ := by unfold cst; positivity
  refine ⟨K, ?_, fun M hM v hv => ?_⟩
  · have h4 : ∀ᵐ u ∂(sphereLaw (Vec d)), ∫⁻ W, F (lanOut l K T u W) ∂(goeFlat d) = tailProb c := by
      filter_upwards [sphereLaw_norm (E := Vec d)] with u hu
      rw [(h3 u hu F mF hF1).1, hF, lintegral_indicator_one (measurableSet_ge c)]
      rfl
    have h5 : (lanczosTest d l K T c).level T
        = ∫⁻ u, ∫⁻ W, F (lanOut l K T u W) ∂(goeFlat d) ∂(sphereLaw (Vec d)) := by
      simp only [hout]; rfl
    rw [h5, lintegral_congr_ae h4]; simp
  · have h5 : (lanczosTest d l K T c).power T l v
        = ∫⁻ u, lanPow l l K T F u v ∂(sphereLaw (Vec d)) := by
      unfold lanPow
      simp only [hout]; rfl
    have h6 : limitPower (√(kvar d l K T)) c ≤ (lanczosTest d l K T c).power T l v
        + ENNReal.ofReal (rate a₀ l₁ d (signal l d T) M) := by
      rw [h5, lan_average hd0 l l K T hv F mF]
      have h7 : ∀ᵐ u ∂(sphereLaw (Vec d)), limitPower (√(kvar d l K T)) c
          ≤ ∫⁻ w, lanPow l l K T F u w ∂(sphereLaw (Vec d))
            + ENNReal.ofReal (rate a₀ l₁ d (signal l d T) M) := by
        filter_upwards [sphereLaw_norm (E := Vec d)] with u hu
        have h8 := (h3 u hu F mF hF1).2 M hM
        rw [← mixLR_power]
        simpa only [mul_comm] using h8
      have h9 := lintegral_mono_ae h7
      rw [lintegral_add_right _ measurable_const] at h9
      simpa using h9
    have h7 : signal l d T - √(kvar d l K T) ≤ cst a₀ l₁ / scale d := by linarith
    have hr : 0 ≤ rate a₀ l₁ d (signal l d T) M := by
      have : 0 ≤ cst a₀ l₁ ^ 12 := by positivity
      unfold rate; positivity
    rw [ENNReal.ofReal_add hr (by positivity), ← add_assoc]
    by_cases h8 : √(kvar d l K T) ≤ signal l d T
    · exact (limitPower_lip h8 c).trans (add_le_add h6 (ENNReal.ofReal_le_ofReal h7))
    · exact (limitPower_mono (not_le.1 h8).le c).trans (h6.trans (le_add_right le_rfl))

/-- **Theorem 1, attainment.** Uniformly over strengths in a compact range above the threshold and over
all horizons, some test based on `T` adaptive products has level exactly `P(N ≥ c)` and, for every unit
spike, power at least `P(N + b_T G² ≥ c) - ε`. -/
theorem testing_attained {a₀ : ℝ} (ha₀ : 1 < a₀) (l₁ c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ l, 0 < l → a₀ ≤ l ^ 2 → l ≤ l₁ → ∀ T, ∃ φ : Decision (lanczos d),
      φ.level T = tailProb c ∧ ∀ v : Vec d, ‖v‖ = 1 →
        limitPower (signal l d T) c ≤ φ.power T l v + ENNReal.ofReal ε := by
  obtain ⟨B, hB0, hB⟩ := limitPower_one c (half_pos hε)
  obtain ⟨M, hM0, D₁, hD₁⟩ := rate_small a₀ l₁ (l₁ ^ 2 * B) (show 0 < ε / 4 by positivity)
  obtain ⟨D₂, hD₂⟩ := regimes l₁ (l₁ ^ 2 * B) ha₀ (show 0 < min ε (B / 2) by positivity)
  obtain ⟨D₃, hD₃⟩ := scale_large (4 * cst a₀ l₁ / ε + 1)
  refine ⟨max D₁ (max D₂ D₃), fun d hd l hl0 hl hl₁ T => ?_⟩
  obtain ⟨hd0, hreg⟩ := hD₂ d ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
  have hd₁ := hD₁ d ((le_max_left _ _).trans hd)
  have hd₃ := hD₃ d ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have hl1 : 1 < l ^ 2 := by linarith
  have hC0 : 0 ≤ cst a₀ l₁ := by unfold cst; positivity
  have hy0 : 0 < scale d := lt_of_lt_of_le (by positivity) hd₃
  have hcy : cst a₀ l₁ / scale d ≤ ε / 4 := by
    rw [div_le_iff₀ hy0]
    have h1 : 4 * cst a₀ l₁ / ε ≤ scale d := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith
  have key : ∀ T' : ℕ, scale d ^ 80 < (l ^ 2) ^ T' → signal l d T' ≤ l₁ ^ 2 * B →
      ∃ φ : Decision (lanczos d), φ.level T' = tailProb c ∧ ∀ v : Vec d, ‖v‖ = 1 →
        limitPower (signal l d T') c ≤ φ.power T' l v + ENNReal.ofReal (ε / 2) := by
    intro T' h1 h2
    obtain ⟨K, h3, h4⟩ := lanczos_window ((hreg l hl0 hl hl₁ T').2 h1 h2) c
    refine ⟨_, h3, fun v hv => (h4 M hM0 v hv).trans ?_⟩
    gcongr
    linarith [hd₁ _ (signal_pos (T := T') hl1 hd0).le h2]
  by_cases h1 : (l ^ 2) ^ T ≤ scale d ^ 80
  · refine ⟨coinTest _ (tailProb c) prob_le_one, by simp [Decision.level, coinTest], fun v _ => ?_⟩
    obtain ⟨T', hT', -, hs⟩ := (hreg l hl0 hl hl₁ T).1 h1
    have h2 : (coinTest (lanczos d) (tailProb c) prob_le_one).power T l v = tailProb c := by
      simp [Decision.power, coinTest]
    rw [h2, ← limitPower_zero]
    refine (limitPower_lip (signal_pos (T := T) hl1 hd0).le c).trans ?_
    gcongr
    linarith [signal_mono (d := d) hl1 hT', min_le_left ε (B / 2)]
  · by_cases h2 : signal l d T ≤ l₁ ^ 2 * B
    · obtain ⟨φ, h3, h4⟩ := key T (not_le.1 h1) h2
      refine ⟨φ, h3, fun v hv => (h4 v hv).trans ?_⟩
      gcongr
      linarith
    · -- use only the first products, up to a date with a strong but bounded signal
      have hBl : B ≤ l₁ ^ 2 * B := by
        have : 1 ≤ l₁ ^ 2 := hl1.le.trans (pow_le_pow_left₀ hl0.le hl₁ 2)
        nlinarith
      have hex : ∃ t, B ≤ signal l d t := ⟨T, hBl.trans (not_le.1 h2).le⟩
      classical
      set t := Nat.find hex with ht
      have ht1 : B ≤ signal l d t := Nat.find_spec hex
      have htT : t ≤ T := Nat.find_min' hex (hBl.trans (not_le.1 h2).le)
      have hbig : ∀ s, (l ^ 2) ^ s ≤ scale d ^ 80 → signal l d s < B := fun s hs => by
        obtain ⟨T', hT', -, hs'⟩ := (hreg l hl0 hl hl₁ s).1 hs
        linarith [signal_mono (d := d) hl1 hT', min_le_right ε (B / 2)]
      have ht2 : signal l d t ≤ l₁ ^ 2 * B := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · have h5 := hbig 0 (by rw [pow_zero]; exact one_le_pow₀ (by linarith [show 0 ≤ 4 * cst a₀ l₁ / ε by positivity]))
          rw [h0] at ht1 ⊢
          linarith
        · have h5 : signal l d (t - 1) < B := not_le.1 (Nat.find_min hex (by omega))
          have h6 : signal l d t = l ^ 2 * signal l d (t - 1) := by
            obtain ⟨m, hm⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
            rw [hm, Nat.add_sub_cancel, signal, signal, pow_succ]; ring
          rw [h6]
          have h7 : l ^ 2 ≤ l₁ ^ 2 := pow_le_pow_left₀ hl0.le hl₁ 2
          have h8 := (signal_pos (T := t - 1) hl1 hd0).le
          gcongr
      obtain ⟨φ, h3, h4⟩ := key t (by
        by_contra h5
        exact absurd ht1 (not_le.2 (hbig t (not_lt.1 h5)))) ht2
      refine ⟨φ.restrict t, by rw [φ.restrict_level htT, h3], fun v hv => ?_⟩
      rw [φ.restrict_power htT]
      have h5 := hB _ ht1
      calc limitPower (signal l d T) c ≤ 1 := limitPower_le_one _ _
        _ ≤ limitPower (signal l d t) c + ENNReal.ofReal (ε / 2) := h5
        _ ≤ (φ.power t l v + ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 2) := by
            gcongr; exact h4 v hv
        _ = _ := by rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- The largest power, in the worst case over unit spikes, of a test of level `α` that uses `T` adaptive
products. -/
noncomputable def optimalPower (d T : ℕ) (l α : ℝ) : ℝ≥0∞ :=
  ⨆ (A : Algorithm d) (φ : Decision A) (_ : φ.level T ≤ ENNReal.ofReal α),
    ⨅ (v : Vec d) (_ : ‖v‖ = 1), φ.power T l v

/-- The largest power, on average over a uniform spike, of a test of level `α` that uses `T` adaptive
products. -/
noncomputable def optimalAveragePower (d T : ℕ) (l α : ℝ) : ℝ≥0∞ :=
  ⨆ (A : Algorithm d) (φ : Decision A) (_ : φ.level T ≤ ENNReal.ofReal α),
    ∫⁻ v, φ.power T l v ∂(sphereLaw (Vec d))

lemma optimal_le_average (hd : 0 < d) (T : ℕ) (l α : ℝ) :
    optimalPower d T l α ≤ optimalAveragePower d T l α := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  refine iSup_mono fun A => iSup_mono fun φ => iSup_mono fun _ => ?_
  calc ⨅ (v : Vec d) (_ : ‖v‖ = 1), φ.power T l v
      = ∫⁻ _, (⨅ (v : Vec d) (_ : ‖v‖ = 1), φ.power T l v) ∂(sphereLaw (Vec d)) := by simp
    _ ≤ _ := by
      refine lintegral_mono_ae ?_
      filter_upwards [sphereLaw_norm (E := Vec d)] with v hv
      exact iInf₂_le v hv

/-- **Theorem 1.** For a level `α = P(N ≥ c)`, the largest power of a test based on `T` adaptive matrix
products is `P(N + b_T G² ≥ c)` up to an error that vanishes with the dimension, uniformly over the
horizon `T` and over strengths in a compact range above the threshold, both in the worst case over
spikes and on average over a uniform spike. -/
theorem testing_power {a₀ : ℝ} (ha₀ : 1 < a₀) (l₁ : ℝ) {α c : ℝ} (hc : tailProb c = ENNReal.ofReal α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ l, 0 < l → a₀ ≤ l ^ 2 → l ≤ l₁ → ∀ T,
      optimalAveragePower d T l α ≤ limitPower (signal l d T) c + ENNReal.ofReal ε ∧
      limitPower (signal l d T) c ≤ optimalPower d T l α + ENNReal.ofReal ε := by
  obtain ⟨D₁, h₁⟩ := testing_upper ha₀ l₁ c hε
  obtain ⟨D₂, h₂⟩ := testing_attained ha₀ l₁ c hε
  refine ⟨max D₁ D₂, fun d hd l hl0 hl hl₁ T => ⟨?_, ?_⟩⟩
  · refine iSup_le fun A => iSup_le fun φ => iSup_le fun hφ => ?_
    exact h₁ d ((le_max_left _ _).trans hd) l hl0 hl hl₁ T A φ (hφ.trans hc.ge)
  · obtain ⟨φ, h3, h4⟩ := h₂ d ((le_max_right _ _).trans hd) l hl0 hl hl₁ T
    have h5 : ⨅ (v : Vec d) (_ : ‖v‖ = 1), φ.power T l v ≤ optimalPower d T l α :=
      le_iSup_of_le (lanczos d) (le_iSup_of_le φ (le_iSup_of_le (h3.trans hc).le le_rfl))
    refine le_trans ?_ (add_le_add h5 le_rfl)
    rw [ENNReal.iInf_add]
    refine le_iInf fun v => ?_
    by_cases hv : ‖v‖ = 1
    · simp only [hv, iInf_pos]; exact h4 v hv
    · simp [hv]

end AdaptiveSpike
