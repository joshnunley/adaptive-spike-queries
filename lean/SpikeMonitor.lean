import SpikeEarly

/-! # Sequential tests and a deadline at which false alarms are scarce -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- A sequential test based on an adaptive algorithm. At each date `t` it may raise an alarm, depending on
the coin and on the first `t` replies. The coin may contain any additional randomization. -/
structure Monitor (A : Algorithm d) where
  alarm : ℕ → Set (A.Ω × (ℕ → Vec d))
  meas : ∀ t, MeasurableSet (alarm t)

/-- The probability that the test ever raises an alarm when the null hypothesis is true. -/
noncomputable def Monitor.falseAlarm {A : Algorithm d} (φ : Monitor A) : ℝ≥0∞ :=
  (A.ρ.prod (goeFlat d)) {p | ∃ t, (p.1, A.replies t p.2 p.1) ∈ φ.alarm t}

/-- The probability that the test raises an alarm at date `T` or before when the matrix is
`W + l • v vᵀ`. -/
noncomputable def Monitor.detect {A : Algorithm d} (φ : Monitor A) (T : ℕ) (l : ℝ) (v : Vec d) : ℝ≥0∞ :=
  (A.ρ.prod (goeFlat d)) {p | ∃ t ≤ T, (p.1, A.replies t (p.2 + l • tens v v) p.1) ∈ φ.alarm t}

/-- An alarm by date `T`, as an event of the coin and the replies. -/
def Monitor.event {A : Algorithm d} (φ : Monitor A) (T : ℕ) : Set (A.Ω × (ℕ → Vec d)) :=
  ⋃ t : ℕ, ⋃ _ : t ≤ T, cutReplies A t ⁻¹' φ.alarm t

lemma Monitor.mem_event {A : Algorithm d} (φ : Monitor A) (T : ℕ) (p : A.Ω × (ℕ → Vec d)) :
    p ∈ φ.event T ↔ ∃ t ≤ T, cutReplies A t p ∈ φ.alarm t := by simp [Monitor.event]

lemma Monitor.measurable_event {A : Algorithm d} (φ : Monitor A) (T : ℕ) : MeasurableSet (φ.event T) :=
  MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => measurable_cutReplies A t (φ.meas t)

lemma cut_replies (A : Algorithm d) {t T : ℕ} (h : t ≤ T) (M : Flat d) (ω : A.Ω) :
    cutReplies A t (ω, A.replies T M ω) = (ω, A.replies t M ω) := by
  simp only [cutReplies, Algorithm.replies]
  rw [run_truncate _ M h]

lemma Monitor.event_replies {A : Algorithm d} (φ : Monitor A) (T : ℕ) (M : Flat d) (ω : A.Ω) :
    (ω, A.replies T M ω) ∈ φ.event T ↔ ∃ t ≤ T, (ω, A.replies t M ω) ∈ φ.alarm t := by
  rw [φ.mem_event]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  rw [cut_replies A ht]

/-- The decision whether an alarm has been raised by date `T`. -/
noncomputable def Monitor.byDate {A : Algorithm d} (φ : Monitor A) (T : ℕ) : Decision A :=
  eventTest A (φ.measurable_event T)

lemma Monitor.detect_eq {A : Algorithm d} (φ : Monitor A) (T : ℕ) (l : ℝ) (v : Vec d) :
    φ.detect T l v = (φ.byDate T).power T l v := by
  have mc := A.measurable_point T l v
  have hE := φ.measurable_event T
  have h1 : {p : A.Ω × Flat d | ∃ t ≤ T, (p.1, A.replies t (p.2 + l • tens v v) p.1) ∈ φ.alarm t}
      = (fun p : A.Ω × Flat d => (p.1, A.replies T (p.2 + l • tens v v) p.1)) ⁻¹' φ.event T := by
    ext p
    exact (φ.event_replies T _ p.1).symm
  have mi : Measurable ((φ.event T).indicator (1 : A.Ω × (ℕ → Vec d) → ℝ≥0∞)) :=
    measurable_one.indicator hE
  rw [Monitor.detect, h1, ← Measure.map_apply mc hE, ← lintegral_indicator_one hE,
    lintegral_map mi mc]
  exact lintegral_prod _ (mi.comp mc).aemeasurable

lemma Monitor.level_eq {A : Algorithm d} (φ : Monitor A) (T : ℕ) :
    (φ.byDate T).level T
      = (A.ρ.prod (goeFlat d)) {p | ∃ t ≤ T, (p.1, A.replies t p.2 p.1) ∈ φ.alarm t} := by
  have mc := A.measurable_null T
  have hE := φ.measurable_event T
  have h1 : {p : A.Ω × Flat d | ∃ t ≤ T, (p.1, A.replies t p.2 p.1) ∈ φ.alarm t}
      = (fun p : A.Ω × Flat d => (p.1, A.replies T p.2 p.1)) ⁻¹' φ.event T := by
    ext p
    exact (φ.event_replies T _ p.1).symm
  have mi : Measurable ((φ.event T).indicator (1 : A.Ω × (ℕ → Vec d) → ℝ≥0∞)) :=
    measurable_one.indicator hE
  rw [h1, ← Measure.map_apply mc hE, ← lintegral_indicator_one hE, lintegral_map mi mc]
  exact (lintegral_prod _ (mi.comp mc).aemeasurable).symm

lemma Monitor.level_le {A : Algorithm d} (φ : Monitor A) (T : ℕ) :
    (φ.byDate T).level T ≤ φ.falseAlarm := by
  rw [φ.level_eq]
  exact measure_mono fun p ⟨t, _, h⟩ => ⟨t, h⟩

lemma tailProb_anti {c c' : ℝ} (h : c ≤ c') : tailProb c' ≤ tailProb c :=
  measure_mono fun _ hz => h.trans hz

lemma mix_swap {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] {o : Y → ℝ}
    (mo : Measurable o) {e : Y → ℝ≥0∞} (me : Measurable e) (b : ℝ) :
    ∫⁻ y, e y * mixLR b (o y) ∂ν = ∫⁻ t, ∫⁻ y, e y * tiltLR (b * t ^ 2) (o y) ∂ν ∂(gaussianReal 0 1) := by
  have mt : Measurable fun x : Y × ℝ => tiltLR (b * x.2 ^ 2) (o x.1) := by unfold tiltLR; fun_prop
  have h3 : ∀ y, e y * mixLR b (o y) = ∫⁻ t, e y * tiltLR (b * t ^ 2) (o y) ∂(gaussianReal 0 1) :=
    fun y => by
      have m0 : Measurable fun t : ℝ => tiltLR (b * t ^ 2) (o y) := by unfold tiltLR; fun_prop
      rw [mixLR_tilt, lintegral_const_mul (e y) m0]
  have m1 : Measurable fun x : Y × ℝ => e x.1 * tiltLR (b * x.2 ^ 2) (o x.1) :=
    (me.comp measurable_fst).mul mt
  rw [lintegral_congr h3]
  exact lintegral_lintegral_swap (f := fun y t => e y * tiltLR (b * t ^ 2) (o y)) m1.aemeasurable

section Parts

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {o : X × ℝ → ℝ}
  (mo : Measurable o) (hlaw : ∀ F : ℝ → ℝ≥0∞, Measurable F →
    ∫⁻ p, F (o p) ∂(ν.prod (gaussianReal 0 1)) = ∫⁻ r, F r ∂(gaussianReal 0 1))
include mo hlaw

lemma parts_fixed {e₀ e₁ : X → ℝ≥0∞} (m₀ : Measurable e₀) (m₁ : Measurable e₁)
    (h1 : ∀ x, e₀ x + e₁ x ≤ 1) {b b₀ : ℝ} (hb : 0 < b) (hb₀ : 0 < b₀)
    (hearly : ∀ θ : ℝ, 0 ≤ θ → ∫⁻ p, e₀ p.1 * tiltLR θ (o p) ∂(ν.prod (gaussianReal 0 1))
      ≤ ∫⁻ x, e₀ x ∂ν + ENNReal.ofReal (θ * (b₀ / b))) (u ε t : ℝ) :
    ∫⁻ p, (e₀ p.1 + e₁ p.1) * tiltLR (b * t ^ 2) (o p) ∂(ν.prod (gaussianReal 0 1))
      ≤ {t | (1 - ε) * u < b * t ^ 2}.indicator 1 t
        + {t | (1 - ε) * u < b * t ^ 2}ᶜ.indicator 1 t * ∫⁻ x, e₀ x ∂ν
        + ENNReal.ofReal b₀ * ENNReal.ofReal (t ^ 2)
        + (ENNReal.ofReal (Real.exp (((1 - ε / 2) * u) ^ 2 / 2)) * ∫⁻ x, e₁ x ∂ν
          + tailProb (ε * u / 2)) := by
  have mt : ∀ θ, Measurable fun p => tiltLR θ (o p) := fun θ => by unfold tiltLR; fun_prop
  by_cases ht : t ∈ {t | (1 - ε) * u < b * t ^ 2}
  · rw [Set.indicator_of_mem ht, Pi.one_apply]
    refine le_trans ?_ (le_add_right (le_add_right le_self_add))
    calc _ ≤ ∫⁻ p, tiltLR (b * t ^ 2) (o p) ∂(ν.prod (gaussianReal 0 1)) :=
          lintegral_mono fun p => mul_le_of_le_one_left' (h1 p.1)
      _ = 1 := by
          rw [hlaw (fun z => tiltLR (b * t ^ 2) z) (by unfold tiltLR; fun_prop), lintegral_tilt]
  · have ht' : t ∈ {t | (1 - ε) * u < b * t ^ 2}ᶜ := ht
    rw [Set.indicator_of_notMem ht, Set.indicator_of_mem ht', Pi.one_apply, zero_add, one_mul]
    have m2 : Measurable fun p : X × ℝ => e₀ p.1 * tiltLR (b * t ^ 2) (o p) :=
      (m₀.comp measurable_fst).mul (mt _)
    simp_rw [add_mul]
    rw [lintegral_add_left m2]
    have h7 := tilt_cap (ν := ν.prod (gaussianReal 0 1)) (o := o) hlaw (θ := b * t ^ 2)
      (z := (1 - ε / 2) * u) (by positivity) (φ := fun p => e₁ p.1) (m₁.comp measurable_fst)
      fun p => le_add_self.trans (h1 p.1)
    refine add_le_add ((hearly (b * t ^ 2) (by positivity)).trans (le_of_eq ?_)) (h7.trans ?_)
    · rw [← ENNReal.ofReal_mul hb₀.le]
      congr 2
      field_simp
    · refine add_le_add (le_of_eq ?_) (tailProb_anti ?_)
      · congr 1
        rw [lintegral_prod _ (by fun_prop)]; simp
      · have ht : b * t ^ 2 ≤ (1 - ε) * u := not_lt.1 ht
        linarith

lemma parts_bound {e₀ e₁ : X → ℝ≥0∞} (m₀ : Measurable e₀) (m₁ : Measurable e₁)
    (h1 : ∀ x, e₀ x + e₁ x ≤ 1) {b b₀ : ℝ} (hb : 0 < b) (hb₀ : 0 < b₀)
    (hearly : ∀ θ : ℝ, 0 ≤ θ → ∫⁻ p, e₀ p.1 * tiltLR θ (o p) ∂(ν.prod (gaussianReal 0 1))
      ≤ ∫⁻ x, e₀ x ∂ν + ENNReal.ofReal (θ * (b₀ / b))) (u ε : ℝ) :
    ∫⁻ p, (e₀ p.1 + e₁ p.1) * mixLR b (o p) ∂(ν.prod (gaussianReal 0 1))
      ≤ gaussianReal 0 1 {t | (1 - ε) * u < b * t ^ 2}
        + gaussianReal 0 1 {t | (1 - ε) * u < b * t ^ 2}ᶜ * ∫⁻ x, e₀ x ∂ν + ENNReal.ofReal b₀
        + (ENNReal.ofReal (Real.exp (((1 - ε / 2) * u) ^ 2 / 2)) * ∫⁻ x, e₁ x ∂ν
          + tailProb (ε * u / 2)) := by
  have mS : MeasurableSet {t : ℝ | (1 - ε) * u < b * t ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have m1 : Measurable fun p : X × ℝ => e₀ p.1 + e₁ p.1 := by fun_prop
  rw [mix_swap (ν.prod (gaussianReal 0 1)) mo m1 b]
  refine (lintegral_mono (parts_fixed mo hlaw m₀ m₁ h1 hb hb₀ hearly u ε)).trans (le_of_eq ?_)
  generalize ENNReal.ofReal (Real.exp (((1 - ε / 2) * u) ^ 2 / 2)) * ∫⁻ x, e₁ x ∂ν
    + tailProb (ε * u / 2) = C
  generalize ∫⁻ x, e₀ x ∂ν = E
  have mi1 := measurable_one.indicator (f := (1 : ℝ → ℝ≥0∞)) mS
  have mi2 := measurable_one.indicator (f := (1 : ℝ → ℝ≥0∞)) mS.compl
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (by fun_prop),
    lintegral_add_left mi1, lintegral_mul_const _ mi2, lintegral_const_mul _ (by fun_prop),
    gauss_second, lintegral_indicator_one mS, lintegral_indicator_one mS.compl]
  simp only [lintegral_const, measure_univ, mul_one]

end Parts

/-- **Detection by a deadline.** With the signal `b` at date `T` and `b₀` at an earlier date `T₀`, the
average detection probability by date `T` is controlled by the event that the hidden normal variable
is large, by the false alarm probability, and by the probability `δ` of a false alarm between the two
dates. -/
theorem detect_bound {a₀ l₁ l : ℝ} {T T₀ : ℕ} (h : Window a₀ l₁ l d T) (h₀ : Window a₀ l₁ l d T₀)
    (hT : T₀ ≤ T) {A : Algorithm d} (φ : Monitor A) {δ : ℝ≥0∞}
    (hδ : (φ.byDate T).level T ≤ (φ.byDate T₀).level T₀ + δ) {u ε M : ℝ} (hM : 0 ≤ M) :
    ∫⁻ v, φ.detect T l v ∂(sphereLaw (Vec d))
      ≤ gaussianReal 0 1 {t | (1 - ε) * u < signal l d T * t ^ 2}
        + gaussianReal 0 1 {t | (1 - ε) * u < signal l d T * t ^ 2}ᶜ * φ.falseAlarm
        + ENNReal.ofReal (signal l d T₀)
        + ENNReal.ofReal (Real.exp (((1 - ε / 2) * u) ^ 2 / 2)) * δ + tailProb (ε * u / 2)
        + ENNReal.ofReal (rate a₀ l₁ d (signal l d T) M) := by
  have hd0 := h.d0
  have hTd : T ≤ d := by have := h.dT; omega
  have hT₀d : T₀ ≤ d := hT.trans hTd
  obtain ⟨K, hK⟩ := compare_dates h h₀ hT
  have hb := signal_pos (T := T) h.l1 hd0
  have hb₀ := signal_pos (T := T₀) h.l1 hd0
  set b := signal l d T with hbdef
  set b₀ := signal l d T₀ with hb₀def
  set S : Set ℝ := {t | (1 - ε) * u < b * t ^ 2} with hS
  have mS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  set τ := tailProb (ε * u / 2) with hτ
  set C := ENNReal.ofReal (Real.exp (((1 - ε / 2) * u) ^ 2 / 2)) with hC
  set r := ENNReal.ofReal (rate a₀ l₁ d b M) with hr
  set D := draws (stdGaussian (Vec d)) with hD
  have mq : ∀ ω j, Measurable (A.query j ω) := fun ω j =>
    Measurable.comp (g := fun p : A.Ω × (ℕ → Vec d) => A.query j p.1 p.2)
      (f := fun r => (ω, r)) (A.meas j) (by fun_prop)
  -- the early alarm, and the alarm between the two dates
  set E₀ : A.Ω → (ℕ → Vec d) → ℝ≥0∞ := fun ω n =>
    (φ.event T₀).indicator 1 (ω, fresh (fun j => A.query j ω) T₀ n) with hE₀
  set E₁ : A.Ω → (ℕ → Vec d) → ℝ≥0∞ := fun ω n =>
    (φ.event T \ φ.event T₀).indicator 1 (ω, fresh (fun j => A.query j ω) T n) with hE₁
  have mev₀ := φ.measurable_event T₀
  have mev := φ.measurable_event T
  have mf : ∀ T, Measurable fun p : A.Ω × (ℕ → Vec d) => (p.1, fresh (fun j => A.query j p.1) T p.2) :=
    fun T => measurable_fst.prodMk (measurable_fresh_joint A.meas T)
  have mE₀ : Measurable fun p : A.Ω × (ℕ → Vec d) => E₀ p.1 p.2 :=
    (measurable_one.indicator mev₀).comp (mf T₀)
  have mE₁ : Measurable fun p : A.Ω × (ℕ → Vec d) => E₁ p.1 p.2 :=
    (measurable_one.indicator (mev.diff mev₀)).comp (mf T)
  have mE₀' : ∀ ω, Measurable (E₀ ω) := fun ω => mE₀.comp measurable_prodMk_left
  have mE₁' : ∀ ω, Measurable (E₁ ω) := fun ω => mE₁.comp measurable_prodMk_left
  have hE₀1 : ∀ ω n, E₀ ω n ≤ 1 := fun ω n => Set.indicator_le_self' (fun _ _ => zero_le) _
  have hE₁1 : ∀ ω n, E₁ ω n ≤ 1 := fun ω n => Set.indicator_le_self' (fun _ _ => zero_le) _
  have hsub : φ.event T₀ ⊆ φ.event T := fun p hp => by
    obtain ⟨t, ht, h1⟩ := (φ.mem_event T₀ p).1 hp
    exact (φ.mem_event T p).2 ⟨t, ht.trans hT, h1⟩
  have hcut : ∀ ω n, (ω, fresh (fun j => A.query j ω) T n) ∈ φ.event T₀
      ↔ (ω, fresh (fun j => A.query j ω) T₀ n) ∈ φ.event T₀ := fun ω n => by
    rw [φ.mem_event, φ.mem_event]
    refine exists_congr fun t => and_congr_right fun ht => ?_
    simp only [cutReplies]
    rw [fresh_cut _ n (ht.trans hT), fresh_cut _ n ht]
  have hsum : ∀ ω n, (φ.byDate T).reject ω (fresh (fun j => A.query j ω) T n) = E₀ ω n + E₁ ω n := by
    intro ω n
    change (φ.event T).indicator 1 (ω, fresh (fun j => A.query j ω) T n) = _
    have h3 := hcut ω n
    simp only [hE₀, hE₁, Set.indicator, Set.mem_sdiff]
    by_cases h1 : (ω, fresh (fun j => A.query j ω) T n) ∈ φ.event T₀
    · have h4 := h3.1 h1
      have h5 := hsub h1
      rw [if_pos h5, if_pos h4, if_neg (fun h => h.2 h1), add_zero]; rfl
    · have h4 : (ω, fresh (fun j => A.query j ω) T₀ n) ∉ φ.event T₀ := fun h => h1 (h3.2 h)
      rw [if_neg h4, zero_add]
      by_cases h2 : (ω, fresh (fun j => A.query j ω) T n) ∈ φ.event T
      · rw [if_pos h2, if_pos ⟨h2, h1⟩]
      · rw [if_neg h2, if_neg (fun h => h2 h.1)]
  have mrej : ∀ T ω, Measurable ((φ.byDate T).reject ω) := fun T ω =>
    (φ.byDate T).meas.comp measurable_prodMk_left
  have mI₀ : Measurable fun ω => ∫⁻ n, E₀ ω n ∂D := Measurable.lintegral_prod_right' mE₀
  have mI₁ : Measurable fun ω => ∫⁻ n, E₁ ω n ∂D := Measurable.lintegral_prod_right' mE₁
  have hlev₀ : ∫⁻ ω, ∫⁻ n, E₀ ω n ∂D ∂A.ρ = (φ.byDate T₀).level T₀ :=
    lintegral_congr fun ω => (null_fresh hd0 (mq ω) hT₀d _ (mrej T₀ ω)).symm
  have hlev₁ : (φ.byDate T₀).level T₀ + ∫⁻ ω, ∫⁻ n, E₁ ω n ∂D ∂A.ρ = (φ.byDate T).level T := by
    rw [← hlev₀, ← lintegral_add_left mI₀]
    refine lintegral_congr fun ω => ?_
    rw [← lintegral_add_left (mE₀' ω)]
    simp_rw [← hsum]
    exact (null_fresh hd0 (mq ω) hTd _ (mrej T ω)).symm
  have hlate : ∫⁻ ω, ∫⁻ n, E₁ ω n ∂D ∂A.ρ ≤ δ := by
    have h1 : (φ.byDate T₀).level T₀ ≠ ∞ :=
      ((φ.level_le T₀).trans_lt (measure_lt_top _ _)).ne
    rw [← hlev₁] at hδ
    exact (ENNReal.add_le_add_iff_left h1).1 hδ
  -- the bound for a fixed coin
  have key : ∀ ω, ∫⁻ v, ∫⁻ W, (φ.byDate T).reject ω (A.replies T (W + l • tens v v) ω) ∂(goeFlat d)
        ∂(sphereLaw (Vec d))
      ≤ gaussianReal 0 1 S + gaussianReal 0 1 Sᶜ * ∫⁻ n, E₀ ω n ∂D + ENNReal.ofReal b₀ + C * ∫⁻ n, E₁ ω n ∂D + τ + r := by
    intro ω
    obtain ⟨mo, hlaw, hcmp, hearly⟩ := hK _ (mq ω)
    have h1 : ∫⁻ v, ∫⁻ W, (φ.byDate T).reject ω (A.replies T (W + l • tens v v) ω) ∂(goeFlat d)
        ∂(sphereLaw (Vec d))
        = ∫⁻ n, (E₀ ω n + E₁ ω n) * avgLR (axis fun j => A.query j ω) l T n ∂D := by
      refine (spiked_fresh hd0 (mq ω) hTd l _ (mrej T ω)).trans ?_
      simp_rw [hsum]; rfl
    have hle1 : ∀ n, E₀ ω n + E₁ ω n ≤ 1 := fun n => by
      rw [← hsum]; exact (φ.byDate T).le_one ω _
    rw [h1]
    refine (hcmp M hM (fun n => E₀ ω n + E₁ ω n) (by fun_prop) hle1).trans ?_
    have h2 := parts_bound (ν := draws (stdGaussian (Vec d))) mo hlaw (mE₀' ω) (mE₁' ω) hle1 hb hb₀
      (fun θ hθ => hearly (E₀ ω) (mE₀' ω) (hE₀1 ω) (fun n n' hn => by
        simp only [hE₀]; rw [fresh_before _ T₀ n n' hn]) θ hθ) u ε
    refine (add_le_add h2 le_rfl).trans (le_of_eq ?_)
    ring
  simp_rw [φ.detect_eq]
  rw [Decision.average]
  refine (lintegral_mono key).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
    lintegral_add_right _ (by fun_prop), lintegral_add_right _ measurable_const,
    lintegral_add_left measurable_const, lintegral_const_mul _ mI₀, lintegral_const_mul _ mI₁, hlev₀]
  simp only [lintegral_const, measure_univ, mul_one]
  gcongr
  exact φ.level_le T₀

end AdaptiveSpike
