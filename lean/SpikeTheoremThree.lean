import SpikeNearby

/-! # Theorem 3: the price of an unknown strength -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

namespace AdaptiveSpike

/-- The largest probability, in the worst case over the strengths in `I` and over unit spikes, that a
sequential test raises an alarm by the deadline `τ l`. The tests use the same rule at every strength, and
their false alarm probability is at most `α`. -/
noncomputable def optimalSequential (d : ℕ) (I : Set ℝ) (τ : ℝ → ℕ) (α : ℝ) : ℝ≥0∞ :=
  ⨆ (A : Algorithm d) (φ : Monitor A) (_ : φ.falseAlarm ≤ ENNReal.ofReal α),
    ⨅ (l : ℝ) (_ : l ∈ I) (v : Vec d) (_ : ‖v‖ = 1), φ.detect (τ l) l v

/-- The same quantity on average over a uniform spike. -/
noncomputable def optimalSequentialAverage (d : ℕ) (I : Set ℝ) (τ : ℝ → ℕ) (α : ℝ) : ℝ≥0∞ :=
  ⨆ (A : Algorithm d) (φ : Monitor A) (_ : φ.falseAlarm ≤ ENNReal.ofReal α),
    ⨅ (l : ℝ) (_ : l ∈ I), ∫⁻ v, φ.detect (τ l) l v ∂(sphereLaw (Vec d))

variable {d : ℕ}

lemma Monitor.detect_mono {A : Algorithm d} (φ : Monitor A) {T T' : ℕ} (h : T ≤ T') (l : ℝ) (v : Vec d) :
    φ.detect T l v ≤ φ.detect T' l v :=
  measure_mono fun _ ⟨t, ht, h1⟩ => ⟨t, ht.trans h, h1⟩

lemma Monitor.inf_le_average {A : Algorithm d} (φ : Monitor A) (hd : 0 < d) (T : ℕ) (l : ℝ) :
    ⨅ (v : Vec d) (_ : ‖v‖ = 1), φ.detect T l v ≤ ∫⁻ v, φ.detect T l v ∂(sphereLaw (Vec d)) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  calc ⨅ (v : Vec d) (_ : ‖v‖ = 1), φ.detect T l v
      = ∫⁻ _, (⨅ (v : Vec d) (_ : ‖v‖ = 1), φ.detect T l v) ∂(sphereLaw (Vec d)) := by simp
    _ ≤ _ := by
      refine lintegral_mono_ae ?_
      filter_upwards [sphereLaw_norm (E := Vec d)] with v hv
      exact iInf₂_le v hv

lemma sequential_le_average (hd : 0 < d) (I : Set ℝ) (τ : ℝ → ℕ) (α : ℝ) :
    optimalSequential d I τ α ≤ optimalSequentialAverage d I τ α :=
  iSup_mono fun _ => iSup_mono fun φ => iSup_mono fun _ => iInf_mono fun l => iInf_mono fun _ =>
    φ.inf_le_average hd (τ l) l

lemma le_optimal {I : Set ℝ} {τ : ℝ → ℕ} {α : ℝ} {A : Algorithm d} (φ : Monitor A)
    (hφ : φ.falseAlarm ≤ ENNReal.ofReal α) {c : ℝ≥0∞}
    (h : ∀ l ∈ I, ∀ v : Vec d, ‖v‖ = 1 → c ≤ φ.detect (τ l) l v) : c ≤ optimalSequential d I τ α := by
  refine le_trans ?_ (le_iSup_of_le A (le_iSup_of_le φ (le_iSup_of_le hφ le_rfl)))
  exact le_iInf fun l => le_iInf fun hl => le_iInf fun v => le_iInf fun hv => h l hl v hv

/-- A later deadline helps. -/
lemma average_mono {I : Set ℝ} {τ τ' : ℝ → ℕ} (h : ∀ l ∈ I, τ l ≤ τ' l) (α : ℝ) :
    optimalSequentialAverage d I τ α ≤ optimalSequentialAverage d I τ' α :=
  iSup_mono fun _ => iSup_mono fun φ => iSup_mono fun _ => iInf_mono fun l => iInf_mono fun hl =>
    lintegral_mono fun v => φ.detect_mono (h l hl) l v

/-- Convergence from bounds with a real error. -/
lemma tendsto_of_bounds {f : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (hL : L ≠ ∞)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, L ≤ f d + ENNReal.ofReal ε ∧ f d ≤ L + ENNReal.ofReal ε) :
    Tendsto f atTop (𝓝 L) := by
  refine (ENNReal.tendsto_nhds hL).2 fun ε hε => ?_
  have h1 : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have h2 : 0 < (min ε 1).toReal := ENNReal.toReal_pos (lt_min hε one_pos).ne' h1
  filter_upwards [h _ h2] with d ⟨h3, h4⟩
  rw [ENNReal.ofReal_toReal h1] at h3 h4
  exact ⟨tsub_le_iff_right.2 (h3.trans (by gcongr; exact min_le_left _ _)),
    h4.trans (by gcongr; exact min_le_left _ _)⟩

lemma sequentialPower_nonneg {s α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) : 0 ≤ sequentialPower s α :=
  add_nonneg hα (mul_nonneg (by linarith) measureReal_nonneg)

section Theorem

variable {p q s α : ℝ} (hp : 1 < p) (hpq : p < q) (hs : 0 < s) (hα : 0 < α) (hα1 : α < 1)
include hp hpq hs hα hα1

lemma average_upper {ε : ℝ} (hε : 0 < ε) : ∀ᶠ d : ℕ in atTop,
    optimalSequentialAverage d (Set.Icc p q) (fun l => dueDate s l d) α
      ≤ ENNReal.ofReal (sequentialPower s α) + ENNReal.ofReal ε := by
  obtain ⟨D, hD⟩ := sequential_upper hp hpq hs hα.le hα1.le hε
  filter_upwards [eventually_ge_atTop D] with d hd
  refine iSup_le fun A => iSup_le fun φ => iSup_le fun hφ => ?_
  obtain ⟨l, hl, h1⟩ := hD d hd A φ hφ
  rw [← ENNReal.ofReal_add (sequentialPower_nonneg hα.le hα1.le) hε.le]
  exact (iInf₂_le l hl).trans h1

lemma worst_lower {ε : ℝ} (hε : 0 < ε) : ∀ᶠ d : ℕ in atTop, ENNReal.ofReal (sequentialPower s α)
      ≤ optimalSequential d (Set.Icc p q) (fun l => dueDate s l d) α + ENNReal.ofReal ε := by
  obtain ⟨φ, h1, h2⟩ := sequential_attained hp hpq.le hα hα1
  obtain ⟨D, hD⟩ := h2 s hs ε hε
  filter_upwards [eventually_ge_atTop D] with d hd
  refine tsub_le_iff_right.1 (le_optimal (φ d) (h1 d) fun l hl v hv => ?_)
  exact tsub_le_iff_right.2 (hD d hd l hl v hv)

/-- **Theorem 3.** For a compact interval of strengths above the threshold and the deadlines at which the
signal reaches `s √(2 log log d)`, the optimal probability of detection by the deadline converges to
`α + (1 - α) P(s G² > 1)`, both in the worst case over unit spikes and on average over a uniform spike. -/
theorem sequential_power :
    Tendsto (fun d => optimalSequential d (Set.Icc p q) (fun l => dueDate s l d) α) atTop
        (𝓝 (ENNReal.ofReal (sequentialPower s α))) ∧
      Tendsto (fun d => optimalSequentialAverage d (Set.Icc p q) (fun l => dueDate s l d) α) atTop
        (𝓝 (ENNReal.ofReal (sequentialPower s α))) := by
  constructor <;> refine tendsto_of_bounds ENNReal.ofReal_ne_top fun ε hε => ?_ <;>
    filter_upwards [average_upper hp hpq hs hα hα1 hε, worst_lower hp hpq hs hα hα1 hε,
      eventually_gt_atTop 0] with d h1 h2 hd
  · exact ⟨h2, (sequential_le_average hd _ _ _).trans h1⟩
  · refine ⟨h2.trans ?_, h1⟩
    gcongr
    exact sequential_le_average hd _ _ _

end Theorem

/-- **Theorem 3, one test for every deadline.** One family of sequential tests based on the residuals of
the Lanczos products attains the limit of Theorem 3 for every `s > 0`. -/
theorem sequential_one_test {p q α : ℝ} (hp : 1 < p) (hpq : p < q) (hα : 0 < α) (hα1 : α < 1) :
    ∃ φ : ∀ d, Monitor (lanczosCoin d), (∀ d, (φ d).falseAlarm ≤ ENNReal.ofReal α) ∧
      ∀ s : ℝ, 0 < s → Tendsto (fun d => ⨅ (l : ℝ) (_ : l ∈ Set.Icc p q) (v : Vec d) (_ : ‖v‖ = 1),
        (φ d).detect (dueDate s l d) l v) atTop (𝓝 (ENNReal.ofReal (sequentialPower s α))) := by
  obtain ⟨φ, h1, h2⟩ := sequential_attained hp hpq.le hα hα1
  refine ⟨φ, h1, fun s hs => tendsto_of_bounds ENNReal.ofReal_ne_top fun ε hε => ?_⟩
  obtain ⟨D, hD⟩ := h2 s hs ε hε
  filter_upwards [eventually_ge_atTop D, average_upper hp hpq hs hα hα1 hε, eventually_gt_atTop 0]
    with d hd h3 hd0
  constructor
  · refine tsub_le_iff_right.1 ?_
    exact le_iInf fun l => le_iInf fun hl => le_iInf fun v => le_iInf fun hv =>
      tsub_le_iff_right.2 (hD d hd l hl v hv)
  · refine le_trans ?_ ((sequential_le_average hd0 _ _ _).trans h3)
    exact le_iSup_of_le (lanczosCoin d) (le_iSup_of_le (φ d) (le_iSup_of_le (h1 d) le_rfl))

/-- **The deadline.** Uniformly over the interval of strengths,
`t_s(l) = log d / (4 log l) + log log log d / (4 log l) + O(1)`. -/
theorem dueDate_expansion {p q s : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hs : 0 < s) :
    ∃ C : ℝ, ∀ᶠ d : ℕ in atTop, ∀ l ∈ Set.Icc p q,
      |(dueDate s l d : ℝ) - (Real.log d / (4 * Real.log l)
        + Real.log (Real.log (Real.log d)) / (4 * Real.log l))| ≤ C := by
  have hlp : 0 < Real.log p := Real.log_pos hp
  have hq0 : 0 < q := by linarith
  set C₁ := |Real.log (2 * (1 - 1 / p ^ 2) ^ 3)| + 1 with hC₁
  set C₂ := |Real.log s| + 1 + |Real.log (q ^ 2)| with hC₂
  refine ⟨(C₁ + C₂) / (2 * Real.log p), ?_⟩
  filter_upwards [due_signal q hp hs, tendsto_loglog.eventually_ge_atTop 1] with d ⟨hd, hb, h1⟩ hL l hl
  obtain ⟨h2, h3, -⟩ := h1 l hl
  have hl1 : 1 < l := hp.trans_le hl.1
  have hll : 0 < Real.log l := Real.log_pos hl1
  have hlpl : Real.log p ≤ Real.log l := Real.log_le_log (by linarith) hl.1
  have h4 := log_signal hl1 hd (dueDate s l d)
  have h5 := abs_le.1 (log_const hp hl.1)
  have hB : 0 < bar d := Real.sqrt_pos.2 (by linarith)
  have h6 : Real.log (bar d) = (Real.log 2 + Real.log (Real.log (Real.log d))) / 2 := by
    rw [bar, Real.log_sqrt (by linarith), Real.log_mul two_ne_zero (by linarith)]
  have h7 := Real.log_le_log (by positivity) h2
  have h8 := Real.log_le_log (by linarith) h3
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hs.ne' hB.ne', h6] at h8
  rw [Real.log_mul hs.ne' hB.ne', h6] at h7
  have h9 := Real.log_pos one_lt_two
  have h10 := Real.log_two_lt_d9
  set σ := Real.log (signal l d (dueDate s l d)) with hσ
  set r := Real.log (2 * (1 - 1 / l ^ 2) ^ 3) with hr
  set y := Real.log (Real.log (Real.log (d : ℝ))) with hy
  have h11 : |r / 2 + (σ - y / 2)| ≤ C₁ + C₂ := by
    have a1 := abs_nonneg (Real.log (2 * (1 - 1 / p ^ 2) ^ 3))
    rw [abs_le, hC₁, hC₂]
    constructor
    · linarith [neg_abs_le (Real.log s), abs_nonneg (Real.log (q ^ 2)), h5.1]
    · linarith [le_abs_self (Real.log s), le_abs_self (Real.log (q ^ 2)), h5.2]
  have h12 : (dueDate s l d : ℝ) - (Real.log d / (4 * Real.log l) + y / (4 * Real.log l))
      = (r / 2 + (σ - y / 2)) / (2 * Real.log l) := by
    field_simp
    linarith
  rw [h12, abs_div, abs_of_pos (show 0 < 2 * Real.log l by positivity)]
  gcongr

/-- Changing `s` moves the deadlines by a bounded number of products. -/
lemma due_shift {p : ℝ} (q : ℝ) {s s' : ℝ} (hp : 1 < p) (hs' : 0 < s') :
    ∃ N : ℕ, ∀ᶠ d : ℕ in atTop, ∀ l ∈ Set.Icc p q, dueDate s l d ≤ dueDate s' l d + N := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (s / s') (one_lt_pow₀ hp two_ne_zero)
  refine ⟨N, ?_⟩
  filter_upwards [due_signal q hp hs'] with d ⟨hd, hb, h1⟩ l hl
  obtain ⟨h2, -, -⟩ := h1 l hl
  refine Nat.sInf_le ?_
  have h3 : signal l d (dueDate s' l d + N) = (l ^ 2) ^ N * signal l d (dueDate s' l d) := by
    rw [signal, signal, pow_add]; ring
  have h4 : (p ^ 2) ^ N ≤ (l ^ 2) ^ N := by
    have : p ≤ l := hl.1
    gcongr
  have h5 : 0 ≤ bar d := Real.sqrt_nonneg _
  rw [div_lt_iff₀ hs'] at hN
  have h6 : s * bar d ≤ signal l d (dueDate s' l d + N) := by
    rw [h3]
    calc s * bar d ≤ (p ^ 2) ^ N * s' * bar d := by gcongr
      _ = (p ^ 2) ^ N * (s' * bar d) := by ring
      _ ≤ _ := by gcongr
  exact h6

lemma power_small {α : ℝ} (hα : 0 ≤ α) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ sequentialPower s α ≤ α + ε := by
  obtain ⟨M, hM, h1⟩ := exists_tail hε
  refine ⟨1 / (M + 1) ^ 2, by positivity, ?_⟩
  have h2 : (gaussianReal 0 1).real {t : ℝ | 1 < 1 / (M + 1) ^ 2 * t ^ 2} ≤ ε := by
    refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
    refine (measure_mono fun t ht => ?_).trans ((gauss_tail hM).trans (ENNReal.ofReal_le_ofReal h1))
    have h3 : 1 < 1 / (M + 1) ^ 2 * t ^ 2 := ht
    rw [one_div_mul_eq_div, one_lt_div (by positivity), ← sq_abs t] at h3
    have h4 : M + 1 < |t| := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) h3
    have h5 : M < |t| := by linarith
    exact h5
  have h3 := measureReal_nonneg (μ := gaussianReal 0 1) (s := {t : ℝ | 1 < 1 / (M + 1) ^ 2 * t ^ 2})
  rw [sequentialPower]
  nlinarith

lemma power_large {α : ℝ} (hα : 0 ≤ α) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ 1 - ε ≤ sequentialPower s α := by
  refine ⟨(4 / ε) ^ 2, by positivity, ?_⟩
  set A := {t : ℝ | 1 < (4 / ε) ^ 2 * t ^ 2} with hA
  have mA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have h1 : (gaussianReal 0 1).real Aᶜ ≤ ε := by
    refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
    refine (measure_mono (t := Set.Ico (-(ε / 2)) (ε / 2)) fun t ht => ?_).trans
      ((gauss_interval_le _ _).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    have h2 : (4 / ε) ^ 2 * t ^ 2 ≤ 1 := not_lt.1 ht
    have h3 : |4 / ε * t| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, mul_pow]; exact h2
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 / ε), div_mul_eq_mul_div, div_le_one hε] at h3
    have h4 := abs_le.1 (by linarith : |t| ≤ ε / 4)
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  rw [probReal_compl_eq_one_sub mA] at h1
  have h2 : (gaussianReal 0 1).real A ≤ 1 := measureReal_le_one
  rw [sequentialPower, ← hA]
  nlinarith

/-- The test that uses only its coin. -/
noncomputable def coinMonitor (c : ℝ) (d : ℕ) : Monitor (lanczosCoin d) where
  alarm t := if t = 0 then {x | c ≤ coinNormal d x} else ∅
  meas t := by
    split_ifs
    · exact measurableSet_le measurable_const (measurable_coinNormal d)
    · exact MeasurableSet.empty

section Shifted

variable {p q s α : ℝ} (hp : 1 < p) (hpq : p < q) (hs : 0 < s) (hα : 0 < α) (hα1 : α < 1) {m : ℕ → ℕ}
  (hm : Tendsto m atTop atTop)
include hp hpq hs hα hα1 hm

/-- **Earlier deadlines.** Subtracting a diverging number of products from the deadlines leaves only the
power `α` of a test without data. -/
theorem sequential_early :
    Tendsto (fun d => optimalSequential d (Set.Icc p q) (fun l => dueDate s l d - m d) α) atTop
      (𝓝 (ENNReal.ofReal α)) := by
  refine tendsto_of_bounds ENNReal.ofReal_ne_top fun ε hε => ?_
  obtain ⟨s', hs', h1⟩ := power_small hα.le (half_pos hε)
  obtain ⟨N, hN⟩ := due_shift (s := s) q hp hs'
  obtain ⟨c, hc⟩ := exists_threshold hα hα1
  filter_upwards [hN, hm.eventually_ge_atTop N, average_upper hp hpq hs' hα hα1 (half_pos hε),
    eventually_gt_atTop 0] with d h2 h3 h4 hd
  constructor
  · refine le_add_right (le_optimal (coinMonitor c d) ?_ fun l _ v _ => ?_)
    · rw [← hc, ← coin_event 0 hd c]
      refine measure_mono ?_
      rintro x ⟨t, ht⟩
      by_cases h0 : t = 0
      · subst h0
        simp only [coinMonitor, if_pos] at ht
        exact ht
      · simp only [coinMonitor, if_neg h0] at ht
        exact ht.elim
    · rw [← hc, ← coin_event 0 hd c]
      refine measure_mono fun x hx => ⟨0, Nat.zero_le _, ?_⟩
      simp only [coinMonitor, if_pos]
      exact hx
  · refine (sequential_le_average hd _ _ _).trans ((average_mono (τ' := fun l => dueDate s' l d)
      (fun l hl => ?_) α).trans (h4.trans ?_))
    · have := h2 l hl
      omega
    · rw [← ENNReal.ofReal_add (sequentialPower_nonneg hα.le hα1.le) (by positivity),
        ← ENNReal.ofReal_add hα.le hε.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Later deadlines.** Adding a diverging number of products to the deadlines gives power tending to
one. -/
theorem sequential_late :
    Tendsto (fun d => optimalSequential d (Set.Icc p q) (fun l => dueDate s l d + m d) α) atTop
      (𝓝 1) := by
  refine tendsto_of_bounds ENNReal.one_ne_top fun ε hε => ?_
  obtain ⟨s', hs', h1⟩ := power_large hα.le (half_pos hε)
  obtain ⟨N, hN⟩ := due_shift (s := s') q hp hs
  obtain ⟨φ, h5, h6⟩ := sequential_attained hp hpq.le hα hα1
  obtain ⟨D, hD⟩ := h6 s' hs' (ε / 2) (half_pos hε)
  filter_upwards [hN, hm.eventually_ge_atTop N, eventually_ge_atTop D, eventually_gt_atTop 0]
    with d h2 h3 hd hd0
  constructor
  · refine tsub_le_iff_right.1 (le_optimal (φ d) (h5 d) fun l hl v hv => tsub_le_iff_right.2 ?_)
    have h7 : dueDate s' l d ≤ dueDate s l d + m d := (h2 l hl).trans (by omega)
    calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (sequentialPower s' α + ε / 2) := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (sequentialPower s' α) + ENNReal.ofReal (ε / 2) :=
          ENNReal.ofReal_add (sequentialPower_nonneg hα.le hα1.le) (by positivity)
      _ ≤ (φ d).detect (dueDate s' l d) l v + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          gcongr
          exact hD d hd l hl v hv
      _ ≤ _ := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
          gcongr
          exact (φ d).detect_mono h7 l v
  · refine le_add_right (iSup_le fun A => iSup_le fun ψ => iSup_le fun _ => ?_)
    have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
      rw [finrank_euclideanSpace_fin]; exact hd0)
    obtain ⟨v, hv⟩ := exists_norm_eq (Vec d) zero_le_one
    exact (iInf₂_le p ⟨le_rfl, hpq.le⟩).trans ((iInf₂_le v hv).trans prob_le_one)

end Shifted

end AdaptiveSpike
