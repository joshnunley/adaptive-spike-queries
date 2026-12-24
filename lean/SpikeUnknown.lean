import SpikeClock

/-! # Theorem 3, upper bound: no sequential test avoids the price of the unknown strength -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

namespace AdaptiveSpike

/-- Among disjoint windows, one has a small probability. -/
lemma rare_date (P : ℕ → ℝ≥0∞) {α : ℝ≥0∞} (hP : ∀ i, P i ≤ α) {n : ℕ} (hn : 0 < n) :
    ∃ i < n, P (i + 1) ≤ P i + α / n := by
  by_contra! h
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ∀ i ≤ n, i * (α / n) ≤ P i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      refine le_trans ?_ (h i (by omega)).le
      push_cast
      rw [add_mul, one_mul]
      gcongr
      exact ih (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 := h m (by omega)
  have h3 : α ≤ P m + α / (m + 1 : ℕ) := by
    calc α = (m + 1 : ℕ) * (α / (m + 1 : ℕ)) := by
          rw [ENNReal.mul_div_cancel hn0 (ENNReal.natCast_ne_top _)]
      _ = m * (α / (m + 1 : ℕ)) + α / (m + 1 : ℕ) := by push_cast; ring
      _ ≤ _ := by gcongr; exact h1 m (by omega)
  exact absurd (hP (m + 1)) (not_le.2 (h3.trans_lt h2))

/-- The date at which the signal of strength `l` reaches `G`, as a real number. -/
noncomputable def crossing (G : ℝ) (d : ℕ) (l : ℝ) : ℝ :=
  (Real.log G + Real.log d / 2 + Real.log (2 * (1 - 1 / l ^ 2) ^ 3) / 2) / (2 * Real.log l)

lemma crossing_signal {G l : ℝ} {d T : ℕ} (hG : 0 < G) (hd : 0 < d) (hl : 1 < l)
    (h : crossing G d l = T) : signal l d T = G := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 < Real.log l := Real.log_pos hl
  have h1 : 1 / l ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ hl two_ne_zero
  have h2 : 0 < 2 * (1 - 1 / l ^ 2) ^ 3 := by
    have : 0 < 1 - 1 / l ^ 2 := by linarith
    positivity
  rw [crossing, div_eq_iff (by positivity)] at h
  have h3 : √(2 * d * (1 - 1 / l ^ 2) ^ 3)
      = Real.exp (Real.log d / 2 + Real.log (2 * (1 - 1 / l ^ 2) ^ 3) / 2) := by
    have h4 : 2 * d * (1 - 1 / l ^ 2) ^ 3
        = Real.exp (Real.log d / 2 + Real.log (2 * (1 - 1 / l ^ 2) ^ 3) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (Real.log d / 2
        + Real.log (2 * (1 - 1 / l ^ 2) ^ 3) / 2)
        = Real.log d + Real.log (2 * (1 - 1 / l ^ 2) ^ 3) by push_cast; ring, Real.exp_add,
        Real.exp_log hdr, Real.exp_log h2]
      ring
    rw [h4, Real.sqrt_sq (Real.exp_pos _).le]
  have h4 : (l ^ 2) ^ T = Real.exp (T * (2 * Real.log l)) := by
    rw [← pow_mul, ← Real.exp_log (by linarith : 0 < l), ← Real.exp_nat_mul, Real.log_exp]
    congr 1; push_cast; ring
  rw [signal, h3, h4, ← h, ← Real.exp_sub]
  rw [show Real.log G + Real.log d / 2 + Real.log (2 * (1 - 1 / l ^ 2) ^ 3) / 2
    - (Real.log d / 2 + Real.log (2 * (1 - 1 / l ^ 2) ^ 3) / 2) = Real.log G by ring, Real.exp_log hG]

lemma continuousOn_crossing (G : ℝ) (d : ℕ) {p q : ℝ} (hp : 1 < p) :
    ContinuousOn (crossing G d) (Set.Icc p q) := by
  have h1 : ∀ l ∈ Set.Icc p q, 1 < l := fun l hl => hp.trans_le hl.1
  unfold crossing
  refine ContinuousOn.div ?_ ?_ ?_
  · refine continuousOn_const.add (ContinuousOn.div_const (ContinuousOn.log ?_ ?_) _)
    · refine continuousOn_const.mul ((continuousOn_const.sub ?_).pow 3)
      exact continuousOn_const.div (by fun_prop) fun l hl => by have := h1 l hl; positivity
    · intro l hl
      have h2 := h1 l hl
      have h3 : 1 / l ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ h2 two_ne_zero
      have : 0 < 1 - 1 / l ^ 2 := by linarith
      positivity
  · exact continuousOn_const.mul (Real.continuousOn_log.mono fun l hl => by
      have := h1 l hl; simp; linarith)
  · intro l hl
    have := Real.log_pos (h1 l hl)
    positivity

/-- **Matching dates.** On an interval of strengths, the signal reaches `s * u_d` at many separated
dates. -/
lemma spread {p q s : ℝ} (hp : 1 < p) (hpq : p < q) (hs : 0 < s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ d : ℕ in atTop, ∃ k m n : ℕ, 0 < n ∧ Real.log (Real.log d) ≤ m ∧
      m ≤ Real.log (Real.log d) + 1 ∧ κ * Real.log d ≤ n * (Real.log (Real.log d) + 1) ∧
      ∀ i < n, ∃ l ∈ Set.Icc p q, signal l d (k + (i + 1) * m) = s * bar d := by
  have hlp : 0 < Real.log p := Real.log_pos hp
  have hlpq : Real.log p < Real.log q := Real.log_lt_log (by linarith) hpq
  have hlq : 0 < Real.log q := hlp.trans hlpq
  set Δ := 1 / (2 * Real.log p) - 1 / (2 * Real.log q) with hΔ
  have hΔ0 : 0 < Δ := by
    rw [hΔ, sub_pos]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  set r : ℝ → ℝ := fun l => Real.log (2 * (1 - 1 / l ^ 2) ^ 3) / 2 with hr
  set C := r p / (2 * Real.log p) - r q / (2 * Real.log q) with hC
  refine ⟨Δ / 8, by positivity, ?_⟩
  have e1 := tendsto_logd.eventually_ge_atTop (-(4 * C) / Δ)
  have e2 := tendsto_logd.eventually_ge_atTop (-(2 * r q))
  have e3 := (tendsto_bar.const_mul_atTop hs).eventually_ge_atTop 1
  have e4 := tendsto_loglog.eventually_ge_atTop 1
  have e5 : ∀ᶠ d : ℕ in atTop, Real.log (Real.log d) + 2 ≤ Δ / 8 * Real.log d := by
    have h1 := Real.isLittleO_log_id_atTop.def (show 0 < Δ / 16 by positivity)
    filter_upwards [tendsto_logd.eventually h1, tendsto_logd.eventually_ge_atTop (32 / Δ)] with d h2 h3
    have h4 : 0 < Real.log d := lt_of_lt_of_le (by positivity) h3
    rw [Real.norm_eq_abs, id, Real.norm_of_nonneg h4.le] at h2
    rw [div_le_iff₀ hΔ0] at h3
    linarith [le_abs_self (Real.log (Real.log d))]
  filter_upwards [e1, e2, e3, e4, e5, eventually_gt_atTop 0] with d h1 h2 h3 h4 h5 hd
  set x := Real.log (d : ℝ) with hx
  set L := Real.log x with hL
  set f := crossing (s * bar d) d with hf
  have hG : 0 ≤ Real.log (s * bar d) := Real.log_nonneg h3
  have hx0 : 0 < x := by nlinarith
  have hfl : ∀ l, f l = (Real.log (s * bar d) + x / 2) / (2 * Real.log l) + r l / (2 * Real.log l) :=
    fun l => by rw [hf, crossing, add_div]
  have hgap : f q + Δ * x / 4 ≤ f p := by
    have h6 : f p - f q = (Real.log (s * bar d) + x / 2) * Δ + C := by
      rw [hfl, hfl, hΔ, hC]; ring
    have h7 : x / 2 * Δ ≤ (Real.log (s * bar d) + x / 2) * Δ := by gcongr; linarith
    rw [div_le_iff₀ hΔ0] at h1
    linarith
  have hfq : 0 ≤ f q := by
    rw [hfl, ← add_div]
    exact div_nonneg (by linarith) (by positivity)
  have hm1 : L ≤ ⌈L⌉₊ := Nat.le_ceil L
  have hm2 : (⌈L⌉₊ : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hm0 : (0 : ℝ) < ⌈L⌉₊ := by linarith
  have hk1 := Nat.le_ceil (f q)
  have hk2 := (Nat.ceil_lt_add_one hfq).le
  have hnn : 0 ≤ (Δ * x / 4 - 1) / ⌈L⌉₊ := div_nonneg (by linarith) hm0.le
  have hn1 := Nat.floor_le hnn
  have hn2 := Nat.lt_floor_add_one ((Δ * x / 4 - 1) / ⌈L⌉₊)
  rw [le_div_iff₀ hm0] at hn1
  rw [div_lt_iff₀ hm0] at hn2
  set n := ⌊(Δ * x / 4 - 1) / ⌈L⌉₊⌋₊ with hn
  have hn3 : Δ / 8 * x ≤ n * (L + 1) := by
    have h6 : (n : ℝ) * ⌈L⌉₊ ≤ n * (L + 1) := by gcongr
    linarith
  refine ⟨⌈f q⌉₊, ⌈L⌉₊, n, ?_, hm1, hm2, hn3, fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos n with h6 | h6
    · rw [h6] at hn3
      have : 0 < Δ / 8 * x := by positivity
      simp at hn3; linarith
    · exact h6
  · have h6 : ((⌈f q⌉₊ + (i + 1) * ⌈L⌉₊ : ℕ) : ℝ) ∈ Set.Icc (f q) (f p) := by
      have h7 : ((i : ℝ) + 1) * ⌈L⌉₊ ≤ n * ⌈L⌉₊ := by
        gcongr
        exact_mod_cast hi
      have h8 : 0 ≤ ((i : ℝ) + 1) * ⌈L⌉₊ := by positivity
      push_cast
      constructor <;> linarith
    obtain ⟨l, hl, h7⟩ := intermediate_value_Icc' hpq.le (continuousOn_crossing (s * bar d) d hp) h6
    exact ⟨l, hl, crossing_signal (by linarith) hd (hp.trans_le hl.1) h7⟩

/-- The limit in Theorem 3. -/
noncomputable def sequentialPower (s α : ℝ) : ℝ :=
  α + (1 - α) * (gaussianReal 0 1).real {t | 1 < s * t ^ 2}

lemma dueDate_eq {s l : ℝ} {d T : ℕ} (hl : 1 < l ^ 2) (hd : 0 < d) (h : signal l d T = s * bar d) :
    dueDate s l d = T := by
  have h1 : ∀ t, s * bar d ≤ signal l d t ↔ T ≤ t := fun t => by
    rw [← h]
    constructor
    · intro h2
      by_contra h3
      have h4 : signal l d t < signal l d T := by
        have hT : (l ^ 2) ^ t < (l ^ 2) ^ T := pow_lt_pow_right₀ hl (not_le.1 h3)
        have h5 := signal_pos (T := T) hl hd
        unfold signal at h5 ⊢
        have h6 : 0 < √(2 * d * (1 - 1 / l ^ 2) ^ 3) := by
          by_contra h7
          have h8 : √(2 * d * (1 - 1 / l ^ 2) ^ 3) = 0 := le_antisymm (not_lt.1 h7) (Real.sqrt_nonneg _)
          rw [h8, div_zero] at h5
          exact lt_irrefl _ h5
        gcongr
      linarith
    · exact fun h2 => signal_mono hl h2
  unfold dueDate
  simp_rw [h1]
  have h2 : T ∈ {t : ℕ | T ≤ t} := le_refl T
  exact le_antisymm (Nat.sInf_le h2) (le_csInf ⟨T, h2⟩ fun t ht => ht)

/-- The numerical conditions for the upper bound, for one dimension. -/
structure Clock (p q s κ ε δ M : ℝ) (α : ℝ) (d : ℕ) : Prop where
  d0 : 0 < d
  x0 : 0 < Real.log d
  L1 : 1 ≤ Real.log (Real.log d)
  b1 : 1 ≤ s * bar d
  early : 2 * s * (Real.log (Real.log d) + 1) ^ 2 * Real.exp (-(2 * Real.log p) * Real.log (Real.log d)) ≤ ε
  late : α / κ * (Real.log (Real.log d) + 1) ^ 2
    * Real.exp (-(1 - (1 - δ / 2) ^ 2) * Real.log (Real.log d)) ≤ ε
  tail : tailProb (δ * bar d / 2) ≤ ENNReal.ofReal ε
  rate1 : 4000 * cst (p ^ 2) q ^ 12 * Real.exp (0 * Real.log (Real.log d)) ≤ ε / 4 * scale d
  rate2 : 11 * Real.exp (M ^ 4 * s ^ 2 * Real.log (Real.log d)) ≤ ε / 4 * scale d
  room : (1 + 1 / (p ^ 2 - 1)) ^ 2 * Real.exp (2 * Real.log q)
    * Real.exp (2 * Real.log q * Real.log (Real.log d)) ≤ 1 / 2 * scale d
  wide : 8 * s * Real.exp (2 * Real.log (Real.log d)) ≤ 1 * scale d
  y1 : 1 ≤ scale d
  windows : ∀ l, 0 < l → p ^ 2 ≤ l ^ 2 → l ≤ q → ∀ T,
      scale d ^ 80 < (l ^ 2) ^ T → 2 * signal l d T ≤ scale d → Window (p ^ 2) q l d T

lemma clock_large {p q s κ ε δ : ℝ} (M α : ℝ) (hp : 1 < p) (hs : 0 < s) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) : ∀ᶠ d : ℕ in atTop, Clock p q s κ ε δ M α d := by
  have hlp : 0 < Real.log p := Real.log_pos hp
  have hδ2 : 0 < 1 - (1 - δ / 2) ^ 2 := by nlinarith
  obtain ⟨C, hC⟩ := tailProb_small hε
  obtain ⟨D, hD⟩ := window_wide q (one_lt_pow₀ hp two_ne_zero)
  filter_upwards [eventually_gt_atTop 0, tendsto_logd.eventually_gt_atTop 0,
    tendsto_loglog.eventually_ge_atTop 1, (tendsto_bar.const_mul_atTop hs).eventually_ge_atTop 1,
    loglog_decay (show 0 < 2 * Real.log p by positivity) (2 * s) hε, loglog_decay hδ2 (α / κ) hε,
    tendsto_bar.eventually_ge_atTop (2 * C / δ),
    log_small 0 (4000 * cst (p ^ 2) q ^ 12) (show 0 < ε / 4 by positivity),
    log_small (M ^ 4 * s ^ 2) 11 (show 0 < ε / 4 by positivity),
    log_small (2 * Real.log q) ((1 + 1 / (p ^ 2 - 1)) ^ 2 * Real.exp (2 * Real.log q)) one_half_pos,
    log_small 2 (8 * s) one_pos, tendsto_scale.eventually_ge_atTop 1, eventually_ge_atTop D]
    with d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  refine ⟨h1, h2, h3, h4, h5, h6, hC _ ?_, h8, h9, h10, h11, h12, (hD d h13).2⟩
  rw [div_le_iff₀ hδ] at h7
  linarith

lemma bar_sq {d : ℕ} (h : 1 ≤ Real.log (Real.log d)) : bar d ^ 2 = 2 * Real.log (Real.log d) :=
  Real.sq_sqrt (by linarith)

lemma bar_le {d : ℕ} (h : 1 ≤ Real.log (Real.log d)) : bar d ≤ 2 * (Real.log (Real.log d) + 1) ^ 2 := by
  have h1 := bar_sq h
  have h0 : 0 ≤ bar d := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (bar d - 1)]

section Date

variable {p q s κ ε δ M α : ℝ} {d : ℕ} (h : Clock p q s κ ε δ M α d) {l : ℝ} {T₀ m : ℕ}
include h

/-- The two dates of one window of alarms. -/
lemma Clock.dates (hp : 1 < p) (hs : 0 < s) (hl : l ∈ Set.Icc p q) (hm1 : Real.log (Real.log d) ≤ m)
    (hm2 : m ≤ Real.log (Real.log d) + 1) (hT : signal l d (T₀ + m) = s * bar d) :
    Window (p ^ 2) q l d (T₀ + m) ∧ Window (p ^ 2) q l d T₀ ∧ signal l d T₀ ≤ ε := by
  have h0 : 0 < l := by linarith [hl.1]
  have hl1 : 1 < l := hp.trans_le hl.1
  have hl2 : 1 < l ^ 2 := one_lt_pow₀ hl1 two_ne_zero
  have hpl : p ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by linarith) hl.1 2
  have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp two_ne_zero
  have hlp : 0 < Real.log p := Real.log_pos hp
  have hd := h.d0
  have hy1 := h.y1
  have hy0 : 0 < scale d := by linarith
  have hL := h.L1
  have hsig : signal l d (T₀ + m) = (l ^ 2) ^ m * signal l d T₀ := by
    rw [signal, signal, pow_add]; ring
  have hs0 := signal_pos (T := T₀) hl2 hd
  have hs1 := signal_pos (T := T₀ + m) hl2 hd
  have hpow : ∀ x : ℝ, 0 < x → (x ^ 2) ^ m = Real.exp (2 * Real.log x * m) := fun x hx => by
    rw [← pow_mul, ← Real.exp_log hx, ← Real.exp_nat_mul, Real.log_exp]
    congr 1; push_cast; ring
  have hmup : (l ^ 2) ^ m ≤ Real.exp (2 * Real.log q)
      * Real.exp (2 * Real.log q * Real.log (Real.log d)) := by
    have hlq : Real.log l ≤ Real.log q := Real.log_le_log h0 hl.2
    have hl0 : 0 < Real.log l := Real.log_pos hl1
    rw [hpow l h0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    calc 2 * Real.log l * m ≤ 2 * Real.log q * (Real.log (Real.log d) + 1) := by
          gcongr
          linarith
      _ = _ := by ring
  have hbig : scale d ^ 80 < (l ^ 2) ^ T₀ := by
    have h1 := signal_le_pow hp2 h0 hpl hl.2 hy1 hd (T₀ + m)
    rw [hT, pow_add] at h1
    set C := (1 + 1 / (p ^ 2 - 1)) ^ 2 with hC
    have hC0 : 0 ≤ C := by positivity
    have hz0 : 0 < (l ^ 2) ^ T₀ := by positivity
    have h2 : C * (l ^ 2) ^ m ≤ 1 / 2 * scale d := by
      refine le_trans ?_ h.room
      rw [mul_assoc]
      gcongr
    have h3 : scale d ^ 200 ≤ (l ^ 2) ^ T₀ * (1 / 2 * scale d) := by
      have h4 : 1 ≤ C * ((l ^ 2) ^ T₀ * (l ^ 2) ^ m / scale d ^ 200) := h.b1.trans h1
      rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul] at h4
      calc _ ≤ C * ((l ^ 2) ^ T₀ * (l ^ 2) ^ m) := h4
        _ = (l ^ 2) ^ T₀ * (C * (l ^ 2) ^ m) := by ring
        _ ≤ _ := by gcongr
    have h5 : scale d ^ 199 ≤ (l ^ 2) ^ T₀ * (1 / 2) := by
      have h6 : scale d ^ 199 * scale d ≤ (l ^ 2) ^ T₀ * (1 / 2) * scale d := by
        rw [← pow_succ]; linarith
      exact le_of_mul_le_mul_right h6 hy0
    have h6 : scale d ^ 80 ≤ scale d ^ 199 := pow_le_pow_right₀ hy1 (by norm_num)
    linarith
  have hmon := signal_mono (d := d) hl2 (Nat.le_add_right T₀ m)
  have hw : 2 * signal l d (T₀ + m) ≤ scale d := by
    have h1 : Real.log (Real.log d) + 1 ≤ Real.exp (Real.log (Real.log d)) := Real.add_one_le_exp _
    have h2 : (Real.log (Real.log d) + 1) ^ 2 ≤ Real.exp (2 * Real.log (Real.log d)) := by
      rw [show Real.exp (2 * Real.log (Real.log d)) = Real.exp (Real.log (Real.log d)) ^ 2 by
        rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (by linarith) h1 2
    have h3 := bar_le hL
    have h4 := h.wide
    rw [hT]
    calc 2 * (s * bar d) ≤ 2 * (s * (2 * Real.exp (2 * Real.log (Real.log d)))) := by
          gcongr; linarith
      _ ≤ _ := by
          have : 0 ≤ s * Real.exp (2 * Real.log (Real.log d)) := by positivity
          linarith
  refine ⟨h.windows l h0 hpl hl.2 _ ?_ hw, h.windows l h0 hpl hl.2 _ hbig (by linarith), ?_⟩
  · exact hbig.trans_le (pow_le_pow_right₀ hl2.le (Nat.le_add_right _ _))
  · refine le_trans ?_ h.early
    have h1 : signal l d T₀ = s * bar d * Real.exp (-(2 * Real.log l * m)) := by
      rw [← hT, hsig, hpow l h0, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp
    have h2 : 2 * Real.log p * Real.log (Real.log d) ≤ 2 * Real.log l * m := by
      have hlq : Real.log p ≤ Real.log l := Real.log_le_log (by linarith) hl.1
      gcongr
      linarith
    rw [h1]
    have h3 := bar_le hL
    calc _ ≤ s * (2 * (Real.log (Real.log d) + 1) ^ 2)
          * Real.exp (-(2 * Real.log p) * Real.log (Real.log d)) := by
          gcongr
          linarith
      _ = _ := by ring

lemma Clock.rate_le (hM : 2 * Real.exp (-M ^ 2 / 2) ≤ ε / 2) :
    rate (p ^ 2) q d (s * bar d) M ≤ ε := by
  have hy1 := h.y1
  have hy0 : 0 < scale d := by linarith
  have h1 := h.rate1
  have h2 := h.rate2
  rw [zero_mul, Real.exp_zero, mul_one] at h1
  have h3 : M ^ 4 * (s * bar d) ^ 2 / 2 = M ^ 4 * s ^ 2 * Real.log (Real.log d) := by
    rw [mul_pow, bar_sq h.L1]; ring
  rw [rate, h3]
  have h4 : 4000 * (cst (p ^ 2) q ^ 12 / scale d) ≤ ε / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hy0]; exact h1
  have h5 : 11 / scale d * Real.exp (M ^ 4 * s ^ 2 * Real.log (Real.log d)) ≤ ε / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hy0]; exact h2
  linarith

lemma Clock.late_le {n : ℕ} (hκ : 0 < κ) (hα : 0 ≤ α) (hn : 0 < n)
    (hκn : κ * Real.log d ≤ n * (Real.log (Real.log d) + 1)) :
    Real.exp (((1 - δ / 2) * bar d) ^ 2 / 2) * (α / n) ≤ ε := by
  refine le_trans ?_ h.late
  have hx := h.x0
  have hL := h.L1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set L := Real.log (Real.log d) with hLdef
  have hxL : Real.log d = Real.exp L := (Real.exp_log hx).symm
  have h1 : ((1 - δ / 2) * bar d) ^ 2 / 2 = (1 - δ / 2) ^ 2 * L := by
    rw [mul_pow, bar_sq hL]; ring
  have h2 : 1 / (n : ℝ) ≤ (L + 1) / (κ * Real.exp L) := by
    rw [div_le_div_iff₀ hn0 (by positivity), ← hxL]
    linarith
  have h3 : Real.exp (-(1 - (1 - δ / 2) ^ 2) * L) = Real.exp ((1 - δ / 2) ^ 2 * L) / Real.exp L := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [h1, h3]
  have h4 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith
  calc _ = Real.exp ((1 - δ / 2) ^ 2 * L) * α * (1 / n) := by ring
    _ ≤ Real.exp ((1 - δ / 2) ^ 2 * L) * α * ((L + 1) / (κ * Real.exp L)) := by gcongr
    _ = α / κ * (L + 1) * (Real.exp ((1 - δ / 2) ^ 2 * L) / Real.exp L) := by field_simp
    _ ≤ _ := by gcongr

end Date

/-- **Theorem 3, upper bound.** For every sequential test with false alarm probability at most `α`, some
strength in the interval has average detection probability at most `α + (1 - α) P(s G² > 1) + ε` by
the first date at which its signal reaches `s u_d`. -/
theorem sequential_upper {p q s α ε : ℝ} (hp : 1 < p) (hpq : p < q) (hs : 0 < s) (hα : 0 ≤ α)
    (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (A : Algorithm d) (φ : Monitor A), φ.falseAlarm ≤ ENNReal.ofReal α →
      ∃ l ∈ Set.Icc p q, ∫⁻ v, φ.detect (dueDate s l d) l v ∂(sphereLaw (Vec d))
        ≤ ENNReal.ofReal (sequentialPower s α + ε) := by
  obtain ⟨κ, hκ, h1⟩ := spread hp hpq hs
  obtain ⟨δ, hδ, hδ1, h2⟩ := boundary_small hs (show 0 < ε / 8 by positivity)
  obtain ⟨M, hM, h3⟩ := exists_tail (show 0 < ε / 8 / 2 by positivity)
  have h4 := clock_large (q := q) (κ := κ) M α hp hs (show 0 < ε / 8 by positivity) hδ hδ1
  obtain ⟨D, hD⟩ := eventually_atTop.1 (h1.and h4)
  refine ⟨D, fun d hd A φ hφ => ?_⟩
  obtain ⟨⟨k, m, n, hn, hm1, hm2, hκn, hdates⟩, hc⟩ := hD d hd
  obtain ⟨i, hi, hrare⟩ := rare_date (fun i => (φ.byDate (k + i * m)).level (k + i * m))
    (fun i => (φ.level_le _).trans hφ) hn
  obtain ⟨l, hl, hsig⟩ := hdates i hi
  have hT : k + (i + 1) * m = k + i * m + m := by ring
  simp only [hT] at hrare hsig
  have hl2 : 1 < l ^ 2 := one_lt_pow₀ (hp.trans_le hl.1) two_ne_zero
  refine ⟨l, hl, ?_⟩
  rw [dueDate_eq hl2 hc.d0 hsig]
  obtain ⟨w1, w2, w3⟩ := hc.dates hp hs hl hm1 hm2 hsig
  refine (detect_bound w1 w2 (Nat.le_add_right _ _) φ hrare (u := bar d) (ε := δ) hM).trans ?_
  have hbar : 0 < bar d := by
    have := hc.b1
    by_contra h
    nlinarith [not_lt.1 h]
  have hS : {t : ℝ | (1 - δ) * bar d < signal l d (k + i * m + m) * t ^ 2}
      = {t | 1 - δ < s * t ^ 2} := by
    ext t
    simp only [Set.mem_ofPred_eq, hsig]
    rw [show s * bar d * t ^ 2 = s * t ^ 2 * bar d by ring]
    exact mul_lt_mul_iff_left₀ hbar
  have mS : MeasurableSet {t : ℝ | 1 - δ < s * t ^ 2} := measurableSet_lt measurable_const (by fun_prop)
  rw [hS, hsig]
  have hlate := hc.late_le hκ hα hn hκn
  have hr := hc.rate_le (by linarith)
  set g := (gaussianReal 0 1).real {t | 1 - δ < s * t ^ 2} with hg
  have hg0 : 0 ≤ g := measureReal_nonneg
  have hg1 : g ≤ 1 := measureReal_le_one
  have e1 : gaussianReal 0 1 {t | 1 - δ < s * t ^ 2} = ENNReal.ofReal g :=
    (ofReal_measureReal (measure_ne_top _ _)).symm
  have e2 : gaussianReal 0 1 {t | 1 - δ < s * t ^ 2}ᶜ = ENNReal.ofReal (1 - g) := by
    rw [hg, ← probReal_compl_eq_one_sub mS]
    exact (ofReal_measureReal (measure_ne_top _ _)).symm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e3 : ENNReal.ofReal α / n = ENNReal.ofReal (α / n) := by
    rw [ENNReal.ofReal_div_of_pos hn0, ENNReal.ofReal_natCast]
  have h5 : g ≤ (gaussianReal 0 1).real {t | 1 < s * t ^ 2} + ε / 8 := by
    refine h2.trans ?_
    gcongr
    · exact measure_ne_top _ _
    · linarith
  rw [e1, e2, e3, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc _ ≤ ENNReal.ofReal g + ENNReal.ofReal (1 - g) * ENNReal.ofReal α + ENNReal.ofReal (ε / 8)
        + ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) := by
        gcongr
        exact hc.tail
    _ = ENNReal.ofReal (g + (1 - g) * α + ε / 8 + ε / 8 + ε / 8 + ε / 8) := by
        have h6 : 0 ≤ (1 - g) * α := mul_nonneg (by linarith) hα
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add hg0 h6,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [sequentialPower]
        nlinarith

end AdaptiveSpike
