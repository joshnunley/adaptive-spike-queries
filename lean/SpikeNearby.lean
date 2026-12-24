import SpikeScan
import SpikeUnknown

/-! # The scan detects every strength at its deadline -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

namespace AdaptiveSpike

section Power

variable {d : ℕ}

/-- The power of a statistic that is tuned to a nearby strength. -/
theorem score_power {p q l g τ lo hi z₀ M : ℝ} (c : ℝ) {T : ℕ} (hp : 1 < p) (h : Window (p ^ 2) q l d T)
    (hl : p ≤ l) (hg : p ≤ g)
    (hτ : 2 * ((l - g) ^ 2 / (p ^ 2 - 1) ^ 2 + scale d ^ 80 / (l ^ 2) ^ T) ≤ τ) (hz : 0 ≤ z₀) (hM : 0 ≤ M)
    {H : Set ℝ} (mH : MeasurableSet H)
    (hH : ∀ b, 0 ≤ b → b ≤ signal l d T → signal l d T ≤ b + cst (p ^ 2) q / scale d → ∀ t ∈ H,
      lo ≤ b * t ^ 2 ∧ b * t ^ 2 ≤ hi) {v : Vec d} (hv : ‖v‖ = 1) :
    gaussianReal 0 1 H ≤ ∫⁻ u, lanPow l g 1 T ({z : ℝ | c < z}.indicator 1) u v ∂(sphereLaw (Vec d))
      + (tailProb (lo - c - 1) + ENNReal.ofReal (Real.exp ((hi + z₀) ^ 2 / 2))
          * ENNReal.ofReal (2 * Real.exp (-(1 / τ) / 2)) + tailProb z₀
        + ENNReal.ofReal (rate (p ^ 2) q d (signal l d T) M)) := by
  obtain ⟨K, hK0, hKT, hK1, b1, b2, h3⟩ := kry_any h
  have hdT := h.dT
  have hd0 := h.d0
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd0)
  have hl0 := h.l0
  have hl1 := h.l1
  have hg1 : 1 < g ^ 2 := one_lt_pow₀ (hp.trans_le hg) two_ne_zero
  set F : ℝ → ℝ≥0∞ := {z : ℝ | c < z}.indicator 1 with hF
  have mF : Measurable F := measurable_one.indicator (measurableSet_lt measurable_const measurable_id)
  have hF1 : ∀ z, F z ≤ 1 := Set.indicator_le_self' fun _ _ => zero_le
  have hvar : 2 * ((l - g) ^ 2 / (p ^ 2 - 1) ^ 2 + 1 / (l ^ 2) ^ (T - K)) ≤ τ := by
    refine le_trans ?_ hτ
    have h4 : 1 / (l ^ 2) ^ (T - K) ≤ scale d ^ 80 / (l ^ 2) ^ T := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← Nat.add_sub_cancel' hKT.le, pow_add, Nat.add_sub_cancel' hKT.le]
      gcongr
    gcongr
  set E := tailProb (lo - c - 1) + ENNReal.ofReal (Real.exp ((hi + z₀) ^ 2 / 2))
          * ENNReal.ofReal (2 * Real.exp (-(1 / τ) / 2)) + tailProb z₀
        + ENNReal.ofReal (rate (p ^ 2) q d (signal l d T) M) with hE
  have key : ∀ u : Vec d, ‖u‖ = 1 →
      gaussianReal 0 1 H ≤ ∫⁻ w, lanPow l g 1 T F u w ∂(sphereLaw (Vec d)) + E := by
    intro u hu
    have mo := measurable_colStat u hdT hK0 hKT hl0 hl1
    have mo' := measurable_colStat u hdT one_pos (by omega : 1 < T) (by linarith) hg1
    have h4 := mistuned (ν := draws (stdGaussian (Vec d))) mo mo'
      (fun G hG => colStat_law u hdT hK0 hKT hl0 hl1 hG) (u := c) (Real.sqrt_nonneg (kvar d l K T)) hz mH
      (fun t ht => (hH _ (Real.sqrt_nonneg _) b1 b2 t ht).1)
      (fun t ht => (hH _ (Real.sqrt_nonneg _) b1 b2 t ht).2)
    have h5 := mistune_close hp hl hg hdT hK0 hKT u hvar
    have h6 := h3 u hu (fun r => F (lanStat g 1 T u r)) (mF.comp (measurable_lanStatU g 1 T u))
      (fun r => hF1 _) M hM
    have h7 : ∫⁻ n, {n | c < colStat g 1 T u n}.indicator 1 n * mixLR (√(kvar d l K T)) (colStat l K T u n)
          ∂(draws (stdGaussian (Vec d)))
        = ∫⁻ n, F (lanStat g 1 T u (fresh (lan u) T n)) * mixLR (√(kvar d l K T)) (colStat l K T u n)
          ∂(draws (stdGaussian (Vec d))) := by
      refine lintegral_congr_ae ?_
      filter_upwards [colStat_ae hu (by omega : T < d) g 1] with n hn
      rw [hn]
      rfl
    rw [h7] at h4
    have h8 : ∫⁻ v, ∫⁻ W, F (lanStat g 1 T u (run (lan u) (W + l • tens v v) T)) ∂(goeFlat d)
        ∂(sphereLaw (Vec d)) = ∫⁻ w, lanPow l g 1 T F u w ∂(sphereLaw (Vec d)) := by
      unfold lanPow lanOut; rfl
    rw [h8] at h6
    calc _ ≤ _ := h4
      _ ≤ (∫⁻ w, lanPow l g 1 T F u w ∂(sphereLaw (Vec d))
            + ENNReal.ofReal (rate (p ^ 2) q d (signal l d T) M))
          + (tailProb (lo - c - 1) + ENNReal.ofReal (Real.exp ((hi + z₀) ^ 2 / 2))
            * ENNReal.ofReal (2 * Real.exp (-(1 / τ) / 2)) + tailProb z₀) := by gcongr
      _ = _ := by rw [hE]; ring
  rw [lan_average hd0 l g 1 T hv F mF]
  have h9 : ∀ᵐ u ∂(sphereLaw (Vec d)),
      gaussianReal 0 1 H ≤ ∫⁻ w, lanPow l g 1 T F u w ∂(sphereLaw (Vec d)) + E := by
    filter_upwards [sphereLaw_norm (E := Vec d)] with u hu
    exact key u hu
  have h10 := lintegral_mono_ae h9
  rw [lintegral_add_right _ measurable_const] at h10
  simpa using h10

lemma small_product {a τ ε : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (h : (a ^ 2 + 2 * Real.log (2 / ε)) * τ ≤ 1) :
    ENNReal.ofReal (Real.exp (a ^ 2 / 2)) * ENNReal.ofReal (2 * Real.exp (-(1 / τ) / 2))
      ≤ ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← le_div_iff₀ hτ] at h
  calc _ = 2 * Real.exp (a ^ 2 / 2 + -(1 / τ) / 2) := by rw [Real.exp_add]; ring
    _ ≤ 2 * Real.exp (-Real.log (2 / ε)) := by gcongr; linarith
    _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

end Power

section Clock

/-- Powers of `u_d` are small next to powers of `log d`, and next to the scale. -/
lemma bar_small {C : ℝ} (hC : 0 ≤ C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, C * (bar d + 1) ^ 4 ≤ η * Real.log d ^ 2 ∧ C * (bar d + 1) ^ 2 ≤ η * scale d := by
  filter_upwards [loglog_decay two_pos (16 * C) hη, log_small 1 (4 * C) hη,
    tendsto_loglog.eventually_ge_atTop 1, tendsto_logd.eventually_gt_atTop 0] with d h1 h2 h3 h4
  have h5 := bar_sq h3
  have h0 : 0 ≤ bar d := Real.sqrt_nonneg _
  set L := Real.log (Real.log d) with hL
  have h6 : (bar d + 1) ^ 2 ≤ 4 * (L + 1) := by nlinarith [sq_nonneg (bar d - 1)]
  have h7 : Real.exp L = Real.log d := Real.exp_log h4
  constructor
  · have h8 : (bar d + 1) ^ 4 ≤ 16 * (L + 1) ^ 2 := by
      calc (bar d + 1) ^ 4 = ((bar d + 1) ^ 2) ^ 2 := by ring
        _ ≤ (4 * (L + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
        _ = _ := by ring
    have h9 : Real.exp (-2 * L) * Real.log d ^ 2 = 1 := by
      rw [← h7, ← Real.exp_nat_mul, ← Real.exp_add]; simp
    calc C * (bar d + 1) ^ 4 ≤ C * (16 * (L + 1) ^ 2) := by gcongr
      _ = 16 * C * (L + 1) ^ 2 * (Real.exp (-2 * L) * Real.log d ^ 2) := by rw [h9]; ring
      _ = 16 * C * (L + 1) ^ 2 * Real.exp (-2 * L) * Real.log d ^ 2 := by ring
      _ ≤ _ := by gcongr
  · rw [one_mul] at h2
    have h8 := Real.add_one_le_exp L
    calc C * (bar d + 1) ^ 2 ≤ C * (4 * Real.exp L) := by gcongr; linarith
      _ = 4 * C * Real.exp L := by ring
      _ ≤ _ := h2

lemma bar_log (C : ℝ) : ∀ᶠ d : ℕ in atTop, C * (bar d + 1) ≤ Real.log d := by
  filter_upwards [bar_small (C := C ^ 2) (by positivity) one_pos, tendsto_logd.eventually_gt_atTop 0]
    with d h1 h2
  have h0 : 0 ≤ bar d := Real.sqrt_nonneg _
  refine le_of_sq_le_sq ?_ h2.le
  have h3 : (bar d + 1) ^ 2 ≤ (bar d + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc (C * (bar d + 1)) ^ 2 = C ^ 2 * (bar d + 1) ^ 2 := by ring
    _ ≤ C ^ 2 * (bar d + 1) ^ 4 := by gcongr
    _ ≤ _ := by linarith [h1.1]

/-- The signal at the deadline. -/
lemma due_signal {p : ℝ} (q : ℝ) {s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    ∀ᶠ d : ℕ in atTop, 0 < d ∧ 1 ≤ s * bar d ∧ ∀ l ∈ Set.Icc p q,
      s * bar d ≤ signal l d (dueDate s l d) ∧ signal l d (dueDate s l d) ≤ q ^ 2 * (s * bar d) ∧
        scale d ^ 80 * scale d ≤ (l ^ 2) ^ dueDate s l d := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_bar.const_mul_atTop hs).eventually_ge_atTop 1,
    tendsto_scale.eventually_ge_atTop 1,
    tendsto_scale.eventually_ge_atTop (2 * (1 + 1 / (p ^ 2 - 1)) ^ 2)] with d hd h1 h2 h3
  refine ⟨hd, h1, fun l hl => ?_⟩
  have hl0 : 0 < l := by linarith [hl.1]
  have hl1 : 1 < l ^ 2 := one_lt_pow₀ (hp.trans_le hl.1) two_ne_zero
  have hpl : p ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by linarith) hl.1 2
  have hlq : l ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hl0.le hl.2 2
  have hy0 : 0 < scale d := by linarith
  have hup := fun T => signal_le_pow (one_lt_pow₀ hp two_ne_zero) hl0 hpl hl.2 h2 hd T
  set C := (1 + 1 / (p ^ 2 - 1)) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set S := {t : ℕ | s * bar d ≤ signal l d t} with hS
  have hne : S.Nonempty := by
    obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (s * bar d / signal l d 0) hl1
    refine ⟨t, ?_⟩
    have h4 := signal_pos (T := 0) hl1 hd
    have h5 : signal l d t = (l ^ 2) ^ t * signal l d 0 := by rw [signal, signal, pow_zero]; ring
    rw [div_lt_iff₀ h4, ← h5] at ht
    exact ht.le
  have hT : s * bar d ≤ signal l d (dueDate s l d) := Nat.sInf_mem hne
  refine ⟨hT, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (dueDate s l d) with h4 | h4
    · exfalso
      have h5 := hup 0
      rw [h4] at hT
      have h6 : 1 ≤ scale d ^ 200 := one_le_pow₀ h2
      have h7 : C * ((l ^ 2) ^ 0 / scale d ^ 200) ≤ 1 / 2 := by
        rw [pow_zero, mul_one_div, div_le_iff₀ (by positivity)]
        have : scale d ≤ scale d ^ 200 := le_self_pow₀ h2 (by norm_num)
        linarith
      linarith
    · obtain ⟨m, hm⟩ : ∃ m, dueDate s l d = m + 1 := ⟨dueDate s l d - 1, by omega⟩
      have h5 : m ∉ S := Nat.notMem_of_lt_sInf (by
        have : dueDate s l d = sInf S := rfl
        omega)
      have h6 : signal l d m < s * bar d := not_le.1 h5
      have h7 : signal l d (m + 1) = l ^ 2 * signal l d m := by rw [signal, signal, pow_succ]; ring
      rw [hm, h7]
      have := signal_pos (T := m) hl1 hd
      gcongr
  · have h4 := h1.trans (hT.trans (hup _))
    generalize (l ^ 2) ^ dueDate s l d = z at *
    rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul] at h4
    have hz0 : 0 ≤ z := by
      by_contra hz
      have : C * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC0 (not_le.1 hz).le
      have : 0 < scale d ^ 200 := by positivity
      linarith
    have h5 : scale d ^ 199 * scale d ≤ z * scale d := by
      rw [← pow_succ]
      calc _ ≤ C * z := h4
        _ ≤ scale d * z := by gcongr; linarith
        _ = _ := mul_comm _ _
    calc scale d ^ 80 * scale d = scale d ^ 81 := by ring
      _ ≤ scale d ^ 199 := pow_le_pow_right₀ h2 (by norm_num)
      _ ≤ z := le_of_mul_le_mul_right h5 hy0

lemma log_signal {l : ℝ} (hl : 1 < l) {d : ℕ} (hd : 0 < d) (T : ℕ) :
    2 * T * Real.log l = Real.log d / 2 + Real.log (2 * (1 - 1 / l ^ 2) ^ 3) / 2
      + Real.log (signal l d T) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 1 / l ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ hl two_ne_zero
  have h2 : 0 < 2 * (1 - 1 / l ^ 2) ^ 3 := by
    have : 0 < 1 - 1 / l ^ 2 := by linarith
    positivity
  have h3 : 2 * d * (1 - 1 / l ^ 2) ^ 3 = d * (2 * (1 - 1 / l ^ 2) ^ 3) := by ring
  rw [signal, h3, Real.log_div (by positivity) (Real.sqrt_pos.2 (by positivity)).ne',
    Real.log_sqrt (by positivity), Real.log_mul hdr.ne' h2.ne', ← pow_mul, Real.log_pow]
  push_cast
  ring

lemma log_const {p l : ℝ} (hp : 1 < p) (hl : p ≤ l) :
    |Real.log (2 * (1 - 1 / l ^ 2) ^ 3)| ≤ |Real.log (2 * (1 - 1 / p ^ 2) ^ 3)| + 1 := by
  have h1 : 1 / p ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ hp two_ne_zero
  have h2 : 1 / l ^ 2 ≤ 1 / p ^ 2 := by gcongr
  have h3 : 0 < 1 / l ^ 2 := by
    have : 0 < l := by linarith
    positivity
  have h4 : 0 < 1 - 1 / p ^ 2 := by linarith
  have h5 : 0 < 1 - 1 / l ^ 2 := by linarith
  have h6 : Real.log (2 * (1 - 1 / p ^ 2) ^ 3) ≤ Real.log (2 * (1 - 1 / l ^ 2) ^ 3) :=
    Real.log_le_log (by positivity) (by gcongr)
  have h7 : Real.log (2 * (1 - 1 / l ^ 2) ^ 3) ≤ 1 := by
    have h8 : 2 * (1 - 1 / l ^ 2) ^ 3 ≤ 2 := by
      have : (1 - 1 / l ^ 2) ^ 3 ≤ 1 := pow_le_one₀ h5.le (by linarith)
      linarith
    have h9 := Real.log_le_log (by positivity) h8
    linarith [Real.log_two_lt_d9]
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (2 * (1 - 1 / p ^ 2) ^ 3))]
  · linarith [abs_nonneg (Real.log (2 * (1 - 1 / p ^ 2) ^ 3))]

lemma clip_near {p q l : ℝ} (hl : l ∈ Set.Icc p q) (z : ℝ) : |l - max p (min q z)| ≤ |z - l| := by
  obtain ⟨h1, h2⟩ := hl
  have h3 : p ≤ q := h1.trans h2
  rw [abs_sub_comm z l]
  rcases le_total z p with h4 | h4
  · rw [min_eq_right (h4.trans h3), max_eq_left h4, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rcases le_total z q with h5 | h5
    · rw [min_eq_right h5, max_eq_right h4]
    · rw [min_eq_left h5, max_eq_right h3, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

/-- The deadline lies in the scan, and the scan is tuned to nearly the right strength there. -/
lemma due_range {p q s : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ l ∈ Set.Icc p q,
      dueDate s l d ∈ Finset.Icc 2 (horizon p d) ∧
        |l - tuned p q d (dueDate s l d)| ≤ C * (bar d + 1) / Real.log d := by
  have hlp : 0 < Real.log p := Real.log_pos hp
  have hlpq : Real.log p ≤ Real.log q := Real.log_le_log (by linarith) hpq
  have hlq : 0 < Real.log q := hlp.trans_le hlpq
  have hq0 : 0 < q := by linarith
  set C₁ := |Real.log (2 * (1 - 1 / p ^ 2) ^ 3)| + 1 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set A := C₁ + q ^ 2 * s with hA
  have hA0 : 0 < A := by positivity
  refine ⟨2 * q * (4 * Real.log q * A), by positivity, ?_⟩
  filter_upwards [due_signal q hp hs, bar_log (4 * A),
    bar_log (4 * Real.log q * A), tendsto_logd.eventually_ge_atTop (16 * Real.log q),
    tendsto_logd.eventually_gt_atTop 0] with d ⟨hd, hb, h1⟩ h2 h3 h4 h5 l hl
  obtain ⟨h6, h7, -⟩ := h1 l hl
  have hl1 : 1 < l := hp.trans_le hl.1
  have hl0 : 0 < l := by linarith
  have hll : 0 < Real.log l := Real.log_pos hl1
  have hlpl : Real.log p ≤ Real.log l := Real.log_le_log (by linarith) hl.1
  have hllq : Real.log l ≤ Real.log q := Real.log_le_log hl0 hl.2
  have h8 := log_signal hl1 hd (dueDate s l d)
  have h9 := abs_le.1 (log_const hp hl.1)
  have h0 : 0 ≤ bar d := Real.sqrt_nonneg _
  have hσ0 : 0 ≤ Real.log (signal l d (dueDate s l d)) := Real.log_nonneg (hb.trans h6)
  have hσ1 : Real.log (signal l d (dueDate s l d)) ≤ q ^ 2 * (s * bar d) :=
    ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)).trans h7
  set T := dueDate s l d with hT
  set σ := Real.log (signal l d T) with hσ
  set r := Real.log (2 * (1 - 1 / l ^ 2) ^ 3) with hr
  set x := Real.log (d : ℝ) with hx
  have hB : |r / 2 + σ| ≤ A * (bar d + 1) := by
    have e1 : A * (bar d + 1) = C₁ * bar d + C₁ + q ^ 2 * (s * bar d) + q ^ 2 * s := by rw [hA]; ring
    have e2 : 0 ≤ C₁ * bar d := by positivity
    have e3 : 0 ≤ q ^ 2 * (s * bar d) := by positivity
    have e4 : 0 ≤ q ^ 2 * s := by positivity
    rw [abs_le]
    constructor <;> linarith [h9.1, h9.2]
  have hB' := abs_le.1 hB
  have hTlow : x ≤ 8 * Real.log q * T := by
    have e1 : 2 * T * Real.log l ≤ 2 * T * Real.log q := by gcongr
    linarith [hB'.1]
  have hT2 : 2 ≤ T := by
    have e1 : 8 * Real.log q * 2 ≤ 8 * Real.log q * T := by linarith
    have e2 : (2 : ℝ) ≤ T := le_of_mul_le_mul_left e1 (by positivity)
    exact_mod_cast e2
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  refine ⟨Finset.mem_Icc.2 ⟨hT2, Nat.le_floor ?_⟩, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have e1 : 2 * T * Real.log p ≤ 2 * T * Real.log l := by gcongr
    linarith [hB'.2]
  · have e1 : x / (4 * T) - Real.log l = -((r / 2 + σ) / (2 * T)) := by
      field_simp
      linarith
    have e2 : |x / (4 * T) - Real.log l| ≤ 4 * Real.log q * A * (bar d + 1) / x := by
      rw [e1, abs_neg, abs_div, abs_of_pos (show (0 : ℝ) < 2 * T by positivity),
        div_le_div_iff₀ (by positivity) h5]
      calc |r / 2 + σ| * x ≤ A * (bar d + 1) * (8 * Real.log q * T) := by gcongr
        _ = _ := by ring
    have e3 : 4 * Real.log q * A * (bar d + 1) / x ≤ 1 := by
      rw [div_le_one h5]; exact h3
    have e4 := Real.abs_exp_sub_one_le (e2.trans e3)
    have e5 : |Real.exp (x / (4 * T)) - l| ≤ 2 * q * (4 * Real.log q * A * (bar d + 1) / x) := by
      have e6 : Real.exp (x / (4 * T)) - l = l * (Real.exp (x / (4 * T) - Real.log l) - 1) := by
        rw [Real.exp_sub, Real.exp_log hl0]; field_simp
      rw [e6, abs_mul, abs_of_pos hl0]
      calc _ ≤ q * (2 * (4 * Real.log q * A * (bar d + 1) / x)) := by
            gcongr
            · exact hl.2
            · exact e4.trans (by gcongr)
        _ = _ := by ring
    have e7 : |l - tuned p q d T| ≤ |Real.exp (x / (4 * T)) - l| := clip_near hl _
    refine e7.trans (e5.trans (le_of_eq ?_))
    ring

end Clock

/-- The false alarms of the scan after date `0` vanish. -/
lemma scan_small {p : ℝ} (hp : 1 < p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, 0 < d ∧ 2 * horizon p d ≤ d ∧
      horizon p d * tailProb (bar d) ≤ ENNReal.ofReal ε := by
  have hlp : 0 < Real.log p := Real.log_pos hp
  set η := ε * Real.log p with hη
  have hη0 : 0 < η := by positivity
  have h1 : ∀ᶠ x : ℝ in atTop, Real.exp (-x) ≤ η :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds hη0))
  have h2 := Real.isLittleO_log_id_atTop.def hlp
  filter_upwards [eventually_gt_atTop 0, tendsto_logd.eventually_gt_atTop 0,
    tendsto_loglog.eventually_ge_atTop 1, (tendsto_bar.const_mul_atTop hη0).eventually h1,
    tendsto_natCast_atTop_atTop.eventually h2] with d hd h3 h4 h5 h6
  have hN : (horizon p d : ℝ) ≤ Real.log d / (2 * Real.log p) := Nat.floor_le (by positivity)
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : 0 ≤ bar d := Real.sqrt_nonneg _
  refine ⟨hd, ?_, ?_⟩
  · have h7 : 2 * (horizon p d : ℝ) ≤ d := by
      rw [Real.norm_eq_abs, abs_of_pos h3, id, Real.norm_of_nonneg hdr.le] at h6
      rw [le_div_iff₀ (by positivity)] at hN
      have h8 : 2 * (horizon p d : ℝ) * Real.log p ≤ d * Real.log p := by linarith
      exact le_of_mul_le_mul_right h8 hlp
    exact_mod_cast h7
  · have h7 := tail_mills h0 hη0.le
    have h8 : Real.exp (-bar d ^ 2 / 2) = 1 / Real.log d := by
      rw [show -bar d ^ 2 / 2 = -Real.log (Real.log d) by
        have := bar_sq h4
        linarith [neg_sq (bar d)], Real.exp_neg, Real.exp_log h3, one_div]
    have h9 : Real.exp (-bar d * η) ≤ η := by
      rw [show -bar d * η = -(η * bar d) by ring]; exact h5
    calc (horizon p d : ℝ≥0∞) * tailProb (bar d)
        ≤ ENNReal.ofReal (horizon p d) * ENNReal.ofReal (Real.exp (-bar d ^ 2 / 2)
            * (η + Real.exp (-bar d * η))) := by
          rw [ENNReal.ofReal_natCast]; gcongr
      _ = ENNReal.ofReal (horizon p d * (Real.exp (-bar d ^ 2 / 2) * (η + Real.exp (-bar d * η)))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [h8]
          calc _ ≤ Real.log d / (2 * Real.log p) * (1 / Real.log d * (η + η)) := by gcongr
            _ = ε := by rw [hη]; field_simp; norm_num

lemma rate_mono {a₀ l₁ b b' M : ℝ} {d : ℕ} (hd : 0 < scale d) (hb : 0 ≤ b) (h : b ≤ b') :
    rate a₀ l₁ d b M ≤ rate a₀ l₁ d b' M := by
  unfold rate
  gcongr

/-- The bulk of the hidden normal variables at which the signal exceeds the threshold. -/
lemma bulk {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 ≤ R ∧ gaussianReal 0 1 {t | 1 < s * t ^ 2}
      ≤ gaussianReal 0 1 {t | 1 + δ < s * t ^ 2 ∧ |t| ≤ R} + ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, -, h1⟩ := boundary_small hs (half_pos hε)
  obtain ⟨R, hR, h2⟩ := exists_tail (half_pos hε)
  refine ⟨δ, R, hδ, hR, ?_⟩
  have h3 : gaussianReal 0 1 {t | 1 < s * t ^ 2}
      ≤ gaussianReal 0 1 {t | 1 + δ < s * t ^ 2} + ENNReal.ofReal (ε / 2) := by
    have h4 : (gaussianReal 0 1).real {t | 1 < s * t ^ 2} ≤ (gaussianReal 0 1).real {t | 1 - δ < s * t ^ 2} :=
      measureReal_mono fun t (ht : 1 < s * t ^ 2) => show 1 - δ < s * t ^ 2 by linarith
    have h5 := ENNReal.ofReal_le_ofReal (h4.trans h1)
    rwa [ENNReal.ofReal_add measureReal_nonneg (by positivity), ofReal_measureReal, ofReal_measureReal] at h5
  have h6 : {t : ℝ | 1 + δ < s * t ^ 2} ⊆ {t | 1 + δ < s * t ^ 2 ∧ |t| ≤ R} ∪ {t | R < |t|} := by
    intro t (ht : 1 + δ < s * t ^ 2)
    rcases le_or_gt |t| R with h7 | h7
    · exact Or.inl ⟨ht, h7⟩
    · exact Or.inr h7
  have h7 := (measure_mono h6).trans (measure_union_le (μ := gaussianReal 0 1) _ _)
  calc _ ≤ _ := h3
    _ ≤ (gaussianReal 0 1 {t | 1 + δ < s * t ^ 2 ∧ |t| ≤ R} + ENNReal.ofReal (ε / 2))
        + ENNReal.ofReal (ε / 2) := by
        gcongr
        refine h7.trans ?_
        gcongr
        exact (gauss_tail hR).trans (ENNReal.ofReal_le_ofReal h2)
    _ = _ := by rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- The numerical conditions for the scan, for one dimension. -/
lemma scan_numbers {p q s C₃ a A : ℝ} (hp : 1 < p) (hA0 : 0 ≤ A) :
    ∀ᶠ d : ℕ in atTop, 0 < Real.log d ∧ 2 ≤ scale d ∧ 2 * (q ^ 2 * (s * bar d)) ≤ scale d ∧
      0 < 2 * ((C₃ * (bar d + 1) / Real.log d) ^ 2 / (p ^ 2 - 1) ^ 2 + 1 / scale d) ∧
      (A * (bar d + 1) ^ 2 + a)
        * (2 * ((C₃ * (bar d + 1) / Real.log d) ^ 2 / (p ^ 2 - 1) ^ 2 + 1 / scale d)) ≤ 1 := by
  have hp2 : 0 < p ^ 2 - 1 := by nlinarith
  filter_upwards [tendsto_logd.eventually_gt_atTop 0, tendsto_scale.eventually_ge_atTop 2,
    bar_small (C := |2 * q ^ 2 * s|) (abs_nonneg _) one_pos,
    bar_small (C := 2 * (A + |a|) * (C₃ ^ 2 / (p ^ 2 - 1) ^ 2)) (by positivity) one_half_pos,
    bar_small (C := 2 * (A + |a|)) (by positivity) one_half_pos] with d h1 h2 h3 h4 h5
  have h0 : 0 ≤ bar d := Real.sqrt_nonneg _
  have hy : 0 < scale d := by linarith
  have hb1 : 1 ≤ (bar d + 1) ^ 2 := one_le_pow₀ (by linarith)
  refine ⟨h1, h2, ?_, by positivity, ?_⟩
  · have h6 : 2 * q ^ 2 * s * bar d ≤ |2 * q ^ 2 * s| * (bar d + 1) ^ 2 := by
      have : bar d ≤ (bar d + 1) ^ 2 := by nlinarith
      exact mul_le_mul (le_abs_self _) this h0 (abs_nonneg _)
    linarith [h3.2]
  · have h6 : A * (bar d + 1) ^ 2 + a ≤ (A + |a|) * (bar d + 1) ^ 2 := by
      nlinarith [le_abs_self a, abs_nonneg a]
    calc _ ≤ (A + |a|) * (bar d + 1) ^ 2
          * (2 * ((C₃ * (bar d + 1) / Real.log d) ^ 2 / (p ^ 2 - 1) ^ 2 + 1 / scale d)) := by gcongr
      _ = 2 * (A + |a|) * (C₃ ^ 2 / (p ^ 2 - 1) ^ 2) * (bar d + 1) ^ 4 / Real.log d ^ 2
          + 2 * (A + |a|) * (bar d + 1) ^ 2 / scale d := by ring
      _ ≤ 1 / 2 + 1 / 2 := by
          refine add_le_add ?_ ?_
          · rw [div_le_iff₀ (by positivity)]; exact h4.1
          · rw [div_le_iff₀ hy]; exact h5.2
      _ = 1 := by norm_num

lemma sum_small {G H I a b c r : ℝ≥0∞} {ε : ℝ} (hε : 0 < ε) (h1 : G ≤ H + ENNReal.ofReal (ε / 8))
    (h2 : H ≤ I + (a + b + c + r)) (ha : a ≤ ENNReal.ofReal (ε / 8)) (hb : b ≤ ENNReal.ofReal (ε / 8))
    (hc : c ≤ ENNReal.ofReal (ε / 8)) (hr : r ≤ ENNReal.ofReal (ε / 8)) : G ≤ I + ENNReal.ofReal ε := by
  set e := ENNReal.ofReal (ε / 8) with he
  calc G ≤ (I + (e + e + e + e)) + e := by
        refine h1.trans ?_
        gcongr
        refine h2.trans ?_
        gcongr
    _ = I + (e + e + e + e + e) := by ring
    _ ≤ _ := by
        rw [he, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        gcongr
        linarith

lemma band {q s S B b k y δ R t : ℝ} (hy : 0 < y) (hk : 0 ≤ k) (hB : 0 ≤ B) (hb0 : 0 ≤ b) (hb1 : b ≤ S)
    (hb2 : S ≤ b + k / y) (s1 : s * B ≤ S) (s2 : S ≤ q ^ 2 * (s * B)) (h4 : k * R ^ 2 ≤ y)
    (ht : t ∈ {t : ℝ | 1 + δ < s * t ^ 2 ∧ |t| ≤ R}) :
    (1 + δ) * B - 1 ≤ b * t ^ 2 ∧ b * t ^ 2 ≤ q ^ 2 * (s * B) * R ^ 2 := by
  obtain ⟨ht1, ht2⟩ := ht
  have ht3 : t ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht2 2
  have ht0 : 0 ≤ t ^ 2 := sq_nonneg _
  constructor
  · have e1 : s * B * t ^ 2 ≤ (b + k / y) * t ^ 2 := by gcongr; linarith
    have e2 : k / y * t ^ 2 ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hy]
      refine le_trans ?_ h4
      gcongr
    have e3 : (1 + δ) * B ≤ s * t ^ 2 * B := by gcongr
    linarith
  · have e1 : b ≤ q ^ 2 * (s * B) := hb1.trans s2
    exact mul_le_mul e1 ht3 ht0 (hb0.trans e1)

lemma hi_sq {q s B R z₀ : ℝ} (hs : 0 < s) (hz : 0 ≤ z₀) (hB : 0 ≤ B) :
    (q ^ 2 * (s * B) * R ^ 2 + z₀) ^ 2 ≤ (q ^ 2 * s * R ^ 2 + z₀) ^ 2 * (B + 1) ^ 2 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have : 0 ≤ q ^ 2 * s * R ^ 2 := by positivity
  have : 0 ≤ z₀ * B := by positivity
  linarith

/-- **The scan detects every strength at its deadline.** -/
theorem scan_power {p q s ε : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ l ∈ Set.Icc p q, dueDate s l d ∈ Finset.Icc 2 (horizon p d) ∧
      ∀ v : Vec d, ‖v‖ = 1 → gaussianReal 0 1 {t | 1 < s * t ^ 2}
        ≤ ∫⁻ u, lanPow l (tuned p q d (dueDate s l d)) 1 (dueDate s l d)
            ({z : ℝ | bar d < z}.indicator 1) u v ∂(sphereLaw (Vec d)) + ENNReal.ofReal ε := by
  obtain ⟨δ, R, hδ, hR, hbulk⟩ := bulk hs (show 0 < ε / 8 by positivity)
  obtain ⟨M, hM, hM1⟩ := exists_tail (show 0 < ε / 8 / 2 by positivity)
  obtain ⟨C, hC⟩ := tailProb_small (show 0 < ε / 8 by positivity)
  obtain ⟨C₃, hC₃, hrange⟩ := due_range hp hpq hs
  have hq0 : 0 < q := by linarith
  set z₀ := max C 0 with hz₀
  have hz : 0 ≤ z₀ := le_max_right _ _
  have hp2 : 0 < p ^ 2 - 1 := by nlinarith
  filter_upwards [due_signal q hp hs, hrange,
    clock_large (q := q) (κ := 1) M 0 hp (show 0 < q ^ 2 * s by positivity) (show 0 < ε / 8 by positivity)
      one_half_pos one_half_lt_one,
    scan_numbers (q := q) (s := s) (C₃ := C₃) (a := 2 * Real.log (2 / (ε / 8)))
      (A := (q ^ 2 * s * R ^ 2 + z₀) ^ 2) hp (by positivity),
    tendsto_bar.eventually_ge_atTop ((C + 2) / δ),
    tendsto_scale.eventually_ge_atTop (cst (p ^ 2) q * R ^ 2)]
    with d ⟨hd, hb, h1⟩ h2 hc ⟨n1, n2, n3, n4, n5⟩ h3 h4 l hl
  obtain ⟨h5, h6⟩ := h2 l hl
  refine ⟨h5, fun v hv => ?_⟩
  obtain ⟨s1, s2, s3⟩ := h1 l hl
  have hl0 : 0 < l := by linarith [hl.1]
  have hpl : p ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by linarith) hl.1 2
  have hy : 0 < scale d := by linarith
  have h0 : 0 ≤ bar d := Real.sqrt_nonneg _
  generalize dueDate s l d = T at *
  have hzT : 0 < (l ^ 2) ^ T := by positivity
  have hw : Window (p ^ 2) q l d T := by
    refine hc.windows l hl0 hpl hl.2 T ?_ (by linarith)
    have : 0 < scale d ^ 80 := by positivity
    nlinarith
  have hs0 : 0 ≤ signal l d T := by linarith
  have hC0 : 0 ≤ cst (p ^ 2) q := by unfold cst; positivity
  have hτ : 2 * ((l - tuned p q d T) ^ 2 / (p ^ 2 - 1) ^ 2 + scale d ^ 80 / (l ^ 2) ^ T)
      ≤ 2 * ((C₃ * (bar d + 1) / Real.log d) ^ 2 / (p ^ 2 - 1) ^ 2 + 1 / scale d) := by
    have e1 : (l - tuned p q d T) ^ 2 ≤ (C₃ * (bar d + 1) / Real.log d) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h6 2
    have e2 : scale d ^ 80 / (l ^ 2) ^ T ≤ 1 / scale d := by
      rw [div_le_div_iff₀ hzT hy, one_mul]; exact s3
    gcongr
  have mH : MeasurableSet {t : ℝ | 1 + δ < s * t ^ 2 ∧ |t| ≤ R} :=
    MeasurableSet.inter (s₁ := {t : ℝ | 1 + δ < s * t ^ 2}) (s₂ := {t : ℝ | |t| ≤ R})
      (measurableSet_lt measurable_const (by fun_prop))
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hh : ∀ b, 0 ≤ b → b ≤ signal l d T → signal l d T ≤ b + cst (p ^ 2) q / scale d →
      ∀ t ∈ {t : ℝ | 1 + δ < s * t ^ 2 ∧ |t| ≤ R},
        (1 + δ) * bar d - 1 ≤ b * t ^ 2 ∧ b * t ^ 2 ≤ q ^ 2 * (s * bar d) * R ^ 2 :=
    fun b hb0 hb1 hb2 t ht => band hy hC0 h0 hb0 hb1 hb2 s1 s2 h4 ht
  have key := score_power (bar d) hp hw hl.1 (le_tuned p q d T) hτ hz hM mH hh hv
  have e1 : tailProb ((1 + δ) * bar d - 1 - bar d - 1) ≤ ENNReal.ofReal (ε / 8) := by
    refine hC _ ?_
    rw [div_le_iff₀ hδ] at h3
    linarith
  have e2 := small_product (a := q ^ 2 * (s * bar d) * R ^ 2 + z₀) (show 0 < ε / 8 by positivity) n4
    ((mul_le_mul_of_nonneg_right (add_le_add (hi_sq hs hz h0) le_rfl) n4.le).trans n5)
  have e3 : tailProb z₀ ≤ ENNReal.ofReal (ε / 8) := hC _ (le_max_left _ _)
  have e4 : ENNReal.ofReal (rate (p ^ 2) q d (signal l d T) M) ≤ ENNReal.ofReal (ε / 8) := by
    refine ENNReal.ofReal_le_ofReal ((rate_mono hy hs0 (b' := q ^ 2 * s * bar d) (by linarith)).trans ?_)
    exact hc.rate_le hM1
  exact sum_small hε hbulk key e1 e2 e3 e4

/-- **Theorem 3, attainment.** One family of sequential tests, based on the residuals of the Lanczos
products, has false alarm probability at most `α` in every dimension. For every `s > 0`, uniformly over
the strengths in the interval and over the spikes, it detects the spike by the first date at which the
signal reaches `s u_d` with probability at least `α + (1 - α) P(s G² > 1) - ε` in large dimension. -/
theorem sequential_attained {p q α : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hα : 0 < α) (hα1 : α < 1) :
    ∃ φ : ∀ d, Monitor (lanczosCoin d), (∀ d, (φ d).falseAlarm ≤ ENNReal.ofReal α) ∧
      ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d ≥ D, ∀ l ∈ Set.Icc p q, ∀ v : Vec d, ‖v‖ = 1 →
        ENNReal.ofReal (sequentialPower s α) ≤ (φ d).detect (dueDate s l d) l v + ENNReal.ofReal ε := by
  have h1 : ∀ d : ℕ, ∃ φ : Monitor (lanczosCoin d), φ.falseAlarm ≤ ENNReal.ofReal α ∧
      ∀ r : ℝ, 0 ≤ r → r < α → 0 < d → 2 * horizon p d ≤ d →
        horizon p d * tailProb (bar d) ≤ ENNReal.ofReal r →
        ∃ c, tailProb c + ENNReal.ofReal r ≥ ENNReal.ofReal α ∧ tailProb c ≤ ENNReal.ofReal α ∧
          φ = scan p q c d := by
    intro d
    by_cases h : 0 < d ∧ 2 * horizon p d ≤ d ∧ horizon p d * tailProb (bar d) < ENNReal.ofReal α
    · obtain ⟨hd, hN, hr⟩ := h
      set w := (horizon p d * tailProb (bar d)).toReal with hw
      have hwt : horizon p d * tailProb (bar d) = ENNReal.ofReal w := (ENNReal.ofReal_toReal hr.ne_top).symm
      have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
      have hw1 : w < α := by
        rw [hwt] at hr
        exact (ENNReal.ofReal_lt_ofReal_iff hα).1 hr
      obtain ⟨c, hc⟩ := exists_threshold (α := α - w) (by linarith) (by linarith)
      refine ⟨scan p q c d, ?_, fun r hr0 hrα _ _ hr1 => ⟨c, ?_, ?_, rfl⟩⟩
      · refine (scan_false hp q c hd hN).trans (le_of_eq ?_)
        rw [hc, hwt, ← ENNReal.ofReal_add (by linarith) hw0]
        congr 1; ring
      · rw [ge_iff_le, hc, ← ENNReal.ofReal_add (by linarith) hr0]
        rw [hwt] at hr1
        have := (ENNReal.ofReal_le_ofReal_iff hr0).1 hr1
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [hc]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · refine ⟨⟨fun _ => ∅, fun _ => MeasurableSet.empty⟩, by simp [Monitor.falseAlarm],
        fun r hr0 hrα hd hN hr1 => absurd ⟨hd, hN, hr1.trans_lt ?_⟩ h⟩
      exact (ENNReal.ofReal_lt_ofReal_iff hα).2 hrα
  choose φ h2 h3 using h1
  refine ⟨φ, h2, fun s hs ε hε => ?_⟩
  set r := min (α / 2) (ε / 2) with hr
  have hr0 : 0 < r := by positivity
  have hrα : r < α := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨D, hD⟩ := eventually_atTop.1 ((scan_small hp hr0).and (scan_power hp hpq hs (half_pos hε)))
  refine ⟨D, fun d hd l hl v hv => ?_⟩
  obtain ⟨⟨hd0, hN, hr1⟩, hpow⟩ := hD d hd
  obtain ⟨c, hc1, hc2, hc3⟩ := h3 d r hr0.le hrα hd0 hN hr1
  obtain ⟨hT, hpow⟩ := hpow l hl
  have h4 := scan_detect q c l hd0 hT v
  rw [hc3]
  have hpow := hpow v hv
  set I := ∫⁻ u, lanPow l (tuned p q d (dueDate s l d)) 1 (dueDate s l d)
            ({z : ℝ | bar d < z}.indicator 1) u v ∂(sphereLaw (Vec d)) with hI
  set G := gaussianReal 0 1 {t : ℝ | 1 < s * t ^ 2} with hG
  have hG1 : G ≤ 1 := prob_le_one
  have e1 : ENNReal.ofReal (sequentialPower s α) = ENNReal.ofReal α + ENNReal.ofReal (1 - α) * G := by
    rw [sequentialPower, ENNReal.ofReal_add hα.le (mul_nonneg (by linarith) measureReal_nonneg),
      ENNReal.ofReal_mul (by linarith), ofReal_measureReal]
  have e2 : ENNReal.ofReal (1 - α) ≤ gaussianReal 0 1 {z | c ≤ z}ᶜ := by
    rw [prob_compl_eq_one_sub (measurableSet_ge c), ENNReal.ofReal_sub _ hα.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hc2 1
  have e3 : gaussianReal 0 1 {z | c ≤ z}ᶜ ≤ 1 := prob_le_one
  rw [e1]
  calc ENNReal.ofReal α + ENNReal.ofReal (1 - α) * G
      ≤ (tailProb c + ENNReal.ofReal r) + gaussianReal 0 1 {z | c ≤ z}ᶜ * (I + ENNReal.ofReal (ε / 2)) :=
        add_le_add hc1 (mul_le_mul' e2 hpow)
    _ ≤ (tailProb c + ENNReal.ofReal r) + (gaussianReal 0 1 {z | c ≤ z}ᶜ * I + 1 * ENNReal.ofReal (ε / 2)) := by
        rw [mul_add]; gcongr
    _ = (tailProb c + gaussianReal 0 1 {z | c ≤ z}ᶜ * I) + (ENNReal.ofReal r + ENNReal.ofReal (ε / 2)) := by
        ring
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add hr0.le (by positivity)]
        gcongr
        linarith [min_le_right (α / 2) (ε / 2)]

end AdaptiveSpike
