import SpikeOutlier

/-! # The leading eigenvector of the spiked matrix, with high probability -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

lemma continuous_act_right (x : Vec d) : Continuous fun W : Flat d => act W x := by
  unfold act
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fun_prop)

/-- The approximate eigenvector is close to an eigenvector. -/
lemma aim_eigen (l : ℝ) (hl : l ≠ 0) (T : ℕ) (v : Vec d) (W : Flat d) :
    act W (aim l T v W) - (l + 1 / l) • aim l T v W
      = (1 / l) ^ T • (wave (actL W) (T + 1) v - (1 / l) • wave (actL W) T v) - l • v := by
  induction T with
  | zero =>
    simp only [aim, zero_add, Finset.sum_range_one, pow_zero, one_smul, wave_zero, wave_one]
    change act W v - _ = act W v - _ - _
    module
  | succ T ih =>
    have e : aim l (T + 1) v W = aim l T v W + (1 / l) ^ (T + 1) • wave (actL W) (T + 1) v :=
      Finset.sum_range_succ _ _
    have e2 : act W (wave (actL W) (T + 1) v) = wave (actL W) (T + 2) v + wave (actL W) T v := by
      rw [wave_step]; change _ = act W _ - _ + _; abel
    have e3 : act W (aim l T v W) = (l + 1 / l) • aim l T v W
        + ((1 / l) ^ T • (wave (actL W) (T + 1) v - (1 / l) • wave (actL W) T v) - l • v) := by
      rw [← ih]; abel
    have e4 : (1 / l) ^ (T + 1) * (l + 1 / l) = (1 / l) ^ T + (1 / l) ^ (T + 1) * (1 / l) := by
      rw [pow_succ]; field_simp
    rw [e, act_add, act_smul, e2, e3, smul_add (l + 1 / l), smul_smul (l + 1 / l), mul_comm (l + 1 / l), e4,
      pow_succ]
    module

/-- The spike and the noise determine an approximate leading eigenvector. -/
def goodSet (d : ℕ) (l : ℝ) (T : ℕ) (c τ : ℝ) : Set (Vec d × Flat d) :=
  {p | ‖p.1‖ = 1 ∧ (∀ x y, ⟪act p.2 x, y⟫ = ⟪x, act p.2 y⟫) ∧ (∀ u, ⟪u, act p.2 u⟫ ≤ c * ‖u‖ ^ 2) ∧
    0 < ‖aim l T p.1 p.2‖ ∧
    ‖act (p.2 + l • tens p.1 p.1) (aim l T p.1 p.2) - (l + 1 / l) • aim l T p.1 p.2‖ ≤ τ * ‖aim l T p.1 p.2‖ ∧
    |⟪aim l T p.1 p.2, p.1⟫ ^ 2 - top l * ‖aim l T p.1 p.2‖ ^ 2| ≤ τ * ‖aim l T p.1 p.2‖ ^ 2}

lemma measurable_aim_pair (l : ℝ) (T : ℕ) : Measurable fun p : Vec d × Flat d => aim l T p.1 p.2 := by
  have mw : ∀ i, Measurable fun p : Vec d × Flat d => wave (actL p.2) i p.1 := fun i => by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      match i with
      | 0 => exact measurable_fst
      | 1 => exact Measurable.act' measurable_snd measurable_fst
      | k + 2 => exact (Measurable.act' measurable_snd (ih (k + 1) (by omega))).sub (ih k (by omega))
  unfold aim
  exact Finset.measurable_sum _ fun j _ => (mw j).const_smul ((1 / l) ^ j)

lemma measurable_goodSet (l : ℝ) (T : ℕ) (c τ : ℝ) : MeasurableSet (goodSet d l T c τ) := by
  have ma := measurable_aim_pair (d := d) l T
  have mt : Measurable fun p : Vec d × Flat d => tens p.1 p.1 := Measurable.tens' measurable_fst measurable_fst
  have c1 : IsClosed {W : Flat d | ∀ x y : Vec d, ⟪act W x, y⟫ = ⟪x, act W y⟫} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
      ((continuous_act_right x).inner continuous_const) (continuous_const.inner (continuous_act_right y))
  have c2 : IsClosed {W : Flat d | ∀ u : Vec d, ⟪u, act W u⟫ ≤ c * ‖u‖ ^ 2} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun u => isClosed_le (continuous_const.inner (continuous_act_right u)) continuous_const
  have m1 : MeasurableSet {p : Vec d × Flat d | ‖p.1‖ = 1} :=
    measurableSet_eq_fun measurable_fst.norm measurable_const
  have m2 : MeasurableSet {p : Vec d × Flat d | ∀ x y : Vec d, ⟪act p.2 x, y⟫ = ⟪x, act p.2 y⟫} :=
    c1.measurableSet.preimage measurable_snd
  have m3 : MeasurableSet {p : Vec d × Flat d | ∀ u : Vec d, ⟪u, act p.2 u⟫ ≤ c * ‖u‖ ^ 2} :=
    c2.measurableSet.preimage measurable_snd
  have m4 : MeasurableSet {p : Vec d × Flat d | 0 < ‖aim l T p.1 p.2‖} := measurableSet_lt measurable_const ma.norm
  have m5 : MeasurableSet {p : Vec d × Flat d | ‖act (p.2 + l • tens p.1 p.1) (aim l T p.1 p.2)
      - (l + 1 / l) • aim l T p.1 p.2‖ ≤ τ * ‖aim l T p.1 p.2‖} :=
    measurableSet_le ((Measurable.act' (measurable_snd.add (mt.const_smul l)) ma).sub
      (ma.const_smul (l + 1 / l))).norm (ma.norm.const_mul τ)
  have m6 : MeasurableSet {p : Vec d × Flat d | |⟪aim l T p.1 p.2, p.1⟫ ^ 2 - top l * ‖aim l T p.1 p.2‖ ^ 2|
      ≤ τ * ‖aim l T p.1 p.2‖ ^ 2} :=
    measurableSet_le (((ma.inner measurable_fst).pow_const 2).sub ((ma.norm.pow_const 2).const_mul _)).abs
      ((ma.norm.pow_const 2).const_mul _)
  exact m1.inter (m2.inter (m3.inter (m4.inter (m5.inter m6))))

/-- On the good set the leading eigenvector can be located. -/
lemma goodSet_outlier {l : ℝ} {T : ℕ} {c τ γ : ℝ} {v : Vec d} {W : Flat d}
    (h : (v, W) ∈ goodSet d l T c τ) (hγ : 0 < γ) (hr : c + 4 * γ ≤ l + 1 / l) (h0 : 0 ≤ τ) (hτ : τ ≤ γ) :
    (actL (W + l • tens v v)).IsSymmetric ∧
      Outlier (actL (W + l • tens v v)) v (aim l T v W) (l + 1 / l) (top l) c γ τ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e : ∀ y, actL (W + l • tens v v) y = act W y + (l * ⟪v, y⟫) • v := fun y => act_spiked W l v y
  refine ⟨fun x y => ?_, h1, fun u hu => ?_, h4, h5, h6, hγ, hr, h0, hτ⟩
  · rw [e, e, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h2 x y, real_inner_comm v x]
    simp only [conj_trivial]; ring
  · rw [e, inner_add_right, inner_smul_right, hu, mul_zero, add_zero]
    exact h3 u

namespace FWin

variable {l ρ y : ℝ} {T : ℕ} (h : FWin l ρ y d T)
include h

lemma budget_large : y ^ 399 ≤ (l ^ 2) ^ T := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have := h.low
  rw [b3] at this
  refine le_of_mul_le_mul_left ?_ b1
  calc y * y ^ 399 = y ^ 400 := by ring
    _ ≤ _ := this

/-- The overlap of the approximate eigenvector with the spike. -/
lemma aim_overlap {v : Vec d} (hv : ‖v‖ = 1) {W : Flat d} (hb : Bounded ρ W)
    (h1 : Entries T (2 * y ^ 2 / √d) v W) : |⟪aim l T v W, v⟫ - 1| ≤ y ^ 7 / √d := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have ho : Ortho (krylov v W) (T + 1) := (krylov_ortho v W).mono (by omega)
  have h0 : krylov v W 0 = v := krylov_zero hv W
  have hVv : ⟪cone l (krylov v W) (T + 1), v⟫ = 1 := by
    rw [cone, sum_inner, Finset.sum_eq_single 0]
    · rw [inner_smul_left, h0, real_inner_self_eq_norm_sq, hv]; simp
    · intro i hi hi0
      have h2 := ho.ne (Finset.mem_range.1 hi) (by omega) hi0
      rw [h0] at h2
      rw [inner_smul_left, h2, mul_zero]
    · intro hc; exact absurd (Finset.mem_range.2 (by omega)) hc
  have e : ⟪aim l T v W, v⟫ - 1 = ⟪aim l T v W - cone l (krylov v W) (T + 1), v⟫ := by
    rw [inner_sub_left, hVv]
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hv, mul_one]; exact h.aim_dist hv hb h1

/-- The size of the discounted sum of the basis. -/
lemma cone_size {xv : ℕ → Vec d} (ho : Ortho xv (T + 1)) :
    |top l * ‖cone l xv (T + 1)‖ ^ 2 - 1| ≤ 1 / y ^ 2 ∧ ‖cone l xv (T + 1)‖ ≤ y := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have hl0 : 0 < l := by linarith [h.l1]
  have hl2 : 1 < l ^ 2 := by nlinarith [h.l1]
  have hA : 0 < (l ^ 2) ^ T := by positivity
  have hA2 := h.budget_large
  have e1 := top_gsum h.l1 T
  have e2 := cone_gsum h.l1 ho
  set V := cone l xv (T + 1)
  constructor
  · have k1 : (top l * ‖V‖ ^ 2 - 1) * (l ^ 2) ^ T = -(1 / l ^ 2) := by linear_combination top l * e2 + e1
    have k2 : 1 / l ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hl2.le
    have k3 : 1 ≤ 1 / y ^ 2 * (l ^ 2) ^ T := by
      calc (1 : ℝ) ≤ y ^ 397 := one_le_pow₀ b2
        _ = 1 / y ^ 2 * y ^ 399 := by field_simp
        _ ≤ _ := by gcongr
    refine le_of_mul_le_mul_right ?_ hA
    calc |top l * ‖V‖ ^ 2 - 1| * (l ^ 2) ^ T = |(top l * ‖V‖ ^ 2 - 1) * (l ^ 2) ^ T| := by
          rw [abs_mul, abs_of_pos hA]
      _ = 1 / l ^ 2 := by rw [k1, abs_neg, abs_of_pos (by positivity)]
      _ ≤ _ := by linarith
  · refine (abs_le_of_sq_le_sq' ?_ b1.le).2
    have k1 : ‖V‖ ^ 2 * (l ^ 2) ^ T ≤ y * (l ^ 2) ^ T := by
      rw [e2, gsum]
      refine (Finset.sum_le_sum fun j hj => pow_le_pow_right₀ hl2.le
        (show j ≤ T by have := Finset.mem_range.1 hj; omega)).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      gcongr; push_cast; exact h.Ty
    exact (le_of_mul_le_mul_right k1 hA).trans (le_self_pow₀ b2 two_ne_zero)

lemma aim_numbers {v : Vec d} (hv : ‖v‖ = 1) {W : Flat d} (hb : Bounded ρ W)
    (h1 : Entries T (2 * y ^ 2 / √d) v W) : 1 / 2 ≤ ‖aim l T v W‖ ^ 2 ∧
      |⟪aim l T v W, v⟫ ^ 2 - top l * ‖aim l T v W‖ ^ 2| ≤ 5 * (1 / y ^ 2) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have hy10 := h.y10
  have hl0 : 0 < l := by linarith [h.l1]
  have ht := top_pos (show 1 < l ^ 2 by nlinarith [h.l1])
  have ht1 := top_le_one hl0
  have hdist := h.aim_dist hv hb h1
  have hgv := (h.aim_overlap hv hb h1).trans (h.tiny (by norm_num))
  obtain ⟨hRV, hVy⟩ := h.cone_size ((krylov_ortho v W).mono (show T + 1 ≤ d by omega))
  have hy2 : 1 / y ^ 2 ≤ 1 / 100 := by gcongr; nlinarith
  have hy20 : 0 < 1 / y ^ 2 := by positivity
  set V := cone l (krylov v W) (T + 1)
  set g := aim l T v W
  have hgv2 : |⟪g, v⟫ ^ 2 - 1| ≤ 3 * (1 / y ^ 2) := by
    have k1 := abs_le.1 hgv
    rw [abs_le]
    constructor <;> nlinarith
  have hgn : |‖g‖ ^ 2 - ‖V‖ ^ 2| ≤ 1 / y ^ 2 := by
    refine (sq_close hdist hVy (by positivity)).trans ?_
    have k1 := h.tiny (n := 7) (by norm_num)
    calc _ ≤ y ^ 7 / √d * y ^ 2 := by gcongr; nlinarith
      _ = y ^ 9 / √d := by ring
      _ ≤ _ := h.tiny (by norm_num)
  constructor
  · have k1 := (abs_le.1 hgn).1
    have k2 := (abs_le.1 hRV).1
    have k3 : top l * ‖V‖ ^ 2 ≤ 1 * ‖V‖ ^ 2 := by gcongr
    linarith
  · have k1 : ⟪g, v⟫ ^ 2 - top l * ‖g‖ ^ 2 = (⟪g, v⟫ ^ 2 - 1) - (top l * ‖V‖ ^ 2 - 1)
        - top l * (‖g‖ ^ 2 - ‖V‖ ^ 2) := by ring
    have k2 : |top l * (‖g‖ ^ 2 - ‖V‖ ^ 2)| ≤ 1 * (1 / y ^ 2) := by
      rw [abs_mul, abs_of_pos ht]; gcongr
    rw [k1]
    refine (abs_sub _ _).trans ?_
    have k4 := abs_sub (⟪g, v⟫ ^ 2 - 1) (top l * ‖V‖ ^ 2 - 1)
    linarith

lemma last_waves {v : Vec d} (hv : ‖v‖ = 1) {W : Flat d} (hb : Bounded ρ W) :
    ‖wave (actL W) (T + 1) v‖ ≤ 2 * y ^ 2 ∧ ‖(1 / l) • wave (actL W) T v‖ ≤ y ^ 2 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have hl0 : 0 < l := by linarith [h.l1]
  have h0 : 0 ≤ ρ := by linarith [h.ρ1]
  have hT : 1 ≤ T := by
    by_contra hc
    have hc : T = 0 := by omega
    have hA2 := h.budget_large
    rw [hc, pow_zero] at hA2
    have : y ≤ y ^ 399 := le_self_pow₀ b2 (by norm_num)
    linarith [h.y10]
  constructor
  · have k1 := wave_le hb.1 h.ρ1 hb.2 (T + 1) v
    rw [hv, mul_one] at k1
    refine k1.trans ?_
    have k2 : ((T + 1 : ℕ) : ℝ) + 1 ≤ 2 * y := by push_cast; linarith [h.Ty]
    calc _ ≤ 2 * y * y := by gcongr; exact (pow_le_pow_right₀ h.ρ1 (by omega)).trans h.ρT
      _ = _ := by ring
  · have k1 := wave_le hb.1 h.ρ1 hb.2 T v
    rw [hv, mul_one] at k1
    have k2 : 1 / l ≤ 1 := by rw [div_le_one hl0]; exact h.l1.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc _ ≤ 1 * (y * y) := by
          refine mul_le_mul k2 (k1.trans ?_) (norm_nonneg _) zero_le_one
          gcongr
          · exact h.Ty
          · exact (pow_le_pow_right₀ h.ρ1 (by omega)).trans h.ρT
      _ = _ := by ring

/-- The approximate eigenvector equation. -/
lemma aim_near {v : Vec d} (hv : ‖v‖ = 1) {W : Flat d} (hb : Bounded ρ W)
    (h1 : Entries T (2 * y ^ 2 / √d) v W) :
    ‖act (W + l • tens v v) (aim l T v W) - (l + 1 / l) • aim l T v W‖ ≤ 2 * (1 / y ^ 2) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have hy10 := h.y10
  have hl0 : 0 < l := by linarith [h.l1]
  obtain ⟨z1, z2⟩ := h.last_waves hv hb
  have hgv := h.aim_overlap hv hb h1
  have hlT : y ^ 199 ≤ l ^ T := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (y ^ 199) ^ 2 = y ^ 398 := by ring
      _ ≤ y ^ 399 := pow_le_pow_right₀ b2 (by norm_num)
      _ ≤ _ := h.budget_large
      _ = _ := by ring
  have hlT2 : (1 / l) ^ T * (3 * y ^ 2) ≤ 1 / y ^ 2 := by
    rw [one_div, inv_pow, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine le_trans ?_ hlT
    calc 3 * y ^ 2 * y ^ 2 ≤ y * y ^ 2 * y ^ 2 := by gcongr; linarith
      _ = y ^ 5 := by ring
      _ ≤ _ := pow_le_pow_right₀ b2 (by norm_num)
  have e3 : act (W + l • tens v v) (aim l T v W) - (l + 1 / l) • aim l T v W
      = (1 / l) ^ T • (wave (actL W) (T + 1) v - (1 / l) • wave (actL W) T v)
        + (l * (⟪aim l T v W, v⟫ - 1)) • v := by
    have k1 := aim_eigen l hl0.ne' T v W
    rw [act_spiked, add_sub_right_comm, k1, real_inner_comm]
    module
  have e4 : l * (y ^ 7 / √d) ≤ 1 / y ^ 2 := by
    calc l * (y ^ 7 / √d) ≤ y * (y ^ 7 / √d) := by gcongr; exact h.ly
      _ = y ^ 8 / √d := by ring
      _ ≤ _ := h.tiny (by norm_num)
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hv, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hl0,
    abs_of_pos (by positivity : 0 < (1 / l) ^ T)]
  have k1 : (1 / l) ^ T * ‖wave (actL W) (T + 1) v - (1 / l) • wave (actL W) T v‖ ≤ (1 / l) ^ T * (3 * y ^ 2) := by
    gcongr
    exact (norm_sub_le _ _).trans (by linarith)
  have k2 : l * |⟪aim l T v W, v⟫ - 1| ≤ l * (y ^ 7 / √d) := by gcongr
  linarith

/-- **The good event for the leading eigenvector.** -/
lemma mem_goodSet {v : Vec d} (hv : ‖v‖ = 1) {W : Flat d} (hb : Bounded ρ W)
    (h1 : Entries T (2 * y ^ 2 / √d) v W) : (v, W) ∈ goodSet d l T (ρ + 1 / ρ) (1 / y) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have hy10 := h.y10
  obtain ⟨n1, n2⟩ := h.aim_numbers hv hb h1
  have n3 := h.aim_near hv hb h1
  have hg1 : 1 / 2 ≤ ‖aim l T v W‖ := by
    by_contra hc
    have := norm_nonneg (aim l T v W)
    nlinarith [not_le.1 hc]
  have hτ : 10 * (1 / y ^ 2) ≤ 1 / y := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) b1]; nlinarith
  have hy20 : 0 < 1 / y ^ 2 := by positivity
  refine ⟨hv, hb.1, fun u => ?_, by change 0 < ‖aim l T v W‖; linarith, n3.trans ?_, n2.trans ?_⟩
  · calc ⟪u, act W u⟫ ≤ ‖u‖ * ‖act W u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * ((ρ + 1 / ρ) * ‖u‖) := by gcongr; exact hb.2 u
      _ = _ := by ring
  · calc 2 * (1 / y ^ 2) ≤ 10 * (1 / y ^ 2) * (1 / 2) := by linarith
      _ ≤ 1 / y * ‖aim l T v W‖ := by gcongr
  · calc 5 * (1 / y ^ 2) = 10 * (1 / y ^ 2) * (1 / 2) := by ring
      _ ≤ 1 / y * ‖aim l T v W‖ ^ 2 := by gcongr

/-- The good event has high probability for every fixed spike. -/
lemma goodSet_prob {v : Vec d} (hv : ‖v‖ = 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : goeFlat d {W | ¬ Bounded ρ W} ≤ ENNReal.ofReal β) :
    goeFlat d {W | (v, W) ∉ goodSet d l T (ρ + 1 / ρ) (1 / y)} ≤ ENNReal.ofReal (β + 101 / y) := by
  have b1 := h.sizes.1
  refine (measure_mono fun W hW => ?_).trans (meas_or _ hβ0 (by positivity) hβ (h.entries_prob v))
  change ¬ Bounded ρ W ∨ ¬ Entries T (2 * y ^ 2 / √d) v W
  by_contra hc
  simp only [not_or, not_not] at hc
  exact hW (h.mem_goodSet hv hc.1 hc.2)

end FWin

end AdaptiveSpike
