import SpikeAttain

/-! # Two scores of the same Lanczos products, tuned to different strengths -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- A combination of the two new normal variables of date `j`, with deterministic weights. -/
noncomputable def linA (u : Vec d) (a b : ℕ → ℝ) (j : ℕ) (n : ℕ → Vec d) : ℝ :=
  a j * ⟪n j, kry u n j⟫ + b j * newY (cutKry u) (fun j => j + 1) n j

theorem incr_lin (u : Vec d) {K T : ℕ} (hT : 2 * T ≤ d) (hT0 : 0 < T) (hK : K ≤ T) (a b : ℕ → ℝ) {β : ℝ}
    (hβ : ∑ j ∈ Finset.Ico K T, (a j ^ 2 + b j ^ 2) ≤ β ^ 2) :
    Incr (stdGaussian (Vec d)) K T (linA u a b) (fun j _ => a j ^ 2 + b j ^ 2) β where
  KT := hK
  Am j := by
    have h1 : Measurable fun n : ℕ → Vec d => ⟪n j, kry u n j⟫ :=
      Measurable.inner (𝕜 := ℝ) (measurable_pi_apply j) ((flow_kry u hT hT0).xm j)
    have h2 := (flow_kry u hT hT0).measurable_newY j
    unfold linA
    exact (h1.const_mul _).add (h2.const_mul _)
  vm j := measurable_const
  Ab j _ hj n n' hn := by
    have h1 : kry u n j = kry u n' j := kry_before u j n n' fun i hi => hn i (by omega)
    have h2 := (flow_kry u hT hT0).Pb j hj n n' fun i hi => hn i (by omega)
    rw [linA, linA, newY, newY, h1, h2, hn j (by omega)]
  vb j _ _ n n' _ := rfl
  v0 j n := by positivity
  sum n := hβ
  law j _ hj n F hF := by
    have hup : ∀ z, ∀ i < j, Function.update n j z i = n i := fun z i hi =>
      Function.update_of_ne (by omega) _ _
    have ho := (flow_kry u hT hT0).Po j hj n
    have hA : ∀ z, linA u a b j (Function.update n j z)
        = ⟪z, a j • kry u n j⟫ + b j * tau (d - (j + 1)) ‖resid (cutKry u j n) (j + 1) z‖ := fun z => by
      have h1 : kry u (Function.update n j z) j = kry u n j := kry_before u j _ _ (hup z)
      have h2 : cutKry u j (Function.update n j z) = cutKry u j n :=
        (flow_kry u hT hT0).Pb j hj _ _ (hup z)
      rw [linA, newY, h1, h2, Function.update_self, inner_smul_right]
    simp_rw [hA]
    have hw : resid (cutKry u j n) (j + 1) (a j • kry u n j) = 0 := by
      have h1 : resid (cutKry u j n) (j + 1) (kry u n j) = 0 := (flow_kry u hT hT0).Px j hj n j le_rfl
      rw [map_smul, h1, smul_zero]
    rw [gain_law ho hw (measurable_tau _) (tau_spec (by omega) ho (by omega)).1 _ F hF]
    congr 1
    ext s
    congr 3
    rw [norm_smul, (kry_ortho u n).norm (by omega), Real.norm_eq_abs, mul_one, sq_abs]

/-- The tail of a combination with a small variance. -/
theorem lin_tail (u : Vec d) {K T : ℕ} (hT : 2 * T ≤ d) (hT0 : 0 < T) (hK : K ≤ T) (a b : ℕ → ℝ) {τ : ℝ}
    (h : ∑ j ∈ Finset.Ico K T, (a j ^ 2 + b j ^ 2) ≤ τ) :
    draws (stdGaussian (Vec d)) {n | 1 < total (linA u a b) K T n}
      ≤ ENNReal.ofReal (2 * Real.exp (-(1 / τ) / 2)) := by
  set S := ∑ j ∈ Finset.Ico K T, (a j ^ 2 + b j ^ 2) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  rcases hS0.eq_or_lt with h0 | h0
  · have h1 : ∀ n, total (linA u a b) K T n = 0 := fun n => by
      refine Finset.sum_eq_zero fun j hj => ?_
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 (hS ▸ h0.symm) j hj
      have h3 : a j = 0 := by nlinarith [sq_nonneg (a j), sq_nonneg (b j)]
      have h4 : b j = 0 := by nlinarith [sq_nonneg (a j), sq_nonneg (b j)]
      rw [linA, h3, h4, zero_mul, zero_mul, add_zero]
    have h2 : {n : ℕ → Vec d | 1 < total (linA u a b) K T n} = ∅ := by
      ext n
      simp [h1 n]
    rw [h2, measure_empty]
    exact zero_le
  · have hb : 0 < √S := Real.sqrt_pos.2 h0
    have hi := incr_lin u hT hT0 hK a b (β := √S) (by rw [Real.sq_sqrt hS0])
    have hpad : ∀ n s, padded (linA u a b) (fun j _ => a j ^ 2 + b j ^ 2) K T (√S) (n, s)
        = total (linA u a b) K T n / √S := fun n s => by
      have h1 : total (fun j (_ : ℕ → Vec d) => a j ^ 2 + b j ^ 2) K T n = S := rfl
      rw [padded, h1, Real.sq_sqrt hS0, sub_self, Real.sqrt_zero, zero_mul, add_zero]
    have mS : MeasurableSet {z : ℝ | 1 / √S < z} := measurableSet_lt measurable_const measurable_id
    have h1 := padded_law hi hb ({z : ℝ | 1 / √S < z}.indicator 1) (measurable_one.indicator mS)
    simp_rw [hpad] at h1
    rw [lintegral_indicator_one mS] at h1
    have mA : Measurable (total (linA u a b) K T) := measurable_total hi.Am K T
    have mE : MeasurableSet {n | 1 < total (linA u a b) K T n} := measurableSet_lt measurable_const mA
    have h2 : ∀ n, ∫⁻ _, {z : ℝ | 1 / √S < z}.indicator (1 : ℝ → ℝ≥0∞) (total (linA u a b) K T n / √S)
        ∂(gaussianReal 0 1) = {n | 1 < total (linA u a b) K T n}.indicator 1 n := fun n => by
      rw [lintegral_const, measure_univ, mul_one]
      simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, div_lt_div_iff_of_pos_right hb]
    simp_rw [h2] at h1
    rw [lintegral_indicator_one mE] at h1
    rw [h1]
    have h3 : {z : ℝ | 1 / √S < z} ⊆ {r : ℝ | 1 / √S < |r|} := fun z (hz : 1 / √S < z) => by
      have h4 : 1 / √S < |z| := hz.trans_le (le_abs_self z)
      exact h4
    refine (measure_mono h3).trans ((gauss_tail (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
    have h4 : (1 / √S) ^ 2 = 1 / S := by rw [div_pow, Real.sq_sqrt hS0, one_pow]
    rw [h4]
    have h5 : 1 / τ ≤ 1 / S := one_div_le_one_div_of_le h0 h
    gcongr

lemma cross_sum {a c : ℝ} (h : a * c ≠ 1) {K T : ℕ} (hK0 : 0 < K) :
    ∑ j ∈ Finset.Ico K T, a ^ (j - K) * c ^ (j - 1)
      = c ^ (K - 1) * (((a * c) ^ (T - K) - 1) / (a * c - 1)) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h1 : ∀ i, a ^ (K + i - K) * c ^ (K + i - 1) = c ^ (K - 1) * (a * c) ^ i := fun i => by
    rw [show K + i - K = i by omega, show K + i - 1 = (K - 1) + i by omega, pow_add, mul_pow]; ring
  simp_rw [h1]
  rw [← Finset.mul_sum, geom_sum_eq h]

lemma root_kvar {l : ℝ} (hl0 : 0 < l) (hl : 1 < l ^ 2) (hd : 0 < d) {K T : ℕ} (hK : K ≤ T) :
    √(kvar d l K T) ≤ l * mseq (l ^ 2) K * (l ^ 2) ^ (T - K) / (√(l ^ 2 - 1) * √(2 * d)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 0 < l ^ 2 - 1 := by linarith
  have h2 := mseq_pos (by linarith : 0 ≤ l ^ 2) K
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [kvar_eq hl d hK, div_pow, mul_pow (√_), Real.sq_sqrt h1.le, Real.sq_sqrt (by positivity)]
  have h3 : l ^ 2 / (l ^ 2 - 1) / (2 * d) * mseq (l ^ 2) K ^ 2 * (((l ^ 2) ^ (T - K)) ^ 2 - 1)
      = (l ^ 2 * mseq (l ^ 2) K ^ 2 * (((l ^ 2) ^ (T - K)) ^ 2 - 1)) / ((l ^ 2 - 1) * (2 * d)) := by
    field_simp
  rw [h3, mul_pow, mul_pow]
  gcongr
  linarith

lemma cross_sum' {l g : ℝ} (h : 1 < l * g) (hd : 0 < d) {K T : ℕ} (hK0 : 0 < K) :
    ∑ j ∈ Finset.Ico K T, kwt d l K j * kwt d g 1 j * (1 + l * g)
      = l * g * mseq (l ^ 2) K * mseq (g ^ 2) 1 / (2 * d)
        * ((g ^ 2) ^ (K - 1) * ((l ^ 2) ^ (T - K) * (g ^ 2) ^ (T - K) - 1) / (l * g - 1)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h3 : ∀ j, kwt d l K j * kwt d g 1 j * (1 + l * g)
      = l * g * mseq (l ^ 2) K * mseq (g ^ 2) 1 * (1 + l * g) / (2 * d)
        * ((l ^ 2) ^ (j - K) * (g ^ 2) ^ (j - 1)) := fun j => by
    rw [kwt, kwt]
    have e1 : √(d : ℝ) * √d = d := Real.mul_self_sqrt hdr.le
    have e2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc _ = l * g * mseq (l ^ 2) K * mseq (g ^ 2) 1 * (1 + l * g) * ((l ^ 2) ^ (j - K)
          * (g ^ 2) ^ (j - 1)) / ((√(2 : ℝ) * √2) * (√(d : ℝ) * √d)) := by ring
      _ = _ := by rw [e1, e2]; ring
  simp_rw [h3]
  have h5 : l ^ 2 * g ^ 2 - 1 = (l * g - 1) * (1 + l * g) := by ring
  have h7 : 0 < l * g - 1 := by linarith
  have h6 : 0 < 1 + l * g := by linarith
  have h4 : l ^ 2 * g ^ 2 ≠ 1 := fun h8 => by
    rw [h8, sub_self] at h5
    exact (mul_pos h7 h6).ne h5
  rw [← Finset.mul_sum, cross_sum h4 hK0, mul_pow, h5]
  generalize (l ^ 2) ^ (T - K) * (g ^ 2) ^ (T - K) - 1 = z
  field_simp

lemma cross_ratio {p l g A G : ℝ} (hp : 1 < p) (hl : p ≤ l) (hg : p ≤ g) (hA : 1 ≤ A) (hG : 1 ≤ G) :
    1 - ((l - g) ^ 2 / (p ^ 2 - 1) ^ 2 + 1 / A)
      ≤ √(l ^ 2 - 1) * √(g ^ 2 - 1) / (l * g - 1) * (1 - 1 / (A * G)) := by
  have hp2 : 0 < p ^ 2 - 1 := by nlinarith
  have hl2 : 1 < l ^ 2 := by nlinarith
  have hg2 : 1 < g ^ 2 := by nlinarith
  have hlg : p ^ 2 - 1 ≤ l * g - 1 := by nlinarith
  have hlg0 : 0 < l * g - 1 := by linarith
  have hα : 0 < √(l ^ 2 - 1) := Real.sqrt_pos.2 (by linarith)
  have hβ : 0 < √(g ^ 2 - 1) := Real.sqrt_pos.2 (by linarith)
  have hα2 : √(l ^ 2 - 1) ^ 2 = l ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hβ2 : √(g ^ 2 - 1) ^ 2 = g ^ 2 - 1 := Real.sq_sqrt (by linarith)
  set R := √(l ^ 2 - 1) * √(g ^ 2 - 1) / (l * g - 1) with hR
  have hR0 : 0 < R := by positivity
  have hR2 : R ^ 2 = 1 - (l - g) ^ 2 / (l * g - 1) ^ 2 := by
    rw [hR, div_pow, mul_pow, hα2, hβ2]
    field_simp
    ring
  have hR1 : R ≤ 1 := by
    have : 0 ≤ (l - g) ^ 2 / (l * g - 1) ^ 2 := by positivity
    nlinarith
  have e1 : (l - g) ^ 2 / (l * g - 1) ^ 2 ≤ (l - g) ^ 2 / (p ^ 2 - 1) ^ 2 := by gcongr
  have e2 : R * (1 / (A * G)) ≤ 1 * (1 / A) := by
    have : A ≤ A * G := by nlinarith
    gcongr
  have e3 : R ^ 2 ≤ R := by nlinarith
  linarith

lemma cross_product {α β D e x y l g A G C r δ a b : ℝ} (hα : 0 < α) (hβ : 0 < β) (hD : 0 < D)
    (hD2 : D * D = e) (hr : 0 < r) (hA : 1 ≤ A)
    (hG : 1 ≤ G) (hC : 1 ≤ C) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ l * x * A / (α * D))
    (hb : b ≤ g * y * (C * G) / (β * D)) (hδ : 1 - δ ≤ α * β / r * (1 - 1 / (A * G))) :
    (1 - δ) * (a * b) ≤ l * g * x * y / e * (C * (A * G - 1) / r) := by
  have hAG : 1 ≤ A * G := by nlinarith
  have he : 0 < e := by rw [← hD2]; positivity
  have h1 : 0 ≤ 1 - 1 / (A * G) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hAG
  have h2 : 0 ≤ α * β / r * (1 - 1 / (A * G)) := by positivity
  have h3 : a * b ≤ l * x * A / (α * D) * (g * y * (C * G) / (β * D)) :=
    mul_le_mul ha hb hb0 (ha0.trans ha)
  calc (1 - δ) * (a * b) ≤ α * β / r * (1 - 1 / (A * G)) * (a * b) :=
        mul_le_mul_of_nonneg_right hδ (mul_nonneg ha0 hb0)
    _ ≤ α * β / r * (1 - 1 / (A * G)) * (l * x * A / (α * D) * (g * y * (C * G) / (β * D))) :=
        mul_le_mul_of_nonneg_left h3 h2
    _ = α * β / r * (1 - 1 / (A * G)) * (l * x * A * (g * y * (C * G)) / (α * β * (D * D))) := by ring
    _ = _ := by
        have : 0 < A * G := by linarith
        have hA0 : 0 < A := by linarith
        have hG0 : 0 < G := by linarith
        rw [hD2]
        field_simp

/-- The correlation of two scores that are tuned to nearby strengths is close to one. -/
lemma cross_lower {p l g : ℝ} (hp : 1 < p) (hl : p ≤ l) (hg : p ≤ g) (hd : 0 < d) {K T : ℕ} (hK0 : 0 < K)
    (hK : K < T) :
    (1 - ((l - g) ^ 2 / (p ^ 2 - 1) ^ 2 + 1 / (l ^ 2) ^ (T - K)))
        * (√(kvar d l K T) * √(kvar d g 1 T))
      ≤ ∑ j ∈ Finset.Ico K T, kwt d l K j * kwt d g 1 j * (1 + l * g) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hl0 : 0 < l := by linarith
  have hg0 : 0 < g := by linarith
  have hl2 : 1 < l ^ 2 := by nlinarith
  have hg2 : 1 < g ^ 2 := by nlinarith
  have hlg0 : 1 < l * g := by nlinarith
  have hC : (g ^ 2) ^ (T - 1) = (g ^ 2) ^ (K - 1) * (g ^ 2) ^ (T - K) := by
    rw [← pow_add]; congr 1; omega
  have h2 := root_kvar hg0 hg2 hd (by omega : 1 ≤ T)
  rw [hC] at h2
  rw [cross_sum' hlg0 hd hK0]
  exact cross_product (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
    (Real.sqrt_pos.2 (by positivity)) (Real.mul_self_sqrt (by positivity)) (by linarith)
    (one_le_pow₀ hl2.le) (one_le_pow₀ hg2.le) (one_le_pow₀ hg2.le)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (root_kvar hl0 hl2 hd hK.le) h2
    (cross_ratio hp hl hg (one_le_pow₀ hl2.le) (one_le_pow₀ hg2.le))

section Mistune

variable {p l g : ℝ} (hp : 1 < p) (hl : p ≤ l) (hg : p ≤ g) {K T : ℕ} (hT : 2 * T ≤ d) (hK0 : 0 < K)
  (hK : K < T)

/-- The normalized weights of a score, extended by zero before its first date. -/
noncomputable def nwt (d : ℕ) (l : ℝ) (K T j : ℕ) : ℝ :=
  if K ≤ j then kwt d l K j / √(kvar d l K T) else 0

include hp hl hT hK0 hK in
lemma nwt_sum (f : ℕ → ℝ) : ∑ j ∈ Finset.Ico 1 T, nwt d l K T j * f j
    = (∑ j ∈ Finset.Ico K T, kwt d l K j * f j) / √(kvar d l K T) := by
  rw [Finset.sum_div]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.Ico_subset_Ico_left hK0) (fun j hj => ?_)
    fun j hj => ?_
  · rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hj
    rw [nwt, if_neg (by omega), zero_mul]
  · rw [nwt, if_pos (Finset.mem_Ico.1 hj).1]; ring

include hp hl hT hK0 hK in
lemma nwt_norm : ∑ j ∈ Finset.Ico 1 T, nwt d l K T j * (nwt d l K T j * (1 + l ^ 2)) = 1 := by
  have h1 : 0 < kvar d l K T := kvar_pos (by omega) (by linarith) hK
  rw [nwt_sum hp hl hT hK0 hK, div_eq_one_iff_eq (Real.sqrt_pos.2 h1).ne']
  have h2 : ∀ j ∈ Finset.Ico K T, kwt d l K j * (nwt d l K T j * (1 + l ^ 2))
      = kwt d l K j ^ 2 * (1 + l ^ 2) / √(kvar d l K T) := fun j hj => by
    rw [nwt, if_pos (Finset.mem_Ico.1 hj).1]; ring
  rw [Finset.sum_congr rfl h2, ← Finset.sum_div]
  exact Real.div_sqrt

include hp hl hg hT hK0 hK in
lemma mistune_var : ∑ j ∈ Finset.Ico 1 T, ((nwt d l K T j - nwt d g 1 T j) ^ 2
      + (l * nwt d l K T j - g * nwt d g 1 T j) ^ 2)
    ≤ 2 * ((l - g) ^ 2 / (p ^ 2 - 1) ^ 2 + 1 / (l ^ 2) ^ (T - K)) := by
  have hd : 0 < d := by omega
  have h1 := nwt_norm hp hl hT hK0 hK
  have h2 := nwt_norm hp hg hT one_pos (by omega : 1 < T)
  have h3 := nwt_sum hp hl hT hK0 hK (f := fun j => nwt d g 1 T j * (1 + l * g))
  have h4 : ∀ j ∈ Finset.Ico K T, kwt d l K j * (nwt d g 1 T j * (1 + l * g))
      = kwt d l K j * kwt d g 1 j * (1 + l * g) / √(kvar d g 1 T) := fun j hj => by
    have := (Finset.mem_Ico.1 hj).1
    rw [nwt, if_pos (by omega)]; ring
  rw [Finset.sum_congr rfl h4, ← Finset.sum_div, div_div] at h3
  have k1 : 0 < √(kvar d l K T) := Real.sqrt_pos.2 (kvar_pos hd (by linarith) hK)
  have k2 : 0 < √(kvar d g 1 T) := Real.sqrt_pos.2 (kvar_pos hd (by linarith) (by omega))
  have h5 := cross_lower hp hl hg hd hK0 hK
  rw [← le_div_iff₀ (by positivity), mul_comm (√(kvar d l K T)), ← h3] at h5
  have h6 : ∀ j, (nwt d l K T j - nwt d g 1 T j) ^ 2 + (l * nwt d l K T j - g * nwt d g 1 T j) ^ 2
      = nwt d l K T j * (nwt d l K T j * (1 + l ^ 2)) + nwt d g 1 T j * (nwt d g 1 T j * (1 + g ^ 2))
        - 2 * (nwt d l K T j * (nwt d g 1 T j * (1 + l * g))) := fun j => by ring
  simp_rw [h6]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, ← Finset.mul_sum]
  linarith

include hp hl hg hT hK0 hK in
/-- **Two scores of the same products**, tuned to nearby strengths, are close with high probability. -/
theorem mistune_close (u : Vec d) {τ : ℝ}
    (h : 2 * ((l - g) ^ 2 / (p ^ 2 - 1) ^ 2 + 1 / (l ^ 2) ^ (T - K)) ≤ τ) :
    draws (stdGaussian (Vec d)) {n | 1 < colStat l K T u n - colStat g 1 T u n}
      ≤ ENNReal.ofReal (2 * Real.exp (-(1 / τ) / 2)) := by
  refine le_trans (le_of_eq ?_) (lin_tail u hT (by omega) (by omega : 1 ≤ T)
    (fun j => nwt d l K T j - nwt d g 1 T j) (fun j => l * nwt d l K T j - g * nwt d g 1 T j)
    ((mistune_var hp hl hg hT hK0 hK).trans h))
  congr 1
  ext n
  have h1 := nwt_sum hp hl hT hK0 hK
    (f := fun j => ⟪n j, kry u n j⟫ + l * newY (cutKry u) (fun j => j + 1) n j)
  have h2 := nwt_sum hp hg hT one_pos (by omega : 1 < T)
    (f := fun j => ⟪n j, kry u n j⟫ + g * newY (cutKry u) (fun j => j + 1) n j)
  have h3 : colStat l K T u n - colStat g 1 T u n
      = total (linA u (fun j => nwt d l K T j - nwt d g 1 T j)
        fun j => l * nwt d l K T j - g * nwt d g 1 T j) 1 T n := by
    rw [colStat, colStat, kscore, kscore, ← h1, ← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [linA]; ring
  simp only [Set.mem_ofPred_eq, h3]

end Mistune

end AdaptiveSpike
