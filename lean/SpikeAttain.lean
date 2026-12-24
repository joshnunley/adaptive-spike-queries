import SpikeRotate

/-! # The Lanczos algorithm attains the optimal power -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

variable {d : ℕ}

lemma kvar_eq {l : ℝ} (hl : 1 < l ^ 2) (d : ℕ) {K T : ℕ} (hK : K ≤ T) :
    kvar d l K T = l ^ 2 / (l ^ 2 - 1) / (2 * d) * mseq (l ^ 2) K ^ 2
      * (((l ^ 2) ^ (T - K)) ^ 2 - 1) := by
  have h1 : l ^ 2 - 1 ≠ 0 := by linarith
  have hw : ∀ j, kwt d l K j ^ 2 = l ^ 2 / (2 * d) * mseq (l ^ 2) K ^ 2 * ((l ^ 2) ^ (j - K)) ^ 2 := by
    intro j
    rw [kwt, mul_pow, div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt (by norm_num)]
    rcases eq_or_ne (d : ℝ) 0 with h | h
    · rw [h]; simp
    · field_simp
  rw [kvar]
  induction T, hK using Nat.le_induction with
  | base => simp
  | succ T hK ih =>
    rw [Finset.sum_Ico_succ_top hK, ih, hw, show T + 1 - K = T - K + 1 by omega, pow_succ (l ^ 2)]
    generalize (l ^ 2) ^ (T - K) = z
    generalize mseq (l ^ 2) K = m
    rcases eq_or_ne (d : ℝ) 0 with h | h
    · rw [h]; simp
    · field_simp
      ring

lemma signal_eq {l : ℝ} (hl : 1 < l ^ 2) (hd : 0 < d) (T : ℕ) :
    signal l d T = √(l ^ 2 / (l ^ 2 - 1) / (2 * d)) * (l ^ 2 / (l ^ 2 - 1) * (l ^ 2) ^ T) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  unfold signal
  generalize l ^ 2 = a at *
  have h0 : 0 < a := by linarith
  have h1 : 0 < a - 1 := by linarith
  have h2 : 1 / (2 * d * (1 - 1 / a) ^ 3) = a / (a - 1) / (2 * d) * (a / (a - 1)) ^ 2 := by
    rw [show 1 - 1 / a = (a - 1) / a by field_simp]
    field_simp
  have h3 : a ^ T / √(2 * d * (1 - 1 / a) ^ 3) = √(1 / (2 * d * (1 - 1 / a) ^ 3)) * a ^ T := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
  rw [h3, h2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- The statistic of the Lanczos algorithm loses almost nothing of the signal. -/
lemma kvar_signal {l D y : ℝ} (hl : 1 < l ^ 2) (hy : 1 ≤ y) (hd : 0 < d) (hsd : √(d : ℝ) = y ^ 200)
    (hD1 : 1 ≤ D) (hD : l ^ 2 / (l ^ 2 - 1) ≤ D) (hD' : 1 / (l ^ 2 - 1) ≤ D) {K T : ℕ} (hK : K ≤ T)
    (hK1 : (l ^ 2) ^ K ≤ y ^ 80) (hK3 : y ^ 80 / l ^ 2 ≤ (l ^ 2) ^ K) (hT2 : (l ^ 2) ^ T ≤ y ^ 202) :
    √(kvar d l K T) ≤ signal l d T ∧ signal l d T ≤ √(kvar d l K T) + D ^ 2 * (l ^ 2 + 1) / y := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hy0 : 0 < y := by linarith
  have hk := kvar_eq hl d hK
  have hmK := mseq_eq hl K
  have hmK1 := mseq_pos (by linarith : 0 ≤ l ^ 2) K
  have hmK2 := mseq_le hl K
  have hsplit : (l ^ 2) ^ T = (l ^ 2) ^ K * (l ^ 2) ^ (T - K) := by
    rw [← pow_add, Nat.add_sub_cancel' hK]
  have hz1 : 1 ≤ (l ^ 2) ^ (T - K) := one_le_pow₀ hl.le
  rw [signal_eq hl hd T, hk]
  rw [hsplit] at hT2 ⊢
  rw [pow_succ (l ^ 2)] at hmK
  generalize hm : mseq (l ^ 2) K = m at *
  generalize (l ^ 2) ^ (T - K) = z at *
  generalize (l ^ 2) ^ K = w at *
  generalize l ^ 2 = a at *
  have h0 : 0 < a := by linarith
  have h1 : 0 < a - 1 := by linarith
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hK3
  have hz0 : 0 ≤ z ^ 2 - 1 := by nlinarith
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  set c := √(a / (a - 1) / (2 * d)) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hs1 : √(z ^ 2 - 1) ≤ z := (Real.sqrt_le_left (by linarith)).2 (by linarith)
  have hs2 : z - 1 ≤ √(z ^ 2 - 1) := Real.le_sqrt_of_sq_le (by nlinarith)
  constructor
  · calc c * m * √(z ^ 2 - 1) ≤ c * (a / (a - 1) * w) * z := by gcongr
      _ = _ := by ring
  · have h2 : c ≤ D / y ^ 200 := by
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      have hd2 : (d : ℝ) = (y ^ 200) ^ 2 := by rw [← hsd, Real.sq_sqrt hdr.le]
      rw [hd2, div_pow]
      have h3 : a / (a - 1) ≤ D ^ 2 := hD.trans (le_self_pow₀ hD1 (by norm_num))
      gcongr
      have : 0 < (y ^ 200) ^ 2 := by positivity
      linarith
    have h3 : z ≤ a * y ^ 122 := by
      have h4 : y ^ 80 / a * z ≤ y ^ 202 := (mul_le_mul_of_nonneg_right hK3 (by linarith)).trans hT2
      have h5 : y ^ 80 / a * z = z / a * y ^ 80 := by ring
      rw [h5, show y ^ 202 = y ^ 122 * y ^ 80 by ring] at h4
      have h6 := le_of_mul_le_mul_right h4 (by positivity)
      rwa [div_le_iff₀ h0, mul_comm] at h6
    have h4 : a / (a - 1) * (w * z) - m * √(z ^ 2 - 1) ≤ D * (z + w) := by
      have h5 : m * (z - 1) ≤ m * √(z ^ 2 - 1) := mul_le_mul_of_nonneg_left hs2 (by linarith)
      have h6 : m = a / (a - 1) * w - 1 / (a - 1) := by rw [hmK]; field_simp
      have h7 : a / (a - 1) * (w * z) - m * (z - 1) = 1 / (a - 1) * z + m := by
        linear_combination (-z) * h6
      have h8 : 1 / (a - 1) * z ≤ D * z := by gcongr
      have h9 : m ≤ D * w := hmK2.trans (by gcongr)
      linarith
    have h5 : D * (z + w) ≤ D * ((a + 1) * y ^ 122) := by
      have : y ^ 80 ≤ y ^ 122 := pow_le_pow_right₀ hy (by norm_num)
      gcongr
      linarith
    have h6 : c * (a / (a - 1) * (w * z)) - c * m * √(z ^ 2 - 1) ≤ D ^ 2 * (a + 1) / y := by
      calc _ = c * (a / (a - 1) * (w * z) - m * √(z ^ 2 - 1)) := by ring
        _ ≤ c * (D * ((a + 1) * y ^ 122)) := by gcongr; exact h4.trans h5
        _ ≤ D / y ^ 200 * (D * ((a + 1) * y ^ 122)) := by gcongr
        _ = D ^ 2 * (a + 1) * (y ^ 122 / y ^ 200) := by ring
        _ ≤ D ^ 2 * (a + 1) * (1 / y) :=
            mul_le_mul_of_nonneg_left (pow_gap hy (by norm_num)) (by positivity)
        _ = _ := by ring
    linarith

/-- The statistic of the Lanczos algorithm, tuned to the strength `l`, as a function of the columns. -/
noncomputable def colStat (l : ℝ) (K T : ℕ) (u : Vec d) (n : ℕ → Vec d) : ℝ :=
  kscore d l K T (fun j => ⟪n j, kry u n j⟫) (newY (cutKry u) (fun j => j + 1) n)

lemma measurable_lanU (u : Vec d) (j : ℕ) : Measurable (lan u j) :=
  Measurable.comp (g := fun p : Vec d × (ℕ → Vec d) => lan p.1 j p.2) (f := fun r => (u, r))
    (measurable_lan j) (by fun_prop)

lemma measurable_lanStatU (l : ℝ) (K T : ℕ) (u : Vec d) : Measurable (lanStat l K T u) :=
  Measurable.comp (g := fun p : Vec d × (ℕ → Vec d) => lanStat l K T p.1 p.2)
    (f := fun r => (u, r)) (measurable_lanStat l K T) (by fun_prop)

lemma colStat_ae {u : Vec d} (hu : ‖u‖ = 1) {T : ℕ} (hT : T < d) (l : ℝ) (K : ℕ) :
    ∀ᵐ n ∂(draws (stdGaussian (Vec d))), lanStat l K T u (fresh (lan u) T n) = colStat l K T u n := by
  filter_upwards [kry_generic u hT] with n hn
  exact lanStat_fresh hu n hT l hn

section Column

variable (u : Vec d) {l : ℝ} {K T : ℕ} (hdT : 2 * T ≤ d) (hK0 : 0 < K) (hKT : K < T) (h0 : 0 < l)
  (hl : 1 < l ^ 2)
include hdT hK0 hKT h0 hl

lemma padded_col (n : ℕ → Vec d) (s : ℝ) :
    padded (incA (fun j n => kry u n j) (fun j n => kframe u T n j) (cutKry u) (fun j => j + 1) l
      (kdir u T l K)) (incV (fun j n => kry u n j) (fun j n => kframe u T n j) l (kdir u T l K)) K T
      (√(kvar d l K T)) (n, s) = colStat l K T u n := by
  have hd : 0 < d := by omega
  rw [padded, Real.sq_sqrt (kvar_pos hd h0 hKT).le, total_incV hdT hKT l n, sub_self,
    Real.sqrt_zero, zero_mul, add_zero, total_incA hdT hKT l n]
  rfl

lemma measurable_colStat : Measurable (colStat (d := d) l K T u) := by
  have h := measurable_padded (incr_kry u hdT hK0 hKT hl)
  have h1 := h.comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
  exact (funext fun n => padded_col u hdT hK0 hKT h0 hl n 0) ▸ h1

/-- The statistic is exactly standard normal. -/
theorem colStat_law {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ n, G (colStat l K T u n) ∂(draws (stdGaussian (Vec d))) = ∫⁻ z, G z ∂(gaussianReal 0 1) := by
  have hb : 0 < √(kvar d l K T) := Real.sqrt_pos.2 (kvar_pos (by omega) h0 hKT)
  rw [← padded_law (incr_kry u hdT hK0 hKT hl) hb G hG]
  refine lintegral_congr fun n => ?_
  simp_rw [padded_col u hdT hK0 hKT h0 hl]; simp

/-- Under the null hypothesis the statistic of the Lanczos algorithm is exactly standard normal. -/
theorem null_law (hu : ‖u‖ = 1) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ W, F (lanOut l K T u W) ∂(goeFlat d) = ∫⁻ z, F z ∂(gaussianReal 0 1) := by
  unfold lanOut
  rw [null_fresh (by omega) (measurable_lanU u) (by omega : T ≤ d) (fun r => F (lanStat l K T u r))
    (hF.comp (measurable_lanStatU l K T u)), ← colStat_law u hdT hK0 hKT h0 hl hF]
  refine lintegral_congr_ae ?_
  filter_upwards [colStat_ae hu (by omega : T < d) l K] with n hn
  rw [hn]

end Column

lemma axis_kry {u : Vec d} (hu : ‖u‖ = 1) {T : ℕ} (hT : T < d) (l : ℝ) :
    ∀ᵐ n ∂(draws (stdGaussian (Vec d))),
      avgLR (axis (lan u)) l T n = avgLR (fun j n => kry u n j) l T n := by
  filter_upwards [kry_generic u hT] with n hn
  obtain ⟨-, -, h3⟩ := lan_fresh hu n hT hn le_rfl
  have h4 : ∀ i ≤ T, axis (lan u) i n = kry u n i := fun i hi => by
    rw [← dir_simR _ n hi]; exact h3 i hi
  refine lintegral_congr fun v => ?_
  congr 2
  have h5 : ∀ j < T, resid (fun j => axis (lan u) j n) (j + 1) = resid (kry u n) (j + 1) :=
    fun j hj => resid_congr fun i hi => h4 i (by omega)
  rw [logLR, logLR]
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [h4 j hj.le, h5 j hj]
    · congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [h4 j (Finset.mem_range.1 hj).le]
  · congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h4 j (Finset.mem_range.1 hj).le]

/-- **The Lanczos products and a single observation**, for each fixed start and any function of the
replies. -/
theorem kry_any {a₀ l₁ l : ℝ} {T : ℕ} (h : Window a₀ l₁ l d T) :
    ∃ K, 0 < K ∧ K < T ∧ (l ^ 2) ^ K ≤ scale d ^ 80 ∧ √(kvar d l K T) ≤ signal l d T ∧
      signal l d T ≤ √(kvar d l K T) + cst a₀ l₁ / scale d ∧
      ∀ u : Vec d, ‖u‖ = 1 → ∀ Φ : (ℕ → Vec d) → ℝ≥0∞, Measurable Φ → (∀ r, Φ r ≤ 1) →
        ∀ M : ℝ, 0 ≤ M →
          ∫⁻ n, Φ (fresh (lan u) T n) * mixLR (√(kvar d l K T)) (colStat l K T u n)
              ∂(draws (stdGaussian (Vec d)))
            ≤ ∫⁻ v, ∫⁻ W, Φ (run (lan u) (W + l • tens v v) T) ∂(goeFlat d) ∂(sphereLaw (Vec d))
              + ENNReal.ofReal (rate a₀ l₁ d (signal l d T) M) := by
  obtain ⟨K, hK0, hKT, hK3, hK1, -, hP⟩ := params_exist h.a1 rfl h.big h.l0 h.la h.ll h.Ty h.T1.le h.T2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cst_facts h.a1 h.l0 h.la h.ll
  have hl1 := h.l1
  have hd0 := h.d0
  have hdT := h.dT
  have hy1 : 1 ≤ scale d := by linarith [h.y1]
  have hKT' : K < T := (pow_lt_pow_iff_right₀ hl1).1 (hK1.trans_lt h.T1)
  obtain ⟨v1, v2⟩ := kvar_signal hl1 hy1 hd0 (sqrt_scale d) c7 c6 c5 hKT hK1 hK3 h.T2
  have hD : (1 + 1 / (a₀ - 1)) ^ 2 * (l ^ 2 + 1) ≤ cst a₀ l₁ := by
    have h1 : 0 ≤ l₁ := h.l0.le.trans h.ll
    have h2 : l ^ 2 + 1 ≤ 100 * (1 + l₁) ^ 4 := by
      have h3 : l ^ 2 ≤ l₁ ^ 2 := pow_le_pow_left₀ h.l0.le h.ll 2
      have h4 : (1 + l₁) ^ 2 ≤ (1 + l₁) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h5 : 0 ≤ (1 + l₁) ^ 4 := by positivity
      nlinarith
    rw [cst, mul_comm]
    gcongr
  have hb : 0 < √(kvar d l K T) := Real.sqrt_pos.2 (kvar_pos hd0 h.l0 hKT')
  refine ⟨K, hK0, hKT', hK1, v1, v2.trans (by gcongr), fun u hu Φ mΦ hΦ M hM => ?_⟩
  have hTd : T < d := by omega
  have hflow := flow_kry u hdT (by omega : 0 < T)
  have haim := aim_kry u hdT hK0 hKT' l
  have hinc := incr_kry u hdT hK0 hKT' hl1
  have mq := measurable_lanU u
  have haxis := axis_kry hu hTd l
  obtain ⟨hp, he⟩ := hP 1 (√(kvar d l K T)) M le_rfl (by
    have h1 : 1 ≤ scale d ^ 42 := one_le_pow₀ hy1
    nlinarith) hb hM
  have hmass : ∫⁻ n, avgLR (fun j n => kry u n j) l T n ∂(draws (stdGaussian (Vec d))) = 1 := by
    rw [← avg_mass hd0 (lan u) mq hTd.le l]
    exact (lintegral_congr_ae haxis).symm
  have key := hflow.single_lower haim hp (coupled_scale hflow (by linarith [h.y1]) h.Ty) hinc hmass
    (φ := fun n => Φ (fresh (lan u) T n)) (mΦ.comp (measurable_fresh mq T)) fun n => hΦ _
  have h1 : ∫⁻ n, ∫⁻ s, Φ (fresh (lan u) T n) * mixLR (√(kvar d l K T))
        (obs (fun j n => kry u n j) (fun j n => kframe u T n j) (cutKry u) (fun j => j + 1) l
          (kdir u T l K) K T (√(kvar d l K T)) (n, s)) ∂(gaussianReal 0 1)
        ∂(draws (stdGaussian (Vec d)))
      = ∫⁻ n, Φ (fresh (lan u) T n) * mixLR (√(kvar d l K T)) (colStat l K T u n)
        ∂(draws (stdGaussian (Vec d))) := by
    refine lintegral_congr fun n => ?_
    have : ∀ s, obs (fun j n => kry u n j) (fun j n => kframe u T n j) (cutKry u) (fun j => j + 1) l
          (kdir u T l K) K T (√(kvar d l K T)) (n, s) = colStat l K T u n :=
      padded_col u hdT hK0 hKT' h.l0 hl1 n
    simp_rw [this]; simp
  rw [h1] at key
  have h2 : ∫⁻ v, ∫⁻ W, Φ (run (lan u) (W + l • tens v v) T) ∂(goeFlat d) ∂(sphereLaw (Vec d))
      = ∫⁻ n, Φ (fresh (lan u) T n) * avgLR (fun j n => kry u n j) l T n
          ∂(draws (stdGaussian (Vec d))) := by
    rw [spiked_fresh hd0 mq hTd.le l Φ mΦ]
    refine lintegral_congr_ae ?_
    filter_upwards [haxis] with n hn'
    rw [hn']
  rw [h2]
  refine key.trans ?_
  gcongr
  refine he.trans ?_
  rw [rate]
  have h3 := h.y1
  gcongr

/-- **The Lanczos algorithm sees a single observation**, for each fixed start. -/
theorem kry_compare {a₀ l₁ l : ℝ} {T : ℕ} (h : Window a₀ l₁ l d T) :
    ∃ K, 0 < K ∧ K < T ∧ √(kvar d l K T) ≤ signal l d T ∧
      signal l d T ≤ √(kvar d l K T) + cst a₀ l₁ / scale d ∧
      ∀ u : Vec d, ‖u‖ = 1 → ∀ F : ℝ → ℝ≥0∞, Measurable F → (∀ z, F z ≤ 1) →
        ∫⁻ W, F (lanOut l K T u W) ∂(goeFlat d) = ∫⁻ z, F z ∂(gaussianReal 0 1) ∧
        ∀ M : ℝ, 0 ≤ M →
          ∫⁻ z, F z * mixLR (√(kvar d l K T)) z ∂(gaussianReal 0 1)
            ≤ ∫⁻ v, lanPow l l K T F u v ∂(sphereLaw (Vec d))
              + ENNReal.ofReal (rate a₀ l₁ d (signal l d T) M) := by
  obtain ⟨K, hK0, hKT, -, h1, h2, h3⟩ := kry_any h
  have hdT := h.dT
  refine ⟨K, hK0, hKT, h1, h2, fun u hu F hF hF1 =>
    ⟨null_law u hdT hK0 hKT h.l0 h.l1 hu hF, fun M hM => ?_⟩⟩
  have h4 := h3 u hu (fun r => F (lanStat l K T u r)) (hF.comp (measurable_lanStatU l K T u))
    (fun r => hF1 _) M hM
  rw [← colStat_law u hdT hK0 hKT h.l0 h.l1 (G := fun z => F z * mixLR (√(kvar d l K T)) z)
    (hF.mul (measurable_mixLR (√(kvar d l K T))))]
  unfold lanPow lanOut
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h4
  filter_upwards [colStat_ae hu (by omega : T < d) l K] with n hn
  rw [hn]

end AdaptiveSpike
