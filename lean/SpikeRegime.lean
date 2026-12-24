import SpikeAttain

/-! # The regimes of the horizon, uniformly in the strength of the spike -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

lemma exists_tail {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ 2 * Real.exp (-M ^ 2 / 2) ≤ ε := by
  have h1 : Tendsto (fun M : ℝ => 2 * Real.exp (-M ^ 2 / 2)) atTop (nhds 0) := by
    have h2 : Tendsto (fun M : ℝ => -M ^ 2 / 2) atTop atBot := by
      have h3 : Tendsto (fun M : ℝ => M ^ 2 / 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
      refine (tendsto_neg_atTop_atBot.comp h3).congr fun M => ?_
      simp only [Function.comp]; ring
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul 2
  obtain ⟨M, h2, h3⟩ := ((h1.eventually (ge_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
  exact ⟨M, h3, h2⟩

lemma scale_large (Y : ℝ) : ∃ D : ℕ, ∀ d ≥ D, Y ≤ scale d :=
  eventually_atTop.1 (tendsto_scale.eventually_ge_atTop Y)

/-- The error of the comparison vanishes uniformly for bounded signals. -/
lemma rate_small (a₀ l₁ B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ D : ℕ, ∀ d ≥ D, ∀ b, 0 ≤ b → b ≤ B → rate a₀ l₁ d b M ≤ ε := by
  obtain ⟨M, hM0, hM⟩ := exists_tail (half_pos hε)
  set c := 4000 * cst a₀ l₁ ^ 12 + 11 * Real.exp (M ^ 4 * B ^ 2 / 2) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ cst a₀ l₁ ^ 12 := Even.pow_nonneg (by decide) _
    positivity
  obtain ⟨D, hD⟩ := scale_large (2 * c / ε + 1)
  refine ⟨M, hM0, D, fun d hd b hb hbB => ?_⟩
  have h1 := hD d hd
  have h0 : 0 < scale d := lt_of_lt_of_le (by positivity) h1
  have h2 : c / scale d ≤ ε / 2 := by
    rw [div_le_iff₀ h0]
    have : 2 * c / ε ≤ scale d := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  have h3 : Real.exp (M ^ 4 * b ^ 2 / 2) ≤ Real.exp (M ^ 4 * B ^ 2 / 2) := by gcongr
  have h4 : 11 / scale d * Real.exp (M ^ 4 * b ^ 2 / 2) ≤ 11 / scale d * Real.exp (M ^ 4 * B ^ 2 / 2) := by
    gcongr
  have h5 : c / scale d = 4000 * (cst a₀ l₁ ^ 12 / scale d)
      + 11 / scale d * Real.exp (M ^ 4 * B ^ 2 / 2) := by rw [hc]; ring
  rw [rate]
  linarith

/-- For large dimension, a horizon of polynomial growth is short. -/
lemma horizon_short {a₀ : ℝ} (ha₀ : 1 < a₀) : ∃ Y : ℝ, 1 ≤ Y ∧ ∀ y ≥ Y, ∀ a ≥ a₀, ∀ T : ℕ,
    a ^ T ≤ y ^ 202 → (T : ℝ) ≤ y := by
  have hlog : 0 < Real.log a₀ := Real.log_pos ha₀
  have h1 := Real.isLittleO_log_id_atTop.def (show 0 < Real.log a₀ / 202 by positivity)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop 1))
  refine ⟨max Y 1, le_max_right _ _, fun y hy a ha T hT => ?_⟩
  obtain ⟨h2, h3⟩ := hY y ((le_max_left _ _).trans hy)
  have hy0 : 0 < y := by linarith
  rw [Real.norm_eq_abs, id, Real.norm_of_nonneg hy0.le] at h2
  have h4 : a₀ ^ T ≤ y ^ 202 := (pow_le_pow_left₀ (by linarith) ha T).trans hT
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow, Real.log_pow] at h5
  have h6 := (le_abs_self _).trans h2
  push_cast at h5
  have h7 : T * Real.log a₀ ≤ y * Real.log a₀ := by linarith
  exact le_of_mul_le_mul_right h7 hlog

lemma signal_le_pow {a₀ l₁ l : ℝ} {d : ℕ} (ha₀ : 1 < a₀) (hl0 : 0 < l) (hl : a₀ ≤ l ^ 2) (hl₁ : l ≤ l₁)
    (hy : 1 ≤ scale d) (hd : 0 < d) (T : ℕ) :
    signal l d T ≤ (1 + 1 / (a₀ - 1)) ^ 2 * ((l ^ 2) ^ T / scale d ^ 200) := by
  obtain ⟨-, -, -, -, -, c6, c7⟩ := cst_facts ha₀ hl0 hl hl₁
  have hl1 : 1 < l ^ 2 := by linarith
  have h1 : 0 < l ^ 2 - 1 := by linarith
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd2 : (d : ℝ) = (scale d ^ 200) ^ 2 := by rw [← sqrt_scale, Real.sq_sqrt hdr.le]
  have hy0 : 0 < scale d := by linarith
  rw [signal_eq hl1 hd]
  set D := 1 + 1 / (a₀ - 1)
  have h2 : √(l ^ 2 / (l ^ 2 - 1) / (2 * d)) ≤ D / scale d ^ 200 := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    rw [div_pow, ← hd2]
    have h3 : l ^ 2 / (l ^ 2 - 1) ≤ D ^ 2 := c6.trans (le_self_pow₀ c7 (by norm_num))
    gcongr
    linarith
  calc _ ≤ D / scale d ^ 200 * (D * (l ^ 2) ^ T) := by gcongr
    _ = _ := by ring

lemma pow_le_signal {l : ℝ} {d : ℕ} (hl1 : 1 < l ^ 2) (hd : 0 < d) (T : ℕ) :
    (l ^ 2) ^ T ≤ 2 * signal l d T * scale d ^ 200 := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 1 / l ^ 2 < 1 := by rw [div_lt_one (by linarith)]; exact hl1
  have h2 : 0 < 1 / l ^ 2 := by positivity
  have h3 : 0 < √(2 * d * (1 - 1 / l ^ 2) ^ 3) := Real.sqrt_pos.2 (by
    have : 0 < 1 - 1 / l ^ 2 := by linarith
    positivity)
  have h4 : √(2 * d * (1 - 1 / l ^ 2) ^ 3) ≤ 2 * √(d : ℝ) := by
    rw [show 2 * √(d : ℝ) = √(4 * d) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    have h5 : (1 - 1 / l ^ 2) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  have h5 : (l ^ 2) ^ T = signal l d T * √(2 * d * (1 - 1 / l ^ 2) ^ 3) := by
    rw [signal, div_mul_cancel₀ _ h3.ne']
  have h6 := (signal_pos (T := T) hl1 hd).le
  rw [← sqrt_scale]
  calc _ = signal l d T * √(2 * d * (1 - 1 / l ^ 2) ^ 3) := h5
    _ ≤ signal l d T * (2 * √(d : ℝ)) := by gcongr
    _ = _ := by ring

/-- Longer horizons with a moderate signal lie in the window. -/
theorem window_wide {a₀ : ℝ} (l₁ : ℝ) (ha₀ : 1 < a₀) :
    ∃ D : ℕ, ∀ d ≥ D, 0 < d ∧ ∀ l, 0 < l → a₀ ≤ l ^ 2 → l ≤ l₁ → ∀ T,
      scale d ^ 80 < (l ^ 2) ^ T → 2 * signal l d T ≤ scale d → Window a₀ l₁ l d T := by
  obtain ⟨Y, hY1, hY⟩ := horizon_short ha₀
  obtain ⟨D, hD⟩ := scale_large (Y + 2000 * cst a₀ l₁ ^ 12 + 1)
  refine ⟨D, fun d hd => ?_⟩
  have hC12 : 0 ≤ cst a₀ l₁ ^ 12 := Even.pow_nonneg (by decide) _
  have h1 := hD d hd
  have hy1 : 1 ≤ scale d := by linarith
  have hy0 : 0 < scale d := by linarith
  have hd0 : 0 < d := by
    have h2 : 0 < scale d ^ 400 := by positivity
    rw [scale_pow] at h2
    exact_mod_cast h2
  refine ⟨hd0, fun l hl0 hl hl₁ T hT hB => ?_⟩
  have hl1 : 1 < l ^ 2 := by linarith
  have h2 : (l ^ 2) ^ T ≤ scale d ^ 202 := by
    have hs := signal_pos (T := T) hl1 hd0
    calc _ ≤ 2 * signal l d T * scale d ^ 200 := pow_le_signal hl1 hd0 T
      _ ≤ (scale d * scale d) * scale d ^ 200 := by
          gcongr
          · linarith
          · linarith
      _ = _ := by ring
  exact ⟨ha₀, hl0, hl, hl₁, by linarith, hY _ (by linarith) _ hl _ h2, hT, h2⟩

/-- **The regimes of the horizon.** Short horizons are contained in the window of a horizon with a
small signal, and longer horizons with a bounded signal lie in the window. -/
theorem regimes {a₀ : ℝ} (l₁ B : ℝ) {ε : ℝ} (ha₀ : 1 < a₀) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, 0 < d ∧ ∀ l, 0 < l → a₀ ≤ l ^ 2 → l ≤ l₁ → ∀ T,
      ((l ^ 2) ^ T ≤ scale d ^ 80 → ∃ T' ≥ T, Window a₀ l₁ l d T' ∧ signal l d T' ≤ ε) ∧
      (scale d ^ 80 < (l ^ 2) ^ T → signal l d T ≤ B → Window a₀ l₁ l d T) := by
  obtain ⟨Y, hY1, hY⟩ := horizon_short ha₀
  obtain ⟨D, hD⟩ := scale_large (Y + 2000 * cst a₀ l₁ ^ 12 + 2 * |B| + cst a₀ l₁ / ε + 1 + l₁ ^ 2)
  refine ⟨D, fun d hd => ?_⟩
  have hC12 : 0 ≤ cst a₀ l₁ ^ 12 := Even.pow_nonneg (by decide) _
  have hC0 : 0 ≤ cst a₀ l₁ := by unfold cst; positivity
  have hBn := abs_nonneg B
  have hCe : 0 ≤ cst a₀ l₁ / ε := by positivity
  have hl₁2 := sq_nonneg l₁
  have h1 := hD d hd
  have hy1 : 1 ≤ scale d := by linarith
  have hy0 : 0 < scale d := by linarith
  have hd0 : 0 < d := by
    have h2 : 0 < scale d ^ 400 := by positivity
    rw [scale_pow] at h2
    exact_mod_cast h2
  refine ⟨hd0, fun l hl0 hl hl₁ T => ?_⟩
  obtain ⟨c1, -, -, c4, -, -, c7⟩ := cst_facts ha₀ hl0 hl hl₁
  have hl1 : 1 < l ^ 2 := by linarith
  have hll : l ^ 2 ≤ l₁ ^ 2 := pow_le_pow_left₀ hl0.le hl₁ 2
  constructor
  · intro hT
    obtain ⟨K, hK1, hK2⟩ := exists_nat_pow_near (one_le_pow₀ hy1 : 1 ≤ scale d ^ 80) hl1
    have h2 : (l ^ 2) ^ (K + 1) ≤ scale d ^ 81 := by
      rw [pow_succ, pow_succ (scale d)]
      gcongr
      linarith
    have h3 : (l ^ 2) ^ (K + 1) ≤ scale d ^ 202 := h2.trans (pow_le_pow_right₀ hy1 (by norm_num))
    refine ⟨K + 1, (pow_le_pow_iff_right₀ hl1).1 (hT.trans hK2.le), ⟨ha₀, hl0, hl, hl₁, by linarith,
      hY _ (by linarith) _ hl _ h3, hK2, h3⟩, ?_⟩
    refine (signal_le_pow ha₀ hl0 hl hl₁ hy1 hd0 _).trans ?_
    have h4 : (1 + 1 / (a₀ - 1)) ^ 2 ≤ cst a₀ l₁ := by
      rw [cst]
      have h5 : 1 ≤ 100 * (1 + l₁) ^ 4 := by
        have : 1 ≤ (1 + l₁) ^ 4 := one_le_pow₀ (by linarith)
        linarith
      exact le_mul_of_one_le_left (by positivity) h5
    calc _ ≤ cst a₀ l₁ * (scale d ^ 81 / scale d ^ 200) := by gcongr
      _ ≤ cst a₀ l₁ * (1 / scale d) := mul_le_mul_of_nonneg_left (pow_gap hy1 (by norm_num)) hC0
      _ = cst a₀ l₁ / scale d := by ring
      _ ≤ ε := by
        rw [div_le_iff₀ hy0]
        have h5 : cst a₀ l₁ / ε ≤ scale d := by linarith
        rwa [div_le_iff₀ hε, mul_comm] at h5
  · intro hT hB
    have h2 : (l ^ 2) ^ T ≤ scale d ^ 202 := by
      have hs := signal_pos (T := T) hl1 hd0
      calc _ ≤ 2 * signal l d T * scale d ^ 200 := pow_le_signal hl1 hd0 T
        _ ≤ (scale d * scale d) * scale d ^ 200 := by
            gcongr
            · linarith
            · linarith [le_abs_self B]
        _ = _ := by ring
    exact ⟨ha₀, hl0, hl, hl₁, by linarith, hY _ (by linarith) _ hl _ h2, hT, h2⟩

end AdaptiveSpike
