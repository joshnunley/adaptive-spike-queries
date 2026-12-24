import SpikeSmall
import SpikeAny

/-! # The error of the comparison is polynomially small: the choice of the parameters -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

/-- The scale of the polynomial errors. -/
noncomputable def scale (d : ℕ) : ℝ := (d : ℝ) ^ (1 / 400 : ℝ)

lemma scale_pow (d : ℕ) : scale d ^ 400 = d := by
  rw [scale, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
  norm_num

lemma scale_nonneg (d : ℕ) : 0 ≤ scale d := Real.rpow_nonneg (Nat.cast_nonneg d) _

lemma sqrt_scale (d : ℕ) : √(d : ℝ) = scale d ^ 200 := by
  rw [← scale_pow d, show scale d ^ 400 = (scale d ^ 200) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg (scale_nonneg d) _)]

lemma tendsto_scale : Filter.Tendsto scale Filter.atTop Filter.atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- The probability that a coupled length is far from its normal variable. -/
noncomputable def coupleErr (y : ℝ) : ℝ := 3 / y ^ 30

/-- The normal approximation of the lengths holds at all dates. -/
theorem coupled_scale {d T : ℕ} {x f : ℕ → (ℕ → Vec d) → Vec d} {P : ℕ → (ℕ → Vec d) → ℕ → Vec d}
    {k : ℕ → ℕ} (h : Flow T x f P k) (hy : 3 ≤ scale d) (hT : (T : ℝ) ≤ scale d) :
    Coupled T P k (1 / scale d ^ 10) (coupleErr (scale d)) := by
  intro j hj n
  set y := scale d with hydef
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hd : (d : ℝ) = y ^ 400 := (scale_pow d).symm
  have hk := h.kl j hj
  have hkT : (k j : ℝ) ≤ 2 * T := by
    have : k j ≤ 2 * T := by omega
    exact_mod_cast this
  have hbig : 4 * y ≤ y ^ 400 := by
    calc 4 * y ≤ y ^ 2 * y := by gcongr; nlinarith
      _ = y ^ 3 := by ring
      _ ≤ y ^ 400 := pow_le_pow_right₀ hy1 (by norm_num)
  have hkd : k j ≤ d := by
    have : (k j : ℝ) ≤ d := by rw [hd]; linarith
    exact_mod_cast this
  have hh : ((d - k j : ℕ) : ℝ) = y ^ 400 - k j := by rw [Nat.cast_sub hkd, hd]
  have hh2 : y ^ 400 / 2 ≤ ((d - k j : ℕ) : ℝ) := by rw [hh]; linarith
  have hh0 : 0 < d - k j := by
    have : (0 : ℝ) < ((d - k j : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hh2
    exact_mod_cast this
  have hs : y ^ 200 / 2 ≤ √((d - k j : ℕ) : ℝ) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hh2)
    have : 0 ≤ y ^ 400 := by positivity
    calc (y ^ 200 / 2) ^ 2 = y ^ 400 / 4 := by ring
      _ ≤ _ := by linarith
  have p1 : ∀ m : ℕ, m ≠ 0 → 3 ≤ y ^ m := fun m hm => hy.trans (le_self_pow₀ hy1 hm)
  have p2 : ∀ m : ℕ, (3 : ℝ) ^ m ≤ y ^ m := fun m => pow_le_pow_left₀ (by norm_num) hy m
  have hlog : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    exact (Real.exp_one_lt_three.le).trans hy
  set M' := √(120 * Real.log y) - 1 with hM'
  have hq0 : 0 ≤ 120 * Real.log y := by linarith
  have hsq : (M' + 1) ^ 2 = 120 * Real.log y := by
    rw [hM', sub_add_cancel, Real.sq_sqrt hq0]
  have h10 : 10 ≤ √(120 * Real.log y) := Real.le_sqrt_of_sq_le (by linarith)
  have hM'9 : 9 ≤ M' := by linarith
  have hexp : Real.exp (-(M' + 1) ^ 2 / 2) = 1 / y ^ 60 := by
    rw [hsq, show -(120 * Real.log y) / 2 = -(60 * Real.log y) by ring, Real.exp_neg, one_div]
    congr 1
    rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hy0]
  have hexp2 : Real.exp (-M' ^ 2 / 2) ≤ 1 / y ^ 30 := by
    have h1 : 60 * Real.log y ≤ M' ^ 2 := by nlinarith
    calc Real.exp (-M' ^ 2 / 2) ≤ Real.exp (-(30 * Real.log y)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = _ := by
        rw [Real.exp_neg, one_div]
        congr 1
        rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hy0]
  have hlen : lenErr (d - k j) (y ^ 40) ≤ 113 / y ^ 80 := by
    rw [lenErr]
    calc _ ≤ 97 / (y ^ 40) ^ 2 + 8 * (y ^ 40) ^ 3 / (y ^ 200 / 2) := by gcongr
      _ = _ := by field_simp; norm_num
  have hspec := (tau_spec (h := d - k j) hh0 (h.Po j hj n) (by omega)).2 (y ^ 40) M' (1 / y ^ 10)
    (one_le_pow₀ hy1) (by
      refine le_trans ?_ hs
      have := p2 2
      calc 2 * y ^ 40 ≤ (y ^ 2 / 2) * y ^ 40 := by gcongr; linarith
        _ = y ^ 42 / 2 := by ring
        _ ≤ y ^ 200 / 2 := by gcongr; norm_num) (by linarith) (by positivity)
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ hy1) (by
      refine hlen.trans_lt ?_
      rw [hexp]
      have h3 : 1 / y ^ 10 * (1 / y ^ 60 / 3) = y ^ 10 / 3 / y ^ 80 := by field_simp
      rw [h3]
      gcongr
      have := p2 10
      norm_num at this
      linarith)
  refine hspec.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [coupleErr]
  have h4 : 113 / y ^ 80 ≤ 1 / y ^ 30 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := p2 50
    calc 113 * y ^ 30 ≤ 3 ^ 50 * y ^ 30 := by gcongr; norm_num
      _ ≤ y ^ 50 * y ^ 30 := by gcongr
      _ = _ := by ring
  calc _ ≤ 2 * (1 / y ^ 30) + 1 / y ^ 30 := by gcongr; exact hlen.trans h4
    _ = _ := by ring

/-- The constant in the polynomial error. -/
noncomputable def cst (a₀ l₁ : ℝ) : ℝ := 100 * (1 + l₁) ^ 4 * (1 + 1 / (a₀ - 1)) ^ 2

lemma pow_le_mseq {a : ℝ} (ha : 0 ≤ a) (j : ℕ) : a ^ j ≤ mseq a j := by
  induction j with
  | zero => simp [mseq]
  | succ j ih => rw [mseq, pow_succ']; nlinarith [mul_le_mul_of_nonneg_left ih ha]

section Constants

variable {a₀ l₁ l : ℝ}

lemma cst_facts (ha₀ : 1 < a₀) (hl0 : 0 < l) (hl : a₀ ≤ l ^ 2) (hl₁ : l ≤ l₁) :
    100 ≤ cst a₀ l₁ ∧ l ≤ cst a₀ l₁ ∧ 2 * l ^ 2 ≤ cst a₀ l₁ ∧ 10 * (1 + 1 / (a₀ - 1)) ≤ cst a₀ l₁ ∧
      1 / (l ^ 2 - 1) ≤ 1 + 1 / (a₀ - 1) ∧ l ^ 2 / (l ^ 2 - 1) ≤ 1 + 1 / (a₀ - 1) ∧
      1 ≤ 1 + 1 / (a₀ - 1) := by
  have h0 : 0 < a₀ - 1 := by linarith
  have h1 : 0 < l ^ 2 - 1 := by linarith
  set D := 1 + 1 / (a₀ - 1) with hD
  have hD1 : 1 ≤ D := by rw [hD]; have : 0 < 1 / (a₀ - 1) := by positivity
                         linarith
  have hL : 1 ≤ 1 + l₁ := by linarith
  have hlL : l ≤ 1 + l₁ := by linarith
  have e4 : 1 ≤ (1 + l₁) ^ 4 := one_le_pow₀ hL
  have e2 : (1 + l₁) ^ 2 ≤ (1 + l₁) ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have e1 : 1 + l₁ ≤ (1 + l₁) ^ 4 := le_self_pow₀ hL (by norm_num)
  have f2 : 1 ≤ D ^ 2 := one_le_pow₀ hD1
  have f1 : D ≤ D ^ 2 := le_self_pow₀ hD1 (by norm_num)
  have g1 : (1 + l₁) ^ 4 ≤ (1 + l₁) ^ 4 * D ^ 2 := le_mul_of_one_le_right (by positivity) f2
  have g2 : D ^ 2 ≤ (1 + l₁) ^ 4 * D ^ 2 := le_mul_of_one_le_left (by positivity) e4
  have hc : cst a₀ l₁ = 100 * ((1 + l₁) ^ 4 * D ^ 2) := by rw [cst, ← hD]; ring
  have hl2 : l ^ 2 ≤ (1 + l₁) ^ 2 := pow_le_pow_left₀ hl0.le hlL 2
  have h3 : 1 / (l ^ 2 - 1) ≤ 1 / (a₀ - 1) := one_div_le_one_div_of_le h0 (by linarith)
  refine ⟨by rw [hc]; linarith, by rw [hc]; linarith, by rw [hc]; linarith, by rw [hc]; linarith,
    by linarith, ?_, hD1⟩
  have h4 : l ^ 2 / (l ^ 2 - 1) = 1 + 1 / (l ^ 2 - 1) := by field_simp; ring
  rw [h4]; linarith

end Constants

section Pieces

variable {a C D y : ℝ}

lemma eta_small {T : ℕ} (hy1 : 1 ≤ y) (hTy : (T : ℝ) ≤ y) :
    1 / y ^ 10 + 2 * T / y ^ 200 ≤ 3 / y ^ 10 := by
  have hy0 : 0 < y := by linarith
  have h1 : 2 * (T : ℝ) / y ^ 200 ≤ 2 / y ^ 10 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2 * (T : ℝ) * y ^ 10 ≤ 2 * y * y ^ 10 := by gcongr
      _ = 2 * y ^ 11 := by ring
      _ ≤ 2 * y ^ 200 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by norm_num))
          (by norm_num)
  have h2 : 1 / y ^ 10 + 2 / y ^ 10 = 3 / y ^ 10 := by ring
  linarith

lemma bad_small {T : ℕ} (hy1 : 1 ≤ y) (hTy : (T : ℝ) ≤ y) :
    √(badProb T (y ^ 2) (coupleErr y)) ≤ 11 / y := by
  have hy0 : 0 < y := by linarith
  have h1 : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  have hyy : y ≤ y ^ 2 := le_self_pow₀ hy1 (by norm_num)
  have hTT : (T : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h1 hTy 2
  have h2 : (2 * (T : ℝ) ^ 2 + 12 * T + 96) / (y ^ 2) ^ 2 ≤ 110 / y ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 2 * (T : ℝ) ^ 2 + 12 * T + 96 ≤ 110 * y ^ 2 := by linarith
    calc _ ≤ 110 * y ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  have h4 : (T : ℝ) * (3 / y ^ 30) ≤ 3 / y ^ 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc (T : ℝ) * 3 * y ^ 2 ≤ y * 3 * y ^ 2 := by gcongr
      _ = 3 * y ^ 3 := by ring
      _ ≤ 3 * y ^ 30 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by norm_num))
          (by norm_num)
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  rw [badProb, coupleErr]
  have h5 : (11 / y) ^ 2 = 110 / y ^ 2 + 3 / y ^ 2 + 8 / y ^ 2 := by ring
  have h6 : 0 ≤ 8 / y ^ 2 := by positivity
  linarith

lemma mseq_small (ha1 : 1 < a) (hy0 : 0 < y) (hD : 1 ≤ D) (hDa : a / (a - 1) ≤ D) (hDC : D ≤ C)
    {j p : ℕ} (hp : a ^ j ≤ y ^ (2 * p)) : y ^ 2 * √(mseq a j) ≤ C * y ^ (p + 2) := by
  have hD0 : 0 < D := by linarith
  have ha0 : 0 < a := by linarith
  have h1 : mseq a j ≤ (D * y ^ p) ^ 2 := by
    calc mseq a j ≤ a / (a - 1) * a ^ j := mseq_le ha1 j
      _ ≤ D ^ 2 * y ^ (2 * p) := by
          gcongr
          exact hDa.trans (le_self_pow₀ hD (by norm_num))
      _ = _ := by ring
  have h2 : √(mseq a j) ≤ D * y ^ p := (Real.sqrt_le_left (by positivity)).2 h1
  calc _ ≤ y ^ 2 * (D * y ^ p) := by gcongr
    _ = D * y ^ (p + 2) := by ring
    _ ≤ _ := by gcongr

lemma start_small (ha1 : 1 < a) (hy1 : 1 ≤ y) (hD : 1 ≤ D) (hDa : a / (a - 1) ≤ D)
    (hDC : 10 * D ≤ C) {K : ℕ} (hK : a ^ K ≤ y ^ 80) (hKy : (K : ℝ) ≤ y) :
    4 * K * √(pseq a K) + 2 ≤ C * y ^ 42 := by
  have hD0 : 0 < D := by linarith
  have ha0 : 0 < a := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : pseq a K ≤ (2 * D * y ^ 41) ^ 2 := by
    calc pseq a K ≤ a / (a - 1) * ((K + 1) * a ^ K) := pseq_le ha1 K
      _ ≤ D * ((y + y) * y ^ 80) := by gcongr
      _ = 2 * (D * y ^ 81) := by ring
      _ ≤ 4 * (D ^ 2 * y ^ 82) := by
          gcongr
          · norm_num
          · exact le_self_pow₀ hD (by norm_num)
          · norm_num
      _ = _ := by ring
  have h2 : √(pseq a K) ≤ 2 * D * y ^ 41 := (Real.sqrt_le_left (by positivity)).2 h1
  have h3 : 1 ≤ D * y ^ 42 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hy1)
  calc _ ≤ 4 * y * (2 * D * y ^ 41) + 2 := by gcongr
    _ = 8 * (D * y ^ 42) + 2 := by ring
    _ ≤ 10 * D * y ^ 42 := by linarith
    _ ≤ _ := by gcongr

lemma rest_small (ha1 : 1 < a) (hy1 : 1 ≤ y) (hCy : C ≤ y) (hC : 1 ≤ C) (haC : 2 * a ≤ C)
    (hDa : 1 / (a - 1) ≤ C) {r₀ : ℝ} (hr₀ : r₀ ≤ C * y ^ 42) {K T : ℕ} (hKT : K ≤ T)
    (hK3 : y ^ 80 / a ≤ a ^ K) (hT2 : a ^ T ≤ y ^ 202) :
    rseq a r₀ (T - K) ≤ mseq a T ∧ y ^ 2 * √(rseq a r₀ (T - K)) ≤ C * y ^ 84 := by
  have ha0 : 0 < a := by linarith
  have hy0 : 0 < y := by linarith
  have hC0 : 0 < C := by linarith
  have hsplit : a ^ (T - K) * a ^ K = a ^ T := by rw [← pow_add, Nat.sub_add_cancel hKT]
  have h3 : C ≤ C * y ^ 42 := le_mul_of_one_le_right hC0.le (one_le_pow₀ hy1)
  have hrs0 : rseq a r₀ (T - K) ≤ a ^ (T - K) * (2 * C * y ^ 42) := by
    have h1 : 0 < 1 / (a - 1) := by
      have : 0 < a - 1 := by linarith
      positivity
    calc rseq a r₀ (T - K) ≤ a ^ (T - K) * (r₀ + 1 / (a - 1)) := by rw [rseq]; linarith
      _ ≤ _ := by gcongr; linarith
  constructor
  · refine hrs0.trans (le_trans ?_ (pow_le_mseq ha0.le T))
    rw [← hsplit]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hK3) (by positivity)
    rw [le_div_iff₀ ha0]
    calc 2 * C * y ^ 42 * a = C * (2 * a) * y ^ 42 := by ring
      _ ≤ y * y * y ^ 42 := by gcongr; linarith
      _ = y ^ 44 := by ring
      _ ≤ y ^ 80 := pow_le_pow_right₀ hy1 (by norm_num)
  · have h2 : a ^ (T - K) ≤ a * y ^ 122 := by
      have h3 : a ^ (T - K) * (y ^ 80 / a) ≤ y ^ 202 := by
        calc _ ≤ a ^ (T - K) * a ^ K := by gcongr
          _ ≤ _ := by rw [hsplit]; exact hT2
      have h4 : a ^ (T - K) * (y ^ 80 / a) = a ^ (T - K) / a * y ^ 80 := by ring
      rw [h4, show y ^ 202 = y ^ 122 * y ^ 80 by ring] at h3
      have h5 := le_of_mul_le_mul_right h3 (by positivity)
      rwa [div_le_iff₀ ha0, mul_comm] at h5
    have h1 : rseq a r₀ (T - K) ≤ (C * y ^ 82) ^ 2 := by
      calc _ ≤ a ^ (T - K) * (2 * C * y ^ 42) := hrs0
        _ ≤ a * y ^ 122 * (2 * C * y ^ 42) := by gcongr
        _ = (2 * a) * (C * y ^ 164) := by ring
        _ ≤ C * (C * y ^ 164) := by gcongr
        _ = _ := by ring
    have h2 : √(rseq a r₀ (T - K)) ≤ C * y ^ 82 := (Real.sqrt_le_left (by positivity)).2 h1
    calc _ ≤ y ^ 2 * (C * y ^ 82) := by gcongr
      _ = _ := by ring

end Pieces

/-- **The parameters of the comparison** in dimension `d`, for all strengths `l` with
`a₀ ≤ l ^ 2` and `l ≤ l₁`, and all horizons `T` in the testing window. -/
theorem params_exist {a₀ l₁ : ℝ} (ha₀ : 1 < a₀) {d : ℕ} {y : ℝ} (hyd : y = scale d)
    (hy : 2000 * cst a₀ l₁ ^ 12 ≤ y) {l : ℝ} (hl0 : 0 < l) (hl : a₀ ≤ l ^ 2) (hl₁ : l ≤ l₁) {T : ℕ}
    (hTy : (T : ℝ) ≤ y) (hT1 : y ^ 80 ≤ (l ^ 2) ^ T) (hT2 : (l ^ 2) ^ T ≤ y ^ 202) :
    ∃ K, 0 < K ∧ K ≤ T ∧ y ^ 80 / l ^ 2 ≤ (l ^ 2) ^ K ∧ (l ^ 2) ^ K ≤ y ^ 80 ∧
      4 * K * √(pseq (l ^ 2) K) + 2 ≤ cst a₀ l₁ * y ^ 42 ∧
      ∀ r₀ b M : ℝ, 1 ≤ r₀ → r₀ ≤ cst a₀ l₁ * y ^ 42 → 0 < b → 0 ≤ M →
        Params T K d l r₀ (y ^ 2) (1 / y ^ 10) (coupleErr y) b M ∧
        cmpErr T K d l r₀ (y ^ 2) (1 / y ^ 10) (coupleErr y) b M
          ≤ 4000 * (cst a₀ l₁ ^ 12 / y) + 2 * Real.exp (-M ^ 2 / 2)
            + 11 / y * Real.exp (M ^ 4 * b ^ 2 / 2) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cst_facts ha₀ hl0 hl hl₁
  have hdy : (d : ℝ) = y ^ 400 := by rw [hyd]; exact (scale_pow d).symm
  have hsd : √(d : ℝ) = y ^ 200 := by rw [hyd]; exact sqrt_scale d
  generalize cst a₀ l₁ = C at *
  generalize 1 + 1 / (a₀ - 1) = D at *
  have ha1 : 1 < l ^ 2 := by linarith
  have ha0 : 0 < l ^ 2 := by linarith
  have hC1 : 1 ≤ C := by linarith
  have hC12 : C ≤ C ^ 12 := le_self_pow₀ hC1 (by norm_num)
  have hCy : C ≤ y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hd0r : (0 : ℝ) < d := by rw [hdy]; positivity
  have hd0 : 0 < d := by exact_mod_cast hd0r
  have hay : l ^ 2 ≤ y ^ 80 := le_trans (by linarith) (le_self_pow₀ hy1 (by norm_num : 80 ≠ 0))
  obtain ⟨K, hK1, hK2⟩ := exists_nat_pow_near (one_le_pow₀ hy1 : 1 ≤ y ^ 80) ha1
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h] at hK2; simp at hK2; linarith
    · exact h
  have hKT : K ≤ T := (pow_le_pow_iff_right₀ ha1).1 (hK1.trans hT1)
  have hKy : (K : ℝ) ≤ y := (by exact_mod_cast hKT : (K : ℝ) ≤ T).trans hTy
  have hK3 : y ^ 80 / l ^ 2 ≤ (l ^ 2) ^ K := by
    rw [div_le_iff₀ ha0, ← pow_succ]; exact hK2.le
  refine ⟨K, hK0, hKT, hK3, hK1, start_small ha1 hy1 c7 c6 c4 hK1 hKy,
    fun r₀ b M hr1 hr₀ hb hM => ?_⟩
  have hβ := mseq_small ha1 hy0 c7 c6 (by linarith : D ≤ C) (p := 101) hT2
  have hβ₀ := mseq_small ha1 hy0 c7 c6 (by linarith : D ≤ C) (p := 40) hK1
  obtain ⟨hrs, hrr⟩ := rest_small ha1 hy1 hCy hC1 c3 (by linarith) hr₀ hKT hK3 hT2
  have hη := eta_small hy1 hTy
  rw [← hsd] at hη
  have hy10 : y ≤ y ^ 10 := le_self_pow₀ hy1 (by norm_num)
  have hη' : 1 / y ^ 10 + 2 * T / √(d : ℝ) ≤ C / y ^ 10 :=
    hη.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hη1 : 1 / y ^ 10 + 2 * T / √(d : ℝ) ≤ 1 := hη.trans (by
    rw [div_le_one (by positivity)]; linarith)
  obtain ⟨x0, x1⟩ := expErr_small (T := T) hy1 hC1 hl0.le c2 hTy (by positivity) hβ (by positivity)
    hβ₀ (by positivity) hrr (by positivity) hη' hdy hsd
  have hrel := relErr_small (T := T) hy1 hC1 hl0.le c2 hTy (by positivity) hβ hdy hsd
  have hsb := bad_small hy1 hTy
  have e1 : 2000 * (C ^ 12 / y) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hy0]; exact hy
  constructor
  · exact {
      d0 := hd0
      K0 := hK0
      l0 := hl0
      l1 := ha1
      r1 := hr1
      X4 := by nlinarith
      η0 := by positivity
      η1 := hη1
      p0 := by unfold coupleErr; positivity
      b0 := hb
      M0 := hM
      Xd := by
        rw [hsd, hdy, le_div_iff₀ (by norm_num)]
        calc y ^ 2 * y ^ 200 * 2 ≤ y ^ 2 * y ^ 200 * y := by gcongr; linarith
          _ = y ^ 203 := by ring
          _ ≤ y ^ 400 := pow_le_pow_right₀ hy1 (by norm_num)
      rs := hrs
      rel := by
        refine hrel.trans ?_
        rw [div_le_iff₀ (by positivity)]
        have h1 : C ^ 4 ≤ C ^ 12 := pow_le_pow_right₀ hC1 (by norm_num)
        have h2 : y ≤ y ^ 193 := le_self_pow₀ hy1 (by norm_num)
        linarith
      e0 := x0
      e1 := x1.trans e1 }
  · rw [cmpErr]
    have h1 := mul_le_mul_of_nonneg_right hsb (Real.exp_pos (M ^ 4 * b ^ 2 / 2)).le
    linarith

end AdaptiveSpike
