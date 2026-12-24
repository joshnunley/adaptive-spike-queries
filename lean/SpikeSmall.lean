import SpikeSingle

/-! # The error of the comparison is polynomially small: the exponent -/

set_option linter.unusedSectionVars false

namespace AdaptiveSpike

lemma pow_gap {y : ℝ} (hy : 1 ≤ y) {p q : ℕ} (h : p + 1 ≤ q) : y ^ p / y ^ q ≤ 1 / y := by
  have h0 : 0 < y := by linarith
  rw [div_le_div_iff₀ (by positivity) h0, one_mul, ← pow_succ]
  exact pow_le_pow_right₀ hy h

lemma term_small {y C : ℝ} (hy : 1 ≤ y) (hC : 1 ≤ C) {m p q : ℕ} (hm : m ≤ 12) (h : p + 1 ≤ q)
    {c : ℝ} (hc : 0 ≤ c) : c * C ^ m * (y ^ p / y ^ q) ≤ c * (C ^ 12 / y) := by
  have h1 := pow_gap hy h
  have h2 := pow_le_pow_right₀ hC hm
  have h0 : 0 < y := by linarith
  calc _ ≤ c * C ^ 12 * (1 / y) := by gcongr
    _ = _ := by ring

section Bounds

variable {y C l T β β₀ r η : ℝ}

lemma relErr_small {T : ℕ} (hy : 1 ≤ y) (hC : 1 ≤ C) (hl : 0 ≤ l) (hlC : l ≤ C) (hT : (T : ℝ) ≤ y)
    (hβ0 : 0 ≤ β) (hβ : β ≤ C * y ^ 103) {d : ℝ} (hd : d = y ^ 400) (hsd : √d = y ^ 200) :
    relErr d l (y ^ 2) β T ≤ 8 * C ^ 4 / y ^ 193 := by
  have h0 : 0 < y := by linarith
  rw [relErr, hsd, hd]
  have e1 : 2 * (l ^ 2 * (T * β ^ 2) + 2 * l * (T * (β * y ^ 2))) / y ^ 400 + 2 * y ^ 2 / y ^ 200
      ≤ 2 * (C ^ 2 * (y * (C * y ^ 103) ^ 2) + 2 * C * (y * (C * y ^ 103 * y ^ 2))) / y ^ 400
        + 2 * y ^ 2 / y ^ 200 := by gcongr
  refine e1.trans ?_
  have e2 : 2 * (C ^ 2 * (y * (C * y ^ 103) ^ 2) + 2 * C * (y * (C * y ^ 103 * y ^ 2))) / y ^ 400
        + 2 * y ^ 2 / y ^ 200
      = (2 * C ^ 4 + 4 * C ^ 2 / y ^ 101 + 2 / y ^ 5) / y ^ 193 := by
    field_simp
    ring
  rw [e2]
  gcongr
  have c2 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  have c0 : 1 ≤ C ^ 4 := one_le_pow₀ hC
  have h1 : 4 * C ^ 2 / y ^ 101 ≤ 4 * C ^ 2 := div_le_self (by positivity) (one_le_pow₀ hy)
  have h2 : 2 / y ^ 5 ≤ 2 := div_le_self (by positivity) (one_le_pow₀ hy)
  linarith

lemma slack_mono {d a l s s' Ob Ob' E₁ E₁' P P' E₂ E₂' Q Q' : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hl : 0 ≤ l) (hs : 0 ≤ s) (hO : 0 ≤ Ob) (hP : 0 ≤ P) (hE : 0 ≤ E₂) (hQ : 0 ≤ Q) (h1 : s ≤ s')
    (h2 : Ob ≤ Ob') (h3 : E₁ ≤ E₁') (h4 : P ≤ P') (h5 : E₂ ≤ E₂') (h6 : Q ≤ Q') :
    slack d a l s Ob E₁ P E₂ Q ≤ slack d a l s' Ob' E₁' P' E₂' Q' := by
  have : 0 ≤ s' := hs.trans h1
  have : 0 ≤ Ob' := hO.trans h2
  have : 0 ≤ P' := hP.trans h4
  have : 0 ≤ E₂' := hE.trans h5
  have : 0 ≤ Q' := hQ.trans h6
  rw [slack, slack]
  gcongr

lemma slack_small (hy : 1 ≤ y) (hC : 1 ≤ C) (hl : 0 ≤ l) (hlC : l ≤ C) {d : ℝ} (hd : d = y ^ 400) :
    slack d (l ^ 2) l (8 * C ^ 4 / y ^ 193) (4 * C ^ 4 * y ^ 9) (18 * C ^ 5 / y ^ 3) (C ^ 2 * y ^ 207)
      (4 * C ^ 2 * y ^ 188) (C * y ^ 106) ≤ 2000 * (C ^ 12 / y) := by
  have h0 : 0 < y := by linarith
  rw [slack, hd]
  have e1 : 18 * C ^ 5 / y ^ 3 + 4 * (8 * C ^ 4 / y ^ 193) * (4 * C ^ 4 * y ^ 9)
      + 2 * y ^ 400 * (8 * C ^ 4 / y ^ 193) ^ 3
      + (2 * l ^ 2 * (8 * C ^ 4 / y ^ 193) * (C ^ 2 * y ^ 207) ^ 2
        + 4 * l ^ 2 * l * (C ^ 2 * y ^ 207) * (C * y ^ 106) + 4 * l ^ 2 * (C * y ^ 106) ^ 2) / y ^ 400
      + (l ^ 2) ^ 2 / (4 * y ^ 400) * (4 * C ^ 2 * y ^ 188 * (2 * (C ^ 2 * y ^ 207)
        + 4 * C ^ 2 * y ^ 188) + 3 * (8 * C ^ 4 / y ^ 193) * (C ^ 2 * y ^ 207) ^ 2)
      ≤ 18 * C ^ 5 / y ^ 3 + 4 * (8 * C ^ 4 / y ^ 193) * (4 * C ^ 4 * y ^ 9)
      + 2 * y ^ 400 * (8 * C ^ 4 / y ^ 193) ^ 3
      + (2 * C ^ 2 * (8 * C ^ 4 / y ^ 193) * (C ^ 2 * y ^ 207) ^ 2
        + 4 * C ^ 2 * C * (C ^ 2 * y ^ 207) * (C * y ^ 106) + 4 * C ^ 2 * (C * y ^ 106) ^ 2) / y ^ 400
      + (C ^ 2) ^ 2 / (4 * y ^ 400) * (4 * C ^ 2 * y ^ 188 * (2 * (C ^ 2 * y ^ 207)
        + 4 * C ^ 2 * y ^ 188) + 3 * (8 * C ^ 4 / y ^ 193) * (C ^ 2 * y ^ 207) ^ 2) := by
    gcongr
  refine e1.trans ?_
  have e2 : 18 * C ^ 5 / y ^ 3 + 4 * (8 * C ^ 4 / y ^ 193) * (4 * C ^ 4 * y ^ 9)
      + 2 * y ^ 400 * (8 * C ^ 4 / y ^ 193) ^ 3
      + (2 * C ^ 2 * (8 * C ^ 4 / y ^ 193) * (C ^ 2 * y ^ 207) ^ 2
        + 4 * C ^ 2 * C * (C ^ 2 * y ^ 207) * (C * y ^ 106) + 4 * C ^ 2 * (C * y ^ 106) ^ 2) / y ^ 400
      + (C ^ 2) ^ 2 / (4 * y ^ 400) * (4 * C ^ 2 * y ^ 188 * (2 * (C ^ 2 * y ^ 207)
        + 4 * C ^ 2 * y ^ 188) + 3 * (8 * C ^ 4 / y ^ 193) * (C ^ 2 * y ^ 207) ^ 2)
      = 18 * C ^ 5 * (y ^ 0 / y ^ 3) + 128 * C ^ 8 * (y ^ 9 / y ^ 193)
        + 1024 * C ^ 12 * (y ^ 400 / y ^ 579) + 16 * C ^ 10 * (y ^ 414 / y ^ 593)
        + 4 * C ^ 6 * (y ^ 313 / y ^ 400) + 4 * C ^ 4 * (y ^ 212 / y ^ 400)
        + 2 * C ^ 8 * (y ^ 395 / y ^ 400) + 4 * C ^ 8 * (y ^ 376 / y ^ 400)
        + 6 * C ^ 12 * (y ^ 414 / y ^ 593) := by
    field_simp
    ring
  rw [e2]
  have t1 := term_small hy hC (m := 5) (p := 0) (q := 3) (by norm_num) (by norm_num) (c := 18)
    (by norm_num)
  have t2 := term_small hy hC (m := 8) (p := 9) (q := 193) (by norm_num) (by norm_num) (c := 128)
    (by norm_num)
  have t3 := term_small hy hC (m := 12) (p := 400) (q := 579) (by norm_num) (by norm_num)
    (c := 1024) (by norm_num)
  have t4 := term_small hy hC (m := 10) (p := 414) (q := 593) (by norm_num) (by norm_num) (c := 16)
    (by norm_num)
  have t5 := term_small hy hC (m := 6) (p := 313) (q := 400) (by norm_num) (by norm_num) (c := 4)
    (by norm_num)
  have t6 := term_small hy hC (m := 4) (p := 212) (q := 400) (by norm_num) (by norm_num) (c := 4)
    (by norm_num)
  have t7 := term_small hy hC (m := 8) (p := 395) (q := 400) (by norm_num) (by norm_num) (c := 2)
    (by norm_num)
  have t8 := term_small hy hC (m := 8) (p := 376) (q := 400) (by norm_num) (by norm_num) (c := 4)
    (by norm_num)
  have t9 := term_small hy hC (m := 12) (p := 414) (q := 593) (by norm_num) (by norm_num) (c := 6)
    (by norm_num)
  have hpos : 0 ≤ C ^ 12 / y := by positivity
  linarith

/-- The error in the exponent is polynomially small. -/
theorem expErr_small {T : ℕ} (hy : 1 ≤ y) (hC : 1 ≤ C) (hl : 0 ≤ l) (hlC : l ≤ C) (hT : (T : ℝ) ≤ y)
    (hβ0 : 0 ≤ β) (hβ : β ≤ C * y ^ 103) (hβ₀0 : 0 ≤ β₀) (hβ₀ : β₀ ≤ C * y ^ 42) (hr0 : 0 ≤ r)
    (hr : r ≤ C * y ^ 84) (hη0 : 0 ≤ η) (hη : η ≤ C / y ^ 10) {d : ℝ} (hd : d = y ^ 400)
    (hsd : √d = y ^ 200) :
    0 ≤ expErr d l (y ^ 2) β β₀ r η T ∧ expErr d l (y ^ 2) β β₀ r η T ≤ 2000 * (C ^ 12 / y) := by
  have h0 : 0 < y := by linarith
  have hd0 : 0 < d := by rw [hd]; positivity
  have hrel := relErr_small hy hC hl hlC hT hβ0 hβ hd hsd
  have hrel0 : 0 ≤ relErr d l (y ^ 2) β T := by unfold relErr; positivity
  have c1 : C ≤ C ^ 4 := by simpa using pow_le_pow_right₀ hC (show 1 ≤ 4 by norm_num)
  have c13 : C ≤ C ^ 3 := by simpa using pow_le_pow_right₀ hC (show 1 ≤ 3 by norm_num)
  have c34 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  constructor
  · rw [expErr, slack]; positivity
  refine (slack_mono hd0 (sq_nonneg l) hl hrel0 (by positivity) (by positivity) (by positivity)
    (by positivity) hrel ?_ ?_ ?_ ?_ ?_).trans (slack_small hy hC hl hlC hd)
  · rw [hsd]
    calc _ ≤ C / y ^ 200 * (y * ((2 + C) * y ^ 2 * (C * y ^ 103) ^ 2 + (y ^ 2) ^ 2 * (C * y ^ 103))) := by
          gcongr
      _ = ((2 + C) * C ^ 3 + C ^ 2 / y ^ 101) * y ^ 9 := by field_simp
      _ ≤ (4 * C ^ 4) * y ^ 9 := by
          gcongr
          have h1 : C ^ 2 / y ^ 101 ≤ C ^ 2 := div_le_self (by positivity) (one_le_pow₀ hy)
          have h2 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
          linarith [show (2 + C) * C ^ 3 = 2 * C ^ 3 + C ^ 4 by ring]
  · rw [hsd]
    calc _ ≤ C / y ^ 200 * (y * ((2 + C) * y ^ 2 * (C * y ^ 42) ^ 2 + (y ^ 2) ^ 2 * (C * y ^ 42))
          + y * ((6 + 6 * C) * y ^ 2 * (C * y ^ 103) * (C * y ^ 84) + (y ^ 2) ^ 2 * (C * y ^ 103)
            + C * (C / y ^ 10) * (C * y ^ 103) ^ 2)) := by gcongr
      _ = ((2 + C) * C ^ 3 / y ^ 110 + C ^ 2 / y ^ 150 + (6 + 6 * C) * C ^ 3 / y ^ 7 + C ^ 2 / y ^ 89
            + C ^ 5) / y ^ 3 := by field_simp; ring
      _ ≤ (18 * C ^ 5) / y ^ 3 := by
          gcongr
          have h1 : (2 + C) * C ^ 3 / y ^ 110 ≤ (2 + C) * C ^ 3 :=
            div_le_self (by positivity) (one_le_pow₀ hy)
          have h2 : C ^ 2 / y ^ 150 ≤ C ^ 2 := div_le_self (by positivity) (one_le_pow₀ hy)
          have h3 : (6 + 6 * C) * C ^ 3 / y ^ 7 ≤ (6 + 6 * C) * C ^ 3 :=
            div_le_self (by positivity) (one_le_pow₀ hy)
          have h4 : C ^ 2 / y ^ 89 ≤ C ^ 2 := div_le_self (by positivity) (one_le_pow₀ hy)
          have h5 : C ^ 2 ≤ C ^ 5 := pow_le_pow_right₀ hC (by norm_num)
          have h6 : C ^ 3 ≤ C ^ 5 := pow_le_pow_right₀ hC (by norm_num)
          have h7 : C ^ 4 ≤ C ^ 5 := pow_le_pow_right₀ hC (by norm_num)
          linarith [show (2 + C) * C ^ 3 = 2 * C ^ 3 + C ^ 4 by ring,
            show (6 + 6 * C) * C ^ 3 = 6 * C ^ 3 + 6 * C ^ 4 by ring]
  · calc _ ≤ y * (C * y ^ 103) ^ 2 := by gcongr
      _ = _ := by ring
  · calc _ ≤ y * (C * y ^ 42) ^ 2 + y * (3 * (C * y ^ 103) * (C * y ^ 84)) := by gcongr
      _ = C ^ 2 * y ^ 85 + 3 * C ^ 2 * y ^ 188 := by ring
      _ ≤ C ^ 2 * y ^ 188 + 3 * C ^ 2 * y ^ 188 := by
          gcongr
          norm_num
      _ = _ := by ring
  · calc _ ≤ y * (C * y ^ 103 * y ^ 2) := by gcongr
      _ = _ := by ring

end Bounds

end AdaptiveSpike
