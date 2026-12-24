import SpikeHead

/-! # The growth of the odds in the estimation window, with explicit small errors -/

set_option linter.unusedSectionVars false

namespace AdaptiveSpike

open Growth

/-- The constants of the window: `C` depends on the strength, `H` bounds the budget and the threshold. -/
structure Win (a C H y : ℝ) : Prop where
  a1 : 1 < a
  C1 : 100 ≤ C
  aC : 2 * a ≤ C
  RC : a / (a - 1) ≤ C
  H1 : 1 ≤ H
  big : 2000 * (C * H) ^ 12 ≤ y

namespace Win

variable {a C H y : ℝ} (h : Win a C H y)
include h

lemma basic : 0 < y ∧ 1 ≤ y ∧ 0 < C ∧ 1 ≤ C ∧ C ≤ y ∧ 1 / (a - 1) ≤ C ∧ 0 < a - 1 ∧ 0 < a ∧ a ≤ C ∧
    1000 * (C * H) ^ 4 ≤ y ∧ 1000 * C ^ 4 ≤ y ∧ 1 / y ≤ 1 := by
  have h1 := h.C1
  have h2 := h.H1
  have h3 := h.a1
  have h0 : 0 < a - 1 := by linarith
  have hCH : 1 ≤ C * H := one_le_mul_of_one_le_of_one_le (by linarith) h2
  have h4 : (C * H) ^ 4 ≤ (C * H) ^ 12 := pow_le_pow_right₀ hCH (by norm_num)
  have h5 : C ≤ C * H := le_mul_of_one_le_right (by linarith) h2
  have h6 : C ^ 4 ≤ (C * H) ^ 4 := pow_le_pow_left₀ (by linarith) h5 4
  have h7 : C ≤ C ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have h8 := h.big
  have hy : 1 ≤ y := by linarith
  refine ⟨by linarith, hy, by linarith, by linarith, by linarith, ?_, h0, by linarith, ?_, by linarith,
    by linarith, by rw [div_le_one (by linarith)]; exact hy⟩
  · refine le_trans ?_ h.RC
    gcongr
  · linarith [h.aC]

end Win

variable {a C H y θ ω M : ℝ} {N K : ℕ} {z r s : ℕ → ℝ}

/-- The sizes of the errors in one step. -/
lemma climb_step (h : Win a C H y) (hθ : θ = 4 * (1 / y ^ 10)) (hω0 : 0 ≤ ω) (hω : ω ≤ 1 / y ^ 383)
    (hM : M = a + 3) (hz0 : 0 ≤ z 0) (hz : z 0 ≤ 2 / y ^ 300) (hr0 : 0 ≤ r 0) (hr : r 0 ≤ z 0)
    (hN : (N : ℝ) ≤ y) :
    0 ≤ gap a ω N z r ∧ gap a ω N z r ≤ 1 / y ^ 290 ∧ relGap a θ ≤ 1 / y ^ 9 ∧
      0 ≤ relE a θ M (gap a ω N z r) ∧ relE a θ M (gap a ω N z r) ≤ 1 / y ^ 9 ∧
      0 ≤ absE a θ ω (gap a ω N z r) ∧ absE a θ ω (gap a ω N z r) ≤ 1 / y ^ 382 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h.basic
  have hC1 := h.C1
  have p : ∀ m n : ℕ, m ≤ n → 1 / y ^ n ≤ 1 / y ^ m := fun m n hmn =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ b2 hmn)
  have q : ∀ n : ℕ, y * (1 / y ^ (n + 1)) = 1 / y ^ n := fun n => by rw [pow_succ]; field_simp
  have g0 : 0 ≤ gap a ω N z r := by unfold gap; positivity
  have hC4 : C ≤ C ^ 4 := le_self_pow₀ b4 (by norm_num)
  have hC24 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ b4 (by norm_num)
  have hC34 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ b4 (by norm_num)
  have g1 : gap a ω N z r ≤ 1 / y ^ 290 := by
    have h1 : |z 0 - a * r 0| ≤ C * (2 / y ^ 300) := by
      have h2 : a * r 0 ≤ C * (2 / y ^ 300) := by gcongr; exact hr.trans hz
      have h3 : 2 / y ^ 300 ≤ C * (2 / y ^ 300) := le_mul_of_one_le_left (by positivity) b4
      have h4 : 0 ≤ a * r 0 := by positivity
      rw [abs_le]; constructor <;> linarith
    have h5 : N * ω ≤ C * (1 / y ^ 300) := by
      calc N * ω ≤ y * (1 / y ^ 383) := by gcongr
        _ = 1 / y ^ 382 := q 382
        _ ≤ 1 / y ^ 300 := p _ _ (by norm_num)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) b4
    calc gap a ω N z r = 1 / (a - 1) * (|z 0 - a * r 0| + N * ω) := by unfold gap; ring
      _ ≤ C * (C * (2 / y ^ 300) + C * (1 / y ^ 300)) := by gcongr
      _ = 3 * C ^ 2 * (1 / y ^ 300) := by ring
      _ ≤ y * (1 / y ^ 300) := by gcongr; linarith
      _ = 1 / y ^ 299 := q 299
      _ ≤ _ := p _ _ (by norm_num)
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have r0 : relGap a θ ≤ 4 * C * (1 / y ^ 10) := by
    calc relGap a θ = θ * (a / (a - 1)) := by unfold relGap; ring
      _ ≤ 4 * (1 / y ^ 10) * C := by rw [hθ]; gcongr; exact h.RC
      _ = _ := by ring
  have r00 : 0 ≤ relGap a θ := by unfold relGap; positivity
  have r1 : relGap a θ ≤ 1 / y ^ 9 := by
    refine r0.trans ?_
    rw [← q 9]; gcongr; linarith
  have hMC : 2 * M + 1 ≤ 2 * C := by rw [hM]; linarith [h.aC]
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have e0 : 0 ≤ relE a θ M (gap a ω N z r) := by unfold relE; positivity
  have e1 : relE a θ M (gap a ω N z r) ≤ 1 / y ^ 9 := by
    calc relE a θ M (gap a ω N z r)
        ≤ C * (8 * (1 / y ^ 10) + 6 * (4 * C * (1 / y ^ 10)) * (2 * C)) + C * (4 * (1 / y ^ 10)) := by
          unfold relE
          gcongr
          · exact g1.trans (p _ _ (by norm_num))
          · exact hθ.le
      _ = (12 * C + 48 * C ^ 3) * (1 / y ^ 10) := by ring
      _ ≤ y * (1 / y ^ 10) := by gcongr; linarith
      _ = _ := q 9
  have a0 : 0 ≤ absE a θ ω (gap a ω N z r) := by unfold absE; positivity
  have a1 : absE a θ ω (gap a ω N z r) ≤ 1 / y ^ 382 := by
    have h1 : a * θ ≤ 1 := by
      calc a * θ ≤ C * (4 * (1 / y ^ 10)) := by rw [hθ]; gcongr
        _ = 4 * C * (1 / y ^ 10) := by ring
        _ ≤ y * (1 / y ^ 10) := by gcongr; linarith
        _ = 1 / y ^ 9 := q 9
        _ ≤ 1 / y ^ 0 := p _ _ (by norm_num)
        _ = 1 := by simp
    calc absE a θ ω (gap a ω N z r)
        ≤ 4 * C * (1 / y ^ 290) ^ 2 + C * (1 / y ^ 383) + C * (1 + 1) * (1 / y ^ 383) := by
          unfold absE
          gcongr
          exact h.RC
      _ = 4 * C * (1 / y ^ 580) + 3 * C * (1 / y ^ 383) := by ring
      _ ≤ 4 * C * (1 / y ^ 383) + 3 * C * (1 / y ^ 383) := by gcongr ?_ + _; gcongr ?_ * ?_; exact p _ _ (by norm_num)
      _ = 7 * C * (1 / y ^ 383) := by ring
      _ ≤ y * (1 / y ^ 383) := by gcongr; linarith
      _ = _ := q 382
  exact ⟨g0, g1, r1, e0, e1, a0, a1⟩

/-- The total error in the window. -/
lemma climb_total (h : Win a C H y) (hθ : θ = 4 * (1 / y ^ 10)) (hω0 : 0 ≤ ω) (hω : ω ≤ 1 / y ^ 383)
    (hM : M = a + 3) (hz0 : 0 ≤ z 0) (hz : z 0 ≤ 2 / y ^ 300) (hr0 : 0 ≤ r 0) (hr : r 0 ≤ z 0)
    (hN : (N : ℝ) ≤ y) {A B : ℝ} (hB0 : 0 ≤ B) (hB : a ^ N ≤ a * B * y ^ 320) (ha0 : 0 ≤ amp a z r 0)
    (hA : a ^ N * amp a z r 0 ≤ A) :
    totalE a θ ω M N z r + gap a ω N z r + relGap a θ ≤ (A + B + 2) / y ^ 7 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h.basic
  obtain ⟨g0, g1, r1, e0, e1, a0, a1⟩ := climb_step h hθ hω0 hω hM hz0 hz hr0 hr hN
  have ha1 := h.a1
  have p : ∀ m n : ℕ, m ≤ n → 1 / y ^ n ≤ 1 / y ^ m := fun m n hmn =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ b2 hmn)
  have q : ∀ n : ℕ, y * (1 / y ^ (n + 1)) = 1 / y ^ n := fun n => by rw [pow_succ]; field_simp
  have hC4 : C ≤ C ^ 4 := le_self_pow₀ b4 (by norm_num)
  have hC1 := h.C1
  set E := relE a θ M (gap a ω N z r) with hE
  have hpow : (a + E) ^ N ≤ 3 * a ^ N := by
    have h1 : a + E ≤ a * (1 + E) := by nlinarith
    have h2 : (1 + E) ^ N ≤ 3 := by
      have h3 : 1 + E ≤ Real.exp E := by linarith [Real.add_one_le_exp E]
      have h4 : (N : ℝ) * E ≤ 1 := by
        calc (N : ℝ) * E ≤ y * (1 / y ^ 9) := by gcongr
          _ = 1 / y ^ 8 := q 8
          _ ≤ 1 / y ^ 0 := p _ _ (by norm_num)
          _ = 1 := by simp
      calc (1 + E) ^ N ≤ (Real.exp E) ^ N := by gcongr
        _ = Real.exp (N * E) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp 1 := Real.exp_le_exp.2 h4
        _ ≤ 3 := Real.exp_one_lt_three.le
    calc (a + E) ^ N ≤ (a * (1 + E)) ^ N := by gcongr
      _ = a ^ N * (1 + E) ^ N := mul_pow _ _ _
      _ ≤ a ^ N * 3 := by gcongr
      _ = _ := mul_comm _ _
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have h1 : totalE a θ ω M N z r ≤ (A + B) * (1 / y ^ 7) := by
    calc totalE a θ ω M N z r ≤ y * (3 * a ^ N) * (1 / y ^ 9 * amp a z r 0 + 1 / y ^ 382) := by
          unfold totalE; gcongr
      _ = 3 * (y * (1 / y ^ 9)) * (a ^ N * amp a z r 0) + 3 * (y * (1 / y ^ 382)) * a ^ N := by ring
      _ = 3 * (1 / y ^ 8) * (a ^ N * amp a z r 0) + 3 * (1 / y ^ 381) * a ^ N := by rw [q 8, q 381]
      _ ≤ 3 * (1 / y ^ 8) * A + 3 * (1 / y ^ 381) * (a * B * y ^ 320) := by gcongr
      _ = 3 * (1 / y ^ 8) * A + 3 * a * B * (1 / y ^ 61) := by field_simp
      _ ≤ y * (1 / y ^ 8) * A + y * B * (1 / y ^ 8) := by
          gcongr
          · linarith
          · linarith
          · norm_num
      _ = (A + B) * (y * (1 / y ^ 8)) := by ring
      _ = _ := by rw [q 7]
  have h2 : (A + B + 2) / y ^ 7 = (A + B) * (1 / y ^ 7) + 1 / y ^ 7 + 1 / y ^ 7 := by ring
  rw [h2]
  have h3 := g1.trans (p 7 290 (by norm_num))
  have h4 := r1.trans (p 7 9 (by norm_num))
  linarith

/-- The limiting captured fraction, as a function of the squared normal variable times the budget. -/
noncomputable def wval (R u : ℝ) : ℝ := R * (u / (R ^ 3 + u))

section Wval

variable {R : ℝ} (hR : 0 < R)
include hR

lemma wval_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ wval R u := by unfold wval; positivity

lemma wval_diff {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    0 ≤ wval R v - wval R u ∧ wval R v - wval R u ≤ (v - u) / R ^ 2 := by
  have hv : 0 ≤ v := hu.trans huv
  have h1 : wval R v - wval R u = (v - u) * (R ^ 4 / ((R ^ 3 + v) * (R ^ 3 + u))) := by
    unfold wval; field_simp; ring
  have h0 : 0 ≤ v - u := by linarith
  rw [h1]
  refine ⟨by positivity, ?_⟩
  rw [div_eq_mul_one_div (v - u)]
  refine mul_le_mul_of_nonneg_left ?_ h0
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 0 ≤ R ^ 3 * u + v * R ^ 3 + v * u := by positivity
  nlinarith

lemma wval_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : wval R u ≤ wval R v := by
  linarith [(wval_diff hR hu huv).1]

lemma wval_lt {u : ℝ} (hu : 0 ≤ u) : wval R u < R := by
  have h1 : u / (R ^ 3 + u) < 1 := by rw [div_lt_one (by positivity)]; linarith [pow_pos hR 3]
  unfold wval; nlinarith

end Wval

/-- The fraction from the odds. -/
lemma frac_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : u / (1 + u) ≤ v / (1 + v) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma frac_diff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : |u / (1 + u) - v / (1 + v)| ≤ |u - v| := by
  have h1 : u / (1 + u) - v / (1 + v) = (u - v) * (1 / ((1 + u) * (1 + v))) := by field_simp; ring
  rw [h1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((1 + u) * (1 + v)))]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [div_le_one (by positivity)]
  nlinarith [mul_nonneg hu hv]

/-- The explicit iteration gives the limiting fraction. -/
lemma growN_frac (ha : 1 < a) {c R : ℝ} (hR : R = (a - 1) / a) (hc : 0 ≤ c) (hc1 : c / (a - 1) ≤ 1 / 2)
    (N : ℕ) : wval R (R ^ 2 * (a ^ N * c)) ≤ growN a c N / (1 + growN a c N) ∧
      growN a c N / (1 + growN a c N) ≤ wval R (R ^ 2 * (a ^ N * c)) + 2 * (c / (a - 1)) := by
  have h0 : 0 < a - 1 := by linarith
  have ha0 : 0 < a := by linarith
  have hR0 : 0 < R := by rw [hR]; positivity
  have hR1 : R ≤ 1 := by rw [hR, div_le_one ha0]; linarith
  have h1 := growN_den ha hc N
  have hA : 0 ≤ a ^ N * c := by positivity
  set A := a ^ N * c with hAdef
  have hq0 : 0 ≤ c / (a - 1) := by positivity
  set q := c / (a - 1) with hq
  have h2 : growN a c N / (1 + growN a c N) = A / (1 + A / R - q) := by
    have h3 : 1 + c * ((a ^ N - 1) / (a - 1)) + A = 1 + A / R - q := by
      rw [hAdef, hR, hq]; field_simp; ring
    rw [growN, ← h3, ← hAdef]
    generalize 1 + c * ((a ^ N - 1) / (a - 1)) = D at *
    have : 0 < D := by linarith
    field_simp
  have h3 : wval R (R ^ 2 * A) = A / (1 + A / R) := by unfold wval; field_simp
  have h4 : 0 ≤ A / R := by positivity
  rw [h2, h3]
  constructor
  · exact div_le_div_of_nonneg_left hA (by linarith) (by linarith)
  · have h5 : A / (1 + A / R - q) - A / (1 + A / R) = q * (A / (1 + A / R)) * (1 / (1 + A / R - q)) := by
      have h6 : 1 + A / R - q ≠ 0 := by linarith
      have h7 : 1 + A / R ≠ 0 := by linarith
      generalize 1 + A / R = D at h6 h7 ⊢
      field_simp; ring
    have h6 : A / (1 + A / R) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : A ≤ A / R := by rw [le_div_iff₀ hR0]; nlinarith
      linarith
    have h7 : 1 / (1 + A / R - q) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h8 : q * (A / (1 + A / R)) * (1 / (1 + A / R - q)) ≤ q * 1 * 2 := by
      have : 0 ≤ 1 + A / R - q := by linarith
      gcongr
    linarith

end AdaptiveSpike
