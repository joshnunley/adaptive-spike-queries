import SpikeClimb

/-! # No estimate beats the observed fraction, and the observed fraction has a known tail -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

open Growth

variable {d : ℕ}

lemma shift_size {H y s : ℝ} (hy : 1 ≤ y) (hH : 1 ≤ H) (hs0 : 0 ≤ s) (hs : s ≤ H) :
    s ^ 2 ≤ (1 + 1 / y) * (s + 1 / y) ^ 2 ∧
      (1 + 1 / y) * (s + 1 / y) ^ 2 - s ^ 2 ≤ 7 * H ^ 2 * (1 / y) := by
  have hy0 : 0 < 1 / y := by positivity
  have hy1 : 1 / y ≤ 1 := by rw [div_le_one (by linarith)]; exact hy
  generalize 1 / y = u at *
  have h5 : (1 + u) * (s + u) ^ 2 - s ^ 2 = ((s + u) ^ 2 + 2 * s + u) * u := by ring
  have h6 : 0 ≤ (s + u) ^ 2 + 2 * s + u := by positivity
  constructor
  · have := mul_nonneg h6 hy0.le
    linarith
  · rw [h5]
    gcongr
    calc (s + u) ^ 2 + 2 * s + u ≤ (H + H) ^ 2 + 2 * H + H := by gcongr <;> linarith
      _ ≤ _ := by nlinarith

lemma wval_shift {a C H y s R B : ℝ} (h : Win a C H y) (hR0 : 0 < R) (hRC : 1 / R ≤ C) (hs0 : 0 ≤ s)
    (hs : s ≤ H) (hB0 : 0 ≤ B) (hB : B ≤ H) :
    wval R (B * ((1 + 1 / y) * (s + 1 / y) ^ 2)) ≤ wval R (B * s ^ 2) + 7 * (C * H) ^ 3 / y := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h.basic
  have hH1 := h.H1
  obtain ⟨h2, h4⟩ := shift_size b2 hH1 hs0 hs
  set S := (1 + 1 / y) * (s + 1 / y) ^ 2 with hS
  have h3 := (wval_diff hR0 (by positivity : 0 ≤ B * s ^ 2) (mul_le_mul_of_nonneg_left h2 hB0)).2
  have hR2 : 1 / R ^ 2 ≤ C ^ 2 := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hRC 2
  have hCH3 : C ^ 2 * H ^ 3 ≤ (C * H) ^ 3 := by rw [mul_pow]; gcongr; norm_num
  have h0 : 0 ≤ S - s ^ 2 := by linarith
  have h6 : (B * S - B * s ^ 2) / R ^ 2 ≤ 7 * (C * H) ^ 3 / y := by
    calc _ = B * (S - s ^ 2) * (1 / R ^ 2) := by ring
      _ ≤ H * (7 * H ^ 2 * (1 / y)) * C ^ 2 := by gcongr
      _ = 7 * (C ^ 2 * H ^ 3) * (1 / y) := by ring
      _ ≤ 7 * (C * H) ^ 3 * (1 / y) := by gcongr
      _ = _ := by ring
  linarith

/-- The numbers in the window at threshold `s`. -/
lemma climb_numbers {a C H y s D R : ℝ} {T K : ℕ} (h : Win a C H y) (hD : D = y ^ 400)
    (hR : R = (a - 1) / a) (hs0 : 0 ≤ s) (hs : s ≤ H) (hKT : K ≤ T) (hK : y ^ 80 / a ≤ a ^ K)
    (hK2 : a ^ K ≤ y ^ 80) (hT : a ^ T ≤ H * D) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c ≤ a ^ K / (R ^ 2 * D) * ((1 + 1 / y) * (s + 1 / y) ^ 2)) :
    c ≤ 1 ∧ 2 * (c / (a - 1)) ≤ 1 / y ∧ a ^ (T - K) ≤ a * H * y ^ 320 ∧
      a ^ (T - K) * c ≤ 8 * C ^ 2 * H ^ 3 ∧
      (8 * C ^ 2 * H ^ 3 + H + 2) / y ^ 7 ≤ 1 / y ∧
      wval R (R ^ 2 * (a ^ (T - K) * c)) ≤ wval R (a ^ T / D * s ^ 2) + 7 * (C * H) ^ 3 / y := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h.basic
  have hC1 := h.C1
  have hH1 := h.H1
  have hD0 : 0 < D := by rw [hD]; positivity
  have hR0 : 0 < R := by rw [hR]; positivity
  have hRC : 1 / R ≤ C := by rw [hR, one_div_div]; exact h.RC
  have hR2 : 1 / R ^ 2 ≤ C ^ 2 := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hRC 2
  have hy0 : 0 < 1 / y := by positivity
  have p : ∀ m n : ℕ, m ≤ n → 1 / y ^ n ≤ 1 / y ^ m := fun m n hmn =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ b2 hmn)
  set S := (1 + 1 / y) * (s + 1 / y) ^ 2 with hS
  have hS8 : S ≤ 8 * H ^ 2 := by
    calc S ≤ (1 + 1) * (H + H) ^ 2 := by rw [hS]; gcongr; linarith
      _ = _ := by ring
  have hS0 : 0 ≤ S := by positivity
  have hCH : 1 ≤ C * H := one_le_mul_of_one_le_of_one_le b4 hH1
  have hCH2 : C ^ 2 * H ^ 2 ≤ (C * H) ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_right₀ hCH (by norm_num)
  have hCH3 : C ^ 2 * H ^ 3 ≤ (C * H) ^ 3 := by
    rw [mul_pow]; gcongr; norm_num
  have hCH34 : (C * H) ^ 3 ≤ (C * H) ^ 4 := pow_le_pow_right₀ hCH (by norm_num)
  have hc1 : c ≤ 1 / y ^ 319 := by
    calc c ≤ a ^ K / (R ^ 2 * D) * S := hc
      _ = 1 / R ^ 2 * a ^ K * S / D := by field_simp
      _ ≤ C ^ 2 * y ^ 80 * (8 * H ^ 2) / D := by gcongr
      _ = 8 * (C ^ 2 * H ^ 2) * y ^ 80 / y ^ 400 := by rw [hD]; ring
      _ ≤ y * y ^ 80 / y ^ 400 := by gcongr; linarith
      _ = _ := by field_simp
  have hsplit : a ^ (T - K) * a ^ K = a ^ T := by rw [← pow_add, Nat.sub_add_cancel hKT]
  have hu : R ^ 2 * (a ^ (T - K) * c) ≤ a ^ T / D * S := by
    calc _ ≤ R ^ 2 * (a ^ (T - K) * (a ^ K / (R ^ 2 * D) * S)) := by gcongr
      _ = a ^ (T - K) * a ^ K / D * S := by field_simp
      _ = _ := by rw [hsplit]
  have hB : a ^ T / D ≤ H := by rwa [div_le_iff₀ hD0]
  have hB0 : 0 ≤ a ^ T / D := by positivity
  refine ⟨hc1.trans ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; exact one_le_pow₀ b2
  · calc 2 * (c / (a - 1)) = 2 * (1 / (a - 1)) * c := by ring
      _ ≤ 2 * C * (1 / y ^ 319) := by gcongr
      _ ≤ y * (1 / y ^ 319) := by gcongr; nlinarith
      _ = 1 / y ^ 318 := by field_simp
      _ ≤ 1 / y ^ 1 := p _ _ (by norm_num)
      _ = _ := by rw [pow_one]
  · have h1 : a ^ (T - K) * (y ^ 80 / a) ≤ H * y ^ 400 := by
      calc _ ≤ a ^ (T - K) * a ^ K := by gcongr
        _ ≤ _ := by rw [hsplit, ← hD]; exact hT
    have h2 : a ^ (T - K) * (y ^ 80 / a) = a ^ (T - K) / a * y ^ 80 := by ring
    rw [h2, show H * y ^ 400 = H * y ^ 320 * y ^ 80 by ring] at h1
    have h3 := le_of_mul_le_mul_right h1 (by positivity)
    rw [div_le_iff₀ b8] at h3
    linarith
  · have h1 : a ^ (T - K) * c = 1 / R ^ 2 * (R ^ 2 * (a ^ (T - K) * c)) := by field_simp
    rw [h1]
    calc _ ≤ C ^ 2 * (a ^ T / D * S) := by gcongr
      _ ≤ C ^ 2 * (H * (8 * H ^ 2)) := by gcongr
      _ = _ := by ring
  · have h1 : H ≤ C * H := le_mul_of_one_le_left (by linarith) b4
    have h2 : C * H ≤ (C * H) ^ 4 := le_self_pow₀ hCH (by norm_num)
    have h3 : 8 * C ^ 2 * H ^ 3 + H + 2 ≤ y := by linarith
    calc _ ≤ y / y ^ 7 := by gcongr
      _ = 1 / y ^ 6 := by field_simp
      _ ≤ 1 / y ^ 1 := p _ _ (by norm_num)
      _ = _ := by rw [pow_one]
  · have h1 := wval_mono hR0 (by positivity) hu
    have h2 := wval_shift h hR0 hRC hs0 hs hB0 hB
    linarith

/-- A unit vector sees at most the observed part and one new direction. -/
lemma overlap_le {f : ℕ → Vec d} {m : ℕ} (hf : Ortho f m) (hm : m < d) {w v : Vec d} (hw : ‖w‖ = 1)
    (hv : ‖v‖ = 1) {u : ℝ} (hu0 : 0 ≤ u) (hu : ⟪pick f m w, v⟫ ^ 2 ≤ u ^ 2) :
    ⟪w, v⟫ ^ 2 ≤ seen f v m + 2 * u + u ^ 2 := by
  obtain ⟨h1, h2⟩ := pick_resid hf hm w
  have h3 := hf.seen_le hv
  have h4 := seen_nonneg f v m
  have h5 : ⟪w, v⟫ = ⟪w - resid f m w, v - resid f m v⟫ + ‖resid f m w‖ * ⟪pick f m w, v⟫ := by
    have h6 : ⟪w - resid f m w, resid f m v⟫ = 0 := by
      rw [← resid_symm, map_sub, hf.resid_idem, sub_self, inner_zero_left]
    have h7 : ⟪resid f m w, v⟫ = ‖resid f m w‖ * ⟪pick f m w, v⟫ := by
      rw [← h2]
      conv_lhs => rw [h1, inner_smul_left]
      simp
    rw [inner_sub_right, h6, sub_zero, inner_sub_left, h7]; ring
  have h6 : ‖v - resid f m v‖ ^ 2 = seen f v m := by
    have h8 : ⟪v, resid f m v⟫ = ‖resid f m v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, resid_symm, hf.resid_idem]
    have h9 := hf.seen_resid hv
    rw [norm_sub_sq_real, h8, hv, h9]; ring
  have h7 : ‖resid f m w‖ ≤ 1 ∧ ‖w - resid f m w‖ ≤ 1 := by
    have h8 : ⟪w, resid f m w⟫ = ‖resid f m w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, resid_symm, hf.resid_idem]
    have h9 : ‖w - resid f m w‖ ^ 2 = 1 - ‖resid f m w‖ ^ 2 := by
      rw [norm_sub_sq_real, h8, hw]; ring
    constructor <;> refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    · linarith [sq_nonneg ‖w - resid f m w‖]
    · linarith [sq_nonneg ‖resid f m w‖]
  have h8 : |⟪w, v⟫| ≤ √(seen f v m) + u := by
    rw [h5]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [← h6, Real.sqrt_sq (norm_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) h7.2
    · rw [abs_mul, abs_norm]
      have h9 : |⟪pick f m w, v⟫| ≤ u := abs_le_of_sq_le_sq hu hu0
      exact (mul_le_of_le_one_left (abs_nonneg _) h7.1).trans h9
  have h9 : √(seen f v m) ≤ 1 := Real.sqrt_le_one.2 h3
  calc ⟪w, v⟫ ^ 2 = |⟪w, v⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (√(seen f v m) + u) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h8 2
    _ = seen f v m + 2 * (√(seen f v m) * u) + u ^ 2 := by rw [add_sq, Real.sq_sqrt h4]; ring
    _ ≤ _ := by
        have : √(seen f v m) * u ≤ u := mul_le_of_le_one_left hu0 h9
        linarith

end AdaptiveSpike
