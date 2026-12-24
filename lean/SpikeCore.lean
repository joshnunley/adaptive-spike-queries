import SpikeTilt

/-! # A lower bound for the likelihood ratio in the hidden coordinates -/

set_option linter.unusedSectionVars false

open MeasureTheory
open scoped RealInnerProductSpace

namespace AdaptiveSpike

lemma log_bound {δ : ℝ} (h : |δ| ≤ 1 / 2) :
    -(δ ^ 2 / 2) - 4 * |δ| ^ 3 ≤ δ / (1 + δ) - Real.log (1 + δ) := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -δ) (by rw [abs_neg]; linarith) 2
  rw [abs_neg, Finset.sum_range_succ, Finset.sum_range_one] at h1
  have h2 : |δ| ^ 3 / (1 - |δ|) ≤ 2 * |δ| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg δ) 3]
  norm_num at h1
  have h3 := (abs_le.1 (h1.trans h2)).2
  obtain ⟨h4, h5⟩ := abs_le.1 h
  have h6 : (0 : ℝ) < 1 + δ := by linarith
  have h7 : δ - δ ^ 2 - 2 * |δ| ^ 3 ≤ δ / (1 + δ) := by
    rw [le_div_iff₀ h6]
    have h8 : -(δ ^ 3) ≤ |δ| ^ 3 := by
      rw [← abs_pow]; exact neg_le_abs _
    nlinarith [pow_nonneg (abs_nonneg δ) 3]
  linarith

/-- The exponent of the likelihood ratio in the hidden coordinates. -/
noncomputable def exponent (d a θ δ O ρ : ℝ) : ℝ :=
  θ * O / (1 + δ) + d / 2 * (δ / (1 + δ) - Real.log (1 + δ))
    + a / (4 * d) * (θ ^ 2 * ρ ^ 2 / (1 + δ) ^ 2)

/-- The error in the comparison of the exponent with the Gaussian one. -/
noncomputable def slack (d a l s Ob E₁ P E₂ Q : ℝ) : ℝ :=
  E₁ + 4 * s * Ob + 2 * d * s ^ 3 + (2 * a * s * P ^ 2 + 4 * a * l * P * Q + 4 * a * Q ^ 2) / d
    + a ^ 2 / (4 * d) * (E₂ * (2 * P + E₂) + 3 * s * P ^ 2)

section Pieces

variable {d a l θ δ O ρ B s Ob P E₂ Q u : ℝ}

lemma linear_piece (hs : s ≤ 1 / 2) (h1 : |δ| ≤ s) (h2 : |θ - 1| ≤ s) (h3 : |O| ≤ Ob) :
    O - 4 * s * Ob ≤ θ * O / (1 + δ) := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans h1
  have hp : 1 / 2 ≤ 1 + δ := by linarith [(abs_le.1 h1).1]
  have hp0 : 0 < 1 + δ := by linarith
  have h4 : θ * O / (1 + δ) - O = (θ - 1 - δ) / (1 + δ) * O := by field_simp; ring
  have h5 : |(θ - 1 - δ) / (1 + δ)| ≤ 4 * s := by
    rw [abs_div, abs_of_pos hp0, div_le_iff₀ hp0]
    have h6 : |θ - 1 - δ| ≤ 2 * s := (abs_sub _ _).trans (by linarith)
    calc _ ≤ 4 * s * (1 / 2) := by linarith
      _ ≤ _ := by gcongr
  have h7 : |θ * O / (1 + δ) - O| ≤ 4 * s * Ob := by
    rw [h4, abs_mul]; exact mul_le_mul h5 h3 (abs_nonneg _) (by linarith)
  linarith [(abs_le.1 h7).1]

lemma log_piece (hd : 0 < d) (hs : s ≤ 1 / 2) (h1 : |δ| ≤ s) :
    -(d * δ ^ 2 / 4) - 2 * d * s ^ 3 ≤ d / 2 * (δ / (1 + δ) - Real.log (1 + δ)) := by
  have e2 := mul_le_mul_of_nonneg_left (log_bound (h1.trans hs)) (show 0 ≤ d / 2 by linarith)
  have e3 : |δ| ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
  have e4 : 2 * d * |δ| ^ 3 ≤ 2 * d * s ^ 3 := by gcongr
  linarith [show d / 2 * (-(δ ^ 2 / 2) - 4 * |δ| ^ 3) = -(d * δ ^ 2 / 4) - 2 * d * |δ| ^ 3 by ring]

lemma inv_piece (hs : s ≤ 1 / 2) (h1 : |δ| ≤ s) : 1 - 2 * s ≤ 1 / (1 + δ) ^ 2 := by
  obtain ⟨d1, d2⟩ := abs_le.1 h1
  have hp : 0 < 1 + δ := by linarith
  rw [le_div_iff₀ (by positivity)]
  have i1 : 0 ≤ δ ^ 2 * (3 + 2 * δ) := mul_nonneg (sq_nonneg _) (by linarith)
  have i2 : (1 - 2 * s) * (1 + δ) ^ 2 ≤ (1 - 2 * δ) * (1 + δ) ^ 2 := by gcongr
  linarith [show (1 - 2 * δ) * (1 + δ) ^ 2 = 1 - δ ^ 2 * (3 + 2 * δ) by ring]

lemma diff_piece (h5 : 0 ≤ ρ) (h6 : ρ ≤ P) (h7 : |ρ - u| ≤ E₂) :
    ρ ^ 2 - u ^ 2 ≤ E₂ * (2 * P + E₂) := by
  have hE : 0 ≤ E₂ := (abs_nonneg _).trans h7
  have h8 : |ρ + u| ≤ 2 * P + E₂ := by
    have : ρ + u = 2 * ρ - (ρ - u) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * ρ)]; linarith
  calc _ = (ρ - u) * (ρ + u) := by ring
    _ ≤ |(ρ - u) * (ρ + u)| := le_abs_self _
    _ = |ρ - u| * |ρ + u| := abs_mul _ _
    _ ≤ _ := mul_le_mul h7 h8 (abs_nonneg _) hE

lemma square_piece (hs : s ≤ 1 / 2) (h2 : |θ - 1| ≤ s) : θ ^ 2 ≤ 1 + 3 * s ∧ θ ^ 2 ≤ 4 := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans h2
  obtain ⟨t1, t2⟩ := abs_le.1 h2
  have h3 : θ ^ 2 ≤ (1 + s) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h4 : s ^ 2 ≤ s * (1 / 2) := by rw [sq]; gcongr
  have h5 : (1 + s) ^ 2 = 1 + 2 * s + s ^ 2 := by ring
  constructor <;> linarith

lemma cross_piece (ha : 0 ≤ a) (hl : 0 ≤ l) (hs0 : 0 ≤ s) (h4 : θ ^ 2 ≤ 4) (h5 : 0 ≤ ρ)
    (h6 : ρ ≤ P) (h8 : |B| ≤ Q) :
    θ ^ 2 * (2 * a * s * ρ ^ 2 + 4 * a * l * (ρ * B) + 4 * a * B ^ 2)
      ≤ 4 * (2 * a * s * P ^ 2 + 4 * a * l * (P * Q) + 4 * a * Q ^ 2) := by
  have hP : 0 ≤ P := h5.trans h6
  have hQ : 0 ≤ Q := (abs_nonneg _).trans h8
  have hB2 : B ^ 2 ≤ Q ^ 2 := by rw [← sq_abs B]; exact pow_le_pow_left₀ (abs_nonneg _) h8 2
  have hρB : ρ * B ≤ P * Q := (mul_le_mul_of_nonneg_left ((le_abs_self B).trans h8) h5).trans
    (mul_le_mul_of_nonneg_right h6 hQ)
  have hal : 0 ≤ a * l := mul_nonneg ha hl
  have g2 : 2 * a * s * ρ ^ 2 + 4 * a * l * (ρ * B) + 4 * a * B ^ 2
      ≤ 2 * a * s * P ^ 2 + 4 * a * l * (P * Q) + 4 * a * Q ^ 2 := by
    have i1 : 2 * a * s * ρ ^ 2 ≤ 2 * a * s * P ^ 2 := by gcongr
    have i2 : 4 * a * l * (ρ * B) ≤ 4 * a * l * (P * Q) :=
      mul_le_mul_of_nonneg_left hρB (by linarith)
    have i3 : 4 * a * B ^ 2 ≤ 4 * a * Q ^ 2 := by gcongr
    linarith
  have g3 : 0 ≤ 2 * a * s * P ^ 2 + 4 * a * l * (P * Q) + 4 * a * Q ^ 2 := by positivity
  exact (mul_le_mul_of_nonneg_left g2 (sq_nonneg θ)).trans (mul_le_mul_of_nonneg_right h4 g3)

lemma main_piece (ha : 1 ≤ a) (hs0 : 0 ≤ s) (h3 : θ ^ 2 ≤ 1 + 3 * s) (h5 : 0 ≤ ρ) (h6 : ρ ≤ P)
    (h7 : |ρ - u| ≤ E₂) : θ ^ 2 * (a * (a - 1) * ρ ^ 2)
      ≤ a * (a - 1) * u ^ 2 + a ^ 2 * (E₂ * (2 * P + E₂) + 3 * s * P ^ 2) := by
  have hP : 0 ≤ P := h5.trans h6
  have hE : 0 ≤ E₂ := (abs_nonneg _).trans h7
  have hρP : ρ ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ h5 h6 2
  have g0 := diff_piece h5 h6 h7
  have ha1 : 0 ≤ a * (a - 1) := mul_nonneg (by linarith) (by linarith)
  have g5 : θ ^ 2 * ρ ^ 2 ≤ u ^ 2 + (E₂ * (2 * P + E₂) + 3 * s * P ^ 2) := by
    have i1 : θ ^ 2 * ρ ^ 2 ≤ (1 + 3 * s) * ρ ^ 2 := by gcongr
    have i2 : s * ρ ^ 2 ≤ s * P ^ 2 := by gcongr
    linarith [show (1 + 3 * s) * ρ ^ 2 = ρ ^ 2 + 3 * (s * ρ ^ 2) by ring]
  have g6 : 0 ≤ E₂ * (2 * P + E₂) + 3 * s * P ^ 2 := by positivity
  have g7 : a * (a - 1) ≤ a ^ 2 := by linarith [show a * (a - 1) = a ^ 2 - a by ring]
  calc _ = a * (a - 1) * (θ ^ 2 * ρ ^ 2) := by ring
    _ ≤ a * (a - 1) * (u ^ 2 + (E₂ * (2 * P + E₂) + 3 * s * P ^ 2)) := by gcongr
    _ = a * (a - 1) * u ^ 2 + a * (a - 1) * (E₂ * (2 * P + E₂) + 3 * s * P ^ 2) := by ring
    _ ≤ _ := by gcongr

lemma quad_piece (hd : 0 < d) (ha : 1 ≤ a) (hl : 0 ≤ l) (hla : l ^ 2 = a)
    (hδ : d * δ = θ * (a * ρ + 2 * l * B)) (hs : s ≤ 1 / 2) (h1 : |δ| ≤ s) (h2 : |θ - 1| ≤ s)
    (h5 : 0 ≤ ρ) (h6 : ρ ≤ P) (h7 : |ρ - u| ≤ E₂) (h8 : |B| ≤ Q) :
    -(a * (a - 1) * u ^ 2) / (4 * d)
      - (2 * a * s * P ^ 2 + 4 * a * l * P * Q + 4 * a * Q ^ 2) / d
      - a ^ 2 / (4 * d) * (E₂ * (2 * P + E₂) + 3 * s * P ^ 2)
      ≤ -(d * δ ^ 2 / 4) + a / (4 * d) * (θ ^ 2 * ρ ^ 2 / (1 + δ) ^ 2) := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans h1
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨h3, h4⟩ := square_piece hs h2
  have g1 := cross_piece ha0 hl hs0 h4 h5 h6 h8
  have g4 := main_piece ha hs0 h3 h5 h6 h7
  have e5 : d * δ ^ 2 = θ ^ 2 / d * (a * ρ + 2 * l * B) ^ 2 := by
    have : δ = θ * (a * ρ + 2 * l * B) / d := by rw [← hδ]; field_simp
    rw [this]; field_simp
  have f1 : a / (4 * d) * (θ ^ 2 * ρ ^ 2 * (1 - 2 * s))
      ≤ a / (4 * d) * (θ ^ 2 * ρ ^ 2 / (1 + δ) ^ 2) := by
    rw [div_eq_mul_one_div (θ ^ 2 * ρ ^ 2)]
    have := inv_piece hs h1
    gcongr
  have f2 : -(θ ^ 2 / d * (a * ρ + 2 * l * B) ^ 2 / 4)
      + a / (4 * d) * (θ ^ 2 * ρ ^ 2 * (1 - 2 * s))
      = (-(θ ^ 2 * (a * (a - 1) * ρ ^ 2)) - θ ^ 2 * (2 * a * s * ρ ^ 2 + 4 * a * l * (ρ * B)
        + 4 * a * B ^ 2)) / (4 * d) := by
    field_simp; rw [← hla]; ring
  have f3 : -(a * (a - 1) * u ^ 2) / (4 * d)
      - (2 * a * s * P ^ 2 + 4 * a * l * P * Q + 4 * a * Q ^ 2) / d
      - a ^ 2 / (4 * d) * (E₂ * (2 * P + E₂) + 3 * s * P ^ 2)
      = (-(a * (a - 1) * u ^ 2) - 4 * (2 * a * s * P ^ 2 + 4 * a * l * (P * Q)
        + 4 * a * Q ^ 2) - a ^ 2 * (E₂ * (2 * P + E₂) + 3 * s * P ^ 2)) / (4 * d) := by
    field_simp
  rw [f3, e5]
  refine le_trans ?_ (add_le_add_right f1 _)
  rw [f2]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

end Pieces

lemma exponent_lower {d a l θ δ O ρ B G S U V s Ob E₁ P E₂ Q : ℝ} (hd : 0 < d) (ha : 1 ≤ a)
    (hl : 0 ≤ l) (hla : l ^ 2 = a) (hδ : d * δ = θ * (a * ρ + 2 * l * B)) (hs : s ≤ 1 / 2)
    (h1 : |δ| ≤ s) (h2 : |θ - 1| ≤ s) (h3 : |O| ≤ Ob) (h4 : |O - G ^ 2 * S| ≤ E₁) (h5 : 0 ≤ ρ)
    (h6 : ρ ≤ P) (h7 : |ρ - G ^ 2 * U| ≤ E₂) (h8 : |B| ≤ Q)
    (h9 : a * (a - 1) * U ^ 2 / (4 * d) ≤ V / 2) :
    G ^ 2 * S - G ^ 4 * V / 2 - slack d a l s Ob E₁ P E₂ Q ≤ exponent d a θ δ O ρ := by
  have e1 := linear_piece hs h1 h2 h3
  have e2 := log_piece hd hs h1
  have e3 := quad_piece hd ha hl hla hδ hs h1 h2 h5 h6 h7 h8
  have e4 := (abs_le.1 h4).1
  have e8 : -(G ^ 4 * V / 2) ≤ -(a * (a - 1) * (G ^ 2 * U) ^ 2) / (4 * d) := by
    have := mul_le_mul_of_nonneg_left h9 (show 0 ≤ G ^ 4 by positivity)
    calc _ = -(G ^ 4 * (V / 2)) := by ring
      _ ≤ -(G ^ 4 * (a * (a - 1) * U ^ 2 / (4 * d))) := by linarith
      _ = _ := by ring
  rw [exponent, slack]
  linarith

variable {d : ℕ}

/-- The exponent of the density in the hidden coordinates. -/
noncomputable def ell (x n f : ℕ → Vec d) (l : ℝ) (T : ℕ) (g : Vec d) : ℝ :=
  logLR x n l (unitize (hid x (fun j => f (2 * j + 1)) l T g)) T
    - d * Real.log (‖hid x (fun j => f (2 * j + 1)) l T g‖ / ‖g‖)

/-- The linear term of the exponent at date `j`. -/
noncomputable def linterm (x n f : ℕ → Vec d) (l : ℝ) (g : Vec d) (j : ℕ) : ℝ :=
  hcoef x f l g j ^ 2 * ⟪n j, x j⟫ / √2 + hcoef x f l g j * cross x n f l g j
    + (⟪f (2 * j + 1), n j⟫ - √d) * (hcoef x f l g j * ⟪f (2 * j + 1), g⟫)
    + l * ((⟪f (2 * j + 1), n j⟫ - √d) * hcoef x f l g j ^ 2)

/-- The exact form of the exponent. -/
lemma Track.ell_eq {T : ℕ} {x n f : ℕ → Vec d} (h : Track T x n f) {l : ℝ} (hd : 0 < d) {g : Vec d}
    (hg : g ≠ 0) (hz : hid x (fun j => f (2 * j + 1)) l T g ≠ 0) :
    ell x n f l T g = exponent d (l ^ 2) (d / ‖g‖ ^ 2)
      ((l ^ 2 * ∑ j ∈ Finset.range T, hcoef x f l g j ^ 2
        + 2 * l * ∑ j ∈ Finset.range T, hcoef x f l g j * ⟪f (2 * j + 1), g⟫) / ‖g‖ ^ 2)
      (l / √d * ∑ j ∈ Finset.range T, linterm x n f l g j)
      (∑ j ∈ Finset.range T, hcoef x f l g j ^ 2) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdr
  have hsq : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hdr.le
  have hN : 0 < ‖g‖ ^ 2 := by have := norm_pos_iff.2 hg; positivity
  set z := hid x (fun j => f (2 * j + 1)) l T g with hzdef
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hnorm := h.hid_norm (l := l) g
  rw [← hzdef] at hnorm
  set ρ := ∑ j ∈ Finset.range T, hcoef x f l g j ^ 2 with hρ
  set B := ∑ j ∈ Finset.range T, hcoef x f l g j * ⟪f (2 * j + 1), g⟫ with hB
  set δ := (l ^ 2 * ρ + 2 * l * B) / ‖g‖ ^ 2 with hδ
  have h1δ : 1 + δ = ‖z‖ ^ 2 / ‖g‖ ^ 2 := by rw [hδ, hnorm]; field_simp; ring
  have hux : ∀ j ∈ Finset.range T, ⟪x j, unitize z⟫ = ‖z‖⁻¹ * hcoef x f l g j := fun j hj => by
    rw [unitize, inner_smul_right, h.hid_x (Finset.mem_range.1 hj)]
  have hun : ∀ j ∈ Finset.range T, ⟪resid x (j + 1) (n j), unitize z⟫
      = ‖z‖⁻¹ * (cross x n f l g j
        + ⟪f (2 * j + 1), n j⟫ * (⟪f (2 * j + 1), g⟫ + l * hcoef x f l g j)) := fun j hj => by
    rw [unitize, inner_smul_right, h.column_hid (Finset.mem_range.1 hj)]
  have s1 : ∑ j ∈ Finset.range T, ⟪x j, unitize z⟫ ^ 2 = ρ / ‖z‖ ^ 2 := by
    rw [hρ, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hux j hj]; field_simp
  have s2 : ∑ j ∈ Finset.range T, (⟪x j, unitize z⟫ ^ 2 * ⟪n j, x j⟫ / √2
        + ⟪x j, unitize z⟫ * ⟪resid x (j + 1) (n j), unitize z⟫)
      = (∑ j ∈ Finset.range T, linterm x n f l g j + √d * (B + l * ρ)) / ‖z‖ ^ 2 := by
    rw [hρ, hB, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hux j hj, hun j hj, linterm]
    field_simp
    ring
  have hlog : Real.log (‖z‖ / ‖g‖) = Real.log (1 + δ) / 2 := by
    rw [h1δ, ← div_pow, Real.log_pow]; push_cast; ring
  have hδ2 : δ / (1 + δ) = (l ^ 2 * ρ + 2 * l * B) / ‖z‖ ^ 2 := by
    rw [h1δ, hδ]; field_simp
  rw [ell, logLR, s1, s2, hlog, exponent, hδ2, h1δ]
  set L := ∑ j ∈ Finset.range T, linterm x n f l g j
  have hz2 : ‖z‖ ^ 2 ≠ 0 := by positivity
  have hdd : √d * √d = (d : ℝ) := by rw [← sq, hsq]
  have e1 : √d * l * ((L + √d * (B + l * ρ)) / ‖z‖ ^ 2)
      = (√d * l * L + √d * √d * (l * B + l ^ 2 * ρ)) / ‖z‖ ^ 2 := by
    field_simp
  rw [hdd] at e1
  have e2 : d / ‖g‖ ^ 2 * (l / √d * L) / (‖z‖ ^ 2 / ‖g‖ ^ 2) = √d * l * L / ‖z‖ ^ 2 := by
    have : (d : ℝ) / √d = √d := by rw [div_eq_iff hsd.ne', ← sq, hsq]
    calc _ = (d / √d) * l * L / ‖z‖ ^ 2 := by field_simp
      _ = _ := by rw [this]
  rw [e1, e2]
  field_simp
  ring

end AdaptiveSpike
