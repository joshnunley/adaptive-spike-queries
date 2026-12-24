import SpikeSame
import SpikeScore

/-! # The polynomial readout, deterministic part

The readout (23) weighs the Chebyshev iterates by the values of the same polynomials at `l + 1 / l`. It is
almost parallel to the sum with weights `l ^ j`. -/

set_option linter.unusedSectionVars false

open Module
open scoped RealInnerProductSpace

namespace AdaptiveSpike

variable {d : ℕ}

/-- The readout (23) before normalization. -/
noncomputable def poly (l : ℝ) (f : ℕ → Vec d) (T : ℕ) : Vec d :=
  ∑ j ∈ Finset.range (T + 1), cheb (l + 1 / l) j • f j

/-- The part of the weights that decreases with the date. -/
noncomputable def faint (l : ℝ) (f : ℕ → Vec d) (T : ℕ) : Vec d :=
  ∑ j ∈ Finset.range (T + 1), (1 / l) ^ (j + 2) • f j

lemma poly_split {l : ℝ} (hl : 1 < l) (f : ℕ → Vec d) (T : ℕ) :
    top l • poly l f T = linear l f T - faint l f T := by
  have h0 : 0 < l := by linarith
  have h1 : l ^ 2 - 1 ≠ 0 := by nlinarith
  rw [poly, linear, faint, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← sub_smul]
  congr 1
  have e : l - 1 / l = (l ^ 2 - 1) / l := by field_simp
  rw [polynomial hl, top, e, one_div, inv_pow, inv_pow]
  field_simp
  ring

lemma unitize_scale {c : ℝ} (hc : 0 < c) (x : Vec d) : unitize (c • x) = unitize x := by
  rw [unitize, unitize, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  field_simp

/-- A small change of a vector is a small change of its direction. -/
lemma unitize_near {a e : Vec d} (ha : a ≠ 0) : ‖unitize (a - e) - unitize a‖ ≤ 2 * ‖e‖ / ‖a‖ := by
  have h0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  by_cases hb : a - e = 0
  · have h1 : e = a := (sub_eq_zero.1 hb).symm
    rw [hb, h1, unitize, smul_zero, zero_sub, norm_neg, norm_unitize ha, mul_div_assoc, div_self h0.ne']; norm_num
  · have h1 : 0 < ‖a - e‖ := norm_pos_iff.2 hb
    have e1 : unitize (a - e) - unitize a = (‖a - e‖⁻¹ - ‖a‖⁻¹) • (a - e) - ‖a‖⁻¹ • e := by
      rw [unitize, unitize]; module
    have h2 : ‖(‖a - e‖⁻¹ - ‖a‖⁻¹) • (a - e)‖ ≤ ‖e‖ / ‖a‖ := by
      rw [norm_smul, Real.norm_eq_abs, inv_sub_inv h1.ne' h0.ne', abs_div, abs_of_pos (mul_pos h1 h0)]
      have h3 : |‖a‖ - ‖a - e‖| ≤ ‖e‖ := by
        have := abs_norm_sub_norm_le a (a - e)
        rwa [sub_sub_cancel] at this
      calc _ = |‖a‖ - ‖a - e‖| / ‖a‖ := by field_simp
        _ ≤ _ := by gcongr
    have h4 : ‖‖a‖⁻¹ • e‖ = ‖a‖⁻¹ * ‖e‖ := by rw [norm_smul, norm_inv, norm_norm]
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [h4]
    calc _ ≤ ‖e‖ / ‖a‖ + ‖a‖⁻¹ * ‖e‖ := by gcongr
      _ = _ := by field_simp; ring

namespace Filt

variable {l y D : ℝ} {T : ℕ} {S : Vec d →ₗ[ℝ] Vec d} {v u : Vec d} {xv xu f : ℕ → Vec d}
  (h : Filt l y D T S v u xv xu f)
include h

lemma iterate_size {j : ℕ} (hj : j ≤ T) : ‖f j‖ ≤ 3 * l ^ j := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  have h1 := h.iterate_close hj
  have hG := h.disc_le le_rfl
  set G := disc l S v u T
  have hlj : 1 ≤ l ^ j := one_le_pow₀ h.l1.le
  have h2 : ‖∑ i ∈ Finset.range j, (l * (l ^ i * G)) • xv (j - 1 - i)‖ ≤ l ^ j := by
    have e : ∀ i ∈ Finset.range j, ‖(l * (l ^ i * G)) • xv (j - 1 - i)‖ ≤ l * |G| * l ^ i := fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [norm_smul, h.ov.norm (by omega), mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos b3,
        abs_of_pos (pow_pos b3 i)]
      exact le_of_eq (by ring)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum e).trans ?_)
    rw [← Finset.mul_sum]
    calc _ ≤ y * (y ^ 6 / D * y) * (y * l ^ j) := by gcongr; exact h.ly; exact h.geom_le j
      _ = y ^ 9 / D * l ^ j := by ring
      _ ≤ 1 * l ^ j := by gcongr; exact h.small (by norm_num)
      _ = _ := one_mul _
  have h3 : y ^ 6 / D * y ^ 16 ≤ 1 := by
    calc _ = y ^ 22 / D := by ring
      _ ≤ 1 := h.small (by norm_num)
  have h4 := norm_add_le (xu j) (∑ i ∈ Finset.range j, (l * (l ^ i * G)) • xv (j - 1 - i))
  rw [h.ou.norm (by omega)] at h4
  have h5 := norm_le_norm_add_norm_sub (xu j + ∑ i ∈ Finset.range j, (l * (l ^ i * G)) • xv (j - 1 - i)) (f j)
  rw [norm_sub_rev] at h5
  linarith

lemma faint_le : ‖faint l f T‖ ≤ 3 * y := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  have hl1 : 1 / l ≤ 1 := by rw [div_le_one b3]; exact h.l1.le
  have e : ∀ j ∈ Finset.range (T + 1), ‖(1 / l) ^ (j + 2) • f j‖ ≤ 3 := fun j hj => by
    have hj := Finset.mem_range.1 hj
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc _ ≤ (1 / l) ^ j * (3 * l ^ j) := by
          gcongr ?_ * ?_
          · exact pow_le_pow_of_le_one (by positivity) hl1 (by omega)
          · exact h.iterate_size (by omega)
      _ = 3 * (1 / l * l) ^ j := by rw [mul_pow]; ring
      _ = 3 := by rw [one_div_mul_cancel b3.ne', one_pow, mul_one]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum e).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  gcongr
  push_cast; exact h.Ty

/-- **The polynomial readout and the linear estimate have almost the same direction.** -/
lemma poly_near (hL : y ^ 3 ≤ l ^ T) : ‖unitize (poly l f T) - unitize (linear l f T)‖ ≤ 12 / y ^ 2 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  have hl2 : 1 < l ^ 2 := by nlinarith [h.l1]
  have h1 := h.linear_large
  have h2 : l ^ T / 2 ≤ ‖linear l f T‖ := by
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    refine le_trans ?_ h1
    have : 0 < (l ^ T) ^ 2 := by positivity
    calc (l ^ T / 2) ^ 2 = (l ^ T) ^ 2 / 4 := by ring
      _ ≤ _ := by linarith
  have h3 : 0 < l ^ T := by positivity
  have h4 : linear l f T ≠ 0 := fun h0 => by rw [h0, norm_zero] at h2; linarith
  rw [← unitize_scale (top_pos hl2) (poly l f T), poly_split h.l1]
  refine (unitize_near h4).trans ?_
  have h5 := h.faint_le
  rw [div_le_div_iff₀ (norm_pos_iff.2 h4) (by positivity)]
  calc 2 * ‖faint l f T‖ * y ^ 2 ≤ 2 * (3 * y) * y ^ 2 := by gcongr
    _ = 6 * y ^ 3 := by ring
    _ ≤ 6 * l ^ T := by gcongr
    _ = 12 * (l ^ T / 2) := by ring
    _ ≤ _ := by gcongr

end Filt

end AdaptiveSpike
