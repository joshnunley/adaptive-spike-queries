import SpikeWave

/-! # The tridiagonal form of a symmetric operator in a Krylov basis -/

set_option linter.unusedSectionVars false

open Module
open scoped RealInnerProductSpace

namespace AdaptiveSpike

variable {d : ℕ}

lemma Ortho.full {x : ℕ → Vec d} (hx : Ortho x d) (z : Vec d) : resid x d z = 0 := by
  have h1 : Orthonormal ℝ fun i : Fin d => x i := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hx i i.2 j j.2]
    simp [Fin.ext_iff]
  have h2 : Fintype.card (Fin d) = finrank ℝ (Vec d) := by simp
  have h3 := h1.linearIndependent.span_eq_top_of_card_eq_finrank' h2
  have h4 : ∀ w ∈ Submodule.span ℝ (Set.range fun i : Fin d => x i), ⟪w, resid x d z⟫ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hx.inner_resid i.2 z
    | zero => exact inner_zero_left _
    | add u w _ _ hu hw => rw [inner_add_left, hu, hw, add_zero]
    | smul c w _ hw => rw [inner_smul_left, hw, mul_zero]
  exact inner_self_eq_zero.1 (h4 _ (by rw [h3]; trivial))

lemma Ortho.expand {x : ℕ → Vec d} (hx : Ortho x d) (z : Vec d) :
    z = ∑ i ∈ Finset.range d, ⟪x i, z⟫ • x i := by
  have h1 := resid_apply x d z
  rw [hx.full, eq_comm, sub_eq_zero] at h1
  exact h1

lemma Ortho.parseval {x : ℕ → Vec d} (hx : Ortho x d) (z : Vec d) :
    ∑ i ∈ Finset.range d, ⟪x i, z⟫ ^ 2 = ‖z‖ ^ 2 := by
  have h1 := hx.norm_resid z
  rw [hx.full, norm_zero] at h1
  linarith

/-- The Schur test for a band of width three. -/
lemma schur_band {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) {M : ℕ → ℕ → ℝ}
    (hM : ∀ m < d, ∀ i < d, |M m i| ≤ (if m = i then A else 0) + (if m + 1 = i then C else 0)
      + (if i + 1 = m then C else 0)) (Y Z : ℕ → ℝ) :
    ∑ i ∈ Finset.range d, ∑ m ∈ Finset.range d, Y i * Z m * M m i
      ≤ (A + 2 * C) * ((∑ i ∈ Finset.range d, Y i ^ 2 + ∑ i ∈ Finset.range d, Z i ^ 2) / 2) := by
  set K : ℕ → ℕ → ℝ := fun m i => (if m = i then A else 0) + (if m + 1 = i then C else 0)
      + (if i + 1 = m then C else 0) with hK
  have k0 : ∀ m i, 0 ≤ K m i := fun m i => by simp only [hK]; positivity
  have k1 : ∀ m i, K m i = K i m := fun m i => by
    simp only [hK, eq_comm (a := m) (b := i)]; ring
  have k2 : ∀ i, ∑ m ∈ Finset.range d, K m i ≤ A + 2 * C := fun i => by
    simp only [hK, Finset.sum_add_distrib]
    have e1 : ∑ m ∈ Finset.range d, (if m = i then A else 0) ≤ A := by
      rw [Finset.sum_ite_eq']; split_ifs <;> linarith
    have e2 : ∑ m ∈ Finset.range d, (if i + 1 = m then C else 0) ≤ C := by
      rw [Finset.sum_ite_eq]; split_ifs <;> linarith
    have e3 : ∑ m ∈ Finset.range d, (if m + 1 = i then C else 0) ≤ C := by
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [Finset.sum_eq_zero fun m _ => if_neg (by omega)]; exact hC
      · have : ∀ m, (if m + 1 = i then C else 0) = if m = i - 1 then C else 0 := fun m => by
          congr 1; exact propext (by omega)
        simp only [this]
        rw [Finset.sum_ite_eq']; split_ifs <;> linarith
    linarith
  calc _ ≤ ∑ i ∈ Finset.range d, ∑ m ∈ Finset.range d, (Y i ^ 2 / 2 * K m i + Z m ^ 2 / 2 * K m i) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun m hm => ?_
        have h1 := hM m (Finset.mem_range.1 hm) i (Finset.mem_range.1 hi)
        calc Y i * Z m * M m i ≤ |Y i * Z m| * |M m i| := by rw [← abs_mul]; exact le_abs_self _
          _ ≤ ((Y i ^ 2 + Z m ^ 2) / 2) * K m i := by
              have h2 : |Y i * Z m| ≤ (Y i ^ 2 + Z m ^ 2) / 2 := by
                rw [abs_mul]
                nlinarith [sq_nonneg (|Y i| - |Z m|), sq_abs (Y i), sq_abs (Z m)]
              exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ = ∑ i ∈ Finset.range d, Y i ^ 2 / 2 * ∑ m ∈ Finset.range d, K m i
        + ∑ m ∈ Finset.range d, Z m ^ 2 / 2 * ∑ i ∈ Finset.range d, K m i := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range d, Y i ^ 2 / 2 * (A + 2 * C)
        + ∑ m ∈ Finset.range d, Z m ^ 2 / 2 * (A + 2 * C) := by
        gcongr with i _ m _
        · exact k2 i
        · simp only [k1 m]; exact k2 m
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div]; ring

/-- An orthonormal basis `x` in which each product `S x i` reaches only the next direction. -/
structure Tri (S : Vec d →ₗ[ℝ] Vec d) (x : ℕ → Vec d) : Prop where
  symm : S.IsSymmetric
  ortho : Ortho x d
  next : ∀ i, i + 1 < d → resid x (i + 1) (S (x i)) = ‖resid x (i + 1) (S (x i))‖ • x (i + 1)

/-- The diagonal entries. -/
noncomputable def diagT (S : Vec d →ₗ[ℝ] Vec d) (x : ℕ → Vec d) (i : ℕ) : ℝ := ⟪x i, S (x i)⟫

/-- The entries next to the diagonal. -/
noncomputable def offT (S : Vec d →ₗ[ℝ] Vec d) (x : ℕ → Vec d) (i : ℕ) : ℝ := ‖resid x (i + 1) (S (x i))‖

section Form

variable {S : Vec d →ₗ[ℝ] Vec d} {x : ℕ → Vec d} (h : Tri S x)
include h

lemma Tri.below {m i : ℕ} (hm : m < i) (hi : i < d) : ⟪x m, S (x i)⟫ = if m + 1 = i then offT S x m else 0 := by
  have h1 : resid x (m + 1) (x i) = x i := resid_of_orth fun k hk =>
    h.ortho.ne (by omega) hi (by omega)
  rw [← h.symm, ← h1, ← resid_symm, h.next m (by omega), inner_smul_left, h.ortho _ (by omega) _ hi]
  simp [offT]

lemma Tri.zero (hd : 1 < d) : S (x 0) = diagT S x 0 • x 0 + offT S x 0 • x 1 := by
  have h1 := h.next 0 hd
  have h2 := resid_apply x 1 (S (x 0))
  rw [Finset.sum_range_one] at h2
  rw [zero_add] at h1
  rw [h1] at h2
  rw [diagT, offT, zero_add, h2]; abel

lemma Tri.succ {i : ℕ} (hd : i + 2 < d) :
    S (x (i + 1)) = offT S x i • x i + diagT S x (i + 1) • x (i + 1) + offT S x (i + 1) • x (i + 2) := by
  have h1 := h.next (i + 1) hd
  have h2 := resid_apply x (i + 1 + 1) (S (x (i + 1)))
  have h3 : ∑ m ∈ Finset.range i, ⟪x m, S (x (i + 1))⟫ • x m = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm := Finset.mem_range.1 hm
    rw [h.below (by omega) (by omega), if_neg (by omega), zero_smul]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h3, zero_add, h.below (by omega) (by omega), if_pos rfl,
    h1] at h2
  rw [diagT]
  change _ = _ + _ + ‖resid x (i + 1 + 1) (S (x (i + 1)))‖ • x (i + 2)
  rw [h2]; abel

/-- **The norm of a tridiagonal operator.** -/
theorem Tri.norm_le {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (h1 : ∀ i < d, |diagT S x i| ≤ A)
    (h2 : ∀ i < d, offT S x i ≤ C) (y : Vec d) : ‖S y‖ ≤ (A + 2 * C) * ‖y‖ := by
  have hM : ∀ m < d, ∀ i < d, |⟪x m, S (x i)⟫| ≤ (if m = i then A else 0) + (if m + 1 = i then C else 0)
      + (if i + 1 = m then C else 0) := by
    intro m hm i hi
    have h0 : ∀ {j}, 0 ≤ offT S x j := norm_nonneg _
    rcases lt_trichotomy m i with hmi | rfl | hmi
    · rw [h.below hmi hi, if_neg hmi.ne, if_neg (by omega : ¬ i + 1 = m), zero_add, add_zero]
      split_ifs
      · rw [abs_of_nonneg h0]; exact h2 m hm
      · simp
    · rw [if_pos rfl, if_neg (by omega), add_zero, add_zero]; exact h1 m hm
    · rw [← h.symm, real_inner_comm, h.below hmi hm, if_neg hmi.ne', if_neg (by omega : ¬ m + 1 = i),
        zero_add, zero_add]
      split_ifs
      · rw [abs_of_nonneg h0]; exact h2 i hi
      · simp
  have key : ∀ z, ⟪z, S y⟫ ≤ (A + 2 * C) * ((‖y‖ ^ 2 + ‖z‖ ^ 2) / 2) := fun z => by
    have e1 : ⟪z, S y⟫ = ∑ i ∈ Finset.range d, ∑ m ∈ Finset.range d,
        ⟪x i, y⟫ * ⟪x m, z⟫ * ⟪x m, S (x i)⟫ := by
      conv_lhs => rw [h.ortho.expand y, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, inner_smul_right]
      conv_lhs => rw [h.ortho.expand z, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [inner_smul_left]; simp [mul_assoc]
    rw [e1, ← h.ortho.parseval y, ← h.ortho.parseval z]
    exact schur_band hA hC hM _ _
  rcases eq_or_ne (S y) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  · have hn : 0 < ‖S y‖ := norm_pos_iff.2 h0
    have h3 := key ((‖y‖ / ‖S y‖) • S y)
    rw [inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, norm_div, norm_norm, norm_norm,
      div_mul_cancel₀ _ hn.ne'] at h3
    simp only [conj_trivial] at h3
    have h4 : ‖y‖ / ‖S y‖ * ‖S y‖ ^ 2 = ‖y‖ * ‖S y‖ := by field_simp
    rw [h4] at h3
    rcases eq_or_ne y 0 with hy | hy
    · exact absurd (by rw [hy, map_zero]) h0
    · have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
      refine le_of_mul_le_mul_left ?_ hy0
      linarith

/-- The defect of the basis in the Chebyshev recursion. -/
lemma Tri.defect_le {ε : ℝ} {i : ℕ} (hd : i + 1 < d) (h1 : ∀ m ≤ i, |diagT S x m| ≤ ε)
    (h2 : ∀ m ≤ i, |offT S x m - 1| ≤ ε) : ‖defect S x i‖ ≤ 3 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h1 0 (Nat.zero_le _))
  have hn : ∀ {c : ℝ} {j : ℕ}, j < d → |c| ≤ ε → ‖c • x j‖ ≤ ε := fun hj hc => by
    rw [norm_smul, h.ortho.norm hj, mul_one]; exact hc
  cases i with
  | zero =>
    have h3 : defect S x 0 = diagT S x 0 • x 0 + (offT S x 0 - 1) • x 1 := by
      rw [defect, h.zero hd, sub_smul, one_smul]; abel
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    linarith [hn (by omega : 0 < d) (h1 0 le_rfl), hn hd (h2 0 le_rfl)]
  | succ k =>
    have h3 : defect S x (k + 1) = (offT S x k - 1) • x k + diagT S x (k + 1) • x (k + 1)
        + (offT S x (k + 1) - 1) • x (k + 2) := by
      rw [defect, h.succ hd, sub_smul, sub_smul, one_smul, one_smul]; abel
    rw [h3]
    refine (norm_add₃_le).trans ?_
    linarith [hn (by omega : k < d) (h2 k (by omega)), hn (by omega : k + 1 < d) (h1 (k + 1) le_rfl),
      hn hd (h2 (k + 1) le_rfl)]

end Form

end AdaptiveSpike
