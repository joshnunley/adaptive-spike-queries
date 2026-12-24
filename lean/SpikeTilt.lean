import SpikeActive

/-! # The likelihood ratio in the hidden coordinates -/

set_option linter.unusedSectionVars false

open MeasureTheory
open scoped RealInnerProductSpace

namespace AdaptiveSpike

variable {d : ℕ}

/-- The coordinate of the hidden vector along the query at date `j`. -/
noncomputable def hcoef (x f : ℕ → Vec d) (l : ℝ) (g : Vec d) (j : ℕ) : ℝ :=
  ⟪x j, hid x (fun j => f (2 * j + 1)) l j g⟫

/-- The part of the column `n j` in the span of the frame before the reply. -/
noncomputable def oldpart (n f : ℕ → Vec d) (j : ℕ) : Vec d :=
  n j - ⟪f (2 * j + 1), n j⟫ • f (2 * j + 1)

/-- The product of the old part of the column with the hidden vector. -/
noncomputable def cross (x n f : ℕ → Vec d) (l : ℝ) (g : Vec d) (j : ℕ) : ℝ :=
  ⟪resid x (j + 1) (oldpart n f j), hid x (fun j => f (2 * j + 1)) l j g⟫

namespace Track

variable {T : ℕ} {x n f : ℕ → Vec d} (h : Track T x n f) {l : ℝ}
include h

lemma hid_x {j : ℕ} (hj : j < T) (g : Vec d) :
    ⟪x j, hid x (fun j => f (2 * j + 1)) l T g⟫ = hcoef x f l g j := by
  have : ∀ k, j ≤ k → k ≤ T → ⟪x j, hid x (fun j => f (2 * j + 1)) l k g⟫ = hcoef x f l g j := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; rfl
    | succ k hjk ih =>
      intro hk
      rw [hid_succ, inner_add_right, inner_smul_right, h.xq hjk (by omega), mul_zero, add_zero,
        ih (by omega)]
  exact this T hj.le le_rfl

lemma hid_f_before {j : ℕ} (hj : j < T) (g : Vec d) {k : ℕ} (hk : k ≤ j) :
    ⟪f (2 * j + 1), hid x (fun j => f (2 * j + 1)) l k g⟫ = ⟪f (2 * j + 1), g⟫ := by
  rw [inner_hid, adj_of_orth fun i hi => h.qq (by omega) (by omega) hj]

lemma hid_f {j : ℕ} (hj : j < T) (g : Vec d) :
    ⟪f (2 * j + 1), hid x (fun j => f (2 * j + 1)) l T g⟫
      = ⟪f (2 * j + 1), g⟫ + l * hcoef x f l g j := by
  have : ∀ k, j + 1 ≤ k → k ≤ T → ⟪f (2 * j + 1), hid x (fun j => f (2 * j + 1)) l k g⟫
      = ⟪f (2 * j + 1), g⟫ + l * hcoef x f l g j := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base =>
      intro _
      rw [hid_succ, inner_add_right, inner_smul_right, h.of.self (by omega), mul_one,
        h.hid_f_before hj g le_rfl]; rfl
    | succ k hjk ih =>
      intro hk
      rw [hid_succ, inner_add_right, inner_smul_right, h.qq (by omega) hj (by omega), mul_zero,
        add_zero, ih (by omega)]
  exact this T hj le_rfl

lemma oldpart_mem {j : ℕ} (hj : j < T) : resid f (2 * j + 1) (oldpart n f j) = 0 := by
  have ho := h.of.mono (show 2 * j + 1 ≤ 2 * T by omega)
  have h1 := h.mn j hj
  rw [resid_succ, sub_eq_zero] at h1
  rw [oldpart, map_sub, map_smul, resid_of_orth (a := f (2 * j + 1)) fun i hi =>
    h.of.ne (by omega) (by omega) (by omega), h1, sub_self]

lemma old_mem {j : ℕ} (hj : j < T) :
    resid f (2 * j + 1) (resid x (j + 1) (oldpart n f j)) = 0 :=
  h.residx_mem (by omega) (by omega) (h.oldpart_mem hj)

lemma old_hid {j : ℕ} (hj : j < T) (g : Vec d) :
    ⟪resid x (j + 1) (oldpart n f j), hid x (fun j => f (2 * j + 1)) l T g⟫
      = cross x n f l g j := by
  have : ∀ k, j ≤ k → k ≤ T → ⟪resid x (j + 1) (oldpart n f j),
      hid x (fun j => f (2 * j + 1)) l k g⟫ = cross x n f l g j := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; rfl
    | succ k hjk ih =>
      intro hk
      have h0 : ⟪resid x (j + 1) (oldpart n f j), f (2 * k + 1)⟫ = 0 := by
        rw [real_inner_comm]; exact h.of.later (h.old_mem hj) (by omega) (by omega)
      rw [hid_succ, inner_add_right, inner_smul_right, h0, mul_zero, add_zero, ih (by omega)]
  exact this T hj.le le_rfl

lemma column_hid {j : ℕ} (hj : j < T) (g : Vec d) :
    ⟪resid x (j + 1) (n j), hid x (fun j => f (2 * j + 1)) l T g⟫
      = cross x n f l g j + ⟪f (2 * j + 1), n j⟫ * (⟪f (2 * j + 1), g⟫ + l * hcoef x f l g j) := by
  have h1 : resid x (j + 1) (n j)
      = resid x (j + 1) (oldpart n f j) + ⟪f (2 * j + 1), n j⟫ • f (2 * j + 1) := by
    have h2 : resid x (j + 1) (f (2 * j + 1)) = f (2 * j + 1) :=
      resid_of_orth fun i hi => h.xq (by omega) hj
    rw [oldpart, map_sub, map_smul, h2]; abel
  rw [h1, inner_add_left, inner_smul_left, h.old_hid hj, h.hid_f hj]; simp

lemma hid_norm (g : Vec d) : ‖hid x (fun j => f (2 * j + 1)) l T g‖ ^ 2 = ‖g‖ ^ 2
    + 2 * l * ∑ j ∈ Finset.range T, hcoef x f l g j * ⟪f (2 * j + 1), g⟫
    + l ^ 2 * ∑ j ∈ Finset.range T, hcoef x f l g j ^ 2 := by
  have : ∀ k ≤ T, ‖hid x (fun j => f (2 * j + 1)) l k g‖ ^ 2 = ‖g‖ ^ 2
    + 2 * l * ∑ j ∈ Finset.range k, hcoef x f l g j * ⟪f (2 * j + 1), g⟫
    + l ^ 2 * ∑ j ∈ Finset.range k, hcoef x f l g j ^ 2 := by
    intro k hk
    induction k with
    | zero => simp [hid_zero]
    | succ k ih =>
      have h1 := h.hid_f_before (l := l) (show k < T by omega) g le_rfl
      have h2 : ⟪hid x (fun j => f (2 * j + 1)) l k g, f (2 * k + 1)⟫ = ⟪f (2 * k + 1), g⟫ := by
        rw [real_inner_comm, h1]
      have h0 : ⟪x k, hid x (fun j => f (2 * j + 1)) l k g⟫ = hcoef x f l g k := rfl
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hid_succ, h0, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        h1, h2, h.of.self (show 2 * k + 1 < 2 * T by omega)]
      rw [real_inner_self_eq_norm_sq, ih (by omega)]
      ring
  exact this T le_rfl

end Track

end AdaptiveSpike
