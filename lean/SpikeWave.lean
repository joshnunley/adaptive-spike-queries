import SpikeTail

/-! # Chebyshev iteration of a symmetric operator -/

set_option linter.unusedSectionVars false

open Module
open scoped RealInnerProductSpace

namespace AdaptiveSpike

section Scalar

/-- Twice the Chebyshev polynomials of the first kind at `θ / 2`. -/
noncomputable def firstKind (θ : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => θ
  | k + 2 => θ * firstKind θ (k + 1) - firstKind θ k

/-- The Chebyshev polynomials of the second kind at `θ / 2`. -/
noncomputable def secondKind (θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => θ
  | k + 2 => θ * secondKind θ (k + 1) - secondKind θ k

lemma secondKind_first (θ : ℝ) (k : ℕ) :
    secondKind θ (k + 2) = secondKind θ k + firstKind θ (k + 2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp only [secondKind, firstKind]; ring
    | 1 => simp only [secondKind, firstKind]; ring
    | k + 2 =>
      have h1 := ih k (by omega)
      have h2 := ih (k + 1) (by omega)
      have e1 : secondKind θ (k + 2 + 2) = θ * secondKind θ (k + 1 + 2) - secondKind θ (k + 2) := rfl
      have e2 : secondKind θ (k + 2) = θ * secondKind θ (k + 1) - secondKind θ k := rfl
      have e3 : firstKind θ (k + 2 + 2) = θ * firstKind θ (k + 1 + 2) - firstKind θ (k + 2) := rfl
      rw [e1, e3]
      linear_combination θ * h2 - h1 - e2

lemma firstKind_square (θ : ℝ) (k : ℕ) :
    firstKind θ (k + 1) ^ 2 - θ * firstKind θ (k + 1) * firstKind θ k + firstKind θ k ^ 2 = 4 - θ ^ 2 := by
  induction k with
  | zero => simp only [firstKind]; ring
  | succ k ih => rw [← ih]; simp only [firstKind]; ring

lemma firstKind_neg (θ : ℝ) (k : ℕ) : firstKind (-θ) k = (-1) ^ k * firstKind θ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [firstKind]
    | 1 => simp [firstKind]
    | k + 2 => rw [firstKind, ih k (by omega), ih (k + 1) (by omega), firstKind]; ring

lemma firstKind_root {r : ℝ} (hr : 0 < r) (k : ℕ) : firstKind (r + 1 / r) k = r ^ k + (1 / r) ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [firstKind]; norm_num
    | 1 => simp [firstKind]
    | k + 2 => 
      have hu : r * (1 / r) = 1 := by field_simp
      rw [firstKind, ih k (by omega), ih (k + 1) (by omega)]
      linear_combination ((1 / r) ^ k + r ^ k) * hu

lemma firstKind_le_pos {ρ θ : ℝ} (hρ : 1 ≤ ρ) (h0 : 0 ≤ θ) (hθ : θ ≤ ρ + 1 / ρ) (k : ℕ) :
    |firstKind θ k| ≤ 2 * ρ ^ k := by
  have h1 : 1 ≤ ρ ^ k := one_le_pow₀ hρ
  by_cases h2 : θ < 2
  · have h3 : firstKind θ k ^ 2 ≤ 2 ^ 2 := by
      have h4 := firstKind_square θ k
      have h5 : 0 < 1 - θ ^ 2 / 4 := by nlinarith
      have h6 : firstKind θ k ^ 2 * (1 - θ ^ 2 / 4) ≤ 2 ^ 2 * (1 - θ ^ 2 / 4) := by
        nlinarith [sq_nonneg (firstKind θ (k + 1) - θ * firstKind θ k / 2)]
      exact le_of_mul_le_mul_right h6 h5
    have h7 := abs_le_of_sq_le_sq h3 (by norm_num)
    linarith
  · have h2 := not_lt.1 h2
    set r := (θ + √(θ ^ 2 - 4)) / 2 with hr
    have h3 : √(θ ^ 2 - 4) ^ 2 = θ ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have h4 := Real.sqrt_nonneg (θ ^ 2 - 4)
    have hr1 : 1 ≤ r := by rw [hr]; linarith
    have hr0 : 0 < r := by linarith
    have h5 : r + 1 / r = θ := by
      have : r * r + 1 = θ * r := by rw [hr]; nlinarith
      field_simp; linarith
    have h6 : r ≤ ρ := by
      by_contra h
      have h := not_le.1 h
      have h7 : (r - ρ) * (1 - 1 / (r * ρ)) = r + 1 / r - (ρ + 1 / ρ) := by field_simp; ring
      have h8 : 1 / (r * ρ) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      have h9 : 0 < (r - ρ) * (1 - 1 / (r * ρ)) := mul_pos (by linarith) (by linarith)
      rw [h7, h5] at h9; linarith
    rw [← h5, firstKind_root hr0, abs_of_nonneg (by positivity)]
    have h7 : (1 / r) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one hr0]; exact hr1)
    have h8 : r ^ k ≤ ρ ^ k := by gcongr
    linarith

lemma firstKind_le {ρ θ : ℝ} (hρ : 1 ≤ ρ) (hθ : |θ| ≤ ρ + 1 / ρ) (k : ℕ) : |firstKind θ k| ≤ 2 * ρ ^ k := by
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h] at hθ; exact firstKind_le_pos hρ h hθ k
  · rw [abs_of_nonpos h] at hθ
    have h1 := firstKind_le_pos hρ (by linarith) hθ k
    rw [firstKind_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
    exact h1

lemma secondKind_le {ρ θ : ℝ} (hρ : 1 ≤ ρ) (hθ : |θ| ≤ ρ + 1 / ρ) (k : ℕ) :
    |secondKind θ k| ≤ (k + 1) * ρ ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [secondKind]
    | 1 =>
      have h1 : 1 / ρ ≤ 1 := by rw [div_le_one (by linarith)]; exact hρ
      simp only [secondKind, pow_one, Nat.cast_one]
      linarith
    | k + 2 =>
      rw [secondKind_first]
      have h1 := ih k (by omega)
      have h2 := firstKind_le hρ hθ (k + 2)
      have h3 : ρ ^ k ≤ ρ ^ (k + 2) := pow_le_pow_right₀ hρ (by omega)
      calc _ ≤ |secondKind θ k| + |firstKind θ (k + 2)| := abs_add_le _ _
        _ ≤ (k + 1) * ρ ^ k + 2 * ρ ^ (k + 2) := add_le_add h1 h2
        _ ≤ (k + 1) * ρ ^ (k + 2) + 2 * ρ ^ (k + 2) := by gcongr
        _ = _ := by push_cast; ring

end Scalar

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Chebyshev polynomials of the second kind at `S / 2`. -/
noncomputable def wave (S : E →ₗ[ℝ] E) : ℕ → E →ₗ[ℝ] E
  | 0 => LinearMap.id
  | 1 => S
  | k + 2 => S.comp (wave S (k + 1)) - wave S k

variable (S : E →ₗ[ℝ] E)

@[simp] lemma wave_zero (y : E) : wave S 0 y = y := rfl

@[simp] lemma wave_one (y : E) : wave S 1 y = S y := rfl

lemma wave_step (k : ℕ) (y : E) : wave S (k + 2) y = S (wave S (k + 1) y) - wave S k y := rfl

lemma wave_comm (k : ℕ) (y : E) : S (wave S k y) = wave S k (S y) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => rw [wave_step, wave_step, map_sub, ih k (by omega), ih (k + 1) (by omega)]

variable {S}

lemma wave_symm (hS : S.IsSymmetric) (k : ℕ) (x y : E) : ⟪wave S k x, y⟫ = ⟪x, wave S k y⟫ := by
  induction k using Nat.strong_induction_on generalizing y with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 => exact hS x y
    | k + 2 =>
      rw [wave_step, wave_step, inner_sub_left, inner_sub_right, ih k (by omega), hS,
        ih (k + 1) (by omega), wave_comm]

lemma wave_eigen {θ : ℝ} {b : E} (hb : S b = θ • b) (k : ℕ) : wave S k b = secondKind θ k • b := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [secondKind]
    | 1 => simp [secondKind, hb]
    | k + 2 =>
      rw [wave_step, ih k (by omega), ih (k + 1) (by omega), map_smul, hb, secondKind, smul_smul, sub_smul,
        mul_comm]

/-- **The Chebyshev iteration grows slowly** when the norm of the operator is close to `2`. -/
theorem wave_le [FiniteDimensional ℝ E] (hS : S.IsSymmetric) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hn : ∀ y, ‖S y‖ ≤ (ρ + 1 / ρ) * ‖y‖) (k : ℕ) (y : E) : ‖wave S k y‖ ≤ (k + 1) * ρ ^ k * ‖y‖ := by
  set b := hS.eigenvectorBasis rfl with hb
  set θ := hS.eigenvalues rfl with hθ
  have h1 : ∀ i, S (b i) = θ i • b i := fun i => hS.apply_eigenvectorBasis rfl i
  have h2 : ∀ i, |θ i| ≤ ρ + 1 / ρ := fun i => by
    have h3 := hn (b i)
    rw [h1, norm_smul, b.orthonormal.1 i, mul_one, mul_one, Real.norm_eq_abs] at h3
    exact h3
  have h3 : ∀ i, ⟪b i, wave S k y⟫ = secondKind (θ i) k * ⟪b i, y⟫ := fun i => by
    rw [← wave_symm hS, wave_eigen (h1 i), inner_smul_left]; simp
  have hC : 0 ≤ (k + 1) * ρ ^ k := by positivity
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [← b.sum_sq_norm_inner_right (wave S k y), mul_pow, ← b.sum_sq_norm_inner_right y, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h3, norm_mul, mul_pow, Real.norm_eq_abs]
  gcongr
  exact secondKind_le hρ (h2 i) k

/-- The defect of a sequence in the recursion. -/
noncomputable def defect (S : E →ₗ[ℝ] E) (x : ℕ → E) : ℕ → E
  | 0 => S (x 0) - x 1
  | k + 1 => S (x (k + 1)) - x k - x (k + 2)

lemma wave_defect (x : ℕ → E) (k : ℕ) :
    wave S k (x 0) - x k = ∑ i ∈ Finset.range k, wave S (k - 1 - i) (defect S x i) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 => simp [defect]
    | k + 2 =>
      have h1 := ih k (by omega)
      have h2 := ih (k + 1) (by omega)
      have h3 : wave S (k + 2) (x 0) - x (k + 2) = S (wave S (k + 1) (x 0) - x (k + 1))
          - (wave S k (x 0) - x k) + defect S x (k + 1) := by
        rw [wave_step, map_sub, defect]; abel
      rw [h3, h1, h2, map_sum, Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ k,
        Finset.sum_range_succ _ k]
      have h4 : ∀ i ∈ Finset.range k, wave S (k + 2 - 1 - i) (defect S x i)
          = S (wave S (k + 1 - 1 - i) (defect S x i)) - wave S (k - 1 - i) (defect S x i) := by
        intro i hi
        have hi := Finset.mem_range.1 hi
        obtain ⟨m, hm⟩ : ∃ m, k = i + 1 + m := ⟨k - i - 1, by omega⟩
        rw [show k + 2 - 1 - i = m + 2 by omega, show k + 1 - 1 - i = m + 1 by omega,
          show k - 1 - i = m by omega, wave_step]
      rw [Finset.sum_congr rfl h4, Finset.sum_sub_distrib]
      rw [show k + 1 - 1 - k = 0 by omega, show k + 2 - 1 - k = 1 by omega,
        show k + 2 - 1 - (k + 1) = 0 by omega]
      simp only [wave_zero, wave_one]
      abel

/-- The error of an approximate solution of the recursion. -/
lemma wave_error [FiniteDimensional ℝ E] (hS : S.IsSymmetric) {ρ ε : ℝ} (hρ : 1 ≤ ρ)
    (hn : ∀ y, ‖S y‖ ≤ (ρ + 1 / ρ) * ‖y‖) {x : ℕ → E} {k : ℕ} (h : ∀ i < k, ‖defect S x i‖ ≤ ε) :
    ‖wave S k (x 0) - x k‖ ≤ k * (k * ρ ^ k * ε) := by
  rw [wave_defect]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ i ∈ Finset.range k, ‖wave S (k - 1 - i) (defect S x i)‖ ≤ k * ρ ^ k * ε := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    refine (wave_le hS hρ hn _ _).trans ?_
    have h2 : ((k - 1 - i : ℕ) : ℝ) + 1 ≤ k := by
      have : k - 1 - i + 1 ≤ k := by omega
      exact_mod_cast this
    have h3 : ρ ^ (k - 1 - i) ≤ ρ ^ k := pow_le_pow_right₀ hρ (by omega)
    gcongr
    exact h i hi
  refine (Finset.sum_le_sum h1).trans ?_
  simp

end Operator

end AdaptiveSpike
