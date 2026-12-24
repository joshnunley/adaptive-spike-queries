import SpikeBingham

/-! # The leading eigenvector of the spiked matrix on a good event -/

set_option linter.unusedSectionVars false

open Module Set
open scoped RealInnerProductSpace

namespace AdaptiveSpike

variable {d : ℕ}

/-- Data that locate the leading eigenvector: `g` is almost an eigenvector at `θ`, its overlap with the
spike is almost `R`, and the quadratic form is at most `c` orthogonally to the spike. -/
structure Outlier (S : Vec d →ₗ[ℝ] Vec d) (v g : Vec d) (θ R c γ τ : ℝ) : Prop where
  nv : ‖v‖ = 1
  side : ∀ u, ⟪u, v⟫ = 0 → ⟪u, S u⟫ ≤ c * ‖u‖ ^ 2
  pos : 0 < ‖g‖
  near : ‖S g - θ • g‖ ≤ τ * ‖g‖
  ovl : |⟪g, v⟫ ^ 2 - R * ‖g‖ ^ 2| ≤ τ * ‖g‖ ^ 2
  γ0 : 0 < γ
  room : c + 4 * γ ≤ θ
  τ0 : 0 ≤ τ
  τγ : τ ≤ γ

section Basis

variable (b : OrthonormalBasis (Fin d) ℝ (Vec d))

lemma basis_sq (w : Vec d) : ∑ i, ⟪b i, w⟫ ^ 2 = ‖w‖ ^ 2 := by
  have k1 := b.sum_inner_mul_inner w w
  rw [real_inner_self_eq_norm_sq] at k1
  rw [← k1]
  exact Finset.sum_congr rfl fun i _ => by rw [sq, real_inner_comm w (b i)]

variable {S : Vec d →ₗ[ℝ] Vec d} {θs : Fin d → ℝ} (hS : S.IsSymmetric) (he : ∀ i, S (b i) = θs i • b i)
include hS he

lemma basis_apply (w : Vec d) (i : Fin d) : ⟪b i, S w⟫ = θs i * ⟪b i, w⟫ := by
  rw [← hS (b i) w, he, inner_smul_left]; rfl

lemma basis_quad (w : Vec d) : ⟪w, S w⟫ = ∑ i, θs i * ⟪b i, w⟫ ^ 2 := by
  rw [← b.sum_inner_mul_inner w (S w)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [basis_apply b hS he, real_inner_comm (b i) w]; ring

end Basis

namespace Outlier

variable {S : Vec d →ₗ[ℝ] Vec d} {v g : Vec d} {θ R c γ τ : ℝ} (h : Outlier S v g θ R c γ τ)
  {b : OrthonormalBasis (Fin d) ℝ (Vec d)} {θs : Fin d → ℝ} {i₀ : Fin d}
include h

/-- All other eigenvalues are at most `c`. -/
lemma others (he : ∀ i, S (b i) = θs i • b i) (hmax : ∀ i, θs i ≤ θs i₀) {i : Fin d}
    (hi : i ≠ i₀) : θs i ≤ c := by
  have k0 : ⟪b i, b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
  have k1 : ⟪b i₀, b i₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i₀]; norm_num
  have k2 : ⟪b i, b i₀⟫ = 0 := b.orthonormal.2 hi
  have k3 : ⟪b i₀, b i⟫ = 0 := b.orthonormal.2 (Ne.symm hi)
  set x := ⟪b i, v⟫ with hx
  set z := ⟪b i₀, v⟫ with hz
  by_cases h0 : x ^ 2 + z ^ 2 = 0
  · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg z]
    have h1 := h.side (b i) hx0
    rw [he, inner_smul_right, k0, b.orthonormal.1 i] at h1
    linarith
  · have hp : 0 < x ^ 2 + z ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have h1 := h.side (x • b i₀ - z • b i) (by
      rw [inner_sub_left, inner_smul_left, inner_smul_left, ← hx, ← hz]; simp only [conj_trivial]; ring)
    have h2 : ⟪x • b i₀ - z • b i, S (x • b i₀ - z • b i)⟫ = x ^ 2 * θs i₀ + z ^ 2 * θs i := by
      simp only [map_sub, map_smul, he, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, k0, k1,
        k2, k3, conj_trivial]
      ring
    have h3 : ‖x • b i₀ - z • b i‖ ^ 2 = x ^ 2 + z ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, k0, k1, k2, k3, conj_trivial]
      ring
    rw [h2, h3] at h1
    have h4 : x ^ 2 * θs i ≤ x ^ 2 * θs i₀ := by gcongr; exact hmax i
    refine le_of_mul_le_mul_right ?_ hp
    linarith

/-- The leading eigenvalue is at least `θ - τ`. -/
lemma leading_value (hS : S.IsSymmetric) (he : ∀ i, S (b i) = θs i • b i) (hmax : ∀ i, θs i ≤ θs i₀) :
    θ - τ ≤ θs i₀ := by
  have hg := h.pos
  have h1 : ⟪g, S g⟫ ≤ θs i₀ * ‖g‖ ^ 2 := by
    rw [basis_quad b hS he, ← basis_sq b, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by gcongr; exact hmax i
  have h2 : ⟪g, S g⟫ = θ * ‖g‖ ^ 2 + ⟪g, S g - θ • g⟫ := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have h3 : -(τ * ‖g‖ ^ 2) ≤ ⟪g, S g - θ • g⟫ := by
    refine (abs_le.1 ((abs_real_inner_le_norm _ _).trans ?_)).1
    calc _ ≤ ‖g‖ * (τ * ‖g‖) := by gcongr; exact h.near
      _ = _ := by ring
  refine le_of_mul_le_mul_right ?_ (show 0 < ‖g‖ ^ 2 by positivity)
  linarith

lemma has_gap (hS : S.IsSymmetric) (he : ∀ i, S (b i) = θs i • b i) (hmax : ∀ i, θs i ≤ θs i₀) :
    Gap S b θs i₀ (3 * γ) := by
  refine ⟨hS, he, by linarith [h.γ0], fun i hi => ?_⟩
  linarith [h.others he hmax hi, h.leading_value hS he hmax, h.room, h.τγ]

/-- **The leading eigenvector has squared overlap close to `R` with the spike.** -/
lemma leading_overlap (hS : S.IsSymmetric) (he : ∀ i, S (b i) = θs i • b i) (hmax : ∀ i, θs i ≤ θs i₀) :
    |⟪b i₀, v⟫ ^ 2 - R| ≤ τ + 3 * (τ / (4 * γ)) := by
  have hg := h.pos
  have hγ := h.γ0
  have hτ := h.τ0
  set a := ⟪b i₀, g⟫ with ha
  set x := ⟪b i₀, v⟫ with hx
  set r := g - a • b i₀ with hr
  set κ := τ / (4 * γ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith [h.τγ]
  have k1 : ⟪b i₀, b i₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i₀]; norm_num
  have h1 : (4 * γ) ^ 2 * ‖r‖ ^ 2 ≤ (τ * ‖g‖) ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) h.near 2)
    rw [← basis_sq b, ← basis_sq b, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inner_sub_right (b i) (S g), basis_apply b hS he, inner_smul_right, hr, inner_sub_right, inner_smul_right]
    by_cases hi : i = i₀
    · subst hi
      rw [k1, ← ha]
      have : (a - a * 1) ^ 2 = 0 := by ring
      rw [this, mul_zero]; positivity
    · rw [b.orthonormal.2 hi]
      have h2 := h.others he hmax hi
      have h3 : (4 * γ) ^ 2 ≤ (θs i - θ) ^ 2 := by
        rw [← neg_sq (θs i - θ)]
        exact pow_le_pow_left₀ (by positivity) (by linarith [h.room]) 2
      calc _ = (4 * γ) ^ 2 * ⟪b i, g⟫ ^ 2 := by ring
        _ ≤ (θs i - θ) ^ 2 * ⟪b i, g⟫ ^ 2 := by gcongr
        _ = _ := by ring
  have h4 : ‖r‖ ≤ κ * ‖g‖ := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [hκ, div_mul_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h5 : ⟪g, v⟫ = a * x + ⟪r, v⟫ := by
    rw [hr, inner_sub_left, inner_smul_left]; simp only [conj_trivial]; ring
  have h6 : |⟪r, v⟫| ≤ κ * ‖g‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [h.nv, mul_one]; exact h4
  have hx1 : |x| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i₀, h.nv, one_mul]
  have ha1 : |a| ≤ ‖g‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i₀, one_mul]
  have h7 : ‖g‖ ^ 2 = a ^ 2 + ‖r‖ ^ 2 := by
    have h8 : g = a • b i₀ + r := by rw [hr]; abel
    have h9 : ⟪a • b i₀, r⟫ = 0 := by
      rw [hr, inner_smul_left, inner_sub_right, inner_smul_right, k1, ← ha]; ring
    conv_lhs => rw [h8]
    rw [norm_add_sq_real, h9, norm_smul, b.orthonormal.1 i₀, mul_one, Real.norm_eq_abs, sq_abs]; ring
  have h10 : |⟪g, v⟫ ^ 2 - a ^ 2 * x ^ 2| ≤ 2 * κ * ‖g‖ ^ 2 := by
    have h11 : ⟪g, v⟫ ^ 2 - a ^ 2 * x ^ 2 = ⟪r, v⟫ * (⟪g, v⟫ + a * x) := by rw [h5]; ring
    have h12 : |⟪g, v⟫ + a * x| ≤ 2 * ‖g‖ := by
      have h13 : |⟪g, v⟫| ≤ ‖g‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [h.nv, mul_one]
      have h14 : |a * x| ≤ ‖g‖ * 1 := by rw [abs_mul]; gcongr
      linarith [abs_add_le ⟪g, v⟫ (a * x)]
    rw [h11, abs_mul]
    calc _ ≤ κ * ‖g‖ * (2 * ‖g‖) := by gcongr
      _ = _ := by ring
  have h15 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx1
  have h16 : ‖r‖ ^ 2 ≤ κ * ‖g‖ ^ 2 := by
    calc ‖r‖ ^ 2 ≤ (κ * ‖g‖) ^ 2 := by gcongr
      _ = κ * κ * ‖g‖ ^ 2 := by ring
      _ ≤ κ * 1 * ‖g‖ ^ 2 := by gcongr
      _ = _ := by ring
  have h17 : 0 ≤ ‖r‖ ^ 2 * x ^ 2 := by positivity
  have h18 : ‖r‖ ^ 2 * x ^ 2 ≤ κ * ‖g‖ ^ 2 := (mul_le_of_le_one_right (by positivity) h15).trans h16
  have h19 : (x ^ 2 - R) * ‖g‖ ^ 2 = ‖r‖ ^ 2 * x ^ 2 - (⟪g, v⟫ ^ 2 - a ^ 2 * x ^ 2)
      + (⟪g, v⟫ ^ 2 - R * ‖g‖ ^ 2) := by linear_combination x ^ 2 * h7
  have h20 := abs_le.1 h.ovl
  have h21 := abs_le.1 h10
  have hg2 : 0 < ‖g‖ ^ 2 := by positivity
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_right ?_ hg2
    rw [h19]; nlinarith
  · refine le_of_mul_le_mul_right ?_ hg2
    rw [h19]; nlinarith

end Outlier

/-- A unit vector that maximizes the quadratic form: a leading eigenvector when `Y` is symmetric. -/
def Leading (Y : Flat d) (e : Vec d) : Prop :=
  ‖e‖ = 1 ∧ ∀ u, ⟪u, actL Y u⟫ ≤ ⟪e, actL Y e⟫ * ‖u‖ ^ 2

/-- The squared overlap of `q` with the leading eigenline. -/
noncomputable def leadOv (Y : Flat d) (q : Vec d) : ℝ := sSup {r | ∃ e, Leading Y e ∧ r = ⟪q, e⟫ ^ 2}

lemma Gap.leading {Y : Flat d} {b : OrthonormalBasis (Fin d) ℝ (Vec d)} {θs : Fin d → ℝ} {i₀ : Fin d} {g : ℝ}
    (h : Gap (actL Y) b θs i₀ g) : Leading Y (b i₀) := by
  refine ⟨b.orthonormal.1 i₀, fun u => ?_⟩
  rw [h.eig, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, basis_quad b h.sym h.eig,
    ← basis_sq b, one_pow, mul_one, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  gcongr
  by_cases hi : i = i₀
  · rw [hi]
  · linarith [h.gap i hi, h.pos]

/-- With a gap the leading eigenline is unique. -/
lemma Gap.unique {Y : Flat d} {b : OrthonormalBasis (Fin d) ℝ (Vec d)} {θs : Fin d → ℝ} {i₀ : Fin d} {g : ℝ}
    (h : Gap (actL Y) b θs i₀ g) {e : Vec d} (he : Leading Y e) (q : Vec d) : ⟪q, e⟫ ^ 2 = ⟪q, b i₀⟫ ^ 2 := by
  have hg := h.pos
  have h1 := he.2 (b i₀)
  rw [h.eig, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, basis_quad b h.sym h.eig] at h1
  have h2 := basis_sq b e
  rw [he.1] at h2
  have h3 : ∑ i, (θs i₀ - θs i) * ⟪b i, e⟫ ^ 2 ≤ 0 := by
    have h4 : ∑ i, (θs i₀ - θs i) * ⟪b i, e⟫ ^ 2 = θs i₀ * ∑ i, ⟪b i, e⟫ ^ 2 - ∑ i, θs i * ⟪b i, e⟫ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h4, h2]; linarith
  have h5 : ∀ i, 0 ≤ (θs i₀ - θs i) * ⟪b i, e⟫ ^ 2 := fun i => by
    by_cases hi : i = i₀
    · rw [hi]; simp
    · exact mul_nonneg (by linarith [h.gap i hi]) (sq_nonneg _)
  have h6 : ∀ i, i ≠ i₀ → ⟪b i, e⟫ = 0 := fun i hi => by
    have h7 := (Finset.single_le_sum (fun i _ => h5 i) (Finset.mem_univ i)).trans h3
    have h8 := h.gap i hi
    have h9 : 0 < θs i₀ - θs i := by linarith
    have h10 : ⟪b i, e⟫ ^ 2 ≤ 0 := by
      by_contra hc
      have := mul_pos h9 (not_le.1 hc)
      linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h10 (sq_nonneg _))
  have h11 : ⟪q, e⟫ = ⟪q, b i₀⟫ * ⟪b i₀, e⟫ := by
    rw [← b.sum_inner_mul_inner q e]
    exact Finset.sum_eq_single i₀ (fun i _ hi => by rw [h6 i hi, mul_zero]) fun hi => absurd (Finset.mem_univ _) hi
  have h12 : ⟪b i₀, e⟫ ^ 2 = 1 := by
    refine Eq.trans ?_ (h2.trans (one_pow 2))
    exact (Finset.sum_eq_single (f := fun i => ⟪b i, e⟫ ^ 2) i₀ (fun i _ hi => by rw [h6 i hi]; ring)
      fun hi => absurd (Finset.mem_univ _) hi).symm
  rw [h11, mul_pow, h12, mul_one]

lemma Gap.leadOv {Y : Flat d} {b : OrthonormalBasis (Fin d) ℝ (Vec d)} {θs : Fin d → ℝ} {i₀ : Fin d} {g : ℝ}
    (h : Gap (actL Y) b θs i₀ g) (q : Vec d) : leadOv Y q = ⟪q, b i₀⟫ ^ 2 := by
  have h1 : {r | ∃ e, Leading Y e ∧ r = ⟪q, e⟫ ^ 2} = {⟪q, b i₀⟫ ^ 2} := by
    ext r
    constructor
    · rintro ⟨e, he, rfl⟩; exact h.unique he q
    · rintro rfl; exact ⟨b i₀, h.leading, rfl⟩
  rw [AdaptiveSpike.leadOv, h1, csSup_singleton]

end AdaptiveSpike
