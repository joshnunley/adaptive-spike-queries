import SpikeEntries

/-! # The linear estimate that attains the bound: deterministic part

With `w k = U_k(W/2) u` and `z k = U_k(W/2) v`, the Chebyshev iterates `f k` of the spiked matrix are
`w k` plus a combination of the `z i`, and the sum of `l ^ k • f k` is almost a combination of two
orthogonal vectors. -/

set_option linter.unusedSectionVars false

open Module
open scoped RealInnerProductSpace

namespace AdaptiveSpike

variable {d : ℕ}

/-- The data of the linear estimate on a good event. -/
structure Filt (l y D : ℝ) (T : ℕ) (S : Vec d →ₗ[ℝ] Vec d) (v u : Vec d) (xv xu f : ℕ → Vec d) : Prop where
  l1 : 1 < l
  ly : l ≤ y
  gap : 1 / (l - 1) ≤ y
  y10 : 10 ≤ y
  yD : y ^ 60 ≤ D
  Ty : (T : ℝ) + 1 ≤ y
  lT : l ^ T ≤ y * D
  sym : S.IsSymmetric
  nv : ‖v‖ = 1
  ov : Ortho xv (T + 1)
  ou : Ortho xu (T + 1)
  x0 : xv 0 = v
  hz : ∀ k ≤ T, ‖wave S k v - xv k‖ ≤ y ^ 6 / D
  hw : ∀ k ≤ T, ‖wave S k u - xu k‖ ≤ y ^ 6 / D
  hc : ∀ j ≤ T, ∀ k ≤ T, |⟪wave S j u, wave S k v⟫| ≤ y ^ 6 / D
  f0 : f 0 = u
  f1 : f 1 = S u + (l * ⟪v, u⟫) • v
  f2 : ∀ k, f (k + 2) = S (f (k + 1)) + (l * ⟪v, f (k + 1)⟫) • v - f k

namespace Filt

variable {l y D : ℝ} {T : ℕ} {S : Vec d →ₗ[ℝ] Vec d} {v u : Vec d} {xv xu f : ℕ → Vec d}
  (h : Filt l y D T S v u xv xu f)
include h

lemma pos : 0 < y ∧ 1 ≤ y ∧ 0 < l ∧ 0 < l - 1 ∧ 0 < D ∧ 0 < y ^ 6 / D := by
  have h1 := h.y10
  have h2 := h.l1
  have h3 : 0 < y ^ 60 := by have : 0 < y := by linarith
                             positivity
  have h4 := h.yD
  have h5 : 0 < D := by linarith
  have h6 : 0 < y := by linarith
  exact ⟨h6, by linarith, by linarith, by linarith, h5, by positivity⟩

/-- Powers of `y` over `D` are small. -/
lemma small {n : ℕ} (hn : n ≤ 60) : y ^ n / D ≤ 1 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  rw [div_le_one b5]
  exact (pow_le_pow_right₀ b2 hn).trans h.yD

lemma expand (k : ℕ) : f k = wave S k u
    + ∑ i ∈ Finset.range k, (l * ⟪v, f i⟫) • wave S (k - 1 - i) v := by
  have h1 : ∀ i, defect S f i = -((l * ⟪v, f i⟫) • v) := fun i => by
    cases i with
    | zero => rw [defect, h.f1, h.f0]; abel
    | succ i => rw [defect, h.f2]; abel
  have h2 := wave_defect (S := S) f k
  simp only [h1, map_neg, map_smul, Finset.sum_neg_distrib, h.f0] at h2
  rw [sub_eq_iff_eq_add] at h2
  rw [h2]; abel

lemma cross_v {k : ℕ} (hk : k ≤ T) (h0 : k ≠ 0) : |⟪v, wave S k v⟫| ≤ y ^ 6 / D := by
  have h1 : ⟪v, wave S k v⟫ = ⟪v, wave S k v - xv k⟫ := by
    rw [inner_sub_right, ← h.x0, h.ov.ne (by omega) (by omega) (Ne.symm h0), sub_zero]
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [h.nv, one_mul]; exact h.hz k hk

/-- The overlap of the first iterates with the spike, discounted. -/
noncomputable def _root_.AdaptiveSpike.disc (l : ℝ) (S : Vec d →ₗ[ℝ] Vec d) (v u : Vec d) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (1 / l) ^ i * ⟪wave S i u, v⟫

lemma geom_le (k : ℕ) : ∑ i ∈ Finset.range k, l ^ i ≤ y * l ^ k := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  rw [geom_sum_eq (by linarith)]
  calc (l ^ k - 1) / (l - 1) ≤ l ^ k / (l - 1) := by gcongr; linarith
    _ = 1 / (l - 1) * l ^ k := by ring
    _ ≤ _ := by gcongr; exact h.gap

lemma overlap_step {k : ℕ} (hk : k + 1 ≤ T) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i < k, |⟪v, f i⟫| ≤ C * l ^ i) :
    |⟪v, f (k + 1)⟫ - (⟪wave S (k + 1) u, v⟫ + l * ⟪v, f k⟫)| ≤ y ^ 6 / D * C * y * l ^ (k + 1) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  have e1 : ⟪v, f (k + 1)⟫ - (⟪wave S (k + 1) u, v⟫ + l * ⟪v, f k⟫)
      = ∑ i ∈ Finset.range k, l * ⟪v, f i⟫ * ⟪v, wave S (k - i) v⟫ := by
    conv_lhs => rw [h.expand (k + 1)]
    rw [inner_add_right, inner_sum, Finset.sum_range_succ, show k + 1 - 1 - k = 0 by omega, wave_zero,
      inner_smul_right, real_inner_self_eq_norm_sq, h.nv, real_inner_comm v (wave S (k + 1) u)]
    have e2 : ∀ i ∈ Finset.range k, ⟪v, (l * ⟪v, f i⟫) • wave S (k + 1 - 1 - i) v⟫
        = l * ⟪v, f i⟫ * ⟪v, wave S (k - i) v⟫ := fun i _ => by
      rw [inner_smul_right, show k + 1 - 1 - i = k - i by omega]
    rw [Finset.sum_congr rfl e2]; ring
  rw [e1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have e3 : ∀ i ∈ Finset.range k, |l * ⟪v, f i⟫ * ⟪v, wave S (k - i) v⟫| ≤ l * (C * (y ^ 6 / D)) * l ^ i := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [abs_mul, abs_mul, abs_of_pos b3]
    calc l * |⟪v, f i⟫| * |⟪v, wave S (k - i) v⟫| ≤ l * (C * l ^ i) * (y ^ 6 / D) := by
          gcongr
          · exact hm i hi
          · exact h.cross_v (by omega) (by omega)
      _ = _ := by ring
  refine (Finset.sum_le_sum e3).trans ?_
  rw [← Finset.mul_sum]
  calc l * (C * (y ^ 6 / D)) * ∑ i ∈ Finset.range k, l ^ i ≤ l * (C * (y ^ 6 / D)) * (y * l ^ k) := by
        gcongr; exact h.geom_le k
    _ = _ := by ring

lemma disc_le {k : ℕ} (hk : k ≤ T) : |disc l S v u k| ≤ y ^ 6 / D * y := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  unfold disc
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have e1 : ∀ i ∈ Finset.range (k + 1), |(1 / l) ^ i * ⟪wave S i u, v⟫| ≤ y ^ 6 / D := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [abs_mul, abs_of_pos (by positivity)]
    have h1 : (1 / l) ^ i ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one b3]; exact h.l1.le)
    have h2 := h.hc i (by omega) 0 (Nat.zero_le _)
    rw [wave_zero] at h2
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h2
  refine (Finset.sum_le_sum e1).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  gcongr
  push_cast
  have : (k : ℝ) ≤ T := by exact_mod_cast hk
  linarith [h.Ty]

/-- The overlaps grow like the discounted sum. -/
lemma overlap_growth (k : ℕ) (hk : k ≤ T) :
    |⟪v, f k⟫ - l ^ k * disc l S v u k| ≤ k * (y ^ 6 / D * (y ^ 6 / D * y ^ 2) * y) * l ^ k ∧
      |⟪v, f k⟫| ≤ y ^ 6 / D * y ^ 2 * l ^ k := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  set ν := y ^ 6 / D with hν
  have hsm : ν * y ^ 4 ≤ 1 := by
    have := h.small (n := 10) (by norm_num)
    calc ν * y ^ 4 = y ^ 10 / D := by rw [hν]; ring
      _ ≤ 1 := this
  have second : ∀ k ≤ T, |⟪v, f k⟫ - l ^ k * disc l S v u k| ≤ k * (ν * (ν * y ^ 2) * y) * l ^ k →
      |⟪v, f k⟫| ≤ ν * y ^ 2 * l ^ k := by
    intro k hk h1
    have h2 := h.disc_le hk
    have h3 : (k : ℝ) ≤ y := by have : (k : ℝ) ≤ T := by exact_mod_cast hk
                                linarith [h.Ty]
    have h4 : |⟪v, f k⟫| ≤ |⟪v, f k⟫ - l ^ k * disc l S v u k| + l ^ k * |disc l S v u k| := by
      rw [← abs_of_pos (pow_pos b3 k), ← abs_mul, abs_of_pos (pow_pos b3 k)]
      calc |⟪v, f k⟫| = |(⟪v, f k⟫ - l ^ k * disc l S v u k) + l ^ k * disc l S v u k| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h5 : k * (ν * (ν * y ^ 2) * y) ≤ ν := by
      calc k * (ν * (ν * y ^ 2) * y) ≤ y * (ν * (ν * y ^ 2) * y) := by gcongr
        _ = ν * (ν * y ^ 4) := by ring
        _ ≤ ν * 1 := by gcongr
        _ = ν := mul_one _
    calc |⟪v, f k⟫| ≤ k * (ν * (ν * y ^ 2) * y) * l ^ k + l ^ k * (ν * y) :=
          h4.trans (add_le_add h1 (by gcongr))
      _ ≤ ν * l ^ k + l ^ k * (ν * y) := by gcongr
      _ = ν * (1 + y) * l ^ k := by ring
      _ ≤ ν * y ^ 2 * l ^ k := by gcongr; nlinarith [h.y10]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    refine (fun h1 => ⟨h1, second k hk h1⟩) ?_
    cases k with
    | zero => simp [disc, h.f0, real_inner_comm]
    | succ k =>
      have h1 := h.overlap_step hk (C := ν * y ^ 2) (by positivity) fun i hi => (ih i (by omega) (by omega)).2
      have h2 := (ih k (by omega) (by omega)).1
      have h3 : l ^ (k + 1) * disc l S v u (k + 1)
          = ⟪wave S (k + 1) u, v⟫ + l * (l ^ k * disc l S v u k) := by
        have e : disc l S v u (k + 1) = disc l S v u k + (1 / l) ^ (k + 1) * ⟪wave S (k + 1) u, v⟫ :=
          Finset.sum_range_succ _ _
        rw [e, mul_add, ← mul_assoc (l ^ (k + 1)), ← mul_pow, mul_one_div_cancel b3.ne', one_pow]
        ring
      have h4 : ⟪v, f (k + 1)⟫ - l ^ (k + 1) * disc l S v u (k + 1)
          = (⟪v, f (k + 1)⟫ - (⟪wave S (k + 1) u, v⟫ + l * ⟪v, f k⟫))
            + l * (⟪v, f k⟫ - l ^ k * disc l S v u k) := by rw [h3]; ring
      rw [h4]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos b3]
      calc _ ≤ ν * (ν * y ^ 2) * y * l ^ (k + 1) + l * (k * (ν * (ν * y ^ 2) * y) * l ^ k) := by gcongr
        _ = _ := by push_cast; ring

lemma pow_le {i : ℕ} (hi : i ≤ T) : l ^ i ≤ l ^ T := pow_le_pow_right₀ h.l1.le hi

lemma disc_diff {i : ℕ} (hi : i ≤ T) : l ^ i * |disc l S v u i - disc l S v u T| ≤ y ^ 6 / D * y := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  have e : disc l S v u T - disc l S v u i
      = ∑ m ∈ Finset.Ico (i + 1) (T + 1), (1 / l) ^ m * ⟪wave S m u, v⟫ :=
    (Finset.sum_Ico_eq_sub _ (by omega)).symm
  rw [abs_sub_comm, e]
  have e1 : ∀ m ∈ Finset.Ico (i + 1) (T + 1), |(1 / l) ^ m * ⟪wave S m u, v⟫| ≤ (1 / l) ^ i * (y ^ 6 / D) := by
    intro m hm
    have hm := Finset.mem_Ico.1 hm
    have h2 := h.hc m (by omega) 0 (Nat.zero_le _)
    rw [wave_zero] at h2
    rw [abs_mul, abs_of_pos (by positivity)]
    have h1 : (1 / l) ^ m ≤ (1 / l) ^ i :=
      pow_le_pow_of_le_one (by positivity) (by rw [div_le_one b3]; exact h.l1.le) (by omega)
    gcongr
  calc _ ≤ l ^ i * (((T + 1 - (i + 1) : ℕ) : ℝ) * ((1 / l) ^ i * (y ^ 6 / D))) := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum e1).trans_eq ?_)
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ = ((T + 1 - (i + 1) : ℕ) : ℝ) * (y ^ 6 / D) * (l * (1 / l)) ^ i := by rw [mul_pow]; ring
    _ ≤ y * (y ^ 6 / D) := by
        rw [mul_one_div_cancel b3.ne', one_pow, mul_one]
        gcongr
        have h3 : ((T + 1 - (i + 1) : ℕ) : ℝ) ≤ T := by exact_mod_cast (by omega : T + 1 - (i + 1) ≤ T)
        linarith [h.Ty]
    _ = _ := mul_comm _ _

/-- The overlaps are almost a geometric sequence. -/
lemma overlap_geom {i : ℕ} (hi : i ≤ T) :
    |⟪v, f i⟫ - l ^ i * disc l S v u T| ≤ y ^ 6 / D * y ^ 12 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  have h1 := (h.overlap_growth i hi).1
  have h2 := h.disc_diff hi
  have hi' : (i : ℝ) ≤ y := by have : (i : ℝ) ≤ T := by exact_mod_cast hi
                               linarith [h.Ty]
  have h3 : ⟪v, f i⟫ - l ^ i * disc l S v u T
      = (⟪v, f i⟫ - l ^ i * disc l S v u i) + l ^ i * (disc l S v u i - disc l S v u T) := by ring
  have h4 : l ^ i ≤ y * D := (h.pow_le hi).trans h.lT
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (pow_pos b3 i)]
  refine (add_le_add h1 h2).trans ?_
  calc _ ≤ y * (y ^ 6 / D * (y ^ 6 / D * y ^ 2) * y) * (y * D) + y ^ 6 / D * y := by gcongr
    _ = y ^ 6 / D * (y ^ 11 + y) := by field_simp
    _ ≤ y ^ 6 / D * y ^ 12 := by
        gcongr
        have h5 : y ≤ y ^ 11 := le_self_pow₀ b2 (by norm_num)
        have h6 : y ^ 12 = y * y ^ 11 := by ring
        nlinarith [h.y10]

/-- One iterate is almost a combination of orthogonal vectors. -/
lemma iterate_close {j : ℕ} (hj : j ≤ T) :
    ‖f j - (xu j + ∑ i ∈ Finset.range j, (l * (l ^ i * disc l S v u T)) • xv (j - 1 - i))‖
      ≤ y ^ 6 / D * y ^ 16 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.pos
  set ν := y ^ 6 / D with hν
  set G := disc l S v u T with hG
  have hG1 : |G| ≤ ν * y := h.disc_le le_rfl
  have hj' : (j : ℝ) ≤ y := by have : (j : ℝ) ≤ T := by exact_mod_cast hj
                               linarith [h.Ty]
  have e1 : f j - (xu j + ∑ i ∈ Finset.range j, (l * (l ^ i * G)) • xv (j - 1 - i))
      = (wave S j u - xu j) + ∑ i ∈ Finset.range j, ((l * (⟪v, f i⟫ - l ^ i * G)) • wave S (j - 1 - i) v
          + (l * (l ^ i * G)) • (wave S (j - 1 - i) v - xv (j - 1 - i))) := by
    conv_lhs => rw [h.expand j]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, sub_smul, smul_sub]; abel
  have e2 : ∀ i ∈ Finset.range j, ‖(l * (⟪v, f i⟫ - l ^ i * G)) • wave S (j - 1 - i) v
      + (l * (l ^ i * G)) • (wave S (j - 1 - i) v - xv (j - 1 - i))‖ ≤ ν * y ^ 14 := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have h1 := h.overlap_geom (show i ≤ T by omega)
    have h2 := h.hz (j - 1 - i) (by omega)
    have h3 : ‖wave S (j - 1 - i) v‖ ≤ 2 := by
      have h4 : ‖xv (j - 1 - i)‖ = 1 := h.ov.norm (by omega)
      have h5 := h.small (n := 6) (by norm_num)
      calc _ = ‖(wave S (j - 1 - i) v - xv (j - 1 - i)) + xv (j - 1 - i)‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos b3, abs_of_pos (pow_pos b3 i)]
    have h6 : l ^ i ≤ y * D := (h.pow_le (by omega)).trans h.lT
    calc _ ≤ y * (ν * y ^ 12) * 2 + y * (y * D * (ν * y)) * ν := by
          gcongr
          exact h.ly
          exact h.ly
      _ = ν * (2 * y ^ 13 + y ^ 9) := by rw [hν]; field_simp
      _ ≤ ν * y ^ 14 := by
          gcongr
          have h7 : y ^ 9 ≤ y ^ 13 := pow_le_pow_right₀ b2 (by norm_num)
          have h8 : y ^ 14 = y * y ^ 13 := by ring
          have h9 : 0 < y ^ 13 := by positivity
          nlinarith [h.y10]
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add (h.hw j hj) ((norm_sum_le _ _).trans (Finset.sum_le_sum e2))).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ν + j * (ν * y ^ 14) ≤ ν + y * (ν * y ^ 14) := by gcongr
    _ = ν * (1 + y ^ 15) := by ring
    _ ≤ ν * y ^ 16 := by
        gcongr
        have h7 : 1 ≤ y ^ 15 := one_le_pow₀ b2
        have h8 : y ^ 16 = y * y ^ 15 := by ring
        nlinarith [h.y10]

end Filt

end AdaptiveSpike
