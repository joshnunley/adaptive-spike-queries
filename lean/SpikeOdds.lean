import SpikeBlind

/-! # The odds of the observed part of the spike, one reply at a time -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The squared length of the projection of `v` on the first `k` vectors of `f`. -/
noncomputable def seen (f : ℕ → Vec d) (v : Vec d) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, ⟪f i, v⟫ ^ 2

lemma seen_succ (f : ℕ → Vec d) (v : Vec d) (k : ℕ) : seen f v (k + 1) = seen f v k + ⟪f k, v⟫ ^ 2 :=
  Finset.sum_range_succ _ _

lemma seen_nonneg (f : ℕ → Vec d) (v : Vec d) (k : ℕ) : 0 ≤ seen f v k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma seen_mono (f : ℕ → Vec d) (v : Vec d) {k m : ℕ} (h : k ≤ m) : seen f v k ≤ seen f v m :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => sq_nonneg _

lemma Ortho.seen_resid {f : ℕ → Vec d} {k : ℕ} (h : Ortho f k) {v : Vec d} (hv : ‖v‖ = 1) :
    ‖resid f k v‖ ^ 2 = 1 - seen f v k := by
  rw [h.norm_resid, hv, one_pow]; rfl

lemma Ortho.seen_le {f : ℕ → Vec d} {k : ℕ} (h : Ortho f k) {v : Vec d} (hv : ‖v‖ = 1) :
    seen f v k ≤ 1 := by
  have := h.bessel v
  rwa [hv, one_pow] at this

/-- The projection on a smaller space is smaller. -/
lemma Ortho.seen_sub {f x : ℕ → Vec d} {k m : ℕ} (hx : Ortho x k) (hf : Ortho f m)
    (h : ∀ i < k, resid f m (x i) = 0) (v : Vec d) : seen x v k ≤ seen f v m := by
  have h1 : resid x k (v - resid f m v) = resid x k v - resid f m v := by
    rw [map_sub, resid_of_orth (a := resid f m v)]
    intro i hi
    rw [← resid_symm, h i hi, inner_zero_left]
  have h2 := hx.norm_resid v
  have h3 := hx.norm_resid (resid f m v)
  have h4 := hf.norm_resid v
  have h5 : ∀ i ∈ Finset.range k, ⟪x i, v⟫ ^ 2 = ⟪x i, v - resid f m v⟫ ^ 2 := fun i hi => by
    rw [inner_sub_right, ← resid_symm f m (x i) v, h i (Finset.mem_range.1 hi), inner_zero_left,
      sub_zero]
  have h6 := hx.bessel (v - resid f m v)
  have h7 : ‖v - resid f m v‖ ^ 2 = ‖v‖ ^ 2 - ‖resid f m v‖ ^ 2 := by
    have h8 : ⟪v, resid f m v⟫ = ‖resid f m v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, resid_symm, hf.resid_idem]
    rw [norm_sub_sq_real, h8]; ring
  rw [seen, Finset.sum_congr rfl h5, seen]
  linarith

section Reals

/-- The new part of the spike in one reply. -/
lemma odds_identity {ρ t γ S L b : ℝ} (hρ : 0 < ρ) (hH : 0 < S - γ ^ 2 / ρ)
    (hL : L ^ 2 = S + 2 * t * γ + t ^ 2 * ρ) (hb : L * b = γ + t * ρ) :
    0 < ρ - b ^ 2 ∧ 1 / (ρ - b ^ 2) = 1 / ρ + (t + γ / ρ) ^ 2 / (S - γ ^ 2 / ρ) := by
  have h1 : L ^ 2 = (S - γ ^ 2 / ρ) + ρ * (t + γ / ρ) ^ 2 := by rw [hL]; field_simp; ring
  have h2 : 0 < L ^ 2 := by rw [h1]; positivity
  have h3 : b ^ 2 = (γ + t * ρ) ^ 2 / L ^ 2 := by
    rw [← hb, mul_pow, mul_div_cancel_left₀ _ h2.ne']
  have h4 : ρ - b ^ 2 = ρ * (S - γ ^ 2 / ρ) / L ^ 2 := by
    rw [h3, eq_div_iff h2.ne', sub_mul, div_mul_cancel₀ _ h2.ne', hL]; field_simp; ring
  refine ⟨by rw [h4]; positivity, ?_⟩
  rw [h4, h1]
  generalize S - γ ^ 2 / ρ = H at *
  field_simp

/-- The size of the new odds when the Gaussian variables are near their typical values. -/
lemma odds_size {D a s t g H δ M : ℝ} (hD : 0 < D) (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : t ^ 2 = D * (a * s))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hH : |H - D| ≤ δ * D) (hg : g ^ 2 ≤ M) :
    |(t + g) ^ 2 / H - a * s| ≤ 4 * δ * (a * s) + 4 * M / (δ * D) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hH
  have hH0 : 0 < H := by nlinarith
  have hM : 0 ≤ M := (sq_nonneg g).trans hg
  have hb : 0 ≤ a * s := mul_nonneg ha hs
  generalize a * s = b at *
  have e1 : (t + g) ^ 2 ≤ (1 + δ) * (D * b) + (1 + 1 / δ) * M := by
    have h3 : 0 ≤ (δ * t - g) ^ 2 / δ := by positivity
    have h4 : (t + g) ^ 2 = (1 + δ) * t ^ 2 + (1 + 1 / δ) * g ^ 2 - (δ * t - g) ^ 2 / δ := by
      field_simp; ring
    have h5 : (1 + 1 / δ) * g ^ 2 ≤ (1 + 1 / δ) * M := by gcongr
    rw [h4, ht]; linarith
  have e2 : (1 - δ) * (D * b) - 1 / δ * M ≤ (t + g) ^ 2 := by
    have h3 : 0 ≤ (δ * t + g) ^ 2 / δ := by positivity
    have h4 : (t + g) ^ 2 = (1 - δ) * t ^ 2 - 1 / δ * g ^ 2 + g ^ 2 + (δ * t + g) ^ 2 / δ := by
      field_simp; ring
    have h5 : 1 / δ * g ^ 2 ≤ 1 / δ * M := by gcongr
    rw [h4, ht]; linarith [sq_nonneg g]
  have hDb : 0 ≤ D * b := by positivity
  have e3 : 4 * M / (δ * D) * H = 4 * M / δ * (H / D) := by field_simp
  have h6 : 1 / 2 ≤ H / D := by rw [le_div_iff₀ hD]; nlinarith
  have e4 : 2 * (M / δ) ≤ 4 * M / (δ * D) * H := by
    rw [e3]
    have : 0 ≤ 4 * M / δ := by positivity
    calc 2 * (M / δ) = 4 * M / δ * (1 / 2) := by ring
      _ ≤ _ := by gcongr
  have e5 : (1 + 1 / δ) * M ≤ 2 * (M / δ) := by
    have h7 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    calc (1 + 1 / δ) * M ≤ (1 / δ + 1 / δ) * M := by gcongr
      _ = _ := by ring
  have e6 : 1 / δ * M ≤ 2 * (M / δ) := by
    have : 0 ≤ M / δ := by positivity
    calc 1 / δ * M = M / δ := by ring
      _ ≤ _ := by linarith
  rw [abs_le]
  constructor
  · suffices h0 : b - (4 * δ * b + 4 * M / (δ * D)) ≤ (t + g) ^ 2 / H by linarith
    rw [le_div_iff₀ hH0]
    have h8 : (b - (4 * δ * b + 4 * M / (δ * D))) * H
        = (1 - 4 * δ) * (b * H) - 4 * M / (δ * D) * H := by ring
    rw [h8]
    have h9 : (1 - 4 * δ) * (b * H) ≤ (1 - δ) * (D * b) := by
      have h10 : b * H ≤ b * ((1 + δ) * D) := by gcongr; linarith
      have h11 : 0 ≤ b * H := by positivity
      by_cases h12 : 0 ≤ 1 - 4 * δ
      · calc _ ≤ (1 - 4 * δ) * (b * ((1 + δ) * D)) := by gcongr
          _ = ((1 - 4 * δ) * (1 + δ)) * (D * b) := by ring
          _ ≤ _ := by gcongr; nlinarith
      · push Not at h12
        have : (1 - 4 * δ) * (b * H) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h12.le h11
        have : 0 ≤ (1 - δ) * (D * b) := mul_nonneg (by linarith) hDb
        linarith
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hH0]
    have h8 : (4 * δ * b + 4 * M / (δ * D) + b) * H
        = (1 + 4 * δ) * (b * H) + 4 * M / (δ * D) * H := by ring
    rw [h8]
    have h9 : (1 + δ) * (D * b) ≤ (1 + 4 * δ) * (b * H) := by
      have h10 : b * ((1 - δ) * D) ≤ b * H := by gcongr; linarith
      calc (1 + δ) * (D * b) ≤ ((1 + 4 * δ) * (1 - δ)) * (D * b) := by gcongr; nlinarith
        _ = (1 + 4 * δ) * (b * ((1 - δ) * D)) := by ring
        _ ≤ _ := by gcongr
    linarith

end Reals

namespace Track

variable {T : ℕ} {x n f : ℕ → Vec d} (h : Track T x n f) {l : ℝ} {v : Vec d}
include h

/-- The new part of a column under a spike. -/
lemma new_part {j : ℕ} (hj : j < T) {ν : Vec d}
    (hν : n j = ν + (√d * l * ⟪x j, v⟫) • (resid x (j + 1) v + (⟪x j, v⟫ / √2) • x j)) :
    resid f (2 * j + 1) (n j)
      = resid f (2 * j + 1) ν + (√d * l * ⟪x j, v⟫) • resid f (2 * j + 1) v := by
  have h1 : resid f (2 * j + 1) (resid x (j + 1) v) = resid f (2 * j + 1) v := by
    rw [resid_apply x, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
    intro i hi
    have := Finset.mem_range.1 hi
    rw [map_smul, h.x_mem (by omega) (by omega) (by omega), smul_zero]
  have h2 : resid f (2 * j + 1) (x j) = 0 := h.mx j hj
  rw [hν, map_add, map_smul, map_add, map_smul, h1, h2, smul_zero, add_zero]

/-- **One reply**, exactly: the odds of the observed part of the spike. -/
lemma odds_step (hv : ‖v‖ = 1) {j : ℕ} (hj : j < T) {ν : Vec d}
    (hν : n j = ν + (√d * l * ⟪x j, v⟫) • (resid x (j + 1) v + (⟪x j, v⟫ / √2) • x j))
    (hρ : 0 < 1 - seen f v (2 * j + 1))
    (hH : 0 < ‖resid f (2 * j + 1) ν‖ ^ 2
      - ⟪ν, resid f (2 * j + 1) v⟫ ^ 2 / (1 - seen f v (2 * j + 1))) :
    0 < 1 - seen f v (2 * j + 2) ∧ 1 / (1 - seen f v (2 * j + 2)) = 1 / (1 - seen f v (2 * j + 1))
      + (√d * l * ⟪x j, v⟫ + ⟪ν, resid f (2 * j + 1) v⟫ / (1 - seen f v (2 * j + 1))) ^ 2
        / (‖resid f (2 * j + 1) ν‖ ^ 2
          - ⟪ν, resid f (2 * j + 1) v⟫ ^ 2 / (1 - seen f v (2 * j + 1))) := by
  have ho := h.of.mono (show 2 * j + 1 ≤ 2 * T by omega)
  have hy := ho.seen_resid hv
  have hN := h.new_part hj hν
  set y := resid f (2 * j + 1) v with hydef
  set t := √d * l * ⟪x j, v⟫
  have hm := h.mn j hj
  rw [resid_succ, sub_eq_zero] at hm
  set L := ⟪f (2 * j + 1), n j⟫ with hLdef
  have h1 : L * ⟪f (2 * j + 1), v⟫ = ⟪ν, y⟫ + t * (1 - seen f v (2 * j + 1)) := by
    have h2 : ⟪resid f (2 * j + 1) (n j), v⟫ = L * ⟪f (2 * j + 1), v⟫ := by
      rw [hm, inner_smul_left]; rfl
    rw [← h2, hN, inner_add_left, inner_smul_left, resid_symm, ← hy, ← real_inner_self_eq_norm_sq,
      hydef, resid_symm f (2 * j + 1) v (resid f (2 * j + 1) v), ho.resid_idem, resid_symm]
    rfl
  have h3 : L ^ 2 = ‖resid f (2 * j + 1) ν‖ ^ 2 + 2 * t * ⟪ν, y⟫
      + t ^ 2 * (1 - seen f v (2 * j + 1)) := by
    have h4 : ‖resid f (2 * j + 1) (n j)‖ ^ 2 = L ^ 2 := by
      rw [hm, norm_smul, mul_pow, h.of.norm (i := 2 * j + 1) (by omega), Real.norm_eq_abs, sq_abs]
      ring
    have h5 : ⟪resid f (2 * j + 1) ν, y⟫ = ⟪ν, y⟫ := by
      rw [resid_symm, hydef, ho.resid_idem]
    rw [← h4, hN, norm_add_sq_real, inner_smul_right, h5, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, hy]
    ring
  have key := odds_identity hρ hH h3 h1
  have h6 : 1 - seen f v (2 * j + 1) - ⟪f (2 * j + 1), v⟫ ^ 2 = 1 - seen f v (2 * j + 2) := by
    rw [seen_succ f v (2 * j + 1)]; ring
  rwa [h6] at key

end Track

end AdaptiveSpike
