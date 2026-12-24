import SpikeQuiet

/-! # On the typical event the odds follow the explicit iteration -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The odds of a fraction, with a value above the cutoff `M` when the fraction is one. -/
noncomputable def odd (M p : ℝ) : ℝ := if p < 1 then p / (1 - p) else M + 1

section Odd

variable {M p : ℝ}

lemma odd_nonneg (hM : 0 ≤ M) (hp : 0 ≤ p) : 0 ≤ odd M p := by
  unfold odd
  split_ifs with h
  · exact div_nonneg hp (by linarith)
  · linarith

lemma odd_lt (h : odd M p ≤ M) : p < 1 := by
  by_contra h1
  rw [odd, if_neg h1] at h
  linarith

lemma odd_frac (h : p < 1) : odd M p / (1 + odd M p) = p := by
  have : 1 - p ≠ 0 := by linarith
  rw [odd, if_pos h]
  field_simp; ring

lemma odd_inv (h : p < 1) : odd M p = 1 / (1 - p) - 1 := by
  have : 1 - p ≠ 0 := by linarith
  rw [odd, if_pos h]
  field_simp; ring

end Odd

/-- The absolute error in one step of the odds. -/
noncomputable def stepErr (d : ℕ) (X δ M : ℝ) : ℝ := 5 * X ^ 2 * (2 * (M + 1)) ^ 2 / (δ * d)

/-- The conditions on the parameters for the growth of the odds. -/
structure Tame (d : ℕ) (X δ M : ℝ) : Prop where
  d0 : 0 < d
  X0 : 0 < X
  δ0 : 0 < δ
  δ1 : δ ≤ 1 / 2
  M0 : 0 ≤ M
  Xδ : 3 * X ≤ δ * √d
  XM : 2 * (M + 1) * X ^ 2 ≤ d

section Core

variable {X δ M P ε γ N O : ℝ} (hp : Tame d X δ M)
include hp

lemma core_rho (hP0 : 0 < P) (hP : 1 / P ≤ M + 1) (hε : ε ≤ X ^ 2 / d) :
    0 < P - ε ∧ 1 / (P - ε) ≤ 2 * (M + 1) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hp.d0
  have hM0 := hp.M0
  have hXM := hp.XM
  have h1 : 1 / (M + 1) ≤ P := by
    rw [div_le_iff₀ (by linarith)]; rwa [div_le_iff₀ hP0, mul_comm] at hP
  have h2 : X ^ 2 / d ≤ 1 / (2 * (M + 1)) := by
    rw [div_le_div_iff₀ hdr (by linarith)]; linarith
  have h3 : 1 / (M + 1) = 1 / (2 * (M + 1)) + 1 / (2 * (M + 1)) := by field_simp; norm_num
  have h4 : 0 < 1 / (2 * (M + 1)) := by positivity
  have h5 : 1 / (2 * (M + 1)) ≤ P - ε := by linarith
  have h6 : 0 < P - ε := by linarith
  refine ⟨h6, ?_⟩
  rw [div_le_iff₀ h6]; rwa [div_le_iff₀ (by linarith), mul_comm] at h5

lemma core_len {w : ℝ} (hN : |N - d| ≤ X * √d) (hO0 : 0 ≤ O) (hO : O ≤ X ^ 2) (hw0 : 0 ≤ w)
    (hw : w ≤ X ^ 2) : |(N - O - w) - d| ≤ δ * d := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hp.d0
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdr
  have hX := hp.X0
  have h0 : X ≤ √d := by
    have h1 := hp.Xδ
    have h2 : δ * √d ≤ 1 * √d := by gcongr; linarith [hp.δ1]
    linarith
  have h1 : X ^ 2 ≤ X * √d := by rw [sq]; gcongr
  have h2 : 3 * (X * √d) ≤ δ * d := by
    calc 3 * (X * √d) = 3 * X * √d := by ring
      _ ≤ δ * √d * √d := mul_le_mul_of_nonneg_right hp.Xδ hsd.le
      _ = δ * d := by rw [mul_assoc, Real.mul_self_sqrt hdr.le]
  obtain ⟨h3, h4⟩ := abs_le.1 hN
  rw [abs_le]
  constructor <;> linarith

lemma core_err : X ^ 2 / d * (2 * (M + 1)) ^ 2 + 4 * (X ^ 2 * (2 * (M + 1))) / (δ * d)
    ≤ stepErr d X δ M := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hp.d0
  have hM0 := hp.M0
  have hδ := hp.δ0
  have hδ1 : δ * d ≤ d := by
    have := hp.δ1
    calc δ * d ≤ 1 * d := by gcongr; linarith
      _ = d := one_mul _
  rw [stepErr]
  set M' := 2 * (M + 1) with hM'
  have hM'2 : 2 ≤ M' := by linarith
  have h7 : X ^ 2 / d * M' ^ 2 ≤ X ^ 2 * M' ^ 2 / (δ * d) := by
    rw [div_mul_eq_mul_div]; gcongr
  have h8 : 4 * (X ^ 2 * M') / (δ * d) ≤ 4 * (X ^ 2 * M' ^ 2) / (δ * d) := by
    have : M' ≤ M' ^ 2 := by nlinarith
    gcongr
  calc _ ≤ X ^ 2 * M' ^ 2 / (δ * d) + 4 * (X ^ 2 * M' ^ 2) / (δ * d) := add_le_add h7 h8
    _ = _ := by ring

/-- One reply, for the real numbers that enter it. -/
lemma core_step {l u : ℝ} (hP0 : 0 < P) (hP : 1 / P ≤ M + 1) (hε0 : 0 ≤ ε) (hε : ε ≤ X ^ 2 / d)
    (hγ : γ ^ 2 ≤ X ^ 2 * (P - ε)) (hN : |N - d| ≤ X * √d) (hO0 : 0 ≤ O) (hO : O ≤ X ^ 2) :
    0 < P - ε ∧ 0 < N - O - γ ^ 2 / (P - ε) ∧
      |1 / (P - ε) + (√d * l * u + γ / (P - ε)) ^ 2 / (N - O - γ ^ 2 / (P - ε)) - 1 / P
        - l ^ 2 * u ^ 2| ≤ 4 * δ * (l ^ 2 * u ^ 2) + stepErr d X δ M := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hp.d0
  have hM0 := hp.M0
  obtain ⟨hρ, hρ1⟩ := core_rho hp hP0 hP hε
  have hγ1 : γ ^ 2 / (P - ε) ≤ X ^ 2 := by rwa [div_le_iff₀ hρ]
  have hH := core_len hp hN hO0 hO (by positivity : 0 ≤ γ ^ 2 / (P - ε)) hγ1
  have hH0 : 0 < N - O - γ ^ 2 / (P - ε) := by
    have h1 : δ * d ≤ 1 / 2 * d := by gcongr; exact hp.δ1
    linarith [(abs_le.1 hH).1]
  have hg : (γ / (P - ε)) ^ 2 ≤ X ^ 2 * (2 * (M + 1)) := by
    have h1 : (γ / (P - ε)) ^ 2 = γ ^ 2 / (P - ε) * (1 / (P - ε)) := by field_simp
    rw [h1]; gcongr
  have ht : (√d * l * u) ^ 2 = d * (l ^ 2 * u ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hdr.le]; ring
  have h3 := odds_size hdr (sq_nonneg l) (sq_nonneg u) ht hp.δ0 hp.δ1 hH hg
  have h6 : 1 / (P - ε) - 1 / P = ε * ((1 / (P - ε)) * (1 / P)) := by field_simp; ring
  have h7 : 1 / P ≤ 2 * (M + 1) := by linarith
  have h4 : 1 / (P - ε) - 1 / P ≤ X ^ 2 / d * (2 * (M + 1)) ^ 2 := by
    rw [h6, sq (2 * (M + 1))]; gcongr
  have h5 : 0 ≤ 1 / (P - ε) - 1 / P := by rw [h6]; positivity
  have h8 := core_err hp
  refine ⟨hρ, hH0, ?_⟩
  obtain ⟨h9, h10⟩ := abs_le.1 h3
  rw [abs_le]
  constructor <;> linarith

end Core

namespace Quiet

variable {T : ℕ} {x : ℕ → (ℕ → Vec d) → Vec d} {l X δ M : ℝ} {p : Vec d × (ℕ → Vec d)}
  (h : Quiet T x l X p) (hp : Tame d X δ M)
  (htr : Track T (fun j => x j p.2) p.2 (frame (fun j => x j p.2) p.2))
include h hp htr

/-- One reply, on the typical event. -/
lemma step {j : ℕ} (hj : j < T)
    (hM : odd M (seen (frame (fun j => x j p.2) p.2) p.1 (2 * j)) ≤ M) :
    |odd M (seen (frame (fun j => x j p.2) p.2) p.1 (2 * j + 2))
        - odd M (seen (frame (fun j => x j p.2) p.2) p.1 (2 * j)) - l ^ 2 * ⟪x j p.2, p.1⟫ ^ 2|
      ≤ 4 * δ * (l ^ 2 * ⟪x j p.2, p.1⟫ ^ 2) + stepErr d X δ M := by
  have hdir := h.dir j hj
  have hold := h.old j hj
  have ho := htr.of.mono (show 2 * j + 1 ≤ 2 * T by omega)
  have hν : p.2 j = noiseAt x l j p + (√d * l * ⟪x j p.2, p.1⟫) •
      (resid (fun j => x j p.2) (j + 1) p.1 + (⟪x j p.2, p.1⟫ / √2) • x j p.2) := by
    rw [noiseAt, spikeDrift, sub_add_cancel]
  have hodds := htr.odds_step h.unit hj hν
  have hy := ho.seen_resid h.unit
  have hs : 1 - seen (frame (fun j => x j p.2) p.2) p.1 (2 * j + 1)
      = 1 - seen (frame (fun j => x j p.2) p.2) p.1 (2 * j)
        - ⟪frame (fun j => x j p.2) p.2 (2 * j), p.1⟫ ^ 2 := by rw [seen_succ]; ring
  have hp1 := odd_lt hM
  have hS : ‖resid (frame (fun j => x j p.2) p.2) (2 * j + 1) (noiseAt x l j p)‖ ^ 2
      = ‖noiseAt x l j p‖ ^ 2 - ‖noiseAt x l j p
        - resid (frame (fun j => x j p.2) p.2) (2 * j + 1) (noiseAt x l j p)‖ ^ 2 := by
    have h1 : ⟪noiseAt x l j p, resid (frame (fun j => x j p.2) p.2) (2 * j + 1) (noiseAt x l j p)⟫
        = ‖resid (frame (fun j => x j p.2) p.2) (2 * j + 1) (noiseAt x l j p)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, resid_symm, ho.resid_idem]
    rw [norm_sub_sq_real, h1]; ring
  have hγ : ⟪noiseAt x l j p, resid (frame (fun j => x j p.2) p.2) (2 * j + 1) p.1⟫ ^ 2
      ≤ X ^ 2 * (1 - seen (frame (fun j => x j p.2) p.2) p.1 (2 * j)
        - ⟪frame (fun j => x j p.2) p.2 (2 * j), p.1⟫ ^ 2) := by
    rw [← hs, ← hy, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdir 2
  have hP : 1 / (1 - seen (frame (fun j => x j p.2) p.2) p.1 (2 * j)) ≤ M + 1 := by
    rw [odd_inv hp1] at hM; linarith
  obtain ⟨c1, c2, c3⟩ := core_step hp (l := l) (u := ⟪x j p.2, p.1⟫) (by linarith) hP (sq_nonneg _)
    (h.ext j hj) hγ (h.len j hj) (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hold 2)
  rw [hS, hs] at hodds
  obtain ⟨h1, h2⟩ := hodds c1 c2
  rw [odd_inv hp1, odd_inv (by linarith : seen (frame (fun j => x j p.2) p.2) p.1 (2 * j + 2) < 1), h2]
  refine le_trans (le_of_eq ?_) c3
  congr 1
  ring

/-- **Growth on the typical event**, from date `K` on. -/
theorem growth {K : ℕ} (hK : K ≤ T) :
    Growth (l ^ 2) (4 * δ) (stepErr d X δ M) M (T - K)
      (fun i => odd M (seen (frame (fun j => x j p.2) p.2) p.1 (2 * (K + i))))
      (fun i => seen (fun j => x j p.2) p.1 (K + i)) (fun i => ⟪x (K + i) p.2, p.1⟫ ^ 2) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hp.d0
  have hδ := hp.δ0
  have hM0 := hp.M0
  have hX := hp.X0
  have hsub : ∀ j ≤ T, seen (fun j => x j p.2) p.1 j
      ≤ seen (frame (fun j => x j p.2) p.2) p.1 (2 * j) := fun j hj =>
    (htr.ox.mono hj).seen_sub (htr.of.mono (by omega)) (fun i hi =>
      htr.x_mem (by omega) (by omega) (by omega)) _
  exact {
    z0 := fun j _ => odd_nonneg hM0 (seen_nonneg _ _ _)
    r0 := fun j _ => seen_nonneg _ _ _
    s0 := fun j _ => sq_nonneg _
    rs := fun j _ => by rw [← add_assoc, seen_succ]
    r1 := fun j hj => (htr.ox.mono (by omega)).seen_le h.unit
    rz := fun j hj hM => by rw [odd_frac (odd_lt hM)]; exact hsub _ (by omega)
    step := fun j hj hM => h.step hp htr (j := K + j) (by omega) hM
    up := fun j hj hM => by
      have hj' : K + j < T := by omega
      rw [odd_frac (odd_lt hM), ← seen_succ (fun j => x j p.2)]
      have h1 : seen (fun j => x j p.2) p.1 (K + j + 1)
          ≤ seen (frame (fun j => x j p.2) p.2) p.1 (2 * (K + j) + 1) :=
        (htr.ox.mono (by omega)).seen_sub (htr.of.mono (by omega)) (fun i hi =>
          htr.x_mem (by omega) (by omega) (by omega)) _
      have h2 := h.ext (K + j) hj'
      have h3 : X ^ 2 / d ≤ stepErr d X δ M := by
        rw [stepErr, div_le_div_iff₀ hdr (by positivity)]
        have h4 : 1 ≤ 5 * (2 * (M + 1)) ^ 2 := by nlinarith
        have h5 : δ ≤ 1 := by linarith [hp.δ1]
        calc X ^ 2 * (δ * d) ≤ X ^ 2 * (1 * d) := by gcongr
          _ ≤ X ^ 2 * (5 * (2 * (M + 1)) ^ 2 * d) := by gcongr
          _ = _ := by ring
      rw [seen_succ _ _ (2 * (K + j))] at h1
      linarith }

end Quiet

end AdaptiveSpike
