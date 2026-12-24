import SpikeGirsanov
import SpikeRotate

/-! # Directions outside the observed space carry almost nothing of the spike -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- Vectors in the span of the first `k` frame vectors are not moved by an isometry that fixes these. -/
lemma fixed_of_mem {f : ℕ → Vec d} {k : ℕ} {O : Vec d ≃ₗᵢ[ℝ] Vec d} (hO : ∀ i < k, O (f i) = f i)
    {y : Vec d} (hy : resid f k y = 0) : O y = y := by
  rw [resid_apply, sub_eq_zero] at hy
  rw [hy, map_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [map_smul, hO i (Finset.mem_range.1 hi)]

/-- The likelihood ratio does not change when the spike is moved outside of the observed space. -/
lemma Track.logLR_fixed {T : ℕ} {x n f : ℕ → Vec d} (h : Track T x n f) (l : ℝ)
    {O : Vec d ≃ₗᵢ[ℝ] Vec d} (hO : ∀ i < 2 * T, O (f i) = f i) (v : Vec d) :
    logLR x n l (O v) T = logLR x n l v T := by
  have h1 : ∀ y, resid f (2 * T) y = 0 → ⟪y, O v⟫ = ⟪y, v⟫ := fun y hy => by
    conv_lhs => rw [← fixed_of_mem hO hy]
    exact O.inner_map_map y v
  have h2 : ∀ j < T, ⟪x j, O v⟫ = ⟪x j, v⟫ := fun j hj =>
    h1 _ (h.x_mem hj (by omega) (by omega))
  have h3 : ∀ j < T, ⟪resid x (j + 1) (n j), O v⟫ = ⟪resid x (j + 1) (n j), v⟫ := fun j hj =>
    h1 _ (h.residx_mem (by omega) (by omega) (h.of.resid_mono (h.mn j hj) (by omega)))
  rw [logLR, logLR]
  have e1 : ∑ j ∈ Finset.range T, ⟪x j, O v⟫ ^ 2 = ∑ j ∈ Finset.range T, ⟪x j, v⟫ ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [h2 j (Finset.mem_range.1 hj)]
  have e2 : ∑ j ∈ Finset.range T, (⟪x j, O v⟫ ^ 2 * ⟪n j, x j⟫ / √2
        + ⟪x j, O v⟫ * ⟪resid x (j + 1) (n j), O v⟫)
      = ∑ j ∈ Finset.range T, (⟪x j, v⟫ ^ 2 * ⟪n j, x j⟫ / √2
        + ⟪x j, v⟫ * ⟪resid x (j + 1) (n j), v⟫) :=
    Finset.sum_congr rfl fun j hj => by
      rw [h2 j (Finset.mem_range.1 hj), h3 j (Finset.mem_range.1 hj)]
  rw [e1, e2]

/-- All unit directions outside of the observed space are equivalent. -/
lemma Track.swap {T : ℕ} {x n f : ℕ → Vec d} (h : Track T x n f) (l : ℝ) {w w' : Vec d}
    (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) (h1 : ∀ i < 2 * T, ⟪f i, w⟫ = 0) (h2 : ∀ i < 2 * T, ⟪f i, w'⟫ = 0) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (logLR x n l v T)) * ENNReal.ofReal (⟪w, v⟫ ^ 2)
        ∂(sphereLaw (Vec d))
      = ∫⁻ v, ENNReal.ofReal (Real.exp (logLR x n l v T)) * ENNReal.ofReal (⟪w', v⟫ ^ 2)
        ∂(sphereLaw (Vec d)) := by
  set O : Vec d ≃ₗᵢ[ℝ] Vec d := (ℝ ∙ (w - w'))ᗮ.reflection with hOdef
  have hO1 : O w = w' := Submodule.reflection_sub (hw.trans hw'.symm)
  have hO : ∀ i < 2 * T, O (f i) = f i := fun i hi => by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, real_inner_comm,
      h1 i hi, real_inner_comm, h2 i hi, sub_zero]
  have mL := measurable_logLR x n l T
  rw [← lintegral_sphere_rot O (fun v => ENNReal.ofReal (Real.exp (logLR x n l v T))
    * ENNReal.ofReal (⟪w', v⟫ ^ 2)) (by fun_prop)]
  refine lintegral_congr fun v => ?_
  rw [h.logLR_fixed l hO, ← hO1, O.inner_map_map]

/-- The part of the spike along a direction outside of the observed space, on average over the spike. -/
lemma Track.blind {T : ℕ} {x n f : ℕ → Vec d} (h : Track T x n f) (hT : 2 * T < d) (l : ℝ)
    {w : Vec d} (hw : ‖w‖ = 1) (h1 : ∀ i < 2 * T, ⟪f i, w⟫ = 0) :
    ENNReal.ofReal (d - 2 * T) * ∫⁻ v, ENNReal.ofReal (Real.exp (logLR x n l v T))
        * ENNReal.ofReal (⟪w, v⟫ ^ 2) ∂(sphereLaw (Vec d))
      ≤ ∫⁻ v, ENNReal.ofReal (Real.exp (logLR x n l v T)) ∂(sphereLaw (Vec d)) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  -- complete the frame
  set b : ℕ → Vec d := gs fun i => if i < 2 * T then f i else 0 with hb
  have hbo : Ortho b d := gs_ortho _
  have hbf : ∀ i < 2 * T, b i = f i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rw [hb, gs_eq, if_pos hi]
      have h2 : ∀ k < i, ⟪b k, f i⟫ = 0 := fun k hk => by
        rw [ih k hk (by omega)]; exact h.of.ne (by omega) hi hk.ne
      exact pick_unit (h.of.norm hi) h2
  have hbn : ∀ i ∈ Finset.Ico (2 * T) d, ∀ k < 2 * T, ⟪f k, b i⟫ = 0 := fun i hi k hk => by
    rw [← hbf k hk]
    exact hbo.ne (by omega) (Finset.mem_Ico.1 hi).2 (by have := (Finset.mem_Ico.1 hi).1; omega)
  have mL := measurable_logLR x n l T
  have h3 : ENNReal.ofReal (d - 2 * T) = ((Finset.Ico (2 * T) d).card : ℝ≥0∞) := by
    rw [Nat.card_Ico, ← ENNReal.ofReal_natCast, Nat.cast_sub hT.le]; push_cast; rfl
  rw [h3, ← nsmul_eq_mul, ← Finset.sum_const]
  rw [Finset.sum_congr rfl fun i hi => h.swap l hw (hbo.norm (Finset.mem_Ico.1 hi).2) h1 (hbn i hi),
    ← lintegral_finsetSum _ (fun i _ => by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [sphereLaw_norm (E := Vec d)] with v hv
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.2 ?_)
  have h4 := hbo.bessel v
  rw [hv, one_pow] at h4
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => sq_nonneg _).trans h4
  exact Finset.mem_range.2 (Finset.mem_Ico.1 hi).2

section Blind

variable {x : ℕ → (ℕ → Vec d) → Vec d} (hx : ∀ j, Measurable (x j)) (hb : ∀ j, Before j (x j)) {T : ℕ}
  (ho : ∀ n, Ortho (fun j => x j n) T)
include hx hb ho

/-- The hidden law, with the spike integrated first. -/
lemma lintegral_hidden_swap (hd : 0 < d) (l : ℝ) {F : Vec d × (ℕ → Vec d) → ℝ≥0∞} (hF : Measurable F)
    (hFb : ∀ v, Before T fun n => F (v, n)) :
    ∫⁻ p, F p ∂(hiddenLaw x l) = ∫⁻ n, ∫⁻ v, ENNReal.ofReal (Real.exp
      (logLR (fun j => x j n) n l v T)) * F (v, n) ∂(sphereLaw (Vec d))
        ∂(draws (stdGaussian (Vec d))) := by
  have mL := Measurable.logLR' (α := Vec d × (ℕ → Vec d)) (x := fun p j => x j p.2)
    (n := fun p => p.2) (v := fun p => p.1) (fun j => (hx j).comp measurable_snd)
    (fun j => (measurable_pi_apply j).comp measurable_snd) measurable_fst l T
  rw [lintegral_hidden hx hb hd l ho hF hFb]
  exact lintegral_lintegral_swap (Measurable.aemeasurable
    ((Real.measurable_exp.comp mL).ennreal_ofReal.mul hF))

lemma mass_swap (hd : 0 < d) (l : ℝ) : ∫⁻ n, ∫⁻ v, ENNReal.ofReal (Real.exp
      (logLR (fun j => x j n) n l v T)) ∂(sphereLaw (Vec d)) ∂(draws (stdGaussian (Vec d))) = 1 := by
  have := hiddenLaw_prob hx hd l
  have h := lintegral_hidden_swap hx hb ho hd l (F := fun _ => 1) measurable_const
    (fun v n n' _ => rfl)
  simpa using h.symm

/-- **Blindness.** A unit direction that is chosen after `T` replies, orthogonal to the observed space,
has expected squared overlap at most `1 / (d - 2 * T)` with the spike. -/
theorem hidden_blind (hT : 2 * T < d) (l : ℝ)
    {w : (ℕ → Vec d) → Vec d} (hw : Measurable w) (hwb : Before T w) (hwn : ∀ n, ‖w n‖ = 1)
    (hwo : ∀ n, ∀ i < 2 * T, ⟪frame (fun j => x j n) n i, w n⟫ = 0) :
    ENNReal.ofReal (d - 2 * T) * ∫⁻ p, ENNReal.ofReal (⟪w p.2, p.1⟫ ^ 2) ∂(hiddenLaw x l) ≤ 1 := by
  have mw : Measurable fun p : Vec d × (ℕ → Vec d) => ⟪w p.2, p.1⟫ :=
    Measurable.inner (𝕜 := ℝ) (hw.comp measurable_snd) measurable_fst
  have h1 := lintegral_hidden_swap hx hb ho (by omega) l
    (F := fun p => ENNReal.ofReal (⟪w p.2, p.1⟫ ^ 2)) (mw.pow_const 2).ennreal_ofReal
    (fun v n n' hn => by simp only [hwb n n' hn])
  have h2 : ∀ n, ENNReal.ofReal (d - 2 * T) * ∫⁻ v, ENNReal.ofReal (Real.exp
      (logLR (fun j => x j n) n l v T)) * ENNReal.ofReal (⟪w n, v⟫ ^ 2) ∂(sphereLaw (Vec d))
      ≤ ∫⁻ v, ENNReal.ofReal (Real.exp (logLR (fun j => x j n) n l v T)) ∂(sphereLaw (Vec d)) :=
    fun n => (track_frame hT.le n (ho n)).blind hT l (hwn n) (hwo n)
  have h3 := lintegral_mono (μ := draws (stdGaussian (Vec d))) h2
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h3
  rw [h1]
  exact h3.trans (mass_swap hx hb ho (by omega) l).le

end Blind

end AdaptiveSpike
