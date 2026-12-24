import SpikeLanczos

/-! # Rotation invariance of the Lanczos algorithm -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

variable {d : ℕ}

lemma sand_adjoint' (P Q : Vec d →ₗ[ℝ] Vec d) (hP : ∀ y z, ⟪P y, z⟫ = ⟪y, Q z⟫) (L M : Flat d) :
    ⟪L, sand P M⟫ = ⟪sand Q L, M⟫ := by
  have h : sand Q L = ∑ i, ∑ j, L (i, j) • tens (P (stdv i)) (P (stdv j)) := by
    refine flat_ext fun y z => ?_
    rw [tens_sand, tens_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, inner_tens, real_inner_comm, hP, inner_stdv, real_inner_comm, hP,
      inner_stdv]; ring
  conv_lhs => rw [flat_expand L]
  rw [h, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_left, tens_sand]

/-- The rotated matrix `O M Oᵀ`. -/
noncomputable def rot (O : Vec d ≃ₗᵢ[ℝ] Vec d) (M : Flat d) : Flat d :=
  sand O.symm.toLinearEquiv.toLinearMap M

section Rot

variable (O : Vec d ≃ₗᵢ[ℝ] Vec d)

lemma tens_rot (y z : Vec d) (M : Flat d) : ⟪tens y z, rot O M⟫ = ⟪tens (O.symm y) (O.symm z), M⟫ :=
  tens_sand _ _ _ _

@[fun_prop]
lemma measurable_rot : Measurable (rot O) := measurable_sand _

lemma inner_symm_rot (y z : Vec d) : ⟪O.symm y, z⟫ = ⟪y, O z⟫ := by
  rw [← O.inner_map_map (O.symm y) z, O.apply_symm_apply]

lemma rot_symm_rot (M : Flat d) : rot O.symm (rot O M) = M :=
  flat_ext fun y z => by
    rw [tens_rot, tens_rot, LinearIsometryEquiv.symm_symm, O.symm_apply_apply, O.symm_apply_apply]

lemma rot_adjoint (L M : Flat d) : ⟪L, rot O M⟫ = ⟪rot O.symm L, M⟫ :=
  sand_adjoint' _ _ (fun y z => by exact inner_symm_rot O y z) L M

/-- Rotation of matrices is an isometry. -/
noncomputable def rotIso : Flat d ≃ₗᵢ[ℝ] Flat d where
  toFun := rot O
  invFun := rot O.symm
  left_inv M := rot_symm_rot O M
  right_inv M := rot_symm_rot O.symm M
  map_add' := sand_add _
  map_smul' := sand_smul _
  norm_map' M := by
    change ‖rot O M‖ = ‖M‖
    have h : ‖rot O M‖ ^ 2 = ‖M‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, rot_adjoint, rot_symm_rot]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma rot_symm (Z : Flat d) : rot O (symm Z) = symm (rot O Z) :=
  flat_ext fun y z => by rw [tens_rot, tens_symm, tens_symm, tens_rot, tens_rot]

/-- The Gaussian orthogonal ensemble is invariant under rotations. -/
theorem goe_rot : (goeFlat d).map (rot O) = goeFlat d := by
  have h : rot O ∘ symm = symm ∘ (rotIso O : Flat d → Flat d) := funext fun Z => rot_symm O Z
  rw [goeFlat, Measure.map_map (measurable_rot O) measurable_symm, h,
    ← Measure.map_map measurable_symm (rotIso O).continuous.measurable, stdGaussian_map]

lemma act_rot (M : Flat d) (x : Vec d) : act (rot O M) (O x) = O (act M x) :=
  vec_ext fun z => by rw [inner_act, tens_rot, O.symm_apply_apply, ← inner_act, inner_symm_rot]

lemma rot_spike (W : Flat d) (l : ℝ) (v : Vec d) :
    rot O (W + l • tens v v) = rot O W + l • tens (O v) (O v) :=
  flat_ext fun y z => by
    rw [tens_rot, inner_add_right, inner_add_right, tens_rot, inner_smul_right, inner_smul_right,
      inner_tens, inner_tens, inner_symm_rot, inner_symm_rot]

lemma resid_rot (x : ℕ → Vec d) (k : ℕ) (a : Vec d) :
    resid (fun i => O (x i)) k (O a) = O (resid x k a) := by
  rw [resid_apply, resid_apply, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [O.inner_map_map, map_smul]

lemma unitize_rot (a : Vec d) : unitize (O a) = O (unitize a) := by
  rw [unitize, unitize, O.norm_map, map_smul]

lemma lan_rot (u : Vec d) (r : ℕ → Vec d) (j : ℕ) :
    lan (O u) j (fun i => O (r i)) = O (lan u j r) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [lan_zero, lan_zero]
    | succ j => rw [lan_succ, lan_succ, resid_congr fun i hi => ih i hi, resid_rot, unitize_rot]

lemma run_rot (u : Vec d) (M : Flat d) (T : ℕ) :
    run (lan (O u)) (rot O M) T = fun i => O (run (lan u) M T i) := by
  induction T with
  | zero => funext i; simp [run]
  | succ T ih =>
    funext i
    rw [run, run, ih]
    by_cases h : i = T
    · subst h
      rw [Function.update_self, Function.update_self, lan_rot, act_rot]
    · rw [Function.update_of_ne h, Function.update_of_ne h]

lemma lanStat_rot (l : ℝ) (K T : ℕ) (u : Vec d) (r : ℕ → Vec d) :
    lanStat l K T (O u) (fun i => O (r i)) = lanStat l K T u r := by
  have h1 : lanA (O u) (fun i => O (r i)) = lanA u r := by
    funext j; rw [lanA, lanA, lan_rot, O.inner_map_map]
  have h2 : lanY (O u) (fun i => O (r i)) = lanY u r := by
    funext j
    rw [lanY, lanY]
    simp only [lan_rot]
    rw [resid_rot, O.norm_map]
  rw [lanStat, lanStat, h1, h2]

end Rot

lemma measurable_lanStat (l : ℝ) (K T : ℕ) :
    Measurable fun p : Vec d × (ℕ → Vec d) => lanStat l K T p.1 p.2 := by
  have m2 : ∀ j, Measurable fun p : Vec d × (ℕ → Vec d) => p.2 j := fun j => by fun_prop
  have h1 : ∀ j, Measurable fun p : Vec d × (ℕ → Vec d) => lanA p.1 p.2 j := fun j => by
    have h3 : Measurable fun p : Vec d × (ℕ → Vec d) => ⟪lan p.1 j p.2, p.2 j⟫ :=
      Measurable.inner (𝕜 := ℝ) (measurable_lan j) (m2 j)
    unfold lanA
    exact h3.const_mul _
  have h2 : ∀ j, Measurable fun p : Vec d × (ℕ → Vec d) => lanY p.1 p.2 j := fun j => by
    have h3 : Measurable fun p : Vec d × (ℕ → Vec d) => resid (fun i => lan p.1 i p.2) (j + 1) (p.2 j) :=
      Measurable.resid' (measurable_pi_iff.2 fun i => measurable_lan i) (m2 j) (j + 1)
    unfold lanY
    exact (measurable_tau _).comp (h3.norm.const_mul _)
  unfold lanStat kscore
  fun_prop

/-- The statistic of the Lanczos algorithm on a matrix. -/
noncomputable def lanOut (l : ℝ) (K T : ℕ) (u : Vec d) (M : Flat d) : ℝ :=
  lanStat l K T u (run (lan u) M T)

lemma measurable_lanOut (l : ℝ) (K T : ℕ) :
    Measurable fun p : Vec d × Flat d => lanOut l K T p.1 p.2 := by
  have h1 := measurable_run (α := Vec d) (q := fun j u r => lan u j r) (fun j => measurable_lan j) T
  exact Measurable.comp (g := fun p : Vec d × (ℕ → Vec d) => lanStat l K T p.1 p.2)
    (f := fun p : Vec d × Flat d => (p.1, run (lan p.1) p.2 T)) (measurable_lanStat l K T)
    (measurable_fst.prodMk h1)

lemma lanOut_rot (O : Vec d ≃ₗᵢ[ℝ] Vec d) (l : ℝ) (K T : ℕ) (u : Vec d) (M : Flat d) :
    lanOut l K T (O u) (rot O M) = lanOut l K T u M := by
  rw [lanOut, lanOut, run_rot, lanStat_rot]

attribute [irreducible] lanOut

lemma exists_rotation {v w : Vec d} (h : ‖v‖ = ‖w‖) : ∃ O : Vec d ≃ₗᵢ[ℝ] Vec d, O v = w :=
  ⟨(Submodule.span ℝ {v - w})ᗮ.reflection, Submodule.reflection_sub h⟩

lemma lintegral_sphere_rot (O : Vec d ≃ₗᵢ[ℝ] Vec d) (G : Vec d → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ u, G (O u) ∂(sphereLaw (Vec d)) = ∫⁻ u, G u ∂(sphereLaw (Vec d)) := by
  have h := lintegral_map (μ := sphereLaw (Vec d)) hG O.continuous.measurable
  rw [sphereLaw_map O] at h
  exact h.symm

lemma lintegral_goe_rot (O : Vec d ≃ₗᵢ[ℝ] Vec d) (G : Flat d → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ W, G (rot O W) ∂(goeFlat d) = ∫⁻ W, G W ∂(goeFlat d) := by
  have h := lintegral_map (μ := goeFlat d) hG (measurable_rot O)
  rw [goe_rot O] at h
  exact h.symm

lemma measurable_lanSpike (l g : ℝ) (K T : ℕ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    Measurable fun p : (Vec d × Vec d) × Flat d =>
      F (lanOut g K T p.1.1 (p.2 + l • tens p.1.2 p.1.2)) := by
  have mt : Measurable fun p : (Vec d × Vec d) × Flat d => tens p.1.2 p.1.2 :=
    Measurable.tens' (by fun_prop) (by fun_prop)
  have mf : Measurable fun p : (Vec d × Vec d) × Flat d => (p.1.1, p.2 + l • tens p.1.2 p.1.2) := by
    fun_prop
  have h1 : Measurable fun p : (Vec d × Vec d) × Flat d =>
      lanOut g K T p.1.1 (p.2 + l • tens p.1.2 p.1.2) :=
    Measurable.comp (g := fun p : Vec d × Flat d => lanOut g K T p.1 p.2)
      (f := fun p : (Vec d × Vec d) × Flat d => (p.1.1, p.2 + l • tens p.1.2 p.1.2))
      (measurable_lanOut g K T) mf
  exact Measurable.comp (g := F) (f := fun p : (Vec d × Vec d) × Flat d =>
    lanOut g K T p.1.1 (p.2 + l • tens p.1.2 p.1.2)) hF h1

/-- The power of a statistic of the output, for a start `u` and a spike `v` of strength `l`. The statistic is
tuned to the strength `g`. -/
noncomputable def lanPow (l g : ℝ) (K T : ℕ) (F : ℝ → ℝ≥0∞) (u v : Vec d) : ℝ≥0∞ :=
  ∫⁻ W, F (lanOut g K T u (W + l • tens v v)) ∂(goeFlat d)

lemma measurable_lanPow (l g : ℝ) (K T : ℕ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    Measurable fun p : Vec d × Vec d => lanPow l g K T F p.1 p.2 :=
  Measurable.lintegral_prod_right' (measurable_lanSpike l g K T F hF)

lemma lanPow_rot (O : Vec d ≃ₗᵢ[ℝ] Vec d) (l g : ℝ) (K T : ℕ) (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    (u v : Vec d) : lanPow l g K T F (O u) (O v) = lanPow l g K T F u v := by
  have h := lintegral_goe_rot O (fun W => F (lanOut g K T (O u) (W + l • tens (O v) (O v))))
    (Measurable.comp (g := fun p : (Vec d × Vec d) × Flat d =>
      F (lanOut g K T p.1.1 (p.2 + l • tens p.1.2 p.1.2))) (f := fun W => ((O u, O v), W))
      (measurable_lanSpike l g K T F hF) (by fun_prop))
  rw [lanPow, ← h, lanPow]
  refine lintegral_congr fun W => ?_
  rw [← rot_spike, lanOut_rot]

/-- The law of the output with a uniform start does not depend on the spike. -/
theorem lan_const (l g : ℝ) (K T : ℕ) {v w : Vec d} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ u, lanPow l g K T F u v ∂(sphereLaw (Vec d)) = ∫⁻ u, lanPow l g K T F u w ∂(sphereLaw (Vec d)) := by
  obtain ⟨O, rfl⟩ := exists_rotation (hv.trans hw.symm)
  rw [← lintegral_sphere_rot O (fun u => lanPow l g K T F u (O v))
    (Measurable.comp (g := fun p : Vec d × Vec d => lanPow l g K T F p.1 p.2) (f := fun u => (u, O v))
      (measurable_lanPow l g K T F hF) (by fun_prop))]
  exact lintegral_congr fun u => (lanPow_rot O l g K T F hF u v).symm

/-- With a uniform start, every spike gives the average over uniform spikes. -/
theorem lan_average (hd : 0 < d) (l g : ℝ) (K T : ℕ) {v : Vec d} (hv : ‖v‖ = 1) (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ u, lanPow l g K T F u v ∂(sphereLaw (Vec d))
      = ∫⁻ u, ∫⁻ w, lanPow l g K T F u w ∂(sphereLaw (Vec d)) ∂(sphereLaw (Vec d)) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  have mI := measurable_lanPow (d := d) l g K T F hF
  have h1 : ∀ᵐ w ∂(sphereLaw (Vec d)), ∫⁻ u, lanPow l g K T F u w ∂(sphereLaw (Vec d))
      = ∫⁻ u, lanPow l g K T F u v ∂(sphereLaw (Vec d)) := by
    filter_upwards [sphereLaw_norm (E := Vec d)] with w hw
    exact lan_const l g K T hw hv F hF
  have h2 := lintegral_lintegral_swap (μ := sphereLaw (Vec d)) (ν := sphereLaw (Vec d))
    (f := fun u w => lanPow l g K T F u w) mI.aemeasurable
  rw [h2, lintegral_congr_ae h1]; simp

end AdaptiveSpike
