import SpikeModel

/-! # Exposing the Gaussian orthogonal ensemble along adaptive orthonormal directions -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- A measurable rule that chooses orthonormal directions from the earlier replies. -/
structure Exposure (X : ℕ → (ℕ → Vec d) → Vec d) : Prop where
  meas : ∀ j, Measurable (X j)
  causal : ∀ j, Before j (X j)
  ortho : ∀ r, Ortho (fun j => X j r) d

lemma exposure_dir {q : ℕ → (ℕ → Vec d) → Vec d} (hq : ∀ j, Measurable (q j)) :
    Exposure (dir q) where
  meas j := by
    have h := measurable_dir (α := Unit) (q := fun j _ => q j)
      (fun j => (hq j).comp measurable_snd) j
    exact Measurable.comp (g := fun p : Unit × (ℕ → Vec d) => dir q j p.2) (f := fun r => ((), r))
      h (measurable_const.prodMk measurable_id)
  causal := dir_before q
  ortho := dir_ortho q

/-- The reply at date `j`: known coordinates from earlier replies and a fresh Gaussian column. -/
noncomputable def reply (X : ℕ → (ℕ → Vec d) → Vec d) (j : ℕ) (r : ℕ → Vec d) (z : Vec d) : Vec d :=
  ∑ i ∈ Finset.range j, ⟪r i, X j r⟫ • X i r + column (resid (fun i => X i r) j) (X j r) z

/-- The replies generated from fresh Gaussian columns. -/
noncomputable def simR (X : ℕ → (ℕ → Vec d) → Vec d) (n : ℕ → Vec d) : ℕ → ℕ → Vec d
  | 0 => fun _ => 0
  | j + 1 => Function.update (simR X n j) j (reply X j (simR X n j) (n j))

/-- The part of the matrix that is determined by the first `T` replies. -/
noncomputable def known (X : ℕ → (ℕ → Vec d) → Vec d) (T : ℕ) (r : ℕ → Vec d) : Flat d :=
  ∑ i ∈ Finset.range T, outer (X i r) (resid (fun i => X i r) i (r i))

section Algebra

lemma act_mat_add (M N : Flat d) (x : Vec d) : act (M + N) x = act M x + act N x :=
  vec_ext fun z => by simp only [inner_add_right, inner_act]

lemma act_mat_zero (x : Vec d) : act (0 : Flat d) x = 0 :=
  vec_ext fun z => by simp only [inner_act, inner_zero_right]

lemma act_mat_sum {ι : Type*} (s : Finset ι) (M : ι → Flat d) (x : Vec d) :
    act (∑ i ∈ s, M i) x = ∑ i ∈ s, act (M i) x := by
  induction s using Finset.cons_induction with
  | empty => simp [act_mat_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, act_mat_add, ih]

lemma act_outer (x y z : Vec d) :
    act (outer x y) z = ⟪y, z⟫ • x + ⟪x, z⟫ • y - (⟪x, y⟫ * ⟪x, z⟫) • x := by
  refine vec_ext fun w => ?_
  simp only [inner_act, outer, inner_add_right, inner_sub_right, inner_smul_right, inner_tens]
  rw [real_inner_comm y z, real_inner_comm x z]
  ring

lemma sand_id (M : Flat d) : sand LinearMap.id M = M := flat_ext fun y z => by
  rw [tens_sand]; rfl

lemma act_sand_zero {P : Vec d →ₗ[ℝ] Vec d} {x : Vec d} (h : P x = 0) (M : Flat d) :
    act (sand P M) x = 0 := vec_ext fun w => by
  rw [inner_act, tens_sand, h, tens_zero_right, inner_zero_left, inner_zero_right]

lemma resid_id (f : ℕ → Vec d) : resid f 0 = LinearMap.id := by
  ext1 a; rw [resid_zero]; rfl

variable {f : ℕ → Vec d} {j : ℕ}

lemma resid_column (h : Ortho f j) {x : Vec d} (hx : ∀ i < j, ⟪f i, x⟫ = 0) (z : Vec d) :
    resid f j (column (resid f j) x z) = column (resid f j) x z := by
  rw [column, map_smul, map_add, h.resid_idem, map_smul, resid_of_orth hx]

end Algebra

variable {X : ℕ → (ℕ → Vec d) → Vec d}

lemma Exposure.congr (hX : Exposure X) {j : ℕ} {r r' : ℕ → Vec d} (h : ∀ i < j, r i = r' i) {i : ℕ}
    (hi : i ≤ j) : X i r = X i r' := hX.causal i r r' fun k hk => h k (by omega)

/-- The matrix that is known at date `T` maps the next direction to the known coordinates. -/
lemma act_known (hX : Exposure X) {T : ℕ} (hT : T < d) (r : ℕ → Vec d) :
    act (known X T r) (X T r) = ∑ i ∈ Finset.range T, ⟪r i, X T r⟫ • X i r := by
  rw [known, act_mat_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have ho := hX.ortho r
  have h1 : ⟪X i r, X T r⟫ = 0 := ho.ne (i := i) (j := T) (by omega) hT (by omega)
  have h2 : resid (fun i => X i r) i (X T r) = X T r :=
    resid_of_orth fun k hk => ho.ne (i := k) (j := T) (by omega) hT (by omega)
  rw [act_outer, h1, resid_symm, h2]
  simp

lemma known_succ (hX : Exposure X) {T : ℕ} (hT : T < d) (r : ℕ → Vec d) (z : Vec d) :
    known X (T + 1) (Function.update r T (reply X T r z))
      = known X T r + outer (X T r) (column (resid (fun i => X i r) T) (X T r) z) := by
  have hc : ∀ i ≤ T, X i (Function.update r T (reply X T r z)) = X i r := fun i hi =>
    hX.congr (j := T) (fun k hk => Function.update_of_ne hk.ne _ _) hi
  have hP : ∀ i ≤ T, resid (fun i => X i (Function.update r T (reply X T r z))) i
      = resid (fun i => X i r) i := fun i hi => resid_congr fun k hk => hc k (by omega)
  have ho := hX.ortho r
  rw [known, Finset.sum_range_succ, known, hc T le_rfl, hP T le_rfl, Function.update_self]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [hc i hi.le, hP i hi.le, Function.update_of_ne hi.ne]
  · rw [reply, map_add, map_sum, Finset.sum_eq_zero, zero_add,
      resid_column (ho.mono hT.le) fun i hi => ho.ne (i := i) (j := T) (by omega) hT (by omega)]
    intro i hi
    rw [map_smul, (ho.mono hT.le).resid_mem (i := i) (Finset.mem_range.1 hi), smul_zero]

lemma simR_before (X : ℕ → (ℕ → Vec d) → Vec d) (T : ℕ) : Before T (fun n => simR X n T) := by
  induction T with
  | zero => intro _ _ _; rfl
  | succ T ih =>
    intro n n' hn
    have h := ih n n' fun i hi => hn i (by omega)
    simp only [simR] at h ⊢
    rw [h, hn T (by omega)]

section Measurability

variable {α : Type*} [MeasurableSpace α] {X : ℕ → α → (ℕ → Vec d) → Vec d} {c : α → ℕ → Vec d}

lemma measurable_dirs (hX : ∀ j, Measurable fun p : α × (ℕ → Vec d) => X j p.1 p.2)
    (hc : Measurable c) (j : ℕ) : Measurable fun a => X j a (c a) :=
  Measurable.comp (g := fun p : α × (ℕ → Vec d) => X j p.1 p.2) (f := fun a => (a, c a)) (hX j)
    (measurable_id.prodMk hc)

lemma measurable_reply (hX : ∀ j, Measurable fun p : α × (ℕ → Vec d) => X j p.1 p.2)
    (hc : Measurable c) {z : α → Vec d} (hz : Measurable z) (j : ℕ) :
    Measurable fun a => reply (fun j => X j a) j (c a) (z a) := by
  have h : ∀ i, Measurable fun a => X i a (c a) := measurable_dirs hX hc
  unfold reply
  refine (Finset.measurable_sum _ fun i _ => ?_).add
    (Measurable.columnResid (measurable_pi_lambda _ h) (h j) hz j)
  exact (Measurable.inner (𝕜 := ℝ) ((measurable_pi_iff.1 hc) i) (h j)).smul (h i)

lemma measurable_simR (hX : ∀ j, Measurable fun p : α × (ℕ → Vec d) => X j p.1 p.2)
    (hc : Measurable c) (T : ℕ) : Measurable fun a => simR (fun j => X j a) (c a) T := by
  induction T with
  | zero => exact measurable_const
  | succ T ih =>
    exact Measurable.update' ih (measurable_reply hX ih ((measurable_pi_iff.1 hc) T) T) T

lemma measurable_known (hX : ∀ j, Measurable fun p : α × (ℕ → Vec d) => X j p.1 p.2)
    (hc : Measurable c) (T : ℕ) : Measurable fun a => known (fun j => X j a) T (c a) := by
  have h : ∀ i, Measurable fun a => X i a (c a) := measurable_dirs hX hc
  unfold known
  exact Finset.measurable_sum _ fun i _ => Measurable.outer' (h i)
    (Measurable.resid' (measurable_pi_lambda _ h) ((measurable_pi_iff.1 hc) i) i)

end Measurability

lemma Exposure.meas' {α : Type*} [MeasurableSpace α] (hX : Exposure X) (j : ℕ) :
    Measurable fun p : α × (ℕ → Vec d) => X j p.2 := (hX.meas j).comp measurable_snd

/-- **Exposure.** The replies of the ensemble to adaptive orthonormal directions are generated by
fresh Gaussian columns, and the rest of the matrix is an independent compressed ensemble. -/
theorem goe_expose (hd : 0 < d) (hX : Exposure X) {T : ℕ} (hT : T ≤ d)
    (F : (ℕ → Vec d) × Flat d → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F (run X W T, W) ∂(goeFlat d)
      = ∫⁻ n, ∫⁻ W, F (simR X n T, known X T (simR X n T)
          + sand (resid (fun i => X i (simR X n T)) T) W) ∂(goeFlat d)
          ∂(draws (stdGaussian (Vec d))) := by
  induction T generalizing F with
  | zero =>
    simp only [run, simR, known, Finset.range_zero, Finset.sum_empty, zero_add, resid_id, sand_id,
      lintegral_const, measure_univ, mul_one]
  | succ T ih =>
    have hT' : T < d := by omega
    have mU : Measurable fun p : (ℕ → Vec d) × Flat d =>
        ((Function.update p.1 T (act p.2 (X T p.1)), p.2) : (ℕ → Vec d) × Flat d) :=
      (Measurable.update' measurable_fst (Measurable.act' measurable_snd
        ((hX.meas T).comp measurable_fst)) T).prodMk measurable_snd
    have h1 := ih (by omega) (fun p => F (Function.update p.1 T (act p.2 (X T p.1)), p.2))
      (hF.comp mU)
    simp only [run]
    rw [h1]
    -- one more column
    let G : (ℕ → Vec d) × Vec d → ℝ≥0∞ := fun p => ∫⁻ W,
      F (Function.update p.1 T (reply X T p.1 p.2),
        known X (T + 1) (Function.update p.1 T (reply X T p.1 p.2))
          + sand (resid (fun i => X i (Function.update p.1 T (reply X T p.1 p.2))) (T + 1)) W)
        ∂(goeFlat d)
    have mG : Measurable G := by
      refine Measurable.lintegral_prod_right' (f := fun p : ((ℕ → Vec d) × Vec d) × Flat d =>
        F (Function.update p.1.1 T (reply X T p.1.1 p.1.2),
        known X (T + 1) (Function.update p.1.1 T (reply X T p.1.1 p.1.2))
          + sand (resid (fun i => X i (Function.update p.1.1 T (reply X T p.1.1 p.1.2))) (T + 1))
            p.2)) ?_
      have m0 : Measurable fun p : ((ℕ → Vec d) × Vec d) × Flat d => p.1.1 := by fun_prop
      have m1 : Measurable fun p : ((ℕ → Vec d) × Vec d) × Flat d =>
          Function.update p.1.1 T (reply X T p.1.1 p.1.2) :=
        Measurable.update' m0 (measurable_reply hX.meas' m0 (by fun_prop) T) T
      refine hF.comp (m1.prodMk ((measurable_known hX.meas' m1 (T + 1)).add ?_))
      exact Measurable.sandResid (measurable_pi_lambda _ fun i => (hX.meas i).comp m1)
        measurable_snd (T + 1)
    have mS : Measurable fun n => simR X n T := measurable_simR hX.meas' measurable_id T
    have h2 := lintegral_draws_fresh (stdGaussian (Vec d)) T _ (simR_before X T) mS G mG
    simp only [G] at h2
    refine Eq.trans ?_ h2.symm
    refine lintegral_congr fun n => ?_
    dsimp only
    set r := simR X n T with hr
    have ho := hX.ortho r
    have hx : ‖X T r‖ = 1 := ho.norm (i := T) hT'
    have hort : ∀ i < T, ⟪X i r, X T r⟫ = 0 := fun i hi =>
      ho.ne (i := i) (j := T) (by omega) hT' (by omega)
    have hPx : resid (fun i => X i r) T (X T r) = X T r := resid_of_orth hort
    have hP'x : resid (fun i => X i r) (T + 1) (X T r) = 0 :=
      (ho.mono hT).resid_mem (i := T) (by omega)
    have mΦ : Measurable fun M : Flat d =>
        F (Function.update r T (act (known X T r + M) (X T r)), known X T r + M) := by
      have mk : Measurable fun M : Flat d => known X T r + M := measurable_const.add measurable_id
      exact hF.comp ((Measurable.update' measurable_const
        (Measurable.act' mk measurable_const) T).prodMk mk)
    rw [goe_split hd (resid (fun i => X i r) T) (resid (fun i => X i r) (T + 1)) (X T r) hx
      (resid_symm _ _) (ho.mono hT'.le).resid_idem hPx (resid_succ _ _)
      (fun M => F (Function.update r T (act (known X T r + M) (X T r)), known X T r + M)) mΦ]
    refine lintegral_congr fun z => lintegral_congr fun W => ?_
    have hrep : act (known X T r + (outer (X T r) (column (resid (fun i => X i r) T) (X T r) z)
        + sand (resid (fun i => X i r) (T + 1)) W)) (X T r) = reply X T r z := by
      rw [act_mat_add, act_mat_add, act_known hX hT', act_sand_zero hP'x, act_outer, add_zero,
        reply, real_inner_self_eq_norm_sq, hx, real_inner_comm (X T r)]
      congr 1
      module
    have hres : resid (fun i => X i (Function.update r T (reply X T r z))) (T + 1)
        = resid (fun i => X i r) (T + 1) := resid_congr fun i hi =>
      hX.congr (j := T) (fun k hk => Function.update_of_ne hk.ne _ _) (by omega)
    rw [hrep, known_succ hX hT', hres, add_assoc]

end AdaptiveSpike
