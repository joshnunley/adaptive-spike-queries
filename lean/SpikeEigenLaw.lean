import SpikeMeanLaw

/-! # Theorem 2, overlaps with the leading eigenline -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

section Rotation

variable (O : Vec d ≃ₗᵢ[ℝ] Vec d)

lemma wave_rot (Y : Flat d) (j : ℕ) (u : Vec d) :
    wave (actL (rot O Y)) j (O u) = O (wave (actL Y) j u) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => rfl
    | 1 => exact act_rot O Y u
    | k + 2 =>
      rw [wave_step, wave_step, ih (k + 1) (by omega), ih k (by omega), map_sub]
      congr 1
      exact act_rot O Y _

lemma core_rot (l : ℝ) (T : ℕ) (Y : Flat d) (u : Vec d) : core l T (rot O Y) (O u) = O (core l T Y u) := by
  rw [core, core, ← unitize_rot, linear, linear, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wave_rot, map_smul]

lemma leading_rot (Y : Flat d) (e : Vec d) : Leading (rot O Y) (O e) ↔ Leading Y e := by
  have h1 : ∀ u, ⟪O u, actL (rot O Y) (O u)⟫ = ⟪u, actL Y u⟫ := fun u => by
    have : actL (rot O Y) (O u) = O (actL Y u) := act_rot O Y u
    rw [this, O.inner_map_map]
  unfold Leading
  rw [O.norm_map, h1]
  refine and_congr_right fun _ => ⟨fun h u => ?_, fun h u => ?_⟩
  · have h2 := h (O u)
    rwa [h1, O.norm_map] at h2
  · obtain ⟨w, rfl⟩ := O.surjective u
    rw [h1, O.norm_map]; exact h w

lemma leadOv_rot (Y : Flat d) (q : Vec d) : leadOv (rot O Y) (O q) = leadOv Y q := by
  unfold leadOv
  congr 1
  ext r
  constructor
  · rintro ⟨e, he, hr⟩
    obtain ⟨w, rfl⟩ := O.surjective e
    exact ⟨w, (leading_rot O Y w).1 he, by rw [hr, O.inner_map_map]⟩
  · rintro ⟨e, he, hr⟩
    exact ⟨O e, (leading_rot O Y e).2 he, by rw [hr, O.inner_map_map]⟩

end Rotation

lemma leadOv_zero (hd : 0 < d) (Y : Flat d) : leadOv Y 0 = 0 := by
  obtain ⟨e, -, h, -⟩ := leadOv_spec hd Y 0
  rw [h, inner_zero_left]; norm_num

/-- The linear estimate has a large overlap with the leading eigenline. -/
def leadSet (l : ℝ) (T : ℕ) (v : Vec d) (η : ℝ) : Set (Vec d × Flat d) :=
  {p | η < leadOv (p.2 + l • tens v v) (core l T (p.2 + l • tens v v) p.1)}

lemma measurable_leadSet (hd : 0 < d) (l : ℝ) (T : ℕ) (v : Vec d) (η : ℝ) : MeasurableSet (leadSet l T v η) := by
  have h0 : Measurable fun p : Vec d × Flat d => p.2 + l • tens v v := measurable_snd.add_const _
  have h1 : Measurable fun p : Vec d × Flat d => core l T (p.2 + l • tens v v) p.1 :=
    Measurable.comp (g := fun p : Vec d × Flat d => core l T p.2 p.1)
      (f := fun p : Vec d × Flat d => (p.1, p.2 + l • tens v v)) (measurable_core l T) (measurable_fst.prodMk h0)
  exact measurableSet_lt measurable_const (Measurable.comp (g := fun p : Flat d × Vec d => leadOv p.1 p.2)
    (f := fun p : Vec d × Flat d => (p.2 + l • tens v v, core l T (p.2 + l • tens v v) p.1))
    (measurable_leadOv hd) (h0.prodMk h1))

/-- The probability that the linear estimate has a large overlap with the leading eigenline. -/
noncomputable def leadCore (l : ℝ) (T : ℕ) (v : Vec d) (η : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, goeFlat d {W | (u, W) ∈ leadSet l T v η} ∂(sphereLaw (Vec d))

lemma leadCore_rot (hd : 0 < d) (O : Vec d ≃ₗᵢ[ℝ] Vec d) (l : ℝ) (T : ℕ) (v : Vec d) (η : ℝ) :
    leadCore l T (O v) η = leadCore l T v η := by
  have mS := measurable_leadSet hd l T (O v) η
  have mG : Measurable fun u : Vec d => goeFlat d {W | (u, W) ∈ leadSet l T (O v) η} :=
    measurable_measure_prodMk_left mS
  rw [leadCore, ← lintegral_sphere_rot O _ mG]
  refine lintegral_congr fun u => ?_
  have m1 : MeasurableSet {W : Flat d | (O u, W) ∈ leadSet l T (O v) η} :=
    mS.preimage (measurable_const.prodMk measurable_id)
  have h1 : goeFlat d {W | (O u, W) ∈ leadSet l T (O v) η}
      = goeFlat d (rot O ⁻¹' {W | (O u, W) ∈ leadSet l T (O v) η}) := by
    rw [← Measure.map_apply (measurable_rot O) m1, goe_rot]
  rw [h1]
  congr 1
  ext W
  change η < leadOv (rot O W + l • tens (O v) (O v)) (core l T (rot O W + l • tens (O v) (O v)) (O u)) ↔
    η < leadOv (W + l • tens v v) (core l T (W + l • tens v v) u)
  rw [← rot_spike, core_rot, leadOv_rot]

lemma leadCore_average (hd : 0 < d) (l : ℝ) (T : ℕ) {v : Vec d} (hv : ‖v‖ = 1) (η : ℝ) :
    ∫⁻ w, leadCore l T w η ∂(sphereLaw (Vec d)) = leadCore l T v η := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  have h1 : ∀ᵐ w ∂(sphereLaw (Vec d)), leadCore l T w η = leadCore l T v η := by
    filter_upwards [sphereLaw_norm (E := Vec d)] with w hw
    obtain ⟨O, rfl⟩ := exists_rotation (hv.trans hw.symm)
    exact leadCore_rot hd O l T v η
  rw [lintegral_congr_ae h1]; simp

namespace Estimate

variable {A : Algorithm d} (q : Estimate A)

/-- The probability that the squared overlap with the leading eigenline of the spiked matrix is larger than `η`. -/
noncomputable def leadExceed (T : ℕ) (l : ℝ) (v : Vec d) (η : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, goeFlat d {W | η < leadOv (W + l • tens v v) (q.out ω (A.replies T (W + l • tens v v) ω))} ∂A.ρ

/-- The mean squared overlap with the leading eigenline of the spiked matrix. -/
noncomputable def leadOverlap (T : ℕ) (l : ℝ) (v : Vec d) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ W, ENNReal.ofReal (leadOv (W + l • tens v v) (q.out ω (A.replies T (W + l • tens v v) ω)))
    ∂(goeFlat d) ∂A.ρ

lemma leadExceed_trial (hd : 0 < d) (μ : Measure (Vec d)) [SFinite μ] (T : ℕ) (l η : ℝ) :
    ∫⁻ v, q.leadExceed T l v η ∂μ = trial μ A {p | η < q.lead T l p} :=
  (trial_apply μ (measurableSet_lt measurable_const (q.measurable_lead hd T l))).symm

lemma leadOverlap_trial (hd : 0 < d) (μ : Measure (Vec d)) [SFinite μ] (T : ℕ) (l : ℝ) :
    ∫⁻ v, q.leadOverlap T l v ∂μ = ∫⁻ p, ENNReal.ofReal (q.lead T l p) ∂(trial μ A) :=
  (trial_integral μ (q.measurable_lead hd T l).ennreal_ofReal).symm

end Estimate

lemma leadCore_le (hd : 0 < d) (l : ℝ) {T T' : ℕ} (hT : T ≤ T') (v : Vec d) {η : ℝ} (hη : 0 < η) :
    leadCore l T v η ≤ (chebEst hd l T).leadExceed T' l v η := by
  refine lintegral_mono fun u => measure_mono fun W hW => ?_
  have hW : η < leadOv (W + l • tens v v) (core l T (W + l • tens v v) u) := hW
  have h0 : core l T (W + l • tens v v) u ≠ 0 := fun h0 => by
    rw [h0, leadOv_zero hd] at hW; linarith
  change η < leadOv (W + l • tens v v) ((chebEst hd l T).out u ((chebAlg d).replies T' (W + l • tens v v) u))
  rw [core_eq hd l hT _ u h0]; exact hW

/-- A large overlap with the spike gives a large overlap with the leading eigenline, on average. -/
lemma core_transfer {l δ ε : ℝ} (hd : 0 < d) (hl : 1 < l) (hδ : 0 < δ)
    (h : ∀ Q : Flat d → Vec d, Measurable Q → (∀ Y, ‖Q Y‖ = 1) →
      ∫⁻ v, goeFlat d {W | δ < slip l v (W + l • tens v v) (Q (W + l • tens v v))} ∂(sphereLaw (Vec d))
        ≤ ENNReal.ofReal ε) (T : ℕ) {η : ℝ} (hη : 0 < η) :
    ∫⁻ v, coreExceed l T v (top l * η + δ) ∂(sphereLaw (Vec d))
      ≤ ∫⁻ v, leadCore l T v η ∂(sphereLaw (Vec d)) + ENNReal.ofReal ε := by
  have hR := top_pos (show 1 < l ^ 2 by nlinarith)
  set q := chebEst hd l T with hq
  set S := {p | δ < |q.score T l p - top l * q.lead T l p|} with hS
  have mS : MeasurableSet S := by
    have m1 : Measurable fun p => q.score T l p - top l * q.lead T l p :=
      (q.measurable_score T l).sub ((q.measurable_lead hd T l).const_mul _)
    exact measurableSet_lt measurable_const m1.abs
  have mF : Measurable fun p : Vec d × (chebAlg d).Ω => goeFlat d {W | (p, W) ∈ S} := measurable_measure_prodMk_left mS
  have h1 : ∀ v u : Vec d, goeFlat d {W | (u, W) ∈ hitSet l T v (top l * η + δ)}
      ≤ goeFlat d {W | (u, W) ∈ leadSet l T v η} + goeFlat d {W | ((v, u), W) ∈ S} := fun v u => by
    refine (measure_mono fun W hW => ?_).trans (measure_union_le _ _)
    have hW : top l * η + δ < ⟪core l T (W + l • tens v v) u, v⟫ ^ 2 := hW
    have h0 : core l T (W + l • tens v v) u ≠ 0 := fun h0 => by
      rw [h0, inner_zero_left] at hW
      have : 0 < top l * η := by positivity
      norm_num at hW; linarith
    have e1 : q.guess T l ((v, u), W) = core l T (W + l • tens v v) u := core_eq hd l le_rfl _ u h0
    by_cases hs : ((v, u), W) ∈ S
    · exact Or.inr hs
    · left
      have hs : |q.score T l ((v, u), W) - top l * q.lead T l ((v, u), W)| ≤ δ := not_lt.1 hs
      have e2 : q.score T l ((v, u), W) = ⟪core l T (W + l • tens v v) u, v⟫ ^ 2 := by rw [← e1]; rfl
      have e3 : q.lead T l ((v, u), W) = leadOv (W + l • tens v v) (core l T (W + l • tens v v) u) := by
        rw [← e1]; rfl
      rw [e2, e3] at hs
      have hs := (abs_le.1 hs).2
      change η < leadOv (W + l • tens v v) (core l T (W + l • tens v v) u)
      exact lt_of_mul_lt_mul_left (by linarith) hR.le
  have h2 := q.lead_trial hd h T
  rw [Estimate.trial_apply _ mS] at h2
  have m2 : ∀ v : Vec d, Measurable fun u : Vec d => goeFlat d {W | ((v, u), W) ∈ S} := fun v =>
    mF.comp (measurable_const.prodMk measurable_id)
  have m3 : Measurable fun v : Vec d => ∫⁻ u, goeFlat d {W | ((v, u), W) ∈ S} ∂(sphereLaw (Vec d)) :=
    Measurable.lintegral_prod_right' (ν := sphereLaw (Vec d))
      (f := fun p : Vec d × Vec d => goeFlat d {W | (p, W) ∈ S}) mF
  calc _ ≤ ∫⁻ v, (leadCore l T v η + ∫⁻ u, goeFlat d {W | ((v, u), W) ∈ S} ∂(sphereLaw (Vec d))) ∂(sphereLaw (Vec d)) := by
        refine lintegral_mono fun v => ?_
        rw [leadCore, ← lintegral_add_right _ (m2 v)]
        exact lintegral_mono (h1 v)
    _ = _ := lintegral_add_right _ m3
    _ ≤ _ := add_le_add le_rfl h2

end AdaptiveSpike
