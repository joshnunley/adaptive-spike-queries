import SpikeHigh

/-! # The squared overlap with the leading eigenline is measurable -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

lemma continuous_act : Continuous fun p : Flat d × Vec d => act p.1 p.2 := by
  unfold act
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fun_prop)

lemma exists_leading (hd : 0 < d) (Y : Flat d) : ∃ e, Leading Y e := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  have hc : Continuous fun e : Vec d => ⟪e, act Y e⟫ :=
    continuous_id.inner (continuous_act.comp (continuous_const.prodMk continuous_id))
  obtain ⟨e, he, hmax⟩ := (isCompact_sphere (0 : Vec d) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hc.continuousOn
  have he1 : ‖e‖ = 1 := by simpa using he
  refine ⟨e, he1, fun u => ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    have h1 : ⟪unitize u, act Y (unitize u)⟫ ≤ ⟪e, act Y e⟫ :=
      hmax (show unitize u ∈ Metric.sphere (0 : Vec d) 1 by simpa using norm_unitize hu)
    have h2 : ⟪unitize u, act Y (unitize u)⟫ = ⟪u, act Y u⟫ / ‖u‖ ^ 2 := by
      rw [unitize, act_smul, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]; field_simp
    rw [h2, div_le_iff₀ (by positivity)] at h1
    exact h1

lemma isClosed_leading (Y : Flat d) : IsClosed {e | Leading Y e} := by
  have hc : Continuous fun e : Vec d => ⟪e, act Y e⟫ :=
    continuous_id.inner (continuous_act.comp (continuous_const.prodMk continuous_id))
  have e1 : {e | Leading Y e} = {e | ‖e‖ = 1} ∩ ⋂ u, {e | ⟪u, act Y u⟫ ≤ ⟪e, act Y e⟫ * ‖u‖ ^ 2} := by
    ext e
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rfl
  rw [e1]
  exact (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_iInter fun u => isClosed_le continuous_const (hc.mul continuous_const))

/-- The supremum in the squared overlap with the leading eigenline is attained. -/
lemma leadOv_spec (hd : 0 < d) (Y : Flat d) (q : Vec d) :
    ∃ e, Leading Y e ∧ leadOv Y q = ⟪q, e⟫ ^ 2 ∧ ∀ e', Leading Y e' → ⟪q, e'⟫ ^ 2 ≤ leadOv Y q := by
  have h1 : IsCompact {e | Leading Y e} :=
    (isCompact_sphere (0 : Vec d) 1).of_isClosed_subset (isClosed_leading Y) fun e he => by simpa using he.1
  obtain ⟨e, he, hmax⟩ := h1.exists_isMaxOn (exists_leading hd Y)
    (show ContinuousOn (fun e : Vec d => ⟪q, e⟫ ^ 2) _ from
      ((continuous_const.inner continuous_id).pow 2).continuousOn)
  have h2 : leadOv Y q = ⟪q, e⟫ ^ 2 := by
    refine IsGreatest.csSup_eq ⟨⟨e, he, rfl⟩, ?_⟩
    rintro r ⟨e', he', rfl⟩
    exact hmax he'
  exact ⟨e, he, h2, fun e' he' => by rw [h2]; exact hmax he'⟩

lemma leadOv_nonneg (hd : 0 < d) (Y : Flat d) (q : Vec d) : 0 ≤ leadOv Y q := by
  obtain ⟨e, -, h, -⟩ := leadOv_spec hd Y q
  rw [h]; positivity

lemma leadOv_le_one (hd : 0 < d) (Y : Flat d) {q : Vec d} (hq : ‖q‖ = 1) : leadOv Y q ≤ 1 := by
  obtain ⟨e, he, h, -⟩ := leadOv_spec hd Y q
  have h1 := abs_real_inner_le_norm q e
  rw [hq, he.1, one_mul] at h1
  rw [h, ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1

lemma measurable_leadOv (hd : 0 < d) : Measurable fun p : Flat d × Vec d => leadOv p.1 p.2 := by
  refine measurable_of_Ici fun c => ?_
  set C : Set (Metric.sphere (0 : Vec d) 1 × (Flat d × Vec d)) :=
    {x | (∀ u, ⟪u, act x.2.1 u⟫ ≤ ⟪(x.1 : Vec d), act x.2.1 x.1⟫ * ‖u‖ ^ 2) ∧ c ≤ ⟪x.2.2, (x.1 : Vec d)⟫ ^ 2} with hC
  have c1 : Continuous fun x : Metric.sphere (0 : Vec d) 1 × (Flat d × Vec d) => (x.1 : Vec d) :=
    continuous_subtype_val.comp continuous_fst
  have c2 : Continuous fun x : Metric.sphere (0 : Vec d) 1 × (Flat d × Vec d) => x.2.1 :=
    continuous_fst.comp continuous_snd
  have c3 : Continuous fun x : Metric.sphere (0 : Vec d) 1 × (Flat d × Vec d) => x.2.2 :=
    continuous_snd.comp continuous_snd
  have hCc : IsClosed C := by
    have e1 : C = (⋂ u : Vec d, {x | ⟪u, act x.2.1 u⟫ ≤ ⟪(x.1 : Vec d), act x.2.1 x.1⟫ * ‖u‖ ^ 2})
        ∩ {x | c ≤ ⟪x.2.2, (x.1 : Vec d)⟫ ^ 2} := by
      ext x; simp only [hC, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [e1]
    refine (isClosed_iInter fun u => isClosed_le ?_ ?_).inter (isClosed_le continuous_const ((c3.inner c1).pow 2))
    · exact continuous_const.inner ((continuous_act_right u).comp c2)
    · exact (c1.inner (continuous_act.comp (c2.prodMk c1))).mul continuous_const
  have e2 : (fun p : Flat d × Vec d => leadOv p.1 p.2) ⁻¹' Ici c = Prod.snd '' C := by
    ext ⟨Y, q⟩
    constructor
    · intro h
      obtain ⟨e, he, h1, -⟩ := leadOv_spec hd Y q
      have h : c ≤ leadOv Y q := h
      exact ⟨(⟨e, by simpa using he.1⟩, (Y, q)), ⟨he.2, by rw [← h1]; exact h⟩, rfl⟩
    · rintro ⟨⟨e, Y', q'⟩, ⟨h1, h2⟩, h3⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h3
      obtain ⟨-, -, -, h4⟩ := leadOv_spec hd Y' q'
      exact h2.trans (h4 e ⟨by simp, h1⟩)
  rw [e2]
  exact (isClosedMap_snd_of_compactSpace C hCc).measurableSet

end AdaptiveSpike
