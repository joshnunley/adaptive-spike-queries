import SpikeChi

/-! # An exact normal variable next to the length of the new part of a column -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Set
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

lemma gauss_tail {M : ℝ} (hM : 0 ≤ M) :
    gaussianReal 0 1 {r | M < |r|} ≤ ENNReal.ofReal (2 * Real.exp (-M ^ 2 / 2)) := by
  have m : ∀ t : ℝ, mgf (fun ω => ω) (gaussianReal 0 1) t = Real.exp (t ^ 2 / 2) := fun t => by
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
    simpa using this
  have h1 : (gaussianReal 0 1).real {r | M ≤ id r} ≤ Real.exp (-M ^ 2 / 2) := by
    refine (measure_ge_le_exp_mul_mgf M hM (integrable_exp_mul_gaussianReal M)).trans ?_
    rw [m, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [sq M])
  have h2 : (gaussianReal 0 1).real {r | id r ≤ -M} ≤ Real.exp (-M ^ 2 / 2) := by
    refine (measure_le_le_exp_mul_mgf (-M) (neg_nonpos.2 hM)
      (integrable_exp_mul_gaussianReal (-M))).trans ?_
    rw [m, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [sq M, neg_sq M, sq (-M)])
  have h3 : (gaussianReal 0 1).real {r | M < |r|} ≤ 2 * Real.exp (-M ^ 2 / 2) := by
    calc _ ≤ (gaussianReal 0 1).real ({r | M ≤ id r} ∪ {r | id r ≤ -M}) := by
          refine measureReal_mono fun r hr => ?_
          rcases lt_abs.1 (show M < |r| from hr) with h | h
          · exact Or.inl h.le
          · exact Or.inr (show r ≤ -M by linarith)
      _ ≤ _ := (measureReal_union_le _ _).trans (by linarith)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) {r | M < |r|})]
  exact ENNReal.ofReal_le_ofReal h3

section Law

variable {d k h : ℕ} {f : ℕ → Vec d}

/-- The length of the part orthogonal to `k` directions is the length of a Gaussian vector in the
remaining dimension. -/
theorem resid_length_law (hf : Ortho f k) (hd : d = k + h) :
    (stdGaussian (Vec d)).map (fun z => ‖resid f k z‖) = (stdGaussian (Vec h)).map norm := by
  classical
  set S : Submodule ℝ (Vec d) := Submodule.span ℝ (Set.range fun i : Fin k => f i)
  have hS : finrank ℝ S = k := by
    have ho : Orthonormal ℝ fun i : Fin k => f i := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [hf i i.2 j j.2]
      simp [Fin.ext_iff]
    rw [finrank_span_eq_card ho.linearIndependent, Fintype.card_fin]
  have hK : finrank ℝ Sᗮ = h := by
    have h1 := S.finrank_add_finrank_orthogonal
    rw [hS, finrank_euclideanSpace_fin] at h1
    omega
  have hmem : ∀ z, resid f k z ∈ Sᗮ := fun z => by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hf.inner_resid i.2 z
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hfix : ∀ t : Sᗮ, resid f k (t : Vec d) = t := fun t =>
    resid_of_orth fun i hi => (Submodule.mem_orthogonal _ _).1 t.2 _
      (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  let π : Vec d →ₗ[ℝ] Sᗮ := (resid f k).codRestrict Sᗮ hmem
  have hπc : Continuous π := π.continuous_of_finiteDimensional
  have hπ : (stdGaussian (Vec d)).map π = stdGaussian Sᗮ := by
    have : IsProbabilityMeasure ((stdGaussian (Vec d)).map π) :=
      Measure.isProbabilityMeasure_map hπc.aemeasurable
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_apply, integral_map hπc.aemeasurable (by fun_prop), charFun_stdGaussian]
    have h1 : ∀ z, ⟪π z, t⟫ = ⟪z, (t : Vec d)⟫ := fun z => by
      rw [Submodule.coe_inner]
      change ⟪resid f k z, (t : Vec d)⟫ = _
      rw [resid_symm, hfix]
    simp_rw [h1]
    rw [← charFun_apply, charFun_stdGaussian]
    simp
  let e : Sᗮ ≃ₗᵢ[ℝ] Vec h := ((stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr hK)).repr
  rw [← stdGaussian_map e, ← hπ, Measure.map_map (by fun_prop) hπc.measurable,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext z
  simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]
  rfl

end Law

lemma norm_no_atom {h : ℕ} (hh : 0 < h) (x : ℝ) : (stdGaussian (Vec h)).map norm {x} = 0 := by
  have hE : finrank ℝ (Vec h) = h := finrank_euclideanSpace_fin
  have : Nontrivial (Vec h) := nontrivial_of_finrank_pos (R := ℝ) (by rw [hE]; exact hh)
  obtain ⟨c, _, hF⟩ := radial_law (E := Vec h)
  have hm : Measurable (({x} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_singleton x)
  rw [← lintegral_indicator_one (measurableSet_singleton x),
    lintegral_map hm (by fun_prop), hF _ hm]
  have h1 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (chiWeight (finrank ℝ (Vec h)) r)
      * ({x} : Set ℝ).indicator 1 r = 0 := by
    rw [lintegral_eq_zero_iff (by fun_prop)]
    have h2 : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r ≠ x :=
      ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [h2] with r hr
    simp [hr]
  rw [h1, mul_zero]

/-- The error of the normal approximation to the length in dimension `h`, with cutoff `M`. -/
noncomputable def lenErr (h : ℕ) (M : ℝ) : ℝ := 97 / M ^ 2 + 8 * M ^ 3 / √h

/-- **Coupling of the length.** There is a function of the length that is exactly standard normal and
that is close to the centred length. -/
theorem length_coupling {h : ℕ} (hh : 0 < h) :
    ∃ τ : ℝ → ℝ, Measurable τ ∧ ∀ {d k : ℕ} {f : ℕ → Vec d}, Ortho f k → d = k + h →
      (stdGaussian (Vec d)).map (fun z => τ ‖resid f k z‖) = gaussianReal 0 1 ∧
      ∀ M M' η : ℝ, 1 ≤ M → 2 * M ≤ √h → 0 ≤ M' → 0 < η → η ≤ 1 →
        lenErr h M < η * (Real.exp (-(M' + 1) ^ 2 / 2) / 3) →
        stdGaussian (Vec d) {z | η < |τ ‖resid f k z‖ - √2 * (‖resid f k z‖ - √h)|}
          ≤ ENNReal.ofReal (2 * Real.exp (-M' ^ 2 / 2) + lenErr h M) := by
  have hE : finrank ℝ (Vec h) = h := finrank_euclideanSpace_fin
  set ν := (stdGaussian (Vec h)).map norm with hν
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (by fun_prop)
  set c : ℝ → ℝ := fun r => √2 * (r - √h) with hc
  have hcm : Measurable c := by fun_prop
  have h2 : (0 : ℝ) < √2 := by positivity
  have hinj : Function.Injective c := fun r s hrs => by
    have := mul_left_cancel₀ h2.ne' hrs
    linarith
  set μ := ν.map c with hμ
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hcm.aemeasurable
  have hat : ∀ x, μ {x} = 0 := fun x => by
    rw [hμ, Measure.map_apply hcm (measurableSet_singleton x)]
    refine measure_mono_null (t := {x / √2 + √h}) (fun r hr => ?_) (norm_no_atom hh _)
    have hr : √2 * (r - √h) = x := hr
    rw [mem_singleton_iff, ← hr]; field_simp; ring
  have hg : (gaussianReal (√h) (1 / 2)).map c = gaussianReal 0 1 := by
    have h3 : c = (fun x => √2 * x) ∘ (fun r => r - √h) := rfl
    rw [h3, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
      gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; push_cast; rw [Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨σ, hσm, hσ, hσc⟩ := quantile_coupling μ hat
  refine ⟨fun r => σ (c r), hσm.comp hcm, fun {d k f} hf hd => ?_⟩
  have hlaw := resid_length_law hf hd
  have hrm : Measurable fun z : Vec d => ‖resid f k z‖ :=
    (Measurable.resid' measurable_const measurable_id k).norm
  constructor
  · have h3 : (fun z : Vec d => σ (c ‖resid f k z‖)) = (σ ∘ c) ∘ fun z => ‖resid f k z‖ := rfl
    rw [h3, ← Measure.map_map (hσm.comp hcm) hrm, hlaw, ← Measure.map_map hσm hcm]
    exact hσ
  · intro M M' η hM hMh hM' hη hη1 hε
    have hclose : ∀ A : Set ℝ, MeasurableSet A →
        |μ.real A - (gaussianReal 0 1).real A| ≤ lenErr h M := fun A hA => by
      rw [← hg, hμ, map_measureReal_apply hcm hA, map_measureReal_apply hcm hA]
      exact chi_normal hh hE hM hMh (hcm hA)
    have h4 := hσc (lenErr h M) M' η hη hη1 (fun r => by
      rw [cdf_eq_real, cdf_eq_real]; exact hclose _ measurableSet_Iic) hε
    have hB : MeasurableSet {r : ℝ | M' < |r|} := measurableSet_lt (by fun_prop) (by fun_prop)
    have h5 : μ {r | M' < |r|} ≤ ENNReal.ofReal (2 * Real.exp (-M' ^ 2 / 2) + lenErr h M) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {r | M' < |r|})]
      refine ENNReal.ofReal_le_ofReal ?_
      have h6 := (abs_le.1 (hclose _ hB)).2
      have h7 : (gaussianReal 0 1).real {r | M' < |r|} ≤ 2 * Real.exp (-M' ^ 2 / 2) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (gauss_tail hM')
      change μ.real _ ≤ _
      linarith
    refine le_trans (le_of_eq ?_) (h4.trans h5)
    have hS : MeasurableSet {r : ℝ | η < |σ r - r|} := measurableSet_lt (by fun_prop) (by fun_prop)
    rw [hμ, Measure.map_apply hcm hS, hν, ← hlaw, Measure.map_apply hrm (hcm hS)]
    rfl

end AdaptiveSpike
