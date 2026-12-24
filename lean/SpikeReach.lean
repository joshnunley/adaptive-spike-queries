import SpikeAim

/-! # Probability that the linear estimate exceeds a level -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

lemma slice_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {S : Set (α × β)} (hS : MeasurableSet S) :
    ∫⁻ b, μ {a | (a, b) ∈ S} ∂ν = ∫⁻ a, ν {b | (a, b) ∈ S} ∂μ :=
  (Measure.prod_apply_symm (μ := μ) (ν := ν) hS).symm.trans (Measure.prod_apply hS)

/-- Compare slices in two orders. -/
lemma slices {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Lg Ex Cr : Set (α × β)} (mL : MeasurableSet Lg)
    (mE : MeasurableSet Ex) (mC : MeasurableSet Cr) {Bad : Set β} {γ c₀ c₁ c₂ c₃ : ℝ≥0∞}
    (h0 : ∀ b, γ ≤ μ {a | (a, b) ∈ Lg} + c₀) (h1 : ∀ b, b ∉ Bad → μ {a | (a, b) ∉ Cr} ≤ c₁)
    (h2 : ∀ᵐ a ∂μ, ν {b | (a, b) ∈ Lg ∩ Exᶜ ∩ Cr} ≤ c₂) (h3 : ν Bad ≤ c₃) :
    γ ≤ ∫⁻ a, ν {b | (a, b) ∈ Ex} ∂μ + (c₀ + c₁ + c₂ + c₃) := by
  have mA : MeasurableSet (Lg ∩ Exᶜ ∩ Cr) := (mL.inter mE.compl).inter mC
  have step1 : ∀ b, γ ≤ μ {a | (a, b) ∈ Lg ∩ Exᶜ ∩ Cr} + μ {a | (a, b) ∈ Ex} + (c₀ + c₁)
      + Bad.indicator (fun _ => 1) b := by
    intro b
    have k2 : {a | (a, b) ∈ Lg}
        ⊆ ({a | (a, b) ∈ Lg ∩ Exᶜ ∩ Cr} ∪ {a | (a, b) ∈ Ex}) ∪ {a | (a, b) ∉ Cr} := by
      intro a ha
      by_cases k1 : (a, b) ∈ Ex
      · exact Or.inl (Or.inr k1)
      · by_cases k2 : (a, b) ∈ Cr
        · exact Or.inl (Or.inl ⟨⟨ha, k1⟩, k2⟩)
        · exact Or.inr k2
    have k3 : μ {a | (a, b) ∉ Cr} ≤ c₁ + Bad.indicator (fun _ => 1) b := by
      by_cases hb : b ∈ Bad
      · rw [indicator_of_mem hb]; exact prob_le_one.trans le_add_self
      · exact (h1 b hb).trans le_self_add
    refine (h0 b).trans ((add_le_add ((measure_mono k2).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) k3))) le_rfl).trans_eq ?_)
    ring
  have step3 : ∫⁻ b, μ {a | (a, b) ∈ Lg ∩ Exᶜ ∩ Cr} ∂ν ≤ c₂ := by
    rw [slice_swap mA]
    exact (lintegral_mono_ae h2).trans_eq (by simp)
  have step5 : ∫⁻ b, Bad.indicator (fun _ => 1) b ∂ν ≤ c₃ :=
    (lintegral_indicator_const_le _ _).trans (by rw [one_mul]; exact h3)
  have m1 : Measurable fun b => μ {a | (a, b) ∈ Lg ∩ Exᶜ ∩ Cr} := measurable_measure_prodMk_right mA
  have m2 : Measurable fun b => μ {a | (a, b) ∈ Ex} := measurable_measure_prodMk_right mE
  calc γ = ∫⁻ _ : β, γ ∂ν := by simp
    _ ≤ _ := lintegral_mono step1
    _ = (∫⁻ b, μ {a | (a, b) ∈ Lg ∩ Exᶜ ∩ Cr} ∂ν) + (∫⁻ b, μ {a | (a, b) ∈ Ex} ∂ν) + (c₀ + c₁)
        + ∫⁻ b, Bad.indicator (fun _ => 1) b ∂ν := by
        have m3 : Measurable fun b => μ {a | (a, b) ∈ Lg ∩ Exᶜ ∩ Cr} + μ {a | (a, b) ∈ Ex} := m1.add m2
        rw [lintegral_add_left (m3.add_const (c₀ + c₁)), lintegral_add_left m3, lintegral_add_left m1]
        simp
    _ ≤ c₂ + (∫⁻ a, ν {b | (a, b) ∈ Ex} ∂μ) + (c₀ + c₁) + c₃ := by rw [slice_swap mE]; gcongr
    _ = _ := by ring

lemma measurable_wave_wave (v : Vec d) (j k : ℕ) :
    Measurable fun W : Flat d => wave (actL W) j (wave (actL W) k v) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => exact measurable_wave v k
    | 1 => exact Measurable.act' measurable_id (measurable_wave v k)
    | i + 2 => exact (Measurable.act' measurable_id (ih (i + 1) (by omega))).sub (ih i (by omega))

/-- The start is large enough in the right direction. -/
def largeSet (l : ℝ) (T : ℕ) (v : Vec d) (s c : ℝ) : Set (Vec d × Flat d) :=
  {p | s ^ 2 * ‖aim l T v p.2‖ ^ 2 ≤ c * (d * ⟪p.1, aim l T v p.2⟫ ^ 2)}

/-- The start is nearly orthogonal to the iterates of the spike. -/
def crossSet (T : ℕ) (v : Vec d) (c : ℝ) : Set (Vec d × Flat d) :=
  {p | ∀ j ≤ T, ∀ k ≤ T, |⟪p.1, wave (actL p.2) j (wave (actL p.2) k v)⟫| ≤ c}

lemma measurable_wave_pair (j : ℕ) : Measurable fun p : Vec d × Flat d => wave (actL p.2) j p.1 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => exact measurable_fst
    | 1 => exact Measurable.act' measurable_snd measurable_fst
    | i + 2 => exact (Measurable.act' measurable_snd (ih (i + 1) (by omega))).sub (ih i (by omega))

/-- The normalized sum of `l ^ j` times the Chebyshev iterates of `Y` from `u`, or zero. -/
noncomputable def core (l : ℝ) (T : ℕ) (Y : Flat d) (u : Vec d) : Vec d :=
  unitize (linear l (fun j => wave (actL Y) j u) T)

lemma measurable_core (l : ℝ) (T : ℕ) : Measurable fun p : Vec d × Flat d => core l T p.2 p.1 := by
  have h1 : Measurable fun p : Vec d × Flat d => linear l (fun j => wave (actL p.2) j p.1) T := by
    unfold linear
    exact Finset.measurable_sum _ fun j _ => (measurable_wave_pair j).const_smul (l ^ j)
  exact measurable_unitize.comp h1

/-- The linear estimate exceeds the level. -/
def hitSet (l : ℝ) (T : ℕ) (v : Vec d) (η : ℝ) : Set (Vec d × Flat d) :=
  {p | η < ⟪core l T (p.2 + l • tens v v) p.1, v⟫ ^ 2}

lemma measurable_hitSet (l : ℝ) (T : ℕ) (v : Vec d) (η : ℝ) : MeasurableSet (hitSet l T v η) := by
  have h1 : Measurable fun p : Vec d × Flat d => core l T (p.2 + l • tens v v) p.1 :=
    Measurable.comp (g := fun p : Vec d × Flat d => core l T p.2 p.1)
      (f := fun p : Vec d × Flat d => (p.1, p.2 + l • tens v v)) (measurable_core l T)
      (measurable_fst.prodMk (measurable_snd.add_const _))
  exact measurableSet_lt measurable_const ((h1.inner measurable_const).pow_const 2)

/-- The probability that the linear estimate exceeds the level. -/
noncomputable def coreExceed (l : ℝ) (T : ℕ) (v : Vec d) (η : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, goeFlat d {W | (u, W) ∈ hitSet l T v η} ∂(sphereLaw (Vec d))

lemma core_eq (hd : 0 < d) (l : ℝ) {T T' : ℕ} (hT : T ≤ T') (Y : Flat d) (u : Vec d) (h : core l T Y u ≠ 0) :
    (chebEst hd l T).out u ((chebAlg d).replies T' Y u) = core l T Y u := by
  refine chebEst_out hd l hT Y u fun h0 => h ?_
  rw [core, h0, unitize, smul_zero]

lemma coreExceed_le (hd : 0 < d) (l : ℝ) {T T' : ℕ} (hT : T ≤ T') (v : Vec d) {η : ℝ} (hη : 0 < η) :
    coreExceed l T v η ≤ (chebEst hd l T).exceed T' l v η := by
  refine lintegral_mono fun u => measure_mono fun W hW => ?_
  have hW : η < ⟪core l T (W + l • tens v v) u, v⟫ ^ 2 := hW
  have h0 : core l T (W + l • tens v v) u ≠ 0 := fun h0 => by
    rw [h0, inner_zero_left] at hW; norm_num at hW; linarith
  change η < ⟪(chebEst hd l T).out u ((chebAlg d).replies T' (W + l • tens v v) u), v⟫ ^ 2
  rw [core_eq hd l hT _ u h0]; exact hW

lemma measurable_largeSet (l : ℝ) (T : ℕ) (v : Vec d) (s c : ℝ) : MeasurableSet (largeSet l T v s c) := by
  have ma : Measurable fun p : Vec d × Flat d => aim l T v p.2 := (measurable_aim l T v).comp measurable_snd
  have mi : Measurable fun p : Vec d × Flat d => ⟪p.1, aim l T v p.2⟫ := measurable_fst.inner ma
  exact measurableSet_le ((ma.norm.pow_const 2).const_mul _) (((mi.pow_const 2).const_mul _).const_mul _)

lemma measurable_crossSet (T : ℕ) (v : Vec d) (c : ℝ) : MeasurableSet (crossSet T v c) := by
  have e : crossSet T v c = ⋂ j, ⋂ (_ : j ≤ T), ⋂ k, ⋂ (_ : k ≤ T),
      {p | |⟪p.1, wave (actL p.2) j (wave (actL p.2) k v)⟫| ≤ c} := by
    ext p; simp only [crossSet, mem_ofPred_eq, mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (measurable_fst.inner ((measurable_wave_wave v j k).comp measurable_snd)).abs
    measurable_const

namespace FWin

variable {l ρ y : ℝ} {T : ℕ} (h : FWin l ρ y d T)
include h

/-- The start is rarely in the direction of an iterate of the spike. -/
lemma cross_prob {v : Vec d} (hv : ‖v‖ = 1) {W : Flat d} (hb : Bounded ρ W) :
    sphereLaw (Vec d) {u | ¬ ∀ j ≤ T, ∀ k ≤ T, |⟪u, wave (actL W) j (wave (actL W) k v)⟫| ≤ y ^ 6 / √d}
      ≤ ENNReal.ofReal (386 / y) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have hdr : (0 : ℝ) < d := by exact_mod_cast b5
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdr
  have h0 : 0 ≤ ρ := by linarith [h.ρ1]
  set c := y ^ 6 / √(d : ℝ) with hc
  have hc0 : 0 < c := by positivity
  have hcd : c ^ 2 * d = y ^ 12 := by
    rw [hc, div_pow, Real.sq_sqrt hdr.le]; field_simp
  have hbig : ∀ j ≤ T, ∀ k ≤ T, ‖wave (actL W) j (wave (actL W) k v)‖ ≤ y ^ 3 := by
    intro j hj k hk
    have h1 := wave_le hb.1 h.ρ1 hb.2 j (wave (actL W) k v)
    have h2 := wave_le hb.1 h.ρ1 hb.2 k v
    rw [hv, mul_one] at h2
    have h3 : ∀ k ≤ T, (k : ℝ) + 1 ≤ y := fun k hk => by
      have : (k : ℝ) ≤ T := by exact_mod_cast hk
      linarith [h.Ty]
    calc _ ≤ (j + 1) * ρ ^ j * ((k + 1) * ρ ^ k) := h1.trans (by gcongr)
      _ = (j + 1) * (k + 1) * ρ ^ (j + k) := by ring
      _ ≤ y * y * y := by
          gcongr
          · exact h3 j hj
          · exact h3 k hk
          · exact (pow_le_pow_right₀ h.ρ1 (by omega)).trans h.ρT
      _ = _ := by ring
  have hsub : {u : Vec d | ¬ ∀ j ≤ T, ∀ k ≤ T, |⟪u, wave (actL W) j (wave (actL W) k v)⟫| ≤ c}
      ⊆ ⋃ j ∈ Finset.range (T + 1), ⋃ k ∈ Finset.range (T + 1),
        {u | c < |⟪u, wave (actL W) j (wave (actL W) k v)⟫|} := by
    intro u hu
    have hu : ¬ ∀ j ≤ T, ∀ k ≤ T, |⟪u, wave (actL W) j (wave (actL W) k v)⟫| ≤ c := hu
    push Not at hu
    obtain ⟨j, hj, k, hk, h1⟩ := hu
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨j, by omega, k, by omega, h1⟩
  have hone : ∀ j ∈ Finset.range (T + 1), ∀ k ∈ Finset.range (T + 1),
      sphereLaw (Vec d) {u | c < |⟪u, wave (actL W) j (wave (actL W) k v)⟫|} ≤ ENNReal.ofReal (386 / y ^ 3) := by
    intro j hj k hk
    have hj := Finset.mem_range.1 hj
    have hk := Finset.mem_range.1 hk
    refine (sphere_small b5 hc0 (hbig j (by omega) k (by omega))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hcd, b3]
    have h1 : 384 / y ^ 400 ≤ 384 / y ^ 3 := by
      gcongr
      norm_num
    have h2 : 2 * (y ^ 3) ^ 2 / y ^ 12 ≤ 2 / y ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : y ^ 9 ≤ y ^ 12 := pow_le_pow_right₀ b2 (by norm_num)
      calc 2 * (y ^ 3) ^ 2 * y ^ 3 = 2 * y ^ 9 := by ring
        _ ≤ _ := by linarith
    calc _ ≤ 384 / y ^ 3 + 2 / y ^ 3 := add_le_add h1 h2
      _ = _ := by ring
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j hj =>
    (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (hone j hj))).trans ?_))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4 : ((T + 1 : ℕ) : ℝ) ≤ y := by push_cast; exact h.Ty
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ y * (y * (386 / y ^ 3)) := by gcongr
    _ = _ := by field_simp

/-- The tridiagonal form that starts at a fixed vector has good entries. -/
lemma entries_prob (u : Vec d) :
    goeFlat d {W | ¬ Entries T (2 * y ^ 2 / √d) u W} ≤ ENNReal.ofReal (101 / y) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  refine (krylov_first b5 u (T := T) (by omega) (X := y ^ 2) (by positivity)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 : (T : ℝ) ≤ y := by linarith [h.Ty]
  rw [b4]
  calc _ ≤ y * (100 / (y ^ 2) ^ 2 + y / (y ^ 2 * y ^ 200)) := by gcongr
    _ = 100 / y ^ 3 + 1 / y ^ 200 := by field_simp
    _ ≤ 100 / y ^ 1 + 1 / y ^ 1 := by gcongr <;> first | exact b2 | norm_num
    _ = _ := by rw [pow_one]; ring

/-- For a fixed start the estimate misses the level with small probability. -/
lemma miss_prob {v u : Vec d} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : goeFlat d {W | ¬ Bounded ρ W} ≤ ENNReal.ofReal β)
    {η κ s : ℝ} (hη : 0 < η) (hηR : η < top l) (hκ : 0 < κ) (hκy : κ * (1 + 1 / y) ≤ 1 - 1 / y)
    (hs : s ^ 2 * (κ ^ 2 * (l ^ 2) ^ T) = lev (top l) η * d)
    (hη' : η + 1 / y < wval (top l) (lev (top l) η / κ)) :
    goeFlat d {W | (u, W) ∈ largeSet l T v s (1 + y / √d) ∩ (hitSet l T v η)ᶜ ∩ crossSet T v (y ^ 6 / √d)}
      ≤ ENNReal.ofReal (β + (101 / y + 101 / y)) := by
  have b1 := h.sizes.1
  have h1 := meas_or _ (by positivity) (by positivity) (h.entries_prob v) (h.entries_prob u)
  refine (measure_mono fun W hW => ?_).trans (meas_or _ hβ0 (by positivity) hβ h1)
  obtain ⟨⟨w1, w2⟩, w3⟩ := hW
  change ¬ Bounded ρ W ∨ ¬ Entries T (2 * y ^ 2 / √d) v W ∨ ¬ Entries T (2 * y ^ 2 / √d) u W
  by_contra hcon
  simp only [not_or, not_not] at hcon
  obtain ⟨c1, c2, c3⟩ := hcon
  exact w2 (h.exceeds hv hu c1 c2 c3 w3 hη hηR hκ hκy hs hη' w1).2

/-- **The linear estimate exceeds a level with almost the stated probability.** -/
theorem attain (hd : 0 < d) {v : Vec d} (hv : ‖v‖ = 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : goeFlat d {W | ¬ Bounded ρ W} ≤ ENNReal.ofReal β)
    {η κ s : ℝ} (hs0 : 0 ≤ s) (hη : 0 < η) (hηR : η < top l) (hκ : 0 < κ) (hκy : κ * (1 + 1 / y) ≤ 1 - 1 / y)
    (hs : s ^ 2 * (κ ^ 2 * (l ^ 2) ^ T) = lev (top l) η * d)
    (hη' : η + 1 / y < wval (top l) (lev (top l) η / κ)) :
    gaussianReal 0 1 {r | s < |r|}
      ≤ coreExceed l T v η + ENNReal.ofReal (2 * β + 1000 / y) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  have key := slices (μ := sphereLaw (Vec d)) (ν := goeFlat d) (measurable_largeSet l T v s (1 + y / √d))
    (measurable_hitSet l T v η) (measurable_crossSet T v (y ^ 6 / √d)) (Bad := {W | ¬ Bounded ρ W})
    (γ := gaussianReal 0 1 {r | s < |r|})
    (fun W => sphere_large hd (aim l T v W) hs0 b1) (fun W hW => h.cross_prob hv (not_not.1 hW))
    (by
      filter_upwards [sphereLaw_norm (E := Vec d)] with u hu
      exact h.miss_prob hv hu hβ0 hβ hη hηR hκ hκy hs hη') hβ
  refine key.trans (add_le_add le_rfl ?_)
  have e1 : 96 / y ^ 2 ≤ 96 / y := by gcongr; exact le_self_pow₀ b2 two_ne_zero
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hβ0]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : 1000 / y = 96 / y + 386 / y + 101 / y + 101 / y + 316 / y := by ring
  have e3 : 0 ≤ 316 / y := by positivity
  linarith

end FWin

end AdaptiveSpike
