import SpikePoly

/-! # The polynomial readout attains Theorem 2 -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The normalized polynomial readout, or zero. -/
noncomputable def polyCore (l : ℝ) (T : ℕ) (Y : Flat d) (u : Vec d) : Vec d :=
  unitize (poly l (fun j => wave (actL Y) j u) T)

lemma measurable_polyCore (l : ℝ) (T : ℕ) : Measurable fun p : Vec d × Flat d => polyCore l T p.2 p.1 := by
  have h1 : Measurable fun p : Vec d × Flat d => poly l (fun j => wave (actL p.2) j p.1) T := by
    unfold poly
    exact Finset.measurable_sum _ fun j _ => (measurable_wave_pair j).const_smul (cheb (l + 1 / l) j)
  exact measurable_unitize.comp h1

/-- **The polynomial readout (23)**: the normalized sum of `P_j(l + 1 / l) P_j(Y) x₀` over the dates
`j ≤ T`, for the polynomials with `P_0 = 1`, `P_1 = x` and `P_{j+2} = x P_{j+1} - P_j`. -/
noncomputable def polyEst (hd : 0 < d) (l : ℝ) (T : ℕ) : Estimate (chebAlg d) where
  out u r := pick (fun _ => 0) 0 (poly l (fun j => chebQ u j r) T)
  meas := by
    refine Measurable.pick' measurable_const ?_ 0
    unfold poly
    exact Finset.measurable_sum _ fun j _ => (measurable_chebQ j).const_smul (cheb (l + 1 / l) j)
  unit u r := (pick_spec (fun i hi => absurd hi (Nat.not_lt_zero i)) hd _).1

lemma polyEst_out (hd : 0 < d) (l : ℝ) {T T' : ℕ} (hT : T ≤ T') (Y : Flat d) (u : Vec d)
    (h : polyCore l T Y u ≠ 0) :
    (polyEst hd l T).out u ((chebAlg d).replies T' Y u) = polyCore l T Y u := by
  have h0 : poly l (fun j => wave (actL Y) j u) T ≠ 0 := fun h0 => h (by rw [polyCore, h0, unitize, smul_zero])
  have e : poly l (fun j => chebQ u j ((chebAlg d).replies T' Y u)) T = poly l (fun j => wave (actL Y) j u) T :=
    Finset.sum_congr rfl fun j hj => by
      have hj := Finset.mem_range.1 hj
      exact congrArg _ (chebQ_run u Y j T' (by omega))
  change pick (fun _ => 0) 0 (poly l (fun j => chebQ u j ((chebAlg d).replies T' Y u)) T) = _
  rw [e, polyCore]
  simp [pick, firstNew, resid_zero, h0]

/-- The two readouts are not close to each other. -/
def farSet (l : ℝ) (T : ℕ) (v : Vec d) (δ : ℝ) : Set (Vec d × Flat d) :=
  {p | δ < ‖polyCore l T (p.2 + l • tens v v) p.1 - core l T (p.2 + l • tens v v) p.1‖}

lemma measurable_farSet (l : ℝ) (T : ℕ) (v : Vec d) (δ : ℝ) : MeasurableSet (farSet l T v δ) := by
  have h0 : Measurable fun p : Vec d × Flat d => (p.1, p.2 + l • tens v v) :=
    measurable_fst.prodMk (measurable_snd.add_const _)
  have h1 : Measurable fun p : Vec d × Flat d => polyCore l T (p.2 + l • tens v v) p.1 :=
    Measurable.comp (g := fun p : Vec d × Flat d => polyCore l T p.2 p.1)
      (f := fun p : Vec d × Flat d => (p.1, p.2 + l • tens v v)) (measurable_polyCore l T) h0
  have h2 : Measurable fun p : Vec d × Flat d => core l T (p.2 + l • tens v v) p.1 :=
    Measurable.comp (g := fun p : Vec d × Flat d => core l T p.2 p.1)
      (f := fun p : Vec d × Flat d => (p.1, p.2 + l • tens v v)) (measurable_core l T) h0
  exact measurableSet_lt measurable_const (h1.sub h2).norm

/-- The probability that the two readouts are not close to each other. -/
noncomputable def farProb (l : ℝ) (T : ℕ) (v : Vec d) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, goeFlat d {W | (u, W) ∈ farSet l T v δ} ∂(sphereLaw (Vec d))

lemma FWin.power_large {l ρ y : ℝ} {T : ℕ} (h : FWin l ρ y d T) : y ^ 199 ≤ l ^ T := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have hl0 : 0 < l := by linarith [h.l1]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  calc (y ^ 199) ^ 2 = y ^ 398 := by ring
    _ ≤ y ^ 399 := pow_le_pow_right₀ b2 (by norm_num)
    _ ≤ _ := h.budget_large
    _ = _ := by ring

/-- Near the critical horizon the two readouts are close to each other with high probability. -/
lemma FWin.far_prob {l ρ y : ℝ} {T : ℕ} (h : FWin l ρ y d T) {v : Vec d} (hv : ‖v‖ = 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : goeFlat d {W | ¬ Bounded ρ W} ≤ ENNReal.ofReal β) :
    farProb l T v (12 / y ^ 2) ≤ ENNReal.ofReal (2 * β + 1000 / y) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  have mC := (measurable_crossSet (d := d) T v (y ^ 6 / √d)).compl
  have h1 : ∀ᵐ u ∂(sphereLaw (Vec d)), goeFlat d {W | (u, W) ∈ farSet l T v (12 / y ^ 2)}
      ≤ ENNReal.ofReal (β + (101 / y + 101 / y)) + goeFlat d {W | (u, W) ∈ (crossSet T v (y ^ 6 / √d))ᶜ} := by
    filter_upwards [sphereLaw_norm (E := Vec d)] with u hu
    have k1 := meas_or _ (by positivity) (by positivity) (h.entries_prob v) (h.entries_prob u)
    refine (measure_mono fun W hW => ?_).trans ((measure_union_le _ _).trans
      (add_le_add (meas_or _ hβ0 (by positivity) hβ k1) le_rfl))
    by_cases c4 : (u, W) ∈ crossSet T v (y ^ 6 / √d)
    · left
      change ¬ Bounded ρ W ∨ ¬ Entries T (2 * y ^ 2 / √d) v W ∨ ¬ Entries T (2 * y ^ 2 / √d) u W
      by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨c1, c2, c3⟩ := hcon
      have hW : 12 / y ^ 2 < ‖polyCore l T (W + l • tens v v) u - core l T (W + l • tens v v) u‖ := hW
      exact absurd ((h.filt hv hu c1 c2 c3 c4).poly_near
        ((pow_le_pow_right₀ b2 (by norm_num)).trans h.power_large)) (not_le.2 hW)
    · exact Or.inr c4
  have h2 : ∫⁻ u, goeFlat d {W | (u, W) ∈ (crossSet T v (y ^ 6 / √d))ᶜ} ∂(sphereLaw (Vec d))
      ≤ ENNReal.ofReal (386 / y) + ENNReal.ofReal β := by
    rw [← slice_swap mC]
    have k1 : ∀ W : Flat d, sphereLaw (Vec d) {u | (u, W) ∈ (crossSet T v (y ^ 6 / √d))ᶜ}
        ≤ ENNReal.ofReal (386 / y) + {W | ¬ Bounded ρ W}.indicator (fun _ => 1) W := fun W => by
      by_cases hb : Bounded ρ W
      · exact (h.cross_prob hv hb).trans le_self_add
      · rw [indicator_of_mem (show W ∈ {W | ¬ Bounded ρ W} from hb)]
        exact prob_le_one.trans le_add_self
    refine (lintegral_mono k1).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact add_le_add le_rfl ((lintegral_indicator_const_le _ _).trans (by rw [one_mul]; exact hβ))
  have mF : Measurable fun u : Vec d => goeFlat d {W | (u, W) ∈ (crossSet T v (y ^ 6 / √d))ᶜ} :=
    measurable_measure_prodMk_left mC
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_right _ mF, lintegral_const, measure_univ, mul_one]
  refine (add_le_add le_rfl h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) hβ0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : 1000 / y = 101 / y + 101 / y + 386 / y + 412 / y := by ring
  have e3 : 0 ≤ 412 / y := by positivity
  linarith

/-- The readouts agree at every horizon that is not too short. -/
theorem far_small {l δ ε b : ℝ} (hl : 1 < l) (hδ : 0 < δ) (hε : 0 < ε) (hb : 0 < b) :
    ∃ D : ℕ, ∀ d ≥ D, 0 < d → ∀ T, b < (l ^ 2) ^ T / d → ∀ v : Vec d, ‖v‖ = 1 →
      farProb l (min T (cut l d)) v δ ≤ ENNReal.ofReal ε := by
  have hl2 : 1 < l ^ 2 := by nlinarith
  have hl0 : 0 < l := by linarith
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨ρ, hρ, -, Y, hY10, hY⟩ := fwin_exists hl
  obtain ⟨D₁, hD₁⟩ := goe_norm hρ hε4
  obtain ⟨D₂, hD₂⟩ := scale_large (Y + 1 / b + l ^ 2 + 12 / δ + 2000 / ε)
  have n1 : 0 < 1 / b := by positivity
  have n2 : 0 < l ^ 2 := by positivity
  have n3 : 0 < 12 / δ := by positivity
  have n4 : 0 < 2000 / ε := by positivity
  refine ⟨max D₁ D₂, fun d hd hd0 T hB v hv => ?_⟩
  have hyN := hD₂ d ((le_max_right _ _).trans hd)
  have hβ := hD₁ d ((le_max_left _ _).trans hd)
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  set y := scale d with hy
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  obtain ⟨c1, c2⟩ := cut_spec (d := d) hl2 (by rw [← hy]; nlinarith)
  rw [← hy] at c1 c2
  rw [lt_div_iff₀ hdr] at hB
  have hby : 1 ≤ b * y := by
    have h1 : 1 / b ≤ y := by linarith
    rwa [div_le_iff₀ hb, mul_comm] at h1
  set T₁ := min T (cut l d) with hT₁
  have up : (l ^ 2) ^ T₁ ≤ y * d := (pow_le_pow_right₀ hl2.le (min_le_right _ _)).trans c1
  have low : (d : ℝ) ≤ y * (l ^ 2) ^ T₁ := by
    rcases min_choice T (cut l d) with h | h
    · rw [hT₁, h]
      calc (d : ℝ) = 1 * d := (one_mul _).symm
        _ ≤ b * y * d := by gcongr
        _ = y * (b * d) := by ring
        _ ≤ _ := by gcongr
    · rw [hT₁, h]
      have h1 : l ^ 2 * d ≤ l ^ 2 * (l ^ 2) ^ cut l d := by
        rw [← pow_succ']
        refine le_trans ?_ c2.le
        gcongr; linarith
      calc (d : ℝ) ≤ 1 * (l ^ 2) ^ cut l d := by rw [one_mul]; exact le_of_mul_le_mul_left h1 n2
        _ ≤ _ := by gcongr
  have hw := hY d (by linarith) T₁ up low
  have h1 : 12 / y ^ 2 ≤ δ := by
    have h2 : 12 / δ ≤ y := by linarith
    rw [div_le_iff₀ hδ] at h2
    rw [div_le_iff₀ (by positivity)]
    have : y ≤ y ^ 2 := le_self_pow₀ hy1 two_ne_zero
    calc (12 : ℝ) ≤ y * δ := h2
      _ ≤ y ^ 2 * δ := by gcongr
      _ = _ := by ring
  have h3 : farProb l T₁ v δ ≤ farProb l T₁ v (12 / y ^ 2) :=
    lintegral_mono fun u => measure_mono fun W hW => lt_of_le_of_lt h1 hW
  refine h3.trans ((hw.far_prob hv hε4.le hβ).trans (ENNReal.ofReal_le_ofReal ?_))
  have h2 : 2000 / ε ≤ y := by linarith
  rw [div_le_iff₀ hε] at h2
  have h4 : 1000 / y ≤ ε / 2 := by rw [div_le_iff₀ hy0]; linarith
  linarith

/-- Squared overlaps of nearby vectors. -/
lemma sq_near {p q e : Vec d} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (he : ‖e‖ = 1) :
    ⟪q, e⟫ ^ 2 ≤ ⟪p, e⟫ ^ 2 + 2 * ‖p - q‖ := by
  have u : ∀ r : Vec d, |⟪r, e⟫| ≤ ‖r‖ := fun r => by
    have := abs_real_inner_le_norm r e
    rwa [he, mul_one] at this
  have h1 : ⟪q, e⟫ ^ 2 - ⟪p, e⟫ ^ 2 = -(⟪p - q, e⟫ * (⟪p, e⟫ + ⟪q, e⟫)) := by rw [inner_sub_left]; ring
  have h2 : |⟪p - q, e⟫ * (⟪p, e⟫ + ⟪q, e⟫)| ≤ ‖p - q‖ * 2 := by
    rw [abs_mul]
    gcongr
    · exact u _
    · exact (abs_add_le _ _).trans (by linarith [u p, u q])
  linarith [neg_abs_le (⟪p - q, e⟫ * (⟪p, e⟫ + ⟪q, e⟫))]

lemma leadOv_near (hd : 0 < d) (Y : Flat d) {p q : Vec d} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    leadOv Y q ≤ leadOv Y p + 2 * ‖p - q‖ := by
  obtain ⟨e, he, h1, -⟩ := leadOv_spec hd Y q
  obtain ⟨-, -, -, h2⟩ := leadOv_spec hd Y p
  rw [h1]
  linarith [sq_near hp hq he.1, h2 e he]

/-- Transfer of a tail from one readout to the other. -/
lemma tail_near (hd : 0 < d) (l : ℝ) {T T' : ℕ} (hT : T ≤ T') (v : Vec d) {η δ : ℝ} (hη : 0 < η)
    (F : Flat d → Vec d → ℝ) (h0 : ∀ W, F W 0 = 0)
    (hF : ∀ W p q, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → F W q ≤ F W p + 2 * ‖p - q‖) :
    ∫⁻ u, goeFlat d {W | η + 2 * δ < F W (core l T (W + l • tens v v) u)} ∂(sphereLaw (Vec d))
      ≤ ∫⁻ u, goeFlat d {W | η < F W ((polyEst hd l T).out u ((chebAlg d).replies T' (W + l • tens v v) u))}
          ∂(sphereLaw (Vec d)) + farProb l T v δ := by
  have mF : Measurable fun u : Vec d => goeFlat d {W | (u, W) ∈ farSet l T v δ} :=
    measurable_measure_prodMk_left (measurable_farSet l T v δ)
  rw [farProb, ← lintegral_add_right _ mF]
  refine lintegral_mono fun u => (measure_mono fun W hW => ?_).trans (measure_union_le _ _)
  by_cases hf : (u, W) ∈ farSet l T v δ
  · exact Or.inr hf
  · left
    have hf : ‖polyCore l T (W + l • tens v v) u - core l T (W + l • tens v v) u‖ ≤ δ := not_lt.1 hf
    have hW : η + 2 * δ < F W (core l T (W + l • tens v v) u) := hW
    have h1 := hF W (polyCore l T (W + l • tens v v) u) (core l T (W + l • tens v v) u)
      (norm_unitize_le _) (norm_unitize_le _)
    have h2 : η < F W (polyCore l T (W + l • tens v v) u) := by linarith
    have h3 : polyCore l T (W + l • tens v v) u ≠ 0 := fun h3 => by
      rw [h3, h0] at h2; linarith
    change η < F W ((polyEst hd l T).out u ((chebAlg d).replies T' (W + l • tens v v) u))
    rw [polyEst_out hd l hT _ u h3]; exact h2

/-- **The polynomial readout attains the tail.** -/
theorem poly_lower {l η ε : ℝ} (hl : 1 < l) (hη : 0 < η) (hηR : η < top l) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ hd : 0 < d, ∀ T, ∀ v : Vec d, ‖v‖ = 1 →
      capProb (top l) ((l ^ 2) ^ T / d) η
        ≤ (polyEst hd l (min T (cut l d))).exceed T l v η + ENNReal.ofReal ε := by
  have hR : 0 < top l := by linarith
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨b, hb0, hb1, hb⟩ := capProb_small hη hηR hε
  obtain ⟨ζ, hζ0, hζη, hζ⟩ := capProb_rise hη hηR hε3
  obtain ⟨D₁, h1⟩ := core_lower hl (show 0 < η + ζ by linarith) hζη hε3
  obtain ⟨D₂, h2⟩ := far_small hl (show 0 < ζ / 2 by positivity) hε3 hb0
  refine ⟨max D₁ D₂, fun d hd hd0 T v hv => ?_⟩
  by_cases hB : (l ^ 2) ^ T / d ≤ b
  · exact (capProb_mono hR (by positivity) hB le_rfl).trans (hb.trans le_add_self)
  have k1 := h1 d ((le_max_left _ _).trans hd) hd0 T v hv
  have k2 := h2 d ((le_max_right _ _).trans hd) hd0 T (not_le.1 hB) v hv
  have k3 := tail_near hd0 l (min_le_left T (cut l d)) v (δ := ζ / 2) hη
    (fun _ q => ⟪q, v⟫ ^ 2) (fun _ => by simp) (fun _ _ _ hp hq => sq_near hp hq hv)
  rw [mul_div_cancel₀ ζ two_ne_zero] at k3
  refine (hζ _ (by positivity)).trans ((add_le_add (k1.trans (add_le_add (k3.trans
    (add_le_add le_rfl k2)) le_rfl)) le_rfl).trans_eq ?_)
  rw [add_assoc, add_assoc, ← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add hε3.le (by positivity)]
  congr 2; ring

/-- **The polynomial readout attains the tail for the leading eigenline.** -/
theorem poly_eigen_lower {l η ε : ℝ} (hl : 1 < l) (hη : 0 < η) (hη1 : η < 1) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ hd : 0 < d, ∀ T, ∀ v : Vec d, ‖v‖ = 1 →
      eigProb (top l) ((l ^ 2) ^ T / d) η
        ≤ (polyEst hd l (min T (cut l d))).leadExceed T l v η + ENNReal.ofReal ε := by
  have hR := top_pos (show 1 < l ^ 2 by nlinarith)
  have hRη : 0 < top l * η := by positivity
  have hRη1 : top l * η < top l := by nlinarith
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨b, hb0, hb1, hb⟩ := capProb_small hRη hRη1 hε
  obtain ⟨ζ, hζ0, hζη, hζ⟩ := capProb_rise hRη hRη1 hε3
  set δ := ζ / top l with hδ
  have hδ0 : 0 < δ := by positivity
  have e1 : top l * (η + δ) = top l * η + ζ := by rw [hδ]; field_simp
  have hηδ : η + δ < 1 := by
    have : top l * (η + δ) < top l * 1 := by rw [e1, mul_one]; exact hζη
    exact lt_of_mul_lt_mul_left this hR.le
  obtain ⟨D₁, h1⟩ := eigen_core_lower hl (show 0 < η + δ by linarith) hηδ hε3
  obtain ⟨D₂, h2⟩ := far_small hl (show 0 < δ / 2 by positivity) hε3 hb0
  refine ⟨max D₁ D₂, fun d hd hd0 T v hv => ?_⟩
  rw [eigProb_eq hR]
  by_cases hB : (l ^ 2) ^ T / d ≤ b
  · exact (capProb_mono hR (by positivity) hB le_rfl).trans (hb.trans le_add_self)
  have k1 := h1 d ((le_max_left _ _).trans hd) hd0 T v hv
  rw [eigProb_eq hR, e1] at k1
  have k2 := h2 d ((le_max_right _ _).trans hd) hd0 T (not_le.1 hB) v hv
  have k3 := tail_near hd0 l (min_le_left T (cut l d)) v (δ := δ / 2) hη
    (fun W q => leadOv (W + l • tens v v) q) (fun _ => leadOv_zero hd0 _)
    (fun _ _ _ hp hq => leadOv_near hd0 _ hp hq)
  rw [mul_div_cancel₀ δ two_ne_zero] at k3
  refine (hζ _ (by positivity)).trans ((add_le_add (k1.trans (add_le_add (k3.trans
    (add_le_add le_rfl k2)) le_rfl)) le_rfl).trans_eq ?_)
  rw [add_assoc, add_assoc, ← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add hε3.le (by positivity)]
  congr 2; ring

/-- **The polynomial readout (23) attains Theorem 2.** With the dates `j ≤ min T (cut l d)`, it attains the
four limits for every fixed spike, uniformly over the horizon `T` and up to `ε`. -/
theorem polynomial_readout {l η θ ε : ℝ} (hl : 1 < l) (hη : 0 < η) (hηR : η < top l) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ hd : 0 < d, ∀ T, ∀ v : Vec d, ‖v‖ = 1 →
      let q := polyEst hd l (min T (cut l d))
      capProb (top l) ((l ^ 2) ^ T / d) η ≤ q.exceed T l v η + ENNReal.ofReal ε ∧
      meanVal (top l) ((l ^ 2) ^ T / d) ≤ q.overlap T l v + ENNReal.ofReal ε ∧
      eigProb (top l) ((l ^ 2) ^ T / d) θ ≤ q.leadExceed T l v θ + ENNReal.ofReal ε ∧
      eigMean (top l) ((l ^ 2) ^ T / d) ≤ q.leadOverlap T l v + ENNReal.ofReal ε := by
  obtain ⟨D₁, h1⟩ := poly_lower hl hη hηR hε
  obtain ⟨D₂, h2⟩ := mean_from_tail hl hε chebAlg (fun _ hd T => polyEst hd l (min T (cut l _)))
    fun _ hη hηR _ hε => poly_lower hl hη hηR hε
  obtain ⟨D₃, h3⟩ := poly_eigen_lower hl hθ hθ1 hε
  obtain ⟨D₄, h4⟩ := eigen_mean_from_tail hl hε chebAlg (fun _ hd T => polyEst hd l (min T (cut l _)))
    fun _ hη hη1 _ hε => poly_eigen_lower hl hη hη1 hε
  refine ⟨max (max D₁ D₂) (max D₃ D₄), fun d hd hd0 T v hv => ?_⟩
  exact ⟨h1 d (by omega) hd0 T v hv, h2 d (by omega) hd0 T v hv, h3 d (by omega) hd0 T v hv,
    h4 d (by omega) hd0 T v hv⟩

end AdaptiveSpike
