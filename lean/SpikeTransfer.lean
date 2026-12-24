import SpikeEigen

/-! # Overlaps with the spike and with the leading eigenline -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The difference between the squared overlap with the spike and `R` times the one with the eigenline. -/
noncomputable def slip (l : ℝ) (v : Vec d) (Y : Flat d) (q : Vec d) : ℝ := |⟪q, v⟫ ^ 2 - top l * leadOv Y q|

/-- The good event, together with a difference larger than `δ`, for a known matrix `Y`. -/
def slipSet (l : ℝ) (T : ℕ) (c τ δ : ℝ) (Q : Flat d → Vec d) : Set (Vec d × Flat d) :=
  {p | (p.1, p.2 - l • tens p.1 p.1) ∈ goodSet d l T c τ ∧ δ < slip l p.1 p.2 (Q p.2)}

lemma measurable_slip (hd : 0 < d) (l : ℝ) {Q : Flat d → Vec d} (hQ : Measurable Q) :
    Measurable fun p : Vec d × Flat d => slip l p.1 p.2 (Q p.2) := by
  have h1 : Measurable fun p : Vec d × Flat d => Q p.2 := hQ.comp measurable_snd
  have h2 : Measurable fun p : Vec d × Flat d => leadOv p.2 (Q p.2) :=
    Measurable.comp (g := fun p : Flat d × Vec d => leadOv p.1 p.2) (f := fun p : Vec d × Flat d => (p.2, Q p.2))
      (measurable_leadOv hd) (measurable_snd.prodMk h1)
  have h3 : Measurable fun p : Vec d × Flat d => ⟪Q p.2, p.1⟫ ^ 2 := (h1.inner measurable_fst).pow_const 2
  have h4 : Measurable fun p : Vec d × Flat d => ⟪Q p.2, p.1⟫ ^ 2 - top l * leadOv p.2 (Q p.2) :=
    h3.sub (h2.const_mul (top l))
  exact h4.abs

lemma measurable_slipSet (hd : 0 < d) (l : ℝ) (T : ℕ) (c τ δ : ℝ) {Q : Flat d → Vec d} (hQ : Measurable Q) :
    MeasurableSet (slipSet l T c τ δ Q) := by
  have mt : Measurable fun p : Vec d × Flat d => tens p.1 p.1 := Measurable.tens' measurable_fst measurable_fst
  exact ((measurable_goodSet l T c τ).preimage (measurable_fst.prodMk (measurable_snd.sub (mt.const_smul l)))).inter
    (measurableSet_lt measurable_const (measurable_slip hd l hQ))

/-- A large difference forces a large product of two coordinates of the spike. -/
lemma slip_large {v q e : Vec d} {R δ δ₁ : ℝ} (hv : ‖v‖ = 1) (hq : ‖q‖ = 1) (he : ‖e‖ = 1)
    (hδ : 0 < δ) (h1 : |⟪e, v⟫ ^ 2 - R| ≤ δ₁) (h2 : δ₁ ≤ δ / 2) (h3 : δ₁ ≤ R / 2)
    (h4 : δ < |⟪q, v⟫ ^ 2 - R * ⟪q, e⟫ ^ 2|) :
    R * δ ^ 2 / 32 ≤ ⟪e, v⟫ ^ 2 * ⟪q - ⟪q, e⟫ • e, v⟫ ^ 2 := by
  set a := ⟪q, e⟫
  set x := ⟪e, v⟫
  set z := ⟪q - a • e, v⟫ with hz
  have e1 : ⟪q, v⟫ = a * x + z := by
    rw [hz, inner_sub_left, inner_smul_left]; simp only [conj_trivial]; ring
  have u : ∀ p r : Vec d, ‖p‖ = 1 → ‖r‖ = 1 → |⟪p, r⟫| ≤ 1 := fun p r hp hr => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hp, hr, one_mul]
  have a1 : |a| ≤ 1 := u q e hq he
  have x1 : |x| ≤ 1 := u e v he hv
  have q1 : |⟪q, v⟫| ≤ 1 := u q v hq hv
  have k1 : |⟪q, v⟫ ^ 2 - R * a ^ 2| ≤ 2 * |z| + δ₁ := by
    have k2 : ⟪q, v⟫ ^ 2 - R * a ^ 2 = z * (⟪q, v⟫ + a * x) + a ^ 2 * (x ^ 2 - R) := by rw [e1]; ring
    have k3 : |⟪q, v⟫ + a * x| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      linarith [mul_le_one₀ a1 (abs_nonneg x) x1]
    have k4 : a ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) a1
    rw [k2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a)]
    have k5 : a ^ 2 * |x ^ 2 - R| ≤ 1 * δ₁ := by gcongr
    have k6 : |z| * |⟪q, v⟫ + a * x| ≤ |z| * 2 := by gcongr
    linarith
  have k7 : δ / 4 ≤ |z| := by linarith
  have k8 : R / 2 ≤ x ^ 2 := by linarith [(abs_le.1 h1).1]
  have k9 : (δ / 4) ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; gcongr
  calc _ = R / 2 * (δ / 4) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- For a known matrix, the weight of the slice. -/
lemma slice_weight (hd : 0 < d) {l : ℝ} (hl : 1 < l) {T : ℕ} {c τ γ δ : ℝ} (hγ : 0 < γ)
    (hr : c + 4 * γ ≤ l + 1 / l) (h0 : 0 ≤ τ) (hτ : τ ≤ γ) (hδ : 0 < δ) (h1 : τ + 3 * (τ / (4 * γ)) ≤ δ / 2)
    (h2 : τ + 3 * (τ / (4 * γ)) ≤ top l / 2) {Q : Flat d → Vec d} (hQ : Measurable Q) (hQ1 : ∀ Y, ‖Q Y‖ = 1)
    (Y : Flat d) :
    ∫⁻ v, {v | (v, Y) ∈ slipSet l T c τ δ Q}.indicator
        (fun v => ENNReal.ofReal (Real.exp (expo (d * l) (actL Y) v))) v ∂(sphereLaw (Vec d))
      ≤ ENNReal.ofReal (1 / (d * l * (3 * γ)) / (top l * δ ^ 2 / 32))
        * ∫⁻ v, ENNReal.ofReal (Real.exp (expo (d * l) (actL Y) v)) ∂(sphereLaw (Vec d)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hR := top_pos (show 1 < l ^ 2 by nlinarith)
  rcases {v | (v, Y) ∈ slipSet l T c τ δ Q}.eq_empty_or_nonempty with hA | ⟨v₀, hv₀⟩
  · simp [hA]
  have out : ∀ v, (v, Y) ∈ slipSet l T c τ δ Q → (actL Y).IsSymmetric ∧
      Outlier (actL Y) v (aim l T v (Y - l • tens v v)) (l + 1 / l) (top l) c γ τ := fun v hv => by
    have := goodSet_outlier hv.1 hγ hr h0 hτ
    rwa [sub_add_cancel] at this
  have hS := (out v₀ hv₀).1
  have hn : finrank ℝ (Vec d) = d := finrank_euclideanSpace_fin
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (hS.eigenvalues hn)
  have he : ∀ i, actL Y (hS.eigenvectorBasis hn i) = hS.eigenvalues hn i • hS.eigenvectorBasis hn i :=
    fun i => hS.apply_eigenvectorBasis hn i
  have hgap := (out v₀ hv₀).2.has_gap hS he hmax
  set b := hS.eigenvectorBasis hn
  set q := Q Y with hq
  have hb1 : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
  have hbb : ⟪b i₀, b i₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb1]; norm_num
  have hs0 : ⟪b i₀, q - ⟪q, b i₀⟫ • b i₀⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, hbb, real_inner_comm]; ring
  have hs1 : ‖q - ⟪q, b i₀⟫ • b i₀‖ ≤ 1 := by
    have k1 : ‖q - ⟪q, b i₀⟫ • b i₀‖ ^ 2 = 1 - ⟪q, b i₀⟫ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, hb1, mul_one, Real.norm_eq_abs, sq_abs, hQ1 Y]; ring
    refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
    rw [k1]; nlinarith [sq_nonneg ⟪q, b i₀⟫]
  have mA : MeasurableSet {v | (v, Y) ∈ slipSet l T c τ δ Q} :=
    (measurable_slipSet hd l T c τ δ hQ).preimage (measurable_id.prodMk measurable_const)
  refine hgap.weight (mul_pos hdr (by linarith)) hs0 hs1 mA (by positivity) fun v hv => ?_
  have hv1 : ‖v‖ = 1 := (out v hv).2.nv
  rw [unitize_unit hv1]
  have h5 : δ < |⟪q, v⟫ ^ 2 - top l * leadOv Y q| := hv.2
  rw [hgap.leadOv q] at h5
  exact slip_large hv1 (hQ1 Y) hb1 hδ ((out v hv).2.leading_overlap hS he hmax) h1 h2 h5

/-- The exponent for a unit vector. -/
lemma expo_unit (l : ℝ) {v : Vec d} (hv : ‖v‖ = 1) (Y : Flat d) :
    ENNReal.ofReal (Real.exp (d * l / 2 * ⟪tens v v, Y⟫ - d * l ^ 2 / 4 * ‖v‖ ^ 4))
      = ENNReal.ofReal (Real.exp (-(d * l ^ 2 / 4))) * ENNReal.ofReal (Real.exp (expo (d * l) (actL Y) v)) := by
  have h1 : expo (d * l) (actL Y) v = d * l / 2 * ⟪tens v v, Y⟫ := by
    rw [expo, unitize_unit hv, ← inner_act]; rfl
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, h1, hv]
  congr 2; ring

/-- The probability of the good event with a large difference. -/
lemma slip_good (hd : 0 < d) {l : ℝ} (hl : 1 < l) {T : ℕ} {c τ γ δ : ℝ} (hγ : 0 < γ)
    (hr : c + 4 * γ ≤ l + 1 / l) (h0 : 0 ≤ τ) (hτ : τ ≤ γ) (hδ : 0 < δ) (h1 : τ + 3 * (τ / (4 * γ)) ≤ δ / 2)
    (h2 : τ + 3 * (τ / (4 * γ)) ≤ top l / 2) {Q : Flat d → Vec d} (hQ : Measurable Q) (hQ1 : ∀ Y, ‖Q Y‖ = 1) :
    ∫⁻ v, goeFlat d {W | (v, W + l • tens v v) ∈ slipSet l T c τ δ Q} ∂(sphereLaw (Vec d))
      ≤ ENNReal.ofReal (1 / (d * l * (3 * γ)) / (top l * δ ^ 2 / 32)) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  set C := ENNReal.ofReal (1 / (d * l * (3 * γ)) / (top l * δ ^ 2 / 32))
  set B := slipSet l T c τ δ Q with hB
  have mB : MeasurableSet B := measurable_slipSet hd l T c τ δ hQ
  set w : Vec d → Flat d → ℝ≥0∞ := fun v W =>
    ENNReal.ofReal (Real.exp (d * l / 2 * ⟪tens v v, W⟫ - d * l ^ 2 / 4 * ‖v‖ ^ 4)) with hw
  have mt : Measurable fun p : Vec d × Flat d => tens p.1 p.1 := Measurable.tens' measurable_fst measurable_fst
  have mw : Measurable fun p : Vec d × Flat d => w p.1 p.2 :=
    ((((mt.inner measurable_snd).const_mul _).sub ((measurable_fst.norm.pow_const 4).const_mul _)).exp).ennreal_ofReal
  have mBv : ∀ v, MeasurableSet {Y | (v, Y) ∈ B} := fun v =>
    mB.preimage (measurable_const.prodMk measurable_id)
  have e1 : ∀ v, goeFlat d {W | (v, W + l • tens v v) ∈ B}
      = ∫⁻ W, w v W * B.indicator (fun _ => 1) (v, W) ∂(goeFlat d) := fun v => by
    have mI : Measurable fun W : Flat d => B.indicator (fun _ => (1 : ℝ≥0∞)) (v, W) :=
      (measurable_const.indicator mB).comp (measurable_const.prodMk measurable_id)
    have k1 := goe_shift hd l v (fun W => B.indicator (fun _ => (1 : ℝ≥0∞)) (v, W)) mI
    refine Eq.trans ?_ k1
    have mS : MeasurableSet {W : Flat d | (v, W + l • tens v v) ∈ B} :=
      (mBv v).preimage (measurable_id.add_const _)
    rw [← lintegral_indicator_one mS]
    rfl
  have mF : Measurable fun p : Vec d × Flat d => w p.1 p.2 * B.indicator (fun _ => 1) p :=
    mw.mul (measurable_const.indicator mB)
  set k := ENNReal.ofReal (Real.exp (-(d * l ^ 2 / 4))) with hk
  have e2 : ∀ W, ∫⁻ v, w v W * B.indicator (fun _ => 1) (v, W) ∂(sphereLaw (Vec d))
      ≤ C * ∫⁻ v, w v W ∂(sphereLaw (Vec d)) := fun W => by
    have k1 := slice_weight hd hl hγ hr h0 hτ hδ h1 h2 hQ hQ1 (T := T) W
    have me : Measurable fun v : Vec d => ENNReal.ofReal (Real.exp (expo (d * l) (actL W) v)) :=
      (measurable_expo _ _).exp.ennreal_ofReal
    have mA : MeasurableSet {v | (v, W) ∈ B} := mB.preimage (measurable_id.prodMk measurable_const)
    calc _ ≤ ∫⁻ v, k * {v | (v, W) ∈ B}.indicator
            (fun v => ENNReal.ofReal (Real.exp (expo (d * l) (actL W) v))) v ∂(sphereLaw (Vec d)) := by
          refine lintegral_mono fun v => ?_
          by_cases hv : (v, W) ∈ B
          · rw [indicator_of_mem hv, indicator_of_mem (show v ∈ {v | (v, W) ∈ B} from hv), mul_one]
            exact (expo_unit l hv.1.1 W).le
          · rw [indicator_of_notMem hv, mul_zero]; exact zero_le
      _ = k * ∫⁻ v, {v | (v, W) ∈ B}.indicator
            (fun v => ENNReal.ofReal (Real.exp (expo (d * l) (actL W) v))) v ∂(sphereLaw (Vec d)) :=
          lintegral_const_mul _ (me.indicator mA)
      _ ≤ k * (C * ∫⁻ v, ENNReal.ofReal (Real.exp (expo (d * l) (actL W) v)) ∂(sphereLaw (Vec d))) := by gcongr
      _ = C * ∫⁻ v, k * ENNReal.ofReal (Real.exp (expo (d * l) (actL W) v)) ∂(sphereLaw (Vec d)) := by
          rw [lintegral_const_mul _ me]; ring
      _ = _ := by
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [sphereLaw_norm (E := Vec d)] with v hv
          exact (expo_unit l hv W).symm
  have e3 : ∀ v, ∫⁻ W, w v W ∂(goeFlat d) = 1 := fun v => by
    have k1 := goe_shift hd l v (fun _ => 1) measurable_const
    simp only [lintegral_one, measure_univ, mul_one] at k1
    exact k1.symm
  calc _ = ∫⁻ v, ∫⁻ W, w v W * B.indicator (fun _ => 1) (v, W) ∂(goeFlat d) ∂(sphereLaw (Vec d)) :=
        lintegral_congr e1
    _ = ∫⁻ W, ∫⁻ v, w v W * B.indicator (fun _ => 1) (v, W) ∂(sphereLaw (Vec d)) ∂(goeFlat d) :=
        lintegral_lintegral_swap mF.aemeasurable
    _ ≤ ∫⁻ W, C * ∫⁻ v, w v W ∂(sphereLaw (Vec d)) ∂(goeFlat d) := lintegral_mono e2
    _ = C * ∫⁻ W, ∫⁻ v, w v W ∂(sphereLaw (Vec d)) ∂(goeFlat d) := by
        rw [lintegral_const_mul]
        exact Measurable.lintegral_prod_left' mw
    _ = C * ∫⁻ v, ∫⁻ W, w v W ∂(goeFlat d) ∂(sphereLaw (Vec d)) := by
        rw [lintegral_lintegral_swap (f := fun v W => w v W) mw.aemeasurable]
    _ = C := by simp [e3]

end AdaptiveSpike
