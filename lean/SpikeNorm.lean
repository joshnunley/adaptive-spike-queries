import SpikeTri

/-! # The norm of the Gaussian orthogonal ensemble -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

section Chi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma std_exp_norm {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (δ / (2 * (1 + δ)) * ‖z‖ ^ 2)) ∂(stdGaussian E)
      = ENNReal.ofReal ((1 + δ) ^ (finrank ℝ E / 2 : ℝ)) := by
  rw [lintegral_std _ (by fun_prop)]
  have hb : 0 < 1 / (2 * (1 + δ)) := by positivity
  have h1 : ∀ x : E, ENNReal.ofReal (gaussDensity x) * ENNReal.ofReal (Real.exp (δ / (2 * (1 + δ)) * ‖x‖ ^ 2))
      = ENNReal.ofReal ((gaussNorm E)⁻¹ * Real.exp (-(1 / (2 * (1 + δ))) * ‖x‖ ^ 2)) := fun x => by
    rw [← ENNReal.ofReal_mul (gaussDensity_nonneg x), gaussDensity, mul_assoc, ← Real.exp_add]
    congr 3
    field_simp; ring
  simp_rw [h1]
  have hi : Integrable fun x : E => Real.exp (-(1 / (2 * (1 + δ))) * ‖x‖ ^ 2) := by
    by_contra h
    have h2 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hb
    rw [integral_undef h] at h2
    have : 0 < (Real.pi / (1 / (2 * (1 + δ)))) ^ (finrank ℝ E / 2 : ℝ) := by positivity
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (ae_of_all _ fun x => by
      have := gaussNorm_pos (E := E); positivity),
    integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  congr 1
  have h3 : Real.pi / (1 / (2 * (1 + δ))) = Real.pi / (1 / 2) * (1 + δ) := by field_simp
  have h4 : 0 < (Real.pi / (1 / 2)) ^ (finrank ℝ E / 2 : ℝ) := by positivity
  rw [h3, Real.mul_rpow (by positivity) (by positivity), gaussNorm, inv_mul_cancel_left₀ h4.ne']

/-- The squared norm of a white Gaussian vector is rarely much larger than the dimension. -/
lemma std_norm_large {δ : ℝ} (hδ : 0 < δ) :
    stdGaussian E {z | (1 + δ) * finrank ℝ E ≤ ‖z‖ ^ 2}
      ≤ ENNReal.ofReal (((1 + δ) * Real.exp (-δ)) ^ (finrank ℝ E / 2 : ℝ)) := by
  set n : ℝ := (finrank ℝ E : ℝ) with hn
  have h1 := markov_tail (stdGaussian E) (F := fun z => Real.exp (δ / (2 * (1 + δ)) * ‖z‖ ^ 2)) (by fun_prop)
    (Real.exp_pos (δ * n / 2)) (std_exp_norm hδ).le
  refine (measure_mono fun z hz => ?_).trans (h1.trans_eq ?_)
  · have hz : (1 + δ) * n ≤ ‖z‖ ^ 2 := hz
    change Real.exp _ ≤ Real.exp _
    rw [Real.exp_le_exp]
    calc δ * n / 2 = δ / (2 * (1 + δ)) * ((1 + δ) * n) := by field_simp
      _ ≤ _ := by gcongr
  · congr 1
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring

end Chi

variable {d : ℕ}

/-- The matrix as a linear map. -/
noncomputable def actL (W : Flat d) : Vec d →ₗ[ℝ] Vec d where
  toFun := act W
  map_add' := act_add W
  map_smul' := act_smul W

@[simp] lemma actL_apply (W : Flat d) (y : Vec d) : actL W y = act W y := rfl

lemma goe_symmetric : ∀ᵐ W ∂(goeFlat d), (actL W).IsSymmetric := by
  have h1 : ∀ W : Flat d, flip W = W → (actL W).IsSymmetric := fun W hW x y => by
    change ⟪act W x, y⟫ = ⟪x, act W y⟫
    rw [real_inner_comm, inner_act, inner_act, ← tens_flip, hW]
  have h2 : ∀ᵐ W ∂(goeFlat d), flip W = W := by
    have m : MeasurableSet {W : Flat d | flip W = W} := measurableSet_eq_fun measurable_flip measurable_id
    refine (ae_map_iff measurable_symm.aemeasurable m).2 ?_
    refine ae_of_all _ fun Z => flat_ext fun y z => ?_
    rw [tens_flip, tens_symm, tens_symm, add_comm]
  exact h2.mono h1

section Krylov

/-- The rule that starts at `u` and orthonormalizes the replies. -/
noncomputable def krule (u : Vec d) (j : ℕ) (r : ℕ → Vec d) : Vec d := kry u r j

lemma krule_exposure (u : Vec d) : Exposure (krule u) where
  meas j := measurable_kry measurable_const (fun i => measurable_pi_apply i) j
  causal j := kry_before u j
  ortho r := kry_ortho u r

/-- The Krylov basis of the matrix `W` that starts at `u`. -/
noncomputable def krylov (u : Vec d) (W : Flat d) : ℕ → Vec d := kry u (run (krule u) W d)

lemma krylov_ortho (u : Vec d) (W : Flat d) : Ortho (krylov u W) d := kry_ortho u _

lemma krylov_zero {u : Vec d} (hu : ‖u‖ = 1) (W : Flat d) : krylov u W 0 = u := kry_zero hu _

lemma krylov_reply (u : Vec d) (W : Flat d) {i : ℕ} (hi : i < d) :
    run (krule u) W d i = act W (krylov u W i) := by
  rw [run_of_lt _ _ hi]
  congr 1
  exact kry_before u i _ _ fun m hm => run_agree _ _ hm (by omega)

lemma krylov_tri (u : Vec d) {W : Flat d} (hW : (actL W).IsSymmetric) : Tri (actL W) (krylov u W) where
  symm := hW
  ortho := krylov_ortho u W
  next i hi := by
    rw [actL_apply, ← krylov_reply u W (by omega)]
    exact kry_col u _ hi

/-- The basis along the replies generated from fresh columns. -/
noncomputable def kfresh (u : Vec d) (i : ℕ) (n : ℕ → Vec d) : Vec d :=
  krule u i (simR (krule u) n i)

lemma kfresh_before (u : Vec d) (i : ℕ) : Before i (kfresh u i) := fun n n' hn =>
  congrArg (krule u i) (simR_before (krule u) i n n' hn)

lemma measurable_kfresh (u : Vec d) (i : ℕ) : Measurable (kfresh u i) :=
  ((krule_exposure u).meas i).comp (measurable_simR (α := ℕ → Vec d)
    (X := fun j _ => krule u j) (fun j => ((krule_exposure u).meas j).comp measurable_snd) measurable_id i)

lemma kfresh_eq (u : Vec d) (n : ℕ → Vec d) {i : ℕ} (hi : i ≤ d) :
    kry u (simR (krule u) n d) i = kfresh u i n :=
  kry_before u i _ _ fun m hm => simR_agree _ n (by omega) hm

lemma kfresh_ortho (u : Vec d) (n : ℕ → Vec d) : Ortho (fun i => kfresh u i n) d :=
  (kry_ortho u (simR (krule u) n d)).congr fun _ hi => (kfresh_eq u n hi.le).symm

lemma kfresh_parts (u : Vec d) (n : ℕ → Vec d) {i : ℕ} (hi : i < d) :
    ⟪kry u (simR (krule u) n d) i, simR (krule u) n d i⟫ = (√d)⁻¹ * (√2 * ⟪n i, kfresh u i n⟫) ∧
      resid (kry u (simR (krule u) n d)) (i + 1) (simR (krule u) n d i)
        = (√d)⁻¹ • resid (fun i => kfresh u i n) (i + 1) (n i) := by
  have h1 := (kfresh_ortho u n).mono (show i + 1 ≤ d by omega)
  have h2 : simR (krule u) n d i = ∑ m ∈ Finset.range i,
      ⟪simR (krule u) n i m, krule u i (simR (krule u) n i)⟫ • kfresh u m n
        + column (resid (fun i => kfresh u i n) i) (kfresh u i n) (n i) := by
    rw [simR_last _ n hi, reply]
    have h3 : ∀ m < i, krule u m (simR (krule u) n i) = kfresh u m n := fun m hm =>
      kry_before u m _ _ fun k hk => simR_agree _ n (by omega) hk
    rw [resid_congr (g := fun i => kfresh u i n) (fun m hm => h3 m hm)]
    congr 1
    exact Finset.sum_congr rfl fun m hm => by rw [h3 m (Finset.mem_range.1 hm)]
  have h4 := column_parts h1 (fun m => ⟪simR (krule u) n i m, krule u i (simR (krule u) n i)⟫) (n i)
  rw [← h2] at h4
  rw [kfresh_eq u n hi.le, resid_congr (g := fun i => kfresh u i n) (fun m hm => kfresh_eq u n (by omega))]
  exact h4

/-- Events of the replies have the same probability under the matrix and under fresh columns. -/
lemma krylov_event (hd : 0 < d) (u : Vec d) {N : Set (ℕ → Vec d)} (hN : MeasurableSet N) :
    goeFlat d {W | run (krule u) W d ∈ N}
      = draws (stdGaussian (Vec d)) {n | simR (krule u) n d ∈ N} := by
  have m1 : Measurable fun W => run (krule u) W d :=
    (measurable_run (α := Unit) (q := fun j _ => krule u j)
      (fun j => ((krule_exposure u).meas j).comp measurable_snd) d).comp
      (measurable_const.prodMk measurable_id : Measurable fun W : Flat d => ((), W))
  have m2 : Measurable fun n => simR (krule u) n d := measurable_simR (α := ℕ → Vec d)
    (X := fun j _ => krule u j) (fun j => ((krule_exposure u).meas j).comp measurable_snd) measurable_id d
  have h := goe_expose hd (krule_exposure u) le_rfl (fun p => N.indicator 1 p.1)
    ((measurable_one.indicator hN).comp measurable_fst)
  simp only [lintegral_const, measure_univ, mul_one] at h
  exact (lintegral_indicator_one (m1 hN)).symm.trans (h.trans (lintegral_indicator_one (m2 hN)))

/-- An event of one fresh column, given the direction explored at its date. -/
lemma kfresh_event (u : Vec d) (i : ℕ) {S : Set (Vec d × Vec d)} (hS : MeasurableSet S) {c : ℝ≥0∞}
    (h : ∀ n, stdGaussian (Vec d) {z | (kfresh u i n, z) ∈ S} ≤ c) :
    draws (stdGaussian (Vec d)) {n | (kfresh u i n, n i) ∈ S} ≤ c := by
  have m1 : MeasurableSet {n : ℕ → Vec d | (kfresh u i n, n i) ∈ S} :=
    ((measurable_kfresh u i).prodMk (measurable_pi_apply i)) hS
  rw [← pair_fst m1]
  exact fresh_event (kfresh_before u i) (measurable_kfresh u i) hS h

lemma kfresh_diag (u : Vec d) {i : ℕ} (hi : i < d) {X : ℝ} (hX : 0 ≤ X) :
    draws (stdGaussian (Vec d)) {n | X < |⟪n i, kfresh u i n⟫|}
      ≤ ENNReal.ofReal (2 * Real.exp (-X ^ 2 / 2)) := by
  have mS : MeasurableSet {p : Vec d × Vec d | X < |⟪p.2, p.1⟫|} :=
    measurableSet_lt measurable_const (by fun_prop)
  refine kfresh_event u i (S := {p | X < |⟪p.2, p.1⟫|}) mS fun n => ?_
  have hn : ‖kfresh u i n‖ = 1 := (kfresh_ortho u n).norm hi
  have mT : MeasurableSet {z : Vec d | X < |⟪z, kfresh u i n⟫|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h1 : stdGaussian (Vec d) {z | X < |⟪z, kfresh u i n⟫|} = gaussianReal 0 1 {r | X < |r|} := by
    have mR : MeasurableSet {r : ℝ | X < |r|} := measurableSet_lt measurable_const (by fun_prop)
    have h2 := lintegral_std_inner (kfresh u i n) ({r : ℝ | X < |r|}.indicator 1) (measurable_one.indicator mR)
    simp only [hn, one_mul] at h2
    rw [lintegral_indicator_one mR] at h2
    rw [← h2, ← lintegral_indicator_one mT]
    refine lintegral_congr fun z => ?_
    simp only [indicator, mem_ofPred_eq, real_inner_comm z, Pi.one_apply]
  exact h1.trans_le (gauss_tail hX)

lemma kfresh_len (i : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    draws (stdGaussian (Vec d)) {n | (1 + δ) * d ≤ ‖n i‖ ^ 2}
      ≤ ENNReal.ofReal (((1 + δ) * Real.exp (-δ)) ^ (d / 2 : ℝ)) := by
  refine kfresh_event 0 i (S := {p | (1 + δ) * d ≤ ‖p.2‖ ^ 2})
    (measurableSet_le measurable_const (by fun_prop)) fun n => ?_
  have h := std_norm_large (E := Vec d) hδ
  rw [finrank_euclideanSpace_fin] at h
  exact h

/-- The entries of the tridiagonal form are all small, resp. at most a little above one. -/
lemma krylov_entries (hd : 0 < d) (u : Vec d) {τ : ℝ} (hτ : 0 < τ) :
    goeFlat d {W | ¬ ∀ i < d, |diagT (actL W) (krylov u W) i| ≤ τ ∧ offT (actL W) (krylov u W) i ≤ 1 + τ}
      ≤ ENNReal.ofReal (d * (2 * Real.exp (-τ ^ 2 / 4) ^ d + √((1 + τ) * Real.exp (-τ)) ^ d)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdr
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  set N : Set (ℕ → Vec d) := {r | ¬ ∀ i < d, |⟪kry u r i, r i⟫| ≤ τ ∧ ‖resid (kry u r) (i + 1) (r i)‖ ≤ 1 + τ}
    with hN
  have mk : ∀ i, Measurable fun r : ℕ → Vec d => kry u r i := fun i =>
    measurable_kry measurable_const (fun i => measurable_pi_apply i) i
  have mk' : Measurable fun r : ℕ → Vec d => kry u r := measurable_pi_iff.2 mk
  have mN : MeasurableSet N := by
    have e : N = (⋂ i, ⋂ (_ : i < d), {r : ℕ → Vec d | |⟪kry u r i, r i⟫| ≤ τ ∧
        ‖resid (kry u r) (i + 1) (r i)‖ ≤ 1 + τ})ᶜ := by
      ext r; simp only [hN, mem_ofPred_eq, mem_compl_iff, mem_iInter]
    rw [e]
    refine MeasurableSet.compl (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_)
    exact (measurableSet_le ((Measurable.inner (𝕜 := ℝ) (mk i) (measurable_pi_apply i)).abs) measurable_const).inter
      (measurableSet_le (Measurable.resid' mk' (measurable_pi_apply i) (i + 1)).norm measurable_const)
  have h1 : {W | ¬ ∀ i < d, |diagT (actL W) (krylov u W) i| ≤ τ ∧ offT (actL W) (krylov u W) i ≤ 1 + τ}
      = {W | run (krule u) W d ∈ N} := by
    ext W
    simp only [hN, mem_ofPred_eq, not_iff_not]
    refine forall₂_congr fun i hi => ?_
    simp only [diagT, offT, actL_apply, ← krylov_reply u W hi]
    rfl
  rw [h1, krylov_event hd u mN]
  have hsub : {n | simR (krule u) n d ∈ N} ⊆ ⋃ i ∈ Finset.range d,
      ({n : ℕ → Vec d | τ * √d / √2 < |⟪n i, kfresh u i n⟫|} ∪ {n | (1 + τ) * d ≤ ‖n i‖ ^ 2}) := by
    intro n hn
    by_contra hcon
    simp only [mem_iUnion, Finset.mem_range, not_exists, mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hcon
    refine hn fun i hi => ?_
    obtain ⟨c1, c2⟩ := hcon i hi
    obtain ⟨p1, p2⟩ := kfresh_parts u n hi
    rw [p1, p2]
    constructor
    · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hsd), abs_of_pos hs2]
      calc (√(d : ℝ))⁻¹ * (√2 * |⟪n i, kfresh u i n⟫|) ≤ (√(d : ℝ))⁻¹ * (√2 * (τ * √d / √2)) := by gcongr
        _ = τ := by field_simp
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsd)]
      have h2 : ‖resid (fun i => kfresh u i n) (i + 1) (n i)‖ ≤ ‖n i‖ := by
        have h3 := ((kfresh_ortho u n).mono (show i + 1 ≤ d by omega)).norm_resid (n i)
        refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
        rw [h3]
        linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range (i + 1)) => sq_nonneg ⟪kfresh u m n, n i⟫]
      have h4 : ‖n i‖ ≤ (1 + τ) * √d := by
        refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
        rw [mul_pow, Real.sq_sqrt hdr.le]
        nlinarith
      rw [inv_mul_le_iff₀ hsd, mul_comm]
      exact h2.trans h4
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hκ : 0 < (1 + τ) * Real.exp (-τ) := by positivity
  have key : ∀ i ∈ Finset.range d, draws (stdGaussian (Vec d))
      ({n : ℕ → Vec d | τ * √d / √2 < |⟪n i, kfresh u i n⟫|} ∪ {n | (1 + τ) * d ≤ ‖n i‖ ^ 2})
      ≤ ENNReal.ofReal (2 * Real.exp (-τ ^ 2 / 4) ^ d + √((1 + τ) * Real.exp (-τ)) ^ d) := by
    intro i hi
    refine (measure_union_le _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((kfresh_diag u (Finset.mem_range.1 hi) (by positivity)).trans_eq ?_)
      ((kfresh_len i hτ).trans_eq ?_)
    · congr 2
      rw [← Real.exp_nat_mul, div_pow, mul_pow, Real.sq_sqrt hdr.le, Real.sq_sqrt (by norm_num)]
      congr 1; ring
    · congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hκ.le]
      congr 1; ring
  refine (Finset.sum_le_sum key).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul hdr.le, ENNReal.ofReal_natCast]

/-- The matrix is symmetric and its norm is at most `ρ + 1 / ρ`. -/
def Bounded (ρ : ℝ) (W : Flat d) : Prop :=
  (actL W).IsSymmetric ∧ ∀ y, ‖actL W y‖ ≤ (ρ + 1 / ρ) * ‖y‖

/-- **The norm of the Gaussian orthogonal ensemble** is at most `2 + o(1)` in probability. -/
theorem goe_norm {ρ ε : ℝ} (hρ : 1 < ρ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, goeFlat d {W | ¬ Bounded ρ W} ≤ ENNReal.ofReal ε := by
  have h2 : 2 < ρ + 1 / ρ := by
    have h3 : ρ + 1 / ρ - 2 = (ρ - 1) ^ 2 / ρ := by field_simp; ring
    have h4 : 0 < (ρ - 1) ^ 2 / ρ := by have : 0 < ρ - 1 := by linarith
                                        positivity
    linarith
  set τ := (ρ + 1 / ρ - 2) / 3 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  have r1 : Real.exp (-τ ^ 2 / 4) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith [sq_pos_of_pos hτ0]
  have r2 : √((1 + τ) * Real.exp (-τ)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_lt_exp hτ0.ne']
  have t1 := (tendsto_self_mul_const_pow_of_lt_one (Real.exp_pos _).le r1).const_mul 2
  have t2 := t1.add (tendsto_self_mul_const_pow_of_lt_one (Real.sqrt_nonneg _) r2)
  rw [mul_zero, add_zero] at t2
  obtain ⟨D, hD⟩ := eventually_atTop.1 (t2.eventually (ge_mem_nhds hε))
  refine ⟨max D 1, fun d hd => ?_⟩
  have hd0 : 0 < d := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hd)
  have hD' := hD d ((le_max_left _ _).trans hd)
  have h5 := krylov_entries hd0 0 hτ0
  have h6 : goeFlat d {W | ¬ (actL W).IsSymmetric} = 0 := goe_symmetric
  have hsub : {W : Flat d | ¬ Bounded ρ W} ⊆ {W | ¬ (actL W).IsSymmetric}
      ∪ {W | ¬ ∀ i < d, |diagT (actL W) (krylov 0 W) i| ≤ τ ∧ offT (actL W) (krylov 0 W) i ≤ 1 + τ} := by
    intro W hW
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    obtain ⟨c1, c2⟩ := hcon
    refine hW ⟨c1, fun y => ?_⟩
    refine ((krylov_tri 0 c1).norm_le hτ0.le (by linarith) (fun i hi => (c2 i hi).1)
      (fun i hi => (c2 i hi).2) y).trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _))
    rw [hτ]; ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [h6, zero_add]
  refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans (le_of_eq ?_) hD'
  ring

end Krylov

end AdaptiveSpike
