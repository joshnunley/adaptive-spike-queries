import SpikeGirsanov
import SpikeRates

/-! # The law of the spike and of the first columns, from a white Gaussian vector -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- **White hidden vector**, with a weight that depends on the spike. -/
theorem Track.average_weight {T : ℕ} {x n f : ℕ → Vec d} (h : Track T x n f) (hd : 0 < d) (l : ℝ)
    {G : Vec d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (logLR x n l v T)) * G v ∂(sphereLaw (Vec d))
      = ∫⁻ g, ENNReal.ofReal (Real.exp (ell x n f l T g))
          * G (unitize (hid x (fun j => f (2 * j + 1)) l T g)) ∂(stdGaussian (Vec d)) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  set A := hid x (fun j => f (2 * j + 1)) l T with hA
  set B := unhid x (fun j => f (2 * j + 1)) l T with hB
  have hxq : ∀ i j, i ≤ j → j < T → ⟪x i, f (2 * j + 1)⟫ = 0 := fun i j hij hj => h.xq hij hj
  have hAB : ∀ y, A (B y) = y := fun y => hid_unhid hxq y
  have hBA : ∀ y, B (A y) = y := fun y => by
    have h1 : A * B = 1 := LinearMap.ext hAB
    have h2 := _root_.mul_eq_one_comm.1 h1
    exact congrArg (fun C : Vec d →ₗ[ℝ] Vec d => C y) h2
  have hAm : Measurable A := A.continuous_of_finiteDimensional.measurable
  have hBm : Measurable B := B.continuous_of_finiteDimensional.measurable
  have mL := measurable_logLR x n l T
  have hA0 : ∀ y, y ≠ 0 → A y ≠ 0 := fun y hy h0 => hy (by rw [← hBA y, h0, map_zero])
  have hB0 : ∀ y, y ≠ 0 → B y ≠ 0 := fun y hy h0 => hy (by rw [← hAB y, h0, map_zero])
  have key := sphereLaw_projective B A (det_unhid hxq) hAB (fun v =>
    ENNReal.ofReal (‖B v‖ ^ finrank ℝ (Vec d))
      * (ENNReal.ofReal (Real.exp (logLR x n l v T)) * G v)) (by fun_prop)
  have h1 : ∫⁻ v, ENNReal.ofReal ((‖B v‖ ^ finrank ℝ (Vec d))⁻¹)
        * (ENNReal.ofReal (‖B v‖ ^ finrank ℝ (Vec d))
          * (ENNReal.ofReal (Real.exp (logLR x n l v T)) * G v)) ∂(sphereLaw (Vec d))
      = ∫⁻ v, ENNReal.ofReal (Real.exp (logLR x n l v T)) * G v ∂(sphereLaw (Vec d)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [sphereLaw_norm (E := Vec d)] with v hv
    have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; norm_num at hv
    have hp : 0 < ‖B v‖ ^ finrank ℝ (Vec d) := pow_pos (norm_pos_iff.2 (hB0 v hv0)) _
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hp).le, inv_mul_cancel₀ hp.ne']
    simp
  rw [h1] at key
  rw [← key, lintegral_sphereLaw _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [std_ne_zero (E := Vec d)] with g hg
  have hn : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hAn : 0 < ‖A g‖ := norm_pos_iff.2 (hA0 g hg)
  have hu : unitize (A (unitize g)) = unitize (A g) := by
    rw [show A (unitize g) = ‖g‖⁻¹ • A g by simp [unitize], unitize_smul (inv_pos.2 hn)]
  have hBu : ‖B (unitize (A g))‖ = (‖A g‖ / ‖g‖)⁻¹ := by
    rw [unitize, map_smul, hBA, norm_smul, norm_inv, norm_norm, inv_div]; field_simp
  have hr : 0 < ‖A g‖ / ‖g‖ := by positivity
  rw [hu, hBu, finrank_euclideanSpace_fin, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ell,
    ← hA]
  congr 2
  rw [Real.exp_sub, inv_pow, mul_comm, div_eq_mul_inv]
  congr 2
  rw [← Real.log_pow, Real.exp_log (by positivity)]

/-- The vector whose direction is the spike, from a white vector `g` and the first `K` columns. -/
noncomputable def lift (x : ℕ → (ℕ → Vec d) → Vec d) (l : ℝ) (K : ℕ) (p : (ℕ → Vec d) × Vec d) :
    Vec d :=
  hid (fun j => x j p.1) (fun j => frame (fun j => x j p.1) p.1 (2 * j + 1)) l K p.2

/-- The density of the pair with a hidden spike. -/
noncomputable def liftDens (x : ℕ → (ℕ → Vec d) → Vec d) (l : ℝ) (K : ℕ) (p : (ℕ → Vec d) × Vec d) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ell (fun j => x j p.1) p.1 (frame (fun j => x j p.1) p.1) l K p.2))

section Start

variable {x : ℕ → (ℕ → Vec d) → Vec d} (hx : ∀ j, Measurable (x j)) (hb : ∀ j, Before j (x j)) {K : ℕ}
  (ho : ∀ n, Ortho (fun j => x j n) K) (l : ℝ)
include hx

lemma measurable_liftDens : Measurable (liftDens x l K) := by
  have h1 := Measurable.ell' (α := (ℕ → Vec d) × Vec d) (x := fun p j => x j p.1)
    (n := fun p => p.1) (f := fun p => frame (fun j => x j p.1) p.1) (g := fun p => p.2)
    (fun i => (hx i).comp measurable_fst) (fun _ => (measurable_frame hx _).comp measurable_fst)
    measurable_snd (fun i => (measurable_pi_apply i).comp measurable_fst) l K
  exact (Real.measurable_exp.comp h1).ennreal_ofReal

lemma measurable_lift : Measurable (lift x l K) :=
  Measurable.hid' (α := (ℕ → Vec d) × Vec d) (x := fun p j => x j p.1)
    (q := fun p j => frame (fun j => x j p.1) p.1 (2 * j + 1))
    (fun i => (hx i).comp measurable_fst) (fun _ => (measurable_frame hx _).comp measurable_fst)
    measurable_snd l K

include hb ho

/-- The law of the spike and the first `K` columns, as a weighted law of a white pair. -/
theorem hidden_pair (hK : 2 * K ≤ d) (hd : 0 < d) {F : Vec d × (ℕ → Vec d) → ℝ≥0∞} (hF : Measurable F)
    (hFb : ∀ v, Before K fun n => F (v, n)) :
    ∫⁻ p, F p ∂(hiddenLaw x l)
      = ∫⁻ p, liftDens x l K p * F (unitize (lift x l K p), p.1) ∂(pairLaw d) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  have mL : Measurable fun p : Vec d × (ℕ → Vec d) => logLR (fun j => x j p.2) p.2 l p.1 K :=
    Measurable.logLR' (α := Vec d × (ℕ → Vec d)) (x := fun p j => x j p.2) (n := fun p => p.2)
      (v := fun p => p.1) (fun i => (hx i).comp measurable_snd)
      (fun i => (measurable_pi_apply i).comp measurable_snd) measurable_fst l K
  have mD := measurable_liftDens (K := K) hx l
  have mA := measurable_lift (K := K) hx l
  have mF : Measurable fun p : (ℕ → Vec d) × Vec d => F (unitize (lift x l K p), p.1) :=
    hF.comp ((measurable_unitize.comp mA).prodMk measurable_fst)
  have h1 : ∫⁻ p, liftDens x l K p * F (unitize (lift x l K p), p.1) ∂(pairLaw d)
      = ∫⁻ n, ∫⁻ g, liftDens x l K (n, g) * F (unitize (lift x l K (n, g)), n)
        ∂(stdGaussian (Vec d)) ∂(draws (stdGaussian (Vec d))) :=
    lintegral_prod _ (mD.mul mF).aemeasurable
  rw [h1, lintegral_hidden hx hb hd l ho hF hFb, lintegral_lintegral_swap
    (((Real.measurable_exp.comp mL).ennreal_ofReal.mul hF).aemeasurable)]
  refine lintegral_congr fun n => ?_
  exact (track_frame hK n (ho n)).average_weight hd l (hF.comp (measurable_id.prodMk measurable_const))

/-- **The first columns with a hidden spike** are close to a white pair, on events where the density is
at least `exp (-ε)` outside of a small set. -/
theorem hidden_close (hK : 2 * K ≤ d) (hd : 0 < d) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {Bd : Set ((ℕ → Vec d) × Vec d)} (hB : pairLaw d Bd ≤ ENNReal.ofReal δ)
    (hle : ∀ p ∉ Bd, ENNReal.ofReal (Real.exp (-ε)) ≤ liftDens x l K p)
    {S : Set (Vec d × (ℕ → Vec d))} (hS : MeasurableSet S)
    (hSb : ∀ v, Before K fun n => (v, n) ∈ S) :
    hiddenLaw x l S ≤ pairLaw d {p | (unitize (lift x l K p), p.1) ∈ S} + ENNReal.ofReal (ε + δ) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  have hP := hiddenLaw_prob hx hd l
  have mA := measurable_lift (K := K) hx l
  have mP : Measurable fun p : (ℕ → Vec d) × Vec d => (unitize (lift x l K p), p.1) :=
    (measurable_unitize.comp mA).prodMk measurable_fst
  have h1 : ∫⁻ p, Sᶜ.indicator 1 p ∂(hiddenLaw x l) = ∫⁻ p, liftDens x l K p
      * Sᶜ.indicator 1 (unitize (lift x l K p), p.1) ∂(pairLaw d) :=
    hidden_pair hx hb ho l hK hd (measurable_one.indicator hS.compl) fun v n n' hn => by
      have h2 := hSb v n n' hn
      simp only [eq_iff_iff] at h2
      by_cases h3 : (v, n) ∈ S
      · simp [h3, h2.1 h3]
      · simp [h3, mt h2.2 h3]
  rw [lintegral_indicator_one hS.compl] at h1
  set S' : Set ((ℕ → Vec d) × Vec d) := {p | (unitize (lift x l K p), p.1) ∈ S} with hS'
  have mS' : MeasurableSet S' := mP hS
  set Bm := toMeasurable (pairLaw d) Bd with hBm
  have mBm : MeasurableSet Bm := measurableSet_toMeasurable _ _
  have hBm1 : pairLaw d Bm ≤ ENNReal.ofReal δ := (measure_toMeasurable _).trans_le hB
  have h2 : ENNReal.ofReal (Real.exp (-ε)) * pairLaw d (S'ᶜ \ Bm) ≤ hiddenLaw x l Sᶜ := by
    rw [h1, ← setLIntegral_const]
    refine le_trans (setLIntegral_mono' (mS'.compl.diff mBm) fun p hp => ?_)
      (setLIntegral_le_lintegral _ _)
    have h3 : (unitize (lift x l K p), p.1) ∈ Sᶜ := hp.1
    rw [Set.indicator_of_mem h3, Pi.one_apply, mul_one]
    exact hle p fun h => hp.2 (subset_toMeasurable _ _ h)
  have h3 : 1 ≤ pairLaw d S' + pairLaw d Bm + pairLaw d (S'ᶜ \ Bm) := by
    rw [← measure_univ (μ := pairLaw d)]
    refine (measure_mono fun p _ => ?_).trans
      ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
    by_cases h4 : p ∈ S'
    · exact Or.inl (Or.inl h4)
    · by_cases h5 : p ∈ Bm
      · exact Or.inl (Or.inr h5)
      · exact Or.inr ⟨h4, h5⟩
  have h4 : hiddenLaw x l S + hiddenLaw x l Sᶜ = 1 := by
    rw [measure_add_measure_compl hS, measure_univ]
  set a := pairLaw d (S'ᶜ \ Bm) with ha
  have ha1 : a ≤ 1 := prob_le_one
  have h5 : a ≤ hiddenLaw x l Sᶜ + ENNReal.ofReal ε := by
    have h6 : 1 ≤ ENNReal.ofReal (Real.exp (-ε)) + ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le hε, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-ε)])
    calc a ≤ (ENNReal.ofReal (Real.exp (-ε)) + ENNReal.ofReal ε) * a := le_mul_of_one_le_left' h6
      _ = ENNReal.ofReal (Real.exp (-ε)) * a + ENNReal.ofReal ε * a := add_mul _ _ _
      _ ≤ _ := add_le_add h2 (mul_le_of_le_one_right' ha1)
  have h7 : hiddenLaw x l S + hiddenLaw x l Sᶜ
      ≤ pairLaw d S' + ENNReal.ofReal (ε + δ) + hiddenLaw x l Sᶜ := by
    rw [h4, ENNReal.ofReal_add hε hδ]
    refine h3.trans ?_
    calc _ ≤ pairLaw d S' + ENNReal.ofReal δ + (hiddenLaw x l Sᶜ + ENNReal.ofReal ε) := by gcongr
      _ = _ := by ring
  exact (ENNReal.add_le_add_iff_right (measure_ne_top _ _)).1 h7

end Start

end AdaptiveSpike
