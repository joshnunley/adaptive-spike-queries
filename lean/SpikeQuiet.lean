import SpikeOdds
import SpikeLogistic

/-! # The typical event for the columns under a hidden spike -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The typical size of the Gaussian parts of the columns and of the external parts of the queries. -/
structure Quiet (T : ℕ) (x : ℕ → (ℕ → Vec d) → Vec d) (l X : ℝ) (p : Vec d × (ℕ → Vec d)) : Prop where
  unit : ‖p.1‖ = 1
  dir : ∀ j < T, |⟪noiseAt x l j p, resid (frame (fun j => x j p.2) p.2) (2 * j + 1) p.1⟫|
    ≤ X * ‖resid (frame (fun j => x j p.2) p.2) (2 * j + 1) p.1‖
  len : ∀ j < T, |‖noiseAt x l j p‖ ^ 2 - d| ≤ X * √d
  old : ∀ j < T, ‖noiseAt x l j p - resid (frame (fun j => x j p.2) p.2) (2 * j + 1) (noiseAt x l j p)‖
    ≤ X
  ext : ∀ j < T, ⟪frame (fun j => x j p.2) p.2 (2 * j), p.1⟫ ^ 2 ≤ X ^ 2 / d

section Prob

variable {x : ℕ → (ℕ → Vec d) → Vec d} (hx : ∀ j, Measurable (x j)) (hb : ∀ j, Before j (x j)) {T : ℕ}
  (ho : ∀ n, Ortho (fun j => x j n) T) (l : ℝ)
include hx hb ho

lemma cutFrame_resid (j : ℕ) (n : ℕ → Vec d) : resid (cutFrame x j n) (2 * j + 1)
    = resid (frame (fun j => x j n) n) (2 * j + 1) := resid_congr fun i hi => if_pos (by omega)

lemma cutFrame_before (j : ℕ) : Before j (cutFrame x j) := fun n n' hn => by
  funext i
  unfold cutFrame
  split_ifs with h
  · exact frame_agree (j := j) (fun i _ => hb i) hn h
  · rfl

lemma measurable_cutFrame (j : ℕ) : Measurable (cutFrame x j) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold cutFrame
  split_ifs
  · exact measurable_frame hx i
  · exact measurable_const

lemma quiet_dir (hd : 0 < d) {X : ℝ} (hX : 0 < X) (j : ℕ) :
    hiddenLaw x l {p | X * ‖resid (frame (fun j => x j p.2) p.2) (2 * j + 1) p.1‖
      < |⟪noiseAt x l j p, resid (frame (fun j => x j p.2) p.2) (2 * j + 1) p.1⟫|}
      ≤ ENNReal.ofReal (1 / X ^ 2) := by
  have m1 : Measurable fun p : Vec d × (ℕ → Vec d) => resid (cutFrame x j p.2) (2 * j + 1) p.1 :=
    Measurable.resid' ((measurable_cutFrame hx hb ho j).comp measurable_snd) measurable_fst _
  have mi : Measurable fun p : Vec d × Vec d => ⟪p.2, p.1⟫ :=
    Measurable.inner (𝕜 := ℝ) measurable_snd measurable_fst
  have h1 := hidden_event hx hb hd l j m1 (fun v n n' hn => by
      simp only [cutFrame_before hx hb ho j n n' hn])
    (S := {p : Vec d × Vec d | X * ‖p.1‖ < |⟪p.2, p.1⟫|})
    (measurableSet_lt (by fun_prop) (by fun_prop)) (c := ENNReal.ofReal (1 / X ^ 2)) fun p => ?_
  · simpa only [cutFrame_resid hx hb ho, Set.mem_ofPred_eq] using h1
  · generalize resid (cutFrame x j p.2) (2 * j + 1) p.1 = y
    by_cases hy : y = 0
    · subst hy; simp
    · have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
      have h2 := std_cheb y hX (by positivity : 0 < ‖y‖ ^ 2) le_rfl
      rw [Real.sqrt_sq hy0.le] at h2
      simpa only [real_inner_comm, Set.mem_ofPred_eq] using h2

lemma quiet_len (hd : 0 < d) {X : ℝ} (hX : 0 < X) (j : ℕ) :
    hiddenLaw x l {p | X * √d < |‖noiseAt x l j p‖ ^ 2 - d|} ≤ ENNReal.ofReal (96 / X ^ 2) := by
  have h1 := hidden_event hx hb hd l j (f := fun _ => ()) measurable_const (fun v n n' hn => rfl)
    (S := {p : Unit × Vec d | X * √d < |‖p.2‖ ^ 2 - d|})
    (measurableSet_lt (by fun_prop) (by fun_prop)) (c := ENNReal.ofReal (96 / X ^ 2)) fun p => ?_
  · exact h1
  · exact (measure_mono fun z hz => le_of_lt (α := ℝ) hz).trans (std_norm_cheb hd hX)

lemma quiet_old (hT : 2 * T ≤ d) (hd : 0 < d) {X : ℝ} (hX : 0 < X) {j : ℕ} (hj : j < T) :
    hiddenLaw x l {p | X < ‖noiseAt x l j p
      - resid (frame (fun j => x j p.2) p.2) (2 * j + 1) (noiseAt x l j p)‖}
      ≤ ENNReal.ofReal (2 * T / X ^ 2) := by
  have := measurable_resid (d := d) (2 * j + 1)
  have h1 := hidden_event hx hb hd l j (f := fun p => cutFrame x j p.2)
    ((measurable_cutFrame hx hb ho j).comp measurable_snd)
    (fun v n n' hn => cutFrame_before hx hb ho j n n' hn)
    (S := {p : (ℕ → Vec d) × Vec d | X < ‖p.2 - resid p.1 (2 * j + 1) p.2‖})
    (measurableSet_lt measurable_const (by fun_prop)) (c := ENNReal.ofReal (2 * T / X ^ 2))
    fun p => ?_
  · simpa only [cutFrame_resid hx hb ho, Set.mem_ofPred_eq] using h1
  · have m1 : Measurable fun z : Vec d => resid (cutFrame x j p.2) (2 * j + 1) z :=
      Measurable.resid' measurable_const measurable_id _
    have hof : Ortho (cutFrame x j p.2) (2 * j + 1) :=
      ((track_frame hT p.2 (ho p.2)).of.mono (show 2 * j + 1 ≤ 2 * T by omega)).congr fun i hi =>
        if_pos (by omega)
    have h2 := markov_tail (stdGaussian (Vec d))
      (F := fun z => ‖z - resid (cutFrame x j p.2) (2 * j + 1) z‖ ^ 2)
      (by fun_prop) (show 0 < X ^ 2 by positivity) (C := 2 * T) (by
        rw [std_span_second hof, ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 2 * j + 1 ≤ 2 * T := by omega
        exact_mod_cast this)
    refine (measure_mono fun z hz => ?_).trans h2
    exact pow_le_pow_left₀ hX.le (le_of_lt hz) 2

lemma quiet_ext (hT : 4 * T ≤ d) {X : ℝ} (hX : 0 < X) {j : ℕ} (hj : j < T) :
    hiddenLaw x l {p | X ^ 2 / d < ⟪frame (fun j => x j p.2) p.2 (2 * j), p.1⟫ ^ 2}
      ≤ ENNReal.ofReal (2 / X ^ 2) := by
  have hd : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have htr := fun n => track_frame (by omega : 2 * T ≤ d) n (ho n)
  have h1 := hidden_blind hx hb (T := j) (fun n => (ho n).mono hj.le) (by omega) l
    (w := fun n => frame (fun j => x j n) n (2 * j)) (measurable_frame hx _)
    (fun n n' hn => frame_agree (j := j) (fun i _ => hb i) hn le_rfl)
    (fun n => (htr n).of.norm (i := 2 * j) (by omega))
    (fun n i hi => (htr n).of.ne (i := i) (j := 2 * j) (by omega) (by omega) (by omega))
  have m1 : Measurable fun p : Vec d × (ℕ → Vec d) => ⟪frame (fun j => x j p.2) p.2 (2 * j), p.1⟫ :=
    Measurable.inner (𝕜 := ℝ) ((measurable_frame hx _).comp measurable_snd) measurable_fst
  have h2 : (d : ℝ) / 2 ≤ d - 2 * j := by
    have : ((4 * j : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : 4 * j ≤ d)
    push_cast at this; linarith
  have h3 : ∫⁻ p, ENNReal.ofReal (⟪frame (fun j => x j p.2) p.2 (2 * j), p.1⟫ ^ 2) ∂(hiddenLaw x l)
      ≤ ENNReal.ofReal (2 / d) := by
    have h4 : ENNReal.ofReal (2 / d) = (ENNReal.ofReal (d / 2))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity)]; congr 1; field_simp
    rw [h4, ENNReal.le_inv_iff_mul_le, mul_comm]
    refine le_trans ?_ h1
    gcongr
  have h5 := markov_tail (hiddenLaw x l) (by fun_prop) (show 0 < X ^ 2 / d by positivity) (C := 2 / d) h3
  refine (measure_mono fun p hp => le_of_lt (α := ℝ) hp).trans (h5.trans_eq ?_)
  congr 1; field_simp

/-- **The typical event** has high probability. -/
theorem quiet_prob (hT : 4 * T ≤ d) (hd : 0 < d) {X : ℝ} (hX : 0 < X) :
    hiddenLaw x l {p | ¬ Quiet T x l X p} ≤ ENNReal.ofReal (T * (99 + 2 * T) / X ^ 2) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  have h0 : hiddenLaw x l {p | ¬ ‖p.1‖ = 1} ≤ ENNReal.ofReal 0 := by
    have h1 : MeasurableSet {p : Vec d × (ℕ → Vec d) | ¬ ‖p.1‖ = 1} :=
      (measurableSet_eq_fun (by fun_prop) measurable_const).compl
    have h2 := lintegral_hiddenLaw hx l (F := {p | ¬ ‖p.1‖ = 1}.indicator 1)
      (measurable_one.indicator h1)
    rw [lintegral_indicator_one h1] at h2
    rw [h2, ENNReal.ofReal_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff']
    · filter_upwards [sphereLaw_norm (E := Vec d)] with v hv
      have h3 : ∀ n : ℕ → Vec d, (v, drifted (spikeDrift x l v) n)
          ∉ {p : Vec d × (ℕ → Vec d) | ¬ ‖p.1‖ = 1} := fun n h => h hv
      simp [Set.indicator_of_notMem (h3 _)]
    · exact ((measurable_one.indicator h1).comp (measurable_hidden hx l)).lintegral_prod_right'.aemeasurable
  have c1 : 0 ≤ T * (1 / X ^ 2) := by positivity
  have c2 : 0 ≤ T * (96 / X ^ 2) := by positivity
  have c3 : 0 ≤ T * (2 * T / X ^ 2) := by positivity
  have c4 : 0 ≤ T * (2 / X ^ 2) := by positivity
  have h1 := meas_or _ (by positivity) c4 (meas_or _ (by positivity) c3 (meas_or _ (by positivity) c2
    (meas_or _ le_rfl c1 h0 (meas_exists _ T fun j _ => quiet_dir hx hb ho l hd hX j))
    (meas_exists _ T fun j _ => quiet_len hx hb ho l hd hX j))
    (meas_exists _ T fun j hj => quiet_old hx hb ho l (by omega) hd hX hj))
    (meas_exists _ T fun j hj => quiet_ext hx hb ho l hT hX hj)
  refine (measure_mono fun p hp => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  · by_contra hcon
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt, not_not] at hcon
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hcon
    exact hp ⟨h1, h2, h3, h4, h5⟩
  · field_simp; ring

end Prob

end AdaptiveSpike
