import SpikeCutoff
import SpikeTesting

/-! # Theorem 2, upper bound for the probability of a large overlap -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

lemma Algorithm.meas_right (A : Algorithm d) (ω : A.Ω) (j : ℕ) : Measurable (A.query j ω) :=
  (A.meas j).comp (measurable_const.prodMk measurable_id : Measurable fun r : ℕ → Vec d => (ω, r))

lemma measure_gt_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ} (hg : Measurable g)
    (η : ℝ) : μ {a | η < g a} = ∫⁻ a, (Ioi η).indicator 1 (g a) ∂μ := by
  rw [← lintegral_indicator_one (measurableSet_lt measurable_const hg)]
  rfl

/-- An estimate of the spike: a unit vector chosen after a transcript. -/
structure Estimate (A : Algorithm d) where
  out : A.Ω → (ℕ → Vec d) → Vec d
  meas : Measurable fun p : A.Ω × (ℕ → Vec d) => out p.1 p.2
  unit : ∀ ω r, ‖out ω r‖ = 1

namespace Estimate

variable {A : Algorithm d} (q : Estimate A)

/-- The expected value of `F` at the squared overlap with the spike `v` after `T` products, when the
matrix is `W + l • v vᵀ`. -/
noncomputable def reward (F : ℝ → ℝ≥0∞) (T : ℕ) (l : ℝ) (v : Vec d) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ W, F (⟪q.out ω (A.replies T (W + l • tens v v) ω), v⟫ ^ 2) ∂(goeFlat d) ∂A.ρ

/-- The probability that the squared overlap with the spike is larger than `η`. -/
noncomputable def exceed (T : ℕ) (l : ℝ) (v : Vec d) (η : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, goeFlat d {W | η < ⟪q.out ω (A.replies T (W + l • tens v v) ω), v⟫ ^ 2} ∂A.ρ

/-- The mean squared overlap with the spike. -/
noncomputable def overlap (T : ℕ) (l : ℝ) (v : Vec d) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ W, ENNReal.ofReal (⟪q.out ω (A.replies T (W + l • tens v v) ω), v⟫ ^ 2) ∂(goeFlat d) ∂A.ρ

lemma measurable_inner (T : ℕ) (l : ℝ) : Measurable fun p : (Vec d × A.Ω) × Flat d =>
    ⟪q.out p.1.2 (A.replies T (p.2 + l • tens p.1.1 p.1.1) p.1.2), p.1.1⟫ ^ 2 := by
  have mt : Measurable fun p : (Vec d × A.Ω) × Flat d => tens p.1.1 p.1.1 :=
    Measurable.tens' (by fun_prop) (by fun_prop)
  have h1 : Measurable fun p : (Vec d × A.Ω) × Flat d =>
      A.replies T (p.2 + l • tens p.1.1 p.1.1) p.1.2 :=
    Measurable.comp (g := fun p : A.Ω × Flat d => A.replies T p.2 p.1)
      (f := fun p : (Vec d × A.Ω) × Flat d => (p.1.2, p.2 + l • tens p.1.1 p.1.1))
      (A.measurable_replies T) (by fun_prop)
  have h2 : Measurable fun p : (Vec d × A.Ω) × Flat d =>
      q.out p.1.2 (A.replies T (p.2 + l • tens p.1.1 p.1.1) p.1.2) :=
    Measurable.comp (g := fun p : A.Ω × (ℕ → Vec d) => q.out p.1 p.2)
      (f := fun p : (Vec d × A.Ω) × Flat d => (p.1.2, A.replies T (p.2 + l • tens p.1.1 p.1.1) p.1.2))
      q.meas ((measurable_snd.comp measurable_fst).prodMk h1)
  exact (Measurable.inner (𝕜 := ℝ) h2 (measurable_fst.comp measurable_fst)).pow_const 2

lemma exceed_eq (T : ℕ) (l : ℝ) (v : Vec d) (η : ℝ) :
    q.exceed T l v η = q.reward ((Ioi η).indicator 1) T l v := by
  refine lintegral_congr fun ω => ?_
  exact measure_gt_eq ((q.measurable_inner T l).comp
    (measurable_const.prodMk measurable_id : Measurable fun W : Flat d => ((v, ω), W))) η

lemma average_exceed_le_one (hd : d ≠ 0) (T : ℕ) (l η : ℝ) :
    ∫⁻ v, q.exceed T l v η ∂(sphereLaw (Vec d)) ≤ 1 := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  refine (lintegral_mono fun v => (lintegral_mono fun ω => prob_le_one).trans_eq (by simp)).trans
    (b := ∫⁻ _, 1 ∂(sphereLaw (Vec d))) ?_
  simp

lemma reward_average {F : ℝ → ℝ≥0∞} (hF : Measurable F) (T : ℕ) (l : ℝ) :
    ∫⁻ v, q.reward F T l v ∂(sphereLaw (Vec d)) = ∫⁻ ω, ∫⁻ v, ∫⁻ W,
      F (⟪q.out ω (A.replies T (W + l • tens v v) ω), v⟫ ^ 2) ∂(goeFlat d) ∂(sphereLaw (Vec d)) ∂A.ρ := by
  have h := Measurable.lintegral_prod_right' (ν := goeFlat d) (hF.comp (q.measurable_inner T l))
  exact lintegral_lintegral_swap h.aemeasurable

/-- The estimate that ignores the replies from date `T` on. -/
noncomputable def restrict (T : ℕ) : Estimate A where
  out ω r := q.out ω fun i => if i < T then r i else 0
  meas := by
    have h1 : Measurable fun p : A.Ω × (ℕ → Vec d) => fun i => if i < T then p.2 i else 0 := by
      refine measurable_pi_iff.2 fun i => ?_
      split_ifs
      · fun_prop
      · exact measurable_const
    exact Measurable.comp (g := fun p : A.Ω × (ℕ → Vec d) => q.out p.1 p.2)
      (f := fun p : A.Ω × (ℕ → Vec d) => (p.1, fun i => if i < T then p.2 i else 0)) q.meas
      (measurable_fst.prodMk h1)
  unit ω r := q.unit ω _

lemma restrict_reward {T T' : ℕ} (h : T ≤ T') (F : ℝ → ℝ≥0∞) (l : ℝ) (v : Vec d) :
    (q.restrict T).reward F T' l v = q.reward F T l v := by
  simp only [reward, restrict, Algorithm.replies]
  refine lintegral_congr fun ω => lintegral_congr fun W => ?_
  rw [run_truncate _ (W + l • tens v v) h]

/-- For fixed coins the reward is an average over fresh Gaussian columns with a hidden spike. -/
lemma reward_hidden (hd : 0 < d) {T : ℕ} (hT : T ≤ d) (l : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) (ω : A.Ω) :
    ∫⁻ v, ∫⁻ W, F (⟪q.out ω (A.replies T (W + l • tens v v) ω), v⟫ ^ 2) ∂(goeFlat d) ∂(sphereLaw (Vec d))
      = ∫⁻ p, F (⟪q.out ω (fresh (fun j => A.query j ω) T p.2), p.1⟫ ^ 2)
        ∂(hiddenLaw (axis fun j => A.query j ω) l) := by
  have mo : Measurable fun r : ℕ → Vec d => q.out ω r :=
    q.meas.comp (measurable_const.prodMk measurable_id : Measurable fun r : ℕ → Vec d => (ω, r))
  exact spiked_hidden hd (A.meas_right ω) hT l (F := fun p => F (⟪q.out ω p.2, p.1⟫ ^ 2))
    (hF.comp ((Measurable.inner (𝕜 := ℝ) (mo.comp measurable_snd) measurable_fst).pow_const 2))

/-- **The upper bound in one dimension** for every randomized estimate. -/
theorem exceed_le {T : ℕ} {l H y : ℝ} (hl0 : 0 < l) (h : Win (l ^ 2) (lst l) H y) (hyd : y = scale d)
    (hTy : (T : ℝ) ≤ y) (hT1 : y ^ 80 ≤ (l ^ 2) ^ T) (hT : (l ^ 2) ^ T ≤ H * d) {s η : ℝ}
    (hs0 : 0 ≤ s) (hsH : s ≤ H)
    (hη : wval (top l) ((l ^ 2) ^ T / d * s ^ 2) + 8 * (lst l * H) ^ 3 / y ≤ η) :
    ∫⁻ v, q.exceed T l v η ∂(sphereLaw (Vec d))
      ≤ gaussianReal 0 1 {g | s < |g|} + ENNReal.ofReal (2400 * (lst l ^ 12 / y)) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h.basic
  have hdy : (d : ℝ) = y ^ 400 := by rw [hyd]; exact (scale_pow d).symm
  have hdr : (0 : ℝ) < d := by rw [hdy]; positivity
  have hd : 0 < d := by exact_mod_cast hdr
  have hTd : T ≤ d := by
    have h1 : (T : ℝ) ≤ d := by rw [hdy]; exact hTy.trans (le_self_pow₀ b2 (by norm_num))
    exact_mod_cast h1
  have mF : Measurable ((Ioi η).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Ioi
  simp only [q.exceed_eq]
  rw [q.reward_average mF]
  set C := gaussianReal 0 1 {g | s < |g|} + ENNReal.ofReal (2400 * (lst l ^ 12 / y)) with hC
  have key : ∀ ω, ∫⁻ v, ∫⁻ W, (Ioi η).indicator 1 (⟪q.out ω (A.replies T (W + l • tens v v) ω), v⟫ ^ 2)
      ∂(goeFlat d) ∂(sphereLaw (Vec d)) ≤ C := fun ω => by
    rw [q.reward_hidden hd hTd l mF ω]
    have mq := A.meas_right ω
    have mw : Measurable fun n => q.out ω (fresh (fun j => A.query j ω) T n) :=
      (q.meas.comp (measurable_const.prodMk measurable_id : Measurable fun r : ℕ → Vec d => (ω, r))).comp
        (measurable_fresh mq T)
    have m2 : MeasurableSet {p : Vec d × (ℕ → Vec d) |
        η < ⟪q.out ω (fresh (fun j => A.query j ω) T p.2), p.1⟫ ^ 2} :=
      measurableSet_lt measurable_const
        ((Measurable.inner (𝕜 := ℝ) (mw.comp measurable_snd) measurable_fst).pow_const 2)
    have h1 : ∫⁻ p, (Ioi η).indicator 1 (⟪q.out ω (fresh (fun j => A.query j ω) T p.2), p.1⟫ ^ 2)
        ∂(hiddenLaw (axis fun j => A.query j ω) l) = hiddenLaw (axis fun j => A.query j ω) l
          {p | η < ⟪q.out ω (fresh (fun j => A.query j ω) T p.2), p.1⟫ ^ 2} := by
      rw [← lintegral_indicator_one m2]; rfl
    rw [h1]
    refine (measure_mono fun p hp => lt_of_le_of_lt hη hp).trans
      (capture_tail (measurable_axis mq) (axis_before _) (fun n => (axis_ortho _ n).mono hTd) hl0 h hyd
        hTy hT1 hT mw (fun n n' hn => ?_) (fun n => q.unit ω _) hs0 hsH)
    have h2 : simR (dir fun j => A.query j ω) n T = simR (dir fun j => A.query j ω) n' T :=
      simR_before _ T n n' hn
    simp only [fresh, h2]
  refine (lintegral_mono key).trans ?_
  simp

end Estimate

end AdaptiveSpike
