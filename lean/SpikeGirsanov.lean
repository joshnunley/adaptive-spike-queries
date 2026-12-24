import SpikeUpper

/-! # The law of the columns under a hidden spike

Reweighting the fresh Gaussian columns by the likelihood ratio adds a predictable drift to them. -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

section Drift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The first columns, when the drift `s j` is added to the column `z j`. -/
noncomputable def addDrift (s : ℕ → (ℕ → E) → E) (z : ℕ → E) : ℕ → ℕ → E
  | 0 => fun _ => 0
  | j + 1 => Function.update (addDrift s z j) j (z j + s j (addDrift s z j))

/-- The columns with a drift that depends on the earlier columns. -/
noncomputable def drifted (s : ℕ → (ℕ → E) → E) (z : ℕ → E) (j : ℕ) : E := addDrift s z (j + 1) j

variable {s : ℕ → (ℕ → E) → E}

lemma addDrift_lt (z : ℕ → E) {i j : ℕ} (h : i < j) : addDrift s z j i = drifted s z i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [addDrift, Function.update_of_ne h.ne, ih h]
    · rfl

lemma drifted_eq (hs : ∀ j, Before j (s j)) (z : ℕ → E) (j : ℕ) :
    drifted s z j = z j + s j (drifted s z) := by
  rw [drifted, addDrift, Function.update_self]
  congr 1
  exact hs j _ _ fun i hi => addDrift_lt z hi

lemma addDrift_before (j : ℕ) : Before j (fun z => addDrift s z j) := by
  induction j with
  | zero => intro n n' _; rfl
  | succ j ih =>
    intro n n' hn
    have h1 := ih n n' fun i hi => hn i (by omega)
    simp only at h1 ⊢
    rw [addDrift, addDrift, h1, hn j (by omega)]

lemma drifted_agree {z z' : ℕ → E} {j : ℕ} (h : ∀ i < j, z i = z' i) {i : ℕ} (hi : i < j) :
    drifted s z i = drifted s z' i := by
  rw [← addDrift_lt z hi, ← addDrift_lt z' hi]
  exact congrFun (addDrift_before j z z' h) i

lemma measurable_drifted {α : Type*} [MeasurableSpace α] {s : α → ℕ → (ℕ → E) → E} {z : α → ℕ → E}
    (hs : ∀ j, Measurable fun p : α × (ℕ → E) => s p.1 j p.2) (hz : Measurable z) :
    Measurable fun a => drifted (s a) (z a) := by
  have h : ∀ j, Measurable fun a => addDrift (s a) (z a) j := by
    intro j
    induction j with
    | zero => exact measurable_const
    | succ j ih =>
      have h1 : Measurable fun a => s a j (addDrift (s a) (z a) j) :=
        Measurable.comp (g := fun p : α × (ℕ → E) => s p.1 j p.2)
          (f := fun a => (a, addDrift (s a) (z a) j)) (hs j) (measurable_id.prodMk ih)
      exact Measurable.update' ih (((measurable_pi_apply j).comp hz).add h1) j
  exact measurable_pi_lambda _ fun j => (measurable_pi_apply j).comp (h (j + 1))

/-- The likelihood ratio of a drift. -/
noncomputable def driftLR (s : ℕ → (ℕ → E) → E) (T : ℕ) (n : ℕ → E) : ℝ :=
  ∑ j ∈ Finset.range T, (⟪s j n, n j⟫ - ‖s j n‖ ^ 2 / 2)

lemma measurable_driftLR (hs : ∀ j, Measurable (s j)) (T : ℕ) : Measurable (driftLR s T) := by
  have h : ∀ j, Measurable fun n : ℕ → E => ⟪s j n, n j⟫ := fun j =>
    Measurable.inner (𝕜 := ℝ) (hs j) (measurable_pi_apply j)
  unfold driftLR
  fun_prop

/-- **Change of measure.** The columns with drift have the law of the fresh columns, reweighted by the
likelihood ratio. -/
theorem lintegral_drifted (hs : ∀ j, Measurable (s j)) (hb : ∀ j, Before j (s j)) (T : ℕ)
    {F : (ℕ → E) → ℝ≥0∞} (hF : Measurable F) (hFb : Before T F) :
    ∫⁻ z, F (drifted s z) ∂(draws (stdGaussian E))
      = ∫⁻ n, ENNReal.ofReal (Real.exp (driftLR s T n)) * F n ∂(draws (stdGaussian E)) := by
  have md : Measurable fun z : ℕ → E => drifted s z :=
    measurable_drifted (α := ℕ → E) (s := fun _ => s) (z := fun z => z)
      (fun j => (hs j).comp measurable_snd) measurable_id
  induction T generalizing F with
  | zero =>
    have h0 : ∀ n n', F n = F n' := fun n n' => hFb n n' fun i hi => by omega
    refine lintegral_congr fun n => ?_
    rw [driftLR, Finset.range_zero, Finset.sum_empty, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact h0 _ _
  | succ T ih =>
    have mG0 : Measurable fun p : (ℕ → E) × E => F (Function.update p.1 T (p.2 + s T p.1)) :=
      hF.comp (Measurable.update' measurable_fst (measurable_snd.add ((hs T).comp measurable_fst)) T)
    let G : (ℕ → E) → ℝ≥0∞ := fun n => ∫⁻ z, F (Function.update n T (z + s T n)) ∂(stdGaussian E)
    have mG : Measurable G := mG0.lintegral_prod_right'
    have bG : Before T G := fun n n' hn => by
      refine lintegral_congr fun z => hFb _ _ fun i hi => ?_
      by_cases h : i = T
      · subst h; simp only [Function.update_self]; rw [hb i n n' hn]
      · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hn i (by omega)
    have h1 := ih mG bG
    have e1 : ∫⁻ z, F (drifted s z) ∂(draws (stdGaussian E))
        = ∫⁻ z, G (drifted s z) ∂(draws (stdGaussian E)) := by
      rw [lintegral_draws_update (stdGaussian E) T (fun z => F (drifted s z)) (hF.comp md)]
      refine lintegral_congr fun z => lintegral_congr fun y => hFb _ _ fun i hi => ?_
      have h2 : ∀ k < T, drifted s (Function.update z T y) k = drifted s z k := fun k hk =>
        drifted_agree (j := T) (fun m hm => Function.update_of_ne hm.ne _ _) hk
      by_cases h : i = T
      · subst h
        rw [Function.update_self, drifted_eq hb, Function.update_self, hb i _ _ h2]
      · rw [Function.update_of_ne h]; exact h2 i (by omega)
    have mL := measurable_driftLR hs T
    have mL' := measurable_driftLR hs (T + 1)
    rw [e1, h1, lintegral_draws_update (stdGaussian E) T
      (fun n => ENNReal.ofReal (Real.exp (driftLR s (T + 1) n)) * F n) (by fun_prop)]
    refine lintegral_congr fun n => ?_
    have mF1 : Measurable fun z => F (Function.update n T z) := hF.comp (measurable_update n)
    simp only [G]
    rw [lintegral_std_shift (s T n) (fun z => F (Function.update n T z)) mF1,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun z => ?_
    have h3 : driftLR s (T + 1) (Function.update n T z)
        = driftLR s T n + (⟪s T n, z⟫ - ‖s T n‖ ^ 2 / 2) := by
      rw [driftLR, Finset.sum_range_succ, driftLR]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        rw [(hb j).update hj.le, Function.update_of_ne hj.ne]
      · rw [(hb T).update le_rfl, Function.update_self]
    rw [h3, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

end Drift

lemma lintegral_pair_map {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} [SFinite ν] {f : A × B → C} (hf : Measurable f) {F : C → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ p, F p ∂((μ.prod ν).map f) = ∫⁻ a, ∫⁻ b, F (f (a, b)) ∂ν ∂μ := by
  rw [lintegral_map hF hf]
  exact lintegral_prod _ (hF.comp hf).aemeasurable

variable {d : ℕ}

/-- The drift that a spike `l • v vᵀ` adds to the column at date `j`, for queries `x`. -/
noncomputable def spikeDrift (x : ℕ → (ℕ → Vec d) → Vec d) (l : ℝ) (v : Vec d) (j : ℕ)
    (n : ℕ → Vec d) : Vec d :=
  (√d * l * ⟪x j n, v⟫) • (resid (fun i => x i n) (j + 1) v + (⟪x j n, v⟫ / √2) • x j n)

section Spike

variable {x : ℕ → (ℕ → Vec d) → Vec d}

lemma measurable_spikeDrift (hx : ∀ j, Measurable (x j)) (l : ℝ) (j : ℕ) :
    Measurable fun p : Vec d × (ℕ → Vec d) => spikeDrift x l p.1 j p.2 := by
  have h1 : Measurable fun p : Vec d × (ℕ → Vec d) => ⟪x j p.2, p.1⟫ :=
    Measurable.inner (𝕜 := ℝ) ((hx j).comp measurable_snd) measurable_fst
  have h2 : Measurable fun p : Vec d × (ℕ → Vec d) => resid (fun i => x i p.2) (j + 1) p.1 :=
    Measurable.resid' (measurable_pi_iff.2 fun i => (hx i).comp measurable_snd) measurable_fst (j + 1)
  have h3 : Measurable fun p : Vec d × (ℕ → Vec d) => x j p.2 := (hx j).comp measurable_snd
  unfold spikeDrift
  fun_prop

lemma spikeDrift_before (hb : ∀ j, Before j (x j)) (l : ℝ) (v : Vec d) (j : ℕ) :
    Before j (spikeDrift x l v j) := fun n n' hn => by
  have h1 : resid (fun i => x i n) (j + 1) = resid (fun i => x i n') (j + 1) :=
    resid_congr fun i hi => hb i n n' fun k hk => hn k (by omega)
  rw [spikeDrift, spikeDrift, h1, hb j n n' hn]

/-- The likelihood ratio of the spiked model is the one of the drift. -/
lemma driftLR_spike {n : ℕ → Vec d} {T : ℕ} (ho : Ortho (fun j => x j n) T) (l : ℝ) {v : Vec d}
    (hv : ‖v‖ = 1) : driftLR (spikeDrift x l v) T n = logLR (fun j => x j n) n l v T := by
  induction T with
  | zero => simp [driftLR, logLR]
  | succ T ih =>
    have h2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have h22 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdd : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
    have ih := ih (ho.mono (Nat.le_succ T))
    have hN := ho.norm_resid v
    rw [hv, Finset.sum_range_succ] at hN
    have hx : ⟪x T n, x T n⟫ = 1 := ho.self (i := T) (by omega)
    have hxr : ⟪resid (fun j => x j n) (T + 1) v, x T n⟫ = 0 := by
      rw [real_inner_comm]; exact ho.inner_resid (i := T) (by omega) v
    have hsn : ‖spikeDrift x l v T n‖ ^ 2 = (√d * l * ⟪x T n, v⟫) ^ 2
        * (‖resid (fun j => x j n) (T + 1) v‖ ^ 2 + ⟪x T n, v⟫ ^ 2 / 2) := by
      rw [spikeDrift, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      congr 1
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, hx,
        hxr, real_inner_comm (resid (fun j => x j n) (T + 1) v) (x T n)]
      have : ⟪x T n, v⟫ / √2 * (⟪x T n, v⟫ / √2) = ⟪x T n, v⟫ ^ 2 / 2 := by
        rw [div_mul_div_comm, ← sq, ← sq, h22]
      linear_combination this
    have hin : ⟪spikeDrift x l v T n, n T⟫ = √d * l * (⟪x T n, v⟫ ^ 2 * ⟪n T, x T n⟫ / √2
        + ⟪x T n, v⟫ * ⟪resid (fun j => x j n) (T + 1) (n T), v⟫) := by
      rw [spikeDrift, inner_smul_left, inner_add_left, inner_smul_left, resid_symm (fun j => x j n)
        (T + 1) (n T) v, real_inner_comm (x T n) (n T),
        real_inner_comm (resid (fun j => x j n) (T + 1) v) (n T)]
      simp only [conj_trivial]
      ring
    rw [driftLR, Finset.sum_range_succ, ← driftLR, ih, hin, hsn, hN, logLR, logLR]
    simp only [Finset.sum_range_succ]
    generalize ∑ j ∈ Finset.range T, ⟪x j n, v⟫ ^ 2 = σ
    generalize ∑ j ∈ Finset.range T, (⟪x j n, v⟫ ^ 2 * ⟪n j, x j n⟫ / √2
      + ⟪x j n, v⟫ * ⟪resid (fun j => x j n) (j + 1) (n j), v⟫) = A
    rw [mul_pow, mul_pow, hdd]
    ring

/-- The joint law of a uniform spike and of the columns under this spike. -/
noncomputable def hiddenLaw (x : ℕ → (ℕ → Vec d) → Vec d) (l : ℝ) : Measure (Vec d × (ℕ → Vec d)) :=
  ((sphereLaw (Vec d)).prod (draws (stdGaussian (Vec d)))).map
    fun p => (p.1, drifted (spikeDrift x l p.1) p.2)

/-- The Gaussian part of the column at date `j`. -/
noncomputable def noiseAt (x : ℕ → (ℕ → Vec d) → Vec d) (l : ℝ) (j : ℕ) (p : Vec d × (ℕ → Vec d)) :
    Vec d := p.2 j - spikeDrift x l p.1 j p.2

variable (hx : ∀ j, Measurable (x j)) (hb : ∀ j, Before j (x j))
include hx

lemma measurable_hidden (l : ℝ) :
    Measurable fun p : Vec d × (ℕ → Vec d) => (p.1, drifted (spikeDrift x l p.1) p.2) := by
  refine measurable_fst.prodMk ?_
  refine measurable_drifted (α := Vec d × (ℕ → Vec d)) (s := fun p => spikeDrift x l p.1)
    (z := fun p => p.2) (fun j => ?_) measurable_snd
  exact Measurable.comp (g := fun p : Vec d × (ℕ → Vec d) => spikeDrift x l p.1 j p.2)
    (f := fun p : (Vec d × (ℕ → Vec d)) × (ℕ → Vec d) => (p.1.1, p.2)) (measurable_spikeDrift hx l j)
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

lemma measurable_noiseAt (l : ℝ) (j : ℕ) : Measurable (noiseAt x l j) :=
  ((measurable_pi_apply j).comp measurable_snd).sub (measurable_spikeDrift hx l j)

lemma hiddenLaw_prob (hd : 0 < d) (l : ℝ) : IsProbabilityMeasure (hiddenLaw x l) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  exact Measure.isProbabilityMeasure_map (measurable_hidden hx l).aemeasurable

/-- Integrals under the hidden law. -/
lemma lintegral_hiddenLaw (l : ℝ) {F : Vec d × (ℕ → Vec d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(hiddenLaw x l) = ∫⁻ v, ∫⁻ n, F (v, drifted (spikeDrift x l v) n)
      ∂(draws (stdGaussian (Vec d))) ∂(sphereLaw (Vec d)) :=
  lintegral_pair_map (measurable_hidden hx l) hF

include hb

lemma measurable_drift_fixed (l : ℝ) (v : Vec d) (j : ℕ) : Measurable (spikeDrift x l v j) :=
  Measurable.comp (g := fun p : Vec d × (ℕ → Vec d) => spikeDrift x l p.1 j p.2)
    (f := fun n => (v, n)) (measurable_spikeDrift hx l j) (measurable_const.prodMk measurable_id)

lemma lintegral_spike_fixed (l : ℝ) {T : ℕ} (ho : ∀ n, Ortho (fun j => x j n) T)
    {F : (ℕ → Vec d) → ℝ≥0∞} (hF : Measurable F) (hFb : Before T F) {v : Vec d} (hv : ‖v‖ = 1) :
    ∫⁻ n, F (drifted (spikeDrift x l v) n) ∂(draws (stdGaussian (Vec d)))
      = ∫⁻ n, ENNReal.ofReal (Real.exp (logLR (fun j => x j n) n l v T)) * F n
        ∂(draws (stdGaussian (Vec d))) := by
  have h3 := lintegral_drifted (measurable_drift_fixed hx hb l v) (spikeDrift_before hb l v) T hF hFb
  refine h3.trans (lintegral_congr fun n => ?_)
  exact congrArg (fun y => ENNReal.ofReal (Real.exp y) * F n) (driftLR_spike (ho n) l hv)

/-- The hidden law through the likelihood ratio. -/
theorem lintegral_hidden (hd : 0 < d) (l : ℝ) {T : ℕ} (ho : ∀ n, Ortho (fun j => x j n) T)
    {F : Vec d × (ℕ → Vec d) → ℝ≥0∞} (hF : Measurable F) (hFb : ∀ v, Before T fun n => F (v, n)) :
    ∫⁻ p, F p ∂(hiddenLaw x l) = ∫⁻ v, ∫⁻ n, ENNReal.ofReal (Real.exp
      (logLR (fun j => x j n) n l v T)) * F (v, n) ∂(draws (stdGaussian (Vec d)))
        ∂(sphereLaw (Vec d)) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  refine (lintegral_hiddenLaw hx l hF).trans (lintegral_congr_ae ?_)
  have h0 := sphereLaw_norm (E := Vec d)
  exact h0.mono fun v hv => lintegral_spike_fixed hx hb l ho
    (hF.comp (measurable_const.prodMk measurable_id)) (hFb v) hv

/-- The Gaussian part of a column is independent of the spike and of the earlier columns. -/
theorem lintegral_hidden_fresh (l : ℝ) (j : ℕ) {β : Type*} [MeasurableSpace β]
    {f : Vec d × (ℕ → Vec d) → β} (hf : Measurable f) (hfb : ∀ v, Before j fun n => f (v, n))
    {G : β × Vec d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G (f p, noiseAt x l j p) ∂(hiddenLaw x l)
      = ∫⁻ p, ∫⁻ z, G (f p, z) ∂(stdGaussian (Vec d)) ∂(hiddenLaw x l) := by
  have mh := measurable_hidden hx l
  have mn := measurable_noiseAt hx l j
  have m1 : Measurable fun p => ∫⁻ z, G (f p, z) ∂(stdGaussian (Vec d)) :=
    Measurable.lintegral_prod_right' (f := fun p : (Vec d × (ℕ → Vec d)) × Vec d => G (f p.1, p.2))
      (hG.comp ((hf.comp measurable_fst).prodMk measurable_snd))
  have m2 : Measurable fun p => G (f p, noiseAt x l j p) := hG.comp (hf.prodMk mn)
  have hd := fun v => drifted_eq (spikeDrift_before hb l v)
  have e1 : ∀ p : Vec d × (ℕ → Vec d),
      noiseAt x l j (p.1, drifted (spikeDrift x l p.1) p.2) = p.2 j := fun p => by
    have h1 := hd p.1 p.2 j
    rw [noiseAt, sub_eq_iff_eq_add]
    exact h1
  rw [lintegral_hiddenLaw hx l m2, lintegral_hiddenLaw hx l m1]
  refine lintegral_congr fun v => ?_
  have mh' : Measurable fun n => drifted (spikeDrift x l v) n :=
    Measurable.comp (g := fun p : Vec d × (ℕ → Vec d) => drifted (spikeDrift x l p.1) p.2)
      (f := fun n => (v, n)) mh.snd (measurable_const.prodMk measurable_id)
  have h2 := lintegral_draws_fresh (stdGaussian (Vec d)) j
    (fun n => f (v, drifted (spikeDrift x l v) n))
    (fun n n' hn => hfb v _ _ fun i hi => drifted_agree hn hi)
    (hf.comp (measurable_const.prodMk mh')) G hG
  exact Eq.trans (lintegral_congr fun n => congrArg
    (fun y => G (f (v, drifted (spikeDrift x l v) n), y)) (e1 (v, n))) h2

/-- Events for the Gaussian part of a column. -/
lemma hidden_event (hd : 0 < d) (l : ℝ) (j : ℕ) {β : Type*} [MeasurableSpace β]
    {f : Vec d × (ℕ → Vec d) → β} (hf : Measurable f) (hfb : ∀ v, Before j fun n => f (v, n))
    {S : Set (β × Vec d)} (hS : MeasurableSet S) {c : ℝ≥0∞}
    (h : ∀ p, stdGaussian (Vec d) {z | (f p, z) ∈ S} ≤ c) :
    hiddenLaw x l {p | (f p, noiseAt x l j p) ∈ S} ≤ c := by
  have := hiddenLaw_prob hx hd l
  have hm : Measurable fun p => (f p, noiseAt x l j p) := hf.prodMk (measurable_noiseAt hx l j)
  have h1 : MeasurableSet {p | (f p, noiseAt x l j p) ∈ S} := hm hS
  rw [← lintegral_indicator_one h1]
  have h2 := lintegral_hidden_fresh hx hb l j hf hfb (G := S.indicator 1) (measurable_one.indicator hS)
  refine (le_of_eq h2).trans ?_
  refine (lintegral_mono fun n => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  refine le_trans (le_of_eq ?_) (h n)
  have h3 : MeasurableSet {z | (f n, z) ∈ S} := measurable_prodMk_left hS
  rw [← lintegral_indicator_one h3]
  rfl

end Spike

/-- **The replies under a uniform hidden spike**, jointly with the spike, from the columns with drift. -/
theorem spiked_hidden (hd : 0 < d) {q : ℕ → (ℕ → Vec d) → Vec d} (hq : ∀ j, Measurable (q j))
    {T : ℕ} (hT : T ≤ d) (l : ℝ) {F : Vec d × (ℕ → Vec d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, ∫⁻ W, F (v, run q (W + l • tens v v) T) ∂(goeFlat d) ∂(sphereLaw (Vec d))
      = ∫⁻ p, F (p.1, fresh q T p.2) ∂(hiddenLaw (axis q) l) := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  have mf := measurable_fresh hq T
  rw [lintegral_hidden (measurable_axis hq) (axis_before q) hd l
    (fun n => (axis_ortho q n).mono hT) (F := fun p => F (p.1, fresh q T p.2)) (by fun_prop)
    (fun v n n' hn => by
      have h1 : simR (dir q) n T = simR (dir q) n' T := simR_before (dir q) T n n' hn
      simp only [fresh, h1])]
  refine lintegral_congr_ae ?_
  filter_upwards [sphereLaw_norm (E := Vec d)] with v hv
  exact spiked_reduction hd q hq hT l hv (fun r => F (v, r))
    (hF.comp (measurable_const.prodMk measurable_id))

end AdaptiveSpike
