import SpikeFlow

/-! # The probability of the good event -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

lemma mseq_mono {a : ℝ} (ha : 1 ≤ a) : Monotone (mseq a) := monotone_nat_of_le_succ fun j => by
  have := mseq_pos (by linarith : 0 ≤ a) j
  rw [mseq]; nlinarith

lemma rseq_mono {a r : ℝ} (ha : 1 < a) (hr : 0 ≤ r) : Monotone (rseq a r) :=
  monotone_nat_of_le_succ fun j => by
    have := rseq_nonneg ha hr j
    rw [rseq_succ ha]; nlinarith

lemma meas_exists {α : Type*} [MeasurableSpace α] (μ : Measure α) (T : ℕ) {p : ℕ → α → Prop}
    {c : ℝ} (h : ∀ j < T, μ {a | p j a} ≤ ENNReal.ofReal c) :
    μ {a | ∃ j < T, p j a} ≤ ENNReal.ofReal (T * c) := by
  have h1 : {a | ∃ j < T, p j a} = ⋃ j ∈ Finset.range T, {a | p j a} := by
    ext a; simp
  rw [h1]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j hj => h j (Finset.mem_range.1 hj)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg T),
    ENNReal.ofReal_natCast]

lemma meas_or {α : Type*} [MeasurableSpace α] (μ : Measure α) {p q : α → Prop} {c c' : ℝ}
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (h : μ {a | p a} ≤ ENNReal.ofReal c)
    (h' : μ {a | q a} ≤ ENNReal.ofReal c') : μ {a | p a ∨ q a} ≤ ENNReal.ofReal (c + c') := by
  rw [ENNReal.ofReal_add hc hc']
  exact (measure_union_le _ _).trans (add_le_add h h')

variable {d : ℕ}

/-- The joint law of the Gaussian columns and of the white hidden vector. -/
noncomputable abbrev pairLaw (d : ℕ) : Measure ((ℕ → Vec d) × Vec d) :=
  (draws (stdGaussian (Vec d))).prod (stdGaussian (Vec d))

lemma pair_cheb {y : (ℕ → Vec d) → Vec d} (hy : Measurable y) {m X : ℝ} (hX : 0 < X) (hm : 0 < m)
    (hyn : ∀ n, ‖y n‖ ^ 2 ≤ m) :
    pairLaw d {p | X * √m < |⟪y p.1, p.2⟫|} ≤ ENNReal.ofReal (1 / X ^ 2) := by
  have h1 : Measurable fun p : (ℕ → Vec d) × Vec d => ⟪y p.1, p.2⟫ :=
    Measurable.inner (𝕜 := ℝ) (hy.comp measurable_fst) measurable_snd
  rw [Measure.prod_apply (measurableSet_lt measurable_const (by fun_prop))]
  refine (lintegral_mono fun n => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  exact std_cheb (y n) hX hm (hyn n)

lemma pair_fst {N : Set (ℕ → Vec d)} (hN : MeasurableSet N) :
    pairLaw d {p | p.1 ∈ N} = draws (stdGaussian (Vec d)) N :=
  (measurePreserving_fst (μ := draws (stdGaussian (Vec d))) (ν := stdGaussian (Vec d))).measure_preimage
    hN.nullMeasurableSet

lemma fresh_event {β : Type*} [MeasurableSpace β] {j : ℕ} {f : (ℕ → Vec d) → β} (hf : Before j f)
    (hfm : Measurable f) {S : Set (β × Vec d)} (hS : MeasurableSet S) {c : ℝ≥0∞}
    (h : ∀ n, stdGaussian (Vec d) {z | (f n, z) ∈ S} ≤ c) :
    pairLaw d {p | (f p.1, p.1 j) ∈ S} ≤ c := by
  have hm : Measurable fun n : ℕ → Vec d => (f n, n j) := hfm.prodMk (measurable_pi_apply j)
  have h1 : MeasurableSet {n : ℕ → Vec d | (f n, n j) ∈ S} := hm hS
  refine (pair_fst h1).trans_le ?_
  rw [← lintegral_indicator_one h1]
  have mS : Measurable (S.indicator (1 : β × Vec d → ℝ≥0∞)) := measurable_one.indicator hS
  have h2 := lintegral_draws_fresh (stdGaussian (Vec d)) j f hf hfm (S.indicator 1) mS
  refine (le_of_eq h2).trans ?_
  refine (lintegral_mono fun n => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  refine le_trans (le_of_eq ?_) (h n)
  have h3 : MeasurableSet {z | (f n, z) ∈ S} := measurable_prodMk_left hS
  rw [← lintegral_indicator_one h3]
  rfl

lemma gauss_cheb {X : ℝ} (hX : 0 < X) :
    gaussianReal 0 1 {r | X < |r|} ≤ ENNReal.ofReal (4 / X ^ 2) := by
  refine (gauss_tail hX.le).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 < X ^ 2 / 2 := by positivity
  have h2 : X ^ 2 / 2 ≤ Real.exp (X ^ 2 / 2) := by linarith [Real.add_one_le_exp (X ^ 2 / 2)]
  have h3 : Real.exp (-X ^ 2 / 2) = (Real.exp (X ^ 2 / 2))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [h3]
  calc 2 * (Real.exp (X ^ 2 / 2))⁻¹ ≤ 2 * (X ^ 2 / 2)⁻¹ := by gcongr
    _ = _ := by field_simp; norm_num

section Events

variable {T K : ℕ} {x f : ℕ → (ℕ → Vec d) → Vec d} {P : ℕ → (ℕ → Vec d) → ℕ → Vec d} {k : ℕ → ℕ}
  {l r₀ : ℝ} {e : (ℕ → Vec d) → Vec d}

/-- The error in the normal approximation of all lengths: with probability at least `1 - pη` at each
date the coupled normal variable is within `η₁`. -/
def Coupled (T : ℕ) (P : ℕ → (ℕ → Vec d) → ℕ → Vec d) (k : ℕ → ℕ) (η₁ pη : ℝ) : Prop :=
  ∀ j < T, ∀ n, stdGaussian (Vec d) {z | η₁ < |tau (d - k j) ‖resid (P j n) (k j) z‖
    - √2 * (‖resid (P j n) (k j) z‖ - √(d - k j : ℕ))|} ≤ ENNReal.ofReal pη

/-- The conditions on the columns alone. -/
structure Noise (T : ℕ) (x : ℕ → (ℕ → Vec d) → Vec d) (P : ℕ → (ℕ → Vec d) → ℕ → Vec d) (k : ℕ → ℕ)
    (X η₁ : ℝ) (n : ℕ → Vec d) : Prop where
  α : ∀ j < T, |⟪n j, x j n⟫| ≤ X
  old : ∀ j < T, ‖n j - resid (P j n) (k j) (n j)‖ ≤ X
  cou : ∀ j < T, |newY P k n j - √2 * (‖resid (P j n) (k j) (n j)‖ - √(d - k j : ℕ))| ≤ η₁
  Y : ∀ j < T, |newY P k n j| ≤ X

lemma Flow.noise_prob (h : Flow T x f P k) {X η₁ pη : ℝ} (hX : 0 < X) (hp : 0 ≤ pη)
    (hc : Coupled T P k η₁ pη) :
    pairLaw d {p | ¬ Noise T x P k X η₁ p.1}
      ≤ ENNReal.ofReal (T * (1 / X ^ 2) + T * (2 * T / X ^ 2) + T * pη + T * (4 / X ^ 2)) := by
  have mres : ∀ j, Measurable fun p : (ℕ → Vec d) × Vec d => resid p.1 (k j) p.2 := fun j =>
    measurable_resid (k j)
  have e1 : ∀ j < T, pairLaw d {p | X < |⟪p.1 j, x j p.1⟫|} ≤ ENNReal.ofReal (1 / X ^ 2) :=
    fun j hj => by
      have mi : Measurable fun p : Vec d × Vec d => ⟪p.2, p.1⟫ :=
        Measurable.inner (𝕜 := ℝ) measurable_snd measurable_fst
      refine fresh_event (h.xb j hj) (h.xm j) (S := {p : Vec d × Vec d | X < |⟪p.2, p.1⟫|})
        (measurableSet_lt measurable_const (by fun_prop)) fun n => ?_
      have := std_cheb (x j n) hX zero_lt_one (by rw [(h.track n).ox.norm hj]; norm_num)
      simpa [real_inner_comm] using this
  have e2 : ∀ j < T, pairLaw d {p | X < ‖p.1 j - resid (P j p.1) (k j) (p.1 j)‖}
      ≤ ENNReal.ofReal (2 * T / X ^ 2) := fun j hj => by
    have := mres j
    refine fresh_event (h.Pb j hj) (h.Pm j)
      (S := {p : (ℕ → Vec d) × Vec d | X < ‖p.2 - resid p.1 (k j) p.2‖})
      (measurableSet_lt measurable_const (by fun_prop)) fun n => ?_
    have m1 : Measurable fun z : Vec d => resid (P j n) (k j) z :=
      Measurable.resid' measurable_const measurable_id _
    have hk := h.kl j hj
    have h1 := markov_tail (stdGaussian (Vec d)) (F := fun z => ‖z - resid (P j n) (k j) z‖ ^ 2)
      (by fun_prop) (show 0 < X ^ 2 by positivity) (C := 2 * T) (by
        rw [std_span_second (h.Po j hj n), ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        have : k j ≤ 2 * T := by omega
        exact_mod_cast this)
    refine (measure_mono fun z hz => ?_).trans h1
    exact pow_le_pow_left₀ hX.le (le_of_lt hz) 2
  have e3 : ∀ j < T, pairLaw d {p | η₁ < |newY P k p.1 j
      - √2 * (‖resid (P j p.1) (k j) (p.1 j)‖ - √(d - k j : ℕ))|} ≤ ENNReal.ofReal pη :=
    fun j hj => by
      have := mres j
      have := measurable_tau (d - k j)
      refine fresh_event (h.Pb j hj) (h.Pm j) (S := {p : (ℕ → Vec d) × Vec d | η₁ <
        |tau (d - k j) ‖resid p.1 (k j) p.2‖ - √2 * (‖resid p.1 (k j) p.2‖ - √(d - k j : ℕ))|})
        (measurableSet_lt measurable_const (by fun_prop)) fun n => hc j hj n
  have e4 : ∀ j < T, pairLaw d {p | X < |newY P k p.1 j|} ≤ ENNReal.ofReal (4 / X ^ 2) :=
    fun j hj => by
      have := mres j
      have mt := measurable_tau (d - k j)
      refine fresh_event (h.Pb j hj) (h.Pm j) (S := {p : (ℕ → Vec d) × Vec d | X <
        |tau (d - k j) ‖resid p.1 (k j) p.2‖|})
        (measurableSet_lt measurable_const (by fun_prop)) fun n => ?_
      have m1 : Measurable fun z : Vec d => resid (P j n) (k j) z :=
        Measurable.resid' measurable_const measurable_id _
      have hk := h.kl j hj
      have hdT := h.dT
      have h1 := (tau_spec (h := d - k j) (by omega) (h.Po j hj n) (by omega)).1
      have h2 := gauss_cheb hX
      rw [← h1, Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const (by fun_prop))]
        at h2
      exact h2
  have c1 : 0 ≤ T * (1 / X ^ 2) := by positivity
  have c2 : 0 ≤ T * (2 * T / X ^ 2) := by positivity
  have c3 : 0 ≤ T * pη := by positivity
  have c4 : 0 ≤ T * (4 / X ^ 2) := by positivity
  refine (measure_mono fun p hp => ?_).trans (meas_or _ (by positivity) c4 (meas_or _
    (by positivity) c3 (meas_or _ c1 c2 (meas_exists _ T e1)
    (meas_exists _ T e2)) (meas_exists _ T e3))
    (meas_exists _ T e4))
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hcon
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcon
  exact hp ⟨h1, h2, h3, h4⟩

/-- The conditions on the white hidden vector. -/
structure Hidden (T K : ℕ) (x n f : ℕ → Vec d) (l : ℝ) (e g : Vec d) (X m m₀ r : ℝ) : Prop where
  b : ∀ j < T, |hcoef x f l g j| ≤ X * √m
  b₀ : ∀ j < K, |hcoef x f l g j| ≤ X * √m₀
  bu : ∀ j < T, K ≤ j → |hcoef x f l g j - coef x f l e j * ⟪e, g⟫| ≤ X * √r
  w : ∀ j < T, |cross x n f l g j| ≤ X * √m * X
  w₀ : ∀ j < K, |cross x n f l g j| ≤ X * √m₀ * X
  wu : ∀ j < T, K ≤ j → |cross x n f l g j
    - ⟪e, g⟫ * ⟪n j, active x f l e j - coef x f l e j • x j⟫| ≤ X * √r * X
  γ : ∀ j < T, |⟪f (2 * j + 1), g⟫| ≤ X
  nrm : |‖g‖ ^ 2 - d| ≤ X * √d

lemma Track.oldpart_eq {x n f : ℕ → Vec d} (h : Track T x n f) {j : ℕ} (hj : j < T) :
    oldpart n f j = n j - resid f (2 * j + 1) (n j) := by
  have h1 := h.mn j hj
  rw [resid_succ, sub_eq_zero] at h1
  rw [oldpart, h1]

lemma cross_adj {x n f : ℕ → Vec d} (g : Vec d) (j : ℕ) : cross x n f l g j
    = ⟪adj x (fun j => f (2 * j + 1)) l j (resid x (j + 1) (oldpart n f j)), g⟫ := by
  rw [cross, inner_hid]

lemma Track.cross_active {x n f : ℕ → Vec d} (h : Track T x n f) {e : Vec d}
    (he : resid f (2 * K) e = 0) {j : ℕ} (hKj : K ≤ j) (hj : j < T) :
    ⟪resid x (j + 1) (oldpart n f j), hid x (fun j => f (2 * j + 1)) l j e⟫
      = ⟪n j, active x f l e j - coef x f l e j • x j⟫ := by
  have h1 : resid x (j + 1) (hid x (fun j => f (2 * j + 1)) l j e)
      = active x f l e j - coef x f l e j • x j := by rw [resid_succ]; rfl
  have h2 : ⟪f (2 * j + 1), active x f l e j - coef x f l e j • x j⟫ = 0 := by
    have h3 : ⟪f (2 * j + 1), active x f l e j⟫ = 0 :=
      h.of.later (h.active_mem he hKj hj.le) (by omega) (by omega)
    have h4 : ⟪f (2 * j + 1), x j⟫ = 0 := by rw [real_inner_comm]; exact h.xq le_rfl hj
    rw [inner_sub_right, inner_smul_right, h3, h4]; ring
  rw [resid_symm, h1, oldpart, inner_sub_left, inner_smul_left, h2]; simp

/-- **The good event for the hidden vector** has high probability on the event for the columns. -/
lemma Flow.hidden_prob (h : Flow T x f P k) (he : Aim T K x f P k l r₀ e) (hl : 1 < l ^ 2)
    (hr₀ : 1 ≤ r₀) {X η₁ : ℝ} (hX : 0 < X) (hd : 0 < d) :
    pairLaw d {p | Noise T x P k X η₁ p.1 ∧ ¬ Hidden T K (fun j => x j p.1) p.1 (fun j => f j p.1)
        l (e p.1) p.2 X (mseq (l ^ 2) T) (mseq (l ^ 2) K) (rseq (l ^ 2) r₀ (T - K))}
      ≤ ENNReal.ofReal (7 * (T * (1 / X ^ 2)) + 96 / X ^ 2) := by
  have ha0 : (0 : ℝ) ≤ l ^ 2 := sq_nonneg l
  have hKT := he.KT
  set mT := mseq (l ^ 2) T
  set mK := mseq (l ^ 2) K
  set rT := rseq (l ^ 2) r₀ (T - K)
  have hmT : 0 < mT := zero_lt_one.trans_le (mseq_pos ha0 T)
  have hmK : 0 < mK := zero_lt_one.trans_le (mseq_pos ha0 K)
  have hrT : 0 < rT := by
    have h1 : rseq (l ^ 2) r₀ 0 = r₀ := by simp [rseq]
    have := rseq_mono hl (by linarith : 0 ≤ r₀) (Nat.zero_le (T - K))
    rw [h1] at this
    exact zero_lt_one.trans_le (hr₀.trans this)
  have xn : ∀ j < T, ∀ n, ‖x j n‖ = 1 := fun j hj n => (h.track n).ox.norm hj
  have xo : ∀ j < T, ∀ n, ∀ i < j, ⟪x i n, x j n⟫ = 0 := fun j hj n i hi =>
    (h.track n).ox.ne (by omega) hj hi.ne
  -- the old part of the column, cut off
  let old : ℕ → (ℕ → Vec d) → Vec d := fun j n =>
    if ‖n j - resid (P j n) (k j) (n j)‖ ≤ X then
      resid (fun j => x j n) (j + 1) (n j - resid (P j n) (k j) (n j)) else 0
  have mold : ∀ j, Measurable (old j) := fun j => by
    have h1 : Measurable fun n : ℕ → Vec d => n j - resid (P j n) (k j) (n j) :=
      (measurable_pi_apply j).sub (Measurable.resid' (h.Pm j) (measurable_pi_apply j) (k j))
    exact Measurable.ite (measurableSet_le h1.norm measurable_const)
      (Measurable.resid' (measurable_pi_iff.2 h.xm) h1 _) measurable_const
  have oldn : ∀ j < T, ∀ n, ‖old j n‖ ^ 2 ≤ X ^ 2 := fun j hj n => by
    change ‖ite _ _ _‖ ^ 2 ≤ _
    split_ifs with h1
    · rw [((h.track n).ox.mono (by omega)).norm_resid]
      have h2 : 0 ≤ ∑ i ∈ Finset.range (j + 1),
          ⟪x i n, n j - resid (P j n) (k j) (n j)⟫ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith
    · simp; positivity
  have oldo : ∀ j < T, ∀ n, ∀ i < j, ⟪x i n, old j n⟫ = 0 := fun j hj n i hi => by
    change ⟪x i n, ite _ _ _⟫ = _
    split_ifs with h1
    · exact ((h.track n).ox.mono (show j + 1 ≤ T by omega)).inner_resid (by omega) _
    · exact inner_zero_right _
  have olde : ∀ j < T, ∀ n, Noise T x P k X η₁ n →
      old j n = resid (fun j => x j n) (j + 1) (oldpart n (fun j => f j n) j) := fun j hj n hn => by
    have h1 : old j n = resid (fun j => x j n) (j + 1) (n j - resid (P j n) (k j) (n j)) :=
      if_pos (hn.old j hj)
    rw [h1, (h.track n).oldpart_eq hj, h.new j hj n]
  have madj : ∀ (y : (ℕ → Vec d) → Vec d), Measurable y → ∀ j, Measurable fun n =>
      adj (fun j => x j n) (fun j => f (2 * j + 1) n) l j (y n) := fun y hy j =>
    Measurable.adj' (x := fun n j => x j n) (q := fun n j => f (2 * j + 1) n) h.xm h.fm hy l j
  have mrest : ∀ (y : (ℕ → Vec d) → Vec d), Measurable y → ∀ j, Measurable fun n =>
      rest (fun j => x j n) (fun j => f j n) l (e n) j (y n) := fun y hy j => by
    have h1 := madj y hy j
    have h2 := he.em
    have h3 : Measurable fun n => ⟪e n, adj (fun j => x j n) (fun j => f (2 * j + 1) n) l j (y n)⟫ :=
      Measurable.inner (𝕜 := ℝ) h2 h1
    simp only [rest_apply]
    fun_prop
  have badj : ∀ (y : (ℕ → Vec d) → Vec d) (M : ℝ), (∀ n, ‖y n‖ ^ 2 ≤ M) → ∀ j J, j ≤ J → j < T →
      (∀ n, ∀ i < j, ⟪x i n, y n⟫ = 0) → ∀ n,
      ‖adj (fun j => x j n) (fun j => f (2 * j + 1) n) l j (y n)‖ ^ 2 ≤ mseq (l ^ 2) J * M :=
    fun y M hM j J hjJ hjT hy n => by
      refine ((h.track n).adj_bound hl.le (by omega) (hy n)).trans ?_
      have h1 := mseq_mono hl.le hjJ
      have h2 := mseq_pos ha0 J
      exact mul_le_mul h1 (hM n) (sq_nonneg _) (by linarith)
  have brest : ∀ (y : (ℕ → Vec d) → Vec d) (M : ℝ), (∀ n, ‖y n‖ ^ 2 ≤ M) → ∀ j, K ≤ j → j < T →
      (∀ n, ∀ i < j, ⟪x i n, y n⟫ = 0) → ∀ n,
      ‖rest (fun j => x j n) (fun j => f j n) l (e n) j (y n)‖ ^ 2 ≤ rT * M :=
    fun y M hM j hKj hjT hy n => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hKj
      refine ((h.track n).rest_bound hl (he.ef n) (by linarith) (he.start n) (by omega)
        (hy n)).trans ?_
      have h1 := rseq_mono hl (by linarith : 0 ≤ r₀) (show i ≤ T - K by omega)
      exact mul_le_mul h1 (hM n) (sq_nonneg _) hrT.le
  have x1 : ∀ j < T, ∀ n, ‖x j n‖ ^ 2 ≤ 1 := fun j hj n => by rw [xn j hj n]; norm_num
  -- the seven families of events
  have c0 : (0 : ℝ) ≤ 1 / X ^ 2 := by positivity
  have sX : ∀ m : ℝ, 0 < m → X * √(m * X ^ 2) = X * √m * X := fun m hm => by
    rw [Real.sqrt_mul hm.le, Real.sqrt_sq hX.le, mul_assoc]
  have e1 : ∀ j < T, pairLaw d {p | X * √mT
      < |⟪adj (fun j => x j p.1) (fun j => f (2 * j + 1) p.1) l j (x j p.1), p.2⟫|}
      ≤ ENNReal.ofReal (1 / X ^ 2) := fun j hj =>
    pair_cheb (madj _ (h.xm j) j) hX hmT fun n => by
      simpa using badj (x j) 1 (x1 j hj) j T hj.le hj (xo j hj) n
  have e2 : ∀ j < T, pairLaw d {p | j < K ∧ X * √mK
      < |⟪adj (fun j => x j p.1) (fun j => f (2 * j + 1) p.1) l j (x j p.1), p.2⟫|}
      ≤ ENNReal.ofReal (1 / X ^ 2) := fun j hj => by
    by_cases hK : j < K
    · refine (measure_mono fun p hp => hp.2).trans (pair_cheb (madj _ (h.xm j) j) hX hmK fun n => ?_)
      simpa using badj (x j) 1 (x1 j hj) j K hK.le hj (xo j hj) n
    · simp [hK]
  have e3 : ∀ j < T, pairLaw d {p | K ≤ j ∧ X * √rT
      < |⟪rest (fun j => x j p.1) (fun j => f j p.1) l (e p.1) j (x j p.1), p.2⟫|}
      ≤ ENNReal.ofReal (1 / X ^ 2) := fun j hj => by
    by_cases hK : K ≤ j
    · refine (measure_mono fun p hp => hp.2).trans
        (pair_cheb (mrest _ (h.xm j) j) hX hrT fun n => ?_)
      simpa using brest (x j) 1 (x1 j hj) j hK hj (xo j hj) n
    · simp [hK]
  have e4 : ∀ j < T, pairLaw d {p | X * √(mT * X ^ 2)
      < |⟪adj (fun j => x j p.1) (fun j => f (2 * j + 1) p.1) l j (old j p.1), p.2⟫|}
      ≤ ENNReal.ofReal (1 / X ^ 2) := fun j hj =>
    pair_cheb (madj _ (mold j) j) hX (by positivity)
      (badj (old j) (X ^ 2) (oldn j hj) j T hj.le hj (oldo j hj))
  have e5 : ∀ j < T, pairLaw d {p | j < K ∧ X * √(mK * X ^ 2)
      < |⟪adj (fun j => x j p.1) (fun j => f (2 * j + 1) p.1) l j (old j p.1), p.2⟫|}
      ≤ ENNReal.ofReal (1 / X ^ 2) := fun j hj => by
    by_cases hK : j < K
    · exact (measure_mono fun p hp => hp.2).trans (pair_cheb (madj _ (mold j) j) hX (by positivity)
        (badj (old j) (X ^ 2) (oldn j hj) j K hK.le hj (oldo j hj)))
    · simp [hK]
  have e6 : ∀ j < T, pairLaw d {p | K ≤ j ∧ X * √(rT * X ^ 2)
      < |⟪rest (fun j => x j p.1) (fun j => f j p.1) l (e p.1) j (old j p.1), p.2⟫|}
      ≤ ENNReal.ofReal (1 / X ^ 2) := fun j hj => by
    by_cases hK : K ≤ j
    · exact (measure_mono fun p hp => hp.2).trans (pair_cheb (mrest _ (mold j) j) hX (by positivity)
        (brest (old j) (X ^ 2) (oldn j hj) j hK hj (oldo j hj)))
    · simp [hK]
  have e7 : ∀ j < T, pairLaw d {p | X * √1 < |⟪f (2 * j + 1) p.1, p.2⟫|}
      ≤ ENNReal.ofReal (1 / X ^ 2) := fun j hj =>
    pair_cheb (h.fm j) hX zero_lt_one fun n => by
      rw [(h.track n).of.norm (show 2 * j + 1 < 2 * T by omega)]; norm_num
  have e8 : pairLaw d {p | X * √d ≤ |‖p.2‖ ^ 2 - d|} ≤ ENNReal.ofReal (96 / X ^ 2) := by
    have h1 := std_norm_cheb hd hX
    have h2 : MeasurableSet {z : Vec d | X * √d ≤ |‖z‖ ^ 2 - d|} :=
      measurableSet_le measurable_const (by fun_prop)
    refine le_trans (le_of_eq ?_) h1
    exact (measurePreserving_snd (μ := draws (stdGaussian (Vec d)))
      (ν := stdGaussian (Vec d))).measure_preimage h2.nullMeasurableSet
  have cT : 0 ≤ T * (1 / X ^ 2) := by positivity
  have hall := meas_or _ (by positivity) (by positivity) (meas_or _ (by positivity) cT (meas_or _
    (by positivity) cT (meas_or _ (by positivity) cT (meas_or _ (by positivity) cT (meas_or _
    (by positivity) cT (meas_or _ cT cT (meas_exists _ T e1) (meas_exists _ T e2))
    (meas_exists _ T e3)) (meas_exists _ T e4)) (meas_exists _ T e5))
    (meas_exists _ T e6)) (meas_exists _ T e7)) e8
  refine (measure_mono fun p hp => ?_).trans (hall.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  obtain ⟨hN, hH⟩ := hp
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt, not_le, Real.sqrt_one,
    mul_one] at hcon
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hcon
  refine hH ⟨fun j hj => ?_, fun j hj => ?_, fun j hj hK => ?_, fun j hj => ?_, fun j hj => ?_,
    fun j hj hK => ?_, h7, h8.le⟩
  · rw [hcoef, inner_hid]; exact h1 j hj
  · rw [hcoef, inner_hid]; exact h2 j (by omega) hj
  · have := h3 j hj hK
    rwa [Track.inner_rest] at this
  · have := h4 j hj
    rw [sX _ hmT, olde j hj p.1 hN] at this
    rw [cross_adj]; exact this
  · have := h5 j (by omega) hj
    rw [sX _ hmK, olde j (by omega) p.1 hN] at this
    rw [cross_adj]; exact this
  · have := h6 j hj hK
    rw [sX _ hrT, olde j hj p.1 hN, Track.inner_rest,
      (h.track p.1).cross_active (he.ef p.1) hK hj, mul_comm] at this
    exact this

end Events

end AdaptiveSpike
