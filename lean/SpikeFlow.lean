import SpikeCompare
import SpikeWhite

/-! # The score of an adaptive algorithm as a sum of predictable Gaussian increments -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

variable {d : ℕ}

section Congr

variable {x x' q q' f f' : ℕ → Vec d} {l : ℝ} {j : ℕ}

lemma hid_congr (hx : ∀ i < j, x i = x' i) (hq : ∀ i < j, q i = q' i) (g : Vec d) :
    hid x q l j g = hid x' q' l j g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [hid_succ, hid_succ, ih (fun i hi => hx i (by omega)) fun i hi => hq i (by omega),
      hx j (by omega), hq j (by omega)]

lemma coef_congr (hx : ∀ i ≤ j, x i = x' i) (hf : ∀ i < j, f (2 * i + 1) = f' (2 * i + 1))
    (e : Vec d) : coef x f l e j = coef x' f' l e j := by
  rw [coef, coef, hx j le_rfl, hid_congr (fun i hi => hx i hi.le) hf]

lemma scoreVecAt_congr (hx : ∀ i ≤ j, x i = x' i) (hf : ∀ i < j, f (2 * i + 1) = f' (2 * i + 1))
    (e : Vec d) : scoreVecAt x f l e j = scoreVecAt x' f' l e j := by
  rw [scoreVecAt, scoreVecAt, active, active, coef_congr hx hf, hx j le_rfl,
    hid_congr (fun i hi => hx i hi.le) hf, resid_congr fun i hi => hx i (le_of_lt hi)]

end Congr

section Measurability

variable {α : Type*} [MeasurableSpace α] {x q f : α → ℕ → Vec d} {g : α → Vec d}

lemma Measurable.hid' (hx : ∀ i, Measurable fun a => x a i) (hq : ∀ i, Measurable fun a => q a i)
    (hg : Measurable g) (l : ℝ) (j : ℕ) : Measurable fun a => hid (x a) (q a) l j (g a) := by
  induction j with
  | zero => exact hg
  | succ j ih =>
    simp only [hid_succ]
    have h1 := hx j
    have h2 := hq j
    have h3 : Measurable fun a => ⟪x a j, hid (x a) (q a) l j (g a)⟫ :=
      Measurable.inner (𝕜 := ℝ) h1 ih
    fun_prop

lemma Measurable.adj' (hx : ∀ i, Measurable fun a => x a i) (hq : ∀ i, Measurable fun a => q a i)
    (hg : Measurable g) (l : ℝ) (j : ℕ) : Measurable fun a => adj (x a) (q a) l j (g a) := by
  induction j generalizing g with
  | zero => exact hg
  | succ j ih =>
    simp only [adj_succ]
    have h1 := ih hg
    have h2 := ih (hx j)
    have h3 : Measurable fun a => ⟪q a j, g a⟫ := Measurable.inner (𝕜 := ℝ) (hq j) hg
    fun_prop

variable (hx : ∀ i, Measurable fun a => x a i) (hf : ∀ i, Measurable fun a => f a (2 * i + 1))
  (hg : Measurable g)
include hx hf hg

lemma Measurable.coef' (l : ℝ) (j : ℕ) : Measurable fun a => coef (x a) (f a) l (g a) j :=
  Measurable.inner (𝕜 := ℝ) (hx j) (Measurable.hid' hx hf hg l j)

lemma Measurable.active' (l : ℝ) (j : ℕ) : Measurable fun a => active (x a) (f a) l (g a) j :=
  Measurable.resid' (measurable_pi_iff.2 hx) (Measurable.hid' hx hf hg l j) j

lemma Measurable.scoreVecAt' (l : ℝ) (j : ℕ) :
    Measurable fun a => scoreVecAt (x a) (f a) l (g a) j := by
  have h1 := Measurable.coef' hx hf hg l j
  have h2 := Measurable.active' hx hf hg l j
  have h3 := hx j
  unfold scoreVecAt
  fun_prop

lemma Measurable.gainVar' (l : ℝ) (j : ℕ) : Measurable fun a => gainVar (x a) (f a) l (g a) j := by
  have h1 := Measurable.coef' hx hf hg l j
  have h2 := Measurable.scoreVecAt' hx hf hg l j
  unfold gainVar
  fun_prop

lemma Measurable.ell' {n : α → ℕ → Vec d} (hn : ∀ i, Measurable fun a => n a i) (l : ℝ) (T : ℕ) :
    Measurable fun a => ell (x a) (n a) (f a) l T (g a) := by
  have h1 := Measurable.hid' hx hf hg l T
  set z : α → Vec d := fun a => hid (x a) (fun j => f a (2 * j + 1)) l T (g a) with hz
  have h2 : Measurable fun a => unitize (z a) := measurable_unitize.comp h1
  have h3 : ∀ j, Measurable fun a => ⟪x a j, unitize (z a)⟫ := fun j =>
    Measurable.inner (𝕜 := ℝ) (hx j) h2
  have h4 : ∀ j, Measurable fun a => ⟪n a j, x a j⟫ := fun j =>
    Measurable.inner (𝕜 := ℝ) (hn j) (hx j)
  have h5 : ∀ j, Measurable fun a => ⟪resid (x a) (j + 1) (n a j), unitize (z a)⟫ := fun j =>
    Measurable.inner (𝕜 := ℝ) (Measurable.resid' (measurable_pi_iff.2 hx) (hn j) (j + 1)) h2
  have h6 : Measurable fun a => ‖z a‖ := h1.norm
  have h7 : ∀ a, ell (x a) (n a) (f a) l T (g a) = logLR (x a) (n a) l (unitize (z a)) T
      - d * Real.log (‖z a‖ / ‖g a‖) := fun a => rfl
  simp_rw [h7, logLR]
  fun_prop

end Measurability

/-- The function that makes the length of a Gaussian vector in dimension `h` exactly normal. -/
noncomputable def tau (h : ℕ) : ℝ → ℝ :=
  if hh : 0 < h then (length_coupling hh).choose else fun r => r

lemma measurable_tau (h : ℕ) : Measurable (tau h) := by
  unfold tau
  split_ifs with hh
  · exact (length_coupling hh).choose_spec.1
  · exact measurable_id

lemma tau_spec {h : ℕ} (hh : 0 < h) {k : ℕ} {f : ℕ → Vec d} (hf : Ortho f k) (hd : d = k + h) :
    (stdGaussian (Vec d)).map (fun z => tau h ‖resid f k z‖) = gaussianReal 0 1 ∧
      ∀ M M' η : ℝ, 1 ≤ M → 2 * M ≤ √h → 0 ≤ M' → 0 < η → η ≤ 1 →
        lenErr h M < η * (Real.exp (-(M' + 1) ^ 2 / 2) / 3) →
        stdGaussian (Vec d) {z | η < |tau h ‖resid f k z‖ - √2 * (‖resid f k z‖ - √h)|}
          ≤ ENNReal.ofReal (2 * Real.exp (-M' ^ 2 / 2) + lenErr h M) := by
  have h1 : tau h = (length_coupling hh).choose := dif_pos hh
  rw [h1]
  exact (length_coupling hh).choose_spec.2 hf hd

/-- The queries `x` of an algorithm that sees the fresh Gaussian columns `n`, with an orthonormal frame
`f` and an orthonormal list `P j` of `k j` vectors that contains everything known before the reply at
date `j`. -/
structure Flow (T : ℕ) (x f : ℕ → (ℕ → Vec d) → Vec d) (P : ℕ → (ℕ → Vec d) → ℕ → Vec d)
    (k : ℕ → ℕ) : Prop where
  dT : 2 * T ≤ d
  track : ∀ n, Track T (fun j => x j n) n (fun j => f j n)
  xm : ∀ j, Measurable (x j)
  xb : ∀ j < T, Before j (x j)
  fm : ∀ j, Measurable (f (2 * j + 1))
  fb : ∀ j < T, Before (j + 1) (f (2 * j + 1))
  Pm : ∀ j, Measurable (P j)
  Pb : ∀ j < T, Before j (P j)
  Po : ∀ j < T, ∀ n, Ortho (P j n) (k j)
  kl : ∀ j < T, k j ≤ 2 * j + 1
  new : ∀ j < T, ∀ n, resid (P j n) (k j) (n j) = resid (fun i => f i n) (2 * j + 1) (n j)
  Px : ∀ j < T, ∀ n, ∀ i ≤ j, resid (P j n) (k j) (x i n) = 0
  Pq : ∀ j < T, ∀ n, ∀ i < j, resid (P j n) (k j) (f (2 * i + 1) n) = 0

/-- A direction known before date `K` that dominates the later amplitudes. -/
structure Aim (T K : ℕ) (x f : ℕ → (ℕ → Vec d) → Vec d) (P : ℕ → (ℕ → Vec d) → ℕ → Vec d)
    (k : ℕ → ℕ) (l r : ℝ) (e : (ℕ → Vec d) → Vec d) : Prop where
  KT : K ≤ T
  em : Measurable e
  eb : Before K e
  en : ∀ n, ‖e n‖ = 1
  ef : ∀ n, resid (fun i => f i n) (2 * K) (e n) = 0
  eP : ∀ j, K ≤ j → j < T → ∀ n, resid (P j n) (k j) (e n) = 0
  start : ∀ n y, (∀ i < K, ⟪x i n, y⟫ = 0) →
    ‖rest (fun j => x j n) (fun j => f j n) l (e n) K y‖ ^ 2 ≤ r * ‖y‖ ^ 2

section Score

variable {T K : ℕ} {x f : ℕ → (ℕ → Vec d) → Vec d} {P : ℕ → (ℕ → Vec d) → ℕ → Vec d} {k : ℕ → ℕ}
  {l r : ℝ} {e : (ℕ → Vec d) → Vec d}

/-- The exactly normal variable next to the length of the new part of the column. -/
noncomputable def newY (P : ℕ → (ℕ → Vec d) → ℕ → Vec d) (k : ℕ → ℕ) (n : ℕ → Vec d) (j : ℕ) : ℝ :=
  tau (d - k j) ‖resid (P j n) (k j) (n j)‖

/-- The increment of the score at date `j`. -/
noncomputable def incA (x f : ℕ → (ℕ → Vec d) → Vec d) (P : ℕ → (ℕ → Vec d) → ℕ → Vec d) (k : ℕ → ℕ)
    (l : ℝ) (e : (ℕ → Vec d) → Vec d) (j : ℕ) (n : ℕ → Vec d) : ℝ :=
  gain (fun j => x j n) n (fun j => f j n) (newY P k n) l (e n) j

/-- The conditional variance of the increment of the score at date `j`. -/
noncomputable def incV (x f : ℕ → (ℕ → Vec d) → Vec d) (l : ℝ) (e : (ℕ → Vec d) → Vec d) (j : ℕ)
    (n : ℕ → Vec d) : ℝ := gainVar (fun j => x j n) (fun j => f j n) l (e n) j

lemma Flow.measurable_newY (h : Flow T x f P k) (j : ℕ) : Measurable fun n => newY P k n j :=
  (measurable_tau _).comp (Measurable.resid' (h.Pm j) (measurable_pi_apply j) (k j)).norm

lemma Flow.agree (h : Flow T x f P k) {j : ℕ} (hj : j < T) {n n' : ℕ → Vec d}
    (hn : ∀ i < j, n i = n' i) (e : Vec d) :
    coef (fun j => x j n) (fun j => f j n) l e j = coef (fun j => x j n') (fun j => f j n') l e j ∧
    scoreVecAt (fun j => x j n) (fun j => f j n) l e j
      = scoreVecAt (fun j => x j n') (fun j => f j n') l e j := by
  have h1 : ∀ i ≤ j, (fun j => x j n) i = (fun j => x j n') i := fun i hi =>
    h.xb i (by omega) n n' fun m hm => hn m (by omega)
  have h2 : ∀ i < j, (fun j => f j n) (2 * i + 1) = (fun j => f j n') (2 * i + 1) := fun i hi =>
    h.fb i (by omega) n n' fun m hm => hn m (by omega)
  exact ⟨coef_congr h1 h2 e, scoreVecAt_congr h1 h2 e⟩

/-- **The score has predictable Gaussian increments.** -/
theorem Flow.incr (h : Flow T x f P k) (he : Aim T K x f P k l r e) (hl : 1 < l ^ 2) {b : ℝ}
    (hb : l ^ 2 / (2 * (l ^ 2 - 1) * d) * mseq (l ^ 2) T ^ 2 ≤ b ^ 2) :
    Incr (stdGaussian (Vec d)) K T (incA x f P k l e) (incV x f l e) b where
  KT := he.KT
  Am j := by
    have h1 := Measurable.coef' (x := fun n j => x j n) (f := fun n j => f j n) h.xm h.fm he.em l j
    have h2 := Measurable.scoreVecAt' (x := fun n j => x j n) (f := fun n j => f j n) h.xm h.fm
      he.em l j
    have h3 := h.measurable_newY j
    have h4 : Measurable fun n : ℕ → Vec d => ⟪n j, scoreVecAt (fun j => x j n) (fun j => f j n) l
        (e n) j⟫ := Measurable.inner (𝕜 := ℝ) (measurable_pi_apply j) h2
    unfold incA gain
    fun_prop
  vm j := Measurable.gainVar' (x := fun n j => x j n) (f := fun n j => f j n) h.xm h.fm he.em l j
  Ab j hKj hj n n' hn := by
    obtain ⟨h1, h2⟩ := h.agree (l := l) hj (fun i hi => hn i (by omega)) (e n')
    have h3 := he.eb n n' fun i hi => hn i (by omega)
    have h4 := h.Pb j hj n n' fun i hi => hn i (by omega)
    rw [incA, incA, gain, gain, newY, newY, h3, h4, hn j (by omega), h1, h2]
  vb j hKj hj n n' hn := by
    obtain ⟨h1, h2⟩ := h.agree (l := l) hj hn (e n')
    have h3 := he.eb n n' fun i hi => hn i (by omega)
    rw [incV, incV, gainVar, gainVar, h3, h1, h2]
  v0 j n := by rw [incV, gainVar]; positivity
  sum n := by
    have hd : 0 < d := by
      by_contra h0
      have h1 : d = 0 := by omega
      subst h1
      have := he.en n
      rw [Subsingleton.elim (e n) 0, norm_zero] at this
      norm_num at this
    exact ((h.track n).budget_le hl (he.ef n) he.KT hd (he.en n)).trans hb
  law j hKj hj n F hF := by
    have hup : ∀ z, ∀ i < j, Function.update n j z i = n i := fun z i hi =>
      Function.update_of_ne (by omega) _ _
    have hA : ∀ z, incA x f P k l e j (Function.update n j z)
        = ⟪z, (l / √d) • scoreVecAt (fun j => x j n) (fun j => f j n) l (e n) j⟫
          + l / √d * (l * coef (fun j => x j n) (fun j => f j n) l (e n) j ^ 2 / √2)
            * tau (d - k j) ‖resid (P j n) (k j) z‖ := fun z => by
      obtain ⟨h1, h2⟩ := h.agree (l := l) hj (hup z) (e n)
      have h3 := he.eb _ _ fun i (hi : i < K) => hup z i (by omega)
      have h4 := h.Pb j hj _ _ (hup z)
      rw [incA, gain, newY, h3, h4, h1, h2, Function.update_self,
        inner_smul_right]
      ring
    simp_rw [hA]
    have hk := h.kl j hj
    have hdT := h.dT
    have hw : resid (P j n) (k j) (scoreVecAt (fun j => x j n) (fun j => f j n) l (e n) j) = 0 := by
      have hx := h.Px j hj n
      have hhid : ∀ m ≤ j, resid (P j n) (k j)
          (hid (fun j => x j n) (fun j => f (2 * j + 1) n) l m (e n)) = 0 := by
        intro m hm
        induction m with
        | zero => exact he.eP j hKj hj n
        | succ m ih =>
          rw [hid_succ, map_add, map_smul, ih (by omega), h.Pq j hj n m (by omega), smul_zero,
            add_zero]
      have hact : resid (P j n) (k j) (active (fun j => x j n) (fun j => f j n) l (e n) j) = 0 := by
        rw [active, resid_apply (fun j => x j n), map_sub, map_sum, hhid j le_rfl, zero_sub,
          neg_eq_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [map_smul, hx i (Finset.mem_range.1 hi).le, smul_zero]
      rw [scoreVecAt, map_add, map_smul, map_smul, map_sub, map_smul, hx j le_rfl, hact]
      simp
    rw [gain_law (h.Po j hj n) (by rw [map_smul, hw, smul_zero]) (measurable_tau _)
      (tau_spec (by omega) (h.Po j hj n) (by omega)).1 _ F hF]
    congr 1
    ext s
    congr 3
    rw [incV, gainVar, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : (l / √d * (l * coef (fun j => x j n) (fun j => f j n) l (e n) j ^ 2 / √2)) ^ 2
        = (l / √d) ^ 2 * (l ^ 2 * coef (fun j => x j n) (fun j => f j n) l (e n) j ^ 4 / √2 ^ 2) := by
      ring
    rw [h3, h2]; ring

end Score

end AdaptiveSpike
