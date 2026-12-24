import SpikeKrylov

/-! # The score of the Lanczos products -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

variable {d : ℕ}

lemma adj_congr {x x' q q' : ℕ → Vec d} {l : ℝ} {K : ℕ} (hx : ∀ i < K, x i = x' i)
    (hq : ∀ i < K, q i = q' i) (y : Vec d) : adj x q l K y = adj x' q' l K y := by
  induction K generalizing y with
  | zero => rfl
  | succ j ih =>
    have ih := ih (fun i hi => hx i (by omega)) fun i hi => hq i (by omega)
    rw [adj_succ, adj_succ, ih, ih, hx j (by omega), hq j (by omega)]

/-- The leading direction of the Lanczos products, as a function of the columns. -/
noncomputable def kdir (u : Vec d) (T : ℕ) (l : ℝ) (K : ℕ) (n : ℕ → Vec d) : Vec d :=
  kead (kry u n) (kframe u T n) l K

theorem aim_kry (u : Vec d) {T K : ℕ} (hT : 2 * T ≤ d) (hK0 : 0 < K) (hK : K < T) (l : ℝ) :
    Aim T K (fun j n => kry u n j) (fun j n => kframe u T n j) (cutKry u) (fun j => j + 1) l 1
      (kdir u T l K) := by
  have hx : ∀ n, Ortho (kry u n) (T + 1) := fun n => (kry_ortho u n).mono (by omega)
  have hf : ∀ n, ∀ j < T, kframe u T n (2 * j + 1) = kry u n (j + 1) := fun n j _ => kframe_odd n j
  have mk : ∀ j, Measurable fun n : ℕ → Vec d => kry u n j := fun j =>
    measurable_kry measurable_const (fun i => measurable_pi_apply i) j
  exact {
    KT := hK.le
    em := measurable_unitize.comp (Measurable.adj' (x := fun n j => kry u n j)
      (q := fun n j => kframe u T n (2 * j + 1)) mk (fun j => by
        simp only [kframe_odd]; exact mk (j + 1)) (mk K) l K)
    eb := fun n n' hn => by
      have h1 : ∀ i ≤ K, kry u n i = kry u n' i := fun i hi =>
        kry_before u i n n' fun m hm => hn m (by omega)
      rw [kdir, kdir, kead, kead, h1 K le_rfl]
      congr 1
      exact adj_congr (fun i hi => h1 i hi.le) (fun i hi => by
        rw [kframe_odd, kframe_odd]; exact h1 _ hi) _
    en := fun n => kead_norm (hx n) (hf n) hK
    ef := fun n => by
      have h1 := kead_mem (l := l) (hx n) (hf n) hK
      rw [resid_apply, sub_eq_zero] at h1
      rw [kdir, h1, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [map_smul]
      have := kframe_mem (u := u) hT (by omega) n (i := i) (m := 2 * K) (by omega) (by omega)
        (by omega)
      change _ • resid (kframe u T n) (2 * K) (kry u n i) = 0
      rw [this, smul_zero]
    eP := fun j hKj hj n => by
      rw [cutKry_resid]
      exact ((kry_ortho u n).mono (by omega)).resid_mono (kead_mem (hx n) (hf n) hK) (by omega)
    start := fun n y hy => rest_kry (hx n) (hf n) hK hy }

/-- The weight of date `j` in the score of the Lanczos products. -/
noncomputable def kwt (d : ℕ) (l : ℝ) (K j : ℕ) : ℝ :=
  l / √d * (mseq (l ^ 2) K * (l ^ 2) ^ (j - K) / √2)

/-- The variance of the score of the Lanczos products. -/
noncomputable def kvar (d : ℕ) (l : ℝ) (K T : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico K T, kwt d l K j ^ 2 * (1 + l ^ 2)

/-- The score of the Lanczos products as a function of the diagonal terms `α` and the normalized
lengths `Y`. -/
noncomputable def kscore (d : ℕ) (l : ℝ) (K T : ℕ) (α Y : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.Ico K T, kwt d l K j * (α j + l * Y j)) / √(kvar d l K T)

section Closed

variable {u : Vec d} {T K : ℕ} (hT : 2 * T ≤ d) (hK : K < T) (l : ℝ) (n : ℕ → Vec d)
include hT hK

lemma incA_kry {j : ℕ} (hKj : K ≤ j) (hj : j < T) :
    incA (fun j n => kry u n j) (fun j n => kframe u T n j) (cutKry u) (fun j => j + 1) l
      (kdir u T l K) j n = kwt d l K j * (⟪n j, kry u n j⟫ + l * newY (cutKry u) (fun j => j + 1) n j) := by
  have hx : Ortho (kry u n) (T + 1) := (kry_ortho u n).mono (by omega)
  have hf : ∀ j < T, kframe u T n (2 * j + 1) = kry u n (j + 1) := fun j _ => kframe_odd n j
  have h1 := score_kry (l := l) hx hf hK hKj hj
  have h2 := (coef_kry (l := l) hx hf hK hKj hj).1
  change gain (kry u n) n (kframe u T n) _ l (kead (kry u n) (kframe u T n) l K) j = _
  rw [gain, h1, h2, inner_smul_right, kwt]
  ring

lemma incV_kry {j : ℕ} (hKj : K ≤ j) (hj : j < T) :
    incV (fun j n => kry u n j) (fun j n => kframe u T n j) l (kdir u T l K) j n
      = kwt d l K j ^ 2 * (1 + l ^ 2) := by
  have hx : Ortho (kry u n) (T + 1) := (kry_ortho u n).mono (by omega)
  have hf : ∀ j < T, kframe u T n (2 * j + 1) = kry u n (j + 1) := fun j _ => kframe_odd n j
  have h1 := score_kry (l := l) hx hf hK hKj hj
  have h2 := (coef_kry (l := l) hx hf hK hKj hj).1
  change gainVar (kry u n) (kframe u T n) l (kead (kry u n) (kframe u T n) l K) j = _
  rw [gainVar, h1, show coef (kry u n) (kframe u T n) l (kead (kry u n) (kframe u T n) l K) j ^ 4
    = (coef (kry u n) (kframe u T n) l (kead (kry u n) (kframe u T n) l K) j ^ 2) ^ 2 by ring, h2,
    norm_smul, hx.norm (by omega), Real.norm_eq_abs, mul_one, sq_abs, kwt]
  have h3 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : ∀ c : ℝ, (c / √2) ^ 2 = c ^ 2 / 2 := fun c => by rw [div_pow, h3]
  have h5 : ∀ c : ℝ, (l / √d * (c / √2)) ^ 2 = (l / √d) ^ 2 * (c ^ 2 / 2) := fun c => by
    rw [mul_pow, h4]
  rw [h5, h4]
  ring

lemma total_incV : total (incV (fun j n => kry u n j) (fun j n => kframe u T n j) l (kdir u T l K)) K T n
    = kvar d l K T :=
  Finset.sum_congr rfl fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    exact incV_kry hT hK l n hj.1 hj.2

lemma total_incA : total (incA (fun j n => kry u n j) (fun j n => kframe u T n j) (cutKry u)
      (fun j => j + 1) l (kdir u T l K)) K T n
    = ∑ j ∈ Finset.Ico K T, kwt d l K j * (⟪n j, kry u n j⟫ + l * newY (cutKry u) (fun j => j + 1) n j) :=
  Finset.sum_congr rfl fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    exact incA_kry hT hK l n hj.1 hj.2

end Closed

lemma kvar_pos {l : ℝ} {T K : ℕ} (hd : 0 < d) (hl : 0 < l) (hK : K < T) : 0 < kvar d l K T := by
  have h1 : (0 : ℝ) < d := by exact_mod_cast hd
  refine Finset.sum_pos (fun j _ => ?_) (Finset.nonempty_Ico.2 hK)
  have := mseq_pos (sq_nonneg l) K
  unfold kwt
  positivity

/-- **The score of the Lanczos products is a normalized martingale** with deterministic variance. -/
theorem incr_kry (u : Vec d) {l : ℝ} {T K : ℕ} (hT : 2 * T ≤ d) (hK0 : 0 < K) (hK : K < T)
    (hl : 1 < l ^ 2) :
    Incr (stdGaussian (Vec d)) K T (incA (fun j n => kry u n j) (fun j n => kframe u T n j) (cutKry u)
      (fun j => j + 1) l (kdir u T l K)) (incV (fun j n => kry u n j) (fun j n => kframe u T n j) l
      (kdir u T l K)) (√(kvar d l K T)) := by
  have h := (flow_kry u hT (by omega)).incr (aim_kry u hT hK0 hK l) hl
    (b := √(l ^ 2 / (2 * (l ^ 2 - 1) * d) * mseq (l ^ 2) T ^ 2)) (by
      have : 0 < l ^ 2 - 1 := by linarith
      rw [Real.sq_sqrt (by positivity)])
  exact { h with
    sum := fun n => by
      have h1 := total_incV hT hK l n (u := u)
      rw [total] at h1
      rw [h1, Real.sq_sqrt]
      exact Finset.sum_nonneg fun j _ => by positivity }

end AdaptiveSpike
