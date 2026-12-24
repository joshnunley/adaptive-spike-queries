import SpikeTrack

/-! # The active vector and the remainder after the prefix -/

set_option linter.unusedSectionVars false

open MeasureTheory
open scoped RealInnerProductSpace

namespace AdaptiveSpike

variable {d : ℕ}

/-- The active vector at date `j`: the hidden image of `e`, orthogonal to the earlier queries. -/
noncomputable def active (x f : ℕ → Vec d) (l : ℝ) (e : Vec d) (j : ℕ) : Vec d :=
  resid x j (hid x (fun j => f (2 * j + 1)) l j e)

/-- The coefficient of the query at date `j` in the active vector. -/
noncomputable def coef (x f : ℕ → Vec d) (l : ℝ) (e : Vec d) (j : ℕ) : ℝ :=
  ⟪x j, hid x (fun j => f (2 * j + 1)) l j e⟫

/-- The growth of the remainder. -/
noncomputable def rseq (a r : ℝ) (i : ℕ) : ℝ := a ^ i * (r + 1 / (a - 1)) - 1 / (a - 1)

lemma rseq_succ {a r : ℝ} (ha : 1 < a) (i : ℕ) : rseq a r (i + 1) = a * rseq a r i + 1 := by
  have : a - 1 ≠ 0 := by linarith
  rw [rseq, rseq]; field_simp; ring

lemma rseq_nonneg {a r : ℝ} (ha : 1 < a) (hr : 0 ≤ r) (i : ℕ) : 0 ≤ rseq a r i := by
  induction i with
  | zero => simpa [rseq] using hr
  | succ i ih => rw [rseq_succ ha]; positivity

namespace Track

variable {T : ℕ} {x n f : ℕ → Vec d} (h : Track T x n f) {l : ℝ} {K : ℕ} {e : Vec d}
include h

lemma e_orth (he : resid f (2 * K) e = 0) {j : ℕ} (hKj : K ≤ j) (hj : j < T) :
    ⟪f (2 * j + 1), e⟫ = 0 := h.of.later he (by omega) (by omega)

lemma rest_stepping (he : resid f (2 * K) e = 0) {j : ℕ} (hKj : K ≤ j) (hj : j < T) :
    Step (rest x f l e j) (fun y => ∀ i < j, ⟪x i, y⟫ = 0) (x j) (f (2 * j + 1)) := by
  have hs := h.step (l := l) hj
  have ho := h.e_orth he hKj hj
  refine { hs with fix := ?_, orth := fun w hw hqw => ?_ }
  · rw [rest_apply, hs.fix, real_inner_comm, ho, zero_smul, sub_zero]
  · rw [rest_apply, inner_sub_right, hs.orth w hw hqw, inner_smul_right, ho]; ring

omit h in
lemma rest_succ (j : ℕ) (y : Vec d) : rest x f l e (j + 1) y
    = rest x f l e j y + (l * ⟪f (2 * j + 1), y⟫) • rest x f l e j (x j) := by
  rw [rest, LinearMap.comp_apply, adj_succ, map_add, map_smul]; rfl

lemma rest_bound (hl : 1 < l ^ 2) (he : resid f (2 * K) e = 0) {r : ℝ} (hr : 0 ≤ r)
    (hK : ∀ y, (∀ i < K, ⟪x i, y⟫ = 0) → ‖rest x f l e K y‖ ^ 2 ≤ r * ‖y‖ ^ 2) {i : ℕ}
    (hi : K + i ≤ T) {y : Vec d} (hy : ∀ k < K + i, ⟪x k, y⟫ = 0) :
    ‖rest x f l e (K + i) y‖ ^ 2 ≤ rseq (l ^ 2) r i * ‖y‖ ^ 2 := by
  induction i generalizing y with
  | zero => simpa [rseq] using hK y hy
  | succ i ih =>
    rw [← add_assoc, rest_succ, rseq_succ hl]
    exact (h.rest_stepping he (by omega) (by omega)).grow hl.le (rseq_nonneg hl hr i)
      (fun y hy => ih (by omega) hy) (fun k hk => hy k (by omega)) (hy (K + i) (by omega))

omit h in
/-- The remainder is the hidden vector without its leading part. -/
lemma inner_rest (j : ℕ) (y g : Vec d) : ⟪rest x f l e j y, g⟫
    = ⟪y, hid x (fun j => f (2 * j + 1)) l j g⟫
      - ⟪y, hid x (fun j => f (2 * j + 1)) l j e⟫ * ⟪e, g⟫ := by
  rw [rest_apply, inner_sub_left, inner_smul_left, inner_hid, inner_hid,
    real_inner_comm e (adj _ _ _ _ _)]
  simp

lemma active_orth {i j : ℕ} (hj : j ≤ T) (hi : i < j) : ⟪x i, active x f l e j⟫ = 0 :=
  (h.ox.mono hj).inner_resid hi _

omit h in
lemma active_inner {j : ℕ} {y : Vec d} (hy : ∀ i < j, ⟪x i, y⟫ = 0) :
    ⟪y, active x f l e j⟫ = ⟪y, hid x (fun j => f (2 * j + 1)) l j e⟫ := by
  rw [active, ← resid_symm, resid_of_orth hy]

lemma active_coef {j : ℕ} (hj : j < T) : ⟪x j, active x f l e j⟫ = coef x f l e j :=
  active_inner fun _ hi => h.ox.ne (by omega) hj hi.ne

lemma active_mem (he : resid f (2 * K) e = 0) {j : ℕ} (hKj : K ≤ j) (hj : j ≤ T) :
    resid f (2 * j) (active x f l e j) = 0 :=
  h.residx_mem (by omega) (by omega) (h.hid_mem le_rfl (by omega)
    ((h.of.mono (by omega)).resid_mono he (by omega)))

lemma active_succ {j : ℕ} (hj : j < T) : active x f l e (j + 1)
    = active x f l e j - coef x f l e j • x j + (l * coef x f l e j) • f (2 * j + 1) := by
  have hq : resid x (j + 1) (f (2 * j + 1)) = f (2 * j + 1) :=
    resid_of_orth fun i hi => h.xq (by omega) hj
  rw [active, hid_succ, map_add, map_smul, hq, resid_succ]; rfl

lemma active_norm_succ (he : resid f (2 * K) e = 0) {j : ℕ} (hKj : K ≤ j) (hj : j < T) :
    ‖active x f l e (j + 1)‖ ^ 2 = ‖active x f l e j‖ ^ 2 + (l ^ 2 - 1) * coef x f l e j ^ 2 := by
  have h1 := h.active_coef (l := l) (e := e) hj
  have h2 : ⟪f (2 * j + 1), active x f l e j⟫ = 0 :=
    h.of.later (h.active_mem he hKj hj.le) (by omega) (by omega)
  have h3 := h.xq (le_refl j) hj
  have h4 := h.ox.self hj
  have h5 := h.of.self (i := 2 * j + 1) (by omega)
  have h1' : ⟪active x f l e j, x j⟫ = coef x f l e j := by rw [real_inner_comm, h1]
  have h2' : ⟪active x f l e j, f (2 * j + 1)⟫ = 0 := by rw [real_inner_comm, h2]
  have h3' : ⟪f (2 * j + 1), x j⟫ = 0 := by rw [real_inner_comm, h3]
  rw [h.active_succ hj, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, conj_trivial, h1, h2, h3, h4, h5, h1', h2', h3']
  ring

lemma active_le (hl : 1 ≤ l ^ 2) (he : ‖e‖ = 1) {j : ℕ} (hj : j ≤ T) :
    ‖active x f l e j‖ ^ 2 ≤ mseq (l ^ 2) j := by
  have h0 : ∀ i < j, ⟪x i, active x f l e j⟫ = 0 := fun i hi => h.active_orth hj hi
  have h1 := h.adj_bound hl hj h0
  have h2 : ‖active x f l e j‖ ^ 2 ≤ ‖adj x (fun j => f (2 * j + 1)) l j (active x f l e j)‖ := by
    rw [← real_inner_self_eq_norm_sq, active_inner h0, inner_hid]
    simpa [he] using real_inner_le_norm (adj x (fun j => f (2 * j + 1)) l j (active x f l e j)) e
  have hm := mseq_pos (show 0 ≤ l ^ 2 by linarith) j
  by_cases h3 : ‖active x f l e j‖ ^ 2 = 0
  · rw [h3]; linarith
  · have h4 : 0 < ‖active x f l e j‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h3)
    have h5 := pow_le_pow_left₀ h4.le h2 2
    have h6 : (‖active x f l e j‖ ^ 2) * ‖active x f l e j‖ ^ 2
        ≤ mseq (l ^ 2) j * ‖active x f l e j‖ ^ 2 := by rw [← sq]; exact h5.trans h1
    exact le_of_mul_le_mul_right h6 h4

lemma coef_le {j : ℕ} (hj : j < T) : coef x f l e j ^ 2 ≤ ‖active x f l e j‖ ^ 2 := by
  rw [← h.active_coef hj]
  have := abs_real_inner_le_norm (x j) (active x f l e j)
  rw [h.ox.norm hj, one_mul] at this
  exact sq_le_sq' (by linarith [abs_le.1 this]) (abs_le.1 this).2

/-- The Gaussian part of the score at date `j`. -/
lemma score_norm {j : ℕ} (hj : j < T) :
    ‖(coef x f l e j ^ 2 / √2) • x j
      + coef x f l e j • (active x f l e j - coef x f l e j • x j)‖ ^ 2
      = coef x f l e j ^ 4 / 2 + coef x f l e j ^ 2 *
        (‖active x f l e j‖ ^ 2 - coef x f l e j ^ 2) := by
  have h1 := h.active_coef (l := l) (e := e) hj
  have h4 := h.ox.self hj
  have h1' : ⟪active x f l e j, x j⟫ = coef x f l e j := by rw [real_inner_comm, h1]
  have hs : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs0 : √(2 : ℝ) ≠ 0 := by positivity
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, conj_trivial, h1, h4, h1']
  field_simp
  ring_nf
  rw [hs]
  ring

end Track

end AdaptiveSpike
