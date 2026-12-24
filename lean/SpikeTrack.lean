import SpikeHidden

/-! # One hidden direction carries almost all of the signal -/

set_option linter.unusedSectionVars false

open MeasureTheory
open scoped RealInnerProductSpace

namespace AdaptiveSpike

variable {d : ℕ}

/-- The queries `x`, the Gaussian columns `n` and their Gram–Schmidt frame `f`. The frame vector
`f (2 * j + 1)` is the new direction in the reply at date `j`. -/
structure Track (T : ℕ) (x n f : ℕ → Vec d) : Prop where
  of : Ortho f (2 * T)
  ox : Ortho x T
  mx : ∀ j < T, resid f (2 * j + 1) (x j) = 0
  mn : ∀ j < T, resid f (2 * j + 2) (n j) = 0
  ln : ∀ j < T, ⟪f (2 * j + 1), n j⟫ = ‖resid f (2 * j + 1) (n j)‖

/-- The frame of a sequence of queries and columns. -/
noncomputable def frame (x n : ℕ → Vec d) : ℕ → Vec d := gs (interleave x n)

lemma track_frame {T : ℕ} (hT : 2 * T ≤ d) {x : ℕ → Vec d} (n : ℕ → Vec d) (hx : Ortho x T) :
    Track T x n (frame x n) where
  of := (gs_ortho _).mono hT
  ox := hx
  mx j hj := by
    have h := gs_mem (interleave x n) (k := 2 * j) (by omega)
    rwa [interleave_even] at h
  mn j hj := by
    have h := gs_mem (interleave x n) (k := 2 * j + 1) (by omega)
    rwa [interleave_odd] at h
  ln j hj := by
    have h := gs_last (interleave x n) (k := 2 * j + 1) (by omega)
    rwa [interleave_odd] at h

/-- The growth of the operator norm of the adjoint. -/
def mseq (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => a * mseq a j + 1

/-- The growth of the areas under the adjoint. -/
def pseq (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => a * pseq a j + mseq a j

lemma mseq_eq {a : ℝ} (ha : 1 < a) (j : ℕ) : mseq a j = (a ^ (j + 1) - 1) / (a - 1) := by
  have h : a - 1 ≠ 0 := by linarith
  induction j with
  | zero => rw [mseq]; field_simp; ring
  | succ j ih => rw [mseq, ih]; field_simp; ring

lemma mseq_le {a : ℝ} (ha : 1 < a) (j : ℕ) : mseq a j ≤ a / (a - 1) * a ^ j := by
  rw [mseq_eq ha, pow_succ, div_mul_eq_mul_div]
  have : 0 < a - 1 := by linarith
  gcongr; linarith

lemma mseq_pos {a : ℝ} (ha : 0 ≤ a) (j : ℕ) : 1 ≤ mseq a j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [mseq]; nlinarith

lemma pseq_nonneg {a : ℝ} (ha : 0 ≤ a) (j : ℕ) : 0 ≤ pseq a j := by
  induction j with
  | zero => exact zero_le_one
  | succ j ih => rw [pseq]; have := mseq_pos ha j; positivity

lemma pseq_le {a : ℝ} (ha : 1 < a) (j : ℕ) : pseq a j ≤ a / (a - 1) * ((j + 1) * a ^ j) := by
  have h1 : 0 < a - 1 := by linarith
  have hc : 1 ≤ a / (a - 1) := by rw [le_div_iff₀ h1]; linarith
  induction j with
  | zero => simpa [pseq] using hc
  | succ j ih =>
    rw [pseq]
    have h2 := mseq_le ha j
    have h3 : a / (a - 1) * a ^ j ≤ a / (a - 1) * (a ^ j * a) := by
      have : 0 < a ^ j := by positivity
      have : a ^ j ≤ a ^ j * a := by nlinarith
      gcongr
    push_cast
    calc a * pseq a j + mseq a j
        ≤ a * (a / (a - 1) * ((j + 1) * a ^ j)) + a / (a - 1) * (a ^ j * a) := by gcongr; linarith
      _ = _ := by ring

section Longest

/-- The longest of the first `N` vectors. -/
noncomputable def longest (p : ℕ → Vec d) : ℕ → Vec d
  | 0 => 0
  | N + 1 => if ‖longest p N‖ < ‖p N‖ then p N else longest p N

lemma le_longest (p : ℕ → Vec d) {i N : ℕ} (h : i < N) : ‖p i‖ ≤ ‖longest p N‖ := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [longest]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · have := ih h
      split_ifs <;> linarith
    · split_ifs with h' <;> linarith

lemma longest_mem (p : ℕ → Vec d) (N : ℕ) (P : Vec d → Prop) (h0 : P 0) (h : ∀ i < N, P (p i)) :
    P (longest p N) := by
  induction N with
  | zero => exact h0
  | succ N ih =>
    rw [longest]
    split_ifs
    · exact h N (by omega)
    · exact ih fun i hi => h i (by omega)

lemma longest_congr {p p' : ℕ → Vec d} {N : ℕ} (h : ∀ i < N, p i = p' i) :
    longest p N = longest p' N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [longest, longest, ih fun i hi => h i (by omega), h N (by omega)]

lemma measurable_longest {α : Type*} [MeasurableSpace α] {p : α → ℕ → Vec d}
    (hp : ∀ i, Measurable fun a => p a i) (N : ℕ) : Measurable fun a => longest (p a) N := by
  induction N with
  | zero => exact measurable_const
  | succ N ih => exact Measurable.ite (measurableSet_lt ih.norm (hp N).norm) (hp N) ih

end Longest

namespace Track

variable {T : ℕ} {x n f : ℕ → Vec d} (h : Track T x n f) {l : ℝ}
include h

/-- The queries are orthogonal to the directions of the later replies. -/
lemma xq {i j : ℕ} (hi : i ≤ j) (hj : j < T) : ⟪x i, f (2 * j + 1)⟫ = 0 := by
  rw [real_inner_comm]
  exact h.of.later (h.mx i (by omega)) (by omega) (by omega)

lemma qq {i j : ℕ} (hij : i ≠ j) (hi : i < T) (hj : j < T) :
    ⟪f (2 * i + 1), f (2 * j + 1)⟫ = 0 := h.of.ne (by omega) (by omega) (by omega)

lemma adj_q {j : ℕ} (hj : j < T) :
    adj x (fun j => f (2 * j + 1)) l j (f (2 * j + 1)) = f (2 * j + 1) :=
  adj_of_orth fun _ hi => h.qq hi.ne (by omega) hj

lemma hid_q {j : ℕ} (hj : j < T) :
    hid x (fun j => f (2 * j + 1)) l j (f (2 * j + 1)) = f (2 * j + 1) :=
  hid_of_orth fun _ hi => h.xq hi.le hj

lemma step {j : ℕ} (hj : j < T) : Step (adj x (fun j => f (2 * j + 1)) l j)
    (fun y => ∀ i < j, ⟪x i, y⟫ = 0) (x j) (f (2 * j + 1)) where
  add y z hy hz c i hi := by rw [inner_add_right, inner_smul_right, hy i hi, hz i hi]; ring
  hu i hi := h.ox.ne (by omega) hj hi.ne
  hp i hi := h.xq hi.le hj
  nu := h.ox.self hj
  np := h.of.self (by omega)
  up := h.xq le_rfl hj
  fix := h.adj_q hj
  orth w _ hw := by rw [real_inner_comm, ← inner_hid, h.hid_q hj, real_inner_comm]; exact hw

variable (hl : 1 ≤ l ^ 2)
include hl

lemma adj_bound {j : ℕ} (hj : j ≤ T) {y : Vec d} (hy : ∀ i < j, ⟪x i, y⟫ = 0) :
    ‖adj x (fun j => f (2 * j + 1)) l j y‖ ^ 2 ≤ mseq (l ^ 2) j * ‖y‖ ^ 2 := by
  induction j generalizing y with
  | zero => rw [adj_zero, mseq, one_mul]
  | succ j ih =>
    rw [adj_succ, mseq]
    exact (h.step (by omega)).grow hl (zero_le_one.trans (mseq_pos (by linarith) j))
      (fun y hy => ih (by omega) hy) (fun i hi => hy i (by omega)) (hy j (by omega))

lemma adj_area {j : ℕ} (hj : j ≤ T) {y z : Vec d} (hy : ∀ i < j, ⟪x i, y⟫ = 0)
    (hz : ∀ i < j, ⟪x i, z⟫ = 0) :
    area (adj x (fun j => f (2 * j + 1)) l j y) (adj x (fun j => f (2 * j + 1)) l j z)
      ≤ pseq (l ^ 2) j * area y z := by
  induction j generalizing y z with
  | zero => rw [adj_zero, adj_zero, pseq, one_mul]
  | succ j ih =>
    rw [adj_succ, adj_succ, pseq]
    exact (h.step (by omega)).grow_area hl (zero_le_one.trans (mseq_pos (by linarith) j))
      (pseq_nonneg (by linarith) j) (fun y hy => h.adj_bound hl (by omega) hy)
      (fun y z hy hz => ih (by omega) hy hz) (fun i hi => hy i (by omega)) (hy j (by omega))
      (fun i hi => hz i (by omega)) (hz j (by omega))

end Track

/-- The images of the frame vectors under the adjoint, at date `K`. -/
noncomputable def images (x f : ℕ → Vec d) (l : ℝ) (K i : ℕ) : Vec d :=
  adj x (fun j => f (2 * j + 1)) l K (resid x K (f i))

/-- The direction of the white hidden vector that dominates after `K` replies. -/
noncomputable def lead (x f : ℕ → Vec d) (l : ℝ) (K : ℕ) : Vec d :=
  unitize (longest (images x f l K) (2 * K))

/-- The part of the adjoint that is orthogonal to a unit vector `e`. -/
noncomputable def rest (x f : ℕ → Vec d) (l : ℝ) (e : Vec d) (j : ℕ) : Vec d →ₗ[ℝ] Vec d :=
  (resid (fun _ => e) 1).comp (adj x (fun j => f (2 * j + 1)) l j)

lemma rest_apply (x f : ℕ → Vec d) (l : ℝ) (e : Vec d) (j : ℕ) (y : Vec d) :
    rest x f l e j y = adj x (fun j => f (2 * j + 1)) l j y
      - ⟪e, adj x (fun j => f (2 * j + 1)) l j y⟫ • e := by
  rw [rest, LinearMap.comp_apply, resid_succ, resid_zero]

lemma ortho_single {e : Vec d} (he : ‖e‖ = 1) : Ortho (fun _ => e) 1 := by
  intro i hi j hj
  rw [real_inner_self_eq_norm_sq, he, if_pos (by omega)]; norm_num

namespace Track

variable {T : ℕ} {x n f : ℕ → Vec d} (h : Track T x n f) {l : ℝ} {K : ℕ}
include h

lemma x_mem {j : ℕ} (hj : j < T) {k : ℕ} (hk : 2 * j + 1 ≤ k) (hk' : k ≤ 2 * T) :
    resid f k (x j) = 0 := (h.of.mono hk').resid_mono (h.mx j hj) hk

lemma q_mem {j k : ℕ} (hk : 2 * j + 2 ≤ k) (hk' : k ≤ 2 * T) :
    resid f k (f (2 * j + 1)) = 0 := (h.of.mono hk').resid_mem (by omega)

lemma adj_mem {j k : ℕ} (hj : 2 * j ≤ k) (hk : k ≤ 2 * T) {y : Vec d} (hy : resid f k y = 0) :
    resid f k (adj x (fun j => f (2 * j + 1)) l j y) = 0 := by
  induction j generalizing y with
  | zero => exact hy
  | succ j ih =>
    rw [adj_succ, map_add, map_smul, ih (by omega) hy,
      ih (by omega) (h.x_mem (by omega) (by omega) hk), smul_zero, add_zero]

lemma hid_mem {j k : ℕ} (hj : 2 * j ≤ k) (hk : k ≤ 2 * T) {y : Vec d} (hy : resid f k y = 0) :
    resid f k (hid x (fun j => f (2 * j + 1)) l j y) = 0 := by
  induction j with
  | zero => exact hy
  | succ j ih =>
    rw [hid_succ, map_add, map_smul, ih (by omega), h.q_mem (by omega) hk, smul_zero,
      add_zero]

lemma residx_mem {j k : ℕ} (hj : 2 * j ≤ k + 1) (hk : k ≤ 2 * T) {y : Vec d} (hy : resid f k y = 0) :
    resid f k (resid x j y) = 0 := by
  rw [resid_apply x, map_sub, map_sum, hy, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [map_smul, h.x_mem (by omega) (by omega) hk, smul_zero]

variable (hl : 1 ≤ l ^ 2)

lemma images_mem (hK : K ≤ T) {i : ℕ} (hi : i < 2 * K) : resid f (2 * K) (images x f l K i) = 0 :=
  h.adj_mem le_rfl (by omega) (h.residx_mem (by omega) (by omega)
    ((h.of.mono (by omega)).resid_mem hi))

lemma longest_ne (hK : K ≤ T) (hK0 : 0 < K) : longest (images x f l K) (2 * K) ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have h1 := le_longest (images x f l (k + 1)) (show 2 * k + 1 < 2 * (k + 1) by omega)
  have h2 : images x f l (k + 1) (2 * k + 1) = f (2 * k + 1)
      + l • adj x (fun j => f (2 * j + 1)) l k (x k) := by
    rw [images, resid_of_orth fun i hi => h.xq (by omega) (by omega), adj_succ, h.adj_q (by omega),
      h.of.self (by omega), mul_one]
  have h3 : ⟪f (2 * k + 1), images x f l (k + 1) (2 * k + 1)⟫ = 1 := by
    rw [h2, inner_add_right, h.of.self (by omega), inner_smul_right,
      (h.step (l := l) (show k < T by omega)).orth (x k) (h.step (l := l) (show k < T by omega)).hu
        (by rw [real_inner_comm]; exact h.xq le_rfl (by omega))]
    ring
  intro h0
  rw [h0, norm_zero] at h1
  rw [norm_le_zero_iff.1 h1, inner_zero_right] at h3
  norm_num at h3

lemma lead_norm (hK : K ≤ T) (hK0 : 0 < K) : ‖lead x f l K‖ = 1 := norm_unitize (h.longest_ne hK hK0)

lemma lead_mem (hK : K ≤ T) : resid f (2 * K) (lead x f l K) = 0 := by
  rw [lead, unitize, map_smul]
  rw [longest_mem (images x f l K) (2 * K) (fun y => resid f (2 * K) y = 0) (map_zero _)
    fun i hi => h.images_mem hK hi, smul_zero]

include hl

/-- The image of each frame vector is almost a multiple of the leading direction. -/
lemma images_rest (hK : K ≤ T) (hK0 : 0 < K) {i : ℕ} (hi : i < 2 * K) :
    ‖resid (fun _ => lead x f l K) 1 (images x f l K i)‖ ^ 2 ≤ √(pseq (l ^ 2) K) := by
  have hne := h.longest_ne (l := l) hK hK0
  have hle := le_longest (images x f l K) hi
  have hun : ∀ i, i < 2 * K → ‖resid x K (f i)‖ ^ 2 ≤ 1 := fun i hi => by
    rw [(h.ox.mono hK).norm_resid, h.of.norm (by omega)]
    have : 0 ≤ ∑ i_1 ∈ Finset.range K, ⟪x i_1, f i⟫ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hp := pseq_nonneg (show (0 : ℝ) ≤ l ^ 2 by positivity) K
  have harea : area (images x f l K i) (longest (images x f l K) (2 * K)) ≤ pseq (l ^ 2) K := by
    refine longest_mem (images x f l K) (2 * K)
      (fun y => area (images x f l K i) y ≤ pseq (l ^ 2) K) (by simpa [area] using hp)
      fun k hk => ?_
    refine (h.adj_area hl hK (fun j hj => (h.ox.mono hK).inner_resid hj _)
      (fun j hj => (h.ox.mono hK).inner_resid hj _)).trans ?_
    have h1 := hun i hi
    have h2 := hun k hk
    have h3 : area (resid x K (f i)) (resid x K (f k)) ≤ 1 := by
      rw [area, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ⟪resid x K (f i), resid x K (f k)⟫, sq_nonneg ‖resid x K (f i)‖,
        sq_nonneg ‖resid x K (f k)‖]
    nlinarith
  have he := ortho_single (h.lead_norm (l := l) hK hK0)
  have hform := he.norm_resid (images x f l K i)
  rw [Finset.sum_range_one] at hform
  set w := images x f l K i
  set L := longest (images x f l K) (2 * K) with hL
  have hLpos : 0 < ‖L‖ := norm_pos_iff.2 hne
  have hin : ⟪lead x f l K, w⟫ = ‖L‖⁻¹ * ⟪w, L⟫ := by
    rw [lead, unitize, inner_smul_left, real_inner_comm, ← hL]; simp
  rw [area, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at harea
  have h1 : ‖resid (fun _ => lead x f l K) 1 w‖ ^ 2 * ‖L‖ ^ 2 ≤ pseq (l ^ 2) K := by
    rw [hform, hin]
    calc _ = ‖w‖ ^ 2 * ‖L‖ ^ 2 - ⟪w, L⟫ ^ 2 := by field_simp
      _ ≤ _ := harea
  have h2 : ‖resid (fun _ => lead x f l K) 1 w‖ ^ 2 ≤ ‖L‖ ^ 2 := by
    rw [hform]
    nlinarith [sq_nonneg ⟪lead x f l K, w⟫, norm_nonneg w]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg ‖resid (fun _ => lead x f l K) 1 w‖]

/-- After `K` replies the adjoint has rank one up to a smaller remainder. -/
lemma rest_start (hK : K ≤ T) (hK0 : 0 < K) {y : Vec d} (hy : ∀ i < K, ⟪x i, y⟫ = 0) :
    ‖rest x f l (lead x f l K) K y‖ ^ 2 ≤ (4 * K * √(pseq (l ^ 2) K) + 2) * ‖y‖ ^ 2 := by
  have ho := h.of.mono (show 2 * K ≤ 2 * T by omega)
  set e := lead x f l K
  have he := ortho_single (h.lead_norm (l := l) hK hK0)
  set w := resid f (2 * K) y with hw
  have hxw : ∀ i < K, ⟪x i, w⟫ = 0 := fun i hi => by
    rw [hw, ← resid_symm, h.x_mem (by omega) (by omega) (by omega), inner_zero_left]
  have hyw : y = ∑ i ∈ Finset.range (2 * K), ⟪f i, y⟫ • f i + w := by rw [hw, resid_apply]; abel
  have h1 : adj x (fun j => f (2 * j + 1)) l K y
      = ∑ i ∈ Finset.range (2 * K), ⟪f i, y⟫ • images x f l K i + w := by
    have h2 : adj x (fun j => f (2 * j + 1)) l K w = w :=
      adj_of_orth fun i hi => ho.inner_resid (by omega) y
    have h3 : y = ∑ i ∈ Finset.range (2 * K), ⟪f i, y⟫ • resid x K (f i) + w := by
      conv_lhs => rw [← resid_of_orth hy, hyw, map_add, map_sum, resid_of_orth hxw]
      simp only [map_smul]
    conv_lhs => rw [h3, map_add, h2, map_sum]
    simp only [map_smul, images]
  have h4 : rest x f l e K y = ∑ i ∈ Finset.range (2 * K),
      ⟪f i, y⟫ • resid (fun _ => e) 1 (images x f l K i) + resid (fun _ => e) 1 w := by
    rw [rest, LinearMap.comp_apply, h1, map_add, map_sum]
    simp only [map_smul]
  have hb1 : ‖∑ i ∈ Finset.range (2 * K), ⟪f i, y⟫ • resid (fun _ => e) 1 (images x f l K i)‖ ^ 2
      ≤ 2 * K * √(pseq (l ^ 2) K) * ‖y‖ ^ 2 := by
    calc _ ≤ (∑ i ∈ Finset.range (2 * K),
          |⟪f i, y⟫| * ‖resid (fun _ => e) 1 (images x f l K i)‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (∑ i ∈ Finset.range (2 * K), |⟪f i, y⟫| ^ 2) *
          ∑ i ∈ Finset.range (2 * K), ‖resid (fun _ => e) 1 (images x f l K i)‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ ‖y‖ ^ 2 * ∑ i ∈ Finset.range (2 * K), √(pseq (l ^ 2) K) := by
          have h5 := ho.bessel y
          simp only [sq_abs]
          exact mul_le_mul h5 (Finset.sum_le_sum fun i hi =>
            h.images_rest hl hK hK0 (Finset.mem_range.1 hi))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hb2 : ‖resid (fun _ => e) 1 w‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have h5 := he.norm_resid w
    have h6 := ho.norm_resid y
    have h7 : 0 ≤ ∑ i ∈ Finset.range 1, ⟪e, w⟫ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h8 : 0 ≤ ∑ i ∈ Finset.range (2 * K), ⟪f i, y⟫ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← hw] at h6
    linarith
  rw [h4]
  have h9 := norm_add_le (∑ i ∈ Finset.range (2 * K),
    ⟪f i, y⟫ • resid (fun _ => e) 1 (images x f l K i)) (resid (fun _ => e) 1 w)
  set A := ‖∑ i ∈ Finset.range (2 * K), ⟪f i, y⟫ • resid (fun _ => e) 1 (images x f l K i)‖
  set B := ‖resid (fun _ => e) 1 w‖
  have h10 := pow_le_pow_left₀ (norm_nonneg _) h9 2
  nlinarith [sq_nonneg (A - B)]

end Track

end AdaptiveSpike
