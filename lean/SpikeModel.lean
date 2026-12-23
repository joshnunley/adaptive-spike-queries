import SpikeFrame
import SpikeFresh

/-! # Adaptive matrix products and their orthonormal form -/

set_option linter.unusedSectionVars false

open MeasureTheory
open scoped RealInnerProductSpace

namespace AdaptiveSpike

variable {d : ℕ}

/-- The first `T` replies of the matrix `M` to adaptive queries, with zeros afterwards. The query at
date `j` is computed from the replies before date `j`. -/
noncomputable def run (q : ℕ → (ℕ → Vec d) → Vec d) (M : Flat d) : ℕ → ℕ → Vec d
  | 0 => fun _ => 0
  | j + 1 => Function.update (run q M j) j (act M (q j (run q M j)))

/-- From the replies `r` to orthonormal directions, compute the directions (first component) and the
replies to the original queries (second component). -/
noncomputable def build (q : ℕ → (ℕ → Vec d) → Vec d) (r : ℕ → Vec d) :
    ℕ → (ℕ → Vec d) × (ℕ → Vec d)
  | 0 => (fun _ => 0, fun _ => 0)
  | j + 1 =>
    (Function.update (build q r j).1 j (pick (build q r j).1 j (q j (build q r j).2)),
      Function.update (build q r j).2 j (∑ i ∈ Finset.range (j + 1),
        ⟪Function.update (build q r j).1 j (pick (build q r j).1 j (q j (build q r j).2)) i,
          q j (build q r j).2⟫ • r i))

/-- The orthonormal direction explored at date `j`. -/
noncomputable def dir (q : ℕ → (ℕ → Vec d) → Vec d) (j : ℕ) (r : ℕ → Vec d) : Vec d :=
  pick (build q r j).1 j (q j (build q r j).2)

lemma run_of_le (q : ℕ → (ℕ → Vec d) → Vec d) (M : Flat d) {i j : ℕ} (h : j ≤ i) :
    run q M j i = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run, Function.update_of_ne (by omega), ih (by omega)]

lemma run_of_lt (q : ℕ → (ℕ → Vec d) → Vec d) (M : Flat d) {i j : ℕ} (h : i < j) :
    run q M j i = act M (q i (run q M i)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [run, Function.update_of_ne h.ne, ih h]
    · rw [run, Function.update_self]

lemma run_agree (q : ℕ → (ℕ → Vec d) → Vec d) (M : Flat d) {i j k : ℕ} (h : i < j) (hk : i < k) :
    run q M j i = run q M k i := by rw [run_of_lt q M h, run_of_lt q M hk]

/-- The replies up to an earlier date are a truncation of the replies up to a later date. -/
lemma run_truncate (q : ℕ → (ℕ → Vec d) → Vec d) (M : Flat d) {j k : ℕ} (h : j ≤ k) :
    run q M j = fun i => if i < j then run q M k i else 0 := by
  funext i
  by_cases hi : i < j
  · rw [if_pos hi, run_agree q M hi (hi.trans_le h)]
  · rw [if_neg hi, run_of_le q M (not_lt.1 hi)]

lemma build_before (q : ℕ → (ℕ → Vec d) → Vec d) (j : ℕ) : Before j (fun r => build q r j) := by
  induction j with
  | zero => intro n n' _; rfl
  | succ j ih =>
    intro n n' hn
    have h := ih n n' fun i hi => hn i (by omega)
    simp only [build] at h ⊢
    rw [h]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hn i (Finset.mem_range.1 hi)]

lemma dir_before (q : ℕ → (ℕ → Vec d) → Vec d) (j : ℕ) : Before j (dir q j) := by
  intro n n' hn
  have h := build_before q j n n' hn
  simp only [dir] at h ⊢
  rw [h]

lemma build_fst (q : ℕ → (ℕ → Vec d) → Vec d) (r : ℕ → Vec d) {i j : ℕ} (h : i < j) :
    (build q r j).1 i = dir q i r := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [build]; simp only [Function.update_of_ne h.ne]; exact ih h
    · rw [build]; simp only [Function.update_self]; rfl

lemma dir_eq (q : ℕ → (ℕ → Vec d) → Vec d) (r : ℕ → Vec d) (j : ℕ) :
    dir q j r = pick (fun i => dir q i r) j (q j (build q r j).2) :=
  pick_congr (fun _ hi => build_fst q r hi) _

lemma dir_ortho (q : ℕ → (ℕ → Vec d) → Vec d) (r : ℕ → Vec d) : Ortho (fun i => dir q i r) d := by
  have h : ∀ k ≤ d, Ortho (fun i => dir q i r) k := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk
      have ho := ih (by omega)
      have hs := pick_spec ho (by omega : k < d) (q k (build q r k).2)
      rw [← dir_eq] at hs
      exact ho.succ hs.1 hs.2
  exact h d le_rfl

/-- Each query is a combination of the directions explored so far. -/
lemma query_expand (q : ℕ → (ℕ → Vec d) → Vec d) (r : ℕ → Vec d) {j : ℕ} (hj : j < d) :
    q j (build q r j).2 = ∑ i ∈ Finset.range (j + 1),
      ⟪dir q i r, q j (build q r j).2⟫ • dir q i r := by
  have h := (pick_resid ((dir_ortho q r).mono hj.le) hj (q j (build q r j).2)).1
  rw [← dir_eq, resid_apply, sub_eq_iff_eq_add] at h
  rw [Finset.sum_range_succ, add_comm]
  exact h

lemma build_snd_succ (q : ℕ → (ℕ → Vec d) → Vec d) (r : ℕ → Vec d) (j : ℕ) :
    (build q r (j + 1)).2 = Function.update (build q r j).2 j (∑ i ∈ Finset.range (j + 1),
        ⟪dir q i r, q j (build q r j).2⟫ • r i) := by
  refine congrArg (Function.update _ j) (Finset.sum_congr rfl fun i hi => ?_)
  rw [← build_fst q r (Finset.mem_range.1 hi), build]

lemma act_add (M : Flat d) (x y : Vec d) : act M (x + y) = act M x + act M y :=
  vec_ext fun z => by simp only [inner_add_right, inner_act, tens_add_right, inner_add_left]

lemma act_smul (M : Flat d) (c : ℝ) (x : Vec d) : act M (c • x) = c • act M x :=
  vec_ext fun z => by
    simp only [inner_smul_right, inner_act, tens_smul_right, inner_smul_left, conj_trivial]

lemma act_zero (M : Flat d) : act M 0 = 0 := by simpa using act_smul M 0 0

lemma act_sum {ι : Type*} (M : Flat d) (s : Finset ι) (f : ι → Vec d) :
    act M (∑ i ∈ s, f i) = ∑ i ∈ s, act M (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [act_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]

/-- The replies to the original queries are computed from the replies to the orthonormal ones. -/
theorem run_eq_build (q : ℕ → (ℕ → Vec d) → Vec d) (M : Flat d) {j : ℕ} (hj : j ≤ d) :
    run q M j = (build q (run (dir q) M j) j).2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hb : build q (run (dir q) M (j + 1)) j = build q (run (dir q) M j) j :=
      build_before q j _ _ fun i hi => run_agree _ _ (by omega) hi
    rw [build_snd_succ, hb, ← ih (by omega), run]
    congr 1
    have hq := query_expand q (run (dir q) M (j + 1)) (by omega : j < d)
    rw [hb, ← ih (by omega)] at hq
    conv_lhs => rw [hq]
    rw [act_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [act_smul, run_of_lt _ _ hi]
    congr 2
    exact dir_before q i _ _ fun k hk => run_agree _ _ (by omega) hk

section Measurability

variable {α : Type*} [MeasurableSpace α] {q : ℕ → α → (ℕ → Vec d) → Vec d}

lemma measurable_run (hq : ∀ j, Measurable fun p : α × (ℕ → Vec d) => q j p.1 p.2) (j : ℕ) :
    Measurable fun p : α × Flat d => run (fun j => q j p.1) p.2 j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have h1 : Measurable fun p : α × Flat d => q j p.1 (run (fun j => q j p.1) p.2 j) :=
      (hq j).comp (measurable_fst.prodMk ih)
    have h2 : Measurable fun p : α × Flat d =>
        act p.2 (q j p.1 (run (fun j => q j p.1) p.2 j)) :=
      measurable_act.comp (measurable_snd.prodMk h1)
    exact (measurable_update_pair j).comp (ih.prodMk h2)

lemma measurable_build (hq : ∀ j, Measurable fun p : α × (ℕ → Vec d) => q j p.1 p.2) (j : ℕ) :
    Measurable fun p : α × (ℕ → Vec d) => build (fun j => q j p.1) p.2 j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    obtain ⟨B, hB⟩ : ∃ B : α × (ℕ → Vec d) → (ℕ → Vec d) × (ℕ → Vec d),
        ∀ p, build (fun j => q j p.1) p.2 j = B p := ⟨_, fun _ => rfl⟩
    simp only [hB] at ih
    simp only [build, hB]
    have hq1 : Measurable fun p : α × (ℕ → Vec d) => q j p.1 (B p).2 :=
      (hq j).comp (measurable_fst.prodMk ih.snd)
    have hp : Measurable fun p : α × (ℕ → Vec d) => pick (B p).1 j (q j p.1 (B p).2) :=
      Measurable.comp (g := fun p : (ℕ → Vec d) × Vec d => pick p.1 j p.2)
        (f := fun p => ((B p).1, q j p.1 (B p).2)) (measurable_pick j) (ih.fst.prodMk hq1)
    have hx : Measurable fun p : α × (ℕ → Vec d) =>
        Function.update (B p).1 j (pick (B p).1 j (q j p.1 (B p).2)) :=
      (measurable_update_pair j).comp (ih.fst.prodMk hp)
    have hs : Measurable fun p : α × (ℕ → Vec d) => ∑ i ∈ Finset.range (j + 1),
        ⟪Function.update (B p).1 j (pick (B p).1 j (q j p.1 (B p).2)) i, q j p.1 (B p).2⟫
          • p.2 i := by
      refine Finset.measurable_sum _ fun i _ => ?_
      have hxi : Measurable fun p : α × (ℕ → Vec d) =>
          Function.update (B p).1 j (pick (B p).1 j (q j p.1 (B p).2)) i :=
        (measurable_pi_iff.1 hx) i
      have hr : Measurable fun p : α × (ℕ → Vec d) => p.2 i := by fun_prop
      exact (Measurable.inner (𝕜 := ℝ) hxi hq1).smul hr
    exact hx.prodMk ((measurable_update_pair j).comp (ih.snd.prodMk hs))

lemma measurable_dir (hq : ∀ j, Measurable fun p : α × (ℕ → Vec d) => q j p.1 p.2) (j : ℕ) :
    Measurable fun p : α × (ℕ → Vec d) => dir (fun j => q j p.1) j p.2 := by
  have ih := measurable_build hq j
  obtain ⟨B, hB⟩ : ∃ B : α × (ℕ → Vec d) → (ℕ → Vec d) × (ℕ → Vec d),
      ∀ p, build (fun j => q j p.1) p.2 j = B p := ⟨_, fun _ => rfl⟩
  simp only [hB] at ih
  simp only [dir, hB]
  have hq1 : Measurable fun p : α × (ℕ → Vec d) => q j p.1 (B p).2 :=
    (hq j).comp (measurable_fst.prodMk ih.snd)
  exact Measurable.comp (g := fun p : (ℕ → Vec d) × Vec d => pick p.1 j p.2)
    (f := fun p => ((B p).1, q j p.1 (B p).2)) (measurable_pick j) (ih.fst.prodMk hq1)

end Measurability

end AdaptiveSpike
