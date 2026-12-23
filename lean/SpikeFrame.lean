import SpikeTensor
import SpikeSphere

/-! # Orthonormal lists, residuals and a measurable next direction -/

set_option linter.unusedSectionVars false

open MeasureTheory Module
open scoped RealInnerProductSpace

namespace AdaptiveSpike

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first `k` vectors of the list are orthonormal. -/
def Ortho (f : ℕ → E) (k : ℕ) : Prop := ∀ i < k, ∀ j < k, ⟪f i, f j⟫ = if i = j then 1 else 0

lemma Ortho.mono {f : ℕ → E} {j k : ℕ} (h : Ortho f k) (hj : j ≤ k) : Ortho f j :=
  fun i hi l hl => h i (hi.trans_le hj) l (hl.trans_le hj)

lemma Ortho.norm {f : ℕ → E} {k i : ℕ} (h : Ortho f k) (hi : i < k) : ‖f i‖ = 1 := by
  have := h i hi i hi
  rw [real_inner_self_eq_norm_sq, if_pos rfl] at this
  nlinarith [norm_nonneg (f i)]

lemma Ortho.ne {f : ℕ → E} {k i j : ℕ} (h : Ortho f k) (hi : i < k) (hj : j < k) (hij : i ≠ j) :
    ⟪f i, f j⟫ = 0 := by rw [h i hi j hj, if_neg hij]

lemma Ortho.self {f : ℕ → E} {k i : ℕ} (h : Ortho f k) (hi : i < k) : ⟪f i, f i⟫ = 1 := by
  rw [h i hi i hi, if_pos rfl]

lemma Ortho.congr {f g : ℕ → E} {k : ℕ} (h : Ortho f k) (hg : ∀ i < k, g i = f i) : Ortho g k :=
  fun i hi j hj => by rw [hg i hi, hg j hj]; exact h i hi j hj

/-- Subtract the projection onto the first `k` vectors of an orthonormal list. -/
noncomputable def resid (f : ℕ → E) (k : ℕ) : E →ₗ[ℝ] E :=
  LinearMap.id - ∑ i ∈ Finset.range k,
    (LinearMap.toSpanSingleton ℝ E (f i)).comp (innerSL ℝ (f i)).toLinearMap

lemma resid_apply (f : ℕ → E) (k : ℕ) (a : E) :
    resid f k a = a - ∑ i ∈ Finset.range k, ⟪f i, a⟫ • f i := by
  simp [resid, LinearMap.sum_apply]

lemma resid_zero (f : ℕ → E) (a : E) : resid f 0 a = a := by simp [resid_apply]

lemma resid_succ (f : ℕ → E) (k : ℕ) (a : E) :
    resid f (k + 1) a = resid f k a - ⟪f k, a⟫ • f k := by
  rw [resid_apply, resid_apply, Finset.sum_range_succ]; abel

lemma resid_congr {f g : ℕ → E} {k : ℕ} (h : ∀ i < k, f i = g i) : resid f k = resid g k := by
  ext a
  rw [resid_apply, resid_apply]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

lemma resid_symm (f : ℕ → E) (k : ℕ) (a b : E) : ⟪resid f k a, b⟫ = ⟪a, resid f k b⟫ := by
  rw [resid_apply, resid_apply, inner_sub_left, inner_sub_right, sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, real_inner_comm (f i) a]; simp [mul_comm]

lemma Ortho.inner_sum {f : ℕ → E} {k i : ℕ} (h : Ortho f k) (hi : i < k) (c : ℕ → ℝ) :
    ⟪f i, ∑ j ∈ Finset.range k, c j • f j⟫ = c i := by
  rw [_root_.inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, h.self hi, mul_one]
  · intro j hj hji
    rw [inner_smul_right, h.ne hi (Finset.mem_range.1 hj) (Ne.symm hji), mul_zero]
  · intro h'; exact absurd (Finset.mem_range.2 hi) h'

lemma Ortho.inner_resid {f : ℕ → E} {k i : ℕ} (h : Ortho f k) (hi : i < k) (a : E) :
    ⟪f i, resid f k a⟫ = 0 := by
  rw [resid_apply, inner_sub_right, h.inner_sum hi, sub_self]

lemma resid_of_orth {f : ℕ → E} {k : ℕ} {a : E} (h : ∀ i < k, ⟪f i, a⟫ = 0) : resid f k a = a := by
  rw [resid_apply, Finset.sum_eq_zero, sub_zero]
  intro i hi; rw [h i (Finset.mem_range.1 hi), zero_smul]

lemma Ortho.resid_idem {f : ℕ → E} {k : ℕ} (h : Ortho f k) (a : E) :
    resid f k (resid f k a) = resid f k a := resid_of_orth fun _ hi => h.inner_resid hi a

lemma Ortho.resid_mem {f : ℕ → E} {k i : ℕ} (h : Ortho f k) (hi : i < k) : resid f k (f i) = 0 := by
  rw [resid_apply, Finset.sum_eq_single i]
  · rw [h.self hi, one_smul, sub_self]
  · intro j hj hji; rw [h.ne (Finset.mem_range.1 hj) hi hji, zero_smul]
  · intro h'; exact absurd (Finset.mem_range.2 hi) h'

lemma Ortho.norm_resid {f : ℕ → E} {k : ℕ} (h : Ortho f k) (a : E) :
    ‖resid f k a‖ ^ 2 = ‖a‖ ^ 2 - ∑ i ∈ Finset.range k, ⟪f i, a⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, resid_symm, h.resid_idem, resid_apply, inner_sub_right,
    real_inner_self_eq_norm_sq, _root_.inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, real_inner_comm, sq]

lemma Ortho.bessel {f : ℕ → E} {k : ℕ} (h : Ortho f k) (a : E) :
    ∑ i ∈ Finset.range k, ⟪f i, a⟫ ^ 2 ≤ ‖a‖ ^ 2 := by
  have := h.norm_resid a
  nlinarith [sq_nonneg ‖resid f k a‖]

lemma Ortho.succ {f : ℕ → E} {k : ℕ} (h : Ortho f k) (hn : ‖f k‖ = 1)
    (ho : ∀ i < k, ⟪f i, f k⟫ = 0) : Ortho f (k + 1) := by
  intro i hi j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · exact h i hi j hj
  · rw [ho i hi, if_neg hi.ne]
  · rw [real_inner_comm, ho j hj, if_neg hj.ne']
  · rw [real_inner_self_eq_norm_sq, hn]; norm_num

/-- The first vector of a list that is not in the span, projected and normalized. -/
noncomputable def firstNew (f : ℕ → E) (k : ℕ) : List E → E
  | [] => 0
  | a :: l => open Classical in if resid f k a = 0 then firstNew f k l else unitize (resid f k a)

lemma firstNew_congr {f g : ℕ → E} {k : ℕ} (h : ∀ i < k, f i = g i) (l : List E) :
    firstNew f k l = firstNew g k l := by
  induction l with
  | nil => rfl
  | cons a l ih => unfold firstNew; rw [resid_congr h, ih]

lemma firstNew_spec [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : ℕ → E} {k : ℕ} (h : Ortho f k) (l : List E)
    (hl : ∃ a ∈ l, resid f k a ≠ 0) :
    ‖firstNew f k l‖ = 1 ∧ ∀ i < k, ⟪f i, firstNew f k l⟫ = 0 := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    by_cases ha : resid f k a = 0
    · simp only [firstNew, if_pos ha]
      apply ih
      obtain ⟨b, hb, hb'⟩ := hl
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd ha hb'
      · exact ⟨b, hb, hb'⟩
    · simp only [firstNew, if_neg ha]
      refine ⟨norm_unitize ha, fun i hi => ?_⟩
      rw [unitize, inner_smul_right, h.inner_resid hi, mul_zero]

end General

variable {d : ℕ}

lemma exists_new {f : ℕ → Vec d} {k : ℕ} (hk : k < d) :
    ∃ i, resid f k (stdv i) ≠ 0 := by
  by_contra! hc
  have hs : ∀ y : Vec d, resid f k y = 0 := by
    intro y; rw [stdv_expand y, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hc, smul_zero]
  have htop : Submodule.span ℝ (Set.range fun i : Fin k => f i) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have := hs y
    rw [resid_apply, sub_eq_zero] at this
    rw [this]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩
  have h1 := finrank_range_le_card (R := ℝ) (fun i : Fin k => f i)
  rw [Set.finrank, htop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
  omega

/-- The next direction of a Gram–Schmidt construction: the normalized residual of `a`, or a default
new direction if `a` is in the span already. -/
noncomputable def pick (f : ℕ → Vec d) (k : ℕ) (a : Vec d) : Vec d :=
  firstNew f k (a :: List.ofFn stdv)

lemma pick_congr {f g : ℕ → Vec d} {k : ℕ} (h : ∀ i < k, f i = g i) (a : Vec d) :
    pick f k a = pick g k a := firstNew_congr h _

lemma pick_spec {f : ℕ → Vec d} {k : ℕ} (h : Ortho f k) (hk : k < d) (a : Vec d) :
    ‖pick f k a‖ = 1 ∧ ∀ i < k, ⟪f i, pick f k a⟫ = 0 := by
  refine firstNew_spec h _ ?_
  obtain ⟨i, hi⟩ := exists_new (f := f) hk
  exact ⟨stdv i, List.mem_cons_of_mem _ (by simp [List.mem_ofFn]), hi⟩

lemma pick_resid {f : ℕ → Vec d} {k : ℕ} (h : Ortho f k) (hk : k < d) (a : Vec d) :
    resid f k a = ⟪pick f k a, a⟫ • pick f k a ∧ ⟪pick f k a, a⟫ = ‖resid f k a‖ := by
  obtain ⟨h1, h2⟩ := pick_spec h hk a
  have h3 : ⟪pick f k a, a⟫ = ⟪pick f k a, resid f k a⟫ := by
    rw [← resid_symm, resid_of_orth h2]
  by_cases ha : resid f k a = 0
  · rw [h3, ha]; simp
  · have hp : pick f k a = unitize (resid f k a) := by simp [pick, firstNew, if_neg ha]
    have hn : ‖resid f k a‖ ≠ 0 := norm_ne_zero_iff.2 ha
    have h4 : ⟪pick f k a, a⟫ = ‖resid f k a‖ := by
      rw [h3, hp, unitize, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]; field_simp
    refine ⟨?_, h4⟩
    rw [h4, hp, unitize, smul_smul, mul_inv_cancel₀ hn, one_smul]

@[fun_prop]
lemma measurable_resid (k : ℕ) : Measurable fun p : (ℕ → Vec d) × Vec d => resid p.1 k p.2 := by
  simp_rw [resid_apply]; fun_prop

lemma measurable_firstNew {α : Type*} [MeasurableSpace α] (k : ℕ) (f : α → ℕ → Vec d)
    (hf : Measurable f) (l : List (α → Vec d)) (hl : ∀ a ∈ l, Measurable a) :
    Measurable fun p => firstNew (f p) k (l.map fun a => a p) := by
  induction l with
  | nil => simp [firstNew]
  | cons a l ih =>
    have ha : Measurable a := hl a (by simp)
    have hr : Measurable fun p => resid (f p) k (a p) := by fun_prop
    simp only [List.map_cons, firstNew]
    exact Measurable.ite (measurableSet_eq_fun hr measurable_const)
      (ih fun b hb => hl b (by simp [hb])) (by fun_prop)

@[fun_prop]
lemma measurable_pick (k : ℕ) : Measurable fun p : (ℕ → Vec d) × Vec d => pick p.1 k p.2 := by
  have := measurable_firstNew (d := d) k (fun p : (ℕ → Vec d) × Vec d => p.1) measurable_fst
    ((fun p => p.2) :: List.ofFn fun i => fun _ => stdv i) (by
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact measurable_snd
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
        exact measurable_const)
  simpa [pick, List.map_ofFn, Function.comp_def] using this

section Composed

variable {α : Type*} [MeasurableSpace α]

lemma Measurable.resid' {f : α → ℕ → Vec d} {g : α → Vec d} (hf : Measurable f) (hg : Measurable g)
    (k : ℕ) : Measurable fun a => resid (f a) k (g a) :=
  Measurable.comp (g := fun p : (ℕ → Vec d) × Vec d => resid p.1 k p.2)
    (f := fun a => (f a, g a)) (measurable_resid k) (hf.prodMk hg)

lemma Measurable.pick' {f : α → ℕ → Vec d} {g : α → Vec d} (hf : Measurable f) (hg : Measurable g)
    (k : ℕ) : Measurable fun a => pick (f a) k (g a) :=
  Measurable.comp (g := fun p : (ℕ → Vec d) × Vec d => pick p.1 k p.2)
    (f := fun a => (f a, g a)) (measurable_pick k) (hf.prodMk hg)

lemma Measurable.act' {f : α → Flat d} {g : α → Vec d} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => act (f a) (g a) :=
  Measurable.comp (g := fun p : Flat d × Vec d => act p.1 p.2)
    (f := fun a => (f a, g a)) measurable_act (hf.prodMk hg)

lemma Measurable.tens' {f g : α → Vec d} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => tens (f a) (g a) :=
  Measurable.comp (g := fun p : Vec d × Vec d => tens p.1 p.2)
    (f := fun a => (f a, g a)) measurable_tens (hf.prodMk hg)

lemma Measurable.outer' {f g : α → Vec d} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => outer (f a) (g a) :=
  Measurable.comp (g := fun p : Vec d × Vec d => outer p.1 p.2)
    (f := fun a => (f a, g a)) measurable_outer (hf.prodMk hg)

lemma Measurable.sandResid {f : α → ℕ → Vec d} {g : α → Flat d} (hf : Measurable f)
    (hg : Measurable g) (k : ℕ) : Measurable fun a => sand (resid (f a) k) (g a) := by
  unfold sand
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun e => ?_)
  exact Measurable.inner (𝕜 := ℝ) (Measurable.tens' (Measurable.resid' hf measurable_const k)
    (Measurable.resid' hf measurable_const k)) hg

lemma Measurable.columnResid {f : α → ℕ → Vec d} {x z : α → Vec d} (hf : Measurable f)
    (hx : Measurable x) (hz : Measurable z) (k : ℕ) :
    Measurable fun a => column (resid (f a) k) (x a) (z a) := by
  unfold column
  have h1 : Measurable fun a => resid (f a) k (z a) := Measurable.resid' hf hz k
  have h2 : Measurable fun a => ⟪z a, x a⟫ := Measurable.inner (𝕜 := ℝ) hz hx
  fun_prop

end Composed

lemma Measurable.update' {α S : Type*} [MeasurableSpace α] [MeasurableSpace S] {f : α → ℕ → S}
    {g : α → S} (hf : Measurable f) (hg : Measurable g) (j : ℕ) :
    Measurable fun a => Function.update (f a) j (g a) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : i = j
  · subst h; simpa only [Function.update_self] using hg
  · simp only [Function.update_of_ne h]; exact (measurable_pi_iff.1 hf) i

attribute [irreducible] pick resid

end AdaptiveSpike
