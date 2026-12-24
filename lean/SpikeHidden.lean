import SpikeReduce

/-! # The hidden vector: Gram–Schmidt frame, triangular map and growth of its adjoint -/

set_option linter.unusedSectionVars false

open MeasureTheory
open scoped RealInnerProductSpace

namespace AdaptiveSpike

variable {d : ℕ}

section Span

variable {f : ℕ → Vec d}

/-- Vectors in the span of the first `k` directions are orthogonal to the later ones. -/
lemma Ortho.later {k l : ℕ} (h : Ortho f l) {y : Vec d} (hy : resid f k y = 0) {i : ℕ} (hk : k ≤ i)
    (hi : i < l) : ⟪f i, y⟫ = 0 := by
  rw [resid_apply, sub_eq_zero] at hy
  rw [hy, _root_.inner_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [inner_smul_right, h.ne hi (by omega) (by omega), mul_zero]

lemma Ortho.resid_mono {k l : ℕ} (h : Ortho f l) {y : Vec d} (hy : resid f k y = 0) (hk : k ≤ l) :
    resid f l y = 0 := by
  rw [resid_apply, sub_eq_zero] at hy
  rw [hy, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [map_smul, h.resid_mem (i := j) (by omega), smul_zero]

end Span

/-- Gram–Schmidt orthonormalization of a sequence, with default directions for dependent vectors. -/
noncomputable def gs (a : ℕ → Vec d) (k : ℕ) : Vec d := dir (fun j _ => a j) k (fun _ => 0)

lemma gs_ortho (a : ℕ → Vec d) : Ortho (gs a) d := dir_ortho _ _

lemma gs_eq (a : ℕ → Vec d) (k : ℕ) : gs a k = pick (gs a) k (a k) := dir_eq (fun j _ => a j) _ k

lemma gs_mem (a : ℕ → Vec d) {k : ℕ} (hk : k < d) : resid (gs a) (k + 1) (a k) = 0 := by
  have h := query_expand (fun j _ => a j) (fun _ => 0) hk
  rw [resid_apply, sub_eq_zero]
  exact h

lemma gs_last (a : ℕ → Vec d) {k : ℕ} (hk : k < d) : ⟪gs a k, a k⟫ = ‖resid (gs a) k (a k)‖ := by
  have h := (pick_resid ((gs_ortho a).mono hk.le) hk (a k)).2
  rwa [← gs_eq] at h

lemma gs_congr {a b : ℕ → Vec d} {k : ℕ} (h : ∀ i ≤ k, a i = b i) : gs a k = gs b k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [gs_eq, gs_eq b, h k le_rfl]
    exact pick_congr (fun i hi => ih i hi fun j hj => h j (by omega)) _

lemma measurable_gs {α : Type*} [MeasurableSpace α] {a : α → ℕ → Vec d}
    (ha : ∀ i, Measurable fun p => a p i) (k : ℕ) : Measurable fun p => gs (a p) k := by
  have h := measurable_dir (q := fun j p _ => a p j) (fun j => (ha j).comp measurable_fst) k
  exact Measurable.comp (g := fun p : α × (ℕ → Vec d) => dir (fun j _ => a p.1 j) k p.2)
    (f := fun p => (p, fun _ => 0)) h (measurable_id.prodMk measurable_const)

/-- Alternate two sequences. -/
def interleave (x n : ℕ → Vec d) (k : ℕ) : Vec d := if k % 2 = 0 then x (k / 2) else n (k / 2)

lemma interleave_even (x n : ℕ → Vec d) (j : ℕ) : interleave x n (2 * j) = x j := by
  rw [interleave, if_pos (by omega)]; congr 1; omega

lemma interleave_odd (x n : ℕ → Vec d) (j : ℕ) : interleave x n (2 * j + 1) = n j := by
  rw [interleave, if_neg (by omega)]; congr 1; omega

/-- The hidden vector of a white vector, after `j` replies: a product of shears. -/
noncomputable def hid (x q : ℕ → Vec d) (l : ℝ) : ℕ → Vec d →ₗ[ℝ] Vec d
  | 0 => LinearMap.id
  | j + 1 => hid x q l j +
      l • (LinearMap.toSpanSingleton ℝ (Vec d) (q j)).comp
        ((innerSL ℝ (x j)).toLinearMap.comp (hid x q l j))

/-- The adjoint of `hid`. -/
noncomputable def adj (x q : ℕ → Vec d) (l : ℝ) : ℕ → Vec d →ₗ[ℝ] Vec d
  | 0 => LinearMap.id
  | j + 1 => adj x q l j +
      l • (LinearMap.toSpanSingleton ℝ (Vec d) (adj x q l j (x j))).comp (innerSL ℝ (q j)).toLinearMap

variable {x q : ℕ → Vec d} {l : ℝ}

lemma hid_zero (g : Vec d) : hid x q l 0 g = g := rfl

lemma hid_succ (j : ℕ) (g : Vec d) :
    hid x q l (j + 1) g = hid x q l j g + (l * ⟪x j, hid x q l j g⟫) • q j := by
  simp [hid, mul_smul]

lemma adj_zero (y : Vec d) : adj x q l 0 y = y := rfl

lemma adj_succ (j : ℕ) (y : Vec d) :
    adj x q l (j + 1) y = adj x q l j y + (l * ⟪q j, y⟫) • adj x q l j (x j) := by
  simp [adj, mul_smul]

lemma inner_hid (j : ℕ) (y g : Vec d) : ⟪y, hid x q l j g⟫ = ⟪adj x q l j y, g⟫ := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [hid_succ, adj_succ, inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, ih,
      ih, real_inner_comm (q j) y]
    simp only [conj_trivial]; ring

lemma adj_of_orth {j : ℕ} {y : Vec d} (h : ∀ i < j, ⟪q i, y⟫ = 0) : adj x q l j y = y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [adj_succ, h j (by omega), mul_zero, zero_smul, add_zero, ih fun i hi => h i (by omega)]

lemma hid_of_orth {j : ℕ} {y : Vec d} (h : ∀ i < j, ⟪x i, y⟫ = 0) : hid x q l j y = y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [hid_succ, ih fun i hi => h i (by omega), h j (by omega), mul_zero, zero_smul, add_zero]

/-- The inverse of the hidden map. -/
noncomputable def unhid (x q : ℕ → Vec d) (l : ℝ) (T : ℕ) : Vec d →ₗ[ℝ] Vec d :=
  LinearMap.id - ∑ j ∈ Finset.range T,
    l • (LinearMap.toSpanSingleton ℝ (Vec d) (q j)).comp (innerSL ℝ (x j)).toLinearMap

lemma unhid_succ (T : ℕ) (y : Vec d) :
    unhid x q l (T + 1) y = unhid x q l T y - (l * ⟪x T, y⟫) • q T := by
  simp only [unhid, Finset.sum_range_succ, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, mul_smul]
  simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply]
  abel

lemma hid_unhid {T : ℕ} (h : ∀ i j, i ≤ j → j < T → ⟪x i, q j⟫ = 0) (y : Vec d) :
    hid x q l T (unhid x q l T y) = y := by
  induction T with
  | zero => simp [hid, unhid]
  | succ T ih =>
    have hq : hid x q l T (q T) = q T := hid_of_orth fun i hi => h i T hi.le (by omega)
    rw [hid_succ, unhid_succ, map_sub, map_smul, ih fun i j hi hj => h i j hi (by omega), hq,
      inner_sub_right, inner_smul_right, h T T le_rfl (by omega)]
    simp

lemma det_unhid {T : ℕ} (h : ∀ i j, i ≤ j → j < T → ⟪x i, q j⟫ = 0) :
    LinearMap.det (unhid x q l T) = 1 := det_shear x q l T h

section Growth

variable {A : Vec d →ₗ[ℝ] Vec d} {V : Vec d → Prop} {u p : Vec d} {m : ℝ}

/-- The bounds on `A` that are propagated by one reply. `V` is the space orthogonal to the earlier
queries, `u` is the query and `p` is the new direction of the reply. -/
structure Step (A : Vec d →ₗ[ℝ] Vec d) (V : Vec d → Prop) (u p : Vec d) : Prop where
  add : ∀ y z, V y → V z → ∀ c : ℝ, V (y + c • z)
  hu : V u
  hp : V p
  nu : ⟪u, u⟫ = 1
  np : ⟪p, p⟫ = 1
  up : ⟪u, p⟫ = 0
  fix : A p = p
  orth : ∀ w, V w → ⟪p, w⟫ = 0 → ⟪p, A w⟫ = 0

lemma Step.split (h : Step A V u p) {y : Vec d} (hy : V y) (huy : ⟪u, y⟫ = 0) :
    ∃ y' : Vec d, V (y' + (l * ⟪p, y⟫) • u) ∧ ⟪u, y'⟫ = 0 ∧ ⟪p, y'⟫ = 0 ∧
      y = y' + ⟪p, y⟫ • p ∧ V y' ∧ ⟪p, A (y' + (l * ⟪p, y⟫) • u)⟫ = 0 ∧
      A y + (l * ⟪p, y⟫) • A u = A (y' + (l * ⟪p, y⟫) • u) + ⟪p, y⟫ • p := by
  have hy' : V (y + (-⟪p, y⟫) • p) := h.add _ _ hy h.hp _
  have h1 : ⟪p, y + (-⟪p, y⟫) • p⟫ = 0 := by
    rw [inner_add_right, inner_smul_right, h.np]; ring
  refine ⟨y + (-⟪p, y⟫) • p, h.add _ _ hy' h.hu _, ?_, h1, ?_, hy', ?_, ?_⟩
  · rw [inner_add_right, inner_smul_right, h.up, huy]; ring
  · module
  · refine h.orth _ (h.add _ _ hy' h.hu _) ?_
    rw [inner_add_right, h1, inner_smul_right, real_inner_comm u p, h.up]; ring
  · simp only [map_add, map_smul, h.fix]; module

/-- Growth of the operator bound by one reply. -/
lemma Step.grow (h : Step A V u p) (hl : 1 ≤ l ^ 2) (hm : 0 ≤ m)
    (hA : ∀ y, V y → ‖A y‖ ^ 2 ≤ m * ‖y‖ ^ 2) {y : Vec d} (hy : V y) (huy : ⟪u, y⟫ = 0) :
    ‖A y + (l * ⟪p, y⟫) • A u‖ ^ 2 ≤ (l ^ 2 * m + 1) * ‖y‖ ^ 2 := by
  obtain ⟨y', hV, h1, h2, h3, h4, h5, h6⟩ := h.split (l := l) hy huy
  set s := ⟪p, y⟫
  have e1 : ‖A (y' + (l * s) • u) + s • p‖ ^ 2 = ‖A (y' + (l * s) • u)‖ ^ 2 + s ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_add_right, inner_smul_right, inner_smul_left, inner_smul_left,
      inner_smul_right, h.np, h5, real_inner_comm p, h5]
    simp only [conj_trivial]; ring
  have e2 : ‖y' + (l * s) • u‖ ^ 2 = ‖y'‖ ^ 2 + l ^ 2 * s ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_add_right, inner_smul_right, inner_smul_left, inner_smul_left,
      inner_smul_right, h.nu, h1, real_inner_comm u, h1]
    simp only [conj_trivial]; ring
  have e3 : ‖y‖ ^ 2 = ‖y'‖ ^ 2 + s ^ 2 := by
    rw [h3, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_add_right, inner_smul_right, inner_smul_left, inner_smul_left,
      inner_smul_right, h.np, h2, real_inner_comm p, h2]
    simp only [conj_trivial]; ring
  have h7 := hA _ hV
  rw [e2] at h7
  rw [h6, e1, e3]
  have h8 : m * ‖y'‖ ^ 2 ≤ l ^ 2 * m * ‖y'‖ ^ 2 := by
    have := mul_nonneg hm (sq_nonneg ‖y'‖)
    nlinarith
  nlinarith [sq_nonneg ‖y'‖]

/-- The squared area spanned by two vectors. -/
noncomputable def area (y z : Vec d) : ℝ := ⟪y, y⟫ * ⟪z, z⟫ - ⟪y, z⟫ ^ 2

lemma area_nonneg (y z : Vec d) : 0 ≤ area y z := by
  have := real_inner_mul_inner_self_le y z
  rw [area]; nlinarith

/-- Growth of areas by one reply. -/
lemma Step.grow_area {r : ℝ} (h : Step A V u p) (hl : 1 ≤ l ^ 2) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hA : ∀ y, V y → ‖A y‖ ^ 2 ≤ m * ‖y‖ ^ 2)
    (hR : ∀ y z, V y → V z → area (A y) (A z) ≤ r * area y z) {y z : Vec d} (hy : V y)
    (huy : ⟪u, y⟫ = 0) (hz : V z) (huz : ⟪u, z⟫ = 0) :
    area (A y + (l * ⟪p, y⟫) • A u) (A z + (l * ⟪p, z⟫) • A u)
      ≤ (l ^ 2 * r + m) * area y z := by
  obtain ⟨y', hVy, y1, y2, y3, y4, y5, y6⟩ := h.split (l := l) hy huy
  obtain ⟨z', hVz, z1, z2, z3, z4, z5, z6⟩ := h.split (l := l) hz huz
  set s := ⟪p, y⟫
  set t := ⟪p, z⟫
  have hV0 : V (t • y' + (-s) • z') := by
    have h0 : V 0 := by simpa using h.add _ _ y4 y4 (-1)
    have := h.add _ _ (h.add _ _ h0 y4 t) z4 (-s)
    simpa using this
  have e0 := hA _ hV0
  have e1 := hR _ _ hVy hVz
  have hcomm : A (t • y' + (-s) • z')
      = t • A (y' + (l * s) • u) + (-s) • A (z' + (l * t) • u) := by
    simp only [map_add, map_smul]; module
  rw [hcomm] at e0
  rw [y6, z6]
  have b0 := area_nonneg y' z'
  rw [y3, z3]
  have uy' : ⟪y', u⟫ = 0 := by rw [real_inner_comm, y1]
  have uz' : ⟪z', u⟫ = 0 := by rw [real_inner_comm, z1]
  have py' : ⟪y', p⟫ = 0 := by rw [real_inner_comm, y2]
  have pz' : ⟪z', p⟫ = 0 := by rw [real_inner_comm, z2]
  have Ay : ⟪A (y' + (l * s) • u), p⟫ = 0 := by rw [real_inner_comm, y5]
  have Az : ⟪A (z' + (l * t) • u), p⟫ = 0 := by rw [real_inner_comm, z5]
  have hzy : ⟪z', y'⟫ = ⟪y', z'⟫ := real_inner_comm _ _
  have hAzy : ⟪A (z' + (l * t) • u), A (y' + (l * s) • u)⟫
      = ⟪A (y' + (l * s) • u), A (z' + (l * t) • u)⟫ := real_inner_comm _ _
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at e0
  have hrm : r ≤ l ^ 2 * r + m := by nlinarith
  generalize A (y' + (l * s) • u) = P at *
  generalize A (z' + (l * t) • u) = Q at *
  simp only [area, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    h.nu, h.np, y1, y2, z1, z2, uy', uz', py', pz', y5, z5, Ay, Az, hzy, hAzy, mul_zero,
    add_zero, zero_add, mul_one] at e0 e1 b0 ⊢
  have b1 := mul_le_mul_of_nonneg_right hrm b0
  nlinarith

end Growth

end AdaptiveSpike
