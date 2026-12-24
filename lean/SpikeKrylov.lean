import SpikeUpper

/-! # The Lanczos directions and their fresh Gaussian columns -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The sequence that starts with `u` and continues with `n`. -/
def cons (u : Vec d) (n : ℕ → Vec d) : ℕ → Vec d
  | 0 => u
  | j + 1 => n j

/-- The orthonormalization of `u, n 0, n 1, …`. -/
noncomputable def kry (u : Vec d) (n : ℕ → Vec d) : ℕ → Vec d := gs (cons u n)

lemma pick_unit {f : ℕ → Vec d} {k : ℕ} {a : Vec d} (ha : ‖a‖ = 1) (h : ∀ i < k, ⟪f i, a⟫ = 0) :
    pick f k a = a := by
  have h0 : resid f k a = a := resid_of_orth h
  have h1 : a ≠ 0 := by rintro rfl; simp at ha
  simp [pick, firstNew, h0, h1, unitize_unit ha]

lemma kry_zero {u : Vec d} (hu : ‖u‖ = 1) (n : ℕ → Vec d) : kry u n 0 = u := by
  rw [kry, gs_eq]; exact pick_unit hu fun i hi => absurd hi (Nat.not_lt_zero i)

lemma kry_succ (u : Vec d) (n : ℕ → Vec d) (j : ℕ) :
    kry u n (j + 1) = pick (kry u n) (j + 1) (n j) := gs_eq _ _

lemma kry_ortho (u : Vec d) (n : ℕ → Vec d) : Ortho (kry u n) d := gs_ortho _

lemma kry_before (u : Vec d) (j : ℕ) : Before j fun n => kry u n j := fun n n' hn =>
  gs_congr fun i hi => by
    cases i with
    | zero => rfl
    | succ i => exact hn i (by omega)

lemma measurable_kry {α : Type*} [MeasurableSpace α] {u : α → Vec d} {n : α → ℕ → Vec d}
    (hu : Measurable u) (hn : ∀ i, Measurable fun a => n a i) (j : ℕ) :
    Measurable fun a => kry (u a) (n a) j :=
  measurable_gs (a := fun a => cons (u a) (n a)) (fun i => by
    cases i with
    | zero => exact hu
    | succ i => exact hn i) j

/-- The fresh column is a combination of the directions up to the next one. -/
lemma kry_col (u : Vec d) (n : ℕ → Vec d) {j : ℕ} (hj : j + 1 < d) :
    resid (kry u n) (j + 1) (n j) = ‖resid (kry u n) (j + 1) (n j)‖ • kry u n (j + 1) := by
  obtain ⟨h1, h2⟩ := pick_resid ((kry_ortho u n).mono hj.le) hj (n j)
  rw [← kry_succ] at h1 h2
  rw [h2] at h1; exact h1

lemma kry_len (u : Vec d) (n : ℕ → Vec d) {j : ℕ} (hj : j + 1 < d) :
    ⟪kry u n (j + 1), n j⟫ = ‖resid (kry u n) (j + 1) (n j)‖ := gs_last (cons u n) hj

/-- The list `x 0, …, x T`, continued by default directions. -/
noncomputable def filled (x : ℕ → Vec d) (T : ℕ) : ℕ → Vec d := gs fun i => if i ≤ T then x i else 0

lemma filled_eq {x : ℕ → Vec d} {T : ℕ} (hx : Ortho x (T + 1)) {i : ℕ} (hi : i ≤ T) :
    filled x T i = x i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [filled, gs_eq, if_pos hi]
    refine pick_unit (hx.norm (by omega)) fun m hm => ?_
    have := ih m hm (by omega)
    rw [filled] at this
    rw [this, hx.ne (by omega) (by omega) (by omega)]

/-- The position in `filled` of the entry `k` of the frame of the Lanczos directions. -/
def slot (T k : ℕ) : ℕ := if k = 0 then 0 else if k % 2 = 1 then k / 2 + 1 else T + k / 2

lemma slot_cases (T k : ℕ) : (k = 0 ∧ slot T k = 0) ∨ (k % 2 = 1 ∧ slot T k = k / 2 + 1) ∨
    (k ≠ 0 ∧ k % 2 = 0 ∧ slot T k = T + k / 2) := by
  unfold slot
  by_cases h : k = 0
  · exact Or.inl ⟨h, if_pos h⟩
  · by_cases h' : k % 2 = 1
    · exact Or.inr (Or.inl ⟨h', by rw [if_neg h, if_pos h']⟩)
    · exact Or.inr (Or.inr ⟨h, by omega, by rw [if_neg h, if_neg h']⟩)

lemma slot_inj {T i j : ℕ} (hi : i < 2 * T) (hj : j < 2 * T) : slot T i = slot T j ↔ i = j := by
  rcases slot_cases T i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ <;>
  rcases slot_cases T j with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h3', h4⟩ <;>
  rw [h2, h4] <;> omega

/-- The frame of the Lanczos directions: `x 0, x 1, *, x 2, *, x 3, …` with default directions at the
places `*`. -/
noncomputable def kframe (u : Vec d) (T : ℕ) (n : ℕ → Vec d) (k : ℕ) : Vec d :=
  if k % 2 = 1 then kry u n (k / 2 + 1) else filled (kry u n) T (slot T k)

section Frame

variable {u : Vec d} {T : ℕ} (hT : 2 * T ≤ d) (hT0 : 0 < T) (n : ℕ → Vec d)
include hT hT0

lemma kframe_slot {k : ℕ} (hk : k < 2 * T) :
    kframe u T n k = filled (kry u n) T (slot T k) := by
  rw [kframe]
  split_ifs with h
  · have hs : slot T k = k / 2 + 1 := by rw [slot, if_neg (by omega), if_pos h]
    rw [hs, filled_eq ((kry_ortho u n).mono (by omega)) (by omega)]
  · rfl

lemma kframe_ortho : Ortho (kframe u T n) (2 * T) := by
  intro i hi j hj
  rw [kframe_slot hT hT0 n hi, kframe_slot hT hT0 n hj]
  have h1 : ∀ k < 2 * T, slot T k < d := by
    intro k hk; unfold slot; split_ifs <;> omega
  have h2 : slot T i = slot T j ↔ i = j := slot_inj hi hj
  rw [filled, gs_ortho _ _ (h1 i hi) _ (h1 j hj)]
  simp only [h2]

omit hT hT0 in
lemma kframe_odd (j : ℕ) : kframe u T n (2 * j + 1) = kry u n (j + 1) := by
  rw [kframe, if_pos (by omega)]; congr 1; omega

lemma kframe_zero : kframe u T n 0 = kry u n 0 := by
  rw [kframe_slot hT hT0 n (by omega), slot, if_pos rfl,
    filled_eq ((kry_ortho u n).mono (by omega)) (by omega)]

/-- The directions up to date `i` lie in the frame. -/
lemma kframe_mem {i m : ℕ} (hi : 2 * i ≤ m) (hm : m ≤ 2 * T) (hm0 : 0 < m) :
    resid (kframe u T n) m (kry u n i) = 0 := by
  have ho := (kframe_ortho (u := u) hT hT0 n).mono hm
  cases i with
  | zero => rw [← kframe_zero hT hT0 n]; exact ho.resid_mem hm0
  | succ i => rw [← kframe_odd (T := T) n i]; exact ho.resid_mem (by omega)

lemma kframe_new {j : ℕ} (hj : j < T) :
    resid (kframe u T n) (2 * j + 1) (n j) = resid (kry u n) (j + 1) (n j) := by
  have h1 : resid (kframe u T n) (2 * j + 1) (n j)
      = resid (kframe u T n) (2 * j + 1) (resid (kry u n) (j + 1) (n j)) := by
    rw [resid_apply (kry u n), map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [map_smul, kframe_mem hT hT0 n (by omega) (by omega) (by omega), smul_zero]
  rw [h1]
  refine resid_of_orth fun i hi => ?_
  rw [kry_col u n (by omega : j + 1 < d), inner_smul_right, ← kframe_odd (T := T) n j,
    (kframe_ortho hT hT0 n).ne (by omega) (by omega) (by omega), mul_zero]

lemma kframe_track : Track T (kry u n) n (kframe u T n) where
  of := kframe_ortho hT hT0 n
  ox := (kry_ortho u n).mono (by omega)
  mx j hj := kframe_mem hT hT0 n (by omega) (by omega) (by omega)
  mn j hj := by
    have h1 := gs_mem (cons u n) (k := j + 1) (by omega)
    change resid (kry u n) (j + 1 + 1) (n j) = 0 at h1
    rw [resid_apply, sub_eq_zero] at h1
    rw [h1, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [map_smul, kframe_mem hT hT0 n (by omega) (by omega) (by omega), smul_zero]
  ln j hj := by
    rw [kframe_odd, kframe_new hT hT0 n hj, kry_len u n (by omega)]

end Frame

/-- The Lanczos directions cut off after date `j`. -/
noncomputable def cutKry (u : Vec d) (j : ℕ) (n : ℕ → Vec d) (i : ℕ) : Vec d :=
  if i ≤ j then kry u n i else 0

lemma cutKry_resid (u : Vec d) (j : ℕ) (n : ℕ → Vec d) :
    resid (cutKry u j n) (j + 1) = resid (kry u n) (j + 1) :=
  resid_congr fun i hi => if_pos (by omega)

/-- **The Lanczos directions form a flow.** -/
theorem flow_kry (u : Vec d) {T : ℕ} (hT : 2 * T ≤ d) (hT0 : 0 < T) :
    Flow T (fun j n => kry u n j) (fun j n => kframe u T n j) (cutKry u) (fun j => j + 1) where
  dT := hT
  track n := kframe_track hT hT0 n
  xm j := measurable_kry measurable_const (fun i => measurable_pi_apply i) j
  xb j _ := kry_before u j
  fm j := by
    simp only [kframe_odd]
    exact measurable_kry measurable_const (fun i => measurable_pi_apply i) (j + 1)
  fb j _ := by
    simp only [kframe_odd]
    exact kry_before u (j + 1)
  Pm j := by
    refine measurable_pi_iff.2 fun i => ?_
    unfold cutKry
    split_ifs
    · exact measurable_kry measurable_const (fun i => measurable_pi_apply i) i
    · exact measurable_const
  Pb j _ n n' hn := by
    funext i
    unfold cutKry
    split_ifs with h
    · exact kry_before u i n n' fun m hm => hn m (by omega)
    · rfl
  Po j hj n := ((kry_ortho u n).mono (show j + 1 ≤ d by omega)).congr fun i hi => if_pos (by omega)
  kl j _ := by omega
  new j hj n := by rw [cutKry_resid]; exact (kframe_new hT hT0 n hj).symm
  Px j hj n i hi := by
    rw [cutKry_resid]; exact ((kry_ortho u n).mono (by omega)).resid_mem (by omega)
  Pq j hj n i hi := by
    rw [cutKry_resid, kframe_odd]; exact ((kry_ortho u n).mono (by omega)).resid_mem (by omega)

section Lead

variable {x f : ℕ → Vec d} {l : ℝ} {T : ℕ} (hx : Ortho x (T + 1))
  (hf : ∀ j < T, f (2 * j + 1) = x (j + 1))
include hx hf

/-- The adjoint images of the Lanczos directions grow geometrically. -/
lemma adj_kry {j : ℕ} (hj : j ≤ T) :
    ‖adj x (fun j => f (2 * j + 1)) l j (x j)‖ ^ 2 = mseq (l ^ 2) j ∧
      resid x (j + 1) (adj x (fun j => f (2 * j + 1)) l j (x j)) = 0 := by
  induction j with
  | zero => exact ⟨by rw [adj_zero, hx.norm (by omega)]; simp [mseq],
      (hx.mono (by omega)).resid_mem (by omega)⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    set w := adj x (fun j => f (2 * j + 1)) l j (x j) with hw
    have h3 : adj x (fun j => f (2 * j + 1)) l (j + 1) (x (j + 1)) = x (j + 1) + l • w := by
      rw [adj_succ, ← hw, hf j (by omega), hx.self (by omega), mul_one, adj_of_orth]
      intro i hi
      rw [hf i (by omega), hx.ne (by omega) (by omega) (by omega)]
    have h4 : ⟪x (j + 1), w⟫ = 0 := hx.later h2 le_rfl (by omega)
    rw [h3]
    constructor
    · rw [norm_add_sq_real, inner_smul_right, h4, norm_smul, mul_pow, h1, hx.norm (by omega),
        Real.norm_eq_abs, sq_abs, mseq]; ring
    · rw [map_add, map_smul, (hx.mono (show j + 1 + 1 ≤ T + 1 by omega)).resid_mono h2 (by omega),
        (hx.mono (show j + 1 + 1 ≤ T + 1 by omega)).resid_mem (by omega)]
      simp

variable {K : ℕ} (hK : K < T)
include hK

/-- The leading direction of the Lanczos products. -/
noncomputable def kead (x f : ℕ → Vec d) (l : ℝ) (K : ℕ) : Vec d :=
  unitize (adj x (fun j => f (2 * j + 1)) l K (x K))

lemma kead_ne : adj x (fun j => f (2 * j + 1)) l K (x K) ≠ 0 := by
  intro h0
  have h1 := (adj_kry (l := l) hx hf hK.le).1
  rw [h0, norm_zero] at h1
  have := mseq_pos (sq_nonneg l) K
  norm_num at h1; linarith

lemma kead_norm : ‖kead x f l K‖ = 1 := norm_unitize (kead_ne hx hf hK)

lemma kead_mem : resid x (K + 1) (kead x f l K) = 0 := by
  rw [kead, unitize, map_smul, (adj_kry hx hf hK.le).2, smul_zero]

/-- The amplitudes of the Lanczos products are deterministic. -/
lemma coef_kry {j : ℕ} (hKj : K ≤ j) (hj : j < T) :
    coef x f l (kead x f l K) j ^ 2 = mseq (l ^ 2) K * (l ^ 2) ^ (j - K) ∧
      resid x (j + 1) (hid x (fun j => f (2 * j + 1)) l j (kead x f l K)) = 0 := by
  set e := kead x f l K with he
  have hmem : ∀ i ≤ T, resid x (i + 1) (hid x (fun j => f (2 * j + 1)) l i e) = 0 ∨ i < K := by
    intro i hi
    by_cases h : i < K
    · exact Or.inr h
    refine Or.inl ?_
    have ho := hx.mono (show i + 1 ≤ T + 1 by omega)
    have : ∀ m ≤ i, resid x (i + 1) (hid x (fun j => f (2 * j + 1)) l m e) = 0 := by
      intro m hm
      induction m with
      | zero => exact ho.resid_mono (kead_mem hx hf hK) (by omega)
      | succ m ih =>
        rw [hid_succ, map_add, map_smul, ih (by omega), hf m (by omega), ho.resid_mem (by omega)]
        simp
    exact this i le_rfl
  refine ⟨?_, (hmem j hj.le).resolve_right (by omega)⟩
  induction j, hKj using Nat.le_induction with
  | base =>
    have h1 := (adj_kry (l := l) hx hf hK.le).1
    set w := adj x (fun j => f (2 * j + 1)) l K (x K) with hw
    have h2 : coef x f l e K = ‖w‖ := by
      rw [coef, inner_hid, ← hw, he, kead, ← hw, unitize, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 (kead_ne hx hf hK)
      field_simp
    rw [h2, h1]; simp
  | succ j hKj ih =>
    have ih := ih (by omega)
    have h3 := (hmem j (by omega)).resolve_right (by omega)
    have h4 : coef x f l e (j + 1) = l * coef x f l e j := by
      rw [coef, hid_succ, inner_add_right, inner_smul_right, hf j (by omega), hx.self (by omega),
        hx.later h3 le_rfl (by omega), coef]
      ring
    rw [h4, mul_pow, ih, show j + 1 - K = j - K + 1 by omega, pow_succ]; ring

/-- The direction of the score is the current Lanczos direction. -/
lemma score_kry {j : ℕ} (hKj : K ≤ j) (hj : j < T) :
    scoreVecAt x f l (kead x f l K) j
      = (mseq (l ^ 2) K * (l ^ 2) ^ (j - K) / √2) • x j := by
  obtain ⟨h1, h2⟩ := coef_kry (l := l) hx hf hK hKj hj
  have h3 : active x f l (kead x f l K) j = coef x f l (kead x f l K) j • x j := by
    rw [resid_succ, sub_eq_zero] at h2
    exact h2
  rw [scoreVecAt, h3, sub_self, smul_zero, add_zero, h1]

/-- The remainder of the Lanczos products. -/
lemma rest_kry {y : Vec d} (hy : ∀ i < K, ⟪x i, y⟫ = 0) :
    ‖rest x f l (kead x f l K) K y‖ ^ 2 ≤ 1 * ‖y‖ ^ 2 := by
  set w := adj x (fun j => f (2 * j + 1)) l K (x K) with hw
  set e := kead x f l K with he
  have hen : ‖e‖ = 1 := kead_norm hx hf hK
  have hwe : w = ‖w‖ • e := by
    rw [he, kead, ← hw, unitize, smul_smul, mul_inv_cancel₀, one_smul]
    exact norm_ne_zero_iff.2 (kead_ne hx hf hK)
  set y' := y - ⟪x K, y⟫ • x K with hy'
  have h1 : ∀ i ≤ K, ⟪x i, y'⟫ = 0 := by
    intro i hi
    rcases hi.lt_or_eq with h | rfl
    · rw [hy', inner_sub_right, hy i h, inner_smul_right, hx.ne (by omega) (by omega) (by omega)]
      simp
    · rw [hy', inner_sub_right, inner_smul_right, hx.self (by omega)]; simp
  have h2 : adj x (fun j => f (2 * j + 1)) l K y' = y' := adj_of_orth fun i hi => by
    rw [hf i (by omega)]; exact h1 _ (by omega)
  have h3 : y = y' + ⟪x K, y⟫ • x K := by rw [hy']; abel
  have h4 : ⟪e, y'⟫ = 0 := by
    have h5 := kead_mem (l := l) hx hf hK
    rw [resid_apply, sub_eq_zero] at h5
    rw [he, h5, sum_inner]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [inner_smul_left, h1 i (by omega), mul_zero]
  have h6 : rest x f l e K y = y' := by
    rw [rest_apply]
    have h7 : adj x (fun j => f (2 * j + 1)) l K y = y' + (⟪x K, y⟫ * ‖w‖) • e := by
      conv_lhs => rw [h3]
      rw [map_add, map_smul, h2, ← hw, mul_smul, ← hwe]
    rw [h7, inner_add_right, inner_smul_right, h4, real_inner_self_eq_norm_sq, hen]
    simp
  rw [h6, one_mul]
  have h8 : ‖y‖ ^ 2 = ‖y'‖ ^ 2 + ⟪x K, y⟫ ^ 2 := by
    conv_lhs => rw [h3]
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm (x K) y', h1 K le_rfl, norm_smul, mul_pow,
      hx.norm (by omega), Real.norm_eq_abs, sq_abs]; ring
  nlinarith [sq_nonneg ⟪x K, y⟫]

end Lead

end AdaptiveSpike
