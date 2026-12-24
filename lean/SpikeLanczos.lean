import SpikeKscore

/-! # The Lanczos algorithm -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The list of the first directions of the Lanczos algorithm started at `u`, from the replies `r`. -/
noncomputable def lanList (u : Vec d) (r : ℕ → Vec d) : ℕ → ℕ → Vec d
  | 0 => Function.update (fun _ => 0) 0 u
  | j + 1 => Function.update (lanList u r j) (j + 1) (unitize (resid (lanList u r j) (j + 1) (r j)))

/-- **The Lanczos algorithm**: the first query is `u`, and each later query is the last reply with its
projections on the earlier queries removed, normalized to length one. -/
noncomputable def lan (u : Vec d) (j : ℕ) (r : ℕ → Vec d) : Vec d := lanList u r j j

lemma lanList_eq (u : Vec d) (r : ℕ → Vec d) {i j : ℕ} (h : i ≤ j) : lanList u r j i = lan u i r := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [lanList, Function.update_of_ne h.ne, ih (by omega)]
    · rfl

lemma lan_zero (u : Vec d) (r : ℕ → Vec d) : lan u 0 r = u := by simp [lan, lanList]

lemma lan_succ (u : Vec d) (r : ℕ → Vec d) (j : ℕ) :
    lan u (j + 1) r = unitize (resid (fun i => lan u i r) (j + 1) (r j)) := by
  have h : lan u (j + 1) r = unitize (resid (lanList u r j) (j + 1) (r j)) := by simp [lan, lanList]
  rw [h, resid_congr fun i hi => lanList_eq u r (by omega : i ≤ j)]

lemma lan_before (u : Vec d) (j : ℕ) : Before j (lan u j) := by
  intro r r' h
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [lan_zero, lan_zero]
    | succ j =>
      rw [lan_succ, lan_succ, h j (by omega), resid_congr fun i hi => ih i hi fun m hm => h m (by omega)]

lemma measurable_lan (j : ℕ) : Measurable fun p : Vec d × (ℕ → Vec d) => lan p.1 j p.2 := by
  have h : ∀ j, Measurable fun p : Vec d × (ℕ → Vec d) => lanList p.1 p.2 j := by
    intro j
    induction j with
    | zero => exact Measurable.update' measurable_const measurable_fst 0
    | succ j ih =>
      exact Measurable.update' ih (measurable_unitize.comp (Measurable.resid' ih
        ((measurable_pi_apply j).comp measurable_snd) (j + 1))) (j + 1)
  exact (measurable_pi_iff.1 (h j)) j

/-- The parts of a reply along the current direction and orthogonal to the explored directions. -/
lemma column_parts {x : ℕ → Vec d} {j : ℕ} (hx : Ortho x (j + 1)) (c : ℕ → ℝ) (z : Vec d) :
    ⟪x j, ∑ i ∈ Finset.range j, c i • x i + column (resid x j) (x j) z⟫ = (√d)⁻¹ * (√2 * ⟪z, x j⟫) ∧
      resid x (j + 1) (∑ i ∈ Finset.range j, c i • x i + column (resid x j) (x j) z)
        = (√d)⁻¹ • resid x (j + 1) z := by
  have h1 : resid x j (x j) = x j := resid_of_orth fun i hi => hx.ne (by omega) (by omega) (by omega)
  have h2 : ⟪x j, x j⟫ = 1 := hx.self (by omega)
  have h3 : ⟪x j, resid x j z⟫ = ⟪z, x j⟫ := by rw [real_inner_comm, resid_symm, h1]
  constructor
  · rw [inner_add_right, inner_sum, Finset.sum_eq_zero, zero_add, column, inner_smul_right,
      inner_add_right, inner_smul_right, h2, h3]
    · ring
    · intro i hi
      have hi := Finset.mem_range.1 hi
      rw [inner_smul_right, hx.ne (by omega) (by omega) (by omega), mul_zero]
  · have h4 : resid x (j + 1) (x j) = 0 := hx.resid_mem (by omega)
    have h5 : resid x (j + 1) (resid x j z) = resid x (j + 1) z := by
      rw [resid_apply x j, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
      intro i hi
      have hi := Finset.mem_range.1 hi
      rw [map_smul, hx.resid_mem (by omega), smul_zero]
    rw [map_add, map_sum, Finset.sum_eq_zero, zero_add, column, map_smul, map_add, map_smul, h4, h5,
      smul_zero, add_zero]
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [map_smul, hx.resid_mem (by omega), smul_zero]

/-- On fresh columns that are not degenerate, the Lanczos algorithm explores the orthonormalization of
its start and the columns, and its replies are those of an orthonormal exploration. -/
theorem lan_fresh {u : Vec d} (hu : ‖u‖ = 1) (n : ℕ → Vec d) {T : ℕ} (hT : T < d)
    (hn : ∀ j < T, resid (kry u n) (j + 1) (n j) ≠ 0) {j : ℕ} (hj : j ≤ T) :
    (∀ i < j, (build (lan u) (simR (dir (lan u)) n T) j).2 i = simR (dir (lan u)) n T i) ∧
    (∀ i ≤ j, lan u i (build (lan u) (simR (dir (lan u)) n T) j).2 = kry u n i) ∧
    (∀ i ≤ j, dir (lan u) i (simR (dir (lan u)) n T) = kry u n i) := by
  set R := simR (dir (lan u)) n T with hR
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ho := kry_ortho u n
  have hdir : ∀ j < d, (∀ i < j, dir (lan u) i R = kry u n i) →
      lan u j (build (lan u) R j).2 = kry u n j → dir (lan u) j R = kry u n j := by
    intro j hj h1 h2
    rw [dir_eq, h2, pick_congr h1]
    exact pick_unit (ho.norm hj) fun i hi => ho.ne (by omega) hj (by omega)
  induction j with
  | zero =>
    have h0 : lan u 0 (build (lan u) R 0).2 = kry u n 0 := by rw [lan_zero, kry_zero hu]
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => ?_, fun i hi => ?_⟩
    · obtain rfl : i = 0 := by omega
      exact h0
    · obtain rfl : i = 0 := by omega
      exact hdir 0 (by omega) (fun i hi => absurd hi (Nat.not_lt_zero i)) h0
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have h4 : ∀ i < j + 1, (build (lan u) R (j + 1)).2 i = R i := by
      intro i hi
      rw [build_snd_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne hi.ne, h1 i hi]
      · rw [Function.update_self, Finset.sum_range_succ, h2 i le_rfl, h3 i le_rfl,
          ho.self (by omega), one_smul, Finset.sum_eq_zero, zero_add]
        intro m hm
        have hm := Finset.mem_range.1 hm
        rw [h3 m hm.le, ho.ne (by omega) (by omega) (by omega), zero_smul]
    have h5 : ∀ i ≤ j, lan u i (build (lan u) R (j + 1)).2 = kry u n i := by
      intro i hi
      rw [← h2 i hi]
      exact lan_before u i _ _ fun m hm => by rw [h4 m (by omega), h1 m (by omega)]
    have h6 : lan u (j + 1) (build (lan u) R (j + 1)).2 = kry u n (j + 1) := by
      rw [lan_succ, h4 j (by omega), resid_congr fun i hi => h5 i (by omega)]
      have h7 : R j = ∑ i ∈ Finset.range j, ⟪R i, kry u n j⟫ • kry u n i
          + column (resid (kry u n) j) (kry u n j) (n j) := by
        have h8 : ∀ i ≤ j, dir (lan u) i (simR (dir (lan u)) n j) = kry u n i := fun i hi => by
          rw [dir_simR _ n hi, ← dir_simR _ n (by omega : i ≤ T)]; exact h3 i hi
        rw [hR, simR_last _ _ (by omega : j < T), reply, h8 j le_rfl,
          resid_congr fun i hi => h8 i (le_of_lt hi)]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi := Finset.mem_range.1 hi
        rw [h8 i hi.le, simR_agree _ n hi (by omega : i < T)]
      rw [h7, (column_parts (ho.mono (by omega)) _ (n j)).2, unitize_smul (by positivity)]
      have h9 := kry_col u n (by omega : j + 1 < d)
      have h10 : 0 < ‖resid (kry u n) (j + 1) (n j)‖ := norm_pos_iff.2 (hn j (by omega))
      rw [h9, unitize_smul h10, unitize_unit (ho.norm (by omega))]
    have h7 : ∀ i ≤ j + 1, lan u i (build (lan u) R (j + 1)).2 = kry u n i := by
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with h | rfl
      · exact h5 i (by omega)
      · exact h6
    refine ⟨h4, h7, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact h3 i (by omega)
    · exact hdir (j + 1) (by omega) (fun i hi => h3 i (by omega)) h6

/-- The columns are almost surely not degenerate. -/
theorem kry_generic (u : Vec d) {T : ℕ} (hT : T < d) :
    ∀ᵐ n ∂(draws (stdGaussian (Vec d))), ∀ j < T, resid (kry u n) (j + 1) (n j) ≠ 0 := by
  rw [ae_all_iff]
  intro j
  by_cases hj : j < T
  swap
  · exact ae_of_all _ fun n h => absurd h hj
  have hS : MeasurableSet {p : (ℕ → Vec d) × Vec d | resid p.1 (j + 1) p.2 = 0} :=
    (measurable_resid (j + 1)) (measurableSet_singleton 0)
  have mc : Measurable (cutKry u j) := by
    refine measurable_pi_iff.2 fun i => ?_
    unfold cutKry
    split_ifs
    · exact measurable_kry measurable_const (fun i => measurable_pi_apply i) i
    · exact measurable_const
  have bc : Before j (cutKry u j) := fun n n' hn => by
    funext i
    unfold cutKry
    split_ifs with h
    · exact kry_before u i n n' fun m hm => hn m (by omega)
    · rfl
  have mS : Measurable ({p : (ℕ → Vec d) × Vec d | resid p.1 (j + 1) p.2 = 0}.indicator
      (1 : (ℕ → Vec d) × Vec d → ℝ≥0∞)) := measurable_one.indicator hS
  have h1 := lintegral_draws_fresh (stdGaussian (Vec d)) j (cutKry u j) bc mc _ mS
  have h2 : ∀ n, ∫⁻ z, {p : (ℕ → Vec d) × Vec d | resid p.1 (j + 1) p.2 = 0}.indicator 1
      (cutKry u j n, z) ∂(stdGaussian (Vec d)) = 0 := by
    intro n
    have ho : Ortho (cutKry u j n) (j + 1) :=
      ((kry_ortho u n).mono (by omega)).congr fun i hi => if_pos (by omega)
    have h3 := resid_length_law (h := d - (j + 1)) ho (by omega)
    have h4 := norm_no_atom (h := d - (j + 1)) (by omega) 0
    rw [← h3, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at h4
    have h5 : ∀ z, {p : (ℕ → Vec d) × Vec d | resid p.1 (j + 1) p.2 = 0}.indicator
        (1 : (ℕ → Vec d) × Vec d → ℝ≥0∞) (cutKry u j n, z)
        = ((fun z => ‖resid (cutKry u j n) (j + 1) z‖) ⁻¹' {0}).indicator 1 z := by
      intro z
      simp [Set.indicator]
    simp_rw [h5]
    rw [lintegral_indicator_one ((by fun_prop : Measurable fun z =>
      ‖resid (cutKry u j n) (j + 1) z‖) (measurableSet_singleton 0)), h4]
  simp_rw [h2] at h1
  rw [lintegral_zero] at h1
  have h6 := (lintegral_eq_zero_iff (mS.comp (mc.prodMk (measurable_pi_apply j)))).1 h1
  filter_upwards [h6] with n h7 _ h8
  have h9 : resid (cutKry u j n) (j + 1) (n j) = 0 := by rw [cutKry_resid]; exact h8
  simp [Set.indicator, h9] at h7

/-- The diagonal terms and the residual lengths, from the replies of the Lanczos algorithm. -/
noncomputable def lanA (u : Vec d) (r : ℕ → Vec d) (j : ℕ) : ℝ := √d / √2 * ⟪lan u j r, r j⟫

/-- The normalized residual lengths, from the replies of the Lanczos algorithm. -/
noncomputable def lanY (u : Vec d) (r : ℕ → Vec d) (j : ℕ) : ℝ :=
  tau (d - (j + 1)) (√d * ‖resid (fun i => lan u i r) (j + 1) (r j)‖)

/-- **The test statistic**: a fixed weighted sum of the diagonal terms and the normalized residual
lengths of the Lanczos algorithm. -/
noncomputable def lanStat (l : ℝ) (K T : ℕ) (u : Vec d) (r : ℕ → Vec d) : ℝ :=
  kscore d l K T (lanA u r) (lanY u r)

/-- The statistic on fresh columns. -/
theorem lanStat_fresh {u : Vec d} (hu : ‖u‖ = 1) (n : ℕ → Vec d) {K T : ℕ} (hT : T < d) (l : ℝ)
    (hn : ∀ j < T, resid (kry u n) (j + 1) (n j) ≠ 0) :
    lanStat l K T u (fresh (lan u) T n)
      = kscore d l K T (fun j => ⟪n j, kry u n j⟫) (newY (cutKry u) (fun j => j + 1) n) := by
  obtain ⟨h1, h2, h3⟩ := lan_fresh hu n hT hn le_rfl
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsd : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hd0).ne'
  have hs2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have ho := kry_ortho u n
  rw [lanStat, kscore, kscore]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := (Finset.mem_Ico.1 hj).2
  set R := simR (dir (lan u)) n T with hR
  have h7 : R j = ∑ i ∈ Finset.range j, ⟪R i, kry u n j⟫ • kry u n i
      + column (resid (kry u n) j) (kry u n j) (n j) := by
    have h8 : ∀ i ≤ j, dir (lan u) i (simR (dir (lan u)) n j) = kry u n i := fun i hi => by
      rw [dir_simR _ n hi, ← dir_simR _ n (by omega : i ≤ T)]; exact h3 i (by omega)
    rw [hR, simR_last _ _ (by omega : j < T), reply, h8 j le_rfl,
      resid_congr fun i hi => h8 i (le_of_lt hi)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [h8 i hi.le, simR_agree _ n hi (by omega : i < T)]
  have h8 : fresh (lan u) T n j = R j := h1 j hj
  have h9 : ∀ i ≤ T, lan u i (fresh (lan u) T n) = kry u n i := h2
  obtain ⟨p1, p2⟩ := column_parts (ho.mono (show j + 1 ≤ d by omega)) (fun i => ⟪R i, kry u n j⟫) (n j)
  have h10 : lanA u (fresh (lan u) T n) j = ⟪n j, kry u n j⟫ := by
    rw [lanA, h9 j hj.le, h8, h7, p1]; field_simp
  have h11 : lanY u (fresh (lan u) T n) j = newY (cutKry u) (fun j => j + 1) n j := by
    rw [lanY, newY, cutKry_resid, h8, resid_congr fun i hi => h9 i (by omega), h7, p2, norm_smul,
      norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_inv_cancel_left₀ hsd]
  rw [h10, h11]

end AdaptiveSpike
