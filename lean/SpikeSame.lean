import SpikeTheoremTwo

/-! # The Lanczos products attain Theorem 2

The products of the Lanczos algorithm, which attain Theorem 1, also determine the estimate that attains
Theorem 2. -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The matrix with the given replies to the directions of the Lanczos algorithm, and zero on the
orthogonal complement of these directions. -/
noncomputable def recon (T : ℕ) (u : Vec d) (r : ℕ → Vec d) : Flat d :=
  ∑ j ∈ Finset.range T, tens (r j) (lan u j r)

lemma act_recon (T : ℕ) (u : Vec d) (r : ℕ → Vec d) (z : Vec d) :
    act (recon T u r) z = ∑ j ∈ Finset.range T, ⟪lan u j r, z⟫ • r j := by
  refine vec_ext fun y => ?_
  rw [inner_act, recon, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_tens, inner_smul_right, real_inner_comm z]; ring

lemma measurable_recon (T : ℕ) : Measurable fun p : Vec d × (ℕ → Vec d) => recon T p.1 p.2 := by
  unfold recon
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.tens' ((measurable_pi_apply j).comp measurable_snd) (measurable_lan j)

lemma unit_or_zero (a : Vec d) : ⟪unitize a, unitize a⟫ • unitize a = unitize a := by
  by_cases h : a = 0
  · simp [h, unitize]
  · rw [real_inner_self_eq_norm_sq, norm_unitize h]; simp

section Directions

variable {u : Vec d} (hu : ‖u‖ = 1) (r : ℕ → Vec d)
include hu

lemma lan_self (j : ℕ) : ⟪lan u j r, lan u j r⟫ • lan u j r = lan u j r := by
  cases j with
  | zero => rw [lan_zero, real_inner_self_eq_norm_sq, hu]; simp
  | succ j => rw [lan_succ]; exact unit_or_zero _

/-- The directions are orthogonal, also when some of them vanish. -/
lemma lan_orth (j : ℕ) : ∀ i < j, ⟪lan u i r, lan u j r⟫ = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [lan_succ, unitize, inner_smul_right, resid_apply, inner_sub_right, inner_sum,
      Finset.sum_eq_single (f := fun k => ⟪lan u i r, ⟪lan u k r, r j⟫ • lan u k r⟫) i]
    · have h1 : ⟪lan u i r, ⟪lan u i r, r j⟫ • lan u i r⟫ = ⟪⟪lan u i r, lan u i r⟫ • lan u i r, r j⟫ := by
        rw [inner_smul_right, inner_smul_left]; simp only [conj_trivial]; ring
      rw [h1, lan_self hu r i, sub_self, mul_zero]
    · intro k hk hki
      have hk := Finset.mem_range.1 hk
      rw [inner_smul_right]
      rcases Nat.lt_or_gt_of_ne hki with h | h
      · rw [real_inner_comm (lan u k r) (lan u i r), ih i hi k h, mul_zero]
      · rw [ih k (by omega) i h, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 hi) h

end Directions

/-- The span of the first directions. -/
noncomputable def lanSpan (u : Vec d) (r : ℕ → Vec d) (k : ℕ) : Submodule ℝ (Vec d) :=
  Submodule.span ℝ ((fun i => lan u i r) '' {i | i < k})

lemma mem_lanSpan (u : Vec d) (r : ℕ → Vec d) {i k : ℕ} (h : i < k) : lan u i r ∈ lanSpan u r k :=
  Submodule.subset_span ⟨i, h, rfl⟩

lemma lanSpan_mono (u : Vec d) (r : ℕ → Vec d) {j k : ℕ} (h : j ≤ k) : lanSpan u r j ≤ lanSpan u r k :=
  Submodule.span_mono (image_mono fun _ hi => lt_of_lt_of_le hi h)

lemma lan_reply (u : Vec d) (Y : Flat d) {T j : ℕ} (hj : j < T) :
    run (lan u) Y T j = act Y (lan u j (run (lan u) Y T)) := by
  rw [run_of_lt _ _ hj]
  congr 1
  exact lan_before u j _ _ fun i hi => run_agree _ _ hi (by omega)

/-- The matrix maps each span into the next one. -/
lemma lanSpan_act (u : Vec d) (Y : Flat d) {T k : ℕ} (hk : k ≤ T) {z : Vec d}
    (hz : z ∈ lanSpan u (run (lan u) Y T) k) : act Y z ∈ lanSpan u (run (lan u) Y T) (k + 1) := by
  set r := run (lan u) Y T with hr
  have h : lanSpan u r k ≤ (lanSpan u r (k + 1)).comap (actL Y) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have hi : i < k := hi
    change act Y (lan u i r) ∈ lanSpan u r (k + 1)
    rw [hr, ← lan_reply u Y (show i < T by omega), ← hr]
    have h1 : r i = resid (fun i => lan u i r) (i + 1) (r i)
        + ∑ m ∈ Finset.range (i + 1), ⟪lan u m r, r i⟫ • lan u m r := by rw [resid_apply]; abel
    have h2 : resid (fun i => lan u i r) (i + 1) (r i)
        = ‖resid (fun i => lan u i r) (i + 1) (r i)‖ • lan u (i + 1) r := by
      rw [lan_succ]
      by_cases h0 : resid (fun i => lan u i r) (i + 1) (r i) = 0
      · simp [h0]
      · rw [unitize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
    rw [h1, h2]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_lanSpan u r (by omega)))
      (Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (mem_lanSpan u r ?_))
    have := Finset.mem_range.1 hm; omega
  exact h hz

/-- On the span of the directions the reconstruction is exact. -/
lemma recon_exact {u : Vec d} (hu : ‖u‖ = 1) (Y : Flat d) (T : ℕ) {z : Vec d}
    (hz : z ∈ lanSpan u (run (lan u) Y T) T) : act (recon T u (run (lan u) Y T)) z = act Y z := by
  set r := run (lan u) Y T with hr
  have h : lanSpan u r T ≤ LinearMap.eqLocus (actL (recon T u r)) (actL Y) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have hi : i < T := hi
    change act (recon T u r) (lan u i r) = act Y (lan u i r)
    rw [act_recon, Finset.sum_eq_single i]
    · conv_rhs => rw [← lan_self hu r i, act_smul]
      rw [hr, ← lan_reply u Y hi]
    · intro j _ hji
      rcases Nat.lt_or_gt_of_ne hji with h | h
      · rw [lan_orth hu r i j h, zero_smul]
      · rw [real_inner_comm, lan_orth hu r j i h, zero_smul]
    · intro h; exact absurd (Finset.mem_range.2 hi) h
  exact h hz

lemma wave_mem {u : Vec d} (Y : Flat d) {T j : ℕ} (hj : j ≤ T) :
    wave (actL Y) j u ∈ lanSpan u (run (lan u) Y T) (j + 1) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h0 : u ∈ lanSpan u (run (lan u) Y T) 1 := by
      have := mem_lanSpan u (run (lan u) Y T) (show 0 < 1 by omega)
      rwa [lan_zero] at this
    match j with
    | 0 => exact h0
    | 1 => exact lanSpan_act u Y hj h0
    | k + 2 =>
      rw [wave_step]
      exact Submodule.sub_mem _ (lanSpan_act u Y hj (ih (k + 1) (by omega) (by omega)))
        (lanSpan_mono _ _ (by omega) (ih k (by omega) (by omega)))

/-- The Chebyshev iterates can be computed from the replies of the Lanczos algorithm. -/
lemma wave_recon {u : Vec d} (hu : ‖u‖ = 1) (Y : Flat d) {T j : ℕ} (hj : j ≤ T) :
    wave (actL (recon T u (run (lan u) Y T))) j u = wave (actL Y) j u := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => rfl
    | 1 => exact recon_exact hu Y T (lanSpan_mono _ _ hj (wave_mem (j := 0) Y (Nat.zero_le _)))
    | k + 2 =>
      rw [wave_step, wave_step, ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega)]
      congr 1
      exact recon_exact hu Y T (lanSpan_mono _ _ hj (wave_mem Y (by omega)))

lemma recon_agree (Y : Flat d) (u : Vec d) {T T' : ℕ} (hT : T ≤ T') :
    recon T u (run (lan u) Y T') = recon T u (run (lan u) Y T) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [run_agree _ _ (show j < T' by omega) hj,
    lan_before u j _ _ fun i hi => run_agree _ _ (show i < T' by omega) (show i < T by omega)]

/-- The estimate that attains Theorem 2, computed from the products of the Lanczos algorithm. -/
noncomputable def lanEst (hd : 0 < d) (l : ℝ) (T : ℕ) : Estimate (lanczos d) where
  out u r := pick (fun _ => 0) 0 (linear l (fun j => wave (actL (recon T u r)) j u) T)
  meas := by
    refine Measurable.pick' measurable_const ?_ 0
    unfold linear
    refine Finset.measurable_sum _ fun j _ => Measurable.const_smul ?_ (l ^ j)
    exact Measurable.comp (g := fun p : Vec d × Flat d => wave (actL p.2) j p.1)
      (f := fun p : Vec d × (ℕ → Vec d) => (p.1, recon T p.1 p.2)) (measurable_wave_pair j)
      (measurable_fst.prodMk (measurable_recon T))
  unit u r := (pick_spec (fun i hi => absurd hi (Nat.not_lt_zero i)) hd _).1

/-- Both estimates have the same value for the same start. -/
lemma lanEst_out (hd : 0 < d) (l : ℝ) {T T' : ℕ} (hT : T ≤ T') (Y : Flat d) {u : Vec d} (hu : ‖u‖ = 1) :
    (lanEst hd l T).out u ((lanczos d).replies T' Y u) = (chebEst hd l T).out u ((chebAlg d).replies T' Y u) := by
  change pick (fun _ => 0) 0 (linear l (fun j => wave (actL (recon T u (run (lan u) Y T'))) j u) T)
    = pick (fun _ => 0) 0 (linear l (fun j => chebQ u j (run (fun j => chebQ u j) Y T')) T)
  rw [recon_agree Y u hT]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  change l ^ j • wave (actL (recon T u (run (lan u) Y T))) j u = l ^ j • chebQ u j (run (fun j => chebQ u j) Y T')
  rw [wave_recon hu Y (by omega), chebQ_run u Y j T' (by omega)]

lemma lanEst_law (hd : 0 < d) (l : ℝ) {T T' : ℕ} (hT : T ≤ T') (v : Vec d) :
    (∀ η, (lanEst hd l T).exceed T' l v η = (chebEst hd l T).exceed T' l v η) ∧
      (lanEst hd l T).overlap T' l v = (chebEst hd l T).overlap T' l v ∧
      (∀ η, (lanEst hd l T).leadExceed T' l v η = (chebEst hd l T).leadExceed T' l v η) ∧
      (lanEst hd l T).leadOverlap T' l v = (chebEst hd l T).leadOverlap T' l v := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  have key : ∀ F : Flat d → Vec d → ℝ≥0∞,
      ∫⁻ u, ∫⁻ W, F W ((lanEst hd l T).out u ((lanczos d).replies T' (W + l • tens v v) u)) ∂(goeFlat d) ∂(sphereLaw (Vec d))
        = ∫⁻ u, ∫⁻ W, F W ((chebEst hd l T).out u ((chebAlg d).replies T' (W + l • tens v v) u)) ∂(goeFlat d)
          ∂(sphereLaw (Vec d)) := fun F => by
    refine lintegral_congr_ae ?_
    filter_upwards [sphereLaw_norm (E := Vec d)] with u hu
    exact lintegral_congr fun W => by rw [lanEst_out hd l hT _ hu]
  have key' : ∀ S : Flat d → Vec d → Prop,
      ∫⁻ u, goeFlat d {W | S W ((lanEst hd l T).out u ((lanczos d).replies T' (W + l • tens v v) u))} ∂(sphereLaw (Vec d))
        = ∫⁻ u, goeFlat d {W | S W ((chebEst hd l T).out u ((chebAlg d).replies T' (W + l • tens v v) u))}
          ∂(sphereLaw (Vec d)) := fun S => by
    refine lintegral_congr_ae ?_
    filter_upwards [sphereLaw_norm (E := Vec d)] with u hu
    simp only [lanEst_out hd l hT _ hu]
  exact ⟨fun η => key' fun _ q => η < ⟪q, v⟫ ^ 2, key fun _ q => ENNReal.ofReal (⟪q, v⟫ ^ 2),
    fun η => key' fun W q => η < leadOv (W + l • tens v v) q, key fun W q => ENNReal.ofReal (leadOv (W + l • tens v v) q)⟩

/-- **The Lanczos products attain Theorem 2 as well.** For every horizon `T`, one estimate computed from
the products of the Lanczos algorithm attains the four limits of Theorem 2 for every fixed spike, up to
`ε`. The same products attain Theorem 1 by `testing_attained`. -/
theorem lanczos_estimation {l η θ ε : ℝ} (hl : 1 < l) (hη : 0 < η) (hηR : η < top l) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ T, ∃ q : Estimate (lanczos d), ∀ v : Vec d, ‖v‖ = 1 →
      capProb (top l) ((l ^ 2) ^ T / d) η ≤ q.exceed T l v η + ENNReal.ofReal ε ∧
      meanVal (top l) ((l ^ 2) ^ T / d) ≤ q.overlap T l v + ENNReal.ofReal ε ∧
      eigProb (top l) ((l ^ 2) ^ T / d) θ ≤ q.leadExceed T l v θ + ENNReal.ofReal ε ∧
      eigMean (top l) ((l ^ 2) ^ T / d) ≤ q.leadOverlap T l v + ENNReal.ofReal ε := by
  obtain ⟨D₁, h1⟩ := exceed_lower hl hη hηR hε
  obtain ⟨D₂, h2⟩ := mean_lower hl hε
  obtain ⟨D₃, h3⟩ := eigen_lower hl hθ hθ1 hε
  obtain ⟨D₄, h4⟩ := eigen_mean_lower hl hε
  refine ⟨max (max (max D₁ D₂) (max D₃ D₄)) 1, fun d hd T => ?_⟩
  have hd0 : 0 < d := by omega
  refine ⟨lanEst hd0 l (min T (cut l d)), fun v hv => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := lanEst_law hd0 l (min_le_left T (cut l d)) v
  rw [e1, e2, e3, e4]
  exact ⟨h1 d (by omega) hd0 T v hv, h2 d (by omega) hd0 T v hv, h3 d (by omega) hd0 T v hv,
    h4 d (by omega) hd0 T v hv⟩

end AdaptiveSpike
