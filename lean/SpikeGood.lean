import SpikeSpread

/-! # The Chebyshev algorithm and its good event -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The queries of the Chebyshev algorithm: `u`, then each reply minus the query before. -/
noncomputable def chebQ (u : Vec d) : ℕ → (ℕ → Vec d) → Vec d
  | 0 => fun _ => u
  | 1 => fun r => r 0
  | k + 2 => fun r => r (k + 1) - chebQ u k r

lemma measurable_chebQ (j : ℕ) : Measurable fun p : Vec d × (ℕ → Vec d) => chebQ p.1 j p.2 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => exact measurable_fst
    | 1 => exact (measurable_pi_apply 0).comp measurable_snd
    | k + 2 => exact ((measurable_pi_apply (k + 1)).comp measurable_snd).sub (ih k (by omega))

/-- The Chebyshev algorithm with a uniform start. -/
noncomputable def chebAlg (d : ℕ) : Algorithm d where
  Ω := Vec d
  ρ := sphereLaw (Vec d)
  query j u r := chebQ u j r
  meas j := measurable_chebQ j

/-- The linear estimate: the normalized sum of `l ^ j` times the query `j`, over the dates `j ≤ T`. -/
noncomputable def chebEst (hd : 0 < d) (l : ℝ) (T : ℕ) : Estimate (chebAlg d) where
  out u r := pick (fun _ => 0) 0 (linear l (fun j => chebQ u j r) T)
  meas := by
    refine Measurable.pick' measurable_const ?_ 0
    unfold linear
    exact Finset.measurable_sum _ fun j _ => (measurable_chebQ j).const_smul (l ^ j)
  unit u r := (pick_spec (fun i hi => absurd hi (Nat.not_lt_zero i)) hd _).1

lemma chebQ_run (u : Vec d) (M : Flat d) (j : ℕ) : ∀ T, j ≤ T →
    chebQ u j (run (fun j => chebQ u j) M T) = wave (actL M) j u := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro T hT
    match j with
    | 0 => rfl
    | 1 =>
      change run (fun j => chebQ u j) M T 0 = act M u
      rw [run_of_lt _ _ (by omega)]; rfl
    | k + 2 =>
      change run (fun j => chebQ u j) M T (k + 1) - chebQ u k (run (fun j => chebQ u j) M T) = _
      rw [run_of_lt _ _ (by omega), ih (k + 1) (by omega) (k + 1) le_rfl, ih k (by omega) T (by omega)]
      rfl

lemma act_spiked (W : Flat d) (l : ℝ) (v y : Vec d) :
    act (W + l • tens v v) y = act W y + (l * ⟪v, y⟫) • v := by
  refine vec_ext fun z => ?_
  rw [inner_act, inner_add_right, inner_smul_right, inner_tens, inner_add_right, inner_act, inner_smul_right,
    real_inner_comm y v]
  ring

lemma chebEst_out (hd : 0 < d) (l : ℝ) {T T' : ℕ} (hT : T ≤ T') (M : Flat d) (u : Vec d)
    (h0 : linear l (fun j => wave (actL M) j u) T ≠ 0) :
    (chebEst hd l T).out u ((chebAlg d).replies T' M u) = unitize (linear l (fun j => wave (actL M) j u) T) := by
  have e : linear l (fun j => chebQ u j ((chebAlg d).replies T' M u)) T
      = linear l (fun j => wave (actL M) j u) T :=
    Finset.sum_congr rfl fun j hj => by
      have hj := Finset.mem_range.1 hj
      exact congrArg _ (chebQ_run u M j T' (by omega))
  change pick (fun _ => 0) 0 (linear l (fun j => chebQ u j ((chebAlg d).replies T' M u)) T) = _
  rw [e]
  simp [pick, firstNew, resid_zero, h0]

/-- The numbers of the good event. -/
structure FWin (l ρ y : ℝ) (d T : ℕ) : Prop where
  yd : y = scale d
  l1 : 1 < l
  ly : l ≤ y
  gap : 1 / (l - 1) ≤ y
  y10 : 10 ≤ y
  Ty : (T : ℝ) + 1 ≤ y
  up : (l ^ 2) ^ T ≤ y * d
  low : (d : ℝ) ≤ y * (l ^ 2) ^ T
  ρ1 : 1 ≤ ρ
  ρT : ρ ^ (2 * T) ≤ y

/-- The entries of the tridiagonal form that starts at `u` are good for the first `T` dates. -/
def Entries (T : ℕ) (τ : ℝ) (u : Vec d) (W : Flat d) : Prop :=
  ∀ i < T, |diagT (actL W) (krylov u W) i| ≤ τ ∧ |offT (actL W) (krylov u W) i - 1| ≤ τ

namespace FWin

variable {l ρ y : ℝ} {T : ℕ} (h : FWin l ρ y d T)
include h

lemma sizes : 0 < y ∧ 1 ≤ y ∧ (d : ℝ) = y ^ 400 ∧ √(d : ℝ) = y ^ 200 ∧ 0 < d ∧ T + 1 < d := by
  have h1 := h.y10
  have hd : (d : ℝ) = y ^ 400 := by rw [h.yd]; exact (scale_pow d).symm
  have hy1 : 1 ≤ y := by linarith
  have hdr : (0 : ℝ) < d := by rw [hd]; positivity
  refine ⟨by linarith, hy1, hd, by rw [h.yd]; exact sqrt_scale d, by exact_mod_cast hdr, ?_⟩
  have h2 : ((T + 1 : ℕ) : ℝ) < d := by
    push_cast
    refine lt_of_le_of_lt h.Ty ?_
    rw [hd]
    calc y < y ^ 2 := by nlinarith
      _ ≤ y ^ 400 := pow_le_pow_right₀ hy1 (by norm_num)
  exact_mod_cast h2

lemma basis_close {u : Vec d} (hu : ‖u‖ = 1) {W : Flat d} (hb : Bounded ρ W)
    (he : Entries T (2 * y ^ 2 / √d) u W) {k : ℕ} (hk : k ≤ T) :
    ‖wave (actL W) k u - krylov u W k‖ ≤ y ^ 6 / √d := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  have hsd : 0 < √(d : ℝ) := by rw [b4]; positivity
  have h1 := wave_error hb.1 h.ρ1 hb.2 (x := krylov u W) (k := k) (ε := 3 * (2 * y ^ 2 / √d)) fun i hi =>
    (krylov_tri u hb.1).defect_le (by omega) (fun m hm => (he m (by omega)).1) fun m hm => (he m (by omega)).2
  rw [krylov_zero hu] at h1
  have h2 : (k : ℝ) ≤ y := by
    have : (k : ℝ) ≤ T := by exact_mod_cast hk
    linarith [h.Ty]
  have h3 : ρ ^ k ≤ y := (pow_le_pow_right₀ h.ρ1 (by omega)).trans h.ρT
  have h0 : 0 ≤ ρ := by linarith [h.ρ1]
  calc _ ≤ _ := h1
    _ ≤ y * (y * y * (3 * (2 * y ^ 2 / √d))) := by gcongr
    _ = 6 * (y ^ 5 / √d) := by ring
    _ ≤ y * (y ^ 5 / √d) := by gcongr; linarith [h.y10]
    _ = _ := by ring

/-- **The good event gives the data of the linear estimate.** -/
lemma filt {v u : Vec d} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) {W : Flat d} (hb : Bounded ρ W)
    (h1 : Entries T (2 * y ^ 2 / √d) v W) (h2 : Entries T (2 * y ^ 2 / √d) u W)
    (h3 : ∀ j ≤ T, ∀ k ≤ T, |⟪u, wave (actL W) j (wave (actL W) k v)⟫| ≤ y ^ 6 / √d) :
    Filt l y (√d) T (actL W) v u (krylov v W) (krylov u W) fun j => wave (actL (W + l • tens v v)) j u := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.sizes
  exact
  { l1 := h.l1, ly := h.ly, gap := h.gap, y10 := h.y10
    yD := by rw [b4]; exact pow_le_pow_right₀ b2 (by norm_num)
    Ty := h.Ty
    lT := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), ← pow_mul, mul_comm T 2, pow_mul]
      refine h.up.trans ?_
      gcongr
      exact le_self_pow₀ b2 (by norm_num)
    sym := hb.1, nv := hv
    ov := (krylov_ortho v W).mono (by omega)
    ou := (krylov_ortho u W).mono (by omega)
    x0 := krylov_zero hv W
    hz := fun k hk => h.basis_close hv hb h1 hk
    hw := fun k hk => h.basis_close hu hb h2 hk
    hc := fun j hj k hk => by rw [wave_symm hb.1]; exact h3 j hj k hk
    f0 := rfl
    f1 := act_spiked W l v u
    f2 := fun k => by
      change act (W + l • tens v v) _ - _ = _
      rw [act_spiked]; rfl }

end FWin

end AdaptiveSpike
