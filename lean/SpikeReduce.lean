import SpikeExpose

/-! # Every adaptive algorithm sees fresh Gaussian columns, up to an explicit likelihood ratio -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The replies to the queries `q`, computed from fresh Gaussian columns. -/
noncomputable def fresh (q : ℕ → (ℕ → Vec d) → Vec d) (T : ℕ) (n : ℕ → Vec d) : ℕ → Vec d :=
  (build q (simR (dir q) n T) T).2

/-- The direction explored at date `j`, as a function of the fresh Gaussian columns. -/
noncomputable def axis (q : ℕ → (ℕ → Vec d) → Vec d) (j : ℕ) (n : ℕ → Vec d) : Vec d :=
  dir q j (simR (dir q) n j)

/-- The logarithm of the likelihood ratio of the spiked model with spike `lam • v vᵀ`, for orthonormal
directions `x` and Gaussian columns `n`. -/
noncomputable def logLR (x n : ℕ → Vec d) (lam : ℝ) (v : Vec d) (T : ℕ) : ℝ :=
  √d * lam * ∑ j ∈ Finset.range T,
      (⟪x j, v⟫ ^ 2 * ⟪n j, x j⟫ / √2 + ⟪x j, v⟫ * ⟪resid x (j + 1) (n j), v⟫)
    - d * lam ^ 2 / 2 * ∑ j ∈ Finset.range T, ⟪x j, v⟫ ^ 2
    + d * lam ^ 2 / 4 * (∑ j ∈ Finset.range T, ⟪x j, v⟫ ^ 2) ^ 2

lemma simR_agree (X : ℕ → (ℕ → Vec d) → Vec d) (n : ℕ → Vec d) {i j k : ℕ} (h : i < j)
    (hk : i < k) : simR X n j i = simR X n k i := by
  have h' : ∀ j, i < j → simR X n j i = reply X i (simR X n i) (n i) := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [simR, Function.update_of_ne hj.ne, ih hj]
      · rw [simR, Function.update_self]
  rw [h' j h, h' k hk]

lemma simR_last (X : ℕ → (ℕ → Vec d) → Vec d) (n : ℕ → Vec d) {i j : ℕ} (h : i < j) :
    simR X n j i = reply X i (simR X n i) (n i) := by
  rw [simR_agree X n h (Nat.lt_succ_self i), simR, Function.update_self]

lemma dir_simR (q : ℕ → (ℕ → Vec d) → Vec d) (n : ℕ → Vec d) {i T : ℕ} (h : i ≤ T) :
    dir q i (simR (dir q) n T) = axis q i n :=
  dir_before q i _ _ fun k hk => simR_agree _ n (by omega) hk

lemma axis_ortho (q : ℕ → (ℕ → Vec d) → Vec d) (n : ℕ → Vec d) : Ortho (fun j => axis q j n) d := by
  refine (dir_ortho q (simR (dir q) n d)).congr fun i hi => ?_
  rw [dir_simR q n hi.le]

lemma axis_before (q : ℕ → (ℕ → Vec d) → Vec d) (j : ℕ) : Before j (axis q j) :=
  fun n n' hn => congrArg (dir q j) (simR_before (dir q) j n n' hn)

/-- The matrix part of the log-likelihood that is known after `T` replies. -/
lemma known_quadratic (q : ℕ → (ℕ → Vec d) → Vec d) (n : ℕ → Vec d) {T : ℕ}
    (hT : T ≤ d) (v : Vec d) :
    ⟪tens v v, known (dir q) T (simR (dir q) n T)⟫
      = (√d)⁻¹ * ∑ j ∈ Finset.range T, (√2 * ⟪axis q j n, v⟫ ^ 2 * ⟪n j, axis q j n⟫
        + 2 * ⟪axis q j n, v⟫ * ⟪resid (fun i => axis q i n) (j + 1) (n j), v⟫) := by
  have ho := axis_ortho q n
  rw [known, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have hjd : j < d := by omega
  have hres : ∀ k ≤ T, resid (fun i => dir q i (simR (dir q) n T)) k
      = resid (fun i => axis q i n) k := fun k hk =>
    resid_congr fun i hi => dir_simR q n (by omega)
  have hort : ∀ i < j, ⟪axis q i n, axis q j n⟫ = 0 := fun i hi =>
    ho.ne (i := i) (j := j) (by omega) hjd (by omega)
  have hself : ⟪axis q j n, axis q j n⟫ = 1 := ho.self (i := j) hjd
  have hr : resid (fun i => axis q i n) j (simR (dir q) n T j)
      = column (resid (fun i => axis q i n) j) (axis q j n) (n j) := by
    have hres' : resid (fun i => dir q i (simR (dir q) n j)) j = resid (fun i => axis q i n) j :=
      resid_congr fun i hi => dir_simR q n hi.le
    rw [simR_last _ _ hj, reply, hres', map_add, map_sum, Finset.sum_eq_zero, zero_add]
    · exact resid_column (ho.mono hjd.le) hort (n j)
    · intro i hi
      have hi := Finset.mem_range.1 hi
      rw [map_smul, dir_simR q n hi.le, (ho.mono hjd.le).resid_mem (i := i) hi, smul_zero]
  rw [hres j hj.le, dir_simR q n hj.le, hr]
  set x := axis q j n
  set P := resid (fun i => axis q i n) j with hP
  have hPx : P x = x := resid_of_orth hort
  have hxP : ⟪x, P (n j)⟫ = ⟪n j, x⟫ := by rw [real_inner_comm, hP, resid_symm, ← hP, hPx]
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : ⟪x, column P x (n j)⟫ = (√d)⁻¹ * (√2 * ⟪n j, x⟫) := by
    rw [column, inner_smul_right, inner_add_right, inner_smul_right, hself, hxP]; ring
  have h2 : ⟪v, column P x (n j)⟫ = (√d)⁻¹ * (⟪v, resid (fun i => axis q i n) (j + 1) (n j)⟫
      + √2 * ⟪n j, x⟫ * ⟪x, v⟫) := by
    have h3 : ⟪axis q j n, n j⟫ = ⟪n j, x⟫ := real_inner_comm _ _
    rw [column, inner_smul_right, inner_add_right, inner_smul_right, resid_succ, inner_sub_right,
      inner_smul_right, h3, real_inner_comm x v]
    ring
  rw [outer, inner_sub_right, inner_add_right, inner_smul_right, inner_tens, inner_tens, inner_tens,
    h1, h2, real_inner_comm x v, real_inner_comm (resid (fun i => axis q i n) (j + 1) (n j)) v]
  ring

/-- **Reduction to fresh Gaussian columns.** Under the spiked model with strength `lam` and unit spike
`v`, the replies to any adaptive queries have the law of the replies computed from independent standard
Gaussian vectors `n j`, reweighted by the explicit likelihood ratio `exp logLR`. -/
theorem spiked_reduction (hd : 0 < d) (q : ℕ → (ℕ → Vec d) → Vec d) (hq : ∀ j, Measurable (q j))
    {T : ℕ} (hT : T ≤ d) (lam : ℝ) {v : Vec d} (hv : ‖v‖ = 1) (F : (ℕ → Vec d) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ W, F (run q (W + lam • tens v v) T) ∂(goeFlat d)
      = ∫⁻ n, ENNReal.ofReal (Real.exp (logLR (fun j => axis q j n) n lam v T)) * F (fresh q T n)
          ∂(draws (stdGaussian (Vec d))) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hX := exposure_dir hq
  have mb : Measurable fun r : ℕ → Vec d => (build q r T).2 := by
    have h := (measurable_build (α := Unit) (q := fun j _ => q j)
      (fun j => (hq j).comp measurable_snd) T).snd
    exact Measurable.comp (g := fun p : Unit × (ℕ → Vec d) => (build q p.2 T).2)
      (f := fun r => ((), r)) h (measurable_const.prodMk measurable_id)
  have mr : Measurable fun M : Flat d => run q M T := by
    have h := measurable_run (α := Unit) (q := fun j _ => q j)
      (fun j => (hq j).comp measurable_snd) T
    exact Measurable.comp (g := fun p : Unit × Flat d => run q p.2 T)
      (f := fun r => ((), r)) h (measurable_const.prodMk measurable_id)
  rw [goe_shift hd lam v (fun W => F (run q W T)) (hF.comp mr)]
  have hE : ∀ W : Flat d, F (run q W T) = F (build q (run (dir q) W T) T).2 := fun W => by
    rw [run_eq_build q W hT]
  simp only [hE]
  have key := goe_expose hd hX hT (fun p => ENNReal.ofReal (Real.exp
    (d * lam / 2 * ⟪tens v v, p.2⟫ - d * lam ^ 2 / 4 * ‖v‖ ^ 4)) * F (build q p.1 T).2) (by
      have h1 : Measurable fun p : (ℕ → Vec d) × Flat d => F (build q p.1 T).2 :=
        hF.comp (mb.comp measurable_fst)
      have h2 : Measurable fun p : (ℕ → Vec d) × Flat d => ⟪tens v v, p.2⟫ :=
        Measurable.inner (𝕜 := ℝ) measurable_const measurable_snd
      exact (Measurable.ennreal_ofReal (by fun_prop)).mul h1)
  dsimp only at key
  rw [key]
  refine lintegral_congr fun n => ?_
  have ho := axis_ortho q n
  have hres : resid (fun i => dir q i (simR (dir q) n T)) T = resid (fun i => axis q i n) T :=
    resid_congr fun i hi => dir_simR q n hi.le
  rw [hres]
  change ∫⁻ W, _ * F (fresh q T n) ∂(goeFlat d) = _
  have mW : Measurable fun W : Flat d => ⟪tens (resid (fun i => axis q i n) T v)
      (resid (fun i => axis q i n) T v), W⟫ := Measurable.inner (𝕜 := ℝ) measurable_const
        measurable_id
  have hsplit : ∀ W : Flat d, ENNReal.ofReal (Real.exp (d * lam / 2 *
      ⟪tens v v, known (dir q) T (simR (dir q) n T) + sand (resid (fun i => axis q i n) T) W⟫
        - d * lam ^ 2 / 4 * ‖v‖ ^ 4))
      = ENNReal.ofReal (Real.exp (d * lam / 2 * ⟪tens v v, known (dir q) T (simR (dir q) n T)⟫
        - d * lam ^ 2 / 4)) * ENNReal.ofReal (Real.exp (d * lam / 2 *
        ⟪tens (resid (fun i => axis q i n) T v) (resid (fun i => axis q i n) T v), W⟫)) := by
    intro W
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, inner_add_right, tens_sand, hv]
    congr 2; ring
  simp only [hsplit]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop), goe_exp hd,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  have hn : ‖resid (fun i => axis q i n) T v‖ ^ 4
      = (1 - ∑ j ∈ Finset.range T, ⟪axis q j n, v⟫ ^ 2) ^ 2 := by
    have := (ho.mono hT).norm_resid v
    rw [hv, one_pow] at this
    rw [← this]; ring
  rw [known_quadratic q n hT, hn, logLR]
  have hsd : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hdr).ne'
  have hs2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hdd : (d : ℝ) * (√d)⁻¹ = √d := by
    field_simp; exact (Real.sq_sqrt hdr.le).symm
  have h22 : √2 / 2 = 1 / √(2 : ℝ) := by
    field_simp; exact Real.sq_sqrt (by norm_num)
  have hs : d * lam / 2 * ((√d)⁻¹ * ∑ j ∈ Finset.range T,
      (√2 * ⟪axis q j n, v⟫ ^ 2 * ⟪n j, axis q j n⟫
        + 2 * ⟪axis q j n, v⟫ * ⟪resid (fun i => axis q i n) (j + 1) (n j), v⟫))
      = √d * lam * ∑ j ∈ Finset.range T, (⟪axis q j n, v⟫ ^ 2 * ⟪n j, axis q j n⟫ / √2
        + ⟪axis q j n, v⟫ * ⟪resid (fun i => axis q i n) (j + 1) (n j), v⟫) := by
    rw [show d * lam / 2 * ((√d)⁻¹ * ∑ j ∈ Finset.range T,
      (√2 * ⟪axis q j n, v⟫ ^ 2 * ⟪n j, axis q j n⟫
        + 2 * ⟪axis q j n, v⟫ * ⟪resid (fun i => axis q i n) (j + 1) (n j), v⟫))
      = (d * (√d)⁻¹) * lam * (1 / 2 * ∑ j ∈ Finset.range T,
      (√2 * ⟪axis q j n, v⟫ ^ 2 * ⟪n j, axis q j n⟫
        + 2 * ⟪axis q j n, v⟫ * ⟪resid (fun i => axis q i n) (j + 1) (n j), v⟫)) by ring, hdd,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (⟪axis q j n, v⟫ ^ 2 * ⟪n j, axis q j n⟫) * h22
  rw [hs]
  ring

end AdaptiveSpike
