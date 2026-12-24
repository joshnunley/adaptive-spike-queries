import SpikeFrame

/-! # Moments and splittings of standard Gaussian vectors -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The coordinate of a standard Gaussian vector along `y`. -/
theorem std_inner_map (y : E) :
    (stdGaussian E).map (fun z => ⟪y, z⟫) = gaussianReal 0 (‖y‖₊ ^ 2) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_gaussianReal]
  have h := charFun_stdGaussian (E := E) (t • y)
  rw [charFun_apply] at h
  have h2 : ∀ z : E, Complex.exp (t * (⟪y, z⟫ : ℝ) * Complex.I)
      = Complex.exp ((⟪z, t • y⟫ : ℝ) * Complex.I) := fun z => by
    rw [inner_smul_right, real_inner_comm y z]; push_cast; ring_nf
  simp_rw [h2]
  rw [h, norm_smul]
  congr 1
  push_cast
  rw [mul_pow, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
  push_cast; ring

lemma lintegral_std_inner (y : E) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F ⟪y, z⟫ ∂(stdGaussian E) = ∫⁻ s, F (‖y‖ * s) ∂(gaussianReal 0 1) := by
  have h1 : gaussianReal 0 (‖y‖₊ ^ 2) = (gaussianReal 0 1).map (fun s => ‖y‖ * s) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  rw [← lintegral_map hF (by fun_prop : Measurable fun z : E => ⟪y, z⟫), std_inner_map, h1,
    lintegral_map hF (by fun_prop)]

lemma gauss_second : ∫⁻ s, ENNReal.ofReal (s ^ 2) ∂(gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h
  rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => sq_nonneg _), h]
  · simp
  · exact (memLp_id_gaussianReal' 2 (by simp)).integrable_sq

lemma std_second (y : E) :
    ∫⁻ z, ENNReal.ofReal (⟪y, z⟫ ^ 2) ∂(stdGaussian E) = ENNReal.ofReal (‖y‖ ^ 2) := by
  rw [lintegral_std_inner y (fun s => ENNReal.ofReal (s ^ 2)) (by fun_prop)]
  simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg ‖y‖)]
  rw [lintegral_const_mul _ (by fun_prop), gauss_second, mul_one]

/-- Chebyshev's inequality in the form used below. -/
lemma markov_tail {α : Type*} [MeasurableSpace α] (μ : Measure α) {F : α → ℝ} (hF : Measurable F)
    {c C : ℝ} (hc : 0 < c) (h : ∫⁻ a, ENNReal.ofReal (F a) ∂μ ≤ ENNReal.ofReal C) :
    μ {a | c ≤ F a} ≤ ENNReal.ofReal (C / c) := by
  have h1 := mul_meas_ge_le_lintegral (μ := μ) (f := fun a => ENNReal.ofReal (F a)) (by fun_prop)
    (ENNReal.ofReal c)
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hc))
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans ?_ (h1.trans h)
  gcongr _ * μ ?_
  exact fun a ha => ENNReal.ofReal_le_ofReal ha

lemma std_cheb (y : E) {m X : ℝ} (hX : 0 < X) (hm : 0 < m) (hy : ‖y‖ ^ 2 ≤ m) :
    stdGaussian E {z | X * √m < |⟪y, z⟫|} ≤ ENNReal.ofReal (1 / X ^ 2) := by
  have h := markov_tail (stdGaussian E) (F := fun z => ⟪y, z⟫ ^ 2) (by fun_prop)
    (show 0 < X ^ 2 * m by positivity)
    (C := m) ((std_second y).le.trans (ENNReal.ofReal_le_ofReal hy))
  refine (measure_mono fun z hz => ?_).trans (h.trans_eq ?_)
  · have hz : X * √m < |⟪y, z⟫| := hz
    change X ^ 2 * m ≤ ⟪y, z⟫ ^ 2
    have h2 := pow_le_pow_left₀ (by positivity) hz.le 2
    rwa [mul_pow, Real.sq_sqrt hm.le, sq_abs] at h2
  · congr 1; field_simp

end General

lemma gauss_fourth : ∫ x, x ^ 4 ∂(gaussianReal 0 1) ≤ 96 := by
  have h1 : ∀ x : ℝ, x ^ 4 ≤ 24 * (Real.exp (1 * x) + Real.exp (-1 * x)) := fun x => by
    have h2 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
    have h3 : Real.exp |x| ≤ Real.exp (1 * x) + Real.exp (-1 * x) := by
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rw [one_mul]; linarith [Real.exp_pos (-1 * x)]
      · rw [neg_one_mul]; linarith [Real.exp_pos (1 * x)]
    have h4 : |x| ^ 4 = x ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
    rw [h4, div_le_iff₀ (by positivity)] at h2
    norm_num [Nat.factorial] at h2
    linarith
  have i1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have i2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  have m : ∀ t : ℝ, ∫ x, Real.exp (t * x) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := fun t => by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
    simpa [mgf] using this
  calc _ ≤ ∫ x, 24 * (Real.exp (1 * x) + Real.exp (-1 * x)) ∂(gaussianReal 0 1) :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) ((i1.add i2).const_mul 24)
          (ae_of_all _ h1)
    _ = 48 * Real.exp (1 / 2) := by
        rw [integral_const_mul, integral_add i1 i2, m, m]; norm_num; ring
    _ ≤ 48 * 2 := by
        gcongr
        have h5 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
          linarith [Real.exp_one_lt_d9]
        exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) two_ne_zero).1 h5
    _ = 96 := by norm_num

/-- The squared length of a standard Gaussian vector is close to the dimension. -/
lemma std_norm_cheb {d : ℕ} (hd : 0 < d) {X : ℝ} (hX : 0 < X) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {z | X * √d ≤ |‖z‖ ^ 2 - d|}
      ≤ ENNReal.ofReal (96 / X ^ 2) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
    have h4 : MemLp id 4 (gaussianReal 0 1) := memLp_id_gaussianReal' 4 (by simp)
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have h5 := h4.integrable_norm_pow (by norm_num)
    refine h5.congr (ae_of_all _ fun x => ?_)
    simp only [id, Real.norm_eq_abs, ← pow_mul]
    norm_num
    rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  have hsum : MemLp (∑ i : Fin d, fun ω : Fin d → ℝ => ω i ^ 2) 2
      (Measure.pi fun _ => gaussianReal 0 1) :=
    memLp_finsetSum' _ fun i _ => hm.comp_measurePreserving (measurePreserving_eval _ i)
  have hvar := variance_sum_pi (μ := fun _ : Fin d => gaussianReal 0 1)
    (X := fun _ (x : ℝ) => x ^ 2) fun _ => hm
  have hE1 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h
    simpa using h
  have hE : ∫ ω, (∑ i : Fin d, fun ω : Fin d → ℝ => ω i ^ 2) ω
      ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) = d := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum]
    · simp_rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1)
        (f := fun x : ℝ => x ^ 2) (by fun_prop), hE1]
      simp
    · intro i _
      exact (hm.comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)
  have hv1 : Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] ≤ 96 := by
    refine (variance_le_expectation_sq (by fun_prop)).trans ?_
    refine le_trans (le_of_eq ?_) gauss_fourth
    congr 1; ext x; simp only [Pi.pow_apply]; ring
  have h := meas_ge_le_variance_div_sq hsum (c := X * √d) (by positivity)
  rw [hE, hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop)
    (measurableSet_le (by fun_prop) (by fun_prop))]
  refine (measure_mono fun ω hω => ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · simpa [EuclideanSpace.real_norm_sq_eq] using hω
  · rw [mul_pow, Real.sq_sqrt hdr.le, div_le_div_iff₀ (by positivity) (by positivity)]
    have : d * Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] ≤ d * 96 := by gcongr
    nlinarith [sq_nonneg X]

section Split

variable {d : ℕ}

/-- A standard Gaussian vector is the sum of two independent parts, in the span of the first `k`
directions and orthogonal to it. -/
theorem std_refresh {f : ℕ → Vec d} {k : ℕ} (h : Ortho f k) :
    ((stdGaussian (Vec d)).prod (stdGaussian (Vec d))).map
      (fun p => p.1 - resid f k p.1 + resid f k p.2) = stdGaussian (Vec d) := by
  have m1 : Measurable fun z : Vec d => resid f k z :=
    Measurable.resid' measurable_const measurable_id k
  have m2 : Measurable fun p : Vec d × Vec d => p.1 - resid f k p.1 + resid f k p.2 := by fun_prop
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map m2.aemeasurable (by fun_prop)]
  have h1 : ∀ p : Vec d × Vec d, Complex.exp ((⟪p.1 - resid f k p.1 + resid f k p.2, t⟫ : ℝ)
        * Complex.I) = Complex.exp ((⟪p.1, t - resid f k t⟫ : ℝ) * Complex.I)
        * Complex.exp ((⟪p.2, resid f k t⟫ : ℝ) * Complex.I) := fun p => by
    rw [← Complex.exp_add, inner_add_left, inner_sub_left, resid_symm, resid_symm, inner_sub_right]
    push_cast; ring_nf
  simp_rw [h1]
  rw [integral_prod_mul (fun z : Vec d => Complex.exp ((⟪z, t - resid f k t⟫ : ℝ) * Complex.I))
    (fun z : Vec d => Complex.exp ((⟪z, resid f k t⟫ : ℝ) * Complex.I)), ← charFun_apply,
    ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  have h2 : ‖t‖ ^ 2 = ‖t - resid f k t‖ ^ 2 + ‖resid f k t‖ ^ 2 := by
    have h3 : ⟪t - resid f k t, resid f k t⟫ = 0 := by
      rw [← resid_symm, map_sub, h.resid_idem, sub_self, inner_zero_left]
    have h4 := norm_add_sq_real (t - resid f k t) (resid f k t)
    rw [h3, sub_add_cancel] at h4
    linarith
  congr 1
  have h5 := congrArg (fun s : ℝ => (s : ℂ)) h2
  push_cast at h5
  rw [h5]; ring

lemma lintegral_std_split {f : ℕ → Vec d} {k : ℕ} (h : Ortho f k) (F : Vec d × Vec d → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ z, F (z - resid f k z, resid f k z) ∂(stdGaussian (Vec d))
      = ∫⁻ z, ∫⁻ z', F (z - resid f k z, resid f k z') ∂(stdGaussian (Vec d))
          ∂(stdGaussian (Vec d)) := by
  have m1 : Measurable fun z : Vec d => resid f k z :=
    Measurable.resid' measurable_const measurable_id k
  have m2 : Measurable fun p : Vec d × Vec d => p.1 - resid f k p.1 + resid f k p.2 := by fun_prop
  conv_lhs => rw [← std_refresh h]
  rw [lintegral_map (by fun_prop) m2, lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun z => lintegral_congr fun z' => ?_
  have h1 : resid f k (z - resid f k z + resid f k z') = resid f k z' := by
    rw [map_add, map_sub, h.resid_idem, h.resid_idem, sub_self, zero_add]
  simp only [h1, add_sub_cancel_right]

/-- The expected squared length of the part in the span. -/
lemma std_span_second {f : ℕ → Vec d} {k : ℕ} (h : Ortho f k) :
    ∫⁻ z, ENNReal.ofReal (‖z - resid f k z‖ ^ 2) ∂(stdGaussian (Vec d)) = k := by
  have h1 : ∀ z, ‖z - resid f k z‖ ^ 2 = ∑ i ∈ Finset.range k, ⟪f i, z⟫ ^ 2 := fun z => by
    have h2 : z - resid f k z = ∑ i ∈ Finset.range k, ⟪f i, z⟫ • f i := by rw [resid_apply]; abel
    rw [h2, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_smul_left, h.inner_sum (Finset.mem_range.1 hi)]; simp [sq]
  simp_rw [h1]
  have h3 : ∀ z : Vec d, ENNReal.ofReal (∑ i ∈ Finset.range k, ⟪f i, z⟫ ^ 2)
      = ∑ i ∈ Finset.range k, ENNReal.ofReal (⟪f i, z⟫ ^ 2) := fun z =>
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
  simp_rw [h3]
  rw [lintegral_finsetSum _ (by fun_prop)]
  have h4 : ∀ i ∈ Finset.range k, ∫⁻ z, ENNReal.ofReal (⟪f i, z⟫ ^ 2) ∂(stdGaussian (Vec d)) = 1 :=
    fun i hi => by rw [std_second, h.norm (Finset.mem_range.1 hi)]; simp
  rw [Finset.sum_congr rfl h4]; simp

end Split

end AdaptiveSpike
