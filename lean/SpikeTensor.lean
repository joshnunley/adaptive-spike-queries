import SpikeGauss

/-! # Symmetric Gaussian matrices and the law of one exposed column

A `d × d` matrix is stored as a vector of `d²` coordinates. The functional `M ↦ ⟪tens y z, M⟫` is
the bilinear form `yᵀ M z`. -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped ENNReal NNReal RealInnerProductSpace

namespace AdaptiveSpike

/-- Column vectors. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Matrices as Euclidean vectors. -/
abbrev Flat (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

variable {d : ℕ}

/-- The rank one matrix `y zᵀ`. -/
noncomputable def tens (y z : Vec d) : Flat d := WithLp.toLp 2 fun p => y p.1 * z p.2

@[simp] lemma tens_apply (y z : Vec d) (p : Fin d × Fin d) : tens y z p = y p.1 * z p.2 := rfl

lemma tens_inner (y z : Vec d) (M : Flat d) :
    ⟪tens y z, M⟫ = ∑ i, ∑ j, y i * z j * M (i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [tens_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma vec_inner (y z : Vec d) : ⟪y, z⟫ = ∑ i, y i * z i := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma inner_tens (y z y' z' : Vec d) : ⟪tens y z, tens y' z'⟫ = ⟪y, y'⟫ * ⟪z, z'⟫ := by
  rw [tens_inner, vec_inner, vec_inner, Finset.sum_mul_sum]
  simp only [tens_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma tens_add_left (y y' z : Vec d) : tens (y + y') z = tens y z + tens y' z := by
  ext p; simp [add_mul]
lemma tens_add_right (y z z' : Vec d) : tens y (z + z') = tens y z + tens y z' := by
  ext p; simp [mul_add]
lemma tens_smul_left (c : ℝ) (y z : Vec d) : tens (c • y) z = c • tens y z := by
  ext p; simp [mul_assoc]
lemma tens_smul_right (c : ℝ) (y z : Vec d) : tens y (c • z) = c • tens y z := by
  ext p; simp; ring
lemma tens_sub_left (y y' z : Vec d) : tens (y - y') z = tens y z - tens y' z := by
  ext p; simp [sub_mul]
lemma tens_sub_right (y z z' : Vec d) : tens y (z - z') = tens y z - tens y z' := by
  ext p; simp [mul_sub]
@[simp] lemma tens_zero_left (z : Vec d) : tens 0 z = 0 := by ext p; simp
@[simp] lemma tens_zero_right (z : Vec d) : tens z 0 = 0 := by ext p; simp
lemma tens_sum_left {ι : Type*} (s : Finset ι) (f : ι → Vec d) (z : Vec d) :
    tens (∑ i ∈ s, f i) z = ∑ i ∈ s, tens (f i) z := by
  ext p; simp [Finset.sum_mul]
lemma tens_sum_right {ι : Type*} (s : Finset ι) (f : ι → Vec d) (z : Vec d) :
    tens z (∑ i ∈ s, f i) = ∑ i ∈ s, tens z (f i) := by
  ext p; simp [Finset.mul_sum]

/-- The standard basis. -/
noncomputable def stdv (i : Fin d) : Vec d := EuclideanSpace.single i 1

lemma stdv_expand (y : Vec d) : y = ∑ i, y i • stdv i := by
  ext k; simp [stdv, Finset.sum_apply, Pi.single_apply]

lemma inner_stdv (i : Fin d) (y : Vec d) : ⟪stdv i, y⟫ = y i := by
  simp [stdv, EuclideanSpace.inner_single_left]

lemma tens_stdv (i j : Fin d) (M : Flat d) : ⟪tens (stdv i) (stdv j), M⟫ = M (i, j) := by
  rw [tens_inner, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp [stdv]
  · intro k _ hk; simp [stdv, hk]
  · simp
  · intro k _ hk; simp [stdv, hk]
  · simp

lemma flat_ext {M N : Flat d} (h : ∀ y z, ⟪tens y z, M⟫ = ⟪tens y z, N⟫) : M = N := by
  ext p; rw [← tens_stdv p.1 p.2 M, h, tens_stdv]

/-- The product of a matrix with a vector. -/
noncomputable def act (M : Flat d) (x : Vec d) : Vec d := WithLp.toLp 2 fun i => ∑ j, M (i, j) * x j

lemma inner_act (M : Flat d) (y x : Vec d) : ⟪y, act M x⟫ = ⟪tens y x, M⟫ := by
  rw [vec_inner, tens_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [act, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma vec_ext {x y : Vec d} (h : ∀ z, ⟪z, x⟫ = ⟪z, y⟫) : x = y := ext_inner_left ℝ h

@[fun_prop]
lemma measurable_act : Measurable fun p : Flat d × Vec d => act p.1 p.2 := by
  unfold act
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun i => ?_)
  fun_prop

@[fun_prop]
lemma measurable_tens : Measurable fun p : Vec d × Vec d => tens p.1 p.2 := by
  unfold tens
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun i => ?_)
  fun_prop

/-- Transposition. -/
noncomputable def flip (M : Flat d) : Flat d := WithLp.toLp 2 fun p => M (p.2, p.1)

lemma tens_flip (y z : Vec d) (M : Flat d) : ⟪tens y z, flip M⟫ = ⟪tens z y, M⟫ := by
  rw [tens_inner, tens_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [flip]; ring

/-- The matrix `P M Pᵀ`. -/
noncomputable def sand (P : Vec d →ₗ[ℝ] Vec d) (M : Flat d) : Flat d :=
  WithLp.toLp 2 fun p => ⟪tens (P (stdv p.1)) (P (stdv p.2)), M⟫

lemma tens_sand (P : Vec d →ₗ[ℝ] Vec d) (y z : Vec d) (M : Flat d) :
    ⟪tens y z, sand P M⟫ = ⟪tens (P y) (P z), M⟫ := by
  conv_rhs => rw [stdv_expand y, stdv_expand z, map_sum, map_sum, tens_sum_left, sum_inner]
  rw [tens_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tens_sum_right, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, tens_smul_left, tens_smul_right, inner_smul_left, inner_smul_left]
  simp only [sand, conj_trivial]; ring

lemma flat_expand (L : Flat d) : L = ∑ i, ∑ j, L (i, j) • tens (stdv i) (stdv j) := by
  refine flat_ext fun y z => ?_
  rw [tens_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, inner_tens, real_inner_comm, inner_stdv, real_inner_comm, inner_stdv]; ring

lemma sand_adjoint (P : Vec d →ₗ[ℝ] Vec d) (hP : ∀ y z, ⟪P y, z⟫ = ⟪y, P z⟫) (L M : Flat d) :
    ⟪L, sand P M⟫ = ⟪sand P L, M⟫ := by
  have h : sand P L = ∑ i, ∑ j, L (i, j) • tens (P (stdv i)) (P (stdv j)) := by
    refine flat_ext fun y z => ?_
    rw [tens_sand, tens_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, inner_tens, ← hP, ← hP, real_inner_comm, inner_stdv, real_inner_comm,
      inner_stdv]; ring
  conv_lhs => rw [flat_expand L]
  rw [h, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_left, tens_sand]

lemma sand_add (P : Vec d →ₗ[ℝ] Vec d) (M N : Flat d) : sand P (M + N) = sand P M + sand P N :=
  flat_ext fun y z => by simp only [inner_add_right, tens_sand]

lemma sand_smul (P : Vec d →ₗ[ℝ] Vec d) (c : ℝ) (M : Flat d) : sand P (c • M) = c • sand P M :=
  flat_ext fun y z => by simp only [inner_smul_right, tens_sand]

lemma flip_add (M N : Flat d) : flip (M + N) = flip M + flip N :=
  flat_ext fun y z => by simp only [inner_add_right, tens_flip]

lemma flip_smul (c : ℝ) (M : Flat d) : flip (c • M) = c • flip M :=
  flat_ext fun y z => by simp only [inner_smul_right, tens_flip]

lemma flip_adjoint (L M : Flat d) : ⟪L, flip M⟫ = ⟪flip L, M⟫ := by
  conv_lhs => rw [flat_expand L]
  have h : flip L = ∑ i, ∑ j, L (i, j) • tens (stdv j) (stdv i) := by
    refine flat_ext fun y z => ?_
    rw [tens_flip, tens_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, inner_tens, real_inner_comm, inner_stdv, real_inner_comm, inner_stdv]
    ring
  rw [h, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_left, tens_flip]

/-- Symmetrization with the scale of the Gaussian orthogonal ensemble. -/
noncomputable def symm (Z : Flat d) : Flat d := (√(2 * d))⁻¹ • (Z + flip Z)

lemma tens_symm (y z : Vec d) (Z : Flat d) :
    ⟪tens y z, symm Z⟫ = (√(2 * d))⁻¹ * (⟪tens y z, Z⟫ + ⟪tens z y, Z⟫) := by
  rw [symm, inner_smul_right, inner_add_right, tens_flip]

lemma symm_adjoint (L M : Flat d) : ⟪L, symm M⟫ = ⟪symm L, M⟫ := by
  rw [symm, symm, inner_smul_right, inner_smul_left, inner_add_right, inner_add_left, flip_adjoint]
  simp

lemma measurable_linear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G] (f : F → G)
    (ha : ∀ x y, f (x + y) = f x + f y) (hs : ∀ (c : ℝ) x, f (c • x) = c • f x) :
    Measurable f :=
  (LinearMap.continuous_of_finiteDimensional
    ({ toFun := f, map_add' := ha, map_smul' := hs } : F →ₗ[ℝ] G)).measurable

@[fun_prop]
lemma measurable_flip : Measurable (flip (d := d)) := measurable_linear _ flip_add flip_smul

@[fun_prop]
lemma measurable_symm : Measurable (symm (d := d)) := by unfold symm; fun_prop

@[fun_prop]
lemma measurable_sand (P : Vec d →ₗ[ℝ] Vec d) : Measurable (sand P) :=
  measurable_linear _ (sand_add P) (sand_smul P)

/-- The Gaussian orthogonal ensemble, as a law on flat matrices. -/
noncomputable def goeFlat (d : ℕ) : Measure (Flat d) := (stdGaussian (Flat d)).map symm

instance : IsProbabilityMeasure (goeFlat d) :=
  Measure.isProbabilityMeasure_map measurable_symm.aemeasurable

/-- The symmetric matrix whose product with the unit vector `x` is `y`. -/
noncomputable def outer (x y : Vec d) : Flat d := tens x y + tens y x - ⟪x, y⟫ • tens x x

@[fun_prop]
lemma measurable_outer : Measurable fun p : Vec d × Vec d => outer p.1 p.2 := by
  unfold outer; fun_prop

/-- The component of the noise along the query has twice the variance. -/
noncomputable def column (P : Vec d →ₗ[ℝ] Vec d) (x z : Vec d) : Vec d :=
  (√d)⁻¹ • (P z + ((√2 - 1) * ⟪z, x⟫) • x)

/-- One exposed column: a compressed ensemble splits into the column along `x`, made of fresh white
noise, and an independent ensemble compressed further. -/
theorem goe_split (hd : 0 < d) (P P' : Vec d →ₗ[ℝ] Vec d) (x : Vec d) (hx : ‖x‖ = 1)
    (hP : ∀ y z, ⟪P y, z⟫ = ⟪y, P z⟫) (hPP : ∀ y, P (P y) = P y) (hPx : P x = x)
    (hP' : ∀ y, P' y = P y - ⟪x, y⟫ • x) (Φ : Flat d → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ W, Φ (sand P W) ∂(goeFlat d)
      = ∫⁻ z, ∫⁻ W, Φ (outer x (column P x z) + sand P' W) ∂(goeFlat d) ∂(stdGaussian (Vec d)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hP's : ∀ y z, ⟪P' y, z⟫ = ⟪y, P' z⟫ := by
    intro y z
    rw [hP', hP', inner_sub_left, inner_sub_right, hP, inner_smul_left, inner_smul_right,
      real_inner_comm y x]
    simp; ring
  have hxP : ∀ y, ⟪x, P y⟫ = ⟪x, y⟫ := fun y => by rw [← hP, hPx]
  have hP'P' : ∀ y, P' (P' y) = P' y := by
    intro y
    rw [hP' (P' y), hP' y, map_sub, map_smul, hPP, hPx, inner_sub_right, inner_smul_right, hxP, hxx]
    simp
  have hcol : Measurable (column P x) := by
    have : Measurable P := P.continuous_of_finiteDimensional.measurable
    unfold column; fun_prop
  set μ1 := (goeFlat d).map (sand P) with hμ1
  set μ2 := ((stdGaussian (Vec d)).prod (goeFlat d)).map
    (fun p => outer x (column P x p.1) + sand P' p.2) with hμ2
  have hm2 : Measurable fun p : Vec d × Flat d => outer x (column P x p.1) + sand P' p.2 := by
    fun_prop
  have : IsProbabilityMeasure μ1 := Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsProbabilityMeasure μ2 := Measure.isProbabilityMeasure_map hm2.aemeasurable
  have key : μ1 = μ2 := by
    apply Measure.ext_of_charFun
    ext L
    -- the compressed symmetric test matrix
    set Q := symm (sand P L) with hQ
    have hQs : ∀ y z, ⟪tens y z, Q⟫ = ⟪tens z y, Q⟫ := by
      intro y z; rw [hQ, tens_symm, tens_symm]; ring
    have hQP : ∀ y z, ⟪tens (P y) (P z), Q⟫ = ⟪tens y z, Q⟫ := by
      intro y z; rw [hQ, tens_symm, tens_symm]; simp only [tens_sand, hPP]
    have hQ' : symm (sand P' L) = sand P' Q := by
      refine flat_ext fun y z => ?_
      rw [tens_sand, hQ, tens_symm, tens_symm]
      simp only [tens_sand]
      have : ∀ y, P (P' y) = P' y := by
        intro y; rw [hP', map_sub, map_smul, hPP, hPx]
      simp only [this]
    set c := act Q x with hc
    set s := ⟪x, c⟫ with hs
    have hcy : ∀ y, ⟪y, c⟫ = ⟪tens y x, Q⟫ := fun y => inner_act _ _ _
    have hdec : Q = tens x c + tens c x - s • tens x x + sand P' Q := by
      refine flat_ext fun y z => ?_
      rw [inner_add_right, inner_sub_right, inner_add_right, tens_sand, inner_smul_right,
        inner_tens, inner_tens, inner_tens, hP', hP', tens_sub_left, tens_sub_right,
        tens_sub_right, inner_sub_left, inner_sub_left, inner_sub_left, hQP]
      rw [tens_smul_left, tens_smul_right, tens_smul_left, tens_smul_right]
      simp only [inner_smul_left, conj_trivial]
      have e1 : ⟪tens (P y) x, Q⟫ = ⟪y, c⟫ := by
        rw [hcy]; conv_lhs => rw [← hPx]
        rw [hQP]
      have e2 : ⟪tens x (P z), Q⟫ = ⟪z, c⟫ := by
        rw [hcy, hQs]; conv_lhs => rw [← hPx]
        rw [hQP]
      have e3 : ⟪tens x x, Q⟫ = s := by rw [hs, hcy]
      rw [e1, e2, e3, real_inner_comm x y, real_inner_comm x z]
      ring
    have hnorm : ‖Q‖ ^ 2 = 2 * ‖c‖ ^ 2 - s ^ 2 + ‖sand P' Q‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq Q]
      have hQQ := congrArg (fun M => ⟪M, Q⟫) hdec
      have hS : ⟪sand P' Q, Q⟫ = ‖sand P' Q‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sand_adjoint P' hP's]
        congr 1
        refine (flat_ext fun y z => ?_).symm
        rw [tens_sand, tens_sand, hP'P', hP'P', tens_sand]
      beta_reduce at hQQ
      rw [hQQ, inner_add_left, inner_sub_left, inner_add_left, inner_smul_left, hS, ← hcy x,
        hQs x c, ← hcy c, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      ring
    set ζ : Vec d := √2 • c - ((√2 - 1) * s) • x with hζ
    have h22 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have hζn : ‖ζ‖ ^ 2 = 2 * ‖c‖ ^ 2 - s ^ 2 := by
      rw [hζ, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hx,
        real_inner_comm, ← hs, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      simp only [conj_trivial]
      linear_combination (‖c‖ ^ 2 - s ^ 2) * h22
    have hpair : ∀ z, ⟪outer x (column P x z), L⟫ = ⟪z, ζ⟫ := by
      intro z
      have hr : √(2 * d) = √2 * √d := Real.sqrt_mul (by norm_num) _
      have hrd : √(d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hdr).ne'
      have hr2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      have hPcol : P (column P x z) = column P x z := by
        simp only [column, map_smul, map_add, hPP, hPx]
      have q1 : ⟪tens x (column P x z), L⟫ + ⟪tens (column P x z) x, L⟫
          = √(2 * d) * ⟪column P x z, c⟫ := by
        rw [hcy, hQ, tens_symm, tens_sand, tens_sand, hPcol, hPx, hr]
        field_simp; ring
      have q2 : ⟪tens x x, L⟫ = √(2 * d) * s / 2 := by
        rw [hs, hcy, hQ, tens_symm, tens_sand, hPx, hr]
        field_simp; ring
      have q3 : ⟪x, column P x z⟫ = (√d)⁻¹ * (√2 * ⟪z, x⟫) := by
        rw [column, inner_smul_right, inner_add_right, hxP, inner_smul_right, hxx,
          real_inner_comm z x]; ring
      have hPc : P c = c := by
        refine vec_ext fun y => ?_
        rw [← hP, hcy, hcy]; conv_lhs => rw [← hPx]
        rw [hQP]
      have q4 : ⟪column P x z, c⟫ = (√d)⁻¹ * (⟪z, c⟫ + (√2 - 1) * ⟪z, x⟫ * s) := by
        rw [column, inner_smul_left, inner_add_left, inner_smul_left, hP, hPc]
        simp only [conj_trivial]; rfl
      rw [outer, inner_sub_left, inner_add_left, q1, inner_smul_left, q2, q3, q4, hζ,
        inner_sub_right, inner_smul_right, inner_smul_right, hr]
      simp only [conj_trivial]
      field_simp
      linear_combination (⟪z, x⟫ * s) * h22
    have hP's' : ∀ W, ⟪sand P' (symm W), L⟫ = ⟪W, sand P' Q⟫ := by
      intro W
      rw [real_inner_comm, sand_adjoint P' hP's, symm_adjoint, hQ', real_inner_comm]
    have lhs : charFun μ1 L = Complex.exp (-‖Q‖ ^ 2 / 2) := by
      rw [← charFun_stdGaussian, charFun_apply, charFun_apply, hμ1, goeFlat,
        Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      congr 1; ext W
      rw [Function.comp_apply, real_inner_comm, sand_adjoint P hP, symm_adjoint, real_inner_comm]
    have rhs : charFun μ2 L = Complex.exp (-‖ζ‖ ^ 2 / 2) * Complex.exp (-‖sand P' Q‖ ^ 2 / 2) := by
      rw [← charFun_stdGaussian, ← charFun_stdGaussian, charFun_apply, hμ2,
        integral_map hm2.aemeasurable (by fun_prop)]
      simp_rw [inner_add_left, hpair]
      have : ∀ p : Vec d × Flat d, Complex.exp (((⟪p.1, ζ⟫ + ⟪sand P' p.2, L⟫ : ℝ) : ℂ) * Complex.I)
          = Complex.exp (⟪p.1, ζ⟫ * Complex.I) * Complex.exp (⟪sand P' p.2, L⟫ * Complex.I) := by
        intro p; rw [← Complex.exp_add]; push_cast; ring_nf
      simp_rw [this]
      rw [integral_prod_mul (fun z : Vec d => Complex.exp (⟪z, ζ⟫ * Complex.I))
        (fun W : Flat d => Complex.exp (⟪sand P' W, L⟫ * Complex.I)), charFun_apply, charFun_apply,
        goeFlat, integral_map (by fun_prop) (by fun_prop)]
      simp_rw [hP's']
    rw [lhs, rhs, ← Complex.exp_add]
    congr 1
    have : ((‖Q‖ ^ 2 : ℝ) : ℂ) = ((‖ζ‖ ^ 2 + ‖sand P' Q‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm, hζn]
    push_cast at this
    rw [neg_div, this]; ring
  have e1 : ∫⁻ W, Φ (sand P W) ∂(goeFlat d) = ∫⁻ M, Φ M ∂μ1 := by
    rw [hμ1, lintegral_map hΦ (by fun_prop)]
  rw [e1, key, hμ2, lintegral_map hΦ hm2, lintegral_prod _ (by fun_prop)]

/-- Adding a rank one matrix to the ensemble changes its law by an explicit density. -/
theorem goe_shift (hd : 0 < d) (lam : ℝ) (w : Vec d) (F : Flat d → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F (W + lam • tens w w) ∂(goeFlat d)
      = ∫⁻ W, ENNReal.ofReal (Real.exp (d * lam / 2 * ⟪tens w w, W⟫ - d * lam ^ 2 / 4 * ‖w‖ ^ 4))
          * F W ∂(goeFlat d) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hr2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hrd : (0 : ℝ) < √d := Real.sqrt_pos.2 hdr
  have h22 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hdd : √(d : ℝ) * √d = d := Real.mul_self_sqrt hdr.le
  have hr : √(2 * d) = √2 * √d := Real.sqrt_mul (by norm_num) _
  set s : Flat d := (lam * (√d / √2)) • tens w w with hs
  have h1 : ∀ Z : Flat d, symm (Z + s) = symm Z + lam • tens w w := by
    intro Z
    refine flat_ext fun y z => ?_
    rw [inner_add_right, tens_symm, tens_symm, hs, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_tens, inner_tens, hr]
    field_simp
    linear_combination (-√d * lam * ⟪y, w⟫ * ⟪z, w⟫) * h22
  rw [goeFlat, lintegral_map (by fun_prop) (by fun_prop), lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [← h1]
  rw [lintegral_std_shift s (fun Z => F (symm Z)) (by fun_prop)]
  refine lintegral_congr fun Z => ?_
  congr 3
  have hn : ‖s‖ ^ 2 = lam ^ 2 * (d / 2) * ‖w‖ ^ 4 := by
    rw [hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq (tens w w),
      inner_tens, real_inner_self_eq_norm_sq, mul_pow, div_pow, Real.sq_sqrt hdr.le,
      Real.sq_sqrt (by norm_num)]
    ring
  rw [hn, hs, inner_smul_left, tens_symm, hr]
  simp only [conj_trivial]
  field_simp
  linear_combination (16 * ⟪tens w w, Z⟫ * lam) * hdd

theorem goe_exp (hd : 0 < d) (lam : ℝ) (w : Vec d) :
    ∫⁻ W, ENNReal.ofReal (Real.exp (d * lam / 2 * ⟪tens w w, W⟫)) ∂(goeFlat d)
      = ENNReal.ofReal (Real.exp (d * lam ^ 2 / 4 * ‖w‖ ^ 4)) := by
  have h := goe_shift hd lam w (fun _ => 1) measurable_const
  simp only [lintegral_one, measure_univ, mul_one] at h
  have h2 : ∀ W : Flat d, ENNReal.ofReal (Real.exp (d * lam / 2 * ⟪tens w w, W⟫))
      = ENNReal.ofReal (Real.exp (d * lam ^ 2 / 4 * ‖w‖ ^ 4)) *
        ENNReal.ofReal (Real.exp (d * lam / 2 * ⟪tens w w, W⟫ - d * lam ^ 2 / 4 * ‖w‖ ^ 4)) := by
    intro W
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp_rw [h2]
  rw [lintegral_const_mul _ (by fun_prop), ← h, mul_one]

attribute [irreducible] act tens sand outer column

end AdaptiveSpike
