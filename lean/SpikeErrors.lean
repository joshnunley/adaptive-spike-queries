import SpikeCore

/-! # Error terms on the good event -/

set_option linter.unusedSectionVars false

open MeasureTheory
open scoped RealInnerProductSpace

namespace AdaptiveSpike

section Scalars

variable {b u G α w w₀ t γ Y β r X η l : ℝ}

lemma linterm_abs (hl : 0 ≤ l) (hb : |b| ≤ β) (hα : |α| ≤ X) (hw : |w| ≤ β * X) (ht : |t| ≤ X)
    (hγ : |γ| ≤ X) :
    |b ^ 2 * α / √2 + b * w + t * (b * γ) + l * (t * b ^ 2)|
      ≤ (2 + l) * X * β ^ 2 + X ^ 2 * β := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans hb
  have hX : 0 ≤ X := (abs_nonneg _).trans hα
  have hb2 : b ^ 2 ≤ β ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h2 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have e1 : |b ^ 2 * α / √2| ≤ X * β ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg b), abs_of_pos (by linarith : 0 < √(2 : ℝ))]
    calc _ ≤ b ^ 2 * |α| / 1 := by gcongr
      _ ≤ β ^ 2 * X / 1 := by gcongr
      _ = _ := by ring
  have e2 : |b * w| ≤ X * β ^ 2 := by
    rw [abs_mul]
    calc _ ≤ β * (β * X) := by gcongr
      _ = _ := by ring
  have e3 : |t * (b * γ)| ≤ X ^ 2 * β := by
    rw [abs_mul, abs_mul]
    calc _ ≤ X * (β * X) := by gcongr
      _ = _ := by ring
  have e4 : |l * (t * b ^ 2)| ≤ l * (X * β ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (sq_nonneg b)]
    gcongr
  calc _ ≤ |b ^ 2 * α / √2| + |b * w| + |t * (b * γ)| + |l * (t * b ^ 2)| := by
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by linarith

lemma square_diff (hb : |b| ≤ β) (hbu : |b - u * G| ≤ r) (hr : r ≤ β) :
    |b ^ 2 - G ^ 2 * u ^ 2| ≤ 3 * β * r := by
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hbu
  have h1 : |b + u * G| ≤ 3 * β := by
    have : b + u * G = 2 * b - (b - u * G) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]; linarith
  have h2 : b ^ 2 - G ^ 2 * u ^ 2 = (b + u * G) * (b - u * G) := by ring
  rw [h2, abs_mul]
  exact mul_le_mul h1 hbu (abs_nonneg _) (by linarith)

lemma linterm_close (hl : 0 ≤ l) (hX : 1 ≤ X) (hη : η ≤ 1) (hb : |b| ≤ β) (hbu : |b - u * G| ≤ r)
    (hr : r ≤ β) (hα : |α| ≤ X) (hw : |w| ≤ β * X) (hw₀ : |w - G * w₀| ≤ r * X) (ht : |t| ≤ X)
    (hγ : |γ| ≤ X) (hY : |t - Y / √2| ≤ η) :
    |(b ^ 2 * α / √2 + b * w + t * (b * γ) + l * (t * b ^ 2))
        - G ^ 2 * (u ^ 2 * α / √2 + u * w₀ + l * (u ^ 2 * Y / √2))|
      ≤ (6 + 6 * l) * X * β * r + X ^ 2 * β + l * η * β ^ 2 := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans hb
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hbu
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hY
  have hb2 : b ^ 2 ≤ β ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h2 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hsq := square_diff hb hbu hr
  have hGw : |G * w₀| ≤ 2 * β * X := by
    have : G * w₀ = w - (w - G * w₀) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    have : r * X ≤ β * X := by gcongr
    linarith
  have hY2 : |Y / √2| ≤ 2 * X := by
    have : Y / √2 = t - (t - Y / √2) := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith)
  have e1 : |(b ^ 2 - G ^ 2 * u ^ 2) * α / √2| ≤ 3 * X * β * r := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < √(2 : ℝ))]
    calc _ ≤ |b ^ 2 - G ^ 2 * u ^ 2| * |α| / 1 := by gcongr
      _ ≤ 3 * β * r * X / 1 := by gcongr
      _ = _ := by ring
  have e2 : |b * (w - G * w₀)| ≤ X * β * r := by
    rw [abs_mul]
    calc _ ≤ β * (r * X) := by gcongr
      _ = _ := by ring
  have e2' : |(b - u * G) * (G * w₀)| ≤ 2 * X * β * r := by
    rw [abs_mul]
    calc _ ≤ r * (2 * β * X) := by gcongr
      _ = _ := by ring
  have e3 : |t * (b * γ)| ≤ X ^ 2 * β := by
    rw [abs_mul, abs_mul]
    calc _ ≤ X * (β * X) := by gcongr
      _ = _ := by ring
  have e4 : |l * ((t - Y / √2) * b ^ 2)| ≤ l * η * β ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (sq_nonneg b)]
    calc _ ≤ l * (η * β ^ 2) := by gcongr
      _ = _ := by ring
  have e5 : |l * (Y / √2 * (b ^ 2 - G ^ 2 * u ^ 2))| ≤ 6 * l * X * β * r := by
    rw [abs_mul, abs_mul, abs_of_nonneg hl]
    calc _ ≤ l * (2 * X * (3 * β * r)) := by gcongr
      _ = _ := by ring
  have h0 : (b ^ 2 * α / √2 + b * w + t * (b * γ) + l * (t * b ^ 2))
        - G ^ 2 * (u ^ 2 * α / √2 + u * w₀ + l * (u ^ 2 * Y / √2))
      = (b ^ 2 - G ^ 2 * u ^ 2) * α / √2 + b * (w - G * w₀) + (b - u * G) * (G * w₀)
        + t * (b * γ) + l * ((t - Y / √2) * b ^ 2) + l * (Y / √2 * (b ^ 2 - G ^ 2 * u ^ 2)) := by
    ring
  rw [h0]
  calc _ ≤ |(b ^ 2 - G ^ 2 * u ^ 2) * α / √2| + |b * (w - G * w₀)| + |(b - u * G) * (G * w₀)|
        + |t * (b * γ)| + |l * ((t - Y / √2) * b ^ 2)|
        + |l * (Y / √2 * (b ^ 2 - G ^ 2 * u ^ 2))| := by
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by linarith

end Scalars

variable {d : ℕ}

/-- The predictable vector whose product with the column enters the score at date `j`. -/
noncomputable def scoreVecAt (x f : ℕ → Vec d) (l : ℝ) (e : Vec d) (j : ℕ) : Vec d :=
  (coef x f l e j ^ 2 / √2) • x j
    + coef x f l e j • (active x f l e j - coef x f l e j • x j)

/-- The increment of the score at date `j`. The variable `Y j` stands for the normalized length of the
new part of the column. -/
noncomputable def gain (x n f : ℕ → Vec d) (Y : ℕ → ℝ) (l : ℝ) (e : Vec d) (j : ℕ) : ℝ :=
  l / √d * (⟪n j, scoreVecAt x f l e j⟫ + l * (coef x f l e j ^ 2 * Y j / √2))

/-- The conditional variance of the increment of the score at date `j`. -/
noncomputable def gainVar (x f : ℕ → Vec d) (l : ℝ) (e : Vec d) (j : ℕ) : ℝ :=
  (l / √d) ^ 2 * (‖scoreVecAt x f l e j‖ ^ 2 + l ^ 2 * coef x f l e j ^ 4 / 2)

/-- The conditional variances telescope. -/
lemma Track.gainVar_eq {T : ℕ} {x n f : ℕ → Vec d} (h : Track T x n f) {l : ℝ} (hl : 1 < l ^ 2)
    {K : ℕ} {e : Vec d} (he : resid f (2 * K) e = 0) {j : ℕ} (hKj : K ≤ j) (hj : j < T) :
    gainVar x f l e j = l ^ 2 / (2 * (l ^ 2 - 1) * d)
      * (‖active x f l e (j + 1)‖ ^ 4 - ‖active x f l e j‖ ^ 4) := by
  have h1 := h.active_norm_succ (l := l) he hKj hj
  have h2 := h.score_norm (l := l) (e := e) hj
  have h3 : ‖active x f l e (j + 1)‖ ^ 4 = (‖active x f l e (j + 1)‖ ^ 2) ^ 2 := by ring
  have h4 : l ^ 2 - 1 ≠ 0 := by linarith
  rw [gainVar, scoreVecAt, h2, h3, h1, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  by_cases hd : (d : ℝ) = 0
  · rw [hd]; simp
  field_simp
  ring

/-- The parameters of the good event. -/
structure Sizes (T K : ℕ) (X β r η : ℝ) : Prop where
  X1 : 1 ≤ X
  r0 : 0 ≤ r
  η0 : 0 ≤ η
  η1 : η ≤ 1
  rβ : r ≤ β
  KT : K ≤ T

/-- The good event at one draw of the columns `n` and of the white hidden vector `g`. -/
structure Good (T K : ℕ) (x n f : ℕ → Vec d) (Y : ℕ → ℝ) (l : ℝ) (e g : Vec d) (X β β₀ r η : ℝ) :
    Prop where
  b : ∀ j < T, |hcoef x f l g j| ≤ β
  b₀ : ∀ j < K, |hcoef x f l g j| ≤ β₀
  bu : ∀ j < T, K ≤ j → |hcoef x f l g j - coef x f l e j * ⟪e, g⟫| ≤ r
  α : ∀ j < T, |⟪n j, x j⟫| ≤ X
  w : ∀ j < T, |cross x n f l g j| ≤ β * X
  w₀ : ∀ j < K, |cross x n f l g j| ≤ β₀ * X
  wu : ∀ j < T, K ≤ j → |cross x n f l g j
    - ⟪e, g⟫ * ⟪n j, active x f l e j - coef x f l e j • x j⟫| ≤ r * X
  t : ∀ j < T, |⟪f (2 * j + 1), n j⟫ - √d| ≤ X
  γ : ∀ j < T, |⟪f (2 * j + 1), g⟫| ≤ X
  Y : ∀ j < T, K ≤ j → |⟪f (2 * j + 1), n j⟫ - √d - Y j / √2| ≤ η

section Sums

variable {T K : ℕ} {x n f : ℕ → Vec d} {Y : ℕ → ℝ} {l X β β₀ r η : ℝ} {e g : Vec d}

lemma split_range {F : ℕ → ℝ} (hK : K ≤ T) : ∑ j ∈ Finset.range T, F j
    = ∑ j ∈ Finset.range K, F j + ∑ j ∈ Finset.Ico K T, F j := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le _) hK]

lemma sum_abs_le {s : Finset ℕ} (hs : s ⊆ Finset.range T) {F : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ j ∈ s, |F j| ≤ C) : |∑ j ∈ s, F j| ≤ T * C := by
  calc _ ≤ ∑ j ∈ s, |F j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, C := Finset.sum_le_sum hF
    _ = s.card * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have : s.card ≤ T := by simpa using Finset.card_le_card hs
      gcongr

variable (hg : Good T K x n f Y l e g X β β₀ r η) (hs : Sizes T K X β r η) (hl : 0 ≤ l)
include hg hs hl

lemma Good.sum_linterm (hT : 0 < T) : |l / √d * ∑ j ∈ Finset.range T, linterm x n f l g j|
    ≤ l / √d * (T * ((2 + l) * X * β ^ 2 + X ^ 2 * β)) := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hg.b 0 hT)
  have hX := hs.X1
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ l / √d)]
  gcongr
  refine sum_abs_le subset_rfl (by positivity) fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  exact linterm_abs hl (hg.b j hj) (hg.α j hj) (hg.w j hj) (hg.t j hj) (hg.γ j hj)

lemma Good.sum_close (hT : 0 < T) (hK : 0 < K) :
    |l / √d * ∑ j ∈ Finset.range T, linterm x n f l g j
        - ⟪e, g⟫ ^ 2 * ∑ j ∈ Finset.Ico K T, gain x n f Y l e j|
      ≤ l / √d * (T * ((2 + l) * X * β₀ ^ 2 + X ^ 2 * β₀)
        + T * ((6 + 6 * l) * X * β * r + X ^ 2 * β + l * η * β ^ 2)) := by
  have hX := hs.X1
  have hKT := hs.KT
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hg.b 0 hT)
  have hβ₀ : 0 ≤ β₀ := (abs_nonneg _).trans (hg.b₀ 0 hK)
  have h1 : l / √d * ∑ j ∈ Finset.range T, linterm x n f l g j
        - ⟪e, g⟫ ^ 2 * ∑ j ∈ Finset.Ico K T, gain x n f Y l e j
      = l / √d * (∑ j ∈ Finset.range K, linterm x n f l g j
        + ∑ j ∈ Finset.Ico K T, (linterm x n f l g j - ⟪e, g⟫ ^ 2 * (⟪n j, scoreVecAt x f l e j⟫
          + l * (coef x f l e j ^ 2 * Y j / √2)))) := by
    simp only [gain]
    rw [split_range hs.KT, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [h1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ l / √d)]
  gcongr
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine sum_abs_le (Finset.range_subset_range.2 hs.KT) (by positivity) fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    exact linterm_abs hl (hg.b₀ j hj) (hg.α j (by omega)) (hg.w₀ j hj) (hg.t j (by omega))
      (hg.γ j (by omega))
  · have hr := hs.r0
    have hη := hs.η0
    refine sum_abs_le (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
      (by positivity) fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    have := linterm_close hl hX hs.η1 (hg.b j hj2) (hg.bu j hj2 hj1) hs.rβ (hg.α j hj2)
      (hg.w j hj2) (hg.wu j hj2 hj1) (hg.t j hj2) (hg.γ j hj2) (hg.Y j hj2 hj1)
    convert this using 2
    rw [linterm, scoreVecAt, inner_add_right, inner_smul_right, inner_smul_right]
    ring

omit hl in
lemma Good.sum_sq : ∑ j ∈ Finset.range T, hcoef x f l g j ^ 2 ≤ T * β ^ 2 := by
  have h := sum_abs_le (T := T) (s := Finset.range T) subset_rfl (F := fun j => hcoef x f l g j ^ 2)
    (C := β ^ 2) (sq_nonneg _) fun j hj => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg.b j (Finset.mem_range.1 hj)) 2
  exact (le_abs_self _).trans h

omit hl in
lemma Good.sum_cross (hT : 0 < T) :
    |∑ j ∈ Finset.range T, hcoef x f l g j * ⟪f (2 * j + 1), g⟫| ≤ T * (β * X) := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hg.b 0 hT)
  have hX := hs.X1
  refine sum_abs_le subset_rfl (by positivity) fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [abs_mul]
  exact mul_le_mul (hg.b j hj) (hg.γ j hj) (abs_nonneg _) hβ

omit hl in
lemma Good.sum_sq_close (hT : 0 < T) :
    |∑ j ∈ Finset.range T, hcoef x f l g j ^ 2
        - ⟪e, g⟫ ^ 2 * ∑ j ∈ Finset.Ico K T, coef x f l e j ^ 2|
      ≤ T * β₀ ^ 2 + T * (3 * β * r) := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hg.b 0 hT)
  have hr := hs.r0
  rw [split_range hs.KT, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine sum_abs_le (Finset.range_subset_range.2 hs.KT) (sq_nonneg _) fun j hj => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg.b₀ j (Finset.mem_range.1 hj)) 2
  · refine sum_abs_le (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
      (by positivity) fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    exact square_diff (hg.b j hj2) (hg.bu j hj2 hj1) hs.rβ

end Sums

/-- The sum of the conditional variances of the score. -/
noncomputable def budget (x f : ℕ → Vec d) (l : ℝ) (e : Vec d) (K T : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico K T, gainVar x f l e j

section Budget

variable {T K : ℕ} {x n f : ℕ → Vec d} (h : Track T x n f) {l : ℝ} (hl : 1 < l ^ 2) {e : Vec d}
  (he : resid f (2 * K) e = 0) (hKT : K ≤ T)
include h hl he hKT

lemma Track.budget_eq : budget x f l e K T = l ^ 2 / (2 * (l ^ 2 - 1) * d)
    * (‖active x f l e T‖ ^ 4 - ‖active x f l e K‖ ^ 4) := by
  rw [budget]
  induction T, hKT using Nat.le_induction with
  | base => simp
  | succ T hKT ih =>
    have h' : Track T x n f := ⟨h.of.mono (by omega), h.ox.mono (by omega),
      fun j hj => h.mx j (by omega), fun j hj => h.mn j (by omega), fun j hj => h.ln j (by omega)⟩
    rw [Finset.sum_Ico_succ_top hKT, ih h', h.gainVar_eq hl he hKT (by omega)]
    ring

lemma Track.sum_coef : (l ^ 2 - 1) * ∑ j ∈ Finset.Ico K T, coef x f l e j ^ 2
    = ‖active x f l e T‖ ^ 2 - ‖active x f l e K‖ ^ 2 := by
  induction T, hKT using Nat.le_induction with
  | base => simp
  | succ T hKT ih =>
    have h' : Track T x n f := ⟨h.of.mono (by omega), h.ox.mono (by omega),
      fun j hj => h.mx j (by omega), fun j hj => h.mn j (by omega), fun j hj => h.ln j (by omega)⟩
    rw [Finset.sum_Ico_succ_top hKT, mul_add, ih h', h.active_norm_succ he hKT (by omega)]
    ring

/-- The square of the energy of the queries is paid from the budget. -/
lemma Track.energy_le (hd : 0 < d) : l ^ 2 * (l ^ 2 - 1)
    * (∑ j ∈ Finset.Ico K T, coef x f l e j ^ 2) ^ 2 / (4 * d) ≤ budget x f l e K T / 2 := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := h.sum_coef hl he hKT
  rw [h.budget_eq hl he hKT]
  set U := ∑ j ∈ Finset.Ico K T, coef x f l e j ^ 2
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ‖active x f l e T‖ ^ 4 - ‖active x f l e K‖ ^ 4
      = (l ^ 2 - 1) * U * ((l ^ 2 - 1) * U + 2 * ‖active x f l e K‖ ^ 2) := by
    rw [h1]; ring
  have h3 : 0 < l ^ 2 - 1 := by linarith
  have h4 : l ^ 2 / (2 * (l ^ 2 - 1) * d) * (‖active x f l e T‖ ^ 4 - ‖active x f l e K‖ ^ 4) / 2
      = l ^ 2 * (l ^ 2 - 1) * U ^ 2 / (4 * d) + l ^ 2 * U * ‖active x f l e K‖ ^ 2 / (2 * d) := by
    rw [h2]; field_simp; ring
  rw [h4]
  have : 0 ≤ l ^ 2 * U * ‖active x f l e K‖ ^ 2 / (2 * d) := by positivity
  linarith

/-- The budget never exceeds that of the best sequence of queries. -/
lemma Track.budget_le (hd : 0 < d) (he1 : ‖e‖ = 1) :
    budget x f l e K T ≤ l ^ 2 / (2 * (l ^ 2 - 1) * d) * mseq (l ^ 2) T ^ 2 := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h3 : 0 < l ^ 2 - 1 := by linarith
  rw [h.budget_eq hl he hKT]
  have h1 := pow_le_pow_left₀ (sq_nonneg _) (h.active_le hl.le he1 le_rfl) 2
  have h2 : 0 ≤ ‖active x f l e K‖ ^ 4 := by positivity
  gcongr
  calc _ ≤ ‖active x f l e T‖ ^ 4 := by linarith
    _ = (‖active x f l e T‖ ^ 2) ^ 2 := by ring
    _ ≤ _ := h1

end Budget

end AdaptiveSpike
