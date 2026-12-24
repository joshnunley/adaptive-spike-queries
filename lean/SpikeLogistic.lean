import SpikeBase

/-! # The growth of the odds: comparison with an explicit iteration -/

set_option linter.unusedSectionVars false

namespace AdaptiveSpike

/-- One step of the growth of the odds. -/
noncomputable def grow (a z : ℝ) : ℝ := a * z / (1 + z)

/-- The iterates of `grow a`, started at `c`. -/
noncomputable def growN (a c : ℝ) (n : ℕ) : ℝ := a ^ n * c / (1 + c * ((a ^ n - 1) / (a - 1)))

section Map

variable {a : ℝ} (ha : 1 < a)
include ha

lemma geom_nonneg (n : ℕ) : 0 ≤ (a ^ n - 1) / (a - 1) :=
  div_nonneg (by linarith [one_le_pow₀ (n := n) ha.le]) (by linarith)

lemma growN_zero (c : ℝ) : growN a c 0 = c := by simp [growN]

lemma growN_den {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : 1 ≤ 1 + c * ((a ^ n - 1) / (a - 1)) := by
  have := mul_nonneg hc (geom_nonneg ha n)
  linarith

lemma growN_nonneg {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : 0 ≤ growN a c n := by
  have h1 := growN_den ha hc n
  have h2 : 0 < a ^ n := by positivity
  unfold growN; positivity

lemma growN_succ {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : grow a (growN a c n) = growN a c (n + 1) := by
  have h1 := growN_den ha hc n
  have h2 : 0 < a ^ n := by positivity
  have h3 : a - 1 ≠ 0 := by linarith
  have h4 : 1 + c * ((a ^ (n + 1) - 1) / (a - 1)) = 1 + c * ((a ^ n - 1) / (a - 1)) + a ^ n * c := by
    rw [pow_succ]; field_simp; ring
  rw [grow, growN, growN, h4]
  generalize 1 + c * ((a ^ n - 1) / (a - 1)) = D at *
  have h5 : 0 < D := by linarith
  have h6 : 0 < D + a ^ n * c := by positivity
  rw [pow_succ]
  field_simp

lemma growN_le {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : growN a c n ≤ a ^ n * c :=
  div_le_self (by positivity) (growN_den ha hc n)

lemma grow_lt {z : ℝ} (hz : 0 ≤ z) : grow a z ≤ a := by
  rw [grow, div_le_iff₀ (by linarith)]; nlinarith

lemma growN_cap {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) : growN a c n ≤ a := by
  cases n with
  | zero => rw [growN_zero ha]; linarith
  | succ n => rw [← growN_succ ha hc]; exact grow_lt ha (growN_nonneg ha hc n)

/-- `grow a` is increasing and `a`-Lipschitz. -/
lemma grow_diff {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : |grow a y - grow a z| ≤ a * |y - z| := by
  have h1 : grow a y - grow a z = a * (y - z) / ((1 + y) * (1 + z)) := by
    unfold grow; field_simp; ring
  rw [h1, abs_div, abs_mul, abs_of_pos (by linarith : 0 < a),
    abs_of_pos (by positivity : 0 < (1 + y) * (1 + z))]
  exact div_le_self (by positivity) (by nlinarith [mul_nonneg hy hz])

lemma grow_mono {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) : grow a y ≤ grow a z := by
  have h2 : 1 + z ≠ 0 := by linarith
  have h3 : 1 + y ≠ 0 := by linarith
  have h1 : grow a z - grow a y = a * (z - y) / ((1 + z) * (1 + y)) := by
    unfold grow; field_simp; ring
  have : 0 ≤ a * (z - y) / ((1 + z) * (1 + y)) := by
    have : 0 ≤ z - y := by linarith
    have : 0 ≤ z := by linarith
    positivity
  linarith

/-- The size of the accumulated error after `n` steps. -/
lemma err_succ {ε ω c : ℝ} (hε : 0 ≤ ε) (hω : 0 ≤ ω) (hc : 0 ≤ c) (n : ℕ) :
    (a + ε) * (n * (a + ε) ^ n * (ε * c + ω)) + ε * (a ^ n * c) + ω
      ≤ ((n + 1 : ℕ) : ℝ) * (a + ε) ^ (n + 1) * (ε * c + ω) := by
  have h1 : a ^ n ≤ (a + ε) ^ (n + 1) := by
    calc a ^ n ≤ (a + ε) ^ n := by gcongr; linarith
      _ ≤ (a + ε) ^ (n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : 1 ≤ (a + ε) ^ (n + 1) := one_le_pow₀ (by linarith)
  have h3 : ε * (a ^ n * c) ≤ (a + ε) ^ (n + 1) * (ε * c) := by
    calc _ = a ^ n * (ε * c) := by ring
      _ ≤ _ := by gcongr
  have h4 : ω ≤ (a + ε) ^ (n + 1) * ω := le_mul_of_one_le_left hω h2
  push_cast
  calc _ ≤ (a + ε) * (n * (a + ε) ^ n * (ε * c + ω)) + (a + ε) ^ (n + 1) * (ε * c)
        + (a + ε) ^ (n + 1) * ω := by linarith
    _ = _ := by ring

/-- Comparison from above with the exact iteration. -/
lemma compare_above {c : ℕ → ℝ} {ε ω : ℝ} {N : ℕ} (hε : 0 ≤ ε) (hω : 0 ≤ ω) (h0 : 0 ≤ c 0)
    (hc : ∀ j < N, 0 ≤ c j)
    (h : ∀ j < N, c (j + 1) ≤ grow a (c j) + ε * c j + ω) {j : ℕ} (hj : j ≤ N) :
    c j ≤ growN a (c 0) j + j * (a + ε) ^ j * (ε * c 0 + ω) := by
  induction j with
  | zero => simp [growN_zero ha]
  | succ j ih =>
    have ih := ih (by omega)
    have h1 := h j (by omega)
    have h2 := hc j (by omega)
    have h3 := growN_nonneg ha h0 j
    have h4 := growN_le ha h0 j
    have h5 := err_succ ha hε hω h0 j
    rw [← growN_succ ha h0]
    set E := (j : ℝ) * (a + ε) ^ j * (ε * c 0 + ω)
    have hE : 0 ≤ E := by positivity
    have h6 : grow a (c j) ≤ grow a (growN a (c 0) j) + a * E := by
      have h7 := grow_mono ha h2 ih
      have h8 := (abs_le.1 (grow_diff ha (by linarith : 0 ≤ growN a (c 0) j + E) h3)).2
      rw [add_sub_cancel_left, abs_of_nonneg hE] at h8
      linarith
    have h7 : ε * c j ≤ ε * (a ^ j * c 0) + ε * E := by
      rw [← mul_add]; gcongr; linarith
    calc _ ≤ grow a (growN a (c 0) j) + ((a + ε) * E + ε * (a ^ j * c 0) + ω) := by linarith
      _ ≤ _ := by linarith

/-- Two-sided comparison with the exact iteration. -/
lemma compare_both_sides {c : ℕ → ℝ} {ε ω : ℝ} {N : ℕ} (hε : 0 ≤ ε) (hω : 0 ≤ ω) (h0 : 0 ≤ c 0)
    (hc : ∀ j < N, 0 ≤ c j) (h : ∀ j < N, |c (j + 1) - grow a (c j)| ≤ ε * c j + ω) {j : ℕ}
    (hj : j ≤ N) : |c j - growN a (c 0) j| ≤ j * (a + ε) ^ j * (ε * c 0 + ω) := by
  induction j with
  | zero => simp [growN_zero ha]
  | succ j ih =>
    have ih := ih (by omega)
    have h1 := h j (by omega)
    have h2 := hc j (by omega)
    have h3 := growN_nonneg ha h0 j
    have h4 := growN_le ha h0 j
    have h5 := err_succ ha hε hω h0 j
    rw [← growN_succ ha h0]
    set E := (j : ℝ) * (a + ε) ^ j * (ε * c 0 + ω)
    have h6 : |grow a (c j) - grow a (growN a (c 0) j)| ≤ a * E :=
      (grow_diff ha h2 h3).trans (by gcongr)
    have h7 : ε * c j ≤ ε * (a ^ j * c 0) + ε * E := by
      rw [← mul_add]; gcongr; linarith [(abs_le.1 ih).2]
    calc _ = |(c (j + 1) - grow a (c j)) + (grow a (c j) - grow a (growN a (c 0) j))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ (a + ε) * E + ε * (a ^ j * c 0) + ω := by linarith
      _ ≤ _ := h5

end Map

/-- The recursion of the odds `z` of the observed space, of the squared projection `r` on the queries and
of the squared new query coefficients `s`. The relations between them are only assumed while the odds are at
most `M`. -/
structure Growth (a θ ω M : ℝ) (N : ℕ) (z r s : ℕ → ℝ) : Prop where
  z0 : ∀ j ≤ N, 0 ≤ z j
  r0 : ∀ j ≤ N, 0 ≤ r j
  s0 : ∀ j < N, 0 ≤ s j
  rs : ∀ j < N, r (j + 1) = r j + s j
  r1 : ∀ j ≤ N, r j ≤ 1
  rz : ∀ j ≤ N, z j ≤ M → r j ≤ z j / (1 + z j)
  step : ∀ j < N, z j ≤ M → |z (j + 1) - z j - a * s j| ≤ θ * (a * s j) + ω
  up : ∀ j < N, z j ≤ M → r j + s j ≤ z j / (1 + z j) + ω

namespace Growth

variable {a θ ω M : ℝ} {N : ℕ} {z r s : ℕ → ℝ}

/-- The amplitude that grows exactly in the linear regime. -/
noncomputable def amp (a : ℝ) (z r : ℕ → ℝ) (j : ℕ) : ℝ := a / (a - 1) * (z j - r j)

/-- The absolute difference between the odds and the amplitude. -/
noncomputable def gap (a ω : ℝ) (N : ℕ) (z r : ℕ → ℝ) : ℝ := (|z 0 - a * r 0| + N * ω) / (a - 1)

/-- The relative difference between the odds and the amplitude. -/
noncomputable def relGap (a θ : ℝ) : ℝ := θ * a / (a - 1)

/-- The relative error in one step. -/
noncomputable def relE (a θ M κ : ℝ) : ℝ := a * (8 * κ + 6 * relGap a θ * (2 * M + 1)) + a * θ

/-- The absolute error in one step. -/
noncomputable def absE (a θ ω κ : ℝ) : ℝ := 4 * a * κ ^ 2 + a * ω + a / (a - 1) * (1 + a * θ) * ω

lemma frac_le {y : ℝ} (hy : 0 ≤ y) : y / (1 + y) ≤ y := div_le_self hy (by linarith)

lemma frac_eq {y : ℝ} (hy : 0 ≤ y) : y / (1 + y) = y - y ^ 2 / (1 + y) := by
  have : (1 + y) ≠ 0 := by linarith
  field_simp; ring

lemma square_gap {c y κ ϑ : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) (hyM : y ≤ M) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hϑ : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1 / 2) (h : |c - y| ≤ κ + ϑ * y) :
    |c ^ 2 / (1 + c) - y ^ 2 / (1 + y)| ≤ 4 * κ ^ 2 + (8 * κ + 6 * ϑ * (2 * M + 1)) * c := by
  have hcy : 0 ≤ c * y := mul_nonneg hc hy
  have hϑy : ϑ * y ≤ 1 / 2 * y := by gcongr
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h3 : y ≤ 2 * c + 2 * κ := by linarith
  have h4 : c ≤ 2 * M + 1 := by linarith
  have h5 : |c - y| ≤ 2 * κ + 2 * ϑ * c := by
    have h6 : ϑ * y ≤ ϑ * (2 * c + 2 * κ) := by gcongr
    have h7 : ϑ * κ ≤ 1 / 2 * κ := by gcongr
    linarith
  have h6 : c ^ 2 / (1 + c) - y ^ 2 / (1 + y)
      = (c - y) * ((c + y + c * y) / ((1 + c) * (1 + y))) := by field_simp; ring
  have h7 : (c + y + c * y) / ((1 + c) * (1 + y)) ≤ 3 * c + 2 * κ := by
    have h8 : (c + y + c * y) / ((1 + c) * (1 + y)) ≤ c + y := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hc hcy, mul_nonneg hy hcy, sq_nonneg c, sq_nonneg y]
    linarith
  rw [h6, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (c + y + c * y) / ((1 + c) * (1 + y)))]
  have h9 : ϑ * κ * c ≤ 1 / 2 * κ * c := by gcongr
  have h10 : ϑ * c * c ≤ ϑ * c * (2 * M + 1) := by gcongr
  calc _ ≤ (2 * κ + 2 * ϑ * c) * (3 * c + 2 * κ) := by gcongr
    _ = 4 * κ ^ 2 + 6 * κ * c + 4 * (ϑ * κ * c) + 6 * (ϑ * c * c) := by ring
    _ ≤ 4 * κ ^ 2 + 6 * κ * c + 4 * (1 / 2 * κ * c) + 6 * (ϑ * c * (2 * M + 1)) := by gcongr
    _ = _ := by ring

variable (h : Growth a θ ω M N z r s) (ha : 1 < a) (hθ : 0 ≤ θ) (hω : 0 ≤ ω)
include h ha hθ hω

lemma amp_nonneg {j : ℕ} (hj : j ≤ N) (hM : z j ≤ M) : 0 ≤ amp a z r j := by
  have h1 := h.rz j hj hM
  have h2 := frac_le (h.z0 j hj)
  have h3 : 0 < a - 1 := by linarith
  have h4 : 0 ≤ z j - r j := by linarith
  unfold amp; positivity

lemma gap_nonneg : 0 ≤ gap a ω N z r := by
  have h3 : 0 < a - 1 := by linarith
  unfold gap; positivity

lemma relGap_nonneg : 0 ≤ relGap a θ := by
  have h3 : 0 < a - 1 := by linarith
  have h4 : 0 < a := by linarith
  unfold relGap; positivity

lemma amp_sub (j : ℕ) : amp a z r j - z j = (z j - a * r j) / (a - 1) := by
  have h3 : a - 1 ≠ 0 := by linarith
  unfold amp; field_simp; ring

/-- The odds and the amplitude stay close. -/
lemma gap_le {j : ℕ} (hj : j ≤ N) (hM : ∀ i < j, z i ≤ M) :
    |amp a z r j - z j| ≤ gap a ω N z r + relGap a θ * r j := by
  have h3 : 0 < a - 1 := by linarith
  have h1 : |z j - a * r j| ≤ |z 0 - a * r 0| + θ * a * (r j - r 0) + j * ω := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ih := ih (by omega) fun i hi => hM i (by omega)
      have h4 := h.step j (by omega) (hM j (by omega))
      rw [h.rs j (by omega)]
      calc |z (j + 1) - a * (r j + s j)| = |(z (j + 1) - z j - a * s j) + (z j - a * r j)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by push_cast; linarith
  have h2 : θ * a * (r j - r 0) ≤ θ * a * r j := by
    have := h.r0 0 (by omega)
    gcongr
    linarith
  have h5 : (j : ℝ) * ω ≤ N * ω := by gcongr
  rw [h.amp_sub ha hθ hω, abs_div, abs_of_pos h3, gap, relGap, div_mul_eq_mul_div, ← add_div]
  gcongr
  linarith

lemma gap_one {j : ℕ} (hj : j ≤ N) (hM : ∀ i < j, z i ≤ M) :
    |amp a z r j - z j| ≤ gap a ω N z r + relGap a θ := by
  have h1 := h.gap_le ha hθ hω hj hM
  have h2 := mul_le_of_le_one_right (h.relGap_nonneg ha hθ hω) (h.r1 j hj)
  linarith

lemma gap_rel {j : ℕ} (hj : j ≤ N) (hM : ∀ i ≤ j, z i ≤ M) :
    |amp a z r j - z j| ≤ gap a ω N z r + relGap a θ * z j := by
  have h1 := h.gap_le ha hθ hω hj fun i hi => hM i hi.le
  have h2 := (h.rz j hj (hM j le_rfl)).trans (frac_le (h.z0 j hj))
  have h3 := mul_le_mul_of_nonneg_left h2 (h.relGap_nonneg ha hθ hω)
  linarith

lemma amp_succ {j : ℕ} (hj : j < N) (hM : z j ≤ M) :
    |amp a z r (j + 1) - amp a z r j - a * s j| ≤ a / (a - 1) * (θ * (a * s j) + ω) := by
  have h3 : 0 < a - 1 := by linarith
  have h1 : amp a z r (j + 1) - amp a z r j - a * s j
      = a / (a - 1) * (z (j + 1) - z j - a * s j) := by
    unfold amp; rw [h.rs j hj]; field_simp; ring
  rw [h1, abs_mul, abs_of_pos (by positivity)]
  gcongr
  exact h.step j hj hM

lemma size_s {j : ℕ} (hj : j < N) (hM : z j ≤ M) : a * s j ≤ (a - 1) * amp a z r j + a * ω := by
  have h3 : a - 1 ≠ 0 := by linarith
  have h1 := h.up j hj hM
  have h2 := frac_le (h.z0 j hj.le)
  have h4 : (a - 1) * amp a z r j = a * (z j - r j) := by unfold amp; field_simp
  rw [h4]
  nlinarith

lemma grow_amp {j : ℕ} (hj : j < N) (hM : z j ≤ M) :
     grow a (amp a z r j) = amp a z r j + a * (z j / (1 + z j) - r j)
    + a * (z j ^ 2 / (1 + z j) - amp a z r j ^ 2 / (1 + amp a z r j)) := by
  have h3 : a - 1 ≠ 0 := by linarith
  have hc := h.amp_nonneg ha hθ hω hj.le hM
  have h4 : z j - r j = (a - 1) / a * amp a z r j := by unfold amp; field_simp
  have h5 := frac_eq (h.z0 j hj.le)
  have h6 : grow a (amp a z r j) = a * (amp a z r j - amp a z r j ^ 2 / (1 + amp a z r j)) := by
    rw [grow, ← frac_eq hc]; ring
  have h7 : a * ((a - 1) / a * amp a z r j) = (a - 1) * amp a z r j := by field_simp
  rw [h6, h5]
  have h8 : a * (z j - z j ^ 2 / (1 + z j) - r j)
      = (a - 1) * amp a z r j - a * (z j ^ 2 / (1 + z j)) := by rw [← h7, ← h4]; ring
  rw [h8]; ring

lemma error_step {j : ℕ} (hj : j < N) (hM : z j ≤ M) {κ : ℝ} :
    a * (4 * κ ^ 2 + (8 * κ + 6 * relGap a θ * (2 * M + 1)) * amp a z r j) + a * ω
        + a / (a - 1) * (θ * (a * s j) + ω) ≤ relE a θ M κ * amp a z r j + absE a θ ω κ := by
  have h3 : 0 < a - 1 := by linarith
  have h1 := h.size_s ha hθ hω hj hM
  have h2 : a / (a - 1) * (θ * (a * s j) + ω)
      ≤ a / (a - 1) * (θ * ((a - 1) * amp a z r j + a * ω) + ω) := by gcongr
  have h4 : a / (a - 1) * (θ * ((a - 1) * amp a z r j + a * ω) + ω)
      = a * θ * amp a z r j + a / (a - 1) * (1 + a * θ) * ω := by field_simp; ring
  rw [relE, absE]
  linarith

/-- One step of the amplitude, from above. -/
lemma amp_above (hκ1 : gap a ω N z r ≤ 1) (hϑ : relGap a θ ≤ 1 / 2) {j : ℕ} (hj : j < N)
    (hM : ∀ i ≤ j, z i ≤ M) :
    amp a z r (j + 1) ≤ grow a (amp a z r j) + relE a θ M (gap a ω N z r) * amp a z r j
      + absE a θ ω (gap a ω N z r) := by
  have hκ := h.gap_nonneg ha hθ hω
  have h1 := (abs_le.1 (h.amp_succ ha hθ hω hj (hM j le_rfl))).2
  have h2 := h.gap_rel ha hθ hω hj.le hM
  have h3 := (abs_le.1 (square_gap (h.amp_nonneg ha hθ hω hj.le (hM j le_rfl)) (h.z0 j hj.le)
    (hM j le_rfl) hκ hκ1 (h.relGap_nonneg ha hθ hω) hϑ h2)).2
  have h4 := h.error_step ha hθ hω hj (hM j le_rfl) (κ := gap a ω N z r)
  have h5 := h.up j hj (hM j le_rfl)
  have ha0 : 0 < a := by linarith
  rw [h.grow_amp ha hθ hω hj (hM j le_rfl)]
  have h6 : a * s j ≤ a * (z j / (1 + z j) - r j) + a * ω := by nlinarith
  have h7 : a * (amp a z r j ^ 2 / (1 + amp a z r j) - z j ^ 2 / (1 + z j))
      ≤ a * (4 * gap a ω N z r ^ 2
        + (8 * gap a ω N z r + 6 * relGap a θ * (2 * M + 1)) * amp a z r j) := by gcongr
  linarith

/-- One step of the amplitude on both sides, when the query is contained in the observed space. -/
lemma amp_both (hκ1 : gap a ω N z r ≤ 1) (hϑ : relGap a θ ≤ 1 / 2)
    (hs : ∀ j < N, z j ≤ M → r j + s j = z j / (1 + z j)) {j : ℕ} (hj : j < N)
    (hM : ∀ i ≤ j, z i ≤ M) :
    |amp a z r (j + 1) - grow a (amp a z r j)| ≤ relE a θ M (gap a ω N z r) * amp a z r j
      + absE a θ ω (gap a ω N z r) := by
  have hκ := h.gap_nonneg ha hθ hω
  have h1 := h.amp_succ ha hθ hω hj (hM j le_rfl)
  have h2 := h.gap_rel ha hθ hω hj.le hM
  have h3 := square_gap (h.amp_nonneg ha hθ hω hj.le (hM j le_rfl)) (h.z0 j hj.le)
    (hM j le_rfl) hκ hκ1 (h.relGap_nonneg ha hθ hω) hϑ h2
  have h4 := h.error_step ha hθ hω hj (hM j le_rfl) (κ := gap a ω N z r)
  have ha0 : 0 < a := by linarith
  have h5 : 0 ≤ a * ω := by positivity
  rw [h.grow_amp ha hθ hω hj (hM j le_rfl), ← hs j hj (hM j le_rfl)]
  have h6 : amp a z r (j + 1) - (amp a z r j + a * (r j + s j - r j)
      + a * (z j ^ 2 / (1 + z j) - amp a z r j ^ 2 / (1 + amp a z r j)))
      = (amp a z r (j + 1) - amp a z r j - a * s j)
        + a * (amp a z r j ^ 2 / (1 + amp a z r j) - z j ^ 2 / (1 + z j)) := by ring
  rw [h6]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos ha0]
  have h7 : a * |amp a z r j ^ 2 / (1 + amp a z r j) - z j ^ 2 / (1 + z j)|
      ≤ a * (4 * gap a ω N z r ^ 2
        + (8 * gap a ω N z r + 6 * relGap a θ * (2 * M + 1)) * amp a z r j) := by gcongr
  linarith

/-- The total error. -/
noncomputable def totalE (a θ ω M : ℝ) (N : ℕ) (z r : ℕ → ℝ) : ℝ :=
  N * (a + relE a θ M (gap a ω N z r)) ^ N
    * (relE a θ M (gap a ω N z r) * amp a z r 0 + absE a θ ω (gap a ω N z r))

lemma relE_nonneg (hM : 0 ≤ M) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ relE a θ M κ := by
  have : 0 < a := by linarith
  have := h.relGap_nonneg ha hθ hω
  unfold relE; positivity

lemma absE_nonneg {κ : ℝ} : 0 ≤ absE a θ ω κ := by
  have : 0 < a := by linarith
  have : 0 < a - 1 := by linarith
  unfold absE; positivity

lemma partial_le (hM0 : 0 ≤ M) (hM : z 0 ≤ M) {j : ℕ} (hj : j ≤ N) : j * (a + relE a θ M (gap a ω N z r)) ^ j
    * (relE a θ M (gap a ω N z r) * amp a z r 0 + absE a θ ω (gap a ω N z r))
      ≤ totalE a θ ω M N z r := by
  have h1 := h.relE_nonneg ha hθ hω hM0 (h.gap_nonneg ha hθ hω)
  have h2 := h.absE_nonneg ha hθ hω (κ := gap a ω N z r)
  have h3 := h.amp_nonneg ha hθ hω (Nat.zero_le N) hM
  unfold totalE
  have h4 : (a + relE a θ M (gap a ω N z r)) ^ j ≤ (a + relE a θ M (gap a ω N z r)) ^ N :=
    pow_le_pow_right₀ (by linarith) hj
  gcongr

lemma start_le (hc : amp a z r 0 ≤ 1) (hκ : gap a ω N z r ≤ 1) (hϑ : relGap a θ ≤ 1 / 2)
    (hM : a + 3 ≤ M) : z 0 ≤ M := by
  have h1 := h.gap_one ha hθ hω (Nat.zero_le N) fun i hi => by omega
  linarith [(abs_le.1 h1).1]

/-- The odds never reach the cutoff. -/
lemma below (hc : amp a z r 0 ≤ 1) (hκ : gap a ω N z r ≤ 1) (hϑ : relGap a θ ≤ 1 / 2)
    (hE : totalE a θ ω M N z r ≤ 1)
    (hM : a + 3 ≤ M) {j : ℕ} (hj : j ≤ N) : z j ≤ M := by
  have hM0 : 0 ≤ M := by linarith
  have hz0 := h.start_le ha hθ hω hc hκ hϑ hM
  have h0 := h.amp_nonneg ha hθ hω (Nat.zero_le N) hz0
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hz : ∀ i < j, z i ≤ M := fun i hi => ih i hi (by omega)
    have h1 := h.gap_one ha hθ hω hj hz
    have h2 := compare_above ha (c := amp a z r) (N := j)
      (h.relE_nonneg ha hθ hω hM0 (h.gap_nonneg ha hθ hω)) (h.absE_nonneg ha hθ hω)
      h0 (fun i hi => h.amp_nonneg ha hθ hω (by omega) (hz i hi))
      (fun i hi => h.amp_above ha hθ hω hκ hϑ (by omega) fun k hk => hz k (by omega)) le_rfl
    have h3 := h.partial_le ha hθ hω hM0 hz0 hj
    have h4 := growN_cap ha h0 hc j
    linarith [(abs_le.1 h1).1]

/-- **Upper comparison** of the odds with the explicit iteration. -/
theorem above (hc : amp a z r 0 ≤ 1) (hκ : gap a ω N z r ≤ 1) (hϑ : relGap a θ ≤ 1 / 2)
    (hE : totalE a θ ω M N z r ≤ 1)
    (hM : a + 3 ≤ M) : z N ≤ growN a (amp a z r 0) N + totalE a θ ω M N z r + gap a ω N z r + relGap a θ := by
  have hz : ∀ i ≤ N, z i ≤ M := fun i hi => h.below ha hθ hω hc hκ hϑ hE hM hi
  have hM0 : 0 ≤ M := by linarith
  have hz0 := hz 0 (Nat.zero_le N)
  have h0 := h.amp_nonneg ha hθ hω (Nat.zero_le N) hz0
  have h1 := h.gap_one ha hθ hω le_rfl fun i hi => hz i hi.le
  have h2 := compare_above ha (c := amp a z r) (N := N)
    (h.relE_nonneg ha hθ hω hM0 (h.gap_nonneg ha hθ hω)) (h.absE_nonneg ha hθ hω)
    h0 (fun i hi => h.amp_nonneg ha hθ hω hi.le (hz i hi.le))
    (fun i hi => h.amp_above ha hθ hω hκ hϑ hi fun k hk => hz k (by omega)) le_rfl
  have h3 := h.partial_le ha hθ hω hM0 hz0 le_rfl
  linarith [(abs_le.1 h1).1]

/-- **Two-sided comparison**, when all queries are contained in the observed space. -/
theorem both (hs : ∀ j < N, z j ≤ M → r j + s j = z j / (1 + z j))
    (hc : amp a z r 0 ≤ 1) (hκ : gap a ω N z r ≤ 1) (hϑ : relGap a θ ≤ 1 / 2)
    (hE : totalE a θ ω M N z r ≤ 1) (hM : a + 3 ≤ M) :
    |z N - growN a (amp a z r 0) N| ≤ totalE a θ ω M N z r + gap a ω N z r + relGap a θ := by
  have hz : ∀ i ≤ N, z i ≤ M := fun i hi => h.below ha hθ hω hc hκ hϑ hE hM hi
  have hM0 : 0 ≤ M := by linarith
  have hz0 := hz 0 (Nat.zero_le N)
  have h0 := h.amp_nonneg ha hθ hω (Nat.zero_le N) hz0
  have h1 := h.gap_one ha hθ hω le_rfl fun i hi => hz i hi.le
  have h2 := compare_both_sides ha (c := amp a z r) (N := N)
    (h.relE_nonneg ha hθ hω hM0 (h.gap_nonneg ha hθ hω)) (h.absE_nonneg ha hθ hω)
    h0 (fun i hi => h.amp_nonneg ha hθ hω hi.le (hz i hi.le))
    (fun i hi => h.amp_both ha hθ hω hκ hϑ hs hi fun k hk => hz k (by omega)) le_rfl
  have h3 := h.partial_le ha hθ hω hM0 hz0 le_rfl
  calc |z N - growN a (amp a z r 0) N|
      = |(amp a z r N - growN a (amp a z r 0) N) - (amp a z r N - z N)| := by ring_nf
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith

end Growth

end AdaptiveSpike
