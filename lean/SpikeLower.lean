import SpikeReach

/-! # Theorem 2, an estimate that attains the bound for the tail -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The last date at which the budget is at most `d ^ (1 / 400)`. The estimate stops there. -/
noncomputable def cut (l : ℝ) (d : ℕ) : ℕ :=
  Classical.epsilon fun n : ℕ => (l ^ 2) ^ n ≤ scale d * d ∧ scale d * d < (l ^ 2) ^ (n + 1)

lemma cut_spec {l : ℝ} (hl : 1 < l ^ 2) (hd : 1 ≤ scale d * d) :
    (l ^ 2) ^ cut l d ≤ scale d * d ∧ scale d * d < (l ^ 2) ^ (cut l d + 1) :=
  Classical.epsilon_spec (p := fun n : ℕ => (l ^ 2) ^ n ≤ scale d * d ∧ scale d * d < (l ^ 2) ^ (n + 1))
    (exists_nat_pow_near hd hl)

/-- The threshold of a normal variable may be moved by a constant factor. -/
lemma shell_factor {ε : ℝ} (hε : 0 < ε) : ∃ κ : ℝ, 1 / 2 ≤ κ ∧ κ < 1 ∧ ∀ s : ℝ, 0 ≤ s →
    gaussianReal 0 1 {g | κ * s < |g|} ≤ gaussianReal 0 1 {g | s < |g|} + ENNReal.ofReal ε := by
  obtain ⟨X, hX1, hX⟩ : ∃ X : ℝ, 1 ≤ X ∧ 16 / X ^ 2 ≤ ε / 2 := by
    refine ⟨32 / ε + 1, by linarith [show 0 < 32 / ε by positivity], ?_⟩
    have h1 : 0 < 32 / ε := by positivity
    rw [div_le_iff₀ (by positivity)]
    calc (16 : ℝ) = ε / 2 * (32 / ε) := by field_simp; norm_num
      _ ≤ ε / 2 * (32 / ε + 1) ^ 2 := by gcongr; nlinarith
  have h0 : 0 < min (1 / 2) (ε / (8 * X)) := lt_min (by norm_num) (by positivity)
  have h1 : 4 * (1 - (1 - min (1 / 2) (ε / (8 * X)))) * X ≤ ε / 2 := by
    calc 4 * (1 - (1 - min (1 / 2) (ε / (8 * X)))) * X = 4 * min (1 / 2) (ε / (8 * X)) * X := by ring
      _ ≤ 4 * (ε / (8 * X)) * X := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  have h2 : 1 / 2 ≤ 1 - min (1 / 2) (ε / (8 * X)) := by linarith [min_le_left (1 / 2) (ε / (8 * X))]
  refine ⟨1 - min (1 / 2) (ε / (8 * X)), h2, by linarith, fun s hs => ?_⟩
  refine (gauss_shell h2 (by linarith) (show 0 < X by linarith) hs).trans (add_le_add le_rfl ?_)
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma root_exists {a : ℝ} (ha : 1 < a) : ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ 2000 = a := by
  refine ⟨a ^ (1 / 2000 : ℝ), Real.one_lt_rpow ha (by norm_num), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  norm_num

/-- The numbers of the good event at horizons near the critical one. -/
lemma fwin_exists {l : ℝ} (hl : 1 < l) : ∃ ρ : ℝ, 1 < ρ ∧ ρ < l ∧ ∃ Y : ℝ, 10 ≤ Y ∧ ∀ d : ℕ, Y ≤ scale d → ∀ T : ℕ,
    (l ^ 2) ^ T ≤ scale d * d → (d : ℝ) ≤ scale d * (l ^ 2) ^ T → FWin l ρ (scale d) d T := by
  have hl2 : 1 < l ^ 2 := by nlinarith
  have hl0 : 0 < l := by linarith
  have hl1 : 0 < l - 1 := by linarith
  obtain ⟨ρ, h1, h2⟩ := root_exists hl2
  obtain ⟨Y, hY1, hY⟩ := horizon_short_long hl2
  refine ⟨ρ, h1, ?_, Y + 10 + l + l ^ 2 + 1 / (l - 1), ?_, fun d hd T up low => ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2000 hl0.le ?_
    rw [h2]; exact pow_lt_pow_right₀ hl (by norm_num)
  · have : 0 < 1 / (l - 1) := by positivity
    have : 0 < l ^ 2 := by positivity
    linarith
  have n1 : 0 < 1 / (l - 1) := by positivity
  have n2 : 0 < l ^ 2 := by positivity
  set y := scale d with hy
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hdy : (d : ℝ) = y ^ 400 := (scale_pow d).symm
  refine ⟨hy, hl, by linarith, by linarith, by linarith, ?_, up, low, h1.le, ?_⟩
  · have h3 := hY y (by linarith) (T + 1) (by
      rw [pow_succ]
      calc _ ≤ y * d * y := by gcongr; linarith
        _ = y ^ 402 := by rw [hdy]; ring
        _ ≤ y ^ 404 := pow_le_pow_right₀ hy1 (by norm_num))
    push_cast at h3; exact h3
  · refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hy0.le ?_
    calc (ρ ^ (2 * T)) ^ 1000 = (ρ ^ 2000) ^ T := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ = (l ^ 2) ^ T := by rw [h2]
      _ ≤ y * d := up
      _ = y ^ 401 := by rw [hdy]; ring
      _ ≤ y ^ 1000 := pow_le_pow_right₀ hy1 (by norm_num)

/-- The bound at a horizon near the critical one. -/
lemma FWin.reach {l ρ y : ℝ} {T : ℕ} (h : FWin l ρ y d T) (hd : 0 < d) {v : Vec d} (hv : ‖v‖ = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : goeFlat d {W | ¬ Bounded ρ W} ≤ ENNReal.ofReal β)
    {η κ ε : ℝ} (hη : 0 < η) (hηR : η < top l) (hκ : 0 < κ) (hκy : κ * (1 + 1 / y) ≤ 1 - 1 / y)
    (hη' : η + 1 / y < wval (top l) (lev (top l) η / κ))
    (hs : ∀ s : ℝ, 0 ≤ s → gaussianReal 0 1 {g | κ * s < |g|}
      ≤ gaussianReal 0 1 {g | s < |g|} + ENNReal.ofReal ε) :
    capProb (top l) ((l ^ 2) ^ T / d) η
      ≤ coreExceed l T v η + ENNReal.ofReal (2 * β + 1000 / y) + ENNReal.ofReal ε := by
  have hl0 : 0 < l := by linarith [h.l1]
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hB : 0 < (l ^ 2) ^ T / d := by positivity
  have hL := lev_pos hη hηR
  rw [capProb_eq hη hηR hB.le]
  simp only [level_abs hL hB]
  set r := √(lev (top l) η / ((l ^ 2) ^ T / d)) with hr
  have h1 : r = κ * (r / κ) := by field_simp
  rw [h1]
  refine (hs (r / κ) (by positivity)).trans (add_le_add ?_ le_rfl)
  refine h.attain hd hv hβ0 hβ (by positivity) hη hηR hκ hκy ?_ hη'
  rw [div_pow, hr, Real.sq_sqrt (by positivity)]
  field_simp

/-- The linear estimate exceeds every level with almost the largest probability. -/
theorem core_lower {l η ε : ℝ} (hl : 1 < l) (hη : 0 < η) (hηR : η < top l) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, 0 < d → ∀ T, ∀ v : Vec d, ‖v‖ = 1 →
      capProb (top l) ((l ^ 2) ^ T / d) η ≤ coreExceed l (min T (cut l d)) v η + ENNReal.ofReal ε := by
  have hl2 : 1 < l ^ 2 := by nlinarith
  have hl0 : 0 < l := by linarith
  have hR : 0 < top l := by linarith
  have hε8 : 0 < ε / 8 := by positivity
  have hL := lev_pos hη hηR
  obtain ⟨ρ, hρ, -, Y, hY10, hY⟩ := fwin_exists hl
  obtain ⟨κ, hκ, hκ1, hκs⟩ := shell_factor hε8
  have hκ0 : 0 < κ := by linarith
  obtain ⟨H, hH1, hH⟩ := capProb_large hη hηR hε8
  obtain ⟨b, hb0, hb1, hb⟩ := capProb_small hη hηR hε
  obtain ⟨D₁, hD₁⟩ := goe_norm hρ hε8
  have hgap : η < wval (top l) (lev (top l) η / κ) := by
    rw [lt_wval hη hηR (by positivity), lt_div_iff₀ hκ0]
    nlinarith
  set δ := wval (top l) (lev (top l) η / κ) - η with hδ
  have hδ0 : 0 < δ := by linarith
  have hκ2 : 0 < 1 - κ := by linarith
  obtain ⟨D₂, hD₂⟩ := scale_large (Y + 2 / (1 - κ) + 2 / δ + 8000 / ε + 1 / b + H * l ^ 2)
  have n1 : 0 < 2 / (1 - κ) := by positivity
  have n2 : 0 < 2 / δ := by positivity
  have n3 : 0 < 8000 / ε := by positivity
  have n4 : 0 < 1 / b := by positivity
  have n5 : 0 < H * l ^ 2 := by positivity
  refine ⟨max D₁ D₂, fun d hd hd0 T v hv => ?_⟩
  have hyN := hD₂ d ((le_max_right _ _).trans hd)
  have hβ := hD₁ d ((le_max_left _ _).trans hd)
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  set y := scale d with hy
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  obtain ⟨c1, c2⟩ := cut_spec (d := d) hl2 (by rw [← hy]; nlinarith)
  rw [← hy] at c1 c2
  by_cases hB : (l ^ 2) ^ T / d ≤ b
  · exact (capProb_mono hR (by positivity) hB le_rfl).trans (hb.trans le_add_self)
  have hB := not_le.1 hB
  rw [lt_div_iff₀ hdr] at hB
  have hby : 1 ≤ b * y := by
    have h1 : 1 / b ≤ y := by linarith
    rwa [div_le_iff₀ hb0, mul_comm] at h1
  set T₁ := min T (cut l d) with hT₁
  have up : (l ^ 2) ^ T₁ ≤ y * d := (pow_le_pow_right₀ hl2.le (min_le_right _ _)).trans c1
  have hHy : H * d ≤ (l ^ 2) ^ cut l d := by
    have h1 : l ^ 2 * (H * d) ≤ l ^ 2 * (l ^ 2) ^ cut l d := by
      rw [← pow_succ']
      refine le_trans ?_ c2.le
      calc _ = H * l ^ 2 * d := by ring
        _ ≤ y * d := by gcongr; linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have low : (d : ℝ) ≤ y * (l ^ 2) ^ T₁ := by
    rcases min_choice T (cut l d) with h | h
    · rw [hT₁, h]
      calc (d : ℝ) = 1 * d := (one_mul _).symm
        _ ≤ b * y * d := by gcongr
        _ = y * (b * d) := by ring
        _ ≤ _ := by gcongr
    · rw [hT₁, h]
      calc (d : ℝ) = 1 * (1 * d) := by ring
        _ ≤ y * (H * d) := by gcongr
        _ ≤ _ := by gcongr
  have hw := hY d (by linarith) T₁ up low
  have hκy : κ * (1 + 1 / y) ≤ 1 - 1 / y := by
    have h1 : 2 / (1 - κ) ≤ y := by linarith
    rw [div_le_iff₀ hκ2] at h1
    have h2 : 2 * (1 / y) ≤ 1 - κ := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hy0]; linarith
    have h3 : κ * (1 / y) ≤ 1 * (1 / y) := by gcongr
    linarith
  have hη' : η + 1 / y < wval (top l) (lev (top l) η / κ) := by
    have h1 : 2 / δ ≤ y := by linarith
    rw [div_le_iff₀ hδ0] at h1
    have h2 : 1 / y < δ := by rw [div_lt_iff₀ hy0]; linarith
    linarith
  have key := hw.reach hd0 hv hε8.le hβ hη hηR hκ0 hκy hη' hκs
  have h1000 : 1000 / y ≤ ε / 8 := by
    have h1 : 8000 / ε ≤ y := by linarith
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ hy0]; linarith
  have h3 : ENNReal.ofReal (2 * (ε / 8) + 1000 / y) + ENNReal.ofReal (ε / 8) ≤ ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h4 : capProb (top l) ((l ^ 2) ^ T / d) η
      ≤ capProb (top l) ((l ^ 2) ^ T₁ / d) η + ENNReal.ofReal (ε / 8) := by
    rcases min_choice T (cut l d) with h | h
    · rw [hT₁, h]; exact le_self_add
    · rw [hT₁, h]
      exact prob_le_one.trans (hH _ (by rw [ge_iff_le, le_div_iff₀ hdr]; exact hHy))
  refine h4.trans ((add_le_add key le_rfl).trans ?_)
  rw [add_assoc (coreExceed l T₁ v η), add_assoc (coreExceed l T₁ v η)]
  refine add_le_add le_rfl ((add_le_add h3 le_rfl).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Theorem 2, the bound for the tail is attained.** One linear estimate, the normalized sum of
`l ^ j` times the Chebyshev iterates `j ≤ min T (cut l d)` of the matrix from a uniform start, exceeds
every level `η` below the highest overlap with at least the probability that `W_T` exceeds `η`, minus `ε`.
This holds for every fixed spike and uniformly over all horizons. -/
theorem exceed_lower {l η ε : ℝ} (hl : 1 < l) (hη : 0 < η) (hηR : η < top l) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ hd : 0 < d, ∀ T, ∀ v : Vec d, ‖v‖ = 1 →
      capProb (top l) ((l ^ 2) ^ T / d) η
        ≤ (chebEst hd l (min T (cut l d))).exceed T l v η + ENNReal.ofReal ε := by
  obtain ⟨D, h⟩ := core_lower hl hη hηR hε
  exact ⟨D, fun d hd hd0 T v hv => (h d hd hd0 T v hv).trans
    (add_le_add (coreExceed_le hd0 l (min_le_left _ _) v hη) le_rfl)⟩

end AdaptiveSpike
