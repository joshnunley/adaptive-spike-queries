import SpikeEstimate

/-! # Theorem 2, upper bound for the probability of a large overlap, uniformly over all horizons -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

lemma horizon_short_long {a : ℝ} (ha : 1 < a) : ∃ Y : ℝ, 1 ≤ Y ∧ ∀ y ≥ Y, ∀ T : ℕ,
    a ^ T ≤ y ^ 404 → (T : ℝ) ≤ y := by
  have h1 : 1 < √a := by rw [Real.lt_sqrt (by norm_num)]; simpa using ha
  obtain ⟨Y, hY1, hY⟩ := horizon_short h1
  refine ⟨Y, hY1, fun y hy T hT => hY y hy _ le_rfl T ?_⟩
  have hy0 : 0 ≤ y := by linarith
  have h2 : (√a ^ T) ^ 2 ≤ (y ^ 202) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm T 2, pow_mul, Real.sq_sqrt (by linarith)]
    exact hT
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (pow_nonneg hy0 _))

/-- For a large budget the limiting overlap exceeds `η` almost surely. -/
lemma capProb_large {R η ε : ℝ} (hη : 0 < η) (hηR : η < R) (hε : 0 < ε) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ B ≥ H, 1 ≤ capProb R B η + ENNReal.ofReal ε := by
  have hL := lev_pos hη hηR
  refine ⟨16 * lev R η / ε ^ 2 + 1, by linarith [show 0 ≤ 16 * lev R η / ε ^ 2 by positivity], fun B hB => ?_⟩
  have hB0 : 0 < B := by linarith [show 0 ≤ 16 * lev R η / ε ^ 2 by positivity]
  rw [capProb_eq hη hηR hB0.le]
  simp only [level_abs hL hB0]
  set s := √(lev R η / B) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ ε / 4 := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    rw [div_le_iff₀ hB0]
    have h1 : 16 * lev R η / ε ^ 2 ≤ B := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have h1 : (univ : Set ℝ) ⊆ {g | s < |g|} ∪ Ico (-s) (s + ε / 4) := by
    intro g _
    by_cases h : s < |g|
    · exact Or.inl h
    · have h := abs_le.1 (not_lt.1 h)
      exact Or.inr ⟨h.1, by linarith⟩
  calc (1 : ℝ≥0∞) = gaussianReal 0 1 univ := by simp
    _ ≤ _ := (measure_mono h1).trans (measure_union_le _ _)
    _ ≤ _ := by
        gcongr
        exact (gauss_interval_le _ _).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- For a small budget the limiting overlap is below `η` with probability close to one. -/
lemma capProb_small {R η ε : ℝ} (hη : 0 < η) (hηR : η < R) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ capProb R b η ≤ ENNReal.ofReal ε := by
  have hL := lev_pos hη hηR
  have hb : 0 < min 1 (lev R η * ε / 4) := lt_min one_pos (by positivity)
  refine ⟨min 1 (lev R η * ε / 4), hb, min_le_left _ _, ?_⟩
  rw [capProb_eq hη hηR hb.le]
  simp only [level_abs hL hb]
  refine (gauss_cheb (Real.sqrt_pos.2 (by positivity))).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.sq_sqrt (by positivity), div_div_eq_mul_div, div_le_iff₀ hL]
  calc 4 * min 1 (lev R η * ε / 4) ≤ 4 * (lev R η * ε / 4) := by gcongr; exact min_le_right _ _
    _ = _ := by ring

lemma lst_facts {l : ℝ} (hl0 : 0 < l) (hl1 : 1 < l ^ 2) :
    100 ≤ lst l ∧ 2 * l ^ 2 ≤ lst l ∧ l ^ 2 / (l ^ 2 - 1) ≤ lst l := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cst_facts hl1 hl0 le_rfl le_rfl
  refine ⟨c1, c3, c6.trans (le_trans ?_ c4)⟩
  linarith

/-- Some horizon has a budget in a prescribed range. -/
lemma exists_horizon {a D b : ℝ} (ha : 1 < a) (hD : 1 ≤ b * D) : ∃ T : ℕ, a ^ T ≤ b * D ∧ b * D ≤ a * a ^ T := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hD ha
  exact ⟨n, h1, by rw [← pow_succ']; exact h2.le⟩

/-- **Theorem 2, upper bound for the tail.** For every fixed `η` below the highest overlap `R`, and
uniformly over all horizons, the probability that a unit vector chosen after `T` products has squared
overlap above `η` is at most the probability that `W_T` exceeds `η`, plus `ε`. -/
theorem exceed_upper {l η ε : ℝ} (hl : 1 < l) (hη : 0 < η) (hηR : η < top l) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ T, ∀ (A : Algorithm d) (q : Estimate A),
      ∫⁻ v, q.exceed T l v η ∂(sphereLaw (Vec d))
        ≤ capProb (top l) ((l ^ 2) ^ T / d) η + ENNReal.ofReal ε := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 < l ^ 2 := by nlinarith
  have hR : 0 < top l := by linarith
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨ζ, hζ0, hζη, hζ⟩ := capProb_shift hη hηR hε4
  obtain ⟨H₁, hH1, hlarge⟩ := capProb_large hη hηR hε
  obtain ⟨b, hb0, hb1, hsmall⟩ := capProb_small (η := η) hη hηR hε4
  have hL : 0 < lev (top l) (η - ζ) := lev_pos (by linarith) (by linarith)
  set H := H₁ + √(lev (top l) (η - ζ) / (b / l ^ 2)) with hH
  have hs0 := Real.sqrt_nonneg (lev (top l) (η - ζ) / (b / l ^ 2))
  have hHH : 1 ≤ H := by linarith
  obtain ⟨c1, c2, c3⟩ := lst_facts hl0 hl1
  obtain ⟨Y, hY1, hY⟩ := horizon_short_long hl1
  have hC0 : 0 < lst l := by linarith
  set N := Y + 2000 * (lst l * H) ^ 12 + 8 * (lst l * H) ^ 3 / ζ + 2400 * lst l ^ 12 / (ε / 4)
    + H + l ^ 2 / b with hN
  obtain ⟨D, hD⟩ := scale_large N
  refine ⟨D, fun d hd T A q => ?_⟩
  have hy := hD d hd
  set y := scale d with hyd
  have n1 : 0 ≤ 2000 * (lst l * H) ^ 12 := by positivity
  have n2 : 0 ≤ 8 * (lst l * H) ^ 3 / ζ := by positivity
  have n3 : 0 ≤ 2400 * lst l ^ 12 / (ε / 4) := by positivity
  have n4 : 0 ≤ l ^ 2 / b := by positivity
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hdy : (d : ℝ) = y ^ 400 := (scale_pow d).symm
  have hdr : (0 : ℝ) < d := by rw [hdy]; positivity
  have hd1 : d ≠ 0 := by rintro rfl; simp at hdr
  have hyd' : y ≤ d := by rw [hdy]; exact le_self_pow₀ hy1 (by norm_num)
  by_cases hB : H₁ ≤ (l ^ 2) ^ T / d
  · exact (q.average_exceed_le_one hd1 T l η).trans (hlarge _ hB)
  have hB := not_le.1 hB
  have hbd : 1 ≤ b * d := by
    have h1 : l ^ 2 / b ≤ d := by linarith
    rw [div_le_iff₀ hb0] at h1
    linarith
  obtain ⟨T₀, t1, t2⟩ := exists_horizon hl1 hbd
  set T' := max T T₀ with hT'
  have hTT : T ≤ T' := le_max_left _ _
  have hB' : (l ^ 2) ^ T' / d ≤ H₁ := by
    rcases max_choice T T₀ with h | h
    · rw [hT', h]; exact hB.le
    · rw [hT', h, div_le_iff₀ hdr]
      exact t1.trans (by gcongr; linarith)
  have hBb : b / l ^ 2 ≤ (l ^ 2) ^ T' / d := by
    rw [div_le_div_iff₀ (by linarith) hdr]
    refine t2.trans ?_
    rw [mul_comm]
    gcongr
    · exact hl1.le
    · exact le_max_right _ _
  have hcap : capProb (top l) ((l ^ 2) ^ T' / d) η
      ≤ capProb (top l) ((l ^ 2) ^ T / d) η + ENNReal.ofReal (ε / 4) := by
    rcases max_choice T T₀ with h | h
    · rw [hT', h]; exact le_self_add
    · rw [hT', h]
      refine le_trans ?_ (le_add_left hsmall)
      exact capProb_mono hR (by positivity) (by rw [div_le_iff₀ hdr]; exact t1) le_rfl
  have hB0 : 0 < (l ^ 2) ^ T' / d := by positivity
  set B' := (l ^ 2) ^ T' / d with hBdef
  set s := √(lev (top l) (η - ζ) / B') with hs
  have hsH : s ≤ H := by
    have h1 : s ≤ √(lev (top l) (η - ζ) / (b / l ^ 2)) := by
      refine Real.sqrt_le_sqrt ?_
      gcongr
    linarith
  have hsq : B' * s ^ 2 = lev (top l) (η - ζ) := by
    rw [hs, Real.sq_sqrt (by positivity)]; field_simp
  have hTH : (l ^ 2) ^ T' ≤ H * d := by
    rw [← div_le_iff₀ hdr]; linarith
  have w : Win (l ^ 2) (lst l) H y := ⟨hl1, c1, c2, c3, hHH, by linarith⟩
  have hT1 : y ^ 80 ≤ (l ^ 2) ^ T' := by
    have h1 : l ^ 2 / b ≤ y := by linarith
    rw [div_le_iff₀ hb0] at h1
    rw [div_le_div_iff₀ (by linarith) hdr] at hBb
    have h2 : y ^ 80 * (y * b) ≤ (l ^ 2) ^ T' * (y * b) := by
      calc y ^ 80 * (y * b) = y ^ 81 * b := by ring
        _ ≤ y ^ 400 * b := by gcongr; norm_num
        _ = b * d := by rw [hdy]; ring
        _ ≤ (l ^ 2) ^ T' * l ^ 2 := hBb
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hTy : (T' : ℝ) ≤ y := by
    refine hY y (by linarith) T' (hTH.trans ?_)
    rw [hdy]
    calc H * y ^ 400 ≤ y * y ^ 400 := by gcongr; linarith
      _ = y ^ 401 := by ring
      _ ≤ y ^ 404 := pow_le_pow_right₀ hy1 (by norm_num)
  have e1 : 8 * (lst l * H) ^ 3 / y ≤ ζ := by
    have h1 : 8 * (lst l * H) ^ 3 / ζ ≤ y := by linarith
    rw [div_le_iff₀ hζ0] at h1
    rw [div_le_iff₀ hy0]; linarith
  have e2 : 2400 * (lst l ^ 12 / y) ≤ ε / 4 := by
    have h1 : 2400 * lst l ^ 12 / (ε / 4) ≤ y := by linarith
    rw [div_le_iff₀ hε4] at h1
    rw [mul_div_assoc', div_le_iff₀ hy0]; linarith
  have key := (q.restrict T).exceed_le (T := T') (η := η) hl0 w hyd hTy hT1 hTH (Real.sqrt_nonneg _) hsH (by
    rw [hsq, wval_lev (by linarith) (by linarith)]; linarith)
  simp only [Estimate.exceed_eq, q.restrict_reward hTT] at key ⊢
  have h1 : gaussianReal 0 1 {g | s < |g|} = capProb (top l) B' (η - ζ) := by
    rw [capProb_eq (by linarith) (by linarith) hB0.le]
    simp only [level_abs hL hB0, hs]
  rw [h1] at key
  have h4 : ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hε4.le hε4.le, ← ENNReal.ofReal_add (by positivity) hε4.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc _ ≤ capProb (top l) B' (η - ζ) + ENNReal.ofReal (2400 * (lst l ^ 12 / y)) := key
    _ ≤ (capProb (top l) ((l ^ 2) ^ T / d) η + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4))
        + ENNReal.ofReal (ε / 4) := by
        gcongr
        exact (hζ B' hB0.le).trans (by gcongr)
    _ = capProb (top l) ((l ^ 2) ^ T / d) η
        + (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) := by simp only [add_assoc]
    _ ≤ _ := by gcongr

end AdaptiveSpike
