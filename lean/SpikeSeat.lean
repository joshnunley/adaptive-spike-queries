import SpikeSeed

/-! # The choice of the starting date, and the amplitude at that date -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

/-- The constant for one fixed strength. -/
noncomputable def lst (l : ℝ) : ℝ := cst (l ^ 2) l

/-- The direction threshold at the start. -/
noncomputable def rst (l : ℝ) (K : ℕ) : ℝ := 4 * K * √(pseq (l ^ 2) K) + 2

/-- The starting date and the facts about its parameters. -/
structure Seat (d : ℕ) (l y : ℝ) (K : ℕ) : Prop where
  prep : Prep K d l (rst l K) (y ^ 2) (1 / y ^ 10) (coupleErr y)
  hyd : y = scale d
  big : 2000 * lst l ^ 12 ≤ y
  Ky : (K : ℝ) ≤ y
  low : y ^ 80 / l ^ 2 ≤ (l ^ 2) ^ K
  high : (l ^ 2) ^ K ≤ y ^ 80
  rsm : rst l K ≤ lst l * y ^ 42
  err : expErr d l (y ^ 2) (y ^ 2 * √(mseq (l ^ 2) K)) (y ^ 2 * √(mseq (l ^ 2) K)) (y ^ 2 * √(rst l K))
    (1 / y ^ 10 + 2 * K / √d) K ≤ 2000 * (lst l ^ 12 / y)
  rel : relErr d l (y ^ 2) (y ^ 2 * √(mseq (l ^ 2) K)) K ≤ 8 * lst l ^ 4 / y ^ 193
  bad : badProb K (y ^ 2) (coupleErr y) ≤ (11 / y) ^ 2

/-- **The starting date** exists in every window that reaches `y ^ 80`. -/
theorem seat_exists {l : ℝ} (hl0 : 0 < l) (hl1 : 1 < l ^ 2) {d : ℕ} {y : ℝ} (hyd : y = scale d)
    (hy : 2000 * lst l ^ 12 ≤ y) {T : ℕ} (hTy : (T : ℝ) ≤ y) (hT1 : y ^ 80 ≤ (l ^ 2) ^ T) :
    ∃ K ≤ T, Seat d l y K := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cst_facts hl1 hl0 le_rfl le_rfl
  have hdy : (d : ℝ) = y ^ 400 := by rw [hyd]; exact (scale_pow d).symm
  have hsd : √(d : ℝ) = y ^ 200 := by rw [hyd]; exact sqrt_scale d
  have hyC := hy
  have key : ∀ K : ℕ, 0 < K → K ≤ T → y ^ 80 / l ^ 2 ≤ (l ^ 2) ^ K → (l ^ 2) ^ K ≤ y ^ 80 →
      Seat d l y K := by
    intro K hK0 hKT hK3 hK1
    have hrdef : rst l K = 4 * K * √(pseq (l ^ 2) K) + 2 := rfl
    change 2000 * cst (l ^ 2) l ^ 12 ≤ y at hy
    change 100 ≤ cst (l ^ 2) l at c1
    have hC : lst l = cst (l ^ 2) l := rfl
    rw [← hC] at hy c1 c2 c3 c4
    generalize 1 + 1 / (l ^ 2 - 1) = D at *
    have hC1 : 1 ≤ lst l := by linarith
    have hC12 : lst l ≤ lst l ^ 12 := le_self_pow₀ hC1 (by norm_num)
    have hCy : lst l ≤ y := by linarith
    have hy1 : 1 ≤ y := by linarith
    have hy0 : 0 < y := by linarith
    have hd0r : (0 : ℝ) < d := by rw [hdy]; positivity
    have hd0 : 0 < d := by exact_mod_cast hd0r
    have ha0 : 0 < l ^ 2 := by linarith
    have hKy : (K : ℝ) ≤ y := (by exact_mod_cast hKT : (K : ℝ) ≤ T).trans hTy
    have hr := start_small hl1 hy1 c7 c6 c4 hK1 hKy
    rw [← hrdef] at hr
    have hr1 : 1 ≤ rst l K := by rw [hrdef]; have : 0 ≤ 4 * K * √(pseq (l ^ 2) K) := by positivity
                                 linarith
    have hβ₀ := mseq_small hl1 hy0 c7 c6 (by linarith : D ≤ lst l) (p := 40) hK1
    have hβ : y ^ 2 * √(mseq (l ^ 2) K) ≤ lst l * y ^ 103 := hβ₀.trans (by
      gcongr
      norm_num)
    have hrr : y ^ 2 * √(rst l K) ≤ lst l * y ^ 84 := by
      have h1 : √(rst l K) ≤ lst l * y ^ 42 := by
        refine (Real.sqrt_le_left (by positivity)).2 (hr.trans (le_self_pow₀ ?_ (by norm_num)))
        exact one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hy1)
      calc _ ≤ y ^ 2 * (lst l * y ^ 42) := by gcongr
        _ = lst l * y ^ 44 := by ring
        _ ≤ _ := by gcongr; norm_num
    have hη := eta_small hy1 hKy
    rw [← hsd] at hη
    have hy10 : y ≤ y ^ 10 := le_self_pow₀ hy1 (by norm_num)
    have hη' : 1 / y ^ 10 + 2 * K / √(d : ℝ) ≤ lst l / y ^ 10 :=
      hη.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hη1 : 1 / y ^ 10 + 2 * K / √(d : ℝ) ≤ 1 := hη.trans (by
      rw [div_le_one (by positivity)]; linarith)
    obtain ⟨x0, x1⟩ := expErr_small (T := K) hy1 hC1 hl0.le c2 hKy (by positivity) hβ (by positivity)
      hβ₀ (by positivity) hrr (by positivity) hη' hdy hsd
    have hrel := relErr_small (T := K) hy1 hC1 hl0.le c2 hKy (by positivity) hβ hdy hsd
    have hsb := bad_small hy1 hKy
    have hbad : badProb K (y ^ 2) (coupleErr y) ≤ (11 / y) ^ 2 := by
      have h0 : 0 ≤ badProb K (y ^ 2) (coupleErr y) := by unfold badProb coupleErr; positivity
      rw [← Real.sq_sqrt h0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsb 2
    exact {
      prep := {
        d0 := hd0
        K0 := hK0
        l0 := hl0
        l1 := hl1
        r1 := hr1
        X4 := by nlinarith
        η0 := by positivity
        η1 := hη1
        p0 := by unfold coupleErr; positivity
        Xd := by
          rw [hsd, hdy, le_div_iff₀ (by norm_num)]
          calc y ^ 2 * y ^ 200 * 2 ≤ y ^ 2 * y ^ 200 * y := by gcongr; linarith
            _ = y ^ 203 := by ring
            _ ≤ y ^ 400 := pow_le_pow_right₀ hy1 (by norm_num)
        rs := by
          refine hr.trans (le_trans ?_ (hK3.trans (pow_le_mseq ha0.le K)))
          rw [le_div_iff₀ ha0]
          calc lst l * y ^ 42 * l ^ 2 ≤ y * y ^ 42 * y := by gcongr; linarith
            _ = y ^ 44 := by ring
            _ ≤ y ^ 80 := pow_le_pow_right₀ hy1 (by norm_num)
        rel := by
          refine hrel.trans ?_
          rw [div_le_iff₀ (by positivity)]
          have h1 : lst l ^ 4 ≤ lst l ^ 12 := pow_le_pow_right₀ hC1 (by norm_num)
          have h2 : y ≤ y ^ 193 := le_self_pow₀ hy1 (by norm_num)
          linarith
        e0 := x0 }
      hyd := hyd
      big := hyC
      Ky := hKy
      low := hK3
      high := hK1
      rsm := hr
      err := x1
      rel := hrel
      bad := hbad }
  have hC1 : 1 ≤ lst l := by change 1 ≤ cst (l ^ 2) l; linarith
  have hC12 : lst l ≤ lst l ^ 12 := le_self_pow₀ hC1 (by norm_num)
  have hy1 : 1 ≤ y := by linarith
  have ha0 : 0 < l ^ 2 := by linarith
  have hly : l ^ 2 ≤ y := by change _ ≤ lst l at c3; linarith
  obtain ⟨K, hK1, hK2⟩ := exists_nat_pow_near (one_le_pow₀ hy1 : 1 ≤ y ^ 80) hl1
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h] at hK2; simp at hK2
      have : y ≤ y ^ 80 := le_self_pow₀ hy1 (by norm_num)
      linarith
    · exact h
  have hKT : K ≤ T := (pow_le_pow_iff_right₀ hl1).1 (hK1.trans hT1)
  refine ⟨K, hKT, key K hK0 hKT ?_ hK1⟩
  rw [div_le_iff₀ ha0, ← pow_succ]; exact hK2.le

namespace Seat

variable {d : ℕ} {l y : ℝ} {K : ℕ} (h : Seat d l y K)
include h

lemma facts : 100 ≤ lst l ∧ l ≤ lst l ∧ 2 * l ^ 2 ≤ lst l ∧ l ^ 2 / (l ^ 2 - 1) ≤ lst l ∧
    lst l ≤ y ∧ 2000 ≤ y ∧ 1 ≤ y ∧ (d : ℝ) = y ^ 400 ∧ √(d : ℝ) = y ^ 200 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cst_facts h.prep.l1 h.prep.l0 le_rfl le_rfl
  have hC1 : 1 ≤ lst l := by change 1 ≤ cst (l ^ 2) l; linarith
  have hC12 : lst l ≤ lst l ^ 12 := le_self_pow₀ hC1 (by norm_num)
  have h1 := h.big
  refine ⟨c1, c2, c3, ?_, by linarith, by linarith, by linarith, ?_, ?_⟩
  · change _ ≤ cst (l ^ 2) l; linarith
  · rw [h.hyd]; exact (scale_pow d).symm
  · rw [h.hyd]; exact sqrt_scale d

end Seat

lemma inv_one_sub {ρ u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hρ : ρ ≤ u / 4) : 1 / (1 - ρ) ≤ 1 + u := by
  have h1 : 0 < 1 - ρ := by linarith
  rw [div_le_iff₀ h1]
  have h2 : u * ρ ≤ u * (u / 4) := by gcongr
  have h3 : u * u ≤ u * 1 := by gcongr
  linarith

lemma square_shift {y G : ℝ} (hy0 : 0 < y) (hG0 : 0 ≤ G) :
    (1 + 1 / y) * (G + 1 / (2 * y)) ^ 2 + 1 / (4 * y ^ 2) ≤ (1 + 1 / y) * (G + 1 / y) ^ 2 := by
  have h1 : (G + 1 / y) ^ 2 = (G + 1 / (2 * y)) ^ 2 + G / y + 3 / (4 * y ^ 2) := by
    field_simp; ring
  have h2 : 0 ≤ G / y := by positivity
  have h3 : 3 / (4 * y ^ 2) = 3 * (1 / (4 * y ^ 2)) := by ring
  have h4 : 0 < 1 / (4 * y ^ 2) := by positivity
  have h6 : 0 ≤ 1 / y * (G / y + 3 / (4 * y ^ 2)) := by positivity
  rw [h1]
  linarith

/-- Real numbers at the start: the amplitude from the length `F` of the known part, the length `V` of the
lifted vector and the first coordinates `r`. -/
lemma head_basic {y C a Q R D V F r m G ρ S : ℝ} (hy : 2000 ≤ y) (hCy : C ≤ y) (ha : 1 < a)
    (haC : 2 * a ≤ C) (hR : R = (a - 1) / a) (hRC : 1 / R ≤ C) (hD : D = y ^ 400) (hQ : y ^ 80 / a ≤ Q)
    (hQ2 : Q ≤ y ^ 80) (hm : m ≤ Q / R) (hV : |V ^ 2 - D| ≤ ρ * D)
    (hρ : ρ ≤ 1 / (4 * y)) (hr0 : 0 ≤ r) (hr : r ≤ y ^ 5 * (C * y ^ 80)) (hF0 : 0 ≤ F)
    (hS : S ^ 2 ≤ 2 * C * y ^ 47) (hG0 : 0 ≤ G) (hG : G ≤ y) (hF : F ≤ G * √m + S) :
    0 < y ∧ 1 ≤ y ∧ 0 < a ∧ 0 < D ∧ ρ ≤ 1 / 4 ∧ 0 < R ∧ R ≤ 1 ∧ 0 < Q ∧ a ≤ y ∧ 1 / R ≤ y ∧ 0 ≤ (r + F ^ 2) / V ^ 2 ∧
      D * (1 - ρ) ≤ V ^ 2 ∧ F ^ 2 ≤ Q / R * (G + 1 / (2 * y)) ^ 2 ∧
      (r + F ^ 2) / V ^ 2 ≤ 1 / y ^ 310 ∧ (r + F ^ 2) / V ^ 2 ≤ 1 / 2 := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have ha0 : 0 < a := by linarith
  have hR0 : 0 < R := by rw [hR]; exact div_pos (by linarith) ha0
  have hR1 : R ≤ 1 := by rw [hR, div_le_one ha0]; linarith
  have hD0 : 0 < D := by rw [hD]; positivity
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hV1 : D * (1 - ρ) ≤ V ^ 2 := by linarith [(abs_le.1 hV).1]
  have hy4 : 1 / (4 * y) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hV2 : D / 2 ≤ V ^ 2 := by nlinarith
  have hV0 : 0 < V ^ 2 := by linarith
  have hay : a ≤ y := by linarith
  -- the length of the known part
  have hF1 : F ≤ √(Q / R) * (G + 1 / (2 * y)) := by
    have h1 : √m ≤ √(Q / R) := Real.sqrt_le_sqrt hm
    have h2 : S ≤ √(Q / R) * (1 / (2 * y)) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine hS.trans ?_
      have h3 : Q ≤ Q / R := by rw [le_div_iff₀ hR0]; nlinarith
      have h4 : y ^ 80 / y ≤ Q := (div_le_div_of_nonneg_left (by positivity) ha0 hay).trans hQ
      have h5 : y ^ 80 / y = y ^ 79 := by field_simp
      rw [h5] at h4
      have h6 : 2 * C * y ^ 47 ≤ y ^ 79 * (1 / (2 * y)) ^ 2 := by
        have h7 : y ^ 79 * (1 / (2 * y)) ^ 2 = y ^ 77 / 4 := by field_simp; norm_num
        rw [h7, le_div_iff₀ (by norm_num)]
        calc 2 * C * y ^ 47 * 4 ≤ 2 * y * y ^ 47 * 4 := by gcongr
          _ = 8 * y ^ 48 := by ring
          _ ≤ y * y ^ 48 := by gcongr; linarith
          _ = y ^ 49 := by ring
          _ ≤ y ^ 77 := pow_le_pow_right₀ hy1 (by norm_num)
      exact h6.trans (mul_le_mul_of_nonneg_right (h4.trans h3) (by positivity))
    calc F ≤ G * √m + S := hF
      _ ≤ G * √(Q / R) + √(Q / R) * (1 / (2 * y)) := by gcongr
      _ = _ := by ring
  have hF2 : F ^ 2 ≤ Q / R * (G + 1 / (2 * y)) ^ 2 := by
    calc F ^ 2 ≤ (√(Q / R) * (G + 1 / (2 * y))) ^ 2 := pow_le_pow_left₀ hF0 hF1 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hRi : 1 / R ≤ y := hRC.trans hCy
  have hy2 : 1 / (2 * y) ≤ y := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hF3 : F ^ 2 ≤ y ^ 84 := by
    calc F ^ 2 ≤ Q / R * (G + 1 / (2 * y)) ^ 2 := hF2
      _ = Q * (1 / R) * (G + 1 / (2 * y)) ^ 2 := by ring
      _ ≤ y ^ 80 * y * (y + y) ^ 2 := by gcongr
      _ = 4 * y ^ 83 := by ring
      _ ≤ y * y ^ 83 := by gcongr; linarith
      _ = y ^ 84 := by ring
  have hr2 : r ≤ y ^ 86 := by
    calc r ≤ y ^ 5 * (C * y ^ 80) := hr
      _ ≤ y ^ 5 * (y * y ^ 80) := by gcongr
      _ = y ^ 86 := by ring
  have hp0 : 0 ≤ (r + F ^ 2) / V ^ 2 := by positivity
  have hp : (r + F ^ 2) / V ^ 2 ≤ 1 / y ^ 310 := by
    calc (r + F ^ 2) / V ^ 2 ≤ (y ^ 86 + y ^ 86) / (D / 2) := by
          gcongr
          exact hF3.trans (pow_le_pow_right₀ hy1 (by norm_num))
      _ = 4 * y ^ 86 / y ^ 400 := by rw [hD]; field_simp; norm_num
      _ ≤ y * y ^ 86 / y ^ 400 := by gcongr; linarith
      _ = 1 / y ^ 313 := by field_simp
      _ ≤ 1 / y ^ 310 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hy1 (by norm_num))
  have hP1 : (r + F ^ 2) / V ^ 2 ≤ 1 / 2 := by
    refine hp.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    have : y ≤ y ^ 310 := le_self_pow₀ hy1 (by norm_num)
    linarith
  exact ⟨hy0, hy1, ha0, hD0, hρ.trans hy4, hR0, hR1, hQ0, hay, hRi, hp0, hV1, hF2, hp, hP1⟩

/-- The amplitude at the start, from above. -/
lemma head_upper {y C a Q R D V F r m G ρ S : ℝ} (hy : 2000 ≤ y) (hCy : C ≤ y) (ha : 1 < a)
    (haC : 2 * a ≤ C) (hR : R = (a - 1) / a) (hRC : 1 / R ≤ C) (hD : D = y ^ 400) (hQ : y ^ 80 / a ≤ Q)
    (hQ2 : Q ≤ y ^ 80) (hm : m ≤ Q / R) (hV : |V ^ 2 - D| ≤ ρ * D)
    (hρ : ρ ≤ 1 / (4 * y)) (hr0 : 0 ≤ r) (hr : r ≤ y ^ 5 * (C * y ^ 80)) (hF0 : 0 ≤ F)
    (hS : S ^ 2 ≤ 2 * C * y ^ 47) (hG0 : 0 ≤ G) (hG : G ≤ y) (hF : F ≤ G * √m + S) :
    (r + F ^ 2) / V ^ 2 ≤ 1 / y ^ 300 ∧
      1 / R * ((r + F ^ 2) / V ^ 2 / (1 - (r + F ^ 2) / V ^ 2) - r / V ^ 2)
        ≤ Q / (R ^ 2 * D) * ((1 + 1 / y) * (G + 1 / y) ^ 2) := by
  obtain ⟨hy0, hy1, ha0, hD0, hρ4, hR0, hR1, hQ0, hay, hRi, hp0, hV1, hF2, hp, hP1⟩ := head_basic hy hCy ha haC
    hR hRC hD hQ hQ2 hm hV hρ hr0 hr hF0 hS hG0 hG hF
  refine ⟨hp.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hy1 (by norm_num))), ?_⟩
  set P := (r + F ^ 2) / V ^ 2 with hP
  have e1 : P / (1 - P) - r / V ^ 2 = F ^ 2 / V ^ 2 + P ^ 2 / (1 - P) := by
    have h1 : P = r / V ^ 2 + F ^ 2 / V ^ 2 := by rw [hP, add_div]
    have h2 : 1 - P ≠ 0 := by linarith
    have h3 : P / (1 - P) = P + P ^ 2 / (1 - P) := by field_simp; ring
    rw [h3]; linarith
  have e2 : P ^ 2 / (1 - P) ≤ 2 / y ^ 620 := by
    rw [div_le_iff₀ (by linarith)]
    calc P ^ 2 ≤ (1 / y ^ 310) ^ 2 := pow_le_pow_left₀ hp0 hp 2
      _ = 2 / y ^ 620 * (1 / 2) := by ring
      _ ≤ _ := by gcongr; linarith
  have hK0 : 0 < Q / (R ^ 2 * D) := by positivity
  have e3 : 1 / R * (F ^ 2 / V ^ 2) ≤ Q / (R ^ 2 * D) * ((1 + 1 / y) * (G + 1 / (2 * y)) ^ 2) := by
    have h1 : 0 < 1 - ρ := by linarith
    have h2 : 1 / (1 - ρ) ≤ 1 + 1 / y := by
      refine inv_one_sub (by positivity) (by rw [div_le_one hy0]; exact hy1) (hρ.trans (le_of_eq ?_))
      field_simp
    calc 1 / R * (F ^ 2 / V ^ 2) ≤ 1 / R * (Q / R * (G + 1 / (2 * y)) ^ 2 / (D * (1 - ρ))) := by gcongr
      _ = Q / (R ^ 2 * D) * (1 / (1 - ρ) * (G + 1 / (2 * y)) ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have e4 : 1 / R * (2 / y ^ 620) ≤ Q / (R ^ 2 * D) * (1 / (4 * y ^ 2)) := by
    have h1 : y ^ 79 ≤ Q := by
      refine le_trans ?_ hQ
      rw [le_div_iff₀ ha0]
      calc y ^ 79 * a ≤ y ^ 79 * y := by gcongr
        _ = y ^ 80 := by ring
    have h2 : y ^ 79 / y ^ 400 ≤ Q / (R ^ 2 * D) := by
      rw [hD]
      gcongr
      calc R ^ 2 * y ^ 400 ≤ 1 ^ 2 * y ^ 400 := by gcongr
        _ = y ^ 400 := by ring
    calc 1 / R * (2 / y ^ 620) ≤ y * (2 / y ^ 620) := by gcongr
      _ = 2 / y ^ 619 := by field_simp
      _ ≤ 2 / y ^ 324 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ hy1 (by norm_num))
      _ = 8 / y * (1 / (4 * y ^ 323)) := by field_simp; norm_num
      _ ≤ 1 * (1 / (4 * y ^ 323)) := by
          gcongr
          rw [div_le_one hy0]; linarith
      _ = y ^ 79 / y ^ 400 * (1 / (4 * y ^ 2)) := by field_simp
      _ ≤ _ := by gcongr
  rw [e1]
  calc 1 / R * (F ^ 2 / V ^ 2 + P ^ 2 / (1 - P))
      = 1 / R * (F ^ 2 / V ^ 2) + 1 / R * (P ^ 2 / (1 - P)) := mul_add _ _ _
    _ ≤ Q / (R ^ 2 * D) * ((1 + 1 / y) * (G + 1 / (2 * y)) ^ 2) + 1 / R * (2 / y ^ 620) := by gcongr
    _ ≤ Q / (R ^ 2 * D) * ((1 + 1 / y) * (G + 1 / (2 * y)) ^ 2)
        + Q / (R ^ 2 * D) * (1 / (4 * y ^ 2)) := by gcongr
    _ = Q / (R ^ 2 * D) * ((1 + 1 / y) * (G + 1 / (2 * y)) ^ 2 + 1 / (4 * y ^ 2)) := by ring
    _ ≤ _ := by
        gcongr
        exact square_shift hy0 hG0

end AdaptiveSpike
