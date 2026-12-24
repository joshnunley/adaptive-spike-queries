import SpikeCapture

/-! # The upper bound on the overlap of every estimate, in one dimension -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

open Growth

variable {d : ℕ}

/-- The parameters of the typical event in the window. -/
lemma Win.tame {a C H y : ℝ} (h : Win a C H y) (hd : (d : ℝ) = y ^ 400) (hsd : √(d : ℝ) = y ^ 200) :
    Tame d (y ^ 2) (1 / y ^ 10) (a + 3) ∧ stepErr d (y ^ 2) (1 / y ^ 10) (a + 3) ≤ 1 / y ^ 383 ∧
      0 ≤ stepErr d (y ^ 2) (1 / y ^ 10) (a + 3) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h.basic
  have hC1 := h.C1
  have hC4 : C ≤ C ^ 4 := le_self_pow₀ b4 (by norm_num)
  have hC24 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ b4 (by norm_num)
  have hy1000 : 1000 ≤ y := by linarith
  have hd0 : (0 : ℝ) < d := by rw [hd]; positivity
  have h1 : y ≤ y ^ 10 := le_self_pow₀ b2 (by norm_num)
  have hMC : 2 * (a + 3 + 1) ≤ 2 * C := by linarith [h.aC]
  refine ⟨⟨by exact_mod_cast hd0, by positivity, by positivity, ?_, by linarith, ?_, ?_⟩, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · rw [hsd]
    calc 3 * y ^ 2 ≤ y * y ^ 2 := by gcongr; linarith
      _ = y ^ 3 := by ring
      _ ≤ y ^ 190 := pow_le_pow_right₀ b2 (by norm_num)
      _ = _ := by field_simp
  · rw [hd]
    calc 2 * (a + 3 + 1) * (y ^ 2) ^ 2 ≤ y * (y ^ 2) ^ 2 := by gcongr; linarith
      _ = y ^ 5 := by ring
      _ ≤ y ^ 400 := pow_le_pow_right₀ b2 (by norm_num)
  · rw [stepErr, hd]
    have h0 : 0 ≤ 2 * (a + 3 + 1) := by linarith
    calc 5 * (y ^ 2) ^ 2 * (2 * (a + 3 + 1)) ^ 2 / (1 / y ^ 10 * y ^ 400)
        ≤ 5 * (y ^ 2) ^ 2 * (2 * C) ^ 2 / (1 / y ^ 10 * y ^ 400) := by gcongr
      _ = 20 * C ^ 2 * (y ^ 14 / y ^ 400) := by field_simp; norm_num
      _ ≤ y * (y ^ 14 / y ^ 400) := by gcongr; linarith
      _ = 1 / y ^ 385 := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ b2 (by norm_num))
  · unfold stepErr; positivity

/-- **The observed fraction** on the typical event. -/
lemma fraction_le {l C H y s : ℝ} (h : Win (l ^ 2) C H y)
    (hyd : y = scale d) {x : ℕ → (ℕ → Vec d) → Vec d} {T K : ℕ} (hKT : K ≤ T) (hTy : (T : ℝ) ≤ y)
    (hs : Seat d l y K) (hT : (l ^ 2) ^ T ≤ H * d) (hs0 : 0 ≤ s) (hsH : s ≤ H)
    {p : Vec d × (ℕ → Vec d)} (hQ : Quiet T x l (y ^ 2) p)
    (htr : Track T (fun j => x j p.2) p.2 (frame (fun j => x j p.2) p.2))
    (h0 : headOdd x K (l ^ 2 + 3) p ≤ 2 / y ^ 300)
    (h1 : headAmp x l K (l ^ 2 + 3) p
      ≤ (l ^ 2) ^ K / (top l ^ 2 * d) * ((1 + 1 / y) * (s + 1 / y) ^ 2)) :
    seen (frame (fun j => x j p.2) p.2) p.1 (2 * T)
      ≤ wval (top l) ((l ^ 2) ^ T / d * s ^ 2) + 7 * (C * H) ^ 3 / y + 2 / y := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h.basic
  have hdy : (d : ℝ) = y ^ 400 := by rw [hyd]; exact (scale_pow d).symm
  have hsd : √(d : ℝ) = y ^ 200 := by rw [hyd]; exact sqrt_scale d
  obtain ⟨tame, t1, t0⟩ := h.tame hdy hsd
  have hG := hQ.growth tame htr hKT
  set ω := stepErr d (y ^ 2) (1 / y ^ 10) (l ^ 2 + 3) with hω
  set z : ℕ → ℝ := fun i => odd (l ^ 2 + 3) (seen (frame (fun j => x j p.2) p.2) p.1 (2 * (K + i))) with hz
  set r : ℕ → ℝ := fun i => seen (fun j => x j p.2) p.1 (K + i) with hr
  have ha := h.a1
  have hθ : 0 ≤ 4 * (1 / y ^ 10) := by positivity
  have z0 : 0 ≤ z 0 := hG.z0 0 (Nat.zero_le _)
  have r0 : 0 ≤ r 0 := hG.r0 0 (Nat.zero_le _)
  have h0' : z 0 ≤ 2 / y ^ 300 := h0
  have zM : z 0 ≤ l ^ 2 + 3 := by
    refine h0'.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ y ^ 300 := one_le_pow₀ b2
    nlinarith
  have rz : r 0 ≤ z 0 := (hG.rz 0 (Nat.zero_le _) zM).trans (frac_le z0)
  have hN : ((T - K : ℕ) : ℝ) ≤ y := le_trans (by exact_mod_cast Nat.sub_le T K) hTy
  have c0 := hG.amp_nonneg ha hθ t0 (Nat.zero_le _) zM
  have h1' : amp (l ^ 2) z r 0 ≤ (l ^ 2) ^ K / (top l ^ 2 * d) * ((1 + 1 / y) * (s + 1 / y) ^ 2) := h1
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := climb_numbers h hdy (R := top l) rfl hs0 hsH hKT hs.low hs.high hT
    c0 h1'
  have htot := climb_total h rfl t0 t1 rfl z0 h0' r0 rz hN (by linarith [h.H1] : 0 ≤ H) n3 c0 n4
  obtain ⟨g0, g1, g2, e0, e1, a0, a1⟩ := climb_step h rfl t0 t1 rfl z0 h0' r0 rz hN
  have hE0 : 0 ≤ totalE (l ^ 2) (4 * (1 / y ^ 10)) ω (l ^ 2 + 3) (T - K) z r := by
    unfold totalE; positivity
  have hR0 : 0 ≤ relGap (l ^ 2) (4 * (1 / y ^ 10)) := hG.relGap_nonneg ha hθ t0
  have hy9 : 1 / y ^ 9 ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h2 : y ≤ y ^ 9 := le_self_pow₀ b2 (by norm_num)
    have h3 : C ≤ C ^ 4 := le_self_pow₀ b4 (by norm_num)
    linarith [h.C1]
  have habove := hG.above ha hθ t0 n1 (by linarith) (by linarith) (by linarith) le_rfl
  have hbelow := hG.below ha hθ t0 n1 (by linarith) (by linarith) (by linarith) le_rfl le_rfl
  have hKTe : K + (T - K) = T := Nat.add_sub_cancel' hKT
  have hzN : z (T - K) = odd (l ^ 2 + 3) (seen (frame (fun j => x j p.2) p.2) p.1 (2 * T)) := by
    simp only [hz, hKTe]
  rw [hzN] at habove hbelow
  have hP := odd_frac (M := l ^ 2 + 3) (odd_lt hbelow)
  have hz1 : 0 ≤ odd (l ^ 2 + 3) (seen (frame (fun j => x j p.2) p.2) p.1 (2 * T)) :=
    odd_nonneg (by linarith) (seen_nonneg _ _ _)
  have hg := growN_nonneg ha c0 (T - K)
  have hf := (growN_frac ha (R := top l) rfl c0 (by linarith) (T - K)).2
  have h5 := frac_mono hz1 habove
  rw [hP] at h5
  set g := growN (l ^ 2) (amp (l ^ 2) z r 0) (T - K) with hgdef
  set t1 := totalE (l ^ 2) (4 * (1 / y ^ 10)) ω (l ^ 2 + 3) (T - K) z r
  set t2 := gap (l ^ 2) ω (T - K) z r
  set t3 := relGap (l ^ 2) (4 * (1 / y ^ 10))
  have h6 := (abs_le.1 (frac_diff (u := g + t1 + t2 + t3) (v := g) (by linarith) hg)).2
  have h7 : g + t1 + t2 + t3 - g = t1 + t2 + t3 := by ring
  rw [h7, abs_of_nonneg (by linarith)] at h6
  have h8 : 2 / y = 1 / y + 1 / y := by ring
  rw [h8]
  linarith

section Tail

variable {x : ℕ → (ℕ → Vec d) → Vec d} (hx : ∀ j, Measurable (x j)) (hb : ∀ j, Before j (x j)) {T : ℕ}
  (ho : ∀ n, Ortho (fun j => x j n) T) {l H y : ℝ}
include hx hb ho

lemma new_direction (hT : 4 * T ≤ d) (hd : 0 < d) (l : ℝ) {w : (ℕ → Vec d) → Vec d} (hw : Measurable w)
    (hwb : Before T w) {u : ℝ} (hu : 0 < u) :
    hiddenLaw x l {p | u ^ 2 < ⟪pick (frame (fun j => x j p.2) p.2) (2 * T) (w p.2), p.1⟫ ^ 2}
      ≤ ENNReal.ofReal (2 / (d * u ^ 2)) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have htr : ∀ n, Track T (fun j => x j n) n (frame (fun j => x j n) n) := fun n =>
    track_frame (by omega) n (ho n)
  have m1 : Measurable fun n => pick (frame (fun j => x j n) n) (2 * T) (w n) :=
    Measurable.pick' (measurable_pi_iff.2 fun i => measurable_frame hx i) hw _
  have h1 := hidden_blind hx hb ho (by omega) l m1 (fun n n' hn => by
      have h2 : pick (frame (fun j => x j n) n) (2 * T) (w n)
          = pick (frame (fun j => x j n') n') (2 * T) (w n) :=
        pick_congr (fun i hi => frame_agree (j := T) (fun i _ => hb i) hn hi.le) _
      simp only [h2]
      rw [hwb n n' hn])
    (fun n => (pick_spec (htr n).of (by omega) _).1) (fun n => (pick_spec (htr n).of (by omega) _).2)
  have m2 : Measurable fun p : Vec d × (ℕ → Vec d) =>
      ⟪pick (frame (fun j => x j p.2) p.2) (2 * T) (w p.2), p.1⟫ :=
    Measurable.inner (𝕜 := ℝ) (m1.comp measurable_snd) measurable_fst
  have h2 : (d : ℝ) / 2 ≤ d - 2 * T := by
    have : ((4 * T : ℕ) : ℝ) ≤ d := by exact_mod_cast hT
    push_cast at this; linarith
  have h3 : ∫⁻ p, ENNReal.ofReal (⟪pick (frame (fun j => x j p.2) p.2) (2 * T) (w p.2), p.1⟫ ^ 2)
      ∂(hiddenLaw x l) ≤ ENNReal.ofReal (2 / d) := by
    have h4 : ENNReal.ofReal (2 / d) = (ENNReal.ofReal (d / 2))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity)]; congr 1; field_simp
    rw [h4, ENNReal.le_inv_iff_mul_le, mul_comm]
    refine le_trans ?_ h1
    gcongr
  have h5 := markov_tail (hiddenLaw x l) (by fun_prop) (show 0 < u ^ 2 by positivity) (C := 2 / d) h3
  refine (measure_mono fun p hp => le_of_lt (α := ℝ) hp).trans (h5.trans_eq ?_)
  congr 1; field_simp

/-- **The upper bound for one dimension.** A unit vector chosen after `T` replies has a large overlap
with the spike only if a normal variable is large. -/
theorem capture_tail (hl0 : 0 < l) (h : Win (l ^ 2) (lst l) H y) (hyd : y = scale d)
    (hTy : (T : ℝ) ≤ y) (hT1 : y ^ 80 ≤ (l ^ 2) ^ T) (hT : (l ^ 2) ^ T ≤ H * d)
    {w : (ℕ → Vec d) → Vec d} (hw : Measurable w) (hwb : Before T w) (hwn : ∀ n, ‖w n‖ = 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hsH : s ≤ H) :
    hiddenLaw x l {p | wval (top l) ((l ^ 2) ^ T / d * s ^ 2) + 8 * (lst l * H) ^ 3 / y
        < ⟪w p.2, p.1⟫ ^ 2}
      ≤ gaussianReal 0 1 {g | s < |g|} + ENNReal.ofReal (2400 * (lst l ^ 12 / y)) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h.basic
  have hC1 := h.C1
  have hdy : (d : ℝ) = y ^ 400 := by rw [hyd]; exact (scale_pow d).symm
  have hdr : (0 : ℝ) < d := by rw [hdy]; positivity
  have hd : 0 < d := by exact_mod_cast hdr
  have hCH : 1 ≤ lst l * H := one_le_mul_of_one_le_of_one_le b4 h.H1
  have hbig : 2000 * lst l ^ 12 ≤ y := by
    refine le_trans ?_ h.big
    have : lst l ≤ lst l * H := le_mul_of_one_le_right b3.le h.H1
    gcongr
  have hC12 : 1 ≤ lst l ^ 12 := one_le_pow₀ b4
  have hy2000 : 2000 ≤ y := by linarith
  have hT4 : 4 * T ≤ d := by
    have h1 : ((4 * T : ℕ) : ℝ) ≤ d := by
      push_cast
      rw [hdy]
      calc 4 * (T : ℝ) ≤ y * y := by gcongr; linarith
        _ = y ^ 2 := by ring
        _ ≤ y ^ 400 := pow_le_pow_right₀ b2 (by norm_num)
    exact_mod_cast h1
  obtain ⟨K, hKT, hs⟩ := seat_exists hl0 h.a1 hyd hbig hTy hT1
  have htr : ∀ n, Track T (fun j => x j n) n (frame (fun j => x j n) n) := fun n =>
    track_frame (by omega) n (ho n)
  have hX : 0 < y ^ 2 := by positivity
  have e1 := quiet_prob hx hb ho l hT4 hd hX
  have e2 := head_tail hx hb (fun n => (ho n).mono hKT) hs (l ^ 2 + 3) (s := s)
  have e3 := new_direction hx hb ho hT4 hd l hw hwb (u := 1 / y) (by positivity)
  have e4 := meas_or _ (by positivity) (by positivity) e1 e3
  have hsub : {p : Vec d × (ℕ → Vec d) | wval (top l) ((l ^ 2) ^ T / d * s ^ 2)
      + 8 * (lst l * H) ^ 3 / y < ⟪w p.2, p.1⟫ ^ 2}
      ⊆ {p | ¬ (headOdd x K (l ^ 2 + 3) p ≤ 2 / y ^ 300 ∧ headAmp x l K (l ^ 2 + 3) p
        ≤ (l ^ 2) ^ K / (top l ^ 2 * d) * ((1 + 1 / y) * (s + 1 / y) ^ 2))}
        ∪ {p | ¬ Quiet T x l (y ^ 2) p ∨ (1 / y) ^ 2
          < ⟪pick (frame (fun j => x j p.2) p.2) (2 * T) (w p.2), p.1⟫ ^ 2} := by
    intro p hp
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hcon
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hcon
    have h1 := fraction_le h hyd hKT hTy hs hT hs0 hsH k3 (htr p.2) k1 k2
    have h2 := overlap_le (htr p.2).of (by omega) (hwn p.2) k3.unit (by positivity) k4
    replace hp : wval (top l) ((l ^ 2) ^ T / d * s ^ 2) + 8 * (lst l * H) ^ 3 / y
      < ⟪w p.2, p.1⟫ ^ 2 := hp
    have h3 : (1 / y) ^ 2 ≤ 1 / y := by
      rw [sq]; exact mul_le_of_le_one_left (by positivity) b12
    have h4 : 5 * (1 / y) ≤ (lst l * H) ^ 3 / y := by
      rw [div_eq_mul_one_div ((lst l * H) ^ 3)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h5 : lst l * H ≤ (lst l * H) ^ 3 := le_self_pow₀ hCH (by norm_num)
      have h6 : lst l ≤ lst l * H := le_mul_of_one_le_right b3.le h.H1
      linarith
    have h5 : 8 * (lst l * H) ^ 3 / y = 7 * (lst l * H) ^ 3 / y + (lst l * H) ^ 3 / y := by ring
    have h6 : 2 / y = 2 * (1 / y) := by ring
    rw [h6] at h1
    rw [h5] at hp
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add e2 e4).trans ?_))
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  have hTT : (T : ℝ) * (99 + 2 * T) / (y ^ 2) ^ 2 ≤ 101 * (1 / y ^ 2) := by
    calc _ ≤ y * (99 * y + 2 * y) / (y ^ 2) ^ 2 := by gcongr; linarith
      _ = _ := by field_simp; norm_num
  have h2 : 2 / (d * (1 / y) ^ 2) ≤ 2 * (1 / y ^ 2) := by
    rw [hdy]
    calc 2 / (y ^ 400 * (1 / y) ^ 2) = 2 * (1 / y ^ 398) := by field_simp
      _ ≤ _ := by
        gcongr
        norm_num
  have h3 : 1 / y ^ 2 ≤ 1 / y / 2000 := by
    rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h4 : 1 / y ≤ lst l ^ 12 / y := by gcongr
  have h5 : 0 < 1 / y := by positivity
  linarith

end Tail

end AdaptiveSpike
