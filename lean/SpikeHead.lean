import SpikeSeat
import SpikeTransit

/-! # The amplitude at the starting date, for every algorithm -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- The odds of the observed part of the spike at date `K`. -/
noncomputable def headOdd (x : ℕ → (ℕ → Vec d) → Vec d) (K : ℕ) (M : ℝ) (p : Vec d × (ℕ → Vec d)) : ℝ :=
  odd M (seen (frame (fun j => x j p.2) p.2) p.1 (2 * K))

/-- The amplitude at date `K`. -/
noncomputable def headAmp (x : ℕ → (ℕ → Vec d) → Vec d) (l : ℝ) (K : ℕ) (M : ℝ)
    (p : Vec d × (ℕ → Vec d)) : ℝ :=
  l ^ 2 / (l ^ 2 - 1) * (headOdd x K M p - seen (fun j => x j p.2) p.1 K)

/-- The highest squared overlap. -/
noncomputable def top (l : ℝ) : ℝ := (l ^ 2 - 1) / l ^ 2

lemma measurable_seen {f : ℕ → (ℕ → Vec d) → Vec d} (hf : ∀ j, Measurable (f j)) (k : ℕ) :
    Measurable fun p : Vec d × (ℕ → Vec d) => seen (fun j => f j p.2) p.1 k := by
  unfold seen
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Measurable.inner (𝕜 := ℝ) ((hf i).comp measurable_snd) measurable_fst).pow_const 2

lemma measurable_odd (M : ℝ) : Measurable (odd M) := by
  unfold odd
  exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

section Head

variable {x : ℕ → (ℕ → Vec d) → Vec d} (hx : ∀ j, Measurable (x j)) (hb : ∀ j, Before j (x j)) {K : ℕ}
  (ho : ∀ n, Ortho (fun j => x j n) K) {l y : ℝ}
include hx

lemma measurable_headOdd (M : ℝ) : Measurable (headOdd x K M) :=
  (measurable_odd M).comp (measurable_seen (f := fun j n => frame (fun j => x j n) n j)
    (measurable_frame hx) (2 * K))

lemma measurable_headAmp (M : ℝ) : Measurable (headAmp x l K M) :=
  ((measurable_headOdd hx M).sub (measurable_seen hx K)).const_mul _

omit hx in
include hb in
lemma head_before (M : ℝ) (v : Vec d) :
    Before K fun n => (headOdd x K M (v, n), headAmp x l K M (v, n)) := fun n n' hn => by
  have h1 : seen (frame (fun j => x j n) n) v (2 * K) = seen (frame (fun j => x j n') n') v (2 * K) :=
    Finset.sum_congr rfl fun i hi => by
      rw [frame_agree (j := K) (fun i _ => hb i) hn (by have := Finset.mem_range.1 hi; omega)]
  have h2 : seen (fun j => x j n) v K = seen (fun j => x j n') v K :=
    Finset.sum_congr rfl fun i hi => by
      have hi := Finset.mem_range.1 hi
      change ⟪x i n, v⟫ ^ 2 = ⟪x i n', v⟫ ^ 2
      rw [hb i n n' fun u hu => hn u (by omega)]
  simp only [headAmp, headOdd, h1, h2]

end Head

lemma top_pos {l : ℝ} (hl : 1 < l ^ 2) : 0 < top l := div_pos (by linarith) (by linarith)

lemma one_div_top (l : ℝ) : 1 / top l = l ^ 2 / (l ^ 2 - 1) := by rw [top, one_div_div]

lemma seen_unitize (f : ℕ → Vec d) (z : Vec d) (k : ℕ) :
    seen f (unitize z) k = seen f z k / ‖z‖ ^ 2 := by
  rw [unitize, seen_smul, inv_pow]; ring

/-- The numbers for `head_upper` at the starting date. -/
lemma Seat.numbers {l y : ℝ} {K : ℕ} (hs : Seat d l y K) :
    mseq (l ^ 2) K ≤ (l ^ 2) ^ K / top l ∧
      3 * relErr d l (y ^ 2) (y ^ 2 * √(mseq (l ^ 2) K)) K ≤ 1 / (4 * y) ∧
      K * ((y ^ 2) ^ 2 * mseq (l ^ 2) K) ≤ y ^ 5 * (lst l * y ^ 80) ∧
      (y ^ 2 * √(2 * K * rst l K)) ^ 2 ≤ 2 * lst l * y ^ 47 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hs.facts
  have hl1 := hs.prep.l1
  have hy0 : 0 < y := by linarith
  have hr1 := hs.prep.r1
  have hKy := hs.Ky
  have h1 : mseq (l ^ 2) K ≤ (l ^ 2) ^ K / top l := by
    rw [div_eq_mul_one_div, one_div_top, mul_comm]
    exact mseq_le hl1 K
  have hm0 := zero_le_one.trans (mseq_pos (sq_nonneg l) K)
  refine ⟨h1, ?_, ?_, ?_⟩
  · have h2 := hs.rel
    have h3 : 8 * lst l ^ 4 / y ^ 193 ≤ 1 / (12 * y) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 8 * lst l ^ 4 * (12 * y) ≤ 8 * y ^ 4 * (12 * y) := by gcongr
        _ = 96 * y ^ 5 := by ring
        _ ≤ y * y ^ 5 := by gcongr; linarith
        _ = y ^ 6 := by ring
        _ ≤ 1 * y ^ 193 := by rw [one_mul]; exact pow_le_pow_right₀ c7 (by norm_num)
    calc _ ≤ 3 * (1 / (12 * y)) := by gcongr; exact h2.trans h3
      _ = _ := by field_simp; norm_num
  · have h2 : mseq (l ^ 2) K ≤ lst l * y ^ 80 := by
      refine (mseq_le hl1 K).trans ?_
      gcongr
      exact hs.high
    calc _ ≤ y * ((y ^ 2) ^ 2 * (lst l * y ^ 80)) := by gcongr
      _ = _ := by ring
  · have h2 : 0 ≤ 2 * (K : ℝ) * rst l K := by positivity
    rw [mul_pow, Real.sq_sqrt h2]
    calc _ ≤ (y ^ 2) ^ 2 * (2 * y * (lst l * y ^ 42)) := by gcongr; exact hs.rsm
      _ = _ := by ring

/-- The amplitude at one point where the typical event holds. -/
lemma Seat.point {l y : ℝ} {K : ℕ} (hs : Seat d l y K) {x n f : ℕ → Vec d} {e g : Vec d}
    (htr : Track K x n f) (hen : ‖e‖ = 1) (hS : Seeded x f l K (y ^ 2) (rst l K) e g)
    (hG : |⟪e, g⟫| ≤ y) {v : Vec d} (hv : v = unitize (hid x (fun j => f (2 * j + 1)) l K g)) (M : ℝ) :
    odd M (seen f v (2 * K)) ≤ 2 / y ^ 300 ∧
      l ^ 2 / (l ^ 2 - 1) * (odd M (seen f v (2 * K)) - seen x v K)
        ≤ (l ^ 2) ^ K / (top l ^ 2 * d) * ((1 + 1 / y) * (|⟪e, g⟫| + 1 / y) ^ 2) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hs.facts
  obtain ⟨n1, n2, n3, n4⟩ := hs.numbers
  have hl1 := hs.prep.l1
  have hy0 : 0 < y := by linarith
  have h1 := htr.seen_fore (l := l) g
  set V := hid x (fun j => f (2 * j + 1)) l K g with hVdef
  have hF : ‖fore x f l K g‖ ≤ |⟪e, g⟫| * √(mseq (l ^ 2) K) + y ^ 2 * √(2 * K * rst l K) := by
    have h2 : ‖fore x f l K g - ⟪e, g⟫ • active x f l e K‖ ≤ y ^ 2 * √(2 * K * rst l K) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h3 : 0 ≤ 2 * (K : ℝ) * rst l K := by have := hs.prep.r1; positivity
      rw [mul_pow, Real.sq_sqrt h3]
      exact hS.main
    have h4 : ‖active x f l e K‖ ≤ √(mseq (l ^ 2) K) :=
      Real.le_sqrt_of_sq_le (htr.active_le hl1.le hen le_rfl)
    calc _ = ‖(fore x f l K g - ⟪e, g⟫ • active x f l e K) + ⟪e, g⟫ • active x f l e K‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ y ^ 2 * √(2 * K * rst l K) + |⟪e, g⟫| * √(mseq (l ^ 2) K) := by
          rw [norm_smul, Real.norm_eq_abs]; gcongr
      _ = _ := add_comm _ _
  obtain ⟨h5, h6⟩ := head_upper (R := top l) (D := d) (V := ‖V‖) (r := seen x V K) c6 c5 hl1 c3 rfl
    (by rw [one_div_top]; exact c4) c8 hs.low hs.high n1 hS.nrm n2 (seen_nonneg _ _ _)
    (hS.first.trans n3) (norm_nonneg _) n4 (abs_nonneg _) hG hF
  have h7 : seen f V (2 * K) = seen x V K + ‖fore x f l K g‖ ^ 2 := by rw [← h1]; ring
  have h8 : seen f v (2 * K) = (seen x V K + ‖fore x f l K g‖ ^ 2) / ‖V‖ ^ 2 := by
    rw [hv, seen_unitize, h7]
  have h9 : seen x v K = seen x V K / ‖V‖ ^ 2 := by rw [hv, seen_unitize]
  have h10 : (1 : ℝ) / y ^ 300 ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : y ≤ y ^ 300 := le_self_pow₀ c7 (by norm_num)
    linarith
  rw [h8, h9]
  set P := (seen x V K + ‖fore x f l K g‖ ^ 2) / ‖V‖ ^ 2 with hP
  have hP0 : 0 ≤ P := by rw [← h8]; exact seen_nonneg _ _ _
  have hP1 : P < 1 := by linarith
  rw [odd, if_pos hP1]
  constructor
  · rw [div_le_iff₀ (by linarith)]
    have h11 : 2 / y ^ 300 = 2 * (1 / y ^ 300) := by ring
    have h12 : 0 < 1 / y ^ 300 := by positivity
    rw [h11]
    nlinarith
  · rw [← one_div_top]; exact h6

lemma pair_inner {e : (ℕ → Vec d) → Vec d} (hem : Measurable e) (hen : ∀ n, ‖e n‖ = 1) {A : Set ℝ}
    (hA : MeasurableSet A) : pairLaw d {p | ⟪e p.1, p.2⟫ ∈ A} = gaussianReal 0 1 A := by
  have hG : Measurable fun p : (ℕ → Vec d) × Vec d => ⟪e p.1, p.2⟫ :=
    Measurable.inner (𝕜 := ℝ) (hem.comp measurable_fst) measurable_snd
  have h1 : MeasurableSet {p : (ℕ → Vec d) × Vec d | ⟪e p.1, p.2⟫ ∈ A} := hG hA
  rw [pairLaw, Measure.prod_apply h1]
  have h2 : ∀ n, stdGaussian (Vec d) (Prod.mk n ⁻¹' {p : (ℕ → Vec d) × Vec d | ⟪e p.1, p.2⟫ ∈ A})
      = gaussianReal 0 1 A := fun n => by
    have h3 := lintegral_std_inner (e n) (A.indicator 1) (measurable_one.indicator hA)
    simp only [hen n, one_mul] at h3
    rw [lintegral_indicator_one hA] at h3
    rw [← h3, ← lintegral_indicator_one (measurable_prodMk_left h1)]
    rfl
  simp_rw [h2]
  rw [lintegral_const, measure_univ, mul_one]

section Tail

variable {x : ℕ → (ℕ → Vec d) → Vec d} (hx : ∀ j, Measurable (x j)) (hb : ∀ j, Before j (x j)) {K : ℕ}
  (ho : ∀ n, Ortho (fun j => x j n) K) {l y : ℝ}
include hx hb ho

/-- **The amplitude at the starting date** is at most the square of a normal variable. -/
theorem head_tail (hs : Seat d l y K) (M : ℝ) {s : ℝ} :
    hiddenLaw x l {p | ¬ (headOdd x K M p ≤ 2 / y ^ 300 ∧ headAmp x l K M p
        ≤ (l ^ 2) ^ K / (top l ^ 2 * d) * ((1 + 1 / y) * (s + 1 / y) ^ 2))}
      ≤ gaussianReal 0 1 {g | s < |g|} + ENNReal.ofReal (2200 * (lst l ^ 12 / y)) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hs.facts
  have hp0 := hs.prep
  have hy0 : 0 < y := by linarith
  have hdr : (0 : ℝ) < d := by exact_mod_cast hp0.d0
  have hK2 : 2 * K ≤ d := by
    have h1 : ((2 * K : ℕ) : ℝ) ≤ d := by
      push_cast
      have := hs.Ky
      rw [c8]
      calc 2 * (K : ℝ) ≤ y * y := by nlinarith
        _ = y ^ 2 := by ring
        _ ≤ y ^ 400 := pow_le_pow_right₀ c7 (by norm_num)
    exact_mod_cast h1
  have hfl := flow_any hK2 hx hb ho
  have haim : Aim K K x (fun j n => frame (fun j => x j n) n j) (cutFrame x) (fun j => 2 * j + 1) l
      (rst l K) (fun n => lead (fun j => x j n) (frame (fun j => x j n) n) l K) :=
    aim_any hK2 hx hb ho le_rfl hp0.K0 hp0.l1.le
  have hc := coupled_scale hfl (by rw [← hs.hyd]; linarith) (by rw [← hs.hyd]; exact hs.Ky)
  rw [← hs.hyd] at hc
  have hsd := hfl.seeded_prob haim hp0 hc (measurable_frame hx)
  set e : (ℕ → Vec d) → Vec d := fun n => lead (fun j => x j n) (frame (fun j => x j n) n) l K with he
  have hm0 := (measurable_headOdd hx (K := K) M)
  have hm1 := (measurable_headAmp hx (K := K) (l := l) M)
  have hclose := hidden_close hx hb ho l hK2 hp0.d0 hp0.e0
    (δ := badProb K (y ^ 2) (coupleErr y) + 1 / (y ^ 2) ^ 2)
    (by have := hp0.p0; unfold badProb; positivity) hsd (fun p hp => by
      simp only [Set.mem_ofPred_eq, not_not] at hp
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hp.2))
    (S := {p | ¬ (headOdd x K M p ≤ 2 / y ^ 300 ∧ headAmp x l K M p
        ≤ (l ^ 2) ^ K / (top l ^ 2 * d) * ((1 + 1 / y) * (s + 1 / y) ^ 2))})
    ((measurableSet_le hm0 measurable_const).inter (measurableSet_le hm1 measurable_const)).compl
    (fun v n n' hn => by
      have h1 : headOdd x K M (v, n) = headOdd x K M (v, n') :=
        congrArg Prod.fst (head_before hb (l := l) M v n n' hn)
      have h2 : headAmp x l K M (v, n) = headAmp x l K M (v, n') :=
        congrArg Prod.snd (head_before hb (l := l) M v n n' hn)
      simp only [Set.mem_ofPred_eq, h1, h2])
  have hen : ∀ n, ‖e n‖ = 1 := haim.en
  have g1 : pairLaw d {p | s < |⟪e p.1, p.2⟫|} = gaussianReal 0 1 {g | s < |g|} :=
    pair_inner haim.em hen (A := {g : ℝ | s < |g|}) (measurableSet_lt measurable_const (by fun_prop))
  have g2 : pairLaw d {p | y < |⟪e p.1, p.2⟫|} ≤ ENNReal.ofReal (4 / y ^ 2) :=
    (pair_inner haim.em hen (A := {g : ℝ | y < |g|})
      (measurableSet_lt measurable_const (by fun_prop))).trans_le (gauss_cheb hy0)
  refine hclose.trans ?_
  have g3 : pairLaw d {p | (unitize (lift x l K p), p.1) ∈ {p | ¬ (headOdd x K M p ≤ 2 / y ^ 300 ∧
      headAmp x l K M p ≤ (l ^ 2) ^ K / (top l ^ 2 * d) * ((1 + 1 / y) * (s + 1 / y) ^ 2))}}
      ≤ gaussianReal 0 1 {g | s < |g|} + ENNReal.ofReal (4 / y ^ 2)
        + ENNReal.ofReal (badProb K (y ^ 2) (coupleErr y) + 1 / (y ^ 2) ^ 2) := by
    refine (measure_mono fun p hp => ?_).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add g1.le g2)) hsd))
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hcon
    obtain ⟨⟨k1, k2⟩, k3, _⟩ := hcon
    obtain ⟨k4, k5⟩ := hs.point (track_frame hK2 p.1 (ho p.1)) (hen p.1) k3 k2
      (v := unitize (lift x l K p)) rfl M
    refine hp ⟨k4, k5.trans ?_⟩
    have := top_pos hp0.l1
    gcongr
  have hb0 : 0 ≤ badProb K (y ^ 2) (coupleErr y) := by have := hp0.p0; unfold badProb; positivity
  have he0 := hp0.e0
  refine (add_le_add_left g3 _).trans ?_
  rw [add_assoc, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  have q1 := hs.bad
  have q2 := hs.err
  have hC12 : 1 ≤ lst l ^ 12 := one_le_pow₀ (by linarith)
  have q3 : 1 / y ≤ lst l ^ 12 / y := by gcongr
  have q4 : 1 / y ^ 2 ≤ 1 / y / 2000 := by
    rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have q5 : 1 / (y ^ 2) ^ 2 ≤ 1 / y ^ 2 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [← pow_mul]; exact pow_le_pow_right₀ c7 (by norm_num)
  have q6 : (11 / y) ^ 2 = 121 * (1 / y ^ 2) := by rw [div_pow]; ring
  have q7 : 4 / y ^ 2 = 4 * (1 / y ^ 2) := by ring
  rw [q6] at q1
  rw [q7]
  linarith

end Tail

end AdaptiveSpike
