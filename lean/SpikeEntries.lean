import SpikeNorm

/-! # The first entries of the tridiagonal form, and the Chebyshev iterates of a fixed vector -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

lemma draws_event {β : Type*} [MeasurableSpace β] {j : ℕ} {f : (ℕ → Vec d) → β} (hf : Before j f)
    (hfm : Measurable f) {S : Set (β × Vec d)} (hS : MeasurableSet S) {c : ℝ≥0∞}
    (h : ∀ n, stdGaussian (Vec d) {z | (f n, z) ∈ S} ≤ c) :
    draws (stdGaussian (Vec d)) {n | (f n, n j) ∈ S} ≤ c := by
  have m1 : MeasurableSet {n : ℕ → Vec d | (f n, n j) ∈ S} := (hfm.prodMk (measurable_pi_apply j)) hS
  rw [← pair_fst m1]
  exact fresh_event hf hfm hS h

/-- The part of a fresh column inside the explored space is small. -/
lemma kfresh_span (u : Vec d) {i : ℕ} (hi : i < d) {Y : ℝ} (hY : 0 < Y) :
    draws (stdGaussian (Vec d)) {n | Y ≤ ‖n i - resid (fun i => kfresh u i n) (i + 1) (n i)‖ ^ 2}
      ≤ ENNReal.ofReal ((i + 1) / Y) := by
  set f : (ℕ → Vec d) → ℕ → Vec d := fun n m => if m ≤ i then kfresh u m n else 0 with hf
  have hfb : Before i f := fun n n' hn => by
    funext m
    simp only [hf]
    split_ifs with h
    · exact (kfresh_before u m).mono h n n' hn
    · rfl
  have hfm : Measurable f := by
    refine measurable_pi_iff.2 fun m => ?_
    simp only [hf]
    split_ifs
    · exact measurable_kfresh u m
    · exact measurable_const
  have e : ∀ n, resid (fun i => kfresh u i n) (i + 1) = resid (f n) (i + 1) := fun n =>
    resid_congr fun m hm => by simp only [hf]; rw [if_pos (by omega)]
  simp only [e]
  refine draws_event hfb hfm (S := {p | Y ≤ ‖p.2 - resid p.1 (i + 1) p.2‖ ^ 2})
    (measurableSet_le measurable_const ((measurable_snd.sub (measurable_resid (i + 1))).norm.pow_const 2)) ?_
  intro n
  have ho : Ortho (f n) (i + 1) := ((kfresh_ortho u n).mono (show i + 1 ≤ d by omega)).congr fun m hm => by
    simp only [hf]; rw [if_pos (by omega)]
  have h1 := std_span_second ho
  have h2 := markov_tail (stdGaussian (Vec d)) (F := fun z => ‖z - resid (f n) (i + 1) z‖ ^ 2)
    ((measurable_id.sub (Measurable.resid' measurable_const measurable_id _)).norm.pow_const 2) hY
    (C := (i + 1 : ℕ)) (by rw [h1, ENNReal.ofReal_natCast])
  refine h2.trans_eq ?_
  push_cast; rfl

/-- The first entries of the tridiagonal form are close to zero and one. -/
lemma krylov_first (hd : 0 < d) (u : Vec d) {T : ℕ} (hT : T ≤ d) {X : ℝ} (hX : 0 < X) :
    goeFlat d {W | ¬ ∀ i < T, |diagT (actL W) (krylov u W) i| ≤ 2 * X / √d
        ∧ |offT (actL W) (krylov u W) i - 1| ≤ 2 * X / √d}
      ≤ ENNReal.ofReal (T * (100 / X ^ 2 + T / (X * √d))) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdr
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hs22 : √2 ≤ (2 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hdd : √(d : ℝ) * √d = d := Real.mul_self_sqrt hdr.le
  set τ := 2 * X / √d with hτ
  set N : Set (ℕ → Vec d) := {r | ¬ ∀ i < T, |⟪kry u r i, r i⟫| ≤ τ
    ∧ |‖resid (kry u r) (i + 1) (r i)‖ - 1| ≤ τ} with hN
  have mk : ∀ i, Measurable fun r : ℕ → Vec d => kry u r i := fun i =>
    measurable_kry measurable_const (fun i => measurable_pi_apply i) i
  have mk' : Measurable fun r : ℕ → Vec d => kry u r := measurable_pi_iff.2 mk
  have mN : MeasurableSet N := by
    have e : N = (⋂ i, ⋂ (_ : i < T), {r : ℕ → Vec d | |⟪kry u r i, r i⟫| ≤ τ ∧
        |‖resid (kry u r) (i + 1) (r i)‖ - 1| ≤ τ})ᶜ := by
      ext r; simp only [hN, mem_ofPred_eq, mem_compl_iff, mem_iInter]
    rw [e]
    refine MeasurableSet.compl (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_)
    exact (measurableSet_le ((Measurable.inner (𝕜 := ℝ) (mk i) (measurable_pi_apply i)).abs) measurable_const).inter
      (measurableSet_le ((Measurable.resid' mk' (measurable_pi_apply i) (i + 1)).norm.sub_const 1).abs
        measurable_const)
  have h1 : {W | ¬ ∀ i < T, |diagT (actL W) (krylov u W) i| ≤ τ ∧ |offT (actL W) (krylov u W) i - 1| ≤ τ}
      = {W | run (krule u) W d ∈ N} := by
    ext W
    simp only [hN, mem_ofPred_eq, not_iff_not]
    refine forall₂_congr fun i hi => ?_
    simp only [diagT, offT, actL_apply, ← krylov_reply u W (hi.trans_le hT)]
    rfl
  rw [h1, krylov_event hd u mN]
  have hsub : {n | simR (krule u) n d ∈ N} ⊆ ⋃ i ∈ Finset.range T,
      (({n : ℕ → Vec d | X < |⟪n i, kfresh u i n⟫|} ∪ {n | X * √d ≤ |‖n i‖ ^ 2 - d|})
        ∪ {n | X * √d ≤ ‖n i - resid (fun i => kfresh u i n) (i + 1) (n i)‖ ^ 2}) := by
    intro n hn
    by_contra hcon
    simp only [mem_iUnion, Finset.mem_range, not_exists, mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hcon
    refine hn fun i hi => ?_
    have hid : i < d := hi.trans_le hT
    obtain ⟨⟨c1, c2⟩, c3⟩ := hcon i hi
    obtain ⟨p1, p2⟩ := kfresh_parts u n hid
    rw [p1, p2]
    constructor
    · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hsd), abs_of_pos hs2, hτ, inv_mul_eq_div]
      gcongr
    · have h2 := ((kfresh_ortho u n).mono (show i + 1 ≤ d by omega))
      set z := n i
      set w := resid (fun i => kfresh u i n) (i + 1) z with hw
      have h3 : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - ‖w‖ ^ 2 := by
        have h4 : ⟪z, w⟫ = ‖w‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, hw, resid_symm, h2.resid_idem]
        rw [norm_sub_sq_real, h4]; ring
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsd), inv_mul_eq_div]
      have h5 : |(‖w‖ / √d) ^ 2 - 1| ≤ τ := by
        rw [div_pow, Real.sq_sqrt hdr.le, hτ, div_sub_one hdr.ne', abs_div, abs_of_pos hdr,
          div_le_div_iff₀ hdr hsd]
        have h6 : |‖w‖ ^ 2 - d| ≤ 2 * X * √d := by
          rw [abs_lt] at c2
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg ‖z - w‖]
        calc _ ≤ 2 * X * √d * √d := by gcongr
          _ = _ := by rw [mul_assoc, hdd]
      have h7 : 0 ≤ ‖w‖ / √d := by positivity
      refine le_trans ?_ h5
      rw [show (‖w‖ / √d) ^ 2 - 1 = (‖w‖ / √d - 1) * (‖w‖ / √d + 1) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ ‖w‖ / √d + 1)]
      nlinarith [abs_nonneg (‖w‖ / √d - 1)]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have key : ∀ i ∈ Finset.range T, draws (stdGaussian (Vec d))
      (({n : ℕ → Vec d | X < |⟪n i, kfresh u i n⟫|} ∪ {n | X * √d ≤ |‖n i‖ ^ 2 - d|})
        ∪ {n | X * √d ≤ ‖n i - resid (fun i => kfresh u i n) (i + 1) (n i)‖ ^ 2})
      ≤ ENNReal.ofReal (100 / X ^ 2 + T / (X * √d)) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have e1 : draws (stdGaussian (Vec d)) {n | X < |⟪n i, kfresh u i n⟫|} ≤ ENNReal.ofReal (4 / X ^ 2) := by
      refine (kfresh_diag u (hi.trans_le hT) hX.le).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : X ^ 2 / 2 ≤ Real.exp (X ^ 2 / 2) := by linarith [Real.add_one_le_exp (X ^ 2 / 2)]
      rw [neg_div, Real.exp_neg]
      calc 2 * (Real.exp (X ^ 2 / 2))⁻¹ ≤ 2 * (X ^ 2 / 2)⁻¹ := by gcongr
        _ = _ := by field_simp; norm_num
    have e2 : draws (stdGaussian (Vec d)) {n | X * √d ≤ |‖n i‖ ^ 2 - d|} ≤ ENNReal.ofReal (96 / X ^ 2) :=
      kfresh_event 0 i (S := {p | X * √d ≤ |‖p.2‖ ^ 2 - d|})
        (measurableSet_le measurable_const (by fun_prop)) fun n => std_norm_cheb hd hX
    have e3 := kfresh_span u (hi.trans_le hT) (show 0 < X * √d by positivity)
    have e4 := meas_or _ (by positivity) (by positivity) (meas_or _ (by positivity) (by positivity) e1 e2) e3
    refine e4.trans (ENNReal.ofReal_le_ofReal ?_)
    have h8 : ((i : ℝ) + 1) / (X * √d) ≤ T / (X * √d) := by
      gcongr
      exact_mod_cast hi
    have h9 : 4 / X ^ 2 + 96 / X ^ 2 = 100 / X ^ 2 := by ring
    linarith
  refine (Finset.sum_le_sum key).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg T),
    ENNReal.ofReal_natCast]

end AdaptiveSpike
