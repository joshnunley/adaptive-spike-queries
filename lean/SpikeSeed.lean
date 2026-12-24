import SpikeStart
import SpikeOdds

/-! # The amplitude after the first columns is a normal variable times a known length -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

section Geometry

variable {f x : ℕ → Vec d} {k m : ℕ}

lemma seen_smul (f : ℕ → Vec d) (c : ℝ) (v : Vec d) (k : ℕ) : seen f (c • v) k = c ^ 2 * seen f v k := by
  simp only [seen, inner_smul_right, mul_pow, Finset.mul_sum]

/-- The part seen in the larger space only. -/
lemma Ortho.seen_diff (hx : Ortho x k) (hf : Ortho f m) (h : ∀ i < k, resid f m (x i) = 0) (v : Vec d) :
    seen f v m - seen x v k = ‖resid x k v - resid f m v‖ ^ 2 := by
  have h1 : resid f m (resid x k v) = resid f m v := by
    rw [resid_apply x, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
    intro i hi
    rw [map_smul, h i (Finset.mem_range.1 hi), smul_zero]
  have h2 := hx.norm_resid v
  have h3 := hf.norm_resid v
  have h4 : ⟪resid x k v, resid f m v⟫ = ‖resid f m v‖ ^ 2 := by
    have h5 : ⟪resid x k v, resid f m v⟫ = ⟪resid x k v, resid f m (resid f m v)⟫ := by
      rw [hf.resid_idem]
    rw [h5, ← resid_symm, h1, real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real, h4, seen, seen]
  linarith

/-- The squared length of a vector in the span. -/
lemma Ortho.norm_mem (hf : Ortho f m) {y : Vec d} (hy : resid f m y = 0) :
    ‖y‖ ^ 2 = ∑ i ∈ Finset.range m, ⟪f i, y⟫ ^ 2 := by
  have h1 := hf.norm_resid y
  rw [hy, norm_zero] at h1
  linarith

end Geometry

/-- The known part of the lifted vector that is orthogonal to the queries. -/
noncomputable def fore (x f : ℕ → Vec d) (l : ℝ) (K : ℕ) (g : Vec d) : Vec d :=
  resid x K (hid x (fun j => f (2 * j + 1)) l K g) - resid f (2 * K) (hid x (fun j => f (2 * j + 1)) l K g)

namespace Track

variable {K : ℕ} {x n f : ℕ → Vec d} (h : Track K x n f) {l : ℝ} {e : Vec d}
include h

lemma seen_fore (g : Vec d) : seen f (hid x (fun j => f (2 * j + 1)) l K g) (2 * K)
    - seen x (hid x (fun j => f (2 * j + 1)) l K g) K = ‖fore x f l K g‖ ^ 2 :=
  h.ox.seen_diff h.of (fun i hi => h.x_mem (by omega) (by omega) (by omega)) _

lemma seen_first (g : Vec d) : seen x (hid x (fun j => f (2 * j + 1)) l K g) K
    = ∑ j ∈ Finset.range K, hcoef x f l g j ^ 2 :=
  Finset.sum_congr rfl fun i hi => by rw [h.hid_x (Finset.mem_range.1 hi)]

/-- The difference between the known part and its main term. -/
lemma fore_diff (he : resid f (2 * K) e = 0) (g : Vec d) :
    ‖fore x f l K g - ⟪e, g⟫ • active x f l e K‖ ^ 2
      = ∑ i ∈ Finset.range (2 * K), ⟪rest x f l e K (resid x K (f i)), g⟫ ^ 2 := by
  have hrx : ∀ y, resid f (2 * K) (resid x K y) = resid f (2 * K) y := fun y => by
    rw [resid_apply x, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
    intro i hi
    have hi := Finset.mem_range.1 hi
    have h2 : resid f (2 * K) (x i) = 0 := h.x_mem (by omega) (by omega) (by omega)
    rw [map_smul, h2, smul_zero]
  have h1 : resid f (2 * K) (fore x f l K g - ⟪e, g⟫ • active x f l e K) = 0 := by
    rw [map_sub, map_smul, h.active_mem he le_rfl le_rfl, smul_zero, sub_zero, fore, map_sub, hrx,
      h.of.resid_idem, sub_self]
  rw [h.of.norm_mem h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have h2 : ⟪f i, resid f (2 * K) (hid x (fun j => f (2 * j + 1)) l K g)⟫ = 0 := h.of.inner_resid hi _
  rw [inner_sub_right, fore, inner_sub_right, h2, sub_zero, inner_smul_right, active, ← resid_symm,
    ← resid_symm, inner_rest]
  ring

end Track

section Law

variable {x f : ℕ → (ℕ → Vec d) → Vec d} {P : ℕ → (ℕ → Vec d) → ℕ → Vec d} {k : ℕ → ℕ} {K : ℕ}
  {l r₀ : ℝ} {e : (ℕ → Vec d) → Vec d}

/-- The difference between the known part and its main term is small. -/
lemma Flow.fore_prob (h : Flow K x f P k) (he : Aim K K x f P k l r₀ e) (hr₀ : 1 ≤ r₀) (hK : 0 < K)
    (hfm : ∀ i, Measurable (f i)) {X : ℝ} (hX : 0 < X) :
    pairLaw d {p | X ^ 2 * (2 * K * r₀) < ‖fore (fun j => x j p.1) (fun j => f j p.1) l K p.2
        - ⟪e p.1, p.2⟫ • active (fun j => x j p.1) (fun j => f j p.1) l (e p.1) K‖ ^ 2}
      ≤ ENNReal.ofReal (1 / X ^ 2) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hc : 0 < X ^ 2 * (2 * K * r₀) := by positivity
  have h1 : ∀ n, stdGaussian (Vec d) {g | X ^ 2 * (2 * K * r₀)
      < ‖fore (fun j => x j n) (fun j => f j n) l K g
        - ⟪e n, g⟫ • active (fun j => x j n) (fun j => f j n) l (e n) K‖ ^ 2}
      ≤ ENNReal.ofReal (1 / X ^ 2) := fun n => by
    have htr := h.track n
    set ys : ℕ → Vec d := fun i => rest (fun j => x j n) (fun j => f j n) l (e n) K
      (resid (fun j => x j n) K (f i n)) with hys
    have h2 : ∀ i ∈ Finset.range (2 * K), ‖ys i‖ ^ 2 ≤ r₀ := fun i hi => by
      have hi := Finset.mem_range.1 hi
      refine (he.start n _ fun u hu => htr.ox.inner_resid hu _).trans ?_
      have h3 : ‖resid (fun j => x j n) K (f i n)‖ ^ 2 ≤ 1 := by
        have h4 := htr.ox.norm_resid (f i n)
        have h5 : 0 ≤ ∑ j ∈ Finset.range K, ⟪x j n, f i n⟫ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [h4, htr.of.norm (i := i) hi]
        linarith
      calc r₀ * ‖resid (fun j => x j n) K (f i n)‖ ^ 2 ≤ r₀ * 1 := by gcongr
        _ = r₀ := mul_one _
    have h3 : ∫⁻ g, ENNReal.ofReal (∑ i ∈ Finset.range (2 * K), ⟪ys i, g⟫ ^ 2) ∂(stdGaussian (Vec d))
        ≤ ENNReal.ofReal (2 * K * r₀) := by
      have h4 : ∀ g : Vec d, ENNReal.ofReal (∑ i ∈ Finset.range (2 * K), ⟪ys i, g⟫ ^ 2)
          = ∑ i ∈ Finset.range (2 * K), ENNReal.ofReal (⟪ys i, g⟫ ^ 2) := fun g =>
        ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
      simp_rw [h4]
      rw [lintegral_finsetSum _ (by fun_prop)]
      calc _ ≤ ∑ i ∈ Finset.range (2 * K), ENNReal.ofReal r₀ := Finset.sum_le_sum fun i hi => by
            rw [std_second]; exact ENNReal.ofReal_le_ofReal (h2 i hi)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            push_cast; rfl
    have h5 := markov_tail (stdGaussian (Vec d)) (F := fun g => ∑ i ∈ Finset.range (2 * K), ⟪ys i, g⟫ ^ 2)
      (by fun_prop) hc h3
    refine (measure_mono fun g hg => ?_).trans (h5.trans_eq ?_)
    · have hg : X ^ 2 * (2 * K * r₀) < ‖_‖ ^ 2 := hg
      rw [htr.fore_diff (he.ef n) g] at hg
      exact hg.le
    · congr 1; field_simp
  have m0 : Measurable fun p : (ℕ → Vec d) × Vec d =>
      hid (fun j => x j p.1) (fun j => f (2 * j + 1) p.1) l K p.2 :=
    Measurable.hid' (α := (ℕ → Vec d) × Vec d) (x := fun p j => x j p.1)
      (q := fun p j => f (2 * j + 1) p.1) (fun i => (h.xm i).comp measurable_fst)
      (fun _ => (hfm _).comp measurable_fst) measurable_snd l K
  have m0' : Measurable fun p : (ℕ → Vec d) × Vec d =>
      hid (fun j => x j p.1) (fun j => f (2 * j + 1) p.1) l K (e p.1) :=
    Measurable.hid' (α := (ℕ → Vec d) × Vec d) (x := fun p j => x j p.1)
      (q := fun p j => f (2 * j + 1) p.1) (fun i => (h.xm i).comp measurable_fst)
      (fun _ => (hfm _).comp measurable_fst) (he.em.comp measurable_fst) l K
  have mx : Measurable fun p : (ℕ → Vec d) × Vec d => fun j => x j p.1 :=
    measurable_pi_iff.2 fun i => (h.xm i).comp measurable_fst
  have mf : Measurable fun p : (ℕ → Vec d) × Vec d => fun j => f j p.1 :=
    measurable_pi_iff.2 fun i => (hfm i).comp measurable_fst
  have m1 : Measurable fun p : (ℕ → Vec d) × Vec d =>
      fore (fun j => x j p.1) (fun j => f j p.1) l K p.2 :=
    (Measurable.resid' mx m0 K).sub (Measurable.resid' mf m0 (2 * K))
  have m2 : Measurable fun p : (ℕ → Vec d) × Vec d =>
      active (fun j => x j p.1) (fun j => f j p.1) l (e p.1) K := Measurable.resid' mx m0' K
  have m3 : Measurable fun p : (ℕ → Vec d) × Vec d => ⟪e p.1, p.2⟫ :=
    Measurable.inner (𝕜 := ℝ) (he.em.comp measurable_fst) measurable_snd
  have m4 : MeasurableSet {p : (ℕ → Vec d) × Vec d | X ^ 2 * (2 * K * r₀)
      < ‖fore (fun j => x j p.1) (fun j => f j p.1) l K p.2
        - ⟪e p.1, p.2⟫ • active (fun j => x j p.1) (fun j => f j p.1) l (e p.1) K‖ ^ 2} :=
    measurableSet_lt measurable_const ((m1.sub (m3.smul m2)).norm.pow_const 2)
  rw [pairLaw, Measure.prod_apply m4]
  refine (lintegral_mono fun n => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  exact h1 n

/-- The conditions on the parameters at the start. -/
structure Prep (K d : ℕ) (l r₀ X η₁ pη : ℝ) : Prop where
  d0 : 0 < d
  K0 : 0 < K
  l0 : 0 < l
  l1 : 1 < l ^ 2
  r1 : 1 ≤ r₀
  X4 : 4 ≤ X
  η0 : 0 ≤ η₁
  η1 : η₁ + 2 * K / √d ≤ 1
  p0 : 0 ≤ pη
  Xd : X * √d ≤ d / 2
  rs : r₀ ≤ mseq (l ^ 2) K
  rel : relErr d l X (X * √(mseq (l ^ 2) K)) K ≤ 1 / 2
  e0 : 0 ≤ expErr d l X (X * √(mseq (l ^ 2) K)) (X * √(mseq (l ^ 2) K)) (X * √r₀) (η₁ + 2 * K / √d) K

/-- What holds for a white pair outside of a small event. -/
structure Seeded (x f : ℕ → Vec d) (l : ℝ) (K : ℕ) (X r₀ : ℝ) (e g : Vec d) : Prop where
  nrm : |‖hid x (fun j => f (2 * j + 1)) l K g‖ ^ 2 - d| ≤ 3 * relErr d l X (X * √(mseq (l ^ 2) K)) K * d
  first : seen x (hid x (fun j => f (2 * j + 1)) l K g) K ≤ K * (X ^ 2 * mseq (l ^ 2) K)
  main : ‖fore x f l K g - ⟪e, g⟫ • active x f l e K‖ ^ 2 ≤ X ^ 2 * (2 * K * r₀)

/-- **The white pair**: outside of a small event, the density is near one or larger, and the known part of
the lifted vector is close to its main term. -/
theorem Flow.seeded_prob (h : Flow K x f P k) (he : Aim K K x f P k l r₀ e) {X η₁ pη : ℝ}
    (hp : Prep K d l r₀ X η₁ pη) (hc : Coupled K P k η₁ pη) (hfm : ∀ i, Measurable (f i)) :
    pairLaw d {p | ¬ (Seeded (fun j => x j p.1) (fun j => f j p.1) l K X r₀ (e p.1) p.2 ∧
        -expErr d l X (X * √(mseq (l ^ 2) K)) (X * √(mseq (l ^ 2) K)) (X * √r₀) (η₁ + 2 * K / √d) K
          ≤ ell (fun j => x j p.1) p.1 (fun j => f j p.1) l K p.2)}
      ≤ ENNReal.ofReal (badProb K X pη + 1 / X ^ 2) := by
  have hX0 : 0 < X := by linarith [hp.X4]
  have hp0 := hp.p0
  have hdr : (0 : ℝ) < d := by exact_mod_cast hp.d0
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdr
  have hsq : √(d : ℝ) * √d = d := Real.mul_self_sqrt hdr.le
  have hrs0 : rseq (l ^ 2) r₀ (K - K) = r₀ := by simp [rseq]
  have hB : pairLaw d {p | ¬ Noise K x P k X η₁ p.1 ∨ (Noise K x P k X η₁ p.1 ∧
      ¬ Hidden K K (fun j => x j p.1) p.1 (fun j => f j p.1) l (e p.1) p.2 X (mseq (l ^ 2) K)
      (mseq (l ^ 2) K) (rseq (l ^ 2) r₀ (K - K)))} ≤ ENNReal.ofReal (badProb K X pη) := by
    refine (meas_or _ (by positivity) (by positivity) (h.noise_prob hX0 hp0 hc)
      (h.hidden_prob he hp.l1 hp.r1 hX0 hp.d0)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [badProb]; field_simp; ring
  refine (measure_mono fun p hpB => ?_).trans (meas_or _ (by unfold badProb; positivity)
    (by positivity) hB (h.fore_prob he hp.r1 hp.K0 hfm hX0))
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_or, not_and, not_not, not_lt] at hcon
  obtain ⟨⟨hN, hH⟩, hA⟩ := hcon
  have hH := hH hN
  refine hpB ?_
  have hgood := h.good hp.d0 hp.X4 hp.η1 hp.η0 hN hH
  rw [hrs0] at hgood
  have hsz : Sizes K K X (X * √(mseq (l ^ 2) K)) (X * √r₀) (η₁ + 2 * K / √d) := by
    have := hp.η0
    refine ⟨by linarith [hp.X4], by positivity, by positivity, hp.η1, ?_, le_rfl⟩
    have := Real.sqrt_le_sqrt hp.rs
    gcongr
  have hell := hgood.ell_lower hsz (h.track p.1) hp.l0 hp.l1 hp.d0 hp.K0 (he.ef p.1) hH.nrm hp.Xd hp.rel
  simp only [budget, Finset.Ico_self, Finset.sum_empty, mul_zero, zero_div, sub_zero, zero_sub] at hell
  refine ⟨⟨?_, ?_, hA⟩, hell⟩
  · have hP := hgood.sum_sq hsz
    have hQ := hgood.sum_cross hsz hp.K0
    have hl := hp.l0.le
    have h1 := (h.track p.1).hid_norm (l := l) p.2
    have hm : 0 ≤ mseq (l ^ 2) K := zero_le_one.trans (mseq_pos (sq_nonneg l) K)
    set β := X * √(mseq (l ^ 2) K) with hβ
    set ρ := ∑ j ∈ Finset.range K, hcoef (fun j => x j p.1) (fun j => f j p.1) l p.2 j ^ 2
    set B := ∑ j ∈ Finset.range K, hcoef (fun j => x j p.1) (fun j => f j p.1) l p.2 j
      * ⟪f (2 * j + 1) p.1, p.2⟫
    have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [h1]
    have h2 : |l ^ 2 * ρ + 2 * l * B| ≤ l ^ 2 * (K * β ^ 2) + 2 * l * (K * (β * X)) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (by positivity)]; gcongr
      · rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    have h3 : relErr d l X β K * d = 2 * (l ^ 2 * (K * β ^ 2) + 2 * l * (K * (β * X))) + 2 * (X * √d) := by
      rw [relErr, add_mul, div_mul_cancel₀ _ hdr.ne']
      congr 1
      rw [div_mul_eq_mul_div, div_eq_iff hsd.ne']
      linear_combination (-2 * X) * hsq
    have h4 := hH.nrm
    have h5 : ‖p.2‖ ^ 2 + 2 * l * B + l ^ 2 * ρ - d = (‖p.2‖ ^ 2 - d) + (l ^ 2 * ρ + 2 * l * B) := by ring
    rw [h5, mul_assoc 3, h3]
    have h6 : 0 ≤ l ^ 2 * (K * β ^ 2) + 2 * l * (K * (β * X)) := by positivity
    have h7 : 0 ≤ X * √d := by positivity
    refine (abs_add_le _ _).trans ?_
    linarith
  · rw [(h.track p.1).seen_first]
    have h1 : ∀ j ∈ Finset.range K, hcoef (fun j => x j p.1) (fun j => f j p.1) l p.2 j ^ 2
        ≤ X ^ 2 * mseq (l ^ 2) K := fun j hj => by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (hH.b j (Finset.mem_range.1 hj)) 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (zero_le_one.trans (mseq_pos (sq_nonneg l) K))] at h2
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Law

end AdaptiveSpike
