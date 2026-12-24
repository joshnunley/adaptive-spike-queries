import SpikeBad

/-! # An adaptive algorithm sees no more than a single normal observation -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

/-- The size of the relative errors `δ` and `θ - 1`. -/
noncomputable def relErr (d l X β : ℝ) (T : ℕ) : ℝ :=
  2 * (l ^ 2 * (T * β ^ 2) + 2 * l * (T * (β * X))) / d + 2 * X / √d

/-- The error in the exponent on the good event, for amplitudes of size `β`, initial amplitudes of size
`β₀` and remainders of size `r`. -/
noncomputable def expErr (d l X β β₀ r η : ℝ) (T : ℕ) : ℝ :=
  slack d (l ^ 2) l (relErr d l X β T) (l / √d * (T * ((2 + l) * X * β ^ 2 + X ^ 2 * β)))
    (l / √d * (T * ((2 + l) * X * β₀ ^ 2 + X ^ 2 * β₀)
      + T * ((6 + 6 * l) * X * β * r + X ^ 2 * β + l * η * β ^ 2)))
    (T * β ^ 2) (T * β₀ ^ 2 + T * (3 * β * r)) (T * (β * X))

variable {d : ℕ} {T K : ℕ}

/-- **The likelihood ratio on the good event.** -/
theorem Good.ell_lower {x n f : ℕ → Vec d} {Y : ℕ → ℝ} {l X β β₀ r η : ℝ} {e g : Vec d}
    (hg : Good T K x n f Y l e g X β β₀ r η) (hs : Sizes T K X β r η) (h : Track T x n f)
    (hl : 0 < l) (hl1 : 1 < l ^ 2) (hd : 0 < d) (hK : 0 < K) (he : resid f (2 * K) e = 0)
    (hnrm : |‖g‖ ^ 2 - d| ≤ X * √d) (hXd : X * √d ≤ d / 2) (hsm : relErr d l X β T ≤ 1 / 2) :
    ⟪e, g⟫ ^ 2 * ∑ j ∈ Finset.Ico K T, gain x n f Y l e j
        - ⟪e, g⟫ ^ 4 * budget x f l e K T / 2 - expErr d l X β β₀ r η T ≤ ell x n f l T g := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdr
  have hsq : √(d : ℝ) * √d = d := Real.mul_self_sqrt hdr.le
  have hT : 0 < T := hK.trans_le hs.KT
  have hX := hs.X1
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hg.b 0 hT)
  have hN : (d : ℝ) / 2 ≤ ‖g‖ ^ 2 := by linarith [(abs_le.1 hnrm).1]
  have hN0 : 0 < ‖g‖ ^ 2 := by linarith
  have hg0 : g ≠ 0 := by rintro rfl; simp at hN0
  have hz : hid x (fun j => f (2 * j + 1)) l T g ≠ 0 := by
    intro h0
    have h1 := h.hid_norm (l := l) g
    have hxq : ∀ i j, i ≤ j → j < T → ⟪x i, f (2 * j + 1)⟫ = 0 := fun i j hij hj => h.xq hij hj
    have h2 : (hid x (fun j => f (2 * j + 1)) l T) * (unhid x (fun j => f (2 * j + 1)) l T) = 1 :=
      LinearMap.ext (hid_unhid hxq)
    have h3 := _root_.mul_eq_one_comm.1 h2
    have h4 := congrArg (fun C : Vec d →ₗ[ℝ] Vec d => C g) h3
    have h5 : unhid x (fun j => f (2 * j + 1)) l T (hid x (fun j => f (2 * j + 1)) l T g) = g := h4
    rw [h0, map_zero] at h5
    exact hg0 h5.symm
  rw [h.ell_eq hd hg0 hz]
  have hρ0 : 0 ≤ ∑ j ∈ Finset.range T, hcoef x f l g j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP := hg.sum_sq hs
  have hQ := hg.sum_cross hs hT
  have hrel : 0 ≤ relErr d l X β T := by unfold relErr; positivity
  set ρ := ∑ j ∈ Finset.range T, hcoef x f l g j ^ 2 with hρ
  set B := ∑ j ∈ Finset.range T, hcoef x f l g j * ⟪f (2 * j + 1), g⟫ with hB
  have hinv : 1 / ‖g‖ ^ 2 ≤ 2 / d := by
    rw [div_le_div_iff₀ hN0 hdr]; linarith
  refine exponent_lower (B := B) (U := ∑ j ∈ Finset.Ico K T, coef x f l e j ^ 2) hdr hl1.le hl.le rfl
    ?_ hsm ?_ ?_ (hg.sum_linterm hs hl.le hT) (hg.sum_close hs hl.le hT hK) hρ0 hP
    (hg.sum_sq_close hs hT) hQ (h.energy_le hl1 he hs.KT hd)
  · field_simp
  · have h1 : |l ^ 2 * ρ + 2 * l * B| ≤ l ^ 2 * (T * β ^ 2) + 2 * l * (T * (β * X)) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (by positivity)]; gcongr
      · rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    rw [abs_div, abs_of_pos hN0, div_eq_mul_one_div, relErr]
    have h2 : 0 ≤ 2 * X / √d := by positivity
    calc _ ≤ (l ^ 2 * (T * β ^ 2) + 2 * l * (T * (β * X))) * (2 / d) := by gcongr
      _ = 2 * (l ^ 2 * (T * β ^ 2) + 2 * l * (T * (β * X))) / d := by ring
      _ ≤ _ := by linarith
  · have h1 : (d : ℝ) / ‖g‖ ^ 2 - 1 = -(‖g‖ ^ 2 - d) * (1 / ‖g‖ ^ 2) := by field_simp; ring
    rw [h1, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / ‖g‖ ^ 2), relErr]
    have h2 : 0 ≤ 2 * (l ^ 2 * (T * β ^ 2) + 2 * l * (T * (β * X))) / d := by positivity
    calc _ ≤ X * √d * (2 / d) := by gcongr
      _ = 2 * X / √d := by
        rw [mul_div_assoc', div_eq_div_iff hdr.ne' hsd.ne']
        linear_combination 2 * X * hsq
      _ ≤ _ := by linarith

section Assemble

variable {x f : ℕ → (ℕ → Vec d) → Vec d} {P : ℕ → (ℕ → Vec d) → ℕ → Vec d} {k : ℕ → ℕ}
  {l r₀ : ℝ} {e : (ℕ → Vec d) → Vec d}

/-- The good event in the form used for the lower bound. -/
lemma Flow.good (h : Flow T x f P k) {n : ℕ → Vec d} {g : Vec d} {X η₁ m m₀ r : ℝ} (hd : 0 < d)
    (hX : 4 ≤ X) (hη : η₁ + 2 * T / √d ≤ 1) (hη₁ : 0 ≤ η₁) (hN : Noise T x P k X η₁ n)
    (hH : Hidden T K (fun j => x j n) n (fun j => f j n) l (e n) g X m m₀ r) :
    Good T K (fun j => x j n) n (fun j => f j n) (newY P k n) l (e n) g X (X * √m) (X * √m₀)
      (X * √r) (η₁ + 2 * T / √d) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdr
  have h2 : (4 / 3 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt' (by norm_num)]; norm_num
  have h2' : 0 < √(2 : ℝ) := by linarith
  have hY : ∀ j < T, |⟪f (2 * j + 1) n, n j⟫ - √d - newY P k n j / √2| ≤ η₁ + 2 * T / √d := by
    intro j hj
    have h1 := (h.track n).ln j hj
    rw [← h.new j hj n] at h1
    have h3 := hN.cou j hj
    have hk := h.kl j hj
    have hdT := h.dT
    set L := ‖resid (P j n) (k j) (n j)‖
    set H := √((d - k j : ℕ) : ℝ)
    have h4 : 0 ≤ H := Real.sqrt_nonneg _
    have h5 : H ≤ √d := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le d (k j))
    have h6 : √d - H ≤ 2 * T / √d := by
      rw [le_div_iff₀ hsd]
      have h7 : √(d : ℝ) * √d = d := Real.mul_self_sqrt hdr.le
      have h8 : H * H = d - k j := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _), Nat.cast_sub (by omega)]
      have h9 : (k j : ℝ) ≤ 2 * T := by
        have : k j ≤ 2 * T := by omega
        exact_mod_cast this
      nlinarith
    change |⟪f (2 * j + 1) n, n j⟫ - √d - newY P k n j / √2| ≤ _
    have h10 : ⟪f (2 * j + 1) n, n j⟫ = L := h1
    have h11 : L - √d - newY P k n j / √2
        = -((newY P k n j - √2 * (L - H)) / √2) - (√d - H) := by field_simp; ring
    rw [h10, h11]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, abs_div, abs_of_pos h2', div_le_iff₀ h2']
      calc _ ≤ η₁ := h3
        _ ≤ η₁ * √2 := le_mul_of_one_le_right hη₁ (by linarith)
    · rw [abs_of_nonneg (by linarith)]; exact h6
  refine ⟨hH.b, hH.b₀, hH.bu, hN.α, hH.w, hH.w₀, hH.wu, fun j hj => ?_, hH.γ, fun j hj _ => hY j hj⟩
  have h3 := hY j hj
  have h4 := hN.Y j hj
  have h5 : |newY P k n j / √2| ≤ 3 / 4 * X := by
    rw [abs_div, abs_of_pos h2', div_le_iff₀ h2']
    nlinarith
  have h6 : ⟪f (2 * j + 1) n, n j⟫ - √d = (⟪f (2 * j + 1) n, n j⟫ - √d - newY P k n j / √2)
      + newY P k n j / √2 := by ring
  rw [h6]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The average likelihood ratio of an algorithm. -/
noncomputable def avgLR (x : ℕ → (ℕ → Vec d) → Vec d) (l : ℝ) (T : ℕ) (n : ℕ → Vec d) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (Real.exp (logLR (fun j => x j n) n l v T)) ∂(sphereLaw (Vec d))

/-- The probability of a bad event. -/
noncomputable def badProb (T : ℕ) (X pη : ℝ) : ℝ := (2 * T ^ 2 + 12 * T + 96) / X ^ 2 + T * pη

/-- The total error of the comparison with a single observation. -/
noncomputable def cmpErr (T K : ℕ) (d l r₀ X η₁ pη b M : ℝ) : ℝ :=
  2 * expErr d l X (X * √(mseq (l ^ 2) T)) (X * √(mseq (l ^ 2) K))
      (X * √(rseq (l ^ 2) r₀ (T - K))) (η₁ + 2 * T / √d) T
    + 2 * Real.exp (-M ^ 2 / 2) + √(badProb T X pη) * Real.exp (M ^ 4 * b ^ 2 / 2)

/-- The conditions on the parameters of the comparison. -/
structure Params (T K d : ℕ) (l r₀ X η₁ pη b M : ℝ) : Prop where
  d0 : 0 < d
  K0 : 0 < K
  l0 : 0 < l
  l1 : 1 < l ^ 2
  r1 : 1 ≤ r₀
  X4 : 4 ≤ X
  η0 : 0 ≤ η₁
  η1 : η₁ + 2 * T / √d ≤ 1
  p0 : 0 ≤ pη
  b0 : 0 < b
  M0 : 0 ≤ M
  Xd : X * √d ≤ d / 2
  rs : rseq (l ^ 2) r₀ (T - K) ≤ mseq (l ^ 2) T
  rel : relErr d l X (X * √(mseq (l ^ 2) T)) T ≤ 1 / 2
  e0 : 0 ≤ expErr d l X (X * √(mseq (l ^ 2) T)) (X * √(mseq (l ^ 2) K))
      (X * √(rseq (l ^ 2) r₀ (T - K))) (η₁ + 2 * T / √d) T
  e1 : expErr d l X (X * √(mseq (l ^ 2) T)) (X * √(mseq (l ^ 2) K))
      (X * √(rseq (l ^ 2) r₀ (T - K))) (η₁ + 2 * T / √d) T ≤ 1

/-- The normal observation built from the columns and an independent normal variable. -/
noncomputable def obs (x f : ℕ → (ℕ → Vec d) → Vec d) (P : ℕ → (ℕ → Vec d) → ℕ → Vec d) (k : ℕ → ℕ)
    (l : ℝ) (e : (ℕ → Vec d) → Vec d) (K T : ℕ) (b : ℝ) : (ℕ → Vec d) × ℝ → ℝ :=
  padded (incA x f P k l e) (incV x f l e) K T b

/-- **Lower comparison** with a single observation. -/
theorem Flow.single_lower (h : Flow T x f P k) (he : Aim T K x f P k l r₀ e) {X η₁ pη b M : ℝ}
    (hp : Params T K d l r₀ X η₁ pη b M) (hc : Coupled T P k η₁ pη)
    (hinc : Incr (stdGaussian (Vec d)) K T (incA x f P k l e) (incV x f l e) b)
    (hmass : ∫⁻ n, avgLR x l T n ∂(draws (stdGaussian (Vec d))) = 1)
    {φ : (ℕ → Vec d) → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∀ n, φ n ≤ 1) :
    ∫⁻ n, ∫⁻ s, φ n * mixLR b (obs x f P k l e K T b (n, s)) ∂(gaussianReal 0 1)
        ∂(draws (stdGaussian (Vec d)))
      ≤ ∫⁻ n, φ n * avgLR x l T n ∂(draws (stdGaussian (Vec d)))
        + ENNReal.ofReal (cmpErr T K d l r₀ X η₁ pη b M) := by
  have hX0 : 0 < X := by linarith [hp.X4]
  have hKT := he.KT
  set G : (ℕ → Vec d) × Vec d → ℝ := fun p => ⟪e p.1, p.2⟫ with hGdef
  have hG : Measurable G := Measurable.inner (𝕜 := ℝ) (he.em.comp measurable_fst) measurable_snd
  have hGn : ∀ n, ∀ F : ℝ → ℝ≥0∞, Measurable F →
      ∫⁻ g, F (G (n, g)) ∂(stdGaussian (Vec d)) = ∫⁻ r, F r ∂(gaussianReal 0 1) := fun n F hF => by
    have := lintegral_std_inner (e n) F hF
    simpa [he.en n] using this
  have hGb : ∀ g, Before K fun n => G (n, g) := fun g n n' hn => by
    simp only [hGdef, he.eb n n' hn]
  set D : (ℕ → Vec d) × Vec d → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp
    (ell (fun j => x j p.1) p.1 (fun j => f j p.1) l T p.2)) with hDdef
  have hD : Measurable D := by
    have h1 := Measurable.ell' (α := (ℕ → Vec d) × Vec d) (x := fun p j => x j p.1)
      (n := fun p => p.1) (f := fun p j => f j p.1) (g := fun p => p.2)
      (fun i => (h.xm i).comp measurable_fst) (fun i => (h.fm i).comp measurable_fst) measurable_snd
      (fun i => (measurable_pi_apply i).comp measurable_fst) l T
    exact (Real.measurable_exp.comp h1).ennreal_ofReal
  have havg : ∀ n, avgLR x l T n = ∫⁻ g, D (n, g) ∂(stdGaussian (Vec d)) := fun n =>
    (h.track n).average_eq hp.d0 l
  have hD1 : ∫⁻ p, D p ∂(pairLaw d) = 1 := by
    rw [lintegral_prod _ hD.aemeasurable, ← hmass]
    exact lintegral_congr fun n => (havg n).symm
  have hm : (1 : ℝ) ≤ mseq (l ^ 2) T := mseq_pos (sq_nonneg l) T
  set ε := expErr d l X (X * √(mseq (l ^ 2) T)) (X * √(mseq (l ^ 2) K))
      (X * √(rseq (l ^ 2) r₀ (T - K))) (η₁ + 2 * T / √d) T with hε
  set Bd : Set ((ℕ → Vec d) × Vec d) := {p | ¬ Noise T x P k X η₁ p.1 ∨ (Noise T x P k X η₁ p.1 ∧
    ¬ Hidden T K (fun j => x j p.1) p.1 (fun j => f j p.1) l (e p.1) p.2 X (mseq (l ^ 2) T)
      (mseq (l ^ 2) K) (rseq (l ^ 2) r₀ (T - K)))} with hBd
  have hp0 := hp.p0
  have hB : pairLaw d Bd ≤ ENNReal.ofReal (badProb T X pη) := by
    refine (meas_or _ (by positivity) (by positivity) (h.noise_prob hX0 hp0 hc)
      (h.hidden_prob he hp.l1 hp.r1 hX0 hp.d0)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [badProb]; field_simp; ring
  have hle : ∀ p ∉ Bd, ENNReal.ofReal (Real.exp (gexp (incA x f P k l e) (incV x f l e) K T G p - ε))
      ≤ D p := fun p hpB => by
    simp only [hBd, Set.mem_ofPred_eq, not_or, not_and, not_not] at hpB
    obtain ⟨hN, hH⟩ := hpB
    have hH := hH hN
    have hgood := h.good hp.d0 hp.X4 hp.η1 hp.η0 hN hH
    have hsz : Sizes T K X (X * √(mseq (l ^ 2) T)) (X * √(rseq (l ^ 2) r₀ (T - K)))
        (η₁ + 2 * T / √d) := by
      have := hp.η0
      refine ⟨by linarith [hp.X4], by positivity, by positivity, hp.η1, ?_, he.KT⟩
      have := Real.sqrt_le_sqrt hp.rs
      gcongr
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hgood.ell_lower hsz (h.track p.1) hp.l0 hp.l1
      hp.d0 hp.K0 (he.ef p.1) hH.nrm hp.Xd hp.rel))
  have key := compare_lower hinc hG hGn hGb hD hD1 (δ := badProb T X pη) (ε := ε) (M := M)
    (by unfold badProb; positivity) hp.e0 hp.e1 hp.M0 hB hle hφ hφ1
  rw [gexp_single hinc hG hGn hp.b0] at key
  refine key.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · refine lintegral_congr fun n => ?_
    rw [lintegral_const_mul _ (by fun_prop), havg]
  · rw [cmpErr]

end Assemble

end AdaptiveSpike
