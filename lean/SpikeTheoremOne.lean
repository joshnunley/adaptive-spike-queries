import SpikeSimulate

/-! # Theorem 1: simulation of transcripts by one observation, and conversely -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

section Close

variable {S : Type*} [MeasurableSpace S]

lemma close_of_le {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (h : ∀ E : Set S, MeasurableSet E → ν E ≤ μ E + ENNReal.ofReal ε) : CloseLaws μ ν ε := by
  intro E hE
  refine ⟨?_, h E hE⟩
  have h1 := h Eᶜ hE.compl
  have h2 : ν E + ν Eᶜ = 1 := prob_add_prob_compl hE
  have h3 : μ E + μ Eᶜ = 1 := prob_add_prob_compl hE
  refine (ENNReal.add_le_add_iff_right (measure_ne_top μ Eᶜ)).1 ?_
  rw [h3, ← h2]
  calc ν E + ν Eᶜ ≤ ν E + (μ Eᶜ + ENNReal.ofReal ε) := by gcongr
    _ = _ := by ring

lemma CloseLaws.symm {μ ν : Measure S} {ε : ℝ} (h : CloseLaws μ ν ε) : CloseLaws ν μ ε :=
  fun E hE => (h E hE).symm

lemma CloseLaws.trans {μ ν ρ : Measure S} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h : CloseLaws μ ν ε)
    (h' : CloseLaws ν ρ δ) : CloseLaws μ ρ (ε + δ) := by
  intro E hE
  obtain ⟨h1, h2⟩ := h E hE
  obtain ⟨h3, h4⟩ := h' E hE
  rw [ENNReal.ofReal_add hε hδ]
  constructor
  · calc _ ≤ (ρ E + ENNReal.ofReal δ) + ENNReal.ofReal ε := h1.trans (by gcongr)
      _ = _ := by ring
  · calc _ ≤ (μ E + ENNReal.ofReal ε) + ENNReal.ofReal δ := h4.trans (by gcongr)
      _ = _ := by ring

lemma CloseLaws.mono {μ ν : Measure S} {ε δ : ℝ} (h : CloseLaws μ ν ε) (hε : ε ≤ δ) :
    CloseLaws μ ν δ := fun E hE =>
  ⟨(h E hE).1.trans (by gcongr), (h E hE).2.trans (by gcongr)⟩

lemma CloseLaws.map {S' : Type*} [MeasurableSpace S'] {μ ν : Measure S} {ε : ℝ} (h : CloseLaws μ ν ε)
    {f : S → S'} (hf : Measurable f) : CloseLaws (μ.map f) (ν.map f) ε := by
  intro E hE
  rw [Measure.map_apply hf hE, Measure.map_apply hf hE]
  exact h _ (hf hE)

lemma kernel_mixLaw (κ : Kernel ℝ S) (b : ℝ) {E : Set S} (hE : MeasurableSet E) :
    (κ ∘ₘ mixLaw b) E = ∫⁻ z, κ z E * mixLR b z ∂(gaussianReal 0 1) := by
  rw [Measure.bind_apply hE κ.aemeasurable, lintegral_mixLaw b _ (κ.measurable_coe hE)]
  simp_rw [mul_comm]

/-- Simulators see little difference between small changes of the signal. -/
lemma kernel_near (κ : Kernel ℝ S) [IsMarkovKernel κ] {b b' : ℝ} (h : b ≤ b') :
    CloseLaws (κ ∘ₘ mixLaw b) (κ ∘ₘ mixLaw b') (b' - b) := by
  refine close_of_le fun E hE => ?_
  rw [kernel_mixLaw κ _ hE, kernel_mixLaw κ _ hE]
  exact mixLR_near h (κ.measurable_coe hE) fun z => prob_le_one

lemma mixLaw_near {b b' : ℝ} (h : b ≤ b') : CloseLaws (mixLaw b) (mixLaw b') (b' - b) := by
  refine close_of_le fun E hE => ?_
  have mi : Measurable (E.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hE
  rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE, lintegral_mixLaw _ _ mi,
    lintegral_mixLaw _ _ mi]
  simp_rw [mul_comm (mixLR _ _)]
  exact mixLR_near h mi (Set.indicator_le_self' fun _ _ => zero_le)

end Close

variable {d : ℕ}

instance (A : Algorithm d) (T : ℕ) : IsProbabilityMeasure (A.nullLaw T) :=
  Measure.isProbabilityMeasure_map (A.measurable_null T).aemeasurable

/-- Keep the replies before date `T`. -/
noncomputable def cutReplies (A : Algorithm d) (T : ℕ) (p : A.Ω × (ℕ → Vec d)) : A.Ω × (ℕ → Vec d) :=
  (p.1, fun i => if i < T then p.2 i else 0)

lemma measurable_cutReplies (A : Algorithm d) (T : ℕ) : Measurable (cutReplies A T) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun i => ?_)
  split_ifs
  · fun_prop
  · exact measurable_const

lemma nullLaw_cut (A : Algorithm d) {T T' : ℕ} (h : T ≤ T') :
    (A.nullLaw T').map (cutReplies A T) = A.nullLaw T := by
  rw [Algorithm.nullLaw, Measure.map_map (measurable_cutReplies A T) (A.measurable_null T')]
  congr 1
  funext p
  simp only [Function.comp, cutReplies, Algorithm.replies]
  rw [run_truncate _ p.2 h]

lemma spikedLaw_cut (A : Algorithm d) (l : ℝ) {T T' : ℕ} (h : T ≤ T') :
    (A.spikedLaw T' l).map (cutReplies A T) = A.spikedLaw T l := by
  rw [Algorithm.spikedLaw, Measure.map_map (measurable_cutReplies A T) (A.measurable_spiked T' l)]
  congr 1
  funext p
  simp only [Function.comp, cutReplies, Algorithm.replies]
  rw [run_truncate _ (p.2.2 + l • tens p.1 p.1) h]

/-- **Simulation in the window.** A Markov kernel maps the standard normal law to the law of the
transcript under the null hypothesis, and the law of `N + b_T G²` almost to its law under a uniform
spike. -/
theorem simulate_window {a₀ l₁ l : ℝ} {T : ℕ} (h : Window a₀ l₁ l d T) (A : Algorithm d)
    [StandardBorelSpace A.Ω] :
    ∃ κ : Kernel ℝ (A.Ω × (ℕ → Vec d)), IsMarkovKernel κ ∧
      κ ∘ₘ gaussianReal 0 1 = A.nullLaw T ∧
      ∀ M : ℝ, 0 ≤ M → CloseLaws (A.spikedLaw T l) (κ ∘ₘ mixLaw (signal l d T))
        (rate a₀ l₁ d (signal l d T) M) := by
  obtain ⟨K, -, -, hK⟩ := compare_both h
  have hd0 := h.d0
  have hTd : T ≤ d := by have := h.dT; omega
  set b := signal l d T with hb
  set P : Measure (A.Ω × ((ℕ → Vec d) × ℝ)) :=
    A.ρ.prod ((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1)) with hP
  set X : A.Ω × ((ℕ → Vec d) × ℝ) → ℝ := fun p => obsOf (fun j => A.query j p.1) l K T b p.2 with hX
  set Y : A.Ω × ((ℕ → Vec d) × ℝ) → A.Ω × (ℕ → Vec d) := fun p =>
    (p.1, fresh (fun j => A.query j p.1) T p.2.1) with hY
  have mX : Measurable X := measurable_obsOf A.meas l K T b
  have mY : Measurable Y := measurable_fst.prodMk
    (Measurable.comp (g := fun p : A.Ω × (ℕ → Vec d) => fresh (fun j => A.query j p.1) T p.2)
      (f := fun p : A.Ω × ((ℕ → Vec d) × ℝ) => (p.1, p.2.1)) (measurable_fresh_joint A.meas T)
      (by fun_prop))
  have mq : ∀ ω j, Measurable (A.query j ω) := fun ω j =>
    Measurable.comp (g := fun p : A.Ω × (ℕ → Vec d) => A.query j p.1 p.2)
      (f := fun r => (ω, r)) (A.meas j) (by fun_prop)
  have : Nonempty A.Ω := A.ρ.nonempty_of_neZero
  have hN : P.map X = gaussianReal 0 1 := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF mX, hP]
    refine (lintegral_prod _ (hF.comp mX).aemeasurable).trans ?_
    have h1 : ∀ ω, ∫⁻ p, F (X (ω, p)) ∂((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1))
        = ∫⁻ r, F r ∂(gaussianReal 0 1) := fun ω => (hK _ (mq ω)).2.1 F hF
    refine (lintegral_congr h1).trans ?_
    simp
  have hN1 : condDistrib Y X P ∘ₘ gaussianReal 0 1 = condDistrib Y X P ∘ₘ (P.map X) := by rw [hN]
  have hN2 : ∀ F : ℝ → ℝ≥0∞, ∫⁻ z, F z ∂(gaussianReal 0 1) = ∫⁻ z, F z ∂(P.map X) := by
    intro F; rw [hN]
  refine ⟨condDistrib Y X P, inferInstance, ?_, fun M hM E hE => ?_⟩
  · rw [hN1, condDistrib_comp_map mX.aemeasurable mY.aemeasurable]
    refine Measure.ext fun E hE => ?_
    have mi : Measurable (E.indicator (1 : A.Ω × (ℕ → Vec d) → ℝ≥0∞)) := measurable_one.indicator hE
    rw [nullLaw_apply A T hE, ← lintegral_indicator_one hE, lintegral_map mi mY, hP]
    refine (lintegral_prod _ (mi.comp mY).aemeasurable).trans (lintegral_congr fun ω => ?_)
    have mω : Measurable fun r : ℕ → Vec d => E.indicator (1 : A.Ω × (ℕ → Vec d) → ℝ≥0∞) (ω, r) :=
      mi.comp measurable_prodMk_left
    refine Eq.trans ?_ (null_fresh hd0 (mq ω) hTd _ mω).symm
    refine (lintegral_prod _ ((mi.comp mY).comp measurable_prodMk_left).aemeasurable).trans ?_
    simp [hY]
  · have mi : Measurable (E.indicator (1 : A.Ω × (ℕ → Vec d) → ℝ≥0∞)) := measurable_one.indicator hE
    have mL := measurable_mixLR b
    have hR : (condDistrib Y X P ∘ₘ mixLaw b) E = ∫⁻ ω, ∫⁻ p, E.indicator 1 (Y (ω, p))
        * mixLR b (X (ω, p)) ∂((draws (stdGaussian (Vec d))).prod (gaussianReal 0 1)) ∂A.ρ := by
      have h1 : ∀ z, condDistrib Y X P z E * mixLR b z
          = ∫⁻ y, E.indicator 1 y * mixLR b z ∂(condDistrib Y X P z) := fun z => by
        rw [lintegral_mul_const _ mi, lintegral_indicator_one hE]
      have mg : Measurable fun x : ℝ × (A.Ω × (ℕ → Vec d)) =>
          E.indicator (1 : A.Ω × (ℕ → Vec d) → ℝ≥0∞) x.2 * mixLR b x.1 :=
        (mi.comp measurable_snd).mul (mL.comp measurable_fst)
      rw [kernel_mixLaw _ b hE, hN2]
      simp_rw [h1]
      rw [← Measure.lintegral_compProd (f := fun x : ℝ × (A.Ω × (ℕ → Vec d)) =>
          E.indicator 1 x.2 * mixLR b x.1) mg, compProd_map_condDistrib mY.aemeasurable,
        lintegral_map mg (mX.prodMk mY), hP]
      exact lintegral_prod _ (mg.comp (mX.prodMk mY)).aemeasurable
    have hL : A.spikedLaw T l E = ∫⁻ ω, ∫⁻ n, E.indicator 1 (ω, fresh (fun j => A.query j ω) T n)
        * avgLR (axis fun j => A.query j ω) l T n ∂(draws (stdGaussian (Vec d))) ∂A.ρ := by
      rw [spikedLaw_apply A T l hE, Decision.average]
      refine lintegral_congr fun ω => ?_
      exact spiked_fresh hd0 (mq ω) hTd l
        (fun r => E.indicator (1 : A.Ω × (ℕ → Vec d) → ℝ≥0∞) (ω, r)) (mi.comp measurable_prodMk_left)
    have key := fun ω => (hK _ (mq ω)).2.2 M hM
      (fun n => E.indicator 1 (ω, fresh (fun j => A.query j ω) T n))
      (mi.comp (measurable_const.prodMk (measurable_fresh (mq ω) T)))
      fun n => Set.indicator_le_self' (fun _ _ => zero_le) _
    rw [hR, hL]
    have h2 : ∀ F : A.Ω → ℝ≥0∞, ∫⁻ ω, (F ω + ENNReal.ofReal (rate a₀ l₁ d b M)) ∂A.ρ
        = ∫⁻ ω, F ω ∂A.ρ + ENNReal.ofReal (rate a₀ l₁ d b M) := fun F => by
      rw [lintegral_add_right _ measurable_const]; simp
    rw [← h2, ← h2]
    exact ⟨lintegral_mono fun ω => (key ω).2, lintegral_mono fun ω => (key ω).1⟩

/-- The Lanczos algorithm with a uniform start; its coin also contains a normal variable, which its
queries do not use. -/
noncomputable def lanczosCoin (d : ℕ) : Algorithm d where
  Ω := Vec d × ℝ
  ρ := (sphereLaw (Vec d)).prod (gaussianReal 0 1)
  query j ω r := lan ω.1 j r
  meas j := Measurable.comp (g := fun p : Vec d × (ℕ → Vec d) => lan p.1 j p.2)
    (f := fun p : (Vec d × ℝ) × (ℕ → Vec d) => (p.1.1, p.2)) (measurable_lan j) (by fun_prop)

/-- The law of the coin and the replies when the matrix has the law of `W + l • v vᵀ`. -/
noncomputable def Algorithm.pointLaw (A : Algorithm d) (T : ℕ) (l : ℝ) (v : Vec d) :
    Measure (A.Ω × (ℕ → Vec d)) :=
  (A.ρ.prod (goeFlat d)).map fun p => (p.1, A.replies T (p.2 + l • tens v v) p.1)

lemma Algorithm.measurable_point (A : Algorithm d) (T : ℕ) (l : ℝ) (v : Vec d) :
    Measurable fun p : A.Ω × Flat d => (p.1, A.replies T (p.2 + l • tens v v) p.1) :=
  Measurable.comp (g := fun p : A.Ω × Flat d => (p.1, A.replies T p.2 p.1))
    (f := fun p : A.Ω × Flat d => (p.1, p.2 + l • tens v v)) (A.measurable_null T) (by fun_prop)

instance (A : Algorithm d) (T : ℕ) (l : ℝ) (v : Vec d) : IsProbabilityMeasure (A.pointLaw T l v) :=
  Measure.isProbabilityMeasure_map (A.measurable_point T l v).aemeasurable

lemma mixLaw_zero : mixLaw 0 = gaussianReal 0 1 := by
  rw [mixLaw]
  simp only [zero_mul, add_zero]
  exact Measure.map_fst_prod.trans (by simp)

lemma Algorithm.lintegral_null (A : Algorithm d) (T : ℕ) {g : A.Ω × (ℕ → Vec d) → ℝ}
    (hg : Measurable g) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂((A.nullLaw T).map g)
      = ∫⁻ ω, ∫⁻ W, F (g (ω, A.replies T W ω)) ∂(goeFlat d) ∂A.ρ := by
  rw [lintegral_map hF hg, Algorithm.nullLaw]
  refine (lintegral_map (hF.comp hg) (A.measurable_null T)).trans ?_
  exact lintegral_prod _ ((hF.comp hg).comp (A.measurable_null T)).aemeasurable

lemma Algorithm.lintegral_point (A : Algorithm d) (T : ℕ) (l : ℝ) (v : Vec d)
    {g : A.Ω × (ℕ → Vec d) → ℝ} (hg : Measurable g) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂((A.pointLaw T l v).map g)
      = ∫⁻ ω, ∫⁻ W, F (g (ω, A.replies T (W + l • tens v v) ω)) ∂(goeFlat d) ∂A.ρ := by
  rw [lintegral_map hF hg, Algorithm.pointLaw]
  refine (lintegral_map (hF.comp hg) (A.measurable_point T l v)).trans ?_
  exact lintegral_prod _ ((hF.comp hg).comp (A.measurable_point T l v)).aemeasurable

lemma lintegral_coin [Nontrivial (Vec d)] {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (Prod.fst (α := Vec d) (β := ℝ) ω) ∂(lanczosCoin d).ρ = ∫⁻ u, f u ∂(sphereLaw (Vec d)) := by
  have mf : Measurable fun ω : Vec d × ℝ => f ω.1 := by fun_prop
  refine (lintegral_prod (μ := sphereLaw (Vec d)) (ν := gaussianReal 0 1) (fun ω => f ω.1)
    mf.aemeasurable).trans ?_
  simp

/-- The normal variable in the coin. -/
def coinNormal (d : ℕ) (p : (lanczosCoin d).Ω × (ℕ → Vec d)) : ℝ := Prod.snd (α := Vec d) (β := ℝ) p.1

lemma measurable_coinNormal (d : ℕ) : Measurable (coinNormal d) :=
  Measurable.comp (g := Prod.snd (α := Vec d) (β := ℝ)) (f := Prod.fst) measurable_snd measurable_fst

lemma lintegral_coinNormal [Nontrivial (Vec d)] {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (Prod.snd (α := Vec d) (β := ℝ) ω) ∂(lanczosCoin d).ρ = ∫⁻ z, F z ∂(gaussianReal 0 1) := by
  have mf : Measurable fun ω : Vec d × ℝ => F ω.2 := by fun_prop
  refine (lintegral_prod (μ := sphereLaw (Vec d)) (ν := gaussianReal 0 1) (fun ω => F ω.2)
    mf.aemeasurable).trans ?_
  simp

lemma coin_null [Nontrivial (Vec d)] (T : ℕ) :
    ((lanczosCoin d).nullLaw T).map (coinNormal d) = gaussianReal 0 1 := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [Algorithm.lintegral_null _ T (measurable_coinNormal d) hF, ← lintegral_coinNormal (d := d) hF]
  simp [coinNormal]

lemma coin_point [Nontrivial (Vec d)] (T : ℕ) (l : ℝ) (v : Vec d) :
    ((lanczosCoin d).pointLaw T l v).map (coinNormal d) = gaussianReal 0 1 := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [Algorithm.lintegral_point _ T l v (measurable_coinNormal d) hF, ← lintegral_coinNormal (d := d) hF]
  simp [coinNormal]

/-- The statistic of the Lanczos algorithm. -/
noncomputable def lanczosStat (d : ℕ) (l : ℝ) (K T : ℕ) (p : (lanczosCoin d).Ω × (ℕ → Vec d)) : ℝ :=
  lanStat l K T (Prod.fst (α := Vec d) (β := ℝ) p.1) p.2

lemma measurable_lanczosStat (d : ℕ) (l : ℝ) (K T : ℕ) : Measurable (lanczosStat d l K T) :=
  Measurable.comp (g := fun p : Vec d × (ℕ → Vec d) => lanStat l K T p.1 p.2)
    (f := fun p : (Vec d × ℝ) × (ℕ → Vec d) => (p.1.1, p.2)) (measurable_lanStat l K T) (by fun_prop)

lemma lanczosStat_out (l : ℝ) (K T : ℕ) (ω : (lanczosCoin d).Ω) (M : Flat d) :
    lanczosStat d l K T (ω, (lanczosCoin d).replies T M ω)
      = lanOut l K T (Prod.fst (α := Vec d) (β := ℝ) ω) M := by
  unfold lanOut; rfl

/-- **The Lanczos products yield the observation**, in the window. -/
theorem observe_window {a₀ l₁ l : ℝ} {T : ℕ} (h : Window a₀ l₁ l d T) :
    ∃ g : (lanczosCoin d).Ω × (ℕ → Vec d) → ℝ, Measurable g ∧
      ((lanczosCoin d).nullLaw T).map g = gaussianReal 0 1 ∧ ∀ M : ℝ, 0 ≤ M → ∀ v : Vec d, ‖v‖ = 1 →
        CloseLaws (((lanczosCoin d).pointLaw T l v).map g) (mixLaw (signal l d T))
          (rate a₀ l₁ d (signal l d T) M + cst a₀ l₁ / scale d) := by
  obtain ⟨K, -, -, h1, h2, h3⟩ := kry_compare h
  have hd0 := h.d0
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd0)
  have mg := measurable_lanczosStat d l K T
  have hy1 : 1 ≤ scale d := by linarith [h.y1]
  have hC0 : 0 ≤ cst a₀ l₁ := by unfold cst; positivity
  refine ⟨lanczosStat d l K T, mg, ?_, fun M hM v hv => ?_⟩
  · refine Measure.ext fun E hE => ?_
    have mi : Measurable (E.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hE
    rw [← lintegral_indicator_one hE, Algorithm.lintegral_null _ T mg mi, ← lintegral_indicator_one hE]
    simp_rw [lanczosStat_out]
    have mp : Measurable fun u : Vec d => ∫⁻ W, E.indicator (1 : ℝ → ℝ≥0∞) (lanOut l K T u W) ∂(goeFlat d) := by
      have h4 : Measurable fun u : Vec d => lanPow l l K T (E.indicator 1) u 0 :=
        Measurable.comp (g := fun p : Vec d × Vec d => lanPow l l K T (E.indicator 1) p.1 p.2)
          (f := fun u : Vec d => (u, 0)) (measurable_lanPow l l K T _ mi) (by fun_prop)
      have h5 : tens (0 : Vec d) 0 = 0 := by ext p; simp
      simpa [lanPow, h5] using h4
    refine (lintegral_coin mp).trans ?_
    have h4 : ∀ᵐ u ∂(sphereLaw (Vec d)), ∫⁻ W, E.indicator 1 (lanOut l K T u W) ∂(goeFlat d)
        = ∫⁻ z, E.indicator 1 z ∂(gaussianReal 0 1) := by
      filter_upwards [sphereLaw_norm (E := Vec d)] with u hu
      exact (h3 u hu _ mi (Set.indicator_le_self' fun _ _ => zero_le)).1
    rw [lintegral_congr_ae h4]; simp
  · have : IsProbabilityMeasure (((lanczosCoin d).pointLaw T l v).map (lanczosStat d l K T)) :=
      Measure.isProbabilityMeasure_map mg.aemeasurable
    have hr : 0 ≤ rate a₀ l₁ d (signal l d T) M := by
      have : 0 ≤ cst a₀ l₁ ^ 12 := by positivity
      unfold rate; positivity
    refine CloseLaws.trans hr (by positivity) (ν := mixLaw (√(kvar d l K T))) ?_
      ((mixLaw_near h1).mono (by linarith))
    refine close_of_le fun E hE => ?_
    have mi : Measurable (E.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hE
    have hF1 : ∀ z, E.indicator (1 : ℝ → ℝ≥0∞) z ≤ 1 := Set.indicator_le_self' fun _ _ => zero_le
    have h5 : (((lanczosCoin d).pointLaw T l v).map (lanczosStat d l K T)) E
        = ∫⁻ u, lanPow l l K T (E.indicator 1) u v ∂(sphereLaw (Vec d)) := by
      rw [← lintegral_indicator_one hE, Algorithm.lintegral_point _ T l v mg mi]
      simp_rw [lanczosStat_out]
      have mp : Measurable fun u : Vec d => lanPow l l K T (E.indicator 1) u v :=
        Measurable.comp (g := fun p : Vec d × Vec d => lanPow l l K T (E.indicator 1) p.1 p.2)
          (f := fun u : Vec d => (u, v)) (measurable_lanPow l l K T _ mi) (by fun_prop)
      exact lintegral_coin mp
    rw [h5, lan_average hd0 l l K T hv _ mi, ← lintegral_indicator_one hE, lintegral_mixLaw _ _ mi]
    have h7 : ∀ᵐ u ∂(sphereLaw (Vec d)), ∫⁻ z, mixLR (√(kvar d l K T)) z * E.indicator 1 z
          ∂(gaussianReal 0 1)
        ≤ ∫⁻ w, lanPow l l K T (E.indicator 1) u w ∂(sphereLaw (Vec d))
          + ENNReal.ofReal (rate a₀ l₁ d (signal l d T) M) := by
      filter_upwards [sphereLaw_norm (E := Vec d)] with u hu
      have h8 := (h3 u hu _ mi hF1).2 M hM
      simpa only [mul_comm] using h8
    have h9 := lintegral_mono_ae h7
    rw [lintegral_add_right _ measurable_const] at h9
    simpa using h9

/-- **Theorem 1, simulation.** Uniformly over strengths in a compact range above the threshold and over
horizons `T` with `b_T ≤ B`: a Markov kernel maps the standard normal law to the law of the coin and the
transcript of any adaptive algorithm under the null hypothesis, and maps the law of `N + b_T G²` to its
law under a uniform spike, up to a total variation error `ε`. Conversely, a function of the Lanczos
transcript has the standard normal law under the null hypothesis and, for every unit spike, the law of
`N + b_T G²` up to `ε`. -/
theorem testing_simulation {a₀ : ℝ} (ha₀ : 1 < a₀) (l₁ B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ l, 0 < l → a₀ ≤ l ^ 2 → l ≤ l₁ → ∀ T, signal l d T ≤ B →
      (∀ A : Algorithm d, StandardBorelSpace A.Ω → ∃ κ : Kernel ℝ (A.Ω × (ℕ → Vec d)),
        IsMarkovKernel κ ∧ κ ∘ₘ gaussianReal 0 1 = A.nullLaw T ∧
        CloseLaws (A.spikedLaw T l) (κ ∘ₘ mixLaw (signal l d T)) ε) ∧
      ∃ g : (lanczosCoin d).Ω × (ℕ → Vec d) → ℝ, Measurable g ∧
        ((lanczosCoin d).nullLaw T).map g = gaussianReal 0 1 ∧ ∀ v : Vec d, ‖v‖ = 1 →
          CloseLaws (((lanczosCoin d).pointLaw T l v).map g) (mixLaw (signal l d T)) ε := by
  obtain ⟨M, hM0, D₁, hD₁⟩ := rate_small a₀ l₁ (max B ε) (show 0 < ε / 4 by positivity)
  obtain ⟨D₂, hD₂⟩ := regimes l₁ B ha₀ (show 0 < ε / 4 by positivity)
  obtain ⟨D₃, hD₃⟩ := scale_large (4 * cst a₀ l₁ / ε + 1)
  refine ⟨max D₁ (max D₂ D₃), fun d hd l hl0 hl hl₁ T hB => ?_⟩
  obtain ⟨hd0, hreg⟩ := hD₂ d ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
  have hd₁ := hD₁ d ((le_max_left _ _).trans hd)
  have hd₃ := hD₃ d ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have hl1 : 1 < l ^ 2 := by linarith
  have hC0 : 0 ≤ cst a₀ l₁ := by unfold cst; positivity
  have hy0 : 0 < scale d := lt_of_lt_of_le (by positivity) hd₃
  have hcy : cst a₀ l₁ / scale d ≤ ε / 4 := by
    rw [div_le_iff₀ hy0]
    have h1 : 4 * cst a₀ l₁ / ε ≤ scale d := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith
  obtain ⟨r1, r2⟩ := hreg l hl0 hl hl₁ T
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd0)
  have hs0 : ∀ T, 0 ≤ signal l d T := fun T => (signal_pos (T := T) hl1 hd0).le
  by_cases h1 : (l ^ 2) ^ T ≤ scale d ^ 80
  · obtain ⟨T', hT', hw, hs⟩ := r1 h1
    have hr := hd₁ _ (hs0 T') (hs.trans (by linarith [le_max_right B ε]))
    have hmon := signal_mono (d := d) hl1 hT'
    constructor
    · intro A hA
      obtain ⟨κ, h2, h3, h4⟩ := simulate_window hw A
      have mc := measurable_cutReplies A T
      have : IsMarkovKernel (κ.map (cutReplies A T)) := Kernel.IsMarkovKernel.map κ mc
      refine ⟨κ.map (cutReplies A T), this, ?_, ?_⟩
      · rw [← Measure.map_comp _ _ mc, h3, nullLaw_cut A hT']
      · have h5 := (h4 M hM0).map mc
        rw [spikedLaw_cut A l hT', Measure.map_comp _ _ mc] at h5
        have hr0 : 0 ≤ rate a₀ l₁ d (signal l d T') M := by
          have : 0 ≤ cst a₀ l₁ ^ 12 := by positivity
          unfold rate; positivity
        refine (h5.trans hr0 (by linarith) (kernel_near _ hmon).symm).mono ?_
        linarith [hs0 T]
    · refine ⟨coinNormal d, measurable_coinNormal d, coin_null T, fun v hv => ?_⟩
      · rw [coin_point, ← mixLaw_zero]
        refine (mixLaw_near (hs0 T)).mono ?_
        linarith
  · have hw := r2 (not_le.1 h1) hB
    have hr := hd₁ _ (hs0 T) (hB.trans (le_max_left _ _))
    constructor
    · intro A hA
      obtain ⟨κ, h2, h3, h4⟩ := simulate_window hw A
      exact ⟨κ, h2, h3, (h4 M hM0).mono (by linarith)⟩
    · obtain ⟨g, h2, h3, h4⟩ := observe_window hw
      exact ⟨g, h2, h3, fun v hv => (h4 M hM0 v hv).mono (by linarith)⟩

end AdaptiveSpike
