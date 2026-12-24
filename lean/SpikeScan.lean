import SpikeCorr
import SpikeMills

/-! # One sequential test for every strength -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

namespace AdaptiveSpike

variable {d : ℕ}

/-- The strength in the interval whose signal reaches order one near date `t`. -/
noncomputable def tuned (p q : ℝ) (d t : ℕ) : ℝ := max p (min q (Real.exp (Real.log d / (4 * t))))

lemma le_tuned (p q : ℝ) (d t : ℕ) : p ≤ tuned p q d t := le_max_left _ _

/-- The last date of the scan. -/
noncomputable def horizon (p : ℝ) (d : ℕ) : ℕ := ⌊Real.log d / (2 * Real.log p)⌋₊

/-- **The scan.** At date `0` the test raises an alarm if the normal variable of the coin is at least `c`.
At each date `t` of the scan it raises an alarm if the statistic of the first `t` Lanczos products, tuned
to the strength `tuned p q d t`, exceeds `√(2 log log d)`. -/
noncomputable def scan (p q c : ℝ) (d : ℕ) : Monitor (lanczosCoin d) where
  alarm t := if t = 0 then {x | c ≤ coinNormal d x}
    else if t ∈ Finset.Icc 2 (horizon p d) then {x | bar d < lanczosStat d (tuned p q d t) 1 t x} else ∅
  meas t := by
    split_ifs
    · exact measurableSet_le measurable_const (measurable_coinNormal d)
    · exact measurableSet_lt measurable_const (measurable_lanczosStat d _ 1 t)
    · exact MeasurableSet.empty

section Null

lemma lanczosStat_null {g : ℝ} {K T : ℕ} (hT : 2 * T ≤ d) (hK0 : 0 < K) (hK : K < T) (h0 : 0 < g)
    (hg : 1 < g ^ 2) : ((lanczosCoin d).nullLaw T).map (lanczosStat d g K T) = gaussianReal 0 1 := by
  have hd0 : 0 < d := by omega
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd0)
  have mg := measurable_lanczosStat d g K T
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [Algorithm.lintegral_null _ T mg hF]
  simp_rw [lanczosStat_out]
  have mp : Measurable fun u : Vec d => ∫⁻ W, F (lanOut g K T u W) ∂(goeFlat d) := by
    have h4 : Measurable fun u : Vec d => lanPow g g K T F u 0 :=
      Measurable.comp (g := fun p : Vec d × Vec d => lanPow g g K T F p.1 p.2)
        (f := fun u : Vec d => (u, 0)) (measurable_lanPow g g K T _ hF) (by fun_prop)
    have h5 : tens (0 : Vec d) 0 = 0 := by ext p; simp
    simpa [lanPow, h5] using h4
  refine (lintegral_coin mp).trans ?_
  have h4 : ∀ᵐ u ∂(sphereLaw (Vec d)), ∫⁻ W, F (lanOut g K T u W) ∂(goeFlat d)
      = ∫⁻ z, F z ∂(gaussianReal 0 1) := by
    filter_upwards [sphereLaw_norm (E := Vec d)] with u hu
    exact null_law u hT hK0 hK h0 hg hu hF
  rw [lintegral_congr_ae h4]; simp

lemma Algorithm.null_event (A : Algorithm d) (T : ℕ) {f : A.Ω × (ℕ → Vec d) → ℝ} (hf : Measurable f)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (A.ρ.prod (goeFlat d)) {x | f (x.1, A.replies T x.2 x.1) ∈ S} = ((A.nullLaw T).map f) S := by
  rw [Measure.map_apply hf hS, Algorithm.nullLaw, Measure.map_apply (A.measurable_null T) (hf hS)]
  rfl

lemma coin_event (T : ℕ) (hd : 0 < d) (c : ℝ) :
    ((lanczosCoin d).ρ.prod (goeFlat d)) {x | c ≤ coinNormal d (x.1, (lanczosCoin d).replies T x.2 x.1)}
      = tailProb c := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  have h := (lanczosCoin d).null_event T (measurable_coinNormal d) (measurableSet_ge c)
  rw [coin_null] at h
  exact h

/-- The scan rarely raises a false alarm after date `0`. -/
theorem scan_false {p : ℝ} (hp : 1 < p) (q c : ℝ) (hd : 0 < d) (hN : 2 * horizon p d ≤ d) :
    (scan p q c d).falseAlarm ≤ tailProb c + horizon p d * tailProb (bar d) := by
  set μ := (lanczosCoin d).ρ.prod (goeFlat d) with hμ
  have h1 : {x : (lanczosCoin d).Ω × Flat d |
      ∃ t, (x.1, (lanczosCoin d).replies t x.2 x.1) ∈ (scan p q c d).alarm t}
      ⊆ {x | c ≤ coinNormal d (x.1, (lanczosCoin d).replies 0 x.2 x.1)}
        ∪ ⋃ t ∈ Finset.Icc 2 (horizon p d), {x | bar d < lanczosStat d (tuned p q d t) 1 t
          (x.1, (lanczosCoin d).replies t x.2 x.1)} := by
    rintro x ⟨t, ht⟩
    by_cases h0 : t = 0
    · subst h0
      exact Or.inl ht
    · by_cases h2 : t ∈ Finset.Icc 2 (horizon p d)
      · refine Or.inr (Set.mem_biUnion h2 ?_)
        simp only [scan, if_neg h0, if_pos h2] at ht
        exact ht
      · simp only [scan, if_neg h0, if_neg h2] at ht
        exact ht.elim
  refine (measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add (coin_event 0 hd c).le ?_))
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h2 : ∀ t ∈ Finset.Icc 2 (horizon p d), μ {x | bar d < lanczosStat d (tuned p q d t) 1 t
      (x.1, (lanczosCoin d).replies t x.2 x.1)} ≤ tailProb (bar d) := fun t ht => by
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 ht
    have h5 := le_tuned p q d t
    have h6 := (lanczosCoin d).null_event t (measurable_lanczosStat d (tuned p q d t) 1 t)
      (measurableSet_lt (measurable_const (a := bar d)) measurable_id)
    rw [lanczosStat_null (by omega) one_pos (by omega) (by linarith)
      (one_lt_pow₀ (hp.trans_le h5) two_ne_zero)] at h6
    refine h6.le.trans (measure_mono fun z hz => ?_)
    exact le_of_lt (Set.mem_ofPred_eq ▸ hz)
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  gcongr
  omega

end Null

section Detect

/-- The coin and one date of the scan detect the spike independently. -/
theorem scan_detect {p : ℝ} (q c l : ℝ) (hd : 0 < d) {T : ℕ} (hT : T ∈ Finset.Icc 2 (horizon p d)) (v : Vec d) :
    tailProb c + gaussianReal 0 1 {z | c ≤ z}ᶜ
        * ∫⁻ u, lanPow l (tuned p q d T) 1 T ({z : ℝ | bar d < z}.indicator 1) u v ∂(sphereLaw (Vec d))
      ≤ (scan p q c d).detect T l v := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  set A := lanczosCoin d with hA
  set g := tuned p q d T with hg
  set F : ℝ → ℝ≥0∞ := {z : ℝ | bar d < z}.indicator 1 with hF
  have mS : MeasurableSet {z : ℝ | bar d < z} := measurableSet_lt measurable_const measurable_id
  have mF : Measurable F := measurable_one.indicator mS
  have mC : MeasurableSet {z : ℝ | c ≤ z} := measurableSet_ge c
  set E : Set (A.Ω × (ℕ → Vec d)) := {x | c ≤ coinNormal d x} ∪ {x | bar d < lanczosStat d g 1 T x} with hE
  have mE : MeasurableSet E := (measurableSet_le measurable_const (measurable_coinNormal d)).union
    (measurableSet_lt measurable_const (measurable_lanczosStat d g 1 T))
  have hT' := Finset.mem_Icc.1 hT
  have h1 : {x : A.Ω × Flat d | (x.1, A.replies T (x.2 + l • tens v v) x.1) ∈ E}
      ⊆ {x | ∃ t ≤ T, (x.1, A.replies t (x.2 + l • tens v v) x.1) ∈ (scan p q c d).alarm t} := by
    rintro x (hx | hx)
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [scan, if_pos]
      exact hx
    · refine ⟨T, le_rfl, ?_⟩
      simp only [scan, if_neg (by omega : T ≠ 0), if_pos hT]
      exact hx
  refine le_trans (le_of_eq ?_) (measure_mono h1)
  have h2 : (A.ρ.prod (goeFlat d)) {x | (x.1, A.replies T (x.2 + l • tens v v) x.1) ∈ E}
      = ∫⁻ ω, ∫⁻ W, E.indicator 1 (ω, A.replies T (W + l • tens v v) ω) ∂(goeFlat d) ∂A.ρ := by
    have mE' := A.measurable_point T l v mE
    have h3 : ∀ x : A.Ω × Flat d, {x : A.Ω × Flat d | (x.1, A.replies T (x.2 + l • tens v v) x.1) ∈ E}.indicator
        (1 : A.Ω × Flat d → ℝ≥0∞) x = E.indicator 1 (x.1, A.replies T (x.2 + l • tens v v) x.1) := fun x => rfl
    refine (lintegral_indicator_one mE').symm.trans ?_
    refine (lintegral_prod _ (measurable_one.indicator mE').aemeasurable).trans ?_
    exact lintegral_congr fun ω => lintegral_congr fun W => h3 (ω, W)
  rw [h2]
  have mP : Measurable fun u : Vec d => lanPow l g 1 T F u v :=
    Measurable.comp (g := fun p : Vec d × Vec d => lanPow l g 1 T F p.1 p.2)
      (f := fun u : Vec d => (u, v)) (measurable_lanPow l g 1 T _ mF) (by fun_prop)
  have h4 : ∀ ω : A.Ω, ∫⁻ W, E.indicator (1 : A.Ω × (ℕ → Vec d) → ℝ≥0∞)
        (ω, A.replies T (W + l • tens v v) ω) ∂(goeFlat d)
      = {z : ℝ | c ≤ z}.indicator 1 (Prod.snd (α := Vec d) (β := ℝ) ω)
        + {z : ℝ | c ≤ z}ᶜ.indicator 1 (Prod.snd (α := Vec d) (β := ℝ) ω)
          * lanPow l g 1 T F (Prod.fst (α := Vec d) (β := ℝ) ω) v := by
    intro ω
    by_cases hω : c ≤ Prod.snd (α := Vec d) (β := ℝ) ω
    · have h5 : ∀ W, E.indicator (1 : A.Ω × (ℕ → Vec d) → ℝ≥0∞)
          (ω, A.replies T (W + l • tens v v) ω) = 1 := fun W => by
        have h7 : (ω, A.replies T (W + l • tens v v) ω) ∈ E := Or.inl hω
        rw [Set.indicator_of_mem h7, Pi.one_apply]
      simp_rw [h5]
      rw [Set.indicator_of_mem (s := {z : ℝ | c ≤ z}) hω, 
        Set.indicator_of_notMem (s := {z : ℝ | c ≤ z}ᶜ) (fun h => h hω)]
      simp
    · have h5 : ∀ W, E.indicator (1 : A.Ω × (ℕ → Vec d) → ℝ≥0∞) (ω, A.replies T (W + l • tens v v) ω)
          = F (lanOut g 1 T (Prod.fst (α := Vec d) (β := ℝ) ω) (W + l • tens v v)) := fun W => by
        rw [← lanczosStat_out, hF]
        by_cases h6 : bar d < lanczosStat d g 1 T (ω, A.replies T (W + l • tens v v) ω)
        · rw [Set.indicator_of_mem (s := {z : ℝ | bar d < z}) h6]
          have h7 : (ω, A.replies T (W + l • tens v v) ω) ∈ E := Or.inr h6
          rw [Set.indicator_of_mem h7, Pi.one_apply, Pi.one_apply]
        · rw [Set.indicator_of_notMem (s := {z : ℝ | bar d < z}) h6]
          refine Set.indicator_of_notMem ?_ _
          rintro (h7 | h7)
          · exact hω h7
          · exact h6 h7
      simp_rw [h5]
      rw [Set.indicator_of_notMem (s := {z : ℝ | c ≤ z}) hω, Set.indicator_of_mem (s := {z : ℝ | c ≤ z}ᶜ) hω,
        zero_add, Pi.one_apply, one_mul, lanPow]
  simp_rw [h4]
  symm
  have m1 : Measurable ({z : ℝ | c ≤ z}.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator mC
  have m2 : Measurable ({z : ℝ | c ≤ z}ᶜ.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator mC.compl
  have m3 : Measurable fun x : Vec d × ℝ => {z : ℝ | c ≤ z}.indicator (1 : ℝ → ℝ≥0∞) x.2
      + {z : ℝ | c ≤ z}ᶜ.indicator 1 x.2 * lanPow l g 1 T F x.1 v :=
    (m1.comp measurable_snd).add ((m2.comp measurable_snd).mul (mP.comp measurable_fst))
  refine (lintegral_prod (μ := sphereLaw (Vec d)) (ν := gaussianReal 0 1)
    (fun x => {z : ℝ | c ≤ z}.indicator (1 : ℝ → ℝ≥0∞) x.2
      + {z : ℝ | c ≤ z}ᶜ.indicator 1 x.2 * lanPow l g 1 T F x.1 v) m3.aemeasurable).trans ?_
  have h6 : ∀ u : Vec d, ∫⁻ z, ({z : ℝ | c ≤ z}.indicator (1 : ℝ → ℝ≥0∞) z
      + {z : ℝ | c ≤ z}ᶜ.indicator 1 z * lanPow l g 1 T F u v) ∂(gaussianReal 0 1)
      = tailProb c + gaussianReal 0 1 {z | c ≤ z}ᶜ * lanPow l g 1 T F u v := fun u => by
    rw [lintegral_add_left m1, lintegral_mul_const _ m2, lintegral_indicator_one mC,
      lintegral_indicator_one mC.compl]
    rfl
  simp_rw [h6]
  rw [lintegral_add_left measurable_const, lintegral_const_mul _ mP]
  simp

end Detect

end AdaptiveSpike
