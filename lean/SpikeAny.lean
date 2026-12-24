import SpikeSingle

/-! # The comparison for an arbitrary adaptive algorithm -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ENNReal NNReal

namespace AdaptiveSpike

variable {d : ℕ}

lemma measurable_axis {q : ℕ → (ℕ → Vec d) → Vec d} (hq : ∀ j, Measurable (q j)) (j : ℕ) :
    Measurable (axis q j) :=
  ((exposure_dir hq).meas j).comp (measurable_simR (exposure_dir hq).meas' measurable_id j)

/-- The likelihood ratio averaged over the uniform spike has mass one. -/
theorem avg_mass (hd : 0 < d) (q : ℕ → (ℕ → Vec d) → Vec d) (hq : ∀ j, Measurable (q j))
    {T : ℕ} (hT : T ≤ d) (l : ℝ) :
    ∫⁻ n, avgLR (axis q) l T n ∂(draws (stdGaussian (Vec d))) = 1 := by
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; exact hd)
  have mL : Measurable fun p : (ℕ → Vec d) × Vec d =>
      ENNReal.ofReal (Real.exp (logLR (fun j => axis q j p.1) p.1 l p.2 T)) := by
    have hx := fun j => measurable_axis hq j
    have h3 : ∀ j, Measurable fun p : (ℕ → Vec d) × Vec d => ⟪axis q j p.1, p.2⟫ := fun j =>
      Measurable.inner (𝕜 := ℝ) ((hx j).comp measurable_fst) measurable_snd
    have h4 : ∀ j, Measurable fun p : (ℕ → Vec d) × Vec d => ⟪p.1 j, axis q j p.1⟫ := fun j =>
      Measurable.inner (𝕜 := ℝ) ((measurable_pi_apply j).comp measurable_fst)
        ((hx j).comp measurable_fst)
    have h5 : ∀ j, Measurable fun p : (ℕ → Vec d) × Vec d =>
        ⟪resid (fun j => axis q j p.1) (j + 1) (p.1 j), p.2⟫ := fun j =>
      Measurable.inner (𝕜 := ℝ) ((Measurable.resid' (measurable_pi_iff.2 hx)
        (measurable_pi_apply j) (j + 1)).comp measurable_fst) measurable_snd
    unfold logLR
    fun_prop
  unfold avgLR
  rw [lintegral_lintegral_swap mL.aemeasurable]
  have h1 : ∀ᵐ v ∂(sphereLaw (Vec d)), ∫⁻ n, ENNReal.ofReal (Real.exp
      (logLR (fun j => axis q j n) n l v T)) ∂(draws (stdGaussian (Vec d))) = 1 := by
    filter_upwards [sphereLaw_norm (E := Vec d)] with v hv
    have h2 := spiked_reduction hd q hq hT l hv (fun _ => 1) measurable_const
    simpa using h2.symm
  rw [lintegral_congr_ae h1]; simp

/-- The frame of the columns, cut off after the queries at date `j`. -/
noncomputable def cutFrame (x : ℕ → (ℕ → Vec d) → Vec d) (j : ℕ) (n : ℕ → Vec d) (i : ℕ) : Vec d :=
  if i ≤ 2 * j then frame (fun j => x j n) n i else 0

lemma measurable_frame {x : ℕ → (ℕ → Vec d) → Vec d} (hx : ∀ j, Measurable (x j)) (i : ℕ) :
    Measurable fun n => frame (fun j => x j n) n i :=
  measurable_gs (a := fun n => interleave (fun j => x j n) n) (fun i => by
    unfold interleave
    split_ifs
    · exact hx _
    · exact measurable_pi_apply _) i

lemma frame_agree {x : ℕ → (ℕ → Vec d) → Vec d} {j : ℕ} (hx : ∀ i ≤ j, Before i (x i))
    {n n' : ℕ → Vec d} (hn : ∀ i < j, n i = n' i) {i : ℕ} (hi : i ≤ 2 * j) :
    frame (fun j => x j n) n i = frame (fun j => x j n') n' i :=
  gs_congr fun m hm => by
    unfold interleave
    split_ifs with h
    · exact hx _ (by omega) n n' fun u hu => hn u (by omega)
    · exact hn _ (by omega)

/-- Every adaptive algorithm gives a flow. -/
theorem flow_any {x : ℕ → (ℕ → Vec d) → Vec d} {T : ℕ} (hT : 2 * T ≤ d) (hxm : ∀ j, Measurable (x j))
    (hxb : ∀ j, Before j (x j)) (hxo : ∀ n, Ortho (fun j => x j n) T) :
    Flow T x (fun j n => frame (fun j => x j n) n j) (cutFrame x) (fun j => 2 * j + 1) := by
  have htr : ∀ n, Track T (fun j => x j n) n (frame (fun j => x j n) n) := fun n =>
    track_frame hT n (hxo n)
  have hcut : ∀ j n, resid (cutFrame x j n) (2 * j + 1)
      = resid (frame (fun j => x j n) n) (2 * j + 1) := fun j n =>
    resid_congr fun i hi => if_pos (by omega)
  exact {
    dT := hT
    track := htr
    xm := hxm
    xb := fun j _ => hxb j
    fm := fun j => measurable_frame hxm _
    fb := fun j _ n n' hn => frame_agree (j := j + 1) (fun i _ => hxb i) hn (by omega)
    Pm := fun j => by
      refine measurable_pi_iff.2 fun i => ?_
      unfold cutFrame
      split_ifs
      · exact measurable_frame hxm i
      · exact measurable_const
    Pb := fun j _ n n' hn => by
      funext i
      unfold cutFrame
      split_ifs with h
      · exact frame_agree (j := j) (fun i _ => hxb i) hn h
      · rfl
    Po := fun j hj n => ((htr n).of.mono (show 2 * j + 1 ≤ 2 * T by omega)).congr fun i hi =>
      if_pos (by omega)
    kl := fun j _ => le_rfl
    new := fun j _ n => by rw [hcut]
    Px := fun j hj n i hi => by
      rw [hcut]; exact (htr n).x_mem (by omega) (by omega) (by omega)
    Pq := fun j hj n i hi => by
      rw [hcut]; exact (htr n).q_mem (by omega) (by omega) }

lemma measurable_lead {α : Type*} [MeasurableSpace α] {x f : α → ℕ → Vec d} (hx : ∀ i, Measurable fun n => x n i)
    (hf : ∀ i, Measurable fun n => f n i) (l : ℝ) (K : ℕ) :
    Measurable fun n => lead (x n) (f n) l K := by
  unfold lead
  refine measurable_unitize.comp (measurable_longest (p := fun n => images (x n) (f n) l K) ?_ _)
  intro i
  unfold images
  exact Measurable.adj' (x := x) (q := fun n j => f n (2 * j + 1)) hx (fun j => hf _)
    (Measurable.resid' (measurable_pi_iff.2 hx) (hf i) K) l K

lemma lead_congr {x x' f f' : ℕ → Vec d} {l : ℝ} {K : ℕ} (hx : ∀ i < K, x i = x' i)
    (hf : ∀ i < 2 * K, f i = f' i) : lead x f l K = lead x' f' l K := by
  have hadj : ∀ j ≤ K, ∀ y, adj x (fun j => f (2 * j + 1)) l j y
      = adj x' (fun j => f' (2 * j + 1)) l j y := by
    intro j hj
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [adj_succ, adj_succ, ih (by omega), ih (by omega), hx j (by omega), hf _ (by omega)]
  rw [lead, lead]
  congr 1
  refine longest_congr fun i hi => ?_
  rw [images, images, hadj K le_rfl, resid_congr hx, hf i hi]

/-- The leading direction of an arbitrary algorithm. -/
theorem aim_any {x : ℕ → (ℕ → Vec d) → Vec d} {T K : ℕ} (hT : 2 * T ≤ d)
    (hxm : ∀ j, Measurable (x j)) (hxb : ∀ j, Before j (x j))
    (hxo : ∀ n, Ortho (fun j => x j n) T) (hKT : K ≤ T) (hK : 0 < K) {l : ℝ} (hl : 1 ≤ l ^ 2) :
    Aim T K x (fun j n => frame (fun j => x j n) n j) (cutFrame x) (fun j => 2 * j + 1) l
      (4 * K * √(pseq (l ^ 2) K) + 2)
      (fun n => lead (fun j => x j n) (frame (fun j => x j n) n) l K) := by
  have htr : ∀ n, Track T (fun j => x j n) n (frame (fun j => x j n) n) := fun n =>
    track_frame hT n (hxo n)
  exact {
    KT := hKT
    em := measurable_lead (x := fun n j => x j n) (f := fun n => frame (fun j => x j n) n) hxm
      (measurable_frame hxm) l K
    eb := fun n n' hn => lead_congr (fun i hi => hxb i n n' fun u hu => hn u (by omega))
      fun i hi => frame_agree (j := K) (fun i _ => hxb i) hn (by omega)
    en := fun n => (htr n).lead_norm hKT hK
    ef := fun n => (htr n).lead_mem hKT
    eP := fun j hKj hj n => by
      have hcut : resid (cutFrame x j n) (2 * j + 1)
          = resid (frame (fun j => x j n) n) (2 * j + 1) := resid_congr fun i hi => if_pos (by omega)
      rw [hcut]
      exact ((htr n).of.mono (show 2 * j + 1 ≤ 2 * T by omega)).resid_mono ((htr n).lead_mem hKT)
        (by omega)
    start := fun n y hy => (htr n).rest_start hl hKT hK hy }

end AdaptiveSpike
