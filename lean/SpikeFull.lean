import SpikeTransfer

/-! # Estimates based on the whole matrix -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Module Filter Set
open scoped RealInnerProductSpace ENNReal

namespace AdaptiveSpike

variable {d : ℕ}

/-- **The squared overlap with the spike is `R` times the one with the leading eigenline**, up to a small
error in probability, for every unit vector chosen from the whole matrix. -/
theorem slip_prob {l δ ε : ℝ} (hl : 1 < l) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ Q : Flat d → Vec d, Measurable Q → (∀ Y, ‖Q Y‖ = 1) →
      ∫⁻ v, goeFlat d {W | δ < slip l v (W + l • tens v v) (Q (W + l • tens v v))} ∂(sphereLaw (Vec d))
        ≤ ENNReal.ofReal ε := by
  have hl2 : 1 < l ^ 2 := by nlinarith
  have hl0 : 0 < l := by linarith
  have hR := top_pos hl2
  obtain ⟨ρ, hρ, hρl, Y, hY10, hY⟩ := fwin_exists hl
  have hρ0 : 0 < ρ := by linarith
  have hgap : ρ + 1 / ρ < l + 1 / l := by
    have e : l + 1 / l - (ρ + 1 / ρ) = (l - ρ) * (l * ρ - 1) / (l * ρ) := by field_simp; ring
    have k1 : 1 < l * ρ := by nlinarith
    have k2 : 0 < l - ρ := by linarith
    have k3 : 0 < l * ρ - 1 := by linarith
    have : 0 < l + 1 / l - (ρ + 1 / ρ) := by rw [e]; positivity
    linarith
  set c := ρ + 1 / ρ with hc
  set γ := (l + 1 / l - c) / 4 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨D₁, hD₁⟩ := goe_norm hρ hε4
  set m := 1 + 3 / (4 * γ) with hm
  have hm0 : 0 < m := by positivity
  set N := Y + l ^ 2 + 1 / γ + 2 * m / δ + 2 * m / top l + 404 / ε
    + 4 * (1 / (l * (3 * γ)) / (top l * δ ^ 2 / 32)) / ε with hN
  obtain ⟨D₂, hD₂⟩ := scale_large N
  have n1 : 0 < 1 / γ := by positivity
  have n2 : 0 < 2 * m / δ := by positivity
  have n3 : 0 < 2 * m / top l := by positivity
  have n4 : 0 < 404 / ε := by positivity
  have n5 : 0 < 4 * (1 / (l * (3 * γ)) / (top l * δ ^ 2 / 32)) / ε := by positivity
  have n6 : 0 < l ^ 2 := by positivity
  refine ⟨max (max D₁ D₂) 1, fun d hd Q hQ hQ1 => ?_⟩
  have hd0 : 0 < d := by omega
  have hyN := hD₂ d (by omega)
  have hβ := hD₁ d (by omega)
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  set y := scale d with hy
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hyd : y ≤ d := by
    have : (d : ℝ) = y ^ 400 := (scale_pow d).symm
    rw [this]; exact le_self_pow₀ hy1 (by norm_num)
  have : Nontrivial (Vec d) := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨c1, c2⟩ := cut_spec (d := d) hl2 (by rw [← hy]; nlinarith)
  rw [← hy] at c1 c2
  have low : (d : ℝ) ≤ y * (l ^ 2) ^ cut l d := by
    have k1 : l ^ 2 * d ≤ l ^ 2 * (l ^ 2) ^ cut l d := by
      rw [← pow_succ']
      refine le_trans ?_ c2.le
      gcongr; linarith
    have k2 := le_of_mul_le_mul_left k1 n6
    calc (d : ℝ) ≤ 1 * (l ^ 2) ^ cut l d := by rw [one_mul]; exact k2
      _ ≤ _ := by gcongr
  have hw := hY d (by linarith) (cut l d) c1 low
  have t1 : 1 / y ≤ γ := by
    have : 1 / γ ≤ y := by linarith
    rw [div_le_iff₀ hγ0] at this
    rw [div_le_iff₀ hy0]; linarith
  have t2 : 1 / y + 3 * (1 / y / (4 * γ)) = m / y := by rw [hm]; field_simp
  have t3 : m / y ≤ δ / 2 := by
    have : 2 * m / δ ≤ y := by linarith
    rw [div_le_iff₀ hδ] at this
    rw [div_le_iff₀ hy0]; linarith
  have t4 : m / y ≤ top l / 2 := by
    have : 2 * m / top l ≤ y := by linarith
    rw [div_le_iff₀ hR] at this
    rw [div_le_iff₀ hy0]; linarith
  have key := slip_good hd0 hl (T := cut l d) (c := c) (τ := 1 / y) hγ0 (by rw [hγ]; linarith) (by positivity) t1 hδ
    (by rw [t2]; exact t3) (by rw [t2]; exact t4) hQ hQ1
  have h1 : ∀ᵐ v ∂(sphereLaw (Vec d)),
      goeFlat d {W | δ < slip l v (W + l • tens v v) (Q (W + l • tens v v))}
        ≤ goeFlat d {W | (v, W + l • tens v v) ∈ slipSet l (cut l d) c (1 / y) δ Q}
          + ENNReal.ofReal (ε / 4 + 101 / y) := by
    filter_upwards [sphereLaw_norm (E := Vec d)] with v hv
    refine (measure_mono fun W hW => ?_).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (hw.goodSet_prob hv hε4.le hβ)))
    by_cases hg : (v, W) ∈ goodSet d l (cut l d) (ρ + 1 / ρ) (1 / y)
    · left
      refine ⟨?_, hW⟩
      change (v, W + l • tens v v - l • tens v v) ∈ _
      rw [add_sub_cancel_right]; exact hg
    · exact Or.inr hg
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add key le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have t5 : 101 / y ≤ ε / 4 := by
    have : 404 / ε ≤ y := by linarith
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ hy0]; linarith
  have t6 : 1 / (d * l * (3 * γ)) / (top l * δ ^ 2 / 32) ≤ ε / 4 := by
    have k1 : 4 * (1 / (l * (3 * γ)) / (top l * δ ^ 2 / 32)) / ε ≤ d := by linarith
    rw [div_le_iff₀ hε] at k1
    have k2 : 1 / (d * l * (3 * γ)) / (top l * δ ^ 2 / 32) = 1 / (l * (3 * γ)) / (top l * δ ^ 2 / 32) / d := by
      field_simp
    rw [k2, div_le_iff₀ hdr]; linarith
  linarith

end AdaptiveSpike
