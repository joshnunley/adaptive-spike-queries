import SpikeIterate

noncomputable section
namespace AdaptiveSpike

variable {a x y q e L δ c : ℝ}

/-- Upper half of the comparison after translation. -/
theorem comparison (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 0 ≤ e) (hd : 0 ≤ δ) (h : x-y ≤ e) (x' : ℝ)
    (hu : x' ≤ step a x + δ*x + L) :
    x'-step a y ≤ (a+δ)*e + δ*y + L := by
  linarith only [hu, step_error ha hx hy he h, mul_le_mul_of_nonneg_left h hd]

theorem comparison_abs (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : 0 ≤ e) (hd : 0 ≤ δ) (h : |x-y| ≤ e) (x' : ℝ)
    (hu : |x'-step a x| ≤ δ*x+L) :
    |x'-step a y| ≤ (a+δ)*e + δ*y + L := by
  have u := (abs_le.mp h).2
  have l : y-x ≤ e := by linarith [(abs_le.mp h).1]
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  rw [abs_le]
  constructor
  · linarith only [h1,step_error ha hy hx he l,mul_le_mul_of_nonneg_left u hd]
  · exact comparison ha hx hy he hd u _ (by linarith)

theorem orbit_cap (ha : 0 ≤ a) (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ orbit a c n ∧ orbit a c n ≤ a^n*c := by
  induction n with
  | zero => simp [orbit,hc]
  | succ n ih =>
    obtain ⟨h,_,b⟩ := step_bound ha ih.1
    rw [orbit,pow_succ',mul_assoc]
    exact ⟨h, b.trans (mul_le_mul_of_nonneg_left ih.2 ha)⟩

/-- Iterated perturbation bound. B is the sum of the additive error and
δ times the absolute initial shift. This formulation accepts stopped prefixes. -/
theorem accumulate {B : ℝ} (ha : 1 ≤ a) (hd : 0 ≤ δ) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (error : ℕ → ℝ) (hz : error 0 = 0) (n : ℕ)
    (h : ∀ i < n, error (i+1) ≤ (a+δ)*error i + δ*orbit a c i + B) :
    error n ≤ (a+δ)^n*n*(δ*c+B) := by
  have b : 0 ≤ a := by linarith
  have add : 1 ≤ a+δ := by linarith
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    have hi := ih fun i hlt => h i (by omega)
    have hp : a^n ≤ (a+δ)^(n+1) :=
      (pow_le_pow_left₀ b (le_add_of_nonneg_right hd) n).trans (pow_le_pow_right₀ add (by omega))
    have hq : orbit a c n ≤ (a+δ)^(n+1)*c :=
      (orbit_cap b hc n).2.trans (mul_le_mul_of_nonneg_right hp hc)
    have hb := le_mul_of_one_le_left hB (one_le_pow₀ add (n:=n+1))
    apply (h n (by omega)).trans
    push_cast
    calc
      _ ≤ (a+δ)*((a+δ)^n*n*(δ*c+B)) + δ*((a+δ)^(n+1)*c)+(a+δ)^(n+1)*B :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity))
          (mul_le_mul_of_nonneg_left hq hd)) hb
      _ = _ := by rw [pow_succ]; ring

theorem limiting_fraction {a y : ℝ} (ha : 1 < a) (hy : 0 ≤ y) :
    (y/ceiling a^2)/(1+(y/ceiling a^2)/ceiling a)
         = ceiling a*y/(ceiling a^3+y) := by
  have hh : 0 < ceiling a :=
    div_pos (sub_pos.mpr ha) (zero_lt_one.trans ha)
  field_simp

end AdaptiveSpike

#print axioms AdaptiveSpike.comparison
#print axioms AdaptiveSpike.comparison_abs
#print axioms AdaptiveSpike.orbit_cap
#print axioms AdaptiveSpike.accumulate
#print axioms AdaptiveSpike.limiting_fraction
