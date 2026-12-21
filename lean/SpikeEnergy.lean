import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace AdaptiveSpike

/-- a is λ². x is the squared norm of the retained coefficient, t its queried part. -/
def update (a x t : ℝ) := x + (a-1)*t

def bill (a x t : ℝ) := a*t*(x-t)+(a+a^2)*t^2/2

def ceiling (a : ℝ) := (a-1)/a

theorem telescope {a : ℝ} (ha : 1 < a) (x t : ℝ) :
    2 * ceiling a * bill a x t = (update a x t)^2 - x^2 := by
  have : 0 < a := by linarith
  unfold update ceiling bill
  field_simp
  ring

theorem growth {a x t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) (hle : t ≤ x) :
    x ≤ update a x t ∧ update a x t ≤ a*x := by
  unfold update
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha) ht)
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hle)]

/-- e is accumulated energy multiplied by 2R. -/
inductive Path (a x : ℝ) : ℕ → ℝ → ℝ → Prop where
  | start : Path a x 0 x 0
  | query {n : ℕ} {u e t : ℝ} : Path a x n u e → 0 ≤ t → t ≤ u →
      Path a x (n+1) (update a u t) (e + 2*ceiling a * bill a u t)

theorem energy_bound {a x u e : ℝ} {n : ℕ} (ha : 1 < a) (hx : 0 ≤ x)
    (p : Path a x n u e) : 0 ≤ u ∧ u ≤ a^n*x ∧ e = u^2-x^2 := by
  induction p with
  | start => simp [hx]
  | @query n u e t _ ht htu ih =>
    have g := growth ha.le ht htu
    refine ⟨ih.1.trans g.1, ?_, ?_⟩
    · rw [pow_succ',mul_assoc]
      exact g.2.trans (mul_le_mul_of_nonneg_left ih.2.1 (by linarith))
    · rw [ih.2.2,telescope ha]
      ring

theorem energy_attained {a x : ℝ} (ha : 1 < a) (hx : 0 ≤ x) (n : ℕ) :
    Path a x n (a^n*x) ((a^n*x)^2-x^2) := by
  induction n with
  | zero => simpa using Path.start (a:=a) (x:=x)
  | succ n ih =>
    have p := Path.query ih (energy_bound ha hx ih).1 le_rfl
    rw [telescope ha, show update a (a^n*x) (a^n*x) = a^(n+1)*x by
        unfold update; rw [pow_succ]; ring] at p
    convert p using 1
    ring

/-- One step in simulating a predictable shift b from a budget of squared length r.
The unused scalar and emitted coordinate have orthogonal unit noise coefficients. -/
theorem split_budget {b u r : ℝ} (hr : 0 < r) (hu : u^2 = r - b^2) :
    (b/Real.sqrt r)^2 + (u/Real.sqrt r)^2 = 1 ∧
    (b/Real.sqrt r)*(u/Real.sqrt r)+(u/Real.sqrt r)*(-b/Real.sqrt r)=0 ∧
    b / Real.sqrt r * Real.sqrt r = b ∧ u / Real.sqrt r * Real.sqrt r = u := by
  have hs := Real.sqrt_pos.mpr hr
  refine ⟨?_,by ring,div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ hs.ne'⟩
  rw [div_pow,div_pow,Real.sq_sqrt hr.le,← add_div, hu]
  field_simp
  ring

end AdaptiveSpike

#print axioms AdaptiveSpike.telescope
#print axioms AdaptiveSpike.growth
#print axioms AdaptiveSpike.energy_bound
#print axioms AdaptiveSpike.energy_attained
#print axioms AdaptiveSpike.split_budget
