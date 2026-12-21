import SpikeEnergy

noncomputable section
namespace AdaptiveSpike

def odds (p : ℝ) := p / (1-p)
def share (z : ℝ) := z / (1+z)
def step (a z : ℝ) := a * share z

theorem odds_mono : StrictMonoOn odds (Set.Ico 0 1) := by
  intro x hx y hy xy
  exact (div_lt_div_iff₀ (by linarith [hx.2] : 0 < 1-x)
    (by linarith [hy.2] : 0 < 1-y)).mpr (by linarith)

theorem inverse {p : ℝ} (h : p < 1) : share (odds p) = p := by
  unfold share odds
  have : 0 < 1-p := by linarith
  have he : 1+p/(1-p) = 1/(1-p) := by field_simp; ring
  rw [he]
  field_simp

/-- One unexplored reply. H is the noise sum of squares perpendicular to the
remaining spike. The axial component is g + λβ√(1-p). -/
def project (p H b : ℝ) := p + (1-p)*b^2/(H+b^2)

theorem stay {H p : ℝ} (h : p < 1) (hH : 0 < H) (b : ℝ) :
    p ≤ project p H b ∧ project p H b < 1 := by
  have hp : 0 < 1-p := by linarith
  unfold project
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  nlinarith only [mul_pos hp hH]

theorem increment {p H : ℝ} (h : p < 1) (hH : 0 < H) (b : ℝ) :
    odds (project p H b) = odds p + b^2 / (H * (1-p)) := by
  have hp : 0 < 1-p := by linarith
  have hn := (stay h hH b).2
  have ht : 0 < 1-project p H b := by linarith
  unfold odds
  field_simp
  unfold project
  field_simp
  ring

theorem scaled_increment {p H : ℝ} (h : p < 1) (hH : 0 < H) (s g : ℝ) :
    odds (project p H (s*Real.sqrt (1-p)+g)) =
    odds p + (s + g/Real.sqrt (1-p))^2/H := by
  rw [increment h hH]
  have hp : 0 < 1-p := by linarith
  have hs := Real.sqrt_pos.mpr hp
  have he : s*Real.sqrt (1-p)+g = (s+g/Real.sqrt (1-p))*Real.sqrt (1-p) := by
    rw [add_mul,div_mul_cancel₀ _ hs.ne']
  rw [he,mul_pow,Real.sq_sqrt hp.le]
  field_simp

/-- An external direction occupying fraction u of the unexplored mass. -/
theorem external {p u : ℝ} (h : p < 1) (hu : u < 1) :
    odds (p+(1-p)*u) = odds p + (1+odds p) * odds u := by
  have hp : 0 < 1-p := by linarith
  have hv : 0 < 1-u := by linarith
  unfold odds
  rw [show 1-(p+(1-p)*u) = (1-p)*(1-u) by ring]
  field_simp
  ring

end AdaptiveSpike

#print axioms AdaptiveSpike.odds_mono
#print axioms AdaptiveSpike.inverse
#print axioms AdaptiveSpike.stay
#print axioms AdaptiveSpike.increment
#print axioms AdaptiveSpike.scaled_increment
#print axioms AdaptiveSpike.external
