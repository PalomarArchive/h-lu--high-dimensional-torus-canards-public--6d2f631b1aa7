module
public import Mathlib.Analysis.Normed.Field.Basic
public section
open Filter Topology
/-- Environment check only. A perturbed scalar contraction tends to zero. -/
theorem canard_environment_test {u b : ℕ → ℝ} {a : ℝ}
    (hu : ∀ i, 0 ≤ u i) (ha : 0 ≤ a) (ha' : a < 1)
    (hs : ∀ i, u (i+1) ≤ b i + a * u i) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by sorry
