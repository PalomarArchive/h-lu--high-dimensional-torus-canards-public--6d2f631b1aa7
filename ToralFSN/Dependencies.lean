module

public import I41.Common.Flow
public import PaperLib.Dynamics.Flow.Fenichel.FiberContraction
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

public section
open Filter Topology Set
open scoped ContDiff
namespace ToralFSN

theorem weakPencil (a d e j β b : ℝ) :
    (!![0, 1, 0; -a, d - b, e; 0, j, β - b]).det = a * (β - b) := by
  simp [Matrix.det_fin_three]

theorem perturbedContraction {err forcing : ℕ → ℝ} {rate : ℝ}
    (herr : ∀ n, 0 ≤ err n) (hrate : rate ∈ Ico (0 : ℝ) 1)
    (hrec : ∀ n, err (n + 1) ≤ forcing n + rate * err n)
    (hlim : Tendsto forcing atTop (𝓝 0)) : Tendsto err atTop (𝓝 0) :=
  PaperLib.Dynamics.tendsto_zero_of_le_add_mul herr hrate.1 hrate.2 hrec hlim

theorem smoothTrajectory {E Λ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    {lo hi : ℝ} (hlo : lo < 0) (hhi : 0 < hi)
    {field : Λ × E → E} {domain : Set (Λ × E)} (hop : IsOpen domain)
    (hs : ContDiffOn ℝ ∞ field domain) {base : Λ} {ref : ℝ → E}
    (hmem : ∀ t ∈ Icc lo hi, (base, ref t) ∈ domain)
    (href : ∀ t ∈ Icc lo hi, HasDerivWithinAt ref (field (base, ref t)) (Icc lo hi) t) :
    ∃ sol : I41.ParametricODESolution lo hi field domain base (ref 0) ref,
      ∀ t ∈ Ioo lo hi, ContDiffAt ℝ ∞
        (fun q : ℝ × Λ × E => sol.solMap q.2 (I41.clampIcc lo hi (hlo.le.trans hhi.le) q.1))
        (t, base, ref 0) := by
  obtain ⟨sol⟩ := I41.exists_parametricODESolution hlo.le hhi.le hop hs hmem rfl href
  exact ⟨sol, fun _ ht => I41.parametricODESolution_joint_contDiffAt hlo hhi hop hs hmem rfl href sol ht⟩

end ToralFSN
