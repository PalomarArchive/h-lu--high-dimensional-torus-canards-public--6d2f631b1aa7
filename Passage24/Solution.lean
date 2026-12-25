module

public import Passage24.Statement
public import Passage24.Proof.Assembly

/-!
# Proof of Passage24.theorem_2_4

Imports only `Passage24.Statement` and `Passage24.Proof.Assembly` (never `Passage24.Challenge`).
-/

public section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Passage24

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ E]
  (d : Data Λ E)

/-- Theorem 2.4. K is any smaller compact parameter patch on which the
folded zeros have been centred. A singleton gives the unparameterized
assertion. The two roots are real, including the permitted case l = v = 0.
The chart is fixed before the central radius. The patches are fixed before ε. -/
theorem theorem_2_4 (K : Set Λ) (k l : Λ → ℝ) (hc : IsCompact K)
    (h : ∀ μ ∈ K, strong d μ (k μ) (l μ)) :
    ∃ (a : Λ → Adapted E) (ε₁ : ℝ), 0 < ε₁ ∧ (∀ μ ∈ K, adapted d μ (a μ) ε₁) ∧
    ∀ R₀ : ℝ, 0 < R₀ →
      ∃ (ε₀ C δ ρ : ℝ), 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧ 0 < C ∧ 0 < δ ∧ 0 < ρ ∧
      ∀ μ ∈ K, ∃ p, regular (a μ).s p ∧
      ∀ ε ∈ Ioo 0 ε₀, ∃ L R A curve,
        passage (d.tube μ ε) (a μ).s ε C δ p L R A ∧
        central (a μ) p L R (k μ) ε R₀ C ρ curve ∧
        suspends (d.tube μ ε) (a μ) p L R ε R₀ δ curve A :=
  Passage24.Proof.theorem_2_4_proof d K k l hc h

end Passage24