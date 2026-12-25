module

public import Circuit32.Statement
public import Circuit32.Proof.SuspensionAndCert

/-!
# Proof of `Circuit32.theorem_3_2`

Assembles the layered proof modules under `Circuit32.Proof`:
- `BoundsAndMap`: parameter bounds, implicit angular lift `Θ_of`, graph transform
  `T_op_raw`, complete metric space `AdmissibleSpace`, Banach fixed point `H_star`,
  Picard iterates `G_seq`, and error bounds (3.7).
- `Regularity`: slope operator `S_op_at`, uniform convergence via
  `PaperLib.Dynamics.tendsto_zero_of_le_add_mul`, and `C¹` regularity of `H_star`.
- `OrbitsAndUniqueness`: `carried`, global uniqueness over arbitrary (possibly
  discontinuous) graphs, `C¹` `1`-periodic leg flight time `τ_leg`, section
  intersection, itinerary confinement, and `visits`.
- `SuspensionAndCert`: two-stage `C¹` embedded mapping-torus parametrization
  and `certificate`.
-/

public section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold

namespace Circuit32

variable {n : ℕ} [NeZero n] {S U M V : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [T2Space M] [ChartedSpace V M]

variable (c : Circuit n S U M) (d : Mixed n S U)

theorem theorem_3_2 [IsManifold 𝓘(ℝ, V) 1 M]
    (b : Bounds) (hf : isFlow c V) (hs : sections c V)
    (h1 : firstHits c) (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) :
    ∃ H, carried c H ∧ (∀ A, carried c A → A = H) ∧ step d H H ∧
      (∀ i, ContDiff ℝ 1 (H i) ∧ ∀ θ, ‖deriv (H i) θ‖ ≤ b.p) ∧
      torus c V (suspension c H) ∧
      (∀ i, suspension c H ∩ c.sectionSet i = trace c H i) ∧
      (∀ γ, itinerary c γ → Set.range γ ⊆ suspension c H ∧
        ∀ i, visits c H γ i ∧ Set.range γ ∩ c.sectionSet i ⊆ trace c H i) ∧
      certificate c d V b H :=
  ⟨Proof.H_star h3 hb,
   Proof.H_star_carried h2 h3 hb,
   fun _ hA => Proof.carried_unique h2 h3 hb hA,
   Proof.H_star_step h3 hb,
   Proof.H_star_contDiff h3 hb,
   Proof.suspension_torus hf hs h1 h2 h3 hb,
   Proof.suspension_inter_sectionSet hf hs h1 h2 h3 hb,
   fun _ hit => Proof.itinerary_properties hf hs h1 h2 h3 hb hit,
   Proof.H_star_certificate hf hs h1 h2 h3 hb⟩

end Circuit32
