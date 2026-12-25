module

public import Canard11.Statement
public import Canard11.Proof.ShrinkingToriRates

/-!
# Proof of `Canard11.theorem_1_1`

We assemble the decoupled 5D witness families `F_witness` and `G_witness`
constructed in `Canard11.Proof.*`. Both families are smooth up to `ε = 0`,
agree on the open neighborhood `D_open` of the common folded orbit `cycle_set`,
and have identical physical `ε`-jets at `ε = 0`. For every `ε ∈ (0, ε₀Val)`:
- both exhibit the exact passage cylinder `A_strip ε` between `wingZero` and
  `wingZero` across the fixed regular patches `p_patches` with slow-time
  margin `δVal = 1 / 64`;
- both share the two distinct shrinking normal tori `K₁ ε` (attracting) and
  `K₂ ε` (saddle);
- in `F_witness`, `cylinder (A_strip ε)` lies on the global invariant two-torus
  `T_global`, distinct from `K₁ ε` and `K₂ ε`;
- in `G_witness`, every trajectory starting on `cylinder (A_strip ε)` escapes
  to `g → -∞` in backward time, so every compact two-sided invariant set is
  disjoint from `cylinder (A_strip ε)`.
-/

public section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace Canard11

theorem theorem_1_1 :
    ∃ (F G : Family) (ε₀ C δ : ℝ) (D : Set Section) (P : ℝ → Section → Section)
      (cycle : Set Space) (s : Slice Section) (p : Patches) (K₁ K₂ : ℝ → Set Space)
      (A : ℝ → Strip Section),
      0 < ε₀ ∧ 0 < C ∧ 0 < δ ∧ smooth F ε₀ ∧ smooth G ε₀ ∧ flat F G ∧ agree F G ε₀ D ∧
      foldedOrbit F D P cycle ∧ foldedOrbit G D P cycle ∧
      centre F D P s ε₀ ∧ centre G D P s ε₀ ∧ regular s p ∧
      shrinks K₁ cycle ∧ shrinks K₂ cycle ∧ crossesFold A ∧
      ∀ ε ∈ Ioo 0 ε₀, ∃ L R,
        passage (tube F D P ε) s ε C δ p L R (A ε) ∧
        passage (tube G D P ε) s ε C δ p L R (A ε) ∧
        common (speed F ε) (speed G ε) (K₁ ε) (K₂ ε) ∧
        (∃ T, torus (speed F ε) T ∧ T ≠ K₁ ε ∧ T ≠ K₂ ε ∧ cylinder (A ε) ⊆ T) ∧
        ∀ K, IsCompact K → invariant (speed G ε) K → Disjoint K (cylinder (A ε)) := by
  refine ⟨Proof.F_witness, Proof.G_witness, Proof.ε₀Val, Proof.CVal, Proof.δVal,
    Proof.D_open, Proof.P_ret, Proof.cycle_set, Proof.s_slice, Proof.p_patches,
    Proof.K₁, Proof.K₂, Proof.A_strip,
    Proof.ε₀Val_pos, Proof.CVal_pos, Proof.δVal_pos,
    Proof.smooth_F_witness, Proof.smooth_G_witness, Proof.flat_F_G, Proof.agree_F_G,
    Proof.foldedOrbit_F, Proof.foldedOrbit_G,
    Proof.centre_F, Proof.centre_G, Proof.regular_s_slice,
    Proof.shrinks_K1, Proof.shrinks_K2, Proof.crossesFold_A_strip, ?_⟩
  intro ε hε
  refine ⟨Proof.wingZero, Proof.wingZero,
    Proof.passage_F hε, Proof.passage_G hε, Proof.common_K1_K2 hε, ?_, ?_⟩
  · exact ⟨Proof.T_global, Proof.torus_T_global ε,
      Proof.T_global_ne_K_circle (by linarith [hε.1]) le_rfl hε,
      Proof.T_global_ne_K_circle hε.1 (by linarith [hε.1]) hε,
      Proof.cylinder_subset_T_global ε⟩
  · exact Proof.disjoint_compact_invariant_G hε

end Canard11
