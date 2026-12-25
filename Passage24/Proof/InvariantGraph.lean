module

public import Passage24.Proof.CentreManifold

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two-map fixed-base fiber contraction and global `C^r` invariant graph theorem

Module 2a of the proof of `Passage24.theorem_2_4`:
1. Uniform limit of uniformly continuous maps is uniformly continuous; Banach perturbation
   homeomorphism `ξ ↦ C ξ + g ξ` with Lipschitz inverse and stability bound.
2. Two-map fixed-base affine fiber contraction (`contDiffBounded_of_twoMap_affineFixedPoint`).
3. Two-map fixed-base nonlinear fiber contraction (`contDiffBounded_of_twoMap_compFixedPoint`).
4. Global `C^r` invariant graph theorem (`exists_global_invariant_graph`) allowing `Subsingleton E_u`
   (serving both the centre manifold and the flow graph `m̄_σ` of Lemma 8.1).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric BoundedContinuousFunction
open scoped ContDiff NNReal

namespace Passage24.Proof

/-! ### Section 1: Uniform continuity and Banach perturbation homeomorphism -/

/-- A uniform limit of uniformly continuous maps is uniformly continuous. -/
lemma uniformContinuous_of_tendstoUniformly {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β]
    {F : ℕ → α → β} {f : α → β}
    (hF : ∀ n, UniformContinuous (F n))
    (hunif : TendstoUniformly F f atTop) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hunif) (ε / 3) (by positivity) |>.exists
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp (hF N) (ε / 3) (by positivity)
  exact ⟨δ, hδ, fun {a b} hab => by
    have h1 : dist (f a) (F N a) < ε / 3 := hN a
    have h2 : dist (F N a) (F N b) < ε / 3 := huc hab
    have h3 : dist (F N b) (f b) < ε / 3 := by rw [dist_comm]; exact hN b
    linarith [dist_triangle4 (f a) (F N a) (F N b) (f b)]⟩

/-- `BoundedContinuousFunction.dist_le_iff_of_nonneg` convenience. -/
lemma bcf_dist_le_of_forall {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    {f g : α →ᵇ β} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, dist (f x) (g x) ≤ C) :
    dist f g ≤ C :=
  (BoundedContinuousFunction.dist_le hC).mpr h

/-- Uniform convergence of a sequence of `α →ᵇ β` in the sup metric implies `TendstoUniformly`. -/
lemma tendstoUniformly_of_tendsto_bcf {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    {F : ℕ → α →ᵇ β} {f : α →ᵇ β} (h : Tendsto F atTop (𝓝 f)) :
    TendstoUniformly (fun n x => F n x) (fun x => f x) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
  rw [dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hN n hn)

/-- The subset `{f : α →ᵇ β | UniformContinuous f}` is closed in `α →ᵇ β`. -/
lemma isClosed_uniformContinuous_bcf {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] :
    IsClosed {f : α →ᵇ β | UniformContinuous f} := by
  rw [← isSeqClosed_iff_isClosed]
  intro F f hF htend
  exact uniformContinuous_of_tendstoUniformly hF (tendstoUniformly_of_tendsto_bcf htend)

/-- Perturbing an invertible continuous linear map `C : E ≃L[ℝ] E` with `‖C⁻¹‖ ≤ μ` by a
globally `β`-Lipschitz map `g : E → E` with `β * μ < 1` gives a global homeomorphism `ψ`
whose inverse is Lipschitz with constant `μ / (1 - β * μ)`. -/
theorem exists_homeomorph_perturbation {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : E ≃L[ℝ] E) {μ β : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    (hCinv : ‖C.symm.toContinuousLinearMap‖ ≤ μ) (hβμ : β * μ < 1)
    {g : E → E} (hg_lip : ∀ x y, ‖g x - g y‖ ≤ β * ‖x - y‖) :
    ∃ ψ : E ≃ₜ E,
      (∀ x, ψ x = C x + g x) ∧
      (∀ y₁ y₂, ‖ψ.symm y₁ - ψ.symm y₂‖ ≤ (μ / (1 - β * μ)) * ‖y₁ - y₂‖) := by
  have h1q : 0 < 1 - β * μ := sub_pos.mpr hβμ
  let q : ℝ≥0 := ⟨β * μ, by positivity⟩
  have hq_lt : q < 1 := hβμ
  have hcontr : ∀ y : E, ContractingWith q (fun x => C.symm (y - g x)) := fun y =>
    ⟨hq_lt, LipschitzWith.of_dist_le_mul fun x₁ x₂ => by
      simp only [dist_eq_norm]
      have hsub : C.symm (y - g x₁) - C.symm (y - g x₂) = C.symm (g x₂ - g x₁) := by
        rw [← map_sub]; congr 1; abel
      rw [hsub]
      calc ‖C.symm (g x₂ - g x₁)‖
          ≤ ‖C.symm.toContinuousLinearMap‖ * ‖g x₂ - g x₁‖ :=
            C.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ μ * (β * ‖x₂ - x₁‖) :=
            mul_le_mul hCinv (hg_lip x₂ x₁) (norm_nonneg _) hμ
        _ = β * μ * ‖x₁ - x₂‖ := by rw [norm_sub_rev x₂ x₁]; ring⟩
  let invFun : E → E := fun y => (hcontr y).fixedPoint (fun x => C.symm (y - g x))
  have hright : ∀ y, C (invFun y) + g (invFun y) = y := fun y => by
    have hfix : C.symm (y - g (invFun y)) = invFun y :=
      (hcontr y).fixedPoint_isFixedPt
    have := congrArg C hfix
    rw [C.apply_symm_apply] at this
    calc C (invFun y) + g (invFun y) = (y - g (invFun y)) + g (invFun y) := by rw [this]
      _ = y := sub_add_cancel _ _
  have hleft : ∀ x, invFun (C x + g x) = x := fun x => by
    have hfix : C.symm ((C x + g x) - g x) = x := by simp
    exact ((hcontr (C x + g x)).fixedPoint_unique hfix).symm
  have hinv_lip : ∀ y₁ y₂, ‖invFun y₁ - invFun y₂‖ ≤ (μ / (1 - β * μ)) * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    have h1 : invFun y₁ - invFun y₂ =
        C.symm ((y₁ - y₂) - (g (invFun y₁) - g (invFun y₂))) := by
      have e1 : invFun y₁ = C.symm (y₁ - g (invFun y₁)) :=
        ((hcontr y₁).fixedPoint_isFixedPt).symm
      have e2 : invFun y₂ = C.symm (y₂ - g (invFun y₂)) :=
        ((hcontr y₂).fixedPoint_isFixedPt).symm
      conv_lhs => rw [e1, e2]
      rw [← map_sub]
      exact congrArg C.symm (by abel)
    have h2 : ‖invFun y₁ - invFun y₂‖ ≤
        μ * ‖y₁ - y₂‖ + (β * μ) * ‖invFun y₁ - invFun y₂‖ := by
      conv_lhs => rw [h1]
      calc ‖C.symm ((y₁ - y₂) - (g (invFun y₁) - g (invFun y₂)))‖
          ≤ μ * ‖(y₁ - y₂) - (g (invFun y₁) - g (invFun y₂))‖ :=
            (C.symm.toContinuousLinearMap.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hCinv (norm_nonneg _))
        _ ≤ μ * (‖y₁ - y₂‖ + ‖g (invFun y₁) - g (invFun y₂)‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) hμ
        _ ≤ μ * (‖y₁ - y₂‖ + β * ‖invFun y₁ - invFun y₂‖) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (hg_lip _ _)) hμ
        _ = μ * ‖y₁ - y₂‖ + (β * μ) * ‖invFun y₁ - invFun y₂‖ := by ring
    have h3 : (1 - β * μ) * ‖invFun y₁ - invFun y₂‖ ≤ μ * ‖y₁ - y₂‖ := by linarith
    calc ‖invFun y₁ - invFun y₂‖ ≤ μ * ‖y₁ - y₂‖ / (1 - β * μ) :=
          (le_div_iff₀ h1q).mpr (by linarith)
      _ = (μ / (1 - β * μ)) * ‖y₁ - y₂‖ := by ring
  have hcont_g : Continuous g :=
    (LipschitzWith.of_dist_le_mul (K := ⟨β, hβ⟩) fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact hg_lip x y).continuous
  have hcont_inv : Continuous invFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨μ / (1 - β * μ), by positivity⟩) fun y₁ y₂ => by
      rw [dist_eq_norm, dist_eq_norm]; exact hinv_lip y₁ y₂).continuous
  refine ⟨⟨⟨fun x => C x + g x, invFun, hleft, hright⟩, C.continuous.add hcont_g, hcont_inv⟩,
    fun _ => rfl, hinv_lip⟩

/-- Stability of inverse of perturbed homeomorphisms: if `ψ₁ = C + g₁` and `ψ₂ = C + g₂`
both satisfy the hypothesis above, then `‖ψ₁⁻¹ y - ψ₂⁻¹ y‖ ≤ (μ / (1 - β μ)) * sup ‖g₁ - g₂‖`. -/
lemma homeomorph_perturbation_symm_dist {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E ≃L[ℝ] E) {μ β : ℝ} (hμ : 0 ≤ μ) (hβμ : β * μ < 1)
    (hCinv : ‖C.symm.toContinuousLinearMap‖ ≤ μ)
    {g₁ g₂ : E → E} {ψ₁ ψ₂ : E ≃ₜ E}
    (hψ₁ : ∀ x, ψ₁ x = C x + g₁ x) (hψ₂ : ∀ x, ψ₂ x = C x + g₂ x)
    (h₁_lip : ∀ x y, ‖g₁ x - g₁ y‖ ≤ β * ‖x - y‖)
    {D : ℝ} (hD : ∀ x, ‖g₁ x - g₂ x‖ ≤ D) (y : E) :
    ‖ψ₁.symm y - ψ₂.symm y‖ ≤ (μ / (1 - β * μ)) * D := by
  have h1q : 0 < 1 - β * μ := sub_pos.mpr hβμ
  have hCdiff : C (ψ₁.symm y - ψ₂.symm y) = g₂ (ψ₂.symm y) - g₁ (ψ₁.symm y) := by
    have e1 : C (ψ₁.symm y) + g₁ (ψ₁.symm y) = y := by rw [← hψ₁, ψ₁.apply_symm_apply]
    have e2 : C (ψ₂.symm y) + g₂ (ψ₂.symm y) = y := by rw [← hψ₂, ψ₂.apply_symm_apply]
    rw [map_sub]
    calc C (ψ₁.symm y) - C (ψ₂.symm y)
        = (y - g₁ (ψ₁.symm y)) - (y - g₂ (ψ₂.symm y)) := by
            rw [eq_sub_of_add_eq e1, eq_sub_of_add_eq e2]
      _ = g₂ (ψ₂.symm y) - g₁ (ψ₁.symm y) := by abel
  have hbound : ‖ψ₁.symm y - ψ₂.symm y‖ ≤ μ * (D + β * ‖ψ₁.symm y - ψ₂.symm y‖) := by
    have hsym := congrArg C.symm hCdiff
    rw [C.symm_apply_apply] at hsym
    conv_lhs => rw [hsym]
    calc ‖C.symm (g₂ (ψ₂.symm y) - g₁ (ψ₁.symm y))‖
        ≤ μ * ‖g₂ (ψ₂.symm y) - g₁ (ψ₁.symm y)‖ :=
          (C.symm.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hCinv (norm_nonneg _))
      _ ≤ μ * (‖g₂ (ψ₂.symm y) - g₁ (ψ₂.symm y)‖ + ‖g₁ (ψ₂.symm y) - g₁ (ψ₁.symm y)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hμ
          have := norm_add_le (g₂ (ψ₂.symm y) - g₁ (ψ₂.symm y)) (g₁ (ψ₂.symm y) - g₁ (ψ₁.symm y))
          rwa [sub_add_sub_cancel] at this
      _ ≤ μ * (D + β * ‖ψ₁.symm y - ψ₂.symm y‖) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hμ
          · rw [norm_sub_rev]; exact hD _
          · calc ‖g₁ (ψ₂.symm y) - g₁ (ψ₁.symm y)‖ ≤ β * ‖ψ₂.symm y - ψ₁.symm y‖ := h₁_lip _ _
              _ = β * ‖ψ₁.symm y - ψ₂.symm y‖ := by rw [norm_sub_rev]
  calc ‖ψ₁.symm y - ψ₂.symm y‖ ≤ μ * D / (1 - β * μ) := (le_div_iff₀ h1q).mpr (by linarith)
    _ = (μ / (1 - β * μ)) * D := by ring

/-! ### Section 2: Two-map fixed-base affine fiber contraction -/

/-- Helper: compose a bounded `CLM`-valued map with a fixed derivative `Dψ` of norm `≤ μ_c`. -/
private def mkPostPre {E G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : G →L[ℝ] H) (Dψ : E →L[ℝ] E) : (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] H) :=
  LinearMap.mkContinuous
    { toFun := fun L => (M.comp L).comp Dψ
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp }
    (‖M‖ * ‖Dψ‖)
    (fun L => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      calc ‖M (L (Dψ v))‖ ≤ ‖M‖ * ‖L (Dψ v)‖ := M.le_opNorm _
        _ ≤ ‖M‖ * (‖L‖ * ‖Dψ v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg M)
        _ ≤ ‖M‖ * (‖L‖ * (‖Dψ‖ * ‖v‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Dψ.le_opNorm v) (norm_nonneg L)) (norm_nonneg M)
        _ = ‖M‖ * ‖Dψ‖ * ‖L‖ * ‖v‖ := by ring)

private lemma mkPostPre_norm_le {E G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : G →L[ℝ] H) (Dψ : E →L[ℝ] E) :
    ‖mkPostPre M Dψ‖ ≤ ‖M‖ * ‖Dψ‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private def mkPostPre_bilin (E G H : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    (G →L[ℝ] H) →L[ℝ] (E →L[ℝ] E) →L[ℝ] ((E →L[ℝ] G) →L[ℝ] (E →L[ℝ] H)) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (M₁ : G →L[ℝ] H) (D₁ : E →L[ℝ] E) => mkPostPre M₁ D₁)
      (fun M₁ M₂ D₁ => ContinuousLinearMap.ext fun L => ContinuousLinearMap.ext fun v => by
        change (M₁ + M₂) (L (D₁ v)) = M₁ (L (D₁ v)) + M₂ (L (D₁ v)); rfl)
      (fun c M₁ D₁ => ContinuousLinearMap.ext fun L => ContinuousLinearMap.ext fun v => by
        change (c • M₁) (L (D₁ v)) = c • M₁ (L (D₁ v)); rfl)
      (fun M₁ D₁ D₂ => ContinuousLinearMap.ext fun L => ContinuousLinearMap.ext fun v => by
        change M₁ (L (D₁ v + D₂ v)) = M₁ (L (D₁ v)) + M₁ (L (D₂ v))
        rw [map_add, map_add])
      (fun c M₁ D₁ => ContinuousLinearMap.ext fun L => ContinuousLinearMap.ext fun v => by
        change M₁ (L (c • D₁ v)) = c • M₁ (L (D₁ v))
        rw [map_smul, map_smul]))
    1
    (fun M₁ D₁ => by
      change ‖mkPostPre M₁ D₁‖ ≤ 1 * ‖M₁‖ * ‖D₁‖
      rw [one_mul]; exact mkPostPre_norm_le M₁ D₁)

private lemma mkPostPre_cdb {E G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} {M : E → (G →L[ℝ] H)} {Dψ : E → (E →L[ℝ] E)}
    (hM : ContDiffBounded k M) (hDψ : ContDiffBounded k Dψ) :
    ContDiffBounded k (fun x => mkPostPre (M x) (Dψ x)) := by
  have h1 : ContDiffBounded k (fun x => (ContinuousLinearMap.compL ℝ E G H) (M x)) :=
    ContDiffBounded.clm_comp_left
      (F := G →L[ℝ] H) (G := (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] H))
      (ContinuousLinearMap.compL ℝ E G H) hM
  have h2 : ContDiffBounded k (fun x => ((ContinuousLinearMap.compL ℝ E E G).flip) (Dψ x)) :=
    ContDiffBounded.clm_comp_left
      (F := E →L[ℝ] E) (G := (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G))
      (ContinuousLinearMap.compL ℝ E E G).flip hDψ
  have heq : (fun x => ((ContinuousLinearMap.compL ℝ E G H) (M x)).comp
      (((ContinuousLinearMap.compL ℝ E E G).flip) (Dψ x))) =
      fun x => mkPostPre (M x) (Dψ x) :=
    funext fun x => ContinuousLinearMap.ext fun L => ContinuousLinearMap.ext fun v => rfl
  rw [← heq]
  exact h1.clm_comp h2

private def clmProdEquiv (E G_s G_u : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G_s] [NormedSpace ℝ G_s]
    [NormedAddCommGroup G_u] [NormedSpace ℝ G_u] :
    ((E →L[ℝ] G_s) × (E →L[ℝ] G_u)) ≃L[ℝ] (E →L[ℝ] G_s × G_u) :=
  let toF : (E →L[ℝ] G_s) × (E →L[ℝ] G_u) →L[ℝ] (E →L[ℝ] G_s × G_u) :=
    LinearMap.mkContinuous
      { toFun := fun p => p.1.prod p.2
        map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl }
      1
      (fun p => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        rw [one_mul]; exact max_le
          ((p.1.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg v)))
          ((p.2.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg v))))
  let invF : (E →L[ℝ] G_s × G_u) →L[ℝ] (E →L[ℝ] G_s) × (E →L[ℝ] G_u) :=
    LinearMap.mkContinuous
      { toFun := fun L => ((ContinuousLinearMap.fst ℝ G_s G_u).comp L,
          (ContinuousLinearMap.snd ℝ G_s G_u).comp L)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun L => by
        rw [one_mul]; exact max_le
          (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v =>
            (norm_fst_le _).trans (L.le_opNorm v))
          (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v =>
            (norm_snd_le _).trans (L.le_opNorm v)))
  ContinuousLinearEquiv.equivOfInverse toF invF (fun _ => rfl) (fun _ => rfl)

private def mkEv (E F₁ F₂ : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (dM : E →L[ℝ] (F₁ →L[ℝ] F₂)) (y : F₁) : E →L[ℝ] F₂ :=
  LinearMap.mkContinuous
    { toFun := fun v => (dM v) y
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
    (‖dM‖ * ‖y‖)
    (fun v => calc ‖(dM v) y‖ ≤ ‖dM v‖ * ‖y‖ := (dM v).le_opNorm y
      _ ≤ (‖dM‖ * ‖v‖) * ‖y‖ := mul_le_mul_of_nonneg_right (dM.le_opNorm v) (norm_nonneg y)
      _ = ‖dM‖ * ‖y‖ * ‖v‖ := by ring)

private def mkEvB (E F₁ F₂ : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] :
    (E →L[ℝ] (F₁ →L[ℝ] F₂)) →L[ℝ] F₁ →L[ℝ] (E →L[ℝ] F₂) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun dM y => mkEv E F₁ F₂ dM y)
      (fun _ _ _ => ContinuousLinearMap.ext fun _ => rfl)
      (fun _ _ _ => ContinuousLinearMap.ext fun _ => rfl)
      (fun dM y₁ y₂ => ContinuousLinearMap.ext fun v => map_add (dM v) y₁ y₂)
      (fun c dM y => ContinuousLinearMap.ext fun v => map_smul (dM v) c y))
    1
    (fun dM y => by
      change ‖mkEv E F₁ F₂ dM y‖ ≤ 1 * ‖dM‖ * ‖y‖
      rw [one_mul]; exact LinearMap.mkContinuous_norm_le _ (by positivity) _)

set_option maxHeartbeats 1200000 in
/-- Two-map fixed-base affine fiber contraction on all of `E_c`:
if a bounded continuous `u = (u_s, u_u) : E_c → G_s × G_u` satisfies
- `u_s(ξ) = a_s(ξ) + M_s(ξ) (u (ψ_s ξ))`,
- `u_u(ξ) = a_u(ξ) + M_u1(ξ) (u (ψ_u ξ)) + M_u2(ξ) (u ξ)`,
with `ContDiffDerivBounded k ψ_s, ψ_u`, `‖Dψ_s‖, ‖Dψ_u‖ ≤ μ_c` (`1 ≤ μ_c`),
`ContDiffBounded k a_s, a_u, M_s, M_u1, M_u2`,
`‖M_s ξ‖ ≤ κ`, `‖M_u1 ξ‖ + ‖M_u2 ξ‖ ≤ κ`, and `κ * μ_c ^ k < 1`,
then `ContDiffBounded k u`. -/
theorem contDiffBounded_of_twoMap_affineFixedPoint
    {E_c G_s G_u : Type}
    [NormedAddCommGroup E_c] [NormedSpace ℝ E_c]
    [NormedAddCommGroup G_s] [NormedSpace ℝ G_s] [CompleteSpace G_s]
    [NormedAddCommGroup G_u] [NormedSpace ℝ G_u] [CompleteSpace G_u]
    {k : ℕ} {μ_c κ : ℝ} (hμ : 1 ≤ μ_c) (hκ : 0 ≤ κ) (hgap : κ * μ_c ^ k < 1)
    {ψ_s ψ_u : E_c → E_c}
    (hψs : ContDiffDerivBounded k ψ_s) (hψu : ContDiffDerivBounded k ψ_u)
    (hDψs : 1 ≤ k → ∀ x, ‖fderiv ℝ ψ_s x‖ ≤ μ_c)
    (hDψu : 1 ≤ k → ∀ x, ‖fderiv ℝ ψ_u x‖ ≤ μ_c)
    {a_s : E_c → G_s} {a_u : E_c → G_u}
    {M_s : E_c → (G_s × G_u →L[ℝ] G_s)}
    {M_u1 M_u2 : E_c → (G_s × G_u →L[ℝ] G_u)}
    (has : ContDiffBounded k a_s) (hau : ContDiffBounded k a_u)
    (hMs : ContDiffBounded k M_s) (hMu1 : ContDiffBounded k M_u1) (hMu2 : ContDiffBounded k M_u2)
    (hMs_b : ∀ x, ‖M_s x‖ ≤ κ) (hMu_b : ∀ x, ‖M_u1 x‖ + ‖M_u2 x‖ ≤ κ)
    {u : E_c → G_s × G_u} (hu_cont : Continuous u) (hu_bd : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, ‖u x‖ ≤ R)
    (hfix_s : ∀ x, (u x).1 = a_s x + M_s x (u (ψ_s x)))
    (hfix_u : ∀ x, (u x).2 = a_u x + M_u1 x (u (ψ_u x)) + M_u2 x (u x)) :
    ContDiffBounded k u := by
  induction k generalizing G_s G_u κ a_s a_u M_s M_u1 M_u2 u with
  | zero => exact ⟨hu_cont, hu_bd⟩
  | succ k ih =>
    have hμ_pos : 0 < μ_c := lt_of_lt_of_le zero_lt_one hμ
    have hgap1 : κ * μ_c < 1 := by
      have hpow : μ_c ^ 1 ≤ μ_c ^ (k + 1) := pow_le_pow_right₀ hμ (Nat.succ_le_succ (Nat.zero_le k))
      rw [pow_one] at hpow
      exact (mul_le_mul_of_nonneg_left hpow hκ).trans_lt hgap
    have hκ_lt1 : κ < 1 := by nlinarith
    have hDψs' : ∀ x, ‖fderiv ℝ ψ_s x‖ ≤ μ_c := hDψs (Nat.succ_pos k)
    have hDψu' : ∀ x, ‖fderiv ℝ ψ_u x‖ ≤ μ_c := hDψu (Nat.succ_pos k)
    -- Derivative coefficients of `u` (using top-level `clmProdEquiv`, `mkEv`, `mkEvB`)
    let prodEquiv := clmProdEquiv E_c G_s G_u
    have hEv_norm : ∀ {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
        [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (dM : E_c →L[ℝ] F₁ →L[ℝ] F₂) (y : F₁),
        ‖mkEv E_c F₁ F₂ dM y‖ ≤ ‖dM‖ * ‖y‖ := fun dM y =>
      LinearMap.mkContinuous_norm_le _ (by positivity) _
    -- Define the forcing term `a₁` for `Du` (using `u` itself) and the linear operators `M₁`!
    let a₁_s : E_c → (E_c →L[ℝ] G_s) := fun x =>
      fderiv ℝ a_s x + mkEv E_c (G_s × G_u) G_s (fderiv ℝ M_s x) (u (ψ_s x))
    let a₁_u : E_c → (E_c →L[ℝ] G_u) := fun x =>
      fderiv ℝ a_u x + mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (u (ψ_u x)) +
        mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (u x)
    let M₁_s : E_c → ((E_c →L[ℝ] G_s) × (E_c →L[ℝ] G_u) →L[ℝ] (E_c →L[ℝ] G_s)) := fun x =>
      (mkPostPre (M_s x) (fderiv ℝ ψ_s x)).comp prodEquiv.toContinuousLinearMap
    let M₁_u1 : E_c → ((E_c →L[ℝ] G_s) × (E_c →L[ℝ] G_u) →L[ℝ] (E_c →L[ℝ] G_u)) := fun x =>
      (mkPostPre (M_u1 x) (fderiv ℝ ψ_u x)).comp prodEquiv.toContinuousLinearMap
    let M₁_u2 : E_c → ((E_c →L[ℝ] G_s) × (E_c →L[ℝ] G_u) →L[ℝ] (E_c →L[ℝ] G_u)) := fun x =>
      (mkPostPre (M_u2 x) (ContinuousLinearMap.id ℝ E_c)).comp prodEquiv.toContinuousLinearMap
    -- Bounds on `M₁_s` and `M₁_u1 + M₁_u2`
    have hpe_norm : ‖prodEquiv.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
          rw [one_mul]; exact max_le
            ((p.1.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg v)))
            ((p.2.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg v)))
    have hM₁s_b : ∀ x, ‖M₁_s x‖ ≤ κ * μ_c := fun x => by
      calc ‖M₁_s x‖ ≤ ‖mkPostPre (M_s x) (fderiv ℝ ψ_s x)‖ * ‖prodEquiv.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖M_s x‖ * ‖fderiv ℝ ψ_s x‖) * 1 :=
            mul_le_mul (mkPostPre_norm_le _ _) hpe_norm (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
        _ ≤ κ * μ_c := by
            rw [mul_one]
            exact mul_le_mul (hMs_b x) (hDψs' x) (ContinuousLinearMap.opNorm_nonneg _) hκ
    have hM₁u_b : ∀ x, ‖M₁_u1 x‖ + ‖M₁_u2 x‖ ≤ κ * μ_c := fun x => by
      have h1 : ‖M₁_u1 x‖ ≤ ‖M_u1 x‖ * μ_c := by
        calc ‖M₁_u1 x‖ ≤ ‖mkPostPre (M_u1 x) (fderiv ℝ ψ_u x)‖ * ‖prodEquiv.toContinuousLinearMap‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖M_u1 x‖ * ‖fderiv ℝ ψ_u x‖) * 1 :=
              mul_le_mul (mkPostPre_norm_le _ _) hpe_norm (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
          _ ≤ ‖M_u1 x‖ * μ_c := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left (hDψu' x) (ContinuousLinearMap.opNorm_nonneg _)
      have h2 : ‖M₁_u2 x‖ ≤ ‖M_u2 x‖ * μ_c := by
        have hid : ‖ContinuousLinearMap.id ℝ E_c‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
        calc ‖M₁_u2 x‖ ≤ ‖mkPostPre (M_u2 x) (ContinuousLinearMap.id ℝ E_c)‖ *
                ‖prodEquiv.toContinuousLinearMap‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖M_u2 x‖ * 1) * 1 :=
              mul_le_mul ((mkPostPre_norm_le _ _).trans
                (mul_le_mul_of_nonneg_left hid (ContinuousLinearMap.opNorm_nonneg _)))
                hpe_norm (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
          _ ≤ ‖M_u2 x‖ * μ_c := by nlinarith [ContinuousLinearMap.opNorm_nonneg (M_u2 x)]
      calc ‖M₁_u1 x‖ + ‖M₁_u2 x‖ ≤ (‖M_u1 x‖ + ‖M_u2 x‖) * μ_c := by linarith
        _ ≤ κ * μ_c := mul_le_mul_of_nonneg_right (hMu_b x) hμ_pos.le
    -- Continuity and boundedness of `a₁_s, a₁_u, M₁_s, M₁_u1, M₁_u2`
    obtain ⟨R, hR, huR⟩ := hu_bd
    have ha₁s_cont : Continuous a₁_s :=
      has.2.2.continuous.add
        (((mkEvB E_c (G_s × G_u) G_s).continuous.comp hMs.2.2.continuous).clm_apply
          (hu_cont.comp hψs.continuous))
    have ha₁u_cont : Continuous a₁_u :=
      (hau.2.2.continuous.add
        (((mkEvB E_c (G_s × G_u) G_u).continuous.comp hMu1.2.2.continuous).clm_apply
          (hu_cont.comp hψu.continuous))).add
        (((mkEvB E_c (G_s × G_u) G_u).continuous.comp hMu2.2.2.continuous).clm_apply hu_cont)
    obtain ⟨Bas, hBas, hBas_b⟩ := has.2.2.bounded
    obtain ⟨Bau, hBau, hBau_b⟩ := hau.2.2.bounded
    obtain ⟨BMs, hBMs, hBMs_b⟩ := hMs.2.2.bounded
    obtain ⟨BMu1, hBMu1, hBMu1_b⟩ := hMu1.2.2.bounded
    obtain ⟨BMu2, hBMu2, hBMu2_b⟩ := hMu2.2.2.bounded
    let a₁s_bcf : E_c →ᵇ (E_c →L[ℝ] G_s) :=
      BoundedContinuousFunction.ofNormedAddCommGroup a₁_s ha₁s_cont (Bas + BMs * R) fun x => by
        refine (norm_add_le _ _).trans (add_le_add (hBas_b x) ?_)
        exact (hEv_norm _ _).trans (mul_le_mul (hBMs_b x) (huR _) (norm_nonneg _) hBMs)
    let a₁u_bcf : E_c →ᵇ (E_c →L[ℝ] G_u) :=
      BoundedContinuousFunction.ofNormedAddCommGroup a₁_u ha₁u_cont
        (Bau + BMu1 * R + BMu2 * R) fun x => by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_add_le _ _).trans (add_le_add (hBau_b x) ?_)
          exact (hEv_norm _ _).trans (mul_le_mul (hBMu1_b x) (huR _) (norm_nonneg _) hBMu1)
        · exact (hEv_norm _ _).trans (mul_le_mul (hBMu2_b x) (huR _) (norm_nonneg _) hBMu2)
    have hM₁s_cont : Continuous M₁_s :=
      ((mkPostPre_cdb (hMs.of_le (Nat.zero_le _)) (hψs.2.of_le (Nat.zero_le _))).continuous).clm_comp
        continuous_const
    have hM₁u1_cont : Continuous M₁_u1 :=
      ((mkPostPre_cdb (hMu1.of_le (Nat.zero_le _)) (hψu.2.of_le (Nat.zero_le _))).continuous).clm_comp
        continuous_const
    have hM₁u2_cont : Continuous M₁_u2 :=
      ((mkPostPre_cdb (hMu2.of_le (Nat.zero_le _))
        (ContDiffBounded.const (ContinuousLinearMap.id ℝ E_c))).continuous).clm_comp
        continuous_const
    -- Banach fixed point `w_*` for the derivative operator on `E_c →ᵇ W`
    let W := (E_c →L[ℝ] G_s) × (E_c →L[ℝ] G_u)
    have ha₁s_le : ∀ x, ‖a₁_s x‖ ≤ Bas + BMs * R := fun x =>
      (norm_add_le _ _).trans (add_le_add (hBas_b x)
        ((hEv_norm _ _).trans (mul_le_mul (hBMs_b x) (huR _) (norm_nonneg _) hBMs)))
    have ha₁u_le : ∀ x, ‖a₁_u x‖ ≤ Bau + BMu1 * R + BMu2 * R := fun x => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_add_le _ _).trans (add_le_add (hBau_b x) ?_)
        exact (hEv_norm _ _).trans (mul_le_mul (hBMu1_b x) (huR _) (norm_nonneg _) hBMu1)
      · exact (hEv_norm _ _).trans (mul_le_mul (hBMu2_b x) (huR _) (norm_nonneg _) hBMu2)
    let T_der : (E_c →ᵇ W) → (E_c →ᵇ W) := fun w =>
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => (a₁_s x + M₁_s x (w (ψ_s x)),
                   a₁_u x + M₁_u1 x (w (ψ_u x)) + M₁_u2 x (w x)))
        ((ha₁s_cont.add (hM₁s_cont.clm_apply (w.continuous.comp hψs.continuous))).prodMk
          ((ha₁u_cont.add (hM₁u1_cont.clm_apply (w.continuous.comp hψu.continuous))).add
            (hM₁u2_cont.clm_apply w.continuous)))
        (max (Bas + BMs * R) (Bau + BMu1 * R + BMu2 * R) + κ * μ_c * ‖w‖)
        (fun x => max_le
          ((norm_add_le _ _).trans (add_le_add
            ((ha₁s_le x).trans (le_max_left _ _))
            (((M₁_s x).le_opNorm _).trans
              (mul_le_mul (hM₁s_b x) (w.norm_coe_le_norm _) (norm_nonneg _) (by positivity)))))
          (by
            have h1 := ((M₁_u1 x).le_opNorm (w (ψ_u x))).trans
              (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (ContinuousLinearMap.opNorm_nonneg _))
            have h2 := ((M₁_u2 x).le_opNorm (w x)).trans
              (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (ContinuousLinearMap.opNorm_nonneg _))
            have hsum : ‖M₁_u1 x (w (ψ_u x))‖ + ‖M₁_u2 x (w x)‖ ≤ κ * μ_c * ‖w‖ := by
              calc ‖M₁_u1 x (w (ψ_u x))‖ + ‖M₁_u2 x (w x)‖
                  ≤ (‖M₁_u1 x‖ + ‖M₁_u2 x‖) * ‖w‖ := by linarith
                _ ≤ κ * μ_c * ‖w‖ := mul_le_mul_of_nonneg_right (hM₁u_b x) (norm_nonneg w)
            calc ‖a₁_u x + M₁_u1 x (w (ψ_u x)) + M₁_u2 x (w x)‖
                ≤ ‖a₁_u x‖ + ‖M₁_u1 x (w (ψ_u x))‖ + ‖M₁_u2 x (w x)‖ :=
                  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
              _ ≤ max (Bas + BMs * R) (Bau + BMu1 * R + BMu2 * R) + κ * μ_c * ‖w‖ := by
                  linarith [ha₁u_le x, le_max_right (Bas + BMs * R) (Bau + BMu1 * R + BMu2 * R)]))
    let q₁ : ℝ≥0 := ⟨κ * μ_c, by positivity⟩
    have hT_contr : ContractingWith q₁ T_der :=
      ⟨hgap1, LipschitzWith.of_dist_le_mul fun w₁ w₂ => by
        refine bcf_dist_le_of_forall (by positivity) fun x => ?_
        rw [dist_eq_norm]
        refine max_le ?_ ?_
        · change ‖(a₁_s x + M₁_s x (w₁ (ψ_s x))) - (a₁_s x + M₁_s x (w₂ (ψ_s x)))‖ ≤
            κ * μ_c * dist w₁ w₂
          rw [add_sub_add_left_eq_sub, ← map_sub]
          calc ‖M₁_s x (w₁ (ψ_s x) - w₂ (ψ_s x))‖
              ≤ ‖M₁_s x‖ * dist (w₁ (ψ_s x)) (w₂ (ψ_s x)) := by
                rw [dist_eq_norm]; exact (M₁_s x).le_opNorm _
            _ ≤ κ * μ_c * dist w₁ w₂ :=
                mul_le_mul (hM₁s_b x) (w₁.dist_coe_le_dist _) dist_nonneg (by positivity)
        · change ‖(a₁_u x + M₁_u1 x (w₁ (ψ_u x)) + M₁_u2 x (w₁ x)) -
              (a₁_u x + M₁_u1 x (w₂ (ψ_u x)) + M₁_u2 x (w₂ x))‖ ≤ κ * μ_c * dist w₁ w₂
          have heq : (a₁_u x + M₁_u1 x (w₁ (ψ_u x)) + M₁_u2 x (w₁ x)) -
              (a₁_u x + M₁_u1 x (w₂ (ψ_u x)) + M₁_u2 x (w₂ x)) =
              M₁_u1 x (w₁ (ψ_u x) - w₂ (ψ_u x)) + M₁_u2 x (w₁ x - w₂ x) := by
            rw [map_sub, map_sub]; abel
          rw [heq]
          calc ‖M₁_u1 x (w₁ (ψ_u x) - w₂ (ψ_u x)) + M₁_u2 x (w₁ x - w₂ x)‖
              ≤ ‖M₁_u1 x‖ * dist (w₁ (ψ_u x)) (w₂ (ψ_u x)) +
                ‖M₁_u2 x‖ * dist (w₁ x) (w₂ x) := by
                rw [dist_eq_norm, dist_eq_norm]
                exact (norm_add_le _ _).trans (add_le_add ((M₁_u1 x).le_opNorm _) ((M₁_u2 x).le_opNorm _))
            _ ≤ (‖M₁_u1 x‖ + ‖M₁_u2 x‖) * dist w₁ w₂ := by
                have h1 := mul_le_mul_of_nonneg_left
                  (BoundedContinuousFunction.dist_coe_le_dist (f := w₁) (g := w₂) (ψ_u x))
                  (ContinuousLinearMap.opNorm_nonneg (M₁_u1 x))
                have h2 := mul_le_mul_of_nonneg_left
                  (BoundedContinuousFunction.dist_coe_le_dist (f := w₁) (g := w₂) x)
                  (ContinuousLinearMap.opNorm_nonneg (M₁_u2 x))
                linarith
            _ ≤ κ * μ_c * dist w₁ w₂ := mul_le_mul_of_nonneg_right (hM₁u_b x) dist_nonneg⟩
    let wstar : E_c →ᵇ W := hT_contr.fixedPoint T_der
    have hwstar_fix_s : ∀ x, (wstar x).1 = a₁_s x + M₁_s x (wstar (ψ_s x)) := fun x =>
      (congrArg (fun f : E_c →ᵇ W => (f x).1) hT_contr.fixedPoint_isFixedPt).symm
    have hwstar_fix_u : ∀ x, (wstar x).2 = a₁_u x + M₁_u1 x (wstar (ψ_u x)) + M₁_u2 x (wstar x) :=
      fun x => (congrArg (fun f : E_c →ᵇ W => (f x).2) hT_contr.fixedPoint_isFixedPt).symm
    -- Picard iteration for `u` and `fderiv ℝ u` simultaneously!
    obtain ⟨A_s, hAs, hAs_b⟩ := has.bounded
    obtain ⟨A_u, hAu, hAu_b⟩ := hau.bounded
    let u_bcf : E_c →ᵇ G_s × G_u :=
      BoundedContinuousFunction.ofNormedAddCommGroup u hu_cont R huR
    let T_val : (E_c →ᵇ G_s × G_u) → (E_c →ᵇ G_s × G_u) := fun v =>
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => (a_s x + M_s x (v (ψ_s x)),
                   a_u x + M_u1 x (v (ψ_u x)) + M_u2 x (v x)))
        ((has.continuous.add (hMs.continuous.clm_apply (v.continuous.comp hψs.continuous))).prodMk
          ((hau.continuous.add (hMu1.continuous.clm_apply (v.continuous.comp hψu.continuous))).add
            (hMu2.continuous.clm_apply v.continuous)))
        (max A_s A_u + κ * ‖v‖)
        (fun x => max_le
          ((norm_add_le _ _).trans (add_le_add ((hAs_b x).trans (le_max_left _ _))
            (((M_s x).le_opNorm _).trans
              (mul_le_mul (hMs_b x) (v.norm_coe_le_norm _) (norm_nonneg _) hκ))))
          (by
            have h1 := ((M_u1 x).le_opNorm (v (ψ_u x))).trans
              (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (norm_nonneg _))
            have h2 := ((M_u2 x).le_opNorm (v x)).trans
              (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (norm_nonneg _))
            have hsum : ‖M_u1 x (v (ψ_u x))‖ + ‖M_u2 x (v x)‖ ≤ κ * ‖v‖ := by
              calc ‖M_u1 x (v (ψ_u x))‖ + ‖M_u2 x (v x)‖
                  ≤ (‖M_u1 x‖ + ‖M_u2 x‖) * ‖v‖ := by linarith
                _ ≤ κ * ‖v‖ := mul_le_mul_of_nonneg_right (hMu_b x) (norm_nonneg v)
            calc ‖a_u x + M_u1 x (v (ψ_u x)) + M_u2 x (v x)‖
                ≤ ‖a_u x‖ + ‖M_u1 x (v (ψ_u x))‖ + ‖M_u2 x (v x)‖ :=
                  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
              _ ≤ max A_s A_u + κ * ‖v‖ := by linarith [hAu_b x, le_max_right A_s A_u]))
    have hT_val_dist : ∀ v₁ v₂, dist (T_val v₁) (T_val v₂) ≤ κ * dist v₁ v₂ := fun v₁ v₂ =>
      bcf_dist_le_of_forall (by positivity) fun x => by
        rw [dist_eq_norm]; refine max_le ?_ ?_
        · change ‖(a_s x + M_s x (v₁ (ψ_s x))) - (a_s x + M_s x (v₂ (ψ_s x)))‖ ≤ κ * dist v₁ v₂
          rw [add_sub_add_left_eq_sub, ← map_sub]
          exact ((M_s x).le_opNorm _).trans
            (mul_le_mul (hMs_b x) (by rw [← dist_eq_norm]; exact v₁.dist_coe_le_dist _)
              (norm_nonneg _) hκ)
        · change ‖(a_u x + M_u1 x (v₁ (ψ_u x)) + M_u2 x (v₁ x)) -
              (a_u x + M_u1 x (v₂ (ψ_u x)) + M_u2 x (v₂ x))‖ ≤ κ * dist v₁ v₂
          have heq : (a_u x + M_u1 x (v₁ (ψ_u x)) + M_u2 x (v₁ x)) -
              (a_u x + M_u1 x (v₂ (ψ_u x)) + M_u2 x (v₂ x)) =
              M_u1 x (v₁ (ψ_u x) - v₂ (ψ_u x)) + M_u2 x (v₁ x - v₂ x) := by
            rw [map_sub, map_sub]; abel
          rw [heq]
          calc ‖M_u1 x (v₁ (ψ_u x) - v₂ (ψ_u x)) + M_u2 x (v₁ x - v₂ x)‖
              ≤ ‖M_u1 x‖ * dist (v₁ (ψ_u x)) (v₂ (ψ_u x)) +
                ‖M_u2 x‖ * dist (v₁ x) (v₂ x) := by
                rw [dist_eq_norm, dist_eq_norm]
                exact (norm_add_le _ _).trans (add_le_add ((M_u1 x).le_opNorm _) ((M_u2 x).le_opNorm _))
            _ ≤ (‖M_u1 x‖ + ‖M_u2 x‖) * dist v₁ v₂ := by
                have h1 := mul_le_mul_of_nonneg_left
                  (BoundedContinuousFunction.dist_coe_le_dist (f := v₁) (g := v₂) (ψ_u x))
                  (ContinuousLinearMap.opNorm_nonneg (M_u1 x))
                have h2 := mul_le_mul_of_nonneg_left
                  (BoundedContinuousFunction.dist_coe_le_dist (f := v₁) (g := v₂) x)
                  (ContinuousLinearMap.opNorm_nonneg (M_u2 x))
                linarith
            _ ≤ κ * dist v₁ v₂ := mul_le_mul_of_nonneg_right (hMu_b x) dist_nonneg
    have hT_val_fix : T_val u_bcf = u_bcf := by
      ext x
      · exact (hfix_s x).symm
      · exact (hfix_u x).symm
    let vseq : ℕ → (E_c →ᵇ G_s × G_u) := fun n => T_val^[n] 0
    have hv_diff : ∀ n, dist (vseq n) u_bcf ≤ κ ^ n * ‖u_bcf‖ := by
      intro n; induction n with
      | zero => simp [vseq, dist_comm]
      | succ n ih =>
        have hstep : vseq (n + 1) = T_val (vseq n) := Function.iterate_succ_apply' T_val n 0
        rw [hstep]
        conv_lhs => rw [← hT_val_fix]
        calc dist (T_val (vseq n)) (T_val u_bcf)
            ≤ κ * dist (vseq n) u_bcf := hT_val_dist _ _
          _ ≤ κ * (κ ^ n * ‖u_bcf‖) := mul_le_mul_of_nonneg_left ih hκ
          _ = κ ^ (n + 1) * ‖u_bcf‖ := by ring
    -- Inductive derivative formula for `vseq n`!
    have hderiv_step : ∀ (v : E_c →ᵇ G_s × G_u) (L : E_c →ᵇ W),
        (∀ x, HasFDerivAt v (prodEquiv (L x)) x) →
        ∀ x, HasFDerivAt (T_val v) (prodEquiv
          (fderiv ℝ a_s x + mkEv E_c (G_s × G_u) G_s (fderiv ℝ M_s x) (v (ψ_s x)) +
             M₁_s x (L (ψ_s x)),
           fderiv ℝ a_u x + mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (v (ψ_u x)) +
             mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (v x) +
             M₁_u1 x (L (ψ_u x)) + M₁_u2 x (L x))) x := by
      intro v L hL x
      have h1 : HasFDerivAt (fun y => a_s y + M_s y (v (ψ_s y)))
          (fderiv ℝ a_s x + mkEv E_c (G_s × G_u) G_s (fderiv ℝ M_s x) (v (ψ_s x)) +
            M₁_s x (L (ψ_s x))) x := by
        have hcomp := (hL (ψ_s x)).comp x (hψs.1 x).hasFDerivAt
        have hprod := ((hMs.2.1 x).hasFDerivAt).clm_apply hcomp
        refine ((has.2.1 x).hasFDerivAt.add hprod).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
        change fderiv ℝ a_s x z + (M_s x (prodEquiv (L (ψ_s x)) (fderiv ℝ ψ_s x z)) +
            (fderiv ℝ M_s x z) (v (ψ_s x))) =
          fderiv ℝ a_s x z + (fderiv ℝ M_s x z) (v (ψ_s x)) +
            M_s x (prodEquiv (L (ψ_s x)) (fderiv ℝ ψ_s x z))
        abel
      have h2 : HasFDerivAt (fun y => a_u y + M_u1 y (v (ψ_u y)) + M_u2 y (v y))
          (fderiv ℝ a_u x + mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (v (ψ_u x)) +
            mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (v x) +
            M₁_u1 x (L (ψ_u x)) + M₁_u2 x (L x)) x := by
        have hcomp_u := (hL (ψ_u x)).comp x (hψu.1 x).hasFDerivAt
        have hp1 := ((hMu1.2.1 x).hasFDerivAt).clm_apply hcomp_u
        have hp2 := ((hMu2.2.1 x).hasFDerivAt).clm_apply (hL x)
        refine (((hau.2.1 x).hasFDerivAt.add hp1).add hp2).congr_fderiv
          (ContinuousLinearMap.ext fun z => ?_)
        change fderiv ℝ a_u x z + (M_u1 x (prodEquiv (L (ψ_u x)) (fderiv ℝ ψ_u x z)) +
            (fderiv ℝ M_u1 x z) (v (ψ_u x))) +
            (M_u2 x (prodEquiv (L x) z) + (fderiv ℝ M_u2 x z) (v x)) =
          fderiv ℝ a_u x z + (fderiv ℝ M_u1 x z) (v (ψ_u x)) + (fderiv ℝ M_u2 x z) (v x) +
            M_u1 x (prodEquiv (L (ψ_u x)) (fderiv ℝ ψ_u x z)) + M_u2 x (prodEquiv (L x) z)
        abel
      exact (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
    let Lseq : ℕ → (E_c →ᵇ W) := Nat.rec 0 fun n L =>
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => (fderiv ℝ a_s x + mkEv E_c (G_s × G_u) G_s (fderiv ℝ M_s x) (vseq n (ψ_s x)) +
                     M₁_s x (L (ψ_s x)),
                   fderiv ℝ a_u x + mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (vseq n (ψ_u x)) +
                     mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (vseq n x) +
                     M₁_u1 x (L (ψ_u x)) + M₁_u2 x (L x)))
        (((has.2.2.continuous.add
            (((mkEvB E_c (G_s × G_u) G_s).continuous.comp hMs.2.2.continuous).clm_apply
              ((vseq n).continuous.comp hψs.continuous))).add
            (hM₁s_cont.clm_apply (L.continuous.comp hψs.continuous))).prodMk
          ((((hau.2.2.continuous.add
            (((mkEvB E_c (G_s × G_u) G_u).continuous.comp hMu1.2.2.continuous).clm_apply
              ((vseq n).continuous.comp hψu.continuous))).add
            (((mkEvB E_c (G_s × G_u) G_u).continuous.comp hMu2.2.2.continuous).clm_apply
              (vseq n).continuous)).add
            (hM₁u1_cont.clm_apply (L.continuous.comp hψu.continuous))).add
            (hM₁u2_cont.clm_apply L.continuous)))
        (max (Bas + BMs * ‖vseq n‖) (Bau + BMu1 * ‖vseq n‖ + BMu2 * ‖vseq n‖) + κ * μ_c * ‖L‖)
        (fun x => max_le
          (by
            have h1 := (hEv_norm (fderiv ℝ M_s x) (vseq n (ψ_s x))).trans
              (mul_le_mul (hBMs_b x) ((vseq n).norm_coe_le_norm _) (norm_nonneg _) hBMs)
            have h2 := ((M₁_s x).le_opNorm (L (ψ_s x))).trans
              (mul_le_mul (hM₁s_b x) (L.norm_coe_le_norm _) (norm_nonneg _) (by positivity))
            have htri := (norm_add_le
              (fderiv ℝ a_s x + mkEv E_c (G_s × G_u) G_s (fderiv ℝ M_s x) (vseq n (ψ_s x)))
              (M₁_s x (L (ψ_s x)))).trans (add_le_add (norm_add_le _ _) le_rfl)
            have hmax := le_max_left (Bas + BMs * ‖vseq n‖)
              (Bau + BMu1 * ‖vseq n‖ + BMu2 * ‖vseq n‖)
            linarith [hBas_b x, h1, h2, htri, hmax])
          (by
            have h1 := (hEv_norm (fderiv ℝ M_u1 x) (vseq n (ψ_u x))).trans
              (mul_le_mul (hBMu1_b x) ((vseq n).norm_coe_le_norm _) (norm_nonneg _) hBMu1)
            have h2 := (hEv_norm (fderiv ℝ M_u2 x) (vseq n x)).trans
              (mul_le_mul (hBMu2_b x) ((vseq n).norm_coe_le_norm _) (norm_nonneg _) hBMu2)
            have h3 := ((M₁_u1 x).le_opNorm (L (ψ_u x))).trans
              (mul_le_mul_of_nonneg_left (L.norm_coe_le_norm _) (ContinuousLinearMap.opNorm_nonneg _))
            have h4 := ((M₁_u2 x).le_opNorm (L x)).trans
              (mul_le_mul_of_nonneg_left (L.norm_coe_le_norm _) (ContinuousLinearMap.opNorm_nonneg _))
            have hsum : ‖M₁_u1 x (L (ψ_u x))‖ + ‖M₁_u2 x (L x)‖ ≤ κ * μ_c * ‖L‖ := by
              calc ‖M₁_u1 x (L (ψ_u x))‖ + ‖M₁_u2 x (L x)‖
                  ≤ (‖M₁_u1 x‖ + ‖M₁_u2 x‖) * ‖L‖ := by linarith
                _ ≤ κ * μ_c * ‖L‖ := mul_le_mul_of_nonneg_right (hM₁u_b x) (norm_nonneg L)
            have htri1 := norm_add_le
              (fderiv ℝ a_u x + mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (vseq n (ψ_u x)) +
                mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (vseq n x) + M₁_u1 x (L (ψ_u x)))
              (M₁_u2 x (L x))
            have htri2 := norm_add_le
              (fderiv ℝ a_u x + mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (vseq n (ψ_u x)) +
                mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (vseq n x))
              (M₁_u1 x (L (ψ_u x)))
            have htri3 := norm_add_le
              (fderiv ℝ a_u x + mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (vseq n (ψ_u x)))
              (mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (vseq n x))
            have htri4 := norm_add_le (fderiv ℝ a_u x)
              (mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (vseq n (ψ_u x)))
            have hmax := le_max_right (Bas + BMs * ‖vseq n‖)
              (Bau + BMu1 * ‖vseq n‖ + BMu2 * ‖vseq n‖)
            linarith [hBau_b x, h1, h2, hsum, htri1, htri2, htri3, htri4, hmax]))
    have hL_deriv : ∀ n x, HasFDerivAt (vseq n) (prodEquiv (Lseq n x)) x := by
      intro n; induction n with
      | zero => intro x; exact (hasFDerivAt_const (0 : G_s × G_u) x).congr_fderiv
                  (ContinuousLinearMap.ext fun _ => rfl)
      | succ n ih =>
        intro x
        have hstep : vseq (n + 1) = T_val (vseq n) := Function.iterate_succ_apply' T_val n 0
        rw [hstep]
        exact hderiv_step (vseq n) (Lseq n) ih x
    -- Geometric contraction with vanishing forcing: `e(n + 1) ≤ δ(n) + (κ * μ_c) * e(n)`!
    let e : ℕ → ℝ := fun n => dist (Lseq n) wstar
    let Btot : ℝ := max BMs (BMu1 + BMu2)
    let δ : ℕ → ℝ := fun n => Btot * (κ ^ n * ‖u_bcf‖)
    have hrec : ∀ n, e (n + 1) ≤ δ n + (κ * μ_c) * e n := by
      intro n
      refine bcf_dist_le_of_forall (by positivity) fun x => ?_
      rw [dist_eq_norm]; refine max_le ?_ ?_
      · have hs_eq : (Lseq (n + 1) x).1 - (wstar x).1 =
            mkEv E_c (G_s × G_u) G_s (fderiv ℝ M_s x) (vseq n (ψ_s x) - u (ψ_s x)) +
              M₁_s x ((Lseq n (ψ_s x)) - (wstar (ψ_s x))) := by
          rw [hwstar_fix_s x]
          change (fderiv ℝ a_s x + mkEv E_c (G_s × G_u) G_s (fderiv ℝ M_s x) (vseq n (ψ_s x)) +
              M₁_s x (Lseq n (ψ_s x))) -
            (fderiv ℝ a_s x + mkEv E_c (G_s × G_u) G_s (fderiv ℝ M_s x) (u (ψ_s x)) +
              M₁_s x (wstar (ψ_s x))) = _
          have hev_sub : mkEv E_c (G_s × G_u) G_s (fderiv ℝ M_s x) (vseq n (ψ_s x) - u (ψ_s x)) =
              mkEv E_c (G_s × G_u) G_s (fderiv ℝ M_s x) (vseq n (ψ_s x)) -
                mkEv E_c (G_s × G_u) G_s (fderiv ℝ M_s x) (u (ψ_s x)) :=
            ContinuousLinearMap.ext fun v =>
              (fderiv ℝ M_s x v).map_sub (vseq n (ψ_s x)) (u (ψ_s x))
          rw [hev_sub, map_sub]; abel
        change ‖(Lseq (n + 1) x).1 - (wstar x).1‖ ≤ _
        rw [hs_eq]
        have h1 : ‖mkEv E_c (G_s × G_u) G_s (fderiv ℝ M_s x) (vseq n (ψ_s x) - u (ψ_s x))‖ ≤
            δ n := by
          calc _ ≤ ‖fderiv ℝ M_s x‖ * ‖vseq n (ψ_s x) - u (ψ_s x)‖ := hEv_norm _ _
            _ ≤ BMs * dist (vseq n) u_bcf :=
                mul_le_mul (hBMs_b x)
                  (by rw [← dist_eq_norm]
                      exact BoundedContinuousFunction.dist_coe_le_dist (f := vseq n) (g := u_bcf) (ψ_s x))
                  (norm_nonneg _) hBMs
            _ ≤ Btot * (κ ^ n * ‖u_bcf‖) :=
                mul_le_mul (le_max_left _ _) (hv_diff n) dist_nonneg (by positivity)
        have h2 : ‖M₁_s x (Lseq n (ψ_s x) - wstar (ψ_s x))‖ ≤ (κ * μ_c) * e n :=
          ((M₁_s x).le_opNorm _).trans
            (mul_le_mul (hM₁s_b x)
              (by rw [← dist_eq_norm]
                  exact BoundedContinuousFunction.dist_coe_le_dist (f := Lseq n) (g := wstar) (ψ_s x))
              (norm_nonneg _) (by positivity))
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      · have hu_eq : (Lseq (n + 1) x).2 - (wstar x).2 =
            mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (vseq n (ψ_u x) - u (ψ_u x)) +
              mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (vseq n x - u x) +
              (M₁_u1 x (Lseq n (ψ_u x) - wstar (ψ_u x)) + M₁_u2 x (Lseq n x - wstar x)) := by
          rw [hwstar_fix_u x]
          change (fderiv ℝ a_u x + mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (vseq n (ψ_u x)) +
              mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (vseq n x) +
              M₁_u1 x (Lseq n (ψ_u x)) + M₁_u2 x (Lseq n x)) -
            (fderiv ℝ a_u x + mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (u (ψ_u x)) +
              mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (u x) +
              M₁_u1 x (wstar (ψ_u x)) + M₁_u2 x (wstar x)) = _
          have hev1 : mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (vseq n (ψ_u x) - u (ψ_u x)) =
              mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (vseq n (ψ_u x)) -
                mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (u (ψ_u x)) :=
            ContinuousLinearMap.ext fun v =>
              (fderiv ℝ M_u1 x v).map_sub (vseq n (ψ_u x)) (u (ψ_u x))
          have hev2 : mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (vseq n x - u x) =
              mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (vseq n x) -
                mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (u x) :=
            ContinuousLinearMap.ext fun v =>
              (fderiv ℝ M_u2 x v).map_sub (vseq n x) (u x)
          rw [hev1, hev2, map_sub, map_sub]; abel
        change ‖(Lseq (n + 1) x).2 - (wstar x).2‖ ≤ _
        rw [hu_eq]
        have h1 : ‖mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (vseq n (ψ_u x) - u (ψ_u x))‖ +
            ‖mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (vseq n x - u x)‖ ≤ δ n := by
          have ha : ‖mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (vseq n (ψ_u x) - u (ψ_u x))‖ ≤
              BMu1 * dist (vseq n) u_bcf :=
            (hEv_norm (fderiv ℝ M_u1 x) (vseq n (ψ_u x) - u (ψ_u x))).trans
              (mul_le_mul (hBMu1_b x)
                (by
                  rw [← dist_eq_norm]
                  exact BoundedContinuousFunction.dist_coe_le_dist (f := vseq n) (g := u_bcf) (ψ_u x))
                (norm_nonneg _) hBMu1)
          have hb : ‖mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (vseq n x - u x)‖ ≤
              BMu2 * dist (vseq n) u_bcf :=
            (hEv_norm (fderiv ℝ M_u2 x) (vseq n x - u x)).trans
              (mul_le_mul (hBMu2_b x)
                (by
                  rw [← dist_eq_norm]
                  exact BoundedContinuousFunction.dist_coe_le_dist (f := vseq n) (g := u_bcf) x)
                (norm_nonneg _) hBMu2)
          have hmax : BMu1 + BMu2 ≤ Btot := le_max_right _ _
          have hdist : dist (vseq n) u_bcf ≤ κ ^ n * ‖u_bcf‖ := hv_diff n
          have hsum : (BMu1 + BMu2) * dist (vseq n) u_bcf ≤ Btot * (κ ^ n * ‖u_bcf‖) :=
            mul_le_mul hmax hdist dist_nonneg (by positivity)
          linarith
        have h2 : ‖M₁_u1 x (Lseq n (ψ_u x) - wstar (ψ_u x))‖ +
            ‖M₁_u2 x (Lseq n x - wstar x)‖ ≤ (κ * μ_c) * e n := by
          have ha : ‖M₁_u1 x (Lseq n (ψ_u x) - wstar (ψ_u x))‖ ≤ ‖M₁_u1 x‖ * e n :=
            ((M₁_u1 x).le_opNorm (Lseq n (ψ_u x) - wstar (ψ_u x))).trans
              (mul_le_mul_of_nonneg_left
                (by
                  rw [← dist_eq_norm]
                  exact BoundedContinuousFunction.dist_coe_le_dist (f := Lseq n) (g := wstar) (ψ_u x))
                (ContinuousLinearMap.opNorm_nonneg _))
          have hb : ‖M₁_u2 x (Lseq n x - wstar x)‖ ≤ ‖M₁_u2 x‖ * e n :=
            ((M₁_u2 x).le_opNorm (Lseq n x - wstar x)).trans
              (mul_le_mul_of_nonneg_left
                (by
                  rw [← dist_eq_norm]
                  exact BoundedContinuousFunction.dist_coe_le_dist (f := Lseq n) (g := wstar) x)
                (ContinuousLinearMap.opNorm_nonneg _))
          have hsum : (‖M₁_u1 x‖ + ‖M₁_u2 x‖) * e n ≤ (κ * μ_c) * e n :=
            mul_le_mul_of_nonneg_right (hM₁u_b x) dist_nonneg
          linarith
        calc _ ≤ ‖mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (vseq n (ψ_u x) - u (ψ_u x))‖ +
                ‖mkEv E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (vseq n x - u x)‖ +
                (‖M₁_u1 x (Lseq n (ψ_u x) - wstar (ψ_u x))‖ +
                  ‖M₁_u2 x (Lseq n x - wstar x)‖) :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
          _ ≤ δ n + (κ * μ_c) * e n := add_le_add h1 h2
    have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      have hp : Tendsto (fun n : ℕ => κ ^ n * ‖u_bcf‖) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ hκ_lt1).mul_const ‖u_bcf‖
      simpa [δ] using hp.const_mul Btot
    have he_tend : Tendsto e atTop (𝓝 0) :=
      PaperLib.Dynamics.tendsto_zero_of_le_add_mul (fun _ => dist_nonneg) (by positivity) hgap1
        hrec hδ_tend
    have hL_unif : TendstoUniformly (fun n x => prodEquiv (Lseq n x))
        (fun x => prodEquiv (wstar x)) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp he_tend) ε hε
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
      have hlt : e n < ε := by
        have h := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
      rw [dist_comm, dist_eq_norm, ← map_sub]
      calc ‖prodEquiv (Lseq n x - wstar x)‖
          ≤ ‖prodEquiv.toContinuousLinearMap‖ * ‖Lseq n x - wstar x‖ :=
            prodEquiv.toContinuousLinearMap.le_opNorm _
        _ ≤ 1 * e n := mul_le_mul hpe_norm (by rw [← dist_eq_norm]; exact (Lseq n).dist_coe_le_dist x)
            (norm_nonneg _) zero_le_one
        _ < ε := by linarith
    have hv_pt : ∀ x, Tendsto (fun n => vseq n x) atTop (𝓝 (u x)) := fun x => by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hp : Tendsto (fun n : ℕ => κ ^ n * ‖u_bcf‖) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ hκ_lt1).mul_const ‖u_bcf‖
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hp) ε hε
      exact ⟨N, fun n hn => by
        have hlt := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
        exact ((vseq n).dist_coe_le_dist x).trans_lt ((hv_diff n).trans_lt hlt)⟩
    have hfd_u : ∀ x, HasFDerivAt u (prodEquiv (wstar x)) x := fun x =>
      hasFDerivAt_of_tendstoUniformly hL_unif hL_deriv hv_pt x
    -- Apply induction hypothesis to `wstar` at order `k`!
    have hu_k : ContDiffBounded k u :=
      ih hκ (by
          have hpow : μ_c ^ k ≤ μ_c ^ (k + 1) := pow_le_pow_right₀ hμ (Nat.le_succ k)
          exact (mul_le_mul_of_nonneg_left hpow hκ).trans_lt hgap)
        (hψs.of_le (Nat.le_succ k)) (hψu.of_le (Nat.le_succ k))
        (fun hk => hDψs (Nat.le_succ_of_le hk)) (fun hk => hDψu (Nat.le_succ_of_le hk))
        (has.of_le (Nat.le_succ k)) (hau.of_le (Nat.le_succ k))
        (hMs.of_le (Nat.le_succ k)) (hMu1.of_le (Nat.le_succ k)) (hMu2.of_le (Nat.le_succ k))
        hMs_b hMu_b hu_cont ⟨R, hR, huR⟩ hfix_s hfix_u
    have ha₁s_k : ContDiffBounded k a₁_s := by
      have hu_s : ContDiffBounded k (fun x => u (ψ_s x)) :=
        hu_k.comp_derivBounded (hψs.of_le (Nat.le_succ k))
      have hterm : ContDiffBounded k (fun x => mkEvB E_c (G_s × G_u) G_s (fderiv ℝ M_s x) (u (ψ_s x))) :=
        ContDiffBounded.bilinear_apply (mkEvB E_c (G_s × G_u) G_s) hMs.2.2 hu_s
      exact has.2.2.add hterm
    have ha₁u_k : ContDiffBounded k a₁_u := by
      have hu_u : ContDiffBounded k (fun x => u (ψ_u x)) :=
        hu_k.comp_derivBounded (hψu.of_le (Nat.le_succ k))
      have ht1 : ContDiffBounded k (fun x => mkEvB E_c (G_s × G_u) G_u (fderiv ℝ M_u1 x) (u (ψ_u x))) :=
        ContDiffBounded.bilinear_apply (mkEvB E_c (G_s × G_u) G_u) hMu1.2.2 hu_u
      have ht2 : ContDiffBounded k (fun x => mkEvB E_c (G_s × G_u) G_u (fderiv ℝ M_u2 x) (u x)) :=
        ContDiffBounded.bilinear_apply (mkEvB E_c (G_s × G_u) G_u) hMu2.2.2 hu_k
      exact (hau.2.2.add ht1).add ht2
    have hM₁s_k : ContDiffBounded k M₁_s :=
      (mkPostPre_cdb (hMs.of_le (Nat.le_succ k)) hψs.2).clm_comp
        (ContDiffBounded.const prodEquiv.toContinuousLinearMap)
    have hM₁u1_k : ContDiffBounded k M₁_u1 :=
      (mkPostPre_cdb (hMu1.of_le (Nat.le_succ k)) hψu.2).clm_comp
        (ContDiffBounded.const prodEquiv.toContinuousLinearMap)
    have hM₁u2_k : ContDiffBounded k M₁_u2 :=
      (mkPostPre_cdb (hMu2.of_le (Nat.le_succ k))
        (ContDiffBounded.const (ContinuousLinearMap.id ℝ E_c))).clm_comp
        (ContDiffBounded.const prodEquiv.toContinuousLinearMap)
    have hgap_k : (κ * μ_c) * μ_c ^ k < 1 := by
      have : (κ * μ_c) * μ_c ^ k = κ * μ_c ^ (k + 1) := by ring
      rwa [this]
    have hwstar_k : ContDiffBounded k wstar :=
      ih (by positivity) hgap_k (hψs.of_le (Nat.le_succ k)) (hψu.of_le (Nat.le_succ k))
        (fun hk => hDψs (Nat.le_succ_of_le hk)) (fun hk => hDψu (Nat.le_succ_of_le hk))
        ha₁s_k ha₁u_k hM₁s_k hM₁u1_k hM₁u2_k hM₁s_b hM₁u_b
        wstar.continuous ⟨‖wstar‖, norm_nonneg wstar, wstar.norm_coe_le_norm⟩
        hwstar_fix_s hwstar_fix_u
    exact ContDiffBounded.of_hasFDerivAt ⟨R, hR, huR⟩ hfd_u
      (ContDiffBounded.clm_comp_left
        (F := W) (G := E_c →L[ℝ] G_s × G_u) prodEquiv.toContinuousLinearMap hwstar_k)

end Passage24.Proof
