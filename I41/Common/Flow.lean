/- Adapted from I41.Common.Flow (CrossBHalf); retained §§1–5, replaced Defs by Mathlib and det2. See REUSE.md. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# Smoothness of ODE Flows, Variational Equations, and Liouville's Formula

This file develops the parametric `C^∞` ODE flow theory needed for Poincaré return maps,
Liouville's formula for Floquet multipliers, integrating factors, and scalar comparison barriers:

1. `CompleteSpace C(K, E)` and bounded linear evaluation / multiplication operators on compact domains;
2. `C^k` and `C^∞` smoothness of Nemytskii superposition operators `(λ, u) ↦ (t ↦ f (λ, u t))`;
3. Volterra integral operator `w ↦ (t ↦ ∫ s in 0..t, w s)` and invertibility of `id - volterraOp A`
   via Neumann series;
4. Parametric `C^∞` smoothness of ODE solutions via `ContDiffAt.implicitFunction`, plus joint
5. Variational ODE and Liouville's formula for the Jacobian determinant in `ℝ × ℝ`;
6. Specialization to `QuadField` flows, 1D integrating factor, and scalar ODE barriers.
-/

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff NNReal Topology

namespace I41

/-! ## Section 1: Continuous function spaces on compact domains -/

section CompactContinuousMap

variable {K : Type} [TopologicalSpace K] [CompactSpace K]
variable {Λ E F : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

instance instCompleteSpaceContinuousMap [CompleteSpace E] : CompleteSpace C(K, E) :=
  (ContinuousMap.isometryEquivBoundedOfCompact K E).symm.completeSpace_iff.mp
    (by infer_instance)

/-- Pointwise evaluation `u ↦ u t` as a continuous linear map `C(K, E) →L[ℝ] E`. -/
def evalCLM (t : K) : C(K, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u => u t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun u => by rw [one_mul]; exact u.norm_coe_le_norm t)

@[simp]
lemma evalCLM_apply (t : K) (u : C(K, E)) : evalCLM (K := K) (E := E) t u = u t := rfl

lemma norm_evalCLM_le (t : K) : ‖evalCLM (K := K) (E := E) t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Constant function `x ↦ const K x` as a continuous linear map `E →L[ℝ] C(K, E)`. -/
def constCLM (K : Type) [TopologicalSpace K] [CompactSpace K] : E →L[ℝ] C(K, E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const K
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
    1
    (fun x => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg x)]
      intro _
      exact le_rfl)

@[simp]
lemma constCLM_apply (x : E) (t : K) : constCLM K (E := E) x t = x := rfl

lemma norm_constCLM_le : ‖constCLM K (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise evaluation of `A : C(K, (Λ × E) →L[ℝ] F)` on `Λ × C(K, E)`. -/
def applyProdCLM (A : C(K, (Λ × E) →L[ℝ] F)) : (Λ × C(K, E)) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous
    { toFun := fun p =>
        { toFun := fun t => A t (p.1, p.2 t)
          continuous_toFun :=
            isBoundedBilinearMap_apply.continuous.comp₂ A.continuous
              (continuous_const.prodMk p.2.continuous) }
      map_add' := fun p q => by
        ext t
        change A t ((p.1, p.2 t) + (q.1, q.2 t)) = A t (p.1, p.2 t) + A t (q.1, q.2 t)
        exact map_add (A t) _ _
      map_smul' := fun c p => by
        ext t
        change A t (c • (p.1, p.2 t)) = c • A t (p.1, p.2 t)
        exact map_smul (A t) c _ }
    ‖A‖
    (fun p => by
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg p))]
      intro t
      have h1 : ‖(p.1, p.2 t)‖ ≤ ‖p‖ := by
        rw [Prod.norm_def, Prod.norm_def]
        exact max_le (le_max_left _ _) ((p.2.norm_coe_le_norm t).trans (le_max_right _ _))
      calc ‖A t (p.1, p.2 t)‖
          ≤ ‖A t‖ * ‖(p.1, p.2 t)‖ := (A t).le_opNorm _
        _ ≤ ‖A‖ * ‖p‖ := mul_le_mul (A.norm_coe_le_norm t) h1 (norm_nonneg (p.1, p.2 t)) (norm_nonneg A))

@[simp]
lemma applyProdCLM_apply (A : C(K, (Λ × E) →L[ℝ] F)) (p : Λ × C(K, E)) (t : K) :
    applyProdCLM A p t = A t (p.1, p.2 t) := rfl

/-- `A ↦ applyProdCLM A` as a continuous linear map of operator norm `≤ 1`. -/
def applyProdL (K : Type) [TopologicalSpace K] [CompactSpace K] (Λ E F : Type)
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(K, (Λ × E) →L[ℝ] F) →L[ℝ] ((Λ × C(K, E)) →L[ℝ] C(K, F)) :=
  LinearMap.mkContinuous
    { toFun := fun A => applyProdCLM (K := K) (Λ := Λ) (E := E) (F := F) A
      map_add' := fun A B => ContinuousLinearMap.ext fun p => ContinuousMap.ext fun t => by
        simp only [applyProdCLM_apply, add_apply, ContinuousMap.add_apply]
      map_smul' := fun c A => ContinuousLinearMap.ext fun p => ContinuousMap.ext fun t => by
        simp only [applyProdCLM_apply, smul_apply, ContinuousMap.smul_apply,
          RingHom.id_apply] }
    1
    (fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun p => ?_
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg p))]
      intro t
      have h1 : ‖(p.1, p.2 t)‖ ≤ ‖p‖ := by
        rw [Prod.norm_def, Prod.norm_def]
        exact max_le (le_max_left _ _) ((p.2.norm_coe_le_norm t).trans (le_max_right _ _))
      calc ‖A t (p.1, p.2 t)‖
          ≤ ‖A t‖ * ‖(p.1, p.2 t)‖ := (A t).le_opNorm _
        _ ≤ ‖A‖ * ‖p‖ := mul_le_mul (A.norm_coe_le_norm t) h1 (norm_nonneg (p.1, p.2 t)) (norm_nonneg A))

@[simp]
lemma applyProdL_apply (A : C(K, (Λ × E) →L[ℝ] F)) :
    applyProdL K Λ E F A = applyProdCLM A := rfl

/-- Pointwise action of `A : C(K, E →L[ℝ] E)` on `C(K, E)`. -/
def mulCLM (A : C(K, E →L[ℝ] E)) : C(K, E) →L[ℝ] C(K, E) :=
  LinearMap.mkContinuous
    { toFun := fun w =>
        { toFun := fun t => A t (w t)
          continuous_toFun :=
            isBoundedBilinearMap_apply.continuous.comp₂ A.continuous w.continuous }
      map_add' := fun u v => by
        ext t
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, map_add]
      map_smul' := fun c u => by
        ext t
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, map_smul, RingHom.id_apply] }
    ‖A‖
    (fun w => by
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg w))]
      intro t
      calc ‖A t (w t)‖
          ≤ ‖A t‖ * ‖w t‖ := (A t).le_opNorm _
        _ ≤ ‖A‖ * ‖w‖ := mul_le_mul (A.norm_coe_le_norm t) (w.norm_coe_le_norm t)
            (norm_nonneg (w t)) (norm_nonneg A))

@[simp]
lemma mulCLM_apply (A : C(K, E →L[ℝ] E)) (w : C(K, E)) (t : K) :
    mulCLM A w t = A t (w t) := rfl

end CompactContinuousMap

/-! ## Section 2: Nemytskii superposition operators -/

section Nemytskii

open Classical in
/-- Totalized Nemytskii operator on `C(K, E)`, returning `fun t => f (p.1, p.2 t)` whenever
continuous on `K`. -/
def nemytskiiMap {K Λ E F : Type}
    [TopologicalSpace K] [TopologicalSpace Λ] [TopologicalSpace E] [TopologicalSpace F] [Zero F]
    (f : Λ × E → F) (p : Λ × C(K, E)) : C(K, F) :=
  if h : Continuous (fun t : K => f (p.1, p.2 t)) then ⟨_, h⟩ else 0

lemma nemytskiiMap_eventuallyEq_of_continuous {K Λ E F : Type}
    [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Λ × E → F} {lam₀ : Λ} {u₀ : C(K, E)}
    (hf : ∀ t : K, ∃ u ∈ 𝓝 (lam₀, u₀ t), ContinuousOn f u) :
    ∀ᶠ p in 𝓝 (lam₀, u₀), ∀ t : K, nemytskiiMap f p t = f (p.1, p.2 t) := by
  have hcov : ∀ t : K, ∃ r > 0, ∃ u ∈ 𝓝 (lam₀, u₀ t), ContinuousOn f u ∧ Metric.ball (lam₀, u₀ t) r ⊆ u := by
    intro t
    obtain ⟨u, hu_nhds, hu_cont⟩ := hf t
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hu_nhds
    exact ⟨r, hr, u, hu_nhds, hu_cont, hsub⟩
  choose r hr_pos W _ hW_cont hW_sub using hcov
  have hS_compact : IsCompact (Set.range fun t : K => (lam₀, u₀ t)) :=
    isCompact_range (continuous_const.prodMk u₀.continuous)
  obtain ⟨s, hs⟩ := hS_compact.elim_finite_subcover
    (fun t : K => Metric.ball (lam₀, u₀ t) (r t / 2))
    (fun _ => Metric.isOpen_ball)
    (fun z ⟨t, ht⟩ => Set.mem_iUnion.2 ⟨t, ht ▸ Metric.mem_ball_self (half_pos (hr_pos t))⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨t₀⟩ := ‹Nonempty K›
    obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hs ⟨t₀, rfl⟩)
    exact ⟨t, ht⟩
  set δ : ℝ := s.inf' hs_ne (fun t => r t / 2)
  have hδ : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro t _; exact half_pos (hr_pos t)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (lam₀, u₀) hδ) fun p hp => ?_
  have hp_cont : Continuous (fun t : K => f (p.1, p.2 t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hs ⟨t, rfl⟩)
    have hdp : dist (p.1, p.2 t) (lam₀, u₀ t) ≤ dist p (lam₀, u₀) := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_le (le_max_left _ _) ((ContinuousMap.dist_apply_le_dist t).trans (le_max_right _ _))
    have hmem : (p.1, p.2 t) ∈ Metric.ball (lam₀, u₀ i) (r i) := calc
      dist (p.1, p.2 t) (lam₀, u₀ i)
          ≤ dist (p.1, p.2 t) (lam₀, u₀ t) + dist (lam₀, u₀ t) (lam₀, u₀ i) := dist_triangle _ _ _
      _ < δ + r i / 2 := add_lt_add (hdp.trans_lt hp) hi_ball
      _ ≤ r i / 2 + r i / 2 := by gcongr; exact Finset.inf'_le (fun j => r j / 2) hi_mem
      _ = r i := add_halves (r i)
    have hu_nhd : W i ∈ 𝓝 (p.1, p.2 t) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem) (hW_sub i)
    have hfat : ContinuousAt f (p.1, p.2 t) :=
      (hW_cont i _ (hW_sub i hmem)).continuousAt hu_nhd
    exact ContinuousAt.comp (g := f) (f := fun x : K => (p.1, p.2 x)) hfat
      (continuous_const.prodMk p.2.continuous).continuousAt
  intro t
  simp [nemytskiiMap, hp_cont]

private lemma continuousAt_nemytskii {K Λ E F : Type}
    [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Λ × C(K, E) → C(K, F)} {f : Λ × E → F} {lam₀ : Λ} {u₀ : C(K, E)}
    (hfc : ∀ t : K, ContinuousAt f (lam₀, u₀ t))
    (hG : ∀ᶠ p in 𝓝 (lam₀, u₀), ∀ t : K, G p t = f (p.1, p.2 t)) :
    ContinuousAt G (lam₀, u₀) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcov : ∀ t : K, ∃ r > 0, ∀ z ∈ Metric.ball (lam₀, u₀ t) r,
      dist (f z) (f (lam₀, u₀ t)) < ε / 2 := fun t =>
    Metric.continuousAt_iff.1 (hfc t) (ε / 2) (half_pos hε)
  choose r hr_pos hr_bound using hcov
  have hS_compact : IsCompact (Set.range fun t : K => (lam₀, u₀ t)) :=
    isCompact_range (continuous_const.prodMk u₀.continuous)
  obtain ⟨s, hs⟩ := hS_compact.elim_finite_subcover
    (fun t : K => Metric.ball (lam₀, u₀ t) (r t / 2))
    (fun _ => Metric.isOpen_ball)
    (fun z ⟨t, ht⟩ => Set.mem_iUnion.2 ⟨t, ht ▸ Metric.mem_ball_self (half_pos (hr_pos t))⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨t₀⟩ := ‹Nonempty K›
    obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hs ⟨t₀, rfl⟩)
    exact ⟨t, ht⟩
  set δ₁ : ℝ := s.inf' hs_ne (fun t => r t / 2)
  have hδ₁ : 0 < δ₁ := by
    rw [Finset.lt_inf'_iff]
    intro t _; exact half_pos (hr_pos t)
  rw [Filter.eventually_iff_exists_mem] at hG
  obtain ⟨U₀, hU₀, hGeq⟩ := hG
  obtain ⟨δ₀, hδ₀, hU₀_sub⟩ := Metric.mem_nhds_iff.1 hU₀
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun {p} hp => ?_⟩
  have hpU : p ∈ U₀ := hU₀_sub (hp.trans_le (min_le_left _ _))
  have hpδ₁ : dist p (lam₀, u₀) < δ₁ := hp.trans_le (min_le_right _ _)
  rw [dist_comm, ContinuousMap.dist_lt_iff_of_nonempty]
  intro t
  rw [hGeq p hpU t, hGeq (lam₀, u₀) (mem_of_mem_nhds hU₀) t, dist_comm]
  obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hs ⟨t, rfl⟩)
  have hdp : dist (p.1, p.2 t) (lam₀, u₀ t) ≤ dist p (lam₀, u₀) := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_le (le_max_left _ _) ((ContinuousMap.dist_apply_le_dist t).trans (le_max_right _ _))
  have htri : dist (p.1, p.2 t) (lam₀, u₀ i) < r i := calc
    dist (p.1, p.2 t) (lam₀, u₀ i)
        ≤ dist (p.1, p.2 t) (lam₀, u₀ t) + dist (lam₀, u₀ t) (lam₀, u₀ i) := dist_triangle _ _ _
    _ < δ₁ + r i / 2 := add_lt_add (hdp.trans_lt hpδ₁) hi_ball
    _ ≤ r i / 2 + r i / 2 := by gcongr; exact Finset.inf'_le (fun j => r j / 2) hi_mem
    _ = r i := add_halves (r i)
  calc dist (f (p.1, p.2 t)) (f (lam₀, u₀ t))
      ≤ dist (f (p.1, p.2 t)) (f (lam₀, u₀ i)) + dist (f (lam₀, u₀ t)) (f (lam₀, u₀ i)) :=
        dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hr_bound i _ htri)
        (hr_bound i _ (hi_ball.trans (half_lt_self (hr_pos i))))
    _ = ε := add_halves ε

/-- `C^k` smoothness of a local Nemytskii operator `G : Λ × C(K, E) → C(K, F)` at `(lam₀, u₀)`. -/
lemma contDiffAt_nemytskii_nat {K Λ E : Type}
    [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (G : Λ × C(K, E) → C(K, F)) (f : Λ × E → F) (lam₀ : Λ) (u₀ : C(K, E)),
      (∀ t : K, ContDiffAt ℝ k f (lam₀, u₀ t)) →
      (∀ᶠ p in 𝓝 (lam₀, u₀), ∀ t : K, G p t = f (p.1, p.2 t)) →
      ContDiffAt ℝ k G (lam₀, u₀) := by
  induction k with
  | zero =>
    intro F _ _ G f lam₀ u₀ hfc hG
    rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiffAt_zero]
    have hcont_on : ∀ t : K, ∃ u ∈ 𝓝 (lam₀, u₀ t), ContinuousOn f u := fun t =>
      contDiffAt_zero.1 (by simpa using hfc t)
    choose u hu_nhds hu_cont using hcont_on
    have hcov : ∀ t : K, ∃ r > 0, Metric.ball (lam₀, u₀ t) r ⊆ u t := fun t =>
      Metric.mem_nhds_iff.1 (hu_nhds t)
    choose r hr_pos hr_sub using hcov
    have hS_compact : IsCompact (Set.range fun t : K => (lam₀, u₀ t)) :=
      isCompact_range (continuous_const.prodMk u₀.continuous)
    obtain ⟨s, hs⟩ := hS_compact.elim_finite_subcover
      (fun t : K => Metric.ball (lam₀, u₀ t) (r t / 2))
      (fun _ => Metric.isOpen_ball)
      (fun z ⟨t, ht⟩ => Set.mem_iUnion.2 ⟨t, ht ▸ Metric.mem_ball_self (half_pos (hr_pos t))⟩)
    have hs_ne : s.Nonempty := by
      obtain ⟨t₀⟩ := ‹Nonempty K›
      obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hs ⟨t₀, rfl⟩)
      exact ⟨t, ht⟩
    set δ₁ : ℝ := s.inf' hs_ne (fun t => r t / 2)
    have hδ₁ : 0 < δ₁ := by
      rw [Finset.lt_inf'_iff]
      intro t _; exact half_pos (hr_pos t)
    rw [Filter.eventually_iff_exists_mem] at hG
    obtain ⟨U₀, hU₀, hGeq⟩ := hG
    obtain ⟨δ₀, hδ₀, hU₀_sub⟩ := Metric.mem_nhds_iff.1 hU₀
    refine ⟨Metric.ball (lam₀, u₀) (min δ₀ δ₁),
      Metric.ball_mem_nhds _ (lt_min hδ₀ hδ₁), ?_⟩
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    intro ⟨p, hp⟩
    have hp_cat : ContinuousAt G p := by
      refine continuousAt_nemytskii (G := G) (f := f) (lam₀ := p.1) (u₀ := p.2) ?_ ?_
      · intro t
        obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hs ⟨t, rfl⟩)
        have hdp : dist (p.1, p.2 t) (lam₀, u₀ t) ≤ dist p (lam₀, u₀) := by
          rw [Prod.dist_eq, Prod.dist_eq]
          exact max_le (le_max_left _ _)
            ((ContinuousMap.dist_apply_le_dist t).trans (le_max_right _ _))
        have hmem : (p.1, p.2 t) ∈ Metric.ball (lam₀, u₀ i) (r i) := calc
          dist (p.1, p.2 t) (lam₀, u₀ i)
              ≤ dist (p.1, p.2 t) (lam₀, u₀ t) + dist (lam₀, u₀ t) (lam₀, u₀ i) := dist_triangle _ _ _
          _ < δ₁ + r i / 2 := add_lt_add (hdp.trans_lt (hp.trans_le (min_le_right _ _))) hi_ball
          _ ≤ r i / 2 + r i / 2 := by gcongr; exact Finset.inf'_le (fun j => r j / 2) hi_mem
          _ = r i := add_halves (r i)
        have hu_nhd : u i ∈ 𝓝 (p.1, p.2 t) :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem) (hr_sub i)
        exact (hu_cont i _ (hr_sub i hmem)).continuousAt hu_nhd
      · refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq => ?_
        exact hGeq q (hU₀_sub ((Metric.mem_ball.1 hq).trans_le (min_le_left _ _)))
    exact hp_cat.comp continuous_subtype_val.continuousAt
  | succ k ih =>
    intro F _ _ G f lam₀ u₀ hfc hG
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    -- Localize `ContDiffAt ℝ (k + 1) f` around each `(lam₀, u₀ t)`.
    have hloc : ∀ t : K, ∃ r > 0, ∀ z ∈ Metric.ball (lam₀, u₀ t) r,
        HasFDerivAt f (fderiv ℝ f z) z ∧ ContDiffAt ℝ k (fderiv ℝ f) z := fun t => by
      have hev1 : ∀ᶠ z in 𝓝 (lam₀, u₀ t), ContDiffAt ℝ ((k : ℕ∞ω) + 1) f z :=
        (hfc t).eventually (by simp)
      rw [Filter.eventually_iff_exists_mem] at hev1
      obtain ⟨W, hW, hW_cd⟩ := hev1
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW
      refine ⟨r, hr, fun z hz => ?_⟩
      have hcd : ContDiffAt ℝ ((k : ℕ∞ω) + 1) f z := hW_cd z (hball hz)
      exact ⟨(hcd.differentiableAt (by simp)).hasFDerivAt, hcd.fderiv_right_succ⟩
    choose r hr_pos hr_prop using hloc
    have hS_compact : IsCompact (Set.range fun t : K => (lam₀, u₀ t)) :=
      isCompact_range (continuous_const.prodMk u₀.continuous)
    obtain ⟨s, hs⟩ := hS_compact.elim_finite_subcover
      (fun t : K => Metric.ball (lam₀, u₀ t) (r t / 2))
      (fun _ => Metric.isOpen_ball)
      (fun z ⟨t, ht⟩ => Set.mem_iUnion.2 ⟨t, ht ▸ Metric.mem_ball_self (half_pos (hr_pos t))⟩)
    have hs_ne : s.Nonempty := by
      obtain ⟨t₀⟩ := ‹Nonempty K›
      obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hs ⟨t₀, rfl⟩)
      exact ⟨t, ht⟩
    set δ₁ : ℝ := s.inf' hs_ne (fun t => r t / 2)
    have hδ₁ : 0 < δ₁ := by
      rw [Finset.lt_inf'_iff]
      intro t _; exact half_pos (hr_pos t)
    have hpoint : ∀ p ∈ Metric.ball (lam₀, u₀) δ₁, ∀ t : K,
        HasFDerivAt f (fderiv ℝ f (p.1, p.2 t)) (p.1, p.2 t) ∧
        ContDiffAt ℝ k (fderiv ℝ f) (p.1, p.2 t) := by
      intro p hp t
      obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hs ⟨t, rfl⟩)
      have hdp : dist (p.1, p.2 t) (lam₀, u₀ t) ≤ dist p (lam₀, u₀) := by
        rw [Prod.dist_eq, Prod.dist_eq]
        exact max_le (le_max_left _ _)
          ((ContinuousMap.dist_apply_le_dist t).trans (le_max_right _ _))
      have hmem : (p.1, p.2 t) ∈ Metric.ball (lam₀, u₀ i) (r i) := calc
        dist (p.1, p.2 t) (lam₀, u₀ i)
            ≤ dist (p.1, p.2 t) (lam₀, u₀ t) + dist (lam₀, u₀ t) (lam₀, u₀ i) := dist_triangle _ _ _
        _ < δ₁ + r i / 2 := add_lt_add (hdp.trans_lt hp) hi_ball
        _ ≤ r i / 2 + r i / 2 := by gcongr; exact Finset.inf'_le (fun j => r j / 2) hi_mem
        _ = r i := add_halves (r i)
      exact hr_prop i _ hmem
    let Df : Λ × C(K, E) → C(K, (Λ × E) →L[ℝ] F) := nemytskiiMap (fderiv ℝ f)
    have hDf_eq : ∀ᶠ p in 𝓝 (lam₀, u₀), ∀ t : K, Df p t = fderiv ℝ f (p.1, p.2 t) := by
      refine nemytskiiMap_eventuallyEq_of_continuous (K := K) (f := fderiv ℝ f) (lam₀ := lam₀) (u₀ := u₀)
        fun t => contDiffAt_zero.1 ((hpoint (lam₀, u₀) (Metric.mem_ball_self hδ₁) t).2.of_le (by simp))
    have hDf_cd : ContDiffAt ℝ k Df (lam₀, u₀) :=
      ih Df (fderiv ℝ f) lam₀ u₀ (fun t => (hpoint (lam₀, u₀) (Metric.mem_ball_self hδ₁) t).2) hDf_eq
    let L : C(K, (Λ × E) →L[ℝ] F) →L[ℝ] ((Λ × C(K, E)) →L[ℝ] C(K, F)) := applyProdL K Λ E F
    let G' : Λ × C(K, E) → (Λ × C(K, E)) →L[ℝ] C(K, F) := fun p => L (Df p)
    have hL_cd : ContDiffAt ℝ k L (Df (lam₀, u₀)) := by fun_prop
    have hG'_cd : ContDiffAt ℝ k G' (lam₀, u₀) :=
      hL_cd.comp (lam₀, u₀) hDf_cd
    refine ⟨G', ⟨?_, hG'_cd⟩⟩
    rw [Filter.eventually_iff_exists_mem] at hG hDf_eq
    obtain ⟨U₀, hU₀, hGeq⟩ := hG
    obtain ⟨V₀, hV₀, hDf_eq'⟩ := hDf_eq
    have hW_mem : U₀ ∩ V₀ ∩ Metric.ball (lam₀, u₀) δ₁ ∈ 𝓝 (lam₀, u₀) :=
      Filter.inter_mem (Filter.inter_mem hU₀ hV₀) (Metric.ball_mem_nhds _ hδ₁)
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.1 hW_mem
    refine ⟨Metric.ball (lam₀, u₀) δ₂, Metric.ball_mem_nhds _ hδ₂, fun p hp => ?_⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hp_dist : dist p (lam₀, u₀) < δ₂ := hp
    set rₚ : ℝ := δ₂ - dist p (lam₀, u₀)
    have hrₚ : 0 < rₚ := sub_pos.2 hp_dist
    have hcov_p : ∀ t : K, ∃ η > 0, ∀ z ∈ Metric.ball (p.1, p.2 t) η,
        ‖fderiv ℝ f z - fderiv ℝ f (p.1, p.2 t)‖ ≤ c / 2 := fun t => by
      have hp_mem : p ∈ Metric.ball (lam₀, u₀) δ₁ := (hδ₂_sub hp).2
      have hcat : ContinuousAt (fderiv ℝ f) (p.1, p.2 t) :=
        (hpoint p hp_mem t).2.continuousAt
      obtain ⟨η, hη, hη_sub⟩ := Metric.continuousAt_iff.1 hcat (c / 2) (half_pos hc)
      exact ⟨η, hη, fun z hz => by simpa [dist_eq_norm] using (hη_sub hz).le⟩
    choose η hη_pos hη_bound using hcov_p
    have hP_compact : IsCompact (Set.range fun t : K => (p.1, p.2 t)) :=
      isCompact_range (continuous_const.prodMk p.2.continuous)
    obtain ⟨sp, hsp⟩ := hP_compact.elim_finite_subcover
      (fun t : K => Metric.ball (p.1, p.2 t) (η t / 2))
      (fun _ => Metric.isOpen_ball)
      (fun z ⟨t, ht⟩ => Set.mem_iUnion.2 ⟨t, ht ▸ Metric.mem_ball_self (half_pos (hη_pos t))⟩)
    have hsp_ne : sp.Nonempty := by
      obtain ⟨t₀⟩ := ‹Nonempty K›
      obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hsp ⟨t₀, rfl⟩)
      exact ⟨t, ht⟩
    set η_min : ℝ := min rₚ (sp.inf' hsp_ne (fun t => η t / 2))
    have hη_min : 0 < η_min := by
      refine lt_min hrₚ ?_
      rw [Finset.lt_inf'_iff]
      intro t _; exact half_pos (hη_pos t)
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hη_min) fun h hh => ?_
    have hh_norm : ‖h‖ < η_min := by simpa [mem_ball_zero_iff] using hh
    have hph_mem : p + h ∈ Metric.ball (lam₀, u₀) δ₂ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : p + h - (lam₀, u₀) = (p - (lam₀, u₀)) + h := by abel
      rw [this]
      have h1 : ‖(p - (lam₀, u₀)) + h‖ ≤ ‖p - (lam₀, u₀)‖ + ‖h‖ := norm_add_le _ _
      have h2 : ‖h‖ < rₚ := hh_norm.trans_le (min_le_left _ _)
      rw [← dist_eq_norm] at h1
      linarith
    have hp_UV := hδ₂_sub hp
    have hph_UV := hδ₂_sub hph_mem
    have hbound_norm : ‖G (p + h) - G p - G' p h‖ ≤ c * ‖h‖ := by
      rw [ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg h))]
      intro t
      have hG_lhs : (G (p + h) - G p - G' p h) t =
          f (p.1 + h.1, p.2 t + h.2 t) - f (p.1, p.2 t) - fderiv ℝ f (p.1, p.2 t) (h.1, h.2 t) := by
        simp only [ContinuousMap.sub_apply, G', L, applyProdL_apply, applyProdCLM_apply]
        rw [hGeq (p + h) hph_UV.1.1 t, hGeq p hp_UV.1.1 t, hDf_eq' p hp_UV.1.2 t]
        rfl
      rw [hG_lhs]
      set x₀ : Λ × E := (p.1, p.2 t)
      set v : Λ × E := (h.1, h.2 t)
      have hv_norm : ‖v‖ ≤ ‖h‖ := by
        rw [Prod.norm_def, Prod.norm_def]
        exact max_le (le_max_left _ _) ((h.2.norm_coe_le_norm t).trans (le_max_right _ _))
      have hline : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          HasFDerivAt f (fderiv ℝ f (x₀ + θ • v)) (x₀ + θ • v) := by
        intro θ hθ
        have hθ_mem : p + θ • h ∈ Metric.ball (lam₀, u₀) δ₂ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have : p + θ • h - (lam₀, u₀) = (p - (lam₀, u₀)) + θ • h := by abel
          rw [this]
          have hθn : ‖θ • h‖ ≤ ‖h‖ := by
            rw [norm_smul, Real.norm_of_nonneg hθ.1]
            exact mul_le_of_le_one_left (norm_nonneg h) hθ.2
          have h1 : ‖(p - (lam₀, u₀)) + θ • h‖ ≤ ‖p - (lam₀, u₀)‖ + ‖θ • h‖ := norm_add_le _ _
          have h2 : ‖h‖ < rₚ := hh_norm.trans_le (min_le_left _ _)
          rw [← dist_eq_norm] at h1
          linarith
        have hpt := (hpoint (p + θ • h) (hδ₂_sub hθ_mem).2 t).1
        simpa [x₀, v] using hpt
      let g : ℝ → F := fun θ => f (x₀ + θ • v) - θ • fderiv ℝ f x₀ v
      have hg_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt g ((fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f x₀) v) θ := by
        intro θ hθ
        have haff : HasDerivAt (fun s : ℝ => x₀ + s • v) v θ := by
          simpa using ((hasDerivAt_id θ).smul_const v).const_add x₀
        have hf_θ := (hline θ hθ).comp_hasDerivAt θ haff
        have hl_θ : HasDerivAt (fun s : ℝ => s • fderiv ℝ f x₀ v) (fderiv ℝ f x₀ v) θ := by
          simpa using (hasDerivAt_id θ).smul_const (fderiv ℝ f x₀ v)
        exact hf_θ.sub hl_θ
      have hg_bound : ∀ θ ∈ Set.Ico (0 : ℝ) 1,
          ‖(fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f x₀) v‖ ≤ c * ‖h‖ := by
        intro θ hθ
        obtain ⟨j, hj_mem, hj_ball⟩ := Set.mem_iUnion₂.1 (hsp ⟨t, rfl⟩)
        have hdist_x0 : dist x₀ (p.1, p.2 j) < η j / 2 := hj_ball
        have hθv_norm : ‖θ • v‖ ≤ ‖h‖ := by
          rw [norm_smul, Real.norm_of_nonneg hθ.1]
          exact (mul_le_of_le_one_left (norm_nonneg v) hθ.2.le).trans hv_norm
        have hmin_η : η_min ≤ η j / 2 :=
          (min_le_right _ _).trans (Finset.inf'_le (fun q => η q / 2) hj_mem)
        have hdist_tri : dist (x₀ + θ • v) (p.1, p.2 j) ≤ ‖θ • v‖ + dist x₀ (p.1, p.2 j) := by
          calc dist (x₀ + θ • v) (p.1, p.2 j)
              ≤ dist (x₀ + θ • v) x₀ + dist x₀ (p.1, p.2 j) := dist_triangle _ _ _
            _ = ‖θ • v‖ + dist x₀ (p.1, p.2 j) := by simp [dist_eq_norm]
        have hdist_z : dist (x₀ + θ • v) (p.1, p.2 j) < η j := by linarith
        have hsub1 := hη_bound j (x₀ + θ • v) hdist_z
        have hsub0 := hη_bound j x₀ (hdist_x0.trans (half_lt_self (hη_pos j)))
        have hdiff_op : ‖fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f x₀‖ ≤ c := by
          calc ‖fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f x₀‖
              = ‖(fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f (p.1, p.2 j)) -
                  (fderiv ℝ f x₀ - fderiv ℝ f (p.1, p.2 j))‖ := by
                congr 1; abel
            _ ≤ ‖fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f (p.1, p.2 j)‖ +
                  ‖fderiv ℝ f x₀ - fderiv ℝ f (p.1, p.2 j)‖ := norm_sub_le _ _
            _ ≤ c / 2 + c / 2 := add_le_add hsub1 hsub0
            _ = c := add_halves c
        calc ‖(fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f x₀) v‖
            ≤ ‖fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f x₀‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ c * ‖h‖ := mul_le_mul hdiff_op hv_norm (norm_nonneg _) hc.le
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
        (fun θ hθ => (hg_deriv θ hθ).hasDerivWithinAt) hg_bound
      simpa [g, x₀, v, sub_right_comm] using hmvt
    simpa [Real.norm_eq_abs, abs_of_pos hc] using hbound_norm

/-- `C^∞` smoothness of `nemytskiiMap f` when `f` is `C^∞` on an open neighborhood of the image. -/
lemma contDiffAt_nemytskii_top {K Λ E F : Type}
    [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Λ × C(K, E) → C(K, F)} {f : Λ × E → F} {lam₀ : Λ} {u₀ : C(K, E)}
    {U : Set (Λ × E)} (hU_open : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hu₀ : ∀ t : K, (lam₀, u₀ t) ∈ U)
    (hG : ∀ᶠ p in 𝓝 (lam₀, u₀), ∀ t : K, G p t = f (p.1, p.2 t)) :
    ContDiffAt ℝ (⊤ : ℕ∞) G (lam₀, u₀) := by
  have hcov : ∀ t : K, ∃ r > 0, Metric.ball (lam₀, u₀ t) r ⊆ U := fun t =>
    Metric.isOpen_iff.1 hU_open (lam₀, u₀ t) (hu₀ t)
  choose r hr_pos hr_sub using hcov
  have hS_compact : IsCompact (Set.range fun t : K => (lam₀, u₀ t)) :=
    isCompact_range (continuous_const.prodMk u₀.continuous)
  obtain ⟨s, hs⟩ := hS_compact.elim_finite_subcover
    (fun t : K => Metric.ball (lam₀, u₀ t) (r t / 2))
    (fun _ => Metric.isOpen_ball)
    (fun z ⟨t, ht⟩ => Set.mem_iUnion.2 ⟨t, ht ▸ Metric.mem_ball_self (half_pos (hr_pos t))⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨t₀⟩ := ‹Nonempty K›
    obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hs ⟨t₀, rfl⟩)
    exact ⟨t, ht⟩
  set δ₁ : ℝ := s.inf' hs_ne (fun t => r t / 2)
  have hδ₁ : 0 < δ₁ := by
    rw [Finset.lt_inf'_iff]
    intro t _; exact half_pos (hr_pos t)
  rw [Filter.eventually_iff_exists_mem] at hG
  obtain ⟨W₀, hW₀, hGeq⟩ := hG
  obtain ⟨δ₀, hδ₀, hW₀_sub⟩ := Metric.mem_nhds_iff.1 hW₀
  set δ : ℝ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hBall_U : ∀ p ∈ Metric.ball (lam₀, u₀) δ, ∀ t : K, (p.1, p.2 t) ∈ U := by
    intro p hp t
    obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hs ⟨t, rfl⟩)
    have hdp : dist (p.1, p.2 t) (lam₀, u₀ t) ≤ dist p (lam₀, u₀) := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_le (le_max_left _ _) ((ContinuousMap.dist_apply_le_dist t).trans (le_max_right _ _))
    have hmem : (p.1, p.2 t) ∈ Metric.ball (lam₀, u₀ i) (r i) := calc
      dist (p.1, p.2 t) (lam₀, u₀ i)
          ≤ dist (p.1, p.2 t) (lam₀, u₀ t) + dist (lam₀, u₀ t) (lam₀, u₀ i) := dist_triangle _ _ _
      _ < δ₁ + r i / 2 := add_lt_add (hdp.trans_lt (hp.trans_le (min_le_right _ _))) hi_ball
      _ ≤ r i / 2 + r i / 2 := by gcongr; exact Finset.inf'_le (fun j => r j / 2) hi_mem
      _ = r i := add_halves (r i)
    exact hr_sub i hmem
  have hOn_top : ContDiffOn ℝ (⊤ : ℕ∞) G (Metric.ball (lam₀, u₀) δ) := by
    rw [contDiffOn_infty]
    intro k p hp
    have hcd_p : ContDiffAt ℝ k G p := by
      refine contDiffAt_nemytskii_nat k G f p.1 p.2 ?_ ?_
      · intro t
        exact (hf.contDiffAt (hU_open.mem_nhds (hBall_U p hp t))).of_le (by simp)
      · refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq => ?_
        exact hGeq q (hW₀_sub ((Metric.mem_ball.1 hq).trans_le (min_le_left _ _)))
    exact hcd_p.contDiffWithinAt
  exact hOn_top.contDiffAt (Metric.ball_mem_nhds _ hδ)

end Nemytskii

/-! ## Section 3: Volterra integral operator and Neumann series invertibility -/

section Volterra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Helper clamping a real number into `[a, b]`. -/
def clampIcc (a b : ℝ) (hab : a ≤ b) (s : ℝ) : Set.Icc a b :=
  Set.projIcc a b hab s

lemma continuous_clampIcc (a b : ℝ) (hab : a ≤ b) : Continuous (clampIcc a b hab) :=
  continuous_projIcc (h := hab)

@[simp]
lemma clampIcc_of_mem {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Set.Icc a b) :
    (clampIcc a b hab s : ℝ) = s := by
  simp [clampIcc, Set.projIcc_of_mem hab hs]

/-- Volterra integral operator `w ↦ (t ↦ ∫ s in 0..t, w s)` on `C(Set.Icc a b, E)`
for `a ≤ 0 ≤ b`. -/
def volterraInt {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E) :=
  let hab : a ≤ b := ha.trans hb
  LinearMap.mkContinuous
    { toFun := fun w =>
        { toFun := fun t => ∫ s in (0 : ℝ)..(t : ℝ), w (clampIcc a b hab s)
          continuous_toFun := by
            have hcont : Continuous fun s : ℝ => w (clampIcc a b hab s) :=
              w.continuous.comp (continuous_clampIcc a b hab)
            have hint : ∀ c d : ℝ, IntervalIntegrable (fun s => w (clampIcc a b hab s)) volume c d :=
              fun c d => hcont.intervalIntegrable c d
            exact (intervalIntegral.continuous_primitive (a := 0) hint).comp continuous_subtype_val }
      map_add' := fun u v => by
        ext t
        have hu : IntervalIntegrable (fun s => u (clampIcc a b hab s)) volume 0 t :=
          (u.continuous.comp (continuous_clampIcc a b hab)).intervalIntegrable 0 t
        have hv : IntervalIntegrable (fun s => v (clampIcc a b hab s)) volume 0 t :=
          (v.continuous.comp (continuous_clampIcc a b hab)).intervalIntegrable 0 t
        exact intervalIntegral.integral_add hu hv
      map_smul' := fun c u => by
        ext t
        exact intervalIntegral.integral_smul c _ }
    (max (-a) b)
    (fun w => by
      have hR : 0 ≤ max (-a) b := le_max_of_le_right hb
      rw [ContinuousMap.norm_le _ (mul_nonneg hR (norm_nonneg w))]
      intro t
      have ht_le : |(t : ℝ) - 0| ≤ max (-a) b := by
        rw [sub_zero, abs_le]
        exact ⟨by linarith [t.2.1, le_max_left (-a) b], by linarith [t.2.2, le_max_right (-a) b]⟩
      calc ‖∫ s in (0 : ℝ)..(t : ℝ), w (clampIcc a b hab s)‖
          ≤ ‖w‖ * |(t : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => w.norm_coe_le_norm _
        _ ≤ ‖w‖ * max (-a) b := mul_le_mul_of_nonneg_left ht_le (norm_nonneg w)
        _ = max (-a) b * ‖w‖ := mul_comm _ _)

omit [CompleteSpace E] in
@[simp]
lemma volterraInt_apply {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (w : C(Set.Icc a b, E)) (t : Set.Icc a b) :
    volterraInt ha hb w t = ∫ s in (0 : ℝ)..(t : ℝ), w (clampIcc a b (ha.trans hb) s) := rfl

omit [CompleteSpace E] in
lemma norm_pow_volterra_mul_apply_le {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (A : C(Set.Icc a b, E →L[ℝ] E)) :
    ∀ n : ℕ, ∀ (w : C(Set.Icc a b, E)) (t : Set.Icc a b),
      ‖(((volterraInt ha hb ∘L mulCLM A) ^ n) w) t‖ ≤
        (‖A‖ * |(t : ℝ)|) ^ n / (n.factorial : ℝ) * ‖w‖ := by
  intro n
  induction n with
  | zero =>
    intro w t
    rw [pow_zero]
    change ‖w t‖ ≤ (‖A‖ * |(t : ℝ)|) ^ 0 / ((0 : ℕ).factorial : ℝ) * ‖w‖
    simp [w.norm_coe_le_norm t]
  | succ n ih =>
    intro w t
    set V : C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E) := volterraInt ha hb ∘L mulCLM A
    have hstep : (V ^ (n + 1)) w t = V ((V ^ n) w) t := by
      rw [pow_succ']
      rfl
    rw [hstep]
    change ‖∫ s in (0 : ℝ)..(t : ℝ),
        (A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s))‖ ≤ _
    have hg_cont : Continuous fun s : ℝ =>
        (A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s)) := by
      exact isBoundedBilinearMap_apply.continuous.comp₂
        (A.continuous.comp (continuous_clampIcc a b (ha.trans hb)))
        (((V ^ n) w).continuous.comp (continuous_clampIcc a b (ha.trans hb)))
    have hg_bound : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        ‖(A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s))‖ ≤
          ‖A‖ * ((‖A‖ * |s|) ^ n / (n.factorial : ℝ) * ‖w‖) := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc a b := by
        rcases Set.mem_uIcc.1 hs with hst | hst
        · exact ⟨ha.trans hst.1, hst.2.trans t.2.2⟩
        · exact ⟨t.2.1.trans hst.1, hst.2.trans hb⟩
      calc ‖(A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s))‖
          ≤ ‖A (clampIcc a b (ha.trans hb) s)‖ *
              ‖((V ^ n) w) (clampIcc a b (ha.trans hb) s)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖A‖ * ((‖A‖ * |(clampIcc a b (ha.trans hb) s : ℝ)|) ^ n / (n.factorial : ℝ) * ‖w‖) :=
            mul_le_mul (A.norm_coe_le_norm _) (ih w _) (norm_nonneg _) (norm_nonneg A)
        _ = ‖A‖ * ((‖A‖ * |s|) ^ n / (n.factorial : ℝ) * ‖w‖) := by
            rw [clampIcc_of_mem (ha.trans hb) hs_Icc]
    rcases le_total 0 (t : ℝ) with ht_nonneg | ht_nonpos
    · have h1 : ‖∫ s in (0 : ℝ)..(t : ℝ),
          (A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s))‖ ≤
          ∫ s in (0 : ℝ)..(t : ℝ),
          ‖(A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s))‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht_nonneg
      have h2 : ∫ s in (0 : ℝ)..(t : ℝ),
          ‖(A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s))‖ ≤
          ∫ s in (0 : ℝ)..(t : ℝ), ‖A‖ * ((‖A‖ * s) ^ n / (n.factorial : ℝ) * ‖w‖) := by
        refine intervalIntegral.integral_mono_on ht_nonneg
          (hg_cont.norm.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
        intro s hs
        have hs' : s ∈ Set.uIcc (0 : ℝ) (t : ℝ) := Set.Icc_subset_uIcc hs
        simpa [abs_of_nonneg hs.1] using hg_bound s hs'
      have h3 : ∫ s in (0 : ℝ)..(t : ℝ), ‖A‖ * ((‖A‖ * s) ^ n / (n.factorial : ℝ) * ‖w‖) =
          (‖A‖ * (t : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖w‖ := by
        let F : ℝ → ℝ := fun s => (‖A‖ * s) ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖w‖
        have hF : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
            HasDerivAt F (‖A‖ * ((‖A‖ * s) ^ n / (n.factorial : ℝ) * ‖w‖)) s := by
          intro s _
          have hlin : HasDerivAt (fun x : ℝ => ‖A‖ * x) ‖A‖ s := by
            simpa using (hasDerivAt_id s).const_mul ‖A‖
          have hpow := hlin.pow (n + 1)
          have hdiv := (hpow.div_const ((n + 1).factorial : ℝ)).mul_const ‖w‖
          convert hdiv using 1
          rw [Nat.factorial_succ]
          push_cast
          field_simp [Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n), Nat.cast_add_one_ne_zero n]
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        simpa [F, zero_pow (Nat.succ_ne_zero n)] using heval
      calc ‖∫ s in (0 : ℝ)..(t : ℝ),
              (A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s))‖
          ≤ _ := h1.trans h2
        _ = (‖A‖ * (t : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖w‖ := h3
        _ = (‖A‖ * |(t : ℝ)|) ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖w‖ := by
            rw [abs_of_nonneg ht_nonneg]
    · have hswap : ‖∫ s in (0 : ℝ)..(t : ℝ),
          (A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s))‖ =
          ‖∫ s in (t : ℝ)..0,
          (A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s))‖ := by
        rw [intervalIntegral.integral_symm, norm_neg]
      rw [hswap]
      have h1 : ‖∫ s in (t : ℝ)..0,
          (A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s))‖ ≤
          ∫ s in (t : ℝ)..0,
          ‖(A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s))‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht_nonpos
      have h2 : ∫ s in (t : ℝ)..0,
          ‖(A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s))‖ ≤
          ∫ s in (t : ℝ)..0, ‖A‖ * ((‖A‖ * (-s)) ^ n / (n.factorial : ℝ) * ‖w‖) := by
        refine intervalIntegral.integral_mono_on ht_nonpos
          (hg_cont.norm.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
        intro s hs
        have hs' : s ∈ Set.uIcc (0 : ℝ) (t : ℝ) := Set.Icc_subset_uIcc' hs
        simpa [abs_of_nonpos hs.2] using hg_bound s hs'
      have h3 : ∫ s in (t : ℝ)..0, ‖A‖ * ((‖A‖ * (-s)) ^ n / (n.factorial : ℝ) * ‖w‖) =
          (‖A‖ * (-(t : ℝ))) ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖w‖ := by
        let F : ℝ → ℝ := fun s => -((‖A‖ * (-s)) ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖w‖)
        have hF : ∀ s ∈ Set.uIcc (t : ℝ) 0,
            HasDerivAt F (‖A‖ * ((‖A‖ * (-s)) ^ n / (n.factorial : ℝ) * ‖w‖)) s := by
          intro s _
          have hlin : HasDerivAt (fun x : ℝ => ‖A‖ * (-x)) (-‖A‖) s := by
            have := ((hasDerivAt_id s).neg).const_mul ‖A‖
            simpa using this
          have hpow := hlin.pow (n + 1)
          have hdiv := ((hpow.div_const ((n + 1).factorial : ℝ)).mul_const ‖w‖).neg
          convert hdiv using 1
          rw [Nat.factorial_succ]
          push_cast
          field_simp [Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n), Nat.cast_add_one_ne_zero n]
        have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        simpa [F, zero_pow (Nat.succ_ne_zero n)] using heval
      calc ‖∫ s in (t : ℝ)..0,
              (A (clampIcc a b (ha.trans hb) s)) (((V ^ n) w) (clampIcc a b (ha.trans hb) s))‖
          ≤ _ := h1.trans h2
        _ = (‖A‖ * (-(t : ℝ))) ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖w‖ := h3
        _ = (‖A‖ * |(t : ℝ)|) ^ (n + 1) / ((n + 1).factorial : ℝ) * ‖w‖ := by
            rw [abs_of_nonpos ht_nonpos]

private lemma ring_one_sub_mul_sum {R : Type*} [Ring R] (V : R) (N : ℕ) :
    (1 - V) * (∑ n ∈ Finset.range N, V ^ n) = 1 - V ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
    abel

private lemma ring_sum_mul_one_sub {R : Type*} [Ring R] (V : R) (N : ℕ) :
    (∑ n ∈ Finset.range N, V ^ n) * (1 - V) = 1 - V ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, pow_succ]
    abel

private lemma normedRing_one_sub_inv {R : Type*} [NormedRing R] [CompleteSpace R] (V : R) {C : ℝ}
    (hnorm : ∀ n : ℕ, ‖V ^ n‖ ≤ C ^ n / (n.factorial : ℝ)) :
    (1 - V) * (∑' n : ℕ, V ^ n) = 1 ∧ (∑' n : ℕ, V ^ n) * (1 - V) = 1 := by
  have hsum : Summable (fun n : ℕ => V ^ n) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial C) hnorm
  set S : R := ∑' n : ℕ, V ^ n
  have htend_S : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, V ^ n) atTop (𝓝 S) :=
    hsum.hasSum.tendsto_sum_nat
  have htend_pow : Tendsto (fun N : ℕ => V ^ N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hnorm
      (Real.summable_pow_div_factorial C).tendsto_atTop_zero
  have hleft_lim : Tendsto (fun N : ℕ => 1 - V ^ N) atTop (𝓝 ((1 - V) * S)) := by
    have h : Tendsto (fun N : ℕ => (1 - V) * ∑ n ∈ Finset.range N, V ^ n) atTop
        (𝓝 ((1 - V) * S)) :=
      tendsto_const_nhds.mul htend_S
    simpa [ring_one_sub_mul_sum] using h
  have hright_lim : Tendsto (fun N : ℕ => 1 - V ^ N) atTop (𝓝 (S * (1 - V))) := by
    have h : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, V ^ n) * (1 - V)) atTop
        (𝓝 (S * (1 - V))) :=
      htend_S.mul tendsto_const_nhds
    simpa [ring_sum_mul_one_sub] using h
  have hsub_lim : Tendsto (fun N : ℕ => (1 : R) - V ^ N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub htend_pow
  exact ⟨tendsto_nhds_unique hleft_lim hsub_lim, tendsto_nhds_unique hright_lim hsub_lim⟩

lemma isInvertible_id_sub_volterra_mul {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (A : C(Set.Icc a b, E →L[ℝ] E)) :
    (ContinuousLinearMap.id ℝ C(Set.Icc a b, E) - volterraInt ha hb ∘L mulCLM A).IsInvertible := by
  set V : C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E) := volterraInt ha hb ∘L mulCLM A
  set R : ℝ := max (-a) b
  have hR : 0 ≤ R := le_max_of_le_right hb
  have hnorm : ∀ n : ℕ, ‖V ^ n‖ ≤ (‖A‖ * R) ^ n / (n.factorial : ℝ) := by
    intro n
    have hcoeff : 0 ≤ (‖A‖ * R) ^ n / (n.factorial : ℝ) := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hcoeff fun w => ?_
    rw [ContinuousMap.norm_le _ (mul_nonneg hcoeff (norm_nonneg w))]
    intro t
    have htabs : |(t : ℝ)| ≤ R := by
      rw [abs_le]
      exact ⟨by linarith [t.2.1, le_max_left (-a) b], by linarith [t.2.2, le_max_right (-a) b]⟩
    calc ‖((V ^ n) w) t‖
        ≤ (‖A‖ * |(t : ℝ)|) ^ n / (n.factorial : ℝ) * ‖w‖ :=
          norm_pow_volterra_mul_apply_le ha hb A n w t
      _ ≤ (‖A‖ * R) ^ n / (n.factorial : ℝ) * ‖w‖ := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
            (norm_nonneg w)
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htabs (norm_nonneg A)) n
  obtain ⟨hleft, hright⟩ := normedRing_one_sub_inv V hnorm
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := ∑' n : ℕ, V ^ n) ?_ ?_
  · exact hleft
  · exact hright

end Volterra

/-! ## Section 4: Parametric `C^∞` ODE flows and joint smoothness -/

section ODEFlow

lemma hasFDerivAt_nemytskii {K Λ E F : Type}
    [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Λ × C(K, E) → C(K, F)} {f : Λ × E → F} {lam₀ : Λ} {u₀ : C(K, E)}
    (hfc : ∀ t : K, ContDiffAt ℝ 1 f (lam₀, u₀ t))
    (hG : ∀ᶠ p in 𝓝 (lam₀, u₀), ∀ t : K, G p t = f (p.1, p.2 t)) :
    HasFDerivAt G
      (applyProdL K Λ E F (nemytskiiMap (fderiv ℝ f) (lam₀, u₀))) (lam₀, u₀) := by
  have hloc : ∀ t : K, ∃ r > 0, ∀ z ∈ Metric.ball (lam₀, u₀ t) r,
      HasFDerivAt f (fderiv ℝ f z) z ∧ ContinuousAt (fderiv ℝ f) z := fun t => by
    have hev : ∀ᶠ z in 𝓝 (lam₀, u₀ t), ContDiffAt ℝ (1 : ℕ∞ω) f z :=
      (hfc t).eventually (by simp)
    rw [Filter.eventually_iff_exists_mem] at hev
    obtain ⟨W, hW, hW_cd⟩ := hev
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW
    refine ⟨r, hr, fun z hz => ?_⟩
    have hcd := hW_cd z (hball hz)
    exact ⟨(hcd.differentiableAt (by simp)).hasFDerivAt,
      (hcd.fderiv_right (m := 0) (by simp)).continuousAt⟩
  choose r hr_pos hr_prop using hloc
  have hS_compact : IsCompact (Set.range fun t : K => (lam₀, u₀ t)) :=
    isCompact_range (continuous_const.prodMk u₀.continuous)
  obtain ⟨s, hs⟩ := hS_compact.elim_finite_subcover
    (fun t : K => Metric.ball (lam₀, u₀ t) (r t / 2))
    (fun _ => Metric.isOpen_ball)
    (fun z ⟨t, ht⟩ => Set.mem_iUnion.2 ⟨t, ht ▸ Metric.mem_ball_self (half_pos (hr_pos t))⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨t₀⟩ := ‹Nonempty K›
    obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hs ⟨t₀, rfl⟩)
    exact ⟨t, ht⟩
  set δ₁ : ℝ := s.inf' hs_ne (fun t => r t / 2)
  have hδ₁ : 0 < δ₁ := by
    rw [Finset.lt_inf'_iff]; intro t _; exact half_pos (hr_pos t)
  have hDf_cont : Continuous (fun t : K => fderiv ℝ f (lam₀, u₀ t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hct : ContinuousAt (fderiv ℝ f) (lam₀, u₀ t) :=
      (hr_prop t _ (Metric.mem_ball_self (hr_pos t))).2
    exact hct.comp (g := fderiv ℝ f) (f := fun t : K => (lam₀, u₀ t))
      (continuous_const.prodMk u₀.continuous).continuousAt
  have hDf_eval : ∀ t : K, nemytskiiMap (fderiv ℝ f) (lam₀, u₀) t = fderiv ℝ f (lam₀, u₀ t) := by
    intro t; simp [nemytskiiMap, hDf_cont]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hcov_p : ∀ t : K, ∃ η > 0, ∀ z ∈ Metric.ball (lam₀, u₀ t) η,
      ‖fderiv ℝ f z - fderiv ℝ f (lam₀, u₀ t)‖ ≤ c / 2 := fun t => by
    have hcat : ContinuousAt (fderiv ℝ f) (lam₀, u₀ t) :=
      (hr_prop t _ (Metric.mem_ball_self (hr_pos t))).2
    obtain ⟨η, hη, hη_sub⟩ := Metric.continuousAt_iff.1 hcat (c / 2) (half_pos hc)
    exact ⟨η, hη, fun z hz => by simpa [dist_eq_norm] using (hη_sub hz).le⟩
  choose η hη_pos hη_bound using hcov_p
  obtain ⟨sp, hsp⟩ := hS_compact.elim_finite_subcover
    (fun t : K => Metric.ball (lam₀, u₀ t) (η t / 2))
    (fun _ => Metric.isOpen_ball)
    (fun z ⟨t, ht⟩ => Set.mem_iUnion.2 ⟨t, ht ▸ Metric.mem_ball_self (half_pos (hη_pos t))⟩)
  have hsp_ne : sp.Nonempty := by
    obtain ⟨t₀⟩ := ‹Nonempty K›
    obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hsp ⟨t₀, rfl⟩)
    exact ⟨t, ht⟩
  rw [Filter.eventually_iff_exists_mem] at hG
  obtain ⟨U₀, hU₀, hGeq⟩ := hG
  obtain ⟨δ₀, hδ₀, hU₀_sub⟩ := Metric.mem_nhds_iff.1 hU₀
  set η_min : ℝ := min (min δ₀ δ₁) (sp.inf' hsp_ne (fun t => η t / 2))
  have hη_min : 0 < η_min := by
    refine lt_min (lt_min hδ₀ hδ₁) ?_
    rw [Finset.lt_inf'_iff]; intro t _; exact half_pos (hη_pos t)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hη_min) fun h hh => ?_
  have hh_norm : ‖h‖ < η_min := by simpa [mem_ball_zero_iff] using hh
  have hp_U₀ : (lam₀, u₀) ∈ U₀ := mem_of_mem_nhds hU₀
  have hph_U₀ : (lam₀, u₀) + h ∈ U₀ := by
    apply hU₀_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hh_norm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hbound_norm : ‖G ((lam₀, u₀) + h) - G (lam₀, u₀) -
      (applyProdL K Λ E F (nemytskiiMap (fderiv ℝ f) (lam₀, u₀))) h‖ ≤ c * ‖h‖ := by
    rw [ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg h))]
    intro t
    have hG_lhs : (G ((lam₀, u₀) + h) - G (lam₀, u₀) -
        (applyProdL K Λ E F (nemytskiiMap (fderiv ℝ f) (lam₀, u₀))) h) t =
        f (lam₀ + h.1, u₀ t + h.2 t) - f (lam₀, u₀ t) - fderiv ℝ f (lam₀, u₀ t) (h.1, h.2 t) := by
      simp only [ContinuousMap.sub_apply, applyProdL_apply, applyProdCLM_apply]
      rw [hGeq ((lam₀, u₀) + h) hph_U₀ t, hGeq (lam₀, u₀) hp_U₀ t, hDf_eval t]
      rfl
    rw [hG_lhs]
    set x₀ : Λ × E := (lam₀, u₀ t)
    set v : Λ × E := (h.1, h.2 t)
    have hv_norm : ‖v‖ ≤ ‖h‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      exact max_le (le_max_left _ _) ((h.2.norm_coe_le_norm t).trans (le_max_right _ _))
    have hline : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        HasFDerivAt f (fderiv ℝ f (x₀ + θ • v)) (x₀ + θ • v) := by
      intro θ hθ
      obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hs ⟨t, rfl⟩)
      have hθv_norm : ‖θ • v‖ ≤ ‖h‖ := by
        rw [norm_smul, Real.norm_of_nonneg hθ.1]
        exact (mul_le_of_le_one_left (norm_nonneg v) hθ.2).trans hv_norm
      have hmin_δ : η_min ≤ r i / 2 :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans (Finset.inf'_le (fun q => r q / 2) hi_mem)
      exact (hr_prop i _ (by
        have htri : dist (x₀ + θ • v) (lam₀, u₀ i) < r i := calc
          dist (x₀ + θ • v) (lam₀, u₀ i)
              ≤ dist (x₀ + θ • v) x₀ + dist x₀ (lam₀, u₀ i) := dist_triangle _ _ _
          _ = ‖θ • v‖ + dist x₀ (lam₀, u₀ i) := by simp [dist_eq_norm]
          _ < η_min + r i / 2 := add_lt_add (hθv_norm.trans_lt hh_norm) hi_ball
          _ ≤ r i / 2 + r i / 2 := by linarith [hmin_δ]
          _ = r i := add_halves (r i)
        exact htri)).1
    let g : ℝ → F := fun θ => f (x₀ + θ • v) - θ • fderiv ℝ f x₀ v
    have hg_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g ((fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f x₀) v) θ := by
      intro θ hθ
      have haff : HasDerivAt (fun s : ℝ => x₀ + s • v) v θ := by
        simpa using ((hasDerivAt_id θ).smul_const v).const_add x₀
      have hf_θ := (hline θ hθ).comp_hasDerivAt θ haff
      have hl_θ : HasDerivAt (fun s : ℝ => s • fderiv ℝ f x₀ v) (fderiv ℝ f x₀ v) θ := by
        simpa using (hasDerivAt_id θ).smul_const (fderiv ℝ f x₀ v)
      exact hf_θ.sub hl_θ
    have hg_bound : ∀ θ ∈ Set.Ico (0 : ℝ) 1,
        ‖(fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f x₀) v‖ ≤ c * ‖h‖ := by
      intro θ hθ
      obtain ⟨j, hj_mem, hj_ball⟩ := Set.mem_iUnion₂.1 (hsp ⟨t, rfl⟩)
      have hdist_x0 : dist x₀ (lam₀, u₀ j) < η j / 2 := hj_ball
      have hθv_norm : ‖θ • v‖ ≤ ‖h‖ := by
        rw [norm_smul, Real.norm_of_nonneg hθ.1]
        exact (mul_le_of_le_one_left (norm_nonneg v) hθ.2.le).trans hv_norm
      have hmin_η : η_min ≤ η j / 2 :=
        (min_le_right _ _).trans (Finset.inf'_le (fun q => η q / 2) hj_mem)
      have hdist_tri : dist (x₀ + θ • v) (lam₀, u₀ j) ≤ ‖θ • v‖ + dist x₀ (lam₀, u₀ j) := by
        calc dist (x₀ + θ • v) (lam₀, u₀ j)
            ≤ dist (x₀ + θ • v) x₀ + dist x₀ (lam₀, u₀ j) := dist_triangle _ _ _
          _ = ‖θ • v‖ + dist x₀ (lam₀, u₀ j) := by simp [dist_eq_norm]
      have hdist_z : dist (x₀ + θ • v) (lam₀, u₀ j) < η j := by linarith
      have hsub1 := hη_bound j (x₀ + θ • v) hdist_z
      have hsub0 := hη_bound j x₀ (hdist_x0.trans (half_lt_self (hη_pos j)))
      have hdiff_op : ‖fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f x₀‖ ≤ c := by
        calc ‖fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f x₀‖
            = ‖(fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f (lam₀, u₀ j)) -
                (fderiv ℝ f x₀ - fderiv ℝ f (lam₀, u₀ j))‖ := by congr 1; abel
          _ ≤ ‖fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f (lam₀, u₀ j)‖ +
                ‖fderiv ℝ f x₀ - fderiv ℝ f (lam₀, u₀ j)‖ := norm_sub_le _ _
          _ ≤ c / 2 + c / 2 := add_le_add hsub1 hsub0
          _ = c := add_halves c
      calc ‖(fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f x₀) v‖
          ≤ ‖fderiv ℝ f (x₀ + θ • v) - fderiv ℝ f x₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ c * ‖h‖ := mul_le_mul hdiff_op hv_norm (norm_nonneg _) hc.le
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun θ hθ => (hg_deriv θ hθ).hasDerivWithinAt) hg_bound
    simpa [g, x₀, v, sub_right_comm] using hmvt
  simpa [Real.norm_eq_abs, abs_of_pos hc] using hbound_norm

/-- Solution map `S : Λ × E → C(Set.Icc a b, E)` of an ODE `y' = f (lam, y)` around an
existing solution `u₀` on `[a, b]` (`a ≤ 0 ≤ b`). -/
structure ParametricODESolution {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (f : Λ × E → E) (U : Set (Λ × E)) (lam₀ : Λ) (x₀ : E) (u₀ : ℝ → E) where
  solMap : Λ × E → C(Set.Icc a b, E)
  contDiff_solMap : ContDiffAt ℝ (⊤ : ℕ∞) solMap (lam₀, x₀)
  solMap_self : ∀ t : Set.Icc a b, solMap (lam₀, x₀) t = u₀ t
  solMap_mem : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ t : Set.Icc a b, (p.1, solMap p t) ∈ U
  solMap_zero : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ ha : a ≤ 0, ∀ hb : 0 ≤ b, solMap p ⟨0, ha, hb⟩ = p.2
  solMap_integral : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ (ha : a ≤ 0) (hb : 0 ≤ b) (t : Set.Icc a b),
    solMap p t = p.2 + ∫ s in (0 : ℝ)..(t : ℝ), f (p.1, solMap p (clampIcc a b (ha.trans hb) s))
  solMap_derivWithin : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ (hab : a ≤ b) (t : Set.Icc a b),
    HasDerivWithinAt (fun s => solMap p (clampIcc a b hab s)) (f (p.1, solMap p t)) (Set.Icc a b) t
  variational_integral : ∀ (ha : a ≤ 0) (hb : 0 ≤ b) (v : E) (t : Set.Icc a b),
    (fderiv ℝ (fun x => solMap (lam₀, x)) x₀ v) t = v +
      ∫ s in (0 : ℝ)..(t : ℝ),
        (fderiv ℝ (fun y => f (lam₀, y)) (u₀ s))
          ((fderiv ℝ (fun x => solMap (lam₀, x)) x₀ v) (clampIcc a b (ha.trans hb) s))

lemma exists_parametricODESolution {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {f : Λ × E → E} {U : Set (Λ × E)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {lam₀ : Λ} {x₀ : E} {u₀ : ℝ → E}
    (hu₀_mem : ∀ t ∈ Set.Icc a b, (lam₀, u₀ t) ∈ U)
    (hu₀_zero : u₀ 0 = x₀)
    (hu₀_ode : ∀ t ∈ Set.Icc a b, HasDerivWithinAt u₀ (f (lam₀, u₀ t)) (Set.Icc a b) t) :
    Nonempty (ParametricODESolution a b f U lam₀ x₀ u₀) := by
  have hab : a ≤ b := ha.trans hb
  have hu₀_cont : ContinuousOn u₀ (Set.Icc a b) := fun t ht => (hu₀_ode t ht).continuousWithinAt
  let u₀C : C(Set.Icc a b, E) :=
    { toFun := fun t => u₀ t
      continuous_toFun := continuousOn_iff_continuous_domRestrict.1 hu₀_cont }
  have hu₀C_eq : ∀ t : Set.Icc a b, u₀C t = u₀ t := fun _ => rfl
  let projLamU : (Λ × E) × C(Set.Icc a b, E) →L[ℝ] Λ × C(Set.Icc a b, E) :=
    ((ContinuousLinearMap.fst ℝ Λ E).comp (ContinuousLinearMap.fst ℝ (Λ × E) C(Set.Icc a b, E))).prod
      (ContinuousLinearMap.snd ℝ (Λ × E) C(Set.Icc a b, E))
  let projX : (Λ × E) × C(Set.Icc a b, E) →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ Λ E).comp (ContinuousLinearMap.fst ℝ (Λ × E) C(Set.Icc a b, E))
  let projU : (Λ × E) × C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E) :=
    ContinuousLinearMap.snd ℝ (Λ × E) C(Set.Icc a b, E)
  let Φ : (Λ × E) × C(Set.Icc a b, E) → C(Set.Icc a b, E) :=
    fun p => projU p - constCLM (Set.Icc a b) (projX p) -
      volterraInt ha hb (nemytskiiMap f (projLamU p))
  have : Nonempty (Set.Icc a b) := ⟨⟨0, ha, hb⟩⟩
  have hN_eq : ∀ᶠ q in 𝓝 (lam₀, u₀C), ∀ t : Set.Icc a b, nemytskiiMap f q t = f (q.1, q.2 t) := by
    refine nemytskiiMap_eventuallyEq_of_continuous (K := Set.Icc a b) (f := f) (lam₀ := lam₀) (u₀ := u₀C)
      fun t => ⟨U, hU.mem_nhds (hu₀_mem t t.2), hf.continuousOn⟩
  have hN_cd : ContDiffAt ℝ (⊤ : ℕ∞) (nemytskiiMap f) (lam₀, u₀C) :=
    contDiffAt_nemytskii_top hU hf (fun t => hu₀_mem t t.2) hN_eq
  have hΦ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φ ((lam₀, x₀), u₀C) := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) projU ((lam₀, x₀), u₀C) := by fun_prop
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => constCLM (Set.Icc a b) (projX p)) ((lam₀, x₀), u₀C) := by
      fun_prop
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p => volterraInt ha hb (nemytskiiMap f (projLamU p))) ((lam₀, x₀), u₀C) := by
      have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => nemytskiiMap f (projLamU p)) ((lam₀, x₀), u₀C) :=
        hN_cd.comp ((lam₀, x₀), u₀C) projLamU.contDiff.contDiffAt
      exact (volterraInt ha hb).contDiff.contDiffAt.comp ((lam₀, x₀), u₀C) hc1
    exact (h1.sub h2).sub h3
  have hN_fderiv : HasFDerivAt (nemytskiiMap f)
      (applyProdL (Set.Icc a b) Λ E E (nemytskiiMap (fderiv ℝ f) (lam₀, u₀C))) (lam₀, u₀C) :=
    hasFDerivAt_nemytskii (fun t => (hf.contDiffAt (hU.mem_nhds (hu₀_mem t t.2))).of_le (by simp)) hN_eq
  let L : ((Λ × E) × C(Set.Icc a b, E)) →L[ℝ] C(Set.Icc a b, E) :=
    projU - (constCLM (Set.Icc a b)).comp projX -
      ((volterraInt ha hb).comp (applyProdL (Set.Icc a b) Λ E E
        (nemytskiiMap (fderiv ℝ f) (lam₀, u₀C)))).comp projLamU
  have hΦ_fderiv : HasFDerivAt Φ L ((lam₀, x₀), u₀C) := by
    have h1 : HasFDerivAt projU projU ((lam₀, x₀), u₀C) := projU.hasFDerivAt
    have h2 : HasFDerivAt (fun p => constCLM (Set.Icc a b) (projX p))
        ((constCLM (Set.Icc a b)).comp projX) ((lam₀, x₀), u₀C) :=
      (constCLM (Set.Icc a b) |>.comp projX).hasFDerivAt
    have h3 : HasFDerivAt (fun p => volterraInt ha hb (nemytskiiMap f (projLamU p)))
        (((volterraInt ha hb).comp (applyProdL (Set.Icc a b) Λ E E
          (nemytskiiMap (fderiv ℝ f) (lam₀, u₀C)))).comp projLamU) ((lam₀, x₀), u₀C) := by
      have h3a : HasFDerivAt (fun p => nemytskiiMap f (projLamU p))
          ((applyProdL (Set.Icc a b) Λ E E
            (nemytskiiMap (fderiv ℝ f) (lam₀, u₀C))).comp projLamU) ((lam₀, x₀), u₀C) :=
        hN_fderiv.comp (g := nemytskiiMap f) ((lam₀, x₀), u₀C) projLamU.hasFDerivAt
      exact (volterraInt ha hb).hasFDerivAt.comp ((lam₀, x₀), u₀C) h3a
    exact (h1.sub h2).sub h3
  have hL_eq : fderiv ℝ Φ ((lam₀, x₀), u₀C) = L := hΦ_fderiv.fderiv
  have hDf_raw_cont : Continuous fun t : Set.Icc a b => fderiv ℝ f (lam₀, u₀C t) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hcd : ContDiffAt ℝ (1 : ℕ∞ω) f (lam₀, u₀C t) :=
      (hf.contDiffAt (hU.mem_nhds (hu₀_mem t t.2))).of_le (by simp)
    have hcat : ContinuousAt (fderiv ℝ f) (lam₀, u₀C t) :=
      (hcd.fderiv_right (m := 0) (by simp)).continuousAt
    exact hcat.comp (g := fderiv ℝ f) (f := fun t : Set.Icc a b => (lam₀, u₀C t))
      (continuous_const.prodMk u₀C.continuous).continuousAt
  have hDf_cont : Continuous fun t : Set.Icc a b =>
      (fderiv ℝ f (lam₀, u₀C t)).comp (ContinuousLinearMap.inr ℝ Λ E) :=
    (isBoundedBilinearMap_comp.isBoundedLinearMap_left
      (ContinuousLinearMap.inr ℝ Λ E)).toContinuousLinearMap.continuous.comp hDf_raw_cont
  let A_lin : C(Set.Icc a b, E →L[ℝ] E) :=
    { toFun := fun t => (fderiv ℝ f (lam₀, u₀C t)).comp (ContinuousLinearMap.inr ℝ Λ E)
      continuous_toFun := hDf_cont }
  have hL_inr : fderiv ℝ Φ ((lam₀, x₀), u₀C) ∘L ContinuousLinearMap.inr ℝ (Λ × E) C(Set.Icc a b, E) =
      ContinuousLinearMap.id ℝ C(Set.Icc a b, E) - volterraInt ha hb ∘L mulCLM A_lin := by
    rw [hL_eq]
    refine ContinuousLinearMap.ext fun w => ContinuousMap.ext fun t => ?_
    have hDf_at : ∀ s : Set.Icc a b,
        nemytskiiMap (fderiv ℝ f) (lam₀, u₀C) s = fderiv ℝ f (lam₀, u₀C s) := by
      intro s; simp [nemytskiiMap, hDf_raw_cont]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      sub_apply, ContinuousLinearMap.id_apply, L, projU, projX, projLamU,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
      ContinuousMap.sub_apply, map_zero, sub_zero]
    congr 1
    congr 1
    congr 1
    refine ContinuousMap.ext fun s => ?_
    rw [mulCLM_apply, applyProdL_apply, applyProdCLM_apply, hDf_at s]
    rfl
  have hInv : (fderiv ℝ Φ ((lam₀, x₀), u₀C) ∘L ContinuousLinearMap.inr ℝ (Λ × E) C(Set.Icc a b, E)).IsInvertible := by
    rw [hL_inr]
    exact isInvertible_id_sub_volterra_mul ha hb A_lin
  have hpn : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  let S : Λ × E → C(Set.Icc a b, E) := hΦ_cd.implicitFunction hpn hInv
  have hS_cd : ContDiffAt ℝ (⊤ : ℕ∞) S (lam₀, x₀) :=
    hΦ_cd.contDiffAt_implicitFunction hpn hInv
  have hS_self : S (lam₀, x₀) = u₀C :=
    hΦ_cd.implicitFunction_apply_self hpn hInv
  have hΦ_zero : Φ ((lam₀, x₀), u₀C) = 0 := by
    ext t
    have hN_at : ∀ s : Set.Icc a b, nemytskiiMap f (lam₀, u₀C) s = f (lam₀, u₀C s) :=
      hN_eq.self_of_nhds
    have hsub_int : ∫ s in (0 : ℝ)..(t : ℝ), f (lam₀, u₀C (clampIcc a b hab s)) = u₀ t - u₀ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right ?_ ?_ ?_
      · exact hu₀_cont.mono (Set.uIcc_subset_Icc ⟨ha, hb⟩ t.2)
      · intro s hs
        have hs_Ioo : s ∈ Set.Ioo a b :=
          ⟨(le_min ha t.2.1).trans_lt hs.1, hs.2.trans_le (max_le hb t.2.2)⟩
        have hIcc_nhd : Set.Icc a b ∈ 𝓝 s := Icc_mem_nhds hs_Ioo.1 hs_Ioo.2
        have hderiv_s : HasDerivAt u₀ (f (lam₀, u₀ s)) s :=
          (hu₀_ode s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩).hasDerivAt hIcc_nhd
        have hclamp_s : u₀C (clampIcc a b hab s) = u₀ s := by
          rw [hu₀C_eq, clampIcc_of_mem hab ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩]
        rw [hclamp_s]
        exact hderiv_s.hasDerivWithinAt
      · have hf_cont_R : Continuous fun s : ℝ => f (lam₀, u₀C (clampIcc a b hab s)) :=
          hf.continuousOn.comp_continuous
            (continuous_const.prodMk (u₀C.continuous.comp (continuous_clampIcc a b hab)))
            (fun s => hu₀_mem _ (clampIcc a b hab s).2)
        exact hf_cont_R.intervalIntegrable 0 t
    dsimp only [Φ, ContinuousMap.sub_apply, projU, projX, projLamU,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      constCLM_apply, ContinuousMap.zero_apply, volterraInt_apply]
    have hvol_eq : (∫ s in (0 : ℝ)..(t : ℝ), nemytskiiMap f (lam₀, u₀C) (clampIcc a b hab s)) =
        ∫ s in (0 : ℝ)..(t : ℝ), f (lam₀, u₀C (clampIcc a b hab s)) := by
      refine intervalIntegral.integral_congr fun s _ => hN_at _
    change u₀C t - x₀ - ∫ s in (0 : ℝ)..(t : ℝ), nemytskiiMap f (lam₀, u₀C) (clampIcc a b hab s) = 0
    rw [hvol_eq, hsub_int, hu₀_zero, hu₀C_eq t]
    abel
  have hS_imp : ∀ᶠ p in 𝓝 (lam₀, x₀), Φ (p, S p) = 0 := by
    filter_upwards [hΦ_cd.eventually_apply_implicitFunction hpn hInv] with p hp
    rwa [hΦ_zero] at hp
  have hS_pair_tend : Tendsto (fun p : Λ × E => (p.1, S p)) (𝓝 (lam₀, x₀)) (𝓝 (lam₀, u₀C)) := by
    have h0 : ContinuousAt (fun p : Λ × E => (p.1, S p)) (lam₀, x₀) :=
      continuousAt_fst.prodMk hS_cd.continuousAt
    simpa [hS_self] using h0.tendsto
  have hS_N_eq : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ t : Set.Icc a b, nemytskiiMap f (p.1, S p) t = f (p.1, S p t) :=
    hS_pair_tend.eventually hN_eq
  have hS_mem : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ t : Set.Icc a b, (p.1, S p t) ∈ U := by
    have hcov : ∀ t : Set.Icc a b, ∃ r > 0, Metric.ball (lam₀, u₀C t) r ⊆ U := fun t =>
      Metric.isOpen_iff.1 hU (lam₀, u₀C t) (hu₀_mem t t.2)
    choose r hr_pos hr_sub using hcov
    have hS_compact : IsCompact (Set.range fun t : Set.Icc a b => (lam₀, u₀C t)) :=
      isCompact_range (continuous_const.prodMk u₀C.continuous)
    obtain ⟨s, hs⟩ := hS_compact.elim_finite_subcover
      (fun t : Set.Icc a b => Metric.ball (lam₀, u₀C t) (r t / 2))
      (fun _ => Metric.isOpen_ball)
      (fun z ⟨t, ht⟩ => Set.mem_iUnion.2 ⟨t, ht ▸ Metric.mem_ball_self (half_pos (hr_pos t))⟩)
    have hs_ne : s.Nonempty := by
      obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hs ⟨⟨0, ha, hb⟩, rfl⟩)
      exact ⟨t, ht⟩
    set δ : ℝ := s.inf' hs_ne (fun t => r t / 2)
    have hδ : 0 < δ := by rw [Finset.lt_inf'_iff]; intro t _; exact half_pos (hr_pos t)
    filter_upwards [hS_pair_tend.eventually (Metric.ball_mem_nhds (lam₀, u₀C) hδ)] with p hp t
    obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hs ⟨t, rfl⟩)
    have hdp : dist (p.1, S p t) (lam₀, u₀C t) ≤ dist (p.1, S p) (lam₀, u₀C) := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_le (le_max_left _ _) ((ContinuousMap.dist_apply_le_dist t).trans (le_max_right _ _))
    have hmem : (p.1, S p t) ∈ Metric.ball (lam₀, u₀C i) (r i) := calc
      dist (p.1, S p t) (lam₀, u₀C i)
          ≤ dist (p.1, S p t) (lam₀, u₀C t) + dist (lam₀, u₀C t) (lam₀, u₀C i) := dist_triangle _ _ _
      _ < δ + r i / 2 := add_lt_add (hdp.trans_lt hp) hi_ball
      _ ≤ r i / 2 + r i / 2 := by gcongr; exact Finset.inf'_le (fun j => r j / 2) hi_mem
      _ = r i := add_halves (r i)
    exact hr_sub i hmem
  have hS_int : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ (ha' : a ≤ 0) (hb' : 0 ≤ b) (t : Set.Icc a b),
      S p t = p.2 + ∫ s in (0 : ℝ)..(t : ℝ), f (p.1, S p (clampIcc a b (ha'.trans hb') s)) := by
    filter_upwards [hS_imp, hS_N_eq] with p hp hNp ha' hb' t
    have ht0 := congrArg (fun u : C(Set.Icc a b, E) => u t) hp
    change S p t - p.2 - ∫ s in (0 : ℝ)..(t : ℝ), nemytskiiMap f (p.1, S p) (clampIcc a b hab s) = 0 at ht0
    have hvol : (∫ s in (0 : ℝ)..(t : ℝ), nemytskiiMap f (p.1, S p) (clampIcc a b hab s)) =
        ∫ s in (0 : ℝ)..(t : ℝ), f (p.1, S p (clampIcc a b (ha'.trans hb') s)) :=
      intervalIntegral.integral_congr fun s _ => by simp [hNp _]
    rw [hvol] at ht0
    exact sub_eq_zero.1 (by simpa [sub_sub] using ht0)
  have hS_zero : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ ha' : a ≤ 0, ∀ hb' : 0 ≤ b, S p ⟨0, ha', hb'⟩ = p.2 := by
    filter_upwards [hS_int] with p hp ha' hb'
    have h0 := hp ha' hb' ⟨0, ha', hb'⟩
    simpa using h0
  have hS_derivWithin : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ (hab' : a ≤ b) (t : Set.Icc a b),
      HasDerivWithinAt (fun s => S p (clampIcc a b hab' s)) (f (p.1, S p t)) (Set.Icc a b) t := by
    filter_upwards [hS_int, hS_mem] with p hp_int hp_mem hab' t
    let g : ℝ → E := fun r => p.2 + ∫ s in (0 : ℝ)..r, f (p.1, S p (clampIcc a b hab' s))
    have hg_cont : Continuous fun s : ℝ => f (p.1, S p (clampIcc a b hab' s)) :=
      hf.continuousOn.comp_continuous
        (continuous_const.prodMk ((S p).continuous.comp (continuous_clampIcc a b hab')))
        (fun s => hp_mem _)
    have hg_deriv : HasDerivAt g (f (p.1, S p (clampIcc a b hab' t))) t := by
      have hi := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter _ _)
        hg_cont.continuousAt
      simpa [g] using hi.const_add p.2
    have hcl_t : clampIcc a b hab' t = t := Subtype.ext (clampIcc_of_mem hab' t.2)
    rw [hcl_t] at hg_deriv
    refine hg_deriv.hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · have hs' : S p ⟨s, hs⟩ = g s := by
        simpa [g] using hp_int ha hb ⟨s, hs⟩
      calc S p (clampIcc a b hab' s)
          = S p ⟨s, hs⟩ := by congr 1; ext; exact clampIcc_of_mem hab' hs
        _ = g s := hs'
    · calc S p (clampIcc a b hab' t)
          = S p t := by rw [hcl_t]
        _ = g t := by simpa [g] using hp_int ha hb t
  have hvar : ∀ (ha' : a ≤ 0) (hb' : 0 ≤ b) (v : E) (t : Set.Icc a b),
      (fderiv ℝ (fun x => S (lam₀, x)) x₀ v) t = v +
        ∫ s in (0 : ℝ)..(t : ℝ),
          (fderiv ℝ (fun y => f (lam₀, y)) (u₀ s))
            ((fderiv ℝ (fun x => S (lam₀, x)) x₀ v) (clampIcc a b (ha'.trans hb') s)) := by
    intro ha' hb' v t
    have hstrict := hΦ_cd.hasStrictFDerivAt_implicitFunction hpn hInv
    have hslice : HasFDerivAt (fun x : E => S (lam₀, x))
        ((-( (fderiv ℝ Φ ((lam₀, x₀), u₀C) ∘L ContinuousLinearMap.inr ℝ (Λ × E) C(Set.Icc a b, E)).inverse ∘L
          (fderiv ℝ Φ ((lam₀, x₀), u₀C) ∘L ContinuousLinearMap.inl ℝ (Λ × E) C(Set.Icc a b, E)))) ∘L
          ContinuousLinearMap.inr ℝ Λ E) x₀ :=
      hstrict.hasFDerivAt.comp x₀ ((hasFDerivAt_const lam₀ x₀).prodMk (hasFDerivAt_id x₀))
    have hL_inl : (fderiv ℝ Φ ((lam₀, x₀), u₀C) ∘L ContinuousLinearMap.inl ℝ (Λ × E) C(Set.Icc a b, E))
        (0, v) = -constCLM (Set.Icc a b) v := by
      rw [hL_eq]
      refine ContinuousMap.ext fun s => ?_
      change (0 : C(Set.Icc a b, E)) s - constCLM (Set.Icc a b) v s -
          volterraInt ha hb (applyProdL (Set.Icc a b) Λ E E
            (nemytskiiMap (fderiv ℝ f) (lam₀, u₀C)) ((0 : Λ), (0 : C(Set.Icc a b, E)))) s =
        -(constCLM (Set.Icc a b) v) s
      have h0 : ((0 : Λ), (0 : C(Set.Icc a b, E))) = 0 := rfl
      rw [h0, map_zero, map_zero]
      simp only [ContinuousMap.zero_apply, zero_sub, sub_zero]
    have hw_eq : fderiv ℝ (fun x => S (lam₀, x)) x₀ v =
        (fderiv ℝ Φ ((lam₀, x₀), u₀C) ∘L ContinuousLinearMap.inr ℝ (Λ × E) C(Set.Icc a b, E)).inverse
          (constCLM (Set.Icc a b) v) := by
      rw [hslice.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        neg_apply, hL_inl, map_neg, neg_neg]
    have hL2_app :
        (fderiv ℝ Φ ((lam₀, x₀), u₀C) ∘L ContinuousLinearMap.inr ℝ (Λ × E) C(Set.Icc a b, E))
          (fderiv ℝ (fun x => S (lam₀, x)) x₀ v) = constCLM (Set.Icc a b) v := by
      rw [hw_eq]
      exact ((hInv.inverse_apply_eq (y := constCLM (Set.Icc a b) v)).1 rfl).symm
    have hpt := congrArg (fun u : C(Set.Icc a b, E) => u t) hL2_app
    rw [hL_inr] at hpt
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, volterraInt_apply, mulCLM_apply, constCLM_apply,
      ContinuousMap.sub_apply] at hpt
    have hDf_slice : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        A_lin (clampIcc a b hab s) = fderiv ℝ (fun y => f (lam₀, y)) (u₀ s) := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc a b := Set.uIcc_subset_Icc ⟨ha, hb⟩ t.2 hs
      have hclamp : clampIcc a b hab s = ⟨s, hs_Icc⟩ := by ext; exact clampIcc_of_mem hab hs_Icc
      rw [hclamp]
      have hdiff_f : DifferentiableAt ℝ f (lam₀, u₀ s) :=
        ((hf.contDiffAt (hU.mem_nhds (hu₀_mem s hs_Icc))).differentiableAt (by simp))
      have hinr : HasFDerivAt (fun y : E => (lam₀, y)) (ContinuousLinearMap.inr ℝ Λ E) (u₀ s) :=
        ((hasFDerivAt_const lam₀ (u₀ s)).prodMk (hasFDerivAt_id (u₀ s))).congr_fderiv
          (ContinuousLinearMap.ext fun w => by simp)
      have hcomp : HasFDerivAt (fun y => f (lam₀, y))
          ((fderiv ℝ f (lam₀, u₀ s)).comp (ContinuousLinearMap.inr ℝ Λ E)) (u₀ s) :=
        hdiff_f.hasFDerivAt.comp (u₀ s) hinr
      rw [hcomp.fderiv]
      rfl
    have hvol_var :
        (∫ s in (0 : ℝ)..(t : ℝ),
          A_lin (clampIcc a b hab s) ((fderiv ℝ (fun x => S (lam₀, x)) x₀ v) (clampIcc a b hab s))) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (fderiv ℝ (fun y => f (lam₀, y)) (u₀ s))
            ((fderiv ℝ (fun x => S (lam₀, x)) x₀ v) (clampIcc a b (ha'.trans hb') s)) :=
      intervalIntegral.integral_congr fun s hs => by rw [hDf_slice s hs]
    rw [hvol_var] at hpt
    exact eq_add_of_sub_eq hpt
  exact ⟨⟨S, hS_cd, fun t => by rw [hS_self]; rfl, hS_mem, hS_zero, hS_int, hS_derivWithin, hvar⟩⟩

lemma parametricODESolution_joint_contDiffAt {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {f : Λ × E → E} {U : Set (Λ × E)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {lam₀ : Λ} {x₀ : E} {u₀ : ℝ → E}
    (hu₀_mem : ∀ t ∈ Set.Icc a b, (lam₀, u₀ t) ∈ U)
    (hu₀_zero : u₀ 0 = x₀)
    (hu₀_ode : ∀ t ∈ Set.Icc a b, HasDerivWithinAt u₀ (f (lam₀, u₀ t)) (Set.Icc a b) t)
    (sol : ParametricODESolution a b f U lam₀ x₀ u₀)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Λ × E => sol.solMap q.2 (clampIcc a b (ha.le.trans hb.le) q.1))
      (t₀, lam₀, x₀) := by
  have hab : a ≤ b := ha.le.trans hb.le
  let fR : (ℝ × Λ) × E → E := fun ((t, lam), y) => t • f (lam, y)
  let UR : Set ((ℝ × Λ) × E) := { q | (q.1.2, q.2) ∈ U }
  have hUR_open : IsOpen UR :=
    hU.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hfR : ContDiffOn ℝ (⊤ : ℕ∞) fR UR := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × Λ) × E => q.1.1) UR := by fun_prop
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × Λ) × E => f (q.1.2, q.2)) UR :=
      hf.comp (by fun_prop) (fun q hq => hq)
    exact h1.smul h2
  let v₀ : ℝ → E := fun s => u₀ (t₀ * s)
  have hv₀_in_Ioo : ∀ s ∈ Set.Icc (0 : ℝ) 1, t₀ * s ∈ Set.Ioo a b := by
    intro s hs
    rcases le_total 0 t₀ with ht₀_nn | ht₀_np
    · exact ⟨ha.trans_le (mul_nonneg ht₀_nn hs.1),
        (mul_le_of_le_one_right ht₀_nn hs.2).trans_lt ht₀.2⟩
    · exact ⟨ht₀.1.trans_le (by nlinarith [hs.1, hs.2, ht₀_np]),
        (mul_nonpos_of_nonpos_of_nonneg ht₀_np hs.1).trans_lt hb⟩
  have hv₀_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ((t₀, lam₀), v₀ s) ∈ UR := fun s hs =>
    hu₀_mem (t₀ * s) (Set.Ioo_subset_Icc_self (hv₀_in_Ioo s hs))
  have hv₀_ode : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt v₀ (fR ((t₀, lam₀), v₀ s)) (Set.Icc 0 1) s := by
    intro s hs
    have hIoo := hv₀_in_Ioo s hs
    have hdu : HasDerivAt u₀ (f (lam₀, u₀ (t₀ * s))) (t₀ * s) :=
      (hu₀_ode (t₀ * s) (Set.Ioo_subset_Icc_self hIoo)).hasDerivAt (Icc_mem_nhds hIoo.1 hIoo.2)
    have hm : HasDerivAt (fun r : ℝ => t₀ * r) t₀ s := by simpa using (hasDerivAt_id s).const_mul t₀
    exact (hdu.scomp s hm).hasDerivWithinAt
  obtain ⟨solR⟩ := exists_parametricODESolution (a := 0) (b := 1) (x₀ := x₀)
    (le_rfl : (0 : ℝ) ≤ 0) (zero_le_one : (0 : ℝ) ≤ 1)
    hUR_open hfR hv₀_mem (by simp [v₀, hu₀_zero]) hv₀_ode
  have hS_joint : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Λ × E => evalCLM (K := Set.Icc (0 : ℝ) 1) ⟨1, zero_le_one, le_rfl⟩
        (solR.solMap ((q.1, q.2.1), q.2.2))) (t₀, lam₀, x₀) := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞)
        (evalCLM (K := Set.Icc (0 : ℝ) 1) (E := E) ⟨1, zero_le_one, le_rfl⟩) := by fun_prop
    have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Λ × E => ((q.1, q.2.1), q.2.2)) (t₀, lam₀, x₀) := by
      fun_prop
    exact hlin.contDiffAt.comp (t₀, lam₀, x₀) (solR.contDiff_solMap.comp (t₀, lam₀, x₀) harg)
  have hv₀_contOn : ContinuousOn v₀ (Set.Icc (0 : ℝ) 1) := fun s hs =>
    (hv₀_ode s hs).continuousWithinAt
  let v₀C : C(Set.Icc (0 : ℝ) 1, E) :=
    { toFun := fun s => v₀ s
      continuous_toFun := continuousOn_iff_continuous_domRestrict.1 hv₀_contOn }
  have hLip_cov : ∀ s : Set.Icc (0 : ℝ) 1, ∃ r > 0, ∃ M : ℝ≥0,
      Metric.ball (lam₀, v₀C s) r ⊆ U ∧
      ∀ z ∈ Metric.ball (lam₀, v₀C s) r, ‖fderiv ℝ (fun y => f (z.1, y)) z.2‖₊ ≤ M := by
    intro s
    have hcd : ContDiffAt ℝ (1 : ℕ∞ω) f (lam₀, v₀C s) :=
      (hf.contDiffAt (hU.mem_nhds (hv₀_mem s s.2))).of_le (by simp)
    have hcat : ContinuousAt (fderiv ℝ f) (lam₀, v₀C s) :=
      (hcd.fderiv_right (m := 0) (by simp)).continuousAt
    obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.1 hU (lam₀, v₀C s) (hv₀_mem s s.2)
    obtain ⟨r₂, hr₂, hbound₂⟩ := Metric.continuousAt_iff.1 hcat 1 zero_lt_one
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ‖fderiv ℝ f (lam₀, v₀C s)‖₊ + 1,
      fun z hz => hsub₁ (Metric.ball_subset_ball (min_le_left _ _) hz), fun z hz => ?_⟩
    have hdz : dist (fderiv ℝ f z) (fderiv ℝ f (lam₀, v₀C s)) < 1 :=
      hbound₂ (Metric.ball_subset_ball (min_le_right _ _) hz)
    have hnorm_z : ‖fderiv ℝ f z‖₊ ≤ ‖fderiv ℝ f (lam₀, v₀C s)‖₊ + 1 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      have := norm_sub_norm_le (fderiv ℝ f z) (fderiv ℝ f (lam₀, v₀C s))
      rw [← dist_eq_norm] at this
      linarith
    have hcomp_deriv : fderiv ℝ (fun y => f (z.1, y)) z.2 =
        (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ Λ E) := by
      have hcdz : ContDiffAt ℝ (1 : ℕ∞ω) f z :=
        (hf.contDiffAt (hU.mem_nhds (hsub₁ (Metric.ball_subset_ball (min_le_left _ _) hz)))).of_le (by simp)
      exact ((hcdz.differentiableAt (by simp)).hasFDerivAt.comp z.2
        ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv
    rw [hcomp_deriv]
    calc ‖(fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ Λ E)‖₊
        ≤ ‖fderiv ℝ f z‖₊ * ‖ContinuousLinearMap.inr ℝ Λ E‖₊ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ f z‖₊ * 1 := by
          gcongr
          exact NNReal.coe_le_coe.1 (by simpa using ContinuousLinearMap.norm_inr_le_one ℝ Λ E)
      _ = ‖fderiv ℝ f z‖₊ := mul_one _
      _ ≤ ‖fderiv ℝ f (lam₀, v₀C s)‖₊ + 1 := hnorm_z
  choose r hr_pos M hsub_U hM_bound using hLip_cov
  have hS_compact : IsCompact (Set.range fun s : Set.Icc (0 : ℝ) 1 => (lam₀, v₀C s)) :=
    isCompact_range (continuous_const.prodMk v₀C.continuous)
  obtain ⟨finS, hfinS⟩ := hS_compact.elim_finite_subcover
    (fun s : Set.Icc (0 : ℝ) 1 => Metric.ball (lam₀, v₀C s) (r s / 2))
    (fun _ => Metric.isOpen_ball)
    (fun z ⟨s, hs⟩ => Set.mem_iUnion.2 ⟨s, hs ▸ Metric.mem_ball_self (half_pos (hr_pos s))⟩)
  have hfinS_ne : finS.Nonempty := by
    obtain ⟨s, hs, _⟩ := Set.mem_iUnion₂.1 (hfinS ⟨⟨0, le_rfl, zero_le_one⟩, rfl⟩)
    exact ⟨s, hs⟩
  set ρ : ℝ := finS.inf' hfinS_ne (fun s => r s / 2)
  have hρ : 0 < ρ := by rw [Finset.lt_inf'_iff]; intro s _; exact half_pos (hr_pos s)
  set M_max : ℝ≥0 := finS.sup' hfinS_ne M
  set K_lip : ℝ≥0 := ⟨(|t₀| + 1) * (M_max : ℝ), by positivity⟩
  have hLip_ball : ∀ (t : ℝ) (lam : Λ) (s : Set.Icc (0 : ℝ) 1),
      |t - t₀| < 1 → dist lam lam₀ < ρ / 2 →
      LipschitzOnWith K_lip (fun y => t • f (lam, y)) (Metric.closedBall (v₀C s) (ρ / 2)) := by
    intro t lam s htt hlam
    refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (𝕜 := ℝ)
      (f' := fun y => t • fderiv ℝ (fun z => f (lam, z)) y) (fun y hy => ?_) (fun y hy => ?_)
      (convex_closedBall _ _)
    · obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hfinS ⟨s, rfl⟩)
      have hdp : dist (lam, y) (lam₀, v₀C s) ≤ ρ / 2 := by
        rw [Prod.dist_eq]
        exact max_le hlam.le hy
      have hmin_r : ρ ≤ r i / 2 := Finset.inf'_le (fun q => r q / 2) hi_mem
      have hmem : (lam, y) ∈ Metric.ball (lam₀, v₀C i) (r i) := calc
        dist (lam, y) (lam₀, v₀C i)
            ≤ dist (lam, y) (lam₀, v₀C s) + dist (lam₀, v₀C s) (lam₀, v₀C i) := dist_triangle _ _ _
        _ < ρ / 2 + r i / 2 := add_lt_add_of_le_of_lt hdp hi_ball
        _ ≤ r i / 2 + r i / 2 := by linarith
        _ = r i := add_halves (r i)
      have hcd : ContDiffAt ℝ (1 : ℕ∞ω) f (lam, y) :=
        (hf.contDiffAt (hU.mem_nhds (hsub_U i hmem))).of_le (by simp)
      have hfd : HasFDerivAt (fun z => f (lam, z))
          ((fderiv ℝ f (lam, y)).comp (ContinuousLinearMap.inr ℝ Λ E)) y :=
        ((hcd.differentiableAt (by simp)).hasFDerivAt.comp y
          ((hasFDerivAt_const lam y).prodMk (hasFDerivAt_id y)))
      rw [hfd.fderiv]
      exact (hfd.const_smul t).hasFDerivWithinAt
    · obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hfinS ⟨s, rfl⟩)
      have hdp : dist (lam, y) (lam₀, v₀C s) ≤ ρ / 2 := by
        rw [Prod.dist_eq]
        exact max_le hlam.le hy
      have hmin_r : ρ ≤ r i / 2 := Finset.inf'_le (fun q => r q / 2) hi_mem
      have hmem : (lam, y) ∈ Metric.ball (lam₀, v₀C i) (r i) := calc
        dist (lam, y) (lam₀, v₀C i)
            ≤ dist (lam, y) (lam₀, v₀C s) + dist (lam₀, v₀C s) (lam₀, v₀C i) := dist_triangle _ _ _
        _ < ρ / 2 + r i / 2 := add_lt_add_of_le_of_lt hdp hi_ball
        _ ≤ r i / 2 + r i / 2 := by linarith
        _ = r i := add_halves (r i)
      have hMi : ‖fderiv ℝ (fun z => f (lam, z)) y‖₊ ≤ M i := hM_bound i (lam, y) hmem
      have hMM : M i ≤ M_max := Finset.le_sup' M hi_mem
      have ht_abs : |t| ≤ |t₀| + 1 := by
        have := abs_sub_abs_le_abs_sub t t₀
        linarith
      rw [← NNReal.coe_le_coe]
      change ‖t • fderiv ℝ (fun z => f (lam, z)) y‖ ≤ (|t₀| + 1) * (M_max : ℝ)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ht_abs (NNReal.coe_le_coe.2 (hMi.trans hMM)) (norm_nonneg _) (by positivity)
  have hu₀_cont : ContinuousOn u₀ (Set.Icc a b) := fun s hs => (hu₀_ode s hs).continuousWithinAt
  let u₀C : C(Set.Icc a b, E) :=
    { toFun := fun s => u₀ s
      continuous_toFun := continuousOn_iff_continuous_domRestrict.1 hu₀_cont }
  have hu₀C_unif : UniformContinuous u₀C := CompactSpace.uniformContinuous_of_continuous u₀C.continuous
  rw [Metric.uniformContinuous_iff] at hu₀C_unif
  obtain ⟨δ_u, hδ_u, hδ_u_spec⟩ := hu₀C_unif (ρ / 4) (by linarith)
  have ht_nbhd : ∀ᶠ q : ℝ × Λ × E in 𝓝 (t₀, lam₀, x₀),
      |q.1 - t₀| < min 1 (min δ_u (min (t₀ - a) (b - t₀))) ∧
      dist q.2.1 lam₀ < ρ / 2 ∧
      dist (sol.solMap q.2) u₀C < ρ / 4 ∧
      dist (solR.solMap ((q.1, q.2.1), q.2.2)) v₀C < ρ / 2 := by
    have ht_lt : ∀ᶠ q : ℝ × Λ × E in 𝓝 (t₀, lam₀, x₀),
        |q.1 - t₀| < min 1 (min δ_u (min (t₀ - a) (b - t₀))) := by
      have hmin : 0 < min 1 (min δ_u (min (t₀ - a) (b - t₀))) :=
        lt_min one_pos (lt_min hδ_u (lt_min (sub_pos.2 ht₀.1) (sub_pos.2 ht₀.2)))
      exact (continuousAt_fst (p := (t₀, lam₀, x₀))).tendsto
        (Metric.ball_mem_nhds t₀ hmin)
    have hlam_lt : ∀ᶠ q : ℝ × Λ × E in 𝓝 (t₀, lam₀, x₀), dist q.2.1 lam₀ < ρ / 2 :=
      (by fun_prop : ContinuousAt (fun q : ℝ × Λ × E => q.2.1) (t₀, lam₀, x₀)).tendsto
        (Metric.ball_mem_nhds lam₀ (div_pos hρ (by norm_num : (0 : ℝ) < 2)))
    have hS_lt : ∀ᶠ q : ℝ × Λ × E in 𝓝 (t₀, lam₀, x₀), dist (sol.solMap q.2) u₀C < ρ / 4 := by
      have h1 : Tendsto (fun q : ℝ × Λ × E => sol.solMap q.2) (𝓝 (t₀, lam₀, x₀)) (𝓝 u₀C) := by
        have hself : sol.solMap (lam₀, x₀) = u₀C := by ext s; exact sol.solMap_self s
        rw [← hself]
        exact sol.contDiff_solMap.continuousAt.tendsto.comp continuousAt_snd.tendsto
      exact h1 (Metric.ball_mem_nhds u₀C (div_pos hρ (by norm_num : (0 : ℝ) < 4)))
    have hSR_lt : ∀ᶠ q : ℝ × Λ × E in 𝓝 (t₀, lam₀, x₀),
        dist (solR.solMap ((q.1, q.2.1), q.2.2)) v₀C < ρ / 2 := by
      have h1 : Tendsto (fun q : ℝ × Λ × E => solR.solMap ((q.1, q.2.1), q.2.2))
          (𝓝 (t₀, lam₀, x₀)) (𝓝 v₀C) := by
        have hself : solR.solMap ((t₀, lam₀), x₀) = v₀C := by ext s; exact solR.solMap_self s
        rw [← hself]
        have harg : ContinuousAt (fun q : ℝ × Λ × E => ((q.1, q.2.1), q.2.2)) (t₀, lam₀, x₀) := by
          fun_prop
        exact solR.contDiff_solMap.continuousAt.tendsto.comp harg.tendsto
      exact h1 (Metric.ball_mem_nhds v₀C (div_pos hρ (by norm_num : (0 : ℝ) < 2)))
    exact ht_lt.and (hlam_lt.and (hS_lt.and hSR_lt))
  have hS_deriv_nbhd : ∀ᶠ q : ℝ × Λ × E in 𝓝 (t₀, lam₀, x₀),
      (∀ (hab' : a ≤ b) (s : Set.Icc a b),
        HasDerivWithinAt (fun r => sol.solMap q.2 (clampIcc a b hab' r))
          (f (q.2.1, sol.solMap q.2 s)) (Set.Icc a b) s) ∧
      (∀ ha' : a ≤ 0, ∀ hb' : 0 ≤ b, sol.solMap q.2 ⟨0, ha', hb'⟩ = q.2.2) := by
    have h1 := (continuousAt_snd (p := (t₀, lam₀, x₀))).tendsto.eventually sol.solMap_derivWithin
    have h2 := (continuousAt_snd (p := (t₀, lam₀, x₀))).tendsto.eventually sol.solMap_zero
    exact h1.and h2
  have hSR_deriv_nbhd : ∀ᶠ q : ℝ × Λ × E in 𝓝 (t₀, lam₀, x₀),
      (∀ (h01 : (0 : ℝ) ≤ 1) (s : Set.Icc (0 : ℝ) 1),
        HasDerivWithinAt (fun r => solR.solMap ((q.1, q.2.1), q.2.2) (clampIcc 0 1 h01 r))
          (fR ((q.1, q.2.1), solR.solMap ((q.1, q.2.1), q.2.2) s)) (Set.Icc 0 1) s) ∧
      (∀ h0 : (0 : ℝ) ≤ 0, ∀ h1 : (0 : ℝ) ≤ 1,
        solR.solMap ((q.1, q.2.1), q.2.2) ⟨0, h0, h1⟩ = q.2.2) := by
    have harg : ContinuousAt (fun q : ℝ × Λ × E => ((q.1, q.2.1), q.2.2)) (t₀, lam₀, x₀) := by
      fun_prop
    have h1 := harg.tendsto.eventually solR.solMap_derivWithin
    have h2 := harg.tendsto.eventually solR.solMap_zero
    exact h1.and h2
  have hev_eq : ∀ᶠ q : ℝ × Λ × E in 𝓝 (t₀, lam₀, x₀),
      evalCLM (K := Set.Icc (0 : ℝ) 1) ⟨1, zero_le_one, le_rfl⟩
        (solR.solMap ((q.1, q.2.1), q.2.2)) =
      sol.solMap q.2 (clampIcc a b hab q.1) := by
    filter_upwards [ht_nbhd, hS_deriv_nbhd, hSR_deriv_nbhd] with q hqb hSd hSRd
    obtain ⟨hq_t, hq_lam, hq_S, hq_SR⟩ := hqb
    have hq_t1 : |q.1 - t₀| < 1 := hq_t.trans_le (min_le_left _ _)
    have hq_du : |q.1 - t₀| < δ_u := hq_t.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hq_Ioo : q.1 ∈ Set.Ioo a b := by
      have h1 := hq_t.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := abs_lt.1 h1
      exact ⟨by linarith [h2.1, min_le_left (t₀ - a) (b - t₀)],
        by linarith [h2.2, min_le_right (t₀ - a) (b - t₀)]⟩
    let w₁ : ℝ → E := fun s => solR.solMap ((q.1, q.2.1), q.2.2) (clampIcc 0 1 zero_le_one s)
    let w₂ : ℝ → E := fun s => sol.solMap q.2 (clampIcc a b hab (q.1 * s))
    have hqs_in_Ioo : ∀ s ∈ Set.Icc (0 : ℝ) 1, q.1 * s ∈ Set.Ioo a b := by
      intro s hs
      rcases le_total 0 q.1 with hqp | hqn
      · exact ⟨ha.trans_le (mul_nonneg hqp hs.1),
          (mul_le_of_le_one_right hqp hs.2).trans_lt hq_Ioo.2⟩
      · exact ⟨hq_Ioo.1.trans_le (by nlinarith [hs.1, hs.2, hqn]),
          (mul_nonpos_of_nonpos_of_nonneg hqn hs.1).trans_lt hb⟩
    have hw₁_cont : ContinuousOn w₁ (Set.Icc 0 1) :=
      ((solR.solMap ((q.1, q.2.1), q.2.2)).continuous.comp
        (continuous_clampIcc 0 1 zero_le_one)).continuousOn
    have hw₂_cont : ContinuousOn w₂ (Set.Icc 0 1) :=
      ((sol.solMap q.2).continuous.comp
        ((continuous_clampIcc a b hab).comp (continuous_const.mul continuous_id))).continuousOn
    have hw₁_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt w₁ (q.1 • f (q.2.1, w₁ s)) (Set.Ici s) s := by
      intro s hs
      have hd := hSRd.1 zero_le_one ⟨s, hs.1, hs.2.le⟩
      have hclamp : clampIcc 0 1 zero_le_one s = ⟨s, hs.1, hs.2.le⟩ := by
        ext; exact clampIcc_of_mem zero_le_one ⟨hs.1, hs.2.le⟩
      have hhd : HasDerivWithinAt w₁ (q.1 • f (q.2.1, w₁ s)) (Set.Icc 0 1) s := by
        simpa [w₁, fR, hclamp] using hd
      exact hhd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    have hw₂_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt w₂ (q.1 • f (q.2.1, w₂ s)) (Set.Ici s) s := by
      intro s hs
      have hIoo := hqs_in_Ioo s ⟨hs.1, hs.2.le⟩
      have hd := (hSd.1 hab ⟨q.1 * s, hIoo.1.le, hIoo.2.le⟩).hasDerivAt (Icc_mem_nhds hIoo.1 hIoo.2)
      have hm : HasDerivAt (fun r : ℝ => q.1 * r) q.1 s := by simpa using (hasDerivAt_id s).const_mul q.1
      have hcomp := hd.scomp s hm
      have hclamp : clampIcc a b hab (q.1 * s) = ⟨q.1 * s, hIoo.1.le, hIoo.2.le⟩ := by
        ext; exact clampIcc_of_mem hab ⟨hIoo.1.le, hIoo.2.le⟩
      have hw₂_full : HasDerivAt w₂ (q.1 • f (q.2.1, w₂ s)) s := by
        simpa [w₂, Function.comp_def, hclamp] using! hcomp
      exact hw₂_full.hasDerivWithinAt
    have huniq := ODE_solution_unique_of_mem_Icc_right
      (v := fun _ y => q.1 • f (q.2.1, y))
      (s := fun s => Metric.closedBall (v₀C (clampIcc 0 1 zero_le_one s)) (ρ / 2))
      (K := K_lip)
      (fun s _ => hLip_ball q.1 q.2.1 (clampIcc 0 1 zero_le_one s) hq_t1 hq_lam)
      hw₁_cont hw₁_deriv
      (fun s _ => by
        have h1 : dist (w₁ s) (v₀C (clampIcc 0 1 zero_le_one s)) ≤
            dist (solR.solMap ((q.1, q.2.1), q.2.2)) v₀C :=
          ContinuousMap.dist_apply_le_dist _
        exact h1.trans hq_SR.le)
      hw₂_cont hw₂_deriv
      (fun s hs => by
        have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
        have hIoo_q := hqs_in_Ioo s hs_Icc
        have hIoo_0 := hv₀_in_Ioo s hs_Icc
        have h_tri : dist (w₂ s) (v₀C (clampIcc 0 1 zero_le_one s)) ≤
            dist (sol.solMap q.2 (clampIcc a b hab (q.1 * s))) (u₀C (clampIcc a b hab (q.1 * s))) +
            dist (u₀C (clampIcc a b hab (q.1 * s))) (u₀C (clampIcc a b hab (t₀ * s))) := by
          have hv_eq : v₀C (clampIcc 0 1 zero_le_one s) = u₀C (clampIcc a b hab (t₀ * s)) := by
            have hc1 : clampIcc 0 1 zero_le_one s = ⟨s, hs_Icc⟩ := by
              ext; exact clampIcc_of_mem zero_le_one hs_Icc
            have hc2 : clampIcc a b hab (t₀ * s) = ⟨t₀ * s, Set.Ioo_subset_Icc_self hIoo_0⟩ := by
              ext; exact clampIcc_of_mem hab (Set.Ioo_subset_Icc_self hIoo_0)
            rw [hc1, hc2]
            rfl
          rw [hv_eq]
          exact dist_triangle _ _ _
        have hA : dist (sol.solMap q.2 (clampIcc a b hab (q.1 * s)))
            (u₀C (clampIcc a b hab (q.1 * s))) < ρ / 4 :=
          (ContinuousMap.dist_apply_le_dist _).trans_lt hq_S
        have hB : dist (u₀C (clampIcc a b hab (q.1 * s))) (u₀C (clampIcc a b hab (t₀ * s))) < ρ / 4 := by
          apply hδ_u_spec
          have hc_q : (clampIcc a b hab (q.1 * s) : ℝ) = q.1 * s :=
            clampIcc_of_mem hab (Set.Ioo_subset_Icc_self hIoo_q)
          have hc_0 : (clampIcc a b hab (t₀ * s) : ℝ) = t₀ * s :=
            clampIcc_of_mem hab (Set.Ioo_subset_Icc_self hIoo_0)
          change |(clampIcc a b hab (q.1 * s) : ℝ) - (clampIcc a b hab (t₀ * s) : ℝ)| < δ_u
          rw [hc_q, hc_0, show q.1 * s - t₀ * s = (q.1 - t₀) * s by ring, abs_mul, abs_of_nonneg hs.1]
          calc |q.1 - t₀| * s ≤ |q.1 - t₀| * 1 := mul_le_mul_of_nonneg_left hs.2.le (abs_nonneg _)
            _ = |q.1 - t₀| := mul_one _
            _ < δ_u := hq_du
        rw [Metric.mem_closedBall]
        linarith)
      (by
        have h01 : clampIcc 0 1 zero_le_one 0 = ⟨0, le_rfl, zero_le_one⟩ := by
          ext; exact clampIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
        have h0ab : clampIcc a b hab (q.1 * 0) = ⟨0, ha.le, hb.le⟩ := by
          rw [mul_zero]; ext; exact clampIcc_of_mem hab ⟨ha.le, hb.le⟩
        change w₁ 0 = w₂ 0
        simp only [w₁, w₂, h01, h0ab]
        rw [hSRd.2 le_rfl zero_le_one, hSd.2 ha.le hb.le])
    have heq1 := huniq (right_mem_Icc.2 zero_le_one)
    have h1_eq : clampIcc 0 1 zero_le_one 1 = ⟨1, zero_le_one, le_rfl⟩ := by
      ext; exact clampIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
    change solR.solMap ((q.1, q.2.1), q.2.2) ⟨1, zero_le_one, le_rfl⟩ = sol.solMap q.2 (clampIcc a b hab q.1)
    simpa [w₁, w₂, h1_eq, mul_one] using heq1
  exact hS_joint.congr_of_eventuallyEq (Filter.EventuallyEq.symm hev_eq)

end ODEFlow

/-! ## Section 5: Liouville's formula in `ℝ × ℝ` -/

def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

@[simp] lemma det2_apply (u v : ℝ × ℝ) : det2 u v = u.1 * v.2 - u.2 * v.1 := rfl

section Liouville

/-- Trace of a bounded linear endomorphism of `ℝ × ℝ`. -/
def trace2 (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : ℝ :=
  (M (1, 0)).1 + (M (0, 1)).2

lemma det2_linear_add_det2_linear (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    det2 (M u) v + det2 u (M v) = trace2 M * det2 u v := by
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hu, hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simp only [det2_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add, trace2]
  ring

lemma liouville_formula {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {f : Λ × (ℝ × ℝ) → ℝ × ℝ} {U : Set (Λ × (ℝ × ℝ))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {lam₀ : Λ} {x₀ : ℝ × ℝ} {u₀ : ℝ → ℝ × ℝ}
    (hu₀_mem : ∀ t ∈ Set.Icc a b, (lam₀, u₀ t) ∈ U)
    (sol : ParametricODESolution a b f U lam₀ x₀ u₀)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    det2 (fderiv ℝ (fun x => sol.solMap (lam₀, x) ⟨t, ht⟩) x₀ (1, 0))
         (fderiv ℝ (fun x => sol.solMap (lam₀, x) ⟨t, ht⟩) x₀ (0, 1)) =
      Real.exp (∫ s in (0 : ℝ)..t, trace2 (fderiv ℝ (fun y => f (lam₀, y)) (u₀ s))) := by
  have hab : a ≤ b := ha.trans hb
  have hu₀C_cont : Continuous (fun s : Set.Icc a b => u₀ s) := by
    have h0 : (fun s : Set.Icc a b => u₀ s) = sol.solMap (lam₀, x₀) :=
      funext fun s => (sol.solMap_self s).symm
    rw [h0]; exact (sol.solMap (lam₀, x₀)).continuous
  have hDf_cont : Continuous fun s : Set.Icc a b => fderiv ℝ (fun y => f (lam₀, y)) (u₀ s) := by
    rw [continuous_iff_continuousAt]
    intro s
    have hcd : ContDiffAt ℝ (1 : ℕ∞ω) (fun y => f (lam₀, y)) (u₀ s) := by
      have h1 : ContDiffAt ℝ (1 : ℕ∞ω) f (lam₀, u₀ s) :=
        (hf.contDiffAt (hU.mem_nhds (hu₀_mem s s.2))).of_le (by simp)
      exact h1.comp (u₀ s) (contDiffAt_const.prodMk contDiffAt_id)
    have hcat := (hcd.fderiv_right (m := 0) (by simp)).continuousAt
    exact hcat.comp (hu₀C_cont.continuousAt (x := s)) (g := fderiv ℝ (fun y => f (lam₀, y))) (f := fun s : Set.Icc a b => u₀ s)
  let tr : ℝ → ℝ := fun s => trace2 (fderiv ℝ (fun y => f (lam₀, y)) (u₀ (clampIcc a b hab s)))
  have htr_cont : Continuous tr := by
    have htr_comp : Continuous (fun M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => trace2 M) :=
      (continuous_fst.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0)).continuous).add
        (continuous_snd.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, 1)).continuous)
    exact htr_comp.comp (hDf_cont.comp (continuous_clampIcc a b hab))
  have hdiff_sol : DifferentiableAt ℝ (fun x => sol.solMap (lam₀, x)) x₀ :=
    (sol.contDiff_solMap.differentiableAt (by simp)).comp x₀
      ((differentiableAt_const lam₀).prodMk differentiableAt_id)
  have hcomp_deriv : ∀ (s : Set.Icc a b) (v : ℝ × ℝ),
      fderiv ℝ (fun x => sol.solMap (lam₀, x) s) x₀ v =
      (fderiv ℝ (fun x => sol.solMap (lam₀, x)) x₀ v) s := by
    intro s v
    have hd := (evalCLM (K := Set.Icc a b) (E := ℝ × ℝ) s).hasFDerivAt.comp x₀ hdiff_sol.hasFDerivAt
    exact congrArg (fun L => L v) hd.fderiv
  let z : (ℝ × ℝ) → ℝ → ℝ × ℝ := fun v s =>
    (fderiv ℝ (fun x => sol.solMap (lam₀, x)) x₀ v) (clampIcc a b hab s)
  have hz_cont : ∀ v : ℝ × ℝ, Continuous (z v) := fun v =>
    (fderiv ℝ (fun x => sol.solMap (lam₀, x)) x₀ v).continuous.comp (continuous_clampIcc a b hab)
  have hz_deriv : ∀ (v : ℝ × ℝ) (s : ℝ), s ∈ Set.Icc a b →
      HasDerivWithinAt (z v)
        ((fderiv ℝ (fun y => f (lam₀, y)) (u₀ (clampIcc a b hab s))) (z v s)) (Set.Icc a b) s := by
    intro v s hs
    let g : ℝ → ℝ × ℝ := fun r => v + ∫ q in (0 : ℝ)..r,
      (fderiv ℝ (fun y => f (lam₀, y)) (u₀ (clampIcc a b hab q))) (z v q)
    have hg_cont : Continuous fun q : ℝ =>
        (fderiv ℝ (fun y => f (lam₀, y)) (u₀ (clampIcc a b hab q))) (z v q) :=
      isBoundedBilinearMap_apply.continuous.comp₂
        (hDf_cont.comp (continuous_clampIcc a b hab)) (hz_cont v)
    have hg_deriv : HasDerivAt g
        ((fderiv ℝ (fun y => f (lam₀, y)) (u₀ (clampIcc a b hab s))) (z v s)) s := by
      have hi := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 s)
        (hg_cont.stronglyMeasurableAtFilter _ _)
        hg_cont.continuousAt
      simpa [g] using hi.const_add v
    refine hg_deriv.hasDerivWithinAt.congr (fun q hq => ?_) ?_
    · have hvar := sol.variational_integral ha hb v ⟨q, hq⟩
      have hclamp : clampIcc a b hab q = ⟨q, hq⟩ := by ext; exact clampIcc_of_mem hab hq
      change (fderiv ℝ (fun x => sol.solMap (lam₀, x)) x₀ v) (clampIcc a b hab q) = g q
      rw [hclamp, hvar]
      refine congrArg (v + ·) (intervalIntegral.integral_congr fun r hr => ?_)
      have hr_Icc : r ∈ Set.Icc a b := Set.uIcc_subset_Icc ⟨ha, hb⟩ hq hr
      rw [clampIcc_of_mem hab hr_Icc]
    · have hvar := sol.variational_integral ha hb v ⟨s, hs⟩
      have hclamp : clampIcc a b hab s = ⟨s, hs⟩ := by ext; exact clampIcc_of_mem hab hs
      change (fderiv ℝ (fun x => sol.solMap (lam₀, x)) x₀ v) (clampIcc a b hab s) = g s
      rw [hclamp, hvar]
      refine congrArg (v + ·) (intervalIntegral.integral_congr fun r hr => ?_)
      have hr_Icc : r ∈ Set.Icc a b := Set.uIcc_subset_Icc ⟨ha, hb⟩ hs hr
      rw [clampIcc_of_mem hab hr_Icc]
  let W : ℝ → ℝ := fun s => det2 (z (1, 0) s) (z (0, 1) s)
  let I : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, tr r
  let F : ℝ → ℝ := fun s => W s * Real.exp (-I s)
  have hF_cont : Continuous F := by
    have hW_cont : Continuous W :=
      (((continuous_fst.comp (hz_cont (1, 0))).mul (continuous_snd.comp (hz_cont (0, 1)))).sub
        ((continuous_snd.comp (hz_cont (1, 0))).mul (continuous_fst.comp (hz_cont (0, 1)))))
    have hI_cont : Continuous I :=
      intervalIntegral.continuous_primitive (a := 0) (fun c d => htr_cont.intervalIntegrable c d)
    exact hW_cont.mul (Real.continuous_exp.comp hI_cont.neg)
  have hF_deriv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt F 0 (Set.Icc a b) s := by
    intro s hs
    have hd1 := hz_deriv (1, 0) s hs
    have hd2 := hz_deriv (0, 1) s hs
    have hd1_1 : HasDerivWithinAt (fun r => (z (1, 0) r).1)
        ((fderiv ℝ (fun y => f (lam₀, y)) (u₀ (clampIcc a b hab s))) (z (1, 0) s)).1
        (Set.Icc a b) s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd1
    have hd1_2 : HasDerivWithinAt (fun r => (z (1, 0) r).2)
        ((fderiv ℝ (fun y => f (lam₀, y)) (u₀ (clampIcc a b hab s))) (z (1, 0) s)).2
        (Set.Icc a b) s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd1
    have hd2_1 : HasDerivWithinAt (fun r => (z (0, 1) r).1)
        ((fderiv ℝ (fun y => f (lam₀, y)) (u₀ (clampIcc a b hab s))) (z (0, 1) s)).1
        (Set.Icc a b) s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd2
    have hd2_2 : HasDerivWithinAt (fun r => (z (0, 1) r).2)
        ((fderiv ℝ (fun y => f (lam₀, y)) (u₀ (clampIcc a b hab s))) (z (0, 1) s)).2
        (Set.Icc a b) s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd2
    have hW_deriv : HasDerivWithinAt W (tr s * W s) (Set.Icc a b) s := by
      have hp := ((hd1_1.mul hd2_2).sub (hd1_2.mul hd2_1))
      convert hp using 1
      · funext r; rfl
      · have hid := det2_linear_add_det2_linear
          (fderiv ℝ (fun y => f (lam₀, y)) (u₀ (clampIcc a b hab s))) (z (1, 0) s) (z (0, 1) s)
        dsimp [tr, W] at hid ⊢
        rw [← hid]
        ring
    have hI_deriv : HasDerivAt I (tr s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (htr_cont.intervalIntegrable 0 s)
        (htr_cont.stronglyMeasurableAtFilter _ _)
        htr_cont.continuousAt
    have hE_deriv : HasDerivWithinAt (fun r => Real.exp (-I r)) (-tr s * Real.exp (-I s))
        (Set.Icc a b) s := by
      convert (hI_deriv.neg.exp).hasDerivWithinAt using 1
      simp only [Pi.neg_apply]
      ring
    convert (hW_deriv.mul hE_deriv) using 1
    ring
  have hF0 : F 0 = 1 := by
    have hz0 : ∀ v : ℝ × ℝ, z v 0 = v := fun v => by
      have h0 := sol.variational_integral ha hb v ⟨0, ha, hb⟩
      have hclamp0 : clampIcc a b hab 0 = ⟨0, ha, hb⟩ := by
        ext; exact clampIcc_of_mem hab ⟨ha, hb⟩
      change (fderiv ℝ (fun x => sol.solMap (lam₀, x)) x₀ v) (clampIcc a b hab 0) = v
      simpa [hclamp0] using h0
    simp [F, W, I, hz0, det2_apply]
  have hFt : F t = 1 := by
    rcases le_total 0 t with ht0 | ht0
    · have hconst' := constant_of_has_deriv_right_zero (f := F) (a := 0) (b := t)
        hF_cont.continuousOn (fun s hs =>
          ((hF_deriv s ⟨ha.trans hs.1, hs.2.le.trans ht.2⟩).mono
            (Set.Icc_subset_Icc ha ht.2)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      rw [hconst' t ⟨ht0, le_rfl⟩, hF0]
    · have hconst' := constant_of_has_deriv_right_zero (f := F) (a := t) (b := 0)
        hF_cont.continuousOn (fun s hs =>
          ((hF_deriv s ⟨ht.1.trans hs.1, hs.2.le.trans hb⟩).mono
            (Set.Icc_subset_Icc ht.1 hb)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      have h0eq := hconst' 0 ⟨ht0, le_rfl⟩
      linarith [hF0]
  have hW_eq : W t = Real.exp (I t) := by
    have hmul : W t * Real.exp (-I t) = 1 := hFt
    calc W t = W t * (Real.exp (-I t) * Real.exp (I t)) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = (W t * Real.exp (-I t)) * Real.exp (I t) := by ring
      _ = 1 * Real.exp (I t) := by rw [hmul]
      _ = Real.exp (I t) := one_mul _
  have hLHS : W t =
      det2 (fderiv ℝ (fun x => sol.solMap (lam₀, x) ⟨t, ht⟩) x₀ (1, 0))
           (fderiv ℝ (fun x => sol.solMap (lam₀, x) ⟨t, ht⟩) x₀ (0, 1)) := by
    have hclamp_t : clampIcc a b hab t = ⟨t, ht⟩ := by ext; exact clampIcc_of_mem hab ht
    dsimp [W, z]
    rw [hclamp_t, hcomp_deriv ⟨t, ht⟩ (1, 0), hcomp_deriv ⟨t, ht⟩ (0, 1)]
  have hRHS : I t = ∫ s in (0 : ℝ)..t, trace2 (fderiv ℝ (fun y => f (lam₀, y)) (u₀ s)) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs_Icc : s ∈ Set.Icc a b := Set.uIcc_subset_Icc ⟨ha, hb⟩ ht hs
    simp only [tr]
    rw [clampIcc_of_mem hab hs_Icc]
  rw [← hLHS, ← hRHS, hW_eq]

end Liouville

end I41
