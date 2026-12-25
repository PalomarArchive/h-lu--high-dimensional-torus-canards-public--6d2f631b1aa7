module

public import Circuit32.Proof.BoundsAndMap
public import PaperLib.Dynamics.Flow.Fenichel.FiberContraction
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# `C¹` regularity of the fixed-point graph family `H_star`

Layer 2 of the proof of `Circuit32.theorem_3_2`:
1. Uniform continuity of `1`-periodic continuous maps on `ℝ ×ˢ closedBall 0 1`,
   and `1`-periodicity of `fderiv ℝ (d.f i)` and `fderiv ℝ (d.ab i)` on `inside`
   (including boundary points `‖z‖ = 1` via radial approximation `(1 - t) • z`).
2. Complete space `SlopeSpace n S U b.p` and slope operator `S_op_at H` with exact
   contraction factor `qSlope b < 1`, yielding fixed point `D_star` of `S_op_at H_star`.
3. Direct `HasDerivAt` proofs for `Θ_of`, `Θ_inv`, and `T_op_raw`, giving
   `ContDiff ℝ 1 (G_seq h3 hb j i)` and `deriv (G_seq (j + 1)) = S_op_at (G_seq j) (deriv (G_seq j))`.
4. Vanishing forcing `δ j = dist (S_op_at (G_seq j) D_star) (S_op_at H_star D_star) → 0`,
   `PaperLib.Dynamics.tendsto_zero_of_le_add_mul`, and `hasDerivAt_of_tendstoUniformly`
   yielding `ContDiff ℝ 1 (H_star i)` and `‖deriv (H_star i) θ‖ ≤ b.p`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped Manifold BoundedContinuousFunction

namespace Circuit32.Proof

section UniformPeriodic

/-- A continuous function on `ℝ ×ˢ X` (`X` compact) that is `1`-periodic in the first
variable is uniformly continuous on `ℝ ×ˢ X`. -/
lemma uniformContinuousOn_of_periodic {Z E : Type*}
    [PseudoMetricSpace Z] [PseudoMetricSpace E] {X : Set Z} (hX : IsCompact X)
    {g : ℝ × Z → E} (hg_cont : ContinuousOn g (univ ×ˢ X))
    (hg_per : ∀ θ z, z ∈ X → g (θ + 1, z) = g (θ, z)) :
    UniformContinuousOn g (univ ×ˢ X) := by
  have hg_per_int : ∀ θ z, z ∈ X → ∀ k : ℤ, g (θ + (k : ℝ), z) = g (θ, z) := by
    intro θ z hz k
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have ih' : g (θ + (m : ℝ), z) = g (θ, z) := by simpa using ih
      push_cast
      rw [show θ + ((m : ℝ) + 1) = (θ + (m : ℝ)) + 1 by ring, hg_per _ z hz, ih']
    | pred m ih =>
      have hstep := hg_per (θ + (-(m : ℝ) - 1)) z hz
      have ih' : g (θ + -(m : ℝ), z) = g (θ, z) := by simpa using ih
      rw [show (θ + (-(m : ℝ) - 1)) + 1 = θ + -(m : ℝ) by ring] at hstep
      push_cast; exact hstep.symm.trans ih'
  have hcomp : IsCompact (Icc (-1 : ℝ) 2 ×ˢ X) := isCompact_Icc.prod hX
  have huc := hcomp.uniformContinuousOn_of_continuous (hg_cont.mono (prod_mono (subset_univ _) Subset.rfl))
  rw [Metric.uniformContinuousOn_iff] at huc ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := huc ε hε
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun p₁ hp₁ p₂ hp₂ hdist => ?_⟩
  set k : ℤ := ⌊p₁.1⌋
  have hk_lo : (k : ℝ) ≤ p₁.1 := Int.floor_le p₁.1
  have hk_hi : p₁.1 < (k : ℝ) + 1 := Int.lt_floor_add_one p₁.1
  have h12 : |p₁.1 - p₂.1| < 1 / 2 := by
    have : dist p₁.1 p₂.1 < 1 / 2 := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_right _ _))
    simpa [Real.dist_eq] using this
  have hq₁_mem : (p₁.1 - (k : ℝ), p₁.2) ∈ Icc (-1 : ℝ) 2 ×ˢ X :=
    ⟨⟨by linarith, by linarith⟩, hp₁.2⟩
  have hq₂_mem : (p₂.1 - (k : ℝ), p₂.2) ∈ Icc (-1 : ℝ) 2 ×ˢ X :=
    ⟨⟨by linarith [(abs_lt.mp h12).2], by linarith [(abs_lt.mp h12).1]⟩, hp₂.2⟩
  have hq_dist : dist (p₁.1 - (k : ℝ), p₁.2) (p₂.1 - (k : ℝ), p₂.2) < δ := by
    have heq : dist (p₁.1 - (k : ℝ), p₁.2) (p₂.1 - (k : ℝ), p₂.2) = dist p₁ p₂ := by
      simp [Prod.dist_eq, Real.dist_eq]
    rw [heq]; exact hdist.trans_le (min_le_left _ _)
  have hge₁ : g (p₁.1 - (k : ℝ), p₁.2) = g p₁ := by
    simpa [sub_eq_add_neg] using hg_per_int p₁.1 p₁.2 hp₁.2 (-k)
  have hge₂ : g (p₂.1 - (k : ℝ), p₂.2) = g p₂ := by
    simpa [sub_eq_add_neg] using hg_per_int p₂.1 p₂.2 hp₂.2 (-k)
  rw [← hge₁, ← hge₂]
  exact hδ_spec _ hq₁_mem _ hq₂_mem hq_dist

end UniformPeriodic

section Regularity

variable {n : ℕ} [NeZero n] {S U : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {d : Mixed n S U} {b : Bounds}

/-! ### Complete space `SlopeSpace` of `1`-periodic continuous bounded slopes -/

/-- Closed subset of `BCFGraphs` consisting of `1`-periodic continuous slopes with `‖V‖ ≤ p`. -/
def SlopeSpace (n : ℕ) (S U : Type)
    [NormedAddCommGroup S] [NormedAddCommGroup U] (p : ℝ) : Set (BCFGraphs n S U) :=
  {V | ∀ i θ, V i (θ + 1) = V i θ ∧ ‖V i θ‖ ≤ p}

lemma isClosed_SlopeSpace (p : ℝ) : IsClosed (SlopeSpace n S U p) := by
  have h1 : IsClosed {V : BCFGraphs n S U | ∀ i θ, V i (θ + 1) = V i θ} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun θ =>
      isClosed_eq ((BoundedContinuousFunction.evalCLM ℝ (θ + 1)).continuous.comp (continuous_apply i))
        ((BoundedContinuousFunction.evalCLM ℝ θ).continuous.comp (continuous_apply i))
  have h2 : IsClosed {V : BCFGraphs n S U | ∀ i θ, ‖V i θ‖ ≤ p} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun θ =>
      isClosed_le ((BoundedContinuousFunction.evalCLM ℝ θ).continuous.comp (continuous_apply i)).norm
        continuous_const
  have heq : SlopeSpace n S U p =
      {V | ∀ i θ, V i (θ + 1) = V i θ} ∩ {V | ∀ i θ, ‖V i θ‖ ≤ p} := by
    ext V; simp [SlopeSpace, forall_and]
  rw [heq]; exact h1.inter h2

instance instCompleteSpace_SlopeSpace (p : ℝ) : CompleteSpace (SlopeSpace n S U p) :=
  (isClosed_SlopeSpace p).completeSpace_coe

lemma zero_mem_SlopeSpace (hb : b.tests) :
    (0 : BCFGraphs n S U) ∈ SlopeSpace n S U b.p := by
  intro i θ; simp [(bounds_p_pos hb).le]

/-- Build an element of `SlopeSpace n S U p` from a `1`-periodic continuous bounded family. -/
def toSlope {p : ℝ} (V : Graphs n S U)
    (hcont : ∀ i, Continuous (V i))
    (hper : ∀ i θ, V i (θ + 1) = V i θ)
    (hbd : ∀ i θ, ‖V i θ‖ ≤ p) : SlopeSpace n S U p :=
  ⟨fun i => BoundedContinuousFunction.mkOfBound ⟨V i, hcont i⟩ (2 * p)
    (fun θ φ => by
      change dist (V i θ) (V i φ) ≤ 2 * p
      calc dist (V i θ) (V i φ) ≤ ‖V i θ‖ + ‖V i φ‖ := dist_le_norm_add_norm _ _
        _ ≤ p + p := add_le_add (hbd i θ) (hbd i φ)
        _ = 2 * p := by ring),
   fun i θ => ⟨by simp [hper i θ], by simp [hbd i θ]⟩⟩

lemma toSlope_apply {p : ℝ} (V : Graphs n S U)
    (hcont : ∀ i, Continuous (V i))
    (hper : ∀ i θ, V i (θ + 1) = V i θ)
    (hbd : ∀ i θ, ‖V i θ‖ ≤ p) (i : Fin n) (θ : ℝ) :
    (toSlope V hcont hper hbd).val i θ = V i θ := by
  simp [toSlope]

lemma slope_norm_le (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    ‖V.val i θ‖ ≤ b.p := (V.2 i θ).2

lemma slope_per (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    V.val i (θ + 1) = V.val i θ := (V.2 i θ).1

lemma slope_per_int (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) (k : ℤ) :
    V.val i (θ + (k : ℝ)) = V.val i θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have ih' : V.val i (θ + (m : ℝ)) = V.val i θ := by simpa using ih
    push_cast
    rw [show θ + ((m : ℝ) + 1) = (θ + (m : ℝ)) + 1 by ring, slope_per V i, ih']
  | pred m ih =>
    have hstep := slope_per V i (θ + (-(m : ℝ) - 1))
    have ih' : V.val i (θ + -(m : ℝ)) = V.val i θ := by simpa using ih
    rw [show (θ + (-(m : ℝ) - 1)) + 1 = θ + -(m : ℝ) by ring] at hstep
    push_cast; exact hstep.symm.trans ih'

lemma slope_uniformContinuous (V : SlopeSpace n S U b.p) (i : Fin n) :
    UniformContinuous (fun θ => V.val i θ) := by
  have huc := uniformContinuousOn_of_periodic (X := ({()} : Set Unit)) isCompact_singleton
    (g := fun p : ℝ × Unit => V.val i p.1)
    ((V.val i).continuous.comp continuous_fst).continuousOn
    (fun θ _ _ => slope_per V i θ)
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδs⟩ := huc ε hε
  exact ⟨δ, hδ, fun θ₁ θ₂ hd => hδs (θ₁, ()) ⟨trivial, rfl⟩ (θ₂, ()) ⟨trivial, rfl⟩
    (by simpa [Prod.dist_eq] using hd)⟩

/-! ### Partial derivatives of `d.f` and `d.ab`, periodicity, and uniform continuity -/

def fθ (d : Mixed n S U) (i : Fin n) (w : Point S U) : ℝ :=
  deriv (fun θ => d.f i (θ, w.2)) w.1

def fz (d : Mixed n S U) (i : Fin n) (w : Point S U) : S × U →L[ℝ] ℝ :=
  fderiv ℝ (fun z => d.f i (w.1, z)) w.2

def abθ (d : Mixed n S U) (i : Fin n) (w : Point S U) : S × U :=
  deriv (fun θ => d.ab i (θ, w.2)) w.1

def abz (d : Mixed n S U) (i : Fin n) (w : Point S U) : S × U →L[ℝ] S × U :=
  fderiv ℝ (fun z => d.ab i (w.1, z)) w.2

lemma fθ_eq_fderiv (h3 : estimates d b) (i : Fin n) {w : Point S U} (hw : inside w) :
    fθ d i w = fderiv ℝ (d.f i) w (1, 0) := by
  have := f_fderiv_apply h3 i w hw (1, 0)
  simpa [fθ] using this.symm

lemma fz_eq_fderiv (h3 : estimates d b) (i : Fin n) {w : Point S U} (hw : inside w) (dz : S × U) :
    fz d i w dz = fderiv ℝ (d.f i) w (0, dz) := by
  have := f_fderiv_apply h3 i w hw (0, dz)
  simpa [fz] using this.symm

lemma abθ_eq_fderiv (h3 : estimates d b) (i : Fin n) {w : Point S U} (hw : inside w) :
    abθ d i w = fderiv ℝ (d.ab i) w (1, 0) := by
  have := ab_fderiv_apply h3 i w hw (1, 0)
  simpa [abθ] using this.symm

lemma abz_eq_fderiv (h3 : estimates d b) (i : Fin n) {w : Point S U} (hw : inside w) (dz : S × U) :
    abz d i w dz = fderiv ℝ (d.ab i) w (0, dz) := by
  have := ab_fderiv_apply h3 i w hw (0, dz)
  simpa [abz] using this.symm

lemma continuousOn_fderiv_f (h3 : estimates d b) (i : Fin n) :
    ContinuousOn (fderiv ℝ (d.f i)) (univ ×ˢ closedBall (0 : S × U) 1) := fun w hw =>
  ((h3.2 i w (inside_iff.mpr hw.2)).1.continuousAt_fderiv (by norm_num)).continuousWithinAt

lemma continuousOn_fderiv_ab (h3 : estimates d b) (i : Fin n) :
    ContinuousOn (fderiv ℝ (d.ab i)) (univ ×ˢ closedBall (0 : S × U) 1) := fun w hw =>
  ((h3.2 i w (inside_iff.mpr hw.2)).2.1.continuousAt_fderiv (by norm_num)).continuousWithinAt

private lemma fderiv_shift_one_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Point S U → E} {c : E} {θ : ℝ} {z : S × U} (hz : ‖z‖ < 1)
    (hg : ∀ p : Point S U, inside p → g (p.1 + 1, p.2) = g p + c)
    (hd : DifferentiableAt ℝ g (θ, z)) :
    fderiv ℝ g (θ + 1, z) = fderiv ℝ g (θ, z) := by
  have hshift : HasFDerivAt (fun p : Point S U => p + ((1 : ℝ), (0 : S × U)))
      (ContinuousLinearMap.id ℝ (Point S U)) (θ, z) :=
    (hasFDerivAt_id ((θ, z) : Point S U)).add_const ((1 : ℝ), (0 : S × U))
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ ball (0 : S × U) 1) := isOpen_univ.prod isOpen_ball
  have hev : (fun p : Point S U => g (p + (1, 0))) =ᶠ[𝓝 (θ, z)] (fun p => g p + c) := by
    filter_upwards [hopen.mem_nhds ⟨trivial, by simpa [mem_ball, dist_zero_right] using hz⟩]
      with p hp
    have hle : inside p := by
      have : ‖p.2‖ < 1 := by simpa [mem_ball, dist_zero_right] using hp.2
      exact this.le
    simpa [Prod.add_def] using hg p hle
  by_cases hd' : DifferentiableAt ℝ g (θ + 1, z)
  · have h1 : HasFDerivAt (fun p : Point S U => g (p + (1, 0))) (fderiv ℝ g (θ + 1, z)) (θ, z) := by
      have hd'' : HasFDerivAt g (fderiv ℝ g (θ + 1, z)) ((θ, z) + ((1 : ℝ), (0 : S × U))) := by
        simpa [Prod.add_def] using hd'.hasFDerivAt
      have hc := HasFDerivAt.comp (θ, z) hd'' hshift
      rw [ContinuousLinearMap.comp_id] at hc
      exact hc
    have h2 : HasFDerivAt (fun p : Point S U => g p + c) (fderiv ℝ g (θ, z)) (θ, z) :=
      hd.hasFDerivAt.add_const c
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  · exact (fderiv_zero_of_not_differentiableAt hd').symm ▸ by
      exfalso; exact hd' (by
        have h2 : HasFDerivAt (fun p : Point S U => g (p + (1, 0))) (fderiv ℝ g (θ, z)) (θ, z) :=
          (hd.hasFDerivAt.add_const c).congr_of_eventuallyEq hev
        have hinv : HasFDerivAt (fun p : Point S U => p - ((1 : ℝ), (0 : S × U)))
            (ContinuousLinearMap.id ℝ (Point S U)) (θ + 1, z) :=
          (hasFDerivAt_id (θ + 1, z)).sub_const ((1 : ℝ), (0 : S × U))
        have h3 := HasFDerivAt.comp (θ + 1, z) (by simpa [Prod.sub_def] using h2) hinv
        exact (h3.congr_of_eventuallyEq (Eventually.of_forall fun p => by
          simp [Prod.add_def, Prod.sub_def])).differentiableAt)

lemma fderiv_f_add_one (h3 : estimates d b) (i : Fin n) {w : Point S U} (hw : inside w) :
    fderiv ℝ (d.f i) (w.1 + 1, w.2) = fderiv ℝ (d.f i) w := by
  by_cases hlt : ‖w.2‖ < 1
  · exact fderiv_shift_one_lt hlt (fun p hp => (h3.2 i p hp).2.2.1)
      ((h3.2 i w hw).1.differentiableAt (by norm_num))
  · have heq_norm : ‖w.2‖ = 1 := le_antisymm hw (not_lt.mp hlt)
    let γ : ℝ → Point S U := fun t => (w.1, (1 - t) • w.2)
    let γ1 : ℝ → Point S U := fun t => (w.1 + 1, (1 - t) • w.2)
    have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      have hc : Continuous γ := continuous_const.prodMk
        ((continuous_const.sub continuous_id).smul continuous_const)
      have h0 : γ 0 = w := by simp [γ]
      rw [← h0]; exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have htend1 : Tendsto γ1 (𝓝[>] (0 : ℝ)) (𝓝 (w.1 + 1, w.2)) := by
      have hc : Continuous γ1 := continuous_const.prodMk
        ((continuous_const.sub continuous_id).smul continuous_const)
      have h0 : γ1 0 = (w.1 + 1, w.2) := by simp [γ1]
      rw [← h0]; exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hL : Tendsto (fun t => fderiv ℝ (d.f i) (γ t)) (𝓝[>] 0) (𝓝 (fderiv ℝ (d.f i) w)) :=
      ((h3.2 i w hw).1.continuousAt_fderiv (by norm_num)).tendsto.comp htend
    have hL1 : Tendsto (fun t => fderiv ℝ (d.f i) (γ1 t)) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (d.f i) (w.1 + 1, w.2))) :=
      ((h3.2 i (w.1 + 1, w.2) hw).1.continuousAt_fderiv (by norm_num)).tendsto.comp htend1
    have hev_eq : (fun t => fderiv ℝ (d.f i) (γ1 t)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun t => fderiv ℝ (d.f i) (γ t)) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have hnt : ‖(1 - t) • w.2‖ < 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.2]), heq_norm, mul_one]
        linarith [ht.1]
      exact fderiv_shift_one_lt hnt (fun p hp => (h3.2 i p hp).2.2.1)
        ((h3.2 i (γ t) hnt.le).1.differentiableAt (by norm_num))
    exact tendsto_nhds_unique hL1 (hL.congr' hev_eq.symm)

lemma fderiv_ab_add_one (h3 : estimates d b) (i : Fin n) {w : Point S U} (hw : inside w) :
    fderiv ℝ (d.ab i) (w.1 + 1, w.2) = fderiv ℝ (d.ab i) w := by
  have hg : ∀ p : Point S U, inside p → d.ab i (p.1 + 1, p.2) = d.ab i p + 0 := fun p hp => by
    rw [add_zero]; exact (h3.2 i p hp).2.2.2.1
  by_cases hlt : ‖w.2‖ < 1
  · exact fderiv_shift_one_lt hlt hg ((h3.2 i w hw).2.1.differentiableAt (by norm_num))
  · have heq_norm : ‖w.2‖ = 1 := le_antisymm hw (not_lt.mp hlt)
    let γ : ℝ → Point S U := fun t => (w.1, (1 - t) • w.2)
    let γ1 : ℝ → Point S U := fun t => (w.1 + 1, (1 - t) • w.2)
    have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      have hc : Continuous γ := continuous_const.prodMk
        ((continuous_const.sub continuous_id).smul continuous_const)
      have h0 : γ 0 = w := by simp [γ]
      rw [← h0]; exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have htend1 : Tendsto γ1 (𝓝[>] (0 : ℝ)) (𝓝 (w.1 + 1, w.2)) := by
      have hc : Continuous γ1 := continuous_const.prodMk
        ((continuous_const.sub continuous_id).smul continuous_const)
      have h0 : γ1 0 = (w.1 + 1, w.2) := by simp [γ1]
      rw [← h0]; exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hL : Tendsto (fun t => fderiv ℝ (d.ab i) (γ t)) (𝓝[>] 0) (𝓝 (fderiv ℝ (d.ab i) w)) :=
      ((h3.2 i w hw).2.1.continuousAt_fderiv (by norm_num)).tendsto.comp htend
    have hL1 : Tendsto (fun t => fderiv ℝ (d.ab i) (γ1 t)) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (d.ab i) (w.1 + 1, w.2))) :=
      ((h3.2 i (w.1 + 1, w.2) hw).2.1.continuousAt_fderiv (by norm_num)).tendsto.comp htend1
    have hev_eq : (fun t => fderiv ℝ (d.ab i) (γ1 t)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun t => fderiv ℝ (d.ab i) (γ t)) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have hnt : ‖(1 - t) • w.2‖ < 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.2]), heq_norm, mul_one]
        linarith [ht.1]
      exact fderiv_shift_one_lt hnt hg ((h3.2 i (γ t) hnt.le).2.1.differentiableAt (by norm_num))
    exact tendsto_nhds_unique hL1 (hL.congr' hev_eq.symm)

lemma uniformContinuousOn_fderiv_f (h3 : estimates d b) (i : Fin n) :
    UniformContinuousOn (fderiv ℝ (d.f i)) (univ ×ˢ closedBall (0 : S × U) 1) :=
  uniformContinuousOn_of_periodic (isCompact_closedBall 0 1) (continuousOn_fderiv_f h3 i)
    (fun θ z hz => fderiv_f_add_one h3 i (w := (θ, z)) (inside_iff.mpr hz))

lemma uniformContinuousOn_fderiv_ab (h3 : estimates d b) (i : Fin n) :
    UniformContinuousOn (fderiv ℝ (d.ab i)) (univ ×ˢ closedBall (0 : S × U) 1) :=
  uniformContinuousOn_of_periodic (isCompact_closedBall 0 1) (continuousOn_fderiv_ab h3 i)
    (fun θ z hz => fderiv_ab_add_one h3 i (w := (θ, z)) (inside_iff.mpr hz))

/-! ### Slope operator `S_op_at H` and its contraction -/

/-- Evaluation point `(θ, (H i θ).1, (H (i + 1) (Θ_of H i θ)).2)`. -/
def w_at (h3 : estimates d b) (hb : b.tests)
    (H : Graphs n S U) (hH : admissible b.p H) (i : Fin n) (θ : ℝ) : Point S U :=
  (θ, (H i θ).1, (H (i + 1) (Θ_of h3 hb H hH i θ)).2)

lemma w_at_inside (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (θ : ℝ) :
    inside (w_at h3 hb H hH i θ) :=
  pair_norm_le_one hH i θ (Θ_of h3 hb H hH i θ)

lemma w_at_add_one (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (θ : ℝ) :
    w_at h3 hb H hH i (θ + 1) = ((w_at h3 hb H hH i θ).1 + 1, (w_at h3 hb H hH i θ).2) := by
  simp [w_at, admissible_per hH i, Θ_of_add_one h3 hb hH i, admissible_per hH (i + 1)]

lemma w_at_continuous (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) :
    Continuous (w_at h3 hb H hH i) :=
  continuous_id.prodMk
    ((continuous_fst.comp (admissible_continuous hb hH i)).prodMk
      (continuous_snd.comp ((admissible_continuous hb hH (i + 1)).comp
        (Θ_of_continuous h3 hb hH i))))

/-- Numerator of the implicit slope `Θ'`. -/
def lam_num (h3 : estimates d b) (hb : b.tests)
    (H : Graphs n S U) (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) : ℝ :=
  let w := w_at h3 hb H hH i θ
  fderiv ℝ (d.f i) w (1, 0) + fderiv ℝ (d.f i) w (0, ((V.val i θ).1, 0))

/-- Denominator of the implicit slope `Θ'`. -/
def lam_den (h3 : estimates d b) (hb : b.tests)
    (H : Graphs n S U) (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) : ℝ :=
  let w := w_at h3 hb H hH i θ
  1 - fderiv ℝ (d.f i) w (0, (0, (V.val (i + 1) (Θ_of h3 hb H hH i θ)).2))

/-- Implicit angular slope `λ = Θ'`. -/
def lam_at (h3 : estimates d b) (hb : b.tests)
    (H : Graphs n S U) (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) : ℝ :=
  lam_num h3 hb H hH V i θ / lam_den h3 hb H hH V i θ

/-- Normal derivative numerator `d/dθ (d.ab i (w_at i θ))`. -/
def W_at (h3 : estimates d b) (hb : b.tests)
    (H : Graphs n S U) (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    S × U :=
  let w := w_at h3 hb H hH i θ
  fderiv ℝ (d.ab i) w (1, 0) +
    fderiv ℝ (d.ab i) w (0, ((V.val i θ).1,
      lam_at h3 hb H hH V i θ • (V.val (i + 1) (Θ_of h3 hb H hH i θ)).2))

/-- Raw slope operator `S_op_raw H V`. -/
def S_op_raw (h3 : estimates d b) (hb : b.tests)
    (H : Graphs n S U) (hH : admissible b.p H) (V : SlopeSpace n S U b.p) : Graphs n S U :=
  fun i θ =>
    ((lam_at h3 hb H hH V (i - 1) (Θ_inv h3 hb H hH (i - 1) θ))⁻¹ •
        (W_at h3 hb H hH V (i - 1) (Θ_inv h3 hb H hH (i - 1) θ)).1,
     (W_at h3 hb H hH V i θ).2)

lemma lam_den_bounds (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    1 - b.C * b.p ≤ lam_den h3 hb H hH V i θ ∧
      lam_den h3 hb H hH V i θ ≤ 1 + b.C * b.p := by
  set w := w_at h3 hb H hH i θ
  have hw := w_at_inside h3 hb hH i θ
  have hfz : |fderiv ℝ (d.f i) w (0, (0, (V.val (i + 1) (Θ_of h3 hb H hH i θ)).2))| ≤ b.C * b.p := by
    rw [← fz_eq_fderiv h3 i hw]
    have hnorm : ‖((0 : S), (V.val (i + 1) (Θ_of h3 hb H hH i θ)).2)‖ ≤ b.p :=
      max_le (by simp [(bounds_p_pos hb).le])
        ((le_max_right _ _).trans (slope_norm_le V (i + 1) _))
    calc |fz d i w (0, (V.val (i + 1) (Θ_of h3 hb H hH i θ)).2)|
        = ‖fz d i w (0, (V.val (i + 1) (Θ_of h3 hb H hH i θ)).2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fz d i w‖ * ‖((0 : S), (V.val (i + 1) (Θ_of h3 hb H hH i θ)).2)‖ :=
          (fz d i w).le_opNorm _
      _ ≤ b.C * b.p := mul_le_mul (h3.2 i w hw).2.2.2.2.2.1 hnorm (norm_nonneg _) (bounds_C_nonneg h3)
  constructor <;> dsimp [lam_den] <;> linarith [(abs_le.mp hfz).1, (abs_le.mp hfz).2]

lemma lam_den_pos (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    0 < lam_den h3 hb H hH V i θ :=
  lt_of_lt_of_le (bounds_one_sub_Cp_pos hb) (lam_den_bounds h3 hb hH V i θ).1

lemma lam_num_bounds (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    b.α - b.C * b.p ≤ lam_num h3 hb H hH V i θ ∧
      lam_num h3 hb H hH V i θ ≤ b.β + b.C * b.p := by
  set w := w_at h3 hb H hH i θ
  have hw := w_at_inside h3 hb hH i θ
  have hθb := (h3.2 i w hw).2.2.2.2.1
  have hfz : |fderiv ℝ (d.f i) w (0, ((V.val i θ).1, 0))| ≤ b.C * b.p := by
    rw [← fz_eq_fderiv h3 i hw]
    have hnorm : ‖((V.val i θ).1, (0 : U))‖ ≤ b.p :=
      max_le ((le_max_left _ _).trans (slope_norm_le V i θ))
        (by simp [(bounds_p_pos hb).le])
    calc |fz d i w ((V.val i θ).1, 0)|
        = ‖fz d i w ((V.val i θ).1, 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fz d i w‖ * ‖((V.val i θ).1, (0 : U))‖ := (fz d i w).le_opNorm _
      _ ≤ b.C * b.p := mul_le_mul (h3.2 i w hw).2.2.2.2.2.1 hnorm (norm_nonneg _) (bounds_C_nonneg h3)
  have hfθ : fderiv ℝ (d.f i) w (1, 0) ∈ Icc b.α b.β := by
    rw [← fθ_eq_fderiv h3 i hw]; exact hθb
  constructor <;> dsimp [lam_num] <;> linarith [hfθ.1, hfθ.2, (abs_le.mp hfz).1, (abs_le.mp hfz).2]

lemma lam_at_bounds (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    b.m ≤ lam_at h3 hb H hH V i θ ∧ lam_at h3 hb H hH V i θ ≤ b.M := by
  have hd_bds := lam_den_bounds h3 hb hH V i θ
  have hn_bds := lam_num_bounds h3 hb hH V i θ
  have hd_pos := lam_den_pos h3 hb hH V i θ
  have hαCp := sub_pos.mpr (bounds_Cp_lt_alpha hb)
  have h1s := bounds_one_sub_Cp_pos hb
  have h1a := bounds_one_add_Cp_pos h3 hb
  constructor
  · unfold Bounds.m lam_at
    rw [div_le_div_iff₀ h1a hd_pos]; nlinarith
  · unfold Bounds.M lam_at
    rw [div_le_div_iff₀ hd_pos h1s]; nlinarith [bounds_alpha_le_beta h3, bounds_Cp_nonneg h3 hb]

lemma lam_at_pos (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    0 < lam_at h3 hb H hH V i θ :=
  lt_of_lt_of_le (bounds_m_pos h3 hb) (lam_at_bounds h3 hb hH V i θ).1

lemma lam_at_mLo_mHi (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    b.mLo ≤ lam_at h3 hb H hH V i θ ∧ lam_at h3 hb H hH V i θ ≤ b.mHi :=
  ⟨bounds_mLo_le_m.trans (lam_at_bounds h3 hb hH V i θ).1,
   (lam_at_bounds h3 hb hH V i θ).2.trans bounds_M_le_mHi⟩

lemma lam_at_per (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    lam_at h3 hb H hH V i (θ + 1) = lam_at h3 hb H hH V i θ := by
  have hw := w_at_inside h3 hb hH i θ
  have hf := fderiv_f_add_one h3 i hw
  simp only [lam_at, lam_num, lam_den, w_at_add_one h3 hb hH i θ, hf,
    Θ_of_add_one h3 hb hH i θ, slope_per V i θ, slope_per V (i + 1)]

lemma W_at_per (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    W_at h3 hb H hH V i (θ + 1) = W_at h3 hb H hH V i θ := by
  have hw := w_at_inside h3 hb hH i θ
  have hab := fderiv_ab_add_one h3 i hw
  simp only [W_at, w_at_add_one h3 hb hH i θ, hab, lam_at_per h3 hb hH V i θ,
    Θ_of_add_one h3 hb hH i θ, slope_per V i θ, slope_per V (i + 1)]

lemma W_at_norm_le (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    ‖W_at h3 hb H hH V i θ‖ ≤ b.p * b.mLo := by
  set w := w_at h3 hb H hH i θ
  have hw := w_at_inside h3 hb hH i θ
  have h1 : ‖fderiv ℝ (d.ab i) w (1, 0)‖ ≤ b.E := by
    rw [← abθ_eq_fderiv h3 i hw]; exact (h3.2 i w hw).2.2.2.2.2.2.2.1
  have hlam_nn := (lam_at_pos h3 hb hH V i θ).le
  have hlam_hi := (lam_at_mLo_mHi h3 hb hH V i θ).2
  have hvec : ‖((V.val i θ).1,
      lam_at h3 hb H hH V i θ • (V.val (i + 1) (Θ_of h3 hb H hH i θ)).2)‖ ≤ b.p * b.mHi := by
    refine max_le ?_ ?_
    · calc ‖(V.val i θ).1‖ ≤ ‖V.val i θ‖ := le_max_left _ _
        _ ≤ b.p := slope_norm_le V i θ
        _ = b.p * 1 := by ring
        _ ≤ b.p * b.mHi := mul_le_mul_of_nonneg_left bounds_one_le_mHi (bounds_p_pos hb).le
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam_nn]
      calc lam_at h3 hb H hH V i θ * ‖(V.val (i + 1) (Θ_of h3 hb H hH i θ)).2‖
          ≤ b.mHi * b.p := mul_le_mul hlam_hi
            ((le_max_right _ _).trans (slope_norm_le V (i + 1) _))
            (norm_nonneg _) bounds_mHi_pos.le
        _ = b.p * b.mHi := by ring
  have h2 : ‖fderiv ℝ (d.ab i) w (0, ((V.val i θ).1,
      lam_at h3 hb H hH V i θ • (V.val (i + 1) (Θ_of h3 hb H hH i θ)).2))‖ ≤
      b.D * (b.p * b.mHi) := by
    rw [← abz_eq_fderiv h3 i hw]
    exact ((abz d i w).le_opNorm _).trans
      (mul_le_mul (h3.2 i w hw).2.2.2.2.2.2.2.2 hvec (norm_nonneg _) (bounds_D_nonneg h3))
  calc ‖W_at h3 hb H hH V i θ‖
      ≤ ‖fderiv ℝ (d.ab i) w (1, 0)‖ +
          ‖fderiv ℝ (d.ab i) w (0, ((V.val i θ).1,
            lam_at h3 hb H hH V i θ • (V.val (i + 1) (Θ_of h3 hb H hH i θ)).2))‖ :=
        norm_add_le _ _
    _ ≤ b.E + b.D * (b.p * b.mHi) := add_le_add h1 h2
    _ = b.E + b.D * b.p * b.mHi := by ring
    _ ≤ b.p * b.mLo := bounds_slope_test hb

lemma lam_at_continuous (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) :
    Continuous (lam_at h3 hb H hH V i) := by
  have hw_c := w_at_continuous h3 hb hH i
  have hfd_c : Continuous (fun θ => fderiv ℝ (d.f i) (w_at h3 hb H hH i θ)) :=
    (continuousOn_fderiv_f h3 i).comp_continuous hw_c
      (fun θ => ⟨trivial, inside_iff.mp (w_at_inside h3 hb hH i θ)⟩)
  have hnum_c : Continuous (lam_num h3 hb H hH V i) :=
    (hfd_c.clm_apply continuous_const).add
      (hfd_c.clm_apply (continuous_const.prodMk
        (((continuous_fst.comp (V.val i).continuous).prodMk continuous_const))))
  have hden_c : Continuous (lam_den h3 hb H hH V i) :=
    continuous_const.sub
      (hfd_c.clm_apply (continuous_const.prodMk
        (continuous_const.prodMk
          (continuous_snd.comp ((V.val (i + 1)).continuous.comp (Θ_of_continuous h3 hb hH i))))))
  exact hnum_c.div hden_c fun θ => (lam_den_pos h3 hb hH V i θ).ne'

lemma W_at_continuous (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) :
    Continuous (W_at h3 hb H hH V i) := by
  have hw_c := w_at_continuous h3 hb hH i
  have hfd_c : Continuous (fun θ => fderiv ℝ (d.ab i) (w_at h3 hb H hH i θ)) :=
    (continuousOn_fderiv_ab h3 i).comp_continuous hw_c
      (fun θ => ⟨trivial, inside_iff.mp (w_at_inside h3 hb hH i θ)⟩)
  have hvec_c : Continuous (fun θ => ((0 : ℝ), ((V.val i θ).1,
      lam_at h3 hb H hH V i θ • (V.val (i + 1) (Θ_of h3 hb H hH i θ)).2))) :=
    continuous_const.prodMk
      ((continuous_fst.comp (V.val i).continuous).prodMk
        ((lam_at_continuous h3 hb hH V i).smul
          (continuous_snd.comp ((V.val (i + 1)).continuous.comp (Θ_of_continuous h3 hb hH i)))))
  exact (hfd_c.clm_apply continuous_const).add (hfd_c.clm_apply hvec_c)

/-- The slope operator as a self-map of `SlopeSpace n S U b.p`. -/
def S_op_at (h3 : estimates d b) (hb : b.tests)
    (H : Graphs n S U) (hH : admissible b.p H) (V : SlopeSpace n S U b.p) :
    SlopeSpace n S U b.p :=
  toSlope (S_op_raw h3 hb H hH V)
    (fun i =>
      ((((lam_at_continuous h3 hb hH V (i - 1)).comp (Θ_inv_continuous h3 hb hH (i - 1))).inv₀
          (fun θ => (lam_at_pos h3 hb hH V (i - 1) _).ne')).smul
        (continuous_fst.comp ((W_at_continuous h3 hb hH V (i - 1)).comp
          (Θ_inv_continuous h3 hb hH (i - 1))))).prodMk
        (continuous_snd.comp (W_at_continuous h3 hb hH V i)))
    (fun i θ => by
      apply Prod.ext
      · dsimp [S_op_raw]
        rw [Θ_inv_add_one h3 hb hH (i - 1) θ, lam_at_per h3 hb hH V, W_at_per h3 hb hH V]
      · dsimp [S_op_raw]
        rw [W_at_per h3 hb hH V])
    (fun i θ => by
      have hmLo := bounds_mLo_pos h3 hb
      refine max_le ?_ ?_
      · dsimp [S_op_raw]
        have hlam_pos := lam_at_pos h3 hb hH V (i - 1) (Θ_inv h3 hb H hH (i - 1) θ)
        have hlam_lo := (lam_at_mLo_mHi h3 hb hH V (i - 1) (Θ_inv h3 hb H hH (i - 1) θ)).1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
        calc (lam_at h3 hb H hH V (i - 1) (Θ_inv h3 hb H hH (i - 1) θ))⁻¹ *
              ‖(W_at h3 hb H hH V (i - 1) (Θ_inv h3 hb H hH (i - 1) θ)).1‖
            ≤ b.mLo⁻¹ * (b.p * b.mLo) := mul_le_mul (inv_anti₀ hmLo hlam_lo)
              ((le_max_left _ _).trans (W_at_norm_le h3 hb hH V (i - 1) _))
              (norm_nonneg _) (inv_nonneg.mpr hmLo.le)
          _ = b.p := by field_simp [hmLo.ne']
      · dsimp [S_op_raw]
        calc ‖(W_at h3 hb H hH V i θ).2‖
            ≤ ‖W_at h3 hb H hH V i θ‖ := le_max_right _ _
          _ ≤ b.p * b.mLo := W_at_norm_le h3 hb hH V i θ
          _ ≤ b.p * 1 := mul_le_mul_of_nonneg_left bounds_mLo_le_one (bounds_p_pos hb).le
          _ = b.p := by ring)

lemma S_op_at_apply (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    (S_op_at h3 hb H hH V).val i θ = S_op_raw h3 hb H hH V i θ := by
  exact toSlope_apply _ _ _ _ i θ

lemma lam_at_diff_le (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V₁ V₂ : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    |lam_at h3 hb H hH V₁ i θ - lam_at h3 hb H hH V₂ i θ| ≤ b.J * dist V₁ V₂ := by
  set w := w_at h3 hb H hH i θ
  have hw := w_at_inside h3 hb hH i θ
  set φ := Θ_of h3 hb H hH i θ
  set l₁ := lam_at h3 hb H hH V₁ i θ
  set l₂ := lam_at h3 hb H hH V₂ i θ
  set d₁ := lam_den h3 hb H hH V₁ i θ
  set d₂ := lam_den h3 hb H hH V₂ i θ
  set n₁ := lam_num h3 hb H hH V₁ i θ
  set n₂ := lam_num h3 hb H hH V₂ i θ
  have hd₁_pos := lam_den_pos h3 hb hH V₁ i θ
  have hd₂_pos := lam_den_pos h3 hb hH V₂ i θ
  have hl₂_pos := lam_at_pos h3 hb hH V₂ i θ
  have hl₂_hi := (lam_at_mLo_mHi h3 hb hH V₂ i θ).2
  -- Key algebraic identity: `l₁ - l₂ = fz(v₁ - v₂, l₂ • (u₁ - u₂)) / d₁`!
  have hdiff_eq : l₁ - l₂ =
      fz d i w ((V₁.val i θ).1 - (V₂.val i θ).1,
        l₂ • ((V₁.val (i + 1) φ).2 - (V₂.val (i + 1) φ).2)) / d₁ := by
    have h1 : fz d i w ((V₁.val i θ).1 - (V₂.val i θ).1,
        l₂ • ((V₁.val (i + 1) φ).2 - (V₂.val (i + 1) φ).2)) =
        (n₁ - n₂) + l₂ * (d₂ - d₁) := by
      have hdecomp : ((V₁.val i θ).1 - (V₂.val i θ).1,
          l₂ • ((V₁.val (i + 1) φ).2 - (V₂.val (i + 1) φ).2)) =
          (((V₁.val i θ).1, (0 : U)) - ((V₂.val i θ).1, (0 : U))) +
            l₂ • (((0 : S), (V₁.val (i + 1) φ).2) - ((0 : S), (V₂.val (i + 1) φ).2)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_sub, map_smul, map_sub, smul_eq_mul]
      simp only [fz_eq_fderiv h3 i hw, n₁, n₂, d₁, d₂, lam_num, lam_den, w, φ]
      ring
    rw [h1]
    have hl₂_def : l₂ * d₂ = n₂ := div_mul_cancel₀ n₂ hd₂_pos.ne'
    have hl₁_def : l₁ * d₁ = n₁ := div_mul_cancel₀ n₁ hd₁_pos.ne'
    rw [eq_div_iff hd₁_pos.ne']
    linarith
  have hpt_dist : ∀ j t, ‖V₁.val j t - V₂.val j t‖ ≤ dist V₁ V₂ := fun j t => by
    rw [← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist t).trans (dist_le_pi_dist V₁.val V₂.val j)
  have hvec : ‖((V₁.val i θ).1 - (V₂.val i θ).1,
      l₂ • ((V₁.val (i + 1) φ).2 - (V₂.val (i + 1) φ).2))‖ ≤ b.mHi * dist V₁ V₂ := by
    refine max_le ?_ ?_
    · calc ‖(V₁.val i θ).1 - (V₂.val i θ).1‖
          ≤ ‖V₁.val i θ - V₂.val i θ‖ := le_max_left _ _
        _ ≤ dist V₁ V₂ := hpt_dist i θ
        _ = 1 * dist V₁ V₂ := by ring
        _ ≤ b.mHi * dist V₁ V₂ := mul_le_mul_of_nonneg_right bounds_one_le_mHi dist_nonneg
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl₂_pos]
      exact mul_le_mul hl₂_hi ((le_max_right _ _).trans (hpt_dist (i + 1) φ))
        (norm_nonneg _) bounds_mHi_pos.le
  have hnum_le : |fz d i w ((V₁.val i θ).1 - (V₂.val i θ).1,
      l₂ • ((V₁.val (i + 1) φ).2 - (V₂.val (i + 1) φ).2))| ≤ b.C * (b.mHi * dist V₁ V₂) := by
    calc |fz d i w ((V₁.val i θ).1 - (V₂.val i θ).1,
            l₂ • ((V₁.val (i + 1) φ).2 - (V₂.val (i + 1) φ).2))|
        = ‖fz d i w ((V₁.val i θ).1 - (V₂.val i θ).1,
            l₂ • ((V₁.val (i + 1) φ).2 - (V₂.val (i + 1) φ).2))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fz d i w‖ * ‖((V₁.val i θ).1 - (V₂.val i θ).1,
            l₂ • ((V₁.val (i + 1) φ).2 - (V₂.val (i + 1) φ).2))‖ := (fz d i w).le_opNorm _
      _ ≤ b.C * (b.mHi * dist V₁ V₂) :=
          mul_le_mul (h3.2 i w hw).2.2.2.2.2.1 hvec (norm_nonneg _) (bounds_C_nonneg h3)
  have hd₁_lo := (lam_den_bounds h3 hb hH V₁ i θ).1
  have h1Cp := bounds_one_sub_Cp_pos hb
  rw [hdiff_eq, abs_div, abs_of_pos hd₁_pos]
  calc |fz d i w _| / d₁
      ≤ (b.C * (b.mHi * dist V₁ V₂)) / (1 - b.C * b.p) :=
        div_le_div₀ (mul_nonneg (bounds_C_nonneg h3) (mul_nonneg bounds_mHi_pos.le dist_nonneg))
          hnum_le h1Cp hd₁_lo
    _ = b.J * dist V₁ V₂ := by unfold Bounds.J Bounds.g; ring

lemma W_at_diff_le (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (V₁ V₂ : SlopeSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    ‖W_at h3 hb H hH V₁ i θ - W_at h3 hb H hH V₂ i θ‖ ≤
      b.D * (b.mHi + b.p * b.J) * dist V₁ V₂ := by
  set w := w_at h3 hb H hH i θ
  have hw := w_at_inside h3 hb hH i θ
  set φ := Θ_of h3 hb H hH i θ
  set l₁ := lam_at h3 hb H hH V₁ i θ
  set l₂ := lam_at h3 hb H hH V₂ i θ
  have hpt_dist : ∀ j t, ‖V₁.val j t - V₂.val j t‖ ≤ dist V₁ V₂ := fun j t => by
    rw [← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist t).trans (dist_le_pi_dist V₁.val V₂.val j)
  have hsub : W_at h3 hb H hH V₁ i θ - W_at h3 hb H hH V₂ i θ =
      abz d i w ((V₁.val i θ).1 - (V₂.val i θ).1,
        l₁ • (V₁.val (i + 1) φ).2 - l₂ • (V₂.val (i + 1) φ).2) := by
    simp only [W_at, abz_eq_fderiv h3 i hw, w, φ, l₁, l₂]
    rw [add_sub_add_left_eq_sub, ← map_sub]
    congr 1; ext <;> simp
  have hvec : ‖((V₁.val i θ).1 - (V₂.val i θ).1,
      l₁ • (V₁.val (i + 1) φ).2 - l₂ • (V₂.val (i + 1) φ).2)‖ ≤
      (b.mHi + b.p * b.J) * dist V₁ V₂ := by
    have hp := (bounds_p_pos hb).le
    have hJ := bounds_J_nonneg h3 hb
    refine max_le ?_ ?_
    · calc ‖(V₁.val i θ).1 - (V₂.val i θ).1‖
          ≤ ‖V₁.val i θ - V₂.val i θ‖ := le_max_left _ _
        _ ≤ dist V₁ V₂ := hpt_dist i θ
        _ = 1 * dist V₁ V₂ := by ring
        _ ≤ (b.mHi + b.p * b.J) * dist V₁ V₂ :=
            mul_le_mul_of_nonneg_right (by nlinarith [bounds_one_le_mHi (b := b)]) dist_nonneg
    · have heq : l₁ • (V₁.val (i + 1) φ).2 - l₂ • (V₂.val (i + 1) φ).2 =
          l₁ • ((V₁.val (i + 1) φ).2 - (V₂.val (i + 1) φ).2) +
            (l₁ - l₂) • (V₂.val (i + 1) φ).2 := by
        rw [smul_sub, sub_smul]; abel
      rw [heq]
      calc ‖l₁ • ((V₁.val (i + 1) φ).2 - (V₂.val (i + 1) φ).2) +
              (l₁ - l₂) • (V₂.val (i + 1) φ).2‖
          ≤ ‖l₁ • ((V₁.val (i + 1) φ).2 - (V₂.val (i + 1) φ).2)‖ +
              ‖(l₁ - l₂) • (V₂.val (i + 1) φ).2‖ := norm_add_le _ _
        _ = l₁ * ‖(V₁.val (i + 1) φ).2 - (V₂.val (i + 1) φ).2‖ +
              |l₁ - l₂| * ‖(V₂.val (i + 1) φ).2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos (lam_at_pos h3 hb hH V₁ i θ)]
        _ ≤ b.mHi * dist V₁ V₂ + (b.J * dist V₁ V₂) * b.p :=
            add_le_add
              (mul_le_mul (lam_at_mLo_mHi h3 hb hH V₁ i θ).2
                ((le_max_right _ _).trans (hpt_dist (i + 1) φ))
                (norm_nonneg _) bounds_mHi_pos.le)
              (mul_le_mul (lam_at_diff_le h3 hb hH V₁ V₂ i θ)
                ((le_max_right _ _).trans (slope_norm_le V₂ (i + 1) φ))
                (norm_nonneg _) (mul_nonneg hJ dist_nonneg))
        _ = (b.mHi + b.p * b.J) * dist V₁ V₂ := by ring
  rw [hsub]
  calc ‖abz d i w _‖
      ≤ ‖abz d i w‖ * ‖_‖ := (abz d i w).le_opNorm _
    _ ≤ b.D * ((b.mHi + b.p * b.J) * dist V₁ V₂) :=
        mul_le_mul (h3.2 i w hw).2.2.2.2.2.2.2.2 hvec (norm_nonneg _) (bounds_D_nonneg h3)
    _ = b.D * (b.mHi + b.p * b.J) * dist V₁ V₂ := by ring

lemma S_op_at_contracting (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) :
    ContractingWith (⟨qSlope b, bounds_qSlope_nonneg h3 hb⟩ : NNReal) (S_op_at h3 hb H hH) := by
  refine ⟨by exact_mod_cast bounds_qSlope_lt_one hb, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun V₁ V₂ => ?_
  have hqs_nn := bounds_qSlope_nonneg h3 hb
  have hmLo := bounds_mLo_pos h3 hb
  have hp := (bounds_p_pos hb).le
  have hJ := bounds_J_nonneg h3 hb
  have hD := bounds_D_nonneg h3
  change dist (S_op_at h3 hb H hH V₁).val (S_op_at h3 hb H hH V₂).val ≤ qSlope b * dist V₁ V₂
  rw [dist_pi_le_iff (mul_nonneg hqs_nn dist_nonneg)]
  intro i
  rw [BoundedContinuousFunction.dist_le (mul_nonneg hqs_nn dist_nonneg)]
  intro θ
  rw [dist_eq_norm, S_op_at_apply, S_op_at_apply]
  refine max_le ?_ ?_
  · -- S-component at `(i, θ)`
    set t := Θ_inv h3 hb H hH (i - 1) θ
    set l₁ := lam_at h3 hb H hH V₁ (i - 1) t
    set l₂ := lam_at h3 hb H hH V₂ (i - 1) t
    set W₁ := (W_at h3 hb H hH V₁ (i - 1) t).1
    set W₂ := (W_at h3 hb H hH V₂ (i - 1) t).1
    have hl₁_pos := lam_at_pos h3 hb hH V₁ (i - 1) t
    have hl₂_pos := lam_at_pos h3 hb hH V₂ (i - 1) t
    have hl₁_lo := (lam_at_mLo_mHi h3 hb hH V₁ (i - 1) t).1
    have hl₂_lo := (lam_at_mLo_mHi h3 hb hH V₂ (i - 1) t).1
    have hsplit : l₁⁻¹ • W₁ - l₂⁻¹ • W₂ =
        l₁⁻¹ • (W₁ - W₂) + (l₁⁻¹ * (l₂ - l₁)) • (l₂⁻¹ • W₂) := by
      have hcoeff : l₁⁻¹ * (l₂ - l₁) * l₂⁻¹ = l₁⁻¹ - l₂⁻¹ :=
        calc l₁⁻¹ * (l₂ - l₁) * l₂⁻¹
            = l₁⁻¹ * (l₂ * l₂⁻¹) - (l₁⁻¹ * l₁) * l₂⁻¹ := by ring
          _ = l₁⁻¹ - l₂⁻¹ := by rw [mul_inv_cancel₀ hl₂_pos.ne', inv_mul_cancel₀ hl₁_pos.ne']; ring
      rw [smul_sub, smul_smul, hcoeff, sub_smul]; abel
    have hW₂_norm : ‖l₂⁻¹ • W₂‖ ≤ b.p := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl₂_pos)]
      calc l₂⁻¹ * ‖W₂‖
          ≤ b.mLo⁻¹ * (b.p * b.mLo) := mul_le_mul (inv_anti₀ hmLo hl₂_lo)
            ((le_max_left _ _).trans (W_at_norm_le h3 hb hH V₂ (i - 1) t))
            (norm_nonneg _) (inv_nonneg.mpr hmLo.le)
        _ = b.p := by field_simp [hmLo.ne']
    change ‖l₁⁻¹ • W₁ - l₂⁻¹ • W₂‖ ≤ qSlope b * dist V₁ V₂
    rw [hsplit]
    calc ‖l₁⁻¹ • (W₁ - W₂) + (l₁⁻¹ * (l₂ - l₁)) • (l₂⁻¹ • W₂)‖
        ≤ ‖l₁⁻¹ • (W₁ - W₂)‖ + ‖(l₁⁻¹ * (l₂ - l₁)) • (l₂⁻¹ • W₂)‖ := norm_add_le _ _
      _ = l₁⁻¹ * ‖W₁ - W₂‖ + l₁⁻¹ * |l₁ - l₂| * ‖l₂⁻¹ • W₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hl₁_pos), abs_mul, abs_of_pos (inv_pos.mpr hl₁_pos),
              abs_sub_comm]
      _ ≤ b.mLo⁻¹ * (b.D * (b.mHi + b.p * b.J) * dist V₁ V₂) +
            b.mLo⁻¹ * (b.J * dist V₁ V₂) * b.p := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (inv_anti₀ hmLo hl₁_lo)
              ((le_max_left _ _).trans (W_at_diff_le h3 hb hH V₁ V₂ (i - 1) t))
              (norm_nonneg _) (inv_nonneg.mpr hmLo.le)
          · exact mul_le_mul
              (mul_le_mul (inv_anti₀ hmLo hl₁_lo) (lam_at_diff_le h3 hb hH V₁ V₂ (i - 1) t)
                (abs_nonneg _) (inv_nonneg.mpr hmLo.le))
              hW₂_norm (norm_nonneg _) (by positivity)
      _ = qSlope b * dist V₁ V₂ := by unfold qSlope; field_simp [hmLo.ne']
  · -- U-component at `(i, θ)`
    calc ‖(W_at h3 hb H hH V₁ i θ).2 - (W_at h3 hb H hH V₂ i θ).2‖
        ≤ ‖W_at h3 hb H hH V₁ i θ - W_at h3 hb H hH V₂ i θ‖ := le_max_right _ _
      _ ≤ b.D * (b.mHi + b.p * b.J) * dist V₁ V₂ := W_at_diff_le h3 hb hH V₁ V₂ i θ
      _ ≤ qSlope b * dist V₁ V₂ := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          unfold qSlope
          rw [le_div_iff₀ hmLo]
          have h1 : b.D * (b.mHi + b.p * b.J) * b.mLo ≤ b.D * (b.mHi + b.p * b.J) * 1 :=
            mul_le_mul_of_nonneg_left bounds_mLo_le_one
              (mul_nonneg hD (add_nonneg bounds_mHi_pos.le (mul_nonneg hp hJ)))
          linarith [mul_nonneg hp hJ]

/-- The unique fixed point of `S_op_at H_star` in `SlopeSpace n S U b.p`. -/
def D_star (h3 : estimates d b) (hb : b.tests) : SlopeSpace n S U b.p :=
  have : Nonempty (SlopeSpace n S U b.p) := ⟨⟨0, zero_mem_SlopeSpace hb⟩⟩
  ContractingWith.fixedPoint _ (S_op_at_contracting h3 hb (H_star_admissible h3 hb))

lemma S_op_at_D_star (h3 : estimates d b) (hb : b.tests) :
    S_op_at h3 hb (H_star h3 hb) (H_star_admissible h3 hb) (D_star h3 hb) = D_star h3 hb :=
  have : Nonempty (SlopeSpace n S U b.p) := ⟨⟨0, zero_mem_SlopeSpace hb⟩⟩
  (S_op_at_contracting h3 hb (H_star_admissible h3 hb)).fixedPoint_isFixedPt

/-! ### Inductive `C¹` regularity of Picard iterates `G_seq j` -/

lemma Θ_of_hasDerivAt (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (hC1 : ∀ i, ContDiff ℝ 1 (H i))
    (V : SlopeSpace n S U b.p) (hV : ∀ i θ, V.val i θ = deriv (H i) θ)
    (i : Fin n) (θ₀ : ℝ) :
    HasDerivAt (Θ_of h3 hb H hH i) (lam_at h3 hb H hH V i θ₀) θ₀ := by
  set Θ := Θ_of h3 hb H hH i
  set φ₀ := Θ θ₀
  set w₀ := w_at h3 hb H hH i θ₀
  have hw₀ := w_at_inside h3 hb hH i θ₀
  have hH₁_d : HasDerivAt (fun θ => (H i θ).1) (V.val i θ₀).1 θ₀ := by
    have hd : HasDerivAt (H i) (V.val i θ₀) θ₀ := by
      rw [hV i θ₀]; exact ((hC1 i).differentiable (by norm_num) θ₀).hasDerivAt
    exact (ContinuousLinearMap.fst ℝ S U).hasFDerivAt.comp_hasDerivAt θ₀ hd
  have hH₂_d : HasDerivAt (fun φ => (H (i + 1) φ).2) (V.val (i + 1) φ₀).2 φ₀ := by
    have hd : HasDerivAt (H (i + 1)) (V.val (i + 1) φ₀) φ₀ := by
      rw [hV (i + 1) φ₀]; exact ((hC1 (i + 1)).differentiable (by norm_num) φ₀).hasDerivAt
    exact (ContinuousLinearMap.snd ℝ S U).hasFDerivAt.comp_hasDerivAt φ₀ hd
  have hf_hd := ((h3.2 i w₀ hw₀).1.differentiableAt (by norm_num)).hasFDerivAt
  have hΘ_cont : ContinuousAt Θ θ₀ := (Θ_of_continuous h3 hb hH i).continuousAt
  have hΘ_lip : (fun θ => Θ θ - φ₀) =O[𝓝 θ₀] (fun θ => θ - θ₀) := by
    refine Asymptotics.isBigO_iff.mpr ⟨b.M, Eventually.of_forall fun θ => ?_⟩
    simp only [Real.norm_eq_abs]
    rcases le_total θ₀ θ with hle | hle
    · have hbds := Θ_of_bounds h3 hb hH i hle
      have hnn : 0 ≤ Θ θ - φ₀ := (mul_nonneg (bounds_m_pos h3 hb).le (sub_nonneg.mpr hle)).trans hbds.1
      rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hbds.2
    · have hbds := Θ_of_bounds h3 hb hH i hle
      have hnn : 0 ≤ φ₀ - Θ θ := (mul_nonneg (bounds_m_pos h3 hb).le (sub_nonneg.mpr hle)).trans hbds.1
      rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hbds.2
  have hw_lip : (fun θ => w_at h3 hb H hH i θ - w₀) =O[𝓝 θ₀] (fun θ => θ - θ₀) := by
    refine Asymptotics.isBigO_iff.mpr ⟨max 1 (b.p * b.mHi), Eventually.of_forall fun θ => ?_⟩
    have hm := (bounds_m_pos h3 hb).le
    have hp := (bounds_p_pos hb).le
    have hΘd : |Θ θ - φ₀| ≤ b.M * |θ - θ₀| := by
      rcases le_total θ₀ θ with hle | hle
      · have hbds := Θ_of_bounds h3 hb hH i hle
        rw [abs_of_nonneg ((mul_nonneg hm (sub_nonneg.mpr hle)).trans hbds.1),
            abs_of_nonneg (sub_nonneg.mpr hle)]; exact hbds.2
      · have hbds := Θ_of_bounds h3 hb hH i hle
        rw [abs_sub_comm, abs_of_nonneg ((mul_nonneg hm (sub_nonneg.mpr hle)).trans hbds.1),
            abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hbds.2
    refine max_le ?_ (max_le ?_ ?_)
    · change |θ - θ₀| ≤ max 1 (b.p * b.mHi) * |θ - θ₀|
      exact le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
    · calc ‖(H i θ).1 - (H i θ₀).1‖
          ≤ ‖H i θ - H i θ₀‖ := le_max_left _ _
        _ ≤ b.p * |θ - θ₀| := admissible_lip hH i θ θ₀
        _ ≤ (b.p * b.mHi) * |θ - θ₀| :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp bounds_one_le_mHi) (abs_nonneg _)
        _ ≤ max 1 (b.p * b.mHi) * |θ - θ₀| :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    · calc ‖(H (i + 1) (Θ θ)).2 - (H (i + 1) φ₀).2‖
          ≤ ‖H (i + 1) (Θ θ) - H (i + 1) φ₀‖ := le_max_right _ _
        _ ≤ b.p * |Θ θ - φ₀| := admissible_lip hH (i + 1) (Θ θ) φ₀
        _ ≤ b.p * (b.M * |θ - θ₀|) := mul_le_mul_of_nonneg_left hΘd hp
        _ = (b.p * b.M) * |θ - θ₀| := by ring
        _ ≤ (b.p * b.mHi) * |θ - θ₀| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bounds_M_le_mHi hp) (abs_nonneg _)
        _ ≤ max 1 (b.p * b.mHi) * |θ - θ₀| :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  -- Three little-o remainders:
  have hr1 : (fun θ => d.f i (w_at h3 hb H hH i θ) - d.f i w₀ -
      fderiv ℝ (d.f i) w₀ (w_at h3 hb H hH i θ - w₀)) =o[𝓝 θ₀] (fun θ => θ - θ₀) :=
    (hf_hd.isLittleO.comp_tendsto (w_at_continuous h3 hb hH i).continuousAt.tendsto).trans_isBigO hw_lip
  have hr2 : (fun θ => (H i θ).1 - (H i θ₀).1 - (θ - θ₀) • (V.val i θ₀).1) =o[𝓝 θ₀]
      (fun θ => θ - θ₀) := by
    simpa [smul_eq_mul, mul_comm] using hH₁_d.hasFDerivAt.isLittleO
  have hr3 : (fun θ => (H (i + 1) (Θ θ)).2 - (H (i + 1) φ₀).2 - (Θ θ - φ₀) • (V.val (i + 1) φ₀).2)
      =o[𝓝 θ₀] (fun θ => θ - θ₀) :=
    (hH₂_d.hasFDerivAt.isLittleO.comp_tendsto hΘ_cont.tendsto).trans_isBigO hΘ_lip
  let L_S : S →L[ℝ] ℝ := (fz d i w₀).comp (ContinuousLinearMap.inl ℝ S U)
  let L_U : U →L[ℝ] ℝ := (fz d i w₀).comp (ContinuousLinearMap.inr ℝ S U)
  have hcomb : (fun θ =>
      (d.f i (w_at h3 hb H hH i θ) - d.f i w₀ - fderiv ℝ (d.f i) w₀ (w_at h3 hb H hH i θ - w₀)) +
        L_S ((H i θ).1 - (H i θ₀).1 - (θ - θ₀) • (V.val i θ₀).1) +
        L_U ((H (i + 1) (Θ θ)).2 - (H (i + 1) φ₀).2 - (Θ θ - φ₀) • (V.val (i + 1) φ₀).2))
      =o[𝓝 θ₀] (fun θ => θ - θ₀) :=
    (hr1.add (L_S.isBigO_comp _ _ |>.trans_isLittleO hr2)).add
      (L_U.isBigO_comp _ _ |>.trans_isLittleO hr3)
  have hlin_eq : ∀ θ,
      (d.f i (w_at h3 hb H hH i θ) - d.f i w₀ - fderiv ℝ (d.f i) w₀ (w_at h3 hb H hH i θ - w₀)) +
        L_S ((H i θ).1 - (H i θ₀).1 - (θ - θ₀) • (V.val i θ₀).1) +
        L_U ((H (i + 1) (Θ θ)).2 - (H (i + 1) φ₀).2 - (Θ θ - φ₀) • (V.val (i + 1) φ₀).2) =
      lam_den h3 hb H hH V i θ₀ * (Θ θ - φ₀) - lam_num h3 hb H hH V i θ₀ * (θ - θ₀) := by
    intro θ
    have hsplit : w_at h3 hb H hH i θ - w₀ =
        (θ - θ₀) • ((1 : ℝ), (0 : S × U)) +
          ((0 : ℝ), ((H i θ).1 - (H i θ₀).1, (0 : U))) +
          ((0 : ℝ), ((0 : S), (H (i + 1) (Θ θ)).2 - (H (i + 1) φ₀).2)) := by
      ext <;> simp [w_at, w₀, φ₀, Θ]
    have hfeq1 : d.f i (w_at h3 hb H hH i θ) = Θ θ := Θ_of_eq h3 hb hH i θ
    have hfeq0 : d.f i w₀ = φ₀ := Θ_of_eq h3 hb hH i θ₀
    rw [hfeq1, hfeq0]
    change (Θ θ - φ₀ - fderiv ℝ (d.f i) w₀ (w_at h3 hb H hH i θ - w₀)) +
        L_S ((H i θ).1 - (H i θ₀).1 - (θ - θ₀) • (V.val i θ₀).1) +
        L_U ((H (i + 1) (Θ θ)).2 - (H (i + 1) φ₀).2 - (Θ θ - φ₀) • (V.val (i + 1) φ₀).2) = _
    rw [hsplit, map_add, map_add, map_smul, map_sub, map_smul, map_sub, map_sub, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [L_S, L_U, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, fz_eq_fderiv h3 i hw₀, lam_den, lam_num, w₀, φ₀, Θ]
    rw [show (0 : ℝ) = (0 : ℝ) from rfl,
      show ((0 : ℝ), ((H i θ).1 - (H i θ₀).1, (0 : U))) =
        ((0 : ℝ), ((H i θ).1, (0 : U))) - ((0 : ℝ), ((H i θ₀).1, (0 : U))) by ext <;> simp,
      show ((0 : ℝ), ((0 : S), (H (i + 1) (Θ θ)).2 - (H (i + 1) φ₀).2)) =
        ((0 : ℝ), ((0 : S), (H (i + 1) (Θ θ)).2)) - ((0 : ℝ), ((0 : S), (H (i + 1) φ₀).2)) by ext <;> simp,
      map_sub, map_sub]
    ring
  have hden_ne := (lam_den_pos h3 hb hH V i θ₀).ne'
  rw [hasDerivAt_iff_isLittleO]
  have hscaled := (hcomb.congr_left hlin_eq).const_mul_left (lam_den h3 hb H hH V i θ₀)⁻¹
  refine hscaled.congr_left fun θ => ?_
  simp only [smul_eq_mul, lam_at, φ₀, Θ]
  field_simp [hden_ne]

lemma Θ_inv_hasDerivAt (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (hC1 : ∀ i, ContDiff ℝ 1 (H i))
    (V : SlopeSpace n S U b.p) (hV : ∀ i θ, V.val i θ = deriv (H i) θ)
    (i : Fin n) (φ₀ : ℝ) :
    HasDerivAt (Θ_inv h3 hb H hH i)
      (lam_at h3 hb H hH V i (Θ_inv h3 hb H hH i φ₀))⁻¹ φ₀ := by
  have hf := Θ_of_hasDerivAt h3 hb hH hC1 V hV i (Θ_inv h3 hb H hH i φ₀)
  exact hf.of_local_left_inverse (Θ_inv_continuous h3 hb hH i).continuousAt
    (lam_at_pos h3 hb hH V i _).ne'
    (Eventually.of_forall fun φ => Θ_of_Θ_inv h3 hb hH i φ)

lemma T_op_raw_hasDerivAt (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (hC1 : ∀ i, ContDiff ℝ 1 (H i))
    (V : SlopeSpace n S U b.p) (hV : ∀ i θ, V.val i θ = deriv (H i) θ)
    (i : Fin n) (θ : ℝ) :
    HasDerivAt (T_op_raw h3 hb H hH i) ((S_op_at h3 hb H hH V).val i θ) θ := by
  rw [S_op_at_apply]
  have hW_hd : ∀ (j : Fin n) (t : ℝ),
      HasDerivAt (fun s => d.ab j (w_at h3 hb H hH j s)) (W_at h3 hb H hH V j t) t := by
    intro j t
    have hw := w_at_inside h3 hb hH j t
    have hH₁ : HasDerivAt (fun s => (H j s).1) (V.val j t).1 t :=
      (ContinuousLinearMap.fst ℝ S U).hasFDerivAt.comp_hasDerivAt t
        (by rw [hV j t]; exact ((hC1 j).differentiable (by norm_num) t).hasDerivAt)
    have hΘ := Θ_of_hasDerivAt h3 hb hH hC1 V hV j t
    have hH₂ : HasDerivAt (fun s => (H (j + 1) (Θ_of h3 hb H hH j s)).2)
        (lam_at h3 hb H hH V j t • (V.val (j + 1) (Θ_of h3 hb H hH j t)).2) t :=
      HasDerivAt.scomp t
        ((ContinuousLinearMap.snd ℝ S U).hasFDerivAt.comp_hasDerivAt (Θ_of h3 hb H hH j t)
          (by rw [hV (j + 1) _]; exact ((hC1 (j + 1)).differentiable (by norm_num) _).hasDerivAt))
        hΘ
    have hwd : HasDerivAt (w_at h3 hb H hH j)
        ((1 : ℝ), ((V.val j t).1,
          lam_at h3 hb H hH V j t • (V.val (j + 1) (Θ_of h3 hb H hH j t)).2)) t :=
      (hasDerivAt_id t).prodMk (hH₁.prodMk hH₂)
    have hcomp := ((h3.2 j (w_at h3 hb H hH j t) hw).2.1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hwd
    refine hcomp.congr_deriv ?_
    rw [show ((1 : ℝ), ((V.val j t).1,
        lam_at h3 hb H hH V j t • (V.val (j + 1) (Θ_of h3 hb H hH j t)).2)) =
      ((1 : ℝ), (0 : S × U)) +
        ((0 : ℝ), ((V.val j t).1,
          lam_at h3 hb H hH V j t • (V.val (j + 1) (Θ_of h3 hb H hH j t)).2)) by ext <;> simp,
      map_add]
    rfl
  have h1 : HasDerivAt (fun s => (T_op_raw h3 hb H hH i s).1)
      ((lam_at h3 hb H hH V (i - 1) (Θ_inv h3 hb H hH (i - 1) θ))⁻¹ •
        (W_at h3 hb H hH V (i - 1) (Θ_inv h3 hb H hH (i - 1) θ)).1) θ := by
    have hW1 : HasDerivAt (fun t => (d.ab (i - 1) (w_at h3 hb H hH (i - 1) t)).1)
        (W_at h3 hb H hH V (i - 1) (Θ_inv h3 hb H hH (i - 1) θ)).1
        (Θ_inv h3 hb H hH (i - 1) θ) :=
      (ContinuousLinearMap.fst ℝ S U).hasFDerivAt.comp_hasDerivAt _ (hW_hd (i - 1) _)
    have hcomp := hW1.scomp θ (Θ_inv_hasDerivAt h3 hb hH hC1 V hV (i - 1) θ)
    have heq : (fun s => (T_op_raw h3 hb H hH i s).1) =
        (fun s => (d.ab (i - 1) (w_at h3 hb H hH (i - 1) (Θ_inv h3 hb H hH (i - 1) s))).1) := by
      funext s
      simp [T_op_raw, w_at, Θ_of_Θ_inv h3 hb hH (i - 1) s]
    rw [heq]; exact hcomp
  have h2 : HasDerivAt (fun s => (T_op_raw h3 hb H hH i s).2)
      (W_at h3 hb H hH V i θ).2 θ :=
    (ContinuousLinearMap.snd ℝ S U).hasFDerivAt.comp_hasDerivAt θ (hW_hd i θ)
  exact h1.prodMk h2

lemma G_seq_C1_and_deriv (h3 : estimates d b) (hb : b.tests) :
    ∃ V : ℕ → SlopeSpace n S U b.p,
      (∀ j i, ContDiff ℝ 1 (G_seq h3 hb j i) ∧ ∀ θ, (V j).val i θ = deriv (G_seq h3 hb j i) θ) ∧
      (∀ j, V (j + 1) = S_op_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) (V j)) := by
  let V : ℕ → SlopeSpace n S U b.p :=
    Nat.rec ⟨0, zero_mem_SlopeSpace hb⟩ fun j Vj =>
      S_op_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Vj
  have hreg : ∀ j, (∀ i, ContDiff ℝ 1 (G_seq h3 hb j i)) ∧
      (∀ i θ, (V j).val i θ = deriv (G_seq h3 hb j i) θ) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun i => contDiff_const, fun i θ => ?_⟩
      simp [V, G_seq_zero]
    | succ j ih =>
      have hhd : ∀ i θ, HasDerivAt (G_seq h3 hb (j + 1) i) ((V (j + 1)).val i θ) θ := by
        intro i θ
        rw [G_seq_succ]
        exact T_op_raw_hasDerivAt h3 hb (G_seq_admissible h3 hb j) ih.1 (V j) ih.2 i θ
      have hderiv : ∀ i θ, (V (j + 1)).val i θ = deriv (G_seq h3 hb (j + 1) i) θ :=
        fun i θ => (hhd i θ).deriv.symm
      refine ⟨fun i => contDiff_one_iff_deriv.mpr
        ⟨fun θ => (hhd i θ).differentiableAt, ?_⟩, hderiv⟩
      have heq : deriv (G_seq h3 hb (j + 1) i) = fun θ => (V (j + 1)).val i θ :=
        funext fun θ => (hderiv i θ).symm
      rw [heq]; exact ((V (j + 1)).val i).continuous
  exact ⟨V, fun j i => ⟨(hreg j).1 i, (hreg j).2 i⟩, fun j => rfl⟩

/-! ### Uniform convergence of `V j → D_star` and `ContDiff ℝ 1 (H_star i)` -/

lemma S_op_at_tendsto_H_star (h3 : estimates d b) (hb : b.tests) :
    Tendsto (fun j => dist
      (S_op_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) (D_star h3 hb))
      (S_op_at h3 hb (H_star h3 hb) (H_star_admissible h3 hb) (D_star h3 hb)))
      atTop (𝓝 0) := by
  set Hs := H_star h3 hb
  set hHs := H_star_admissible h3 hb
  set Ds := D_star h3 hb
  have hG_tend : Tendsto (fun j => dist (H_star_pt h3 hb) (G_seq_pt h3 hb j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (G_seq_dist_H_star h3 hb) ?_
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (bounds_q_nonneg h3 hb) (bounds_q_lt_one hb)
    simpa [zero_mul, zero_div] using
      (hpow.mul_const (supNorm (G_seq h3 hb 1))).div_const (1 - b.q)
  have hG_unif : ∀ i, TendstoUniformly (fun j θ => G_seq h3 hb j i θ) (Hs i) atTop := by
    intro i; rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hG_tend) ε hε
    filter_upwards [eventually_ge_atTop N] with j hj θ
    have hj' := hN j hj
    have hpt : dist (Hs i θ) (G_seq h3 hb j i θ) ≤ dist (H_star_pt h3 hb) (G_seq_pt h3 hb j) :=
      (BoundedContinuousFunction.dist_coe_le_dist θ).trans
        (dist_le_pi_dist (H_star_pt h3 hb).val (G_seq_pt h3 hb j).val i)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hj'
    exact hpt.trans_lt hj'
  have hΘ_unif : ∀ i, TendstoUniformly
      (fun j θ => Θ_of h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ)
      (Θ_of h3 hb Hs hHs i) atTop := by
    intro i; rw [Metric.tendstoUniformly_iff]; intro ε hε
    set g1 := b.g + 1
    have hg1 : 0 < g1 := by linarith [bounds_g_nonneg h3 hb]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hG_tend) (ε / g1) (div_pos hε hg1)
    filter_upwards [eventually_ge_atTop N] with j hj θ
    have hj' := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hj'
    have hΔ : ∀ k t, ‖Hs k t - G_seq h3 hb j k t‖ ≤ dist (H_star_pt h3 hb) (G_seq_pt h3 hb j) :=
      fun k t => by
        rw [← dist_eq_norm]
        exact (BoundedContinuousFunction.dist_coe_le_dist t).trans
          (dist_le_pi_dist (H_star_pt h3 hb).val (G_seq_pt h3 hb j).val k)
    have hbd := Θ_of_diff_le h3 hb hHs (G_seq_admissible h3 hb j) hΔ i θ
    rw [Real.dist_eq]
    calc |Θ_of h3 hb Hs hHs i θ - Θ_of h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ|
        ≤ b.g * dist (H_star_pt h3 hb) (G_seq_pt h3 hb j) := hbd
      _ ≤ g1 * dist (H_star_pt h3 hb) (G_seq_pt h3 hb j) := by nlinarith [dist_nonneg (x := H_star_pt h3 hb) (y := G_seq_pt h3 hb j)]
      _ < g1 * (ε / g1) := mul_lt_mul_of_pos_left hj' hg1
      _ = ε := mul_div_cancel₀ ε hg1.ne'
  have hΘi_unif : ∀ i, TendstoUniformly
      (fun j φ => Θ_inv h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i φ)
      (Θ_inv h3 hb Hs hHs i) atTop := by
    intro i; rw [Metric.tendstoUniformly_iff]; intro ε hε
    have hm := bounds_m_pos h3 hb
    filter_upwards [(Metric.tendstoUniformly_iff.mp (hΘ_unif i)) (b.m * ε) (mul_pos hm hε)] with j hj φ
    set t := Θ_inv h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i φ
    set t₀ := Θ_inv h3 hb Hs hHs i φ
    have h1 : |Θ_of h3 hb Hs hHs i t - φ| < b.m * ε := by
      have := hj t; rwa [Real.dist_eq, Θ_of_Θ_inv h3 hb (G_seq_admissible h3 hb j) i φ] at this
    have h2 : b.m * |t₀ - t| ≤ |Θ_of h3 hb Hs hHs i t₀ - Θ_of h3 hb Hs hHs i t| := by
      rcases le_total t₀ t with hle | hle
      · have hbds := (Θ_of_bounds h3 hb hHs i hle).1
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle),
            abs_sub_comm, abs_of_nonneg ((mul_nonneg hm.le (sub_nonneg.mpr hle)).trans hbds)]
        exact hbds
      · have hbds := (Θ_of_bounds h3 hb hHs i hle).1
        rw [abs_of_nonneg (sub_nonneg.mpr hle),
            abs_of_nonneg ((mul_nonneg hm.le (sub_nonneg.mpr hle)).trans hbds)]
        exact hbds
    rw [Θ_of_Θ_inv h3 hb hHs i φ, abs_sub_comm] at h2
    rw [Real.dist_eq, abs_sub_comm]
    rw [abs_sub_comm φ] at h2
    nlinarith
  have hw_unif : ∀ i, TendstoUniformly
      (fun j θ => w_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ)
      (w_at h3 hb Hs hHs i) atTop := by
    intro i; rw [Metric.tendstoUniformly_iff]; intro ε hε
    have hp := (bounds_p_pos hb).le
    have hΘd := (Metric.tendstoUniformly_iff.mp (hΘ_unif i)) (ε / (2 * (b.p + 1)))
      (div_pos hε (by positivity))
    obtain ⟨NG, hNG⟩ := (Metric.tendsto_atTop.mp hG_tend) (ε / 2) (half_pos hε)
    filter_upwards [hΘd, eventually_ge_atTop NG] with j hjΘ hjG' θ
    have hjG := hNG j hjG'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hjG
    have hpt : ∀ k t, dist (Hs k t) (G_seq h3 hb j k t) ≤ dist (H_star_pt h3 hb) (G_seq_pt h3 hb j) :=
      fun k t => (BoundedContinuousFunction.dist_coe_le_dist t).trans
        (dist_le_pi_dist (H_star_pt h3 hb).val (G_seq_pt h3 hb j).val k)
    change dist (w_at h3 hb Hs hHs i θ) (w_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ) < ε
    refine max_lt (by rw [Real.dist_eq]; simpa [w_at] using hε) (max_lt ?_ ?_)
    · exact ((le_max_left _ _).trans (hpt i θ)).trans_lt (by linarith)
    · calc dist (Hs (i + 1) (Θ_of h3 hb Hs hHs i θ)).2
              (G_seq h3 hb j (i + 1) (Θ_of h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ)).2
          ≤ dist (Hs (i + 1) (Θ_of h3 hb Hs hHs i θ))
              (G_seq h3 hb j (i + 1) (Θ_of h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ)) :=
            le_max_right _ _
        _ ≤ dist (Hs (i + 1) (Θ_of h3 hb Hs hHs i θ))
              (G_seq h3 hb j (i + 1) (Θ_of h3 hb Hs hHs i θ)) +
            dist (G_seq h3 hb j (i + 1) (Θ_of h3 hb Hs hHs i θ))
              (G_seq h3 hb j (i + 1) (Θ_of h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ)) :=
            dist_triangle _ _ _
        _ < ε / 2 + b.p * (ε / (2 * (b.p + 1))) := by
            refine add_lt_add_of_lt_of_le (by linarith [hpt (i + 1) (Θ_of h3 hb Hs hHs i θ)]) ?_
            rw [dist_eq_norm]
            exact (admissible_lip (G_seq_admissible h3 hb j) (i + 1) _ _).trans
              (mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hjΘ θ).le) hp)
        _ ≤ ε := by
            have h1 : b.p * (ε / (2 * (b.p + 1))) ≤ ε / 2 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
            linarith
  -- Uniform convergence of `fderiv (d.f i) ∘ w_at` and `fderiv (d.ab i) ∘ w_at`
  have comp_uc : ∀ {α E : Type} [PseudoMetricSpace α] [PseudoMetricSpace E]
      (s : Set α) {g : α → E} {u : ℕ → ℝ → α} {v : ℝ → α},
      UniformContinuousOn g s → TendstoUniformly u v atTop →
      (∀ j θ, u j θ ∈ s) → (∀ θ, v θ ∈ s) →
      TendstoUniformly (fun j θ => g (u j θ)) (fun θ => g (v θ)) atTop := by
    intro α E _ _ s g u v hg hu hus hvs
    rw [Metric.tendstoUniformly_iff]
    intro r hr
    obtain ⟨δ, hδ, hδs⟩ := Metric.uniformContinuousOn_iff.mp hg r hr
    filter_upwards [Metric.tendstoUniformly_iff.mp hu δ hδ] with j hj θ
    exact hδs _ (hvs θ) _ (hus j θ) (hj θ)
  have hdf_unif : ∀ i, TendstoUniformly
      (fun j θ => fderiv ℝ (d.f i) (w_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ))
      (fun θ => fderiv ℝ (d.f i) (w_at h3 hb Hs hHs i θ)) atTop := fun i =>
    comp_uc (univ ×ˢ closedBall (0 : S × U) 1)
      (uniformContinuousOn_fderiv_f h3 i) (hw_unif i)
      (fun j θ => ⟨trivial, inside_iff.mp (w_at_inside h3 hb (G_seq_admissible h3 hb j) i θ)⟩)
      (fun θ => ⟨trivial, inside_iff.mp (w_at_inside h3 hb hHs i θ)⟩)
  have hdab_unif : ∀ i, TendstoUniformly
      (fun j θ => fderiv ℝ (d.ab i) (w_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ))
      (fun θ => fderiv ℝ (d.ab i) (w_at h3 hb Hs hHs i θ)) atTop := fun i =>
    comp_uc (univ ×ˢ closedBall (0 : S × U) 1)
      (uniformContinuousOn_fderiv_ab h3 i) (hw_unif i)
      (fun j θ => ⟨trivial, inside_iff.mp (w_at_inside h3 hb (G_seq_admissible h3 hb j) i θ)⟩)
      (fun θ => ⟨trivial, inside_iff.mp (w_at_inside h3 hb hHs i θ)⟩)
  -- Uniform convergence of `Ds (i+1) ∘ Θ_of`
  have hDs_Θ_unif : ∀ i, TendstoUniformly
      (fun j θ => (Ds.val (i + 1) (Θ_of h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ)).2)
      (fun θ => (Ds.val (i + 1) (Θ_of h3 hb Hs hHs i θ)).2) atTop := fun i => by
    have huc := uniformContinuous_snd.comp (slope_uniformContinuous Ds (i + 1))
    exact comp_uc univ (g := fun θ => (Ds.val (i + 1) θ).2) (uniformContinuousOn_univ.mpr huc) (hΘ_unif i)
      (fun _ _ => trivial) (fun _ => trivial)
  -- Uniform convergence of `lam_at`
  have hlam_unif : ∀ i, TendstoUniformly
      (fun j θ => lam_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds i θ)
      (fun θ => lam_at h3 hb Hs hHs Ds i θ) atTop := by
    intro i; rw [Metric.tendstoUniformly_iff]; intro ε hε
    have h1Cp := bounds_one_sub_Cp_pos hb
    have hM := bounds_M_pos h3 hb
    have hC := bounds_C_nonneg h3
    have hp := (bounds_p_pos hb).le
    set K : ℝ := 1 + b.p + b.M * b.p + b.C * b.M + 1
    have hK_pos : 0 < K := by positivity
    set η : ℝ := (1 - b.C * b.p) * ε / K
    have hη_pos : 0 < η := div_pos (mul_pos h1Cp hε) hK_pos
    filter_upwards [(Metric.tendstoUniformly_iff.mp (hdf_unif i)) η hη_pos,
      (Metric.tendstoUniformly_iff.mp (hDs_Θ_unif i)) η hη_pos] with j hjf hju θ
    set w := w_at h3 hb Hs hHs i θ
    set wj := w_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ
    set n₀ := lam_num h3 hb Hs hHs Ds i θ
    set nj := lam_num h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds i θ
    set d₀ := lam_den h3 hb Hs hHs Ds i θ
    set dj := lam_den h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds i θ
    set l₀ := lam_at h3 hb Hs hHs Ds i θ
    have hd₀_pos := lam_den_pos h3 hb hHs Ds i θ
    have hdj_pos := lam_den_pos h3 hb (G_seq_admissible h3 hb j) Ds i θ
    have hdj_lo := (lam_den_bounds h3 hb (G_seq_admissible h3 hb j) Ds i θ).1
    have hl₀_hi := (lam_at_bounds h3 hb hHs Ds i θ).2
    have hfd_dist : ‖fderiv ℝ (d.f i) w - fderiv ℝ (d.f i) wj‖ < η := by
      simpa [dist_eq_norm] using hjf θ
    have hu_dist : ‖(Ds.val (i + 1) (Θ_of h3 hb Hs hHs i θ)).2 -
        (Ds.val (i + 1) (Θ_of h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ)).2‖ < η := by
      simpa [dist_eq_norm] using hju θ
    have hn_diff : |n₀ - nj| ≤ (1 + b.p) * η := by
      have h1 : |fderiv ℝ (d.f i) w (1, 0) - fderiv ℝ (d.f i) wj (1, 0)| ≤ η := by
        calc _ = ‖(fderiv ℝ (d.f i) w - fderiv ℝ (d.f i) wj) (1, 0)‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖fderiv ℝ (d.f i) w - fderiv ℝ (d.f i) wj‖ * ‖((1 : ℝ), (0 : S × U))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ η * 1 := mul_le_mul hfd_dist.le (by simp) (norm_nonneg _) hη_pos.le
          _ = η := mul_one η
      have h2 : |fderiv ℝ (d.f i) w (0, ((Ds.val i θ).1, 0)) -
          fderiv ℝ (d.f i) wj (0, ((Ds.val i θ).1, 0))| ≤ b.p * η := by
        have hvn : ‖((0 : ℝ), ((Ds.val i θ).1, (0 : U)))‖ ≤ b.p :=
          max_le (by simp [hp]) (max_le ((le_max_left _ _).trans (slope_norm_le Ds i θ)) (by simp [hp]))
        calc _ = ‖(fderiv ℝ (d.f i) w - fderiv ℝ (d.f i) wj) ((0 : ℝ), ((Ds.val i θ).1, (0 : U)))‖ := by
              simp [Real.norm_eq_abs]
          _ ≤ ‖fderiv ℝ (d.f i) w - fderiv ℝ (d.f i) wj‖ * ‖((0 : ℝ), ((Ds.val i θ).1, (0 : U)))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ η * b.p := mul_le_mul hfd_dist.le hvn (norm_nonneg _) hη_pos.le
          _ = b.p * η := by ring
      have heq : n₀ - nj = (fderiv ℝ (d.f i) w (1, 0) - fderiv ℝ (d.f i) wj (1, 0)) +
          (fderiv ℝ (d.f i) w (0, ((Ds.val i θ).1, 0)) -
            fderiv ℝ (d.f i) wj (0, ((Ds.val i θ).1, 0))) := by dsimp [n₀, nj, lam_num]; ring
      rw [heq]; linarith [abs_add_le (fderiv ℝ (d.f i) w (1, 0) - fderiv ℝ (d.f i) wj (1, 0))
        (fderiv ℝ (d.f i) w (0, ((Ds.val i θ).1, 0)) - fderiv ℝ (d.f i) wj (0, ((Ds.val i θ).1, 0)))]
    have hd_diff : |d₀ - dj| ≤ (b.p + b.C) * η := by
      set u₀ := (Ds.val (i + 1) (Θ_of h3 hb Hs hHs i θ)).2
      set uj := (Ds.val (i + 1) (Θ_of h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ)).2
      have h1 : |fderiv ℝ (d.f i) w (0, (0, uj)) - fderiv ℝ (d.f i) wj (0, (0, uj))| ≤ b.p * η := by
        have hvn : ‖((0 : ℝ), ((0 : S), uj))‖ ≤ b.p :=
          max_le (by simp [hp]) (max_le (by simp [hp]) ((le_max_right _ _).trans (slope_norm_le Ds (i + 1) _)))
        calc _ = ‖(fderiv ℝ (d.f i) w - fderiv ℝ (d.f i) wj) ((0 : ℝ), ((0 : S), uj))‖ := by
              simp [Real.norm_eq_abs]
          _ ≤ ‖fderiv ℝ (d.f i) w - fderiv ℝ (d.f i) wj‖ * ‖((0 : ℝ), ((0 : S), uj))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ η * b.p := mul_le_mul hfd_dist.le hvn (norm_nonneg _) hη_pos.le
          _ = b.p * η := by ring
      have h2 : |fderiv ℝ (d.f i) w (0, (0, u₀ - uj))| ≤ b.C * η := by
        rw [← fz_eq_fderiv h3 i (w_at_inside h3 hb hHs i θ)]
        have hvn : ‖((0 : S), u₀ - uj)‖ ≤ η :=
          max_le (by simp [hη_pos.le]) hu_dist.le
        calc |fz d i w (0, u₀ - uj)|
            = ‖fz d i w (0, u₀ - uj)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fz d i w‖ * ‖((0 : S), u₀ - uj)‖ := (fz d i w).le_opNorm _
          _ ≤ b.C * η := mul_le_mul (h3.2 i w (w_at_inside h3 hb hHs i θ)).2.2.2.2.2.1 hvn
              (norm_nonneg _) hC
      have heq : d₀ - dj = -(fderiv ℝ (d.f i) w (0, (0, u₀ - uj)) +
          (fderiv ℝ (d.f i) w (0, (0, uj)) - fderiv ℝ (d.f i) wj (0, (0, uj)))) := by
        dsimp [d₀, dj, lam_den]
        have : ((0 : ℝ), ((0 : S), u₀ - uj)) =
            ((0 : ℝ), ((0 : S), u₀)) - ((0 : ℝ), ((0 : S), uj)) := by ext <;> simp
        rw [this, map_sub]; ring
      rw [heq, abs_neg]
      linarith [abs_add_le (fderiv ℝ (d.f i) w (0, (0, u₀ - uj)))
        (fderiv ℝ (d.f i) w (0, (0, uj)) - fderiv ℝ (d.f i) wj (0, (0, uj)))]
    have hfrac : lam_at h3 hb Hs hHs Ds i θ -
        lam_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds i θ =
        ((n₀ - nj) - l₀ * (d₀ - dj)) / dj := by
      have hl₀ : l₀ * d₀ = n₀ := div_mul_cancel₀ n₀ hd₀_pos.ne'
      change l₀ - nj / dj = ((n₀ - nj) - l₀ * (d₀ - dj)) / dj
      rw [eq_div_iff hdj_pos.ne', sub_mul, div_mul_cancel₀ nj hdj_pos.ne']; linarith
    rw [Real.dist_eq, hfrac, abs_div, abs_of_pos hdj_pos]
    have hnum_le : |(n₀ - nj) - l₀ * (d₀ - dj)| ≤ (K - 1) * η := by
      calc |(n₀ - nj) - l₀ * (d₀ - dj)|
          ≤ |n₀ - nj| + |l₀ * (d₀ - dj)| := abs_sub _ _
        _ = |n₀ - nj| + l₀ * |d₀ - dj| := by
            rw [abs_mul, abs_of_pos (lam_at_pos h3 hb hHs Ds i θ)]
        _ ≤ (1 + b.p) * η + b.M * ((b.p + b.C) * η) :=
            add_le_add hn_diff (mul_le_mul hl₀_hi hd_diff (abs_nonneg _) hM.le)
        _ = (K - 1) * η := by dsimp only [K]; ring
    calc |(n₀ - nj) - l₀ * (d₀ - dj)| / dj
        ≤ ((K - 1) * η) / (1 - b.C * b.p) :=
          div_le_div₀ (mul_nonneg (by dsimp [K]; linarith [mul_nonneg hM.le hp, mul_nonneg hC hM.le]) hη_pos.le)
            hnum_le h1Cp hdj_lo
      _ < (K * η) / (1 - b.C * b.p) := by
          refine div_lt_div_of_pos_right ?_ h1Cp; nlinarith
      _ = ε := by dsimp only [η]; field_simp [h1Cp.ne', hK_pos.ne']
  -- Uniform convergence of `W_at`
  have hW_unif : ∀ i, TendstoUniformly
      (fun j θ => W_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds i θ)
      (fun θ => W_at h3 hb Hs hHs Ds i θ) atTop := by
    intro i; rw [Metric.tendstoUniformly_iff]; intro ε hε
    have hp := (bounds_p_pos hb).le
    have hD := bounds_D_nonneg h3
    have hmHi := bounds_mHi_pos (b := b).le
    set K : ℝ := 1 + b.p * b.mHi + b.D * b.mHi + b.D * b.p + 1
    have hK_pos : 0 < K := by positivity
    set η : ℝ := ε / K
    have hη_pos : 0 < η := div_pos hε hK_pos
    filter_upwards [(Metric.tendstoUniformly_iff.mp (hdab_unif i)) η hη_pos,
      (Metric.tendstoUniformly_iff.mp (hlam_unif i)) η hη_pos,
      (Metric.tendstoUniformly_iff.mp (hDs_Θ_unif i)) η hη_pos] with j hjab hjl hju θ
    set w := w_at h3 hb Hs hHs i θ
    set wj := w_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ
    set l₀ := lam_at h3 hb Hs hHs Ds i θ
    set lj := lam_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds i θ
    set u₀ := (Ds.val (i + 1) (Θ_of h3 hb Hs hHs i θ)).2
    set uj := (Ds.val (i + 1) (Θ_of h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) i θ)).2
    have hfd_d : ‖fderiv ℝ (d.ab i) w - fderiv ℝ (d.ab i) wj‖ < η := by
      simpa [dist_eq_norm] using hjab θ
    have hl_d : |l₀ - lj| < η := by simpa [Real.dist_eq] using hjl θ
    have hu_d : ‖u₀ - uj‖ < η := by simpa [dist_eq_norm] using hju θ
    set v₀ : Point S U := (0, ((Ds.val i θ).1, l₀ • u₀))
    set vj : Point S U := (0, ((Ds.val i θ).1, lj • uj))
    have hvj_n : ‖vj‖ ≤ b.p * b.mHi := by
      refine max_le (by dsimp [vj]; simpa using mul_nonneg hp hmHi) (max_le ?_ ?_)
      · calc ‖(Ds.val i θ).1‖ ≤ b.p := (le_max_left _ _).trans (slope_norm_le Ds i θ)
          _ ≤ b.p * b.mHi := le_mul_of_one_le_right hp bounds_one_le_mHi
      · rw [norm_smul, Real.norm_eq_abs,
            abs_of_pos (lam_at_pos h3 hb (G_seq_admissible h3 hb j) Ds i θ)]
        calc lj * ‖uj‖ ≤ b.mHi * b.p :=
              mul_le_mul (lam_at_mLo_mHi h3 hb (G_seq_admissible h3 hb j) Ds i θ).2
                ((le_max_right _ _).trans (slope_norm_le Ds (i + 1) _)) (norm_nonneg _) hmHi
          _ = b.p * b.mHi := by ring
    have hv_diff : ‖v₀ - vj‖ ≤ (b.mHi + b.p) * η := by
      have hsub : v₀ - vj = (0, (0, l₀ • u₀ - lj • uj)) := by ext <;> simp [v₀, vj]
      rw [hsub]
      refine max_le (by simpa using mul_nonneg (add_nonneg hmHi hp) hη_pos.le)
        (max_le (by simpa using mul_nonneg (add_nonneg hmHi hp) hη_pos.le) ?_)
      have hsp : l₀ • u₀ - lj • uj = l₀ • (u₀ - uj) + (l₀ - lj) • uj := by
        rw [smul_sub, sub_smul]; abel
      rw [hsp]
      calc ‖l₀ • (u₀ - uj) + (l₀ - lj) • uj‖
          ≤ l₀ * ‖u₀ - uj‖ + |l₀ - lj| * ‖uj‖ :=
            (norm_add_le _ _).trans (by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_pos (lam_at_pos h3 hb hHs Ds i θ)])
        _ ≤ b.mHi * η + η * b.p := add_le_add
            (mul_le_mul (lam_at_mLo_mHi h3 hb hHs Ds i θ).2 hu_d.le (norm_nonneg _) hmHi)
            (mul_le_mul hl_d.le ((le_max_right _ _).trans (slope_norm_le Ds (i + 1) _))
              (norm_nonneg _) hη_pos.le)
        _ = (b.mHi + b.p) * η := by ring
    have hdiff_eq : W_at h3 hb Hs hHs Ds i θ -
        W_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds i θ =
        (fderiv ℝ (d.ab i) w - fderiv ℝ (d.ab i) wj) (1, 0) +
        (fderiv ℝ (d.ab i) w - fderiv ℝ (d.ab i) wj) vj +
        fderiv ℝ (d.ab i) w (v₀ - vj) := by
      change (fderiv ℝ (d.ab i) w (1, 0) + fderiv ℝ (d.ab i) w v₀) -
          (fderiv ℝ (d.ab i) wj (1, 0) + fderiv ℝ (d.ab i) wj vj) = _
      simp only [ContinuousLinearMap.sub_apply, map_sub]; abel
    rw [dist_eq_norm, hdiff_eq]
    have ht1 : ‖(fderiv ℝ (d.ab i) w - fderiv ℝ (d.ab i) wj) (1, 0)‖ ≤ η := by
      calc _ ≤ ‖fderiv ℝ (d.ab i) w - fderiv ℝ (d.ab i) wj‖ * ‖((1 : ℝ), (0 : S × U))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * 1 := mul_le_mul hfd_d.le (by simp) (norm_nonneg _) hη_pos.le
        _ = η := mul_one η
    have ht2 : ‖(fderiv ℝ (d.ab i) w - fderiv ℝ (d.ab i) wj) vj‖ ≤ b.p * b.mHi * η := by
      calc _ ≤ ‖fderiv ℝ (d.ab i) w - fderiv ℝ (d.ab i) wj‖ * ‖vj‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * (b.p * b.mHi) := mul_le_mul hfd_d.le hvj_n (norm_nonneg _) hη_pos.le
        _ = b.p * b.mHi * η := by ring
    have ht3 : ‖fderiv ℝ (d.ab i) w (v₀ - vj)‖ ≤ b.D * (b.mHi + b.p) * η := by
      have heq_abz : fderiv ℝ (d.ab i) w (v₀ - vj) =
          abz d i w ((0 : S), l₀ • u₀ - lj • uj) := by
        rw [abz_eq_fderiv h3 i (w_at_inside h3 hb hHs i θ)]
        congr 1; ext <;> simp [v₀, vj]
      rw [heq_abz]
      calc ‖abz d i w ((0 : S), l₀ • u₀ - lj • uj)‖
          ≤ ‖abz d i w‖ * ‖((0 : S), l₀ • u₀ - lj • uj)‖ := (abz d i w).le_opNorm _
        _ ≤ b.D * ((b.mHi + b.p) * η) := by
            refine mul_le_mul (h3.2 i w (w_at_inside h3 hb hHs i θ)).2.2.2.2.2.2.2.2 ?_
              (norm_nonneg _) hD
            exact (le_max_right (a := ‖(0 : ℝ)‖) (b := ‖((0 : S), l₀ • u₀ - lj • uj)‖)).trans
              (by simpa [v₀, vj] using hv_diff)
        _ = b.D * (b.mHi + b.p) * η := by ring
    calc ‖_ + _ + _‖
        ≤ ‖(fderiv ℝ (d.ab i) w - fderiv ℝ (d.ab i) wj) (1, 0)‖ +
            ‖(fderiv ℝ (d.ab i) w - fderiv ℝ (d.ab i) wj) vj‖ +
            ‖fderiv ℝ (d.ab i) w (v₀ - vj)‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ (K - 1) * η := by dsimp only [K]; linarith
      _ < K * η := by nlinarith
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  -- Finally deduce `dist (S_op_at (G_seq j) Ds) (S_op_at Hs Ds) → 0`
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hS_unif : ∀ i, TendstoUniformly
      (fun j θ => (S_op_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds).val i θ)
      (fun θ => (S_op_at h3 hb Hs hHs Ds).val i θ) atTop := by
    intro i; rw [Metric.tendstoUniformly_iff]; intro η hη
    have hU_ev := (Metric.tendstoUniformly_iff.mp (hW_unif i)) η hη
    -- S-component: compose `lam_at⁻¹ • W_at.1` with `Θ_inv (G_seq j) → Θ_inv Hs`
    have hF_uc : UniformContinuous
        (fun t => (lam_at h3 hb Hs hHs Ds (i - 1) t)⁻¹ • (W_at h3 hb Hs hHs Ds (i - 1) t).1) := by
      have huc := uniformContinuousOn_of_periodic (X := ({()} : Set Unit)) isCompact_singleton
        (g := fun p : ℝ × Unit =>
          (lam_at h3 hb Hs hHs Ds (i - 1) p.1)⁻¹ • (W_at h3 hb Hs hHs Ds (i - 1) p.1).1)
        ((((lam_at_continuous h3 hb hHs Ds (i - 1)).inv₀
            (fun t => (lam_at_pos h3 hb hHs Ds (i - 1) t).ne')).smul
          (continuous_fst.comp (W_at_continuous h3 hb hHs Ds (i - 1)))).comp
          continuous_fst).continuousOn
        (fun t _ _ => by dsimp only; rw [lam_at_per h3 hb hHs Ds, W_at_per h3 hb hHs Ds])
      rw [Metric.uniformContinuousOn_iff] at huc
      rw [Metric.uniformContinuous_iff]
      intro r hr; obtain ⟨δ, hδ, hδs⟩ := huc r hr
      exact ⟨δ, hδ, fun t₁ t₂ hd => hδs (t₁, ()) ⟨trivial, rfl⟩ (t₂, ()) ⟨trivial, rfl⟩
        (by simpa [Prod.dist_eq] using hd)⟩
    have hcomp_ev : ∀ᶠ j in atTop, ∀ θ,
        dist ((lam_at h3 hb Hs hHs Ds (i - 1) (Θ_inv h3 hb Hs hHs (i - 1) θ))⁻¹ •
              (W_at h3 hb Hs hHs Ds (i - 1) (Θ_inv h3 hb Hs hHs (i - 1) θ)).1)
            ((lam_at h3 hb Hs hHs Ds (i - 1)
                (Θ_inv h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) (i - 1) θ))⁻¹ •
              (W_at h3 hb Hs hHs Ds (i - 1)
                (Θ_inv h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) (i - 1) θ)).1) < η / 2 :=
      Metric.tendstoUniformly_iff.mp
        (comp_uc univ (uniformContinuousOn_univ.mpr hF_uc) (hΘi_unif (i - 1))
          (fun _ _ => trivial) (fun _ => trivial)) (η / 2) (half_pos hη)
    have hmLo := bounds_mLo_pos h3 hb
    have hp := (bounds_p_pos hb).le
    set c : ℝ := 1 / b.mLo + b.p / b.mLo + 1
    have hc_pos : 0 < c := by positivity
    have hW1_ev := (Metric.tendstoUniformly_iff.mp (hW_unif (i - 1))) (η / (2 * c))
      (div_pos hη (by positivity))
    have hl1_ev := (Metric.tendstoUniformly_iff.mp (hlam_unif (i - 1))) (η / (2 * c))
      (div_pos hη (by positivity))
    filter_upwards [hU_ev, hcomp_ev, hW1_ev, hl1_ev] with j hjU hjc hjW hjl θ
    rw [S_op_at_apply, S_op_at_apply]
    refine max_lt ?_ ?_
    · set tj := Θ_inv h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) (i - 1) θ
      have hmid : dist
          ((lam_at h3 hb Hs hHs Ds (i - 1) tj)⁻¹ • (W_at h3 hb Hs hHs Ds (i - 1) tj).1)
          ((lam_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds (i - 1) tj)⁻¹ •
            (W_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds (i - 1) tj).1) ≤ η / 2 := by
        set l₀ := lam_at h3 hb Hs hHs Ds (i - 1) tj
        set lj := lam_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds (i - 1) tj
        set W₀ := (W_at h3 hb Hs hHs Ds (i - 1) tj).1
        set Wj := (W_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds (i - 1) tj).1
        have hl₀_pos := lam_at_pos h3 hb hHs Ds (i - 1) tj
        have hlj_pos := lam_at_pos h3 hb (G_seq_admissible h3 hb j) Ds (i - 1) tj
        have hl₀_lo := (lam_at_mLo_mHi h3 hb hHs Ds (i - 1) tj).1
        have hlj_lo := (lam_at_mLo_mHi h3 hb (G_seq_admissible h3 hb j) Ds (i - 1) tj).1
        have hsp : l₀⁻¹ • W₀ - lj⁻¹ • Wj =
            l₀⁻¹ • (W₀ - Wj) + (l₀⁻¹ * (lj - l₀)) • (lj⁻¹ • Wj) := by
          have hcoeff : l₀⁻¹ * (lj - l₀) * lj⁻¹ = l₀⁻¹ - lj⁻¹ :=
            calc l₀⁻¹ * (lj - l₀) * lj⁻¹
                = l₀⁻¹ * (lj * lj⁻¹) - (l₀⁻¹ * l₀) * lj⁻¹ := by ring
              _ = l₀⁻¹ - lj⁻¹ := by rw [mul_inv_cancel₀ hlj_pos.ne', inv_mul_cancel₀ hl₀_pos.ne']; ring
          rw [smul_sub, smul_smul, hcoeff, sub_smul]; abel
        have hWj_n : ‖lj⁻¹ • Wj‖ ≤ b.p := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlj_pos)]
          calc lj⁻¹ * ‖Wj‖ ≤ b.mLo⁻¹ * (b.p * b.mLo) := mul_le_mul (inv_anti₀ hmLo hlj_lo)
                ((le_max_left _ _).trans (W_at_norm_le h3 hb (G_seq_admissible h3 hb j) Ds (i - 1) tj))
                (norm_nonneg _) (inv_nonneg.mpr hmLo.le)
            _ = b.p := by field_simp [hmLo.ne']
        rw [dist_eq_norm, hsp]
        have hW_d : ‖W₀ - Wj‖ ≤ η / (2 * c) :=
          (le_max_left _ _).trans (by have := (hjW tj).le; rwa [dist_eq_norm] at this)
        have hl_d : |l₀ - lj| ≤ η / (2 * c) := by simpa [Real.dist_eq] using (hjl tj).le
        calc ‖l₀⁻¹ • (W₀ - Wj) + (l₀⁻¹ * (lj - l₀)) • (lj⁻¹ • Wj)‖
            ≤ l₀⁻¹ * ‖W₀ - Wj‖ + l₀⁻¹ * |l₀ - lj| * ‖lj⁻¹ • Wj‖ :=
              (norm_add_le _ _).trans (by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_of_pos (inv_pos.mpr hl₀_pos), abs_mul,
                    abs_of_pos (inv_pos.mpr hl₀_pos), abs_sub_comm])
          _ ≤ b.mLo⁻¹ * (η / (2 * c)) + b.mLo⁻¹ * (η / (2 * c)) * b.p :=
              add_le_add (mul_le_mul (inv_anti₀ hmLo hl₀_lo) hW_d (norm_nonneg _) (inv_nonneg.mpr hmLo.le))
                (mul_le_mul (mul_le_mul (inv_anti₀ hmLo hl₀_lo) hl_d (abs_nonneg _) (inv_nonneg.mpr hmLo.le))
                  hWj_n (norm_nonneg _) (by positivity))
          _ = (1 / b.mLo + b.p / b.mLo) * (η / (2 * c)) := by ring
          _ ≤ c * (η / (2 * c)) := mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (by positivity)
          _ = η / 2 := by field_simp [hc_pos.ne']
      calc dist _ _ ≤ dist _ _ + dist _ _ := dist_triangle _ _ _
        _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le (hjc θ) hmid
        _ = η := by ring
    · exact (le_max_right _ _).trans_lt (hjU θ)
  have hall : ∀ᶠ j in atTop, ∀ i : Fin n, ∀ θ : ℝ,
      dist ((S_op_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds).val i θ)
        ((S_op_at h3 hb Hs hHs Ds).val i θ) ≤ ε / 2 :=
    Filter.eventually_all.mpr fun i =>
      (Metric.tendstoUniformly_iff.mp (hS_unif i) (ε / 2) (half_pos hε)).mono fun j hj θ => by
        rw [dist_comm]; exact (hj θ).le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
  refine ⟨N, fun j hj' => ?_⟩
  have hj := hN j hj'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have hle : dist (S_op_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds)
      (S_op_at h3 hb Hs hHs Ds) ≤ ε / 2 := by
    change dist (S_op_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds).val
      (S_op_at h3 hb Hs hHs Ds).val ≤ ε / 2
    rw [dist_pi_le_iff (half_pos hε).le]
    intro i; rw [BoundedContinuousFunction.dist_le (half_pos hε).le]
    exact hj i
  linarith

/-- Main regularity theorem for `H_star`: `C¹` with derivative norm bounded by `b.p`. -/
theorem H_star_contDiff (h3 : estimates d b) (hb : b.tests) :
    ∀ i, ContDiff ℝ 1 (H_star h3 hb i) ∧ ∀ θ, ‖deriv (H_star h3 hb i) θ‖ ≤ b.p := by
  obtain ⟨V, hV_reg, hV_step⟩ := G_seq_C1_and_deriv h3 hb
  set Ds := D_star h3 hb
  let e : ℕ → ℝ := fun j => dist (V j) Ds
  let δ : ℕ → ℝ := fun j =>
    dist (S_op_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds)
      (S_op_at h3 hb (H_star h3 hb) (H_star_admissible h3 hb) Ds)
  have hrec : ∀ j, e (j + 1) ≤ δ j + qSlope b * e j := fun j => by
    have htri : dist (V (j + 1)) Ds ≤
        dist (S_op_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) (V j))
          (S_op_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds) +
        dist (S_op_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds)
          (S_op_at h3 hb (H_star h3 hb) (H_star_admissible h3 hb) Ds) := by
      rw [hV_step j]
      have hfix : S_op_at h3 hb (H_star h3 hb) (H_star_admissible h3 hb) Ds = Ds :=
        S_op_at_D_star h3 hb
      rw [hfix]
      exact dist_triangle _ _ _
    have hcon := (S_op_at_contracting h3 hb (G_seq_admissible h3 hb j)).2.dist_le_mul (V j) Ds
    change dist (S_op_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) (V j))
        (S_op_at h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) Ds) ≤
      qSlope b * dist (V j) Ds at hcon
    dsimp only [e, δ]; linarith
  have he_tend : Tendsto e atTop (𝓝 0) :=
    PaperLib.Dynamics.tendsto_zero_of_le_add_mul (fun _ => dist_nonneg)
      (bounds_qSlope_nonneg h3 hb) (bounds_qSlope_lt_one hb) hrec
      (S_op_at_tendsto_H_star h3 hb)
  have hG_tend : Tendsto (fun j => dist (H_star_pt h3 hb) (G_seq_pt h3 hb j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (G_seq_dist_H_star h3 hb) ?_
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (bounds_q_nonneg h3 hb) (bounds_q_lt_one hb)
    simpa [zero_mul, zero_div] using
      (hpow.mul_const (supNorm (G_seq h3 hb 1))).div_const (1 - b.q)
  intro i
  have hV_unif : TendstoUniformly (fun j θ => deriv (G_seq h3 hb j i) θ) (fun θ => Ds.val i θ) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp he_tend) ε hε
    filter_upwards [eventually_ge_atTop N] with j hj θ
    have hj' := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hj'
    rw [← (hV_reg j i).2 θ, dist_comm]
    exact ((BoundedContinuousFunction.dist_coe_le_dist θ).trans
      (dist_le_pi_dist (V j).val Ds.val i)).trans_lt hj'
  have hG_pt : ∀ θ, Tendsto (fun j => G_seq h3 hb j i θ) atTop (𝓝 (H_star h3 hb i θ)) := by
    intro θ; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hG_tend) ε hε
    exact ⟨N, fun j hj => by
      have h := hN j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
      rw [dist_comm]
      exact ((BoundedContinuousFunction.dist_coe_le_dist θ).trans
        (dist_le_pi_dist (H_star_pt h3 hb).val (G_seq_pt h3 hb j).val i)).trans_lt h⟩
  have hhd : ∀ θ, HasDerivAt (H_star h3 hb i) (Ds.val i θ) θ := fun θ =>
    hasDerivAt_of_tendstoUniformly hV_unif
      (Eventually.of_forall fun j t => ((hV_reg j i).1.differentiable (by norm_num) t).hasDerivAt)
      hG_pt θ
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun θ => (hhd θ).differentiableAt, ?_⟩, fun θ => ?_⟩
  · have : deriv (H_star h3 hb i) = fun θ => Ds.val i θ := funext fun θ => (hhd θ).deriv
    rw [this]; exact (Ds.val i).continuous
  · rw [(hhd θ).deriv]; exact slope_norm_le Ds i θ

end Regularity
end Circuit32.Proof
