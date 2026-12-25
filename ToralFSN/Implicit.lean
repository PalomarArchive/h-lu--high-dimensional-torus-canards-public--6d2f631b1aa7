module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Smoothness throughout one neighborhood, not just germs of each finite order. -/
def SmoothNear (fn : E → V) (base : E) : Prop :=
  ∀ᶠ pt in 𝓝 base, ContDiffAt ℝ ∞ fn pt

theorem SmoothNear.atBase {fn : E → V} {base : E} (hs : SmoothNear fn base) :
    ContDiffAt ℝ ∞ fn base := hs.self_of_nhds

theorem SmoothNear.comp {fn : E → V} {gn : V → W} {base : E}
    (hg : SmoothNear gn (fn base)) (hf : SmoothNear fn base) :
    SmoothNear (fun pt => gn (fn pt)) base := by
  filter_upwards [hf, hf.atBase.continuousAt.eventually hg] with pt hp hq
  exact hq.comp pt hp

theorem invertible_of_ker [FiniteDimensional ℝ V] (op : V →L[ℝ] V)
    (hker : ∀ vec, op vec = 0 → vec = 0) : op.IsInvertible := by
  have hzero : LinearMap.ker op.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.mpr hker
  have hfull : LinearMap.range op.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hzero))
  exact ⟨ContinuousLinearEquiv.ofBijective op hzero hfull, rfl⟩

theorem invertible_scalar {op : ℝ →L[ℝ] ℝ} (hn : op 1 ≠ 0) : op.IsInvertible := by
  apply invertible_of_ker
  intro val hv
  have h : val * op 1 = 0 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, hv]
  exact (mul_eq_zero.mp h).resolve_right hn

variable [CompleteSpace E] [CompleteSpace V]

/-- Local zero set, including uniqueness in a joint neighborhood and a smooth selector. -/
structure ZeroGraph (fn : E × V → V) (base : E × V) (branch : E → V) : Prop where
  initial : branch base.1 = base.2
  smooth : SmoothNear branch base.1
  solves : ∀ᶠ par in 𝓝 base.1, fn (par, branch par) = 0
  unique : ∀ᶠ pt in 𝓝 base, fn pt = 0 ↔ branch pt.1 = pt.2

theorem implicit_near {fn : E × V → V} {base : E × V}
    (hs : SmoothNear fn base) (hz : fn base = 0)
    (hi : (fderiv ℝ fn base ∘L ContinuousLinearMap.inr ℝ E V).IsInvertible) :
    ∃ branch, ZeroGraph fn base branch := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let branch := hs.atBase.implicitFunction hn hi
  have init : branch base.1 = base.2 := hs.atBase.implicitFunction_apply_self hn hi
  have sol : ∀ᶠ par in 𝓝 base.1, fn (par, branch par) = 0 := by
    simpa only [hz] using hs.atBase.eventually_apply_implicitFunction hn hi
  have unq : ∀ᶠ pt in 𝓝 base, fn pt = 0 ↔ branch pt.1 = pt.2 := by
    simpa only [hz] using hs.atBase.eventually_apply_eq_iff_implicitFunction hn hi
  refine ⟨branch, init, ?_, sol, unq⟩
  have hpair : Tendsto (fun par => (par, branch par)) (𝓝 base.1) (𝓝 base) := by
    have hc : ContinuousAt branch base.1 := (hs.atBase.contDiffAt_implicitFunction hn hi).continuousAt
    simpa only [init, id_eq, Prod.mk.eta] using (continuousAt_id.prodMk hc).tendsto
  have hd : ContinuousAt (fun pt => fderiv ℝ fn pt ∘L ContinuousLinearMap.inr ℝ E V) base :=
    (hs.atBase.continuousAt_fderiv hn).clm_comp continuousAt_const
  filter_upwards [sol, hpair.eventually hs, hpair.eventually unq.eventually_nhds,
    hpair.eventually (hd.eventually hi.eventually_nhds)] with par hp hsp hu hip
  let loc := hsp.implicitFunction hn hip
  have hloc : ContDiffAt ℝ ∞ loc par := hsp.contDiffAt_implicitFunction hn hip
  have hl : loc par = branch par := hsp.implicitFunction_apply_self hn hip
  have hg : Tendsto (fun val => (val, loc val)) (𝓝 par) (𝓝 (par, branch par)) := by
    simpa only [hl, id_eq] using (continuousAt_id.prodMk hloc.continuousAt).tendsto
  apply hloc.congr_of_eventuallyEq
  filter_upwards [hg.eventually hu, hsp.eventually_apply_implicitFunction hn hip] with val huv hv
  exact huv.mp (hv.trans hp)

end ToralFSN
