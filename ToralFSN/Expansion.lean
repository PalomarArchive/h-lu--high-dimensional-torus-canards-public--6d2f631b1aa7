module

public import ToralFSN.Implicit
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

public section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace ToralFSN

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem derivFst {fn : ℝ → E × V} {val : ℝ} {vel : E × V} (hd : HasDerivAt fn vel val) :
    HasDerivAt (fun par => (fn par).1) vel.1 val :=
  (ContinuousLinearMap.fst ℝ E V).hasFDerivAt.comp_hasDerivAt val hd

theorem derivSnd {fn : ℝ → E × V} {val : ℝ} {vel : E × V} (hd : HasDerivAt fn vel val) :
    HasDerivAt (fun par => (fn par).2) vel.2 val :=
  (ContinuousLinearMap.snd ℝ E V).hasFDerivAt.comp_hasDerivAt val hd

theorem ZeroGraph.tangent {fn : E × V → V} {base : E × V} {branch : E → V}
    (hg : ZeroGraph fn base branch) (hf : DifferentiableAt ℝ fn base) (vec : E) :
    fderiv ℝ fn base (vec, fderiv ℝ branch base.1 vec) = 0 := by
  have hb := (hg.smooth.atBase.differentiableAt (by simp)).hasFDerivAt
  have hpt : (base.1, branch base.1) = base := by rw [hg.initial]
  have hc : HasFDerivAt fn (fderiv ℝ fn base) (base.1, branch base.1) := hpt.symm ▸ hf.hasFDerivAt
  have hd := hc.comp base.1 ((hasFDerivAt_id (𝕜 := ℝ) base.1).prodMk hb)
  have hz : HasFDerivAt (fun pt => fn (pt, branch pt)) (0 : E →L[ℝ] V) base.1 :=
    (hasFDerivAt_const (0 : V) base.1).congr_of_eventuallyEq hg.solves
  exact DFunLike.congr_fun (hd.unique hz) vec

theorem SmoothNear.along {fn : E → V} {base : E} (hs : SmoothNear fn base)
    {curve : ℝ → E} {vel : E} (hzero : curve 0 = base) (hd : HasDerivAt curve vel 0) :
    HasDerivAt (fun val => fn (curve val)) (fderiv ℝ fn base vel) 0 := by
  subst base
  exact (hs.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd

theorem quadratic_error {fn : ℝ → ℝ} {slope : ℝ} (hs : SmoothNear fn 0)
    (hd : HasDerivAt fn slope 0) :
    (fun val => fn val - fn 0 - slope * val) =O[𝓝 (0 : ℝ)] fun val => val ^ 2 := by
  have hderiv : DifferentiableAt ℝ (deriv fn) 0 := by
    have hf : ContDiffAt ℝ ∞ (fderiv ℝ fn) 0 := hs.atBase.fderiv_right (by simp)
    exact (hf.clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt (by simp)
  obtain ⟨cost, hc, hbound⟩ := hderiv.hasDerivAt.isBigO_sub.exists_pos
  obtain ⟨rad, hr, hlocal⟩ := Metric.eventually_nhds_iff.mp (hbound.bound.and hs)
  refine IsBigO.of_bound cost (Metric.eventually_nhds_iff.mpr ⟨rad, hr, ?_⟩)
  intro val hv
  let remainder := fun par => fn par - slope * par
  have hrem (par) (hp : par ∈ Metric.closedBall (0 : ℝ) ‖val‖) :
      HasDerivAt remainder (deriv fn par - slope) par ∧ ‖deriv fn par - slope‖ ≤ cost * ‖val‖ := by
    have hn := Metric.mem_closedBall.mp hp
    rw [dist_zero_right] at hn hv
    have hpt := hlocal (y := par) (by rw [dist_zero_right]; exact hn.trans_lt hv)
    constructor
    · simpa only [remainder, mul_one] using!
        ((hpt.2.differentiableAt (by simp)).hasDerivAt.sub ((hasDerivAt_id' par).const_mul slope))
    · have he := hpt.1
      rw [hd.deriv, sub_zero] at he
      exact he.trans (mul_le_mul_of_nonneg_left hn hc.le)
  have he := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun pt hp => (hrem pt hp).1.differentiableAt)
    (fun pt hp => by rw [(hrem pt hp).1.deriv]; exact (hrem pt hp).2)
    (convex_closedBall (0 : ℝ) ‖val‖) (Metric.mem_closedBall_self (norm_nonneg _))
    (show val ∈ Metric.closedBall (0 : ℝ) ‖val‖ by simp)
  simpa only [remainder, mul_zero, sub_zero, sub_right_comm (fn val) (slope * val),
    norm_mul, pow_two, mul_assoc] using he

theorem linear_error {fn : ℝ → V} (hd : DifferentiableAt ℝ fn 0) :
    (fun val => fn val - fn 0) =O[𝓝 (0 : ℝ)] fun val => val := by
  simpa using hd.hasDerivAt.isBigO_sub

end ToralFSN
