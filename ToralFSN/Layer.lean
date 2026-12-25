module

public import ToralFSN.Section
public import ToralFSN.Expansion
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace ToralFSN

/-- Coefficients of the integrated drift in (2.4), in the normalized slow chart. -/
structure Coeff where
  a : ℝ
  e : ℝ
  β : ℝ
  p : ℝ
  q : ℝ
  γ : ℝ
  η : ℝ

def Coeff.rho (cf : Coeff) : ℝ := (cf.p - cf.e * cf.q / cf.β) / cf.a

def Coeff.cubic (cf : Coeff) : ℝ := (cf.γ - 2 * cf.e * cf.η / cf.β) / (2 * cf.a)

def Coeff.simple (cf : Coeff) : Prop := cf.a * cf.e * cf.β ≠ 0 ∧ cf.rho ≠ 0

theorem Coeff.fast {cf : Coeff} (hs : cf.simple) : cf.a ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul hs.1)

theorem Coeff.weak {cf : Coeff} (hs : cf.simple) : cf.β ≠ 0 := right_ne_zero_of_mul hs.1

/-- Embedding of (x,z,μ) into the zero layer of the return chart. -/
def surface (m : Sect → ℝ) (args : Sect) : Params × Sect :=
  ((args.2.2, 0), args.1, m args, args.2.1)

def axis (xx : ℝ) : Sect := (xx, 0, 0)

def vertical : Sect := (0, 1, 0)

def driftLinear (cf : Coeff) (vec : Sect) : ℝ × ℝ :=
  (-cf.a * vec.1 + cf.e * vec.2.1 + cf.p * vec.2.2, cf.β * vec.2.1 + cf.q * vec.2.2)

/-- Only the normalized data needed for §4. In particular no continued orbit or spectral root. -/
structure Layer (K : Params × Sect → Sect) (m : Sect → ℝ) (cf : Coeff) : Prop where
  smooth : SmoothNear K 0
  zero : K 0 = 0
  graph : SmoothNear m 0
  origin : m 0 = 0
  flat : ∀ vec, fderiv ℝ m 0 vec = 0
  curvature : HasDerivAt (deriv (fun xx => m (axis xx))) (-1) 0
  cycles : ∀ᶠ args in 𝓝 (0 : Sect), (K (surface m args)).1 = 0
  multiplier : ∀ᶠ args in 𝓝 (0 : Sect),
    (fderiv ℝ K (surface m args) (0, axis 1)).1 = Real.exp args.1 - 1
  drift : ∀ vec, fderiv ℝ (fun args => (K (surface m args)).2) 0 vec = driftLinear cf vec
  simple : cf.simple

variable {K : Params × Sect → Sect} {m : Sect → ℝ} {cf : Coeff}

theorem axis_deriv (xx : ℝ) : HasDerivAt axis (axis 1) xx :=
  (hasDerivAt_id' xx).prodMk ((hasDerivAt_const xx (0 : ℝ)).prodMk (hasDerivAt_const xx (0 : ℝ)))

theorem Layer.surface_zero (lay : Layer K m cf) : surface m 0 = 0 := by
  simp only [surface, lay.origin]; rfl

theorem Layer.surface_smooth (lay : Layer K m cf) : SmoothNear (surface m) 0 := by
  filter_upwards [lay.graph] with args hargs
  unfold surface
  fun_prop

theorem Layer.tangent (lay : Layer K m cf) (vec : Sect) :
    fderiv ℝ K 0 ((vec.2.2, 0), vec.1, 0, vec.2.1) = (0, driftLinear cf vec) := by
  have harg := hasFDerivAt_id (𝕜 := ℝ) (0 : Sect)
  have hsurf := (harg.snd.snd.prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : Sect))).prodMk
    (harg.fst.prodMk (((lay.graph.atBase.differentiableAt (by simp)).hasFDerivAt).prodMk harg.snd.fst))
  have hk : HasFDerivAt K (fderiv ℝ K 0) (surface m 0) := by
    rw [lay.surface_zero]; exact (lay.smooth.atBase.differentiableAt (by simp)).hasFDerivAt
  have hcomp := hk.comp 0 hsurf
  have hfst : HasFDerivAt (fun args => (K (surface m args)).1) (0 : Sect →L[ℝ] ℝ) 0 :=
    (hasFDerivAt_const (0 : ℝ) (0 : Sect)).congr_of_eventuallyEq lay.cycles
  have hsecond := lay.drift vec
  change fderiv ℝ (fun args => ((K ∘ surface m) args).2) 0 vec = _ at hsecond
  rw [hcomp.snd.fderiv] at hsecond
  have hfirst := DFunLike.congr_fun (hcomp.fst.unique hfst) vec
  change (fderiv ℝ K 0 ((vec.2.2, 0), vec.1, fderiv ℝ m 0 vec, vec.2.1)).1 = 0 at hfirst
  change (fderiv ℝ K 0 ((vec.2.2, 0), vec.1, fderiv ℝ m 0 vec, vec.2.1)).2 = _ at hsecond
  rw [lay.flat] at hfirst hsecond
  exact Prod.ext hfirst hsecond

theorem Layer.normalized (lay : Layer K m cf) : (fderiv ℝ K 0 (0, vertical)).1 = 1 := by
  let path := fun xx => surface m (axis xx)
  let height := fun xx => m (axis xx)
  let slope := fun xx => (fderiv ℝ K (path xx) (0, vertical)).1
  have h0 : path 0 = 0 := lay.surface_zero
  have ha : Tendsto axis (𝓝 0) (𝓝 0) := (axis_deriv 0).continuousAt.tendsto
  have hsurf : ContDiffAt ℝ ∞ (surface m) (axis 0) := lay.surface_smooth.atBase
  have hc : ContDiffAt ℝ ∞ path 0 :=
    hsurf.comp 0 (show ContDiffAt ℝ ∞ axis 0 by unfold axis; fun_prop)
  have hp : Tendsto path (𝓝 0) (𝓝 0) := by simpa only [h0] using hc.continuousAt.tendsto
  have hm : ∀ᶠ xx in 𝓝 (0 : ℝ), (K (path xx)).1 = 0 := ha.eventually lay.cycles
  have hid : ∀ᶠ xx in 𝓝 (0 : ℝ), Real.exp xx - 1 + deriv height xx * slope xx = 0 := by
    filter_upwards [ha.eventually lay.graph, hp.eventually lay.smooth, ha.eventually lay.multiplier,
      hm.eventually_nhds] with xx hmx hkx hfx hz
    have hh : HasDerivAt height (deriv height xx) xx :=
      ((hmx.differentiableAt (by simp)).comp xx (axis_deriv xx).differentiableAt).hasDerivAt
    have hpath : HasDerivAt path ((0, axis 1) + deriv height xx • ((0, vertical) : Params × Sect)) xx := by
      have heq : ((0, axis 1) : Params × Sect) + deriv height xx • ((0, vertical) : Params × Sect) =
          ((0 : Params), (1 : ℝ), deriv height xx, (0 : ℝ)) := by ext <;> simp [vertical, axis]
      rw [heq]
      exact (hasDerivAt_const xx (0 : Params)).prodMk
        ((hasDerivAt_id' xx).prodMk (hh.prodMk (hasDerivAt_const xx (0 : ℝ))))
    have heq := derivFst ((hkx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt xx hpath)
    have hzero : HasDerivAt (fun val => (K (path val)).1) 0 xx :=
      (hasDerivAt_const xx (0 : ℝ)).congr_of_eventuallyEq hz
    have hder := heq.unique hzero
    rw [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hder
    change (fderiv ℝ K (path xx) (0, axis 1)).1 = Real.exp xx - 1 at hfx
    rw [hfx] at hder
    exact hder
  have hs : DifferentiableAt ℝ slope 0 := by
    have hf : ContDiffAt ℝ ∞ (fderiv ℝ K) (path 0) := by
      rw [h0]; exact lay.smooth.atBase.fderiv_right (by simp)
    exact (((hf.comp 0 hc).clm_apply (contDiffAt_const (c := ((0, vertical) : Params × Sect)))).fst).differentiableAt (by simp)
  have hm0 : deriv height 0 = 0 := (lay.graph.along rfl (axis_deriv 0)).deriv.trans (lay.flat _)
  have hd := ((Real.hasDerivAt_exp 0).sub_const 1).add (lay.curvature.mul hs.hasDerivAt)
  have hz := hd.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hid)
  change Real.exp 0 + (-1 * slope 0 + deriv height 0 * deriv slope 0) = 0 at hz
  rw [Real.exp_zero, hm0] at hz
  have heq : slope 0 = 1 := by linarith
  unfold slope at heq
  rwa [h0] at heq

def dy (K : Params × Sect → Sect) : ℝ := (fderiv ℝ K 0 (0, vertical)).2.1

def jy (K : Params × Sect → Sect) : ℝ := (fderiv ℝ K 0 (0, vertical)).2.2

theorem Layer.total (lay : Layer K m cf) (μ xx yy zz : ℝ) :
    fderiv ℝ K 0 ((μ, 0), xx, yy, zz) =
      (yy, -cf.a * xx + dy K * yy + cf.e * zz + cf.p * μ, jy K * yy + cf.β * zz + cf.q * μ) := by
  have ht : fderiv ℝ K 0 ((μ, 0), xx, 0, zz) = (0, driftLinear cf (xx, zz, μ)) :=
    lay.tangent (xx, zz, μ)
  have hv : ((μ, 0), xx, yy, zz) = ((μ, 0), xx, 0, zz) + yy • ((0, vertical) : Params × Sect) := by
    ext <;> simp [vertical]
  rw [hv, map_add, map_smul, ht]
  ext <;> simp [driftLinear, dy, jy, lay.normalized] <;> ring

theorem Layer.jet (lay : Layer K m cf) : SectionJet K cf.a (dy K) cf.e (jy K) cf.β := by
  refine ⟨lay.smooth, lay.zero, ?_, Coeff.fast lay.simple, Coeff.weak lay.simple⟩
  rintro ⟨xx, yy, zz⟩
  simpa only [mul_zero, add_zero] using! lay.total 0 xx yy zz

end ToralFSN
