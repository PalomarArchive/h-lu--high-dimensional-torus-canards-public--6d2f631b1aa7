module

public import ToralFSN.Layer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace ToralFSN

variable {K : Params × Sect → Sect} {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect}

def layerLine (μ : ℝ) : Params := (μ, 0)

def branchArgs (branch : Params → Sect) (μ : ℝ) : Sect :=
  ((branch (μ, 0)).1, (branch (μ, 0)).2.2, μ)

theorem layerLine_deriv : HasDerivAt layerLine (1, 0) 0 :=
  (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))

theorem ZeroGraph.layerSmooth (hg : ZeroGraph K 0 branch) :
    SmoothNear (fun μ => branch (μ, 0)) 0 := by
  have hs : SmoothNear branch (layerLine 0) := hg.smooth
  exact hs.comp (by unfold SmoothNear layerLine; exact Eventually.of_forall fun μ => by fun_prop)

theorem ZeroGraph.data (hg : ZeroGraph K 0 branch) : branch 0 = 0 := hg.initial

theorem Layer.branchSlope (lay : Layer K m cf) (hg : ZeroGraph K 0 branch) :
    HasDerivAt (fun μ => branch (μ, 0)) (cf.rho, 0, -cf.q / cf.β) 0 := by
  have hd := hg.smooth.along (show layerLine 0 = (0 : Params) by rfl) layerLine_deriv
  have ht := hg.tangent (lay.smooth.atBase.differentiableAt (by simp)) (1, 0)
  suffices h : fderiv ℝ branch 0 (1, 0) = (cf.rho, 0, -cf.q / cf.β) by
    rw [← h]; exact hd
  change fderiv ℝ K 0 ((1, 0), fderiv ℝ branch 0 (1, 0)) = 0 at ht
  generalize fderiv ℝ branch 0 (1, 0) = vel at *
  obtain ⟨xx, yy, zz⟩ := vel
  rw [lay.total] at ht
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at ht
  obtain ⟨rfl, hx, hz⟩ := ht
  have ha := Coeff.fast lay.simple
  have hb := Coeff.weak lay.simple
  have hzz : zz = -cf.q / cf.β := (eq_div_iff hb).mpr (by linarith)
  subst zz
  have hxx : xx = cf.rho := by
    unfold Coeff.rho
    rw [eq_div_iff ha]
    rw [div_eq_mul_inv] at hx ⊢
    linarith
  rw [hxx]

/-- Both quadratic remainders in (2.7) in the two-sided control parameter. -/
theorem Layer.ordinary (lay : Layer K m cf) (hg : ZeroGraph K 0 branch) :
    ((fun μ => (branch (μ, 0)).1 - cf.rho * μ) =O[𝓝 (0 : ℝ)] fun μ => μ ^ 2) ∧
    ((fun μ => (branch (μ, 0)).2.2 - (-cf.q / cf.β) * μ) =O[𝓝 (0 : ℝ)] fun μ => μ ^ 2) := by
  have hs := lay.branchSlope hg
  have hx := quadratic_error (hg.layerSmooth.mono fun _ hp => hp.fst) (derivFst hs)
  have hz := quadratic_error (hg.layerSmooth.mono fun _ hp => hp.snd.snd) (derivSnd (derivSnd hs))
  have h0 : branch (0, 0) = 0 := hg.initial
  simpa only [h0, Prod.fst_zero, Prod.snd_zero, sub_zero] using And.intro hx hz

def atHeight (arg : Sect × ℝ) : Params × Sect :=
  ((arg.1.2.2, 0), arg.1.1, arg.2, arg.1.2.1)

theorem Layer.height (lay : Layer K m cf) :
    ∀ᶠ arg in 𝓝 (0 : Sect × ℝ), (K (atHeight arg)).1 = 0 ↔ m arg.1 = arg.2 := by
  let fn := fun arg => (K (atHeight arg)).1
  have hs : SmoothNear K (atHeight 0) := lay.smooth
  have hh : SmoothNear atHeight 0 := Eventually.of_forall fun _ => by unfold atHeight; fun_prop
  have hf : SmoothNear fn 0 := (hs.comp hh).mono fun _ hp => hp.fst
  have hz : fn 0 = 0 := congrArg Prod.fst lay.zero
  have hd : HasDerivAt (fun yy => atHeight (0, yy)) (0, vertical) 0 :=
    (hasDerivAt_const 0 (0 : Params)).prodMk ((hasDerivAt_const 0 (0 : ℝ)).prodMk
      ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (0 : ℝ))))
  have hv := derivFst (lay.smooth.along rfl hd)
  have hu := hf.along rfl ((hasDerivAt_const (0 : ℝ) (0 : Sect)).prodMk (hasDerivAt_id' 0))
  have hy : fderiv ℝ fn 0 (0, 1) = 1 := (hu.unique hv).trans lay.normalized
  obtain ⟨sel, hg⟩ := implicit_near hf hz (invertible_scalar (by
    change fderiv ℝ fn 0 (0, 1) ≠ 0; rw [hy]; exact one_ne_zero))
  have hpair : Tendsto (fun arg => (arg, m arg)) (𝓝 0) (𝓝 0) := by
    have ht := lay.graph.atBase.continuousAt.tendsto
    rw [lay.origin] at ht
    exact tendsto_id.prodMk_nhds ht
  have heq : ∀ᶠ arg in 𝓝 (0 : Sect), sel arg = m arg := by
    filter_upwards [lay.cycles, hpair.eventually hg.unique] with arg harg hsel
    exact hsel.mp harg
  filter_upwards [hg.unique, (continuous_fst.tendsto (0 : Sect × ℝ)).eventually heq] with arg hu he
  rw [← he]; exact hu

theorem Layer.branchSurface (lay : Layer K m cf) (hg : ZeroGraph K 0 branch) :
    ∀ᶠ μ in 𝓝 (0 : ℝ), surface m (branchArgs branch μ) = ((μ, 0), branch (μ, 0)) := by
  have hb : Tendsto (fun μ => branch (μ, 0)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [show branch (0, 0) = 0 from hg.initial] using hg.layerSmooth.atBase.continuousAt.tendsto
  have ha : Tendsto (branchArgs branch) (𝓝 0) (𝓝 0) :=
    hb.fst_nhds.prodMk_nhds (hb.snd_nhds.snd_nhds.prodMk_nhds tendsto_id)
  have hh := (ha.prodMk_nhds hb.snd_nhds.fst_nhds).eventually lay.height
  filter_upwards [hh, layerLine_deriv.continuousAt.eventually hg.solves] with μ hμ hs
  have hy : m (branchArgs branch μ) = (branch (μ, 0)).2.1 := hμ.mp (congrArg Prod.fst hs)
  unfold surface
  rw [hy]; rfl

theorem Layer.branchMultiplier (lay : Layer K m cf) (hg : ZeroGraph K 0 branch) :
    ∀ᶠ μ in 𝓝 (0 : ℝ), (fderiv ℝ K ((μ, 0), branch (μ, 0)) (0, axis 1)).1 =
      Real.exp (branch (μ, 0)).1 - 1 := by
  have h0 : branchArgs branch 0 = 0 := by
    unfold branchArgs; rw [show branch (0, 0) = 0 from hg.initial]; rfl
  have hc : ContinuousAt (branchArgs branch) 0 := hg.layerSmooth.atBase.continuousAt.fst.prodMk_nhds
    (hg.layerSmooth.atBase.continuousAt.snd.snd.prodMk_nhds continuousAt_id)
  have ht := hc.tendsto
  rw [h0] at ht
  filter_upwards [lay.branchSurface hg, ht.eventually lay.multiplier] with μ hs hm
  rw [hs] at hm
  exact hm

end ToralFSN
