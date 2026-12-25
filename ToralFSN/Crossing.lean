module

public import ToralFSN.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace ToralFSN

def curve (crit : ℝ → ℝ) (eps : ℝ) : Params := (crit eps, eps)

def partialMu (fn : Params → ℝ) (par : Params) : ℝ := fderiv ℝ fn par (1, 0)

def partialEps (fn : Params → ℝ) (par : Params) : ℝ := fderiv ℝ fn par (0, 1)

def Critical (fn : Params → ℝ) (crit : ℝ → ℝ) : Prop :=
  ZeroGraph (fun par : Params => fn par.swap) 0 crit

variable {fn : Params → ℝ} {crit : ℝ → ℝ}

theorem Critical.initial (hc : Critical fn crit) : crit 0 = 0 := ZeroGraph.initial hc

theorem Critical.smooth (hc : Critical fn crit) : SmoothNear crit 0 := ZeroGraph.smooth hc

theorem Critical.smoothCurve (hc : Critical fn crit) : SmoothNear (curve crit) 0 :=
  hc.smooth.mono fun _ hp => hp.prodMk contDiffAt_id

theorem Critical.origin (hc : Critical fn crit) : curve crit 0 = 0 := by
  unfold curve; rw [hc.initial]; rfl

theorem Critical.near (hc : Critical fn crit) : Tendsto (curve crit) (𝓝 0) (𝓝 0) := by
  simpa only [hc.origin] using hc.smoothCurve.atBase.continuousAt.tendsto

theorem Critical.solves (hc : Critical fn crit) : ∀ᶠ eps in 𝓝 0, fn (curve crit eps) = 0 :=
  ZeroGraph.solves hc

theorem Critical.unique (hc : Critical fn crit) :
    ∀ᶠ par in 𝓝 (0 : Params), fn par = 0 ↔ crit par.2 = par.1 :=
  (continuous_swap.tendsto (0 : Params)).eventually (ZeroGraph.unique hc)

theorem Critical.onCurve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {gn : Params → V}
    (hc : Critical fn crit) (hs : SmoothNear gn 0) : SmoothNear (fun eps => gn (curve crit eps)) 0 := by
  have hg : SmoothNear gn (curve crit 0) := by rwa [hc.origin]
  exact hg.comp hc.smoothCurve

theorem Critical.error {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {gn : Params → V}
    (hc : Critical fn crit) (hs : SmoothNear gn 0) :
    (fun eps => gn (curve crit eps) - gn 0) =O[𝓝 (0 : ℝ)] fun eps => eps := by
  simpa only [hc.origin] using linear_error ((hc.onCurve hs).atBase.differentiableAt (by simp))

theorem Critical.slope (hc : Critical fn crit) (hf : SmoothNear fn 0) (hn : partialMu fn 0 ≠ 0) :
    HasDerivAt crit (-partialEps fn 0 / partialMu fn 0) 0 := by
  have hd := (hc.smooth.atBase.differentiableAt (by simp)).hasDerivAt
  have hp : HasDerivAt (curve crit) (deriv crit 0, 1) 0 := hd.prodMk (hasDerivAt_id' 0)
  have he := (hf.along hc.origin hp).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hc.solves)
  have hv : ((deriv crit 0, 1) : Params) = deriv crit 0 • ((1, 0) : Params) + ((0, 1) : Params) := by
    ext <;> simp
  rw [hv, map_add, map_smul, smul_eq_mul] at he
  have ht : deriv crit 0 = -partialEps fn 0 / partialMu fn 0 := (eq_div_iff hn).mpr (eq_neg_of_add_eq_zero_left he)
  rwa [← ht]

theorem critical_exists (hf : SmoothNear fn 0) (hz : fn 0 = 0) (hn : partialMu fn 0 ≠ 0) :
    ∃ crit, Critical fn crit := by
  have hs : SmoothNear (fun par : Params => fn par.swap) 0 := by
    filter_upwards [(continuous_swap.tendsto (0 : Params)).eventually hf] with par hp
    exact hp.comp par (contDiffAt_snd.prodMk contDiffAt_fst)
  exact implicit_scalar hs hz (hf.along rfl layerLine_deriv) hn

variable {K : Params × Sect → Sect} {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ}

namespace Reduction
variable (red : Reduction K m cf branch rate)
include red

theorem logMu : partialMu (logPair K branch rate) 0 = cf.rho := by
  have hd := red.smoothLog.along (show layerLine 0 = 0 from rfl) layerLine_deriv
  exact hd.unique ((derivFst (red.layer.branchSlope red.graph)).congr_of_eventuallyEq red.matching)

theorem logEps : partialEps (logPair K branch rate) 0 = partialEps (detLog K branch) 0 - cf.β := by
  have hw : HasDerivAt (fun eps => lambda3 rate (0, eps)) cf.β 0 := by
    have hr : HasDerivAt (fun eps => rate (0, eps)) (fderiv ℝ rate 0 (0, 1)) 0 :=
      red.weak.smooth.along rfl ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' 0))
    have hv := ((hasDerivAt_id' 0).mul hr).const_add 1
    simpa only [one_mul, zero_mul, add_zero, show rate (0, 0) = cf.β from red.initial] using! hv
  have hl := hw.log (by simp [lambda3, weakValue])
  have he : lambda3 rate (0, 0) = 1 := by simp [lambda3, weakValue]
  rw [he, div_one] at hl
  exact red.smoothLog.slice.unique (red.smoothS.slice.sub hl)

/-- The unique product-one locus, before deciding whether its two multipliers are nonreal. -/
theorem critical : ∃ crit, Critical (logPair K branch rate) crit :=
  critical_exists red.smoothLog red.logZero (by rw [red.logMu]; exact red.layer.simple.2)

theorem shift (hc : Critical (logPair K branch rate) crit) :
    (fun eps => crit eps - (cf.β - partialEps (detLog K branch) 0) / cf.rho * eps)
      =O[𝓝 (0 : ℝ)] fun eps => eps ^ 2 := by
  have hd := hc.slope red.smoothLog (by rw [red.logMu]; exact red.layer.simple.2)
  rw [red.logMu, red.logEps, neg_sub] at hd
  simpa only [hc.initial, sub_zero] using quadratic_error hc.smooth hd

theorem unitUnique (hc : Critical (logPair K branch rate) crit) :
    ∀ᶠ par in 𝓝 (0 : Params), modulusSq K branch rate par = 1 ↔ crit par.2 = par.1 := by
  filter_upwards [red.unitIff, hc.unique] with par hu hz
  exact hu.symm.trans hz

theorem onCritical (hc : Critical (logPair K branch rate) crit) :
    ∀ᶠ eps in 𝓝 (0 : ℝ), sumAt K branch rate (curve crit eps) = -prodAt K branch rate (curve crit eps) := by
  filter_upwards [hc.near.eventually red.unitIff, hc.solves] with eps hi hz
  have he := hi.mp hz
  unfold modulusSq at he
  linarith

theorem productExpansion (hc : Critical (logPair K branch rate) crit) :
    (fun eps => prodAt K branch rate (curve crit eps) - cf.a * eps) =O[𝓝 (0 : ℝ)] fun eps => eps ^ 2 := by
  have he := hc.error red.smoothCoef
  rw [red.coefZero] at he
  have hb := (isBigO_refl (fun eps : ℝ => eps) (𝓝 0)).mul he
  exact hb.congr (fun _ => by simp only [prodAt, curve, mul_sub]; ring) (fun _ => by ring)

theorem weakExpansion (hc : Critical (logPair K branch rate) crit) :
    (fun eps => lambda3 rate (curve crit eps) - (1 + cf.β * eps)) =O[𝓝 (0 : ℝ)] fun eps => eps ^ 2 := by
  have he := hc.error (gn := rate) red.weak.smooth
  rw [red.initial] at he
  have hb := (isBigO_refl (fun eps : ℝ => eps) (𝓝 0)).mul he
  exact hb.congr (fun _ => by simp only [lambda3, weakValue, curve]; ring) (fun _ => by ring)

theorem slopeExpansion (hc : Critical (logPair K branch rate) crit) :
    (fun eps => partialMu (logPair K branch rate) (curve crit eps) - cf.rho)
      =O[𝓝 (0 : ℝ)] fun eps => eps := by
  have hs : SmoothNear (partialMu (logPair K branch rate)) 0 :=
    red.smoothLog.derivative.mono fun _ hp => hp.clm_apply contDiffAt_const
  simpa only [red.logMu] using hc.error hs

end Reduction
end ToralFSN
