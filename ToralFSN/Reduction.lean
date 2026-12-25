module

public import ToralFSN.Characteristic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace ToralFSN

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem SmoothNear.congr {fn gn : E → V} {base : E} (hs : SmoothNear fn base)
    (he : gn =ᶠ[𝓝 base] fn) : SmoothNear gn base := by
  filter_upwards [hs, he.eventually.eventually_nhds] with pt hpt hnb
  exact hpt.congr_of_eventuallyEq hnb

theorem SmoothNear.log {fn : E → ℝ} {base : E} (hs : SmoothNear fn base) (hn : fn base ≠ 0) :
    SmoothNear (fun pt => Real.log (fn pt)) base := by
  filter_upwards [hs, hs.atBase.continuousAt.eventually_ne hn] with pt hp hne
  exact hp.log hne

def lambda3 (rate : Params → ℝ) (par : Params) : ℝ := weakValue par.2 (rate par)

def sumAt (K : Params × Sect → Sect) (branch : Params → Sect) (rate : Params → ℝ) (par : Params) : ℝ :=
  sigma (divided K branch par) par.2 (rate par)

def coef (K : Params × Sect → Sect) (branch : Params → Sect) (rate : Params → ℝ) (par : Params) : ℝ :=
  quotient (divided K branch par) (rate par)

def prodAt (K : Params × Sect → Sect) (branch : Params → Sect) (rate : Params → ℝ) (par : Params) : ℝ :=
  par.2 * coef K branch rate par

def modulusSq (K : Params × Sect → Sect) (branch : Params → Sect) (rate : Params → ℝ) (par : Params) : ℝ :=
  1 + sumAt K branch rate par + prodAt K branch rate par

def discr (K : Params × Sect → Sect) (branch : Params → Sect) (rate : Params → ℝ) (par : Params) : ℝ :=
  sumAt K branch rate par ^ 2 - 4 * prodAt K branch rate par

/-- Logarithm of the product of the two remaining multipliers, as in §4.4. -/
def logPair (K : Params × Sect → Sect) (branch : Params → Sect) (rate : Params → ℝ) (par : Params) : ℝ :=
  detLog K branch par - Real.log (lambda3 rate par)

structure Reduction (K : Params × Sect → Sect) (m : Sect → ℝ) (cf : Coeff)
    (branch : Params → Sect) (rate : Params → ℝ) : Prop where
  layer : Layer K m cf
  graph : ZeroGraph K 0 branch
  weak : ZeroGraph (pencil K branch) (0, cf.β) rate

variable {K : Params × Sect → Sect} {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ}

theorem Layer.reduce (lay : Layer K m cf) (hg : ZeroGraph K 0 branch) :
    ∃ rate, Reduction K m cf branch rate := by
  obtain ⟨rate, hr⟩ := lay.jet.weakBranch hg
  exact ⟨rate, lay, hg, hr⟩

namespace Reduction

variable (red : Reduction K m cf branch rate)
include red

theorem initial : rate 0 = cf.β := red.weak.initial

theorem nonzero : ∀ᶠ par in 𝓝 (0 : Params), rate par ≠ 0 :=
  red.weak.smooth.atBase.continuousAt.eventually_ne (red.initial ▸ Coeff.weak red.layer.simple : rate 0 ≠ 0)

theorem smoothSum : SmoothNear (sumAt K branch rate) 0 := by
  filter_upwards [smoothDivided red.layer.smooth red.graph, red.weak.smooth] with par hd hr
  unfold sumAt sigma
  fun_prop

theorem smoothCoef : SmoothNear (coef K branch rate) 0 := by
  filter_upwards [smoothDet (smoothDivided red.layer.smooth red.graph), red.weak.smooth, red.nonzero]
    with par hd hr hn
  exact hd.div hr hn

theorem smoothProd : SmoothNear (prodAt K branch rate) 0 :=
  red.smoothCoef.mono fun _ hp => contDiffAt_snd.mul hp

theorem smoothModulus : SmoothNear (modulusSq K branch rate) 0 := by
  filter_upwards [red.smoothSum, red.smoothProd] with par hs hp
  exact (contDiffAt_const.add hs).add hp

theorem smoothDiscr : SmoothNear (discr K branch rate) 0 := by
  filter_upwards [red.smoothSum, red.smoothProd] with par hs hp
  exact (hs.pow 2).sub (contDiffAt_const.mul hp)

theorem smoothWeak : SmoothNear (lambda3 rate) 0 :=
  red.weak.smooth.mono fun _ hp => contDiffAt_const.add (contDiffAt_snd.mul hp)

theorem sumZero : sumAt K branch rate 0 = 0 := by
  simp [sumAt, sigma, red.layer.jet.dividedZero red.graph]

theorem coefZero : coef K branch rate 0 = cf.a := by
  rw [coef, quotient, red.initial, red.layer.jet.detZero red.graph, mul_div_cancel_right₀ _ red.layer.jet.weak]

theorem modZero : modulusSq K branch rate 0 = 1 := by
  simp [modulusSq, red.sumZero, prodAt]

theorem positive : ∀ᶠ par in 𝓝 (0 : Params), 0 < lambda3 rate par ∧ 0 < modulusSq K branch rate par :=
  (continuousAt_const.eventually_lt red.smoothWeak.atBase.continuousAt (by simp [lambda3, weakValue])).and
    (continuousAt_const.eventually_lt red.smoothModulus.atBase.continuousAt (by rw [red.modZero]; norm_num))

theorem characteristic : ∀ᶠ par in 𝓝 (0 : Params), ∀ val : ℂ,
    ((jacobian K branch par).charpoly.map Complex.ofRealHom).eval val =
      (val - lambda3 rate par) * ((val - 1) ^ 2 - sumAt K branch rate par * (val - 1) + prodAt K branch rate par) := by
  filter_upwards [jacobianNear red.layer.smooth red.graph, red.weak.solves, red.nonzero]
    with par hj hz hn val
  rw [hj]; exact factorComplex hn hz val

theorem detProduct : ∀ᶠ par in 𝓝 (0 : Params),
    (jacobian K branch par).det = lambda3 rate par * modulusSq K branch rate par := by
  filter_upwards [jacobianNear red.layer.smooth red.graph, red.weak.solves, red.nonzero]
    with par hj hz hn
  rw [hj]; exact determinantProduct hn hz

theorem logEq : logPair K branch rate =ᶠ[𝓝 0] fun par => Real.log (modulusSq K branch rate par) := by
  filter_upwards [red.positive, red.detProduct] with par hp hd
  simp only [logPair, detLog, hd, Real.log_mul hp.1.ne' hp.2.ne', add_sub_cancel_left]

theorem smoothLog : SmoothNear (logPair K branch rate) 0 :=
  (red.smoothModulus.log (by rw [red.modZero]; norm_num)).congr red.logEq

theorem smoothS : SmoothNear (detLog K branch) 0 := by
  have hd : SmoothNear (fun par => (jacobian K branch par).det) 0 := by
    apply SmoothNear.congr (fn := fun par => lambda3 rate par * modulusSq K branch rate par) _ red.detProduct
    filter_upwards [red.smoothWeak, red.smoothModulus] with par hw hm
    exact hw.mul hm
  exact hd.log (by rw [red.detProduct.self_of_nhds, red.modZero]; simp [lambda3, weakValue])

theorem matching : (fun μ => logPair K branch rate (μ, 0)) =ᶠ[𝓝 0] fun μ => (branch (μ, 0)).1 := by
  filter_upwards [layerLine_deriv.continuousAt.eventually red.logEq.eventually,
    red.layer.branchMultiplier red.graph] with μ he hm
  change logPair K branch rate (μ, 0) = Real.log (modulusSq K branch rate (μ, 0)) at he
  rw [he]; simp [modulusSq, sumAt, sigma, prodAt, divided, place, hm]

theorem logZero : logPair K branch rate 0 = 0 := by
  rw [red.logEq.eq_of_nhds, red.modZero, Real.log_one]

theorem unitIff : ∀ᶠ par in 𝓝 (0 : Params),
    logPair K branch rate par = 0 ↔ modulusSq K branch rate par = 1 := by
  filter_upwards [red.positive, red.logEq.eventually] with par hp he
  rw [he, Real.log_eq_zero]
  exact ⟨fun ho => (ho.resolve_left hp.2.ne').resolve_right (by linarith [hp.2]), fun h => .inr (.inl h)⟩

end Reduction
end ToralFSN
