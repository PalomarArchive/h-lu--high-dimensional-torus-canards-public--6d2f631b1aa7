module

public import ToralFSN.OrbitBound
public import ToralFSN.Angle
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff ComplexConjugate
namespace ToralFSN

variable {K : Input → Sect} {branch : Params → Sect} {rate : Params → ℝ} {cf : Coeff}
  {m : Sect → ℝ}

theorem Reduction.weakRoot (red : Reduction K m cf branch rate) :
    ∀ᶠ par in 𝓝 (0 : Params), (spectrumPoly K branch par).IsRoot (lambda3 rate par : ℂ) := by
  filter_upwards [red.characteristic] with par hp
  rw [Polynomial.IsRoot.def, spectrumPoly, hp, sub_self, zero_mul]

/-- Even a continuous complex extension of the displacement quotient must select this root. -/
theorem Reduction.weakUnique (red : Reduction K m cf branch rate)
    (other : Params → ℂ) (hc : ContinuousAt other 0) :
    ∀ᶠ par in 𝓝 (0 : Params), par.2 ≠ 0 →
      (spectrumPoly K branch par).IsRoot (1 + par.2 * other par) → other par = rate par := by
  let residual := fun par : Params =>
    (par.2 : ℂ) * other par ^ 2 - sumAt K branch rate par * other par + coef K branch rate par
  have hr : ContinuousAt residual 0 := by
    have hs := red.smoothSum.atBase.continuousAt
    have hk := red.smoothCoef.atBase.continuousAt
    unfold residual; fun_prop
  have hn : residual 0 ≠ 0 := by simp [residual, red.sumZero, red.coefZero, red.layer.jet.fast]
  filter_upwards [hr.eventually_ne hn, red.characteristic] with par hp hh he hz
  rw [Polynomial.IsRoot.def, spectrumPoly, hh] at hz
  have hfac : (1 + (par.2 : ℂ) * other par - 1) ^ 2 -
      sumAt K branch rate par * (1 + (par.2 : ℂ) * other par - 1) + prodAt K branch rate par =
      par.2 * residual par := by
    unfold prodAt residual; push_cast; ring
  rw [hfac] at hz
  have hne : (par.2 : ℂ) ≠ 0 := by exact_mod_cast he
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (mul_ne_zero hne hp))
  unfold lambda3 weakValue at heq
  push_cast at heq
  exact mul_left_cancel₀ hne (add_left_cancel heq)

variable {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}

/-- All the spectral and orbit bounds in Theorem 2.2 up to, but not including, (2.13). -/
structure Oscillatory (ret : Return cyc chart) (cf : Coeff) (branch : Params → Sect)
    (rate : Params → ℝ) (crit : ℝ → ℝ) : Prop where
  continuation : Continuation ret cf branch
  smoothWeak : SmoothNear rate 0
  weak : ∀ᶠ par in 𝓝 (0 : Params), (spectrumPoly ret.K branch par).IsRoot (lambda3 rate par : ℂ)
  distinguished : ∀ other : Params → ℂ, ContinuousAt other 0 → ∀ᶠ par in 𝓝 (0 : Params), par.2 ≠ 0 →
    (spectrumPoly ret.K branch par).IsRoot (1 + par.2 * other par) → other par = rate par
  smoothCritical : SmoothNear crit 0
  unique : ∀ᶠ par in 𝓝 (0 : Params), 0 < par.2 → (unitPair (spectrumPoly ret.K branch par) ↔ crit par.2 = par.1)
  shift : (fun eps => crit eps - (cf.β - partialEps (detLog ret.K branch) 0) / cf.rho * eps)
    =O[𝓝 (0 : ℝ)] fun eps => eps ^ 2
  orbitError : ∃ cost : ℝ, 0 < cost ∧ ∀ᶠ eps in 𝓝 (0 : ℝ), ∀ phase ∈ Icc (0 : ℝ) 1,
    dist (turnAt ret branch crit (eps, phase)) (cyc.ref (phase * cyc.period)) ≤ cost * |eps|
  periodError : (fun eps => periodAt ret branch crit eps - cyc.period) =O[𝓝 (0 : ℝ)] fun eps => eps
  pair : ∀ᶠ eps in 𝓝 (0 : ℝ), 0 < eps →
    let par := curve crit eps
    let val := upper ret.K branch rate par
    0 < val.im ∧ ‖val‖ = 1 ∧ val ≠ conj val ∧ val ≠ lambda3 rate par ∧ conj val ≠ lambda3 rate par ∧
      split (spectrumPoly ret.K branch par) (lambda3 rate par) val (conj val)
  angle : (fun eps => (upper ret.K branch rate (curve crit eps)).arg - Real.sqrt (cf.a * eps))
    =O[𝓝[>] (0 : ℝ)] fun eps => eps ^ (3 / 2 : ℝ)
  third : (fun eps => lambda3 rate (curve crit eps) - (1 + cf.β * eps)) =O[𝓝 (0 : ℝ)] fun eps => eps ^ 2
  transverse : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
    let slope := partialMu (logPair ret.K branch rate) (curve crit eps) / 2
    slope ≠ 0 ∧ HasDerivAt (fun μ => Real.log ‖upper ret.K branch rate (μ, eps)‖) slope (crit eps)
  speed : (fun eps => deriv (fun μ => Real.log ‖upper ret.K branch rate (μ, eps)‖) (crit eps) - cf.rho / 2)
    =O[𝓝[>] (0 : ℝ)] fun eps => eps

theorem SimpleII.oscillatory (hyp : SimpleII cyc chart raw m cf) (ha : 0 < cf.a) :
    ∃ (ret : Return cyc chart) (branch : Params → Sect) (rate : Params → ℝ) (crit : ℝ → ℝ),
      Reduction ret.K m cf branch rate ∧
      Critical (logPair ret.K branch rate) crit ∧ Oscillatory ret cf branch rate crit := by
  obtain ⟨ret, branch, hg, hcont⟩ := hyp.continuation
  obtain ⟨rate, red⟩ := (hyp.matching ret).reduce hg
  obtain ⟨crit, hc⟩ := red.critical
  exact ⟨ret, branch, rate, crit, red, hc, hcont, red.weak.smooth, red.weakRoot, red.weakUnique,
    hc.smooth, red.pairIff ha hc, red.shift hc, ret.orbitError hg hc, ret.periodError hg hc,
    red.conjugates ha hc, red.angle ha hc, red.weakExpansion hc, red.transverse ha hc, red.speed ha hc⟩

end ToralFSN
