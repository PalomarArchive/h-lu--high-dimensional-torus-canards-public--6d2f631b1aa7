module

public import ToralFSN.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open Set Filter Topology Asymptotics Real
open scoped ContDiff
namespace ToralFSN

theorem angleChord {val : ℂ} {distSq : ℝ} (hi : 0 < val.im) (hn : ‖val‖ = 1)
    (hr : val.re = 1 - distSq / 2) :
    |val.arg - √distSq| ≤ (π / 4) ^ 3 / 3 * (√distSq) ^ 3 := by
  have hne : val ≠ 0 := by intro hz; simp [hz] at hi
  let half := val.arg / 2
  have h0 : 0 ≤ half := div_nonneg (Complex.arg_nonneg_iff.mpr hi.le) (by norm_num)
  have hmax : half ≤ π / 2 := div_le_div_of_nonneg_right (Complex.arg_le_pi _) (by norm_num)
  have hcos := Real.cos_two_mul' half
  rw [show 2 * half = val.arg by unfold half; ring, Complex.cos_arg hne, hn, div_one, hr] at hcos
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hsq : distSq = (2 * sin half) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq half]
  have hsqrt : √distSq = 2 * sin half := by rw [hsq, Real.sqrt_sq (by positivity)]
  have hhalf : half ≤ π / 4 * √distSq := by
    have hm := Real.mul_le_sin h0 hmax
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hm
    rw [hsqrt]; linarith
  have he := Real.abs_sub_sin_le half
  rw [abs_of_nonneg h0] at he
  have hpow := pow_le_pow_left₀ h0 hhalf 3
  rw [mul_pow] at hpow
  rw [show val.arg - √distSq = 2 * (half - sin half) by rw [hsqrt]; unfold half; ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem threeHalves {eps : ℝ} (he : 0 < eps) : eps ^ (3 / 2 : ℝ) = √eps * eps := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one he.ne', Real.sqrt_eq_rpow]

theorem angleExpansion {val : ℝ → ℂ} {coeff : ℝ → ℝ} {fast : ℝ} (ha : 0 < fast)
    (hs : SmoothNear coeff 0) (h0 : coeff 0 = fast)
    (hm : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      0 < (val eps).im ∧ ‖val eps‖ = 1 ∧ (val eps).re = 1 - eps * coeff eps / 2) :
    (fun eps => (val eps).arg - √(fast * eps)) =O[𝓝[>] (0 : ℝ)] fun eps => eps ^ (3 / 2 : ℝ) := by
  let chord := fun eps => √(eps * coeff eps)
  have hpos : ∀ᶠ eps in 𝓝[>] (0 : ℝ), 0 < eps := eventually_mem_nhdsWithin
  have hdiff := (ContDiffAt.sqrt hs.atBase (h0.trans_ne ha.ne')).differentiableAt (by simp)
  have hcost : ∀ᶠ eps in 𝓝 (0 : ℝ), √(coeff eps) < √fast + 1 :=
    hdiff.continuousAt.eventually_lt continuousAt_const (by simp [h0])
  have hchord : chord =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
    apply IsBigO.of_bound (√fast + 1)
    filter_upwards [hpos, hcost.filter_mono nhdsWithin_le_nhds] with eps he hc
    simp only [chord, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul he.le]
    rw [abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hc.le (Real.sqrt_nonneg _)
  have hres : (fun eps => (val eps).arg - chord eps) =O[𝓝[>] (0 : ℝ)] fun eps => chord eps ^ 3 := by
    apply IsBigO.of_bound ((π / 4) ^ 3 / 3)
    filter_upwards [hm] with eps hp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by unfold chord; positivity : 0 ≤ chord eps ^ 3)]
    exact angleChord hp.1 hp.2.1 hp.2.2
  have harg := (hres.trans (hchord.pow 3)).congr' (EventuallyEq.refl _ _)
    (g₂ := fun eps => eps ^ (3 / 2 : ℝ)) (by
      filter_upwards [hpos] with eps he
      rw [threeHalves he, pow_succ, Real.sq_sqrt he.le, mul_comm])
  have hlin := (linear_error hdiff).mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hsecond : (fun eps => chord eps - √(fast * eps)) =O[𝓝[>] (0 : ℝ)] fun eps => eps ^ (3 / 2 : ℝ) := by
    apply ((isBigO_refl Real.sqrt (𝓝[>] 0)).mul hlin).congr'
    · filter_upwards [hpos] with eps he
      rw [h0, mul_sub, show chord eps = √eps * √(coeff eps) from Real.sqrt_mul he.le _,
        mul_comm fast, Real.sqrt_mul he.le]
    · filter_upwards [hpos] with eps he; rw [threeHalves he]
  exact (harg.add hsecond).congr (fun _ => by ring) (fun _ => rfl)

namespace Reduction
variable {K : Params × Sect → Sect} {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect}
  {rate : Params → ℝ} {crit : ℝ → ℝ} (red : Reduction K m cf branch rate)
include red

theorem angle (ha : 0 < cf.a) (hc : Critical (logPair K branch rate) crit) :
    (fun eps => (upper K branch rate (curve crit eps)).arg - √(cf.a * eps))
      =O[𝓝[>] (0 : ℝ)] fun eps => eps ^ (3 / 2 : ℝ) := by
  apply angleExpansion (val := fun eps => upper K branch rate (curve crit eps)) ha
    (hc.onCurve red.smoothCoef) (by rw [hc.origin, red.coefZero])
  filter_upwards [eventually_mem_nhdsWithin, (red.conjugates ha hc).filter_mono nhdsWithin_le_nhds,
    (red.onCritical hc).filter_mono nhdsWithin_le_nhds] with eps he hp hs
  refine ⟨(hp he).1, (hp he).2.1, ?_⟩
  rw [upper, upperRe, hs, prodAt]; simp [curve, sub_eq_add_neg, neg_div]

theorem derivativeModulus : ∀ᶠ par in 𝓝 (0 : Params), discr K branch rate par < 0 →
    HasDerivAt (fun μ => Real.log ‖upper K branch rate (μ, par.2)‖)
      (partialMu (logPair K branch rate) par / 2) par.1 := by
  filter_upwards [red.smoothLog, red.smoothDiscr, red.logEq.eventually.eventually_nhds] with par hp hd he hn
  have ht : Tendsto (fun μ => (μ, par.2)) (𝓝 par.1) (𝓝 par) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have hl : HasDerivAt (fun μ => logPair K branch rate (μ, par.2)) (partialMu (logPair K branch rate) par) par.1 := by
    have hd' : HasFDerivAt (logPair K branch rate) (fderiv ℝ (logPair K branch rate) par) (par.1, par.2) :=
      (hp.differentiableAt (by simp)).hasFDerivAt
    exact hd'.comp_hasDerivAt par.1 ((hasDerivAt_id' par.1).prodMk (hasDerivAt_const par.1 par.2))
  apply (hl.div_const 2).congr_of_eventuallyEq
  filter_upwards [ht.eventually he, ht.eventually (hd.continuousAt.eventually_lt continuousAt_const hn)]
    with μ heq hdisc
  have hnorm : ‖upper K branch rate (μ, par.2)‖ ^ 2 = modulusSq K branch rate (μ, par.2) := upperNorm hdisc
  rw [heq, ← hnorm, Real.log_pow]; norm_num

theorem transverse (ha : 0 < cf.a) (hc : Critical (logPair K branch rate) crit) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      let slope := partialMu (logPair K branch rate) (curve crit eps) / 2
      slope ≠ 0 ∧ HasDerivAt (fun μ => Real.log ‖upper K branch rate (μ, eps)‖) slope (crit eps) := by
  have hh : ContinuousAt (partialMu (logPair K branch rate)) 0 :=
    (red.smoothLog.derivative.atBase.clm_apply contDiffAt_const).continuousAt
  have hn := hh.eventually_ne (show partialMu (logPair K branch rate) 0 ≠ 0 from red.logMu.trans_ne red.layer.simple.2)
  filter_upwards [eventually_mem_nhdsWithin, (hc.near.eventually hn).filter_mono nhdsWithin_le_nhds,
    (hc.near.eventually red.derivativeModulus).filter_mono nhdsWithin_le_nhds,
    (red.negativeDiscr ha hc).filter_mono nhdsWithin_le_nhds] with eps he hne hd hneg
  exact ⟨div_ne_zero hne (by norm_num), hd (hneg he)⟩

theorem speed (ha : 0 < cf.a) (hc : Critical (logPair K branch rate) crit) :
    (fun eps => deriv (fun μ => Real.log ‖upper K branch rate (μ, eps)‖) (crit eps) - cf.rho / 2)
      =O[𝓝[>] (0 : ℝ)] fun eps => eps := by
  apply (((red.slopeExpansion hc).const_mul_left (1 / 2 : ℝ)).mono nhdsWithin_le_nhds).congr'
  · filter_upwards [red.transverse ha hc] with eps hp
    rw [hp.2.deriv]; ring
  · exact EventuallyEq.refl _ _

end Reduction
end ToralFSN
