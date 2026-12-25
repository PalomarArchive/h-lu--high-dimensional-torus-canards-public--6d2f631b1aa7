module

public import ToralFSN.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Filter Topology Asymptotics Polynomial
open scoped ComplexConjugate ContDiff
namespace ToralFSN

def spectrumPoly (K : Params × Sect → Sect) (branch : Params → Sect) (par : Params) : ℂ[X] :=
  (jacobian K branch par).charpoly.map Complex.ofRealHom

def split (poly : ℂ[X]) (weak left right : ℂ) : Prop :=
  poly = (X - C weak) * (X - C left) * (X - C right)

def upperRoot (sum prod : ℝ) : ℂ :=
  ((1 + sum / 2 : ℝ) : ℂ) + ((Real.sqrt (4 * prod - sum ^ 2) / 2 : ℝ) : ℂ) * Complex.I

def unitPair (poly : ℂ[X]) : Prop := ∃ val : ℂ, 0 < val.im ∧ ‖val‖ = 1 ∧ poly.IsRoot val

theorem split.roots {poly : ℂ[X]} {weak left right val : ℂ} (hs : split poly weak left right) :
    poly.IsRoot val ↔ val = weak ∨ val = left ∨ val = right := by
  rw [hs]; simp [Polynomial.IsRoot, sub_eq_zero, or_assoc]

theorem splitOfSum {poly : ℂ[X]} {weak left right : ℂ} {sum prod : ℝ}
    (hp : ∀ val : ℂ, poly.eval val = (val - weak) * ((val - 1) ^ 2 - sum * (val - 1) + prod))
    (hs : left + right = ((2 + sum : ℝ) : ℂ)) (hm : left * right = ((1 + sum + prod : ℝ) : ℂ)) :
    split poly weak left right := by
  apply Polynomial.funext
  intro val
  simp only [hp, eval_mul, eval_sub, eval_X, eval_C]
  push_cast at hs hm
  linear_combination (val - weak) * val * hs - (val - weak) * hm

theorem realSplit {poly : ℂ[X]} {weak sum prod : ℝ}
    (hp : ∀ val : ℂ, poly.eval val = (val - weak) * ((val - 1) ^ 2 - sum * (val - 1) + prod))
    (hn : prod < 0) : ∃ left right : ℝ, left < 1 ∧ 1 < right ∧ split poly weak left right := by
  let rad := Real.sqrt (sum ^ 2 - 4 * prod)
  have hs : rad ^ 2 = sum ^ 2 - 4 * prod := Real.sq_sqrt (by nlinarith [sq_nonneg sum])
  have hr : 0 ≤ rad := Real.sqrt_nonneg _
  have hb : |sum| < rad := by nlinarith [sq_abs sum, abs_nonneg sum]
  refine ⟨1 + (sum - rad) / 2, 1 + (sum + rad) / 2, by linarith [(abs_lt.mp hb).2],
    by linarith [(abs_lt.mp hb).1], splitOfSum hp ?_ ?_⟩
  · norm_cast; ring
  · norm_cast; nlinarith

theorem upperRe (sum prod : ℝ) : (upperRoot sum prod).re = 1 + sum / 2 := by
  simp [upperRoot]

theorem upperIm (sum prod : ℝ) : (upperRoot sum prod).im = Real.sqrt (4 * prod - sum ^ 2) / 2 := by
  simp [upperRoot]

theorem upperPositive {sum prod : ℝ} (hd : sum ^ 2 - 4 * prod < 0) : 0 < (upperRoot sum prod).im := by
  rw [upperIm]; exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)

theorem upperNorm {sum prod : ℝ} (hd : sum ^ 2 - 4 * prod < 0) :
    ‖upperRoot sum prod‖ ^ 2 = 1 + sum + prod := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, upperRe, upperIm]
  have hh := Real.sq_sqrt (show 0 ≤ 4 * prod - sum ^ 2 from by linarith)
  nlinarith

theorem conjugateSplit {poly : ℂ[X]} {weak sum prod : ℝ}
    (hp : ∀ val : ℂ, poly.eval val = (val - weak) * ((val - 1) ^ 2 - sum * (val - 1) + prod))
    (hd : sum ^ 2 - 4 * prod < 0) : split poly weak (upperRoot sum prod) (conj (upperRoot sum prod)) := by
  apply splitOfSum hp
  · apply Complex.ext <;> simp [upperRe]; ring
  · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, upperNorm hd]

theorem nonrealProduct {poly : ℂ[X]} {weak sum prod : ℝ}
    (hp : ∀ val : ℂ, poly.eval val = (val - weak) * ((val - 1) ^ 2 - sum * (val - 1) + prod))
    {val : ℂ} (hi : 0 < val.im) (hz : poly.IsRoot val) : ‖val‖ ^ 2 = 1 + sum + prod := by
  have hn : val - (weak : ℂ) ≠ 0 := sub_ne_zero.mpr (by
    intro he; rw [he, Complex.ofReal_im] at hi; exact lt_irrefl _ hi)
  have he := (mul_eq_zero.mp ((hp val).symm.trans hz)).resolve_left hn
  have hr := congrArg Complex.re he
  have hm := congrArg Complex.im he
  simp [pow_two] at hr hm
  have hs : 2 * val.re - 2 - sum = 0 := (mul_eq_zero.mp (show (2 * val.re - 2 - sum) * val.im = 0
    from by linarith)).resolve_right hi.ne'
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  linear_combination val.re * hs - hr

def upper (K : Params × Sect → Sect) (branch : Params → Sect) (rate : Params → ℝ) (par : Params) : ℂ :=
  upperRoot (sumAt K branch rate par) (prodAt K branch rate par)

namespace Reduction
variable {K : Params × Sect → Sect} {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect}
  {rate : Params → ℝ} {crit : ℝ → ℝ} (red : Reduction K m cf branch rate)
include red

theorem realMultipliers (ha : cf.a < 0) :
    ∀ᶠ par in 𝓝 (0 : Params), 0 < par.2 → ∃ left right : ℝ, left < 1 ∧ 1 < right ∧
      split (spectrumPoly K branch par) (lambda3 rate par) left right := by
  have hc : ∀ᶠ par in 𝓝 (0 : Params), coef K branch rate par < 0 :=
    red.smoothCoef.atBase.continuousAt.eventually_lt continuousAt_const (red.coefZero.trans_lt ha)
  filter_upwards [red.characteristic, hc] with par hp hn he
  exact realSplit hp (mul_neg_of_pos_of_neg he hn)

theorem negativeDiscr (ha : 0 < cf.a) (hc : Critical (logPair K branch rate) crit) :
    ∀ᶠ eps in 𝓝 (0 : ℝ), 0 < eps → discr K branch rate (curve crit eps) < 0 := by
  have hp : ∀ᶠ par in 𝓝 (0 : Params), 0 < coef K branch rate par :=
    continuousAt_const.eventually_lt red.smoothCoef.atBase.continuousAt (ha.trans_eq red.coefZero.symm)
  have hq : ∀ᶠ par in 𝓝 (0 : Params), prodAt K branch rate par < 4 :=
    red.smoothProd.atBase.continuousAt.eventually_lt continuousAt_const (by simp [prodAt])
  filter_upwards [red.onCritical hc, hc.near.eventually hp, hc.near.eventually hq] with eps hs hpos hlt he
  have hne : 0 < prodAt K branch rate (curve crit eps) := mul_pos he hpos
  rw [discr, hs]; nlinarith

theorem conjugates (ha : 0 < cf.a) (hc : Critical (logPair K branch rate) crit) :
    ∀ᶠ eps in 𝓝 (0 : ℝ), 0 < eps →
      let par := curve crit eps
      let val := upper K branch rate par
      0 < val.im ∧ ‖val‖ = 1 ∧ val ≠ conj val ∧ val ≠ lambda3 rate par ∧
        conj val ≠ lambda3 rate par ∧ split (spectrumPoly K branch par) (lambda3 rate par) val (conj val) := by
  filter_upwards [red.negativeDiscr ha hc, hc.near.eventually red.characteristic,
    hc.near.eventually red.unitIff, hc.solves] with eps hd hp hu hz he
  have hi := upperPositive (hd he)
  have hn := (upperNorm (hd he)).trans (hu.mp hz)
  refine ⟨hi, ?_, ?_, ?_, ?_, conjugateSplit hp (hd he)⟩
  · unfold upper; nlinarith [norm_nonneg (upperRoot (sumAt K branch rate (curve crit eps))
      (prodAt K branch rate (curve crit eps)))]
  · intro heq; have hm := congrArg Complex.im heq; rw [Complex.conj_im] at hm; unfold upper at hm; linarith
  · intro heq; have hm := congrArg Complex.im heq; rw [Complex.ofReal_im] at hm; unfold upper at hm; linarith
  · intro heq; have hm := congrArg Complex.im heq; rw [Complex.conj_im, Complex.ofReal_im] at hm
    unfold upper at hm; linarith

theorem pairIff (ha : 0 < cf.a) (hc : Critical (logPair K branch rate) crit) :
    ∀ᶠ par in 𝓝 (0 : Params), 0 < par.2 → (unitPair (spectrumPoly K branch par) ↔ crit par.2 = par.1) := by
  filter_upwards [red.characteristic, red.unitUnique hc,
    (continuous_snd.tendsto (0 : Params)).eventually (red.conjugates ha hc)] with par hp hu hcj he
  constructor
  · rintro ⟨val, hi, hn, hz⟩
    apply hu.mp
    have hmod : ‖val‖ ^ 2 = modulusSq K branch rate par := nonrealProduct hp hi hz
    rw [← hmod, hn, one_pow]
  · intro heq
    have hr : curve crit par.2 = par := Prod.ext heq rfl
    have hh := hcj he
    rw [hr] at hh
    exact ⟨_, hh.1, hh.2.1, hh.2.2.2.2.2.roots.mpr (.inr (.inl rfl))⟩

end Reduction
end ToralFSN
