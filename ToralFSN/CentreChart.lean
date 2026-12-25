module

public import ToralFSN.Bounds
public import ToralFSN.Pencil
public import ToralFSN.Expansion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics MeasureTheory Real
open scoped ContDiff
namespace ToralFSN

set_option linter.unusedSectionVars false

/-- Exact first integral (5.5) of the planar centre `R' = Y + R^2/2, Y' = -a R`. -/
def firstInt (a R Y : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (Real.exp (Y / a) * (R ^ 2 + 2 * Y - 2 * a) + 2 * a)

/-- Auxiliary smooth positive factor `psiFun s = 2 ∫₀¹ t exp(t s) dt`, satisfying
    `s^2 * psiFun s = 2 * (exp s * (s - 1) + 1)`. -/
def psiFun (s : ℝ) : ℝ := 2 * ∫ t in (0 : ℝ)..1, t * Real.exp (t * s)

theorem psiFun_smooth : ContDiff ℝ ∞ psiFun := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2 * Real.exp (p.2 * p.1)) := by fun_prop
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => ∫ t in (0 : ℝ)..1, t * Real.exp (t * s)) :=
    hF.parametric_intervalIntegral
  exact contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun s =>
    contDiffAt_infty.mpr fun n => (hi.contDiffAt (x := s)).of_le (by exact_mod_cast le_top))

theorem psiFun_pos (s : ℝ) : 0 < psiFun s := by
  unfold psiFun
  have hpos : 0 < ∫ t in (0 : ℝ)..1, t * Real.exp (t * s) := by
    apply intervalIntegral.integral_pos zero_lt_one
    · exact (continuous_id.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))).continuousOn
    · intro t ht; exact mul_nonneg ht.1.le (Real.exp_pos _).le
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [Real.exp_pos]⟩
  linarith

theorem psiFun_zero : psiFun 0 = 1 := by
  unfold psiFun
  have h : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
    rw [integral_id]; norm_num
  simp [h]

theorem psiFun_deriv_zero : HasDerivAt psiFun (2 / 3 : ℝ) 0 := by
  have hF : ContDiffOn ℝ 1 (Function.uncurry fun s t : ℝ => t * Real.exp (t * s))
      (univ ×ˢ Set.uIcc (0 : ℝ) 1) := by
    change ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.2 * Real.exp (p.2 * p.1)) _
    fun_prop
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (x₀ := (0 : ℝ)) (u := univ) univ_mem (a := 0) (b := 1) hF
  have h1 := hd.hasDerivAt
  have heq : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun s => t * Real.exp (t * s)) 0) 1 =
      ∫ t in (0 : ℝ)..1, t ^ 2 := by
    have hcomm : (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        (∫ t in (0 : ℝ)..1, fderiv ℝ (fun s => t * Real.exp (t * s)) 0) =
        ∫ t in (0 : ℝ)..1, fderiv ℝ (fun s => t * Real.exp (t * s)) 0 1 := by
      refine ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm ?_).symm
      apply ContinuousOn.intervalIntegrable
      intro t _
      have hfd : fderiv ℝ (fun s : ℝ => t * Real.exp (t * s)) 0 =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (t ^ 2) := by
        have hder : HasDerivAt (fun s : ℝ => t * Real.exp (t * s)) (t ^ 2) 0 := by
          have := ((hasDerivAt_id' (0 : ℝ)).const_mul t).exp.const_mul t
          convert this using 1; simp [pow_two]
        exact hder.hasFDerivAt.fderiv
      have hc : Continuous (fun t : ℝ => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (t ^ 2)) := by
        fun_prop
      exact (hc.congr fun t' => by
        have hder : HasDerivAt (fun s : ℝ => t' * Real.exp (t' * s)) (t' ^ 2) 0 := by
          have := ((hasDerivAt_id' (0 : ℝ)).const_mul t').exp.const_mul t'
          convert this using 1; simp [pow_two]
        exact hder.hasFDerivAt.fderiv.symm).continuousAt.continuousWithinAt
    have hcomm' := hcomm
    dsimp only [ContinuousLinearMap.apply_apply] at hcomm'
    rw [hcomm']
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hder : HasDerivAt (fun s : ℝ => t * Real.exp (t * s)) (t ^ 2) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).const_mul t).exp.const_mul t
      convert this using 1; simp [pow_two]
    exact hder.hasFDerivAt.fderiv ▸ by simp
  rw [heq] at h1
  have hint : ∫ t in (0 : ℝ)..1, t ^ 2 = (1 / 3 : ℝ) := by
    rw [integral_pow]; norm_num
  rw [hint] at h1
  have h2 := h1.const_mul (2 : ℝ)
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [psiFun])).congr_deriv ?_
  norm_num

theorem psiFun_identity (s : ℝ) : s ^ 2 * psiFun s = 2 * (Real.exp s * (s - 1) + 1) := by
  by_cases hs : s = 0
  · subst hs; simp
  · unfold psiFun
    have hanti : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Real.exp (t * s) * (t / s - 1 / s ^ 2))
          (t * Real.exp (t * s)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (t * s)) (s * Real.exp (t * s)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).mul_const s).exp
      have h2 : HasDerivAt (fun t : ℝ => t / s - 1 / s ^ 2) (1 / s) t := by
        simpa using ((hasDerivAt_id' t).div_const s).sub_const (1 / s ^ 2)
      convert h1.mul h2 using 1
      field_simp [hs]; ring
    have hcont : ContinuousOn (fun t : ℝ => t * Real.exp (t * s)) (Set.uIcc 0 1) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hcont.intervalIntegrable]
    simp only [one_mul, zero_mul, Real.exp_zero, zero_div, zero_sub]
    field_simp [hs]; ring

/-- Explicit Morse chart `ξ(R, Y)` sending `firstInt a R Y` to `‖ξ‖^2`. -/
def xiOf (a : ℝ) (p : ℝ × ℝ) : ℂ :=
  ⟨(1 / 2 : ℝ) * Real.exp (p.2 / (2 * a)) * p.1,
   -(p.2 / (2 * √a)) * √(psiFun (p.2 / a))⟩

/-- Angular velocity `ν(Y)` of the planar centre in the `ξ`-chart. -/
def nuOf (a Y : ℝ) : ℝ := √a * Real.exp (Y / (2 * a)) / √(psiFun (Y / a))

theorem xiOf_smooth (a : ℝ) : ContDiff ℝ ∞ (xiOf a) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (1 / 2 : ℝ) * Real.exp (p.2 / (2 * a)) * p.1) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => -(p.2 / (2 * √a)) * √(psiFun (p.2 / a))) := by
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    have hp : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => psiFun (q.2 / a)) p :=
      psiFun_smooth.contDiffAt.comp p (contDiffAt_snd.div_const a)
    have hsqrt : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => √(psiFun (q.2 / a))) p := by
      have hpow : ContDiffAt ℝ ∞ (fun x : ℝ => x ^ (1 / 2 : ℝ)) (psiFun (p.2 / a)) :=
        Real.contDiffAt_rpow_const_of_ne (psiFun_pos _).ne'
      have hr : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (psiFun (q.2 / a)) ^ (1 / 2 : ℝ)) p :=
        ContDiffAt.comp (g := fun x : ℝ => x ^ (1 / 2 : ℝ)) (f := fun q : ℝ × ℝ => psiFun (q.2 / a)) p hpow hp
      exact hr.congr_of_eventuallyEq (Eventually.of_forall fun q => Real.sqrt_eq_rpow _)
    exact ((contDiffAt_snd.div_const (2 * √a)).neg).mul hsqrt
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  have hc1 := Complex.ofRealCLM.contDiff.contDiffAt.comp p (h1.contDiffAt (x := p))
  have hc2 := (Complex.ofRealCLM.contDiff.contDiffAt.comp p (h2.contDiffAt (x := p))).mul
    (contDiffAt_const (c := Complex.I))
  refine (hc1.add hc2).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  let a1 : ℝ := (1 / 2 : ℝ) * Real.exp (q.2 / (2 * a)) * q.1
  let a2 : ℝ := -(q.2 / (2 * √a)) * √(psiFun (q.2 / a))
  change (⟨a1, a2⟩ : ℂ) = (a1 : ℂ) + (a2 : ℂ) * Complex.I
  apply Complex.ext <;> simp

theorem xiOf_normSq {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    ‖xiOf a p‖ ^ 2 = firstInt a p.1 p.2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  dsimp only [xiOf, firstInt]
  have hsq1 : Real.exp (p.2 / (2 * a)) ^ 2 = Real.exp (p.2 / a) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsq2 : √(psiFun (p.2 / a)) ^ 2 = psiFun (p.2 / a) := Real.sq_sqrt (psiFun_pos _).le
  have hsa : √a ^ 2 = a := Real.sq_sqrt ha.le
  have hpi := psiFun_identity (p.2 / a)
  have hterm : (p.2 / (2 * √a)) ^ 2 * psiFun (p.2 / a) =
      (1 / 4 : ℝ) * (2 * (Real.exp (p.2 / a) * (p.2 / a - 1) + 1)) * a := by
    rw [← hpi]; field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne']; rw [hsa]; ring
  calc (1 / 2 * Real.exp (p.2 / (2 * a)) * p.1) * (1 / 2 * Real.exp (p.2 / (2 * a)) * p.1) +
        (-(p.2 / (2 * √a)) * √(psiFun (p.2 / a))) * (-(p.2 / (2 * √a)) * √(psiFun (p.2 / a)))
      = (1 / 4 : ℝ) * Real.exp (p.2 / (2 * a)) ^ 2 * p.1 ^ 2 +
          (p.2 / (2 * √a)) ^ 2 * √(psiFun (p.2 / a)) ^ 2 := by ring
    _ = (1 / 4 : ℝ) * Real.exp (p.2 / a) * p.1 ^ 2 + (p.2 / (2 * √a)) ^ 2 * psiFun (p.2 / a) := by
          rw [hsq1, hsq2]
    _ = (1 / 4 : ℝ) * (Real.exp (p.2 / a) * (p.1 ^ 2 + 2 * p.2 - 2 * a) + 2 * a) := by
          rw [hterm]; field_simp [ha.ne']; ring

private lemma hasDerivAt_xiIm {a : ℝ} (ha : 0 < a) (Y : ℝ) :
    HasDerivAt (fun y : ℝ => -(y / (2 * √a)) * √(psiFun (y / a)))
      (-(1 / (2 * √a)) * Real.exp (Y / a) / √(psiFun (Y / a))) Y := by
  let v1 : ℝ → ℝ := fun y => -(y / (2 * √a)) * √(psiFun (y / a))
  have hsa_pos : 0 < √a := Real.sqrt_pos.mpr ha
  have hsq_pos : 0 < √(psiFun (Y / a)) := Real.sqrt_pos.mpr (psiFun_pos _)
  have hsqrt_diff : ∀ y : ℝ, DifferentiableAt ℝ (fun t : ℝ => √(psiFun (t / a))) y := by
    intro y
    have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => psiFun (t / a)) y :=
      psiFun_smooth.contDiffAt.comp y (contDiffAt_id.div_const a)
    have hpow : ContDiffAt ℝ ∞ (fun x : ℝ => x ^ (1 / 2 : ℝ)) (psiFun (y / a)) :=
      Real.contDiffAt_rpow_const_of_ne (psiFun_pos _).ne'
    have hr : ContDiffAt ℝ ∞ (fun t : ℝ => (psiFun (t / a)) ^ (1 / 2 : ℝ)) y :=
      ContDiffAt.comp (g := fun x : ℝ => x ^ (1 / 2 : ℝ)) (f := fun t : ℝ => psiFun (t / a)) y hpow h2
    exact (hr.congr_of_eventuallyEq (Eventually.of_forall fun t => Real.sqrt_eq_rpow _)).differentiableAt (by simp)
  have hv1_diff : DifferentiableAt ℝ v1 Y := by
    have h1 : DifferentiableAt ℝ (fun y : ℝ => -(y / (2 * √a))) Y := by fun_prop
    exact h1.mul (hsqrt_diff Y)
  by_cases hY : Y = 0
  · subst hY
    have h1 : HasDerivAt (fun y : ℝ => -(y / (2 * √a))) (-(1 / (2 * √a))) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).div_const (2 * √a)).neg
      exact this
    have hprod := h1.mul (hsqrt_diff 0).hasDerivAt
    refine hprod.congr_deriv ?_
    simp [psiFun_zero]
  · have hsq_eq : ∀ y : ℝ, v1 y ^ 2 = (a / 2) * (Real.exp (y / a) * (y / a - 1) + 1) := by
      intro y
      have h1 : √(psiFun (y / a)) ^ 2 = psiFun (y / a) := Real.sq_sqrt (psiFun_pos _).le
      have hsa : √a ^ 2 = a := Real.sq_sqrt ha.le
      have hpi := psiFun_identity (y / a)
      dsimp only [v1]
      calc (-(y / (2 * √a)) * √(psiFun (y / a))) ^ 2
          = (y / (2 * √a)) ^ 2 * √(psiFun (y / a)) ^ 2 := by ring
        _ = (y / (2 * √a)) ^ 2 * psiFun (y / a) := by rw [h1]
        _ = (a / 4) * ((y / a) ^ 2 * psiFun (y / a)) := by
            field_simp [ha.ne', hsa_pos.ne']; rw [hsa]; ring
        _ = (a / 4) * (2 * (Real.exp (y / a) * (y / a - 1) + 1)) := by rw [hpi]
        _ = (a / 2) * (Real.exp (y / a) * (y / a - 1) + 1) := by ring
    have hlhs : HasDerivAt (fun y : ℝ => v1 y ^ 2) (2 * v1 Y * deriv v1 Y) Y := by
      have := hv1_diff.hasDerivAt.mul hv1_diff.hasDerivAt
      have h1 : HasDerivAt (fun y : ℝ => v1 y * v1 y) (deriv v1 Y * v1 Y + v1 Y * deriv v1 Y) Y := this
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y => by rw [pow_two])).congr_deriv ?_
      ring
    have hrhs : HasDerivAt (fun y : ℝ => (a / 2) * (Real.exp (y / a) * (y / a - 1) + 1))
        ((1 / 2 : ℝ) * Real.exp (Y / a) * (Y / a)) Y := by
      have hd : HasDerivAt (fun y : ℝ => y / a) (1 / a) Y := (hasDerivAt_id Y).div_const a
      have he : HasDerivAt (fun y : ℝ => Real.exp (y / a)) (Real.exp (Y / a) * (1 / a)) Y := hd.exp
      have hm := ((he.mul (hd.sub_const 1)).add_const 1).const_mul (a / 2)
      refine hm.congr_deriv ?_
      field_simp [ha.ne']; ring
    have heq : 2 * v1 Y * deriv v1 Y = (1 / 2 : ℝ) * Real.exp (Y / a) * (Y / a) :=
      (hlhs.congr_of_eventuallyEq (Eventually.of_forall fun y => (hsq_eq y).symm)).unique hrhs
    have hdv : deriv v1 Y = -(1 / (2 * √a)) * Real.exp (Y / a) / √(psiFun (Y / a)) := by
      have hv_ne : 2 * v1 Y ≠ 0 := by
        dsimp only [v1]
        have : -(Y / (2 * √a)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hY (by positivity))
        exact mul_ne_zero two_ne_zero (mul_ne_zero this hsq_pos.ne')
      have hsol : deriv v1 Y = (1 / 2 : ℝ) * Real.exp (Y / a) * (Y / a) / (2 * v1 Y) :=
        eq_div_of_mul_eq hv_ne (by linarith)
      rw [hsol]
      dsimp only [v1]
      have hsa : √a ^ 2 = a := Real.sq_sqrt ha.le
      field_simp [ha.ne', hsa_pos.ne', hsq_pos.ne', hY]
      rw [hsa]
    exact hdv ▸ hv1_diff.hasDerivAt

/-- Exact pushforward identity: `Dξ(R, Y) (Y + R^2/2, -a R) = i ν(Y) ξ(R, Y)`. -/
theorem xiOf_pushforward {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    fderiv ℝ (xiOf a) p (p.2 + p.1 ^ 2 / 2, -a * p.1) =
      Complex.I * (nuOf a p.2 : ℂ) * xiOf a p := by
  let vel : ℝ × ℝ := (p.2 + p.1 ^ 2 / 2, -a * p.1)
  have hcurve : HasDerivAt (fun t : ℝ => xiOf a (p + t • vel))
      (fderiv ℝ (xiOf a) p vel) 0 := by
    have hd : HasFDerivAt (xiOf a) (fderiv ℝ (xiOf a) p) (p + (0 : ℝ) • vel) := by
      simpa using ((xiOf_smooth a).differentiable (by simp) p).hasFDerivAt
    have hlin : HasDerivAt (fun t : ℝ => p + t • vel) vel 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vel).const_add p
    simpa [Function.comp_def] using hd.comp_hasDerivAt 0 hlin
  let u : ℝ × ℝ → ℝ := fun q => (1 / 2 : ℝ) * Real.exp (q.2 / (2 * a)) * q.1
  let v : ℝ × ℝ → ℝ := fun q => -(q.2 / (2 * √a)) * √(psiFun (q.2 / a))
  have hp1 : HasDerivAt (fun t : ℝ => p.1 + t * vel.1) vel.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const vel.1).const_add p.1
  have hp2 : HasDerivAt (fun t : ℝ => p.2 + t * vel.2) vel.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const vel.2).const_add p.2
  have hsq_pos : 0 < √(psiFun (p.2 / a)) := Real.sqrt_pos.mpr (psiFun_pos _)
  have hsa_pos : 0 < √a := Real.sqrt_pos.mpr ha
  have hdu : HasDerivAt (fun t : ℝ => u (p + t • vel)) (-(nuOf a p.2) * v p) 0 := by
    have hexp : HasDerivAt (fun t : ℝ => Real.exp ((p.2 + t * vel.2) / (2 * a)))
        (Real.exp (p.2 / (2 * a)) * (vel.2 / (2 * a))) 0 := by
      simpa [mul_comm] using (hp2.div_const (2 * a)).exp
    have hprod := (hexp.const_mul (1 / 2 : ℝ)).mul hp1
    refine hprod.congr_deriv ?_
    simp only [nuOf, v, vel, zero_mul, add_zero]
    field_simp [ha.ne', hsa_pos.ne', hsq_pos.ne']
    ring
  have hdv : HasDerivAt (fun t : ℝ => v (p + t • vel)) (nuOf a p.2 * u p) 0 := by
    have hbase : HasDerivAt (fun y : ℝ => -(y / (2 * √a)) * √(psiFun (y / a)))
        (-(1 / (2 * √a)) * Real.exp (p.2 / a) / √(psiFun (p.2 / a))) (p.2 + (0 : ℝ) * vel.2) := by
      simpa using hasDerivAt_xiIm ha p.2
    have hcomp := hbase.comp (0 : ℝ) hp2
    refine hcomp.congr_deriv ?_
    simp only [nuOf, u, vel]
    have hexp_sq : Real.exp (p.2 / (2 * a)) * Real.exp (p.2 / (2 * a)) = Real.exp (p.2 / a) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsa : √a ^ 2 = a := Real.sq_sqrt ha.le
    rw [← hexp_sq]
    field_simp [ha.ne', hsa_pos.ne', hsq_pos.ne']
    rw [hsa]
  have hxi_eq : (fun t : ℝ => xiOf a (p + t • vel)) =
      fun t : ℝ => (u (p + t • vel) : ℂ) + (v (p + t • vel) : ℂ) * Complex.I := by
    funext t
    rw [show xiOf a (p + t • vel) = ⟨u (p + t • vel), v (p + t • vel)⟩ from rfl]
    apply Complex.ext <;> simp
  have hcomb : HasDerivAt (fun t : ℝ => xiOf a (p + t • vel))
      (((-(nuOf a p.2) * v p : ℝ) : ℂ) + ((nuOf a p.2 * u p : ℝ) : ℂ) * Complex.I) 0 := by
    rw [hxi_eq]
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdu
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdv).mul_const Complex.I
    exact h1.add h2
  have hval : (((-(nuOf a p.2) * v p : ℝ) : ℂ) + ((nuOf a p.2 * u p : ℝ) : ℂ) * Complex.I) =
      Complex.I * (nuOf a p.2 : ℂ) * xiOf a p := by
    rw [show xiOf a p = ⟨u p, v p⟩ from rfl]
    apply Complex.ext <;> simp
  rw [hval] at hcomb
  exact hcurve.unique hcomb

/-- Derivative of the mean-zero angular primitive of a `2π`-periodic Banach-space-valued function. -/
theorem angularPrimitive_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : ℝ → E} (hc : Continuous h) (hp : Function.Periodic h (2 * Real.pi))
    (hm : ∫ t in (0 : ℝ)..(2 * Real.pi), h t = 0) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => (2 * Real.pi)⁻¹ •
        ∫ t in (0 : ℝ)..(2 * Real.pi), (t - Real.pi) • h (t + s)) (h θ) θ := by
  have heq : (fun s : ℝ => ∫ t in (0 : ℝ)..(2 * Real.pi), (t - Real.pi) • h (t + s)) =
      fun s : ℝ => (∫ u in (0 : ℝ)..(s + 2 * Real.pi), (u - Real.pi) • h u) -
        ∫ u in (0 : ℝ)..s, (u - Real.pi) • h u := by
    funext s
    have hshift : ∫ t in (0 : ℝ)..(2 * Real.pi), (t - Real.pi) • h (t + s) =
        ∫ u in s..(s + 2 * Real.pi), (u - s - Real.pi) • h u := by
      simpa [zero_add, add_comm] using
        intervalIntegral.integral_comp_add_right (fun u : ℝ => (u - s - Real.pi) • h u) s
          (a := 0) (b := 2 * Real.pi)
    rw [hshift]
    have hsplit : (fun u : ℝ => (u - s - Real.pi) • h u) =
        fun u : ℝ => (u - Real.pi) • h u - s • h u := by
      funext u
      rw [show u - s - Real.pi = (u - Real.pi) - s by ring, sub_smul]
    rw [hsplit]
    have hi1 : IntervalIntegrable (fun u : ℝ => (u - Real.pi) • h u) volume s (s + 2 * Real.pi) :=
      ((continuous_id.sub continuous_const).smul hc).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u : ℝ => s • h u) volume s (s + 2 * Real.pi) :=
      (continuous_const.smul hc).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_smul,
      hp.intervalIntegral_add_eq s 0, zero_add, hm, smul_zero, sub_zero]
    have ha1 : IntervalIntegrable (fun u : ℝ => (u - Real.pi) • h u) volume 0 s :=
      ((continuous_id.sub continuous_const).smul hc).intervalIntegrable _ _
    have hadd := intervalIntegral.integral_add_adjacent_intervals ha1 hi1
    exact eq_sub_of_add_eq' hadd
  have hc_g : Continuous (fun u : ℝ => (u - Real.pi) • h u) :=
    (continuous_id.sub continuous_const).smul hc
  have hd_left : HasDerivAt (fun s : ℝ => ∫ u in (0 : ℝ)..(s + 2 * Real.pi), (u - Real.pi) • h u)
      ((θ + Real.pi) • h θ) θ := by
    have hbase := intervalIntegral.integral_hasDerivAt_right (hc_g.intervalIntegrable 0 (θ + 2 * Real.pi))
      (hc_g.stronglyMeasurableAtFilter volume _) hc_g.continuousAt
    have hlin : HasDerivAt (fun s : ℝ => s + 2 * Real.pi) 1 θ := (hasDerivAt_id θ).add_const _
    have hcomp := (HasDerivAt.scomp θ hbase hlin).congr_deriv (by
      rw [one_smul, show θ + 2 * Real.pi - Real.pi = θ + Real.pi by ring, hp θ])
    exact hcomp
  have hd_right : HasDerivAt (fun s : ℝ => ∫ u in (0 : ℝ)..s, (u - Real.pi) • h u)
      ((θ - Real.pi) • h θ) θ :=
    intervalIntegral.integral_hasDerivAt_right (hc_g.intervalIntegrable 0 θ)
      (hc_g.stronglyMeasurableAtFilter volume _) hc_g.continuousAt
  have hdiff := (hd_left.sub hd_right).const_smul (2 * Real.pi)⁻¹
  refine (hdiff.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    dsimp only [Pi.smul_apply, Pi.sub_apply]
    exact congrArg ((2 * Real.pi)⁻¹ • ·) (congrFun heq s))).congr_deriv ?_
  rw [← sub_smul, show (θ + Real.pi) - (θ - Real.pi) = 2 * Real.pi by ring,
    smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne'), one_smul]

/-- Helper: quadratic Taylor remainder for `Real.exp` near `0`. -/
private lemma exp_taylor2 :
    (fun u : ℝ => Real.exp u - (1 + u + u ^ 2 / 2)) =O[𝓝 (0 : ℝ)] fun u => u ^ 3 := by
  have hsm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : ℝ,
      ContDiffAt ℝ ((2 : ℕ∞ω) + 1) Real.exp (0 + t • u) := fun _ _ _ =>
    (Real.contDiff_exp (n := (∞ : ℕ∞ω))).contDiffAt.of_le (by simp)
  have hbd : ∀ u : ℝ, ‖u‖ ≤ 1 →
      ‖Real.exp u - (1 + u + u ^ 2 / 2)‖ ≤ (Real.exp 1 / 2) * ‖u‖ ^ 3 := by
    intro u hu
    have ht_eq := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := Real.exp) (x := 0) (y := u)
      (fun t ht => hsm t ht u)
    have hsum_eq : ∑ i ∈ Finset.range 3, (i.factorial : ℝ)⁻¹ •
          iteratedFDeriv ℝ i Real.exp 0 (fun _ => u) = 1 + u + u ^ 2 / 2 := by
      have hd1 : fderiv ℝ Real.exp 0 u = u := by
        have := (Real.hasDerivAt_exp 0).hasFDerivAt.fderiv
        rw [this]; simp
      have hd2 : fderiv ℝ (fderiv ℝ Real.exp) 0 u u = u ^ 2 := by
        have hfd : fderiv ℝ Real.exp = fun x : ℝ => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x) := by
          funext x; exact (Real.hasDerivAt_exp x).hasFDerivAt.fderiv
        rw [hfd]
        have hder : HasFDerivAt (fun x : ℝ => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x))
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp 0))) 0 := by
          let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
          have hcomp := L.hasFDerivAt.comp 0 (Real.hasDerivAt_exp 0).hasFDerivAt
          refine hcomp.congr_fderiv ?_
          apply ContinuousLinearMap.ext; intro x
          apply ContinuousLinearMap.ext; intro y
          simp [L, mul_comm]
        rw [hder.fderiv]; simp [pow_two]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        inv_one, one_smul, iteratedFDeriv_zero_apply, Real.exp_zero,
        iteratedFDeriv_one_apply, iteratedFDeriv_succ_apply_right, Fin.init, smul_eq_mul]
      rw [hd1, hd2]; ring
    rw [zero_add, hsum_eq] at ht_eq
    have hsub : Real.exp u - (1 + u + u ^ 2 / 2) =
        (2 : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 •
          iteratedFDeriv ℝ 3 Real.exp (t • u) (fun _ => u) := by
      have h2 : ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
      simp only [zero_add, h2] at ht_eq
      exact (eq_sub_of_add_eq' ht_eq.symm).symm
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnorm3 : ∀ x : ℝ, ‖iteratedFDeriv ℝ 3 Real.exp x‖ = Real.exp x := by
      intro x
      have hf : ∀ k : ℕ, ‖iteratedFDeriv ℝ k Real.exp x‖ = Real.exp x := by
        intro k
        induction k generalizing x with
        | zero => simp [norm_iteratedFDeriv_zero, abs_of_pos (Real.exp_pos _)]
        | succ k ih =>
          rw [← norm_iteratedFDeriv_fderiv (n := k)]
          have hfd : fderiv ℝ Real.exp = fun y : ℝ => (Real.exp y) • (ContinuousLinearMap.id ℝ ℝ) := by
            funext y
            apply ContinuousLinearMap.ext; intro v
            rw [(Real.hasDerivAt_exp y).hasFDerivAt.fderiv]
            simp [mul_comm]
          rw [hfd]
          let L : ℝ →ₗᵢ[ℝ] (ℝ →L[ℝ] ℝ) :=
            { toFun := fun r => r • ContinuousLinearMap.id ℝ ℝ
              map_add' := fun a b => add_smul a b _
              map_smul' := fun a b => by simp [smul_smul]
              norm_map' := fun r => by
                change ‖r • ContinuousLinearMap.id ℝ ℝ‖ = ‖r‖
                rw [norm_smul, ContinuousLinearMap.norm_id, mul_one] }
          have : (fun y : ℝ => Real.exp y • ContinuousLinearMap.id ℝ ℝ) = L ∘ Real.exp := rfl
          rw [this, L.norm_iteratedFDeriv_comp_left (Real.contDiff_exp (n := (∞ : ℕ∞ω))).contDiffAt (by simp)]
          exact ih x
      exact hf 3
    have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - t) ^ 2 • iteratedFDeriv ℝ 3 Real.exp (t • u) (fun _ => u)‖ ≤
          Real.exp 1 * ‖u‖ ^ 3 := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have h1t_nn : 0 ≤ (1 - t) ^ 2 := pow_nonneg (by linarith [ht.2]) 2
      have h1t : (1 - t) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1.le])
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1t_nn]
      have hml := (iteratedFDeriv ℝ 3 Real.exp (t • u)).le_opNorm (fun _ => u)
      simp only [Finset.prod_const, Finset.card_fin, hnorm3] at hml
      have htu : t • u ≤ 1 := by
        rw [smul_eq_mul]
        calc t * u ≤ |t * u| := le_abs_self _
          _ = t * |u| := by rw [abs_mul, abs_of_pos ht.1]
          _ ≤ 1 * 1 := mul_le_mul ht.2 (by simpa [Real.norm_eq_abs] using hu) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul _
      have hexp : Real.exp (t • u) ≤ Real.exp 1 := Real.exp_le_exp.mpr htu
      have hpt : ‖iteratedFDeriv ℝ 3 Real.exp (t • u) (fun _ => u)‖ ≤ Real.exp 1 * ‖u‖ ^ 3 :=
        hml.trans (mul_le_mul_of_nonneg_right hexp (by positivity))
      calc (1 - t) ^ 2 * ‖iteratedFDeriv ℝ 3 Real.exp (t • u) (fun _ => u)‖
          ≤ 1 * (Real.exp 1 * ‖u‖ ^ 3) := mul_le_mul h1t hpt (norm_nonneg _) zero_le_one
        _ = Real.exp 1 * ‖u‖ ^ 3 := one_mul _
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
    simp only [sub_zero, abs_one, mul_one] at hint
    calc (2 : ℝ)⁻¹ * _ ≤ (2 : ℝ)⁻¹ * (Real.exp 1 * ‖u‖ ^ 3) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = Real.exp 1 / 2 * ‖u‖ ^ 3 := by ring
  refine IsBigO.of_bound (Real.exp 1 / 2) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with u hu
  have h1 : ‖u‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hu; exact hu.le
  rw [norm_pow]; exact hbd u h1

/-- Quadratic Taylor expansion of `psiFun` at `0`. -/
theorem psiFun_taylor2 :
    (fun s : ℝ => psiFun s - (1 + 2 / 3 * s + 1 / 4 * s ^ 2)) =O[𝓝 (0 : ℝ)] fun s => s ^ 3 := by
  obtain ⟨C, hCpos, hC⟩ := exp_taylor2.exists_pos
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hC.bound
  refine IsBigO.of_bound (2 * C) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with s hs
  have hs_lt : |s| < r := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs
  have hpoly : 1 + 2 / 3 * s + 1 / 4 * s ^ 2 =
      2 * ∫ t in (0 : ℝ)..1, t * (1 + t * s + (t * s) ^ 2 / 2) := by
    have hsplit : (fun t : ℝ => t * (1 + t * s + (t * s) ^ 2 / 2)) =
        fun t : ℝ => t + s * t ^ 2 + (s ^ 2 / 2) * t ^ 3 := by funext t; ring
    rw [hsplit]
    have hi1 : IntervalIntegrable (fun t : ℝ => t) volume 0 1 := continuous_id.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => s * t ^ 2) volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun t : ℝ => (s ^ 2 / 2) * t ^ 3) volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow, integral_pow]
    norm_num; ring
  have hsub : psiFun s - (1 + 2 / 3 * s + 1 / 4 * s ^ 2) =
      2 * ∫ t in (0 : ℝ)..1, t * (Real.exp (t * s) - (1 + t * s + (t * s) ^ 2 / 2)) := by
    rw [hpoly, psiFun, ← mul_sub, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    congr 1; refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hsub, norm_mul, Real.norm_eq_abs, abs_of_pos two_pos]
  have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖t * (Real.exp (t * s) - (1 + t * s + (t * s) ^ 2 / 2))‖ ≤ C * ‖s ^ 3‖ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htm : dist (t * s) 0 < r := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg s) ht.2).trans_lt hs_lt
    have hbd := hball htm
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos ht.1]
    have ht3 : t * ‖(t * s) ^ 3‖ ≤ ‖s ^ 3‖ := by
      simp only [norm_pow, Real.norm_eq_abs, abs_mul, mul_pow, abs_pow, abs_of_pos ht.1]
      have ht4 : t * t ^ 3 ≤ 1 := by
        have := pow_le_one₀ ht.1.le ht.2 (n := 4)
        linarith [show t * t ^ 3 = t ^ 4 by ring]
      calc t * (t ^ 3 * |s| ^ 3) = (t * t ^ 3) * |s| ^ 3 := by ring
        _ ≤ 1 * |s| ^ 3 := mul_le_mul_of_nonneg_right ht4 (by positivity)
        _ = |s| ^ 3 := one_mul _
    calc t * ‖Real.exp (t * s) - (1 + t * s + (t * s) ^ 2 / 2)‖
        ≤ t * (C * ‖(t * s) ^ 3‖) := mul_le_mul_of_nonneg_left hbd ht.1.le
      _ = C * (t * ‖(t * s) ^ 3‖) := by ring
      _ ≤ C * ‖s ^ 3‖ := mul_le_mul_of_nonneg_left ht3 hCpos.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simp only [sub_zero, abs_one, mul_one] at hint
  calc 2 * _ ≤ 2 * (C * ‖s ^ 3‖) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 2 * C * ‖s ^ 3‖ := by ring

/-- Quadratic Taylor expansion of `√(psiFun s)` at `0`. -/
theorem sqrt_psiFun_taylor2 :
    (fun s : ℝ => √(psiFun s) - (1 + s / 3 + 5 / 72 * s ^ 2)) =O[𝓝 (0 : ℝ)] fun s => s ^ 3 := by
  let b : ℝ → ℝ := fun s => 1 + s / 3 + 5 / 72 * s ^ 2
  have hb_pos : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), 1 ≤ √(psiFun s) + b s := by
    have hc : ContinuousAt (fun s : ℝ => √(psiFun s) + b s) 0 := by
      have hp : ContinuousAt psiFun 0 := psiFun_smooth.continuous.continuousAt
      exact (Real.continuous_sqrt.continuousAt.comp hp).add (by dsimp only [b]; fun_prop)
    have hval : √(psiFun 0) + b 0 = 2 := by simp [psiFun_zero, b]; norm_num
    filter_upwards [hc.eventually (lt_mem_nhds (by linarith : (1 : ℝ) < √(psiFun 0) + b 0))] with s hs
    exact hs.le
  have hsq_O : (fun s : ℝ => psiFun s - b s ^ 2) =O[𝓝 (0 : ℝ)] fun s => s ^ 3 := by
    have hpoly : (fun s : ℝ => (1 + 2 / 3 * s + 1 / 4 * s ^ 2) - b s ^ 2) =O[𝓝 (0 : ℝ)] fun s => s ^ 3 := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
      have hs1 : |s| ≤ 1 := by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs; exact hs.le
      have heq : (1 + 2 / 3 * s + 1 / 4 * s ^ 2) - b s ^ 2 =
          -(s ^ 3 * (5 / 108 + 25 / 5184 * s)) := by dsimp only [b]; ring
      rw [heq, norm_neg, norm_mul, one_mul]
      have hfac : ‖5 / 108 + 25 / 5184 * s‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        calc |5 / 108 + 25 / 5184 * s|
            ≤ |5 / 108| + |25 / 5184 * s| := abs_add_le _ _
          _ = 5 / 108 + 25 / 5184 * |s| := by norm_num [abs_mul]
          _ ≤ 5 / 108 + 25 / 5184 * 1 := by gcongr
          _ ≤ 1 := by norm_num
      calc ‖s ^ 3‖ * ‖5 / 108 + 25 / 5184 * s‖ ≤ ‖s ^ 3‖ * 1 := mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
        _ = ‖s ^ 3‖ := mul_one _
    exact (psiFun_taylor2.add hpoly).congr (fun s => by ring) (fun _ => rfl)
  obtain ⟨C, hCpos, hC⟩ := hsq_O.exists_pos
  refine IsBigO.of_bound C ?_
  filter_upwards [hb_pos, hC.bound] with s hsum hbd
  have hsum_pos : 0 < √(psiFun s) + b s := by linarith
  have heq : √(psiFun s) - b s = (psiFun s - b s ^ 2) / (√(psiFun s) + b s) := by
    have hsq : √(psiFun s) ^ 2 = psiFun s := Real.sq_sqrt (psiFun_pos s).le
    rw [eq_div_iff hsum_pos.ne']
    nlinarith [hsq]
  rw [heq, norm_div, Real.norm_eq_abs (√(psiFun s) + b s), abs_of_pos hsum_pos]
  calc ‖psiFun s - b s ^ 2‖ / (√(psiFun s) + b s)
      ≤ ‖psiFun s - b s ^ 2‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) one_pos hsum
    _ = ‖psiFun s - b s ^ 2‖ := div_one _
    _ ≤ C * ‖s ^ 3‖ := hbd

/-- Auxiliary smooth factor `phiFun s = s * √(psiFun s)` entering the imaginary part of `ξ`. -/
def phiFun (s : ℝ) : ℝ := s * √(psiFun s)

theorem phiFun_smooth : ContDiff ℝ ∞ phiFun := by
  refine contDiff_iff_contDiffAt.mpr fun s => ?_
  have hpow : ContDiffAt ℝ ∞ (fun x : ℝ => x ^ (1 / 2 : ℝ)) (psiFun s) :=
    Real.contDiffAt_rpow_const_of_ne (psiFun_pos s).ne'
  have hr : ContDiffAt ℝ ∞ (fun t : ℝ => (psiFun t) ^ (1 / 2 : ℝ)) s :=
    ContDiffAt.comp (g := fun x : ℝ => x ^ (1 / 2 : ℝ)) (f := psiFun) s hpow psiFun_smooth.contDiffAt
  have hsqrt : ContDiffAt ℝ ∞ (fun t : ℝ => √(psiFun t)) s :=
    hr.congr_of_eventuallyEq (Eventually.of_forall fun t => Real.sqrt_eq_rpow _)
  exact contDiffAt_id.mul hsqrt

theorem phiFun_zero : phiFun 0 = 0 := by simp [phiFun]

theorem phiFun_hasDerivAt_zero : HasDerivAt phiFun 1 0 := by
  have hd : DifferentiableAt ℝ (fun t : ℝ => √(psiFun t)) 0 := by
    have hpow : ContDiffAt ℝ ∞ (fun x : ℝ => x ^ (1 / 2 : ℝ)) (psiFun 0) :=
      Real.contDiffAt_rpow_const_of_ne (psiFun_pos 0).ne'
    have hr : ContDiffAt ℝ ∞ (fun t : ℝ => (psiFun t) ^ (1 / 2 : ℝ)) 0 :=
      ContDiffAt.comp (g := fun x : ℝ => x ^ (1 / 2 : ℝ)) (f := psiFun) 0 hpow psiFun_smooth.contDiffAt
    exact (hr.congr_of_eventuallyEq (Eventually.of_forall fun t => Real.sqrt_eq_rpow _)).differentiableAt (by simp)
  have hprod := (hasDerivAt_id (0 : ℝ)).mul hd.hasDerivAt
  refine hprod.congr_deriv ?_
  simp [psiFun_zero]

theorem phiFun_taylor2 :
    (fun s : ℝ => phiFun s - (s + s ^ 2 / 3)) =O[𝓝 (0 : ℝ)] fun s => s ^ 3 := by
  have h1 := (isBigO_refl (fun s : ℝ => s) (𝓝 (0 : ℝ))).mul sqrt_psiFun_taylor2
  have h2 : (fun s : ℝ => 5 / 72 * s ^ 3) =O[𝓝 (0 : ℝ)] fun s => s ^ 3 :=
    IsBigO.of_bound (5 / 72) (Eventually.of_forall fun s => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 72)])
  have h1' : (fun s : ℝ => s * (√(psiFun s) - (1 + s / 3 + 5 / 72 * s ^ 2))) =O[𝓝 (0 : ℝ)] fun s => s ^ 3 := by
    refine h1.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
    have hs1 : ‖s‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hs; exact hs.le
    rw [one_mul, norm_mul, norm_pow]
    calc ‖s‖ * ‖s‖ ^ 3 = ‖s‖ ^ 3 * ‖s‖ := by ring
      _ ≤ ‖s‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ = ‖s‖ ^ 3 := mul_one _
  exact (h1'.add h2).congr (fun s => by dsimp only [phiFun]; ring) (fun _ => rfl)

theorem sInv_exists : ∃ g : ℝ → ℝ, g 0 = 0 ∧ SmoothNear g 0 ∧
    (∀ᶠ u in 𝓝 (0 : ℝ), phiFun (g u) = u) ∧ (∀ᶠ s in 𝓝 (0 : ℝ), g (phiFun s) = s) := by
  let F : ℝ × ℝ → ℝ := fun p => phiFun p.2 - p.1
  have hF_sm : SmoothNear F (0, 0) :=
    Eventually.of_forall fun p => (phiFun_smooth.contDiffAt.comp p contDiffAt_snd).sub contDiffAt_fst
  have hF_d : HasDerivAt (fun s : ℝ => F (0, s)) 1 0 := by
    simpa [F] using phiFun_hasDerivAt_zero
  obtain ⟨g, hg⟩ := implicit_scalar hF_sm (by simp [F, phiFun_zero]) hF_d one_ne_zero
  refine ⟨g, hg.initial, hg.smooth, ?_, ?_⟩
  · filter_upwards [hg.solves] with u hu
    exact sub_eq_zero.mp hu
  · have hpair : Tendsto (fun s : ℝ => (phiFun s, s)) (𝓝 0) (𝓝 (0, 0)) := by
      have hc : Continuous (fun s : ℝ => (phiFun s, s)) := phiFun_smooth.continuous.prodMk continuous_id
      simpa [phiFun_zero] using hc.tendsto 0
    filter_upwards [hpair.eventually hg.unique] with s hs
    exact hs.mp (by simp [F])

/-- Local smooth inverse of `phiFun s = s * √(psiFun s)` near `0`. -/
def sInv : ℝ → ℝ := Classical.choose sInv_exists

theorem sInv_zero : sInv 0 = 0 := (Classical.choose_spec sInv_exists).1
theorem sInv_smooth : SmoothNear sInv 0 := (Classical.choose_spec sInv_exists).2.1
theorem phiFun_sInv : ∀ᶠ u in 𝓝 (0 : ℝ), phiFun (sInv u) = u := (Classical.choose_spec sInv_exists).2.2.1
theorem sInv_phiFun : ∀ᶠ s in 𝓝 (0 : ℝ), sInv (phiFun s) = s := (Classical.choose_spec sInv_exists).2.2.2

theorem sInv_taylor2 :
    (fun u : ℝ => sInv u - (u - u ^ 2 / 3)) =O[𝓝 (0 : ℝ)] fun u => u ^ 3 := by
  have hs_t : Tendsto sInv (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [sInv_zero] using sInv_smooth.atBase.continuousAt.tendsto
  have hs_O1 : sInv =O[𝓝 (0 : ℝ)] fun u : ℝ => u := by
    simpa [sInv_zero] using linear_error (sInv_smooth.atBase.differentiableAt (by simp))
  have hphi_s : (fun u : ℝ => u - (sInv u + sInv u ^ 2 / 3)) =O[𝓝 (0 : ℝ)] fun u => u ^ 3 := by
    have hcomp := phiFun_taylor2.comp_tendsto hs_t
    have hpow : (fun u : ℝ => sInv u ^ 3) =O[𝓝 (0 : ℝ)] fun u => u ^ 3 := by
      obtain ⟨C, hCpos, hC⟩ := hs_O1.exists_pos
      refine IsBigO.of_bound (C ^ 3) (hC.bound.mono fun u hu => ?_)
      rw [norm_pow, norm_pow, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hu 3
    refine (hcomp.trans hpow).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [phiFun_sInv] with u hu
    simp [hu]
  have hs_diff : (fun u : ℝ => sInv u - u) =O[𝓝 (0 : ℝ)] fun u => u ^ 2 := by
    have hsq : (fun u : ℝ => sInv u ^ 2 / 3) =O[𝓝 (0 : ℝ)] fun u => u ^ 2 := by
      obtain ⟨C, hCpos, hC⟩ := hs_O1.exists_pos
      refine IsBigO.of_bound (C ^ 2 / 3) (hC.bound.mono fun u hu => ?_)
      rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), norm_pow, norm_pow]
      have := pow_le_pow_left₀ (norm_nonneg _) hu 2
      rw [mul_pow] at this
      linarith
    have h32 : (fun u : ℝ => u ^ 3) =O[𝓝 (0 : ℝ)] fun u => u ^ 2 := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with u hu
      have hu1 : ‖u‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hu; exact hu.le
      rw [one_mul, norm_pow, norm_pow]
      calc ‖u‖ ^ 3 = ‖u‖ ^ 2 * ‖u‖ := by ring
        _ ≤ ‖u‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hu1 (by positivity)
        _ = ‖u‖ ^ 2 := mul_one _
    exact ((hphi_s.trans h32).neg_left.sub hsq).congr (fun u => by ring) (fun _ => rfl)
  have hsq_diff : (fun u : ℝ => (sInv u ^ 2 - u ^ 2) / 3) =O[𝓝 (0 : ℝ)] fun u => u ^ 3 := by
    have hsum : (fun u : ℝ => sInv u + u) =O[𝓝 (0 : ℝ)] fun u => u :=
      hs_O1.add (isBigO_refl _ _)
    have hmul := (hs_diff.mul hsum).const_mul_left (1 / 3 : ℝ)
    exact hmul.congr (fun u => by ring) (fun u => by ring)
  exact (hphi_s.neg_left.sub hsq_diff).congr (fun u => by ring) (fun _ => rfl)

theorem invNu_taylor2 :
    (fun u : ℝ => Real.exp (-sInv u / 2) * √(psiFun (sInv u)) - (1 - u / 6 + u ^ 2 / 12))
      =O[𝓝 (0 : ℝ)] fun u => u ^ 3 := by
  have hs_t : Tendsto sInv (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [sInv_zero] using sInv_smooth.atBase.continuousAt.tendsto
  have hs_O1 : sInv =O[𝓝 (0 : ℝ)] fun u : ℝ => u := by
    simpa [sInv_zero] using linear_error (sInv_smooth.atBase.differentiableAt (by simp))
  have hexp_s : (fun s : ℝ => Real.exp (-s / 2) - (1 - s / 2 + s ^ 2 / 8)) =O[𝓝 (0 : ℝ)] fun s => s ^ 3 := by
    have ht : Tendsto (fun s : ℝ => -s / 2) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun s : ℝ => -s / 2) by fun_prop).tendsto 0
    have hcomp := exp_taylor2.comp_tendsto ht
    have hscale : (fun s : ℝ => (-s / 2) ^ 3) =O[𝓝 (0 : ℝ)] fun s => s ^ 3 :=
      IsBigO.of_bound (1 / 8) (Eventually.of_forall fun s => by
        rw [show (-s / 2) ^ 3 = -(1 / 8 : ℝ) * s ^ 3 by ring, norm_mul, norm_neg,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)])
    exact (hcomp.trans hscale).congr (fun s => by dsimp only [Function.comp_def]; ring) (fun _ => rfl)
  have hprod_s : (fun s : ℝ => Real.exp (-s / 2) * √(psiFun s) - (1 - s / 6 + s ^ 2 / 36))
      =O[𝓝 (0 : ℝ)] fun s => s ^ 3 := by
    let p1 : ℝ → ℝ := fun s => 1 - s / 2 + s ^ 2 / 8
    let p2 : ℝ → ℝ := fun s => 1 + s / 3 + 5 / 72 * s ^ 2
    have h1 : (fun s : ℝ => (Real.exp (-s / 2) - p1 s) * √(psiFun s)) =O[𝓝 (0 : ℝ)] fun s => s ^ 3 := by
      obtain ⟨C, hCpos, hC⟩ := hexp_s.exists_pos
      have hbd : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), √(psiFun s) ≤ 2 := by
        have hc : ContinuousAt (fun s : ℝ => √(psiFun s)) 0 :=
          Real.continuous_sqrt.continuousAt.comp psiFun_smooth.continuous.continuousAt
        have hval : √(psiFun 0) < 2 := by simp [psiFun_zero]
        filter_upwards [hc.eventually (gt_mem_nhds hval)] with s hs
        exact hs.le
      refine IsBigO.of_bound (2 * C) ?_
      filter_upwards [hC.bound, hbd] with s hs hsq
      rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc ‖Real.exp (-s / 2) - p1 s‖ * √(psiFun s)
          ≤ (C * ‖s ^ 3‖) * 2 := mul_le_mul hs hsq (Real.sqrt_nonneg _) (by positivity)
        _ = 2 * C * ‖s ^ 3‖ := by ring
    have h2 : (fun s : ℝ => p1 s * (√(psiFun s) - p2 s)) =O[𝓝 (0 : ℝ)] fun s => s ^ 3 := by
      obtain ⟨C, hCpos, hC⟩ := sqrt_psiFun_taylor2.exists_pos
      have hbd : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ‖p1 s‖ ≤ 2 := by
        have hc : ContinuousAt p1 0 := by dsimp only [p1]; fun_prop
        have hval : ‖p1 0‖ < 2 := by simp [p1]
        filter_upwards [hc.norm.eventually (gt_mem_nhds hval)] with s hs
        exact hs.le
      refine IsBigO.of_bound (2 * C) ?_
      filter_upwards [hC.bound, hbd] with s hs hp
      rw [norm_mul]
      calc ‖p1 s‖ * ‖√(psiFun s) - p2 s‖
          ≤ 2 * (C * ‖s ^ 3‖) := mul_le_mul hp hs (norm_nonneg _) (by norm_num)
        _ = 2 * C * ‖s ^ 3‖ := by ring
    have h3 : (fun s : ℝ => p1 s * p2 s - (1 - s / 6 + s ^ 2 / 36)) =O[𝓝 (0 : ℝ)] fun s => s ^ 3 := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
      have hs1 : |s| ≤ 1 := by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs; exact hs.le
      have heq : p1 s * p2 s - (1 - s / 6 + s ^ 2 / 36) =
          s ^ 3 * (1 / 144 + 5 / 576 * s) := by dsimp only [p1, p2]; ring
      rw [heq, norm_mul, one_mul]
      have hfac : ‖1 / 144 + 5 / 576 * s‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        calc |1 / 144 + 5 / 576 * s|
            ≤ |1 / 144| + |5 / 576 * s| := abs_add_le _ _
          _ = 1 / 144 + 5 / 576 * |s| := by norm_num [abs_mul]
          _ ≤ 1 / 144 + 5 / 576 * 1 := by gcongr
          _ ≤ 1 := by norm_num
      calc ‖s ^ 3‖ * ‖1 / 144 + 5 / 576 * s‖ ≤ ‖s ^ 3‖ * 1 := mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
        _ = ‖s ^ 3‖ := mul_one _
    exact ((h1.add h2).add h3).congr (fun s => by dsimp only [p1, p2]; ring) (fun _ => rfl)
  have hpow3 : (fun u : ℝ => sInv u ^ 3) =O[𝓝 (0 : ℝ)] fun u => u ^ 3 := by
    obtain ⟨C, hCpos, hC⟩ := hs_O1.exists_pos
    refine IsBigO.of_bound (C ^ 3) (hC.bound.mono fun u hu => ?_)
    rw [norm_pow, norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hu 3
  have hcomp := (hprod_s.comp_tendsto hs_t).trans hpow3
  have hsub1 : (fun u : ℝ => (sInv u - (u - u ^ 2 / 3)) * (-1 / 6)) =O[𝓝 (0 : ℝ)] fun u => u ^ 3 := by
    obtain ⟨C, hC⟩ := sInv_taylor2.bound
    refine IsBigO.of_bound (C / 6) (hC.mono fun u hu => ?_)
    rw [norm_mul, show ‖(-1 / 6 : ℝ)‖ = (1 / 6 : ℝ) by norm_num]
    linarith
  have hsub2 : (fun u : ℝ => (sInv u ^ 2 - u ^ 2) / 36) =O[𝓝 (0 : ℝ)] fun u => u ^ 3 := by
    have hsd : (fun u : ℝ => sInv u - u) =O[𝓝 (0 : ℝ)] fun u => u ^ 2 := by
      have h2 : (fun u : ℝ => u ^ 2 / 3) =O[𝓝 (0 : ℝ)] fun u => u ^ 2 :=
        IsBigO.of_bound (1 / 3) (Eventually.of_forall fun u => by
          rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; ring_nf; exact le_rfl)
      have h32 : (fun u : ℝ => u ^ 3) =O[𝓝 (0 : ℝ)] fun u => u ^ 2 := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with u hu
        have hu1 : ‖u‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hu; exact hu.le
        rw [one_mul, norm_pow, norm_pow]
        calc ‖u‖ ^ 3 = ‖u‖ ^ 2 * ‖u‖ := by ring
          _ ≤ ‖u‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hu1 (by positivity)
          _ = ‖u‖ ^ 2 := mul_one _
      exact ((sInv_taylor2.trans h32).sub h2).congr (fun u => by ring) (fun _ => rfl)
    have hmul := (hsd.mul (hs_O1.add (isBigO_refl _ _))).const_mul_left (1 / 36 : ℝ)
    exact hmul.congr (fun u => by ring) (fun u => by ring)
  exact ((hcomp.add hsub1).add hsub2).congr (fun u => by dsimp only [Function.comp_def]; ring) (fun _ => rfl)

/-- Explicit local inverse of `xiOf a` near `0`. -/
def fromXi (a : ℝ) (ξ : ℂ) : ℝ × ℝ :=
  let Y := a * sInv (-(2 / √a) * ξ.im)
  (2 * Real.exp (-Y / (2 * a)) * ξ.re, Y)

theorem xiOf_zero (a : ℝ) : xiOf a (0, 0) = 0 := by
  apply Complex.ext <;> simp [xiOf]

theorem fromXi_zero (a : ℝ) : fromXi a 0 = (0, 0) := by
  simp [fromXi, sInv_zero]

theorem fromXi_smooth (a : ℝ) : SmoothNear (fromXi a) 0 := by
  have harg : Tendsto (fun ξ : ℂ => -(2 / √a) * ξ.im) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun ξ : ℂ => -(2 / √a) * ξ.im) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [harg.eventually sInv_smooth] with ξ hξ
  have him : ContDiffAt ℝ ∞ (fun z : ℂ => z.im) ξ := Complex.imCLM.contDiff.contDiffAt
  have hre : ContDiffAt ℝ ∞ (fun z : ℂ => z.re) ξ := Complex.reCLM.contDiff.contDiffAt
  have hY : ContDiffAt ℝ ∞ (fun z : ℂ => a * sInv (-(2 / √a) * z.im)) ξ :=
    contDiffAt_const.mul (ContDiffAt.comp (g := sInv) (f := fun z : ℂ => -(2 / √a) * z.im)
      ξ hξ (contDiffAt_const.mul him))
  have hR : ContDiffAt ℝ ∞ (fun z : ℂ => 2 * Real.exp (-(a * sInv (-(2 / √a) * z.im)) / (2 * a)) * z.re) ξ :=
    (contDiffAt_const.mul ((hY.neg.div_const (2 * a)).exp)).mul hre
  exact hR.prodMk hY

theorem xiOf_fromXi {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ξ in 𝓝 (0 : ℂ), xiOf a (fromXi a ξ) = ξ := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have harg : Tendsto (fun ξ : ℂ => -(2 / √a) * ξ.im) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun ξ : ℂ => -(2 / √a) * ξ.im) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [harg.eventually phiFun_sInv] with ξ hξ
  apply Complex.ext
  · change (1 / 2 : ℝ) * Real.exp ((a * sInv (-(2 / √a) * ξ.im)) / (2 * a)) *
        (2 * Real.exp (-(a * sInv (-(2 / √a) * ξ.im)) / (2 * a)) * ξ.re) = ξ.re
    have hexp : Real.exp ((a * sInv (-(2 / √a) * ξ.im)) / (2 * a)) *
        Real.exp (-(a * sInv (-(2 / √a) * ξ.im)) / (2 * a)) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    calc (1 / 2 : ℝ) * Real.exp ((a * sInv (-(2 / √a) * ξ.im)) / (2 * a)) *
            (2 * Real.exp (-(a * sInv (-(2 / √a) * ξ.im)) / (2 * a)) * ξ.re)
        = (Real.exp ((a * sInv (-(2 / √a) * ξ.im)) / (2 * a)) *
            Real.exp (-(a * sInv (-(2 / √a) * ξ.im)) / (2 * a))) * ξ.re := by ring
      _ = ξ.re := by rw [hexp, one_mul]
  · change -((a * sInv (-(2 / √a) * ξ.im)) / (2 * √a)) *
        √(psiFun ((a * sInv (-(2 / √a) * ξ.im)) / a)) = ξ.im
    rw [mul_div_cancel_left₀ _ ha.ne']
    have hphi : sInv (-(2 / √a) * ξ.im) * √(psiFun (sInv (-(2 / √a) * ξ.im))) =
        -(2 / √a) * ξ.im := hξ
    have hsa2 : √a ^ 2 = a := Real.sq_sqrt ha.le
    calc -((a * sInv (-(2 / √a) * ξ.im)) / (2 * √a)) * √(psiFun (sInv (-(2 / √a) * ξ.im)))
        = -(√a / 2) * (sInv (-(2 / √a) * ξ.im) * √(psiFun (sInv (-(2 / √a) * ξ.im)))) := by
            field_simp [hsa.ne']; rw [hsa2]
      _ = -(√a / 2) * (-(2 / √a) * ξ.im) := by rw [hphi]
      _ = ξ.im := by field_simp [hsa.ne']

theorem fromXi_xiOf {a : ℝ} (ha : 0 < a) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), fromXi a (xiOf a p) = p := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have harg : Tendsto (fun p : ℝ × ℝ => p.2 / a) (𝓝 (0, 0)) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × ℝ => p.2 / a) := by fun_prop
    simpa using hc.tendsto (0, 0)
  filter_upwards [harg.eventually sInv_phiFun] with p hp
  have him : -(2 / √a) * (xiOf a p).im = phiFun (p.2 / a) := by
    change -(2 / √a) * (-(p.2 / (2 * √a)) * √(psiFun (p.2 / a))) = (p.2 / a) * √(psiFun (p.2 / a))
    have hsa2 : √a ^ 2 = a := Real.sq_sqrt ha.le
    field_simp [ha.ne', hsa.ne']; rw [hsa2]; ring
  have hY : (fromXi a (xiOf a p)).2 = p.2 := by
    change a * sInv (-(2 / √a) * (xiOf a p).im) = p.2
    rw [him, hp, mul_div_cancel₀ _ ha.ne']
  refine Prod.ext ?_ hY
  change 2 * Real.exp (-(fromXi a (xiOf a p)).2 / (2 * a)) * (xiOf a p).re = p.1
  rw [hY]
  change 2 * Real.exp (-p.2 / (2 * a)) * ((1 / 2 : ℝ) * Real.exp (p.2 / (2 * a)) * p.1) = p.1
  have hexp : Real.exp (-p.2 / (2 * a)) * Real.exp (p.2 / (2 * a)) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
  calc 2 * Real.exp (-p.2 / (2 * a)) * ((1 / 2 : ℝ) * Real.exp (p.2 / (2 * a)) * p.1)
      = (Real.exp (-p.2 / (2 * a)) * Real.exp (p.2 / (2 * a))) * p.1 := by ring
    _ = p.1 := by rw [hexp, one_mul]

theorem xiOf_fderiv_zero {a : ℝ} (ha : 0 < a) (v : ℝ × ℝ) :
    fderiv ℝ (xiOf a) (0, 0) v = ⟨v.1 / 2, -v.2 / (2 * √a)⟩ := by
  have hd := ((xiOf_smooth a).differentiable (by simp) (0, 0)).hasFDerivAt
  have hlin : HasDerivAt (fun t : ℝ => (t * v.1, t * v.2)) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t * v.1) v.1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const v.1
    have h2 : HasDerivAt (fun t : ℝ => t * v.2) v.2 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const v.2
    exact h1.prodMk h2
  have hc : HasDerivAt (fun t : ℝ => xiOf a (t * v.1, t * v.2)) (fderiv ℝ (xiOf a) (0, 0) v) 0 := by
    have hd' : HasFDerivAt (xiOf a) (fderiv ℝ (xiOf a) (0, 0)) (((0 : ℝ) * v.1, (0 : ℝ) * v.2)) := by
      simpa using hd
    exact hd'.comp_hasDerivAt 0 hlin
  have hre : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (t * v.2 / (2 * a)) * (t * v.1)) (v.1 / 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (t * v.2 / (2 * a))) (v.2 / (2 * a)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).div_const (2 * a)).exp
    have h2 : HasDerivAt (fun t : ℝ => t * v.1) v.1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const v.1
    exact ((h1.const_mul (1 / 2 : ℝ)).mul h2).congr_deriv (by simp; ring)
  have him : HasDerivAt (fun t : ℝ => -(t * v.2 / (2 * √a)) * √(psiFun (t * v.2 / a))) (-v.2 / (2 * √a)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -(t * v.2 / (2 * √a))) (-v.2 / (2 * √a)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const v.2).div_const (2 * √a)).neg
      exact this.congr_deriv (by ring)
    have h2 : DifferentiableAt ℝ (fun t : ℝ => √(psiFun (t * v.2 / a))) 0 := by
      have hp : ContDiffAt ℝ ∞ (fun t : ℝ => psiFun (t * v.2 / a)) 0 :=
        psiFun_smooth.contDiffAt.comp 0 ((contDiffAt_id.mul contDiffAt_const).div_const a)
      have hpow : ContDiffAt ℝ ∞ (fun x : ℝ => x ^ (1 / 2 : ℝ)) (psiFun (0 * v.2 / a)) :=
        Real.contDiffAt_rpow_const_of_ne (psiFun_pos _).ne'
      have hr : ContDiffAt ℝ ∞ (fun t : ℝ => (psiFun (t * v.2 / a)) ^ (1 / 2 : ℝ)) 0 :=
        ContDiffAt.comp (g := fun x : ℝ => x ^ (1 / 2 : ℝ)) (f := fun t : ℝ => psiFun (t * v.2 / a)) 0 hpow hp
      exact (hr.congr_of_eventuallyEq (Eventually.of_forall fun t => Real.sqrt_eq_rpow _)).differentiableAt (by simp)
    exact (h1.mul h2.hasDerivAt).congr_deriv (by simp [psiFun_zero])
  have hcomb : HasDerivAt (fun t : ℝ => xiOf a (t * v.1, t * v.2))
      (((v.1 / 2 : ℝ) : ℂ) + ((-v.2 / (2 * √a) : ℝ) : ℂ) * Complex.I) 0 := by
    have heq : (fun t : ℝ => xiOf a (t * v.1, t * v.2)) =
        fun t : ℝ => (((1 / 2 : ℝ) * Real.exp (t * v.2 / (2 * a)) * (t * v.1) : ℝ) : ℂ) +
          (((-(t * v.2 / (2 * √a)) * √(psiFun (t * v.2 / a)) : ℝ) : ℂ) * Complex.I) := by
      funext t
      let a1 : ℝ := (1 / 2 : ℝ) * Real.exp (t * v.2 / (2 * a)) * (t * v.1)
      let a2 : ℝ := -(t * v.2 / (2 * √a)) * √(psiFun (t * v.2 / a))
      change (⟨a1, a2⟩ : ℂ) = (a1 : ℂ) + (a2 : ℂ) * Complex.I
      apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hre).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 him).mul_const Complex.I)
  rw [hc.unique hcomb]
  let b1 : ℝ := v.1 / 2
  let b2 : ℝ := -v.2 / (2 * √a)
  change (b1 : ℂ) + (b2 : ℂ) * Complex.I = (⟨b1, b2⟩ : ℂ)
  apply Complex.ext <;> simp

theorem fromXi_fderiv_zero {a : ℝ} (ha : 0 < a) (ξ : ℂ) :
    fderiv ℝ (fromXi a) 0 ξ = (2 * ξ.re, -2 * √a * ξ.im) := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hd : HasFDerivAt (fun z : ℂ => xiOf a (fromXi a z))
      ((fderiv ℝ (xiOf a) (0, 0)).comp (fderiv ℝ (fromXi a) 0)) 0 := by
    have h1 : HasFDerivAt (xiOf a) (fderiv ℝ (xiOf a) (0, 0)) (fromXi a 0) := by
      rw [fromXi_zero a]; exact ((xiOf_smooth a).differentiable (by simp) (0, 0)).hasFDerivAt
    have h2 := ((fromXi_smooth a).atBase.differentiableAt (by simp)).hasFDerivAt
    exact h1.comp 0 h2
  have hid : HasFDerivAt (fun z : ℂ => xiOf a (fromXi a z)) (ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id 0).congr_of_eventuallyEq (xiOf_fromXi ha)
  have heq := DFunLike.congr_fun (hd.unique hid) ξ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, xiOf_fderiv_zero ha] at heq
  have hre : (fderiv ℝ (fromXi a) 0 ξ).1 = 2 * ξ.re := by
    have := congrArg Complex.re heq; dsimp at this; linarith
  have him : (fderiv ℝ (fromXi a) 0 ξ).2 = -2 * √a * ξ.im := by
    have := congrArg Complex.im heq; dsimp at this
    have : -(fderiv ℝ (fromXi a) 0 ξ).2 = 2 * √a * ξ.im := by
      have := congrArg (· * (2 * √a)) this
      field_simp [hsa.ne'] at this; linarith
    linarith
  exact Prod.ext hre him

/-- Angular velocity `ν` expressed in the `ξ`-chart. -/
def nuXi (a : ℝ) (ξ : ℂ) : ℝ := nuOf a (fromXi a ξ).2

theorem nuXi_zero {a : ℝ} (ha : 0 < a) : nuXi a 0 = √a := by
  simp [nuXi, fromXi_zero, nuOf, psiFun_zero]

theorem nuXi_pos {a : ℝ} (ha : 0 < a) (ξ : ℂ) : 0 < nuXi a ξ := by
  unfold nuXi nuOf
  exact div_pos (mul_pos (Real.sqrt_pos.mpr ha) (Real.exp_pos _)) (Real.sqrt_pos.mpr (psiFun_pos _))

theorem nuXi_smooth (a : ℝ) : SmoothNear (nuXi a) 0 := by
  filter_upwards [fromXi_smooth a] with ξ hξ
  have hY : ContDiffAt ℝ ∞ (fun z : ℂ => (fromXi a z).2) ξ := hξ.snd
  have hp : ContDiffAt ℝ ∞ (fun z : ℂ => psiFun ((fromXi a z).2 / a)) ξ :=
    psiFun_smooth.contDiffAt.comp ξ (hY.div_const a)
  have hpow : ContDiffAt ℝ ∞ (fun x : ℝ => x ^ (1 / 2 : ℝ)) (psiFun ((fromXi a ξ).2 / a)) :=
    Real.contDiffAt_rpow_const_of_ne (psiFun_pos _).ne'
  have hr : ContDiffAt ℝ ∞ (fun z : ℂ => (psiFun ((fromXi a z).2 / a)) ^ (1 / 2 : ℝ)) ξ :=
    ContDiffAt.comp (g := fun x : ℝ => x ^ (1 / 2 : ℝ)) (f := fun z : ℂ => psiFun ((fromXi a z).2 / a)) ξ hpow hp
  have hsqrt : ContDiffAt ℝ ∞ (fun z : ℂ => √(psiFun ((fromXi a z).2 / a))) ξ :=
    hr.congr_of_eventuallyEq (Eventually.of_forall fun z => Real.sqrt_eq_rpow _)
  exact (contDiffAt_const.mul ((hY.div_const (2 * a)).exp)).div hsqrt (Real.sqrt_pos.mpr (psiFun_pos _)).ne'

theorem nuXi_xiOf {a : ℝ} (ha : 0 < a) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), nuXi a (xiOf a p) = nuOf a p.2 := by
  filter_upwards [fromXi_xiOf ha] with p hp
  simp [nuXi, hp]

theorem nuXi_inv_eq {a : ℝ} (ha : 0 < a) (ξ : ℂ) :
    (nuXi a ξ)⁻¹ = (√a)⁻¹ * (Real.exp (-sInv (-(2 / √a) * ξ.im) / 2) *
      √(psiFun (sInv (-(2 / √a) * ξ.im)))) := by
  let s := sInv (-(2 / √a) * ξ.im)
  have hY : (fromXi a ξ).2 = a * s := rfl
  simp only [nuXi, nuOf, hY]
  rw [mul_div_cancel_left₀ _ ha.ne', show a * s / (2 * a) = s / 2 by field_simp [ha.ne']]
  rw [inv_div, show -s / 2 = -(s / 2) by ring, Real.exp_neg]
  change √(psiFun s) / (√a * Real.exp (s / 2)) =
    (√a)⁻¹ * ((Real.exp (s / 2))⁻¹ * √(psiFun s))
  field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.exp_pos (s / 2)).ne', (Real.sqrt_pos.mpr (psiFun_pos s)).ne']

/-- Inverse frequency `1/Ω` as the rotation average of `1/ν`. -/
def omegaInvXi (a : ℝ) (ξ : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
    (nuXi a (Complex.exp (Complex.I * t) * ξ))⁻¹

/-- Frequency `Ω` in the uniform-rotation chart. -/
def omegaXi (a : ℝ) (ξ : ℂ) : ℝ := (omegaInvXi a ξ)⁻¹

private lemma rot_mem_ball {r : ℝ} {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) r) (t : ℝ) :
    Complex.exp (Complex.I * t) * ξ ∈ Metric.ball (0 : ℂ) r := by
  rw [Metric.mem_ball, dist_zero_right] at hξ ⊢
  rw [norm_mul, show ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I], one_mul]
  exact hξ

theorem omegaInvXi_zero {a : ℝ} (ha : 0 < a) : omegaInvXi a 0 = (√a)⁻¹ := by
  simp [omegaInvXi, nuXi_zero ha]
  field_simp [Real.pi_pos.ne']

private lemma exp_I_periodic (t : ℝ) :
    Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * t) := by
  have h1 : Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) = Complex.I * t + 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma contDiffAt_rot (ξ : ℂ) (t : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ => Complex.exp (Complex.I * p.2) * p.1) (ξ, t) := by
  have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ => Complex.I * Complex.ofRealCLM p.2) (ξ, t) :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (ξ, t) contDiffAt_snd)
  have hexp_c : ContDiffAt ℂ (⊤ : ℕ∞) Complex.exp (Complex.I * Complex.ofRealCLM t) :=
    (Complex.contDiff_exp (n := (⊤ : ℕ∞))).contDiffAt
  have hexp_r : ContDiffAt ℝ (⊤ : ℕ∞) Complex.exp (Complex.I * Complex.ofRealCLM t) :=
    hexp_c.restrict_scalars ℝ
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ => Complex.exp (Complex.I * Complex.ofRealCLM p.2)) (ξ, t) :=
    ContDiffAt.comp (g := Complex.exp) (f := fun p : ℂ × ℝ => Complex.I * Complex.ofRealCLM p.2)
      (ξ, t) hexp_r harg
  exact hexp.mul contDiffAt_fst

theorem omegaInvXi_smooth {a : ℝ} (ha : 0 < a) : SmoothNear (omegaInvXi a) 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (nuXi_smooth a)
  let u := Metric.ball (0 : ℂ) r
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (ξ : ℂ) (t : ℝ) => (nuXi a (Complex.exp (Complex.I * t) * ξ))⁻¹)
      (u ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
    intro ⟨ξ, t⟩ hmem
    have hrot : Complex.exp (Complex.I * t) * ξ ∈ u := rot_mem_ball hmem.1 t
    have hnu : ContDiffAt ℝ (⊤ : ℕ∞) (nuXi a) (Complex.exp (Complex.I * t) * ξ) :=
      (hball (Metric.mem_ball.mp hrot)).of_le (by simp)
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : ℂ × ℝ => nuXi a (Complex.exp (Complex.I * p.2) * p.1)) (ξ, t) :=
      ContDiffAt.comp (g := nuXi a) (f := fun p : ℂ × ℝ => Complex.exp (Complex.I * p.2) * p.1)
        (ξ, t) hnu (contDiffAt_rot ξ t)
    exact (hcomp.inv (nuXi_pos ha _).ne').contDiffWithinAt
  have hi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun ξ : ℂ => ∫ t in (0 : ℝ)..(2 * Real.pi), (nuXi a (Complex.exp (Complex.I * t) * ξ))⁻¹) u :=
    hF.parametric_intervalIntegral Metric.isOpen_ball
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ξ hξ
  have hsm := contDiffAt_infty.mpr fun m =>
    (hi.contDiffAt (Metric.isOpen_ball.mem_nhds hξ)).of_le (by exact_mod_cast le_top)
  exact contDiffAt_const.mul hsm

theorem omegaInvXi_pos_near {a : ℝ} (ha : 0 < a) : ∀ᶠ ξ in 𝓝 (0 : ℂ), 0 < omegaInvXi a ξ := by
  have hc := (omegaInvXi_smooth ha).atBase.continuousAt
  exact hc.eventually (lt_mem_nhds (by rw [omegaInvXi_zero ha]; exact inv_pos.mpr (Real.sqrt_pos.mpr ha)))

theorem omegaInvXi_rotInv (a : ℝ) (θ : ℝ) (ξ : ℂ) :
    omegaInvXi a (Complex.exp (Complex.I * θ) * ξ) = omegaInvXi a ξ := by
  unfold omegaInvXi
  congr 1
  let f : ℝ → ℝ := fun t => (nuXi a (Complex.exp (Complex.I * t) * ξ))⁻¹
  have hp : Function.Periodic f (2 * Real.pi) := fun t => by
    dsimp only [f]; rw [exp_I_periodic]
  have hcomp : ∫ t in (0 : ℝ)..(2 * Real.pi),
      (nuXi a (Complex.exp (Complex.I * t) * (Complex.exp (Complex.I * θ) * ξ)))⁻¹ =
      ∫ t in (0 : ℝ)..(2 * Real.pi), f (t + θ) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [f]
    rw [← mul_assoc, ← Complex.exp_add, show Complex.I * t + Complex.I * θ = Complex.I * ((t + θ : ℝ) : ℂ) by
      push_cast; ring]
  rw [hcomp, intervalIntegral.integral_comp_add_right f θ, zero_add,
    show 2 * Real.pi + θ = θ + 2 * Real.pi by ring, hp.intervalIntegral_add_eq θ 0, zero_add]

theorem omegaXi_zero {a : ℝ} (ha : 0 < a) : omegaXi a 0 = √a := by
  simp [omegaXi, omegaInvXi_zero ha]

theorem omegaXi_pos_near {a : ℝ} (ha : 0 < a) : ∀ᶠ ξ in 𝓝 (0 : ℂ), 0 < omegaXi a ξ := by
  have hc := (omegaInvXi_smooth ha).atBase.continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds (by rw [omegaInvXi_zero ha]; exact inv_pos.mpr (Real.sqrt_pos.mpr ha)))] with ξ hξ
  exact inv_pos.mpr hξ

theorem omegaXi_smooth {a : ℝ} (ha : 0 < a) : SmoothNear (omegaXi a) 0 := by
  have hc := (omegaInvXi_smooth ha).atBase.continuousAt
  have hne := hc.eventually_ne (by rw [omegaInvXi_zero ha]; exact inv_ne_zero (Real.sqrt_pos.mpr ha).ne')
  filter_upwards [omegaInvXi_smooth ha, hne] with ξ hs hn
  exact hs.inv hn

theorem omegaXi_rotInv (a : ℝ) (θ : ℝ) (ξ : ℂ) :
    omegaXi a (Complex.exp (Complex.I * θ) * ξ) = omegaXi a ξ := by
  simp [omegaXi, omegaInvXi_rotInv]

/-- Zero-mean angular phase shift solving `∂_θ A = Ω / ν - 1`. -/
def angleShift (a : ℝ) (ξ : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
    (t - Real.pi) * (omegaXi a (Complex.exp (Complex.I * t) * ξ) /
      nuXi a (Complex.exp (Complex.I * t) * ξ) - 1)

theorem angleShift_zero {a : ℝ} (ha : 0 < a) : angleShift a 0 = 0 := by
  simp [angleShift, omegaXi_zero ha, nuXi_zero ha, div_self (Real.sqrt_pos.mpr ha).ne']

theorem angleShift_smooth {a : ℝ} (ha : 0 < a) : SmoothNear (angleShift a) 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ((nuXi_smooth a).and (omegaXi_smooth ha))
  let u := Metric.ball (0 : ℂ) r
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (ξ : ℂ) (t : ℝ) =>
        (t - Real.pi) * (omegaXi a (Complex.exp (Complex.I * t) * ξ) /
          nuXi a (Complex.exp (Complex.I * t) * ξ) - 1))
      (u ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
    intro ⟨ξ, t⟩ hmem
    have hrot : Complex.exp (Complex.I * t) * ξ ∈ u := rot_mem_ball hmem.1 t
    have hbm := hball (Metric.mem_ball.mp hrot)
    have hmul := contDiffAt_rot ξ t
    have hnu : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ => nuXi a (Complex.exp (Complex.I * p.2) * p.1)) (ξ, t) :=
      ContDiffAt.comp (g := nuXi a) (f := fun p : ℂ × ℝ => Complex.exp (Complex.I * p.2) * p.1)
        (ξ, t) (hbm.1.of_le (by simp)) hmul
    have hom : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ => omegaXi a (Complex.exp (Complex.I * p.2) * p.1)) (ξ, t) :=
      ContDiffAt.comp (g := omegaXi a) (f := fun p : ℂ × ℝ => Complex.exp (Complex.I * p.2) * p.1)
        (ξ, t) (hbm.2.of_le (by simp)) hmul
    exact ((contDiffAt_snd.sub contDiffAt_const).mul
      ((hom.div hnu (nuXi_pos ha _).ne').sub contDiffAt_const)).contDiffWithinAt
  have hi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun ξ : ℂ => ∫ t in (0 : ℝ)..(2 * Real.pi),
        (t - Real.pi) * (omegaXi a (Complex.exp (Complex.I * t) * ξ) /
          nuXi a (Complex.exp (Complex.I * t) * ξ) - 1)) u :=
    hF.parametric_intervalIntegral Metric.isOpen_ball
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ξ hξ
  have hsm := contDiffAt_infty.mpr fun m =>
    (hi.contDiffAt (Metric.isOpen_ball.mem_nhds hξ)).of_le (by exact_mod_cast le_top)
  exact contDiffAt_const.mul hsm

theorem angleShift_rotDeriv {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ξ in 𝓝 (0 : ℂ), HasDerivAt (fun s : ℝ => angleShift a (Complex.exp (Complex.I * s) * ξ))
      (omegaXi a ξ / nuXi a ξ - 1) 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ((nuXi_smooth a).and (omegaXi_smooth ha))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ξ hξ
  let h : ℝ → ℝ := fun t => omegaXi a (Complex.exp (Complex.I * t) * ξ) /
    nuXi a (Complex.exp (Complex.I * t) * ξ) - 1
  have hc : Continuous h := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hrot := rot_mem_ball hξ t
    have hbm := hball (Metric.mem_ball.mp hrot)
    have hmul : ContinuousAt (fun s : ℝ => Complex.exp (Complex.I * s) * ξ) t := by fun_prop
    have hnu : ContinuousAt (fun s : ℝ => nuXi a (Complex.exp (Complex.I * s) * ξ)) t :=
      ContinuousAt.comp (g := nuXi a) (f := fun s : ℝ => Complex.exp (Complex.I * s) * ξ)
        hbm.1.continuousAt hmul
    have hom : ContinuousAt (fun s : ℝ => omegaXi a (Complex.exp (Complex.I * s) * ξ)) t :=
      ContinuousAt.comp (g := omegaXi a) (f := fun s : ℝ => Complex.exp (Complex.I * s) * ξ)
        hbm.2.continuousAt hmul
    exact (hom.div hnu (nuXi_pos ha _).ne').sub continuousAt_const
  have hp : Function.Periodic h (2 * Real.pi) := fun t => by
    dsimp only [h]; rw [exp_I_periodic]
  have hm : ∫ t in (0 : ℝ)..(2 * Real.pi), h t = 0 := by
    have hnu_c : Continuous (fun t : ℝ => (nuXi a (Complex.exp (Complex.I * t) * ξ))⁻¹) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hrot := rot_mem_ball hξ t
      have hmul : ContinuousAt (fun s : ℝ => Complex.exp (Complex.I * s) * ξ) t := by fun_prop
      have hnu : ContinuousAt (fun s : ℝ => nuXi a (Complex.exp (Complex.I * s) * ξ)) t :=
        ContinuousAt.comp (g := nuXi a) (f := fun s : ℝ => Complex.exp (Complex.I * s) * ξ)
          (hball (Metric.mem_ball.mp hrot)).1.continuousAt hmul
      exact hnu.inv₀ (nuXi_pos ha _).ne'
    have hdiv : h = fun t : ℝ => omegaXi a ξ * (nuXi a (Complex.exp (Complex.I * t) * ξ))⁻¹ - 1 := by
      funext t; dsimp only [h]; rw [omegaXi_rotInv, div_eq_mul_inv]
    rw [hdiv, intervalIntegral.integral_sub (hnu_c.intervalIntegrable _ _ |>.const_mul _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hinv_pos : omegaInvXi a ξ ≠ 0 := by
      have hpos : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), (nuXi a (Complex.exp (Complex.I * t) * ξ))⁻¹ := by
        apply intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hnu_c.continuousOn
        · intro t _; exact inv_nonneg.mpr (nuXi_pos ha _).le
        · exact ⟨0, ⟨le_rfl, by linarith [Real.pi_pos]⟩, inv_pos.mpr (nuXi_pos ha _)⟩
      exact (mul_pos (inv_pos.mpr (by linarith [Real.pi_pos])) hpos).ne'
    have hval : ∫ t in (0 : ℝ)..(2 * Real.pi), (nuXi a (Complex.exp (Complex.I * t) * ξ))⁻¹ =
        2 * Real.pi * omegaInvXi a ξ := by
      unfold omegaInvXi
      have hcomm : ∀ t : ℝ, (nuXi a (Complex.exp (Complex.I * t) * ξ))⁻¹ =
          (nuXi a (ξ * Complex.exp (Complex.I * t)))⁻¹ := fun t => by rw [mul_comm]
      have hint_eq : ∫ t in (0 : ℝ)..(2 * Real.pi), (nuXi a (Complex.exp (Complex.I * t) * ξ))⁻¹ =
          ∫ t in (0 : ℝ)..(2 * Real.pi), (nuXi a (ξ * Complex.exp (Complex.I * t)))⁻¹ :=
        intervalIntegral.integral_congr fun t _ => hcomm t
      simp only [hint_eq]
      field_simp [Real.pi_pos.ne']
    rw [hval, omegaXi]
    field_simp [hinv_pos]; ring
  have hprim := angularPrimitive_deriv hc hp hm 0
  have heq : (fun s : ℝ => angleShift a (Complex.exp (Complex.I * s) * ξ)) =
      fun s : ℝ => (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), (t - Real.pi) • h (t + s) := by
    funext s
    simp only [angleShift, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [h]
    rw [← mul_assoc, ← Complex.exp_add, show Complex.I * t + Complex.I * s = Complex.I * ((t + s : ℝ) : ℂ) by
      push_cast; ring]
  rw [heq]
  simpa [h] using hprim

/-- Angle-rectifying change `ξ ↦ w = exp(i A(ξ)) ξ`. -/
def wOfXi (a : ℝ) (ξ : ℂ) : ℂ := Complex.exp (Complex.I * (angleShift a ξ : ℂ)) * ξ

theorem wOfXi_zero (a : ℝ) : wOfXi a 0 = 0 := by simp [wOfXi]

theorem wOfXi_norm (a : ℝ) (ξ : ℂ) : ‖wOfXi a ξ‖ = ‖ξ‖ := by
  simp [wOfXi, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]

theorem wOfXi_smooth {a : ℝ} (ha : 0 < a) : SmoothNear (wOfXi a) 0 := by
  filter_upwards [angleShift_smooth ha] with ξ hξ
  have hc : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.I * (angleShift a z : ℂ)) ξ :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hξ)
  have hexp_c : ContDiffAt ℂ ∞ Complex.exp (Complex.I * (angleShift a ξ : ℂ)) :=
    (Complex.contDiff_exp (n := ∞)).contDiffAt
  have hexp_r : ContDiffAt ℝ ∞ Complex.exp (Complex.I * (angleShift a ξ : ℂ)) :=
    hexp_c.restrict_scalars ℝ
  have hexp : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.exp (Complex.I * (angleShift a z : ℂ))) ξ :=
    ContDiffAt.comp (g := Complex.exp) (f := fun z : ℂ => Complex.I * (angleShift a z : ℂ)) ξ hexp_r hc
  exact hexp.mul contDiffAt_id

theorem wOfXi_fderiv_zero {a : ℝ} (ha : 0 < a) :
    fderiv ℝ (wOfXi a) 0 = ContinuousLinearMap.id ℝ ℂ := by
  apply ContinuousLinearMap.ext; intro v
  have hd : HasDerivAt (fun t : ℝ => wOfXi a (t • v)) (fderiv ℝ (wOfXi a) 0 v) 0 := by
    have h1 : HasFDerivAt (wOfXi a) (fderiv ℝ (wOfXi a) 0) ((0 : ℝ) • v) := by
      simpa using ((wOfXi_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact h1.comp_hasDerivAt 0 h2
  have hsh : DifferentiableAt ℝ (fun t : ℝ => angleShift a (t • v)) 0 := by
    have hd1 : DifferentiableAt ℝ (angleShift a) ((0 : ℝ) • v) := by
      simpa using (angleShift_smooth ha).atBase.differentiableAt (by simp)
    exact DifferentiableAt.comp (g := angleShift a) (f := fun t : ℝ => t • v) 0 hd1
      ((differentiableAt_id : DifferentiableAt ℝ (fun t : ℝ => t) 0).smul_const v)
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (angleShift a (t • v) : ℂ)))
      (Complex.exp (Complex.I * (angleShift a 0 : ℂ)) *
        (Complex.I * Complex.ofRealCLM (deriv (fun t : ℝ => angleShift a (t • v)) 0))) 0 := by
    have hc : HasDerivAt (fun t : ℝ => Complex.I * Complex.ofRealCLM (angleShift a (t • v)))
        (Complex.I * Complex.ofRealCLM (deriv (fun t : ℝ => angleShift a (t • v)) 0)) 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hsh.hasDerivAt).const_mul Complex.I
    refine hc.cexp.congr_deriv ?_
    simp [Complex.ofRealCLM_apply]
  have hprod := hexp.mul (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v)
  have hprod' : HasDerivAt (fun t : ℝ => wOfXi a (t • v)) v 0 := by
    refine hprod.congr_deriv ?_
    simp [angleShift_zero ha]
  exact hd.unique hprod'

theorem wOfXi_pushforward {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ξ in 𝓝 (0 : ℂ),
      fderiv ℝ (wOfXi a) ξ (Complex.I * (nuXi a ξ : ℂ) * ξ) =
        Complex.I * (omegaXi a ξ : ℂ) * wOfXi a ξ := by
  filter_upwards [wOfXi_smooth ha, angleShift_rotDeriv ha] with ξ hsm hrot
  have hlin : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((t * nuXi a ξ : ℝ) : ℂ)) * ξ)
      (Complex.I * (nuXi a ξ : ℂ) * ξ) 0 := by
    have ht : HasDerivAt (fun t : ℝ => (t * nuXi a ξ : ℝ)) (nuXi a ξ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (nuXi a ξ)
    have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 ht).const_mul Complex.I
    simpa [zero_mul, Complex.exp_zero, mul_assoc] using hc.cexp.mul_const ξ
  have hlhs : HasDerivAt (fun t : ℝ => wOfXi a (Complex.exp (Complex.I * ((t * nuXi a ξ : ℝ) : ℂ)) * ξ))
      (fderiv ℝ (wOfXi a) ξ (Complex.I * (nuXi a ξ : ℂ) * ξ)) 0 := by
    have hd : HasFDerivAt (wOfXi a) (fderiv ℝ (wOfXi a) ξ)
        (Complex.exp (Complex.I * (((0 : ℝ) * nuXi a ξ : ℝ) : ℂ)) * ξ) := by
      simpa using (hsm.differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hlin
  have ht_s : HasDerivAt (fun t : ℝ => t * nuXi a ξ) (nuXi a ξ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (nuXi a ξ)
  have hsh : HasDerivAt (fun t : ℝ => angleShift a (Complex.exp (Complex.I * ((t * nuXi a ξ : ℝ) : ℂ)) * ξ))
      (omegaXi a ξ - nuXi a ξ) 0 := by
    have hcomp := (by simpa using hrot : HasDerivAt (fun s : ℝ => angleShift a (Complex.exp (Complex.I * s) * ξ))
      (omegaXi a ξ / nuXi a ξ - 1) ((0 : ℝ) * nuXi a ξ)).comp 0 ht_s
    refine hcomp.congr_deriv ?_
    field_simp [(nuXi_pos ha ξ).ne']
  have hrhs : HasDerivAt (fun t : ℝ =>
      Complex.exp (Complex.I * ((angleShift a (Complex.exp (Complex.I * ((t * nuXi a ξ : ℝ) : ℂ)) * ξ) + t * nuXi a ξ : ℝ) : ℂ)) * ξ)
      (Complex.I * (omegaXi a ξ : ℂ) * wOfXi a ξ) 0 := by
    have hsum := hsh.add ht_s
    have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hsum).const_mul Complex.I
    refine (hc.cexp.mul_const ξ).congr_deriv ?_
    simp only [Function.comp_apply, Pi.add_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, one_mul, add_zero,
      sub_add_cancel, wOfXi]
    ring
  have heq : (fun t : ℝ => wOfXi a (Complex.exp (Complex.I * ((t * nuXi a ξ : ℝ) : ℂ)) * ξ)) =
      fun t : ℝ => Complex.exp (Complex.I * ((angleShift a (Complex.exp (Complex.I * ((t * nuXi a ξ : ℝ) : ℂ)) * ξ) + t * nuXi a ξ : ℝ) : ℂ)) * ξ := by
    funext t
    simp only [wOfXi, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
  rw [heq] at hlhs
  exact hlhs.unique hrhs

theorem xiOfW_exists {a : ℝ} (ha : 0 < a) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ SmoothNear g 0 ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), wOfXi a (g w) = w) ∧
      (∀ᶠ ξ in 𝓝 (0 : ℂ), g (wOfXi a ξ) = ξ) := by
  let F : ℂ × ℂ → ℂ := fun p => wOfXi a p.2 - p.1
  have hF_sm : SmoothNear F (0, 0) := by
    have hto : Tendsto Prod.snd (𝓝 ((0 : ℂ), (0 : ℂ))) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [hto.eventually (wOfXi_smooth ha)] with p hp
    exact (hp.comp p contDiffAt_snd).sub contDiffAt_fst
  have hinv : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℂ ℂ).IsInvertible := by
    have hd : fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℂ ℂ = ContinuousLinearMap.id ℝ ℂ := by
      have hw_d : HasFDerivAt (wOfXi a) (fderiv ℝ (wOfXi a) 0) ((0, 0) : ℂ × ℂ).2 :=
        ((wOfXi_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
      have h1 : HasFDerivAt F ((fderiv ℝ (wOfXi a) 0).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) -
          ContinuousLinearMap.fst ℝ ℂ ℂ) (0, 0) :=
        HasFDerivAt.sub
          (hw_d.comp ((0, 0) : ℂ × ℂ) (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt)
          (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
      rw [h1.fderiv, wOfXi_fderiv_zero ha]
      ext v; simp
    rw [hd]; exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, rfl⟩
  obtain ⟨g, hg⟩ := implicit_near hF_sm (by simp [F, wOfXi_zero]) hinv
  refine ⟨g, hg.initial, hg.smooth, ?_, ?_⟩
  · filter_upwards [hg.solves] with w hw
    exact sub_eq_zero.mp hw
  · have hpair : Tendsto (fun ξ : ℂ => (wOfXi a ξ, ξ)) (𝓝 0) (𝓝 (0, 0)) := by
      have hc : ContinuousAt (fun ξ : ℂ => (wOfXi a ξ, ξ)) 0 :=
        (wOfXi_smooth ha).atBase.continuousAt.prodMk continuousAt_id
      simpa [wOfXi_zero] using hc.tendsto
    filter_upwards [hpair.eventually hg.unique] with ξ hξ
    exact hξ.mp (by simp [F])

/-- Local smooth inverse of `wOfXi a` near `0`. -/
def xiOfW (a : ℝ) : ℂ → ℂ :=
  if h : 0 < a then Classical.choose (xiOfW_exists h) else id

theorem xiOfW_zero {a : ℝ} (ha : 0 < a) : xiOfW a 0 = 0 := by
  simp [xiOfW, ha, (Classical.choose_spec (xiOfW_exists ha)).1]

theorem xiOfW_smooth {a : ℝ} (ha : 0 < a) : SmoothNear (xiOfW a) 0 := by
  simpa [xiOfW, ha] using (Classical.choose_spec (xiOfW_exists ha)).2.1

theorem wOfXi_xiOfW {a : ℝ} (ha : 0 < a) : ∀ᶠ w in 𝓝 (0 : ℂ), wOfXi a (xiOfW a w) = w := by
  simpa [xiOfW, ha] using (Classical.choose_spec (xiOfW_exists ha)).2.2.1

theorem xiOfW_wOfXi {a : ℝ} (ha : 0 < a) : ∀ᶠ ξ in 𝓝 (0 : ℂ), xiOfW a (wOfXi a ξ) = ξ := by
  simpa [xiOfW, ha] using (Classical.choose_spec (xiOfW_exists ha)).2.2.2

/-- Uniform-rotation chart `w(R, Y)` in (5.6). -/
def wChart (a : ℝ) (p : ℝ × ℝ) : ℂ := wOfXi a (xiOf a p)

/-- Local smooth inverse `(R, Y)(w)` of `wChart a`. -/
def fromW (a : ℝ) (w : ℂ) : ℝ × ℝ := fromXi a (xiOfW a w)

theorem wChart_zero (a : ℝ) : wChart a (0, 0) = 0 := by
  simp [wChart, xiOf_zero, wOfXi_zero]

theorem fromW_zero {a : ℝ} (ha : 0 < a) : fromW a 0 = (0, 0) := by
  simp [fromW, xiOfW_zero ha, fromXi_zero]

theorem wChart_smooth {a : ℝ} (ha : 0 < a) : SmoothNear (wChart a) (0, 0) := by
  have ht : Tendsto (xiOf a) (𝓝 (0, 0)) (𝓝 0) := by
    simpa [xiOf_zero] using (xiOf_smooth a).continuous.tendsto (0, 0)
  filter_upwards [ht.eventually (wOfXi_smooth ha)] with p hp
  exact hp.comp p (xiOf_smooth a).contDiffAt

theorem fromW_smooth {a : ℝ} (ha : 0 < a) : SmoothNear (fromW a) 0 := by
  have ht : Tendsto (xiOfW a) (𝓝 0) (𝓝 0) := by
    simpa [xiOfW_zero ha] using (xiOfW_smooth ha).atBase.continuousAt.tendsto
  filter_upwards [xiOfW_smooth ha, ht.eventually (fromXi_smooth a)] with w hw hf
  exact hf.comp w hw

theorem fromW_wChart {a : ℝ} (ha : 0 < a) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), fromW a (wChart a p) = p := by
  have ht : Tendsto (xiOf a) (𝓝 (0, 0)) (𝓝 0) := by
    simpa [xiOf_zero] using (xiOf_smooth a).continuous.tendsto (0, 0)
  filter_upwards [ht.eventually (xiOfW_wOfXi ha), fromXi_xiOf ha] with p h1 h2
  simp [fromW, wChart, h1, h2]

theorem wChart_fromW {a : ℝ} (ha : 0 < a) :
    ∀ᶠ w in 𝓝 (0 : ℂ), wChart a (fromW a w) = w := by
  have ht : Tendsto (xiOfW a) (𝓝 0) (𝓝 0) := by
    simpa [xiOfW_zero ha] using (xiOfW_smooth ha).atBase.continuousAt.tendsto
  filter_upwards [ht.eventually (xiOf_fromXi ha), wOfXi_xiOfW ha] with w h1 h2
  simp [fromW, wChart, h1, h2]

theorem wChart_normSq {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    ‖wChart a p‖ ^ 2 = firstInt a p.1 p.2 := by
  rw [wChart, wOfXi_norm, xiOf_normSq ha]

theorem fromW_firstInt {a : ℝ} (ha : 0 < a) :
    ∀ᶠ w in 𝓝 (0 : ℂ), firstInt a (fromW a w).1 (fromW a w).2 = ‖w‖ ^ 2 := by
  filter_upwards [wChart_fromW ha] with w hw
  rw [← wChart_normSq ha, hw]

theorem fromW_fderiv_zero {a : ℝ} (ha : 0 < a) (w : ℂ) :
    fderiv ℝ (fromW a) 0 w = (2 * w.re, -2 * √a * w.im) := by
  have h1 : HasFDerivAt (wOfXi a) (ContinuousLinearMap.id ℝ ℂ) (xiOfW a 0) := by
    rw [xiOfW_zero ha, ← wOfXi_fderiv_zero ha]
    exact ((wOfXi_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
  have h2 := ((xiOfW_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
  have hid : HasFDerivAt (fun z : ℂ => wOfXi a (xiOfW a z)) (ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id 0).congr_of_eventuallyEq (wOfXi_xiOfW ha)
  have hxiw : fderiv ℝ (xiOfW a) 0 = ContinuousLinearMap.id ℝ ℂ := by
    have := (h1.comp 0 h2).unique hid
    simpa [ContinuousLinearMap.id_comp] using this
  have hxiw_eq : fderiv ℝ (fromW a) 0 = (fderiv ℝ (fromXi a) 0).comp (fderiv ℝ (xiOfW a) 0) := by
    have hfx : HasFDerivAt (fromXi a) (fderiv ℝ (fromXi a) 0) (xiOfW a 0) := by
      rw [xiOfW_zero ha]; exact ((fromXi_smooth a).atBase.differentiableAt (by simp)).hasFDerivAt
    exact (hfx.comp 0 h2).fderiv
  rw [hxiw_eq, hxiw]
  simpa using fromXi_fderiv_zero ha w

theorem wChart_pushforward {a : ℝ} (ha : 0 < a) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)),
      fderiv ℝ (wChart a) p (p.2 + p.1 ^ 2 / 2, -a * p.1) =
        Complex.I * (omegaXi a (wChart a p) : ℂ) * wChart a p := by
  have ht : Tendsto (xiOf a) (𝓝 (0, 0)) (𝓝 0) := by
    simpa [xiOf_zero] using (xiOf_smooth a).continuous.tendsto (0, 0)
  filter_upwards [ht.eventually (wOfXi_smooth ha), ht.eventually (wOfXi_pushforward ha),
    nuXi_xiOf ha] with p hsm hpush hnu
  have hc := (hsm.differentiableAt (by simp)).hasFDerivAt.comp p
    (((xiOf_smooth a).differentiable (by simp) p).hasFDerivAt)
  change ((fderiv ℝ (wOfXi a ∘ xiOf a) p) (p.2 + p.1 ^ 2 / 2, -a * p.1)) = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, xiOf_pushforward ha p, ← hnu, hpush]
  have hnorm : omegaXi a (wChart a p) = omegaXi a (xiOf a p) := by
    simp [wChart, wOfXi, omegaXi_rotInv]
  rw [hnorm]; rfl

theorem fromW_pullback {a : ℝ} (ha : 0 < a) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      fderiv ℝ (fromW a) w (Complex.I * (omegaXi a w : ℂ) * w) =
        ((fromW a w).2 + (fromW a w).1 ^ 2 / 2, -a * (fromW a w).1) := by
  have ht : Tendsto (fromW a) (𝓝 0) (𝓝 (0, 0)) := by
    simpa [fromW_zero ha] using (fromW_smooth ha).atBase.continuousAt.tendsto
  have hid_eq : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)),
      fderiv ℝ (fromW a) (wChart a p) (fderiv ℝ (wChart a) p (p.2 + p.1 ^ 2 / 2, -a * p.1)) =
        (p.2 + p.1 ^ 2 / 2, -a * p.1) := by
    have ht' : Tendsto (wChart a) (𝓝 (0, 0)) (𝓝 0) := by
      simpa [wChart_zero] using (wChart_smooth ha).atBase.continuousAt.tendsto
    filter_upwards [ht'.eventually (fromW_smooth ha), wChart_smooth ha,
      (fromW_wChart ha).eventually_nhds] with p hfw' hwc' heq
    have h1 := (hfw'.differentiableAt (by simp)).hasFDerivAt.comp p
      (hwc'.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => fromW a (wChart a q)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
      (hasFDerivAt_id p).congr_of_eventuallyEq heq
    exact DFunLike.congr_fun (h1.unique h2) (p.2 + p.1 ^ 2 / 2, -a * p.1)
  filter_upwards [ht.eventually hid_eq, ht.eventually (wChart_pushforward ha), wChart_fromW ha]
    with w hid hpush hinv
  rw [hpush, hinv] at hid
  exact hid

/-- Twist expansion (6.9) on the real axis for `1/Ω`. -/
theorem omegaInvXi_real_asymp {a : ℝ} (ha : 0 < a) :
    (fun r : ℝ => omegaInvXi a (r : ℂ) - (√a)⁻¹ * (1 + r ^ 2 / (6 * a)))
      =O[𝓝 (0 : ℝ)] fun r => r ^ 3 := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  obtain ⟨C, hCpos, hC⟩ := invNu_taylor2.exists_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hC.bound.and sInv_smooth)
  refine IsBigO.of_bound ((√a)⁻¹ * C * (2 / √a) ^ 3) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < δ * √a / 2 by positivity)] with r hr
  have hr_bd : (2 / √a) * |r| < δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    have := mul_lt_mul_of_pos_left hr (div_pos two_pos hsa)
    field_simp [hsa.ne'] at this ⊢; linarith
  have hcont_g : Continuous (fun t : ℝ =>
      Real.exp (-sInv (-(2 / √a) * (r * Real.sin t)) / 2) *
        √(psiFun (sInv (-(2 / √a) * (r * Real.sin t))))) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hu_bd : |-(2 / √a) * (r * Real.sin t)| ≤ (2 / √a) * |r| := by
      rw [abs_mul, abs_neg, abs_of_pos (div_pos two_pos hsa), abs_mul]
      calc (2 / √a) * (|r| * |Real.sin t|)
          ≤ (2 / √a) * (|r| * 1) := by gcongr; exact Real.abs_sin_le_one t
        _ = (2 / √a) * |r| := by ring
    have hmem : dist (-(2 / √a) * (r * Real.sin t)) 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs]; exact hu_bd.trans_lt hr_bd
    have hs_ct : ContinuousAt (fun x : ℝ => sInv (-(2 / √a) * (r * Real.sin x))) t :=
      ContinuousAt.comp (g := sInv) (f := fun x : ℝ => -(2 / √a) * (r * Real.sin x))
        (hball hmem).2.continuousAt (by fun_prop)
    have h1 : ContinuousAt (fun x : ℝ => Real.exp (-sInv (-(2 / √a) * (r * Real.sin x)) / 2)) t :=
      ContinuousAt.comp (g := Real.exp) (f := fun x : ℝ => -sInv (-(2 / √a) * (r * Real.sin x)) / 2)
        Real.continuous_exp.continuousAt (hs_ct.neg.div_const 2)
    have h2 : ContinuousAt (fun x : ℝ => √(psiFun (sInv (-(2 / √a) * (r * Real.sin x))))) t :=
      ContinuousAt.comp (g := Real.sqrt) (f := fun x : ℝ => psiFun (sInv (-(2 / √a) * (r * Real.sin x))))
        Real.continuous_sqrt.continuousAt
        (ContinuousAt.comp (g := psiFun) (f := fun x : ℝ => sInv (-(2 / √a) * (r * Real.sin x)))
          psiFun_smooth.continuous.continuousAt hs_ct)
    exact h1.mul h2
  have htrig : (1 + r ^ 2 / (6 * a)) =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (1 - (-(2 / √a) * (r * Real.sin t)) / 6 + (-(2 / √a) * (r * Real.sin t)) ^ 2 / 12) := by
    have hsplit : (fun t : ℝ =>
        1 - (-(2 / √a) * (r * Real.sin t)) / 6 + (-(2 / √a) * (r * Real.sin t)) ^ 2 / 12) =
        fun t : ℝ => (1 : ℝ) + (r / (3 * √a)) * Real.sin t + (r ^ 2 / (3 * a)) * (Real.sin t) ^ 2 := by
      funext t
      have hsa2 : √a * √a = a := Real.mul_self_sqrt ha.le
      field_simp [hsa.ne', ha.ne']
      have hsq : √a ^ 2 = a := Real.sq_sqrt ha.le
      calc (√a * (√a * 6 - -(2 * r * Real.sin t)) * 12 + 2 ^ 2 * r ^ 2 * Real.sin t ^ 2 * 6) * 3 * a
          = √a * r * Real.sin t * a * 72 + √a ^ 2 * a * 216 + r ^ 2 * Real.sin t ^ 2 * a * 72 := by ring
        _ = √a * r * Real.sin t * a * 72 + √a ^ 2 * a * 216 + r ^ 2 * Real.sin t ^ 2 * √a ^ 2 * 72 := by
            rw [hsq]
        _ = √a * 6 * 12 * ((√a * 3 + r * Real.sin t) * a + √a * r ^ 2 * Real.sin t ^ 2) := by ring
    rw [hsplit]
    have hsin : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t = 0 := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := -Real.cos) (a := 0) (b := 2 * Real.pi)
        (fun t _ => by simpa using (Real.hasDerivAt_cos t).neg)
        (Real.continuous_sin.intervalIntegrable 0 (2 * Real.pi))
      rw [this]; simp [Real.cos_two_pi]
    have hsin2 : ∫ t in (0 : ℝ)..(2 * Real.pi), (Real.sin t) ^ 2 = Real.pi := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
        (f := fun t => t / 2 - Real.sin (2 * t) / 4)
        (fun t _ => by
          have hd1 := (hasDerivAt_id t).div_const 2
          have hd2 := ((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).div_const 4
          refine (hd1.sub hd2).congr_deriv ?_
          rw [Real.cos_two_mul', show (Real.sin ^ 2) t = Real.sin t ^ 2 from rfl]
          have hsc := Real.sin_sq_add_cos_sq t
          linarith)
        ((Real.continuous_sin.pow 2).intervalIntegrable 0 (2 * Real.pi))
      simp only [Pi.pow_apply] at this
      rw [this]
      have hs4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
        rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_two_pi]
      rw [hs4]; simp
    have hi_c : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hi_s : IntervalIntegrable (fun t : ℝ => (r / (3 * √a)) * Real.sin t) volume 0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
    have hi_s2 : IntervalIntegrable (fun t : ℝ => (r ^ 2 / (3 * a)) * (Real.sin t) ^ 2) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi_c.add hi_s) hi_s2,
      intervalIntegral.integral_add hi_c hi_s,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hsin, hsin2]
    simp only [sub_zero, smul_eq_mul, mul_one, mul_zero, add_zero]
    field_simp [Real.pi_pos.ne', ha.ne']; ring
  have hsub : omegaInvXi a (r : ℂ) - (√a)⁻¹ * (1 + r ^ 2 / (6 * a)) =
      (√a)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.exp (-sInv (-(2 / √a) * (r * Real.sin t)) / 2) *
          √(psiFun (sInv (-(2 / √a) * (r * Real.sin t)))) -
          (1 - (-(2 / √a) * (r * Real.sin t)) / 6 + (-(2 / √a) * (r * Real.sin t)) ^ 2 / 12))) := by
    have him : ∀ t : ℝ, (Complex.exp (Complex.I * t) * (r : ℂ)).im = r * Real.sin t := by
      intro t
      rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
      simp [Complex.sin_ofReal_re, mul_comm]
    have h1 : omegaInvXi a (r : ℂ) = (√a)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-sInv (-(2 / √a) * (r * Real.sin t)) / 2) *
          √(psiFun (sInv (-(2 / √a) * (r * Real.sin t))))) := by
      unfold omegaInvXi
      simp_rw [nuXi_inv_eq ha, him]
      rw [intervalIntegral.integral_const_mul]; ring
    rw [h1, htrig, ← mul_sub, ← mul_sub, ← intervalIntegral.integral_sub
      (hcont_g.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  rw [hsub, norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hsa.le),
    Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [Real.pi_pos]))]
  have hle : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖Real.exp (-sInv (-(2 / √a) * (r * Real.sin t)) / 2) *
          √(psiFun (sInv (-(2 / √a) * (r * Real.sin t)))) -
          (1 - (-(2 / √a) * (r * Real.sin t)) / 6 + (-(2 / √a) * (r * Real.sin t)) ^ 2 / 12)‖ ≤
        C * (2 / √a) ^ 3 * ‖r ^ 3‖ := by
    intro t _
    let u := -(2 / √a) * (r * Real.sin t)
    have hu_bd : |u| ≤ (2 / √a) * |r| := by
      dsimp only [u]; rw [abs_mul, abs_neg, abs_of_pos (div_pos two_pos hsa), abs_mul]
      calc (2 / √a) * (|r| * |Real.sin t|)
          ≤ (2 / √a) * (|r| * 1) := by gcongr; exact Real.abs_sin_le_one t
        _ = (2 / √a) * |r| := by ring
    have hmem : dist u 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs]; exact hu_bd.trans_lt hr_bd
    have hbd := (hball hmem).1
    have hu3 : ‖u ^ 3‖ ≤ (2 / √a) ^ 3 * ‖r ^ 3‖ := by
      simp only [norm_pow, Real.norm_eq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hu_bd 3
    exact hbd.trans (by
      calc C * ‖u ^ 3‖ ≤ C * ((2 / √a) ^ 3 * ‖r ^ 3‖) := mul_le_mul_of_nonneg_left hu3 hCpos.le
        _ = C * (2 / √a) ^ 3 * ‖r ^ 3‖ := by ring)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simp only [sub_zero, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at hint
  calc (√a)⁻¹ * ((2 * Real.pi)⁻¹ * _)
      ≤ (√a)⁻¹ * ((2 * Real.pi)⁻¹ * (C * (2 / √a) ^ 3 * ‖r ^ 3‖ * (2 * Real.pi))) := by gcongr
    _ = (√a)⁻¹ * C * (2 / √a) ^ 3 * ‖r ^ 3‖ := by field_simp [Real.pi_pos.ne']

theorem omegaXi_real_asymp {a : ℝ} (ha : 0 < a) :
    (fun r : ℝ => omegaXi a (r : ℂ) - (√a - r ^ 2 / (6 * √a)))
      =O[𝓝 (0 : ℝ)] fun r => r ^ 3 := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  obtain ⟨C, hCpos, hC⟩ := (omegaInvXi_real_asymp ha).exists_pos
  have hbd_inv : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), (2 * √a)⁻¹ ≤ omegaInvXi a (r : ℂ) := by
    have hc : ContinuousAt (fun r : ℝ => omegaInvXi a (r : ℂ)) 0 :=
      ContinuousAt.comp (g := omegaInvXi a) (f := fun r : ℝ => (r : ℂ))
        (omegaInvXi_smooth ha).atBase.continuousAt Complex.ofRealCLM.continuous.continuousAt
    have hlt : (2 * √a)⁻¹ < omegaInvXi a (0 : ℂ) := by
      rw [omegaInvXi_zero ha]; field_simp [hsa.ne']; norm_num
    filter_upwards [hc.eventually (lt_mem_nhds hlt)] with r hr
    exact hr.le
  have hpoly : (fun r : ℝ => (√a)⁻¹ * (1 + r ^ 2 / (6 * a)) * (√a - r ^ 2 / (6 * √a)) - 1)
      =O[𝓝 (0 : ℝ)] fun r => r ^ 3 := by
    refine IsBigO.of_bound (1 / (36 * a ^ 2)) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with r hr
    have hr1 : |r| ≤ 1 := by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr; exact hr.le
    have heq : (√a)⁻¹ * (1 + r ^ 2 / (6 * a)) * (√a - r ^ 2 / (6 * √a)) - 1 =
        -(1 / (36 * a ^ 2)) * r ^ 4 := by
      have hsa2 : √a ^ 2 = a := Real.sq_sqrt ha.le
      field_simp [hsa.ne', ha.ne']; rw [hsa2]; ring
    rw [heq, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), norm_pow, norm_pow,
      Real.norm_eq_abs]
    calc 1 / (36 * a ^ 2) * |r| ^ 4 = 1 / (36 * a ^ 2) * (|r| ^ 3 * |r|) := by ring
      _ ≤ 1 / (36 * a ^ 2) * (|r| ^ 3 * 1) := by gcongr
      _ = 1 / (36 * a ^ 2) * |r| ^ 3 := by ring
  obtain ⟨Cp, hCppos, hCp⟩ := hpoly.exists_pos
  refine IsBigO.of_bound (2 * √a * (C * (√a + 1) + Cp)) ?_
  filter_upwards [hC.bound, hCp.bound, hbd_inv, Metric.ball_mem_nhds (0 : ℝ) (show 0 < √a by positivity)] with r h1 h2 hlo hrb
  have hpos : 0 < omegaInvXi a (r : ℂ) := by linarith [inv_pos.mpr (mul_pos two_pos hsa)]
  have hmul_eq : omegaXi a (r : ℂ) - (√a - r ^ 2 / (6 * √a)) =
      -(omegaInvXi a (r : ℂ) - (√a)⁻¹ * (1 + r ^ 2 / (6 * a))) * (√a - r ^ 2 / (6 * √a)) /
        omegaInvXi a (r : ℂ) -
      ((√a)⁻¹ * (1 + r ^ 2 / (6 * a)) * (√a - r ^ 2 / (6 * √a)) - 1) / omegaInvXi a (r : ℂ) := by
    rw [omegaXi]; field_simp [hpos.ne']; ring
  have hr2 : r ^ 2 ≤ a := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hrb
    have := pow_le_pow_left₀ (abs_nonneg r) hrb.le 2
    simpa [sq_abs, Real.sq_sqrt ha.le] using this
  have hfac : |√a - r ^ 2 / (6 * √a)| ≤ √a + 1 := by
    have : 0 ≤ r ^ 2 / (6 * √a) := by positivity
    have hle1 : r ^ 2 / (6 * √a) ≤ √a / 6 := by
      have hsa2 : √a ^ 2 = a := Real.sq_sqrt ha.le
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hr2, hsa2]
    rw [abs_le]; constructor <;> linarith
  rw [hmul_eq]
  have hdiv1 : ‖-(omegaInvXi a (r : ℂ) - (√a)⁻¹ * (1 + r ^ 2 / (6 * a))) * (√a - r ^ 2 / (6 * √a)) /
      omegaInvXi a (r : ℂ)‖ ≤ 2 * √a * (C * (√a + 1)) * ‖r ^ 3‖ := by
    rw [norm_div, norm_mul, norm_neg, Real.norm_of_nonneg hpos.le, Real.norm_eq_abs (√a - _)]
    calc ‖omegaInvXi a (r : ℂ) - _‖ * |√a - _| / omegaInvXi a (r : ℂ)
        ≤ (C * ‖r ^ 3‖) * (√a + 1) / (2 * √a)⁻¹ :=
          div_le_div₀ (by positivity) (mul_le_mul h1 hfac (abs_nonneg _) (by positivity))
            (inv_pos.mpr (by positivity)) hlo
      _ = 2 * √a * (C * (√a + 1)) * ‖r ^ 3‖ := by field_simp [hsa.ne']
  have hdiv2 : ‖((√a)⁻¹ * (1 + r ^ 2 / (6 * a)) * (√a - r ^ 2 / (6 * √a)) - 1) /
      omegaInvXi a (r : ℂ)‖ ≤ 2 * √a * Cp * ‖r ^ 3‖ := by
    rw [norm_div, Real.norm_of_nonneg hpos.le]
    calc _ ≤ Cp * ‖r ^ 3‖ / (2 * √a)⁻¹ := div_le_div₀ (by positivity) h2 (inv_pos.mpr (by positivity)) hlo
      _ = 2 * √a * Cp * ‖r ^ 3‖ := by field_simp [hsa.ne']
  calc _ ≤ _ + _ := norm_sub_le _ _
    _ ≤ 2 * √a * (C * (√a + 1)) * ‖r ^ 3‖ + 2 * √a * Cp * ‖r ^ 3‖ := add_le_add hdiv1 hdiv2
    _ = 2 * √a * (C * (√a + 1) + Cp) * ‖r ^ 3‖ := by ring

theorem omegaSq_exists {a : ℝ} (ha : 0 < a) :
    ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 6 g s) ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), g (‖w‖ ^ 2) = omegaXi a w) ∧
      g 0 = √a ∧ HasDerivAt g (-1 / (6 * √a)) 0 := by
  let f : ℂ × ℝ → ℝ := fun q => omegaXi a q.1
  have hsm : SmoothNear f (0, 0) := by
    have hto : Tendsto Prod.fst (𝓝 ((0 : ℂ), (0 : ℝ))) (𝓝 0) := continuous_fst.tendsto _
    filter_upwards [hto.eventually (omegaXi_smooth ha)] with q hq
    exact hq.comp q contDiffAt_fst
  have hinv : ∀ᶠ q : ℂ × ℝ in 𝓝 (0, 0), ∀ θ : ℝ, f (Complex.exp (Complex.I * θ) * q.1, q.2) = f q :=
    Eventually.of_forall fun q θ => omegaXi_rotInv a θ q.1
  obtain ⟨G, hG_sm, hG_eq⟩ := rotInv_square_contDiff 6 hsm hinv
  let g : ℝ → ℝ := fun s => G (0, s)
  have hg_sm : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 6 g s := by
    have ht : Tendsto (fun s : ℝ => ((0 : ℝ), s)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    filter_upwards [ht.eventually hG_sm] with s hs
    exact hs.comp s (contDiffAt_const.prodMk contDiffAt_id)
  have hg_eq : ∀ᶠ w in 𝓝 (0 : ℂ), g (‖w‖ ^ 2) = omegaXi a w := by
    have ht : Tendsto (fun w : ℂ => (w, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [ht.eventually hG_eq] with w hw
    exact hw
  have hg0 : g 0 = √a := by
    have := hg_eq.self_of_nhds
    simpa [omegaXi_zero ha] using this
  have hgd : HasDerivAt g (-1 / (6 * √a)) 0 := by
    have hd : DifferentiableAt ℝ g 0 := hg_sm.self_of_nhds.differentiableAt (by norm_num)
    have hO : (fun s : ℝ => g s - (√a - s / (6 * √a))) =O[𝓝[>] (0 : ℝ)] fun s => s ^ (3 / 2 : ℝ) := by
      have hsq : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuous_sqrt.continuousAt.tendsto (x := 0)).mono_left nhdsWithin_le_nhds
      have hsqC : Tendsto (fun s : ℝ => ((√s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (Complex.ofRealCLM.continuous.continuousAt.tendsto).comp hsq
      obtain ⟨C, hCpos, hC⟩ := (omegaXi_real_asymp ha).exists_pos
      refine IsBigO.of_bound C ?_
      filter_upwards [self_mem_nhdsWithin, hsq.eventually hC.bound, hsqC.eventually hg_eq] with s hpos hb heq
      have hg_s : g s = omegaXi a (√s : ℂ) := by
        have : ‖(√s : ℂ)‖ ^ 2 = s := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le]
        rwa [this] at heq
      rw [hg_s]
      have hsqrt_sq : √s ^ 2 = s := Real.sq_sqrt hpos.le
      rw [hsqrt_sq] at hb
      have hpow : ‖√s ^ 3‖ = ‖s ^ (3 / 2 : ℝ)‖ := by
        rw [Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3),
          Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        norm_num
      rwa [hpow] at hb
    have hslope : Tendsto (fun s : ℝ => (g s - g 0) / s) (𝓝[>] 0) (𝓝 (-1 / (6 * √a))) := by
      obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
      have hrem : Tendsto (fun s : ℝ => (g s - (√a - s / (6 * √a))) / s) (𝓝[>] 0) (𝓝 0) := by
        have ht0 : Tendsto (fun s : ℝ => C * √s) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun s : ℝ => C * √s) := continuous_const.mul Real.continuous_sqrt
          have ht' : Tendsto (fun s : ℝ => C * √s) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
          exact ht'.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ ht0
        filter_upwards [self_mem_nhdsWithin, hC.bound] with s hpos hb
        rw [norm_div, Real.norm_of_nonneg hpos.le]
        calc ‖g s - (√a - s / (6 * √a))‖ / s
            ≤ C * ‖s ^ (3 / 2 : ℝ)‖ / s := div_le_div_of_nonneg_right hb hpos.le
          _ = C * √s := by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Real.sqrt_eq_rpow]
              have : s ^ (3 / 2 : ℝ) = s ^ (1 / 2 : ℝ) * s := by
                rw [← Real.rpow_add_one hpos.ne']; norm_num
              rw [this]; field_simp [hpos.ne']
      have hsum := hrem.add_const (-1 / (6 * √a))
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hpos
      rw [hg0]; field_simp [hpos.ne']; ring
    have hslope2 : Tendsto (fun s : ℝ => (g s - g 0) / s) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
      have := (hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt).mono_left
        (nhdsWithin_mono (0 : ℝ) fun s (hs : s ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hs)
      simpa [smul_eq_mul, inv_mul_eq_div] using this
    have heq := tendsto_nhds_unique hslope2 hslope
    exact heq ▸ hd.hasDerivAt
  exact ⟨g, hg_sm, hg_eq, hg0, hgd⟩

/-- Frequency `Ω` as a `C^6` function of `I = ‖w‖^2`. -/
def omegaSq (a : ℝ) : ℝ → ℝ :=
  if h : 0 < a then Classical.choose (omegaSq_exists h) else fun _ => 0

theorem omegaSq_contDiff {a : ℝ} (ha : 0 < a) : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 6 (omegaSq a) s := by
  simpa [omegaSq, ha] using (Classical.choose_spec (omegaSq_exists ha)).1

theorem omegaSq_eq {a : ℝ} (ha : 0 < a) : ∀ᶠ w in 𝓝 (0 : ℂ), omegaSq a (‖w‖ ^ 2) = omegaXi a w := by
  simpa [omegaSq, ha] using (Classical.choose_spec (omegaSq_exists ha)).2.1

theorem omegaSq_zero {a : ℝ} (ha : 0 < a) : omegaSq a 0 = √a := by
  simpa [omegaSq, ha] using (Classical.choose_spec (omegaSq_exists ha)).2.2.1

/-- Twist condition (6.9): `Ω'(0) = -1 / (6 √a)`. -/
theorem omegaSq_deriv_zero {a : ℝ} (ha : 0 < a) : HasDerivAt (omegaSq a) (-1 / (6 * √a)) 0 := by
  simpa [omegaSq, ha] using (Classical.choose_spec (omegaSq_exists ha)).2.2.2

end ToralFSN
