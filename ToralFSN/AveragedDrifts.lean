module

public import ToralFSN.CentreChart
public import ToralFSN.ScaledMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics MeasureTheory Real
open scoped ContDiff
namespace ToralFSN

set_option linter.unusedSectionVars false

/-- Uniform rotation average `(2π)⁻¹ ∫₀^{2π} f(e^{it} w) dt` on a Banach space. -/
def rotAvg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℂ → E) (w : ℂ) : E :=
  (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * t) * w)

private lemma rot_mem_ball' {r : ℝ} {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r) (t : ℝ) :
    Complex.exp (Complex.I * t) * w ∈ Metric.ball (0 : ℂ) r := by
  rw [Metric.mem_ball, dist_zero_right] at hw ⊢
  rw [norm_mul, show ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I], one_mul]
  exact hw

private lemma exp_I_periodic' (t : ℝ) :
    Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * t) := by
  have h1 : Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) = Complex.I * t + 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma contDiffAt_rot' (w : ℂ) (t : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ => Complex.exp (Complex.I * p.2) * p.1) (w, t) := by
  have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ => Complex.I * Complex.ofRealCLM p.2) (w, t) :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (w, t) contDiffAt_snd)
  have hexp_c : ContDiffAt ℂ (⊤ : ℕ∞) Complex.exp (Complex.I * Complex.ofRealCLM t) :=
    (Complex.contDiff_exp (n := (⊤ : ℕ∞))).contDiffAt
  have hexp_r : ContDiffAt ℝ (⊤ : ℕ∞) Complex.exp (Complex.I * Complex.ofRealCLM t) :=
    hexp_c.restrict_scalars ℝ
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ => Complex.exp (Complex.I * Complex.ofRealCLM p.2)) (w, t) :=
    ContDiffAt.comp (g := Complex.exp) (f := fun p : ℂ × ℝ => Complex.I * Complex.ofRealCLM p.2)
      (w, t) hexp_r harg
  exact hexp.mul contDiffAt_fst

theorem rotAvg_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : E) (w : ℂ) : rotAvg (fun _ => c) w = c := by
  unfold rotAvg
  rw [intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne'), one_smul]

theorem rotAvg_rotInv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℂ → E) (θ : ℝ) (w : ℂ) :
    rotAvg f (Complex.exp (Complex.I * θ) * w) = rotAvg f w := by
  unfold rotAvg
  congr 1
  let g : ℝ → E := fun t => f (Complex.exp (Complex.I * t) * w)
  have hp : Function.Periodic g (2 * Real.pi) := fun t => by
    dsimp only [g]; rw [exp_I_periodic']
  have hcomp : ∫ t in (0 : ℝ)..(2 * Real.pi),
      f (Complex.exp (Complex.I * t) * (Complex.exp (Complex.I * θ) * w)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), g (t + θ) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [g]
    rw [← mul_assoc, ← Complex.exp_add, show Complex.I * t + Complex.I * θ = Complex.I * ((t + θ : ℝ) : ℂ) by
      push_cast; ring]
  rw [hcomp, intervalIntegral.integral_comp_add_right g θ, zero_add,
    show 2 * Real.pi + θ = θ + 2 * Real.pi by ring, hp.intervalIntegral_add_eq θ 0, zero_add]

theorem rotAvg_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℂ → E} (hf : SmoothNear f 0) : SmoothNear (rotAvg f) 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hf
  let u := Metric.ball (0 : ℂ) r
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (w : ℂ) (t : ℝ) => f (Complex.exp (Complex.I * t) * w))
      (u ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
    intro ⟨w, t⟩ hmem
    have hrot := rot_mem_ball' hmem.1 t
    have hsm : ContDiffAt ℝ (⊤ : ℕ∞) f (Complex.exp (Complex.I * t) * w) :=
      (hball (Metric.mem_ball.mp hrot)).of_le (by simp)
    exact (ContDiffAt.comp (g := f) (f := fun p : ℂ × ℝ => Complex.exp (Complex.I * p.2) * p.1)
      (w, t) hsm (contDiffAt_rot' w t)).contDiffWithinAt
  have hi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℂ => ∫ t in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * t) * w)) u :=
    hF.parametric_intervalIntegral Metric.isOpen_ball
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
  have hsm := contDiffAt_infty.mpr fun m =>
    (hi.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).of_le (by exact_mod_cast le_top)
  exact contDiffAt_const.smul hsm

private lemma rot_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {r : ℝ} {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r)
    (hball : ∀ z ∈ Metric.ball (0 : ℂ) r, ContinuousAt f z) :
    Continuous (fun t : ℝ => f (Complex.exp (Complex.I * t) * w)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hrot := rot_mem_ball' hw t
  have hmul : ContinuousAt (fun s : ℝ => Complex.exp (Complex.I * s) * w) t := by fun_prop
  exact ContinuousAt.comp (g := f) (f := fun s : ℝ => Complex.exp (Complex.I * s) * w)
    (hball _ hrot) hmul

theorem rotAvg_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℂ → E} (hf : SmoothNear f 0) (hg : SmoothNear g 0) :
    ∀ᶠ w in 𝓝 (0 : ℂ), rotAvg (fun z => f z + g z) w = rotAvg f w + rotAvg g w := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hf.and hg)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
  have hcf := rot_continuous hw (fun z hz => (hball (Metric.mem_ball.mp hz)).1.continuousAt)
  have hcg := rot_continuous hw (fun z hz => (hball (Metric.mem_ball.mp hz)).2.continuousAt)
  unfold rotAvg
  rw [intervalIntegral.integral_add (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _), smul_add]

theorem rotAvg_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℂ → E} (hf : SmoothNear f 0) (hg : SmoothNear g 0) :
    ∀ᶠ w in 𝓝 (0 : ℂ), rotAvg (fun z => f z - g z) w = rotAvg f w - rotAvg g w := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hf.and hg)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
  have hcf := rot_continuous hw (fun z hz => (hball (Metric.mem_ball.mp hz)).1.continuousAt)
  have hcg := rot_continuous hw (fun z hz => (hball (Metric.mem_ball.mp hz)).2.continuousAt)
  unfold rotAvg
  rw [intervalIntegral.integral_sub (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _), smul_sub]

theorem rotAvg_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : ℝ) (f : ℂ → E) (w : ℂ) :
    rotAvg (fun z => c • f z) w = c • rotAvg f w := by
  unfold rotAvg
  rw [intervalIntegral.integral_smul, smul_comm]

theorem rotAvg_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℂ → E} (heq : ∀ᶠ z in 𝓝 (0 : ℂ), f z = g z) :
    ∀ᶠ w in 𝓝 (0 : ℂ), rotAvg f w = rotAvg g w := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp heq
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
  unfold rotAvg
  congr 1
  exact intervalIntegral.integral_congr fun t _ => hball (Metric.mem_ball.mp (rot_mem_ball' hw t))

/-- Lie derivative along the planar centre vector field `W = (Y + R^2/2, -a R)`. -/
def lieW (a : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (p.2 + p.1 ^ 2 / 2, -a * p.1)

/-- Averaging the Lie derivative of any smooth function along `W` yields zero. -/
theorem rotAvg_lieDeriv_zero {a : ℝ} (ha : 0 < a) {F : ℝ × ℝ → ℝ} (hF : SmoothNear F 0) :
    ∀ᶠ w in 𝓝 (0 : ℂ), rotAvg (fun z => lieW a F (fromW a z)) w = 0 := by
  have hfw_t : Tendsto (fromW a) (𝓝 0) (𝓝 (0, 0)) := by
    simpa [fromW_zero ha] using (fromW_smooth ha).atBase.continuousAt.tendsto
  have hall : ∀ᶠ z in 𝓝 (0 : ℂ),
      ContDiffAt ℝ ∞ (fromW a) z ∧ ContDiffAt ℝ ∞ F (fromW a z) ∧
      0 < omegaXi a z ∧
      fderiv ℝ (fromW a) z (Complex.I * (omegaXi a z : ℂ) * z) =
        ((fromW a z).2 + (fromW a z).1 ^ 2 / 2, -a * (fromW a z).1) := by
    filter_upwards [fromW_smooth ha, hfw_t.eventually hF, omegaXi_pos_near ha, fromW_pullback ha]
      with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hall
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
  let φ : ℝ → ℝ := fun t => F (fromW a (Complex.exp (Complex.I * t) * w))
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      ((omegaXi a w)⁻¹ * lieW a F (fromW a (Complex.exp (Complex.I * t) * w))) t := by
    intro t
    have hrot := rot_mem_ball' hw t
    have hbt := hball (Metric.mem_ball.mp hrot)
    have hrot_d : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * s) * w)
        (Complex.I * (Complex.exp (Complex.I * t) * w)) t := by
      have harg : HasDerivAt (fun s : ℝ => Complex.I * Complex.ofRealCLM s) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul Complex.I
      have hce : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * s))
          (Complex.exp (Complex.I * t) * Complex.I) t := by
        refine (harg.cexp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
        · simp [Complex.ofRealCLM_apply]
        · simp [Complex.ofRealCLM_apply]
      simpa [mul_assoc, mul_left_comm] using hce.mul_const w
    have hfw_d : HasFDerivAt (fromW a) (fderiv ℝ (fromW a) (Complex.exp (Complex.I * t) * w))
        (Complex.exp (Complex.I * t) * w) := (hbt.1.differentiableAt (by simp)).hasFDerivAt
    have hF_d : HasFDerivAt F (fderiv ℝ F (fromW a (Complex.exp (Complex.I * t) * w)))
        (fromW a (Complex.exp (Complex.I * t) * w)) := (hbt.2.1.differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hF_d.comp _ hfw_d).comp_hasDerivAt t hrot_d
    refine hcomp.congr_deriv ?_
    have hom_eq : omegaXi a (Complex.exp (Complex.I * t) * w) = omegaXi a w := omegaXi_rotInv a t w
    have hvec : Complex.I * (Complex.exp (Complex.I * t) * w) =
        (omegaXi a w)⁻¹ • (Complex.I * (omegaXi a (Complex.exp (Complex.I * t) * w) : ℂ) *
          (Complex.exp (Complex.I * t) * w)) := by
      rw [hom_eq, Complex.real_smul, Complex.ofReal_inv]
      have hne : (omegaXi a w : ℂ) ≠ 0 := by exact_mod_cast (hball (Metric.mem_ball.mp hw)).2.2.1.ne'
      field_simp [hne]
    rw [ContinuousLinearMap.comp_apply, hvec, map_smul, hbt.2.2.2, map_smul, smul_eq_mul]
    rfl
  have hcont : Continuous (fun t : ℝ =>
      (omegaXi a w)⁻¹ * lieW a F (fromW a (Complex.exp (Complex.I * t) * w))) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hrot := rot_mem_ball' hw t
    have hbt := hball (Metric.mem_ball.mp hrot)
    have hfw_ct : ContinuousAt (fun s : ℝ => fromW a (Complex.exp (Complex.I * s) * w)) t :=
      ContinuousAt.comp (g := fromW a) (f := fun s : ℝ => Complex.exp (Complex.I * s) * w)
        hbt.1.continuousAt (by fun_prop)
    have hfd_ct : ContinuousAt (fun s : ℝ => fderiv ℝ F (fromW a (Complex.exp (Complex.I * s) * w))) t :=
      ContinuousAt.comp (g := fderiv ℝ F) (f := fun s : ℝ => fromW a (Complex.exp (Complex.I * s) * w))
        (hbt.2.1.fderiv_right (m := 0) (by simp)).continuousAt hfw_ct
    have hvel_ct : ContinuousAt (fun s : ℝ =>
        ((fromW a (Complex.exp (Complex.I * s) * w)).2 + (fromW a (Complex.exp (Complex.I * s) * w)).1 ^ 2 / 2,
          -a * (fromW a (Complex.exp (Complex.I * s) * w)).1)) t :=
      (hfw_ct.snd.add ((hfw_ct.fst.pow 2).div_const 2)).prodMk (continuousAt_const.mul hfw_ct.fst)
    exact continuousAt_const.mul (hfd_ct.clm_apply hvel_ct)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (fun t _ => hderiv t) (hcont.intervalIntegrable 0 (2 * Real.pi))
  have hper : φ (2 * Real.pi) = φ 0 := by
    dsimp only [φ]
    have h1 := exp_I_periodic' 0
    simp only [zero_add] at h1
    rw [h1]
  rw [hper, sub_self, intervalIntegral.integral_const_mul] at hint
  have hne : (omegaXi a w)⁻¹ ≠ 0 := inv_ne_zero (hball (Metric.mem_ball.mp hw)).2.2.1.ne'
  have hz : ∫ t in (0 : ℝ)..(2 * Real.pi), lieW a F (fromW a (Complex.exp (Complex.I * t) * w)) = 0 :=
    (mul_eq_zero.mp hint).resolve_left hne
  simp [rotAvg, hz]

private lemma lieW_eq_deriv {a : ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) {v : ℝ}
    (hd : HasDerivAt (fun t : ℝ => F (p + t • (p.2 + p.1 ^ 2 / 2, -a * p.1))) v 0) :
    lieW a F p = v := by
  let vel : ℝ × ℝ := (p.2 + p.1 ^ 2 / 2, -a * p.1)
  have h1 : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • vel) := by
    simpa using (hF.differentiable (by simp) p).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => p + t • vel) vel 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vel).const_add p
  exact (h1.comp_hasDerivAt 0 h2).unique hd

private lemma smooth_fromW_fn {a : ℝ} (ha : 0 < a) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    SmoothNear (fun z => F (fromW a z)) 0 := by
  filter_upwards [fromW_smooth ha] with z hz
  exact hF.contDiffAt.comp z hz

theorem rotAvg_Y {a : ℝ} (ha : 0 < a) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      rotAvg (fun z => (fromW a z).2) w = -(1 / 2 : ℝ) * rotAvg (fun z => (fromW a z).1 ^ 2) w := by
  let F : ℝ × ℝ → ℝ := fun p => p.1
  have hF : ContDiff ℝ ∞ F := contDiff_fst
  have hlie : ∀ p : ℝ × ℝ, lieW a F p = p.2 + p.1 ^ 2 / 2 := fun p => by
    refine lieW_eq_deriv hF p ?_
    simpa [F] using ((hasDerivAt_id (0 : ℝ)).mul_const (p.2 + p.1 ^ 2 / 2)).const_add p.1
  have hsmY : SmoothNear (fun z => (fromW a z).2) 0 := smooth_fromW_fn ha contDiff_snd
  have hsmR2 : SmoothNear (fun z => (fromW a z).1 ^ 2) 0 := smooth_fromW_fn ha (contDiff_fst.pow 2)
  filter_upwards [rotAvg_lieDeriv_zero ha (Eventually.of_forall fun p => hF.contDiffAt),
    rotAvg_add hsmY (hsmR2.mono fun z hz => hz.div_const 2)] with w hz hadd
  simp_rw [hlie] at hz
  rw [hadd] at hz
  have hdiv : rotAvg (fun z => (fromW a z).1 ^ 2 / 2) w =
      (1 / 2 : ℝ) * rotAvg (fun z => (fromW a z).1 ^ 2) w := by
    have : (fun z => (fromW a z).1 ^ 2 / 2) = fun z => (1 / 2 : ℝ) • ((fromW a z).1 ^ 2) := by
      funext z; simp [smul_eq_mul]; ring
    rw [this, rotAvg_smul, smul_eq_mul]
  rw [hdiv] at hz; linarith

theorem rotAvg_EY {a : ℝ} (ha : 0 < a) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).2) w =
        (1 / 2 : ℝ) * rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2) w := by
  let F : ℝ × ℝ → ℝ := fun p => Real.exp (p.2 / a) * p.1
  have hF : ContDiff ℝ ∞ F := (Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul contDiff_fst
  have hlie : ∀ p : ℝ × ℝ, lieW a F p =
      Real.exp (p.2 / a) * p.2 - (1 / 2 : ℝ) * (Real.exp (p.2 / a) * p.1 ^ 2) := fun p => by
    refine lieW_eq_deriv hF p ?_
    have hp1 : HasDerivAt (fun t : ℝ => p.1 + t * (p.2 + p.1 ^ 2 / 2)) (p.2 + p.1 ^ 2 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add p.1
    have hp2 : HasDerivAt (fun t : ℝ => p.2 + t * (-a * p.1)) (-a * p.1) 0 :=
      by simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (-a * p.1)).const_add p.2
    have hexp := (hp2.div_const a).exp
    refine (hexp.mul hp1).congr_deriv ?_
    simp only [zero_mul, add_zero]; field_simp [ha.ne']; ring
  have h1 : SmoothNear (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).2) 0 :=
    smooth_fromW_fn ha ((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul contDiff_snd)
  have h2 : SmoothNear (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2) 0 :=
    smooth_fromW_fn ha ((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul (contDiff_fst.pow 2))
  filter_upwards [rotAvg_lieDeriv_zero ha (Eventually.of_forall fun p => hF.contDiffAt),
    rotAvg_sub h1 (h2.mono fun z hz => contDiffAt_const.mul hz)] with w hz hsub
  simp_rw [hlie] at hz
  rw [hsub, show rotAvg (fun z => (1 / 2 : ℝ) * (Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2)) w =
    (1 / 2 : ℝ) * rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2) w from
    rotAvg_smul (1 / 2) _ w] at hz
  linarith

theorem rotAvg_ER2Y {a : ℝ} (ha : 0 < a) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2 * (fromW a z).2) w =
        -(1 / 6 : ℝ) * rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 4) w := by
  let F : ℝ × ℝ → ℝ := fun p => Real.exp (p.2 / a) * p.1 ^ 3
  have hF : ContDiff ℝ ∞ F := (Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul (contDiff_fst.pow 3)
  have hlie : ∀ p : ℝ × ℝ, lieW a F p =
      (3 : ℝ) * (Real.exp (p.2 / a) * p.1 ^ 2 * p.2) +
        (1 / 2 : ℝ) * (Real.exp (p.2 / a) * p.1 ^ 4) := fun p => by
    refine lieW_eq_deriv hF p ?_
    have hp1 : HasDerivAt (fun t : ℝ => p.1 + t * (p.2 + p.1 ^ 2 / 2)) (p.2 + p.1 ^ 2 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add p.1
    have hp2 : HasDerivAt (fun t : ℝ => p.2 + t * (-a * p.1)) (-a * p.1) 0 :=
      by simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (-a * p.1)).const_add p.2
    have hexp := (hp2.div_const a).exp
    have hp13 := (hp1.mul hp1).mul hp1
    have hp13' : HasDerivAt (fun t : ℝ => (p.1 + t * (p.2 + p.1 ^ 2 / 2)) ^ 3)
        (3 * p.1 ^ 2 * (p.2 + p.1 ^ 2 / 2)) 0 :=
      (hp13.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        dsimp only [Pi.mul_apply]; ring)).congr_deriv (by dsimp only [Pi.mul_apply]; ring)
    refine (hexp.mul hp13').congr_deriv ?_
    simp only [zero_mul, add_zero]; field_simp [ha.ne']; ring
  have h1 : SmoothNear (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2 * (fromW a z).2) 0 :=
    smooth_fromW_fn ha (((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul (contDiff_fst.pow 2)).mul contDiff_snd)
  have h2 : SmoothNear (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 4) 0 :=
    smooth_fromW_fn ha ((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul (contDiff_fst.pow 4))
  filter_upwards [rotAvg_lieDeriv_zero ha (Eventually.of_forall fun p => hF.contDiffAt),
    rotAvg_add (h1.mono fun z hz => contDiffAt_const.mul hz) (h2.mono fun z hz => contDiffAt_const.mul hz)] with w hz hadd
  simp_rw [hlie] at hz
  rw [hadd,
    show rotAvg (fun z => (3 : ℝ) * (Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2 * (fromW a z).2)) w =
      3 * rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2 * (fromW a z).2) w from
      rotAvg_smul 3 _ w,
    show rotAvg (fun z => (1 / 2 : ℝ) * (Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 4)) w =
      (1 / 2 : ℝ) * rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 4) w from
      rotAvg_smul (1 / 2) _ w] at hz
  linarith

theorem rotAvg_EY2 {a : ℝ} (ha : 0 < a) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).2 ^ 2) w =
        a * rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2) w +
          (1 / 2 : ℝ) * rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2 * (fromW a z).2) w := by
  let F : ℝ × ℝ → ℝ := fun p => Real.exp (p.2 / a) * p.1 * p.2
  have hF : ContDiff ℝ ∞ F := ((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul contDiff_fst).mul contDiff_snd
  have hlie : ∀ p : ℝ × ℝ, lieW a F p =
      Real.exp (p.2 / a) * p.2 ^ 2 -
        (1 / 2 : ℝ) * (Real.exp (p.2 / a) * p.1 ^ 2 * p.2) -
        a * (Real.exp (p.2 / a) * p.1 ^ 2) := fun p => by
    refine lieW_eq_deriv hF p ?_
    have hp1 : HasDerivAt (fun t : ℝ => p.1 + t * (p.2 + p.1 ^ 2 / 2)) (p.2 + p.1 ^ 2 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add p.1
    have hp2 : HasDerivAt (fun t : ℝ => p.2 + t * (-a * p.1)) (-a * p.1) 0 :=
      by simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (-a * p.1)).const_add p.2
    have hexp := (hp2.div_const a).exp
    refine ((hexp.mul hp1).mul hp2).congr_deriv ?_
    dsimp only [Pi.mul_apply]; simp only [zero_mul, add_zero]; field_simp [ha.ne']; ring
  have h1 : SmoothNear (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).2 ^ 2) 0 :=
    smooth_fromW_fn ha ((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul (contDiff_snd.pow 2))
  have h2 : SmoothNear (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2 * (fromW a z).2) 0 :=
    smooth_fromW_fn ha (((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul (contDiff_fst.pow 2)).mul contDiff_snd)
  have h3 : SmoothNear (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2) 0 :=
    smooth_fromW_fn ha ((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul (contDiff_fst.pow 2))
  have h12 : SmoothNear (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).2 ^ 2 -
      (1 / 2 : ℝ) * (Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2 * (fromW a z).2)) 0 := by
    filter_upwards [h1, h2] with z ha1 ha2
    exact ha1.sub (contDiffAt_const.mul ha2)
  filter_upwards [rotAvg_lieDeriv_zero ha (Eventually.of_forall fun p => hF.contDiffAt),
    rotAvg_sub h12 (h3.mono fun _ h => contDiffAt_const.mul h),
    rotAvg_sub h1 (h2.mono fun _ h => contDiffAt_const.mul h)] with w hz hsub hsub1
  simp_rw [hlie] at hz
  rw [hsub, hsub1] at hz
  have hs1 : rotAvg (fun z => (1 / 2 : ℝ) * (Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2 * (fromW a z).2)) w =
      (1 / 2 : ℝ) * rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2 * (fromW a z).2) w :=
    rotAvg_smul (1 / 2 : ℝ) _ w
  have hs2 : rotAvg (fun z => a * (Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2)) w =
      a * rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2) w :=
    rotAvg_smul a _ w
  rw [hs1, hs2] at hz
  linarith

/-- Explicit derivative of the first integral `firstInt a`. -/
theorem firstInt_fderiv {a : ℝ} (ha : 0 < a) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => firstInt a q.1 q.2) p v =
      (Real.exp (p.2 / a) / 2) * (p.1 * v.1 + ((p.2 + p.1 ^ 2 / 2) / a) * v.2) := by
  have hF : ContDiff ℝ ∞ (fun q : ℝ × ℝ => firstInt a q.1 q.2) := by
    unfold firstInt; fun_prop
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => firstInt a q.1 q.2)
      (fderiv ℝ (fun q : ℝ × ℝ => firstInt a q.1 q.2) p) (p + (0 : ℝ) • v) := by
    simpa using (hF.differentiable (by simp) p).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hp1 : HasDerivAt (fun t : ℝ => p.1 + t * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
  have hp2 : HasDerivAt (fun t : ℝ => p.2 + t * v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
  have hexp := (hp2.div_const a).exp
  have hpoly := ((hp1.mul hp1).add (hp2.const_mul 2)).sub_const (2 * a)
  have htot := ((hexp.mul hpoly).add_const (2 * a)).const_mul (1 / 4 : ℝ)
  have htot' : HasDerivAt ((fun q : ℝ × ℝ => firstInt a q.1 q.2) ∘ fun t : ℝ => p + t • v)
      (Real.exp (p.2 / a) / 2 * (p.1 * v.1 + (p.2 + p.1 ^ 2 / 2) / a * v.2)) 0 := by
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · dsimp only [Function.comp_def, Pi.mul_apply, Pi.add_apply, firstInt]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    · dsimp only [Pi.mul_apply, Pi.add_apply]; simp only [zero_mul, add_zero]; field_simp [ha.ne']; ring
  exact (h1.comp_hasDerivAt 0 h2).unique htot'

/-- Lemma 5.1, equation (5.7) (first identity): averaged radial drift `⟨dI(N)⟩`. -/
theorem avgDriftI {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (ha : 0 < cf.a) (v Z : ℝ) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      rotAvg (fun z =>
        let p := fromW cf.a z
        let n := fieldN ret.K cf v (p.1, p.2, Z)
        fderiv ℝ (fun q : ℝ × ℝ => firstInt cf.a q.1 q.2) p (n.1, n.2.1)) w =
      (1 / 2 : ℝ) * (cf.rho * v + cf.e * Z / cf.a) *
          rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 2) w +
        (cf.γ / (6 * cf.a)) *
          rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 4) w := by
  have lay := hyp.matching ret
  have hcc : (thirdDiff ret.K 0 xUnit xUnit xUnit).1 = 1 + (second ret.K 0 xUnit yUnit).1 :=
    lay.cubicCancel
  have hg2 : (second ret.K 0 xUnit xUnit).2.1 = 2 * cf.γ + dy ret.K := by
    simpa using congrArg (fun u : Sect => u.2.1) (hyp.secondXX ret)
  let a := cf.a
  let D1 := dy ret.K + a / 2
  let α := (second ret.K 0 xUnit yUnit).1
  let χ := (thirdDiff ret.K 0 xUnit xUnit xUnit).1 / 6
  let g2 := (second ret.K 0 xUnit xUnit).2.1 / 2
  let fR2 : ℂ → ℝ := fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2
  let fR4 : ℂ → ℝ := fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 4
  let fY : ℂ → ℝ := fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).2
  let fR2Y : ℂ → ℝ := fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2 * (fromW a z).2
  let fY2 : ℂ → ℝ := fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).2 ^ 2
  have sR2 : SmoothNear fR2 0 := smooth_fromW_fn ha ((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul (contDiff_fst.pow 2))
  have sR4 : SmoothNear fR4 0 := smooth_fromW_fn ha ((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul (contDiff_fst.pow 4))
  have sY : SmoothNear fY 0 := smooth_fromW_fn ha ((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul contDiff_snd)
  have sR2Y : SmoothNear fR2Y 0 := smooth_fromW_fn ha (((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul (contDiff_fst.pow 2)).mul contDiff_snd)
  have sY2 : SmoothNear fY2 0 := smooth_fromW_fn ha ((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul (contDiff_snd.pow 2))
  let cR2 := (1 / 2 : ℝ) * (cf.rho * v - D1 + cf.e * Z / (2 * a))
  let cR4 := (1 / 2 : ℝ) * (χ - 1 / 4 + (g2 + a / 4) / (2 * a))
  let cY := (1 / 2 : ℝ) * (cf.e * Z / a)
  let cR2Y := (1 / 2 : ℝ) * (α - 1 / 2 + (g2 + a / 4) / a + D1 / (2 * a))
  let cY2 := (1 / 2 : ℝ) * (D1 / a)
  have hexpand : ∀ z : ℂ,
      (let p := fromW a z; let n := fieldN ret.K cf v (p.1, p.2, Z);
        fderiv ℝ (fun q : ℝ × ℝ => firstInt a q.1 q.2) p (n.1, n.2.1)) =
      cR2 * fR2 z + cR4 * fR4 z + cY * fY z + cR2Y * fR2Y z + cY2 * fY2 z := by
    intro z
    rw [firstInt_fderiv ha]
    simp only [fieldN, fR2, fR4, fY, fR2Y, fY2, cR2, cR4, cY, cR2Y, cY2, D1, α, χ, g2, a]
    field_simp [ha.ne']; ring
  have s1 : SmoothNear (fun z => cR2 * fR2 z) 0 := sR2.mono fun _ h => contDiffAt_const.mul h
  have s2 : SmoothNear (fun z => cR4 * fR4 z) 0 := sR4.mono fun _ h => contDiffAt_const.mul h
  have s3 : SmoothNear (fun z => cY * fY z) 0 := sY.mono fun _ h => contDiffAt_const.mul h
  have s4 : SmoothNear (fun z => cR2Y * fR2Y z) 0 := sR2Y.mono fun _ h => contDiffAt_const.mul h
  have s5 : SmoothNear (fun z => cY2 * fY2 z) 0 := sY2.mono fun _ h => contDiffAt_const.mul h
  filter_upwards [
    rotAvg_add (show SmoothNear (fun z => cR2 * fR2 z + cR4 * fR4 z + cY * fY z + cR2Y * fR2Y z) 0 by
      filter_upwards [s1, s2, s3, s4] with z h1 h2 h3 h4; exact ((h1.add h2).add h3).add h4) s5,
    rotAvg_add (show SmoothNear (fun z => cR2 * fR2 z + cR4 * fR4 z + cY * fY z) 0 by
      filter_upwards [s1, s2, s3] with z h1 h2 h3; exact (h1.add h2).add h3) s4,
    rotAvg_add (show SmoothNear (fun z => cR2 * fR2 z + cR4 * fR4 z) 0 by
      filter_upwards [s1, s2] with z h1 h2; exact h1.add h2) s3,
    rotAvg_add s1 s2,
    rotAvg_EY ha, rotAvg_ER2Y ha, rotAvg_EY2 ha]
    with w hadd4 hadd3 hadd2 hadd1 hEY hER2Y hEY2
  rw [show rotAvg (fun z =>
        let p := fromW cf.a z
        let n := fieldN ret.K cf v (p.1, p.2, Z)
        fderiv ℝ (fun q : ℝ × ℝ => firstInt cf.a q.1 q.2) p (n.1, n.2.1)) w =
      rotAvg (fun z => cR2 * fR2 z + cR4 * fR4 z + cY * fY z + cR2Y * fR2Y z + cY2 * fY2 z) w from
    congrArg (fun f => rotAvg f w) (funext hexpand)]
  rw [hadd4, hadd3, hadd2, hadd1]
  simp only [show ∀ (c : ℝ) (f : ℂ → ℝ), rotAvg (fun z => c * f z) w = c * rotAvg f w from
    fun c f => rotAvg_smul c f w]
  rw [hEY, hEY2, hER2Y]
  have hχ' : χ = (1 + α) / 6 := by dsimp only [χ, α]; linarith
  have hg2'' : g2 = cf.γ + dy ret.K / 2 := by dsimp only [g2]; linarith
  dsimp only [cR2, cR4, cY, cR2Y, cY2, D1, a] at *
  rw [hχ', hg2'']
  field_simp [ha.ne']
  ring

/-- Lemma 5.1, equation (5.7) (second identity): averaged slow drift `⟨N_Z⟩`. -/
theorem avgDriftZ {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (ha : 0 < cf.a) (v Z : ℝ) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      rotAvg (fun z => (fieldN ret.K cf v ((fromW cf.a z).1, (fromW cf.a z).2, Z)).2.2) w =
        cf.β * Z + cf.η * rotAvg (fun z => (fromW cf.a z).1 ^ 2) w := by
  have hh2 : (second ret.K 0 xUnit xUnit).2.2 = 2 * cf.η + jy ret.K := by
    simpa using congrArg (fun u : Sect => u.2.2) (hyp.secondXX ret)
  let h2 := (second ret.K 0 xUnit xUnit).2.2 / 2
  have sY : SmoothNear (fun z => jy ret.K * (fromW cf.a z).2) 0 :=
    (smooth_fromW_fn ha contDiff_snd).mono fun _ h => contDiffAt_const.mul h
  have sR2 : SmoothNear (fun z => h2 * (fromW cf.a z).1 ^ 2) 0 :=
    (smooth_fromW_fn ha (contDiff_fst.pow 2)).mono fun _ h => contDiffAt_const.mul h
  have sC : SmoothNear (fun _ : ℂ => cf.β * Z) 0 := Eventually.of_forall fun _ => contDiffAt_const
  filter_upwards [
    rotAvg_add (show SmoothNear (fun z => jy ret.K * (fromW cf.a z).2 + cf.β * Z) 0 by
      filter_upwards [sY, sC] with z h1 h2; exact h1.add h2) sR2,
    rotAvg_add sY sC, rotAvg_Y ha] with w hadd1 hadd2 hY
  have hexp : (fun z => (fieldN ret.K cf v ((fromW cf.a z).1, (fromW cf.a z).2, Z)).2.2) =
      fun z => jy ret.K * (fromW cf.a z).2 + cf.β * Z + h2 * (fromW cf.a z).1 ^ 2 := by
    funext z; simp [fieldN, h2]
  rw [hexp, hadd1, hadd2, rotAvg_const,
    show rotAvg (fun z => jy ret.K * (fromW cf.a z).2) w = jy ret.K * rotAvg (fun z => (fromW cf.a z).2) w from
      rotAvg_smul _ _ w,
    show rotAvg (fun z => h2 * (fromW cf.a z).1 ^ 2) w = h2 * rotAvg (fun z => (fromW cf.a z).1 ^ 2) w from
      rotAvg_smul _ _ w, hY]
  have hh2' : h2 - jy ret.K / 2 = cf.η := by dsimp only [h2]; linarith
  have hgoal : jy ret.K * (-(1 / 2) * rotAvg (fun z => (fromW cf.a z).1 ^ 2) w) + cf.β * Z +
      h2 * rotAvg (fun z => (fromW cf.a z).1 ^ 2) w =
      cf.β * Z + (h2 - jy ret.K / 2) * rotAvg (fun z => (fromW cf.a z).1 ^ 2) w := by ring
  rw [hgoal, hh2']

private lemma integral_cos_sq :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos t) ^ 2 = Real.pi := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (f := fun t => t / 2 + Real.sin (2 * t) / 4)
    (fun t _ => by
      have hd1 := (hasDerivAt_id t).div_const 2
      have hd2 := ((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).div_const 4
      refine (hd1.add hd2).congr_deriv ?_
      rw [Real.cos_two_mul', show (Real.cos ^ 2) t = Real.cos t ^ 2 from rfl]
      have hsc := Real.sin_sq_add_cos_sq t
      linarith)
    ((Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi))
  simp only [Pi.pow_apply] at this
  rw [this]
  have hs4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi]
  rw [hs4]; simp

private lemma integral_cos_pow4 :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos t) ^ 4 = 3 * Real.pi / 4 := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (f := fun t => 3 * t / 8 + Real.sin (2 * t) / 4 + Real.sin (4 * t) / 32)
    (fun t _ => by
      have hd1 := ((hasDerivAt_id t).const_mul 3).div_const 8
      have hd2 := ((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).div_const 4
      have hd3 := ((Real.hasDerivAt_sin (4 * t)).comp t ((hasDerivAt_id t).const_mul 4)).div_const 32
      refine ((hd1.add hd2).add hd3).congr_deriv ?_
      rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul', Real.cos_two_mul',
        show (Real.cos ^ 4) t = Real.cos t ^ 4 from rfl]
      have hsc := Real.sin_sq_add_cos_sq t
      have hcos2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
      have hsin2 : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
      rw [hcos2, hsin2]
      have hsin_sq : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith
      nlinarith [hsin_sq, sq_nonneg (Real.cos t)])
    ((Real.continuous_cos.pow 4).intervalIntegrable 0 (2 * Real.pi))
  simp only [Pi.pow_apply] at this
  rw [this]
  have hs4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi]
  have hs8 : Real.sin (4 * (2 * Real.pi)) = 0 := by
    have h2 : ∀ k : ℕ, Real.sin (k * (2 * Real.pi)) = 0 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => push_cast; rw [add_mul, one_mul, Real.sin_add_two_pi, ih]
    simpa using h2 4
  rw [hs4, hs8]; simp; ring

theorem rotAvg_linR2 (w : ℂ) :
    rotAvg (fun z => (2 * z.re) ^ 2) w = 2 * ‖w‖ ^ 2 := by
  have hw : w = Complex.exp (Complex.I * (w.arg : ℂ)) * (‖w‖ : ℂ) := by
    rw [mul_comm (Complex.exp _) _, mul_comm Complex.I _]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm
  conv_lhs => rw [hw]
  rw [rotAvg_rotInv]
  unfold rotAvg
  have hre : ∀ t : ℝ, (Complex.exp (Complex.I * t) * (‖w‖ : ℂ)).re = ‖w‖ * Real.cos t := by
    intro t; rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]; simp [Complex.cos_ofReal_re, mul_comm]
  simp_rw [hre, show ∀ t : ℝ, (2 * (‖w‖ * Real.cos t)) ^ 2 = (4 * ‖w‖ ^ 2) * (Real.cos t) ^ 2 from fun _ => by ring]
  rw [intervalIntegral.integral_const_mul, integral_cos_sq, smul_eq_mul]
  field_simp [Real.pi_pos.ne']; ring

theorem rotAvg_linR4 (w : ℂ) :
    rotAvg (fun z => (2 * z.re) ^ 4) w = 6 * ‖w‖ ^ 4 := by
  have hw : w = Complex.exp (Complex.I * (w.arg : ℂ)) * (‖w‖ : ℂ) := by
    rw [mul_comm (Complex.exp _) _, mul_comm Complex.I _]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm
  conv_lhs => rw [hw]
  rw [rotAvg_rotInv]
  unfold rotAvg
  have hre : ∀ t : ℝ, (Complex.exp (Complex.I * t) * (‖w‖ : ℂ)).re = ‖w‖ * Real.cos t := by
    intro t; rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]; simp [Complex.cos_ofReal_re, mul_comm]
  simp_rw [hre, show ∀ t : ℝ, (2 * (‖w‖ * Real.cos t)) ^ 4 = (16 * ‖w‖ ^ 4) * (Real.cos t) ^ 4 from fun _ => by ring]
  rw [intervalIntegral.integral_const_mul, integral_cos_pow4, smul_eq_mul]
  field_simp [Real.pi_pos.ne']; ring

private lemma fromW_R_err {a : ℝ} (ha : 0 < a) :
    (fun z : ℂ => (fromW a z).1 - 2 * z.re) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 2 := by
  let g : ℂ → ℝ := fun z => (fromW a z).1 - 2 * z.re
  have hsm : SmoothNear g 0 := by
    filter_upwards [fromW_smooth ha] with z hz
    exact hz.fst.sub (contDiffAt_const.mul Complex.reCLM.contDiff.contDiffAt)
  have hg0 : g 0 = 0 := by simp [g, fromW_zero ha]
  have hfd0 : fderiv ℝ g 0 = 0 := by
    apply ContinuousLinearMap.ext; intro v
    have h1 : HasFDerivAt (fun z : ℂ => (fromW a z).1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (fromW a) 0)) 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0
        ((fromW_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ => 2 * z.re) ((2 : ℝ) • Complex.reCLM) 0 :=
      (((2 : ℝ) • Complex.reCLM).hasFDerivAt (x := (0 : ℂ)))
    have hsub : HasFDerivAt g
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (fromW a) 0)) - (2 : ℝ) • Complex.reCLM) 0 :=
      h1.sub h2
    rw [hsub.fderiv]
    simp [fromW_fderiv_zero ha]
  have hcont2 : ContinuousAt (fun z : ℂ => ‖iteratedFDeriv ℝ 2 g z‖) 0 :=
    (hsm.atBase.continuousAt_iteratedFDeriv (by simp : ((2 : ℕ) : ℕ∞ω) ≤ ∞)).norm
  obtain ⟨M, hMpos, hM⟩ : ∃ M > 0, ∀ᶠ z : ℂ in 𝓝 0, ‖iteratedFDeriv ℝ 2 g z‖ ≤ M :=
    ⟨‖iteratedFDeriv ℝ 2 g 0‖ + 1, by positivity,
      (hcont2.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hsm.and hM)
  refine IsBigO.of_bound M ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (0 + t • z) 0 < ρ := fun t ht => by
    rw [zero_add, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have ht_eq := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := g) (x := 0) (y := z)
    (fun t ht => (hball (hseg t ht)).1.of_le (by simp))
  simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    iteratedFDeriv_zero_apply, hg0, iteratedFDeriv_one_apply, hfd0,
    zero_apply, add_zero] at ht_eq
  rw [show (fromW a z).1 - 2 * z.re = g z from rfl, ht_eq]
  have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(1 - t) ^ 1 • iteratedFDeriv ℝ 2 g (t • z) (fun _ => z)‖ ≤ M * ‖z‖ ^ 2 := by
    intro t ht; rw [Set.uIoc_of_le zero_le_one] at ht
    have h1t_nn : 0 ≤ (1 - t) ^ 1 := pow_nonneg (by linarith [ht.2]) 1
    have h1t : (1 - t) ^ 1 ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1.le])
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1t_nn]
    have hml := (iteratedFDeriv ℝ 2 g (t • z)).le_opNorm (fun _ => z)
    simp only [Finset.prod_const, Finset.card_fin] at hml
    have hpt : ‖iteratedFDeriv ℝ 2 g (t • z) (fun _ => z)‖ ≤ M * ‖z‖ ^ 2 :=
      hml.trans (mul_le_mul_of_nonneg_right (hball (by simpa [zero_add] using hseg t ⟨ht.1.le, ht.2⟩)).2 (by positivity))
    calc (1 - t) ^ 1 * ‖iteratedFDeriv ℝ 2 g (t • z) (fun _ => z)‖
        ≤ 1 * (M * ‖z‖ ^ 2) := mul_le_mul h1t hpt (norm_nonneg _) zero_le_one
      _ = M * ‖z‖ ^ 2 := one_mul _
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) 2)]
  simpa only [sub_zero, abs_one, mul_one] using hint

private lemma rotAvg_isBigO_pow {f : ℂ → ℝ} {k : ℕ} (_hf : SmoothNear f 0)
    (hO : f =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ k) :
    rotAvg f =O[𝓝 (0 : ℂ)] fun w => ‖w‖ ^ k := by
  obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hC.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
  unfold rotAvg
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [Real.pi_pos]))]
  have hle : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖f (Complex.exp (Complex.I * t) * w)‖ ≤ C * ‖‖w‖ ^ k‖ := by
    intro t _
    have hbd := hball (Metric.mem_ball.mp (rot_mem_ball' hw t))
    have hn : ‖Complex.exp (Complex.I * (t : ℂ)) * w‖ = ‖w‖ := by
      rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
    rwa [hn] at hbd
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simp only [sub_zero, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at hint
  calc (2 * Real.pi)⁻¹ * _
      ≤ (2 * Real.pi)⁻¹ * (C * ‖‖w‖ ^ k‖ * (2 * Real.pi)) := by gcongr
    _ = C * ‖‖w‖ ^ k‖ := by field_simp [Real.pi_pos.ne']

private lemma upgrade_rotInv_order2 {f : ℂ → ℝ} {c : ℝ} (hf : SmoothNear f 0)
    (hinv : ∀ θ : ℝ, ∀ w : ℂ, f (Complex.exp (Complex.I * θ) * w) = f w)
    (hO : (fun w : ℂ => f w - c * ‖w‖ ^ 2) =O[𝓝 (0 : ℂ)] fun w => ‖w‖ ^ 3) :
    (fun w : ℂ => f w - c * ‖w‖ ^ 2) =O[𝓝 (0 : ℂ)] fun w => ‖w‖ ^ 4 := by
  let fP : ℂ × ℝ → ℝ := fun q => f q.1
  have hsmP : SmoothNear fP (0, 0) := by
    have hto : Tendsto Prod.fst (𝓝 ((0 : ℂ), (0 : ℝ))) (𝓝 0) := continuous_fst.tendsto _
    filter_upwards [hto.eventually hf] with q hq
    exact hq.comp q contDiffAt_fst
  obtain ⟨G, hG_sm, hG_eq⟩ := rotInv_square_contDiff 4 hsmP
    (Eventually.of_forall fun q θ => hinv θ q.1)
  let g : ℝ → ℝ := fun s => G (0, s)
  have hg_sm : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 4 g s := by
    have ht : Tendsto (fun s : ℝ => ((0 : ℝ), s)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    filter_upwards [ht.eventually hG_sm] with s hs
    exact hs.comp s (contDiffAt_const.prodMk contDiffAt_id)
  have hg_eq : ∀ᶠ w in 𝓝 (0 : ℂ), g (‖w‖ ^ 2) = f w := by
    have ht : Tendsto (fun w : ℂ => (w, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [ht.eventually hG_eq] with w hw; exact hw
  have hg0 : g 0 = 0 := by
    have h1 := hg_eq.self_of_nhds
    have h2 : f 0 = 0 := by
      obtain ⟨C, hC⟩ := hO.bound
      have := hC.self_of_nhds; simpa using this
    simpa [h2] using h1
  have hd : DifferentiableAt ℝ g 0 := hg_sm.self_of_nhds.differentiableAt (by norm_num)
  have hgd : deriv g 0 = c := by
    obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
    have hsq : Tendsto (fun s : ℝ => ((√s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      Complex.ofRealCLM.continuous.continuousAt.tendsto.comp
        (by
          have ht : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
            have := Real.continuous_sqrt.tendsto 0; rwa [Real.sqrt_zero] at this
          exact ht.mono_left nhdsWithin_le_nhds)
    have hrem : Tendsto (fun s : ℝ => (g s - c * s) / s) (𝓝[>] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun s : ℝ => C * √s) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ => C * √s) := continuous_const.mul Real.continuous_sqrt
        have ht : Tendsto (fun s : ℝ => C * √s) (𝓝 0) (𝓝 0) := by
          have := hc.tendsto 0; rwa [Real.sqrt_zero, mul_zero] at this
        exact ht.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ ht0
      filter_upwards [self_mem_nhdsWithin, hsq.eventually hC.bound, hsq.eventually hg_eq] with s hpos hb heq
      have hns : ‖((√s : ℝ) : ℂ)‖ = √s := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hns2 : ‖((√s : ℝ) : ℂ)‖ ^ 2 = s := by rw [hns, Real.sq_sqrt hpos.le]
      rw [hns2] at hb heq
      rw [heq, norm_div, Real.norm_of_nonneg hpos.le]
      calc ‖f (√s : ℂ) - c * s‖ / s ≤ C * ‖√s ^ 3‖ / s := by
            rw [hns] at hb; exact div_le_div_of_nonneg_right hb hpos.le
        _ = C * √s := by
            rw [Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)]
            have h3 : √s ^ 3 = s * √s := by
              rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Real.sq_sqrt hpos.le]
            rw [h3]; field_simp [hpos.ne']
    have hs1 : Tendsto (fun s : ℝ => (g s - g 0) / s) (𝓝[>] 0) (𝓝 c) := by
      have := hrem.add_const c; rw [zero_add] at this
      exact this.congr' (by filter_upwards [self_mem_nhdsWithin] with s hpos; rw [hg0]; field_simp [hpos.ne']; ring)
    have hs2 : Tendsto (fun s : ℝ => (g s - g 0) / s) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
      have := (hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt).mono_left
        (nhdsWithin_mono (0 : ℝ) fun s (hs : s ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hs)
      simpa [smul_eq_mul, inv_mul_eq_div] using this
    exact tendsto_nhds_unique hs2 hs1
  have hcont2 : ContinuousAt (fun s : ℝ => ‖iteratedFDeriv ℝ 2 g s‖) 0 :=
    (hg_sm.self_of_nhds.continuousAt_iteratedFDeriv (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ 4)).norm
  obtain ⟨M, hMpos, hM⟩ : ∃ M > 0, ∀ᶠ s : ℝ in 𝓝 0, ‖iteratedFDeriv ℝ 2 g s‖ ≤ M :=
    ⟨‖iteratedFDeriv ℝ 2 g 0‖ + 1, by positivity,
      (hcont2.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hg_sm.and hM)
  have hg_O : (fun s : ℝ => g s - c * s) =O[𝓝 (0 : ℝ)] fun s => s ^ 2 := by
    refine IsBigO.of_bound M ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with s hs
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (0 + t • s) 0 < ρ := fun t ht => by
      rw [zero_add, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg s) ht.2).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hs)
    have ht_eq := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := g) (x := 0) (y := s)
      (fun t ht => (hball (hseg t ht)).1.of_le (by norm_num))
    have hf1 : fderiv ℝ g 0 s = c * s := by
      have := hd.hasDerivAt; rw [hgd] at this
      rw [this.hasFDerivAt.fderiv]; simp [mul_comm]
    simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      iteratedFDeriv_zero_apply, hg0, iteratedFDeriv_one_apply, hf1] at ht_eq
    have hsub : g s - c * s = ∫ t in (0 : ℝ)..1, (1 - t) ^ 1 • iteratedFDeriv ℝ 2 g (t • s) (fun _ => s) := by
      have : c * s + ∫ t in (0 : ℝ)..1, (1 - t) ^ 1 • iteratedFDeriv ℝ 2 g (t • s) (fun _ => s) = g s :=
        ht_eq.symm
      linarith
    rw [hsub]
    have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - t) ^ 1 • iteratedFDeriv ℝ 2 g (t • s) (fun _ => s)‖ ≤ M * ‖s‖ ^ 2 := by
      intro t ht; rw [Set.uIoc_of_le zero_le_one] at ht
      have h1t_nn : 0 ≤ (1 - t) ^ 1 := pow_nonneg (by linarith [ht.2]) 1
      have h1t : (1 - t) ^ 1 ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1.le])
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1t_nn]
      have hml := (iteratedFDeriv ℝ 2 g (t • s)).le_opNorm (fun _ => s)
      simp only [Finset.prod_const, Finset.card_fin] at hml
      have hpt : ‖iteratedFDeriv ℝ 2 g (t • s) (fun _ => s)‖ ≤ M * ‖s‖ ^ 2 :=
        hml.trans (mul_le_mul_of_nonneg_right (hball (by simpa [zero_add] using hseg t ⟨ht.1.le, ht.2⟩)).2 (by positivity))
      calc (1 - t) ^ 1 * ‖iteratedFDeriv ℝ 2 g (t • s) (fun _ => s)‖
          ≤ 1 * (M * ‖s‖ ^ 2) := mul_le_mul h1t hpt (norm_nonneg _) zero_le_one
        _ = M * ‖s‖ ^ 2 := one_mul _
    rw [norm_pow]
    simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hle
  have hsq_t : Tendsto (fun w : ℂ => ‖w‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ => ‖w‖ ^ 2) := by fun_prop
    simpa using hc.tendsto 0
  have hc := hg_O.comp_tendsto hsq_t
  refine hc.congr' ?_ (Eventually.of_forall fun w => by dsimp only [Function.comp_def]; ring)
  filter_upwards [hg_eq] with w hw
  simp [hw]

private lemma upgrade_rotInv_order4 {f : ℂ → ℝ} {c : ℝ} (hf : SmoothNear f 0)
    (hinv : ∀ θ : ℝ, ∀ w : ℂ, f (Complex.exp (Complex.I * θ) * w) = f w)
    (hO : (fun w : ℂ => f w - c * ‖w‖ ^ 4) =O[𝓝 (0 : ℂ)] fun w => ‖w‖ ^ 5) :
    (fun w : ℂ => f w - c * ‖w‖ ^ 4) =O[𝓝 (0 : ℂ)] fun w => ‖w‖ ^ 6 := by
  let fP : ℂ × ℝ → ℝ := fun q => f q.1
  have hsmP : SmoothNear fP (0, 0) := by
    have hto : Tendsto Prod.fst (𝓝 ((0 : ℂ), (0 : ℝ))) (𝓝 0) := continuous_fst.tendsto _
    filter_upwards [hto.eventually hf] with q hq
    exact hq.comp q contDiffAt_fst
  obtain ⟨G, hG_sm, hG_eq⟩ := rotInv_square_contDiff 4 hsmP
    (Eventually.of_forall fun q θ => hinv θ q.1)
  let g : ℝ → ℝ := fun s => G (0, s)
  have hg_sm : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 4 g s := by
    have ht : Tendsto (fun s : ℝ => ((0 : ℝ), s)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    filter_upwards [ht.eventually hG_sm] with s hs
    exact hs.comp s (contDiffAt_const.prodMk contDiffAt_id)
  have hg_eq : ∀ᶠ w in 𝓝 (0 : ℂ), g (‖w‖ ^ 2) = f w := by
    have ht : Tendsto (fun w : ℂ => (w, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [ht.eventually hG_eq] with w hw; exact hw
  have hg0 : g 0 = 0 := by
    have h1 := hg_eq.self_of_nhds
    have h2 : f 0 = 0 := by
      obtain ⟨C, hC⟩ := hO.bound; simpa using hC.self_of_nhds
    simpa [h2] using h1
  have hcont3 : ContinuousAt (fun s : ℝ => ‖iteratedFDeriv ℝ 3 g s‖) 0 :=
    (hg_sm.self_of_nhds.continuousAt_iteratedFDeriv (by norm_num : ((3 : ℕ) : ℕ∞ω) ≤ 4)).norm
  obtain ⟨M, hMpos, hM⟩ : ∃ M > 0, ∀ᶠ s : ℝ in 𝓝 0, ‖iteratedFDeriv ℝ 3 g s‖ ≤ M :=
    ⟨‖iteratedFDeriv ℝ 3 g 0‖ + 1, by positivity,
      (hcont3.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hg_sm.and hM)
  have hg_taylor : ∀ s : ℝ, |s| < ρ →
      ‖g s - (deriv g 0 * s + (deriv (deriv g) 0 / 2) * s ^ 2)‖ ≤ (M / 2) * |s| ^ 3 := by
    intro s hs
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (0 + t • s) 0 < ρ := fun t ht => by
      rw [zero_add, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg s) ht.2).trans_lt hs
    have ht_eq := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := g) (x := 0) (y := s)
      (fun t ht => (hball (hseg t ht)).1.of_le (by norm_num))
    have hd1 : fderiv ℝ g 0 s = deriv g 0 * s := by
      rw [(hg_sm.self_of_nhds.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.fderiv]; simp [mul_comm]
    have hd2 : fderiv ℝ (fderiv ℝ g) 0 s s = deriv (deriv g) 0 * s ^ 2 := by
      have hfd_sm : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
        (hg_sm.self_of_nhds.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hdg_d : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ g) 0 1 1) 0 := by
        have h1 := hfd_sm.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℝ) 0)
        exact h1.hasDerivAt.congr_deriv (by simp)
      have hval : fderiv ℝ (fderiv ℝ g) 0 1 1 = deriv (deriv g) 0 := hdg_d.deriv.symm
      have hlin : fderiv ℝ (fderiv ℝ g) 0 s s = s * s * fderiv ℝ (fderiv ℝ g) 0 1 1 := by
        have h1 : fderiv ℝ (fderiv ℝ g) 0 s = s • fderiv ℝ (fderiv ℝ g) 0 1 := by
          conv_lhs => rw [show s = s • (1 : ℝ) by simp]
          exact map_smul _ _ _
        rw [h1, smul_apply]
        have h2 : fderiv ℝ (fderiv ℝ g) 0 1 s = s • fderiv ℝ (fderiv ℝ g) 0 1 1 := by
          conv_lhs => rw [show s = s • (1 : ℝ) by simp]
          exact map_smul _ _ _
        rw [h2]; simp only [smul_eq_mul]; ring
      rw [hlin, hval]; ring
    have ht_eq' : g s = deriv g 0 * s + deriv (deriv g) 0 / 2 * s ^ 2 +
        (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • iteratedFDeriv ℝ 3 g (t • s) (fun _ => s) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty] at ht_eq
      simp only [zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_one, Nat.cast_ofNat, inv_one, iteratedFDeriv_zero_apply, hg0,
        iteratedFDeriv_one_apply] at ht_eq
      have h2f : iteratedFDeriv ℝ 2 g 0 (fun _ => s) = fderiv ℝ (fderiv ℝ g) 0 s s := by
        rw [iteratedFDeriv_succ_apply_right (n := 1), iteratedFDeriv_one_apply]
        simp [Fin.init]
      rw [hd1, h2f, hd2] at ht_eq
      change g s = 1 • (0 : ℝ) + 1 • (deriv g 0 * s) + (2 : ℝ)⁻¹ • (deriv (deriv g) 0 * s ^ 2) +
        (2 : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • iteratedFDeriv ℝ 3 g (t • s) (fun _ => s) at ht_eq
      simp only [smul_eq_mul] at ht_eq ⊢
      linarith
    have hsub : g s - (deriv g 0 * s + deriv (deriv g) 0 / 2 * s ^ 2) =
        (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • iteratedFDeriv ℝ 3 g (t • s) (fun _ => s) := by
      linarith [ht_eq']
    rw [hsub, norm_mul, Real.norm_of_nonneg (by positivity)]
    have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - t) ^ 2 • iteratedFDeriv ℝ 3 g (t • s) (fun _ => s)‖ ≤ M * |s| ^ 3 := by
      intro t ht; rw [Set.uIoc_of_le zero_le_one] at ht
      have h1t_nn : 0 ≤ (1 - t) ^ 2 := pow_nonneg (by linarith [ht.2]) 2
      have h1t : (1 - t) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1.le])
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1t_nn]
      have hml := (iteratedFDeriv ℝ 3 g (t • s)).le_opNorm (fun _ => s)
      simp only [Finset.prod_const, Finset.card_fin, Real.norm_eq_abs] at hml
      have hpt : ‖iteratedFDeriv ℝ 3 g (t • s) (fun _ => s)‖ ≤ M * |s| ^ 3 :=
        hml.trans (mul_le_mul_of_nonneg_right (hball (by simpa [zero_add] using hseg t ⟨ht.1.le, ht.2⟩)).2 (by positivity))
      calc (1 - t) ^ 2 * ‖iteratedFDeriv ℝ 3 g (t • s) (fun _ => s)‖
          ≤ 1 * (M * |s| ^ 3) := mul_le_mul h1t hpt (norm_nonneg _) zero_le_one
        _ = M * |s| ^ 3 := one_mul _
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
    simp only [sub_zero, abs_one, mul_one] at hint
    linarith
  have hsq : Tendsto (fun s : ℝ => ((√s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    Complex.ofRealCLM.continuous.continuousAt.tendsto.comp
      (by
        have ht : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
          have := Real.continuous_sqrt.tendsto 0; rwa [Real.sqrt_zero] at this
        exact ht.mono_left nhdsWithin_le_nhds)
  obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
  have hd1_zero : deriv g 0 = 0 := by
    have ht0 : Tendsto (fun s : ℝ => (M / 2) * s ^ 2 + |deriv (deriv g) 0 / 2 - c| * s + C * s ^ (3 / 2 : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => (M / 2) * s ^ 2 + |deriv (deriv g) 0 / 2 - c| * s + C * s ^ (3 / 2 : ℝ)) :=
        (by fun_prop : Continuous _).add (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
      have ht := hc.tendsto 0
      rw [show (M / 2) * (0 : ℝ) ^ 2 + |deriv (deriv g) 0 / 2 - c| * 0 + C * (0 : ℝ) ^ (3 / 2 : ℝ) = 0 by
        simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hbd : ∀ᶠ s : ℝ in 𝓝[>] 0, |deriv g 0| ≤
        (M / 2) * s ^ 2 + |deriv (deriv g) 0 / 2 - c| * s + C * s ^ (3 / 2 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hρ),
        hsq.eventually hC.bound, hsq.eventually hg_eq] with s hpos hs hb heq
      have hns : ‖((√s : ℝ) : ℂ)‖ = √s := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hns2 : ‖((√s : ℝ) : ℂ)‖ ^ 2 = s := by rw [hns, Real.sq_sqrt hpos.le]
      have hns4 : ‖((√s : ℝ) : ℂ)‖ ^ 4 = s ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hns2]
      rw [hns2] at heq; rw [hns4] at hb
      have ht := hg_taylor s (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs)
      rw [abs_of_pos hpos] at ht
      have htri : |deriv g 0 * s| ≤ |g s - (deriv g 0 * s + deriv (deriv g) 0 / 2 * s ^ 2)| +
          |(deriv (deriv g) 0 / 2 - c) * s ^ 2| + |f (√s : ℂ) - c * s ^ 2| := by
        rw [← heq]
        have := abs_add_le (-(g s - (deriv g 0 * s + deriv (deriv g) 0 / 2 * s ^ 2)))
          ((g s - c * s ^ 2) - (deriv (deriv g) 0 / 2 - c) * s ^ 2)
        have h2 := abs_sub (g s - c * s ^ 2) ((deriv (deriv g) 0 / 2 - c) * s ^ 2)
        rw [abs_neg] at this
        have hsum : -(g s - (deriv g 0 * s + deriv (deriv g) 0 / 2 * s ^ 2)) +
            ((g s - c * s ^ 2) - (deriv (deriv g) 0 / 2 - c) * s ^ 2) = deriv g 0 * s := by ring
        rw [hsum] at this; linarith
      rw [abs_mul, abs_of_pos hpos, abs_mul, abs_of_pos (pow_pos hpos 2)] at htri
      rw [Real.norm_eq_abs] at ht hb
      have hpow5 : ‖√s ^ 5‖ = s ^ (5 / 2 : ℝ) := by
        rw [Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 5), Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
      rw [hns, hpow5] at hb
      have hmul : s * |deriv g 0| ≤ s * ((M / 2) * s ^ 2 + |deriv (deriv g) 0 / 2 - c| * s + C * s ^ (3 / 2 : ℝ)) := by
        have h5 : s ^ (5 / 2 : ℝ) = s * s ^ (3 / 2 : ℝ) := by
          rw [mul_comm, ← Real.rpow_add_one hpos.ne']; norm_num
        rw [h5] at hb; linarith
      exact le_of_mul_le_mul_left hmul hpos
    exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds ht0 hbd)
  have hd2_eq : deriv (deriv g) 0 / 2 = c := by
    have ht0 : Tendsto (fun s : ℝ => (M / 2) * s + C * √s) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => (M / 2) * s + C * √s) :=
        (continuous_const.mul continuous_id).add (continuous_const.mul Real.continuous_sqrt)
      have ht := hc.tendsto 0
      rw [show (M / 2) * (0 : ℝ) + C * √(0 : ℝ) = 0 by simp] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hbd : ∀ᶠ s : ℝ in 𝓝[>] 0, |deriv (deriv g) 0 / 2 - c| ≤ (M / 2) * s + C * √s := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hρ),
        hsq.eventually hC.bound, hsq.eventually hg_eq] with s hpos hs hb heq
      have hns : ‖((√s : ℝ) : ℂ)‖ = √s := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hns2 : ‖((√s : ℝ) : ℂ)‖ ^ 2 = s := by rw [hns, Real.sq_sqrt hpos.le]
      have hns4 : ‖((√s : ℝ) : ℂ)‖ ^ 4 = s ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hns2]
      rw [hns2] at heq; rw [hns4] at hb
      have ht := hg_taylor s (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs)
      rw [hd1_zero, zero_mul, zero_add, abs_of_pos hpos, Real.norm_eq_abs] at ht
      rw [hns, Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 5), Real.norm_eq_abs] at hb
      have h5 : √s ^ 5 = s ^ 2 * √s := by
        rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, pow_add, pow_one, pow_mul, Real.sq_sqrt hpos.le]
      rw [h5] at hb
      have htri : |(deriv (deriv g) 0 / 2 - c) * s ^ 2| ≤
          |g s - deriv (deriv g) 0 / 2 * s ^ 2| + |f (√s : ℂ) - c * s ^ 2| := by
        rw [← heq]
        have h := abs_sub (g s - c * s ^ 2) (g s - deriv (deriv g) 0 / 2 * s ^ 2)
        have hsum : (g s - c * s ^ 2) - (g s - deriv (deriv g) 0 / 2 * s ^ 2) =
            (deriv (deriv g) 0 / 2 - c) * s ^ 2 := by ring
        rw [hsum] at h; linarith
      rw [abs_mul, abs_of_pos (pow_pos hpos 2)] at htri
      have hmul : s ^ 2 * |deriv (deriv g) 0 / 2 - c| ≤ s ^ 2 * ((M / 2) * s + C * √s) := by linarith
      exact le_of_mul_le_mul_left hmul (pow_pos hpos 2)
    have h0 := abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds ht0 hbd)
    linarith
  have hsq_t : Tendsto (fun w : ℂ => ‖w‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ => ‖w‖ ^ 2) := by fun_prop
    simpa using hc.tendsto 0
  refine IsBigO.of_bound (M / 2) ?_
  filter_upwards [hsq_t.eventually (Metric.ball_mem_nhds (0 : ℝ) hρ), hg_eq] with w hs heq
  have ht := hg_taylor (‖w‖ ^ 2) (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs)
  rw [hd1_zero, zero_mul, zero_add, hd2_eq, heq, abs_of_nonneg (pow_nonneg (norm_nonneg w) 2)] at ht
  rw [show (‖w‖ ^ 2) ^ 2 = ‖w‖ ^ 4 by ring, show (‖w‖ ^ 2) ^ 3 = ‖w‖ ^ 6 by ring] at ht
  rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) 6)]

/-- Lemma 5.1, equation (5.8) (first moment): `⟨R^2⟩ = 2 I + O(I^2)`. -/
theorem avgR2_asymp {a : ℝ} (ha : 0 < a) :
    (fun w : ℂ => rotAvg (fun z => (fromW a z).1 ^ 2) w - 2 * ‖w‖ ^ 2)
      =O[𝓝 (0 : ℂ)] fun w => ‖w‖ ^ 4 := by
  have sR2 : SmoothNear (fun z => (fromW a z).1 ^ 2) 0 := smooth_fromW_fn ha (contDiff_fst.pow 2)
  have sLin : SmoothNear (fun z : ℂ => (2 * z.re) ^ 2) 0 := Eventually.of_forall fun z => by
    have hre : ContDiffAt ℝ ∞ (Complex.reCLM : ℂ → ℝ) z :=
      (Complex.reCLM.contDiff (n := ∞)).contDiffAt
    exact (contDiffAt_const.mul hre).pow 2
  have hO3 : (fun w : ℂ => rotAvg (fun z => (fromW a z).1 ^ 2) w - 2 * ‖w‖ ^ 2)
      =O[𝓝 (0 : ℂ)] fun w => ‖w‖ ^ 3 := by
    have hdiff_O : (fun z : ℂ => (fromW a z).1 ^ 2 - (2 * z.re) ^ 2) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 3 := by
      have hR1 : (fun z : ℂ => (fromW a z).1) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ := by
        have h := (((fromW_smooth ha).atBase.differentiableAt (by simp)).fst).isBigO_sub
        simpa [fromW_zero ha] using h.norm_right
      have hlin1 : (fun z : ℂ => 2 * z.re) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ :=
        IsBigO.of_bound 2 (Eventually.of_forall fun z => by
          rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs, norm_norm]
          exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (by norm_num))
      exact ((fromW_R_err ha).mul (hR1.add hlin1)).congr (fun z => by ring) (fun z => by ring)
    have havg := rotAvg_isBigO_pow (show SmoothNear (fun z : ℂ => (fromW a z).1 ^ 2 - (2 * z.re) ^ 2) 0 by
      filter_upwards [sR2, sLin] with z h1 h2; exact h1.sub h2) hdiff_O
    refine havg.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [rotAvg_sub sR2 sLin] with w hsub
    rw [hsub, rotAvg_linR2]
  exact upgrade_rotInv_order2 (rotAvg_smooth sR2) (fun θ w => rotAvg_rotInv _ θ w) hO3

/-- Lemma 5.1, equation (5.8) (second moment): `⟨E R^2⟩ = 2 I + O(I^2)`. -/
theorem avgER2_asymp {a : ℝ} (ha : 0 < a) :
    (fun w : ℂ => rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2) w - 2 * ‖w‖ ^ 2)
      =O[𝓝 (0 : ℂ)] fun w => ‖w‖ ^ 4 := by
  have sER2 : SmoothNear (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2) 0 :=
    smooth_fromW_fn ha ((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul (contDiff_fst.pow 2))
  have sR2 : SmoothNear (fun z => (fromW a z).1 ^ 2) 0 := smooth_fromW_fn ha (contDiff_fst.pow 2)
  have hO3 : (fun w : ℂ => rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2) w - 2 * ‖w‖ ^ 2)
      =O[𝓝 (0 : ℂ)] fun w => ‖w‖ ^ 3 := by
    have hE_O : (fun z : ℂ => Real.exp ((fromW a z).2 / a) - 1) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ := by
      have hd : DifferentiableAt ℝ (fun z : ℂ => Real.exp ((fromW a z).2 / a)) 0 :=
        ((smooth_fromW_fn ha (Real.contDiff_exp.comp (contDiff_snd.div_const a))).atBase.differentiableAt (by simp))
      simpa [fromW_zero ha] using hd.isBigO_sub.norm_right
    have hR2_O : (fun z : ℂ => (fromW a z).1 ^ 2) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 2 := by
      have hR1 : (fun z : ℂ => (fromW a z).1) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ := by
        have h := (((fromW_smooth ha).atBase.differentiableAt (by simp)).fst).isBigO_sub
        simpa [fromW_zero ha] using h.norm_right
      exact (hR1.mul hR1).congr (fun z => by ring) (fun z => by ring)
    have hdiff_O : (fun z : ℂ => (Real.exp ((fromW a z).2 / a) - 1) * (fromW a z).1 ^ 2)
        =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 3 :=
      (hE_O.mul hR2_O).congr (fun _ => rfl) (fun z => by ring)
    have havg := rotAvg_isBigO_pow
      (show SmoothNear (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 2 - (fromW a z).1 ^ 2) 0 by
        filter_upwards [sER2, sR2] with z h1 h2; exact h1.sub h2)
      (hdiff_O.congr (fun z => by ring) (fun _ => rfl))
    have hR2_3 : (fun w : ℂ => rotAvg (fun z => (fromW a z).1 ^ 2) w - 2 * ‖w‖ ^ 2)
        =O[𝓝 (0 : ℂ)] fun w => ‖w‖ ^ 3 :=
      (avgR2_asymp ha).trans (IsBigO.of_bound 1 (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
        have h1 : ‖w‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le
        rw [one_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) 4),
          Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) 3)]
        calc ‖w‖ ^ 4 = ‖w‖ ^ 3 * ‖w‖ := by ring
          _ ≤ ‖w‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ‖w‖ ^ 3 := mul_one _))
    refine (havg.add hR2_3).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [rotAvg_sub sER2 sR2] with w hsub
    rw [hsub]; ring
  exact upgrade_rotInv_order2 (rotAvg_smooth sER2) (fun θ w => rotAvg_rotInv _ θ w) hO3

/-- Lemma 5.1, equation (5.8) (third moment): `⟨E R^4⟩ = 6 I^2 + O(I^3)`. -/
theorem avgER4_asymp {a : ℝ} (ha : 0 < a) :
    (fun w : ℂ => rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 4) w - 6 * ‖w‖ ^ 4)
      =O[𝓝 (0 : ℂ)] fun w => ‖w‖ ^ 6 := by
  have sER4 : SmoothNear (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 4) 0 :=
    smooth_fromW_fn ha ((Real.contDiff_exp.comp (contDiff_snd.div_const a)).mul (contDiff_fst.pow 4))
  have sLin : SmoothNear (fun z : ℂ => (2 * z.re) ^ 4) 0 := Eventually.of_forall fun z =>
    (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt (x := z))).pow 4
  have hO5 : (fun w : ℂ => rotAvg (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 4) w - 6 * ‖w‖ ^ 4)
      =O[𝓝 (0 : ℂ)] fun w => ‖w‖ ^ 5 := by
    have hE_O : (fun z : ℂ => Real.exp ((fromW a z).2 / a) - 1) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ := by
      have hd := (smooth_fromW_fn ha (Real.contDiff_exp.comp (contDiff_snd.div_const a))).atBase.differentiableAt (by simp)
      simpa [fromW_zero ha] using hd.isBigO_sub.norm_right
    have hR1 : (fun z : ℂ => (fromW a z).1) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ := by
      have h := (((fromW_smooth ha).atBase.differentiableAt (by simp)).fst).isBigO_sub
      simpa [fromW_zero ha] using h.norm_right
    have hlin1 : (fun z : ℂ => 2 * z.re) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ :=
      IsBigO.of_bound 2 (Eventually.of_forall fun z => by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs, norm_norm]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (by norm_num))
    have hR4 : (fun z : ℂ => (fromW a z).1 ^ 4) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 := by
      obtain ⟨C, hCpos, hC⟩ := hR1.exists_pos
      refine IsBigO.of_bound (C ^ 4) (hC.bound.mono fun z hz => ?_)
      rw [norm_norm] at hz
      rw [norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) 4), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hz 4
    have ht1 : (fun z : ℂ => (Real.exp ((fromW a z).2 / a) - 1) * (fromW a z).1 ^ 4)
        =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 5 :=
      (hE_O.mul hR4).congr (fun _ => rfl) (fun z => by ring)
    have hpoly : (fun z : ℂ => ((fromW a z).1 + 2 * z.re) * ((fromW a z).1 ^ 2 + (2 * z.re) ^ 2))
        =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 3 := by
      have ha1 := hR1.add hlin1
      have hRsq : (fun z : ℂ => (fromW a z).1 ^ 2) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 2 :=
        (hR1.mul hR1).congr (fun z => by ring) (fun z => by ring)
      have hlsq : (fun z : ℂ => (2 * z.re) ^ 2) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 2 :=
        (hlin1.mul hlin1).congr (fun z => by ring) (fun z => by ring)
      have ha2 : (fun z : ℂ => (fromW a z).1 ^ 2 + (2 * z.re) ^ 2) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 2 :=
        hRsq.add hlsq
      exact (ha1.mul ha2).congr (fun _ => rfl) (fun z => by ring)
    have ht2 : (fun z : ℂ => (fromW a z).1 ^ 4 - (2 * z.re) ^ 4) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 5 :=
      ((fromW_R_err ha).mul hpoly).congr (fun z => by ring) (fun z => by ring)
    have hdiff_O : (fun z : ℂ => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 4 - (2 * z.re) ^ 4)
        =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 5 :=
      (ht1.add ht2).congr (fun z => by ring) (fun _ => rfl)
    have havg := rotAvg_isBigO_pow
      (show SmoothNear (fun z => Real.exp ((fromW a z).2 / a) * (fromW a z).1 ^ 4 - (2 * z.re) ^ 4) 0 by
        filter_upwards [sER4, sLin] with z h1 h2; exact h1.sub h2) hdiff_O
    refine havg.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [rotAvg_sub sER4 sLin] with w hsub
    rw [hsub, rotAvg_linR4]
  exact upgrade_rotInv_order4 (rotAvg_smooth sER4) (fun θ w => rotAvg_rotInv _ θ w) hO5

end ToralFSN
