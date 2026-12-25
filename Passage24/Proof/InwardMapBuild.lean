module

public import Passage24.Proof.InwardMap

/-!
# Construction of the extended inward map `InwardExtData` (Theorem 2.4)

Given `AdaptedLocalData` and `HeightInverseData`, builds `InwardExtData` for either
side `pos : Bool` with arbitrarily small perturbation size `(C_B + C_R) * (d₀ + ξ₀) ≤ γ_req`:
1. Smooth logarithmic quotient `logQuot t = ∫ s in 0..1, (1 - s * t)⁻¹` for `-log(1 - t) / t`.
2. Global `C^2` product/chain-rule helpers on `Three × ℝ`.
3. `Q_rem`, `P_rem`, `G_rem` via `hadamardDiv` in `d`, glued with the half-radius bump
   `bumpIcc (u₀ - r_u/2) (u₀ + r_u/2) (r_u/4)` to the Euler step of `δ * v1Field`.
4. Exact `O((exp λ)^2)` defect of `ϑ̄` from the PDE exported by `FlowGraph.exists_v1FlowGraph`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace Passage24.Proof

/-! ### 1. Smooth logarithmic quotient `logQuot t = -log(1 - t) / t` -/

/-- Smooth function equal to `-log (1 - t) / t` for `t < 1, t ≠ 0`, with `logQuot 0 = 1`. -/
def logQuot (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, (1 - s * t)⁻¹

lemma logQuot_zero : logQuot 0 = 1 := by simp [logQuot]

lemma logQuot_contDiffOn : ContDiffOn ℝ ∞ logQuot (Ioo (-1 : ℝ) 1) := by
  have hF : ContDiffOn ℝ ∞ (Function.uncurry fun (t s : ℝ) => (1 - s * t)⁻¹)
      (Ioo (-1 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1) := by
    intro q hq
    rw [uIcc_of_le zero_le_one] at hq
    have hpos : 0 < 1 - q.2 * q.1 := by
      have h1 : |q.2 * q.1| < 1 := by
        rw [abs_mul, abs_of_nonneg hq.2.1]
        exact (mul_le_mul_of_nonneg_right hq.2.2 (abs_nonneg _)).trans_lt (by simpa using abs_lt.mpr hq.1)
      linarith only [(abs_lt.mp h1).2]
    exact (((contDiffAt_const.sub (contDiffAt_snd.mul contDiffAt_fst)).inv hpos.ne')).contDiffWithinAt
  exact hF.parametric_intervalIntegral isOpen_Ioo

lemma mul_logQuot {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : t * logQuot t = -Real.log (1 - t) := by
  have hpos : ∀ s ∈ uIcc (0 : ℝ) 1, 0 < 1 - s * t := fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    have h1 : |s * t| < 1 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans_lt (by simpa using abs_lt.mpr ht)
    linarith only [(abs_lt.mp h1).2]
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => -Real.log (1 - τ * t)) (t * (1 - s * t)⁻¹) s := fun s hs => by
    have h1 : HasDerivAt (fun τ : ℝ => 1 - τ * t) (-t) s := by
      have := (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).mul_const t)
      exact this.congr_deriv (by ring)
    exact ((h1.log (hpos s hs).ne').neg).congr_deriv (by field_simp [(hpos s hs).ne'])
  have hc : ContinuousOn (fun s : ℝ => t * (1 - s * t)⁻¹) (uIcc (0 : ℝ) 1) := fun s hs =>
    (continuousAt_const.mul ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).inv₀
      (hpos s hs).ne')).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [show t * logQuot t = ∫ s in (0 : ℝ)..1, t * (1 - s * t)⁻¹ by
    rw [logQuot, ← intervalIntegral.integral_const_mul], hftc]
  simp

lemma logQuot_bounds {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    2 / 3 ≤ logQuot t ∧ logQuot t ≤ 2 := by
  have hlo : ∫ _s in (0 : ℝ)..1, (2 / 3 : ℝ) ≤ logQuot t :=
    intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (continuous_const.intervalIntegrable 0 1)
      ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).inv₀
        (fun s hs => by
          have : s * t ≤ 1 / 2 := (mul_le_mul_of_nonneg_left ht.2 hs.1).trans
            (mul_le_of_le_one_left (by norm_num) hs.2)
          change 1 - s * t ≠ 0
          linarith only [this]) |>.intervalIntegrable_of_Icc zero_le_one)
      (fun s hs => by
        have hpos : 0 < 1 - s * t := by
          have : s * t ≤ 1 / 2 := (mul_le_mul_of_nonneg_left ht.2 hs.1).trans
            (mul_le_of_le_one_left (by norm_num) hs.2)
          linarith only [this]
        have hup : 1 - s * t ≤ 3 / 2 := by
          have : -(1 / 2 : ℝ) ≤ s * t := by
            have := mul_le_mul_of_nonneg_left ht.1 hs.1
            linarith only [this, hs.2]
          linarith only [this]
        rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num]
        exact (inv_le_inv₀ (by norm_num) hpos).mpr hup)
  have hhi : logQuot t ≤ ∫ _s in (0 : ℝ)..1, (2 : ℝ) :=
    intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).inv₀
        (fun s hs => by
          have : s * t ≤ 1 / 2 := (mul_le_mul_of_nonneg_left ht.2 hs.1).trans
            (mul_le_of_le_one_left (by norm_num) hs.2)
          change 1 - s * t ≠ 0
          linarith only [this]) |>.intervalIntegrable_of_Icc zero_le_one)
      (continuous_const.intervalIntegrable 0 1)
      (fun s hs => by
        have hlb : 1 / 2 ≤ 1 - s * t := by
          have : s * t ≤ 1 / 2 := (mul_le_mul_of_nonneg_left ht.2 hs.1).trans
            (mul_le_of_le_one_left (by norm_num) hs.2)
          linarith only [this]
        rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
        exact (inv_le_inv₀ (by linarith only [hlb]) (by norm_num)).mpr hlb)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

/-! ### 2. `C^2` product and chain-rule helpers on finite-dimensional normed spaces -/

lemma c2_mul_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {Cf Cg : ℝ} (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf0 : ∀ x, |f x| ≤ Cf) (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ Cf)
    (hf2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ Cf)
    (hg0 : ∀ x, |g x| ≤ Cg) (hg1 : ∀ x, ‖fderiv ℝ g x‖ ≤ Cg)
    (hg2 : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ Cg) :
    (∀ x, |f x * g x| ≤ 4 * Cf * Cg) ∧
    (∀ x, ‖fderiv ℝ (fun y => f y * g y) x‖ ≤ 4 * Cf * Cg) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x‖ ≤ 4 * Cf * Cg) := by
  have hdf : ∀ x, DifferentiableAt ℝ f x := fun x => hf.differentiable (by norm_num) x
  have hdg : ∀ x, DifferentiableAt ℝ g x := fun x => hg.differentiable (by norm_num) x
  have hfd_f_d : ∀ x, DifferentiableAt ℝ (fderiv ℝ f) x := fun x =>
    (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) x
  have hfd_g_d : ∀ x, DifferentiableAt ℝ (fderiv ℝ g) x := fun x =>
    (hg.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) x
  have hfd1 : ∀ x, fderiv ℝ (fun y => f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    fun x => ((hdf x).hasFDerivAt.mul (hdg x).hasFDerivAt).fderiv
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [abs_mul]
    calc |f x| * |g x| ≤ Cf * Cg := mul_le_mul (hf0 x) (hg0 x) (abs_nonneg _) hCf
      _ ≤ 4 * Cf * Cg := by nlinarith only [hCf, hCg]
  · rw [hfd1 x]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change |f x * fderiv ℝ g x v + g x * fderiv ℝ f x v| ≤ _
    have t1 : |f x * fderiv ℝ g x v| ≤ Cf * Cg * ‖v‖ := by
      rw [abs_mul]
      exact (mul_le_mul (hf0 x) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hg1 x) (norm_nonneg v))) (abs_nonneg _) hCf).trans_eq (by ring)
    have t2 : |g x * fderiv ℝ f x v| ≤ Cg * Cf * ‖v‖ := by
      rw [abs_mul]
      exact (mul_le_mul (hg0 x) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hf1 x) (norm_nonneg v))) (abs_nonneg _) hCg).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add t1 t2).trans (by
      have h0 : 0 ≤ Cf * Cg * ‖v‖ := mul_nonneg (mul_nonneg hCf hCg) (norm_nonneg v)
      linarith only [h0]))
  · have hfg_eq : fderiv ℝ (fun y => f y * g y) = fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
      funext hfd1
    rw [hfg_eq]
    have hd := (((hdf x).hasFDerivAt.smul (hfd_g_d x).hasFDerivAt).add
      ((hdg x).hasFDerivAt.smul (hfd_f_d x).hasFDerivAt)).fderiv
    have hd' : fderiv ℝ (fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y) x =
        f x • fderiv ℝ (fderiv ℝ g) x + (fderiv ℝ f x).smulRight (fderiv ℝ g x) +
          (g x • fderiv ℝ (fderiv ℝ f) x + (fderiv ℝ g x).smulRight (fderiv ℝ f x)) := hd
    change ‖fderiv ℝ (fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y) x‖ ≤ _
    rw [hd']
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    change |(f x * (fderiv ℝ (fderiv ℝ g) x v w) + (fderiv ℝ f x v) * (fderiv ℝ g x w)) +
            (g x * (fderiv ℝ (fderiv ℝ f) x v w) + (fderiv ℝ g x v) * (fderiv ℝ f x w))| ≤ _
    have b_op2 : ∀ {h : X → ℝ} {Ch : ℝ}, 0 ≤ Ch →
        (∀ y, ‖fderiv ℝ (fderiv ℝ h) y‖ ≤ Ch) →
        |(fderiv ℝ (fderiv ℝ h) x v) w| ≤ Ch * ‖v‖ * ‖w‖ := fun hCh hh =>
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hh x) (norm_nonneg v)))
        (norm_nonneg w))
    have b_op1 : ∀ {h : X → ℝ} {Ch : ℝ}, 0 ≤ Ch →
        (∀ y, ‖fderiv ℝ h y‖ ≤ Ch) → ∀ u : X, |fderiv ℝ h x u| ≤ Ch * ‖u‖ := fun _ hh u =>
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hh x) (norm_nonneg u))
    have t1 : |f x * (fderiv ℝ (fderiv ℝ g) x v w)| ≤ Cf * Cg * ‖v‖ * ‖w‖ := by
      rw [abs_mul]
      exact (mul_le_mul (hf0 x) (b_op2 hCg hg2) (abs_nonneg _) hCf).trans_eq (by ring)
    have t2 : |(fderiv ℝ f x v) * (fderiv ℝ g x w)| ≤ Cf * Cg * ‖v‖ * ‖w‖ := by
      rw [abs_mul]
      exact (mul_le_mul (b_op1 hCf hf1 v) (b_op1 hCg hg1 w) (abs_nonneg _)
        (mul_nonneg hCf (norm_nonneg v))).trans_eq (by ring)
    have t3 : |g x * (fderiv ℝ (fderiv ℝ f) x v w)| ≤ Cf * Cg * ‖v‖ * ‖w‖ := by
      rw [abs_mul]
      exact (mul_le_mul (hg0 x) (b_op2 hCf hf2) (abs_nonneg _) hCg).trans_eq (by ring)
    have t4 : |(fderiv ℝ g x v) * (fderiv ℝ f x w)| ≤ Cf * Cg * ‖v‖ * ‖w‖ := by
      rw [abs_mul]
      exact (mul_le_mul (b_op1 hCg hg1 v) (b_op1 hCf hf1 w) (abs_nonneg _)
        (mul_nonneg hCg (norm_nonneg v))).trans_eq (by ring)
    calc _ ≤ |f x * (fderiv ℝ (fderiv ℝ g) x v w)| + |(fderiv ℝ f x v) * (fderiv ℝ g x w)| +
            (|g x * (fderiv ℝ (fderiv ℝ f) x v w)| + |(fderiv ℝ g x v) * (fderiv ℝ f x w)|) :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ 4 * Cf * Cg * ‖v‖ * ‖w‖ := by linarith only [t1, t2, t3, t4]

lemma c2_comp_real_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℝ → ℝ} {h : X → ℝ} {Cg Ch : ℝ} (hCg : 0 ≤ Cg) (hCh : 0 ≤ Ch)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (hg0 : ∀ t, |g (h t)| ≤ Cg)
    (hg1 : ∀ t, |deriv g (h t)| ≤ Cg)
    (hg2 : ∀ t, |deriv (deriv g) (h t)| ≤ Cg)
    (hh1 : ∀ x, ‖fderiv ℝ h x‖ ≤ Ch)
    (hh2 : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ Ch) :
    (∀ x, |g (h x)| ≤ Cg) ∧
    (∀ x, ‖fderiv ℝ (fun y => g (h y)) x‖ ≤ Cg * Ch) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (fun y => g (h y))) x‖ ≤ Cg * (Ch ^ 2 + Ch)) := by
  have hdg : ∀ t, DifferentiableAt ℝ g t := fun t => hg.differentiable (by norm_num) t
  have hdg' : ∀ t, DifferentiableAt ℝ (deriv g) t := fun t =>
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) g from hg)).2.2.differentiable
      (by norm_num)) t
  have hdh : ∀ x, DifferentiableAt ℝ h x := fun x => hh.differentiable (by norm_num) x
  have hdh' : ∀ x, DifferentiableAt ℝ (fderiv ℝ h) x := fun x =>
    (hh.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) x
  have hfd1 : ∀ x, fderiv ℝ (fun y => g (h y)) x = deriv g (h x) • fderiv ℝ h x := fun x =>
    ((hdg (h x)).hasDerivAt.comp_hasFDerivAt x (hdh x).hasFDerivAt).fderiv
  refine ⟨hg0, fun x => ?_, fun x => ?_⟩
  · rw [hfd1 x]
    exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCg hCh) fun v => by
      change |deriv g (h x) * fderiv ℝ h x v| ≤ Cg * Ch * ‖v‖
      rw [abs_mul]
      exact (mul_le_mul (hg1 x) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hh1 x) (norm_nonneg v))) (abs_nonneg _) hCg).trans_eq (by ring)
  · rw [show fderiv ℝ (fun y => g (h y)) = fun y => deriv g (h y) • fderiv ℝ h y from funext hfd1]
    have hd_a := (hdg' (h x)).hasDerivAt.comp_hasFDerivAt x (hdh x).hasFDerivAt
    have hd_s : fderiv ℝ (fun y => deriv g (h y) • fderiv ℝ h y) x =
        deriv g (h x) • fderiv ℝ (fderiv ℝ h) x +
          (deriv (deriv g) (h x) • fderiv ℝ h x).smulRight (fderiv ℝ h x) :=
      (hd_a.smul (hdh' x).hasFDerivAt).fderiv
    rw [hd_s]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCg (by positivity)) fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    change |deriv g (h x) * (fderiv ℝ (fderiv ℝ h) x v w) +
            (deriv (deriv g) (h x) * fderiv ℝ h x v) * fderiv ℝ h x w| ≤ _
    have t1 : |deriv g (h x) * (fderiv ℝ (fderiv ℝ h) x v w)| ≤ Cg * Ch * ‖v‖ * ‖w‖ := by
      rw [abs_mul]
      exact (mul_le_mul (hg1 x) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hh2 x) (norm_nonneg v))) (norm_nonneg w)))
        (abs_nonneg _) hCg).trans_eq (by ring)
    have t2 : |(deriv (deriv g) (h x) * fderiv ℝ h x v) * fderiv ℝ h x w| ≤ Cg * Ch ^ 2 * ‖v‖ * ‖w‖ := by
      rw [abs_mul, abs_mul]
      have h1 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hh1 x) (norm_nonneg v))
      have h2 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hh1 x) (norm_nonneg w))
      exact (mul_le_mul (mul_le_mul (hg2 x) h1 (abs_nonneg _) hCg) h2 (abs_nonneg _)
        (mul_nonneg hCg (mul_nonneg hCh (norm_nonneg v)))).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add t1 t2).trans_eq (by ring))

/-- Uniform second-derivative bound for `deltaExt d₀` with constant independent of `d₀`. -/
private lemma deltaExt_second_deriv_le_unif :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ d₀ lam : ℝ, |deriv (deriv (deltaExt d₀)) lam| ≤ C₂ * deltaExt d₀ lam := by
  let g₀ : ℝ → ℝ := fun t => 1 - pRamp (t / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hg₀_cd : ContDiff ℝ ∞ g₀ :=
    contDiff_const.sub (pRamp_contDiff.comp (contDiff_id.div_const _))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.log 2)).exists_bound_of_continuousOn
    (contDiff_infty_iff_deriv.mp hg₀_cd).2.continuous.continuousOn
  have hM_all : ∀ t : ℝ, |deriv g₀ t| ≤ max M 0 := fun t => by
    by_cases h1 : t < 0
    · have hev : g₀ =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds h1) fun s hs => by
          dsimp only [g₀]; rw [pRamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs.le hlog2.le), sub_zero]
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
    · by_cases h2 : Real.log 2 < t
      · have hev : g₀ =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds h2) fun s hs => by
            dsimp only [g₀]; rw [pRamp_of_one_le ((one_le_div hlog2).mpr hs.le), sub_self]
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
      · exact (show |deriv g₀ t| ≤ M by simpa [Real.norm_eq_abs] using hM t ⟨le_of_not_gt h1, le_of_not_gt h2⟩).trans
          (le_max_left _ _)
  refine ⟨1 + max M 0, by linarith only [le_max_right M 0], fun d₀ lam => ?_⟩
  let g : ℝ → ℝ := fun t => g₀ (t - Real.log d₀)
  have hdeq : deriv (deltaExt d₀) = fun t => deltaExt d₀ t * g t := funext fun t => by
    simpa [g, g₀] using (deltaExt_hasDerivAt d₀ t).deriv
  have hg_d : HasDerivAt g (deriv g₀ (lam - Real.log d₀)) lam := by
    have := ((contDiff_infty_iff_deriv.mp hg₀_cd).1 (lam - Real.log d₀)).hasDerivAt.comp lam
      ((hasDerivAt_id' lam).sub_const (Real.log d₀))
    simpa only [mul_one, Function.comp_def] using this
  have hδ_d : HasDerivAt (deltaExt d₀) (deltaExt d₀ lam * g lam) lam := by
    simpa [g, g₀] using deltaExt_hasDerivAt d₀ lam
  have hd2 : HasDerivAt (deriv (deltaExt d₀))
      ((deltaExt d₀ lam * g lam) * g lam + deltaExt d₀ lam * deriv g₀ (lam - Real.log d₀)) lam := by
    rw [hdeq]; exact hδ_d.mul hg_d
  rw [hd2.deriv]
  have hgp : g lam ∈ Icc (0 : ℝ) 1 := by
    have hm := pRamp_mem_Icc ((lam - Real.log d₀) / Real.log 2)
    exact ⟨by dsimp [g, g₀]; linarith only [hm.2], by dsimp [g, g₀]; linarith only [hm.1]⟩
  have hdp := deltaExt_pos d₀ lam
  calc |(deltaExt d₀ lam * g lam) * g lam + deltaExt d₀ lam * deriv g₀ (lam - Real.log d₀)|
      ≤ |(deltaExt d₀ lam * g lam) * g lam| + |deltaExt d₀ lam * deriv g₀ (lam - Real.log d₀)| :=
        abs_add_le _ _
    _ = deltaExt d₀ lam * (g lam) ^ 2 + deltaExt d₀ lam * |deriv g₀ (lam - Real.log d₀)| := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hdp.le hgp.1) hgp.1), abs_mul, abs_of_pos hdp]; ring
    _ ≤ deltaExt d₀ lam * 1 + deltaExt d₀ lam * max M 0 := add_le_add
        (mul_le_mul_of_nonneg_left (by nlinarith only [hgp.1, hgp.2]) hdp.le)
        (mul_le_mul_of_nonneg_left (hM_all _) hdp.le)
    _ = (1 + max M 0) * deltaExt d₀ lam := by ring

private lemma c2_deltaExt_bound :
    ∃ C_δ : ℝ, 1 ≤ C_δ ∧ ∀ {d₀ : ℝ}, 0 < d₀ →
      let δ : Three × ℝ → ℝ := fun q => deltaExt d₀ q.1.1
      ContDiff ℝ 3 δ ∧
      (∀ q, |δ q| ≤ C_δ * d₀) ∧
      (∀ q, ‖fderiv ℝ δ q‖ ≤ C_δ * d₀) ∧
      (∀ q, ‖fderiv ℝ (fderiv ℝ δ) q‖ ≤ C_δ * d₀) := by
  obtain ⟨C₂, hC₂, hC₂_bd⟩ := deltaExt_second_deriv_le_unif
  refine ⟨max (2 * C₂) 2, by linarith only [le_max_right (2 * C₂) 2], fun {d₀} hd₀ => ?_⟩
  let C_δ := max (2 * C₂) 2
  have hC2_le : 2 ≤ C_δ := le_max_right _ _
  have hC2C_le : 2 * C₂ ≤ C_δ := le_max_left _ _
  let L : Three × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ Three ℝ)
  have hL_n : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    rw [one_mul]; exact (norm_fst_le q.1).trans (norm_fst_le q)
  have hcd : ContDiff ℝ 3 (fun q : Three × ℝ => deltaExt d₀ (L q)) :=
    ((deltaExt_contDiff d₀).of_le (by simp)).comp L.contDiff
  have hb0 : ∀ q : Three × ℝ, |deltaExt d₀ (L q)| ≤ C_δ * d₀ := fun q => by
    rw [abs_of_pos (deltaExt_pos d₀ _)]
    exact (deltaExt_le hd₀ _).trans (mul_le_mul_of_nonneg_right hC2_le hd₀.le)
  have hbd1 : ∀ t, |deriv (deltaExt d₀) t| ≤ C_δ * d₀ := fun t => by
    rw [abs_of_nonneg (deltaExt_deriv_nonneg d₀ t)]
    exact (deltaExt_deriv_le d₀ t).trans ((deltaExt_le hd₀ t).trans (mul_le_mul_of_nonneg_right hC2_le hd₀.le))
  have hbd2 : ∀ t, |deriv (deriv (deltaExt d₀)) t| ≤ C_δ * d₀ := fun t =>
    (hC₂_bd d₀ t).trans ((mul_le_mul_of_nonneg_left (deltaExt_le hd₀ t) hC₂.le).trans
      (by nlinarith only [hC2C_le, hd₀]))
  have hfd1 : ∀ q : Three × ℝ, fderiv ℝ (fun p => deltaExt d₀ (L p)) q = deriv (deltaExt d₀) (L q) • L :=
    fun q => (((deltaExt_contDiff d₀).differentiable (by simp) (L q)).hasDerivAt.comp_hasFDerivAt q L.hasFDerivAt).fderiv
  refine ⟨hcd, hb0, fun q => ?_, fun q => ?_⟩
  · change ‖fderiv ℝ (fun p => deltaExt d₀ (L p)) q‖ ≤ C_δ * d₀
    rw [hfd1 q]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      change |deriv (deltaExt d₀) (L q) * L v| ≤ _
      rw [abs_mul]
      exact (mul_le_mul (hbd1 _) ((L.le_opNorm v).trans
        ((mul_le_mul_of_nonneg_right hL_n (norm_nonneg v)).trans_eq (one_mul _)))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · change ‖fderiv ℝ (fderiv ℝ (fun p => deltaExt d₀ (L p))) q‖ ≤ C_δ * d₀
    rw [show fderiv ℝ (fun p => deltaExt d₀ (L p)) = fun p => deriv (deltaExt d₀) (L p) • L from funext hfd1]
    have hd1 : DifferentiableAt ℝ (deriv (deltaExt d₀)) (L q) :=
      ((contDiff_infty_iff_deriv.mp (deltaExt_contDiff d₀)).2.differentiable (by simp)) (L q)
    have hfd2 : fderiv ℝ (fun p => deriv (deltaExt d₀) (L p) • L) q =
        (deriv (deriv (deltaExt d₀)) (L q) • L).smulRight L :=
      (hd1.hasDerivAt.comp_hasFDerivAt q L.hasFDerivAt).smul_const L |>.fderiv
    rw [hfd2]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
        change |(deriv (deriv (deltaExt d₀)) (L q) * L v) * L w| ≤ _
        rw [abs_mul, abs_mul]
        have hv := (L.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hL_n (norm_nonneg v)).trans_eq (one_mul _))
        have hw := (L.le_opNorm w).trans ((mul_le_mul_of_nonneg_right hL_n (norm_nonneg w)).trans_eq (one_mul _))
        exact (mul_le_mul (mul_le_mul (hbd2 _) hv (abs_nonneg _) (by positivity)) hw (abs_nonneg _)
          (mul_nonneg (by positivity) (norm_nonneg v))).trans_eq (by ring)

private lemma c2_bump_shift_bound {a b δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ c : ℝ,
      let f : ℝ → ℝ := fun t => bumpIcc (c + a) (c + b) δ t
      (∀ t, |f t| ≤ M) ∧ (∀ t, |deriv f t| ≤ M) ∧ (∀ t, |deriv (deriv f) t| ≤ M) := by
  let g : ℝ → ℝ := bumpIcc a b δ
  have hcd := bumpIcc_contDiff a b δ
  have hg1_c : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hcd).2.continuous
  have hg2_c : Continuous (deriv (deriv g)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hcd).2).2.continuous
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := a - δ) (b := b + δ)).exists_bound_of_continuousOn hg1_c.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := a - δ) (b := b + δ)).exists_bound_of_continuousOn hg2_c.continuousOn
  let M := max (max M1 M2) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg_zero : ∀ t, t ∉ Icc (a - δ) (b + δ) → g =ᶠ[𝓝 t] fun _ => (0 : ℝ) := fun t ht => by
    have hor : t < a - δ ∨ b + δ < t := by
      by_contra hc; push Not at hc; exact ht ⟨hc.1, hc.2⟩
    rcases hor with hlt | hgt
    · exact Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => bumpIcc_eq_zero_of_le hδ hs.le
    · exact Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs => bumpIcc_eq_zero_of_ge hδ hs.le
  refine ⟨M, hM_pos, fun c => ?_⟩
  have hsh : ∀ t, bumpIcc (c + a) (c + b) δ t = g (t - c) := fun t => by
    dsimp [g, bumpIcc]
    have h1 : t - (c + a - δ) = t - c - (a - δ) := by ring
    have h2 : t - (c + b) = t - c - b := by ring
    rw [h1, h2]
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have hm := bumpIcc_mem_Icc (c + a) (c + b) δ t
    rw [abs_of_nonneg hm.1]; exact hm.2.trans (le_max_right _ _)
  · have hd : deriv (fun s => bumpIcc (c + a) (c + b) δ s) t = deriv g (t - c) := by
      rw [show (fun s => bumpIcc (c + a) (c + b) δ s) = fun s => g (s - c) from funext hsh]
      have := ((contDiff_infty_iff_deriv.mp hcd).1 (t - c)).hasDerivAt.comp t
        ((hasDerivAt_id' t).sub_const c)
      simpa only [mul_one, Function.comp_def] using this.deriv
    rw [hd]
    by_cases ht : t - c ∈ Icc (a - δ) (b + δ)
    · exact (hM1 _ ht).trans ((le_max_left _ _).trans (le_max_left _ _))
    · have h0 := (hg_zero _ ht).deriv.eq_of_nhds
      rw [show deriv g (t - c) = 0 by simpa using h0, abs_zero]; exact hM_pos.le
  · have hfd1 : deriv (fun s => bumpIcc (c + a) (c + b) δ s) = fun s => deriv g (s - c) := funext fun s => by
      rw [show (fun r => bumpIcc (c + a) (c + b) δ r) = fun r => g (r - c) from funext hsh]
      have := ((contDiff_infty_iff_deriv.mp hcd).1 (s - c)).hasDerivAt.comp s
        ((hasDerivAt_id' s).sub_const c)
      simpa only [mul_one, Function.comp_def] using this.deriv
    rw [hfd1]
    have hd2 : deriv (fun s => deriv g (s - c)) t = deriv (deriv g) (t - c) := by
      have := ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hcd).2).1 (t - c)).hasDerivAt.comp t
        ((hasDerivAt_id' t).sub_const c)
      simpa only [mul_one, Function.comp_def] using this.deriv
    rw [hd2]
    by_cases ht : t - c ∈ Icc (a - δ) (b + δ)
    · exact (hM2 _ ht).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have h0 : deriv (deriv g) (t - c) = 0 := by
        have h1 : deriv g =ᶠ[𝓝 (t - c)] fun _ => (0 : ℝ) := by
          have := (hg_zero _ ht).deriv; simpa using this
        simpa using (h1.deriv).eq_of_nhds
      rw [h0, abs_zero]; exact hM_pos.le

private lemma c2_clamp_shift_bound {a b δ : ℝ} (_hab : a ≤ b) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ c : ℝ,
      let f : ℝ → ℝ := fun t => clampIcc (c + a) (c + b) δ t
      (∀ t, |deriv f t| ≤ M) ∧ (∀ t, |deriv (deriv f) t| ≤ M) := by
  obtain ⟨Mb, hMb, hbm⟩ := c2_bump_shift_bound (a := a) (b := b) hδ
  refine ⟨Mb, hMb, fun c => ?_⟩
  have hfd1 : deriv (fun t => clampIcc (c + a) (c + b) δ t) = fun t => bumpIcc (c + a) (c + b) δ t :=
    funext fun t => (clampIcc_hasDerivAt _ _ _ t).deriv
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [hfd1]; exact (hbm c).1 t
  · rw [hfd1]; exact (hbm c).2.1 t

/-! ### 3. Main builder: `exists_inwardExtData` -/

namespace AdaptedLocalData

variable {Λ E : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀)

/-- Helper: second-order Taylor bound on a `C^2` real function `f : Plane → ℝ`. -/
private lemma taylor1_plane {f : Plane → ℝ} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf : ContDiff ℝ 2 f) (h2 : ∀ p, ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ M₂)
    (p v : Plane) :
    |f (p + v) - f p - fderiv ℝ f p v| ≤ M₂ * ‖v‖ ^ 2 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => f (p + τ • v) - τ * fderiv ℝ f p v)
        (fderiv ℝ f (p + t • v) v - fderiv ℝ f p v) t := fun t _ => by
    have hin : HasDerivAt (fun τ : ℝ => p + τ • v) v t := by
      have := ((hasDerivAt_id' t).smul_const v).const_add p; rwa [one_smul] at this
    have h1 := (hf.differentiable (by norm_num) (p + t • v)).hasFDerivAt.comp_hasDerivAt t hin
    have h2' := (hasDerivAt_id' t).mul_const (fderiv ℝ f p v)
    have h3 : HasDerivAt (fun τ : ℝ => f (p + τ • v) - τ * fderiv ℝ f p v)
        (fderiv ℝ f (p + t • v) v - 1 * fderiv ℝ f p v) t := h1.sub h2'
    simpa only [one_mul] using h3
  have hc : ContinuousOn (fun t : ℝ => fderiv ℝ f (p + t • v) v - fderiv ℝ f p v) (Icc 0 1) :=
    ((((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const).sub
      continuous_const).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc zero_le_one)
  have heq : f (p + v) - f p - fderiv ℝ f p v =
      ∫ t in (0 : ℝ)..1, (fderiv ℝ f (p + t • v) v - fderiv ℝ f p v) := by
    rw [hftc]; simp only [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero]; ring
  rw [heq]
  have hlip : ∀ y : Plane, ‖fderiv ℝ f y - fderiv ℝ f p‖ ≤ M₂ * ‖y - p‖ := fun y =>
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun q _ => (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) q)
      (fun q _ => h2 q) convex_univ (mem_univ p) (mem_univ y)
  calc |∫ t in (0 : ℝ)..1, (fderiv ℝ f (p + t • v) v - fderiv ℝ f p v)|
      ≤ ∫ t in (0 : ℝ)..1, |fderiv ℝ f (p + t • v) v - fderiv ℝ f p v| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, (M₂ * ‖v‖ ^ 2) :=
        intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          (hc.abs.intervalIntegrable_of_Icc zero_le_one)
          (continuous_const.intervalIntegrable 0 1) fun t ht => by
          have hn : ‖p + t • v - p‖ ≤ ‖v‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            exact mul_le_of_le_one_left (norm_nonneg v) ht.2
          calc |fderiv ℝ f (p + t • v) v - fderiv ℝ f p v|
              ≤ ‖fderiv ℝ f (p + t • v) - fderiv ℝ f p‖ * ‖v‖ := by
                simpa [Real.norm_eq_abs, sub_apply] using
                  ContinuousLinearMap.le_opNorm (fderiv ℝ f (p + t • v) - fderiv ℝ f p) v
            _ ≤ (M₂ * ‖p + t • v - p‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (hlip (p + t • v)) (norm_nonneg v)
            _ ≤ (M₂ * ‖v‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hM₂) (norm_nonneg v)
            _ = M₂ * ‖v‖ ^ 2 := by ring
    _ = M₂ * ‖v‖ ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Four-coordinate space `(d, E₀, u, ϑ)`. -/
abbrev Four := ℝ × ℝ × ℝ × ℝ

/-- Bundled product of two continuous linear maps as a continuous linear map of norm `≤ 1`. -/
private def prodCLM {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    ((X →L[ℝ] Y) × (X →L[ℝ] Z)) →L[ℝ] (X →L[ℝ] Y × Z) :=
  LinearMap.mkContinuous
    { toFun := fun p => p.1.prod p.2
      map_add' := fun p q => by ext x <;> rfl
      map_smul' := fun r p => by ext x <;> rfl }
    1
    (fun p => ContinuousLinearMap.opNorm_le_bound _ (by rw [one_mul]; exact norm_nonneg p) fun x => by
      rw [one_mul]
      exact max_le
        ((p.1.le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg x)))
        ((p.2.le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg x))))

private lemma hasFDerivAt_clm_prod {W X Y Z : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : W → X →L[ℝ] Y} {g : W → X →L[ℝ] Z}
    {f' : W →L[ℝ] (X →L[ℝ] Y)} {g' : W →L[ℝ] (X →L[ℝ] Z)} {w : W}
    (hf : HasFDerivAt f f' w) (hg : HasFDerivAt g g' w) :
    HasFDerivAt (fun r => (f r).prod (g r)) ((prodCLM (X := X) (Y := Y) (Z := Z)).comp (f'.prod g')) w :=
  (prodCLM (X := X) (Y := Y) (Z := Z)).hasFDerivAt.comp w (hf.prodMk hg)

/-- Helper: uniform `C^3` / `C^2`-boundedness for a `C^3` function `F : Λ → Four → ℝ`
on a compact box when evaluated at clamped arguments `(μ, δ(λ), ξ₀ * Ẽ(E₀), u_c(u), θ_c(ϑ))`. -/
lemma c2_clamped_box_bound
    {F : Λ → Four → ℝ}
    {δ_0 d_max r_u r_ϑ : ℝ} (hδ_0 : 0 < δ_0) (hd_max : 0 < d_max) (hr_u : 0 < r_u) (hr_ϑ : 0 < r_ϑ)
    (hF_cd : ContDiffOn ℝ 3 (fun p : Λ × Four => F p.1 p.2)
      (ball μ₀ (2 * δ_0) ×ˢ
        (Ioo (-2 * d_max) (2 * d_max) ×ˢ (Ioo (-1 : ℝ) 2 ×ˢ
          (Ioo (A.u0 μ₀ - 2 * r_u) (A.u0 μ₀ + 2 * r_u) ×ˢ Ioo (-2 * r_ϑ) (2 * r_ϑ))))))
    (hu0_shift : ∀ μ ∈ ball μ₀ δ_0, |A.u0 μ - A.u0 μ₀| ≤ r_u / 4) :
    ∃ M : ℝ, 0 < M ∧ ∀ d₀, 0 < d₀ → 2 * d₀ ≤ d_max → ∀ ξ₀, 0 < ξ₀ → ξ₀ ≤ 1 →
      ∀ μ ∈ ball μ₀ δ_0,
        let ψ : Three × ℝ → Four := fun q =>
          (deltaExt d₀ q.1.1, ξ₀ * clampIcc 0 1 (1 / 4) q.1.2.1,
           clampIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) q.1.2.2,
           clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) q.2)
        ContDiff ℝ 3 (fun q => F μ (ψ q)) ∧
        (∀ q, |F μ (ψ q)| ≤ M) ∧
        (∀ q, ‖fderiv ℝ (fun q => F μ (ψ q)) q‖ ≤ M) ∧
        (∀ q, ‖fderiv ℝ (fderiv ℝ (fun q => F μ (ψ q))) q‖ ≤ M) := by
  let K_μ : Set Λ := closedBall μ₀ δ_0
  let K_d : Set ℝ := Icc (-d_max) d_max
  let K_E : Set ℝ := Icc (-(1 / 4) : ℝ) (5 / 4)
  let K_u : Set ℝ := Icc (A.u0 μ₀ - 7 * r_u / 4) (A.u0 μ₀ + 7 * r_u / 4)
  let K_θ : Set ℝ := Icc (-3 * r_ϑ / 2) (3 * r_ϑ / 2)
  let K_all : Set (Λ × Four) := K_μ ×ˢ (K_d ×ˢ (K_E ×ˢ (K_u ×ˢ K_θ)))
  let U_all : Set (Λ × Four) :=
    ball μ₀ (2 * δ_0) ×ˢ
      (Ioo (-2 * d_max) (2 * d_max) ×ˢ (Ioo (-1 : ℝ) 2 ×ˢ
        (Ioo (A.u0 μ₀ - 2 * r_u) (A.u0 μ₀ + 2 * r_u) ×ˢ Ioo (-2 * r_ϑ) (2 * r_ϑ))))
  have hU_open : IsOpen U_all :=
    isOpen_ball.prod (isOpen_Ioo.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)))
  have hK_sub : K_all ⊆ U_all := fun p hp =>
    ⟨(mem_closedBall.mp hp.1).trans_lt (by linarith only [hδ_0]),
     ⟨by linarith only [hp.2.1.1, hd_max], by linarith only [hp.2.1.2, hd_max]⟩,
     ⟨by linarith only [hp.2.2.1.1], by linarith only [hp.2.2.1.2]⟩,
     ⟨by linarith only [hp.2.2.2.1.1, hr_u], by linarith only [hp.2.2.2.1.2, hr_u]⟩,
     ⟨by linarith only [hp.2.2.2.2.1, hr_ϑ], by linarith only [hp.2.2.2.2.2, hr_ϑ]⟩⟩
  have hK_comp : IsCompact K_all :=
    (isCompact_closedBall μ₀ δ_0).prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  let F_u : Λ × Four → ℝ := fun p => F p.1 p.2
  have hF0_c : ContinuousOn F_u K_all := hF_cd.continuousOn.mono hK_sub
  have hF1_c : ContinuousOn (fderiv ℝ F_u) K_all := fun p hp =>
    ((hF_cd.contDiffAt (hU_open.mem_nhds (hK_sub hp))).fderiv_right
      (m := (2 : ℕ)) (by norm_cast)).continuousAt.continuousWithinAt
  have hF2_c : ContinuousOn (fun p => ‖fderiv ℝ (fderiv ℝ F_u) p‖) K_all := fun p hp =>
    (((hF_cd.contDiffAt (hU_open.mem_nhds (hK_sub hp))).fderiv_right
      (m := (2 : ℕ)) (by norm_cast)).fderiv_right
      (m := (1 : ℕ)) (by norm_cast)).continuousAt.norm.continuousWithinAt
  obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn hF0_c
  obtain ⟨M1, hM1⟩ := hK_comp.exists_bound_of_continuousOn hF1_c
  obtain ⟨M2, hM2⟩ := hK_comp.exists_bound_of_continuousOn hF2_c
  obtain ⟨C₂, hC₂, hC₂_bd⟩ := deltaExt_second_deriv_le_unif
  obtain ⟨Mu, hMu, hbu⟩ := c2_bump_shift_bound (a := -r_u) (b := r_u) (half_pos hr_u)
  obtain ⟨Mθ, hMθ, hbθ⟩ := c2_bump_shift_bound (a := -r_ϑ) (b := r_ϑ) (half_pos hr_ϑ)
  obtain ⟨ME, hME, hbE⟩ := c2_bump_shift_bound (a := (0 : ℝ)) (b := 1) (by norm_num : (0 : ℝ) < 1 / 4)
  let MF := max (max M0 M1) (max M2 1)
  have hMF : 0 < MF := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  let Mψ := max (max (max (max (2 * C₂) 2 * d_max) Mu) (max Mθ ME)) 1
  have hMψ : 0 < Mψ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨MF * (Mψ ^ 2 + Mψ + 1), by positivity, fun d₀ hd₀ h2d₀ ξ₀ hξ₀ hξ1 μ hμ => ?_⟩
  let ψ : Three × ℝ → Four := fun q =>
    (deltaExt d₀ q.1.1, ξ₀ * clampIcc 0 1 (1 / 4) q.1.2.1,
     clampIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) q.1.2.2,
     clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) q.2)
  let Ψ : Three × ℝ → Λ × Four := fun q => (μ, ψ q)
  have hψ_mem : ∀ q, Ψ q ∈ K_all := fun q => by
    have hδm := deltaExt_le hd₀ q.1.1
    have hδp := deltaExt_pos d₀ q.1.1
    have hEm := clampIcc_mem_Icc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 4) q.1.2.1
    have hum := clampIcc_mem_Icc (by linarith only [hr_u] : A.u0 μ - r_u ≤ A.u0 μ + r_u) (half_pos hr_u) q.1.2.2
    have hθm := clampIcc_mem_Icc (by linarith only [hr_ϑ] : -r_ϑ ≤ r_ϑ) (half_pos hr_ϑ) q.2
    have hush := abs_le.mp (hu0_shift μ hμ)
    refine ⟨mem_closedBall.mpr (mem_ball.mp hμ).le,
      ⟨by linarith only [hδp, hd_max], by linarith only [hδm, h2d₀]⟩,
      ⟨by nlinarith only [hEm.1, hξ₀, hξ1], by nlinarith only [hEm.2, hξ₀, hξ1]⟩,
      ⟨by linarith only [hum.1, hush.1, hr_u], by linarith only [hum.2, hush.2, hr_u]⟩,
      ⟨by linarith only [hθm.1, hr_ϑ], by linarith only [hθm.2, hr_ϑ]⟩⟩
  have hψ_cd : ContDiff ℝ 3 ψ :=
    (((deltaExt_contDiff d₀).of_le (by simp : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞)).comp (contDiff_fst.comp contDiff_fst)).prodMk
      ((contDiff_const.mul (((clampIcc_contDiff _ _ _).of_le (by simp : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞)).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))).prodMk
       ((((clampIcc_contDiff _ _ _).of_le (by simp : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞)).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk
        (((clampIcc_contDiff _ _ _).of_le (by simp : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞)).comp contDiff_snd)))
  have hΨ_cd : ContDiff ℝ 3 Ψ := contDiff_const.prodMk hψ_cd
  have hcomp_cd : ContDiff ℝ 3 (fun q => F μ (ψ q)) :=
    contDiff_iff_contDiffAt.mpr fun q =>
      ((hF_cd.contDiffAt (hU_open.mem_nhds (hK_sub (hψ_mem q)))).comp q hΨ_cd.contDiffAt)
  let L1 : Three × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ Three ℝ)
  let L2 : Three × ℝ →L[ℝ] ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp (ContinuousLinearMap.fst ℝ Three ℝ)
  let L3 : Three × ℝ →L[ℝ] ℝ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp (ContinuousLinearMap.fst ℝ Three ℝ)
  let L4 : Three × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Three ℝ
  have hψ_hfd : ∀ q, HasFDerivAt ψ
      ((deriv (deltaExt d₀) (L1 q) • L1).prod
        (((ξ₀ * bumpIcc 0 1 (1 / 4) (L2 q)) • L2).prod
         ((bumpIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) (L3 q) • L3).prod
          (bumpIcc (-r_ϑ) r_ϑ (r_ϑ / 2) (L4 q) • L4)))) q := fun q => by
    have hd1 := ((deltaExt_contDiff d₀).differentiable (by simp) (L1 q)).hasDerivAt.comp_hasFDerivAt q L1.hasFDerivAt
    have hd2 := ((clampIcc_hasDerivAt 0 1 (1 / 4) (L2 q)).const_mul ξ₀).comp_hasFDerivAt q L2.hasFDerivAt
    have hd3 := (clampIcc_hasDerivAt (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) (L3 q)).comp_hasFDerivAt q L3.hasFDerivAt
    have hd4 := (clampIcc_hasDerivAt (-r_ϑ) r_ϑ (r_ϑ / 2) (L4 q)).comp_hasFDerivAt q L4.hasFDerivAt
    exact hd1.prodMk (hd2.prodMk (hd3.prodMk hd4))
  have hψ1 : ∀ q, ‖fderiv ℝ ψ q‖ ≤ Mψ := fun q => by
    have hdδ : |deriv (deltaExt d₀) q.1.1| ≤ Mψ := by
      rw [abs_of_nonneg (deltaExt_deriv_nonneg d₀ _)]
      exact (deltaExt_deriv_le d₀ _).trans ((deltaExt_le hd₀ _).trans
        ((by nlinarith only [h2d₀, hd_max, le_max_right (2 * C₂) 2] :
          2 * d₀ ≤ max (2 * C₂) 2 * d_max).trans
          (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))))
    have hdE : |ξ₀ * bumpIcc 0 1 (1 / 4) q.1.2.1| ≤ Mψ := by
      rw [abs_mul, abs_of_pos hξ₀]
      have h := (hbE 0).1 q.1.2.1; simp only [zero_add] at h
      exact (mul_le_of_le_one_left (abs_nonneg _) hξ1).trans
        (h.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))
    have hdu : |bumpIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) q.1.2.2| ≤ Mψ := by
      have h := (hbu (A.u0 μ)).1 q.1.2.2
      rw [show A.u0 μ + -r_u = A.u0 μ - r_u by ring] at h
      exact h.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    have hdθ : |bumpIcc (-r_ϑ) r_ϑ (r_ϑ / 2) q.2| ≤ Mψ := by
      have h := (hbθ 0).1 q.2; simp only [zero_add] at h
      exact h.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    rw [(hψ_hfd q).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hMψ.le fun v => ?_
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · change |deriv (deltaExt d₀) q.1.1 * v.1.1| ≤ Mψ * ‖v‖
      rw [abs_mul]; exact mul_le_mul hdδ
        ((norm_fst_le v.1).trans (norm_fst_le v)) (abs_nonneg _) hMψ.le
    · change |(ξ₀ * bumpIcc 0 1 (1 / 4) q.1.2.1) * v.1.2.1| ≤ Mψ * ‖v‖
      rw [abs_mul]; exact mul_le_mul hdE
        ((norm_fst_le v.1.2).trans ((norm_snd_le v.1).trans (norm_fst_le v))) (abs_nonneg _) hMψ.le
    · change |bumpIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) q.1.2.2 * v.1.2.2| ≤ Mψ * ‖v‖
      rw [abs_mul]; exact mul_le_mul hdu
        ((norm_snd_le v.1.2).trans ((norm_snd_le v.1).trans (norm_fst_le v))) (abs_nonneg _) hMψ.le
    · change |bumpIcc (-r_ϑ) r_ϑ (r_ϑ / 2) q.2 * v.2| ≤ Mψ * ‖v‖
      rw [abs_mul]; exact mul_le_mul hdθ (norm_snd_le v) (abs_nonneg _) hMψ.le
  have hψ2 : ∀ q, ‖fderiv ℝ (fderiv ℝ ψ) q‖ ≤ Mψ := fun q => by
    have hdδ2 : |deriv (deriv (deltaExt d₀)) q.1.1| ≤ Mψ := by
      have hde_le : deltaExt d₀ q.1.1 ≤ 2 * d₀ := deltaExt_le hd₀ q.1.1
      have hde_pos : 0 < deltaExt d₀ q.1.1 := deltaExt_pos d₀ q.1.1
      have hm1 : C₂ * deltaExt d₀ q.1.1 ≤ (2 * C₂) * d₀ := by nlinarith only [hde_le, hC₂]
      have hm2 : (2 * C₂) * d₀ ≤ max (2 * C₂) 2 * d_max := by
        nlinarith only [h2d₀, hd₀, hC₂, le_max_left (2 * C₂) 2]
      exact ((hC₂_bd d₀ q.1.1).trans (hm1.trans hm2)).trans
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    have hdE2 : |ξ₀ * deriv (bumpIcc 0 1 (1 / 4)) q.1.2.1| ≤ Mψ := by
      rw [abs_mul, abs_of_pos hξ₀]
      have h := (hbE 0).2.1 q.1.2.1; simp only [zero_add] at h
      exact (mul_le_of_le_one_left (abs_nonneg _) hξ1).trans
        (h.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))
    have hdu2 : |deriv (bumpIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2)) q.1.2.2| ≤ Mψ := by
      have h := (hbu (A.u0 μ)).2.1 q.1.2.2
      rw [show A.u0 μ + -r_u = A.u0 μ - r_u by ring] at h
      exact h.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    have hdθ2 : |deriv (bumpIcc (-r_ϑ) r_ϑ (r_ϑ / 2)) q.2| ≤ Mψ := by
      have h := (hbθ 0).2.1 q.2; simp only [zero_add] at h
      exact h.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    have hfd_eq : fderiv ℝ ψ = fun r =>
        (deriv (deltaExt d₀) (L1 r) • L1).prod
          (((ξ₀ * bumpIcc 0 1 (1 / 4) (L2 r)) • L2).prod
           ((bumpIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) (L3 r) • L3).prod
            (bumpIcc (-r_ϑ) r_ϑ (r_ϑ / 2) (L4 r) • L4))) := funext fun r => (hψ_hfd r).fderiv
    have hd1 := (((contDiff_infty_iff_deriv.mp (deltaExt_contDiff d₀)).2.differentiable (by simp) (L1 q)).hasDerivAt.comp_hasFDerivAt q L1.hasFDerivAt).smul_const L1
    have hd2 := ((((contDiff_infty_iff_deriv.mp (bumpIcc_contDiff 0 1 (1 / 4))).1 (L2 q)).hasDerivAt.const_mul ξ₀).comp_hasFDerivAt q L2.hasFDerivAt).smul_const L2
    have hd3 := (((contDiff_infty_iff_deriv.mp (bumpIcc_contDiff (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2))).1 (L3 q)).hasDerivAt.comp_hasFDerivAt q L3.hasFDerivAt).smul_const L3
    have hd4 := (((contDiff_infty_iff_deriv.mp (bumpIcc_contDiff (-r_ϑ) r_ϑ (r_ϑ / 2))).1 (L4 q)).hasDerivAt.comp_hasFDerivAt q L4.hasFDerivAt).smul_const L4
    have hd_all : HasFDerivAt (fun r =>
        (deriv (deltaExt d₀) (L1 r) • L1).prod
          (((ξ₀ * bumpIcc 0 1 (1 / 4) (L2 r)) • L2).prod
           ((bumpIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) (L3 r) • L3).prod
            (bumpIcc (-r_ϑ) r_ϑ (r_ϑ / 2) (L4 r) • L4)))) _ q :=
      hasFDerivAt_clm_prod hd1 (hasFDerivAt_clm_prod hd2 (hasFDerivAt_clm_prod hd3 hd4))
    rw [hfd_eq, hd_all.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hMψ.le fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hMψ.le (norm_nonneg v)) fun w => ?_
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · change |(deriv (deriv (deltaExt d₀)) q.1.1 * v.1.1) * w.1.1| ≤ Mψ * ‖v‖ * ‖w‖
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hdδ2 ((norm_fst_le v.1).trans (norm_fst_le v)) (abs_nonneg _) hMψ.le)
        ((norm_fst_le w.1).trans (norm_fst_le w)) (abs_nonneg _) (mul_nonneg hMψ.le (norm_nonneg v))
    · change |((ξ₀ * deriv (bumpIcc 0 1 (1 / 4)) q.1.2.1) * v.1.2.1) * w.1.2.1| ≤ Mψ * ‖v‖ * ‖w‖
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hdE2 ((norm_fst_le v.1.2).trans ((norm_snd_le v.1).trans (norm_fst_le v))) (abs_nonneg _) hMψ.le)
        ((norm_fst_le w.1.2).trans ((norm_snd_le w.1).trans (norm_fst_le w))) (abs_nonneg _) (mul_nonneg hMψ.le (norm_nonneg v))
    · change |(deriv (bumpIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2)) q.1.2.2 * v.1.2.2) * w.1.2.2| ≤ Mψ * ‖v‖ * ‖w‖
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hdu2 ((norm_snd_le v.1.2).trans ((norm_snd_le v.1).trans (norm_fst_le v))) (abs_nonneg _) hMψ.le)
        ((norm_snd_le w.1.2).trans ((norm_snd_le w.1).trans (norm_fst_le w))) (abs_nonneg _) (mul_nonneg hMψ.le (norm_nonneg v))
    · change |(deriv (bumpIcc (-r_ϑ) r_ϑ (r_ϑ / 2)) q.2 * v.2) * w.2| ≤ Mψ * ‖v‖ * ‖w‖
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hdθ2 (norm_snd_le v) (abs_nonneg _) hMψ.le)
        (norm_snd_le w) (abs_nonneg _) (mul_nonneg hMψ.le (norm_nonneg v))
  have hΨ1 : ∀ q, ‖fderiv ℝ Ψ q‖ ≤ Mψ := fun q => by
    have hhd : HasFDerivAt Ψ ((0 : Three × ℝ →L[ℝ] Λ).prod (fderiv ℝ ψ q)) q :=
      (hasFDerivAt_const μ q).prodMk (hψ_cd.differentiable (by norm_num) q).hasFDerivAt
    rw [hhd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hMψ.le fun v => max_le ?_ ?_
    · change ‖(0 : Λ)‖ ≤ Mψ * ‖v‖; rw [norm_zero]; exact mul_nonneg hMψ.le (norm_nonneg v)
    · change ‖fderiv ℝ ψ q v‖ ≤ Mψ * ‖v‖
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hψ1 q) (norm_nonneg v))
  have hΨ2 : ∀ q, ‖fderiv ℝ (fderiv ℝ Ψ) q‖ ≤ Mψ := fun q => by
    have hfd_eq : fderiv ℝ Ψ = fun r => (0 : Three × ℝ →L[ℝ] Λ).prod (fderiv ℝ ψ r) := funext fun r =>
      ((hasFDerivAt_const μ r).prodMk (hψ_cd.differentiable (by norm_num) r).hasFDerivAt).fderiv
    have hhd := hasFDerivAt_clm_prod (hasFDerivAt_const (0 : Three × ℝ →L[ℝ] Λ) q)
      ((hψ_cd.fderiv_right (m := (2 : ℕ)) (by norm_cast)).differentiable (by norm_num) q).hasFDerivAt
    rw [hfd_eq, hhd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hMψ.le fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hMψ.le (norm_nonneg v)) fun w => max_le ?_ ?_
    · change ‖(0 : Λ)‖ ≤ Mψ * ‖v‖ * ‖w‖; rw [norm_zero]; positivity
    · change ‖fderiv ℝ (fderiv ℝ ψ) q v w‖ ≤ Mψ * ‖v‖ * ‖w‖
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hψ2 q) (norm_nonneg v)))
        (norm_nonneg w))
  refine ⟨hcomp_cd, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · have h0 : ‖F_u (Ψ q)‖ ≤ MF :=
      (hM0 (Ψ q) (hψ_mem q)).trans ((le_max_left _ _).trans (le_max_left _ _))
    calc |F μ (ψ q)| ≤ MF := by simpa [F_u, Ψ, Real.norm_eq_abs] using h0
      _ ≤ MF * (Mψ ^ 2 + Mψ + 1) := by nlinarith only [hMF, hMψ, sq_nonneg Mψ]
  · have h1 : ‖fderiv ℝ F_u (Ψ q)‖ ≤ MF :=
      (hM1 (Ψ q) (hψ_mem q)).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hc := (((hF_cd.contDiffAt (hU_open.mem_nhds (hK_sub (hψ_mem q)))).differentiableAt
      (by norm_num)).hasFDerivAt.comp q (hΨ_cd.differentiable (by norm_num) q).hasFDerivAt).fderiv
    change ‖fderiv ℝ (F_u ∘ Ψ) q‖ ≤ _
    rw [hc]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul h1 (hΨ1 q) (norm_nonneg _) hMF.le).trans (by nlinarith only [hMF, hMψ, sq_nonneg Mψ]))
  · have h1 : ‖fderiv ℝ F_u (Ψ q)‖ ≤ MF :=
      (hM1 (Ψ q) (hψ_mem q)).trans ((le_max_right _ _).trans (le_max_left _ _))
    have h2 : ‖fderiv ℝ (fderiv ℝ F_u) (Ψ q)‖ ≤ MF :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM2 (Ψ q) (hψ_mem q) :
        |‖fderiv ℝ (fderiv ℝ F_u) (Ψ q)‖| ≤ M2)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hfd_eq : fderiv ℝ (fun r => F μ (ψ r)) = fun r =>
        (fderiv ℝ F_u (Ψ r)).comp (fderiv ℝ Ψ r) := funext fun r =>
      (((hF_cd.contDiffAt (hU_open.mem_nhds (hK_sub (hψ_mem r)))).differentiableAt
        (by norm_num)).hasFDerivAt.comp r (hΨ_cd.differentiable (by norm_num) r).hasFDerivAt).fderiv
    rw [hfd_eq]
    have ha := (((hF_cd.contDiffAt (hU_open.mem_nhds (hK_sub (hψ_mem q)))).fderiv_right
      (m := (2 : ℕ)) (by norm_cast)).differentiableAt (by norm_num)).hasFDerivAt.comp q
      (hΨ_cd.differentiable (by norm_num) q).hasFDerivAt
    have hb := ((hΨ_cd.fderiv_right (m := (2 : ℕ)) (by norm_cast)).differentiable (by norm_num) q).hasFDerivAt
    have hcd : fderiv ℝ (fun r => (fderiv ℝ F_u (Ψ r)).comp (fderiv ℝ Ψ r)) q = _ := (ha.clm_comp hb).fderiv
    rw [hcd]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    change |(fderiv ℝ F_u (Ψ q)) ((fderiv ℝ (fderiv ℝ Ψ) q v) w) +
            (fderiv ℝ (fderiv ℝ F_u) (Ψ q) (fderiv ℝ Ψ q v)) (fderiv ℝ Ψ q w)| ≤ _
    have t1 : |(fderiv ℝ F_u (Ψ q)) ((fderiv ℝ (fderiv ℝ Ψ) q v) w)| ≤ MF * Mψ * ‖v‖ * ‖w‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h1
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hΨ2 q) (norm_nonneg v)))
          (norm_nonneg w))) (norm_nonneg _) hMF.le)).trans_eq (by ring)
    have t2 : |(fderiv ℝ (fderiv ℝ F_u) (Ψ q) (fderiv ℝ Ψ q v)) (fderiv ℝ Ψ q w)| ≤ MF * Mψ ^ 2 * ‖v‖ * ‖w‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h2
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hΨ1 q) (norm_nonneg v)))
          (norm_nonneg _) hMF.le))
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hΨ1 q) (norm_nonneg w)))
        (norm_nonneg _) (mul_nonneg hMF.le (mul_nonneg hMψ.le (norm_nonneg v))))).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add t1 t2).trans (by
      have h0 : 0 ≤ MF * ‖v‖ * ‖w‖ := by positivity
      linarith only [h0]))

/-! ### 4. Elementary `C^2` bounds for `logQuot`, `b`, and `(1 - t)⁻¹` -/

private lemma logQuot_sub_one_le {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    |logQuot t - 1| ≤ 2 * |t| := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ 1 - s * t := fun s hs => by
    have : s * t ≤ 1 / 2 := (mul_le_mul_of_nonneg_left ht.2 hs.1).trans
      (mul_le_of_le_one_left (by norm_num) hs.2)
    linarith only [this]
  have hinv_c : ContinuousOn (fun s : ℝ => (1 - s * t)⁻¹) (Icc 0 1) :=
    (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).inv₀
      (fun s hs => by change 1 - s * t ≠ 0; linarith only [h1 s hs])
  have hcont : ContinuousOn (fun s : ℝ => (1 - s * t)⁻¹ - 1) (Icc 0 1) :=
    hinv_c.sub continuousOn_const
  have heq : logQuot t - 1 = ∫ s in (0 : ℝ)..1, ((1 - s * t)⁻¹ - 1) := by
    rw [intervalIntegral.integral_sub (hinv_c.intervalIntegrable_of_Icc zero_le_one)
      (continuous_const.intervalIntegrable 0 1)]
    simp [logQuot]
  rw [heq]
  calc |∫ s in (0 : ℝ)..1, ((1 - s * t)⁻¹ - 1)|
      ≤ ∫ s in (0 : ℝ)..1, |(1 - s * t)⁻¹ - 1| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _s in (0 : ℝ)..1, (2 * |t|) :=
        intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          (hcont.abs.intervalIntegrable_of_Icc zero_le_one)
          (continuous_const.intervalIntegrable 0 1) fun s hs => by
          have hpos : 0 < 1 - s * t := by linarith only [h1 s hs]
          have hfrac : (1 - s * t)⁻¹ - 1 = s * t / (1 - s * t) := by field_simp [hpos.ne']; ring
          rw [hfrac, abs_div, abs_of_pos hpos, abs_mul, abs_of_nonneg hs.1]
          calc s * |t| / (1 - s * t) ≤ 1 * |t| / (1 / 2) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)) (by norm_num) (h1 s hs)
            _ = 2 * |t| := by ring
    _ = 2 * |t| := by simp

private lemma b_sub_one_le {t : ℝ} (ht : |t| ≤ 1) : |b t - 1| ≤ 3 * |t| := by
  have he_int : IntervalIntegrable (fun s : ℝ => Real.exp (s * t)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  have heq : b t - 1 = ∫ s in (0 : ℝ)..1, (Real.exp (s * t) - 1) := by
    rw [intervalIntegral.integral_sub he_int (continuous_const.intervalIntegrable 0 1)]
    simp [b_eq_integral]
  rw [heq]
  calc |∫ s in (0 : ℝ)..1, (Real.exp (s * t) - 1)|
      ≤ ∫ s in (0 : ℝ)..1, |Real.exp (s * t) - 1| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _s in (0 : ℝ)..1, (3 * |t|) :=
        intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          (((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub continuous_const).abs.intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1) fun s hs => by
          have hst : |s * t| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg hs.1]
            exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans (by simpa using ht)
          have hbd := Real.abs_exp_sub_one_le hst
          have : ‖s * t‖ = s * |t| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
          have h2 : 2 * |s * t| ≤ 3 * |t| := by
            rw [abs_mul, abs_of_nonneg hs.1]
            have := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg t)
            linarith only [this, abs_nonneg t]
          calc |Real.exp (s * t) - 1| ≤ 2 * |s * t| := by simpa [Real.norm_eq_abs] using hbd
            _ ≤ 3 * |t| := h2
    _ = 3 * |t| := by simp

private lemma b_le_one_of_nonpos {t : ℝ} (ht : t ≤ 0) : b t ≤ 1 := by
  rw [b_eq_integral]
  calc ∫ s in (0 : ℝ)..1, Real.exp (s * t)
      ≤ ∫ _s in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1) fun s hs =>
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1 ht)
    _ = 1 := by simp

private lemma logQuot_c2_bounds :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      |logQuot t| ≤ M ∧ |deriv logQuot t| ≤ M ∧ |deriv (deriv logQuot) t| ≤ M := by
  have hsub : Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Ioo (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hc0 : ContinuousOn logQuot (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    logQuot_contDiffOn.continuousOn.mono hsub
  have hc1 : ContinuousOn (deriv logQuot) (Icc (-(1 / 2) : ℝ) (1 / 2)) := fun t ht =>
    (((logQuot_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (hsub ht))).fderiv_right
      (m := (1 : ℕ)) (by simp)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hc2 : ContinuousOn (deriv (deriv logQuot)) (Icc (-(1 / 2) : ℝ) (1 / 2)) := fun t ht => by
    have h1 : ContDiffAt ℝ (1 : ℕ) (deriv logQuot) t :=
      ((logQuot_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (hsub ht))).fderiv_right
        (m := (2 : ℕ)) (by simp)).clm_apply contDiffAt_const |>.of_le (by norm_num)
    exact ((h1.fderiv_right (m := (0 : ℕ)) (by norm_num)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hc0
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  refine ⟨max (max M0 M1) (max M2 1), by positivity, fun t ht =>
    ⟨(hM0 t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hM1 t ht).trans ((le_max_right _ _).trans (le_max_left _ _)),
     (hM2 t ht).trans ((le_max_left _ _).trans (le_max_right _ _))⟩⟩

private lemma b_symm_c2_bounds :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc (-(1 : ℝ)) 1,
      |b t| ≤ M ∧ |deriv b t| ≤ M ∧ |deriv (deriv b) t| ≤ M := by
  have hb1 : Continuous b := b_contDiff.continuous
  have hb2 : Continuous (deriv b) := (contDiff_infty_iff_deriv.mp b_contDiff).2.continuous
  have hb3 : Continuous (deriv (deriv b)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp b_contDiff).2).2.continuous
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -(1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hb1.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := -(1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hb2.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -(1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hb3.continuousOn
  refine ⟨max (max M0 M1) (max M2 1), by positivity, fun t ht =>
    ⟨(hM0 t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hM1 t ht).trans ((le_max_right _ _).trans (le_max_left _ _)),
     (hM2 t ht).trans ((le_max_left _ _).trans (le_max_right _ _))⟩⟩

/-- Global `C^2` bounds for `q ↦ g (h q)` when `g` is `C^2` on an open interval `Ioo (-a) a`
and `h : X → ℝ` maps everywhere into `Icc (-r) r ⊆ Ioo (-a) a`. -/
private lemma c2_comp_on_Icc {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℝ → ℝ} {h : X → ℝ} {a r Cg Ch : ℝ}
    (hr : r < a) (hCg : 0 ≤ Cg) (hCh : 0 ≤ Ch)
    (hg : ContDiffOn ℝ 2 g (Ioo (-a) a)) (hh : ContDiff ℝ 2 h)
    (hh_mem : ∀ x, h x ∈ Icc (-r) r)
    (hg0 : ∀ t ∈ Icc (-r) r, |g t| ≤ Cg)
    (hg1 : ∀ t ∈ Icc (-r) r, |deriv g t| ≤ Cg)
    (hg2 : ∀ t ∈ Icc (-r) r, |deriv (deriv g) t| ≤ Cg)
    (hh1 : ∀ x, ‖fderiv ℝ h x‖ ≤ Ch)
    (hh2 : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ Ch) :
    ContDiff ℝ 2 (fun x => g (h x)) ∧
    (∀ x, |g (h x)| ≤ Cg) ∧
    (∀ x, ‖fderiv ℝ (fun y => g (h y)) x‖ ≤ Cg * Ch) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (fun y => g (h y))) x‖ ≤ Cg * (Ch ^ 2 + Ch)) := by
  have hsub : ∀ x, h x ∈ Ioo (-a) a := fun x =>
    ⟨by linarith only [(hh_mem x).1, hr], by linarith only [(hh_mem x).2, hr]⟩
  have hg_at : ∀ x, ContDiffAt ℝ 2 g (h x) := fun x => hg.contDiffAt (isOpen_Ioo.mem_nhds (hsub x))
  have hcomp_cd : ContDiff ℝ 2 (fun x => g (h x)) :=
    contDiff_iff_contDiffAt.mpr fun x => (hg_at x).comp x hh.contDiffAt
  have hdg : ∀ x, DifferentiableAt ℝ g (h x) := fun x => (hg_at x).differentiableAt (by norm_num)
  have hdg' : ∀ x, DifferentiableAt ℝ (deriv g) (h x) := fun x => by
    have h1 := ((hg_at x).fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (h x) h1).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by change deriv g y = fderiv ℝ g y 1; rfl)
  have hdh : ∀ x, DifferentiableAt ℝ h x := fun x => hh.differentiable (by norm_num) x
  have hdh' : ∀ x, DifferentiableAt ℝ (fderiv ℝ h) x := fun x =>
    (hh.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) x
  have hfd1 : ∀ x, fderiv ℝ (fun y => g (h y)) x = deriv g (h x) • fderiv ℝ h x := fun x =>
    ((hdg x).hasDerivAt.comp_hasFDerivAt x (hdh x).hasFDerivAt).fderiv
  refine ⟨hcomp_cd, fun x => hg0 _ (hh_mem x), fun x => ?_, fun x => ?_⟩
  · rw [hfd1 x]
    exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCg hCh) fun v => by
      change |deriv g (h x) * fderiv ℝ h x v| ≤ Cg * Ch * ‖v‖
      rw [abs_mul]
      exact (mul_le_mul (hg1 _ (hh_mem x)) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hh1 x) (norm_nonneg v))) (abs_nonneg _) hCg).trans_eq (by ring)
  · rw [show fderiv ℝ (fun y => g (h y)) = fun y => deriv g (h y) • fderiv ℝ h y from funext hfd1]
    have hd_a := (hdg' x).hasDerivAt.comp_hasFDerivAt x (hdh x).hasFDerivAt
    have hd_s : fderiv ℝ (fun y => deriv g (h y) • fderiv ℝ h y) x =
        deriv g (h x) • fderiv ℝ (fderiv ℝ h) x +
          (deriv (deriv g) (h x) • fderiv ℝ h x).smulRight (fderiv ℝ h x) :=
      (hd_a.smul (hdh' x).hasFDerivAt).fderiv
    rw [hd_s]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCg (by positivity)) fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    change |deriv g (h x) * (fderiv ℝ (fderiv ℝ h) x v w) +
            (deriv (deriv g) (h x) * fderiv ℝ h x v) * fderiv ℝ h x w| ≤ _
    have t1 : |deriv g (h x) * (fderiv ℝ (fderiv ℝ h) x v w)| ≤ Cg * Ch * ‖v‖ * ‖w‖ := by
      rw [abs_mul]
      exact (mul_le_mul (hg1 _ (hh_mem x)) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hh2 x) (norm_nonneg v))) (norm_nonneg w)))
        (abs_nonneg _) hCg).trans_eq (by ring)
    have t2 : |(deriv (deriv g) (h x) * fderiv ℝ h x v) * fderiv ℝ h x w| ≤ Cg * Ch ^ 2 * ‖v‖ * ‖w‖ := by
      rw [abs_mul, abs_mul]
      have h1 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hh1 x) (norm_nonneg v))
      have h2 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hh1 x) (norm_nonneg w))
      exact (mul_le_mul (mul_le_mul (hg2 _ (hh_mem x)) h1 (abs_nonneg _) hCg) h2 (abs_nonneg _)
        (mul_nonneg hCg (mul_nonneg hCh (norm_nonneg v)))).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add t1 t2).trans_eq (by ring))

private lemma c2_add_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {Cf Cg : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf0 : ∀ x, |f x| ≤ Cf) (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ Cf)
    (hf2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ Cf)
    (hg0 : ∀ x, |g x| ≤ Cg) (hg1 : ∀ x, ‖fderiv ℝ g x‖ ≤ Cg)
    (hg2 : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ Cg) :
    ContDiff ℝ 2 (fun x => f x + g x) ∧
    (∀ x, |f x + g x| ≤ Cf + Cg) ∧
    (∀ x, ‖fderiv ℝ (fun y => f y + g y) x‖ ≤ Cf + Cg) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (fun y => f y + g y)) x‖ ≤ Cf + Cg) := by
  have h1 : ∀ x, fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x := fun x =>
    ((hf.differentiable (by norm_num) x).hasFDerivAt.add (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv
  refine ⟨hf.add hg, fun x => (abs_add_le _ _).trans (add_le_add (hf0 x) (hg0 x)), fun x => ?_, fun x => ?_⟩
  · rw [h1 x]; exact (norm_add_le _ _).trans (add_le_add (hf1 x) (hg1 x))
  · rw [show fderiv ℝ (fun y => f y + g y) = fun y => fderiv ℝ f y + fderiv ℝ g y from funext h1]
    have h2 := (((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt.add
      ((hg.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt).fderiv
    have h2' : fderiv ℝ (fun y => fderiv ℝ f y + fderiv ℝ g y) x =
        fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := h2
    rw [h2']; exact (norm_add_le (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x)).trans
      (add_le_add (hf2 x) (hg2 x))

private lemma c2_const_mul_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : ℝ} {f : X → ℝ} {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hf : ContDiff ℝ 2 f)
    (hf0 : ∀ x, |f x| ≤ Cf) (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ Cf)
    (hf2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ Cf) :
    ContDiff ℝ 2 (fun x => c * f x) ∧
    (∀ x, |c * f x| ≤ |c| * Cf) ∧
    (∀ x, ‖fderiv ℝ (fun y => c * f y) x‖ ≤ |c| * Cf) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (fun y => c * f y)) x‖ ≤ |c| * Cf) := by
  have h1 : ∀ x, fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x := fun x =>
    ((hf.differentiable (by norm_num) x).hasFDerivAt.const_mul c).fderiv
  refine ⟨contDiff_const.mul hf, fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf0 x) (abs_nonneg c),
    fun x => ?_, fun x => ?_⟩
  · rw [h1 x]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      change |c * fderiv ℝ f x v| ≤ |c| * Cf * ‖v‖
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hf1 x) (norm_nonneg v))) (abs_nonneg c)
  · rw [show fderiv ℝ (fun y => c * f y) = fun y => c • fderiv ℝ f y from funext h1]
    have h2 : fderiv ℝ (fun y => c • fderiv ℝ f y) x = c • fderiv ℝ (fderiv ℝ f) x :=
      (((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt.const_smul c).fderiv
    rw [h2]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
        change |c * (fderiv ℝ (fderiv ℝ f) x v w)| ≤ |c| * Cf * ‖v‖ * ‖w‖
        rw [abs_mul]
        have hb : |fderiv ℝ (fderiv ℝ f) x v w| ≤ Cf * ‖v‖ * ‖w‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hf2 x) (norm_nonneg v))) (norm_nonneg w))
        exact (mul_le_mul_of_nonneg_left hb (abs_nonneg c)).trans_eq (by ring)

private lemma c2_inv_one_sub_bounds :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      |(1 - t)⁻¹| ≤ M ∧ |deriv (fun s : ℝ => (1 - s)⁻¹) t| ≤ M ∧
      |deriv (deriv (fun s : ℝ => (1 - s)⁻¹)) t| ≤ M := by
  have hd1 : ∀ t, t ∈ Ioo (-1 : ℝ) 1 → HasDerivAt (fun s : ℝ => (1 - s)⁻¹) ((1 - t) ^ 2)⁻¹ t := fun t ht => by
    have hpos : 1 - t ≠ 0 := by linarith only [ht.2]
    have hsub_d : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    exact (hsub_d.inv hpos).congr_deriv (by field_simp [hpos])
  have hd2 : ∀ t, t ∈ Ioo (-1 : ℝ) 1 → HasDerivAt (deriv (fun s : ℝ => (1 - s)⁻¹)) (2 * ((1 - t) ^ 3)⁻¹) t :=
    fun t ht => by
      have hev : deriv (fun s : ℝ => (1 - s)⁻¹) =ᶠ[𝓝 t] fun s => ((1 - s) ^ 2)⁻¹ :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => (hd1 s hs).deriv
      have hpos : 1 - t ≠ 0 := by linarith only [ht.2]
      have hsq : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 hpos
      have hsub_d : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have hd : HasDerivAt (fun s : ℝ => ((1 - s) ^ 2)⁻¹) (2 * ((1 - t) ^ 3)⁻¹) t :=
        ((hsub_d.pow 2).inv hsq).congr_deriv (by dsimp only [Pi.pow_apply]; field_simp [hpos]; ring)
      exact hd.congr_of_eventuallyEq hev
  refine ⟨16, by norm_num, fun t ht => ?_⟩
  have hmem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hlb : 1 / 2 ≤ 1 - t := by linarith only [ht.2]
  have hpos : 0 < 1 - t := by linarith only [hlb]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos (inv_pos.mpr hpos)]
    have : (1 - t)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := (inv_le_inv₀ hpos (by norm_num)).mpr hlb
    norm_num at this; linarith only [this]
  · rw [(hd1 t hmem).deriv, abs_of_pos (inv_pos.mpr (pow_pos hpos 2))]
    have : ((1 - t) ^ 2)⁻¹ ≤ ((1 / 2 : ℝ) ^ 2)⁻¹ :=
      (inv_le_inv₀ (pow_pos hpos 2) (by norm_num)).mpr (by nlinarith only [hlb])
    norm_num at this; linarith only [this]
  · rw [(hd2 t hmem).deriv, abs_of_pos (by positivity)]
    have : ((1 - t) ^ 3)⁻¹ ≤ ((1 / 2 : ℝ) ^ 3)⁻¹ :=
      (inv_le_inv₀ (pow_pos hpos 3) (by norm_num)).mpr (by nlinarith only [hlb, sq_nonneg (1 - t)])
    norm_num at this; linarith only [this]

private lemma c2_inv_one_sub_cd : ContDiffOn ℝ 2 (fun t : ℝ => (1 - t)⁻¹) (Ioo (-1 : ℝ) 1) :=
  fun t ht => (contDiffAt_const.sub contDiffAt_id |>.inv (by change 1 - t ≠ 0; linarith only [ht.2])).contDiffWithinAt

/-! ### 5. Unified Hadamard decomposition of `(pIn, gIn, qInS)` in `d` -/

private lemma inward_hadamard_decomp (I : A.HeightInverseData) (pos : Bool) :
    ∃ (δ_0 d_max r_u r_ϑ : ℝ)
      (F_p F_g F_q F_Prem F_Grem F_Qrem : Λ → Four → ℝ),
      0 < δ_0 ∧ 2 * δ_0 ≤ I.δ_inv ∧ 0 < d_max ∧ 0 < r_u ∧ 0 < r_ϑ ∧
      let U_all := ball μ₀ (2 * δ_0) ×ˢ
        (Ioo (-2 * d_max) (2 * d_max) ×ˢ (Ioo (-1 : ℝ) 2 ×ˢ
          (Ioo (A.u0 μ₀ - 2 * r_u) (A.u0 μ₀ + 2 * r_u) ×ˢ Ioo (-2 * r_ϑ) (2 * r_ϑ))))
      ContDiffOn ℝ 3 (fun p : Λ × Four => F_p p.1 p.2) U_all ∧
      ContDiffOn ℝ 3 (fun p : Λ × Four => F_g p.1 p.2) U_all ∧
      ContDiffOn ℝ 3 (fun p : Λ × Four => F_q p.1 p.2) U_all ∧
      ContDiffOn ℝ 3 (fun p : Λ × Four => F_Prem p.1 p.2) U_all ∧
      ContDiffOn ℝ 3 (fun p : Λ × Four => F_Grem p.1 p.2) U_all ∧
      ContDiffOn ℝ 3 (fun p : Λ × Four => F_Qrem p.1 p.2) U_all ∧
      (∀ μ ∈ ball μ₀ δ_0, |A.u0 μ - A.u0 μ₀| ≤ r_u / 4) ∧
      (∀ μ ∈ ball μ₀ δ_0, ∀ u ∈ Icc (A.u0 μ - 2 * r_u) (A.u0 μ + 2 * r_u),
        ∀ ϑ ∈ Icc (-2 * r_ϑ) (2 * r_ϑ),
          A.k_loc μ₀ / 2 ≤ A.m0 μ u + ϑ ∧ A.m0 μ u + ϑ ≤ 2 * A.k_loc μ₀) ∧
      (∀ μ ∈ ball μ₀ δ_0, ∀ u ∈ Icc (A.u0 μ - 2 * r_u) (A.u0 μ + 2 * r_u),
        ∀ ϑ ∈ Icc (-2 * r_ϑ) (2 * r_ϑ),
          |e (A.a μ)| ≤ |e (A.a μ₀)| + 1 ∧ |A.u0 μ| ≤ |A.u0 μ₀| + 1 ∧
          |v (A.a μ)| ≤ |v (A.a μ₀)| + 1) ∧
      (∀ p ∈ U_all,
        let d := p.2.1; let ξ_e := p.2.2.1; let u := p.2.2.2.1; let ϑ := p.2.2.2.2
        let w : Three := (sideSgn pos * d, sideSgn pos * d * u, A.m0 p.1 u + ϑ)
        let ε := d ^ 2 * ξ_e
        w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h ∧
        ε ∈ Ioo (-I.ε_inv) I.ε_inv ∧
        (p.1, ε, w) ∈ A.heightDom ∧
        F_p p.1 p.2 = (if pos then I.pInv else A.pFwd) p.1 ε w ∧
        F_g p.1 p.2 = (if pos then I.gInv else A.gFwd) p.1 ε w ∧
        F_q p.1 p.2 = (if pos then -I.qInv p.1 ε w else A.qFwd p.1 ε w) ∧
        F_p p.1 p.2 = (A.m0 p.1 u + ϑ) + d * F_Prem p.1 p.2 ∧
        F_g p.1 p.2 = v (A.a p.1) + d * F_Grem p.1 p.2 ∧
        F_q p.1 p.2 = -d * ϑ + d ^ 2 * F_Qrem p.1 p.2) := by
  have hμ0 : μ₀ ∈ ball μ₀ I.δ_inv := mem_ball_self I.hδ_inv
  have hμ0a : μ₀ ∈ ball μ₀ A.δ_a := mem_ball_self A.hδ_a
  have hk0 : 0 < A.k_loc μ₀ := A.k_pos μ₀ hμ0a
  -- Find a small open box in `(μ, ε, w)` contained in `heightDom` and `ball μ₀ I.δ_inv × Ioo × ball`.
  have hmem0 : (μ₀, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)) ∈ A.heightDom := by
    refine ⟨hμ0a, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, ?_⟩
    rw [show fromHeight (A.a μ₀) 0 (0, 0, A.k_loc μ₀) = (0 : Three) by simp [fromHeight]]
    exact mem_ball_self A.hr_box
  obtain ⟨r_hd, hr_hd, hhd_sub⟩ := Metric.isOpen_iff.mp A.isOpen_heightDom _ hmem0
  -- Continuity of `k_loc, e, v, u0` at `μ₀`
  have hk_c := A.k_cont.continuousAt (isOpen_ball.mem_nhds hμ0a)
  have he_c := A.e_cont.continuousAt (isOpen_ball.mem_nhds hμ0a)
  have hv_c := A.v_cont.continuousAt (isOpen_ball.mem_nhds hμ0a)
  have hu0_c := A.u0_cont.continuousAt (isOpen_ball.mem_nhds hμ0a)
  -- Pick `r_u` and `r_ϑ` first so `m0` stays in `[k₀/2, 2 k₀]` and `|m0 - k₀| < r_small/2`
  let r_small := min (min I.r_h (r_hd / 2)) (A.k_loc μ₀ / 2)
  have hr_small : 0 < r_small := lt_min (lt_min I.hr_h (half_pos hr_hd)) (half_pos hk0)
  let e_bd := |e (A.a μ₀)| + 1
  have he_bd : 0 < e_bd := by positivity
  let r_u := min (r_small / (16 * e_bd)) 1
  let r_ϑ := min (r_small / 8) 1
  have hr_u : 0 < r_u := lt_min (div_pos hr_small (by positivity)) zero_lt_one
  have hr_ϑ : 0 < r_ϑ := lt_min (div_pos hr_small (by norm_num)) zero_lt_one
  -- Pick `δ_0` from continuity of `k_loc, e, v, u0`
  have hev_μ : ∀ᶠ μ in 𝓝 μ₀,
      |A.k_loc μ - A.k_loc μ₀| < r_small / 4 ∧
      |e (A.a μ) - e (A.a μ₀)| < 1 ∧
      |v (A.a μ) - v (A.a μ₀)| < 1 ∧
      |A.u0 μ - A.u0 μ₀| < min (r_u / 4) 1 := by
    filter_upwards [
      Metric.tendsto_nhds.mp hk_c (r_small / 4) (by positivity),
      Metric.tendsto_nhds.mp he_c 1 zero_lt_one,
      Metric.tendsto_nhds.mp hv_c 1 zero_lt_one,
      Metric.tendsto_nhds.mp hu0_c (min (r_u / 4) 1) (lt_min (by positivity) zero_lt_one)] with μ h1 h2 h3 h4
    exact ⟨by simpa [Real.dist_eq] using h1, by simpa [Real.dist_eq] using h2,
           by simpa [Real.dist_eq] using h3, by simpa [Real.dist_eq] using h4⟩
  obtain ⟨δ_c, hδ_c, hδ_c_spec⟩ := Metric.eventually_nhds_iff.mp hev_μ
  let δ_0 := min (min (I.δ_inv / 2) (r_hd / 4)) (δ_c / 2)
  have hδ_0 : 0 < δ_0 := lt_min (lt_min (half_pos I.hδ_inv) (by positivity)) (half_pos hδ_c)
  have h2δ_inv : 2 * δ_0 ≤ I.δ_inv := by
    have := (min_le_left (min (I.δ_inv / 2) (r_hd / 4)) (δ_c / 2)).trans (min_le_left _ _)
    linarith only [this]
  have h2δ_c : 2 * δ_0 ≤ δ_c := by
    have := min_le_right (min (I.δ_inv / 2) (r_hd / 4)) (δ_c / 2); linarith only [this]
  have h2δ_hd : 2 * δ_0 < r_hd := by
    have := (min_le_left (min (I.δ_inv / 2) (r_hd / 4)) (δ_c / 2)).trans (min_le_right _ _)
    linarith only [this, hr_hd]
  -- Pick `d_max` so `2 * d_max` bounds `|w.1|, |w.2.1|` and `ε = d^2 * ξ_e` stays inside `Ioo`
  let u_bd := |A.u0 μ₀| + 3 * r_u + 1
  have hu_bd : 1 ≤ u_bd := by linarith only [abs_nonneg (A.u0 μ₀), hr_u]
  let ε_lim := min I.ε_inv (r_hd / 2)
  have hε_lim : 0 < ε_lim := lt_min I.hε_inv (half_pos hr_hd)
  let d_max := min (min (r_small / (8 * u_bd)) (Real.sqrt (ε_lim / 16))) 1
  have hd_max : 0 < d_max :=
    lt_min (lt_min (div_pos hr_small (by positivity)) (Real.sqrt_pos.mpr (by positivity))) zero_lt_one
  -- Helper bounds on `U_all`
  let U_all : Set (Λ × Four) :=
    ball μ₀ (2 * δ_0) ×ˢ
      (Ioo (-2 * d_max) (2 * d_max) ×ˢ (Ioo (-1 : ℝ) 2 ×ˢ
        (Ioo (A.u0 μ₀ - 2 * r_u) (A.u0 μ₀ + 2 * r_u) ×ˢ Ioo (-2 * r_ϑ) (2 * r_ϑ))))
  let Base3 := Λ × ℝ × ℝ × ℝ
  let U_base : Set Base3 :=
    ball μ₀ (2 * δ_0) ×ˢ (Ioo (-1 : ℝ) 2 ×ˢ
      (Ioo (A.u0 μ₀ - 2 * r_u) (A.u0 μ₀ + 2 * r_u) ×ˢ Ioo (-2 * r_ϑ) (2 * r_ϑ)))
  have hUb_open : IsOpen U_base := isOpen_ball.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
  let pack : Base3 × ℝ → Λ × Four := fun q => (q.1.1, (q.2, q.1.2.1, q.1.2.2.1, q.1.2.2.2))
  let unpack : Λ × Four → Base3 × ℝ := fun p => ((p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2), p.2.1)
  have hpack_cd : ContDiff ℝ ∞ pack :=
    contDiff_fst.fst.prodMk (contDiff_snd.prodMk
      (contDiff_fst.snd.fst.prodMk (contDiff_fst.snd.snd.fst.prodMk contDiff_fst.snd.snd.snd)))
  have hunpack_cd : ContDiff ℝ ∞ unpack :=
    (contDiff_fst.prodMk (contDiff_snd.snd.fst.prodMk
      (contDiff_snd.snd.snd.fst.prodMk contDiff_snd.snd.snd.snd))).prodMk contDiff_snd.fst
  have hmem_geom : ∀ p ∈ U_all,
      let d := p.2.1; let ξ_e := p.2.2.1; let u := p.2.2.2.1; let ϑ := p.2.2.2.2
      let w : Three := (sideSgn pos * d, sideSgn pos * d * u, A.m0 p.1 u + ϑ)
      let ε := d ^ 2 * ξ_e
      w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h ∧
      ε ∈ Ioo (-I.ε_inv) I.ε_inv ∧
      (p.1, ε, w) ∈ A.heightDom := fun p hp => by
    have hμ_c : dist p.1 μ₀ < δ_c := (mem_ball.mp hp.1).trans_le h2δ_c
    obtain ⟨hk_d, he_d, _, hu_d⟩ := hδ_c_spec hμ_c
    have hμ_a : p.1 ∈ ball μ₀ A.δ_a :=
      ball_subset_ball (h2δ_inv.trans I.hδ_le) hp.1
    have hd_abs : |p.2.1| < 2 * d_max := abs_lt.mpr ⟨by linarith only [hp.2.1.1], hp.2.1.2⟩
    have hξ_abs : |p.2.2.1| < 2 := abs_lt.mpr ⟨by linarith only [hp.2.2.1.1], hp.2.2.1.2⟩
    have hu_abs : |p.2.2.2.1 - A.u0 μ₀| < 2 * r_u :=
      abs_lt.mpr ⟨by linarith only [hp.2.2.2.1.1], by linarith only [hp.2.2.2.1.2]⟩
    have hθ_abs : |p.2.2.2.2| < 2 * r_ϑ := abs_lt.mpr ⟨by linarith only [hp.2.2.2.2.1], hp.2.2.2.2.2⟩
    have he_le : |e (A.a p.1)| ≤ e_bd := by
      have := abs_sub_abs_le_abs_sub (e (A.a p.1)) (e (A.a μ₀))
      dsimp only [e_bd]; linarith only [this, he_d]
    have hu_u0 : |p.2.2.2.1 - A.u0 p.1| ≤ 3 * r_u := by
      have := abs_add_le (p.2.2.2.1 - A.u0 μ₀) (A.u0 μ₀ - A.u0 p.1)
      rw [sub_add_sub_cancel, abs_sub_comm (A.u0 μ₀) (A.u0 p.1)] at this
      have hmin : |A.u0 p.1 - A.u0 μ₀| < r_u / 4 := hu_d.trans_le (min_le_left _ _)
      linarith only [this, hu_abs, hmin, hr_u]
    have hu_norm : |p.2.2.2.1| ≤ u_bd := by
      have := abs_add_le (p.2.2.2.1 - A.u0 μ₀) (A.u0 μ₀)
      rw [sub_add_cancel] at this
      dsimp only [u_bd]; linarith only [this, hu_abs, hr_u]
    have hm_diff : |A.m0 p.1 p.2.2.2.1 + p.2.2.2.2 - A.k_loc μ₀| < r_small := by
      have hsp : A.m0 p.1 p.2.2.2.1 + p.2.2.2.2 - A.k_loc μ₀ =
          (A.k_loc p.1 - A.k_loc μ₀) + (-e (A.a p.1) * (p.2.2.2.1 - A.u0 p.1)) + p.2.2.2.2 := by
        dsimp only [m0]; ring
      rw [hsp]
      have t2 : |-e (A.a p.1) * (p.2.2.2.1 - A.u0 p.1)| ≤ 3 * e_bd * r_u := by
        rw [abs_mul, abs_neg]
        exact (mul_le_mul he_le hu_u0 (abs_nonneg _) he_bd.le).trans_eq (by ring)
      have hru_le : 3 * e_bd * r_u ≤ 3 * r_small / 16 := by
        have h1 : r_u ≤ r_small / (16 * e_bd) := min_le_left _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * e_bd)
        have h3 : 3 * e_bd * (r_small / (16 * e_bd)) = 3 * r_small / 16 := by field_simp [he_bd.ne']
        linarith only [h2, h3]
      have hrθ_le : 2 * r_ϑ ≤ r_small / 4 := by
        have := min_le_left (r_small / 8) 1; linarith only [this]
      calc _ ≤ |A.k_loc p.1 - A.k_loc μ₀| + |-e (A.a p.1) * (p.2.2.2.1 - A.u0 p.1)| + |p.2.2.2.2| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ < r_small / 4 + 3 * r_small / 16 + r_small / 4 := by linarith only [hk_d, t2, hru_le, hθ_abs, hrθ_le]
        _ < r_small := by linarith only [hr_small]
    have hd_u : 2 * d_max * u_bd ≤ r_small / 4 := by
      have h1 : d_max ≤ r_small / (8 * u_bd) := (min_le_left _ _).trans (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * u_bd)
      have hu_ne : u_bd ≠ 0 := by linarith only [hu_bd]
      have h3 : 2 * u_bd * (r_small / (8 * u_bd)) = r_small / 4 := by field_simp [hu_ne]; ring
      linarith only [h2, h3]
    have hw_dist : dist (sideSgn pos * p.2.1, sideSgn pos * p.2.1 * p.2.2.2.1, A.m0 p.1 p.2.2.2.1 + p.2.2.2.2)
        ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) < r_small := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      refine max_lt ?_ (max_lt ?_ hm_diff)
      · rw [abs_mul, abs_sideSgn, one_mul]
        calc |p.2.1| < 2 * d_max := hd_abs
          _ ≤ 2 * d_max * u_bd := by nlinarith only [hd_max, hu_bd]
          _ ≤ r_small / 4 := hd_u
          _ < r_small := by linarith only [hr_small]
      · rw [abs_mul, abs_mul, abs_sideSgn, one_mul]
        calc |p.2.1| * |p.2.2.2.1| ≤ (2 * d_max) * u_bd :=
              mul_le_mul hd_abs.le hu_norm (abs_nonneg _) (by positivity)
          _ ≤ r_small / 4 := hd_u
          _ < r_small := by linarith only [hr_small]
    have hε_abs : |p.2.1 ^ 2 * p.2.2.1| < ε_lim := by
      have hd_sq : d_max ^ 2 ≤ ε_lim / 16 := by
        have h1 : d_max ≤ Real.sqrt (ε_lim / 16) := (min_le_left _ _).trans (min_le_right _ _)
        calc d_max ^ 2 ≤ (Real.sqrt (ε_lim / 16)) ^ 2 := by nlinarith only [hd_max, h1]
          _ = ε_lim / 16 := Real.sq_sqrt (by positivity)
      rw [abs_mul, abs_pow]
      calc |p.2.1| ^ 2 * |p.2.2.1| ≤ (2 * d_max) ^ 2 * 2 :=
            mul_le_mul (by nlinarith only [hd_abs, abs_nonneg p.2.1]) hξ_abs.le (abs_nonneg _) (by positivity)
        _ = 8 * d_max ^ 2 := by ring
        _ ≤ ε_lim / 2 := by linarith only [hd_sq]
        _ < ε_lim := half_lt_self hε_lim
    refine ⟨mem_ball.mpr (hw_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      abs_lt.mp (hε_abs.trans_le (min_le_left _ _)), hhd_sub ?_⟩
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt ((mem_ball.mp hp.1).trans h2δ_hd)
      (max_lt ((hε_abs.trans_le (min_le_right _ _)).trans (half_lt_self hr_hd))
        ((hw_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))).trans (half_lt_self hr_hd)))
  -- Regularity of `A.m0` on `ball μ₀ (2 * δ_0) × univ`
  have h2δ_a : 2 * δ_0 ≤ A.δ_a := h2δ_inv.trans I.hδ_le
  have hm0_cd : ContDiffOn ℝ (5 : ℕ) (fun q : Λ × ℝ => A.m0 q.1 q.2) (ball μ₀ (2 * δ_0) ×ˢ univ) :=
    A.m0_cd.mono (prod_mono (ball_subset_ball h2δ_a) subset_rfl)
  -- Define `F_p, F_g, F_q` on `Λ → Four → ℝ`
  let mapArg : Λ × Four → Λ × ℝ × Three := fun p =>
    (p.1, p.2.1 ^ 2 * p.2.2.1,
      (sideSgn pos * p.2.1, sideSgn pos * p.2.1 * p.2.2.2.1, A.m0 p.1 p.2.2.2.1 + p.2.2.2.2))
  let F_p : Λ → Four → ℝ := fun μ x => (if pos then I.pInv else A.pFwd) μ (mapArg (μ, x)).2.1 (mapArg (μ, x)).2.2
  let F_g : Λ → Four → ℝ := fun μ x => (if pos then I.gInv else A.gFwd) μ (mapArg (μ, x)).2.1 (mapArg (μ, x)).2.2
  let F_q : Λ → Four → ℝ := fun μ x =>
    if pos then -I.qInv μ (mapArg (μ, x)).2.1 (mapArg (μ, x)).2.2
    else A.qFwd μ (mapArg (μ, x)).2.1 (mapArg (μ, x)).2.2
  have hU_open : IsOpen U_all := isOpen_ball.prod (isOpen_Ioo.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)))
  have hmap_cd : ContDiffOn ℝ (5 : ℕ) mapArg U_all := fun p hp => by
    have hm := (hm0_cd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hp.1, mem_univ _⟩)).comp p
      (contDiffAt_fst.prodMk contDiffAt_snd.snd.snd.fst)
    exact (contDiffAt_fst.prodMk
      (((contDiffAt_snd.fst.pow 2).mul contDiffAt_snd.snd.fst).prodMk
        ((contDiffAt_const.mul contDiffAt_snd.fst).prodMk
          (((contDiffAt_const.mul contDiffAt_snd.fst).mul contDiffAt_snd.snd.snd.fst).prodMk
            (hm.add contDiffAt_snd.snd.snd.snd))))).contDiffWithinAt
  have hFp_cd4 : ContDiffOn ℝ (4 : ℕ) (fun p : Λ × Four => F_p p.1 p.2) U_all := fun p hp => by
    have hm : ContDiffAt ℝ (4 : ℕ) mapArg p :=
      (hmap_cd.contDiffAt (hU_open.mem_nhds hp)).of_le (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))
    obtain ⟨hw, hε, hhd⟩ := hmem_geom p hp
    cases pos
    · exact (((A.pFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hhd)).of_le
        (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).comp p hm).contDiffWithinAt
    · exact (((I.pInv_cd.contDiffAt ((isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)).mem_nhds
        (show mapArg p ∈ _ from ⟨ball_subset_ball h2δ_inv hp.1, hε, hw⟩))).of_le
        (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))).comp p hm).contDiffWithinAt
  have hFg_cd4 : ContDiffOn ℝ (4 : ℕ) (fun p : Λ × Four => F_g p.1 p.2) U_all := fun p hp => by
    have hm : ContDiffAt ℝ (4 : ℕ) mapArg p :=
      (hmap_cd.contDiffAt (hU_open.mem_nhds hp)).of_le (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))
    obtain ⟨hw, hε, hhd⟩ := hmem_geom p hp
    cases pos
    · exact (((A.gFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hhd)).of_le
        (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).comp p hm).contDiffWithinAt
    · exact (((I.gInv_cd.contDiffAt ((isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)).mem_nhds
        (show mapArg p ∈ _ from ⟨ball_subset_ball h2δ_inv hp.1, hε, hw⟩))).of_le
        (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))).comp p hm).contDiffWithinAt
  have hFq_cd5 : ContDiffOn ℝ (5 : ℕ) (fun p : Λ × Four => F_q p.1 p.2) U_all := fun p hp => by
    have hm := hmap_cd.contDiffAt (hU_open.mem_nhds hp)
    obtain ⟨hw, hε, hhd⟩ := hmem_geom p hp
    cases pos
    · exact (((A.qFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hhd)).of_le
        (by norm_cast : ((5 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).comp p hm).contDiffWithinAt
    · exact ((((I.qInv_cd.contDiffAt ((isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)).mem_nhds
        (show mapArg p ∈ _ from ⟨ball_subset_ball h2δ_inv hp.1, hε, hw⟩))).of_le
        (by norm_cast : ((5 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).comp p hm).neg).contDiffWithinAt
  -- Hadamard quotients in `d`
  let F_p_sub : Base3 × ℝ → ℝ := fun q => F_p (pack q).1 (pack q).2 - (A.m0 q.1.1 q.1.2.2.1 + q.1.2.2.2)
  let F_g_sub : Base3 × ℝ → ℝ := fun q => F_g (pack q).1 (pack q).2 - v (A.a q.1.1)
  let F_q_b : Base3 × ℝ → ℝ := fun q => F_q (pack q).1 (pack q).2
  let F_H1_b : Base3 × ℝ → ℝ := hadamardDiv F_q_b
  let F_H1_sub : Base3 × ℝ → ℝ := fun q => F_H1_b q + q.1.2.2.2
  let F_Prem : Λ → Four → ℝ := fun μ x => hadamardDiv F_p_sub (unpack (μ, x))
  let F_Grem : Λ → Four → ℝ := fun μ x => hadamardDiv F_g_sub (unpack (μ, x))
  let F_Qrem : Λ → Four → ℝ := fun μ x => hadamardDiv F_H1_sub (unpack (μ, x))
  have hpack_mem : ∀ q ∈ U_base ×ˢ Ioo (-2 * d_max) (2 * d_max), pack q ∈ U_all := fun q hq =>
    ⟨hq.1.1, hq.2, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2⟩
  have hF_p_sub_cd : ContDiffOn ℝ (4 : ℕ) F_p_sub (U_base ×ˢ Ioo (-2 * d_max) (2 * d_max)) := fun q hq => by
    have h1 := (hFp_cd4.contDiffAt (hU_open.mem_nhds (hpack_mem q hq))).comp q (hpack_cd.of_le (by simp)).contDiffAt
    have h2 := ((hm0_cd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hq.1.1, mem_univ _⟩)).of_le
      (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))).comp q
      (contDiffAt_fst.fst.prodMk contDiffAt_fst.snd.snd.fst)
    exact (h1.sub (h2.add contDiffAt_fst.snd.snd.snd)).contDiffWithinAt
  have hF_g_sub_cd : ContDiffOn ℝ (4 : ℕ) F_g_sub (U_base ×ˢ Ioo (-2 * d_max) (2 * d_max)) := fun q hq => by
    have h1 := (hFg_cd4.contDiffAt (hU_open.mem_nhds (hpack_mem q hq))).comp q (hpack_cd.of_le (by simp)).contDiffAt
    have h2 := ((A.v_cd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball h2δ_a hq.1.1))).of_le
      (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).comp q contDiffAt_fst.fst
    exact (h1.sub h2).contDiffWithinAt
  have hF_q_b_cd : ContDiffOn ℝ (5 : ℕ) F_q_b (U_base ×ˢ Ioo (-2 * d_max) (2 * d_max)) := fun q hq =>
    ((hFq_cd5.contDiffAt (hU_open.mem_nhds (hpack_mem q hq))).comp q (hpack_cd.of_le (by simp)).contDiffAt).contDiffWithinAt
  have hF_q_b_cd' : ContDiffOn ℝ (5 : ℕ) F_q_b (U_base ×ˢ Ioo (-(2 * d_max)) (2 * d_max)) := by
    simpa only [neg_mul] using hF_q_b_cd
  have hF_p_sub_cd' : ContDiffOn ℝ (4 : ℕ) F_p_sub (U_base ×ˢ Ioo (-(2 * d_max)) (2 * d_max)) := by
    simpa only [neg_mul] using hF_p_sub_cd
  have hF_g_sub_cd' : ContDiffOn ℝ (4 : ℕ) F_g_sub (U_base ×ˢ Ioo (-(2 * d_max)) (2 * d_max)) := by
    simpa only [neg_mul] using hF_g_sub_cd
  have hH1_cd : ContDiffOn ℝ (4 : ℕ) F_H1_b (U_base ×ˢ Ioo (-(2 * d_max)) (2 * d_max)) :=
    hadamardDiv_contDiffOn (m := 4) hUb_open (by linarith only [hd_max]) hF_q_b_cd'
  have hH1_sub_cd : ContDiffOn ℝ (4 : ℕ) F_H1_sub (U_base ×ˢ Ioo (-(2 * d_max)) (2 * d_max)) := fun q hq =>
    ((hH1_cd.contDiffAt ((hUb_open.prod isOpen_Ioo).mem_nhds hq)).add contDiffAt_fst.snd.snd.snd).contDiffWithinAt
  have hPrem_b_cd : ContDiffOn ℝ (3 : ℕ) (hadamardDiv F_p_sub) (U_base ×ˢ Ioo (-(2 * d_max)) (2 * d_max)) :=
    hadamardDiv_contDiffOn (m := 3) hUb_open (by linarith only [hd_max]) hF_p_sub_cd'
  have hGrem_b_cd : ContDiffOn ℝ (3 : ℕ) (hadamardDiv F_g_sub) (U_base ×ˢ Ioo (-(2 * d_max)) (2 * d_max)) :=
    hadamardDiv_contDiffOn (m := 3) hUb_open (by linarith only [hd_max]) hF_g_sub_cd'
  have hQrem_b_cd : ContDiffOn ℝ (3 : ℕ) (hadamardDiv F_H1_sub) (U_base ×ˢ Ioo (-(2 * d_max)) (2 * d_max)) :=
    hadamardDiv_contDiffOn (m := 3) hUb_open (by linarith only [hd_max]) hH1_sub_cd
  -- Zero values at `d = 0`
  have hzero_b : ∀ x ∈ U_base, F_p_sub (x, 0) = 0 ∧ F_g_sub (x, 0) = 0 ∧ F_q_b (x, 0) = 0 ∧ F_H1_sub (x, 0) = 0 := by
    intro x hx
    have hq_mem : (x, (0 : ℝ)) ∈ U_base ×ˢ Ioo (-2 * d_max) (2 * d_max) :=
      ⟨hx, by linarith only [hd_max], by linarith only [hd_max]⟩
    have hp_mem : pack (x, 0) ∈ U_all := hpack_mem (x, 0) hq_mem
    obtain ⟨hw, _, _⟩ := hmem_geom (pack (x, 0)) hp_mem
    have hw0 : ((0 : ℝ), (0 : ℝ), A.m0 x.1 x.2.2.1 + x.2.2.2) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h := by
      simpa [pack, mapArg] using hw
    have hμ_inv : x.1 ∈ ball μ₀ I.δ_inv := ball_subset_ball h2δ_inv hx.1
    have hμ_a : x.1 ∈ ball μ₀ A.δ_a := ball_subset_ball h2δ_a hx.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [F_p_sub, F_p, mapArg, pack]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, mul_zero, sub_eq_zero]
      cases pos
      · exact A.pFwd_zero x.1 (A.m0 x.1 x.2.2.1 + x.2.2.2)
      · exact I.pInv_zero x.1 hμ_inv (A.m0 x.1 x.2.2.1 + x.2.2.2) hw0
    · dsimp only [F_g_sub, F_g, mapArg, pack]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, mul_zero, sub_eq_zero]
      cases pos
      · exact A.gFwd_zero x.1 (A.m0 x.1 x.2.2.1 + x.2.2.2)
      · exact I.gInv_zero x.1 hμ_inv (A.m0 x.1 x.2.2.1 + x.2.2.2) hw0
    · dsimp only [F_q_b, F_q, mapArg, pack]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, mul_zero]
      cases pos
      · exact A.qFwd_zero x.1 hμ_a (A.m0 x.1 x.2.2.1 + x.2.2.2)
      · simp [I.qInv_zero x.1 hμ_inv (A.m0 x.1 x.2.2.1 + x.2.2.2) hw0]
    · -- `hadamardDiv F_q_b (x, 0) = fderiv F_q_b (x, 0) (0, 1) = -x.2.2.2`
      have hH1_0 : F_H1_b (x, 0) = -x.2.2.2 := by
        have hdef : F_H1_b (x, 0) = fderiv ℝ F_q_b (x, 0) (0, 1) := by
          simp [F_H1_b, hadamardDiv]
        rw [hdef]
        have hfq_d : HasDerivAt (fun d : ℝ => F_q_b (x, d)) (fderiv ℝ F_q_b (x, 0) (0, 1)) 0 :=
          ((hF_q_b_cd.contDiffAt ((hUb_open.prod isOpen_Ioo).mem_nhds hq_mem)).differentiableAt
            (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
            ((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id' 0))
        let hM : ℝ := A.m0 x.1 x.2.2.1 + x.2.2.2
        have hd_sq : HasDerivAt (fun d : ℝ => d ^ 2 * x.2.1) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const x.2.1
        have hq_comp : HasDerivAt (fun d : ℝ => F_q_b (x, d)) (-x.2.2.2) 0 := by
          cases pos
          · have hd_x : HasDerivAt (fun d : ℝ => sideSgn false * d) (sideSgn false) 0 := by
              simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (sideSgn false)
            have hd_z : HasDerivAt (fun d : ℝ => sideSgn false * d * x.2.2.1) (sideSgn false * x.2.2.1) 0 := by
              simpa using hd_x.mul_const x.2.2.1
            have hd_wpath : HasDerivAt (fun d : ℝ => (sideSgn false * d, sideSgn false * d * x.2.2.1, hM))
                (sideSgn false, sideSgn false * x.2.2.1, 0) 0 :=
              hd_x.prodMk (hd_z.prodMk (hasDerivAt_const (0 : ℝ) hM))
            have hcat := ((A.qFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds (by
              simpa [pack, mapArg] using (hmem_geom (pack (x, 0)) hp_mem).2.2))).comp
              ((0 : ℝ), ((0 : ℝ), (0 : ℝ), hM))
              (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
            let Lq := fderiv ℝ (fun p : ℝ × Three => A.qFwd x.1 p.1 p.2) (0, (0, 0, hM))
            have hcat_at : HasFDerivAt (fun p : ℝ × Three => A.qFwd x.1 p.1 p.2) Lq (0, (0, 0, hM)) := by
              change HasFDerivAt ((fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2) ∘ fun y : ℝ × Three => (x.1, id y)) _ _
              exact hcat.hasFDerivAt
            have hcat_d : HasFDerivAt (fun p : ℝ × Three => A.qFwd x.1 p.1 p.2) Lq
                (0 ^ 2 * x.2.1, (sideSgn false * 0, sideSgn false * 0 * x.2.2.1, hM)) := by
              simpa using hcat_at
            have hcat_0 : HasFDerivAt (fun p : ℝ × Three => A.qFwd x.1 p.1 p.2) Lq
                (0, (sideSgn false * 0, sideSgn false * 0 * x.2.2.1, hM)) := by
              simpa using hcat_at
            have hbase_d := hcat_d.comp_hasDerivAt 0 (hd_sq.prodMk hd_wpath)
            have hd_w : HasDerivAt (fun d : ℝ => A.qFwd x.1 0 (sideSgn false * d, sideSgn false * d * x.2.2.1, hM))
                (((hM - A.aCoef x.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
                  e (A.a x.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
                  (sideSgn false, sideSgn false * x.2.2.1, 0)) 0 := by
              have hpt : HasFDerivAt (fun w : Three => A.qFwd x.1 0 w)
                  ((hM - A.aCoef x.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
                   e (A.a x.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
                  (sideSgn false * 0, sideSgn false * 0 * x.2.2.1, hM) := by
                simpa using A.hasFDerivAt_qFwd_zero hμ_a hM
              exact hpt.comp_hasDerivAt 0 hd_wpath
            have hd_w2 := hcat_0.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hd_wpath)
            have heval : Lq (0, (sideSgn false, sideSgn false * x.2.2.1, 0)) = -x.2.2.2 := by
              rw [hd_w2.unique hd_w]
              change (hM - A.aCoef x.1) * sideSgn false + e (A.a x.1) * (sideSgn false * x.2.2.1) = -x.2.2.2
              dsimp only [hM, sideSgn]; rw [A.m0_eq_aCoef_sub hμ_a x.2.2.1]; simp; ring
            exact heval ▸ hbase_d
          · have hd_x : HasDerivAt (fun d : ℝ => sideSgn true * d) (sideSgn true) 0 := by
              simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (sideSgn true)
            have hd_z : HasDerivAt (fun d : ℝ => sideSgn true * d * x.2.2.1) (sideSgn true * x.2.2.1) 0 := by
              simpa using hd_x.mul_const x.2.2.1
            have hd_wpath : HasDerivAt (fun d : ℝ => (sideSgn true * d, sideSgn true * d * x.2.2.1, hM))
                (sideSgn true, sideSgn true * x.2.2.1, 0) 0 :=
              hd_x.prodMk (hd_z.prodMk (hasDerivAt_const (0 : ℝ) hM))
            have hd_w : HasDerivAt (fun d : ℝ => I.qInv x.1 0 (sideSgn true * d, sideSgn true * d * x.2.2.1, hM))
                (((hM - A.aCoef x.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
                  e (A.a x.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
                  (sideSgn true, sideSgn true * x.2.2.1, 0)) 0 := by
              have hpt : HasFDerivAt (fun w : Three => I.qInv x.1 0 w)
                  ((hM - A.aCoef x.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
                   e (A.a x.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
                  (sideSgn true * 0, sideSgn true * 0 * x.2.2.1, hM) := by
                simpa using I.qInv_zero_fderiv x.1 hμ_inv hM hw0
              exact hpt.comp_hasDerivAt 0 hd_wpath
            have hcat := ((I.qInv_cd.contDiffAt ((isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)).mem_nhds
              ⟨hμ_inv, ⟨neg_lt_zero.mpr I.hε_inv, I.hε_inv⟩, hw0⟩)).comp
              ((0 : ℝ), ((0 : ℝ), (0 : ℝ), hM))
              (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
            let Lq := fderiv ℝ (fun p : ℝ × Three => I.qInv x.1 p.1 p.2) (0, (0, 0, hM))
            have hcat_at : HasFDerivAt (fun p : ℝ × Three => I.qInv x.1 p.1 p.2) Lq (0, (0, 0, hM)) := by
              change HasFDerivAt ((fun p : Λ × ℝ × Three => I.qInv p.1 p.2.1 p.2.2) ∘ fun y : ℝ × Three => (x.1, id y)) _ _
              exact hcat.hasFDerivAt
            have hcat_d : HasFDerivAt (fun p : ℝ × Three => I.qInv x.1 p.1 p.2) Lq
                (0 ^ 2 * x.2.1, (sideSgn true * 0, sideSgn true * 0 * x.2.2.1, hM)) := by
              simpa using hcat_at
            have hcat_0 : HasFDerivAt (fun p : ℝ × Three => I.qInv x.1 p.1 p.2) Lq
                (0, (sideSgn true * 0, sideSgn true * 0 * x.2.2.1, hM)) := by
              simpa using hcat_at
            have hd_d := hcat_d.comp_hasDerivAt 0 (hd_sq.prodMk hd_wpath)
            have hd_0 := hcat_0.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hd_wpath)
            have hval := hd_0.unique hd_w
            refine hd_d.neg.congr_deriv ?_
            rw [hval]
            change -((hM - A.aCoef x.1) * sideSgn true + e (A.a x.1) * (sideSgn true * x.2.2.1)) = -x.2.2.2
            dsimp only [hM, sideSgn]; rw [A.m0_eq_aCoef_sub hμ_a x.2.2.1]; simp; ring
        exact hfq_d.unique hq_comp
      dsimp only [F_H1_sub]; linarith only [hH1_0]
  refine ⟨δ_0, d_max, r_u, r_ϑ, F_p, F_g, F_q, F_Prem, F_Grem, F_Qrem,
    hδ_0, h2δ_inv, hd_max, hr_u, hr_ϑ,
    hFp_cd4.of_le (by norm_num), hFg_cd4.of_le (by norm_num), hFq_cd5.of_le (by norm_num),
    fun p hp => ((hPrem_b_cd.contDiffAt ((hUb_open.prod isOpen_Ioo).mem_nhds
      ⟨⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩, ⟨by linarith only [hp.2.1.1], hp.2.1.2⟩⟩)).comp p
      (hunpack_cd.of_le (by simp : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt).contDiffWithinAt,
    fun p hp => ((hGrem_b_cd.contDiffAt ((hUb_open.prod isOpen_Ioo).mem_nhds
      ⟨⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩, ⟨by linarith only [hp.2.1.1], hp.2.1.2⟩⟩)).comp p
      (hunpack_cd.of_le (by simp : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt).contDiffWithinAt,
    fun p hp => ((hQrem_b_cd.contDiffAt ((hUb_open.prod isOpen_Ioo).mem_nhds
      ⟨⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩, ⟨by linarith only [hp.2.1.1], hp.2.1.2⟩⟩)).comp p
      (hunpack_cd.of_le (by simp : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt).contDiffWithinAt,
    fun μ hμ => (hδ_c_spec ((mem_ball.mp hμ).trans (by linarith only [hδ_0, h2δ_c]))).2.2.2.le.trans (min_le_left _ _),
    fun μ hμ u hu ϑ hϑ => ?_,
    fun μ hμ u hu ϑ hϑ => ?_,
    fun p hp => ?_⟩
  · have hμ_c : dist μ μ₀ < δ_c := (mem_ball.mp hμ).trans (by linarith only [hδ_0, h2δ_c])
    obtain ⟨hk_d, he_d, _, hu_d⟩ := hδ_c_spec hμ_c
    have he_le : |e (A.a μ)| ≤ e_bd := by
      have := abs_sub_abs_le_abs_sub (e (A.a μ)) (e (A.a μ₀))
      dsimp only [e_bd]; linarith only [this, he_d]
    have hu_u0 : |u - A.u0 μ| ≤ 2 * r_u := abs_le.mpr ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
    have hm_diff : |A.m0 μ u + ϑ - A.k_loc μ₀| ≤ r_small := by
      have hsp : A.m0 μ u + ϑ - A.k_loc μ₀ = (A.k_loc μ - A.k_loc μ₀) + (-e (A.a μ) * (u - A.u0 μ)) + ϑ := by
        dsimp only [m0]; ring
      rw [hsp]
      have t2 : |-e (A.a μ) * (u - A.u0 μ)| ≤ 2 * e_bd * r_u := by
        rw [abs_mul, abs_neg]; exact (mul_le_mul he_le hu_u0 (abs_nonneg _) he_bd.le).trans_eq (by ring)
      have hru_le : 2 * e_bd * r_u ≤ r_small / 8 := by
        have h1 : r_u ≤ r_small / (16 * e_bd) := min_le_left _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * e_bd)
        have h3 : 2 * e_bd * (r_small / (16 * e_bd)) = r_small / 8 := by field_simp [he_bd.ne']; ring
        linarith only [h2, h3]
      have hθ_a : |ϑ| ≤ 2 * r_ϑ := abs_le.mpr ⟨by linarith only [hϑ.1], hϑ.2⟩
      have hrθ_le : 2 * r_ϑ ≤ r_small / 4 := by have := min_le_left (r_small / 8) 1; linarith only [this]
      calc _ ≤ |A.k_loc μ - A.k_loc μ₀| + |-e (A.a μ) * (u - A.u0 μ)| + |ϑ| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ r_small / 4 + r_small / 8 + r_small / 4 := by linarith only [hk_d, t2, hru_le, hθ_a, hrθ_le]
        _ ≤ r_small := by linarith only [hr_small]
    have hsm_k : r_small ≤ A.k_loc μ₀ / 2 := min_le_right _ _
    have hba := abs_le.mp hm_diff
    exact ⟨by linarith only [hba.1, hsm_k], by linarith only [hba.2, hsm_k, hk0]⟩
  · have hμ_c : dist μ μ₀ < δ_c := (mem_ball.mp hμ).trans (by linarith only [hδ_0, h2δ_c])
    obtain ⟨_, he_d, hv_d, hu_d⟩ := hδ_c_spec hμ_c
    refine ⟨?_, ?_, ?_⟩
    · have := abs_sub_abs_le_abs_sub (e (A.a μ)) (e (A.a μ₀)); linarith only [this, he_d]
    · have := abs_sub_abs_le_abs_sub (A.u0 μ) (A.u0 μ₀)
      linarith only [this, hu_d.trans_le (min_le_right _ _)]
    · have := abs_sub_abs_le_abs_sub (v (A.a μ)) (v (A.a μ₀)); linarith only [this, hv_d]
  · obtain ⟨hw, hε, hhd⟩ := hmem_geom p hp
    have hu_mem : unpack p ∈ U_base ×ˢ Ioo (-(2 * d_max)) (2 * d_max) :=
      ⟨⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩, ⟨by linarith only [hp.2.1.1], hp.2.1.2⟩⟩
    have hmp := hadamardDiv_mul hUb_open (by linarith only [hd_max])
      (hF_p_sub_cd'.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ (4 : ℕ)))
      (fun x hx => (hzero_b x hx).1) hu_mem
    have hmg := hadamardDiv_mul hUb_open (by linarith only [hd_max])
      (hF_g_sub_cd'.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ (4 : ℕ)))
      (fun x hx => (hzero_b x hx).2.1) hu_mem
    have hmq1 := hadamardDiv_mul hUb_open (by linarith only [hd_max])
      (hF_q_b_cd'.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ (5 : ℕ)))
      (fun x hx => (hzero_b x hx).2.2.1) hu_mem
    have hmq2 := hadamardDiv_mul hUb_open (by linarith only [hd_max])
      (hH1_sub_cd.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ (4 : ℕ)))
      (fun x hx => (hzero_b x hx).2.2.2) hu_mem
    simp only [smul_eq_mul, F_p_sub, F_g_sub, F_q_b, F_H1_sub, F_H1_b, pack, unpack] at hmp hmg hmq1 hmq2
    refine ⟨hw, hε, hhd, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · dsimp only [F_Prem, unpack]; linarith only [hmp]
    · dsimp only [F_Grem, unpack]; linarith only [hmg]
    · dsimp only [F_Qrem, unpack]
      have : F_q p.1 p.2 = p.2.1 * (-p.2.2.2.2 + p.2.1 * hadamardDiv F_H1_sub (unpack p)) := by
        rw [hmq1]; congr 1; linarith only [hmq2]
      linarith only [this]

/-! ### 6. Main construction: `exists_inwardExtData` -/

private lemma c2_triple_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f₁ f₂ f₃ : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h1 : ContDiff ℝ 2 f₁) (h2 : ContDiff ℝ 2 f₂) (h3 : ContDiff ℝ 2 f₃)
    (hb1 : (∀ x, |f₁ x| ≤ C) ∧ (∀ x, ‖fderiv ℝ f₁ x‖ ≤ C) ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ f₁) x‖ ≤ C))
    (hb2 : (∀ x, |f₂ x| ≤ C) ∧ (∀ x, ‖fderiv ℝ f₂ x‖ ≤ C) ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ f₂) x‖ ≤ C))
    (hb3 : (∀ x, |f₃ x| ≤ C) ∧ (∀ x, ‖fderiv ℝ f₃ x‖ ≤ C) ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ f₃) x‖ ≤ C)) :
    let F : X → Three := fun x => (f₁ x, f₂ x, f₃ x)
    (∀ x, ‖F x‖ ≤ C) ∧
    (∀ x, ‖fderiv ℝ F x‖ ≤ C) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C) := by
  have hfd1 : ∀ x, fderiv ℝ (fun y => (f₁ y, f₂ y, f₃ y)) x =
      (fderiv ℝ f₁ x).prod ((fderiv ℝ f₂ x).prod (fderiv ℝ f₃ x)) := fun x =>
    ((h1.differentiable (by norm_num) x).hasFDerivAt.prodMk
      ((h2.differentiable (by norm_num) x).hasFDerivAt.prodMk
        (h3.differentiable (by norm_num) x).hasFDerivAt)).fderiv
  refine ⟨fun x => max_le (hb1.1 x) (max_le (hb2.1 x) (hb3.1 x)), fun x => ?_, fun x => ?_⟩
  · change ‖fderiv ℝ (fun y => (f₁ y, f₂ y, f₃ y)) x‖ ≤ C
    rw [hfd1 x]
    exact ContinuousLinearMap.opNorm_le_bound _ hC fun v =>
      max_le ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hb1.2.1 x) (norm_nonneg v)))
        (max_le ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hb2.2.1 x) (norm_nonneg v)))
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hb3.2.1 x) (norm_nonneg v))))
  · change ‖fderiv ℝ (fderiv ℝ (fun y => (f₁ y, f₂ y, f₃ y))) x‖ ≤ C
    rw [show fderiv ℝ (fun y => (f₁ y, f₂ y, f₃ y)) = fun y =>
      (fderiv ℝ f₁ y).prod ((fderiv ℝ f₂ y).prod (fderiv ℝ f₃ y)) from funext hfd1]
    have hd1 := ((h1.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
    have hd2 := ((h2.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
    have hd3 := ((h3.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
    have hd := hasFDerivAt_clm_prod hd1 (hasFDerivAt_clm_prod hd2 hd3)
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg v)) fun w => ?_
    refine max_le ?_ (max_le ?_ ?_)
    · change ‖fderiv ℝ (fderiv ℝ f₁) x v w‖ ≤ C * ‖v‖ * ‖w‖
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hb1.2.2 x) (norm_nonneg v))) (norm_nonneg w))
    · change ‖fderiv ℝ (fderiv ℝ f₂) x v w‖ ≤ C * ‖v‖ * ‖w‖
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hb2.2.2 x) (norm_nonneg v))) (norm_nonneg w))
    · change ‖fderiv ℝ (fderiv ℝ f₃) x v w‖ ≤ C * ‖v‖ * ‖w‖
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hb3.2.2 x) (norm_nonneg v))) (norm_nonneg w))

private lemma c2_clm_comp_real {g : ℝ → ℝ} {L : Three × ℝ →L[ℝ] ℝ} {M : ℝ}
    (hL : ‖L‖ ≤ 1) (hM : 0 ≤ M) (hg : ContDiff ℝ 3 g)
    (hb0 : ∀ t, |g t| ≤ M) (hb1 : ∀ t, |deriv g t| ≤ M) (hb2 : ∀ t, |deriv (deriv g) t| ≤ M) :
    ContDiff ℝ 3 (fun q => g (L q)) ∧
    (∀ q, |g (L q)| ≤ M) ∧
    (∀ q, ‖fderiv ℝ (fun p => g (L p)) q‖ ≤ M) ∧
    (∀ q, ‖fderiv ℝ (fderiv ℝ (fun p => g (L p))) q‖ ≤ M) := by
  have hfd1 : ∀ q, fderiv ℝ (fun p => g (L p)) q = deriv g (L q) • L := fun q =>
    ((hg.differentiable (by norm_num) (L q)).hasDerivAt.comp_hasFDerivAt q L.hasFDerivAt).fderiv
  have hd1 : ∀ t, DifferentiableAt ℝ (deriv g) t := fun t =>
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) g from hg)).2.2.differentiable
      (by norm_num)) t
  refine ⟨hg.comp L.contDiff, fun q => hb0 _, fun q => ?_, fun q => ?_⟩
  · rw [hfd1 q]
    exact ContinuousLinearMap.opNorm_le_bound _ hM fun v => by
      change |deriv g (L q) * L v| ≤ M * ‖v‖; rw [abs_mul]
      exact mul_le_mul (hb1 _) ((L.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg v)).trans_eq (one_mul _)))
        (abs_nonneg _) hM
  · rw [show fderiv ℝ (fun p => g (L p)) = fun p => deriv g (L p) • L from funext hfd1]
    have hfd2 : fderiv ℝ (fun p => deriv g (L p) • L) q = (deriv (deriv g) (L q) • L).smulRight L :=
      (((hd1 (L q)).hasDerivAt.comp_hasFDerivAt q L.hasFDerivAt).smul_const L).fderiv
    rw [hfd2]
    exact ContinuousLinearMap.opNorm_le_bound _ hM fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg v)) fun w => by
        change |(deriv (deriv g) (L q) * L v) * L w| ≤ M * ‖v‖ * ‖w‖; rw [abs_mul, abs_mul]
        have hv := (L.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg v)).trans_eq (one_mul _))
        have hw := (L.le_opNorm w).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg w)).trans_eq (one_mul _))
        exact mul_le_mul (mul_le_mul (hb2 _) hv (abs_nonneg _) hM) hw (abs_nonneg _) (mul_nonneg hM (norm_nonneg v))

private lemma c2_bump_coord_bound {a b δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ c : ℝ,
      let f : Three × ℝ → ℝ := fun q => bumpIcc (c + a) (c + b) δ q.1.2.2
      ContDiff ℝ 3 f ∧
      (∀ q, |f q| ≤ M) ∧
      (∀ q, ‖fderiv ℝ f q‖ ≤ M) ∧
      (∀ q, ‖fderiv ℝ (fderiv ℝ f) q‖ ≤ M) := by
  obtain ⟨Mb, hMb, hbm⟩ := c2_bump_shift_bound (a := a) (b := b) hδ
  let L : Three × ℝ →L[ℝ] ℝ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.fst ℝ Three ℝ)
  have hL_n : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    rw [one_mul]; exact (norm_snd_le q.1.2).trans ((norm_snd_le q.1).trans (norm_fst_le q))
  exact ⟨Mb, hMb, fun c =>
    c2_clm_comp_real hL_n hMb.le ((bumpIcc_contDiff _ _ _).of_le (by simp))
      (hbm c).1 (hbm c).2.1 (hbm c).2.2⟩

set_option maxHeartbeats 2400000 in
/-- Main theorem: build `InwardExtData` for either side `pos : Bool` with arbitrarily small
perturbation size `(C_B + C_R) * (d₀ + ξ₀) ≤ γ_req`, `(C_B + C_R) * (d₀ + ξ₀) ≤ r_ϑ / 2`,
and `C_ϑ * ξ₀ ≤ γ_req`. -/
theorem exists_inwardExtData (I : A.HeightInverseData) (pos : Bool)
    {γ_req : ℝ} (hγ_req : 0 < γ_req) :
    ∃ E : A.InwardExtData I pos,
      (E.C_B + E.C_R) * (E.d₀ + E.ξ₀) ≤ γ_req ∧
      (E.C_B + E.C_R) * (E.d₀ + E.ξ₀) ≤ E.r_ϑ / 2 ∧
      E.C_ϑ * E.ξ₀ ≤ γ_req ∧
      E.ξ₀ * E.A_hi ≤ 1 / 16 ∧
      4 * E.d₀ * E.ξ₀ * E.A_hi ≤ 1 / 8 := by
  obtain ⟨δ_0, d_max, r_u, r_ϑ, F_p, F_g, F_q, F_Prem, F_Grem, F_Qrem,
    hδ_0, h2δ_inv, hd_max, hr_u, hr_ϑ,
    hFp_cd, hFg_cd, hFq_cd, hPr_cd, hGr_cd, hQr_cd,
    hu0_shift, hm0_bounds, hparam_bds, hgeom⟩ := A.inward_hadamard_decomp I pos
  obtain ⟨δ_p, ξ_1, C_ϑ, θbar, hδ_p, hξ_1, hC_ϑ, hθ_spec⟩ :=
    exists_v1FlowGraph hr_u hr_ϑ (A.v1ParamOf μ₀)
  have hμ0_a : μ₀ ∈ ball μ₀ A.δ_a := mem_ball_self A.hδ_a
  have hk0 : 0 < A.k_loc μ₀ := A.k_pos μ₀ hμ0_a
  obtain ⟨δ_v, hδ_v, hδ_v_sub⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (A.v1ParamOf_cont.continuousAt (isOpen_ball.mem_nhds hμ0_a)) δ_p hδ_p)
  let δ_m : ℝ := min δ_0 δ_v
  have hδ_m : 0 < δ_m := lt_min hδ_0 hδ_v
  have hδ_m_le : δ_m ≤ I.δ_inv := (min_le_left _ _).trans (by linarith only [hδ_0, h2δ_inv])
  have hδ_m_0 : δ_m ≤ δ_0 := min_le_left _ _
  have hδ_m_a : δ_m ≤ A.δ_a := hδ_m_le.trans I.hδ_le
  -- Uniform `C^2` bounds for `F_p, F_g, F_Prem, F_Grem, F_Qrem` on clamped arguments
  obtain ⟨Mp, hMp, hbp⟩ := A.c2_clamped_box_bound hδ_0 hd_max hr_u hr_ϑ hFp_cd hu0_shift
  obtain ⟨Mg, hMg, hbg⟩ := A.c2_clamped_box_bound hδ_0 hd_max hr_u hr_ϑ hFg_cd hu0_shift
  obtain ⟨MPr, hMPr, hbPr⟩ := A.c2_clamped_box_bound hδ_0 hd_max hr_u hr_ϑ hPr_cd hu0_shift
  obtain ⟨MGr, hMGr, hbGr⟩ := A.c2_clamped_box_bound hδ_0 hd_max hr_u hr_ϑ hGr_cd hu0_shift
  obtain ⟨MQr, hMQr, hbQr⟩ := A.c2_clamped_box_bound hδ_0 hd_max hr_u hr_ϑ hQr_cd hu0_shift
  let M_all := max (max (max Mp Mg) (max MPr MGr)) (max MQr 1)
  have hM_all : 1 ≤ M_all := (le_max_right _ _).trans (le_max_right _ _)
  have hM_all_pos : 0 < M_all := by linarith only [hM_all]
  -- Uniform bounds for `logQuot`, `b`, `(1 - t)⁻¹`, `deltaExt`, bumps, clamps
  obtain ⟨M_lq, hM_lq, hblq⟩ := logQuot_c2_bounds
  obtain ⟨M_b, hM_b, hbb⟩ := b_symm_c2_bounds
  obtain ⟨M_inv, hM_inv, hbinv⟩ := c2_inv_one_sub_bounds
  obtain ⟨C_δ, hC_δ, hbδ⟩ := c2_deltaExt_bound
  obtain ⟨M_χu, hM_χu, hbχu⟩ := c2_bump_shift_bound (a := -(r_u / 2)) (b := r_u / 2) (by positivity : 0 < r_u / 4)
  obtain ⟨M_χb, hM_χb, hbχb⟩ := c2_bump_shift_bound (a := -r_u) (b := r_u) (half_pos hr_u)
  obtain ⟨M_Ec_b, hM_Ec_b, hbEc_b⟩ := c2_bump_shift_bound (a := (0 : ℝ)) (b := 1) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨M_uc_b, hM_uc_b, hbuc_b⟩ := c2_bump_shift_bound (a := -r_u) (b := r_u) (half_pos hr_u)
  obtain ⟨M_θc_b, hM_θc_b, hbθc_b⟩ := c2_bump_shift_bound (a := -r_ϑ) (b := r_ϑ) (half_pos hr_ϑ)
  let A_lo : ℝ := A.k_loc μ₀ / 4
  let A_hi : ℝ := 4 * A.k_loc μ₀
  have hA_lo : 0 < A_lo := by dsimp [A_lo]; linarith only [hk0]
  have hA_hi : A_lo ≤ A_hi := by dsimp [A_lo, A_hi]; linarith only [hk0]
  let e_bd : ℝ := |e (A.a μ₀)| + 1
  let u0_bd : ℝ := |A.u0 μ₀| + 1
  let v_bd : ℝ := |v (A.a μ₀)| + 1
  let u_bd : ℝ := u0_bd + r_u + r_u / 2
  have he_bd : 1 ≤ e_bd := by dsimp [e_bd]; linarith only [abs_nonneg (e (A.a μ₀))]
  have hu0_bd : 1 ≤ u0_bd := by dsimp [u0_bd]; linarith only [abs_nonneg (A.u0 μ₀)]
  have hv_bd : 1 ≤ v_bd := by dsimp [v_bd]; linarith only [abs_nonneg (v (A.a μ₀))]
  have hu_bd : 1 ≤ u_bd := by dsimp [u_bd]; linarith only [hu0_bd, hr_u]
  -- Threshold `d_lim` independent of `d₀, ξ₀` so `|t| ≤ 1/2`, `|2 δ ξ₀ E_c A_λ| ≤ 1`, `A_λ ∈ [A_lo, A_hi]`
  let d_lim : ℝ := min (min (d_max / 2) (1 / 2))
    (min (1 / (8 * C_δ * M_all))
      (min (1 / (8 * C_δ * A_hi))
        (A.k_loc μ₀ / (32 * C_δ * (2 * M_all ^ 2 + M_all)))))
  have hd_lim : 0 < d_lim := by positivity
  -- Uniform `(d₀, ξ₀)`-independent `C^2` constants for every building block!
  let M_Ec : ℝ := max (5 / 4) M_Ec_b
  let M_uc : ℝ := max u_bd M_uc_b
  let M_θc : ℝ := max (3 * r_ϑ / 2) M_θc_b
  let M_mc : ℝ := 2 * A.k_loc μ₀ + e_bd * (3 * r_u / 2 + M_uc) + M_θc
  let M_1χu : ℝ := 1 + M_χu
  let M_t : ℝ := 4 * (C_δ * d_lim) * (4 * M_Ec * M_all)
  let M_lq_c : ℝ := M_lq * (M_t ^ 2 + M_t + 1)
  let M_A : ℝ := 4 * M_1χu * M_mc + 4 * M_χu * (4 * M_all * M_lq_c)
  let M_b_arg : ℝ := 8 * (C_δ * d_lim) * (4 * M_Ec * M_A)
  let M_b_c : ℝ := M_b * (M_b_arg ^ 2 + M_b_arg + 1)
  let M_inv_c : ℝ := M_inv * (M_t ^ 2 + M_t + 1)
  let M_bL : ℝ := 4 * M_Ec * M_A
  let M_bE : ℝ := 2 * (4 * (4 * (4 * M_Ec * M_Ec) * M_A) * M_b_c)
  let M_bu : ℝ := 4 * M_Ec * (4 * M_1χu * (4 * M_uc * M_mc + v_bd) +
    4 * M_χu * (4 * (4 * M_uc * M_all + M_all) * M_inv_c))
  let C_B : ℝ := max (max M_bL M_bE) (max M_bu 1)
  let C_R1 : ℝ := 4 * (e_bd * M_χb) * M_bu
  let C_R2 : ℝ := 4 * C_δ * (4 * M_χu * M_all)
  let C_R : ℝ := max (C_R1 + C_R2) 1
  have hM_Ec_nn : 0 ≤ M_Ec := by dsimp [M_Ec]; positivity
  have hM_uc_nn : 0 ≤ M_uc := by dsimp [M_uc]; positivity
  have hM_θc_nn : 0 ≤ M_θc := by dsimp [M_θc]; positivity
  have hM_mc_nn : 0 ≤ M_mc := by dsimp [M_mc]; positivity
  have hM_1χu_nn : 0 ≤ M_1χu := by dsimp [M_1χu]; positivity
  have hM_t_nn : 0 ≤ M_t := by dsimp [M_t]; positivity
  have hM_lq_c_nn : 0 ≤ M_lq_c := by dsimp [M_lq_c]; positivity
  have hM_A_nn : 0 ≤ M_A := by dsimp [M_A]; positivity
  have hM_b_arg_nn : 0 ≤ M_b_arg := by dsimp [M_b_arg]; positivity
  have hM_b_c_nn : 0 ≤ M_b_c := by dsimp [M_b_c]; positivity
  have hM_inv_c_nn : 0 ≤ M_inv_c := by dsimp [M_inv_c]; positivity
  have hM_bu_nn : 0 ≤ M_bu := by dsimp [M_bu]; positivity
  have hC_B : 1 ≤ C_B := (le_max_right _ _).trans (le_max_right _ _)
  have hC_R : 1 ≤ C_R := le_max_right _ _
  -- Choose `d₀` and `ξ₀` small!
  let d₀ : ℝ := min d_lim (min (min (γ_req / (2 * (C_B + C_R))) (r_ϑ / (4 * (C_B + C_R)))) (1 / (32 * A_hi)))
  let ξ₀ : ℝ := min (min (ξ_1 / 2) 1)
    (min (min (min (γ_req / (2 * (C_B + C_R))) (r_ϑ / (4 * (C_B + C_R)))) (γ_req / C_ϑ))
      (min (r_ϑ / (2 * C_ϑ)) (1 / (16 * A_hi))))
  have hd₀ : 0 < d₀ := by positivity
  have hξ₀ : 0 < ξ₀ := by positivity
  have hd₀_lim : d₀ ≤ d_lim := min_le_left _ _
  have h2d₀_max : 2 * d₀ ≤ d_max := by
    have := hd₀_lim.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith only [this]
  have hd₀_half : d₀ ≤ 1 / 2 := hd₀_lim.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξ₀_lt1 : ξ₀ < ξ_1 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hξ_1)
  have hξ₀_le1 : ξ₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hξ_Ahi : ξ₀ * A_hi ≤ 1 / 16 := by
    have h1 : ξ₀ ≤ 1 / (16 * A_hi) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [hA_lo, hA_hi] : 0 ≤ A_hi)
    have h3 : 1 / (16 * A_hi) * A_hi = 1 / 16 := by
      have hne : A_hi ≠ 0 := by linarith only [hA_lo, hA_hi]
      field_simp [hne]
    linarith only [h2, h3]
  have h4dξA : 4 * d₀ * ξ₀ * A_hi ≤ 1 / 8 := by
    have h1 : d₀ ≤ 1 / (32 * A_hi) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 4 * d₀ * A_hi ≤ 1 / 8 := by
      have hm := mul_le_mul_of_nonneg_right h1 (by linarith only [hA_lo, hA_hi] : 0 ≤ 4 * A_hi)
      have hne : A_hi ≠ 0 := by linarith only [hA_lo, hA_hi]
      have h3 : 1 / (32 * A_hi) * (4 * A_hi) = 1 / 8 := by field_simp [hne]; ring
      linarith only [hm, h3]
    calc 4 * d₀ * ξ₀ * A_hi = ξ₀ * (4 * d₀ * A_hi) := by ring
      _ ≤ 1 * (1 / 8) := mul_le_mul hξ₀_le1 h2 (by positivity) zero_le_one
      _ = 1 / 8 := one_mul _
  have hγ_sum : (C_B + C_R) * (d₀ + ξ₀) ≤ γ_req := by
    have h1 : d₀ ≤ γ_req / (2 * (C_B + C_R)) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : ξ₀ ≤ γ_req / (2 * (C_B + C_R)) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hm := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith only [hC_B, hC_R] : 0 ≤ C_B + C_R)
    have hne : C_B + C_R ≠ 0 := by linarith only [hC_B, hC_R]
    have h3 : (C_B + C_R) * (γ_req / (2 * (C_B + C_R)) + γ_req / (2 * (C_B + C_R))) = γ_req := by
      field_simp [hne]; ring
    linarith only [hm, h3]
  have hγ_rϑ : (C_B + C_R) * (d₀ + ξ₀) ≤ r_ϑ / 2 := by
    have h1 : d₀ ≤ r_ϑ / (4 * (C_B + C_R)) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : ξ₀ ≤ r_ϑ / (4 * (C_B + C_R)) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hm := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith only [hC_B, hC_R] : 0 ≤ C_B + C_R)
    have hne : C_B + C_R ≠ 0 := by linarith only [hC_B, hC_R]
    have h3 : (C_B + C_R) * (r_ϑ / (4 * (C_B + C_R)) + r_ϑ / (4 * (C_B + C_R))) = r_ϑ / 2 := by
      field_simp [hne]; ring
    linarith only [hm, h3]
  have hγ_ϑ : C_ϑ * ξ₀ ≤ γ_req := by
    have h1 : ξ₀ ≤ γ_req / C_ϑ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left h1 hC_ϑ.le).trans_eq (mul_div_cancel₀ _ hC_ϑ.ne')
  have hθ_rϑ : C_ϑ * ξ₀ ≤ r_ϑ / 2 := by
    have h1 : ξ₀ ≤ r_ϑ / (2 * C_ϑ) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (mul_le_mul_of_nonneg_left h1 hC_ϑ.le).trans_eq (by field_simp [hC_ϑ.ne'])
  -- Define `B` and `R`
  let δf : Three × ℝ → ℝ := fun q => deltaExt d₀ q.1.1
  let Ecf : Three × ℝ → ℝ := fun q => clampIcc 0 1 (1 / 4) q.1.2.1
  let ucf : Λ → Three × ℝ → ℝ := fun μ q => clampIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) q.1.2.2
  let θcf : Three × ℝ → ℝ := fun q => clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) q.2
  let χuf : Λ → Three × ℝ → ℝ := fun μ q => bumpIcc (A.u0 μ - r_u / 2) (A.u0 μ + r_u / 2) (r_u / 4) q.1.2.2
  let χbf : Λ → Three × ℝ → ℝ := fun μ q => bumpIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) q.1.2.2
  let ψf : Λ → Three × ℝ → Four := fun μ q => (δf q, ξ₀ * Ecf q, ucf μ q, θcf q)
  let mcf : Λ → Three × ℝ → ℝ := fun μ q => A.m0 μ (ucf μ q) + θcf q
  let pf : Λ → Three × ℝ → ℝ := fun μ q => F_p μ (ψf μ q)
  let gf : Λ → Three × ℝ → ℝ := fun μ q => F_g μ (ψf μ q)
  let Prf : Λ → Three × ℝ → ℝ := fun μ q => F_Prem μ (ψf μ q)
  let Grf : Λ → Three × ℝ → ℝ := fun μ q => F_Grem μ (ψf μ q)
  let Qrf : Λ → Three × ℝ → ℝ := fun μ q => F_Qrem μ (ψf μ q)
  let tf : Λ → Three × ℝ → ℝ := fun μ q => δf q * ξ₀ * Ecf q * pf μ q
  let ALf : Λ → Three × ℝ → ℝ := fun μ q =>
    (1 - χuf μ q) * mcf μ q + χuf μ q * (pf μ q * logQuot (tf μ q))
  let BLf : Λ → Three × ℝ → ℝ := fun μ q => -ξ₀ * Ecf q * ALf μ q
  let BEf : Λ → Three × ℝ → ℝ := fun μ q =>
    2 * ξ₀ * (Ecf q) ^ 2 * ALf μ q * b (2 * δf q * ξ₀ * Ecf q * ALf μ q)
  let Buf : Λ → Three × ℝ → ℝ := fun μ q =>
    ξ₀ * Ecf q * ((1 - χuf μ q) * (ucf μ q * mcf μ q - v (A.a μ)) +
      χuf μ q * ((ucf μ q * pf μ q - gf μ q) * (1 - tf μ q)⁻¹))
  let Bf : Λ → Three → ℝ → Three := fun μ y ϑ => (BLf μ (y, ϑ), BEf μ (y, ϑ), Buf μ (y, ϑ))
  let Rf : Λ → Three → ℝ → ℝ := fun μ y ϑ =>
    e (A.a μ) * χbf μ (y, ϑ) * Buf μ (y, ϑ) + δf (y, ϑ) * χuf μ (y, ϑ) * Qrf μ (y, ϑ)
  -- Coordinate projections
  let L_E : Three × ℝ →L[ℝ] ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.fst ℝ Three ℝ)
  let L_u : Three × ℝ →L[ℝ] ℝ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.fst ℝ Three ℝ)
  let L_θ : Three × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Three ℝ
  have hLE_n : ‖L_E‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    rw [one_mul]; exact (norm_fst_le q.1.2).trans ((norm_snd_le q.1).trans (norm_fst_le q))
  have hLu_n : ‖L_u‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    rw [one_mul]; exact (norm_snd_le q.1.2).trans ((norm_snd_le q.1).trans (norm_fst_le q))
  have hLθ_n : ‖L_θ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    rw [one_mul]; exact norm_snd_le q
  have hχu_sub_uc : ∀ μ ∈ ball μ₀ δ_m, ∀ q, χuf μ q ≠ 0 →
      q.1.2.2 ∈ Icc (A.u0 μ - r_u) (A.u0 μ + r_u) ∧ ucf μ q = q.1.2.2 ∧ χbf μ q = 1 := by
    intro μ _ q hne
    have hmem : q.1.2.2 ∈ Icc (A.u0 μ - r_u) (A.u0 μ + r_u) := by
      constructor
      · by_contra hc; push Not at hc
        exact hne (bumpIcc_eq_zero_of_le (by positivity : 0 < r_u / 4) (by linarith only [hc, hr_u]))
      · by_contra hc; push Not at hc
        exact hne (bumpIcc_eq_zero_of_ge (by positivity : 0 < r_u / 4) (by linarith only [hc, hr_u]))
    exact ⟨hmem, clampIcc_eq_self (half_pos hr_u) hmem, bumpIcc_eq_one (half_pos hr_u) hmem⟩
  have hmc_range : ∀ μ ∈ ball μ₀ δ_m, ∀ q,
      A.k_loc μ₀ / 2 ≤ mcf μ q ∧ mcf μ q ≤ 2 * A.k_loc μ₀ := fun μ hμ q => by
    have hum := clampIcc_mem_Icc (by linarith only [hr_u] : A.u0 μ - r_u ≤ A.u0 μ + r_u) (half_pos hr_u) q.1.2.2
    have hθm := clampIcc_mem_Icc (by linarith only [hr_ϑ] : -r_ϑ ≤ r_ϑ) (half_pos hr_ϑ) q.2
    exact hm0_bounds μ (ball_subset_ball hδ_m_0 hμ) (ucf μ q)
      ⟨by linarith only [hum.1, hr_u], by linarith only [hum.2, hr_u]⟩
      (θcf q) ⟨by linarith only [hθm.1, hr_ϑ], by linarith only [hθm.2, hr_ϑ]⟩
  have hparam_m : ∀ μ ∈ ball μ₀ δ_m,
      |e (A.a μ)| ≤ e_bd ∧ |A.u0 μ| ≤ u0_bd ∧ |v (A.a μ)| ≤ v_bd := fun μ hμ =>
    hparam_bds μ (ball_subset_ball hδ_m_0 hμ) (A.u0 μ)
      ⟨by linarith only [hr_u], by linarith only [hr_u]⟩ 0 ⟨by linarith only [hr_ϑ], by linarith only [hr_ϑ]⟩
  have htf_tight : ∀ μ ∈ ball μ₀ δ_m, ∀ q,
      |tf μ q| ≤ 1 / 2 ∧ |tf μ q| ≤ 4 * d₀ * ξ₀ * M_all ∧ |tf μ q| ≤ 4 * C_δ * d₀ * M_all := by
    intro μ hμ q
    have hδp : 0 < δf q := deltaExt_pos d₀ q.1.1
    have hδle : δf q ≤ 2 * d₀ := deltaExt_le hd₀ q.1.1
    have hEm := clampIcc_mem_Icc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 4) q.1.2.1
    have hE_abs : |Ecf q| ≤ 5 / 4 := abs_le.mpr ⟨by linarith only [hEm.1], by linarith only [hEm.2]⟩
    have hp_abs : |pf μ q| ≤ M_all :=
      ((hbp d₀ hd₀ h2d₀_max ξ₀ hξ₀ hξ₀_le1 μ (ball_subset_ball hδ_m_0 hμ)).2.1 q).trans
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    have ht1 : |tf μ q| ≤ 4 * d₀ * ξ₀ * M_all := by
      dsimp only [tf]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos hδp, abs_of_pos hξ₀]
      calc δf q * ξ₀ * |Ecf q| * |pf μ q|
          ≤ (2 * d₀) * ξ₀ * (5 / 4) * M_all := by gcongr
        _ = (5 / 2) * (d₀ * ξ₀ * M_all) := by ring
        _ ≤ 4 * (d₀ * ξ₀ * M_all) :=
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (mul_nonneg hd₀.le hξ₀.le) hM_all_pos.le)
        _ = 4 * d₀ * ξ₀ * M_all := by ring
    have ht2 : |tf μ q| ≤ 4 * C_δ * d₀ * M_all :=
      ht1.trans <| calc
        4 * d₀ * ξ₀ * M_all ≤ 4 * d₀ * 1 * M_all := by gcongr
        _ = 4 * 1 * d₀ * M_all := by ring
        _ ≤ 4 * C_δ * d₀ * M_all := by gcongr
    have h3 : 4 * C_δ * d₀ * M_all ≤ 1 / 2 := by
      have hd1 : d₀ ≤ 1 / (8 * C_δ * M_all) :=
        hd₀_lim.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hC_pos : 0 < C_δ := lt_of_lt_of_le zero_lt_one hC_δ
      have hm := mul_le_mul_of_nonneg_right hd1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC_pos.le) hM_all_pos.le)
      have hne : C_δ * M_all ≠ 0 := (mul_pos hC_pos hM_all_pos).ne'
      have h4 : 1 / (8 * C_δ * M_all) * (4 * C_δ * M_all) = 1 / 2 := by field_simp [hne]; ring
      rw [h4] at hm
      exact le_of_eq_of_le (by ring) hm
    exact ⟨ht2.trans h3, ht1, ht2⟩
  have hpf_decomp : ∀ μ ∈ ball μ₀ δ_m, ∀ q, χuf μ q ≠ 0 →
      pf μ q = mcf μ q + δf q * Prf μ q ∧ gf μ q = v (A.a μ) + δf q * Grf μ q := by
    intro μ hμ q hne
    have hδp : 0 < δf q := deltaExt_pos d₀ q.1.1
    have hδle : δf q ≤ 2 * d₀ := deltaExt_le hd₀ q.1.1
    have hEm := clampIcc_mem_Icc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 4) q.1.2.1
    have hum := clampIcc_mem_Icc (by linarith only [hr_u] : A.u0 μ - r_u ≤ A.u0 μ + r_u) (half_pos hr_u) q.1.2.2
    have hθm := clampIcc_mem_Icc (by linarith only [hr_ϑ] : -r_ϑ ≤ r_ϑ) (half_pos hr_ϑ) q.2
    have hush := abs_le.mp (hu0_shift μ (ball_subset_ball hδ_m_0 hμ))
    have hp_in : (μ, ψf μ q) ∈ ball μ₀ (2 * δ_0) ×ˢ
        (Ioo (-2 * d_max) (2 * d_max) ×ˢ (Ioo (-1 : ℝ) 2 ×ˢ
          (Ioo (A.u0 μ₀ - 2 * r_u) (A.u0 μ₀ + 2 * r_u) ×ˢ Ioo (-2 * r_ϑ) (2 * r_ϑ)))) :=
      ⟨ball_subset_ball (by linarith only [hδ_m_0, hδ_0]) hμ,
       ⟨by linarith only [hδp, hd_max], by linarith only [hδle, h2d₀_max, hd_max]⟩,
       ⟨by nlinarith only [hEm.1, hξ₀, hξ₀_le1], by nlinarith only [hEm.2, hξ₀, hξ₀_le1]⟩,
       ⟨by linarith only [hum.1, hush.1, hr_u], by linarith only [hum.2, hush.2, hr_u]⟩,
       ⟨by linarith only [hθm.1, hr_ϑ], by linarith only [hθm.2, hr_ϑ]⟩⟩
    have hg := hgeom (μ, ψf μ q) hp_in
    exact ⟨hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.1⟩
  have hAL_range : ∀ μ ∈ ball μ₀ δ_m, ∀ q, A_lo ≤ ALf μ q ∧ ALf μ q ≤ A_hi := by
    intro μ hμ q
    have hmc := hmc_range μ hμ q
    have hχm := bumpIcc_mem_Icc (A.u0 μ - r_u / 2) (A.u0 μ + r_u / 2) (r_u / 4) q.1.2.2
    have hdiff : |χuf μ q * (pf μ q * logQuot (tf μ q) - mcf μ q)| ≤ A.k_loc μ₀ / 4 := by
      by_cases hχ0 : χuf μ q = 0
      · simp [hχ0]; linarith only [hk0]
      · obtain ⟨hpd, _⟩ := hpf_decomp μ hμ q hχ0
        have ht := htf_tight μ hμ q
        have hPr_abs : |Prf μ q| ≤ M_all :=
          ((hbPr d₀ hd₀ h2d₀_max ξ₀ hξ₀ hξ₀_le1 μ (ball_subset_ball hδ_m_0 hμ)).2.1 q).trans
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
        have hp_abs : |pf μ q| ≤ M_all :=
          ((hbp d₀ hd₀ h2d₀_max ξ₀ hξ₀ hξ₀_le1 μ (ball_subset_ball hδ_m_0 hμ)).2.1 q).trans
            (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
        have hlq_d : |logQuot (tf μ q) - 1| ≤ 2 * |tf μ q| :=
          logQuot_sub_one_le (abs_le.mp ht.1)
        have hδp : 0 < δf q := deltaExt_pos d₀ q.1.1
        have hδle : δf q ≤ 2 * d₀ := deltaExt_le hd₀ q.1.1
        have hsp : pf μ q * logQuot (tf μ q) - mcf μ q =
            pf μ q * (logQuot (tf μ q) - 1) + δf q * Prf μ q := by linarith only [hpd]
        have hbd : |pf μ q * logQuot (tf μ q) - mcf μ q| ≤ 4 * (2 * M_all ^ 2 + M_all) * d₀ := by
          rw [hsp]
          have t1 : |pf μ q * (logQuot (tf μ q) - 1)| ≤ 8 * M_all ^ 2 * d₀ := by
            rw [abs_mul]
            calc |pf μ q| * |logQuot (tf μ q) - 1|
                ≤ M_all * (2 * (4 * d₀ * ξ₀ * M_all)) := by
                  gcongr; exact hlq_d.trans (by linarith only [ht.2.1])
              _ = 8 * M_all ^ 2 * d₀ * ξ₀ := by ring
              _ ≤ 8 * M_all ^ 2 * d₀ := mul_le_of_le_one_right (by positivity) hξ₀_le1
          have t2 : |δf q * Prf μ q| ≤ 2 * M_all * d₀ := by
            rw [abs_mul, abs_of_pos hδp]
            calc δf q * |Prf μ q| ≤ (2 * d₀) * M_all := by gcongr
              _ = 2 * M_all * d₀ := by ring
          exact (abs_add_le _ _).trans <| (add_le_add t1 t2).trans <| by
            have hmd : 0 ≤ M_all * d₀ := mul_nonneg hM_all_pos.le hd₀.le
            linarith only [hmd]
        have hlim_bd : 4 * (2 * M_all ^ 2 + M_all) * d₀ ≤ A.k_loc μ₀ / 4 := by
          have hd_l : d₀ ≤ A.k_loc μ₀ / (32 * C_δ * (2 * M_all ^ 2 + M_all)) :=
            hd₀_lim.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have hm := mul_le_mul_of_nonneg_left hd_l (by positivity : 0 ≤ 4 * (2 * M_all ^ 2 + M_all))
          have hne : 2 * M_all ^ 2 + M_all ≠ 0 := by positivity
          have hC_ne : C_δ ≠ 0 := by linarith only [hC_δ]
          have heq : 4 * (2 * M_all ^ 2 + M_all) * (A.k_loc μ₀ / (32 * C_δ * (2 * M_all ^ 2 + M_all))) =
              A.k_loc μ₀ / (8 * C_δ) := by field_simp [hne, hC_ne]; ring
          have hdiv : A.k_loc μ₀ / (8 * C_δ) ≤ A.k_loc μ₀ / 4 :=
            div_le_div_of_nonneg_left hk0.le (by norm_num) (by linarith only [hC_δ])
          linarith only [hm, heq, hdiv]
        rw [abs_mul, abs_of_nonneg hχm.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hχm.2).trans (hbd.trans hlim_bd)
    have hsp : ALf μ q = mcf μ q + χuf μ q * (pf μ q * logQuot (tf μ q) - mcf μ q) := by
      dsimp only [ALf]; ring
    have ha := abs_le.mp hdiff
    rw [hsp]; dsimp only [A_lo, A_hi]
    constructor <;> linarith only [hmc.1, hmc.2, ha.1, ha.2, hk0]
  -- `b`-argument bound `|2 δ ξ₀ E_c A_λ| ≤ 1` globally
  have hbarg_bd : ∀ μ ∈ ball μ₀ δ_m, ∀ q, |2 * δf q * ξ₀ * Ecf q * ALf μ q| ≤ 1 := by
    intro μ hμ q
    have hδp : 0 < δf q := deltaExt_pos d₀ q.1.1
    have hδle : δf q ≤ 2 * d₀ := deltaExt_le hd₀ q.1.1
    have hEm := clampIcc_mem_Icc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 4) q.1.2.1
    have hE_abs : |Ecf q| ≤ 5 / 4 := abs_le.mpr ⟨by linarith only [hEm.1], by linarith only [hEm.2]⟩
    have hA := hAL_range μ hμ q
    have hA_abs : |ALf μ q| ≤ A_hi := by rw [abs_of_pos (lt_of_lt_of_le hA_lo hA.1)]; exact hA.2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hδp, abs_of_pos hξ₀]
    calc 2 * δf q * ξ₀ * |Ecf q| * |ALf μ q|
        ≤ 2 * (2 * d₀) * 1 * (5 / 4) * A_hi := by
          have : ξ₀ ≤ 1 := hξ₀_le1; gcongr
      _ = 5 * d₀ * A_hi := by ring
      _ ≤ 8 * C_δ * d₀ * A_hi := by
          have hdA : 0 ≤ d₀ * A_hi := mul_nonneg hd₀.le (le_trans hA_lo.le hA_hi)
          have h58 : (5 : ℝ) ≤ 8 * C_δ := by linarith only [hC_δ]
          exact (show 5 * (d₀ * A_hi) ≤ (8 * C_δ) * (d₀ * A_hi) from
            mul_le_mul_of_nonneg_right h58 hdA).trans_eq' (by ring) |>.trans_eq (by ring)
      _ ≤ 1 := by
          have hd1 : d₀ ≤ 1 / (8 * C_δ * A_hi) :=
            hd₀_lim.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have hC_pos : 0 < C_δ := lt_of_lt_of_le zero_lt_one hC_δ
          have hA_pos : 0 < A_hi := lt_of_lt_of_le hA_lo hA_hi
          have hm := mul_le_mul_of_nonneg_right hd1 (by positivity : 0 ≤ 8 * C_δ * A_hi)
          have hne : C_δ * A_hi ≠ 0 := (mul_pos hC_pos hA_pos).ne'
          have heq : 1 / (8 * C_δ * A_hi) * (8 * C_δ * A_hi) = 1 := by field_simp [hne]
          rw [heq] at hm
          exact le_of_eq_of_le (by ring) hm
  -- `C^3` regularity and global `C^2` bounds for `Bf` and `Rf`!
  have hBR_cd_bd : ∀ μ ∈ ball μ₀ δ_m,
      ContDiff ℝ 3 (fun q : Three × ℝ => Bf μ q.1 q.2) ∧
      ContDiff ℝ 3 (fun q : Three × ℝ => Rf μ q.1 q.2) ∧
      (∀ y ϑ, ‖Bf μ y ϑ‖ ≤ C_B * (d₀ + ξ₀)) ∧
      (∀ y ϑ, ‖fderiv ℝ (fun q : Three × ℝ => Bf μ q.1 q.2) (y, ϑ)‖ ≤ C_B * (d₀ + ξ₀)) ∧
      (∀ y ϑ, ‖fderiv ℝ (fderiv ℝ (fun q : Three × ℝ => Bf μ q.1 q.2)) (y, ϑ)‖ ≤ C_B * (d₀ + ξ₀)) ∧
      (∀ y ϑ, |Rf μ y ϑ| ≤ C_R * (d₀ + ξ₀)) ∧
      (∀ y ϑ, ‖fderiv ℝ (fun q : Three × ℝ => Rf μ q.1 q.2) (y, ϑ)‖ ≤ C_R * (d₀ + ξ₀)) ∧
      (∀ y ϑ, ‖fderiv ℝ (fderiv ℝ (fun q : Three × ℝ => Rf μ q.1 q.2)) (y, ϑ)‖ ≤ C_R * (d₀ + ξ₀)) := by
    intro μ hμ
    have hμ0_b : μ ∈ ball μ₀ δ_0 := ball_subset_ball hδ_m_0 hμ
    have hpm := hparam_m μ hμ
    obtain ⟨hδ_cd, hδ_0b, hδ_1b, hδ_2b⟩ := hbδ hd₀
    obtain ⟨hχu_cd, hχu_0b, hχu_1b, hχu_2b⟩ := c2_clm_comp_real hLu_n hM_χu.le
      ((bumpIcc_contDiff (A.u0 μ - r_u / 2) (A.u0 μ + r_u / 2) (r_u / 4)).of_le (by simp))
      (by simpa [sub_eq_add_neg] using (hbχu (A.u0 μ)).1)
      (by simpa [sub_eq_add_neg] using (hbχu (A.u0 μ)).2.1)
      (by simpa [sub_eq_add_neg] using (hbχu (A.u0 μ)).2.2)
    obtain ⟨hχb_cd, hχb_0b, hχb_1b, hχb_2b⟩ := c2_clm_comp_real hLu_n hM_χb.le
      ((bumpIcc_contDiff (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2)).of_le (by simp))
      (by simpa [sub_eq_add_neg] using (hbχb (A.u0 μ)).1)
      (by simpa [sub_eq_add_neg] using (hbχb (A.u0 μ)).2.1)
      (by simpa [sub_eq_add_neg] using (hbχb (A.u0 μ)).2.2)
    have hEc_all := c2_clm_comp_real hLE_n hM_Ec_nn
      ((clampIcc_contDiff 0 1 (1 / 4)).of_le (by simp))
      (fun t => by
        have hm := clampIcc_mem_Icc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 4) t
        exact (abs_le.mpr ⟨by linarith only [hm.1], by linarith only [hm.2]⟩).trans (le_max_left _ _))
      (fun t => by
        rw [(clampIcc_hasDerivAt 0 1 (1 / 4) t).deriv]
        exact (by simpa using (hbEc_b 0).1 t : |bumpIcc 0 1 (1 / 4) t| ≤ M_Ec_b).trans (le_max_right _ _))
      (fun t => by
        rw [show deriv (clampIcc 0 1 (1 / 4)) = bumpIcc 0 1 (1 / 4) from funext fun s => (clampIcc_hasDerivAt 0 1 (1 / 4) s).deriv]
        exact (by simpa using (hbEc_b 0).2.1 t : |deriv (bumpIcc 0 1 (1 / 4)) t| ≤ M_Ec_b).trans (le_max_right _ _))
    have huc_all := c2_clm_comp_real hLu_n hM_uc_nn
      ((clampIcc_contDiff (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2)).of_le (by simp))
      (fun t => by
        have hm := clampIcc_mem_Icc (by linarith only [hr_u] : A.u0 μ - r_u ≤ A.u0 μ + r_u) (half_pos hr_u) t
        have h1 := abs_add_le (clampIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) t - A.u0 μ) (A.u0 μ)
        rw [sub_add_cancel] at h1
        have h2 : |clampIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) t - A.u0 μ| ≤ r_u + r_u / 2 :=
          abs_le.mpr ⟨by linarith only [hm.1], by linarith only [hm.2]⟩
        exact (show |clampIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) t| ≤ u_bd by
          dsimp only [u_bd]; linarith only [h1, h2, hpm.2.1]).trans (le_max_left _ _))
      (fun t => by
        rw [(clampIcc_hasDerivAt _ _ _ t).deriv]
        have h_b : |bumpIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) t| ≤ M_uc_b := by
          simpa [sub_eq_add_neg] using (hbuc_b (A.u0 μ)).1 t
        exact h_b.trans (le_max_right _ _))
      (fun t => by
        rw [show deriv (clampIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2)) = bumpIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2)
          from funext fun s => (clampIcc_hasDerivAt _ _ _ s).deriv]
        have h_b : |deriv (bumpIcc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2)) t| ≤ M_uc_b := by
          simpa [sub_eq_add_neg] using (hbuc_b (A.u0 μ)).2.1 t
        exact h_b.trans (le_max_right _ _))
    have hθc_all := c2_clm_comp_real hLθ_n hM_θc_nn
      ((clampIcc_contDiff (-r_ϑ) r_ϑ (r_ϑ / 2)).of_le (by simp))
      (fun t => by
        have hm := clampIcc_mem_Icc (by linarith only [hr_ϑ] : -r_ϑ ≤ r_ϑ) (half_pos hr_ϑ) t
        exact (abs_le.mpr ⟨by linarith only [hm.1], by linarith only [hm.2]⟩).trans (le_max_left _ _))
      (fun t => by
        rw [(clampIcc_hasDerivAt (-r_ϑ) r_ϑ (r_ϑ / 2) t).deriv]
        have h_b : |bumpIcc (-r_ϑ) r_ϑ (r_ϑ / 2) t| ≤ M_θc_b := by
          simpa using (hbθc_b 0).1 t
        exact h_b.trans (le_max_right _ _))
      (fun t => by
        rw [show deriv (clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2)) = bumpIcc (-r_ϑ) r_ϑ (r_ϑ / 2)
          from funext fun s => (clampIcc_hasDerivAt _ _ _ s).deriv]
        have h_b : |deriv (bumpIcc (-r_ϑ) r_ϑ (r_ϑ / 2)) t| ≤ M_θc_b := by
          simpa using (hbθc_b 0).2.1 t
        exact h_b.trans (le_max_right _ _))
    -- `pf, gf, Qrf`
    obtain ⟨hp_cd, hp_0, hp_1, hp_2⟩ := hbp d₀ hd₀ h2d₀_max ξ₀ hξ₀ hξ₀_le1 μ hμ0_b
    obtain ⟨hg_cd, hg_0, hg_1, hg_2⟩ := hbg d₀ hd₀ h2d₀_max ξ₀ hξ₀ hξ₀_le1 μ hμ0_b
    obtain ⟨hQ_cd, hQ_0, hQ_1, hQ_2⟩ := hbQr d₀ hd₀ h2d₀_max ξ₀ hξ₀ hξ₀_le1 μ hμ0_b
    have hMp_le : Mp ≤ M_all := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hMg_le : Mg ≤ M_all := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hMQ_le : MQr ≤ M_all := (le_max_left _ _).trans (le_max_right _ _)
    -- `mcf`
    have hmc_cd : ContDiff ℝ 3 (mcf μ) :=
      (contDiff_const.sub (contDiff_const.mul (huc_all.1.sub contDiff_const))).add hθc_all.1
    have hmc_sub_cd : ContDiff ℝ 2 (fun q => -e (A.a μ) * (ucf μ q - A.u0 μ)) :=
      contDiff_const.mul ((huc_all.1.of_le (by norm_num)).sub contDiff_const)
    have hmc_sub_b : (∀ q, |-e (A.a μ) * (ucf μ q - A.u0 μ)| ≤ e_bd * (3 * r_u / 2 + M_uc)) ∧
        (∀ q, ‖fderiv ℝ (fun q => -e (A.a μ) * (ucf μ q - A.u0 μ)) q‖ ≤ e_bd * (3 * r_u / 2 + M_uc)) ∧
        (∀ q, ‖fderiv ℝ (fderiv ℝ (fun q => -e (A.a μ) * (ucf μ q - A.u0 μ))) q‖ ≤ e_bd * (3 * r_u / 2 + M_uc)) := by
      have hsh_cd : ContDiff ℝ 2 (fun q => ucf μ q - A.u0 μ) := (huc_all.1.of_le (by norm_num)).sub contDiff_const
      have hsh0 : ∀ q, |ucf μ q - A.u0 μ| ≤ 3 * r_u / 2 + M_uc := fun q => by
        have hm := clampIcc_mem_Icc (by linarith only [hr_u] : A.u0 μ - r_u ≤ A.u0 μ + r_u) (half_pos hr_u) q.1.2.2
        have hbd : |ucf μ q - A.u0 μ| ≤ 3 * r_u / 2 :=
          abs_le.mpr ⟨by linarith only [hm.1], by linarith only [hm.2]⟩
        linarith only [hbd, hM_uc_nn]
      have hsh1 : ∀ q, ‖fderiv ℝ (fun r => ucf μ r - A.u0 μ) q‖ ≤ 3 * r_u / 2 + M_uc := fun q => by
        rw [fderiv_sub_const]; exact (huc_all.2.2.1 q).trans (by linarith only [hr_u])
      have hsh2 : ∀ q, ‖fderiv ℝ (fderiv ℝ (fun r => ucf μ r - A.u0 μ)) q‖ ≤ 3 * r_u / 2 + M_uc := fun q => by
        have hfeq : fderiv ℝ (fun r => ucf μ r - A.u0 μ) = fderiv ℝ (ucf μ) :=
          funext fun r => fderiv_sub_const _
        rw [hfeq]; exact (huc_all.2.2.2 q).trans (by linarith only [hr_u])
      have hmul := c2_const_mul_bound (c := -e (A.a μ)) (by positivity : 0 ≤ 3 * r_u / 2 + M_uc)
        hsh_cd hsh0 hsh1 hsh2
      have hce : |-e (A.a μ)| ≤ e_bd := by rw [abs_neg]; exact hpm.1
      have hnn : 0 ≤ 3 * r_u / 2 + M_uc := by positivity
      exact ⟨fun q => (hmul.2.1 q).trans (mul_le_mul_of_nonneg_right hce hnn),
             fun q => (hmul.2.2.1 q).trans (mul_le_mul_of_nonneg_right hce hnn),
             fun q => (hmul.2.2.2 q).trans (mul_le_mul_of_nonneg_right hce hnn)⟩
    have hmc_0 : ∀ q, |mcf μ q| ≤ M_mc := fun q => by
      have hm := hmc_range μ hμ q
      rw [abs_of_pos (lt_of_lt_of_le (half_pos hk0) hm.1)]
      exact hm.2.trans (by dsimp [M_mc]; nlinarith only [he_bd, hr_u, hM_uc_nn, hM_θc_nn])
    have hmc_1 : ∀ q, ‖fderiv ℝ (mcf μ) q‖ ≤ M_mc := fun q => by
      have heq : mcf μ = fun r => A.k_loc μ + (-e (A.a μ) * (ucf μ r - A.u0 μ) + θcf r) := funext fun r => by
        dsimp [mcf, m0]; ring
      rw [heq, fderiv_const_add]
      have ha := c2_add_bound hmc_sub_cd (hθc_all.1.of_le (by norm_num))
        hmc_sub_b.1 hmc_sub_b.2.1 hmc_sub_b.2.2 hθc_all.2.1 hθc_all.2.2.1 hθc_all.2.2.2
      exact (ha.2.2.1 q).trans (by dsimp [M_mc]; linarith only [hk0])
    have hmc_2 : ∀ q, ‖fderiv ℝ (fderiv ℝ (mcf μ)) q‖ ≤ M_mc := fun q => by
      have heq : mcf μ = fun r => A.k_loc μ + (-e (A.a μ) * (ucf μ r - A.u0 μ) + θcf r) := funext fun r => by
        dsimp [mcf, m0]; ring
      have hfd_eq : fderiv ℝ (mcf μ) = fderiv ℝ (fun r => -e (A.a μ) * (ucf μ r - A.u0 μ) + θcf r) :=
        funext fun r => by rw [heq, fderiv_const_add]
      rw [hfd_eq]
      have ha := c2_add_bound hmc_sub_cd (hθc_all.1.of_le (by norm_num))
        hmc_sub_b.1 hmc_sub_b.2.1 hmc_sub_b.2.2 hθc_all.2.1 hθc_all.2.2.1 hθc_all.2.2.2
      exact (ha.2.2.2 q).trans (by dsimp [M_mc]; linarith only [hk0])
    -- `tf = δf * (ξ₀ * Ecf * pf)`
    have hEp_b := c2_mul_bound hM_Ec_nn hM_all_pos.le
      (hEc_all.1.of_le (by norm_num)) (hp_cd.of_le (by norm_num))
      hEc_all.2.1 hEc_all.2.2.1 hEc_all.2.2.2
      (fun q => (hp_0 q).trans hMp_le) (fun q => (hp_1 q).trans hMp_le) (fun q => (hp_2 q).trans hMp_le)
    have htf_cd3 : ContDiff ℝ 3 (tf μ) :=
      ((hδ_cd.mul contDiff_const).mul hEc_all.1).mul hp_cd
    have htf_b := c2_mul_bound (by positivity : 0 ≤ C_δ * d_lim) (by positivity : 0 ≤ 4 * M_Ec * M_all)
      (hδ_cd.of_le (by norm_num)) ((hEc_all.1.mul hp_cd).of_le (by norm_num))
      (fun q => (hδ_0b q).trans (mul_le_mul_of_nonneg_left hd₀_lim (by linarith only [hC_δ])))
      (fun q => (hδ_1b q).trans (mul_le_mul_of_nonneg_left hd₀_lim (by linarith only [hC_δ])))
      (fun q => (hδ_2b q).trans (mul_le_mul_of_nonneg_left hd₀_lim (by linarith only [hC_δ])))
      hEp_b.1 hEp_b.2.1 hEp_b.2.2
    have htf_eq_sm : tf μ = fun q => ξ₀ * (δf q * (Ecf q * pf μ q)) := funext fun q => by dsimp [tf]; ring
    have htf_sm_b := c2_const_mul_bound (c := ξ₀) (by positivity : 0 ≤ M_t)
      (by exact (hδ_cd.mul (hEc_all.1.mul hp_cd)).of_le (by norm_num))
      htf_b.1 htf_b.2.1 htf_b.2.2
    have htf_1 : ∀ q, ‖fderiv ℝ (tf μ) q‖ ≤ M_t := fun q => by
      rw [htf_eq_sm]; exact (htf_sm_b.2.2.1 q).trans (by rw [abs_of_pos hξ₀]; exact mul_le_of_le_one_left hM_t_nn hξ₀_le1)
    have htf_2 : ∀ q, ‖fderiv ℝ (fderiv ℝ (tf μ)) q‖ ≤ M_t := fun q => by
      rw [htf_eq_sm]; exact (htf_sm_b.2.2.2 q).trans (by rw [abs_of_pos hξ₀]; exact mul_le_of_le_one_left hM_t_nn hξ₀_le1)
    -- `logQuot (tf μ q)` and `(1 - tf μ q)⁻¹`
    have hlq_cd3 : ContDiff ℝ 3 (fun q => logQuot (tf μ q)) :=
      contDiff_iff_contDiffAt.mpr fun q => by
        have ha := abs_le.mp (htf_tight μ hμ q).1
        have hmem : tf μ q ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
        exact ((logQuot_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds hmem)).of_le
          (by simp)).comp q htf_cd3.contDiffAt
    have hlq_b := c2_comp_on_Icc (r := (1 / 2 : ℝ)) (by norm_num) hM_lq.le hM_t_nn
      ((logQuot_contDiffOn.of_le (by simp)).mono subset_rfl)
      (htf_cd3.of_le (by norm_num))
      (fun q => abs_le.mp (htf_tight μ hμ q).1)
      (fun t ht => (hblq t ht).1) (fun t ht => (hblq t ht).2.1) (fun t ht => (hblq t ht).2.2)
      htf_1 htf_2
    have hinv_cd3 : ContDiff ℝ 3 (fun q => (1 - tf μ q)⁻¹) :=
      (contDiff_const.sub htf_cd3).inv fun q => by
        have ha := (abs_le.mp (htf_tight μ hμ q).1).2; linarith only [ha]
    have hinv_b := c2_comp_on_Icc (r := (1 / 2 : ℝ)) (by norm_num) hM_inv.le hM_t_nn
      c2_inv_one_sub_cd (htf_cd3.of_le (by norm_num))
      (fun q => abs_le.mp (htf_tight μ hμ q).1)
      (fun t ht => (hbinv t ht).1) (fun t ht => (hbinv t ht).2.1) (fun t ht => (hbinv t ht).2.2)
      htf_1 htf_2
    -- `1 - χuf`
    have h1χu_cd : ContDiff ℝ 3 (fun q => 1 - χuf μ q) := contDiff_const.sub hχu_cd
    have h1χu_b : (∀ q, |1 - χuf μ q| ≤ M_1χu) ∧
        (∀ q, ‖fderiv ℝ (fun q => 1 - χuf μ q) q‖ ≤ M_1χu) ∧
        (∀ q, ‖fderiv ℝ (fderiv ℝ (fun q => 1 - χuf μ q)) q‖ ≤ M_1χu) := by
      refine ⟨fun q => (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (hχu_0b q) 1),
        fun q => by
          rw [fderiv_const_sub, norm_neg]
          exact (hχu_1b q).trans (show M_χu ≤ 1 + M_χu by linarith only []),
        fun q => by
          have hfeq : fderiv ℝ (fun q => 1 - χuf μ q) = fun q => -fderiv ℝ (χuf μ) q :=
            funext fun r => fderiv_const_sub _
          have hfd2 : fderiv ℝ (fun q => -fderiv ℝ (χuf μ) q) q = -fderiv ℝ (fderiv ℝ (χuf μ)) q :=
            (((hχu_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) q).hasFDerivAt.neg).fderiv
          rw [hfeq, hfd2]
          refine ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hM_χu]) fun v => ?_
          change ‖-(fderiv ℝ (fderiv ℝ (χuf μ)) q v)‖ ≤ M_1χu * ‖v‖
          rw [norm_neg]
          exact (ContinuousLinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right ((hχu_2b q).trans (show M_χu ≤ 1 + M_χu by linarith only [])) (norm_nonneg v))⟩
    -- `ALf`
    have hM_lq_le : M_lq ≤ M_lq_c := by
      have h1 : (1 : ℝ) ≤ M_t ^ 2 + M_t + 1 := by nlinarith only [hM_t_nn]
      exact (mul_one M_lq).symm.trans_le (mul_le_mul_of_nonneg_left h1 hM_lq.le)
    have hM_lq_t_le : M_lq * M_t ≤ M_lq_c :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hM_t_nn] : M_t ≤ M_t ^ 2 + M_t + 1) hM_lq.le
    have hM_lq_2_le : M_lq * (M_t ^ 2 + M_t) ≤ M_lq_c :=
      mul_le_mul_of_nonneg_left (by linarith only [] : M_t ^ 2 + M_t ≤ M_t ^ 2 + M_t + 1) hM_lq.le
    have hplq_b := c2_mul_bound hM_all_pos.le hM_lq_c_nn
      (hp_cd.of_le (by norm_num)) hlq_b.1
      (fun q => (hp_0 q).trans hMp_le) (fun q => (hp_1 q).trans hMp_le) (fun q => (hp_2 q).trans hMp_le)
      (fun q => (hlq_b.2.1 q).trans hM_lq_le) (fun q => (hlq_b.2.2.1 q).trans hM_lq_t_le)
      (fun q => (hlq_b.2.2.2 q).trans hM_lq_2_le)
    have hA_t1 := c2_mul_bound hM_1χu_nn hM_mc_nn
      (h1χu_cd.of_le (by norm_num)) (hmc_cd.of_le (by norm_num))
      h1χu_b.1 h1χu_b.2.1 h1χu_b.2.2 hmc_0 hmc_1 hmc_2
    have hA_t2 := c2_mul_bound hM_χu.le (mul_nonneg (mul_nonneg (by norm_num) hM_all_pos.le) hM_lq_c_nn)
      (hχu_cd.of_le (by norm_num)) ((hp_cd.mul hlq_cd3).of_le (by norm_num))
      hχu_0b hχu_1b hχu_2b hplq_b.1 hplq_b.2.1 hplq_b.2.2
    have hAL_cd3 : ContDiff ℝ 3 (ALf μ) := (h1χu_cd.mul hmc_cd).add (hχu_cd.mul (hp_cd.mul hlq_cd3))
    have hAL_b := c2_add_bound
      ((h1χu_cd.mul hmc_cd).of_le (by norm_num)) ((hχu_cd.mul (hp_cd.mul hlq_cd3)).of_le (by norm_num))
      hA_t1.1 hA_t1.2.1 hA_t1.2.2 hA_t2.1 hA_t2.2.1 hA_t2.2.2
    -- `BLf`
    have hEA_b := c2_mul_bound hM_Ec_nn hM_A_nn
      (hEc_all.1.of_le (by norm_num)) (hAL_cd3.of_le (by norm_num))
      hEc_all.2.1 hEc_all.2.2.1 hEc_all.2.2.2 hAL_b.2.1 hAL_b.2.2.1 hAL_b.2.2.2
    have hBL_cd3 : ContDiff ℝ 3 (BLf μ) := (contDiff_const.mul hEc_all.1).mul hAL_cd3
    have hM_bL_nn : 0 ≤ M_bL := mul_nonneg (mul_nonneg (by norm_num) hM_Ec_nn) hM_A_nn
    have hBL_sm := c2_const_mul_bound (c := -ξ₀) hM_bL_nn
      ((hEc_all.1.mul hAL_cd3).of_le (by norm_num)) hEA_b.1 hEA_b.2.1 hEA_b.2.2
    have hBL_eq : BLf μ = fun q => (-ξ₀) * (Ecf q * ALf μ q) := funext fun q => by dsimp [BLf]; ring
    have hBL_b : (∀ q, |BLf μ q| ≤ C_B * ξ₀) ∧
        (∀ q, ‖fderiv ℝ (BLf μ) q‖ ≤ C_B * ξ₀) ∧
        (∀ q, ‖fderiv ℝ (fderiv ℝ (BLf μ)) q‖ ≤ C_B * ξ₀) := by
      have hM_le : M_bL ≤ C_B := (le_max_left _ _).trans (le_max_left _ _)
      have hstep : |(-ξ₀)| * M_bL ≤ C_B * ξ₀ := by
        rw [abs_neg, abs_of_pos hξ₀]
        exact (mul_le_mul_of_nonneg_left hM_le hξ₀.le).trans_eq (mul_comm _ _)
      exact ⟨fun q => by rw [hBL_eq]; exact (hBL_sm.2.1 q).trans hstep,
             fun q => by rw [hBL_eq]; exact (hBL_sm.2.2.1 q).trans hstep,
             fun q => by rw [hBL_eq]; exact (hBL_sm.2.2.2 q).trans hstep⟩
    -- `BEf`
    have hCδ_dlim_nn : 0 ≤ C_δ * d_lim := mul_nonneg (by linarith only [hC_δ]) hd_lim.le
    have hδEA_nn : 0 ≤ 4 * (C_δ * d_lim) * (4 * M_Ec * M_A) :=
      mul_nonneg (mul_nonneg (by norm_num) hCδ_dlim_nn) hM_bL_nn
    have hbarg_cd3 : ContDiff ℝ 3 (fun q => 2 * δf q * ξ₀ * Ecf q * ALf μ q) :=
      (((contDiff_const.mul hδ_cd).mul contDiff_const).mul hEc_all.1).mul hAL_cd3
    have hδEA_b := c2_mul_bound hCδ_dlim_nn hM_bL_nn
      (hδ_cd.of_le (by norm_num)) ((hEc_all.1.mul hAL_cd3).of_le (by norm_num))
      (fun q => (hδ_0b q).trans (mul_le_mul_of_nonneg_left hd₀_lim (by linarith only [hC_δ])))
      (fun q => (hδ_1b q).trans (mul_le_mul_of_nonneg_left hd₀_lim (by linarith only [hC_δ])))
      (fun q => (hδ_2b q).trans (mul_le_mul_of_nonneg_left hd₀_lim (by linarith only [hC_δ])))
      hEA_b.1 hEA_b.2.1 hEA_b.2.2
    have hbarg_sm := c2_const_mul_bound (c := 2 * ξ₀) hδEA_nn
      ((hδ_cd.mul (hEc_all.1.mul hAL_cd3)).of_le (by norm_num)) hδEA_b.1 hδEA_b.2.1 hδEA_b.2.2
    have hbarg_eq : (fun q => 2 * δf q * ξ₀ * Ecf q * ALf μ q) =
        fun q => (2 * ξ₀) * (δf q * (Ecf q * ALf μ q)) := funext fun q => by ring
    have hbarg_1 : ∀ q, ‖fderiv ℝ (fun q => 2 * δf q * ξ₀ * Ecf q * ALf μ q) q‖ ≤ M_b_arg := fun q => by
      rw [hbarg_eq]; refine (hbarg_sm.2.2.1 q).trans ?_
      rw [abs_of_pos (mul_pos (by norm_num) hξ₀)]
      calc 2 * ξ₀ * (4 * (C_δ * d_lim) * (4 * M_Ec * M_A))
          ≤ 2 * 1 * (4 * (C_δ * d_lim) * (4 * M_Ec * M_A)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hξ₀_le1]) hδEA_nn
        _ = M_b_arg := by dsimp [M_b_arg]; ring
    have hbarg_2 : ∀ q, ‖fderiv ℝ (fderiv ℝ (fun q => 2 * δf q * ξ₀ * Ecf q * ALf μ q)) q‖ ≤ M_b_arg := fun q => by
      rw [hbarg_eq]; refine (hbarg_sm.2.2.2 q).trans ?_
      rw [abs_of_pos (mul_pos (by norm_num) hξ₀)]
      calc 2 * ξ₀ * (4 * (C_δ * d_lim) * (4 * M_Ec * M_A))
          ≤ 2 * 1 * (4 * (C_δ * d_lim) * (4 * M_Ec * M_A)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hξ₀_le1]) hδEA_nn
        _ = M_b_arg := by dsimp [M_b_arg]; ring
    have hbc_cd3 : ContDiff ℝ 3 (fun q => b (2 * δf q * ξ₀ * Ecf q * ALf μ q)) :=
      (b_contDiff.of_le (by simp : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞)).comp hbarg_cd3
    have hbc_b := c2_comp_on_Icc (a := 2) (r := 1) (by norm_num) hM_b.le hM_b_arg_nn
      ((b_contDiff.of_le (by simp)).contDiffOn)
      (hbarg_cd3.of_le (by norm_num))
      (fun q => abs_le.mp (hbarg_bd μ hμ q))
      (fun t ht => (hbb t ht).1) (fun t ht => (hbb t ht).2.1) (fun t ht => (hbb t ht).2.2)
      hbarg_1 hbarg_2
    have hM_b_le : M_b ≤ M_b_c := by
      have h1 : (1 : ℝ) ≤ M_b_arg ^ 2 + M_b_arg + 1 := by nlinarith only [hM_b_arg_nn]
      exact (mul_one M_b).symm.trans_le (mul_le_mul_of_nonneg_left h1 hM_b.le)
    have hM_b_t_le : M_b * M_b_arg ≤ M_b_c :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hM_b_arg_nn] : M_b_arg ≤ M_b_arg ^ 2 + M_b_arg + 1) hM_b.le
    have hM_b_2_le : M_b * (M_b_arg ^ 2 + M_b_arg) ≤ M_b_c :=
      mul_le_mul_of_nonneg_left (by linarith only [] : M_b_arg ^ 2 + M_b_arg ≤ M_b_arg ^ 2 + M_b_arg + 1) hM_b.le
    have hE2_b := c2_mul_bound hM_Ec_nn hM_Ec_nn
      (hEc_all.1.of_le (by norm_num)) (hEc_all.1.of_le (by norm_num))
      hEc_all.2.1 hEc_all.2.2.1 hEc_all.2.2.2 hEc_all.2.1 hEc_all.2.2.1 hEc_all.2.2.2
    have h4Ec2_nn : 0 ≤ 4 * M_Ec * M_Ec := mul_nonneg (mul_nonneg (by norm_num) hM_Ec_nn) hM_Ec_nn
    have hE2A_nn : 0 ≤ 4 * (4 * M_Ec * M_Ec) * M_A := mul_nonneg (mul_nonneg (by norm_num) h4Ec2_nn) hM_A_nn
    have hE2Ab_nn : 0 ≤ 4 * (4 * (4 * M_Ec * M_Ec) * M_A) * M_b_c :=
      mul_nonneg (mul_nonneg (by norm_num) hE2A_nn) hM_b_c_nn
    have hE2A_b := c2_mul_bound h4Ec2_nn hM_A_nn
      ((hEc_all.1.mul hEc_all.1).of_le (by norm_num)) (hAL_cd3.of_le (by norm_num))
      hE2_b.1 hE2_b.2.1 hE2_b.2.2 hAL_b.2.1 hAL_b.2.2.1 hAL_b.2.2.2
    have hE2Ab_b := c2_mul_bound hE2A_nn hM_b_c_nn
      (((hEc_all.1.mul hEc_all.1).mul hAL_cd3).of_le (by norm_num)) hbc_b.1
      hE2A_b.1 hE2A_b.2.1 hE2A_b.2.2 (fun q => (hbc_b.2.1 q).trans hM_b_le)
      (fun q => (hbc_b.2.2.1 q).trans hM_b_t_le) (fun q => (hbc_b.2.2.2 q).trans hM_b_2_le)
    have hBE_cd3 : ContDiff ℝ 3 (BEf μ) :=
      (((contDiff_const.mul (hEc_all.1.pow 2)).mul hAL_cd3).mul hbc_cd3)
    have hBE_eq : BEf μ = fun q => (2 * ξ₀) * (((Ecf q * Ecf q) * ALf μ q) * b (2 * δf q * ξ₀ * Ecf q * ALf μ q)) :=
      funext fun q => by dsimp [BEf]; ring
    have hBE_sm := c2_const_mul_bound (c := 2 * ξ₀) hE2Ab_nn
      ((((hEc_all.1.mul hEc_all.1).mul hAL_cd3).mul hbc_cd3).of_le (by norm_num))
      hE2Ab_b.1 hE2Ab_b.2.1 hE2Ab_b.2.2
    have hBE_b : (∀ q, |BEf μ q| ≤ C_B * ξ₀) ∧
        (∀ q, ‖fderiv ℝ (BEf μ) q‖ ≤ C_B * ξ₀) ∧
        (∀ q, ‖fderiv ℝ (fderiv ℝ (BEf μ)) q‖ ≤ C_B * ξ₀) := by
      have hM_le : M_bE ≤ C_B := (le_max_right _ _).trans (le_max_left _ _)
      have hstep : |2 * ξ₀| * (4 * (4 * (4 * M_Ec * M_Ec) * M_A) * M_b_c) ≤ C_B * ξ₀ := by
        rw [abs_of_pos (mul_pos (by norm_num) hξ₀)]
        exact (mul_le_mul_of_nonneg_right hM_le hξ₀.le).trans_eq' (by dsimp [M_bE]; ring)
      exact ⟨fun q => by rw [hBE_eq]; exact (hBE_sm.2.1 q).trans hstep,
             fun q => by rw [hBE_eq]; exact (hBE_sm.2.2.1 q).trans hstep,
             fun q => by rw [hBE_eq]; exact (hBE_sm.2.2.2 q).trans hstep⟩
    -- `Buf`
    have huc_mc_b := c2_mul_bound hM_uc_nn hM_mc_nn
      (huc_all.1.of_le (by norm_num)) (hmc_cd.of_le (by norm_num))
      huc_all.2.1 huc_all.2.2.1 huc_all.2.2.2 hmc_0 hmc_1 hmc_2
    have huc_mc_v_b := c2_add_bound (g := fun _ : Three × ℝ => -v (A.a μ))
      ((huc_all.1.mul hmc_cd).of_le (by norm_num)) contDiff_const
      huc_mc_b.1 huc_mc_b.2.1 huc_mc_b.2.2
      (fun _ => (abs_neg (v (A.a μ))).le)
      (fun _ => by
        rw [fderiv_const_apply]
        exact ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => by
          simp only [ContinuousLinearMap.zero_apply, norm_zero]
          exact mul_nonneg (abs_nonneg _) (norm_nonneg v))
      (fun _ => by
        have hfc : fderiv ℝ (fun _ : Three × ℝ => -v (A.a μ)) = fun _ => 0 :=
          funext fun _ => fderiv_const_apply _
        rw [hfc, fderiv_const_apply]
        exact ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => by
          simp only [ContinuousLinearMap.zero_apply, norm_zero]
          exact mul_nonneg (abs_nonneg _) (norm_nonneg v))
    have hM_u1_nn : 0 ≤ 4 * M_uc * M_mc + v_bd :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_uc_nn) hM_mc_nn) (by linarith only [hv_bd])
    have hu_t1 := c2_mul_bound hM_1χu_nn hM_u1_nn
      (h1χu_cd.of_le (by norm_num))
      (((huc_all.1.mul hmc_cd).add (contDiff_const (c := -v (A.a μ)))).of_le (by norm_num))
      h1χu_b.1 h1χu_b.2.1 h1χu_b.2.2
      (fun q => (huc_mc_v_b.2.1 q).trans (add_le_add le_rfl hpm.2.2))
      (fun q => (huc_mc_v_b.2.2.1 q).trans (add_le_add le_rfl hpm.2.2))
      (fun q => (huc_mc_v_b.2.2.2 q).trans (add_le_add le_rfl hpm.2.2))
    have huc_p_b := c2_mul_bound hM_uc_nn hM_all_pos.le
      (huc_all.1.of_le (by norm_num)) (hp_cd.of_le (by norm_num))
      huc_all.2.1 huc_all.2.2.1 huc_all.2.2.2
      (fun q => (hp_0 q).trans hMp_le) (fun q => (hp_1 q).trans hMp_le) (fun q => (hp_2 q).trans hMp_le)
    have huc_p_g_b := c2_add_bound ((huc_all.1.mul hp_cd).of_le (by norm_num)) (hg_cd.of_le (by norm_num)).neg
      huc_p_b.1 huc_p_b.2.1 huc_p_b.2.2
      (fun q => by rw [abs_neg]; exact (hg_0 q).trans hMg_le)
      (fun q => by
        have hfd1 : fderiv ℝ (fun r => -gf μ r) q = -fderiv ℝ (gf μ) q :=
          ((hg_cd.differentiable (by norm_num) q).hasFDerivAt.neg).fderiv
        rw [hfd1, norm_neg]; exact (hg_1 q).trans hMg_le)
      (fun q => by
        have hfeq : fderiv ℝ (fun r => -gf μ r) = fun r => -fderiv ℝ (gf μ) r :=
          funext fun r => ((hg_cd.differentiable (by norm_num) r).hasFDerivAt.neg).fderiv
        have hfd2 : fderiv ℝ (fun r => -fderiv ℝ (gf μ) r) q = -fderiv ℝ (fderiv ℝ (gf μ)) q :=
          (((hg_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) q).hasFDerivAt.neg).fderiv
        rw [hfeq, hfd2]
        refine ContinuousLinearMap.opNorm_le_bound _ hM_all_pos.le fun v => ?_
        change ‖-(fderiv ℝ (fderiv ℝ (gf μ)) q v)‖ ≤ M_all * ‖v‖
        rw [norm_neg]
        exact (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right ((hg_2 q).trans hMg_le) (norm_nonneg v)))
    have hM_inv_le : M_inv ≤ M_inv_c := by
      have h1 : (1 : ℝ) ≤ M_t ^ 2 + M_t + 1 := by nlinarith only [hM_t_nn]
      exact (mul_one M_inv).symm.trans_le (mul_le_mul_of_nonneg_left h1 hM_inv.le)
    have hM_inv_t_le : M_inv * M_t ≤ M_inv_c :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hM_t_nn] : M_t ≤ M_t ^ 2 + M_t + 1) hM_inv.le
    have hM_inv_2_le : M_inv * (M_t ^ 2 + M_t) ≤ M_inv_c :=
      mul_le_mul_of_nonneg_left (by linarith only [] : M_t ^ 2 + M_t ≤ M_t ^ 2 + M_t + 1) hM_inv.le
    have hM_ug_nn : 0 ≤ 4 * M_uc * M_all + M_all :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_uc_nn) hM_all_pos.le) hM_all_pos.le
    have hM_fr_nn : 0 ≤ 4 * (4 * M_uc * M_all + M_all) * M_inv_c :=
      mul_nonneg (mul_nonneg (by norm_num) hM_ug_nn) hM_inv_c_nn
    have hM_uin_nn : 0 ≤ 4 * M_1χu * (4 * M_uc * M_mc + v_bd) + 4 * M_χu * (4 * (4 * M_uc * M_all + M_all) * M_inv_c) :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_1χu_nn) hM_u1_nn)
        (mul_nonneg (mul_nonneg (by norm_num) hM_χu.le) hM_fr_nn)
    have hfrac_b := c2_mul_bound hM_ug_nn hM_inv_c_nn
      (((huc_all.1.mul hp_cd).sub hg_cd).of_le (by norm_num)) hinv_b.1
      (by simpa [sub_eq_add_neg] using huc_p_g_b.2.1)
      (by simpa [sub_eq_add_neg] using huc_p_g_b.2.2.1)
      (by simpa [sub_eq_add_neg] using huc_p_g_b.2.2.2)
      (fun q => (hinv_b.2.1 q).trans hM_inv_le) (fun q => (hinv_b.2.2.1 q).trans hM_inv_t_le)
      (fun q => (hinv_b.2.2.2 q).trans hM_inv_2_le)
    have hu_t2 := c2_mul_bound hM_χu.le hM_fr_nn
      (hχu_cd.of_le (by norm_num)) ((((huc_all.1.mul hp_cd).sub hg_cd).mul hinv_cd3).of_le (by norm_num))
      hχu_0b hχu_1b hχu_2b hfrac_b.1 hfrac_b.2.1 hfrac_b.2.2
    have hu_in_cd3 : ContDiff ℝ 3 (fun q => (1 - χuf μ q) * (ucf μ q * mcf μ q + -v (A.a μ)) +
        χuf μ q * ((ucf μ q * pf μ q - gf μ q) * (1 - tf μ q)⁻¹)) :=
      (h1χu_cd.mul ((huc_all.1.mul hmc_cd).add (contDiff_const (c := -v (A.a μ))))).add
        (hχu_cd.mul (((huc_all.1.mul hp_cd).sub hg_cd).mul hinv_cd3))
    have hu_in_b := c2_add_bound
      ((h1χu_cd.mul ((huc_all.1.mul hmc_cd).add (contDiff_const (c := -v (A.a μ))))).of_le (by norm_num))
      ((hχu_cd.mul (((huc_all.1.mul hp_cd).sub hg_cd).mul hinv_cd3)).of_le (by norm_num))
      hu_t1.1 hu_t1.2.1 hu_t1.2.2 hu_t2.1 hu_t2.2.1 hu_t2.2.2
    have hE_uin_b := c2_mul_bound hM_Ec_nn hM_uin_nn
      (hEc_all.1.of_le (by norm_num)) (hu_in_cd3.of_le (by norm_num))
      hEc_all.2.1 hEc_all.2.2.1 hEc_all.2.2.2
      hu_in_b.2.1 hu_in_b.2.2.1 hu_in_b.2.2.2
    have hBu_eq : Buf μ = fun q => ξ₀ * (Ecf q * ((1 - χuf μ q) * (ucf μ q * mcf μ q + -v (A.a μ)) +
        χuf μ q * ((ucf μ q * pf μ q - gf μ q) * (1 - tf μ q)⁻¹))) := funext fun q => by dsimp [Buf]; ring
    have hBu_cd3 : ContDiff ℝ 3 (Buf μ) := by
      rw [hBu_eq]
      exact contDiff_const.mul (hEc_all.1.mul hu_in_cd3)
    have hBu_sm := c2_const_mul_bound (c := ξ₀) hM_bu_nn
      ((hEc_all.1.mul hu_in_cd3).of_le (by norm_num)) hE_uin_b.1 hE_uin_b.2.1 hE_uin_b.2.2
    have hBu_b_raw : (∀ q, |Buf μ q| ≤ M_bu * ξ₀) ∧
        (∀ q, ‖fderiv ℝ (Buf μ) q‖ ≤ M_bu * ξ₀) ∧
        (∀ q, ‖fderiv ℝ (fderiv ℝ (Buf μ)) q‖ ≤ M_bu * ξ₀) := by
      have hstep : |ξ₀| * M_bu = M_bu * ξ₀ := by rw [abs_of_pos hξ₀, mul_comm]
      exact ⟨fun q => by rw [hBu_eq]; exact (hBu_sm.2.1 q).trans_eq hstep,
             fun q => by rw [hBu_eq]; exact (hBu_sm.2.2.1 q).trans_eq hstep,
             fun q => by rw [hBu_eq]; exact (hBu_sm.2.2.2 q).trans_eq hstep⟩
    have hBu_b : (∀ q, |Buf μ q| ≤ C_B * ξ₀) ∧
        (∀ q, ‖fderiv ℝ (Buf μ) q‖ ≤ C_B * ξ₀) ∧
        (∀ q, ‖fderiv ℝ (fderiv ℝ (Buf μ)) q‖ ≤ C_B * ξ₀) := by
      have hM_le : M_bu ≤ C_B := (le_max_left _ _).trans (le_max_right _ _)
      exact ⟨fun q => (hBu_b_raw.1 q).trans (mul_le_mul_of_nonneg_right hM_le hξ₀.le),
             fun q => (hBu_b_raw.2.1 q).trans (mul_le_mul_of_nonneg_right hM_le hξ₀.le),
             fun q => (hBu_b_raw.2.2 q).trans (mul_le_mul_of_nonneg_right hM_le hξ₀.le)⟩
    -- Triple bound for `Bf`
    have hCB_ξ_le : C_B * ξ₀ ≤ C_B * (d₀ + ξ₀) :=
      mul_le_mul_of_nonneg_left (by linarith only [hd₀]) (by linarith only [hC_B])
    have hB_tr := c2_triple_bound (mul_nonneg (by linarith only [hC_B]) (add_nonneg hd₀.le hξ₀.le))
      (hBL_cd3.of_le (by norm_num)) (hBE_cd3.of_le (by norm_num)) (hBu_cd3.of_le (by norm_num))
      ⟨fun q => (hBL_b.1 q).trans hCB_ξ_le,
       fun q => (hBL_b.2.1 q).trans hCB_ξ_le,
       fun q => (hBL_b.2.2 q).trans hCB_ξ_le⟩
      ⟨fun q => (hBE_b.1 q).trans hCB_ξ_le,
       fun q => (hBE_b.2.1 q).trans hCB_ξ_le,
       fun q => (hBE_b.2.2 q).trans hCB_ξ_le⟩
      ⟨fun q => (hBu_b.1 q).trans hCB_ξ_le,
       fun q => (hBu_b.2.1 q).trans hCB_ξ_le,
       fun q => (hBu_b.2.2 q).trans hCB_ξ_le⟩
    -- `Rf`
    have heχb := c2_const_mul_bound (c := e (A.a μ)) hM_χb.le (hχb_cd.of_le (by norm_num)) hχb_0b hχb_1b hχb_2b
    have hR1_b := c2_mul_bound (mul_nonneg (by linarith only [he_bd]) hM_χb.le) (mul_nonneg hM_bu_nn hξ₀.le)
      ((contDiff_const.mul hχb_cd).of_le (by norm_num)) (hBu_cd3.of_le (by norm_num))
      (fun q => (heχb.2.1 q).trans (mul_le_mul_of_nonneg_right hpm.1 hM_χb.le))
      (fun q => (heχb.2.2.1 q).trans (mul_le_mul_of_nonneg_right hpm.1 hM_χb.le))
      (fun q => (heχb.2.2.2 q).trans (mul_le_mul_of_nonneg_right hpm.1 hM_χb.le))
      hBu_b_raw.1 hBu_b_raw.2.1 hBu_b_raw.2.2
    have hχuQ_b := c2_mul_bound hM_χu.le hM_all_pos.le
      (hχu_cd.of_le (by norm_num)) (hQ_cd.of_le (by norm_num))
      hχu_0b hχu_1b hχu_2b
      (fun q => (hQ_0 q).trans hMQ_le) (fun q => (hQ_1 q).trans hMQ_le) (fun q => (hQ_2 q).trans hMQ_le)
    have hR2_b := c2_mul_bound (mul_nonneg (by linarith only [hC_δ]) hd₀.le)
      (mul_nonneg (mul_nonneg (by norm_num) hM_χu.le) hM_all_pos.le)
      (hδ_cd.of_le (by norm_num)) ((hχu_cd.mul hQ_cd).of_le (by norm_num))
      hδ_0b hδ_1b hδ_2b hχuQ_b.1 hχuQ_b.2.1 hχuQ_b.2.2
    have hR_eq : (fun q : Three × ℝ => Rf μ q.1 q.2) =
        fun q => (e (A.a μ) * χbf μ q) * Buf μ q + δf q * (χuf μ q * Qrf μ q) :=
      funext fun q => by dsimp only [Rf]; ring
    have hR_cd3 : ContDiff ℝ 3 (fun q : Three × ℝ => Rf μ q.1 q.2) := by
      rw [hR_eq]
      exact ((contDiff_const.mul hχb_cd).mul hBu_cd3).add (hδ_cd.mul (hχu_cd.mul hQ_cd))
    have hR_sum := c2_add_bound
      (((contDiff_const.mul hχb_cd).mul hBu_cd3).of_le (by norm_num))
      ((hδ_cd.mul (hχu_cd.mul hQ_cd)).of_le (by norm_num))
      hR1_b.1 hR1_b.2.1 hR1_b.2.2 hR2_b.1 hR2_b.2.1 hR2_b.2.2
    have hR_le : 4 * (e_bd * M_χb) * (M_bu * ξ₀) + 4 * (C_δ * d₀) * (4 * M_χu * M_all) ≤ C_R * (d₀ + ξ₀) := by
      have h1 : C_R1 + C_R2 ≤ C_R := le_max_left _ _
      have h2 : 4 * (e_bd * M_χb) * (M_bu * ξ₀) = C_R1 * ξ₀ := by dsimp [C_R1]; ring
      have h3 : 4 * (C_δ * d₀) * (4 * M_χu * M_all) = C_R2 * d₀ := by dsimp [C_R2]; ring
      have hCR1_nn : 0 ≤ C_R1 := mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith only [he_bd]) hM_χb.le)) hM_bu_nn
      have hCR2_nn : 0 ≤ C_R2 := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hC_δ])) (mul_nonneg (mul_nonneg (by norm_num) hM_χu.le) hM_all_pos.le)
      rw [h2, h3]
      calc C_R1 * ξ₀ + C_R2 * d₀
          ≤ C_R1 * (d₀ + ξ₀) + C_R2 * (d₀ + ξ₀) := add_le_add
            (mul_le_mul_of_nonneg_left (by linarith only [hd₀]) hCR1_nn)
            (mul_le_mul_of_nonneg_left (by linarith only [hξ₀]) hCR2_nn)
        _ = (C_R1 + C_R2) * (d₀ + ξ₀) := by ring
        _ ≤ C_R * (d₀ + ξ₀) := mul_le_mul_of_nonneg_right h1 (add_nonneg hd₀.le hξ₀.le)
    exact ⟨hBL_cd3.prodMk (hBE_cd3.prodMk hBu_cd3), hR_cd3,
      fun y ϑ => hB_tr.1 (y, ϑ), fun y ϑ => hB_tr.2.1 (y, ϑ), fun y ϑ => hB_tr.2.2 (y, ϑ),
      fun y ϑ => (congrArg abs (congrFun hR_eq (y, ϑ))).trans_le ((hR_sum.2.1 (y, ϑ)).trans hR_le),
      fun y ϑ => by
        rw [show (fun q : Three × ℝ => Rf μ q.1 q.2) = _ from hR_eq]
        exact (hR_sum.2.2.1 (y, ϑ)).trans hR_le,
      fun y ϑ => by
        rw [show (fun q : Three × ℝ => Rf μ q.1 q.2) = _ from hR_eq]
        exact (hR_sum.2.2.2 (y, ϑ)).trans hR_le⟩
  -- Auxiliary `E_c` sign facts: `E₀ = 0 ⇒ E_c = 0`, `E₀ < 0 ⇒ E₀ ≤ E_c ≤ 0`, `E₀ > 0 ⇒ 0 ≤ E_c`
  have hEc_zero : clampIcc 0 1 (1 / 4) 0 = 0 :=
    clampIcc_eq_self (by norm_num) ⟨le_rfl, zero_le_one⟩
  have hEc_nonneg : ∀ E₀ : ℝ, 0 ≤ E₀ → 0 ≤ clampIcc 0 1 (1 / 4) E₀ := fun E₀ hE => by
    have hm : clampIcc 0 1 (1 / 4) 0 ≤ clampIcc 0 1 (1 / 4) E₀ := by
      dsimp only [clampIcc]
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..E₀, bumpIcc 0 1 (1 / 4) s :=
        intervalIntegral.integral_nonneg hE fun s _ => (bumpIcc_mem_Icc 0 1 (1 / 4) s).1
      linarith only [hnn, intervalIntegral.integral_same (f := bumpIcc 0 1 (1 / 4)) (a := (0 : ℝ)) (μ := volume)]
    linarith only [hm, hEc_zero]
  have hEc_neg_bd : ∀ E₀ : ℝ, E₀ ≤ 0 → E₀ ≤ clampIcc 0 1 (1 / 4) E₀ ∧ clampIcc 0 1 (1 / 4) E₀ ≤ 0 := fun E₀ hE => by
    have hcont : Continuous (bumpIcc 0 1 (1 / 4)) := (bumpIcc_contDiff 0 1 (1 / 4)).continuous
    have hlo : 0 ≤ ∫ s in E₀..0, bumpIcc 0 1 (1 / 4) s :=
      intervalIntegral.integral_nonneg hE fun s _ => (bumpIcc_mem_Icc 0 1 (1 / 4) s).1
    have hhi : ∫ s in E₀..0, bumpIcc 0 1 (1 / 4) s ≤ ∫ _s in E₀..0, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (μ := volume) hE (hcont.intervalIntegrable E₀ 0)
        (continuous_const.intervalIntegrable E₀ 0) fun s _ => (bumpIcc_mem_Icc 0 1 (1 / 4) s).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hhi
    have heq : clampIcc 0 1 (1 / 4) E₀ = -(∫ s in E₀..0, bumpIcc 0 1 (1 / 4) s) := by
      dsimp only [clampIcc]; rw [zero_add, intervalIntegral.integral_symm E₀ 0]
    rw [heq]; constructor <;> linarith only [hlo, hhi]
  -- Choose `C_def` (allowed to depend on `d₀, ξ₀, ...`)
  let C_dA : ℝ := 8 * M_all ^ 2 + M_all
  let C_dE : ℝ := 2 * ξ₀ * (6 * A_hi ^ 2 + C_dA)
  let C_du : ℝ := 2 * (u_bd * M_all + M_all) + 2 * (u_bd * A_hi + v_bd) * M_all
  let C_dth : ℝ := e_bd * C_du + M_all
  let C_def : ℝ := max (C_ϑ * ξ₀ * (C_B * (d₀ + ξ₀)) ^ 2 + C_ϑ * ξ₀ * (C_dE + C_du) + C_dth) 1
  have hC_def : 0 < C_def := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨{
    δ_m := δ_m
    d₀ := d₀
    ξ₀ := ξ₀
    r_u := r_u
    r_ϑ := r_ϑ
    C_ϑ := C_ϑ
    C_B := C_B
    C_R := C_R
    C_def := C_def
    A_lo := A_lo
    A_hi := A_hi
    θbar := θbar
    B := Bf
    R := Rf
    hδ_m := hδ_m
    hδ_le := hδ_m_le
    hd₀ := hd₀
    hξ₀ := hξ₀
    hr_u := hr_u
    hr_ϑ := hr_ϑ
    hC_ϑ := hC_ϑ
    hC_B := by linarith only [hC_B]
    hC_R := by linarith only [hC_R]
    hC_def := hC_def
    hA_lo := hA_lo
    hA_hi := hA_hi
    d₀_le_half := hd₀_half
    θbar_cdb := fun μ hμ => (hθ_spec ξ₀ hξ₀ hξ₀_lt1 (A.v1ParamOf μ) (hδ_v_sub ((mem_ball.mp hμ).trans_le (min_le_right _ _)))).1
    θbar_b0 := fun μ hμ => (hθ_spec ξ₀ hξ₀ hξ₀_lt1 (A.v1ParamOf μ) (hδ_v_sub ((mem_ball.mp hμ).trans_le (min_le_right _ _)))).2.1
    θbar_b1 := fun μ hμ => (hθ_spec ξ₀ hξ₀ hξ₀_lt1 (A.v1ParamOf μ) (hδ_v_sub ((mem_ball.mp hμ).trans_le (min_le_right _ _)))).2.2.1
    θbar_b2 := fun μ hμ => (hθ_spec ξ₀ hξ₀ hξ₀_lt1 (A.v1ParamOf μ) (hδ_v_sub ((mem_ball.mp hμ).trans_le (min_le_right _ _)))).2.2.2.1
    θbar_E0 := fun μ hμ => (hθ_spec ξ₀ hξ₀ hξ₀_lt1 (A.v1ParamOf μ) (hδ_v_sub ((mem_ball.mp hμ).trans_le (min_le_right _ _)))).2.2.2.2.1
    θbar_0_bd := fun μ hμ => (hθ_spec ξ₀ hξ₀ hξ₀_lt1 (A.v1ParamOf μ) (hδ_v_sub ((mem_ball.mp hμ).trans_le (min_le_right _ _)))).2.2.2.2.2.1
    θbar_du_bd := fun μ hμ => (hθ_spec ξ₀ hξ₀ hξ₀_lt1 (A.v1ParamOf μ) (hδ_v_sub ((mem_ball.mp hμ).trans_le (min_le_right _ _)))).2.2.2.2.2.2.1
    θbar_u0 := fun μ hμ => (hθ_spec ξ₀ hξ₀ hξ₀_lt1 (A.v1ParamOf μ) (hδ_v_sub ((mem_ball.mp hμ).trans_le (min_le_right _ _)))).2.2.2.2.2.2.2.1
      (A.k_pos μ (ball_subset_ball hδ_m_a hμ)) (A.u0_mul_k (ball_subset_ball hδ_m_a hμ))
    θbar_r_ϑ := hθ_rϑ
    B_cd := fun μ hμ => (hBR_cd_bd μ hμ).1
    R_cd := fun μ hμ => (hBR_cd_bd μ hμ).2.1
    B_b0 := fun μ hμ => (hBR_cd_bd μ hμ).2.2.1
    B_b1 := fun μ hμ => (hBR_cd_bd μ hμ).2.2.2.1
    B_b2 := fun μ hμ => (hBR_cd_bd μ hμ).2.2.2.2.1
    R_b0 := fun μ hμ => (hBR_cd_bd μ hμ).2.2.2.2.2.1
    R_b1 := fun μ hμ => (hBR_cd_bd μ hμ).2.2.2.2.2.2.1
    R_b2 := fun μ hμ => (hBR_cd_bd μ hμ).2.2.2.2.2.2.2
    B_lam_neg := fun μ hμ y ϑ hE => by
      have hA := hAL_range μ hμ (y, ϑ)
      have hEc := hEc_nonneg y.2.1 hE
      have : 0 ≤ ξ₀ * Ecf (y, ϑ) * ALf μ (y, ϑ) := mul_nonneg (mul_nonneg hξ₀.le hEc) (lt_of_lt_of_le hA_lo hA.1).le
      change -ξ₀ * Ecf (y, ϑ) * ALf μ (y, ϑ) ≤ 0; linarith only [this]
    B_lam_bound := fun μ hμ y ϑ hE => by
      have hA := hAL_range μ hμ (y, ϑ)
      have hEc : Ecf (y, ϑ) = y.2.1 := clampIcc_eq_self (by norm_num) hE
      change -ξ₀ * y.2.1 * A_hi ≤ -ξ₀ * Ecf (y, ϑ) * ALf μ (y, ϑ) ∧
             -ξ₀ * Ecf (y, ϑ) * ALf μ (y, ϑ) ≤ -ξ₀ * y.2.1 * A_lo
      rw [hEc]
      have hξE : 0 ≤ ξ₀ * y.2.1 := mul_nonneg hξ₀.le hE.1
      constructor
      · have := mul_le_mul_of_nonneg_left hA.2 hξE; linarith only [this]
      · have := mul_le_mul_of_nonneg_left hA.1 hξE; linarith only [this]
    B_E_formula := fun μ _ y ϑ hE => by
      have hEc : Ecf (y, ϑ) = y.2.1 := clampIcc_eq_self (by norm_num) hE
      change y.2.1 + δf (y, ϑ) * (2 * ξ₀ * (Ecf (y, ϑ)) ^ 2 * ALf μ (y, ϑ) *
          b (2 * δf (y, ϑ) * ξ₀ * Ecf (y, ϑ) * ALf μ (y, ϑ))) =
        y.2.1 * Real.exp (-2 * δf (y, ϑ) * (-ξ₀ * Ecf (y, ϑ) * ALf μ (y, ϑ)))
      rw [hEc]
      have hmb := mul_b (2 * δf (y, ϑ) * ξ₀ * y.2.1 * ALf μ (y, ϑ))
      rw [show -2 * δf (y, ϑ) * (-ξ₀ * y.2.1 * ALf μ (y, ϑ)) =
          2 * δf (y, ϑ) * ξ₀ * y.2.1 * ALf μ (y, ϑ) by ring]
      have hrew : y.2.1 + δf (y, ϑ) * (2 * ξ₀ * (y.2.1) ^ 2 * ALf μ (y, ϑ) *
          b (2 * δf (y, ϑ) * ξ₀ * y.2.1 * ALf μ (y, ϑ))) =
          y.2.1 * (1 + (2 * δf (y, ϑ) * ξ₀ * y.2.1 * ALf μ (y, ϑ)) *
            b (2 * δf (y, ϑ) * ξ₀ * y.2.1 * ALf μ (y, ϑ))) := by ring
      rw [hrew, hmb]; ring
    B_E_nonneg := fun μ hμ y ϑ => by
      have hA := hAL_range μ hμ (y, ϑ)
      have hb_pos := b_pos (2 * δf (y, ϑ) * ξ₀ * Ecf (y, ϑ) * ALf μ (y, ϑ))
      change 0 ≤ 2 * ξ₀ * (Ecf (y, ϑ)) ^ 2 * ALf μ (y, ϑ) * b _
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hξ₀.le) (sq_nonneg _))
        (lt_of_lt_of_le hA_lo hA.1).le) hb_pos.le
    B_E_sign := fun μ hμ y ϑ => by
      have hA := hAL_range μ hμ (y, ϑ)
      have hA_p : 0 < ALf μ (y, ϑ) := lt_of_lt_of_le hA_lo hA.1
      have hδp : 0 < δf (y, ϑ) := deltaExt_pos d₀ y.1
      have hδle : δf (y, ϑ) ≤ 2 * d₀ := deltaExt_le hd₀ y.1
      constructor
      · constructor
        · intro hgt
          by_contra hc; push Not at hc
          have hEc := hEc_neg_bd y.2.1 hc
          have hEm := clampIcc_mem_Icc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 4) y.2.1
          have hE2 : (Ecf (y, ϑ)) ^ 2 ≤ (1 / 4) * (-y.2.1) := by
            have h1 : -Ecf (y, ϑ) ≤ 1 / 4 := by linarith only [hEm.1]
            have h2 : -Ecf (y, ϑ) ≤ -y.2.1 := by linarith only [hEc.1]
            nlinarith only [hEc.2, h1, h2]
          have hb1 : b (2 * δf (y, ϑ) * ξ₀ * Ecf (y, ϑ) * ALf μ (y, ϑ)) ≤ 1 :=
            b_le_one_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) hEc.2) hA_p.le)
          have hbp := (b_pos (2 * δf (y, ϑ) * ξ₀ * Ecf (y, ϑ) * ALf μ (y, ϑ))).le
          have hBE_le : δf (y, ϑ) * BEf μ (y, ϑ) ≤ (1 / 32) * (-y.2.1) := by
            dsimp only [BEf]
            have hny : 0 ≤ -y.2.1 := by linarith only [hc]
            have hAhi_nn : 0 ≤ A_hi := le_trans hA_lo.le hA_hi
            have hA_le_hi : ALf μ (y, ϑ) ≤ A_hi := hA.2
            calc δf (y, ϑ) * (2 * ξ₀ * (Ecf (y, ϑ)) ^ 2 * ALf μ (y, ϑ) * b (2 * δf (y, ϑ) * ξ₀ * Ecf (y, ϑ) * ALf μ (y, ϑ)))
                ≤ (2 * d₀) * (2 * ξ₀ * ((1 / 4) * (-y.2.1)) * A_hi * 1) := by
                  gcongr
              _ = (4 * d₀ * ξ₀ * A_hi) * (1 / 4) * (-y.2.1) := by ring
              _ ≤ (1 / 8) * (1 / 4) * (-y.2.1) := by
                  have := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h4dξA (by norm_num : (0 : ℝ) ≤ 1 / 4)) hny
                  exact this
              _ = (1 / 32) * (-y.2.1) := by ring
          linarith only [hgt, hBE_le, hc]
        · intro hgt
          have hb_pos := b_pos (2 * δf (y, ϑ) * ξ₀ * Ecf (y, ϑ) * ALf μ (y, ϑ))
          have hBE_nn : 0 ≤ BEf μ (y, ϑ) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hξ₀.le) (sq_nonneg _)) hA_p.le) hb_pos.le
          have := mul_nonneg hδp.le hBE_nn
          linarith only [hgt, this]
      · intro h0
        change 2 * ξ₀ * (Ecf (y, ϑ)) ^ 2 * ALf μ (y, ϑ) * b _ = 0
        have : Ecf (y, ϑ) = 0 := by dsimp [Ecf]; rw [h0, hEc_zero]
        rw [this]; ring
    defect_θbar := fun μ hμ y ϑ hlam hE hϑ_eq => by
      have hθs := hθ_spec ξ₀ hξ₀ hξ₀_lt1 (A.v1ParamOf μ)
        (hδ_v_sub ((mem_ball.mp hμ).trans_le (min_le_right _ _)))
      let f : Plane → ℝ := θbar ξ₀ (A.v1ParamOf μ)
      let p : Plane := (y.2.1, y.2.2)
      let d_val : ℝ := Real.exp y.1
      have hd_pos : 0 < d_val := Real.exp_pos y.1
      have hδ_eq : deltaExt d₀ y.1 = d_val := deltaExt_eq_exp hlam
      have hδf_eq : δf (y, ϑ) = d_val := hδ_eq
      have hEc_eq : Ecf (y, ϑ) = y.2.1 := clampIcc_eq_self (by norm_num) hE
      have hθ_abs : |ϑ| ≤ r_ϑ := by
        rw [hϑ_eq]; exact (hθs.2.1 p).trans (by linarith only [hθ_rϑ, hr_ϑ])
      have hθc_eq : θcf (y, ϑ) = ϑ := clampIcc_eq_self (half_pos hr_ϑ) (abs_le.mp hθ_abs)
      have hmc_eq : mcf μ (y, ϑ) = A.k_loc μ - e (A.a μ) * (ucf μ (y, ϑ) - A.u0 μ) + ϑ := by
        dsimp [mcf, m0]; rw [hθc_eq]
      have hA_diff : |ALf μ (y, ϑ) - mcf μ (y, ϑ)| ≤ C_dA * d_val := by
        have hsp : ALf μ (y, ϑ) - mcf μ (y, ϑ) =
            χuf μ (y, ϑ) * (pf μ (y, ϑ) * logQuot (tf μ (y, ϑ)) - mcf μ (y, ϑ)) := by
          dsimp [ALf]; ring
        rw [hsp]
        by_cases hχ0 : χuf μ (y, ϑ) = 0
        · rw [hχ0, zero_mul, abs_zero]; positivity
        · obtain ⟨hpd, _⟩ := hpf_decomp μ hμ (y, ϑ) hχ0
          have hχm := bumpIcc_mem_Icc (A.u0 μ - r_u / 2) (A.u0 μ + r_u / 2) (r_u / 4) y.2.2
          have ht := htf_tight μ hμ (y, ϑ)
          have hp_abs : |pf μ (y, ϑ)| ≤ M_all :=
            ((hbp d₀ hd₀ h2d₀_max ξ₀ hξ₀ hξ₀_le1 μ (ball_subset_ball hδ_m_0 hμ)).2.1 (y, ϑ)).trans
              (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
          have hPr_abs : |Prf μ (y, ϑ)| ≤ M_all :=
            ((hbPr d₀ hd₀ h2d₀_max ξ₀ hξ₀ hξ₀_le1 μ (ball_subset_ball hδ_m_0 hμ)).2.1 (y, ϑ)).trans
              (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
          have ht_d : |tf μ (y, ϑ)| ≤ 4 * M_all * d_val := by
            dsimp [tf]; rw [hδf_eq, hEc_eq, abs_mul, abs_mul, abs_mul, abs_of_pos hd_pos, abs_of_pos hξ₀, abs_of_nonneg hE.1]
            have hy0 : 0 ≤ y.2.1 := hE.1
            have hy1 : y.2.1 ≤ 1 := hE.2
            calc d_val * ξ₀ * y.2.1 * |pf μ (y, ϑ)|
                ≤ d_val * 1 * 1 * M_all := by gcongr
              _ = M_all * d_val := by ring
              _ ≤ 4 * (M_all * d_val) :=
                  (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hM_all_pos.le hd_pos.le))
              _ = 4 * M_all * d_val := by ring
          have hlq_d : |logQuot (tf μ (y, ϑ)) - 1| ≤ 8 * M_all * d_val :=
            (logQuot_sub_one_le (abs_le.mp ht.1)).trans (by linarith only [ht_d])
          rw [abs_mul, abs_of_nonneg hχm.1]
          refine (mul_le_of_le_one_left (abs_nonneg _) hχm.2).trans ?_
          rw [show pf μ (y, ϑ) * logQuot (tf μ (y, ϑ)) - mcf μ (y, ϑ) =
              pf μ (y, ϑ) * (logQuot (tf μ (y, ϑ)) - 1) + d_val * Prf μ (y, ϑ) by rw [hpd, hδf_eq]; ring]
          calc |pf μ (y, ϑ) * (logQuot (tf μ (y, ϑ)) - 1) + d_val * Prf μ (y, ϑ)|
              ≤ |pf μ (y, ϑ)| * |logQuot (tf μ (y, ϑ)) - 1| + d_val * |Prf μ (y, ϑ)| := by
                have htri := abs_add_le (pf μ (y, ϑ) * (logQuot (tf μ (y, ϑ)) - 1)) (d_val * Prf μ (y, ϑ))
                rwa [abs_mul, abs_mul, abs_of_pos hd_pos] at htri
            _ ≤ M_all * (8 * M_all * d_val) + d_val * M_all := by gcongr
            _ = C_dA * d_val := by dsimp [C_dA]; ring
      have hEc' : clampIcc 0 1 (1 / 4) y.2.1 = y.2.1 := hEc_eq
      have hθc' : clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) ϑ = ϑ := hθc_eq
      have hv1E_eq : v1E r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ) = 2 * y.2.1 ^ 2 * mcf μ (y, ϑ) := by
        dsimp [v1E, v1ParamOf, mcf, m0, ucf, θcf]; rw [hEc', hθc']
      have hv1U_eq : v1U r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ) =
          y.2.1 * (ucf μ (y, ϑ) * mcf μ (y, ϑ) - v (A.a μ)) := by
        dsimp [v1U, v1ParamOf, mcf, m0, ucf, θcf]; rw [hEc', hθc']
      have hv1Th_eq : v1Th r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ) =
          e (A.a μ) * χbf μ (y, ϑ) * v1U r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ) := by
        dsimp [v1Th, v1ParamOf, χbf]
      have hBE_diff : |BEf μ (y, ϑ) - ξ₀ * v1E r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ)| ≤ C_dE * d_val := by
        rw [hv1E_eq]; dsimp [BEf]; rw [hEc_eq, hδf_eq]
        have hA := hAL_range μ hμ (y, ϑ)
        have hA_a : |ALf μ (y, ϑ)| ≤ A_hi := by rw [abs_of_pos (lt_of_lt_of_le hA_lo hA.1)]; exact hA.2
        have harg_d : |2 * d_val * ξ₀ * y.2.1 * ALf μ (y, ϑ)| ≤ 2 * A_hi * d_val := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hd_pos, abs_of_pos hξ₀, abs_of_nonneg hE.1]
          have hy0 : 0 ≤ y.2.1 := hE.1
          have hy1 : y.2.1 ≤ 1 := hE.2
          calc 2 * d_val * ξ₀ * y.2.1 * |ALf μ (y, ϑ)|
              ≤ 2 * d_val * 1 * 1 * A_hi := by gcongr
            _ = 2 * A_hi * d_val := by ring
        have hb_d : |b (2 * d_val * ξ₀ * y.2.1 * ALf μ (y, ϑ)) - 1| ≤ 6 * A_hi * d_val :=
          (b_sub_one_le (by simpa [hδf_eq, hEc_eq] using hbarg_bd μ hμ (y, ϑ))).trans (by linarith only [harg_d])
        have hsp : 2 * ξ₀ * y.2.1 ^ 2 * ALf μ (y, ϑ) * b (2 * d_val * ξ₀ * y.2.1 * ALf μ (y, ϑ)) -
            ξ₀ * (2 * y.2.1 ^ 2 * mcf μ (y, ϑ)) =
            2 * ξ₀ * y.2.1 ^ 2 * (ALf μ (y, ϑ) * (b (2 * d_val * ξ₀ * y.2.1 * ALf μ (y, ϑ)) - 1) +
              (ALf μ (y, ϑ) - mcf μ (y, ϑ))) := by ring
        rw [hsp, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hξ₀.le) (sq_nonneg _))]
        have hy2 : y.2.1 ^ 2 ≤ 1 := by nlinarith only [hE.1, hE.2]
        calc 2 * ξ₀ * y.2.1 ^ 2 * |_|
            ≤ 2 * ξ₀ * 1 * (|ALf μ (y, ϑ)| * |b (2 * d_val * ξ₀ * y.2.1 * ALf μ (y, ϑ)) - 1| +
                |ALf μ (y, ϑ) - mcf μ (y, ϑ)|) := by
              gcongr
              have htri := abs_add_le
                (ALf μ (y, ϑ) * (b (2 * d_val * ξ₀ * y.2.1 * ALf μ (y, ϑ)) - 1))
                (ALf μ (y, ϑ) - mcf μ (y, ϑ))
              rwa [abs_mul] at htri
          _ ≤ 2 * ξ₀ * (A_hi * (6 * A_hi * d_val) + C_dA * d_val) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul hA_a hb_d (abs_nonneg _) (by linarith only [hA_lo, hA_hi])) hA_diff)
                (mul_nonneg (by norm_num) hξ₀.le)
          _ = C_dE * d_val := by dsimp [C_dE]; ring
      have hC_du_nn : 0 ≤ C_du :=
        add_nonneg
          (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by linarith only [hu_bd]) hM_all_pos.le) hM_all_pos.le))
          (mul_nonneg (mul_nonneg (by norm_num)
            (add_nonneg (mul_nonneg (by linarith only [hu_bd]) (le_trans hA_lo.le hA_hi)) (by linarith only [hv_bd])))
            hM_all_pos.le)
      have hBu_diff : |Buf μ (y, ϑ) - ξ₀ * v1U r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ)| ≤ C_du * d_val := by
        rw [hv1U_eq]; dsimp [Buf]; rw [hEc_eq]
        have hsp : ξ₀ * y.2.1 * ((1 - χuf μ (y, ϑ)) * (ucf μ (y, ϑ) * mcf μ (y, ϑ) - v (A.a μ)) +
              χuf μ (y, ϑ) * ((ucf μ (y, ϑ) * pf μ (y, ϑ) - gf μ (y, ϑ)) * (1 - tf μ (y, ϑ))⁻¹)) -
            ξ₀ * (y.2.1 * (ucf μ (y, ϑ) * mcf μ (y, ϑ) - v (A.a μ))) =
            ξ₀ * y.2.1 * χuf μ (y, ϑ) *
              ((ucf μ (y, ϑ) * pf μ (y, ϑ) - gf μ (y, ϑ)) * (1 - tf μ (y, ϑ))⁻¹ -
                (ucf μ (y, ϑ) * mcf μ (y, ϑ) - v (A.a μ))) := by ring
        rw [hsp]
        by_cases hχ0 : χuf μ (y, ϑ) = 0
        · rw [hχ0]; simp only [mul_zero, zero_mul, abs_zero]; exact mul_nonneg hC_du_nn hd_pos.le
        · obtain ⟨hpd, hgd⟩ := hpf_decomp μ hμ (y, ϑ) hχ0
          have hχm := bumpIcc_mem_Icc (A.u0 μ - r_u / 2) (A.u0 μ + r_u / 2) (r_u / 4) y.2.2
          have ht := htf_tight μ hμ (y, ϑ)
          have hden : 1 / 2 ≤ 1 - tf μ (y, ϑ) := by linarith only [(abs_le.mp ht.1).2]
          have hden_pos : 0 < 1 - tf μ (y, ϑ) := by linarith only [hden]
          have hinv_le : (1 - tf μ (y, ϑ))⁻¹ ≤ 2 := by
            have := (inv_le_inv₀ hden_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr hden
            norm_num at this; exact this
          have hPr_abs : |Prf μ (y, ϑ)| ≤ M_all :=
            ((hbPr d₀ hd₀ h2d₀_max ξ₀ hξ₀ hξ₀_le1 μ (ball_subset_ball hδ_m_0 hμ)).2.1 (y, ϑ)).trans
              (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
          have hGr_abs : |Grf μ (y, ϑ)| ≤ M_all :=
            ((hbGr d₀ hd₀ h2d₀_max ξ₀ hξ₀ hξ₀_le1 μ (ball_subset_ball hδ_m_0 hμ)).2.1 (y, ϑ)).trans
              (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
          have hp_abs : |pf μ (y, ϑ)| ≤ M_all :=
            ((hbp d₀ hd₀ h2d₀_max ξ₀ hξ₀ hξ₀_le1 μ (ball_subset_ball hδ_m_0 hμ)).2.1 (y, ϑ)).trans
              (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
          have hpm := hparam_m μ hμ
          have huc_a : |ucf μ (y, ϑ)| ≤ u_bd := by
            have hm := clampIcc_mem_Icc (by linarith only [hr_u] : A.u0 μ - r_u ≤ A.u0 μ + r_u) (half_pos hr_u) y.2.2
            have h1 := abs_add_le (ucf μ (y, ϑ) - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at h1
            have h2 : |ucf μ (y, ϑ) - A.u0 μ| ≤ r_u + r_u / 2 := abs_le.mpr ⟨by linarith only [hm.1], by linarith only [hm.2]⟩
            dsimp [u_bd]; linarith only [h1, h2, hpm.2.1]
          have hmc_a : |mcf μ (y, ϑ)| ≤ A_hi := by
            have hm := hmc_range μ hμ (y, ϑ)
            rw [abs_of_pos (lt_of_lt_of_le (half_pos hk0) hm.1)]
            dsimp [A_hi]; linarith only [hm.2, hk0]
          have ht_d : |tf μ (y, ϑ)| ≤ M_all * d_val := by
            dsimp [tf]; rw [hδf_eq, hEc_eq, abs_mul, abs_mul, abs_mul, abs_of_pos hd_pos, abs_of_pos hξ₀, abs_of_nonneg hE.1]
            have hy0 : 0 ≤ y.2.1 := hE.1
            have hy1 : y.2.1 ≤ 1 := hE.2
            calc d_val * ξ₀ * y.2.1 * |pf μ (y, ϑ)| ≤ d_val * 1 * 1 * M_all := by gcongr
              _ = M_all * d_val := by ring
          have hfrac_id : (ucf μ (y, ϑ) * pf μ (y, ϑ) - gf μ (y, ϑ)) * (1 - tf μ (y, ϑ))⁻¹ -
              (ucf μ (y, ϑ) * mcf μ (y, ϑ) - v (A.a μ)) =
              ((ucf μ (y, ϑ) * (d_val * Prf μ (y, ϑ)) - d_val * Grf μ (y, ϑ)) +
                (ucf μ (y, ϑ) * mcf μ (y, ϑ) - v (A.a μ)) * tf μ (y, ϑ)) * (1 - tf μ (y, ϑ))⁻¹ := by
            field_simp [hden_pos.ne']; rw [hpd, hgd, hδf_eq]; ring
          rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hξ₀.le hE.1) hχm.1)]
          have hpref : ξ₀ * y.2.1 * χuf μ (y, ϑ) ≤ 1 := by
            have hy0 : 0 ≤ y.2.1 := hE.1
            have hy1 : y.2.1 ≤ 1 := hE.2
            have hχ0' : 0 ≤ χuf μ (y, ϑ) := hχm.1
            have hχ1' : χuf μ (y, ϑ) ≤ 1 := hχm.2
            calc ξ₀ * y.2.1 * χuf μ (y, ϑ) ≤ 1 * 1 * 1 := by gcongr
              _ = 1 := by ring
          refine (mul_le_of_le_one_left (abs_nonneg _) hpref).trans ?_
          rw [hfrac_id, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
          have hnum : |(ucf μ (y, ϑ) * (d_val * Prf μ (y, ϑ)) - d_val * Grf μ (y, ϑ)) +
                (ucf μ (y, ϑ) * mcf μ (y, ϑ) - v (A.a μ)) * tf μ (y, ϑ)| ≤
              (u_bd * M_all + M_all + (u_bd * A_hi + v_bd) * M_all) * d_val := by
            have t1 : |ucf μ (y, ϑ) * (d_val * Prf μ (y, ϑ)) - d_val * Grf μ (y, ϑ)| ≤
                (u_bd * M_all + M_all) * d_val := by
              refine (abs_sub _ _).trans ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hd_pos]
              calc |ucf μ (y, ϑ)| * (d_val * |Prf μ (y, ϑ)|) + d_val * |Grf μ (y, ϑ)|
                  ≤ u_bd * (d_val * M_all) + d_val * M_all := by gcongr
                _ = (u_bd * M_all + M_all) * d_val := by ring
            have t2 : |(ucf μ (y, ϑ) * mcf μ (y, ϑ) - v (A.a μ)) * tf μ (y, ϑ)| ≤
                (u_bd * A_hi + v_bd) * M_all * d_val := by
              rw [abs_mul]
              have ha : |ucf μ (y, ϑ) * mcf μ (y, ϑ) - v (A.a μ)| ≤ u_bd * A_hi + v_bd := by
                refine (abs_sub _ _).trans ?_; rw [abs_mul]; gcongr; exact hpm.2.2
              calc _ ≤ (u_bd * A_hi + v_bd) * (M_all * d_val) := by gcongr
                _ = (u_bd * A_hi + v_bd) * M_all * d_val := by ring
            exact (abs_add_le _ _).trans ((add_le_add t1 t2).trans_eq (by ring))
          calc _ ≤ ((u_bd * M_all + M_all + (u_bd * A_hi + v_bd) * M_all) * d_val) * 2 := by gcongr
            _ = C_du * d_val := by dsimp [C_du]; ring
      have hR_diff : |Rf μ y ϑ - ξ₀ * v1Th r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ)| ≤ C_dth * d_val := by
        rw [hv1Th_eq]; dsimp [Rf]; rw [hδf_eq]
        have hpm := hparam_m μ hμ
        have hχbm := bumpIcc_mem_Icc (A.u0 μ - r_u) (A.u0 μ + r_u) (r_u / 2) y.2.2
        have hχum := bumpIcc_mem_Icc (A.u0 μ - r_u / 2) (A.u0 μ + r_u / 2) (r_u / 4) y.2.2
        have hQ_abs : |Qrf μ (y, ϑ)| ≤ M_all :=
          ((hbQr d₀ hd₀ h2d₀_max ξ₀ hξ₀ hξ₀_le1 μ (ball_subset_ball hδ_m_0 hμ)).2.1 (y, ϑ)).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        rw [show e (A.a μ) * χbf μ (y, ϑ) * Buf μ (y, ϑ) + d_val * χuf μ (y, ϑ) * Qrf μ (y, ϑ) -
            ξ₀ * (e (A.a μ) * χbf μ (y, ϑ) * v1U r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ)) =
            e (A.a μ) * χbf μ (y, ϑ) * (Buf μ (y, ϑ) - ξ₀ * v1U r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ)) +
            d_val * χuf μ (y, ϑ) * Qrf μ (y, ϑ) by ring]
        refine (abs_add_le _ _).trans ?_
        have t1 : |e (A.a μ) * χbf μ (y, ϑ) * (Buf μ (y, ϑ) - ξ₀ * v1U r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ))| ≤
            e_bd * C_du * d_val := by
          rw [abs_mul, abs_mul, abs_of_nonneg hχbm.1]
          have hχb0' : 0 ≤ χbf μ (y, ϑ) := hχbm.1
          have hχb1' : χbf μ (y, ϑ) ≤ 1 := hχbm.2
          have he' : |e (A.a μ)| ≤ e_bd := hpm.1
          calc |e (A.a μ)| * χbf μ (y, ϑ) * |Buf μ (y, ϑ) - ξ₀ * v1U r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ)|
              ≤ e_bd * 1 * (C_du * d_val) := by gcongr
            _ = e_bd * C_du * d_val := by ring
        have t2 : |d_val * χuf μ (y, ϑ) * Qrf μ (y, ϑ)| ≤ M_all * d_val := by
          rw [abs_mul, abs_mul, abs_of_pos hd_pos, abs_of_nonneg hχum.1]
          have hχu0' : 0 ≤ χuf μ (y, ϑ) := hχum.1
          have hχu1' : χuf μ (y, ϑ) ≤ 1 := hχum.2
          calc d_val * χuf μ (y, ϑ) * |Qrf μ (y, ϑ)| ≤ d_val * 1 * M_all := by gcongr
            _ = M_all * d_val := by ring
        exact (add_le_add t1 t2).trans_eq (by dsimp [C_dth]; ring)
      -- Apply `taylor1_plane` at `p = (y.2.1, y.2.2)` with step `v_step = (d_val * BEf, d_val * Buf)`!
      let v_step : Plane := (d_val * BEf μ (y, ϑ), d_val * Buf μ (y, ϑ))
      let v0 : Plane := (ξ₀ * v1E r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ),
                         ξ₀ * v1U r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ))
      have hpde : fderiv ℝ f p v0 = -ϑ + ξ₀ * v1Th r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ) := by
        have h := hθs.2.2.2.2.2.2.2.2 p
        have hfp : f p = ϑ := hϑ_eq.symm
        change fderiv ℝ f p (ξ₀ * v1E r_u r_ϑ (A.v1ParamOf μ) (p.1, p.2, f p),
          ξ₀ * v1U r_u r_ϑ (A.v1ParamOf μ) (p.1, p.2, f p)) =
          -f p + ξ₀ * v1Th r_u r_ϑ (A.v1ParamOf μ) (p.1, p.2, f p) at h
        rwa [hfp] at h
      have hsplit : f (p + v_step) - ((1 - d_val) * ϑ + d_val * Rf μ y ϑ) =
          (f (p + v_step) - f p - fderiv ℝ f p v_step) +
          fderiv ℝ f p (v_step - d_val • v0) -
          d_val * (Rf μ y ϑ - ξ₀ * v1Th r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ)) := by
        rw [map_sub, map_smul, smul_eq_mul, hpde]
        have hfp : f p = ϑ := hϑ_eq.symm
        rw [hfp]; ring
      rw [hδ_eq]
      change |f (p + v_step) - ((1 - d_val) * ϑ + d_val * Rf μ y ϑ)| ≤ C_def * d_val ^ 2
      rw [hsplit]
      have htay : |f (p + v_step) - f p - fderiv ℝ f p v_step| ≤ C_ϑ * ξ₀ * ‖v_step‖ ^ 2 :=
        taylor1_plane (mul_nonneg hC_ϑ.le hξ₀.le) (hθs.1.contDiff.of_le (by norm_num)) hθs.2.2.2.1 p v_step
      have hv_n : ‖v_step‖ ≤ C_B * (d₀ + ξ₀) * d_val := by
        have hB0 := (hBR_cd_bd μ hμ).2.2.1 y ϑ
        exact max_le
          (by change |d_val * BEf μ (y, ϑ)| ≤ _; rw [abs_mul, abs_of_pos hd_pos]
              have : |BEf μ (y, ϑ)| ≤ ‖Bf μ y ϑ‖ := (le_max_left _ _).trans (le_max_right _ _)
              nlinarith only [hB0, this, hd_pos])
          (by change |d_val * Buf μ (y, ϑ)| ≤ _; rw [abs_mul, abs_of_pos hd_pos]
              have : |Buf μ (y, ϑ)| ≤ ‖Bf μ y ϑ‖ := (le_max_right _ _).trans (le_max_right _ _)
              nlinarith only [hB0, this, hd_pos])
      have hv_diff : ‖v_step - d_val • v0‖ ≤ (C_dE + C_du) * d_val ^ 2 := by
        have hC_dE_nn : 0 ≤ C_dE := by dsimp [C_dE, C_dA]; positivity
        have hC_du_nn : 0 ≤ C_du := by dsimp [C_du]; positivity
        exact max_le
          (by change |d_val * BEf μ (y, ϑ) - d_val * (ξ₀ * v1E _ _ _ _)| ≤ _
              rw [← mul_sub, abs_mul, abs_of_pos hd_pos]
              nlinarith only [hBE_diff, hd_pos, hC_du_nn])
          (by change |d_val * Buf μ (y, ϑ) - d_val * (ξ₀ * v1U _ _ _ _)| ≤ _
              rw [← mul_sub, abs_mul, abs_of_pos hd_pos]
              nlinarith only [hBu_diff, hd_pos, hC_dE_nn])
      have hlin : |fderiv ℝ f p (v_step - d_val • v0)| ≤ C_ϑ * ξ₀ * (C_dE + C_du) * d_val ^ 2 :=
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hθs.2.2.1 p) hv_diff (norm_nonneg _) (by positivity))).trans_eq (by ring)
      have ht1 : |f (p + v_step) - f p - fderiv ℝ f p v_step| ≤ C_ϑ * ξ₀ * (C_B * (d₀ + ξ₀)) ^ 2 * d_val ^ 2 :=
        htay.trans (by
          have : ‖v_step‖ ^ 2 ≤ (C_B * (d₀ + ξ₀)) ^ 2 * d_val ^ 2 := by
            nlinarith only [hv_n, norm_nonneg v_step]
          exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring))
      have ht3 : |d_val * (Rf μ y ϑ - ξ₀ * v1Th r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ))| ≤ C_dth * d_val ^ 2 := by
        rw [abs_mul, abs_of_pos hd_pos]; nlinarith only [hR_diff, hd_pos]
      have hC_le : C_ϑ * ξ₀ * (C_B * (d₀ + ξ₀)) ^ 2 + C_ϑ * ξ₀ * (C_dE + C_du) + C_dth ≤ C_def := le_max_left _ _
      calc |(f (p + v_step) - f p - fderiv ℝ f p v_step) +
            fderiv ℝ f p (v_step - d_val • v0) -
            d_val * (Rf μ y ϑ - ξ₀ * v1Th r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ))|
          ≤ |f (p + v_step) - f p - fderiv ℝ f p v_step| +
            |fderiv ℝ f p (v_step - d_val • v0)| +
            |d_val * (Rf μ y ϑ - ξ₀ * v1Th r_u r_ϑ (A.v1ParamOf μ) (y.2.1, y.2.2, ϑ))| :=
            (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (C_ϑ * ξ₀ * (C_B * (d₀ + ξ₀)) ^ 2 + C_ϑ * ξ₀ * (C_dE + C_du) + C_dth) * d_val ^ 2 := by
            linarith only [ht1, hlin, ht3]
        _ ≤ C_def * d_val ^ 2 := mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)
    exact_inward := fun μ hμ y ϑ hlam hE hu hϑ => by
      let d_val := Real.exp y.1
      let ξ := ξ₀ * y.2.1
      let ε := d_val ^ 2 * ξ
      let σ := sideSgn pos
      let x := σ * d_val
      let z := x * y.2.2
      let M := A.m0 μ y.2.2 + ϑ
      have hd_pos : 0 < d_val := Real.exp_pos y.1
      have hd_le : d_val ≤ d₀ := by simpa [d_val, Real.exp_log hd₀] using Real.exp_le_exp.mpr hlam
      have hδ_eq : deltaExt d₀ y.1 = d_val := deltaExt_eq_exp hlam
      have hEc_eq : Ecf (y, ϑ) = y.2.1 := clampIcc_eq_self (by norm_num) ⟨hE.1.le, hE.2.le⟩
      have huc_eq : ucf μ (y, ϑ) = y.2.2 :=
        clampIcc_eq_self (half_pos hr_u) ⟨by linarith only [hu.1, hr_u], by linarith only [hu.2, hr_u]⟩
      have hθc_eq : θcf (y, ϑ) = ϑ := clampIcc_eq_self (half_pos hr_ϑ) (abs_le.mp hϑ)
      have hχu_eq : χuf μ (y, ϑ) = 1 := bumpIcc_eq_one (by positivity : 0 < r_u / 4) hu
      have hχb_eq : χbf μ (y, ϑ) = 1 :=
        bumpIcc_eq_one (half_pos hr_u) ⟨by linarith only [hu.1, hr_u], by linarith only [hu.2, hr_u]⟩
      have hush := abs_le.mp (hu0_shift μ (ball_subset_ball hδ_m_0 hμ))
      have hp_in : (μ, (d_val, ξ, y.2.2, ϑ)) ∈ ball μ₀ (2 * δ_0) ×ˢ
          (Ioo (-2 * d_max) (2 * d_max) ×ˢ (Ioo (-1 : ℝ) 2 ×ˢ
            (Ioo (A.u0 μ₀ - 2 * r_u) (A.u0 μ₀ + 2 * r_u) ×ˢ Ioo (-2 * r_ϑ) (2 * r_ϑ)))) :=
        ⟨ball_subset_ball (by linarith only [hδ_m_0, hδ_0]) hμ,
         ⟨by linarith only [hd_pos, hd_max], by linarith only [hd_le, h2d₀_max, hd_max]⟩,
         ⟨by nlinarith only [hE.1, hξ₀], by nlinarith only [hE.2, hξ₀, hξ₀_le1]⟩,
         ⟨by linarith only [hu.1, hush.1, hr_u], by linarith only [hu.2, hush.2, hr_u]⟩,
         ⟨by linarith only [(abs_le.mp hϑ).1, hr_ϑ], by linarith only [(abs_le.mp hϑ).2, hr_ϑ]⟩⟩
      have hg := hgeom (μ, (d_val, ξ, y.2.2, ϑ)) hp_in
      have hψ_eq : ψf μ (y, ϑ) = (d_val, ξ, y.2.2, ϑ) := by
        dsimp [ψf, ξ]; rw [show δf (y, ϑ) = d_val from hδ_eq, hEc_eq, huc_eq, hθc_eq]
      have hA_eq : ALf μ (y, ϑ) = pf μ (y, ϑ) * logQuot (tf μ (y, ϑ)) := by
        dsimp [ALf]; rw [hχu_eq]; ring
      have ht_eq : tf μ (y, ϑ) = d_val * ξ * pf μ (y, ϑ) := by
        dsimp [tf, ξ]; rw [show δf (y, ϑ) = d_val from hδ_eq, hEc_eq]; ring
      have ht_mem := htf_tight μ hμ (y, ϑ)
      have ht_Ioo : d_val * ξ * pf μ (y, ϑ) ∈ Ioo (-1 : ℝ) 1 := by
        rw [← ht_eq]; have ha := abs_le.mp ht_mem.1; exact ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
      have h1mt_pos : 0 < 1 - d_val * ξ * pf μ (y, ϑ) := by linarith only [ht_Ioo.2]
      have hBL_eq : d_val * BLf μ (y, ϑ) = Real.log (1 - d_val * ξ * pf μ (y, ϑ)) := by
        dsimp [BLf]; rw [hEc_eq, hA_eq, ht_eq]
        have hml := mul_logQuot ht_Ioo
        linarith only [hml]
      have hd'_eq : Real.exp (y.1 + d_val * BLf μ (y, ϑ)) = d_val * (1 - d_val * ξ * pf μ (y, ϑ)) := by
        rw [Real.exp_add, hBL_eq, Real.exp_log h1mt_pos]
      have hBL_np : BLf μ (y, ϑ) ≤ 0 := by
        have hA := hAL_range μ hμ (y, ϑ)
        have hpos : 0 ≤ ξ₀ * y.2.1 * ALf μ (y, ϑ) :=
          mul_nonneg (mul_nonneg hξ₀.le hE.1.le) (lt_of_lt_of_le hA_lo hA.1).le
        dsimp [BLf]; rw [hEc_eq]; linarith only [hpos]
      have hd'_le : Real.exp (y.1 + d_val * BLf μ (y, ϑ)) ≤ d_val := by
        rw [Real.exp_add]
        exact mul_le_of_le_one_right hd_pos.le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hd_pos.le hBL_np))
      have hε_pos : 0 < ε := mul_pos (sq_pos_of_pos hd_pos) (mul_pos hξ₀ hE.1)
      have hyE_eq : (y + d_val • Bf μ y ϑ).2.1 = ε / (ξ₀ * (Real.exp (y.1 + d_val * BLf μ (y, ϑ))) ^ 2) := by
        have hBE_f : y.2.1 + d_val * BEf μ (y, ϑ) = y.2.1 * Real.exp (-2 * d_val * BLf μ (y, ϑ)) := by
          dsimp [BEf, BLf]; rw [hEc_eq, show δf (y, ϑ) = d_val from hδ_eq]
          have hmb := mul_b (2 * d_val * ξ₀ * y.2.1 * ALf μ (y, ϑ))
          rw [show -2 * d_val * (-ξ₀ * y.2.1 * ALf μ (y, ϑ)) = 2 * d_val * ξ₀ * y.2.1 * ALf μ (y, ϑ) by ring]
          have hrew : y.2.1 + d_val * (2 * ξ₀ * y.2.1 ^ 2 * ALf μ (y, ϑ) *
              b (2 * d_val * ξ₀ * y.2.1 * ALf μ (y, ϑ))) =
              y.2.1 * (1 + (2 * d_val * ξ₀ * y.2.1 * ALf μ (y, ϑ)) *
                b (2 * d_val * ξ₀ * y.2.1 * ALf μ (y, ϑ))) := by ring
          rw [hrew, hmb]; ring
        change y.2.1 + d_val * BEf μ (y, ϑ) = _
        rw [hBE_f, Real.exp_add, mul_pow, show (Real.exp (d_val * BLf μ (y, ϑ))) ^ 2 =
            Real.exp (2 * (d_val * BLf μ (y, ϑ))) by rw [sq, ← Real.exp_add]; ring_nf]
        dsimp [ε, ξ, d_val]
        have he1 : Real.exp y.1 ≠ 0 := (Real.exp_pos _).ne'
        have he2 : Real.exp (2 * (Real.exp y.1 * BLf μ (y, ϑ))) ≠ 0 := (Real.exp_pos _).ne'
        rw [show Real.exp (-2 * Real.exp y.1 * BLf μ (y, ϑ)) =
            (Real.exp (2 * (Real.exp y.1 * BLf μ (y, ϑ))))⁻¹ by
          rw [← Real.exp_neg]; congr 1; ring]
        field_simp [hξ₀.ne', he1, he2]
      have hBu_eq : d_val * Buf μ (y, ϑ) =
          d_val * ξ * (y.2.2 * pf μ (y, ϑ) - gf μ (y, ϑ)) / (1 - d_val * ξ * pf μ (y, ϑ)) := by
        dsimp [Buf]; rw [hEc_eq, hχu_eq, huc_eq, ht_eq]; dsimp [ξ]; ring
      have hpf_eq : pf μ (y, ϑ) = (if pos then I.pInv else A.pFwd) μ ε (x, z, M) := by
        dsimp [pf]; rw [hψ_eq]; exact hg.2.2.2.1
      have hgf_eq : gf μ (y, ϑ) = (if pos then I.gInv else A.gFwd) μ ε (x, z, M) := by
        dsimp [gf]; rw [hψ_eq]; exact hg.2.2.2.2.1
      have hqf_eq : d_val ^ 2 * Qrf μ (y, ϑ) - d_val * ϑ =
          (if pos then -I.qInv μ ε (x, z, M) else A.qFwd μ ε (x, z, M)) := by
        dsimp [Qrf]; rw [hψ_eq]; linarith only [hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2]
      refine ⟨⟨hε_pos, hg.2.1.2⟩,
        ⟨hd_pos, by
          change Real.exp (y.1 + deltaExt d₀ y.1 * BLf μ (y, ϑ)) ≤ Real.exp y.1
          rw [hδ_eq]; exact hd'_le⟩,
        by
          change (y + deltaExt d₀ y.1 • Bf μ y ϑ).2.1 = ε / (ξ₀ * (Real.exp (y.1 + deltaExt d₀ y.1 * BLf μ (y, ϑ))) ^ 2)
          rw [hδ_eq]; exact hyE_eq,
        hg.1, ?_⟩
      change (if pos then I.Gh μ ε (x, z, M) else A.Fh μ ε (x, z, M)) = _
      have hdx_eq : d_val * (d_val * ξ) = ε := by dsimp [ε]; ring
      have hstep_x : x - σ * ε * pf μ (y, ϑ) = σ * Real.exp (y.1 + d_val * BLf μ (y, ϑ)) := by
        rw [hd'_eq]; dsimp [x]; linear_combination -σ * pf μ (y, ϑ) * hdx_eq
      have hstep_z : z - σ * ε * gf μ (y, ϑ) =
          σ * Real.exp (y.1 + d_val * BLf μ (y, ϑ)) * (y.2.2 + d_val * Buf μ (y, ϑ)) := by
        rw [hd'_eq, hBu_eq]; dsimp [z, x]
        field_simp [h1mt_pos.ne']
        linear_combination -σ * gf μ (y, ϑ) * hdx_eq
      have hstep_M : M + (d_val ^ 2 * Qrf μ (y, ϑ) - d_val * ϑ) =
          A.m0 μ (y.2.2 + d_val * Buf μ (y, ϑ)) + ((1 - d_val) * ϑ + d_val * Rf μ y ϑ) := by
        dsimp [Rf, M, m0]; rw [show δf (y, ϑ) = d_val from hδ_eq, hχb_eq, hχu_eq]; ring
      cases pos
      · change A.Fh μ ε (x, z, M) =
          (sideSgn false * Real.exp (y.1 + deltaExt d₀ y.1 * BLf μ (y, ϑ)),
           sideSgn false * Real.exp (y.1 + deltaExt d₀ y.1 * BLf μ (y, ϑ)) * (y.2.2 + deltaExt d₀ y.1 * Buf μ (y, ϑ)),
           A.m0 μ (y.2.2 + deltaExt d₀ y.1 * Buf μ (y, ϑ)) + ((1 - deltaExt d₀ y.1) * ϑ + deltaExt d₀ y.1 * Rf μ y ϑ))
        rw [hδ_eq]
        have hσ : σ = -1 := rfl
        have hpf' : pf μ (y, ϑ) = A.pFwd μ ε (x, z, M) := hpf_eq
        have hgf' : gf μ (y, ϑ) = A.gFwd μ ε (x, z, M) := hgf_eq
        have hqf' : d_val ^ 2 * Qrf μ (y, ϑ) - d_val * ϑ = A.qFwd μ ε (x, z, M) := hqf_eq
        rw [hσ] at hstep_x hstep_z
        change (x + ε * A.pFwd μ ε (x, z, M), z + ε * A.gFwd μ ε (x, z, M), M + A.qFwd μ ε (x, z, M)) =
          ((-1 : ℝ) * Real.exp (y.1 + d_val * BLf μ (y, ϑ)),
           (-1 : ℝ) * Real.exp (y.1 + d_val * BLf μ (y, ϑ)) * (y.2.2 + d_val * Buf μ (y, ϑ)),
           A.m0 μ (y.2.2 + d_val * Buf μ (y, ϑ)) + ((1 - d_val) * ϑ + d_val * Rf μ y ϑ))
        rw [← hpf', ← hgf', ← hqf']
        exact Prod.ext (by linarith only [hstep_x])
          (Prod.ext (by linarith only [hstep_z]) (by linarith only [hstep_M]))
      · change I.Gh μ ε (x, z, M) =
          (sideSgn true * Real.exp (y.1 + deltaExt d₀ y.1 * BLf μ (y, ϑ)),
           sideSgn true * Real.exp (y.1 + deltaExt d₀ y.1 * BLf μ (y, ϑ)) * (y.2.2 + deltaExt d₀ y.1 * Buf μ (y, ϑ)),
           A.m0 μ (y.2.2 + deltaExt d₀ y.1 * Buf μ (y, ϑ)) + ((1 - deltaExt d₀ y.1) * ϑ + deltaExt d₀ y.1 * Rf μ y ϑ))
        rw [hδ_eq]
        have hσ : σ = 1 := rfl
        have hpf' : pf μ (y, ϑ) = I.pInv μ ε (x, z, M) := hpf_eq
        have hgf' : gf μ (y, ϑ) = I.gInv μ ε (x, z, M) := hgf_eq
        have hqf' : d_val ^ 2 * Qrf μ (y, ϑ) - d_val * ϑ = -I.qInv μ ε (x, z, M) := hqf_eq
        rw [hσ] at hstep_x hstep_z
        rw [I.Gh_eq]
        change (x - ε * I.pInv μ ε (x, z, M), z - ε * I.gInv μ ε (x, z, M), M - I.qInv μ ε (x, z, M)) =
          ((1 : ℝ) * Real.exp (y.1 + d_val * BLf μ (y, ϑ)),
           (1 : ℝ) * Real.exp (y.1 + d_val * BLf μ (y, ϑ)) * (y.2.2 + d_val * Buf μ (y, ϑ)),
           A.m0 μ (y.2.2 + d_val * Buf μ (y, ϑ)) + ((1 - d_val) * ϑ + d_val * Rf μ y ϑ))
        rw [← hpf', ← hgf']
        exact Prod.ext (by linarith only [hstep_x])
          (Prod.ext (by linarith only [hstep_z]) (by linarith only [hqf', hstep_M]))
  }, hγ_sum, hγ_rϑ, hγ_ϑ, hξ_Ahi, h4dξA⟩

end AdaptedLocalData

end Passage24.Proof
