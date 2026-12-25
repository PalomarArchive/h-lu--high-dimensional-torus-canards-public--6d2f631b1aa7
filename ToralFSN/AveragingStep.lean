module

public import ToralFSN.AveragedDrifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics MeasureTheory Real
open scoped ContDiff
namespace ToralFSN

set_option linter.unusedSectionVars false

/-- Complex centre coordinate paired with the weak coordinate `(w, Z)`. -/
abbrev CState := ℂ × ℝ

/-- Scaled parameter pair `(v, δ)` with `ε = δ^2`, `μ = μ_*(δ^2) + δ^2 v`. -/
abbrev CPar := ℝ × ℝ

/-- Infinitesimal rotation `J (w, Z) = (i w, 0)`. -/
def J_clm : CState →L[ℝ] CState :=
  ((Complex.I • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
    (0 : CState →L[ℝ] ℝ)

@[simp] lemma J_clm_apply (u : CState) : J_clm u = (Complex.I * u.1, 0) := by
  simp [J_clm]

/-- Finite rotation `S_θ (w, Z) = (e^{i θ} w, Z)` as a continuous `ℝ`-linear map. -/
def rotS_clm (θ : ℝ) : CState →L[ℝ] CState :=
  (((Complex.exp (Complex.I * θ) • ContinuousLinearMap.id ℝ ℂ).comp
      (ContinuousLinearMap.fst ℝ ℂ ℝ))).prod (ContinuousLinearMap.snd ℝ ℂ ℝ)

@[simp] lemma rotS_clm_apply (θ : ℝ) (u : CState) :
    rotS_clm θ u = (Complex.exp (Complex.I * θ) * u.1, u.2) := by
  simp [rotS_clm]

lemma rotS_clm_zero (u : CState) : rotS_clm 0 u = u := by
  ext <;> simp [rotS_clm_apply]

lemma rotS_clm_add (θ φ : ℝ) (u : CState) :
    rotS_clm θ (rotS_clm φ u) = rotS_clm (θ + φ) u := by
  apply Prod.ext
  · simp only [rotS_clm_apply, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · simp [rotS_clm_apply]

lemma rotS_clm_neg_comp (θ : ℝ) (u : CState) : rotS_clm (-θ) (rotS_clm θ u) = u := by
  rw [rotS_clm_add, neg_add_cancel, rotS_clm_zero]

lemma rotS_clm_comp_neg (θ : ℝ) (u : CState) : rotS_clm θ (rotS_clm (-θ) u) = u := by
  rw [rotS_clm_add, add_neg_cancel, rotS_clm_zero]

lemma rotS_clm_periodic (θ : ℝ) (u : CState) :
    rotS_clm (θ + 2 * Real.pi) u = rotS_clm θ u := by
  apply Prod.ext
  · simp only [rotS_clm_apply]
    congr 1
    rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * θ + 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · simp [rotS_clm_apply]

lemma rotS_clm_comm_J (θ : ℝ) (u : CState) :
    rotS_clm θ (J_clm u) = J_clm (rotS_clm θ u) := by
  apply Prod.ext
  · simp only [rotS_clm_apply, J_clm_apply]; ring
  · simp [rotS_clm_apply, J_clm_apply]

lemma rotS_clm_norm (θ : ℝ) (u : CState) : ‖rotS_clm θ u‖ = ‖u‖ := by
  have h1 : ‖Complex.exp (Complex.I * (θ : ℂ)) * u.1‖ = ‖u.1‖ := by
    rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp [Prod.norm_def, rotS_clm_apply]

lemma rotS_mem_ball {r : ℝ} {u : CState} {p : CPar}
    (h : (u, p) ∈ Metric.ball ((0 : CState), (0 : CPar)) r) (θ : ℝ) :
    (rotS_clm θ u, p) ∈ Metric.ball ((0 : CState), (0 : CPar)) r := by
  rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, rotS_clm_norm]
  rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right] at h
  exact h

lemma rotS_mem_ball_state {r : ℝ} {u : CState} (h : u ∈ Metric.ball (0 : CState) r) (θ : ℝ) :
    rotS_clm θ u ∈ Metric.ball (0 : CState) r := by
  rw [Metric.mem_ball, dist_zero_right, rotS_clm_norm]
  rwa [Metric.mem_ball, dist_zero_right] at h

lemma contDiffAt_rotS (u : CState) (t : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : CState × ℝ => rotS_clm q.2 q.1) (u, t) := by
  have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : CState × ℝ => Complex.I * Complex.ofRealCLM q.2) (u, t) :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (u, t) contDiffAt_snd)
  have hexp_c : ContDiffAt ℂ (⊤ : ℕ∞) Complex.exp (Complex.I * Complex.ofRealCLM t) :=
    (Complex.contDiff_exp (n := (⊤ : ℕ∞))).contDiffAt
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : CState × ℝ => Complex.exp (Complex.I * Complex.ofRealCLM q.2)) (u, t) :=
    ContDiffAt.comp (g := Complex.exp) (f := fun q : CState × ℝ => Complex.I * Complex.ofRealCLM q.2)
      (u, t) (hexp_c.restrict_scalars ℝ) harg
  exact (hexp.mul contDiffAt_fst.fst).prodMk contDiffAt_fst.snd

lemma hasDerivAt_rotS (u : CState) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rotS_clm s u) (J_clm (rotS_clm t u)) t := by
  have harg : HasDerivAt (fun s : ℝ => Complex.I * Complex.ofRealCLM s) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul Complex.I
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * s))
      (Complex.I * Complex.exp (Complex.I * t)) t := by
    refine (harg.cexp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp [Complex.ofRealCLM_apply]
    · simp [Complex.ofRealCLM_apply]; ring
  exact ((hexp.mul_const u.1).prodMk (hasDerivAt_const t u.2)).congr_deriv (by
    apply Prod.ext <;> simp [J_clm_apply, rotS_clm_apply]; ring)

lemma hasDerivAt_rotS_neg (u : CState) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rotS_clm (-s) u) (-J_clm (rotS_clm (-t) u)) t := by
  have h := HasDerivAt.scomp t (hasDerivAt_rotS u (-t)) (hasDerivAt_neg t)
  exact h.congr_deriv (by simp)

/-- Rotation-equivariant projector `𝒫 K (u) = (2π)⁻¹ ∫₀^{2π} S_{-t} K(S_t u) dt`. -/
def projP (K : CState → CState) (u : CState) : CState :=
  (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), rotS_clm (-t) (K (rotS_clm t u))

/-- Angular derivative operator `𝒟 K (u) = D K(u) (J u) - J (K u)`. -/
def opD (K : CState → CState) (u : CState) : CState :=
  fderiv ℝ K u (J_clm u) - J_clm (K u)

/-- Mean-zero angular primitive `𝒟⁻¹ K (u) = (2π)⁻¹ ∫₀^{2π} (t - π) S_{-t} K(S_t u) dt`. -/
def invD (K : CState → CState) (u : CState) : CState :=
  (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), (t - Real.pi) • rotS_clm (-t) (K (rotS_clm t u))

/-- Planar centre vector field `W_w(w, Z) = Ω(w) J(w, Z)`. -/
def W_w (a : ℝ) (u : CState) : CState :=
  (omegaXi a u.1) • J_clm u

/-- Frequency-shear operator `ℬ K (u) = dΩ(u.1)(K(u).1) J u`. -/
def opB (a : ℝ) (K : CState → CState) (u : CState) : CState :=
  (fderiv ℝ (omegaXi a) u.1 (K u).1) • J_clm u

/-- Homological operator `ℒ K = D K (W_w) - D W_w (K)`. -/
def opL (a : ℝ) (K : CState → CState) (u : CState) : CState :=
  fderiv ℝ K u (W_w a u) - fderiv ℝ (W_w a) u (K u)

/-- Inverse of `ℒ` on the zero-mean subspace `𝒫 K = 0`. -/
def invL (a : ℝ) (K : CState → CState) (u : CState) : CState :=
  (omegaXi a u.1)⁻¹ • invD K u + ((omegaXi a u.1) ^ 2)⁻¹ • invD (opB a (invD K)) u

/-- Parametric rotation projector on `CState × P → CState`. -/
def projPParam {P : Type} (K : CState × P → CState) (q : CState × P) : CState :=
  projP (fun u => K (u, q.2)) q.1

/-- Parametric angular primitive on `CState × P → CState`. -/
def invDParam {P : Type} (K : CState × P → CState) (q : CState × P) : CState :=
  invD (fun u => K (u, q.2)) q.1

/-- Parametric homological inverse on `CState × P → CState`. -/
def invLParam {P : Type} (a : ℝ) (K : CState × P → CState) (q : CState × P) : CState :=
  invL a (fun u => K (u, q.2)) q.1

private lemma rotConj_periodic (K : CState → CState) (u : CState) :
    Function.Periodic (fun t : ℝ => rotS_clm (-t) (K (rotS_clm t u))) (2 * Real.pi) := by
  intro t
  dsimp only
  rw [rotS_clm_periodic]
  have hneg : -(t + 2 * Real.pi) = -t - 2 * Real.pi := by ring
  rw [hneg]
  have h := rotS_clm_periodic (-t - 2 * Real.pi) (K (rotS_clm t u))
  simpa [sub_add_cancel] using h.symm

private lemma rotS_intervalIntegral (θ : ℝ) (f : ℝ → CState) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), rotS_clm θ (f t) =
      rotS_clm θ (∫ t in (0 : ℝ)..(2 * Real.pi), f t) := by
  by_cases hi : IntervalIntegrable f volume 0 (2 * Real.pi)
  · exact (rotS_clm θ).intervalIntegral_comp_comm hi
  · have hni : ¬ IntervalIntegrable (fun t : ℝ => rotS_clm θ (f t)) volume 0 (2 * Real.pi) := by
      intro hgood
      apply hi
      have hback : IntervalIntegrable (fun t : ℝ => rotS_clm (-θ) (rotS_clm θ (f t))) volume 0 (2 * Real.pi) :=
        intervalIntegrable_iff.mpr ((rotS_clm (-θ)).integrable_comp (intervalIntegrable_iff.mp hgood))
      exact hback.congr fun t _ => rotS_clm_neg_comp θ (f t)
    rw [intervalIntegral.integral_undef hni, intervalIntegral.integral_undef hi, map_zero]

theorem projP_equiv (K : CState → CState) (θ : ℝ) (u : CState) :
    projP K (rotS_clm θ u) = rotS_clm θ (projP K u) := by
  unfold projP
  rw [map_smul]
  congr 1
  have hcomp : ∫ t in (0 : ℝ)..(2 * Real.pi), rotS_clm (-t) (K (rotS_clm t (rotS_clm θ u))) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), rotS_clm θ (rotS_clm (-(t + θ)) (K (rotS_clm (t + θ) u))) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [rotS_clm_add t θ u, rotS_clm_add θ (-(t + θ))]
    congr 2; ring
  rw [hcomp, rotS_intervalIntegral]
  congr 1
  let g : ℝ → CState := fun t => rotS_clm (-t) (K (rotS_clm t u))
  have hp := rotConj_periodic K u
  change ∫ t in (0 : ℝ)..(2 * Real.pi), g (t + θ) = ∫ t in (0 : ℝ)..(2 * Real.pi), g t
  rw [intervalIntegral.integral_comp_add_right g θ, zero_add,
    show 2 * Real.pi + θ = θ + 2 * Real.pi by ring, hp.intervalIntegral_add_eq θ 0, zero_add]

theorem projP_of_equiv {K : CState → CState} {u : CState}
    (heq : ∀ t : ℝ, K (rotS_clm t u) = rotS_clm t (K u)) :
    projP K u = K u := by
  unfold projP
  simp_rw [heq, rotS_clm_neg_comp]
  rw [intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne'), one_smul]

theorem projP_zero {K : CState → CState} (hz : K 0 = 0) : projP K 0 = 0 := by
  have hz' : K (0, 0) = (0, 0) := hz
  unfold projP
  simp [hz']

theorem invD_zero {K : CState → CState} (hz : K 0 = 0) : invD K 0 = 0 := by
  have hz' : K (0, 0) = (0, 0) := hz
  unfold invD
  simp [hz']

theorem projP_idem (K : CState → CState) (u : CState) : projP (projP K) u = projP K u :=
  projP_of_equiv (fun t => projP_equiv K t u)

theorem projPParam_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : CState × P → CState} {p₀ : P} (hK : SmoothNear K (0, p₀)) :
    SmoothNear (projPParam K) (0, p₀) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hK
  let u := Metric.ball ((0 : CState), p₀) r
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (q : CState × P) (t : ℝ) => rotS_clm (-t) (K (rotS_clm t q.1, q.2)))
      (u ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
    intro ⟨⟨x, p⟩, t⟩ hmem
    have hrot : (rotS_clm t x, p) ∈ Metric.ball ((0 : CState), p₀) r := by
      have hm := hmem.1
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right] at hm ⊢
      rwa [rotS_clm_norm]
    have hsm : ContDiffAt ℝ (⊤ : ℕ∞) K (rotS_clm t x, p) :=
      (hball (Metric.mem_ball.mp hrot)).of_le (by simp)
    have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : (CState × P) × ℝ => (rotS_clm w.2 w.1.1, w.1.2)) ((x, p), t) :=
      ((contDiffAt_rotS x t).comp ((x, p), t) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).prodMk
        contDiffAt_fst.snd
    have hinner := ContDiffAt.comp (g := K) (f := fun w : (CState × P) × ℝ => (rotS_clm w.2 w.1.1, w.1.2))
      ((x, p), t) hsm harg
    have hrot_neg := contDiffAt_rotS (K (rotS_clm t x, p)) (-t)
    exact (ContDiffAt.comp (g := fun q : CState × ℝ => rotS_clm q.2 q.1)
      (f := fun w : (CState × P) × ℝ => (K (rotS_clm w.2 w.1.1, w.1.2), -w.2))
      ((x, p), t) hrot_neg (hinner.prodMk contDiffAt_snd.neg)).contDiffWithinAt
  have hi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : CState × P => ∫ t in (0 : ℝ)..(2 * Real.pi), rotS_clm (-t) (K (rotS_clm t q.1, q.2))) u :=
    hF.parametric_intervalIntegral Metric.isOpen_ball
  filter_upwards [Metric.ball_mem_nhds ((0 : CState), p₀) hr] with q hq
  have hsm := contDiffAt_infty.mpr fun m =>
    (hi.contDiffAt (Metric.isOpen_ball.mem_nhds hq)).of_le (by exact_mod_cast le_top)
  exact ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ CState).contDiff.contDiffAt.comp q hsm

theorem invDParam_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : CState × P → CState} {p₀ : P} (hK : SmoothNear K (0, p₀)) :
    SmoothNear (invDParam K) (0, p₀) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hK
  let u := Metric.ball ((0 : CState), p₀) r
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (q : CState × P) (t : ℝ) => (t - Real.pi) • rotS_clm (-t) (K (rotS_clm t q.1, q.2)))
      (u ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
    intro ⟨⟨x, p⟩, t⟩ hmem
    have hrot : (rotS_clm t x, p) ∈ Metric.ball ((0 : CState), p₀) r := by
      have hm := hmem.1
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right] at hm ⊢
      rwa [rotS_clm_norm]
    have hsm : ContDiffAt ℝ (⊤ : ℕ∞) K (rotS_clm t x, p) :=
      (hball (Metric.mem_ball.mp hrot)).of_le (by simp)
    have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : (CState × P) × ℝ => (rotS_clm w.2 w.1.1, w.1.2)) ((x, p), t) :=
      ((contDiffAt_rotS x t).comp ((x, p), t) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).prodMk
        contDiffAt_fst.snd
    have hinner := ContDiffAt.comp (g := K) (f := fun w : (CState × P) × ℝ => (rotS_clm w.2 w.1.1, w.1.2))
      ((x, p), t) hsm harg
    have hrot_neg := contDiffAt_rotS (K (rotS_clm t x, p)) (-t)
    have hmid := ContDiffAt.comp (g := fun q : CState × ℝ => rotS_clm q.2 q.1)
      (f := fun w : (CState × P) × ℝ => (K (rotS_clm w.2 w.1.1, w.1.2), -w.2))
      ((x, p), t) hrot_neg (hinner.prodMk contDiffAt_snd.neg)
    exact ((contDiffAt_snd.sub contDiffAt_const).smul hmid).contDiffWithinAt
  have hi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : CState × P => ∫ t in (0 : ℝ)..(2 * Real.pi), (t - Real.pi) • rotS_clm (-t) (K (rotS_clm t q.1, q.2))) u :=
    hF.parametric_intervalIntegral Metric.isOpen_ball
  filter_upwards [Metric.ball_mem_nhds ((0 : CState), p₀) hr] with q hq
  have hsm := contDiffAt_infty.mpr fun m =>
    (hi.contDiffAt (Metric.isOpen_ball.mem_nhds hq)).of_le (by exact_mod_cast le_top)
  exact ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ CState).contDiff.contDiffAt.comp q hsm

lemma rotConj_hasDerivAt_zero {K : CState → CState} {u : CState} (hK : DifferentiableAt ℝ K u) :
    HasDerivAt (fun s : ℝ => rotS_clm (-s) (K (rotS_clm s u))) (opD K u) 0 := by
  have hf : HasDerivAt (fun s : ℝ => K (rotS_clm s u)) (fderiv ℝ K u (J_clm u)) 0 := by
    have h1 : HasFDerivAt K (fderiv ℝ K u) (rotS_clm 0 u) := by
      rw [rotS_clm_zero]; exact hK.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => rotS_clm s u) (J_clm u) 0 := by
      simpa [rotS_clm_zero] using hasDerivAt_rotS u 0
    exact h1.comp_hasDerivAt 0 h2
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((-s : ℝ) : ℂ))) (-Complex.I) 0 := by
    have harg : HasDerivAt (fun s : ℝ => Complex.I * Complex.ofRealCLM (-s)) (-Complex.I) 0 := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_neg (0 : ℝ))).const_mul Complex.I
    refine (harg.cexp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp [Complex.ofRealCLM_apply]
    · simp [Complex.ofRealCLM_apply]
  have hf1 : HasDerivAt (fun s : ℝ => (K (rotS_clm s u)).1) (fderiv ℝ K u (J_clm u)).1 0 :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0 hf
  have hf2 : HasDerivAt (fun s : ℝ => (K (rotS_clm s u)).2) (fderiv ℝ K u (J_clm u)).2 0 :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0 hf
  refine ((hexp.mul hf1).prodMk hf2).congr_deriv ?_
  apply Prod.ext
  · simp [opD, J_clm_apply]; ring
  · simp [opD, J_clm_apply]

/-- Mean-zero angular primitive of a `2π`-periodic Banach-space-valued function has zero mean. -/
lemma angularPrimitive_mean_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : ℝ → E} (hc : Continuous h) (hp : Function.Periodic h (2 * Real.pi))
    (hm : ∫ t in (0 : ℝ)..(2 * Real.pi), h t = 0) :
    ∫ s in (0 : ℝ)..(2 * Real.pi),
      ((2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), (t - Real.pi) • h (t + s)) = 0 := by
  let G : ℝ → E := fun x => ∫ u in (0 : ℝ)..x, h u
  have hGd : ∀ x : ℝ, HasDerivAt G (h x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hGd x).continuousAt
  have hGp : Function.Periodic G (2 * Real.pi) := fun x => by
    dsimp only [G]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
      (hc.intervalIntegrable x (x + 2 * Real.pi)), hp.intervalIntegral_add_eq x 0, zero_add, hm, add_zero]
  have heval : ∀ s : ℝ,
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), (t - Real.pi) • h (t + s) =
        G s - (2 * Real.pi)⁻¹ • ∫ u in (0 : ℝ)..(2 * Real.pi), G u := by
    intro s
    have hftc : ∫ t in (0 : ℝ)..(2 * Real.pi), (G (t + s) + (t - Real.pi) • h (t + s)) =
        (2 * Real.pi) • G s := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun x : ℝ => (x - Real.pi) • G (x + s))
            (G (t + s) + (t - Real.pi) • h (t + s)) t := fun t _ => by
        have h1 : HasDerivAt (fun x : ℝ => x - Real.pi) 1 t := (hasDerivAt_id t).sub_const Real.pi
        have h2 : HasDerivAt (fun x : ℝ => G (x + s)) (h (t + s)) t := by
          have h' := HasDerivAt.scomp t (hGd (t + s)) ((hasDerivAt_id t).add_const s)
          exact h'.congr_deriv (one_smul ℝ _)
        have hsm := h1.smul h2
        refine hsm.congr_deriv ?_
        rw [one_smul, add_comm]
      have hci : IntervalIntegrable (fun t : ℝ => G (t + s) + (t - Real.pi) • h (t + s)) volume 0 (2 * Real.pi) :=
        ((hGc.comp (continuous_id.add continuous_const)).add
          ((continuous_id.sub continuous_const).smul (hc.comp (continuous_id.add continuous_const)))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
      rw [show 2 * Real.pi + s = s + 2 * Real.pi by ring, hGp s, zero_add, sub_smul, zero_sub, neg_smul,
        sub_neg_eq_add, sub_add_cancel]
    have hGint : IntervalIntegrable (fun t : ℝ => G (t + s)) volume 0 (2 * Real.pi) :=
      (hGc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    have hhint : IntervalIntegrable (fun t : ℝ => (t - Real.pi) • h (t + s)) volume 0 (2 * Real.pi) :=
      ((continuous_id.sub continuous_const).smul (hc.comp (continuous_id.add continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hGint hhint] at hftc
    have hGs : ∫ t in (0 : ℝ)..(2 * Real.pi), G (t + s) = ∫ u in (0 : ℝ)..(2 * Real.pi), G u := by
      rw [intervalIntegral.integral_comp_add_right G s, zero_add,
        show 2 * Real.pi + s = s + 2 * Real.pi by ring, hGp.intervalIntegral_add_eq s 0, zero_add]
    rw [hGs] at hftc
    have hsub : ∫ t in (0 : ℝ)..(2 * Real.pi), (t - Real.pi) • h (t + s) =
        (2 * Real.pi) • G s - ∫ u in (0 : ℝ)..(2 * Real.pi), G u :=
      eq_sub_of_add_eq' hftc
    rw [hsub, smul_sub, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne'), one_smul]
  simp_rw [heval]
  rw [intervalIntegral.integral_sub (hGc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne'), one_smul, sub_self]

private lemma cont_rotConj {K : CState → CState} {u : CState}
    (hK : ∀ t : ℝ, ContinuousAt K (rotS_clm t u)) :
    Continuous (fun t : ℝ => rotS_clm (-t) (K (rotS_clm t u))) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hmul : ContinuousAt (fun s : ℝ => rotS_clm s u) t := (hasDerivAt_rotS u t).continuousAt
  have hKt : ContinuousAt (fun s : ℝ => K (rotS_clm s u)) t :=
    ContinuousAt.comp (g := K) (f := fun s : ℝ => rotS_clm s u) (hK t) hmul
  have harg : ContinuousAt (fun s : ℝ => (K (rotS_clm s u), -s)) t :=
    hKt.prodMk continuousAt_id.neg
  exact ContinuousAt.comp (g := fun q : CState × ℝ => rotS_clm q.2 q.1)
    (f := fun s : ℝ => (K (rotS_clm s u), -s))
    (contDiffAt_rotS (K (rotS_clm t u)) (-t)).continuousAt harg

theorem projP_invD_zero {K : CState → CState} {u : CState}
    (hK : ∀ t : ℝ, ContinuousAt K (rotS_clm t u))
    (hm : projP K u = 0) :
    projP (invD K) u = 0 := by
  let h : ℝ → CState := fun t => rotS_clm (-t) (K (rotS_clm t u))
  have hc : Continuous h := cont_rotConj hK
  have hp : Function.Periodic h (2 * Real.pi) := rotConj_periodic K u
  have hmint : ∫ t in (0 : ℝ)..(2 * Real.pi), h t = 0 := by
    have : (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), h t = 0 := hm
    exact (smul_eq_zero.mp this).resolve_left (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne'))
  have hrot : ∀ s : ℝ, rotS_clm (-s) (invD K (rotS_clm s u)) =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), (t - Real.pi) • h (t + s) := by
    intro s
    unfold invD
    rw [map_smul]
    congr 1
    rw [← rotS_intervalIntegral (-s)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [h]
    rw [map_smul, rotS_clm_add (-s) (-t), rotS_clm_add t s u]
    congr 2; congr 1; ring
  unfold projP
  change (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi), rotS_clm (-s) (invD K (rotS_clm s u)) = 0
  simp_rw [hrot]
  rw [angularPrimitive_mean_zero hc hp hmint, smul_zero]

theorem opD_invD {K : CState → CState} {u : CState}
    (hsm : DifferentiableAt ℝ (invD K) u)
    (hK : ∀ t : ℝ, ContinuousAt K (rotS_clm t u))
    (hm : projP K u = 0) :
    opD (invD K) u = K u := by
  let h : ℝ → CState := fun t => rotS_clm (-t) (K (rotS_clm t u))
  have hc : Continuous h := cont_rotConj hK
  have hp : Function.Periodic h (2 * Real.pi) := rotConj_periodic K u
  have hmint : ∫ t in (0 : ℝ)..(2 * Real.pi), h t = 0 := by
    have : (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), h t = 0 := hm
    exact (smul_eq_zero.mp this).resolve_left (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne'))
  have hrot : ∀ s : ℝ, rotS_clm (-s) (invD K (rotS_clm s u)) =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), (t - Real.pi) • h (t + s) := by
    intro s
    unfold invD
    rw [map_smul]
    congr 1
    rw [← rotS_intervalIntegral (-s)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [h]
    rw [map_smul, rotS_clm_add (-s) (-t), rotS_clm_add t s u]
    congr 2; congr 1; ring
  have h1 := rotConj_hasDerivAt_zero hsm
  have h2 := angularPrimitive_deriv hc hp hmint 0
  rw [show (fun s : ℝ => rotS_clm (-s) (invD K (rotS_clm s u))) =
    fun s : ℝ => (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), (t - Real.pi) • h (t + s) from
    funext hrot] at h1
  simpa [h, rotS_clm_zero] using h1.unique h2

lemma opD_smul_inv {f : CState → ℝ} {K : CState → CState} {u : CState}
    (hinv : ∀ t : ℝ, f (rotS_clm t u) = f u)
    (hK : DifferentiableAt ℝ K u) (hf : DifferentiableAt ℝ f u) :
    opD (fun x => f x • K x) u = f u • opD K u := by
  have h1 : HasDerivAt (fun s : ℝ => rotS_clm (-s) (f (rotS_clm s u) • K (rotS_clm s u)))
      (opD (fun x => f x • K x) u) 0 := rotConj_hasDerivAt_zero (hf.smul hK)
  have h2 := (rotConj_hasDerivAt_zero hK).const_smul (f u)
  have heq : (fun s : ℝ => rotS_clm (-s) (f (rotS_clm s u) • K (rotS_clm s u))) =
      fun s : ℝ => f u • rotS_clm (-s) (K (rotS_clm s u)) := by
    funext s; rw [map_smul, hinv s]
  rw [heq] at h1
  exact h1.unique h2

lemma fderiv_omegaXi_rotInv {a : ℝ} {w : ℂ} (hsm : DifferentiableAt ℝ (omegaXi a) w)
    (t : ℝ) (hsm_rot : DifferentiableAt ℝ (omegaXi a) (Complex.exp (Complex.I * t) * w)) (v : ℂ) :
    fderiv ℝ (omegaXi a) (Complex.exp (Complex.I * t) * w) (Complex.exp (Complex.I * t) * v) =
      fderiv ℝ (omegaXi a) w v := by
  let rotC : ℂ →L[ℝ] ℂ := Complex.exp (Complex.I * t) • ContinuousLinearMap.id ℝ ℂ
  have hcomp : HasFDerivAt (fun z : ℂ => omegaXi a (rotC z))
      ((fderiv ℝ (omegaXi a) (rotC w)).comp rotC) w :=
    hsm_rot.hasFDerivAt.comp w rotC.hasFDerivAt
  have heq : (fun z : ℂ => omegaXi a (rotC z)) = omegaXi a := funext fun z => omegaXi_rotInv a t z
  rw [heq] at hcomp
  exact DFunLike.congr_fun (hcomp.unique hsm.hasFDerivAt) v

lemma fderiv_omegaXi_J {a : ℝ} {w : ℂ} (hsm : DifferentiableAt ℝ (omegaXi a) w) :
    fderiv ℝ (omegaXi a) w (Complex.I * w) = 0 := by
  have hlin : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * s) * w) (Complex.I * w) 0 := by
    have harg : HasDerivAt (fun s : ℝ => Complex.I * Complex.ofRealCLM s) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).const_mul Complex.I
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * s)) Complex.I 0 := by
      refine (harg.cexp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp [Complex.ofRealCLM_apply]
      · simp [Complex.ofRealCLM_apply]
    exact hexp.mul_const w
  have hd : HasFDerivAt (omegaXi a) (fderiv ℝ (omegaXi a) w) (Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * w) := by
    simpa using hsm.hasFDerivAt
  have h1 := hd.comp_hasDerivAt 0 hlin
  have h2 : HasDerivAt (fun s : ℝ => omegaXi a (Complex.exp (Complex.I * s) * w)) 0 0 := by
    have : (fun s : ℝ => omegaXi a (Complex.exp (Complex.I * s) * w)) = fun _ => omegaXi a w :=
      funext fun s => omegaXi_rotInv a s w
    rw [this]; exact hasDerivAt_const 0 _
  exact h1.unique h2

lemma opB_rotConj {a : ℝ} {K : CState → CState} {u : CState}
    (hsm : ∀ t : ℝ, DifferentiableAt ℝ (omegaXi a) (Complex.exp (Complex.I * t) * u.1)) (t : ℝ) :
    rotS_clm (-t) (opB a K (rotS_clm t u)) =
      (fderiv ℝ (omegaXi a) u.1 (rotS_clm (-t) (K (rotS_clm t u))).1) • J_clm u := by
  unfold opB
  rw [map_smul, rotS_clm_comm_J, rotS_clm_neg_comp]
  congr 1
  have h1 := fderiv_omegaXi_rotInv (by simpa using hsm 0) t (hsm t)
    (Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) * (K (rotS_clm t u)).1)
  have hmul : Complex.exp (Complex.I * t) *
      (Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) * (K (rotS_clm t u)).1) = (K (rotS_clm t u)).1 := by
    rw [← mul_assoc, ← Complex.exp_add,
      show Complex.I * (t : ℂ) + Complex.I * ((-t : ℝ) : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  have h1' : fderiv ℝ (omegaXi a) (rotS_clm t u).1 (K (rotS_clm t u)).1 =
      fderiv ℝ (omegaXi a) u.1 (Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) * (K (rotS_clm t u)).1) := by
    conv_lhs => rw [show (rotS_clm t u).1 = Complex.exp (Complex.I * t) * u.1 from rfl, ← hmul]
    exact h1
  exact h1'

lemma opB_invD_comm {a : ℝ} {K : CState → CState} {u : CState}
    (hsm : ∀ t : ℝ, DifferentiableAt ℝ (omegaXi a) (Complex.exp (Complex.I * t) * u.1))
    (hK : ∀ t : ℝ, ContinuousAt K (rotS_clm t u)) :
    opB a (invD K) u = invD (opB a K) u := by
  let L : CState →L[ℝ] CState :=
    ((fderiv ℝ (omegaXi a) u.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight (J_clm u)
  let h : ℝ → CState := fun t => (t - Real.pi) • rotS_clm (-t) (K (rotS_clm t u))
  have hc : Continuous h := (continuous_id.sub continuous_const).smul (cont_rotConj hK)
  have hL : opB a (invD K) u = (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), L (h t) := by
    change L (invD K u) = _
    unfold invD
    rw [map_smul, L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  rw [hL]
  unfold invD
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [opB_rotConj hsm t]
  change L (h t) = (t - Real.pi) • L (rotS_clm (-t) (K (rotS_clm t u)))
  exact map_smul L _ _

theorem projP_opB_zero {a : ℝ} {K : CState → CState} {u : CState}
    (hsm : ∀ t : ℝ, DifferentiableAt ℝ (omegaXi a) (Complex.exp (Complex.I * t) * u.1))
    (hK : ∀ t : ℝ, ContinuousAt K (rotS_clm t u))
    (hm : projP K u = 0) :
    projP (opB a K) u = 0 := by
  let L : CState →L[ℝ] CState :=
    ((fderiv ℝ (omegaXi a) u.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight (J_clm u)
  let h : ℝ → CState := fun t => rotS_clm (-t) (K (rotS_clm t u))
  have hc : Continuous h := cont_rotConj hK
  unfold projP
  have h1 : (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), rotS_clm (-t) (opB a K (rotS_clm t u)) =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), L (h t) := by
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [opB_rotConj hsm t]; rfl
  rw [h1, L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _), ← map_smul]
  change L (projP K u) = 0
  rw [hm, map_zero]

lemma opB_opB_zero {a : ℝ} {K : CState → CState} {u : CState}
    (hsm : DifferentiableAt ℝ (omegaXi a) u.1) :
    opB a (opB a K) u = 0 := by
  unfold opB
  have h1 : ((fderiv ℝ (omegaXi a) u.1 (K u).1) • J_clm u).1 =
      (fderiv ℝ (omegaXi a) u.1 (K u).1) • (Complex.I * u.1) := by
    simp [J_clm_apply]
  rw [h1, map_smul, smul_eq_mul, fderiv_omegaXi_J hsm, mul_zero, zero_smul]

lemma opB_smul_inv {a : ℝ} {f : CState → ℝ} {K : CState → CState} (u : CState) :
    opB a (fun x => f x • K x) u = f u • opB a K u := by
  unfold opB
  rw [show (f u • K u).1 = f u • (K u).1 from rfl, map_smul, smul_eq_mul, mul_smul]

lemma opB_add {a : ℝ} {K1 K2 : CState → CState} (u : CState) :
    opB a (fun x => K1 x + K2 x) u = opB a K1 u + opB a K2 u := by
  unfold opB
  simp [add_smul]

lemma opD_add {K1 K2 : CState → CState} {u : CState}
    (h1 : DifferentiableAt ℝ K1 u) (h2 : DifferentiableAt ℝ K2 u) :
    opD (fun x => K1 x + K2 x) u = opD K1 u + opD K2 u := by
  have hd : HasDerivAt (fun s : ℝ => rotS_clm (-s) (K1 (rotS_clm s u) + K2 (rotS_clm s u)))
      (opD (fun x => K1 x + K2 x) u) 0 := rotConj_hasDerivAt_zero (h1.add h2)
  have hd' := (rotConj_hasDerivAt_zero h1).add (rotConj_hasDerivAt_zero h2)
  have heq : (fun s : ℝ => rotS_clm (-s) (K1 (rotS_clm s u) + K2 (rotS_clm s u))) =
      fun s : ℝ => rotS_clm (-s) (K1 (rotS_clm s u)) + rotS_clm (-s) (K2 (rotS_clm s u)) :=
    funext fun s => map_add _ _ _
  rw [heq] at hd
  exact hd.unique hd'

lemma fderiv_W_w {a : ℝ} {u : CState} (hsm : DifferentiableAt ℝ (omegaXi a) u.1) (v : CState) :
    fderiv ℝ (W_w a) u v = (omegaXi a u.1) • J_clm v + (fderiv ℝ (omegaXi a) u.1 v.1) • J_clm u := by
  have h1 : HasFDerivAt (fun x : CState => omegaXi a x.1)
      ((fderiv ℝ (omegaXi a) u.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) u :=
    hsm.hasFDerivAt.comp u (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : CState => J_clm x) J_clm u := J_clm.hasFDerivAt
  have hprod : HasFDerivAt (W_w a) _ u := h1.smul h2
  have h := DFunLike.congr_fun hprod.fderiv v
  simpa [add_comm] using h

theorem opL_eq {a : ℝ} {K : CState → CState} {u : CState}
    (hsm : DifferentiableAt ℝ (omegaXi a) u.1) (_hK : DifferentiableAt ℝ K u) :
    opL a K u = (omegaXi a u.1) • opD K u - opB a K u := by
  change fderiv ℝ K u (omegaXi a u.1 • J_clm u) - fderiv ℝ (W_w a) u (K u) = _
  rw [fderiv_W_w hsm (K u), map_smul]
  unfold opD opB
  rw [smul_sub]; abel

theorem invL_zero {a : ℝ} {K : CState → CState} (hz : K 0 = 0) : invL a K 0 = 0 := by
  unfold invL
  rw [invD_zero hz]
  have hB0 : opB a (invD K) 0 = 0 := by unfold opB; simp [invD_zero hz]
  rw [invD_zero hB0]
  simp

theorem invLParam_smooth {a : ℝ} (ha : 0 < a) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : CState × P → CState} {p₀ : P} (hK : SmoothNear K (0, p₀)) :
    SmoothNear (invLParam a K) (0, p₀) := by
  have h1 : SmoothNear (invDParam K) (0, p₀) := invDParam_smooth hK
  have hom_to : Tendsto (fun q : CState × P => q.1.1) (𝓝 (0, p₀)) (𝓝 0) :=
    continuous_fst.fst.tendsto _
  have hom_sm : SmoothNear (fun q : CState × P => omegaXi a q.1.1) (0, p₀) := by
    filter_upwards [hom_to.eventually (omegaXi_smooth ha)] with q hq
    exact ContDiffAt.comp (g := omegaXi a) (f := fun x : CState × P => x.1.1) q hq contDiffAt_fst.fst
  have hom_pos : ∀ᶠ q : CState × P in 𝓝 (0, p₀), 0 < omegaXi a q.1.1 :=
    hom_to.eventually (omegaXi_pos_near ha)
  have hdom_sm : SmoothNear (fun q : CState × P => fderiv ℝ (omegaXi a) q.1.1) (0, p₀) := by
    filter_upwards [hom_to.eventually (omegaXi_smooth ha)] with q hq
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (omegaXi a)) q.1.1 := hq.fderiv_right (by simp)
    exact ContDiffAt.comp (g := fderiv ℝ (omegaXi a)) (f := fun x : CState × P => x.1.1)
      q hfd contDiffAt_fst.fst
  have hB_sm : SmoothNear (fun q : CState × P => opB a (fun u => invDParam K (u, q.2)) q.1) (0, p₀) := by
    filter_upwards [hdom_sm, h1] with q hdom hi
    exact (hdom.clm_apply hi.fst).smul (J_clm.contDiff.contDiffAt.comp q contDiffAt_fst)
  have h2 : SmoothNear (invDParam (fun q : CState × P => opB a (fun u => invDParam K (u, q.2)) q.1)) (0, p₀) :=
    invDParam_smooth hB_sm
  filter_upwards [hom_sm, hom_pos, h1, h2] with q ho hp hi1 hi2
  have hne : omegaXi a q.1.1 ≠ 0 := hp.ne'
  exact ((ho.inv hne).smul hi1).add (((ho.pow 2).inv (pow_ne_zero 2 hne)).smul hi2)

/-- Right inverse identity for the homological operator `ℒ` on the zero-mean subspace. -/
theorem opL_invL {a : ℝ} (ha : 0 < a) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : CState × P → CState} {p₀ : P} (hK : SmoothNear K (0, p₀))
    (hm : ∀ᶠ q : CState × P in 𝓝 (0, p₀), projPParam K q = 0) :
    ∀ᶠ q : CState × P in 𝓝 (0, p₀), opL a (fun u => invLParam a K (u, q.2)) q.1 = K q := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hK.and hm)
  obtain ⟨rω, hrω, hω⟩ := Metric.eventually_nhds_iff.mp ((omegaXi_smooth ha).and (omegaXi_pos_near ha))
  let R := min r rω
  have hR : 0 < R := lt_min hr hrω
  have hinvL_sm := invLParam_smooth ha hK
  have hinvD_sm := invDParam_smooth hK
  have hdom_to : Tendsto (fun q : CState × P => q.1.1) (𝓝 (0, p₀)) (𝓝 0) :=
    continuous_fst.fst.tendsto _
  have hB_sm : SmoothNear (fun q : CState × P => opB a (fun u => invDParam K (u, q.2)) q.1) (0, p₀) := by
    filter_upwards [hdom_to.eventually (omegaXi_smooth ha), hinvD_sm] with q hdom hi
    exact ((hdom.fderiv_right (by simp)).comp q contDiffAt_fst.fst |>.clm_apply hi.fst).smul
      (J_clm.contDiff.contDiffAt.comp q contDiffAt_fst)
  have hinvDB_sm := invDParam_smooth hB_sm
  obtain ⟨rB, hrB, hBball⟩ := Metric.eventually_nhds_iff.mp hB_sm
  let R' := min R rB
  have hR' : 0 < R' := lt_min hR hrB
  filter_upwards [Metric.ball_mem_nhds ((0 : CState), p₀) hR', hinvL_sm, hinvD_sm, hinvDB_sm]
    with q hq hsmL hsmD hsmDB
  have hq_dist : dist q (0, p₀) < R' := Metric.mem_ball.mp hq
  have hq_rot : ∀ t : ℝ, dist (rotS_clm t q.1, q.2) (0, p₀) < R' := fun t => by
    rw [Prod.dist_eq, dist_zero_right, rotS_clm_norm]
    rw [Prod.dist_eq, dist_zero_right] at hq_dist; exact hq_dist
  have hω_rot : ∀ t : ℝ, dist (Complex.exp (Complex.I * t) * q.1.1) 0 < rω := fun t => by
    have h1 : ‖Complex.exp (Complex.I * (t : ℂ)) * q.1.1‖ = ‖q.1.1‖ := by
      rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [dist_zero_right, h1]
    have h2 : ‖q.1.1‖ ≤ ‖q.1‖ := norm_fst_le q.1
    have h3 : ‖q.1‖ < R' := by
      have := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using hq_dist)
      simpa [dist_zero_right] using this
    exact (h2.trans_lt h3).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hω_at : ContDiffAt ℝ ∞ (omegaXi a) q.1.1 ∧ 0 < omegaXi a q.1.1 :=
    hω (by simpa using hω_rot 0)
  have hω_ne : omegaXi a q.1.1 ≠ 0 := hω_at.2.ne'
  have hsm_d : DifferentiableAt ℝ (fun u : CState => invLParam a K (u, q.2)) q.1 :=
    (hsmL.comp q.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hsm_D1 : DifferentiableAt ℝ (fun u : CState => invD (fun x => K (x, q.2)) u) q.1 :=
    (hsmD.comp q.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hsm_D2 : DifferentiableAt ℝ (fun u : CState => invD (opB a (invD (fun x => K (x, q.2)))) u) q.1 :=
    (hsmDB.comp q.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hsm_om : DifferentiableAt ℝ (fun u : CState => omegaXi a u.1) q.1 :=
    (hω_at.1.comp q.1 contDiffAt_fst).differentiableAt (by simp)
  have hK_cont : ∀ t : ℝ, ContinuousAt (fun x : CState => K (x, q.2)) (rotS_clm t q.1) := fun t =>
    ((hball ((hq_rot t).trans_le ((min_le_left _ _).trans (min_le_left _ _)))).1.comp
      (rotS_clm t q.1) (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
  have hK_mean : projP (fun x => K (x, q.2)) q.1 = 0 :=
    (hball (hq_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).2
  have hD_sm_rot : ∀ t : ℝ, ContDiffAt ℝ ∞ (invDParam K) (rotS_clm t q.1, q.2) := by
    intro t
    let uSet := Metric.ball ((0 : CState), p₀) r
    have hF : ContDiffOn ℝ (⊤ : ℕ∞)
        (Function.uncurry fun (z : CState × P) (s : ℝ) =>
          (s - Real.pi) • rotS_clm (-s) (K (rotS_clm s z.1, z.2)))
        (uSet ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
      intro ⟨⟨x, p⟩, s⟩ hmem
      have hr' : (rotS_clm s x, p) ∈ Metric.ball ((0 : CState), p₀) r := by
        have hm' := hmem.1
        rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right] at hm' ⊢
        rwa [rotS_clm_norm]
      have hsk : ContDiffAt ℝ (⊤ : ℕ∞) K (rotS_clm s x, p) :=
        (hball (Metric.mem_ball.mp hr')).1.of_le (by simp)
      have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : (CState × P) × ℝ => (rotS_clm w.2 w.1.1, w.1.2)) ((x, p), s) :=
        ((contDiffAt_rotS x s).comp ((x, p), s) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).prodMk
          contDiffAt_fst.snd
      have hin := ContDiffAt.comp (g := K) (f := fun w : (CState × P) × ℝ => (rotS_clm w.2 w.1.1, w.1.2))
        ((x, p), s) hsk harg
      have hmid := ContDiffAt.comp (g := fun z : CState × ℝ => rotS_clm z.2 z.1)
        (f := fun w : (CState × P) × ℝ => (K (rotS_clm w.2 w.1.1, w.1.2), -w.2))
        ((x, p), s) (contDiffAt_rotS _ (-s)) (hin.prodMk contDiffAt_snd.neg)
      exact ((contDiffAt_snd.sub contDiffAt_const).smul hmid).contDiffWithinAt
    have hi_on : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : CState × P => ∫ s in (0 : ℝ)..(2 * Real.pi),
          (s - Real.pi) • rotS_clm (-s) (K (rotS_clm s z.1, z.2))) uSet :=
      hF.parametric_intervalIntegral Metric.isOpen_ball
    have hmem_t : (rotS_clm t q.1, q.2) ∈ uSet :=
      Metric.mem_ball.mpr ((hq_rot t).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hsm_i : ContDiffAt ℝ ∞
        (fun z : CState × P => ∫ s in (0 : ℝ)..(2 * Real.pi),
          (s - Real.pi) • rotS_clm (-s) (K (rotS_clm s z.1, z.2))) (rotS_clm t q.1, q.2) :=
      contDiffAt_infty.mpr fun m =>
        (hi_on.contDiffAt (Metric.isOpen_ball.mem_nhds hmem_t)).of_le (by exact_mod_cast le_top)
    exact ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ CState).contDiff.contDiffAt.comp
      (rotS_clm t q.1, q.2) hsm_i
  have hB_cont : ∀ t : ℝ, ContinuousAt (opB a (invD (fun x => K (x, q.2)))) (rotS_clm t q.1) := by
    intro t
    have hsm_opB : ContDiffAt ℝ ∞ (fun x : CState => opB a (invD (fun y => K (y, q.2))) x) (rotS_clm t q.1) := by
      have hωt : ContDiffAt ℝ ∞ (omegaXi a) (rotS_clm t q.1).1 := (hω (hω_rot t)).1
      have hdt : ContDiffAt ℝ ∞ (fun x : CState => fderiv ℝ (omegaXi a) x.1) (rotS_clm t q.1) :=
        ContDiffAt.comp (g := fderiv ℝ (omegaXi a)) (f := Prod.fst) (rotS_clm t q.1)
          (hωt.fderiv_right (by simp)) contDiffAt_fst
      have hDt : ContDiffAt ℝ ∞ (fun x : CState => invD (fun y => K (y, q.2)) x) (rotS_clm t q.1) :=
        ContDiffAt.comp (g := invDParam K) (f := fun x : CState => (x, q.2))
          (rotS_clm t q.1) (hD_sm_rot t) (contDiffAt_id.prodMk contDiffAt_const)
      exact (hdt.clm_apply hDt.fst).smul (J_clm.contDiff.contDiffAt.comp (rotS_clm t q.1) contDiffAt_id)
    exact hsm_opB.continuousAt
  have hB_mean : projP (opB a (invD (fun x => K (x, q.2)))) q.1 = 0 :=
    projP_opB_zero (K := invD (fun x => K (x, q.2)))
      (fun t => (hω (hω_rot t)).1.differentiableAt (by simp))
      (fun t => (ContDiffAt.comp (g := invDParam K) (f := fun x : CState => (x, q.2))
          (rotS_clm t q.1) (hD_sm_rot t) (contDiffAt_id.prodMk contDiffAt_const)).continuousAt)
      (projP_invD_zero hK_cont hK_mean)
  rw [opL_eq (hω_at.1.differentiableAt (by simp)) hsm_d]
  let D1 : CState → CState := invD (fun x => K (x, q.2))
  let D2 : CState → CState := invD (opB a D1)
  let f1 : CState → ℝ := fun u => (omegaXi a u.1)⁻¹
  let f2 : CState → ℝ := fun u => (omegaXi a u.1 ^ 2)⁻¹
  change (omegaXi a q.1.1) • opD (fun u => f1 u • D1 u + f2 u • D2 u) q.1 -
    opB a (fun u => f1 u • D1 u + f2 u • D2 u) q.1 = K q
  have hD1_sm : DifferentiableAt ℝ D1 q.1 := hsm_D1
  have hD2_sm : DifferentiableAt ℝ D2 q.1 := hsm_D2
  have hf1_sm : DifferentiableAt ℝ f1 q.1 := hsm_om.inv hω_ne
  have hf2_sm : DifferentiableAt ℝ f2 q.1 := (hsm_om.pow 2).inv (pow_ne_zero 2 hω_ne)
  rw [opD_add (K1 := fun u => f1 u • D1 u) (K2 := fun u => f2 u • D2 u) (hf1_sm.smul hD1_sm) (hf2_sm.smul hD2_sm),
    opD_smul_inv (fun t => by dsimp only [f1]; rw [rotS_clm_apply, omegaXi_rotInv]) hD1_sm hf1_sm,
    opD_smul_inv (fun t => by dsimp only [f2]; rw [rotS_clm_apply, omegaXi_rotInv]) hD2_sm hf2_sm,
    opD_invD hD1_sm hK_cont hK_mean,
    opD_invD hD2_sm hB_cont hB_mean,
    opB_add, opB_smul_inv, opB_smul_inv,
    show opB a D2 q.1 = 0 by
      dsimp only [D2]
      rw [opB_invD_comm (fun t => (hω (hω_rot t)).1.differentiableAt (by simp)) hB_cont]
      have h0 : ∀ t : ℝ, (t - Real.pi) • rotS_clm (-t) (opB a (opB a D1) (rotS_clm t q.1)) = 0 := fun t => by
        rw [opB_opB_zero ((hω (hω_rot t)).1.differentiableAt (by simp)), map_zero, smul_zero]
      change (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
        (t - Real.pi) • rotS_clm (-t) (opB a (opB a D1) (rotS_clm t q.1)) = 0
      rw [intervalIntegral.integral_congr (fun t _ => h0 t), intervalIntegral.integral_zero, smul_zero]]
  dsimp only [f1, f2]
  rw [smul_add, smul_smul, smul_smul,
    mul_inv_cancel₀ hω_ne, one_smul,
    show omegaXi a q.1.1 * (omegaXi a q.1.1 ^ 2)⁻¹ = (omegaXi a q.1.1)⁻¹ by field_simp [hω_ne]]
  rw [smul_zero, add_zero, add_sub_cancel_right]

/-- Smooth local inverse of a near-identity family `u ↦ u + δ^m K(u, (v, δ))` for `m ≥ 1`. -/
theorem inv_near_id_pow (m : ℕ) (hm : 1 ≤ m) {K : CState × CPar → CState}
    (hK : SmoothNear K (0, 0)) (hK0 : ∀ᶠ p : CPar in 𝓝 0, K (0, p) = 0) :
    ∃ Hinv : CState × CPar → CState,
      SmoothNear Hinv (0, 0) ∧
      (∀ᶠ p : CPar in 𝓝 0, Hinv (0, p) = 0) ∧
      (∀ᶠ q : CState × ℝ in 𝓝 (0, 0), Hinv (q.1, (q.2, 0)) = q.1) ∧
      (∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        Hinv (q.1 + q.2.2 ^ m • K q, q.2) = q.1 ∧
        Hinv q + q.2.2 ^ m • K (Hinv q, q.2) = q.1) := by
  let F : (CState × CPar) × CState → CState := fun x => x.2 + x.1.2.2 ^ m • K (x.2, x.1.2) - x.1.1
  have hF_sm : SmoothNear F ((0, 0), 0) := by
    have ht : Tendsto (fun x : (CState × CPar) × CState => (x.2, x.1.2)) (𝓝 ((0, 0), 0)) (𝓝 (0, 0)) :=
      (continuous_snd.prodMk continuous_fst.snd).tendsto _
    filter_upwards [ht.eventually hK] with x hx
    exact (contDiffAt_snd.add ((contDiffAt_fst.snd.snd.pow m).smul
      (hx.comp x (contDiffAt_snd.prodMk contDiffAt_fst.snd)))).sub contDiffAt_fst.fst
  have hF0 : F ((0, 0), 0) = 0 := by
    have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
    simp [F, h0]
  have hinv_lin : (fderiv ℝ F ((0, 0), 0) ∘L ContinuousLinearMap.inr ℝ (CState × CPar) CState).IsInvertible := by
    have hd : HasFDerivAt (fun u : CState => F ((0, 0), u)) (ContinuousLinearMap.id ℝ CState) 0 := by
      have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
      have heq : (fun u : CState => F ((0, 0), u)) = id := funext fun u => by simp [F, h0]
      rw [heq]; exact hasFDerivAt_id 0
    have hcomp : HasFDerivAt (fun u : CState => F ((0, 0), u))
        (fderiv ℝ F ((0, 0), 0) ∘L ContinuousLinearMap.inr ℝ (CState × CPar) CState) 0 :=
      (hF_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp 0
        ((hasFDerivAt_const ((0 : CState), (0 : CPar)) (0 : CState)).prodMk (hasFDerivAt_id 0))
    have heq := hcomp.unique hd
    exact ⟨ContinuousLinearEquiv.refl ℝ CState, by ext v <;> simp [heq]⟩
  obtain ⟨Hinv, hG⟩ := implicit_near hF_sm hF0 hinv_lin
  have hzero : ∀ᶠ p : CPar in 𝓝 0, Hinv (0, p) = 0 := by
    have ht : Tendsto (fun p : CPar => (((0 : CState), p), (0 : CState))) (𝓝 0) (𝓝 ((0, 0), 0)) := by
      have hc : Continuous (fun p : CPar => (((0 : CState), p), (0 : CState))) := by fun_prop
      exact hc.tendsto 0
    filter_upwards [ht.eventually hG.unique, hK0] with p hu hk
    exact hu.mp (by simp [F, hk])
  have hd0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), Hinv (q.1, (q.2, 0)) = q.1 := by
    have ht : Tendsto (fun q : CState × ℝ => ((q.1, (q.2, (0 : ℝ))), q.1)) (𝓝 (0, 0)) (𝓝 ((0, 0), 0)) := by
      have hc : Continuous (fun q : CState × ℝ => ((q.1, (q.2, (0 : ℝ))), q.1)) := by fun_prop
      exact hc.tendsto (0, 0)
    have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
    filter_upwards [ht.eventually hG.unique] with q hu
    exact hu.mp (by simp [F, h0])
  have hpair : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      Hinv (q.1 + q.2.2 ^ m • K q, q.2) = q.1 ∧
      Hinv q + q.2.2 ^ m • K (Hinv q, q.2) = q.1 := by
    have ht1 : Tendsto (fun q : CState × CPar => ((q.1 + q.2.2 ^ m • K q, q.2), q.1)) (𝓝 (0, 0)) (𝓝 ((0, 0), 0)) := by
      have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
      have hc : ContinuousAt (fun q : CState × CPar => ((q.1 + q.2.2 ^ m • K q, q.2), q.1)) (0, 0) :=
        ((continuousAt_fst.add ((continuousAt_snd.snd.pow m).smul hK.atBase.continuousAt)).prodMk
          continuousAt_snd).prodMk continuousAt_fst
      simpa [h0] using hc.tendsto
    filter_upwards [ht1.eventually hG.unique, hG.solves] with q hu hsol
    exact ⟨hu.mp (by simp [F]), sub_eq_zero.mp hsol⟩
  exact ⟨Hinv, hG.smooth, hzero, hd0, hpair⟩

lemma projPParam_sub_self {Q : CState × CPar → CState} (hQ : SmoothNear Q (0, 0)) :
    ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      projPParam (fun z => Q z - projPParam Q z) q = 0 := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hQ
  filter_upwards [Metric.ball_mem_nhds ((0 : CState), (0 : CPar)) hr] with q hq
  change (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
      rotS_clm (-t) (Q (rotS_clm t q.1, q.2) - projP (fun y => Q (y, q.2)) (rotS_clm t q.1)) = 0
  have hlin : ∀ t : ℝ, rotS_clm (-t)
      (Q (rotS_clm t q.1, q.2) - projP (fun y => Q (y, q.2)) (rotS_clm t q.1)) =
      rotS_clm (-t) (Q (rotS_clm t q.1, q.2)) - projP (fun y => Q (y, q.2)) q.1 := by
    intro t; rw [map_sub, projP_equiv, rotS_clm_neg_comp]
  simp_rw [hlin]
  have hc : Continuous (fun t : ℝ => rotS_clm (-t) (Q (rotS_clm t q.1, q.2))) :=
    cont_rotConj fun t =>
      ((hb (Metric.mem_ball.mp (rotS_mem_ball hq t))).comp (rotS_clm t q.1)
        (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne'), one_smul]
  exact sub_self _

lemma projPParam_add {Q1 Q2 : CState × CPar → CState}
    (h1 : SmoothNear Q1 (0, 0)) (h2 : SmoothNear Q2 (0, 0)) :
    ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      projPParam (fun z => Q1 z + Q2 z) q = projPParam Q1 q + projPParam Q2 q := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  filter_upwards [Metric.ball_mem_nhds ((0 : CState), (0 : CPar)) hr] with q hq
  have hc1 := cont_rotConj fun t =>
    ((hb (Metric.mem_ball.mp (rotS_mem_ball hq t))).1.comp (rotS_clm t q.1)
      (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
  have hc2 := cont_rotConj fun t =>
    ((hb (Metric.mem_ball.mp (rotS_mem_ball hq t))).2.comp (rotS_clm t q.1)
      (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
  unfold projPParam projP
  simp_rw [map_add]
  change (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
      (rotS_clm (-t) ((Q1 ∘ fun x => (id x, q.2)) (rotS_clm t q.1)) +
       rotS_clm (-t) ((Q2 ∘ fun x => (id x, q.2)) (rotS_clm t q.1))) = _
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), smul_add]
  rfl

lemma projPParam_sub {Q1 Q2 : CState × CPar → CState}
    (h1 : SmoothNear Q1 (0, 0)) (h2 : SmoothNear Q2 (0, 0)) :
    ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      projPParam (fun z => Q1 z - Q2 z) q = projPParam Q1 q - projPParam Q2 q := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  filter_upwards [Metric.ball_mem_nhds ((0 : CState), (0 : CPar)) hr] with q hq
  have hc1 := cont_rotConj fun t =>
    ((hb (Metric.mem_ball.mp (rotS_mem_ball hq t))).1.comp (rotS_clm t q.1)
      (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
  have hc2 := cont_rotConj fun t =>
    ((hb (Metric.mem_ball.mp (rotS_mem_ball hq t))).2.comp (rotS_clm t q.1)
      (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
  unfold projPParam projP
  simp_rw [map_sub]
  change (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
      (rotS_clm (-t) ((Q1 ∘ fun x => (id x, q.2)) (rotS_clm t q.1)) -
       rotS_clm (-t) ((Q2 ∘ fun x => (id x, q.2)) (rotS_clm t q.1))) = _
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), smul_sub]
  rfl

lemma projPParam_smul_delta {k : ℕ} (R : CState × CPar → CState) (q : CState × CPar) :
    projPParam (fun z => z.2.2 ^ k • R z) q = q.2.2 ^ k • projPParam R q := by
  unfold projPParam projP
  simp_rw [map_smul, intervalIntegral.integral_smul]
  rw [smul_comm]

lemma projPParam_congr {Q1 Q2 : CState × CPar → CState}
    (heq : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), Q1 q = Q2 q) :
    ∀ᶠ q : CState × CPar in 𝓝 (0, 0), projPParam Q1 q = projPParam Q2 q := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp heq
  filter_upwards [Metric.ball_mem_nhds ((0 : CState), (0 : CPar)) hr] with q hq
  unfold projPParam projP
  congr 1
  exact intervalIntegral.integral_congr fun t _ =>
    congrArg (rotS_clm (-t)) (hb (Metric.mem_ball.mp (rotS_mem_ball hq t)))

/-- Hadamard factorization helper for `f : CState × CPar → CState` along `p.2 = δ`. -/
lemma smoothDiv_delta {f : CState × CPar → CState}
    (hf : SmoothNear f (0, 0)) (hz : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), f (q.1, (q.2, 0)) = 0) :
    ∃ g : CState × CPar → CState,
      SmoothNear g (0, 0) ∧
      (∀ᶠ q : CState × CPar in 𝓝 (0, 0), f q = q.2.2 • g q) ∧
      (∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
        g (q.1, (q.2, 0)) = fderiv ℝ (fun x : (CState × ℝ) × ℝ => f (x.1.1, (x.1.2, x.2))) ((q.1, q.2), 0) (0, 1)) := by
  let f' : (CState × ℝ) × ℝ → CState := fun x => f (x.1.1, (x.1.2, x.2))
  have hf'_sm : SmoothNear f' ((0, 0), 0) := by
    have ht : Tendsto (fun x : (CState × ℝ) × ℝ => (x.1.1, (x.1.2, x.2))) (𝓝 ((0, 0), 0)) (𝓝 (0, 0)) := by
      have hc : Continuous (fun x : (CState × ℝ) × ℝ => (x.1.1, (x.1.2, x.2))) := by fun_prop
      exact hc.tendsto _
    filter_upwards [ht.eventually hf] with x hx
    exact hx.comp x (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  obtain ⟨hg_sm, hfac, hval⟩ := smoothDiv hf'_sm hz
  let g : CState × CPar → CState := fun q => hadamardDiv f' ((q.1, q.2.1), q.2.2)
  have ht : Tendsto (fun q : CState × CPar => ((q.1, q.2.1), q.2.2)) (𝓝 (0, 0)) (𝓝 ((0, 0), 0)) := by
    have hc : Continuous (fun q : CState × CPar => ((q.1, q.2.1), q.2.2)) := by fun_prop
    exact hc.tendsto _
  refine ⟨g, ?_, ?_, hval⟩
  · filter_upwards [ht.eventually hg_sm] with q hq
    exact hq.comp q ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
  · filter_upwards [ht.eventually hfac] with q hq
    exact hq

/-- Integral secant factorization for `f(u + δ^m K(u, p), p) - f(u, p)`. -/
lemma smooth_secant_pow {f K : CState × CPar → CState} {m : ℕ} (hm : 1 ≤ m)
    (hf : SmoothNear f (0, 0)) (hK : SmoothNear K (0, 0)) :
    ∃ G : CState × CPar → CState,
      SmoothNear G (0, 0) ∧
      (∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        f (q.1 + q.2.2 ^ m • K q, q.2) - f q = q.2.2 ^ m • G q) ∧
      (∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
        G (q.1, (q.2, 0)) = fderiv ℝ (fun x => f (x, (q.2, 0))) q.1 (K (q.1, (q.2, 0)))) := by
  let G : CState × CPar → CState := fun q =>
    ∫ s in (0 : ℝ)..1, fderiv ℝ f (q.1 + (s * q.2.2 ^ m) • K q, q.2) (K q, (0 : CPar))
  obtain ⟨rf, hrf, hbf⟩ := Metric.eventually_nhds_iff.mp hf
  obtain ⟨rK, hrK, hbK⟩ := Metric.eventually_nhds_iff.mp hK
  have h0m : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
  have hcont_arg : ContinuousAt (fun q : CState × CPar => q.2.2 ^ m • K q) (0, 0) :=
    (continuousAt_snd.snd.pow m).smul hK.atBase.continuousAt
  have harg0 : ((0 : CState), (0 : CPar)).2.2 ^ m • K (0, 0) = 0 := by simp [h0m]
  have hball_mem : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), ‖q.2.2 ^ m • K q‖ < rf / 2 := by
    have ht : Tendsto (fun q : CState × CPar => q.2.2 ^ m • K q) (𝓝 (0, 0)) (𝓝 0) := by
      have h := hcont_arg.tendsto
      rwa [harg0] at h
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (half_pos hrf))] with q hq
    simpa [Metric.mem_ball, dist_zero_right] using hq
  obtain ⟨r0, hr0, hb0⟩ := Metric.eventually_nhds_iff.mp hball_mem
  let R := min (min (rf / 2) rK) r0
  have hR : 0 < R := lt_min (lt_min (half_pos hrf) hrK) hr0
  let uSet := Metric.ball ((0 : CState), (0 : CPar)) R
  have hseg : ∀ q ∈ uSet, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      (q.1 + (s * q.2.2 ^ m) • K q, q.2) ∈ Metric.ball ((0 : CState), (0 : CPar)) rf := by
    intro q hq s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hq_dist := Metric.mem_ball.mp hq
    have hq_half : dist q (0, 0) < rf / 2 :=
      hq_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hq_r0 : dist q (0, 0) < r0 := hq_dist.trans_le (min_le_right _ _)
    have hK_bd : ‖q.2.2 ^ m • K q‖ < rf / 2 := hb0 hq_r0
    rw [Prod.dist_eq] at hq_half
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ (((le_max_right _ _).trans_lt hq_half).trans (half_lt_self hrf))
    rw [dist_zero_right]
    have h1 : ‖q.1‖ < rf / 2 := by simpa [dist_zero_right] using (le_max_left _ _).trans_lt hq_half
    have h2 : ‖(s * q.2.2 ^ m) • K q‖ ≤ ‖q.2.2 ^ m • K q‖ := by
      rw [mul_smul, norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    calc ‖q.1 + (s * q.2.2 ^ m) • K q‖ ≤ ‖q.1‖ + ‖(s * q.2.2 ^ m) • K q‖ := norm_add_le _ _
      _ < rf / 2 + rf / 2 := add_lt_add h1 (h2.trans_lt hK_bd)
      _ = rf := add_halves rf
  have hF_on : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (q : CState × CPar) (s : ℝ) =>
        fderiv ℝ f (q.1 + (s * q.2.2 ^ m) • K q, q.2) (K q, (0 : CPar)))
      (uSet ×ˢ Set.uIcc (0 : ℝ) 1) := by
    intro ⟨q, s⟩ hmem
    have hf_at : ContDiffAt ℝ ∞ f (q.1 + (s * q.2.2 ^ m) • K q, q.2) :=
      hbf (Metric.mem_ball.mp (hseg q hmem.1 s hmem.2))
    have hK_at : ContDiffAt ℝ ∞ K q :=
      hbK ((Metric.mem_ball.mp hmem.1).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have harg : ContDiffAt ℝ ∞
        (fun w : (CState × CPar) × ℝ => (w.1.1 + (w.2 * w.1.2.2 ^ m) • K w.1, w.1.2)) (q, s) :=
      (contDiffAt_fst.fst.add ((contDiffAt_snd.mul (contDiffAt_fst.snd.snd.pow m)).smul
        (hK_at.comp (q, s) contDiffAt_fst))).prodMk contDiffAt_fst.snd
    have hvec : ContDiffAt ℝ ∞ (fun w : (CState × CPar) × ℝ => (K w.1, (0 : CPar))) (q, s) :=
      (hK_at.comp (q, s) contDiffAt_fst).prodMk contDiffAt_const
    exact (((hf_at.fderiv_right (by simp)).comp (q, s) harg).clm_apply hvec).of_le
      (by simp) |>.contDiffWithinAt
  have hG_on : ContDiffOn ℝ (⊤ : ℕ∞) G uSet := hF_on.parametric_intervalIntegral Metric.isOpen_ball
  have hG_sm : SmoothNear G (0, 0) := by
    filter_upwards [Metric.ball_mem_nhds ((0 : CState), (0 : CPar)) hR] with q hq
    exact contDiffAt_infty.mpr fun n =>
      (hG_on.contDiffAt (Metric.isOpen_ball.mem_nhds hq)).of_le (by exact_mod_cast le_top)
  have hfac : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      f (q.1 + q.2.2 ^ m • K q, q.2) - f q = q.2.2 ^ m • G q := by
    filter_upwards [Metric.ball_mem_nhds ((0 : CState), (0 : CPar)) hR] with q hq
    let φ : ℝ → CState := fun s => f (q.1 + (s * q.2.2 ^ m) • K q, q.2)
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt φ (q.2.2 ^ m • fderiv ℝ f (q.1 + (s * q.2.2 ^ m) • K q, q.2) (K q, (0 : CPar))) s := by
      intro s hs
      have hf_at : ContDiffAt ℝ ∞ f (q.1 + (s * q.2.2 ^ m) • K q, q.2) :=
        hbf (Metric.mem_ball.mp (hseg q hq s hs))
      have hlin : HasDerivAt (fun t : ℝ => (q.1 + (t * q.2.2 ^ m) • K q, q.2))
          (q.2.2 ^ m • K q, (0 : CPar)) s :=
        ((((hasDerivAt_id s).mul_const (q.2.2 ^ m)).smul_const (K q)).const_add q.1 |>.congr_deriv
          (by simp)).prodMk (hasDerivAt_const s q.2)
      have hcomp := (hf_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hlin
      refine hcomp.congr_deriv ?_
      rw [show (q.2.2 ^ m • K q, (0 : CPar)) = q.2.2 ^ m • (K q, (0 : CPar)) by ext <;> simp, map_smul]
    have hcont : ContinuousOn (fun s : ℝ =>
        q.2.2 ^ m • fderiv ℝ f (q.1 + (s * q.2.2 ^ m) • K q, q.2) (K q, (0 : CPar))) (Set.uIcc 0 1) := by
      intro s hs
      have hf_at : ContDiffAt ℝ ∞ f (q.1 + (s * q.2.2 ^ m) • K q, q.2) :=
        hbf (Metric.mem_ball.mp (hseg q hq s hs))
      have hfd := (hf_at.fderiv_right (m := 1) (by simp)).continuousAt
      have harg : ContinuousAt (fun t : ℝ => (q.1 + (t * q.2.2 ^ m) • K q, q.2)) s := by fun_prop
      have hc1 : ContinuousAt (fun t : ℝ => fderiv ℝ f (q.1 + (t * q.2.2 ^ m) • K q, q.2)) s :=
        ContinuousAt.comp (g := fderiv ℝ f) (f := fun t : ℝ => (q.1 + (t * q.2.2 ^ m) • K q, q.2)) hfd harg
      have hc2 : ContinuousAt (fun t : ℝ => fderiv ℝ f (q.1 + (t * q.2.2 ^ m) • K q, q.2) (K q, (0 : CPar))) s :=
        hc1.clm_apply continuousAt_const
      exact (hc2.const_smul (q.2.2 ^ m)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    rw [intervalIntegral.integral_smul] at hftc
    dsimp only [G]
    simpa [φ] using hftc.symm
  have hval : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      G (q.1, (q.2, 0)) = fderiv ℝ (fun x => f (x, (q.2, 0))) q.1 (K (q.1, (q.2, 0))) := by
    have ht : Tendsto (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have hc : Continuous (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) := by fun_prop
      exact hc.tendsto (0, 0)
    filter_upwards [ht.eventually hf] with q hfq
    dsimp only [G]
    simp_rw [h0m, mul_zero, zero_smul, add_zero]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    have hcomp : HasFDerivAt (fun x : CState => f (x, (q.2, 0)))
        ((fderiv ℝ f (q.1, (q.2, 0))).comp (ContinuousLinearMap.inl ℝ CState CPar)) q.1 :=
      (hfq.differentiableAt (by simp)).hasFDerivAt.comp q.1
        ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const (q.2, (0 : ℝ)) q.1))
    rw [hcomp.fderiv]; rfl
  exact ⟨G, hG_sm, hfac, hval⟩

/-- Integral secant factorization for `f(u + h, p) - f(u, p)` when `h = δ^m D(u, p)` with `h` general. -/
lemma secant_general_pow {f A B D : CState × CPar → CState} {m : ℕ} (hm : 1 ≤ m)
    (hf : SmoothNear f (0, 0)) (hA : SmoothNear A (0, 0)) (hB : SmoothNear B (0, 0))
    (hD : SmoothNear D (0, 0))
    (hA0 : A (0, 0) = 0) (hB0 : B (0, 0) = 0)
    (hAB : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), A q - B q = q.2.2 ^ m • D q) :
    ∃ M : CState × CPar → CState,
      SmoothNear M (0, 0) ∧
      (∀ᶠ q : CState × CPar in 𝓝 (0, 0), f (A q, q.2) - f (B q, q.2) = q.2.2 ^ m • M q) ∧
      (∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
        M (q.1, (q.2, 0)) = fderiv ℝ (fun x => f (x, (q.2, 0))) (B (q.1, (q.2, 0))) (D (q.1, (q.2, 0)))) := by
  let M : CState × CPar → CState := fun q =>
    ∫ s in (0 : ℝ)..1, fderiv ℝ f (B q + s • (A q - B q), q.2) (D q, (0 : CPar))
  obtain ⟨rf, hrf, hbf⟩ := Metric.eventually_nhds_iff.mp hf
  have hAt : Tendsto (fun q : CState × CPar => (A q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [hA0] using (hA.atBase.continuousAt.prodMk continuousAt_snd).tendsto
  have hBt : Tendsto (fun q : CState × CPar => (B q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [hB0] using (hB.atBase.continuousAt.prodMk continuousAt_snd).tendsto
  have hopen := (hAt.eventually (Metric.ball_mem_nhds ((0 : CState), (0 : CPar)) hrf)).and
    (hBt.eventually (Metric.ball_mem_nhds ((0 : CState), (0 : CPar)) hrf))
  obtain ⟨R, hR, hRball⟩ := Metric.eventually_nhds_iff.mp (hopen.and (hA.and (hB.and (hD.and hAB))))
  let uSet := Metric.ball ((0 : CState), (0 : CPar)) R
  have hseg : ∀ q ∈ uSet, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      (B q + s • (A q - B q), q.2) ∈ Metric.ball ((0 : CState), (0 : CPar)) rf := by
    intro q hq s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have ⟨⟨ha', hb'⟩, _⟩ := hRball (Metric.mem_ball.mp hq)
    rw [Prod.dist_eq] at ha' hb'
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ ((le_max_right _ _).trans_lt hb')
    have hA1 : ‖A q‖ < rf := by simpa [dist_zero_right] using (le_max_left _ _).trans_lt ha'
    have hB1 : ‖B q‖ < rf := by simpa [dist_zero_right] using (le_max_left _ _).trans_lt hb'
    rw [dist_zero_right, show B q + s • (A q - B q) = (1 - s) • B q + s • A q by
      rw [sub_smul, one_smul, smul_sub]; abel]
    calc ‖(1 - s) • B q + s • A q‖
        ≤ ‖(1 - s) • B q‖ + ‖s • A q‖ := norm_add_le _ _
      _ = (1 - s) * ‖B q‖ + s * ‖A q‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1]
      _ < (1 - s) * rf + s * rf := by
          by_cases hs0 : s = 0
          · subst hs0; simpa using hB1
          · have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
            have h1 : (1 - s) * ‖B q‖ ≤ (1 - s) * rf := mul_le_mul_of_nonneg_left hB1.le (by linarith [hs.2])
            have h2 : s * ‖A q‖ < s * rf := mul_lt_mul_of_pos_left hA1 hsp
            linarith
      _ = rf := by ring
  have hF_on : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (q : CState × CPar) (s : ℝ) =>
        fderiv ℝ f (B q + s • (A q - B q), q.2) (D q, (0 : CPar)))
      (uSet ×ˢ Set.uIcc (0 : ℝ) 1) := by
    intro ⟨q, s⟩ hmem
    have hf_at := hbf (Metric.mem_ball.mp (hseg q hmem.1 s hmem.2))
    have ⟨_, hAa, hBa, hDa, _⟩ := hRball (Metric.mem_ball.mp hmem.1)
    have harg : ContDiffAt ℝ ∞
        (fun w : (CState × CPar) × ℝ => (B w.1 + w.2 • (A w.1 - B w.1), w.1.2)) (q, s) :=
      ((hBa.comp (q, s) contDiffAt_fst).add (contDiffAt_snd.smul
        ((hAa.comp (q, s) contDiffAt_fst).sub (hBa.comp (q, s) contDiffAt_fst)))).prodMk
        contDiffAt_fst.snd
    have hvec : ContDiffAt ℝ ∞ (fun w : (CState × CPar) × ℝ => (D w.1, (0 : CPar))) (q, s) :=
      (hDa.comp (q, s) contDiffAt_fst).prodMk contDiffAt_const
    exact (((hf_at.fderiv_right (by simp)).comp (q, s) harg).clm_apply hvec).of_le
      (by simp) |>.contDiffWithinAt
  have hM_on : ContDiffOn ℝ (⊤ : ℕ∞) M uSet := hF_on.parametric_intervalIntegral Metric.isOpen_ball
  have hM_sm : SmoothNear M (0, 0) := by
    filter_upwards [Metric.ball_mem_nhds ((0 : CState), (0 : CPar)) hR] with q hq
    exact contDiffAt_infty.mpr fun n =>
      (hM_on.contDiffAt (Metric.isOpen_ball.mem_nhds hq)).of_le (by exact_mod_cast le_top)
  have hfac : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), f (A q, q.2) - f (B q, q.2) = q.2.2 ^ m • M q := by
    filter_upwards [Metric.ball_mem_nhds ((0 : CState), (0 : CPar)) hR] with q hq
    have hsub := (hRball (Metric.mem_ball.mp hq)).2.2.2.2
    let φ : ℝ → CState := fun s => f (B q + s • (A q - B q), q.2)
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt φ (q.2.2 ^ m • fderiv ℝ f (B q + s • (A q - B q), q.2) (D q, (0 : CPar))) s := by
      intro s hs
      have hf_at := hbf (Metric.mem_ball.mp (hseg q hq s hs))
      have hlin : HasDerivAt (fun t : ℝ => (B q + t • (A q - B q), q.2)) (A q - B q, (0 : CPar)) s :=
        (((hasDerivAt_id s).smul_const (A q - B q)).const_add (B q) |>.congr_deriv (by simp)).prodMk
          (hasDerivAt_const s q.2)
      have hcomp := (hf_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hlin
      refine hcomp.congr_deriv ?_
      rw [hsub, show (q.2.2 ^ m • D q, (0 : CPar)) = q.2.2 ^ m • (D q, (0 : CPar)) by ext <;> simp, map_smul]
    have hcont : ContinuousOn (fun s : ℝ =>
        q.2.2 ^ m • fderiv ℝ f (B q + s • (A q - B q), q.2) (D q, (0 : CPar))) (Set.uIcc 0 1) := by
      intro s hs
      have hf_at := hbf (Metric.mem_ball.mp (hseg q hq s hs))
      have hfd := (hf_at.fderiv_right (m := 1) (by simp)).continuousAt
      have harg : ContinuousAt (fun t : ℝ => (B q + t • (A q - B q), q.2)) s := by fun_prop
      have hc1 : ContinuousAt (fun t : ℝ => fderiv ℝ f (B q + t • (A q - B q), q.2)) s :=
        ContinuousAt.comp (g := fderiv ℝ f) (f := fun t : ℝ => (B q + t • (A q - B q), q.2)) hfd harg
      have hc2 : ContinuousAt (fun t : ℝ => fderiv ℝ f (B q + t • (A q - B q), q.2) (D q, (0 : CPar))) s :=
        hc1.clm_apply continuousAt_const
      exact (hc2.const_smul (q.2.2 ^ m)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    rw [intervalIntegral.integral_smul] at hftc
    dsimp only [M]
    simpa [φ] using hftc.symm
  have hval : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      M (q.1, (q.2, 0)) = fderiv ℝ (fun x => f (x, (q.2, 0))) (B (q.1, (q.2, 0))) (D (q.1, (q.2, 0))) := by
    have ht : Tendsto (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have hc : Continuous (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) := by fun_prop
      exact hc.tendsto (0, 0)
    have h0m : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
    filter_upwards [ht.eventually hAB, ht.eventually (hBt.eventually hf)] with q hab hfq
    have hAB0 : A (q.1, (q.2, 0)) - B (q.1, (q.2, 0)) = 0 := by simpa [h0m] using hab
    dsimp only [M]
    simp_rw [hAB0, smul_zero, add_zero]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    have hcomp : HasFDerivAt (fun x : CState => f (x, (q.2, 0)))
        ((fderiv ℝ f (B (q.1, (q.2, 0)), (q.2, 0))).comp (ContinuousLinearMap.inl ℝ CState CPar))
        (B (q.1, (q.2, 0))) :=
      (hfq.differentiableAt (by simp)).hasFDerivAt.comp (B (q.1, (q.2, 0)))
        ((hasFDerivAt_id (B (q.1, (q.2, 0)))).prodMk (hasFDerivAt_const (q.2, (0 : ℝ)) _))
    rw [hcomp.fderiv]; rfl
  exact ⟨M, hM_sm, hfac, hval⟩

/-- Single homological averaging step increasing equivariance order from `k` to `k + 1` (`k ≥ 2`). -/
theorem avgStep_single {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k)
    {Q R : CState × CPar → CState}
    (hQ : SmoothNear Q (0, 0))
    (hQ0 : ∀ᶠ p : CPar in 𝓝 0, Q (0, p) = 0)
    (hQd0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), Q (q.1, (q.2, 0)) = q.1)
    (hQd1 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      HasDerivAt (fun δ : ℝ => Q (q.1, (q.2, δ))) (W_w a q.1) 0)
    (hR : SmoothNear R (0, 0))
    (hrem : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      Q q - projPParam Q q = q.2.2 ^ k • R q) :
    ∃ (Qnew Rnew Rem H Hinv : CState × CPar → CState),
      SmoothNear Qnew (0, 0) ∧
      SmoothNear Rnew (0, 0) ∧
      SmoothNear Rem (0, 0) ∧
      SmoothNear H (0, 0) ∧
      SmoothNear Hinv (0, 0) ∧
      (∀ᶠ p : CPar in 𝓝 0, Qnew (0, p) = 0 ∧ H (0, p) = 0 ∧ Hinv (0, p) = 0) ∧
      (∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
        Qnew (q.1, (q.2, 0)) = q.1 ∧ H (q.1, (q.2, 0)) = q.1 ∧ Hinv (q.1, (q.2, 0)) = q.1) ∧
      (∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
        HasDerivAt (fun δ : ℝ => Qnew (q.1, (q.2, δ))) (W_w a q.1) 0) ∧
      (∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        Hinv (H q, q.2) = q.1 ∧ H (Hinv q, q.2) = q.1 ∧
        H (Qnew q, q.2) = Q (H q, q.2)) ∧
      (∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        Qnew q - projPParam Qnew q = q.2.2 ^ (k + 1) • Rnew q) ∧
      (∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        projPParam Qnew q - projPParam Q q = q.2.2 ^ (k + 1) • projPParam Rem q) := by
  let Fk : CState × CPar → CState := fun q => R (q.1, (q.2.1, 0))
  have hFk_sm : SmoothNear Fk (0, 0) := by
    have ht : Tendsto (fun q : CState × CPar => (q.1, (q.2.1, (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have hc : Continuous (fun q : CState × CPar => (q.1, (q.2.1, (0 : ℝ)))) := by fun_prop
      exact hc.tendsto (0, 0)
    filter_upwards [ht.eventually hR] with q hq
    exact hq.comp q (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_const))
  have hR_zero : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), projPParam R q = 0 := by
    have hPR_sm := projPParam_smooth hR
    have hsub0 := projPParam_sub_self hQ
    have hcong := projPParam_congr hrem
    have hne_z : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), q.2.2 ≠ 0 → projPParam R q = 0 := by
      filter_upwards [hsub0, hcong] with q h1 h2 hne
      rw [projPParam_smul_delta] at h2
      have h0 : q.2.2 ^ k • projPParam R q = 0 := h2.symm.trans h1
      exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero k hne)
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hne_z.and hPR_sm)
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun q hq => ?_⟩
    by_cases hδ : q.2.2 = 0
    · have hq0 : (q.1, (q.2.1, (0 : ℝ))) = q := by
        cases q with | mk u p => cases p; simp at hδ; subst hδ; rfl
      have hcont : ContinuousAt (fun δ : ℝ => projPParam R (q.1, (q.2.1, δ))) 0 :=
        ContinuousAt.comp (g := projPParam R) (f := fun δ : ℝ => (q.1, (q.2.1, δ)))
          (hq0.symm ▸ (hb hq).2.continuousAt) (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
      have hev : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ), projPParam R (q.1, (q.2.1, δ)) = 0 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hq))] with δ hne hd
        have hm : dist (q.1, (q.2.1, δ)) (0, 0) < r := by
          rw [Prod.dist_eq, Prod.dist_eq] at hq ⊢
          exact max_lt ((le_max_left _ _).trans_lt hq)
            (max_lt ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hq))
              ((Metric.mem_ball.mp hd).trans_le (sub_le_self r dist_nonneg)))
        exact (hb hm).1 hne
      have h0 : projPParam R (q.1, (q.2.1, 0)) = 0 :=
        tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      rwa [hq0] at h0
    · exact (hb hq).1 hδ
  have hFk_mean : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), projPParam Fk q = 0 := by
    have ht : Tendsto (fun q : CState × CPar => (q.1, (q.2.1, (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have hc : Continuous (fun q : CState × CPar => (q.1, (q.2.1, (0 : ℝ)))) := by fun_prop
      exact hc.tendsto (0, 0)
    filter_upwards [ht.eventually hR_zero] with q hq; exact hq
  have hFk0 : ∀ᶠ p : CPar in 𝓝 0, Fk (0, p) = 0 := by
    have hR0 : ∀ᶠ p : CPar in 𝓝 0, R (0, p) = 0 := by
      have hne_z : ∀ᶠ p : CPar in 𝓝 0, p.2 ≠ 0 → R (0, p) = 0 := by
        have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
          (continuous_const.prodMk continuous_id).tendsto 0
        filter_upwards [ht.eventually hrem, hQ0] with p hr hq0 hne
        have hpz : projPParam Q (0, p) = 0 := projP_zero hq0
        rw [hq0, hpz, sub_self] at hr
        exact (smul_eq_zero.mp hr.symm).resolve_left (pow_ne_zero k hne)
      obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp
        (hne_z.and (((continuous_const.prodMk continuous_id).tendsto 0).eventually hR))
      refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun p hp => ?_⟩
      by_cases hδ : p.2 = 0
      · have hp0 : (p.1, (0 : ℝ)) = p := by cases p; simp at hδ; subst hδ; rfl
        have hcont : ContinuousAt (fun δ : ℝ => R (0, (p.1, δ))) 0 :=
          ContinuousAt.comp (g := R) (f := fun δ : ℝ => ((0 : CState), (p.1, δ)))
            (hp0.symm ▸ (hb hp).2.continuousAt) (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
        have hev : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ), R (0, (p.1, δ)) = 0 := by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hp))] with δ hne hd
          have hm : dist (p.1, δ) 0 < r := by
            rw [Prod.dist_eq] at hp ⊢
            exact max_lt ((le_max_left _ _).trans_lt hp)
              ((Metric.mem_ball.mp hd).trans_le (sub_le_self r dist_nonneg))
          exact (hb hm).1 hne
        have h0 : R (0, (p.1, 0)) = 0 :=
          tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
            (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
        rwa [hp0] at h0
      · exact (hb hp).1 hδ
    have ht : Tendsto (fun p : CPar => (p.1, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      (continuous_fst.prodMk continuous_const).tendsto 0
    filter_upwards [ht.eventually hR0] with p hp; exact hp
  let K : CState × CPar → CState := invLParam a Fk
  have hK_sm : SmoothNear K (0, 0) := invLParam_smooth ha hFk_sm
  have hK0 : ∀ᶠ p : CPar in 𝓝 0, K (0, p) = 0 := hFk0.mono fun p hp => invL_zero hp
  have hLK : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      opL a (fun u => K (u, q.2)) q.1 = Fk q := opL_invL ha hFk_sm hFk_mean
  let H : CState × CPar → CState := fun q => q.1 + q.2.2 ^ (k - 1) • K q
  have hkm1 : 1 ≤ k - 1 := by omega
  have hH_sm : SmoothNear H (0, 0) := hK_sm.mono fun q hq =>
    contDiffAt_fst.add ((contDiffAt_snd.snd.pow (k - 1)).smul hq)
  obtain ⟨Hinv, hHinv_sm, hHinv0, hHinvd0, hHinv_pair⟩ := inv_near_id_pow (k - 1) hkm1 hK_sm hK0
  let Qnew : CState × CPar → CState := fun q => Hinv (Q (H q, q.2), q.2)
  have hHQ_t : Tendsto (fun q : CState × CPar => (H q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have h0 : (0 : ℝ) ^ (k - 1) = 0 := zero_pow (by omega)
    simpa [H, h0] using (hH_sm.atBase.continuousAt.prodMk continuousAt_snd).tendsto
  have hQnew_t : Tendsto (fun q : CState × CPar => (Q (H q, q.2), q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have hQ00 : Q (0, 0) = 0 := hQ0.self_of_nhds
    have h1 : Tendsto (fun q : CState × CPar => Q (H q, q.2)) (𝓝 (0, 0)) (𝓝 0) := by
      have h := hQ.atBase.continuousAt.tendsto.comp hHQ_t
      rwa [hQ00] at h
    exact h1.prodMk_nhds ((continuous_snd : Continuous fun q : CState × CPar => q.2).tendsto (0, 0))
  have hQnew_sm : SmoothNear Qnew (0, 0) := by
    filter_upwards [hH_sm, hHQ_t.eventually hQ, hQnew_t.eventually hHinv_sm] with q h1 h2 h3
    exact h3.comp q ((h2.comp q (h1.prodMk contDiffAt_snd)).prodMk contDiffAt_snd)
  have hconj : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      Hinv (H q, q.2) = q.1 ∧ H (Hinv q, q.2) = q.1 ∧ H (Qnew q, q.2) = Q (H q, q.2) := by
    filter_upwards [hHinv_pair, hQnew_t.eventually hHinv_pair] with q h1 h2
    exact ⟨h1.1, h1.2, h2.2⟩
  have hQnew0 : ∀ᶠ p : CPar in 𝓝 0, Qnew (0, p) = 0 ∧ H (0, p) = 0 ∧ Hinv (0, p) = 0 := by
    filter_upwards [hQ0, hK0, hHinv0] with p hq hk hh
    exact ⟨by simp [Qnew, H, hk, hq, hh], by simp [H, hk], hh⟩
  have hQnewd0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      Qnew (q.1, (q.2, 0)) = q.1 ∧ H (q.1, (q.2, 0)) = q.1 ∧ Hinv (q.1, (q.2, 0)) = q.1 := by
    have h0 : (0 : ℝ) ^ (k - 1) = 0 := zero_pow (by omega)
    filter_upwards [hQd0, hHinvd0] with q hq hh
    exact ⟨by simp [Qnew, H, h0, hq, hh], by simp [H, h0], hh⟩
  -- Factor Q - id = δ • Q1 with Q1(u, (v, 0)) = W_w a u
  obtain ⟨Q1, hQ1_sm, hQ1_fac, hQ1_val⟩ := smoothDiv_delta
    (hQ.mono fun _ h => h.sub contDiffAt_fst)
    (by filter_upwards [hQd0] with q hq; simp [hq])
  have hQ1_d0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), Q1 (q.1, (q.2, 0)) = W_w a q.1 := by
    filter_upwards [hQ1_val, hQd1,
      ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto (0, 0)).eventually hQ]
      with q hv hd hqsm
    rw [hv]
    have h1 : HasDerivAt (fun δ : ℝ => Q (q.1, (q.2, δ)) - q.1) (W_w a q.1) 0 := by
      simpa using hd.sub_const q.1
    have h2 : HasDerivAt (fun δ : ℝ => Q (q.1, (q.2, δ)) - q.1)
        (fderiv ℝ (fun x : (CState × ℝ) × ℝ => Q (x.1.1, (x.1.2, x.2)) - x.1.1) ((q.1, q.2), 0) (0, 1)) 0 := by
      have hfd : DifferentiableAt ℝ (fun x : (CState × ℝ) × ℝ => Q (x.1.1, (x.1.2, x.2)) - x.1.1) ((q.1, q.2), 0) :=
        (((hqsm.comp ((q.1, q.2), 0) (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))).sub
          contDiffAt_fst.fst).differentiableAt (by simp))
      exact hfd.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 (q.1, q.2)).prodMk (hasDerivAt_id 0))
    exact h2.unique h1
  -- Compute diff = Q(H) - H(Q) = δ^k • (G_Q1 - G_K) using Q = id + δ Q1
  obtain ⟨G_Q1, hGQ1_sm, hGQ1_fac, hGQ1_val⟩ := smooth_secant_pow hkm1 hQ1_sm hK_sm
  obtain ⟨G_K, hGK_sm, hGK_fac, hGK_val⟩ := smooth_secant_pow (m := 1) (by omega) hK_sm hQ1_sm
  let G1 : CState × CPar → CState := fun q => G_Q1 q - G_K q
  have hG1_sm : SmoothNear G1 (0, 0) := by
    filter_upwards [hGQ1_sm, hGK_sm] with q h1 h2; exact h1.sub h2
  have hdiff_fac : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      Q (H q, q.2) - H (Q q, q.2) = q.2.2 ^ k • G1 q := by
    filter_upwards [hQ1_fac, hHQ_t.eventually hQ1_fac, hGQ1_fac, hGK_fac] with q h1 h2 h3 h4
    have hKQ : K (Q q, q.2) - K q = q.2.2 • G_K q := by
      have : Q q = q.1 + q.2.2 ^ 1 • Q1 q := by rw [pow_one]; exact eq_add_of_sub_eq' h1
      rw [this]; simpa [pow_one] using h4
    have hpk : q.2.2 * q.2.2 ^ (k - 1) = q.2.2 ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    have hpk' : q.2.2 ^ (k - 1) * q.2.2 = q.2.2 ^ k := by rw [mul_comm, hpk]
    have heq : Q (H q, q.2) - H (Q q, q.2) =
        q.2.2 • (Q1 (H q, q.2) - Q1 q) - q.2.2 ^ (k - 1) • (K (Q q, q.2) - K q) := by
      have hQH : Q (H q, q.2) = H q + q.2.2 • Q1 (H q, q.2) := eq_add_of_sub_eq' h2
      have hQq : Q q = q.1 + q.2.2 • Q1 q := eq_add_of_sub_eq' h1
      rw [hQH, hQq]; simp only [H, smul_sub]; abel
    rw [heq, show Q1 (H q, q.2) - Q1 q = q.2.2 ^ (k - 1) • G_Q1 q from h3, hKQ,
      smul_smul, smul_smul, hpk, hpk', ← smul_sub]
  have hG1_d0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), G1 (q.1, (q.2, 0)) = -Fk (q.1, (q.2, 0)) := by
    have ht3 : Tendsto (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have hc : Continuous (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) := by fun_prop
      exact hc.tendsto _
    filter_upwards [hGQ1_val, hGK_val, hQ1_d0.eventually_nhds, ht3.eventually hLK] with q h1 h2 hq1d hLKa
    have hW_eq : fderiv ℝ (fun x : CState => Q1 (x, (q.2, 0))) q.1 = fderiv ℝ (W_w a) q.1 := by
      have hev : (fun x : CState => Q1 (x, (q.2, 0))) =ᶠ[𝓝 q.1] W_w a := by
        have ht : Tendsto (fun x : CState => (x, q.2)) (𝓝 q.1) (𝓝 (q.1, q.2)) :=
          (continuous_id.prodMk continuous_const).tendsto _
        exact ht.eventually hq1d
      exact hev.fderiv_eq
    have hq1_at : Q1 (q.1, (q.2, 0)) = W_w a q.1 := hq1d.self_of_nhds
    dsimp only [G1]
    rw [h1, h2, hW_eq, hq1_at]
    have hL : fderiv ℝ (fun x => K (x, (q.2, 0))) q.1 (W_w a q.1) -
        fderiv ℝ (W_w a) q.1 (K (q.1, (q.2, 0))) = Fk (q.1, (q.2, 0)) := hLKa
    rw [← hL]; abel
  -- Pull back through Hinv: Qnew - Q = Hinv(Q(H)) - Hinv(H(Q)) = δ^k • M', M'(u, v, 0) = -Fk
  have hQH_sm : SmoothNear (fun q : CState × CPar => Q (H q, q.2)) (0, 0) := by
    filter_upwards [hH_sm, hHQ_t.eventually hQ] with q h1 h2
    exact h2.comp q (h1.prodMk contDiffAt_snd)
  have hQ_t : Tendsto (fun q : CState × CPar => (Q q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [hQ0.self_of_nhds] using (hQ.atBase.continuousAt.prodMk continuousAt_snd).tendsto
  have hHQ_map_sm : SmoothNear (fun q : CState × CPar => H (Q q, q.2)) (0, 0) := by
    filter_upwards [hQ, hQ_t.eventually hH_sm] with q h1 h2
    exact h2.comp q (h1.prodMk contDiffAt_snd)
  obtain ⟨M', hM'_sm, hM'_fac, hM'_val⟩ := secant_general_pow (by omega : 1 ≤ k) hHinv_sm
    hQH_sm hHQ_map_sm hG1_sm
    (by simp [H, hQ0.self_of_nhds, zero_pow (by omega : k - 1 ≠ 0)])
    (by simp [H, hQ0.self_of_nhds, zero_pow (by omega : k - 1 ≠ 0)])
    hdiff_fac
  have hQnew_diff : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), Qnew q - Q q = q.2.2 ^ k • M' q := by
    filter_upwards [hM'_fac, hQ_t.eventually hHinv_pair] with q hm hp
    have : Hinv (H (Q q, q.2), q.2) = Q q := hp.1
    change Hinv (Q (H q, q.2), q.2) - Q q = _
    rw [← this]; exact hm
  have hM'_d0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), M' (q.1, (q.2, 0)) = -Fk (q.1, (q.2, 0)) := by
    filter_upwards [hM'_val, hQd0, hG1_d0, hHinvd0.eventually_nhds] with q hv hqd hg hh
    have hI : fderiv ℝ (fun x : CState => Hinv (x, (q.2, 0))) q.1 = ContinuousLinearMap.id ℝ CState := by
      have hev : (fun x : CState => Hinv (x, (q.2, 0))) =ᶠ[𝓝 q.1] id :=
        ((continuous_id.prodMk continuous_const).tendsto q.1).eventually hh
      exact (hasFDerivAt_id q.1 |>.congr_of_eventuallyEq hev).fderiv
    have h0 : (0 : ℝ) ^ (k - 1) = 0 := zero_pow (by omega)
    rw [hv, show H (Q (q.1, (q.2, 0)), (q.2, 0)) = q.1 by simp [H, h0, hqd], hI,
      ContinuousLinearMap.id_apply, hg]
  -- Factor M' + Fk = δ • Rem and R - Fk = δ • R'
  obtain ⟨Rem, hRem_sm, hRem_fac, _⟩ := smoothDiv_delta
    (show SmoothNear (fun q => M' q + Fk q) (0, 0) by
      filter_upwards [hM'_sm, hFk_sm] with q h1 h2; exact h1.add h2)
    (by filter_upwards [hM'_d0] with q hq; simp [hq])
  obtain ⟨R', hR'_sm, hR'_fac, _⟩ := smoothDiv_delta
    (show SmoothNear (fun q => R q - Fk q) (0, 0) by
      filter_upwards [hR, hFk_sm] with q h1 h2; exact h1.sub h2)
    (Eventually.of_forall fun q => by simp [Fk])
  -- Check δ^1 derivative of Qnew equals W_w
  have hQnewd1 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      HasDerivAt (fun δ : ℝ => Qnew (q.1, (q.2, δ))) (W_w a q.1) 0 := by
    have ht3 : Tendsto (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have hc : Continuous (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) := by fun_prop
      exact hc.tendsto _
    filter_upwards [hQd1, ht3.eventually hQnew_diff.eventually_nhds, ht3.eventually hM'_sm] with q hd hdif hm
    have hpow : HasDerivAt (fun δ : ℝ => δ ^ k • M' (q.1, (q.2, δ))) 0 0 := by
      have hd1 : HasDerivAt (fun δ : ℝ => δ ^ k) 0 0 := by
        have := hasDerivAt_pow k (0 : ℝ)
        rwa [zero_pow (by omega : k - 1 ≠ 0), mul_zero] at this
      have hd2 : HasDerivAt (fun δ : ℝ => M' (q.1, (q.2, δ))) _ 0 :=
        ((hm.comp (0 : ℝ) (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)).hasDerivAt
      have hsm := hd1.smul hd2
      change HasDerivAt (fun δ : ℝ => δ ^ k • M' (q.1, (q.2, δ))) _ 0 at hsm
      simpa [zero_pow (by omega : k ≠ 0)] using hsm
    have hsum := hd.add hpow
    refine (hsum.congr_of_eventuallyEq ?_).congr_deriv (by simp)
    have hslice : Tendsto (fun δ : ℝ => (q.1, (q.2, δ))) (𝓝 0) (𝓝 (q.1, (q.2, 0))) :=
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0
    filter_upwards [hslice.eventually hdif] with δ hδ
    exact eq_add_of_sub_eq' hδ
  -- Compute projPParam Qnew - projPParam Q = δ^(k+1) • projPParam Rem
  have hPdiff : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      projPParam Qnew q - projPParam Q q = q.2.2 ^ (k + 1) • projPParam Rem q := by
    have h1 : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        Qnew q - Q q = -(q.2.2 ^ k • Fk q) + q.2.2 ^ (k + 1) • Rem q := by
      filter_upwards [hQnew_diff, hRem_fac] with q hd hr
      rw [hd, show M' q = -Fk q + q.2.2 • Rem q from by
        have := eq_sub_of_add_eq hr; rw [this]; abel,
        smul_add, smul_neg, smul_smul, ← pow_succ]
    have hneg_sm : SmoothNear (fun q : CState × CPar => -(q.2.2 ^ k • Fk q)) (0, 0) :=
      hFk_sm.mono fun _ h => ((contDiffAt_snd.snd.pow k).smul h).neg
    have hrem_k : SmoothNear (fun q : CState × CPar => q.2.2 ^ (k + 1) • Rem q) (0, 0) :=
      hRem_sm.mono fun _ h => (contDiffAt_snd.snd.pow (k + 1)).smul h
    filter_upwards [projPParam_sub hQnew_sm hQ, projPParam_congr h1,
      projPParam_add hneg_sm hrem_k, hFk_mean] with q hs hc ha hfm
    rw [← hs, hc, ha]
    have hneg0 : projPParam (fun z : CState × CPar => -(z.2.2 ^ k • Fk z)) q = 0 := by
      unfold projPParam projP
      simp_rw [map_neg, map_smul, intervalIntegral.integral_neg, intervalIntegral.integral_smul]
      rw [smul_neg, smul_comm]
      change -(q.2.2 ^ k • projPParam Fk q) = 0
      rw [hfm, smul_zero, neg_zero]
    rw [hneg0, zero_add, projPParam_smul_delta]
  -- Compute Qnew - projPParam Qnew = δ^(k+1) • Rnew
  let Rnew : CState × CPar → CState := fun q => R' q + (Rem q - projPParam Rem q)
  have hRnew_sm : SmoothNear Rnew (0, 0) := by
    filter_upwards [hR'_sm, hRem_sm, projPParam_smooth hRem_sm] with q h1 h2 h3
    exact h1.add (h2.sub h3)
  have hrem_new : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      Qnew q - projPParam Qnew q = q.2.2 ^ (k + 1) • Rnew q := by
    filter_upwards [hrem, hR'_fac, hQnew_diff, hRem_fac, hPdiff] with q hr hr' hd hrf hp
    have hR_eq : R q = Fk q + q.2.2 • R' q := eq_add_of_sub_eq' hr'
    have hM_eq : M' q = -Fk q + q.2.2 • Rem q := by
      have := eq_sub_of_add_eq hrf; rw [this]; abel
    have hQnew_eq : Qnew q = Q q + q.2.2 ^ k • M' q := eq_add_of_sub_eq' hd
    have hPQnew_eq : projPParam Qnew q = projPParam Q q + q.2.2 ^ (k + 1) • projPParam Rem q :=
      eq_add_of_sub_eq' hp
    rw [hQnew_eq, hPQnew_eq, show Q q + q.2.2 ^ k • M' q -
        (projPParam Q q + q.2.2 ^ (k + 1) • projPParam Rem q) =
        (Q q - projPParam Q q) + q.2.2 ^ k • M' q - q.2.2 ^ (k + 1) • projPParam Rem q by abel,
      hr, hR_eq, hM_eq]
    simp only [Rnew, smul_add, smul_neg, smul_sub, smul_smul, ← pow_succ]
    abel
  exact ⟨Qnew, Rnew, Rem, H, Hinv, hQnew_sm, hRnew_sm, hRem_sm, hH_sm, hHinv_sm,
    hQnew0, hQnewd0, hQnewd1, hconj, hrem_new, hPdiff⟩

/-- Initial scaled map in the uniform-rotation centre coordinates `(w, Z)`. -/
def mapW (K : Input → Sect) (cf : Coeff) (branch : Params → Sect) (crit : ℝ → ℝ)
    (q : CState × CPar) : CState :=
  let p := fromW cf.a q.1.1
  let out := scaledQ K branch crit (((p.1, p.2, q.1.2), q.2.1), q.2.2)
  (wChart cf.a (out.1, out.2.1), out.2.2)

theorem mapW_smooth {K : Input → Sect} {cf : Coeff} {branch : Params → Sect} {crit : ℝ → ℝ}
    (ha : 0 < cf.a) (hK : SmoothNear K 0) (hK0 : K 0 = 0)
    (hb : SmoothNear branch 0) (hb0 : branch 0 = 0)
    (hc : SmoothNear crit 0) (hc0 : crit 0 = 0)
    (hsq0 : scaledQ K branch crit ((0, 0), 0) = 0) :
    SmoothNear (mapW K cf branch crit) (0, 0) := by
  have hfw_t : Tendsto (fun q : CState × CPar => fromW cf.a q.1.1) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have h1 := (fromW_smooth ha).atBase.continuousAt.tendsto.comp
      ((continuous_fst.fst : Continuous fun q : CState × CPar => q.1.1).tendsto (0, 0))
    simpa [Function.comp_def, fromW_zero ha] using h1
  have hin_t : Tendsto (fun q : CState × CPar =>
      ((((fromW cf.a q.1.1).1, (fromW cf.a q.1.1).2, q.1.2), q.2.1), q.2.2))
      (𝓝 (0, 0)) (𝓝 ((0, 0), 0)) := by
    have h1 : Tendsto (fun q : CState × CPar => (fromW cf.a q.1.1).1) (𝓝 (0, 0)) (𝓝 0) :=
      (continuous_fst.tendsto (0, 0)).comp hfw_t
    have h2 : Tendsto (fun q : CState × CPar => (fromW cf.a q.1.1).2) (𝓝 (0, 0)) (𝓝 0) :=
      (continuous_snd.tendsto (0, 0)).comp hfw_t
    have h3 : Tendsto (fun q : CState × CPar => q.1.2) (𝓝 (0, 0)) (𝓝 0) :=
      (continuous_fst.snd : Continuous fun q : CState × CPar => q.1.2).tendsto (0, 0)
    have h4 : Tendsto (fun q : CState × CPar => q.2.1) (𝓝 (0, 0)) (𝓝 0) :=
      (continuous_snd.fst : Continuous fun q : CState × CPar => q.2.1).tendsto (0, 0)
    have h5 : Tendsto (fun q : CState × CPar => q.2.2) (𝓝 (0, 0)) (𝓝 0) :=
      (continuous_snd.snd : Continuous fun q : CState × CPar => q.2.2).tendsto (0, 0)
    exact ((h1.prodMk_nhds (h2.prodMk_nhds h3)).prodMk_nhds h4).prodMk_nhds h5
  have hsq_sm := scaledQ_smooth hK hK0 hb hb0 hc hc0 0 0
  have hout_t : Tendsto (fun q : CState × CPar =>
      let out := scaledQ K branch crit ((((fromW cf.a q.1.1).1, (fromW cf.a q.1.1).2, q.1.2), q.2.1), q.2.2)
      (out.1, out.2.1)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have h1 := hsq_sm.atBase.continuousAt.tendsto.comp hin_t
    rw [hsq0] at h1
    exact ((continuous_fst.tendsto (0 : Sect)).comp h1).prodMk_nhds
      (((continuous_fst.comp continuous_snd).tendsto (0 : Sect)).comp h1)
  filter_upwards [((continuous_fst.fst.tendsto _).eventually (fromW_smooth ha)),
    hin_t.eventually hsq_sm, hout_t.eventually (wChart_smooth ha)] with q hfw hsq hw
  have hfw_q := hfw.comp q contDiffAt_fst.fst
  have harg_q : ContDiffAt ℝ ∞ (fun x : CState × CPar =>
      ((((fromW cf.a x.1.1).1, (fromW cf.a x.1.1).2, x.1.2), x.2.1), x.2.2)) q :=
    ((hfw_q.fst.prodMk (hfw_q.snd.prodMk contDiffAt_fst.snd)).prodMk contDiffAt_snd.fst).prodMk
      contDiffAt_snd.snd
  have hout_q := hsq.comp q harg_q
  exact (hw.comp q (hout_q.fst.prodMk hout_q.snd.fst)).prodMk hout_q.snd.snd

theorem mapW_zero_pt {K : Input → Sect} {cf : Coeff} {branch : Params → Sect} {crit : ℝ → ℝ}
    (ha : 0 < cf.a) (hK : SmoothNear K 0) (hK0 : K 0 = 0)
    (hb : ZeroGraph K 0 branch) (hc : SmoothNear crit 0) (hc0 : crit 0 = 0) :
    ∀ᶠ p : CPar in 𝓝 0, mapW K cf branch crit (0, p) = 0 := by
  filter_upwards [scaledQ_zero_pt hK hK0 hb hc hc0 0] with p hp
  have h0 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = (0 : Sect) := rfl
  simp only [mapW, Prod.fst_zero, Prod.snd_zero, fromW_zero ha, h0, hp, wChart_zero]
  rfl

theorem mapW_delta_zero {K : Input → Sect} {cf : Coeff} {branch : Params → Sect} {crit : ℝ → ℝ}
    (ha : 0 < cf.a) (hb0 : branch 0 = 0) (hc0 : crit 0 = 0) (hK0 : K 0 = 0)
    (hdiv0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      hadamardDiv (scaledF K branch crit) ((((fromW cf.a q.1.1).1, (fromW cf.a q.1.1).2, q.1.2), q.2), 0) = 0) :
    ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), mapW K cf branch crit (q.1, (q.2, 0)) = q.1 := by
  have ht : Tendsto (fun q : CState × ℝ => q.1.1) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_fst.fst.tendsto _
  filter_upwards [ht.eventually (wChart_fromW ha), hdiv0] with q hw hd
  apply Prod.ext
  · simp [mapW, scaledQ, scaledInput_zero hb0 hc0, hK0, hd, hw]
  · simp [mapW, scaledQ, scaledInput_zero hb0 hc0, hK0]

theorem mapW_deriv_delta {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (ha : 0 < cf.a) :
    ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      HasDerivAt (fun δ : ℝ => mapW ret.K cf branch crit (q.1, (q.2, δ))) (W_w cf.a q.1) 0 := by
  have hfw_t : Tendsto (fun q : CState × ℝ => fromW cf.a q.1.1) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have h1 := (fromW_smooth ha).atBase.continuousAt.tendsto.comp
      ((continuous_fst.fst : Continuous fun q : CState × ℝ => q.1.1).tendsto (0, 0))
    simpa [Function.comp_def, fromW_zero ha] using h1
  filter_upwards [hfw_t.eventually (wChart_smooth ha),
    hfw_t.eventually (wChart_pushforward ha),
    ((continuous_fst.fst.tendsto _).eventually (wChart_fromW ha))] with q hwsm hwpush hinv
  let p := fromW cf.a q.1.1
  let u : Sect := (p.1, p.2, q.1.2)
  have hjet := scaledQ_jet hyp ret red hc u q.2
  have h12 : HasDerivAt (fun δ : ℝ =>
      ((scaledQ ret.K branch crit ((u, q.2), δ)).1, (scaledQ ret.K branch crit ((u, q.2), δ)).2.1))
      (p.2 + p.1 ^ 2 / 2, -cf.a * p.1) 0 := by
    have ha1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hjet.2.1
    have ha2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hjet.2.1
    simpa [fieldW, u] using ha1.prodMk ha2
  have h0_eq : ((scaledQ ret.K branch crit ((u, q.2), 0)).1, (scaledQ ret.K branch crit ((u, q.2), 0)).2.1) = p := by
    have h := hjet.1; change scaledQ ret.K branch crit ((u, q.2), 0) = u at h
    rw [h]
  have hw_d : HasFDerivAt (wChart cf.a) (fderiv ℝ (wChart cf.a) p)
      ((scaledQ ret.K branch crit ((u, q.2), 0)).1, (scaledQ ret.K branch crit ((u, q.2), 0)).2.1) := by
    rw [h0_eq]; exact (hwsm.differentiableAt (by simp)).hasFDerivAt
  have hcomp1 := hw_d.comp_hasDerivAt 0 h12
  refine (hcomp1.congr_deriv ?_).prodMk ?_
  · rw [hwpush, hinv]; change _ = (omegaXi cf.a q.1.1) • (Complex.I * q.1.1)
    rw [Complex.real_smul]; ring
  · have ha3 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hjet.2.1
    exact ha3.congr_deriv (by simp [fieldW, u, J_clm_apply])

/-- Second derivative in `δ` of `‖(mapW(u, (v, δ))).1‖²` at `δ = 0` equals `2 dI(N)`. -/
theorem mapW_second_normSq {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (ha : 0 < cf.a) (u : CState) (v : ℝ) :
    let p := fromW cf.a u.1
    let n := fieldN ret.K cf v (p.1, p.2, u.2)
    HasDerivAt (deriv (fun δ : ℝ => ‖(mapW ret.K cf branch crit (u, (v, δ))).1‖ ^ 2))
      (2 * fderiv ℝ (fun q : ℝ × ℝ => firstInt cf.a q.1 q.2) p (n.1, n.2.1)) 0 := by
  intro p n
  let s : Sect := (p.1, p.2, u.2)
  let q : ℝ → Sect := fun δ => scaledQ ret.K branch crit ((s, v), δ)
  let r : ℝ → ℝ × ℝ := fun δ => ((q δ).1, (q δ).2.1)
  have hjet := scaledQ_jet hyp ret red hc s v
  have hr0 : r 0 = p := by simp [r, q, hjet.1, s]
  let Wp : ℝ × ℝ → ℝ × ℝ := fun x => (x.2 + x.1 ^ 2 / 2, -cf.a * x.1)
  let Ip : ℝ × ℝ → ℝ := fun x => firstInt cf.a x.1 x.2
  have hI_sm : ContDiff ℝ ∞ Ip := by unfold Ip firstInt; fun_prop
  have hW_sm : ContDiff ℝ ∞ Wp := by unfold Wp; fun_prop
  have heq : (fun δ : ℝ => ‖(mapW ret.K cf branch crit (u, (v, δ))).1‖ ^ 2) = fun δ => Ip (r δ) := by
    funext δ; exact wChart_normSq ha (r δ)
  rw [heq]
  have hq_sm : SmoothNear q 0 := by
    have hsq := scaledQ_smooth red.layer.smooth red.layer.zero red.graph.smooth
      red.graph.initial hc.smooth hc.initial s v
    have ht : Tendsto (fun δ : ℝ => ((s, v), δ)) (𝓝 0) (𝓝 ((s, v), 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    filter_upwards [ht.eventually hsq] with δ hδ
    exact hδ.comp δ (contDiffAt_const.prodMk contDiffAt_id)
  have hr_sm : SmoothNear r 0 := hq_sm.mono fun _ h => h.fst.prodMk h.snd.fst
  -- Compute derivative of δ ↦ Ip (r δ)
  have hder_eq : ∀ᶠ δ : ℝ in 𝓝 0, deriv (fun t : ℝ => Ip (r t)) δ = fderiv ℝ Ip (r δ) (deriv r δ) := by
    filter_upwards [hr_sm] with δ hδ
    have h1 := (hI_sm.differentiable (by simp) (r δ)).hasFDerivAt.comp_hasDerivAt δ
      (hδ.differentiableAt (by simp)).hasDerivAt
    exact h1.deriv
  have hr1 : deriv r 0 = Wp p := by
    have ha1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hjet.2.1
    have ha2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hjet.2.1
    exact (ha1.prodMk ha2).deriv
  have hr2 : HasDerivAt (deriv r) (fderiv ℝ Wp p (Wp p) + (2 : ℝ) • (n.1, n.2.1)) 0 := by
    have hq_d : ∀ᶠ δ : ℝ in 𝓝 0, deriv r δ = ((deriv q δ).1, (deriv q δ).2.1) := by
      filter_upwards [hq_sm] with δ hδ
      have hd := (hδ.differentiableAt (by simp)).hasDerivAt
      have ha1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt δ hd
      have ha2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt δ hd
      exact (ha1.prodMk ha2).deriv
    have hproj1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hjet.2.2
    have hproj2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hjet.2.2
    refine ((hproj1.prodMk hproj2).congr_of_eventuallyEq hq_d).congr_deriv ?_
    have hDWW : ((fieldDWW cf.a s).1, (fieldDWW cf.a s).2.1) = fderiv ℝ Wp p (Wp p) := by
      have h1 : HasFDerivAt Wp (fderiv ℝ Wp p) (p + (0 : ℝ) • Wp p) := by
        simpa using (hW_sm.differentiable (by simp) p).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => p + t • Wp p) (Wp p) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Wp p)).const_add p
      have hc1 : HasDerivAt (fun t : ℝ => (p.2 + t * (-cf.a * p.1)) + (p.1 + t * (p.2 + p.1 ^ 2 / 2)) ^ 2 / 2)
          (-cf.a * p.1 + p.1 * (p.2 + p.1 ^ 2 / 2)) 0 := by
        have hp1 : HasDerivAt (fun t : ℝ => p.1 + t * (p.2 + p.1 ^ 2 / 2)) (p.2 + p.1 ^ 2 / 2) 0 :=
          by simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (p.2 + p.1 ^ 2 / 2)).const_add p.1
        have hp2 : HasDerivAt (fun t : ℝ => p.2 + t * (-cf.a * p.1)) (-cf.a * p.1) 0 :=
          by simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (-cf.a * p.1)).const_add p.2
        have hp1s := (hp1.mul hp1).div_const 2
        refine ((hp2.add hp1s).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
        · dsimp only [Pi.mul_apply, Pi.add_apply]; ring
        · simp only [zero_mul, add_zero]; ring
      have hc2 : HasDerivAt (fun t : ℝ => -cf.a * (p.1 + t * (p.2 + p.1 ^ 2 / 2)))
          (-cf.a * (p.2 + p.1 ^ 2 / 2)) 0 := by
        have hp1 : HasDerivAt (fun t : ℝ => p.1 + t * (p.2 + p.1 ^ 2 / 2)) (p.2 + p.1 ^ 2 / 2) 0 :=
          by simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (p.2 + p.1 ^ 2 / 2)).const_add p.1
        exact (hp1.const_mul (-cf.a)).congr_deriv (by ring)
      have hW_d : fderiv ℝ Wp p (Wp p) = (-cf.a * p.1 + p.1 * (p.2 + p.1 ^ 2 / 2), -cf.a * (p.2 + p.1 ^ 2 / 2)) :=
        (h1.comp_hasDerivAt 0 h2).unique (by
          change HasDerivAt (fun t : ℝ => Wp (p + t • Wp p)) _ 0
          refine (hc1.prodMk hc2).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
          dsimp only [Wp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul])
      rw [hW_d]; rfl
    apply Prod.ext <;> simp [← hDWW, n, s]
  -- Differentiate δ ↦ fderiv ℝ Ip (r δ) (deriv r δ) at δ = 0
  have hd_Ip : HasDerivAt (fun δ : ℝ => fderiv ℝ Ip (r δ)) (fderiv ℝ (fderiv ℝ Ip) p (Wp p)) 0 := by
    have hfd_sm : DifferentiableAt ℝ (fderiv ℝ Ip) (r 0) :=
      (hI_sm.fderiv_right (m := 1) (by simp)).differentiable (by simp) (r 0)
    have hr_d : HasDerivAt r (Wp p) 0 :=
      (hr_sm.atBase.differentiableAt (by simp)).hasDerivAt.congr_deriv hr1
    have hfd_at : HasFDerivAt (fderiv ℝ Ip) (fderiv ℝ (fderiv ℝ Ip) p) (r 0) := by
      rw [hr0]; exact (hr0 ▸ hfd_sm).hasFDerivAt
    exact hfd_at.comp_hasDerivAt 0 hr_d
  have htot := hd_Ip.clm_apply hr2
  -- First integral invariance: dI(W) ≡ 0 ⇒ D²I(W, W) + dI(DW W) = 0
  have hinv_I : ∀ x : ℝ × ℝ, fderiv ℝ Ip x (Wp x) = 0 := fun x => by
    change fderiv ℝ (fun q : ℝ × ℝ => firstInt cf.a q.1 q.2) x (Wp x) = 0
    rw [firstInt_fderiv ha]; dsimp only [Wp]; field_simp [ha.ne']; ring
  have hcancel : fderiv ℝ (fderiv ℝ Ip) p (Wp p) (Wp p) + fderiv ℝ Ip p (fderiv ℝ Wp p (Wp p)) = 0 := by
    let dI : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fderiv ℝ Ip
    have hp_lin : HasDerivAt (fun t : ℝ => p + t • Wp p) (Wp p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Wp p)).const_add p
    have hdI_diff : DifferentiableAt ℝ dI p :=
      (hI_sm.fderiv_right (m := 1) (by simp)).differentiable (by simp) p
    have hdI_at : HasFDerivAt dI (fderiv ℝ dI p) (p + (0 : ℝ) • Wp p) := by
      simpa using hdI_diff.hasFDerivAt
    have hW_at : HasFDerivAt Wp (fderiv ℝ Wp p) (p + (0 : ℝ) • Wp p) := by
      simpa using (hW_sm.differentiable (by simp) p).hasFDerivAt
    have hc1 : HasDerivAt (fun t : ℝ => dI (p + t • Wp p)) (fderiv ℝ dI p (Wp p)) 0 :=
      hdI_at.comp_hasDerivAt 0 hp_lin
    have hc2 : HasDerivAt (fun t : ℝ => Wp (p + t • Wp p)) (fderiv ℝ Wp p (Wp p)) 0 :=
      hW_at.comp_hasDerivAt 0 hp_lin
    have hcomb : HasDerivAt (fun t : ℝ => dI (p + t • Wp p) (Wp (p + t • Wp p)))
        (fderiv ℝ dI p (Wp p) (Wp p) + dI p (fderiv ℝ Wp p (Wp p))) 0 := by
      have hc := hc1.clm_apply hc2
      simpa only [zero_smul, add_zero] using hc
    have hzero : HasDerivAt (fun t : ℝ => dI (p + t • Wp p) (Wp (p + t • Wp p))) 0 0 := by
      have : (fun t : ℝ => dI (p + t • Wp p) (Wp (p + t • Wp p))) = fun _ => 0 :=
        funext fun t => hinv_I _
      rw [this]; exact hasDerivAt_const 0 0
    exact hcomb.unique hzero
  refine (htot.congr_of_eventuallyEq hder_eq).congr_deriv ?_
  rw [hr0, hr1, map_add, map_smul, smul_eq_mul]
  linarith [hcancel]

/-- Second derivative in `δ` of `(mapW(u, (v, δ))).2` at `δ = 0` equals `2 N_Z`. -/
theorem mapW_second_Z {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (u : CState) (v : ℝ) :
    let p := fromW cf.a u.1
    let n := fieldN ret.K cf v (p.1, p.2, u.2)
    HasDerivAt (deriv (fun δ : ℝ => (mapW ret.K cf branch crit (u, (v, δ))).2)) (2 * n.2.2) 0 := by
  intro p n
  let s : Sect := (p.1, p.2, u.2)
  let q : ℝ → Sect := fun δ => scaledQ ret.K branch crit ((s, v), δ)
  have hjet := scaledQ_jet hyp ret red hc s v
  have hq_sm : SmoothNear q 0 := by
    have hsq := scaledQ_smooth red.layer.smooth red.layer.zero red.graph.smooth
      red.graph.initial hc.smooth hc.initial s v
    have ht : Tendsto (fun δ : ℝ => ((s, v), δ)) (𝓝 0) (𝓝 ((s, v), 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    filter_upwards [ht.eventually hsq] with δ hδ
    exact hδ.comp δ (contDiffAt_const.prodMk contDiffAt_id)
  have hder_eq : ∀ᶠ δ : ℝ in 𝓝 0, deriv (fun t : ℝ => (q t).2.2) δ = (deriv q δ).2.2 := by
    filter_upwards [hq_sm] with δ hδ
    exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt δ
      (hδ.differentiableAt (by simp)).hasDerivAt).deriv
  have hproj := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hjet.2.2
  refine (hproj.congr_of_eventuallyEq hder_eq).congr_deriv ?_
  simp [fieldDWW, n, s]

/-- Result of the 4-step rotation-averaging normalization (Lemma 5.2, Step 1). -/
structure AveragedMap (K : Input → Sect) (cf : Coeff) (branch : Params → Sect) (crit : ℝ → ℝ) where
  Q₁ : CState × CPar → CState
  E₁ : CState × CPar → CState
  D₁ : CState × CPar → CState
  fromAvg : CState × CPar → CState
  toAvg : CState × CPar → CState
  smoothQ : SmoothNear Q₁ (0, 0)
  smoothE : SmoothNear E₁ (0, 0)
  smoothD : SmoothNear D₁ (0, 0)
  smoothFrom : SmoothNear fromAvg (0, 0)
  smoothTo : SmoothNear toAvg (0, 0)
  fixesZero : ∀ᶠ p : CPar in 𝓝 0, Q₁ (0, p) = 0 ∧ fromAvg (0, p) = 0 ∧ toAvg (0, p) = 0
  deltaZero : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
    Q₁ (q.1, (q.2, 0)) = q.1 ∧ fromAvg (q.1, (q.2, 0)) = q.1 ∧ toAvg (q.1, (q.2, 0)) = q.1
  derivDelta : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
    HasDerivAt (fun δ : ℝ => Q₁ (q.1, (q.2, δ))) (W_w cf.a q.1) 0
  conjugacy : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    toAvg (fromAvg q, q.2) = q.1 ∧ fromAvg (toAvg q, q.2) = q.1 ∧
    fromAvg (Q₁ q, q.2) = mapW K cf branch crit (fromAvg q, q.2)
  equivRem : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    Q₁ q - projPParam Q₁ q = q.2.2 ^ 6 • E₁ q
  avgDiff : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    projPParam Q₁ q - projPParam (mapW K cf branch crit) q = q.2.2 ^ 3 • D₁ q

/-- Lemma 5.2, Step 1: 4 averaging steps eliminate non-equivariant terms through order `δ⁵`. -/
theorem SimpleII.averagingStep {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (ha : 0 < cf.a) :
    Nonempty (AveragedMap ret.K cf branch crit) := by
  let Q0 := mapW ret.K cf branch crit
  have hsq0 : scaledQ ret.K branch crit ((0, 0), 0) = 0 :=
    (scaledQ_jet hyp ret red hc 0 0).1
  have hQ0_sm : SmoothNear Q0 (0, 0) :=
    mapW_smooth ha red.layer.smooth red.layer.zero red.graph.smooth red.graph.initial hc.smooth hc.initial hsq0
  have hQ0_z : ∀ᶠ p : CPar in 𝓝 0, Q0 (0, p) = 0 :=
    mapW_zero_pt ha red.layer.smooth red.layer.zero red.graph hc.smooth hc.initial
  have hQ0_d0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), Q0 (q.1, (q.2, 0)) = q.1 :=
    mapW_delta_zero ha red.graph.initial hc.initial red.layer.zero (Eventually.of_forall fun q => by
      have hjet := (scaledQ_jet hyp ret red hc ((fromW cf.a q.1.1).1, (fromW cf.a q.1.1).2, q.1.2) q.2).1
      have h1 := congrArg Prod.fst hjet
      dsimp only [scaledQ] at h1
      linarith)
  have hQ0_d1 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      HasDerivAt (fun δ : ℝ => Q0 (q.1, (q.2, δ))) (W_w cf.a q.1) 0 :=
    mapW_deriv_delta hyp ret red hc ha
  -- Initial factorization: Q0 - id = δ • Q0_1, then Q0_1 - 𝒫 Q0_1 = δ • R2, so Q0 - 𝒫 Q0 = δ² • R2
  obtain ⟨Q0_1, hQ01_sm, hQ01_fac, hQ01_val⟩ := smoothDiv_delta
    (hQ0_sm.mono fun _ h => h.sub contDiffAt_fst)
    (by filter_upwards [hQ0_d0] with q hq; simp [hq])
  have hQ01_d0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), Q0_1 (q.1, (q.2, 0)) = W_w cf.a q.1 := by
    filter_upwards [hQ01_val, hQ0_d1,
      ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto (0, 0)).eventually hQ0_sm]
      with q hv hd hqsm
    rw [hv]
    have h1 : HasDerivAt (fun δ : ℝ => Q0 (q.1, (q.2, δ)) - q.1) (W_w cf.a q.1) 0 := by
      simpa using hd.sub_const q.1
    have h2 : HasDerivAt (fun δ : ℝ => Q0 (q.1, (q.2, δ)) - q.1)
        (fderiv ℝ (fun x : (CState × ℝ) × ℝ => Q0 (x.1.1, (x.1.2, x.2)) - x.1.1) ((q.1, q.2), 0) (0, 1)) 0 := by
      have hfd : DifferentiableAt ℝ (fun x : (CState × ℝ) × ℝ => Q0 (x.1.1, (x.1.2, x.2)) - x.1.1) ((q.1, q.2), 0) :=
        (((hqsm.comp ((q.1, q.2), 0) (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))).sub
          contDiffAt_fst.fst).differentiableAt (by simp))
      exact hfd.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 (q.1, q.2)).prodMk (hasDerivAt_id 0))
    exact h2.unique h1
  have hW_equiv : ∀ (u : CState) (t : ℝ), W_w cf.a (rotS_clm t u) = rotS_clm t (W_w cf.a u) := by
    intro u t
    unfold W_w
    rw [show (rotS_clm t u).1 = Complex.exp (Complex.I * t) * u.1 from rfl,
      omegaXi_rotInv, map_smul, rotS_clm_comm_J]
  have hne01_d0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      Q0_1 (q.1, (q.2, 0)) - projPParam Q0_1 (q.1, (q.2, 0)) = 0 := by
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hQ01_d0
    filter_upwards [Metric.ball_mem_nhds ((0 : CState), (0 : ℝ)) hr] with q hq
    have heq : ∀ t : ℝ, Q0_1 (rotS_clm t q.1, (q.2, 0)) = rotS_clm t (Q0_1 (q.1, (q.2, 0))) := by
      intro t
      have hm : dist (rotS_clm t q.1, q.2) (0, 0) < r := by
        rw [Prod.dist_eq, dist_zero_right, rotS_clm_norm]
        have := Metric.mem_ball.mp hq; rwa [Prod.dist_eq, dist_zero_right] at this
      rw [hb hm, hb (Metric.mem_ball.mp hq), hW_equiv]
    change Q0_1 (q.1, (q.2, 0)) - projP (fun x => Q0_1 (x, (q.2, 0))) q.1 = 0
    rw [projP_of_equiv heq, sub_self]
  obtain ⟨R2, hR2_sm, hR2_fac, _⟩ := smoothDiv_delta
    (show SmoothNear (fun q => Q0_1 q - projPParam Q0_1 q) (0, 0) by
      filter_upwards [hQ01_sm, projPParam_smooth hQ01_sm] with q h1 h2; exact h1.sub h2)
    hne01_d0
  have hrem2 : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), Q0 q - projPParam Q0 q = q.2.2 ^ 2 • R2 q := by
    have hPQ0 : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        projPParam Q0 q = q.1 + q.2.2 • projPParam Q0_1 q := by
      have hid_sm : SmoothNear (fun q : CState × CPar => q.1) (0, 0) :=
        Eventually.of_forall fun _ => contDiffAt_fst
      have hQ0_eq : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), Q0 q = q.1 + q.2.2 • Q0_1 q :=
        hQ01_fac.mono fun _ h => eq_add_of_sub_eq' h
      filter_upwards [projPParam_congr hQ0_eq,
        projPParam_add hid_sm (hQ01_sm.mono fun _ h => contDiffAt_snd.snd.smul h)] with q h1 h2
      rw [h1]
      change projPParam (fun z => z.1 + ((fun x : CState × CPar => x.2.2) • Q0_1) z) q = _
      rw [h2, show projPParam (fun z : CState × CPar => z.1) q = q.1 from
        projP_of_equiv (fun _ => rfl)]
      congr 1
      rw [show ((fun x : CState × CPar => x.2.2) • Q0_1) = (fun z : CState × CPar => z.2.2 ^ 1 • Q0_1 z) from
        funext fun z => by simp [pow_one]]
      simpa only [pow_one] using projPParam_smul_delta (k := 1) Q0_1 q
    filter_upwards [hQ01_fac, hPQ0, hR2_fac] with q h1 h2 h3
    have hq0 : Q0 q = q.1 + q.2.2 • Q0_1 q := eq_add_of_sub_eq' h1
    rw [hq0, h2, show q.1 + q.2.2 • Q0_1 q - (q.1 + q.2.2 • projPParam Q0_1 q) =
      q.2.2 • (Q0_1 q - projPParam Q0_1 q) by rw [smul_sub]; abel, h3, smul_smul, ← pow_two]
  -- Four averaging steps: k = 2, 3, 4, 5
  obtain ⟨Q2, R3, Rem2, H2, H2inv, hQ2_sm, hR3_sm, hRem2_sm, hH2_sm, hH2i_sm,
    hQ2_z, hQ2_d0, hQ2_d1, hQ2_c, hQ2_r, hQ2_p⟩ :=
    avgStep_single ha (by omega : 2 ≤ 2) hQ0_sm hQ0_z hQ0_d0 hQ0_d1 hR2_sm hrem2
  obtain ⟨Q3, R4, Rem3, H3, H3inv, hQ3_sm, hR4_sm, hRem3_sm, hH3_sm, hH3i_sm,
    hQ3_z, hQ3_d0, hQ3_d1, hQ3_c, hQ3_r, hQ3_p⟩ :=
    avgStep_single ha (by omega : 2 ≤ 3) hQ2_sm (hQ2_z.mono fun _ h => h.1)
      (hQ2_d0.mono fun _ h => h.1) hQ2_d1 hR3_sm hQ2_r
  obtain ⟨Q4, R5, Rem4, H4, H4inv, hQ4_sm, hR5_sm, hRem4_sm, hH4_sm, hH4i_sm,
    hQ4_z, hQ4_d0, hQ4_d1, hQ4_c, hQ4_r, hQ4_p⟩ :=
    avgStep_single ha (by omega : 2 ≤ 4) hQ3_sm (hQ3_z.mono fun _ h => h.1)
      (hQ3_d0.mono fun _ h => h.1) hQ3_d1 hR4_sm hQ3_r
  obtain ⟨Q5, R6, Rem5, H5, H5inv, hQ5_sm, hR6_sm, hRem5_sm, hH5_sm, hH5i_sm,
    hQ5_z, hQ5_d0, hQ5_d1, hQ5_c, hQ5_r, hQ5_p⟩ :=
    avgStep_single ha (by omega : 2 ≤ 5) hQ4_sm (hQ4_z.mono fun _ h => h.1)
      (hQ4_d0.mono fun _ h => h.1) hQ4_d1 hR5_sm hQ4_r
  let fromAvg : CState × CPar → CState := fun q => H2 (H3 (H4 (H5 q, q.2), q.2), q.2)
  let toAvg : CState × CPar → CState := fun q => H5inv (H4inv (H3inv (H2inv q, q.2), q.2), q.2)
  let D₁ : CState × CPar → CState := fun q =>
    projPParam Rem2 q + q.2.2 • projPParam Rem3 q +
      q.2.2 ^ 2 • projPParam Rem4 q + q.2.2 ^ 3 • projPParam Rem5 q
  have hcomp_t : ∀ {G : CState × CPar → CState} {g : CState × CPar → CState},
      SmoothNear G (0, 0) → G (0, 0) = 0 →
      Tendsto (fun q : CState × CPar => (g q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) →
      Tendsto (fun q : CState × CPar => (G (g q, q.2), q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    intro G g hG hG0 hg
    exact (show Tendsto (fun q : CState × CPar => G (g q, q.2)) (𝓝 (0, 0)) (𝓝 0) by
      have h := hG.atBase.continuousAt.tendsto.comp hg
      rwa [hG0] at h).prodMk_nhds
      ((continuous_snd : Continuous fun q : CState × CPar => q.2).tendsto (0, 0))
  have t5 : Tendsto (fun q : CState × CPar => (H5 q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have h1 : Tendsto H5 (𝓝 (0, 0)) (𝓝 0) := by
      have h := hH5_sm.atBase.continuousAt.tendsto
      rwa [(hQ5_z.self_of_nhds).2.1] at h
    exact h1.prodMk_nhds ((continuous_snd : Continuous fun q : CState × CPar => q.2).tendsto (0, 0))
  have t4 := hcomp_t hH4_sm (hQ4_z.self_of_nhds).2.1 t5
  have t3 := hcomp_t hH3_sm (hQ3_z.self_of_nhds).2.1 t4
  have s2 : Tendsto (fun q : CState × CPar => (H2inv q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have h1 : Tendsto H2inv (𝓝 (0, 0)) (𝓝 0) := by
      have h := hH2i_sm.atBase.continuousAt.tendsto
      rwa [(hQ2_z.self_of_nhds).2.2] at h
    exact h1.prodMk_nhds ((continuous_snd : Continuous fun q : CState × CPar => q.2).tendsto (0, 0))
  have s3 := hcomp_t hH3i_sm (hQ3_z.self_of_nhds).2.2 s2
  have s4 := hcomp_t hH4i_sm (hQ4_z.self_of_nhds).2.2 s3
  refine ⟨⟨Q5, R6, D₁, fromAvg, toAvg, hQ5_sm, hR6_sm, ?_, ?_, ?_, ?_, ?_, hQ5_d1, ?_, hQ5_r, ?_⟩⟩
  · filter_upwards [projPParam_smooth hRem2_sm, projPParam_smooth hRem3_sm,
      projPParam_smooth hRem4_sm, projPParam_smooth hRem5_sm] with q h2 h3 h4 h5
    exact ((h2.add (contDiffAt_snd.snd.smul h3)).add
      ((contDiffAt_snd.snd.pow 2).smul h4)).add ((contDiffAt_snd.snd.pow 3).smul h5)
  · filter_upwards [hH5_sm, t5.eventually hH4_sm, t4.eventually hH3_sm, t3.eventually hH2_sm] with q h5 h4 h3 h2
    exact h2.comp q ((h3.comp q ((h4.comp q (h5.prodMk contDiffAt_snd)).prodMk contDiffAt_snd)).prodMk contDiffAt_snd)
  · filter_upwards [hH2i_sm, s2.eventually hH3i_sm, s3.eventually hH4i_sm, s4.eventually hH5i_sm] with q h2 h3 h4 h5
    exact h5.comp q ((h4.comp q ((h3.comp q (h2.prodMk contDiffAt_snd)).prodMk contDiffAt_snd)).prodMk contDiffAt_snd)
  · filter_upwards [hQ2_z, hQ3_z, hQ4_z, hQ5_z] with p h2 h3 h4 h5
    exact ⟨h5.1, by simp [fromAvg, h5.2.1, h4.2.1, h3.2.1, h2.2.1],
      by simp [toAvg, h2.2.2, h3.2.2, h4.2.2, h5.2.2]⟩
  · filter_upwards [hQ2_d0, hQ3_d0, hQ4_d0, hQ5_d0] with q h2 h3 h4 h5
    exact ⟨h5.1, by simp [fromAvg, h5.2.1, h4.2.1, h3.2.1, h2.2.1],
      by simp [toAvg, h2.2.2, h3.2.2, h4.2.2, h5.2.2]⟩
  · filter_upwards [hQ5_c, t5.eventually hQ4_c, t4.eventually hQ3_c, t3.eventually hQ2_c,
      hQ2_c, s2.eventually hQ3_c, s3.eventually hQ4_c, s4.eventually hQ5_c] with
      q c5 c4 c3 c2 d2 d3 d4 d5
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [toAvg, fromAvg]; rw [c2.1, c3.1, c4.1, c5.1]
    · dsimp only [toAvg, fromAvg]; rw [d5.2.1, d4.2.1, d3.2.1, d2.2.1]
    · dsimp only [fromAvg]; rw [c5.2.2, c4.2.2, c3.2.2, c2.2.2]
  · filter_upwards [hQ2_p, hQ3_p, hQ4_p, hQ5_p] with q p2 p3 p4 p5
    dsimp only [D₁]
    have hsum : projPParam Q5 q - projPParam Q0 q =
        (projPParam Q2 q - projPParam Q0 q) + (projPParam Q3 q - projPParam Q2 q) +
        (projPParam Q4 q - projPParam Q3 q) + (projPParam Q5 q - projPParam Q4 q) := by abel
    rw [hsum, p2, p3, p4, p5]
    simp only [smul_add, smul_smul]
    congr 1 <;> congr 1 <;> congr 1 <;> ring_nf

end ToralFSN