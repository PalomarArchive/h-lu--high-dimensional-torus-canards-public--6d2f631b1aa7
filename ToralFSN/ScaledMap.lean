module

public import ToralFSN.Jets
public import ToralFSN.Oscillatory
public import ToralFSN.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace ToralFSN

set_option linter.unusedSectionVars false

/-- Scaled parameter curve (4.8): `ε = δ^2`, `μ = μ_*(δ^2) + δ^2 v`. -/
def scaledPar (crit : ℝ → ℝ) (v δ : ℝ) : Params := (crit (δ ^ 2) + δ ^ 2 * v, δ ^ 2)

/-- Scaled shift into the return input space (5.1). -/
def scaledInput (branch : Params → Sect) (crit : ℝ → ℝ) (arg : (Sect × ℝ) × ℝ) : Input :=
  let par := scaledPar crit arg.1.2 arg.2
  (par, branch par + (arg.2 * arg.1.1.1, arg.2 ^ 2 * arg.1.1.2.1, arg.2 ^ 2 * arg.1.1.2.2))

/-- Rescaled fast displacement before Hadamard division by `δ`. -/
def scaledF (K : Input → Sect) (branch : Params → Sect) (crit : ℝ → ℝ) (arg : (Sect × ℝ) × ℝ) : ℝ :=
  (K (scaledInput branch crit arg)).1

/-- Rescaled return map (5.3) extended smoothly through `δ = 0`. -/
def scaledQ (K : Input → Sect) (branch : Params → Sect) (crit : ℝ → ℝ) (arg : (Sect × ℝ) × ℝ) : Sect :=
  let val := K (scaledInput branch crit arg)
  (arg.1.1.1 + hadamardDiv (scaledF K branch crit) arg,
   arg.1.1.2.1 + val.2.1,
   arg.1.1.2.2 + val.2.2)

/-- Leading planar/slow vector field `W` in (5.4). -/
def fieldW (a : ℝ) (u : Sect) : Sect :=
  (u.2.1 + u.1 ^ 2 / 2, -a * u.1, 0)

/-- Derivative of `W` applied to `W`. -/
def fieldDWW (a : ℝ) (u : Sect) : Sect :=
  (-a * u.1 + u.1 * (u.2.1 + u.1 ^ 2 / 2), -a * (u.2.1 + u.1 ^ 2 / 2), 0)

/-- Second-order drift vector `N` in (5.4). -/
def fieldN (K : Input → Sect) (cf : Coeff) (v : ℝ) (u : Sect) : Sect :=
  let D1 := dy K + cf.a / 2
  let α := (second K 0 xUnit yUnit).1
  let χ := (thirdDiff K 0 xUnit xUnit xUnit).1 / 6
  let g2 := (second K 0 xUnit xUnit).2.1 / 2
  let h2 := (second K 0 xUnit xUnit).2.2 / 2
  ((cf.rho * v - D1) * u.1 + (α - 1 / 2) * u.1 * u.2.1 + (χ - 1 / 4) * u.1 ^ 3,
   D1 * u.2.1 + cf.e * u.2.2 + (g2 + cf.a / 4) * u.1 ^ 2,
   jy K * u.2.1 + cf.β * u.2.2 + h2 * u.1 ^ 2)

theorem scaledPar_zero {crit : ℝ → ℝ} (h0 : crit 0 = 0) (v : ℝ) :
    scaledPar crit v 0 = 0 := by
  simp [scaledPar, h0]

theorem scaledPar_smooth {crit : ℝ → ℝ} (hc : SmoothNear crit 0) :
    ∀ v₀ : ℝ, SmoothNear (fun p : ℝ × ℝ => scaledPar crit p.1 p.2) (v₀, 0) := by
  intro v₀
  have hsq : Tendsto (fun p : ℝ × ℝ => p.2 ^ 2) (𝓝 (v₀, 0)) (𝓝 0) := by
    have : Continuous (fun p : ℝ × ℝ => p.2 ^ 2) := by fun_prop
    simpa using this.tendsto (v₀, 0)
  filter_upwards [hsq.eventually hc] with p hp
  unfold scaledPar
  exact ((hp.comp p (contDiffAt_snd.pow 2)).add ((contDiffAt_snd.pow 2).mul contDiffAt_fst)).prodMk
    (contDiffAt_snd.pow 2)

theorem scaledInput_zero {branch : Params → Sect} {crit : ℝ → ℝ}
    (hb : branch 0 = 0) (hc : crit 0 = 0) (u : Sect) (v : ℝ) :
    scaledInput branch crit ((u, v), 0) = 0 := by
  simp [scaledInput, scaledPar_zero hc v, hb]

theorem scaledInput_smooth {branch : Params → Sect} {crit : ℝ → ℝ}
    (hb : SmoothNear branch 0) (hbr0 : branch 0 = 0)
    (hc : SmoothNear crit 0) (hc0 : crit 0 = 0) (u₀ : Sect) (v₀ : ℝ) :
    SmoothNear (scaledInput branch crit) ((u₀, v₀), 0) := by
  have hpar := scaledPar_smooth hc v₀
  have hpt : Tendsto (fun arg : (Sect × ℝ) × ℝ => scaledPar crit arg.1.2 arg.2)
      (𝓝 ((u₀, v₀), 0)) (𝓝 0) := by
    have : Tendsto (fun arg : (Sect × ℝ) × ℝ => (arg.1.2, arg.2)) (𝓝 ((u₀, v₀), 0)) (𝓝 (v₀, 0)) :=
      (continuous_fst.snd.prodMk continuous_snd).tendsto _
    exact (hpar.atBase.continuousAt.tendsto.mono_right (by rw [scaledPar_zero hc0])).comp this
  have hp_sm : SmoothNear (fun arg : (Sect × ℝ) × ℝ => scaledPar crit arg.1.2 arg.2) ((u₀, v₀), 0) := by
    have hto : Tendsto (fun arg : (Sect × ℝ) × ℝ => (arg.1.2, arg.2)) (𝓝 ((u₀, v₀), 0)) (𝓝 (v₀, 0)) :=
      (continuous_fst.snd.prodMk continuous_snd).tendsto _
    filter_upwards [hto.eventually hpar] with arg harg
    exact harg.comp arg (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  filter_upwards [hp_sm, hpt.eventually hb] with arg hp hbr
  have hb_at := hbr.comp arg hp
  refine hp.prodMk (hb_at.add ?_)
  exact (contDiffAt_snd.mul contDiffAt_fst.fst.fst).prodMk
    (((contDiffAt_snd.pow 2).mul contDiffAt_fst.fst.snd.fst).prodMk
     ((contDiffAt_snd.pow 2).mul contDiffAt_fst.fst.snd.snd))

/-- Smoothness of `scaledQ` near `((u₀, v₀), 0)` for any `(u₀, v₀)`. -/
theorem scaledQ_smooth {K : Input → Sect} {branch : Params → Sect} {crit : ℝ → ℝ}
    (hK : SmoothNear K 0) (hK0 : K 0 = 0)
    (hb : SmoothNear branch 0) (hb0 : branch 0 = 0)
    (hc : SmoothNear crit 0) (hc0 : crit 0 = 0) (u₀ : Sect) (v₀ : ℝ) :
    SmoothNear (scaledQ K branch crit) ((u₀, v₀), 0) := by
  have hin_sm := scaledInput_smooth hb hb0 hc hc0 u₀ v₀
  have hin_t : Tendsto (scaledInput branch crit) (𝓝 ((u₀, v₀), 0)) (𝓝 0) := by
    simpa [scaledInput_zero hb0 hc0] using hin_sm.atBase.continuousAt.tendsto
  have hK_sm : SmoothNear (fun arg => K (scaledInput branch crit arg)) ((u₀, v₀), 0) := by
    filter_upwards [hin_sm, hin_t.eventually hK] with arg hi hka
    exact hka.comp arg hi
  have hF_sm : SmoothNear (scaledF K branch crit) ((u₀, v₀), 0) :=
    hK_sm.mono fun _ hp => hp.fst
  have hF_z : ∀ᶠ uv : Sect × ℝ in 𝓝 (u₀, v₀), scaledF K branch crit (uv, 0) = 0 :=
    Eventually.of_forall fun uv => by
      simp [scaledF, scaledInput_zero hb0 hc0, hK0]
  obtain ⟨hdiv_sm, _, _⟩ := smoothDiv hF_sm hF_z
  filter_upwards [hdiv_sm, hK_sm] with arg hd hk
  exact (contDiffAt_fst.fst.fst.add hd).prodMk
    ((contDiffAt_fst.fst.snd.fst.add hk.snd.fst).prodMk
     (contDiffAt_fst.fst.snd.snd.add hk.snd.snd))

/-- Conjugacy identity for `δ ≠ 0`: `scaledQ` is the exact rescaled return map. -/
theorem scaledQ_conj {K : Input → Sect} {branch : Params → Sect} {crit : ℝ → ℝ}
    (hK : SmoothNear K 0) (hK0 : K 0 = 0)
    (hb : SmoothNear branch 0) (hb0 : branch 0 = 0)
    (hc : SmoothNear crit 0) (hc0 : crit 0 = 0) (u₀ : Sect) (v₀ : ℝ) :
    ∀ᶠ arg : (Sect × ℝ) × ℝ in 𝓝 ((u₀, v₀), 0), arg.2 ≠ 0 →
      let par := scaledPar crit arg.1.2 arg.2
      let u := arg.1.1
      let q := scaledQ K branch crit arg
      branch par + (arg.2 * q.1, arg.2 ^ 2 * q.2.1, arg.2 ^ 2 * q.2.2) =
        step K par (branch par + (arg.2 * u.1, arg.2 ^ 2 * u.2.1, arg.2 ^ 2 * u.2.2)) := by
  have hin_sm := scaledInput_smooth hb hb0 hc hc0 u₀ v₀
  have hin_t : Tendsto (scaledInput branch crit) (𝓝 ((u₀, v₀), 0)) (𝓝 0) := by
    simpa [scaledInput_zero hb0 hc0] using hin_sm.atBase.continuousAt.tendsto
  have hF_sm : SmoothNear (scaledF K branch crit) ((u₀, v₀), 0) := by
    filter_upwards [hin_sm, hin_t.eventually hK] with arg hi hka
    exact (hka.comp arg hi).fst
  have hF_z : ∀ᶠ uv : Sect × ℝ in 𝓝 (u₀, v₀), scaledF K branch crit (uv, 0) = 0 :=
    Eventually.of_forall fun uv => by simp [scaledF, scaledInput_zero hb0 hc0, hK0]
  obtain ⟨_, hfac, _⟩ := smoothDiv hF_sm hF_z
  filter_upwards [hfac] with arg hf hne
  have hf' : (K (scaledInput branch crit arg)).1 =
      arg.2 * hadamardDiv (scaledF K branch crit) arg := by
    simpa [scaledF, smul_eq_mul] using hf
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [scaledQ, step, scaledInput, Prod.fst_add] at hf' ⊢; rw [hf']; ring
  · simp only [scaledQ, step, scaledInput, scaledPar, Prod.snd_add, Prod.fst_add]; ring
  · simp only [scaledQ, step, scaledInput, scaledPar, Prod.snd_add, Prod.fst_add]; ring

/-- The origin `u = 0` is fixed by `scaledQ` for all nearby `(v, δ)`. -/
theorem scaledQ_zero_pt {K : Input → Sect} {branch : Params → Sect} {crit : ℝ → ℝ}
    (hK : SmoothNear K 0) (hK0 : K 0 = 0)
    (hb : ZeroGraph K 0 branch) (hc : SmoothNear crit 0) (hc0 : crit 0 = 0) (v₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0), scaledQ K branch crit ((0, p.1), p.2) = 0 := by
  have hpar := scaledPar_smooth hc v₀
  have hpt : Tendsto (fun p : ℝ × ℝ => scaledPar crit p.1 p.2) (𝓝 (v₀, 0)) (𝓝 0) := by
    have := hpar.atBase.continuousAt.tendsto
    rwa [scaledPar_zero hc0] at this
  have hsol : ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0),
      K (scaledPar crit p.1 p.2, branch (scaledPar crit p.1 p.2)) = 0 := hpt.eventually hb.solves
  have hin_sm := scaledInput_smooth hb.smooth hb.initial hc hc0 0 v₀
  have hin_t : Tendsto (scaledInput branch crit) (𝓝 ((0, v₀), 0)) (𝓝 0) := by
    simpa [scaledInput_zero hb.initial hc0] using hin_sm.atBase.continuousAt.tendsto
  have hF_sm : SmoothNear (scaledF K branch crit) ((0, v₀), 0) := by
    filter_upwards [hin_sm, hin_t.eventually hK] with arg hi hka
    exact (hka.comp arg hi).fst
  have hF_z : ∀ᶠ uv : Sect × ℝ in 𝓝 (0, v₀), scaledF K branch crit (uv, 0) = 0 :=
    Eventually.of_forall fun uv => by simp [scaledF, scaledInput_zero hb.initial hc0, hK0]
  obtain ⟨hdiv_sm, hfac, _⟩ := smoothDiv hF_sm hF_z
  have hto3 : Tendsto (fun p : ℝ × ℝ => (((0 : Sect), p.1), p.2)) (𝓝 (v₀, 0)) (𝓝 ((0, v₀), 0)) := by
    have : Continuous (fun p : ℝ × ℝ => (((0 : Sect), p.1), p.2)) := by fun_prop
    exact this.tendsto (v₀, 0)
  have hdiv_zero : ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0),
      hadamardDiv (scaledF K branch crit) ((0, p.1), p.2) = 0 := by
    have hcont : ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0),
        ContinuousAt (fun δ : ℝ => hadamardDiv (scaledF K branch crit) ((0, p.1), δ)) 0 := by
      have hslice : Tendsto (fun p : ℝ × ℝ => (((0 : Sect), p.1), (0 : ℝ))) (𝓝 (v₀, 0)) (𝓝 ((0, v₀), 0)) := by
        have : Continuous (fun p : ℝ × ℝ => (((0 : Sect), p.1), (0 : ℝ))) := by fun_prop
        exact this.tendsto (v₀, 0)
      filter_upwards [hslice.eventually hdiv_sm] with p hp
      exact (hp.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
    have hne_z : ∀ᶠ p : ℝ × ℝ in 𝓝 (v₀, 0), p.2 ≠ 0 →
        hadamardDiv (scaledF K branch crit) ((0, p.1), p.2) = 0 := by
      filter_upwards [hsol, hto3.eventually hfac] with p hp hf hne
      have h1 : scaledF K branch crit ((0, p.1), p.2) = 0 := by
        have : scaledInput branch crit ((0, p.1), p.2) =
            (scaledPar crit p.1 p.2, branch (scaledPar crit p.1 p.2)) := by
          simp [scaledInput]
        simpa [scaledF, this] using congrArg Prod.fst hp
      rw [h1] at hf
      have hf' : 0 = p.2 * hadamardDiv (scaledF K branch crit) ((0, p.1), p.2) := by
        simpa [smul_eq_mul] using hf
      exact (mul_eq_zero.mp hf'.symm).resolve_left hne
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hne_z.and hcont)
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun p hp => ?_⟩
    by_cases hδ : p.2 = 0
    · have hc0' := (hball hp).2
      have hpos_eps : 0 < r - dist p (v₀, 0) := sub_pos.mpr hp
      have hev : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ),
          hadamardDiv (scaledF K branch crit) ((0, p.1), δ) = 0 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hpos_eps)] with δ hδne hδm
        have hm : dist (p.1, δ) (v₀, 0) < r := by
          rw [Prod.dist_eq] at hp ⊢
          have h1 : dist p.1 v₀ < r := (le_max_left _ _).trans_lt hp
          have h2 : dist δ 0 < r - dist p (v₀, 0) := Metric.mem_ball.mp hδm
          have h2' : dist δ 0 < r := by
            have := dist_nonneg (x := p) (y := (v₀, 0))
            linarith
          exact max_lt h1 h2'
        exact (hball hm).1 hδne
      have htend : Tendsto (fun δ : ℝ => hadamardDiv (scaledF K branch crit) ((0, p.1), δ))
          (𝓝[≠] (0 : ℝ)) (𝓝 (hadamardDiv (scaledF K branch crit) ((0, p.1), 0))) :=
        hc0'.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : hadamardDiv (scaledF K branch crit) ((0, p.1), 0) = 0 :=
        tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      simpa [hδ] using h0
    · exact (hball hp).1 hδ
  filter_upwards [hsol, hdiv_zero] with p hp hd
  have h1 : scaledInput branch crit ((0, p.1), p.2) =
      (scaledPar crit p.1 p.2, branch (scaledPar crit p.1 p.2)) := by simp [scaledInput]
  simp [scaledQ, h1, hp, hd]

private lemma jet2_of_isBigO {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {c0 c1 c2 : E} (hf : SmoothNear f 0)
    (hO : (fun δ : ℝ => f δ - (c0 + δ • c1 + (δ ^ 2 / 2) • c2)) =O[𝓝 (0 : ℝ)] fun δ => δ ^ 3) :
    f 0 = c0 ∧ HasDerivAt f c1 0 ∧ HasDerivAt (deriv f) c2 0 := by
  let poly : ℝ → E := fun δ => c0 + δ • c1 + (δ ^ 2 / 2) • c2
  let g : ℝ → E := fun δ => f δ - poly δ
  have hpoly_sm : SmoothNear poly 0 := Eventually.of_forall fun δ => by
    dsimp only [poly]; fun_prop
  have hg_sm : SmoothNear g 0 := by
    filter_upwards [hf, hpoly_sm] with δ h1 h2; exact h1.sub h2
  have hg_O : g =O[𝓝 (0 : ℝ)] fun δ : ℝ => ‖δ‖ ^ (2 + 1) := by
    refine hO.trans ?_
    refine IsBigO.of_bound 1 (Eventually.of_forall fun δ => ?_)
    simp [norm_pow]
  have h0 : g 0 = 0 := by
    have := diag_iteratedFDeriv_zero_of_isBigO hg_sm hg_O 0 (by omega) 1
    simpa [iteratedFDeriv_zero_apply] using this
  have h1 : fderiv ℝ g 0 1 = 0 := by
    have := diag_iteratedFDeriv_zero_of_isBigO hg_sm hg_O 1 (by omega) 1
    simpa [iteratedFDeriv_one_apply] using this
  have h2 : fderiv ℝ (fderiv ℝ g) 0 1 1 = 0 := by
    have := diag_iteratedFDeriv_zero_of_isBigO hg_sm hg_O 2 (by omega) 1
    have hstep := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 1) (f := g) (x := (0 : ℝ)) (m := fun _ => (1 : ℝ))
    rw [hstep] at this
    simpa [iteratedFDeriv_one_apply, Fin.init] using this
  have hpoly_d : ∀ δ : ℝ, HasDerivAt poly (c1 + δ • c2) δ := by
    intro δ
    have hd1 : HasDerivAt (fun t : ℝ => t • c1) c1 δ := by
      simpa using (hasDerivAt_id' δ).smul_const c1
    have hd2 : HasDerivAt (fun t : ℝ => (t ^ 2 / 2) • c2) (δ • c2) δ := by
      have ht : HasDerivAt (fun t : ℝ => t ^ 2 / 2) δ δ := by
        simpa [pow_two, show (δ + δ) / 2 = δ by ring] using
          (((hasDerivAt_id' δ).mul (hasDerivAt_id' δ)).div_const 2)
      exact ht.smul_const c2
    exact (hd1.const_add c0).add hd2
  refine ⟨?_, ?_, ?_⟩
  · have : f 0 - c0 = 0 := by simpa [g, poly] using h0
    exact sub_eq_zero.mp this
  · have hgd : HasDerivAt g 0 0 := by
      have hd := (hg_sm.atBase.differentiableAt (by simp)).hasDerivAt
      rw [show deriv g 0 = fderiv ℝ g 0 1 from rfl, h1] at hd
      exact hd
    have := hgd.add (hpoly_d 0)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun δ => by simp [g])).congr_deriv (by simp)
  · have hdg_eq : deriv g = fun δ : ℝ => fderiv ℝ g δ 1 := rfl
    have hdg_at : HasDerivAt (deriv g) 0 0 := by
      have hd_fd : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
        (hg_sm.atBase.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
      have hd := (hd_fd.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℝ) 0)).hasDerivAt
      rw [hdg_eq]
      exact hd.congr_deriv (by simpa using h2)
    have hdp_at : HasDerivAt (fun δ : ℝ => c1 + δ • c2) c2 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const c2).const_add c1
    have hsum := hdg_at.add hdp_at
    refine (hsum.congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [hg_sm, hpoly_sm] with δ hgd' hpd'
    have hd1 : HasDerivAt f (deriv g δ + (c1 + δ • c2)) δ := by
      have := ((hgd'.differentiableAt (by simp)).hasDerivAt).add (hpoly_d δ)
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [g])
    exact hd1.deriv

/-- Derivative of `F_x` along the scaled parameter curve in `ε = δ^2`. -/
theorem scaledFx_deriv {K : Input → Sect} {m : Sect → ℝ} {cf : Coeff}
    {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (red : Reduction K m cf branch rate) (hc : Critical (logPair K branch rate) crit) (v : ℝ) :
    HasDerivAt (fun ε : ℝ => (fderiv ℝ K (place branch (crit ε + ε * v, ε)) (0, axis 1)).1)
      (cf.rho * v - dy K - cf.a) 0 := by
  let parEps : ℝ → Params := fun ε => (crit ε + ε * v, ε)
  have hp0 : parEps 0 = 0 := by simp [parEps, hc.initial]
  have hp_sm : SmoothNear parEps 0 := by
    filter_upwards [hc.smooth] with ε hε
    exact (hε.add (contDiffAt_id.mul contDiffAt_const)).prodMk contDiffAt_id
  have hp_t : Tendsto parEps (𝓝 0) (𝓝 0) := by
    simpa [hp0] using hp_sm.atBase.continuousAt.tendsto
  have hcrit_d : HasDerivAt crit (deriv crit 0) 0 :=
    (hc.smooth.atBase.differentiableAt (by simp)).hasDerivAt
  have hp_d : HasDerivAt parEps (deriv crit 0 + v, 1) 0 :=
    (hcrit_d.add (by simpa using (hasDerivAt_id' (0 : ℝ)).mul_const v)).prodMk (hasDerivAt_id' 0)
  have hlog_crit : fderiv ℝ (logPair K branch rate) 0 (deriv crit 0, 1) = 0 := by
    have hc_d : HasDerivAt (curve crit) (deriv crit 0, 1) 0 := hcrit_d.prodMk (hasDerivAt_id' 0)
    have h1 := red.smoothLog.along hc.origin hc_d
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hc.solves)
  have hlog_d : HasDerivAt (fun ε : ℝ => logPair K branch rate (parEps ε)) (cf.rho * v) 0 := by
    have h1 := red.smoothLog.along hp0 hp_d
    refine h1.congr_deriv ?_
    have hv : (deriv crit 0 + v, (1 : ℝ)) = (deriv crit 0, 1) + v • ((1, 0) : Params) := by
      ext <;> simp
    rw [hv, map_add, map_smul, smul_eq_mul, hlog_crit, zero_add]
    have hmu : fderiv ℝ (logPair K branch rate) 0 (1, 0) = cf.rho := red.logMu
    rw [hmu, mul_comm]
  have hmod_d : HasDerivAt (fun ε : ℝ => modulusSq K branch rate (parEps ε)) (cf.rho * v) 0 := by
    have hexp := hlog_d.exp
    rw [hp0, red.logZero, Real.exp_zero, one_mul] at hexp
    refine hexp.congr_of_eventuallyEq ?_
    filter_upwards [hp_t.eventually red.positive, hp_t.eventually red.logEq] with ε hpos hle
    rw [hle, Real.exp_log hpos.2]
  let rem : ℝ → ℝ := fun ε =>
    (divided K branch (parEps ε)).2.1.2.1 + (divided K branch (parEps ε)).2.2.2.2 -
      rate (parEps ε) + coef K branch rate (parEps ε)
  have hrem_sm : SmoothNear rem 0 := by
    have hdiv := (hp_t.eventually (smoothDivided red.layer.smooth red.graph))
    have hrt := hp_t.eventually red.weak.smooth
    have hcf := hp_t.eventually red.smoothCoef
    filter_upwards [hp_sm, hdiv, hrt, hcf] with ε hp hd hr hc'
    exact (((hd.comp ε hp).snd.fst.snd.fst.add (hd.comp ε hp).snd.snd.snd.snd).sub
      (hr.comp ε hp)).add (hc'.comp ε hp)
  have hrem0 : rem 0 = dy K + cf.a := by
    simp only [rem, hp0, red.layer.jet.dividedZero red.graph, red.initial, red.coefZero]
    ring
  have hrem_d : HasDerivAt (fun ε : ℝ => ε * rem ε) (dy K + cf.a) 0 := by
    have := (hasDerivAt_id (0 : ℝ)).mul (hrem_sm.atBase.differentiableAt (by simp)).hasDerivAt
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun ε => rfl)).congr_deriv ?_
    simp [hrem0]
  have hsub := hmod_d.sub hrem_d
  have hfin : HasDerivAt (fun ε : ℝ => modulusSq K branch rate (parEps ε) - ε * rem ε - 1)
      (cf.rho * v - dy K - cf.a) 0 :=
    ((hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).sub_const 1).congr_deriv (by ring)
  exact hfin.congr_of_eventuallyEq (Eventually.of_forall fun ε => by
    simp only [modulusSq, sumAt, sigma, prodAt, rem, divided, parEps]; ring)

/-- Expansion (4.9) of `F_x` along the scaled parameter curve. -/
theorem scaledFx_expansion {K : Input → Sect} {m : Sect → ℝ} {cf : Coeff}
    {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (red : Reduction K m cf branch rate) (hc : Critical (logPair K branch rate) crit) (v : ℝ) :
    (fun δ : ℝ => (fderiv ℝ K (place branch (scaledPar crit v δ)) (0, axis 1)).1 -
      δ ^ 2 * (cf.rho * v - dy K - cf.a)) =O[𝓝 (0 : ℝ)] fun δ => δ ^ 4 := by
  let parEps : ℝ → Params := fun ε => (crit ε + ε * v, ε)
  let fxEps : ℝ → ℝ := fun ε => (fderiv ℝ K (place branch (parEps ε)) (0, axis 1)).1
  have hp0 : parEps 0 = 0 := by simp [parEps, hc.initial]
  have hp_sm : SmoothNear parEps 0 := by
    filter_upwards [hc.smooth] with ε hε
    exact (hε.add (contDiffAt_id.mul contDiffAt_const)).prodMk contDiffAt_id
  have hp_t : Tendsto parEps (𝓝 0) (𝓝 0) := by
    simpa [hp0] using hp_sm.atBase.continuousAt.tendsto
  have hfx_sm : SmoothNear fxEps 0 := by
    filter_upwards [hp_sm, hp_t.eventually (smoothDivided red.layer.smooth red.graph)] with ε hp hd
    exact (hd.comp ε hp).fst.fst
  have hfx0 : fxEps 0 = 0 := by
    have := red.layer.jet.dividedZero red.graph
    simpa [fxEps, hp0, divided] using congrArg (fun c : Columns => c.1.1) this
  have hO : (fun ε : ℝ => fxEps ε - (cf.rho * v - dy K - cf.a) * ε) =O[𝓝 (0 : ℝ)] fun ε => ε ^ 2 :=
    (quadratic_error hfx_sm (scaledFx_deriv red hc v)).congr
      (fun ε => by rw [hfx0, sub_zero]) (fun _ => rfl)
  have hsq : Tendsto (fun δ : ℝ => δ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have hc' := hO.comp_tendsto hsq
  exact hc'.congr
    (fun δ => by dsimp only [Function.comp_def, fxEps, parEps, scaledPar]; ring)
    (fun δ => by dsimp only [Function.comp_def]; ring)

private lemma isBigO_prod_of {f : ℝ → Sect} {g : ℝ → ℝ}
    (h1 : (fun δ => (f δ).1) =O[𝓝 (0 : ℝ)] g)
    (h2 : (fun δ => (f δ).2.1) =O[𝓝 (0 : ℝ)] g)
    (h3 : (fun δ => (f δ).2.2) =O[𝓝 (0 : ℝ)] g) :
    f =O[𝓝 (0 : ℝ)] g := by
  obtain ⟨C1, hC1⟩ := h1.bound
  obtain ⟨C2, hC2⟩ := h2.bound
  obtain ⟨C3, hC3⟩ := h3.bound
  refine IsBigO.of_bound (max (max C1 C2) C3) ?_
  filter_upwards [hC1, hC2, hC3] with δ b1 b2 b3
  have hle : max (max ‖(f δ).1‖ ‖(f δ).2.1‖) ‖(f δ).2.2‖ ≤ max (max C1 C2) C3 * ‖g δ‖ := by
    refine max_le (max_le ?_ ?_) ?_
    · exact b1.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (norm_nonneg _))
    · exact b2.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (norm_nonneg _))
    · exact b3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hnorm : ‖f δ‖ = max (max ‖(f δ).1‖ ‖(f δ).2.1‖) ‖(f δ).2.2‖ := by
    simp [Prod.norm_def, max_assoc]
  have hnorm' : ‖f δ‖ ≤ max ‖(f δ).1‖ (max ‖(f δ).2.1‖ ‖(f δ).2.2‖) := by
    simp [Prod.norm_def]
  exact hnorm'.trans (max_le
    (b1.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (norm_nonneg _)))
    (max_le
      (b2.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (norm_nonneg _)))
      (b3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))))

private lemma isBigO_pow_of_ge {k m : ℕ} (h : k ≤ m) :
    (fun δ : ℝ => δ ^ m) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ k := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with δ hδ
  have hn : ‖δ‖ ≤ 1 := by
    have := Metric.mem_ball.mp hδ
    rw [dist_zero_right] at this; exact this.le
  simp only [one_mul, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg δ) hn h

/-- Second-order Taylor jet (5.3)–(5.4) of the rescaled return map `scaledQ` at `δ = 0`. -/
theorem scaledQ_jet {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (u : Sect) (v : ℝ) :
    let q := fun δ : ℝ => scaledQ ret.K branch crit ((u, v), δ)
    q 0 = u ∧
    HasDerivAt q (fieldW cf.a u) 0 ∧
    HasDerivAt (deriv q) (fieldDWW cf.a u + (2 : ℝ) • fieldN ret.K cf v u) 0 := by
  intro q
  let K := ret.K
  have lay := red.layer
  let R := u.1; let Y := u.2.1; let Z := u.2.2
  let parEps : ℝ → Params := fun ε => (crit ε + ε * v, ε)
  let p0Eps : ℝ → Input := fun ε => place branch (parEps ε)
  let p0 : ℝ → Input := fun δ => place branch (scaledPar crit v δ)
  let v1 : Input := R • xUnit
  let v2 : Input := Y • yUnit + Z • zUnit
  let inc : ℝ → Input := fun δ => δ • v1 + δ ^ 2 • v2
  have hp0_eq : ∀ δ : ℝ, p0 δ = p0Eps (δ ^ 2) := fun _ => rfl
  have hin_eq : ∀ δ : ℝ, scaledInput branch crit ((u, v), δ) = p0 δ + inc δ := by
    intro δ
    dsimp only [scaledInput, p0, inc, v1, v2, xUnit, yUnit, zUnit, axis, vertical, third, place, R, Y, Z]
    ext <;> simp
  have hp0Eps_zero : p0Eps 0 = 0 := by
    simp [p0Eps, parEps, hc.initial, place]; exact red.graph.initial
  have hp0Eps_sm : SmoothNear p0Eps 0 := by
    have hp_sm : SmoothNear parEps 0 := by
      filter_upwards [hc.smooth] with ε hε
      exact (hε.add (contDiffAt_id.mul contDiffAt_const)).prodMk contDiffAt_id
    have hp_t : Tendsto parEps (𝓝 0) (𝓝 0) := by
      have ht := hp_sm.atBase.continuousAt.tendsto
      rwa [show parEps 0 = 0 by simp [parEps, hc.initial]] at ht
    filter_upwards [hp_sm, hp_t.eventually red.graph.smooth] with ε hp hb
    exact hp.prodMk (hb.comp ε hp)
  have hsq_t : Tendsto (fun δ : ℝ => δ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have hp0_t : Tendsto p0 (𝓝 0) (𝓝 0) := by
    have : Tendsto p0Eps (𝓝 0) (𝓝 0) := by
      simpa [hp0Eps_zero] using hp0Eps_sm.atBase.continuousAt.tendsto
    exact this.comp hsq_t
  have hinc_t : Tendsto inc (𝓝 0) (𝓝 0) := by
    have : Continuous inc := by dsimp only [inc]; fun_prop
    simpa [inc] using this.tendsto 0
  have hinc_O1 : inc =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ := by
    have hv1 : (fun δ : ℝ => δ • v1) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ :=
      IsBigO.of_bound ‖v1‖ (Eventually.of_forall fun δ => by simp [norm_smul, mul_comm])
    have hv2 : (fun δ : ℝ => δ ^ 2 • v2) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ :=
      (IsBigO.of_bound ‖v2‖ (Eventually.of_forall fun δ => by simp [norm_smul, mul_comm])).trans
        ((isBigO_pow_of_ge (k := 1) (m := 2) (by omega)).congr (fun _ => rfl) (fun δ => pow_one δ))
    exact hv1.add hv2
  -- Helper: evaluate iteratedFDeriv at 0 in terms of second / thirdDiff
  have hif2 : ∀ a b : Input, iteratedFDeriv ℝ 2 K 0 ![a, b] = second K 0 a b := by
    intro a b
    rw [iteratedFDeriv_succ_apply_right (n := 1), iteratedFDeriv_one_apply]
    simp [second, Fin.init]
  have hif3 : ∀ a b c : Input, iteratedFDeriv ℝ 3 K 0 ![a, b, c] = thirdDiff K 0 a b c := by
    intro a b c
    rw [iteratedFDeriv_succ_apply_right (n := 2), iteratedFDeriv_succ_apply_right (n := 1),
      iteratedFDeriv_one_apply]
    simp [thirdDiff, second, Fin.init]
  -- Taylor remainder of K at p0 δ in direction inc δ using iteratedFDeriv
  have hrem_O : (fun δ : ℝ =>
      K (p0 δ + inc δ) -
        (iteratedFDeriv ℝ 1 K (p0 δ) (fun _ => inc δ) +
         (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 K (p0 δ) (fun _ => inc δ) +
         (1 / 6 : ℝ) • iteratedFDeriv ℝ 3 K (p0 δ) (fun _ => inc δ)))
      =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 := by
    have hcont4 : ContinuousAt (fun x : Input => ‖iteratedFDeriv ℝ 4 K x‖) 0 :=
      (lay.smooth.atBase.continuousAt_iteratedFDeriv (by simp : ((4 : ℕ) : ℕ∞ω) ≤ ∞)).norm
    have hM4 : ∃ M > 0, ∀ᶠ x : Input in 𝓝 0, ‖iteratedFDeriv ℝ 4 K x‖ ≤ M := by
      refine ⟨‖iteratedFDeriv ℝ 4 K 0‖ + 1, by positivity, ?_⟩
      filter_upwards [hcont4.eventually (gt_mem_nhds (lt_add_one _))] with x hx
      exact hx.le
    obtain ⟨M, hMpos, hMev⟩ := hM4
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (lay.smooth.and hMev)
    have hsol : ∀ᶠ δ : ℝ in 𝓝 0, K (p0 δ) = 0 := by
      have hp_t : Tendsto (fun δ : ℝ => scaledPar crit v δ) (𝓝 0) (𝓝 0) := by
        have hp_sm : SmoothNear parEps 0 := by
          filter_upwards [hc.smooth] with ε hε
          exact (hε.add (contDiffAt_id.mul contDiffAt_const)).prodMk contDiffAt_id
        have ht : Tendsto parEps (𝓝 0) (𝓝 0) := by
          have ht' := hp_sm.atBase.continuousAt.tendsto
          rwa [show parEps 0 = 0 by simp [parEps, hc.initial]] at ht'
        exact ht.comp hsq_t
      exact hp_t.eventually red.graph.solves
    have hdist0 : ∀ᶠ δ : ℝ in 𝓝 0, dist (p0 δ) 0 < ρ / 2 :=
      hp0_t.eventually (Metric.ball_mem_nhds 0 (half_pos hρ))
    have hdisti : ∀ᶠ δ : ℝ in 𝓝 0, ‖inc δ‖ < ρ / 2 := by
      filter_upwards [hinc_t.eventually (Metric.ball_mem_nhds 0 (half_pos hρ))] with δ hδ
      simpa [dist_zero_right] using hδ
    have hC4 : (fun δ : ℝ => ‖inc δ‖ ^ 4) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 := by
      obtain ⟨C, hCpos, hC⟩ := hinc_O1.exists_pos
      refine IsBigO.of_bound (C ^ 4) ?_
      filter_upwards [hC.bound] with δ hδ
      have hn : ‖inc δ‖ ≤ C * ‖δ‖ := hδ
      have hr : ‖‖inc δ‖ ^ 4‖ = ‖inc δ‖ ^ 4 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      rw [hr, norm_pow, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hn 4
    refine IsBigO.trans (g := fun δ : ℝ => ‖inc δ‖ ^ 4) ?_ hC4
    refine IsBigO.of_bound ((6 : ℝ)⁻¹ * M) ?_
    filter_upwards [hsol, hdist0, hdisti] with δ hz hd0 hdi
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (p0 δ + t • inc δ) 0 < ρ := by
      intro t ht
      rw [dist_zero_right] at hd0 ⊢
      calc ‖p0 δ + t • inc δ‖ ≤ ‖p0 δ‖ + ‖t • inc δ‖ := norm_add_le _ _
        _ = ‖p0 δ‖ + t * ‖inc δ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        _ ≤ ‖p0 δ‖ + ‖inc δ‖ := by nlinarith [ht.2, norm_nonneg (inc δ)]
        _ < ρ / 2 + ρ / 2 := add_lt_add hd0 hdi
        _ = ρ := add_halves ρ
    have ht_eq := map_add_eq_sum_add_integral_iteratedFDeriv (n := 3) (f := K) (x := p0 δ) (y := inc δ)
      (fun t ht => (hball (hseg t ht)).1.of_le (by simp))
    have hsum_eq : ∑ i ∈ Finset.range 4, (i.factorial : ℝ)⁻¹ •
          iteratedFDeriv ℝ i K (p0 δ) (fun _ => inc δ) =
        iteratedFDeriv ℝ 1 K (p0 δ) (fun _ => inc δ) +
        (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 K (p0 δ) (fun _ => inc δ) +
        (1 / 6 : ℝ) • iteratedFDeriv ℝ 3 K (p0 δ) (fun _ => inc δ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        show Nat.factorial 3 = 6 by decide, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul,
        iteratedFDeriv_zero_apply, hz, one_div]
    rw [hsum_eq] at ht_eq
    have hsub_eq : K (p0 δ + inc δ) -
        (iteratedFDeriv ℝ 1 K (p0 δ) (fun _ => inc δ) +
         (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 K (p0 δ) (fun _ => inc δ) +
         (1 / 6 : ℝ) • iteratedFDeriv ℝ 3 K (p0 δ) (fun _ => inc δ)) =
        (6 : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 •
          iteratedFDeriv ℝ 4 K (p0 δ + t • inc δ) (fun _ => inc δ) := by
      have h6 : ((Nat.factorial 3 : ℕ) : ℝ)⁻¹ = (6 : ℝ)⁻¹ := by norm_num
      rw [h6] at ht_eq
      exact (eq_sub_of_add_eq' ht_eq.symm).symm
    rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hint_bd : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 3 •
        iteratedFDeriv ℝ 4 K (p0 δ + t • inc δ) (fun _ => inc δ)‖ ≤ M * ‖inc δ‖ ^ 4 := by
      have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖(1 - t) ^ 3 • iteratedFDeriv ℝ 4 K (p0 δ + t • inc δ) (fun _ => inc δ)‖ ≤ M * ‖inc δ‖ ^ 4 := by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        have htm : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        have h1t_nn : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith [ht.2]) 3
        have h1t : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1.le])
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1t_nn]
        have hml := (iteratedFDeriv ℝ 4 K (p0 δ + t • inc δ)).le_opNorm (fun _ => inc δ)
        simp only [Finset.prod_const, Finset.card_fin] at hml
        have hpt : ‖iteratedFDeriv ℝ 4 K (p0 δ + t • inc δ) (fun _ => inc δ)‖ ≤ M * ‖inc δ‖ ^ 4 :=
          hml.trans (mul_le_mul_of_nonneg_right (hball (hseg t htm)).2 (by positivity))
        calc (1 - t) ^ 3 * ‖iteratedFDeriv ℝ 4 K (p0 δ + t • inc δ) (fun _ => inc δ)‖
            ≤ 1 * (M * ‖inc δ‖ ^ 4) := mul_le_mul h1t hpt (norm_nonneg _) zero_le_one
          _ = M * ‖inc δ‖ ^ 4 := one_mul _
      simpa only [sub_zero, abs_one, mul_one] using
        intervalIntegral.norm_integral_le_of_norm_le_const hle
    have hnorm_rhs : ‖‖inc δ‖ ^ 4‖ = ‖inc δ‖ ^ 4 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    rw [hnorm_rhs]
    calc (6 : ℝ)⁻¹ * _ ≤ (6 : ℝ)⁻¹ * (M * ‖inc δ‖ ^ 4) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = (6 : ℝ)⁻¹ * M * ‖inc δ‖ ^ 4 := by ring
  -- Order-2 differences of iteratedFDeriv k K along p0 δ (k = 1, 2, 3)
  have hd_iter_O : ∀ k : ℕ, (fun δ : ℝ => iteratedFDeriv ℝ k K (p0 δ) - iteratedFDeriv ℝ k K 0)
      =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 2 := by
    intro k
    have hs : SmoothNear (fun ε => iteratedFDeriv ℝ k K (p0Eps ε)) 0 := by
      have hp_t : Tendsto p0Eps (𝓝 0) (𝓝 0) := by
        simpa [hp0Eps_zero] using hp0Eps_sm.atBase.continuousAt.tendsto
      have hk_sm : SmoothNear (iteratedFDeriv ℝ k K) 0 :=
        lay.smooth.mono fun x hx => hx.iteratedFDeriv_right (m := ∞) (by simp)
      filter_upwards [hp0Eps_sm, hp_t.eventually hk_sm] with ε hp hk
      exact hk.comp ε hp
    have hlin := (linear_error (hs.atBase.differentiableAt (by simp))).comp_tendsto hsq_t
    exact hlin.congr (fun δ => by simp [hp0Eps_zero, hp0_eq]) (fun _ => rfl)
  -- Base-point Taylor expansion of K (p0 δ + inc δ) up to O(δ^4)
  have ht1_O : (fun δ : ℝ => iteratedFDeriv ℝ 1 K (p0 δ) (fun _ => inc δ) -
      (δ • fderiv ℝ K (p0 δ) v1 + δ ^ 2 • fderiv ℝ K 0 v2)) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 := by
    have heq : ∀ δ : ℝ, iteratedFDeriv ℝ 1 K (p0 δ) (fun _ => inc δ) -
        (δ • fderiv ℝ K (p0 δ) v1 + δ ^ 2 • fderiv ℝ K 0 v2) =
        δ ^ 2 • ((iteratedFDeriv ℝ 1 K (p0 δ) - iteratedFDeriv ℝ 1 K 0) (fun _ => v2)) := by
      intro δ
      simp only [iteratedFDeriv_one_apply, inc, map_add, map_smul, sub_apply]
      rw [smul_sub]; abel
    simp_rw [heq]
    have hmul : (fun δ : ℝ => (iteratedFDeriv ℝ 1 K (p0 δ) - iteratedFDeriv ℝ 1 K 0) (fun _ => v2))
        =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 2 := by
      obtain ⟨C, hC⟩ := (hd_iter_O 1).bound
      refine IsBigO.of_bound (C * ‖v2‖) (hC.mono fun δ hδ => ?_)
      have hml := (iteratedFDeriv ℝ 1 K (p0 δ) - iteratedFDeriv ℝ 1 K 0).le_opNorm (fun _ => v2)
      simp only [Finset.prod_const, Finset.card_fin, pow_one] at hml
      calc ‖(iteratedFDeriv ℝ 1 K (p0 δ) - iteratedFDeriv ℝ 1 K 0) (fun _ => v2)‖
          ≤ ‖iteratedFDeriv ℝ 1 K (p0 δ) - iteratedFDeriv ℝ 1 K 0‖ * ‖v2‖ := hml
        _ ≤ (C * ‖δ ^ 2‖) * ‖v2‖ := mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
        _ = C * ‖v2‖ * ‖δ ^ 2‖ := by ring
    exact ((isBigO_refl (fun δ : ℝ => δ ^ 2) (𝓝 0)).smul hmul).congr
      (fun _ => rfl) (fun δ => by rw [smul_eq_mul]; ring)
  have ht2_O : (fun δ : ℝ => (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 K (p0 δ) (fun _ => inc δ) -
      ((δ ^ 2 / 2) • second K 0 v1 v1 + (δ ^ 3 / 2) • (second K 0 v1 v2 + second K 0 v2 v1)))
      =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 := by
    have hdiff : (fun δ : ℝ => iteratedFDeriv ℝ 2 K (p0 δ) (fun _ => inc δ) -
        iteratedFDeriv ℝ 2 K 0 (fun _ => inc δ)) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 := by
      obtain ⟨C1, hC1pos, hC1⟩ := (hd_iter_O 2).exists_pos
      obtain ⟨C2, hC2pos, hC2⟩ := hinc_O1.exists_pos
      refine IsBigO.of_bound (C1 * C2 ^ 2) ?_
      filter_upwards [hC1.bound, hC2.bound] with δ b1 b2
      have hsub : iteratedFDeriv ℝ 2 K (p0 δ) (fun _ => inc δ) -
          iteratedFDeriv ℝ 2 K 0 (fun _ => inc δ) =
          (iteratedFDeriv ℝ 2 K (p0 δ) - iteratedFDeriv ℝ 2 K 0) (fun _ => inc δ) := rfl
      rw [hsub]
      have hml := (iteratedFDeriv ℝ 2 K (p0 δ) - iteratedFDeriv ℝ 2 K 0).le_opNorm (fun _ => inc δ)
      simp only [Finset.prod_const, Finset.card_fin] at hml
      calc ‖(iteratedFDeriv ℝ 2 K (p0 δ) - iteratedFDeriv ℝ 2 K 0) (fun _ => inc δ)‖
          ≤ ‖iteratedFDeriv ℝ 2 K (p0 δ) - iteratedFDeriv ℝ 2 K 0‖ * ‖inc δ‖ ^ 2 := hml
        _ ≤ (C1 * ‖δ ^ 2‖) * (C2 * ‖δ‖) ^ 2 := mul_le_mul b1
            (pow_le_pow_left₀ (norm_nonneg _) b2 2) (by positivity) (by positivity)
        _ = C1 * C2 ^ 2 * ‖δ ^ 4‖ := by simp only [norm_pow]; ring
    have hexp : ∀ δ : ℝ, iteratedFDeriv ℝ 2 K 0 (fun _ => inc δ) -
        (δ ^ 2 • second K 0 v1 v1 + δ ^ 3 • (second K 0 v1 v2 + second K 0 v2 v1)) =
        δ ^ 4 • second K 0 v2 v2 := by
      intro δ
      have hfun : (fun _ : Fin 2 => inc δ) = ![inc δ, inc δ] := by
        funext i; fin_cases i <;> rfl
      rw [hfun, hif2]
      simp only [inc, map_add, map_smul, add_apply, smul_apply, smul_add, smul_smul]
      rw [show δ * δ = δ ^ 2 by ring, show δ * δ ^ 2 = δ ^ 3 by ring,
          show δ ^ 2 * δ = δ ^ 3 by ring, show δ ^ 2 * δ ^ 2 = δ ^ 4 by ring]
      abel
    have hrest : (fun δ : ℝ => δ ^ 4 • second K 0 v2 v2) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 :=
      IsBigO.of_bound ‖second K 0 v2 v2‖ (Eventually.of_forall fun δ => by
        rw [norm_smul, mul_comm])
    have htot : (fun δ : ℝ => iteratedFDeriv ℝ 2 K (p0 δ) (fun _ => inc δ) -
        (δ ^ 2 • second K 0 v1 v1 + δ ^ 3 • (second K 0 v1 v2 + second K 0 v2 v1))) =O[𝓝 (0 : ℝ)] fun δ => δ ^ 4 :=
      (hdiff.add (hrest.congr (fun δ => (hexp δ).symm) (fun _ => rfl))).congr (fun δ => by abel) (fun _ => rfl)
    refine (htot.const_smul_left (1 / 2 : ℝ)).congr (fun δ => ?_) (fun _ => rfl)
    rw [Pi.smul_apply, smul_sub, smul_add, smul_smul, smul_smul]
    congr 2 <;> congr 1 <;> ring
  have ht3_O : (fun δ : ℝ => (1 / 6 : ℝ) • iteratedFDeriv ℝ 3 K (p0 δ) (fun _ => inc δ) -
      (δ ^ 3 / 6) • thirdDiff K 0 v1 v1 v1) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 := by
    have hdiff : (fun δ : ℝ => iteratedFDeriv ℝ 3 K (p0 δ) (fun _ => inc δ) -
        iteratedFDeriv ℝ 3 K 0 (fun _ => inc δ)) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 := by
      obtain ⟨C1, hC1pos, hC1⟩ := (hd_iter_O 3).exists_pos
      obtain ⟨C2, hC2pos, hC2⟩ := hinc_O1.exists_pos
      refine IsBigO.of_bound (C1 * C2 ^ 3) ?_
      filter_upwards [hC1.bound, hC2.bound, Metric.ball_mem_nhds (0 : ℝ) one_pos] with δ b1 b2 hδ1
      have hsub : iteratedFDeriv ℝ 3 K (p0 δ) (fun _ => inc δ) -
          iteratedFDeriv ℝ 3 K 0 (fun _ => inc δ) =
          (iteratedFDeriv ℝ 3 K (p0 δ) - iteratedFDeriv ℝ 3 K 0) (fun _ => inc δ) := rfl
      rw [hsub]
      have hnorm1 : ‖δ‖ ≤ 1 := by
        have := Metric.mem_ball.mp hδ1; rw [dist_zero_right] at this; exact this.le
      have h54 : ‖δ‖ ^ 5 ≤ ‖δ‖ ^ 4 := pow_le_pow_of_le_one (norm_nonneg δ) hnorm1 (by omega)
      have hml := (iteratedFDeriv ℝ 3 K (p0 δ) - iteratedFDeriv ℝ 3 K 0).le_opNorm (fun _ => inc δ)
      simp only [Finset.prod_const, Finset.card_fin] at hml
      calc ‖(iteratedFDeriv ℝ 3 K (p0 δ) - iteratedFDeriv ℝ 3 K 0) (fun _ => inc δ)‖
          ≤ ‖iteratedFDeriv ℝ 3 K (p0 δ) - iteratedFDeriv ℝ 3 K 0‖ * ‖inc δ‖ ^ 3 := hml
        _ ≤ (C1 * ‖δ ^ 2‖) * (C2 * ‖δ‖) ^ 3 := mul_le_mul b1
            (pow_le_pow_left₀ (norm_nonneg _) b2 3) (by positivity) (by positivity)
        _ = C1 * C2 ^ 3 * ‖δ‖ ^ 5 := by simp only [norm_pow]; ring
        _ ≤ C1 * C2 ^ 3 * ‖δ‖ ^ 4 := mul_le_mul_of_nonneg_left h54 (by positivity)
        _ = C1 * C2 ^ 3 * ‖δ ^ 4‖ := by simp only [norm_pow]
    have hexp : ∀ δ : ℝ, iteratedFDeriv ℝ 3 K 0 (fun _ => inc δ) -
        δ ^ 3 • thirdDiff K 0 v1 v1 v1 =
        δ ^ 4 • (thirdDiff K 0 v1 v1 v2 + thirdDiff K 0 v1 v2 v1 + thirdDiff K 0 v2 v1 v1) +
        δ ^ 5 • (thirdDiff K 0 v1 v2 v2 + thirdDiff K 0 v2 v1 v2 + thirdDiff K 0 v2 v2 v1) +
        δ ^ 6 • thirdDiff K 0 v2 v2 v2 := by
      intro δ
      have hfun : (fun _ : Fin 3 => inc δ) = ![inc δ, inc δ, inc δ] := by
        funext i; fin_cases i <;> rfl
      rw [hfun, hif3]
      simp only [inc, map_add, map_smul, add_apply, smul_apply, smul_add, smul_smul]
      rw [show δ * (δ * δ) = δ ^ 3 by ring, show δ * (δ * δ ^ 2) = δ ^ 4 by ring,
          show δ * (δ ^ 2 * δ) = δ ^ 4 by ring, show δ ^ 2 * (δ * δ) = δ ^ 4 by ring,
          show δ * (δ ^ 2 * δ ^ 2) = δ ^ 5 by ring, show δ ^ 2 * (δ * δ ^ 2) = δ ^ 5 by ring,
          show δ ^ 2 * (δ ^ 2 * δ) = δ ^ 5 by ring, show δ ^ 2 * (δ ^ 2 * δ ^ 2) = δ ^ 6 by ring]
      abel
    have hrest : (fun δ : ℝ => iteratedFDeriv ℝ 3 K 0 (fun _ => inc δ) -
        δ ^ 3 • thirdDiff K 0 v1 v1 v1) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 := by
      have ha4 : (fun δ : ℝ => δ ^ 4 • (thirdDiff K 0 v1 v1 v2 + thirdDiff K 0 v1 v2 v1 +
          thirdDiff K 0 v2 v1 v1)) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 :=
        IsBigO.of_bound _ (Eventually.of_forall fun δ => by rw [norm_smul, mul_comm])
      have ha5 : (fun δ : ℝ => δ ^ 5 • (thirdDiff K 0 v1 v2 v2 + thirdDiff K 0 v2 v1 v2 +
          thirdDiff K 0 v2 v2 v1)) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 :=
        (IsBigO.of_bound _ (Eventually.of_forall fun δ => by rw [norm_smul, mul_comm])).trans
          (isBigO_pow_of_ge (by omega))
      have ha6 : (fun δ : ℝ => δ ^ 6 • thirdDiff K 0 v2 v2 v2) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 :=
        (IsBigO.of_bound _ (Eventually.of_forall fun δ => by rw [norm_smul, mul_comm])).trans
          (isBigO_pow_of_ge (by omega))
      exact ((ha4.add ha5).add ha6).congr (fun δ => (hexp δ).symm) (fun _ => rfl)
    have htot : (fun δ : ℝ => iteratedFDeriv ℝ 3 K (p0 δ) (fun _ => inc δ) -
        δ ^ 3 • thirdDiff K 0 v1 v1 v1) =O[𝓝 (0 : ℝ)] fun δ => δ ^ 4 :=
      (hdiff.add hrest).congr (fun δ => by abel) (fun _ => rfl)
    refine (htot.const_smul_left (1 / 6 : ℝ)).congr (fun δ => ?_) (fun _ => rfl)
    rw [Pi.smul_apply, smul_sub, smul_smul]
    congr 2; ring
  have hK_O : (fun δ : ℝ => K (p0 δ + inc δ) -
      (δ • fderiv ℝ K (p0 δ) v1 + δ ^ 2 • fderiv ℝ K 0 v2 +
       (δ ^ 2 / 2) • second K 0 v1 v1 + (δ ^ 3 / 2) • (second K 0 v1 v2 + second K 0 v2 v1) +
       (δ ^ 3 / 6) • thirdDiff K 0 v1 v1 v1)) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 := by
    exact (((hrem_O.add ht1_O).add ht2_O).add ht3_O).congr (fun δ => by abel) (fun _ => rfl)
  -- Read off the three coordinates of K at 0 using Jets.lean and scaledFx_expansion
  have hK1_y : fderiv ℝ K 0 yUnit = (1, dy K, jy K) := by
    have := lay.total 0 0 1 0
    change fderiv ℝ ret.K 0 ((0, 0), 0, 1, 0) = (1, dy ret.K, jy ret.K)
    simpa using this
  have hK1_z : fderiv ℝ K 0 zUnit = (0, cf.e, cf.β) := by
    have := lay.total 0 0 0 1
    change fderiv ℝ ret.K 0 ((0, 0), 0, 0, 1) = (0, cf.e, cf.β)
    simpa using this
  have hK1_x : fderiv ℝ K 0 xUnit = (0, -cf.a, 0) := by
    have := lay.total 0 1 0 0
    change fderiv ℝ ret.K 0 ((0, 0), 1, 0, 0) = (0, -cf.a, 0)
    simpa using this
  have hK2_xx : second K 0 xUnit xUnit = (1, 2 * cf.γ + dy K, 2 * cf.η + jy K) :=
    hyp.secondXX ret
  have hnoXZ : (second K 0 xUnit zUnit).1 = 0 := lay.noXZ
  have hsym_yx : second K 0 yUnit xUnit = second K 0 xUnit yUnit := lay.symmetry yUnit xUnit
  have hsym_zx : second K 0 zUnit xUnit = second K 0 xUnit zUnit := lay.symmetry zUnit xUnit
  have hfx_O := scaledFx_expansion red hc v
  have hK1_x_p0_O : (fun δ : ℝ => fderiv ℝ K (p0 δ) xUnit - (0, -cf.a, 0)) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 2 := by
    rw [← hK1_x]
    obtain ⟨C, hC⟩ := (hd_iter_O 1).bound
    refine IsBigO.of_bound (C * ‖xUnit‖) (hC.mono fun δ hδ => ?_)
    have hml := (iteratedFDeriv ℝ 1 K (p0 δ) - iteratedFDeriv ℝ 1 K 0).le_opNorm (fun _ => xUnit)
    simp only [Finset.prod_const, Finset.card_fin, pow_one] at hml
    have hsub : fderiv ℝ K (p0 δ) xUnit - fderiv ℝ K 0 xUnit =
        (iteratedFDeriv ℝ 1 K (p0 δ) - iteratedFDeriv ℝ 1 K 0) (fun _ => xUnit) := by
      simp [iteratedFDeriv_one_apply]
    rw [hsub]
    calc ‖(iteratedFDeriv ℝ 1 K (p0 δ) - iteratedFDeriv ℝ 1 K 0) (fun _ => xUnit)‖
        ≤ ‖iteratedFDeriv ℝ 1 K (p0 δ) - iteratedFDeriv ℝ 1 K 0‖ * ‖xUnit‖ := hml
      _ ≤ (C * ‖δ ^ 2‖) * ‖xUnit‖ := mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
      _ = C * ‖xUnit‖ * ‖δ ^ 2‖ := by ring
  -- Component 1 of q δ - (u + δ • W + (δ^2/2) • (DWW + 2 N)) = O(δ^3)
  let c2 := fieldDWW cf.a u + (2 : ℝ) • fieldN K cf v u
  have hq1_O : (fun δ : ℝ => (q δ).1 - (u.1 + δ * (fieldW cf.a u).1 + (δ ^ 2 / 2) * c2.1))
      =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 3 := by
    have hK_fst_O : (fun δ : ℝ => (K (p0 δ + inc δ)).1 -
        (δ ^ 2 * (fieldW cf.a u).1 + δ ^ 3 * (c2.1 / 2))) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 := by
      have hproj : (fun δ : ℝ => (K (p0 δ + inc δ)).1 -
          (δ * (fderiv ℝ K (p0 δ) v1).1 + δ ^ 2 * (fderiv ℝ K 0 v2).1 +
           (δ ^ 2 / 2) * (second K 0 v1 v1).1 +
           (δ ^ 3 / 2) * ((second K 0 v1 v2).1 + (second K 0 v2 v1).1) +
           (δ ^ 3 / 6) * (thirdDiff K 0 v1 v1 v1).1)) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 := by
        obtain ⟨C, hC⟩ := hK_O.bound
        exact IsBigO.of_bound C (hC.mono fun δ hδ =>
          (le_max_left _ _).trans hδ)
      have hfx_term : (fun δ : ℝ => δ * (fderiv ℝ K (p0 δ) v1).1 -
          δ ^ 3 * (R * (cf.rho * v - dy K - cf.a))) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 4 := by
        have h2 := ((hfx_O.const_mul_left R).mul (isBigO_refl (fun δ : ℝ => δ) (𝓝 0))).trans
          (isBigO_pow_of_ge (k := 4) (m := 5) (by omega))
        exact h2.congr (fun δ => by
          dsimp only [K, p0, v1, xUnit]
          simp only [map_smul, Prod.smul_fst, smul_eq_mul]; ring) (fun _ => rfl)
      refine (hproj.add hfx_term).congr (fun δ => ?_) (fun _ => rfl)
      have hv2_1 : (fderiv ℝ K 0 v2).1 = Y := by
        simp [v2, map_add, map_smul, hK1_y, hK1_z]
      have hxx_1 : (second K 0 v1 v1).1 = R ^ 2 := by
        simp [v1, map_smul, hK2_xx]; ring
      have hxy_1 : (second K 0 v1 v2).1 = R * Y * (second K 0 xUnit yUnit).1 := by
        simp [v1, v2, map_add, map_smul, hnoXZ]; ring
      have hyx_1 : (second K 0 v2 v1).1 = R * Y * (second K 0 xUnit yUnit).1 := by
        simp [v1, v2, map_add, map_smul, hsym_yx, hsym_zx, hnoXZ]; ring
      have hxxx_1 : (thirdDiff K 0 v1 v1 v1).1 = R ^ 3 * (thirdDiff K 0 xUnit xUnit xUnit).1 := by
        simp [v1, map_smul]; ring
      rw [hv2_1, hxx_1, hxy_1, hyx_1, hxxx_1]
      simp only [K, fieldW, c2, fieldDWW, fieldN, R, Y, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    -- Divide by δ via smoothDiv
    have hin_sm := scaledInput_smooth red.graph.smooth red.graph.initial hc.smooth hc.initial u v
    have hin_t : Tendsto (scaledInput branch crit) (𝓝 ((u, v), 0)) (𝓝 0) := by
      simpa [scaledInput_zero red.graph.initial hc.initial] using hin_sm.atBase.continuousAt.tendsto
    have hF_sm : SmoothNear (scaledF K branch crit) ((u, v), 0) := by
      filter_upwards [hin_sm, hin_t.eventually lay.smooth] with arg hi hk
      exact (hk.comp arg hi).fst
    have hF_z : ∀ᶠ uv : Sect × ℝ in 𝓝 (u, v), scaledF K branch crit (uv, 0) = 0 :=
      Eventually.of_forall fun uv => by simp [scaledF, K, scaledInput_zero red.graph.initial hc.initial, lay.zero]
    obtain ⟨hdiv_sm, hfac, _⟩ := smoothDiv hF_sm hF_z
    have hto : Tendsto (fun δ : ℝ => ((u, v), δ)) (𝓝 0) (𝓝 ((u, v), 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have hdiv_zero : hadamardDiv (scaledF K branch crit) ((u, v), 0) = 0 := by
      have hcont : ContinuousAt (fun δ : ℝ => hadamardDiv (scaledF K branch crit) ((u, v), δ)) 0 :=
        hdiv_sm.atBase.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      have hev : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ),
          hadamardDiv (scaledF K branch crit) ((u, v), δ) =
            (K (p0 δ + inc δ)).1 / δ := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hto.eventually hfac)] with δ hne hf
        have hf' : (K (p0 δ + inc δ)).1 = δ * hadamardDiv (scaledF K branch crit) ((u, v), δ) := by
          simpa [scaledF, hin_eq, smul_eq_mul] using hf
        exact (eq_div_iff hne).mpr (by linarith)
      have hK_div0 : Tendsto (fun δ : ℝ => (K (p0 δ + inc δ)).1 / δ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        obtain ⟨C, hC⟩ := hK_fst_O.bound
        have hlin : Tendsto (fun δ : ℝ => (δ * (fieldW cf.a u).1 + δ ^ 2 * (c2.1 / 2))) (𝓝 0) (𝓝 0) := by
          simpa using (show Continuous (fun δ : ℝ => δ * (fieldW cf.a u).1 + δ ^ 2 * (c2.1 / 2)) by fun_prop).tendsto 0
        have hrem_div : Tendsto (fun δ : ℝ => ((K (p0 δ + inc δ)).1 -
            (δ ^ 2 * (fieldW cf.a u).1 + δ ^ 3 * (c2.1 / 2))) / δ) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          have htend : Tendsto (fun δ : ℝ => C * ‖δ ^ 3‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
            have hc : Continuous (fun δ : ℝ => C * ‖δ ^ 3‖) := by fun_prop
            have ht0 : Tendsto (fun δ : ℝ => C * ‖δ ^ 3‖) (𝓝 0) (𝓝 0) := by
              simpa using hc.tendsto (0 : ℝ)
            exact ht0.mono_left nhdsWithin_le_nhds
          refine squeeze_zero_norm' ?_ htend
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hC] with δ hne hbd
          rw [norm_div]
          calc ‖(K (p0 δ + inc δ)).1 - (δ ^ 2 * (fieldW cf.a u).1 + δ ^ 3 * (c2.1 / 2))‖ / ‖δ‖
              ≤ (C * ‖δ ^ 4‖) / ‖δ‖ := div_le_div_of_nonneg_right hbd (norm_nonneg _)
            _ = C * ‖δ ^ 3‖ := by
                simp only [norm_pow]; field_simp [norm_ne_zero_iff.mpr hne]
        have hsum := hrem_div.add (hlin.mono_left nhdsWithin_le_nhds)
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ hne
        field_simp [hne]; ring
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (hK_div0.congr' (hev.mono fun _ h => h.symm))
    obtain ⟨C, hC⟩ := hK_fst_O.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hto.eventually hfac, hC] with δ hf hbd
    by_cases hδ : δ = 0
    · subst hδ
      have hq0 : (q 0).1 = u.1 := by
        simpa [q, scaledQ, K] using congrArg (fun x => u.1 + x) hdiv_zero
      simp [hq0]
    · have hf' : (K (p0 δ + inc δ)).1 = δ * hadamardDiv (scaledF K branch crit) ((u, v), δ) := by
        simpa [scaledF, hin_eq, smul_eq_mul] using hf
      have hdiv_eq : hadamardDiv (scaledF K branch crit) ((u, v), δ) = (K (p0 δ + inc δ)).1 / δ :=
        (eq_div_iff hδ).mpr (by linarith)
      have hdiff_eq : (q δ).1 - (u.1 + δ * (fieldW cf.a u).1 + (δ ^ 2 / 2) * c2.1) =
          ((K (p0 δ + inc δ)).1 - (δ ^ 2 * (fieldW cf.a u).1 + δ ^ 3 * (c2.1 / 2))) / δ := by
        have hq1 : (q δ).1 = u.1 + (K (p0 δ + inc δ)).1 / δ := by
          change u.1 + hadamardDiv (scaledF K branch crit) ((u, v), δ) = _
          rw [hdiv_eq]
        rw [hq1]; field_simp [hδ]; ring
      rw [hdiff_eq, norm_div]
      calc ‖(K (p0 δ + inc δ)).1 - (δ ^ 2 * (fieldW cf.a u).1 + δ ^ 3 * (c2.1 / 2))‖ / ‖δ‖
          ≤ (C * ‖δ ^ 4‖) / ‖δ‖ := div_le_div_of_nonneg_right hbd (norm_nonneg _)
        _ = C * ‖δ ^ 3‖ := by
            simp only [norm_pow]; field_simp [norm_ne_zero_iff.mpr hδ]
  -- Component 2 of q δ - (u + δ • W + (δ^2/2) • (DWW + 2 N)) = O(δ^3)
  have hq2_O : (fun δ : ℝ => (q δ).2.1 - (u.2.1 + δ * (fieldW cf.a u).2.1 + (δ ^ 2 / 2) * c2.2.1))
      =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 3 := by
    have hproj : (fun δ : ℝ => (K (p0 δ + inc δ)).2.1 -
        (δ * (fderiv ℝ K (p0 δ) v1).2.1 + δ ^ 2 * (fderiv ℝ K 0 v2).2.1 +
         (δ ^ 2 / 2) * (second K 0 v1 v1).2.1 +
         (δ ^ 3 / 2) * ((second K 0 v1 v2).2.1 + (second K 0 v2 v1).2.1) +
         (δ ^ 3 / 6) * (thirdDiff K 0 v1 v1 v1).2.1)) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 3 := by
      refine IsBigO.trans ?_ (isBigO_pow_of_ge (k := 3) (m := 4) (by omega))
      obtain ⟨C, hC⟩ := hK_O.bound
      exact IsBigO.of_bound C (hC.mono fun δ hδ =>
        (le_max_left _ _).trans ((le_max_right _ _).trans hδ))
    have hfx_term : (fun δ : ℝ => δ * (fderiv ℝ K (p0 δ) v1).2.1 - δ * (-cf.a * R))
        =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 3 := by
      obtain ⟨C, hC⟩ := hK1_x_p0_O.bound
      refine IsBigO.of_bound (C * |R|) (hC.mono fun δ hδ => ?_)
      have h1 : (fderiv ℝ K (p0 δ) v1).2.1 - (-cf.a * R) =
          R * ((fderiv ℝ K (p0 δ) xUnit - (0, -cf.a, 0)).2.1) := by
        simp [v1, map_smul]; ring
      rw [show δ * (fderiv ℝ K (p0 δ) v1).2.1 - δ * (-cf.a * R) =
          δ * (R * ((fderiv ℝ K (p0 δ) xUnit - (0, -cf.a, 0)).2.1)) by rw [← h1]; ring]
      have hbd : ‖(fderiv ℝ K (p0 δ) xUnit - (0, -cf.a, 0)).2.1‖ ≤ C * ‖δ ^ 2‖ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hδ)
      simp only [norm_mul, Real.norm_eq_abs, norm_pow] at hbd ⊢
      calc |δ| * (|R| * |(fderiv ℝ K (p0 δ) xUnit - (0, -cf.a, 0)).2.1|)
          ≤ |δ| * (|R| * (C * |δ| ^ 2)) := by gcongr
        _ = C * |R| * |δ| ^ 3 := by ring
    have hc3_O : (fun δ : ℝ =>
        (δ ^ 3 / 2) * ((second K 0 v1 v2).2.1 + (second K 0 v2 v1).2.1) +
        (δ ^ 3 / 6) * (thirdDiff K 0 v1 v1 v1).2.1) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 3 := by
      refine IsBigO.of_bound (|((second K 0 v1 v2).2.1 + (second K 0 v2 v1).2.1) / 2 +
          (thirdDiff K 0 v1 v1 v1).2.1 / 6|) (Eventually.of_forall fun δ => ?_)
      have hfac : (δ ^ 3 / 2) * ((second K 0 v1 v2).2.1 + (second K 0 v2 v1).2.1) +
          (δ ^ 3 / 6) * (thirdDiff K 0 v1 v1 v1).2.1 =
          δ ^ 3 * (((second K 0 v1 v2).2.1 + (second K 0 v2 v1).2.1) / 2 +
          (thirdDiff K 0 v1 v1 v1).2.1 / 6) := by ring
      rw [hfac, norm_mul, mul_comm, Real.norm_eq_abs]
    refine ((hproj.add hfx_term).add hc3_O).congr (fun δ => ?_) (fun _ => rfl)
    have hv2_2 : (fderiv ℝ K 0 v2).2.1 = dy K * Y + cf.e * Z := by
      simp [v2, map_add, map_smul, hK1_y, hK1_z]; ring
    have hxx_2 : (second K 0 v1 v1).2.1 = R ^ 2 * (second K 0 xUnit xUnit).2.1 := by
      simp [v1, map_smul]; ring
    rw [hv2_2, hxx_2]
    simp only [q, scaledQ, K, hin_eq, fieldW, c2, fieldDWW, fieldN, R, Y, Z,
      Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    ring
  -- Component 3 of q δ - (u + δ • W + (δ^2/2) • (DWW + 2 N)) = O(δ^3)
  have hq3_O : (fun δ : ℝ => (q δ).2.2 - (u.2.2 + δ * (fieldW cf.a u).2.2 + (δ ^ 2 / 2) * c2.2.2))
      =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 3 := by
    have hproj : (fun δ : ℝ => (K (p0 δ + inc δ)).2.2 -
        (δ * (fderiv ℝ K (p0 δ) v1).2.2 + δ ^ 2 * (fderiv ℝ K 0 v2).2.2 +
         (δ ^ 2 / 2) * (second K 0 v1 v1).2.2 +
         (δ ^ 3 / 2) * ((second K 0 v1 v2).2.2 + (second K 0 v2 v1).2.2) +
         (δ ^ 3 / 6) * (thirdDiff K 0 v1 v1 v1).2.2)) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 3 := by
      refine IsBigO.trans ?_ (isBigO_pow_of_ge (k := 3) (m := 4) (by omega))
      obtain ⟨C, hC⟩ := hK_O.bound
      exact IsBigO.of_bound C (hC.mono fun δ hδ =>
        (le_max_right _ _).trans ((le_max_right _ _).trans hδ))
    have hfx_term : (fun δ : ℝ => δ * (fderiv ℝ K (p0 δ) v1).2.2) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 3 := by
      obtain ⟨C, hC⟩ := hK1_x_p0_O.bound
      refine IsBigO.of_bound (C * |R|) (hC.mono fun δ hδ => ?_)
      have h1 : (fderiv ℝ K (p0 δ) v1).2.2 =
          R * ((fderiv ℝ K (p0 δ) xUnit - (0, -cf.a, 0)).2.2) := by
        simp [v1, map_smul]
      rw [h1]
      have hbd : ‖(fderiv ℝ K (p0 δ) xUnit - (0, -cf.a, 0)).2.2‖ ≤ C * ‖δ ^ 2‖ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hδ)
      simp only [norm_mul, Real.norm_eq_abs, norm_pow] at hbd ⊢
      calc |δ| * (|R| * |(fderiv ℝ K (p0 δ) xUnit - (0, -cf.a, 0)).2.2|)
          ≤ |δ| * (|R| * (C * |δ| ^ 2)) := by gcongr
        _ = C * |R| * |δ| ^ 3 := by ring
    have hc3_O : (fun δ : ℝ =>
        (δ ^ 3 / 2) * ((second K 0 v1 v2).2.2 + (second K 0 v2 v1).2.2) +
        (δ ^ 3 / 6) * (thirdDiff K 0 v1 v1 v1).2.2) =O[𝓝 (0 : ℝ)] fun δ : ℝ => δ ^ 3 := by
      refine IsBigO.of_bound (|((second K 0 v1 v2).2.2 + (second K 0 v2 v1).2.2) / 2 +
          (thirdDiff K 0 v1 v1 v1).2.2 / 6|) (Eventually.of_forall fun δ => ?_)
      have hfac : (δ ^ 3 / 2) * ((second K 0 v1 v2).2.2 + (second K 0 v2 v1).2.2) +
          (δ ^ 3 / 6) * (thirdDiff K 0 v1 v1 v1).2.2 =
          δ ^ 3 * (((second K 0 v1 v2).2.2 + (second K 0 v2 v1).2.2) / 2 +
          (thirdDiff K 0 v1 v1 v1).2.2 / 6) := by ring
      rw [hfac, norm_mul, mul_comm, Real.norm_eq_abs]
    refine ((hproj.add hfx_term).add hc3_O).congr (fun δ => ?_) (fun _ => rfl)
    have hv2_3 : (fderiv ℝ K 0 v2).2.2 = jy K * Y + cf.β * Z := by
      simp [v2, map_add, map_smul, hK1_y, hK1_z]; ring
    have hxx_3 : (second K 0 v1 v1).2.2 = R ^ 2 * (second K 0 xUnit xUnit).2.2 := by
      simp [v1, map_smul]; ring
    rw [hv2_3, hxx_3]
    simp only [q, scaledQ, K, hin_eq, fieldW, c2, fieldDWW, fieldN, R, Y, Z,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  have hq_sm : SmoothNear q 0 := by
    have hsm := scaledQ_smooth lay.smooth lay.zero red.graph.smooth red.graph.initial
      hc.smooth hc.initial u v
    have hto : Tendsto (fun δ : ℝ => ((u, v), δ)) (𝓝 0) (𝓝 ((u, v), 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    filter_upwards [hto.eventually hsm] with δ hδ
    exact hδ.comp δ (contDiffAt_const.prodMk contDiffAt_id)
  exact jet2_of_isBigO hq_sm (isBigO_prod_of hq1_O hq2_O hq3_O)

end ToralFSN
