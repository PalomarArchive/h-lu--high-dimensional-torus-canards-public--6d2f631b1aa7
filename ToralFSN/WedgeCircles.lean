module

public import ToralFSN.Lyapunov
public import ToralFSN.Denjoy
public import ToralFSN.GraphTransform
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bifurcating invariant circles on the nondegenerate wedge (`L ≠ 0` specialization of Prop. 6.2 & §6.3)

Constructs the family of `C²` invariant circles on the section throughout the
nondegenerate wedge (`a > 0, L ≠ 0`) using the graph-transform component lemmas
of Lemma 6.1 (`BoxMap.fixedGraph_invariant`, `fixedGraph_contDiff`,
`box_orbit_unique`, `normal_hyperbolicity`), proves shrinking to `u_*`, normal
hyperbolicity matching the signs of `(L, β)`, continuous dependence of the
rotation number, the twist expansion (6.10), and existence of rational (periodic)
and irrational (Denjoy-dense) rotation numbers arbitrarily close to `μ_*(ε)`.
Does not cover the degenerate `L = 0, τ ≠ 0` thin wedge of (6.3).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Asymptotics Real
open scoped ContDiff ComplexConjugate

namespace ToralFSN

/-! ### Section 1: Smooth squashing cutoff, angle near `1`, and scaling bounds -/

/-- Smooth 1D squashing function: identity on `[-3/2, 3/2]` and bounded by `2` everywhere. -/
def squash1D (t : ℝ) : ℝ := t * Real.smoothTransition ((4 - t ^ 2) / (7 / 4))

/-- Smooth 2D squashing map on `Normal`: identity on `‖u‖ ≤ 3/2` and `‖squash2D u‖ ≤ 2`. -/
def squash2D (u : Normal) : Normal := (squash1D u.1, squash1D u.2)

theorem squash1D_contDiff : ContDiff ℝ ∞ squash1D := by
  unfold squash1D
  have hpoly : ContDiff ℝ ∞ (fun t : ℝ => (4 - t ^ 2) / (7 / 4)) :=
    (contDiff_const.sub (contDiff_id.pow 2)).div_const _
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp hpoly)

theorem squash2D_contDiff : ContDiff ℝ ∞ squash2D :=
  (squash1D_contDiff.comp contDiff_fst).prodMk (squash1D_contDiff.comp contDiff_snd)

theorem squash1D_eq_self {t : ℝ} (ht : |t| ≤ 3 / 2) : squash1D t = t := by
  have hsq : t ^ 2 ≤ 9 / 4 := by
    have := sq_le_sq' (by linarith [(abs_le.mp ht).1]) (abs_le.mp ht).2; linarith
  have hge : 1 ≤ (4 - t ^ 2) / (7 / 4) := by linarith
  simp [squash1D, Real.smoothTransition.one_of_one_le hge]

theorem squash2D_eq_self {u : Normal} (hu : ‖u‖ ≤ 3 / 2) : squash2D u = u := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hu
  exact Prod.ext (squash1D_eq_self (le_trans (le_max_left _ _) hu))
    (squash1D_eq_self (le_trans (le_max_right _ _) hu))

theorem squash1D_abs_le (t : ℝ) : |squash1D t| ≤ 2 := by
  by_cases h : |t| ≤ 2
  · rw [squash1D, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc |t| * Real.smoothTransition ((4 - t ^ 2) / (7 / 4))
        ≤ 2 * 1 := mul_le_mul h (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) (by norm_num)
      _ = 2 := mul_one 2
  · push Not at h
    have hsq : 4 ≤ t ^ 2 := by
      have := sq_le_sq' (by linarith [h.le, abs_nonneg t]) h.le
      rw [sq_abs] at this; linarith
    have hle : (4 - t ^ 2) / (7 / 4) ≤ 0 := by linarith
    simp [squash1D, Real.smoothTransition.zero_of_nonpos hle]

theorem squash2D_norm_le (u : Normal) : ‖squash2D u‖ ≤ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (squash1D_abs_le u.1) (squash1D_abs_le u.2)

theorem squash2D_eventuallyEq_id {u : Normal} (hu : ‖u‖ ≤ 1) :
    squash2D =ᶠ[𝓝 u] id := by
  have hmem : u ∈ Metric.ball (0 : Normal) (3 / 2) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with v hv
  exact squash2D_eq_self (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hv))

/-- Smooth angle function near `1 ∈ ℂ`: `arg z = arctan (z.im / z.re)` on `0 < z.re`. -/
def angNearOne (z : ℂ) : ℝ := Real.arctan (z.im / z.re)

theorem angNearOne_one : angNearOne 1 = 0 := by
  simp [angNearOne]

theorem angNearOne_contDiffAt {z : ℂ} (hz : 0 < z.re) : ContDiffAt ℝ ∞ angNearOne z :=
  contDiff_arctan.contDiffAt.comp z
    ((Complex.imCLM.contDiff.contDiffAt).div (Complex.reCLM.contDiff.contDiffAt) hz.ne')

theorem angNearOne_polar {z : ℂ} (hz : 0 < z.re) :
    (‖z‖ : ℂ) * Complex.exp (Complex.I * (angNearOne z : ℂ)) = z := by
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  unfold angNearOne
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  have hnorm : ‖z‖ = z.re * √(1 + (z.im / z.re) ^ 2) := by
    have hsq : 1 + (z.im / z.re) ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.re ^ 2 := by
      field_simp [hz.ne']
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hz.le,
        mul_div_cancel₀ _ hz.ne', Complex.norm_eq_sqrt_sq_add_sq]
  have hsq_pos : 0 < √(1 + (z.im / z.re) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  apply Complex.ext
  · simp [hnorm]; field_simp [hsq_pos.ne']
  · simp [hnorm]; field_simp [hsq_pos.ne', hz.ne']

theorem angNearOne_eq_arg {z : ℂ} (hz : 0 < z.re) : angNearOne z = z.arg := by
  have hlo : -Real.pi / 2 < angNearOne z := by unfold angNearOne; linarith [Real.neg_pi_div_two_lt_arctan (z.im / z.re)]
  have hhi : angNearOne z < Real.pi / 2 := by unfold angNearOne; linarith [Real.arctan_lt_pi_div_two (z.im / z.re)]
  have hpol := angNearOne_polar hz
  have hne : z ≠ 0 := fun h0 => by simp [h0] at hz
  have h := Complex.arg_mul_cos_add_sin_mul_I (r := ‖z‖) (θ := angNearOne z)
    (norm_pos_iff.mpr hne) ⟨by linarith, by linarith [Real.pi_pos]⟩
  have heq : (‖z‖ : ℂ) * (Complex.cos (angNearOne z : ℂ) + Complex.sin (angNearOne z : ℂ) * Complex.I) = z := by
    simpa [mul_comm Complex.I, Complex.exp_mul_I] using hpol
  rw [heq] at h
  exact h.symm

theorem angNearOne_hasFDerivAt_one : HasFDerivAt angNearOne Complex.imCLM (1 : ℂ) := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hinv : HasFDerivAt (fun q : ℝ × ℝ => q.1⁻¹) (-ContinuousLinearMap.fst ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) :=
    ((hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).comp_hasFDerivAt ((1 : ℝ), (0 : ℝ)) hfst).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp)
  have hdiv : HasFDerivAt (fun q : ℝ × ℝ => q.2 / q.1) (ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) := by
    have hmul : HasFDerivAt (fun q : ℝ × ℝ => q.2 * q.1⁻¹) (ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) :=
      (hsnd.mul hinv).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
    exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun q => div_eq_mul_inv q.2 q.1)
  have harct : HasDerivAt Real.arctan 1 ((fun q : ℝ × ℝ => q.2 / q.1) ((1 : ℝ), (0 : ℝ))) := by
    simpa using Real.hasDerivAt_arctan (0 : ℝ)
  have hf : HasFDerivAt (Real.arctan ∘ fun q : ℝ × ℝ => q.2 / q.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) :=
    (harct.comp_hasFDerivAt ((1 : ℝ), (0 : ℝ)) hdiv).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp)
  have hcomp := hf.comp (1 : ℂ) (Complex.equivRealProdCLM.hasFDerivAt (x := (1 : ℂ)))
  have hfeq : (Real.arctan ∘ fun q : ℝ × ℝ => q.2 / q.1) ∘ Complex.equivRealProdCLM = angNearOne := rfl
  have hdeq : ContinuousLinearMap.snd ℝ ℝ ℝ ∘L Complex.equivRealProdCLM.toContinuousLinearMap = Complex.imCLM :=
    ContinuousLinearMap.ext fun _ => rfl
  rw [hfeq, hdeq] at hcomp
  exact hcomp

theorem angNearOne_C3_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k ≤ 3 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 4 →
      ‖iteratedFDeriv ℝ k angNearOne z‖ ≤ C := by
  have hball : IsCompact (Metric.closedBall (1 : ℂ) (1 / 4)) := isCompact_closedBall _ _
  have hre : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 4), 0 < z.re := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 : |z.re - 1| ≤ 1 / 4 := le_trans (by simpa using Complex.abs_re_le_norm (z - 1)) hz
    linarith [(abs_le.mp h1).1]
  have hcont : ∀ k : ℕ, k ≤ 3 →
      ContinuousOn (fun z => ‖iteratedFDeriv ℝ k angNearOne z‖) (Metric.closedBall (1 : ℂ) (1 / 4)) := by
    intro k hk z hz
    have hca : ContDiffAt ℝ 3 angNearOne z :=
      (angNearOne_contDiffAt (hre z hz)).of_le (by simp : (3 : ℕ∞ω) ≤ ∞)
    exact (hca.continuousAt_iteratedFDeriv (by exact_mod_cast hk)).norm.continuousWithinAt
  have hmax : ∀ k : ℕ, k ≤ 3 → ∃ Ck : ℝ, 0 ≤ Ck ∧
      ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 4), ‖iteratedFDeriv ℝ k angNearOne z‖ ≤ Ck := by
    intro k hk
    obtain ⟨z0, -, hz0⟩ := hball.exists_isMaxOn (Metric.nonempty_closedBall.mpr (by norm_num)) (hcont k hk)
    exact ⟨‖iteratedFDeriv ℝ k angNearOne z0‖, norm_nonneg _, fun z hz => hz0 hz⟩
  obtain ⟨C0, _, hC0⟩ := hmax 0 (by omega)
  obtain ⟨C1, _, hC1⟩ := hmax 1 (by omega)
  obtain ⟨C2, _, hC2⟩ := hmax 2 (by omega)
  obtain ⟨C3, _, hC3⟩ := hmax 3 (by omega)
  refine ⟨1 + max (max C0 C1) (max C2 C3), by positivity, fun k hk z hz => ?_⟩
  have hzm : z ∈ Metric.closedBall (1 : ℂ) (1 / 4) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  interval_cases k
  · exact le_trans (hC0 z hzm) (by linarith [le_max_left C0 C1, le_max_left (max C0 C1) (max C2 C3)])
  · exact le_trans (hC1 z hzm) (by linarith [le_max_right C0 C1, le_max_left (max C0 C1) (max C2 C3)])
  · exact le_trans (hC2 z hzm) (by linarith [le_max_left C2 C3, le_max_right (max C0 C1) (max C2 C3)])
  · exact le_trans (hC3 z hzm) (by linarith [le_max_right C2 C3, le_max_right (max C0 C1) (max C2 C3)])

/-- Scaling law for iterated Fréchet derivatives under scalar multiplication `x ↦ F (r • x)`. -/
theorem iteratedFDeriv_comp_smul_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {r : ℝ} (hr : 0 < r) {x : E} {k : ℕ}
    (hg : ContDiffAt ℝ k g (r • x)) :
    ‖iteratedFDeriv ℝ k (fun y => g (r • y)) x‖ ≤ r ^ k * ‖iteratedFDeriv ℝ k g (r • x)‖ := by
  let L : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ r := by
    refine ContinuousLinearMap.opNorm_le_bound _ hr.le fun v => ?_
    simp [L, norm_smul, Real.norm_of_nonneg hr.le]
  have heq : (fun y => g (r • y)) = g ∘ L := rfl
  rw [heq]
  have hnb : ∀ᶠ y in 𝓝 (r • x), ContDiffAt ℝ k g y := hg.eventually (by simp)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hnb
  have hcd_on : ContDiffOn ℝ k g (Metric.ball (r • x) ρ) := fun y hy =>
    (hball hy).contDiffWithinAt
  have hmem : L x ∈ Metric.ball (r • x) ρ := by simp [L, Metric.mem_ball, hρ]
  have hpre_open : IsOpen (L ⁻¹' Metric.ball (r • x) ρ) :=
    Metric.isOpen_ball.preimage L.continuous
  have hwin : iteratedFDeriv ℝ k (g ∘ L) x =
      (iteratedFDeriv ℝ k g (L x)).compContinuousLinearMap (fun _ => L) := by
    rw [← iteratedFDerivWithin_of_isOpen k hpre_open hmem,
        ← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hmem]
    exact L.iteratedFDerivWithin_comp_right hcd_on Metric.isOpen_ball.uniqueDiffOn
      hpre_open.uniqueDiffOn hmem le_rfl
  rw [hwin]
  calc
    ‖(iteratedFDeriv ℝ k g (L x)).compContinuousLinearMap (fun _ => L)‖
        ≤ ‖iteratedFDeriv ℝ k g (L x)‖ * ∏ _i : Fin k, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = (∏ _i : Fin k, ‖L‖) * ‖iteratedFDeriv ℝ k g (r • x)‖ := by
          rw [mul_comm]; rfl
    _ ≤ (∏ _i : Fin k, r) * ‖iteratedFDeriv ℝ k g (r • x)‖ :=
          mul_le_mul_of_nonneg_right
            (by
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact pow_le_pow_left₀ (norm_nonneg L) hL k)
            (norm_nonneg _)
    _ = r ^ k * ‖iteratedFDeriv ℝ k g (r • x)‖ := by simp

/-! ### Section 2: Squared radius `sStar`, `ZStar`, and eigenbasis `M₀` (`L ≠ 0` specialization of Prop. 6.2 Steps 1–2) -/

/-- Radius, weak coordinate, eigenvalues, and eigenbasis on the nondegenerate wedge. -/
structure WedgeBase {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) where
  δ₁ : ℝ
  c₁ : ℝ
  cLo : ℝ
  cHi : ℝ
  cZ : ℝ
  cM : ℝ
  cMinv : ℝ
  sStar : CPar → ℝ
  ZStar : CPar → ℝ
  d1 : CPar → ℝ
  d2 : CPar → ℝ
  νOf : CPar → ℝ
  M0 : CPar → Normal →L[ℝ] Normal
  M0inv : CPar → Normal →L[ℝ] Normal
  hδ₁ : 0 < δ₁
  hc₁ : 0 < c₁
  hcLo : 0 < cLo
  hcHi : 0 < cHi
  hcZ : 0 < cZ
  hcM : 0 < cM
  hcMinv : 0 < cMinv
  hs_cont : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ → ContDiffAt ℝ 6 sStar p
  hZ_cont : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ → ContDiffAt ℝ 6 ZStar p
  hM_cont : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ → ContinuousAt M0 p
  hMinv_cont : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ → ContinuousAt M0inv p
  hd1_cont : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ → ContinuousAt d1 p
  hd2_cont : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ → ContinuousAt d2 p
  hs_zero : ∀ δ : ℝ, |δ| ≤ δ₁ → sStar (0, δ) = 0
  hZ_eq : ∀ p : CPar, ZStar p = lyap.ψ (sStar p, p)
  hsolC : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ →
    lyap.nf.C1 ((sStar p, ZStar p), p) = 0
  hsolB : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ →
    lyap.nf.B1 ((sStar p, ZStar p), p) = 0
  hs_lo : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ → cf.rho * cf.cubic * p.1 < 0 →
    cLo * |p.1| ≤ sStar p
  hs_hi : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ → cf.rho * cf.cubic * p.1 < 0 →
    sStar p ≤ cHi * |p.1|
  hZ_bd : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ → cf.rho * cf.cubic * p.1 < 0 →
    |ZStar p| ≤ cZ * sStar p
  hM_bd : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ → ‖M0 p‖ ≤ cM
  hMinv_bd : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ → ‖M0inv p‖ ≤ cMinv
  hM_lr : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ →
    M0inv p ∘L M0 p = ContinuousLinearMap.id ℝ Normal ∧
    M0 p ∘L M0inv p = ContinuousLinearMap.id ℝ Normal
  hdiag : ∀ p : CPar, |p.1| ≤ c₁ → |p.2| ≤ δ₁ →
    let s := sStar p
    let z := ZStar p
    let dC_I := fderiv ℝ lyap.nf.C1 ((s, z), p) ((1, 0), 0)
    let dC_Z := fderiv ℝ lyap.nf.C1 ((s, z), p) ((0, 1), 0)
    let dB_I := fderiv ℝ lyap.nf.B1 ((s, z), p) ((1, 0), 0)
    let dB_Z := fderiv ℝ lyap.nf.B1 ((s, z), p) ((0, 1), 0)
    let lin : Normal →L[ℝ] Normal :=
      ((1 + p.2 ^ 2 * s * dC_I) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.2 ^ 2 * s * dC_Z) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((p.2 ^ 2 * dB_I) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 + p.2 ^ 2 * dB_Z) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    ∀ u : Normal, M0inv p (lin (M0 p u)) = (d1 p * u.1, d2 p * u.2)
  hν_def : ∀ p : CPar, νOf p = (|cf.cubic| / 4) * p.2 ^ 2 * sStar p
  hd_bounds : ∀ p : CPar, 0 < p.2 → p.2 ≤ δ₁ → 0 < |p.1| → |p.1| ≤ c₁ →
    cf.rho * cf.cubic * p.1 < 0 →
    0 < νOf p ∧ νOf p < 1 / 2 ∧
    1 / 2 ≤ d1 p ∧ d1 p ≤ 2 ∧
    1 / 2 ≤ d2 p ∧ d2 p ≤ 2 ∧
    (if decide (cf.cubic < 0) then d1 p ≤ 1 - νOf p else (d1 p)⁻¹ ≤ 1 - νOf p) ∧
    (if decide (cf.β < 0) then d2 p ≤ 1 - νOf p else (d2 p)⁻¹ ≤ 1 - νOf p)

private lemma lin_2x2_apply (p11 p12 p21 p22 α γ : ℝ) (u : Normal) :
    (((p11 • ContinuousLinearMap.fst ℝ ℝ ℝ + p12 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (p21 • ContinuousLinearMap.fst ℝ ℝ ℝ + p22 • ContinuousLinearMap.snd ℝ ℝ ℝ))
     (((ContinuousLinearMap.fst ℝ ℝ ℝ + α • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
       (γ • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) u)) =
    (p11 * (u.1 + α * u.2) + p12 * (γ * u.1 + u.2),
     p21 * (u.1 + α * u.2) + p22 * (γ * u.1 + u.2)) := rfl

private lemma diag_2x2 (a b c d t sgn lamS lamB : ℝ)
    (hsgn : sgn ^ 2 = 1) (hdp : 0 < (d - a) ^ 2 + 4 * b * c)
    (hlS : lamS = (a + d - sgn * √((d - a) ^ 2 + 4 * b * c)) / 2)
    (hlB : lamB = (a + d + sgn * √((d - a) ^ 2 + 4 * b * c)) / 2)
    (hla : lamB - a ≠ 0) (hdl : d - lamS ≠ 0)
    (hd : 1 - (b / (lamB - a)) * (-c / (d - lamS)) ≠ 0)
    (v : Normal) :
    let α := b / (lamB - a)
    let γ := -c / (d - lamS)
    let x := v.1 + α * v.2
    let y := γ * v.1 + v.2
    let x' := (1 + t * a) * x + (t * b) * y
    let y' := (t * c) * x + (1 + t * d) * y
    ((1 - α * γ)⁻¹ * (x' - α * y'), (1 - α * γ)⁻¹ * (-γ * x' + y')) =
    ((1 + t * lamS) * v.1, (1 + t * lamB) * v.2) := by
  dsimp only
  set α := b / (lamB - a)
  set γ := -c / (d - lamS)
  have hsq : √((d - a) ^ 2 + 4 * b * c) ^ 2 = (d - a) ^ 2 + 4 * b * c := Real.sq_sqrt hdp.le
  have hcharB : (lamB - a) * (lamB - d) = b * c := by
    have : 2 * lamB - (a + d) = sgn * √((d - a) ^ 2 + 4 * b * c) := by linarith
    have h2 : (2 * lamB - (a + d)) ^ 2 = (d - a) ^ 2 + 4 * b * c := by
      rw [this, mul_pow, hsgn, one_mul, hsq]
    linarith
  have hcharS : (lamS - a) * (lamS - d) = b * c := by
    have : 2 * lamS - (a + d) = -(sgn * √((d - a) ^ 2 + 4 * b * c)) := by linarith
    have h2 : (2 * lamS - (a + d)) ^ 2 = (d - a) ^ 2 + 4 * b * c := by
      rw [this, neg_sq, mul_pow, hsgn, one_mul, hsq]
    linarith
  have hc1a : a + b * γ = lamS := by dsimp only [γ]; field_simp [hdl]; linarith
  have hc1b : c + d * γ = lamS * γ := by dsimp only [γ]; field_simp [hdl]; ring
  have hc2a : a * α + b = lamB * α := by dsimp only [α]; field_simp [hla]; ring
  have hc2b : c * α + d = lamB := by dsimp only [α]; field_simp [hla]; linarith
  have hx' : (1 + t * a) * (v.1 + α * v.2) + t * b * (γ * v.1 + v.2) =
      (1 + t * lamS) * v.1 + α * ((1 + t * lamB) * v.2) := by
    linear_combination t * v.1 * hc1a + t * v.2 * hc2a
  have hy' : t * c * (v.1 + α * v.2) + (1 + t * d) * (γ * v.1 + v.2) =
      γ * ((1 + t * lamS) * v.1) + (1 + t * lamB) * v.2 := by
    linear_combination t * v.1 * hc1b + t * v.2 * hc2b
  rw [hx', hy']
  have hd' : 1 - γ * α ≠ 0 := by rwa [mul_comm]
  exact Prod.ext (by field_simp [hd, hd']; ring) (by field_simp [hd, hd']; ring)

private lemma wedge_eig_bounds (L β δ s lamS lamB ratio : ℝ)
    (hL : L ≠ 0) (hβ : β ≠ 0) (hδ : 0 < δ) (hs : 0 < s)
    (hrat_eq : lamS = s * ratio)
    (hrat_bd : |ratio - 2 * L| ≤ |L| / 2)
    (hlamB_bd : |lamB - β| ≤ |β| / 2)
    (hs_β : |L| * s ≤ |β| / 4)
    (hδ_b : δ ^ 2 * (|β| * 3 / 2) ≤ 1 / 4)
    (hδ_s : δ ^ 2 * (|L| * 5 / 2 * s) ≤ 1 / 4)
    (hν_lt : (|L| / 4) * δ ^ 2 * s < 1 / 2) :
    let ν := (|L| / 4) * δ ^ 2 * s
    let d1 := 1 + δ ^ 2 * lamS
    let d2 := 1 + δ ^ 2 * lamB
    0 < ν ∧ ν < 1 / 2 ∧
    1 / 2 ≤ d1 ∧ d1 ≤ 2 ∧
    1 / 2 ≤ d2 ∧ d2 ≤ 2 ∧
    (if decide (L < 0) then d1 ≤ 1 - ν else d1⁻¹ ≤ 1 - ν) ∧
    (if decide (β < 0) then d2 ≤ 1 - ν else d2⁻¹ ≤ 1 - ν) := by
  dsimp only
  have hν_pos : 0 < (|L| / 4) * δ ^ 2 * s :=
    mul_pos (mul_pos (div_pos (abs_pos.mpr hL) (by norm_num)) (sq_pos_of_pos hδ)) hs
  have hlamS_abs : |lamS| ≤ |L| * 5 / 2 * s := by
    rw [hrat_eq, abs_mul, abs_of_pos hs]
    have hrat_hi : |ratio| ≤ |L| * 5 / 2 := by
      have := abs_le.mp hrat_bd; rw [abs_le]
      rcases lt_or_gt_of_ne hL with hn | hp'
      · rw [abs_of_neg hn] at this ⊢; exact ⟨by linarith, by linarith⟩
      · rw [abs_of_pos hp'] at this ⊢; exact ⟨by linarith, by linarith⟩
    nlinarith
  have hlamB_abs : |lamB| ≤ |β| * 3 / 2 := by
    have := abs_le.mp hlamB_bd; rw [abs_le]
    rcases lt_or_gt_of_ne hβ with hn | hp'
    · rw [abs_of_neg hn] at this ⊢; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_pos hp'] at this ⊢; exact ⟨by linarith, by linarith⟩
  refine ⟨hν_pos, hν_lt,
    by nlinarith [(abs_le.mp hlamS_abs).1, sq_nonneg δ],
    by nlinarith [(abs_le.mp hlamS_abs).2, sq_nonneg δ],
    by nlinarith [(abs_le.mp hlamB_abs).1, sq_nonneg δ],
    by nlinarith [(abs_le.mp hlamB_abs).2, sq_nonneg δ], ?_, ?_⟩
  · by_cases hLn : L < 0
    · simp only [decide_eq_true hLn, ↓reduceIte]
      have hhi : ratio ≤ 3 / 2 * L := by
        have := (abs_le.mp hrat_bd).2; rw [abs_of_neg hLn] at this; linarith
      have hls : lamS ≤ 3 / 2 * L * s := by rw [hrat_eq]; nlinarith
      rw [abs_of_neg hLn]
      have hm := mul_le_mul_of_nonneg_left hls (sq_nonneg δ)
      nlinarith [mul_pos (neg_pos.mpr hLn) (mul_pos (sq_pos_of_pos hδ) hs)]
    · have hLp : 0 < L := lt_of_le_of_ne (not_lt.mp hLn) hL.symm
      simp only [decide_eq_false hLn, Bool.false_eq_true, ↓reduceIte]
      have hlo : 3 / 2 * L ≤ ratio := by
        have := (abs_le.mp hrat_bd).1; rw [abs_of_pos hLp] at this; linarith
      have hls : 3 / 2 * L * s ≤ lamS := by rw [hrat_eq]; nlinarith
      have hdp : 0 < 1 + δ ^ 2 * lamS := by nlinarith [(abs_le.mp hlamS_abs).1, sq_nonneg δ]
      rw [inv_le_iff_one_le_mul₀ hdp, abs_of_pos hLp]
      have ht : 0 < L * δ ^ 2 * s := mul_pos (mul_pos hLp (sq_pos_of_pos hδ)) hs
      have hlt2 : L * δ ^ 2 * s < 2 := by rw [abs_of_pos hLp] at hν_lt; linarith
      have hm := mul_le_mul_of_nonneg_left hls (sq_nonneg δ)
      have h1 : 1 - L / 4 * δ ^ 2 * s > 0 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hm h1.le]
  · by_cases hβn : β < 0
    · simp only [decide_eq_true hβn, ↓reduceIte]
      have hhi : lamB ≤ β / 2 := by
        have := (abs_le.mp hlamB_bd).2; rw [abs_of_neg hβn] at this; linarith
      rw [abs_of_neg hβn] at hs_β
      have hm := mul_le_mul_of_nonneg_left hhi (sq_nonneg δ)
      nlinarith [sq_nonneg δ]
    · have hβp : 0 < β := lt_of_le_of_ne (not_lt.mp hβn) hβ.symm
      simp only [decide_eq_false hβn, Bool.false_eq_true, ↓reduceIte]
      have hlo : β / 2 ≤ lamB := by
        have := (abs_le.mp hlamB_bd).1; rw [abs_of_pos hβp] at this; linarith
      have hdp : 0 < 1 + δ ^ 2 * lamB := by nlinarith [(abs_le.mp hlamB_abs).1, sq_nonneg δ]
      rw [inv_le_iff_one_le_mul₀ hdp]
      rw [abs_of_pos hβp] at hs_β
      have h1 : 0 < 1 - |L| / 4 * δ ^ 2 * s := by linarith
      have hm := mul_le_mul_of_nonneg_left hlo (sq_nonneg δ)
      have hmul : 1 + δ ^ 2 * (β / 2) ≤ 1 + δ ^ 2 * lamB := by linarith
      have hν_le : |L| / 4 * δ ^ 2 * s ≤ δ ^ 2 * (β / 16) := by nlinarith [sq_nonneg δ]
      have hβδ : δ ^ 2 * β ≤ 1 / 6 := by rw [abs_of_pos hβp] at hδ_b; linarith
      nlinarith [mul_le_mul_of_nonneg_left hmul h1.le, sq_nonneg δ]

private lemma build_sStar_aux {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (hL : cf.cubic ≠ 0) (lyap : LyapunovData hyp ret red hc) :
    ∃ sStar : CPar → ℝ,
      ZeroGraphC 6 (fun q : CPar × ℝ => lyap.Cstar (q.2, q.1)) (0, 0) sStar ∧
      (∀ᶠ p : CPar in 𝓝 0, sStar p = 0 ↔ p.1 = 0) ∧
      (∀ᶠ p : CPar in 𝓝 0, |fderiv ℝ sStar p (1, 0) - (-cf.rho / (2 * cf.cubic))| ≤
        |-cf.rho / (2 * cf.cubic)| / 2) := by
  have hrho_ne : cf.rho ≠ 0 := hyp.simple.2
  have hC0 : lyap.Cstar (0, 0) = 0 := by simpa using lyap.CstarParam.self_of_nhds
  have hC_dI : HasDerivAt (fun I : ℝ => lyap.Cstar (I, 0)) (2 * cf.cubic) 0 := lyap.CstarDeriv
  have hC_inv : (fderiv ℝ (fun q : CPar × ℝ => lyap.Cstar (q.2, q.1)) (0, 0) ∘L
      ContinuousLinearMap.inr ℝ CPar ℝ).IsInvertible := by
    refine invertible_scalar ?_
    have hcomp : HasDerivAt (fun I : ℝ => lyap.Cstar (I, 0))
        (fderiv ℝ (fun q : CPar × ℝ => lyap.Cstar (q.2, q.1)) (0, 0) (0, 1)) 0 := by
      have hcd_swap : ContDiffAt ℝ 6 (fun q : CPar × ℝ => lyap.Cstar (q.2, q.1)) (0, 0) :=
        ContDiffAt.comp (g := lyap.Cstar) (f := fun q : CPar × ℝ => (q.2, q.1)) (0, 0)
          lyap.contDiffCstar.self_of_nhds (contDiffAt_snd.prodMk contDiffAt_fst)
      have hd := (hcd_swap.differentiableAt (by norm_num)).hasFDerivAt
      exact hd.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) (0 : CPar)).prodMk (hasDerivAt_id (0 : ℝ)))
    have heq := hcomp.unique hC_dI
    change fderiv ℝ (fun q : CPar × ℝ => lyap.Cstar (q.2, q.1)) (0, 0) (0, 1) ≠ 0
    rw [heq]; exact mul_ne_zero two_ne_zero hL
  obtain ⟨sStar, hsG⟩ := implicit_near_C 6 (by norm_num)
    (by
      have ht : Tendsto (fun q : CPar × ℝ => (q.2, q.1)) (𝓝 (0, 0)) (𝓝 (0, 0)) :=
        (continuous_snd.prodMk continuous_fst).tendsto (0, 0)
      filter_upwards [ht.eventually lyap.contDiffCstar] with q hq
      exact hq.comp q (contDiffAt_snd.prodMk contDiffAt_fst))
    hC0 hC_inv
  have hs0 : ∀ᶠ p : CPar in 𝓝 0, sStar p = 0 ↔ p.1 = 0 := by
    have hp_t : Tendsto (fun p : CPar => (p, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [hp_t.eventually hsG.unique, lyap.CstarParam,
      (by
        simpa using (continuous_fst.prodMk (continuous_snd.pow 2)).tendsto (0 : CPar) :
        Tendsto (fun p : CPar => (p.1, p.2 ^ 2)) (𝓝 0) (𝓝 (0, 0))).eventually
        (lyap.smoothH.atBase.continuousAt.eventually
          (isOpen_ne.mem_nhds (by rw [lyap.HZero]; exact hrho_ne)))]
      with p huniq hcp hHne
    rw [← huniq, hcp]
    exact ⟨fun hmul => (mul_eq_zero.mp hmul).resolve_right hHne, fun hv => by simp [hv]⟩
  have hs_dv : HasDerivAt (fun v : ℝ => sStar (v, 0)) (-cf.rho / (2 * cf.cubic)) 0 := by
    have hs_diff : DifferentiableAt ℝ sStar 0 := hsG.contDiff.self_of_nhds.differentiableAt (by norm_num)
    have hvd : HasDerivAt (fun v : ℝ => sStar (v, 0)) (fderiv ℝ sStar 0 (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun v : ℝ => (v, (0 : ℝ))) 0 hs_diff.hasFDerivAt
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have hsol_v : ∀ᶠ v : ℝ in 𝓝 0, lyap.Cstar (sStar (v, 0), (v, 0)) = 0 :=
      ((continuous_id.prodMk continuous_const).tendsto 0).eventually hsG.solves
    have hC_dv : HasDerivAt (fun v : ℝ => lyap.Cstar (0, (v, 0))) cf.rho 0 := by
      have hH_d : ∀ᶠ v : ℝ in 𝓝 0, lyap.Cstar (0, (v, 0)) = v * lyap.H (v, 0) :=
        ((continuous_id.prodMk continuous_const).tendsto 0).eventually lyap.CstarParam |>.mono
          fun v hv => by simpa using hv
      have hd_H : DifferentiableAt ℝ (fun v : ℝ => lyap.H (v, 0)) 0 :=
        DifferentiableAt.comp (g := lyap.H) (f := fun v : ℝ => (v, (0 : ℝ))) 0
          (lyap.smoothH.atBase.differentiableAt (by simp))
          (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))
      have h1 : HasDerivAt (fun v : ℝ => v * lyap.H (v, 0)) (lyap.H (0, 0)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul hd_H.hasDerivAt).congr_deriv (by simp)
      exact (h1.congr_of_eventuallyEq hH_d).congr_deriv lyap.HZero
    have hcomp_d : HasDerivAt (fun v : ℝ => lyap.Cstar (sStar (v, 0), (v, 0)))
        (2 * cf.cubic * fderiv ℝ sStar 0 (1, 0) + cf.rho) 0 := by
      have hC_fd := (lyap.contDiffCstar.self_of_nhds.differentiableAt (by norm_num)).hasFDerivAt
      have hC_fd' : HasFDerivAt lyap.Cstar (fderiv ℝ lyap.Cstar (0, 0)) (sStar (0, 0), (0, 0)) := by
        rw [show sStar (0, 0) = 0 from hsG.initial]; exact hC_fd
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun v : ℝ => (sStar (v, 0), (v, (0 : ℝ)))) 0
        hC_fd' (hvd.prodMk ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
      have hsplit : (fderiv ℝ sStar 0 (1, 0), ((1 : ℝ), (0 : ℝ))) =
          fderiv ℝ sStar 0 (1, 0) • ((1 : ℝ), (0 : CPar)) + (0, (1, 0)) := by ext <;> simp
      have h1 : fderiv ℝ lyap.Cstar (0, 0) (1, 0) = 2 * cf.cubic :=
        (HasFDerivAt.comp_hasDerivAt (f := fun I : ℝ => (I, (0 : CPar))) 0 hC_fd
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : CPar)))).unique hC_dI
      have h2 : fderiv ℝ lyap.Cstar (0, 0) (0, (1, 0)) = cf.rho :=
        (HasFDerivAt.comp_hasDerivAt (f := fun v : ℝ => ((0 : ℝ), (v, (0 : ℝ)))) 0 hC_fd
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
            ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))).unique hC_dv
      rw [hsplit, map_add, map_smul, smul_eq_mul, h1, h2] at hc
      exact hc.congr_deriv (by ring)
    have hz := hcomp_d.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hsol_v)
    exact hvd.congr_deriv ((eq_div_iff (mul_ne_zero two_ne_zero hL)).mpr (by linarith))
  have hslope0_ne : -cf.rho / (2 * cf.cubic) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hrho_ne) (mul_ne_zero two_ne_zero hL)
  have hslope_at0 : fderiv ℝ sStar 0 (1, 0) = -cf.rho / (2 * cf.cubic) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun v : ℝ => (v, (0 : ℝ))) 0
      (hsG.contDiff.self_of_nhds.differentiableAt (by norm_num)).hasFDerivAt
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).unique hs_dv
  have hdv_cont : ContinuousAt (fun p : CPar => fderiv ℝ sStar p (1, 0)) 0 :=
    ((hsG.contDiff.self_of_nhds.fderiv_right (m := 5) (by norm_num)).continuousAt).clm_apply continuousAt_const
  have hdv_near : ∀ᶠ p : CPar in 𝓝 0,
      |fderiv ℝ sStar p (1, 0) - (-cf.rho / (2 * cf.cubic))| ≤ |-cf.rho / (2 * cf.cubic)| / 2 :=
    (hdv_cont.eventually (by
      change Metric.ball (-cf.rho / (2 * cf.cubic)) (|-cf.rho / (2 * cf.cubic)| / 2) ∈
        𝓝 (fderiv ℝ sStar 0 (1, 0))
      rw [hslope_at0]; exact Metric.ball_mem_nhds _ (half_pos (abs_pos.mpr hslope0_ne)))).mono
      fun _ hp => by rw [Real.dist_eq] at hp; exact hp.le
  exact ⟨sStar, hsG, hs0, hdv_near⟩

private lemma build_wedgeBase {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (ha : 0 < cf.a) (hL : cf.cubic ≠ 0) (lyap : LyapunovData hyp ret red hc) :
    Nonempty (WedgeBase lyap) := by
  have hβ_ne : cf.β ≠ 0 := fun h => hyp.simple.1 (by simp [h])
  have hrho_ne : cf.rho ≠ 0 := hyp.simple.2
  have hC_dI : HasDerivAt (fun I : ℝ => lyap.Cstar (I, 0)) (2 * cf.cubic) 0 := lyap.CstarDeriv
  obtain ⟨sStar, hsG, hs0, hdv_near⟩ := build_sStar_aux hL lyap
  let ZStar : CPar → ℝ := fun p => lyap.ψ (sStar p, p)
  let slope0 : ℝ := -cf.rho / (2 * cf.cubic)
  have hslope0_ne : slope0 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hrho_ne) (mul_ne_zero two_ne_zero hL)
  have hs0_line : ∀ᶠ p : CPar in 𝓝 0, sStar (0, p.2) = 0 :=
    ((continuous_const.prodMk continuous_snd).tendsto (0 : CPar)).eventually hs0 |>.mono fun _ h => h.mpr rfl
  have hZ_sol : ∀ᶠ p : CPar in 𝓝 0, lyap.nf.B1 ((sStar p, ZStar p), p) = 0 := by
    have ht : Tendsto (fun p : CPar => (sStar p, p)) (𝓝 0) (𝓝 (0, 0)) := by
      simpa [hsG.initial] using (hsG.contDiff.self_of_nhds.continuousAt.prodMk continuousAt_id).tendsto
    exact ht.eventually lyap.psiSolves
  have hC_sol : ∀ᶠ p : CPar in 𝓝 0, lyap.nf.C1 ((sStar p, ZStar p), p) = 0 :=
    hsG.solves.mono fun p hp => by rwa [lyap.CstarDef] at hp
  have hψ_d_bd : ∃ cZ : ℝ, 0 < cZ ∧ ∀ᶠ q : ℝ × CPar in 𝓝 (0, 0),
      ‖fderiv ℝ lyap.ψ q‖ ≤ cZ ∧ ContDiffAt ℝ 6 lyap.ψ q := by
    have hfd_cont := (lyap.contDiffPsi.self_of_nhds.fderiv_right (m := 5) (by norm_num)).continuousAt
    refine ⟨‖fderiv ℝ lyap.ψ (0, 0)‖ + 1, by positivity, ?_⟩
    filter_upwards [hfd_cont.eventually (Metric.ball_mem_nhds _ one_pos), lyap.contDiffPsi] with q hq hcd
    refine ⟨?_, hcd⟩
    rw [dist_eq_norm] at hq
    linarith [norm_sub_norm_le (fderiv ℝ lyap.ψ q) (fderiv ℝ lyap.ψ (0, 0))]
  obtain ⟨cZ, hcZ_pos, hψ_bd⟩ := hψ_d_bd
  have hB1_dZ0 : fderiv ℝ lyap.nf.B1 ((0, 0), 0) ((0, 1), 0) = cf.β := by
    have ht : Tendsto (fun Z : ℝ => (((0 : ℂ), Z), (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).tendsto 0
    have hB1_Z : ∀ᶠ Z : ℝ in 𝓝 0, lyap.nf.B1 ((0, Z), 0) = cf.β * Z := by
      filter_upwards [ht.eventually lyap.nf.avgZ] with Z hZ
      have h0 := (avgDriftZ hyp ret ha 0 Z).self_of_nhds
      simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hZ
      rw [show lyap.nf.B1 ((0, Z), 0) = lyap.nf.B1 ((0, Z), (0, 0)) from rfl, hZ, h0]
      simp [rotAvg, fromW_zero ha]
    have hd : HasDerivAt (fun Z : ℝ => lyap.nf.B1 ((0, Z), 0)) cf.β 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul cf.β).congr_of_eventuallyEq hB1_Z
    have hcd := (lyap.nf.contDiffB1.self_of_nhds.differentiableAt (by norm_num)).hasFDerivAt
    exact (hcd.comp_hasDerivAt 0 (((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)).prodMk
      (hasDerivAt_const 0 (0 : CPar)))).unique hd
  have hB1_dI0 : fderiv ℝ lyap.nf.B1 ((0, 0), 0) ((1, 0), 0) = 2 * cf.η := by
    have hψ_s0 : ∀ᶠ I : ℝ in 𝓝 0, lyap.nf.B1 ((I, lyap.ψ (I, 0)), 0) = 0 :=
      ((continuous_id.prodMk continuous_const).tendsto 0).eventually lyap.psiSolves
    have hψ0 : lyap.ψ (0, 0) = 0 := lyap.psiZero.self_of_nhds
    have hB_fd := (lyap.nf.contDiffB1.self_of_nhds.differentiableAt (by norm_num)).hasFDerivAt
    have hp : HasDerivAt (fun I : ℝ => ((I, lyap.ψ (I, 0)), (0 : CPar)))
        ((1, -2 * cf.η / cf.β), (0 : CPar)) 0 :=
      ((hasDerivAt_id 0).prodMk lyap.psiDeriv).prodMk (hasDerivAt_const 0 0)
    have hcomp : HasDerivAt (fun I : ℝ => lyap.nf.B1 ((I, lyap.ψ (I, 0)), 0))
        (fderiv ℝ lyap.nf.B1 ((0, 0), 0) ((1, -2 * cf.η / cf.β), 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun I : ℝ => ((I, lyap.ψ (I, 0)), (0 : CPar))) 0
        (by simpa [hψ0] using hB_fd) hp
    have hz := hcomp.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hψ_s0)
    have hsp : (((1 : ℝ), -2 * cf.η / cf.β), (0 : CPar)) =
        ((1, 0), 0) + (-2 * cf.η / cf.β) • ((0, 1), 0) := by ext <;> simp
    rw [hsp, map_add, map_smul, smul_eq_mul, hB1_dZ0] at hz
    field_simp [hβ_ne] at hz
    linarith
  let dC_I : CPar → ℝ := fun p => fderiv ℝ lyap.nf.C1 ((sStar p, ZStar p), p) ((1, 0), 0)
  let dC_Z : CPar → ℝ := fun p => fderiv ℝ lyap.nf.C1 ((sStar p, ZStar p), p) ((0, 1), 0)
  let dB_I : CPar → ℝ := fun p => fderiv ℝ lyap.nf.B1 ((sStar p, ZStar p), p) ((1, 0), 0)
  let dB_Z : CPar → ℝ := fun p => fderiv ℝ lyap.nf.B1 ((sStar p, ZStar p), p) ((0, 1), 0)
  let aM : CPar → ℝ := fun p => sStar p * dC_I p
  let bM : CPar → ℝ := fun p => sStar p * dC_Z p
  let cM' : CPar → ℝ := dB_I
  let dM : CPar → ℝ := dB_Z
  let discM : CPar → ℝ := fun p => (dM p - aM p) ^ 2 + 4 * bM p * cM' p
  let sgnB : ℝ := if 0 < cf.β then 1 else -1
  let lamSmall : CPar → ℝ := fun p => ((aM p + dM p) - sgnB * √(discM p)) / 2
  let lamBig : CPar → ℝ := fun p => ((aM p + dM p) + sgnB * √(discM p)) / 2
  let alphaM : CPar → ℝ := fun p => bM p / (lamBig p - aM p)
  let gammaM : CPar → ℝ := fun p => -cM' p / (dM p - lamSmall p)
  let detM : CPar → ℝ := fun p => 1 - alphaM p * gammaM p
  let M0 : CPar → Normal →L[ℝ] Normal := fun p =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ + alphaM p • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (gammaM p • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  let M0inv : CPar → Normal →L[ℝ] Normal := fun p =>
    (detM p)⁻¹ •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ - alphaM p • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
       ((-gammaM p) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))
  let d1 : CPar → ℝ := fun p => 1 + p.2 ^ 2 * lamSmall p
  let d2 : CPar → ℝ := fun p => 1 + p.2 ^ 2 * lamBig p
  let νOf : CPar → ℝ := fun p => (|cf.cubic| / 4) * p.2 ^ 2 * sStar p
  have hZ0 : ZStar 0 = 0 := by simp [ZStar, hsG.initial, lyap.psiZero.self_of_nhds]
  have hZ_cd_ev : ∀ᶠ p : CPar in 𝓝 0, ContDiffAt ℝ 6 ZStar p := by
    have ht : Tendsto (fun p : CPar => (sStar p, p)) (𝓝 0) (𝓝 (0, 0)) := by
      simpa [hsG.initial] using (hsG.contDiff.self_of_nhds.continuousAt.prodMk continuousAt_id).tendsto
    filter_upwards [hsG.contDiff, ht.eventually lyap.contDiffPsi] with p hsp hψp
    exact ContDiffAt.comp (g := lyap.ψ) (f := fun x : CPar => (sStar x, x)) p hψp (hsp.prodMk contDiffAt_id)
  have hsZ_t : Tendsto (fun p : CPar => ((sStar p, ZStar p), p)) (𝓝 0) (𝓝 ((0, 0), 0)) := by
    have h1 := (hsG.contDiff.self_of_nhds.continuousAt.prodMk hZ_cd_ev.self_of_nhds.continuousAt).prodMk
      continuousAt_id
    simpa [hsG.initial, hZ0] using h1.tendsto
  have hC1_cd : ContDiffAt ℝ 6 lyap.nf.C1 ((0, 0), 0) := lyap.nf.contDiffC1.self_of_nhds
  have hB1_cd : ContDiffAt ℝ 6 lyap.nf.B1 ((0, 0), 0) := lyap.nf.contDiffB1.self_of_nhds
  have hdCI_c : ContinuousAt dC_I 0 := by
    have h1 : ContinuousAt (fun p : CPar => fderiv ℝ lyap.nf.C1 ((sStar p, ZStar p), p)) 0 := by
      change Tendsto _ (𝓝 0) (𝓝 (fderiv ℝ lyap.nf.C1 ((sStar 0, ZStar 0), 0)))
      rw [hsG.initial, hZ0]
      exact (hC1_cd.fderiv_right (m := 5) (by norm_num)).continuousAt.tendsto.comp hsZ_t
    exact h1.clm_apply continuousAt_const
  have hdCZ_c : ContinuousAt dC_Z 0 := by
    have h1 : ContinuousAt (fun p : CPar => fderiv ℝ lyap.nf.C1 ((sStar p, ZStar p), p)) 0 := by
      change Tendsto _ (𝓝 0) (𝓝 (fderiv ℝ lyap.nf.C1 ((sStar 0, ZStar 0), 0)))
      rw [hsG.initial, hZ0]
      exact (hC1_cd.fderiv_right (m := 5) (by norm_num)).continuousAt.tendsto.comp hsZ_t
    exact h1.clm_apply continuousAt_const
  have hdBI_c : ContinuousAt dB_I 0 := by
    have h1 : ContinuousAt (fun p : CPar => fderiv ℝ lyap.nf.B1 ((sStar p, ZStar p), p)) 0 := by
      change Tendsto _ (𝓝 0) (𝓝 (fderiv ℝ lyap.nf.B1 ((sStar 0, ZStar 0), 0)))
      rw [hsG.initial, hZ0]
      exact (hB1_cd.fderiv_right (m := 5) (by norm_num)).continuousAt.tendsto.comp hsZ_t
    exact h1.clm_apply continuousAt_const
  have hdBZ_c : ContinuousAt dB_Z 0 := by
    have h1 : ContinuousAt (fun p : CPar => fderiv ℝ lyap.nf.B1 ((sStar p, ZStar p), p)) 0 := by
      change Tendsto _ (𝓝 0) (𝓝 (fderiv ℝ lyap.nf.B1 ((sStar 0, ZStar 0), 0)))
      rw [hsG.initial, hZ0]
      exact (hB1_cd.fderiv_right (m := 5) (by norm_num)).continuousAt.tendsto.comp hsZ_t
    exact h1.clm_apply continuousAt_const
  have hs_c : ContinuousAt sStar 0 := hsG.contDiff.self_of_nhds.continuousAt
  have haM_c : ContinuousAt aM 0 := hs_c.mul hdCI_c
  have hbM_c : ContinuousAt bM 0 := hs_c.mul hdCZ_c
  have hdisc_c : ContinuousAt discM 0 :=
    ((hdBZ_c.sub haM_c).pow 2).add ((continuousAt_const.mul hbM_c).mul hdBI_c)
  have hdBZ0 : dB_Z 0 = cf.β := by
    dsimp only [dB_Z]; rw [hsG.initial, hZ0, hB1_dZ0]
  have hdisc0 : discM 0 = cf.β ^ 2 := by
    simp only [discM, aM, bM, dM, hsG.initial, zero_mul, sub_zero, mul_zero, add_zero, hdBZ0]
  have hsgn_mul : sgnB * |cf.β| = cf.β := by
    unfold sgnB; split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hβ_ne), neg_neg]
  have hlamB0 : lamBig 0 = cf.β := by
    simp only [lamBig, aM, dM, hsG.initial, zero_mul, zero_add, hdisc0,
      Real.sqrt_sq_eq_abs, hdBZ0, hsgn_mul]; ring
  have hlamS0 : lamSmall 0 = 0 := by
    simp only [lamSmall, aM, dM, hsG.initial, zero_mul, zero_add, hdisc0,
      Real.sqrt_sq_eq_abs, hdBZ0, hsgn_mul]; ring
  have hlamB_c : ContinuousAt lamBig 0 :=
    ((haM_c.add hdBZ_c).add (continuousAt_const.mul hdisc_c.sqrt)).div_const 2
  have hlamS_c : ContinuousAt lamSmall 0 :=
    ((haM_c.add hdBZ_c).sub (continuousAt_const.mul hdisc_c.sqrt)).div_const 2
  have halpha_c : ContinuousAt alphaM 0 :=
    hbM_c.div (hlamB_c.sub haM_c) (by simp [hlamB0, aM, hsG.initial, hβ_ne])
  have hgamma_c : ContinuousAt gammaM 0 :=
    hdBI_c.neg.div (hdBZ_c.sub hlamS_c) (by change dB_Z 0 - lamSmall 0 ≠ 0; rw [hdBZ0, hlamS0, sub_zero]; exact hβ_ne)
  have hdet_c : ContinuousAt detM 0 := continuousAt_const.sub (halpha_c.mul hgamma_c)
  have halpha0 : alphaM 0 = 0 := by simp [alphaM, bM, hsG.initial]
  have hdet0 : detM 0 = 1 := by simp [detM, halpha0]
  have hCstar_dI0 : dC_I 0 + dC_Z 0 * (-2 * cf.η / cf.β) = 2 * cf.cubic := by
    have hC_fd := (hC1_cd.differentiableAt (by norm_num)).hasFDerivAt
    have hψ0 : lyap.ψ (0, 0) = 0 := lyap.psiZero.self_of_nhds
    have hp : HasDerivAt (fun I : ℝ => ((I, lyap.ψ (I, 0)), (0 : CPar)))
        ((1, -2 * cf.η / cf.β), (0 : CPar)) 0 :=
      ((hasDerivAt_id 0).prodMk lyap.psiDeriv).prodMk (hasDerivAt_const 0 0)
    have hc : HasDerivAt (fun I : ℝ => lyap.Cstar (I, 0))
        (fderiv ℝ lyap.nf.C1 ((0, 0), 0) ((1, -2 * cf.η / cf.β), 0)) 0 := by
      have heq : (fun I : ℝ => lyap.Cstar (I, 0)) =
          fun I => lyap.nf.C1 ((I, lyap.ψ (I, 0)), 0) := funext fun I => lyap.CstarDef (I, 0)
      rw [heq]
      exact HasFDerivAt.comp_hasDerivAt (f := fun I : ℝ => ((I, lyap.ψ (I, 0)), (0 : CPar))) 0
        (by simpa [hψ0] using hC_fd) hp
    have heq := hc.unique hC_dI
    have hsp : (((1 : ℝ), -2 * cf.η / cf.β), (0 : CPar)) =
        ((1, 0), 0) + (-2 * cf.η / cf.β) • ((0, 1), 0) := by ext <;> simp
    rw [hsp, map_add, map_smul, smul_eq_mul] at heq
    dsimp only [dC_I, dC_Z]; rw [hsG.initial, hZ0]; linarith
  let ratioL : CPar → ℝ := fun p => (dC_I p * dB_Z p - dC_Z p * dB_I p) / lamBig p
  have hratioL0 : ratioL 0 = 2 * cf.cubic := by
    dsimp only [ratioL]
    have h2 : dB_I 0 = 2 * cf.η := by dsimp only [dB_I]; rw [hsG.initial, hZ0, hB1_dI0]
    rw [hdBZ0, h2, hlamB0]
    have : dC_I 0 * cf.β - dC_Z 0 * (2 * cf.η) =
        cf.β * (dC_I 0 + dC_Z 0 * (-2 * cf.η / cf.β)) := by field_simp [hβ_ne]; ring
    rw [this, hCstar_dI0]; field_simp [hβ_ne]
  have hratioL_c : ContinuousAt ratioL 0 :=
    ((hdCI_c.mul hdBZ_c).sub (hdCZ_c.mul hdBI_c)).div hlamB_c (by rw [hlamB0]; exact hβ_ne)
  have hprod_cont : Continuous (fun q : (Normal →L[ℝ] ℝ) × (Normal →L[ℝ] ℝ) => q.1.prod q.2) :=
    (ContinuousLinearMap.prodₗᵢ (E := Normal) (F := ℝ) (G := ℝ) ℝ).continuous
  have hM0_c : ContinuousAt M0 0 := by
    have hf1 : ContinuousAt (fun p : CPar =>
        ContinuousLinearMap.fst ℝ ℝ ℝ + alphaM p • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
      continuousAt_const.add (halpha_c.smul continuousAt_const)
    have hf2 : ContinuousAt (fun p : CPar =>
        gammaM p • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
      (hgamma_c.smul continuousAt_const).add continuousAt_const
    exact hprod_cont.continuousAt.comp (hf1.prodMk hf2)
  have hM0inv_c : ContinuousAt M0inv 0 := by
    have hf1 : ContinuousAt (fun p : CPar =>
        ContinuousLinearMap.fst ℝ ℝ ℝ - alphaM p • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
      continuousAt_const.sub (halpha_c.smul continuousAt_const)
    have hf2 : ContinuousAt (fun p : CPar =>
        (-gammaM p) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
      (hgamma_c.neg.smul continuousAt_const).add continuousAt_const
    exact (hdet_c.inv₀ (by rw [hdet0]; exact one_ne_zero)).smul
      (hprod_cont.continuousAt.comp (hf1.prodMk hf2))
  have hcd_ev : ∀ᶠ p : CPar in 𝓝 0,
      ContDiffAt ℝ 6 sStar p ∧ ContDiffAt ℝ 6 ZStar p ∧
      ContDiffAt ℝ 6 lyap.nf.C1 ((sStar p, ZStar p), p) ∧
      ContDiffAt ℝ 6 lyap.nf.B1 ((sStar p, ZStar p), p) ∧
      sStar (0, p.2) = 0 ∧
      lyap.nf.C1 ((sStar p, ZStar p), p) = 0 ∧
      lyap.nf.B1 ((sStar p, ZStar p), p) = 0 ∧
      lyap.ψ (0, p) = 0 := by
    filter_upwards [hsG.contDiff, hZ_cd_ev,
      hsZ_t.eventually lyap.nf.contDiffC1,
      hsZ_t.eventually lyap.nf.contDiffB1,
      hs0_line, hC_sol, hZ_sol, lyap.psiZero]
      with p h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have halg_ev : ∀ᶠ p : CPar in 𝓝 0,
      0 < discM p ∧ lamBig p ≠ 0 ∧ lamBig p - aM p ≠ 0 ∧
      dM p - lamSmall p ≠ 0 ∧ detM p ≠ 0 := by
    have hla0 : lamBig 0 - aM 0 ≠ 0 := by
      dsimp only [aM]; rw [hlamB0, hsG.initial, zero_mul, sub_zero]; exact hβ_ne
    have hdl0 : dM 0 - lamSmall 0 ≠ 0 := by
      change dB_Z 0 - lamSmall 0 ≠ 0; rw [hdBZ0, hlamS0, sub_zero]; exact hβ_ne
    filter_upwards [
      hdisc_c.eventually (lt_mem_nhds (by rw [hdisc0]; exact sq_pos_of_ne_zero hβ_ne)),
      hlamB_c.eventually (isOpen_ne.mem_nhds (by rw [hlamB0]; exact hβ_ne)),
      (hlamB_c.sub haM_c).eventually (isOpen_ne.mem_nhds hla0),
      (hdBZ_c.sub hlamS_c).eventually (isOpen_ne.mem_nhds hdl0),
      hdet_c.eventually (isOpen_ne.mem_nhds (by rw [hdet0]; exact one_ne_zero))]
      with p h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hbd_ev : ∀ᶠ p : CPar in 𝓝 0,
      |fderiv ℝ sStar p (1, 0) - slope0| ≤ |slope0| / 2 ∧
      |ratioL p - 2 * cf.cubic| ≤ |cf.cubic| / 2 ∧
      |lamBig p - cf.β| ≤ |cf.β| / 2 ∧
      ‖M0 p‖ ≤ ‖M0 0‖ + 1 ∧ ‖M0inv p‖ ≤ ‖M0inv 0‖ + 1 ∧
      |cf.cubic| * |sStar p| ≤ |cf.β| / 4 ∧
      p.2 ^ 2 * (|cf.β| * 3 / 2) ≤ 1 / 4 ∧
      (p.2 ^ 2 * (|cf.cubic| * 5 / 2 * |sStar p|) ≤ 1 / 4 ∧
       (|cf.cubic| / 4) * p.2 ^ 2 * |sStar p| < 1 / 2) := by
    have hs_s_ev : ∀ᶠ p : CPar in 𝓝 0, |cf.cubic| * |sStar p| ≤ |cf.β| / 4 := by
      filter_upwards [hs_c.eventually (by
        rw [hsG.initial]; exact Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < |cf.β| / (4 * |cf.cubic|)))]
        with p hp
      rw [Real.dist_eq, sub_zero] at hp
      have := (lt_div_iff₀' (by positivity : (0 : ℝ) < 4 * |cf.cubic|)).mp hp; linarith
    have hδ_b_ev : ∀ᶠ p : CPar in 𝓝 0, p.2 ^ 2 * |cf.β| ≤ 1 / 6 := by
      filter_upwards [(continuous_snd.tendsto (0 : CPar)).eventually (Metric.ball_mem_nhds (0 : ℝ)
        (by positivity : 0 < √(1 / (6 * |cf.β|))))] with p hp
      rw [Real.dist_eq, sub_zero] at hp
      have hsq : p.2 ^ 2 < 1 / (6 * |cf.β|) := by
        rw [← sq_abs p.2]
        have hsr := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / (6 * |cf.β|))
        nlinarith [abs_nonneg p.2, Real.sqrt_nonneg (1 / (6 * |cf.β|)), hp, hsr]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * |cf.β|)).mp hsq; linarith
    have hrat_ev : ∀ᶠ p : CPar in 𝓝 0, |ratioL p - 2 * cf.cubic| ≤ |cf.cubic| / 2 :=
      (hratioL_c.eventually (by rw [hratioL0]; exact Metric.ball_mem_nhds _ (half_pos (abs_pos.mpr hL)))).mono
        fun _ h => by rw [Real.dist_eq] at h; exact h.le
    have hlamBb_ev : ∀ᶠ p : CPar in 𝓝 0, |lamBig p - cf.β| ≤ |cf.β| / 2 :=
      (hlamB_c.eventually (by rw [hlamB0]; exact Metric.ball_mem_nhds _ (half_pos (abs_pos.mpr hβ_ne)))).mono
        fun _ h => by rw [Real.dist_eq] at h; exact h.le
    have hM_ev : ∀ᶠ p : CPar in 𝓝 0, ‖M0 p‖ ≤ ‖M0 0‖ + 1 :=
      (hM0_c.eventually (Metric.ball_mem_nhds _ one_pos)).mono
        fun p h => by rw [dist_eq_norm] at h; linarith [norm_sub_norm_le (M0 p) (M0 0)]
    have hMi_ev : ∀ᶠ p : CPar in 𝓝 0, ‖M0inv p‖ ≤ ‖M0inv 0‖ + 1 :=
      (hM0inv_c.eventually (Metric.ball_mem_nhds _ one_pos)).mono
        fun p h => by rw [dist_eq_norm] at h; linarith [norm_sub_norm_le (M0inv p) (M0inv 0)]
    filter_upwards [hdv_near, hrat_ev, hlamBb_ev, hM_ev, hMi_ev, hs_s_ev, hδ_b_ev]
      with p hdv hrat hlb hM hMi h1 h2
    have h3 : p.2 ^ 2 * (|cf.cubic| * 5 / 2 * |sStar p|) ≤ 1 / 4 := by
      have : |cf.cubic| * 5 / 2 * |sStar p| ≤ (5 / 8) * |cf.β| := by linarith
      calc p.2 ^ 2 * (|cf.cubic| * 5 / 2 * |sStar p|)
          ≤ p.2 ^ 2 * ((5 / 8) * |cf.β|) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = (5 / 8) * (p.2 ^ 2 * |cf.β|) := by ring
        _ ≤ 1 / 4 := by linarith
    have h4 : (|cf.cubic| / 4) * p.2 ^ 2 * |sStar p| < 1 / 2 := by
      have : |cf.cubic| * |sStar p| ≤ |cf.β| := by linarith [abs_nonneg cf.β]
      calc (|cf.cubic| / 4) * p.2 ^ 2 * |sStar p|
          = (1 / 4) * (p.2 ^ 2 * (|cf.cubic| * |sStar p|)) := by ring
        _ ≤ (1 / 4) * (p.2 ^ 2 * |cf.β|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (sq_nonneg _)) (by norm_num)
        _ < 1 / 2 := by linarith
    exact ⟨hdv, hrat, hlb, hM, hMi, h1, by linarith, h3, h4⟩
  obtain ⟨rψ, hrψ_pos, hrψ⟩ := Metric.eventually_nhds_iff.mp hψ_bd
  obtain ⟨r_cd, hr_cd_pos, hr_cd⟩ := Metric.eventually_nhds_iff.mp hcd_ev
  obtain ⟨r_alg, hr_alg_pos, hr_alg⟩ := Metric.eventually_nhds_iff.mp halg_ev
  obtain ⟨r_bd, hr_bd_pos, hr_bd⟩ := Metric.eventually_nhds_iff.mp hbd_ev
  obtain ⟨r1, hr1_pos, hr1⟩ := Metric.eventually_nhds_iff.mp
    (hs_c.eventually (by rw [hsG.initial]; exact Metric.ball_mem_nhds (0 : ℝ) hrψ_pos)
      |>.mono fun p hp => by simpa [Real.dist_eq] using hp)
  let r := min (min r_cd r_alg) (min r_bd (min r1 rψ)) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : ∀ p : CPar, |p.1| ≤ r → |p.2| ≤ r →
      dist p 0 < r_cd ∧ dist p 0 < r_alg ∧ dist p 0 < r_bd ∧ dist p 0 < r1 ∧ dist p 0 < rψ := by
    intro p h1 h2
    have hn : dist p 0 ≤ r := by
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le h1 h2
    have hlt : r < min (min r_cd r_alg) (min r_bd (min r1 rψ)) := half_lt_self (by positivity)
    exact ⟨lt_of_le_of_lt hn (lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_left _ _))),
      lt_of_le_of_lt hn (lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_right _ _))),
      lt_of_le_of_lt hn (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))),
      lt_of_le_of_lt hn (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))),
      lt_of_le_of_lt hn (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))⟩
  have hs_mvt : ∀ p : CPar, |p.1| ≤ r → |p.2| ≤ r → cf.rho * cf.cubic * p.1 < 0 →
      |slope0| / 2 * |p.1| ≤ sStar p ∧ sStar p ≤ 3 * |slope0| / 2 * |p.1| := by
    intro p h1 h2 hsign
    have hs_eq0 := (hr_cd (hr_lt p h1 h2).1).2.2.2.2.1
    have hprod_pos : 0 < slope0 * p.1 := by
      have : slope0 * p.1 = -(cf.rho * cf.cubic * p.1) / (2 * cf.cubic ^ 2) := by
        dsimp only [slope0]; field_simp [hL]
      rw [this]; exact div_pos (neg_pos.mpr hsign) (by positivity)
    have hsp_eq : slope0 * p.1 = |slope0| * |p.1| := by rw [← abs_mul, abs_of_pos hprod_pos]
    have hne : p.1 ≠ 0 := fun h0 => by simp [h0] at hsign
    have hdiff_s : ∀ t ∈ uIcc (0 : ℝ) p.1,
        HasDerivAt (fun x : ℝ => sStar (x, p.2)) (fderiv ℝ sStar (t, p.2) (1, 0)) t := by
      intro t ht
      have htb : |t| ≤ r := by
        rw [mem_uIcc] at ht
        rcases ht with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
        · rw [abs_of_nonneg ha']; exact le_trans hb' (by rwa [abs_of_nonneg (ha'.trans hb')] at h1)
        · rw [abs_of_nonpos hb']; linarith [abs_of_nonpos (ha'.trans hb') ▸ h1]
      have hd := ((hr_cd (hr_lt (t, p.2) htb h2).1).1.differentiableAt (by norm_num)).hasFDerivAt
      exact hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p.2))
    have hmv : ∃ t ∈ uIcc (0 : ℝ) p.1, sStar p = fderiv ℝ sStar (t, p.2) (1, 0) * p.1 := by
      rcases lt_or_gt_of_ne hne with hn | hp'
      · obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => sStar (x, p.2))
          (fun x => fderiv ℝ sStar (x, p.2) (1, 0)) hn
          (fun t ht => (hdiff_s t (by rw [uIcc_of_ge hn.le]; exact ht)).continuousAt.continuousWithinAt)
          (fun t ht => hdiff_s t (by rw [uIcc_of_ge hn.le]; exact Ioo_subset_Icc_self ht))
        refine ⟨t, by rw [uIcc_of_ge hn.le]; exact Ioo_subset_Icc_self ht, ?_⟩
        rw [hs_eq0, zero_sub] at hslope
        linarith [(eq_div_iff (by linarith : 0 - p.1 ≠ 0)).mp hslope]
      · obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => sStar (x, p.2))
          (fun x => fderiv ℝ sStar (x, p.2) (1, 0)) hp'
          (fun t ht => (hdiff_s t (by rw [uIcc_of_le hp'.le]; exact ht)).continuousAt.continuousWithinAt)
          (fun t ht => hdiff_s t (by rw [uIcc_of_le hp'.le]; exact Ioo_subset_Icc_self ht))
        refine ⟨t, by rw [uIcc_of_le hp'.le]; exact Ioo_subset_Icc_self ht, ?_⟩
        rw [hs_eq0, sub_zero] at hslope
        linarith [(eq_div_iff (by linarith : p.1 - 0 ≠ 0)).mp hslope]
    obtain ⟨t, ht, hst⟩ := hmv
    have htb : |t| ≤ r := by
      rw [mem_uIcc] at ht
      rcases ht with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · rw [abs_of_nonneg ha']; exact le_trans hb' (by rwa [abs_of_nonneg (ha'.trans hb')] at h1)
      · rw [abs_of_nonpos hb']; linarith [abs_of_nonpos (ha'.trans hb') ▸ h1]
    have hbd := (hr_bd (hr_lt (t, p.2) htb h2).2.2.1).1
    have herr : |sStar p - slope0 * p.1| ≤ (|slope0| / 2) * |p.1| := by
      rw [hst, show fderiv ℝ sStar (t, p.2) (1, 0) * p.1 - slope0 * p.1 =
          (fderiv ℝ sStar (t, p.2) (1, 0) - slope0) * p.1 by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    exact ⟨by linarith [(abs_le.mp herr).1], by linarith [(abs_le.mp herr).2]⟩
  have hM0_cont_ball : ∀ p : CPar, |p.1| ≤ r → |p.2| ≤ r →
      ContinuousAt M0 p ∧ ContinuousAt M0inv p ∧ ContinuousAt d1 p ∧ ContinuousAt d2 p := by
    intro p h1 h2
    have hcd := hr_cd (hr_lt p h1 h2).1
    have hal := hr_alg (hr_lt p h1 h2).2.1
    have hsp_c := hcd.1.continuousAt
    have hZp_c := hcd.2.1.continuousAt
    have htp : ContinuousAt (fun q : CPar => ((sStar q, ZStar q), q)) p :=
      (hsp_c.prodMk hZp_c).prodMk continuousAt_id
    have hCI := (ContinuousAt.comp (g := fderiv ℝ lyap.nf.C1) (f := fun q : CPar => ((sStar q, ZStar q), q))
      (hcd.2.2.1.fderiv_right (m := 5) (by norm_num)).continuousAt htp).clm_apply
      (continuousAt_const (y := (((1 : ℝ), (0 : ℝ)), (0 : CPar))))
    have hCZ := (ContinuousAt.comp (g := fderiv ℝ lyap.nf.C1) (f := fun q : CPar => ((sStar q, ZStar q), q))
      (hcd.2.2.1.fderiv_right (m := 5) (by norm_num)).continuousAt htp).clm_apply
      (continuousAt_const (y := (((0 : ℝ), (1 : ℝ)), (0 : CPar))))
    have hBI := (ContinuousAt.comp (g := fderiv ℝ lyap.nf.B1) (f := fun q : CPar => ((sStar q, ZStar q), q))
      (hcd.2.2.2.1.fderiv_right (m := 5) (by norm_num)).continuousAt htp).clm_apply
      (continuousAt_const (y := (((1 : ℝ), (0 : ℝ)), (0 : CPar))))
    have hBZ := (ContinuousAt.comp (g := fderiv ℝ lyap.nf.B1) (f := fun q : CPar => ((sStar q, ZStar q), q))
      (hcd.2.2.2.1.fderiv_right (m := 5) (by norm_num)).continuousAt htp).clm_apply
      (continuousAt_const (y := (((0 : ℝ), (1 : ℝ)), (0 : CPar))))
    have ha' := hsp_c.mul hCI; have hb' := hsp_c.mul hCZ
    have hd' := ((hBZ.sub ha').pow 2).add (((continuousAt_const (y := (4 : ℝ))).mul hb').mul hBI)
    have hlB' := ((ha'.add hBZ).add ((continuousAt_const (y := sgnB)).mul hd'.sqrt)).div_const 2
    have hlS' := ((ha'.add hBZ).sub ((continuousAt_const (y := sgnB)).mul hd'.sqrt)).div_const 2
    have hα' := hb'.div (hlB'.sub ha') hal.2.2.1
    have hγ' := hBI.neg.div (hBZ.sub hlS') hal.2.2.2.1
    have hdet' := (continuousAt_const (y := (1 : ℝ))).sub (hα'.mul hγ')
    have hf1 := (continuousAt_const (y := ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (hα'.smul (continuousAt_const (y := ContinuousLinearMap.snd ℝ ℝ ℝ)))
    have hf2 := (hγ'.smul (continuousAt_const (y := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
      (continuousAt_const (y := ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hf1i := (continuousAt_const (y := ContinuousLinearMap.fst ℝ ℝ ℝ)).sub
      (hα'.smul (continuousAt_const (y := ContinuousLinearMap.snd ℝ ℝ ℝ)))
    have hf2i := (hγ'.neg.smul (continuousAt_const (y := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
      (continuousAt_const (y := ContinuousLinearMap.snd ℝ ℝ ℝ))
    exact ⟨hprod_cont.continuousAt.comp (hf1.prodMk hf2),
      (hdet'.inv₀ hal.2.2.2.2).smul (hprod_cont.continuousAt.comp (hf1i.prodMk hf2i)),
      continuousAt_const.add ((continuousAt_snd.pow 2).mul hlS'),
      continuousAt_const.add ((continuousAt_snd.pow 2).mul hlB')⟩
  refine ⟨{
    δ₁ := r, c₁ := r, cLo := |slope0| / 2, cHi := 3 * |slope0| / 2, cZ := cZ,
    cM := ‖M0 0‖ + 1, cMinv := ‖M0inv 0‖ + 1,
    sStar := sStar, ZStar := ZStar, d1 := d1, d2 := d2, νOf := νOf, M0 := M0, M0inv := M0inv,
    hδ₁ := hr_pos, hc₁ := hr_pos, hcLo := half_pos (abs_pos.mpr hslope0_ne), hcHi := by positivity,
    hcZ := hcZ_pos, hcM := by positivity, hcMinv := by positivity,
    hs_cont := fun p h1 h2 => (hr_cd (hr_lt p h1 h2).1).1,
    hZ_cont := fun p h1 h2 => (hr_cd (hr_lt p h1 h2).1).2.1,
    hM_cont := fun p h1 h2 => (hM0_cont_ball p h1 h2).1,
    hMinv_cont := fun p h1 h2 => (hM0_cont_ball p h1 h2).2.1,
    hd1_cont := fun p h1 h2 => (hM0_cont_ball p h1 h2).2.2.1,
    hd2_cont := fun p h1 h2 => (hM0_cont_ball p h1 h2).2.2.2,
    hs_zero := fun δ hδ => (hr_cd (hr_lt (0, δ) (by simp [hr_pos.le]) hδ).1).2.2.2.2.1,
    hZ_eq := fun _ => rfl,
    hsolC := fun p h1 h2 => (hr_cd (hr_lt p h1 h2).1).2.2.2.2.2.1,
    hsolB := fun p h1 h2 => (hr_cd (hr_lt p h1 h2).1).2.2.2.2.2.2.1,
    hs_lo := fun p h1 h2 hsign => (hs_mvt p h1 h2 hsign).1,
    hs_hi := fun p h1 h2 hsign => (hs_mvt p h1 h2 hsign).2,
    hZ_bd := fun p h1 h2 hsign => ?_,
    hM_bd := fun p h1 h2 => (hr_bd (hr_lt p h1 h2).2.2.1).2.2.2.1,
    hMinv_bd := fun p h1 h2 => (hr_bd (hr_lt p h1 h2).2.2.1).2.2.2.2.1,
    hM_lr := fun p h1 h2 => ?_,
    hdiag := fun p h1 h2 u => ?_,
    hν_def := fun _ => rfl,
    hd_bounds := fun p hδ0 hδ1 hv0 hv1 hsign => ?_ }⟩
  · -- `hZ_bd`
    have hb := hr_lt p h1 h2
    have hs_pos : 0 < sStar p := lt_of_lt_of_le
      (mul_pos (half_pos (abs_pos.mpr hslope0_ne)) (abs_pos.mpr fun h0 => by simp [h0] at hsign))
      (hs_mvt p h1 h2 hsign).1
    have hψ0 := (hr_cd hb.1).2.2.2.2.2.2.2
    have hsp_lt : |sStar p| < rψ := hr1 hb.2.2.2.1
    have hmem : ∀ s ∈ Icc (0 : ℝ) (sStar p), dist (s, p) (0, 0) < rψ := fun s hs => by
      change dist (s, p) (0 : ℝ × CPar) < rψ
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact max_lt (lt_of_le_of_lt hs.2 (by rwa [abs_of_pos hs_pos] at hsp_lt))
        (by simpa [dist_zero_right] using hb.2.2.2.2)
    have hmv := (convex_Icc (0 : ℝ) (sStar p)).norm_image_sub_le_of_norm_deriv_le
      (f := fun s => lyap.ψ (s, p))
      (fun s hs => (((hrψ (hmem s hs)).2.differentiableAt (by norm_num)).comp s
        (differentiableAt_id.prodMk (differentiableAt_const p))))
      (fun s hs => by
        have hd := ((hrψ (hmem s hs)).2.differentiableAt (by norm_num)).hasFDerivAt
        have hcomp : HasDerivAt (fun x : ℝ => lyap.ψ (x, p)) (fderiv ℝ lyap.ψ (s, p) (1, 0)) s :=
          HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, p)) s hd
            ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))
        rw [hcomp.deriv]
        calc ‖fderiv ℝ lyap.ψ (s, p) (1, 0)‖
            ≤ ‖fderiv ℝ lyap.ψ (s, p)‖ * ‖((1 : ℝ), (0 : CPar))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ cZ * 1 := mul_le_mul (hrψ (hmem s hs)).1 (by simp [Prod.norm_def]) (norm_nonneg _) hcZ_pos.le
          _ = cZ := mul_one cZ)
      (⟨le_rfl, hs_pos.le⟩ : (0 : ℝ) ∈ Icc 0 (sStar p))
      (⟨hs_pos.le, le_rfl⟩ : sStar p ∈ Icc 0 (sStar p))
    simpa [ZStar, hψ0, Real.norm_eq_abs, abs_of_pos hs_pos] using hmv
  · -- `hM_lr`
    have hdet_ne : 1 - alphaM p * gammaM p ≠ 0 := (hr_alg (hr_lt p h1 h2).2.1).2.2.2.2
    have hlr : ∀ (α γ : ℝ), 1 - α * γ ≠ 0 → ∀ u : Normal,
        let w : Normal := ((1 - α * γ)⁻¹ * (u.1 - α * u.2), (1 - α * γ)⁻¹ * (-γ * u.1 + u.2))
        (w.1 + α * w.2, γ * w.1 + w.2) = u ∧
        let z : Normal := (u.1 + α * u.2, γ * u.1 + u.2)
        ((1 - α * γ)⁻¹ * (z.1 - α * z.2), (1 - α * γ)⁻¹ * (-γ * z.1 + z.2)) = u := by
      intro α γ hd u
      have hd' : 1 - γ * α ≠ 0 := by rwa [mul_comm]
      exact ⟨Prod.ext (by field_simp [hd, hd']; ring) (by field_simp [hd, hd']; ring),
             Prod.ext (by field_simp [hd, hd']; ring) (by field_simp [hd, hd']; ring)⟩
    constructor
    · apply ContinuousLinearMap.ext; intro u
      change ((1 - alphaM p * gammaM p)⁻¹ * ((u.1 + alphaM p * u.2) - alphaM p * (gammaM p * u.1 + u.2)),
              (1 - alphaM p * gammaM p)⁻¹ * (-gammaM p * (u.1 + alphaM p * u.2) + (gammaM p * u.1 + u.2))) = u
      exact (hlr (alphaM p) (gammaM p) hdet_ne u).2
    · apply ContinuousLinearMap.ext; intro u
      let w : Normal := ((1 - alphaM p * gammaM p)⁻¹ * (u.1 - alphaM p * u.2),
                         (1 - alphaM p * gammaM p)⁻¹ * (-gammaM p * u.1 + u.2))
      change (w.1 + alphaM p * w.2, gammaM p * w.1 + w.2) = u
      exact (hlr (alphaM p) (gammaM p) hdet_ne u).1
  · -- `hdiag`
    have hal := hr_alg (hr_lt p h1 h2).2.1
    have hdisc_pos := hal.1
    have hlamB_a := hal.2.2.1
    have hd_lamS := hal.2.2.2.1
    have hdet_ne : 1 - alphaM p * gammaM p ≠ 0 := hal.2.2.2.2
    have hsgn_sq : sgnB ^ 2 = 1 := by unfold sgnB; split_ifs <;> norm_num
    rw [lin_2x2_apply (1 + p.2 ^ 2 * sStar p * dC_I p) (p.2 ^ 2 * sStar p * dC_Z p)
          (p.2 ^ 2 * dB_I p) (1 + p.2 ^ 2 * dB_Z p) (alphaM p) (gammaM p) u]
    have h := diag_2x2 (aM p) (bM p) (cM' p) (dM p) (p.2 ^ 2) sgnB (lamSmall p) (lamBig p)
      hsgn_sq hdisc_pos rfl rfl hlamB_a hd_lamS hdet_ne u
    have heq : (1 + p.2 ^ 2 * sStar p * dC_I p) * (u.1 + alphaM p * u.2) +
        (p.2 ^ 2 * sStar p * dC_Z p) * (gammaM p * u.1 + u.2) =
        (1 + p.2 ^ 2 * aM p) * (u.1 + alphaM p * u.2) + (p.2 ^ 2 * bM p) * (gammaM p * u.1 + u.2) ∧
        (p.2 ^ 2 * dB_I p) * (u.1 + alphaM p * u.2) +
        (1 + p.2 ^ 2 * dB_Z p) * (gammaM p * u.1 + u.2) =
        (p.2 ^ 2 * cM' p) * (u.1 + alphaM p * u.2) + (1 + p.2 ^ 2 * dM p) * (gammaM p * u.1 + u.2) :=
      ⟨by dsimp only [aM, bM]; ring, by dsimp only [cM', dM]⟩
    rw [heq.1, heq.2]
    exact h
  · -- `hd_bounds`
    have hlt' := hr_lt p hv1 (by rwa [abs_of_pos hδ0])
    have hal := hr_alg hlt'.2.1
    have hbd := hr_bd hlt'.2.2.1
    have hs_pos : 0 < sStar p := lt_of_lt_of_le
      (mul_pos (half_pos (abs_pos.mpr hslope0_ne)) hv0)
      (hs_mvt p hv1 (by rwa [abs_of_pos hδ0]) hsign).1
    have hlamS_eq : lamSmall p = sStar p * ratioL p := by
      have hsgn_sq : sgnB ^ 2 = 1 := by unfold sgnB; split_ifs <;> norm_num
      have hprod : lamSmall p * lamBig p = sStar p * (dC_I p * dB_Z p - dC_Z p * dB_I p) := by
        have hsq : √(discM p) ^ 2 = discM p := Real.sq_sqrt hal.1.le
        have hdiff : lamSmall p * lamBig p = ((aM p + dM p) ^ 2 - sgnB ^ 2 * √(discM p) ^ 2) / 4 := by
          dsimp only [lamSmall, lamBig]; ring
        rw [hdiff, hsgn_sq, one_mul, hsq]
        dsimp only [discM, aM, bM, cM', dM]; ring
      have hlamB_ne : lamBig p ≠ 0 := hal.2.1
      dsimp only [ratioL]; field_simp [hlamB_ne]; linarith
    dsimp only [d1, d2, νOf]
    have hs_β := hbd.2.2.2.2.2.1
    have hδ_b_bd := hbd.2.2.2.2.2.2.1
    have hδ_s_bd := hbd.2.2.2.2.2.2.2.1
    have hν_lt := hbd.2.2.2.2.2.2.2.2
    rw [abs_of_pos hs_pos] at hs_β hδ_s_bd hν_lt
    exact wedge_eig_bounds cf.cubic cf.β p.2 (sStar p) (lamSmall p) (lamBig p) (ratioL p)
      hL hβ_ne hδ0 hs_pos hlamS_eq hbd.2.1 hbd.2.2.1 hs_β hδ_b_bd hδ_s_bd hν_lt

/-! ### Section 3: `C³` perturbation helpers, `LocalNFBounds`, and `wedgeBoxMap` -/

/-- `iteratedFDeriv` of a function composed on the left with a translation. -/
private lemma norm_iteratedFDeriv_comp_add_left_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (c x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => g (c + y)) x‖ = ‖iteratedFDeriv ℝ k g (c + x)‖ := by
  have h : iteratedFDeriv ℝ k (fun y => g (c + y)) x = iteratedFDeriv ℝ k g (c + x) := by
    have := iteratedFDeriv_comp_add_left (𝕜 := ℝ) k c (f := g) (x := x)
    exact this
  rw [h]

/-- `iteratedFDeriv` norm bound for left-scaling `y ↦ r • f y`. -/
private lemma norm_iteratedFDeriv_const_smul_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {k : ℕ} (r : ℝ) (hf : ContDiffAt ℝ k f x) :
    ‖iteratedFDeriv ℝ k (fun y => r • f y) x‖ ≤ |r| * ‖iteratedFDeriv ℝ k f x‖ := by
  let L : F →L[ℝ] F := r • ContinuousLinearMap.id ℝ F
  have hL : ‖L‖ ≤ |r| := ContinuousLinearMap.opNorm_le_bound L (abs_nonneg r) fun v => by
    simp [L, norm_smul, Real.norm_eq_abs]
  have h := L.norm_iteratedFDeriv_comp_left hf le_rfl
  exact le_trans h (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- Triangle inequality for `iteratedFDeriv` of a sum. -/
private lemma norm_iteratedFDeriv_add_le' {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} {k : ℕ} (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ‖iteratedFDeriv ℝ k (fun y => f y + g y) x‖ ≤
      ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k g x‖ := by
  have h := iteratedFDeriv_add_apply hf hg
  have h' : iteratedFDeriv ℝ k (fun y => f y + g y) x =
      iteratedFDeriv ℝ k f x + iteratedFDeriv ℝ k g x := h
  rw [h']
  exact norm_add_le _ _

/-- `iteratedFDeriv` norm bound for a pair `y ↦ (f y, g y)` under the max norm. -/
private lemma norm_iteratedFDeriv_prod_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {x : E} {k : ℕ}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ‖iteratedFDeriv ℝ k (fun y => (f y, g y)) x‖ ≤
      max ‖iteratedFDeriv ℝ k f x‖ ‖iteratedFDeriv ℝ k g x‖ := by
  have h1 : iteratedFDeriv ℝ k (ContinuousLinearMap.inl ℝ F G ∘ f) x =
      (ContinuousLinearMap.inl ℝ F G).compContinuousMultilinearMap (iteratedFDeriv ℝ k f x) :=
    (ContinuousLinearMap.inl ℝ F G).iteratedFDeriv_comp_left hf le_rfl
  have h2 : iteratedFDeriv ℝ k (ContinuousLinearMap.inr ℝ F G ∘ g) x =
      (ContinuousLinearMap.inr ℝ F G).compContinuousMultilinearMap (iteratedFDeriv ℝ k g x) :=
    (ContinuousLinearMap.inr ℝ F G).iteratedFDeriv_comp_left hg le_rfl
  have heq : (fun y => (f y, g y)) =
      (fun y => (ContinuousLinearMap.inl ℝ F G) (f y)) +
      (fun y => (ContinuousLinearMap.inr ℝ F G) (g y)) := by
    funext y; exact Prod.ext (add_zero _).symm (zero_add _).symm
  have hadd : iteratedFDeriv ℝ k (fun y => (f y, g y)) x =
      iteratedFDeriv ℝ k (ContinuousLinearMap.inl ℝ F G ∘ f) x +
      iteratedFDeriv ℝ k (ContinuousLinearMap.inr ℝ F G ∘ g) x := by
    rw [heq]
    exact iteratedFDeriv_add_apply
      ((ContinuousLinearMap.inl ℝ F G).contDiff.contDiffAt.comp x hf)
      ((ContinuousLinearMap.inr ℝ F G).contDiff.contDiffAt.comp x hg)
  rw [hadd, h1, h2]
  refine ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left (norm_nonneg _)) fun m => ?_
  have hval : ((ContinuousLinearMap.inl ℝ F G).compContinuousMultilinearMap (iteratedFDeriv ℝ k f x) +
      (ContinuousLinearMap.inr ℝ F G).compContinuousMultilinearMap (iteratedFDeriv ℝ k g x)) m =
      (iteratedFDeriv ℝ k f x m, iteratedFDeriv ℝ k g x m) := by
    simp [ContinuousLinearMap.compContinuousMultilinearMap_coe]
  rw [hval, Prod.norm_def]
  calc max ‖iteratedFDeriv ℝ k f x m‖ ‖iteratedFDeriv ℝ k g x m‖
      ≤ max (‖iteratedFDeriv ℝ k f x‖ * ∏ i, ‖m i‖) (‖iteratedFDeriv ℝ k g x‖ * ∏ i, ‖m i‖) :=
        max_le_max (ContinuousMultilinearMap.le_opNorm _ _) (ContinuousMultilinearMap.le_opNorm _ _)
    _ = max ‖iteratedFDeriv ℝ k f x‖ ‖iteratedFDeriv ℝ k g x‖ * ∏ i, ‖m i‖ :=
        (max_mul_of_nonneg _ _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)).symm

/-- `iteratedFDeriv` norm bound for `‖iteratedFDeriv k (fun q => angNearOne (1 + f q)) x‖`. -/
private lemma angNearOne_one_add_C3_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → ℂ) (x : E) (ε D : ℝ),
      ContDiff ℝ 3 f → 0 < ε → ε ≤ 1 / 8 → 1 ≤ D →
      (∀ q, ‖f q‖ ≤ 1 / 8) →
      ‖f x‖ ≤ ε →
      (∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i f x‖ ≤ ε * D ^ i) →
      ∀ k, k ≤ 3 → ‖iteratedFDeriv ℝ k (fun q => angNearOne (1 + f q)) x‖ ≤ C * D ^ 3 * ε := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := angNearOne_C3_bound
  refine ⟨6 * C₀, by positivity, ?_⟩
  intro E _ _ f x ε D hf hε hε_le hD hfb hfx hfd k hk
  have h0_bd : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → |angNearOne (1 + z)| ≤ C₀ * ‖z‖ := by
    intro z hz
    have hmem : ∀ w ∈ Metric.closedBall (1 : ℂ) (1 / 4), 0 < w.re := fun w hw => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have h1 : |w.re - 1| ≤ 1 / 4 := le_trans (by simpa using Complex.abs_re_le_norm (w - 1)) hw
      linarith [(abs_le.mp h1).1]
    have hdiff : ∀ w ∈ Metric.closedBall (1 : ℂ) (1 / 4), DifferentiableAt ℝ angNearOne w :=
      fun w hw => (angNearOne_contDiffAt (hmem w hw)).differentiableAt (by simp)
    have hmv := (convex_closedBall (1 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_fderiv_le
      hdiff (fun w hw => by
        have := hC₀ 1 (by omega) w (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
        simpa [norm_iteratedFDeriv_one] using this)
      (Metric.mem_closedBall_self (by norm_num))
      (show 1 + z ∈ Metric.closedBall (1 : ℂ) (1 / 4) by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hz)
    simpa [angNearOne_one, Real.norm_eq_abs] using hmv
  by_cases hk0 : k = 0
  · subst hk0
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h1 := h0_bd (f x) (le_trans (hfb x) (by norm_num))
    have hD3 : 1 ≤ D ^ 3 := one_le_pow₀ hD
    calc |angNearOne (1 + f x)| ≤ C₀ * ‖f x‖ := h1
      _ ≤ C₀ * ε := mul_le_mul_of_nonneg_left hfx hC₀_pos.le
      _ ≤ 6 * C₀ * D ^ 3 * ε := by
          have h16 : C₀ * ε ≤ 6 * C₀ * ε := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hD3 (by positivity : 0 ≤ 6 * C₀ * ε)
          linarith
  · let gε : ℂ → ℝ := fun z => angNearOne (1 + ε • z)
    let fε : E → ℂ := fun q => ε⁻¹ • f q
    have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have hcomp_eq : (fun q => angNearOne (1 + f q)) = gε ∘ fε := by
      funext q
      dsimp only [gε, fε, Function.comp_apply]
      rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ hεc]
    let t : Set ℂ := Metric.ball (0 : ℂ) (1 / (4 * ε))
    have hrange : Set.range fε ⊆ t := by
      rintro _ ⟨q, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      simp only [fε, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
      calc ε⁻¹ * ‖f q‖ ≤ ε⁻¹ * (1 / 8) := mul_le_mul_of_nonneg_left (hfb q) (inv_nonneg.mpr hε.le)
        _ < 1 / (4 * ε) := by
            rw [show ε⁻¹ * (1 / 8) = 1 / (8 * ε) by field_simp [hε.ne']]
            exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hgt : ContDiffOn ℝ 3 gε t := fun z hz => by
      have hnz : ‖ε • z‖ < 1 / 4 := by
        rw [Metric.mem_ball, dist_zero_right] at hz
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        have := (lt_div_iff₀' (by positivity : (0 : ℝ) < 4 * ε)).mp hz; linarith
      have hre : 0 < (1 + ε • z).re := by
        have h1 : |(ε • z).re| < 1 / 4 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hnz
        simp only [Complex.add_re, Complex.one_re]; linarith [(abs_lt.mp h1).1]
      have hcd_ang : ContDiffAt ℝ 3 angNearOne (1 + ε • z) :=
        (angNearOne_contDiffAt hre).of_le (by simp : (3 : ℕ∞ω) ≤ ∞)
      have hlin : ContDiffAt ℝ 3 (fun w : ℂ => 1 + ε • w) z :=
        contDiffAt_const.add ((contDiffAt_const (c := ε)).smul (contDiffAt_id (x := z)))
      exact (hcd_ang.comp z hlin).contDiffWithinAt
    have hfε_cd : ContDiff ℝ 3 fε := hf.const_smul ε⁻¹
    have hC_g : ∀ i, i ≤ k → ‖iteratedFDerivWithin ℝ i gε t (fε x)‖ ≤ C₀ * ε := by
      intro i hi
      have hmem_x : fε x ∈ t := hrange ⟨x, rfl⟩
      rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hmem_x]
      have hnz : ‖f x‖ ≤ 1 / 4 := le_trans (hfb x) (by norm_num)
      have hsm : ε • fε x = f x := by
        dsimp only [fε]
        rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ hεc]
      by_cases hi0 : i = 0
      · subst hi0
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        calc |gε (fε x)| = |angNearOne (1 + f x)| := by dsimp only [gε]; rw [hsm]
          _ ≤ C₀ * ‖f x‖ := h0_bd (f x) hnz
          _ ≤ C₀ * ε := mul_le_mul_of_nonneg_left hfx hC₀_pos.le
      · have hre : 0 < (1 + f x).re := by
          have h1 : |(f x).re| ≤ 1 / 4 := le_trans (Complex.abs_re_le_norm _) hnz
          simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp h1).1]
        have hcd_ang : ContDiffAt ℝ i angNearOne (1 + f x) :=
          (angNearOne_contDiffAt hre).of_le (by simp : (i : ℕ∞ω) ≤ ∞)
        have hsc := iteratedFDeriv_comp_smul_bound (g := fun w : ℂ => angNearOne (1 + w)) hε
          (x := fε x) (k := i) (by
            rw [hsm]
            exact ContDiffAt.comp (g := angNearOne) (f := fun w : ℂ => 1 + w) (f x)
              hcd_ang (contDiffAt_const.add (contDiffAt_id (x := f x))))
        have htr := norm_iteratedFDeriv_comp_add_left_eq angNearOne (1 : ℂ) (f x) i
        have hbd_ang : ‖iteratedFDeriv ℝ i angNearOne (1 + f x)‖ ≤ C₀ :=
          hC₀ i (le_trans hi hk) (1 + f x) (by simpa using hnz)
        have hpow : ε ^ i ≤ ε := by
          have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
          calc ε ^ i ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le (by linarith) hi1
            _ = ε := pow_one ε
        calc ‖iteratedFDeriv ℝ i gε (fε x)‖
            ≤ ε ^ i * ‖iteratedFDeriv ℝ i (fun w : ℂ => angNearOne (1 + w)) (ε • fε x)‖ := hsc
          _ = ε ^ i * ‖iteratedFDeriv ℝ i angNearOne (1 + f x)‖ := by rw [hsm, htr]
          _ ≤ ε ^ i * C₀ := mul_le_mul_of_nonneg_left hbd_ang (pow_nonneg hε.le i)
          _ ≤ C₀ * ε := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hpow hC₀_pos.le
    have hD_f : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i fε x‖ ≤ D ^ i := by
      intro i hi1 hik
      have hsc := norm_iteratedFDeriv_const_smul_le (x := x) ε⁻¹
        (hf.contDiffAt.of_le (by exact_mod_cast (le_trans hik hk) : (i : ℕ∞ω) ≤ 3))
      rw [abs_of_pos (inv_pos.mpr hε)] at hsc
      calc ‖iteratedFDeriv ℝ i fε x‖
          ≤ ε⁻¹ * ‖iteratedFDeriv ℝ i f x‖ := hsc
        _ ≤ ε⁻¹ * (ε * D ^ i) := mul_le_mul_of_nonneg_left (hfd i hi1 (le_trans hik hk)) (inv_nonneg.mpr hε.le)
        _ = D ^ i := by field_simp [hε.ne']
    rw [hcomp_eq]
    have hcomp := norm_iteratedFDeriv_comp_le' hrange Metric.isOpen_ball.uniqueDiffOn
      hgt hfε_cd (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3) x hC_g hD_f
    have hfac : (k.factorial : ℝ) ≤ 6 := by
      interval_cases k <;> norm_num
    have hDk : D ^ k ≤ D ^ 3 := pow_le_pow_right₀ hD hk
    calc ‖iteratedFDeriv ℝ k (gε ∘ fε) x‖
        ≤ (k.factorial : ℝ) * (C₀ * ε) * D ^ k := hcomp
      _ ≤ 6 * (C₀ * ε) * D ^ 3 := by
          gcongr
      _ = 6 * C₀ * D ^ 3 * ε := by ring

/-- Order-2 Taylor scaling bound: if `F 0 = 0`, `fderiv ℝ F 0 = 0`, and `‖D^k F‖ ≤ M` (`k = 2, 3`)
on `closedBall 0 R`, then `u ↦ h⁻¹ • F (h • L u)` has `C³` norm `O(h)` on `‖u‖ ≤ 1`. -/
private lemma taylor_order2_scale_C3 {F : Normal → Normal} {R M h : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hh : 0 < h)
    (hF_cd : ContDiffOn ℝ 3 F (Metric.closedBall 0 R))
    (hF0 : F 0 = 0) (hDF0 : fderiv ℝ F 0 = 0)
    (hF2 : ∀ x ∈ Metric.closedBall (0 : Normal) R, ‖iteratedFDeriv ℝ 2 F x‖ ≤ M)
    (hF3 : ∀ x ∈ Metric.closedBall (0 : Normal) R, ‖iteratedFDeriv ℝ 3 F x‖ ≤ M)
    (L : Normal →L[ℝ] Normal) (hL_small : h * ‖L‖ ≤ R / 2)
    {u : Normal} (hu : ‖u‖ ≤ 1) {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun v : Normal => h⁻¹ • F (h • L v)) u‖ ≤
      M * max 1 (R / 2) * ‖L‖ ^ 2 * h := by
  have hmem_ball : ∀ y : Normal, ‖y‖ ≤ R / 2 → y ∈ Metric.ball (0 : Normal) R := fun y hy => by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hcd_open : ContDiffOn ℝ 3 F (Metric.ball (0 : Normal) R) :=
    hF_cd.mono Metric.ball_subset_closedBall
  have hDF_bd : ∀ y : Normal, ‖y‖ ≤ R / 2 → ‖fderiv ℝ F y‖ ≤ M * ‖y‖ := by
    intro y hy
    have hdiff : ∀ z ∈ Metric.closedBall (0 : Normal) (R / 2),
        DifferentiableAt ℝ (fderiv ℝ F) z := fun z hz => by
      have hm : z ∈ Metric.ball (0 : Normal) R :=
        hmem_ball z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
      exact ((hcd_open.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).fderiv_right (m := 2)
        (by norm_num)).differentiableAt (by norm_num)
    have hmv := (convex_closedBall (0 : Normal) (R / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun z hz => by
        have hzb : z ∈ Metric.closedBall (0 : Normal) R :=
          Metric.closedBall_subset_closedBall (by linarith) hz
        have h := hF2 z hzb
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
          LinearIsometryEquiv.norm_map, norm_iteratedFDeriv_one] at h
        exact h)
      (Metric.mem_closedBall_self (by positivity))
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
    simpa [hDF0] using hmv
  have hF_bd : ∀ y : Normal, ‖y‖ ≤ R / 2 → ‖F y‖ ≤ M * ‖y‖ ^ 2 := by
    intro y hy
    have hy_pos : ‖y‖ ≤ R / 2 := hy
    have hdiff : ∀ z ∈ Metric.closedBall (0 : Normal) ‖y‖, DifferentiableAt ℝ F z := fun z hz => by
      have hzn : ‖z‖ ≤ R / 2 := le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hy_pos
      exact (hcd_open.contDiffAt (Metric.isOpen_ball.mem_nhds (hmem_ball z hzn))).differentiableAt (by norm_num)
    have hmv := (convex_closedBall (0 : Normal) ‖y‖).norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun z hz => by
        have hzn : ‖z‖ ≤ ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        exact le_trans (hDF_bd z (le_trans hzn hy_pos)) (mul_le_mul_of_nonneg_left hzn hM))
      (Metric.mem_closedBall_self (norm_nonneg y))
      (by rw [Metric.mem_closedBall, dist_zero_right])
    simpa [hF0, sq, mul_assoc] using hmv
  let A : Normal →L[ℝ] Normal := h • L
  have hA_norm : ‖A‖ ≤ h * ‖L‖ := by
    refine ContinuousLinearMap.opNorm_le_bound A (by positivity) fun v => ?_
    simp only [A, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (L.le_opNorm v) hh.le
  have hAu_norm : ‖A u‖ ≤ h * ‖L‖ :=
    calc ‖A u‖ ≤ ‖A‖ * ‖u‖ := A.le_opNorm u
      _ ≤ (h * ‖L‖) * 1 := mul_le_mul hA_norm hu (norm_nonneg _) (by positivity)
      _ = h * ‖L‖ := mul_one _
  have hAu_mem : A u ∈ Metric.ball (0 : Normal) R := hmem_ball (A u) (le_trans hAu_norm hL_small)
  have hpre_open : IsOpen (A ⁻¹' Metric.ball (0 : Normal) R) :=
    Metric.isOpen_ball.preimage A.continuous
  have hcd_comp : ContDiffAt ℝ k (F ∘ A) u :=
    ((hcd_open.contDiffAt (Metric.isOpen_ball.mem_nhds hAu_mem)).of_le
      (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3)).comp u A.contDiff.contDiffAt
  have hscale := norm_iteratedFDeriv_const_smul_le h⁻¹ hcd_comp
  rw [abs_of_pos (inv_pos.mpr hh)] at hscale
  have hwin : iteratedFDeriv ℝ k (F ∘ A) u =
      (iteratedFDeriv ℝ k F (A u)).compContinuousLinearMap (fun _ => A) := by
    rw [← iteratedFDerivWithin_of_isOpen k hpre_open hAu_mem,
        ← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hAu_mem]
    exact A.iteratedFDerivWithin_comp_right (hcd_open.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3))
      Metric.isOpen_ball.uniqueDiffOn hpre_open.uniqueDiffOn hAu_mem le_rfl
  have hbound : ‖iteratedFDeriv ℝ k (F ∘ A) u‖ ≤ ‖iteratedFDeriv ℝ k F (A u)‖ * (h * ‖L‖) ^ k := by
    rw [hwin]
    calc ‖(iteratedFDeriv ℝ k F (A u)).compContinuousLinearMap (fun _ => A)‖
        ≤ ‖iteratedFDeriv ℝ k F (A u)‖ * ∏ _i : Fin k, ‖A‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ k F (A u)‖ * ‖A‖ ^ k := by simp
      _ ≤ ‖iteratedFDeriv ℝ k F (A u)‖ * (h * ‖L‖) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg A) hA_norm k) (norm_nonneg _)
  have h1m : 1 ≤ max (1 : ℝ) (R / 2) := le_max_left _ _
  have hRm : R / 2 ≤ max (1 : ℝ) (R / 2) := le_max_right _ _
  interval_cases k
  · rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    calc h⁻¹ * ‖F (A u)‖
        ≤ h⁻¹ * (M * ‖A u‖ ^ 2) := mul_le_mul_of_nonneg_left (hF_bd (A u) (le_trans hAu_norm hL_small)) (by positivity)
      _ ≤ h⁻¹ * (M * (h * ‖L‖) ^ 2) := by gcongr
      _ = M * 1 * ‖L‖ ^ 2 * h := by field_simp [hh.ne']
      _ ≤ M * max 1 (R / 2) * ‖L‖ ^ 2 * h := by gcongr
  · have h1 := hDF_bd (A u) (le_trans hAu_norm hL_small)
    calc ‖iteratedFDeriv ℝ 1 (fun v => h⁻¹ • F (h • L v)) u‖
        ≤ h⁻¹ * (‖iteratedFDeriv ℝ 1 F (A u)‖ * (h * ‖L‖) ^ 1) := le_trans hscale (by gcongr)
      _ = h⁻¹ * (‖fderiv ℝ F (A u)‖ * (h * ‖L‖)) := by rw [norm_iteratedFDeriv_one, pow_one]
      _ ≤ h⁻¹ * ((M * (h * ‖L‖)) * (h * ‖L‖)) := by
          gcongr; exact le_trans h1 (mul_le_mul_of_nonneg_left hAu_norm hM)
      _ = M * 1 * ‖L‖ ^ 2 * h := by field_simp [hh.ne']
      _ ≤ M * max 1 (R / 2) * ‖L‖ ^ 2 * h := by gcongr
  · have h2 := hF2 (A u) (Metric.ball_subset_closedBall hAu_mem)
    calc ‖iteratedFDeriv ℝ 2 (fun v => h⁻¹ • F (h • L v)) u‖
        ≤ h⁻¹ * (‖iteratedFDeriv ℝ 2 F (A u)‖ * (h * ‖L‖) ^ 2) := le_trans hscale (by gcongr)
      _ ≤ h⁻¹ * (M * (h * ‖L‖) ^ 2) := by gcongr
      _ = M * 1 * ‖L‖ ^ 2 * h := by field_simp [hh.ne']
      _ ≤ M * max 1 (R / 2) * ‖L‖ ^ 2 * h := by gcongr
  · have h3 := hF3 (A u) (Metric.ball_subset_closedBall hAu_mem)
    calc ‖iteratedFDeriv ℝ 3 (fun v => h⁻¹ • F (h • L v)) u‖
        ≤ h⁻¹ * (‖iteratedFDeriv ℝ 3 F (A u)‖ * (h * ‖L‖) ^ 3) := le_trans hscale (by gcongr)
      _ ≤ h⁻¹ * (M * (h * ‖L‖) ^ 3) := by gcongr
      _ = M * (h * ‖L‖) * ‖L‖ ^ 2 * h := by field_simp [hh.ne']
      _ ≤ M * (R / 2) * ‖L‖ ^ 2 * h := by gcongr
      _ ≤ M * max 1 (R / 2) * ‖L‖ ^ 2 * h := by gcongr

/-- Uniform `C³` bounds on compact sets for `Real.sqrt`, `(Real.sqrt ·)⁻¹`, and `(· : ℂ)⁻¹`. -/
private lemma compact_C3_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) {f : E → F}
    (hf : ∀ x ∈ K, ContDiffAt ℝ 3 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ 3, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  have hmax : ∀ k ≤ 3, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ Ck := fun k hk => by
    have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ k f x‖) K := fun x hx =>
      ((hf x hx).continuousAt_iteratedFDeriv (by exact_mod_cast hk)).norm.continuousWithinAt
    obtain ⟨x0, -, hx0⟩ := hK.exists_isMaxOn hKne hc
    exact ⟨‖iteratedFDeriv ℝ k f x0‖, norm_nonneg _, fun x hx => hx0 hx⟩
  obtain ⟨C0, _, hC0⟩ := hmax 0 (by omega)
  obtain ⟨C1, _, hC1⟩ := hmax 1 (by omega)
  obtain ⟨C2, _, hC2⟩ := hmax 2 (by omega)
  obtain ⟨C3, _, hC3⟩ := hmax 3 (by omega)
  refine ⟨1 + max (max C0 C1) (max C2 C3), by positivity, fun k hk x hx => ?_⟩
  interval_cases k
  · exact le_trans (hC0 x hx) (by linarith [le_max_left C0 C1, le_max_left (max C0 C1) (max C2 C3)])
  · exact le_trans (hC1 x hx) (by linarith [le_max_right C0 C1, le_max_left (max C0 C1) (max C2 C3)])
  · exact le_trans (hC2 x hx) (by linarith [le_max_left C2 C3, le_max_right (max C0 C1) (max C2 C3)])
  · exact le_trans (hC3 x hx) (by linarith [le_max_right C2 C3, le_max_right (max C0 C1) (max C2 C3)])

private lemma sqrt_inv_C3_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ 3, ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2),
      ‖iteratedFDeriv ℝ k Real.sqrt t‖ ≤ C ∧
      ‖iteratedFDeriv ℝ k (fun x : ℝ => (Real.sqrt x)⁻¹) t‖ ≤ C := by
  have h1 := compact_C3_bound (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2))
    (nonempty_Icc.mpr (by norm_num)) (f := Real.sqrt) fun t ht =>
      Real.contDiffAt_sqrt (by linarith [ht.1] : t ≠ 0)
  have h2 := compact_C3_bound (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2))
    (nonempty_Icc.mpr (by norm_num)) (f := fun x : ℝ => (Real.sqrt x)⁻¹) fun t ht =>
      (Real.contDiffAt_sqrt (by linarith [ht.1] : t ≠ 0)).inv
        (Real.sqrt_pos.mpr (by linarith [ht.1])).ne'
  obtain ⟨C1, hC1, h1'⟩ := h1
  obtain ⟨C2, hC2, h2'⟩ := h2
  exact ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), fun k hk t ht =>
    ⟨le_trans (h1' k hk t ht) (le_max_left _ _), le_trans (h2' k hk t ht) (le_max_right _ _)⟩⟩

private lemma inv_complex_C3_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ 3, ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2),
      ‖iteratedFDeriv ℝ k (fun w : ℂ => w⁻¹) z‖ ≤ C :=
  compact_C3_bound (isCompact_closedBall (1 : ℂ) (1 / 2))
    (Metric.nonempty_closedBall.mpr (by norm_num)) (f := fun w : ℂ => w⁻¹) fun z hz => by
      have hne : z ≠ 0 := by
        intro h0; subst h0
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        norm_num at hz
      have hcd : ContDiffAt ℂ 3 (fun w : ℂ => w⁻¹) z := contDiffAt_inv ℂ hne
      exact hcd.restrict_scalars ℝ

private lemma cexp_I_mul_C3_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ k ≤ 3, ∀ θ : ℝ,
      ‖iteratedFDeriv ℝ k (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) θ‖ ≤ C := by
  have h1 : ∀ k ≤ 3, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ k (fun τ : ℝ => Complex.exp (Complex.I * (τ : ℂ))) t‖ ≤ 1 := by
    intro k _ t
    have hnorm : ∀ τ : ℝ, ‖deriv^[k] (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ))) τ‖ = 1 := by
      have hiter : ∀ m : ℕ, ∀ τ : ℝ,
          deriv^[m] (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ))) τ =
          Complex.I ^ m * Complex.exp (Complex.I * (τ : ℂ)) := by
        intro m
        induction m with
        | zero => intro τ; simp
        | succ m ih =>
          intro τ
          rw [Function.iterate_succ_apply', show deriv^[m] (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ))) =
              fun s : ℝ => Complex.I ^ m * Complex.exp (Complex.I * (s : ℂ)) from funext ih]
          have hd : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I τ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul Complex.I
          have hexp : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
              (Complex.exp (Complex.I * (τ : ℂ)) * Complex.I) τ :=
            (Complex.hasDerivAt_exp _).comp τ hd
          rw [(hexp.const_mul (Complex.I ^ m)).deriv, pow_succ']; ring
      intro τ; rw [hiter k τ, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, hnorm t]
  exact ⟨1, one_pos, fun k hk θ => h1 k hk θ⟩

/-- Uniform local `C³`/`C⁴` bounds and identities for `NormalFormData` on a fixed ball. -/
private structure LocalNFBounds {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (nf : NormalFormData hyp ret red hc) where
  r : ℝ
  M_A : ℝ
  M_C : ℝ
  M_B : ℝ
  C_r0 : ℝ
  C_r1 : ℝ
  C_r2 : ℝ
  C_r3 : ℝ
  hr : 0 < r
  hMA : 0 < M_A
  hMC : 0 < M_C
  hMB : 0 < M_B
  hCr0 : 0 < C_r0
  hCr1 : 0 < C_r1
  hCr2 : 0 < C_r2
  hCr3 : 0 < C_r3
  hA_cd : ∀ (p : CPar), ‖p‖ ≤ r → ContDiffOn ℝ 4 (fun x => nf.A (x, p)) (Metric.closedBall 0 r)
  hC_cd : ∀ (p : CPar), ‖p‖ ≤ r → ContDiffOn ℝ 4 (fun x => nf.C1 (x, p)) (Metric.closedBall 0 r)
  hB_cd : ∀ (p : CPar), ‖p‖ ≤ r → ContDiffOn ℝ 4 (fun x => nf.B1 (x, p)) (Metric.closedBall 0 r)
  hA_tot : ∀ (p : CPar), ‖p‖ ≤ r → ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) r, ContDiffAt ℝ 4 nf.A (x, p)
  hC_tot : ∀ (p : CPar), ‖p‖ ≤ r → ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) r, ContDiffAt ℝ 4 nf.C1 (x, p)
  hB_tot : ∀ (p : CPar), ‖p‖ ≤ r → ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) r, ContDiffAt ℝ 4 nf.B1 (x, p)
  hA_bd : ∀ (p : CPar), ‖p‖ ≤ r → ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) r,
    ‖nf.A (x, p) - 1‖ ≤ 1 / 4 ∧ ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y => nf.A (y, p)) x‖ ≤ M_A
  hC_bd : ∀ (p : CPar), ‖p‖ ≤ r → ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) r,
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y => nf.C1 (y, p)) x‖ ≤ M_C
  hB_bd : ∀ (p : CPar), ‖p‖ ≤ r → ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) r,
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y => nf.B1 (y, p)) x‖ ≤ M_B
  hrem_cd : ∀ (p : CPar), ‖p‖ ≤ r → ContDiffOn ℝ 4 (fun u => nf.rem (u, p)) (Metric.closedBall 0 r)
  hrem_tot : ∀ (p : CPar), ‖p‖ ≤ r → ∀ u ∈ Metric.closedBall (0 : CState) r, ContDiffAt ℝ 4 nf.rem (u, p)
  hrem0 : ∀ (p : CPar), ‖p‖ ≤ r → ∀ u ∈ Metric.closedBall (0 : CState) r,
    ‖nf.rem (u, p)‖ ≤ C_r0 * ‖u‖ ^ 10
  hrem1 : ∀ (p : CPar), ‖p‖ ≤ r → ∀ u ∈ Metric.closedBall (0 : CState) r,
    ‖iteratedFDeriv ℝ 1 (fun v => nf.rem (v, p)) u‖ ≤ C_r1 * ‖u‖ ^ 9
  hrem2 : ∀ (p : CPar), ‖p‖ ≤ r → ∀ u ∈ Metric.closedBall (0 : CState) r,
    ‖iteratedFDeriv ℝ 2 (fun v => nf.rem (v, p)) u‖ ≤ C_r2 * ‖u‖ ^ 8
  hrem3 : ∀ (p : CPar), ‖p‖ ≤ r → ∀ u ∈ Metric.closedBall (0 : CState) r,
    ‖iteratedFDeriv ℝ 3 (fun v => nf.rem (v, p)) u‖ ≤ C_r3 * ‖u‖ ^ 7
  hform : ∀ (u : CState) (p : CPar), ‖u‖ ≤ r → ‖p‖ ≤ r →
    nf.Q (u, p) = (u.1 * nf.A ((‖u.1‖ ^ 2, u.2), p),
      u.2 + p.2 ^ 2 * nf.B1 ((‖u.1‖ ^ 2, u.2), p)) + p.2 ^ 6 • nf.rem (u, p)
  hconj : ∀ (u : CState) (p : CPar), ‖u‖ ≤ r → ‖p‖ ≤ r → p.2 ≠ 0 →
    nf.toSect (nf.Q (u, p), p) = step ret.K (scaledPar crit p.1 p.2) (nf.toSect (u, p))
  hinv : ∀ (u : CState) (p : CPar), ‖u‖ ≤ r → ‖p‖ ≤ r →
    nf.toNF (nf.fromNF (u, p), p) = u ∧ nf.fromNF (nf.toNF (u, p), p) = u
  hfix0 : ∀ p : CPar, ‖p‖ ≤ r → nf.fromNF (0, p) = 0 ∧ nf.toSect (0, p) = branch (scaledPar crit p.1 p.2)
  hspec : ∀ p : CPar, ‖p‖ ≤ r → 0 < p.2 →
    nf.A ((0, 0), p) = upper ret.K branch rate (scaledPar crit p.1 p.2)

private lemma iteratedFDeriv_slice_le {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E₁ × E₂ → F} {x : E₁} {p : E₂} {k : ℕ}
    (hg : ContDiffAt ℝ k g (x, p)) :
    ‖iteratedFDeriv ℝ k (fun y => g (y, p)) x‖ ≤ ‖iteratedFDeriv ℝ k g (x, p)‖ := by
  let L : E₁ →L[ℝ] E₁ × E₂ := ContinuousLinearMap.inl ℝ E₁ E₂
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun v => by
    simp [L, Prod.norm_def]
  have heq : (fun y => g (y, p)) = (fun q => g (q + (0, p))) ∘ L := by
    funext y; simp [L]
  have hg' : ContDiffAt ℝ k (fun q => g (q + (0, p))) (L x) := by
    have heq0 : L x + (0, p) = (x, p) := by simp [L]
    have hg0 : ContDiffAt ℝ k g (L x + (0, p)) := by rwa [heq0]
    exact hg0.comp (L x) (contDiffAt_id.add contDiffAt_const)
  rw [heq]
  have hnb : ∀ᶠ y in 𝓝 (L x), ContDiffAt ℝ k (fun q => g (q + (0, p))) y := hg'.eventually (by simp)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hnb
  have hmem : L x ∈ Metric.ball (L x) ρ := Metric.mem_ball_self hρ
  have hpre : IsOpen (L ⁻¹' Metric.ball (L x) ρ) := Metric.isOpen_ball.preimage L.continuous
  have hwin : iteratedFDeriv ℝ k ((fun q => g (q + (0, p))) ∘ L) x =
      (iteratedFDeriv ℝ k (fun q => g (q + (0, p))) (L x)).compContinuousLinearMap (fun _ => L) := by
    rw [← iteratedFDerivWithin_of_isOpen k hpre hmem,
        ← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hmem]
    exact L.iteratedFDerivWithin_comp_right (fun y hy => (hball hy).contDiffWithinAt)
      Metric.isOpen_ball.uniqueDiffOn hpre.uniqueDiffOn hmem le_rfl
  rw [hwin]
  have htr : ‖iteratedFDeriv ℝ k (fun q => g (q + (0, p))) (L x)‖ = ‖iteratedFDeriv ℝ k g (x, p)‖ := by
    have h := norm_iteratedFDeriv_comp_add_left_eq g (0, p) (L x) k
    have heq' : (fun y => g (y + (0, p))) = (fun y => g ((0, p) + y)) := funext fun y => by rw [add_comm]
    rw [heq', h]; simp [L]
  calc ‖(iteratedFDeriv ℝ k (fun q => g (q + (0, p))) (L x)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDeriv ℝ k (fun q => g (q + (0, p))) (L x)‖ * ∏ _i : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k g (x, p)‖ * ‖L‖ ^ k := by rw [htr]; simp
    _ ≤ ‖iteratedFDeriv ℝ k g (x, p)‖ * 1 ^ k := by gcongr
    _ = ‖iteratedFDeriv ℝ k g (x, p)‖ := by simp

private lemma build_localNFBounds {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (nf : NormalFormData hyp ret red hc) :
    Nonempty (LocalNFBounds nf) := by
  obtain ⟨Cr0, hCr0, hr0⟩ := nf.remBound0
  obtain ⟨Cr1, hCr1, hr1⟩ := nf.remBound1
  obtain ⟨Cr2, hCr2, hr2⟩ := nf.remBound2
  obtain ⟨Cr3, hCr3, hr3⟩ := nf.remBound3
  have hA_ev : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0),
      ContDiffAt ℝ 4 nf.A q ∧ ‖nf.A q - 1‖ ≤ 1 / 4 := by
    have hA0 : nf.A ((0, 0), 0) = 1 := nf.A_init ((0, 0), 0)
    have hc := nf.contDiffA.self_of_nhds.continuousAt
    filter_upwards [nf.contDiffA, hc.eventually (by rw [hA0]; exact Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 4))]
      with q hcd hb
    exact ⟨hcd.of_le (by norm_num), by rw [dist_eq_norm] at hb; exact hb.le⟩
  have hCB_ev : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0),
      ContDiffAt ℝ 4 nf.C1 q ∧ ContDiffAt ℝ 4 nf.B1 q := by
    filter_upwards [nf.contDiffC1, nf.contDiffB1] with q h1 h2
    exact ⟨h1.of_le (by norm_num), h2.of_le (by norm_num)⟩
  have hrem_ev : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      ContDiffAt ℝ 4 nf.rem q ∧
      ‖nf.rem q‖ ≤ Cr0 * ‖q.1‖ ^ 10 ∧
      ‖iteratedFDeriv ℝ 1 (fun v => nf.rem (v, q.2)) q.1‖ ≤ Cr1 * ‖q.1‖ ^ 9 ∧
      ‖iteratedFDeriv ℝ 2 (fun v => nf.rem (v, q.2)) q.1‖ ≤ Cr2 * ‖q.1‖ ^ 8 ∧
      ‖iteratedFDeriv ℝ 3 (fun v => nf.rem (v, q.2)) q.1‖ ≤ Cr3 * ‖q.1‖ ^ 7 := by
    filter_upwards [nf.smoothRem, hr0, hr1, hr2, hr3] with q hsm h0 h1 h2 h3
    exact ⟨(hsm.of_le (by simp : (4 : ℕ∞ω) ≤ ∞)), h0, h1, h2, h3⟩
  have hid_ev : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      nf.Q q = (q.1.1 * nf.A ((‖q.1.1‖ ^ 2, q.1.2), q.2),
        q.1.2 + q.2.2 ^ 2 * nf.B1 ((‖q.1.1‖ ^ 2, q.1.2), q.2)) + q.2.2 ^ 6 • nf.rem q ∧
      (q.2.2 ≠ 0 → nf.toSect (nf.Q q, q.2) = step ret.K (scaledPar crit q.2.1 q.2.2) (nf.toSect q)) ∧
      (nf.toNF (nf.fromNF q, q.2) = q.1 ∧ nf.fromNF (nf.toNF q, q.2) = q.1) := by
    filter_upwards [nf.nfForm, nf.toSectConj, nf.conjugacy] with q h1 h2 h3
    exact ⟨h1, h2, h3.1, h3.2.1⟩
  have hpar_ev : ∀ᶠ p : CPar in 𝓝 0,
      (nf.fromNF (0, p) = 0 ∧ nf.toSect (0, p) = branch (scaledPar crit p.1 p.2)) ∧
      (0 < p.2 → nf.A ((0, 0), p) = upper ret.K branch rate (scaledPar crit p.1 p.2)) := by
    filter_upwards [nf.fixesZero, nf.specUpper] with p h1 h2
    exact ⟨⟨h1.2.1, h1.2.2.2.2⟩, h2⟩
  obtain ⟨rA, hrA, hA⟩ := Metric.eventually_nhds_iff.mp hA_ev
  obtain ⟨rCB, hrCB, hCB⟩ := Metric.eventually_nhds_iff.mp hCB_ev
  obtain ⟨rR, hrR, hR⟩ := Metric.eventually_nhds_iff.mp hrem_ev
  obtain ⟨rI, hrI, hI⟩ := Metric.eventually_nhds_iff.mp hid_ev
  obtain ⟨rP, hrP, hP⟩ := Metric.eventually_nhds_iff.mp hpar_ev
  let r := min (min rA rCB) (min rR (min rI rP)) / 2
  have hr : 0 < r := by positivity
  have hr_lt : r < min (min rA rCB) (min rR (min rI rP)) := half_lt_self (by positivity)
  have hprodA : ∀ x : ℝ × ℝ, ∀ p : CPar, ‖x‖ ≤ r → ‖p‖ ≤ r → dist (x, p) ((0, 0), 0) < rA :=
    fun x p hx hp => lt_of_le_of_lt (by change dist (x, p) (0 : (ℝ × ℝ) × CPar) ≤ r; rw [dist_zero_right, Prod.norm_def]; exact max_le hx hp)
      (lt_of_lt_of_le hr_lt (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hprodCB : ∀ x : ℝ × ℝ, ∀ p : CPar, ‖x‖ ≤ r → ‖p‖ ≤ r → dist (x, p) ((0, 0), 0) < rCB :=
    fun x p hx hp => lt_of_le_of_lt (by change dist (x, p) (0 : (ℝ × ℝ) × CPar) ≤ r; rw [dist_zero_right, Prod.norm_def]; exact max_le hx hp)
      (lt_of_lt_of_le hr_lt (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hprodR : ∀ u : CState, ∀ p : CPar, ‖u‖ ≤ r → ‖p‖ ≤ r → dist (u, p) (0, 0) < rR :=
    fun u p hu hp => lt_of_le_of_lt (by change dist (u, p) (0 : CState × CPar) ≤ r; rw [dist_zero_right, Prod.norm_def]; exact max_le hu hp)
      (lt_of_lt_of_le hr_lt (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hprodI : ∀ u : CState, ∀ p : CPar, ‖u‖ ≤ r → ‖p‖ ≤ r → dist (u, p) (0, 0) < rI :=
    fun u p hu hp => lt_of_le_of_lt (by change dist (u, p) (0 : CState × CPar) ≤ r; rw [dist_zero_right, Prod.norm_def]; exact max_le hu hp)
      (lt_of_lt_of_le hr_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hparP : ∀ p : CPar, ‖p‖ ≤ r → dist p 0 < rP :=
    fun p hp => lt_of_le_of_lt (by rwa [dist_zero_right])
      (lt_of_lt_of_le hr_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  let K : Set ((ℝ × ℝ) × CPar) := Metric.closedBall (0 : ℝ × ℝ) r ×ˢ Metric.closedBall (0 : CPar) r
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKne : K.Nonempty := ⟨((0, 0), 0), Metric.mem_closedBall_self hr.le, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨MA, hMA, hMA_bd⟩ := compact_C3_bound hKc hKne (f := nf.A) fun q hq =>
    ((hA (hprodA q.1 q.2 (by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2))).1).of_le (by norm_num)
  obtain ⟨MC, hMC, hMC_bd⟩ := compact_C3_bound hKc hKne (f := nf.C1) fun q hq =>
    ((hCB (hprodCB q.1 q.2 (by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2))).1).of_le (by norm_num)
  obtain ⟨MB, hMB, hMB_bd⟩ := compact_C3_bound hKc hKne (f := nf.B1) fun q hq =>
    ((hCB (hprodCB q.1 q.2 (by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2))).2).of_le (by norm_num)
  refine ⟨{
    r := r, M_A := MA, M_C := MC, M_B := MB, C_r0 := Cr0, C_r1 := Cr1, C_r2 := Cr2, C_r3 := Cr3,
    hr := hr, hMA := hMA, hMC := hMC, hMB := hMB, hCr0 := hCr0, hCr1 := hCr1, hCr2 := hCr2, hCr3 := hCr3,
    hA_cd := fun p hp x hx => ((hA (hprodA x p (by simpa [Metric.mem_closedBall, dist_zero_right] using hx) hp)).1.comp x
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt,
    hC_cd := fun p hp x hx => ((hCB (hprodCB x p (by simpa [Metric.mem_closedBall, dist_zero_right] using hx) hp)).1.comp x
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt,
    hB_cd := fun p hp x hx => ((hCB (hprodCB x p (by simpa [Metric.mem_closedBall, dist_zero_right] using hx) hp)).2.comp x
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt,
    hA_tot := fun p hp x hx => (hA (hprodA x p (by simpa [Metric.mem_closedBall, dist_zero_right] using hx) hp)).1,
    hC_tot := fun p hp x hx => (hCB (hprodCB x p (by simpa [Metric.mem_closedBall, dist_zero_right] using hx) hp)).1,
    hB_tot := fun p hp x hx => (hCB (hprodCB x p (by simpa [Metric.mem_closedBall, dist_zero_right] using hx) hp)).2,
    hA_bd := fun p hp x hx =>
      have hxn : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      ⟨(hA (hprodA x p hxn hp)).2, fun k hk =>
        le_trans (iteratedFDeriv_slice_le (((hA (hprodA x p hxn hp)).1).of_le (by exact_mod_cast (by omega : k ≤ 4))))
          (hMA_bd k hk (x, p) ⟨hx, by simpa [Metric.mem_closedBall, dist_zero_right] using hp⟩)⟩,
    hC_bd := fun p hp x hx k hk =>
      have hxn : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      le_trans (iteratedFDeriv_slice_le (((hCB (hprodCB x p hxn hp)).1).of_le (by exact_mod_cast (by omega : k ≤ 4))))
        (hMC_bd k hk (x, p) ⟨hx, by simpa [Metric.mem_closedBall, dist_zero_right] using hp⟩),
    hB_bd := fun p hp x hx k hk =>
      have hxn : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      le_trans (iteratedFDeriv_slice_le (((hCB (hprodCB x p hxn hp)).2).of_le (by exact_mod_cast (by omega : k ≤ 4))))
        (hMB_bd k hk (x, p) ⟨hx, by simpa [Metric.mem_closedBall, dist_zero_right] using hp⟩),
    hrem_cd := fun p hp u hu => ((hR (hprodR u p (by simpa [Metric.mem_closedBall, dist_zero_right] using hu) hp)).1.comp u
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt,
    hrem_tot := fun p hp u hu => (hR (hprodR u p (by simpa [Metric.mem_closedBall, dist_zero_right] using hu) hp)).1,
    hrem0 := fun p hp u hu => (hR (hprodR u p (by simpa [Metric.mem_closedBall, dist_zero_right] using hu) hp)).2.1,
    hrem1 := fun p hp u hu => (hR (hprodR u p (by simpa [Metric.mem_closedBall, dist_zero_right] using hu) hp)).2.2.1,
    hrem2 := fun p hp u hu => (hR (hprodR u p (by simpa [Metric.mem_closedBall, dist_zero_right] using hu) hp)).2.2.2.1,
    hrem3 := fun p hp u hu => (hR (hprodR u p (by simpa [Metric.mem_closedBall, dist_zero_right] using hu) hp)).2.2.2.2,
    hform := fun u p hu hp => (hI (hprodI u p hu hp)).1,
    hconj := fun u p hu hp hδ => (hI (hprodI u p hu hp)).2.1 hδ,
    hinv := fun u p hu hp => (hI (hprodI u p hu hp)).2.2,
    hfix0 := fun p hp => (hP (hparP p hp)).1,
    hspec := fun p hp hδ => (hP (hparP p hp)).2 hδ }⟩

/-! ### Section 3b: Coordinate definitions, `C³` bounds, and `wedgeBoxMap : BoxMap` -/

private lemma norm_iteratedFDeriv_comp_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ × Normal} {k : ℕ} (hf : ContDiffAt ℝ k f x.1) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × Normal => f q.1) x‖ ≤ ‖iteratedFDeriv ℝ k f x.1‖ := by
  let L : ℝ × Normal →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Normal
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ Normal
  have hnb : ∀ᶠ y in 𝓝 x.1, ContDiffAt ℝ k f y := hf.eventually (by simp)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hnb
  have hmem : L x ∈ Metric.ball x.1 ρ := Metric.mem_ball_self hρ
  have hpre : IsOpen (L ⁻¹' Metric.ball x.1 ρ) := Metric.isOpen_ball.preimage L.continuous
  have hwin : iteratedFDeriv ℝ k (f ∘ L) x =
      (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ => L) := by
    rw [← iteratedFDerivWithin_of_isOpen k hpre hmem,
        ← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hmem]
    exact L.iteratedFDerivWithin_comp_right (fun y hy => (hball hy).contDiffWithinAt)
      Metric.isOpen_ball.uniqueDiffOn hpre.uniqueDiffOn hmem le_rfl
  change ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ _
  rw [hwin]
  calc ‖(iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDeriv ℝ k f (L x)‖ * ∏ _i : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k f x.1‖ * ‖L‖ ^ k := by simp [L]
    _ ≤ ‖iteratedFDeriv ℝ k f x.1‖ * 1 ^ k := by gcongr
    _ = ‖iteratedFDeriv ℝ k f x.1‖ := by simp

private lemma norm_iteratedFDeriv_comp_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Normal → F} {x : ℝ × Normal} {k : ℕ} (hf : ContDiffAt ℝ k f x.2) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × Normal => f q.2) x‖ ≤ ‖iteratedFDeriv ℝ k f x.2‖ := by
  let L : ℝ × Normal →L[ℝ] Normal := ContinuousLinearMap.snd ℝ ℝ Normal
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ Normal
  have hnb : ∀ᶠ y in 𝓝 x.2, ContDiffAt ℝ k f y := hf.eventually (by simp)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hnb
  have hmem : L x ∈ Metric.ball x.2 ρ := Metric.mem_ball_self hρ
  have hpre : IsOpen (L ⁻¹' Metric.ball x.2 ρ) := Metric.isOpen_ball.preimage L.continuous
  have hwin : iteratedFDeriv ℝ k (f ∘ L) x =
      (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ => L) := by
    rw [← iteratedFDerivWithin_of_isOpen k hpre hmem,
        ← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hmem]
    exact L.iteratedFDerivWithin_comp_right (fun y hy => (hball hy).contDiffWithinAt)
      Metric.isOpen_ball.uniqueDiffOn hpre.uniqueDiffOn hmem le_rfl
  change ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ _
  rw [hwin]
  calc ‖(iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDeriv ℝ k f (L x)‖ * ∏ _i : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k f x.2‖ * ‖L‖ ^ k := by simp [L]
    _ ≤ ‖iteratedFDeriv ℝ k f x.2‖ * 1 ^ k := by gcongr
    _ = ‖iteratedFDeriv ℝ k f x.2‖ := by simp

private lemma norm_iteratedFDeriv_mul_C3 {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A]
    {f g : E → A} {x : E} {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (hf_bd : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f x‖ ≤ B₁)
    (hg_bd : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i g x‖ ≤ B₂)
    {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤ 8 * B₁ * B₂ := by
  have h := norm_iteratedFDeriv_mul_le hf hg x (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3)
  have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B₁ * B₂ := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h1 := hf_bd i (le_trans hik hk)
    have h2 := hg_bd (k - i) (le_trans (Nat.sub_le k i) hk)
    have hc : (0 : ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
    gcongr
  have hpow : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = (2 : ℝ) ^ k := by
    have := Nat.sum_range_choose k
    exact_mod_cast this
  have h2k : (2 : ℝ) ^ k ≤ 8 := by interval_cases k <;> norm_num
  calc ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B₁ * B₂ := le_trans h hsum
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (B₁ * B₂) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = (2 : ℝ) ^ k * (B₁ * B₂) := by rw [hpow]
    _ ≤ 8 * (B₁ * B₂) := mul_le_mul_of_nonneg_right h2k (mul_nonneg hB₁ hB₂)
    _ = 8 * B₁ * B₂ := by ring

/-- Width `h₀ = δ² s_*²` of the narrow box around the invariant circle. -/
private def h0Of {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (p : CPar) : ℝ :=
  p.2 ^ 2 * wb.sStar p ^ 2

/-- Action-angle-slow map `(I, Z)` from the squashed box variable `u`. -/
private def IZOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (p : CPar) (u : Normal) : ℝ × ℝ :=
  (wb.sStar p + h0Of wb p * (wb.M0 p (squash2D u)).1,
   wb.ZStar p + h0Of wb p * (wb.M0 p (squash2D u)).2)

/-- Unsquashed linear `(I, Z)` map (agrees with `IZOf` on `‖u‖ < 3/2`). -/
private def IZLinOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (p : CPar) (u : Normal) : ℝ × ℝ :=
  (wb.sStar p + h0Of wb p * (wb.M0 p u).1,
   wb.ZStar p + h0Of wb p * (wb.M0 p u).2)

private lemma IZOf_eventuallyEq_IZLinOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (p : CPar)
    {u : Normal} (hu : ‖u‖ ≤ 1) : IZOf wb p =ᶠ[𝓝 u] IZLinOf wb p :=
  (squash2D_eventuallyEq_id hu).mono fun v hv => by simp [IZOf, IZLinOf, hv]

/-- Complex coordinate `w = √I e^{iθ}`. -/
private def wOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (p : CPar) (q : ℝ × Normal) : ℂ :=
  ((Real.sqrt (IZOf wb p q.2).1 : ℝ) : ℂ) * Complex.exp (Complex.I * (q.1 : ℂ))

/-- Full normal-form coordinate `(w, Z)`. -/
private def toNFState {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (p : CPar) (q : ℝ × Normal) : CState :=
  (wOf wb p q, (IZOf wb p q.2).2)

private def A0Of {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (wb : WedgeBase lyap) (p : CPar) : ℂ :=
  lyap.nf.A ((wb.sStar p, wb.ZStar p), p)

private def ARatioOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (wb : WedgeBase lyap) (p : CPar) (u : Normal) : ℂ :=
  lyap.nf.A (IZOf wb p u, p) / A0Of lyap wb p

private def RValOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (wb : WedgeBase lyap) (p : CPar) (q : ℝ × Normal) : CState :=
  lyap.nf.rem (toNFState wb p q, p)

private def remRatioOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (wb : WedgeBase lyap) (p : CPar) (q : ℝ × Normal) : ℂ :=
  ((p.2 ^ 6 : ℝ) : ℂ) * (RValOf lyap wb p q).1 /
    (wOf wb p q * lyap.nf.A (IZOf wb p q.2, p))

private def f1Of {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (wb : WedgeBase lyap) (p : CPar) (q : ℝ × Normal) : ℝ :=
  angNearOne (ARatioOf lyap wb p q.2) + angNearOne (1 + remRatioOf lyap wb p q)

private def remIOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (wb : WedgeBase lyap) (p : CPar) (q : ℝ × Normal) : ℝ :=
  let r1 := (RValOf lyap wb p q).1
  let wa := wOf wb p q * lyap.nf.A (IZOf wb p q.2, p)
  2 * p.2 ^ 6 * (conj wa * r1).re + p.2 ^ 12 * (r1.re * r1.re + r1.im * r1.im)

private def normalRemEq {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (wb : WedgeBase lyap) (p : CPar) (Δ : Normal) : Normal :=
  let s := wb.sStar p
  let z := wb.ZStar p
  let dC_I := fderiv ℝ lyap.nf.C1 ((s, z), p) ((1, 0), 0)
  let dC_Z := fderiv ℝ lyap.nf.C1 ((s, z), p) ((0, 1), 0)
  let dB_I := fderiv ℝ lyap.nf.B1 ((s, z), p) ((1, 0), 0)
  let dB_Z := fderiv ℝ lyap.nf.B1 ((s, z), p) ((0, 1), 0)
  (p.2 ^ 2 * ((s + Δ.1) * lyap.nf.C1 ((s + Δ.1, z + Δ.2), p) - s * (dC_I * Δ.1 + dC_Z * Δ.2)),
   p.2 ^ 2 * (lyap.nf.B1 ((s + Δ.1, z + Δ.2), p) - (dB_I * Δ.1 + dB_Z * Δ.2)))

private def g1EqOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (wb : WedgeBase lyap) (p : CPar) (u : Normal) : Normal :=
  wb.M0inv p ((h0Of wb p)⁻¹ • normalRemEq lyap wb p (h0Of wb p • wb.M0 p (squash2D u)))

private def g1RemOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (wb : WedgeBase lyap) (p : CPar) (q : ℝ × Normal) : Normal :=
  wb.M0inv p ((h0Of wb p)⁻¹ • (remIOf lyap wb p q, p.2 ^ 6 * (RValOf lyap wb p q).2))

private def g1Of {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (wb : WedgeBase lyap) (p : CPar) (q : ℝ × Normal) : Normal :=
  g1EqOf lyap wb p q.2 + g1RemOf lyap wb p q

/-- Clean domain-safety conditions for a single parameter `p = (v, δ)` in the wedge. -/
private structure WedgeParamOK {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf)
    (p : CPar) : Prop where
  hδ_pos : 0 < p.2
  hδ_le : p.2 ≤ min wb.δ₁ (min lb.r (1 / 2))
  hv_pos : 0 < |p.1|
  hv_le : |p.1| ≤ min wb.c₁ lb.r
  hsign : cf.rho * cf.cubic * p.1 < 0
  hs_le : wb.sStar p ≤ 1
  hs_small_r : 4 * Real.sqrt (wb.sStar p) < lb.r
  hs_IZ : max (3 / 2 * wb.sStar p) ((wb.cZ + 1) * wb.sStar p) < lb.r
  hδ2_s_cM : 2 * p.2 ^ 2 * wb.sStar p * wb.cM ≤ 1 / 4
  hA_rat_sm : 8 * lb.M_A * wb.cM * h0Of wb p ≤ 1 / 8
  hZ_over_sqrt : wb.cZ * Real.sqrt (wb.sStar p) ≤ 1 / 2
  hrem_rat_sm : 16 * lb.C_r0 * 4 ^ 10 * p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) ≤ 1 / 8

private lemma WedgeParamOK.hs_pos {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    {p : CPar} (ok : WedgeParamOK wb lb p) : 0 < wb.sStar p :=
  lt_of_lt_of_le (mul_pos wb.hcLo ok.hv_pos)
    (wb.hs_lo p (le_trans ok.hv_le (min_le_left _ _))
      (by rw [abs_of_pos ok.hδ_pos]; exact le_trans ok.hδ_le (min_le_left _ _)) ok.hsign)

private lemma WedgeParamOK.hp_r {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    {p : CPar} (ok : WedgeParamOK wb lb p) : ‖p‖ ≤ lb.r := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ok.hδ_pos]
  exact max_le (le_trans ok.hv_le (min_le_right _ _))
    (le_trans ok.hδ_le (le_trans (min_le_right _ _) (min_le_left _ _)))

private lemma WedgeParamOK.h0_pos {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    {p : CPar} (ok : WedgeParamOK wb lb p) : 0 < h0Of wb p :=
  mul_pos (sq_pos_of_pos ok.hδ_pos) (sq_pos_of_pos ok.hs_pos)

private lemma WedgeParamOK.hIZ_bounds {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    {p : CPar} (ok : WedgeParamOK wb lb p) (u : Normal) :
    let s := wb.sStar p
    let Δ := h0Of wb p • wb.M0 p (squash2D u)
    ‖Δ‖ ≤ (1 / 4) * s ∧
    (IZOf wb p u).1 ∈ Icc ((1 / 2) * s) ((3 / 2) * s) ∧
    |(IZOf wb p u).2| ≤ (wb.cZ + 1) * s ∧
    IZOf wb p u ∈ Metric.ball (0 : ℝ × ℝ) lb.r ∧
    ‖toNFState wb p (0, u)‖ ≤ 4 * Real.sqrt s ∧
    (∀ θ : ℝ, toNFState wb p (θ, u) ∈ Metric.ball (0 : CState) lb.r) := by
  dsimp only
  set s := wb.sStar p
  have hs : 0 < s := ok.hs_pos
  have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
  have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos ok.hδ_pos]; exact le_trans ok.hδ_le (min_le_left _ _)
  have hΔ : ‖h0Of wb p • wb.M0 p (squash2D u)‖ ≤ (1 / 4) * s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ok.h0_pos]
    calc h0Of wb p * ‖wb.M0 p (squash2D u)‖
        ≤ h0Of wb p * (wb.cM * ‖squash2D u‖) :=
          mul_le_mul_of_nonneg_left ((wb.M0 p).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right (wb.hM_bd p hv1 hδ1) (norm_nonneg _))) ok.h0_pos.le
      _ ≤ h0Of wb p * (wb.cM * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (squash2D_norm_le u) wb.hcM.le) ok.h0_pos.le
      _ = (2 * p.2 ^ 2 * s * wb.cM) * s := by unfold h0Of; ring
      _ ≤ (1 / 4) * s := mul_le_mul_of_nonneg_right ok.hδ2_s_cM hs.le
  have hΔ1 : |h0Of wb p * (wb.M0 p (squash2D u)).1| ≤ (1 / 4) * s := by
    have hle : ‖(h0Of wb p • wb.M0 p (squash2D u)).1‖ ≤ ‖h0Of wb p • wb.M0 p (squash2D u)‖ := by
      rw [Prod.norm_def]; exact le_max_left _ _
    have h' := le_trans hle hΔ
    simpa [Real.norm_eq_abs, smul_eq_mul] using h'
  have hΔ2 : |h0Of wb p * (wb.M0 p (squash2D u)).2| ≤ (1 / 4) * s := by
    have hle : ‖(h0Of wb p • wb.M0 p (squash2D u)).2‖ ≤ ‖h0Of wb p • wb.M0 p (squash2D u)‖ := by
      rw [Prod.norm_def]; exact le_max_right _ _
    have h' := le_trans hle hΔ
    simpa [Real.norm_eq_abs, smul_eq_mul] using h'
  have hI : (IZOf wb p u).1 ∈ Icc ((1 / 2) * s) ((3 / 2) * s) :=
    ⟨by dsimp only [IZOf]; linarith [(abs_le.mp hΔ1).1],
     by dsimp only [IZOf]; linarith [(abs_le.mp hΔ1).2]⟩
  have hZbd0 : |wb.ZStar p| ≤ wb.cZ * s := wb.hZ_bd p hv1 hδ1 ok.hsign
  have hZ : |(IZOf wb p u).2| ≤ (wb.cZ + 1) * s := by
    dsimp only [IZOf]
    calc |wb.ZStar p + h0Of wb p * (wb.M0 p (squash2D u)).2|
        ≤ |wb.ZStar p| + |h0Of wb p * (wb.M0 p (squash2D u)).2| := abs_add_le _ _
      _ ≤ wb.cZ * s + (1 / 4) * s := add_le_add hZbd0 hΔ2
      _ ≤ (wb.cZ + 1) * s := by linarith
  have hIZ_mem : IZOf wb p u ∈ Metric.ball (0 : ℝ × ℝ) lb.r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_lt (lt_of_le_of_lt (by rw [abs_of_pos (by linarith [hI.1])]; exact hI.2)
      (lt_of_le_of_lt (le_max_left _ _) ok.hs_IZ))
      (lt_of_le_of_lt hZ (lt_of_le_of_lt (le_max_right _ _) ok.hs_IZ))
  have hsqrt_le : Real.sqrt (IZOf wb p u).1 ≤ 2 * Real.sqrt s := by
    calc Real.sqrt (IZOf wb p u).1 ≤ Real.sqrt (4 * s) :=
          Real.sqrt_le_sqrt (by linarith [hI.2])
      _ = 2 * Real.sqrt s := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hZ_sqrt : |(IZOf wb p u).2| ≤ 2 * Real.sqrt s := by
    calc |(IZOf wb p u).2| ≤ wb.cZ * s + (1 / 4) * s := by
            dsimp only [IZOf]; linarith [abs_add_le (wb.ZStar p) (h0Of wb p * (wb.M0 p (squash2D u)).2)]
      _ = (wb.cZ * Real.sqrt s + (1 / 4) * Real.sqrt s) * Real.sqrt s := by
            rw [add_mul, mul_assoc, Real.mul_self_sqrt hs.le,
                mul_assoc, Real.mul_self_sqrt hs.le]
      _ ≤ (1 / 2 + 1 / 4) * Real.sqrt s := by
            have hsr1 : Real.sqrt s ≤ 1 := by
              have := Real.sqrt_le_sqrt ok.hs_le; simpa using this
            exact mul_le_mul_of_nonneg_right (by linarith [ok.hZ_over_sqrt]) (Real.sqrt_nonneg _)
      _ ≤ 2 * Real.sqrt s := by linarith [Real.sqrt_nonneg s]
  have hw_norm : ∀ θ : ℝ, ‖wOf wb p (θ, u)‖ = Real.sqrt (IZOf wb p u).1 := fun θ => by
    simp [wOf, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨hΔ, hI, hZ, hIZ_mem, ?_, fun θ => ?_⟩
  · dsimp only [toNFState]; rw [Prod.norm_def, hw_norm 0, Real.norm_eq_abs]
    linarith [max_le hsqrt_le hZ_sqrt, Real.sqrt_nonneg s]
  · rw [Metric.mem_ball, dist_zero_right]; dsimp only [toNFState]
    rw [Prod.norm_def, hw_norm θ, Real.norm_eq_abs]
    exact lt_of_le_of_lt (max_le hsqrt_le hZ_sqrt) (by linarith [ok.hs_small_r, Real.sqrt_nonneg s])

private lemma WedgeParamOK.hA_bounds {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    {p : CPar} (ok : WedgeParamOK wb lb p) (u : Normal) :
    ‖A0Of lyap wb p - 1‖ ≤ 1 / 4 ∧ 1 / 2 ≤ ‖A0Of lyap wb p‖ ∧
    ‖lyap.nf.A (IZOf wb p u, p) - 1‖ ≤ 1 / 4 ∧
    1 / 2 ≤ ‖lyap.nf.A (IZOf wb p u, p)‖ ∧
    ‖ARatioOf lyap wb p u - 1‖ ≤ 1 / 8 := by
  have hs := ok.hs_pos
  have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
  have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos ok.hδ_pos]; exact le_trans ok.hδ_le (min_le_left _ _)
  have hIZ0_ball : (wb.sStar p, wb.ZStar p) ∈ Metric.ball (0 : ℝ × ℝ) lb.r := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (by rw [abs_of_pos hs]; linarith [ok.hs_IZ, le_max_left (3 / 2 * wb.sStar p) ((wb.cZ + 1) * wb.sStar p)])
      (lt_of_le_of_lt (wb.hZ_bd p hv1 hδ1 ok.hsign) (by linarith [ok.hs_IZ, le_max_right (3 / 2 * wb.sStar p) ((wb.cZ + 1) * wb.sStar p)]))
  have hIZ0_mem : (wb.sStar p, wb.ZStar p) ∈ Metric.closedBall (0 : ℝ × ℝ) lb.r :=
    Metric.ball_subset_closedBall hIZ0_ball
  have hIZ_info := ok.hIZ_bounds u
  have hIZ_ball : IZOf wb p u ∈ Metric.ball (0 : ℝ × ℝ) lb.r := hIZ_info.2.2.2.1
  have hIZ_cl : IZOf wb p u ∈ Metric.closedBall (0 : ℝ × ℝ) lb.r :=
    Metric.ball_subset_closedBall hIZ_ball
  have hA0 : ‖A0Of lyap wb p - 1‖ ≤ 1 / 4 := (lb.hA_bd p ok.hp_r _ hIZ0_mem).1
  have hA0_lo : 1 / 2 ≤ ‖A0Of lyap wb p‖ := by
    have := norm_sub_norm_le (1 : ℂ) (A0Of lyap wb p)
    rw [norm_one, norm_sub_rev] at this; linarith
  have hAu := (lb.hA_bd p ok.hp_r _ hIZ_cl).1
  have hAu_lo : 1 / 2 ≤ ‖lyap.nf.A (IZOf wb p u, p)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (lyap.nf.A (IZOf wb p u, p))
    rw [norm_one, norm_sub_rev] at this; linarith
  have hΔ_h0 : ‖IZOf wb p u - (wb.sStar p, wb.ZStar p)‖ ≤ 2 * wb.cM * h0Of wb p := by
    rw [show IZOf wb p u - (wb.sStar p, wb.ZStar p) = h0Of wb p • wb.M0 p (squash2D u)
      from Prod.ext (by simp [IZOf]) (by simp [IZOf]),
      norm_smul, Real.norm_eq_abs, abs_of_pos ok.h0_pos]
    have hM := ((wb.M0 p).le_opNorm (squash2D u)).trans
      (mul_le_mul (wb.hM_bd p hv1 hδ1) (squash2D_norm_le u) (norm_nonneg _) wb.hcM.le)
    nlinarith [ok.h0_pos]
  have hdiff : ‖lyap.nf.A (IZOf wb p u, p) - A0Of lyap wb p‖ ≤ lb.M_A * (2 * wb.cM * h0Of wb p) := by
    have hmv := (convex_ball (0 : ℝ × ℝ) lb.r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => ((lb.hA_cd p ok.hp_r).mono Metric.ball_subset_closedBall |>.contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num))
      (fun x hx => by
        have := (lb.hA_bd p ok.hp_r x (Metric.ball_subset_closedBall hx)).2 1 (by omega)
        rwa [norm_iteratedFDeriv_one] at this)
      hIZ0_ball hIZ_ball
    exact le_trans hmv (mul_le_mul_of_nonneg_left hΔ_h0 lb.hMA.le)
  have hA0_ne : A0Of lyap wb p ≠ 0 := norm_pos_iff.mp (by linarith)
  have hrat : ‖ARatioOf lyap wb p u - 1‖ ≤ 1 / 8 := by
    rw [show ARatioOf lyap wb p u - 1 = (lyap.nf.A (IZOf wb p u, p) - A0Of lyap wb p) / A0Of lyap wb p
      from by unfold ARatioOf; field_simp [hA0_ne], norm_div]
    calc ‖lyap.nf.A (IZOf wb p u, p) - A0Of lyap wb p‖ / ‖A0Of lyap wb p‖
        ≤ (lb.M_A * (2 * wb.cM * h0Of wb p)) / (1 / 2) :=
          div_le_div₀ (mul_nonneg lb.hMA.le (mul_nonneg (mul_nonneg (by norm_num) wb.hcM.le) ok.h0_pos.le))
            hdiff (by norm_num) hA0_lo
      _ = 4 * lb.M_A * wb.cM * h0Of wb p := by ring
      _ ≤ 1 / 8 := by linarith [ok.hA_rat_sm, mul_nonneg (mul_nonneg lb.hMA.le wb.hcM.le) ok.h0_pos.le]
  exact ⟨hA0, hA0_lo, hAu, hAu_lo, hrat⟩

private lemma WedgeParamOK.hrem_ratio_le {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    {p : CPar} (ok : WedgeParamOK wb lb p) (q : ℝ × Normal) :
    ‖RValOf lyap wb p q‖ ≤ lb.C_r0 * 4 ^ 10 * (wb.sStar p) ^ 5 ∧
    ‖remRatioOf lyap wb p q‖ ≤ 1 / 8 := by
  set s := wb.sStar p
  have hs := ok.hs_pos
  have hIZ := ok.hIZ_bounds q.2
  have hA := ok.hA_bounds q.2
  have hw_norm : ‖wOf wb p q‖ = Real.sqrt (IZOf wb p q.2).1 := by
    simp [wOf, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hst_norm : ‖toNFState wb p q‖ ≤ 4 * Real.sqrt s := by
    have h1 := hIZ.2.2.2.2.1
    dsimp only [toNFState] at h1 ⊢
    rw [Prod.norm_def] at h1 ⊢
    rw [hw_norm]
    have hw0 : ‖wOf wb p (0, q.2)‖ = Real.sqrt (IZOf wb p q.2).1 := by
      simp [wOf, mul_comm Complex.I, abs_of_nonneg (Real.sqrt_nonneg _)]
    rwa [hw0] at h1
  have hst_cl : toNFState wb p q ∈ Metric.closedBall (0 : CState) lb.r :=
    Metric.ball_subset_closedBall (hIZ.2.2.2.2.2 q.1)
  have hR_bd : ‖RValOf lyap wb p q‖ ≤ lb.C_r0 * 4 ^ 10 * s ^ 5 := by
    have h0 := lb.hrem0 p ok.hp_r (toNFState wb p q) hst_cl
    have hpow : ‖toNFState wb p q‖ ^ 10 ≤ (4 * Real.sqrt s) ^ 10 :=
      pow_le_pow_left₀ (norm_nonneg _) hst_norm 10
    have hsr10 : (Real.sqrt s) ^ 10 = s ^ 5 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt hs.le]
    calc ‖RValOf lyap wb p q‖ ≤ lb.C_r0 * ‖toNFState wb p q‖ ^ 10 := h0
      _ ≤ lb.C_r0 * (4 * Real.sqrt s) ^ 10 := mul_le_mul_of_nonneg_left hpow lb.hCr0.le
      _ = lb.C_r0 * 4 ^ 10 * s ^ 5 := by rw [mul_pow, hsr10]; ring
  have hw_lo : (1 / 2) * Real.sqrt s ≤ ‖wOf wb p q‖ := by
    rw [hw_norm]
    calc (1 / 2) * Real.sqrt s = Real.sqrt ((1 / 4) * s) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ Real.sqrt (IZOf wb p q.2).1 := Real.sqrt_le_sqrt (by linarith [hIZ.2.1.1])
  have hR1 : ‖(RValOf lyap wb p q).1‖ ≤ ‖RValOf lyap wb p q‖ := by
    rw [Prod.norm_def]; exact le_max_left _ _
  have hden_lo : (1 / 4) * Real.sqrt s ≤ ‖wOf wb p q * lyap.nf.A (IZOf wb p q.2, p)‖ := by
    rw [norm_mul]
    nlinarith [hA.2.2.2.1, hw_lo, Real.sqrt_nonneg s]
  have hrr : ‖remRatioOf lyap wb p q‖ ≤ 1 / 8 := by
    unfold remRatioOf
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos ok.hδ_pos 6)]
    have hnum : p.2 ^ 6 * ‖(RValOf lyap wb p q).1‖ ≤ p.2 ^ 6 * (lb.C_r0 * 4 ^ 10 * s ^ 5) :=
      mul_le_mul_of_nonneg_left (le_trans hR1 hR_bd) (pow_nonneg ok.hδ_pos.le 6)
    have hsr_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hnum_nn : 0 ≤ p.2 ^ 6 * (lb.C_r0 * 4 ^ 10 * s ^ 5) :=
      mul_nonneg (pow_nonneg ok.hδ_pos.le 6)
        (mul_nonneg (mul_nonneg lb.hCr0.le (by norm_num)) (pow_nonneg hs.le 5))
    calc p.2 ^ 6 * ‖(RValOf lyap wb p q).1‖ / ‖wOf wb p q * lyap.nf.A (IZOf wb p q.2, p)‖
        ≤ (p.2 ^ 6 * (lb.C_r0 * 4 ^ 10 * s ^ 5)) / ((1 / 4) * Real.sqrt s) :=
          div_le_div₀ hnum_nn hnum (mul_pos (by norm_num) hsr_pos) hden_lo
      _ = 4 * lb.C_r0 * 4 ^ 10 * p.2 ^ 6 * s ^ 4 * Real.sqrt s := by
          have hs5 : s ^ 5 = s ^ 4 * (Real.sqrt s * Real.sqrt s) := by
            rw [Real.mul_self_sqrt hs.le]; ring
          rw [hs5]; field_simp [hsr_pos.ne']
      _ ≤ 1 / 8 := by
          have : 0 ≤ lb.C_r0 * 4 ^ 10 * p.2 ^ 6 * s ^ 4 * Real.sqrt s :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg lb.hCr0.le (by norm_num))
              (pow_nonneg ok.hδ_pos.le 6)) (pow_nonneg hs.le 4)) (Real.sqrt_nonneg s)
          linarith [ok.hrem_rat_sm]
  exact ⟨hR_bd, hrr⟩

private lemma WedgeParamOK.hC3_and_per {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    {p : CPar} (ok : WedgeParamOK wb lb p) :
    ContDiff ℝ 3 (IZOf wb p) ∧
    ContDiff ℝ 3 (wOf wb p) ∧
    ContDiff ℝ 3 (toNFState wb p) ∧
    ContDiff ℝ 3 (f1Of lyap wb p) ∧
    ContDiff ℝ 3 (g1Of lyap wb p) ∧
    (∀ θ u, f1Of lyap wb p (θ + 2 * Real.pi, u) = f1Of lyap wb p (θ, u)) ∧
    (∀ θ u, g1Of lyap wb p (θ + 2 * Real.pi, u) = g1Of lyap wb p (θ, u)) := by
  have hsq : ContDiff ℝ 3 squash2D := squash2D_contDiff.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)
  have hMsq : ContDiff ℝ 3 (fun u : Normal => wb.M0 p (squash2D u)) :=
    (wb.M0 p).contDiff.comp hsq
  have hIZ : ContDiff ℝ 3 (IZOf wb p) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_fst.comp hMsq))).prodMk
    (contDiff_const.add (contDiff_const.mul (contDiff_snd.comp hMsq)))
  have hI_pos : ∀ u : Normal, 0 < (IZOf wb p u).1 := fun u =>
    lt_of_lt_of_le (mul_pos (by norm_num) ok.hs_pos) (ok.hIZ_bounds u).2.1.1
  have hsqrtI : ContDiff ℝ 3 (fun u : Normal => Real.sqrt (IZOf wb p u).1) :=
    contDiff_iff_contDiffAt.mpr fun u =>
      (Real.contDiffAt_sqrt (hI_pos u).ne').comp u (contDiff_fst.comp hIZ).contDiffAt
  have hexp : ContDiff ℝ 3 (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hw : ContDiff ℝ 3 (wOf wb p) :=
    (Complex.ofRealCLM.contDiff.comp (hsqrtI.comp contDiff_snd)).mul (hexp.comp contDiff_fst)
  have htoNF : ContDiff ℝ 3 (toNFState wb p) := hw.prodMk (contDiff_snd.comp (hIZ.comp contDiff_snd))
  have hA_comp : ContDiff ℝ 3 (fun u : Normal => lyap.nf.A (IZOf wb p u, p)) :=
    contDiff_iff_contDiffAt.mpr fun u =>
      ((((lb.hA_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
        (Metric.isOpen_ball.mem_nhds (ok.hIZ_bounds u).2.2.2.1)).of_le (by norm_num)).comp u hIZ.contDiffAt
  have hC_comp : ContDiff ℝ 3 (fun u : Normal => lyap.nf.C1 (IZOf wb p u, p)) :=
    contDiff_iff_contDiffAt.mpr fun u =>
      ((((lb.hC_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
        (Metric.isOpen_ball.mem_nhds (ok.hIZ_bounds u).2.2.2.1)).of_le (by norm_num)).comp u hIZ.contDiffAt
  have hB_comp : ContDiff ℝ 3 (fun u : Normal => lyap.nf.B1 (IZOf wb p u, p)) :=
    contDiff_iff_contDiffAt.mpr fun u =>
      ((((lb.hB_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
        (Metric.isOpen_ball.mem_nhds (ok.hIZ_bounds u).2.2.2.1)).of_le (by norm_num)).comp u hIZ.contDiffAt
  have hR_comp : ContDiff ℝ 3 (RValOf lyap wb p) :=
    contDiff_iff_contDiffAt.mpr fun q =>
      ((((lb.hrem_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
        (Metric.isOpen_ball.mem_nhds ((ok.hIZ_bounds q.2).2.2.2.2.2 q.1))).of_le (by norm_num)).comp q htoNF.contDiffAt
  have hARat : ContDiff ℝ 3 (ARatioOf lyap wb p) := hA_comp.div_const (A0Of lyap wb p)
  have hre_ARat : ∀ u : Normal, 0 < (ARatioOf lyap wb p u).re := fun u => by
    have hb := (ok.hA_bounds u).2.2.2.2
    have h1 : |(ARatioOf lyap wb p u - 1).re| ≤ 1 / 8 := le_trans (Complex.abs_re_le_norm _) hb
    have hre : (ARatioOf lyap wb p u - 1).re = (ARatioOf lyap wb p u).re - 1 := by simp
    linarith [(abs_le.mp h1).1]
  have hwA_ne : ∀ q : ℝ × Normal, wOf wb p q * lyap.nf.A (IZOf wb p q.2, p) ≠ 0 := fun q => by
    have hw_ne : wOf wb p q ≠ 0 := by
      rw [← norm_pos_iff]
      simp [wOf, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      exact (Real.sqrt_pos.mpr (hI_pos q.2)).ne'
    have hA_ne : lyap.nf.A (IZOf wb p q.2, p) ≠ 0 := norm_pos_iff.mp (by linarith [(ok.hA_bounds q.2).2.2.2.1])
    exact mul_ne_zero hw_ne hA_ne
  have hremRat : ContDiff ℝ 3 (remRatioOf lyap wb p) := by
    have hwa : ContDiff ℝ 3 (fun q => wOf wb p q * lyap.nf.A (IZOf wb p q.2, p)) :=
      hw.mul (hA_comp.comp contDiff_snd)
    have hnum : ContDiff ℝ 3 (fun q => ((p.2 ^ 6 : ℝ) : ℂ) * (RValOf lyap wb p q).1) :=
      contDiff_const.mul (contDiff_fst.comp hR_comp)
    have hinv : ContDiff ℝ 3 (fun q => (wOf wb p q * lyap.nf.A (IZOf wb p q.2, p))⁻¹) :=
      contDiff_iff_contDiffAt.mpr fun q =>
        ((contDiffAt_inv ℝ (hwA_ne q)).of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).comp q hwa.contDiffAt
    have hprod : ContDiff ℝ 3 (fun q => (((p.2 ^ 6 : ℝ) : ℂ) * (RValOf lyap wb p q).1) *
        (wOf wb p q * lyap.nf.A (IZOf wb p q.2, p))⁻¹) := hnum.mul hinv
    have heq : remRatioOf lyap wb p = fun q => (((p.2 ^ 6 : ℝ) : ℂ) * (RValOf lyap wb p q).1) *
        (wOf wb p q * lyap.nf.A (IZOf wb p q.2, p))⁻¹ := by
      funext q; unfold remRatioOf; rw [div_eq_mul_inv]
    rwa [heq]
  have hre_remRat : ∀ q : ℝ × Normal, 0 < (1 + remRatioOf lyap wb p q).re := fun q => by
    have hb := (ok.hrem_ratio_le q).2
    have h1 : |(remRatioOf lyap wb p q).re| ≤ 1 / 8 := le_trans (Complex.abs_re_le_norm _) hb
    simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp h1).1]
  have hf1 : ContDiff ℝ 3 (f1Of lyap wb p) :=
    contDiff_iff_contDiffAt.mpr fun q =>
      (((angNearOne_contDiffAt (hre_ARat q.2)).of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).comp q
        (hARat.comp contDiff_snd).contDiffAt).add
      (((angNearOne_contDiffAt (hre_remRat q)).of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).comp q
        (contDiff_const.add hremRat).contDiffAt)
  have hremI : ContDiff ℝ 3 (remIOf lyap wb p) := by
    have hwa := hw.mul (hA_comp.comp contDiff_snd)
    have hr1 := contDiff_fst.comp hR_comp
    have h1 : ContDiff ℝ 3 (fun q => (conj (wOf wb p q * lyap.nf.A (IZOf wb p q.2, p)) * (RValOf lyap wb p q).1).re) :=
      Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hwa).mul hr1)
    have hre1 : ContDiff ℝ 3 (fun q => (RValOf lyap wb p q).1.re) := Complex.reCLM.contDiff.comp hr1
    have him1 : ContDiff ℝ 3 (fun q => (RValOf lyap wb p q).1.im) := Complex.imCLM.contDiff.comp hr1
    exact (contDiff_const.mul h1).add (contDiff_const.mul ((hre1.mul hre1).add (him1.mul him1)))
  have hg1Eq : ContDiff ℝ 3 (g1EqOf lyap wb p) := by
    have hΔ1 : ContDiff ℝ 3 (fun u : Normal => h0Of wb p * (wb.M0 p (squash2D u)).1) :=
      contDiff_const.mul (contDiff_fst.comp hMsq)
    have hΔ2 : ContDiff ℝ 3 (fun u : Normal => h0Of wb p * (wb.M0 p (squash2D u)).2) :=
      contDiff_const.mul (contDiff_snd.comp hMsq)
    set s := wb.sStar p
    set z := wb.ZStar p
    set dC_I := fderiv ℝ lyap.nf.C1 ((s, z), p) ((1, 0), 0)
    set dC_Z := fderiv ℝ lyap.nf.C1 ((s, z), p) ((0, 1), 0)
    set dB_I := fderiv ℝ lyap.nf.B1 ((s, z), p) ((1, 0), 0)
    set dB_Z := fderiv ℝ lyap.nf.B1 ((s, z), p) ((0, 1), 0)
    have hn1 : ContDiff ℝ 3 (fun u : Normal =>
        p.2 ^ 2 * ((s + h0Of wb p * (wb.M0 p (squash2D u)).1) * lyap.nf.C1 (IZOf wb p u, p) -
          s * (dC_I * (h0Of wb p * (wb.M0 p (squash2D u)).1) +
               dC_Z * (h0Of wb p * (wb.M0 p (squash2D u)).2)))) :=
      contDiff_const.mul (((contDiff_const.add hΔ1).mul hC_comp).sub
        (contDiff_const.mul ((contDiff_const.mul hΔ1).add (contDiff_const.mul hΔ2))))
    have hn2 : ContDiff ℝ 3 (fun u : Normal =>
        p.2 ^ 2 * (lyap.nf.B1 (IZOf wb p u, p) -
          (dB_I * (h0Of wb p * (wb.M0 p (squash2D u)).1) +
           dB_Z * (h0Of wb p * (wb.M0 p (squash2D u)).2)))) :=
      contDiff_const.mul (hB_comp.sub
        ((contDiff_const.mul hΔ1).add (contDiff_const.mul hΔ2)))
    exact (wb.M0inv p).contDiff.comp ((hn1.prodMk hn2).const_smul (h0Of wb p)⁻¹)
  have hg1Rem : ContDiff ℝ 3 (g1RemOf lyap wb p) :=
    (wb.M0inv p).contDiff.comp
      ((hremI.prodMk (contDiff_const.mul (contDiff_snd.comp hR_comp))).const_smul (h0Of wb p)⁻¹)
  have hg1 : ContDiff ℝ 3 (g1Of lyap wb p) := (hg1Eq.comp contDiff_snd).add hg1Rem
  have hw_per : ∀ θ u, wOf wb p (θ + 2 * Real.pi, u) = wOf wb p (θ, u) := fun θ u => by
    unfold wOf; congr 1
    rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have htoNF_per : ∀ θ u, toNFState wb p (θ + 2 * Real.pi, u) = toNFState wb p (θ, u) :=
    fun θ u => Prod.ext (hw_per θ u) rfl
  refine ⟨hIZ, hw, htoNF, hf1, hg1, ?_, ?_⟩
  · intro θ u; simp [f1Of, remRatioOf, RValOf, htoNF_per, hw_per]
  · intro θ u; simp [g1Of, g1RemOf, remIOf, RValOf, htoNF_per, hw_per]

/-- Exact conjugacy between `nf.Q` and the lifted box step on `‖u‖ ≤ 1`. -/
private lemma wedge_boxMap_conj {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    {p : CPar} (ok : WedgeParamOK wb lb p) {θ : ℝ} {u : Normal} (hu : ‖u‖ ≤ 1)
    (hnext : ‖(wb.d1 p * u.1 + (g1Of lyap wb p (θ, u)).1,
               wb.d2 p * u.2 + (g1Of lyap wb p (θ, u)).2)‖ ≤ 3 / 2) :
    lyap.nf.Q (toNFState wb p (θ, u), p) =
      toNFState wb p (θ + angNearOne (A0Of lyap wb p) + f1Of lyap wb p (θ, u),
        (wb.d1 p * u.1 + (g1Of lyap wb p (θ, u)).1,
         wb.d2 p * u.2 + (g1Of lyap wb p (θ, u)).2)) := by
  set s := wb.sStar p
  set z := wb.ZStar p
  set h0 := h0Of wb p
  set u' : Normal := (wb.d1 p * u.1 + (g1Of lyap wb p (θ, u)).1,
                      wb.d2 p * u.2 + (g1Of lyap wb p (θ, u)).2)
  have hh0 : h0 ≠ 0 := ok.h0_pos.ne'
  have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
  have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos ok.hδ_pos]; exact le_trans ok.hδ_le (min_le_left _ _)
  have hsq_u : squash2D u = u := squash2D_eq_self (by linarith)
  have hsq_u' : squash2D u' = u' := squash2D_eq_self hnext
  have hI_pos : 0 < (IZOf wb p u).1 :=
    lt_of_lt_of_le (mul_pos (by norm_num) ok.hs_pos) (ok.hIZ_bounds u).2.1.1
  have hw_normSq : ‖wOf wb p (θ, u)‖ ^ 2 = (IZOf wb p u).1 := by
    simp [wOf, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Real.sq_sqrt hI_pos.le]
  have hst_cl : ‖toNFState wb p (θ, u)‖ ≤ lb.r :=
    le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using (ok.hIZ_bounds u).2.2.2.2.2 θ)
  have hQ := lb.hform (toNFState wb p (θ, u)) p hst_cl ok.hp_r
  dsimp only [toNFState] at hQ
  rw [hw_normSq] at hQ
  set I := (IZOf wb p u).1
  set Z := (IZOf wb p u).2
  set A_val := lyap.nf.A ((I, Z), p)
  set w := wOf wb p (θ, u)
  set r1 := (RValOf lyap wb p (θ, u)).1
  set r2 := (RValOf lyap wb p (θ, u)).2
  set Δ := h0 • wb.M0 p u
  have hIZ_eq : (I, Z) = (s + Δ.1, z + Δ.2) := by
    simp [I, Z, Δ, IZOf, hsq_u, smul_eq_mul, s, z, h0]
  -- Step 1: Normal coordinates `(I', Z')` match `IZOf wb p u'`.
  have hMlr := wb.hM_lr p hv1 hδ1
  have hdiag := wb.hdiag p hv1 hδ1 u
  set dC_I := fderiv ℝ lyap.nf.C1 ((s, z), p) ((1, 0), 0)
  set dC_Z := fderiv ℝ lyap.nf.C1 ((s, z), p) ((0, 1), 0)
  set dB_I := fderiv ℝ lyap.nf.B1 ((s, z), p) ((1, 0), 0)
  set dB_Z := fderiv ℝ lyap.nf.B1 ((s, z), p) ((0, 1), 0)
  have hlin_eq : ((wb.d1 p * u.1, wb.d2 p * u.2) : Normal) =
      wb.M0inv p (h0⁻¹ • (Δ.1 + p.2 ^ 2 * s * (dC_I * Δ.1 + dC_Z * Δ.2),
                          Δ.2 + p.2 ^ 2 * (dB_I * Δ.1 + dB_Z * Δ.2))) := by
    rw [← hdiag]
    congr 1
    apply Prod.ext <;> simp [Δ, Prod.smul_mk, smul_eq_mul] <;> field_simp [hh0] <;> ring
  have hu'_eq : u' = wb.M0inv p (h0⁻¹ •
      (Δ.1 + p.2 ^ 2 * I * lyap.nf.C1 ((I, Z), p) + remIOf lyap wb p (θ, u),
       Δ.2 + p.2 ^ 2 * lyap.nf.B1 ((I, Z), p) + p.2 ^ 6 * r2)) := by
    have hsplit : u' = (wb.d1 p * u.1, wb.d2 p * u.2) + g1Of lyap wb p (θ, u) := rfl
    rw [hsplit, hlin_eq]
    unfold g1Of g1EqOf g1RemOf normalRemEq
    rw [← map_add, ← map_add, ← smul_add, ← smul_add]
    congr 2
    dsimp only
    rw [show h0 • wb.M0 p (squash2D u) = Δ by simp [Δ, hsq_u]]
    rw [show (s + Δ.1, z + Δ.2) = (I, Z) from hIZ_eq.symm]
    have hI_s : s + Δ.1 = I := congrArg Prod.fst hIZ_eq.symm
    apply Prod.ext
    · simp only [Prod.fst_add]; rw [hI_s]; dsimp only [I, Z, r2, RValOf, toNFState]; ring
    · simp only [Prod.snd_add]; dsimp only [I, Z, r2, RValOf, toNFState]; ring
  have hM0u' : h0 • wb.M0 p u' =
      (Δ.1 + p.2 ^ 2 * I * lyap.nf.C1 ((I, Z), p) + remIOf lyap wb p (θ, u),
       Δ.2 + p.2 ^ 2 * lyap.nf.B1 ((I, Z), p) + p.2 ^ 6 * r2) := by
    rw [hu'_eq]
    have hinv_id : wb.M0 p (wb.M0inv p (h0⁻¹ •
        (Δ.1 + p.2 ^ 2 * I * lyap.nf.C1 ((I, Z), p) + remIOf lyap wb p (θ, u),
         Δ.2 + p.2 ^ 2 * lyap.nf.B1 ((I, Z), p) + p.2 ^ 6 * r2))) =
        h0⁻¹ • (Δ.1 + p.2 ^ 2 * I * lyap.nf.C1 ((I, Z), p) + remIOf lyap wb p (θ, u),
                Δ.2 + p.2 ^ 2 * lyap.nf.B1 ((I, Z), p) + p.2 ^ 6 * r2) := by
      have := congrFun (congrArg DFunLike.coe hMlr.2) (h0⁻¹ •
        (Δ.1 + p.2 ^ 2 * I * lyap.nf.C1 ((I, Z), p) + remIOf lyap wb p (θ, u),
         Δ.2 + p.2 ^ 2 * lyap.nf.B1 ((I, Z), p) + p.2 ^ 6 * r2))
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
    rw [hinv_id, smul_smul, mul_inv_cancel₀ hh0, one_smul]
  have hw'_eq : (lyap.nf.Q (toNFState wb p (θ, u), p)).1 =
      w * A_val * (1 + remRatioOf lyap wb p (θ, u)) := by
    have h1 := congrArg Prod.fst hQ
    have hA := ok.hA_bounds u
    have hw_ne : w ≠ 0 := by
      rw [← norm_pos_iff]
      simp [w, wOf, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      exact (Real.sqrt_pos.mpr hI_pos).ne'
    have hA_ne : A_val ≠ 0 := norm_pos_iff.mp (by linarith [hA.2.2.2.1])
    have hwA_ne : w * A_val ≠ 0 := mul_ne_zero hw_ne hA_ne
    rw [show (lyap.nf.Q (toNFState wb p (θ, u), p)).1 = w * A_val + ((p.2 ^ 6 : ℝ) : ℂ) * r1 by
      simpa [w, A_val, r1, RValOf, toNFState, Complex.real_smul] using h1]
    unfold remRatioOf; change w * A_val + ↑(p.2 ^ 6) * r1 = w * A_val * (1 + ↑(p.2 ^ 6) * r1 / (w * A_val))
    field_simp [hwA_ne]
  have hw'_normSq : ‖(lyap.nf.Q (toNFState wb p (θ, u), p)).1‖ ^ 2 = (IZOf wb p u').1 := by
    have h1 := congrArg Prod.fst hQ
    have hwa_eq : (lyap.nf.Q (toNFState wb p (θ, u), p)).1 = w * A_val + ((p.2 ^ 6 : ℝ) : ℂ) * r1 := by
      simpa [w, A_val, r1, RValOf, toNFState, Complex.real_smul] using h1
    have hns : Complex.normSq (w * A_val + ((p.2 ^ 6 : ℝ) : ℂ) * r1) =
        Complex.normSq (w * A_val) + 2 * (conj (w * A_val) * (((p.2 ^ 6 : ℝ) : ℂ) * r1)).re +
        Complex.normSq (((p.2 ^ 6 : ℝ) : ℂ) * r1) := by
      rw [Complex.normSq_add]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hwa_eq, ← Complex.normSq_eq_norm_sq, hns, Complex.normSq_mul,
      Complex.normSq_eq_norm_sq w, Complex.normSq_eq_norm_sq A_val, hw_normSq,
      lyap.nf.normSqA ((I, Z), p), Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_apply r1]
    have hre_pull : (conj (w * A_val) * (((p.2 ^ 6 : ℝ) : ℂ) * r1)).re =
        p.2 ^ 6 * (conj (w * A_val) * r1).re := by
      have hcomm : conj (w * A_val) * (((p.2 ^ 6 : ℝ) : ℂ) * r1) =
          ((p.2 ^ 6 : ℝ) : ℂ) * (conj (w * A_val) * r1) := by ring
      rw [hcomm]
      exact Complex.re_ofReal_mul (p.2 ^ 6) (conj (w * A_val) * r1)
    have hIZ'_1 : (IZOf wb p u').1 = s + (h0 • wb.M0 p u').1 := by simp [IZOf, hsq_u', smul_eq_mul, s, h0]
    rw [hre_pull, hIZ'_1, hM0u']
    have hΔ1 : s + Δ.1 = I := by simp [I, IZOf, Δ, hsq_u, smul_eq_mul, s, h0]
    have hremI_eq : remIOf lyap wb p (θ, u) =
        2 * p.2 ^ 6 * (conj (w * A_val) * r1).re + p.2 ^ 12 * (r1.re * r1.re + r1.im * r1.im) := rfl
    rw [hremI_eq]; dsimp only; linarith [hΔ1]
  have hZ'_eq : (lyap.nf.Q (toNFState wb p (θ, u), p)).2 = (IZOf wb p u').2 := by
    have h2 := congrArg Prod.snd hQ
    have hIZ'_2 : (IZOf wb p u').2 = z + (h0 • wb.M0 p u').2 := by simp [IZOf, hsq_u', smul_eq_mul, z, h0]
    rw [hIZ'_2, hM0u']
    have hΔ2 : z + Δ.2 = Z := by simp [Z, IZOf, Δ, hsq_u, smul_eq_mul, z, h0]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
    dsimp only
    change (lyap.nf.Q ((w, Z), p)).2 = z + (Δ.2 + p.2 ^ 2 * lyap.nf.B1 ((I, Z), p) + p.2 ^ 6 * r2)
    rw [h2]; dsimp only [r2, RValOf, toNFState]
    have hIZ_pair : ((IZOf wb p u).1, (IZOf wb p u).2) = (I, Z) := rfl
    linarith [hΔ2]
  -- Step 2: Polar form matches `wOf wb p (θ + θ₀ + f₁, u')`.
  have hA := ok.hA_bounds u
  have hre0 : 0 < (A0Of lyap wb p).re := by
    have h1 : |(A0Of lyap wb p - 1).re| ≤ 1 / 4 := le_trans (Complex.abs_re_le_norm _) hA.1
    simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
  have hre_rat : 0 < (ARatioOf lyap wb p u).re := by
    have h1 : |(ARatioOf lyap wb p u - 1).re| ≤ 1 / 8 := le_trans (Complex.abs_re_le_norm _) hA.2.2.2.2
    simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
  have hre_rr : 0 < (1 + remRatioOf lyap wb p (θ, u)).re := by
    have h1 : |(remRatioOf lyap wb p (θ, u)).re| ≤ 1 / 8 :=
      le_trans (Complex.abs_re_le_norm _) (ok.hrem_ratio_le (θ, u)).2
    simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp h1).1]
  have hA0_ne : A0Of lyap wb p ≠ 0 := norm_pos_iff.mp (by linarith [hA.2.1])
  have hA_fac : A_val = A0Of lyap wb p * ARatioOf lyap wb p u := by
    unfold ARatioOf; change A_val = A0Of lyap wb p * (A_val / A0Of lyap wb p); field_simp [hA0_ne]
  have hnorm_prod : ‖(lyap.nf.Q (toNFState wb p (θ, u), p)).1‖ =
      Real.sqrt I * (‖A0Of lyap wb p‖ * (‖ARatioOf lyap wb p u‖ * ‖1 + remRatioOf lyap wb p (θ, u)‖)) := by
    rw [hw'_eq, hA_fac]
    simp [w, wOf, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_assoc,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    left; rfl
  have hpolar_eq : (lyap.nf.Q (toNFState wb p (θ, u), p)).1 =
      (‖(lyap.nf.Q (toNFState wb p (θ, u), p)).1‖ : ℂ) *
        Complex.exp (Complex.I * ((θ + angNearOne (A0Of lyap wb p) + f1Of lyap wb p (θ, u) : ℝ) : ℂ)) := by
    rw [hnorm_prod, hw'_eq, hA_fac]
    change (((Real.sqrt I : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
        (A0Of lyap wb p * ARatioOf lyap wb p u) * (1 + remRatioOf lyap wb p (θ, u)) = _
    conv_lhs =>
      rw [← angNearOne_polar hre0, ← angNearOne_polar hre_rat, ← angNearOne_polar hre_rr]
    unfold f1Of
    push_cast
    simp only [mul_add, Complex.exp_add]
    ring
  refine Prod.ext ?_ hZ'_eq
  rw [hpolar_eq]
  change _ = ((Real.sqrt (IZOf wb p u').1 : ℝ) : ℂ) * Complex.exp _
  rw [← hw'_normSq, Real.sqrt_sq (norm_nonneg _)]

/-! ### Section 3b (continued): Uniform `C³` norm bounds and `build_wedgeBoxFamily` -/

private lemma local_comp_C3 {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} {t : Set F} {k : ℕ} {C D : ℝ}
    (hk : k ≤ 3) (ht_open : IsOpen t) (hfx : f x ∈ t)
    (hg : ContDiffOn ℝ 3 g t) (hf : ContDiffAt ℝ 3 f x)
    (hC : ∀ i, i ≤ k → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ (k.factorial : ℝ) * C * D ^ k := by
  have hnb_f : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 f y ∧ f y ∈ t :=
    (hf.eventually (by simp)).and (hf.continuousAt.eventually (ht_open.mem_nhds hfx))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hnb_f
  let s : Set E := Metric.ball x ρ
  have hx : x ∈ s := Metric.mem_ball_self hρ
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hst : MapsTo f s t := fun y hy => (hball hy).2
  have hf_on : ContDiffOn ℝ 3 f s := fun y hy => (hball hy).1.contDiffWithinAt
  have hC' : ∀ i, i ≤ k → ‖iteratedFDerivWithin ℝ i g t (f x)‖ ≤ C := fun i hi => by
    rw [iteratedFDerivWithin_of_isOpen i ht_open hfx]; exact hC i hi
  have hD' : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i f s x‖ ≤ D ^ i := fun i hi1 hik => by
    rw [iteratedFDerivWithin_of_isOpen i hs_open hx]; exact hD i hi1 hik
  have h := norm_iteratedFDerivWithin_comp_le hg hf_on (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3)
    ht_open.uniqueDiffOn hs_open.uniqueDiffOn hst hx hC' hD'
  rwa [iteratedFDerivWithin_of_isOpen k hs_open hx] at h

private lemma local_mul_C3 {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A]
    {f g : E → A} {x : E} {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x)
    (hf_bd : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f x‖ ≤ B₁)
    (hg_bd : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i g x‖ ≤ B₂)
    {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤ 8 * B₁ * B₂ := by
  have hnb : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 f y ∧ ContDiffAt ℝ 3 g y :=
    (hf.eventually (by simp)).and (hg.eventually (by simp))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hnb
  let s : Set E := Metric.ball x ρ
  have hx : x ∈ s := Metric.mem_ball_self hρ
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hf_on : ContDiffOn ℝ 3 f s := fun y hy => (hball hy).1.contDiffWithinAt
  have hg_on : ContDiffOn ℝ 3 g s := fun y hy => (hball hy).2.contDiffWithinAt
  have h := norm_iteratedFDerivWithin_mul_le hf_on hg_on hs_open.uniqueDiffOn hx
    (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3)
  rw [iteratedFDerivWithin_of_isOpen k hs_open hx] at h
  have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i f s x‖ * ‖iteratedFDerivWithin ℝ (k - i) g s x‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B₁ * B₂ := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hs_open hx,
        iteratedFDerivWithin_of_isOpen (k - i) hs_open hx]
    have h1 := hf_bd i (le_trans hik hk)
    have h2 := hg_bd (k - i) (le_trans (Nat.sub_le k i) hk)
    have hc : (0 : ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
    gcongr
  have hpow : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  have h2k : (2 : ℝ) ^ k ≤ 8 := by interval_cases k <;> norm_num
  calc ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B₁ * B₂ := le_trans h hsum
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (B₁ * B₂) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = (2 : ℝ) ^ k * (B₁ * B₂) := by rw [hpow]
    _ ≤ 8 * (B₁ * B₂) := mul_le_mul_of_nonneg_right h2k (mul_nonneg hB₁ hB₂)
    _ = 8 * B₁ * B₂ := by ring

private lemma norm_iteratedFDeriv_const_add_clm_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (L : E →L[ℝ] F) (x : E) :
    ‖iteratedFDeriv ℝ 1 (fun y => c + L y) x‖ = ‖L‖ ∧
    ∀ k : ℕ, 2 ≤ k → iteratedFDeriv ℝ k (fun y => c + L y) x = 0 := by
  have hfd : ∀ y, fderiv ℝ (fun z => c + L z) y = L := fun y =>
    (L.hasFDerivAt.const_add c).fderiv
  refine ⟨?_, fun k hk => ?_⟩
  · rw [norm_iteratedFDeriv_one, hfd x]
  · have h1 : iteratedFDeriv ℝ 1 (fun z => c + L z) =
        fun _ => (continuousMultilinearCurryFin1 ℝ E F).symm L := by
      funext y; ext m; simp [iteratedFDeriv_one_apply, hfd y]
    have hzero : ∀ n : ℕ, iteratedFDeriv ℝ (2 + n) (fun z => c + L z) = 0 := by
      intro n
      induction n with
      | zero =>
        funext y
        change iteratedFDeriv ℝ (1 + 1) (fun z => c + L z) y = 0
        rw [iteratedFDeriv_succ_eq_comp_left]
        simp [h1]; exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ => E) F).symm.toLinearEquiv.map_zero
      | succ n ih =>
        funext y
        change iteratedFDeriv ℝ ((2 + n) + 1) (fun z => c + L z) y = 0
        rw [iteratedFDeriv_succ_eq_comp_left]
        simp [ih]; exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ => E) F).symm.toLinearEquiv.map_zero
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact congrFun (hzero m) x

private lemma norm_iteratedFDeriv_exp_pos_I :
    ∀ k ≤ 3, ∀ θ : ℝ,
      ‖iteratedFDeriv ℝ k (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) θ‖ ≤ 1 := by
  intro k _ θ
  have hiter : ∀ m : ℕ, ∀ τ : ℝ,
      deriv^[m] (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ))) τ =
      Complex.I ^ m * Complex.exp (Complex.I * (τ : ℂ)) := by
    intro m
    induction m with
    | zero => intro τ; simp
    | succ m ih =>
      intro τ
      rw [Function.iterate_succ_apply',
          show deriv^[m] (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ))) =
            fun s : ℝ => Complex.I ^ m * Complex.exp (Complex.I * (s : ℂ)) from funext ih]
      have hd : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I τ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul Complex.I
      have hexp : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
          (Complex.exp (Complex.I * (τ : ℂ)) * Complex.I) τ :=
        (Complex.hasDerivAt_exp _).comp τ hd
      have hmul : HasDerivAt (fun s : ℝ => Complex.I ^ m * Complex.exp (Complex.I * (s : ℂ)))
          (Complex.I ^ m * (Complex.exp (Complex.I * (τ : ℂ)) * Complex.I)) τ :=
        hexp.const_mul (Complex.I ^ m)
      rw [hmul.deriv, pow_succ']; ring
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, hiter k θ,
      norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma norm_iteratedFDeriv_exp_neg_I :
    ∀ k ≤ 3, ∀ θ : ℝ,
      ‖iteratedFDeriv ℝ k (fun t : ℝ => Complex.exp (-(Complex.I * (t : ℂ)))) θ‖ ≤ 1 := by
  intro k _ θ
  have hiter : ∀ m : ℕ, ∀ τ : ℝ,
      deriv^[m] (fun s : ℝ => Complex.exp (-(Complex.I * (s : ℂ)))) τ =
      (-Complex.I) ^ m * Complex.exp (-(Complex.I * (τ : ℂ))) := by
    intro m
    induction m with
    | zero => intro τ; simp
    | succ m ih =>
      intro τ
      rw [Function.iterate_succ_apply',
          show deriv^[m] (fun s : ℝ => Complex.exp (-(Complex.I * (s : ℂ)))) =
            fun s : ℝ => (-Complex.I) ^ m * Complex.exp (-(Complex.I * (s : ℂ))) from funext ih]
      have hd : HasDerivAt (fun s : ℝ => -(Complex.I * (s : ℂ))) (-Complex.I) τ := by
        have h0 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I τ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul Complex.I
        exact h0.neg
      have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-(Complex.I * (s : ℂ))))
          (Complex.exp (-(Complex.I * (τ : ℂ))) * (-Complex.I)) τ :=
        (Complex.hasDerivAt_exp _).comp τ hd
      have hmul : HasDerivAt (fun s : ℝ => (-Complex.I) ^ m * Complex.exp (-(Complex.I * (s : ℂ))))
          ((-Complex.I) ^ m * (Complex.exp (-(Complex.I * (τ : ℂ))) * (-Complex.I))) τ :=
        hexp.const_mul ((-Complex.I) ^ m)
      rw [hmul.deriv, pow_succ']; ring
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, hiter k θ,
      norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  have hnorm : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
    rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  exact hnorm.le

/-- Split helper: `C³` bounds on `√(I_norm)`, `(√I_norm)⁻¹`, and `Z_norm`. -/
private lemma wedge_sqrt_Z_C3_bounds {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf)
    {Cs : ℝ} (hCs : 0 < Cs)
    (hsqrt_bd : ∀ k ≤ 3, ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2),
      ‖iteratedFDeriv ℝ k Real.sqrt t‖ ≤ Cs ∧
      ‖iteratedFDeriv ℝ k (fun x : ℝ => (Real.sqrt x)⁻¹) t‖ ≤ Cs)
    {p : CPar} (ok : WedgeParamOK wb lb p) {q : ℝ × Normal} (hq : ‖q.2‖ ≤ 1) :
    let s := wb.sStar p
    ContDiffAt ℝ 3 (fun x : ℝ × Normal => ((Real.sqrt ((IZLinOf wb p x.2).1 / s) : ℝ) : ℂ)) q ∧
    ContDiffAt ℝ 3 (fun x : ℝ × Normal => (((Real.sqrt ((IZLinOf wb p x.2).1 / s))⁻¹ : ℝ) : ℂ)) q ∧
    ContDiff ℝ 3 (fun u : Normal => (IZLinOf wb p u).2 / Real.sqrt s) ∧
    (∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal =>
      ((Real.sqrt ((IZLinOf wb p x.2).1 / s) : ℝ) : ℂ)) q‖ ≤ 6 * Cs) ∧
    (∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal =>
      (((Real.sqrt ((IZLinOf wb p x.2).1 / s))⁻¹ : ℝ) : ℂ)) q‖ ≤ 6 * Cs) ∧
    (∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal =>
      (IZLinOf wb p x.2).2 / Real.sqrt s) q‖ ≤ wb.cZ + 1) := by
  have hcZ := wb.hcZ
  set s := wb.sStar p
  set h0 := h0Of wb p
  have hs : 0 < s := ok.hs_pos
  have hh0 : 0 < h0 := ok.h0_pos
  have hsr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
  have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos ok.hδ_pos]; exact le_trans ok.hδ_le (min_le_left _ _)
  have hM_bd : ‖wb.M0 p‖ ≤ wb.cM := wb.hM_bd p hv1 hδ1
  have hIZ_val : IZLinOf wb p q.2 = IZOf wb p q.2 := by
    simp [IZLinOf, IZOf, squash2D_eq_self (by linarith : ‖q.2‖ ≤ 3 / 2)]
  have hIZ_info := ok.hIZ_bounds q.2
  have hInorm_mem : (IZLinOf wb p q.2).1 / s ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    rw [hIZ_val]
    exact ⟨(le_div_iff₀ hs).mpr hIZ_info.2.1.1, (div_le_iff₀ hs).mpr hIZ_info.2.1.2⟩
  have hI_pos_q : 0 < (IZLinOf wb p q.2).1 / s := by linarith [hInorm_mem.1]
  have hsr_le : Real.sqrt s ≤ 1 := by simpa using Real.sqrt_le_sqrt ok.hs_le
  let L1 : Normal →L[ℝ] ℝ := (h0 / s) • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L wb.M0 p)
  have hInorm_eq : (fun u : Normal => (IZLinOf wb p u).1 / s) = fun u => (1 : ℝ) + L1 u := by
    funext u
    simp only [IZLinOf, L1, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, s, h0]
    rw [add_div, div_self hs.ne']; ring
  have hL1 : ‖L1‖ ≤ 1 := by
    rw [show L1 = (h0 / s) • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L wb.M0 p) from rfl,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh0 hs)]
    have hcomp := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hM_bd (norm_nonneg _) zero_le_one)
    calc (h0 / s) * ‖ContinuousLinearMap.fst ℝ ℝ ℝ ∘L wb.M0 p‖
        ≤ (h0 / s) * wb.cM := mul_le_mul_of_nonneg_left (by simpa using hcomp) (div_pos hh0 hs).le
      _ = p.2 ^ 2 * s * wb.cM := by dsimp only [h0, h0Of, s]; field_simp [hs.ne']
      _ ≤ 1 := by linarith [ok.hδ2_s_cM, mul_nonneg (mul_nonneg (sq_nonneg p.2) hs.le) wb.hcM.le]
  have hInorm_der : ∀ i, 1 ≤ i → i ≤ 3 →
      ‖iteratedFDeriv ℝ i (fun u : Normal => (IZLinOf wb p u).1 / s) q.2‖ ≤ 1 ^ i := by
    intro i hi1 hi3; rw [one_pow, hInorm_eq]
    have haff := norm_iteratedFDeriv_const_add_clm_eq (1 : ℝ) L1 q.2
    interval_cases i
    · rw [haff.1]; exact hL1
    · rw [haff.2 2 le_rfl, norm_zero]; norm_num
    · rw [haff.2 3 (by omega), norm_zero]; norm_num
  have hInorm_cd : ContDiff ℝ 3 (fun u : Normal => (IZLinOf wb p u).1 / s) := by
    rw [hInorm_eq]; exact contDiff_const.add L1.contDiff
  let L2 : Normal →L[ℝ] ℝ := (h0 / Real.sqrt s) • (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L wb.M0 p)
  have hZnorm_eq : (fun u : Normal => (IZLinOf wb p u).2 / Real.sqrt s) =
      fun u => wb.ZStar p / Real.sqrt s + L2 u := by
    funext u; simp [IZLinOf, L2, smul_eq_mul]; ring
  have hL2 : ‖L2‖ ≤ 1 := by
    rw [show L2 = (h0 / Real.sqrt s) • (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L wb.M0 p) from rfl,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh0 hsr)]
    have hcomp := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) hM_bd (norm_nonneg _) zero_le_one)
    calc (h0 / Real.sqrt s) * ‖ContinuousLinearMap.snd ℝ ℝ ℝ ∘L wb.M0 p‖
        ≤ (h0 / Real.sqrt s) * wb.cM := mul_le_mul_of_nonneg_left (by simpa using hcomp) (div_pos hh0 hsr).le
      _ = (p.2 ^ 2 * s * wb.cM) * Real.sqrt s := by
          have hs2 : wb.sStar p ^ 2 = wb.sStar p * (Real.sqrt (wb.sStar p) * Real.sqrt (wb.sStar p)) := by
            rw [Real.mul_self_sqrt hs.le]; ring
          dsimp only [h0, h0Of, s]; rw [hs2]; field_simp [hsr.ne']
      _ ≤ (1 / 8) * 1 := mul_le_mul (by linarith [ok.hδ2_s_cM]) hsr_le hsr.le (by norm_num)
      _ ≤ 1 := by norm_num
  have hZnorm_cd : ContDiff ℝ 3 (fun u : Normal => (IZLinOf wb p u).2 / Real.sqrt s) := by
    rw [hZnorm_eq]; exact contDiff_const.add L2.contDiff
  have hZnorm_bd : ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal => (IZLinOf wb p x.2).2 / Real.sqrt s) q‖ ≤ wb.cZ + 1 := by
    intro k hk
    have hck : ContDiffAt ℝ k (fun u : Normal => (IZLinOf wb p u).2 / Real.sqrt s) q.2 :=
      hZnorm_cd.contDiffAt.of_le (by exact_mod_cast hk)
    refine le_trans (norm_iteratedFDeriv_comp_snd hck) ?_
    have haff := norm_iteratedFDeriv_const_add_clm_eq (wb.ZStar p / Real.sqrt s) L2 q.2
    interval_cases k
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hIZ_val, abs_div, abs_of_pos hsr]
      calc |(IZOf wb p q.2).2| / Real.sqrt s
          ≤ ((wb.cZ + 1) * s) / Real.sqrt s := div_le_div_of_nonneg_right hIZ_info.2.2.1 hsr.le
        _ = (wb.cZ + 1) * Real.sqrt s := by
            have hnum : (wb.cZ + 1) * s = (wb.cZ + 1) * Real.sqrt s * Real.sqrt s := by
              rw [mul_assoc, Real.mul_self_sqrt hs.le]
            rw [hnum, mul_div_cancel_right₀ _ hsr.ne']
        _ ≤ wb.cZ + 1 := by nlinarith
    · rw [hZnorm_eq, haff.1]; linarith
    · rw [hZnorm_eq, haff.2 2 le_rfl, norm_zero]; linarith
    · rw [hZnorm_eq, haff.2 3 (by omega), norm_zero]; linarith
  have hofR_norm : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp [Real.norm_eq_abs]
  have hsqrt_cd_u : ContDiffAt ℝ 3 (fun u : Normal => ((Real.sqrt ((IZLinOf wb p u).1 / s) : ℝ) : ℂ)) q.2 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q.2
      ((Real.contDiffAt_sqrt hI_pos_q.ne').comp q.2 hInorm_cd.contDiffAt)
  have hsqrt_inv_cd_u : ContDiffAt ℝ 3 (fun u : Normal => (((Real.sqrt ((IZLinOf wb p u).1 / s))⁻¹ : ℝ) : ℂ)) q.2 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp q.2
      (ContDiffAt.comp (g := fun x : ℝ => (Real.sqrt x)⁻¹) (f := fun u : Normal => (IZLinOf wb p u).1 / s) q.2
        ((Real.contDiffAt_sqrt hI_pos_q.ne').inv (Real.sqrt_pos.mpr hI_pos_q).ne') hInorm_cd.contDiffAt)
  have hsqrt_bd_q : ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal => ((Real.sqrt ((IZLinOf wb p x.2).1 / s) : ℝ) : ℂ)) q‖ ≤ 6 * Cs := by
    intro k hk
    refine le_trans (norm_iteratedFDeriv_comp_snd (hsqrt_cd_u.of_le (by exact_mod_cast hk))) ?_
    have hg_cd : ContDiffOn ℝ 3 (fun t : ℝ => ((Real.sqrt t : ℝ) : ℂ)) (Ioi (0 : ℝ)) := fun t ht =>
      (Complex.ofRealCLM.contDiff.contDiffAt.comp t (Real.contDiffAt_sqrt (ne_of_gt ht))).contDiffWithinAt
    have hg_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun t : ℝ => ((Real.sqrt t : ℝ) : ℂ))
        ((IZLinOf wb p q.2).1 / s)‖ ≤ Cs := fun i hi => by
      have hi3 : i ≤ 3 := le_trans hi hk
      have hcdi : ContDiffAt ℝ i Real.sqrt ((IZLinOf wb p q.2).1 / s) :=
        (Real.contDiffAt_sqrt hI_pos_q.ne').of_le (by simp : (i : ℕ∞ω) ≤ ∞)
      have hl := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hcdi le_rfl
      have hs' := (hsqrt_bd i hi3 _ hInorm_mem).1
      exact le_trans hl (by nlinarith [norm_nonneg (iteratedFDeriv ℝ i Real.sqrt ((IZLinOf wb p q.2).1 / s))])
    have hcomp := local_comp_C3 hk isOpen_Ioi hI_pos_q hg_cd hInorm_cd.contDiffAt hg_bd
      (fun i hi1 hik => hInorm_der i hi1 (le_trans hik hk))
    have hfac : (k.factorial : ℝ) ≤ 6 := by interval_cases k <;> norm_num
    rw [one_pow, mul_one] at hcomp
    exact le_trans hcomp (mul_le_mul_of_nonneg_right hfac hCs.le)
  have hsqrt_inv_bd_q : ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal => (((Real.sqrt ((IZLinOf wb p x.2).1 / s))⁻¹ : ℝ) : ℂ)) q‖ ≤ 6 * Cs := by
    intro k hk
    refine le_trans (norm_iteratedFDeriv_comp_snd (hsqrt_inv_cd_u.of_le (by exact_mod_cast hk))) ?_
    have hg_cd : ContDiffOn ℝ 3 (fun t : ℝ => (((Real.sqrt t)⁻¹ : ℝ) : ℂ)) (Ioi (0 : ℝ)) := fun t ht =>
      (Complex.ofRealCLM.contDiff.contDiffAt.comp t
        ((Real.contDiffAt_sqrt (ne_of_gt ht)).inv (Real.sqrt_pos.mpr ht).ne')).contDiffWithinAt
    have hg_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun t : ℝ => (((Real.sqrt t)⁻¹ : ℝ) : ℂ))
        ((IZLinOf wb p q.2).1 / s)‖ ≤ Cs := fun i hi => by
      have hi3 : i ≤ 3 := le_trans hi hk
      have hcdi : ContDiffAt ℝ i (fun x : ℝ => (Real.sqrt x)⁻¹) ((IZLinOf wb p q.2).1 / s) :=
        ((Real.contDiffAt_sqrt hI_pos_q.ne').inv (Real.sqrt_pos.mpr hI_pos_q).ne').of_le
          (by simp : (i : ℕ∞ω) ≤ ∞)
      have hl := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hcdi le_rfl
      have hs' := (hsqrt_bd i hi3 _ hInorm_mem).2
      exact le_trans hl (by nlinarith [norm_nonneg (iteratedFDeriv ℝ i (fun x : ℝ => (Real.sqrt x)⁻¹) ((IZLinOf wb p q.2).1 / s))])
    have hcomp := local_comp_C3 hk isOpen_Ioi hI_pos_q hg_cd hInorm_cd.contDiffAt hg_bd
      (fun i hi1 hik => hInorm_der i hi1 (le_trans hik hk))
    have hfac : (k.factorial : ℝ) ≤ 6 := by interval_cases k <;> norm_num
    rw [one_pow, mul_one] at hcomp
    exact le_trans hcomp (mul_le_mul_of_nonneg_right hfac hCs.le)
  exact ⟨ContDiffAt.comp (g := fun u : Normal => ((Real.sqrt ((IZLinOf wb p u).1 / s) : ℝ) : ℂ))
      (f := Prod.snd) q hsqrt_cd_u contDiff_snd.contDiffAt,
    ContDiffAt.comp (g := fun u : Normal => (((Real.sqrt ((IZLinOf wb p u).1 / s))⁻¹ : ℝ) : ℂ))
      (f := Prod.snd) q hsqrt_inv_cd_u contDiff_snd.contDiffAt,
    hZnorm_cd, hsqrt_bd_q, hsqrt_inv_bd_q, hZnorm_bd⟩

/-- Bounds on `phi_lin`, `wi_lin`, and `wOf` at any `(θ, u)` with `‖u‖ ≤ 1`. -/
private lemma wedge_phi_w_C3_bounds {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf) :
    ∃ (C_phi C_wi C_w : ℝ), 0 < C_phi ∧ 0 < C_wi ∧ 0 < C_w ∧
      ∀ {p : CPar} (_ : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 →
        let s := wb.sStar p
        let phi : ℝ × Normal → CState := fun x =>
          (((Real.sqrt ((IZLinOf wb p x.2).1 / s) : ℝ) : ℂ) * Complex.exp (Complex.I * (x.1 : ℂ)),
           (IZLinOf wb p x.2).2 / Real.sqrt s)
        let wi : ℝ × Normal → ℂ := fun x =>
          (((Real.sqrt ((IZLinOf wb p x.2).1 / s))⁻¹ : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (x.1 : ℂ)))
        (∀ k ≤ 3, ‖iteratedFDeriv ℝ k phi q‖ ≤ C_phi) ∧
        (∀ k ≤ 3, ‖iteratedFDeriv ℝ k wi q‖ ≤ C_wi) ∧
        (∀ k ≤ 3, ‖iteratedFDeriv ℝ k (wOf wb p) q‖ ≤ C_w * Real.sqrt s) := by
  have hcZ := wb.hcZ
  obtain ⟨Cs, hCs, hsqrt_bd⟩ := sqrt_inv_C3_bounds
  refine ⟨max (48 * Cs) (wb.cZ + 1), 48 * Cs, 48 * Cs,
    by positivity, by positivity, by positivity, ?_⟩
  intro p ok q hq
  dsimp only
  set s := wb.sStar p
  have hs : 0 < s := ok.hs_pos
  have hsr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  obtain ⟨hsqrt_cd_q, hsqrt_inv_cd_q, hZnorm_cd, hsqrt_bd_q, hsqrt_inv_bd_q, hZnorm_bd⟩ :=
    wedge_sqrt_Z_C3_bounds wb lb hCs hsqrt_bd ok hq
  have hexp_pos_cd : ContDiff ℝ 3 (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) :=
    Complex.contDiff_exp.comp ((contDiff_const (c := Complex.I)).mul Complex.ofRealCLM.contDiff)
  have hexp_neg_cd : ContDiff ℝ 3 (fun t : ℝ => Complex.exp (-(Complex.I * (t : ℂ)))) :=
    Complex.contDiff_exp.comp ((contDiff_const (c := Complex.I)).mul Complex.ofRealCLM.contDiff).neg
  have hphi1_cd : ContDiffAt ℝ 3 (fun x : ℝ × Normal =>
      ((Real.sqrt ((IZLinOf wb p x.2).1 / s) : ℝ) : ℂ) * Complex.exp (Complex.I * (x.1 : ℂ))) q :=
    hsqrt_cd_q.mul (hexp_pos_cd.comp contDiff_fst).contDiffAt
  have hphi1_bd : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal =>
      ((Real.sqrt ((IZLinOf wb p x.2).1 / s) : ℝ) : ℂ) * Complex.exp (Complex.I * (x.1 : ℂ))) q‖ ≤ 48 * Cs := by
    intro k hk
    have h1 := local_mul_C3 (by positivity : 0 ≤ 6 * Cs) zero_le_one
      hsqrt_cd_q (hexp_pos_cd.comp contDiff_fst).contDiffAt hsqrt_bd_q
      (fun i hi => le_trans (norm_iteratedFDeriv_comp_fst (hexp_pos_cd.contDiffAt.of_le (by exact_mod_cast hi)))
        (norm_iteratedFDeriv_exp_pos_I i hi q.1)) hk
    have heq : 8 * (6 * Cs) * 1 = 48 * Cs := by ring
    exact heq ▸ h1
  have hwi_bd : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal =>
      (((Real.sqrt ((IZLinOf wb p x.2).1 / s))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (x.1 : ℂ)))) q‖ ≤ 48 * Cs := by
    intro k hk
    have h1 := local_mul_C3 (by positivity : 0 ≤ 6 * Cs) zero_le_one
      hsqrt_inv_cd_q (hexp_neg_cd.comp contDiff_fst).contDiffAt hsqrt_inv_bd_q
      (fun i hi => le_trans (norm_iteratedFDeriv_comp_fst (hexp_neg_cd.contDiffAt.of_le (by exact_mod_cast hi)))
        (norm_iteratedFDeriv_exp_neg_I i hi q.1)) hk
    have heq : 8 * (6 * Cs) * 1 = 48 * Cs := by ring
    exact heq ▸ h1
  refine ⟨fun k hk => ?_, hwi_bd, fun k hk => ?_⟩
  · have hcd1 : ContDiffAt ℝ k (fun x : ℝ × Normal =>
        ((Real.sqrt ((IZLinOf wb p x.2).1 / s) : ℝ) : ℂ) * Complex.exp (Complex.I * (x.1 : ℂ))) q :=
      hphi1_cd.of_le (by exact_mod_cast hk)
    have hcd2 : ContDiffAt ℝ k (fun x : ℝ × Normal => (IZLinOf wb p x.2).2 / Real.sqrt s) q :=
      (hZnorm_cd.comp contDiff_snd).contDiffAt.of_le (by exact_mod_cast hk)
    exact le_trans (norm_iteratedFDeriv_prod_le hcd1 hcd2)
      (max_le (le_trans (hphi1_bd k hk) (le_max_left _ _))
              (le_trans (hZnorm_bd k hk) (le_max_right _ _)))
  · have hev : wOf wb p =ᶠ[𝓝 q] fun x : ℝ × Normal =>
        Real.sqrt s • (((Real.sqrt ((IZLinOf wb p x.2).1 / s) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x.1 : ℂ))) := by
      filter_upwards [continuousAt_snd.tendsto.eventually (IZOf_eventuallyEq_IZLinOf wb p hq)] with x hx
      dsimp only [wOf]; rw [hx, Complex.real_smul, ← mul_assoc]
      congr 1; norm_cast
      rw [← Real.sqrt_mul hs.le, mul_div_cancel₀ _ hs.ne']
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    have hcd1 : ContDiffAt ℝ k (fun x : ℝ × Normal =>
        ((Real.sqrt ((IZLinOf wb p x.2).1 / s) : ℝ) : ℂ) * Complex.exp (Complex.I * (x.1 : ℂ))) q :=
      (hsqrt_cd_q.mul (hexp_pos_cd.comp contDiff_fst).contDiffAt).of_le (by exact_mod_cast hk)
    have hsc := norm_iteratedFDeriv_const_smul_le (x := q) (Real.sqrt s) hcd1
    rw [abs_of_pos hsr] at hsc
    calc ‖iteratedFDeriv ℝ k _ q‖
        ≤ Real.sqrt s * ‖iteratedFDeriv ℝ k _ q‖ := hsc
      _ ≤ Real.sqrt s * (48 * Cs) := mul_le_mul_of_nonneg_left (hphi1_bd k hk) hsr.le
      _ = 48 * Cs * Real.sqrt s := by ring

/-- Derivative bounds on `u ↦ A(IZOf(u), p)` and `(θ, u) ↦ A(IZOf(u), p)⁻¹` for `‖u‖ ≤ 1`. -/
private lemma wedge_A_inv_C3_bounds {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf) :
    ∃ (C_A1 C_Ai : ℝ), 0 < C_A1 ∧ 0 < C_Ai ∧
      ∀ {p : CPar} (_ : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 →
        (∀ i, 1 ≤ i → i ≤ 3 →
          ‖iteratedFDeriv ℝ i (fun u : Normal => lyap.nf.A (IZOf wb p u, p)) q.2‖ ≤ C_A1 * h0Of wb p) ∧
        (∀ k ≤ 3,
          ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal => (lyap.nf.A (IZOf wb p x.2, p))⁻¹) q‖ ≤ C_Ai) := by
  have hMA := lb.hMA
  have hcM := wb.hcM
  obtain ⟨Ci, hCi, hinv_bd⟩ := inv_complex_C3_bounds
  let C_A1 : ℝ := 6 * lb.M_A * max 1 wb.cM ^ 3
  let C_Ai : ℝ := 6 * Ci * max 1 C_A1 ^ 3
  refine ⟨C_A1, C_Ai, by positivity, by positivity, ?_⟩
  intro p ok q hq
  set s := wb.sStar p
  set h0 := h0Of wb p
  have hs : 0 < s := ok.hs_pos
  have hh0 : 0 < h0 := ok.h0_pos
  have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
  have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos ok.hδ_pos]; exact le_trans ok.hδ_le (min_le_left _ _)
  have hδ_half : p.2 ≤ 1 / 2 := le_trans ok.hδ_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hh0_le : h0 ≤ 1 := by
    dsimp only [h0, h0Of, s]
    exact mul_le_one₀ (by nlinarith [ok.hδ_pos, hδ_half]) (sq_nonneg _) (by nlinarith [hs, ok.hs_le])
  have hM_bd : ‖wb.M0 p‖ ≤ wb.cM := wb.hM_bd p hv1 hδ1
  have hIZ_ev : IZOf wb p =ᶠ[𝓝 q.2] IZLinOf wb p := IZOf_eventuallyEq_IZLinOf wb p hq
  have hIZ_val : IZLinOf wb p q.2 = IZOf wb p q.2 := by
    simp [IZLinOf, IZOf, squash2D_eq_self (by linarith : ‖q.2‖ ≤ 3 / 2)]
  have hIZ_info := ok.hIZ_bounds q.2
  let L_IZ : Normal →L[ℝ] ℝ × ℝ := h0 • wb.M0 p
  have hL_IZ_eq : IZLinOf wb p = fun u => (s, wb.ZStar p) + L_IZ u := by
    funext u; ext <;> simp [IZLinOf, L_IZ, smul_eq_mul, s, h0]
  have hL_IZ_bd : ‖L_IZ‖ ≤ h0 * wb.cM := by
    rw [show L_IZ = h0 • wb.M0 p from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
    exact mul_le_mul_of_nonneg_left hM_bd hh0.le
  have hAu_der : ∀ i, 1 ≤ i → i ≤ 3 →
      ‖iteratedFDeriv ℝ i (fun u : Normal => lyap.nf.A (IZOf wb p u, p)) q.2‖ ≤ C_A1 * h0 := by
    intro i hi1 hi3
    have hev : (fun u : Normal => lyap.nf.A (IZOf wb p u, p)) =ᶠ[𝓝 q.2]
        (fun x => lyap.nf.A (x, p)) ∘ IZLinOf wb p :=
      hIZ_ev.mono fun u hu => by simp [hu]
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
    have hIZ_ball : IZLinOf wb p q.2 ∈ Metric.ball (0 : ℝ × ℝ) lb.r := by
      rw [hIZ_val]; exact hIZ_info.2.2.2.1
    have hA_on : ContDiffOn ℝ 3 (fun x => lyap.nf.A (x, p)) (Metric.ball 0 lb.r) :=
      ((lb.hA_cd p ok.hp_r).mono Metric.ball_subset_closedBall).of_le (by norm_num)
    have hIZ_cd : ContDiffAt ℝ 3 (IZLinOf wb p) q.2 := by
      rw [hL_IZ_eq]; exact contDiffAt_const.add L_IZ.contDiff.contDiffAt
    have hD_bd : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j (IZLinOf wb p) q.2‖ ≤ (max 1 wb.cM * h0) ^ j := by
      intro j hj1 hji
      have hj3 : j ≤ 3 := le_trans hji hi3
      rw [hL_IZ_eq]
      have haff := norm_iteratedFDeriv_const_add_clm_eq (s, wb.ZStar p) L_IZ q.2
      interval_cases j
      · rw [haff.1, pow_one]; exact le_trans hL_IZ_bd (by nlinarith [le_max_right 1 wb.cM])
      · rw [haff.2 2 le_rfl, norm_zero]; positivity
      · rw [haff.2 3 (by omega), norm_zero]; positivity
    have h := local_comp_C3 hi3 Metric.isOpen_ball hIZ_ball hA_on hIZ_cd
      (fun j hj => (lb.hA_bd p ok.hp_r _ (Metric.ball_subset_closedBall hIZ_ball)).2 j (le_trans hj hi3))
      hD_bd
    have hfac : (i.factorial : ℝ) ≤ 6 := by interval_cases i <;> norm_num
    have hpow_le : (max 1 wb.cM * h0) ^ i ≤ max 1 wb.cM ^ 3 * h0 := by
      rw [mul_pow]
      have h1 : max 1 wb.cM ^ i ≤ max 1 wb.cM ^ 3 := pow_le_pow_right₀ (le_max_left _ _) hi3
      have h2 : h0 ^ i ≤ h0 := (pow_le_pow_of_le_one hh0.le hh0_le hi1).trans_eq (pow_one h0)
      exact mul_le_mul h1 h2 (pow_nonneg hh0.le i) (by positivity)
    calc ‖iteratedFDeriv ℝ i _ q.2‖
        ≤ (i.factorial : ℝ) * lb.M_A * (max 1 wb.cM * h0) ^ i := h
      _ ≤ 6 * lb.M_A * (max 1 wb.cM ^ 3 * h0) := by gcongr
      _ = C_A1 * h0 := by dsimp only [C_A1]; ring
  have hAi_bd : ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal => (lyap.nf.A (IZOf wb p x.2, p))⁻¹) q‖ ≤ C_Ai := by
    intro k hk
    have hA_val_mem : lyap.nf.A (IZOf wb p q.2, p) ∈ Metric.ball (1 : ℂ) (1 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (ok.hA_bounds q.2).2.2.1 (by norm_num)
    have hA_cd_q : ContDiffAt ℝ 3 (fun u : Normal => lyap.nf.A (IZOf wb p u, p)) q.2 :=
      ((((lb.hA_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
        (Metric.isOpen_ball.mem_nhds hIZ_info.2.2.2.1)).of_le (by norm_num)).comp q.2
        ok.hC3_and_per.1.contDiffAt
    have hinv_cd_q : ContDiffAt ℝ 3 (fun u : Normal => (lyap.nf.A (IZOf wb p u, p))⁻¹) q.2 :=
      ((contDiffAt_inv ℝ (norm_pos_iff.mp (by linarith [(ok.hA_bounds q.2).2.2.2.1]))).of_le
        (by simp : (3 : ℕ∞ω) ≤ ∞)).comp q.2 hA_cd_q
    refine le_trans (norm_iteratedFDeriv_comp_snd (hinv_cd_q.of_le (by exact_mod_cast hk))) ?_
    have hinv_on : ContDiffOn ℝ 3 (fun z : ℂ => z⁻¹) (Metric.ball 1 (1 / 2)) := fun z hz => by
      have hne : z ≠ 0 := by
        intro h0'; subst h0'; rw [Metric.mem_ball, dist_eq_norm] at hz; norm_num at hz
      exact ((contDiffAt_inv ℂ hne).restrict_scalars ℝ).contDiffWithinAt
    have hD_bd : ∀ i, 1 ≤ i → i ≤ k →
        ‖iteratedFDeriv ℝ i (fun u : Normal => lyap.nf.A (IZOf wb p u, p)) q.2‖ ≤ max 1 C_A1 ^ i := by
      intro i hi1 hik
      calc _ ≤ C_A1 * h0 := hAu_der i hi1 (le_trans hik hk)
        _ ≤ C_A1 * 1 := mul_le_mul_of_nonneg_left hh0_le (by positivity)
        _ ≤ max 1 C_A1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ max 1 C_A1 ^ i := le_self_pow₀ (le_max_left _ _) (by omega)
    have h := local_comp_C3 (g := fun z : ℂ => z⁻¹) (f := fun u : Normal => lyap.nf.A (IZOf wb p u, p))
      hk Metric.isOpen_ball hA_val_mem hinv_on hA_cd_q
      (fun i hi => hinv_bd i (le_trans hi hk) _ (Metric.ball_subset_closedBall hA_val_mem)) hD_bd
    have hfac : (k.factorial : ℝ) ≤ 6 := by interval_cases k <;> norm_num
    have hpow : max 1 C_A1 ^ k ≤ max 1 C_A1 ^ 3 := pow_le_pow_right₀ (le_max_left _ _) hk
    calc ‖iteratedFDeriv ℝ k _ q.2‖
        ≤ (k.factorial : ℝ) * Ci * max 1 C_A1 ^ k := h
      _ ≤ 6 * Ci * max 1 C_A1 ^ 3 := by gcongr
      _ = C_Ai := rfl
  exact ⟨hAu_der, hAi_bd⟩

/-- `C³` bound on `angNearOne (ARatioOf lyap wb p q.2)`: `O(h₀)`. -/
private lemma wedge_ARatio_C3_bound {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf)
    {C_A1 : ℝ} (hC_A1 : 0 < C_A1)
    (hAu_der : ∀ {p : CPar} (_ : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 →
      ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i (fun u : Normal => lyap.nf.A (IZOf wb p u, p)) q.2‖ ≤ C_A1 * h0Of wb p) :
    ∃ (C_AR C_fA : ℝ), 0 < C_AR ∧ 0 < C_fA ∧
      ∀ {p : CPar} (ok : WedgeParamOK wb lb p), C_AR * h0Of wb p ≤ 1 / 8 →
        ∀ {q : ℝ × Normal}, ‖q.2‖ ≤ 1 → ∀ k ≤ 3,
          ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal => angNearOne (ARatioOf lyap wb p x.2)) q‖ ≤ C_fA * h0Of wb p := by
  have hMA := lb.hMA
  have hcM := wb.hcM
  obtain ⟨C_ang, hC_ang, hang⟩ := angNearOne_one_add_C3_bound
  let C_AR := max (4 * lb.M_A * wb.cM) (2 * C_A1)
  refine ⟨C_AR, C_ang * C_AR, by positivity, by positivity, ?_⟩
  intro p ok hsm q hq k hk
  have hA_info := ok.hA_bounds q.2
  have hA0_lo : 1 / 2 ≤ ‖A0Of lyap wb p‖ := hA_info.2.1
  have hA0_ne : A0Of lyap wb p ≠ 0 := norm_pos_iff.mp (by linarith [hA0_lo])
  have hinv_le : ‖(A0Of lyap wb p)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have : (‖A0Of lyap wb p‖)⁻¹ ≤ ((1 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) hA0_lo
    linarith
  let f : ℝ × Normal → ℂ := fun x => ARatioOf lyap wb p x.2 - 1
  have hIZ_cd : ContDiff ℝ 3 (IZOf wb p) := (ok.hC3_and_per).1
  have hA_cd : ContDiff ℝ 3 (fun u : Normal => lyap.nf.A (IZOf wb p u, p)) :=
    contDiff_iff_contDiffAt.mpr fun u =>
      ((((lb.hA_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
        (Metric.isOpen_ball.mem_nhds (ok.hIZ_bounds u).2.2.2.1)).of_le (by norm_num)).comp u hIZ_cd.contDiffAt
  have hf_cd : ContDiff ℝ 3 f := ((hA_cd.div_const (A0Of lyap wb p)).comp contDiff_snd).sub contDiff_const
  have hfx : ‖f q‖ ≤ C_AR * h0Of wb p := by
    have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
    have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos ok.hδ_pos]; exact le_trans ok.hδ_le (min_le_left _ _)
    have hIZ0_ball : (wb.sStar p, wb.ZStar p) ∈ Metric.ball (0 : ℝ × ℝ) lb.r := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt (by rw [abs_of_pos ok.hs_pos]; linarith [ok.hs_pos, ok.hs_IZ, le_max_left (3 / 2 * wb.sStar p) ((wb.cZ + 1) * wb.sStar p)])
        (lt_of_le_of_lt (wb.hZ_bd p hv1 hδ1 ok.hsign) (by linarith [ok.hs_pos, ok.hs_IZ, le_max_right (3 / 2 * wb.sStar p) ((wb.cZ + 1) * wb.sStar p)]))
    have hIZ_ball : IZOf wb p q.2 ∈ Metric.ball (0 : ℝ × ℝ) lb.r := (ok.hIZ_bounds q.2).2.2.2.1
    have hΔ_h0 : ‖IZOf wb p q.2 - (wb.sStar p, wb.ZStar p)‖ ≤ 2 * wb.cM * h0Of wb p := by
      rw [show IZOf wb p q.2 - (wb.sStar p, wb.ZStar p) = h0Of wb p • wb.M0 p (squash2D q.2)
        from Prod.ext (by simp [IZOf]) (by simp [IZOf]),
        norm_smul, Real.norm_eq_abs, abs_of_pos ok.h0_pos]
      have hM := ((wb.M0 p).le_opNorm (squash2D q.2)).trans
        (mul_le_mul (wb.hM_bd p hv1 hδ1) (squash2D_norm_le q.2) (norm_nonneg _) wb.hcM.le)
      nlinarith [ok.h0_pos]
    have hmv := (convex_ball (0 : ℝ × ℝ) lb.r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => ((lb.hA_cd p ok.hp_r).mono Metric.ball_subset_closedBall |>.contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num))
      (fun x hx => by
        have := (lb.hA_bd p ok.hp_r x (Metric.ball_subset_closedBall hx)).2 1 (by omega)
        rwa [norm_iteratedFDeriv_one] at this)
      hIZ0_ball hIZ_ball
    rw [show f q = (lyap.nf.A (IZOf wb p q.2, p) - A0Of lyap wb p) / A0Of lyap wb p
      from by dsimp only [f, ARatioOf]; field_simp [hA0_ne], norm_div]
    have hh0p := ok.h0_pos
    calc ‖lyap.nf.A (IZOf wb p q.2, p) - A0Of lyap wb p‖ / ‖A0Of lyap wb p‖
        ≤ (lb.M_A * (2 * wb.cM * h0Of wb p)) / (1 / 2) :=
          div_le_div₀ (by positivity) (le_trans hmv (mul_le_mul_of_nonneg_left hΔ_h0 lb.hMA.le))
            (by norm_num) hA0_lo
      _ = (4 * lb.M_A * wb.cM) * h0Of wb p := by ring
      _ ≤ C_AR * h0Of wb p := mul_le_mul_of_nonneg_right (le_max_left _ _) hh0p.le
  have hfd : ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i f q‖ ≤ (C_AR * h0Of wb p) * 1 ^ i := by
    intro i hi1 hi3
    rw [one_pow, mul_one]
    have hsub : f = (fun _ : ℝ × Normal => (-(1 : ℂ))) +
        fun x : ℝ × Normal => (A0Of lyap wb p)⁻¹ * lyap.nf.A (IZOf wb p x.2, p) := by
      funext x; dsimp only [f, ARatioOf, Pi.add_apply]; rw [div_eq_inv_mul]; ring
    rw [hsub]
    have hcd_m : ContDiffAt ℝ i (fun x : ℝ × Normal => (A0Of lyap wb p)⁻¹ * lyap.nf.A (IZOf wb p x.2, p)) q :=
      (contDiff_const.mul (hA_cd.comp contDiff_snd)).contDiffAt.of_le (by exact_mod_cast hi3)
    rw [iteratedFDeriv_add_apply contDiffAt_const hcd_m,
        iteratedFDeriv_const_of_ne (by omega : i ≠ 0) (-(1 : ℂ)), Pi.zero_apply, zero_add]
    let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (A0Of lyap wb p)⁻¹
    have hL : ‖L‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound L (by norm_num) fun z => by
      simp only [L, ContinuousLinearMap.mul_apply', norm_mul]
      exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg z)
    have hl := L.norm_iteratedFDeriv_comp_left
      (((hA_cd.comp contDiff_snd).contDiffAt (x := q)).of_le (by exact_mod_cast hi3 : (i : ℕ∞ω) ≤ 3)) le_rfl
    have hsnd := norm_iteratedFDeriv_comp_snd (x := q) (hA_cd.contDiffAt.of_le (by exact_mod_cast hi3 : (i : ℕ∞ω) ≤ 3))
    calc ‖iteratedFDeriv ℝ i (fun x : ℝ × Normal => (A0Of lyap wb p)⁻¹ * lyap.nf.A (IZOf wb p x.2, p)) q‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ i (fun x : ℝ × Normal => lyap.nf.A (IZOf wb p x.2, p)) q‖ := hl
      _ ≤ 2 * (C_A1 * h0Of wb p) :=
          mul_le_mul hL (le_trans hsnd (hAu_der ok hq i hi1 hi3)) (norm_nonneg _) (by norm_num)
      _ = (2 * C_A1) * h0Of wb p := by ring
      _ ≤ C_AR * h0Of wb p := mul_le_mul_of_nonneg_right (le_max_right _ _) ok.h0_pos.le
  have h := hang f q (C_AR * h0Of wb p) 1 hf_cd (mul_pos (by positivity) ok.h0_pos) hsm le_rfl
    (fun x => (ok.hA_bounds x.2).2.2.2.2) hfx hfd k hk
  have heq : (fun x : ℝ × Normal => angNearOne (1 + f x)) =
      fun x : ℝ × Normal => angNearOne (ARatioOf lyap wb p x.2) := by
    funext x; dsimp only [f]; rw [add_sub_cancel]
  rw [heq, one_pow, mul_one] at h
  exact le_of_le_of_eq h (by ring)

/-- `C³` bound on `RValOf lyap wb p`: `O(s_*^5)`. -/
private lemma wedge_RVal_C3_bound {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf)
    {C_phi : ℝ} (hC_phi : 0 < C_phi)
    (hphi_bd : ∀ {p : CPar} (_ : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 →
      let s := wb.sStar p
      let phi : ℝ × Normal → CState := fun x =>
        (((Real.sqrt ((IZLinOf wb p x.2).1 / s) : ℝ) : ℂ) * Complex.exp (Complex.I * (x.1 : ℂ)),
         (IZLinOf wb p x.2).2 / Real.sqrt s)
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k phi q‖ ≤ C_phi) :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ {p : CPar} (ok : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 → ∀ k ≤ 3,
        ‖iteratedFDeriv ℝ k (RValOf lyap wb p) q‖ ≤ C_R * (wb.sStar p) ^ 5 := by
  have hCr0 := lb.hCr0; have hCr1 := lb.hCr1; have hCr2 := lb.hCr2; have hCr3 := lb.hCr3
  let C_rem := max (max (lb.C_r0 * 4 ^ 10) (lb.C_r1 * 4 ^ 9))
                   (max (lb.C_r2 * 4 ^ 8) (lb.C_r3 * 4 ^ 7))
  refine ⟨6 * C_rem * max 1 C_phi ^ 3, by positivity, ?_⟩
  intro p ok q hq k hk
  set s := wb.sStar p
  have hs : 0 < s := ok.hs_pos
  have hsr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  let phi : ℝ × Normal → CState := fun x =>
    (((Real.sqrt ((IZLinOf wb p x.2).1 / s) : ℝ) : ℂ) * Complex.exp (Complex.I * (x.1 : ℂ)),
     (IZLinOf wb p x.2).2 / Real.sqrt s)
  let rem_s : CState → CState := fun v => lyap.nf.rem (Real.sqrt s • v, p)
  have hev : RValOf lyap wb p =ᶠ[𝓝 q] rem_s ∘ phi := by
    filter_upwards [continuousAt_snd.tendsto.eventually (IZOf_eventuallyEq_IZLinOf wb p hq)] with x hx
    dsimp only [RValOf, toNFState, wOf, rem_s, phi, Function.comp_apply]
    refine congrArg (fun u => lyap.nf.rem (u, p)) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Complex.real_smul, hx]
      rw [← mul_assoc]; congr 1; norm_cast
      rw [← Real.sqrt_mul hs.le, mul_div_cancel₀ _ hs.ne']
    · simp only [Prod.smul_snd, smul_eq_mul, hx, mul_div_cancel₀ _ hsr.ne']
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  have hphi_norm : ‖phi q‖ < 4 := by
    have hIZ_eq : IZLinOf wb p q.2 = IZOf wb p q.2 := by
      simp [IZLinOf, IZOf, squash2D_eq_self (by linarith : ‖q.2‖ ≤ 3 / 2)]
    have h1 := (ok.hIZ_bounds q.2).2.1.2
    rw [Prod.norm_def]
    refine max_lt ?_ ?_
    · simp [phi, hIZ_eq, mul_comm Complex.I, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hdiv : (IZOf wb p q.2).1 / s ≤ 3 / 2 := (div_le_iff₀ hs).mpr h1
      calc Real.sqrt ((IZOf wb p q.2).1 / s) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ < 4 := by norm_num
    · dsimp only [phi]
      rw [Real.norm_eq_abs, hIZ_eq, abs_div, abs_of_pos hsr]
      have hsr_le : Real.sqrt s ≤ 1 := by simpa using Real.sqrt_le_sqrt ok.hs_le
      have hd2 : |h0Of wb p * (wb.M0 p (squash2D q.2)).2| ≤ (1 / 4) * s := by
        have hle : ‖(h0Of wb p • wb.M0 p (squash2D q.2)).2‖ ≤ ‖h0Of wb p • wb.M0 p (squash2D q.2)‖ := by
          rw [Prod.norm_def]; exact le_max_right _ _
        simpa [Real.norm_eq_abs, smul_eq_mul] using le_trans hle (ok.hIZ_bounds q.2).1
      have hzb := wb.hZ_bd p (le_trans ok.hv_le (min_le_left _ _))
        (by rw [abs_of_pos ok.hδ_pos]; exact le_trans ok.hδ_le (min_le_left _ _)) ok.hsign
      calc |(IZOf wb p q.2).2| / Real.sqrt s
          ≤ (wb.cZ * s + (1 / 4) * s) / Real.sqrt s :=
            div_le_div_of_nonneg_right (by dsimp only [IZOf]; linarith [abs_add_le (wb.ZStar p) (h0Of wb p * (wb.M0 p (squash2D q.2)).2)]) hsr.le
        _ = wb.cZ * Real.sqrt s + (1 / 4) * Real.sqrt s := by
            have hnum : wb.cZ * s + 1 / 4 * s = (wb.cZ * Real.sqrt s + 1 / 4 * Real.sqrt s) * Real.sqrt s := by
              rw [add_mul, mul_assoc, Real.mul_self_sqrt hs.le, mul_assoc, Real.mul_self_sqrt hs.le]
            rw [hnum, mul_div_cancel_right₀ _ hsr.ne']
        _ < 4 := by linarith [ok.hZ_over_sqrt, hsr_le]
  have hmem_ball : ∀ v ∈ Metric.ball (0 : CState) 4, Real.sqrt s • v ∈ Metric.ball (0 : CState) lb.r := by
    intro v hv; rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsr]
    have hlt : Real.sqrt s * ‖v‖ < Real.sqrt s * 4 := mul_lt_mul_of_pos_left hv hsr
    linarith [ok.hs_small_r]
  have hrem_on : ContDiffOn ℝ 3 rem_s (Metric.ball 0 4) := fun v hv => by
    have hsm := ((lb.hrem_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
      (Metric.isOpen_ball.mem_nhds (hmem_ball v hv))
    exact ((hsm.of_le (by norm_num)).comp v ((contDiffAt_const (c := Real.sqrt s)).smul contDiffAt_id)).contDiffWithinAt
  have hI_pos_q : 0 < (IZLinOf wb p q.2).1 / s := by
    have hIZ_eq : IZLinOf wb p q.2 = IZOf wb p q.2 := by
      simp [IZLinOf, IZOf, squash2D_eq_self (by linarith : ‖q.2‖ ≤ 3 / 2)]
    rw [hIZ_eq]; exact div_pos (lt_of_lt_of_le (mul_pos (by norm_num) hs) (ok.hIZ_bounds q.2).2.1.1) hs
  have hphi_cd : ContDiffAt ℝ 3 phi q := by
    have hIn : ContDiffAt ℝ 3 (fun x : ℝ × Normal => (IZLinOf wb p x.2).1 / s) q :=
      ((contDiff_const.add (contDiff_const.mul (contDiff_fst.comp (wb.M0 p).contDiff))).div_const s).contDiffAt.comp q contDiff_snd.contDiffAt
    have hZn : ContDiffAt ℝ 3 (fun x : ℝ × Normal => (IZLinOf wb p x.2).2 / Real.sqrt s) q :=
      ((contDiff_const.add (contDiff_const.mul (contDiff_snd.comp (wb.M0 p).contDiff))).div_const (Real.sqrt s)).contDiffAt.comp q contDiff_snd.contDiffAt
    have h1 : ContDiffAt ℝ 3 (fun x : ℝ × Normal =>
        ((Real.sqrt ((IZLinOf wb p x.2).1 / s) : ℝ) : ℂ) * Complex.exp (Complex.I * (x.1 : ℂ))) q :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp q
        ((Real.contDiffAt_sqrt hI_pos_q.ne').comp q hIn)).mul
      ((Complex.contDiff_exp.comp ((contDiff_const (c := Complex.I)).mul Complex.ofRealCLM.contDiff)).contDiffAt.comp q contDiff_fst.contDiffAt)
    exact h1.prodMk hZn
  have hrem_der : ∀ j ≤ k, ‖iteratedFDeriv ℝ j rem_s (phi q)‖ ≤ C_rem * s ^ 5 := by
    intro j hj
    have hj3 : j ≤ 3 := le_trans hj hk
    have hv_cl : Real.sqrt s • phi q ∈ Metric.closedBall (0 : CState) lb.r :=
      Metric.ball_subset_closedBall (hmem_ball (phi q) (by simpa [Metric.mem_ball, dist_zero_right] using hphi_norm))
    have hv_n : ‖Real.sqrt s • phi q‖ ≤ 4 * Real.sqrt s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsr]; nlinarith [hphi_norm]
    have hsm_cd : ContDiffAt ℝ j (fun v => lyap.nf.rem (v, p)) (Real.sqrt s • phi q) :=
      (((lb.hrem_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hmem_ball (phi q) (by simpa [Metric.mem_ball, dist_zero_right] using hphi_norm)))).of_le
        (by exact_mod_cast (Nat.le_trans hj3 (by decide : 3 ≤ 4)))
    have hsc := iteratedFDeriv_comp_smul_bound hsr (g := fun v => lyap.nf.rem (v, p)) (x := phi q) (k := j) hsm_cd
    have hsr10 : (Real.sqrt s) ^ 10 = s ^ 5 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt hs.le]
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]
      calc ‖lyap.nf.rem (Real.sqrt s • phi q, p)‖
          ≤ lb.C_r0 * ‖Real.sqrt s • phi q‖ ^ 10 := lb.hrem0 p ok.hp_r _ hv_cl
        _ ≤ lb.C_r0 * (4 * Real.sqrt s) ^ 10 := by gcongr
        _ = (lb.C_r0 * 4 ^ 10) * s ^ 5 := by rw [mul_pow, hsr10]; ring
        _ ≤ C_rem * s ^ 5 := by gcongr; exact le_trans (le_max_left _ _) (le_max_left _ _)
    · calc _ ≤ Real.sqrt s ^ 1 * (lb.C_r1 * ‖Real.sqrt s • phi q‖ ^ 9) :=
            le_trans hsc (mul_le_mul_of_nonneg_left (lb.hrem1 p ok.hp_r _ hv_cl) (by positivity))
        _ ≤ Real.sqrt s ^ 1 * (lb.C_r1 * (4 * Real.sqrt s) ^ 9) := by gcongr
        _ = (lb.C_r1 * 4 ^ 9) * s ^ 5 := by
            rw [pow_one, mul_pow, show Real.sqrt s * (lb.C_r1 * (4 ^ 9 * Real.sqrt s ^ 9)) =
              lb.C_r1 * 4 ^ 9 * Real.sqrt s ^ 10 by ring, hsr10]
        _ ≤ C_rem * s ^ 5 := by gcongr; exact le_trans (le_max_right _ _) (le_max_left _ _)
    · calc _ ≤ Real.sqrt s ^ 2 * (lb.C_r2 * ‖Real.sqrt s • phi q‖ ^ 8) :=
            le_trans hsc (mul_le_mul_of_nonneg_left (lb.hrem2 p ok.hp_r _ hv_cl) (by positivity))
        _ ≤ Real.sqrt s ^ 2 * (lb.C_r2 * (4 * Real.sqrt s) ^ 8) := by gcongr
        _ = (lb.C_r2 * 4 ^ 8) * s ^ 5 := by
            rw [mul_pow, show Real.sqrt s ^ 2 * (lb.C_r2 * (4 ^ 8 * Real.sqrt s ^ 8)) =
              lb.C_r2 * 4 ^ 8 * Real.sqrt s ^ 10 by ring, hsr10]
        _ ≤ C_rem * s ^ 5 := by gcongr; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · calc _ ≤ Real.sqrt s ^ 3 * (lb.C_r3 * ‖Real.sqrt s • phi q‖ ^ 7) :=
            le_trans hsc (mul_le_mul_of_nonneg_left (lb.hrem3 p ok.hp_r _ hv_cl) (by positivity))
        _ ≤ Real.sqrt s ^ 3 * (lb.C_r3 * (4 * Real.sqrt s) ^ 7) := by gcongr
        _ = (lb.C_r3 * 4 ^ 7) * s ^ 5 := by
            rw [mul_pow, show Real.sqrt s ^ 3 * (lb.C_r3 * (4 ^ 7 * Real.sqrt s ^ 7)) =
              lb.C_r3 * 4 ^ 7 * Real.sqrt s ^ 10 by ring, hsr10]
        _ ≤ C_rem * s ^ 5 := by gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h := local_comp_C3 hk Metric.isOpen_ball (by simpa [Metric.mem_ball, dist_zero_right] using hphi_norm)
    hrem_on hphi_cd hrem_der (fun i hi1 hik =>
      le_trans (hphi_bd ok hq i (le_trans hik hk))
        (le_trans (le_max_right 1 C_phi) (le_self_pow₀ (le_max_left _ _) (by omega))))
  have hfac : (k.factorial : ℝ) ≤ 6 := by interval_cases k <;> norm_num
  have hpow : max 1 C_phi ^ k ≤ max 1 C_phi ^ 3 := pow_le_pow_right₀ (le_max_left _ _) hk
  calc ‖iteratedFDeriv ℝ k (rem_s ∘ phi) q‖
      ≤ (k.factorial : ℝ) * (C_rem * s ^ 5) * max 1 C_phi ^ k := h
    _ ≤ 6 * (C_rem * s ^ 5) * max 1 C_phi ^ 3 := by gcongr
    _ = (6 * C_rem * max 1 C_phi ^ 3) * s ^ 5 := by ring

/-- `C³` bound on `angNearOne (1 + remRatioOf lyap wb p)`: `O(δ^6 s_*^4 √s_*)`. -/
private lemma wedge_remRatio_C3_bound {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf)
    {C_wi C_Ai C_R : ℝ} (hC_wi : 0 < C_wi) (hC_Ai : 0 < C_Ai) (hC_R : 0 < C_R)
    (hwi_bd : ∀ {p : CPar} (_ : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 →
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal =>
        (((Real.sqrt ((IZLinOf wb p x.2).1 / wb.sStar p))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (x.1 : ℂ)))) q‖ ≤ C_wi)
    (hAi_bd : ∀ {p : CPar} (_ : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 →
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal => (lyap.nf.A (IZOf wb p x.2, p))⁻¹) q‖ ≤ C_Ai)
    (hR_bd : ∀ {p : CPar} (_ : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 →
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (RValOf lyap wb p) q‖ ≤ C_R * (wb.sStar p) ^ 5) :
    ∃ (C_RR C_fR : ℝ), 0 < C_RR ∧ 0 < C_fR ∧
      ∀ {p : CPar} (ok : WedgeParamOK wb lb p),
        C_RR * p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) ≤ 1 / 8 →
        ∀ {q : ℝ × Normal}, ‖q.2‖ ≤ 1 → ∀ k ≤ 3,
          ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal => angNearOne (1 + remRatioOf lyap wb p x)) q‖ ≤
            C_fR * p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) := by
  obtain ⟨C_ang, hC_ang, hang⟩ := angNearOne_one_add_C3_bound
  let C_RR := 64 * C_R * C_wi * C_Ai
  refine ⟨C_RR, C_ang * C_RR, by positivity, by positivity, ?_⟩
  intro p ok hsm q hq k hk
  set s := wb.sStar p
  have hs : 0 < s := ok.hs_pos
  have hδ : 0 < p.2 := ok.hδ_pos
  have hsr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hε_pos : 0 < C_RR * p.2 ^ 6 * s ^ 4 * Real.sqrt s := by positivity
  let wi : ℝ × Normal → ℂ := fun x =>
    (((Real.sqrt ((IZLinOf wb p x.2).1 / s))⁻¹ : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (x.1 : ℂ)))
  let Ainv : ℝ × Normal → ℂ := fun x => (lyap.nf.A (IZOf wb p x.2, p))⁻¹
  have hreg := ok.hC3_and_per
  have hR_cd : ContDiff ℝ 3 (RValOf lyap wb p) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ContDiffAt.comp (g := fun v : CState => lyap.nf.rem (v, p)) (f := toNFState wb p) x
        ((((lb.hrem_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
          (Metric.isOpen_ball.mem_nhds ((ok.hIZ_bounds x.2).2.2.2.2.2 x.1))).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
        hreg.2.2.1.contDiffAt
  have hA_cd : ContDiff ℝ 3 (fun x : ℝ × Normal => lyap.nf.A (IZOf wb p x.2, p)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ContDiffAt.comp (g := fun y : ℝ × ℝ => lyap.nf.A (y, p)) (f := fun z : ℝ × Normal => IZOf wb p z.2) x
        ((((lb.hA_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
          (Metric.isOpen_ball.mem_nhds (ok.hIZ_bounds x.2).2.2.2.1)).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
        (hreg.1.comp contDiff_snd).contDiffAt
  have hAinv_cd : ContDiff ℝ 3 Ainv := contDiff_iff_contDiffAt.mpr fun x =>
    ((contDiffAt_inv ℝ (norm_pos_iff.mp (by linarith [(ok.hA_bounds x.2).2.2.2.1]))).of_le
      (by simp : (3 : ℕ∞ω) ≤ ∞)).comp x hA_cd.contDiffAt
  have hrr_cd : ContDiff ℝ 3 (remRatioOf lyap wb p) := by
    have hwA_ne : ∀ x : ℝ × Normal, wOf wb p x * lyap.nf.A (IZOf wb p x.2, p) ≠ 0 := fun x => by
      have hw_ne : wOf wb p x ≠ 0 := by
        rw [← norm_pos_iff]
        have hIp := lt_of_lt_of_le (mul_pos (by norm_num) hs) (ok.hIZ_bounds x.2).2.1.1
        simp [wOf, mul_comm Complex.I, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hIp
      exact mul_ne_zero hw_ne (norm_pos_iff.mp (by linarith [(ok.hA_bounds x.2).2.2.2.1]))
    have hnum : ContDiff ℝ 3 (fun x => ((p.2 ^ 6 : ℝ) : ℂ) * (RValOf lyap wb p x).1) :=
      contDiff_const.mul (contDiff_fst.comp hR_cd)
    have hinv : ContDiff ℝ 3 (fun x => (wOf wb p x * lyap.nf.A (IZOf wb p x.2, p))⁻¹) :=
      contDiff_iff_contDiffAt.mpr fun x =>
        ((contDiffAt_inv ℝ (hwA_ne x)).of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).comp x (hreg.2.1.mul hA_cd).contDiffAt
    have heq : remRatioOf lyap wb p = fun x => (((p.2 ^ 6 : ℝ) : ℂ) * (RValOf lyap wb p x).1) *
        (wOf wb p x * lyap.nf.A (IZOf wb p x.2, p))⁻¹ := funext fun x => by unfold remRatioOf; rw [div_eq_mul_inv]
    rw [heq]; exact hnum.mul hinv
  have hrr_bd : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (remRatioOf lyap wb p) q‖ ≤
      C_RR * p.2 ^ 6 * s ^ 4 * Real.sqrt s := by
    intro j hj
    have hev : remRatioOf lyap wb p =ᶠ[𝓝 q]
        fun x => (p.2 ^ 6 / Real.sqrt s) • (((RValOf lyap wb p x).1 * wi x) * Ainv x) := by
      filter_upwards [continuousAt_snd.tendsto.eventually (IZOf_eventuallyEq_IZLinOf wb p hq)] with x hx
      unfold remRatioOf; dsimp only [wi, Ainv, wOf]
      rw [hx, Complex.real_smul, div_eq_mul_inv, mul_inv]
      have hsq_eq : ((Real.sqrt (IZLinOf wb p x.2).1 : ℝ) : ℂ)⁻¹ =
          ((Real.sqrt s : ℝ) : ℂ)⁻¹ * (((Real.sqrt ((IZLinOf wb p x.2).1 / s))⁻¹ : ℝ) : ℂ) := by
        norm_cast; rw [← mul_inv, ← Real.sqrt_mul hs.le, mul_div_cancel₀ _ hs.ne']
      rw [mul_inv, hsq_eq, ← Complex.exp_neg]; push_cast; ring
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    have hI_pos_q : 0 < (IZLinOf wb p q.2).1 / s := by
      have hIZ_eq : IZLinOf wb p q.2 = IZOf wb p q.2 := by
        simp [IZLinOf, IZOf, squash2D_eq_self (by linarith : ‖q.2‖ ≤ 3 / 2)]
      rw [hIZ_eq]; exact div_pos (lt_of_lt_of_le (mul_pos (by norm_num) hs) (ok.hIZ_bounds q.2).2.1.1) hs
    have hwi_cd : ContDiffAt ℝ 3 wi q :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp q
        (((Real.contDiffAt_sqrt hI_pos_q.ne').inv (Real.sqrt_pos.mpr hI_pos_q).ne').comp q
          (((contDiff_const.add (contDiff_const.mul (contDiff_fst.comp (wb.M0 p).contDiff))).div_const s).contDiffAt.comp
            q contDiff_snd.contDiffAt))).mul
        ((Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff).neg).contDiffAt.comp q contDiff_fst.contDiffAt)
    have hR1_cd : ContDiffAt ℝ 3 (fun x => (RValOf lyap wb p x).1) q := (contDiff_fst.comp hR_cd).contDiffAt
    have hR1_bd : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun x => (RValOf lyap wb p x).1) q‖ ≤ C_R * s ^ 5 := fun i hi => by
      have hlin := (ContinuousLinearMap.fst ℝ ℂ ℝ).norm_iteratedFDeriv_comp_left
        (hR_cd.contDiffAt (x := q) |>.of_le (by exact_mod_cast hi : (i : ℕ∞ω) ≤ 3)) le_rfl
      change ‖iteratedFDeriv ℝ i ((ContinuousLinearMap.fst ℝ ℂ ℝ) ∘ RValOf lyap wb p) q‖ ≤ C_R * s ^ 5
      exact le_trans hlin (by
        calc ‖ContinuousLinearMap.fst ℝ ℂ ℝ‖ * ‖iteratedFDeriv ℝ i (RValOf lyap wb p) q‖
            ≤ 1 * (C_R * s ^ 5) := mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ ℂ ℝ) (hR_bd ok hq i hi) (norm_nonneg _) zero_le_one
          _ = C_R * s ^ 5 := one_mul _)
    have hm1 : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun x => (RValOf lyap wb p x).1 * wi x) q‖ ≤ 8 * (C_R * s ^ 5) * C_wi :=
      fun i hi => local_mul_C3 (by positivity) hC_wi.le hR1_cd hwi_cd hR1_bd (hwi_bd ok hq) hi
    have hm2 : ‖iteratedFDeriv ℝ j (fun x => ((RValOf lyap wb p x).1 * wi x) * Ainv x) q‖ ≤
        8 * (8 * (C_R * s ^ 5) * C_wi) * C_Ai :=
      local_mul_C3 (by positivity) hC_Ai.le (hR1_cd.mul hwi_cd) hAinv_cd.contDiffAt hm1 (hAi_bd ok hq) hj
    have hsc := norm_iteratedFDeriv_const_smul_le (x := q) (p.2 ^ 6 / Real.sqrt s)
      (((hR1_cd.mul hwi_cd).mul hAinv_cd.contDiffAt).of_le (by exact_mod_cast hj))
    rw [abs_of_pos (div_pos (pow_pos hδ 6) hsr)] at hsc
    calc ‖iteratedFDeriv ℝ j _ q‖
        ≤ (p.2 ^ 6 / Real.sqrt s) * (8 * (8 * (C_R * s ^ 5) * C_wi) * C_Ai) :=
          le_trans hsc (mul_le_mul_of_nonneg_left hm2 (div_pos (pow_pos hδ 6) hsr).le)
      _ = C_RR * p.2 ^ 6 * s ^ 4 * Real.sqrt s := by
          have hs5 : s ^ 5 = s ^ 4 * (Real.sqrt s * Real.sqrt s) := by rw [Real.mul_self_sqrt hs.le]; ring
          dsimp only [C_RR]; rw [hs5]; field_simp [hsr.ne']; ring
  have h := hang (remRatioOf lyap wb p) q (C_RR * p.2 ^ 6 * s ^ 4 * Real.sqrt s) 1
    hrr_cd hε_pos hsm le_rfl (fun x => (ok.hrem_ratio_le x).2)
    (by simpa [norm_iteratedFDeriv_zero] using hrr_bd 0 (by omega))
    (fun i hi1 hi3 => by simpa [one_pow] using hrr_bd i hi3) k hk
  rw [one_pow, mul_one] at h
  exact le_of_le_of_eq h (by ring)

/-- `C³` bound on `g1EqOf lyap wb p`: `O(δ^2 h₀)`. -/
private lemma wedge_g1Eq_C3_bound {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf) :
    ∃ C_gE : ℝ, 0 < C_gE ∧
      ∀ {p : CPar} (ok : WedgeParamOK wb lb p),
        ‖(wb.sStar p, wb.ZStar p)‖ ≤ lb.r / 3 →
        h0Of wb p * wb.cM ≤ lb.r / 4 →
        ∀ {q : ℝ × Normal}, ‖q.2‖ ≤ 1 → ∀ k ≤ 3,
          ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal => g1EqOf lyap wb p x.2) q‖ ≤
            C_gE * p.2 ^ 2 * h0Of wb p := by
  have hcM := wb.hcM; have hcMinv := wb.hcMinv
  have hMC := lb.hMC; have hMB := lb.hMB; have hr := lb.hr
  let M_F : ℝ := max (lb.M_C * (lb.r + 3)) lb.M_B
  let C_gE : ℝ := wb.cMinv * (M_F * max 1 (lb.r / 4) * wb.cM ^ 2)
  refine ⟨C_gE, by positivity, ?_⟩
  intro p ok hsz_third hh0_r q hq k hk
  set s := wb.sStar p
  set z := wb.ZStar p
  set h0 := h0Of wb p
  have hs : 0 < s := ok.hs_pos
  have hh0 : 0 < h0 := ok.h0_pos
  have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
  have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos ok.hδ_pos]; exact le_trans ok.hδ_le (min_le_left _ _)
  set dC_I := fderiv ℝ lyap.nf.C1 ((s, z), p) ((1, 0), 0)
  set dC_Z := fderiv ℝ lyap.nf.C1 ((s, z), p) ((0, 1), 0)
  set dB_I := fderiv ℝ lyap.nf.B1 ((s, z), p) ((1, 0), 0)
  set dB_Z := fderiv ℝ lyap.nf.B1 ((s, z), p) ((0, 1), 0)
  let F0 : Normal → Normal := fun Δ =>
    ((s + Δ.1) * lyap.nf.C1 ((s + Δ.1, z + Δ.2), p) - s * (dC_I * Δ.1 + dC_Z * Δ.2),
     lyap.nf.B1 ((s + Δ.1, z + Δ.2), p) - (dB_I * Δ.1 + dB_Z * Δ.2))
  let L_C : Normal →L[ℝ] ℝ := (s * dC_I) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (s * dC_Z) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let L_B : Normal →L[ℝ] ℝ := dB_I • ContinuousLinearMap.fst ℝ ℝ ℝ +
    dB_Z • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hR : 0 < lb.r / 2 := half_pos lb.hr
  have hmem_open : ∀ Δ ∈ Metric.closedBall (0 : Normal) (lb.r / 2),
      (s + Δ.1, z + Δ.2) ∈ Metric.ball (0 : ℝ × ℝ) lb.r := by
    intro Δ hΔ; rw [Metric.mem_closedBall, dist_zero_right] at hΔ
    rw [Metric.mem_ball, dist_zero_right]
    change ‖(s, z) + Δ‖ < lb.r
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  have hC_shift : ∀ Δ ∈ Metric.closedBall (0 : Normal) (lb.r / 2),
      ContDiffAt ℝ 3 (fun v : Normal => lyap.nf.C1 ((s + v.1, z + v.2), p)) Δ := fun Δ hΔ =>
    ContDiffAt.comp (g := fun y : ℝ × ℝ => lyap.nf.C1 (y, p)) (f := fun v : Normal => (s + v.1, z + v.2)) Δ
      ((((lb.hC_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hmem_open Δ hΔ))).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
      ((contDiffAt_const.add contDiffAt_fst).prodMk (contDiffAt_const.add contDiffAt_snd))
  have hB_shift : ∀ Δ ∈ Metric.closedBall (0 : Normal) (lb.r / 2),
      ContDiffAt ℝ 3 (fun v : Normal => lyap.nf.B1 ((s + v.1, z + v.2), p)) Δ := fun Δ hΔ =>
    ContDiffAt.comp (g := fun y : ℝ × ℝ => lyap.nf.B1 (y, p)) (f := fun v : Normal => (s + v.1, z + v.2)) Δ
      ((((lb.hB_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hmem_open Δ hΔ))).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
      ((contDiffAt_const.add contDiffAt_fst).prodMk (contDiffAt_const.add contDiffAt_snd))
  have hF0_cd : ContDiffOn ℝ 3 F0 (Metric.closedBall 0 (lb.r / 2)) := fun Δ hΔ => by
    have h1a : ContDiffAt ℝ 3 (fun v : Normal => (s + v.1) * lyap.nf.C1 ((s + v.1, z + v.2), p)) Δ :=
      (contDiffAt_const.add contDiffAt_fst).mul (hC_shift Δ hΔ)
    have h1b : ContDiffAt ℝ 3 (fun v : Normal => s * (dC_I * v.1 + dC_Z * v.2)) Δ :=
      contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_fst).add (contDiffAt_const.mul contDiffAt_snd))
    have h2b : ContDiffAt ℝ 3 (fun v : Normal => dB_I * v.1 + dB_Z * v.2) Δ :=
      (contDiffAt_const.mul contDiffAt_fst).add (contDiffAt_const.mul contDiffAt_snd)
    exact ((h1a.sub h1b).prodMk ((hB_shift Δ hΔ).sub h2b)).contDiffWithinAt
  have hsolC := wb.hsolC p hv1 hδ1
  have hsolB := wb.hsolB p hv1 hδ1
  have hF0_0 : F0 0 = 0 := Prod.ext (by simp [F0, hsolC, s, z]) (by simp [F0, hsolB, s, z])
  have hDF0_0 : fderiv ℝ F0 0 = 0 := by
    have h0_ball : (s, z) ∈ Metric.ball (0 : ℝ × ℝ) lb.r := by
      simpa using hmem_open 0 (Metric.mem_closedBall_self hR.le)
    have hshift : HasFDerivAt (fun Δ : Normal => ((s + Δ.1, z + Δ.2), p))
        ((ContinuousLinearMap.id ℝ Normal).prod (0 : Normal →L[ℝ] CPar)) 0 := by
      have h1 : HasFDerivAt (fun Δ : Normal => (s + Δ.1, z + Δ.2)) (ContinuousLinearMap.id ℝ Normal) 0 :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_add s).prodMk
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_add z) |>.congr_fderiv
          (ContinuousLinearMap.ext fun v => by simp)
      exact h1.prodMk (hasFDerivAt_const p (0 : Normal))
    have hC_sl : HasFDerivAt (fun Δ : Normal => lyap.nf.C1 ((s + Δ.1, z + Δ.2), p))
        (dC_I • ContinuousLinearMap.fst ℝ ℝ ℝ + dC_Z • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
      have htot : HasFDerivAt lyap.nf.C1 (fderiv ℝ lyap.nf.C1 ((s, z), p)) ((s + (0 : Normal).1, z + (0 : Normal).2), p) := by
        simpa using ((lb.hC_tot p ok.hp_r (s, z) (Metric.ball_subset_closedBall h0_ball)).differentiableAt (by norm_num)).hasFDerivAt
      refine (htot.comp (0 : Normal) hshift).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply,
        add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      have hsp : (v, (0 : CPar)) = v.1 • ((1, 0), 0) + v.2 • ((0, 1), 0) := by ext <;> simp
      rw [hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have hB_sl : HasFDerivAt (fun Δ : Normal => lyap.nf.B1 ((s + Δ.1, z + Δ.2), p)) L_B 0 := by
      have htot : HasFDerivAt lyap.nf.B1 (fderiv ℝ lyap.nf.B1 ((s, z), p)) ((s + (0 : Normal).1, z + (0 : Normal).2), p) := by
        simpa using ((lb.hB_tot p ok.hp_r (s, z) (Metric.ball_subset_closedBall h0_ball)).differentiableAt (by norm_num)).hasFDerivAt
      refine (htot.comp (0 : Normal) hshift).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [L_B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply,
        add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      have hsp : (v, (0 : CPar)) = v.1 • ((1, 0), 0) + v.2 • ((0, 1), 0) := by ext <;> simp
      rw [hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have h1 : HasFDerivAt (fun Δ : Normal => (s + Δ.1) * lyap.nf.C1 ((s + Δ.1, z + Δ.2), p) - L_C Δ)
        (0 : Normal →L[ℝ] ℝ) 0 := by
      have hfst : HasFDerivAt (fun Δ : Normal => s + Δ.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
        ((hasFDerivAt_const s (0 : Normal)).add
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0 : Normal)))).congr_fderiv
          (ContinuousLinearMap.ext fun v => by simp)
      exact ((hfst.mul hC_sl).sub L_C.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => by
        simp [L_C, hsolC, s, z]; ring)
    have h2 : HasFDerivAt (fun Δ : Normal => lyap.nf.B1 ((s + Δ.1, z + Δ.2), p) - L_B Δ)
        (0 : Normal →L[ℝ] ℝ) 0 :=
      (hB_sl.sub L_B.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
    have hp := (h1.prodMk h2).fderiv
    have hF0_def : (fun x : Normal =>
        ((s + x.1) * lyap.nf.C1 ((s + x.1, z + x.2), p) - L_C x,
         lyap.nf.B1 ((s + x.1, z + x.2), p) - L_B x)) = F0 :=
      funext fun x => Prod.ext (by simp [F0, L_C]; ring) (by simp [F0, L_B])
    rw [hF0_def] at hp
    rw [hp]; ext v <;> simp
  have hF0_23 : ∀ j, j = 2 ∨ j = 3 → ∀ Δ ∈ Metric.closedBall (0 : Normal) (lb.r / 2),
      ‖iteratedFDeriv ℝ j F0 Δ‖ ≤ M_F := by
    intro j hj Δ hΔ
    have hj3 : j ≤ 3 := by rcases hj with rfl | rfl <;> omega
    have hΔ_b : (s + Δ.1, z + Δ.2) ∈ Metric.closedBall (0 : ℝ × ℝ) lb.r :=
      Metric.ball_subset_closedBall (hmem_open Δ hΔ)
    have hC_der : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun v : Normal => lyap.nf.C1 ((s + v.1, z + v.2), p)) Δ‖ ≤ lb.M_C := by
      intro i hi
      have htr := norm_iteratedFDeriv_comp_add_left_eq (fun x : ℝ × ℝ => lyap.nf.C1 (x, p)) (s, z) Δ i
      have heq : (fun v : Normal => lyap.nf.C1 ((s + v.1, z + v.2), p)) =
          fun v : ℝ × ℝ => lyap.nf.C1 ((s, z) + v, p) := rfl
      rw [heq, htr]
      exact lb.hC_bd p ok.hp_r _ hΔ_b i hi
    have hB_der : ‖iteratedFDeriv ℝ j (fun v : Normal => lyap.nf.B1 ((s + v.1, z + v.2), p)) Δ‖ ≤ lb.M_B := by
      have htr := norm_iteratedFDeriv_comp_add_left_eq (fun x : ℝ × ℝ => lyap.nf.B1 (x, p)) (s, z) Δ j
      have heq : (fun v : Normal => lyap.nf.B1 ((s + v.1, z + v.2), p)) =
          fun v : ℝ × ℝ => lyap.nf.B1 ((s, z) + v, p) := rfl
      rw [heq, htr]
      exact lb.hB_bd p ok.hp_r _ hΔ_b j hj3
    have h1_cd : ContDiffAt ℝ j (fun v : Normal => (s + v.1) * lyap.nf.C1 ((s + v.1, z + v.2), p)) Δ :=
      ((contDiffAt_const.add contDiffAt_fst).mul (hC_shift Δ hΔ)).of_le (by exact_mod_cast hj3)
    have hf1_eq : iteratedFDeriv ℝ j (fun v : Normal => (s + v.1) * lyap.nf.C1 ((s + v.1, z + v.2), p) - L_C v) Δ =
        iteratedFDeriv ℝ j (fun v : Normal => (s + v.1) * lyap.nf.C1 ((s + v.1, z + v.2), p)) Δ := by
      have hL0 : iteratedFDeriv ℝ j (fun v : Normal => (-L_C) v) Δ = 0 := by
        simpa using (norm_iteratedFDeriv_const_add_clm_eq (0 : ℝ) (-L_C) Δ).2 j (by rcases hj with rfl | rfl <;> omega)
      have hcdL : ContDiffAt ℝ j (fun v : Normal => (-L_C) v) Δ :=
        (-L_C).contDiff.contDiffAt.of_le (by simp : (j : ℕ∞ω) ≤ ∞)
      rw [show (fun v => _ - L_C v) = (fun v => (s + v.1) * lyap.nf.C1 ((s + v.1, z + v.2), p)) + fun v => (-L_C) v from rfl,
          iteratedFDeriv_add_apply h1_cd hcdL, hL0, add_zero]
    have hf2_eq : iteratedFDeriv ℝ j (fun v : Normal => lyap.nf.B1 ((s + v.1, z + v.2), p) - L_B v) Δ =
        iteratedFDeriv ℝ j (fun v : Normal => lyap.nf.B1 ((s + v.1, z + v.2), p)) Δ := by
      have hL0 : iteratedFDeriv ℝ j (fun v : Normal => (-L_B) v) Δ = 0 := by
        simpa using (norm_iteratedFDeriv_const_add_clm_eq (0 : ℝ) (-L_B) Δ).2 j (by rcases hj with rfl | rfl <;> omega)
      have hcdL : ContDiffAt ℝ j (fun v : Normal => (-L_B) v) Δ :=
        (-L_B).contDiff.contDiffAt.of_le (by simp : (j : ℕ∞ω) ≤ ∞)
      rw [show (fun v => _ - L_B v) = (fun v => lyap.nf.B1 ((s + v.1, z + v.2), p)) + fun v => (-L_B) v from rfl,
          iteratedFDeriv_add_apply ((hB_shift Δ hΔ).of_le (by exact_mod_cast hj3)) hcdL, hL0, add_zero]
    have hprod_le : ‖iteratedFDeriv ℝ j (fun v : Normal => (s + v.1) * lyap.nf.C1 ((s + v.1, z + v.2), p)) Δ‖ ≤
        lb.M_C * (lb.r + 3) := by
      have haff_lin := norm_iteratedFDeriv_const_add_clm_eq s (ContinuousLinearMap.fst ℝ ℝ ℝ) Δ
      have hC_ball : ∀ v ∈ Metric.ball Δ (lb.r / 7),
          (s + v.1, z + v.2) ∈ Metric.ball (0 : ℝ × ℝ) lb.r := fun v hv => by
        rw [Metric.mem_ball, dist_eq_norm] at hv
        rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_closedBall, dist_zero_right] at hΔ
        change ‖(s, z) + v‖ < lb.r
        have h1 : ‖v‖ ≤ ‖v - Δ‖ + ‖Δ‖ := by simpa using norm_add_le (v - Δ) Δ
        have h2 : ‖(s, z) + v‖ ≤ ‖(s, z)‖ + ‖v‖ := norm_add_le _ _
        linarith
      have hlin_on : ContDiffOn ℝ 3 (fun v : Normal => s + v.1) (Metric.ball Δ (lb.r / 7)) :=
        (contDiff_const.add contDiff_fst).contDiffOn
      have hC_on : ContDiffOn ℝ 3 (fun v : Normal => lyap.nf.C1 ((s + v.1, z + v.2), p))
          (Metric.ball Δ (lb.r / 7)) := fun v hv =>
        (ContDiffAt.comp (g := fun y : ℝ × ℝ => lyap.nf.C1 (y, p)) (f := fun w : Normal => (s + w.1, z + w.2)) v
          ((((lb.hC_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
            (Metric.isOpen_ball.mem_nhds (hC_ball v hv))).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
          ((contDiffAt_const.add contDiffAt_fst).prodMk (contDiffAt_const.add contDiffAt_snd))).contDiffWithinAt
      have hmemΔ : Δ ∈ Metric.ball Δ (lb.r / 7) := Metric.mem_ball_self (by positivity)
      have hsum := norm_iteratedFDerivWithin_mul_le hlin_on hC_on Metric.isOpen_ball.uniqueDiffOn
        hmemΔ (by exact_mod_cast hj3 : (j : ℕ∞ω) ≤ 3)
      rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hmemΔ] at hsum
      have hs_Δ : |s + Δ.1| ≤ lb.r := by
        have h1 : ‖(s + Δ.1, z + Δ.2)‖ ≤ lb.r := by simpa [Metric.mem_closedBall, dist_zero_right] using hΔ_b
        have h2 : |s + Δ.1| ≤ ‖(s + Δ.1, z + Δ.2)‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
        exact le_trans h2 h1
      have hD0 : ‖iteratedFDerivWithin ℝ 0 (fun v : Normal => s + v.1) (Metric.ball Δ (lb.r / 7)) Δ‖ ≤ lb.r := by
        rw [iteratedFDerivWithin_of_isOpen 0 Metric.isOpen_ball hmemΔ, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        exact hs_Δ
      have hD1 : ‖iteratedFDerivWithin ℝ 1 (fun v : Normal => s + v.1) (Metric.ball Δ (lb.r / 7)) Δ‖ ≤ 1 := by
        rw [iteratedFDerivWithin_of_isOpen 1 Metric.isOpen_ball hmemΔ]
        change ‖iteratedFDeriv ℝ 1 (fun y : Normal => s + ContinuousLinearMap.fst ℝ ℝ ℝ y) Δ‖ ≤ 1
        rw [haff_lin.1]; exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
      have hD2 : ‖iteratedFDerivWithin ℝ 2 (fun v : Normal => s + v.1) (Metric.ball Δ (lb.r / 7)) Δ‖ = 0 := by
        rw [iteratedFDerivWithin_of_isOpen 2 Metric.isOpen_ball hmemΔ]
        change ‖iteratedFDeriv ℝ 2 (fun y : Normal => s + ContinuousLinearMap.fst ℝ ℝ ℝ y) Δ‖ = 0
        rw [haff_lin.2 2 le_rfl, norm_zero]
      have hD3 : ‖iteratedFDerivWithin ℝ 3 (fun v : Normal => s + v.1) (Metric.ball Δ (lb.r / 7)) Δ‖ = 0 := by
        rw [iteratedFDerivWithin_of_isOpen 3 Metric.isOpen_ball hmemΔ]
        change ‖iteratedFDeriv ℝ 3 (fun y : Normal => s + ContinuousLinearMap.fst ℝ ℝ ℝ y) Δ‖ = 0
        rw [haff_lin.2 3 (by omega), norm_zero]
      have hCw : ∀ i ≤ 3, ‖iteratedFDerivWithin ℝ i (fun v : Normal => lyap.nf.C1 ((s + v.1, z + v.2), p))
          (Metric.ball Δ (lb.r / 7)) Δ‖ ≤ lb.M_C := fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hmemΔ]; exact hC_der i hi
      rcases hj with rfl | rfl
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
          Nat.cast_one, Nat.cast_ofNat, one_mul, Nat.sub_zero, Nat.sub_self,
          show (2 : ℕ) - 1 = 1 by rfl, hD2, zero_mul, add_zero] at hsum
        have hc0 := hCw 0 (by omega); have hc1 := hCw 1 (by omega); have hc2 := hCw 2 (by omega)
        nlinarith [hD0, hD1, hc0, hc1, hc2, lb.hMC, lb.hr,
          norm_nonneg (iteratedFDerivWithin ℝ 0 (fun v : Normal => s + v.1) (Metric.ball Δ (lb.r / 7)) Δ),
          norm_nonneg (iteratedFDerivWithin ℝ 1 (fun v : Normal => s + v.1) (Metric.ball Δ (lb.r / 7)) Δ)]
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
          show Nat.choose 3 2 = 3 by decide,
          Nat.cast_one, Nat.cast_ofNat, one_mul, Nat.sub_zero, Nat.sub_self,
          show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl,
          hD2, hD3, zero_mul, add_zero] at hsum
        have hc0 := hCw 0 (by omega); have hc1 := hCw 1 (by omega); have hc2 := hCw 2 (by omega); have hc3 := hCw 3 (by omega)
        nlinarith [hD0, hD1, hc0, hc1, hc2, hc3, lb.hMC, lb.hr,
          norm_nonneg (iteratedFDerivWithin ℝ 0 (fun v : Normal => s + v.1) (Metric.ball Δ (lb.r / 7)) Δ),
          norm_nonneg (iteratedFDerivWithin ℝ 1 (fun v : Normal => s + v.1) (Metric.ball Δ (lb.r / 7)) Δ)]
    have hF0_prod := norm_iteratedFDeriv_prod_le
      (h1_cd.sub (L_C.contDiff.contDiffAt.of_le (by simp : (j : ℕ∞ω) ≤ ∞)))
      (((hB_shift Δ hΔ).of_le (by exact_mod_cast hj3)).sub
        (L_B.contDiff.contDiffAt.of_le (by simp : (j : ℕ∞ω) ≤ ∞)))
    have hF0_eq : F0 = fun v =>
        ((s + v.1) * lyap.nf.C1 ((s + v.1, z + v.2), p) - L_C v,
         lyap.nf.B1 ((s + v.1, z + v.2), p) - L_B v) :=
      funext fun v => Prod.ext (by simp [F0, L_C]; ring) (by simp [F0, L_B])
    rw [hF0_eq]
    refine le_trans hF0_prod (max_le ?_ ?_)
    · rw [hf1_eq]; exact le_trans hprod_le (le_max_left _ _)
    · rw [hf2_eq]; exact le_trans hB_der (le_max_right _ _)
  have htay := taylor_order2_scale_C3 hR (by positivity : 0 ≤ M_F) hh0 hF0_cd hF0_0 hDF0_0
    (hF0_23 2 (Or.inl rfl)) (hF0_23 3 (Or.inr rfl)) (wb.M0 p)
    (le_trans (mul_le_mul_of_nonneg_left (wb.hM_bd p hv1 hδ1) hh0.le) (by linarith [hh0_r])) hq hk
  have hev : g1EqOf lyap wb p =ᶠ[𝓝 q.2]
      fun u : Normal => wb.M0inv p (p.2 ^ 2 • (h0⁻¹ • F0 (h0 • wb.M0 p u))) := by
    filter_upwards [squash2D_eventuallyEq_id hq] with u hu
    unfold g1EqOf normalRemEq
    rw [hu]
    congr 1
    apply Prod.ext <;> simp [F0, Prod.smul_mk, smul_eq_mul, s, z, h0] <;> ring
  have hcd_tay : ContDiffAt ℝ k (fun u : Normal => h0⁻¹ • F0 (h0 • wb.M0 p u)) q.2 := by
    have hmem : h0 • wb.M0 p q.2 ∈ Metric.ball (0 : Normal) (lb.r / 2) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
      have h1 := ((wb.M0 p).le_opNorm q.2).trans
        (mul_le_mul (wb.hM_bd p hv1 hδ1) hq (norm_nonneg _) wb.hcM.le)
      have h2 : h0 * ‖wb.M0 p q.2‖ ≤ h0 * wb.cM := by nlinarith
      linarith
    exact (((hF0_cd.mono Metric.ball_subset_closedBall).contDiffAt
      (Metric.isOpen_ball.mem_nhds hmem)).of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3)).comp q.2
        ((contDiffAt_const (c := h0)).smul (wb.M0 p).contDiff.contDiffAt) |>.const_smul h0⁻¹
  have hg1Eq_cd : ContDiff ℝ 3 (g1EqOf lyap wb p) := by
    have hsq : ContDiff ℝ 3 squash2D := squash2D_contDiff.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)
    have hMsq : ContDiff ℝ 3 (fun u : Normal => wb.M0 p (squash2D u)) := (wb.M0 p).contDiff.comp hsq
    have hIZ : ContDiff ℝ 3 (IZOf wb p) := ok.hC3_and_per.1
    have hC_comp : ContDiff ℝ 3 (fun u : Normal => lyap.nf.C1 (IZOf wb p u, p)) :=
      contDiff_iff_contDiffAt.mpr fun u =>
        ContDiffAt.comp (g := fun y : ℝ × ℝ => lyap.nf.C1 (y, p)) (f := IZOf wb p) u
          ((((lb.hC_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
            (Metric.isOpen_ball.mem_nhds (ok.hIZ_bounds u).2.2.2.1)).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
          hIZ.contDiffAt
    have hB_comp : ContDiff ℝ 3 (fun u : Normal => lyap.nf.B1 (IZOf wb p u, p)) :=
      contDiff_iff_contDiffAt.mpr fun u =>
        ContDiffAt.comp (g := fun y : ℝ × ℝ => lyap.nf.B1 (y, p)) (f := IZOf wb p) u
          ((((lb.hB_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
            (Metric.isOpen_ball.mem_nhds (ok.hIZ_bounds u).2.2.2.1)).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
          hIZ.contDiffAt
    have hΔ1 : ContDiff ℝ 3 (fun u : Normal => h0Of wb p * (wb.M0 p (squash2D u)).1) :=
      contDiff_const.mul (contDiff_fst.comp hMsq)
    have hΔ2 : ContDiff ℝ 3 (fun u : Normal => h0Of wb p * (wb.M0 p (squash2D u)).2) :=
      contDiff_const.mul (contDiff_snd.comp hMsq)
    have hn1 : ContDiff ℝ 3 (fun u : Normal =>
        p.2 ^ 2 * ((s + h0Of wb p * (wb.M0 p (squash2D u)).1) * lyap.nf.C1 (IZOf wb p u, p) -
          s * (dC_I * (h0Of wb p * (wb.M0 p (squash2D u)).1) +
               dC_Z * (h0Of wb p * (wb.M0 p (squash2D u)).2)))) :=
      contDiff_const.mul (((contDiff_const.add hΔ1).mul hC_comp).sub
        (contDiff_const.mul ((contDiff_const.mul hΔ1).add (contDiff_const.mul hΔ2))))
    have hn2 : ContDiff ℝ 3 (fun u : Normal =>
        p.2 ^ 2 * (lyap.nf.B1 (IZOf wb p u, p) -
          (dB_I * (h0Of wb p * (wb.M0 p (squash2D u)).1) +
           dB_Z * (h0Of wb p * (wb.M0 p (squash2D u)).2)))) :=
      contDiff_const.mul (hB_comp.sub
        ((contDiff_const.mul hΔ1).add (contDiff_const.mul hΔ2)))
    exact (wb.M0inv p).contDiff.comp ((hn1.prodMk hn2).const_smul (h0Of wb p)⁻¹)
  have hsnd := norm_iteratedFDeriv_comp_snd (x := q)
    (hg1Eq_cd.contDiffAt.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3))
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds] at hsnd
  have hMinv_cd := (wb.M0inv p).norm_iteratedFDeriv_comp_left (hcd_tay.const_smul (p.2 ^ 2)) le_rfl
  have hsc_p := norm_iteratedFDeriv_const_smul_le (x := q.2) (p.2 ^ 2) hcd_tay
  rw [abs_of_pos (sq_pos_of_pos ok.hδ_pos)] at hsc_p
  have hM_sq : ‖wb.M0 p‖ ^ 2 ≤ wb.cM ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (wb.hM_bd p hv1 hδ1) 2
  calc ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal => g1EqOf lyap wb p x.2) q‖
      ≤ ‖iteratedFDeriv ℝ k (fun u : Normal => wb.M0inv p (p.2 ^ 2 • (h0⁻¹ • F0 (h0 • wb.M0 p u)))) q.2‖ := hsnd
    _ ≤ ‖wb.M0inv p‖ * (p.2 ^ 2 * ‖iteratedFDeriv ℝ k (fun u : Normal => h0⁻¹ • F0 (h0 • wb.M0 p u)) q.2‖) :=
        le_trans hMinv_cd (mul_le_mul_of_nonneg_left hsc_p (norm_nonneg _))
    _ ≤ wb.cMinv * (p.2 ^ 2 * (M_F * max 1 (lb.r / 4) * ‖wb.M0 p‖ ^ 2 * h0)) := by
        rw [show lb.r / 2 / 2 = lb.r / 4 by ring] at htay
        exact mul_le_mul (wb.hMinv_bd p hv1 hδ1)
          (mul_le_mul_of_nonneg_left htay (sq_nonneg p.2))
          (by positivity) wb.hcMinv.le
    _ ≤ wb.cMinv * (p.2 ^ 2 * (M_F * max 1 (lb.r / 4) * wb.cM ^ 2 * h0)) := by gcongr
    _ = C_gE * p.2 ^ 2 * h0 := by dsimp only [C_gE]; ring

/-- Split helper: `C³` bound on `remIOf lyap wb p` (`O(δ^6 s_*^5)`). -/
private lemma wedge_remI_C3_bound {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf)
    {C_w C_A1 C_R : ℝ} (hC_w : 0 < C_w) (hC_A1 : 0 < C_A1) (hC_R : 0 < C_R)
    (hw_bd : ∀ {p : CPar} (_ : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 →
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (wOf wb p) q‖ ≤ C_w * Real.sqrt (wb.sStar p))
    (hAu_der : ∀ {p : CPar} (_ : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 →
      ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i (fun u : Normal => lyap.nf.A (IZOf wb p u, p)) q.2‖ ≤ C_A1 * h0Of wb p)
    (hR_bd : ∀ {p : CPar} (_ : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 →
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (RValOf lyap wb p) q‖ ≤ C_R * (wb.sStar p) ^ 5)
    {p : CPar} (ok : WedgeParamOK wb lb p) {q : ℝ × Normal} (hq : ‖q.2‖ ≤ 1)
    {k : ℕ} (hk : k ≤ 3) :
    ContDiff ℝ 3 (remIOf lyap wb p) ∧
    ‖iteratedFDeriv ℝ k (remIOf lyap wb p) q‖ ≤
      (128 * C_w * max lb.M_A C_A1 * C_R + 16 * C_R ^ 2) * p.2 ^ 6 * (wb.sStar p) ^ 5 := by
  set s := wb.sStar p
  set B_A : ℝ := max lb.M_A C_A1
  have hs : 0 < s := ok.hs_pos
  have hδ : 0 < p.2 := ok.hδ_pos
  have hsr_le : Real.sqrt s ≤ 1 := by simpa using Real.sqrt_le_sqrt ok.hs_le
  have hδ_le : p.2 ≤ 1 / 2 := le_trans ok.hδ_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hh0_le : h0Of wb p ≤ 1 := by
    dsimp only [h0Of]
    exact mul_le_one₀ (by nlinarith [hδ, hδ_le]) (sq_nonneg _) (by nlinarith [hs, ok.hs_le])
  have hreg := ok.hC3_and_per
  have hA_u_cd : ContDiff ℝ 3 (fun u : Normal => lyap.nf.A (IZOf wb p u, p)) :=
    contDiff_iff_contDiffAt.mpr fun u =>
      ContDiffAt.comp (g := fun y : ℝ × ℝ => lyap.nf.A (y, p)) (f := IZOf wb p) u
        ((((lb.hA_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
          (Metric.isOpen_ball.mem_nhds (ok.hIZ_bounds u).2.2.2.1)).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
        hreg.1.contDiffAt
  have hA_cd : ContDiff ℝ 3 (fun x : ℝ × Normal => lyap.nf.A (IZOf wb p x.2, p)) :=
    hA_u_cd.comp contDiff_snd
  have hR_cd : ContDiff ℝ 3 (RValOf lyap wb p) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ContDiffAt.comp (g := fun v : CState => lyap.nf.rem (v, p)) (f := toNFState wb p) x
        ((((lb.hrem_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
          (Metric.isOpen_ball.mem_nhds ((ok.hIZ_bounds x.2).2.2.2.2.2 x.1))).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
        hreg.2.2.1.contDiffAt
  have hA_bd_all : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun x : ℝ × Normal => lyap.nf.A (IZOf wb p x.2, p)) q‖ ≤ B_A := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rw [norm_iteratedFDeriv_zero]
      exact le_trans (by simpa [norm_iteratedFDeriv_zero] using
        (lb.hA_bd p ok.hp_r _ (Metric.ball_subset_closedBall (ok.hIZ_bounds q.2).2.2.2.1)).2 0 (by omega))
        (le_max_left _ _)
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hsnd := norm_iteratedFDeriv_comp_snd (x := q) (hA_u_cd.contDiffAt.of_le (by exact_mod_cast hi : (i : ℕ∞ω) ≤ 3))
      have hbd := hAu_der ok hq i hi1 hi
      have hle : C_A1 * h0Of wb p ≤ B_A :=
        le_trans (mul_le_mul_of_nonneg_left hh0_le hC_A1.le) (by rw [mul_one]; exact le_max_right _ _)
      exact le_trans hsnd (le_trans hbd hle)
  have hR1_cd : ContDiff ℝ 3 (fun x => (RValOf lyap wb p x).1) := contDiff_fst.comp hR_cd
  have hR1_bd : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun x => (RValOf lyap wb p x).1) q‖ ≤ C_R * s ^ 5 := fun i hi => by
    have hlin := (ContinuousLinearMap.fst ℝ ℂ ℝ).norm_iteratedFDeriv_comp_left
      (hR_cd.contDiffAt (x := q) |>.of_le (by exact_mod_cast hi : (i : ℕ∞ω) ≤ 3)) le_rfl
    change ‖iteratedFDeriv ℝ i ((ContinuousLinearMap.fst ℝ ℂ ℝ) ∘ RValOf lyap wb p) q‖ ≤ C_R * s ^ 5
    exact le_trans hlin (by
      calc ‖ContinuousLinearMap.fst ℝ ℂ ℝ‖ * ‖iteratedFDeriv ℝ i (RValOf lyap wb p) q‖
          ≤ 1 * (C_R * s ^ 5) := mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ ℂ ℝ) (hR_bd ok hq i hi) (norm_nonneg _) zero_le_one
        _ = C_R * s ^ 5 := one_mul _)
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  have him_norm : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  have hconj_norm : ‖(Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
  have hwa_cd : ContDiff ℝ 3 (fun x => wOf wb p x * lyap.nf.A (IZOf wb p x.2, p)) := hreg.2.1.mul hA_cd
  have hwa_bd : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun x => wOf wb p x * lyap.nf.A (IZOf wb p x.2, p)) q‖ ≤
      8 * C_w * B_A := fun i hi =>
    local_mul_C3 hC_w.le (le_trans lb.hMA.le (le_max_left _ _)) hreg.2.1.contDiffAt hA_cd.contDiffAt
      (fun j hj => (hw_bd ok hq j hj).trans ((mul_le_mul_of_nonneg_left hsr_le hC_w.le).trans_eq (mul_one _)))
      hA_bd_all hi
  have hcwa_bd : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun x => conj (wOf wb p x * lyap.nf.A (IZOf wb p x.2, p))) q‖ ≤
      8 * C_w * B_A := fun i hi =>
    le_trans ((Complex.conjCLE.toContinuousLinearMap).norm_iteratedFDeriv_comp_left
      (hwa_cd.contDiffAt.of_le (by exact_mod_cast hi)) le_rfl)
      ((mul_le_mul hconj_norm (hwa_bd i hi) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have ht1_cd : ContDiff ℝ 3 (fun x => (conj (wOf wb p x * lyap.nf.A (IZOf wb p x.2, p)) * (RValOf lyap wb p x).1).re) :=
    Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hwa_cd).mul hR1_cd)
  have ht1_bd : ‖iteratedFDeriv ℝ k (fun x => (conj (wOf wb p x * lyap.nf.A (IZOf wb p x.2, p)) * (RValOf lyap wb p x).1).re) q‖ ≤
      64 * C_w * B_A * C_R * s ^ 5 := by
    have hBA_nn : 0 ≤ B_A := le_trans lb.hMA.le (le_max_left _ _)
    have hm := local_mul_C3 (by positivity : 0 ≤ 8 * C_w * B_A) (by positivity : 0 ≤ C_R * s ^ 5)
      (Complex.conjCLE.contDiff.comp hwa_cd).contDiffAt hR1_cd.contDiffAt hcwa_bd hR1_bd hk
    have hl := Complex.reCLM.norm_iteratedFDeriv_comp_left
      (((Complex.conjCLE.contDiff.comp hwa_cd).mul hR1_cd).contDiffAt (x := q) |>.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3)) le_rfl
    exact le_trans hl ((mul_le_mul hre_norm hm (norm_nonneg _) zero_le_one).trans_eq (by ring))
  have hre1_cd : ContDiff ℝ 3 (fun x => (RValOf lyap wb p x).1.re) := Complex.reCLM.contDiff.comp hR1_cd
  have him1_cd : ContDiff ℝ 3 (fun x => (RValOf lyap wb p x).1.im) := Complex.imCLM.contDiff.comp hR1_cd
  have hre1_bd : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun x => (RValOf lyap wb p x).1.re) q‖ ≤ C_R * s ^ 5 := fun i hi =>
    le_trans (Complex.reCLM.norm_iteratedFDeriv_comp_left (hR1_cd.contDiffAt.of_le (by exact_mod_cast hi)) le_rfl)
      ((mul_le_mul hre_norm (hR1_bd i hi) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have him1_bd : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun x => (RValOf lyap wb p x).1.im) q‖ ≤ C_R * s ^ 5 := fun i hi =>
    le_trans (Complex.imCLM.norm_iteratedFDeriv_comp_left (hR1_cd.contDiffAt.of_le (by exact_mod_cast hi)) le_rfl)
      ((mul_le_mul him_norm (hR1_bd i hi) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have ht2_cd : ContDiff ℝ 3 (fun x => (RValOf lyap wb p x).1.re * (RValOf lyap wb p x).1.re +
      (RValOf lyap wb p x).1.im * (RValOf lyap wb p x).1.im) :=
    (hre1_cd.mul hre1_cd).add (him1_cd.mul him1_cd)
  have ht2_bd : ‖iteratedFDeriv ℝ k (fun x => (RValOf lyap wb p x).1.re * (RValOf lyap wb p x).1.re +
      (RValOf lyap wb p x).1.im * (RValOf lyap wb p x).1.im) q‖ ≤ 16 * C_R ^ 2 * s ^ 5 := by
    have hsum := norm_iteratedFDeriv_add_le' (x := q)
      ((hre1_cd.mul hre1_cd).contDiffAt.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3))
      ((him1_cd.mul him1_cd).contDiffAt.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3))
    have h1 := local_mul_C3 (by positivity) (by positivity) hre1_cd.contDiffAt hre1_cd.contDiffAt hre1_bd hre1_bd hk
    have h2 := local_mul_C3 (by positivity) (by positivity) him1_cd.contDiffAt him1_cd.contDiffAt him1_bd him1_bd hk
    have hs5_le : s ^ 5 ≤ 1 := pow_le_one₀ hs.le ok.hs_le
    calc _ ≤ 8 * (C_R * s ^ 5) * (C_R * s ^ 5) + 8 * (C_R * s ^ 5) * (C_R * s ^ 5) :=
          le_trans hsum (add_le_add h1 h2)
      _ = 16 * C_R ^ 2 * s ^ 5 * s ^ 5 := by ring
      _ ≤ 16 * C_R ^ 2 * s ^ 5 * 1 := mul_le_mul_of_nonneg_left hs5_le (by positivity)
      _ = 16 * C_R ^ 2 * s ^ 5 := mul_one _
  refine ⟨(contDiff_const.mul ht1_cd).add (contDiff_const.mul ht2_cd), ?_⟩
  have hsum := norm_iteratedFDeriv_add_le' (x := q)
    (((contDiff_const (c := 2 * p.2 ^ 6)).mul ht1_cd).contDiffAt.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3))
    (((contDiff_const (c := p.2 ^ 12)).mul ht2_cd).contDiffAt.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3))
  have hsc1 := norm_iteratedFDeriv_const_smul_le (x := q) (2 * p.2 ^ 6)
    (ht1_cd.contDiffAt.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3))
  have hsc2 := norm_iteratedFDeriv_const_smul_le (x := q) (p.2 ^ 12)
    (ht2_cd.contDiffAt.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3))
  rw [abs_of_pos (by positivity : 0 < 2 * p.2 ^ 6)] at hsc1
  rw [abs_of_pos (by positivity : 0 < p.2 ^ 12)] at hsc2
  have hδ6_le : p.2 ^ 6 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
  unfold remIOf
  calc ‖iteratedFDeriv ℝ k (fun x => (2 * p.2 ^ 6) *
          ((starRingEnd ℂ) (wOf wb p x * lyap.nf.A (IZOf wb p x.2, p)) * (RValOf lyap wb p x).1).re +
          p.2 ^ 12 * ((RValOf lyap wb p x).1.re * (RValOf lyap wb p x).1.re +
            (RValOf lyap wb p x).1.im * (RValOf lyap wb p x).1.im)) q‖
      ≤ (2 * p.2 ^ 6) * (64 * C_w * B_A * C_R * s ^ 5) + p.2 ^ 12 * (16 * C_R ^ 2 * s ^ 5) :=
        le_trans hsum (add_le_add
          (le_trans hsc1 (mul_le_mul_of_nonneg_left ht1_bd (by positivity)))
          (le_trans hsc2 (mul_le_mul_of_nonneg_left ht2_bd (by positivity))))
    _ = (128 * C_w * B_A * C_R) * p.2 ^ 6 * s ^ 5 + (16 * C_R ^ 2) * p.2 ^ 6 * s ^ 5 * p.2 ^ 6 := by ring
    _ ≤ (128 * C_w * B_A * C_R) * p.2 ^ 6 * s ^ 5 + (16 * C_R ^ 2) * p.2 ^ 6 * s ^ 5 * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ6_le (by positivity))
    _ = (128 * C_w * B_A * C_R + 16 * C_R ^ 2) * p.2 ^ 6 * s ^ 5 := by ring

/-- `C³` bound on `g1RemOf lyap wb p`: `O(δ^4 s_*^3)`. -/
private lemma wedge_g1Rem_C3_bound {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf)
    {C_w C_A1 C_R : ℝ} (hC_w : 0 < C_w) (hC_A1 : 0 < C_A1) (hC_R : 0 < C_R)
    (hw_bd : ∀ {p : CPar} (_ : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 →
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (wOf wb p) q‖ ≤ C_w * Real.sqrt (wb.sStar p))
    (hAu_der : ∀ {p : CPar} (_ : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 →
      ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i (fun u : Normal => lyap.nf.A (IZOf wb p u, p)) q.2‖ ≤ C_A1 * h0Of wb p)
    (hR_bd : ∀ {p : CPar} (_ : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 →
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (RValOf lyap wb p) q‖ ≤ C_R * (wb.sStar p) ^ 5) :
    ∃ C_gR : ℝ, 0 < C_gR ∧
      ∀ {p : CPar} (ok : WedgeParamOK wb lb p) {q : ℝ × Normal}, ‖q.2‖ ≤ 1 → ∀ k ≤ 3,
        ‖iteratedFDeriv ℝ k (g1RemOf lyap wb p) q‖ ≤ C_gR * p.2 ^ 4 * (wb.sStar p) ^ 3 := by
  have hcMinv := wb.hcMinv; have hMA := lb.hMA
  let C_rI : ℝ := 128 * C_w * max lb.M_A C_A1 * C_R + 16 * C_R ^ 2
  let C_gR : ℝ := wb.cMinv * max C_rI C_R
  refine ⟨C_gR, by positivity, ?_⟩
  intro p ok q hq k hk
  set s := wb.sStar p
  have hs : 0 < s := ok.hs_pos
  have hδ : 0 < p.2 := ok.hδ_pos
  have hh0 : 0 < h0Of wb p := ok.h0_pos
  have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
  have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos hδ]; exact le_trans ok.hδ_le (min_le_left _ _)
  obtain ⟨hremI_cd, hremI_bd⟩ := wedge_remI_C3_bound wb lb hC_w hC_A1 hC_R hw_bd hAu_der hR_bd ok hq hk
  have hR_cd : ContDiff ℝ 3 (RValOf lyap wb p) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ContDiffAt.comp (g := fun v : CState => lyap.nf.rem (v, p)) (f := toNFState wb p) x
        ((((lb.hrem_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
          (Metric.isOpen_ball.mem_nhds ((ok.hIZ_bounds x.2).2.2.2.2.2 x.1))).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
        ok.hC3_and_per.2.2.1.contDiffAt
  have hR2_cd : ContDiff ℝ 3 (fun x => (RValOf lyap wb p x).2) := contDiff_snd.comp hR_cd
  have hR2_bd : ‖iteratedFDeriv ℝ k (fun x => (RValOf lyap wb p x).2) q‖ ≤ C_R * s ^ 5 := by
    have hlin := (ContinuousLinearMap.snd ℝ ℂ ℝ).norm_iteratedFDeriv_comp_left
      (hR_cd.contDiffAt (x := q) |>.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3)) le_rfl
    change ‖iteratedFDeriv ℝ k ((ContinuousLinearMap.snd ℝ ℂ ℝ) ∘ RValOf lyap wb p) q‖ ≤ C_R * s ^ 5
    exact le_trans hlin ((mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ ℂ ℝ) (hR_bd ok hq k hk)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hcomp2_bd : ‖iteratedFDeriv ℝ k (fun x => p.2 ^ 6 * (RValOf lyap wb p x).2) q‖ ≤
      C_R * p.2 ^ 6 * s ^ 5 := by
    have hsc := norm_iteratedFDeriv_const_smul_le (x := q) (p.2 ^ 6) (hR2_cd.contDiffAt.of_le (by exact_mod_cast hk))
    rw [abs_of_pos (pow_pos hδ 6)] at hsc
    exact le_trans hsc ((mul_le_mul_of_nonneg_left hR2_bd (pow_nonneg hδ.le 6)).trans_eq (by ring))
  have hpair_cd : ContDiffAt ℝ k (fun x => (remIOf lyap wb p x, p.2 ^ 6 * (RValOf lyap wb p x).2)) q :=
    (hremI_cd.prodMk (contDiff_const.mul hR2_cd)).contDiffAt.of_le (by exact_mod_cast hk)
  have hpair_bd : ‖iteratedFDeriv ℝ k (fun x => (remIOf lyap wb p x, p.2 ^ 6 * (RValOf lyap wb p x).2)) q‖ ≤
      max C_rI C_R * p.2 ^ 6 * s ^ 5 :=
    le_trans (norm_iteratedFDeriv_prod_le
        (hremI_cd.contDiffAt.of_le (by exact_mod_cast hk))
        ((contDiff_const.mul hR2_cd).contDiffAt.of_le (by exact_mod_cast hk)))
      (max_le (le_trans hremI_bd (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left C_rI C_R) (by positivity)) (by positivity)))
              (le_trans hcomp2_bd (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right C_rI C_R) (by positivity)) (by positivity))))
  have hMinv := (wb.M0inv p).norm_iteratedFDeriv_comp_left (hpair_cd.const_smul (h0Of wb p)⁻¹) le_rfl
  have hsc_h0 := norm_iteratedFDeriv_const_smul_le (x := q) (h0Of wb p)⁻¹ hpair_cd
  rw [abs_of_pos (inv_pos.mpr hh0)] at hsc_h0
  calc ‖iteratedFDeriv ℝ k (g1RemOf lyap wb p) q‖
      ≤ ‖wb.M0inv p‖ * ((h0Of wb p)⁻¹ * (max C_rI C_R * p.2 ^ 6 * s ^ 5)) :=
        le_trans hMinv (mul_le_mul_of_nonneg_left
          (le_trans hsc_h0 (mul_le_mul_of_nonneg_left hpair_bd (inv_nonneg.mpr hh0.le))) (norm_nonneg _))
    _ ≤ wb.cMinv * ((h0Of wb p)⁻¹ * (max C_rI C_R * p.2 ^ 6 * s ^ 5)) :=
        mul_le_mul_of_nonneg_right (wb.hMinv_bd p hv1 hδ1) (by positivity)
    _ = C_gR * p.2 ^ 4 * s ^ 3 := by
        dsimp only [C_gR, h0Of, s]; field_simp [hδ.ne', hs.ne']

/-- Parameter-indexed family of `BoxMap`s on the nondegenerate wedge. -/
private structure WedgeBoxFamily {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf) where
  c₂ : ℝ
  δ₂ : ℝ
  hc₂ : 0 < c₂
  hδ₂ : 0 < δ₂
  ok : ∀ p : CPar, 0 < p.2 → p.2 ≤ δ₂ → 0 < |p.1| → |p.1| ≤ c₂ →
    cf.rho * cf.cubic * p.1 < 0 → WedgeParamOK wb lb p
  box : ∀ p : CPar, 0 < p.2 → p.2 ≤ δ₂ → 0 < |p.1| → |p.1| ≤ c₂ →
    cf.rho * cf.cubic * p.1 < 0 → BoxMap
  box_θ₀ : ∀ p hδ1 hδ2 hv1 hv2 hs, (box p hδ1 hδ2 hv1 hv2 hs).θ₀ = angNearOne (A0Of lyap wb p)
  box_d₁ : ∀ p hδ1 hδ2 hv1 hv2 hs, (box p hδ1 hδ2 hv1 hv2 hs).d₁ = wb.d1 p
  box_d₂ : ∀ p hδ1 hδ2 hv1 hv2 hs, (box p hδ1 hδ2 hv1 hv2 hs).d₂ = wb.d2 p
  box_s₁ : ∀ p hδ1 hδ2 hv1 hv2 hs, (box p hδ1 hδ2 hv1 hv2 hs).isStable₁ = decide (cf.cubic < 0)
  box_s₂ : ∀ p hδ1 hδ2 hv1 hv2 hs, (box p hδ1 hδ2 hv1 hv2 hs).isStable₂ = decide (cf.β < 0)
  box_ν : ∀ p hδ1 hδ2 hv1 hv2 hs, (box p hδ1 hδ2 hv1 hv2 hs).ν = wb.νOf p
  box_b : ∀ p hδ1 hδ2 hv1 hv2 hs, (box p hδ1 hδ2 hv1 hv2 hs).b = (1 / 200) * wb.νOf p
  box_f₁ : ∀ p hδ1 hδ2 hv1 hv2 hs, (box p hδ1 hδ2 hv1 hv2 hs).f₁ = f1Of lyap wb p
  box_g₁ : ∀ p hδ1 hδ2 hv1 hv2 hs, (box p hδ1 hδ2 hv1 hv2 hs).g₁ = g1Of lyap wb p

/-- Smallness conditions for constructing `BoxMap` at a single wedge parameter `p`. -/
private def build_wedgeBox_at {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf)
    {C_AR C_fA C_RR C_fR C_gE C_gR : ℝ}
    (_hC_AR : 0 < C_AR) (_hC_fA : 0 < C_fA) (_hC_RR : 0 < C_RR)
    (hC_fR : 0 < C_fR) (hC_gE : 0 < C_gE) (hC_gR : 0 < C_gR)
    (hAR : ∀ {p : CPar} (_ : WedgeParamOK wb lb p), C_AR * h0Of wb p ≤ 1 / 8 →
      ∀ {q : ℝ × Normal}, ‖q.2‖ ≤ 1 → ∀ k ≤ 3,
        ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal => angNearOne (ARatioOf lyap wb p x.2)) q‖ ≤ C_fA * h0Of wb p)
    (hRR : ∀ {p : CPar} (_ : WedgeParamOK wb lb p),
      C_RR * p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) ≤ 1 / 8 →
      ∀ {q : ℝ × Normal}, ‖q.2‖ ≤ 1 → ∀ k ≤ 3,
        ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal => angNearOne (1 + remRatioOf lyap wb p x)) q‖ ≤
          C_fR * p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p))
    (hgE : ∀ {p : CPar} (_ : WedgeParamOK wb lb p),
      ‖(wb.sStar p, wb.ZStar p)‖ ≤ lb.r / 3 → h0Of wb p * wb.cM ≤ lb.r / 4 →
      ∀ {q : ℝ × Normal}, ‖q.2‖ ≤ 1 → ∀ k ≤ 3,
        ‖iteratedFDeriv ℝ k (fun x : ℝ × Normal => g1EqOf lyap wb p x.2) q‖ ≤ C_gE * p.2 ^ 2 * h0Of wb p)
    (hgR : ∀ {p : CPar} (_ : WedgeParamOK wb lb p),
      ∀ {q : ℝ × Normal}, ‖q.2‖ ≤ 1 → ∀ k ≤ 3,
        ‖iteratedFDeriv ℝ k (g1RemOf lyap wb p) q‖ ≤ C_gR * p.2 ^ 4 * (wb.sStar p) ^ 3)
    {p : CPar} (ok : WedgeParamOK wb lb p)
    (hAR_sm : C_AR * h0Of wb p ≤ 1 / 8)
    (hRR_sm : C_RR * p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) ≤ 1 / 8)
    (hsz_third : ‖(wb.sStar p, wb.ZStar p)‖ ≤ lb.r / 3)
    (hh0_r : h0Of wb p * wb.cM ≤ lb.r / 4)
    (hfA_sm : C_fA * wb.sStar p ≤ |cf.cubic| / 1600)
    (hfR_sm : C_fR * wb.sStar p ≤ |cf.cubic| / 1600)
    (hgE_sm : C_gE * wb.sStar p ≤ |cf.cubic| / 1600)
    (hgR_sm : C_gR * wb.sStar p ≤ |cf.cubic| / 1600) :
    { M : BoxMap //
      M.θ₀ = angNearOne (A0Of lyap wb p) ∧
      M.d₁ = wb.d1 p ∧ M.d₂ = wb.d2 p ∧
      M.isStable₁ = decide (cf.cubic < 0) ∧
      M.isStable₂ = decide (cf.β < 0) ∧
      M.ν = wb.νOf p ∧ M.b = (1 / 200) * wb.νOf p ∧
      M.f₁ = f1Of lyap wb p ∧ M.g₁ = g1Of lyap wb p } := by
  have hs_pos : 0 < wb.sStar p := ok.hs_pos
  have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
  have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos ok.hδ_pos]; exact le_trans ok.hδ_le (min_le_left _ _)
  have hδ_half : p.2 ≤ 1 / 2 := le_trans ok.hδ_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ2_le : p.2 ^ 2 ≤ 1 := by nlinarith [ok.hδ_pos]
  have hδ4_le : p.2 ^ 4 ≤ 1 := pow_le_one₀ ok.hδ_pos.le (by linarith)
  have hsr_le : Real.sqrt (wb.sStar p) ≤ 1 := by simpa using Real.sqrt_le_sqrt ok.hs_le
  have hdb := wb.hd_bounds p ok.hδ_pos (le_trans ok.hδ_le (min_le_left _ _)) ok.hv_pos hv1 ok.hsign
  have hreg := ok.hC3_and_per
  have hA_u_cd : ContDiff ℝ 3 (fun u : Normal => lyap.nf.A (IZOf wb p u, p)) :=
    contDiff_iff_contDiffAt.mpr fun u =>
      ContDiffAt.comp (g := fun y : ℝ × ℝ => lyap.nf.A (y, p)) (f := IZOf wb p) u
        ((((lb.hA_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
          (Metric.isOpen_ball.mem_nhds (ok.hIZ_bounds u).2.2.2.1)).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
        hreg.1.contDiffAt
  have hA_cd_all : ContDiff ℝ 3 (fun x : ℝ × Normal => lyap.nf.A (IZOf wb p x.2, p)) :=
    hA_u_cd.comp contDiff_snd
  have hf1A_cd : ContDiff ℝ 3 (fun x : ℝ × Normal => angNearOne (ARatioOf lyap wb p x.2)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ((angNearOne_contDiffAt (by
        have h1 : |(ARatioOf lyap wb p x.2 - 1).re| ≤ 1 / 8 :=
          le_trans (Complex.abs_re_le_norm _) (ok.hA_bounds x.2).2.2.2.2
        simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1])).of_le (by simp)).comp x
        (hA_cd_all.div_const (A0Of lyap wb p)).contDiffAt
  have hR_cd : ContDiff ℝ 3 (RValOf lyap wb p) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ContDiffAt.comp (g := fun v : CState => lyap.nf.rem (v, p)) (f := toNFState wb p) x
        ((((lb.hrem_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
          (Metric.isOpen_ball.mem_nhds ((ok.hIZ_bounds x.2).2.2.2.2.2 x.1))).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
        hreg.2.2.1.contDiffAt
  have hf1R_cd : ContDiff ℝ 3 (fun x : ℝ × Normal => angNearOne (1 + remRatioOf lyap wb p x)) := by
    have hwA_ne : ∀ x : ℝ × Normal, wOf wb p x * lyap.nf.A (IZOf wb p x.2, p) ≠ 0 := fun x => by
      have hw_ne : wOf wb p x ≠ 0 := by
        rw [← norm_pos_iff]
        have hIp := lt_of_lt_of_le (mul_pos (by norm_num) hs_pos) (ok.hIZ_bounds x.2).2.1.1
        simp [wOf, mul_comm Complex.I, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hIp
      exact mul_ne_zero hw_ne (norm_pos_iff.mp (by linarith [(ok.hA_bounds x.2).2.2.2.1]))
    have hnum : ContDiff ℝ 3 (fun x => ((p.2 ^ 6 : ℝ) : ℂ) * (RValOf lyap wb p x).1) :=
      contDiff_const.mul (contDiff_fst.comp hR_cd)
    have hinv : ContDiff ℝ 3 (fun x => (wOf wb p x * lyap.nf.A (IZOf wb p x.2, p))⁻¹) :=
      contDiff_iff_contDiffAt.mpr fun x =>
        ((contDiffAt_inv ℝ (hwA_ne x)).of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).comp x (hreg.2.1.mul hA_cd_all).contDiffAt
    have hrr_cd : ContDiff ℝ 3 (remRatioOf lyap wb p) := by
      have heq : remRatioOf lyap wb p = fun x => (((p.2 ^ 6 : ℝ) : ℂ) * (RValOf lyap wb p x).1) *
          (wOf wb p x * lyap.nf.A (IZOf wb p x.2, p))⁻¹ := funext fun x => by unfold remRatioOf; rw [div_eq_mul_inv]
      rw [heq]; exact hnum.mul hinv
    exact contDiff_iff_contDiffAt.mpr fun x =>
      ((angNearOne_contDiffAt (by
        have h1 : |(remRatioOf lyap wb p x).re| ≤ 1 / 8 :=
          le_trans (Complex.abs_re_le_norm _) (ok.hrem_ratio_le x).2
        simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp h1).1])).of_le (by simp)).comp x
        (contDiff_const.add hrr_cd).contDiffAt
  have hν_eq : wb.νOf p = (|cf.cubic| / 4) * p.2 ^ 2 * wb.sStar p := wb.hν_def p
  have hg1E_cd : ContDiff ℝ 3 (fun x : ℝ × Normal => g1EqOf lyap wb p x.2) := by
    have hsq : ContDiff ℝ 3 squash2D := squash2D_contDiff.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)
    have hMsq : ContDiff ℝ 3 (fun u : Normal => wb.M0 p (squash2D u)) := (wb.M0 p).contDiff.comp hsq
    have hC_comp : ContDiff ℝ 3 (fun u : Normal => lyap.nf.C1 (IZOf wb p u, p)) :=
      contDiff_iff_contDiffAt.mpr fun u =>
        ContDiffAt.comp (g := fun y : ℝ × ℝ => lyap.nf.C1 (y, p)) (f := IZOf wb p) u
          ((((lb.hC_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
            (Metric.isOpen_ball.mem_nhds (ok.hIZ_bounds u).2.2.2.1)).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
          hreg.1.contDiffAt
    have hB_comp : ContDiff ℝ 3 (fun u : Normal => lyap.nf.B1 (IZOf wb p u, p)) :=
      contDiff_iff_contDiffAt.mpr fun u =>
        ContDiffAt.comp (g := fun y : ℝ × ℝ => lyap.nf.B1 (y, p)) (f := IZOf wb p) u
          ((((lb.hB_cd p ok.hp_r).mono Metric.ball_subset_closedBall).contDiffAt
            (Metric.isOpen_ball.mem_nhds (ok.hIZ_bounds u).2.2.2.1)).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
          hreg.1.contDiffAt
    have hΔ1 : ContDiff ℝ 3 (fun u : Normal => h0Of wb p * (wb.M0 p (squash2D u)).1) :=
      contDiff_const.mul (contDiff_fst.comp hMsq)
    have hΔ2 : ContDiff ℝ 3 (fun u : Normal => h0Of wb p * (wb.M0 p (squash2D u)).2) :=
      contDiff_const.mul (contDiff_snd.comp hMsq)
    have hn1 : ContDiff ℝ 3 (fun u : Normal =>
        p.2 ^ 2 * ((wb.sStar p + h0Of wb p * (wb.M0 p (squash2D u)).1) * lyap.nf.C1 (IZOf wb p u, p) -
          wb.sStar p * (fderiv ℝ lyap.nf.C1 ((wb.sStar p, wb.ZStar p), p) ((1, 0), 0) * (h0Of wb p * (wb.M0 p (squash2D u)).1) +
                        fderiv ℝ lyap.nf.C1 ((wb.sStar p, wb.ZStar p), p) ((0, 1), 0) * (h0Of wb p * (wb.M0 p (squash2D u)).2)))) :=
      contDiff_const.mul (((contDiff_const.add hΔ1).mul hC_comp).sub
        (contDiff_const.mul ((contDiff_const.mul hΔ1).add (contDiff_const.mul hΔ2))))
    have hn2 : ContDiff ℝ 3 (fun u : Normal =>
        p.2 ^ 2 * (lyap.nf.B1 (IZOf wb p u, p) -
          (fderiv ℝ lyap.nf.B1 ((wb.sStar p, wb.ZStar p), p) ((1, 0), 0) * (h0Of wb p * (wb.M0 p (squash2D u)).1) +
           fderiv ℝ lyap.nf.B1 ((wb.sStar p, wb.ZStar p), p) ((0, 1), 0) * (h0Of wb p * (wb.M0 p (squash2D u)).2)))) :=
      contDiff_const.mul (hB_comp.sub ((contDiff_const.mul hΔ1).add (contDiff_const.mul hΔ2)))
    exact ((wb.M0inv p).contDiff.comp ((hn1.prodMk hn2).const_smul (h0Of wb p)⁻¹)).comp contDiff_snd
  have hg1R_cd : ContDiff ℝ 3 (g1RemOf lyap wb p) := by
    have hwa := hreg.2.1.mul hA_cd_all
    have hr1 := contDiff_fst.comp hR_cd
    have h1 : ContDiff ℝ 3 (fun x => (conj (wOf wb p x * lyap.nf.A (IZOf wb p x.2, p)) * (RValOf lyap wb p x).1).re) :=
      Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hwa).mul hr1)
    have hre1 : ContDiff ℝ 3 (fun x => (RValOf lyap wb p x).1.re) := Complex.reCLM.contDiff.comp hr1
    have him1 : ContDiff ℝ 3 (fun x => (RValOf lyap wb p x).1.im) := Complex.imCLM.contDiff.comp hr1
    have hremI : ContDiff ℝ 3 (remIOf lyap wb p) :=
      (contDiff_const.mul h1).add (contDiff_const.mul ((hre1.mul hre1).add (him1.mul him1)))
    exact (wb.M0inv p).contDiff.comp
      ((hremI.prodMk (contDiff_const.mul (contDiff_snd.comp hR_cd))).const_smul (h0Of wb p)⁻¹)
  refine ⟨{
    θ₀ := angNearOne (A0Of lyap wb p),
    d₁ := wb.d1 p, d₂ := wb.d2 p,
    isStable₁ := decide (cf.cubic < 0), isStable₂ := decide (cf.β < 0),
    ν := wb.νOf p, b := (1 / 200) * wb.νOf p,
    f₁ := f1Of lyap wb p, g₁ := g1Of lyap wb p,
    hν_pos := hdb.1, hν_lt := hdb.2.1,
    hb_nonneg := by linarith [hdb.1],
    hb_le := by unfold graphC0; linarith [hdb.1],
    hd₁_lo := hdb.2.2.1, hd₁_hi := hdb.2.2.2.1,
    hd₂_lo := hdb.2.2.2.2.1, hd₂_hi := hdb.2.2.2.2.2.1,
    hstab₁ := hdb.2.2.2.2.2.2.1, hstab₂ := hdb.2.2.2.2.2.2.2,
    hf₁_per := hreg.2.2.2.2.2.1, hg₁_per := hreg.2.2.2.2.2.2,
    hf₁_smooth := hreg.2.2.2.1, hg₁_smooth := hreg.2.2.2.2.1,
    hf₁_bd := fun k hk q hq => by
      have hsum := norm_iteratedFDeriv_add_le' (x := q)
        (hf1A_cd.contDiffAt.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3))
        (hf1R_cd.contDiffAt.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3))
      have h1 := hAR ok hAR_sm hq k hk
      have h2 := hRR ok hRR_sm hq k hk
      have hterm1 : C_fA * h0Of wb p ≤ (1 / 400) * wb.νOf p := by
        rw [hν_eq]; dsimp only [h0Of]
        have := mul_le_mul_of_nonneg_right hfA_sm (by positivity : 0 ≤ p.2 ^ 2 * wb.sStar p)
        linarith
      have hterm2 : C_fR * p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) ≤ (1 / 400) * wb.νOf p := by
        rw [hν_eq]
        have hs_fac : p.2 ^ 4 * (wb.sStar p) ^ 2 * Real.sqrt (wb.sStar p) ≤ 1 := by
          have h1' : (wb.sStar p) ^ 2 ≤ 1 := pow_le_one₀ hs_pos.le ok.hs_le
          have h2' : (wb.sStar p) ^ 2 * Real.sqrt (wb.sStar p) ≤ 1 := by
            calc _ ≤ 1 * 1 := mul_le_mul h1' hsr_le (Real.sqrt_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc _ = p.2 ^ 4 * ((wb.sStar p) ^ 2 * Real.sqrt (wb.sStar p)) := by ring
            _ ≤ 1 * 1 := mul_le_mul hδ4_le h2' (by positivity) zero_le_one
            _ = 1 := one_mul 1
        have hmul := mul_le_mul_of_nonneg_right hfR_sm (by positivity : 0 ≤ p.2 ^ 2 * wb.sStar p)
        have hle : C_fR * p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) ≤
            (C_fR * wb.sStar p) * (p.2 ^ 2 * wb.sStar p) := by
          have : C_fR * p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) =
              (C_fR * wb.sStar p) * (p.2 ^ 2 * wb.sStar p) * (p.2 ^ 4 * (wb.sStar p) ^ 2 * Real.sqrt (wb.sStar p)) := by ring
          rw [this]
          exact le_trans (mul_le_mul_of_nonneg_left hs_fac (by positivity)) (mul_one _).le
        linarith
      unfold f1Of
      exact le_trans hsum (by linarith),
    hg₁_bd := fun k hk q hq => by
      have hsum := norm_iteratedFDeriv_add_le' (x := q)
        (hg1E_cd.contDiffAt.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3))
        (hg1R_cd.contDiffAt.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3))
      have h1 := hgE ok hsz_third hh0_r hq k hk
      have h2 := hgR ok hq k hk
      have hterm1 : C_gE * p.2 ^ 2 * h0Of wb p ≤ (1 / 400) * wb.νOf p := by
        rw [hν_eq]; dsimp only [h0Of]
        have hmul := mul_le_mul_of_nonneg_right hgE_sm (by positivity : 0 ≤ p.2 ^ 2 * wb.sStar p)
        have hle : C_gE * p.2 ^ 2 * (p.2 ^ 2 * wb.sStar p ^ 2) ≤
            (C_gE * wb.sStar p) * (p.2 ^ 2 * wb.sStar p) := by
          have : C_gE * p.2 ^ 2 * (p.2 ^ 2 * wb.sStar p ^ 2) =
              (C_gE * wb.sStar p) * (p.2 ^ 2 * wb.sStar p) * p.2 ^ 2 := by ring
          rw [this]
          exact le_trans (mul_le_mul_of_nonneg_left hδ2_le (by positivity)) (mul_one _).le
        linarith
      have hterm2 : C_gR * p.2 ^ 4 * (wb.sStar p) ^ 3 ≤ (1 / 400) * wb.νOf p := by
        rw [hν_eq]
        have hmul := mul_le_mul_of_nonneg_right hgR_sm (by positivity : 0 ≤ p.2 ^ 2 * wb.sStar p)
        have hle : C_gR * p.2 ^ 4 * (wb.sStar p) ^ 3 ≤
            (C_gR * wb.sStar p) * (p.2 ^ 2 * wb.sStar p) := by
          have : C_gR * p.2 ^ 4 * (wb.sStar p) ^ 3 =
              (C_gR * wb.sStar p) * (p.2 ^ 2 * wb.sStar p) * (p.2 ^ 2 * wb.sStar p) := by ring
          rw [this]
          have hfac : p.2 ^ 2 * wb.sStar p ≤ 1 := by
            calc p.2 ^ 2 * wb.sStar p ≤ 1 * 1 := mul_le_mul hδ2_le ok.hs_le hs_pos.le zero_le_one
              _ = 1 := one_mul 1
          exact le_trans (mul_le_mul_of_nonneg_left hfac (by positivity)) (mul_one _).le
        linarith
      unfold g1Of
      exact le_trans hsum (by linarith) },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma wedge_param_ok_of_smax {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf)
    {C_AR C_RR s_max : ℝ} (hC_AR : 0 < C_AR) (hC_RR : 0 < C_RR)
    (hs1 : s_max ≤ 1)
    (hs_r5 : s_max ≤ (lb.r / 5) ^ 2)
    (hs_rZ : s_max ≤ lb.r / (4 * (wb.cZ + 2)))
    (hs_Zsq : s_max ≤ 1 / (4 * (wb.cZ + 1)) ^ 2)
    (hs_AR : s_max ≤ 1 / (16 * max (8 * lb.M_A * wb.cM) C_AR))
    (hs_RR : s_max ≤ 1 / (16 * max (16 * lb.C_r0 * 4 ^ 10) C_RR))
    (hs_cM : s_max ≤ 1 / (8 * wb.cM))
    {p : CPar} (hδp : 0 < p.2) (hδl : p.2 ≤ min wb.δ₁ (min lb.r (1 / 2)))
    (hvp : 0 < |p.1|) (hvl : |p.1| ≤ min wb.c₁ lb.r)
    (hsign : cf.rho * cf.cubic * p.1 < 0)
    (hs_pos : 0 < wb.sStar p) (hs_sm : wb.sStar p ≤ s_max) :
    WedgeParamOK wb lb p := by
  have hcZ := wb.hcZ; have hcM := wb.hcM; have hr := lb.hr
  have hMA := lb.hMA; have hCr0 := lb.hCr0
  have hs_le : wb.sStar p ≤ 1 := le_trans hs_sm hs1
  have hsr : Real.sqrt (wb.sStar p) ≤ 1 := by simpa using Real.sqrt_le_sqrt hs_le
  have hδ_half : p.2 ≤ 1 / 2 := le_trans hδl (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ2_le : p.2 ^ 2 ≤ 1 := by nlinarith
  have hδ6_le : p.2 ^ 6 ≤ 1 := pow_le_one₀ hδp.le (by linarith)
  have hh0_le : h0Of wb p ≤ wb.sStar p := by dsimp only [h0Of]; nlinarith [hδ2_le, hs_le, hs_pos]
  have hs4_le : p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) ≤ wb.sStar p := by
    have h3 : (wb.sStar p) ^ 3 * Real.sqrt (wb.sStar p) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hs_pos.le hs_le) hsr (Real.sqrt_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have : p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) =
        wb.sStar p * (p.2 ^ 6 * ((wb.sStar p) ^ 3 * Real.sqrt (wb.sStar p))) := by ring
    rw [this]
    exact le_trans (mul_le_mul_of_nonneg_left
      (by calc _ ≤ 1 * 1 := mul_le_mul hδ6_le h3 (by positivity) zero_le_one
            _ = 1 := one_mul 1) hs_pos.le) (mul_one _).le
  refine {
    hδ_pos := hδp, hδ_le := hδl, hv_pos := hvp, hv_le := hvl, hsign := hsign,
    hs_le := hs_le,
    hs_small_r := by
      have h2 : Real.sqrt (wb.sStar p) ≤ lb.r / 5 :=
        (Real.sqrt_le_sqrt (le_trans hs_sm hs_r5)).trans_eq (Real.sqrt_sq (by positivity))
      linarith,
    hs_IZ := by
      have h2 : wb.sStar p * (4 * (wb.cZ + 2)) ≤ lb.r :=
        (le_div_iff₀ (by positivity)).mp (le_trans hs_sm hs_rZ)
      have h3 : max (3 / 2 * wb.sStar p) ((wb.cZ + 1) * wb.sStar p) ≤ (wb.cZ + 2) * wb.sStar p :=
        max_le (by nlinarith) (by nlinarith)
      nlinarith,
    hδ2_s_cM := by
      have h2 : wb.sStar p * (8 * wb.cM) ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp (le_trans hs_sm hs_cM)
      nlinarith [hδ2_le],
    hA_rat_sm := by
      have h2 : max (8 * lb.M_A * wb.cM) C_AR * wb.sStar p ≤ 1 / 16 := by
        have := (le_div_iff₀ (by positivity : 0 < 16 * max (8 * lb.M_A * wb.cM) C_AR)).mp
          (le_trans hs_sm hs_AR); linarith
      have := mul_le_mul (le_max_left (8 * lb.M_A * wb.cM) C_AR) hh0_le
        (by dsimp only [h0Of]; positivity) (by positivity)
      linarith,
    hZ_over_sqrt := by
      have h1' : wb.sStar p ≤ (1 / (4 * (wb.cZ + 1))) ^ 2 := by
        rw [div_pow, one_pow]; exact le_trans hs_sm hs_Zsq
      have h2 : Real.sqrt (wb.sStar p) ≤ 1 / (4 * (wb.cZ + 1)) :=
        (Real.sqrt_le_sqrt h1').trans_eq (Real.sqrt_sq (by positivity))
      have h3 := (le_div_iff₀ (by positivity : 0 < 4 * (wb.cZ + 1))).mp h2
      nlinarith [Real.sqrt_nonneg (wb.sStar p)],
    hrem_rat_sm := by
      have h2 : max (16 * lb.C_r0 * 4 ^ 10) C_RR * wb.sStar p ≤ 1 / 16 := by
        have h := (le_div_iff₀ (by positivity : 0 < 16 * max (16 * lb.C_r0 * 4 ^ 10) C_RR)).mp
          (le_trans hs_sm hs_RR)
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
        calc max (16 * lb.C_r0 * 4 ^ 10) C_RR * wb.sStar p * 16
            = wb.sStar p * (16 * max (16 * lb.C_r0 * 4 ^ 10) C_RR) := by ring
          _ ≤ 1 := h
      have h3 := mul_le_mul (le_max_left (16 * lb.C_r0 * 4 ^ 10) C_RR) hs4_le (by positivity) (by positivity)
      have heq : 16 * lb.C_r0 * 4 ^ 10 * p.2 ^ 6 * wb.sStar p ^ 4 * √(wb.sStar p) =
          16 * lb.C_r0 * 4 ^ 10 * (p.2 ^ 6 * wb.sStar p ^ 4 * √(wb.sStar p)) := by ring
      rw [heq]; exact le_trans h3 (le_trans h2 (by norm_num)) }

private lemma wedge_box_small_params {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf)
    (hL : cf.cubic ≠ 0) {C_AR C_fA C_RR C_fR C_gE C_gR : ℝ}
    (hC_AR : 0 < C_AR) (hC_fA : 0 < C_fA) (hC_RR : 0 < C_RR)
    (hC_fR : 0 < C_fR) (hC_gE : 0 < C_gE) (hC_gR : 0 < C_gR) :
    ∃ c₂ δ₂ : ℝ, 0 < c₂ ∧ 0 < δ₂ ∧
      ∀ p : CPar, 0 < p.2 → p.2 ≤ δ₂ → 0 < |p.1| → |p.1| ≤ c₂ →
        cf.rho * cf.cubic * p.1 < 0 →
        WedgeParamOK wb lb p ∧
        C_AR * h0Of wb p ≤ 1 / 8 ∧
        C_RR * p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) ≤ 1 / 8 ∧
        ‖(wb.sStar p, wb.ZStar p)‖ ≤ lb.r / 3 ∧
        h0Of wb p * wb.cM ≤ lb.r / 4 ∧
        C_fA * wb.sStar p ≤ |cf.cubic| / 1600 ∧
        C_fR * wb.sStar p ≤ |cf.cubic| / 1600 ∧
        C_gE * wb.sStar p ≤ |cf.cubic| / 1600 ∧
        C_gR * wb.sStar p ≤ |cf.cubic| / 1600 := by
  have hLabs : 0 < |cf.cubic| := abs_pos.mpr hL
  have hc₁ := wb.hc₁; have hδ₁ := wb.hδ₁; have hcHi := wb.hcHi; have hcZ := wb.hcZ
  have hcM := wb.hcM; have hr := lb.hr; have hMA := lb.hMA; have hCr0 := lb.hCr0
  let sA : ℝ := min 1 (min ((lb.r / 5) ^ 2) (min (lb.r / (4 * (wb.cZ + 2))) (1 / (4 * (wb.cZ + 1)) ^ 2)))
  let sB : ℝ := min (1 / (16 * max (8 * lb.M_A * wb.cM) C_AR))
    (min (1 / (16 * max (16 * lb.C_r0 * 4 ^ 10) C_RR))
    (min (1 / (8 * wb.cM)) (lb.r / (4 * max 1 wb.cM))))
  let sC : ℝ := min (|cf.cubic| / (1600 * max C_fA C_fR)) (|cf.cubic| / (1600 * max C_gE C_gR))
  let s_max : ℝ := min sA (min sB sC)
  have hsA_pos : 0 < sA := by positivity
  have hsB_pos : 0 < sB := by positivity
  have hsC_pos : 0 < sC := by positivity
  have hs_max_pos : 0 < s_max := by positivity
  let c₂ : ℝ := min (min wb.c₁ lb.r) (s_max / wb.cHi)
  let δ₂ : ℝ := min wb.δ₁ (min lb.r (1 / 2))
  refine ⟨c₂, δ₂, by positivity, by positivity, fun p hδp hδl hvp hvl hsign => ?_⟩
  have hv1 : |p.1| ≤ wb.c₁ := le_trans hvl (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos hδp]; exact le_trans hδl (min_le_left _ _)
  have hs_pos : 0 < wb.sStar p := lt_of_lt_of_le (mul_pos wb.hcLo hvp) (wb.hs_lo p hv1 hδ1 hsign)
  have hs_sm : wb.sStar p ≤ s_max := by
    have h1 := wb.hs_hi p hv1 hδ1 hsign
    have h2 := (le_div_iff₀' wb.hcHi).mp (le_trans hvl (min_le_right _ _))
    linarith
  have hsA_le : s_max ≤ sA := min_le_left _ _
  have hsB_le : s_max ≤ sB := le_trans (min_le_right _ _) (min_le_left _ _)
  have hsC_le : s_max ≤ sC := le_trans (min_le_right _ _) (min_le_right _ _)
  have ok := wedge_param_ok_of_smax wb lb hC_AR hC_RR
    (le_trans hsA_le (min_le_left _ _))
    (le_trans hsA_le (le_trans (min_le_right _ _) (min_le_left _ _)))
    (le_trans hsA_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    (le_trans hsA_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    (le_trans hsB_le (min_le_left _ _))
    (le_trans hsB_le (le_trans (min_le_right _ _) (min_le_left _ _)))
    (le_trans hsB_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    hδp hδl hvp (le_trans hvl (min_le_left _ _)) hsign hs_pos hs_sm
  have hδ_half : p.2 ≤ 1 / 2 := le_trans hδl (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ2_le : p.2 ^ 2 ≤ 1 := by nlinarith
  have hδ6_le : p.2 ^ 6 ≤ 1 := pow_le_one₀ hδp.le (by linarith)
  have hsr : Real.sqrt (wb.sStar p) ≤ 1 := by simpa using Real.sqrt_le_sqrt ok.hs_le
  have hh0_le : h0Of wb p ≤ wb.sStar p := by dsimp only [h0Of]; nlinarith [hδ2_le, ok.hs_le, hs_pos]
  have hs4_le : p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) ≤ wb.sStar p := by
    have h3 : (wb.sStar p) ^ 3 * Real.sqrt (wb.sStar p) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hs_pos.le ok.hs_le) hsr (Real.sqrt_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have : p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) =
        wb.sStar p * (p.2 ^ 6 * ((wb.sStar p) ^ 3 * Real.sqrt (wb.sStar p))) := by ring
    rw [this]
    exact le_trans (mul_le_mul_of_nonneg_left
      (by calc _ ≤ 1 * 1 := mul_le_mul hδ6_le h3 (by positivity) zero_le_one
            _ = 1 := one_mul 1) hs_pos.le) (mul_one _).le
  have hAR_sm : C_AR * h0Of wb p ≤ 1 / 8 := by
    have h2 : max (8 * lb.M_A * wb.cM) C_AR * wb.sStar p ≤ 1 / 16 := by
      have := (le_div_iff₀ (by positivity : 0 < 16 * max (8 * lb.M_A * wb.cM) C_AR)).mp
        (le_trans hs_sm (le_trans hsB_le (min_le_left _ _))); linarith
    have := mul_le_mul (le_max_right (8 * lb.M_A * wb.cM) C_AR) hh0_le ok.h0_pos.le (by positivity)
    linarith
  have hRR_sm : C_RR * p.2 ^ 6 * (wb.sStar p) ^ 4 * Real.sqrt (wb.sStar p) ≤ 1 / 8 := by
    have h2 : max (16 * lb.C_r0 * 4 ^ 10) C_RR * wb.sStar p ≤ 1 / 16 := by
      have h := (le_div_iff₀ (by positivity : 0 < 16 * max (16 * lb.C_r0 * 4 ^ 10) C_RR)).mp
        (le_trans hs_sm (le_trans hsB_le (le_trans (min_le_right _ _) (min_le_left _ _))))
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
      calc max (16 * lb.C_r0 * 4 ^ 10) C_RR * wb.sStar p * 16
          = wb.sStar p * (16 * max (16 * lb.C_r0 * 4 ^ 10) C_RR) := by ring
        _ ≤ 1 := h
    have h3 := mul_le_mul (le_max_right (16 * lb.C_r0 * 4 ^ 10) C_RR) hs4_le (by positivity) (by positivity)
    have heq : C_RR * p.2 ^ 6 * wb.sStar p ^ 4 * √(wb.sStar p) =
        C_RR * (p.2 ^ 6 * wb.sStar p ^ 4 * √(wb.sStar p)) := by ring
    rw [heq]; exact le_trans h3 (le_trans h2 (by norm_num))
  have hsz_third : ‖(wb.sStar p, wb.ZStar p)‖ ≤ lb.r / 3 := by
    have h2 : wb.sStar p * (4 * (wb.cZ + 2)) ≤ lb.r := (le_div_iff₀ (by positivity)).mp
      (le_trans hs_sm (le_trans hsA_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs_pos]
    exact max_le (by nlinarith) (by nlinarith [wb.hZ_bd p hv1 hδ1 hsign])
  have hh0_r : h0Of wb p * wb.cM ≤ lb.r / 4 := by
    have h2 : wb.sStar p * (4 * max 1 wb.cM) ≤ lb.r := (le_div_iff₀ (by positivity)).mp
      (le_trans hs_sm (le_trans hsB_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
    have := mul_le_mul hh0_le (le_max_right 1 wb.cM) wb.hcM.le hs_pos.le
    nlinarith
  have hf1_sm : max C_fA C_fR * wb.sStar p ≤ |cf.cubic| / 1600 := by
    have := (le_div_iff₀ (by positivity : 0 < 1600 * max C_fA C_fR)).mp
      (le_trans hs_sm (le_trans hsC_le (min_le_left _ _))); linarith
  have hg1_sm : max C_gE C_gR * wb.sStar p ≤ |cf.cubic| / 1600 := by
    have := (le_div_iff₀ (by positivity : 0 < 1600 * max C_gE C_gR)).mp
      (le_trans hs_sm (le_trans hsC_le (min_le_right _ _))); linarith
  exact ⟨ok, hAR_sm, hRR_sm, hsz_third, hh0_r,
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs_pos.le) hf1_sm,
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs_pos.le) hf1_sm,
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs_pos.le) hg1_sm,
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs_pos.le) hg1_sm⟩

private lemma build_wedgeBoxFamily {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (lb : LocalNFBounds lyap.nf)
    (hL : cf.cubic ≠ 0) :
    Nonempty (WedgeBoxFamily wb lb) := by
  obtain ⟨C_phi, C_wi, C_w, hC_phi, hC_wi, hC_w, hpw⟩ := wedge_phi_w_C3_bounds wb lb
  obtain ⟨C_A1, C_Ai, hC_A1, hC_Ai, hAi⟩ := wedge_A_inv_C3_bounds wb lb
  obtain ⟨C_AR, C_fA, hC_AR, hC_fA, hAR⟩ :=
    wedge_ARatio_C3_bound wb lb hC_A1 (fun {p} ok {q} hq i hi1 hi3 => (hAi ok hq).1 i hi1 hi3)
  obtain ⟨C_R, hC_R, hR⟩ :=
    wedge_RVal_C3_bound wb lb hC_phi (fun {p} ok {q} hq k hk => (hpw ok hq).1 k hk)
  obtain ⟨C_RR, C_fR, hC_RR, hC_fR, hRR⟩ :=
    wedge_remRatio_C3_bound wb lb hC_wi hC_Ai hC_R
      (fun {p} ok {q} hq k hk => (hpw ok hq).2.1 k hk)
      (fun {p} ok {q} hq k hk => (hAi ok hq).2 k hk)
      (fun {p} ok {q} hq k hk => hR ok hq k hk)
  obtain ⟨C_gE, hC_gE, hgE⟩ := wedge_g1Eq_C3_bound wb lb
  obtain ⟨C_gR, hC_gR, hgR⟩ :=
    wedge_g1Rem_C3_bound wb lb hC_w hC_A1 hC_R
      (fun {p} ok {q} hq k hk => (hpw ok hq).2.2 k hk)
      (fun {p} ok {q} hq i hi1 hi3 => (hAi ok hq).1 i hi1 hi3)
      (fun {p} ok {q} hq k hk => hR ok hq k hk)
  obtain ⟨c₂, δ₂, hc₂, hδ₂, hcond⟩ :=
    wedge_box_small_params wb lb hL hC_AR hC_fA hC_RR hC_fR hC_gE hC_gR
  let mkBox : ∀ p : CPar, 0 < p.2 → p.2 ≤ δ₂ → 0 < |p.1| → |p.1| ≤ c₂ →
      cf.rho * cf.cubic * p.1 < 0 → _ := fun p hδp hδl hvp hvl hsign =>
    let hc := hcond p hδp hδl hvp hvl hsign
    build_wedgeBox_at wb lb hC_AR hC_fA hC_RR hC_fR hC_gE hC_gR hAR hRR hgE hgR
      hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
      hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2
  exact ⟨{
    c₂ := c₂, δ₂ := δ₂, hc₂ := hc₂, hδ₂ := hδ₂,
    ok := fun p hδp hδl hvp hvl hsign => (hcond p hδp hδl hvp hvl hsign).1,
    box := fun p hδp hδl hvp hvl hsign => (mkBox p hδp hδl hvp hvl hsign).1,
    box_θ₀ := fun p hδp hδl hvp hvl hsign => (mkBox p hδp hδl hvp hvl hsign).2.1,
    box_d₁ := fun p hδp hδl hvp hvl hsign => (mkBox p hδp hδl hvp hvl hsign).2.2.1,
    box_d₂ := fun p hδp hδl hvp hvl hsign => (mkBox p hδp hδl hvp hvl hsign).2.2.2.1,
    box_s₁ := fun p hδp hδl hvp hvl hsign => (mkBox p hδp hδl hvp hvl hsign).2.2.2.2.1,
    box_s₂ := fun p hδp hδl hvp hvl hsign => (mkBox p hδp hδl hvp hvl hsign).2.2.2.2.2.1,
    box_ν := fun p hδp hδl hvp hvl hsign => (mkBox p hδp hδl hvp hvl hsign).2.2.2.2.2.2.1,
    box_b := fun p hδp hδl hvp hvl hsign => (mkBox p hδp hδl hvp hvl hsign).2.2.2.2.2.2.2.1,
    box_f₁ := fun p hδp hδl hvp hvl hsign => (mkBox p hδp hδl hvp hvl hsign).2.2.2.2.2.2.2.2.1,
    box_g₁ := fun p hδp hδl hvp hvl hsign => (mkBox p hδp hδl hvp hvl hsign).2.2.2.2.2.2.2.2.2 }⟩

/-! ### Section 4: Section-space charts, `C²` invariant circles, shrinking, and normal hyperbolicity -/

/-- Explicit local inverse of `nf.toSect (·, p)` for `p.2 > 0`. -/
private def invToSect {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (nf : NormalFormData hyp ret red hc) (p : CPar) (x : Sect) : CState :=
  let d := x - branch (scaledPar crit p.1 p.2)
  nf.toNF ((wChart cf.a (d.1 / p.2, d.2.1 / p.2 ^ 2), d.2.2 / p.2 ^ 2), p)

/-- Local two-sided invertibility, `C³` regularity, and componentwise shrinking bounds for `nf.toSect`. -/
private structure LocalSectBounds {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (nf : NormalFormData hyp ret red hc) where
  r_s : ℝ
  C_sh : ℝ
  hr_s : 0 < r_s
  hC_sh : 0 < C_sh
  hinv_left : ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ r_s → ∀ u : CState, ‖u‖ ≤ r_s →
    invToSect nf p (nf.toSect (u, p)) = u
  hinv_right : ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ r_s → ∀ u : CState, ‖u‖ ≤ r_s →
    ∀ᶠ x in 𝓝 (nf.toSect (u, p)), nf.toSect (invToSect nf p x, p) = x
  htoSect_cd : ∀ (p : CPar), ‖p‖ ≤ r_s → ∀ u : CState, ‖u‖ ≤ r_s →
    ContDiffAt ℝ 3 (fun v => nf.toSect (v, p)) u
  hinv_cd : ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ r_s → ∀ u : CState, ‖u‖ ≤ r_s →
    ContDiffAt ℝ 3 (invToSect nf p) (nf.toSect (u, p))
  hshrink : ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ r_s → ∀ u : CState, ‖u‖ ≤ r_s →
    |(nf.toSect (u, p) - branch (scaledPar crit p.1 p.2)).1| ≤ C_sh * p.2 * ‖u‖ ∧
    ‖(nf.toSect (u, p) - branch (scaledPar crit p.1 p.2)).2‖ ≤ C_sh * p.2 ^ 2 * ‖u‖

private lemma build_localSectBounds {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (ha : 0 < cf.a) (nf : NormalFormData hyp ret red hc) :
    Nonempty (LocalSectBounds nf) := by
  let Φ : CState × CPar → Sect := fun q =>
    ((fromW cf.a (nf.fromNF q).1).1, (fromW cf.a (nf.fromNF q).1).2, (nf.fromNF q).2)
  have hf0 : nf.fromNF (0, 0) = 0 := (nf.fixesZero.self_of_nhds).2.1
  have hfn_t : Tendsto nf.fromNF (𝓝 (0, 0)) (𝓝 0) := by
    simpa [hf0] using nf.smoothFrom.atBase.continuousAt.tendsto
  have hfw_t : Tendsto (fun q : CState × CPar => (nf.fromNF q).1) (𝓝 (0, 0)) (𝓝 0) :=
    (continuous_fst.tendsto (0 : CState)).comp hfn_t
  have hΦ_t : Tendsto Φ (𝓝 (0, 0)) (𝓝 0) := by
    have h1 := (fromW_smooth ha).atBase.continuousAt.tendsto.comp hfw_t
    rw [fromW_zero ha] at h1
    have h2 : Tendsto (fun q : CState × CPar => (nf.fromNF q).2) (𝓝 (0, 0)) (𝓝 0) :=
      (continuous_snd.tendsto (0 : CState)).comp hfn_t
    exact ((continuous_fst.tendsto (0 : ℝ × ℝ)).comp h1).prodMk_nhds
      (((continuous_snd.tendsto (0 : ℝ × ℝ)).comp h1).prodMk_nhds h2)
  have hfp_t : Tendsto (fun q : CState × CPar => (nf.fromNF q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) :=
    hfn_t.prodMk_nhds (continuous_snd.tendsto _)
  have hΦ_sm : SmoothNear Φ (0, 0) := by
    filter_upwards [nf.smoothFrom, hfw_t.eventually (fromW_smooth ha)] with q hfn hfw
    have h1 := hfw.comp q hfn.fst
    exact h1.fst.prodMk (h1.snd.prodMk hfn.snd)
  have hgood : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      ContDiffAt ℝ ∞ nf.toSect q ∧
      ContDiffAt ℝ ∞ Φ q ∧
      nf.toNF (nf.fromNF q, q.2) = q.1 ∧
      wChart cf.a (fromW cf.a (nf.fromNF q).1) = (nf.fromNF q).1 ∧
      (∀ᶠ y : CState in 𝓝 (nf.fromNF q),
        ContDiffAt ℝ ∞ nf.toNF (y, q.2) ∧
        nf.fromNF (nf.toNF (y, q.2), q.2) = y) ∧
      (∀ᶠ s : ℝ × ℝ in 𝓝 (fromW cf.a (nf.fromNF q).1),
        ContDiffAt ℝ ∞ (wChart cf.a) s ∧
        fromW cf.a (wChart cf.a s) = s) := by
    have ht1 : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        ∀ᶠ y : CState in 𝓝 (nf.fromNF q),
          ContDiffAt ℝ ∞ nf.toNF (y, q.2) ∧ nf.fromNF (nf.toNF (y, q.2), q.2) = y := by
      have hnb : ∀ᶠ r : CState × CPar in 𝓝 (0, 0),
          ContDiffAt ℝ ∞ nf.toNF r ∧ nf.fromNF (nf.toNF r, r.2) = r.1 :=
        nf.smoothTo.and (nf.conjugacy.mono fun _ h => h.2.1)
      filter_upwards [hfp_t.eventually hnb.eventually_nhds] with q hq
      exact ((continuous_id.prodMk continuous_const).tendsto (nf.fromNF q)).eventually hq
    have ht2 : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        ∀ᶠ s : ℝ × ℝ in 𝓝 (fromW cf.a (nf.fromNF q).1),
          ContDiffAt ℝ ∞ (wChart cf.a) s ∧ fromW cf.a (wChart cf.a s) = s := by
      have hnb : ∀ᶠ s : ℝ × ℝ in 𝓝 (0, 0),
          ContDiffAt ℝ ∞ (wChart cf.a) s ∧ fromW cf.a (wChart cf.a s) = s :=
        (wChart_smooth ha).and (fromW_wChart ha)
      have hft : Tendsto (fun q : CState × CPar => fromW cf.a (nf.fromNF q).1) (𝓝 (0, 0)) (𝓝 (0 : ℝ × ℝ)) := by
        have h := (fromW_smooth ha).atBase.continuousAt.tendsto.comp hfw_t
        rw [fromW_zero ha] at h; exact h
      exact hft.eventually hnb.eventually_nhds
    filter_upwards [nf.smoothToSect, hΦ_sm, nf.conjugacy, hfw_t.eventually (wChart_fromW ha), ht1, ht2]
      with q hts hφ hc hwf h1 h2
    exact ⟨hts, hφ, hc.1, hwf, h1, h2⟩
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp nf.fixesZero
  let r_s : ℝ := min ρ₁ ρ₂ / 2
  have hr_s : 0 < r_s := by positivity
  have hmem₁ : ∀ (p : CPar) (u : CState), ‖p‖ ≤ r_s → ‖u‖ ≤ r_s → dist (u, p) (0, 0) < ρ₁ :=
    fun p u hp hu => by
      have hle : dist (u, p) (0, 0) ≤ r_s := by
        change dist (u, p) (0 : CState × CPar) ≤ r_s; rw [dist_zero_right, Prod.norm_def]; exact max_le hu hp
      exact lt_of_le_of_lt hle (lt_of_lt_of_le (half_lt_self (by positivity)) (min_le_left _ _))
  have hmem₂ : ∀ (p : CPar), ‖p‖ ≤ r_s → dist p 0 < ρ₂ := fun p hp =>
    lt_of_le_of_lt (by rwa [dist_zero_right])
      (lt_of_lt_of_le (half_lt_self (by positivity)) (min_le_right _ _))
  let K : Set (CState × CPar) := Metric.closedBall 0 r_s ×ˢ Metric.closedBall 0 r_s
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKne : K.Nonempty := ⟨(0, 0), Metric.mem_closedBall_self hr_s.le, Metric.mem_closedBall_self hr_s.le⟩
  obtain ⟨C_sh, hC_sh, hC_sh_bd⟩ := compact_C3_bound hKc hKne (f := Φ) fun q hq =>
    ((hball₁ (hmem₁ q.2 q.1 (by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1))).2.1).of_le (by simp : (3 : ℕ∞ω) ≤ ∞)
  refine ⟨{
    r_s := r_s, C_sh := C_sh, hr_s := hr_s, hC_sh := hC_sh,
    hinv_left := fun p hδp hp u hu => by
      have hg := hball₁ (hmem₁ p u hp hu)
      have hdef := nf.toSectDef (u, p)
      have hd : nf.toSect (u, p) - branch (scaledPar crit p.1 p.2) =
          (p.2 * (fromW cf.a (nf.fromNF (u, p)).1).1,
           p.2 ^ 2 * (fromW cf.a (nf.fromNF (u, p)).1).2,
           p.2 ^ 2 * (nf.fromNF (u, p)).2) := by rw [hdef]; abel
      unfold invToSect; rw [hd]
      have hδne : p.2 ≠ 0 := hδp.ne'
      simp only [mul_div_cancel_left₀ _ hδne, mul_div_cancel_left₀ _ (pow_ne_zero 2 hδne)]
      rw [hg.2.2.2.1, hg.2.2.1],
    hinv_right := fun p hδp hp u hu => by
      have hg := hball₁ (hmem₁ p u hp hu)
      have hδne : p.2 ≠ 0 := hδp.ne'
      let sc : Sect → (ℝ × ℝ) × ℝ := fun x =>
        (((x - branch (scaledPar crit p.1 p.2)).1 / p.2,
          (x - branch (scaledPar crit p.1 p.2)).2.1 / p.2 ^ 2),
         (x - branch (scaledPar crit p.1 p.2)).2.2 / p.2 ^ 2)
      have hsc_cont : Continuous sc := by fun_prop
      have hsc_at : sc (nf.toSect (u, p)) = (fromW cf.a (nf.fromNF (u, p)).1, (nf.fromNF (u, p)).2) := by
        have hd : nf.toSect (u, p) - branch (scaledPar crit p.1 p.2) =
            (p.2 * (fromW cf.a (nf.fromNF (u, p)).1).1,
             p.2 ^ 2 * (fromW cf.a (nf.fromNF (u, p)).1).2,
             p.2 ^ 2 * (nf.fromNF (u, p)).2) := by rw [nf.toSectDef (u, p)]; abel
        dsimp only [sc]; rw [hd]
        simp only [mul_div_cancel_left₀ _ hδne, mul_div_cancel_left₀ _ (pow_ne_zero 2 hδne)]
      have ht_s : Tendsto (fun x : Sect => (sc x).1)
          (𝓝 (nf.toSect (u, p))) (𝓝 (fromW cf.a (nf.fromNF (u, p)).1)) := by
        have h := (continuous_fst.comp hsc_cont).tendsto (nf.toSect (u, p))
        have h1 : (sc (nf.toSect (u, p))).1 = fromW cf.a (nf.fromNF (u, p)).1 := congrArg Prod.fst hsc_at
        change Tendsto (Prod.fst ∘ sc) _ _ ; rwa [← h1]
      have ht_y : Tendsto (fun x : Sect => (wChart cf.a (sc x).1, (sc x).2))
          (𝓝 (nf.toSect (u, p))) (𝓝 (nf.fromNF (u, p))) := by
        have hw0 : ContDiffAt ℝ ∞ (wChart cf.a) (fromW cf.a (nf.fromNF (u, p)).1) := hg.2.2.2.2.2.self_of_nhds.1
        have h1 := hw0.continuousAt.tendsto.comp ht_s
        rw [hg.2.2.2.1] at h1
        have h2 : Tendsto (fun x : Sect => (sc x).2) (𝓝 (nf.toSect (u, p))) (𝓝 (nf.fromNF (u, p)).2) := by
          have h := (continuous_snd.comp hsc_cont).tendsto (nf.toSect (u, p))
          have hs2 : (sc (nf.toSect (u, p))).2 = (nf.fromNF (u, p)).2 := congrArg Prod.snd hsc_at
          change Tendsto (Prod.snd ∘ sc) _ _ ; rwa [← hs2]
        exact h1.prodMk_nhds h2
      filter_upwards [ht_s.eventually hg.2.2.2.2.2, ht_y.eventually hg.2.2.2.2.1] with x hs hy
      rw [nf.toSectDef (invToSect nf p x, p)]
      have hfn : nf.fromNF (invToSect nf p x, p) = (wChart cf.a (sc x).1, (sc x).2) := hy.2
      rw [hfn, hs.2]
      apply Prod.ext
      · simp [sc, mul_div_cancel₀ _ hδne]
      · apply Prod.ext <;> simp [sc, mul_div_cancel₀ _ (pow_ne_zero 2 hδne)],
    htoSect_cd := fun p hp u hu =>
      (((hball₁ (hmem₁ p u hp hu)).1.comp u (contDiffAt_id.prodMk contDiffAt_const)).of_le
        (by simp : (3 : ℕ∞ω) ≤ ∞)),
    hinv_cd := fun p hδp hp u hu => by
      have hg := hball₁ (hmem₁ p u hp hu)
      have hδne : p.2 ≠ 0 := hδp.ne'
      let sc : Sect → (ℝ × ℝ) × ℝ := fun x =>
        (((x - branch (scaledPar crit p.1 p.2)).1 / p.2,
          (x - branch (scaledPar crit p.1 p.2)).2.1 / p.2 ^ 2),
         (x - branch (scaledPar crit p.1 p.2)).2.2 / p.2 ^ 2)
      have hsc_cd : ContDiff ℝ ∞ sc := by fun_prop
      have hsc_at : sc (nf.toSect (u, p)) = (fromW cf.a (nf.fromNF (u, p)).1, (nf.fromNF (u, p)).2) := by
        have hd : nf.toSect (u, p) - branch (scaledPar crit p.1 p.2) =
            (p.2 * (fromW cf.a (nf.fromNF (u, p)).1).1,
             p.2 ^ 2 * (fromW cf.a (nf.fromNF (u, p)).1).2,
             p.2 ^ 2 * (nf.fromNF (u, p)).2) := by rw [nf.toSectDef (u, p)]; abel
        dsimp only [sc]; rw [hd]
        simp only [mul_div_cancel_left₀ _ hδne, mul_div_cancel_left₀ _ (pow_ne_zero 2 hδne)]
      have hw_cd : ContDiffAt ℝ ∞ (fun x : Sect => (wChart cf.a (sc x).1, (sc x).2)) (nf.toSect (u, p)) := by
        have hw0 : ContDiffAt ℝ ∞ (wChart cf.a) (sc (nf.toSect (u, p))).1 := by
          rw [congrArg Prod.fst hsc_at]; exact hg.2.2.2.2.2.self_of_nhds.1
        have h1 : ContDiffAt ℝ ∞ (fun x : Sect => wChart cf.a (sc x).1) (nf.toSect (u, p)) :=
          ContDiffAt.comp (g := wChart cf.a) (f := fun x : Sect => (sc x).1) (nf.toSect (u, p))
            hw0 hsc_cd.fst.contDiffAt
        exact h1.prodMk hsc_cd.snd.contDiffAt
      have hval : (wChart cf.a (sc (nf.toSect (u, p))).1, (sc (nf.toSect (u, p))).2) = nf.fromNF (u, p) := by
        rw [hsc_at, hg.2.2.2.1]
      have hto_cd : ContDiffAt ℝ ∞ (fun y : CState => nf.toNF (y, p))
          (wChart cf.a (sc (nf.toSect (u, p))).1, (sc (nf.toSect (u, p))).2) := by
        rw [hval]
        exact hg.2.2.2.2.1.self_of_nhds.1.comp (nf.fromNF (u, p)) (contDiffAt_id.prodMk contDiffAt_const)
      have hcomp : ContDiffAt ℝ ∞ (fun x : Sect => nf.toNF ((wChart cf.a (sc x).1, (sc x).2), p))
          (nf.toSect (u, p)) :=
        ContDiffAt.comp (g := fun y : CState => nf.toNF (y, p))
          (f := fun x : Sect => (wChart cf.a (sc x).1, (sc x).2)) (nf.toSect (u, p)) hto_cd hw_cd
      exact hcomp.of_le (by simp : (3 : ℕ∞ω) ≤ ∞),
    hshrink := fun p hδp hp u hu => by
      have hΦ0 : Φ (0, p) = 0 := by
        simp [Φ, (hball₂ (hmem₂ p hp)).2.1, fromW_zero ha]
      have hdiff : ∀ v ∈ Metric.closedBall (0 : CState) r_s,
          DifferentiableAt ℝ (fun w : CState => Φ (w, p)) v := fun v hv =>
        (((hball₁ (hmem₁ p v hp (by simpa [Metric.mem_closedBall, dist_zero_right] using hv))).2.1).comp v
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      have hbd : ∀ v ∈ Metric.closedBall (0 : CState) r_s,
          ‖fderiv ℝ (fun w : CState => Φ (w, p)) v‖ ≤ C_sh := fun v hv => by
        have h1 := iteratedFDeriv_slice_le (k := 1)
          (((hball₁ (hmem₁ p v hp (by simpa [Metric.mem_closedBall, dist_zero_right] using hv))).2.1).of_le
            (by simp : (1 : ℕ∞ω) ≤ ∞))
        rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at h1
        have h2 := hC_sh_bd 1 (by omega) (v, p) ⟨hv, by simpa [Metric.mem_closedBall, dist_zero_right] using hp⟩
        rw [norm_iteratedFDeriv_one] at h2
        exact le_trans h1 h2
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.closedBall (0 : CState) r_s)
        hdiff hbd (convex_closedBall 0 r_s) (Metric.mem_closedBall_self hr_s.le)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)
      rw [hΦ0, sub_zero, sub_zero] at hmvt
      have hd : nf.toSect (u, p) - branch (scaledPar crit p.1 p.2) =
          (p.2 * (Φ (u, p)).1, p.2 ^ 2 * (Φ (u, p)).2.1, p.2 ^ 2 * (Φ (u, p)).2.2) := by
        rw [nf.toSectDef (u, p)]; simp [Φ]
      rw [hd]
      have h1 : |(Φ (u, p)).1| ≤ C_sh * ‖u‖ :=
        le_trans (by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _) hmvt
      have h2 : ‖(Φ (u, p)).2‖ ≤ C_sh * ‖u‖ :=
        le_trans (by rw [Prod.norm_def]; exact le_max_right _ _) hmvt
      refine ⟨?_, ?_⟩
      · rw [abs_mul, abs_of_pos hδp]
        calc p.2 * |(Φ (u, p)).1| ≤ p.2 * (C_sh * ‖u‖) := mul_le_mul_of_nonneg_left h1 hδp.le
          _ = C_sh * p.2 * ‖u‖ := by ring
      · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hδp)]
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h2
        exact max_le
          (by calc p.2 ^ 2 * |(Φ (u, p)).2.1| ≤ p.2 ^ 2 * (C_sh * ‖u‖) :=
                    mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) h2) (sq_nonneg _)
                _ = C_sh * p.2 ^ 2 * ‖u‖ := by ring)
          (by calc p.2 ^ 2 * |(Φ (u, p)).2.2| ≤ p.2 ^ 2 * (C_sh * ‖u‖) :=
                    mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) h2) (sq_nonneg _)
                _ = C_sh * p.2 ^ 2 * ‖u‖ := by ring) }⟩

/-- Section-space chart `(θ, u) ↦ nf.toSect (toNFState wb p (θ, u), p)`. -/
private def chartMapOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (wb : WedgeBase lyap) (p : CPar) (q : ℝ × Normal) : Sect :=
  lyap.nf.toSect (toNFState wb p q, p)

/-- Local inverse of `toNFState wb p` around angle `θ₀`. -/
private def fromNFStateOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wb : WedgeBase lyap) (p : CPar) (θ₀ : ℝ) (x : CState) : ℝ × Normal :=
  (θ₀ + angNearOne (x.1 * Complex.exp (-(Complex.I * (θ₀ : ℂ)))),
   wb.M0inv p ((h0Of wb p)⁻¹ • (‖x.1‖ ^ 2 - wb.sStar p, x.2 - wb.ZStar p)))

private def invChartMapOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (wb : WedgeBase lyap) (p : CPar) (θ₀ : ℝ) (x : Sect) : ℝ × Normal :=
  fromNFStateOf wb p θ₀ (invToSect lyap.nf p x)

private lemma toNFState_norm_le {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    {p : CPar} (ok : WedgeParamOK wb lb p) (q : ℝ × Normal) :
    ‖toNFState wb p q‖ ≤ 2 * Real.sqrt (wb.sStar p) := by
  have hIZ := ok.hIZ_bounds q.2
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖wOf wb p q‖ ≤ _
    simp only [wOf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 : Real.sqrt (IZOf wb p q.2).1 ≤ Real.sqrt (4 * wb.sStar p) :=
      Real.sqrt_le_sqrt (by linarith [ok.hs_pos, hIZ.2.1.2])
    rwa [show (4 : ℝ) * wb.sStar p = 2 ^ 2 * wb.sStar p by ring,
         Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)] at h1
  · rw [Real.norm_eq_abs]
    have hsr : Real.sqrt (wb.sStar p) ≤ 1 := by simpa using Real.sqrt_le_sqrt ok.hs_le
    have hZ : |(IZOf wb p q.2).2| ≤ (wb.cZ + 1) * wb.sStar p := hIZ.2.2.1
    have hsq : wb.sStar p = Real.sqrt (wb.sStar p) * Real.sqrt (wb.sStar p) :=
      (Real.mul_self_sqrt ok.hs_pos.le).symm
    calc |(IZOf wb p q.2).2| ≤ (wb.cZ + 1) * wb.sStar p := hZ
      _ = (wb.cZ * Real.sqrt (wb.sStar p) + Real.sqrt (wb.sStar p)) * Real.sqrt (wb.sStar p) := by
          have hs_sq := Real.mul_self_sqrt ok.hs_pos.le
          calc (wb.cZ + 1) * wb.sStar p
              = (wb.cZ + 1) * (Real.sqrt (wb.sStar p) * Real.sqrt (wb.sStar p)) := by rw [hs_sq]
            _ = (wb.cZ * Real.sqrt (wb.sStar p) + Real.sqrt (wb.sStar p)) * Real.sqrt (wb.sStar p) := by ring
      _ ≤ (1 / 2 + 1) * Real.sqrt (wb.sStar p) :=
          mul_le_mul_of_nonneg_right (add_le_add ok.hZ_over_sqrt hsr) (Real.sqrt_nonneg _)
      _ ≤ 2 * Real.sqrt (wb.sStar p) := by linarith [Real.sqrt_nonneg (wb.sStar p)]

private lemma angNearOne_exp_I_mul_real {r α : ℝ} (hr : 0 < r) (hα : |α| < Real.pi / 2) :
    angNearOne ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))) = α := by
  have hre : ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))).re = r * Real.cos α := by
    rw [mul_comm Complex.I, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : ((r : ℂ) * Complex.exp (Complex.I * (α : ℂ))).im = r * Real.sin α := by
    rw [mul_comm Complex.I, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  unfold angNearOne
  rw [hre, him, mul_div_mul_left _ _ hr.ne', ← Real.tan_eq_sin_div_cos,
      Real.arctan_tan (abs_lt.mp hα).1 (abs_lt.mp hα).2]

private lemma toNFState_local_inv {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    {p : CPar} (ok : WedgeParamOK wb lb p) (θ₀ : ℝ) {u₀ : Normal} (hu₀ : ‖u₀‖ ≤ 1) :
    ContDiffAt ℝ 3 (fromNFStateOf wb p θ₀) (toNFState wb p (θ₀, u₀)) ∧
    (∀ᶠ q in 𝓝 (θ₀, u₀), fromNFStateOf wb p θ₀ (toNFState wb p q) = q) ∧
    (∀ᶠ x in 𝓝 (toNFState wb p (θ₀, u₀)), toNFState wb p (fromNFStateOf wb p θ₀ x) = x) := by
  have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
  have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos ok.hδ_pos]; exact le_trans ok.hδ_le (min_le_left _ _)
  have hMlr := wb.hM_lr p hv1 hδ1
  have hh0 : h0Of wb p ≠ 0 := ok.h0_pos.ne'
  have hI0 : 0 < (IZOf wb p u₀).1 := by linarith [ok.hs_pos, (ok.hIZ_bounds u₀).2.1.1]
  have hw0_prod : (toNFState wb p (θ₀, u₀)).1 * Complex.exp (-(Complex.I * (θ₀ : ℂ))) =
      ((Real.sqrt (IZOf wb p u₀).1 : ℝ) : ℂ) := by
    simp [toNFState, wOf, mul_assoc, ← Complex.exp_add]
  have hre_pos : 0 < ((toNFState wb p (θ₀, u₀)).1 * Complex.exp (-(Complex.I * (θ₀ : ℂ)))).re := by
    rw [hw0_prod, Complex.ofReal_re]; exact Real.sqrt_pos.mpr hI0
  have hcd_inv : ContDiffAt ℝ 3 (fromNFStateOf wb p θ₀) (toNFState wb p (θ₀, u₀)) := by
    have hmul_cd : ContDiff ℝ ∞ (fun x : CState => x.1 * Complex.exp (-(Complex.I * (θ₀ : ℂ)))) :=
      contDiff_fst.mul contDiff_const
    have h1 : ContDiffAt ℝ 3 (fun x : CState =>
        θ₀ + angNearOne (x.1 * Complex.exp (-(Complex.I * (θ₀ : ℂ))))) (toNFState wb p (θ₀, u₀)) :=
      contDiffAt_const.add
        (ContDiffAt.comp (g := angNearOne)
          (f := fun x : CState => x.1 * Complex.exp (-(Complex.I * (θ₀ : ℂ))))
          (toNFState wb p (θ₀, u₀))
          ((angNearOne_contDiffAt hre_pos).of_le (by simp : (3 : ℕ∞ω) ≤ ∞))
          (hmul_cd.contDiffAt.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)))
    have hns : ContDiff ℝ 3 (fun x : CState => ‖x.1‖ ^ 2) := by
      have heq : (fun x : CState => ‖x.1‖ ^ 2) = fun x : CState => x.1.re * x.1.re + x.1.im * x.1.im := by
        funext x; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [heq]
      exact ((Complex.reCLM.contDiff.comp contDiff_fst).mul (Complex.reCLM.contDiff.comp contDiff_fst)).add
        ((Complex.imCLM.contDiff.comp contDiff_fst).mul (Complex.imCLM.contDiff.comp contDiff_fst))
    have h2 : ContDiffAt ℝ 3 (fun x : CState =>
        wb.M0inv p ((h0Of wb p)⁻¹ • (‖x.1‖ ^ 2 - wb.sStar p, x.2 - wb.ZStar p))) (toNFState wb p (θ₀, u₀)) :=
      (((wb.M0inv p).contDiff.comp
        (((hns.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)).const_smul (h0Of wb p)⁻¹)).contDiffAt)
    exact h1.prodMk h2
  have hleft : ∀ᶠ q in 𝓝 (θ₀, u₀), fromNFStateOf wb p θ₀ (toNFState wb p q) = q := by
    have hθ_nb : ∀ᶠ q : ℝ × Normal in 𝓝 (θ₀, u₀), |q.1 - θ₀| < Real.pi / 2 := by
      have hc : Continuous (fun q : ℝ × Normal => |q.1 - θ₀|) := (continuous_fst.sub continuous_const).abs
      have h0 : |(θ₀, u₀).1 - θ₀| = 0 := by simp
      have hmem : Iio (Real.pi / 2) ∈ 𝓝 |(θ₀, u₀).1 - θ₀| := by
        rw [h0]; exact Iio_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2)
      exact (hc.tendsto (θ₀, u₀)).eventually hmem
    have hu_nb : ∀ᶠ q : ℝ × Normal in 𝓝 (θ₀, u₀), squash2D q.2 = q.2 :=
      (continuous_snd.tendsto (θ₀, u₀)).eventually (squash2D_eventuallyEq_id hu₀)
    filter_upwards [hθ_nb, hu_nb] with q hθ hsq
    have hIp : 0 < (IZOf wb p q.2).1 := by linarith [ok.hs_pos, (ok.hIZ_bounds q.2).2.1.1]
    have hsq_n : ‖wOf wb p q‖ ^ 2 = (IZOf wb p q.2).1 := by
      simp [wOf, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Real.sq_sqrt hIp.le]
    have hexp : wOf wb p q * Complex.exp (-(Complex.I * (θ₀ : ℂ))) =
        ((Real.sqrt (IZOf wb p q.2).1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((q.1 - θ₀ : ℝ) : ℂ)) := by
      unfold wOf; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hid : wb.M0inv p (wb.M0 p q.2) = q.2 := by
      have := congrFun (congrArg DFunLike.coe hMlr.1) q.2
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
    apply Prod.ext
    · dsimp only [fromNFStateOf, toNFState]
      rw [hexp, angNearOne_exp_I_mul_real (Real.sqrt_pos.mpr hIp) hθ]; ring
    · dsimp only [fromNFStateOf, toNFState]
      rw [hsq_n]; simp only [IZOf, hsq, add_sub_cancel_left]
      have : (h0Of wb p)⁻¹ • (h0Of wb p * (wb.M0 p q.2).1, h0Of wb p * (wb.M0 p q.2).2) = wb.M0 p q.2 := by
        apply Prod.ext <;> simp [Prod.smul_mk, smul_eq_mul, inv_mul_cancel_left₀ hh0]
      rw [this, hid]
  have hright : ∀ᶠ x in 𝓝 (toNFState wb p (θ₀, u₀)), toNFState wb p (fromNFStateOf wb p θ₀ x) = x := by
    have hval0 : fromNFStateOf wb p θ₀ (toNFState wb p (θ₀, u₀)) = (θ₀, u₀) := hleft.self_of_nhds
    have hre_ev : ∀ᶠ x : CState in 𝓝 (toNFState wb p (θ₀, u₀)),
        0 < (x.1 * Complex.exp (-(Complex.I * (θ₀ : ℂ)))).re :=
      (((Complex.reCLM.continuous.comp (continuous_fst.mul continuous_const)).tendsto _).eventually
        (Ioi_mem_nhds hre_pos))
    have hsq_ev : ∀ᶠ x : CState in 𝓝 (toNFState wb p (θ₀, u₀)),
        squash2D (fromNFStateOf wb p θ₀ x).2 = (fromNFStateOf wb p θ₀ x).2 := by
      have hc : ContinuousAt (fun x : CState => (fromNFStateOf wb p θ₀ x).2) (toNFState wb p (θ₀, u₀)) :=
        hcd_inv.continuousAt.snd
      have h := hc.tendsto
      rw [hval0] at h
      exact h.eventually (squash2D_eventuallyEq_id hu₀)
    filter_upwards [hre_ev, hsq_ev] with x hrx hsq
    have hnorm_pos : 0 < ‖x.1‖ ^ 2 := by
      have hne : x.1 ≠ 0 := by intro h0; simp [h0] at hrx
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hMn : wb.M0 p (wb.M0inv p ((h0Of wb p)⁻¹ • (‖x.1‖ ^ 2 - wb.sStar p, x.2 - wb.ZStar p))) =
        (h0Of wb p)⁻¹ • (‖x.1‖ ^ 2 - wb.sStar p, x.2 - wb.ZStar p) := by
      have := congrFun (congrArg DFunLike.coe hMlr.2)
        ((h0Of wb p)⁻¹ • (‖x.1‖ ^ 2 - wb.sStar p, x.2 - wb.ZStar p))
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
    have hIZ_x : IZOf wb p (fromNFStateOf wb p θ₀ x).2 = (‖x.1‖ ^ 2, x.2) := by
      dsimp only [IZOf]; rw [hsq]
      dsimp only [fromNFStateOf]; rw [hMn]
      apply Prod.ext <;> simp [Prod.smul_mk, smul_eq_mul, mul_inv_cancel_left₀ hh0]
    have hnorm_rot : ‖x.1 * Complex.exp (-(Complex.I * (θ₀ : ℂ)))‖ = ‖x.1‖ := by
      rw [norm_mul, show -(Complex.I * (θ₀ : ℂ)) = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hpol := angNearOne_polar hrx
    rw [hnorm_rot] at hpol
    apply Prod.ext
    · dsimp only [toNFState, wOf]; rw [hIZ_x, Real.sqrt_sq (norm_nonneg x.1)]
      dsimp only [fromNFStateOf]
      calc ((‖x.1‖ : ℂ) * Complex.exp (Complex.I * ((θ₀ + angNearOne (x.1 * Complex.exp (-(Complex.I * (θ₀ : ℂ)))) : ℝ) : ℂ)))
          = ((‖x.1‖ : ℂ) * Complex.exp (Complex.I * (angNearOne (x.1 * Complex.exp (-(Complex.I * (θ₀ : ℂ)))) : ℂ))) *
              Complex.exp (Complex.I * (θ₀ : ℂ)) := by
              rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        _ = (x.1 * Complex.exp (-(Complex.I * (θ₀ : ℂ)))) * Complex.exp (Complex.I * (θ₀ : ℂ)) := by rw [hpol]
        _ = x.1 := by rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    · dsimp only [toNFState]; rw [hIZ_x]
  exact ⟨hcd_inv, hleft, hright⟩

private lemma chartMap_local_equiv {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    (sb : LocalSectBounds lyap.nf) {p : CPar} (ok : WedgeParamOK wb lb p)
    (hp_s : ‖p‖ ≤ sb.r_s) (hs_s : 2 * Real.sqrt (wb.sStar p) ≤ sb.r_s)
    (θ₀ : ℝ) {u₀ : Normal} (hu₀ : ‖u₀‖ ≤ 1) :
    ContDiffAt ℝ 3 (chartMapOf lyap wb p) (θ₀, u₀) ∧
    ∃ e : (ℝ × Normal) ≃L[ℝ] Sect,
      (e : (ℝ × Normal) →L[ℝ] Sect) = fderiv ℝ (chartMapOf lyap wb p) (θ₀, u₀) := by
  have hreg := ok.hC3_and_per
  have hnf_s : ‖toNFState wb p (θ₀, u₀)‖ ≤ sb.r_s := le_trans (toNFState_norm_le ok (θ₀, u₀)) hs_s
  have hcd_chart : ContDiffAt ℝ 3 (chartMapOf lyap wb p) (θ₀, u₀) :=
    (sb.htoSect_cd p hp_s _ hnf_s).comp (θ₀, u₀) hreg.2.2.1.contDiffAt
  obtain ⟨hcd_f, hleft_f, hright_f⟩ := toNFState_local_inv ok θ₀ hu₀
  have hcd_inv : ContDiffAt ℝ 3 (invChartMapOf lyap wb p θ₀) (chartMapOf lyap wb p (θ₀, u₀)) :=
    ContDiffAt.comp (g := fromNFStateOf wb p θ₀) (f := invToSect lyap.nf p)
      (chartMapOf lyap wb p (θ₀, u₀))
      (by dsimp only [chartMapOf]; rw [sb.hinv_left p ok.hδ_pos hp_s _ hnf_s]; exact hcd_f)
      (sb.hinv_cd p ok.hδ_pos hp_s _ hnf_s)
  have hleft : invChartMapOf lyap wb p θ₀ ∘ chartMapOf lyap wb p =ᶠ[𝓝 (θ₀, u₀)] id := by
    filter_upwards [hleft_f] with q hq
    have hs : ‖toNFState wb p q‖ ≤ sb.r_s := le_trans (toNFState_norm_le ok q) hs_s
    dsimp only [Function.comp_apply, invChartMapOf, chartMapOf, id_eq]
    rw [sb.hinv_left p ok.hδ_pos hp_s _ hs, hq]
  have hright : chartMapOf lyap wb p ∘ invChartMapOf lyap wb p θ₀ =ᶠ[𝓝 (chartMapOf lyap wb p (θ₀, u₀))] id := by
    have hinv_t : Tendsto (invToSect lyap.nf p) (𝓝 (chartMapOf lyap wb p (θ₀, u₀)))
        (𝓝 (toNFState wb p (θ₀, u₀))) := by
      have h := (sb.hinv_cd p ok.hδ_pos hp_s _ hnf_s).continuousAt.tendsto
      simpa [chartMapOf, sb.hinv_left p ok.hδ_pos hp_s _ hnf_s] using h
    filter_upwards [sb.hinv_right p ok.hδ_pos hp_s _ hnf_s, hinv_t.eventually hright_f] with x hx1 hx2
    dsimp only [Function.comp_apply, invChartMapOf, chartMapOf, id_eq]
    rw [hx2, hx1]
  have hdf : HasFDerivAt (chartMapOf lyap wb p) (fderiv ℝ (chartMapOf lyap wb p) (θ₀, u₀)) (θ₀, u₀) :=
    (hcd_chart.differentiableAt (by norm_num)).hasFDerivAt
  have hdg : HasFDerivAt (invChartMapOf lyap wb p θ₀)
      (fderiv ℝ (invChartMapOf lyap wb p θ₀) (chartMapOf lyap wb p (θ₀, u₀)))
      (chartMapOf lyap wb p (θ₀, u₀)) :=
    (hcd_inv.differentiableAt (by norm_num)).hasFDerivAt
  have hgf_id : (fderiv ℝ (invChartMapOf lyap wb p θ₀) (chartMapOf lyap wb p (θ₀, u₀))).comp
      (fderiv ℝ (chartMapOf lyap wb p) (θ₀, u₀)) = ContinuousLinearMap.id ℝ (ℝ × Normal) :=
    (hdg.comp (θ₀, u₀) hdf).unique ((hasFDerivAt_id (θ₀, u₀)).congr_of_eventuallyEq hleft)
  have hfg_id : (fderiv ℝ (chartMapOf lyap wb p) (θ₀, u₀)).comp
      (fderiv ℝ (invChartMapOf lyap wb p θ₀) (chartMapOf lyap wb p (θ₀, u₀))) = ContinuousLinearMap.id ℝ Sect := by
    have hval : invChartMapOf lyap wb p θ₀ (chartMapOf lyap wb p (θ₀, u₀)) = (θ₀, u₀) := hleft.self_of_nhds
    have hdf' : HasFDerivAt (chartMapOf lyap wb p) (fderiv ℝ (chartMapOf lyap wb p) (θ₀, u₀))
        (invChartMapOf lyap wb p θ₀ (chartMapOf lyap wb p (θ₀, u₀))) := by rwa [hval]
    exact (hdf'.comp _ hdg).unique ((hasFDerivAt_id _).congr_of_eventuallyEq hright)
  exact ⟨hcd_chart,
    ContinuousLinearEquiv.equivOfInverse
      (fderiv ℝ (chartMapOf lyap wb p) (θ₀, u₀))
      (fderiv ℝ (invChartMapOf lyap wb p θ₀) (chartMapOf lyap wb p (θ₀, u₀)))
      (fun v => DFunLike.congr_fun hgf_id v)
      (fun w => DFunLike.congr_fun hfg_id w),
    rfl⟩

private lemma chartMap_global_conj {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    (wbf : WedgeBoxFamily wb lb) {p : CPar}
    (hδp : 0 < p.2) (hδl : p.2 ≤ wbf.δ₂) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ wbf.c₂)
    (hsign : cf.rho * cf.cubic * p.1 < 0)
    {θ : ℝ} {u : Normal} (hu : ‖u‖ ≤ 1)
    (hnext : ‖((wbf.box p hδp hδl hvp hvl hsign).step (θ, u)).2‖ ≤ 3 / 2) :
    step ret.K (scaledPar crit p.1 p.2) (chartMapOf lyap wb p (θ, u)) =
      chartMapOf lyap wb p ((wbf.box p hδp hδl hvp hvl hsign).step (θ, u)) := by
  have ok := wbf.ok p hδp hδl hvp hvl hsign
  have h1 := wedge_boxMap_conj ok hu (by
    simpa [BoxMap.step, wbf.box_d₁, wbf.box_d₂, wbf.box_g₁] using hnext)
  have h2 := lb.hconj (toNFState wb p (θ, u)) p
    (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using (ok.hIZ_bounds u).2.2.2.2.2 θ))
    ok.hp_r hδp.ne'
  dsimp only [chartMapOf]
  rw [← h2, h1]
  simp only [BoxMap.step, wbf.box_θ₀, wbf.box_f₁, wbf.box_d₁, wbf.box_d₂, wbf.box_g₁]

private lemma wedge_gamma_props {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    (sb : LocalSectBounds lyap.nf) (wbf : WedgeBoxFamily wb lb)
    {p : CPar} (hδp : 0 < p.2) (hδl : p.2 ≤ min wbf.δ₂ sb.r_s)
    (hvp : 0 < |p.1|) (hvl : |p.1| ≤ min wbf.c₂ (min sb.r_s ((sb.r_s / 2) ^ 2 / wb.cHi)))
    (hsign : cf.rho * cf.cubic * p.1 < 0) :
    let hδ2 := le_trans hδl (min_le_left _ _)
    let hv2 := le_trans hvl (min_le_left _ _)
    let M := wbf.box p hδp hδ2 hvp hv2 hsign
    let h := M.fixedGraph
    let γ : ℝ → Sect := fun θ => chartMapOf lyap wb p (θ, h θ)
    let Θ : ℝ → ℝ := M.theta h
    ContDiff ℝ 2 γ ∧
    (∀ θ, γ (θ + 2 * Real.pi) = γ θ) ∧
    (∀ θ₁ θ₂, γ θ₁ = γ θ₂ → ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi)) ∧
    (∀ θ, deriv γ θ ≠ 0) ∧
    (∀ θ, step ret.K (scaledPar crit p.1 p.2) (γ θ) = γ (Θ θ)) ∧
    ContDiff ℝ 2 Θ ∧
    (∀ θ, Θ (θ + 2 * Real.pi) = Θ θ + 2 * Real.pi) ∧
    (∀ θ, 1 / 2 ≤ deriv Θ θ) ∧
    (∀ θ, |(γ θ - branch (scaledPar crit p.1 p.2)).1| ≤ (2 * sb.C_sh * Real.sqrt wb.cHi) * p.2 * Real.sqrt |p.1| ∧
          ‖(γ θ - branch (scaledPar crit p.1 p.2)).2‖ ≤ (2 * sb.C_sh * Real.sqrt wb.cHi) * p.2 ^ 2 * Real.sqrt |p.1|) ∧
    M.stableDim = (if cf.cubic < 0 then 1 else 0) + (if cf.β < 0 then 1 else 0) ∧
    M.NormalHyperbolicity := by
  intro hδ2 hv2 M h γ Θ
  have ok := wbf.ok p hδp hδ2 hvp hv2 hsign
  have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
  have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos hδp]; exact le_trans ok.hδ_le (min_le_left _ _)
  have hp_s : ‖p‖ ≤ sb.r_s := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδp]
    exact max_le (le_trans hvl (le_trans (min_le_right _ _) (min_le_left _ _))) (le_trans hδl (min_le_right _ _))
  have hs_s : 2 * Real.sqrt (wb.sStar p) ≤ sb.r_s := by
    have h1 := wb.hs_hi p hv1 hδ1 hsign
    have h2 : |p.1| ≤ (sb.r_s / 2) ^ 2 / wb.cHi :=
      le_trans hvl (le_trans (min_le_right _ _) (min_le_right _ _))
    have h3 : wb.sStar p ≤ (sb.r_s / 2) ^ 2 := by
      have := (le_div_iff₀' wb.hcHi).mp h2; linarith
    have h4 : Real.sqrt (wb.sStar p) ≤ sb.r_s / 2 :=
      (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by linarith [sb.hr_s]))
    linarith
  have hh_mem := M.fixedGraph_mem
  have hh_cd := M.fixedGraph_contDiff.1
  have hchart : ∀ θ : ℝ, ContDiffAt ℝ 3 (chartMapOf lyap wb p) (θ, h θ) ∧
      ∃ e : (ℝ × Normal) ≃L[ℝ] Sect,
        (e : (ℝ × Normal) →L[ℝ] Sect) = fderiv ℝ (chartMapOf lyap wb p) (θ, h θ) :=
    fun θ => chartMap_local_equiv sb ok hp_s hs_s θ (hh_mem.2.1 θ)
  refine ⟨?_, ?_, ?_, ?_, ?_, M.theta_fixedGraph_contDiff.1,
    M.theta_add_two_pi hh_mem.1, ?_, ?_, ?_, M.normal_hyperbolicity⟩
  · rw [contDiff_iff_contDiffAt]; intro θ
    exact ContDiffAt.comp (g := chartMapOf lyap wb p) (f := fun t : ℝ => (t, h t)) θ
      ((hchart θ).1.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) (contDiffAt_id.prodMk hh_cd.contDiffAt)
  · intro θ
    simp only [γ, chartMapOf, toNFState, wOf]
    have hhp : h (θ + 2 * Real.pi) = h θ := hh_mem.1 θ
    have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      have : Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hhp, hexp]
  · intro θ₁ θ₂ heq
    have h1 := congrArg (invToSect lyap.nf p) heq
    dsimp only [γ, chartMapOf] at h1
    rw [sb.hinv_left p hδp hp_s _ (le_trans (toNFState_norm_le ok _) hs_s),
        sb.hinv_left p hδp hp_s _ (le_trans (toNFState_norm_le ok _) hs_s)] at h1
    have hw_eq := congrArg Prod.fst h1
    have hI1 : 0 < (IZOf wb p (h θ₁)).1 := by linarith [ok.hs_pos, (ok.hIZ_bounds (h θ₁)).2.1.1]
    have hI2 : 0 < (IZOf wb p (h θ₂)).1 := by linarith [ok.hs_pos, (ok.hIZ_bounds (h θ₂)).2.1.1]
    have hr_eq : Real.sqrt (IZOf wb p (h θ₁)).1 = Real.sqrt (IZOf wb p (h θ₂)).1 := by
      have hn := congrArg norm hw_eq
      simpa [toNFState, wOf, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
        abs_of_nonneg (Real.sqrt_nonneg _)] using hn
    have hne : ((Real.sqrt (IZOf wb p (h θ₂)).1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hI2).ne'
    have hexp_eq : Complex.exp (Complex.I * (θ₁ : ℂ)) = Complex.exp (Complex.I * (θ₂ : ℂ)) := by
      dsimp only [toNFState, wOf] at hw_eq
      rw [hr_eq] at hw_eq
      exact mul_left_cancel₀ hne hw_eq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    refine ⟨k, ?_⟩
    have hk' := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, one_mul, mul_zero, add_zero, zero_add] at hk'
    have h2pi_re : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by norm_cast
    rw [h2pi_re, mul_one] at hk'
    linarith
  · intro θ
    obtain ⟨e, he⟩ := (hchart θ).2
    have hd_pair : HasDerivAt (fun t : ℝ => (t, h t)) ((1 : ℝ), deriv h θ) θ :=
      (hasDerivAt_id θ).prodMk (hh_cd.differentiable (by norm_num) θ).hasDerivAt
    have hd_ch : HasFDerivAt (chartMapOf lyap wb p) (e : (ℝ × Normal) →L[ℝ] Sect) (θ, h θ) := by
      rw [he]; exact ((hchart θ).1.differentiableAt (by norm_num)).hasFDerivAt
    have hd_γ := hd_ch.comp_hasDerivAt θ hd_pair
    change deriv (chartMapOf lyap wb p ∘ fun t : ℝ => (t, h t)) θ ≠ 0
    rw [hd_γ.deriv]
    intro h0
    have hne : ((1 : ℝ), deriv h θ) ≠ 0 := by intro hc; exact one_ne_zero (congrArg Prod.fst hc)
    exact hne (e.injective (by simp at h0))
  · intro θ
    have hinv := M.fixedGraph_invariant θ
    have hnext : ‖(M.step (θ, h θ)).2‖ ≤ 3 / 2 := by
      rw [hinv]; exact le_trans (hh_mem.2.1 _) (by norm_num)
    have hconj := chartMap_global_conj wbf hδp hδ2 hvp hv2 hsign (hh_mem.2.1 θ) hnext
    change step ret.K (scaledPar crit p.1 p.2) (chartMapOf lyap wb p (θ, h θ)) =
      chartMapOf lyap wb p (Θ θ, h (Θ θ))
    rw [hconj]; dsimp only [Θ]; rw [hinv]
  · intro θ; linarith [M.theta_fixedGraph_contDiff.2 θ, M.b_lt_inv200]
  · intro θ
    have hn : ‖toNFState wb p (θ, h θ)‖ ≤ 2 * Real.sqrt wb.cHi * Real.sqrt |p.1| := by
      calc ‖toNFState wb p (θ, h θ)‖ ≤ 2 * Real.sqrt (wb.sStar p) := toNFState_norm_le ok _
        _ ≤ 2 * Real.sqrt (wb.cHi * |p.1|) := mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (wb.hs_hi p hv1 hδ1 hsign)) (by norm_num)
        _ = 2 * Real.sqrt wb.cHi * Real.sqrt |p.1| := by
              rw [Real.sqrt_mul wb.hcHi.le]; ring
    have hsh := sb.hshrink p hδp hp_s (toNFState wb p (θ, h θ)) (le_trans (toNFState_norm_le ok _) hs_s)
    exact ⟨le_trans hsh.1 (by
        calc sb.C_sh * p.2 * ‖toNFState wb p (θ, h θ)‖
            ≤ sb.C_sh * p.2 * (2 * Real.sqrt wb.cHi * Real.sqrt |p.1|) :=
              mul_le_mul_of_nonneg_left hn (mul_nonneg sb.hC_sh.le hδp.le)
          _ = 2 * sb.C_sh * Real.sqrt wb.cHi * p.2 * Real.sqrt |p.1| := by ring),
      le_trans hsh.2 (by
        calc sb.C_sh * p.2 ^ 2 * ‖toNFState wb p (θ, h θ)‖
            ≤ sb.C_sh * p.2 ^ 2 * (2 * Real.sqrt wb.cHi * Real.sqrt |p.1|) :=
              mul_le_mul_of_nonneg_left hn (mul_nonneg sb.hC_sh.le (sq_nonneg p.2))
          _ = 2 * sb.C_sh * Real.sqrt wb.cHi * p.2 ^ 2 * Real.sqrt |p.1| := by ring)⟩
  · unfold BoxMap.stableDim
    rw [wbf.box_s₁, wbf.box_s₂]
    by_cases h1 : cf.cubic < 0 <;> by_cases h2 : cf.β < 0 <;> simp [h1, h2]

/-! ### Section 5: Rotation number continuity, eq. (6.10) twist expansion, periodic & Denjoy-dense orbits -/

/-- Degree-one circle lift of the internal circle map `Θ_{h_*}` on the wedge. -/
private def wedgeLift {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    (wbf : WedgeBoxFamily wb lb) (p : CPar)
    (hδp : 0 < p.2) (hδl : p.2 ≤ wbf.δ₂) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ wbf.c₂)
    (hsign : cf.rho * cf.cubic * p.1 < 0) : CircleDeg1Lift :=
  let M := wbf.box p hδp hδl hvp hvl hsign
  liftOfTwoPi (M.theta M.fixedGraph)
    (monotone_of_deriv_nonneg (M.theta_fixedGraph_contDiff.1.differentiable (by norm_num))
      (fun θ => by linarith [M.theta_fixedGraph_contDiff.2 θ, M.b_lt_inv200]))
    (M.theta_add_two_pi M.fixedGraph_mem.1)

private lemma wedgeLift_contDiff {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    (wbf : WedgeBoxFamily wb lb) (p : CPar)
    (hδp : 0 < p.2) (hδl : p.2 ≤ wbf.δ₂) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ wbf.c₂)
    (hsign : cf.rho * cf.cubic * p.1 < 0) :
    ContDiff ℝ 2 (wedgeLift wbf p hδp hδl hvp hvl hsign) := by
  let M := wbf.box p hδp hδl hvp hvl hsign
  change ContDiff ℝ 2 (fun x : ℝ => M.theta M.fixedGraph (2 * Real.pi * x) / (2 * Real.pi))
  exact (M.theta_fixedGraph_contDiff.1.comp (contDiff_const.mul contDiff_id)).div_const _

private lemma wedgeLift_deriv_ge {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    (wbf : WedgeBoxFamily wb lb) (p : CPar)
    (hδp : 0 < p.2) (hδl : p.2 ≤ wbf.δ₂) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ wbf.c₂)
    (hsign : cf.rho * cf.cubic * p.1 < 0) (x : ℝ) :
    1 / 2 ≤ deriv (wedgeLift wbf p hδp hδl hvp hvl hsign) x := by
  let M := wbf.box p hδp hδl hvp hvl hsign
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (M.theta M.fixedGraph)
      (deriv (M.theta M.fixedGraph) (2 * Real.pi * x)) (2 * Real.pi * x) :=
    (M.theta_fixedGraph_contDiff.1.differentiable (by norm_num) _).hasDerivAt
  have h3 : HasDerivAt (fun t : ℝ => M.theta M.fixedGraph (2 * Real.pi * t) / (2 * Real.pi))
      (deriv (M.theta M.fixedGraph) (2 * Real.pi * x) * (2 * Real.pi) / (2 * Real.pi)) x :=
    (h2.comp x h1).div_const (2 * Real.pi)
  change 1 / 2 ≤ deriv (fun t : ℝ => M.theta M.fixedGraph (2 * Real.pi * t) / (2 * Real.pi)) x
  rw [h3.deriv, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  linarith [M.theta_fixedGraph_contDiff.2 (2 * Real.pi * x), M.b_lt_inv200]

private lemma continuousAt_angNearOne_comp {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} {x : X} (hf : ContinuousAt f x) (hre : 0 < (f x).re) :
    ContinuousAt (fun y => angNearOne (f y)) x :=
  (angNearOne_contDiffAt hre).continuousAt.comp hf

private lemma base_continuous_joint {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    {p₀ : CPar} (ok₀ : WedgeParamOK wb lb p₀) (q₀ : ℝ × Normal) :
    ContinuousAt (fun pq : CPar × (ℝ × Normal) => wb.sStar pq.1) (p₀, q₀) ∧
    ContinuousAt (fun pq : CPar × (ℝ × Normal) => wb.ZStar pq.1) (p₀, q₀) ∧
    ContinuousAt (fun pq : CPar × (ℝ × Normal) => wb.M0inv pq.1) (p₀, q₀) ∧
    ContinuousAt (fun pq : CPar × (ℝ × Normal) => h0Of wb pq.1) (p₀, q₀) ∧
    ContinuousAt (fun pq : CPar × (ℝ × Normal) => h0Of wb pq.1 • wb.M0 pq.1 (squash2D pq.2.2)) (p₀, q₀) ∧
    ContinuousAt (fun pq : CPar × (ℝ × Normal) => IZOf wb pq.1 pq.2.2) (p₀, q₀) ∧
    ContinuousAt (fun pq : CPar × (ℝ × Normal) => wOf wb pq.1 pq.2) (p₀, q₀) ∧
    ContinuousAt (fun pq : CPar × (ℝ × Normal) => toNFState wb pq.1 pq.2) (p₀, q₀) := by
  have hv1 : |p₀.1| ≤ wb.c₁ := le_trans ok₀.hv_le (min_le_left _ _)
  have hδ1 : |p₀.2| ≤ wb.δ₁ := by rw [abs_of_pos ok₀.hδ_pos]; exact le_trans ok₀.hδ_le (min_le_left _ _)
  have hs_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => wb.sStar pq.1) (p₀, q₀) :=
    (wb.hs_cont p₀ hv1 hδ1).continuousAt.comp continuousAt_fst
  have hZ_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => wb.ZStar pq.1) (p₀, q₀) :=
    (wb.hZ_cont p₀ hv1 hδ1).continuousAt.comp continuousAt_fst
  have hM_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => wb.M0 pq.1) (p₀, q₀) :=
    (wb.hM_cont p₀ hv1 hδ1).comp continuousAt_fst
  have hMi_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => wb.M0inv pq.1) (p₀, q₀) :=
    (wb.hMinv_cont p₀ hv1 hδ1).comp continuousAt_fst
  have hh0_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => h0Of wb pq.1) (p₀, q₀) :=
    (continuousAt_fst.snd.pow 2).mul (hs_c.pow 2)
  have hsq_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => squash2D pq.2.2) (p₀, q₀) :=
    squash2D_contDiff.continuous.continuousAt.comp continuousAt_snd.snd
  have hΔ_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) =>
      h0Of wb pq.1 • wb.M0 pq.1 (squash2D pq.2.2)) (p₀, q₀) :=
    hh0_c.smul (hM_c.clm_apply hsq_c)
  have hIZ_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => IZOf wb pq.1 pq.2.2) (p₀, q₀) :=
    (hs_c.add hΔ_c.fst).prodMk (hZ_c.add hΔ_c.snd)
  have hw_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => wOf wb pq.1 pq.2) (p₀, q₀) :=
    (Complex.continuous_ofReal.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp hIZ_c.fst)).mul
      (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd.fst)))
  exact ⟨hs_c, hZ_c, hMi_c, hh0_c, hΔ_c, hIZ_c, hw_c, hw_c.prodMk hIZ_c.snd⟩

private lemma f1_continuous_joint {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    {p₀ : CPar} (ok₀ : WedgeParamOK wb lb p₀) (q₀ : ℝ × Normal) :
    ContinuousAt (fun pq : CPar × (ℝ × Normal) => f1Of lyap wb pq.1 pq.2) (p₀, q₀) := by
  have hv1 : |p₀.1| ≤ wb.c₁ := le_trans ok₀.hv_le (min_le_left _ _)
  have hδ1 : |p₀.2| ≤ wb.δ₁ := by rw [abs_of_pos ok₀.hδ_pos]; exact le_trans ok₀.hδ_le (min_le_left _ _)
  obtain ⟨hs_c, hZ_c, _, _, _, hIZ_c, hw_c, hto_c⟩ := base_continuous_joint ok₀ q₀
  have hsz_cb : (wb.sStar p₀, wb.ZStar p₀) ∈ Metric.closedBall (0 : ℝ × ℝ) lb.r := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ok₀.hs_pos]
    exact max_le (le_of_lt (lt_of_le_of_lt (by linarith [ok₀.hs_pos]) (lt_of_le_of_lt (le_max_left _ _) ok₀.hs_IZ)))
      (le_of_lt (lt_of_le_of_lt (by linarith [ok₀.hs_pos, wb.hZ_bd p₀ hv1 hδ1 ok₀.hsign])
        (lt_of_le_of_lt (le_max_right _ _) ok₀.hs_IZ)))
  have hIZ_cb := Metric.ball_subset_closedBall (ok₀.hIZ_bounds q₀.2).2.2.2.1
  have hto_cb := Metric.ball_subset_closedBall ((ok₀.hIZ_bounds q₀.2).2.2.2.2.2 q₀.1)
  have hA0_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => A0Of lyap wb pq.1) (p₀, q₀) :=
    ContinuousAt.comp (g := lyap.nf.A) (f := fun pq : CPar × (ℝ × Normal) => ((wb.sStar pq.1, wb.ZStar pq.1), pq.1))
      (lb.hA_tot p₀ ok₀.hp_r _ hsz_cb).continuousAt ((hs_c.prodMk hZ_c).prodMk continuousAt_fst)
  have hA_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => lyap.nf.A (IZOf wb pq.1 pq.2.2, pq.1)) (p₀, q₀) :=
    ContinuousAt.comp (g := lyap.nf.A) (f := fun pq : CPar × (ℝ × Normal) => (IZOf wb pq.1 pq.2.2, pq.1))
      (lb.hA_tot p₀ ok₀.hp_r _ hIZ_cb).continuousAt (hIZ_c.prodMk continuousAt_fst)
  have hR_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => RValOf lyap wb pq.1 pq.2) (p₀, q₀) :=
    ContinuousAt.comp (g := lyap.nf.rem) (f := fun pq : CPar × (ℝ × Normal) => (toNFState wb pq.1 pq.2, pq.1))
      (lb.hrem_tot p₀ ok₀.hp_r _ hto_cb).continuousAt (hto_c.prodMk continuousAt_fst)
  have hA_bd := ok₀.hA_bounds q₀.2
  have hA0_ne : A0Of lyap wb p₀ ≠ 0 := norm_pos_iff.mp (by linarith [hA_bd.2.1])
  have hA_ne : lyap.nf.A (IZOf wb p₀ q₀.2, p₀) ≠ 0 := norm_pos_iff.mp (by linarith [hA_bd.2.2.2.1])
  have hI_pos : 0 < (IZOf wb p₀ q₀.2).1 := by linarith [ok₀.hs_pos, (ok₀.hIZ_bounds q₀.2).2.1.1]
  have hw_ne : wOf wb p₀ q₀ ≠ 0 := by
    rw [← norm_pos_iff]
    simp only [wOf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact Real.sqrt_pos.mpr hI_pos
  have hAR_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => ARatioOf lyap wb pq.1 pq.2.2) (p₀, q₀) :=
    hA_c.div hA0_c hA0_ne
  have hRR_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => (1 : ℂ) + remRatioOf lyap wb pq.1 pq.2) (p₀, q₀) :=
    (continuousAt_const (y := (1 : ℂ))).add
      (((Complex.continuous_ofReal.continuousAt.comp (continuousAt_fst.snd.pow 6)).mul hR_c.fst).div
        (hw_c.mul hA_c) (mul_ne_zero hw_ne hA_ne))
  have hAR_re : 0 < (ARatioOf lyap wb p₀ q₀.2).re := by
    have h1 : |(ARatioOf lyap wb p₀ q₀.2 - 1).re| ≤ 1 / 8 :=
      le_trans (Complex.abs_re_le_norm _) hA_bd.2.2.2.2
    simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
  have hRR_re : 0 < ((1 : ℂ) + remRatioOf lyap wb p₀ q₀).re := by
    have h1 : |(remRatioOf lyap wb p₀ q₀).re| ≤ 1 / 8 :=
      le_trans (Complex.abs_re_le_norm _) (ok₀.hrem_ratio_le q₀).2
    simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp h1).1]
  exact (continuousAt_angNearOne_comp hAR_c hAR_re).add (continuousAt_angNearOne_comp hRR_c hRR_re)

private lemma g1_continuous_joint {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    {p₀ : CPar} (ok₀ : WedgeParamOK wb lb p₀) (q₀ : ℝ × Normal) :
    ContinuousAt (fun pq : CPar × (ℝ × Normal) => g1Of lyap wb pq.1 pq.2) (p₀, q₀) := by
  have hv1 : |p₀.1| ≤ wb.c₁ := le_trans ok₀.hv_le (min_le_left _ _)
  have hδ1 : |p₀.2| ≤ wb.δ₁ := by rw [abs_of_pos ok₀.hδ_pos]; exact le_trans ok₀.hδ_le (min_le_left _ _)
  obtain ⟨hs_c, hZ_c, hMi_c, hh0_c, hΔ_c, hIZ_c, hw_c, hto_c⟩ := base_continuous_joint ok₀ q₀
  have hsz_cb : (wb.sStar p₀, wb.ZStar p₀) ∈ Metric.closedBall (0 : ℝ × ℝ) lb.r := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ok₀.hs_pos]
    exact max_le (le_of_lt (lt_of_le_of_lt (by linarith [ok₀.hs_pos]) (lt_of_le_of_lt (le_max_left _ _) ok₀.hs_IZ)))
      (le_of_lt (lt_of_le_of_lt (by linarith [ok₀.hs_pos, wb.hZ_bd p₀ hv1 hδ1 ok₀.hsign])
        (lt_of_le_of_lt (le_max_right _ _) ok₀.hs_IZ)))
  have hIZ_cb := Metric.ball_subset_closedBall (ok₀.hIZ_bounds q₀.2).2.2.2.1
  have hto_cb := Metric.ball_subset_closedBall ((ok₀.hIZ_bounds q₀.2).2.2.2.2.2 q₀.1)
  have hA_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => lyap.nf.A (IZOf wb pq.1 pq.2.2, pq.1)) (p₀, q₀) :=
    ContinuousAt.comp (g := lyap.nf.A) (f := fun pq : CPar × (ℝ × Normal) => (IZOf wb pq.1 pq.2.2, pq.1))
      (lb.hA_tot p₀ ok₀.hp_r _ hIZ_cb).continuousAt (hIZ_c.prodMk continuousAt_fst)
  have hC_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => lyap.nf.C1 (IZOf wb pq.1 pq.2.2, pq.1)) (p₀, q₀) :=
    ContinuousAt.comp (g := lyap.nf.C1) (f := fun pq : CPar × (ℝ × Normal) => (IZOf wb pq.1 pq.2.2, pq.1))
      (lb.hC_tot p₀ ok₀.hp_r _ hIZ_cb).continuousAt (hIZ_c.prodMk continuousAt_fst)
  have hB_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => lyap.nf.B1 (IZOf wb pq.1 pq.2.2, pq.1)) (p₀, q₀) :=
    ContinuousAt.comp (g := lyap.nf.B1) (f := fun pq : CPar × (ℝ × Normal) => (IZOf wb pq.1 pq.2.2, pq.1))
      (lb.hB_tot p₀ ok₀.hp_r _ hIZ_cb).continuousAt (hIZ_c.prodMk continuousAt_fst)
  have hR_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => RValOf lyap wb pq.1 pq.2) (p₀, q₀) :=
    ContinuousAt.comp (g := lyap.nf.rem) (f := fun pq : CPar × (ℝ × Normal) => (toNFState wb pq.1 pq.2, pq.1))
      (lb.hrem_tot p₀ ok₀.hp_r _ hto_cb).continuousAt (hto_c.prodMk continuousAt_fst)
  have hdC_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) =>
      fderiv ℝ lyap.nf.C1 ((wb.sStar pq.1, wb.ZStar pq.1), pq.1)) (p₀, q₀) :=
    ContinuousAt.comp (g := fderiv ℝ lyap.nf.C1)
      (f := fun pq : CPar × (ℝ × Normal) => ((wb.sStar pq.1, wb.ZStar pq.1), pq.1))
      ((lb.hC_tot p₀ ok₀.hp_r _ hsz_cb).continuousAt_fderiv (by norm_num))
      ((hs_c.prodMk hZ_c).prodMk continuousAt_fst)
  have hdB_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) =>
      fderiv ℝ lyap.nf.B1 ((wb.sStar pq.1, wb.ZStar pq.1), pq.1)) (p₀, q₀) :=
    ContinuousAt.comp (g := fderiv ℝ lyap.nf.B1)
      (f := fun pq : CPar × (ℝ × Normal) => ((wb.sStar pq.1, wb.ZStar pq.1), pq.1))
      ((lb.hB_tot p₀ ok₀.hp_r _ hsz_cb).continuousAt_fderiv (by norm_num))
      ((hs_c.prodMk hZ_c).prodMk continuousAt_fst)
  have hdC1 := hdC_c.clm_apply (continuousAt_const (y := (((1 : ℝ), (0 : ℝ)), (0 : CPar))))
  have hdC2 := hdC_c.clm_apply (continuousAt_const (y := (((0 : ℝ), (1 : ℝ)), (0 : CPar))))
  have hdB1 := hdB_c.clm_apply (continuousAt_const (y := (((1 : ℝ), (0 : ℝ)), (0 : CPar))))
  have hdB2 := hdB_c.clm_apply (continuousAt_const (y := (((0 : ℝ), (1 : ℝ)), (0 : CPar))))
  have hn1 := (continuousAt_fst.snd.pow 2).mul (((hs_c.add hΔ_c.fst).mul hC_c).sub
    (hs_c.mul ((hdC1.mul hΔ_c.fst).add (hdC2.mul hΔ_c.snd))))
  have hn2 := (continuousAt_fst.snd.pow 2).mul (hB_c.sub ((hdB1.mul hΔ_c.fst).add (hdB2.mul hΔ_c.snd)))
  have hgE_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => g1EqOf lyap wb pq.1 pq.2.2) (p₀, q₀) :=
    hMi_c.clm_apply ((hh0_c.inv₀ ok₀.h0_pos.ne').smul (hn1.prodMk hn2))
  have hwa_c := hw_c.mul hA_c
  have hremI_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => remIOf lyap wb pq.1 pq.2) (p₀, q₀) :=
    (((continuousAt_const.mul (continuousAt_fst.snd.pow 6)).mul
      (Complex.reCLM.continuous.continuousAt.comp
        ((Complex.conjCLE.continuous.continuousAt.comp hwa_c).mul hR_c.fst))).add
      ((continuousAt_fst.snd.pow 12).mul
        (((Complex.reCLM.continuous.continuousAt.comp hR_c.fst).mul
          (Complex.reCLM.continuous.continuousAt.comp hR_c.fst)).add
         ((Complex.imCLM.continuous.continuousAt.comp hR_c.fst).mul
          (Complex.imCLM.continuous.continuousAt.comp hR_c.fst)))))
  have hgR_c : ContinuousAt (fun pq : CPar × (ℝ × Normal) => g1RemOf lyap wb pq.1 pq.2) (p₀, q₀) :=
    hMi_c.clm_apply ((hh0_c.inv₀ ok₀.h0_pos.ne').smul
      (hremI_c.prodMk ((continuousAt_fst.snd.pow 6).mul hR_c.snd)))
  exact hgE_c.add hgR_c

private lemma uniform_close_on_compact_per {E : Type*} [NormedAddCommGroup E]
    {F : CPar → ℝ × Normal → E} {p₀ : CPar}
    (hper : ∀ p θ u, F p (θ + 2 * Real.pi, u) = F p (θ, u))
    (hcont : ∀ q : ℝ × Normal, ContinuousAt (fun pq : CPar × (ℝ × Normal) => F pq.1 pq.2) (p₀, q))
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ p : CPar, ‖p - p₀‖ < ρ → ∀ θ : ℝ, ∀ u : Normal, ‖u‖ ≤ 1 →
      ‖F p (θ, u) - F p₀ (θ, u)‖ < η := by
  let K : Set (ℝ × Normal) := Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : Normal) 1
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 1)
  have hloc : ∀ q : ℝ × Normal, ∃ σ > 0, ∀ p : CPar, ∀ q' : ℝ × Normal,
      ‖p - p₀‖ < σ → ‖q' - q‖ < σ → ‖F p q' - F p₀ q'‖ < η := fun q => by
    have hc := Metric.continuousAt_iff.mp (hcont q) (η / 2) (half_pos hη)
    obtain ⟨σ, hσ, hbd⟩ := hc
    refine ⟨σ, hσ, fun p q' hp hq => ?_⟩
    have h1 : ‖F p q' - F p₀ q‖ < η / 2 := by
      have := hbd (x := (p, q')) (by rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt hp hq)
      rwa [dist_eq_norm] at this
    have h2 : ‖F p₀ q' - F p₀ q‖ < η / 2 := by
      have := hbd (x := (p₀, q')) (by rw [Prod.dist_eq, dist_self, dist_eq_norm]; exact max_lt hσ hq)
      rwa [dist_eq_norm] at this
    calc ‖F p q' - F p₀ q'‖ = ‖(F p q' - F p₀ q) - (F p₀ q' - F p₀ q)‖ := by abel_nf
      _ ≤ ‖F p q' - F p₀ q‖ + ‖F p₀ q' - F p₀ q‖ := norm_sub_le _ _
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  choose σ hσ_pos hσ_bd using hloc
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun q : ℝ × Normal => Metric.ball q (σ q))
    (fun _ => Metric.isOpen_ball) (fun q _ => Set.mem_iUnion.mpr ⟨q, Metric.mem_ball_self (hσ_pos q)⟩)
  have ht_ne : t.Nonempty := by
    have h0 : ((0 : ℝ), (0 : Normal)) ∈ K := ⟨⟨le_rfl, Real.two_pi_pos.le⟩, Metric.mem_closedBall_self zero_le_one⟩
    have hm := ht h0
    simp only [Set.mem_iUnion] at hm
    obtain ⟨q, hqt, _⟩ := hm
    exact ⟨q, hqt⟩
  refine ⟨t.inf' ht_ne σ, (Finset.lt_inf'_iff ht_ne).mpr fun q _ => hσ_pos q, fun p hp θ u hu => ?_⟩
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ'_mem : θ' ∈ Icc 0 (2 * Real.pi) := by
    have h2pi := Real.two_pi_pos
    have h0 := Int.floor_le (θ / (2 * Real.pi))
    have h1 := Int.lt_floor_add_one (θ / (2 * Real.pi))
    exact ⟨by dsimp only [θ']; nlinarith [(le_div_iff₀ h2pi).mp h0],
           by dsimp only [θ']; nlinarith [(div_lt_iff₀ h2pi).mp h1]⟩
  have hper_z : ∀ (q_p : CPar) (m : ℤ) (t_θ : ℝ), F q_p (t_θ + (m : ℝ) * (2 * Real.pi), u) = F q_p (t_θ, u) := by
    intro q_p m t_θ
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have : t_θ + ((↑n + 1 : ℤ) : ℝ) * (2 * Real.pi) = (t_θ + ((↑n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [this, hper, ih]
    | pred n ih =>
      have h1 := hper q_p (t_θ + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi)) u
      have : (t_θ + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = t_θ + ((-n : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [this] at h1; rw [← h1, ih]
  have hshift : ∀ q_p : CPar, F q_p (θ, u) = F q_p (θ', u) := fun q_p => by
    have : θ = θ' + (k : ℝ) * (2 * Real.pi) := by dsimp only [θ']; ring
    rw [this]; exact hper_z q_p k θ'
  rw [hshift p, hshift p₀]
  have hmemK : (θ', u) ∈ K := ⟨hθ'_mem, by simpa [Metric.mem_closedBall, dist_zero_right] using hu⟩
  have hm := ht hmemK
  simp only [Set.mem_iUnion] at hm
  obtain ⟨q, hqt, hbq⟩ := hm
  exact hσ_bd q p (θ', u) (lt_of_lt_of_le hp (Finset.inf'_le σ hqt)) (by simpa [Metric.mem_ball, dist_eq_norm] using hbq)

private lemma recentered_fixedGraph_eq (M M₀ : BoxMap)
    (hs₁ : M.isStable₁ = M₀.isStable₁) (hs₂ : M.isStable₂ = M₀.isStable₂)
    (hMb : M.b ≤ (3 / 400) * M₀.ν)
    {η : ℝ} (hη : 0 ≤ η) (hη_ν : η ≤ (1 / 400) * M₀.ν)
    (hθ : |M.θ₀ - M₀.θ₀| ≤ η)
    (hd₁ : |M.d₁ - M₀.d₁| ≤ η) (hd₂ : |M.d₂ - M₀.d₂| ≤ η)
    (hf : ∀ θ u, ‖u‖ ≤ 1 → |M.f₁ (θ, u) - M₀.f₁ (θ, u)| ≤ η)
    (hg : ∀ θ u, ‖u‖ ≤ 1 → ‖M.g₁ (θ, u) - M₀.g₁ (θ, u)‖ ≤ η) :
    dist M.fixedGraph M₀.fixedGraph ≤ 24 * η / M₀.ν := by
  let L : (ℝ × Normal) →L[ℝ] Normal :=
    ((M.d₁ - M₀.d₁) • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ Normal)).prod
    ((M.d₂ - M₀.d₂) • (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ Normal))
  have hL_norm : ‖L‖ ≤ η := ContinuousLinearMap.opNorm_le_bound L hη fun v => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · change |(M.d₁ - M₀.d₁) * v.2.1| ≤ η * ‖v‖
      rw [abs_mul]
      have h1 : |v.2.1| ≤ ‖v.2‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
      have h2 : ‖v.2‖ ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      exact mul_le_mul hd₁ (le_trans h1 h2) (abs_nonneg _) hη
    · change |(M.d₂ - M₀.d₂) * v.2.2| ≤ η * ‖v‖
      rw [abs_mul]
      have h1 : |v.2.2| ≤ ‖v.2‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
      have h2 : ‖v.2‖ ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      exact mul_le_mul hd₂ (le_trans h1 h2) (abs_nonneg _) hη
  let g_rec : ℝ × Normal → Normal := fun q => L q + M.g₁ q
  let M_rec : BoxMap := {
    θ₀ := M.θ₀, d₁ := M₀.d₁, d₂ := M₀.d₂,
    isStable₁ := M₀.isStable₁, isStable₂ := M₀.isStable₂,
    ν := M₀.ν, b := graphC0 * M₀.ν,
    f₁ := M.f₁, g₁ := g_rec,
    hν_pos := M₀.hν_pos, hν_lt := M₀.hν_lt,
    hb_nonneg := by unfold graphC0; linarith [M₀.hν_pos],
    hb_le := le_rfl,
    hd₁_lo := M₀.hd₁_lo, hd₁_hi := M₀.hd₁_hi,
    hd₂_lo := M₀.hd₂_lo, hd₂_hi := M₀.hd₂_hi,
    hstab₁ := M₀.hstab₁, hstab₂ := M₀.hstab₂,
    hf₁_per := M.hf₁_per,
    hg₁_per := fun θ u => by simp [g_rec, L, M.hg₁_per],
    hf₁_smooth := M.hf₁_smooth,
    hg₁_smooth := (L.contDiff.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).add M.hg₁_smooth,
    hf₁_bd := fun k hk q hu => by
      have h1 := M.hf₁_bd k hk q hu
      unfold graphC0; linarith [M₀.hν_pos],
    hg₁_bd := fun k hk q hu => by
      have hsum := norm_iteratedFDeriv_add_le' (x := q)
        (L.contDiff.contDiffAt.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
        (M.hg₁_smooth.contDiffAt.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 3))
      have hL_bd : ‖iteratedFDeriv ℝ k L q‖ ≤ η := by
        have haff := norm_iteratedFDeriv_const_add_clm_eq (0 : Normal) L q
        have hfun : (fun y : ℝ × Normal => (0 : Normal) + L y) = ⇑L := funext fun y => zero_add _
        rw [hfun] at haff
        interval_cases k
        · rw [norm_iteratedFDeriv_zero]
          change ‖((M.d₁ - M₀.d₁) * q.2.1, (M.d₂ - M₀.d₂) * q.2.2)‖ ≤ η
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hu
          exact max_le
            (by rw [abs_mul]; exact le_trans (mul_le_mul hd₁ (le_trans (le_max_left _ _) hu) (abs_nonneg _) hη) (mul_one η).le)
            (by rw [abs_mul]; exact le_trans (mul_le_mul hd₂ (le_trans (le_max_right _ _) hu) (abs_nonneg _) hη) (mul_one η).le)
        · rw [haff.1]; exact hL_norm
        · rw [haff.2 2 le_rfl, norm_zero]; exact hη
        · rw [haff.2 3 (by omega), norm_zero]; exact hη
      have hM_bd := M.hg₁_bd k hk q hu
      unfold graphC0
      exact le_trans hsum (by linarith) }
  have hstep_eq : ∀ q : ℝ × Normal, M_rec.step q = M.step q := fun q => by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp [M_rec, g_rec, L, BoxMap.step] <;> ring
  have hfg_eq : M.fixedGraph = M_rec.fixedGraph := by
    apply BoundedContinuousFunction.ext
    intro θ₀
    let α : ℝ → ℝ := M.theta M.fixedGraph
    let β : ℝ → ℝ := M.thetaInv M.fixedGraph M.fixedGraph_mem
    let θ_orb : ℤ → ℝ := fun n => match n with
      | Int.ofNat m => α^[m] θ₀
      | Int.negSucc m => β^[m + 1] θ₀
    have hθ_step : ∀ n : ℤ, θ_orb (n + 1) = α (θ_orb n) := fun n => by
      cases n with
      | ofNat m =>
        change α^[m + 1] θ₀ = α (α^[m] θ₀)
        exact Function.iterate_succ_apply' α m θ₀
      | negSucc m =>
        cases m with
        | zero =>
          change θ₀ = α (β θ₀)
          exact (M.theta_thetaInv M.fixedGraph M.fixedGraph_mem θ₀).symm
        | succ m' =>
          change β^[m' + 1] θ₀ = α (β^[m' + 2] θ₀)
          rw [Function.iterate_succ_apply' β (m' + 1) θ₀]
          exact (M.theta_thetaInv M.fixedGraph M.fixedGraph_mem (β^[m' + 1] θ₀)).symm
    let p_orb : ℤ → ℝ × Normal := fun n => (θ_orb n, M.fixedGraph (θ_orb n))
    have huniq := M_rec.box_orbit_unique (p := p_orb)
      (fun n => by rw [hstep_eq]; simp only [p_orb, hθ_step]; exact (M.fixedGraph_invariant (θ_orb n)).symm)
      (fun n => M.fixedGraph_mem.2.1 (θ_orb n)) 0
    simpa [p_orb, θ_orb] using huniq
  have hdist := graphFixed_dist_le M_rec M₀ rfl rfl rfl rfl rfl (by linarith : 0 ≤ 2 * η)
    (by linarith)
    (fun θ u hu => le_trans (hf θ u hu) (by linarith))
    (fun θ u hu => by
      have hLq : ‖L (θ, u)‖ ≤ η := by
        change ‖((M.d₁ - M₀.d₁) * u.1, (M.d₂ - M₀.d₂) * u.2)‖ ≤ η
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hu
        exact max_le
          (by rw [abs_mul]; exact le_trans (mul_le_mul hd₁ (le_trans (le_max_left _ _) hu) (abs_nonneg _) hη) (mul_one η).le)
          (by rw [abs_mul]; exact le_trans (mul_le_mul hd₂ (le_trans (le_max_right _ _) hu) (abs_nonneg _) hη) (mul_one η).le)
      calc ‖M_rec.g₁ (θ, u) - M₀.g₁ (θ, u)‖
          = ‖L (θ, u) + (M.g₁ (θ, u) - M₀.g₁ (θ, u))‖ := by simp only [M_rec, g_rec]; abel_nf
        _ ≤ ‖L (θ, u)‖ + ‖M.g₁ (θ, u) - M₀.g₁ (θ, u)‖ := norm_add_le _ _
        _ ≤ η + η := add_le_add hLq (hg θ u hu)
        _ = 2 * η := by ring)
  rw [hfg_eq]
  have hν_eq : M_rec.ν = M₀.ν := rfl
  rw [hν_eq] at hdist
  exact le_trans hdist (le_of_eq (by ring))

private lemma wedge_rot_continuous {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    (wbf : WedgeBoxFamily wb lb) {δ v₀ : ℝ}
    (hδp : 0 < δ) (hδl : δ ≤ wbf.δ₂) (hv0p : 0 < |v₀|) (hv0l : |v₀| ≤ wbf.c₂)
    (hs0 : cf.rho * cf.cubic * v₀ < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ (v : ℝ) (hvp : 0 < |v|) (hvl : |v| ≤ wbf.c₂) (hsign : cf.rho * cf.cubic * v < 0),
      |v - v₀| < ρ →
      |(wedgeLift wbf (v, δ) hδp hδl hvp hvl hsign).translationNumber -
       (wedgeLift wbf (v₀, δ) hδp hδl hv0p hv0l hs0).translationNumber| < ε := by
  let p₀ : CPar := (v₀, δ)
  let M₀ := wbf.box p₀ hδp hδl hv0p hv0l hs0
  let L₀ := wedgeLift wbf p₀ hδp hδl hv0p hv0l hs0
  have ok₀ := wbf.ok p₀ hδp hδl hv0p hv0l hs0
  have hv0_1 : |p₀.1| ≤ wb.c₁ := le_trans ok₀.hv_le (min_le_left _ _)
  have hδ_1 : |p₀.2| ≤ wb.δ₁ := by rw [abs_of_pos hδp]; exact le_trans ok₀.hδ_le (min_le_left _ _)
  obtain ⟨δ_tn, hδ_tn, htn⟩ :=
    translationNumber_continuous_uniform L₀ (wedgeLift_contDiff wbf p₀ hδp hδl hv0p hv0l hs0).continuous hε
  let η : ℝ := min ((1 / 400) * M₀.ν) ((δ_tn * Real.pi) / (2 + 24 / M₀.ν))
  have hη_pos : 0 < η := by have := M₀.hν_pos; positivity
  have hf_cont : ∀ q : ℝ × Normal, ContinuousAt (fun pq : CPar × (ℝ × Normal) => f1Of lyap wb pq.1 pq.2) (p₀, q) :=
    fun q => f1_continuous_joint ok₀ q
  have hg_cont : ∀ q : ℝ × Normal, ContinuousAt (fun pq : CPar × (ℝ × Normal) => g1Of lyap wb pq.1 pq.2) (p₀, q) :=
    fun q => g1_continuous_joint ok₀ q
  have hf_per_all : ∀ p θ u, f1Of lyap wb p (θ + 2 * Real.pi, u) = f1Of lyap wb p (θ, u) := fun p θ u => by
    have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
      have : Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [f1Of, remRatioOf, RValOf, toNFState, wOf, hexp]
  have hg_per_all : ∀ p θ u, g1Of lyap wb p (θ + 2 * Real.pi, u) = g1Of lyap wb p (θ, u) := fun p θ u => by
    have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
      have : Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [g1Of, g1RemOf, remIOf, RValOf, toNFState, wOf, hexp]
  obtain ⟨ρf, hρf, hbf⟩ := uniform_close_on_compact_per hf_per_all hf_cont hη_pos
  obtain ⟨ρg, hρg, hbg⟩ := uniform_close_on_compact_per hg_per_all hg_cont hη_pos
  have hθ0_c : ContinuousAt (fun p : CPar => angNearOne (A0Of lyap wb p)) p₀ := by
    have hsz_cb : (wb.sStar p₀, wb.ZStar p₀) ∈ Metric.closedBall (0 : ℝ × ℝ) lb.r := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ok₀.hs_pos]
      exact max_le (le_of_lt (lt_of_le_of_lt (by linarith [ok₀.hs_pos]) (lt_of_le_of_lt (le_max_left _ _) ok₀.hs_IZ)))
        (le_of_lt (lt_of_le_of_lt (by linarith [ok₀.hs_pos, wb.hZ_bd p₀ hv0_1 hδ_1 hs0])
          (lt_of_le_of_lt (le_max_right _ _) ok₀.hs_IZ)))
    have hA0_c : ContinuousAt (A0Of lyap wb) p₀ :=
      ContinuousAt.comp (g := lyap.nf.A) (f := fun p : CPar => ((wb.sStar p, wb.ZStar p), p))
        (lb.hA_tot p₀ ok₀.hp_r _ hsz_cb).continuousAt
        (((wb.hs_cont p₀ hv0_1 hδ_1).continuousAt.prodMk (wb.hZ_cont p₀ hv0_1 hδ_1).continuousAt).prodMk continuousAt_id)
    have hre0 : 0 < (A0Of lyap wb p₀).re := by
      have h1 : |(A0Of lyap wb p₀ - 1).re| ≤ 1 / 4 := le_trans (Complex.abs_re_le_norm _) (ok₀.hA_bounds 0).1
      simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
    exact (angNearOne_contDiffAt hre0).continuousAt.comp hA0_c
  have hν_c : ContinuousAt wb.νOf p₀ := by
    have : wb.νOf = fun p : CPar => (|cf.cubic| / 4) * p.2 ^ 2 * wb.sStar p := funext wb.hν_def
    rw [this]; exact (continuousAt_const.mul (continuousAt_snd.pow 2)).mul (wb.hs_cont p₀ hv0_1 hδ_1).continuousAt
  obtain ⟨ρθ, hρθ, hbθ⟩ := Metric.continuousAt_iff.mp hθ0_c η hη_pos
  obtain ⟨ρd1, hρd1, hbd1⟩ := Metric.continuousAt_iff.mp (wb.hd1_cont p₀ hv0_1 hδ_1) η hη_pos
  obtain ⟨ρd2, hρd2, hbd2⟩ := Metric.continuousAt_iff.mp (wb.hd2_cont p₀ hv0_1 hδ_1) η hη_pos
  obtain ⟨ρν, hρν, hbν⟩ := Metric.continuousAt_iff.mp hν_c (M₀.ν / 2) (half_pos M₀.hν_pos)
  let ρ := min (min ρf ρg) (min (min ρθ ρν) (min ρd1 ρd2))
  refine ⟨ρ, by positivity, fun v hvp hvl hsign hv_close => ?_⟩
  let p : CPar := (v, δ)
  have hp_d : dist p p₀ < ρ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt hv_close (by positivity)
  have hp_n : ‖p - p₀‖ < ρ := by rwa [← dist_eq_norm]
  let M := wbf.box p hδp hδl hvp hvl hsign
  have hθ_le : |M.θ₀ - M₀.θ₀| ≤ η := by
    rw [wbf.box_θ₀, wbf.box_θ₀]
    have := hbθ (lt_of_lt_of_le hp_d (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
    rw [Real.dist_eq] at this; exact this.le
  have hd1_le : |M.d₁ - M₀.d₁| ≤ η := by
    rw [wbf.box_d₁, wbf.box_d₁]
    have := hbd1 (lt_of_lt_of_le hp_d (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    rw [Real.dist_eq] at this; exact this.le
  have hd2_le : |M.d₂ - M₀.d₂| ≤ η := by
    rw [wbf.box_d₂, wbf.box_d₂]
    have := hbd2 (lt_of_lt_of_le hp_d (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    rw [Real.dist_eq] at this; exact this.le
  have hν_le : M.ν ≤ (3 / 2) * M₀.ν := by
    rw [wbf.box_ν]
    have := hbν (lt_of_lt_of_le hp_d (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
    rw [Real.dist_eq] at this; rw [wbf.box_ν] at *; linarith [(abs_lt.mp this).2]
  have hMb : M.b ≤ (3 / 400) * M₀.ν := by rw [wbf.box_b, ← wbf.box_ν p hδp hδl hvp hvl hsign]; linarith
  have hf_le : ∀ θ u, ‖u‖ ≤ 1 → |M.f₁ (θ, u) - M₀.f₁ (θ, u)| ≤ η := fun θ u hu => by
    rw [wbf.box_f₁, wbf.box_f₁]
    have := hbf p (lt_of_lt_of_le hp_n (le_trans (min_le_left _ _) (min_le_left _ _))) θ u hu
    rw [Real.norm_eq_abs] at this; exact this.le
  have hg_le : ∀ θ u, ‖u‖ ≤ 1 → ‖M.g₁ (θ, u) - M₀.g₁ (θ, u)‖ ≤ η := fun θ u hu => by
    rw [wbf.box_g₁, wbf.box_g₁]
    exact (hbg p (lt_of_lt_of_le hp_n (le_trans (min_le_left _ _) (min_le_right _ _))) θ u hu).le
  have hdist_h : dist M.fixedGraph M₀.fixedGraph ≤ 24 * η / M₀.ν :=
    recentered_fixedGraph_eq M M₀
      (by rw [wbf.box_s₁, wbf.box_s₁]) (by rw [wbf.box_s₂, wbf.box_s₂])
      hMb hη_pos.le (min_le_left _ _) hθ_le hd1_le hd2_le hf_le hg_le
  have hΘ_bd : ∀ θ : ℝ, |M.theta M.fixedGraph θ - M₀.theta M₀.fixedGraph θ| ≤ (2 + 24 / M₀.ν) * η := fun θ => by
    have hdiff_f : |M.f₁ (θ, M.fixedGraph θ) - M.f₁ (θ, M₀.fixedGraph θ)| ≤
        M.b * ‖M.fixedGraph θ - M₀.fixedGraph θ‖ := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fun u : Normal => M.f₁ (θ, u)) (s := Metric.closedBall (0 : Normal) 1)
        (fun u _ => (M.hf₁_smooth.differentiable (by norm_num) (θ, u)).comp u (differentiableAt_const θ |>.prodMk differentiableAt_id))
        (fun u hu => by
          have hfd : ‖fderiv ℝ (fun v : Normal => M.f₁ (θ, v)) u‖ ≤ ‖fderiv ℝ M.f₁ (θ, u)‖ := by
            let emb : Normal →L[ℝ] ℝ × Normal := ContinuousLinearMap.inr ℝ ℝ Normal
            have hemb : ‖emb‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound emb zero_le_one fun v => by
              simp [emb, Prod.norm_def]
            have hc := ((M.hf₁_smooth.differentiable (by norm_num) (θ, u)).hasFDerivAt.comp u
              ((hasFDerivAt_const θ u).prodMk (hasFDerivAt_id u))).fderiv
            change ‖fderiv ℝ (M.f₁ ∘ fun v => (θ, v)) u‖ ≤ _
            rw [hc]
            calc ‖(fderiv ℝ M.f₁ (θ, u)).comp ((0 : Normal →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Normal))‖
                ≤ ‖fderiv ℝ M.f₁ (θ, u)‖ * ‖(0 : Normal →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Normal)‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ ‖fderiv ℝ M.f₁ (θ, u)‖ * 1 := mul_le_mul_of_nonneg_left
                  (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]) (norm_nonneg _)
              _ = ‖fderiv ℝ M.f₁ (θ, u)‖ := mul_one _
          have h1 := M.hf₁_bd 1 (by omega) (θ, u) (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)
          rw [norm_iteratedFDeriv_one] at h1
          exact le_trans hfd h1)
        (convex_closedBall 0 1)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using M₀.fixedGraph_mem.2.1 θ)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using M.fixedGraph_mem.2.1 θ)
      simpa [Real.norm_eq_abs] using hmvt
    have hpt : ‖M.fixedGraph θ - M₀.fixedGraph θ‖ ≤ 24 * η / M₀.ν :=
      le_trans (BoundedContinuousFunction.norm_coe_le_norm (M.fixedGraph - M₀.fixedGraph) θ)
        (by rwa [← dist_eq_norm])
    have hb1 : M.b ≤ 1 := by linarith [M.b_lt_inv200]
    have htri : M.theta M.fixedGraph θ - M₀.theta M₀.fixedGraph θ =
        (M.θ₀ - M₀.θ₀) + (M.f₁ (θ, M.fixedGraph θ) - M.f₁ (θ, M₀.fixedGraph θ)) +
        (M.f₁ (θ, M₀.fixedGraph θ) - M₀.f₁ (θ, M₀.fixedGraph θ)) := by
      unfold BoxMap.theta; ring
    rw [htri]
    calc |(M.θ₀ - M₀.θ₀) + (M.f₁ (θ, M.fixedGraph θ) - M.f₁ (θ, M₀.fixedGraph θ)) +
            (M.f₁ (θ, M₀.fixedGraph θ) - M₀.f₁ (θ, M₀.fixedGraph θ))|
        ≤ |M.θ₀ - M₀.θ₀| + |M.f₁ (θ, M.fixedGraph θ) - M.f₁ (θ, M₀.fixedGraph θ)| +
          |M.f₁ (θ, M₀.fixedGraph θ) - M₀.f₁ (θ, M₀.fixedGraph θ)| :=
          le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ η + 1 * (24 * η / M₀.ν) + η :=
          add_le_add (add_le_add hθ_le (le_trans hdiff_f (mul_le_mul hb1 hpt (norm_nonneg _) zero_le_one)))
            (hf_le θ (M₀.fixedGraph θ) (M₀.fixedGraph_mem.2.1 θ))
      _ = (2 + 24 / M₀.ν) * η := by ring
  refine htn (wedgeLift wbf p hδp hδl hvp hvl hsign) fun x => ?_
  dsimp only [wedgeLift, L₀]
  rw [liftOfTwoPi_apply, liftOfTwoPi_apply, ← sub_div, abs_div,
      abs_of_pos Real.two_pi_pos]
  have h1 := hΘ_bd (2 * Real.pi * x)
  have h2 : (2 + 24 / M₀.ν) * η ≤ δ_tn * Real.pi := by
    have hη_r : η ≤ (δ_tn * Real.pi) / (2 + 24 / M₀.ν) :=
      min_le_right ((1 / 400) * M₀.ν) ((δ_tn * Real.pi) / (2 + 24 / M₀.ν))
    have hpos_d : 0 < 2 + 24 / M₀.ν := by have := M₀.hν_pos; positivity
    have := (le_div_iff₀ hpos_d).mp hη_r
    linarith
  have h3 : (2 + 24 / M₀.ν) * η < δ_tn * (2 * Real.pi) := by nlinarith [Real.pi_pos, hδ_tn]
  exact (div_lt_iff₀ Real.two_pi_pos).mpr (lt_of_le_of_lt h1 h3)

private lemma translationNumber_sub_const_le (f : CircleDeg1Lift) {c b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x : ℝ, |f x - x - c| ≤ b) :
    |f.translationNumber - c| ≤ b := by
  have hiter : ∀ N : ℕ, |(f ^ N) 0 - (N : ℝ) * c| ≤ (N : ℝ) * b := by
    intro N; induction N with
    | zero => simp
    | succ n ih =>
      rw [CircleDeg1Lift.coe_pow, Function.iterate_succ_apply', ← CircleDeg1Lift.coe_pow]
      have heq : f ((f ^ n) 0) - ((n + 1 : ℕ) : ℝ) * c =
          (f ((f ^ n) 0) - (f ^ n) 0 - c) + ((f ^ n) 0 - (n : ℝ) * c) := by push_cast; ring
      rw [heq]
      calc |(f ((f ^ n) 0) - (f ^ n) 0 - c) + ((f ^ n) 0 - (n : ℝ) * c)|
          ≤ |f ((f ^ n) 0) - (f ^ n) 0 - c| + |(f ^ n) 0 - (n : ℝ) * c| := abs_add_le _ _
        _ ≤ b + (n : ℝ) * b := add_le_add (h _) ih
        _ = ((n + 1 : ℕ) : ℝ) * b := by push_cast; ring
  by_contra hlt; push_neg at hlt
  have hgap : 0 < |f.translationNumber - c| - b := sub_pos.mpr hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (|f.translationNumber - c| - b))
  have hN_pos : 0 < (N : ℝ) := lt_trans (by positivity) hN
  have h1 : 1 < (N : ℝ) * (|f.translationNumber - c| - b) := by
    have := (div_lt_iff₀ hgap).mp hN; linarith
  have hbd := f.dist_pow_map_zero_mul_translationNumber_le N
  rw [Real.dist_eq] at hbd
  have htri : (N : ℝ) * |f.translationNumber - c| ≤ 1 + (N : ℝ) * b := by
    have heq : (N : ℝ) * f.translationNumber - (N : ℝ) * c =
        ((N : ℝ) * f.translationNumber - (f ^ N) 0) + ((f ^ N) 0 - (N : ℝ) * c) := by ring
    calc (N : ℝ) * |f.translationNumber - c|
        = |(N : ℝ) * f.translationNumber - (N : ℝ) * c| := by
            rw [← mul_sub, abs_mul, abs_of_pos hN_pos]
      _ ≤ |(N : ℝ) * f.translationNumber - (f ^ N) 0| + |(f ^ N) 0 - (N : ℝ) * c| := by
            rw [heq]; exact abs_add_le _ _
      _ ≤ 1 + (N : ℝ) * b := add_le_add (by rwa [abs_sub_comm]) (hiter N)
  linarith

private lemma angNearOne_A_twist_bound {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (ha : 0 < cf.a) (nf : NormalFormData hyp ret red hc) :
    ∃ r_tw > 0, ∃ C_tw0 > 0, ∀ (I Z v δ : ℝ), ‖(((I, Z), v), δ)‖ ≤ r_tw →
      |angNearOne (nf.A ((I, Z), (v, δ))) - angNearOne (nf.A ((0, 0), (0, δ))) -
        δ * (-1 / (6 * Real.sqrt cf.a)) * I| ≤
        C_tw0 * |δ| * (‖((I, Z), v)‖ * |δ| + I ^ 2) := by
  let Y := (ℝ × ℝ) × ℝ
  let Φ : Y × ℝ → ℝ := fun q => angNearOne (nf.A (q.1.1, (q.1.2, q.2)))
  let D1 : Y × ℝ → ℝ := fun q => fderiv ℝ Φ q (0, 1)
  let D2 : Y × ℝ → ℝ := fun q => fderiv ℝ D1 q (0, 1)
  have hΦ_ev : ∀ᶠ q : Y × ℝ in 𝓝 (0, 0), ContDiffAt ℝ 6 Φ q := by
    let pack : Y × ℝ → (ℝ × ℝ) × CPar := fun q => (q.1.1, (q.1.2, q.2))
    have hpack : ContDiff ℝ ∞ pack := contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
    have hpack_t : Tendsto pack (𝓝 (0, 0)) (𝓝 ((0, 0), 0)) := hpack.continuous.tendsto _
    have hA_re : ∀ᶠ r : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0), 0 < (nf.A r).re := by
      have h0 : (nf.A ((0, 0), 0)).re = 1 := by
        have hinit : nf.A ((0, 0), ((0 : ℝ), (0 : ℝ))) = 1 := nf.A_init ((0, 0), (0 : ℝ))
        change (nf.A ((0, 0), ((0 : ℝ), (0 : ℝ)))).re = 1
        rw [hinit]; simp
      have hc : ContinuousAt (fun r : (ℝ × ℝ) × CPar => (nf.A r).re) ((0, 0), 0) :=
        Complex.reCLM.continuous.continuousAt.comp nf.contDiffA.self_of_nhds.continuousAt
      have hmem : Ioi (0 : ℝ) ∈ 𝓝 ((fun r => (nf.A r).re) ((0, 0), 0)) := by
        change Ioi (0 : ℝ) ∈ 𝓝 (nf.A ((0, 0), 0)).re
        rw [h0]; exact Ioi_mem_nhds zero_lt_one
      exact hc.eventually hmem
    filter_upwards [hpack_t.eventually nf.contDiffA, hpack_t.eventually hA_re] with q hA hre
    exact ContDiffAt.comp (g := angNearOne) (f := fun r : Y × ℝ => nf.A (pack r)) q
      ((angNearOne_contDiffAt hre).of_le (by simp : (6 : ℕ∞ω) ≤ ∞))
      (hA.comp q (hpack.contDiffAt.of_le (by simp : (6 : ℕ∞ω) ≤ ∞)))
  have hD1_ev : ∀ᶠ q : Y × ℝ in 𝓝 (0, 0), ContDiffAt ℝ 5 D1 q := by
    filter_upwards [hΦ_ev.eventually_nhds] with q hq
    have hfd : ContDiffAt ℝ 5 (fderiv ℝ Φ) q :=
      hq.self_of_nhds.fderiv_right (by norm_num : (5 : ℕ∞ω) + 1 ≤ 6)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : Y), (1 : ℝ))).contDiff.contDiffAt.comp q hfd
  have hD2_ev : ∀ᶠ q : Y × ℝ in 𝓝 (0, 0), ContDiffAt ℝ 4 D2 q := by
    filter_upwards [hD1_ev.eventually_nhds] with q hq
    have hfd : ContDiffAt ℝ 4 (fderiv ℝ D1) q :=
      hq.self_of_nhds.fderiv_right (by norm_num : (4 : ℕ∞ω) + 1 ≤ 5)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : Y), (1 : ℝ))).contDiff.contDiffAt.comp q hfd
  have hAexp_ev : ∀ᶠ y : Y in 𝓝 0,
      HasDerivAt (fun δ : ℝ => Φ (y, δ)) (omegaSq cf.a y.1.1) 0 := by
    have ht : Tendsto (fun y : Y => (y.1, (y.2, (0 : ℝ)))) (𝓝 0) (𝓝 ((0, 0), 0)) :=
      (by fun_prop : Continuous fun y : Y => (y.1, (y.2, (0 : ℝ)))).tendsto 0
    filter_upwards [ht.eventually nf.A_expand] with y hy
    have h0 : nf.A (y.1, (y.2, (0 : ℝ))) = 1 := nf.A_init (y.1, y.2)
    have h1 : HasFDerivAt angNearOne Complex.imCLM (nf.A (y.1, (y.2, (0 : ℝ)))) := by
      rw [h0]; exact angNearOne_hasFDerivAt_one
    have hcomp := h1.comp_hasDerivAt (0 : ℝ) hy
    change HasDerivAt (angNearOne ∘ fun δ : ℝ => nf.A (y.1, (y.2, δ))) (omegaSq cf.a y.1.1) 0
    have him : Complex.imCLM (Complex.I * (omegaSq cf.a y.1.1 : ℂ)) = omegaSq cf.a y.1.1 := by
      simp [Complex.imCLM_apply, Complex.mul_im]
    rwa [him] at hcomp
  obtain ⟨r₁, hr₁, hb1⟩ := Metric.eventually_nhds_iff.mp (hΦ_ev.and (hD1_ev.and hD2_ev))
  obtain ⟨r₂, hr₂, hb2⟩ := Metric.eventually_nhds_iff.mp hAexp_ev
  obtain ⟨r₃, hr₃, hb3⟩ := Metric.eventually_nhds_iff.mp (omegaSq_contDiff ha)
  let r_tw : ℝ := min (min r₁ r₂) r₃ / 2
  have hr_tw : 0 < r_tw := by positivity
  have hmem₁ : ∀ q : Y × ℝ, ‖q‖ ≤ r_tw → dist q (0, 0) < r₁ := fun q hq => by
    have hq' : dist q (0, 0) ≤ r_tw := by change dist q (0 : Y × ℝ) ≤ r_tw; rwa [dist_zero_right]
    exact lt_of_le_of_lt hq' (lt_of_lt_of_le (half_lt_self (by positivity))
      (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hmem₂ : ∀ y : Y, ‖y‖ ≤ r_tw → dist y 0 < r₂ := fun y hy =>
    lt_of_le_of_lt (by rwa [dist_zero_right]) (lt_of_lt_of_le (half_lt_self (by positivity))
      (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hmem₃ : ∀ I : ℝ, |I| ≤ r_tw → dist I 0 < r₃ := fun I hI =>
    lt_of_le_of_lt (by rwa [dist_zero_right, Real.norm_eq_abs]) (lt_of_lt_of_le (half_lt_self (by positivity))
      (min_le_right _ _))
  obtain ⟨M₃, hM₃, hM₃_bd⟩ := compact_C3_bound (isCompact_closedBall (0 : Y × ℝ) r_tw)
    ⟨(0, 0), Metric.mem_closedBall_self hr_tw.le⟩ (f := D2) fun q hq =>
    (hb1 (hmem₁ q (by simpa [Metric.mem_closedBall, dist_zero_right] using hq))).2.2.of_le (by norm_num)
  obtain ⟨Mω, hMω, hMω_bd⟩ := compact_C3_bound (isCompact_closedBall (0 : ℝ) r_tw)
    ⟨0, Metric.mem_closedBall_self hr_tw.le⟩ (f := omegaSq cf.a) fun I hI =>
    (hb3 (hmem₃ I (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hI))).of_le (by norm_num)
  refine ⟨r_tw, hr_tw, max M₃ Mω, by positivity, fun I Z v δ hnorm => ?_⟩
  let y : Y := ((I, Z), v)
  have hy_n : ‖y‖ ≤ r_tw := le_trans (by rw [Prod.norm_def]; exact le_max_left _ _) hnorm
  have hδ_n : |δ| ≤ r_tw := le_trans (by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _) hnorm
  have hI_n : |I| ≤ r_tw := le_trans (by rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]; exact le_trans (le_max_left _ _) (le_max_left _ _)) hy_n
  have hseg_s : ∀ s : ℝ, |s| ≤ |δ| → ‖(y, s)‖ ≤ r_tw ∧ ‖((0 : Y), s)‖ ≤ r_tw := fun s hs =>
    ⟨by rw [Prod.norm_def, Real.norm_eq_abs]; exact max_le hy_n (le_trans hs hδ_n),
     by rw [Prod.norm_def, norm_zero, Real.norm_eq_abs]; exact max_le hr_tw.le (le_trans hs hδ_n)⟩
  have hD2_diff : ∀ s : ℝ, |s| ≤ |δ| → |D2 (y, s) - D2 (0, s)| ≤ M₃ * ‖y‖ := fun s hs => by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun y' : Y => D2 (y', s)) (s := Metric.closedBall (0 : Y) r_tw)
      (fun y' hy' => by
        have hyn : ‖(y', s)‖ ≤ r_tw := by
          rw [Prod.norm_def, Real.norm_eq_abs]
          exact max_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hy') (le_trans hs hδ_n)
        exact ((hb1 (hmem₁ (y', s) hyn)).2.2.comp y' (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
      (fun y' hy' => by
        have hyn : ‖(y', s)‖ ≤ r_tw := by
          rw [Prod.norm_def, Real.norm_eq_abs]
          exact max_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hy') (le_trans hs hδ_n)
        have h1 := iteratedFDeriv_slice_le (k := 1) ((hb1 (hmem₁ (y', s) hyn)).2.2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 4))
        rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at h1
        have h2 := hM₃_bd 1 (by omega) (y', s) (by simpa [Metric.mem_closedBall, dist_zero_right] using hyn)
        rw [norm_iteratedFDeriv_one] at h2
        exact le_trans h1 h2)
      (convex_closedBall 0 r_tw) (Metric.mem_closedBall_self hr_tw.le)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hy_n)
    simpa [Real.norm_eq_abs] using hmvt
  let g : ℝ → ℝ := fun s => Φ (y, s) - Φ (0, s) - s * (omegaSq cf.a I - omegaSq cf.a 0)
  let g' : ℝ → ℝ := fun s => D1 (y, s) - D1 (0, s) - (omegaSq cf.a I - omegaSq cf.a 0)
  have hg_0 : g 0 = 0 := by
    change angNearOne (nf.A (y.1, (y.2, (0 : ℝ)))) - angNearOne (nf.A ((0, 0), ((0 : ℝ), (0 : ℝ)))) -
      0 * (omegaSq cf.a I - omegaSq cf.a 0) = 0
    rw [nf.A_init (y.1, y.2), nf.A_init ((0, 0), (0 : ℝ))]; simp [angNearOne_one]
  have hg'_0 : g' 0 = 0 := by
    have hd1 : D1 (y, 0) = omegaSq cf.a I := by
      have h1 := ((hb1 (hmem₁ (y, 0) (by rw [Prod.norm_def, norm_zero]; exact max_le hy_n hr_tw.le))).1.differentiableAt (by norm_num)).hasFDerivAt
      have h2 := h1.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) y).prodMk (hasDerivAt_id (0 : ℝ)))
      exact h2.unique (hb2 (hmem₂ y hy_n))
    have hd0 : D1 (0, 0) = omegaSq cf.a 0 := by
      have h1 := ((hb1 (hmem₁ (0, 0) (by simp [hr_tw.le]))).1.differentiableAt (by norm_num)).hasFDerivAt
      have h2 := h1.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (0 : Y)).prodMk (hasDerivAt_id (0 : ℝ)))
      exact h2.unique (hb2 (hmem₂ 0 (by simp [hr_tw.le])))
    simp [g', hd1, hd0]
  have hgd : ∀ s : ℝ, |s| ≤ |δ| → HasDerivAt g (g' s) s := fun s hs => by
    have hns := hseg_s s hs
    have h1 := ((hb1 (hmem₁ (y, s) hns.1)).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))
    have h2 := ((hb1 (hmem₁ (0, s) hns.2)).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s (0 : Y)).prodMk (hasDerivAt_id s))
    have h3 : HasDerivAt (fun t : ℝ => t * (omegaSq cf.a I - omegaSq cf.a 0)) (omegaSq cf.a I - omegaSq cf.a 0) s := by
      simpa using (hasDerivAt_id s).mul_const (omegaSq cf.a I - omegaSq cf.a 0)
    exact (h1.sub h2).sub h3
  have hg'd : ∀ s : ℝ, |s| ≤ |δ| → HasDerivAt g' (D2 (y, s) - D2 (0, s)) s := fun s hs => by
    have hns := hseg_s s hs
    have h1 := ((hb1 (hmem₁ (y, s) hns.1)).2.1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))
    have h2 := ((hb1 (hmem₁ (0, s) hns.2)).2.1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s (0 : Y)).prodMk (hasDerivAt_id s))
    exact (h1.sub h2).sub_const _
  have hg'_bd : ∀ s : ℝ, |s| ≤ |δ| → |g' s| ≤ M₃ * ‖y‖ * |δ| := fun s hs => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Metric.closedBall (0 : ℝ) |δ|)
      (fun t ht => (hg'd t (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht)).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact hD2_diff t (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht))
      (convex_closedBall 0 |δ|) (Metric.mem_closedBall_self (abs_nonneg δ))
      (show s ∈ Metric.closedBall 0 |δ| by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hs)
    rw [hg'_0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact le_trans hmvt (mul_le_mul_of_nonneg_left hs (mul_nonneg hM₃.le (norm_nonneg y)))
  have hg_bd : |g δ| ≤ M₃ * ‖y‖ * δ ^ 2 := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Metric.closedBall (0 : ℝ) |δ|)
      (fun t ht => (hgd t (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht)).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact hg'_bd t (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht))
      (convex_closedBall 0 |δ|) (Metric.mem_closedBall_self (abs_nonneg δ))
      (show δ ∈ Metric.closedBall 0 |δ| by simp [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
    rw [hg_0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |g δ| ≤ M₃ * ‖y‖ * |δ| * |δ| := hmvt
      _ = M₃ * ‖y‖ * δ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hω_bd : |omegaSq cf.a I - omegaSq cf.a 0 - (-1 / (6 * Real.sqrt cf.a)) * I| ≤ Mω * I ^ 2 := by
    let ψ : ℝ → ℝ := fun t => omegaSq cf.a t - omegaSq cf.a 0 - (-1 / (6 * Real.sqrt cf.a)) * t
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ'0 : deriv ψ 0 = 0 := by
      have hd1 : HasDerivAt (fun t => omegaSq cf.a t - omegaSq cf.a 0) (-1 / (6 * Real.sqrt cf.a)) 0 :=
        (omegaSq_deriv_zero ha).sub_const (omegaSq cf.a 0)
      have hd2 : HasDerivAt (fun t : ℝ => (-1 / (6 * Real.sqrt cf.a)) * t) (-1 / (6 * Real.sqrt cf.a)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-1 / (6 * Real.sqrt cf.a))
      have hd : HasDerivAt ψ ((-1 / (6 * Real.sqrt cf.a)) - (-1 / (6 * Real.sqrt cf.a))) 0 := hd1.sub hd2
      rw [hd.deriv]; ring
    have hψ'_bd : ∀ t : ℝ, |t| ≤ |I| → |deriv ψ t| ≤ Mω * |I| := fun t ht => by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := deriv ψ) (f' := fun u => deriv (deriv (omegaSq cf.a)) u) (s := Metric.closedBall (0 : ℝ) |I|)
        (fun u hu => by
          have hun : |u| ≤ r_tw := le_trans (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hu) hI_n
          have hωcd := hb3 (hmem₃ u hun)
          have hderiv_eq : deriv ψ =ᶠ[𝓝 u] fun x => deriv (omegaSq cf.a) x - (-1 / (6 * Real.sqrt cf.a)) := by
            filter_upwards [hωcd.eventually (by norm_num)] with x hx
            have hd := ((hx.differentiableAt (by norm_num)).hasDerivAt.sub_const (omegaSq cf.a 0)).sub
              (by simpa using (hasDerivAt_id x).const_mul (-1 / (6 * Real.sqrt cf.a)))
            exact hd.deriv
          have hdd : DifferentiableAt ℝ (deriv (omegaSq cf.a)) u := by
            have hfd := (hωcd.fderiv_right (by norm_num : (5 : ℕ∞ω) + 1 ≤ 6)).differentiableAt (by norm_num)
            have heq : deriv (omegaSq cf.a) = fun x => fderiv ℝ (omegaSq cf.a) x 1 := rfl
            rw [heq]; exact hfd.clm_apply (differentiableAt_const (1 : ℝ))
          exact (hdd.hasDerivAt.sub_const (-1 / (6 * Real.sqrt cf.a))).congr_of_eventuallyEq hderiv_eq |>.hasDerivWithinAt)
        (fun u hu => by
          have hun : |u| ≤ r_tw := le_trans (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hu) hI_n
          have h2 : ‖iteratedFDeriv ℝ 2 (omegaSq cf.a) u‖ ≤ Mω :=
            hMω_bd 2 (by omega) u (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hun)
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one] at h2
          exact h2)
        (convex_closedBall 0 |I|) (Metric.mem_closedBall_self (abs_nonneg I))
        (show t ∈ Metric.closedBall 0 |I| by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht)
      rw [hψ'0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      exact le_trans hmvt (mul_le_mul_of_nonneg_left ht hMω.le)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Metric.closedBall (0 : ℝ) |I|)
      (fun t ht => by
        have htn : |t| ≤ r_tw := le_trans (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht) hI_n
        have hcd : ContDiffAt ℝ 6 ψ t := ((hb3 (hmem₃ t htn)).sub contDiffAt_const).sub
          (contDiffAt_const.mul contDiffAt_id)
        exact (hcd.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact hψ'_bd t (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht))
      (convex_closedBall 0 |I|) (Metric.mem_closedBall_self (abs_nonneg I))
      (show I ∈ Metric.closedBall 0 |I| by simp [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
    rw [hψ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |ψ I| ≤ Mω * |I| * |I| := hmvt
      _ = Mω * I ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hsplit : Φ (y, δ) - Φ (0, δ) - δ * (-1 / (6 * Real.sqrt cf.a)) * I =
      g δ + δ * (omegaSq cf.a I - omegaSq cf.a 0 - (-1 / (6 * Real.sqrt cf.a)) * I) := by
    dsimp only [g]; ring
  change |Φ (y, δ) - Φ (0, δ) - δ * (-1 / (6 * Real.sqrt cf.a)) * I| ≤ _
  rw [hsplit]
  calc |g δ + δ * (omegaSq cf.a I - omegaSq cf.a 0 - (-1 / (6 * Real.sqrt cf.a)) * I)|
      ≤ |g δ| + |δ| * |omegaSq cf.a I - omegaSq cf.a 0 - (-1 / (6 * Real.sqrt cf.a)) * I| := by
          rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ M₃ * ‖y‖ * δ ^ 2 + |δ| * (Mω * I ^ 2) :=
          add_le_add hg_bd (mul_le_mul_of_nonneg_left hω_bd (abs_nonneg δ))
    _ = M₃ * |δ| * (‖y‖ * |δ|) + Mω * |δ| * I ^ 2 := by rw [← sq_abs δ]; ring
    _ ≤ max M₃ Mω * |δ| * (‖y‖ * |δ|) + max M₃ Mω * |δ| * I ^ 2 :=
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg δ)) (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg δ)) (sq_nonneg I))
    _ = max M₃ Mω * |δ| * (‖y‖ * |δ| + I ^ 2) := by ring

private lemma wedge_rot_twist {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    (ha : 0 < cf.a) (wbf : WedgeBoxFamily wb lb) :
    ∃ c₃ δ₃ C_tw : ℝ, 0 < c₃ ∧ 0 < δ₃ ∧ 0 < C_tw ∧
      c₃ ≤ wbf.c₂ ∧ δ₃ ≤ wbf.δ₂ ∧
      ∀ (p : CPar) (hδp : 0 < p.2) (hδl : p.2 ≤ δ₃) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ c₃)
        (hsign : cf.rho * cf.cubic * p.1 < 0)
        (hδ2 : p.2 ≤ wbf.δ₂) (hv2 : |p.1| ≤ wbf.c₂),
        |2 * Real.pi * (wedgeLift wbf p hδp hδ2 hvp hv2 hsign).translationNumber -
          Complex.arg (upper ret.K branch rate (scaledPar crit 0 p.2)) +
          p.2 * wb.sStar p / (6 * Real.sqrt cf.a)| ≤
          C_tw * p.2 * wb.sStar p * (wb.sStar p + p.2) := by
  obtain ⟨r_tw, hr_tw, C_tw0, hC_tw0, htw0⟩ := angNearOne_A_twist_bound ha lyap.nf
  let C_y : ℝ := max (max 1 wb.cZ) (1 / wb.cLo)
  have hCy_pos : 0 < C_y := by have := wb.hcLo; positivity
  let c₃ : ℝ := min wbf.c₂ (min (r_tw / (wb.cHi * max 1 wb.cZ)) (min r_tw lb.r))
  let δ₃ : ℝ := min wbf.δ₂ (min r_tw lb.r)
  let C_tw : ℝ := C_tw0 * max C_y 1 + |cf.cubic| / 800
  have hc₃ : 0 < c₃ := by have := wbf.hc₂; have := wb.hcHi; have := lb.hr; positivity
  have hδ₃ : 0 < δ₃ := by have := wbf.hδ₂; have := lb.hr; positivity
  have hC_tw : 0 < C_tw := by positivity
  refine ⟨c₃, δ₃, C_tw, hc₃, hδ₃, hC_tw, min_le_left _ _, min_le_left _ _, ?_⟩
  intro p hδp hδl hvp hvl hsign hδ2 hv2
  have ok := wbf.ok p hδp hδ2 hvp hv2 hsign
  have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
  have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos hδp]; exact le_trans ok.hδ_le (min_le_left _ _)
  have hs_pos : 0 < wb.sStar p := ok.hs_pos
  have hnorm_tw : ‖(((wb.sStar p, wb.ZStar p), p.1), p.2)‖ ≤ r_tw := by
    have hs_r : wb.sStar p * max 1 wb.cZ ≤ r_tw := by
      have h2 := wb.hs_hi p hv1 hδ1 hsign
      have h3 : |p.1| ≤ r_tw / (wb.cHi * max 1 wb.cZ) :=
        le_trans hvl (le_trans (min_le_right _ _) (min_le_left _ _))
      have h4 : wb.cHi * max 1 wb.cZ * |p.1| ≤ r_tw :=
        (le_div_iff₀' (by have := wb.hcHi; positivity)).mp h3
      have h5 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ max 1 wb.cZ)
      linarith
    have hZ_r : |wb.ZStar p| ≤ r_tw := by
      calc |wb.ZStar p| ≤ wb.cZ * wb.sStar p := wb.hZ_bd p hv1 hδ1 hsign
        _ ≤ max 1 wb.cZ * wb.sStar p := mul_le_mul_of_nonneg_right (le_max_right 1 wb.cZ) hs_pos.le
        _ = wb.sStar p * max 1 wb.cZ := mul_comm _ _
        _ ≤ r_tw := hs_r
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs_pos, abs_of_pos hδp]
    refine max_le (max_le (max_le ?_ hZ_r)
      (le_trans hvl (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
      (le_trans hδl (le_trans (min_le_right _ _) (min_le_left _ _)))
    calc wb.sStar p = wb.sStar p * 1 := (mul_one _).symm
      _ ≤ wb.sStar p * max 1 wb.cZ := mul_le_mul_of_nonneg_left (le_max_left 1 wb.cZ) hs_pos.le
      _ ≤ r_tw := hs_r
  have htw := htw0 (wb.sStar p) (wb.ZStar p) p.1 p.2 hnorm_tw
  have hy_le : ‖((wb.sStar p, wb.ZStar p), p.1)‖ ≤ C_y * wb.sStar p := by
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hs_pos]
    refine max_le (max_le ?_ ?_) ?_
    · calc wb.sStar p = 1 * wb.sStar p := (one_mul _).symm
        _ ≤ C_y * wb.sStar p := mul_le_mul_of_nonneg_right (le_trans (le_max_left 1 wb.cZ) (le_max_left _ _)) hs_pos.le
    · calc |wb.ZStar p| ≤ wb.cZ * wb.sStar p := wb.hZ_bd p hv1 hδ1 hsign
        _ ≤ C_y * wb.sStar p := mul_le_mul_of_nonneg_right (le_trans (le_max_right 1 wb.cZ) (le_max_left _ _)) hs_pos.le
    · have hlo := wb.hs_lo p hv1 hδ1 hsign
      have h1 : |p.1| ≤ (1 / wb.cLo) * wb.sStar p := by
        rw [one_div_mul_eq_div, le_div_iff₀' wb.hcLo]; exact hlo
      exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) hs_pos.le)
  have hA0_eq : angNearOne (lyap.nf.A ((0, 0), ((0 : ℝ), p.2))) =
      Complex.arg (upper ret.K branch rate (scaledPar crit 0 p.2)) := by
    have hp0_r : ‖((0 : ℝ), p.2)‖ ≤ lb.r := by
      rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos hδp]
      exact max_le lb.hr.le (le_trans hδl (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hsp := lb.hspec (0, p.2) hp0_r hδp
    rw [hsp]
    have hre_pos : 0 < (lyap.nf.A ((0, 0), ((0 : ℝ), p.2))).re := by
      have h1 : |(lyap.nf.A ((0, 0), ((0 : ℝ), p.2)) - 1).re| ≤ 1 / 4 :=
        le_trans (Complex.abs_re_le_norm _) (lb.hA_bd (0, p.2) hp0_r (0, 0) (Metric.mem_closedBall_self lb.hr.le)).1
      simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
    rw [hsp] at hre_pos
    exact angNearOne_eq_arg hre_pos
  rw [hA0_eq, abs_of_pos hδp] at htw
  let M := wbf.box p hδp hδ2 hvp hv2 hsign
  let L := wedgeLift wbf p hδp hδ2 hvp hv2 hsign
  have hrot_M : |2 * Real.pi * L.translationNumber - M.θ₀| ≤ M.b := by
    have h := translationNumber_sub_const_le L (c := M.θ₀ / (2 * Real.pi)) (b := M.b / (2 * Real.pi))
      (div_nonneg M.hb_nonneg Real.two_pi_pos.le) fun x => by
        rw [show L x - x - M.θ₀ / (2 * Real.pi) =
            (M.theta M.fixedGraph (2 * Real.pi * x) - (2 * Real.pi * x) - M.θ₀) / (2 * Real.pi) by
          simp only [L, wedgeLift, liftOfTwoPi_apply]; field_simp [Real.two_pi_pos.ne']; rfl]
        rw [abs_div, abs_of_pos Real.two_pi_pos]
        refine div_le_div_of_nonneg_right ?_ Real.two_pi_pos.le
        have hfx : M.theta M.fixedGraph (2 * Real.pi * x) - 2 * Real.pi * x - M.θ₀ =
            M.f₁ (2 * Real.pi * x, M.fixedGraph (2 * Real.pi * x)) := by unfold BoxMap.theta; ring
        change |M.theta M.fixedGraph (2 * Real.pi * x) - 2 * Real.pi * x - M.θ₀| ≤ M.b
        rw [hfx]
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
          M.hf₁_bd 0 (by omega) (2 * Real.pi * x, M.fixedGraph (2 * Real.pi * x)) (M.fixedGraph_mem.2.1 _)
    have hmul := mul_le_mul_of_nonneg_left h Real.two_pi_pos.le
    have hL1 : 2 * Real.pi * |L.translationNumber - M.θ₀ / (2 * Real.pi)| =
        |2 * Real.pi * L.translationNumber - M.θ₀| := by
      have h2pi := Real.two_pi_pos
      calc 2 * Real.pi * |L.translationNumber - M.θ₀ / (2 * Real.pi)|
          = |2 * Real.pi| * |L.translationNumber - M.θ₀ / (2 * Real.pi)| := by rw [abs_of_pos h2pi]
        _ = |2 * Real.pi * (L.translationNumber - M.θ₀ / (2 * Real.pi))| := (abs_mul _ _).symm
        _ = |2 * Real.pi * L.translationNumber - M.θ₀| := by congr 1; field_simp [h2pi.ne']
    have hR1 : 2 * Real.pi * (M.b / (2 * Real.pi)) = M.b := mul_div_cancel₀ _ Real.two_pi_pos.ne'
    linarith
  have hMθ : M.θ₀ = angNearOne (lyap.nf.A ((wb.sStar p, wb.ZStar p), (p.1, p.2))) := wbf.box_θ₀ p hδp hδ2 hvp hv2 hsign
  have hMb : M.b = (|cf.cubic| / 800) * p.2 ^ 2 * wb.sStar p := by
    rw [wbf.box_b, wb.hν_def]; ring
  rw [hMθ, hMb] at hrot_M
  have htri : |2 * Real.pi * L.translationNumber - Complex.arg (upper ret.K branch rate (scaledPar crit 0 p.2)) +
      p.2 * wb.sStar p / (6 * Real.sqrt cf.a)| ≤
      |2 * Real.pi * L.translationNumber - angNearOne (lyap.nf.A ((wb.sStar p, wb.ZStar p), (p.1, p.2)))| +
      |angNearOne (lyap.nf.A ((wb.sStar p, wb.ZStar p), (p.1, p.2))) -
        Complex.arg (upper ret.K branch rate (scaledPar crit 0 p.2)) -
        p.2 * (-1 / (6 * Real.sqrt cf.a)) * wb.sStar p| := by
    have heq : 2 * Real.pi * L.translationNumber - Complex.arg (upper ret.K branch rate (scaledPar crit 0 p.2)) +
        p.2 * wb.sStar p / (6 * Real.sqrt cf.a) =
        (2 * Real.pi * L.translationNumber - angNearOne (lyap.nf.A ((wb.sStar p, wb.ZStar p), (p.1, p.2)))) +
        (angNearOne (lyap.nf.A ((wb.sStar p, wb.ZStar p), (p.1, p.2))) -
          Complex.arg (upper ret.K branch rate (scaledPar crit 0 p.2)) -
          p.2 * (-1 / (6 * Real.sqrt cf.a)) * wb.sStar p) := by ring
    rw [heq]; exact abs_add_le _ _
  refine le_trans htri ?_
  calc |2 * Real.pi * L.translationNumber - angNearOne (lyap.nf.A ((wb.sStar p, wb.ZStar p), (p.1, p.2)))| +
        |angNearOne (lyap.nf.A ((wb.sStar p, wb.ZStar p), (p.1, p.2))) -
          Complex.arg (upper ret.K branch rate (scaledPar crit 0 p.2)) -
          p.2 * (-1 / (6 * Real.sqrt cf.a)) * wb.sStar p|
      ≤ (|cf.cubic| / 800) * p.2 ^ 2 * wb.sStar p +
          C_tw0 * p.2 * (‖((wb.sStar p, wb.ZStar p), p.1)‖ * p.2 + wb.sStar p ^ 2) := add_le_add hrot_M htw
    _ ≤ (|cf.cubic| / 800) * p.2 ^ 2 * wb.sStar p +
          C_tw0 * p.2 * (C_y * wb.sStar p * p.2 + wb.sStar p ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hy_le hδp.le) le_rfl) (mul_nonneg hC_tw0.le hδp.le))
    _ ≤ (|cf.cubic| / 800) * p.2 * wb.sStar p * (wb.sStar p + p.2) +
          C_tw0 * max C_y 1 * p.2 * wb.sStar p * (wb.sStar p + p.2) := by
        refine add_le_add ?_ ?_
        · have : 0 ≤ (|cf.cubic| / 800) * p.2 * wb.sStar p ^ 2 := by positivity
          linarith
        · have h1 : C_y * wb.sStar p * p.2 + wb.sStar p ^ 2 ≤ max C_y 1 * wb.sStar p * (wb.sStar p + p.2) := by
            have ha1 := mul_le_mul_of_nonneg_right (le_max_left C_y 1) (mul_nonneg hs_pos.le hδp.le)
            have ha2 := mul_le_mul_of_nonneg_right (le_max_right C_y 1) (sq_nonneg (wb.sStar p))
            linarith
          have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC_tw0.le hδp.le)
          linarith
    _ = C_tw * p.2 * wb.sStar p * (wb.sStar p + p.2) := by dsimp only [C_tw]; ring

private lemma wedge_exists_periodic_and_dense {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wb : WedgeBase lyap} {lb : LocalNFBounds lyap.nf}
    (ha : 0 < cf.a) (hL : cf.cubic ≠ 0) (sb : LocalSectBounds lyap.nf) (wbf : WedgeBoxFamily wb lb)
    {c₃ δ₃ C_tw : ℝ} (hc₃ : 0 < c₃) (hδ₃ : 0 < δ₃) (hC_tw : 0 < C_tw)
    (hc₃_le : c₃ ≤ wbf.c₂) (hδ₃_le : δ₃ ≤ wbf.δ₂)
    (htw : ∀ (p : CPar) (hδp : 0 < p.2) (hδl : p.2 ≤ δ₃) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ c₃)
      (hsign : cf.rho * cf.cubic * p.1 < 0) (hδ2 : p.2 ≤ wbf.δ₂) (hv2 : |p.1| ≤ wbf.c₂),
      |2 * Real.pi * (wedgeLift wbf p hδp hδ2 hvp hv2 hsign).translationNumber -
        Complex.arg (upper ret.K branch rate (scaledPar crit 0 p.2)) +
        p.2 * wb.sStar p / (6 * Real.sqrt cf.a)| ≤
        C_tw * p.2 * wb.sStar p * (wb.sStar p + p.2)) :
    let c₀ := min c₃ (min sb.r_s (min ((sb.r_s / 2) ^ 2 / wb.cHi)
      (1 / (24 * Real.sqrt cf.a * C_tw * wb.cHi))))
    let δ₀ := min δ₃ (min sb.r_s (1 / (24 * Real.sqrt cf.a * C_tw)))
    0 < c₀ ∧ 0 < δ₀ ∧
    (∀ (δ η : ℝ) (hδp : 0 < δ) (hδl : δ ≤ δ₀) (hηp : 0 < η) (hηl : η ≤ c₀),
      ∃ (v : ℝ) (hvp : 0 < |v|) (hvl : |v| ≤ η) (hsign : cf.rho * cf.cubic * v < 0),
        ∃ n : ℕ, 0 < n ∧ ∃ θ : ℝ,
          let M := wbf.box (v, δ) hδp (le_trans hδl (le_trans (min_le_left _ _) hδ₃_le))
            hvp (le_trans hvl (le_trans hηl (le_trans (min_le_left _ _) hc₃_le))) hsign
          (step ret.K (scaledPar crit v δ))^[n] (chartMapOf lyap wb (v, δ) (θ, M.fixedGraph θ)) =
            chartMapOf lyap wb (v, δ) (θ, M.fixedGraph θ)) ∧
    (∀ (δ η : ℝ) (hδp : 0 < δ) (hδl : δ ≤ δ₀) (hηp : 0 < η) (hηl : η ≤ c₀),
      ∃ (v : ℝ) (hvp : 0 < |v|) (hvl : |v| ≤ η) (hsign : cf.rho * cf.cubic * v < 0),
        let M := wbf.box (v, δ) hδp (le_trans hδl (le_trans (min_le_left _ _) hδ₃_le))
          hvp (le_trans hvl (le_trans hηl (le_trans (min_le_left _ _) hc₃_le))) hsign
        ∀ θ₀ θ₁ ε_s : ℝ, 0 < ε_s → ∃ n : ℕ,
          dist ((step ret.K (scaledPar crit v δ))^[n] (chartMapOf lyap wb (v, δ) (θ₀, M.fixedGraph θ₀)))
            (chartMapOf lyap wb (v, δ) (θ₁, M.fixedGraph θ₁)) < ε_s) := by
  intro c₀ δ₀
  have hsqa : 0 < Real.sqrt cf.a := Real.sqrt_pos.mpr ha
  have hc₀ : 0 < c₀ := by have := sb.hr_s; have := wb.hcHi; positivity
  have hδ₀ : 0 < δ₀ := by have := sb.hr_s; positivity
  have hcore : ∀ (δ η : ℝ) (hδp : 0 < δ) (hδl : δ ≤ δ₀) (hηp : 0 < η) (hηl : η ≤ c₀),
      let sgn : ℝ := if 0 < cf.rho * cf.cubic then -1 else 1
      let t₁ : ℝ := η
      let t₂ : ℝ := min (t₁ / 2) (wb.cLo * t₁ / (5 * wb.cHi))
      ∃ (φ : ℝ → ℝ),
        0 < t₂ ∧ t₂ < t₁ ∧ ContinuousOn φ (Icc t₂ t₁) ∧ φ t₁ < φ t₂ ∧
        (∀ t ∈ Icc t₂ t₁,
          ∃ (hvp : 0 < |sgn * t|) (hvl : |sgn * t| ≤ η) (hsign : cf.rho * cf.cubic * (sgn * t) < 0),
            φ t = (wedgeLift wbf (sgn * t, δ) hδp (le_trans hδl (le_trans (min_le_left _ _) hδ₃_le))
              hvp (le_trans hvl (le_trans hηl (le_trans (min_le_left _ _) hc₃_le))) hsign).translationNumber) := by
    intro δ η hδp hδl hηp hηl sgn t₁ t₂
    have hδ3 : δ ≤ δ₃ := le_trans hδl (min_le_left _ _)
    have hδ2 : δ ≤ wbf.δ₂ := le_trans hδ3 hδ₃_le
    have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hrc_ne : cf.rho * cf.cubic ≠ 0 := mul_ne_zero hyp.simple.2 hL
    have hsgn_neg : ∀ t : ℝ, 0 < t → cf.rho * cf.cubic * (sgn * t) < 0 := fun t ht => by
      dsimp only [sgn]; split_ifs with hpos
      · nlinarith
      · have hneg : cf.rho * cf.cubic < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hrc_ne
        nlinarith
    have ht₂_pos : 0 < t₂ := by have := wb.hcLo; have := wb.hcHi; positivity
    have ht₂_lt : t₂ < t₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hηp)
    let φ : ℝ → ℝ := fun t =>
      if h : 0 < t ∧ t ≤ c₃ then
        (wedgeLift wbf (sgn * t, δ) hδp hδ2
          (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos h.1]; exact h.1)
          (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos h.1]; exact le_trans h.2 hc₃_le)
          (hsgn_neg t h.1)).translationNumber
      else 0
    have hφ_cont : ContinuousOn φ (Icc t₂ t₁) := by
      rw [Metric.continuousOn_iff]
      intro t₀ ht₀ ε hε
      have ht0_p : 0 < t₀ := lt_of_lt_of_le ht₂_pos ht₀.1
      have ht0_c3 : t₀ ≤ c₃ := le_trans ht₀.2 (le_trans hηl (min_le_left _ _))
      have hv0p : 0 < |sgn * t₀| := by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos ht0_p]; exact ht0_p
      have hv0l : |sgn * t₀| ≤ wbf.c₂ := by
        rw [abs_mul, hsgn_abs, one_mul, abs_of_pos ht0_p]; exact le_trans ht0_c3 hc₃_le
      obtain ⟨ρ, hρ, hbd⟩ := wedge_rot_continuous wbf hδp hδ2 hv0p hv0l (hsgn_neg t₀ ht0_p) hε
      refine ⟨ρ, hρ, fun t ht hdist => ?_⟩
      have htp : 0 < t := lt_of_lt_of_le ht₂_pos ht.1
      have ht_c3 : t ≤ c₃ := le_trans ht.2 (le_trans hηl (min_le_left _ _))
      have hvp : 0 < |sgn * t| := by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos htp]; exact htp
      have hvl : |sgn * t| ≤ wbf.c₂ := by
        rw [abs_mul, hsgn_abs, one_mul, abs_of_pos htp]; exact le_trans ht_c3 hc₃_le
      have hclose : |sgn * t - sgn * t₀| < ρ := by
        rw [← mul_sub, abs_mul, hsgn_abs, one_mul]; simpa [Real.dist_eq] using hdist
      rw [Real.dist_eq]
      dsimp only [φ]
      rw [dif_pos ⟨htp, ht_c3⟩, dif_pos ⟨ht0_p, ht0_c3⟩]
      exact hbd (sgn * t) hvp hvl (hsgn_neg t htp) hclose
    have hbd_tw : ∀ t ∈ Icc t₂ t₁,
        C_tw * (wb.sStar (sgn * t, δ) + δ) ≤ 1 / (12 * Real.sqrt cf.a) := fun t ht => by
      have htp : 0 < t := lt_of_lt_of_le ht₂_pos ht.1
      have ht_c0 : t ≤ c₀ := le_trans ht.2 hηl
      have hv1 : |sgn * t| ≤ wb.c₁ :=
        le_trans (wbf.ok (sgn * t, δ) hδp hδ2
          (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos htp]; exact htp)
          (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos htp]; exact le_trans ht_c0 (le_trans (min_le_left _ _) hc₃_le))
          (hsgn_neg t htp)).hv_le (min_le_left _ _)
      have hδ1 : |δ| ≤ wb.δ₁ := by
        rw [abs_of_pos hδp]
        exact le_trans (wbf.ok (sgn * t, δ) hδp hδ2
          (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos htp]; exact htp)
          (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos htp]; exact le_trans ht_c0 (le_trans (min_le_left _ _) hc₃_le))
          (hsgn_neg t htp)).hδ_le (min_le_left _ _)
      have hs_hi := wb.hs_hi (sgn * t, δ) hv1 hδ1 (hsgn_neg t htp)
      rw [abs_mul, hsgn_abs, one_mul, abs_of_pos htp] at hs_hi
      have h1 : t ≤ 1 / (24 * Real.sqrt cf.a * C_tw * wb.cHi) :=
        le_trans ht_c0 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have h2 : δ ≤ 1 / (24 * Real.sqrt cf.a * C_tw) :=
        le_trans hδl (le_trans (min_le_right _ _) (min_le_right _ _))
      have hs_le' : C_tw * wb.sStar (sgn * t, δ) ≤ 1 / (24 * Real.sqrt cf.a) := by
        have ht' : t * (24 * Real.sqrt cf.a * C_tw * wb.cHi) ≤ 1 :=
          (le_div_iff₀ (by have := wb.hcHi; positivity)).mp h1
        rw [le_div_iff₀ (by positivity : 0 < 24 * Real.sqrt cf.a)]
        have : C_tw * wb.sStar (sgn * t, δ) * (24 * Real.sqrt cf.a) ≤
            t * (24 * Real.sqrt cf.a * C_tw * wb.cHi) := by
          have := mul_le_mul_of_nonneg_left hs_hi (by positivity : 0 ≤ 24 * Real.sqrt cf.a * C_tw)
          linarith
        linarith
      have hδ_le' : C_tw * δ ≤ 1 / (24 * Real.sqrt cf.a) := by
        have hd' : δ * (24 * Real.sqrt cf.a * C_tw) ≤ 1 := (le_div_iff₀ (by positivity)).mp h2
        rw [le_div_iff₀ (by positivity : 0 < 24 * Real.sqrt cf.a)]
        calc C_tw * δ * (24 * Real.sqrt cf.a) = δ * (24 * Real.sqrt cf.a * C_tw) := by ring
          _ ≤ 1 := hd'
      calc C_tw * (wb.sStar (sgn * t, δ) + δ)
          = C_tw * wb.sStar (sgn * t, δ) + C_tw * δ := mul_add _ _ _
        _ ≤ 1 / (24 * Real.sqrt cf.a) + 1 / (24 * Real.sqrt cf.a) := add_le_add hs_le' hδ_le'
        _ = 1 / (12 * Real.sqrt cf.a) := by ring
    have hlt_φ : φ t₁ < φ t₂ := by
      have ht1_m : t₁ ∈ Icc t₂ t₁ := ⟨ht₂_lt.le, le_rfl⟩
      have ht2_m : t₂ ∈ Icc t₂ t₁ := ⟨le_rfl, ht₂_lt.le⟩
      have ht1_c3 : t₁ ≤ c₃ := le_trans hηl (min_le_left _ _)
      have ht2_c3 : t₂ ≤ c₃ := le_trans ht₂_lt.le ht1_c3
      have htw1 := htw (sgn * t₁, δ) hδp hδ3
        (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hηp]; exact hηp)
        (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hηp]; exact ht1_c3)
        (hsgn_neg t₁ hηp) hδ2
        (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hηp]; exact le_trans ht1_c3 hc₃_le)
      have htw2 := htw (sgn * t₂, δ) hδp hδ3
        (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos ht₂_pos]; exact ht₂_pos)
        (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos ht₂_pos]; exact ht2_c3)
        (hsgn_neg t₂ ht₂_pos) hδ2
        (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos ht₂_pos]; exact le_trans ht2_c3 hc₃_le)
      have hs1_pos : 0 < wb.sStar (sgn * t₁, δ) :=
        (wbf.ok (sgn * t₁, δ) hδp hδ2
          (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hηp]; exact hηp)
          (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hηp]; exact le_trans ht1_c3 hc₃_le)
          (hsgn_neg t₁ hηp)).hs_pos
      have hs2_pos : 0 < wb.sStar (sgn * t₂, δ) :=
        (wbf.ok (sgn * t₂, δ) hδp hδ2
          (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos ht₂_pos]; exact ht₂_pos)
          (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos ht₂_pos]; exact le_trans ht2_c3 hc₃_le)
          (hsgn_neg t₂ ht₂_pos)).hs_pos
      have hup1 : 2 * Real.pi * φ t₁ - Complex.arg (upper ret.K branch rate (scaledPar crit 0 δ)) ≤
          -δ * wb.sStar (sgn * t₁, δ) / (12 * Real.sqrt cf.a) := by
        have h := (abs_le.mp htw1).2
        have hsm := mul_le_mul_of_nonneg_right (hbd_tw t₁ ht1_m) (mul_nonneg hδp.le hs1_pos.le)
        dsimp only [φ]; rw [dif_pos ⟨hηp, ht1_c3⟩]
        have : C_tw * δ * wb.sStar (sgn * t₁, δ) * (wb.sStar (sgn * t₁, δ) + δ) =
            C_tw * (wb.sStar (sgn * t₁, δ) + δ) * (δ * wb.sStar (sgn * t₁, δ)) := by ring
        rw [this] at h
        have : δ * wb.sStar (sgn * t₁, δ) / (6 * Real.sqrt cf.a) -
            1 / (12 * Real.sqrt cf.a) * (δ * wb.sStar (sgn * t₁, δ)) =
            δ * wb.sStar (sgn * t₁, δ) / (12 * Real.sqrt cf.a) := by ring
        have hneg_eq : -δ * wb.sStar (sgn * t₁, δ) / (12 * Real.sqrt cf.a) =
            -(δ * wb.sStar (sgn * t₁, δ) / (12 * Real.sqrt cf.a)) := by ring
        rw [hneg_eq]; linarith
      have hlo2 : -δ * wb.sStar (sgn * t₂, δ) / (4 * Real.sqrt cf.a) ≤
          2 * Real.pi * φ t₂ - Complex.arg (upper ret.K branch rate (scaledPar crit 0 δ)) := by
        have h := (abs_le.mp htw2).1
        have hsm := mul_le_mul_of_nonneg_right (hbd_tw t₂ ht2_m) (mul_nonneg hδp.le hs2_pos.le)
        dsimp only [φ]; rw [dif_pos ⟨ht₂_pos, ht2_c3⟩]
        have : C_tw * δ * wb.sStar (sgn * t₂, δ) * (wb.sStar (sgn * t₂, δ) + δ) =
            C_tw * (wb.sStar (sgn * t₂, δ) + δ) * (δ * wb.sStar (sgn * t₂, δ)) := by ring
        rw [this] at h
        have : δ * wb.sStar (sgn * t₂, δ) / (6 * Real.sqrt cf.a) +
            1 / (12 * Real.sqrt cf.a) * (δ * wb.sStar (sgn * t₂, δ)) =
            δ * wb.sStar (sgn * t₂, δ) / (4 * Real.sqrt cf.a) := by ring
        have hneg_eq : -δ * wb.sStar (sgn * t₂, δ) / (4 * Real.sqrt cf.a) =
            -(δ * wb.sStar (sgn * t₂, δ) / (4 * Real.sqrt cf.a)) := by ring
        rw [hneg_eq]; linarith
      have hs_gap : 3 * wb.sStar (sgn * t₂, δ) < wb.sStar (sgn * t₁, δ) := by
        have h1_lo := wb.hs_lo (sgn * t₁, δ)
          (le_trans (wbf.ok (sgn * t₁, δ) hδp hδ2
            (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hηp]; exact hηp)
            (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hηp]; exact le_trans ht1_c3 hc₃_le)
            (hsgn_neg t₁ hηp)).hv_le (min_le_left _ _))
          (by rw [abs_of_pos hδp]; exact le_trans (wbf.ok (sgn * t₁, δ) hδp hδ2
            (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hηp]; exact hηp)
            (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hηp]; exact le_trans ht1_c3 hc₃_le)
            (hsgn_neg t₁ hηp)).hδ_le (min_le_left _ _))
          (hsgn_neg t₁ hηp)
        have h2_hi := wb.hs_hi (sgn * t₂, δ)
          (le_trans (wbf.ok (sgn * t₂, δ) hδp hδ2
            (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos ht₂_pos]; exact ht₂_pos)
            (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos ht₂_pos]; exact le_trans ht2_c3 hc₃_le)
            (hsgn_neg t₂ ht₂_pos)).hv_le (min_le_left _ _))
          (by rw [abs_of_pos hδp]; exact le_trans (wbf.ok (sgn * t₂, δ) hδp hδ2
            (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos ht₂_pos]; exact ht₂_pos)
            (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos ht₂_pos]; exact le_trans ht2_c3 hc₃_le)
            (hsgn_neg t₂ ht₂_pos)).hδ_le (min_le_left _ _))
          (hsgn_neg t₂ ht₂_pos)
        rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hηp] at h1_lo
        rw [abs_mul, hsgn_abs, one_mul, abs_of_pos ht₂_pos] at h2_hi
        have ht2_le : t₂ * (5 * wb.cHi) ≤ wb.cLo * t₁ :=
          (le_div_iff₀ (by have := wb.hcHi; positivity)).mp (min_le_right _ _)
        have hpos_lo : 0 < wb.cLo * t₁ := mul_pos wb.hcLo hηp
        nlinarith
      have hmul : δ * wb.sStar (sgn * t₁, δ) / (12 * Real.sqrt cf.a) >
          δ * wb.sStar (sgn * t₂, δ) / (4 * Real.sqrt cf.a) := by
        have hdiff : δ * (wb.sStar (sgn * t₁, δ) - 3 * wb.sStar (sgn * t₂, δ)) > 0 :=
          mul_pos hδp (sub_pos.mpr hs_gap)
        have hdiv : 0 < δ * (wb.sStar (sgn * t₁, δ) - 3 * wb.sStar (sgn * t₂, δ)) / (12 * Real.sqrt cf.a) :=
          div_pos hdiff (by positivity)
        have heq_sub : δ * wb.sStar (sgn * t₁, δ) / (12 * Real.sqrt cf.a) -
            δ * wb.sStar (sgn * t₂, δ) / (4 * Real.sqrt cf.a) =
            δ * (wb.sStar (sgn * t₁, δ) - 3 * wb.sStar (sgn * t₂, δ)) / (12 * Real.sqrt cf.a) := by ring
        linarith
      have h2pi_lt : 2 * Real.pi * φ t₁ < 2 * Real.pi * φ t₂ := by
        have hn1 : -δ * wb.sStar (sgn * t₁, δ) / (12 * Real.sqrt cf.a) =
            -(δ * wb.sStar (sgn * t₁, δ) / (12 * Real.sqrt cf.a)) := by ring
        have hn2 : -δ * wb.sStar (sgn * t₂, δ) / (4 * Real.sqrt cf.a) =
            -(δ * wb.sStar (sgn * t₂, δ) / (4 * Real.sqrt cf.a)) := by ring
        linarith
      exact (mul_lt_mul_iff_right₀ Real.two_pi_pos).mp h2pi_lt
    refine ⟨φ, ht₂_pos, ht₂_lt, hφ_cont, hlt_φ, fun t ht => ?_⟩
    have htp : 0 < t := lt_of_lt_of_le ht₂_pos ht.1
    have ht_c3 : t ≤ c₃ := le_trans ht.2 (le_trans hηl (min_le_left _ _))
    refine ⟨by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos htp]; exact htp,
            by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos htp]; exact ht.2,
            hsgn_neg t htp, ?_⟩
    dsimp only [φ]; rw [dif_pos ⟨htp, ht_c3⟩]
  have hper_iter : ∀ (δ : ℝ) (hδp : 0 < δ) (hδl : δ ≤ δ₀) (v : ℝ)
      (hvp : 0 < |v|) (hvl : |v| ≤ c₀) (hsign : cf.rho * cf.cubic * v < 0),
      let hδ2 := le_trans hδl (le_trans (min_le_left _ _) hδ₃_le)
      let hv2 := le_trans hvl (le_trans (min_le_left _ _) hc₃_le)
      let M := wbf.box (v, δ) hδp hδ2 hvp hv2 hsign
      let γ : ℝ → Sect := fun θ => chartMapOf lyap wb (v, δ) (θ, M.fixedGraph θ)
      let Θ : ℝ → ℝ := M.theta M.fixedGraph
      ContDiff ℝ 2 γ ∧
      (∀ θ (k : ℤ), γ (θ + (k : ℝ) * (2 * Real.pi)) = γ θ) ∧
      (∀ (n : ℕ) (θ : ℝ), (step ret.K (scaledPar crit v δ))^[n] (γ θ) = γ (Θ^[n] θ)) := by
    intro δ hδp hδl v hvp hvl hsign hδ2 hv2 M γ Θ
    have hgp := wedge_gamma_props sb wbf (p := (v, δ)) hδp
      (le_trans hδl (le_min (le_trans (min_le_left _ _) hδ₃_le) (le_trans (min_le_right _ _) (min_le_left _ _))))
      hvp
      (le_trans hvl (le_min (le_trans (min_le_left _ _) hc₃_le)
        (le_min (le_trans (min_le_right _ _) (min_le_left _ _))
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))
      hsign
    have hper_z : ∀ θ (k : ℤ), γ (θ + (k : ℝ) * (2 * Real.pi)) = γ θ := fun θ k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have : θ + ((↑n + 1 : ℤ) : ℝ) * (2 * Real.pi) = (θ + ((↑n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
          push_cast; ring
        rw [this]; exact (hgp.2.1 _).trans ih
      | pred n ih =>
        have h1 := hgp.2.1 (θ + ((-↑n - 1 : ℤ) : ℝ) * (2 * Real.pi))
        have : (θ + ((-↑n - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = θ + ((-↑n : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        rw [this] at h1; exact h1.symm.trans ih
    have hiter : ∀ (n : ℕ) (θ : ℝ), (step ret.K (scaledPar crit v δ))^[n] (γ θ) = γ (Θ^[n] θ) := by
      intro n; induction n with
      | zero => intro θ; rfl
      | succ k ih =>
        intro θ; rw [Function.iterate_succ_apply, hgp.2.2.2.2.1 θ, ih (Θ θ), ← Function.iterate_succ_apply]
    exact ⟨hgp.1, hper_z, hiter⟩
  refine ⟨hc₀, hδ₀, ?_, ?_⟩
  · intro δ η hδp hδl hηp hηl
    obtain ⟨φ, ht₂_pos, ht₂_lt, hφ_cont, hlt_φ, hφ_eq⟩ := hcore δ η hδp hδl hηp hηl
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_φ
    have hmem : (q : ℝ) ∈ φ '' Icc (min (η / 2) (wb.cLo * η / (5 * wb.cHi))) η :=
      intermediate_value_Icc' ht₂_lt.le hφ_cont ⟨hq1.le, hq2.le⟩
    obtain ⟨t, ht, hφt⟩ := hmem
    have ⟨hvp, hvl, hsign, heq_τ⟩ := hφ_eq t ht
    let sgn : ℝ := if 0 < cf.rho * cf.cubic then -1 else 1
    let v : ℝ := sgn * t
    have hδ2 : δ ≤ wbf.δ₂ := le_trans hδl (le_trans (min_le_left _ _) hδ₃_le)
    have hv2 : |v| ≤ wbf.c₂ := le_trans hvl (le_trans hηl (le_trans (min_le_left _ _) hc₃_le))
    let L := wedgeLift wbf (v, δ) hδp hδ2 hvp hv2 hsign
    have hτ : L.translationNumber = (q.num : ℝ) / (q.den : ℝ) := by
      have : L.translationNumber = (q : ℝ) := by rw [← heq_τ, hφt]
      simpa [Rat.cast_def] using this
    obtain ⟨x, hx⟩ := exists_periodic_of_rat L
      (wedgeLift_contDiff wbf (v, δ) hδp hδ2 hvp hv2 hsign).continuous q.pos hτ
    have hiter_θ : ((wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).theta
        (wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).fixedGraph)^[q.den] (2 * Real.pi * x) =
        2 * Real.pi * x + (q.num : ℝ) * (2 * Real.pi) := by
      let M := wbf.box (v, δ) hδp hδ2 hvp hv2 hsign
      have hL : (L ^ q.den) x = (M.theta M.fixedGraph)^[q.den] (2 * Real.pi * x) / (2 * Real.pi) :=
        liftOfTwoPi_iterate (M.theta M.fixedGraph)
          (monotone_of_deriv_nonneg (M.theta_fixedGraph_contDiff.1.differentiable (by norm_num))
            (fun θ => by linarith [M.theta_fixedGraph_contDiff.2 θ, M.b_lt_inv200]))
          (M.theta_add_two_pi M.fixedGraph_mem.1) q.den x
      rw [hx] at hL
      have := (eq_div_iff Real.two_pi_pos.ne').mp hL
      linarith
    have ⟨_, hper_z, hiter⟩ := hper_iter δ hδp hδl v hvp (le_trans hvl hηl) hsign
    refine ⟨v, hvp, hvl, hsign, q.den, q.pos, 2 * Real.pi * x, ?_⟩
    dsimp only
    rw [show (step ret.K (scaledPar crit v δ))^[q.den]
          (chartMapOf lyap wb (v, δ) (2 * Real.pi * x,
            (wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).fixedGraph (2 * Real.pi * x))) =
        chartMapOf lyap wb (v, δ)
          (((wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).theta
              (wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).fixedGraph)^[q.den] (2 * Real.pi * x),
           (wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).fixedGraph
             (((wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).theta
               (wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).fixedGraph)^[q.den] (2 * Real.pi * x))) from
        hiter q.den (2 * Real.pi * x)]
    rw [hiter_θ]
    exact hper_z (2 * Real.pi * x) q.num
  · intro δ η hδp hδl hηp hηl
    obtain ⟨φ, ht₂_pos, ht₂_lt, hφ_cont, hlt_φ, hφ_eq⟩ := hcore δ η hδp hδl hηp hηl
    obtain ⟨α, hirr, hα1, hα2⟩ := exists_irrational_btwn hlt_φ
    have hmem : α ∈ φ '' Icc (min (η / 2) (wb.cLo * η / (5 * wb.cHi))) η :=
      intermediate_value_Icc' ht₂_lt.le hφ_cont ⟨hα1.le, hα2.le⟩
    obtain ⟨t, ht, hφt⟩ := hmem
    have ⟨hvp, hvl, hsign, heq_τ⟩ := hφ_eq t ht
    let sgn : ℝ := if 0 < cf.rho * cf.cubic then -1 else 1
    let v : ℝ := sgn * t
    have hδ2 : δ ≤ wbf.δ₂ := le_trans hδl (le_trans (min_le_left _ _) hδ₃_le)
    have hv2 : |v| ≤ wbf.c₂ := le_trans hvl (le_trans hηl (le_trans (min_le_left _ _) hc₃_le))
    let L := wedgeLift wbf (v, δ) hδp hδ2 hvp hv2 hsign
    have hτ : Irrational L.translationNumber := by
      have : L.translationNumber = α := by rw [← heq_τ, hφt]
      rwa [this]
    have hdense := denjoy_dense L (wedgeLift_contDiff wbf (v, δ) hδp hδ2 hvp hv2 hsign)
      (fun x => by linarith [wedgeLift_deriv_ge wbf (v, δ) hδp hδ2 hvp hv2 hsign x]) hτ
    have ⟨hγ_cd, hper_z, hiter⟩ := hper_iter δ hδp hδl v hvp (le_trans hvl hηl) hsign
    refine ⟨v, hvp, hvl, hsign, fun θ₀ θ₁ ε_s hε_s => ?_⟩
    obtain ⟨σ, hσ, hcont⟩ := Metric.continuousAt_iff.mp hγ_cd.continuous.continuousAt ε_s hε_s
    obtain ⟨n, k, hnk⟩ := hdense (θ₀ / (2 * Real.pi)) (θ₁ / (2 * Real.pi)) (σ / (2 * Real.pi))
      (div_pos hσ Real.two_pi_pos)
    refine ⟨n, ?_⟩
    have hL : (L ^ n) (θ₀ / (2 * Real.pi)) =
        ((wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).theta
          (wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).fixedGraph)^[n] (2 * Real.pi * (θ₀ / (2 * Real.pi))) /
          (2 * Real.pi) := by
      let M := wbf.box (v, δ) hδp hδ2 hvp hv2 hsign
      exact liftOfTwoPi_iterate (M.theta M.fixedGraph)
        (monotone_of_deriv_nonneg (M.theta_fixedGraph_contDiff.1.differentiable (by norm_num))
          (fun θ => by linarith [M.theta_fixedGraph_contDiff.2 θ, M.b_lt_inv200]))
        (M.theta_add_two_pi M.fixedGraph_mem.1) n (θ₀ / (2 * Real.pi))
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at hL
    rw [hL] at hnk
    have hθ_close : dist (((wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).theta
        (wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).fixedGraph)^[n] θ₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi)) θ₁ < σ := by
      rw [Real.dist_eq]
      have hmul := mul_lt_mul_of_pos_left hnk Real.two_pi_pos
      have h2pi := Real.two_pi_pos
      calc |((wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).theta
              (wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).fixedGraph)^[n] θ₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi) - θ₁|
          = 2 * Real.pi * |((wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).theta
              (wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).fixedGraph)^[n] θ₀ / (2 * Real.pi) - (k : ℝ) -
              θ₁ / (2 * Real.pi)| := by
              rw [show 2 * Real.pi * |((wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).theta
                    (wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).fixedGraph)^[n] θ₀ / (2 * Real.pi) - (k : ℝ) -
                    θ₁ / (2 * Real.pi)| =
                  |2 * Real.pi| * |((wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).theta
                    (wbf.box (v, δ) hδp hδ2 hvp hv2 hsign).fixedGraph)^[n] θ₀ / (2 * Real.pi) - (k : ℝ) -
                    θ₁ / (2 * Real.pi)| by rw [abs_of_pos h2pi], ← abs_mul]
              congr 1; push_cast; field_simp [h2pi.ne']; ring
        _ < 2 * Real.pi * (σ / (2 * Real.pi)) := hmul
        _ = σ := mul_div_cancel₀ _ h2pi.ne'
    rw [hiter n θ₀, ← hper_z _ (-k)]
    exact hcont hθ_close

/-! ### Section 6: Public `WedgeCircleData` and `SimpleII.wedgeCircles` -/

/-- Bifurcating `C²` invariant circles on the section throughout the nondegenerate
wedge (`a > 0`, `L ≠ 0`), together with normal hyperbolicity, shrinking, twist
expansion (6.10), and nearby periodic and Denjoy-dense orbits. -/
structure WedgeCircleData {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (lyap : LyapunovData hyp ret red hc) where
  wb : WedgeBase lyap
  δ₀ : ℝ
  c₀ : ℝ
  C_sh : ℝ
  C_tw : ℝ
  r_s : ℝ
  hδ₀ : 0 < δ₀
  hc₀ : 0 < c₀
  hC_sh : 0 < C_sh
  hC_tw : 0 < C_tw
  hr_s : 0 < r_s
  box : ∀ (p : CPar), 0 < p.2 → p.2 ≤ δ₀ → 0 < |p.1| → |p.1| ≤ c₀ →
    cf.rho * cf.cubic * p.1 < 0 → BoxMap
  chartMap : CPar → ℝ × Normal → Sect
  chartMap_eq : ∀ (p : CPar) (θ : ℝ) (u : Normal),
    chartMap p (θ, u) = lyap.nf.toSect
      ((((Real.sqrt (wb.sStar p + p.2 ^ 2 * wb.sStar p ^ 2 * (wb.M0 p (squash2D u)).1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ)),
        wb.ZStar p + p.2 ^ 2 * wb.sStar p ^ 2 * (wb.M0 p (squash2D u)).2), p)
  γ : CPar → ℝ → Sect
  Θ : CPar → ℝ → ℝ
  rot : CPar → ℝ
  toSect_inj : ∀ p : CPar, 0 < p.2 → ‖p‖ ≤ r_s → ∀ u₁ u₂ : CState, ‖u₁‖ ≤ r_s → ‖u₂‖ ≤ r_s →
    lyap.nf.toSect (u₁, p) = lyap.nf.toSect (u₂, p) → u₁ = u₂
  γ_eq_chart : ∀ (p : CPar) (hδp : 0 < p.2) (hδl : p.2 ≤ δ₀) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ c₀)
    (hsign : cf.rho * cf.cubic * p.1 < 0) (θ : ℝ),
    γ p θ = chartMap p (θ, (box p hδp hδl hvp hvl hsign).fixedGraph θ)
  Θ_eq_box : ∀ (p : CPar) (hδp : 0 < p.2) (hδl : p.2 ≤ δ₀) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ c₀)
    (hsign : cf.rho * cf.cubic * p.1 < 0) (θ : ℝ),
    Θ p θ = (box p hδp hδl hvp hvl hsign).theta (box p hδp hδl hvp hvl hsign).fixedGraph θ
  chartMap_contDiff : ∀ (p : CPar), 0 < p.2 → p.2 ≤ δ₀ → 0 < |p.1| → |p.1| ≤ c₀ →
    cf.rho * cf.cubic * p.1 < 0 → ∀ θ u, ‖u‖ ≤ 1 → ContDiffAt ℝ 3 (chartMap p) (θ, u)
  chartMap_per : ∀ (p : CPar) (θ : ℝ) (u : Normal), chartMap p (θ + 2 * Real.pi, u) = chartMap p (θ, u)
  chartMap_conj : ∀ (p : CPar) (hδp : 0 < p.2) (hδl : p.2 ≤ δ₀) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ c₀)
    (hsign : cf.rho * cf.cubic * p.1 < 0) (θ : ℝ) (u : Normal), ‖u‖ ≤ 1 →
    ‖((box p hδp hδl hvp hvl hsign).step (θ, u)).2‖ ≤ 3 / 2 →
    step ret.K (scaledPar crit p.1 p.2) (chartMap p (θ, u)) =
      chartMap p ((box p hδp hδl hvp hvl hsign).step (θ, u))
  chartMap_derivEquiv : ∀ (p : CPar) (hδp : 0 < p.2) (hδl : p.2 ≤ δ₀) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ c₀)
    (hsign : cf.rho * cf.cubic * p.1 < 0) (θ : ℝ),
    ∃ e : (ℝ × Normal) ≃L[ℝ] Sect,
      (e : (ℝ × Normal) →L[ℝ] Sect) = fderiv ℝ (chartMap p) (θ, (box p hδp hδl hvp hvl hsign).fixedGraph θ)
  γ_contDiff : ∀ (p : CPar), 0 < p.2 → p.2 ≤ δ₀ → 0 < |p.1| → |p.1| ≤ c₀ →
    cf.rho * cf.cubic * p.1 < 0 → ContDiff ℝ 2 (γ p)
  γ_per : ∀ (p : CPar), 0 < p.2 → p.2 ≤ δ₀ → 0 < |p.1| → |p.1| ≤ c₀ →
    cf.rho * cf.cubic * p.1 < 0 → ∀ θ, γ p (θ + 2 * Real.pi) = γ p θ
  γ_inj : ∀ (p : CPar), 0 < p.2 → p.2 ≤ δ₀ → 0 < |p.1| → |p.1| ≤ c₀ →
    cf.rho * cf.cubic * p.1 < 0 → ∀ θ₁ θ₂, γ p θ₁ = γ p θ₂ → ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi)
  γ_deriv_ne : ∀ (p : CPar), 0 < p.2 → p.2 ≤ δ₀ → 0 < |p.1| → |p.1| ≤ c₀ →
    cf.rho * cf.cubic * p.1 < 0 → ∀ θ, deriv (γ p) θ ≠ 0
  γ_inv : ∀ (p : CPar), 0 < p.2 → p.2 ≤ δ₀ → 0 < |p.1| → |p.1| ≤ c₀ →
    cf.rho * cf.cubic * p.1 < 0 → ∀ θ, step ret.K (scaledPar crit p.1 p.2) (γ p θ) = γ p (Θ p θ)
  Θ_contDiff : ∀ (p : CPar), 0 < p.2 → p.2 ≤ δ₀ → 0 < |p.1| → |p.1| ≤ c₀ →
    cf.rho * cf.cubic * p.1 < 0 → ContDiff ℝ 2 (Θ p)
  Θ_per : ∀ (p : CPar), 0 < p.2 → p.2 ≤ δ₀ → 0 < |p.1| → |p.1| ≤ c₀ →
    cf.rho * cf.cubic * p.1 < 0 → ∀ θ, Θ p (θ + 2 * Real.pi) = Θ p θ + 2 * Real.pi
  Θ_deriv_ge : ∀ (p : CPar), 0 < p.2 → p.2 ≤ δ₀ → 0 < |p.1| → |p.1| ≤ c₀ →
    cf.rho * cf.cubic * p.1 < 0 → ∀ θ, 1 / 2 ≤ deriv (Θ p) θ
  box_stableDim : ∀ (p : CPar) (hδp : 0 < p.2) (hδl : p.2 ≤ δ₀) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ c₀)
    (hsign : cf.rho * cf.cubic * p.1 < 0),
    (box p hδp hδl hvp hvl hsign).stableDim = (if cf.cubic < 0 then 1 else 0) + (if cf.β < 0 then 1 else 0)
  box_nh : ∀ (p : CPar) (hδp : 0 < p.2) (hδl : p.2 ≤ δ₀) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ c₀)
    (hsign : cf.rho * cf.cubic * p.1 < 0),
    (box p hδp hδl hvp hvl hsign).NormalHyperbolicity
  γ_shrink : ∀ (p : CPar), 0 < p.2 → p.2 ≤ δ₀ → 0 < |p.1| → |p.1| ≤ c₀ →
    cf.rho * cf.cubic * p.1 < 0 → ∀ θ,
      |(γ p θ - branch (scaledPar crit p.1 p.2)).1| ≤ C_sh * p.2 * Real.sqrt |p.1| ∧
      ‖(γ p θ - branch (scaledPar crit p.1 p.2)).2‖ ≤ C_sh * p.2 ^ 2 * Real.sqrt |p.1|
  rot_twist : ∀ (p : CPar), 0 < p.2 → p.2 ≤ δ₀ → 0 < |p.1| → |p.1| ≤ c₀ →
    cf.rho * cf.cubic * p.1 < 0 →
      |2 * Real.pi * rot p - Complex.arg (upper ret.K branch rate (scaledPar crit 0 p.2)) +
        p.2 * wb.sStar p / (6 * Real.sqrt cf.a)| ≤ C_tw * p.2 * wb.sStar p * (wb.sStar p + p.2)
  exists_periodic_near : ∀ δ η : ℝ, 0 < δ → δ ≤ δ₀ → 0 < η → η ≤ c₀ →
    ∃ v : ℝ, 0 < |v| ∧ |v| ≤ η ∧ cf.rho * cf.cubic * v < 0 ∧
      ∃ n : ℕ, 0 < n ∧ ∃ θ : ℝ,
        (step ret.K (scaledPar crit v δ))^[n] (γ (v, δ) θ) = γ (v, δ) θ
  exists_dense_near : ∀ δ η : ℝ, 0 < δ → δ ≤ δ₀ → 0 < η → η ≤ c₀ →
    ∃ v : ℝ, 0 < |v| ∧ |v| ≤ η ∧ cf.rho * cf.cubic * v < 0 ∧
      ∀ θ₀ θ₁ ε_s : ℝ, 0 < ε_s → ∃ n : ℕ,
        dist ((step ret.K (scaledPar crit v δ))^[n] (γ (v, δ) θ₀)) (γ (v, δ) θ₁) < ε_s

/-- **`L ≠ 0` specialization of Proposition 6.2 & §6.3**: Throughout the nondegenerate wedge (`a > 0, L ≠ 0`),
there exists a family of embedded `C²` invariant circles on the section with exact
normal hyperbolicity count, shrinking bounds, twist expansion (6.10), and nearby
periodic and Denjoy-dense orbits (does not cover the degenerate `L = 0, τ ≠ 0` thin wedge of (6.3)). -/
theorem SimpleII.wedgeCircles {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (ha : 0 < cf.a) (hL : cf.cubic ≠ 0) :
    Nonempty (WedgeCircleData hyp ret red hc lyap) := by
  obtain ⟨wb⟩ := build_wedgeBase ha hL lyap
  obtain ⟨lb⟩ := build_localNFBounds lyap.nf
  obtain ⟨sb⟩ := build_localSectBounds ha lyap.nf
  obtain ⟨wbf⟩ := build_wedgeBoxFamily wb lb hL
  obtain ⟨c₃, δ₃, C_tw, hc₃, hδ₃, hC_tw, hc₃_le, hδ₃_le, htw⟩ := wedge_rot_twist ha wbf
  obtain ⟨hc₀, hδ₀, hper_near, hdense_near⟩ :=
    wedge_exists_periodic_and_dense ha hL sb wbf hc₃ hδ₃ hC_tw hc₃_le hδ₃_le htw
  let c₀ : ℝ := min c₃ (min sb.r_s (min ((sb.r_s / 2) ^ 2 / wb.cHi)
    (1 / (24 * Real.sqrt cf.a * C_tw * wb.cHi))))
  let δ₀ : ℝ := min δ₃ (min sb.r_s (1 / (24 * Real.sqrt cf.a * C_tw)))
  have hδ_le2 : ∀ {p : CPar}, p.2 ≤ δ₀ → p.2 ≤ wbf.δ₂ := fun h =>
    le_trans h (le_trans (min_le_left _ _) hδ₃_le)
  have hv_le2 : ∀ {p : CPar}, |p.1| ≤ c₀ → |p.1| ≤ wbf.c₂ := fun h =>
    le_trans h (le_trans (min_le_left _ _) hc₃_le)
  have hδ_le_s : ∀ {p : CPar}, p.2 ≤ δ₀ → p.2 ≤ min wbf.δ₂ sb.r_s := fun h =>
    le_min (hδ_le2 h) (le_trans h (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hv_le_s : ∀ {p : CPar}, |p.1| ≤ c₀ → |p.1| ≤ min wbf.c₂ (min sb.r_s ((sb.r_s / 2) ^ 2 / wb.cHi)) := fun h =>
    le_min (hv_le2 h) (le_min (le_trans h (le_trans (min_le_right _ _) (min_le_left _ _)))
      (le_trans h (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  let γFn : CPar → ℝ → Sect := fun p θ =>
    if h : 0 < p.2 ∧ p.2 ≤ δ₀ ∧ 0 < |p.1| ∧ |p.1| ≤ c₀ ∧ cf.rho * cf.cubic * p.1 < 0 then
      let M := wbf.box p h.1 (hδ_le2 h.2.1) h.2.2.1 (hv_le2 h.2.2.2.1) h.2.2.2.2
      chartMapOf lyap wb p (θ, M.fixedGraph θ)
    else branch (scaledPar crit p.1 p.2)
  let ΘFn : CPar → ℝ → ℝ := fun p θ =>
    if h : 0 < p.2 ∧ p.2 ≤ δ₀ ∧ 0 < |p.1| ∧ |p.1| ≤ c₀ ∧ cf.rho * cf.cubic * p.1 < 0 then
      let M := wbf.box p h.1 (hδ_le2 h.2.1) h.2.2.1 (hv_le2 h.2.2.2.1) h.2.2.2.2
      M.theta M.fixedGraph θ
    else θ
  let rotFn : CPar → ℝ := fun p =>
    if h : 0 < p.2 ∧ p.2 ≤ δ₀ ∧ 0 < |p.1| ∧ |p.1| ≤ c₀ ∧ cf.rho * cf.cubic * p.1 < 0 then
      (wedgeLift wbf p h.1 (hδ_le2 h.2.1) h.2.2.1 (hv_le2 h.2.2.2.1) h.2.2.2.2).translationNumber
    else 0
  have hgp : ∀ (p : CPar) (hδp : 0 < p.2) (hδl : p.2 ≤ δ₀) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ c₀)
      (hsign : cf.rho * cf.cubic * p.1 < 0), _ := fun p hδp hδl hvp hvl hsign =>
    wedge_gamma_props sb wbf hδp (hδ_le_s hδl) hvp (hv_le_s hvl) hsign
  have hchart_eq_p : ∀ (p : CPar) (hδp : 0 < p.2) (hδl : p.2 ≤ δ₀) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ c₀)
      (hsign : cf.rho * cf.cubic * p.1 < 0),
      γFn p = fun θ => chartMapOf lyap wb p (θ, (wbf.box p hδp (hδ_le2 hδl) hvp (hv_le2 hvl) hsign).fixedGraph θ) :=
    fun p hδp hδl hvp hvl hsign => funext fun θ => by
      dsimp only [γFn]; rw [dif_pos ⟨hδp, hδl, hvp, hvl, hsign⟩]
  have hΘ_eq_p : ∀ (p : CPar) (hδp : 0 < p.2) (hδl : p.2 ≤ δ₀) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ c₀)
      (hsign : cf.rho * cf.cubic * p.1 < 0),
      ΘFn p = (wbf.box p hδp (hδ_le2 hδl) hvp (hv_le2 hvl) hsign).theta
        (wbf.box p hδp (hδ_le2 hδl) hvp (hv_le2 hvl) hsign).fixedGraph :=
    fun p hδp hδl hvp hvl hsign => funext fun θ => by
      dsimp only [ΘFn]; rw [dif_pos ⟨hδp, hδl, hvp, hvl, hsign⟩]
  exact ⟨{
    wb := wb, δ₀ := δ₀, c₀ := c₀,
    C_sh := 2 * sb.C_sh * Real.sqrt wb.cHi, C_tw := C_tw, r_s := sb.r_s,
    hδ₀ := hδ₀, hc₀ := hc₀,
    hC_sh := mul_pos (mul_pos two_pos sb.hC_sh) (Real.sqrt_pos.mpr wb.hcHi),
    hC_tw := hC_tw, hr_s := sb.hr_s,
    box := fun p hδp hδl hvp hvl hsign => wbf.box p hδp (hδ_le2 hδl) hvp (hv_le2 hvl) hsign,
    chartMap := chartMapOf lyap wb,
    chartMap_eq := fun _ _ _ => rfl,
    γ := γFn, Θ := ΘFn, rot := rotFn,
    toSect_inj := fun p hδp hp u₁ u₂ hu₁ hu₂ heq => by
      have := congrArg (invToSect lyap.nf p) heq
      rwa [sb.hinv_left p hδp hp u₁ hu₁, sb.hinv_left p hδp hp u₂ hu₂] at this,
    γ_eq_chart := fun p hδp hδl hvp hvl hsign θ => congrFun (hchart_eq_p p hδp hδl hvp hvl hsign) θ,
    Θ_eq_box := fun p hδp hδl hvp hvl hsign θ => congrFun (hΘ_eq_p p hδp hδl hvp hvl hsign) θ,
    chartMap_contDiff := fun p hδp hδl hvp hvl hsign θ u hu => by
      have ok := wbf.ok p hδp (hδ_le2 hδl) hvp (hv_le2 hvl) hsign
      have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
      have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos hδp]; exact le_trans ok.hδ_le (min_le_left _ _)
      have hp_s : ‖p‖ ≤ sb.r_s := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδp]
        exact max_le (le_trans hvl (le_trans (min_le_right _ _) (min_le_left _ _)))
          (le_trans hδl (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hs_s : 2 * Real.sqrt (wb.sStar p) ≤ sb.r_s := by
        have h1 := wb.hs_hi p hv1 hδ1 hsign
        have h2 : |p.1| ≤ (sb.r_s / 2) ^ 2 / wb.cHi :=
          le_trans hvl (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        have h3 : wb.sStar p ≤ (sb.r_s / 2) ^ 2 := by
          have := (le_div_iff₀' wb.hcHi).mp h2; linarith
        have h4 : Real.sqrt (wb.sStar p) ≤ sb.r_s / 2 :=
          (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by linarith [sb.hr_s]))
        linarith
      exact (chartMap_local_equiv sb ok hp_s hs_s θ hu).1,
    chartMap_per := fun p θ u => by
      have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
        have : Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [chartMapOf, toNFState, wOf, hexp],
    chartMap_conj := fun p hδp hδl hvp hvl hsign θ u hu hnext =>
      chartMap_global_conj wbf hδp (hδ_le2 hδl) hvp (hv_le2 hvl) hsign hu hnext,
    chartMap_derivEquiv := fun p hδp hδl hvp hvl hsign θ => by
      have ok := wbf.ok p hδp (hδ_le2 hδl) hvp (hv_le2 hvl) hsign
      have hv1 : |p.1| ≤ wb.c₁ := le_trans ok.hv_le (min_le_left _ _)
      have hδ1 : |p.2| ≤ wb.δ₁ := by rw [abs_of_pos hδp]; exact le_trans ok.hδ_le (min_le_left _ _)
      have hp_s : ‖p‖ ≤ sb.r_s := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδp]
        exact max_le (le_trans hvl (le_trans (min_le_right _ _) (min_le_left _ _)))
          (le_trans hδl (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hs_s : 2 * Real.sqrt (wb.sStar p) ≤ sb.r_s := by
        have h1 := wb.hs_hi p hv1 hδ1 hsign
        have h2 : |p.1| ≤ (sb.r_s / 2) ^ 2 / wb.cHi :=
          le_trans hvl (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        have h3 : wb.sStar p ≤ (sb.r_s / 2) ^ 2 := by
          have := (le_div_iff₀' wb.hcHi).mp h2; linarith
        have h4 : Real.sqrt (wb.sStar p) ≤ sb.r_s / 2 :=
          (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by linarith [sb.hr_s]))
        linarith
      exact (chartMap_local_equiv sb ok hp_s hs_s θ
        ((wbf.box p hδp (hδ_le2 hδl) hvp (hv_le2 hvl) hsign).fixedGraph_mem.2.1 θ)).2,
    γ_contDiff := fun p hδp hδl hvp hvl hsign => by
      rw [hchart_eq_p p hδp hδl hvp hvl hsign]; exact (hgp p hδp hδl hvp hvl hsign).1,
    γ_per := fun p hδp hδl hvp hvl hsign => by
      rw [hchart_eq_p p hδp hδl hvp hvl hsign]; exact (hgp p hδp hδl hvp hvl hsign).2.1,
    γ_inj := fun p hδp hδl hvp hvl hsign => by
      rw [hchart_eq_p p hδp hδl hvp hvl hsign]; exact (hgp p hδp hδl hvp hvl hsign).2.2.1,
    γ_deriv_ne := fun p hδp hδl hvp hvl hsign => by
      rw [hchart_eq_p p hδp hδl hvp hvl hsign]; exact (hgp p hδp hδl hvp hvl hsign).2.2.2.1,
    γ_inv := fun p hδp hδl hvp hvl hsign => by
      rw [hchart_eq_p p hδp hδl hvp hvl hsign, hΘ_eq_p p hδp hδl hvp hvl hsign]
      exact (hgp p hδp hδl hvp hvl hsign).2.2.2.2.1,
    Θ_contDiff := fun p hδp hδl hvp hvl hsign => by
      rw [hΘ_eq_p p hδp hδl hvp hvl hsign]; exact (hgp p hδp hδl hvp hvl hsign).2.2.2.2.2.1,
    Θ_per := fun p hδp hδl hvp hvl hsign => by
      rw [hΘ_eq_p p hδp hδl hvp hvl hsign]; exact (hgp p hδp hδl hvp hvl hsign).2.2.2.2.2.2.1,
    Θ_deriv_ge := fun p hδp hδl hvp hvl hsign => by
      rw [hΘ_eq_p p hδp hδl hvp hvl hsign]; exact (hgp p hδp hδl hvp hvl hsign).2.2.2.2.2.2.2.1,
    box_stableDim := fun p hδp hδl hvp hvl hsign =>
      (hgp p hδp hδl hvp hvl hsign).2.2.2.2.2.2.2.2.2.1,
    box_nh := fun p hδp hδl hvp hvl hsign =>
      (hgp p hδp hδl hvp hvl hsign).2.2.2.2.2.2.2.2.2.2,
    γ_shrink := fun p hδp hδl hvp hvl hsign => by
      rw [hchart_eq_p p hδp hδl hvp hvl hsign]; exact (hgp p hδp hδl hvp hvl hsign).2.2.2.2.2.2.2.2.1,
    rot_twist := fun p hδp hδl hvp hvl hsign => by
      dsimp only [rotFn]; rw [dif_pos ⟨hδp, hδl, hvp, hvl, hsign⟩]
      exact htw p hδp (le_trans hδl (min_le_left _ _)) hvp (le_trans hvl (min_le_left _ _))
        hsign (hδ_le2 hδl) (hv_le2 hvl),
    exists_periodic_near := fun δ η hδp hδl hηp hηl => by
      obtain ⟨v, hvp, hvl, hsign, n, hn, θ, hper⟩ := hper_near δ η hδp hδl hηp hηl
      refine ⟨v, hvp, hvl, hsign, n, hn, θ, ?_⟩
      dsimp only [γFn]; rw [dif_pos ⟨hδp, hδl, hvp, le_trans hvl hηl, hsign⟩]; exact hper,
    exists_dense_near := fun δ η hδp hδl hηp hηl => by
      obtain ⟨v, hvp, hvl, hsign, hd⟩ := hdense_near δ η hδp hδl hηp hηl
      have hcond : 0 < δ ∧ δ ≤ δ₀ ∧ 0 < |v| ∧ |v| ≤ c₀ ∧ cf.rho * cf.cubic * v < 0 :=
        ⟨hδp, hδl, hvp, le_trans hvl hηl, hsign⟩
      refine ⟨v, hvp, hvl, hsign, fun θ₀ θ₁ ε_s hε_s => ?_⟩
      dsimp only [γFn]; simp only [dif_pos hcond]
      exact hd θ₀ θ₁ ε_s hε_s }⟩

end ToralFSN
