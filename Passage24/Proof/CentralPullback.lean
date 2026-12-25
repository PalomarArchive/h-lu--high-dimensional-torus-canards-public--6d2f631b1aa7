module

public import Passage24.Proof.CentralData

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.ODE.Gronwall

/-!
# Discrete pullback `(F_L, F_R)` and central curve `CentralData` (Theorem 2.4)

Layer 3d of the proof of Theorem 2.4 (`CentralPullback.lean`):
1. Explicit closed-form `choose_T_match` satisfying every Sturm–Liouville and energy
   hypothesis of `lim_pullback_jacobian` (`E₀ ≤ 1/4` at the endpoints).
2. Rescaled boundary coordinate `yCoord` and exact `O(h)` `C^0` / `O(√h)` `C^1` bounds
   between the exact inward graph height `mExact` and the limiting profile `mLim`.
3. `CentralData` structure bundling the discrete pullback `(F_L, F_R)`, unique `C^1`
   intersection `(Z_*, M_*)`, `curve`, strictly increasing `p_step`, local invariance
   `a.s.step (h^2) (curve r) = curve (p_step r)`, surjectivity, linear stability bound,
   and endpoint membership on the exact inward graphs `ϑ_L, ϑ_R`.
4. `exists_central_data` assembling everything via `exists_limField_tube_flow`,
   `lim_pullback_jacobian`, `exists_rescaled_steps`, `discrete_flow_approx`,
   `flow_variational_ode_clm`, `parametric_localInverse`, and `banach_2d_implicit`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace Passage24.Proof

/-! ### 1. Matching time `T_match`, boundary coordinate `yCoord`, and `mExact` vs `mLim` -/

/-- Closed-form choice of matching time `T_match` so `T_lo := T_match - R₀ - 4` satisfies
all hypotheses of `lim_pullback_jacobian` (including `4 ≤ ξ_σ * T_lo ^ 2`). -/
lemma choose_T_match {k₀ l₀ C_ϑ e₀ ξ_L ξ_R R₀ : ℝ}
    (hk₀ : 0 < k₀) (hlk : l₀ < k₀) (hC_ϑ : 0 < C_ϑ) (he₀ : e₀ ≠ 0)
    (hξ_L : 0 < ξ_L) (hξ_R : 0 < ξ_R) (_hR₀ : 0 < R₀) :
    ∃ T_match : ℝ,
      let T_lo := T_match - R₀ - 4
      let R_bd := R₀ + 2
      let C₀ := max (2 * C_ϑ / |e₀|) 1
      0 < T_lo ∧ 2 * (R_bd + 2) ≤ T_lo ∧ C₀ ≤ T_lo ^ 2 / 4 ∧
      (∀ T ≥ T_lo,
        let Δ := (2 * k₀ / T) * Real.log (1 + 2 * C₀ / (k₀ - l₀))
        Δ ≤ T / 2 ∧ (C₀ / (k₀ * T)) * Δ ≤ 1 / 4) ∧
      4 ≤ ξ_L * T_lo ^ 2 ∧ 4 ≤ ξ_R * T_lo ^ 2 := by
  let C₀ : ℝ := max (2 * C_ϑ / |e₀|) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hkl : 0 < k₀ - l₀ := sub_pos.mpr hlk
  let L_val : ℝ := Real.log (1 + 2 * C₀ / (k₀ - l₀))
  have hL_nn : 0 ≤ L_val := Real.log_nonneg (by linarith [div_pos (mul_pos two_pos hC₀_pos) hkl])
  let T_lo : ℝ := max (2 * (R₀ + 4))
    (1 + 4 * C₀ + 4 * k₀ * L_val + 8 * C₀ * L_val + 4 / ξ_L + 4 / ξ_R)
  refine ⟨T_lo + R₀ + 4, ?_⟩
  have hsub : T_lo + R₀ + 4 - R₀ - 4 = T_lo := by ring
  dsimp only
  rw [hsub]
  have hT1 : 1 ≤ T_lo := le_trans (by
    have h1 : 0 ≤ 4 * C₀ := by positivity
    have h2 : 0 ≤ 4 * k₀ * L_val := by positivity
    have h3 : 0 ≤ 8 * C₀ * L_val := by positivity
    have h4 : 0 ≤ 4 / ξ_L := by positivity
    have h5 : 0 ≤ 4 / ξ_R := by positivity
    linarith only [h1, h2, h3, h4, h5]) (le_max_right _ _)
  have hT_sq : T_lo ≤ T_lo ^ 2 := by nlinarith only [hT1]
  have hT_rhs : 1 + 4 * C₀ + 4 * k₀ * L_val + 8 * C₀ * L_val + 4 / ξ_L + 4 / ξ_R ≤ T_lo :=
    le_max_right _ _
  have hpos_terms : 0 ≤ 4 * C₀ ∧ 0 ≤ 4 * k₀ * L_val ∧ 0 ≤ 8 * C₀ * L_val ∧
      0 ≤ 4 / ξ_L ∧ 0 ≤ 4 / ξ_R :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  refine ⟨by linarith only [hT1], ?_, ?_, ?_, ?_, ?_⟩
  · have := le_max_left (2 * (R₀ + 4))
      (1 + 4 * C₀ + 4 * k₀ * L_val + 8 * C₀ * L_val + 4 / ξ_L + 4 / ξ_R)
    linarith only [this]
  · linarith only [hT_rhs, hT_sq, hpos_terms.2.1, hpos_terms.2.2.1, hpos_terms.2.2.2.1, hpos_terms.2.2.2.2]
  · intro T hT
    have hT_pos : 0 < T := lt_of_lt_of_le (by linarith only [hT1]) hT
    have hTsq_ge : T_lo ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by linarith only [hT1]) hT 2
    constructor
    · have h1 : 4 * k₀ * L_val ≤ T ^ 2 := by
        linarith only [hT_rhs, hT_sq, hTsq_ge, hpos_terms.1, hpos_terms.2.2.1, hpos_terms.2.2.2.1, hpos_terms.2.2.2.2]
      calc (2 * k₀ / T) * L_val = (4 * k₀ * L_val) / (2 * T) := by field_simp [hT_pos.ne']; ring
        _ ≤ T ^ 2 / (2 * T) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = T / 2 := by field_simp [hT_pos.ne']
    · have h2 : 8 * C₀ * L_val ≤ T ^ 2 := by
        linarith only [hT_rhs, hT_sq, hTsq_ge, hpos_terms.1, hpos_terms.2.1, hpos_terms.2.2.2.1, hpos_terms.2.2.2.2]
      calc (C₀ / (k₀ * T)) * ((2 * k₀ / T) * L_val) = (2 * C₀ * L_val) / T ^ 2 := by
            field_simp [hk₀.ne', hT_pos.ne']
        _ ≤ (T ^ 2 / 4) / T ^ 2 := div_le_div_of_nonneg_right (by linarith only [h2]) (sq_nonneg T)
        _ = 1 / 4 := by field_simp [hT_pos.ne']
  · have h1 : 4 / ξ_L ≤ T_lo ^ 2 := by
      linarith only [hT_rhs, hT_sq, hpos_terms.1, hpos_terms.2.1, hpos_terms.2.2.1, hpos_terms.2.2.2.2]
    exact (div_le_iff₀ hξ_L).mp h1 |> fun h => by linarith only [h]
  · have h1 : 4 / ξ_R ≤ T_lo ^ 2 := by
      linarith only [hT_rhs, hT_sq, hpos_terms.1, hpos_terms.2.1, hpos_terms.2.2.1, hpos_terms.2.2.2.1]
    exact (div_le_iff₀ hξ_R).mp h1 |> fun h => by linarith only [h]

/-- Scaled inward coordinate `(log (sgn * h * W.1), 1 / (ξ * W.1^2), W.2.1 / W.1)`. -/
def yCoord (sgn h ξ : ℝ) (W : Three) : Three :=
  (Real.log (sgn * h * W.1), 1 / (ξ * W.1 ^ 2), W.2.1 / W.1)

lemma yCoord_hasFDerivAt {sgn h ξ : ℝ} {W : Three}
    (hsgn : |sgn| = 1) (hh : 0 < h) (hξ : 0 < ξ) (hW1 : 0 < sgn * W.1) :
    let r := W.1; let Z := W.2.1
    let d1 : Three →L[ℝ] ℝ := (1 / r) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let d2 : Three →L[ℝ] ℝ := (-2 / (ξ * r ^ 3)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let d3 : Three →L[ℝ] ℝ := (-(Z / r ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      (1 / r) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    HasFDerivAt (yCoord sgn h ξ) (d1.prod (d2.prod d3)) W := by
  intro r Z d1 d2 d3
  have hr_ne : r ≠ 0 := fun h0 => by
    have : sgn * r = 0 := by rw [h0, mul_zero]
    linarith only [this, hW1]
  have hpos : 0 < sgn * h * r := by
    rw [show sgn * h * r = h * (sgn * r) by ring]; exact mul_pos hh hW1
  have h1 : HasFDerivAt (fun Q : Three => Real.log (sgn * h * Q.1)) d1 W := by
    have hlin : HasFDerivAt (fun Q : Three => sgn * h * Q.1)
        ((sgn * h) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) W :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.const_mul (sgn * h)
    refine ((Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt W hlin).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro ⟨vr, vZ, vM⟩
    simp only [d1, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    have hsgn_ne : sgn ≠ 0 := fun h0 => by rw [h0, abs_zero] at hsgn; norm_num at hsgn
    field_simp [hsgn_ne, hh.ne', hr_ne]
  have h2 : HasFDerivAt (fun Q : Three => 1 / (ξ * Q.1 ^ 2)) d2 W := by
    have hd : HasDerivAt (fun x : ℝ => 1 / (ξ * x ^ 2)) (-2 / (ξ * r ^ 3)) r := by
      have hp : HasDerivAt (fun x : ℝ => ξ * x ^ 2) (2 * ξ * r) r := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 2 r).const_mul ξ
      refine (hp.inv (mul_ne_zero hξ.ne' (pow_ne_zero 2 hr_ne))).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [one_div]) |>.congr_deriv ?_
      field_simp [hξ.ne', hr_ne]
    exact (hd.comp_hasFDerivAt W (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).congr_fderiv rfl
  have h3 : HasFDerivAt (fun Q : Three => Q.2.1 / Q.1) d3 W := by
    have hinv : HasFDerivAt (fun Q : Three => Q.1⁻¹) ((-(r ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) W :=
      ((hasDerivAt_inv hr_ne).comp_hasFDerivAt W (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).congr_fderiv rfl
    have hm := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := W)).mul hinv
    refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun Q => by simp [div_eq_mul_inv])).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro ⟨vr, vZ, vM⟩
    simp only [d3, add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hr_ne]; dsimp only [r, Z]; field_simp [hr_ne]
  exact h1.prodMk (h2.prodMk h3)

lemma yCoord_fderiv_norm_le {sgn h ξ r_min u_max : ℝ} {W : Three}
    (hsgn : |sgn| = 1) (hh : 0 < h) (hξ : 0 < ξ) (hr_min : 1 ≤ r_min)
    (hu_max : 0 ≤ u_max) (hW1 : r_min ≤ sgn * W.1) (hu : |W.2.1 / W.1| ≤ u_max) :
    ‖fderiv ℝ (yCoord sgn h ξ) W‖ ≤ 1 + 2 / ξ + u_max + 1 := by
  have hW1_pos : 0 < sgn * W.1 := lt_of_lt_of_le (by linarith only [hr_min]) hW1
  have habs_r : r_min ≤ |W.1| := by
    calc r_min ≤ sgn * W.1 := hW1
      _ ≤ |sgn * W.1| := le_abs_self _
      _ = |W.1| := by rw [abs_mul, hsgn, one_mul]
  have habs_r1 : 1 ≤ |W.1| := hr_min.trans habs_r
  rw [(yCoord_hasFDerivAt hsgn hh hξ hW1_pos).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨vr, vZ, vM⟩ => ?_
  have hvr : |vr| ≤ ‖((vr, vZ, vM) : Three)‖ := norm_fst_le ((vr, vZ, vM) : Three)
  have hvZ : |vZ| ≤ ‖((vr, vZ, vM) : Three)‖ := (norm_fst_le ((vr, vZ, vM) : Three).2).trans (norm_snd_le ((vr, vZ, vM) : Three))
  have hnn : 0 ≤ ‖((vr, vZ, vM) : Three)‖ := norm_nonneg _
  have hr_pos : 0 < |W.1| := by linarith only [habs_r1]
  have hξn : 0 ≤ 2 / ξ := div_nonneg two_pos.le hξ.le
  have hb1 : |(1 / W.1) * vr| ≤ (1 + 2 / ξ + u_max + 1) * ‖((vr, vZ, vM) : Three)‖ := by
    rw [abs_mul, abs_div, abs_one]
    have h1 : 1 / |W.1| ≤ 1 := by rw [div_le_one hr_pos]; exact habs_r1
    calc (1 / |W.1|) * |vr| ≤ 1 * ‖((vr, vZ, vM) : Three)‖ :=
          mul_le_mul h1 hvr (abs_nonneg _) zero_le_one
      _ ≤ (1 + 2 / ξ + u_max + 1) * ‖((vr, vZ, vM) : Three)‖ :=
          mul_le_mul_of_nonneg_right (by linarith only [hξn, hu_max]) hnn
  have hb2 : |(-2 / (ξ * W.1 ^ 3)) * vr| ≤ (1 + 2 / ξ + u_max + 1) * ‖((vr, vZ, vM) : Three)‖ := by
    rw [abs_mul, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num, abs_mul, abs_of_pos hξ, abs_pow]
    have hr3 : 1 ≤ |W.1| ^ 3 := one_le_pow₀ habs_r1
    have h2 : 2 / (ξ * |W.1| ^ 3) ≤ 2 / ξ := div_le_div_of_nonneg_left two_pos.le hξ (by nlinarith only [hr3, hξ])
    calc (2 / (ξ * |W.1| ^ 3)) * |vr| ≤ (2 / ξ) * ‖((vr, vZ, vM) : Three)‖ :=
          mul_le_mul h2 hvr (abs_nonneg _) hξn
      _ ≤ (1 + 2 / ξ + u_max + 1) * ‖((vr, vZ, vM) : Three)‖ :=
          mul_le_mul_of_nonneg_right (by linarith only [hu_max]) hnn
  have hb3 : |-(W.2.1 / W.1 ^ 2) * vr + (1 / W.1) * vZ| ≤ (1 + 2 / ξ + u_max + 1) * ‖((vr, vZ, vM) : Three)‖ := by
    have htri : |-(W.2.1 / W.1 ^ 2) * vr + (1 / W.1) * vZ| ≤
        |W.2.1 / W.1 ^ 2| * |vr| + |1 / W.1| * |vZ| := by
      calc _ ≤ |-(W.2.1 / W.1 ^ 2) * vr| + |(1 / W.1) * vZ| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_neg, abs_mul]
    have hq1 : |W.2.1 / W.1 ^ 2| ≤ u_max := by
      have : |W.2.1 / W.1 ^ 2| = |W.2.1 / W.1| / |W.1| := by rw [abs_div, abs_div, abs_pow]; field_simp
      rw [this]; exact (div_le_self (abs_nonneg _) habs_r1).trans hu
    have hq2 : |1 / W.1| ≤ 1 := by rw [abs_div, abs_one, div_le_one hr_pos]; exact habs_r1
    calc _ ≤ |W.2.1 / W.1 ^ 2| * |vr| + |1 / W.1| * |vZ| := htri
      _ ≤ u_max * ‖((vr, vZ, vM) : Three)‖ + 1 * ‖((vr, vZ, vM) : Three)‖ :=
          add_le_add (mul_le_mul hq1 hvr (abs_nonneg _) hu_max) (mul_le_mul hq2 hvZ (abs_nonneg _) zero_le_one)
      _ = (u_max + 1) * ‖((vr, vZ, vM) : Three)‖ := by ring
      _ ≤ (1 + 2 / ξ + u_max + 1) * ‖((vr, vZ, vM) : Three)‖ :=
          mul_le_mul_of_nonneg_right (by linarith only [hξn]) hnn
  exact max_le hb1 (max_le hb2 hb3)

/-- Helper: exact `C^1` implicit function theorem from `AdaptedCoords.parametric_localInverse`
plus uniqueness in a ball around `x_star`. -/
lemma c1_implicit_curve {F : ℝ → Plane → Plane} {g : ℝ → Plane}
    {r₀ : ℝ} {x₀ : Plane} {r_b : ℝ}
    (hF_cd : ContDiffAt ℝ 1 (fun q : ℝ × Plane => F q.1 q.2) (r₀, x₀))
    (_hg0 : g r₀ = x₀)
    (hF0 : F r₀ x₀ = 0)
    (hbij : Function.Bijective (fderiv ℝ (F r₀) x₀))
    (_hg_zero : ∀ᶠ r in 𝓝 r₀, F r (g r) = 0)
    (hg_uniq : ∀ᶠ r in 𝓝 r₀, ∀ x ∈ closedBall x₀ r_b, F r x = 0 → x = g r)
    (hr_b : 0 < r_b) :
    ContDiffAt ℝ 1 g r₀ := by
  obtain ⟨G, δ_p, _, δ_y, hδp, _, hδy, hG_cd, hG0, hFG, _⟩ :=
    parametric_localInverse (m := 1) (by omega) hF_cd hbij
  rw [hF0] at hG_cd hFG
  have hG_at : ContDiffAt ℝ 1 (fun r : ℝ => G (r, 0)) r₀ :=
    (hG_cd.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self hδp, mem_ball_self hδy⟩)).comp r₀ (contDiffAt_id.prodMk contDiffAt_const)
  have hG_ev : (fun r : ℝ => G (r, 0)) =ᶠ[𝓝 r₀] g := by
    have hnear : ∀ᶠ r in 𝓝 r₀, G (r, 0) ∈ closedBall x₀ r_b :=
      hG_at.continuousAt.eventually (by
        change closedBall x₀ r_b ∈ 𝓝 (G (r₀, 0))
        rw [show G (r₀, 0) = x₀ by rw [← hF0]; exact hG0]
        exact closedBall_mem_nhds x₀ hr_b)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδp), hnear, hg_uniq] with r hr hmem huniq
    exact huniq (G (r, 0)) hmem (hFG r hr 0 (mem_ball_self hδy)).2
  exact hG_at.congr_of_eventuallyEq hG_ev.symm

/-! ### 2. `CentralData` interface for `OutwardContinuation.lean` and `Suspension.lean` -/

/-- Packaged discrete central pullback, unique `C^1` central curve, step map `p_step`,
local invariance, linear stability bound, and exact endpoint graph membership. -/
structure CentralData {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (R₀ : ℝ) where
  δ_c : ℝ
  h_c : ℝ
  T_match : ℝ
  T_cut : ℝ
  R_big : ℝ
  r_M : ℝ
  r_b : ℝ
  c_E : ℝ
  C_inv : ℝ
  C_lin : ℝ
  C_p : ℝ
  C_f0 : ℝ
  C_end : ℝ
  N_step : Λ → ℝ → ℕ
  S : RescaledStepData A I R_big r_M
  Φ_fwd : Λ → ℝ → Three → Three
  Φ_inv : Λ → ℝ → Three → Three
  Ψ_L : Λ → ℝ → Three → Three
  Ψ_R : Λ → ℝ → Three → Three
  mExact_L : Λ → ℝ → Three → ℝ
  mExact_R : Λ → ℝ → Three → ℝ
  F_L : Λ → ℝ → Three → ℝ
  F_R : Λ → ℝ → Three → ℝ
  Z_star : Λ → ℝ → ℝ → ℝ
  M_star : Λ → ℝ → ℝ → ℝ
  curve : Λ → ℝ → ℝ → Three
  p_step : Λ → ℝ → ℝ → ℝ
  hδ_c : 0 < δ_c
  hδ_g : δ_c ≤ G.δ_g
  hh_c : 0 < h_c
  hh_sq : h_c ^ 2 ≤ I.ε_inv
  hT_cut : T_cut = T_match - R₀ - 3
  hT_cut_pos : 2 ≤ T_cut
  hR_big : 0 < R_big
  hr_M : 0 < r_M
  hr_b : 0 < r_b
  hc_E : 0 < c_E
  hc_E_lt : c_E < 1 / 2
  hC_inv : 0 < C_inv
  hC_lin : 0 < C_lin
  hC_p : 0 < C_p
  hC_f0 : 0 < C_f0
  hC_end : 0 < C_end
  hN_step_pos : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, 1 ≤ N_step μ h
  hN_step_hi : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, (N_step μ h : ℝ) * h ≤ (T_match + 2) / A.k_loc μ₀
  hN_step_lo : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, (T_match - 2) / A.k_loc μ₀ ≤ (N_step μ h : ℝ) * h
  Φ_fwd_eq : ∀ μ h Y, Φ_fwd μ h Y = Y + h • S.H_fwd μ h Y
  Φ_inv_eq : ∀ μ h Y, Φ_inv μ h Y = Y - h • S.H_inv μ h Y
  Ψ_L_eq : ∀ μ h, Ψ_L μ h = (Φ_inv μ h)^[N_step μ h]
  Ψ_R_eq : ∀ μ h, Ψ_R μ h = (Φ_fwd μ h)^[N_step μ h]
  mExact_L_eq : ∀ μ h W, mExact_L μ h W =
    A.m0 μ (W.2.1 / W.1) + G.ϑ_L μ (yCoord (-1) h G.ξ_L W)
  mExact_R_eq : ∀ μ h W, mExact_R μ h W =
    A.m0 μ (W.2.1 / W.1) + G.ϑ_R μ (yCoord 1 h G.ξ_R W)
  F_L_eq : ∀ μ h Y, F_L μ h Y = (Ψ_L μ h Y).2.2 - mExact_L μ h (Ψ_L μ h Y)
  F_R_eq : ∀ μ h Y, F_R μ h Y = (Ψ_R μ h Y).2.2 - mExact_R μ h (Ψ_R μ h Y)
  curve_eq : ∀ μ h r, curve μ h r = fromHeight (A.a μ) (h ^ 2) (h * r, h * Z_star μ h r, M_star μ h r)
  p_step_eq : ∀ μ h r, p_step μ h r = (Φ_fwd μ h (r, Z_star μ h r, M_star μ h r)).1
  /-- Box containment for all `n ≤ N_step` iterates from `closedBall (u₀ r, k) r_b`. -/
  iter_L_box : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) r_b, ∀ n ≤ N_step μ h,
      let Y := (Φ_inv μ h)^[n] (r, ZM.1, ZM.2)
      |Y.1| ≤ R_big ∧ |Y.2.1| ≤ R_big ∧ |Y.2.2 - A.k_loc μ₀| ≤ r_M ∧
      scaleH h Y ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h ∧
      fromHeight (A.a μ) (h ^ 2) (scaleH h Y) ∈ ball (0 : Three) A.r_box
  iter_R_box : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) r_b, ∀ n ≤ N_step μ h,
      let Y := (Φ_fwd μ h)^[n] (r, ZM.1, ZM.2)
      |Y.1| ≤ R_big ∧ |Y.2.1| ≤ R_big ∧ |Y.2.2 - A.k_loc μ₀| ≤ r_M ∧
      scaleH h Y ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h ∧
      fromHeight (A.a μ) (h ^ 2) (scaleH h Y) ∈ ball (0 : Three) A.r_box
  /-- Endpoint bounds on `Ψ_L` and `Ψ_R`. -/
  end_L : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) r_b,
      let W := Ψ_L μ h (r, ZM.1, ZM.2)
      W.1 ≤ -(T_cut + 1) ∧ -h * W.1 ≤ G.d₀ / 2 ∧
      1 / (G.ξ_L * W.1 ^ 2) ∈ Icc c_E (1 / 2) ∧
      |W.2.1 / W.1 - A.u0 μ| ≤ G.r_u / 4
  end_R : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) r_b,
      let W := Ψ_R μ h (r, ZM.1, ZM.2)
      T_cut + 1 ≤ W.1 ∧ h * W.1 ≤ G.d₀ / 2 ∧
      1 / (G.ξ_R * W.1 ^ 2) ∈ Icc c_E (1 / 2) ∧
      |W.2.1 / W.1 - A.u0 μ| ≤ G.r_u / 4
  /-- `C^1` regularity, zero, surjectivity, uniqueness, and stability bound. -/
  F_cd : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) r_b,
      ContDiffAt ℝ 1 (fun Y : Three => (F_L μ h Y, F_R μ h Y)) (r, ZM.1, ZM.2)
  ZM_mem : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    (Z_star μ h r, M_star μ h r) ∈ closedBall (A.u0 μ * r, A.k_loc μ) r_b
  F_zero : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    F_L μ h (r, Z_star μ h r, M_star μ h r) = 0 ∧ F_R μ h (r, Z_star μ h r, M_star μ h r) = 0
  F_surj : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    Function.Surjective (fderiv ℝ (fun Y : Three => (F_L μ h Y, F_R μ h Y))
      (r, Z_star μ h r, M_star μ h r))
  uniq : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) r_b,
      F_L μ h (r, ZM.1, ZM.2) = 0 → F_R μ h (r, ZM.1, ZM.2) = 0 →
      ZM = (Z_star μ h r, M_star μ h r)
  stab : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) r_b,
      ‖ZM - (Z_star μ h r, M_star μ h r)‖ ≤
        2 * C_inv * ‖(F_L μ h (r, ZM.1, ZM.2), F_R μ h (r, ZM.1, ZM.2))‖
  /-- Central curve regularity, `O(h)` closeness, step map, and invariance. -/
  ZM_cd : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c,
    ContDiffOn ℝ 1 (fun r => (Z_star μ h r, M_star μ h r)) (Ioo (-R₀ - 2) (R₀ + 2))
  ZM_bd : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    |Z_star μ h r - A.u0 μ * r| ≤ C_lin * h ∧ |M_star μ h r - A.k_loc μ| ≤ C_lin * h
  p_step_cd : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c,
    ContDiffOn ℝ 1 (p_step μ h) (Ioo (-R₀ - 2) (R₀ + 2))
  p_step_deriv : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 1) (R₀ + 1),
    1 / 2 ≤ deriv (p_step μ h) r ∧ deriv (p_step μ h) r ≤ 3 / 2
  p_step_bd : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 1) (R₀ + 1),
    |p_step μ h r - (r + h * A.k_loc μ)| ≤ C_p * h ^ 2
  step_curve : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 1) (R₀ + 1),
    (A.a μ).s.step (h ^ 2) (curve μ h r) = curve μ h (p_step μ h r)
  /-- `O(h)` closeness along the entire central orbit (independent of `r_trap`). -/
  star_iter_L_bd : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ n ≤ N_step μ h,
      let Y := (Φ_inv μ h)^[n] (r, Z_star μ h r, M_star μ h r)
      |Y.1 - (r - A.k_loc μ * (n : ℝ) * h)| ≤ C_end * h ∧
      |Y.2.1 - A.u0 μ * Y.1| ≤ C_end * h ∧
      |Y.2.2 - A.k_loc μ| ≤ C_end * h
  star_iter_R_bd : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ n ≤ N_step μ h,
      let Y := (Φ_fwd μ h)^[n] (r, Z_star μ h r, M_star μ h r)
      |Y.1 - (r + A.k_loc μ * (n : ℝ) * h)| ≤ C_end * h ∧
      |Y.2.1 - A.u0 μ * Y.1| ≤ C_end * h ∧
      |Y.2.2 - A.k_loc μ| ≤ C_end * h
  /-- `O(h)` bound on the limiting residual at `(r, u₀ r, k)`. -/
  F_at_line_bd : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ‖(F_L μ h (r, A.u0 μ * r, A.k_loc μ), F_R μ h (r, A.u0 μ * r, A.k_loc μ))‖ ≤ C_f0 * h
  /-- Exact step identity for `Φ_fwd` / `Φ_inv` on `S`'s box. -/
  scale_step_fwd : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ Y,
    |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
      (A.a μ).s.step (h ^ 2) (fromHeight (A.a μ) (h ^ 2) (scaleH h Y)) =
        fromHeight (A.a μ) (h ^ 2) (scaleH h (Φ_fwd μ h Y))
  scale_step_inv : ∀ μ ∈ ball μ₀ δ_c, ∀ h ∈ Ioo 0 h_c, ∀ Y,
    |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
      I.Gh μ (h ^ 2) (scaleH h Y) = scaleH h (Φ_inv μ h Y)

/-! ### 3. Parameter-uniform limiting line, side error bounds, and `exists_central_data` -/

/-- By Grönwall uniqueness (`eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`),
any solution of `limField p` starting on the invariant line `(r, (p.2.2/k) r, k)` stays
on that line on all of `[a, b]`. -/
lemma φ_W_line_param {p : LimParam} {k l r a b : ℝ} {φ : ℝ → Three}
    (hk : k ≠ 0) (hsum : k + l = p.1) (hprod : k * l = p.2.1 * p.2.2)
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (h0 : φ 0 = (r, (p.2.2 / k) * r, k))
    (hode : ∀ t ∈ Icc a b, HasDerivWithinAt φ (limField p (φ t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, φ t = (r + k * t, (p.2.2 / k) * (r + k * t), k) := by
  let line : ℝ → Three := fun s => (r + k * s, (p.2.2 / k) * (r + k * s), k)
  have hline_d : ∀ t : ℝ, HasDerivAt line (limField p (line t)) t := fun t => by
    rcases p with ⟨a_c, e_c, v_c⟩
    exact limField_line_hasDerivAt hk hsum hprod t
  have hφ_c : ContinuousOn φ (Icc a b) := fun t ht => (hode t ht).continuousWithinAt
  have hdiff_c : ContinuousOn (fun t => φ t - line t) (Icc a b) :=
    hφ_c.sub (fun t _ => (hline_d t).continuousAt.continuousWithinAt)
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ_c.norm.sup (fun t _ => (hline_d t).continuousAt.norm.continuousWithinAt))
  let R' := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right _ _
  have hbd : ∀ t ∈ Icc a b, ‖φ t‖ ≤ R' ∧ ‖line t‖ ≤ R' := fun t ht => by
    have h1 : max ‖φ t‖ ‖line t‖ ≤ R := by
      have hm := hR t ht
      have hnn : 0 ≤ max ‖φ t‖ ‖line t‖ := le_max_of_le_left (norm_nonneg _)
      rwa [Real.norm_eq_abs, abs_of_nonneg hnn] at hm
    exact ⟨(le_max_left _ _).trans (h1.trans (le_max_left _ _)),
           (le_max_right _ _).trans (h1.trans (le_max_left _ _))⟩
  let K : ℝ := |p.1| + |p.2.1| + 2 * R' + 1
  have hright : ∀ t ∈ Icc 0 b, φ t - line t = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := fun t => φ t - line t)
      (f' := fun t => limField p (φ t) - limField p (line t))
      (K := K) (a := 0) (b := b)
      (hdiff_c.mono (Icc_subset_Icc ha le_rfl))
      (fun t ht => by
        have ht_in : t ∈ Icc a b := ⟨ha.trans ht.1, ht.2.le⟩
        have hsub : HasDerivWithinAt (fun s => φ s - line s) (limField p (φ t) - limField p (line t))
            (Icc a b) t := (hode t ht_in).sub (hline_d t).hasDerivWithinAt
        exact hsub.mono_of_mem_nhdsWithin (by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht.2), self_mem_nhdsWithin] with s hs1 hs2
          exact ⟨ht_in.1.trans hs2, hs1.le⟩))
      (by simp [h0, line])
      (fun t ht => by
        have hb' := hbd t ⟨ha.trans ht.1, ht.2.le⟩
        exact limField_is_sub_norm_lip hR'_nn hb'.1 hb'.2)
  have hleft : ∀ t ∈ Icc 0 (-a), φ (-t) - line (-t) = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := fun t => φ (-t) - line (-t))
      (f' := fun t => -(limField p (φ (-t)) - limField p (line (-t))))
      (K := K) (a := 0) (b := -a)
      (hdiff_c.comp continuous_neg.continuousOn fun t ht => ⟨by linarith only [ht.2], by linarith only [ht.1, hb]⟩)
      (fun t ht => by
        have ht_in : -t ∈ Icc a b := ⟨by linarith only [ht.2], by linarith only [ht.1, hb]⟩
        have hsub : HasDerivWithinAt (fun s => φ s - line s) (limField p (φ (-t)) - limField p (line (-t)))
            (Icc a b) (-t) := (hode (-t) ht_in).sub (hline_d (-t)).hasDerivWithinAt
        have hneg : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Ici t) t := (hasDerivAt_neg t).hasDerivWithinAt
        have hmaps : MapsTo (fun s : ℝ => -s) (Ici t ∩ Iio (-a)) (Icc a b) := fun s hs =>
          ⟨by
            have hs2 : s < -a := hs.2
            linarith only [hs2], by
            have hs1 : t ≤ s := hs.1
            linarith only [ht.1, hs1, hb]⟩
        have hcomp := (hsub.scomp t (hneg.mono inter_subset_left) hmaps).mono_of_mem_nhdsWithin
          (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht.2), self_mem_nhdsWithin] with s hs1 hs2
              exact ⟨hs2, hs1⟩)
        simpa [neg_one_smul, Function.comp_def] using hcomp)
      (by simp [h0, line])
      (fun t ht => by
        rw [norm_neg]
        have hb' := hbd (-t) ⟨by linarith only [ht.2], by linarith only [ht.1, hb]⟩
        exact limField_is_sub_norm_lip hR'_nn hb'.1 hb'.2)
  intro t ht
  by_cases ht0 : 0 ≤ t
  · exact sub_eq_zero.mp (hright t ⟨ht0, ht.2⟩)
  · push Not at ht0
    have := hleft (-t) ⟨by linarith only [ht0], by linarith only [ht.1]⟩
    simpa [neg_neg] using sub_eq_zero.mp this

/-- Shared `C^0` and `C^1` bound between `mExact_σ` and `mLim_σ` on a side (`sgn = ±1`). -/
lemma mExact_sub_mLim_bounds {a_c e_c ξ sgn h K_sup C_1 d₀ r_min u_max : ℝ}
    {k l : ℝ} {ϑ : Three → ℝ} {θbar : Plane → ℝ} {W : Three}
    (hsgn : |sgn| = 1) (hh : 0 < h) (hξ : 0 < ξ)
    (hr_min : 1 ≤ r_min) (hu_max : 0 ≤ u_max) (hC_1 : 0 < C_1)
    (hW1 : r_min ≤ sgn * W.1) (hd_le : sgn * h * W.1 ≤ d₀ / 2)
    (hE_in : 1 / (ξ * W.1 ^ 2) ∈ Icc (0 : ℝ) 1) (hu_bd : |W.2.1 / W.1| ≤ u_max)
    (hϑ_cd : ContDiffOn ℝ 1 ϑ (univ ×ˢ (Ioi (0 : ℝ) ×ˢ univ)))
    (hθ_cd : ContDiff ℝ 2 θbar)
    (hsup : ∀ y, y.1 ≤ Real.log d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 → |ϑ y - θbar (y.2.1, y.2.2)| ≤ K_sup * Real.exp y.1)
    (hc1 : ∀ y, y.1 ≤ Real.log (d₀ / 2) → ‖fderiv ℝ (fun z => ϑ z - θbar (z.2.1, z.2.2)) y‖ ≤ C_1 * Real.sqrt (Real.exp y.1))
    (hE_pos : 0 < 1 / (ξ * W.1 ^ 2)) (hd₀ : 0 < d₀) :
    let mEx := fun Q : Three => (k + l - e_c * (Q.2.1 / Q.1)) + ϑ (yCoord sgn h ξ Q)
    let mLm := fun Q : Three => mLim a_c e_c ξ θbar Q.1 Q.2.1
    (a_c = k + l →
      |mEx W - mLm W| ≤ K_sup * (sgn * h * W.1) ∧
      ‖fderiv ℝ mEx W - fderiv ℝ mLm W‖ ≤
        C_1 * Real.sqrt (sgn * h * W.1) * (1 + 2 / ξ + u_max + 1)) := by
  intro mEx mLm ha_eq
  have hW1_pos : 0 < sgn * W.1 := lt_of_lt_of_le (by linarith only [hr_min]) hW1
  have hpos_d : 0 < sgn * h * W.1 := by
    rw [show sgn * h * W.1 = h * (sgn * W.1) by ring]; exact mul_pos hh hW1_pos
  have hdiff_eq : ∀ Q : Three, mEx Q - mLm Q = ϑ (yCoord sgn h ξ Q) - θbar ((yCoord sgn h ξ Q).2.1, (yCoord sgn h ξ Q).2.2) := by
    intro Q; dsimp only [mEx, mLm, mLim, yCoord]; rw [ha_eq]; ring
  have hy_log : (yCoord sgn h ξ W).1 ≤ Real.log (d₀ / 2) := by
    dsimp only [yCoord]; exact Real.log_le_log hpos_d hd_le
  have hy_log' : (yCoord sgn h ξ W).1 ≤ Real.log d₀ :=
    hy_log.trans (Real.log_le_log (half_pos hd₀) (by linarith only [hd₀]))
  have hy_exp : Real.exp (yCoord sgn h ξ W).1 = sgn * h * W.1 := Real.exp_log hpos_d
  constructor
  · rw [hdiff_eq W]
    have h1 := hsup (yCoord sgn h ξ W) hy_log' ⟨hE_pos, hE_in.2⟩
    rwa [hy_exp] at h1
  · have hfd_y := yCoord_hasFDerivAt hsgn hh hξ hW1_pos
    have hopen : IsOpen (univ ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) : Set Three) :=
      isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)
    have hϑ_diff : DifferentiableAt ℝ (fun z : Three => ϑ z - θbar (z.2.1, z.2.2)) (yCoord sgn h ξ W) :=
      ((hϑ_cd.differentiableOn (by norm_num) _ (show yCoord sgn h ξ W ∈ univ ×ˢ (Ioi (0 : ℝ) ×ˢ univ) from ⟨trivial, hE_pos, trivial⟩)).differentiableAt
        (hopen.mem_nhds (show yCoord sgn h ξ W ∈ univ ×ˢ (Ioi (0 : ℝ) ×ˢ univ) from ⟨trivial, hE_pos, trivial⟩))).sub
        ((hθ_cd.differentiable (by norm_num) _).comp _ (differentiableAt_snd.fst.prodMk differentiableAt_snd.snd))
    have hsub_d : HasFDerivAt (fun Q : Three => mEx Q - mLm Q)
        ((fderiv ℝ (fun z : Three => ϑ z - θbar (z.2.1, z.2.2)) (yCoord sgn h ξ W)).comp
          (fderiv ℝ (yCoord sgn h ξ) W)) W := by
      have hc := hϑ_diff.hasFDerivAt.comp W hfd_y
      rw [← hfd_y.fderiv] at hc
      exact hc.congr_of_eventuallyEq (Eventually.of_forall hdiff_eq)
    have hmLm_diff : DifferentiableAt ℝ mLm W := by
      have hr_ne : W.1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hW1_pos; exact lt_irrefl 0 hW1_pos
      have hd1 : DifferentiableAt ℝ (fun Q : Three => Q.2.1 / Q.1) W :=
        hfd_y.differentiableAt.snd.snd
      have hd2 : DifferentiableAt ℝ (fun Q : Three => 1 / (ξ * Q.1 ^ 2)) W :=
        hfd_y.differentiableAt.snd.fst
      exact ((differentiableAt_const a_c).sub ((differentiableAt_const e_c).mul hd1)).add
        ((hθ_cd.differentiable (by norm_num) _).comp W (hd2.prodMk hd1))
    have hmEx_diff : DifferentiableAt ℝ mEx W := by
      have := hsub_d.differentiableAt.add hmLm_diff
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun Q => by change mEx Q = (mEx Q - mLm Q) + mLm Q; ring)
    have hfd_sub : fderiv ℝ mEx W - fderiv ℝ mLm W = fderiv ℝ (fun Q => mEx Q - mLm Q) W :=
      (hmEx_diff.hasFDerivAt.sub hmLm_diff.hasFDerivAt).fderiv.symm
    rw [hfd_sub, hsub_d.fderiv]
    calc ‖(fderiv ℝ (fun z : Three => ϑ z - θbar (z.2.1, z.2.2)) (yCoord sgn h ξ W)).comp
            (fderiv ℝ (yCoord sgn h ξ) W)‖
        ≤ ‖fderiv ℝ (fun z : Three => ϑ z - θbar (z.2.1, z.2.2)) (yCoord sgn h ξ W)‖ *
            ‖fderiv ℝ (yCoord sgn h ξ) W‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C_1 * Real.sqrt (Real.exp (yCoord sgn h ξ W).1)) * (1 + 2 / ξ + u_max + 1) :=
          mul_le_mul (hc1 _ hy_log) (yCoord_fderiv_norm_le hsgn hh hξ hr_min hu_max hW1 hu_bd)
            (norm_nonneg _) (by positivity)
      _ = C_1 * Real.sqrt (sgn * h * W.1) * (1 + 2 / ξ + u_max + 1) := by rw [hy_exp]

/-- Uniform `C^0`, `C^1`, `C^2` bounds for `φ_W` on a compact tube around the limiting lines
`Icc (-R_seg) R_seg` (avoids `ContinuousLinearMap.topologicalSpace` diamond via unit balls). -/
lemma limField_flow_c2_bounds {p₀ : LimParam} {k₀ R_seg T_lim δ_W a_W b_W : ℝ}
    {φ_W : ℝ → LimParam → Three → Three}
    (hR_seg : 0 < R_seg) (hT_lim : 0 < T_lim) (hδ_W : 0 < δ_W)
    (hsub : Icc (-T_lim) T_lim ⊆ Ioo a_W b_W)
    (hφ_cd : ∀ t ∈ Ioo a_W b_W, ∀ r ∈ Icc (-R_seg) R_seg,
      ∀ p ∈ ball p₀ δ_W, ∀ Y ∈ ball (r, (p₀.2.2 / k₀) * r, k₀) δ_W,
        ContDiffAt ℝ ∞ (fun q : ℝ × LimParam × Three => φ_W q.1 q.2.1 q.2.2) (t, p, Y)) :
    ∃ (r_flow M_W M_dW M_d2W : ℝ),
      0 < r_flow ∧ r_flow < δ_W / 2 ∧ 0 < M_W ∧ 0 < M_dW ∧ 0 < M_d2W ∧
      ∀ t ∈ Icc (-T_lim) T_lim, ∀ r ∈ Icc (-R_seg) R_seg,
        ∀ p ∈ closedBall p₀ r_flow, ∀ Y ∈ closedBall (r, (p₀.2.2 / k₀) * r, k₀) r_flow,
          ‖φ_W t p Y‖ ≤ M_W ∧
          ‖fderiv ℝ (φ_W t p) Y‖ ≤ M_dW ∧
          ‖fderiv ℝ (fderiv ℝ (φ_W t p)) Y‖ ≤ M_d2W := by
  let u₀ := p₀.2.2 / k₀
  let r_flow : ℝ := δ_W / 4
  have hr_flow : 0 < r_flow := by dsimp [r_flow]; linarith only [hδ_W]
  have hr_lt : r_flow < δ_W / 2 := by dsimp [r_flow]; linarith only [hδ_W]
  let K_r : Set Three := (fun q : ℝ × Three => (q.1 + q.2.1, u₀ * q.1 + q.2.2.1, k₀ + q.2.2.2)) ''
    (Icc (-R_seg) R_seg ×ˢ closedBall (0 : Three) r_flow)
  let K_all : Set (ℝ × LimParam × Three) := Icc (-T_lim) T_lim ×ˢ (closedBall p₀ r_flow ×ˢ K_r)
  have hK_all_cpct : IsCompact K_all := by
    have hcont : Continuous (fun q : ℝ × Three => (q.1 + q.2.1, u₀ * q.1 + q.2.2.1, k₀ + q.2.2.2)) :=
      (continuous_fst.add continuous_snd.fst).prodMk
        (((continuous_const.mul continuous_fst).add continuous_snd.snd.fst).prodMk
          (continuous_const.add continuous_snd.snd.snd))
    exact isCompact_Icc.prod ((isCompact_closedBall p₀ r_flow).prod
      ((isCompact_Icc.prod (isCompact_closedBall (0 : Three) r_flow)).image hcont))
  have hcd_on : ∀ q ∈ K_all,
      ContDiffAt ℝ ∞ (fun z : ℝ × LimParam × Three => φ_W z.1 z.2.1 z.2.2) q := by
    rintro ⟨t, p, Y⟩ ⟨ht, hp, ⟨⟨r, dY⟩, ⟨hr, hdY⟩, hY_eq⟩⟩
    have hY_in : Y ∈ ball (r, u₀ * r, k₀) δ_W := by
      change (r + dY.1, u₀ * r + dY.2.1, k₀ + dY.2.2) = Y at hY_eq
      rw [← hY_eq, mem_ball, dist_eq_norm]
      have hsub_eq : (r + dY.1, u₀ * r + dY.2.1, k₀ + dY.2.2) - (r, u₀ * r, k₀) = dY := by
        ext <;> dsimp <;> ring
      rw [hsub_eq]
      exact (mem_closedBall_zero_iff.mp hdY).trans_lt (by linarith only [hr_lt, hδ_W])
    have hp_in : p ∈ ball p₀ δ_W :=
      (closedBall_subset_ball (by linarith only [hr_lt, hδ_W])) hp
    exact hφ_cd t (hsub ht) r hr p hp_in Y hY_in
  let Φ : ℝ × LimParam × Three → Three := fun z => φ_W z.1 z.2.1 z.2.2
  have hc0 : ContinuousOn Φ K_all := fun q hq => (hcd_on q hq).continuousAt.continuousWithinAt
  have hB1 : IsCompact (closedBall (0 : Three) 1) := isCompact_closedBall 0 1
  have hc1 : ContinuousOn (fun q : (ℝ × LimParam × Three) × Three =>
      fderiv ℝ Φ q.1 ((0 : ℝ), (0 : LimParam), q.2)) (K_all ×ˢ closedBall (0 : Three) 1) := fun q hq => by
    have hd : ContDiffAt ℝ 1 (fderiv ℝ Φ) q.1 :=
      ((hcd_on q.1 hq.1).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := (1 : ℕ)) (by norm_cast)
    exact ((hd.continuousAt.comp continuousAt_fst).clm_apply
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_snd))).continuousWithinAt
  have hc2 : ContinuousOn (fun q : ((ℝ × LimParam × Three) × Three) × Three =>
      fderiv ℝ (fderiv ℝ Φ) q.1.1 ((0 : ℝ), (0 : LimParam), q.1.2) ((0 : ℝ), (0 : LimParam), q.2))
      ((K_all ×ˢ closedBall (0 : Three) 1) ×ˢ closedBall (0 : Three) 1) := fun q hq => by
    have hd1 : ContDiffAt ℝ 1 (fderiv ℝ Φ) q.1.1 :=
      ((hcd_on q.1.1 hq.1.1).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := (1 : ℕ)) (by norm_cast)
    have hd2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ Φ)) q.1.1 :=
      hd1.fderiv_right (m := (0 : ℕ)) (by norm_cast)
    have hcomp_c : ContinuousAt (fun r : ((ℝ × LimParam × Three) × Three) × Three =>
        fderiv ℝ (fderiv ℝ Φ) r.1.1) q :=
      hd2.continuousAt.comp (f := fun r : ((ℝ × LimParam × Three) × Three) × Three => r.1.1)
        (continuousAt_fst.comp continuousAt_fst)
    exact ((hcomp_c.clm_apply
      (continuousAt_const.prodMk (continuousAt_const.prodMk (continuousAt_snd.comp continuousAt_fst)))).clm_apply
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_snd))).continuousWithinAt
  obtain ⟨M0, hM0⟩ := hK_all_cpct.exists_bound_of_continuousOn hc0
  obtain ⟨M1, hM1⟩ := (hK_all_cpct.prod hB1).exists_bound_of_continuousOn hc1
  obtain ⟨M2, hM2⟩ := ((hK_all_cpct.prod hB1).prod hB1).exists_bound_of_continuousOn hc2
  refine ⟨r_flow, max M0 1, max M1 1, max M2 1, hr_flow, hr_lt, by positivity, by positivity, by positivity, ?_⟩
  intro t ht r hr p hp Y hY
  have hq : (t, p, Y) ∈ K_all := by
    refine ⟨ht, hp, ⟨(r, Y - (r, u₀ * r, k₀)), ⟨hr, ?_⟩, ?_⟩⟩
    · rw [mem_closedBall_zero_iff]; simpa [dist_eq_norm] using hY
    · ext <;> simp
  have hY_ev : ∀ᶠ Z in 𝓝 Y, (t, p, Z) ∈ {z | ContDiffAt ℝ 2 Φ z} := by
    have hcont : Continuous (fun Z : Three => (t, p, Z)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    exact hcont.continuousAt.eventually
      (((hcd_on (t, p, Y) hq).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by norm_num))
  have hfd_eq : ∀ᶠ Z in 𝓝 Y,
      fderiv ℝ (φ_W t p) Z = (fderiv ℝ Φ (t, p, Z)).comp
        ((0 : Three →L[ℝ] ℝ).prod ((0 : Three →L[ℝ] LimParam).prod (ContinuousLinearMap.id ℝ Three))) := by
    filter_upwards [hY_ev] with Z hZ
    have hd := (hZ.differentiableAt (by norm_num)).hasFDerivAt
    have hin : HasFDerivAt (fun W : Three => (t, p, W))
        ((0 : Three →L[ℝ] ℝ).prod ((0 : Three →L[ℝ] LimParam).prod (ContinuousLinearMap.id ℝ Three))) Z :=
      (hasFDerivAt_const t Z).prodMk ((hasFDerivAt_const p Z).prodMk (hasFDerivAt_id Z))
    exact (hd.comp Z hin).fderiv
  have h0_bd : ‖φ_W t p Y‖ ≤ max M0 1 := (hM0 (t, p, Y) hq).trans (le_max_left _ _)
  have h1_bd : ‖fderiv ℝ (φ_W t p) Y‖ ≤ max M1 1 := by
    rw [hfd_eq.self_of_nhds]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp only [hv, norm_zero, mul_zero, norm_le_zero_iff]
      change (fderiv ℝ Φ (t, p, Y)) (0 : ℝ × LimParam × Three) = 0
      exact map_zero _
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Three := ‖v‖⁻¹ • v
      have hu : u ∈ closedBall (0 : Three) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn),
          inv_mul_cancel₀ hvn.ne']
      have hb : ‖(fderiv ℝ Φ (t, p, Y)) (0, 0, u)‖ ≤ max M1 1 :=
        (hM1 ((t, p, Y), u) ⟨hq, hu⟩).trans (le_max_left M1 1)
      have hlin : (fderiv ℝ Φ (t, p, Y)) (0, 0, v) = ‖v‖ • (fderiv ℝ Φ (t, p, Y)) (0, 0, u) := by
        rw [← map_smul]; congr 1; ext <;> simp [u, smul_smul, mul_inv_cancel₀ hvn.ne']
      change ‖(fderiv ℝ Φ (t, p, Y)) (0, 0, v)‖ ≤ _
      rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_pos hvn, mul_comm]
      exact mul_le_mul_of_nonneg_right hb hvn.le
  have h2_bd : ‖fderiv ℝ (fderiv ℝ (φ_W t p)) Y‖ ≤ max M2 1 := by
    let incl : Three →L[ℝ] (ℝ × LimParam × Three) :=
      (0 : Three →L[ℝ] ℝ).prod ((0 : Three →L[ℝ] LimParam).prod (ContinuousLinearMap.id ℝ Three))
    have hfd_eq' : fderiv ℝ (φ_W t p) =ᶠ[𝓝 Y] fun Z => (fderiv ℝ Φ (t, p, Z)).comp incl := hfd_eq
    have hd1 : DifferentiableAt ℝ (fderiv ℝ Φ) (t, p, Y) :=
      (((hcd_on (t, p, Y) hq).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := (1 : ℕ)) (by norm_cast)).differentiableAt (by norm_num)
    have hcomp_d : HasFDerivAt (fun Z : Three => (fderiv ℝ Φ (t, p, Z)).comp incl)
        ((ContinuousLinearMap.compL ℝ Three (ℝ × LimParam × Three) Three).flip incl |>.comp
          ((fderiv ℝ (fderiv ℝ Φ) (t, p, Y)).comp incl)) Y := by
      have hin : HasFDerivAt (fun Z : Three => (t, p, Z)) incl Y :=
        (hasFDerivAt_const t Y).prodMk ((hasFDerivAt_const p Y).prodMk (hasFDerivAt_id Y))
      have hc := hd1.hasFDerivAt.comp Y hin
      exact ((ContinuousLinearMap.compL ℝ Three (ℝ × LimParam × Three) Three).flip incl).hasFDerivAt.comp Y hc
    rw [hfd_eq'.fderiv_eq, hcomp_d.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hev_ap : ((ContinuousLinearMap.compL ℝ Three (ℝ × LimParam × Three) Three).flip incl |>.comp
        ((fderiv ℝ (fderiv ℝ Φ) (t, p, Y)).comp incl)) v w =
        fderiv ℝ (fderiv ℝ Φ) (t, p, Y) (0, 0, v) (0, 0, w) := rfl
    rw [hev_ap]
    by_cases hv : v = 0
    · simp only [hv, norm_zero, mul_zero, zero_mul, norm_le_zero_iff]
      change fderiv ℝ (fderiv ℝ Φ) (t, p, Y) (0 : ℝ × LimParam × Three) (0, 0, w) = 0
      simp only [map_zero, zero_apply]
    by_cases hw : w = 0
    · simp only [hw, norm_zero, mul_zero, norm_le_zero_iff]
      change fderiv ℝ (fderiv ℝ Φ) (t, p, Y) (0, 0, v) (0 : ℝ × LimParam × Three) = 0
      exact map_zero _
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let uv : Three := ‖v‖⁻¹ • v
    let uw : Three := ‖w‖⁻¹ • w
    have huv : uv ∈ closedBall (0 : Three) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
    have huw : uw ∈ closedBall (0 : Three) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
    have hb : ‖fderiv ℝ (fderiv ℝ Φ) (t, p, Y) (0, 0, uv) (0, 0, uw)‖ ≤ max M2 1 :=
      (hM2 (((t, p, Y), uv), uw) ⟨⟨hq, huv⟩, huw⟩).trans (le_max_left M2 1)
    have hlin1 : ((0 : ℝ), (0 : LimParam), v) = ‖v‖ • ((0 : ℝ), (0 : LimParam), uv) := by
      ext <;> simp [uv, smul_smul, mul_inv_cancel₀ hvn.ne']
    have hlin2 : ((0 : ℝ), (0 : LimParam), w) = ‖w‖ • ((0 : ℝ), (0 : LimParam), uw) := by
      ext <;> simp [uw, smul_smul, mul_inv_cancel₀ hwn.ne']
    rw [hlin1, map_smul, ContinuousLinearMap.smul_apply, hlin2, map_smul, smul_smul,
      norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hvn hwn)]
    calc ‖v‖ * ‖w‖ * ‖fderiv ℝ (fderiv ℝ Φ) (t, p, Y) (0, 0, uv) (0, 0, uw)‖
        ≤ ‖v‖ * ‖w‖ * max M2 1 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = max M2 1 * ‖v‖ * ‖w‖ := by ring
  exact ⟨h0_bd, h1_bd, h2_bd⟩

/-- Uniform `C^2` Lipschitz constant for `fderiv ℝ (fun Q : Three => mLim a_c e_c ξ θbar Q.1 Q.2.1)`
on `r_min ≤ sgn * Q.1`, `|Q.2.1 / Q.1| ≤ u_max`, given global `C^2` bounds on `θbar`. -/
lemma mLim_fderiv_lip {a_c e_c ξ sgn r_min u_max B_θ1 B_θ2 : ℝ} {θbar : Plane → ℝ}
    (hsgn : |sgn| = 1) (hξ : 0 < ξ) (hr_min : 1 ≤ r_min) (hu_max : 0 ≤ u_max)
    (hB1 : 0 ≤ B_θ1) (hB2 : 0 ≤ B_θ2)
    (hθ_cd : ContDiff ℝ 2 θbar)
    (hθ_b1 : ∀ p : Plane, ‖fderiv ℝ θbar p‖ ≤ B_θ1)
    (hθ_b2 : ∀ p : Plane, ‖fderiv ℝ (fderiv ℝ θbar) p‖ ≤ B_θ2) :
    let K_g : ℝ := 2 / ξ + u_max + 1
    let K_g' : ℝ := 6 / ξ + 3 * u_max + 2
    let M_m : ℝ := (|e_c| + B_θ1) * K_g + 1
    let L_m : ℝ := (|e_c| + B_θ1) * K_g' + B_θ2 * K_g ^ 2 + 1
    ∀ Q₁ Q₂ : Three,
      r_min ≤ sgn * Q₁.1 → r_min ≤ sgn * Q₂.1 →
      |Q₁.2.1 / Q₁.1| ≤ u_max → |Q₂.2.1 / Q₂.1| ≤ u_max →
      ‖fderiv ℝ (fun Q : Three => mLim a_c e_c ξ θbar Q.1 Q.2.1) Q₁‖ ≤ M_m ∧
      ‖fderiv ℝ (fun Q : Three => mLim a_c e_c ξ θbar Q.1 Q.2.1) Q₁ -
        fderiv ℝ (fun Q : Three => mLim a_c e_c ξ θbar Q.1 Q.2.1) Q₂‖ ≤ L_m * ‖Q₁ - Q₂‖ := by
  let g_fn : Three → Plane := fun Q => (1 / (ξ * Q.1 ^ 2), Q.2.1 / Q.1)
  have hg_d : ∀ Q : Three, Q.1 ≠ 0 →
      HasFDerivAt g_fn
        (((-2 / (ξ * Q.1 ^ 3)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
         ((-(Q.2.1 / Q.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (1 / Q.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) Q := by
    intro Q hQ
    have h1 : HasFDerivAt (fun P : Three => 1 / (ξ * P.1 ^ 2))
        ((-2 / (ξ * Q.1 ^ 3)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) Q := by
      have hd : HasDerivAt (fun x : ℝ => 1 / (ξ * x ^ 2)) (-2 / (ξ * Q.1 ^ 3)) Q.1 := by
        have hp : HasDerivAt (fun x : ℝ => ξ * x ^ 2) (2 * ξ * Q.1) Q.1 := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 2 Q.1).const_mul ξ
        refine (hp.inv (mul_ne_zero hξ.ne' (pow_ne_zero 2 hQ))).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp [one_div]) |>.congr_deriv ?_
        field_simp [hξ.ne', hQ]
      exact (hd.comp_hasFDerivAt Q (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).congr_fderiv rfl
    have h2 : HasFDerivAt (fun P : Three => P.2.1 / P.1)
        ((-(Q.2.1 / Q.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (1 / Q.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) Q := by
      have hinv : HasFDerivAt (fun P : Three => P.1⁻¹) ((-(Q.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) Q :=
        ((hasDerivAt_inv hQ).comp_hasFDerivAt Q (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).congr_fderiv rfl
      have hm := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := Q)).mul hinv
      refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun P => by simp [div_eq_mul_inv])).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro ⟨vr, vZ, vM⟩
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [hQ]
    exact h1.prodMk h2
  have hm_fd : ∀ Q : Three, Q.1 ≠ 0 →
      let du : Three →L[ℝ] ℝ := (-(Q.2.1 / Q.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (1 / Q.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      let dE : Three →L[ℝ] ℝ := (-2 / (ξ * Q.1 ^ 3)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
      fderiv ℝ (fun P : Three => mLim a_c e_c ξ θbar P.1 P.2.1) Q =
        (-e_c) • du + (fderiv ℝ θbar (g_fn Q)).comp (dE.prod du) := fun Q hQ => by
    have h1 := (hg_d Q hQ)
    have h2 : HasFDerivAt (fun P : Three => a_c - e_c * (P.2.1 / P.1))
        ((-e_c) • ((-(Q.2.1 / Q.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (1 / Q.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) Q := by
      have hu := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := g_fn Q)).comp Q h1
      have hlin := (hasFDerivAt_const a_c Q).sub (hu.const_mul e_c)
      refine hlin.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro ⟨vr, vZ, vM⟩
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply, neg_smul,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.prod_apply, smul_eq_mul]
      ring
    have h3 := ((hθ_cd.differentiable (by norm_num) (g_fn Q)).hasFDerivAt).comp Q h1
    exact (h2.add h3).fderiv
  let K_g : ℝ := 2 / ξ + u_max + 1
  let K_g' : ℝ := 6 / ξ + 3 * u_max + 2
  let M_m : ℝ := (|e_c| + B_θ1) * K_g + 1
  let L_m : ℝ := (|e_c| + B_θ1) * K_g' + B_θ2 * K_g ^ 2 + 1
  have hK_g : 0 < K_g := by dsimp [K_g]; positivity
  have hK_g' : 0 < K_g' := by dsimp [K_g']; positivity
  intro K_g_ K_g'_ M_m_ L_m_ Q₁ Q₂ h1 h2 hu1 hu2
  have hr1_abs : 1 ≤ |Q₁.1| := by
    have h := h1.trans (le_abs_self _); rw [abs_mul, hsgn, one_mul] at h; exact hr_min.trans h
  have hr2_abs : 1 ≤ |Q₂.1| := by
    have h := h2.trans (le_abs_self _); rw [abs_mul, hsgn, one_mul] at h; exact hr_min.trans h
  have hr1_ne : Q₁.1 ≠ 0 := abs_pos.mp (by linarith only [hr1_abs])
  have hr2_ne : Q₂.1 ≠ 0 := abs_pos.mp (by linarith only [hr2_abs])
  have hsame_sign : sgn * Q₁.1 > 0 ∧ sgn * Q₂.1 > 0 :=
    ⟨by linarith only [hr_min, h1], by linarith only [hr_min, h2]⟩
  have hprod_pos : 0 < Q₁.1 * Q₂.1 := by
    have hsgn_sq : sgn ^ 2 = 1 := by
      have h := congrArg (fun x : ℝ => x ^ 2) hsgn
      rw [sq_abs, one_pow] at h; exact h
    have hp := mul_pos hsame_sign.1 hsame_sign.2
    have heq : (sgn * Q₁.1) * (sgn * Q₂.1) = Q₁.1 * Q₂.1 := by
      calc (sgn * Q₁.1) * (sgn * Q₂.1) = sgn ^ 2 * (Q₁.1 * Q₂.1) := by ring
        _ = Q₁.1 * Q₂.1 := by rw [hsgn_sq, one_mul]
    linarith only [hp, heq]
  -- Bound `fderiv mLim` at `Q₁`.
  have hg_norm_le : ∀ Q : Three, 1 ≤ |Q.1| → |Q.2.1 / Q.1| ≤ u_max →
      ‖((-2 / (ξ * Q.1 ^ 3)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
       ((-(Q.2.1 / Q.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (1 / Q.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))‖ ≤ K_g := by
    intro Q hQa huQ
    have hQp : 0 < |Q.1| := by linarith only [hQa]
    refine ContinuousLinearMap.opNorm_le_bound _ hK_g.le fun ⟨vr, vZ, vM⟩ => ?_
    have hvr : |vr| ≤ ‖((vr, vZ, vM) : Three)‖ := norm_fst_le ((vr, vZ, vM) : Three)
    have hvZ : |vZ| ≤ ‖((vr, vZ, vM) : Three)‖ := (norm_fst_le ((vr, vZ, vM) : Three).2).trans (norm_snd_le ((vr, vZ, vM) : Three))
    have hnn : 0 ≤ ‖((vr, vZ, vM) : Three)‖ := norm_nonneg _
    have hξn : 0 ≤ 2 / ξ := div_nonneg two_pos.le hξ.le
    refine max_le ?_ ?_
    · change |(-2 / (ξ * Q.1 ^ 3)) * vr| ≤ _
      rw [abs_mul, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num, abs_mul, abs_of_pos hξ, abs_pow]
      have h3 : 2 / (ξ * |Q.1| ^ 3) ≤ 2 / ξ := div_le_div_of_nonneg_left two_pos.le hξ
        (by nlinarith only [one_le_pow₀ hQa (n := 3), hξ])
      calc (2 / (ξ * |Q.1| ^ 3)) * |vr| ≤ (2 / ξ) * ‖((vr, vZ, vM) : Three)‖ :=
            mul_le_mul h3 hvr (abs_nonneg _) hξn
        _ ≤ K_g * ‖((vr, vZ, vM) : Three)‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [K_g]; linarith only [hu_max]) hnn
    · change |-(Q.2.1 / Q.1 ^ 2) * vr + (1 / Q.1) * vZ| ≤ _
      have ht : |-(Q.2.1 / Q.1 ^ 2) * vr + (1 / Q.1) * vZ| ≤ |Q.2.1 / Q.1 ^ 2| * |vr| + |1 / Q.1| * |vZ| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_neg, abs_mul])
      have hq1 : |Q.2.1 / Q.1 ^ 2| ≤ u_max := by
        have : |Q.2.1 / Q.1 ^ 2| = |Q.2.1 / Q.1| / |Q.1| := by rw [abs_div, abs_div, abs_pow]; field_simp
        rw [this]; exact (div_le_self (abs_nonneg _) hQa).trans huQ
      have hq2 : |1 / Q.1| ≤ 1 := by rw [abs_div, abs_one, div_le_one hQp]; exact hQa
      calc _ ≤ |Q.2.1 / Q.1 ^ 2| * |vr| + |1 / Q.1| * |vZ| := ht
        _ ≤ u_max * ‖((vr, vZ, vM) : Three)‖ + 1 * ‖((vr, vZ, vM) : Three)‖ :=
            add_le_add (mul_le_mul hq1 hvr (abs_nonneg _) hu_max) (mul_le_mul hq2 hvZ (abs_nonneg _) zero_le_one)
        _ = (u_max + 1) * ‖((vr, vZ, vM) : Three)‖ := by ring
        _ ≤ K_g * ‖((vr, vZ, vM) : Three)‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [K_g]; linarith only [hξn]) hnn
  have hM_bd : ‖fderiv ℝ (fun P : Three => mLim a_c e_c ξ θbar P.1 P.2.1) Q₁‖ ≤ M_m := by
    rw [hm_fd Q₁ hr1_ne]
    let d1 := hg_norm_le Q₁ hr1_abs hu1
    have hdu1 : ‖(-(Q₁.2.1 / Q₁.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (1 / Q₁.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))‖ ≤ K_g :=
      (ContinuousLinearMap.opNorm_le_bound _ hK_g.le fun v => (norm_snd_le _).trans (ContinuousLinearMap.le_opNorm _ v |>.trans (mul_le_mul_of_nonneg_right d1 (norm_nonneg _))))
    have h1 : ‖(-e_c) • ((-(Q₁.2.1 / Q₁.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (1 / Q₁.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))‖ ≤ |e_c| * K_g := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]; exact mul_le_mul_of_nonneg_left hdu1 (abs_nonneg _)
    have h2 : ‖(fderiv ℝ θbar (g_fn Q₁)).comp _‖ ≤ B_θ1 * K_g :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hθ_b1 _) d1 (norm_nonneg _) hB1)
    calc _ ≤ |e_c| * K_g + B_θ1 * K_g := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ M_m := by dsimp [M_m]; linarith
  -- Bound difference `‖fderiv mLim Q₁ - fderiv mLim Q₂‖ ≤ L_m * ‖Q₁ - Q₂‖` along the segment `[Q₁, Q₂]`.
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      let Q := (1 - t) • Q₁ + t • Q₂
      1 ≤ |Q.1| ∧ |Q.2.1 / Q.1| ≤ u_max := fun t ht => by
    have h1t : 0 ≤ 1 - t := by linarith only [ht.2]
    have hQ1_ge : r_min ≤ sgn * ((1 - t) • Q₁ + t • Q₂).1 := by
      change r_min ≤ sgn * ((1 - t) * Q₁.1 + t * Q₂.1)
      have : sgn * ((1 - t) * Q₁.1 + t * Q₂.1) = (1 - t) * (sgn * Q₁.1) + t * (sgn * Q₂.1) := by ring
      rw [this]; nlinarith only [h1t, ht.1, h1, h2]
    have hQa : 1 ≤ |((1 - t) • Q₁ + t • Q₂).1| := by
      have := hQ1_ge.trans (le_abs_self _); rw [abs_mul, hsgn, one_mul] at this; exact hr_min.trans this
    have hQu : |((1 - t) • Q₁ + t • Q₂).2.1 / ((1 - t) • Q₁ + t • Q₂).1| ≤ u_max := by
      have hs1 : 0 < sgn * Q₁.1 := by linarith only [hr_min, h1]
      have hs2 : 0 < sgn * Q₂.1 := by linarith only [hr_min, h2]
      have hss : 0 < sgn * ((1 - t) * Q₁.1 + t * Q₂.1) := by
        change r_min ≤ sgn * ((1 - t) * Q₁.1 + t * Q₂.1) at hQ1_ge
        linarith only [hr_min, hQ1_ge]
      have hQ_ne : (1 - t) * Q₁.1 + t * Q₂.1 ≠ 0 := fun h0 => by
        have : sgn * ((1 - t) * Q₁.1 + t * Q₂.1) = 0 := by rw [h0, mul_zero]
        linarith only [this, hss]
      have hnum : |sgn * ((1 - t) * Q₁.2.1 + t * Q₂.2.1)| ≤ u_max * (sgn * ((1 - t) * Q₁.1 + t * Q₂.1)) := by
        have hb1 : |sgn * Q₁.2.1| ≤ u_max * (sgn * Q₁.1) := by
          have h0 : |Q₁.2.1| / |Q₁.1| ≤ u_max := by rw [← abs_div]; exact hu1
          have h := (div_le_iff₀ (abs_pos.mpr hr1_ne)).mp h0
          rw [abs_mul, hsgn, one_mul]
          have ha : |Q₁.1| = sgn * Q₁.1 := by rw [← abs_of_pos hs1, abs_mul, hsgn, one_mul]
          rw [ha] at h; exact h
        have hb2 : |sgn * Q₂.2.1| ≤ u_max * (sgn * Q₂.1) := by
          have h0 : |Q₂.2.1| / |Q₂.1| ≤ u_max := by rw [← abs_div]; exact hu2
          have h := (div_le_iff₀ (abs_pos.mpr hr2_ne)).mp h0
          rw [abs_mul, hsgn, one_mul]
          have ha : |Q₂.1| = sgn * Q₂.1 := by rw [← abs_of_pos hs2, abs_mul, hsgn, one_mul]
          rw [ha] at h; exact h
        calc |sgn * ((1 - t) * Q₁.2.1 + t * Q₂.2.1)|
            = |(1 - t) * (sgn * Q₁.2.1) + t * (sgn * Q₂.2.1)| := by congr 1; ring
          _ ≤ (1 - t) * |sgn * Q₁.2.1| + t * |sgn * Q₂.2.1| := by
              have h1 := abs_add_le ((1 - t) * (sgn * Q₁.2.1)) (t * (sgn * Q₂.2.1))
              rw [abs_mul ((1 - t)), abs_of_nonneg h1t, abs_mul t, abs_of_nonneg ht.1] at h1
              exact h1
          _ ≤ (1 - t) * (u_max * (sgn * Q₁.1)) + t * (u_max * (sgn * Q₂.1)) :=
              add_le_add (mul_le_mul_of_nonneg_left hb1 h1t) (mul_le_mul_of_nonneg_left hb2 ht.1)
          _ = u_max * (sgn * ((1 - t) * Q₁.1 + t * Q₂.1)) := by ring
      have heq_abs : |((1 - t) * Q₁.2.1 + t * Q₂.2.1) / ((1 - t) * Q₁.1 + t * Q₂.1)| =
          |sgn * ((1 - t) * Q₁.2.1 + t * Q₂.2.1)| / (sgn * ((1 - t) * Q₁.1 + t * Q₂.1)) := by
        rw [abs_div, abs_mul, hsgn, one_mul, ← abs_of_pos hss, abs_mul, hsgn, one_mul]
      change |((1 - t) * Q₁.2.1 + t * Q₂.2.1) / ((1 - t) * Q₁.1 + t * Q₂.1)| ≤ u_max
      rw [heq_abs, div_le_iff₀ hss]; exact hnum
    exact ⟨hQa, hQu⟩
  -- Bound `‖g_fn Q₁ - g_fn Q₂‖ ≤ K_g * ‖Q₁ - Q₂‖` via MVT on the segment.
  have hg_lip : ‖g_fn Q₁ - g_fn Q₂‖ ≤ K_g * ‖Q₁ - Q₂‖ := by
    let seg := fun t : ℝ => (1 - t) • Q₁ + t • Q₂
    have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => g_fn (seg s))
        ((fderiv ℝ g_fn (seg t)) (Q₂ - Q₁)) t := fun t ht => by
      have hne : (seg t).1 ≠ 0 := abs_pos.mp (by linarith only [(hseg t ht).1])
      have hs : HasDerivAt seg (Q₂ - Q₁) t := by
        have h1' : HasDerivAt (fun s : ℝ => (1 - s) • Q₁) (-Q₁) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const Q₁
        have h2' : HasDerivAt (fun s : ℝ => s • Q₂) Q₂ t := by
          simpa using (hasDerivAt_id' t).smul_const Q₂
        exact (h1'.add h2').congr_deriv (by abel)
      have hc := (hg_d (seg t) hne).comp_hasDerivAt t hs
      rwa [← (hg_d (seg t) hne).fderiv] at hc
    have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => g_fn (seg s))
      (f' := fun t => (fderiv ℝ g_fn (seg t)) (Q₂ - Q₁))
      (fun t ht => (hdiff t ht).hasDerivWithinAt)
      (fun t ht => by
        have hne : (seg t).1 ≠ 0 := abs_pos.mp (by linarith only [(hseg t ht).1])
        have hgn : ‖fderiv ℝ g_fn (seg t)‖ ≤ K_g := by
          rw [(hg_d (seg t) hne).fderiv]
          exact hg_norm_le (seg t) (hseg t ht).1 (hseg t ht).2
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hgn (norm_nonneg _)))
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simpa [seg, norm_sub_rev, sub_zero] using h1
  -- Bound `‖fderiv θbar (g_fn Q₁) - fderiv θbar (g_fn Q₂)‖ ≤ B_θ2 * K_g * ‖Q₁ - Q₂‖`.
  have hθd_lip : ‖fderiv ℝ θbar (g_fn Q₁) - fderiv ℝ θbar (g_fn Q₂)‖ ≤ B_θ2 * K_g * ‖Q₁ - Q₂‖ := by
    have h1 := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun p _ => ((hθ_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) p).hasFDerivAt.hasFDerivWithinAt)
      (fun p _ => hθ_b2 p) (mem_univ (g_fn Q₂)) (mem_univ (g_fn Q₁))
    calc ‖fderiv ℝ θbar (g_fn Q₁) - fderiv ℝ θbar (g_fn Q₂)‖
        ≤ B_θ2 * ‖g_fn Q₁ - g_fn Q₂‖ := h1
      _ ≤ B_θ2 * (K_g * ‖Q₁ - Q₂‖) := mul_le_mul_of_nonneg_left hg_lip hB2
      _ = B_θ2 * K_g * ‖Q₁ - Q₂‖ := by ring
  -- Bound difference of `dE` and `du` directly using `1 ≤ |Q₁.1|, |Q₂.1|` and same sign.
  have h1r : |1 / Q₁.1 - 1 / Q₂.1| ≤ ‖Q₁ - Q₂‖ := by
    have : 1 / Q₁.1 - 1 / Q₂.1 = (Q₂.1 - Q₁.1) / (Q₁.1 * Q₂.1) := by field_simp [hr1_ne, hr2_ne]
    rw [this, abs_div, abs_sub_comm, abs_mul]
    exact (div_le_self (abs_nonneg _) (by nlinarith only [hr1_abs, hr2_abs])).trans (norm_fst_le (Q₁ - Q₂))
  have h2r : |-2 / (ξ * Q₁.1 ^ 3) - -2 / (ξ * Q₂.1 ^ 3)| ≤ (6 / ξ) * ‖Q₁ - Q₂‖ := by
    have heq : -2 / (ξ * Q₁.1 ^ 3) - -2 / (ξ * Q₂.1 ^ 3) =
        (2 / ξ) * ((Q₁.1 - Q₂.1) * (Q₁.1 ^ 2 + Q₁.1 * Q₂.1 + Q₂.1 ^ 2) / (Q₁.1 ^ 3 * Q₂.1 ^ 3)) := by
      field_simp [hξ.ne', hr1_ne, hr2_ne]; ring
    rw [heq, abs_mul, abs_of_pos (div_pos two_pos hξ), abs_div, abs_mul, abs_mul, abs_pow, abs_pow]
    have hfrac : |Q₁.1 ^ 2 + Q₁.1 * Q₂.1 + Q₂.1 ^ 2| / (|Q₁.1| ^ 3 * |Q₂.1| ^ 3) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have ht : |Q₁.1 ^ 2 + Q₁.1 * Q₂.1 + Q₂.1 ^ 2| ≤ |Q₁.1| ^ 2 + |Q₁.1| * |Q₂.1| + |Q₂.1| ^ 2 := by
        calc _ ≤ |Q₁.1 ^ 2 + Q₁.1 * Q₂.1| + |Q₂.1 ^ 2| := abs_add_le _ _
          _ ≤ (|Q₁.1 ^ 2| + |Q₁.1 * Q₂.1|) + |Q₂.1 ^ 2| := add_le_add (abs_add_le _ _) le_rfl
          _ = _ := by rw [abs_pow, abs_mul, abs_pow]
      have ha1 : |Q₁.1| ^ 2 ≤ |Q₁.1| ^ 3 * |Q₂.1| ^ 3 :=
        (by nlinarith only [hr1_abs, sq_nonneg |Q₁.1|] : |Q₁.1| ^ 2 ≤ |Q₁.1| ^ 3).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr2_abs))
      have ha2 : |Q₁.1| * |Q₂.1| ≤ |Q₁.1| ^ 3 * |Q₂.1| ^ 3 := by
        have h1' : |Q₁.1| ≤ |Q₁.1| ^ 3 := by nlinarith only [hr1_abs, sq_nonneg |Q₁.1|]
        have h2' : |Q₂.1| ≤ |Q₂.1| ^ 3 := by nlinarith only [hr2_abs, sq_nonneg |Q₂.1|]
        exact mul_le_mul h1' h2' (by positivity) (by positivity)
      have ha3 : |Q₂.1| ^ 2 ≤ |Q₁.1| ^ 3 * |Q₂.1| ^ 3 :=
        (by nlinarith only [hr2_abs, sq_nonneg |Q₂.1|] : |Q₂.1| ^ 2 ≤ |Q₂.1| ^ 3).trans
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr1_abs))
      linarith only [ht, ha1, ha2, ha3]
    calc (2 / ξ) * (|Q₁.1 - Q₂.1| * |Q₁.1 ^ 2 + Q₁.1 * Q₂.1 + Q₂.1 ^ 2| / (|Q₁.1| ^ 3 * |Q₂.1| ^ 3))
        = (2 / ξ) * |Q₁.1 - Q₂.1| * (|Q₁.1 ^ 2 + Q₁.1 * Q₂.1 + Q₂.1 ^ 2| / (|Q₁.1| ^ 3 * |Q₂.1| ^ 3)) := by ring
      _ ≤ (2 / ξ) * ‖Q₁ - Q₂‖ * 3 := mul_le_mul
          (mul_le_mul_of_nonneg_left (norm_fst_le (Q₁ - Q₂)) (div_nonneg two_pos.le hξ.le))
          hfrac (by positivity) (by positivity)
      _ = (6 / ξ) * ‖Q₁ - Q₂‖ := by ring
  have h3r : |-(Q₁.2.1 / Q₁.1 ^ 2) - -(Q₂.2.1 / Q₂.1 ^ 2)| ≤ (3 * u_max + 1) * ‖Q₁ - Q₂‖ := by
    have heq : -(Q₁.2.1 / Q₁.1 ^ 2) - -(Q₂.2.1 / Q₂.1 ^ 2) =
        -((Q₁.2.1 - Q₂.2.1) / Q₁.1 ^ 2) + (Q₂.2.1 / Q₂.1) * ((Q₁.1 - Q₂.1) * (Q₁.1 + Q₂.1) / (Q₁.1 ^ 2 * Q₂.1)) := by
      field_simp [hr1_ne, hr2_ne]; ring
    rw [heq]
    have ht1 : |-((Q₁.2.1 - Q₂.2.1) / Q₁.1 ^ 2)| ≤ ‖Q₁ - Q₂‖ := by
      rw [abs_neg, abs_div, abs_pow]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ hr1_abs)).trans
        (by simpa [Real.norm_eq_abs] using (norm_fst_le (Q₁ - Q₂).2).trans (norm_snd_le (Q₁ - Q₂)))
    have ht2 : |(Q₂.2.1 / Q₂.1) * ((Q₁.1 - Q₂.1) * (Q₁.1 + Q₂.1) / (Q₁.1 ^ 2 * Q₂.1))| ≤ 2 * u_max * ‖Q₁ - Q₂‖ := by
      rw [abs_mul, abs_div, abs_div, abs_mul, abs_mul, abs_pow]
      have hf : |Q₁.1 + Q₂.1| / (|Q₁.1| ^ 2 * |Q₂.1|) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hsum := abs_add_le Q₁.1 Q₂.1
        have ha1 : |Q₁.1| ≤ |Q₁.1| ^ 2 * |Q₂.1| := by nlinarith only [hr1_abs, hr2_abs]
        have ha2 : |Q₂.1| ≤ |Q₁.1| ^ 2 * |Q₂.1| := by nlinarith only [hr1_abs, hr2_abs, one_le_pow₀ hr1_abs (n := 2)]
        linarith only [hsum, ha1, ha2]
      calc (|Q₂.2.1| / |Q₂.1|) * (|Q₁.1 - Q₂.1| * |Q₁.1 + Q₂.1| / (|Q₁.1| ^ 2 * |Q₂.1|))
          = |Q₂.2.1 / Q₂.1| * |Q₁.1 - Q₂.1| * (|Q₁.1 + Q₂.1| / (|Q₁.1| ^ 2 * |Q₂.1|)) := by rw [abs_div]; ring
        _ ≤ u_max * ‖Q₁ - Q₂‖ * 2 := mul_le_mul
            (mul_le_mul hu2 (norm_fst_le (Q₁ - Q₂)) (abs_nonneg _) hu_max) hf (by positivity) (by positivity)
        _ = 2 * u_max * ‖Q₁ - Q₂‖ := by ring
    calc _ ≤ |-((Q₁.2.1 - Q₂.2.1) / Q₁.1 ^ 2)| + _ := abs_add_le _ _
      _ ≤ ‖Q₁ - Q₂‖ + 2 * u_max * ‖Q₁ - Q₂‖ := add_le_add ht1 ht2
      _ ≤ (3 * u_max + 1) * ‖Q₁ - Q₂‖ := by nlinarith only [hu_max, norm_nonneg (Q₁ - Q₂)]
  have hdg_lip : ‖fderiv ℝ g_fn Q₁ - fderiv ℝ g_fn Q₂‖ ≤ K_g' * ‖Q₁ - Q₂‖ := by
    rw [(hg_d Q₁ hr1_ne).fderiv, (hg_d Q₂ hr2_ne).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨vr, vZ, vM⟩ => ?_
    have hvr : |vr| ≤ ‖((vr, vZ, vM) : Three)‖ := norm_fst_le ((vr, vZ, vM) : Three)
    have hvZ : |vZ| ≤ ‖((vr, vZ, vM) : Three)‖ := (norm_fst_le ((vr, vZ, vM) : Three).2).trans (norm_snd_le ((vr, vZ, vM) : Three))
    have hnn : 0 ≤ ‖((vr, vZ, vM) : Three)‖ := norm_nonneg _
    refine max_le ?_ ?_
    · change |(-2 / (ξ * Q₁.1 ^ 3)) * vr - (-2 / (ξ * Q₂.1 ^ 3)) * vr| ≤ _
      rw [← sub_mul, abs_mul]
      calc _ ≤ (6 / ξ) * ‖Q₁ - Q₂‖ * ‖((vr, vZ, vM) : Three)‖ := mul_le_mul h2r hvr (abs_nonneg _) (by positivity)
        _ ≤ K_g' * ‖Q₁ - Q₂‖ * ‖((vr, vZ, vM) : Three)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [K_g']; linarith [hu_max]) (norm_nonneg _)) hnn
    · change |(-(Q₁.2.1 / Q₁.1 ^ 2) * vr + (1 / Q₁.1) * vZ) - (-(Q₂.2.1 / Q₂.1 ^ 2) * vr + (1 / Q₂.1) * vZ)| ≤ _
      have hsp : (-(Q₁.2.1 / Q₁.1 ^ 2) * vr + (1 / Q₁.1) * vZ) - (-(Q₂.2.1 / Q₂.1 ^ 2) * vr + (1 / Q₂.1) * vZ) =
          (-(Q₁.2.1 / Q₁.1 ^ 2) - -(Q₂.2.1 / Q₂.1 ^ 2)) * vr + (1 / Q₁.1 - 1 / Q₂.1) * vZ := by ring
      rw [hsp]
      have hξn : 0 ≤ 6 / ξ := div_nonneg (by norm_num) hξ.le
      calc _ ≤ |-(Q₁.2.1 / Q₁.1 ^ 2) - -(Q₂.2.1 / Q₂.1 ^ 2)| * |vr| + |1 / Q₁.1 - 1 / Q₂.1| * |vZ| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (3 * u_max + 1) * ‖Q₁ - Q₂‖ * ‖((vr, vZ, vM) : Three)‖ + ‖Q₁ - Q₂‖ * ‖((vr, vZ, vM) : Three)‖ :=
            add_le_add (mul_le_mul h3r hvr (abs_nonneg _) (by positivity))
              (mul_le_mul h1r hvZ (abs_nonneg _) (norm_nonneg _))
        _ = (3 * u_max + 2) * ‖Q₁ - Q₂‖ * ‖((vr, vZ, vM) : Three)‖ := by ring
        _ ≤ K_g' * ‖Q₁ - Q₂‖ * ‖((vr, vZ, vM) : Three)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [K_g']; linarith [hξn]) (norm_nonneg _)) hnn
  have hdu_lip : ‖((-(Q₁.2.1 / Q₁.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (1 / Q₁.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) -
      ((-(Q₂.2.1 / Q₂.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (1 / Q₂.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))‖ ≤
      K_g' * ‖Q₁ - Q₂‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      have h := (norm_snd_le (fderiv ℝ g_fn Q₁ v - fderiv ℝ g_fn Q₂ v)).trans
        ((ContinuousLinearMap.le_opNorm (fderiv ℝ g_fn Q₁ - fderiv ℝ g_fn Q₂) v).trans
          (mul_le_mul_of_nonneg_right hdg_lip (norm_nonneg v)))
      rw [(hg_d Q₁ hr1_ne).fderiv, (hg_d Q₂ hr2_ne).fderiv] at h
      exact h
  have hL_bd : ‖fderiv ℝ (fun P : Three => mLim a_c e_c ξ θbar P.1 P.2.1) Q₁ -
      fderiv ℝ (fun P : Three => mLim a_c e_c ξ θbar P.1 P.2.1) Q₂‖ ≤ L_m * ‖Q₁ - Q₂‖ := by
    rw [hm_fd Q₁ hr1_ne, hm_fd Q₂ hr2_ne]
    let D1 := fderiv ℝ g_fn Q₁
    let D2 := fderiv ℝ g_fn Q₂
    let L1 := fderiv ℝ θbar (g_fn Q₁)
    let L2 := fderiv ℝ θbar (g_fn Q₂)
    have hsplit_θ : ‖L1.comp D1 - L2.comp D2‖ ≤ (B_θ2 * K_g ^ 2 + B_θ1 * K_g') * ‖Q₁ - Q₂‖ := by
      have heq : L1.comp D1 - L2.comp D2 = (L1 - L2).comp D1 + L2.comp (D1 - D2) := by
        apply ContinuousLinearMap.ext; intro v; simp [ContinuousLinearMap.comp_apply]
      rw [heq]
      have hD1_n : ‖D1‖ ≤ K_g := by rw [show D1 = _ from (hg_d Q₁ hr1_ne).fderiv]; exact hg_norm_le Q₁ hr1_abs hu1
      have h1' : ‖(L1 - L2).comp D1‖ ≤ (B_θ2 * K_g * ‖Q₁ - Q₂‖) * K_g :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hθd_lip hD1_n (norm_nonneg _) (by positivity))
      have h2' : ‖L2.comp (D1 - D2)‖ ≤ B_θ1 * (K_g' * ‖Q₁ - Q₂‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hθ_b1 _) hdg_lip (norm_nonneg _) hB1)
      have htri := (norm_add_le _ _).trans (add_le_add h1' h2')
      linarith only [htri]
    have hlin_sub : ‖(-e_c) • ((-(Q₁.2.1 / Q₁.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (1 / Q₁.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) -
        (-e_c) • ((-(Q₂.2.1 / Q₂.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (1 / Q₂.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))‖ ≤
        |e_c| * K_g' * ‖Q₁ - Q₂‖ := by
      have hsm_eq : (-e_c) • ((-(Q₁.2.1 / Q₁.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (1 / Q₁.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) -
        (-e_c) • ((-(Q₂.2.1 / Q₂.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (1 / Q₂.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) =
        (-e_c) • (((-(Q₁.2.1 / Q₁.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (1 / Q₁.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) -
        ((-(Q₂.2.1 / Q₂.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (1 / Q₂.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) := by
        rw [smul_sub]
      rw [hsm_eq, norm_smul, Real.norm_eq_abs, abs_neg]
      calc |e_c| * ‖_‖ ≤ |e_c| * (K_g' * ‖Q₁ - Q₂‖) := mul_le_mul_of_nonneg_left hdu_lip (abs_nonneg _)
        _ = |e_c| * K_g' * ‖Q₁ - Q₂‖ := by ring
    have hL_eq : L_m = (|e_c| + B_θ1) * K_g' + B_θ2 * K_g ^ 2 + 1 := rfl
    have hsplit_all :
        ((-e_c) • ((-(Q₁.2.1 / Q₁.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
            (1 / Q₁.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) +
          (fderiv ℝ θbar (g_fn Q₁)).comp (fderiv ℝ g_fn Q₁)) -
        ((-e_c) • ((-(Q₂.2.1 / Q₂.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
            (1 / Q₂.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) +
          (fderiv ℝ θbar (g_fn Q₂)).comp (fderiv ℝ g_fn Q₂)) =
        ((-e_c) • ((-(Q₁.2.1 / Q₁.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
            (1 / Q₁.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) -
          (-e_c) • ((-(Q₂.2.1 / Q₂.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
            (1 / Q₂.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) +
        (L1.comp D1 - L2.comp D2) := by
      dsimp only [L1, L2, D1, D2]; abel
    have h1' : ‖((-e_c) • ((-(Q₁.2.1 / Q₁.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (1 / Q₁.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) -
        (-e_c) • ((-(Q₂.2.1 / Q₂.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (1 / Q₂.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) +
      (L1.comp D1 - L2.comp D2)‖ ≤
      |e_c| * K_g' * ‖Q₁ - Q₂‖ + (B_θ2 * K_g ^ 2 + B_θ1 * K_g') * ‖Q₁ - Q₂‖ :=
      (norm_add_le _ _).trans (add_le_add hlin_sub hsplit_θ)
    have hrw1 := (hg_d Q₁ hr1_ne).fderiv
    have hrw2 := (hg_d Q₂ hr2_ne).fderiv
    rw [← hrw1, ← hrw2, hsplit_all]
    calc _ ≤ (|e_c| * K_g' + (B_θ2 * K_g ^ 2 + B_θ1 * K_g')) * ‖Q₁ - Q₂‖ := by linarith only [h1']
      _ ≤ L_m * ‖Q₁ - Q₂‖ := mul_le_mul_of_nonneg_right (by linarith only [hL_eq]) (norm_nonneg _)
  exact ⟨hM_bd, hL_bd⟩

end Passage24.Proof
