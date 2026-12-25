module

public import Passage24.Proof.CentralPullback

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.ODE.Gronwall

/-!
# Construction of `CentralData` (Theorem 2.4)

Layer 3e of the proof of Theorem 2.4 (`CentralPullbackBuild.lean`):
1. Chooses a uniform matching time `T_match` with `T_cut = T_match - R₀ - 3 ≥ max 2 T_min`
   so every parameter `μ ∈ ball μ₀ δ_c` satisfies `lim_pullback_jacobian`.
2. Builds the limiting tube flow `φ_W` via `exists_limField_tube_flow` and uniform `C^2`
   bounds `(r_flow, M_W, M_dW, M_d2W)` via `limField_flow_c2_bounds`.
3. Applies `lim_pullback_jacobian` at each `μ ∈ ball μ₀ δ_c` using `φ_W_line_param` to get
   a single uniform explicit `C_inv > 0`.
4. Constructs `RescaledStepData` via `exists_rescaled_steps`, compares `(F_L, F_R)` and its
   spatial Jacobian against `(F_L^0, F_R^0)` at the same `μ` via `discrete_flow_approx`,
   `flow_variational_ode_clm`, `mExact_sub_mLim_bounds`, and `mLim_fderiv_lip`.
5. Applies `banach_2d_implicit`, `c1_implicit_curve`, `G.L_exact`, `G.R_surj`, `G.R_exact`,
   `I.Fh_Gh`, and `I.Gh_Fh` to export `exists_central_data`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace Passage24.Proof

/-- Norm bound for `fderiv ℝ (limField p) Y` from `|Y.2.2 - p.1| + |p.2.1| + |Y.1| + 1 ≤ L`. -/
private lemma fderiv_limField_norm_le {p : LimParam} {Y : Three} {L : ℝ}
    (hL : |Y.2.2 - p.1| + |p.2.1| + |Y.1| + 1 ≤ L) :
    ‖fderiv ℝ (limField p) Y‖ ≤ L := by
  have hL_nn : 0 ≤ L := by linarith [abs_nonneg (Y.2.2 - p.1), abs_nonneg p.2.1, abs_nonneg Y.1, hL]
  refine ContinuousLinearMap.opNorm_le_bound _ hL_nn fun V => ?_
  rw [fderiv_limField_apply]
  have hV1 : |V.1| ≤ ‖V‖ := norm_fst_le V
  have hV2 : |V.2.1| ≤ ‖V‖ := (norm_fst_le V.2).trans (norm_snd_le V)
  have hV3 : |V.2.2| ≤ ‖V‖ := (norm_snd_le V.2).trans (norm_snd_le V)
  refine max_le ?_ (max_le ?_ ?_)
  · change |V.2.2| ≤ L * ‖V‖
    exact hV3.trans (le_mul_of_one_le_left (norm_nonneg V)
      (by linarith [abs_nonneg (Y.2.2 - p.1), abs_nonneg p.2.1, abs_nonneg Y.1, hL]))
  · change |(0 : ℝ)| ≤ L * ‖V‖
    simpa only [abs_zero] using mul_nonneg hL_nn (norm_nonneg V)
  · change |(Y.2.2 - p.1) * V.1 + p.2.1 * V.2.1 + Y.1 * V.2.2| ≤ L * ‖V‖
    have ht : |(Y.2.2 - p.1) * V.1 + p.2.1 * V.2.1 + Y.1 * V.2.2| ≤
        |Y.2.2 - p.1| * |V.1| + |p.2.1| * |V.2.1| + |Y.1| * |V.2.2| := by
      calc _ ≤ |(Y.2.2 - p.1) * V.1 + p.2.1 * V.2.1| + |Y.1 * V.2.2| := abs_add_le _ _
        _ ≤ (|(Y.2.2 - p.1) * V.1| + |p.2.1 * V.2.1|) + |Y.1 * V.2.2| := add_le_add (abs_add_le _ _) le_rfl
        _ = _ := by rw [abs_mul, abs_mul, abs_mul]
    calc _ ≤ |Y.2.2 - p.1| * ‖V‖ + |p.2.1| * ‖V‖ + |Y.1| * ‖V‖ :=
          ht.trans (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hV1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hV2 (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left hV3 (abs_nonneg _)))
      _ = (|Y.2.2 - p.1| + |p.2.1| + |Y.1|) * ‖V‖ := by ring
      _ ≤ L * ‖V‖ := mul_le_mul_of_nonneg_right (by linarith only [hL]) (norm_nonneg V)

/-- Norm bound for `limField p Y` from `‖Y‖ ≤ R`. -/
private lemma limField_norm_le {p : LimParam} {Y : Three} {R : ℝ}
    (hR : 0 ≤ R) (hY : ‖Y‖ ≤ R) :
    ‖limField p Y‖ ≤ max (R + |p.2.2|) ((R + |p.1|) * R + |p.2.1| * R) := by
  have hY1 : |Y.1| ≤ R := (norm_fst_le Y).trans hY
  have hY2 : |Y.2.1| ≤ R := ((norm_fst_le Y.2).trans (norm_snd_le Y)).trans hY
  have hY3 : |Y.2.2| ≤ R := ((norm_snd_le Y.2).trans (norm_snd_le Y)).trans hY
  refine max_le ?_ (max_le ?_ ?_)
  · change |Y.2.2| ≤ _
    exact (hY3.trans (by linarith only [abs_nonneg p.2.2])).trans (le_max_left _ _)
  · change |p.2.2| ≤ _
    exact (by linarith only [hR] : |p.2.2| ≤ R + |p.2.2|).trans (le_max_left _ _)
  · change |(Y.2.2 - p.1) * Y.1 + p.2.1 * Y.2.1| ≤ _
    have ht : |(Y.2.2 - p.1) * Y.1 + p.2.1 * Y.2.1| ≤
        |Y.2.2 - p.1| * |Y.1| + |p.2.1| * |Y.2.1| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have h1 : |Y.2.2 - p.1| * |Y.1| ≤ (R + |p.1|) * R :=
      mul_le_mul ((abs_sub Y.2.2 p.1).trans (add_le_add hY3 le_rfl)) hY1 (abs_nonneg _) (by positivity)
    have h2 : |p.2.1| * |Y.2.1| ≤ |p.2.1| * R :=
      mul_le_mul_of_nonneg_left hY2 (abs_nonneg _)
    exact (ht.trans (add_le_add h1 h2)).trans (le_max_right _ _)

/-- Helper: if `f : Three → Plane` has bijective partial derivative in `ZM = (y, z)` at
`(r, Z, M)`, then its full 3D derivative `fderiv ℝ f (r, Z, M)` is surjective. -/
private lemma surjective_of_bijective_ZM {f : Three → Plane} {r Z M : ℝ}
    (hdiff : DifferentiableAt ℝ f (r, Z, M))
    (hbij : Function.Bijective (fderiv ℝ (fun ZM : Plane => f (r, ZM.1, ZM.2)) (Z, M))) :
    Function.Surjective (fderiv ℝ f (r, Z, M)) := by
  intro w
  obtain ⟨v, hv⟩ := hbij.2 w
  have hin : HasFDerivAt (fun ZM : Plane => (r, ZM.1, ZM.2))
      ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) (Z, M) :=
    (hasFDerivAt_const r (Z, M)).prodMk (hasFDerivAt_id (Z, M))
  have hc := (hdiff.hasFDerivAt.comp (Z, M) hin).fderiv
  refine ⟨(0, v.1, v.2), ?_⟩
  have := congrArg (fun T : Plane →L[ℝ] Plane => T v) hc
  exact this.symm.trans hv

/-- Helper: operator-norm bound for a `Plane`-valued CLM from its two scalar components. -/
private lemma pair_clm_opNorm_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {L1 L2 : X →L[ℝ] ℝ} {B : ℝ} (hB : 0 ≤ B) (h1 : ‖L1‖ ≤ B) (h2 : ‖L2‖ ≤ B) :
    ‖L1.prod L2‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ hB fun v =>
    max_le ((L1.le_opNorm v).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)))
      ((L2.le_opNorm v).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v)))

/-- Helper: compare `fderiv (fun ZM => (φ(r, ZM)).2.2 - m(φ(r, ZM))) ZM` against
`fderiv (fun ZM => (φ0(r, ZM)).2.2 - m0(φ0(r, ZM))) ZM`. -/
private lemma side_jac_diff_le {φ φ0 : Three → Three} {m m0 : Three → ℝ}
    {r : ℝ} {ZM : Plane} {M_dφ M_dm : ℝ}
    (hM_dφ : 0 ≤ M_dφ) (hM_dm : 0 ≤ M_dm)
    (hφ_d : DifferentiableAt ℝ φ (r, ZM.1, ZM.2))
    (hφ0_d : DifferentiableAt ℝ φ0 (r, ZM.1, ZM.2))
    (hm_d : DifferentiableAt ℝ m (φ (r, ZM.1, ZM.2)))
    (hm0_d : DifferentiableAt ℝ m0 (φ0 (r, ZM.1, ZM.2)))
    (hφ_bd : ‖fderiv ℝ φ (r, ZM.1, ZM.2)‖ ≤ M_dφ)
    (hm_bd : ‖fderiv ℝ m0 (φ0 (r, ZM.1, ZM.2))‖ ≤ M_dm) :
    let f : Plane → ℝ := fun p => (φ (r, p.1, p.2)).2.2 - m (φ (r, p.1, p.2))
    let f0 : Plane → ℝ := fun p => (φ0 (r, p.1, p.2)).2.2 - m0 (φ0 (r, p.1, p.2))
    ‖fderiv ℝ f ZM - fderiv ℝ f0 ZM‖ ≤
      (1 + M_dm) * ‖fderiv ℝ φ (r, ZM.1, ZM.2) - fderiv ℝ φ0 (r, ZM.1, ZM.2)‖ +
      M_dφ * ‖fderiv ℝ m (φ (r, ZM.1, ZM.2)) - fderiv ℝ m0 (φ0 (r, ZM.1, ZM.2))‖ := by
  intro f f0
  let p3 : Three := (r, ZM.1, ZM.2)
  let incl : Plane →L[ℝ] Three := (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)
  let πM : Three →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hincl_n : ‖incl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp [incl, Prod.norm_def]
  have hπ_n : ‖πM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa [πM, one_mul] using (norm_snd_le v.2).trans (norm_snd_le v)
  have hcomp_d : ∀ (ψ : Three → Three) (n : Three → ℝ),
      DifferentiableAt ℝ ψ p3 → DifferentiableAt ℝ n (ψ p3) →
      HasFDerivAt (fun p : Plane => (ψ (r, p.1, p.2)).2.2 - n (ψ (r, p.1, p.2)))
        ((πM - fderiv ℝ n (ψ p3)).comp ((fderiv ℝ ψ p3).comp incl)) ZM := by
    intro ψ n hψ hn
    have hin : HasFDerivAt (fun p : Plane => (r, p.1, p.2)) incl ZM :=
      (hasFDerivAt_const r ZM).prodMk (hasFDerivAt_id ZM)
    have h1 := πM.hasFDerivAt.comp ZM (hψ.hasFDerivAt.comp ZM hin)
    have h2 := hn.hasFDerivAt.comp ZM (hψ.hasFDerivAt.comp ZM hin)
    exact (h1.sub h2).congr_fderiv (by
      apply ContinuousLinearMap.ext; intro v
      change (fderiv ℝ ψ p3 (0, v.1, v.2)).2.2 - fderiv ℝ n (ψ p3) (fderiv ℝ ψ p3 (0, v.1, v.2)) =
        (fderiv ℝ ψ p3 (0, v.1, v.2)).2.2 - fderiv ℝ n (ψ p3) (fderiv ℝ ψ p3 (0, v.1, v.2))
      rfl)
  have hcomp_d_0 : HasFDerivAt (fun p : Plane => (φ0 (r, p.1, p.2)).2.2 - m0 (φ0 (r, p.1, p.2)))
      ((πM - fderiv ℝ m0 (φ0 p3)).comp ((fderiv ℝ φ0 p3).comp incl)) ZM := by
    have hin : HasFDerivAt (fun p : Plane => (r, p.1, p.2)) incl ZM :=
      (hasFDerivAt_const r ZM).prodMk (hasFDerivAt_id ZM)
    have h1 := πM.hasFDerivAt.comp ZM (hφ0_d.hasFDerivAt.comp ZM hin)
    have h2 := hm0_d.hasFDerivAt.comp ZM (hφ0_d.hasFDerivAt.comp ZM hin)
    exact (h1.sub h2).congr_fderiv (by
      apply ContinuousLinearMap.ext; intro v
      change (fderiv ℝ φ0 p3 (0, v.1, v.2)).2.2 - fderiv ℝ m0 (φ0 p3) (fderiv ℝ φ0 p3 (0, v.1, v.2)) =
        (fderiv ℝ φ0 p3 (0, v.1, v.2)).2.2 - fderiv ℝ m0 (φ0 p3) (fderiv ℝ φ0 p3 (0, v.1, v.2))
      rfl)
  rw [(hcomp_d φ m hφ_d hm_d).fderiv, hcomp_d_0.fderiv]
  let A1 := πM - fderiv ℝ m (φ p3)
  let A0 := πM - fderiv ℝ m0 (φ0 p3)
  let B1 := (fderiv ℝ φ p3).comp incl
  let B0 := (fderiv ℝ φ0 p3).comp incl
  have hsp : A1.comp B1 - A0.comp B0 = A0.comp (B1 - B0) + (A1 - A0).comp B1 := by
    apply ContinuousLinearMap.ext; intro v; simp [ContinuousLinearMap.comp_apply]
  have hA0_n : ‖A0‖ ≤ 1 + M_dm := (norm_sub_le _ _).trans (add_le_add hπ_n hm_bd)
  have hB1_n : ‖B1‖ ≤ M_dφ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hφ_bd hincl_n (norm_nonneg _) hM_dφ).trans_eq (mul_one M_dφ))
  have hBd_n : ‖B1 - B0‖ ≤ ‖fderiv ℝ φ p3 - fderiv ℝ φ0 p3‖ := by
    have heq : B1 - B0 = (fderiv ℝ φ p3 - fderiv ℝ φ0 p3).comp incl := by
      apply ContinuousLinearMap.ext; intro v; simp [B1, B0, ContinuousLinearMap.comp_apply]
    rw [heq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left hincl_n (norm_nonneg _)).trans_eq (mul_one _))
  have hAd_eq : A1 - A0 = -(fderiv ℝ m (φ p3) - fderiv ℝ m0 (φ0 p3)) := by
    apply ContinuousLinearMap.ext; intro v; simp [A1, A0]
  rw [hsp]
  calc ‖A0.comp (B1 - B0) + (A1 - A0).comp B1‖
      ≤ ‖A0‖ * ‖B1 - B0‖ + ‖A1 - A0‖ * ‖B1‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ (1 + M_dm) * ‖fderiv ℝ φ p3 - fderiv ℝ φ0 p3‖ +
        ‖fderiv ℝ m (φ p3) - fderiv ℝ m0 (φ0 p3)‖ * M_dφ := by
        rw [hAd_eq, norm_neg]
        exact add_le_add (mul_le_mul hA0_n hBd_n (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hB1_n (norm_nonneg _))
    _ = (1 + M_dm) * ‖fderiv ℝ φ p3 - fderiv ℝ φ0 p3‖ +
        M_dφ * ‖fderiv ℝ m (φ p3) - fderiv ℝ m0 (φ0 p3)‖ := by ring

/-- Helper: `‖fderiv (fun ZM => (φ0 (r, ZM)).2.2 - m0 (φ0 (r, ZM))) ZM‖` bound. -/
private lemma side_jac_norm_le {φ0 : Three → Three} {m0 : Three → ℝ}
    {r : ℝ} {ZM : Plane} {M_dφ M_dm : ℝ}
    (hM_dφ : 0 ≤ M_dφ) (hM_dm : 0 ≤ M_dm)
    (hφ0_d : DifferentiableAt ℝ φ0 (r, ZM.1, ZM.2))
    (hm0_d : DifferentiableAt ℝ m0 (φ0 (r, ZM.1, ZM.2)))
    (hφ0_bd : ‖fderiv ℝ φ0 (r, ZM.1, ZM.2)‖ ≤ M_dφ)
    (hm0_bd : ‖fderiv ℝ m0 (φ0 (r, ZM.1, ZM.2))‖ ≤ M_dm) :
    ‖fderiv ℝ (fun p : Plane => (φ0 (r, p.1, p.2)).2.2 - m0 (φ0 (r, p.1, p.2))) ZM‖ ≤
      (1 + M_dm) * M_dφ := by
  let p3 : Three := (r, ZM.1, ZM.2)
  let incl : Plane →L[ℝ] Three := (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)
  let πM : Three →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hincl_n : ‖incl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp [incl, Prod.norm_def]
  have hπ_n : ‖πM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa [πM, one_mul] using (norm_snd_le v.2).trans (norm_snd_le v)
  have hin : HasFDerivAt (fun p : Plane => (r, p.1, p.2)) incl ZM :=
    (hasFDerivAt_const r ZM).prodMk (hasFDerivAt_id ZM)
  have hd : HasFDerivAt (fun p : Plane => (φ0 (r, p.1, p.2)).2.2 - m0 (φ0 (r, p.1, p.2)))
      ((πM - fderiv ℝ m0 (φ0 p3)).comp ((fderiv ℝ φ0 p3).comp incl)) ZM :=
    ((πM.hasFDerivAt.comp ZM (hφ0_d.hasFDerivAt.comp ZM hin)).sub
      (hm0_d.hasFDerivAt.comp ZM (hφ0_d.hasFDerivAt.comp ZM hin))).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro v
          change (fderiv ℝ φ0 p3 (0, v.1, v.2)).2.2 - fderiv ℝ m0 (φ0 p3) (fderiv ℝ φ0 p3 (0, v.1, v.2)) =
            (fderiv ℝ φ0 p3 (0, v.1, v.2)).2.2 - fderiv ℝ m0 (φ0 p3) (fderiv ℝ φ0 p3 (0, v.1, v.2))
          rfl)
  rw [hd.fderiv]
  calc ‖(πM - fderiv ℝ m0 (φ0 p3)).comp ((fderiv ℝ φ0 p3).comp incl)‖
      ≤ ‖πM - fderiv ℝ m0 (φ0 p3)‖ * ‖(fderiv ℝ φ0 p3).comp incl‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 + M_dm) * M_dφ := mul_le_mul ((norm_sub_le _ _).trans (add_le_add hπ_n hm0_bd))
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul hφ0_bd hincl_n (norm_nonneg _) hM_dφ).trans_eq (mul_one M_dφ)))
        (norm_nonneg _) (by positivity)

/-- Helper: `fromHeight (A.a μ) (h^2) (scaleH h Y) ∈ ball 0 A.r_box` for `h` small enough. -/
private lemma fromHeight_scaleH_in_box {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀)
    {R_big r_M M_off : ℝ} (hR_big : 0 < R_big) (hr_M : 0 < r_M) (hM_off : 0 ≤ M_off)
    {μ : Λ} {h : ℝ} {Y : Three}
    (hh : 0 < h) (hh_r : h * R_big < A.r_box / 2)
    (hh_y : h ^ 2 * ((R_big ^ 2) / 2 + |A.k_loc μ₀| + r_M + M_off) < A.r_box / 2)
    (hoff : |offset (A.a μ)| ≤ M_off)
    (h1 : |Y.1| ≤ R_big) (h2 : |Y.2.1| ≤ R_big) (h3 : |Y.2.2 - A.k_loc μ₀| ≤ r_M) :
    fromHeight (A.a μ) (h ^ 2) (scaleH h Y) ∈ ball (0 : Three) A.r_box := by
  rw [mem_ball_zero_iff]
  have hY3 : |Y.2.2| ≤ |A.k_loc μ₀| + r_M := by
    have := abs_sub_abs_le_abs_sub Y.2.2 (A.k_loc μ₀); linarith only [this, h3]
  refine max_lt ?_ (max_lt ?_ ?_)
  · change |h * Y.1| < A.r_box
    rw [abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left h1 hh.le).trans_lt (by linarith only [hh_r, A.hr_box])
  · change |-(h * Y.1) ^ 2 / 2 + h ^ 2 * (Y.2.2 - offset (A.a μ))| < A.r_box
    have heq : -(h * Y.1) ^ 2 / 2 + h ^ 2 * (Y.2.2 - offset (A.a μ)) =
        h ^ 2 * (-(Y.1 ^ 2) / 2 + (Y.2.2 - offset (A.a μ))) := by ring
    rw [heq, abs_mul, abs_of_pos (sq_pos_of_pos hh)]
    have hbr : |-(Y.1 ^ 2) / 2 + (Y.2.2 - offset (A.a μ))| ≤ R_big ^ 2 / 2 + |A.k_loc μ₀| + r_M + M_off := by
      have ha : |-(Y.1 ^ 2) / 2| ≤ R_big ^ 2 / 2 := by
        rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), show |(2 : ℝ)| = 2 by norm_num]
        exact div_le_div_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2) (by norm_num)
      have hb := (abs_sub Y.2.2 (offset (A.a μ))).trans (add_le_add hY3 hoff)
      have hc := abs_add_le (-(Y.1 ^ 2) / 2) (Y.2.2 - offset (A.a μ))
      linarith only [ha, hb, hc]
    exact (mul_le_mul_of_nonneg_left hbr (sq_nonneg h)).trans_lt (by linarith only [hh_y, A.hr_box])
  · change |h * Y.2.1| < A.r_box
    rw [abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left h2 hh.le).trans_lt (by linarith only [hh_r, A.hr_box])

/-- Helper: `fderiv (fun Q => (Φ_inv^[N] Q) )` stays in the box when `Φ_inv` is iterated `N` times. -/
private lemma side_mLim_fderiv_lip_unif {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (pos : Bool)
    {μ : Λ} (hμ_g : μ ∈ ball μ₀ G.δ_g)
    {e_hi u_abs_hi : ℝ} (he_hi : |e (A.a μ)| ≤ e_hi) (hu_nn : 0 ≤ u_abs_hi) :
    let ξ := if pos then G.ξ_R else G.ξ_L
    let θb := if pos then G.θbar_R μ else G.θbar_L μ
    let sgn := sideSgn pos
    let B_θ := max G.E_L.C_ϑ G.E_R.C_ϑ * ξ
    let K_g := 2 / ξ + u_abs_hi + 1
    let K_g' := 6 / ξ + 3 * u_abs_hi + 2
    let M_m := (e_hi + B_θ) * K_g + 1
    let L_m := (e_hi + B_θ) * K_g' + B_θ * K_g ^ 2 + 1
    ∀ Q₁ Q₂ : Three, 1 ≤ sgn * Q₁.1 → 1 ≤ sgn * Q₂.1 →
      |Q₁.2.1 / Q₁.1| ≤ u_abs_hi → |Q₂.2.1 / Q₂.1| ≤ u_abs_hi →
      ‖fderiv ℝ (fun Q : Three => mLim (A.aCoef μ) (e (A.a μ)) ξ θb Q.1 Q.2.1) Q₁‖ ≤ M_m ∧
      ‖fderiv ℝ (fun Q : Three => mLim (A.aCoef μ) (e (A.a μ)) ξ θb Q.1 Q.2.1) Q₁ -
        fderiv ℝ (fun Q : Three => mLim (A.aCoef μ) (e (A.a μ)) ξ θb Q.1 Q.2.1) Q₂‖ ≤ L_m * ‖Q₁ - Q₂‖ := by
  intro ξ θb sgn B_θ K_g K_g' M_m L_m Q₁ Q₂ h1 h2 hu1 hu2
  have hξ_p : 0 < ξ := by cases pos <;> [exact G.hξ_L; exact G.hξ_R]
  have hK_g_nn : 0 ≤ K_g := by dsimp [K_g]; positivity
  have hK_g'_nn : 0 ≤ K_g' := by dsimp [K_g']; positivity
  have hB_nn : 0 ≤ B_θ := mul_nonneg (le_trans G.E_L.hC_ϑ.le (le_max_left _ _)) hξ_p.le
  have hsgn : |sgn| = 1 := by cases pos <;> simp [sgn, sideSgn]
  cases pos
  · have hθ_cd : ContDiff ℝ 2 (G.θbar_L μ) := by
      rw [G.θbar_L_eq μ, G.hξ_L_eq]
      exact (G.E_L.θbar_cdb μ (ball_subset_ball G.hδ_L hμ_g)).contDiff.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ))
    have hθ_b1 : ∀ p, ‖fderiv ℝ (G.θbar_L μ) p‖ ≤ B_θ := fun p => by
      dsimp only [B_θ, ξ]; rw [G.θbar_L_eq μ, G.hξ_L_eq]
      exact (G.E_L.θbar_b1 μ (ball_subset_ball G.hδ_L hμ_g) p).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) G.E_L.hξ₀.le)
    have hθ_b2 : ∀ p, ‖fderiv ℝ (fderiv ℝ (G.θbar_L μ)) p‖ ≤ B_θ := fun p => by
      dsimp only [B_θ, ξ]; rw [G.θbar_L_eq μ, G.hξ_L_eq]
      exact (G.E_L.θbar_b2 μ (ball_subset_ball G.hδ_L hμ_g) p).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) G.E_L.hξ₀.le)
    have h := mLim_fderiv_lip (a_c := A.aCoef μ) (e_c := e (A.a μ))
      hsgn hξ_p le_rfl hu_nn hB_nn hB_nn hθ_cd hθ_b1 hθ_b2 Q₁ Q₂ h1 h2 hu1 hu2
    exact ⟨h.1.trans (by dsimp [M_m]; nlinarith only [he_hi, hK_g_nn]),
           h.2.trans (mul_le_mul_of_nonneg_right (by dsimp [L_m]; nlinarith only [he_hi, hK_g'_nn]) (norm_nonneg _))⟩
  · have hθ_cd : ContDiff ℝ 2 (G.θbar_R μ) := by
      rw [G.θbar_R_eq μ, G.hξ_R_eq]
      exact (G.E_R.θbar_cdb μ (ball_subset_ball G.hδ_R hμ_g)).contDiff.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ))
    have hθ_b1 : ∀ p, ‖fderiv ℝ (G.θbar_R μ) p‖ ≤ B_θ := fun p => by
      dsimp only [B_θ, ξ]; rw [G.θbar_R_eq μ, G.hξ_R_eq]
      exact (G.E_R.θbar_b1 μ (ball_subset_ball G.hδ_R hμ_g) p).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) G.E_R.hξ₀.le)
    have hθ_b2 : ∀ p, ‖fderiv ℝ (fderiv ℝ (G.θbar_R μ)) p‖ ≤ B_θ := fun p => by
      dsimp only [B_θ, ξ]; rw [G.θbar_R_eq μ, G.hξ_R_eq]
      exact (G.E_R.θbar_b2 μ (ball_subset_ball G.hδ_R hμ_g) p).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) G.E_R.hξ₀.le)
    have h := mLim_fderiv_lip (a_c := A.aCoef μ) (e_c := e (A.a μ))
      hsgn hξ_p le_rfl hu_nn hB_nn hB_nn hθ_cd hθ_b1 hθ_b2 Q₁ Q₂ h1 h2 hu1 hu2
    exact ⟨h.1.trans (by dsimp [M_m]; nlinarith only [he_hi, hK_g_nn]),
           h.2.trans (mul_le_mul_of_nonneg_right (by dsimp [L_m]; nlinarith only [he_hi, hK_g'_nn]) (norm_nonneg _))⟩

/-- Helper: `mExact` `C^1` smoothness at any point `W` with `1 ≤ sgn * W.1`, `sgn * h * W.1 ≤ d₀ / 2`,
`1 / (ξ * W.1^2) > 0`. -/
private lemma mExact_contDiffAt {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (pos : Bool)
    {μ : Λ} (hμ_a : μ ∈ ball μ₀ A.δ_a) (hμ_g : μ ∈ ball μ₀ G.δ_g)
    {h : ℝ} (hh : 0 < h) {W : Three} (hW1 : 0 < sideSgn pos * W.1) :
    let ξ := if pos then G.ξ_R else G.ξ_L
    let ϑ := if pos then G.ϑ_R μ else G.ϑ_L μ
    ContDiffAt ℝ 1 (fun Q : Three => A.m0 μ (Q.2.1 / Q.1) + ϑ (yCoord (sideSgn pos) h ξ Q)) W := by
  intro ξ ϑ
  have hξ_p : 0 < ξ := by cases pos <;> [exact G.hξ_L; exact G.hξ_R]
  have hsgn : |sideSgn pos| = 1 := by cases pos <;> simp [sideSgn]
  have hy_cd : ContDiffAt ℝ 1 (yCoord (sideSgn pos) h ξ) W := by
    have hr_ne : W.1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hW1; exact lt_irrefl 0 hW1
    have hp : 0 < sideSgn pos * h * W.1 := by
      rw [show sideSgn pos * h * W.1 = h * (sideSgn pos * W.1) by ring]; exact mul_pos hh hW1
    have h1 : ContDiffAt ℝ 1 (fun Q : Three => Real.log (sideSgn pos * h * Q.1)) W :=
      (Real.contDiffAt_log.mpr hp.ne').comp W (contDiffAt_const.mul contDiffAt_fst)
    have h2 : ContDiffAt ℝ 1 (fun Q : Three => 1 / (ξ * Q.1 ^ 2)) W :=
      contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_fst.pow 2))
        (mul_ne_zero hξ_p.ne' (pow_ne_zero 2 hr_ne))
    have h3 : ContDiffAt ℝ 1 (fun Q : Three => Q.2.1 / Q.1) W :=
      contDiffAt_snd.fst.div contDiffAt_fst hr_ne
    exact h1.prodMk (h2.prodMk h3)
  have hE_p : 0 < (yCoord (sideSgn pos) h ξ W).2.1 := by
    change 0 < 1 / (ξ * W.1 ^ 2)
    have hr_ne : W.1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hW1; exact lt_irrefl 0 hW1
    positivity
  have hopen : IsOpen (univ ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) : Set Three) :=
    isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)
  have hϑ_cd : ContDiffAt ℝ 1 ϑ (yCoord (sideSgn pos) h ξ W) := by
    cases pos
    · exact (G.L_cd μ hμ_g).contDiffAt (hopen.mem_nhds ⟨trivial, hE_p, trivial⟩)
    · exact (G.R_cd μ hμ_g).contDiffAt (hopen.mem_nhds ⟨trivial, hE_p, trivial⟩)
  have hm0_cd : ContDiffAt ℝ 1 (fun Q : Three => A.m0 μ (Q.2.1 / Q.1)) W := by
    have hr_ne : W.1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hW1; exact lt_irrefl 0 hW1
    have h' := ((A.m0_cd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      (show (μ, W.2.1 / W.1) ∈ ball μ₀ A.δ_a ×ˢ univ from ⟨hμ_a, trivial⟩))).of_le
      (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ)))
    exact ContDiffAt.comp (g := fun p : Λ × ℝ => A.m0 p.1 p.2) W h'
      (contDiffAt_const.prodMk (contDiffAt_snd.fst.div contDiffAt_fst hr_ne))
  exact hm0_cd.add (hϑ_cd.comp W hy_cd)

/-- Helper: `ContDiffAt ℝ 1` of the `n`-fold iterate `Φ^[n]` when every intermediate
point stays inside an open region where `Φ` is `C^1`. -/
private lemma contDiffAt_iterate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : X → X} {U : Set X} {x : X} {n : ℕ}
    (hcd : ∀ y ∈ U, ContDiffAt ℝ 1 Φ y)
    (hkeep : ∀ k < n, Φ^[k] x ∈ U) :
    ContDiffAt ℝ 1 (Φ^[n]) x := by
  induction n with
  | zero => exact contDiffAt_id
  | succ k ih =>
    have h1 := ih (fun j hj => hkeep j (Nat.lt_succ_of_lt hj))
    have h2 := hcd (Φ^[k] x) (hkeep k (Nat.lt_succ_self k))
    have heq : Φ^[k + 1] = Φ ∘ Φ^[k] := Function.iterate_succ' Φ k
    rw [heq]; exact h2.comp x h1

/-- Helper: `|a - b| ≤ 1/2` and `|b| ≤ R` imply `‖(φ(r, ZM) - line)‖` stays in the box. -/
private lemma box_of_near_line {R_big r_M k₀ u₀ : ℝ} {W W_lin : Three} {r_M_lim : ℝ}
    (h1 : |W_lin.1| ≤ R_big - 2) (h2 : |W_lin.2.1| ≤ R_big - 2)
    (h3 : |W_lin.2.2 - k₀| ≤ r_M_lim) (herr : ‖W - W_lin‖ ≤ min 1 (r_M - r_M_lim)) :
    |W.1| ≤ R_big ∧ |W.2.1| ≤ R_big ∧ |W.2.2 - k₀| ≤ r_M := by
  have he1 : |W.1 - W_lin.1| ≤ 1 := (norm_fst_le (W - W_lin)).trans (herr.trans (min_le_left _ _))
  have he2 : |W.2.1 - W_lin.2.1| ≤ 1 :=
    ((norm_fst_le (W - W_lin).2).trans (norm_snd_le (W - W_lin))).trans (herr.trans (min_le_left _ _))
  have he3 : |W.2.2 - W_lin.2.2| ≤ r_M - r_M_lim :=
    ((norm_snd_le (W - W_lin).2).trans (norm_snd_le (W - W_lin))).trans (herr.trans (min_le_right _ _))
  have ha1 := abs_sub_abs_le_abs_sub W.1 W_lin.1
  have ha2 := abs_sub_abs_le_abs_sub W.2.1 W_lin.2.1
  have ha3 := abs_sub_abs_le_abs_sub (W.2.2 - k₀) (W_lin.2.2 - k₀)
  refine ⟨by linarith only [ha1, he1, h1], by linarith only [ha2, he2, h2], ?_⟩
  rw [show (W.2.2 - k₀) - (W_lin.2.2 - k₀) = W.2.2 - W_lin.2.2 by ring] at ha3
  linarith only [ha3, he3, h3]



/-- Stage 1 bundle: matching time, limiting tube flow, and uniform `C_inv`. -/
private structure FlowCtx {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (R₀ : ℝ) where
  k₀ : ℝ
  l₀ : ℝ
  e₀ : ℝ
  u₀ : ℝ
  p₀ : LimParam
  hk₀ : 0 < k₀
  hlk : l₀ < k₀
  he₀ : e₀ ≠ 0
  hkl_pos : 0 < k₀ - l₀
  he₀_pos : 0 < |e₀|
  C_ϑ_eff : ℝ
  hC_ϑ_eff : 0 < C_ϑ_eff
  hC_ϑ_eff_eq : C_ϑ_eff = max G.E_L.C_ϑ G.E_R.C_ϑ
  T_lo_req : ℝ
  T_match : ℝ
  T_cut : ℝ
  hT_lo_eq : T_match - R₀ - 4 = T_lo_req
  hT_cut_eq : T_cut = T_lo_req + 1
  hT_cut_def : T_cut = T_match - R₀ - 3
  hT_lo_pos : 0 < T_lo_req
  hT_cut_pos : 2 ≤ T_cut
  hT_match_pos : 0 < T_match
  hT_lo_param : ∀ {k l e_c : ℝ},
      k₀ / 2 ≤ k → k ≤ 2 * k₀ → (k₀ - l₀) / 2 ≤ k - l → |e₀| / 2 ≤ |e_c| →
      let T_lo := T_match - R₀ - 4
      let R_bd := R₀ + 2
      let C₀ := max (2 * C_ϑ_eff / |e_c|) 1
      0 < T_lo ∧ 2 * (R_bd + 2) ≤ T_lo ∧ C₀ ≤ T_lo ^ 2 / 4 ∧
      (∀ T ≥ T_lo,
        let Δ := (2 * k / T) * Real.log (1 + 2 * C₀ / (k - l))
        Δ ≤ T / 2 ∧ (C₀ / (k * T)) * Δ ≤ 1 / 4) ∧
      4 ≤ G.ξ_L * T_lo ^ 2 ∧ 4 ≤ G.ξ_R * T_lo ^ 2
  R_seg : ℝ
  hR₀ : 0 < R₀
  hR_seg : 0 < R_seg
  hR_seg_eq : R_seg = R₀ + 2
  T_lim : ℝ
  hT_lim : 0 < T_lim
  hT_lim_eq : T_lim = (T_match + R₀ + 10) / (k₀ / 2)
  a_W : ℝ
  b_W : ℝ
  ha_W : a_W < 0
  hb_W : 0 < b_W
  ha_W_eq : a_W = -(T_lim + 1)
  hb_W_eq : b_W = T_lim + 1
  δ_W : ℝ
  φ_W : ℝ → LimParam → Three → Three
  hδ_W : 0 < δ_W
  hφ_cd : ∀ t ∈ Ioo a_W b_W, ∀ r' ∈ Icc (-R_seg) R_seg,
      ∀ p ∈ ball p₀ δ_W, ∀ Y ∈ ball (r', u₀ * r', k₀) δ_W,
      ContDiffAt ℝ ∞ (fun q : ℝ × LimParam × Three => φ_W q.1 q.2.1 q.2.2) (t, p, Y)
  hφ_ode : ∀ r' ∈ Icc (-R_seg) R_seg,
      ∀ p ∈ ball p₀ δ_W, ∀ Y ∈ ball (r', u₀ * r', k₀) δ_W,
      φ_W 0 p Y = Y ∧
      ∀ t ∈ Icc a_W b_W, HasDerivWithinAt (fun s => φ_W s p Y) (limField p (φ_W t p Y)) (Icc a_W b_W) t
  hT_sub : Icc (-T_lim) T_lim ⊆ Ioo a_W b_W
  r_flow : ℝ
  M_W : ℝ
  M_dW : ℝ
  M_d2W : ℝ
  hr_flow : 0 < r_flow
  hr_flow_lt : r_flow < δ_W / 2
  hk₀_eq : k₀ = A.k_loc μ₀
  hl₀_eq : l₀ = A.l_loc μ₀
  he₀_eq : e₀ = e (A.a μ₀)
  hu₀_eq : u₀ = A.u0 μ₀
  hp₀_eq : p₀ = limParamOf A μ₀
  hM_W : 0 < M_W
  hM_dW : 0 < M_dW
  hM_d2W : 0 < M_d2W
  hφ_bds : ∀ t ∈ Icc (-T_lim) T_lim, ∀ r' ∈ Icc (-R_seg) R_seg,
      ∀ p ∈ closedBall p₀ r_flow, ∀ Y ∈ closedBall (r', u₀ * r', k₀) r_flow,
      ‖φ_W t p Y‖ ≤ M_W ∧
      ‖fderiv ℝ (φ_W t p) Y‖ ≤ M_dW ∧
      ‖fderiv ℝ (fderiv ℝ (φ_W t p)) Y‖ ≤ M_d2W
  l_abs_hi : ℝ
  hl_abs_hi_eq : l_abs_hi = |l₀| + (k₀ - l₀) / 2
  C_inv : ℝ
  hC_inv : 0 < C_inv
  c_exp_lo : ℝ
  α_lo : ℝ
  B_hi : ℝ
  c_low_lo : ℝ
  det_lo : ℝ
  hc_exp_lo_p : 0 < c_exp_lo
  hα_lo_p : 0 < α_lo
  hB_hi_p : 0 < B_hi
  hc_low_lo_p : 0 < c_low_lo
  hdet_lo_p : 0 < det_lo
  hc_exp_lo_eq : c_exp_lo = Real.exp (-((R₀ + 2) ^ 2) / k₀) / (T_match + R₀ + 4)
  hα_lo_eq : α_lo = ((k₀ - l₀) / 2) / (2 * k₀) ^ 2
  hB_hi_eq : B_hi = (R₀ + 4) / (k₀ / 2)
  hc_low_lo_eq : c_low_lo = min (α_lo / 2) (min (Real.sqrt (α_lo / 4)) (α_lo / (4 * B_hi)))
  hdet_lo_eq : det_lo = c_exp_lo ^ 2 * (|e₀| / 2) * (k₀ / 2) * (c_low_lo / 2)
  hC_inv_eq : C_inv = (2 * M_dW * (1 + 2 * l_abs_hi) + 8 * |e₀|) / det_lo

private lemma exists_flowCtx {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) {R₀ T_min : ℝ} (hR₀ : 0 < R₀) (hT_min : 0 < T_min) :
    ∃ F : FlowCtx A I G R₀, T_min ≤ F.T_cut := by
  classical
  have hμ₀_a : μ₀ ∈ ball μ₀ A.δ_a := mem_ball_self A.hδ_a
  let k₀ : ℝ := A.k_loc μ₀
  let l₀ : ℝ := A.l_loc μ₀
  let e₀ : ℝ := e (A.a μ₀)
  let u₀ : ℝ := A.u0 μ₀
  let p₀ : LimParam := limParamOf A μ₀
  have hk₀ : 0 < k₀ := A.k_pos μ₀ hμ₀_a
  have hlk : l₀ < k₀ := A.l_lt_k μ₀ hμ₀_a
  have he₀ : e₀ ≠ 0 := A.e_ne μ₀ hμ₀_a
  have hkl_pos : 0 < k₀ - l₀ := sub_pos.mpr hlk
  have he₀_pos : 0 < |e₀| := abs_pos.mpr he₀
  have hsum₀ : k₀ + l₀ = p₀.1 := rfl
  have hprod₀ : k₀ * l₀ = p₀.2.1 * p₀.2.2 := A.kl_prod μ₀ hμ₀_a
  -- Step 1: Uniform matching time `T_match`.
  let C_ϑ_eff : ℝ := max G.E_L.C_ϑ G.E_R.C_ϑ
  have hC_ϑ_eff : 0 < C_ϑ_eff := lt_of_lt_of_le G.E_L.hC_ϑ (le_max_left _ _)
  let C₀_hi : ℝ := max (2 * C_ϑ_eff / (|e₀| / 2)) 1
  have hC₀_hi : 0 < C₀_hi := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let L_hi : ℝ := Real.log (1 + 2 * C₀_hi / ((k₀ - l₀) / 2))
  have hL_hi_nn : 0 ≤ L_hi := Real.log_nonneg (by
    linarith [div_pos (mul_pos two_pos hC₀_hi) (half_pos hkl_pos)])
  let T_lo_req : ℝ := max (max (2 * (R₀ + 4)) (T_min + 2))
    (1 + 4 * C₀_hi + 8 * k₀ * L_hi + 8 * C₀_hi * L_hi + 4 / G.ξ_L + 4 / G.ξ_R)
  let T_match : ℝ := T_lo_req + R₀ + 4
  let T_cut : ℝ := T_match - R₀ - 3
  have hT_lo_eq : T_match - R₀ - 4 = T_lo_req := by dsimp [T_match]; ring
  have hT_cut_eq : T_cut = T_lo_req + 1 := by dsimp [T_cut, T_match]; ring
  have hT_lo_1 : 1 ≤ T_lo_req := le_trans (by
    have h1 : 0 ≤ 4 * C₀_hi := by positivity
    have h2 : 0 ≤ 8 * k₀ * L_hi := by positivity
    have h3 : 0 ≤ 8 * C₀_hi * L_hi := by positivity
    have h4 : 0 ≤ 4 / G.ξ_L := div_nonneg (by norm_num) G.hξ_L.le
    have h5 : 0 ≤ 4 / G.ξ_R := div_nonneg (by norm_num) G.hξ_R.le
    linarith only [h1, h2, h3, h4, h5]) (le_max_right _ _)
  have hT_lo_pos : 0 < T_lo_req := by linarith only [hT_lo_1]
  have hT_cut_pos : 2 ≤ T_cut := by linarith only [hT_cut_eq, hT_lo_1]
  have hT_cut_ge : T_min ≤ T_cut := by
    have := (le_max_right (2 * (R₀ + 4)) (T_min + 2)).trans
      (le_max_left (max (2 * (R₀ + 4)) (T_min + 2))
        (1 + 4 * C₀_hi + 8 * k₀ * L_hi + 8 * C₀_hi * L_hi + 4 / G.ξ_L + 4 / G.ξ_R))
    linarith only [hT_cut_eq, this]
  have hT_lo_2R : 2 * (R₀ + 2 + 2) ≤ T_lo_req := by
    have := (le_max_left (2 * (R₀ + 4)) (T_min + 2)).trans
      (le_max_left (max (2 * (R₀ + 4)) (T_min + 2))
        (1 + 4 * C₀_hi + 8 * k₀ * L_hi + 8 * C₀_hi * L_hi + 4 / G.ξ_L + 4 / G.ξ_R))
    linarith only [this]
  have hT_match_pos : 0 < T_match := by dsimp [T_match]; linarith only [hT_lo_pos, hR₀]
  have hT_lo_param : ∀ {k l e_c : ℝ},
      k₀ / 2 ≤ k → k ≤ 2 * k₀ → (k₀ - l₀) / 2 ≤ k - l → |e₀| / 2 ≤ |e_c| →
      let T_lo := T_match - R₀ - 4
      let R_bd := R₀ + 2
      let C₀ := max (2 * C_ϑ_eff / |e_c|) 1
      0 < T_lo ∧ 2 * (R_bd + 2) ≤ T_lo ∧ C₀ ≤ T_lo ^ 2 / 4 ∧
      (∀ T ≥ T_lo,
        let Δ := (2 * k / T) * Real.log (1 + 2 * C₀ / (k - l))
        Δ ≤ T / 2 ∧ (C₀ / (k * T)) * Δ ≤ 1 / 4) ∧
      4 ≤ G.ξ_L * T_lo ^ 2 ∧ 4 ≤ G.ξ_R * T_lo ^ 2 := by
    intro k l e_c hk_lo hk_hi hkl_lo he_lo T_lo R_bd C₀
    have hk_p : 0 < k := by linarith only [hk₀, hk_lo]
    have hkl_p : 0 < k - l := by linarith only [hkl_pos, hkl_lo]
    have hC₀_le : C₀ ≤ C₀_hi := max_le_max
      (div_le_div_of_nonneg_left (mul_pos two_pos hC_ϑ_eff).le (half_pos he₀_pos) he_lo) le_rfl
    have hC₀_p : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hL_le : Real.log (1 + 2 * C₀ / (k - l)) ≤ L_hi :=
      Real.log_le_log (by linarith [div_pos (mul_pos two_pos hC₀_p) hkl_p])
        (add_le_add_right (div_le_div₀ (by positivity) (by linarith only [hC₀_le])
          (half_pos hkl_pos) hkl_lo) 1)
    have hL_nn : 0 ≤ Real.log (1 + 2 * C₀ / (k - l)) :=
      Real.log_nonneg (by linarith [div_pos (mul_pos two_pos hC₀_p) hkl_p])
    have hT_rhs : 1 + 4 * C₀_hi + 8 * k₀ * L_hi + 8 * C₀_hi * L_hi + 4 / G.ξ_L + 4 / G.ξ_R ≤ T_lo_req :=
      le_max_right _ _
    have hsq : T_lo_req ≤ T_lo_req ^ 2 := by nlinarith only [hT_lo_1]
    have hpos : 0 ≤ 4 * C₀_hi ∧ 0 ≤ 8 * k₀ * L_hi ∧ 0 ≤ 8 * C₀_hi * L_hi ∧
        0 ≤ 4 / G.ξ_L ∧ 0 ≤ 4 / G.ξ_R :=
      ⟨by positivity, by positivity, by positivity, div_nonneg (by norm_num) G.hξ_L.le, div_nonneg (by norm_num) G.hξ_R.le⟩
    change 0 < T_match - R₀ - 4 ∧ 2 * (R₀ + 2 + 2) ≤ T_match - R₀ - 4 ∧
      C₀ ≤ (T_match - R₀ - 4) ^ 2 / 4 ∧
      (∀ T ≥ T_match - R₀ - 4,
        let Δ := (2 * k / T) * Real.log (1 + 2 * C₀ / (k - l))
        Δ ≤ T / 2 ∧ (C₀ / (k * T)) * Δ ≤ 1 / 4) ∧
      4 ≤ G.ξ_L * (T_match - R₀ - 4) ^ 2 ∧ 4 ≤ G.ξ_R * (T_match - R₀ - 4) ^ 2
    rw [hT_lo_eq]
    refine ⟨hT_lo_pos, hT_lo_2R, ?_, ?_, ?_, ?_⟩
    · linarith only [hC₀_le, hT_rhs, hsq, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2]
    · intro T hT
      have hT_p : 0 < T := lt_of_lt_of_le hT_lo_pos hT
      have hTsq : T_lo_req ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hT_lo_pos.le hT 2
      constructor
      · have h1 : 4 * k * Real.log (1 + 2 * C₀ / (k - l)) ≤ T ^ 2 := by
          have h2 : k * Real.log (1 + 2 * C₀ / (k - l)) ≤ 2 * k₀ * L_hi :=
            mul_le_mul hk_hi hL_le hL_nn (by linarith only [hk₀])
          linarith only [h2, hT_rhs, hsq, hTsq, hpos.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2]
        calc (2 * k / T) * Real.log (1 + 2 * C₀ / (k - l))
            = (4 * k * Real.log (1 + 2 * C₀ / (k - l))) / (2 * T) := by field_simp [hT_p.ne']; ring
          _ ≤ T ^ 2 / (2 * T) := div_le_div_of_nonneg_right h1 (by positivity)
          _ = T / 2 := by field_simp [hT_p.ne']
      · have h1 : 8 * C₀ * Real.log (1 + 2 * C₀ / (k - l)) ≤ T ^ 2 := by
          have h2 : C₀ * Real.log (1 + 2 * C₀ / (k - l)) ≤ C₀_hi * L_hi :=
            mul_le_mul hC₀_le hL_le hL_nn hC₀_hi.le
          linarith only [h2, hT_rhs, hsq, hTsq, hpos.1, hpos.2.1, hpos.2.2.2.1, hpos.2.2.2.2]
        calc (C₀ / (k * T)) * ((2 * k / T) * Real.log (1 + 2 * C₀ / (k - l)))
            = (2 * C₀ * Real.log (1 + 2 * C₀ / (k - l))) / T ^ 2 := by field_simp [hk_p.ne', hT_p.ne']
          _ ≤ (T ^ 2 / 4) / T ^ 2 := div_le_div_of_nonneg_right (by linarith only [h1]) (sq_nonneg T)
          _ = 1 / 4 := by field_simp [hT_p.ne']
    · have h1 : 4 / G.ξ_L ≤ T_lo_req ^ 2 := by
        linarith only [hT_rhs, hsq, hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.2]
      exact (div_le_iff₀ G.hξ_L).mp h1 |> fun h => by linarith only [h]
    · have h1 : 4 / G.ξ_R ≤ T_lo_req ^ 2 := by
        linarith only [hT_rhs, hsq, hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1]
      exact (div_le_iff₀ G.hξ_R).mp h1 |> fun h => by linarith only [h]
  -- Step 2: Tube flow `φ_W` and uniform `C^2` bounds on `[-T_lim, T_lim]`.
  let R_seg : ℝ := R₀ + 2
  have hR_seg : 0 < R_seg := by dsimp [R_seg]; linarith only [hR₀]
  let T_lim : ℝ := (T_match + R₀ + 10) / (k₀ / 2)
  have hT_lim : 0 < T_lim := div_pos (by linarith only [hT_match_pos, hR₀]) (half_pos hk₀)
  let a_W : ℝ := -(T_lim + 1)
  let b_W : ℝ := T_lim + 1
  have ha_W : a_W < 0 := by dsimp [a_W]; linarith only [hT_lim]
  have hb_W : 0 < b_W := by dsimp [b_W]; linarith only [hT_lim]
  obtain ⟨δ_W, φ_W, hδ_W, hφ_cd, hφ_ode, _⟩ :=
    exists_limField_tube_flow hk₀ hsum₀ hprod₀ hR_seg ha_W hb_W
  have hT_sub : Icc (-T_lim) T_lim ⊆ Ioo a_W b_W := fun t ht =>
    ⟨by dsimp [a_W]; linarith only [ht.1], by dsimp [b_W]; linarith only [ht.2]⟩
  obtain ⟨r_flow, M_W, M_dW, M_d2W, hr_flow, hr_flow_lt, hM_W, hM_dW, hM_d2W, hφ_bds⟩ :=
    limField_flow_c2_bounds hR_seg hT_lim hδ_W hT_sub hφ_cd
  -- Step 3: Uniform `C_inv`.
  let l_abs_hi : ℝ := |l₀| + (k₀ - l₀) / 2
  let c_exp_lo : ℝ := Real.exp (-((R₀ + 2) ^ 2) / k₀) / (T_match + R₀ + 4)
  let α_lo : ℝ := ((k₀ - l₀) / 2) / (2 * k₀) ^ 2
  let B_hi : ℝ := (R₀ + 4) / (k₀ / 2)
  let c_low_lo : ℝ := min (α_lo / 2) (min (Real.sqrt (α_lo / 4)) (α_lo / (4 * B_hi)))
  let det_lo : ℝ := c_exp_lo ^ 2 * (|e₀| / 2) * (k₀ / 2) * (c_low_lo / 2)
  let C_inv : ℝ := (2 * M_dW * (1 + 2 * l_abs_hi) + 8 * |e₀|) / det_lo
  have hc_exp_lo_p : 0 < c_exp_lo := div_pos (Real.exp_pos _) (by linarith only [hT_match_pos, hR₀])
  have hα_lo_p : 0 < α_lo := div_pos (half_pos hkl_pos) (by positivity)
  have hB_hi_p : 0 < B_hi := div_pos (by linarith only [hR₀]) (half_pos hk₀)
  have hc_low_lo_p : 0 < c_low_lo := lt_min (half_pos hα_lo_p)
    (lt_min (Real.sqrt_pos.mpr (by linarith only [hα_lo_p])) (div_pos hα_lo_p (by positivity)))
  have hdet_lo_p : 0 < det_lo := by dsimp [det_lo]; positivity
  have hC_inv : 0 < C_inv := div_pos (by
    have : 0 ≤ l_abs_hi := by dsimp [l_abs_hi]; positivity
    positivity) hdet_lo_p
  exact ⟨{
    k₀ := k₀, l₀ := l₀, e₀ := e₀, u₀ := u₀, p₀ := p₀
    hk₀ := hk₀, hlk := hlk, he₀ := he₀, hkl_pos := hkl_pos, he₀_pos := he₀_pos
    C_ϑ_eff := C_ϑ_eff, hC_ϑ_eff := hC_ϑ_eff, hC_ϑ_eff_eq := rfl, T_lo_req := T_lo_req
    T_match := T_match, T_cut := T_cut
    hT_lo_eq := hT_lo_eq, hT_cut_eq := hT_cut_eq, hT_cut_def := rfl
    hT_lo_pos := hT_lo_pos, hT_cut_pos := hT_cut_pos, hT_match_pos := hT_match_pos
    hT_lo_param := hT_lo_param
    hR₀ := hR₀, R_seg := R_seg, hR_seg := hR_seg, hR_seg_eq := rfl, T_lim := T_lim, hT_lim := hT_lim, hT_lim_eq := rfl
    a_W := a_W, b_W := b_W, ha_W := ha_W, hb_W := hb_W, ha_W_eq := rfl, hb_W_eq := rfl
    δ_W := δ_W, φ_W := φ_W, hδ_W := hδ_W, hφ_cd := hφ_cd, hφ_ode := hφ_ode, hT_sub := hT_sub
    r_flow := r_flow, M_W := M_W, M_dW := M_dW, M_d2W := M_d2W
    hr_flow := hr_flow, hr_flow_lt := hr_flow_lt, hk₀_eq := rfl, hl₀_eq := rfl, he₀_eq := rfl, hu₀_eq := rfl, hp₀_eq := rfl, hM_W := hM_W, hM_dW := hM_dW, hM_d2W := hM_d2W
    hφ_bds := hφ_bds
    l_abs_hi := l_abs_hi, hl_abs_hi_eq := rfl, C_inv := C_inv, hC_inv := hC_inv
    c_exp_lo := c_exp_lo, α_lo := α_lo, B_hi := B_hi, c_low_lo := c_low_lo, det_lo := det_lo
    hc_exp_lo_p := hc_exp_lo_p, hα_lo_p := hα_lo_p, hB_hi_p := hB_hi_p
    hc_low_lo_p := hc_low_lo_p, hdet_lo_p := hdet_lo_p
    hc_exp_lo_eq := rfl, hα_lo_eq := rfl, hB_hi_eq := rfl, hc_low_lo_eq := rfl, hdet_lo_eq := rfl
    hC_inv_eq := rfl
  }, hT_cut_ge⟩



/-- Stage 2 bundle: box sizes, `RescaledStepData`, parameter ball `δ_c`, uniform `C_inv`,
and `mLim`/`C_1` bounds. -/
private structure ParamCtx {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} (F : FlowCtx A I G R₀) where
  u_abs_hi : ℝ
  hu_abs_hi_eq : u_abs_hi = |F.u₀| + G.r_u + 3
  hu_abs_hi_nn : 0 ≤ u_abs_hi
  R_big : ℝ
  hR_big_eq : R_big = max (F.M_W + 2) ((F.T_match + R₀ + 12) * u_abs_hi) + (F.T_match + R₀ + 12) + 6
  r_M : ℝ
  hR_big : 0 < R_big
  hr_M : 0 < r_M
  hr_M_lt : r_M < I.r_h / 2
  S : RescaledStepData A I R_big r_M
  δ_c : ℝ
  hδ_c : 0 < δ_c
  hδ_g : δ_c ≤ G.δ_g
  hδ_H : δ_c ≤ S.δ_H
  hδ_a : δ_c ≤ A.δ_a
  hδ_inv : δ_c ≤ I.δ_inv
  M_off : ℝ
  hM_off : 0 ≤ M_off
  hμ_bds : ∀ μ ∈ ball μ₀ δ_c,
      (F.k₀ / 2 ≤ A.k_loc μ ∧ A.k_loc μ ≤ 2 * F.k₀) ∧
      |A.k_loc μ - F.k₀| ≤ min (F.r_flow / 8) (min (r_M / 4) (F.k₀ / (16 * (F.T_match + 4)))) ∧
      (F.k₀ - F.l₀) / 2 ≤ A.k_loc μ - A.l_loc μ ∧ |A.l_loc μ| ≤ F.l_abs_hi ∧
      (|F.e₀| / 2 ≤ |e (A.a μ)| ∧ |e (A.a μ)| ≤ 2 * |F.e₀|) ∧
      |A.u0 μ - F.u₀| * (R₀ + 2) ≤ F.r_flow / 8 ∧ |A.u0 μ - F.u₀| ≤ min 1 (G.r_u / 8) ∧
      dist (limParamOf A μ) F.p₀ ≤ F.r_flow / 2 ∧
      |offset (A.a μ)| ≤ M_off
  hball_in : ∀ μ ∈ ball μ₀ δ_c, ∀ r' ∈ Icc (-F.R_seg) F.R_seg,
      ∀ p ∈ ball (limParamOf A μ) (F.r_flow / 4),
      ∀ Y ∈ ball (r', A.u0 μ * r', A.k_loc μ) (F.r_flow / 4),
      p ∈ closedBall F.p₀ F.r_flow ∧ Y ∈ closedBall (r', F.u₀ * r', F.k₀) F.r_flow ∧
      p ∈ ball F.p₀ F.δ_W ∧ Y ∈ ball (r', F.u₀ * r', F.k₀) F.δ_W
  hφ_line_μ : ∀ μ ∈ ball μ₀ δ_c, ∀ r' ∈ Icc (-F.R_seg) F.R_seg, ∀ t ∈ Icc F.a_W F.b_W,
      F.φ_W t (limParamOf A μ) (r', A.u0 μ * r', A.k_loc μ) =
        (r' + A.k_loc μ * t, A.u0 μ * (r' + A.k_loc μ * t), A.k_loc μ)
  R_norm : ℝ
  hR_norm_eq : R_norm = R_big + |F.k₀| + r_M + 2
  p_abs_hi : ℝ
  hp_abs_hi_eq : p_abs_hi = (2 * F.k₀ + F.l_abs_hi) + 2 * |F.e₀| + u_abs_hi * (2 * F.k₀) + 1
  M_W_f : ℝ
  hM_W_f_eq : M_W_f = max (R_norm + p_abs_hi) ((R_norm + p_abs_hi) * R_norm + p_abs_hi * R_norm)
  L_W : ℝ
  hL_W_eq : L_W = 2 * p_abs_hi + 2 * (R_norm + 1) + 2 * M_W_f + 4
  M_W_acc : ℝ
  hM_W_acc_eq : M_W_acc = L_W * M_W_f + 1
  hM_W_f_nn : 0 ≤ M_W_f
  hL_W_pos : 0 < L_W
  hM_W_acc_pos : 0 < M_W_acc
  hp_bds : ∀ μ ∈ ball μ₀ δ_c,
      |(limParamOf A μ).1| ≤ p_abs_hi ∧ |(limParamOf A μ).2.1| ≤ p_abs_hi ∧
      |(limParamOf A μ).2.2| ≤ p_abs_hi
  hnorm_of_box : ∀ Y : Three, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - F.k₀| ≤ r_M →
      ‖Y‖ ≤ R_norm
  hJ0_unif : ∀ μ ∈ ball μ₀ δ_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
      ∀ τL ∈ Icc ((F.T_match - 2) / A.k_loc μ) ((F.T_match + 2) / A.k_loc μ),
      ∀ τR ∈ Icc ((F.T_match - 2) / A.k_loc μ) ((F.T_match + 2) / A.k_loc μ),
      let F_L0 : Plane → ℝ := fun ZM =>
        let W := F.φ_W (-τL) (limParamOf A μ) (r, ZM.1, ZM.2)
        W.2.2 - mLim (A.aCoef μ) (e (A.a μ)) G.ξ_L (G.θbar_L μ) W.1 W.2.1
      let F_R0 : Plane → ℝ := fun ZM =>
        let W := F.φ_W τR (limParamOf A μ) (r, ZM.1, ZM.2)
        W.2.2 - mLim (A.aCoef μ) (e (A.a μ)) G.ξ_R (G.θbar_R μ) W.1 W.2.1
      ∃ J_eq : Plane ≃L[ℝ] Plane,
        (J_eq : Plane →L[ℝ] Plane) = fderiv ℝ (fun ZM : Plane => (F_L0 ZM, F_R0 ZM)) (A.u0 μ * r, A.k_loc μ) ∧
        ‖(J_eq.symm : Plane →L[ℝ] Plane)‖ ≤ F.C_inv
  c_E : ℝ
  hc_E : 0 < c_E
  hc_E_lt : c_E < 1 / 2
  hc_E_lo : c_E ≤ 1 / (max G.ξ_L G.ξ_R * (R_big + 1) ^ 2 + 1)
  C_1L : ℝ
  C_1R : ℝ
  hC_1L : 0 < C_1L
  hC_1R : 0 < C_1R
  hL_c1 : ∀ μ ∈ ball μ₀ G.δ_g, ∀ y : Three, y.1 ≤ Real.log (G.d₀ / 2) → y.2.1 ∈ Icc c_E (1 / 2) →
      ‖fderiv ℝ (fun z : Three => G.ϑ_L μ z - G.θbar_L μ (z.2.1, z.2.2)) y‖ ≤
        C_1L * Real.sqrt (Real.exp y.1)
  hR_c1 : ∀ μ ∈ ball μ₀ G.δ_g, ∀ y : Three, y.1 ≤ Real.log (G.d₀ / 2) → y.2.1 ∈ Icc c_E (1 / 2) →
      ‖fderiv ℝ (fun z : Three => G.ϑ_R μ z - G.θbar_R μ (z.2.1, z.2.2)) y‖ ≤
        C_1R * Real.sqrt (Real.exp y.1)
  K_g_L : ℝ
  K_g_R : ℝ
  hK_g_L_eq : K_g_L = 2 / G.ξ_L + u_abs_hi + 1
  hK_g_R_eq : K_g_R = 2 / G.ξ_R + u_abs_hi + 1
  M_m : ℝ
  L_m : ℝ
  hM_m_pos : 0 < M_m
  hL_m_pos : 0 < L_m
  hM_m_L : (2 * |F.e₀| + max G.E_L.C_ϑ G.E_R.C_ϑ * G.ξ_L) * (2 / G.ξ_L + u_abs_hi + 1) + 1 ≤ M_m
  hM_m_R : (2 * |F.e₀| + max G.E_L.C_ϑ G.E_R.C_ϑ * G.ξ_R) * (2 / G.ξ_R + u_abs_hi + 1) + 1 ≤ M_m
  hL_m_L : (2 * |F.e₀| + max G.E_L.C_ϑ G.E_R.C_ϑ * G.ξ_L) * (6 / G.ξ_L + 3 * u_abs_hi + 2) +
    max G.E_L.C_ϑ G.E_R.C_ϑ * G.ξ_L * (2 / G.ξ_L + u_abs_hi + 1) ^ 2 + 1 ≤ L_m
  hL_m_R : (2 * |F.e₀| + max G.E_L.C_ϑ G.E_R.C_ϑ * G.ξ_R) * (6 / G.ξ_R + 3 * u_abs_hi + 2) +
    max G.E_L.C_ϑ G.E_R.C_ϑ * G.ξ_R * (2 / G.ξ_R + u_abs_hi + 1) ^ 2 + 1 ≤ L_m



private lemma exists_paramCtx {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} (F : FlowCtx A I G R₀) (hR₀ : 0 < R₀) :
    Nonempty (ParamCtx F) := by
  classical
  have hμ₀_a : μ₀ ∈ ball μ₀ A.δ_a := mem_ball_self A.hδ_a
  -- Step 4: Box sizes `R_big`, `r_M` and `RescaledStepData`.
  let u_abs_hi : ℝ := |F.u₀| + G.r_u + 3
  have hu_abs_hi_nn : 0 ≤ u_abs_hi := by have := G.hr_u; dsimp [u_abs_hi]; positivity
  let R_big : ℝ := max (F.M_W + 2) ((F.T_match + R₀ + 12) * u_abs_hi) + (F.T_match + R₀ + 12) + 6
  let r_M : ℝ := min (I.r_h / 4) (F.k₀ / 4)
  have hR_big : 0 < R_big := by
    have : 0 < F.M_W + 2 := by linarith only [F.hM_W]
    have : 0 < max (F.M_W + 2) ((F.T_match + R₀ + 12) * u_abs_hi) := lt_of_lt_of_le this (le_max_left _ _)
    dsimp [R_big]; linarith only [this, F.hT_match_pos, hR₀]
  have hr_M : 0 < r_M := lt_min (by linarith only [I.hr_h]) (by linarith only [F.hk₀])
  have hr_M_lt : r_M < I.r_h / 2 := (min_le_left _ _).trans_lt (by linarith only [I.hr_h])
  obtain ⟨S⟩ := exists_rescaled_steps A I hR_big hr_M hr_M_lt
  -- Step 5: Parameter radius `δ_c`.
  have hk_ev : ∀ᶠ μ in 𝓝 μ₀, F.k₀ / 2 < A.k_loc μ ∧ A.k_loc μ < 2 * F.k₀ ∧
      |A.k_loc μ - F.k₀| < min (F.r_flow / 8) (min (r_M / 4) (F.k₀ / (16 * (F.T_match + 4)))) := by
    have hc := A.k_cont.continuousAt (isOpen_ball.mem_nhds hμ₀_a)
    have hεk : 0 < min (F.r_flow / 8) (min (r_M / 4) (F.k₀ / (16 * (F.T_match + 4)))) :=
      lt_min (by linarith only [F.hr_flow])
        (lt_min (by linarith only [hr_M]) (div_pos F.hk₀ (by linarith only [F.hT_match_pos])))
    exact ((hc.eventually (Ioo_mem_nhds (show F.k₀ / 2 < A.k_loc μ₀ by rw [← F.hk₀_eq]; linarith only [F.hk₀])
      (show A.k_loc μ₀ < 2 * F.k₀ by rw [← F.hk₀_eq]; linarith only [F.hk₀]))).and
      ((hc.eventually (by have h := Metric.ball_mem_nhds F.k₀ hεk; rwa [F.hk₀_eq] at h)).mono fun μ hμ => by
        have h' : |A.k_loc μ - F.k₀| < min (F.r_flow / 8) (min (r_M / 4) (F.k₀ / (16 * (F.T_match + 4)))) := by
          simpa [Real.dist_eq, ← F.hk₀_eq] using hμ
        exact h')).mono
      fun μ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩
  have hkl_ev : ∀ᶠ μ in 𝓝 μ₀, (F.k₀ - F.l₀) / 2 < A.k_loc μ - A.l_loc μ ∧ |A.l_loc μ - F.l₀| < (F.k₀ - F.l₀) / 2 := by
    have hc1 := (A.k_cont.sub A.l_cont).continuousAt (isOpen_ball.mem_nhds hμ₀_a)
    have hc2 := A.l_cont.continuousAt (isOpen_ball.mem_nhds hμ₀_a)
    exact (hc1.eventually (Ioi_mem_nhds (show (F.k₀ - F.l₀) / 2 < A.k_loc μ₀ - A.l_loc μ₀ by rw [← F.hk₀_eq, ← F.hl₀_eq]; linarith only [F.hkl_pos]))).and
      ((hc2.eventually (by have h := Metric.ball_mem_nhds F.l₀ (half_pos F.hkl_pos); rwa [F.hl₀_eq] at h)).mono fun μ hμ => by
        rw [Real.dist_eq, ← F.hl₀_eq] at hμ; exact hμ)
  have he_ev : ∀ᶠ μ in 𝓝 μ₀, |F.e₀| / 2 < |e (A.a μ)| ∧ |e (A.a μ)| < 2 * |F.e₀| :=
    ((A.e_cont.continuousAt (isOpen_ball.mem_nhds hμ₀_a)).abs).eventually
      (Ioo_mem_nhds (show |F.e₀| / 2 < |e (A.a μ₀)| by rw [← F.he₀_eq]; linarith only [F.he₀_pos])
        (show |e (A.a μ₀)| < 2 * |F.e₀| by rw [← F.he₀_eq]; linarith only [F.he₀_pos]))
  have hu_ev : ∀ᶠ μ in 𝓝 μ₀,
      |A.u0 μ - F.u₀| * (R₀ + 2) < F.r_flow / 8 ∧ |A.u0 μ - F.u₀| < min 1 (G.r_u / 8) := by
    have hc := A.u0_cont.continuousAt (isOpen_ball.mem_nhds hμ₀_a)
    have hε_u : 0 < min (min 1 (G.r_u / 8)) (F.r_flow / (8 * (R₀ + 2))) := by
      have := G.hr_u; have := F.hr_flow; positivity
    exact (hc.eventually (show ball F.u₀ (min (min 1 (G.r_u / 8)) (F.r_flow / (8 * (R₀ + 2)))) ∈ 𝓝 (A.u0 μ₀) by rw [F.hu₀_eq]; exact Metric.ball_mem_nhds _ hε_u)).mono fun μ hμ => by
      have hd : |A.u0 μ - F.u₀| < min (min 1 (G.r_u / 8)) (F.r_flow / (8 * (R₀ + 2))) := by
        simpa [Real.dist_eq] using hμ
      refine ⟨?_, hd.trans_le (min_le_left _ _)⟩
      have h1 := hd.trans_le (min_le_right _ _)
      have h2 := (lt_div_iff₀ (by linarith only [hR₀] : 0 < 8 * (R₀ + 2))).mp h1
      linarith only [h2]
  have hp_ev : ∀ᶠ μ in 𝓝 μ₀, dist (limParamOf A μ) F.p₀ < F.r_flow / 2 := by
    have hc : ContinuousAt (limParamOf A) μ₀ :=
      (A.aCoef_cont.prodMk (A.e_cont.prodMk A.v_cont)).continuousAt (isOpen_ball.mem_nhds hμ₀_a)
    exact hc.eventually (show ball F.p₀ (F.r_flow / 2) ∈ 𝓝 (limParamOf A μ₀) by rw [F.hp₀_eq]; exact Metric.ball_mem_nhds _ (half_pos F.hr_flow))
  have hoff_ev : ∀ᶠ μ in 𝓝 μ₀, |offset (A.a μ)| < |offset (A.a μ₀)| + 1 :=
    ((A.off_contAt hμ₀_a).abs).eventually (Iio_mem_nhds (by linarith))
  obtain ⟨δ_raw, hδ_raw, hδ_spec⟩ := Metric.eventually_nhds_iff.mp
    (hk_ev.and (hkl_ev.and (he_ev.and (hu_ev.and (hp_ev.and hoff_ev)))))
  let δ_c : ℝ := min δ_raw (min G.δ_g S.δ_H)
  have hδ_c : 0 < δ_c := lt_min hδ_raw (lt_min G.hδ_g S.hδ_H)
  have hδ_g : δ_c ≤ G.δ_g := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_H : δ_c ≤ S.δ_H := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_a : δ_c ≤ A.δ_a := hδ_g.trans (G.hδ_le.trans I.hδ_le)
  have hδ_inv : δ_c ≤ I.δ_inv := hδ_g.trans G.hδ_le
  let M_off : ℝ := |offset (A.a μ₀)| + 1
  have hM_off : 0 ≤ M_off := by dsimp [M_off]; positivity
  have hμ_bds : ∀ μ ∈ ball μ₀ δ_c,
      (F.k₀ / 2 ≤ A.k_loc μ ∧ A.k_loc μ ≤ 2 * F.k₀) ∧
      |A.k_loc μ - F.k₀| ≤ min (F.r_flow / 8) (min (r_M / 4) (F.k₀ / (16 * (F.T_match + 4)))) ∧
      (F.k₀ - F.l₀) / 2 ≤ A.k_loc μ - A.l_loc μ ∧ |A.l_loc μ| ≤ F.l_abs_hi ∧
      (|F.e₀| / 2 ≤ |e (A.a μ)| ∧ |e (A.a μ)| ≤ 2 * |F.e₀|) ∧
      |A.u0 μ - F.u₀| * (R₀ + 2) ≤ F.r_flow / 8 ∧ |A.u0 μ - F.u₀| ≤ min 1 (G.r_u / 8) ∧
      dist (limParamOf A μ) F.p₀ ≤ F.r_flow / 2 ∧
      |offset (A.a μ)| ≤ M_off := by
    intro μ hμ
    have hs := hδ_spec (mem_ball.mp (ball_subset_ball (min_le_left _ _) hμ))
    refine ⟨⟨hs.1.1.le, hs.1.2.1.le⟩, hs.1.2.2.le, hs.2.1.1.le, ?_,
      ⟨hs.2.2.1.1.le, hs.2.2.1.2.le⟩, hs.2.2.2.1.1.le, hs.2.2.2.1.2.le,
      hs.2.2.2.2.1.le, hs.2.2.2.2.2.le⟩
    have := abs_sub_abs_le_abs_sub (A.l_loc μ) F.l₀
    rw [F.hl_abs_hi_eq]; linarith only [this, hs.2.1.2]
  have hY_dist : ∀ μ ∈ ball μ₀ δ_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
      dist (r, A.u0 μ * r, A.k_loc μ) (r, F.u₀ * r, F.k₀) ≤ F.r_flow / 4 := by
    intro μ hμ r hr
    have hb := hμ_bds μ hμ
    have hr_abs : |r| ≤ R₀ + 2 := abs_le.mpr ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
    rw [dist_eq_norm]
    refine max_le ?_ (max_le ?_ ?_)
    · simp; exact (by linarith only [F.hr_flow] : 0 ≤ F.r_flow / 4)
    · change |A.u0 μ * r - F.u₀ * r| ≤ F.r_flow / 4
      rw [← sub_mul, abs_mul]
      have h := mul_le_mul_of_nonneg_left hr_abs (abs_nonneg (A.u0 μ - F.u₀))
      linarith only [h, hb.2.2.2.2.2.1, F.hr_flow]
    · change |A.k_loc μ - F.k₀| ≤ F.r_flow / 4
      exact (hb.2.1.trans (min_le_left _ _)).trans (by linarith only [F.hr_flow])
  have hball_in : ∀ μ ∈ ball μ₀ δ_c, ∀ r' ∈ Icc (-F.R_seg) F.R_seg,
      ∀ p ∈ ball (limParamOf A μ) (F.r_flow / 4),
      ∀ Y ∈ ball (r', A.u0 μ * r', A.k_loc μ) (F.r_flow / 4),
      p ∈ closedBall F.p₀ F.r_flow ∧ Y ∈ closedBall (r', F.u₀ * r', F.k₀) F.r_flow ∧
      p ∈ ball F.p₀ F.δ_W ∧ Y ∈ ball (r', F.u₀ * r', F.k₀) F.δ_W := by
    intro μ hμ r' hr' p hp Y hY
    have hb := hμ_bds μ hμ
    have hp_cl : p ∈ closedBall F.p₀ F.r_flow := mem_closedBall.mpr
      ((dist_triangle p (limParamOf A μ) F.p₀).trans (by
        have h1 := (mem_ball.mp hp).le
        linarith only [h1, hb.2.2.2.2.2.2.2.1, F.hr_flow]))
    have hY_cl : Y ∈ closedBall (r', F.u₀ * r', F.k₀) F.r_flow := mem_closedBall.mpr
      ((dist_triangle Y (r', A.u0 μ * r', A.k_loc μ) (r', F.u₀ * r', F.k₀)).trans (by
        have h1 := (mem_ball.mp hY).le
        have hr'' : r' ∈ Icc (-R₀ - 2) (R₀ + 2) := by
          rw [F.hR_seg_eq] at hr'; exact ⟨by linarith only [hr'.1], hr'.2⟩
        linarith only [h1, hY_dist μ hμ r' hr'', F.hr_flow]))
    exact ⟨hp_cl, hY_cl,
      closedBall_subset_ball (by linarith only [F.hr_flow_lt, F.hδ_W]) hp_cl,
      closedBall_subset_ball (by linarith only [F.hr_flow_lt, F.hδ_W]) hY_cl⟩
  have hφ_line_μ : ∀ μ ∈ ball μ₀ δ_c, ∀ r' ∈ Icc (-F.R_seg) F.R_seg, ∀ t ∈ Icc F.a_W F.b_W,
      F.φ_W t (limParamOf A μ) (r', A.u0 μ * r', A.k_loc μ) =
        (r' + A.k_loc μ * t, A.u0 μ * (r' + A.k_loc μ * t), A.k_loc μ) := by
    intro μ hμ r' hr' t ht
    have hb := hμ_bds μ hμ
    have hk_p : 0 < A.k_loc μ := by linarith only [F.hk₀, hb.1.1]
    obtain ⟨_, _, hpW, hYW⟩ := hball_in μ hμ r' hr' (limParamOf A μ) (mem_ball_self (by have := F.hr_flow; positivity))
      (r', A.u0 μ * r', A.k_loc μ) (mem_ball_self (by have := F.hr_flow; positivity))
    have h0 := F.hφ_ode r' hr' (limParamOf A μ) hpW (r', A.u0 μ * r', A.k_loc μ) hYW
    exact φ_W_line_param hk_p.ne' rfl (A.kl_prod μ (ball_subset_ball hδ_a hμ)) F.ha_W.le F.hb_W.le h0.1 h0.2 t ht
  -- Uniform `limField` bounds on `‖Y‖ ≤ R_norm`.
  let R_norm : ℝ := R_big + |F.k₀| + r_M + 2
  let p_abs_hi : ℝ := (2 * F.k₀ + F.l_abs_hi) + 2 * |F.e₀| + u_abs_hi * (2 * F.k₀) + 1
  let M_W_f : ℝ := max (R_norm + p_abs_hi) ((R_norm + p_abs_hi) * R_norm + p_abs_hi * R_norm)
  let L_W : ℝ := 2 * p_abs_hi + 2 * (R_norm + 1) + 2 * M_W_f + 4
  let M_W_acc : ℝ := L_W * M_W_f + 1
  have hM_W_f_nn : 0 ≤ M_W_f := le_trans (by
    have := F.hk₀; have := F.hkl_pos; dsimp [R_norm, p_abs_hi]; rw [F.hl_abs_hi_eq]; positivity) (le_max_left _ _)
  have hL_W_pos : 0 < L_W := by
    have := F.hk₀; have := F.hkl_pos; dsimp [L_W, p_abs_hi, R_norm]; rw [F.hl_abs_hi_eq]; positivity
  have hM_W_acc_pos : 0 < M_W_acc := by dsimp [M_W_acc]; positivity
  have hp_bds : ∀ μ ∈ ball μ₀ δ_c,
      |(limParamOf A μ).1| ≤ p_abs_hi ∧ |(limParamOf A μ).2.1| ≤ p_abs_hi ∧
      |(limParamOf A μ).2.2| ≤ p_abs_hi := fun μ hμ => by
    have hb := hμ_bds μ hμ
    have h1 : |(limParamOf A μ).1| ≤ 2 * F.k₀ + F.l_abs_hi := by
      change |A.k_loc μ + A.l_loc μ| ≤ _
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_of_pos (by linarith only [F.hk₀, hb.1.1])]; exact hb.1.2) hb.2.2.2.1)
    have h2 : |(limParamOf A μ).2.1| ≤ 2 * |F.e₀| := hb.2.2.2.2.1.2
    have h3 : |(limParamOf A μ).2.2| ≤ u_abs_hi * (2 * F.k₀) := by
      have hv_eq : v (A.a μ) = A.u0 μ * A.k_loc μ := (A.u0_mul_k (ball_subset_ball hδ_a hμ)).symm
      change |v (A.a μ)| ≤ _
      rw [hv_eq, abs_mul, abs_of_pos (show 0 < A.k_loc μ by linarith only [F.hk₀, hb.1.1])]
      have hu_a : |A.u0 μ| ≤ u_abs_hi := by
        have h_1 := abs_sub_abs_le_abs_sub (A.u0 μ) F.u₀
        have h_2 := hb.2.2.2.2.2.2.1.trans (min_le_left _ _)
        dsimp [u_abs_hi]; linarith only [h_1, h_2, G.hr_u]
      exact mul_le_mul hu_a hb.1.2 (show 0 ≤ A.k_loc μ by linarith only [F.hk₀, hb.1.1]) hu_abs_hi_nn
    dsimp [p_abs_hi]
    have hnn1 : 0 ≤ u_abs_hi * (2 * F.k₀) := mul_nonneg hu_abs_hi_nn (by linarith only [F.hk₀])
    have hnn2 : 0 ≤ F.l_abs_hi := by rw [F.hl_abs_hi_eq]; linarith only [abs_nonneg F.l₀, F.hkl_pos]
    refine ⟨by linarith only [h1, abs_nonneg F.e₀, hnn1],
            by linarith only [h2, F.hk₀, hnn2, hnn1],
            by linarith only [h3, F.hk₀, hnn2, abs_nonneg F.e₀]⟩
  have hnorm_of_box : ∀ Y : Three, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - F.k₀| ≤ r_M →
      ‖Y‖ ≤ R_norm := fun Y h1 h2 h3 => by
    have hY3 : |Y.2.2| ≤ |F.k₀| + r_M := by
      have := abs_sub_abs_le_abs_sub Y.2.2 F.k₀; linarith only [this, h3]
    refine max_le (by dsimp [R_norm]; linarith only [h1, abs_nonneg F.k₀, hr_M])
      (max_le (by dsimp [R_norm]; linarith only [h2, abs_nonneg F.k₀, hr_M])
        (by dsimp [R_norm]; linarith only [hY3, hR_big]))
  -- Uniform `F.C_inv` check at every `μ ∈ ball μ₀ δ_c`.
  have hJ0_unif : ∀ μ ∈ ball μ₀ δ_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
      ∀ τL ∈ Icc ((F.T_match - 2) / A.k_loc μ) ((F.T_match + 2) / A.k_loc μ),
      ∀ τR ∈ Icc ((F.T_match - 2) / A.k_loc μ) ((F.T_match + 2) / A.k_loc μ),
      let F_L0 : Plane → ℝ := fun ZM =>
        let W := F.φ_W (-τL) (limParamOf A μ) (r, ZM.1, ZM.2)
        W.2.2 - mLim (A.aCoef μ) (e (A.a μ)) G.ξ_L (G.θbar_L μ) W.1 W.2.1
      let F_R0 : Plane → ℝ := fun ZM =>
        let W := F.φ_W τR (limParamOf A μ) (r, ZM.1, ZM.2)
        W.2.2 - mLim (A.aCoef μ) (e (A.a μ)) G.ξ_R (G.θbar_R μ) W.1 W.2.1
      ∃ J_eq : Plane ≃L[ℝ] Plane,
        (J_eq : Plane →L[ℝ] Plane) = fderiv ℝ (fun ZM : Plane => (F_L0 ZM, F_R0 ZM)) (A.u0 μ * r, A.k_loc μ) ∧
        ‖(J_eq.symm : Plane →L[ℝ] Plane)‖ ≤ F.C_inv := by
    intro μ hμ r hr τL hτL τR hτR F_L0 F_R0
    have hb := hμ_bds μ hμ
    have hμ_a := ball_subset_ball hδ_a hμ
    have hμ_g := ball_subset_ball hδ_g hμ
    have hk_p : 0 < A.k_loc μ := by linarith only [F.hk₀, hb.1.1]
    have hlk_μ : A.l_loc μ < A.k_loc μ := by linarith only [F.hkl_pos, hb.2.2.1]
    have he_ne : e (A.a μ) ≠ 0 := A.e_ne μ hμ_a
    have hτ_sub_μ : Icc (-((F.T_match + R₀ + 6) / A.k_loc μ)) ((F.T_match + R₀ + 6) / A.k_loc μ) ⊆ Ioo F.a_W F.b_W := by
      have hhi : (F.T_match + R₀ + 6) / A.k_loc μ ≤ F.T_lim := by
        rw [F.hT_lim_eq]
        exact div_le_div₀ (by linarith only [F.hT_match_pos, hR₀]) (by linarith only [F.hT_match_pos, hR₀]) (half_pos F.hk₀) hb.1.1
      exact fun t ht => F.hT_sub ⟨by linarith only [ht.1, hhi], by linarith only [ht.2, hhi]⟩
    have hM_dW_μ : ∀ r' ∈ Icc (-R₀ - 2) (R₀ + 2),
        ∀ τ ∈ Icc ((F.T_match - 2) / A.k_loc μ) ((F.T_match + 2) / A.k_loc μ),
        ‖fderiv ℝ (F.φ_W (-τ) (limParamOf A μ)) (r', A.u0 μ * r', A.k_loc μ)‖ ≤ F.M_dW ∧
        ‖fderiv ℝ (F.φ_W τ (limParamOf A μ)) (r', A.u0 μ * r', A.k_loc μ)‖ ≤ F.M_dW := by
      intro r' hr' τ hτ
      have hτ_hi : τ ≤ F.T_lim := hτ.2.trans (by
        rw [F.hT_lim_eq]
        exact div_le_div₀ (by linarith only [F.hT_match_pos, hR₀]) (by linarith only [F.hT_match_pos, hR₀]) (half_pos F.hk₀) hb.1.1)
      have hτ_nn : 0 ≤ τ := (div_nonneg (by linarith only [F.hT_lo_pos, hR₀, F.hT_lo_eq]) hk_p.le).trans hτ.1
      obtain ⟨hp_cl, hY_cl, _, _⟩ := hball_in μ hμ r' ⟨by rw [F.hR_seg_eq]; linarith only [hr'.1], by rw [F.hR_seg_eq]; exact hr'.2⟩
        (limParamOf A μ) (mem_ball_self (by have := F.hr_flow; positivity))
        (r', A.u0 μ * r', A.k_loc μ) (mem_ball_self (by have := F.hr_flow; positivity))
      exact ⟨(F.hφ_bds (-τ) ⟨by linarith only [hτ_hi], by linarith only [hτ_nn, F.hT_lim]⟩ r'
                ⟨by rw [F.hR_seg_eq]; linarith only [hr'.1], by rw [F.hR_seg_eq]; exact hr'.2⟩ _ hp_cl _ hY_cl).2.1,
             (F.hφ_bds τ ⟨by linarith only [hτ_nn, F.hT_lim], hτ_hi⟩ r'
                ⟨by rw [F.hR_seg_eq]; linarith only [hr'.1], by rw [F.hR_seg_eq]; exact hr'.2⟩ _ hp_cl _ hY_cl).2.1⟩
    have hθL_cd : ContDiff ℝ 2 (G.θbar_L μ) := by
      rw [G.θbar_L_eq μ, G.hξ_L_eq]
      exact (G.E_L.θbar_cdb μ (ball_subset_ball G.hδ_L hμ_g)).contDiff.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ))
    have hθR_cd : ContDiff ℝ 2 (G.θbar_R μ) := by
      rw [G.θbar_R_eq μ, G.hξ_R_eq]
      exact (G.E_R.θbar_cdb μ (ball_subset_ball G.hδ_R hμ_g)).contDiff.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ))
    have hθL_u0 : ∀ E₀ ∈ Icc (0 : ℝ) 1, G.θbar_L μ (E₀, (limParamOf A μ).2.2 / A.k_loc μ) = 0 := by
      rw [G.θbar_L_eq μ, G.hξ_L_eq]; exact G.E_L.θbar_u0 μ (ball_subset_ball G.hδ_L hμ_g)
    have hθR_u0 : ∀ E₀ ∈ Icc (0 : ℝ) 1, G.θbar_R μ (E₀, (limParamOf A μ).2.2 / A.k_loc μ) = 0 := by
      rw [G.θbar_R_eq μ, G.hξ_R_eq]; exact G.E_R.θbar_u0 μ (ball_subset_ball G.hδ_R hμ_g)
    have hθL_du : ∀ p : Plane, |fderiv ℝ (G.θbar_L μ) p (0, 1)| ≤ F.C_ϑ_eff * G.ξ_L * |p.1| := fun p => by
      rw [G.θbar_L_eq μ, G.hξ_L_eq, F.hC_ϑ_eff_eq]
      exact (G.E_L.θbar_du_bd μ (ball_subset_ball G.hδ_L hμ_g) p).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) G.E_L.hξ₀.le) (abs_nonneg _))
    have hθR_du : ∀ p : Plane, |fderiv ℝ (G.θbar_R μ) p (0, 1)| ≤ F.C_ϑ_eff * G.ξ_R * |p.1| := fun p => by
      rw [G.θbar_R_eq μ, G.hξ_R_eq, F.hC_ϑ_eff_eq]
      exact (G.E_R.θbar_du_bd μ (ball_subset_ball G.hδ_R hμ_g) p).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) G.E_R.hξ₀.le) (abs_nonneg _))
    obtain ⟨_, hJ_μ⟩ := lim_pullback_jacobian (p₀ := limParamOf A μ)
      hk_p hlk_μ he_ne rfl (A.kl_prod μ hμ_a) F.hC_ϑ_eff G.hξ_L G.hξ_R hR₀ F.hM_dW.le
      (F.hT_lo_param hb.1.1 hb.1.2 hb.2.2.1 hb.2.2.2.2.1.1) le_rfl hτ_sub_μ (by have := F.hr_flow; positivity : 0 < F.r_flow / 4)
      (fun t ht r' hr' p hp Y hY => by
        have hr's : r' ∈ Icc (-F.R_seg) F.R_seg := by rw [F.hR_seg_eq]; exact ⟨by linarith only [hr'.1], hr'.2⟩
        obtain ⟨_, _, hpW, hYW⟩ := hball_in μ hμ r' hr's p hp Y hY
        exact F.hφ_cd t ht r' hr's p hpW Y hYW)
      (fun r' hr' p hp Y hY => by
        have hr's : r' ∈ Icc (-F.R_seg) F.R_seg := by rw [F.hR_seg_eq]; exact ⟨by linarith only [hr'.1], hr'.2⟩
        obtain ⟨_, _, hpW, hYW⟩ := hball_in μ hμ r' hr's p hp Y hY
        exact F.hφ_ode r' hr's p hpW Y hYW)
      (fun r' hr' t ht => hφ_line_μ μ hμ r' (by rw [F.hR_seg_eq]; exact ⟨by linarith only [hr'.1], hr'.2⟩) t ht)
      hM_dW_μ hθL_cd hθR_cd hθL_u0 hθR_u0 hθL_du hθR_du
    obtain ⟨J_eq, hJ_eq, hJ_norm⟩ := hJ_μ r hr τL hτL τR hτR
    refine ⟨J_eq, hJ_eq, hJ_norm.trans ?_⟩
    have hc_exp_ge : F.c_exp_lo ≤ Real.exp (-((R₀ + 2) ^ 2) / (2 * A.k_loc μ)) / (F.T_match + R₀ + 4) := by
      rw [F.hc_exp_lo_eq]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by linarith only [F.hT_match_pos, hR₀])
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) F.hk₀ (by linarith only [hb.1.1])
    have hα_ge : F.α_lo ≤ (A.k_loc μ - A.l_loc μ) / A.k_loc μ ^ 2 := by
      rw [F.hα_lo_eq]
      exact div_le_div₀ (by linarith only [F.hkl_pos, hb.2.2.1]) hb.2.2.1 (sq_pos_of_pos hk_p)
        (pow_le_pow_left₀ hk_p.le hb.1.2 2)
    have hB_le : (R₀ + 4) / A.k_loc μ ≤ F.B_hi := by
      rw [F.hB_hi_eq]
      exact div_le_div_of_nonneg_left (by linarith only [hR₀]) (half_pos F.hk₀) hb.1.1
    have hc_low_ge : F.c_low_lo ≤
        min (((A.k_loc μ - A.l_loc μ) / A.k_loc μ ^ 2) / 2)
          (min (Real.sqrt (((A.k_loc μ - A.l_loc μ) / A.k_loc μ ^ 2) / 4))
            (((A.k_loc μ - A.l_loc μ) / A.k_loc μ ^ 2) / (4 * ((R₀ + 4) / A.k_loc μ)))) := by
      rw [F.hc_low_lo_eq]
      exact min_le_min (by linarith only [hα_ge])
        (min_le_min (Real.sqrt_le_sqrt (by linarith only [hα_ge]))
          (div_le_div₀ (div_nonneg (by linarith only [F.hkl_pos, hb.2.2.1]) (sq_nonneg _)) hα_ge (by positivity) (by linarith only [hB_le])))
    have hdet_ge : F.det_lo ≤
        (Real.exp (-((R₀ + 2) ^ 2) / (2 * A.k_loc μ)) / (F.T_match + R₀ + 4)) ^ 2 *
        |(limParamOf A μ).2.1| * A.k_loc μ *
        (min (((A.k_loc μ - A.l_loc μ) / A.k_loc μ ^ 2) / 2)
          (min (Real.sqrt (((A.k_loc μ - A.l_loc μ) / A.k_loc μ ^ 2) / 4))
            (((A.k_loc μ - A.l_loc μ) / A.k_loc μ ^ 2) / (4 * ((R₀ + 4) / A.k_loc μ)))) / 2) := by
      rw [F.hdet_lo_eq]; have h1 := pow_le_pow_left₀ F.hc_exp_lo_p.le hc_exp_ge 2
      have h2 := mul_le_mul h1 hb.2.2.2.2.1.1 (half_pos F.he₀_pos).le (sq_nonneg _)
      have h3 := mul_le_mul h2 hb.1.1 (half_pos F.hk₀).le (by have := F.hc_exp_lo_p; have := F.he₀_pos; positivity)
      exact mul_le_mul h3 (by linarith only [hc_low_ge]) (by have := F.hc_low_lo_p; positivity) (by have := F.hc_exp_lo_p; have := F.he₀_pos; have := F.hk₀; positivity)
    have hnum_le : 2 * F.M_dW * (1 + 2 * |A.l_loc μ|) + 4 * |(limParamOf A μ).2.1| ≤
        2 * F.M_dW * (1 + 2 * F.l_abs_hi) + 8 * |F.e₀| := by
      have h1 := mul_le_mul_of_nonneg_left (show 1 + 2 * |A.l_loc μ| ≤ 1 + 2 * F.l_abs_hi by linarith only [hb.2.2.2.1]) (by have := F.hM_dW; positivity : 0 ≤ 2 * F.M_dW)
      have h2 : 4 * |(limParamOf A μ).2.1| ≤ 8 * |F.e₀| := by
        change 4 * |e (A.a μ)| ≤ 8 * |F.e₀|; linarith only [hb.2.2.2.2.1.2]
      linarith only [h1, h2]
    have hnum_nn : 0 ≤ 2 * F.M_dW * (1 + 2 * F.l_abs_hi) + 8 * |F.e₀| := by
      have hl_nn : 0 ≤ F.l_abs_hi := by rw [F.hl_abs_hi_eq]; linarith only [abs_nonneg F.l₀, F.hkl_pos]
      have h1 : 0 ≤ 2 * F.M_dW * (1 + 2 * F.l_abs_hi) := mul_nonneg (by have := F.hM_dW; positivity) (by linarith only [hl_nn])
      linarith only [h1, abs_nonneg F.e₀]
    rw [F.hC_inv_eq]; exact div_le_div₀ hnum_nn hnum_le F.hdet_lo_p hdet_ge
  -- Step 6: Uniform `mLim` `C^2` bounds and `C_1` constants for `c_E`.
  let c_E : ℝ := min (1 / 4) (1 / (max G.ξ_L G.ξ_R * (R_big + 1) ^ 2 + 1))
  have hc_E : 0 < c_E := lt_min (by norm_num)
    (div_pos one_pos (by have := mul_nonneg (le_trans G.hξ_L.le (le_max_left G.ξ_L G.ξ_R)) (sq_nonneg (R_big + 1)); linarith only [this]))
  have hc_E_lt : c_E < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨C_1L, hC_1L, hL_c1⟩ := G.L_c1 c_E hc_E hc_E_lt
  obtain ⟨C_1R, hC_1R, hR_c1⟩ := G.R_c1 c_E hc_E hc_E_lt
  let K_g_L : ℝ := 2 / G.ξ_L + u_abs_hi + 1
  let K_g_R : ℝ := 2 / G.ξ_R + u_abs_hi + 1
  let K_g'L : ℝ := 6 / G.ξ_L + 3 * u_abs_hi + 2
  let K_g'R : ℝ := 6 / G.ξ_R + 3 * u_abs_hi + 2
  let B_θL : ℝ := F.C_ϑ_eff * G.ξ_L
  let B_θR : ℝ := F.C_ϑ_eff * G.ξ_R
  let M_m : ℝ := max ((2 * |F.e₀| + B_θL) * K_g_L) ((2 * |F.e₀| + B_θR) * K_g_R) + 1
  let L_m : ℝ := max ((2 * |F.e₀| + B_θL) * K_g'L + B_θL * K_g_L ^ 2)
    ((2 * |F.e₀| + B_θR) * K_g'R + B_θR * K_g_R ^ 2) + 1
  have hM_m_pos : 0 < M_m := by
    have h1 : 0 ≤ (2 * |F.e₀| + B_θL) * K_g_L :=
      mul_nonneg (by have := G.hξ_L; have := F.hC_ϑ_eff; positivity) (by have := G.hξ_L; dsimp [K_g_L]; positivity)
    exact lt_of_lt_of_le zero_lt_one (by dsimp [M_m]; linarith [le_max_left ((2 * |F.e₀| + B_θL) * K_g_L) ((2 * |F.e₀| + B_θR) * K_g_R)])
  have hL_m_pos : 0 < L_m := by
    have h1 : 0 ≤ (2 * |F.e₀| + B_θL) * K_g'L + B_θL * K_g_L ^ 2 := by
      have := G.hξ_L; have := F.hC_ϑ_eff; dsimp [B_θL, K_g'L, K_g_L]; positivity
    exact lt_of_lt_of_le zero_lt_one (by dsimp [L_m]; linarith [le_max_left ((2 * |F.e₀| + B_θL) * K_g'L + B_θL * K_g_L ^ 2) ((2 * |F.e₀| + B_θR) * K_g'R + B_θR * K_g_R ^ 2)])
  have hM_m_L : (2 * |F.e₀| + B_θL) * K_g_L + 1 ≤ M_m := by
    dsimp [M_m]; linarith [le_max_left ((2 * |F.e₀| + B_θL) * K_g_L) ((2 * |F.e₀| + B_θR) * K_g_R)]
  have hM_m_R : (2 * |F.e₀| + B_θR) * K_g_R + 1 ≤ M_m := by
    dsimp [M_m]; linarith [le_max_right ((2 * |F.e₀| + B_θL) * K_g_L) ((2 * |F.e₀| + B_θR) * K_g_R)]
  have hL_m_L : (2 * |F.e₀| + B_θL) * K_g'L + B_θL * K_g_L ^ 2 + 1 ≤ L_m := by
    dsimp [L_m]; linarith [le_max_left ((2 * |F.e₀| + B_θL) * K_g'L + B_θL * K_g_L ^ 2)
      ((2 * |F.e₀| + B_θR) * K_g'R + B_θR * K_g_R ^ 2)]
  have hL_m_R : (2 * |F.e₀| + B_θR) * K_g'R + B_θR * K_g_R ^ 2 + 1 ≤ L_m := by
    dsimp [L_m]; linarith [le_max_right ((2 * |F.e₀| + B_θL) * K_g'L + B_θL * K_g_L ^ 2)
      ((2 * |F.e₀| + B_θR) * K_g'R + B_θR * K_g_R ^ 2)]
  exact ⟨{
    u_abs_hi := u_abs_hi, hu_abs_hi_eq := rfl, hu_abs_hi_nn := hu_abs_hi_nn
    R_big := R_big, hR_big_eq := rfl, r_M := r_M, hR_big := hR_big, hr_M := hr_M, hr_M_lt := hr_M_lt
    S := S
    δ_c := δ_c, hδ_c := hδ_c, hδ_g := hδ_g, hδ_H := hδ_H, hδ_a := hδ_a, hδ_inv := hδ_inv
    M_off := M_off, hM_off := hM_off
    hμ_bds := hμ_bds, hball_in := hball_in, hφ_line_μ := hφ_line_μ
    R_norm := R_norm, hR_norm_eq := rfl, p_abs_hi := p_abs_hi, hp_abs_hi_eq := rfl
    M_W_f := M_W_f, hM_W_f_eq := rfl, L_W := L_W, hL_W_eq := rfl, M_W_acc := M_W_acc, hM_W_acc_eq := rfl
    hM_W_f_nn := hM_W_f_nn, hL_W_pos := hL_W_pos, hM_W_acc_pos := hM_W_acc_pos
    hp_bds := hp_bds, hnorm_of_box := hnorm_of_box, hJ0_unif := hJ0_unif
    c_E := c_E, hc_E := hc_E, hc_E_lt := hc_E_lt, hc_E_lo := min_le_right _ _
    C_1L := C_1L, C_1R := C_1R, hC_1L := hC_1L, hC_1R := hC_1R, hL_c1 := hL_c1, hR_c1 := hR_c1
    K_g_L := K_g_L, K_g_R := K_g_R, hK_g_L_eq := rfl, hK_g_R_eq := rfl
    M_m := M_m, L_m := L_m, hM_m_pos := hM_m_pos, hL_m_pos := hL_m_pos
    hM_m_L := by simpa only [B_θL, F.hC_ϑ_eff_eq] using hM_m_L
    hM_m_R := by simpa only [B_θR, F.hC_ϑ_eff_eq] using hM_m_R
    hL_m_L := by simpa only [B_θL, F.hC_ϑ_eff_eq] using hL_m_L
    hL_m_R := by simpa only [B_θR, F.hC_ϑ_eff_eq] using hL_m_R
  }⟩



/-- Bundled constants, tube flow, rescaled step data, and uniform bounds for
`exists_central_data`. Using structure fields prevents `whnf` from unfolding deep
`let`-DAGs or `min` chains during proof checking. -/
private structure CentralCtx {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (R₀ : ℝ) where
  k₀ : ℝ
  l₀ : ℝ
  e₀ : ℝ
  u₀ : ℝ
  p₀ : LimParam
  hk₀ : 0 < k₀
  hlk : l₀ < k₀
  he₀ : e₀ ≠ 0
  hkl_pos : 0 < k₀ - l₀
  he₀_pos : 0 < |e₀|
  C_ϑ_eff : ℝ
  hC_ϑ_eff : 0 < C_ϑ_eff
  hC_ϑ_eff_eq : C_ϑ_eff = max G.E_L.C_ϑ G.E_R.C_ϑ
  T_lo_req : ℝ
  T_match : ℝ
  T_cut : ℝ
  hT_lo_eq : T_match - R₀ - 4 = T_lo_req
  hT_cut_eq : T_cut = T_lo_req + 1
  hT_cut_def : T_cut = T_match - R₀ - 3
  hT_lo_pos : 0 < T_lo_req
  hT_cut_pos : 2 ≤ T_cut
  hT_match_pos : 0 < T_match
  hT_lo_param : ∀ {k l e_c : ℝ},
      k₀ / 2 ≤ k → k ≤ 2 * k₀ → (k₀ - l₀) / 2 ≤ k - l → |e₀| / 2 ≤ |e_c| →
      let T_lo := T_match - R₀ - 4
      let R_bd := R₀ + 2
      let C₀ := max (2 * C_ϑ_eff / |e_c|) 1
      0 < T_lo ∧ 2 * (R_bd + 2) ≤ T_lo ∧ C₀ ≤ T_lo ^ 2 / 4 ∧
      (∀ T ≥ T_lo,
        let Δ := (2 * k / T) * Real.log (1 + 2 * C₀ / (k - l))
        Δ ≤ T / 2 ∧ (C₀ / (k * T)) * Δ ≤ 1 / 4) ∧
      4 ≤ G.ξ_L * T_lo ^ 2 ∧ 4 ≤ G.ξ_R * T_lo ^ 2
  R_seg : ℝ
  hR₀ : 0 < R₀
  hR_seg : 0 < R_seg
  hR_seg_eq : R_seg = R₀ + 2
  T_lim : ℝ
  hT_lim : 0 < T_lim
  hT_lim_eq : T_lim = (T_match + R₀ + 10) / (k₀ / 2)
  a_W : ℝ
  b_W : ℝ
  ha_W : a_W < 0
  hb_W : 0 < b_W
  ha_W_eq : a_W = -(T_lim + 1)
  hb_W_eq : b_W = T_lim + 1
  δ_W : ℝ
  φ_W : ℝ → LimParam → Three → Three
  hδ_W : 0 < δ_W
  hφ_cd : ∀ t ∈ Ioo a_W b_W, ∀ r' ∈ Icc (-R_seg) R_seg,
      ∀ p ∈ ball p₀ δ_W, ∀ Y ∈ ball (r', u₀ * r', k₀) δ_W,
      ContDiffAt ℝ ∞ (fun q : ℝ × LimParam × Three => φ_W q.1 q.2.1 q.2.2) (t, p, Y)
  hφ_ode : ∀ r' ∈ Icc (-R_seg) R_seg,
      ∀ p ∈ ball p₀ δ_W, ∀ Y ∈ ball (r', u₀ * r', k₀) δ_W,
      φ_W 0 p Y = Y ∧
      ∀ t ∈ Icc a_W b_W, HasDerivWithinAt (fun s => φ_W s p Y) (limField p (φ_W t p Y)) (Icc a_W b_W) t
  hT_sub : Icc (-T_lim) T_lim ⊆ Ioo a_W b_W
  r_flow : ℝ
  M_W : ℝ
  M_dW : ℝ
  M_d2W : ℝ
  hr_flow : 0 < r_flow
  hr_flow_lt : r_flow < δ_W / 2
  hk₀_eq : k₀ = A.k_loc μ₀
  hl₀_eq : l₀ = A.l_loc μ₀
  he₀_eq : e₀ = e (A.a μ₀)
  hu₀_eq : u₀ = A.u0 μ₀
  hp₀_eq : p₀ = limParamOf A μ₀
  hM_W : 0 < M_W
  hM_dW : 0 < M_dW
  hM_d2W : 0 < M_d2W
  hφ_bds : ∀ t ∈ Icc (-T_lim) T_lim, ∀ r' ∈ Icc (-R_seg) R_seg,
      ∀ p ∈ closedBall p₀ r_flow, ∀ Y ∈ closedBall (r', u₀ * r', k₀) r_flow,
      ‖φ_W t p Y‖ ≤ M_W ∧
      ‖fderiv ℝ (φ_W t p) Y‖ ≤ M_dW ∧
      ‖fderiv ℝ (fderiv ℝ (φ_W t p)) Y‖ ≤ M_d2W
  l_abs_hi : ℝ
  hl_abs_hi_eq : l_abs_hi = |l₀| + (k₀ - l₀) / 2
  C_inv : ℝ
  hC_inv : 0 < C_inv
  u_abs_hi : ℝ
  hu_abs_hi_eq : u_abs_hi = |u₀| + G.r_u + 3
  hu_abs_hi_nn : 0 ≤ u_abs_hi
  R_big : ℝ
  hR_big_eq : R_big = max (M_W + 2) ((T_match + R₀ + 12) * u_abs_hi) + (T_match + R₀ + 12) + 6
  r_M : ℝ
  hR_big : 0 < R_big
  hr_M : 0 < r_M
  hr_M_lt : r_M < I.r_h / 2
  S : RescaledStepData A I R_big r_M
  δ_c : ℝ
  hδ_c : 0 < δ_c
  hδ_g : δ_c ≤ G.δ_g
  hδ_H : δ_c ≤ S.δ_H
  hδ_a : δ_c ≤ A.δ_a
  hδ_inv : δ_c ≤ I.δ_inv
  M_off : ℝ
  hM_off : 0 ≤ M_off
  hμ_bds : ∀ μ ∈ ball μ₀ δ_c,
      (k₀ / 2 ≤ A.k_loc μ ∧ A.k_loc μ ≤ 2 * k₀) ∧
      |A.k_loc μ - k₀| ≤ min (r_flow / 8) (min (r_M / 4) (k₀ / (16 * (T_match + 4)))) ∧
      (k₀ - l₀) / 2 ≤ A.k_loc μ - A.l_loc μ ∧ |A.l_loc μ| ≤ l_abs_hi ∧
      (|e₀| / 2 ≤ |e (A.a μ)| ∧ |e (A.a μ)| ≤ 2 * |e₀|) ∧
      |A.u0 μ - u₀| * (R₀ + 2) ≤ r_flow / 8 ∧ |A.u0 μ - u₀| ≤ min 1 (G.r_u / 8) ∧
      dist (limParamOf A μ) p₀ ≤ r_flow / 2 ∧
      |offset (A.a μ)| ≤ M_off
  hball_in : ∀ μ ∈ ball μ₀ δ_c, ∀ r' ∈ Icc (-R_seg) R_seg,
      ∀ p ∈ ball (limParamOf A μ) (r_flow / 4),
      ∀ Y ∈ ball (r', A.u0 μ * r', A.k_loc μ) (r_flow / 4),
      p ∈ closedBall p₀ r_flow ∧ Y ∈ closedBall (r', u₀ * r', k₀) r_flow ∧
      p ∈ ball p₀ δ_W ∧ Y ∈ ball (r', u₀ * r', k₀) δ_W
  hφ_line_μ : ∀ μ ∈ ball μ₀ δ_c, ∀ r' ∈ Icc (-R_seg) R_seg, ∀ t ∈ Icc a_W b_W,
      φ_W t (limParamOf A μ) (r', A.u0 μ * r', A.k_loc μ) =
        (r' + A.k_loc μ * t, A.u0 μ * (r' + A.k_loc μ * t), A.k_loc μ)
  R_norm : ℝ
  hR_norm_eq : R_norm = R_big + |k₀| + r_M + 2
  p_abs_hi : ℝ
  hp_abs_hi_eq : p_abs_hi = (2 * k₀ + l_abs_hi) + 2 * |e₀| + u_abs_hi * (2 * k₀) + 1
  M_W_f : ℝ
  hM_W_f_eq : M_W_f = max (R_norm + p_abs_hi) ((R_norm + p_abs_hi) * R_norm + p_abs_hi * R_norm)
  L_W : ℝ
  hL_W_eq : L_W = 2 * p_abs_hi + 2 * (R_norm + 1) + 2 * M_W_f + 4
  M_W_acc : ℝ
  hM_W_acc_eq : M_W_acc = L_W * M_W_f + 1
  hM_W_f_nn : 0 ≤ M_W_f
  hL_W_pos : 0 < L_W
  hM_W_acc_pos : 0 < M_W_acc
  hp_bds : ∀ μ ∈ ball μ₀ δ_c,
      |(limParamOf A μ).1| ≤ p_abs_hi ∧ |(limParamOf A μ).2.1| ≤ p_abs_hi ∧
      |(limParamOf A μ).2.2| ≤ p_abs_hi
  hnorm_of_box : ∀ Y : Three, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - k₀| ≤ r_M →
      ‖Y‖ ≤ R_norm
  hJ0_unif : ∀ μ ∈ ball μ₀ δ_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
      ∀ τL ∈ Icc ((T_match - 2) / A.k_loc μ) ((T_match + 2) / A.k_loc μ),
      ∀ τR ∈ Icc ((T_match - 2) / A.k_loc μ) ((T_match + 2) / A.k_loc μ),
      let F_L0 : Plane → ℝ := fun ZM =>
        let W := φ_W (-τL) (limParamOf A μ) (r, ZM.1, ZM.2)
        W.2.2 - mLim (A.aCoef μ) (e (A.a μ)) G.ξ_L (G.θbar_L μ) W.1 W.2.1
      let F_R0 : Plane → ℝ := fun ZM =>
        let W := φ_W τR (limParamOf A μ) (r, ZM.1, ZM.2)
        W.2.2 - mLim (A.aCoef μ) (e (A.a μ)) G.ξ_R (G.θbar_R μ) W.1 W.2.1
      ∃ J_eq : Plane ≃L[ℝ] Plane,
        (J_eq : Plane →L[ℝ] Plane) = fderiv ℝ (fun ZM : Plane => (F_L0 ZM, F_R0 ZM)) (A.u0 μ * r, A.k_loc μ) ∧
        ‖(J_eq.symm : Plane →L[ℝ] Plane)‖ ≤ C_inv
  c_E : ℝ
  hc_E : 0 < c_E
  hc_E_lt : c_E < 1 / 2
  hc_E_lo : c_E ≤ 1 / (max G.ξ_L G.ξ_R * (R_big + 1) ^ 2 + 1)
  C_1L : ℝ
  C_1R : ℝ
  hC_1L : 0 < C_1L
  hC_1R : 0 < C_1R
  hL_c1 : ∀ μ ∈ ball μ₀ G.δ_g, ∀ y : Three, y.1 ≤ Real.log (G.d₀ / 2) → y.2.1 ∈ Icc c_E (1 / 2) →
      ‖fderiv ℝ (fun z : Three => G.ϑ_L μ z - G.θbar_L μ (z.2.1, z.2.2)) y‖ ≤
        C_1L * Real.sqrt (Real.exp y.1)
  hR_c1 : ∀ μ ∈ ball μ₀ G.δ_g, ∀ y : Three, y.1 ≤ Real.log (G.d₀ / 2) → y.2.1 ∈ Icc c_E (1 / 2) →
      ‖fderiv ℝ (fun z : Three => G.ϑ_R μ z - G.θbar_R μ (z.2.1, z.2.2)) y‖ ≤
        C_1R * Real.sqrt (Real.exp y.1)
  K_g_L : ℝ
  K_g_R : ℝ
  hK_g_L_eq : K_g_L = 2 / G.ξ_L + u_abs_hi + 1
  hK_g_R_eq : K_g_R = 2 / G.ξ_R + u_abs_hi + 1
  M_m : ℝ
  L_m : ℝ
  hM_m_pos : 0 < M_m
  hL_m_pos : 0 < L_m
  hM_m_L : (2 * |e₀| + max G.E_L.C_ϑ G.E_R.C_ϑ * G.ξ_L) * (2 / G.ξ_L + u_abs_hi + 1) + 1 ≤ M_m
  hM_m_R : (2 * |e₀| + max G.E_L.C_ϑ G.E_R.C_ϑ * G.ξ_R) * (2 / G.ξ_R + u_abs_hi + 1) + 1 ≤ M_m
  hL_m_L : (2 * |e₀| + max G.E_L.C_ϑ G.E_R.C_ϑ * G.ξ_L) * (6 / G.ξ_L + 3 * u_abs_hi + 2) +
    max G.E_L.C_ϑ G.E_R.C_ϑ * G.ξ_L * (2 / G.ξ_L + u_abs_hi + 1) ^ 2 + 1 ≤ L_m
  hL_m_R : (2 * |e₀| + max G.E_L.C_ϑ G.E_R.C_ϑ * G.ξ_R) * (6 / G.ξ_R + 3 * u_abs_hi + 2) +
    max G.E_L.C_ϑ G.E_R.C_ϑ * G.ξ_R * (2 / G.ξ_R + u_abs_hi + 1) ^ 2 + 1 ≤ L_m
  K_rb_jac : ℝ
  hK_rb_jac_eq : K_rb_jac = (1 + M_m) * M_d2W + M_dW ^ 2 * L_m + 1
  hK_rb_jac : 0 < K_rb_jac
  r_b : ℝ
  hr_b : 0 < r_b
  hrb_flow : r_b ≤ r_flow / 8
  hrb_1 : M_dW * r_b ≤ 1 / 4
  hrb_M : M_dW * r_b ≤ r_M / 4
  hrb_u : M_dW * r_b ≤ G.r_u * (T_cut + 1) / (16 * (u_abs_hi + 2))
  hrb_jac : K_rb_jac * r_b ≤ 1 / (6 * C_inv)
  T_max : ℝ
  hT_max_pos : 0 < T_max
  hT_max_eq : T_max = (T_match + 2) / (k₀ / 2)
  hT_max_le_lim : T_max ≤ T_lim
  E_c0_const : ℝ
  hE_c0_eq : E_c0_const = Real.exp (L_W * T_max) * ((S.C_H + M_W_acc) * T_max) + 1
  hE_c0_pos : 0 < E_c0_const
  M1_const : ℝ
  hM1_eq : M1_const = (S.C_H + 2 * E_c0_const) * M_dW + (M_dW * L_W + M_dW * L_W ^ 2) + 1
  E_c1_const : ℝ
  hE_c1_eq : E_c1_const = Real.exp (max L_W S.C_H * T_max) * (M1_const * T_max) + 1
  hE_c1_pos : 0 < E_c1_const
  C_f0 : ℝ
  hC_f0_eq : C_f0 = (1 + M_m) * E_c0_const + G.K_sup * R_big + 1
  hC_f0 : 0 < C_f0
  C_lin : ℝ
  hC_lin_eq : C_lin = 2 * C_inv * C_f0
  hC_lin : 0 < C_lin
  C_end : ℝ
  hC_end_eq : C_end = (1 + u_abs_hi) * (M_dW * C_lin + E_c0_const) + 1
  hC_end : 0 < C_end
  C_p : ℝ
  hC_p_eq : C_p = S.C_H + L_W * C_lin + 1
  hC_p : 0 < C_p
  K_h_jac : ℝ
  hK_h_jac_eq : K_h_jac = (1 + M_m) * E_c1_const + (M_dW + 1) * L_m * E_c0_const + 1
  K_sqrt_jac : ℝ
  hK_sqrt_jac_eq : K_sqrt_jac = (M_dW + 1) * max C_1L C_1R * Real.sqrt R_big * (max K_g_L K_g_R + 1) + 1
  hK_h_jac : 0 < K_h_jac
  hK_sqrt_jac : 0 < K_sqrt_jac
  M_dF : ℝ
  hM_dF_eq : M_dF = (2 + M_m) * (M_dW + 1) + 1
  hM_dF : 0 < M_dF
  K_exp_L : ℝ
  K_exp_R : ℝ
  K_exp : ℝ
  hK_exp_pos : 0 < K_exp
  hK_exp_L_eq : K_exp_L = Real.exp (2 * G.E_L.d₀ * (G.E_L.C_B * (G.E_L.d₀ + G.E_L.ξ₀)))
  hK_exp_R_eq : K_exp_R = Real.exp (2 * G.E_R.d₀ * (G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀)))
  hK_exp_ge_L : K_exp_L ≤ K_exp
  hK_exp_ge_R : K_exp_R ≤ K_exp
  hK_exp_one : 1 ≤ K_exp
  h_c : ℝ
  hh_c : 0 < h_c
  hh_le_S : ∀ h ∈ Ioo 0 h_c, h ≤ S.h_H / 2
  hh_sq : h_c ^ 2 ≤ I.ε_inv
  hh_r_box : ∀ h ∈ Ioo 0 h_c, h * R_big < A.r_box / 2
  hh_y_box : ∀ h ∈ Ioo 0 h_c, h ^ 2 * (R_big ^ 2 / 2 + |k₀| + r_M + M_off) < A.r_box / 2
  hh_step_d : ∀ h ∈ Ioo 0 h_c, h * R_big * K_exp ≤ G.d₀ / 2
  hh_step_u : ∀ h ∈ Ioo 0 h_c,
      h * R_big * K_exp * max (G.E_L.C_B * (G.E_L.d₀ + G.E_L.ξ₀)) (G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀)) ≤ G.r_u / 4
  hh_E0_1 : ∀ h ∈ Ioo 0 h_c, E_c0_const * h ≤ 1 / 4
  hh_E0_M : ∀ h ∈ Ioo 0 h_c, E_c0_const * h ≤ r_M / 4
  hh_E0_u : ∀ h ∈ Ioo 0 h_c, E_c0_const * h ≤ G.r_u * (T_cut + 1) / (16 * (u_abs_hi + 2))
  hh_jac_h : ∀ h ∈ Ioo 0 h_c, K_h_jac * h ≤ 1 / (12 * C_inv)
  hh_jac_sq : ∀ h ∈ Ioo 0 h_c, K_sqrt_jac * Real.sqrt h ≤ 1 / (12 * C_inv)
  hh_f0 : ∀ h ∈ Ioo 0 h_c, C_f0 * h ≤ r_b / (8 * C_inv)
  hh_pder : ∀ h ∈ Ioo 0 h_c, h * S.C_H * (1 + 2 * C_inv * M_dF) ≤ 1 / 2
  hh_end_half : ∀ h ∈ Ioo 0 h_c, C_end * h ≤ 1 / 2
  hh_E1_1 : ∀ h ∈ Ioo 0 h_c, E_c1_const * h ≤ 1
  hh_sq_1 : ∀ h ∈ Ioo 0 h_c, K_sqrt_jac * Real.sqrt h ≤ 1
  hh_cp_half : ∀ h ∈ Ioo 0 h_c, C_p * h ^ 2 ≤ 1 / 2
  hh_step_rb : ∀ h ∈ Ioo 0 h_c, h * (1 + u_abs_hi) * (M_W_f + S.C_H + 1) ≤ r_b / 4
  hh_k_step : ∀ h ∈ Ioo 0 h_c, h ≤ 1 / (4 * (2 * k₀))



private lemma exists_centralCtx {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) {R₀ T_min : ℝ} (hR₀ : 0 < R₀) (hT_min : 0 < T_min) :
    ∃ ctx : CentralCtx A I G R₀, T_min ≤ ctx.T_cut := by
  obtain ⟨F, hT_cut_ge⟩ := exists_flowCtx A I G hR₀ hT_min
  obtain ⟨P⟩ := exists_paramCtx F hR₀

  let r_flow := F.r_flow
  let M_W := F.M_W
  let M_dW := F.M_dW
  let M_d2W := F.M_d2W
  let hM_dW := F.hM_dW
  let k₀ := F.k₀
  let T_match := F.T_match
  let T_cut := F.T_cut
  let C_inv := F.C_inv
  let hC_inv := F.hC_inv
  let hk₀ := F.hk₀
  let hT_match_pos := F.hT_match_pos
  let u_abs_hi := P.u_abs_hi
  let hu_abs_hi_nn := P.hu_abs_hi_nn
  let R_big := P.R_big
  let hR_big := P.hR_big
  let r_M := P.r_M
  let hr_M := P.hr_M
  let S := P.S
  let M_off := P.M_off
  let M_W_f := P.M_W_f
  let L_W := P.L_W
  let M_W_acc := P.M_W_acc
  let hL_W_pos := P.hL_W_pos
  let hM_W_acc_pos := P.hM_W_acc_pos
  let C_1L := P.C_1L
  let C_1R := P.C_1R
  let hC_1L := P.hC_1L
  let hC_1R := P.hC_1R
  let K_g_L := P.K_g_L
  let K_g_R := P.K_g_R
  let M_m := P.M_m
  let L_m := P.L_m
  let hM_m_pos := P.hM_m_pos
  let hL_m_pos := P.hL_m_pos
  -- Step 7: Choose `r_b > 0` using a balanced `min` tree (depth ≤ 3).
  let K_rb_jac : ℝ := (1 + M_m) * M_d2W + M_dW ^ 2 * L_m + 1
  have hK_rb_jac : 0 < K_rb_jac := by have := F.hM_d2W; positivity
  let rb_a : ℝ := min (r_flow / 8) (1 / (4 * M_dW))
  let rb_b : ℝ := min (r_M / (4 * M_dW)) (G.r_u * (T_cut + 1) / (16 * M_dW * (u_abs_hi + 2)))
  let r_b : ℝ := min (min rb_a rb_b) (1 / (6 * C_inv * K_rb_jac))
  have hr_b : 0 < r_b := lt_min (lt_min (lt_min (by have := F.hr_flow; positivity) (by positivity))
    (lt_min (by positivity) (by have := G.hr_u; have := F.hT_cut_pos; positivity))) (by positivity)
  have hrb_flow : r_b ≤ r_flow / 8 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrb_1 : M_dW * r_b ≤ 1 / 4 := by
    have h : r_b ≤ 1 / (4 * M_dW) :=
      (min_le_left (min rb_a rb_b) _).trans ((min_le_left rb_a rb_b).trans (min_le_right _ _))
    have h' := (le_div_iff₀ (by positivity : 0 < 4 * M_dW)).mp h
    linarith only [h']
  have hrb_M : M_dW * r_b ≤ r_M / 4 := by
    have h : r_b ≤ r_M / (4 * M_dW) :=
      (min_le_left (min rb_a rb_b) _).trans ((min_le_right rb_a rb_b).trans (min_le_left _ _))
    have h' := (le_div_iff₀ (by positivity : 0 < 4 * M_dW)).mp h
    linarith only [h']
  have hrb_u : M_dW * r_b ≤ G.r_u * (T_cut + 1) / (16 * (u_abs_hi + 2)) := by
    have h : r_b ≤ G.r_u * (T_cut + 1) / (16 * M_dW * (u_abs_hi + 2)) :=
      (min_le_left (min rb_a rb_b) _).trans ((min_le_right rb_a rb_b).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity : 0 < 16 * (u_abs_hi + 2))]
    have h' := (le_div_iff₀ (by positivity : 0 < 16 * M_dW * (u_abs_hi + 2))).mp h
    linarith only [h']
  have hrb_jac : K_rb_jac * r_b ≤ 1 / (6 * C_inv) := by
    have h : r_b ≤ 1 / (6 * C_inv * K_rb_jac) := min_le_right (min rb_a rb_b) _
    calc K_rb_jac * r_b ≤ K_rb_jac * (1 / (6 * C_inv * K_rb_jac)) :=
          mul_le_mul_of_nonneg_left h hK_rb_jac.le
      _ = 1 / (6 * C_inv) := by field_simp [hK_rb_jac.ne', hC_inv.ne']
  -- Step 8: Uniform error constants and `h_c > 0` via a balanced depth-≤-4 `min` tree.
  let T_max : ℝ := (T_match + 2) / (k₀ / 2)
  have hT_max_pos : 0 < T_max := div_pos (by linarith only [hT_match_pos]) (half_pos hk₀)
  have hT_max_le_lim : T_max ≤ F.T_lim := by
    rw [F.hT_lim_eq]
    exact div_le_div_of_nonneg_right (by linarith only [hR₀]) (half_pos hk₀).le
  let E_c0_const : ℝ := Real.exp (L_W * T_max) * ((S.C_H + M_W_acc) * T_max) + 1
  have hE_c0_pos : 0 < E_c0_const := by have := S.hC_H; positivity
  let M1_const : ℝ := (S.C_H + 2 * E_c0_const) * M_dW + (M_dW * L_W + M_dW * L_W ^ 2) + 1
  let E_c1_const : ℝ := Real.exp (max L_W S.C_H * T_max) * (M1_const * T_max) + 1
  have hE_c1_pos : 0 < E_c1_const := by have := S.hC_H; positivity
  let C_f0 : ℝ := (1 + M_m) * E_c0_const + G.K_sup * R_big + 1
  have hC_f0 : 0 < C_f0 := by have := G.hK_sup; positivity
  let C_lin : ℝ := 2 * C_inv * C_f0
  have hC_lin : 0 < C_lin := by positivity
  let C_end : ℝ := (1 + u_abs_hi) * (M_dW * C_lin + E_c0_const) + 1
  have hC_end : 0 < C_end := by positivity
  let C_p : ℝ := S.C_H + L_W * C_lin + 1
  have hC_p : 0 < C_p := by have := S.hC_H; positivity
  let K_h_jac : ℝ := (1 + M_m) * E_c1_const + (M_dW + 1) * L_m * E_c0_const + 1
  let K_sqrt_jac : ℝ := (M_dW + 1) * max C_1L C_1R * Real.sqrt R_big * (max K_g_L K_g_R + 1) + 1
  have hK_h_jac : 0 < K_h_jac := by positivity
  have hK_sqrt_jac : 0 < K_sqrt_jac := by
    have hK : 0 ≤ max K_g_L K_g_R := le_trans (by change 0 ≤ P.K_g_L; rw [P.hK_g_L_eq]; have := G.hξ_L; positivity) (le_max_left _ _)
    have hC : 0 ≤ max C_1L C_1R := le_trans hC_1L.le (le_max_left _ _)
    positivity
  let M_dF : ℝ := (2 + M_m) * (M_dW + 1) + 1
  have hM_dF : 0 < M_dF := by positivity
  let K_exp_L : ℝ := Real.exp (2 * G.E_L.d₀ * (G.E_L.C_B * (G.E_L.d₀ + G.E_L.ξ₀)))
  let K_exp_R : ℝ := Real.exp (2 * G.E_R.d₀ * (G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀)))
  let K_exp : ℝ := max K_exp_L K_exp_R
  have hK_exp_pos : 0 < K_exp := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hK_exp_one : 1 ≤ K_exp := le_trans
    (Real.one_le_exp (by have := G.E_L.hd₀; have := G.E_L.hC_B; have := G.E_L.hξ₀; positivity))
    (le_max_left _ _)
  let hB_max : ℝ := max (G.E_L.C_B * (G.E_L.d₀ + G.E_L.ξ₀)) (G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀))
  have hhB_pos : 0 < hB_max :=
    lt_of_lt_of_le (mul_pos G.E_L.hC_B (add_pos G.E_L.hd₀ G.E_L.hξ₀)) (le_max_left _ _)
  let hc_1 : ℝ := min (min (S.h_H / 2) (1 / (4 * (2 * k₀)))) (min (Real.sqrt I.ε_inv) (A.r_box / (4 * R_big)))
  let hc_2 : ℝ := min (min (Real.sqrt (A.r_box / (4 * (R_big ^ 2 / 2 + |k₀| + r_M + M_off + 1))))
                           (G.d₀ / (4 * R_big * K_exp)))
                      (min (G.r_u / (8 * R_big * K_exp * hB_max + 1)) (1 / (4 * E_c0_const)))
  let hc_3 : ℝ := min (min (r_M / (4 * E_c0_const)) (G.r_u * (T_cut + 1) / (16 * E_c0_const * (u_abs_hi + 2))))
                      (min (1 / (12 * C_inv * K_h_jac)) ((1 / (12 * C_inv * K_sqrt_jac)) ^ 2))
  let hc_4 : ℝ := min (min (r_b / (8 * C_inv * C_f0)) (1 / (2 * S.C_H * (1 + 2 * C_inv * M_dF))))
                      (min (1 / (2 * (C_end + 1))) (1 / E_c1_const))
  let hc_5 : ℝ := min (min ((1 / K_sqrt_jac) ^ 2) (1 / (2 * C_p)))
                      (r_b / (4 * (1 + u_abs_hi) * (M_W_f + S.C_H + 1)))
  let h_c : ℝ := min (min hc_1 hc_2) (min (min hc_3 hc_4) hc_5)
  have hhc1 : 0 < hc_1 := by have := S.hh_H; have := I.hε_inv; have := A.hr_box; positivity
  have hhc2 : 0 < hc_2 := by have := A.hr_box; have := G.hd₀; have := G.hr_u; have := P.hM_off; positivity
  have hhc3 : 0 < hc_3 := by have := G.hr_u; have := F.hT_cut_pos; positivity
  have hhc4 : 0 < hc_4 := by have := S.hC_H; positivity
  have hhc5 : 0 < hc_5 := by have := S.hC_H; have := P.hM_W_f_nn; positivity
  have hh_c : 0 < h_c := lt_min (lt_min hhc1 hhc2) (lt_min (lt_min hhc3 hhc4) hhc5)
  have hle_1 : h_c ≤ hc_1 := (min_le_left _ _).trans (min_le_left _ _)
  have hle_2 : h_c ≤ hc_2 := (min_le_left _ _).trans (min_le_right _ _)
  have hle_3 : h_c ≤ hc_3 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle_4 : h_c ≤ hc_4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle_5 : h_c ≤ hc_5 := (min_le_right _ _).trans (min_le_right _ _)
  have hh_le_S : ∀ h ∈ Ioo 0 h_c, h ≤ S.h_H / 2 := fun h hh =>
    hh.2.le.trans (hle_1.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hh_k_step : ∀ h ∈ Ioo 0 h_c, h ≤ 1 / (4 * (2 * k₀)) := fun h hh =>
    hh.2.le.trans (hle_1.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hh_sq : h_c ^ 2 ≤ I.ε_inv :=
    (pow_le_pow_left₀ hh_c.le (hle_1.trans ((min_le_right _ _).trans (min_le_left _ _))) 2).trans_eq
      (Real.sq_sqrt I.hε_inv.le)
  have hh_r_box : ∀ h ∈ Ioo 0 h_c, h * R_big < A.r_box / 2 := fun h hh => by
    have h1 := hh.2.trans_le (hle_1.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have := (lt_div_iff₀ (by positivity : 0 < 4 * R_big)).mp h1; linarith only [this, A.hr_box]
  have hh_y_box : ∀ h ∈ Ioo 0 h_c,
      h ^ 2 * (R_big ^ 2 / 2 + |k₀| + r_M + M_off) < A.r_box / 2 := fun h hh => by
    have h1 := hh.2.trans_le (hle_2.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : h ^ 2 < A.r_box / (4 * (R_big ^ 2 / 2 + |k₀| + r_M + M_off + 1)) := by
      have := pow_lt_pow_left₀ h1 hh.1.le (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by have := A.hr_box; have := P.hM_off; positivity)] at this
    have h3 := (lt_div_iff₀ (by have := P.hM_off; positivity : 0 < 4 * (R_big ^ 2 / 2 + |k₀| + r_M + M_off + 1))).mp h2
    nlinarith only [h3, A.hr_box, sq_nonneg h]
  have hh_step_d : ∀ h ∈ Ioo 0 h_c, h * R_big * K_exp ≤ G.d₀ / 2 := fun h hh => by
    have h1 := hh.2.le.trans (hle_2.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * R_big * K_exp)).mp h1; linarith only [h2, G.hd₀]
  have hh_step_u : ∀ h ∈ Ioo 0 h_c, h * R_big * K_exp * hB_max ≤ G.r_u / 4 := fun h hh => by
    have h1 := hh.2.le.trans (hle_2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 8 * R_big * K_exp * hB_max + 1)).mp h1
    nlinarith only [h2, hh.1, G.hr_u]
  have hh_E0_1 : ∀ h ∈ Ioo 0 h_c, E_c0_const * h ≤ 1 / 4 := fun h hh => by
    have h1 := hh.2.le.trans (hle_2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have := (le_div_iff₀ (by positivity : 0 < 4 * E_c0_const)).mp h1; linarith only [this]
  have hh_E0_M : ∀ h ∈ Ioo 0 h_c, E_c0_const * h ≤ r_M / 4 := fun h hh => by
    have h1 := hh.2.le.trans (hle_3.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have := (le_div_iff₀ (by positivity : 0 < 4 * E_c0_const)).mp h1; linarith only [this]
  have hh_E0_u : ∀ h ∈ Ioo 0 h_c, E_c0_const * h ≤ G.r_u * (T_cut + 1) / (16 * (u_abs_hi + 2)) := fun h hh => by
    have h1 := hh.2.le.trans (hle_3.trans ((min_le_left _ _).trans (min_le_right _ _)))
    calc E_c0_const * h ≤ E_c0_const * (G.r_u * (T_cut + 1) / (16 * E_c0_const * (u_abs_hi + 2))) :=
          mul_le_mul_of_nonneg_left h1 hE_c0_pos.le
      _ = G.r_u * (T_cut + 1) / (16 * (u_abs_hi + 2)) := by field_simp [hE_c0_pos.ne']
  have hh_jac_h : ∀ h ∈ Ioo 0 h_c, K_h_jac * h ≤ 1 / (12 * C_inv) := fun h hh => by
    have h1 := hh.2.le.trans (hle_3.trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc K_h_jac * h ≤ K_h_jac * (1 / (12 * C_inv * K_h_jac)) := mul_le_mul_of_nonneg_left h1 hK_h_jac.le
      _ = 1 / (12 * C_inv) := by field_simp [hK_h_jac.ne', hC_inv.ne']
  have hh_jac_sq : ∀ h ∈ Ioo 0 h_c, K_sqrt_jac * Real.sqrt h ≤ 1 / (12 * C_inv) := fun h hh => by
    have h1 := hh.2.le.trans (hle_3.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : Real.sqrt h ≤ 1 / (12 * C_inv * K_sqrt_jac) :=
      (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    calc K_sqrt_jac * Real.sqrt h ≤ K_sqrt_jac * (1 / (12 * C_inv * K_sqrt_jac)) :=
          mul_le_mul_of_nonneg_left h2 hK_sqrt_jac.le
      _ = 1 / (12 * C_inv) := by field_simp [hK_sqrt_jac.ne', hC_inv.ne']
  have hh_f0 : ∀ h ∈ Ioo 0 h_c, C_f0 * h ≤ r_b / (8 * C_inv) := fun h hh => by
    have h1 := hh.2.le.trans (hle_4.trans ((min_le_left _ _).trans (min_le_left _ _)))
    calc C_f0 * h ≤ C_f0 * (r_b / (8 * C_inv * C_f0)) := mul_le_mul_of_nonneg_left h1 hC_f0.le
      _ = r_b / (8 * C_inv) := by field_simp [hC_f0.ne', hC_inv.ne']
  have hh_pder : ∀ h ∈ Ioo 0 h_c, h * S.C_H * (1 + 2 * C_inv * M_dF) ≤ 1 / 2 := fun h hh => by
    have h1 := hh.2.le.trans (hle_4.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have := (le_div_iff₀ (by have := S.hC_H; positivity : 0 < 2 * S.C_H * (1 + 2 * C_inv * M_dF))).mp h1
    linarith only [this]
  have hh_end_half : ∀ h ∈ Ioo 0 h_c, C_end * h ≤ 1 / 2 := fun h hh => by
    have h1 := hh.2.le.trans (hle_4.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have := (le_div_iff₀ (by positivity : 0 < 2 * (C_end + 1))).mp h1
    nlinarith only [this, hh.1]
  have hh_E1_1 : ∀ h ∈ Ioo 0 h_c, E_c1_const * h ≤ 1 := fun h hh => by
    have h1 := hh.2.le.trans (hle_4.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (le_div_iff₀ hE_c1_pos).mp h1 |> fun h' => by linarith only [h']
  have hh_sq_1 : ∀ h ∈ Ioo 0 h_c, K_sqrt_jac * Real.sqrt h ≤ 1 := fun h hh => by
    have h1 := hh.2.le.trans (hle_5.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : Real.sqrt h ≤ 1 / K_sqrt_jac := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    calc K_sqrt_jac * Real.sqrt h ≤ K_sqrt_jac * (1 / K_sqrt_jac) := mul_le_mul_of_nonneg_left h2 hK_sqrt_jac.le
      _ = 1 := by field_simp [hK_sqrt_jac.ne']
  have hh_cp_half : ∀ h ∈ Ioo 0 h_c, C_p * h ^ 2 ≤ 1 / 2 := fun h hh => by
    have h1 := hh.2.le.trans (hle_5.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 : C_p * h ≤ 1 / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * C_p)).mp h1; linarith only [this]
    have h_le1 : h ≤ 1 := by
      have h1e : 1 ≤ E_c0_const := by
        have := S.hC_H
        have : 0 ≤ Real.exp (L_W * T_max) * ((S.C_H + M_W_acc) * T_max) := by positivity
        dsimp [E_c0_const]; linarith only [this]
      nlinarith only [hh_E0_1 h hh, h1e, hh.1]
    nlinarith only [h2, h_le1, hh.1, hC_p]
  have hh_step_rb : ∀ h ∈ Ioo 0 h_c, h * (1 + u_abs_hi) * (M_W_f + S.C_H + 1) ≤ r_b / 4 := fun h hh => by
    have h1 := hh.2.le.trans (hle_5.trans (min_le_right _ _))
    have := (le_div_iff₀ (by have := S.hC_H; have := P.hM_W_f_nn; positivity : 0 < 4 * (1 + u_abs_hi) * (M_W_f + S.C_H + 1))).mp h1
    linarith only [this]
  exact ⟨{
    k₀ := F.k₀, l₀ := F.l₀, e₀ := F.e₀, u₀ := F.u₀, p₀ := F.p₀
    hk₀ := F.hk₀, hlk := F.hlk, he₀ := F.he₀, hkl_pos := F.hkl_pos, he₀_pos := F.he₀_pos
    C_ϑ_eff := F.C_ϑ_eff, hC_ϑ_eff := F.hC_ϑ_eff, hC_ϑ_eff_eq := F.hC_ϑ_eff_eq, T_lo_req := F.T_lo_req
    T_match := F.T_match, T_cut := F.T_cut
    hT_lo_eq := F.hT_lo_eq, hT_cut_eq := F.hT_cut_eq, hT_cut_def := F.hT_cut_def
    hT_lo_pos := F.hT_lo_pos, hT_cut_pos := F.hT_cut_pos, hT_match_pos := F.hT_match_pos
    hT_lo_param := F.hT_lo_param
    hR₀ := hR₀, R_seg := F.R_seg, hR_seg := F.hR_seg, hR_seg_eq := F.hR_seg_eq, T_lim := F.T_lim, hT_lim := F.hT_lim, hT_lim_eq := F.hT_lim_eq
    a_W := F.a_W, b_W := F.b_W, ha_W := F.ha_W, hb_W := F.hb_W
    ha_W_eq := F.ha_W_eq, hb_W_eq := F.hb_W_eq
    δ_W := F.δ_W, φ_W := F.φ_W, hδ_W := F.hδ_W, hφ_cd := F.hφ_cd, hφ_ode := F.hφ_ode, hT_sub := F.hT_sub
    r_flow := F.r_flow, M_W := F.M_W, M_dW := F.M_dW, M_d2W := F.M_d2W
    hr_flow := F.hr_flow, hr_flow_lt := F.hr_flow_lt, hk₀_eq := F.hk₀_eq, hl₀_eq := F.hl₀_eq, he₀_eq := F.he₀_eq, hu₀_eq := F.hu₀_eq, hp₀_eq := F.hp₀_eq, hM_W := F.hM_W, hM_dW := F.hM_dW, hM_d2W := F.hM_d2W
    hφ_bds := F.hφ_bds
    l_abs_hi := F.l_abs_hi, hl_abs_hi_eq := F.hl_abs_hi_eq, C_inv := F.C_inv, hC_inv := F.hC_inv
    u_abs_hi := P.u_abs_hi, hu_abs_hi_eq := P.hu_abs_hi_eq, hu_abs_hi_nn := P.hu_abs_hi_nn
    R_big := P.R_big, hR_big_eq := P.hR_big_eq, r_M := P.r_M
    hR_big := P.hR_big, hr_M := P.hr_M, hr_M_lt := P.hr_M_lt
    S := P.S
    δ_c := P.δ_c, hδ_c := P.hδ_c, hδ_g := P.hδ_g, hδ_H := P.hδ_H, hδ_a := P.hδ_a, hδ_inv := P.hδ_inv
    M_off := P.M_off, hM_off := P.hM_off
    hμ_bds := P.hμ_bds, hball_in := P.hball_in, hφ_line_μ := P.hφ_line_μ
    R_norm := P.R_norm, hR_norm_eq := P.hR_norm_eq, p_abs_hi := P.p_abs_hi, hp_abs_hi_eq := P.hp_abs_hi_eq
    M_W_f := P.M_W_f, hM_W_f_eq := P.hM_W_f_eq, L_W := P.L_W, hL_W_eq := P.hL_W_eq, M_W_acc := P.M_W_acc, hM_W_acc_eq := P.hM_W_acc_eq
    hM_W_f_nn := P.hM_W_f_nn, hL_W_pos := P.hL_W_pos, hM_W_acc_pos := P.hM_W_acc_pos
    hp_bds := P.hp_bds, hnorm_of_box := P.hnorm_of_box, hJ0_unif := P.hJ0_unif
    c_E := P.c_E, hc_E := P.hc_E, hc_E_lt := P.hc_E_lt, hc_E_lo := P.hc_E_lo
    C_1L := P.C_1L, C_1R := P.C_1R, hC_1L := P.hC_1L, hC_1R := P.hC_1R
    hL_c1 := P.hL_c1, hR_c1 := P.hR_c1
    K_g_L := P.K_g_L, K_g_R := P.K_g_R, hK_g_L_eq := P.hK_g_L_eq, hK_g_R_eq := P.hK_g_R_eq
    M_m := P.M_m, L_m := P.L_m, hM_m_pos := P.hM_m_pos, hL_m_pos := P.hL_m_pos
    hM_m_L := P.hM_m_L, hM_m_R := P.hM_m_R, hL_m_L := P.hL_m_L, hL_m_R := P.hL_m_R
    K_rb_jac := K_rb_jac, hK_rb_jac_eq := rfl, hK_rb_jac := hK_rb_jac
    r_b := r_b, hr_b := hr_b, hrb_flow := hrb_flow, hrb_1 := hrb_1, hrb_M := hrb_M
    hrb_u := hrb_u, hrb_jac := hrb_jac
    T_max := T_max, hT_max_pos := hT_max_pos, hT_max_eq := rfl, hT_max_le_lim := hT_max_le_lim
    E_c0_const := E_c0_const, hE_c0_eq := rfl, hE_c0_pos := hE_c0_pos
    M1_const := M1_const, hM1_eq := rfl
    E_c1_const := E_c1_const, hE_c1_eq := rfl, hE_c1_pos := hE_c1_pos
    C_f0 := C_f0, hC_f0_eq := rfl, hC_f0 := hC_f0
    C_lin := C_lin, hC_lin_eq := rfl, hC_lin := hC_lin
    C_end := C_end, hC_end_eq := rfl, hC_end := hC_end
    C_p := C_p, hC_p_eq := rfl, hC_p := hC_p
    K_h_jac := K_h_jac, hK_h_jac_eq := rfl
    K_sqrt_jac := K_sqrt_jac, hK_sqrt_jac_eq := rfl
    hK_h_jac := hK_h_jac, hK_sqrt_jac := hK_sqrt_jac
    M_dF := M_dF, hM_dF_eq := rfl, hM_dF := hM_dF
    K_exp_L := K_exp_L, K_exp_R := K_exp_R, K_exp := K_exp, hK_exp_pos := hK_exp_pos
    hK_exp_L_eq := rfl, hK_exp_R_eq := rfl
    hK_exp_ge_L := le_max_left _ _, hK_exp_ge_R := le_max_right _ _, hK_exp_one := hK_exp_one
    h_c := h_c, hh_c := hh_c, hh_le_S := hh_le_S, hh_sq := hh_sq
    hh_r_box := hh_r_box, hh_y_box := hh_y_box, hh_step_d := hh_step_d, hh_step_u := hh_step_u
    hh_E0_1 := hh_E0_1, hh_E0_M := hh_E0_M, hh_E0_u := hh_E0_u
    hh_jac_h := hh_jac_h, hh_jac_sq := hh_jac_sq, hh_f0 := hh_f0, hh_pder := hh_pder
    hh_end_half := hh_end_half, hh_E1_1 := hh_E1_1, hh_sq_1 := hh_sq_1
    hh_cp_half := hh_cp_half, hh_step_rb := hh_step_rb, hh_k_step := hh_k_step
  }, hT_cut_ge⟩



namespace CentralCtx

section
variable {Λ E : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
  {G : InwardGraphData A I} {R₀ : ℝ}

private lemma mem_R_seg (ctx : CentralCtx A I G R₀) {r : ℝ} (hr : r ∈ Icc (-R₀ - 2) (R₀ + 2)) :
    r ∈ Icc (-ctx.R_seg) ctx.R_seg := by
  rw [ctx.hR_seg_eq]; exact ⟨by linarith only [hr.1], hr.2⟩

private def N_step (ctx : CentralCtx A I G R₀) : Λ → ℝ → ℕ :=
  fun μ h => Nat.floor ((ctx.T_match + 1) / (A.k_loc μ * h)) + 1
private def Φ_fwd (ctx : CentralCtx A I G R₀) : Λ → ℝ → Three → Three :=
  fun μ h Y => Y + h • ctx.S.H_fwd μ h Y
private def Φ_inv (ctx : CentralCtx A I G R₀) : Λ → ℝ → Three → Three :=
  fun μ h Y => Y - h • ctx.S.H_inv μ h Y
private def Ψ_L (ctx : CentralCtx A I G R₀) : Λ → ℝ → Three → Three :=
  fun μ h => (ctx.Φ_inv μ h)^[ctx.N_step μ h]
private def Ψ_R (ctx : CentralCtx A I G R₀) : Λ → ℝ → Three → Three :=
  fun μ h => (ctx.Φ_fwd μ h)^[ctx.N_step μ h]
private def mExact_L (ctx : CentralCtx A I G R₀) : Λ → ℝ → Three → ℝ :=
  fun μ h W => A.m0 μ (W.2.1 / W.1) + G.ϑ_L μ (yCoord (-1) h G.ξ_L W)
private def mExact_R (ctx : CentralCtx A I G R₀) : Λ → ℝ → Three → ℝ :=
  fun μ h W => A.m0 μ (W.2.1 / W.1) + G.ϑ_R μ (yCoord 1 h G.ξ_R W)
private def F_L (ctx : CentralCtx A I G R₀) : Λ → ℝ → Three → ℝ :=
  fun μ h Y => (ctx.Ψ_L μ h Y).2.2 - ctx.mExact_L μ h (ctx.Ψ_L μ h Y)
private def F_R (ctx : CentralCtx A I G R₀) : Λ → ℝ → Three → ℝ :=
  fun μ h Y => (ctx.Ψ_R μ h Y).2.2 - ctx.mExact_R μ h (ctx.Ψ_R μ h Y)


private lemma N_bds (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c,
    1 ≤ ctx.N_step μ h ∧
    ctx.T_match + 1 ≤ A.k_loc μ * ((ctx.N_step μ h : ℝ) * h) ∧
    A.k_loc μ * ((ctx.N_step μ h : ℝ) * h) ≤ ctx.T_match + 3 / 2 ∧
    (ctx.N_step μ h : ℝ) * h ∈ Icc ((ctx.T_match - 2) / A.k_loc μ) ((ctx.T_match + 2) / A.k_loc μ) ∧
    (ctx.N_step μ h : ℝ) * h ≤ (ctx.T_match + 2) / ctx.k₀ ∧
    (ctx.T_match - 2) / ctx.k₀ ≤ (ctx.N_step μ h : ℝ) * h ∧
    (ctx.N_step μ h : ℝ) * h ≤ ctx.T_max := by
  intro μ hμ h hh
  have hb := ctx.hμ_bds μ hμ
  have hk_p : 0 < A.k_loc μ := by linarith only [ctx.hk₀, hb.1.1]
  have hlo_fl : (ctx.T_match + 1) / (A.k_loc μ * h) < (Nat.floor ((ctx.T_match + 1) / (A.k_loc μ * h)) : ℝ) + 1 :=
    Nat.lt_floor_add_one ((ctx.T_match + 1) / (A.k_loc μ * h))
  have hhi_fl : (Nat.floor ((ctx.T_match + 1) / (A.k_loc μ * h)) : ℝ) ≤ (ctx.T_match + 1) / (A.k_loc μ * h) :=
    Nat.floor_le (div_nonneg (by linarith only [ctx.hT_match_pos]) (mul_pos hk_p hh.1).le)
  have h1 : ctx.T_match + 1 ≤ A.k_loc μ * ((ctx.N_step μ h : ℝ) * h) := by
    have hcast : ((ctx.N_step μ h : ℝ)) = (Nat.floor ((ctx.T_match + 1) / (A.k_loc μ * h)) : ℝ) + 1 := by
      simp only [CentralCtx.N_step, Nat.cast_add, Nat.cast_one]
    have hlo := (div_le_iff₀ (mul_pos hk_p hh.1)).mp hlo_fl.le
    rw [hcast]
    have heq : A.k_loc μ * (((Nat.floor ((ctx.T_match + 1) / (A.k_loc μ * h)) : ℝ) + 1) * h) =
        ((Nat.floor ((ctx.T_match + 1) / (A.k_loc μ * h)) : ℝ) + 1) * (A.k_loc μ * h) := by ring
    linarith only [hlo, heq]
  have h2 : A.k_loc μ * ((ctx.N_step μ h : ℝ) * h) ≤ ctx.T_match + 3 / 2 := by
    have hkh : A.k_loc μ * h ≤ 1 / 4 := by
      have hstep := ctx.hh_k_step h hh
      have h := mul_le_mul hb.1.2 hstep hh.1.le (by have := ctx.hk₀; positivity)
      have hcalc : (2 * ctx.k₀) * (1 / (4 * (2 * ctx.k₀))) = 1 / 4 := by field_simp [ctx.hk₀.ne']
      linarith only [h, hcalc]
    have hcast : ((ctx.N_step μ h : ℝ)) = (Nat.floor ((ctx.T_match + 1) / (A.k_loc μ * h)) : ℝ) + 1 := by
      simp only [CentralCtx.N_step, Nat.cast_add, Nat.cast_one]
    rw [hcast]
    have hmul : (Nat.floor ((ctx.T_match + 1) / (A.k_loc μ * h)) : ℝ) * (A.k_loc μ * h) ≤ ctx.T_match + 1 :=
      (le_div_iff₀ (mul_pos hk_p hh.1)).mp (hhi_fl : (Nat.floor ((ctx.T_match + 1) / (A.k_loc μ * h)) : ℝ) ≤ (ctx.T_match + 1) / (A.k_loc μ * h))
    calc A.k_loc μ * (((Nat.floor ((ctx.T_match + 1) / (A.k_loc μ * h)) : ℝ) + 1) * h)
        = (Nat.floor ((ctx.T_match + 1) / (A.k_loc μ * h)) : ℝ) * (A.k_loc μ * h) + A.k_loc μ * h := by ring
      _ ≤ (ctx.T_match + 1) + 1 / 4 := add_le_add hmul hkh
      _ ≤ ctx.T_match + 3 / 2 := by linarith only []
  have hτ_in : (ctx.N_step μ h : ℝ) * h ∈ Icc ((ctx.T_match - 2) / A.k_loc μ) ((ctx.T_match + 2) / A.k_loc μ) :=
    ⟨(div_le_iff₀ hk_p).mpr (by linarith only [h1]), (le_div_iff₀ hk_p).mpr (by linarith only [h2])⟩
  have hk_diff : |A.k_loc μ - ctx.k₀| * (ctx.T_match + 2) ≤ ctx.k₀ / 4 := by
    have hk_d := hb.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))
    have := mul_le_mul_of_nonneg_right hk_d (by linarith only [ctx.hT_match_pos] : 0 ≤ ctx.T_match + 2)
    calc _ ≤ (ctx.k₀ / (16 * (ctx.T_match + 4))) * (ctx.T_match + 2) := this
      _ ≤ (ctx.k₀ / (16 * (ctx.T_match + 4))) * (ctx.T_match + 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by have := ctx.hk₀; have := ctx.hT_match_pos; positivity)
      _ = ctx.k₀ / 16 := by field_simp [(by linarith only [ctx.hT_match_pos] : ctx.T_match + 4 ≠ 0)]
      _ ≤ ctx.k₀ / 4 := by linarith only [ctx.hk₀]
  have hτ_k0_hi : (ctx.N_step μ h : ℝ) * h ≤ (ctx.T_match + 2) / ctx.k₀ := by
    rw [le_div_iff₀ ctx.hk₀]
    have hτ_pos : 0 ≤ (ctx.N_step μ h : ℝ) * h := by have := hh.1; positivity
    have hτ_le : (ctx.N_step μ h : ℝ) * h ≤ (ctx.T_match + 2) / (ctx.k₀ / 2) :=
      hτ_in.2.trans (div_le_div_of_nonneg_left (by linarith only [ctx.hT_match_pos]) (half_pos ctx.hk₀) hb.1.1)
    have hdiff_k : (ctx.k₀ - A.k_loc μ) * ((ctx.N_step μ h : ℝ) * h) ≤ 1 / 2 := by
      have h1' : ctx.k₀ - A.k_loc μ ≤ |A.k_loc μ - ctx.k₀| := by
        rw [abs_sub_comm]; exact le_abs_self _
      calc _ ≤ |A.k_loc μ - ctx.k₀| * ((ctx.T_match + 2) / (ctx.k₀ / 2)) :=
            mul_le_mul h1' hτ_le hτ_pos (abs_nonneg _)
        _ = (|A.k_loc μ - ctx.k₀| * (ctx.T_match + 2)) / (ctx.k₀ / 2) := by ring
        _ ≤ (ctx.k₀ / 4) / (ctx.k₀ / 2) := div_le_div_of_nonneg_right hk_diff (by have := ctx.hk₀; positivity)
        _ = 1 / 2 := by field_simp [ctx.hk₀.ne']; norm_num
    linarith only [h2, hdiff_k]
  have hτ_k0_lo : (ctx.T_match - 2) / ctx.k₀ ≤ (ctx.N_step μ h : ℝ) * h := by
    rw [div_le_iff₀ ctx.hk₀]
    have hτ_le : (ctx.N_step μ h : ℝ) * h ≤ (ctx.T_match + 2) / (ctx.k₀ / 2) :=
      hτ_in.2.trans (div_le_div_of_nonneg_left (by linarith only [ctx.hT_match_pos]) (half_pos ctx.hk₀) hb.1.1)
    have hdiff_k : (A.k_loc μ - ctx.k₀) * ((ctx.N_step μ h : ℝ) * h) ≤ 1 / 2 := by
      calc _ ≤ |A.k_loc μ - ctx.k₀| * ((ctx.T_match + 2) / (ctx.k₀ / 2)) :=
            mul_le_mul (le_abs_self _) hτ_le (by have := hh.1; positivity) (abs_nonneg _)
        _ = (|A.k_loc μ - ctx.k₀| * (ctx.T_match + 2)) / (ctx.k₀ / 2) := by ring
        _ ≤ (ctx.k₀ / 4) / (ctx.k₀ / 2) := div_le_div_of_nonneg_right hk_diff (by have := ctx.hk₀; positivity)
        _ = 1 / 2 := by field_simp [ctx.hk₀.ne']; norm_num
    linarith only [h1, hdiff_k]
  exact ⟨Nat.succ_pos _, h1, h2, hτ_in, hτ_k0_hi, hτ_k0_lo, by
    rw [ctx.hT_max_eq]
    exact hτ_in.2.trans (div_le_div_of_nonneg_left (by linarith only [ctx.hT_match_pos] : 0 ≤ ctx.T_match + 2) (half_pos ctx.hk₀) hb.1.1)⟩

private lemma flow_approx_side (ctx : CentralCtx A I G R₀) : ∀ (pos : Bool) (μ : Λ), μ ∈ ball μ₀ ctx.δ_c →
    ∀ h ∈ Ioo 0 ctx.h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b,
    let sgn := sideSgn pos
    let Φ := if pos then ctx.Φ_fwd μ h else ctx.Φ_inv μ h
    let N := ctx.N_step μ h
    let Y₀ : Three := (r, ZM.1, ZM.2)
    (∀ n ≤ N,
      let Y := Φ^[n] Y₀
      ‖Y - ctx.φ_W (sgn * (n : ℝ) * h) (limParamOf A μ) Y₀‖ ≤ ctx.E_c0_const * h ∧
      |Y.1| ≤ ctx.R_big ∧ |Y.2.1| ≤ ctx.R_big ∧ |Y.2.2 - ctx.k₀| ≤ ctx.r_M ∧
      scaleH h Y ∈ ball ((0 : ℝ), (0 : ℝ), ctx.k₀) I.r_h ∧
      fromHeight (A.a μ) (h ^ 2) (scaleH h Y) ∈ ball (0 : Three) A.r_box) ∧
    DifferentiableAt ℝ (Φ^[N]) Y₀ ∧
    ‖fderiv ℝ (Φ^[N]) Y₀ - fderiv ℝ (ctx.φ_W (sgn * (N : ℝ) * h) (limParamOf A μ)) Y₀‖ ≤
      ctx.E_c1_const * h := by
  intro pos μ hμ h hh r hr ZM hZM sgn Φ N Y₀
  have hb := ctx.hμ_bds μ hμ
  have hN := ctx.N_bds μ hμ h hh
  have hμ_H := ball_subset_ball ctx.hδ_H hμ
  have hμ_a := ball_subset_ball ctx.hδ_a hμ
  have hsgn : |sgn| = 1 := by cases pos <;> simp [sgn, sideSgn]
  have hY₀_cl : dist Y₀ (r, A.u0 μ * r, A.k_loc μ) ≤ ctx.r_flow / 8 := by
    rw [dist_eq_norm]
    have hd : ‖ZM - (A.u0 μ * r, A.k_loc μ)‖ ≤ ctx.r_b := by simpa [dist_eq_norm] using hZM
    have hsp : Y₀ - (r, A.u0 μ * r, A.k_loc μ) = (0, ZM.1 - A.u0 μ * r, ZM.2 - A.k_loc μ) := by
      ext <;> simp [Y₀]
    rw [hsp]; exact (max_le (by simp; exact ctx.hr_b.le) hd).trans ctx.hrb_flow
  have hY₀_ball : Y₀ ∈ ball (r, A.u0 μ * r, A.k_loc μ) (ctx.r_flow / 4) :=
    mem_ball.mpr (hY₀_cl.trans_lt (by linarith only [ctx.hr_flow]))
  -- Bound `ctx.φ_W t (limParamOf A μ) Y₀` vs the line `(r + k t, ctx.u₀(r + k t), k)` for `|t| ≤ N * h`.
  have hτ_le_lim : (N : ℝ) * h ≤ ctx.T_lim := hN.2.2.2.2.2.2.trans ctx.hT_max_le_lim
  have hφ_near : ∀ t ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h),
      ‖ctx.φ_W t (limParamOf A μ) Y₀ - (r + A.k_loc μ * t, A.u0 μ * (r + A.k_loc μ * t), A.k_loc μ)‖ ≤
        ctx.M_dW * ctx.r_b := by
    intro t ht
    have ht_lim : t ∈ Icc (-ctx.T_lim) ctx.T_lim := ⟨by linarith only [ht.1, hτ_le_lim], by linarith only [ht.2, hτ_le_lim]⟩
    have hmv := (convex_closedBall (r, A.u0 μ * r, A.k_loc μ) ctx.r_b).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := ctx.φ_W t (limParamOf A μ))
      (f' := fun Z => fderiv ℝ (ctx.φ_W t (limParamOf A μ)) Z)
      (fun Z hZ => by
        have hZ_in : Z ∈ ball (r, A.u0 μ * r, A.k_loc μ) (ctx.r_flow / 4) :=
          closedBall_subset_ball (by linarith only [ctx.hrb_flow, ctx.hr_flow]) hZ
        obtain ⟨_, _, hpW, hZW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Z hZ_in
        have hcd := ctx.hφ_cd t (ctx.hT_sub ht_lim) r (ctx.mem_R_seg hr) (limParamOf A μ) hpW Z hZW
        have hd := (hcd.comp Z (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)
        exact hd.hasFDerivAt.hasFDerivWithinAt)
      (fun Z hZ => by
        have hZ_in : Z ∈ ball (r, A.u0 μ * r, A.k_loc μ) (ctx.r_flow / 4) :=
          closedBall_subset_ball (by linarith only [ctx.hrb_flow, ctx.hr_flow]) hZ
        obtain ⟨hp_cl, hZ_cl, _, _⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Z hZ_in
        exact (ctx.hφ_bds t ht_lim r (ctx.mem_R_seg hr) _ hp_cl _ hZ_cl).2.1)
      (mem_closedBall_self ctx.hr_b.le)
      (by
        rw [mem_closedBall, dist_eq_norm]
        have hd : ‖ZM - (A.u0 μ * r, A.k_loc μ)‖ ≤ ctx.r_b := by simpa [dist_eq_norm] using hZM
        have hsp : Y₀ - (r, A.u0 μ * r, A.k_loc μ) = (0, ZM.1 - A.u0 μ * r, ZM.2 - A.k_loc μ) := by
          ext <;> simp [Y₀]
        rw [hsp]; exact max_le (by simp; exact ctx.hr_b.le) hd)
    rw [ctx.hφ_line_μ μ hμ r (ctx.mem_R_seg hr) t (Ioo_subset_Icc_self (ctx.hT_sub ht_lim))] at hmv
    have hdY : ‖Y₀ - (r, A.u0 μ * r, A.k_loc μ)‖ ≤ ctx.r_b := by
      have hd : ‖ZM - (A.u0 μ * r, A.k_loc μ)‖ ≤ ctx.r_b := by simpa [dist_eq_norm] using hZM
      have hsp : Y₀ - (r, A.u0 μ * r, A.k_loc μ) = (0, ZM.1 - A.u0 μ * r, ZM.2 - A.k_loc μ) := by
        ext <;> simp [Y₀]
      rw [hsp]; exact max_le (by simp; exact ctx.hr_b.le) hd
    exact hmv.trans (mul_le_mul_of_nonneg_left hdY ctx.hM_dW.le)
  have hφ_in_box : ∀ t ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h),
      |(ctx.φ_W t (limParamOf A μ) Y₀).1| ≤ ctx.R_big - 1 ∧
      |(ctx.φ_W t (limParamOf A μ) Y₀).2.1| ≤ ctx.R_big - 1 ∧
      |(ctx.φ_W t (limParamOf A μ) Y₀).2.2 - ctx.k₀| ≤ ctx.r_M / 2 := by
    intro t ht
    have hkt : |A.k_loc μ * t| ≤ ctx.T_match + 3 / 2 := by
      rw [abs_mul, abs_of_pos (by linarith only [ctx.hk₀, hb.1.1])]
      have ht_abs : |t| ≤ (N : ℝ) * h := abs_le.mpr ⟨by linarith only [ht.1], ht.2⟩
      exact (mul_le_mul_of_nonneg_left ht_abs (by linarith only [ctx.hk₀, hb.1.1])).trans hN.2.2.1
    have hrx : |r + A.k_loc μ * t| ≤ ctx.T_match + R₀ + 12 := by
      have hr_abs : |r| ≤ R₀ + 2 := abs_le.mpr ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
      linarith only [abs_add_le r (A.k_loc μ * t), hr_abs, hkt]
    have hu_a : |A.u0 μ| ≤ ctx.u_abs_hi := by
      have h1 := abs_sub_abs_le_abs_sub (A.u0 μ) ctx.u₀
      have h2 := hb.2.2.2.2.2.2.1.trans (min_le_left _ _)
      rw [ctx.hu_abs_hi_eq]; linarith only [h1, h2, G.hr_u]
    have hrz : |A.u0 μ * (r + A.k_loc μ * t)| ≤ (ctx.T_match + R₀ + 12) * ctx.u_abs_hi := by
      rw [abs_mul, mul_comm]; exact mul_le_mul hrx hu_a (abs_nonneg _) (by linarith only [ctx.hT_match_pos, ctx.hR₀])
    have hn := hφ_near t ht
    have he1 : |(ctx.φ_W t (limParamOf A μ) Y₀).1 - (r + A.k_loc μ * t)| ≤ 1 / 4 :=
      (norm_fst_le _).trans (hn.trans ctx.hrb_1)
    have he2 : |(ctx.φ_W t (limParamOf A μ) Y₀).2.1 - A.u0 μ * (r + A.k_loc μ * t)| ≤ 1 / 4 :=
      ((norm_fst_le _).trans (norm_snd_le _)).trans (hn.trans ctx.hrb_1)
    have he3 : |(ctx.φ_W t (limParamOf A μ) Y₀).2.2 - A.k_loc μ| ≤ ctx.r_M / 4 :=
      ((norm_snd_le _).trans (norm_snd_le _)).trans (hn.trans ctx.hrb_M)
    have hk_m : |A.k_loc μ - ctx.k₀| ≤ ctx.r_M / 4 := hb.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
    refine ⟨?_, ?_, ?_⟩
    · have := abs_sub_abs_le_abs_sub (ctx.φ_W t (limParamOf A μ) Y₀).1 (r + A.k_loc μ * t)
      have hR1 : ctx.T_match + R₀ + 12 ≤ ctx.R_big - 2 := by
        rw [ctx.hR_big_eq]; linarith [le_max_right (ctx.M_W + 2) ((ctx.T_match + R₀ + 12) * ctx.u_abs_hi),
          mul_nonneg (by linarith only [ctx.hT_match_pos, ctx.hR₀] : 0 ≤ ctx.T_match + R₀ + 12) ctx.hu_abs_hi_nn]
      linarith only [this, he1, hrx, hR1]
    · have := abs_sub_abs_le_abs_sub (ctx.φ_W t (limParamOf A μ) Y₀).2.1 (A.u0 μ * (r + A.k_loc μ * t))
      have hR2 : (ctx.T_match + R₀ + 12) * ctx.u_abs_hi ≤ ctx.R_big - 2 := by
        rw [ctx.hR_big_eq]; linarith [le_max_right (ctx.M_W + 2) ((ctx.T_match + R₀ + 12) * ctx.u_abs_hi), ctx.hT_match_pos, ctx.hR₀]
      linarith only [this, he2, hrz, hR2]
    · have ht1 := abs_sub_abs_le_abs_sub ((ctx.φ_W t (limParamOf A μ) Y₀).2.2 - ctx.k₀) (A.k_loc μ - ctx.k₀)
      rw [show ((ctx.φ_W t (limParamOf A μ) Y₀).2.2 - ctx.k₀) - (A.k_loc μ - ctx.k₀) =
        (ctx.φ_W t (limParamOf A μ) Y₀).2.2 - A.k_loc μ by ring] at ht1
      linarith only [ht1, he3, hk_m]
  -- Apply `discrete_flow_approx` with `K_box` = the closed box.
  let K_box : Set Three := {Y | |Y.1| ≤ ctx.R_big ∧ |Y.2.1| ≤ ctx.R_big ∧ |Y.2.2 - ctx.k₀| ≤ ctx.r_M}
  let H : Three → Three := if pos then ctx.S.H_fwd μ h else ctx.S.H_inv μ h
  have hRn_pos : 0 < ctx.R_norm := by
    rw [ctx.hR_norm_eq]; linarith only [ctx.hR_big, abs_nonneg ctx.k₀, ctx.hr_M]
  have hRn_nn : 0 ≤ ctx.R_norm := hRn_pos.le
  have hp_nn : 0 ≤ ctx.p_abs_hi := le_trans (abs_nonneg _) (ctx.hp_bds μ hμ).1
  have hCM_nn : 0 ≤ ctx.S.C_H + ctx.M_W_acc := add_nonneg ctx.S.hC_H.le ctx.hM_W_acc_pos.le
  have hΦ_eq : Φ = fun Y => Y + (sgn * h) • H Y := by
    funext Y; cases pos
    · simp only [Φ, CentralCtx.Φ_inv, H, sgn, sideSgn, Bool.false_eq_true, ↓reduceIte, sub_eq_add_neg, neg_smul, neg_one_mul]
    · simp only [Φ, CentralCtx.Φ_fwd, H, sgn, sideSgn, ↓reduceIte, one_mul]
  have hH_cd : ∀ Y ∈ K_box, DifferentiableAt ℝ H Y := fun Y _ => by
    have hh_in : h ∈ Ioo (-ctx.S.h_H) ctx.S.h_H := ⟨by linarith only [hh.1, ctx.S.hh_H], by linarith only [ctx.hh_le_S h hh, ctx.S.hh_H]⟩
    have hopen : IsOpen (ball μ₀ ctx.S.δ_H ×ˢ ((univ : Set Three) ×ˢ Ioo (-ctx.S.h_H) ctx.S.h_H)) :=
      isOpen_ball.prod (isOpen_univ.prod isOpen_Ioo)
    cases pos
    · exact ((ctx.S.inv_cd.contDiffAt (hopen.mem_nhds ⟨hμ_H, trivial, hh_in⟩)).comp Y
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt (by norm_num)
    · exact ((ctx.S.fwd_cd.contDiffAt (hopen.mem_nhds ⟨hμ_H, trivial, hh_in⟩)).comp Y
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt (by norm_num)
  have hh_cc : h ∈ Icc (-ctx.S.h_H / 2) (ctx.S.h_H / 2) := ⟨by linarith only [hh.1, ctx.S.hh_H], ctx.hh_le_S h hh⟩
  have hH_c0 : ∀ Y ∈ K_box, ‖H Y - limField (limParamOf A μ) Y‖ ≤ ctx.S.C_H * h := fun Y hY => by
    have hY3 : |Y.2.2 - A.k_loc μ₀| ≤ ctx.r_M := by rw [← ctx.hk₀_eq]; exact hY.2.2
    cases pos
    · simpa [H, abs_of_pos hh.1] using ctx.S.inv_c0 μ hμ_H h hh_cc Y hY.1 hY.2.1 hY3
    · simpa [H, abs_of_pos hh.1] using ctx.S.fwd_c0 μ hμ_H h hh_cc Y hY.1 hY.2.1 hY3
  have hH_c1 : ∀ Y ∈ K_box, ‖fderiv ℝ H Y - fderiv ℝ (limField (limParamOf A μ)) Y‖ ≤ ctx.S.C_H * h := fun Y hY => by
    have hY3 : |Y.2.2 - A.k_loc μ₀| ≤ ctx.r_M := by rw [← ctx.hk₀_eq]; exact hY.2.2
    cases pos
    · simpa [H, abs_of_pos hh.1] using ctx.S.inv_c1 μ hμ_H h hh_cc Y hY.1 hY.2.1 hY3
    · simpa [H, abs_of_pos hh.1] using ctx.S.fwd_c1 μ hμ_H h hh_cc Y hY.1 hY.2.1 hY3
  have hH_b1 : ∀ Y ∈ K_box, ‖fderiv ℝ H Y‖ ≤ ctx.S.C_H := fun Y hY => by
    have hY3 : |Y.2.2 - A.k_loc μ₀| ≤ ctx.r_M := by rw [← ctx.hk₀_eq]; exact hY.2.2
    cases pos
    · exact ctx.S.inv_b1 μ hμ_H h hh_cc Y hY.1 hY.2.1 hY3
    · exact ctx.S.fwd_b1 μ hμ_H h hh_cc Y hY.1 hY.2.1 hY3
  -- Clean simultaneous induction for `hkeep` AND `hc0` via `discrete_gronwall`:
  have hgr_all : ∀ n ≤ N,
      (∀ j ≤ n, Φ^[j] Y₀ ∈ K_box) ∧
      ‖Φ^[n] Y₀ - ctx.φ_W (sgn * (n : ℝ) * h) (limParamOf A μ) Y₀‖ ≤
        Real.exp (ctx.L_W * (n : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * (n : ℝ) * h ^ 2) := by
    have hab_sub : Icc (-(N : ℝ) * h) ((N : ℝ) * h) ⊆ Icc ctx.a_W ctx.b_W := fun t ht =>
      ⟨by rw [ctx.ha_W_eq]; linarith only [ht.1, hτ_le_lim],
       by rw [ctx.hb_W_eq]; linarith only [ht.2, hτ_le_lim]⟩
    have hφ_ode_Y : ∀ t ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h),
        HasDerivWithinAt (fun s => ctx.φ_W s (limParamOf A μ) Y₀)
          (limField (limParamOf A μ) (ctx.φ_W t (limParamOf A μ) Y₀)) (Icc (-(N : ℝ) * h) ((N : ℝ) * h)) t :=
      fun t ht => by
        obtain ⟨_, _, hpW, hYW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Y₀ hY₀_ball
        exact ((ctx.hφ_ode r (ctx.mem_R_seg hr) (limParamOf A μ) hpW Y₀ hYW).2 t (hab_sub ht)).mono hab_sub
    have hφ_zero_Y : ctx.φ_W 0 (limParamOf A μ) Y₀ = Y₀ := by
      obtain ⟨_, _, hpW, hYW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Y₀ hY₀_ball
      exact (ctx.hφ_ode r (ctx.mem_R_seg hr) (limParamOf A μ) hpW Y₀ hYW).1
    have hV_d : ∀ u ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h),
        HasDerivWithinAt (fun τ => limField (limParamOf A μ) (ctx.φ_W τ (limParamOf A μ) Y₀))
          (fderiv ℝ (limField (limParamOf A μ)) (ctx.φ_W u (limParamOf A μ) Y₀)
            (limField (limParamOf A μ) (ctx.φ_W u (limParamOf A μ) Y₀))) (Icc (-(N : ℝ) * h) ((N : ℝ) * h)) u :=
      fun u hu => ((hasFDerivAt_limField _ _).comp_hasDerivWithinAt u (hφ_ode_Y u hu)).congr_deriv
        (by rw [(hasFDerivAt_limField _ _).fderiv])
    have hM_W_bd : ∀ u ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h),
        ‖fderiv ℝ (limField (limParamOf A μ)) (ctx.φ_W u (limParamOf A μ) Y₀)
          (limField (limParamOf A μ) (ctx.φ_W u (limParamOf A μ) Y₀))‖ ≤ ctx.M_W_acc := fun u hu => by
      have hbox := hφ_in_box u hu
      have hY_n := ctx.hnorm_of_box _ (by linarith only [hbox.1]) (by linarith only [hbox.2.1]) (by linarith only [hbox.2.2, ctx.hr_M])
      have hp' := ctx.hp_bds μ hμ
      have hfd_n : ‖fderiv ℝ (limField (limParamOf A μ)) (ctx.φ_W u (limParamOf A μ) Y₀)‖ ≤ ctx.L_W :=
        fderiv_limField_norm_le (by
          have h1 : |(ctx.φ_W u (limParamOf A μ) Y₀).2.2 - (limParamOf A μ).1| ≤ ctx.R_norm + ctx.p_abs_hi :=
            (abs_sub _ _).trans (add_le_add (((norm_snd_le _).trans (norm_snd_le _)).trans hY_n) hp'.1)
          have h2 : |(ctx.φ_W u (limParamOf A μ) Y₀).1| ≤ ctx.R_norm := (norm_fst_le _).trans hY_n
          rw [ctx.hL_W_eq]
          linarith only [h1, h2, hp'.2.1, hRn_nn, hp_nn, ctx.hM_W_f_nn])
      have hlf_n : ‖limField (limParamOf A μ) (ctx.φ_W u (limParamOf A μ) Y₀)‖ ≤ ctx.M_W_f :=
        (limField_norm_le hRn_nn hY_n).trans (by
          rw [ctx.hM_W_f_eq]
          exact max_le_max (add_le_add le_rfl hp'.2.2)
            (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl hp'.1) hRn_nn)
              (mul_le_mul_of_nonneg_right hp'.2.1 hRn_nn)))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul hfd_n hlf_n (norm_nonneg _) ctx.hL_W_pos.le).trans (by rw [ctx.hM_W_acc_eq]; linarith only []))
    intro n hn
    induction n with
    | zero =>
      have h0 := hφ_in_box 0 ⟨by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg N) hh.1.le),
        mul_nonneg (Nat.cast_nonneg N) hh.1.le⟩
      rw [hφ_zero_Y] at h0
      refine ⟨fun j hj => ?_, ?_⟩
      · cases Nat.eq_zero_of_le_zero hj
        exact ⟨by change |Y₀.1| ≤ ctx.R_big; linarith only [h0.1],
               by change |Y₀.2.1| ≤ ctx.R_big; linarith only [h0.2.1],
               by change |Y₀.2.2 - ctx.k₀| ≤ ctx.r_M; linarith only [h0.2.2, ctx.hr_M]⟩
      · simp [hφ_zero_Y]
    | succ k ih =>
      have hkeep_k : ∀ j ≤ k, Φ^[j] Y₀ ∈ K_box := (ih (Nat.le_of_succ_le hn)).1
      have hstep_err : ∀ j < k + 1,
          ‖Φ^[j + 1] Y₀ - ctx.φ_W (sgn * ((j + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀‖ ≤
            (1 + ctx.L_W * h) * ‖Φ^[j] Y₀ - ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀‖ +
              (ctx.S.C_H + ctx.M_W_acc) * h ^ 2 := by
        intro j hj
        have hj_le : j ≤ k := Nat.le_of_lt_succ hj
        have hj_in : Φ^[j] Y₀ ∈ K_box := hkeep_k j hj_le
        have htj : sgn * (j : ℝ) * h ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h) := by
          have habs : |sgn * (j : ℝ) * h| ≤ (N : ℝ) * h := by
            rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos hh.1]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hj_le.trans (Nat.le_of_succ_le hn))) hh.1.le
          exact ⟨by linarith only [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
        have htj1 : sgn * ((j + 1 : ℕ) : ℝ) * h ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h) := by
          have habs : |sgn * ((j + 1 : ℕ) : ℝ) * h| ≤ (N : ℝ) * h := by
            rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg (Nat.cast_nonneg (j + 1)), abs_of_pos hh.1]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hj.trans_le hn)) hh.1.le
          exact ⟨by linarith only [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
        have hw_tay : ‖ctx.φ_W (sgn * ((j + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀ -
            (ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀ +
              (sgn * h) • limField (limParamOf A μ) (ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀))‖ ≤
            ctx.M_W_acc * h ^ 2 := by
          have hdt : sgn * ((j + 1 : ℕ) : ℝ) * h - sgn * (j : ℝ) * h = sgn * h := by push_cast; ring
          by_cases hs : 0 ≤ sgn
          · have hst : sgn * (j : ℝ) * h ≤ sgn * ((j + 1 : ℕ) : ℝ) * h := by
              rw [← sub_nonneg, hdt]; exact mul_nonneg hs hh.1.le
            have ht := flow_taylor_step htj htj1 hst hφ_ode_Y hV_d hM_W_bd
            have hsq : (sgn * h) ^ 2 = h ^ 2 := by
              rw [mul_pow, ← sq_abs, hsgn]; ring
            rw [hdt, hsq] at ht; exact ht
          · push Not at hs
            let w_r : ℝ → Three := fun τ => ctx.φ_W (-τ) (limParamOf A μ) Y₀
            let V_r : Three → Three := fun Y => -limField (limParamOf A μ) Y
            have hsub_r : ∀ τ ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h), -τ ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h) :=
              fun τ hτ => ⟨by linarith only [hτ.2], by linarith only [hτ.1]⟩
            have hwr_d : ∀ u ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h),
                HasDerivWithinAt w_r (V_r (w_r u)) (Icc (-(N : ℝ) * h) ((N : ℝ) * h)) u := fun u hu =>
              ((hφ_ode_Y (-u) (hsub_r u hu)).scomp u (hasDerivAt_neg u).hasDerivWithinAt hsub_r).congr_deriv
                (by simp [V_r, w_r])
            have hVr_d : ∀ u ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h),
                HasDerivWithinAt (fun τ => V_r (w_r τ)) (fderiv ℝ V_r (w_r u) (V_r (w_r u)))
                  (Icc (-(N : ℝ) * h) ((N : ℝ) * h)) u := fun u hu =>
              (((hV_d (-u) (hsub_r u hu)).scomp u (hasDerivAt_neg u).hasDerivWithinAt hsub_r).neg).congr_deriv (by
                have hfn : fderiv ℝ V_r (w_r u) = -fderiv ℝ (limField (limParamOf A μ)) (w_r u) :=
                  ((hasFDerivAt_limField _ _).neg.fderiv).trans (by rw [(hasFDerivAt_limField _ _).fderiv])
                simp [V_r, w_r, hfn])
            have hst : -(sgn * (j : ℝ) * h) ≤ -(sgn * ((j + 1 : ℕ) : ℝ) * h) := by
              rw [← sub_nonneg, show -(sgn * ((j + 1 : ℕ) : ℝ) * h) - -(sgn * (j : ℝ) * h) = -sgn * h by push_cast; ring]
              exact mul_nonneg (by linarith only [hs]) hh.1.le
            have ht := flow_taylor_step (hsub_r _ htj) (hsub_r _ htj1) hst hwr_d hVr_d (fun u hu => by
              have hfn : fderiv ℝ V_r (w_r u) = -fderiv ℝ (limField (limParamOf A μ)) (w_r u) :=
                ((hasFDerivAt_limField _ _).neg.fderiv).trans (by rw [(hasFDerivAt_limField _ _).fderiv])
              have heq_n : ‖fderiv ℝ V_r (w_r u) (V_r (w_r u))‖ =
                  ‖fderiv ℝ (limField (limParamOf A μ)) (w_r u) (limField (limParamOf A μ) (w_r u))‖ := by
                simp [V_r, hfn]
              rw [heq_n]; exact hM_W_bd (-u) (hsub_r u hu))
            have hdt_r : -(sgn * ((j + 1 : ℕ) : ℝ) * h) - -(sgn * (j : ℝ) * h) = -(sgn * h) := by push_cast; ring
            have hsq : (-(sgn * h)) ^ 2 = h ^ 2 := by
              rw [neg_sq, mul_pow, ← sq_abs, hsgn]; ring
            rw [hdt_r, hsq] at ht
            simpa [w_r, V_r, neg_smul] using ht
        have hiter : Φ^[j + 1] Y₀ = Φ^[j] Y₀ + (sgn * h) • H (Φ^[j] Y₀) := by
          rw [Function.iterate_succ_apply', hΦ_eq]
        have hsp : Φ^[j + 1] Y₀ - ctx.φ_W (sgn * ((j + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀ =
            (Φ^[j] Y₀ - ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀) +
            (sgn * h) • (limField (limParamOf A μ) (Φ^[j] Y₀) -
              limField (limParamOf A μ) (ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀)) +
            (sgn * h) • (H (Φ^[j] Y₀) - limField (limParamOf A μ) (Φ^[j] Y₀)) -
            (ctx.φ_W (sgn * ((j + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀ -
              (ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀ +
                (sgn * h) • limField (limParamOf A μ) (ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀))) := by
          rw [hiter, smul_sub, smul_sub]; abel
        have hlip_j : ‖limField (limParamOf A μ) (Φ^[j] Y₀) -
            limField (limParamOf A μ) (ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀)‖ ≤
            ctx.L_W * ‖Φ^[j] Y₀ - ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀‖ := by
          have h1 := ctx.hnorm_of_box _ hj_in.1 hj_in.2.1 hj_in.2.2
          have hbx := hφ_in_box _ htj
          have h2 := ctx.hnorm_of_box _ (by linarith only [hbx.1]) (by linarith only [hbx.2.1]) (by linarith only [hbx.2.2, ctx.hr_M])
          have hp' := ctx.hp_bds μ hμ
          exact (limField_is_sub_norm_lip hRn_nn h1 h2).trans
            (mul_le_mul_of_nonneg_right (by rw [ctx.hL_W_eq]; linarith only [hp'.1, hp'.2.1, hRn_nn, hp_nn, ctx.hM_W_f_nn]) (norm_nonneg _))
        have htri := (norm_sub_le
          ((Φ^[j] Y₀ - ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀) +
            (sgn * h) • (limField (limParamOf A μ) (Φ^[j] Y₀) -
              limField (limParamOf A μ) (ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀)) +
            (sgn * h) • (H (Φ^[j] Y₀) - limField (limParamOf A μ) (Φ^[j] Y₀)))
          (ctx.φ_W (sgn * ((j + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀ -
            (ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀ +
              (sgn * h) • limField (limParamOf A μ) (ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀)))).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        rw [hsp]
        have hterm1 : ‖(sgn * h) • (limField (limParamOf A μ) (Φ^[j] Y₀) -
            limField (limParamOf A μ) (ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀))‖ ≤
            ctx.L_W * h * ‖Φ^[j] Y₀ - ctx.φ_W (sgn * (j : ℝ) * h) (limParamOf A μ) Y₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos hh.1]
          exact (mul_le_mul_of_nonneg_left hlip_j hh.1.le).trans_eq (by ring)
        have hterm2 : ‖(sgn * h) • (H (Φ^[j] Y₀) - limField (limParamOf A μ) (Φ^[j] Y₀))‖ ≤
            ctx.S.C_H * h ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos hh.1]
          exact (mul_le_mul_of_nonneg_left (hH_c0 _ hj_in) hh.1.le).trans_eq (by ring)
        linarith only [htri, hterm1, hterm2, hw_tay]
      have hgr_k1 := discrete_gronwall (e := fun n => ‖Φ^[n] Y₀ - ctx.φ_W (sgn * (n : ℝ) * h) (limParamOf A μ) Y₀‖)
        ctx.hL_W_pos.le hh.1.le hCM_nn le_rfl
        (by simp [hφ_zero_Y]) hstep_err (k + 1) le_rfl
      have hgr_bd : ‖Φ^[k + 1] Y₀ - ctx.φ_W (sgn * ((k + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀‖ ≤
          Real.exp (ctx.L_W * ((k + 1 : ℕ) : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * ((k + 1 : ℕ) : ℝ) * h ^ 2) := by
        rw [zero_add] at hgr_k1
        exact hgr_k1.trans_eq (by ring)
      have hE0_bd : Real.exp (ctx.L_W * ((k + 1 : ℕ) : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * ((k + 1 : ℕ) : ℝ) * h ^ 2) ≤
          ctx.E_c0_const * h := by
        have hkh : ((k + 1 : ℕ) : ℝ) * h ≤ ctx.T_max :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.1.le).trans hN.2.2.2.2.2.2
        have hexp : Real.exp (ctx.L_W * ((k + 1 : ℕ) : ℝ) * h) ≤ Real.exp (ctx.L_W * ctx.T_max) :=
          Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkh ctx.hL_W_pos.le)
        have h1 := mul_le_mul hexp (mul_le_mul_of_nonneg_left hkh hCM_nn)
          (mul_nonneg hCM_nn (mul_nonneg (Nat.cast_nonneg (k + 1)) hh.1.le)) (Real.exp_pos _).le
        calc _ = (Real.exp (ctx.L_W * ((k + 1 : ℕ) : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * (((k + 1 : ℕ) : ℝ) * h))) * h := by ring
          _ ≤ (Real.exp (ctx.L_W * ctx.T_max) * ((ctx.S.C_H + ctx.M_W_acc) * ctx.T_max)) * h := mul_le_mul_of_nonneg_right h1 hh.1.le
          _ ≤ ctx.E_c0_const * h := mul_le_mul_of_nonneg_right (by rw [ctx.hE_c0_eq]; linarith only []) hh.1.le
      have htk1 : sgn * ((k + 1 : ℕ) : ℝ) * h ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h) := by
        have habs : |sgn * ((k + 1 : ℕ) : ℝ) * h| ≤ (N : ℝ) * h := by
          rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg (Nat.cast_nonneg (k + 1)), abs_of_pos hh.1]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.1.le
        exact ⟨by linarith only [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
      have hbx := hφ_in_box _ htk1
      have hmem_k1 : Φ^[k + 1] Y₀ ∈ K_box := by
        have he := hgr_bd.trans hE0_bd
        have h1 := (norm_fst_le _).trans (he.trans (ctx.hh_E0_1 h hh))
        have h2 := ((norm_fst_le _).trans (norm_snd_le _)).trans (he.trans (ctx.hh_E0_1 h hh))
        have h3 := ((norm_snd_le _).trans (norm_snd_le _)).trans (he.trans (ctx.hh_E0_M h hh))
        have ha1 := abs_sub_abs_le_abs_sub (Φ^[k + 1] Y₀).1 (ctx.φ_W (sgn * ((k + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀).1
        have ha2 := abs_sub_abs_le_abs_sub (Φ^[k + 1] Y₀).2.1 (ctx.φ_W (sgn * ((k + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀).2.1
        have ha3 := abs_sub_abs_le_abs_sub ((Φ^[k + 1] Y₀).2.2 - ctx.k₀) ((ctx.φ_W (sgn * ((k + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀).2.2 - ctx.k₀)
        rw [show ((Φ^[k + 1] Y₀).2.2 - ctx.k₀) - ((ctx.φ_W (sgn * ((k + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀).2.2 - ctx.k₀) =
          (Φ^[k + 1] Y₀).2.2 - (ctx.φ_W (sgn * ((k + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀).2.2 by ring] at ha3
        change |(Φ^[k + 1] Y₀).1 - (ctx.φ_W (sgn * ((k + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀).1| ≤ 1 / 4 at h1
        change |(Φ^[k + 1] Y₀).2.1 - (ctx.φ_W (sgn * ((k + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀).2.1| ≤ 1 / 4 at h2
        change |(Φ^[k + 1] Y₀).2.2 - (ctx.φ_W (sgn * ((k + 1 : ℕ) : ℝ) * h) (limParamOf A μ) Y₀).2.2| ≤ ctx.r_M / 4 at h3
        exact ⟨by linarith only [ha1, h1, hbx.1], by linarith only [ha2, h2, hbx.2.1], by linarith only [ha3, h3, hbx.2.2, ctx.hr_M]⟩
      exact ⟨fun j hj => by
        rcases Nat.of_le_succ hj with hj' | rfl
        · exact hkeep_k j hj'
        · exact hmem_k1, hgr_bd⟩
  -- Now invoke `discrete_flow_approx` once for the `C^1` error bound!
  have hab_sub : Icc (-(N : ℝ) * h) ((N : ℝ) * h) ⊆ Icc ctx.a_W ctx.b_W := fun t ht =>
    ⟨by rw [ctx.ha_W_eq]; linarith only [ht.1, hτ_le_lim],
     by rw [ctx.hb_W_eq]; linarith only [ht.2, hτ_le_lim]⟩
  have hφ_cd_Y : ∀ t ∈ Ioo (-(N : ℝ) * h - 1 / 2) ((N : ℝ) * h + 1 / 2),
      ∀ Y ∈ ball Y₀ (ctx.r_flow / 8),
      ContDiffAt ℝ ∞ (fun q : ℝ × Three => ctx.φ_W q.1 (limParamOf A μ) q.2) (t, Y) := fun t ht Y hY => by
    have hneg : -(N : ℝ) * h = -((N : ℝ) * h) := by ring
    have ht_lim : t ∈ Ioo ctx.a_W ctx.b_W :=
      ⟨by rw [ctx.ha_W_eq]; linarith only [ht.1, hneg, hτ_le_lim],
       by rw [ctx.hb_W_eq]; linarith only [ht.2, hτ_le_lim]⟩
    have hY_in : Y ∈ ball (r, A.u0 μ * r, A.k_loc μ) (ctx.r_flow / 4) := by
      rw [mem_ball] at hY ⊢
      exact (dist_triangle Y Y₀ _).trans_lt (by linarith only [hY, hY₀_cl])
    obtain ⟨_, _, hpW, hYW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Y hY_in
    exact (ctx.hφ_cd t ht_lim r (ctx.mem_R_seg hr) (limParamOf A μ) hpW Y hYW).comp (t, Y)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  have hφ_ode_Y : ∀ t ∈ Ioo (-(N : ℝ) * h - 1 / 2) ((N : ℝ) * h + 1 / 2),
      ∀ Y ∈ ball Y₀ (ctx.r_flow / 8),
      HasDerivAt (fun s => ctx.φ_W s (limParamOf A μ) Y) (limField (limParamOf A μ) (ctx.φ_W t (limParamOf A μ) Y)) t :=
    fun t ht Y hY => by
      have hneg : -(N : ℝ) * h = -((N : ℝ) * h) := by ring
      have ht_lim : t ∈ Ioo ctx.a_W ctx.b_W :=
        ⟨by rw [ctx.ha_W_eq]; linarith only [ht.1, hneg, hτ_le_lim],
         by rw [ctx.hb_W_eq]; linarith only [ht.2, hτ_le_lim]⟩
      have hY_in : Y ∈ ball (r, A.u0 μ * r, A.k_loc μ) (ctx.r_flow / 4) := by
        rw [mem_ball] at hY ⊢
        exact (dist_triangle Y Y₀ _).trans_lt (by linarith only [hY, hY₀_cl])
      obtain ⟨_, _, hpW, hYW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Y hY_in
      exact ((ctx.hφ_ode r (ctx.mem_R_seg hr) (limParamOf A μ) hpW Y hYW).2 t ⟨ht_lim.1.le, ht_lim.2.le⟩).hasDerivAt
        (Icc_mem_nhds ht_lim.1 ht_lim.2)
  have hvar_d : ∀ t ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h),
      HasDerivWithinAt (fun s => fderiv ℝ (ctx.φ_W s (limParamOf A μ)) Y₀)
        ((fderiv ℝ (limField (limParamOf A μ)) (ctx.φ_W t (limParamOf A μ) Y₀)).comp
          (fderiv ℝ (ctx.φ_W t (limParamOf A μ)) Y₀)) (Icc (-(N : ℝ) * h) ((N : ℝ) * h)) t :=
    fun t ht => (flow_variational_ode_clm (by have := ctx.hr_flow; positivity) hφ_cd_Y hφ_ode_Y t
      ⟨by linarith only [ht.1], by linarith only [ht.2]⟩).hasDerivWithinAt
  have hvar_bd : ∀ t ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h),
      ‖fderiv ℝ (ctx.φ_W t (limParamOf A μ)) Y₀‖ ≤ ctx.M_dW := fun t ht => by
    have hneg : -(N : ℝ) * h = -((N : ℝ) * h) := by ring
    have ht_lim : t ∈ Icc (-ctx.T_lim) ctx.T_lim := ⟨by linarith only [ht.1, hneg, hτ_le_lim], by linarith only [ht.2, hτ_le_lim]⟩
    obtain ⟨hp_cl, hY_cl, _, _⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Y₀ hY₀_ball
    exact (ctx.hφ_bds t ht_lim r (ctx.mem_R_seg hr) _ hp_cl _ hY_cl).2.1
  have hfd_W_bd : ∀ t ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h),
      ‖fderiv ℝ (limField (limParamOf A μ)) (ctx.φ_W t (limParamOf A μ) Y₀)‖ ≤ ctx.L_W := fun t ht => by
    have hbx := hφ_in_box t ht
    have hY_n := ctx.hnorm_of_box _ (by linarith only [hbx.1]) (by linarith only [hbx.2.1]) (by linarith only [hbx.2.2, ctx.hr_M])
    have hp' := ctx.hp_bds μ hμ
    exact fderiv_limField_norm_le (by
      have h1 : |(ctx.φ_W t (limParamOf A μ) Y₀).2.2 - (limParamOf A μ).1| ≤ ctx.R_norm + ctx.p_abs_hi :=
        (abs_sub _ _).trans (add_le_add (((norm_snd_le _).trans (norm_snd_le _)).trans hY_n) hp'.1)
      have h2 : |(ctx.φ_W t (limParamOf A μ) Y₀).1| ≤ ctx.R_norm := (norm_fst_le _).trans hY_n
      rw [ctx.hL_W_eq]; linarith only [h1, h2, hp'.2.1, hRn_nn, hp_nn, ctx.hM_W_f_nn])
  have hlf_W_bd : ∀ t ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h),
      ‖limField (limParamOf A μ) (ctx.φ_W t (limParamOf A μ) Y₀)‖ ≤ ctx.M_W_f := fun t ht => by
    have hbx := hφ_in_box t ht
    have hY_n := ctx.hnorm_of_box _ (by linarith only [hbx.1]) (by linarith only [hbx.2.1]) (by linarith only [hbx.2.2, ctx.hr_M])
    have hp' := ctx.hp_bds μ hμ
    exact (limField_norm_le hRn_nn hY_n).trans (by
      rw [ctx.hM_W_f_eq]
      exact max_le_max (add_le_add le_rfl hp'.2.2)
        (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl hp'.1) hRn_nn)
          (mul_le_mul_of_nonneg_right hp'.2.1 hRn_nn)))
  have hφ_lip_t : ∀ s t, s ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h) → t ∈ Icc (-(N : ℝ) * h) ((N : ℝ) * h) →
      ‖ctx.φ_W s (limParamOf A μ) Y₀ - ctx.φ_W t (limParamOf A μ) Y₀‖ ≤ ctx.M_W_f * |s - t| := fun s t hs ht => by
    have hm := (convex_Icc (-(N : ℝ) * h) ((N : ℝ) * h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ => ctx.φ_W τ (limParamOf A μ) Y₀)
      (f' := fun τ => limField (limParamOf A μ) (ctx.φ_W τ (limParamOf A μ) Y₀))
      (fun τ hτ => by
        obtain ⟨_, _, hpW, hYW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Y₀ hY₀_ball
        exact ((ctx.hφ_ode r (ctx.mem_R_seg hr) (limParamOf A μ) hpW Y₀ hYW).2 τ (hab_sub hτ)).mono hab_sub)
      hlf_W_bd ht hs
    simpa [Real.norm_eq_abs] using hm
  have happrox := discrete_flow_approx (p := limParamOf A μ) (φ := fun t => ctx.φ_W t (limParamOf A μ))
    (H := H) (K_box := K_box) (Y₀ := Y₀) (sgn := sgn) (h := h)
    (a := -(N : ℝ) * h) (b := (N : ℝ) * h) (R_φ := ctx.R_norm) (C_H := ctx.S.C_H)
    (L_W := ctx.L_W) (M_W := ctx.M_W_acc) (M_dW := ctx.M_dW) (N := N)
    hsgn hh.1 ctx.S.hC_H ctx.hL_W_pos.le ctx.hM_W_acc_pos.le ctx.hM_dW.le hRn_pos
    (fun n hn => by
      have habs : |sgn * (n : ℝ) * h| ≤ (N : ℝ) * h := by
        rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos hh.1]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.1.le
      exact ⟨by linarith only [(abs_le.mp habs).1], (abs_le.mp habs).2⟩)
    (by obtain ⟨_, _, hpW, hYW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Y₀ hY₀_ball
        exact (ctx.hφ_ode r (ctx.mem_R_seg hr) (limParamOf A μ) hpW Y₀ hYW).1)
    (fun t ht => by
      obtain ⟨_, _, hpW, hYW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Y₀ hY₀_ball
      exact ((ctx.hφ_ode r (ctx.mem_R_seg hr) (limParamOf A μ) hpW Y₀ hYW).2 t (hab_sub ht)).mono hab_sub)
    (fun t ht => by
      have hbx := hφ_in_box t ht
      exact ctx.hnorm_of_box _ (by linarith only [hbx.1]) (by linarith only [hbx.2.1]) (by linarith only [hbx.2.2, ctx.hr_M]))
    hvar_d
    (by
      have hid : ctx.φ_W 0 (limParamOf A μ) =ᶠ[𝓝 Y₀] id :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by have := ctx.hr_flow; positivity : (0 : ℝ) < ctx.r_flow / 8)))
          fun Y hY => by
            have hY_in : Y ∈ ball (r, A.u0 μ * r, A.k_loc μ) (ctx.r_flow / 4) := by
              rw [mem_ball] at hY ⊢
              exact (dist_triangle Y Y₀ _).trans_lt (by linarith only [hY, hY₀_cl])
            obtain ⟨_, _, hpW, hYW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Y hY_in
            exact (ctx.hφ_ode r (ctx.mem_R_seg hr) (limParamOf A μ) hpW Y hYW).1
      rw [hid.fderiv_eq, fderiv_id])
    hvar_bd
    (fun t ht => ⟨hfd_W_bd t ht, (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by rw [mul_comm]; exact mul_le_mul (hvar_bd t ht) (hfd_W_bd t ht) (norm_nonneg _) ctx.hM_dW.le)⟩)
    hH_cd hH_c0 hH_c1 hH_b1
    (fun t ht => (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul (hfd_W_bd t ht) (hlf_W_bd t ht) (norm_nonneg _) ctx.hL_W_pos.le).trans
        (by rw [ctx.hM_W_acc_eq]; linarith only [])))
    (fun s t hs ht => by
      have hp_nn : 0 ≤ ctx.p_abs_hi := by
        have h1 : 0 ≤ ctx.l_abs_hi := by rw [ctx.hl_abs_hi_eq]; linarith only [abs_nonneg ctx.l₀, ctx.hkl_pos]
        rw [ctx.hp_abs_hi_eq]; linarith only [ctx.hk₀, h1, abs_nonneg ctx.e₀, mul_nonneg ctx.hu_abs_hi_nn (by linarith only [ctx.hk₀] : 0 ≤ 2 * ctx.k₀)]
      calc ‖fderiv ℝ (limField (limParamOf A μ)) (ctx.φ_W s (limParamOf A μ) Y₀) -
            fderiv ℝ (limField (limParamOf A μ)) (ctx.φ_W t (limParamOf A μ) Y₀)‖
          ≤ 2 * ‖ctx.φ_W s (limParamOf A μ) Y₀ - ctx.φ_W t (limParamOf A μ) Y₀‖ :=
            fderiv_limField_lip (limParamOf A μ) _ _
        _ ≤ 2 * (ctx.M_W_f * |s - t|) := mul_le_mul_of_nonneg_left (hφ_lip_t s t hs ht) (by norm_num)
        _ = (2 * ctx.M_W_f) * |s - t| := by ring
        _ ≤ ctx.L_W * |s - t| := mul_le_mul_of_nonneg_right (by rw [ctx.hL_W_eq]; linarith only [hp_nn, hRn_nn]) (abs_nonneg _))
    (fun s t hs ht => by
      have hm := (convex_Icc (-(N : ℝ) * h) ((N : ℝ) * h)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ => fderiv ℝ (ctx.φ_W τ (limParamOf A μ)) Y₀)
        (f' := fun τ => (fderiv ℝ (limField (limParamOf A μ)) (ctx.φ_W τ (limParamOf A μ) Y₀)).comp
          (fderiv ℝ (ctx.φ_W τ (limParamOf A μ)) Y₀))
        hvar_d
        (fun τ hτ => (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by rw [mul_comm]; exact mul_le_mul (hvar_bd τ hτ) (hfd_W_bd τ hτ) (norm_nonneg _) ctx.hM_dW.le))
        ht hs
      simpa [Real.norm_eq_abs] using hm)
    (fun Y Z hY hZ => by
      have hp' := ctx.hp_bds μ hμ
      exact (limField_is_sub_norm_lip (by linarith only [hRn_pos] : 0 ≤ ctx.R_norm + 1) hY hZ).trans
        (mul_le_mul_of_nonneg_right (by rw [ctx.hL_W_eq]; linarith only [hp'.1, hp'.2.1, hp_nn, hRn_nn, ctx.hM_W_f_nn]) (norm_nonneg _)))
    (fun n hn => by rw [← hΦ_eq]; exact (hgr_all n hn).1 n le_rfl)
    (by
      have hkh : (N : ℝ) * h ≤ ctx.T_max := hN.2.2.2.2.2.2
      have hexp : Real.exp (ctx.L_W * (N : ℝ) * h) ≤ Real.exp (ctx.L_W * ctx.T_max) :=
        Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkh ctx.hL_W_pos.le)
      have h1 := mul_le_mul hexp
        (mul_le_mul_of_nonneg_left hkh hCM_nn) (mul_nonneg hCM_nn (mul_nonneg (Nat.cast_nonneg N) hh.1.le)) (Real.exp_pos _).le
      have h2 : Real.exp (ctx.L_W * (N : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * (N : ℝ) * h ^ 2) ≤ ctx.E_c0_const * h := by
        calc _ = (Real.exp (ctx.L_W * (N : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * ((N : ℝ) * h))) * h := by ring
          _ ≤ (Real.exp (ctx.L_W * ctx.T_max) * ((ctx.S.C_H + ctx.M_W_acc) * ctx.T_max)) * h := mul_le_mul_of_nonneg_right h1 hh.1.le
          _ ≤ ctx.E_c0_const * h := mul_le_mul_of_nonneg_right (by rw [ctx.hE_c0_eq]; linarith only []) hh.1.le
      exact h2.trans ((ctx.hh_E0_1 h hh).trans (by norm_num)))
  refine ⟨fun n hn => ?_, ?_, ?_⟩
  · have hmem := (hgr_all n hn).1 n le_rfl
    have hc0_n := (hgr_all n hn).2
    have hkh : (n : ℝ) * h ≤ ctx.T_max :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.1.le).trans hN.2.2.2.2.2.2
    have hexp : Real.exp (ctx.L_W * (n : ℝ) * h) ≤ Real.exp (ctx.L_W * ctx.T_max) :=
      Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkh ctx.hL_W_pos.le)
    have h1 := mul_le_mul hexp
      (mul_le_mul_of_nonneg_left hkh hCM_nn) (mul_nonneg hCM_nn (mul_nonneg (Nat.cast_nonneg n) hh.1.le)) (Real.exp_pos _).le
    have hc0_e : ‖Φ^[n] Y₀ - ctx.φ_W (sgn * (n : ℝ) * h) (limParamOf A μ) Y₀‖ ≤ ctx.E_c0_const * h :=
      hc0_n.trans (by
        calc _ = (Real.exp (ctx.L_W * (n : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * ((n : ℝ) * h))) * h := by ring
          _ ≤ (Real.exp (ctx.L_W * ctx.T_max) * ((ctx.S.C_H + ctx.M_W_acc) * ctx.T_max)) * h := mul_le_mul_of_nonneg_right h1 hh.1.le
          _ ≤ ctx.E_c0_const * h := mul_le_mul_of_nonneg_right (by rw [ctx.hE_c0_eq]; linarith only []) hh.1.le)
    have hsc_in : scaleH h (Φ^[n] Y₀) ∈ ball ((0 : ℝ), (0 : ℝ), ctx.k₀) I.r_h := by
      have hsc := (ctx.S.fwd_eq μ hμ_H h ⟨hh.1, by linarith only [ctx.hh_le_S h hh, ctx.S.hh_H]⟩
        (Φ^[n] Y₀) hmem.1 hmem.2.1 (by rw [← ctx.hk₀_eq]; exact hmem.2.2)).1
      rwa [← ctx.hk₀_eq] at hsc
    exact ⟨hc0_e, hmem.1, hmem.2.1, hmem.2.2, hsc_in,
      fromHeight_scaleH_in_box A ctx.hR_big ctx.hr_M ctx.hM_off hh.1 (ctx.hh_r_box h hh)
        (by rw [← ctx.hk₀_eq]; exact ctx.hh_y_box h hh) hb.2.2.2.2.2.2.2.2 hmem.1 hmem.2.1 (by rw [← ctx.hk₀_eq]; exact hmem.2.2)⟩
  · rw [hΦ_eq]; exact happrox.2.1
  · rw [hΦ_eq]
    have hbd := happrox.2.2
    have hkh : (N : ℝ) * h ≤ ctx.T_max := hN.2.2.2.2.2.2
    have hE0_N : Real.exp (ctx.L_W * (N : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * (N : ℝ) * h) ≤ ctx.E_c0_const := by
      have hexp : Real.exp (ctx.L_W * (N : ℝ) * h) ≤ Real.exp (ctx.L_W * ctx.T_max) :=
        Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkh ctx.hL_W_pos.le)
      have h1 := mul_le_mul hexp
        (mul_le_mul_of_nonneg_left hkh hCM_nn) (mul_nonneg hCM_nn (mul_nonneg (Nat.cast_nonneg N) hh.1.le)) (Real.exp_pos _).le
      have h1' : Real.exp (ctx.L_W * (N : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * (N : ℝ) * h) ≤
          Real.exp (ctx.L_W * ctx.T_max) * ((ctx.S.C_H + ctx.M_W_acc) * ctx.T_max) := by
        simpa only [mul_assoc] using h1
      rw [ctx.hE_c0_eq]; linarith only [h1']
    have hM1_le : (ctx.S.C_H + 2 * (Real.exp (ctx.L_W * (N : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * (N : ℝ) * h))) * ctx.M_dW +
        (ctx.M_dW * ctx.L_W + ctx.M_dW * ctx.L_W ^ 2) ≤ ctx.M1_const := by
      have h1 := mul_le_mul_of_nonneg_right
        (by linarith only [hE0_N] :
          ctx.S.C_H + 2 * (Real.exp (ctx.L_W * (N : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * (N : ℝ) * h)) ≤
            ctx.S.C_H + 2 * ctx.E_c0_const) ctx.hM_dW.le
      rw [ctx.hM1_eq]; linarith only [h1]
    have hmax_nn : 0 ≤ max ctx.L_W ctx.S.C_H := le_trans ctx.hL_W_pos.le (le_max_left _ _)
    have hM1_nn : 0 ≤ ctx.M1_const := by
      rw [ctx.hM1_eq]
      have := ctx.S.hC_H; have := ctx.hE_c0_pos; have := ctx.hM_dW; have := ctx.hL_W_pos
      positivity
    have hexp : Real.exp (max ctx.L_W ctx.S.C_H * (N : ℝ) * h) ≤ Real.exp (max ctx.L_W ctx.S.C_H * ctx.T_max) :=
      Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkh hmax_nn)
    have hLHS_nn : 0 ≤ ((ctx.S.C_H + 2 * (Real.exp (ctx.L_W * (N : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * (N : ℝ) * h))) * ctx.M_dW +
        (ctx.M_dW * ctx.L_W + ctx.M_dW * ctx.L_W ^ 2)) * ((N : ℝ) * h) := by
      have h0 : 0 ≤ Real.exp (ctx.L_W * (N : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * (N : ℝ) * h) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg hCM_nn (Nat.cast_nonneg N)) hh.1.le)
      exact mul_nonneg (by nlinarith only [ctx.S.hC_H, h0, ctx.hM_dW, ctx.hL_W_pos, sq_nonneg ctx.L_W])
        (mul_nonneg (Nat.cast_nonneg N) hh.1.le)
    have h1 := mul_le_mul hexp (mul_le_mul hM1_le hkh (mul_nonneg (Nat.cast_nonneg N) hh.1.le) hM1_nn)
      hLHS_nn (Real.exp_pos _).le
    calc ‖fderiv ℝ (fun Y => Y + (sgn * h) • H Y)^[N] Y₀ - fderiv ℝ (ctx.φ_W (sgn * (N : ℝ) * h) (limParamOf A μ)) Y₀‖
        ≤ Real.exp (max ctx.L_W ctx.S.C_H * (N : ℝ) * h) *
            (((ctx.S.C_H + 2 * (Real.exp (ctx.L_W * (N : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * (N : ℝ) * h))) * ctx.M_dW +
              (ctx.M_dW * ctx.L_W + ctx.M_dW * ctx.L_W ^ 2)) * ((N : ℝ) * h) * h) := by
          simpa only [mul_assoc, sq] using hbd
      _ = (Real.exp (max ctx.L_W ctx.S.C_H * (N : ℝ) * h) *
            (((ctx.S.C_H + 2 * (Real.exp (ctx.L_W * (N : ℝ) * h) * ((ctx.S.C_H + ctx.M_W_acc) * (N : ℝ) * h))) * ctx.M_dW +
              (ctx.M_dW * ctx.L_W + ctx.M_dW * ctx.L_W ^ 2)) * ((N : ℝ) * h))) * h := by ring
      _ ≤ (Real.exp (max ctx.L_W ctx.S.C_H * ctx.T_max) * (ctx.M1_const * ctx.T_max)) * h := mul_le_mul_of_nonneg_right h1 hh.1.le
      _ ≤ ctx.E_c1_const * h := mul_le_mul_of_nonneg_right (by rw [ctx.hE_c1_eq]; linarith only []) hh.1.le
-- Step 10: Endpoint bounds, `C^1` regularity, `F_at_line_bd`, and Jacobian closeness.

private lemma flow_near_line (ctx : CentralCtx A I G R₀) : ∀ (pos : Bool) (μ : Λ), μ ∈ ball μ₀ ctx.δ_c →
    ∀ h ∈ Ioo 0 ctx.h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b,
    let sgn := sideSgn pos
    let N := ctx.N_step μ h
    let W := (if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) (r, ZM.1, ZM.2)
    let W_lim := (r + sgn * A.k_loc μ * (N : ℝ) * h,
      A.u0 μ * (r + sgn * A.k_loc μ * (N : ℝ) * h), A.k_loc μ)
    ‖W - W_lim‖ ≤ ctx.M_dW * ctx.r_b + ctx.E_c0_const * h := by
  intro pos μ hμ h hh r hr ZM hZM sgn N W W_lim
  have hb := ctx.hμ_bds μ hμ
  have hN := ctx.N_bds μ hμ h hh
  have hτ_le_lim : (N : ℝ) * h ≤ ctx.T_lim := hN.2.2.2.2.2.2.trans ctx.hT_max_le_lim
  have ht_lim : sgn * (N : ℝ) * h ∈ Icc (-ctx.T_lim) ctx.T_lim := by
    have habs : |sgn * (N : ℝ) * h| ≤ (N : ℝ) * h := by
      cases pos <;> simp [sgn, sideSgn, abs_of_pos hh.1]
    exact ⟨by linarith only [(abs_le.mp habs).1, hτ_le_lim], (abs_le.mp habs).2.trans hτ_le_lim⟩
  have h1 := ((ctx.flow_approx_side pos μ hμ h hh r hr ZM hZM).1 N le_rfl).1
  have hmv := (convex_closedBall (r, A.u0 μ * r, A.k_loc μ) ctx.r_b).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := ctx.φ_W (sgn * (N : ℝ) * h) (limParamOf A μ))
    (f' := fun Z => fderiv ℝ (ctx.φ_W (sgn * (N : ℝ) * h) (limParamOf A μ)) Z)
    (fun Z hZ => by
      have hZ_in : Z ∈ ball (r, A.u0 μ * r, A.k_loc μ) (ctx.r_flow / 4) :=
        closedBall_subset_ball (by linarith only [ctx.hrb_flow, ctx.hr_flow]) hZ
      obtain ⟨_, _, hpW, hZW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Z hZ_in
      exact ((ctx.hφ_cd _ (ctx.hT_sub ht_lim) r (ctx.mem_R_seg hr) _ hpW Z hZW).comp Z
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)
        |>.hasFDerivAt.hasFDerivWithinAt)
    (fun Z hZ => by
      have hZ_in : Z ∈ ball (r, A.u0 μ * r, A.k_loc μ) (ctx.r_flow / 4) :=
        closedBall_subset_ball (by linarith only [ctx.hrb_flow, ctx.hr_flow]) hZ
      obtain ⟨hp_cl, hZ_cl, _, _⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Z hZ_in
      exact (ctx.hφ_bds _ ht_lim r (ctx.mem_R_seg hr) _ hp_cl _ hZ_cl).2.1)
    (mem_closedBall_self ctx.hr_b.le)
    (by
      rw [mem_closedBall, dist_eq_norm]
      have hd : ‖ZM - (A.u0 μ * r, A.k_loc μ)‖ ≤ ctx.r_b := by simpa [dist_eq_norm] using hZM
      have hsp : (r, ZM.1, ZM.2) - (r, A.u0 μ * r, A.k_loc μ) = (0, ZM.1 - A.u0 μ * r, ZM.2 - A.k_loc μ) := by
        ext <;> simp
      rw [hsp]; exact max_le (by simp; exact ctx.hr_b.le) hd)
  have hline_eq : ctx.φ_W (sgn * (N : ℝ) * h) (limParamOf A μ) (r, A.u0 μ * r, A.k_loc μ) = W_lim := by
    rw [ctx.hφ_line_μ μ hμ r (ctx.mem_R_seg hr) _ (Ioo_subset_Icc_self (ctx.hT_sub ht_lim))]
    dsimp only [W_lim]; congr 1 <;> ring
  rw [hline_eq] at hmv
  have hdY : ‖(r, ZM.1, ZM.2) - (r, A.u0 μ * r, A.k_loc μ)‖ ≤ ctx.r_b := by
    have hd : ‖ZM - (A.u0 μ * r, A.k_loc μ)‖ ≤ ctx.r_b := by simpa [dist_eq_norm] using hZM
    have hsp : (r, ZM.1, ZM.2) - (r, A.u0 μ * r, A.k_loc μ) = (0, ZM.1 - A.u0 μ * r, ZM.2 - A.k_loc μ) := by
      ext <;> simp
    rw [hsp]; exact max_le (by simp; exact ctx.hr_b.le) hd
  have h2 : ‖ctx.φ_W (sgn * (N : ℝ) * h) (limParamOf A μ) (r, ZM.1, ZM.2) - W_lim‖ ≤ ctx.M_dW * ctx.r_b :=
    hmv.trans (mul_le_mul_of_nonneg_left hdY ctx.hM_dW.le)
  have hW_eq : W = (if pos then ctx.Φ_fwd μ h else ctx.Φ_inv μ h)^[N] (r, ZM.1, ZM.2) := by
    cases pos <;> rfl
  rw [hW_eq]
  calc _ ≤ ‖(if pos then ctx.Φ_fwd μ h else ctx.Φ_inv μ h)^[N] (r, ZM.1, ZM.2) -
          ctx.φ_W (sgn * (N : ℝ) * h) (limParamOf A μ) (r, ZM.1, ZM.2)‖ +
          ‖ctx.φ_W (sgn * (N : ℝ) * h) (limParamOf A μ) (r, ZM.1, ZM.2) - W_lim‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ctx.E_c0_const * h + ctx.M_dW * ctx.r_b := add_le_add h1 h2
    _ = ctx.M_dW * ctx.r_b + ctx.E_c0_const * h := by ring

private lemma end_side (ctx : CentralCtx A I G R₀) : ∀ (pos : Bool) (μ : Λ), μ ∈ ball μ₀ ctx.δ_c →
    ∀ h ∈ Ioo 0 ctx.h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b,
    let sgn := sideSgn pos
    let ξ := if pos then G.ξ_R else G.ξ_L
    let W := (if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) (r, ZM.1, ZM.2)
    ctx.T_cut + 1 ≤ sgn * W.1 ∧ sgn * h * W.1 ≤ G.d₀ / 2 ∧
    1 / (ξ * W.1 ^ 2) ∈ Icc ctx.c_E (1 / 2) ∧ |W.2.1 / W.1 - A.u0 μ| ≤ G.r_u / 4 := by
  intro pos μ hμ h hh r hr ZM hZM sgn ξ W
  have hb := ctx.hμ_bds μ hμ
  have hN := ctx.N_bds μ hμ h hh
  have hξ_p : 0 < ξ := by cases pos <;> [exact G.hξ_L; exact G.hξ_R]
  have hsgn : |sgn| = 1 := by cases pos <;> simp [sgn, sideSgn]
  have hnear := ctx.flow_near_line pos μ hμ h hh r hr ZM hZM
  have hbox := ((ctx.flow_approx_side pos μ hμ h hh r hr ZM hZM).1 (ctx.N_step μ h) le_rfl)
  have herr_half : ctx.M_dW * ctx.r_b + ctx.E_c0_const * h ≤ 1 / 2 := by
    linarith only [ctx.hrb_1, ctx.hh_E0_1 h hh]
  have hlin_x : ctx.T_cut + 2 ≤ sgn * (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h) := by
    have hsgn_sq : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
    have heq : sgn * (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h) =
        sgn * r + A.k_loc μ * ((ctx.N_step μ h : ℝ) * h) := by
      calc _ = sgn * r + sgn ^ 2 * (A.k_loc μ * ((ctx.N_step μ h : ℝ) * h)) := by ring
        _ = _ := by rw [hsgn_sq, one_mul]
    rw [heq]
    have hsr : -(R₀ + 2) ≤ sgn * r := by
      have := abs_le.mp (show |r| ≤ R₀ + 2 from abs_le.mpr ⟨by linarith only [hr.1], by linarith only [hr.2]⟩)
      cases pos <;> simp [sgn, sideSgn] <;> linarith only [this.1, this.2]
    have hT_id : ctx.T_match + 1 - (R₀ + 2) = ctx.T_cut + 2 := by rw [ctx.hT_cut_def]; ring
    linarith only [hsr, hN.2.1, hT_id]
  have hdx : |sgn * W.1 - sgn * (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h)| ≤ 1 / 2 := by
    rw [← mul_sub, abs_mul, hsgn, one_mul]
    exact (norm_fst_le _).trans (hnear.trans herr_half)
  have hW1_ge : ctx.T_cut + 1 ≤ sgn * W.1 := by linarith only [(abs_le.mp hdx).1, hlin_x]
  have hW1_abs : |W.1| ≤ ctx.R_big := by cases pos <;> exact hbox.2.1
  have hd_le : sgn * h * W.1 ≤ G.d₀ / 2 := by
    have h1 : sgn * h * W.1 = h * (sgn * W.1) := by ring
    rw [h1]
    have h2 : sgn * W.1 ≤ ctx.R_big := (le_abs_self _).trans (by rw [abs_mul, hsgn, one_mul]; exact hW1_abs)
    calc h * (sgn * W.1) ≤ h * ctx.R_big := mul_le_mul_of_nonneg_left h2 hh.1.le
      _ ≤ h * ctx.R_big * ctx.K_exp := le_mul_of_one_le_right (mul_nonneg hh.1.le ctx.hR_big.le) ctx.hK_exp_one
      _ ≤ G.d₀ / 2 := ctx.hh_step_d h hh
  have hE_hi : 1 / (ξ * W.1 ^ 2) ≤ 1 / 2 := by
    have hW1_sq : ctx.T_cut ^ 2 ≤ W.1 ^ 2 := by
      have ha : ctx.T_cut ≤ |W.1| := by
        have := (by linarith only [hW1_ge] : ctx.T_cut ≤ sgn * W.1).trans (le_abs_self _)
        rwa [abs_mul, hsgn, one_mul] at this
      have := pow_le_pow_left₀ (by linarith only [ctx.hT_cut_pos]) ha 2; rwa [sq_abs] at this
    have hTlo_sq : (ctx.T_match - R₀ - 4) ^ 2 ≤ ctx.T_cut ^ 2 :=
      pow_le_pow_left₀ (by rw [ctx.hT_lo_eq]; exact ctx.hT_lo_pos.le) (by rw [ctx.hT_cut_eq, ← ctx.hT_lo_eq]; linarith) 2
    have hξT : 4 ≤ ξ * (ctx.T_match - R₀ - 4) ^ 2 := by
      have hp := ctx.hT_lo_param hb.1.1 hb.1.2 hb.2.2.1 hb.2.2.2.2.1.1
      cases pos <;> [exact hp.2.2.2.2.1; exact hp.2.2.2.2.2]
    have h4 : 2 ≤ ξ * W.1 ^ 2 := by nlinarith only [hξT, hTlo_sq, hW1_sq, hξ_p]
    rw [div_le_div_iff₀ (by linarith only [h4]) (by norm_num : (0 : ℝ) < 2)]
    linarith only [h4]
  have hE_lo : ctx.c_E ≤ 1 / (ξ * W.1 ^ 2) := by
    have hW1_p : 0 < W.1 ^ 2 := by
      have : 1 ≤ |W.1| := (by linarith only [ctx.hT_cut_pos, hW1_ge] : 1 ≤ sgn * W.1).trans
        (by rw [← one_mul |W.1|, ← hsgn, ← abs_mul]; exact le_abs_self _)
      nlinarith only [this, sq_abs W.1]
    have hden_le : ξ * W.1 ^ 2 ≤ max G.ξ_L G.ξ_R * (ctx.R_big + 1) ^ 2 + 1 := by
      have hξ_le : ξ ≤ max G.ξ_L G.ξ_R := by cases pos <;> [exact le_max_left _ _; exact le_max_right _ _]
      have hsq : W.1 ^ 2 ≤ (ctx.R_big + 1) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hW1_abs]) 2
      have := mul_le_mul hξ_le hsq (sq_nonneg _) (le_trans G.hξ_L.le (le_max_left _ _))
      linarith only [this]
    exact ctx.hc_E_lo.trans (div_le_div_of_nonneg_left zero_le_one (mul_pos hξ_p hW1_p) hden_le)
  have hu_bd : |W.2.1 / W.1 - A.u0 μ| ≤ G.r_u / 4 := by
    have hW1_abs_ge : ctx.T_cut + 1 ≤ |W.1| := by
      have := hW1_ge.trans (le_abs_self _); rwa [abs_mul, hsgn, one_mul] at this
    have hW1_pos : 0 < |W.1| := by linarith only [ctx.hT_cut_pos, hW1_abs_ge]
    have hu_a : |A.u0 μ| ≤ ctx.u_abs_hi := by
      have h1 := abs_sub_abs_le_abs_sub (A.u0 μ) ctx.u₀
      have h2 := hb.2.2.2.2.2.2.1.trans (min_le_left _ _)
      rw [ctx.hu_abs_hi_eq]; linarith only [h1, h2, G.hr_u]
    have he1 : |W.1 - (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h)| ≤ ctx.M_dW * ctx.r_b + ctx.E_c0_const * h :=
      (norm_fst_le _).trans hnear
    have he2 : |W.2.1 - A.u0 μ * (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h)| ≤ ctx.M_dW * ctx.r_b + ctx.E_c0_const * h :=
      ((norm_fst_le _).trans (norm_snd_le _)).trans hnear
    have hnum : |W.2.1 - A.u0 μ * W.1| ≤ (ctx.u_abs_hi + 2) * (ctx.M_dW * ctx.r_b + ctx.E_c0_const * h) := by
      have hsp : W.2.1 - A.u0 μ * W.1 =
          (W.2.1 - A.u0 μ * (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h)) -
          A.u0 μ * (W.1 - (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h)) := by ring
      rw [hsp]
      have hmul : |A.u0 μ| * |W.1 - (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h)| ≤
          ctx.u_abs_hi * (ctx.M_dW * ctx.r_b + ctx.E_c0_const * h) :=
        mul_le_mul hu_a he1 (abs_nonneg _) ctx.hu_abs_hi_nn
      have hnn : 0 ≤ ctx.M_dW * ctx.r_b + ctx.E_c0_const * h :=
        add_nonneg (mul_nonneg ctx.hM_dW.le ctx.hr_b.le) (mul_nonneg ctx.hE_c0_pos.le hh.1.le)
      calc |(W.2.1 - A.u0 μ * (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h)) -
            A.u0 μ * (W.1 - (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h))|
          ≤ |W.2.1 - A.u0 μ * (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h)| +
            |A.u0 μ * (W.1 - (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h))| := abs_sub _ _
        _ = |W.2.1 - A.u0 μ * (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h)| +
            |A.u0 μ| * |W.1 - (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h)| := by rw [abs_mul]
        _ ≤ (ctx.M_dW * ctx.r_b + ctx.E_c0_const * h) +
            ctx.u_abs_hi * (ctx.M_dW * ctx.r_b + ctx.E_c0_const * h) := add_le_add he2 hmul
        _ ≤ (ctx.u_abs_hi + 2) * (ctx.M_dW * ctx.r_b + ctx.E_c0_const * h) := by linarith only [hnn]
    have herr_u : ctx.M_dW * ctx.r_b + ctx.E_c0_const * h ≤ G.r_u * (ctx.T_cut + 1) / (8 * (ctx.u_abs_hi + 2)) := by
      have hadd := add_le_add ctx.hrb_u (ctx.hh_E0_u h hh)
      have heq : G.r_u * (ctx.T_cut + 1) / (16 * (ctx.u_abs_hi + 2)) +
          G.r_u * (ctx.T_cut + 1) / (16 * (ctx.u_abs_hi + 2)) =
          G.r_u * (ctx.T_cut + 1) / (8 * (ctx.u_abs_hi + 2)) := by
        have hne : ctx.u_abs_hi + 2 ≠ 0 := by linarith only [ctx.hu_abs_hi_nn]
        field_simp [hne]; ring
      linarith only [hadd, heq]
    have hW1_ne : W.1 ≠ 0 := abs_pos.mp hW1_pos
    have heq_d : W.2.1 / W.1 - A.u0 μ = (W.2.1 - A.u0 μ * W.1) / W.1 := by field_simp [hW1_ne]
    rw [heq_d, abs_div]
    have hu2_pos : 0 < ctx.u_abs_hi + 2 := by linarith only [ctx.hu_abs_hi_nn]
    have herr_nn : 0 ≤ ctx.M_dW * ctx.r_b + ctx.E_c0_const * h :=
      add_nonneg (mul_nonneg ctx.hM_dW.le ctx.hr_b.le) (mul_nonneg ctx.hE_c0_pos.le hh.1.le)
    calc |W.2.1 - A.u0 μ * W.1| / |W.1|
        ≤ ((ctx.u_abs_hi + 2) * (ctx.M_dW * ctx.r_b + ctx.E_c0_const * h)) / (ctx.T_cut + 1) :=
          div_le_div₀ (mul_nonneg hu2_pos.le herr_nn) hnum (by linarith only [ctx.hT_cut_pos]) hW1_abs_ge
      _ ≤ ((ctx.u_abs_hi + 2) * (G.r_u * (ctx.T_cut + 1) / (8 * (ctx.u_abs_hi + 2)))) / (ctx.T_cut + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left herr_u hu2_pos.le)
            (by linarith only [ctx.hT_cut_pos])
      _ = G.r_u / 8 := by
          have h1 : ctx.T_cut + 1 ≠ 0 := by linarith only [ctx.hT_cut_pos]
          field_simp [h1, hu2_pos.ne']
      _ ≤ G.r_u / 4 := by linarith only [G.hr_u]
  exact ⟨hW1_ge, hd_le, ⟨hE_lo, hE_hi⟩, hu_bd⟩

private lemma F_cd (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b,
    ContDiffAt ℝ 1 (fun Y : Three => (ctx.F_L μ h Y, ctx.F_R μ h Y)) (r, ZM.1, ZM.2) := by
  intro μ hμ h hh r hr ZM hZM
  have hμ_a := ball_subset_ball ctx.hδ_a hμ
  have hμ_g := ball_subset_ball ctx.hδ_g hμ
  have hμ_H := ball_subset_ball ctx.hδ_H hμ
  have hh_in : h ∈ Ioo (-ctx.S.h_H) ctx.S.h_H := ⟨by linarith only [hh.1, ctx.S.hh_H], by linarith only [ctx.hh_le_S h hh, ctx.S.hh_H]⟩
  have hopen : IsOpen (ball μ₀ ctx.S.δ_H ×ˢ ((univ : Set Three) ×ˢ Ioo (-ctx.S.h_H) ctx.S.h_H)) :=
    isOpen_ball.prod (isOpen_univ.prod isOpen_Ioo)
  have hΦf_cd : ∀ Y : Three, ContDiffAt ℝ 1 (ctx.Φ_fwd μ h) Y := fun Y =>
    contDiffAt_id.add ((contDiffAt_const (c := h)).smul
      (((ctx.S.fwd_cd.contDiffAt (hopen.mem_nhds ⟨hμ_H, trivial, hh_in⟩)).of_le (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ (4 : ℕ))).comp Y
        ((contDiffAt_const (c := μ)).prodMk (contDiffAt_id.prodMk (contDiffAt_const (c := h))))))
  have hΦi_cd : ∀ Y : Three, ContDiffAt ℝ 1 (ctx.Φ_inv μ h) Y := fun Y =>
    contDiffAt_id.sub ((contDiffAt_const (c := h)).smul
      (((ctx.S.inv_cd.contDiffAt (hopen.mem_nhds ⟨hμ_H, trivial, hh_in⟩)).of_le (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ (4 : ℕ))).comp Y
        ((contDiffAt_const (c := μ)).prodMk (contDiffAt_id.prodMk (contDiffAt_const (c := h))))))
  have hΨL_cd : ContDiffAt ℝ 1 (ctx.Ψ_L μ h) (r, ZM.1, ZM.2) :=
    contDiffAt_iterate (U := univ) (fun Y _ => hΦi_cd Y) (fun _ _ => trivial)
  have hΨR_cd : ContDiffAt ℝ 1 (ctx.Ψ_R μ h) (r, ZM.1, ZM.2) :=
    contDiffAt_iterate (U := univ) (fun Y _ => hΦf_cd Y) (fun _ _ => trivial)
  have hEL := ctx.end_side false μ hμ h hh r hr ZM hZM
  have hER := ctx.end_side true μ hμ h hh r hr ZM hZM
  have hmL_cd := mExact_contDiffAt A I G false hμ_a hμ_g hh.1 (by linarith only [hEL.1, ctx.hT_cut_pos])
  have hmR_cd := mExact_contDiffAt A I G true hμ_a hμ_g hh.1 (by linarith only [hER.1, ctx.hT_cut_pos])
  exact (hΨL_cd.snd.snd.sub (hmL_cd.comp _ hΨL_cd)).prodMk (hΨR_cd.snd.snd.sub (hmR_cd.comp _ hΨR_cd))

private lemma differentiableAt_mLim {a_c e_c ξ : ℝ} {θbar : Plane → ℝ} {Q : Three}
    (hξ : 0 < ξ) (hQ : Q.1 ≠ 0) (hθ_cd : ContDiff ℝ 2 θbar) :
    DifferentiableAt ℝ (fun P : Three => mLim a_c e_c ξ θbar P.1 P.2.1) Q := by
  have hfst : DifferentiableAt ℝ (fun P : Three => P.1) Q := differentiableAt_fst
  have hsnd1 : DifferentiableAt ℝ (fun P : Three => P.2.1) Q := differentiableAt_snd.fst
  have hinv1 : DifferentiableAt ℝ (fun P : Three => P.1⁻¹) Q :=
    ((hasDerivAt_inv hQ).comp_hasFDerivAt Q hfst.hasFDerivAt).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun P : Three => P.2.1 / P.1) Q :=
    (hsnd1.mul hinv1).congr_of_eventuallyEq (Eventually.of_forall fun P => by simp [div_eq_mul_inv])
  have hden_ne : ξ * Q.1 ^ 2 ≠ 0 := mul_ne_zero hξ.ne' (pow_ne_zero 2 hQ)
  have hden_d : DifferentiableAt ℝ (fun P : Three => ξ * P.1 ^ 2) Q :=
    (hfst.pow 2).const_mul ξ
  have hd2 : DifferentiableAt ℝ (fun P : Three => (1 : ℝ) / (ξ * P.1 ^ 2)) Q :=
    (((hasDerivAt_inv hden_ne).comp_hasFDerivAt Q hden_d.hasFDerivAt).differentiableAt).congr_of_eventuallyEq
      (Eventually.of_forall fun P => by simp [one_div])
  exact ((differentiableAt_const (c := a_c)).sub (hd1.const_mul e_c)).add
    ((hθ_cd.differentiable (by norm_num) _).comp Q (hd2.prodMk hd1))

private lemma mLim_diff_le (ctx : CentralCtx A I G R₀) : ∀ (pos : Bool) (μ : Λ), μ ∈ ball μ₀ ctx.δ_c →
    ∀ Q₁ Q₂ : Three,
    let sgn := sideSgn pos
    let ξ := if pos then G.ξ_R else G.ξ_L
    let θb := if pos then G.θbar_R μ else G.θbar_L μ
    1 ≤ sgn * Q₁.1 → 1 ≤ sgn * Q₂.1 →
    |Q₁.2.1 / Q₁.1| ≤ ctx.u_abs_hi → |Q₂.2.1 / Q₂.1| ≤ ctx.u_abs_hi →
    |mLim (A.aCoef μ) (e (A.a μ)) ξ θb Q₁.1 Q₁.2.1 -
     mLim (A.aCoef μ) (e (A.a μ)) ξ θb Q₂.1 Q₂.2.1| ≤ ctx.M_m * ‖Q₁ - Q₂‖ := by
  intro pos μ hμ Q₁ Q₂ sgn ξ θb h1 h2 hu1 hu2
  have hb := ctx.hμ_bds μ hμ
  have hμ_g := ball_subset_ball ctx.hδ_g hμ
  have hsgn : |sgn| = 1 := by cases pos <;> simp [sgn, sideSgn]
  have hξ_p : 0 < ξ := by cases pos <;> [exact G.hξ_L; exact G.hξ_R]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      1 ≤ sgn * ((1 - t) • Q₂ + t • Q₁).1 ∧
      |((1 - t) • Q₂ + t • Q₁).2.1 / ((1 - t) • Q₂ + t • Q₁).1| ≤ ctx.u_abs_hi := fun t ht => by
    have h1t : 0 ≤ 1 - t := by linarith only [ht.2]
    have hQ1 : 1 ≤ sgn * ((1 - t) • Q₂ + t • Q₁).1 := by
      change 1 ≤ sgn * ((1 - t) * Q₂.1 + t * Q₁.1)
      have : sgn * ((1 - t) * Q₂.1 + t * Q₁.1) = (1 - t) * (sgn * Q₂.1) + t * (sgn * Q₁.1) := by ring
      rw [this]; nlinarith only [h1t, ht.1, h1, h2]
    have hss : 0 < sgn * ((1 - t) * Q₂.1 + t * Q₁.1) := by
      change 1 ≤ sgn * ((1 - t) * Q₂.1 + t * Q₁.1) at hQ1; linarith only [hQ1]
    have h2_ne : Q₂.1 ≠ 0 := fun h0 => by
      have : sgn * Q₂.1 = 0 := by rw [h0, mul_zero]
      linarith only [this, h2]
    have h1_ne : Q₁.1 ≠ 0 := fun h0 => by
      have : sgn * Q₁.1 = 0 := by rw [h0, mul_zero]
      linarith only [this, h1]
    have hb2 : |sgn * Q₂.2.1| ≤ ctx.u_abs_hi * (sgn * Q₂.1) := by
      have h0 : |Q₂.2.1| / |Q₂.1| ≤ ctx.u_abs_hi := by rw [← abs_div]; exact hu2
      have h := (div_le_iff₀ (abs_pos.mpr h2_ne)).mp h0
      rw [abs_mul, hsgn, one_mul]
      have ha : |Q₂.1| = sgn * Q₂.1 := by rw [← abs_of_pos (by linarith only [h2] : 0 < sgn * Q₂.1), abs_mul, hsgn, one_mul]
      rwa [ha] at h
    have hb1 : |sgn * Q₁.2.1| ≤ ctx.u_abs_hi * (sgn * Q₁.1) := by
      have h0 : |Q₁.2.1| / |Q₁.1| ≤ ctx.u_abs_hi := by rw [← abs_div]; exact hu1
      have h := (div_le_iff₀ (abs_pos.mpr h1_ne)).mp h0
      rw [abs_mul, hsgn, one_mul]
      have ha : |Q₁.1| = sgn * Q₁.1 := by rw [← abs_of_pos (by linarith only [h1] : 0 < sgn * Q₁.1), abs_mul, hsgn, one_mul]
      rwa [ha] at h
    have heq_a : |((1 - t) * Q₂.2.1 + t * Q₁.2.1) / ((1 - t) * Q₂.1 + t * Q₁.1)| =
        |sgn * ((1 - t) * Q₂.2.1 + t * Q₁.2.1)| / (sgn * ((1 - t) * Q₂.1 + t * Q₁.1)) := by
      rw [abs_div, abs_mul, hsgn, one_mul, ← abs_of_pos hss, abs_mul, hsgn, one_mul]
    refine ⟨hQ1, ?_⟩
    change |((1 - t) * Q₂.2.1 + t * Q₁.2.1) / ((1 - t) * Q₂.1 + t * Q₁.1)| ≤ ctx.u_abs_hi
    rw [heq_a, div_le_iff₀ hss]
    calc |sgn * ((1 - t) * Q₂.2.1 + t * Q₁.2.1)|
        = |(1 - t) * (sgn * Q₂.2.1) + t * (sgn * Q₁.2.1)| := by congr 1; ring
      _ ≤ (1 - t) * |sgn * Q₂.2.1| + t * |sgn * Q₁.2.1| := by
          have ht1 := abs_add_le ((1 - t) * (sgn * Q₂.2.1)) (t * (sgn * Q₁.2.1))
          rwa [abs_mul (1 - t), abs_of_nonneg h1t, abs_mul t, abs_of_nonneg ht.1] at ht1
      _ ≤ (1 - t) * (ctx.u_abs_hi * (sgn * Q₂.1)) + t * (ctx.u_abs_hi * (sgn * Q₁.1)) :=
          add_le_add (mul_le_mul_of_nonneg_left hb2 h1t) (mul_le_mul_of_nonneg_left hb1 ht.1)
      _ = ctx.u_abs_hi * (sgn * ((1 - t) * Q₂.1 + t * Q₁.1)) := by ring
  have hθ_cd : ContDiff ℝ 2 θb := by
    cases pos
    · dsimp [θb]; rw [G.θbar_L_eq μ, G.hξ_L_eq]; exact (G.E_L.θbar_cdb μ (ball_subset_ball G.hδ_L hμ_g)).contDiff.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ))
    · dsimp [θb]; rw [G.θbar_R_eq μ, G.hξ_R_eq]; exact (G.E_R.θbar_cdb μ (ball_subset_ball G.hδ_R hμ_g)).contDiff.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ))
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => mLim (A.aCoef μ) (e (A.a μ)) ξ θb
      ((1 - t) • Q₂ + t • Q₁).1 ((1 - t) • Q₂ + t • Q₁).2.1)
    (f' := fun t : ℝ => fderiv ℝ (fun Q : Three => mLim (A.aCoef μ) (e (A.a μ)) ξ θb Q.1 Q.2.1)
      ((1 - t) • Q₂ + t • Q₁) (Q₁ - Q₂))
    (fun t ht => by
      let Q := (1 - t) • Q₂ + t • Q₁
      have hQ := hseg t ht
      have hQ_ne : Q.1 ≠ 0 := fun h0 => by
        have : sgn * Q.1 = 0 := by rw [h0, mul_zero]
        linarith only [this, hQ.1]
      have hm_d : DifferentiableAt ℝ (fun P : Three => mLim (A.aCoef μ) (e (A.a μ)) ξ θb P.1 P.2.1) Q :=
        differentiableAt_mLim hξ_p hQ_ne hθ_cd
      have hs : HasDerivAt (fun s : ℝ => (1 - s) • Q₂ + s • Q₁) (Q₁ - Q₂) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const Q₂ |>.add
          ((hasDerivAt_id' t).smul_const Q₁)).congr_deriv (by simp [sub_eq_add_neg, add_comm])
      exact (hm_d.hasFDerivAt.comp_hasDerivAt t hs).hasDerivWithinAt)
    (fun t ht => by
      have hQ := hseg t ht
      have h := side_mLim_fderiv_lip_unif A I G pos hμ_g hb.2.2.2.2.1.2 ctx.hu_abs_hi_nn
        ((1 - t) • Q₂ + t • Q₁) ((1 - t) • Q₂ + t • Q₁) hQ.1 hQ.1 hQ.2 hQ.2
      have hMn : ‖fderiv ℝ (fun Q : Three => mLim (A.aCoef μ) (e (A.a μ)) ξ θb Q.1 Q.2.1)
          ((1 - t) • Q₂ + t • Q₁)‖ ≤ ctx.M_m := by
        cases pos <;> [exact h.1.trans ctx.hM_m_L; exact h.1.trans ctx.hM_m_R]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hMn (norm_nonneg _)))
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [Real.norm_eq_abs] using hmv

private lemma F_line_bd (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ‖(ctx.F_L μ h (r, A.u0 μ * r, A.k_loc μ), ctx.F_R μ h (r, A.u0 μ * r, A.k_loc μ))‖ ≤ ctx.C_f0 * h := by
  intro μ hμ h hh r hr
  have hb := ctx.hμ_bds μ hμ
  have hμ_a := ball_subset_ball ctx.hδ_a hμ
  have hμ_g := ball_subset_ball ctx.hδ_g hμ
  have hN := ctx.N_bds μ hμ h hh
  have hside : ∀ pos : Bool,
      |(if pos then ctx.F_R μ h else ctx.F_L μ h) (r, A.u0 μ * r, A.k_loc μ)| ≤ ctx.C_f0 * h := by
    intro pos
    let sgn := sideSgn pos
    let ξ := if pos then G.ξ_R else G.ξ_L
    let θb := if pos then G.θbar_R μ else G.θbar_L μ
    let ϑ := if pos then G.ϑ_R μ else G.ϑ_L μ
    let W := (if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) (r, A.u0 μ * r, A.k_loc μ)
    let W_lim := (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h,
      A.u0 μ * (r + sgn * A.k_loc μ * (ctx.N_step μ h : ℝ) * h), A.k_loc μ)
    have hsgn : |sgn| = 1 := by cases pos <;> simp [sgn, sideSgn]
    have hξ_p : 0 < ξ := by cases pos <;> [exact G.hξ_L; exact G.hξ_R]
    have hmem0 : (A.u0 μ * r, A.k_loc μ) ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b :=
      mem_closedBall_self ctx.hr_b.le
    have hend := ctx.end_side pos μ hμ h hh r hr _ hmem0
    have hbox := ((ctx.flow_approx_side pos μ hμ h hh r hr _ hmem0).1 (ctx.N_step μ h) le_rfl)
    have ht_lim : sgn * (ctx.N_step μ h : ℝ) * h ∈ Icc (-ctx.T_lim) ctx.T_lim := by
      have habs : |sgn * (ctx.N_step μ h : ℝ) * h| ≤ (ctx.N_step μ h : ℝ) * h := by
        cases pos <;> simp [sgn, sideSgn, abs_of_pos hh.1]
      exact ⟨by linarith only [(abs_le.mp habs).1, hN.2.2.2.2.2.2.trans ctx.hT_max_le_lim], (abs_le.mp habs).2.trans (hN.2.2.2.2.2.2.trans ctx.hT_max_le_lim)⟩
    have hline_eq : ctx.φ_W (sgn * (ctx.N_step μ h : ℝ) * h) (limParamOf A μ) (r, A.u0 μ * r, A.k_loc μ) = W_lim := by
      rw [ctx.hφ_line_μ μ hμ r (ctx.mem_R_seg hr) _ (Ioo_subset_Icc_self (ctx.hT_sub ht_lim))]; dsimp only [W_lim]; congr 1 <;> ring
    have hW_err : ‖W - W_lim‖ ≤ ctx.E_c0_const * h := by
      have h1 := hbox.1; rw [hline_eq] at h1; cases pos <;> exact h1
    have hW_lin_x : 1 ≤ sgn * W_lim.1 := by
      have hdx : |sgn * W.1 - sgn * W_lim.1| ≤ 1 / 2 := by
        rw [← mul_sub, abs_mul, hsgn, one_mul]
        exact (norm_fst_le _).trans (hW_err.trans ((ctx.hh_E0_1 h hh).trans (by norm_num)))
      linarith only [(abs_le.mp hdx).2, hend.1, ctx.hT_cut_pos]
    have hu_a : |A.u0 μ| ≤ ctx.u_abs_hi - G.r_u := by
      have := abs_sub_abs_le_abs_sub (A.u0 μ) ctx.u₀
      have := hb.2.2.2.2.2.2.1.trans (min_le_left _ _)
      rw [ctx.hu_abs_hi_eq]; linarith
    have hu_W : |W.2.1 / W.1| ≤ ctx.u_abs_hi := by
      have := abs_sub_abs_le_abs_sub (W.2.1 / W.1) (A.u0 μ)
      linarith only [this, hu_a, hend.2.2.2, G.hr_u]
    have hu_lin : |W_lim.2.1 / W_lim.1| ≤ ctx.u_abs_hi := by
      have hne : W_lim.1 ≠ 0 := fun h0 => by
        have : sgn * W_lim.1 = 0 := by rw [h0, mul_zero]
        linarith only [this, hW_lin_x]
      rw [show W_lim.2.1 / W_lim.1 = A.u0 μ by change (A.u0 μ * W_lim.1) / W_lim.1 = _; field_simp [hne]]
      linarith only [hu_a, G.hr_u]
    have hW_lin_m : mLim (A.aCoef μ) (e (A.a μ)) ξ θb W_lim.1 W_lim.2.1 = A.k_loc μ := by
      have hne : W_lim.1 ≠ 0 := fun h0 => by
        have : sgn * W_lim.1 = 0 := by rw [h0, mul_zero]
        linarith only [this, hW_lin_x]
      have hE_in : 1 / (ξ * W_lim.1 ^ 2) ∈ Icc (0 : ℝ) 1 := by
        have h1 : ctx.T_cut + 1 / 2 ≤ sgn * W_lim.1 := by
          have hdx : |sgn * W.1 - sgn * W_lim.1| ≤ 1 / 2 := by
            rw [← mul_sub, abs_mul, hsgn, one_mul]
            exact (norm_fst_le _).trans (hW_err.trans ((ctx.hh_E0_1 h hh).trans (by norm_num)))
          linarith only [(abs_le.mp hdx).2, hend.1]
        have hsq : (ctx.T_match - R₀ - 4) ^ 2 ≤ W_lim.1 ^ 2 := by
          have ha : ctx.T_match - R₀ - 4 ≤ |W_lim.1| := by
            have := (by rw [ctx.hT_cut_def] at h1; linarith only [h1, ctx.hT_lo_eq] : ctx.T_match - R₀ - 4 ≤ sgn * W_lim.1).trans (le_abs_self _)
            rwa [abs_mul, hsgn, one_mul] at this
          have := pow_le_pow_left₀ (by rw [ctx.hT_lo_eq]; exact ctx.hT_lo_pos.le) ha 2; rwa [sq_abs] at this
        have hξT : 4 ≤ ξ * (ctx.T_match - R₀ - 4) ^ 2 := by
          have hp := ctx.hT_lo_param hb.1.1 hb.1.2 hb.2.2.1 hb.2.2.2.2.1.1
          cases pos <;> [exact hp.2.2.2.2.1; exact hp.2.2.2.2.2]
        have h4 : 1 ≤ ξ * W_lim.1 ^ 2 := by nlinarith only [hξT, hsq, hξ_p]
        exact ⟨by positivity, by rw [div_le_one (by linarith only [h4])]; exact h4⟩
      have hθ0 : θb (1 / (ξ * W_lim.1 ^ 2), A.u0 μ) = 0 := by
        cases pos
        · rw [show θb = G.θbar_L μ from rfl, G.θbar_L_eq μ, show ξ = G.ξ_L from rfl, G.hξ_L_eq]
          have hE_in' : 1 / (G.E_L.ξ₀ * W_lim.1 ^ 2) ∈ Icc (0 : ℝ) 1 := by rwa [← G.hξ_L_eq]
          exact G.E_L.θbar_u0 μ (ball_subset_ball G.hδ_L hμ_g) _ hE_in'
        · rw [show θb = G.θbar_R μ from rfl, G.θbar_R_eq μ, show ξ = G.ξ_R from rfl, G.hξ_R_eq]
          have hE_in' : 1 / (G.E_R.ξ₀ * W_lim.1 ^ 2) ∈ Icc (0 : ℝ) 1 := by rwa [← G.hξ_R_eq]
          exact G.E_R.θbar_u0 μ (ball_subset_ball G.hδ_R hμ_g) _ hE_in'
      dsimp only [mLim]
      rw [show W_lim.2.1 / W_lim.1 = A.u0 μ by change (A.u0 μ * W_lim.1) / W_lim.1 = _; field_simp [hne],
        hθ0, add_zero, ← A.m0_eq_aCoef_sub hμ_a, A.m0_u0]
    have hm_diff_ex : |A.m0 μ (W.2.1 / W.1) + ϑ (yCoord sgn h ξ W) -
        mLim (A.aCoef μ) (e (A.a μ)) ξ θb W.1 W.2.1| ≤ G.K_sup * ctx.R_big * h := by
      have hW1_abs : |W.1| ≤ ctx.R_big := by cases pos <;> exact hbox.2.1
      have hW1_ge1 : 1 ≤ sgn * W.1 := by linarith only [hend.1, ctx.hT_cut_pos]
      have hd_le_Rb : sgn * h * W.1 ≤ ctx.R_big * h := by
        have : sgn * W.1 ≤ ctx.R_big := (le_abs_self _).trans (by rw [abs_mul, hsgn, one_mul]; exact hW1_abs)
        calc sgn * h * W.1 = (sgn * W.1) * h := by ring
          _ ≤ ctx.R_big * h := mul_le_mul_of_nonneg_right this hh.1.le
      have hpos_d : 0 < sgn * h * W.1 := by
        rw [show sgn * h * W.1 = h * (sgn * W.1) by ring]; exact mul_pos hh.1 (by linarith only [hW1_ge1])
      have hy_log : (yCoord sgn h ξ W).1 ≤ Real.log G.d₀ :=
        Real.log_le_log hpos_d (hend.2.1.trans (by linarith only [G.hd₀]))
      have hE_oc : (yCoord sgn h ξ W).2.1 ∈ Ioc (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le ctx.hc_E hend.2.2.1.1, hend.2.2.1.2.trans (by norm_num)⟩
      have hsup_bd : |ϑ (yCoord sgn h ξ W) - θb ((yCoord sgn h ξ W).2.1, (yCoord sgn h ξ W).2.2)| ≤
          G.K_sup * (sgn * h * W.1) := by
        have hexp : Real.exp (yCoord sgn h ξ W).1 = sgn * h * W.1 := Real.exp_log hpos_d
        cases pos
        · simpa only [ϑ, θb, Bool.false_eq_true, ↓reduceIte, hexp] using G.L_sup μ hμ_g _ hy_log hE_oc
        · simpa only [ϑ, θb, ↓reduceIte, hexp] using G.R_sup μ hμ_g _ hy_log hE_oc
      have heq_s : A.m0 μ (W.2.1 / W.1) + ϑ (yCoord sgn h ξ W) -
          mLim (A.aCoef μ) (e (A.a μ)) ξ θb W.1 W.2.1 =
          ϑ (yCoord sgn h ξ W) - θb ((yCoord sgn h ξ W).2.1, (yCoord sgn h ξ W).2.2) := by
        dsimp only [mLim, yCoord]; rw [A.m0_eq_aCoef_sub hμ_a]; ring
      rw [heq_s]
      exact hsup_bd.trans (mul_le_mul_of_nonneg_left hd_le_Rb G.hK_sup.le |>.trans_eq (by ring))
    have hm_diff_lim := (ctx.mLim_diff_le pos μ hμ W W_lim (by linarith only [hend.1, ctx.hT_cut_pos]) hW_lin_x hu_W hu_lin).trans
      (mul_le_mul_of_nonneg_left hW_err ctx.hM_m_pos.le)
    have hF_eq : (if pos then ctx.F_R μ h else ctx.F_L μ h) (r, A.u0 μ * r, A.k_loc μ) =
        (W.2.2 - W_lim.2.2) -
        (A.m0 μ (W.2.1 / W.1) + ϑ (yCoord sgn h ξ W) - mLim (A.aCoef μ) (e (A.a μ)) ξ θb W.1 W.2.1) -
        (mLim (A.aCoef μ) (e (A.a μ)) ξ θb W.1 W.2.1 - mLim (A.aCoef μ) (e (A.a μ)) ξ θb W_lim.1 W_lim.2.1) := by
      rw [hW_lin_m]
      cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, CentralCtx.F_L, CentralCtx.F_R,
        CentralCtx.mExact_L, CentralCtx.mExact_R, W, W_lim, sgn, ξ, ϑ, sideSgn] <;> ring
    rw [hF_eq]
    have hWM : |W.2.2 - W_lim.2.2| ≤ ctx.E_c0_const * h := ((norm_snd_le _).trans (norm_snd_le _)).trans hW_err
    calc |(W.2.2 - W_lim.2.2) -
          (A.m0 μ (W.2.1 / W.1) + ϑ (yCoord sgn h ξ W) - mLim (A.aCoef μ) (e (A.a μ)) ξ θb W.1 W.2.1) -
          (mLim (A.aCoef μ) (e (A.a μ)) ξ θb W.1 W.2.1 - mLim (A.aCoef μ) (e (A.a μ)) ξ θb W_lim.1 W_lim.2.1)|
        ≤ |(W.2.2 - W_lim.2.2) -
          (A.m0 μ (W.2.1 / W.1) + ϑ (yCoord sgn h ξ W) - mLim (A.aCoef μ) (e (A.a μ)) ξ θb W.1 W.2.1)| +
          |mLim (A.aCoef μ) (e (A.a μ)) ξ θb W.1 W.2.1 - mLim (A.aCoef μ) (e (A.a μ)) ξ θb W_lim.1 W_lim.2.1| := abs_sub _ _
      _ ≤ (|W.2.2 - W_lim.2.2| +
          |A.m0 μ (W.2.1 / W.1) + ϑ (yCoord sgn h ξ W) - mLim (A.aCoef μ) (e (A.a μ)) ξ θb W.1 W.2.1|) +
          |mLim (A.aCoef μ) (e (A.a μ)) ξ θb W.1 W.2.1 - mLim (A.aCoef μ) (e (A.a μ)) ξ θb W_lim.1 W_lim.2.1| :=
            add_le_add (abs_sub _ _) le_rfl
      _ ≤ ctx.E_c0_const * h + G.K_sup * ctx.R_big * h + ctx.M_m * (ctx.E_c0_const * h) :=
            add_le_add (add_le_add hWM hm_diff_ex) hm_diff_lim
      _ ≤ ctx.C_f0 * h := by rw [ctx.hC_f0_eq]; linarith only [hh.1]
  exact max_le (hside false) (hside true)

private lemma F_jac_close (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b,
    let τ := (ctx.N_step μ h : ℝ) * h
    let F_L0 : Plane → ℝ := fun p =>
      let W := ctx.φ_W (-τ) (limParamOf A μ) (r, p.1, p.2)
      W.2.2 - mLim (A.aCoef μ) (e (A.a μ)) G.ξ_L (G.θbar_L μ) W.1 W.2.1
    let F_R0 : Plane → ℝ := fun p =>
      let W := ctx.φ_W τ (limParamOf A μ) (r, p.1, p.2)
      W.2.2 - mLim (A.aCoef μ) (e (A.a μ)) G.ξ_R (G.θbar_R μ) W.1 W.2.1
    ‖fderiv ℝ (fun p : Plane => (ctx.F_L μ h (r, p.1, p.2), ctx.F_R μ h (r, p.1, p.2))) ZM -
     fderiv ℝ (fun p : Plane => (F_L0 p, F_R0 p)) (A.u0 μ * r, A.k_loc μ)‖ ≤ 1 / (2 * ctx.C_inv) := by
  intro μ hμ h hh r hr ZM hZM τ F_L0 F_R0
  have hb := ctx.hμ_bds μ hμ
  have hμ_a := ball_subset_ball ctx.hδ_a hμ
  have hμ_g := ball_subset_ball ctx.hδ_g hμ
  have hN := ctx.N_bds μ hμ h hh
  have hτ_le_lim : τ ≤ ctx.T_lim := hN.2.2.2.2.2.2.trans ctx.hT_max_le_lim
  have hside : ∀ pos : Bool,
      let sgn := sideSgn pos
      let ξ := if pos then G.ξ_R else G.ξ_L
      let θb := if pos then G.θbar_R μ else G.θbar_L μ
      let ϑ := if pos then G.ϑ_R μ else G.ϑ_L μ
      let f : Plane → ℝ := fun p => (if pos then ctx.F_R μ h else ctx.F_L μ h) (r, p.1, p.2)
      let f0 : Plane → ℝ := fun p =>
        let W := ctx.φ_W (sgn * τ) (limParamOf A μ) (r, p.1, p.2)
        W.2.2 - mLim (A.aCoef μ) (e (A.a μ)) ξ θb W.1 W.2.1
      ‖fderiv ℝ f ZM - fderiv ℝ f0 (A.u0 μ * r, A.k_loc μ)‖ ≤ 1 / (2 * ctx.C_inv) := by
    intro pos sgn ξ θb ϑ f f0
    have hsgn : |sgn| = 1 := by cases pos <;> simp [sgn, sideSgn]
    have hξ_p : 0 < ξ := by cases pos <;> [exact G.hξ_L; exact G.hξ_R]
    have ht_lim : sgn * τ ∈ Icc (-ctx.T_lim) ctx.T_lim := by
      have hτ_nn : 0 ≤ τ := mul_nonneg (Nat.cast_nonneg _) hh.1.le
      have habs : |sgn * τ| ≤ τ := by cases pos <;> simp [sgn, sideSgn, abs_of_nonneg hτ_nn]
      exact ⟨by linarith only [(abs_le.mp habs).1, hτ_le_lim], (abs_le.mp habs).2.trans hτ_le_lim⟩
    let ZM0 : Plane := (A.u0 μ * r, A.k_loc μ)
    let p3 : Three := (r, ZM.1, ZM.2)
    let p3_0 : Three := (r, ZM0.1, ZM0.2)
    have hp3_d : ‖p3 - p3_0‖ ≤ ctx.r_b := by
      have hd : ‖ZM - ZM0‖ ≤ ctx.r_b := by simpa [dist_eq_norm] using hZM
      have hsp : p3 - p3_0 = (0, ZM.1 - ZM0.1, ZM.2 - ZM0.2) := by ext <;> simp [p3, p3_0]
      rw [hsp]; exact max_le (by simp; exact ctx.hr_b.le) hd
    let ΦN : Three → Three := (if pos then ctx.Φ_fwd μ h else ctx.Φ_inv μ h)^[ctx.N_step μ h]
    let φt : Three → Three := ctx.φ_W (sgn * τ) (limParamOf A μ)
    let mEx : Three → ℝ := fun Q => A.m0 μ (Q.2.1 / Q.1) + ϑ (yCoord sgn h ξ Q)
    let mLm : Three → ℝ := fun Q => mLim (A.aCoef μ) (e (A.a μ)) ξ θb Q.1 Q.2.1
    have happrox := ctx.flow_approx_side pos μ hμ h hh r hr ZM hZM
    have hend := ctx.end_side pos μ hμ h hh r hr ZM hZM
    have hbox := happrox.1 (ctx.N_step μ h) le_rfl
    have hW_err : ‖ΦN p3 - φt p3‖ ≤ ctx.E_c0_const * h := by
      have h1 := hbox.1
      have heq_t : sgn * (ctx.N_step μ h : ℝ) * h = sgn * τ := by dsimp [τ]; ring
      rw [heq_t] at h1; exact h1
    have hΦN_d : DifferentiableAt ℝ ΦN p3 := happrox.2.1
    have hΦN_d_err : ‖fderiv ℝ ΦN p3 - fderiv ℝ φt p3‖ ≤ ctx.E_c1_const * h := by
      have h1 := happrox.2.2
      have heq_t : sgn * (ctx.N_step μ h : ℝ) * h = sgn * τ := by dsimp [τ]; ring
      rwa [heq_t] at h1
    have hφt_d : ∀ Z ∈ closedBall p3_0 ctx.r_b, DifferentiableAt ℝ φt Z := fun Z hZ => by
      have hZ_in : Z ∈ ball p3_0 (ctx.r_flow / 4) := closedBall_subset_ball (by linarith only [ctx.hrb_flow, ctx.hr_flow]) hZ
      obtain ⟨_, _, hpW, hZW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Z hZ_in
      exact ((ctx.hφ_cd _ (ctx.hT_sub ht_lim) r (ctx.mem_R_seg hr) _ hpW Z hZW).comp Z
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)
    have hφt_b1 : ∀ Z ∈ closedBall p3_0 ctx.r_b, ‖fderiv ℝ φt Z‖ ≤ ctx.M_dW := fun Z hZ => by
      have hZ_in : Z ∈ ball p3_0 (ctx.r_flow / 4) := closedBall_subset_ball (by linarith only [ctx.hrb_flow, ctx.hr_flow]) hZ
      obtain ⟨hp_cl, hZ_cl, _, _⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Z hZ_in
      exact (ctx.hφ_bds _ ht_lim r (ctx.mem_R_seg hr) _ hp_cl _ hZ_cl).2.1
    have hφt_b2 : ∀ Z ∈ closedBall p3_0 ctx.r_b, ‖fderiv ℝ (fderiv ℝ φt) Z‖ ≤ ctx.M_d2W := fun Z hZ => by
      have hZ_in : Z ∈ ball p3_0 (ctx.r_flow / 4) := closedBall_subset_ball (by linarith only [ctx.hrb_flow, ctx.hr_flow]) hZ
      obtain ⟨hp_cl, hZ_cl, _, _⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Z hZ_in
      exact (ctx.hφ_bds _ ht_lim r (ctx.mem_R_seg hr) _ hp_cl _ hZ_cl).2.2
    have hp3_mem : p3 ∈ closedBall p3_0 ctx.r_b := mem_closedBall.mpr (by rwa [dist_eq_norm])
    have hφt_lip_Z : ‖φt p3 - φt p3_0‖ ≤ ctx.M_dW * ctx.r_b := by
      have hm := (convex_closedBall p3_0 ctx.r_b).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun Z hZ => (hφt_d Z hZ).hasFDerivAt.hasFDerivWithinAt) hφt_b1 (mem_closedBall_self ctx.hr_b.le) hp3_mem
      exact hm.trans (mul_le_mul_of_nonneg_left hp3_d ctx.hM_dW.le)
    have hφt_d_lip : ‖fderiv ℝ φt p3 - fderiv ℝ φt p3_0‖ ≤ ctx.M_d2W * ctx.r_b := by
      have hm := (convex_closedBall p3_0 ctx.r_b).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fderiv ℝ φt) (f' := fderiv ℝ (fderiv ℝ φt))
        (fun Z hZ => by
          have hZ_in : Z ∈ ball p3_0 (ctx.r_flow / 4) := closedBall_subset_ball (by linarith only [ctx.hrb_flow, ctx.hr_flow]) hZ
          obtain ⟨_, _, hpW, hZW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Z hZ_in
          have hc1 : ContDiffAt ℝ 1 (fderiv ℝ φt) Z :=
            (((ctx.hφ_cd _ (ctx.hT_sub ht_lim) r (ctx.mem_R_seg hr) _ hpW Z hZW).comp Z
              (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).of_le
              (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := (1 : ℕ)) (by norm_cast)
          exact (hc1.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
        hφt_b2 (mem_closedBall_self ctx.hr_b.le) hp3_mem
      exact hm.trans (mul_le_mul_of_nonneg_left hp3_d ctx.hM_d2W.le)
    -- Point bounds for `ΦN p3`, `φt p3`, `φt p3_0` (all satisfy `1 ≤ sgn * Q.1`, `|Q.2.1/Q.1| ≤ ctx.u_abs_hi`).
    have hW_ex_x : 1 ≤ sgn * (ΦN p3).1 := by
      have h : ΦN p3 = (if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3 := by cases pos <;> rfl
      rw [h]; linarith only [hend.1, ctx.hT_cut_pos]
    have hW_ex_u : |(ΦN p3).2.1 / (ΦN p3).1| ≤ ctx.u_abs_hi := by
      have hu_a : |A.u0 μ| ≤ ctx.u_abs_hi - G.r_u := by
        have := abs_sub_abs_le_abs_sub (A.u0 μ) ctx.u₀
        have := hb.2.2.2.2.2.2.1.trans (min_le_left _ _)
        rw [ctx.hu_abs_hi_eq]; linarith
      have hΦ : ΦN p3 = (if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3 := by cases pos <;> rfl
      rw [hΦ]
      have h2 := abs_sub_abs_le_abs_sub (((if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3).2.1 / ((if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3).1) (A.u0 μ)
      linarith only [h2, hu_a, hend.2.2.2, G.hr_u]
    have hW_φ_x : 1 ≤ sgn * (φt p3).1 := by
      have hdx : |sgn * (ΦN p3).1 - sgn * (φt p3).1| ≤ 1 / 4 := by
        rw [← mul_sub, abs_mul, hsgn, one_mul]
        exact (norm_fst_le _).trans (hW_err.trans (ctx.hh_E0_1 h hh))
      have hΦ : ΦN p3 = (if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3 := by cases pos <;> rfl
      rw [hΦ] at hdx; linarith only [(abs_le.mp hdx).2, hend.1, ctx.hT_cut_pos]
    have hW_0_eq : φt p3_0 = (r + sgn * A.k_loc μ * τ, A.u0 μ * (r + sgn * A.k_loc μ * τ), A.k_loc μ) := by
      dsimp only [φt, p3_0]
      rw [ctx.hφ_line_μ μ hμ r (ctx.mem_R_seg hr) _ (Ioo_subset_Icc_self (ctx.hT_sub ht_lim))]; congr 1 <;> ring
    have hW_0_x : 1 ≤ sgn * (φt p3_0).1 := by
      rw [hW_0_eq]
      have hsgn_sq : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
      have heq : sgn * (r + sgn * A.k_loc μ * τ) = sgn * r + A.k_loc μ * τ := by
        calc _ = sgn * r + sgn ^ 2 * (A.k_loc μ * τ) := by ring
          _ = _ := by rw [hsgn_sq, one_mul]
      rw [heq]
      have hsr : -(R₀ + 2) ≤ sgn * r := by
        have := abs_le.mp (show |r| ≤ R₀ + 2 from abs_le.mpr ⟨by linarith only [hr.1], by linarith only [hr.2]⟩)
        cases pos <;> simp [sgn, sideSgn] <;> linarith only [this.1, this.2]
      have hT_id : ctx.T_match + 1 - (R₀ + 2) = ctx.T_cut + 2 := by rw [ctx.hT_cut_def]; ring
      linarith only [hsr, hN.2.1, hT_id, ctx.hT_cut_pos]
    have hW_0_u : |(φt p3_0).2.1 / (φt p3_0).1| ≤ ctx.u_abs_hi := by
      have hne : (φt p3_0).1 ≠ 0 := fun h0 => by
        have : sgn * (φt p3_0).1 = 0 := by rw [h0, mul_zero]
        linarith only [this, hW_0_x]
      rw [hW_0_eq] at hne ⊢
      rw [show (A.u0 μ * (r + sgn * A.k_loc μ * τ)) / (r + sgn * A.k_loc μ * τ) = A.u0 μ by field_simp [hne]]
      have := abs_sub_abs_le_abs_sub (A.u0 μ) ctx.u₀
      have := hb.2.2.2.2.2.2.1.trans (min_le_left _ _)
      rw [ctx.hu_abs_hi_eq]; linarith [G.hr_u]
    have hW_φ_u : |(φt p3).2.1 / (φt p3).1| ≤ ctx.u_abs_hi := by
      have hW_φ_abs : ctx.T_cut + 1 / 2 ≤ |(φt p3).1| := by
        have hdx : |sgn * (ΦN p3).1 - sgn * (φt p3).1| ≤ 1 / 4 := by
          rw [← mul_sub, abs_mul, hsgn, one_mul]
          exact (norm_fst_le _).trans (hW_err.trans (ctx.hh_E0_1 h hh))
        have h : ΦN p3 = (if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3 := by cases pos <;> rfl
        rw [h] at hdx
        have := (by linarith only [(abs_le.mp hdx).2, hend.1] : ctx.T_cut + 1 / 2 ≤ sgn * (φt p3).1).trans (le_abs_self _)
        rwa [abs_mul, hsgn, one_mul] at this
      have hne : (φt p3).1 ≠ 0 := abs_pos.mp (by linarith only [ctx.hT_cut_pos, hW_φ_abs])
      have hu_a : |A.u0 μ| ≤ ctx.u_abs_hi - G.r_u := by
        have := abs_sub_abs_le_abs_sub (A.u0 μ) ctx.u₀
        have := hb.2.2.2.2.2.2.1.trans (min_le_left _ _)
        rw [ctx.hu_abs_hi_eq]; linarith
      have herr_tot : ‖φt p3 - φt p3_0‖ ≤ ctx.M_dW * ctx.r_b := hφt_lip_Z
      have he1 : |(φt p3).1 - (φt p3_0).1| ≤ ctx.M_dW * ctx.r_b := (norm_fst_le _).trans herr_tot
      have he2 : |(φt p3).2.1 - A.u0 μ * (φt p3_0).1| ≤ ctx.M_dW * ctx.r_b := by
        rw [show A.u0 μ * (φt p3_0).1 = (φt p3_0).2.1 by rw [hW_0_eq]]
        exact ((norm_fst_le _).trans (norm_snd_le _)).trans herr_tot
      have hnum : |(φt p3).2.1 - A.u0 μ * (φt p3).1| ≤ (ctx.u_abs_hi + 2) * (ctx.M_dW * ctx.r_b) := by
        have hsp : (φt p3).2.1 - A.u0 μ * (φt p3).1 =
            ((φt p3).2.1 - A.u0 μ * (φt p3_0).1) - A.u0 μ * ((φt p3).1 - (φt p3_0).1) := by ring
        rw [hsp]
        have hmul : |A.u0 μ| * |(φt p3).1 - (φt p3_0).1| ≤ ctx.u_abs_hi * (ctx.M_dW * ctx.r_b) :=
          mul_le_mul (by linarith only [hu_a, G.hr_u]) he1 (abs_nonneg _) ctx.hu_abs_hi_nn
        have hnn : 0 ≤ ctx.M_dW * ctx.r_b := mul_nonneg ctx.hM_dW.le ctx.hr_b.le
        calc |((φt p3).2.1 - A.u0 μ * (φt p3_0).1) - A.u0 μ * ((φt p3).1 - (φt p3_0).1)|
            ≤ |(φt p3).2.1 - A.u0 μ * (φt p3_0).1| + |A.u0 μ * ((φt p3).1 - (φt p3_0).1)| := abs_sub _ _
          _ = |(φt p3).2.1 - A.u0 μ * (φt p3_0).1| + |A.u0 μ| * |(φt p3).1 - (φt p3_0).1| := by rw [abs_mul]
          _ ≤ ctx.M_dW * ctx.r_b + ctx.u_abs_hi * (ctx.M_dW * ctx.r_b) := add_le_add he2 hmul
          _ ≤ (ctx.u_abs_hi + 2) * (ctx.M_dW * ctx.r_b) := by linarith only [hnn]
      have hdiff_u : |(φt p3).2.1 / (φt p3).1 - A.u0 μ| ≤ G.r_u := by
        have hu2_pos : 0 < ctx.u_abs_hi + 2 := by linarith only [ctx.hu_abs_hi_nn]
        have hTc_pos : 0 < ctx.T_cut + 1 / 2 := by linarith only [ctx.hT_cut_pos]
        have hnn : 0 ≤ ctx.M_dW * ctx.r_b := mul_nonneg ctx.hM_dW.le ctx.hr_b.le
        rw [show (φt p3).2.1 / (φt p3).1 - A.u0 μ = ((φt p3).2.1 - A.u0 μ * (φt p3).1) / (φt p3).1 by field_simp [hne],
          abs_div]
        calc _ ≤ ((ctx.u_abs_hi + 2) * (ctx.M_dW * ctx.r_b)) / (ctx.T_cut + 1 / 2) :=
              div_le_div₀ (mul_nonneg hu2_pos.le hnn) hnum hTc_pos hW_φ_abs
          _ ≤ ((ctx.u_abs_hi + 2) * (G.r_u * (ctx.T_cut + 1) / (16 * (ctx.u_abs_hi + 2)))) / (ctx.T_cut + 1 / 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ctx.hrb_u hu2_pos.le) hTc_pos.le
          _ = G.r_u * ((ctx.T_cut + 1) / (16 * (ctx.T_cut + 1 / 2))) := by
              field_simp [hu2_pos.ne', hTc_pos.ne']
          _ ≤ G.r_u * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by linarith only [ctx.hT_cut_pos])).mpr (by linarith only [ctx.hT_cut_pos])) G.hr_u.le
          _ = G.r_u := mul_one _
      have := abs_sub_abs_le_abs_sub ((φt p3).2.1 / (φt p3).1) (A.u0 μ)
      linarith only [this, hu_a, hdiff_u]
    -- `mLm` differentiability and Lipschitz bounds.
    have hθ_cd : ContDiff ℝ 2 θb := by
      cases pos
      · dsimp [θb]; rw [G.θbar_L_eq μ, G.hξ_L_eq]; exact (G.E_L.θbar_cdb μ (ball_subset_ball G.hδ_L hμ_g)).contDiff.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ))
      · dsimp [θb]; rw [G.θbar_R_eq μ, G.hξ_R_eq]; exact (G.E_R.θbar_cdb μ (ball_subset_ball G.hδ_R hμ_g)).contDiff.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ))
    have hmLm_diff : ∀ Q : Three, 1 ≤ sgn * Q.1 → DifferentiableAt ℝ mLm Q := fun Q hQ => by
      have hne : Q.1 ≠ 0 := fun h0 => by
        have : sgn * Q.1 = 0 := by rw [h0, mul_zero]
        linarith only [this, hQ]
      exact differentiableAt_mLim hξ_p hne hθ_cd
    have hmEx_diff : DifferentiableAt ℝ mEx (ΦN p3) :=
      (mExact_contDiffAt A I G pos hμ_a hμ_g hh.1 (by linarith only [hW_ex_x])).differentiableAt (by norm_num)
    have hmLm_bds_1 := side_mLim_fderiv_lip_unif A I G pos hμ_g hb.2.2.2.2.1.2 ctx.hu_abs_hi_nn
      (ΦN p3) (φt p3) hW_ex_x hW_φ_x hW_ex_u hW_φ_u
    have hmLm_bds_2 := side_mLim_fderiv_lip_unif A I G pos hμ_g hb.2.2.2.2.1.2 ctx.hu_abs_hi_nn
      (φt p3) (φt p3_0) hW_φ_x hW_0_x hW_φ_u hW_0_u
    have hmLm_n0 : ‖fderiv ℝ mLm (φt p3_0)‖ ≤ ctx.M_m := by
      have h := side_mLim_fderiv_lip_unif A I G pos hμ_g hb.2.2.2.2.1.2 ctx.hu_abs_hi_nn
        (φt p3_0) (φt p3_0) hW_0_x hW_0_x hW_0_u hW_0_u
      cases pos <;> [exact h.1.trans ctx.hM_m_L; exact h.1.trans ctx.hM_m_R]
    have hmLm_n1 : ‖fderiv ℝ mLm (φt p3)‖ ≤ ctx.M_m := by
      cases pos <;> [exact hmLm_bds_2.1.trans ctx.hM_m_L; exact hmLm_bds_2.1.trans ctx.hM_m_R]
    have hmLm_lip_1 : ‖fderiv ℝ mLm (ΦN p3) - fderiv ℝ mLm (φt p3)‖ ≤ ctx.L_m * ‖ΦN p3 - φt p3‖ := by
      cases pos <;> [exact hmLm_bds_1.2.trans (mul_le_mul_of_nonneg_right ctx.hL_m_L (norm_nonneg _));
                     exact hmLm_bds_1.2.trans (mul_le_mul_of_nonneg_right ctx.hL_m_R (norm_nonneg _))]
    have hmLm_lip_2 : ‖fderiv ℝ mLm (φt p3) - fderiv ℝ mLm (φt p3_0)‖ ≤ ctx.L_m * ‖φt p3 - φt p3_0‖ := by
      cases pos <;> [exact hmLm_bds_2.2.trans (mul_le_mul_of_nonneg_right ctx.hL_m_L (norm_nonneg _));
                     exact hmLm_bds_2.2.trans (mul_le_mul_of_nonneg_right ctx.hL_m_R (norm_nonneg _))]
    -- `C^1` bound between `mEx` and `mLm` at `ΦN p3`.
    have hmEx_c1 : ‖fderiv ℝ mEx (ΦN p3) - fderiv ℝ mLm (ΦN p3)‖ ≤
        max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * (max ctx.K_g_L ctx.K_g_R + 1) * Real.sqrt h := by
      have hW_eq : ΦN p3 = (if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3 := by cases pos <;> rfl
      have hW1_abs : |(ΦN p3).1| ≤ ctx.R_big := hbox.2.1
      have hd_le_Rb : sgn * h * (ΦN p3).1 ≤ ctx.R_big * h := by
        have : sgn * (ΦN p3).1 ≤ ctx.R_big := (le_abs_self _).trans (by rw [abs_mul, hsgn, one_mul]; exact hW1_abs)
        calc sgn * h * (ΦN p3).1 = (sgn * (ΦN p3).1) * h := by ring
          _ ≤ ctx.R_big * h := mul_le_mul_of_nonneg_right this hh.1.le
      have hE_in_01 : 1 / (ξ * (ΦN p3).1 ^ 2) ∈ Icc (0 : ℝ) 1 := by
        rw [hW_eq]; exact ⟨(le_trans ctx.hc_E.le hend.2.2.1.1), hend.2.2.1.2.trans (by norm_num)⟩
      have hE_pos : 0 < 1 / (ξ * (ΦN p3).1 ^ 2) := by
        rw [hW_eq]; exact lt_of_lt_of_le ctx.hc_E hend.2.2.1.1
      have hd_le_d0 : sgn * h * (ΦN p3).1 ≤ G.d₀ / 2 := by rw [hW_eq]; exact hend.2.1
      have hK_le : 1 + 2 / ξ + ctx.u_abs_hi + 1 ≤ max ctx.K_g_L ctx.K_g_R + 1 := by
        cases pos
        · dsimp [ξ]; have := le_max_left ctx.K_g_L ctx.K_g_R; rw [ctx.hK_g_L_eq] at this ⊢; linarith only [this]
        · dsimp [ξ]; have := le_max_right ctx.K_g_L ctx.K_g_R; rw [ctx.hK_g_R_eq] at this ⊢; linarith only [this]
      have hraw : ‖fderiv ℝ mEx (ΦN p3) - fderiv ℝ mLm (ΦN p3)‖ ≤
          (if pos then ctx.C_1R else ctx.C_1L) * Real.sqrt (sgn * h * (ΦN p3).1) * (1 + 2 / ξ + ctx.u_abs_hi + 1) := by
        have hpos_d : 0 < sgn * h * (ΦN p3).1 := by
          rw [show sgn * h * (ΦN p3).1 = h * (sgn * (ΦN p3).1) by ring]
          exact mul_pos hh.1 (by linarith only [hW_ex_x])
        have hfd_y := yCoord_hasFDerivAt hsgn hh.1 hξ_p (by linarith only [hW_ex_x] : 0 < sgn * (ΦN p3).1)
        have hdiff_eq : ∀ Q : Three, mEx Q - mLm Q =
            ϑ (yCoord sgn h ξ Q) - θb ((yCoord sgn h ξ Q).2.1, (yCoord sgn h ξ Q).2.2) := fun Q => by
          dsimp only [mEx, mLm, mLim, yCoord]; rw [A.m0_eq_aCoef_sub hμ_a]; ring
        have hopen : IsOpen (univ ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) : Set Three) :=
          isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)
        have hϑ_diff : DifferentiableAt ℝ (fun z : Three => ϑ z - θb (z.2.1, z.2.2)) (yCoord sgn h ξ (ΦN p3)) := by
          have hmem : yCoord sgn h ξ (ΦN p3) ∈ univ ×ˢ (Ioi (0 : ℝ) ×ˢ univ) := ⟨trivial, hE_pos, trivial⟩
          have hd1 : DifferentiableAt ℝ ϑ (yCoord sgn h ξ (ΦN p3)) := by
            cases pos
            · exact ((G.L_cd μ hμ_g).differentiableOn (by norm_num) _ hmem).differentiableAt (hopen.mem_nhds hmem)
            · exact ((G.R_cd μ hμ_g).differentiableOn (by norm_num) _ hmem).differentiableAt (hopen.mem_nhds hmem)
          exact hd1.sub ((hθ_cd.differentiable (by norm_num) _).comp _ (differentiableAt_snd.fst.prodMk differentiableAt_snd.snd))
        have hsub_d : HasFDerivAt (fun Q : Three => mEx Q - mLm Q)
            ((fderiv ℝ (fun z : Three => ϑ z - θb (z.2.1, z.2.2)) (yCoord sgn h ξ (ΦN p3))).comp
              (fderiv ℝ (yCoord sgn h ξ) (ΦN p3))) (ΦN p3) := by
          have hc := hϑ_diff.hasFDerivAt.comp (ΦN p3) hfd_y
          rw [← hfd_y.fderiv] at hc
          exact hc.congr_of_eventuallyEq (Eventually.of_forall hdiff_eq)
        have hfd_sub : fderiv ℝ mEx (ΦN p3) - fderiv ℝ mLm (ΦN p3) = fderiv ℝ (fun Q => mEx Q - mLm Q) (ΦN p3) :=
          (hmEx_diff.hasFDerivAt.sub (hmLm_diff (ΦN p3) hW_ex_x).hasFDerivAt).fderiv.symm
        have hy_log : (yCoord sgn h ξ (ΦN p3)).1 ≤ Real.log (G.d₀ / 2) :=
          Real.log_le_log hpos_d hd_le_d0
        have hy_E : (yCoord sgn h ξ (ΦN p3)).2.1 ∈ Icc ctx.c_E (1 / 2) := by
          rw [hW_eq]; exact hend.2.2.1
        have hy_exp : Real.exp (yCoord sgn h ξ (ΦN p3)).1 = sgn * h * (ΦN p3).1 := Real.exp_log hpos_d
        have hc1_bd : ‖fderiv ℝ (fun z : Three => ϑ z - θb (z.2.1, z.2.2)) (yCoord sgn h ξ (ΦN p3))‖ ≤
            (if pos then ctx.C_1R else ctx.C_1L) * Real.sqrt (sgn * h * (ΦN p3).1) := by
          cases pos
          · simpa only [ϑ, θb, Bool.false_eq_true, ↓reduceIte, hy_exp] using ctx.hL_c1 μ hμ_g _ hy_log hy_E
          · simpa only [ϑ, θb, ↓reduceIte, hy_exp] using ctx.hR_c1 μ hμ_g _ hy_log hy_E
        rw [hfd_sub, hsub_d.fderiv]
        have hC_nn : 0 ≤ if pos then ctx.C_1R else ctx.C_1L := by
          cases pos <;> [exact ctx.hC_1L.le; exact ctx.hC_1R.le]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hc1_bd (yCoord_fderiv_norm_le hsgn hh.1 hξ_p le_rfl ctx.hu_abs_hi_nn hW_ex_x hW_ex_u)
            (norm_nonneg _) (mul_nonneg hC_nn (Real.sqrt_nonneg _)))
      have hC_le : (if pos then ctx.C_1R else ctx.C_1L) ≤ max ctx.C_1L ctx.C_1R := by
        cases pos <;> [exact le_max_left _ _; exact le_max_right _ _]
      have hsq_le : Real.sqrt (sgn * h * (ΦN p3).1) ≤ Real.sqrt ctx.R_big * Real.sqrt h := by
        rw [← Real.sqrt_mul ctx.hR_big.le]; exact Real.sqrt_le_sqrt hd_le_Rb
      have h1 : (if pos then ctx.C_1R else ctx.C_1L) * Real.sqrt (sgn * h * (ΦN p3).1) ≤
          max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * Real.sqrt h :=
        (mul_le_mul hC_le hsq_le (Real.sqrt_nonneg _) (le_trans ctx.hC_1L.le (le_max_left _ _))).trans_eq (by ring)
      have hK_nn : 0 ≤ max ctx.K_g_L ctx.K_g_R + 1 := by
        have hKL : 0 ≤ ctx.K_g_L := by rw [ctx.hK_g_L_eq]; linarith only [div_nonneg two_pos.le G.hξ_L.le, ctx.hu_abs_hi_nn]
        linarith only [hKL, le_max_left ctx.K_g_L ctx.K_g_R]
      have hK_l_nn : 0 ≤ 1 + 2 / ξ + ctx.u_abs_hi + 1 := by
        linarith only [div_nonneg two_pos.le hξ_p.le, ctx.hu_abs_hi_nn]
      have hC_m_nn : 0 ≤ max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * Real.sqrt h :=
        mul_nonneg (mul_nonneg (le_trans ctx.hC_1L.le (le_max_left _ _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have hres := mul_le_mul h1 hK_le hK_l_nn hC_m_nn
      exact hraw.trans (hres.trans_eq (by ring))
    -- Combine via `side_jac_diff_le`!
    have hΦN_n1 : ‖fderiv ℝ ΦN p3‖ ≤ ctx.M_dW + 1 := by
      have h1 := norm_sub_norm_le (fderiv ℝ ΦN p3) (fderiv ℝ φt p3)
      linarith only [h1, hΦN_d_err, hφt_b1 p3 hp3_mem, ctx.hh_E1_1 h hh]
    have hd1 := side_jac_diff_le (φ := ΦN) (φ0 := φt) (m := mEx) (m0 := mLm)
      (r := r) (ZM := ZM) (M_dφ := ctx.M_dW + 1) (M_dm := ctx.M_m) (by linarith only [ctx.hM_dW]) ctx.hM_m_pos.le
      hΦN_d (hφt_d p3 hp3_mem) hmEx_diff (hmLm_diff (φt p3) hW_φ_x) hΦN_n1 hmLm_n1
    let g_mid : Plane → ℝ := fun p => (φt (r, p.1, p.2)).2.2 - mLm (φt (r, p.1, p.2))
    have hd2 := side_jac_diff_le (φ := φt) (φ0 := φt) (m := mLm) (m0 := mLm)
      (r := r) (ZM := ZM) (M_dφ := ctx.M_dW) (M_dm := ctx.M_m) ctx.hM_dW.le ctx.hM_m_pos.le
      (hφt_d p3 hp3_mem) (hφt_d p3 hp3_mem) (hmLm_diff _ hW_φ_x) (hmLm_diff _ hW_φ_x) (hφt_b1 p3 hp3_mem) hmLm_n1
    -- Direct comparison of `g_mid` between `ZM` and `ZM0`:
    have hgm_lip : ‖fderiv ℝ g_mid ZM - fderiv ℝ g_mid ZM0‖ ≤ ((1 + ctx.M_m) * ctx.M_d2W + ctx.M_dW ^ 2 * ctx.L_m) * ctx.r_b := by
      let incl : Plane →L[ℝ] Three := (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)
      let πM : Three →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      have hincl_n : ‖incl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [incl, Prod.norm_def]
      have hπ_n : ‖πM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simpa [πM, one_mul] using (norm_snd_le v.2).trans (norm_snd_le v)
      have hfd_gm : ∀ (q : Plane) (Q : Three), q = (Q.2.1, Q.2.2) → Q.1 = r →
          DifferentiableAt ℝ φt Q → DifferentiableAt ℝ mLm (φt Q) →
          fderiv ℝ g_mid q = (πM - fderiv ℝ mLm (φt Q)).comp ((fderiv ℝ φt Q).comp incl) := by
        intro q Q hq hQr hφd hmd
        have hQ_eq : (r, q.1, q.2) = Q := by rw [hq, ← hQr]
        have hin : HasFDerivAt (fun p : Plane => (r, p.1, p.2)) incl q :=
          (hasFDerivAt_const r q).prodMk (hasFDerivAt_id q)
        have h1 := πM.hasFDerivAt.comp q ((hQ_eq.symm ▸ hφd).hasFDerivAt.comp q hin)
        have h2 := (hQ_eq.symm ▸ hmd).hasFDerivAt.comp q ((hQ_eq.symm ▸ hφd).hasFDerivAt.comp q hin)
        exact ((h1.sub h2).congr_fderiv (by
          apply ContinuousLinearMap.ext; intro v; simp [ContinuousLinearMap.comp_apply, hQ_eq])).fderiv
      rw [hfd_gm ZM p3 rfl rfl (hφt_d p3 hp3_mem) (hmLm_diff _ hW_φ_x),
          hfd_gm ZM0 p3_0 rfl rfl (hφt_d p3_0 (mem_closedBall_self ctx.hr_b.le)) (hmLm_diff _ hW_0_x)]
      let A1 := πM - fderiv ℝ mLm (φt p3)
      let A0 := πM - fderiv ℝ mLm (φt p3_0)
      let B1 := (fderiv ℝ φt p3).comp incl
      let B0 := (fderiv ℝ φt p3_0).comp incl
      have hsp : A1.comp B1 - A0.comp B0 = A0.comp (B1 - B0) + (A1 - A0).comp B1 := by
        apply ContinuousLinearMap.ext; intro v; simp [ContinuousLinearMap.comp_apply]
      have hA0_n : ‖A0‖ ≤ 1 + ctx.M_m := (norm_sub_le _ _).trans (add_le_add hπ_n hmLm_n0)
      have hB1_n : ‖B1‖ ≤ ctx.M_dW := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (hφt_b1 p3 hp3_mem) hincl_n (norm_nonneg _) ctx.hM_dW.le).trans_eq (mul_one ctx.M_dW))
      have hBd_n : ‖B1 - B0‖ ≤ ctx.M_d2W * ctx.r_b := by
        have heq : B1 - B0 = (fderiv ℝ φt p3 - fderiv ℝ φt p3_0).comp incl := by
          apply ContinuousLinearMap.ext; intro v; simp [B1, B0, ContinuousLinearMap.comp_apply]
        rw [heq]
        exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left hincl_n (norm_nonneg _)).trans_eq (mul_one _))).trans hφt_d_lip
      have hAd_n : ‖A1 - A0‖ ≤ ctx.L_m * (ctx.M_dW * ctx.r_b) := by
        have heq : A1 - A0 = -(fderiv ℝ mLm (φt p3) - fderiv ℝ mLm (φt p3_0)) := by
          apply ContinuousLinearMap.ext; intro v; simp [A1, A0]
        rw [heq, norm_neg]
        exact hmLm_lip_2.trans (mul_le_mul_of_nonneg_left hφt_lip_Z ctx.hL_m_pos.le)
      rw [hsp]
      calc _ ≤ ‖A0‖ * ‖B1 - B0‖ + ‖A1 - A0‖ * ‖B1‖ :=
            (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _))
        _ ≤ (1 + ctx.M_m) * (ctx.M_d2W * ctx.r_b) + (ctx.L_m * (ctx.M_dW * ctx.r_b)) * ctx.M_dW :=
            add_le_add (mul_le_mul hA0_n hBd_n (norm_nonneg _) (by linarith only [ctx.hM_m_pos]))
              (mul_le_mul hAd_n hB1_n (norm_nonneg _) (mul_nonneg ctx.hL_m_pos.le (mul_nonneg ctx.hM_dW.le ctx.hr_b.le)))
        _ = ((1 + ctx.M_m) * ctx.M_d2W + ctx.M_dW ^ 2 * ctx.L_m) * ctx.r_b := by ring
    have hfm_diff : ‖fderiv ℝ mEx (ΦN p3) - fderiv ℝ mLm (φt p3)‖ ≤
        max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * (max ctx.K_g_L ctx.K_g_R + 1) * Real.sqrt h + ctx.L_m * (ctx.E_c0_const * h) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ mLm (ΦN p3)) _).trans
        (add_le_add hmEx_c1 (hmLm_lip_1.trans (mul_le_mul_of_nonneg_left hW_err ctx.hL_m_pos.le)))
    have hd1' : ‖fderiv ℝ f ZM - fderiv ℝ g_mid ZM‖ ≤
        (1 + ctx.M_m) * (ctx.E_c1_const * h) + (ctx.M_dW + 1) *
          (max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * (max ctx.K_g_L ctx.K_g_R + 1) * Real.sqrt h + ctx.L_m * (ctx.E_c0_const * h)) := by
      have hfeq : f = fun p : Plane => (ΦN (r, p.1, p.2)).2.2 - mEx (ΦN (r, p.1, p.2)) := by
        cases pos <;> rfl
      rw [hfeq]
      exact hd1.trans (add_le_add (mul_le_mul_of_nonneg_left hΦN_d_err (by linarith only [ctx.hM_m_pos]))
        (mul_le_mul_of_nonneg_left hfm_diff (by linarith only [ctx.hM_dW])))
    have hf0_eq : f0 = g_mid := rfl
    rw [hf0_eq]
    have htot := (norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ f ZM) (fderiv ℝ g_mid ZM) (fderiv ℝ g_mid ZM0)).trans
      (add_le_add hd1' hgm_lip)
    have hb_rb : ((1 + ctx.M_m) * ctx.M_d2W + ctx.M_dW ^ 2 * ctx.L_m) * ctx.r_b ≤ 1 / (6 * ctx.C_inv) :=
      (mul_le_mul_of_nonneg_right (by rw [ctx.hK_rb_jac_eq]; linarith) ctx.hr_b.le).trans ctx.hrb_jac
    have hb_h : (1 + ctx.M_m) * (ctx.E_c1_const * h) + (ctx.M_dW + 1) * (ctx.L_m * (ctx.E_c0_const * h)) ≤ 1 / (12 * ctx.C_inv) := by
      have h' : ((1 + ctx.M_m) * ctx.E_c1_const + (ctx.M_dW + 1) * ctx.L_m * ctx.E_c0_const) * h ≤ ctx.K_h_jac * h :=
        mul_le_mul_of_nonneg_right (by rw [ctx.hK_h_jac_eq]; linarith only []) hh.1.le
      exact (by linarith only [h'] : _ ≤ ctx.K_h_jac * h).trans (ctx.hh_jac_h h hh)
    have hb_sq : (ctx.M_dW + 1) * (max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * (max ctx.K_g_L ctx.K_g_R + 1) * Real.sqrt h) ≤
        1 / (12 * ctx.C_inv) := by
      have : (ctx.M_dW + 1) * max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * (max ctx.K_g_L ctx.K_g_R + 1) ≤ ctx.K_sqrt_jac := by
        rw [ctx.hK_sqrt_jac_eq]; linarith
      calc _ = ((ctx.M_dW + 1) * max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * (max ctx.K_g_L ctx.K_g_R + 1)) * Real.sqrt h := by ring
        _ ≤ ctx.K_sqrt_jac * Real.sqrt h := mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
        _ ≤ 1 / (12 * ctx.C_inv) := ctx.hh_jac_sq h hh
    have hsum : 1 / (6 * ctx.C_inv) + 1 / (12 * ctx.C_inv) + 1 / (12 * ctx.C_inv) ≤ 1 / (2 * ctx.C_inv) := by
      have heq : 1 / (6 * ctx.C_inv) + 1 / (12 * ctx.C_inv) + 1 / (12 * ctx.C_inv) = 1 / (3 * ctx.C_inv) := by ring
      rw [heq]; exact div_le_div_of_nonneg_left zero_le_one (by linarith only [ctx.hC_inv]) (by linarith only [ctx.hC_inv])
    linarith only [htot, hb_rb, hb_h, hb_sq, hsum]
  have hdiff_F : DifferentiableAt ℝ (fun p : Plane => (ctx.F_L μ h (r, p.1, p.2), ctx.F_R μ h (r, p.1, p.2))) ZM :=
    ((ctx.F_cd μ hμ h hh r hr ZM hZM).comp ZM (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hdiff_0_pair : ∃ (hF0_L : DifferentiableAt ℝ F_L0 (A.u0 μ * r, A.k_loc μ))
      (hF0_R : DifferentiableAt ℝ F_R0 (A.u0 μ * r, A.k_loc μ)), True := by
    have hτ_lim : τ ≤ ctx.T_lim := hN.2.2.2.2.2.2.trans ctx.hT_max_le_lim
    have hside0 : ∀ pos : Bool, DifferentiableAt ℝ (fun p : Plane =>
        let W := ctx.φ_W (sideSgn pos * τ) (limParamOf A μ) (r, p.1, p.2)
        W.2.2 - mLim (A.aCoef μ) (e (A.a μ)) (if pos then G.ξ_R else G.ξ_L)
          (if pos then G.θbar_R μ else G.θbar_L μ) W.1 W.2.1) (A.u0 μ * r, A.k_loc μ) := fun pos => by
      have ht_lim : sideSgn pos * τ ∈ Icc (-ctx.T_lim) ctx.T_lim := by
        have hτ_nn : 0 ≤ τ := mul_nonneg (Nat.cast_nonneg _) hh.1.le
        have habs : |sideSgn pos * τ| ≤ τ := by cases pos <;> simp [sideSgn, abs_of_nonneg hτ_nn]
        exact ⟨by linarith only [(abs_le.mp habs).1, hτ_lim], (abs_le.mp habs).2.trans hτ_lim⟩
      obtain ⟨_, _, hpW, hYW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity))
        (r, A.u0 μ * r, A.k_loc μ) (mem_ball_self (by have := ctx.hr_flow; positivity))
      have hφ_d : DifferentiableAt ℝ (fun p : Plane => ctx.φ_W (sideSgn pos * τ) (limParamOf A μ) (r, p.1, p.2))
          (A.u0 μ * r, A.k_loc μ) :=
        ((ctx.hφ_cd _ (ctx.hT_sub ht_lim) r (ctx.mem_R_seg hr) _ hpW _ hYW).comp (A.u0 μ * r, A.k_loc μ)
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)))).differentiableAt (by simp)
      have hline_eq : ctx.φ_W (sideSgn pos * τ) (limParamOf A μ) (r, A.u0 μ * r, A.k_loc μ) =
          (r + sideSgn pos * A.k_loc μ * τ, A.u0 μ * (r + sideSgn pos * A.k_loc μ * τ), A.k_loc μ) := by
        rw [ctx.hφ_line_μ μ hμ r (ctx.mem_R_seg hr) _ (Ioo_subset_Icc_self (ctx.hT_sub ht_lim))]; congr 1 <;> ring
      have hW1_ge : 1 ≤ sideSgn pos * (ctx.φ_W (sideSgn pos * τ) (limParamOf A μ) (r, A.u0 μ * r, A.k_loc μ)).1 := by
        rw [hline_eq]
        have hsgn : |sideSgn pos| = 1 := by cases pos <;> simp [sideSgn]
        have hsq : (sideSgn pos) ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
        have heq : sideSgn pos * (r + sideSgn pos * A.k_loc μ * τ) = sideSgn pos * r + A.k_loc μ * τ := by
          calc _ = sideSgn pos * r + (sideSgn pos) ^ 2 * (A.k_loc μ * τ) := by ring
            _ = _ := by rw [hsq, one_mul]
        rw [heq]
        have hsr : -(R₀ + 2) ≤ sideSgn pos * r := by
          have := abs_le.mp (show |r| ≤ R₀ + 2 from abs_le.mpr ⟨by linarith only [hr.1], by linarith only [hr.2]⟩)
          cases pos <;> simp [sideSgn] <;> linarith only [this.1, this.2]
        have hT_id : ctx.T_match + 1 - (R₀ + 2) = ctx.T_cut + 2 := by rw [ctx.hT_cut_def]; ring
        linarith only [hsr, hN.2.1, hT_id, ctx.hT_cut_pos]
      have hne : (ctx.φ_W (sideSgn pos * τ) (limParamOf A μ) (r, A.u0 μ * r, A.k_loc μ)).1 ≠ 0 := fun h0 => by
        have : sideSgn pos * (ctx.φ_W (sideSgn pos * τ) (limParamOf A μ) (r, A.u0 μ * r, A.k_loc μ)).1 = 0 := by
          rw [h0, mul_zero]
        linarith only [this, hW1_ge]
      have hξ_p : 0 < if pos then G.ξ_R else G.ξ_L := by cases pos <;> [exact G.hξ_L; exact G.hξ_R]
      have hθ_cd : ContDiff ℝ 2 (if pos then G.θbar_R μ else G.θbar_L μ) := by
        cases pos
        · dsimp; rw [G.θbar_L_eq μ, G.hξ_L_eq]; exact (G.E_L.θbar_cdb μ (ball_subset_ball G.hδ_L hμ_g)).contDiff.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ))
        · dsimp; rw [G.θbar_R_eq μ, G.hξ_R_eq]; exact (G.E_R.θbar_cdb μ (ball_subset_ball G.hδ_R hμ_g)).contDiff.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ))
      have hcomp := (differentiableAt_mLim (a_c := A.aCoef μ) (e_c := e (A.a μ)) hξ_p hne hθ_cd).comp (A.u0 μ * r, A.k_loc μ) hφ_d
      exact hφ_d.snd.snd.sub hcomp
    exact ⟨by simpa only [F_L0, sideSgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul] using hside0 false,
      by simpa only [F_R0, sideSgn, ↓reduceIte, one_mul] using hside0 true, trivial⟩
  obtain ⟨hF0_L, hF0_R, _⟩ := hdiff_0_pair
  rw [(hdiff_F.fst.hasFDerivAt.prodMk hdiff_F.snd.hasFDerivAt).fderiv,
      (hF0_L.hasFDerivAt.prodMk hF0_R.hasFDerivAt).fderiv]
  have hsub_prod : (fderiv ℝ (fun p : Plane => ctx.F_L μ h (r, p.1, p.2)) ZM).prod
        (fderiv ℝ (fun p : Plane => ctx.F_R μ h (r, p.1, p.2)) ZM) -
      (fderiv ℝ F_L0 (A.u0 μ * r, A.k_loc μ)).prod (fderiv ℝ F_R0 (A.u0 μ * r, A.k_loc μ)) =
      (fderiv ℝ (fun p : Plane => ctx.F_L μ h (r, p.1, p.2)) ZM - fderiv ℝ F_L0 (A.u0 μ * r, A.k_loc μ)).prod
      (fderiv ℝ (fun p : Plane => ctx.F_R μ h (r, p.1, p.2)) ZM - fderiv ℝ F_R0 (A.u0 μ * r, A.k_loc μ)) := by
    apply ContinuousLinearMap.ext; intro v; rfl
  rw [hsub_prod]
  exact pair_clm_opNorm_le (by have := ctx.hC_inv; positivity)
    (by simpa only [sideSgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul] using hside false)
    (by simpa only [sideSgn, ↓reduceIte, one_mul] using hside true)

private lemma banach (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ∃ ZM_st ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b,
      ctx.F_L μ h (r, ZM_st.1, ZM_st.2) = 0 ∧ ctx.F_R μ h (r, ZM_st.1, ZM_st.2) = 0 ∧
      Function.Bijective (fderiv ℝ (fun p : Plane => (ctx.F_L μ h (r, p.1, p.2), ctx.F_R μ h (r, p.1, p.2))) ZM_st) ∧
      (∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b,
        ctx.F_L μ h (r, ZM.1, ZM.2) = 0 → ctx.F_R μ h (r, ZM.1, ZM.2) = 0 → ZM = ZM_st) ∧
      (∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b,
        ‖ZM - ZM_st‖ ≤ 2 * ctx.C_inv * ‖(ctx.F_L μ h (r, ZM.1, ZM.2), ctx.F_R μ h (r, ZM.1, ZM.2))‖) := by
  intro μ hμ h hh r hr
  have hN := ctx.N_bds μ hμ h hh
  let τ := (ctx.N_step μ h : ℝ) * h
  obtain ⟨J_eq, hJ_eq, hJ_n⟩ := ctx.hJ0_unif μ hμ r hr τ hN.2.2.2.1 τ hN.2.2.2.1
  have hF_diff : ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b,
      DifferentiableAt ℝ (fun p : Plane => (ctx.F_L μ h (r, p.1, p.2), ctx.F_R μ h (r, p.1, p.2))) ZM := fun ZM hZM =>
    ((ctx.F_cd μ hμ h hh r hr ZM hZM).comp ZM (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hF_0 : ‖(ctx.F_L μ h (r, A.u0 μ * r, A.k_loc μ), ctx.F_R μ h (r, A.u0 μ * r, A.k_loc μ))‖ ≤ ctx.r_b / (4 * ctx.C_inv) :=
    (ctx.F_line_bd μ hμ h hh r hr).trans ((ctx.hh_f0 h hh).trans (by
      have := div_le_div_of_nonneg_left ctx.hr_b.le (by linarith only [ctx.hC_inv] : 0 < 4 * ctx.C_inv) (by linarith only [ctx.hC_inv] : 4 * ctx.C_inv ≤ 8 * ctx.C_inv)
      exact this))
  have hF_jac : ∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b,
      ‖fderiv ℝ (fun p : Plane => (ctx.F_L μ h (r, p.1, p.2), ctx.F_R μ h (r, p.1, p.2))) ZM - (J_eq : Plane →L[ℝ] Plane)‖ ≤
        1 / (2 * ctx.C_inv) := fun ZM hZM => by
    rw [hJ_eq]; exact ctx.F_jac_close μ hμ h hh r hr ZM hZM
  obtain ⟨ZM_st, hmem, h0, hbij, huniq, hstab⟩ :=
    banach_2d_implicit ctx.hr_b ctx.hC_inv hJ_n hF_diff hF_0 hF_jac
  exact ⟨ZM_st, hmem, congrArg Prod.fst h0, congrArg Prod.snd h0, hbij,
    fun ZM hZM h1 h2 => huniq ZM hZM (Prod.ext h1 h2), hstab⟩


private def ZM_star (ctx : CentralCtx A I G R₀) : Λ → ℝ → ℝ → Plane := fun μ h r =>
  open Classical in
  if hcond : μ ∈ ball μ₀ ctx.δ_c ∧ h ∈ Ioo 0 ctx.h_c ∧ r ∈ Icc (-R₀ - 2) (R₀ + 2) then
    (ctx.banach μ hcond.1 h hcond.2.1 r hcond.2.2).choose
  else (A.u0 μ * r, A.k_loc μ)

private def Z_star (ctx : CentralCtx A I G R₀) : Λ → ℝ → ℝ → ℝ := fun μ h r => (ctx.ZM_star μ h r).1
private def M_star (ctx : CentralCtx A I G R₀) : Λ → ℝ → ℝ → ℝ := fun μ h r => (ctx.ZM_star μ h r).2

private def curve (ctx : CentralCtx A I G R₀) : Λ → ℝ → ℝ → Three := fun μ h r =>
  fromHeight (A.a μ) (h ^ 2) (h * r, h * ctx.Z_star μ h r, ctx.M_star μ h r)

private def p_step (ctx : CentralCtx A I G R₀) : Λ → ℝ → ℝ → ℝ := fun μ h r =>
  (ctx.Φ_fwd μ h (r, ctx.Z_star μ h r, ctx.M_star μ h r)).1


private lemma ZM_spec (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    ctx.ZM_star μ h r ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b ∧
    ctx.F_L μ h (r, ctx.Z_star μ h r, ctx.M_star μ h r) = 0 ∧
    ctx.F_R μ h (r, ctx.Z_star μ h r, ctx.M_star μ h r) = 0 ∧
    Function.Bijective (fderiv ℝ (fun p : Plane => (ctx.F_L μ h (r, p.1, p.2), ctx.F_R μ h (r, p.1, p.2)))
      (ctx.ZM_star μ h r)) ∧
    (∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b,
      ctx.F_L μ h (r, ZM.1, ZM.2) = 0 → ctx.F_R μ h (r, ZM.1, ZM.2) = 0 → ZM = ctx.ZM_star μ h r) ∧
    (∀ ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b,
      ‖ZM - ctx.ZM_star μ h r‖ ≤ 2 * ctx.C_inv * ‖(ctx.F_L μ h (r, ZM.1, ZM.2), ctx.F_R μ h (r, ZM.1, ZM.2))‖) := by
  intro μ hμ h hh r hr
  have hcond : μ ∈ ball μ₀ ctx.δ_c ∧ h ∈ Ioo 0 ctx.h_c ∧ r ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨hμ, hh, hr⟩
  have heq : ctx.ZM_star μ h r = (ctx.banach μ hμ h hh r hr).choose := by
    dsimp only [CentralCtx.ZM_star]; exact dite_eq_left hcond
  rw [CentralCtx.Z_star, CentralCtx.M_star, heq]
  exact (ctx.banach μ hμ h hh r hr).choose_spec

private lemma ZM_bd (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c, ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2),
    |ctx.Z_star μ h r - A.u0 μ * r| ≤ ctx.C_lin * h ∧ |ctx.M_star μ h r - A.k_loc μ| ≤ ctx.C_lin * h := by
  intro μ hμ h hh r hr
  have hs := ctx.ZM_spec μ hμ h hh r hr
  have h1 := hs.2.2.2.2.2 (A.u0 μ * r, A.k_loc μ) (mem_closedBall_self ctx.hr_b.le)
  rw [norm_sub_rev] at h1
  have h2 : ‖ctx.ZM_star μ h r - (A.u0 μ * r, A.k_loc μ)‖ ≤ ctx.C_lin * h :=
    h1.trans ((mul_le_mul_of_nonneg_left (ctx.F_line_bd μ hμ h hh r hr) (by linarith only [ctx.hC_inv])).trans_eq (by rw [ctx.hC_lin_eq]; ring))
  exact ⟨(norm_fst_le _).trans h2, (norm_snd_le _).trans h2⟩

private lemma ZM_cd (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c,
    ContDiffOn ℝ 1 (ctx.ZM_star μ h) (Ioo (-R₀ - 2) (R₀ + 2)) := by
  intro μ hμ h hh r₀ hr₀
  have hr₀_cc : r₀ ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨hr₀.1.le, hr₀.2.le⟩
  have hs := ctx.ZM_spec μ hμ h hh r₀ hr₀_cc
  have hF_at : ContDiffAt ℝ 1 (fun q : ℝ × Plane =>
      (ctx.F_L μ h (q.1, q.2.1, q.2.2), ctx.F_R μ h (q.1, q.2.1, q.2.2))) (r₀, ctx.ZM_star μ h r₀) :=
    (ctx.F_cd μ hμ h hh r₀ hr₀_cc (ctx.ZM_star μ h r₀) hs.1).comp (r₀, ctx.ZM_star μ h r₀)
      (contDiffAt_fst.prodMk contDiffAt_snd)
  have hcd_at : ContDiffAt ℝ 1 (ctx.ZM_star μ h) r₀ :=
    c1_implicit_curve (F := fun r ZM => (ctx.F_L μ h (r, ZM.1, ZM.2), ctx.F_R μ h (r, ZM.1, ZM.2)))
      hF_at rfl (Prod.ext hs.2.1 hs.2.2.1) hs.2.2.2.1
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr₀) fun r hr => by
        have hsr := ctx.ZM_spec μ hμ h hh r ⟨hr.1.le, hr.2.le⟩
        exact Prod.ext hsr.2.1 hsr.2.2.1)
      (by
        have hnear_c : ∀ᶠ r in 𝓝 r₀,
            |A.u0 μ * r - A.u0 μ * r₀| ≤ ctx.r_b / 4 :=
          ((continuous_const.mul continuous_id).continuousAt.eventually
            (Metric.ball_mem_nhds (A.u0 μ * r₀) (by linarith only [ctx.hr_b] : 0 < ctx.r_b / 4))).mono fun r hr => by
              simpa [Real.dist_eq] using hr.le
        filter_upwards [isOpen_Ioo.mem_nhds hr₀, hnear_c] with r hr hnr ZM hZM h0
        have hZM_in : ZM ∈ closedBall (A.u0 μ * r, A.k_loc μ) ctx.r_b := by
          have hst_n := ctx.ZM_bd μ hμ h hh r₀ hr₀_cc
          have h1 : ‖ctx.ZM_star μ h r₀ - (A.u0 μ * r₀, A.k_loc μ)‖ ≤ ctx.r_b / 4 :=
            (max_le hst_n.1 hst_n.2).trans (by
              calc ctx.C_lin * h = 2 * ctx.C_inv * (ctx.C_f0 * h) := by rw [ctx.hC_lin_eq]; ring
                _ ≤ 2 * ctx.C_inv * (ctx.r_b / (8 * ctx.C_inv)) := mul_le_mul_of_nonneg_left (ctx.hh_f0 h hh) (by linarith only [ctx.hC_inv])
                _ = ctx.r_b / 4 := by field_simp [ctx.hC_inv.ne']; ring)
          have hZM_d : ‖ZM - ctx.ZM_star μ h r₀‖ ≤ ctx.r_b / 4 := by simpa [dist_eq_norm] using hZM
          have hr_d : ‖(A.u0 μ * r₀, A.k_loc μ) - (A.u0 μ * r, A.k_loc μ)‖ ≤ ctx.r_b / 4 :=
            max_le (by change |A.u0 μ * r₀ - A.u0 μ * r| ≤ ctx.r_b / 4; rwa [abs_sub_comm])
              (by change |A.k_loc μ - A.k_loc μ| ≤ ctx.r_b / 4; simp; linarith only [ctx.hr_b])
          rw [mem_closedBall, dist_eq_norm]
          calc ‖ZM - (A.u0 μ * r, A.k_loc μ)‖
              ≤ ‖ZM - ctx.ZM_star μ h r₀‖ + ‖ctx.ZM_star μ h r₀ - (A.u0 μ * r₀, A.k_loc μ)‖ +
                ‖(A.u0 μ * r₀, A.k_loc μ) - (A.u0 μ * r, A.k_loc μ)‖ :=
                (norm_sub_le_norm_sub_add_norm_sub _ (A.u0 μ * r₀, A.k_loc μ) _).trans
                  (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
            _ ≤ ctx.r_b := by linarith only [hZM_d, h1, hr_d, ctx.hr_b]
        exact (ctx.ZM_spec μ hμ h hh r ⟨hr.1.le, hr.2.le⟩).2.2.2.2.1 ZM hZM_in
          (congrArg Prod.fst h0) (congrArg Prod.snd h0))
      (by linarith only [ctx.hr_b] : 0 < ctx.r_b / 4)
  exact hcd_at.contDiffWithinAt

private lemma p_step_cd (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c,
    ContDiffOn ℝ 1 (ctx.p_step μ h) (Ioo (-R₀ - 2) (R₀ + 2)) := by
  intro μ hμ h hh r hr
  have hμ_H := ball_subset_ball ctx.hδ_H hμ
  have hh_in : h ∈ Ioo (-ctx.S.h_H) ctx.S.h_H := ⟨by linarith only [hh.1, ctx.S.hh_H], by linarith only [ctx.hh_le_S h hh, ctx.S.hh_H]⟩
  have hopen : IsOpen (ball μ₀ ctx.S.δ_H ×ˢ ((univ : Set Three) ×ˢ Ioo (-ctx.S.h_H) ctx.S.h_H)) :=
    isOpen_ball.prod (isOpen_univ.prod isOpen_Ioo)
  have hΦ_cd : ContDiffAt ℝ 1 (ctx.Φ_fwd μ h) (r, ctx.Z_star μ h r, ctx.M_star μ h r) :=
    contDiffAt_id.add ((contDiffAt_const (c := h)).smul
      (((ctx.S.fwd_cd.contDiffAt (hopen.mem_nhds ⟨hμ_H, trivial, hh_in⟩)).of_le (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ (4 : ℕ))).comp _
        ((contDiffAt_const (c := μ)).prodMk (contDiffAt_id.prodMk (contDiffAt_const (c := h))))))
  have hZ_at := (ctx.ZM_cd μ hμ h hh).contDiffAt (isOpen_Ioo.mem_nhds hr)
  exact (hΦ_cd.comp r (contDiffAt_id.prodMk hZ_at)).fst.contDiffWithinAt

private lemma p_step_bd (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c, ∀ r ∈ Icc (-R₀ - 1) (R₀ + 1),
    |ctx.p_step μ h r - (r + h * A.k_loc μ)| ≤ ctx.C_p * h ^ 2 := by
  intro μ hμ h hh r hr
  have hr2 : r ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have hμ_H := ball_subset_ball ctx.hδ_H hμ
  have hbx := ((ctx.flow_approx_side true μ hμ h hh r hr2 (ctx.ZM_star μ h r) (ctx.ZM_spec μ hμ h hh r hr2).1).1 0 (Nat.zero_le _))
  have hc0 := ctx.S.fwd_c0 μ hμ_H h ⟨by linarith only [hh.1, ctx.S.hh_H], ctx.hh_le_S h hh⟩
    (r, ctx.Z_star μ h r, ctx.M_star μ h r) hbx.2.1 hbx.2.2.1 (by rw [← ctx.hk₀_eq]; exact hbx.2.2.2.1)
  rw [abs_of_pos hh.1] at hc0
  have h1 : |(ctx.S.H_fwd μ h (r, ctx.Z_star μ h r, ctx.M_star μ h r)).1 - ctx.M_star μ h r| ≤ ctx.S.C_H * h :=
    (norm_fst_le _).trans hc0
  have h2 : |ctx.M_star μ h r - A.k_loc μ| ≤ ctx.C_lin * h := (ctx.ZM_bd μ hμ h hh r hr2).2
  have h3 : |(ctx.S.H_fwd μ h (r, ctx.Z_star μ h r, ctx.M_star μ h r)).1 - A.k_loc μ| ≤ (ctx.S.C_H + ctx.C_lin) * h := by
    have := abs_sub_le (ctx.S.H_fwd μ h (r, ctx.Z_star μ h r, ctx.M_star μ h r)).1 (ctx.M_star μ h r) (A.k_loc μ)
    linarith only [this, h1, h2]
  have heq : ctx.p_step μ h r - (r + h * A.k_loc μ) =
      h * ((ctx.S.H_fwd μ h (r, ctx.Z_star μ h r, ctx.M_star μ h r)).1 - A.k_loc μ) := by
    dsimp only [CentralCtx.p_step, CentralCtx.Φ_fwd]
    rw [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  rw [heq, abs_mul, abs_of_pos hh.1]
  have hLW1 : 1 ≤ ctx.L_W := by
    rw [ctx.hL_W_eq]
    have hp_nn : 0 ≤ ctx.p_abs_hi := le_trans (abs_nonneg _) (ctx.hp_bds μ hμ).1
    have hRn_nn : 0 ≤ ctx.R_norm := by rw [ctx.hR_norm_eq]; linarith only [ctx.hR_big, abs_nonneg ctx.k₀, ctx.hr_M]
    linarith only [hp_nn, hRn_nn, ctx.hM_W_f_nn]
  calc h * |(ctx.S.H_fwd μ h (r, ctx.Z_star μ h r, ctx.M_star μ h r)).1 - A.k_loc μ|
      ≤ h * ((ctx.S.C_H + ctx.C_lin) * h) := mul_le_mul_of_nonneg_left h3 hh.1.le
    _ = (ctx.S.C_H + ctx.C_lin) * h ^ 2 := by ring
    _ ≤ ctx.C_p * h ^ 2 := mul_le_mul_of_nonneg_right (by rw [ctx.hC_p_eq]; nlinarith only [hLW1, ctx.hC_lin]) (sq_nonneg h)

private lemma p_step_deriv (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c, ∀ r ∈ Icc (-R₀ - 1) (R₀ + 1),
    1 / 2 ≤ deriv (ctx.p_step μ h) r ∧ deriv (ctx.p_step μ h) r ≤ 3 / 2 := by
  intro μ hμ h hh r hr
  have hr2 : r ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have hr_o : r ∈ Ioo (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have hμ_H := ball_subset_ball ctx.hδ_H hμ
  have hs := ctx.ZM_spec μ hμ h hh r hr2
  have hbx := ((ctx.flow_approx_side true μ hμ h hh r hr2 (ctx.ZM_star μ h r) hs.1).1 0 (Nat.zero_le _))
  let F_pair : Three → Plane := fun Y => (ctx.F_L μ h Y, ctx.F_R μ h Y)
  have hF_d : DifferentiableAt ℝ F_pair (r, ctx.Z_star μ h r, ctx.M_star μ h r) :=
    (ctx.F_cd μ hμ h hh r hr2 (ctx.ZM_star μ h r) hs.1).differentiableAt (by norm_num)
  have hZ_d : HasDerivAt (ctx.ZM_star μ h) (deriv (ctx.ZM_star μ h) r) r :=
    (((ctx.ZM_cd μ hμ h hh).contDiffAt (isOpen_Ioo.mem_nhds hr_o)).differentiableAt (by norm_num)).hasDerivAt
  have hzero_d : HasDerivAt (fun s => F_pair (s, (ctx.ZM_star μ h s).1, (ctx.ZM_star μ h s).2)) 0 r :=
    (hasDerivAt_const r (0 : Plane)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr_o) fun s hs' => by
        have hss := ctx.ZM_spec μ hμ h hh s ⟨hs'.1.le, hs'.2.le⟩
        exact Prod.ext hss.2.1 hss.2.2.1)
  have hcomp_d : HasDerivAt (fun s => F_pair (s, (ctx.ZM_star μ h s).1, (ctx.ZM_star μ h s).2))
      (fderiv ℝ F_pair (r, ctx.Z_star μ h r, ctx.M_star μ h r) (1, (deriv (ctx.ZM_star μ h) r).1, (deriv (ctx.ZM_star μ h) r).2)) r :=
    hF_d.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk hZ_d)
  have heq_0 := hcomp_d.unique hzero_d
  have hsp : ((1 : ℝ), (deriv (ctx.ZM_star μ h) r).1, (deriv (ctx.ZM_star μ h) r).2) =
      (1, 0, 0) + (0, (deriv (ctx.ZM_star μ h) r).1, (deriv (ctx.ZM_star μ h) r).2) := by ext <;> simp
  rw [hsp, map_add] at heq_0
  let J_ZM : Plane →L[ℝ] Plane := fderiv ℝ (fun p : Plane => F_pair (r, p.1, p.2)) (ctx.ZM_star μ h r)
  have hJ_eq_ZM : J_ZM (deriv (ctx.ZM_star μ h) r) = -(fderiv ℝ F_pair (r, ctx.Z_star μ h r, ctx.M_star μ h r) (1, 0, 0)) := by
    have hin : HasFDerivAt (fun p : Plane => (r, p.1, p.2))
        ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) (ctx.ZM_star μ h r) :=
      (hasFDerivAt_const r _).prodMk (hasFDerivAt_id _)
    have hcmp := congrArg (fun T : Plane →L[ℝ] Plane => T (deriv (ctx.ZM_star μ h) r))
      (hF_d.hasFDerivAt.comp (ctx.ZM_star μ h r) hin).fderiv
    change J_ZM (deriv (ctx.ZM_star μ h) r) =
      fderiv ℝ F_pair (r, ctx.Z_star μ h r, ctx.M_star μ h r) (0, (deriv (ctx.ZM_star μ h) r).1, (deriv (ctx.ZM_star μ h) r).2) at hcmp
    rw [hcmp]; exact eq_neg_of_add_eq_zero_right heq_0
  -- Bound `‖J_ZM⁻¹‖ ≤ 2 * ctx.C_inv` using `banach_2d_implicit`'s Jacobian perturbation.
  have hN := ctx.N_bds μ hμ h hh
  obtain ⟨J_eq, hJ_eq, hJ_n⟩ := ctx.hJ0_unif μ hμ r hr2 ((ctx.N_step μ h : ℝ) * h) hN.2.2.2.1 ((ctx.N_step μ h : ℝ) * h) hN.2.2.2.1
  have hJ_near : ‖J_ZM - (J_eq : Plane →L[ℝ] Plane)‖ ≤ 1 / (2 * ctx.C_inv) := by
    rw [hJ_eq]; exact ctx.F_jac_close μ hμ h hh r hr2 (ctx.ZM_star μ h r) hs.1
  have hZ'_le_J : ‖deriv (ctx.ZM_star μ h) r‖ ≤ 2 * ctx.C_inv * ‖fderiv ℝ F_pair (r, ctx.Z_star μ h r, ctx.M_star μ h r) (1, 0, 0)‖ := by
    have hv_eq : deriv (ctx.ZM_star μ h) r =
        (ContinuousLinearMap.id ℝ Plane - (J_eq.symm : Plane →L[ℝ] Plane).comp J_ZM) (deriv (ctx.ZM_star μ h) r) +
        J_eq.symm (J_ZM (deriv (ctx.ZM_star μ h) r)) := by simp [ContinuousLinearMap.comp_apply]
    have hM_n : ‖ContinuousLinearMap.id ℝ Plane - (J_eq.symm : Plane →L[ℝ] Plane).comp J_ZM‖ ≤ 1 / 2 := by
      have h : ContinuousLinearMap.id ℝ Plane - (J_eq.symm : Plane →L[ℝ] Plane).comp J_ZM =
          -((J_eq.symm : Plane →L[ℝ] Plane).comp (J_ZM - (J_eq : Plane →L[ℝ] Plane))) := by
        apply ContinuousLinearMap.ext; intro v; simp [ContinuousLinearMap.comp_apply]
      rw [h, norm_neg]
      calc _ ≤ ‖(J_eq.symm : Plane →L[ℝ] Plane)‖ * ‖J_ZM - (J_eq : Plane →L[ℝ] Plane)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ctx.C_inv * (1 / (2 * ctx.C_inv)) := mul_le_mul hJ_n hJ_near (norm_nonneg _) ctx.hC_inv.le
        _ = 1 / 2 := by field_simp [ctx.hC_inv.ne']
    have htri : ‖deriv (ctx.ZM_star μ h) r‖ ≤ (1 / 2) * ‖deriv (ctx.ZM_star μ h) r‖ +
        ctx.C_inv * ‖J_ZM (deriv (ctx.ZM_star μ h) r)‖ := by
      conv_lhs => rw [hv_eq]
      exact (norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hM_n (norm_nonneg _)))
        (((J_eq.symm : Plane →L[ℝ] Plane).le_opNorm _).trans (mul_le_mul_of_nonneg_right hJ_n (norm_nonneg _))))
    rw [hJ_eq_ZM, norm_neg] at htri
    linarith only [htri]
  -- Bound `‖fderiv F_pair (r, ctx.ZM_star r) (1, 0, 0)‖ ≤ ctx.M_dF`.
  have hF_r_bd : ‖fderiv ℝ F_pair (r, ctx.Z_star μ h r, ctx.M_star μ h r) (1, 0, 0)‖ ≤ ctx.M_dF := by
    have hside_r : ∀ pos : Bool,
        ‖fderiv ℝ (if pos then ctx.F_R μ h else ctx.F_L μ h) (r, ctx.Z_star μ h r, ctx.M_star μ h r)‖ ≤
          (2 + ctx.M_m) * (ctx.M_dW + 1) := by
      intro pos
      have hμ_a := ball_subset_ball ctx.hδ_a hμ
      have hμ_g := ball_subset_ball ctx.hδ_g hμ
      have happrox := ctx.flow_approx_side pos μ hμ h hh r hr2 (ctx.ZM_star μ h r) hs.1
      have hend := ctx.end_side pos μ hμ h hh r hr2 (ctx.ZM_star μ h r) hs.1
      have hbox_N := happrox.1 (ctx.N_step μ h) le_rfl
      let sgn := sideSgn pos
      let ξ := if pos then G.ξ_R else G.ξ_L
      let θb := if pos then G.θbar_R μ else G.θbar_L μ
      let ϑ := if pos then G.ϑ_R μ else G.ϑ_L μ
      let ΦN := (if pos then ctx.Φ_fwd μ h else ctx.Φ_inv μ h)^[ctx.N_step μ h]
      let p3 := (r, ctx.Z_star μ h r, ctx.M_star μ h r)
      let mEx : Three → ℝ := fun Q => A.m0 μ (Q.2.1 / Q.1) + ϑ (yCoord sgn h ξ Q)
      let mLm : Three → ℝ := fun Q => mLim (A.aCoef μ) (e (A.a μ)) ξ θb Q.1 Q.2.1
      have ht_lim : sgn * (ctx.N_step μ h : ℝ) * h ∈ Icc (-ctx.T_lim) ctx.T_lim := by
        have habs : |sgn * (ctx.N_step μ h : ℝ) * h| ≤ (ctx.N_step μ h : ℝ) * h := by
          cases pos <;> simp [sgn, sideSgn, abs_of_pos hh.1]
        exact ⟨by linarith only [(abs_le.mp habs).1, hN.2.2.2.2.2.2.trans ctx.hT_max_le_lim], (abs_le.mp habs).2.trans (hN.2.2.2.2.2.2.trans ctx.hT_max_le_lim)⟩
      have hΦ_n : ‖fderiv ℝ ΦN p3‖ ≤ ctx.M_dW + 1 := by
        have hp3_in : p3 ∈ ball (r, A.u0 μ * r, A.k_loc μ) (ctx.r_flow / 4) := by
          rw [mem_ball, dist_eq_norm]
          have hd : ‖ctx.ZM_star μ h r - (A.u0 μ * r, A.k_loc μ)‖ ≤ ctx.r_b := by simpa [dist_eq_norm] using hs.1
          have hsp : p3 - (r, A.u0 μ * r, A.k_loc μ) = (0, ctx.Z_star μ h r - A.u0 μ * r, ctx.M_star μ h r - A.k_loc μ) := by
            ext <;> simp [p3]
          rw [hsp]; exact (max_le (by simp; exact ctx.hr_b.le) hd).trans_lt (by linarith only [ctx.hrb_flow, ctx.hr_flow])
        obtain ⟨hp_cl, hY_cl, _, _⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr2) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) p3 hp3_in
        have hφ_n := (ctx.hφ_bds _ ht_lim r (ctx.mem_R_seg hr2) _ hp_cl _ hY_cl).2.1
        have htri := norm_sub_norm_le (fderiv ℝ ΦN p3) (fderiv ℝ (ctx.φ_W (sgn * (ctx.N_step μ h : ℝ) * h) (limParamOf A μ)) p3)
        have herr : ‖fderiv ℝ ΦN p3 - fderiv ℝ (ctx.φ_W (sgn * (ctx.N_step μ h : ℝ) * h) (limParamOf A μ)) p3‖ ≤ ctx.E_c1_const * h :=
          happrox.2.2
        linarith only [htri, herr, hφ_n, ctx.hh_E1_1 h hh]
      have hW_x : 1 ≤ sgn * (ΦN p3).1 := by
        have hΦ : ΦN p3 = (if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3 := by cases pos <;> rfl
        rw [hΦ]
        have h1 : ctx.T_cut + 1 ≤ sideSgn pos * ((if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3).1 := hend.1
        linarith only [h1, ctx.hT_cut_pos]
      have hW_u : |(ΦN p3).2.1 / (ΦN p3).1| ≤ ctx.u_abs_hi := by
        have hΦ : ΦN p3 = (if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3 := by cases pos <;> rfl
        rw [hΦ]
        have hb := ctx.hμ_bds μ hμ
        have hu_a : |A.u0 μ| ≤ ctx.u_abs_hi - G.r_u := by
          have h1 := abs_sub_abs_le_abs_sub (A.u0 μ) ctx.u₀
          have h2 := hb.2.2.2.2.2.2.1.trans (min_le_left _ _)
          rw [ctx.hu_abs_hi_eq]; linarith only [h1, h2]
        have h2 := abs_sub_abs_le_abs_sub (((if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3).2.1 /
          ((if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3).1) (A.u0 μ)
        have h3 : |((if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3).2.1 /
            ((if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3).1 - A.u0 μ| ≤ G.r_u / 4 := hend.2.2.2
        linarith only [h2, hu_a, h3, G.hr_u]
      have hmLm_n : ‖fderiv ℝ mLm (ΦN p3)‖ ≤ ctx.M_m := by
        have h := side_mLim_fderiv_lip_unif A I G pos hμ_g (ctx.hμ_bds μ hμ).2.2.2.2.1.2 ctx.hu_abs_hi_nn
          (ΦN p3) (ΦN p3) hW_x hW_x hW_u hW_u
        cases pos <;> [exact h.1.trans ctx.hM_m_L; exact h.1.trans ctx.hM_m_R]
      have hθ_cd : ContDiff ℝ 2 θb := by
        cases pos
        · dsimp [θb]; rw [G.θbar_L_eq μ, G.hξ_L_eq]; exact (G.E_L.θbar_cdb μ (ball_subset_ball G.hδ_L hμ_g)).contDiff.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ))
        · dsimp [θb]; rw [G.θbar_R_eq μ, G.hξ_R_eq]; exact (G.E_R.θbar_cdb μ (ball_subset_ball G.hδ_R hμ_g)).contDiff.of_le (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ))
      have hW_eq : ΦN p3 = (if pos then ctx.Ψ_R μ h else ctx.Ψ_L μ h) p3 := by cases pos <;> rfl
      have hpos_d : 0 < sgn * h * (ΦN p3).1 := by
        rw [show sgn * h * (ΦN p3).1 = h * (sgn * (ΦN p3).1) by ring]
        exact mul_pos hh.1 (by linarith only [hW_x])
      have hE_p : 0 < 1 / (ξ * (ΦN p3).1 ^ 2) := by
        rw [hW_eq]; exact lt_of_lt_of_le ctx.hc_E hend.2.2.1.1
      have hopen : IsOpen (univ ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) : Set Three) :=
        isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)
      have hϑ_diff : DifferentiableAt ℝ (fun z : Three => ϑ z - θb (z.2.1, z.2.2)) (yCoord sgn h ξ (ΦN p3)) := by
        have hmem : yCoord sgn h ξ (ΦN p3) ∈ univ ×ˢ (Ioi (0 : ℝ) ×ˢ univ) := ⟨trivial, hE_p, trivial⟩
        have hd1 : DifferentiableAt ℝ ϑ (yCoord sgn h ξ (ΦN p3)) := by
          cases pos
          · exact ((G.L_cd μ hμ_g).differentiableOn (by norm_num) _ hmem).differentiableAt (hopen.mem_nhds hmem)
          · exact ((G.R_cd μ hμ_g).differentiableOn (by norm_num) _ hmem).differentiableAt (hopen.mem_nhds hmem)
        exact hd1.sub ((hθ_cd.differentiable (by norm_num) _).comp _ (differentiableAt_snd.fst.prodMk differentiableAt_snd.snd))
      have hξ_p : 0 < ξ := by cases pos <;> [exact G.hξ_L; exact G.hξ_R]
      have hsgn : |sgn| = 1 := by cases pos <;> simp [sgn, sideSgn]
      have hmEx_d := (mExact_contDiffAt A I G pos hμ_a hμ_g hh.1 (by linarith only [hW_x])).differentiableAt (by norm_num)
      have hmLm_d : DifferentiableAt ℝ mLm (ΦN p3) := by
        have hne : (ΦN p3).1 ≠ 0 := fun h0 => by
          have : sgn * (ΦN p3).1 = 0 := by rw [h0, mul_zero]
          linarith only [this, hW_x]
        exact differentiableAt_mLim hξ_p hne hθ_cd
      have hfd_diff : ‖fderiv ℝ mEx (ΦN p3) - fderiv ℝ mLm (ΦN p3)‖ ≤
          max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * (max ctx.K_g_L ctx.K_g_R + 1) * Real.sqrt h := by
        have hfd_y := yCoord_hasFDerivAt hsgn hh.1 hξ_p (by linarith only [hW_x] : 0 < sgn * (ΦN p3).1)
        have hdiff_eq : ∀ Q : Three, mEx Q - mLm Q =
            ϑ (yCoord sgn h ξ Q) - θb ((yCoord sgn h ξ Q).2.1, (yCoord sgn h ξ Q).2.2) := fun Q => by
          dsimp only [mEx, mLm, mLim, yCoord]; rw [A.m0_eq_aCoef_sub hμ_a]; ring
        have hsub_d : HasFDerivAt (fun Q : Three => mEx Q - mLm Q)
            ((fderiv ℝ (fun z : Three => ϑ z - θb (z.2.1, z.2.2)) (yCoord sgn h ξ (ΦN p3))).comp
              (fderiv ℝ (yCoord sgn h ξ) (ΦN p3))) (ΦN p3) := by
          have hc := hϑ_diff.hasFDerivAt.comp (ΦN p3) hfd_y
          rw [← hfd_y.fderiv] at hc
          exact hc.congr_of_eventuallyEq (Eventually.of_forall hdiff_eq)
        have hfd_s : fderiv ℝ mEx (ΦN p3) - fderiv ℝ mLm (ΦN p3) = fderiv ℝ (fun Q => mEx Q - mLm Q) (ΦN p3) :=
          (hmEx_d.hasFDerivAt.sub hmLm_d.hasFDerivAt).fderiv.symm
        have hy_log : (yCoord sgn h ξ (ΦN p3)).1 ≤ Real.log (G.d₀ / 2) :=
          Real.log_le_log hpos_d (by rw [hW_eq]; exact hend.2.1)
        have hy_E : (yCoord sgn h ξ (ΦN p3)).2.1 ∈ Icc ctx.c_E (1 / 2) := by
          rw [hW_eq]; exact hend.2.2.1
        have hy_exp : Real.exp (yCoord sgn h ξ (ΦN p3)).1 = sgn * h * (ΦN p3).1 := Real.exp_log hpos_d
        have hc1_bd : ‖fderiv ℝ (fun z : Three => ϑ z - θb (z.2.1, z.2.2)) (yCoord sgn h ξ (ΦN p3))‖ ≤
            max ctx.C_1L ctx.C_1R * Real.sqrt (sgn * h * (ΦN p3).1) := by
          cases pos
          · have h0 := ctx.hL_c1 μ hμ_g (yCoord (-1) h G.ξ_L (ΦN p3)) hy_log hy_E
            have he : Real.exp (yCoord (-1) h G.ξ_L (ΦN p3)).1 = (-1) * h * (ΦN p3).1 := hy_exp
            rw [he] at h0
            exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
          · have h0 := ctx.hR_c1 μ hμ_g (yCoord 1 h G.ξ_R (ΦN p3)) hy_log hy_E
            have he : Real.exp (yCoord 1 h G.ξ_R (ΦN p3)).1 = 1 * h * (ΦN p3).1 := hy_exp
            rw [he] at h0
            exact h0.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
        have hK_le : 1 + 2 / ξ + ctx.u_abs_hi + 1 ≤ max ctx.K_g_L ctx.K_g_R + 1 := by
          cases pos
          · dsimp [ξ]; have := le_max_left ctx.K_g_L ctx.K_g_R; rw [ctx.hK_g_L_eq] at this ⊢; linarith only [this]
          · dsimp [ξ]; have := le_max_right ctx.K_g_L ctx.K_g_R; rw [ctx.hK_g_R_eq] at this ⊢; linarith only [this]
        have hd_le_Rb : sgn * h * (ΦN p3).1 ≤ ctx.R_big * h := by
          have : sgn * (ΦN p3).1 ≤ ctx.R_big := (le_abs_self _).trans (by rw [abs_mul, hsgn, one_mul]; exact hbox_N.2.1)
          calc sgn * h * (ΦN p3).1 = (sgn * (ΦN p3).1) * h := by ring
            _ ≤ ctx.R_big * h := mul_le_mul_of_nonneg_right this hh.1.le
        have hsq_le : Real.sqrt (sgn * h * (ΦN p3).1) ≤ Real.sqrt ctx.R_big * Real.sqrt h := by
          rw [← Real.sqrt_mul ctx.hR_big.le]; exact Real.sqrt_le_sqrt hd_le_Rb
        rw [hfd_s, hsub_d.fderiv]
        have hC_m_nn : 0 ≤ max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * Real.sqrt h :=
          mul_nonneg (mul_nonneg (le_trans ctx.hC_1L.le (le_max_left _ _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        have hK_l_nn : 0 ≤ 1 + 2 / ξ + ctx.u_abs_hi + 1 := by
          linarith only [div_nonneg two_pos.le hξ_p.le, ctx.hu_abs_hi_nn]
        have h1 : max ctx.C_1L ctx.C_1R * Real.sqrt (sgn * h * (ΦN p3).1) ≤
            max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * Real.sqrt h :=
          (mul_le_mul_of_nonneg_left hsq_le (le_trans ctx.hC_1L.le (le_max_left _ _))).trans_eq (by ring)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul (hc1_bd.trans h1)
            ((yCoord_fderiv_norm_le hsgn hh.1 hξ_p le_rfl ctx.hu_abs_hi_nn hW_x hW_u).trans hK_le)
            (norm_nonneg _) hC_m_nn).trans_eq (by ring))
      have hπ_n : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simpa [one_mul] using (norm_snd_le v.2).trans (norm_snd_le v)
      have hf_d : HasFDerivAt (if pos then ctx.F_R μ h else ctx.F_L μ h)
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
            fderiv ℝ mEx (ΦN p3)).comp (fderiv ℝ ΦN p3)) p3 := by
        have heq : (if pos then ctx.F_R μ h else ctx.F_L μ h) = fun Q => (ΦN Q).2.2 - mEx (ΦN Q) := by
          cases pos <;> rfl
        rw [heq]
        exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp p3
          happrox.2.1.hasFDerivAt |>.sub (hmEx_d.hasFDerivAt.comp p3 happrox.2.1.hasFDerivAt)).congr_fderiv
          (by apply ContinuousLinearMap.ext; intro v
              simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.coe_snd']; rfl)
      rw [hf_d.fderiv]
      have hmEx_n : ‖fderiv ℝ mEx (ΦN p3)‖ ≤ ctx.M_m + 1 := by
        have h1 := norm_sub_norm_le (fderiv ℝ mEx (ΦN p3)) (fderiv ℝ mLm (ΦN p3))
        have hK_nn : 0 ≤ max ctx.K_g_L ctx.K_g_R + 1 := by
          have hKL : 0 ≤ ctx.K_g_L := by rw [ctx.hK_g_L_eq]; linarith only [div_nonneg two_pos.le G.hξ_L.le, ctx.hu_abs_hi_nn]
          linarith only [hKL, le_max_left ctx.K_g_L ctx.K_g_R]
        have h2 : max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * (max ctx.K_g_L ctx.K_g_R + 1) ≤ ctx.K_sqrt_jac := by
          have hM1 : 1 ≤ ctx.M_dW + 1 := by linarith only [ctx.hM_dW]
          have hp : 0 ≤ max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * (max ctx.K_g_L ctx.K_g_R + 1) :=
            mul_nonneg (mul_nonneg (le_trans ctx.hC_1L.le (le_max_left _ _)) (Real.sqrt_nonneg _)) hK_nn
          calc _ = 1 * (max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * (max ctx.K_g_L ctx.K_g_R + 1)) := by ring
            _ ≤ (ctx.M_dW + 1) * (max ctx.C_1L ctx.C_1R * Real.sqrt ctx.R_big * (max ctx.K_g_L ctx.K_g_R + 1)) :=
                mul_le_mul_of_nonneg_right hM1 hp
            _ ≤ ctx.K_sqrt_jac := by rw [ctx.hK_sqrt_jac_eq]; linarith only []
        have h3 := (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg h)).trans (ctx.hh_sq_1 h hh)
        linarith only [h1, hfd_diff, hmLm_n, h3]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ((norm_sub_le _ _).trans ((add_le_add hπ_n hmEx_n).trans_eq (by ring : 1 + (ctx.M_m + 1) = 2 + ctx.M_m)))
          hΦ_n (norm_nonneg _) (by linarith only [ctx.hM_m_pos]))
    have h100 : ‖((1 : ℝ), (0 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [h100, mul_one]
      have hF_fd : fderiv ℝ F_pair (r, ctx.Z_star μ h r, ctx.M_star μ h r) =
          (fderiv ℝ (ctx.F_L μ h) (r, ctx.Z_star μ h r, ctx.M_star μ h r)).prod
          (fderiv ℝ (ctx.F_R μ h) (r, ctx.Z_star μ h r, ctx.M_star μ h r)) :=
        (hF_d.fst.hasFDerivAt.prodMk hF_d.snd.hasFDerivAt).fderiv
      have hle_M : (2 + ctx.M_m) * (ctx.M_dW + 1) ≤ ctx.M_dF := by
        rw [ctx.hM_dF_eq]; linarith only []
      rw [hF_fd]
      exact pair_clm_opNorm_le ctx.hM_dF.le ((hside_r false).trans hle_M) ((hside_r true).trans hle_M))
  -- Finish `p_step_deriv` from `hZ'_le_J` and `ctx.S.fwd_b1`.
  have hZ'_bd : ‖deriv (ctx.ZM_star μ h) r‖ ≤ 2 * ctx.C_inv * ctx.M_dF :=
    hZ'_le_J.trans (mul_le_mul_of_nonneg_left hF_r_bd (by linarith only [ctx.hC_inv]))
  have hμ_H' := ball_subset_ball ctx.hδ_H hμ
  have hh_in : h ∈ Ioo (-ctx.S.h_H) ctx.S.h_H := ⟨by linarith only [hh.1, ctx.S.hh_H], by linarith only [ctx.hh_le_S h hh, ctx.S.hh_H]⟩
  have hopen : IsOpen (ball μ₀ ctx.S.δ_H ×ˢ ((univ : Set Three) ×ˢ Ioo (-ctx.S.h_H) ctx.S.h_H)) :=
    isOpen_ball.prod (isOpen_univ.prod isOpen_Ioo)
  have hH_d : DifferentiableAt ℝ (ctx.S.H_fwd μ h) (r, ctx.Z_star μ h r, ctx.M_star μ h r) :=
    ((ctx.S.fwd_cd.contDiffAt (hopen.mem_nhds ⟨hμ_H', trivial, hh_in⟩)).comp _
      ((contDiffAt_const (c := μ)).prodMk (contDiffAt_id.prodMk (contDiffAt_const (c := h))))).differentiableAt (by norm_num)
  have hp_d : HasDerivAt (ctx.p_step μ h)
      (1 + h * (fderiv ℝ (ctx.S.H_fwd μ h) (r, ctx.Z_star μ h r, ctx.M_star μ h r)
        (1, (deriv (ctx.ZM_star μ h) r).1, (deriv (ctx.ZM_star μ h) r).2)).1) r := by
    have hcomp := hH_d.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk hZ_d)
    exact (hasDerivAt_id' r).add (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt r hcomp).const_mul h)
  rw [hp_d.deriv]
  have hv_n : ‖((1 : ℝ), (deriv (ctx.ZM_star μ h) r).1, (deriv (ctx.ZM_star μ h) r).2)‖ ≤ 1 + 2 * ctx.C_inv * ctx.M_dF :=
    max_le (by change |(1 : ℝ)| ≤ 1 + 2 * ctx.C_inv * ctx.M_dF; rw [abs_one]; linarith only [mul_nonneg (by linarith only [ctx.hC_inv] : 0 ≤ 2 * ctx.C_inv) ctx.hM_dF.le])
      (hZ'_bd.trans (by linarith only []))
  have hH_b1 := ctx.S.fwd_b1 μ hμ_H' h ⟨by linarith only [hh.1, ctx.S.hh_H], ctx.hh_le_S h hh⟩
    (r, ctx.Z_star μ h r, ctx.M_star μ h r) hbx.2.1 hbx.2.2.1 (by rw [← ctx.hk₀_eq]; exact hbx.2.2.2.1)
  have herr_p : |h * (fderiv ℝ (ctx.S.H_fwd μ h) (r, ctx.Z_star μ h r, ctx.M_star μ h r)
      (1, (deriv (ctx.ZM_star μ h) r).1, (deriv (ctx.ZM_star μ h) r).2)).1| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hh.1]
    calc h * |(fderiv ℝ (ctx.S.H_fwd μ h) _ _).1|
        ≤ h * (ctx.S.C_H * (1 + 2 * ctx.C_inv * ctx.M_dF)) :=
          mul_le_mul_of_nonneg_left ((norm_fst_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hH_b1 hv_n (norm_nonneg _) ctx.S.hC_H.le))) hh.1.le
      _ = h * ctx.S.C_H * (1 + 2 * ctx.C_inv * ctx.M_dF) := by ring
      _ ≤ 1 / 2 := ctx.hh_pder h hh
  exact ⟨by linarith only [(abs_le.mp herr_p).1], by linarith only [(abs_le.mp herr_p).2]⟩

private lemma scale_step_fwd (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c, ∀ Y,
    |Y.1| ≤ ctx.R_big → |Y.2.1| ≤ ctx.R_big → |Y.2.2 - ctx.k₀| ≤ ctx.r_M →
    (A.a μ).s.step (h ^ 2) (fromHeight (A.a μ) (h ^ 2) (scaleH h Y)) =
      fromHeight (A.a μ) (h ^ 2) (scaleH h (ctx.Φ_fwd μ h Y)) := by
  intro μ hμ h hh Y h1 h2 h3
  have hb := ctx.hμ_bds μ hμ
  have hε : h ^ 2 ∈ Ioo 0 A.ε_a := ⟨sq_pos_of_pos hh.1,
    ((pow_lt_pow_left₀ hh.2 hh.1.le (by norm_num : 2 ≠ 0)).trans_le ctx.hh_sq).trans_le I.hε_le⟩
  have hbox := fromHeight_scaleH_in_box A ctx.hR_big ctx.hr_M ctx.hM_off hh.1 (ctx.hh_r_box h hh)
    (by rw [← ctx.hk₀_eq]; exact ctx.hh_y_box h hh)
    hb.2.2.2.2.2.2.2.2 h1 h2 (by rw [← ctx.hk₀_eq]; exact h3)
  have hstep := A.step_fromHeight_eq (ball_subset_ball ctx.hδ_a hμ) hε hbox
  have hfeq := (ctx.S.fwd_eq μ (ball_subset_ball ctx.hδ_H hμ) h
    ⟨hh.1, by linarith only [ctx.hh_le_S h hh, ctx.S.hh_H]⟩ Y h1 h2 (by rw [← ctx.hk₀_eq]; exact h3)).2.2
  rw [hstep, hfeq]; rfl

private lemma scale_step_inv (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c, ∀ Y,
    |Y.1| ≤ ctx.R_big → |Y.2.1| ≤ ctx.R_big → |Y.2.2 - ctx.k₀| ≤ ctx.r_M →
    I.Gh μ (h ^ 2) (scaleH h Y) = scaleH h (ctx.Φ_inv μ h Y) := fun μ hμ h hh Y h1 h2 h3 =>
  (ctx.S.inv_eq μ (ball_subset_ball ctx.hδ_H hμ) h
    ⟨hh.1, by linarith only [ctx.hh_le_S h hh, ctx.S.hh_H]⟩ Y h1 h2 (by rw [← ctx.hk₀_eq]; exact h3)).2

private lemma star_iter (ctx : CentralCtx A I G R₀) : ∀ (pos : Bool) (μ : Λ), μ ∈ ball μ₀ ctx.δ_c → ∀ h ∈ Ioo 0 ctx.h_c,
    ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2), ∀ n ≤ ctx.N_step μ h,
    let sgn := sideSgn pos
    let Y := (if pos then ctx.Φ_fwd μ h else ctx.Φ_inv μ h)^[n] (r, ctx.Z_star μ h r, ctx.M_star μ h r)
    |Y.1 - (r + sgn * A.k_loc μ * (n : ℝ) * h)| ≤ ctx.C_end * h ∧
    |Y.2.1 - A.u0 μ * Y.1| ≤ ctx.C_end * h ∧
    |Y.2.2 - A.k_loc μ| ≤ ctx.C_end * h := by
  intro pos μ hμ h hh r hr n hn sgn Y
  have hb := ctx.hμ_bds μ hμ
  have hN := ctx.N_bds μ hμ h hh
  have happrox := (ctx.flow_approx_side pos μ hμ h hh r hr (ctx.ZM_star μ h r) (ctx.ZM_spec μ hμ h hh r hr).1).1 n hn
  have hτ_le_lim : (n : ℝ) * h ≤ ctx.T_lim :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.1.le).trans (hN.2.2.2.2.2.2.trans ctx.hT_max_le_lim)
  have ht_lim : sgn * (n : ℝ) * h ∈ Icc (-ctx.T_lim) ctx.T_lim := by
    have habs : |sgn * (n : ℝ) * h| ≤ (n : ℝ) * h := by
      cases pos <;> simp [sgn, sideSgn, abs_of_pos hh.1]
    exact ⟨by linarith only [(abs_le.mp habs).1, hτ_le_lim], (abs_le.mp habs).2.trans hτ_le_lim⟩
  let W_lim : Three := (r + sgn * A.k_loc μ * (n : ℝ) * h,
    A.u0 μ * (r + sgn * A.k_loc μ * (n : ℝ) * h), A.k_loc μ)
  have hmv := (convex_closedBall (r, A.u0 μ * r, A.k_loc μ) ctx.r_b).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := ctx.φ_W (sgn * (n : ℝ) * h) (limParamOf A μ))
    (f' := fun Z => fderiv ℝ (ctx.φ_W (sgn * (n : ℝ) * h) (limParamOf A μ)) Z)
    (fun Z hZ => by
      have hZ_in : Z ∈ ball (r, A.u0 μ * r, A.k_loc μ) (ctx.r_flow / 4) :=
        closedBall_subset_ball (by linarith only [ctx.hrb_flow, ctx.hr_flow]) hZ
      obtain ⟨_, _, hpW, hZW⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Z hZ_in
      exact ((ctx.hφ_cd _ (ctx.hT_sub ht_lim) r (ctx.mem_R_seg hr) _ hpW Z hZW).comp Z
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)
        |>.hasFDerivAt.hasFDerivWithinAt)
    (fun Z hZ => by
      have hZ_in : Z ∈ ball (r, A.u0 μ * r, A.k_loc μ) (ctx.r_flow / 4) :=
        closedBall_subset_ball (by linarith only [ctx.hrb_flow, ctx.hr_flow]) hZ
      obtain ⟨hp_cl, hZ_cl, _, _⟩ := ctx.hball_in μ hμ r (ctx.mem_R_seg hr) (limParamOf A μ) (mem_ball_self (by have := ctx.hr_flow; positivity)) Z hZ_in
      exact (ctx.hφ_bds _ ht_lim r (ctx.mem_R_seg hr) _ hp_cl _ hZ_cl).2.1)
    (mem_closedBall_self ctx.hr_b.le)
    (by
      rw [mem_closedBall, dist_eq_norm]
      have hd : ‖ctx.ZM_star μ h r - (A.u0 μ * r, A.k_loc μ)‖ ≤ ctx.r_b := by
        simpa [dist_eq_norm] using (ctx.ZM_spec μ hμ h hh r hr).1
      have hsp : (r, ctx.Z_star μ h r, ctx.M_star μ h r) - (r, A.u0 μ * r, A.k_loc μ) =
          (0, ctx.Z_star μ h r - A.u0 μ * r, ctx.M_star μ h r - A.k_loc μ) := by ext <;> simp
      rw [hsp]; exact max_le (by simp; exact ctx.hr_b.le) hd)
  have hline_eq : ctx.φ_W (sgn * (n : ℝ) * h) (limParamOf A μ) (r, A.u0 μ * r, A.k_loc μ) = W_lim := by
    rw [ctx.hφ_line_μ μ hμ r (ctx.mem_R_seg hr) _ (Ioo_subset_Icc_self (ctx.hT_sub ht_lim))]; dsimp only [W_lim]; congr 1 <;> ring
  rw [hline_eq] at hmv
  have hzm := ctx.ZM_bd μ hμ h hh r hr
  have hd_st : ‖(r, ctx.Z_star μ h r, ctx.M_star μ h r) - (r, A.u0 μ * r, A.k_loc μ)‖ ≤ ctx.C_lin * h := by
    have hsp : (r, ctx.Z_star μ h r, ctx.M_star μ h r) - (r, A.u0 μ * r, A.k_loc μ) =
        (0, ctx.Z_star μ h r - A.u0 μ * r, ctx.M_star μ h r - A.k_loc μ) := by ext <;> simp
    rw [hsp]; exact max_le (by change |(0 : ℝ)| ≤ ctx.C_lin * h; rw [abs_zero]; exact mul_nonneg ctx.hC_lin.le hh.1.le) (max_le hzm.1 hzm.2)
  have htot : ‖Y - W_lim‖ ≤ (ctx.M_dW * ctx.C_lin + ctx.E_c0_const) * h := by
    calc ‖Y - W_lim‖ ≤ ‖Y - ctx.φ_W (sgn * (n : ℝ) * h) (limParamOf A μ) (r, ctx.Z_star μ h r, ctx.M_star μ h r)‖ +
            ‖ctx.φ_W (sgn * (n : ℝ) * h) (limParamOf A μ) (r, ctx.Z_star μ h r, ctx.M_star μ h r) - W_lim‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ctx.E_c0_const * h + ctx.M_dW * (ctx.C_lin * h) :=
          add_le_add happrox.1 (hmv.trans (mul_le_mul_of_nonneg_left hd_st ctx.hM_dW.le))
      _ = (ctx.M_dW * ctx.C_lin + ctx.E_c0_const) * h := by ring
  have he1 : |Y.1 - W_lim.1| ≤ (ctx.M_dW * ctx.C_lin + ctx.E_c0_const) * h := (norm_fst_le _).trans htot
  have he2 : |Y.2.1 - A.u0 μ * W_lim.1| ≤ (ctx.M_dW * ctx.C_lin + ctx.E_c0_const) * h :=
    ((norm_fst_le _).trans (norm_snd_le _)).trans htot
  have he3 : |Y.2.2 - A.k_loc μ| ≤ (ctx.M_dW * ctx.C_lin + ctx.E_c0_const) * h :=
    ((norm_snd_le _).trans (norm_snd_le _)).trans htot
  have hMC_nn : 0 ≤ ctx.M_dW * ctx.C_lin + ctx.E_c0_const :=
    add_nonneg (mul_nonneg ctx.hM_dW.le ctx.hC_lin.le) ctx.hE_c0_pos.le
  have hle_end : ctx.M_dW * ctx.C_lin + ctx.E_c0_const ≤ ctx.C_end := by
    rw [ctx.hC_end_eq]; nlinarith only [ctx.hu_abs_hi_nn, hMC_nn]
  refine ⟨he1.trans (mul_le_mul_of_nonneg_right hle_end hh.1.le), ?_,
    he3.trans (mul_le_mul_of_nonneg_right hle_end hh.1.le)⟩
  have hu_a : |A.u0 μ| ≤ ctx.u_abs_hi := by
    have h1 := abs_sub_abs_le_abs_sub (A.u0 μ) ctx.u₀
    have h2 := hb.2.2.2.2.2.2.1.trans (min_le_left _ _)
    rw [ctx.hu_abs_hi_eq]; linarith only [h1, h2, G.hr_u]
  have hsp : Y.2.1 - A.u0 μ * Y.1 = (Y.2.1 - A.u0 μ * W_lim.1) - A.u0 μ * (Y.1 - W_lim.1) := by ring
  rw [hsp]
  have hmul : |A.u0 μ| * |Y.1 - W_lim.1| ≤ ctx.u_abs_hi * ((ctx.M_dW * ctx.C_lin + ctx.E_c0_const) * h) :=
    mul_le_mul hu_a he1 (abs_nonneg _) ctx.hu_abs_hi_nn
  calc |(Y.2.1 - A.u0 μ * W_lim.1) - A.u0 μ * (Y.1 - W_lim.1)|
      ≤ |Y.2.1 - A.u0 μ * W_lim.1| + |A.u0 μ * (Y.1 - W_lim.1)| := abs_sub _ _
    _ = |Y.2.1 - A.u0 μ * W_lim.1| + |A.u0 μ| * |Y.1 - W_lim.1| := by rw [abs_mul]
    _ ≤ (ctx.M_dW * ctx.C_lin + ctx.E_c0_const) * h + ctx.u_abs_hi * ((ctx.M_dW * ctx.C_lin + ctx.E_c0_const) * h) := add_le_add he2 hmul
    _ = (1 + ctx.u_abs_hi) * ((ctx.M_dW * ctx.C_lin + ctx.E_c0_const) * h) := by ring
    _ ≤ ctx.C_end * h := by rw [ctx.hC_end_eq]; nlinarith only [hh.1]

private lemma step_curve (ctx : CentralCtx A I G R₀) : ∀ μ ∈ ball μ₀ ctx.δ_c, ∀ h ∈ Ioo 0 ctx.h_c, ∀ r ∈ Icc (-R₀ - 1) (R₀ + 1),
    (A.a μ).s.step (h ^ 2) (ctx.curve μ h r) = ctx.curve μ h (ctx.p_step μ h r) := by
  intro μ hμ h hh r hr
  have hb := ctx.hμ_bds μ hμ
  have hμ_a := ball_subset_ball ctx.hδ_a hμ
  have hμ_g := ball_subset_ball ctx.hδ_g hμ
  have hμ_inv := ball_subset_ball ctx.hδ_inv hμ
  have hr2 : r ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have hs := ctx.ZM_spec μ hμ h hh r hr2
  let Y := (r, ctx.Z_star μ h r, ctx.M_star μ h r)
  let Y' := ctx.Φ_fwd μ h Y
  have hY_bx := (ctx.flow_approx_side true μ hμ h hh r hr2 (ctx.ZM_star μ h r) hs.1).1 0 (Nat.zero_le _)
  have hY'_bx := (ctx.flow_approx_side true μ hμ h hh r hr2 (ctx.ZM_star μ h r) hs.1).1 1 (ctx.N_bds μ hμ h hh).1
  have hε_in : h ^ 2 ∈ Ioo (-I.ε_inv) I.ε_inv :=
    ⟨by linarith only [sq_pos_of_pos hh.1, I.hε_inv],
     (pow_lt_pow_left₀ hh.2 hh.1.le (by norm_num : 2 ≠ 0)).trans_le ctx.hh_sq⟩
  have hp_bd := ctx.p_step_bd μ hμ h hh r hr
  have hr'_in : Y'.1 ∈ Icc (-R₀ - 2) (R₀ + 2) := by
    have hk_h : A.k_loc μ * h ≤ 1 / 4 := by
      have := mul_le_mul hb.1.2 (ctx.hh_k_step h hh) hh.1.le (by linarith only [ctx.hk₀])
      have hcalc : (2 * ctx.k₀) * (1 / (4 * (2 * ctx.k₀))) = 1 / 4 := by field_simp [ctx.hk₀.ne']
      linarith only [this, hcalc]
    have hk_h' : h * A.k_loc μ ≤ 1 / 4 := by linarith only [hk_h, show h * A.k_loc μ = A.k_loc μ * h by ring]
    have hk_h_nn : 0 ≤ h * A.k_loc μ := mul_nonneg hh.1.le (by linarith only [ctx.hk₀, hb.1.1])
    have hcp_h := ctx.hh_cp_half h hh
    change ctx.p_step μ h r ∈ _
    exact ⟨by linarith only [(abs_le.mp hp_bd).1, hr.1, hk_h_nn, hcp_h],
           by linarith only [(abs_le.mp hp_bd).2, hr.2, hk_h', hcp_h]⟩
  -- Prove `ctx.F_L μ h Y' = 0` via `I.Gh_Fh`, `G.L_surj`, `G.L_exact`.
  have hFL_Y' : ctx.F_L μ h Y' = 0 := by
    have hN_pos : 1 ≤ ctx.N_step μ h := (ctx.N_bds μ hμ h hh).1
    have hinv_fwd : ctx.Φ_inv μ h Y' = Y := by
      have hsc : scaleH h (ctx.Φ_inv μ h Y') = scaleH h Y := by
        rw [← ctx.scale_step_inv μ hμ h hh Y' hY'_bx.2.1 hY'_bx.2.2.1 hY'_bx.2.2.2.1]
        have hfwd := (ctx.S.fwd_eq μ (ball_subset_ball ctx.hδ_H hμ) h
          ⟨hh.1, by linarith only [ctx.hh_le_S h hh, ctx.S.hh_H]⟩ Y hY_bx.2.1 hY_bx.2.2.1 (by rw [← ctx.hk₀_eq]; exact hY_bx.2.2.2.1)).2.2
        change I.Gh μ (h ^ 2) (scaleH h (Y + h • ctx.S.H_fwd μ h Y)) = scaleH h Y
        have hY_sc : scaleH h Y ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h := by
          rw [← ctx.hk₀_eq]; exact hY_bx.2.2.2.2.1
        have hY'_sc : scaleH h Y' ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h := by
          rw [← ctx.hk₀_eq]; exact hY'_bx.2.2.2.2.1
        have hY'_eq : Y' = Y + h • ctx.S.H_fwd μ h Y := rfl
        rw [hY'_eq, ← hfwd] at hY'_sc
        rw [← hfwd]
        exact I.Gh_Fh μ hμ_inv (h ^ 2) hε_in (scaleH h Y) hY_sc hY'_sc
      have hsc1 : h * (ctx.Φ_inv μ h Y').1 = h * Y.1 := congrArg Prod.fst hsc
      have hsc2 : h * (ctx.Φ_inv μ h Y').2.1 = h * Y.2.1 := congrArg (fun t : Three => t.2.1) hsc
      have hsc3 : (ctx.Φ_inv μ h Y').2.2 = Y.2.2 := by simpa only [scaleH] using congrArg (fun t : Three => t.2.2) hsc
      exact Prod.ext (mul_left_cancel₀ hh.1.ne' hsc1)
        (Prod.ext (mul_left_cancel₀ hh.1.ne' hsc2) hsc3)
    let W_end := ctx.Ψ_L μ h Y
    let W_prev := ctx.Ψ_L μ h Y'
    have hW_prev_eq : W_prev = (ctx.Φ_inv μ h)^[ctx.N_step μ h - 1] Y := by
      change (ctx.Φ_inv μ h)^[ctx.N_step μ h] Y' = _
      have : ctx.N_step μ h = (ctx.N_step μ h - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [Function.iterate_succ_apply, hinv_fwd]
    have hstep_prev : ctx.Φ_inv μ h W_prev = W_end := by
      change ctx.Φ_inv μ h W_prev = (ctx.Φ_inv μ h)^[ctx.N_step μ h] Y
      rw [hW_prev_eq]
      have : ctx.N_step μ h = (ctx.N_step μ h - 1) + 1 := by omega
      conv_rhs => rw [this]
      exact (Function.iterate_succ_apply' (ctx.Φ_inv μ h) (ctx.N_step μ h - 1) Y).symm
    have hEL := ctx.end_side false μ hμ h hh r hr2 (ctx.ZM_star μ h r) hs.1
    simp only [sideSgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hEL
    change ctx.T_cut + 1 ≤ -W_end.1 ∧ -(h * W_end.1) ≤ G.d₀ / 2 ∧
      1 / (G.ξ_L * W_end.1 ^ 2) ∈ Icc ctx.c_E (1 / 2) ∧
      |W_end.2.1 / W_end.1 - A.u0 μ| ≤ G.r_u / 4 at hEL
    have hW_end_bx := (ctx.flow_approx_side false μ hμ h hh r hr2 (ctx.ZM_star μ h r) hs.1).1 (ctx.N_step μ h) le_rfl
    have hW_prev_bx := (ctx.flow_approx_side false μ hμ h hh r hr2 (ctx.ZM_star μ h r) hs.1).1 (ctx.N_step μ h - 1) (Nat.sub_le _ _)
    simp only [Bool.false_eq_true, ↓reduceIte] at hW_prev_bx
    have hY_def : (r, (ctx.ZM_star μ h r).1, (ctx.ZM_star μ h r).2) = Y := rfl
    rw [hY_def, ← hW_prev_eq] at hW_prev_bx
    have hW_end_1 : 1 ≤ -W_end.1 := by linarith only [hEL.1, ctx.hT_cut_pos]
    have hpos_d : 0 < h * (-W_end.1) := mul_pos hh.1 (by linarith only [hW_end_1])
    have hy_end_log : (yCoord (-1) h G.ξ_L W_end).1 ≤ Real.log G.d₀ := by
      change Real.log (-1 * h * W_end.1) ≤ Real.log G.d₀
      rw [show -1 * h * W_end.1 = h * (-W_end.1) by ring]
      exact Real.log_le_log hpos_d (by linarith only [hEL.2.1, G.hd₀, show h * (-W_end.1) = -(h * W_end.1) by ring])
    have hy_end_E : (yCoord (-1) h G.ξ_L W_end).2.1 ∈ Ioc (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le ctx.hc_E hEL.2.2.1.1, hEL.2.2.1.2.trans (by norm_num)⟩
    have hF_L_0 : W_end.2.2 = A.m0 μ (W_end.2.1 / W_end.1) + G.ϑ_L μ (yCoord (-1) h G.ξ_L W_end) :=
      sub_eq_zero.mp hs.2.1
    have hL_ex_end := G.L_exact μ hμ_g (yCoord (-1) h G.ξ_L W_end) hy_end_log
      ⟨lt_of_lt_of_le ctx.hc_E hEL.2.2.1.1, hEL.2.2.1.2.trans_lt (by norm_num)⟩
      (by change W_end.2.1 / W_end.1 ∈ _
          exact ⟨by linarith only [(abs_le.mp hEL.2.2.2).1, G.hr_u],
                 by linarith only [(abs_le.mp hEL.2.2.2).2, G.hr_u]⟩)
    have hFh_end := hL_ex_end.2.2.2.2
    have hWne : W_end.1 ≠ 0 := by linarith only [hW_end_1]
    have hd_end : Real.exp (yCoord (-1) h G.ξ_L W_end).1 = h * (-W_end.1) := by
      change Real.exp (Real.log (-1 * h * W_end.1)) = _
      rw [show -1 * h * W_end.1 = h * (-W_end.1) by ring, Real.exp_log hpos_d]
    have hε_end : (Real.exp (yCoord (-1) h G.ξ_L W_end).1) ^ 2 * (G.ξ_L * (yCoord (-1) h G.ξ_L W_end).2.1) = h ^ 2 := by
      rw [hd_end]; change (h * (-W_end.1)) ^ 2 * (G.ξ_L * (1 / (G.ξ_L * W_end.1 ^ 2))) = h ^ 2
      field_simp [G.hξ_L.ne', hWne]
    have hLHS_end : (-Real.exp (yCoord (-1) h G.ξ_L W_end).1,
        -Real.exp (yCoord (-1) h G.ξ_L W_end).1 * (yCoord (-1) h G.ξ_L W_end).2.2,
        A.m0 μ (yCoord (-1) h G.ξ_L W_end).2.2 + G.ϑ_L μ (yCoord (-1) h G.ξ_L W_end)) = scaleH h W_end :=
      Prod.ext (by rw [hd_end]; change -(h * (-W_end.1)) = h * W_end.1; ring)
        (Prod.ext (by rw [hd_end]; change -(h * (-W_end.1)) * (W_end.2.1 / W_end.1) = h * W_end.2.1; field_simp [hWne])
          (by change A.m0 μ (W_end.2.1 / W_end.1) + G.ϑ_L μ (yCoord (-1) h G.ξ_L W_end) = W_end.2.2
              exact hF_L_0.symm))
    rw [hε_end, hLHS_end] at hFh_end
    have hFh_eq_prev : A.Fh μ (h ^ 2) (scaleH h W_end) = scaleH h W_prev := by
      have hWp_sc : scaleH h W_prev ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h := by
        rw [← ctx.hk₀_eq]; exact hW_prev_bx.2.2.2.2.1
      have h1 := I.Fh_Gh μ hμ_inv (h ^ 2) hε_in (scaleH h W_prev) hWp_sc
      have hinv := ctx.scale_step_inv μ hμ h hh W_prev hW_prev_bx.2.1 hW_prev_bx.2.2.1 hW_prev_bx.2.2.2.1
      rw [hstep_prev] at hinv
      rw [← hinv]; exact h1.2
    rw [hFh_eq_prev] at hFh_end
    -- Match coordinates: `y' := y_end + d_end • B_L y_end (ϑ_L y_end) = yCoord (-1) h G.ξ_L W_prev`!
    set y' := yCoord (-1) h G.ξ_L W_end + Real.exp (yCoord (-1) h G.ξ_L W_end).1 •
      G.E_L.B μ (yCoord (-1) h G.ξ_L W_end) (G.ϑ_L μ (yCoord (-1) h G.ξ_L W_end))
    have hd'_eq : Real.exp y'.1 = h * (-W_prev.1) := by
      have h1 := congrArg Prod.fst hFh_end.symm
      dsimp only [scaleH] at h1; linarith only [h1]
    have hW_prev_pos : 0 < h * (-W_prev.1) := by rw [← hd'_eq]; exact Real.exp_pos _
    have hWp_ne : W_prev.1 ≠ 0 := fun h0 => by
      rw [h0, neg_zero, mul_zero] at hW_prev_pos; exact lt_irrefl 0 hW_prev_pos
    have hu'_eq : y'.2.2 = W_prev.2.1 / W_prev.1 := by
      have h2 := congrArg (fun t : Three => t.2.1) hFh_end.symm
      dsimp only [scaleH] at h2
      rw [hd'_eq] at h2
      have h2' : h * W_prev.2.1 = h * (W_prev.1 * y'.2.2) := by linarith only [h2]
      have := mul_left_cancel₀ hh.1.ne' h2'
      field_simp [hWp_ne]; linarith only [this]
    have hE'_eq : y'.2.1 = 1 / (G.ξ_L * W_prev.1 ^ 2) := by
      rw [hL_ex_end.2.2.1, hε_end, hd'_eq]
      field_simp [G.hξ_L.ne', hWp_ne, hh.1.ne']
    have hy'_eq : y' = yCoord (-1) h G.ξ_L W_prev :=
      Prod.ext (by
        rw [show (yCoord (-1) h G.ξ_L W_prev).1 = Real.log (h * (-W_prev.1)) by
          dsimp [yCoord]; congr 1; ring, ← hd'_eq, Real.log_exp])
        (Prod.ext hE'_eq hu'_eq)
    have hM'_eq : W_prev.2.2 = A.m0 μ (W_prev.2.1 / W_prev.1) + G.ϑ_L μ (yCoord (-1) h G.ξ_L W_prev) := by
      have h3 := congrArg (fun t : Three => t.2.2) hFh_end.symm
      dsimp only [scaleH] at h3
      rw [hy'_eq] at h3; exact h3.symm
    exact sub_eq_zero.mpr hM'_eq
  -- Prove `ctx.F_R μ h Y' = 0` via `G.R_surj`, `G.R_exact`, `I.Fh_Gh` (mirror of `hFL_Y'`).
  have hFR_Y' : ctx.F_R μ h Y' = 0 := by
    have hN_pos : 1 ≤ ctx.N_step μ h := (ctx.N_bds μ hμ h hh).1
    let W_end := ctx.Ψ_R μ h Y
    let W_prev := ctx.Ψ_R μ h Y'
    have hstep_prev : ctx.Φ_fwd μ h W_end = W_prev := by
      change ctx.Φ_fwd μ h ((ctx.Φ_fwd μ h)^[ctx.N_step μ h] Y) = (ctx.Φ_fwd μ h)^[ctx.N_step μ h] (ctx.Φ_fwd μ h Y)
      rw [← Function.iterate_succ_apply' (ctx.Φ_fwd μ h) (ctx.N_step μ h) Y,
          Function.iterate_succ_apply (ctx.Φ_fwd μ h) (ctx.N_step μ h) Y]
    have hER := ctx.end_side true μ hμ h hh r hr2 (ctx.ZM_star μ h r) hs.1
    have hW_end_bx := (ctx.flow_approx_side true μ hμ h hh r hr2 (ctx.ZM_star μ h r) hs.1).1 (ctx.N_step μ h) le_rfl
    have hY_def : (r, (ctx.ZM_star μ h r).1, (ctx.ZM_star μ h r).2) = Y := rfl
    simp only [sideSgn, ↓reduceIte, one_mul] at hER hW_end_bx
    rw [hY_def] at hW_end_bx
    change ctx.T_cut + 1 ≤ W_end.1 ∧ h * W_end.1 ≤ G.d₀ / 2 ∧
      1 / (G.ξ_R * W_end.1 ^ 2) ∈ Icc ctx.c_E (1 / 2) ∧
      |W_end.2.1 / W_end.1 - A.u0 μ| ≤ G.r_u / 4 at hER
    have hW_end_abs : |W_end.1| ≤ ctx.R_big := hW_end_bx.2.1
    -- Wait: `hW_prev_bx` is step `ctx.N_step + 1`, so we use `G.R_surj` directly at `y_end := yCoord 1 h G.ξ_R W_end`!
    have hW_end_1 : 1 ≤ W_end.1 := by linarith only [hER.1, ctx.hT_cut_pos]
    have hpos_d : 0 < h * W_end.1 := mul_pos hh.1 (by linarith only [hW_end_1])
    have hy_end_log : (yCoord 1 h G.ξ_R W_end).1 ≤ Real.log G.d₀ := by
      change Real.log (1 * h * W_end.1) ≤ Real.log G.d₀
      rw [one_mul]; exact Real.log_le_log hpos_d (by linarith only [hER.2.1, G.hd₀])
    have hy_end_E : (yCoord 1 h G.ξ_R W_end).2.1 ∈ Ioc (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le ctx.hc_E hER.2.2.1.1, hER.2.2.1.2.trans (by norm_num)⟩
    obtain ⟨z, _, hz_E, hz_eq⟩ := G.R_surj μ hμ_g (yCoord 1 h G.ξ_R W_end) hy_end_log hy_end_E
    have hδ_le_2d : deltaExt G.E_R.d₀ z.1 ≤ 2 * G.E_R.d₀ := deltaExt_le G.E_R.hd₀ z.1
    have hB_n := G.E_R.B_b0 μ (ball_subset_ball G.hδ_R hμ_g) z (G.ϑ_R μ z)
    have hexp_le : Real.exp z.1 ≤ h * ctx.R_big * ctx.K_exp := by
      have hz_1 : z.1 + deltaExt G.E_R.d₀ z.1 * (G.E_R.B μ z (G.ϑ_R μ z)).1 = (yCoord 1 h G.ξ_R W_end).1 :=
        congrArg Prod.fst hz_eq
      have hb1 : |deltaExt G.E_R.d₀ z.1 * (G.E_R.B μ z (G.ϑ_R μ z)).1| ≤
          2 * G.E_R.d₀ * (G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀)) := by
        rw [abs_mul, abs_of_pos (deltaExt_pos G.E_R.d₀ z.1)]
        exact mul_le_mul hδ_le_2d ((norm_fst_le _).trans hB_n) (abs_nonneg _) (by linarith only [G.E_R.hd₀])
      have hz_1' : z.1 ≤ (yCoord 1 h G.ξ_R W_end).1 +
          2 * G.E_R.d₀ * (G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀)) := by
        linarith only [hz_1, (abs_le.mp hb1).1]
      calc Real.exp z.1 ≤ Real.exp (yCoord 1 h G.ξ_R W_end).1 * ctx.K_exp_R := by
            rw [ctx.hK_exp_R_eq, ← Real.exp_add]; exact Real.exp_le_exp.mpr hz_1'
        _ = (h * W_end.1) * ctx.K_exp_R := by
            congr 1; change Real.exp (Real.log (1 * h * W_end.1)) = _
            rw [one_mul, Real.exp_log hpos_d]
        _ ≤ h * ctx.R_big * ctx.K_exp := mul_le_mul
            (mul_le_mul_of_nonneg_left ((le_abs_self W_end.1).trans hW_end_abs) hh.1.le)
            ctx.hK_exp_ge_R (by rw [ctx.hK_exp_R_eq]; exact (Real.exp_pos _).le) (mul_nonneg hh.1.le ctx.hR_big.le)
    have hz_log : z.1 ≤ Real.log G.d₀ :=
      (Real.log_exp z.1).symm ▸ Real.log_le_log (Real.exp_pos _) (hexp_le.trans ((ctx.hh_step_d h hh).trans (by linarith only [G.hd₀])))
    have hδ_eq : deltaExt G.E_R.d₀ z.1 = Real.exp z.1 :=
      deltaExt_eq_exp (hz_log.trans (Real.log_le_log G.hd₀ G.hd₀_R))
    have hz_u : z.2.2 ∈ Icc (A.u0 μ - G.r_u / 2) (A.u0 μ + G.r_u / 2) := by
      have hz_3 : z.2.2 + deltaExt G.E_R.d₀ z.1 * (G.E_R.B μ z (G.ϑ_R μ z)).2.2 = W_end.2.1 / W_end.1 :=
        congrArg (fun t : Three => t.2.2) hz_eq
      have hdu : |z.2.2 - W_end.2.1 / W_end.1| ≤ G.r_u / 4 := by
        rw [show z.2.2 - W_end.2.1 / W_end.1 = -(deltaExt G.E_R.d₀ z.1 * (G.E_R.B μ z (G.ϑ_R μ z)).2.2) by
          linarith only [hz_3], abs_neg, abs_mul, abs_of_pos (deltaExt_pos G.E_R.d₀ z.1), hδ_eq]
        calc Real.exp z.1 * |(G.E_R.B μ z (G.ϑ_R μ z)).2.2|
            ≤ (h * ctx.R_big * ctx.K_exp) * max (G.E_L.C_B * (G.E_L.d₀ + G.E_L.ξ₀)) (G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀)) :=
              mul_le_mul hexp_le ((((norm_snd_le _).trans (norm_snd_le _)).trans hB_n).trans (le_max_right _ _))
                (abs_nonneg _) (mul_nonneg (mul_nonneg hh.1.le ctx.hR_big.le) ctx.hK_exp_pos.le)
          _ ≤ G.r_u / 4 := ctx.hh_step_u h hh
      exact ⟨by linarith only [(abs_le.mp hdu).1, (abs_le.mp hER.2.2.2).1],
             by linarith only [(abs_le.mp hdu).2, (abs_le.mp hER.2.2.2).2]⟩
    have hz_E_oo : z.2.1 ∈ Ioo (0 : ℝ) 1 := ⟨hz_E.1, by
      have h2 : z.2.1 + deltaExt G.E_R.d₀ z.1 * (G.E_R.B μ z (G.ϑ_R μ z)).2.1 = (yCoord 1 h G.ξ_R W_end).2.1 :=
        congrArg (fun t : Three => t.2.1) hz_eq
      have hnn := G.E_R.B_E_nonneg μ (ball_subset_ball G.hδ_R hμ_g) z (G.ϑ_R μ z)
      have hdp := deltaExt_pos G.E_R.d₀ z.1
      have hlt1 : (yCoord 1 h G.ξ_R W_end).2.1 < 1 := hER.2.2.1.2.trans_lt (by norm_num)
      nlinarith only [h2, hnn, hdp, hlt1]⟩
    have hR_ex := G.R_exact μ hμ_g z hz_log hz_E_oo hz_u
    rw [hδ_eq] at hz_eq
    have hd_end : Real.exp (z + Real.exp z.1 • G.E_R.B μ z (G.ϑ_R μ z)).1 = h * W_end.1 := by
      rw [hz_eq]; change Real.exp (Real.log (1 * h * W_end.1)) = _
      rw [one_mul, Real.exp_log hpos_d]
    have hu_end : (z + Real.exp z.1 • G.E_R.B μ z (G.ϑ_R μ z)).2.2 = W_end.2.1 / W_end.1 := by
      rw [hz_eq]; rfl
    have hε_eq : (Real.exp z.1) ^ 2 * (G.ξ_R * z.2.1) = h ^ 2 := by
      have hE' := hR_ex.2.2.1
      have hz_eq_E : (z + Real.exp z.1 • G.E_R.B μ z (G.ϑ_R μ z)).2.1 = 1 / (G.ξ_R * W_end.1 ^ 2) :=
        congrArg (fun t : Three => t.2.1) hz_eq
      rw [hz_eq_E, hd_end] at hE'
      have hden : G.ξ_R * (h * W_end.1) ^ 2 ≠ 0 := by have := G.hξ_R; positivity
      have h1 := (eq_div_iff hden).mp hE'
      have hWne : W_end.1 ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith only [hW_end_1])
      field_simp [G.hξ_R.ne', hWne] at h1
      linarith only [h1]
    have hF_R_0 : W_end.2.2 = A.m0 μ (W_end.2.1 / W_end.1) + G.ϑ_R μ (yCoord 1 h G.ξ_R W_end) :=
      sub_eq_zero.mp hs.2.2.1
    have hRHS_eq : (Real.exp (z + Real.exp z.1 • G.E_R.B μ z (G.ϑ_R μ z)).1,
        Real.exp (z + Real.exp z.1 • G.E_R.B μ z (G.ϑ_R μ z)).1 *
          (z + Real.exp z.1 • G.E_R.B μ z (G.ϑ_R μ z)).2.2,
        A.m0 μ (z + Real.exp z.1 • G.E_R.B μ z (G.ϑ_R μ z)).2.2 +
          G.ϑ_R μ (z + Real.exp z.1 • G.E_R.B μ z (G.ϑ_R μ z))) = scaleH h W_end := by
      have hWne : W_end.1 ≠ 0 := by linarith only [hW_end_1]
      exact Prod.ext (by rw [hd_end]; rfl)
        (Prod.ext (by rw [hd_end, hu_end]; change h * W_end.1 * (W_end.2.1 / W_end.1) = h * W_end.2.1; field_simp [hWne])
          (by dsimp only [scaleH]; rw [hz_eq]; exact hF_R_0.symm))
    have hGh_z := hR_ex.2.2.2.2
    rw [hε_eq, hRHS_eq] at hGh_z
    have hFh_end_z : A.Fh μ (h ^ 2) (scaleH h W_end) =
        (Real.exp z.1, Real.exp z.1 * z.2.2, A.m0 μ z.2.2 + G.ϑ_R μ z) := by
      have hFG := (I.Fh_Gh μ hμ_inv (h ^ 2) hε_in (Real.exp z.1, Real.exp z.1 * z.2.2, A.m0 μ z.2.2 + G.ϑ_R μ z) hR_ex.2.2.2.1).2
      rwa [hGh_z] at hFG
    have hFh_prev : A.Fh μ (h ^ 2) (scaleH h W_end) = scaleH h W_prev := by
      have hfwd := (ctx.S.fwd_eq μ (ball_subset_ball ctx.hδ_H hμ) h
        ⟨hh.1, by linarith only [ctx.hh_le_S h hh, ctx.S.hh_H]⟩ W_end hW_end_bx.2.1 hW_end_bx.2.2.1 (by rw [← ctx.hk₀_eq]; exact hW_end_bx.2.2.2.1)).2.2
      rwa [show W_end + h • ctx.S.H_fwd μ h W_end = W_prev from hstep_prev] at hfwd
    rw [hFh_prev] at hFh_end_z
    have hd'_eq : Real.exp z.1 = h * W_prev.1 := (congrArg Prod.fst hFh_end_z.symm)
    have hW_prev_pos : 0 < h * W_prev.1 := by rw [← hd'_eq]; exact Real.exp_pos _
    have hWp_ne : W_prev.1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hW_prev_pos; exact lt_irrefl 0 hW_prev_pos
    have hu'_eq : z.2.2 = W_prev.2.1 / W_prev.1 := by
      have h2 := congrArg (fun t : Three => t.2.1) hFh_end_z
      dsimp only [scaleH] at h2
      rw [hd'_eq] at h2
      have := mul_left_cancel₀ hh.1.ne' (show h * W_prev.2.1 = h * (W_prev.1 * z.2.2) by linarith only [h2])
      field_simp [hWp_ne]; linarith only [this]
    have hE'_eq : z.2.1 = 1 / (G.ξ_R * W_prev.1 ^ 2) := by
      rw [hd'_eq] at hε_eq
      have hden : G.ξ_R * W_prev.1 ^ 2 ≠ 0 := mul_ne_zero G.hξ_R.ne' (pow_ne_zero 2 hWp_ne)
      have hhh : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.1.ne'
      rw [eq_div_iff hden]
      apply mul_left_cancel₀ hhh; linarith only [hε_eq]
    have hz_y : z = yCoord 1 h G.ξ_R W_prev :=
      Prod.ext (by
        rw [show (yCoord 1 h G.ξ_R W_prev).1 = Real.log (h * W_prev.1) by dsimp [yCoord]; rw [one_mul],
          ← hd'_eq, Real.log_exp])
        (Prod.ext hE'_eq hu'_eq)
    have h3 := congrArg (fun t : Three => t.2.2) hFh_end_z
    dsimp only [scaleH] at h3
    rw [hz_y] at h3
    exact sub_eq_zero.mpr h3
  have hY'_mem : (Y'.2.1, Y'.2.2) ∈ closedBall (A.u0 μ * Y'.1, A.k_loc μ) ctx.r_b := by
    have hzm := ctx.ZM_bd μ hμ h hh r hr2
    have hc0 := ctx.S.fwd_c0 μ (ball_subset_ball ctx.hδ_H hμ) h ⟨by linarith only [hh.1, ctx.S.hh_H], ctx.hh_le_S h hh⟩
      Y hY_bx.2.1 hY_bx.2.2.1 (by rw [← ctx.hk₀_eq]; exact hY_bx.2.2.2.1)
    rw [abs_of_pos hh.1] at hc0
    have hRn_nn : 0 ≤ ctx.R_norm := by rw [ctx.hR_norm_eq]; linarith only [ctx.hR_big, abs_nonneg ctx.k₀, ctx.hr_M]
    have hlf := limField_norm_le (p := limParamOf A μ) (Y := Y) (R := ctx.R_norm) hRn_nn
      (ctx.hnorm_of_box Y hY_bx.2.1 hY_bx.2.2.1 hY_bx.2.2.2.1)
    have hp' := ctx.hp_bds μ hμ
    have hlf' : ‖limField (limParamOf A μ) Y‖ ≤ ctx.M_W_f := hlf.trans (by
      rw [ctx.hM_W_f_eq]
      exact max_le_max (add_le_add le_rfl hp'.2.2)
        (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl hp'.1) hRn_nn)
          (mul_le_mul_of_nonneg_right hp'.2.1 hRn_nn)))
    have hH_n : ‖ctx.S.H_fwd μ h Y‖ ≤ ctx.M_W_f + ctx.S.C_H + 1 := by
      have hCM_nn : 0 ≤ ctx.S.C_H + ctx.M_W_acc := add_nonneg ctx.S.hC_H.le ctx.hM_W_acc_pos.le
      have h_le1 : h ≤ 1 := by
        have : 1 ≤ ctx.E_c0_const := by
          rw [ctx.hE_c0_eq]
          linarith only [mul_nonneg (Real.exp_pos (ctx.L_W * ctx.T_max)).le (mul_nonneg hCM_nn ctx.hT_max_pos.le)]
        nlinarith only [ctx.hh_E0_1 h hh, this, hh.1]
      have := norm_sub_norm_le (ctx.S.H_fwd μ h Y) (limField (limParamOf A μ) Y)
      nlinarith only [this, hc0, hlf', h_le1, ctx.S.hC_H]
    have hdiff_Y : ‖Y' - Y‖ ≤ h * (ctx.M_W_f + ctx.S.C_H + 1) := by
      dsimp only [Y', CentralCtx.Φ_fwd]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh.1]
      exact mul_le_mul_of_nonneg_left hH_n hh.1.le
    have hu_a : |A.u0 μ| ≤ ctx.u_abs_hi := by
      have h1 := abs_sub_abs_le_abs_sub (A.u0 μ) ctx.u₀
      have h2 := hb.2.2.2.2.2.2.1.trans (min_le_left _ _)
      rw [ctx.hu_abs_hi_eq]; linarith only [h1, h2, G.hr_u]
    have hstep_b : (1 + ctx.u_abs_hi) * (h * (ctx.M_W_f + ctx.S.C_H + 1)) ≤ ctx.r_b / 4 := by
      linarith only [ctx.hh_step_rb h hh]
    have hlin_b : ctx.C_lin * h ≤ ctx.r_b / 4 := by
      calc ctx.C_lin * h = 2 * ctx.C_inv * (ctx.C_f0 * h) := by rw [ctx.hC_lin_eq]; ring
        _ ≤ 2 * ctx.C_inv * (ctx.r_b / (8 * ctx.C_inv)) := mul_le_mul_of_nonneg_left (ctx.hh_f0 h hh) (by linarith only [ctx.hC_inv])
        _ = ctx.r_b / 4 := by field_simp [ctx.hC_inv.ne']; ring
    rw [mem_closedBall, dist_eq_norm]
    refine max_le ?_ ?_
    · change |Y'.2.1 - A.u0 μ * Y'.1| ≤ ctx.r_b
      have hsp : Y'.2.1 - A.u0 μ * Y'.1 =
          (Y'.2.1 - Y.2.1) + (Y.2.1 - A.u0 μ * Y.1) - A.u0 μ * (Y'.1 - Y.1) := by ring
      rw [hsp]
      have h1 : |Y'.2.1 - Y.2.1| ≤ h * (ctx.M_W_f + ctx.S.C_H + 1) := ((norm_fst_le _).trans (norm_snd_le _)).trans hdiff_Y
      have h2 : |Y'.1 - Y.1| ≤ h * (ctx.M_W_f + ctx.S.C_H + 1) := (norm_fst_le _).trans hdiff_Y
      have h3 := mul_le_mul hu_a h2 (abs_nonneg _) ctx.hu_abs_hi_nn
      have h3' : |A.u0 μ * (Y'.1 - Y.1)| ≤ ctx.u_abs_hi * (h * (ctx.M_W_f + ctx.S.C_H + 1)) := by
        rw [abs_mul]; exact h3
      calc |(Y'.2.1 - Y.2.1) + (Y.2.1 - A.u0 μ * Y.1) - A.u0 μ * (Y'.1 - Y.1)|
          ≤ |(Y'.2.1 - Y.2.1) + (Y.2.1 - A.u0 μ * Y.1)| + |A.u0 μ * (Y'.1 - Y.1)| := abs_sub _ _
        _ ≤ (|Y'.2.1 - Y.2.1| + |Y.2.1 - A.u0 μ * Y.1|) + |A.u0 μ * (Y'.1 - Y.1)| :=
              add_le_add (abs_add_le _ _) le_rfl
        _ ≤ ctx.r_b := by linarith only [h1, hzm.1, h3', hstep_b, hlin_b, ctx.hr_b]
    · change |Y'.2.2 - A.k_loc μ| ≤ ctx.r_b
      have h1 : |Y'.2.2 - Y.2.2| ≤ h * (ctx.M_W_f + ctx.S.C_H + 1) := ((norm_snd_le _).trans (norm_snd_le _)).trans hdiff_Y
      have ht := abs_sub_le Y'.2.2 Y.2.2 (A.k_loc μ)
      have hM_nn : 0 ≤ ctx.M_W_f + ctx.S.C_H + 1 := by linarith only [ctx.hM_W_f_nn, ctx.S.hC_H]
      have : h * (ctx.M_W_f + ctx.S.C_H + 1) ≤ (1 + ctx.u_abs_hi) * (h * (ctx.M_W_f + ctx.S.C_H + 1)) :=
        le_mul_of_one_le_left (mul_nonneg hh.1.le hM_nn) (by linarith only [ctx.hu_abs_hi_nn])
      linarith only [ht, h1, this, hzm.2, hstep_b, hlin_b, ctx.hr_b]
  have heq_ZM := (ctx.ZM_spec μ hμ h hh Y'.1 hr'_in).2.2.2.2.1 (Y'.2.1, Y'.2.2) hY'_mem hFL_Y' hFR_Y'
  have hstep := ctx.scale_step_fwd μ hμ h hh Y hY_bx.2.1 hY_bx.2.2.1 hY_bx.2.2.2.1
  change (A.a μ).s.step (h ^ 2) (fromHeight (A.a μ) (h ^ 2) (scaleH h Y)) =
    fromHeight (A.a μ) (h ^ 2) (scaleH h (ctx.p_step μ h r, ctx.Z_star μ h (ctx.p_step μ h r), ctx.M_star μ h (ctx.p_step μ h r)))
  rw [hstep]
  congr 2
  exact Prod.ext rfl heq_ZM


end
end CentralCtx



/-- Constructs `CentralData A I G R₀` with `T_min ≤ C.T_cut`, uniformly over a parameter
ball `ball μ₀ δ_c` and scale interval `h ∈ Ioo 0 h_c`. -/
theorem exists_central_data {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) {R₀ T_min : ℝ} (hR₀ : 0 < R₀) (hT_min : 0 < T_min) :
    ∃ C : CentralData A I G R₀, T_min ≤ C.T_cut := by
  obtain ⟨ctx, hT_cut_ge⟩ := exists_centralCtx A I G hR₀ hT_min
  refine ⟨{
    δ_c := ctx.δ_c
    h_c := ctx.h_c
    T_match := ctx.T_match
    T_cut := ctx.T_cut
    R_big := ctx.R_big
    r_M := ctx.r_M
    r_b := ctx.r_b
    c_E := ctx.c_E
    C_inv := ctx.C_inv
    C_lin := ctx.C_lin
    C_p := ctx.C_p
    C_f0 := ctx.C_f0
    C_end := ctx.C_end
    N_step := ctx.N_step
    S := ctx.S
    Φ_fwd := ctx.Φ_fwd
    Φ_inv := ctx.Φ_inv
    Ψ_L := ctx.Ψ_L
    Ψ_R := ctx.Ψ_R
    mExact_L := ctx.mExact_L
    mExact_R := ctx.mExact_R
    F_L := ctx.F_L
    F_R := ctx.F_R
    Z_star := ctx.Z_star
    M_star := ctx.M_star
    curve := ctx.curve
    p_step := ctx.p_step
    hδ_c := ctx.hδ_c
    hδ_g := ctx.hδ_g
    hh_c := ctx.hh_c
    hh_sq := ctx.hh_sq
    hT_cut := ctx.hT_cut_def
    hT_cut_pos := ctx.hT_cut_pos
    hR_big := ctx.hR_big
    hr_M := ctx.hr_M
    hr_b := ctx.hr_b
    hc_E := ctx.hc_E
    hc_E_lt := ctx.hc_E_lt
    hC_inv := ctx.hC_inv
    hC_lin := ctx.hC_lin
    hC_p := ctx.hC_p
    hC_f0 := ctx.hC_f0
    hC_end := ctx.hC_end
    hN_step_pos := fun μ hμ h hh => (ctx.N_bds μ hμ h hh).1
    hN_step_hi := fun μ hμ h hh => by rw [← ctx.hk₀_eq]; exact (ctx.N_bds μ hμ h hh).2.2.2.2.1
    hN_step_lo := fun μ hμ h hh => by rw [← ctx.hk₀_eq]; exact (ctx.N_bds μ hμ h hh).2.2.2.2.2.1
    Φ_fwd_eq := fun _ _ _ => rfl
    Φ_inv_eq := fun _ _ _ => rfl
    Ψ_L_eq := fun _ _ => rfl
    Ψ_R_eq := fun _ _ => rfl
    mExact_L_eq := fun _ _ _ => rfl
    mExact_R_eq := fun _ _ _ => rfl
    F_L_eq := fun _ _ _ => rfl
    F_R_eq := fun _ _ _ => rfl
    curve_eq := fun _ _ _ => rfl
    p_step_eq := fun _ _ _ => rfl
    iter_L_box := fun μ hμ h hh r hr ZM hZM n hn => by
      have h := ((ctx.flow_approx_side false μ hμ h hh r hr ZM hZM).1 n hn).2
      rw [ctx.hk₀_eq] at h; exact h
    iter_R_box := fun μ hμ h hh r hr ZM hZM n hn => by
      have h := ((ctx.flow_approx_side true μ hμ h hh r hr ZM hZM).1 n hn).2
      rw [ctx.hk₀_eq] at h; exact h
    end_L := fun μ hμ h hh r hr ZM hZM => by
      have h := ctx.end_side false μ hμ h hh r hr ZM hZM
      simp only [sideSgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at h
      exact ⟨by linarith only [h.1], by linarith only [h.2.1], h.2.2⟩
    end_R := fun μ hμ h hh r hr ZM hZM => by
      have h := ctx.end_side true μ hμ h hh r hr ZM hZM
      simpa only [sideSgn, ↓reduceIte, one_mul] using h
    F_cd := ctx.F_cd
    ZM_mem := fun μ hμ h hh r hr => (ctx.ZM_spec μ hμ h hh r hr).1
    F_zero := fun μ hμ h hh r hr => ⟨(ctx.ZM_spec μ hμ h hh r hr).2.1, (ctx.ZM_spec μ hμ h hh r hr).2.2.1⟩
    F_surj := fun μ hμ h hh r hr =>
      surjective_of_bijective_ZM ((ctx.F_cd μ hμ h hh r hr _ (ctx.ZM_spec μ hμ h hh r hr).1).differentiableAt (by norm_num))
        (ctx.ZM_spec μ hμ h hh r hr).2.2.2.1
    uniq := fun μ hμ h hh r hr ZM hZM h1 h2 => (ctx.ZM_spec μ hμ h hh r hr).2.2.2.2.1 ZM hZM h1 h2
    stab := fun μ hμ h hh r hr ZM hZM => (ctx.ZM_spec μ hμ h hh r hr).2.2.2.2.2 ZM hZM
    ZM_cd := ctx.ZM_cd
    ZM_bd := ctx.ZM_bd
    p_step_cd := ctx.p_step_cd
    p_step_deriv := ctx.p_step_deriv
    p_step_bd := ctx.p_step_bd
    step_curve := ctx.step_curve
    star_iter_L_bd := fun μ hμ h hh r hr n hn => by
      have h := ctx.star_iter false μ hμ h hh r hr n hn
      simp only [sideSgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at h
      exact ⟨by
        have h1 := h.1
        convert h1 using 2, h.2⟩
    star_iter_R_bd := fun μ hμ h hh r hr n hn => by
      have h := ctx.star_iter true μ hμ h hh r hr n hn
      simpa only [sideSgn, ↓reduceIte, one_mul] using h
    F_at_line_bd := ctx.F_line_bd
    scale_step_fwd := fun μ hμ h hh Y h1 h2 h3 =>
      ctx.scale_step_fwd μ hμ h hh Y h1 h2 (by rw [ctx.hk₀_eq]; exact h3)
    scale_step_inv := fun μ hμ h hh Y h1 h2 h3 =>
      ctx.scale_step_inv μ hμ h hh Y h1 h2 (by rw [ctx.hk₀_eq]; exact h3)
  }, hT_cut_ge⟩

end Passage24.Proof
