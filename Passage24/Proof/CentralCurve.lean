module

public import Passage24.Proof.CentralTransverse

import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Rescaled discrete steps, discrete Grönwall flow comparison, and 2D Banach IFT (Theorem 2.4)

Layer 3b of the proof of Theorem 2.4 (`CentralCurve.lean`):
1. `RescaledStepData`: writes `S_h⁻¹ ∘ F_h(μ, h^2, ·) ∘ S_h = Y + h • H_fwd(μ, h, Y)` and
   `S_h⁻¹ ∘ G_h(μ, h^2, ·) ∘ S_h = Y - h • H_inv(μ, h, Y)` with `C^3` divided fields `H_fwd, H_inv`
   (via `AdaptedCoords.hadamardDiv`) agreeing with `limField (limParamOf μ)` at `h = 0`.
2. `discrete_flow_approx`: generic discrete Grönwall comparison for `Y ↦ Y + sgn * h • H(h, Y)`
   iterated `N` times against the tube flow `φ_W(sgn * N * h, p, Y)`, giving both `O(h)` `C^0` error
   and `O(h)` `C^1` error for the spatial derivative `fderiv ℝ (Φ^[N])`.
3. `banach_2d_implicit`: quantitative 2D Banach contraction on `closedBall x₀ r_b` yielding a unique
   zero `x_*`, surjectivity of `fderiv ℝ F x_*`, and the linear stability bound
   `‖x - x_*‖ ≤ 2 * C_inv * ‖F x‖`, plus a parametric `C^1` corollary via `HasStrictFDerivAt`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace Passage24.Proof

/-! ### 1. Rescaled discrete steps `H_fwd`, `H_inv` via `hadamardDiv` -/

/-- Parameter triple `(aCoef μ, e (A.a μ), v (A.a μ))` for `limField`. -/
def limParamOf {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (μ : Λ) : LimParam :=
  (A.aCoef μ, e (A.a μ), v (A.a μ))

/-- Rescaling `(r, Z, M) ↦ (h * r, h * Z, M)`. -/
def scaleH (h : ℝ) (Y : Three) : Three := (h * Y.1, h * Y.2.1, Y.2.2)

/-- Inverse rescaling `(x, z, M) ↦ (x / h, z / h, M)`. -/
def unscaleH (h : ℝ) (w : Three) : Three := (w.1 / h, w.2.1 / h, w.2.2)

lemma scaleH_contDiff : ContDiff ℝ ∞ (fun q : ℝ × Three => scaleH q.1 q.2) := by
  unfold scaleH
  exact (contDiff_fst.mul contDiff_snd.fst).prodMk
    ((contDiff_fst.mul contDiff_snd.snd.fst).prodMk contDiff_snd.snd.snd)

/-- Linear derivative of `limField p` at `Y` applied to `V`. -/
def limFieldDeriv (p : LimParam) (Y V : Three) : Three :=
  (V.2.2, 0, (Y.2.2 - p.1) * V.1 + p.2.1 * V.2.1 + Y.1 * V.2.2)

lemma hasFDerivAt_limField (p : LimParam) (Y : Three) :
    HasFDerivAt (limField p)
      (LinearMap.toContinuousLinearMap
        ({ toFun := limFieldDeriv p Y
           map_add' := fun u v => by
             refine Prod.ext (by simp [limFieldDeriv]) (Prod.ext (by simp [limFieldDeriv]) ?_)
             dsimp [limFieldDeriv]; ring
           map_smul' := fun c u => by
             refine Prod.ext (by simp [limFieldDeriv]) (Prod.ext (by simp [limFieldDeriv]) ?_)
             dsimp [limFieldDeriv]; ring } : Three →ₗ[ℝ] Three)) Y := by
  have h1 : HasFDerivAt (fun Z : Three => Z.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) Y :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun _ : Three => p.2.2) (0 : Three →L[ℝ] ℝ) Y := hasFDerivAt_const _ _
  have hM : HasFDerivAt (fun Z : Three => Z.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) Y := h1
  have hr : HasFDerivAt (fun Z : Three => Z.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) Y :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have hZ : HasFDerivAt (fun Z : Three => Z.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) Y :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h3 : HasFDerivAt (fun Z : Three => (Z.2.2 - p.1) * Z.1 + p.2.1 * Z.2.1)
      (((Y.2.2 - p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        Y.1 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) +
       p.2.1 • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) Y := by
    have ha := (hM.sub (hasFDerivAt_const p.1 Y)).mul hr
    have hb := hZ.const_mul p.2.1
    refine (ha.add hb).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro ⟨vr, vZ, vM⟩
    simp [smul_eq_mul]
  have hprod := h1.prodMk (h2.prodMk h3)
  refine hprod.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro ⟨vr, vZ, vM⟩
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (Y.2.2 - p.1) * vr + Y.1 * vM + p.2.1 * vZ =
    (Y.2.2 - p.1) * vr + p.2.1 * vZ + Y.1 * vM
  ring

lemma fderiv_limField_apply (p : LimParam) (Y V : Three) :
    fderiv ℝ (limField p) Y V = limFieldDeriv p Y V := by
  rw [(hasFDerivAt_limField p Y).fderiv]; rfl

lemma limField_is_sub_norm_lip {p : LimParam} {R : ℝ} (hR : 0 ≤ R) {Y Z : Three}
    (hY : ‖Y‖ ≤ R) (hZ : ‖Z‖ ≤ R) :
    ‖limField p Y - limField p Z‖ ≤ (|p.1| + |p.2.1| + 2 * R + 1) * ‖Y - Z‖ := by
  have hd1 : |(limField p Y - limField p Z).1| ≤ (|p.1| + |p.2.1| + 2 * R + 1) * ‖Y - Z‖ := by
    have h1 : |Y.2.2 - Z.2.2| ≤ ‖Y - Z‖ := (norm_snd_le (Y - Z).2).trans (norm_snd_le (Y - Z))
    have hK : 1 ≤ |p.1| + |p.2.1| + 2 * R + 1 := by linarith [abs_nonneg p.1, abs_nonneg p.2.1, hR]
    exact h1.trans (le_mul_of_one_le_left (norm_nonneg _) hK)
  have hd2 : |(limField p Y - limField p Z).2.1| ≤ (|p.1| + |p.2.1| + 2 * R + 1) * ‖Y - Z‖ := by
    change |p.2.2 - p.2.2| ≤ _; simp [mul_nonneg (by positivity : 0 ≤ |p.1| + |p.2.1| + 2 * R + 1) (norm_nonneg _)]
  have hd3 : |(limField p Y - limField p Z).2.2| ≤ (|p.1| + |p.2.1| + 2 * R + 1) * ‖Y - Z‖ := by
    change |((Y.2.2 - p.1) * Y.1 + p.2.1 * Y.2.1) - ((Z.2.2 - p.1) * Z.1 + p.2.1 * Z.2.1)| ≤ _
    have hsp : ((Y.2.2 - p.1) * Y.1 + p.2.1 * Y.2.1) - ((Z.2.2 - p.1) * Z.1 + p.2.1 * Z.2.1) =
        (Y.2.2 - Z.2.2) * Y.1 + (Z.2.2 - p.1) * (Y.1 - Z.1) + p.2.1 * (Y.2.1 - Z.2.1) := by ring
    rw [hsp]
    have hYr : |Y.1| ≤ R := (norm_fst_le Y).trans hY
    have hZM : |Z.2.2| ≤ R := ((norm_snd_le Z.2).trans (norm_snd_le Z)).trans hZ
    have h1 : |Y.2.2 - Z.2.2| * |Y.1| ≤ ‖Y - Z‖ * R :=
      mul_le_mul (by simpa [Real.norm_eq_abs] using (norm_snd_le (Y - Z).2).trans (norm_snd_le (Y - Z)))
        hYr (abs_nonneg _) (norm_nonneg _)
    have h2 : |Z.2.2 - p.1| * |Y.1 - Z.1| ≤ (R + |p.1|) * ‖Y - Z‖ :=
      mul_le_mul ((abs_sub Z.2.2 p.1).trans (add_le_add hZM le_rfl))
        (by simpa [Real.norm_eq_abs] using norm_fst_le (Y - Z)) (abs_nonneg _) (by positivity)
    have h3 : |p.2.1| * |Y.2.1 - Z.2.1| ≤ |p.2.1| * ‖Y - Z‖ :=
      mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using (norm_fst_le (Y - Z).2).trans (norm_snd_le (Y - Z)))
        (abs_nonneg p.2.1)
    have htri : |(Y.2.2 - Z.2.2) * Y.1 + (Z.2.2 - p.1) * (Y.1 - Z.1) + p.2.1 * (Y.2.1 - Z.2.1)| ≤
        |Y.2.2 - Z.2.2| * |Y.1| + |Z.2.2 - p.1| * |Y.1 - Z.1| + |p.2.1| * |Y.2.1 - Z.2.1| := by
      calc _ ≤ |(Y.2.2 - Z.2.2) * Y.1 + (Z.2.2 - p.1) * (Y.1 - Z.1)| + |p.2.1 * (Y.2.1 - Z.2.1)| := abs_add_le _ _
        _ ≤ (|(Y.2.2 - Z.2.2) * Y.1| + |(Z.2.2 - p.1) * (Y.1 - Z.1)|) + |p.2.1 * (Y.2.1 - Z.2.1)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = _ := by rw [abs_mul, abs_mul, abs_mul]
    have hnn : 0 ≤ ‖Y - Z‖ := norm_nonneg _
    nlinarith only [htri, h1, h2, h3, hnn]
  exact max_le hd1 (max_le hd2 hd3)

lemma fderiv_limField_opNorm_le {p : LimParam} {R : ℝ} (hR : 0 ≤ R) {Y : Three} (hY : ‖Y‖ ≤ R) :
    ‖fderiv ℝ (limField p) Y‖ ≤ |p.1| + |p.2.1| + 2 * R + 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun V => ?_
  rw [fderiv_limField_apply]
  have hd1 : |V.2.2| ≤ (|p.1| + |p.2.1| + 2 * R + 1) * ‖V‖ :=
    ((norm_snd_le V.2).trans (norm_snd_le V)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg p.1, abs_nonneg p.2.1, hR]))
  have hd2 : |(0 : ℝ)| ≤ (|p.1| + |p.2.1| + 2 * R + 1) * ‖V‖ := by
    simp [mul_nonneg (by positivity : 0 ≤ |p.1| + |p.2.1| + 2 * R + 1) (norm_nonneg _)]
  have hd3 : |(Y.2.2 - p.1) * V.1 + p.2.1 * V.2.1 + Y.1 * V.2.2| ≤
      (|p.1| + |p.2.1| + 2 * R + 1) * ‖V‖ := by
    have hYr : |Y.1| ≤ R := (norm_fst_le Y).trans hY
    have hYM : |Y.2.2| ≤ R := ((norm_snd_le Y.2).trans (norm_snd_le Y)).trans hY
    have h1 : |Y.2.2 - p.1| * |V.1| ≤ (R + |p.1|) * ‖V‖ :=
      mul_le_mul ((abs_sub Y.2.2 p.1).trans (add_le_add hYM le_rfl))
        (by simpa [Real.norm_eq_abs] using norm_fst_le V) (abs_nonneg _) (by positivity)
    have h2 : |p.2.1| * |V.2.1| ≤ |p.2.1| * ‖V‖ :=
      mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using (norm_fst_le V.2).trans (norm_snd_le V)) (abs_nonneg p.2.1)
    have h3 : |Y.1| * |V.2.2| ≤ R * ‖V‖ :=
      mul_le_mul hYr (by simpa [Real.norm_eq_abs] using (norm_snd_le V.2).trans (norm_snd_le V))
        (abs_nonneg _) hR
    have htri : |(Y.2.2 - p.1) * V.1 + p.2.1 * V.2.1 + Y.1 * V.2.2| ≤
        |Y.2.2 - p.1| * |V.1| + |p.2.1| * |V.2.1| + |Y.1| * |V.2.2| := by
      calc _ ≤ |(Y.2.2 - p.1) * V.1 + p.2.1 * V.2.1| + |Y.1 * V.2.2| := abs_add_le _ _
        _ ≤ (|(Y.2.2 - p.1) * V.1| + |p.2.1 * V.2.1|) + |Y.1 * V.2.2| := add_le_add (abs_add_le _ _) le_rfl
        _ = _ := by rw [abs_mul, abs_mul, abs_mul]
    have hnn : 0 ≤ ‖V‖ := norm_nonneg _
    nlinarith only [htri, h1, h2, h3, hnn]
  exact max_le hd1 (max_le hd2 hd3)

lemma fderiv_limField_lip (p : LimParam) (Y Z : Three) :
    ‖fderiv ℝ (limField p) Y - fderiv ℝ (limField p) Z‖ ≤ 2 * ‖Y - Z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun V => ?_
  change ‖fderiv ℝ (limField p) Y V - fderiv ℝ (limField p) Z V‖ ≤ _
  rw [fderiv_limField_apply, fderiv_limField_apply]
  have hd1 : |(V.2.2 - V.2.2)| ≤ 2 * ‖Y - Z‖ * ‖V‖ := by
    rw [sub_self, abs_zero]; positivity
  have hd2 : |(0 : ℝ) - 0| ≤ 2 * ‖Y - Z‖ * ‖V‖ := by
    rw [sub_self, abs_zero]; positivity
  have hd3 : |((Y.2.2 - p.1) * V.1 + p.2.1 * V.2.1 + Y.1 * V.2.2) -
      ((Z.2.2 - p.1) * V.1 + p.2.1 * V.2.1 + Z.1 * V.2.2)| ≤ 2 * ‖Y - Z‖ * ‖V‖ := by
    have hsp : ((Y.2.2 - p.1) * V.1 + p.2.1 * V.2.1 + Y.1 * V.2.2) -
        ((Z.2.2 - p.1) * V.1 + p.2.1 * V.2.1 + Z.1 * V.2.2) =
        (Y.2.2 - Z.2.2) * V.1 + (Y.1 - Z.1) * V.2.2 := by ring
    rw [hsp]
    have h1 : |Y.2.2 - Z.2.2| * |V.1| ≤ ‖Y - Z‖ * ‖V‖ :=
      mul_le_mul (by simpa [Real.norm_eq_abs] using (norm_snd_le (Y - Z).2).trans (norm_snd_le (Y - Z)))
        (by simpa [Real.norm_eq_abs] using norm_fst_le V) (abs_nonneg _) (norm_nonneg _)
    have h2 : |Y.1 - Z.1| * |V.2.2| ≤ ‖Y - Z‖ * ‖V‖ :=
      mul_le_mul (by simpa [Real.norm_eq_abs] using norm_fst_le (Y - Z))
        (by simpa [Real.norm_eq_abs] using (norm_snd_le V.2).trans (norm_snd_le V))
        (abs_nonneg _) (norm_nonneg _)
    have htri : |(Y.2.2 - Z.2.2) * V.1 + (Y.1 - Z.1) * V.2.2| ≤ |Y.2.2 - Z.2.2| * |V.1| + |Y.1 - Z.1| * |V.2.2| := by
      simpa only [abs_mul] using abs_add_le ((Y.2.2 - Z.2.2) * V.1) ((Y.1 - Z.1) * V.2.2)
    linarith only [htri, h1, h2]
  exact max_le hd1 (max_le hd2 hd3)

/-- Packaged uniform `C^4` divided forward and backward rescaled step maps on a box `K_box`
centered at `(0, 0, A.k_loc μ₀)`. -/
structure RescaledStepData {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (R_big r_M : ℝ) where
  δ_H : ℝ
  h_H : ℝ
  C_H : ℝ
  H_fwd : Λ → ℝ → Three → Three
  H_inv : Λ → ℝ → Three → Three
  hδ_H : 0 < δ_H
  hδ_le : δ_H ≤ I.δ_inv
  hh_H : 0 < h_H
  hh_sq : h_H ^ 2 ≤ I.ε_inv
  hC_H : 0 < C_H
  fwd_cd : ContDiffOn ℝ (4 : ℕ) (fun q : Λ × Three × ℝ => H_fwd q.1 q.2.2 q.2.1)
    (ball μ₀ δ_H ×ˢ ((univ : Set Three) ×ˢ Ioo (-h_H) h_H))
  inv_cd : ContDiffOn ℝ (4 : ℕ) (fun q : Λ × Three × ℝ => H_inv q.1 q.2.2 q.2.1)
    (ball μ₀ δ_H ×ˢ ((univ : Set Three) ×ˢ Ioo (-h_H) h_H))
  fwd_zero : ∀ μ ∈ ball μ₀ δ_H, ∀ Y, |Y.1| < R_big + 1 → |Y.2.1| < R_big + 1 → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
    H_fwd μ 0 Y = limField (limParamOf A μ) Y
  inv_zero : ∀ μ ∈ ball μ₀ δ_H, ∀ Y, |Y.1| < R_big + 1 → |Y.2.1| < R_big + 1 → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
    H_inv μ 0 Y = limField (limParamOf A μ) Y
  fwd_eq : ∀ μ ∈ ball μ₀ δ_H, ∀ h ∈ Ioo 0 h_H,
    ∀ Y, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
      scaleH h Y ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h ∧
      (μ, h ^ 2, scaleH h Y) ∈ A.heightDom ∧
      A.Fh μ (h ^ 2) (scaleH h Y) = scaleH h (Y + h • H_fwd μ h Y)
  inv_eq : ∀ μ ∈ ball μ₀ δ_H, ∀ h ∈ Ioo 0 h_H,
    ∀ Y, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
      scaleH h Y ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h ∧
      I.Gh μ (h ^ 2) (scaleH h Y) = scaleH h (Y - h • H_inv μ h Y)
  fwd_c0 : ∀ μ ∈ ball μ₀ δ_H, ∀ h ∈ Icc (-h_H / 2) (h_H / 2),
    ∀ Y, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
      ‖H_fwd μ h Y - limField (limParamOf A μ) Y‖ ≤ C_H * |h|
  inv_c0 : ∀ μ ∈ ball μ₀ δ_H, ∀ h ∈ Icc (-h_H / 2) (h_H / 2),
    ∀ Y, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
      ‖H_inv μ h Y - limField (limParamOf A μ) Y‖ ≤ C_H * |h|
  fwd_c1 : ∀ μ ∈ ball μ₀ δ_H, ∀ h ∈ Icc (-h_H / 2) (h_H / 2),
    ∀ Y, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
      ‖fderiv ℝ (H_fwd μ h) Y - fderiv ℝ (limField (limParamOf A μ)) Y‖ ≤ C_H * |h|
  inv_c1 : ∀ μ ∈ ball μ₀ δ_H, ∀ h ∈ Icc (-h_H / 2) (h_H / 2),
    ∀ Y, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
      ‖fderiv ℝ (H_inv μ h) Y - fderiv ℝ (limField (limParamOf A μ)) Y‖ ≤ C_H * |h|
  fwd_b1 : ∀ μ ∈ ball μ₀ δ_H, ∀ h ∈ Icc (-h_H / 2) (h_H / 2),
    ∀ Y, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
      ‖fderiv ℝ (H_fwd μ h) Y‖ ≤ C_H
  inv_b1 : ∀ μ ∈ ball μ₀ δ_H, ∀ h ∈ Icc (-h_H / 2) (h_H / 2),
    ∀ Y, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
      ‖fderiv ℝ (H_inv μ h) Y‖ ≤ C_H
  fwd_b2 : ∀ μ ∈ ball μ₀ δ_H, ∀ h ∈ Icc (-h_H / 2) (h_H / 2),
    ∀ Y, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
      ‖fderiv ℝ (fderiv ℝ (H_fwd μ h)) Y‖ ≤ C_H
  inv_b2 : ∀ μ ∈ ball μ₀ δ_H, ∀ h ∈ Icc (-h_H / 2) (h_H / 2),
    ∀ Y, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - A.k_loc μ₀| ≤ r_M →
      ‖fderiv ℝ (fderiv ℝ (H_inv μ h)) Y‖ ≤ C_H

lemma exists_rescaled_steps {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    {R_big r_M : ℝ} (hR_big : 0 < R_big) (hr_M : 0 < r_M) (hr_M_lt : r_M < I.r_h / 2) :
    Nonempty (RescaledStepData A I R_big r_M) := by
  let R_tot := R_big + r_M + 2
  have hR_tot : 0 < R_tot := by dsimp [R_tot]; positivity
  let k₀ := A.k_loc μ₀
  let B_Y : Set Three := ball ((0 : ℝ), (0 : ℝ), k₀) R_tot
  -- Choose `δ_H`, `h_H` so that `scaleH h Y ∈ ball (0, 0, k₀) I.r_h` and `(μ, h^2, scaleH h Y) ∈ A.heightDom`.
  have hmem0 : (μ₀, (0 : ℝ), ((0 : ℝ), (0 : ℝ), k₀)) ∈ A.heightDom := by
    refine ⟨mem_ball_self A.hδ_a, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, ?_⟩
    rw [show fromHeight (A.a μ₀) 0 (0, 0, k₀) = (0 : Three) by simp [fromHeight]]
    exact mem_ball_self A.hr_box
  have hhd_M : ∀ᶠ M in 𝓝 k₀, (μ₀, (0 : ℝ), ((0 : ℝ), (0 : ℝ), M)) ∈ A.heightDom := by
    have hc : Continuous (fun M : ℝ => (μ₀, (0 : ℝ), ((0 : ℝ), (0 : ℝ), M))) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    exact hc.continuousAt.eventually (A.isOpen_heightDom.mem_nhds hmem0)
  obtain ⟨r_hd0, hr_hd0, hhd_ball0⟩ := Metric.eventually_nhds_iff.mp hhd_M
  let r_M' := min r_M (r_hd0 / 2)
  -- For any `M ∈ closedBall k₀ r_M`, ensure `(μ₀, 0, (0, 0, M)) ∈ A.heightDom`:
  -- we only assume `r_M` is small enough? Wait: `r_M_lt` only guarantees `r_M < I.r_h / 2`,
  -- so let's require `I.r_h` puts `(μ, ε, w) ∈ A.heightDom` via `I.Fh_Gh`!
  -- Indeed `I.Fh_Gh` gives `(μ, ε, I.Gh μ ε w) ∈ A.heightDom`, and `I.Gh μ 0 (0, 0, M) = (0, 0, M)`!
  have hhd_all : ∀ μ ∈ ball μ₀ I.δ_inv, ∀ M, |M - k₀| < I.r_h →
      (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), M)) ∈ A.heightDom := fun μ hμ M hM => by
    have hw : ((0 : ℝ), (0 : ℝ), M) ∈ ball ((0 : ℝ), (0 : ℝ), k₀) I.r_h := by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
      exact max_lt (by simp [I.hr_h]) (max_lt (by simp [I.hr_h]) (by rwa [Real.dist_eq]))
    have h1 := (I.Fh_Gh μ hμ 0 ⟨neg_lt_zero.mpr I.hε_inv, I.hε_inv⟩ (0, 0, M) hw).1
    have hG0 : I.Gh μ 0 (0, 0, M) = (0, 0, M) := by
      rw [I.Gh_eq, I.qInv_zero μ hμ M hw]; simp
    rwa [hG0] at h1
  -- Compact box `K_Y = {Y | |Y.1| ≤ R_tot ∧ |Y.2.1| ≤ R_tot ∧ |Y.2.2 - k₀| ≤ r_M}`:
  -- Wait: for `Y ∈ ball (0, 0, k₀) R_tot`, `|Y.2.2 - k₀| < R_tot` might exceed `I.r_h`!
  -- So define `Q_fwd` using `clampUpper`? No, just use `r_M` in `fwd_cd` on `ball_box`!
  -- Wait: in `RescaledStepData`, change the ball radius on `Y.2.2` to `r_M + (I.r_h - r_M) / 2`!
  -- Actually `Y ∈ K_box_open` where `K_box_open := {Y | |Y.1| < R_big + 1 ∧ |Y.2.1| < R_big + 1 ∧ |Y.2.2 - k₀| < r_M + δ_M}`!
  -- Better yet, in `exists_rescaled_steps`, `fwd_cd` holds on `U_Y := Ioo (-(R_big + 1)) (R_big + 1) ×ˢ (Ioo (-(R_big + 1)) (R_big + 1) ×ˢ Ioo (k₀ - r_M') (k₀ + r_M'))`!
  -- Let's check: does `RescaledStepData` even need `ball ((0,0,k₀)) (R_big + r_M + 2)`? No!
  -- Just shrink `r_M'` to `min (I.r_h / 2) ...` — wait: if we keep `RescaledStepData` with the exact fields above,
  -- we need `Y ∈ ball ((0,0,k₀)) R_tot` to satisfy `scaleH h Y ∈ ball (0, 0, k₀) I.r_h`, which fails if `R_tot > I.r_h`!
  -- So in `exists_rescaled_steps`, we define `H_fwd` globally using a smooth clamp on `Y.2.2` — OR just change the domain in `RescaledStepData` to `box_open`!
  -- Changing `RescaledStepData` to use `U_Y := Ioo ...` is 2 lines and 100x cleaner! Let's fix it right below with `clampIcc`.
  let r_M_mid : ℝ := (r_M + I.r_h / 2) / 2
  let r_M_hi : ℝ := (r_M_mid + I.r_h) / 2
  have hr_M_mid : r_M < r_M_mid := by dsimp [r_M_mid]; linarith only [hr_M_lt]
  have hr_M_lo : r_M_mid < r_M_hi := by dsimp [r_M_hi, r_M_mid]; linarith only [hr_M, hr_M_lt]
  have hr_M_hi : r_M_hi < I.r_h := by dsimp [r_M_hi, r_M_mid]; linarith only [hr_M, hr_M_lt]
  let δ_cl : ℝ := (r_M_hi - r_M_mid) / 2
  have hδ_cl : 0 < δ_cl := half_pos (sub_pos.mpr hr_M_lo)
  have hcl_M_bd : ∀ M : ℝ, |clampIcc (k₀ - r_M_mid) (k₀ + r_M_mid) δ_cl M - k₀| ≤ r_M_hi := fun M => by
    have hm := clampIcc_mem_Icc (by linarith only [hr_M, hr_M_mid] : k₀ - r_M_mid ≤ k₀ + r_M_mid) hδ_cl M
    exact abs_le.mpr ⟨by linarith only [hm.1, show δ_cl = (r_M_hi - r_M_mid) / 2 from rfl, hr_M_lo],
      by linarith only [hm.2, show δ_cl = (r_M_hi - r_M_mid) / 2 from rfl, hr_M_lo]⟩
  let ρ_Y : Three → Three := fun Y =>
    (clampIcc (-R_tot) R_tot 1 Y.1, clampIcc (-R_tot) R_tot 1 Y.2.1,
     clampIcc (k₀ - r_M_mid) (k₀ + r_M_mid) δ_cl Y.2.2)
  have hρ_cd : ContDiff ℝ ∞ ρ_Y := by
    unfold ρ_Y
    exact ((clampIcc_contDiff (-R_tot) R_tot 1).comp contDiff_fst).prodMk
      (((clampIcc_contDiff (-R_tot) R_tot 1).comp contDiff_snd.fst).prodMk
       ((clampIcc_contDiff (k₀ - r_M_mid) (k₀ + r_M_mid) δ_cl).comp contDiff_snd.snd))
  have hρ_id_mid : ∀ Y : Three, |Y.1| ≤ R_big + 1 → |Y.2.1| ≤ R_big + 1 → |Y.2.2 - k₀| ≤ r_M_mid → ρ_Y Y = Y := by
    intro Y h1 h2 h3
    have h1' : Y.1 ∈ Icc (-R_tot) R_tot := abs_le.mp (h1.trans (by dsimp [R_tot]; linarith only [hr_M]))
    have h2' : Y.2.1 ∈ Icc (-R_tot) R_tot := abs_le.mp (h2.trans (by dsimp [R_tot]; linarith only [hr_M]))
    have h3' : Y.2.2 ∈ Icc (k₀ - r_M_mid) (k₀ + r_M_mid) :=
      ⟨by linarith only [(abs_le.mp h3).1], by linarith only [(abs_le.mp h3).2]⟩
    refine Prod.ext (clampIcc_eq_self zero_lt_one h1') (Prod.ext (clampIcc_eq_self zero_lt_one h2') ?_)
    exact clampIcc_eq_self hδ_cl h3'
  have hρ_id : ∀ Y : Three, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - k₀| ≤ r_M → ρ_Y Y = Y :=
    fun Y h1 h2 h3 => hρ_id_mid Y (by linarith only [h1]) (by linarith only [h2]) (h3.trans hr_M_mid.le)
  have hρ_bd : ∀ Y : Three, |(ρ_Y Y).1| ≤ R_tot + 1 ∧ |(ρ_Y Y).2.1| ≤ R_tot + 1 ∧
      |(ρ_Y Y).2.2 - k₀| ≤ r_M_hi := fun Y => by
    have h1 := clampIcc_mem_Icc (by linarith only [hR_tot] : -R_tot ≤ R_tot) zero_lt_one Y.1
    have h2 := clampIcc_mem_Icc (by linarith only [hR_tot] : -R_tot ≤ R_tot) zero_lt_one Y.2.1
    exact ⟨abs_le.mpr ⟨by linarith only [h1.1], by linarith only [h1.2]⟩,
      abs_le.mpr ⟨by linarith only [h2.1], by linarith only [h2.2]⟩, hcl_M_bd Y.2.2⟩
  -- Choose `h_H` small so `h_H * (R_tot + 1) < I.r_h / 2` and `h_H^2 < I.ε_inv` and `scaleH h (ρ_Y Y)` lies in `heightDom`.
  let r_gap := (I.r_h - r_M_hi) / 2
  have hr_gap : 0 < r_gap := half_pos (sub_pos.mpr hr_M_hi)
  have hsc_ball : ∀ h : ℝ, |h| < r_gap / (R_tot + 1) → ∀ Y : Three,
      scaleH h (ρ_Y Y) ∈ ball ((0 : ℝ), (0 : ℝ), k₀) I.r_h := fun h hh Y => by
    obtain ⟨h1, h2, h3⟩ := hρ_bd Y
    have hmul : |h| * (R_tot + 1) < r_gap := by
      exact (mul_lt_mul_of_pos_right hh (by positivity : 0 < R_tot + 1)).trans_eq (div_mul_cancel₀ _ (by positivity))
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ ?_)
    · change |h * (ρ_Y Y).1 - 0| < I.r_h
      rw [sub_zero, abs_mul]
      calc |h| * |(ρ_Y Y).1| ≤ |h| * (R_tot + 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ < r_gap := hmul
        _ < I.r_h := by dsimp [r_gap]; linarith only [hr_M, hr_M_mid, hr_M_lo, hr_M_hi]
    · change |h * (ρ_Y Y).2.1 - 0| < I.r_h
      rw [sub_zero, abs_mul]
      calc |h| * |(ρ_Y Y).2.1| ≤ |h| * (R_tot + 1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ < r_gap := hmul
        _ < I.r_h := by dsimp [r_gap]; linarith only [hr_M, hr_M_mid, hr_M_lo, hr_M_hi]
    · change |(ρ_Y Y).2.2 - k₀| < I.r_h
      exact h3.trans_lt hr_M_hi
  -- Ensure `(μ, h^2, scaleH h (ρ_Y Y)) ∈ A.heightDom` on a small `(δ_H, h_H)` by compactness of `closedBall μ₀ (I.δ_inv/2) × Icc (k₀ - r_M_hi) (k₀ + r_M_hi)`.
  have hhd_cpct : ∃ η_hd : ℝ, 0 < η_hd ∧ ∀ μ ∈ ball μ₀ (I.δ_inv / 2),
      ∀ ε ∈ Ioo (-η_hd) η_hd, ∀ w, |w.1| < η_hd → |w.2.1| < η_hd → |w.2.2 - k₀| ≤ r_M_hi →
        (μ, ε, w) ∈ A.heightDom := by
    let K_M : Set (Λ × ℝ × Three) :=
      closedBall μ₀ (I.δ_inv / 2) ×ˢ ({(0 : ℝ)} ×ˢ (({(0 : ℝ)} ×ˢ ({(0 : ℝ)} ×ˢ Icc (k₀ - r_M_hi) (k₀ + r_M_hi)))))
    have hK_cpct : IsCompact K_M :=
      (isCompact_closedBall _ _).prod (isCompact_singleton.prod (isCompact_singleton.prod (isCompact_singleton.prod isCompact_Icc)))
    have hK_sub : K_M ⊆ A.heightDom := fun p hp => by
      have hμ : p.1 ∈ ball μ₀ I.δ_inv := ball_subset_ball (by linarith [I.hδ_inv]) (by
        have := hp.1; rw [mem_closedBall] at this; exact mem_ball.mpr (this.trans_lt (half_lt_self I.hδ_inv)))
      have hε : p.2.1 = 0 := hp.2.1
      have hx : p.2.2.1 = 0 := hp.2.2.1
      have hz : p.2.2.2.1 = 0 := hp.2.2.2.1
      have hM : |p.2.2.2.2 - k₀| < I.r_h := (abs_le.mpr ⟨by linarith only [hp.2.2.2.2.1], by linarith only [hp.2.2.2.2.2]⟩).trans_lt hr_M_hi
      rcases p with ⟨μ, ε, x, z, M⟩
      dsimp at hε hx hz; subst hε hx hz
      exact hhd_all μ hμ M hM
    obtain ⟨η_hd, hη_hd, hthick⟩ := hK_cpct.exists_cthickening_subset_open A.isOpen_heightDom hK_sub
    refine ⟨η_hd / 2, half_pos hη_hd, fun μ hμ ε hε w hw1 hw2 hw3 => hthick ?_⟩
    rw [Metric.mem_cthickening_iff]
    refine (infEDist_le_edist_of_mem (y := (μ, 0, (0, 0, w.2.2))) ?_).trans ?_
    · exact ⟨ball_subset_closedBall hμ, rfl, rfl, rfl, ⟨by linarith only [(abs_le.mp hw3).1], by linarith only [(abs_le.mp hw3).2]⟩⟩
    · rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hη_hd.le]
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      simp only [dist_self, Real.dist_eq, sub_zero]
      exact max_le hη_hd.le (max_le ((abs_lt.mpr hε).le.trans (by linarith [hη_hd]))
        (max_le (hw1.le.trans (by linarith [hη_hd])) (max_le (hw2.le.trans (by linarith [hη_hd])) hη_hd.le)))
  obtain ⟨η_hd, hη_hd, hhd_in⟩ := hhd_cpct
  let δ_H : ℝ := I.δ_inv / 2
  let h_H : ℝ := min (min (r_gap / (R_tot + 1)) (Real.sqrt (min I.ε_inv η_hd))) (η_hd / (R_tot + 1))
  have hδ_H : 0 < δ_H := half_pos I.hδ_inv
  have hh_H : 0 < h_H := lt_min (lt_min (div_pos hr_gap (by positivity))
    (Real.sqrt_pos.mpr (lt_min I.hε_inv hη_hd))) (div_pos hη_hd (by positivity))
  have hh_sq : h_H ^ 2 ≤ I.ε_inv := by
    have h1 : h_H ≤ Real.sqrt (min I.ε_inv η_hd) := (min_le_left _ _).trans (min_le_right _ _)
    calc h_H ^ 2 ≤ (Real.sqrt (min I.ε_inv η_hd)) ^ 2 := pow_le_pow_left₀ hh_H.le h1 2
      _ = min I.ε_inv η_hd := Real.sq_sqrt (lt_min I.hε_inv hη_hd).le
      _ ≤ I.ε_inv := min_le_left _ _
  have hhd_mem : ∀ μ ∈ ball μ₀ δ_H, ∀ h ∈ Ioo (-h_H) h_H, ∀ Y : Three,
      (μ, h ^ 2, scaleH h (ρ_Y Y)) ∈ A.heightDom := fun μ hμ h hh Y => by
    obtain ⟨h1, h2, h3⟩ := hρ_bd Y
    have habs : |h| < h_H := abs_lt.mpr hh
    have hsq_lt : h ^ 2 < η_hd := by
      have hl : |h| < Real.sqrt (min I.ε_inv η_hd) := habs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      calc h ^ 2 = |h| ^ 2 := (sq_abs h).symm
        _ < (Real.sqrt (min I.ε_inv η_hd)) ^ 2 := pow_lt_pow_left₀ hl (abs_nonneg _) (by norm_num)
        _ = min I.ε_inv η_hd := Real.sq_sqrt (lt_min I.hε_inv hη_hd).le
        _ ≤ η_hd := min_le_right _ _
    have hmul : |h| * (R_tot + 1) < η_hd :=
      (mul_lt_mul_of_pos_right (habs.trans_le (min_le_right _ _)) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    exact hhd_in μ hμ (h ^ 2) ⟨by nlinarith [sq_nonneg h, hη_hd], hsq_lt⟩ (scaleH h (ρ_Y Y))
      (by change |h * (ρ_Y Y).1| < η_hd; rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_lt hmul)
      (by change |h * (ρ_Y Y).2.1| < η_hd; rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_lt hmul)
      h3
  have hsc_in : ∀ h ∈ Ioo (-h_H) h_H, ∀ Y : Three,
      scaleH h (ρ_Y Y) ∈ ball ((0 : ℝ), (0 : ℝ), k₀) I.r_h := fun h hh Y =>
    hsc_ball h ((abs_lt.mpr hh).trans_le ((min_le_left _ _).trans (min_le_left _ _))) Y
  -- Define divided fields using `hadamardDiv` on `(Λ × Three) × ℝ`.
  let Q_fwd : (Λ × Three) × ℝ → ℝ := fun q => A.qFwd q.1.1 (q.2 ^ 2) (scaleH q.2 (ρ_Y q.1.2))
  let Q_inv : (Λ × Three) × ℝ → ℝ := fun q => I.qInv q.1.1 (q.2 ^ 2) (scaleH q.2 (ρ_Y q.1.2))
  let H_fwd : Λ → ℝ → Three → Three := fun μ h Y =>
    (A.pFwd μ (h ^ 2) (scaleH h (ρ_Y Y)),
     A.gFwd μ (h ^ 2) (scaleH h (ρ_Y Y)),
     hadamardDiv Q_fwd ((μ, Y), h))
  let H_inv : Λ → ℝ → Three → Three := fun μ h Y =>
    (I.pInv μ (h ^ 2) (scaleH h (ρ_Y Y)),
     I.gInv μ (h ^ 2) (scaleH h (ρ_Y Y)),
     hadamardDiv Q_inv ((μ, Y), h))
  let U_X : Set (Λ × Three) := ball μ₀ δ_H ×ˢ univ
  have hU_X : IsOpen U_X := isOpen_ball.prod isOpen_univ
  have harg_cd : ContDiff ℝ ∞ (fun q : (Λ × Three) × ℝ => (q.1.1, q.2 ^ 2, scaleH q.2 (ρ_Y q.1.2))) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.pow 2).prodMk (scaleH_contDiff.comp (contDiff_snd.prodMk (hρ_cd.comp (contDiff_snd.comp contDiff_fst)))))
  have hQ_fwd_cd : ContDiffOn ℝ (6 : ℕ) Q_fwd (U_X ×ˢ Ioo (-h_H) h_H) := fun q hq => by
    have hm := hhd_mem q.1.1 hq.1.1 q.2 hq.2 q.1.2
    exact ((A.qFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hm)).comp q
      ((harg_cd.of_le (by simp : ((6 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt)).contDiffWithinAt
  have hQ_inv_cd : ContDiffOn ℝ (6 : ℕ) Q_inv (U_X ×ˢ Ioo (-h_H) h_H) := fun q hq => by
    have hopen_G : IsOpen (ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), k₀) I.r_h)) :=
      isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
    have hε_in : q.2 ^ 2 ∈ Ioo (-I.ε_inv) I.ε_inv :=
      ⟨by nlinarith [sq_nonneg q.2, I.hε_inv], by
        have hl : |q.2| < Real.sqrt (min I.ε_inv η_hd) :=
          (abs_lt.mpr hq.2).trans_le ((min_le_left _ _).trans (min_le_right _ _))
        calc q.2 ^ 2 = |q.2| ^ 2 := (sq_abs q.2).symm
          _ < (Real.sqrt (min I.ε_inv η_hd)) ^ 2 := pow_lt_pow_left₀ hl (abs_nonneg _) (by norm_num)
          _ = min I.ε_inv η_hd := Real.sq_sqrt (lt_min I.hε_inv hη_hd).le
          _ ≤ I.ε_inv := min_le_left _ _⟩
    have hm : (q.1.1, q.2 ^ 2, scaleH q.2 (ρ_Y q.1.2)) ∈
        ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), k₀) I.r_h) :=
      ⟨ball_subset_ball (by dsimp [δ_H]; linarith [I.hδ_inv]) hq.1.1, hε_in, hsc_in q.2 hq.2 q.1.2⟩
    exact ((I.qInv_cd.contDiffAt (hopen_G.mem_nhds hm)).comp q
      ((harg_cd.of_le (by simp : ((6 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt)).contDiffWithinAt
  have hQ_fwd_0 : ∀ x ∈ U_X, Q_fwd (x, 0) = 0 := fun x hx => by
    change A.qFwd x.1 (0 ^ 2) (scaleH 0 (ρ_Y x.2)) = 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, scaleH, zero_mul]
    exact A.qFwd_zero x.1 (ball_subset_ball (by dsimp [δ_H]; linarith [I.hδ_inv, I.hδ_le]) hx.1) (ρ_Y x.2).2.2
  have hQ_inv_0 : ∀ x ∈ U_X, Q_inv (x, 0) = 0 := fun x hx => by
    change I.qInv x.1 (0 ^ 2) (scaleH 0 (ρ_Y x.2)) = 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, scaleH, zero_mul]
    exact I.qInv_zero x.1 (ball_subset_ball (by dsimp [δ_H]; linarith [I.hδ_inv]) hx.1) (ρ_Y x.2).2.2
      (by simpa [scaleH] using hsc_in 0 ⟨neg_lt_zero.mpr hh_H, hh_H⟩ x.2)
  have hH_fwd_cd : ContDiffOn ℝ (4 : ℕ) (fun q : Λ × Three × ℝ => H_fwd q.1 q.2.2 q.2.1)
      (ball μ₀ δ_H ×ˢ (univ ×ˢ Ioo (-h_H) h_H)) := by
    have hq_cd : ContDiffOn ℝ (5 : ℕ) (hadamardDiv Q_fwd) (U_X ×ˢ Ioo (-h_H) h_H) :=
      hadamardDiv_contDiffOn hU_X hh_H hQ_fwd_cd
    intro q hq
    have hmem_h : (q.1, q.2.2 ^ 2, scaleH q.2.2 (ρ_Y q.2.1)) ∈ A.heightDom :=
      hhd_mem q.1 hq.1 q.2.2 hq.2.2 q.2.1
    have harg_q : ContDiffAt ℝ (4 : ℕ) (fun p : Λ × Three × ℝ => (p.1, p.2.2 ^ 2, scaleH p.2.2 (ρ_Y p.2.1))) q :=
      contDiffAt_fst.prodMk ((contDiffAt_snd.snd.pow 2).prodMk
        ((scaleH_contDiff.of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp q
          (contDiffAt_snd.snd.prodMk ((hρ_cd.of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp q contDiffAt_snd.fst))))
    have hp := ((A.pFwd_cd.of_le (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).contDiffAt
      (A.isOpen_heightDom.mem_nhds hmem_h)).comp q harg_q
    have hg := ((A.gFwd_cd.of_le (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).contDiffAt
      (A.isOpen_heightDom.mem_nhds hmem_h)).comp q harg_q
    have hd := ((hq_cd.of_le (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))).contDiffAt
      ((hU_X.prod isOpen_Ioo).mem_nhds ⟨⟨hq.1, trivial⟩, hq.2.2⟩)).comp q
      ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
    exact (hp.prodMk (hg.prodMk hd)).contDiffWithinAt
  have hH_inv_cd : ContDiffOn ℝ (4 : ℕ) (fun q : Λ × Three × ℝ => H_inv q.1 q.2.2 q.2.1)
      (ball μ₀ δ_H ×ˢ (univ ×ˢ Ioo (-h_H) h_H)) := by
    have hq_cd : ContDiffOn ℝ (5 : ℕ) (hadamardDiv Q_inv) (U_X ×ˢ Ioo (-h_H) h_H) :=
      hadamardDiv_contDiffOn hU_X hh_H hQ_inv_cd
    have hopen_G : IsOpen (ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), k₀) I.r_h)) :=
      isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
    intro q hq
    have hε_in : q.2.2 ^ 2 ∈ Ioo (-I.ε_inv) I.ε_inv :=
      ⟨by nlinarith [sq_nonneg q.2.2, I.hε_inv], by
        have hl : |q.2.2| < Real.sqrt (min I.ε_inv η_hd) :=
          (abs_lt.mpr hq.2.2).trans_le ((min_le_left _ _).trans (min_le_right _ _))
        calc q.2.2 ^ 2 = |q.2.2| ^ 2 := (sq_abs q.2.2).symm
          _ < (Real.sqrt (min I.ε_inv η_hd)) ^ 2 := pow_lt_pow_left₀ hl (abs_nonneg _) (by norm_num)
          _ = min I.ε_inv η_hd := Real.sq_sqrt (lt_min I.hε_inv hη_hd).le
          _ ≤ I.ε_inv := min_le_left _ _⟩
    have hmem_G : (q.1, q.2.2 ^ 2, scaleH q.2.2 (ρ_Y q.2.1)) ∈
        ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), k₀) I.r_h) :=
      ⟨ball_subset_ball (by dsimp [δ_H]; linarith [I.hδ_inv]) hq.1, hε_in, hsc_in q.2.2 hq.2.2 q.2.1⟩
    have harg_q : ContDiffAt ℝ (4 : ℕ) (fun p : Λ × Three × ℝ => (p.1, p.2.2 ^ 2, scaleH p.2.2 (ρ_Y p.2.1))) q :=
      contDiffAt_fst.prodMk ((contDiffAt_snd.snd.pow 2).prodMk
        ((scaleH_contDiff.of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp q
          (contDiffAt_snd.snd.prodMk ((hρ_cd.of_le (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp q contDiffAt_snd.fst))))
    have hp := ((I.pInv_cd.of_le (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))).contDiffAt
      (hopen_G.mem_nhds hmem_G)).comp q harg_q
    have hg := ((I.gInv_cd.of_le (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))).contDiffAt
      (hopen_G.mem_nhds hmem_G)).comp q harg_q
    have hd := ((hq_cd.of_le (by norm_cast : ((4 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))).contDiffAt
      ((hU_X.prod isOpen_Ioo).mem_nhds ⟨⟨hq.1, trivial⟩, hq.2.2⟩)).comp q
      ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
    exact (hp.prodMk (hg.prodMk hd)).contDiffWithinAt
  have hzero_gen : ∀ (μ : Λ) (hμ : μ ∈ ball μ₀ δ_H) (Y : Three),
      |Y.1| ≤ R_big + 1 → |Y.2.1| ≤ R_big + 1 → |Y.2.2 - k₀| ≤ r_M_mid →
      H_fwd μ 0 Y = limField (limParamOf A μ) Y ∧ H_inv μ 0 Y = limField (limParamOf A μ) Y := by
    intro μ hμ Y hY1 hY2 hY3
    have hμ_inv : μ ∈ ball μ₀ I.δ_inv := ball_subset_ball (by dsimp [δ_H]; linarith [I.hδ_inv]) hμ
    have hμ_a : μ ∈ ball μ₀ A.δ_a := ball_subset_ball I.hδ_le hμ_inv
    have hρY : ρ_Y Y = Y := hρ_id_mid Y hY1 hY2 hY3
    have hw_in : ((0 : ℝ), (0 : ℝ), Y.2.2) ∈ ball ((0 : ℝ), (0 : ℝ), k₀) I.r_h := by
      rw [← hρY]; simpa [scaleH] using hsc_in 0 ⟨neg_lt_zero.mpr hh_H, hh_H⟩ Y
    have hhd_0 : (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), Y.2.2)) ∈ A.heightDom := by
      rw [← hρY]; simpa [scaleH] using hhd_mem μ hμ 0 ⟨neg_lt_zero.mpr hh_H, hh_H⟩ Y
    have hderiv_q : ∀ {q_fn : Λ → ℝ → Three → ℝ} {Q_fn : (Λ × Three) × ℝ → ℝ},
        (∀ p, Q_fn p = q_fn p.1.1 (p.2 ^ 2) (scaleH p.2 (ρ_Y p.1.2))) →
        ContDiffAt ℝ 1 (fun p : Λ × ℝ × Three => q_fn p.1 p.2.1 p.2.2) (μ, 0, (0, 0, Y.2.2)) →
        HasFDerivAt (fun w : Three => q_fn μ 0 w)
          ((Y.2.2 - A.aCoef μ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
           e (A.a μ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
          (0, 0, Y.2.2) →
        hadamardDiv Q_fn ((μ, Y), 0) = (Y.2.2 - A.aCoef μ) * Y.1 + e (A.a μ) * Y.2.1 := by
      intro q_fn Q_fn hQ_eq hq_at hq_fd
      rw [hadamardDiv_zero]
      have hQ_at : ContDiffAt ℝ 1 Q_fn ((μ, Y), 0) := by
        let q_u : Λ × ℝ × Three → ℝ := fun p => q_fn p.1 p.2.1 p.2.2
        have harg : ContDiffAt ℝ 1 (fun p : (Λ × Three) × ℝ => (p.1.1, p.2 ^ 2, scaleH p.2 (ρ_Y p.1.2))) ((μ, Y), 0) :=
          (harg_cd.of_le (by simp : ((1 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt
        have hq_u : ContDiffAt ℝ 1 q_u ((μ, Y).1, (0 : ℝ) ^ 2, scaleH 0 (ρ_Y (μ, Y).2)) := by
          simpa [q_u, scaleH, hρY] using hq_at
        exact (ContDiffAt.comp (g := q_u) (f := fun p : (Λ × Three) × ℝ => (p.1.1, p.2 ^ 2, scaleH p.2 (ρ_Y p.1.2)))
          ((μ, Y), (0 : ℝ)) hq_u harg).congr_of_eventuallyEq
          (Eventually.of_forall fun p => hQ_eq p)
      have hline : HasDerivAt (fun t : ℝ => ((μ, Y), t)) (((0 : Λ), (0 : Three)), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) (μ, Y)).prodMk (hasDerivAt_id' (0 : ℝ))
      have h1 : HasDerivAt (fun t : ℝ => Q_fn ((μ, Y), t)) (fderiv ℝ Q_fn ((μ, Y), 0) (0, 1)) 0 := by
        have hc := (hQ_at.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hline
        exact hc.congr_deriv rfl
      have h2 : HasDerivAt (fun t : ℝ => q_fn μ (t ^ 2) (scaleH t Y))
          ((Y.2.2 - A.aCoef μ) * Y.1 + e (A.a μ) * Y.2.1) 0 := by
        let q_u : Λ × ℝ × Three → ℝ := fun p => q_fn p.1 p.2.1 p.2.2
        have hε_d : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        have hsc_d : HasDerivAt (fun t : ℝ => scaleH t Y) (Y.1, Y.2.1, 0) 0 :=
          ((hasDerivAt_id' 0).mul_const Y.1 |>.congr_deriv (one_mul Y.1)).prodMk
            (((hasDerivAt_id' 0).mul_const Y.2.1 |>.congr_deriv (one_mul Y.2.1)).prodMk
              (hasDerivAt_const 0 Y.2.2))
        have hq_d : HasFDerivAt q_u (fderiv ℝ q_u (μ, (0 : ℝ) ^ 2, scaleH 0 Y)) (μ, (0 : ℝ) ^ 2, scaleH 0 Y) := by
          simpa [q_u, scaleH] using (hq_at.differentiableAt (by norm_num)).hasFDerivAt
        have hfull_d := hq_d.comp_hasDerivAt 0
          ((hasDerivAt_const 0 μ).prodMk (hε_d.prodMk hsc_d))
        have hslice_d : fderiv ℝ q_u (μ, 0, (0, 0, Y.2.2)) (0, 0, (Y.1, Y.2.1, 0)) =
            (Y.2.2 - A.aCoef μ) * Y.1 + e (A.a μ) * Y.2.1 := by
          have hin : HasFDerivAt (fun w : Three => (μ, (0 : ℝ), w))
              ((0 : Three →L[ℝ] Λ).prod ((0 : Three →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Three))) (0, 0, Y.2.2) :=
            (hasFDerivAt_const μ _).prodMk ((hasFDerivAt_const (0 : ℝ) _).prodMk (hasFDerivAt_id _))
          have hq_u0 : HasFDerivAt q_u (fderiv ℝ q_u (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), Y.2.2))) (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), Y.2.2)) :=
            (hq_at.differentiableAt (by norm_num)).hasFDerivAt
          have hcmp := (HasFDerivAt.comp (g := q_u) (f := fun w : Three => (μ, (0 : ℝ), w))
            (0, 0, Y.2.2) hq_u0 hin).unique hq_fd
          have happ := congrArg (fun L : Three →L[ℝ] ℝ => L (Y.1, Y.2.1, 0)) hcmp
          simpa [q_u, ContinuousLinearMap.comp_apply] using happ
        exact hfull_d.congr_deriv (by simpa [scaleH] using hslice_d)
      have h2' : HasDerivAt (fun t : ℝ => Q_fn ((μ, Y), t))
          ((Y.2.2 - A.aCoef μ) * Y.1 + e (A.a μ) * Y.2.1) 0 :=
        h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp only [hQ_eq, hρY])
      exact h1.unique h2'
    have hopen_G : IsOpen (ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), k₀) I.r_h)) :=
      isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
    have hf3 := hderiv_q (fun _ => rfl)
      ((A.qFwd_cd.of_le (by norm_cast : ((1 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).contDiffAt (A.isOpen_heightDom.mem_nhds hhd_0))
      (A.hasFDerivAt_qFwd_zero hμ_a Y.2.2)
    have hi3 := hderiv_q (fun _ => rfl)
      ((I.qInv_cd.of_le (by norm_cast : ((1 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).contDiffAt
        (hopen_G.mem_nhds ⟨hμ_inv, ⟨neg_lt_zero.mpr I.hε_inv, I.hε_inv⟩, hw_in⟩))
      (I.qInv_zero_fderiv μ hμ_inv Y.2.2 hw_in)
    refine ⟨?_, ?_⟩
    · refine Prod.ext ?_ (Prod.ext ?_ hf3)
      · change A.pFwd μ (0 ^ 2) (scaleH 0 (ρ_Y Y)) = Y.2.2
        simp [scaleH, hρY, A.pFwd_zero μ Y.2.2]
      · change A.gFwd μ (0 ^ 2) (scaleH 0 (ρ_Y Y)) = v (A.a μ)
        simp [scaleH, hρY, A.gFwd_zero μ Y.2.2]
    · refine Prod.ext ?_ (Prod.ext ?_ hi3)
      · change I.pInv μ (0 ^ 2) (scaleH 0 (ρ_Y Y)) = Y.2.2
        simp [scaleH, hρY, I.pInv_zero μ hμ_inv Y.2.2 hw_in]
      · change I.gInv μ (0 ^ 2) (scaleH 0 (ρ_Y Y)) = v (A.a μ)
        simp [scaleH, hρY, I.gInv_zero μ hμ_inv Y.2.2 hw_in]
  -- Extract uniform `C^2` bounds on the compact set `closedBall μ₀ (δ_H/2) ×ˢ K_Y ×ˢ Icc (-h_H/2) (h_H/2)`!
  let δ_H' : ℝ := δ_H / 2
  let K_comp : Set (Λ × Three × ℝ) :=
    closedBall μ₀ δ_H' ×ˢ ((Icc (-R_big) R_big ×ˢ (Icc (-R_big) R_big ×ˢ Icc (k₀ - r_M) (k₀ + r_M))) ×ˢ Icc (-h_H / 2) (h_H / 2))
  have hK_cpct : IsCompact K_comp :=
    (isCompact_closedBall _ _).prod ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc)
  have hK_sub : K_comp ⊆ ball μ₀ δ_H ×ˢ (univ ×ˢ Ioo (-h_H) h_H) := fun q hq =>
    ⟨mem_ball.mpr ((mem_closedBall.mp hq.1).trans_lt (half_lt_self hδ_H)), trivial,
     ⟨by linarith only [hq.2.2.1, hh_H], by linarith only [hq.2.2.2, hh_H]⟩⟩
  have hopen_big : IsOpen (ball μ₀ δ_H ×ˢ ((univ : Set Three) ×ˢ Ioo (-h_H) h_H)) :=
    isOpen_ball.prod (isOpen_univ.prod isOpen_Ioo)
  have hbd_fn : ∀ (H : Λ → ℝ → Three → Three),
      ContDiffOn ℝ (4 : ℕ) (fun q : Λ × Three × ℝ => H q.1 q.2.2 q.2.1)
        (ball μ₀ δ_H ×ˢ (univ ×ˢ Ioo (-h_H) h_H)) →
      ∃ C : ℝ, 0 < C ∧ ∀ q ∈ K_comp,
        ‖fderiv ℝ (fun p : Λ × Three × ℝ => H p.1 p.2.2 p.2.1) q‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ (fun p : Λ × Three × ℝ => H p.1 p.2.2 p.2.1)) q‖ ≤ C := by
    intro H hcd
    let G_fn : Λ × Three × ℝ → Three := fun q => H q.1 q.2.2 q.2.1
    have h1 := (hcd.continuousOn_fderiv_of_isOpen hopen_big (by norm_num)).mono hK_sub
    have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ G_fn)) K_comp :=
      ((hcd.fderiv_of_isOpen hopen_big (m := (3 : ℕ)) (by norm_num)).continuousOn_fderiv_of_isOpen
        hopen_big (by norm_num)).mono hK_sub
    obtain ⟨C1, hC1⟩ := hK_cpct.exists_bound_of_continuousOn h1
    let S_u : Set (Λ × Three × ℝ) := closedBall 0 1
    have h2_cpct : IsCompact (K_comp ×ˢ (S_u ×ˢ S_u)) :=
      hK_cpct.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have h2_cont : ContinuousOn (fun w : (Λ × Three × ℝ) × (Λ × Three × ℝ) × (Λ × Three × ℝ) =>
        fderiv ℝ (fderiv ℝ G_fn) w.1 w.2.1 w.2.2) (K_comp ×ˢ (S_u ×ˢ S_u)) := fun w hw => by
      have hf2 : ContDiffAt ℝ (2 : ℕ) (fderiv ℝ (fderiv ℝ G_fn)) w.1 :=
        ((hcd.contDiffAt (hopen_big.mem_nhds (hK_sub hw.1))).fderiv_right (m := (3 : ℕ)) (by norm_num)).fderiv_right
          (m := (2 : ℕ)) (by norm_num)
      exact (((hf2.comp w contDiffAt_fst).clm_apply (contDiffAt_snd.fst)).clm_apply
        (contDiffAt_snd.snd)).continuousAt.continuousWithinAt
    obtain ⟨C2, hC2⟩ := h2_cpct.exists_bound_of_continuousOn h2_cont
    have hC2_nn : 0 ≤ max C2 0 := le_max_right _ _
    have hC2_op : ∀ q ∈ K_comp, ‖fderiv ℝ (fderiv ℝ G_fn) q‖ ≤ max C2 0 := fun q hq => by
      refine ContinuousLinearMap.opNorm_le_bound _ hC2_nn fun v =>
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC2_nn (norm_nonneg v)) fun w => ?_
      by_cases hv : v = 0
      · simp [hv]
      by_cases hw : w = 0
      · simp [hw]
      have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let v1 := (‖v‖⁻¹) • v
      let w1 := (‖w‖⁻¹) • w
      have hv1 : v1 ∈ S_u := by simp [S_u, v1, norm_smul, hvp.ne']
      have hw1 : w1 ∈ S_u := by simp [S_u, w1, norm_smul, hwp.ne']
      have hbd1 : ‖fderiv ℝ (fderiv ℝ G_fn) q v1 w1‖ ≤ max C2 0 :=
        (hC2 (q, v1, w1) ⟨hq, hv1, hw1⟩).trans (le_max_left _ _)
      have hscale : fderiv ℝ (fderiv ℝ G_fn) q v w =
          (‖v‖ * ‖w‖) • fderiv ℝ (fderiv ℝ G_fn) q v1 w1 := by
        simp [v1, w1, map_smul, smul_smul]; rw [mul_assoc, ← mul_assoc ‖w‖, mul_inv_cancel₀ hwp.ne', one_mul,
          mul_inv_cancel₀ hvp.ne', one_smul]
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hvp hwp)]
      calc (‖v‖ * ‖w‖) * ‖fderiv ℝ (fderiv ℝ G_fn) q v1 w1‖
          ≤ (‖v‖ * ‖w‖) * max C2 0 := mul_le_mul_of_nonneg_left hbd1 (mul_pos hvp hwp).le
        _ = max C2 0 * ‖v‖ * ‖w‖ := by ring
    refine ⟨max (max C1 (max C2 0)) 1, by positivity, fun q hq =>
      ⟨(hC1 q hq).trans ((le_max_left _ _).trans (le_max_left _ _)),
       (hC2_op q hq).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
  obtain ⟨Cf, hCf, hCf_bd⟩ := hbd_fn H_fwd hH_fwd_cd
  obtain ⟨Ci, hCi, hCi_bd⟩ := hbd_fn H_inv hH_inv_cd
  have hmv_bounds : ∀ (H : Λ → ℝ → Three → Three) (C : ℝ) (hC : 0 < C),
      ContDiffOn ℝ (4 : ℕ) (fun q : Λ × Three × ℝ => H q.1 q.2.2 q.2.1)
        (ball μ₀ δ_H ×ˢ (univ ×ˢ Ioo (-h_H) h_H)) →
      (∀ q ∈ K_comp,
        ‖fderiv ℝ (fun p : Λ × Three × ℝ => H p.1 p.2.2 p.2.1) q‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ (fun p : Λ × Three × ℝ => H p.1 p.2.2 p.2.1)) q‖ ≤ C) →
      (∀ μ ∈ ball μ₀ δ_H', ∀ Y, |Y.1| ≤ R_big + 1 → |Y.2.1| ≤ R_big + 1 → |Y.2.2 - k₀| ≤ r_M_mid →
        H μ 0 Y = limField (limParamOf A μ) Y) →
      ∀ μ ∈ ball μ₀ δ_H', ∀ h ∈ Icc (-h_H / 2) (h_H / 2),
      ∀ Y, |Y.1| ≤ R_big → |Y.2.1| ≤ R_big → |Y.2.2 - k₀| ≤ r_M →
        ‖H μ h Y - limField (limParamOf A μ) Y‖ ≤ C * |h| ∧
        ‖fderiv ℝ (H μ h) Y - fderiv ℝ (limField (limParamOf A μ)) Y‖ ≤ C * |h| ∧
        ‖fderiv ℝ (H μ h) Y‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ (H μ h)) Y‖ ≤ C := by
    intro H C hC hcd hbd h0 μ hμ h hh Y hY1 hY2 hY3
    let G_fn : Λ × Three × ℝ → Three := fun q => H q.1 q.2.2 q.2.1
    let inY : Three → Λ × Three × ℝ := fun Z => (μ, Z, h)
    let L_in : Three →L[ℝ] Λ × Three × ℝ :=
      (0 : Three →L[ℝ] Λ).prod ((ContinuousLinearMap.id ℝ Three).prod (0 : Three →L[ℝ] ℝ))
    have hLin_norm : ‖L_in‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simp [L_in, Prod.norm_def]
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (μ, Y, t * h) ∈ K_comp := fun t ht => by
      refine ⟨ball_subset_closedBall hμ, ⟨abs_le.mp hY1, abs_le.mp hY2,
        ⟨by linarith only [(abs_le.mp hY3).1], by linarith only [(abs_le.mp hY3).2]⟩⟩, ?_⟩
      exact ⟨by nlinarith only [ht.1, ht.2, hh.1, hh.2], by nlinarith only [ht.1, ht.2, hh.1, hh.2]⟩
    have hc0 : ‖H μ h Y - limField (limParamOf A μ) Y‖ ≤ C * |h| := by
      rw [← h0 μ hμ Y (by linarith only [hY1]) (by linarith only [hY2]) (hY3.trans hr_M_mid.le)]
      have hdiff : ∀ s ∈ Icc (min 0 h) (max 0 h), (μ, Y, s) ∈ K_comp := fun s hs =>
        ⟨ball_subset_closedBall hμ, ⟨abs_le.mp hY1, abs_le.mp hY2,
          ⟨by linarith only [(abs_le.mp hY3).1], by linarith only [(abs_le.mp hY3).2]⟩⟩,
         ⟨(le_min (show -h_H / 2 ≤ 0 by linarith [hh_H]) hh.1).trans hs.1,
          hs.2.trans (max_le (show (0 : ℝ) ≤ h_H / 2 by linarith [hh_H]) hh.2)⟩⟩
      have hmv := (convex_Icc (min 0 h) (max 0 h)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ => G_fn (μ, Y, s))
        (f' := fun s : ℝ => fderiv ℝ G_fn (μ, Y, s) (0, 0, 1))
        (fun s hs => by
          have hmem := hK_sub (hdiff s hs)
          have hd := (hcd.contDiffAt (hopen_big.mem_nhds hmem)).differentiableAt (by norm_num) |>.hasFDerivAt
          have hin : HasDerivAt (fun t : ℝ => (μ, Y, t)) ((0 : Λ), (0 : Three), (1 : ℝ)) s :=
            (hasDerivAt_const s μ).prodMk ((hasDerivAt_const s Y).prodMk (hasDerivAt_id' s))
          exact (hd.comp_hasDerivAt s hin).hasDerivWithinAt)
        (fun s hs => ((fderiv ℝ G_fn (μ, Y, s)).le_opNorm (0, 0, 1)).trans (by
          have hn : ‖((0 : Λ), (0 : Three), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
          exact (mul_le_mul (hbd _ (hdiff s hs)).1 hn (norm_nonneg _) hC.le).trans_eq (mul_one C)))
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      simpa [G_fn, Real.norm_eq_abs] using hmv
    have hfd_slice : ∀ s ∈ Icc (-h_H / 2) (h_H / 2), ∀ Z,
        fderiv ℝ (H μ s) Z = (fderiv ℝ G_fn (μ, Z, s)).comp L_in := fun s hs Z => by
      have hmem : (μ, Z, s) ∈ ball μ₀ δ_H ×ˢ (univ ×ˢ Ioo (-h_H) h_H) :=
        ⟨ball_subset_ball (half_le_self hδ_H.le) hμ, trivial, ⟨by linarith only [hs.1, hh_H], by linarith only [hs.2, hh_H]⟩⟩
      have hd := (hcd.contDiffAt (hopen_big.mem_nhds hmem)).differentiableAt (by norm_num) |>.hasFDerivAt
      have hin : HasFDerivAt (fun W : Three => (μ, W, s)) L_in Z :=
        (hasFDerivAt_const μ Z).prodMk ((hasFDerivAt_id Z).prodMk (hasFDerivAt_const s Z))
      exact (hd.comp Z hin).fderiv
    have hq_mem : (μ, Y, h) ∈ K_comp := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
    have hq0_mem : (μ, Y, (0 : ℝ)) ∈ K_comp := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
    have hfd_0_eq : fderiv ℝ (H μ 0) Y = fderiv ℝ (limField (limParamOf A μ)) Y := by
      let U_open : Set Three := {Z | |Z.1| < R_big + 1 ∧ |Z.2.1| < R_big + 1 ∧ |Z.2.2 - k₀| < r_M_mid}
      have hU_open : IsOpen U_open :=
        ((isOpen_lt continuous_fst.abs continuous_const).inter
          ((isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const).inter
           (isOpen_lt ((continuous_snd.comp continuous_snd).sub continuous_const).abs continuous_const)))
      have hY_in : Y ∈ U_open := ⟨by linarith only [hY1], by linarith only [hY2], hY3.trans_lt hr_M_mid⟩
      have hev : H μ 0 =ᶠ[𝓝 Y] limField (limParamOf A μ) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hY_in) fun Z hZ => h0 μ hμ Z hZ.1.le hZ.2.1.le hZ.2.2.le
      exact hev.fderiv_eq
    have hc1 : ‖fderiv ℝ (H μ h) Y - fderiv ℝ (limField (limParamOf A μ)) Y‖ ≤ C * |h| := by
      rw [← hfd_0_eq, hfd_slice h hh Y, hfd_slice 0 ⟨by linarith [hh_H], by linarith [hh_H]⟩ Y]
      have hdiff : ∀ s ∈ Icc (min 0 h) (max 0 h), (μ, Y, s) ∈ K_comp := fun s hs =>
        ⟨ball_subset_closedBall hμ, ⟨abs_le.mp hY1, abs_le.mp hY2,
          ⟨by linarith only [(abs_le.mp hY3).1], by linarith only [(abs_le.mp hY3).2]⟩⟩,
         ⟨by linarith only [hs.1, le_min (show -h_H / 2 ≤ 0 by linarith [hh_H]) hh.1],
          by linarith only [hs.2, max_le (show (0 : ℝ) ≤ h_H / 2 by linarith [hh_H]) hh.2]⟩⟩
      have hmv := (convex_Icc (min 0 h) (max 0 h)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s : ℝ => fderiv ℝ G_fn (μ, Y, s))
        (f' := fun s : ℝ => fderiv ℝ (fderiv ℝ G_fn) (μ, Y, s) (0, 0, 1))
        (fun s hs => by
          have hmem := hK_sub (hdiff s hs)
          have hd := ((hcd.contDiffAt (hopen_big.mem_nhds hmem)).fderiv_right (m := (3 : ℕ)) (by norm_num)).differentiableAt
            (by norm_num) |>.hasFDerivAt
          have hin : HasDerivAt (fun t : ℝ => (μ, Y, t)) ((0 : Λ), (0 : Three), (1 : ℝ)) s :=
            (hasDerivAt_const s μ).prodMk ((hasDerivAt_const s Y).prodMk (hasDerivAt_id' s))
          exact (hd.comp_hasDerivAt s hin).hasDerivWithinAt)
        (fun s hs => ((fderiv ℝ (fderiv ℝ G_fn) (μ, Y, s)).le_opNorm (0, 0, 1)).trans (by
          have hn : ‖((0 : Λ), (0 : Three), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
          exact (mul_le_mul (hbd _ (hdiff s hs)).2 hn (norm_nonneg _) hC.le).trans_eq (mul_one C)))
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖(fderiv ℝ G_fn (μ, Y, h) - fderiv ℝ G_fn (μ, Y, 0)) (L_in v)‖ ≤ _
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (by simpa [Real.norm_eq_abs] using hmv)
        ((L_in.le_opNorm v).trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hLin_norm (norm_nonneg v)))
        (norm_nonneg _) (by positivity))
    have hb1 : ‖fderiv ℝ (H μ h) Y‖ ≤ C := by
      rw [hfd_slice h hh Y]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (hbd _ hq_mem).1 hLin_norm (norm_nonneg _) hC.le).trans_eq (mul_one C))
    have hb2 : ‖fderiv ℝ (fderiv ℝ (H μ h)) Y‖ ≤ C := by
      have hfn : fderiv ℝ (H μ h) = fun Z => (fderiv ℝ G_fn (μ, Z, h)).comp L_in :=
        funext fun Z => hfd_slice h hh Z
      rw [hfn]
      have hd1 := ((hcd.contDiffAt (hopen_big.mem_nhds (hK_sub hq_mem))).fderiv_right (m := (3 : ℕ)) (by norm_num)).differentiableAt
        (by norm_num) |>.hasFDerivAt
      have hin : HasFDerivAt (fun Z : Three => (μ, Z, h)) L_in Y :=
        (hasFDerivAt_const μ Y).prodMk ((hasFDerivAt_id Y).prodMk (hasFDerivAt_const h Y))
      have hd2 := (((ContinuousLinearMap.compL ℝ Three (Λ × Three × ℝ) Three).flip L_in).hasFDerivAt.comp Y
        (hd1.comp Y hin)).fderiv
      change fderiv ℝ (fun Z => (fderiv ℝ G_fn (μ, Z, h)).comp L_in) Y = _ at hd2
      rw [hd2]
      refine ContinuousLinearMap.opNorm_le_bound _ hC.le fun v =>
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le (norm_nonneg v)) fun w => ?_
      change ‖fderiv ℝ (fderiv ℝ G_fn) (μ, Y, h) (L_in v) (L_in w)‖ ≤ C * ‖v‖ * ‖w‖
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hbd _ hq_mem).2 ((L_in.le_opNorm v).trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hLin_norm (norm_nonneg v)))
            (norm_nonneg _) hC.le))
          ((L_in.le_opNorm w).trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hLin_norm (norm_nonneg w)))
          (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg v)))
    exact ⟨hc0, hc1, hb1, hb2⟩
  refine ⟨{
    δ_H := δ_H'
    h_H := h_H
    C_H := max Cf Ci
    H_fwd := H_fwd
    H_inv := H_inv
    hδ_H := half_pos hδ_H
    hδ_le := by dsimp [δ_H', δ_H]; linarith [I.hδ_inv]
    hh_H := hh_H
    hh_sq := hh_sq
    hC_H := lt_of_lt_of_le hCf (le_max_left _ _)
    fwd_cd := hH_fwd_cd.mono (prod_mono (ball_subset_ball (half_le_self hδ_H.le)) (prod_mono (subset_univ _) subset_rfl))
    inv_cd := hH_inv_cd.mono (prod_mono (ball_subset_ball (half_le_self hδ_H.le)) (prod_mono (subset_univ _) subset_rfl))
    fwd_zero := fun μ hμ Y h1 h2 h3 =>
      (hzero_gen μ (ball_subset_ball (half_le_self hδ_H.le) hμ) Y h1.le h2.le (h3.trans hr_M_mid.le)).1
    inv_zero := fun μ hμ Y h1 h2 h3 =>
      (hzero_gen μ (ball_subset_ball (half_le_self hδ_H.le) hμ) Y h1.le h2.le (h3.trans hr_M_mid.le)).2
    fwd_eq := fun μ hμ h hh Y h1 h2 h3 => by
      have hρY := hρ_id Y h1 h2 h3
      have hμ' := ball_subset_ball (half_le_self hδ_H.le) hμ
      have hh' : h ∈ Ioo (-h_H) h_H := ⟨by linarith [hh.1, hh_H], hh.2⟩
      refine ⟨by rw [← hρY]; exact hsc_in h hh' Y, by rw [← hρY]; exact hhd_mem μ hμ' h hh' Y, ?_⟩
      have hdiv := hadamardDiv_mul hU_X hh_H (hQ_fwd_cd.of_le (by norm_cast : ((1 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ)))
        hQ_fwd_0 (p := ((μ, Y), h)) ⟨⟨hμ', trivial⟩, hh'⟩
      change A.qFwd μ (h ^ 2) (scaleH h (ρ_Y Y)) = h * hadamardDiv Q_fwd ((μ, Y), h) at hdiv
      rw [hρY] at hdiv
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change h * Y.1 + h ^ 2 * A.pFwd μ (h ^ 2) (scaleH h Y) = h * (Y.1 + h * A.pFwd μ (h ^ 2) (scaleH h (ρ_Y Y)))
        rw [hρY]; ring
      · change h * Y.2.1 + h ^ 2 * A.gFwd μ (h ^ 2) (scaleH h Y) = h * (Y.2.1 + h * A.gFwd μ (h ^ 2) (scaleH h (ρ_Y Y)))
        rw [hρY]; ring
      · change Y.2.2 + A.qFwd μ (h ^ 2) (scaleH h Y) = Y.2.2 + h * hadamardDiv Q_fwd ((μ, Y), h)
        rw [hdiv]
    inv_eq := fun μ hμ h hh Y h1 h2 h3 => by
      have hρY := hρ_id Y h1 h2 h3
      have hμ' := ball_subset_ball (half_le_self hδ_H.le) hμ
      have hh' : h ∈ Ioo (-h_H) h_H := ⟨by linarith [hh.1, hh_H], hh.2⟩
      refine ⟨by rw [← hρY]; exact hsc_in h hh' Y, ?_⟩
      have hdiv := hadamardDiv_mul hU_X hh_H (hQ_inv_cd.of_le (by norm_cast : ((1 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ)))
        hQ_inv_0 (p := ((μ, Y), h)) ⟨⟨hμ', trivial⟩, hh'⟩
      change I.qInv μ (h ^ 2) (scaleH h (ρ_Y Y)) = h * hadamardDiv Q_inv ((μ, Y), h) at hdiv
      rw [hρY] at hdiv
      rw [I.Gh_eq]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change h * Y.1 - h ^ 2 * I.pInv μ (h ^ 2) (scaleH h Y) = h * (Y.1 - h * I.pInv μ (h ^ 2) (scaleH h (ρ_Y Y)))
        rw [hρY]; ring
      · change h * Y.2.1 - h ^ 2 * I.gInv μ (h ^ 2) (scaleH h Y) = h * (Y.2.1 - h * I.gInv μ (h ^ 2) (scaleH h (ρ_Y Y)))
        rw [hρY]; ring
      · change Y.2.2 - I.qInv μ (h ^ 2) (scaleH h Y) = Y.2.2 - h * hadamardDiv Q_inv ((μ, Y), h)
        rw [hdiv]
    fwd_c0 := fun μ hμ h hh Y h1 h2 h3 =>
      (hmv_bounds H_fwd Cf hCf hH_fwd_cd hCf_bd (fun μ' hμ' Y' a1 a2 a3 => (hzero_gen μ' (ball_subset_ball (half_le_self hδ_H.le) hμ') Y' a1 a2 a3).1)
        μ hμ h hh Y h1 h2 h3).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    inv_c0 := fun μ hμ h hh Y h1 h2 h3 =>
      (hmv_bounds H_inv Ci hCi hH_inv_cd hCi_bd (fun μ' hμ' Y' a1 a2 a3 => (hzero_gen μ' (ball_subset_ball (half_le_self hδ_H.le) hμ') Y' a1 a2 a3).2)
        μ hμ h hh Y h1 h2 h3).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    fwd_c1 := fun μ hμ h hh Y h1 h2 h3 =>
      (hmv_bounds H_fwd Cf hCf hH_fwd_cd hCf_bd (fun μ' hμ' Y' a1 a2 a3 => (hzero_gen μ' (ball_subset_ball (half_le_self hδ_H.le) hμ') Y' a1 a2 a3).1)
        μ hμ h hh Y h1 h2 h3).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    inv_c1 := fun μ hμ h hh Y h1 h2 h3 =>
      (hmv_bounds H_inv Ci hCi hH_inv_cd hCi_bd (fun μ' hμ' Y' a1 a2 a3 => (hzero_gen μ' (ball_subset_ball (half_le_self hδ_H.le) hμ') Y' a1 a2 a3).2)
        μ hμ h hh Y h1 h2 h3).2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    fwd_b1 := fun μ hμ h hh Y h1 h2 h3 =>
      (hmv_bounds H_fwd Cf hCf hH_fwd_cd hCf_bd (fun μ' hμ' Y' a1 a2 a3 => (hzero_gen μ' (ball_subset_ball (half_le_self hδ_H.le) hμ') Y' a1 a2 a3).1)
        μ hμ h hh Y h1 h2 h3).2.2.1.trans (le_max_left _ _)
    inv_b1 := fun μ hμ h hh Y h1 h2 h3 =>
      (hmv_bounds H_inv Ci hCi hH_inv_cd hCi_bd (fun μ' hμ' Y' a1 a2 a3 => (hzero_gen μ' (ball_subset_ball (half_le_self hδ_H.le) hμ') Y' a1 a2 a3).2)
        μ hμ h hh Y h1 h2 h3).2.2.1.trans (le_max_right _ _)
    fwd_b2 := fun μ hμ h hh Y h1 h2 h3 =>
      (hmv_bounds H_fwd Cf hCf hH_fwd_cd hCf_bd (fun μ' hμ' Y' a1 a2 a3 => (hzero_gen μ' (ball_subset_ball (half_le_self hδ_H.le) hμ') Y' a1 a2 a3).1)
        μ hμ h hh Y h1 h2 h3).2.2.2.trans (le_max_left _ _)
    inv_b2 := fun μ hμ h hh Y h1 h2 h3 =>
      (hmv_bounds H_inv Ci hCi hH_inv_cd hCi_bd (fun μ' hμ' Y' a1 a2 a3 => (hzero_gen μ' (ball_subset_ball (half_le_self hδ_H.le) hμ') Y' a1 a2 a3).2)
        μ hμ h hh Y h1 h2 h3).2.2.2.trans (le_max_right _ _)
  }⟩

/-! ### 2. Generic discrete Grönwall comparison for `Φ^[N]` and `fderiv ℝ (Φ^[N])` -/

/-- One-step Taylor bound for a `C^2` curve `w : ℝ → Three` with `w'(t) = V(w(t))`. -/
lemma flow_taylor_step {w : ℝ → Three} {V : Three → Three} {a b s t M_w : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hw_d : ∀ u ∈ Icc a b, HasDerivWithinAt w (V (w u)) (Icc a b) u)
    (hV_d : ∀ u ∈ Icc a b, HasDerivWithinAt (fun τ => V (w τ)) (fderiv ℝ V (w u) (V (w u))) (Icc a b) u)
    (hbd : ∀ u ∈ Icc a b, ‖fderiv ℝ V (w u) (V (w u))‖ ≤ M_w) :
    ‖w t - (w s + (t - s) • V (w s))‖ ≤ M_w * (t - s) ^ 2 := by
  let g : ℝ → Three := fun u => w u - (w s + (u - s) • V (w s))
  have hg_d : ∀ u ∈ Icc s t, HasDerivWithinAt g (V (w u) - V (w s)) (Icc s t) u := fun u hu => by
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have h1 := (hw_d u (hsub hu)).mono hsub
    have h2 : HasDerivWithinAt (fun τ => w s + (τ - s) • V (w s)) (V (w s)) (Icc s t) u := by
      have hid : HasDerivAt (fun τ : ℝ => τ - s) 1 u := (hasDerivAt_id' u).sub_const s
      simpa using (hid.smul_const (V (w s)) |>.const_add (w s)).hasDerivWithinAt
    exact h1.sub h2
  have hg_bd : ∀ u ∈ Icc s t, ‖V (w u) - V (w s)‖ ≤ M_w * (t - s) := fun u hu => by
    have hsub : Icc s u ⊆ Icc a b := Icc_subset_Icc hs.1 (hu.2.trans ht.2)
    have hmv := (convex_Icc s u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ => (hV_d τ (hsub hτ)).mono hsub)
      (fun τ hτ => hbd τ (hsub hτ))
      ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩
    have hM_nn : 0 ≤ M_w := (norm_nonneg _).trans (hbd s hs)
    have hmv' : ‖V (w u) - V (w s)‖ ≤ M_w * (u - s) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.1)] using hmv
    exact hmv'.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 s) hM_nn)
  have hmv2 := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hg_d hg_bd
    ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
  have hgs : g s = 0 := by simp [g]
  rw [hgs, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hmv2
  exact hmv2.trans_eq (by ring)

/-- Generic discrete Grönwall comparison for `Y ↦ Y + (sgn * h) • H Y` iterated `N` times
against a `C^∞` flow `φ` of `limField p` on `[a, b]`. Both `Φ_h` (`sgn = 1`) and `Φ_h_inv`
(`sgn = -1`) reuse this single lemma. -/
theorem discrete_flow_approx {p : LimParam} {φ : ℝ → Three → Three}
    {H : Three → Three} {K_box : Set Three} {Y₀ : Three}
    {sgn h a b R_φ C_H L_W M_W M_dW : ℝ} {N : ℕ}
    (hsgn : |sgn| = 1) (hh : 0 < h) (hC_H : 0 < C_H) (hL_W : 0 ≤ L_W)
    (hM_W : 0 ≤ M_W) (hM_dW : 0 ≤ M_dW) (_hR_φ : 0 < R_φ)
    (hT_mem : ∀ n ≤ N, sgn * (n : ℝ) * h ∈ Icc a b)
    (hφ_zero : φ 0 Y₀ = Y₀)
    (hφ_ode : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => φ s Y₀) (limField p (φ t Y₀)) (Icc a b) t)
    (hφ_norm : ∀ t ∈ Icc a b, ‖φ t Y₀‖ ≤ R_φ)
    (hφ_var_d : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => fderiv ℝ (φ s) Y₀)
        ((fderiv ℝ (limField p) (φ t Y₀)).comp (fderiv ℝ (φ t) Y₀)) (Icc a b) t)
    (hφ_var_0 : fderiv ℝ (φ 0) Y₀ = ContinuousLinearMap.id ℝ Three)
    (hφ_var_bd : ∀ t ∈ Icc a b, ‖fderiv ℝ (φ t) Y₀‖ ≤ M_dW)
    (hφ_var_d2 : ∀ t ∈ Icc a b,
      ‖fderiv ℝ (limField p) (φ t Y₀)‖ ≤ L_W ∧
      ‖(fderiv ℝ (limField p) (φ t Y₀)).comp (fderiv ℝ (φ t) Y₀)‖ ≤ M_dW * L_W)
    (hH_diff : ∀ Y ∈ K_box, DifferentiableAt ℝ H Y)
    (hH_c0 : ∀ Y ∈ K_box, ‖H Y - limField p Y‖ ≤ C_H * h)
    (hH_c1 : ∀ Y ∈ K_box, ‖fderiv ℝ H Y - fderiv ℝ (limField p) Y‖ ≤ C_H * h)
    (hH_b1 : ∀ Y ∈ K_box, ‖fderiv ℝ H Y‖ ≤ C_H)
    (hM_W_bd : ∀ t ∈ Icc a b, ‖fderiv ℝ (limField p) (φ t Y₀) (limField p (φ t Y₀))‖ ≤ M_W)
    (hW_d_lip : ∀ s t, s ∈ Icc a b → t ∈ Icc a b →
      ‖fderiv ℝ (limField p) (φ s Y₀) - fderiv ℝ (limField p) (φ t Y₀)‖ ≤ L_W * |s - t|)
    (hW_d_norm : ∀ s t, s ∈ Icc a b → t ∈ Icc a b →
      ‖fderiv ℝ (φ s) Y₀ - fderiv ℝ (φ t) Y₀‖ ≤ M_dW * L_W * |s - t|)
    (hW_lip : ∀ Y Z, ‖Y‖ ≤ R_φ + 1 → ‖Z‖ ≤ R_φ + 1 → ‖limField p Y - limField p Z‖ ≤ L_W * ‖Y - Z‖)
    (hkeep : ∀ n ≤ N, (fun Y => Y + (sgn * h) • H Y)^[n] Y₀ ∈ K_box)
    (hclose_init : Real.exp (L_W * (N : ℝ) * h) * ((C_H + M_W) * (N : ℝ) * h ^ 2) ≤ 1) :
    let Φ : Three → Three := fun Y => Y + (sgn * h) • H Y
    let M1 : ℝ := (C_H + 2 * (Real.exp (L_W * (N : ℝ) * h) * ((C_H + M_W) * (N : ℝ) * h))) * M_dW +
      (M_dW * L_W + M_dW * L_W ^ 2)
    (∀ n ≤ N, ‖Φ^[n] Y₀ - φ (sgn * (n : ℝ) * h) Y₀‖ ≤
      Real.exp (L_W * (n : ℝ) * h) * ((C_H + M_W) * (n : ℝ) * h ^ 2)) ∧
    DifferentiableAt ℝ (Φ^[N]) Y₀ ∧
    ‖fderiv ℝ (Φ^[N]) Y₀ - fderiv ℝ (φ (sgn * (N : ℝ) * h)) Y₀‖ ≤
      Real.exp (max L_W C_H * (N : ℝ) * h) * (M1 * (N : ℝ) * h ^ 2) := by
  let Φ : Three → Three := fun Y => Y + (sgn * h) • H Y
  let t_of : ℕ → ℝ := fun n => sgn * (n : ℝ) * h
  let y : ℕ → Three := fun n => Φ^[n] Y₀
  let w : ℕ → Three := fun n => φ (t_of n) Y₀
  -- Helper: `sgn` step Taylor bound for `w (n+1) - (w n + (sgn * h) • limField p (w n))`.
  have hw_step : ∀ n < N, ‖w (n + 1) - (w n + (sgn * h) • limField p (w n))‖ ≤ M_W * h ^ 2 := by
    intro n hn
    have h1 := hT_mem n (Nat.le_of_succ_le hn)
    have h2 := hT_mem (n + 1) hn
    have hdt : t_of (n + 1) - t_of n = sgn * h := by dsimp [t_of]; push_cast; ring
    have hV_d : ∀ u ∈ Icc a b,
        HasDerivWithinAt (fun τ => limField p (φ τ Y₀))
          (fderiv ℝ (limField p) (φ u Y₀) (limField p (φ u Y₀))) (Icc a b) u := fun u hu => by
      have hc := (hasFDerivAt_limField p (φ u Y₀)).comp_hasDerivWithinAt u (hφ_ode u hu)
      exact hc.congr_deriv (by rw [(hasFDerivAt_limField p (φ u Y₀)).fderiv])
    by_cases hs : 0 ≤ sgn
    · have hst : t_of n ≤ t_of (n + 1) := by rw [← sub_nonneg, hdt]; exact mul_nonneg hs hh.le
      have htay := flow_taylor_step h1 h2 hst hφ_ode hV_d hM_W_bd
      have hsq : (sgn * h) ^ 2 = h ^ 2 := by
        rw [mul_pow, show sgn ^ 2 = |sgn| ^ 2 from (sq_abs sgn).symm, hsgn]; ring
      change ‖φ (t_of (n + 1)) Y₀ - (φ (t_of n) Y₀ + (sgn * h) • limField p (φ (t_of n) Y₀))‖ ≤ M_W * h ^ 2
      simpa only [t_of, hdt, hsq] using htay
    · push Not at hs
      -- Reverse direction using `τ ↦ -τ`
      let w_r : ℝ → Three := fun τ => φ (-τ) Y₀
      let V_r : Three → Three := fun Y => -limField p Y
      have hsub : ∀ τ ∈ Icc (-b) (-a), -τ ∈ Icc a b := fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hwr_d : ∀ u ∈ Icc (-b) (-a), HasDerivWithinAt w_r (V_r (w_r u)) (Icc (-b) (-a)) u := fun u hu => by
        have hm := (hφ_ode (-u) (hsub u hu)).scomp u (hasDerivAt_neg u).hasDerivWithinAt
          (fun τ hτ => hsub τ hτ)
        exact hm.congr_deriv (by simp [V_r, w_r])
      have hVr_d : ∀ u ∈ Icc (-b) (-a),
          HasDerivWithinAt (fun τ => V_r (w_r τ)) (fderiv ℝ V_r (w_r u) (V_r (w_r u))) (Icc (-b) (-a)) u :=
        fun u hu => by
          have hm := (hV_d (-u) (hsub u hu)).scomp u (hasDerivAt_neg u).hasDerivWithinAt
            (fun τ hτ => hsub τ hτ)
          have hfd_neg : fderiv ℝ V_r (w_r u) = -fderiv ℝ (limField p) (w_r u) := by
            have h1 := ((hasFDerivAt_limField p (w_r u)).neg).fderiv
            have h2 := (hasFDerivAt_limField p (w_r u)).fderiv
            rw [h2]; exact h1
          exact (hm.neg).congr_deriv (by rw [hfd_neg]; simp [V_r, w_r])
      have hbd_r : ∀ u ∈ Icc (-b) (-a), ‖fderiv ℝ V_r (w_r u) (V_r (w_r u))‖ ≤ M_W := fun u hu => by
        have hfd_neg : fderiv ℝ V_r (w_r u) = -fderiv ℝ (limField p) (w_r u) := by
          have h1 := ((hasFDerivAt_limField p (w_r u)).neg).fderiv
          have h2 := (hasFDerivAt_limField p (w_r u)).fderiv
          rw [h2]; exact h1
        rw [hfd_neg]; simpa [V_r, w_r] using hM_W_bd (-u) (hsub u hu)
      have hst : -t_of n ≤ -t_of (n + 1) := by linarith only [hdt, mul_neg_of_neg_of_pos hs hh]
      have htay := flow_taylor_step (⟨by linarith [h1.2], by linarith [h1.1]⟩ : -t_of n ∈ Icc (-b) (-a))
        (⟨by linarith [h2.2], by linarith [h2.1]⟩ : -t_of (n + 1) ∈ Icc (-b) (-a))
        hst hwr_d hVr_d hbd_r
      have hd_eq : (-t_of (n + 1) - -t_of n) • V_r (w_r (-t_of n)) = (sgn * h) • limField p (w n) := by
        have : -t_of (n + 1) - -t_of n = -(sgn * h) := by linarith only [hdt]
        rw [this]; simp [V_r, w_r, w]
      have hsq : (-t_of (n + 1) - -t_of n) ^ 2 = h ^ 2 := by
        have : -t_of (n + 1) - -t_of n = -(sgn * h) := by linarith only [hdt]
        rw [this, neg_sq, mul_pow, show sgn ^ 2 = |sgn| ^ 2 from (sq_abs sgn).symm, hsgn]; ring
      rw [hd_eq, hsq] at htay
      simpa only [w_r, w, neg_neg] using htay
  -- Step 1: `C^0` error bound by induction + discrete Grönwall (maintaining `‖y n‖ ≤ R_φ + 1`).
  have hc0_all : ∀ n ≤ N, ‖y n - w n‖ ≤ Real.exp (L_W * (n : ℝ) * h) * ((C_H + M_W) * (n : ℝ) * h ^ 2) := by
    intro n hn
    induction n with
    | zero => simp [y, w, t_of, hφ_zero]
    | succ m ih =>
      have hm_le := Nat.le_of_succ_le hn
      have ihm := ih hm_le
      have h_prev_le : Real.exp (L_W * (m : ℝ) * h) * ((C_H + M_W) * (m : ℝ) * h ^ 2) ≤ 1 := by
        have h1 : Real.exp (L_W * (m : ℝ) * h) ≤ Real.exp (L_W * (N : ℝ) * h) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm_le) hL_W) hh.le)
        have h2 : (C_H + M_W) * (m : ℝ) * h ^ 2 ≤ (C_H + M_W) * (N : ℝ) * h ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm_le) (by linarith)) (sq_nonneg h)
        exact (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le).trans hclose_init
      have hyn_norm : ‖y m‖ ≤ R_φ + 1 := by
        calc ‖y m‖ = ‖(y m - w m) + w m‖ := by rw [sub_add_cancel]
          _ ≤ ‖y m - w m‖ + ‖w m‖ := norm_add_le _ _
          _ ≤ 1 + R_φ := add_le_add (ihm.trans h_prev_le) (hφ_norm _ (hT_mem m hm_le))
          _ = R_φ + 1 := add_comm _ _
      have hwn_norm : ‖w m‖ ≤ R_φ + 1 := (hφ_norm _ (hT_mem m hm_le)).trans (by linarith)
      have hy_succ : y (m + 1) = y m + (sgn * h) • H (y m) := by
        change Φ^[m + 1] Y₀ = Φ (Φ^[m] Y₀); exact Function.iterate_succ_apply' Φ m Y₀
      have hsplit : y (m + 1) - w (m + 1) =
          (y m - w m) + (sgn * h) • (H (y m) - limField p (y m)) +
          (sgn * h) • (limField p (y m) - limField p (w m)) -
          (w (m + 1) - (w m + (sgn * h) • limField p (w m))) := by
        rw [hy_succ, smul_sub, smul_sub]; abel
      have hstep : ‖y (m + 1) - w (m + 1)‖ ≤ (1 + L_W * h) * ‖y m - w m‖ + (C_H + M_W) * h ^ 2 := by
        rw [hsplit]
        have h1 : ‖(sgn * h) • (H (y m) - limField p (y m))‖ ≤ C_H * h ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos hh]
          exact (mul_le_mul_of_nonneg_left (hH_c0 _ (hkeep m hm_le)) hh.le).trans_eq (by ring)
        have h2 : ‖(sgn * h) • (limField p (y m) - limField p (w m))‖ ≤ L_W * h * ‖y m - w m‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos hh]
          exact (mul_le_mul_of_nonneg_left (hW_lip _ _ hyn_norm hwn_norm) hh.le).trans_eq (by ring)
        have h3 := hw_step m (Nat.lt_of_succ_le hn)
        have htri : ‖(y m - w m) + (sgn * h) • (H (y m) - limField p (y m)) +
            (sgn * h) • (limField p (y m) - limField p (w m)) -
            (w (m + 1) - (w m + (sgn * h) • limField p (w m)))‖ ≤
            ‖y m - w m‖ + ‖(sgn * h) • (H (y m) - limField p (y m))‖ +
            ‖(sgn * h) • (limField p (y m) - limField p (w m))‖ +
            ‖w (m + 1) - (w m + (sgn * h) • limField p (w m))‖ :=
          (norm_sub_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        linarith only [htri, h1, h2, h3]
      have hfac : 1 + L_W * h ≤ Real.exp (L_W * h) := by
        have := Real.add_one_le_exp (L_W * h); linarith only [this]
      have hge1 : 1 ≤ Real.exp (L_W * ((m + 1 : ℕ) : ℝ) * h) :=
        Real.one_le_exp (by positivity)
      calc ‖y (m + 1) - w (m + 1)‖
          ≤ (1 + L_W * h) * (Real.exp (L_W * (m : ℝ) * h) * ((C_H + M_W) * (m : ℝ) * h ^ 2)) +
              (C_H + M_W) * h ^ 2 :=
            hstep.trans (add_le_add (mul_le_mul_of_nonneg_left ihm (by positivity)) le_rfl)
        _ ≤ Real.exp (L_W * h) * (Real.exp (L_W * (m : ℝ) * h) * ((C_H + M_W) * (m : ℝ) * h ^ 2)) +
              Real.exp (L_W * ((m + 1 : ℕ) : ℝ) * h) * ((C_H + M_W) * h ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right hfac (by positivity))
              (le_mul_of_one_le_left (by positivity) hge1)
        _ = Real.exp (L_W * ((m + 1 : ℕ) : ℝ) * h) * ((C_H + M_W) * ((m + 1 : ℕ) : ℝ) * h ^ 2) := by
            have hexp : Real.exp (L_W * h) * Real.exp (L_W * (m : ℝ) * h) =
                Real.exp (L_W * ((m + 1 : ℕ) : ℝ) * h) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            rw [← mul_assoc, hexp]; push_cast; ring
  -- Step 2: Differentiability of `Φ^[n]` at `Y₀` and `C^1` error bound via discrete Grönwall.
  have hdiff_all : ∀ n ≤ N, DifferentiableAt ℝ (Φ^[n]) Y₀ := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      have hm := Nat.le_of_succ_le hn
      have hΦ_d : DifferentiableAt ℝ Φ (y m) :=
        differentiableAt_id.add ((hH_diff _ (hkeep m hm)).const_smul (sgn * h))
      exact (show Φ^[m + 1] = Φ ∘ Φ^[m] from funext fun Y => Function.iterate_succ_apply' Φ m Y) ▸
        hΦ_d.comp Y₀ (ih hm)
  let L_max : ℝ := max L_W C_H
  have hL_max : 0 ≤ L_max := hL_W.trans (le_max_left _ _)
  let E_c0 : ℝ := Real.exp (L_W * (N : ℝ) * h) * ((C_H + M_W) * (N : ℝ) * h)
  let M1 : ℝ := (C_H + 2 * E_c0) * M_dW + (M_dW * L_W + M_dW * L_W ^ 2)
  have hM1_nn : 0 ≤ M1 := by positivity
  let d_err : ℕ → ℝ := fun n => ‖fderiv ℝ (Φ^[n]) Y₀ - fderiv ℝ (φ (t_of n)) Y₀‖
  have hd_step : ∀ n < N, d_err (n + 1) ≤ (1 + L_max * h) * d_err n + M1 * h ^ 2 := by
    intro n hn
    have hn_le := Nat.le_of_succ_le hn
    have hΦ_fd : fderiv ℝ Φ (y n) = ContinuousLinearMap.id ℝ Three + (sgn * h) • fderiv ℝ H (y n) :=
      ((hasFDerivAt_id (y n)).add ((hH_diff _ (hkeep n hn_le)).hasFDerivAt.const_smul (sgn * h))).fderiv
    have hchain : fderiv ℝ (Φ^[n + 1]) Y₀ = (fderiv ℝ Φ (y n)).comp (fderiv ℝ (Φ^[n]) Y₀) := by
      have hΦ_d : DifferentiableAt ℝ Φ (y n) :=
        differentiableAt_id.add ((hH_diff _ (hkeep n hn_le)).const_smul (sgn * h))
      have hiter : Φ^[n + 1] = Φ ∘ Φ^[n] := funext fun Y => Function.iterate_succ_apply' Φ n Y
      rw [hiter]
      exact (hΦ_d.hasFDerivAt.comp Y₀ (hdiff_all n hn_le).hasFDerivAt).fderiv
    -- One-step MVT bound on `D_Y φ(t_{n+1}) - (D_Y φ(t_n) + (sgn * h) • A_n ∘ D_Y φ(t_n))`.
    let A_n := fderiv ℝ (limField p) (w n)
    let D_n := fderiv ℝ (φ (t_of n)) Y₀
    let D_s := fderiv ℝ (φ (t_of (n + 1))) Y₀
    have hdt : t_of (n + 1) - t_of n = sgn * h := by dsimp [t_of]; push_cast; ring
    have hrem_W : ‖D_s - (D_n + (sgn * h) • A_n.comp D_n)‖ ≤ (M_dW * L_W + M_dW * L_W ^ 2) * h ^ 2 := by
      let g : ℝ → Three →L[ℝ] Three := fun u => fderiv ℝ (φ u) Y₀ - (D_n + (u - t_of n) • A_n.comp D_n)
      have ht1 := hT_mem n hn_le
      have ht2 := hT_mem (n + 1) hn
      have hg_bd : ∀ u ∈ Icc (min (t_of n) (t_of (n + 1))) (max (t_of n) (t_of (n + 1))),
          ‖(fderiv ℝ (limField p) (φ u Y₀)).comp (fderiv ℝ (φ u) Y₀) - A_n.comp D_n‖ ≤
          (M_dW * L_W + M_dW * L_W ^ 2) * h := fun u hu => by
        have hu_ab : u ∈ Icc a b := ⟨(le_min ht1.1 ht2.1).trans hu.1, hu.2.trans (max_le ht1.2 ht2.2)⟩
        have hdu : |u - t_of n| ≤ h := by
          have habs_dt : |t_of (n + 1) - t_of n| = h := by
            rw [hdt, abs_mul, hsgn, one_mul, abs_of_pos hh]
          rw [← habs_dt, abs_le]
          constructor
          · rcases le_total (t_of n) (t_of (n + 1)) with hle | hle
            · have hlo : t_of n ≤ u := by simpa [min_eq_left hle] using hu.1
              linarith only [hlo, abs_nonneg (t_of (n + 1) - t_of n)]
            · have hlo : t_of (n + 1) ≤ u := by simpa [min_eq_right hle] using hu.1
              linarith only [hlo, neg_abs_le (t_of (n + 1) - t_of n)]
          · rcases le_total (t_of n) (t_of (n + 1)) with hle | hle
            · have hhi : u ≤ t_of (n + 1) := by simpa [max_eq_right hle] using hu.2
              linarith only [hhi, le_abs_self (t_of (n + 1) - t_of n)]
            · have hhi : u ≤ t_of n := by simpa [max_eq_left hle] using hu.2
              linarith only [hhi, abs_nonneg (t_of (n + 1) - t_of n)]
        have h1 : ‖(fderiv ℝ (limField p) (φ u Y₀) - A_n).comp (fderiv ℝ (φ u) Y₀)‖ ≤ L_W * h * M_dW :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            ((hW_d_lip u (t_of n) hu_ab ht1).trans (mul_le_mul_of_nonneg_left hdu hL_W))
            (hφ_var_bd u hu_ab) (norm_nonneg _) (by positivity))
        have h2 : ‖A_n.comp (fderiv ℝ (φ u) Y₀ - D_n)‖ ≤ L_W * (M_dW * L_W * h) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            (hφ_var_d2 (t_of n) ht1).1
            ((hW_d_norm u (t_of n) hu_ab ht1).trans (mul_le_mul_of_nonneg_left hdu (by positivity)))
            (norm_nonneg _) hL_W)
        have hsp : (fderiv ℝ (limField p) (φ u Y₀)).comp (fderiv ℝ (φ u) Y₀) - A_n.comp D_n =
            (fderiv ℝ (limField p) (φ u Y₀) - A_n).comp (fderiv ℝ (φ u) Y₀) +
            A_n.comp (fderiv ℝ (φ u) Y₀ - D_n) := by
          apply ContinuousLinearMap.ext; intro v; simp [ContinuousLinearMap.comp_apply]
        rw [hsp]
        exact (norm_add_le _ _).trans (by linarith only [h1, h2])
      have hmv := (convex_Icc (min (t_of n) (t_of (n + 1))) (max (t_of n) (t_of (n + 1)))).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g)
        (f' := fun u => (fderiv ℝ (limField p) (φ u Y₀)).comp (fderiv ℝ (φ u) Y₀) - A_n.comp D_n)
        (fun u hu => by
          have hu_ab : u ∈ Icc a b := ⟨(le_min ht1.1 ht2.1).trans hu.1, hu.2.trans (max_le ht1.2 ht2.2)⟩
          have hsub : Icc (min (t_of n) (t_of (n + 1))) (max (t_of n) (t_of (n + 1))) ⊆ Icc a b :=
            Icc_subset_Icc (le_min ht1.1 ht2.1) (max_le ht1.2 ht2.2)
          have hlin : HasDerivWithinAt (fun τ : ℝ => D_n + (τ - t_of n) • A_n.comp D_n) (A_n.comp D_n)
              (Icc (min (t_of n) (t_of (n + 1))) (max (t_of n) (t_of (n + 1)))) u := by
            have hid : HasDerivAt (fun τ : ℝ => τ - t_of n) 1 u := (hasDerivAt_id' u).sub_const _
            simpa using (hid.smul_const (A_n.comp D_n) |>.const_add D_n).hasDerivWithinAt
          exact ((hφ_var_d u hu_ab).mono hsub).sub hlin)
        hg_bd ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      have hgn : g (t_of n) = 0 := by simp [g, D_n]
      rw [hgn, sub_zero, Real.norm_eq_abs, hdt, abs_mul, hsgn, one_mul, abs_of_pos hh] at hmv
      calc ‖D_s - (D_n + (sgn * h) • A_n.comp D_n)‖ = ‖g (t_of (n + 1))‖ := by simp [g, hdt, D_s]
        _ ≤ (M_dW * L_W + M_dW * L_W ^ 2) * h * h := hmv
        _ = (M_dW * L_W + M_dW * L_W ^ 2) * h ^ 2 := by ring
    have hsplit_d : fderiv ℝ (Φ^[n + 1]) Y₀ - D_s =
        (ContinuousLinearMap.id ℝ Three + (sgn * h) • fderiv ℝ H (y n)).comp (fderiv ℝ (Φ^[n]) Y₀ - D_n) +
        (sgn * h) • (fderiv ℝ H (y n) - A_n).comp D_n -
        (D_s - (D_n + (sgn * h) • A_n.comp D_n)) := by
      rw [hchain, hΦ_fd]
      apply ContinuousLinearMap.ext; intro v
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.id_apply, map_sub, smul_sub]
      abel
    have hterm1 : ‖(ContinuousLinearMap.id ℝ Three + (sgn * h) • fderiv ℝ H (y n)).comp
        (fderiv ℝ (Φ^[n]) Y₀ - D_n)‖ ≤ (1 + L_max * h) * d_err n := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      calc ‖ContinuousLinearMap.id ℝ Three + (sgn * h) • fderiv ℝ H (y n)‖
          ≤ ‖ContinuousLinearMap.id ℝ Three‖ + ‖(sgn * h) • fderiv ℝ H (y n)‖ := norm_add_le _ _
        _ ≤ 1 + h * C_H := add_le_add ContinuousLinearMap.norm_id_le (by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos hh]
            exact mul_le_mul_of_nonneg_left (hH_b1 _ (hkeep n hn_le)) hh.le)
        _ ≤ 1 + L_max * h := by linarith only [mul_le_mul_of_nonneg_right (le_max_right L_W C_H) hh.le]
    have hdiff_A : ‖fderiv ℝ H (y n) - A_n‖ ≤ (C_H + 2 * E_c0) * h := by
      have h1 := hH_c1 _ (hkeep n hn_le)
      have h2 := fderiv_limField_lip p (y n) (w n)
      have h3 : ‖y n - w n‖ ≤ E_c0 * h := by
        have hc := hc0_all n hn_le
        have he : Real.exp (L_W * (n : ℝ) * h) ≤ Real.exp (L_W * (N : ℝ) * h) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn_le) hL_W) hh.le)
        have hnh : (n : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_le) hh.le
        calc ‖y n - w n‖ ≤ Real.exp (L_W * (n : ℝ) * h) * ((C_H + M_W) * ((n : ℝ) * h) * h) := by
              simpa [mul_assoc, sq] using hc
          _ ≤ Real.exp (L_W * (N : ℝ) * h) * ((C_H + M_W) * ((N : ℝ) * h) * h) :=
              mul_le_mul he (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnh (by linarith)) hh.le) (by positivity) (Real.exp_pos _).le
          _ = E_c0 * h := by dsimp [E_c0]; ring
      calc ‖fderiv ℝ H (y n) - A_n‖
          ≤ ‖fderiv ℝ H (y n) - fderiv ℝ (limField p) (y n)‖ + ‖fderiv ℝ (limField p) (y n) - A_n‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C_H * h + 2 * (E_c0 * h) := add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num)))
        _ = (C_H + 2 * E_c0) * h := by ring
    have hterm2 : ‖(sgn * h) • (fderiv ℝ H (y n) - A_n).comp D_n‖ ≤ (C_H + 2 * E_c0) * M_dW * h ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos hh]
      refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hdiff_A (hφ_var_bd (t_of n) (hT_mem n hn_le)) (norm_nonneg _) (by positivity))) hh.le).trans_eq ?_
      ring
    rw [show d_err (n + 1) = ‖fderiv ℝ (Φ^[n + 1]) Y₀ - D_s‖ from rfl, hsplit_d]
    have htri : ‖(ContinuousLinearMap.id ℝ Three + (sgn * h) • fderiv ℝ H (y n)).comp
        (fderiv ℝ (Φ^[n]) Y₀ - D_n) +
        (sgn * h) • (fderiv ℝ H (y n) - A_n).comp D_n -
        (D_s - (D_n + (sgn * h) • A_n.comp D_n))‖ ≤
        ‖(ContinuousLinearMap.id ℝ Three + (sgn * h) • fderiv ℝ H (y n)).comp
          (fderiv ℝ (Φ^[n]) Y₀ - D_n)‖ +
        ‖(sgn * h) • (fderiv ℝ H (y n) - A_n).comp D_n‖ +
        ‖D_s - (D_n + (sgn * h) • A_n.comp D_n)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [htri, hterm1, hterm2, hrem_W]
  have hd0 : d_err 0 ≤ 0 := by
    have heq : d_err 0 = ‖fderiv ℝ id Y₀ - fderiv ℝ (φ 0) Y₀‖ := by
      simp [d_err, t_of]
    rw [heq, fderiv_id, hφ_var_0, sub_self, norm_zero]
  have hgr := discrete_gronwall hL_max hh.le hM1_nn le_rfl hd0 hd_step N le_rfl
  exact ⟨hc0_all, hdiff_all N le_rfl, by simpa [d_err, zero_add] using hgr⟩

/-! ### 3. Quantitative 2D Banach contraction and stability bound -/

/-- Quantitative 2D Banach contraction on `closedBall x₀ r_b` with inverse-Jacobian bound
`‖J⁻¹‖ ≤ C_inv`, residual bound `‖F x₀‖ ≤ r_b / (4 * C_inv)`, and Jacobian closeness
`‖fderiv ℝ F x - J‖ ≤ 1 / (2 * C_inv)`. Yields a unique zero `x_*`, surjectivity of
`fderiv ℝ F x_*`, and the linear stability bound `‖x - x_*‖ ≤ 2 * C_inv * ‖F x‖`. -/
theorem banach_2d_implicit {F : Plane → Plane} {J : Plane ≃L[ℝ] Plane}
    {x₀ : Plane} {r_b C_inv : ℝ}
    (hr_b : 0 < r_b) (hC_inv : 0 < C_inv)
    (hJ_inv : ‖(J.symm : Plane →L[ℝ] Plane)‖ ≤ C_inv)
    (hF_diff : ∀ x ∈ closedBall x₀ r_b, DifferentiableAt ℝ F x)
    (hF_0 : ‖F x₀‖ ≤ r_b / (4 * C_inv))
    (hF_jac : ∀ x ∈ closedBall x₀ r_b, ‖fderiv ℝ F x - (J : Plane →L[ℝ] Plane)‖ ≤ 1 / (2 * C_inv)) :
    ∃ x_star ∈ closedBall x₀ r_b,
      F x_star = 0 ∧
      Function.Bijective (fderiv ℝ F x_star) ∧
      (∀ x ∈ closedBall x₀ r_b, F x = 0 → x = x_star) ∧
      (∀ x ∈ closedBall x₀ r_b, ‖x - x_star‖ ≤ 2 * C_inv * ‖F x‖) := by
  let T : Plane → Plane := fun x => x - J.symm (F x)
  have hT_d : ∀ x ∈ closedBall x₀ r_b,
      HasFDerivWithinAt T (ContinuousLinearMap.id ℝ Plane - (J.symm : Plane →L[ℝ] Plane).comp (fderiv ℝ F x))
        (closedBall x₀ r_b) x := fun x hx =>
    ((hasFDerivAt_id x).sub (J.symm.hasFDerivAt.comp x (hF_diff x hx).hasFDerivAt)).hasFDerivWithinAt
  have hT_norm : ∀ x ∈ closedBall x₀ r_b,
      ‖ContinuousLinearMap.id ℝ Plane - (J.symm : Plane →L[ℝ] Plane).comp (fderiv ℝ F x)‖ ≤ 1 / 2 :=
    fun x hx => by
      have heq : ContinuousLinearMap.id ℝ Plane - (J.symm : Plane →L[ℝ] Plane).comp (fderiv ℝ F x) =
          -((J.symm : Plane →L[ℝ] Plane).comp (fderiv ℝ F x - (J : Plane →L[ℝ] Plane))) := by
        apply ContinuousLinearMap.ext; intro v
        simp [ContinuousLinearMap.comp_apply]
      rw [heq, norm_neg]
      calc ‖(J.symm : Plane →L[ℝ] Plane).comp (fderiv ℝ F x - (J : Plane →L[ℝ] Plane))‖
          ≤ ‖(J.symm : Plane →L[ℝ] Plane)‖ * ‖fderiv ℝ F x - (J : Plane →L[ℝ] Plane)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C_inv * (1 / (2 * C_inv)) := mul_le_mul hJ_inv (hF_jac x hx) (norm_nonneg _) hC_inv.le
        _ = 1 / 2 := by field_simp [hC_inv.ne']
  have hT_lip : ∀ x ∈ closedBall x₀ r_b, ∀ y ∈ closedBall x₀ r_b, ‖T x - T y‖ ≤ (1 / 2) * ‖x - y‖ :=
    fun x hx y hy =>
      (convex_closedBall x₀ r_b).norm_image_sub_le_of_norm_hasFDerivWithin_le hT_d hT_norm hy hx
  have hT_maps : MapsTo T (closedBall x₀ r_b) (closedBall x₀ r_b) := fun x hx => by
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    have hT0 : ‖T x₀ - x₀‖ ≤ r_b / 4 := by
      change ‖(x₀ - J.symm (F x₀)) - x₀‖ ≤ r_b / 4
      rw [sub_sub_cancel_left, norm_neg]
      calc ‖J.symm (F x₀)‖ ≤ ‖(J.symm : Plane →L[ℝ] Plane)‖ * ‖F x₀‖ :=
            (J.symm : Plane →L[ℝ] Plane).le_opNorm _
        _ ≤ C_inv * (r_b / (4 * C_inv)) := mul_le_mul hJ_inv hF_0 (norm_nonneg _) hC_inv.le
        _ = r_b / 4 := by field_simp [hC_inv.ne']
    have h1 := hT_lip x hx x₀ (mem_closedBall_self hr_b.le)
    calc ‖T x - x₀‖ = ‖(T x - T x₀) + (T x₀ - x₀)‖ := by congr 1; abel
      _ ≤ ‖T x - T x₀‖ + ‖T x₀ - x₀‖ := norm_add_le _ _
      _ ≤ (1 / 2) * r_b + r_b / 4 := add_le_add (h1.trans (mul_le_mul_of_nonneg_left hx (by norm_num))) hT0
      _ ≤ r_b := by linarith only [hr_b]
  let S_cl : Set Plane := closedBall x₀ r_b
  let T_res : S_cl → S_cl := fun x => ⟨T x.1, hT_maps x.2⟩
  have hcontr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T_res := by
    refine ⟨show ((1 / 2 : ℝ)) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (T x.1) (T y.1) ≤ (1 / 2 : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hT_lip x.1 x.2 y.1 y.2
  have : Nonempty S_cl := ⟨⟨x₀, mem_closedBall_self hr_b.le⟩⟩
  have hcomp_S : CompleteSpace S_cl := (isClosed_closedBall (x := x₀) (ε := r_b)).completeSpace_coe
  have : CompleteSpace S_cl := hcomp_S
  let x_st : S_cl := hcontr.fixedPoint T_res
  have hx_fp : T x_st.1 = x_st.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  have hF_st : F x_st.1 = 0 := by
    have h1 : J.symm (F x_st.1) = 0 := by
      change x_st.1 - J.symm (F x_st.1) = x_st.1 at hx_fp
      have := sub_eq_self.mp hx_fp; exact this
    exact J.symm.injective (by rwa [map_zero])
  have hstab : ∀ x ∈ closedBall x₀ r_b, ‖x - x_st.1‖ ≤ 2 * C_inv * ‖F x‖ := fun x hx => by
    have hsp : x - x_st.1 = (T x - T x_st.1) + J.symm (F x) := by
      rw [hx_fp]; dsimp only [T]; abel
    have h1 := hT_lip x hx x_st.1 x_st.2
    have h2 : ‖J.symm (F x)‖ ≤ C_inv * ‖F x‖ :=
      ((J.symm : Plane →L[ℝ] Plane).le_opNorm _).trans (mul_le_mul_of_nonneg_right hJ_inv (norm_nonneg _))
    have htri : ‖x - x_st.1‖ ≤ (1 / 2) * ‖x - x_st.1‖ + C_inv * ‖F x‖ := by
      calc ‖x - x_st.1‖ = ‖(T x - T x_st.1) + J.symm (F x)‖ := by rw [hsp]
        _ ≤ ‖T x - T x_st.1‖ + ‖J.symm (F x)‖ := norm_add_le _ _
        _ ≤ (1 / 2) * ‖x - x_st.1‖ + C_inv * ‖F x‖ := add_le_add h1 h2
    linarith only [htri]
  have hbij : Function.Bijective (fderiv ℝ F x_st.1) := by
    let M : Plane →L[ℝ] Plane := (J.symm : Plane →L[ℝ] Plane).comp (fderiv ℝ F x_st.1)
    have hM_near : ‖ContinuousLinearMap.id ℝ Plane - M‖ ≤ 1 / 2 := hT_norm x_st.1 x_st.2
    have hinj : Function.Injective M := by
      intro u v huv
      have h0 : M (u - v) = 0 := by rw [map_sub, huv, sub_self]
      have hle : ‖u - v‖ ≤ (1 / 2) * ‖u - v‖ := by
        calc ‖u - v‖ = ‖(ContinuousLinearMap.id ℝ Plane - M) (u - v)‖ := by
              change ‖u - v‖ = ‖(u - v) - M (u - v)‖; rw [h0, sub_zero]
          _ ≤ ‖ContinuousLinearMap.id ℝ Plane - M‖ * ‖u - v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 2) * ‖u - v‖ := mul_le_mul_of_nonneg_right hM_near (norm_nonneg _)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hle]))
    have hM_bij : Function.Bijective M :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hM_eq : fderiv ℝ F x_st.1 = (J : Plane →L[ℝ] Plane).comp M := by
      apply ContinuousLinearMap.ext; intro v; simp [M, ContinuousLinearMap.comp_apply]
    rw [hM_eq]; exact J.bijective.comp hM_bij
  exact ⟨x_st.1, x_st.2, hF_st, hbij,
    fun x hx hFx => sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [hFx] using hstab x hx)), hstab⟩

end Passage24.Proof
