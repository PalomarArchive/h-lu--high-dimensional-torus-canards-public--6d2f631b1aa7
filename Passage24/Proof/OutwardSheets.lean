module

public import Passage24.Proof.OutwardContinuation

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Outward ratio trap, regular patches, exact wings, and central intersection (Theorem 2.4)

Layer 4b of the proof of Theorem 2.4 (`OutwardSheets.lean`):
1. `deltaExt_le_exp` (`deltaExt d₀ lam ≤ exp lam` for all `lam : ℝ`) and the unified
   predecessor lemma from `G.L_surj` / `G.R_surj` + `G.E_*.B_E_formula` + `G.E_*.B_lam_bound`
   that guarantees `exp z.1 ≤ 2 * exp y'.1 ≤ G.d₀` and `|z.2.2 - A.u0 μ| ≤ G.r_u / 2`.
2. Contractive outward ratio trap on both sides (`I.Gh` on the left `x = -d < 0`, `A.Fh` on
   the right `x = +d > 0`), using `A.e_mul_u0` and `A.l_lt_k` (`k - l > 0` for all `l < k`,
   including `l ≤ 0`).
3. Fixed regular patches `p.left, p.right` (chosen independent of `ε`), manifestly open
   windows `L.window, R.window`, exact `C^1` wings `L, R : Wing`, `sheet`, exact
   `incoming`/`outgoing ↔ C.F_L = 0 / C.F_R = 0` on `nearLine`, and `central`.
4. Exports `OutwardSheetData` and `exists_outward_sheet_data` (consumed by `OutwardCurve.lean`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace Passage24.Proof

section OutwardSheets

variable {Λ E : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d : Data Λ E} {μ₀ : Λ}

/-- `deltaExt d₀ lam ≤ Real.exp lam` for all `lam : ℝ`. -/
lemma deltaExt_le_exp {d₀ : ℝ} (hd₀ : 0 < d₀) (lam : ℝ) :
    deltaExt d₀ lam ≤ Real.exp lam := by
  by_cases h : lam ≤ Real.log d₀
  · exact (deltaExt_eq_exp h).le
  · push_neg at h
    let g : ℝ → ℝ := fun t => Real.exp (-t) * deltaExt d₀ t
    have hg_d : ∀ t : ℝ, HasDerivAt g
        (Real.exp (-t) * (deriv (deltaExt d₀) t - deltaExt d₀ t)) t := fun t => by
      have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv (by ring)
      have h2 : HasDerivAt (deltaExt d₀) (deriv (deltaExt d₀) t) t := by
        rw [(deltaExt_hasDerivAt d₀ t).deriv]; exact deltaExt_hasDerivAt d₀ t
      exact (h1.mul h2).congr_deriv (by ring)
    have hanti : AntitoneOn g (Icc (Real.log d₀) lam) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t _ => (hg_d t).continuousAt.continuousWithinAt)
        (fun t _ => (hg_d t).differentiableAt.differentiableWithinAt)
        (fun t _ => by
          rw [(hg_d t).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (by linarith only [deltaExt_deriv_le d₀ t]))
    have h1 := hanti ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h.le
    have h0 : g (Real.log d₀) = 1 := by
      dsimp only [g]; rw [deltaExt_eq_exp le_rfl, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [h0] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos lam).le
    rw [mul_one] at hmul
    have hcanc : Real.exp lam * g lam = deltaExt d₀ lam := by
      dsimp only [g]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith only [hmul, hcanc]

/-- Unified predecessor localization for `G.L_surj` / `G.R_surj`: when `d_out * ξ_trap * A_hi ≤ log 2`,
`2 * d_out ≤ G.d₀`, and `2 * d_out * C_B * (d₀ + ξ₀) ≤ G.r_u / 4`, the predecessor `z` lies in
`lam ≤ log G.d₀`, `E ∈ (0, 1)`, and `|z.2.2 - y'.2.2| ≤ G.r_u / 4`. -/
lemma surj_pred_localize {d₀_E ξ₀_E C_B A_lo A_hi : ℝ}
    {B : Three → ℝ → Three} {ϑ : Three → ℝ} {y' z : Three}
    (hd₀_E : 0 < d₀_E) (hξ₀_E : 0 < ξ₀_E) (hC_B : 0 < C_B)
    (hB_b0 : ∀ y ϑv, ‖B y ϑv‖ ≤ C_B * (d₀_E + ξ₀_E))
    (hB_lb : ∀ y ϑv, y.2.1 ∈ Icc (0 : ℝ) 1 →
      -ξ₀_E * y.2.1 * A_hi ≤ (B y ϑv).1 ∧ (B y ϑv).1 ≤ -ξ₀_E * y.2.1 * A_lo)
    (hB_E : ∀ y ϑv, y.2.1 ∈ Icc (0 : ℝ) 1 →
      y.2.1 + deltaExt d₀_E y.1 * (B y ϑv).2.1 =
        y.2.1 * Real.exp (-2 * deltaExt d₀_E y.1 * (B y ϑv).1))
    (hB_Enn : ∀ y ϑv, 0 ≤ (B y ϑv).2.1)
    (hz_le : y'.1 ≤ z.1) (hz_E : z.2.1 ∈ Ioc (0 : ℝ) 1)
    (hz_eq : z + deltaExt d₀_E z.1 • B z (ϑ z) = y')
    (hE'_lt : y'.2.1 < 1)
    {d_out ξ_trap G_d₀ r_u : ℝ}
    (hd'_le : Real.exp y'.1 ≤ d_out) (hξ'_le : ξ₀_E * y'.2.1 ≤ ξ_trap)
    (hlog2 : d_out * ξ_trap * A_hi ≤ Real.log 2)
    (h2d : 2 * d_out ≤ G_d₀)
    (hu_bd : 2 * d_out * C_B * (d₀_E + ξ₀_E) ≤ r_u / 4) :
    Real.exp z.1 ≤ 2 * Real.exp y'.1 ∧
    z.1 ≤ Real.log G_d₀ ∧
    z.2.1 ∈ Ioo (0 : ℝ) 1 ∧
    |z.2.2 - y'.2.2| ≤ r_u / 4 := by
  have hδ_pos := deltaExt_pos d₀_E z.1
  have hlam_eq : z.1 + deltaExt d₀_E z.1 * (B z (ϑ z)).1 = y'.1 := congrArg Prod.fst hz_eq
  have hE_eq : z.2.1 + deltaExt d₀_E z.1 * (B z (ϑ z)).2.1 = y'.2.1 :=
    congrArg (fun t : Three => t.2.1) hz_eq
  have hu_eq : z.2.2 + deltaExt d₀_E z.1 * (B z (ϑ z)).2.2 = y'.2.2 :=
    congrArg (fun t : Three => t.2.2) hz_eq
  have hE_le_E' : z.2.1 ≤ y'.2.1 := by
    have := mul_nonneg hδ_pos.le (hB_Enn z (ϑ z)); linarith only [hE_eq, this]
  have hz_E_oo : z.2.1 ∈ Ioo (0 : ℝ) 1 := ⟨hz_E.1, lt_of_le_of_lt hE_le_E' hE'_lt⟩
  have hB1 := (hB_lb z (ϑ z) ⟨hz_E.1.le, hz_E.2⟩).1
  have hε_eq : Real.exp z.1 ^ 2 * z.2.1 = Real.exp y'.1 ^ 2 * y'.2.1 := by
    have hE_f := hB_E z (ϑ z) ⟨hz_E.1.le, hz_E.2⟩
    rw [hE_eq] at hE_f
    have hsq1 : Real.exp z.1 ^ 2 = Real.exp (2 * z.1) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq2 : Real.exp y'.1 ^ 2 = Real.exp (2 * y'.1) := by rw [sq, ← Real.exp_add]; congr 1; ring
    calc Real.exp z.1 ^ 2 * z.2.1
        = Real.exp (2 * z.1) * z.2.1 := by rw [hsq1]
      _ = Real.exp (2 * y'.1 + 2 * (z.1 - y'.1)) * z.2.1 := by congr 2; ring
      _ = Real.exp (2 * y'.1) * (z.2.1 * Real.exp (2 * (z.1 - y'.1))) := by rw [Real.exp_add]; ring
      _ = Real.exp y'.1 ^ 2 * (z.2.1 * Real.exp (-2 * deltaExt d₀_E z.1 * (B z (ϑ z)).1)) := by
            rw [hsq2]; congr 3; linarith only [hlam_eq]
      _ = Real.exp y'.1 ^ 2 * y'.2.1 := by rw [← hE_f]
  have hdiff : z.1 - y'.1 ≤ Real.log 2 := by
    have h1 : z.1 - y'.1 ≤ deltaExt d₀_E z.1 * (ξ₀_E * z.2.1 * A_hi) := by
      have hm := mul_le_mul_of_nonneg_left (neg_le_neg hB1) hδ_pos.le
      linarith only [hlam_eq, hm]
    have h2 : deltaExt d₀_E z.1 ≤ Real.exp z.1 := deltaExt_le_exp hd₀_E z.1
    have h3 : z.2.1 = Real.exp y'.1 ^ 2 * y'.2.1 / Real.exp z.1 ^ 2 := by
      field_simp [(Real.exp_pos z.1).ne']; linarith only [hε_eq]
    have h4 : Real.exp y'.1 ≤ Real.exp z.1 := Real.exp_le_exp.mpr hz_le
    have hA_nn : 0 ≤ A_hi := by
      by_contra hneg; push_neg at hneg
      have hB1_pos : 0 < (B z (ϑ z)).1 := by
        have hp : 0 < ξ₀_E * z.2.1 := mul_pos hξ₀_E hz_E.1
        have hm := mul_neg_of_pos_of_neg hp hneg
        linarith only [hB1, hm]
      have hzm := mul_pos hδ_pos hB1_pos
      linarith only [hlam_eq, hz_le, hzm]
    have h5 : Real.exp z.1 * (ξ₀_E * z.2.1 * A_hi) ≤ Real.exp y'.1 * (ξ₀_E * y'.2.1) * A_hi := by
      rw [h3]
      have hsc : Real.exp z.1 * (ξ₀_E * (Real.exp y'.1 ^ 2 * y'.2.1 / Real.exp z.1 ^ 2) * A_hi) =
          (Real.exp y'.1 / Real.exp z.1) * (Real.exp y'.1 * (ξ₀_E * y'.2.1) * A_hi) := by
        field_simp [(Real.exp_pos z.1).ne']
      rw [hsc]
      exact mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg (Real.exp_pos y'.1).le (mul_nonneg hξ₀_E.le (by linarith only [hz_E.1, hE_le_E']))) hA_nn)
        ((div_le_one (Real.exp_pos z.1)).mpr h4)
    have h6 : deltaExt d₀_E z.1 * (ξ₀_E * z.2.1 * A_hi) ≤ Real.exp z.1 * (ξ₀_E * z.2.1 * A_hi) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg (mul_nonneg hξ₀_E.le hz_E.1.le) hA_nn)
    have h7 : Real.exp y'.1 * (ξ₀_E * y'.2.1) * A_hi ≤ d_out * ξ_trap * A_hi :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hd'_le hξ'_le (mul_nonneg hξ₀_E.le (by linarith only [hz_E.1, hE_le_E']))
          (le_trans (Real.exp_pos y'.1).le hd'_le))
        hA_nn
    exact (h1.trans (h6.trans (h5.trans h7))).trans hlog2
  have hexp_le : Real.exp z.1 ≤ 2 * Real.exp y'.1 := by
    calc Real.exp z.1 = Real.exp (z.1 - y'.1) * Real.exp y'.1 := by rw [← Real.exp_add, sub_add_cancel]
      _ ≤ Real.exp (Real.log 2) * Real.exp y'.1 :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdiff) (Real.exp_pos _).le
      _ = 2 * Real.exp y'.1 := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hlam_le : z.1 ≤ Real.log G_d₀ := by
    have hG_pos : 0 < G_d₀ := by
      have : 0 < 2 * Real.exp y'.1 := by positivity
      linarith only [hexp_le, hd'_le, h2d, this]
    rw [← Real.log_exp z.1]
    exact Real.log_le_log (Real.exp_pos z.1) (hexp_le.trans ((mul_le_mul_of_nonneg_left hd'_le (by norm_num)).trans h2d))
  have hu_diff : |z.2.2 - y'.2.2| ≤ r_u / 4 := by
    have hB3 : |(B z (ϑ z)).2.2| ≤ C_B * (d₀_E + ξ₀_E) :=
      (by simpa [Real.norm_eq_abs] using (norm_snd_le (B z (ϑ z)).2).trans (norm_snd_le (B z (ϑ z))) :
        |(B z (ϑ z)).2.2| ≤ _).trans (hB_b0 z (ϑ z))
    have hδ_le : deltaExt d₀_E z.1 ≤ 2 * d_out :=
      (deltaExt_le_exp hd₀_E z.1).trans (hexp_le.trans (mul_le_mul_of_nonneg_left hd'_le (by norm_num)))
    calc |z.2.2 - y'.2.2| = deltaExt d₀_E z.1 * |(B z (ϑ z)).2.2| := by
          rw [show z.2.2 - y'.2.2 = -(deltaExt d₀_E z.1 * (B z (ϑ z)).2.2) by linarith only [hu_eq],
              abs_neg, abs_mul, abs_of_pos hδ_pos]
      _ ≤ (2 * d_out) * (C_B * (d₀_E + ξ₀_E)) :=
          mul_le_mul hδ_le hB3 (abs_nonneg _) (le_trans hδ_pos.le hδ_le)
      _ = 2 * d_out * C_B * (d₀_E + ξ₀_E) := by ring
      _ ≤ r_u / 4 := hu_bd
  exact ⟨hexp_le, hlam_le, hz_E_oo, hu_diff⟩

/-- Packaged outward sheet + central intersection data at a fixed center `μ₀` and radius `R₀`. -/
structure OutwardSheetData {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (R₀ : ℝ) where
  hR₀ : 0 < R₀
  δ_out : ℝ
  ε_out : ℝ
  C_out : ℝ
  ρ_out : ℝ
  r_trap : ℝ
  ξ_trap : ℝ
  d_out : ℝ
  d_in : ℝ
  r_win : ℝ
  r_u_win : ℝ
  r_z_win : ℝ
  r_M_win : ℝ
  C : CentralData A I G R₀
  p : Λ → Patches
  L : Λ → ℝ → Wing
  R : Λ → ℝ → Wing
  hδ_out : 0 < δ_out
  hδ_le : δ_out ≤ C.δ_c
  hδ_I : δ_out ≤ I.δ_inv
  hδ_a : δ_out ≤ A.δ_a
  hε_out : 0 < ε_out
  hε_le_a : ε_out ≤ A.ε_a
  hε_le_I : ε_out ≤ I.ε_inv
  hε_sq : Real.sqrt ε_out ≤ C.h_c
  hC_out : 0 < C_out
  hρ_out : 0 < ρ_out
  hr_trap : 0 < r_trap
  hr_trap_lt_u_win : r_trap < r_u_win
  hr_trap_u : r_trap ≤ G.r_u / 4
  hξ_trap : 0 < ξ_trap
  hξ_trap_L : ξ_trap ≤ G.ξ_L / 4
  hξ_trap_R : ξ_trap ≤ G.ξ_R / 4
  hT_cut_trap : 1 / Real.sqrt ξ_trap + 2 ≤ C.T_cut
  hd_out : 0 < d_out
  hd_out_g : d_out ≤ G.d₀ / 2
  hd_in_eq : d_in = d_out / 2
  hr_win : 0 < r_win
  hr_win_I : r_win ≤ I.r_h
  hr_u_win : 0 < r_u_win
  hr_u_win_G : r_u_win ≤ G.r_u / 2
  hr_z_win : 0 < r_z_win
  hr_M_win : 0 < r_M_win
  hC_h0_bound : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out,
    |height (A.a μ) ε (C.curve μ (Real.sqrt ε) 0) - A.k_loc μ| ≤ C_out * ε
  hreg : ∀ μ ∈ ball μ₀ δ_out, regular (A.a μ).s (p μ)
  hp_left_eq : ∀ μ ∈ ball μ₀ δ_out,
    (p μ).left = {u : Plane | u.1 ∈ Ioo (-d_out) (-d_in) ∧ |u.2 / u.1 - A.u0 μ| < r_trap}
  hp_right_eq : ∀ μ ∈ ball μ₀ δ_out,
    (p μ).right = {u : Plane | u.1 ∈ Ioo d_in d_out ∧ |u.2 / u.1 - A.u0 μ| < r_trap}
  hL_height : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ u : Plane,
    (L μ ε).height u = ε * (m_L A G μ (-u.1) (ε / u.1 ^ 2) (u.2 / u.1) - offset (A.a μ))
  hR_height : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ u : Plane,
    (R μ ε).height u = ε * (m_R A G μ u.1 (ε / u.1 ^ 2) (u.2 / u.1) - offset (A.a μ))
  hL_win : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out,
    let h := Real.sqrt ε
    (L μ ε).window =
      {q ∈ (A.a μ).s.box |
        let w := toHeight (A.a μ) ε q
        w.1 ∈ Ioo (-d_out) (-h * C.T_cut) ∧ |w.2.1 / w.1 - A.u0 μ| < r_u_win ∧
        |w.2.2 - A.k_loc μ₀| < r_M_win} ∪
      {q ∈ (A.a μ).s.box |
        let w := toHeight (A.a μ) ε q
        w.1 ∈ Ioo (-h * (C.T_cut + 1 / 2)) d_out ∧ |w.2.1| < r_z_win ∧
        |w.2.2 - A.k_loc μ₀| < r_M_win}
  hR_win : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out,
    let h := Real.sqrt ε
    (R μ ε).window =
      {q ∈ (A.a μ).s.box |
        let w := toHeight (A.a μ) ε q
        w.1 ∈ Ioo (h * C.T_cut) d_out ∧ |w.2.1 / w.1 - A.u0 μ| < r_u_win ∧
        |w.2.2 - A.k_loc μ₀| < r_M_win} ∪
      {q ∈ (A.a μ).s.box |
        let w := toHeight (A.a μ) ε q
        w.1 ∈ Ioo (-d_out) (h * (C.T_cut + 1 / 2)) ∧ |w.2.1| < r_z_win ∧
        |w.2.2 - A.k_loc μ₀| < r_M_win}
  hsheet_L : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out,
    sheet (A.a μ).s ε C_out (p μ).left (L μ ε)
  hsheet_R : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out,
    sheet (A.a μ).s ε C_out (p μ).right (R μ ε)
  hcentral : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out,
    central (A.a μ) (p μ) (L μ ε) (R μ ε) (A.k_loc μ) ε R₀ C_out ρ_out (C.curve μ (Real.sqrt ε))
  /-- Exact left/right outward step preserves the `r_trap` cone and stays in `box` and `window`. -/
  hpFwd_win_bd : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win,
    A.k_loc μ₀ / 4 ≤ A.pFwd μ ε w ∧ A.pFwd μ ε w ≤ 4 * A.k_loc μ₀
  hpInv_win_bd : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win,
    A.k_loc μ₀ / 4 ≤ I.pInv μ ε w ∧ I.pInv μ ε w ≤ 4 * A.k_loc μ₀
  hpFwd_tight_bd : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win,
    (15 / 16 : ℝ) * A.k_loc μ₀ ≤ A.pFwd μ ε w ∧ A.pFwd μ ε w ≤ (17 / 16 : ℝ) * A.k_loc μ₀
  hpInv_tight_bd : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win,
    (15 / 16 : ℝ) * A.k_loc μ₀ ≤ I.pInv μ ε w ∧ I.pInv μ ε w ≤ (17 / 16 : ℝ) * A.k_loc μ₀
  hL_exact_box : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ d_v ∈ Ioc (0 : ℝ) d_out,
    ∀ u, |u - A.u0 μ| ≤ r_trap → ε / d_v ^ 2 ≤ ξ_trap →
      let w := (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u)
      w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win ∧
      fromHeight (A.a μ) ε w ∈ (A.a μ).s.box ∧
      |m_L A G μ d_v (ε / d_v ^ 2) u - A.k_loc μ₀| < r_M_win
  hR_exact_box : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ d_v ∈ Ioc (0 : ℝ) d_out,
    ∀ u, |u - A.u0 μ| ≤ r_trap → ε / d_v ^ 2 ≤ ξ_trap →
      let w := (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u)
      w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win ∧
      fromHeight (A.a μ) ε w ∈ (A.a μ).s.box ∧
      |m_R A G μ d_v (ε / d_v ^ 2) u - A.k_loc μ₀| < r_M_win
  hL_trap_pred : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ d_v ∈ Ioc (0 : ℝ) (d_out / 2 + d_out / 4),
    ∀ u, |u - A.u0 μ| ≤ r_trap → ε / d_v ^ 2 ≤ ξ_trap →
      ∃ d' u', d' ∈ Ioc d_v d_out ∧ |u' - A.u0 μ| < r_trap ∧
        d_v + (A.k_loc μ₀ / 4) * ε ≤ d' ∧ d' ≤ d_v + (4 * A.k_loc μ₀) * ε ∧
        (A.a μ).s.step ε (fromHeight (A.a μ) ε (-d', -d' * u', m_L A G μ d' (ε / d' ^ 2) u')) =
          fromHeight (A.a μ) ε (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u)
  hR_trap_step : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ d_v ∈ Ioc (0 : ℝ) (d_out / 2 + d_out / 4),
    ∀ u, |u - A.u0 μ| ≤ r_trap → ε / d_v ^ 2 ≤ ξ_trap →
      let w := (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u)
      let w' := A.Fh μ ε w
      let d' := w'.1
      let u' := w'.2.1 / w'.1
      d' ∈ Ioc d_v d_out ∧ |u' - A.u0 μ| < r_trap ∧
      d_v + (A.k_loc μ₀ / 4) * ε ≤ d' ∧ d' ≤ d_v + (4 * A.k_loc μ₀) * ε ∧
      w'.2.2 = m_R A G μ d' (ε / d' ^ 2) u' ∧
      (A.a μ).s.step ε (fromHeight (A.a μ) ε w) = fromHeight (A.a μ) ε (d', d' * u', m_R A G μ d' (ε / d' ^ 2) u')
  /-- Central endpoint ratio lies inside the `r_trap` cone and iterates stay in `r_win` and `box`. -/
  hW_L_trap : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ r ∈ Icc (-R₀) R₀,
    let h := Real.sqrt ε
    let W_L : Three := C.Ψ_L μ h (r, C.Z_star μ h r, C.M_star μ h r)
    (-h) * W_L.1 ∈ Ioc (0 : ℝ) (d_in / 2) ∧ |W_L.2.1 / W_L.1 - A.u0 μ| ≤ r_trap ∧
    1 / W_L.1 ^ 2 ≤ ξ_trap
  hW_R_trap : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ r ∈ Icc (-R₀) R₀,
    let h := Real.sqrt ε
    let W_R : Three := C.Ψ_R μ h (r, C.Z_star μ h r, C.M_star μ h r)
    h * W_R.1 ∈ Ioc (0 : ℝ) (d_in / 2) ∧ |W_R.2.1 / W_R.1 - A.u0 μ| ≤ r_trap ∧
    1 / W_R.1 ^ 2 ≤ ξ_trap
  hiter_L_win : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ r ∈ Icc (-R₀) R₀,
    let h := Real.sqrt ε
    ∀ j ≤ C.N_step μ h,
      let Y := (C.Φ_inv μ h)^[j] (r, C.Z_star μ h r, C.M_star μ h r)
      scaleH h Y ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win ∧
      fromHeight (A.a μ) ε (scaleH h Y) ∈ (L μ ε).window ∧
      fromHeight (A.a μ) ε (scaleH h Y) ∈ (R μ ε).window
  hiter_R_win : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ r ∈ Icc (-R₀) R₀,
    let h := Real.sqrt ε
    ∀ j ≤ C.N_step μ h,
      let Y := (C.Φ_fwd μ h)^[j] (r, C.Z_star μ h r, C.M_star μ h r)
      scaleH h Y ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win ∧
      fromHeight (A.a μ) ε (scaleH h Y) ∈ (L μ ε).window ∧
      fromHeight (A.a μ) ε (scaleH h Y) ∈ (R μ ε).window
  hwind_sub_box_L : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ q ∈ (L μ ε).window,
    toHeight (A.a μ) ε q ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win
  hwind_sub_box_R : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ q ∈ (R μ ε).window,
    toHeight (A.a μ) ε q ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win
  hM_u_bd : ∀ μ ∈ ball μ₀ δ_out, |A.u0 μ| ≤ r_z_win / (2 * d_out) - G.r_u
  hstep_inj : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ico 0 ε_out, InjOn ((A.a μ).s.step ε) (A.a μ).s.box
  hsmall_out : (4 * A.k_loc μ₀) * ε_out ≤ min (d_out / 8) (d_in / 4)
  hsmall_C : Real.sqrt ε_out * C.R_big ≤ d_in / 4
  hsmall_CT : Real.sqrt ε_out * (C.T_cut + 2) ≤ d_in / 4
  hL_exact_on_L : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ d_v ∈ Ioc (0 : ℝ) d_out,
    ∀ u, |u - A.u0 μ| ≤ r_u_win → ε / d_v ^ 2 ≤ ξ_trap →
      let w := (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u)
      fromHeight (A.a μ) ε w ∈ (A.a μ).s.box →
      let y : Three := (Real.log d_v, (ε / d_v ^ 2) / G.ξ_L, u)
      let y' := y + d_v • G.E_L.B μ y (G.ϑ_L μ y)
      let d' := Real.exp y'.1
      d' ∈ Ioc (0 : ℝ) d_v ∧
      A.Fh μ ε w = (-d', -d' * y'.2.2, m_L A G μ d' (ε / d' ^ 2) y'.2.2)
  hR_exact_on_R : ∀ μ ∈ ball μ₀ δ_out, ∀ ε ∈ Ioo 0 ε_out, ∀ d_v ∈ Ioc (0 : ℝ) d_out,
    ∀ u, |u - A.u0 μ| ≤ r_u_win → ε / d_v ^ 2 ≤ ξ_trap →
      let w := (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u)
      fromHeight (A.a μ) ε w ∈ (A.a μ).s.box →
      let y : Three := (Real.log d_v, (ε / d_v ^ 2) / G.ξ_R, u)
      let y' := y + d_v • G.E_R.B μ y (G.ϑ_R μ y)
      let d' := Real.exp y'.1
      d' ∈ Ioc (0 : ℝ) d_v ∧
      I.Gh μ ε w = (d', d' * y'.2.2, m_R A G μ d' (ε / d' ^ 2) y'.2.2)

/-- Opaque context structure for constructing `OutwardSheetData`. -/
private structure TrapCtx (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (T : TrialData A I) where
  δ_t : ℝ
  ε_t : ℝ
  r_win : ℝ
  r_u_win : ℝ
  r_z_win : ℝ
  r_M_win : ℝ
  M_u : ℝ
  M_e : ℝ
  M_off : ℝ
  C_ϑ_max : ℝ
  L_p : ℝ
  L_g : ℝ
  r_trap : ℝ
  ξ_trap : ℝ
  d_out : ℝ
  d_in : ℝ
  hδ_t : 0 < δ_t
  hδ_g : δ_t ≤ G.δ_g
  hδ_tr : δ_t ≤ T.δ_tr
  hδ_I : δ_t ≤ I.δ_inv
  hδ_a : δ_t ≤ A.δ_a
  hε_t : 0 < ε_t
  hε_t_I : ε_t ≤ I.ε_inv / 2
  hε_t_a : ε_t ≤ A.ε_a / 2
  hr_win : 0 < r_win
  hr_win_I : r_win ≤ I.r_h
  hr_u_win : 0 < r_u_win
  hr_u_win_G : r_u_win ≤ G.r_u / 2
  hr_u_win_M : M_e * r_u_win ≤ r_win / 8
  hr_z_win : 0 < r_z_win
  hr_M_win : 0 < r_M_win
  hr_win_eq : r_z_win = r_win / 2 ∧ r_M_win = r_win / 2
  hM_u : 0 < M_u
  hM_e : 0 < M_e
  hM_off : 0 < M_off
  hC_ϑ : 0 < C_ϑ_max
  hC_ϑ_L : G.E_L.C_ϑ ≤ C_ϑ_max
  hC_ϑ_R : G.E_R.C_ϑ ≤ C_ϑ_max
  hL_p : 0 < L_p
  hL_g : 0 < L_g
  hr_trap : 0 < r_trap
  hr_trap_u : r_trap ≤ r_u_win / 2
  hr_trap_gap : M_e * r_trap ≤ (A.k_loc μ₀ - A.l_loc μ₀) / 16
  hξ_trap : 0 < ξ_trap
  hξ_trap_L : ξ_trap ≤ G.ξ_L / 4
  hξ_trap_R : ξ_trap ≤ G.ξ_R / 4
  hξ_trap_1 : ξ_trap ≤ 1
  hξ_trap_win : C_ϑ_max * (r_u_win + 1) * ξ_trap ≤ r_win / 8
  hξ_trap_gap : C_ϑ_max * (M_u + G.r_u + 1) * ξ_trap ≤ (A.k_loc μ₀ - A.l_loc μ₀) / 16
  hd_out : 0 < d_out
  hd_out_g : d_out ≤ G.d₀ / 2
  hd_out_1 : d_out ≤ 1
  hd_out_sum1 : 2 * (M_u + G.r_u + 4) * d_out ≤ 1
  hd_out_rwin : d_out * (M_u + G.r_u + 1) ≤ r_win / 4
  hd_out_box : d_out * (M_u + G.r_u + 1) + d_out ^ 2 ≤ A.r_box / 4
  hd_out_log2 : d_out * ξ_trap * max G.E_L.A_hi G.E_R.A_hi ≤ Real.log 2
  hd_out_pred_L : 2 * d_out * G.E_L.C_B * (G.E_L.d₀ + G.E_L.ξ₀) ≤ min r_trap (r_u_win / 2)
  hd_out_pred_R : 2 * d_out * G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀) ≤ min r_trap (r_u_win / 2)
  hd_out_err : (L_g + L_p * (M_u + G.r_u + 1) + G.K_sup * (M_u + G.r_u + 1)) * (2 * (M_u + G.r_u + 4) * d_out) +
    M_e * (M_u + G.r_u + 1) * (M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + L_g + L_p + 1) * (M_u + G.r_u + 1) * (2 * d_out * ξ_trap) ≤
    (A.k_loc μ₀ - A.l_loc μ₀) * r_trap / 8
  hd_out_du : (M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + L_g + L_p + 1) * (M_u + G.r_u + 1) * (2 * d_out * ξ_trap) ≤ r_trap
  hd_out_mwin_k : ∀ μ ∈ ball μ₀ δ_t, |A.k_loc μ - A.k_loc μ₀| < r_win / 8
  hd_out_mwin_K : G.K_sup * d_out ≤ r_win / 8
  hd_out_box_M : ∀ μ ∈ ball μ₀ δ_t,
    d_out ^ 2 / 2 + d_out ^ 2 * ξ_trap * (|A.k_loc μ| + r_win / 2 + M_off) ≤ A.r_box / 4
  hd_out_eps : d_out ^ 2 * ξ_trap ≤ ε_t
  hd_out_step : (4 * A.k_loc μ₀) * (d_out ^ 2 * ξ_trap) ≤ d_out / 8
  hd_in_eq : d_in = d_out / 2
  hkl_gap : ∀ μ ∈ ball μ₀ δ_t, (A.k_loc μ₀ - A.l_loc μ₀) / 2 ≤ A.k_loc μ - A.l_loc μ
  hcoeff : ∀ μ ∈ ball μ₀ δ_t,
    |A.u0 μ| ≤ M_u ∧ |e (A.a μ)| ≤ M_e ∧ |offset (A.a μ)| ≤ M_off ∧
    A.k_loc μ₀ / 2 ≤ A.k_loc μ ∧ A.k_loc μ ≤ 2 * A.k_loc μ₀
  hpFwd_bd : ∀ μ ∈ ball μ₀ δ_t, ∀ ε ∈ Icc (-ε_t) ε_t,
    ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win,
      A.k_loc μ₀ / 4 ≤ A.pFwd μ ε w ∧ A.pFwd μ ε w ≤ 4 * A.k_loc μ₀
  hpInv_bd : ∀ μ ∈ ball μ₀ δ_t, ∀ ε ∈ Icc (-ε_t) ε_t,
    ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win,
      A.k_loc μ₀ / 4 ≤ I.pInv μ ε w ∧ I.pInv μ ε w ≤ 4 * A.k_loc μ₀
  hpFwd_tight_bd : ∀ μ ∈ ball μ₀ δ_t, ∀ ε ∈ Icc (-ε_t) ε_t,
    ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win,
      (15 / 16 : ℝ) * A.k_loc μ₀ ≤ A.pFwd μ ε w ∧ A.pFwd μ ε w ≤ (17 / 16 : ℝ) * A.k_loc μ₀
  hpInv_tight_bd : ∀ μ ∈ ball μ₀ δ_t, ∀ ε ∈ Icc (-ε_t) ε_t,
    ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win,
      (15 / 16 : ℝ) * A.k_loc μ₀ ≤ I.pInv μ ε w ∧ I.pInv μ ε w ≤ (17 / 16 : ℝ) * A.k_loc μ₀
  hpFwd_lip : ∀ μ ∈ ball μ₀ δ_t, ∀ ε ∈ Icc (-ε_t) ε_t,
    ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win,
      |A.pFwd μ ε w - w.2.2| ≤ L_p * (|w.1| + |w.2.1| + |ε|)
  hgFwd_lip : ∀ μ ∈ ball μ₀ δ_t, ∀ ε ∈ Icc (-ε_t) ε_t,
    ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win,
      |A.gFwd μ ε w - v (A.a μ)| ≤ L_g * (|w.1| + |w.2.1| + |ε|)
  hstep_inj : ∀ μ ∈ ball μ₀ A.δ_a, ∀ ε ∈ Ico 0 A.ε_a, InjOn ((A.a μ).s.step ε) (A.a μ).s.box

private lemma TrapCtx.g_minus_pu_sign {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : TrapCtx A I G T)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ_t) {ε d_v u' u_m ϑ_val σ : ℝ}
    (hε_in : ε ∈ Icc (0 : ℝ) ctx.ε_t)
    (hd_pos : 0 < d_v) (hd_le : d_v ≤ 2 * ctx.d_out)
    (hξ_le : ε / d_v ^ 2 ≤ ctx.ξ_trap)
    (hu'_in : |u' - A.u0 μ| ≤ 2 * ctx.r_trap)
    (hdu_m : |u' - u_m| ≤ (ctx.M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + ctx.L_g + ctx.L_p + 1) *
      (ctx.M_u + G.r_u + 1) * (2 * ctx.d_out * ctx.ξ_trap))
    (hϑ_bd : |ϑ_val| ≤ G.K_sup * d_v + ctx.C_ϑ_max * (ε / d_v ^ 2) * |u_m - A.u0 μ|)
    (hw_in : (σ * d_v, σ * d_v * u_m, A.m0 μ u_m + ϑ_val) ∈
      closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_win)
    (hσ : |σ| = 1) (hge : ctx.r_trap ≤ |u' - A.u0 μ|)
    (hum_le : |u_m - A.u0 μ| ≤ |u' - A.u0 μ|) :
    let w := (σ * d_v, σ * d_v * u_m, A.m0 μ u_m + ϑ_val)
    (u' - A.u0 μ > 0 → A.gFwd μ ε w - A.pFwd μ ε w * u' < 0) ∧
    (u' - A.u0 μ < 0 → 0 < A.gFwd μ ε w - A.pFwd μ ε w * u') := by
  intro w
  have hc := ctx.hcoeff μ hμ
  have hμa := ball_subset_ball ctx.hδ_a hμ
  have hε_s : ε ∈ Icc (-ctx.ε_t) ctx.ε_t := ⟨by linarith only [hε_in.1, ctx.hε_t], hε_in.2⟩
  have hw := hw_in
  have hg := ctx.hgFwd_lip μ hμ ε hε_s w hw
  have hp := ctx.hpFwd_lip μ hμ ε hε_s w hw
  have hdu : |u' - A.u0 μ| ≤ G.r_u := hu'_in.trans (by linarith only [ctx.hr_trap_u, ctx.hr_u_win_G, G.hr_u])
  have hu'_bd : |u'| ≤ ctx.M_u + G.r_u + 1 := by
    have ha := abs_add_le (u' - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at ha
    linarith only [ha, hdu, hc.1]
  have hum_bd : |u_m| ≤ ctx.M_u + G.r_u + 1 := by
    have ha := abs_add_le (u_m - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at ha
    linarith only [ha, hum_le, hdu, hc.1]
  have hsum_d : |w.1| + |w.2.1| + |ε| ≤ 2 * (ctx.M_u + G.r_u + 4) * ctx.d_out := by
    have h1 : |w.1| = d_v := by change |σ * d_v| = d_v; rw [abs_mul, hσ, one_mul, abs_of_pos hd_pos]
    have h2 : |w.2.1| ≤ d_v * (ctx.M_u + G.r_u + 1) := by
      change |σ * d_v * u_m| ≤ _; rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hd_pos]
      exact mul_le_mul_of_nonneg_left hum_bd hd_pos.le
    have h3 : |ε| ≤ 2 * d_v := by
      rw [abs_of_nonneg hε_in.1]
      have hε_d2 : ε ≤ d_v ^ 2 * ctx.ξ_trap := by
        have := (div_le_iff₀ (sq_pos_of_pos hd_pos)).mp hξ_le; linarith only [this]
      have hxi := mul_le_of_le_one_right (sq_nonneg d_v) ctx.hξ_trap_1
      have hd_2 : d_v ≤ 2 := hd_le.trans (by linarith only [ctx.hd_out_1])
      calc ε ≤ d_v ^ 2 * ctx.ξ_trap := hε_d2
        _ ≤ d_v ^ 2 := hxi
        _ ≤ 2 * d_v := by nlinarith only [hd_2, hd_pos]
    have hfac : |w.1| + |w.2.1| + |ε| ≤ (ctx.M_u + G.r_u + 4) * d_v := by linarith only [h1, h2, h3]
    calc |w.1| + |w.2.1| + |ε| ≤ (ctx.M_u + G.r_u + 4) * d_v := hfac
      _ ≤ (ctx.M_u + G.r_u + 4) * (2 * ctx.d_out) :=
          mul_le_mul_of_nonneg_left hd_le (by linarith only [ctx.hM_u, G.hr_u])
      _ = 2 * (ctx.M_u + G.r_u + 4) * ctx.d_out := by ring
  have hmain : A.gFwd μ ε w - A.pFwd μ ε w * u' =
      -((A.k_loc μ - A.l_loc μ) - e (A.a μ) * (u' - A.u0 μ)) * (u' - A.u0 μ) +
      ((A.gFwd μ ε w - v (A.a μ)) - (A.pFwd μ ε w - w.2.2) * u' - ϑ_val * u' - e (A.a μ) * (u' - u_m) * u') := by
    have hv := A.u0_mul_k hμa
    have he := A.e_mul_u0 hμa
    change A.gFwd μ ε w - A.pFwd μ ε w * u' =
      -((A.k_loc μ - A.l_loc μ) - e (A.a μ) * (u' - A.u0 μ)) * (u' - A.u0 μ) +
      ((A.gFwd μ ε w - v (A.a μ)) - (A.pFwd μ ε w - (A.m0 μ u_m + ϑ_val)) * u' - ϑ_val * u' - e (A.a μ) * (u' - u_m) * u')
    dsimp only [AdaptedLocalData.m0]
    linear_combination -hv + he * (u' - A.u0 μ)
  have herr_abs : |(A.gFwd μ ε w - v (A.a μ)) - (A.pFwd μ ε w - w.2.2) * u' - ϑ_val * u' - e (A.a μ) * (u' - u_m) * u'| <
      ((A.k_loc μ₀ - A.l_loc μ₀) / 4) * |u' - A.u0 μ| := by
    have hgap_pos : 0 < A.k_loc μ₀ - A.l_loc μ₀ := sub_pos.mpr (A.l_lt_k μ₀ (mem_ball_self A.hδ_a))
    have ht0 := abs_sub ((A.gFwd μ ε w - v (A.a μ)) - (A.pFwd μ ε w - w.2.2) * u' - ϑ_val * u') (e (A.a μ) * (u' - u_m) * u')
    have ht1 := abs_sub ((A.gFwd μ ε w - v (A.a μ)) - (A.pFwd μ ε w - w.2.2) * u') (ϑ_val * u')
    have ht2 := abs_sub (A.gFwd μ ε w - v (A.a μ)) ((A.pFwd μ ε w - w.2.2) * u')
    rw [abs_mul, abs_mul] at ht0; rw [abs_mul] at ht1 ht2
    have hϑ1 : |ϑ_val| * |u'| ≤ G.K_sup * (ctx.M_u + G.r_u + 1) * d_v +
        ctx.C_ϑ_max * (ctx.M_u + G.r_u + 1) * ctx.ξ_trap * |u' - A.u0 μ| := by
      have hm1 := mul_le_mul_of_nonneg_right hϑ_bd (abs_nonneg u')
      have hS_pos : 0 ≤ ctx.M_u + G.r_u + 1 := by linarith only [ctx.hM_u, G.hr_u]
      have hm3 := mul_le_mul_of_nonneg_left hξ_le (mul_nonneg (mul_nonneg ctx.hC_ϑ.le hS_pos) (abs_nonneg (u' - A.u0 μ)))
      have hm4 := mul_le_mul_of_nonneg_left hum_le (mul_nonneg ctx.hC_ϑ.le (div_nonneg hε_in.1 (sq_nonneg d_v)))
      calc |ϑ_val| * |u'|
          ≤ (G.K_sup * d_v + ctx.C_ϑ_max * (ε / d_v ^ 2) * |u_m - A.u0 μ|) * |u'| := hm1
        _ ≤ (G.K_sup * d_v + ctx.C_ϑ_max * (ε / d_v ^ 2) * |u' - A.u0 μ|) * (ctx.M_u + G.r_u + 1) :=
            mul_le_mul (add_le_add le_rfl hm4) hu'_bd (abs_nonneg u')
              (add_nonneg (mul_nonneg G.hK_sup.le hd_pos.le)
                (mul_nonneg (mul_nonneg ctx.hC_ϑ.le (div_nonneg hε_in.1 (sq_nonneg d_v))) (abs_nonneg _)))
        _ = G.K_sup * (ctx.M_u + G.r_u + 1) * d_v +
              ctx.C_ϑ_max * (ctx.M_u + G.r_u + 1) * |u' - A.u0 μ| * (ε / d_v ^ 2) := by ring
        _ ≤ G.K_sup * (ctx.M_u + G.r_u + 1) * d_v +
              ctx.C_ϑ_max * (ctx.M_u + G.r_u + 1) * |u' - A.u0 μ| * ctx.ξ_trap :=
            add_le_add le_rfl hm3
        _ = G.K_sup * (ctx.M_u + G.r_u + 1) * d_v +
              ctx.C_ϑ_max * (ctx.M_u + G.r_u + 1) * ctx.ξ_trap * |u' - A.u0 μ| := by ring
    have hgp : |A.gFwd μ ε w - v (A.a μ)| + |A.pFwd μ ε w - w.2.2| * |u'| ≤
        (ctx.L_g + ctx.L_p * (ctx.M_u + G.r_u + 1)) * (2 * (ctx.M_u + G.r_u + 4) * ctx.d_out) := by
      have hp' : |A.pFwd μ ε w - w.2.2| * |u'| ≤ ctx.L_p * (ctx.M_u + G.r_u + 1) * (|w.1| + |w.2.1| + |ε|) := by
        calc _ ≤ (ctx.L_p * (|w.1| + |w.2.1| + |ε|)) * (ctx.M_u + G.r_u + 1) :=
              mul_le_mul hp hu'_bd (abs_nonneg _) (mul_nonneg ctx.hL_p.le (by positivity))
          _ = ctx.L_p * (ctx.M_u + G.r_u + 1) * (|w.1| + |w.2.1| + |ε|) := by ring
      have hsum_le : (ctx.L_g + ctx.L_p * (ctx.M_u + G.r_u + 1)) * (|w.1| + |w.2.1| + |ε|) ≤
          (ctx.L_g + ctx.L_p * (ctx.M_u + G.r_u + 1)) * (2 * (ctx.M_u + G.r_u + 4) * ctx.d_out) :=
        mul_le_mul_of_nonneg_left hsum_d (add_nonneg ctx.hL_g.le (mul_nonneg ctx.hL_p.le (by linarith only [ctx.hM_u, G.hr_u])))
      have hsum_eq : ctx.L_g * (|w.1| + |w.2.1| + |ε|) + ctx.L_p * (ctx.M_u + G.r_u + 1) * (|w.1| + |w.2.1| + |ε|) =
          (ctx.L_g + ctx.L_p * (ctx.M_u + G.r_u + 1)) * (|w.1| + |w.2.1| + |ε|) := by ring
      have h1 : |A.gFwd μ ε w - v (A.a μ)| + |A.pFwd μ ε w - w.2.2| * |u'| ≤
          (ctx.L_g + ctx.L_p * (ctx.M_u + G.r_u + 1)) * (|w.1| + |w.2.1| + |ε|) := by
        linarith only [hg, hp', hsum_eq]
      exact h1.trans hsum_le
    have hK_d : G.K_sup * (ctx.M_u + G.r_u + 1) * d_v ≤ G.K_sup * (ctx.M_u + G.r_u + 1) * (2 * (ctx.M_u + G.r_u + 4) * ctx.d_out) :=
      mul_le_mul_of_nonneg_left (by
        have h1 : 1 ≤ ctx.M_u + G.r_u + 4 := by linarith only [ctx.hM_u, G.hr_u]
        have h2 := mul_le_mul_of_nonneg_right h1 ctx.hd_out.le
        linarith only [hd_le, h2])
        (mul_nonneg G.hK_sup.le (by linarith only [ctx.hM_u, G.hr_u]))
    have he_m : |e (A.a μ)| * |u' - u_m| * |u'| ≤
        ctx.M_e * (ctx.M_u + G.r_u + 1) * (ctx.M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + ctx.L_g + ctx.L_p + 1) *
          (ctx.M_u + G.r_u + 1) * (2 * ctx.d_out * ctx.ξ_trap) := by
      have hm1 := mul_le_mul (mul_le_mul hc.2.1 hdu_m (abs_nonneg _) ctx.hM_e.le) hu'_bd (abs_nonneg _)
        (mul_nonneg ctx.hM_e.le ((abs_nonneg _).trans hdu_m))
      exact hm1.trans_eq (by ring)
    have hξ_t := mul_le_mul_of_nonneg_right ctx.hξ_trap_gap (abs_nonneg (u' - A.u0 μ))
    have hd_t : (ctx.L_g + ctx.L_p * (ctx.M_u + G.r_u + 1) + G.K_sup * (ctx.M_u + G.r_u + 1)) *
        (2 * (ctx.M_u + G.r_u + 4) * ctx.d_out) +
        ctx.M_e * (ctx.M_u + G.r_u + 1) * (ctx.M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + ctx.L_g + ctx.L_p + 1) *
          (ctx.M_u + G.r_u + 1) * (2 * ctx.d_out * ctx.ξ_trap) ≤
        ((A.k_loc μ₀ - A.l_loc μ₀) / 8) * |u' - A.u0 μ| :=
      ctx.hd_out_err.trans (by
        have := mul_le_mul_of_nonneg_left hge (by linarith only [hgap_pos] : 0 ≤ (A.k_loc μ₀ - A.l_loc μ₀) / 8)
        linarith only [this])
    have hgp_eq : (ctx.L_g + ctx.L_p * (ctx.M_u + G.r_u + 1)) * (2 * (ctx.M_u + G.r_u + 4) * ctx.d_out) +
        G.K_sup * (ctx.M_u + G.r_u + 1) * (2 * (ctx.M_u + G.r_u + 4) * ctx.d_out) =
        (ctx.L_g + ctx.L_p * (ctx.M_u + G.r_u + 1) + G.K_sup * (ctx.M_u + G.r_u + 1)) *
          (2 * (ctx.M_u + G.r_u + 4) * ctx.d_out) := by ring
    have hsum_err := add_le_add (add_le_add (add_le_add hgp hK_d) hξ_t) he_m
    have hgap_u : 0 < ((A.k_loc μ₀ - A.l_loc μ₀) / 16) * |u' - A.u0 μ| :=
      mul_pos (by linarith only [hgap_pos]) (lt_of_lt_of_le ctx.hr_trap hge)
    linarith only [ht0, ht1, ht2, hϑ1, hgp_eq, hsum_err, hd_t, hgap_u]
  have hcoef : (A.k_loc μ₀ - A.l_loc μ₀) / 4 ≤ (A.k_loc μ - A.l_loc μ) - e (A.a μ) * (u' - A.u0 μ) := by
    have hgap_pos : 0 < A.k_loc μ₀ - A.l_loc μ₀ := sub_pos.mpr (A.l_lt_k μ₀ (mem_ball_self A.hδ_a))
    have hkl := ctx.hkl_gap μ hμ
    have he_u : |e (A.a μ) * (u' - A.u0 μ)| ≤ (A.k_loc μ₀ - A.l_loc μ₀) / 8 := by
      rw [abs_mul]
      have h1 : |e (A.a μ)| * |u' - A.u0 μ| ≤ ctx.M_e * (2 * ctx.r_trap) :=
        mul_le_mul hc.2.1 hu'_in (abs_nonneg _) ctx.hM_e.le
      linarith only [h1, ctx.hr_trap_gap]
    have he_le := (abs_le.mp he_u).2
    linarith only [hkl, he_le, hgap_pos]
  rw [hmain]
  constructor
  · intro hpos
    rw [abs_of_pos hpos] at herr_abs
    have h1 := mul_le_mul_of_nonneg_right hcoef hpos.le
    have h2 := (abs_lt.mp herr_abs).2
    linarith only [h1, h2]
  · intro hneg
    rw [abs_of_neg hneg] at herr_abs
    have h1 := mul_le_mul_of_nonneg_right hcoef (by linarith only [hneg] : 0 ≤ -(u' - A.u0 μ))
    have h2 := (abs_lt.mp herr_abs).1
    have h1' : ((A.k_loc μ₀ - A.l_loc μ₀) / 4) * (-(u' - A.u0 μ)) ≤
        -((A.k_loc μ - A.l_loc μ) - e (A.a μ) * (u' - A.u0 μ)) * (u' - A.u0 μ) := by
      linarith only [h1]
    linarith only [h1', h2]

private lemma TrapCtx.vartheta_bound {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : TrapCtx A I G T)
    (pos : Bool) {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ_t) {d_v ξ u : ℝ}
    (hd : d_v ∈ Ioc (0 : ℝ) G.d₀) (hξ : ξ ∈ Ioc (0 : ℝ) (if pos then G.ξ_R else G.ξ_L)) :
    |(if pos then G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u)
             else G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u))| ≤
      G.K_sup * d_v + ctx.C_ϑ_max * ξ * |u - A.u0 μ| := by
  have hμg := ball_subset_ball ctx.hδ_g hμ
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte] at hξ ⊢
    have hE : ξ / G.ξ_L ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hξ.1 G.hξ_L, (div_le_one G.hξ_L).mpr hξ.2⟩
    have hsup := G.L_sup μ hμg (Real.log d_v, ξ / G.ξ_L, u) (Real.log_le_log hd.1 hd.2) hE
    dsimp only at hsup; rw [Real.exp_log hd.1, G.θbar_L_eq, G.hξ_L_eq] at hsup
    have hμE := ball_subset_ball G.hδ_L hμg
    have hθ0 := G.E_L.θbar_u0 μ hμE (ξ / G.ξ_L) ⟨hE.1.le, hE.2⟩
    have hcd := (G.E_L.θbar_cdb μ hμE).contDiff
    have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => G.E_L.θbar G.E_L.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_L, s))
      (f' := fun s => fderiv ℝ (G.E_L.θbar G.E_L.ξ₀ (A.v1ParamOf μ)) (ξ / G.ξ_L, s) (0, 1))
      (fun s _ => (((hcd.differentiable (by norm_num) (ξ / G.ξ_L, s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s (ξ / G.ξ_L)).prodMk (hasDerivAt_id' s)))).hasDerivWithinAt)
      (fun s _ => by simpa [Real.norm_eq_abs, abs_of_pos hE.1] using G.E_L.θbar_du_bd μ hμE (ξ / G.ξ_L, s))
      (mem_univ (A.u0 μ)) (mem_univ u)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hθ0, sub_zero] at hm
    have hξ_canc : G.E_L.ξ₀ * (ξ / G.ξ_L) = ξ := by rw [← G.hξ_L_eq]; field_simp [G.hξ_L.ne']
    have hθ_bd : |G.E_L.θbar G.E_L.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_L, u)| ≤ ctx.C_ϑ_max * ξ * |u - A.u0 μ| :=
      hm.trans (by
        rw [mul_assoc G.E_L.C_ϑ G.E_L.ξ₀ (ξ / G.ξ_L), hξ_canc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ctx.hC_ϑ_L hξ.1.le) (abs_nonneg _))
    have ht := abs_add_le
      (G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u) - G.E_L.θbar G.E_L.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_L, u))
      (G.E_L.θbar G.E_L.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_L, u))
    rw [sub_add_cancel] at ht
    rw [G.hξ_L_eq] at hθ_bd ht ⊢
    linarith only [ht, hsup, hθ_bd]
  · simp only [↓reduceIte] at hξ ⊢
    have hE : ξ / G.ξ_R ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hξ.1 G.hξ_R, (div_le_one G.hξ_R).mpr hξ.2⟩
    have hsup := G.R_sup μ hμg (Real.log d_v, ξ / G.ξ_R, u) (Real.log_le_log hd.1 hd.2) hE
    dsimp only at hsup; rw [Real.exp_log hd.1, G.θbar_R_eq, G.hξ_R_eq] at hsup
    have hμE := ball_subset_ball G.hδ_R hμg
    have hθ0 := G.E_R.θbar_u0 μ hμE (ξ / G.ξ_R) ⟨hE.1.le, hE.2⟩
    have hcd := (G.E_R.θbar_cdb μ hμE).contDiff
    have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_R, s))
      (f' := fun s => fderiv ℝ (G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ)) (ξ / G.ξ_R, s) (0, 1))
      (fun s _ => (((hcd.differentiable (by norm_num) (ξ / G.ξ_R, s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s (ξ / G.ξ_R)).prodMk (hasDerivAt_id' s)))).hasDerivWithinAt)
      (fun s _ => by simpa [Real.norm_eq_abs, abs_of_pos hE.1] using G.E_R.θbar_du_bd μ hμE (ξ / G.ξ_R, s))
      (mem_univ (A.u0 μ)) (mem_univ u)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hθ0, sub_zero] at hm
    have hξ_canc : G.E_R.ξ₀ * (ξ / G.ξ_R) = ξ := by rw [← G.hξ_R_eq]; field_simp [G.hξ_R.ne']
    have hθ_bd : |G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_R, u)| ≤ ctx.C_ϑ_max * ξ * |u - A.u0 μ| :=
      hm.trans (by
        rw [mul_assoc G.E_R.C_ϑ G.E_R.ξ₀ (ξ / G.ξ_R), hξ_canc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ctx.hC_ϑ_R hξ.1.le) (abs_nonneg _))
    have ht := abs_add_le
      (G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u) - G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_R, u))
      (G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_R, u))
    rw [sub_add_cancel] at ht
    rw [G.hξ_R_eq] at hθ_bd ht ⊢
    linarith only [ht, hsup, hθ_bd]

private lemma TrapCtx.m_in_win {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : TrapCtx A I G T)
    (pos : Bool) {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ_t) {ε d_v u : ℝ}
    (hε_p : 0 < ε) (hd_pos : 0 < d_v) (hd_le : d_v ≤ ctx.d_out)
    (hξ_le : ε / d_v ^ 2 ≤ ctx.ξ_trap) (hu : |u - A.u0 μ| ≤ ctx.r_u_win) :
    let σ := if pos then (1 : ℝ) else (-1 : ℝ)
    let M := if pos then m_R A G μ d_v (ε / d_v ^ 2) u else m_L A G μ d_v (ε / d_v ^ 2) u
    (σ * d_v, σ * d_v * u, M) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_win ∧
    fromHeight (A.a μ) ε (σ * d_v, σ * d_v * u, M) ∈ (A.a μ).s.box ∧
    |M - A.k_loc μ₀| < ctx.r_M_win := by
  intro σ M
  have hc := ctx.hcoeff μ hμ
  have hσ : |σ| = 1 := by cases pos <;> simp [σ]
  have hε_le : ε ≤ ctx.d_out ^ 2 * ctx.ξ_trap := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hd_pos)).mp hξ_le
    calc ε ≤ ctx.ξ_trap * d_v ^ 2 := h1
      _ ≤ ctx.ξ_trap * ctx.d_out ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_pos.le hd_le 2) ctx.hξ_trap.le
      _ = ctx.d_out ^ 2 * ctx.ξ_trap := mul_comm _ _
  have hξ_in : ε / d_v ^ 2 ∈ Ioc (0 : ℝ) (if pos then G.ξ_R else G.ξ_L) := by
    refine ⟨div_pos hε_p (sq_pos_of_pos hd_pos), hξ_le.trans ?_⟩
    cases pos
    · exact ctx.hξ_trap_L.trans (by dsimp; linarith only [G.hξ_L])
    · exact ctx.hξ_trap_R.trans (by dsimp; linarith only [G.hξ_R])
  have hϑ := ctx.vartheta_bound pos hμ ⟨hd_pos, hd_le.trans (by linarith only [ctx.hd_out_g, G.hd₀])⟩ hξ_in (u := u)
  have hM_diff : |M - A.k_loc μ| ≤ 3 * ctx.r_win / 8 := by
    have hm0 : |A.m0 μ u - A.k_loc μ| ≤ ctx.r_win / 8 := by
      rw [show A.m0 μ u - A.k_loc μ = -e (A.a μ) * (u - A.u0 μ) by dsimp [AdaptedLocalData.m0]; ring, abs_mul, abs_neg]
      exact (mul_le_mul hc.2.1 hu (abs_nonneg _) ctx.hM_e.le).trans ctx.hr_u_win_M
    have hK_le : G.K_sup * d_v ≤ ctx.r_win / 8 :=
      (mul_le_mul_of_nonneg_left hd_le G.hK_sup.le).trans ctx.hd_out_mwin_K
    have hC_le : ctx.C_ϑ_max * (ε / d_v ^ 2) * |u - A.u0 μ| ≤ ctx.r_win / 8 := by
      calc ctx.C_ϑ_max * (ε / d_v ^ 2) * |u - A.u0 μ|
          ≤ ctx.C_ϑ_max * ctx.ξ_trap * (ctx.r_u_win + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hξ_le ctx.hC_ϑ.le)
              (by linarith only [hu]) (abs_nonneg _) (mul_nonneg ctx.hC_ϑ.le ctx.hξ_trap.le)
        _ = ctx.C_ϑ_max * (ctx.r_u_win + 1) * ctx.ξ_trap := by ring
        _ ≤ ctx.r_win / 8 := ctx.hξ_trap_win
    cases pos <;> simp only [M, Bool.false_eq_true, ↓reduceIte, m_L, m_R] at hϑ ⊢
    · have ha := abs_add_le (A.m0 μ u - A.k_loc μ) (G.ϑ_L μ (Real.log d_v, ε / d_v ^ 2 / G.ξ_L, u))
      rw [show A.m0 μ u - A.k_loc μ + G.ϑ_L μ (Real.log d_v, ε / d_v ^ 2 / G.ξ_L, u) =
          A.m0 μ u + G.ϑ_L μ (Real.log d_v, ε / d_v ^ 2 / G.ξ_L, u) - A.k_loc μ by ring] at ha
      linarith only [ha, hm0, hϑ, hK_le, hC_le]
    · have ha := abs_add_le (A.m0 μ u - A.k_loc μ) (G.ϑ_R μ (Real.log d_v, ε / d_v ^ 2 / G.ξ_R, u))
      rw [show A.m0 μ u - A.k_loc μ + G.ϑ_R μ (Real.log d_v, ε / d_v ^ 2 / G.ξ_R, u) =
          A.m0 μ u + G.ϑ_R μ (Real.log d_v, ε / d_v ^ 2 / G.ξ_R, u) - A.k_loc μ by ring] at ha
      linarith only [ha, hm0, hϑ, hK_le, hC_le]
  have hx_a : |σ * d_v| < min ctx.r_win A.r_box := by
    rw [abs_mul, hσ, one_mul, abs_of_pos hd_pos]
    have h1 : 1 ≤ ctx.M_u + G.r_u + 1 := by linarith only [ctx.hM_u, G.hr_u]
    have hm := mul_le_mul_of_nonneg_left h1 ctx.hd_out.le
    refine lt_min ?_ ?_
    · linarith only [hd_le, hm, ctx.hd_out_rwin, ctx.hr_win]
    · linarith only [hd_le, hm, ctx.hd_out_box, sq_nonneg ctx.d_out, A.hr_box]
  have hz_a : |σ * d_v * u| < min ctx.r_win A.r_box := by
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hd_pos]
    have hu_bd : |u| ≤ ctx.M_u + G.r_u + 1 := by
      have ha := abs_add_le (u - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at ha
      linarith only [ha, hu, ctx.hr_u_win_G, G.hr_u, hc.1]
    have hm := mul_le_mul hd_le hu_bd (abs_nonneg u) ctx.hd_out.le
    refine lt_min ?_ ?_
    · linarith only [hm, ctx.hd_out_rwin, ctx.hr_win]
    · linarith only [hm, ctx.hd_out_box, sq_nonneg ctx.d_out, A.hr_box]
  have hM_a : |M - A.k_loc μ₀| < ctx.r_win := by
    have ha := abs_add_le (M - A.k_loc μ) (A.k_loc μ - A.k_loc μ₀); rw [sub_add_sub_cancel] at ha
    linarith only [ha, hM_diff, ctx.hd_out_mwin_k μ hμ, ctx.hr_win]
  have hM_mw : |M - A.k_loc μ₀| < ctx.r_M_win := by
    have ha := abs_add_le (M - A.k_loc μ) (A.k_loc μ - A.k_loc μ₀); rw [sub_add_sub_cancel] at ha
    rw [ctx.hr_win_eq.2]; linarith only [ha, hM_diff, ctx.hd_out_mwin_k μ hμ]
  have hmem_win : (σ * d_v, σ * d_v * u, M) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_win := by
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using hx_a.trans_le (min_le_left _ _))
      (max_lt (by simpa [Real.dist_eq] using hz_a.trans_le (min_le_left _ _))
        (by simpa [Real.dist_eq] using hM_a))
  have hmem_box : fromHeight (A.a μ) ε (σ * d_v, σ * d_v * u, M) ∈ (A.a μ).s.box := by
    rw [A.box_eq μ (ball_subset_ball ctx.hδ_a hμ), mem_ball, Prod.dist_eq, Prod.dist_eq]
    refine max_lt (by simpa [Real.dist_eq, fromHeight] using hx_a.trans_le (min_le_right _ _))
      (max_lt ?_ (by simpa [Real.dist_eq, fromHeight] using hz_a.trans_le (min_le_right _ _)))
    rw [Real.dist_eq]; simp only [Prod.snd_zero, Prod.fst_zero, sub_zero]
    change |(-(σ * d_v) ^ 2 / 2) + ε * (M - offset (A.a μ))| < A.r_box
    have hM_abs : |M| ≤ |A.k_loc μ| + ctx.r_win / 2 := by
      have ha := abs_add_le (M - A.k_loc μ) (A.k_loc μ); rw [sub_add_cancel] at ha
      linarith only [ha, hM_diff, ctx.hr_win]
    have ht1 := abs_add_le (-(σ * d_v) ^ 2 / 2) (ε * (M - offset (A.a μ)))
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg (σ * d_v)), abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_mul, abs_of_pos hε_p] at ht1
    have hsq : (σ * d_v) ^ 2 / 2 ≤ ctx.d_out ^ 2 / 2 := by
      rw [mul_pow, show σ ^ 2 = 1 by nlinarith only [sq_abs σ, hσ], one_mul]
      linarith only [pow_le_pow_left₀ hd_pos.le hd_le 2]
    have hMo : |M - offset (A.a μ)| ≤ |A.k_loc μ| + ctx.r_win / 2 + ctx.M_off :=
      (abs_sub M (offset (A.a μ))).trans (add_le_add hM_abs hc.2.2.1)
    have hmul := mul_le_mul hε_le hMo (abs_nonneg _) (by have := ctx.hξ_trap; positivity)
    linarith only [ht1, hsq, hmul, ctx.hd_out_box_M μ hμ, A.hr_box]
  exact ⟨hmem_win, hmem_box, hM_mw⟩

/-- Left outward predecessor step (`I.Gh` direction): preserves `|u - u₀| ≤ r_trap` and
increases `d` by `[k₀ / 4 * ε, 4 * k₀ * ε]`. -/
private lemma TrapCtx.L_trap_pred {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : TrapCtx A I G T)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ_t) {ε d_v u : ℝ}
    (hε_p : 0 < ε) (hd_pos : 0 < d_v) (hd_le : d_v ≤ 3 * ctx.d_out / 4)
    (hξ_le : ε / d_v ^ 2 ≤ ctx.ξ_trap) (hu : |u - A.u0 μ| ≤ ctx.r_trap) :
    ∃ d' u', d' ∈ Ioc d_v ctx.d_out ∧ |u' - A.u0 μ| < ctx.r_trap ∧
      d_v + (A.k_loc μ₀ / 4) * ε ≤ d' ∧ d' ≤ d_v + (4 * A.k_loc μ₀) * ε ∧
      (A.a μ).s.step ε (fromHeight (A.a μ) ε (-d', -d' * u', m_L A G μ d' (ε / d' ^ 2) u')) =
        fromHeight (A.a μ) ε (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u) := by
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hμg := ball_subset_ball ctx.hδ_g hμ
  have hμa := ball_subset_ball ctx.hδ_a hμ
  have hε_le : ε ≤ ctx.d_out ^ 2 * ctx.ξ_trap := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hd_pos)).mp hξ_le
    calc ε ≤ ctx.ξ_trap * d_v ^ 2 := h1
      _ ≤ ctx.ξ_trap * ctx.d_out ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_pos.le (by linarith only [hd_le, ctx.hd_out]) 2) ctx.hξ_trap.le
      _ = ctx.d_out ^ 2 * ctx.ξ_trap := mul_comm _ _
  have hε_t_in : ε ∈ Icc (0 : ℝ) ctx.ε_t := ⟨hε_p.le, hε_le.trans ctx.hd_out_eps⟩
  let y : Three := (Real.log d_v, (ε / d_v ^ 2) / G.ξ_L, u)
  have hE_in : y.2.1 ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (div_pos hε_p (sq_pos_of_pos hd_pos)) G.hξ_L,
     (div_le_one G.hξ_L).mpr (hξ_le.trans (ctx.hξ_trap_L.trans (by linarith only [G.hξ_L])))⟩
  have hE_lt : y.2.1 < 1 :=
    (div_lt_one G.hξ_L).mpr (lt_of_le_of_lt (hξ_le.trans ctx.hξ_trap_L) (by linarith only [G.hξ_L]))
  obtain ⟨z, hz_le, hz_E, hz_eq⟩ := G.L_surj μ hμg y
    (Real.log_le_log hd_pos (by linarith only [hd_le, ctx.hd_out, ctx.hd_out_g, G.hd₀])) hE_in
  have hloc := surj_pred_localize (G_d₀ := G.d₀) (r_u := G.r_u) G.E_L.hd₀ G.E_L.hξ₀ G.E_L.hC_B
    (G.E_L.B_b0 μ (ball_subset_ball G.hδ_L hμg))
    (G.E_L.B_lam_bound μ (ball_subset_ball G.hδ_L hμg))
    (G.E_L.B_E_formula μ (ball_subset_ball G.hδ_L hμg))
    (G.E_L.B_E_nonneg μ (ball_subset_ball G.hδ_L hμg))
    hz_le hz_E hz_eq hE_lt
    (by change Real.exp (Real.log d_v) ≤ ctx.d_out; rw [Real.exp_log hd_pos]; linarith only [hd_le, ctx.hd_out])
    (by change G.E_L.ξ₀ * ((ε / d_v ^ 2) / G.ξ_L) ≤ ctx.ξ_trap; rw [← G.hξ_L_eq]
        have heq : G.ξ_L * ((ε / d_v ^ 2) / G.ξ_L) = ε / d_v ^ 2 := mul_div_cancel₀ _ G.hξ_L.ne'
        rw [heq]; exact hξ_le)
    (by
      have hm := mul_le_mul_of_nonneg_left (le_max_left G.E_L.A_hi G.E_R.A_hi) (mul_nonneg ctx.hd_out.le ctx.hξ_trap.le)
      exact hm.trans ctx.hd_out_log2)
    (by linarith only [ctx.hd_out_g])
    (by have h1 := ctx.hd_out_pred_L.trans (min_le_right _ _); have h2 := ctx.hr_u_win_G; have h3 := G.hr_u; linarith only [h1, h2, h3])
  let d' := Real.exp z.1
  let u' := z.2.2
  have hd'_pos : 0 < d' := Real.exp_pos z.1
  have hd'_ge : d_v ≤ d' := by
    change d_v ≤ Real.exp z.1; rw [← Real.exp_log hd_pos]; exact Real.exp_le_exp.mpr hz_le
  have hξ'_le : ε / d' ^ 2 ≤ ctx.ξ_trap :=
    (div_le_div_of_nonneg_left hε_p.le (sq_pos_of_pos hd_pos) (pow_le_pow_left₀ hd_pos.le hd'_ge 2)).trans hξ_le
  have hu'_2r : |u' - A.u0 μ| ≤ 2 * ctx.r_trap := by
    have ha := abs_add_le (u' - u) (u - A.u0 μ); rw [sub_add_sub_cancel] at ha
    have hdiff : |u' - u| ≤ ctx.r_trap := by
      have hl : 2 * ctx.d_out * G.E_L.C_B * (G.E_L.d₀ + G.E_L.ξ₀) ≤ ctx.r_trap := ctx.hd_out_pred_L.trans (min_le_left _ _)
      have hloc4 := hloc.2.2.2
      -- tighten using direct bound from `surj_pred_localize`:
      have hδ_pos := deltaExt_pos G.E_L.d₀ z.1
      have hu_eq : z.2.2 + deltaExt G.E_L.d₀ z.1 * (G.E_L.B μ z (G.ϑ_L μ z)).2.2 = y.2.2 :=
        congrArg (fun t : Three => t.2.2) hz_eq
      have hB3 : |(G.E_L.B μ z (G.ϑ_L μ z)).2.2| ≤ G.E_L.C_B * (G.E_L.d₀ + G.E_L.ξ₀) :=
        (by simpa [Real.norm_eq_abs] using (norm_snd_le (G.E_L.B μ z (G.ϑ_L μ z)).2).trans (norm_snd_le (G.E_L.B μ z (G.ϑ_L μ z))) :
          |(G.E_L.B μ z (G.ϑ_L μ z)).2.2| ≤ _).trans
          (G.E_L.B_b0 μ (ball_subset_ball G.hδ_L hμg) z (G.ϑ_L μ z))
      have hδ_le : deltaExt G.E_L.d₀ z.1 ≤ 2 * ctx.d_out :=
        (deltaExt_le_exp G.E_L.hd₀ z.1).trans (hloc.1.trans (by
          change 2 * Real.exp (Real.log d_v) ≤ 2 * ctx.d_out; rw [Real.exp_log hd_pos]; linarith only [hd_le, ctx.hd_out]))
      calc |u' - u| = deltaExt G.E_L.d₀ z.1 * |(G.E_L.B μ z (G.ϑ_L μ z)).2.2| := by
            rw [show u' - u = -(deltaExt G.E_L.d₀ z.1 * (G.E_L.B μ z (G.ϑ_L μ z)).2.2) by
              dsimp [u', y] at hu_eq ⊢; linarith only [hu_eq], abs_neg, abs_mul, abs_of_pos hδ_pos]
        _ ≤ (2 * ctx.d_out) * (G.E_L.C_B * (G.E_L.d₀ + G.E_L.ξ₀)) := mul_le_mul hδ_le hB3 (abs_nonneg _) (by linarith only [ctx.hd_out])
        _ = 2 * ctx.d_out * G.E_L.C_B * (G.E_L.d₀ + G.E_L.ξ₀) := by ring
        _ ≤ ctx.r_trap := hl
    linarith only [ha, hdiff, hu]
  have hu'_ru : |u' - A.u0 μ| ≤ G.r_u / 2 := hu'_2r.trans (by linarith only [ctx.hr_trap_u, ctx.hr_u_win_G])
  have hEx := G.L_exact μ hμg z hloc.2.1 hloc.2.2.1 (abs_le.mp hu'_ru |> fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩)
  have hδ_eq : deltaExt G.E_L.d₀ z.1 = d' := deltaExt_eq_exp (hloc.2.1.trans (Real.log_le_log G.hd₀ G.hd₀_L))
  have hz'_eq : z + d' • G.E_L.B μ z (G.ϑ_L μ z) = y := by rw [← hδ_eq]; exact hz_eq
  have hε_z : d' ^ 2 * (G.ξ_L * z.2.1) = ε := by
    have hE' := hEx.2.2.1; rw [hz'_eq] at hE'
    change (ε / d_v ^ 2) / G.ξ_L = d' ^ 2 * (G.ξ_L * z.2.1) / (G.ξ_L * Real.exp (Real.log d_v) ^ 2) at hE'
    rw [Real.exp_log hd_pos] at hE'
    field_simp [G.hξ_L.ne', hd_pos.ne'] at hE'; linarith only [hE']
  have hz_E_eq : z.2.1 = (ε / d' ^ 2) / G.ξ_L := by
    field_simp [G.hξ_L.ne', hd'_pos.ne']; linarith only [hε_z]
  have hz_eq_p : z = (Real.log d', (ε / d' ^ 2) / G.ξ_L, u') := Prod.ext (Real.log_exp z.1).symm (Prod.ext hz_E_eq rfl)
  let w' := (-d', -d' * u', m_L A G μ d' (ε / d' ^ 2) u')
  have hFh_eq : A.Fh μ ε w' = (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u) := by
    have h := hEx.2.2.2.2; rw [hε_z, hz'_eq] at h
    dsimp only [y] at h; rw [Real.exp_log hd_pos] at h
    rw [show w' = (-Real.exp z.1, -Real.exp z.1 * z.2.2, A.m0 μ z.2.2 + G.ϑ_L μ z) by
      dsimp only [w', m_L, d', u']; rw [← hz_eq_p]]
    exact h
  -- First show `d' ≤ 2 * ctx.d_out` (already in `hloc.1`!) and `w' ∈ closedBall (0,0,k₀) r_win`.
  have hd'_2 : d' ≤ 2 * ctx.d_out := hloc.1.trans (by
    change 2 * Real.exp (Real.log d_v) ≤ 2 * ctx.d_out; rw [Real.exp_log hd_pos]; linarith only [hd_le, ctx.hd_out])
  have hw'_win : w' ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_win := by
    have hξ_in : ε / d' ^ 2 ∈ Ioc (0 : ℝ) (if false then G.ξ_R else G.ξ_L) :=
      ⟨div_pos hε_p (sq_pos_of_pos hd'_pos), hξ'_le.trans (ctx.hξ_trap_L.trans (by dsimp; linarith only [G.hξ_L]))⟩
    have hϑ := ctx.vartheta_bound false hμ ⟨hd'_pos, hd'_2.trans (by linarith only [ctx.hd_out_g])⟩ hξ_in (u := u')
    simp only [Bool.false_eq_true, ↓reduceIte] at hϑ
    have hc := ctx.hcoeff μ hμ
    have hm0 : |A.m0 μ u' - A.k_loc μ| ≤ ctx.r_win / 8 := by
      rw [show A.m0 μ u' - A.k_loc μ = -e (A.a μ) * (u' - A.u0 μ) by dsimp [AdaptedLocalData.m0]; ring, abs_mul, abs_neg]
      exact (mul_le_mul hc.2.1 (hu'_2r.trans (by linarith only [ctx.hr_trap_u])) (abs_nonneg _) ctx.hM_e.le).trans ctx.hr_u_win_M
    have hK_le : G.K_sup * d' ≤ ctx.r_win / 4 :=
      (mul_le_mul_of_nonneg_left hd'_2 G.hK_sup.le).trans (by linarith only [ctx.hd_out_mwin_K])
    have hC_le : ctx.C_ϑ_max * (ε / d' ^ 2) * |u' - A.u0 μ| ≤ ctx.r_win / 8 := by
      calc _ ≤ ctx.C_ϑ_max * ctx.ξ_trap * (ctx.r_u_win + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hξ'_le ctx.hC_ϑ.le)
              (by linarith only [hu'_2r, ctx.hr_trap_u]) (abs_nonneg _) (mul_nonneg ctx.hC_ϑ.le ctx.hξ_trap.le)
        _ = ctx.C_ϑ_max * (ctx.r_u_win + 1) * ctx.ξ_trap := by ring
        _ ≤ ctx.r_win / 8 := ctx.hξ_trap_win
    have hM_a : |m_L A G μ d' (ε / d' ^ 2) u' - A.k_loc μ₀| ≤ ctx.r_win := by
      dsimp only [m_L]
      have h1 := abs_add_le (A.m0 μ u' - A.k_loc μ) (G.ϑ_L μ (Real.log d', ε / d' ^ 2 / G.ξ_L, u'))
      have h2 := abs_add_le (A.m0 μ u' + G.ϑ_L μ (Real.log d', ε / d' ^ 2 / G.ξ_L, u') - A.k_loc μ) (A.k_loc μ - A.k_loc μ₀)
      rw [show A.m0 μ u' - A.k_loc μ + G.ϑ_L μ (Real.log d', ε / d' ^ 2 / G.ξ_L, u') =
          A.m0 μ u' + G.ϑ_L μ (Real.log d', ε / d' ^ 2 / G.ξ_L, u') - A.k_loc μ by ring] at h1
      rw [sub_add_sub_cancel] at h2
      linarith only [h1, h2, hm0, hϑ, hK_le, hC_le, ctx.hd_out_mwin_k μ hμ, ctx.hr_win]
    have hx_a : |-d'| ≤ ctx.r_win := by
      rw [abs_neg, abs_of_pos hd'_pos]
      have hm := mul_le_mul_of_nonneg_left (by linarith only [ctx.hM_u, G.hr_u] : (1 : ℝ) ≤ ctx.M_u + G.r_u + 1) ctx.hd_out.le
      linarith only [hd'_2, hm, ctx.hd_out_rwin, ctx.hr_win]
    have hz_a : |-d' * u'| ≤ ctx.r_win := by
      rw [abs_mul, abs_neg, abs_of_pos hd'_pos]
      have hu_bd : |u'| ≤ ctx.M_u + G.r_u + 1 := by
        have ha := abs_add_le (u' - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at ha
        linarith only [ha, hu'_ru, G.hr_u, hc.1]
      have hm := mul_le_mul hd'_2 hu_bd (abs_nonneg u') (by linarith only [ctx.hd_out])
      linarith only [hm, ctx.hd_out_rwin, ctx.hr_win]
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le (by simpa [w', Real.dist_eq] using hx_a)
      (max_le (by simpa [w', Real.dist_eq] using hz_a) (by simpa [w', Real.dist_eq] using hM_a))
  have hp_bd := ctx.hpFwd_bd μ hμ ε ⟨by linarith only [hε_p, ctx.hε_t], hε_t_in.2⟩ w' hw'_win
  have hd'_eq : d' = d_v + ε * A.pFwd μ ε w' := by
    have := congrArg Prod.fst hFh_eq; change -d' + ε * A.pFwd μ ε w' = -d_v at this; linarith only [this]
  have hd'_lo : d_v + (A.k_loc μ₀ / 4) * ε ≤ d' := by nlinarith only [hd'_eq, hp_bd.1, hε_p]
  have hd'_hi : d' ≤ d_v + (4 * A.k_loc μ₀) * ε := by nlinarith only [hd'_eq, hp_bd.2, hε_p]
  have hd'_le_out : d' ≤ ctx.d_out := by linarith only [hd'_hi, mul_le_mul_of_nonneg_left hε_le (by linarith only [hk₀] : 0 ≤ 4 * A.k_loc μ₀), ctx.hd_out_step, hd_le, ctx.hd_out]
  -- Now prove `|u' - A.u0 μ| < r_trap` by contradiction using `ctx.g_minus_pu_sign`!
  have hu'_trap : |u' - A.u0 μ| < ctx.r_trap := by
    by_contra hge; push_neg at hge
    have hϑ_bd := ctx.vartheta_bound false hμ ⟨hd'_pos, hd'_le_out.trans (by linarith only [ctx.hd_out_g, G.hd₀])⟩
      ⟨div_pos hε_p (sq_pos_of_pos hd'_pos), hξ'_le.trans (ctx.hξ_trap_L.trans (by dsimp; linarith only [G.hξ_L]))⟩ (u := u')
    simp only [Bool.false_eq_true, ↓reduceIte] at hϑ_bd
    have hw'_c : ((-1 : ℝ) * d', (-1 : ℝ) * d' * u', A.m0 μ u' + G.ϑ_L μ (Real.log d', ε / d' ^ 2 / G.ξ_L, u')) ∈
        closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_win := by
      have hw1 : w' = ((-1 : ℝ) * d', (-1 : ℝ) * d' * u', A.m0 μ u' + G.ϑ_L μ (Real.log d', ε / d' ^ 2 / G.ξ_L, u')) := by
        dsimp only [w', m_L]; ring_nf
      rw [← hw1]; exact hw'_win
    have hsign := ctx.g_minus_pu_sign (u_m := u') (σ := -1) hμ hε_t_in hd'_pos hd'_2 hξ'_le hu'_2r
      (by rw [sub_self, abs_zero]; have := A.k_pos μ₀ (mem_ball_self A.hδ_a); have := ctx.hM_e; have := G.hr_u; have := ctx.hL_g; have := ctx.hL_p; have := ctx.hM_u; have := ctx.hd_out; have := ctx.hξ_trap; positivity)
      hϑ_bd hw'_c (by norm_num) hge le_rfl
    have hdu_eq : d_v * (u' - u) = ε * (A.gFwd μ ε w' - A.pFwd μ ε w' * u') := by
      have hz := congrArg (fun t : Three => t.2.1) hFh_eq
      change -d' * u' + ε * A.gFwd μ ε w' = -d_v * u at hz
      linear_combination -hz - u' * hd'_eq
    have hw'_eq : ((-1 : ℝ) * d', (-1 : ℝ) * d' * u', A.m0 μ u' + G.ϑ_L μ (Real.log d', ε / d' ^ 2 / G.ξ_L, u')) = w' := by
      dsimp only [w', m_L]; ring_nf
    dsimp only at hsign; rw [hw'_eq] at hsign
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr (show u' ≠ A.u0 μ by
        intro heq; rw [heq, sub_self, abs_zero] at hge; linarith only [hge, ctx.hr_trap])) with hneg | hpos
    · have hm := mul_pos hε_p (hsign.2 hneg)
      have h1 : 0 < u' - u := pos_of_mul_pos_right (by linarith only [hdu_eq, hm]) hd_pos.le
      have hu1 := (abs_le.mp hu).1
      have hlt : u' ≤ -ctx.r_trap + A.u0 μ := by rw [abs_of_neg hneg] at hge; linarith only [hge]
      linarith only [h1, hu1, hlt]
    · have hm := mul_neg_of_pos_of_neg hε_p (hsign.1 hpos)
      have h1 : u' - u < 0 := neg_of_mul_neg_right (by linarith only [hdu_eq, hm]) hd_pos.le
      have hu2 := (abs_le.mp hu).2
      have hgt' : ctx.r_trap + A.u0 μ ≤ u' := by rw [abs_of_pos hpos] at hge; linarith only [hge]
      linarith only [h1, hu2, hgt']
  have hmem' := (ctx.m_in_win false hμ hε_p hd'_pos hd'_le_out hξ'_le (hu'_trap.le.trans (ctx.hr_trap_u.trans (by linarith only [ctx.hr_u_win])))).2.1
  have hstep_eq : (A.a μ).s.step ε (fromHeight (A.a μ) ε w') = fromHeight (A.a μ) ε (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u) := by
    rw [A.step_fromHeight_eq hμa ⟨hε_p, by linarith only [hε_t_in.2, ctx.hε_t_a, A.hε_a]⟩ (by simpa [A.box_eq μ hμa, w', neg_mul] using hmem'), hFh_eq]
  exact ⟨d', u', ⟨by linarith only [hd'_lo, mul_pos (by linarith only [hk₀] : 0 < A.k_loc μ₀ / 4) hε_p], hd'_le_out⟩, hu'_trap, hd'_lo, hd'_hi, hstep_eq⟩

/-- Right outward step (`G.R_surj` + `I.Fh_Gh` direction): preserves `|u - u₀| ≤ r_trap`,
lands on `m_R`, and increases `d` by `[k₀ / 4 * ε, 4 * k₀ * ε]`. -/
private lemma TrapCtx.R_trap_step {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : TrapCtx A I G T)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ_t) {ε d_v u : ℝ}
    (hε_p : 0 < ε) (hd_pos : 0 < d_v) (hd_le : d_v ≤ 3 * ctx.d_out / 4)
    (hξ_le : ε / d_v ^ 2 ≤ ctx.ξ_trap) (hu : |u - A.u0 μ| ≤ ctx.r_trap) :
    let w := (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u)
    let w' := A.Fh μ ε w
    let d' := w'.1
    let u' := w'.2.1 / w'.1
    d' ∈ Ioc d_v ctx.d_out ∧ |u' - A.u0 μ| < ctx.r_trap ∧
    d_v + (A.k_loc μ₀ / 4) * ε ≤ d' ∧ d' ≤ d_v + (4 * A.k_loc μ₀) * ε ∧
    w'.2.2 = m_R A G μ d' (ε / d' ^ 2) u' ∧
    (A.a μ).s.step ε (fromHeight (A.a μ) ε w) = fromHeight (A.a μ) ε (d', d' * u', m_R A G μ d' (ε / d' ^ 2) u') := by
  intro w w' d' u'
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hμg := ball_subset_ball ctx.hδ_g hμ
  have hμa := ball_subset_ball ctx.hδ_a hμ
  have hμI := ball_subset_ball ctx.hδ_I hμ
  have hc := ctx.hcoeff μ hμ
  have hε_le : ε ≤ ctx.d_out ^ 2 * ctx.ξ_trap := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hd_pos)).mp hξ_le
    calc ε ≤ ctx.ξ_trap * d_v ^ 2 := h1
      _ ≤ ctx.ξ_trap * ctx.d_out ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_pos.le (by linarith only [hd_le, ctx.hd_out]) 2) ctx.hξ_trap.le
      _ = ctx.d_out ^ 2 * ctx.ξ_trap := mul_comm _ _
  have hε_t_in : ε ∈ Icc (0 : ℝ) ctx.ε_t := ⟨hε_p.le, hε_le.trans ctx.hd_out_eps⟩
  have hεI : ε ∈ Ioo (-I.ε_inv) I.ε_inv :=
    ⟨by linarith only [hε_p, I.hε_inv], by linarith only [hε_t_in.2, ctx.hε_t_I, I.hε_inv]⟩
  have hw_mem := ctx.m_in_win true hμ hε_p hd_pos (by linarith only [hd_le, ctx.hd_out]) hξ_le
    (hu.trans (ctx.hr_trap_u.trans (by linarith only [ctx.hr_u_win])))
  simp only [↓reduceIte, one_mul] at hw_mem
  have hp_bd := ctx.hpFwd_bd μ hμ ε ⟨by linarith only [hε_p, ctx.hε_t], hε_t_in.2⟩ w (ball_subset_closedBall hw_mem.1)
  have hd'_eq : d' = d_v + ε * A.pFwd μ ε w := rfl
  have hd'_lo : d_v + (A.k_loc μ₀ / 4) * ε ≤ d' := by nlinarith only [hd'_eq, hp_bd.1, hε_p]
  have hd'_hi : d' ≤ d_v + (4 * A.k_loc μ₀) * ε := by nlinarith only [hd'_eq, hp_bd.2, hε_p]
  have hd'_pos : 0 < d' := by linarith only [hd_pos, hd'_lo, mul_pos (by linarith only [hk₀] : 0 < A.k_loc μ₀ / 4) hε_p]
  have hd'_gt : d_v < d' := by linarith only [hd'_lo, mul_pos (by linarith only [hk₀] : 0 < A.k_loc μ₀ / 4) hε_p]
  have hd'_le_out : d' ≤ ctx.d_out := by linarith only [hd'_hi, mul_le_mul_of_nonneg_left hε_le (by linarith only [hk₀] : 0 ≤ 4 * A.k_loc μ₀), ctx.hd_out_step, hd_le, ctx.hd_out]
  have hξ'_le : ε / d' ^ 2 ≤ ctx.ξ_trap :=
    (div_le_div_of_nonneg_left hε_p.le (sq_pos_of_pos hd_pos) (pow_le_pow_left₀ hd_pos.le hd'_gt.le 2)).trans hξ_le
  have hdu_eq : d_v * (u' - u) = ε * (A.gFwd μ ε w - A.pFwd μ ε w * u') := by
    have hz : d' * u' = d_v * u + ε * A.gFwd μ ε w := by
      have h1 : d' * u' = w'.2.1 := mul_div_cancel₀ w'.2.1 hd'_pos.ne'
      have h2 : w'.2.1 = d_v * u + ε * A.gFwd μ ε w := rfl
      linarith only [h1, h2]
    linear_combination hz - u' * hd'_eq
  have hdu_eq' : d' * (u' - u) = ε * (A.gFwd μ ε w - A.pFwd μ ε w * u) := by
    linear_combination hdu_eq + (u' - u) * hd'_eq
  have hdu_bd : |u' - u| ≤ (ctx.M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + ctx.L_g + ctx.L_p + 1) *
      (ctx.M_u + G.r_u + 1) * (2 * ctx.d_out * ctx.ξ_trap) := by
    have hg := ctx.hgFwd_lip μ hμ ε ⟨by linarith only [hε_p, ctx.hε_t], hε_t_in.2⟩ w (ball_subset_closedBall hw_mem.1)
    have hsum_1 : |w.1| + |w.2.1| + |ε| ≤ 2 * (ctx.M_u + G.r_u + 4) * ctx.d_out := by
      have hu_bd : |u| ≤ ctx.M_u + G.r_u + 1 := by
        have ha := abs_add_le (u - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at ha
        linarith only [ha, hu, ctx.hr_trap_u, ctx.hr_u_win_G, G.hr_u, hc.1]
      have h1 : |w.1| = d_v := abs_of_pos hd_pos
      have h2 : |w.2.1| ≤ d_v * (ctx.M_u + G.r_u + 1) := by
        change |d_v * u| ≤ _; rw [abs_mul, abs_of_pos hd_pos]; exact mul_le_mul_of_nonneg_left hu_bd hd_pos.le
      have h3 : |ε| ≤ 2 * d_v := by
        rw [abs_of_nonneg hε_p.le]
        have hε_d2 : ε ≤ d_v ^ 2 * ctx.ξ_trap := by
          have := (div_le_iff₀ (sq_pos_of_pos hd_pos)).mp hξ_le; linarith only [this]
        have hd_2 : d_v ≤ 2 := by linarith only [hd_le, ctx.hd_out, ctx.hd_out_1]
        calc ε ≤ d_v ^ 2 := hε_d2.trans (mul_le_of_le_one_right (sq_nonneg d_v) ctx.hξ_trap_1)
          _ ≤ 2 * d_v := by nlinarith only [hd_2, hd_pos]
      have hfac : |w.1| + |w.2.1| + |ε| ≤ (ctx.M_u + G.r_u + 4) * d_v := by linarith only [h1, h2, h3]
      calc _ ≤ (ctx.M_u + G.r_u + 4) * (2 * ctx.d_out) := hfac.trans (mul_le_mul_of_nonneg_left (by linarith only [hd_le, ctx.hd_out]) (by linarith only [ctx.hM_u, G.hr_u]))
        _ = 2 * (ctx.M_u + G.r_u + 4) * ctx.d_out := by ring
    have hsum_le1 : |w.1| + |w.2.1| + |ε| ≤ 1 := hsum_1.trans ctx.hd_out_sum1
    have hgp_bd : |A.gFwd μ ε w - A.pFwd μ ε w * u| ≤
        (ctx.M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + ctx.L_g + ctx.L_p + 1) * (ctx.M_u + G.r_u + 1) := by
      have hv_eq : |v (A.a μ)| ≤ 2 * A.k_loc μ₀ * ctx.M_u := by
        have hk_pos_μ : 0 < A.k_loc μ := by linarith only [hc.2.2.2.1, hk₀]
        rw [← A.u0_mul_k hμa, abs_mul, abs_of_pos hk_pos_μ]
        exact (mul_le_mul hc.1 hc.2.2.2.2 hk_pos_μ.le ctx.hM_u.le).trans_eq (mul_comm _ _)
      have hu_bd : |u| ≤ ctx.M_u + G.r_u + 1 := by
        have ha := abs_add_le (u - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at ha
        linarith only [ha, hu, ctx.hr_trap_u, ctx.hr_u_win_G, G.hr_u, hc.1]
      have ht := abs_sub (A.gFwd μ ε w) (A.pFwd μ ε w * u)
      have hgv := abs_add_le (A.gFwd μ ε w - v (A.a μ)) (v (A.a μ)); rw [sub_add_cancel] at hgv
      have hg1 : |A.gFwd μ ε w - v (A.a μ)| ≤ ctx.L_g :=
        hg.trans (mul_le_of_le_one_right ctx.hL_g.le hsum_le1)
      have hp1 : |A.pFwd μ ε w * u| ≤ 4 * A.k_loc μ₀ * (ctx.M_u + G.r_u + 1) := by
        rw [abs_mul, abs_of_pos (by linarith only [hp_bd.1, hk₀])]
        exact mul_le_mul hp_bd.2 hu_bd (abs_nonneg u) (by linarith only [hk₀])
      have hS_pos : 0 ≤ ctx.M_u + G.r_u + 1 := by linarith only [ctx.hM_u, G.hr_u]
      have hM1 : 1 ≤ ctx.M_u + G.r_u + 1 := by linarith only [ctx.hM_u, G.hr_u]
      have hLg_r : ctx.L_g ≤ ctx.L_g * (ctx.M_u + G.r_u + 1) := le_mul_of_one_le_right ctx.hL_g.le hM1
      have h2k : 2 * A.k_loc μ₀ * ctx.M_u ≤ 2 * A.k_loc μ₀ * (ctx.M_u + G.r_u + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [G.hr_u]) (by linarith only [hk₀])
      have hnonneg : 0 ≤ (ctx.M_e * (G.r_u + 1) + ctx.L_p + 1) * (ctx.M_u + G.r_u + 1) :=
        mul_nonneg (by have := ctx.hM_e; have := G.hr_u; have := ctx.hL_p; positivity) hS_pos
      calc |A.gFwd μ ε w - A.pFwd μ ε w * u|
          ≤ |A.gFwd μ ε w| + |A.pFwd μ ε w * u| := ht
        _ ≤ |A.gFwd μ ε w - v (A.a μ)| + |v (A.a μ)| + |A.pFwd μ ε w * u| := by linarith only [hgv]
        _ ≤ ctx.L_g + 2 * A.k_loc μ₀ * ctx.M_u + 4 * A.k_loc μ₀ * (ctx.M_u + G.r_u + 1) := by
              linarith only [hg1, hv_eq, hp1]
        _ ≤ ctx.L_g * (ctx.M_u + G.r_u + 1) + 2 * A.k_loc μ₀ * (ctx.M_u + G.r_u + 1) +
              4 * A.k_loc μ₀ * (ctx.M_u + G.r_u + 1) := by linarith only [hLg_r, h2k]
        _ = (6 * A.k_loc μ₀ + ctx.L_g) * (ctx.M_u + G.r_u + 1) := by ring
        _ ≤ (ctx.M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + ctx.L_g + ctx.L_p + 1) * (ctx.M_u + G.r_u + 1) := by
              linarith only [hnonneg]
    have hε_d : ε / d' ≤ 2 * ctx.d_out * ctx.ξ_trap := by
      have h1 : ε / d' ≤ ε / d_v := div_le_div_of_nonneg_left hε_p.le hd_pos hd'_gt.le
      have h2 : ε / d_v ≤ d_v * ctx.ξ_trap :=
        (div_le_iff₀ hd_pos).mpr (by linarith only [(div_le_iff₀ (sq_pos_of_pos hd_pos)).mp hξ_le])
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (by linarith only [hd_le, ctx.hd_out]) ctx.hξ_trap.le))
    have hmul : |u' - u| = (ε / d') * |A.gFwd μ ε w - A.pFwd μ ε w * u| := by
      have h1 : u' - u = (ε / d') * (A.gFwd μ ε w - A.pFwd μ ε w * u) := by
        field_simp [hd'_pos.ne']; linarith only [hdu_eq']
      rw [h1, abs_mul, abs_of_pos (div_pos hε_p hd'_pos)]
    rw [hmul]
    exact (mul_le_mul hε_d hgp_bd (abs_nonneg _) (by have := ctx.hd_out; have := ctx.hξ_trap; positivity)).trans_eq (mul_comm _ _)
  have hu'_trap : |u' - A.u0 μ| < ctx.r_trap := by
    by_contra hge; push_neg at hge
    have hu'_2r : |u' - A.u0 μ| ≤ 2 * ctx.r_trap := by
      have ha := abs_add_le (u' - u) (u - A.u0 μ); rw [sub_add_sub_cancel] at ha
      linarith only [ha, hdu_bd, ctx.hd_out_du, hu]
    have hϑ_bd := ctx.vartheta_bound true hμ ⟨hd_pos, by linarith only [hd_le, ctx.hd_out, ctx.hd_out_g, G.hd₀]⟩
      ⟨div_pos hε_p (sq_pos_of_pos hd_pos), hξ_le.trans (ctx.hξ_trap_R.trans (by dsimp; linarith only [G.hξ_R]))⟩ (u := u)
    simp only [↓reduceIte] at hϑ_bd
    have hw_c : ((1 : ℝ) * d_v, (1 : ℝ) * d_v * u, A.m0 μ u + G.ϑ_R μ (Real.log d_v, ε / d_v ^ 2 / G.ξ_R, u)) ∈
        closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_win := by
      simpa only [one_mul, m_R] using ball_subset_closedBall hw_mem.1
    have hsign := ctx.g_minus_pu_sign (u_m := u) (σ := 1) hμ hε_t_in hd_pos (by linarith only [hd_le, ctx.hd_out])
      hξ_le hu'_2r hdu_bd hϑ_bd hw_c (by norm_num) hge (hu.trans hge)
    have hw_eq : ((1 : ℝ) * d_v, (1 : ℝ) * d_v * u, A.m0 μ u + G.ϑ_R μ (Real.log d_v, ε / d_v ^ 2 / G.ξ_R, u)) = w := by
      dsimp only [w, m_R]; ring_nf
    dsimp only at hsign; rw [hw_eq] at hsign
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr (show u' ≠ A.u0 μ by
        intro heq; rw [heq, sub_self, abs_zero] at hge; linarith only [hge, ctx.hr_trap])) with hneg | hpos
    · have hm := mul_pos hε_p (hsign.2 hneg)
      have h1 : 0 < u' - u := pos_of_mul_pos_right (by linarith only [hdu_eq, hm]) hd_pos.le
      have hu1 := (abs_le.mp hu).1
      have hlt : u' ≤ -ctx.r_trap + A.u0 μ := by rw [abs_of_neg hneg] at hge; linarith only [hge]
      linarith only [h1, hu1, hlt]
    · have hm := mul_neg_of_pos_of_neg hε_p (hsign.1 hpos)
      have h1 : u' - u < 0 := neg_of_mul_neg_right (by linarith only [hdu_eq, hm]) hd_pos.le
      have hu2 := (abs_le.mp hu).2
      have hgt' : ctx.r_trap + A.u0 μ ≤ u' := by rw [abs_of_pos hpos] at hge; linarith only [hge]
      linarith only [h1, hu2, hgt']
  have hM_eq : w'.2.2 = m_R A G μ d' (ε / d' ^ 2) u' := by
    let y : Three := (Real.log d_v, (ε / d_v ^ 2) / G.ξ_R, u)
    have hE_in : y.2.1 ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos (div_pos hε_p (sq_pos_of_pos hd_pos)) G.hξ_R,
       (div_le_one G.hξ_R).mpr (hξ_le.trans (ctx.hξ_trap_R.trans (by linarith only [G.hξ_R])))⟩
    have hE_lt : y.2.1 < 1 :=
      (div_lt_one G.hξ_R).mpr (lt_of_le_of_lt (hξ_le.trans ctx.hξ_trap_R) (by linarith only [G.hξ_R]))
    obtain ⟨z₀, hz0_le, hz0_E, hz0_eq⟩ := G.R_surj μ hμg y
      (Real.log_le_log hd_pos (by linarith only [hd_le, ctx.hd_out, ctx.hd_out_g, G.hd₀])) hE_in
    have hl0 := surj_pred_localize (G_d₀ := G.d₀) (r_u := G.r_u) G.E_R.hd₀ G.E_R.hξ₀ G.E_R.hC_B
      (G.E_R.B_b0 μ (ball_subset_ball G.hδ_R hμg))
      (G.E_R.B_lam_bound μ (ball_subset_ball G.hδ_R hμg))
      (G.E_R.B_E_formula μ (ball_subset_ball G.hδ_R hμg))
      (G.E_R.B_E_nonneg μ (ball_subset_ball G.hδ_R hμg))
      hz0_le hz0_E hz0_eq hE_lt
      (by change Real.exp (Real.log d_v) ≤ ctx.d_out; rw [Real.exp_log hd_pos]; linarith only [hd_le, ctx.hd_out])
      (by change G.E_R.ξ₀ * ((ε / d_v ^ 2) / G.ξ_R) ≤ ctx.ξ_trap; rw [← G.hξ_R_eq]
          have heq : G.ξ_R * ((ε / d_v ^ 2) / G.ξ_R) = ε / d_v ^ 2 := mul_div_cancel₀ _ G.hξ_R.ne'
          rw [heq]; exact hξ_le)
      (by
        have hm := mul_le_mul_of_nonneg_left (le_max_right G.E_L.A_hi G.E_R.A_hi) (mul_nonneg ctx.hd_out.le ctx.hξ_trap.le)
        exact hm.trans ctx.hd_out_log2)
      (by linarith only [ctx.hd_out_g])
      (by have h1 := ctx.hd_out_pred_R.trans (min_le_right _ _); have h2 := ctx.hr_u_win_G; have h3 := G.hr_u; linarith only [h1, h2, h3])
    have hu0_ru : |z₀.2.2 - A.u0 μ| ≤ G.r_u / 2 := by
      have ha := abs_add_le (z₀.2.2 - u) (u - A.u0 μ); rw [sub_add_sub_cancel] at ha
      linarith only [ha, hl0.2.2.2, ctx.hr_u_win_G, hu, ctx.hr_trap_u]
    have hEx0 := G.R_exact μ hμg z₀ hl0.2.1 hl0.2.2.1 (abs_le.mp hu0_ru |> fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩)
    have hδ0 : deltaExt G.E_R.d₀ z₀.1 = Real.exp z₀.1 := deltaExt_eq_exp (hl0.2.1.trans (Real.log_le_log G.hd₀ G.hd₀_R))
    have hz0'_eq : z₀ + Real.exp z₀.1 • G.E_R.B μ z₀ (G.ϑ_R μ z₀) = y := by rw [← hδ0]; exact hz0_eq
    have hε0 : Real.exp z₀.1 ^ 2 * (G.ξ_R * z₀.2.1) = ε := by
      have hE' := hEx0.2.2.1; rw [hz0'_eq] at hE'
      change (ε / d_v ^ 2) / G.ξ_R = Real.exp z₀.1 ^ 2 * (G.ξ_R * z₀.2.1) / (G.ξ_R * Real.exp (Real.log d_v) ^ 2) at hE'
      rw [Real.exp_log hd_pos] at hE'
      field_simp [G.hξ_R.ne', hd_pos.ne'] at hE'; linarith only [hE']
    let w_z := (Real.exp z₀.1, Real.exp z₀.1 * z₀.2.2, A.m0 μ z₀.2.2 + G.ϑ_R μ z₀)
    have hGh_eq : I.Gh μ ε w_z = w := by
      have h := hEx0.2.2.2.2; rw [hε0, hz0'_eq] at h
      dsimp only [y] at h; rw [Real.exp_log hd_pos] at h; exact h
    have hFh_wz : A.Fh μ ε w = w_z := by
      rw [← hGh_eq]; exact (I.Fh_Gh μ hμI ε hεI w_z hEx0.2.2.2.1).2
    have hd_z : Real.exp z₀.1 = d' := (congrArg Prod.fst hFh_wz).symm
    have hu_z : z₀.2.2 = u' := by
      have hz := congrArg (fun t : Three => t.2.1) hFh_wz
      change w'.2.1 = Real.exp z₀.1 * z₀.2.2 at hz
      rw [hd_z] at hz
      have h1 : d' * u' = w'.2.1 := mul_div_cancel₀ w'.2.1 hd'_pos.ne'
      exact mul_left_cancel₀ hd'_pos.ne' (by linarith only [hz, h1])
    have hE_z : z₀.2.1 = (ε / d' ^ 2) / G.ξ_R := by
      rw [hd_z] at hε0; field_simp [G.hξ_R.ne', hd'_pos.ne']; linarith only [hε0]
    have hz0_p : z₀ = (Real.log d', (ε / d' ^ 2) / G.ξ_R, u') :=
      Prod.ext (by rw [← hd_z, Real.log_exp]) (Prod.ext hE_z hu_z)
    have hM := congrArg (fun t : Three => t.2.2) hFh_wz
    change w'.2.2 = A.m0 μ z₀.2.2 + G.ϑ_R μ z₀ at hM
    rw [hz0_p] at hM; exact hM
  have hstep_eq : (A.a μ).s.step ε (fromHeight (A.a μ) ε w) = fromHeight (A.a μ) ε (d', d' * u', m_R A G μ d' (ε / d' ^ 2) u') := by
    rw [A.step_fromHeight_eq hμa ⟨hε_p, by linarith only [hε_t_in.2, ctx.hε_t_a, A.hε_a]⟩ (by simpa [A.box_eq μ hμa] using hw_mem.2.1)]
    congr 1; exact Prod.ext rfl (Prod.ext (mul_div_cancel₀ w'.2.1 hd'_pos.ne').symm hM_eq)
  exact ⟨⟨hd'_gt, hd'_le_out⟩, hu'_trap, hd'_lo, hd'_hi, hM_eq, hstep_eq⟩

private theorem exists_trapCtx (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (T : TrialData A I)
    (hstep_inj : ∀ μ ∈ ball μ₀ A.δ_a, ∀ ε ∈ Ico 0 A.ε_a, InjOn ((A.a μ).s.step ε) (A.a μ).s.box) :
    Nonempty (TrapCtx A I G T) := by
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hgap₀ : 0 < A.k_loc μ₀ - A.l_loc μ₀ := sub_pos.mpr (A.l_lt_k μ₀ (mem_ball_self A.hδ_a))
  have hmem0 : (μ₀, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)) ∈ A.heightDom := by
    refine ⟨mem_ball_self A.hδ_a, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, ?_⟩
    rw [show fromHeight (A.a μ₀) 0 (0, 0, A.k_loc μ₀) = 0 by simp [fromHeight]]
    exact mem_ball_self A.hr_box
  obtain ⟨s_hd, hs_hd, hhd_sub⟩ := Metric.eventually_nhds_iff.mp (A.isOpen_heightDom.mem_nhds hmem0)
  have hδ0 : 0 < min (min (min G.δ_g T.δ_tr) (min I.δ_inv A.δ_a)) (s_hd / 4) :=
    lt_min (lt_min (lt_min G.hδ_g T.hδ_tr) (lt_min I.hδ_inv A.hδ_a)) (by positivity)
  let r_win := min (min (I.r_h / 2) (s_hd / 4)) (min (A.r_box / 4) (A.k_loc μ₀ / 4))
  have hr_win : 0 < r_win := lt_min (lt_min (half_pos I.hr_h) (by positivity)) (lt_min (by linarith only [A.hr_box]) (by linarith only [hk₀]))
  let ε_t := min (min (I.ε_inv / 2) (A.ε_a / 2)) (s_hd / 4)
  have hε_t : 0 < ε_t := lt_min (lt_min (half_pos I.hε_inv) (half_pos A.hε_a)) (by positivity)
  -- Continuity of `k_loc`, `l_loc`, `u0`, `e`, `offset` at `μ₀`.
  have hcont_all : ∀ᶠ μ in 𝓝 μ₀,
      |A.k_loc μ - A.k_loc μ₀| ≤ min (r_win / 8) (A.k_loc μ₀ / 2) ∧
      (A.k_loc μ₀ - A.l_loc μ₀) / 2 ≤ A.k_loc μ - A.l_loc μ := by
    have hk_c := A.k_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self A.hδ_a))
    have hkl_c := (A.k_cont.sub A.l_cont).continuousAt (isOpen_ball.mem_nhds (mem_ball_self A.hδ_a))
    have h1 : ∀ᶠ μ in 𝓝 μ₀, |A.k_loc μ - A.k_loc μ₀| < min (r_win / 8) (A.k_loc μ₀ / 2) := by
      have hm := Metric.continuousAt_iff.mp hk_c (min (r_win / 8) (A.k_loc μ₀ / 2)) (lt_min (by positivity) (half_pos hk₀))
      obtain ⟨δ', hδ', hbd⟩ := hm
      exact Filter.eventually_of_mem (Metric.ball_mem_nhds μ₀ hδ') fun μ hμ => by simpa [Real.dist_eq] using hbd hμ
    have h2 : ∀ᶠ μ in 𝓝 μ₀, |(A.k_loc μ - A.l_loc μ) - (A.k_loc μ₀ - A.l_loc μ₀)| < (A.k_loc μ₀ - A.l_loc μ₀) / 2 := by
      have hm := Metric.continuousAt_iff.mp hkl_c ((A.k_loc μ₀ - A.l_loc μ₀) / 2) (half_pos hgap₀)
      obtain ⟨δ', hδ', hbd⟩ := hm
      exact Filter.eventually_of_mem (Metric.ball_mem_nhds μ₀ hδ') fun μ hμ => by
        have := hbd hμ; rw [Real.dist_eq] at this; exact this
    filter_upwards [h1, h2] with μ hμ1 hμ2
    exact ⟨hμ1.le, by linarith only [(abs_lt.mp hμ2).1]⟩
  obtain ⟨δ_c, hδ_c, hδ_c_bd⟩ := Metric.eventually_nhds_iff.mp hcont_all
  -- Continuity of `pFwd` and `pInv` around `(μ₀, 0, (0, 0, k₀))`.
  have hU_I_o : IsOpen (ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h)) :=
    isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
  have hp_c : ContinuousAt (fun q : Λ × ℝ × Three => A.pFwd q.1 q.2.1 q.2.2) (μ₀, 0, (0, 0, A.k_loc μ₀)) :=
    A.pFwd_cd.continuousOn.continuousAt (A.isOpen_heightDom.mem_nhds hmem0)
  have hpI_c : ContinuousAt (fun q : Λ × ℝ × Three => I.pInv q.1 q.2.1 q.2.2) (μ₀, 0, (0, 0, A.k_loc μ₀)) :=
    I.pInv_cd.continuousOn.continuousAt (hU_I_o.mem_nhds ⟨mem_ball_self I.hδ_inv, ⟨neg_lt_zero.mpr I.hε_inv, I.hε_inv⟩, mem_ball_self I.hr_h⟩)
  obtain ⟨s_p, hs_p, hs_p_bd⟩ := Metric.continuousAt_iff.mp hp_c (A.k_loc μ₀ / 16) (by positivity)
  obtain ⟨s_pI, hs_pI, hs_pI_bd⟩ := Metric.continuousAt_iff.mp hpI_c (A.k_loc μ₀ / 16) (by positivity)
  -- Shrink `r_win`, `ε_t`, `δ_t` so `pFwd, pInv ∈ [k₀/4, 4*k₀]` on the closed box.
  let r_win' := min r_win (min (s_p / 2) (s_pI / 2))
  let ε_t' := min ε_t (min (s_p / 2) (s_pI / 2))
  have hr_win' : 0 < r_win' := lt_min hr_win (lt_min (half_pos hs_p) (half_pos hs_pI))
  have hε_t' : 0 < ε_t' := lt_min hε_t (lt_min (half_pos hs_p) (half_pos hs_pI))
  let δ_t := min (min (min (min G.δ_g T.δ_tr) (min I.δ_inv A.δ_a)) (s_hd / 4) / 2)
    (min (δ_c / 2) (min (s_p / 2) (s_pI / 2)))
  have hδ_t : 0 < δ_t :=
    lt_min (half_pos hδ0) (lt_min (half_pos hδ_c) (lt_min (half_pos hs_p) (half_pos hs_pI)))
  have hδ_t_le_d : δ_t ≤ min (min (min G.δ_g T.δ_tr) (min I.δ_inv A.δ_a)) (s_hd / 4) / 2 := min_le_left _ _
  have hδ_g : δ_t ≤ G.δ_g := hδ_t_le_d.trans (by
    have h1 : min (min (min G.δ_g T.δ_tr) (min I.δ_inv A.δ_a)) (s_hd / 4) ≤ G.δ_g :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith only [h1, hδ0])
  have hδ_tr : δ_t ≤ T.δ_tr := hδ_t_le_d.trans (by
    have h1 : min (min (min G.δ_g T.δ_tr) (min I.δ_inv A.δ_a)) (s_hd / 4) ≤ T.δ_tr :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith only [h1, hδ0])
  have hδ_I : δ_t ≤ I.δ_inv := hδ_t_le_d.trans (by
    have h1 : min (min (min G.δ_g T.δ_tr) (min I.δ_inv A.δ_a)) (s_hd / 4) ≤ I.δ_inv :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith only [h1, hδ0])
  have hδ_a : δ_t ≤ A.δ_a := hδ_t_le_d.trans (by
    have h1 : min (min (min G.δ_g T.δ_tr) (min I.δ_inv A.δ_a)) (s_hd / 4) ≤ A.δ_a :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith only [h1, hδ0])
  have hδ_lt_a : δ_t < A.δ_a := by
    have h1 : min (min (min G.δ_g T.δ_tr) (min I.δ_inv A.δ_a)) (s_hd / 4) ≤ A.δ_a :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith only [hδ_t_le_d, h1, hδ0]
  have hK_hd : closedBall μ₀ δ_t ×ˢ (Icc (-ε_t') ε_t' ×ˢ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win') ⊆ A.heightDom := by
    rintro ⟨μ, ε, w⟩ ⟨hμ, hε, hw⟩
    apply hhd_sub; rw [Prod.dist_eq, Prod.dist_eq]
    have h1 : dist μ μ₀ < s_hd := (mem_closedBall.mp hμ).trans_lt (by
      have := (min_le_right _ _ : min (min (min G.δ_g T.δ_tr) (min I.δ_inv A.δ_a)) (s_hd / 4) ≤ s_hd / 4)
      linarith only [hδ_t_le_d, this, hs_hd])
    have h2 : dist ε 0 < s_hd := by
      have : |ε| ≤ ε_t' := abs_le.mpr hε
      have hle : ε_t' ≤ s_hd / 4 := (min_le_left _ _).trans (min_le_right _ _)
      rw [Real.dist_eq, sub_zero]; linarith only [this, hle, hs_hd]
    have h3 : dist w ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) < s_hd :=
      (mem_closedBall.mp hw).trans_lt (((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (by linarith only [hs_hd]))
    exact max_lt h1 (max_lt h2 h3)
  have hc_K : IsCompact (closedBall μ₀ δ_t) := isCompact_closedBall μ₀ δ_t
  obtain ⟨Mu_r, hMu_r⟩ := hc_K.exists_bound_of_continuousOn (A.u0_cont.mono (closedBall_subset_ball hδ_lt_a))
  obtain ⟨Me_r, hMe_r⟩ := hc_K.exists_bound_of_continuousOn (A.e_cont.mono (closedBall_subset_ball hδ_lt_a))
  obtain ⟨Moff_r, hMoff_r⟩ := hc_K.exists_bound_of_continuousOn (A.off_cont.mono (closedBall_subset_ball hδ_lt_a))
  let M_u := max Mu_r 1; let M_e := max Me_r 1; let M_off := max Moff_r 1
  have hM_u : 0 < M_u := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_e : 0 < M_e := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_off : 0 < M_off := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Re-ensure `|k - k₀| ≤ r_win' / 8` by taking a smaller `δ_t'`.
  have hk_c := A.k_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self A.hδ_a))
  obtain ⟨δ_k, hδ_k, hδ_k_bd⟩ := Metric.continuousAt_iff.mp hk_c (r_win' / 8) (by positivity)
  let δ_t' := min δ_t (δ_k / 2)
  have hδ_t' : 0 < δ_t' := lt_min hδ_t (half_pos hδ_k)
  have hK_hd' : closedBall μ₀ δ_t' ×ˢ (Icc (-ε_t') ε_t' ×ˢ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win') ⊆ A.heightDom :=
    fun q hq => hK_hd ⟨closedBall_subset_closedBall (min_le_left _ _) hq.1, hq.2⟩
  -- Derivative bounds `L_p`, `L_g` on the compact box for `pFwd - M` and `gFwd - v`.
  let K_box := closedBall μ₀ δ_t' ×ˢ (Icc (-ε_t') ε_t' ×ˢ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win')
  have hK_cpct : IsCompact K_box :=
    (isCompact_closedBall μ₀ δ_t').prod (isCompact_Icc.prod (isCompact_closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win'))
  obtain ⟨L_p_raw, hb_p_raw⟩ := hK_cpct.exists_bound_of_continuousOn
    ((A.pFwd_cd.fderiv_of_isOpen A.isOpen_heightDom (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 6)).continuousOn.mono hK_hd')
  obtain ⟨L_g_raw, hb_g_raw⟩ := hK_cpct.exists_bound_of_continuousOn
    ((A.gFwd_cd.fderiv_of_isOpen A.isOpen_heightDom (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 6)).continuousOn.mono hK_hd')
  let L_p := max L_p_raw 1
  let L_g := max L_g_raw 1
  have hL_p : 0 < L_p := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL_g : 0 < L_g := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb_p : ∀ μ ∈ closedBall μ₀ δ_t', ∀ ε ∈ Icc (-ε_t') ε_t',
      ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win',
        ‖fderiv ℝ (fun q : Λ × ℝ × Three => A.pFwd q.1 q.2.1 q.2.2) (μ, ε, w)‖ ≤ L_p :=
    fun μ hμ ε hε w hw => (hb_p_raw (μ, ε, w) ⟨hμ, hε, hw⟩).trans (le_max_left _ _)
  have hb_g : ∀ μ ∈ closedBall μ₀ δ_t', ∀ ε ∈ Icc (-ε_t') ε_t',
      ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win',
        ‖fderiv ℝ (fun q : Λ × ℝ × Three => A.gFwd q.1 q.2.1 q.2.2) (μ, ε, w)‖ ≤ L_g :=
    fun μ hμ ε hε w hw => (hb_g_raw (μ, ε, w) ⟨hμ, hε, hw⟩).trans (le_max_left _ _)
  let C_ϑ_max := max (max G.E_L.C_ϑ G.E_R.C_ϑ) 1
  have hC_ϑ : 0 < C_ϑ_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r_u_win := min (G.r_u / 2) (r_win' / (8 * (M_e + 1)))
  have hr_u_win : 0 < r_u_win := lt_min (half_pos G.hr_u) (div_pos hr_win' (by positivity))
  let r_trap := min (r_u_win / 2) ((A.k_loc μ₀ - A.l_loc μ₀) / (16 * (M_e + 1)))
  have hr_trap : 0 < r_trap := lt_min (half_pos hr_u_win) (div_pos hgap₀ (by positivity))
  let ξ_trap := min (min (G.ξ_L / 4) (G.ξ_R / 4))
    (min 1 (min (r_win' / (8 * (C_ϑ_max * (r_u_win + 1))))
      ((A.k_loc μ₀ - A.l_loc μ₀) / (16 * (C_ϑ_max * (M_u + G.r_u + 1))))))
  have hξ_trap : 0 < ξ_trap :=
    lt_min (lt_min (by linarith only [G.hξ_L]) (by linarith only [G.hξ_R]))
      (lt_min one_pos (lt_min (div_pos hr_win' (by have := G.hr_u; positivity)) (div_pos hgap₀ (by have := G.hr_u; positivity))))
  -- Denominators for `d_out`.
  let S_mu := M_u + G.r_u + 1
  let S_4 := 2 * (M_u + G.r_u + 4)
  let A_max := max (max G.E_L.A_hi G.E_R.A_hi) 1
  let B_max := max (max (G.E_L.C_B * (G.E_L.d₀ + G.E_L.ξ₀)) (G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀))) 1
  let K_err := (L_g + L_p * S_mu + G.K_sup * S_mu) * S_4 +
    M_e * S_mu * (M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + L_g + L_p + 1) * S_mu * (2 * ξ_trap) + 1
  let K_du := (M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + L_g + L_p + 1) * S_mu * (2 * ξ_trap) + 1
  let K_boxM := (2 * A.k_loc μ₀ + r_win' / 2 + M_off) + 1
  have hS_mu : 0 < S_mu := by have := G.hr_u; positivity
  have hS_4 : 0 < S_4 := by have := G.hr_u; positivity
  have hA_max : 0 < A_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB_max : 0 < B_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_err : 0 < K_err := by have := G.hK_sup; have := G.hr_u; positivity
  have hK_du : 0 < K_du := by have := G.hr_u; positivity
  have hK_boxM : 0 < K_boxM := by positivity
  let d_out := min
    (min (min (G.d₀ / 2) 1) (min (1 / S_4) (r_win' / (4 * S_mu))))
    (min (min (A.r_box / (4 * (S_mu + 1))) (Real.log 2 / (ξ_trap * A_max)))
      (min (min (min r_trap (r_u_win / 2) / (2 * B_max)) ((A.k_loc μ₀ - A.l_loc μ₀) * r_trap / (8 * K_err)))
        (min (min (r_trap / K_du) (r_win' / (8 * (G.K_sup + 1))))
          (min (A.r_box / (4 * K_boxM)) (min (Real.sqrt (ε_t' / ξ_trap)) (1 / (32 * A.k_loc μ₀ * ξ_trap + 1)))))))
  have hd_out : 0 < d_out :=
    lt_min (lt_min (lt_min (half_pos G.hd₀) one_pos) (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min (by have := A.hr_box; positivity) (div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (by positivity)))
        (lt_min (lt_min (div_pos (lt_min hr_trap (half_pos hr_u_win)) (by positivity)) (by positivity))
          (lt_min (lt_min (by positivity) (div_pos hr_win' (by have := G.hK_sup; positivity)))
            (lt_min (by have := A.hr_box; positivity) (lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity))))))
  have hd_out_1 : d_out ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hd_out_sum1 : S_4 * d_out ≤ 1 := by
    have h1 : d_out ≤ 1 / S_4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ hS_4).mp h1; linarith only [h2]
  have hd_out_rwin : d_out * S_mu ≤ r_win' / 4 := by
    have h1 : d_out ≤ r_win' / (4 * S_mu) := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * S_mu)).mp h1; linarith only [h2]
  have hd_out_box : d_out * S_mu + d_out ^ 2 ≤ A.r_box / 4 := by
    have h1 : d_out ≤ A.r_box / (4 * (S_mu + 1)) := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * (S_mu + 1))).mp h1
    have hsq : d_out ^ 2 ≤ d_out := by nlinarith only [hd_out, hd_out_1]
    linarith only [h2, hsq]
  have hd_out_log2 : d_out * ξ_trap * max G.E_L.A_hi G.E_R.A_hi ≤ Real.log 2 := by
    have h1 : d_out ≤ Real.log 2 / (ξ_trap * A_max) := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < ξ_trap * A_max)).mp h1
    have h3 : max G.E_L.A_hi G.E_R.A_hi ≤ A_max := le_max_left _ _
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hd_out.le hξ_trap.le)
    linarith only [h2, h4]
  have hd_out_pred_L : 2 * d_out * G.E_L.C_B * (G.E_L.d₀ + G.E_L.ξ₀) ≤ min r_trap (r_u_win / 2) := by
    have h1 : d_out ≤ min r_trap (r_u_win / 2) / (2 * B_max) :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * B_max)).mp h1
    have h3 : G.E_L.C_B * (G.E_L.d₀ + G.E_L.ξ₀) ≤ B_max := (le_max_left _ _).trans (le_max_left _ _)
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith only [hd_out] : 0 ≤ 2 * d_out)
    linarith only [h2, h4]
  have hd_out_pred_R : 2 * d_out * G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀) ≤ min r_trap (r_u_win / 2) := by
    have h1 : d_out ≤ min r_trap (r_u_win / 2) / (2 * B_max) :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * B_max)).mp h1
    have h3 : G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀) ≤ B_max := (le_max_right _ _).trans (le_max_left _ _)
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith only [hd_out] : 0 ≤ 2 * d_out)
    linarith only [h2, h4]
  have hd_out_err : (L_g + L_p * S_mu + G.K_sup * S_mu) * (S_4 * d_out) +
      M_e * S_mu * (M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + L_g + L_p + 1) * S_mu * (2 * d_out * ξ_trap) ≤
      (A.k_loc μ₀ - A.l_loc μ₀) * r_trap / 8 := by
    have h1 : d_out ≤ (A.k_loc μ₀ - A.l_loc μ₀) * r_trap / (8 * K_err) :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 8 * K_err)).mp h1
    have heq : (L_g + L_p * S_mu + G.K_sup * S_mu) * (S_4 * d_out) +
        M_e * S_mu * (M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + L_g + L_p + 1) * S_mu * (2 * d_out * ξ_trap) =
        ((L_g + L_p * S_mu + G.K_sup * S_mu) * S_4 +
          M_e * S_mu * (M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + L_g + L_p + 1) * S_mu * (2 * ξ_trap)) * d_out := by ring
    rw [heq]; have hle : ((L_g + L_p * S_mu + G.K_sup * S_mu) * S_4 +
          M_e * S_mu * (M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + L_g + L_p + 1) * S_mu * (2 * ξ_trap)) * d_out ≤ K_err * d_out :=
      mul_le_mul_of_nonneg_right (by dsimp [K_err]; linarith) hd_out.le
    linarith only [hle, h2]
  have hd_out_du : (M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + L_g + L_p + 1) * S_mu * (2 * d_out * ξ_trap) ≤ r_trap := by
    have h1 : d_out ≤ r_trap / K_du :=
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ hK_du).mp h1
    have heq : (M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + L_g + L_p + 1) * S_mu * (2 * d_out * ξ_trap) =
        ((M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + L_g + L_p + 1) * S_mu * (2 * ξ_trap)) * d_out := by ring
    rw [heq]; have hle : ((M_e * (G.r_u + 1) + 6 * A.k_loc μ₀ + L_g + L_p + 1) * S_mu * (2 * ξ_trap)) * d_out ≤ K_du * d_out :=
      mul_le_mul_of_nonneg_right (by dsimp [K_du]; linarith) hd_out.le
    linarith only [hle, h2]
  have hd_out_mwin_K : G.K_sup * d_out ≤ r_win' / 8 := by
    have h1 : d_out ≤ r_win' / (8 * (G.K_sup + 1)) :=
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by have := G.hK_sup; positivity : 0 < 8 * (G.K_sup + 1))).mp h1
    linarith only [h2, hd_out]
  have hd_out_eps : d_out ^ 2 * ξ_trap ≤ ε_t' := by
    have h1 : d_out ≤ Real.sqrt (ε_t' / ξ_trap) :=
      (((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 : d_out ^ 2 ≤ ε_t' / ξ_trap := (pow_le_pow_left₀ hd_out.le h1 2).trans_eq (Real.sq_sqrt (by positivity))
    exact (le_div_iff₀ hξ_trap).mp h2
  have hd_out_step : (4 * A.k_loc μ₀) * (d_out ^ 2 * ξ_trap) ≤ d_out / 8 := by
    have h1 : d_out ≤ 1 / (32 * A.k_loc μ₀ * ξ_trap + 1) :=
      (((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 32 * A.k_loc μ₀ * ξ_trap + 1)).mp h1
    have h3 : (32 * A.k_loc μ₀ * ξ_trap) * d_out ≤ 1 := by linarith only [h2, hd_out]
    have h4 := mul_le_mul_of_nonneg_right h3 hd_out.le
    linarith only [h4]
  have hK_cv : Convex ℝ (closedBall μ₀ δ_t' ×ˢ (Icc (-ε_t') ε_t' ×ˢ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win')) :=
    (convex_closedBall _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _))
  exact ⟨{
    δ_t := δ_t', ε_t := ε_t', r_win := r_win', r_u_win := r_u_win
    r_z_win := r_win' / 2, r_M_win := r_win' / 2
    M_u := M_u, M_e := M_e, M_off := M_off, C_ϑ_max := C_ϑ_max
    L_p := L_p, L_g := L_g, r_trap := r_trap, ξ_trap := ξ_trap
    d_out := d_out, d_in := d_out / 2
    hδ_t := hδ_t'
    hδ_g := (min_le_left _ _).trans hδ_g
    hδ_tr := (min_le_left _ _).trans hδ_tr
    hδ_I := (min_le_left _ _).trans hδ_I
    hδ_a := (min_le_left _ _).trans hδ_a
    hε_t := hε_t'
    hε_t_I := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    hε_t_a := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    hr_win := hr_win'
    hr_win_I := (min_le_left _ _).trans (((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith only [I.hr_h]))
    hr_u_win := hr_u_win
    hr_u_win_G := min_le_left _ _
    hr_u_win_M := by
      have h1 : r_u_win ≤ r_win' / (8 * (M_e + 1)) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 8 * (M_e + 1))).mp h1
      linarith only [h2, hr_u_win]
    hr_z_win := half_pos hr_win', hr_M_win := half_pos hr_win', hr_win_eq := ⟨rfl, rfl⟩
    hM_u := hM_u, hM_e := hM_e, hM_off := hM_off, hC_ϑ := hC_ϑ
    hC_ϑ_L := (le_max_left _ _).trans (le_max_left _ _)
    hC_ϑ_R := (le_max_right _ _).trans (le_max_left _ _)
    hL_p := hL_p, hL_g := hL_g
    hr_trap := hr_trap, hr_trap_u := min_le_left _ _
    hr_trap_gap := by
      have h1 : r_trap ≤ (A.k_loc μ₀ - A.l_loc μ₀) / (16 * (M_e + 1)) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 16 * (M_e + 1))).mp h1
      linarith only [h2, hr_trap]
    hξ_trap := hξ_trap
    hξ_trap_L := (min_le_left _ _).trans (min_le_left _ _)
    hξ_trap_R := (min_le_left _ _).trans (min_le_right _ _)
    hξ_trap_1 := (min_le_right _ _).trans (min_le_left _ _)
    hξ_trap_win := by
      have h1 : ξ_trap ≤ r_win' / (8 * (C_ϑ_max * (r_u_win + 1))) :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 8 * (C_ϑ_max * (r_u_win + 1)))).mp h1
      linarith only [h2]
    hξ_trap_gap := by
      have h1 : ξ_trap ≤ (A.k_loc μ₀ - A.l_loc μ₀) / (16 * (C_ϑ_max * (M_u + G.r_u + 1))) :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (by have := G.hr_u; positivity : 0 < 16 * (C_ϑ_max * (M_u + G.r_u + 1)))).mp h1
      linarith only [h2]
    hd_out := hd_out
    hd_out_g := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    hd_out_1 := hd_out_1, hd_out_sum1 := hd_out_sum1
    hd_out_rwin := hd_out_rwin, hd_out_box := hd_out_box
    hd_out_log2 := hd_out_log2, hd_out_pred_L := hd_out_pred_L, hd_out_pred_R := hd_out_pred_R
    hd_out_err := hd_out_err, hd_out_du := hd_out_du
    hd_out_mwin_k := fun μ hμ => hδ_k_bd (by have := (mem_ball.mp hμ).trans_le (min_le_right _ _); linarith only [this, hδ_k])
    hd_out_mwin_K := hd_out_mwin_K
    hd_out_box_M := fun μ hμ => by
      have h1 : d_out ≤ A.r_box / (4 * K_boxM) :=
        ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 4 * K_boxM)).mp h1
      have hk := (hδ_c_bd (by
        have := (mem_ball.mp hμ).trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        linarith only [this, hδ_c])).1
      have hk_a : |A.k_loc μ| ≤ 2 * A.k_loc μ₀ := by
        have := (abs_le.mp (hk.trans (min_le_right _ _)))
        rw [abs_le]; exact ⟨by linarith only [this.1, hk₀], by linarith only [this.2, hk₀]⟩
      have hsq : d_out ^ 2 ≤ d_out := by nlinarith only [hd_out, hd_out_1]
      have hξ := mul_le_of_le_one_right (sq_nonneg d_out) ((min_le_right _ _).trans (min_le_left _ _) : ξ_trap ≤ 1)
      have hsum : d_out ^ 2 / 2 + d_out ^ 2 * ξ_trap * (|A.k_loc μ| + r_win' / 2 + M_off) ≤ K_boxM * d_out := by
        have h3 := mul_le_mul hξ (show |A.k_loc μ| + r_win' / 2 + M_off ≤ 2 * A.k_loc μ₀ + r_win' / 2 + M_off by linarith only [hk_a])
          (by positivity) (sq_nonneg d_out)
        dsimp [K_boxM]; nlinarith only [h3, hsq, hd_out, hk₀, hr_win', hM_off]
      linarith only [hsum, h2]
    hd_out_eps := hd_out_eps, hd_out_step := hd_out_step, hd_in_eq := rfl
    hkl_gap := fun μ hμ => (hδ_c_bd (by
      have h1 := (mem_ball.mp hμ).trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      linarith only [h1, hδ_c])).2
    hcoeff := fun μ hμ => by
      have hcb : μ ∈ closedBall μ₀ δ_t := ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hμ)
      have hk := (hδ_c_bd (by
        have h1 := (mem_ball.mp hμ).trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        linarith only [h1, hδ_c])).1
      have hk' := abs_le.mp (hk.trans (min_le_right _ _))
      exact ⟨(by simpa [Real.norm_eq_abs] using hMu_r μ hcb : |A.u0 μ| ≤ _).trans (le_max_left _ _),
             (by simpa [Real.norm_eq_abs] using hMe_r μ hcb : |e (A.a μ)| ≤ _).trans (le_max_left _ _),
             (by simpa [Real.norm_eq_abs] using hMoff_r μ hcb : |offset (A.a μ)| ≤ _).trans (le_max_left _ _),
             by linarith only [hk'.1, hk₀], by linarith only [hk'.2, hk₀]⟩
    hpFwd_bd := fun μ hμ ε hε w hw => by
      have hd : dist (μ, ε, w) (μ₀, 0, (0, 0, A.k_loc μ₀)) < s_p := by
        rw [Prod.dist_eq, Prod.dist_eq]
        have h1 : dist μ μ₀ < s_p / 2 :=
          (mem_ball.mp hμ).trans_le ((min_le_left _ _).trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)))
        refine max_lt (h1.trans (half_lt_self hs_p)) (max_lt ?_ ((mem_closedBall.mp hw).trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hs_p))))
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.mpr hε).trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hs_p))
      have hb := hs_p_bd hd; rw [Real.dist_eq, A.pFwd_zero μ₀ (A.k_loc μ₀)] at hb
      dsimp only at hb
      have hk := (hδ_c_bd (by
        have h1 := (mem_ball.mp hμ).trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        linarith only [h1, hδ_c])).1
      have hk' := abs_le.mp (hk.trans (min_le_right _ _))
      exact ⟨by linarith only [(abs_lt.mp hb).1, hk₀], by linarith only [(abs_lt.mp hb).2, hk₀]⟩
    hpInv_bd := fun μ hμ ε hε w hw => by
      have hd : dist (μ, ε, w) (μ₀, 0, (0, 0, A.k_loc μ₀)) < s_pI := by
        rw [Prod.dist_eq, Prod.dist_eq]
        have h1 : dist μ μ₀ < s_pI / 2 :=
          (mem_ball.mp hμ).trans_le ((min_le_left _ _).trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)))
        refine max_lt (h1.trans (half_lt_self hs_pI)) (max_lt ?_ ((mem_closedBall.mp hw).trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hs_pI))))
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.mpr hε).trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hs_pI))
      have hb := hs_pI_bd hd
      rw [Real.dist_eq, I.pInv_zero μ₀ (mem_ball_self I.hδ_inv) (A.k_loc μ₀) (mem_ball_self I.hr_h)] at hb
      dsimp only at hb
      exact ⟨by linarith only [(abs_lt.mp hb).1, hk₀], by linarith only [(abs_lt.mp hb).2, hk₀]⟩
    hpFwd_tight_bd := fun μ hμ ε hε w hw => by
      have hd : dist (μ, ε, w) (μ₀, 0, (0, 0, A.k_loc μ₀)) < s_p := by
        rw [Prod.dist_eq, Prod.dist_eq]
        have h1 : dist μ μ₀ < s_p / 2 :=
          (mem_ball.mp hμ).trans_le ((min_le_left _ _).trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)))
        refine max_lt (h1.trans (half_lt_self hs_p)) (max_lt ?_ ((mem_closedBall.mp hw).trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hs_p))))
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.mpr hε).trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hs_p))
      have hb := hs_p_bd hd; rw [Real.dist_eq, A.pFwd_zero μ₀ (A.k_loc μ₀)] at hb
      dsimp only at hb
      exact ⟨by linarith only [(abs_lt.mp hb).1, hk₀], by linarith only [(abs_lt.mp hb).2, hk₀]⟩
    hpInv_tight_bd := fun μ hμ ε hε w hw => by
      have hd : dist (μ, ε, w) (μ₀, 0, (0, 0, A.k_loc μ₀)) < s_pI := by
        rw [Prod.dist_eq, Prod.dist_eq]
        have h1 : dist μ μ₀ < s_pI / 2 :=
          (mem_ball.mp hμ).trans_le ((min_le_left _ _).trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)))
        refine max_lt (h1.trans (half_lt_self hs_pI)) (max_lt ?_ ((mem_closedBall.mp hw).trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hs_pI))))
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.mpr hε).trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hs_pI))
      have hb := hs_pI_bd hd
      rw [Real.dist_eq, I.pInv_zero μ₀ (mem_ball_self I.hδ_inv) (A.k_loc μ₀) (mem_ball_self I.hr_h)] at hb
      dsimp only at hb
      exact ⟨by linarith only [(abs_lt.mp hb).1, hk₀], by linarith only [(abs_lt.mp hb).2, hk₀]⟩
    hpFwd_lip := fun μ hμ ε hε w hw => by
      have h0 : A.pFwd μ 0 (0, 0, w.2.2) = w.2.2 := A.pFwd_zero μ w.2.2
      rw [← h0]
      have hw0 : ((0 : ℝ), (0 : ℝ), w.2.2) ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win' := by
        have hw' := mem_closedBall.mp hw
        rw [Prod.dist_eq, Prod.dist_eq] at hw'
        rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
        exact max_le (by rw [dist_self]; exact hr_win'.le) (max_le (by rw [dist_self]; exact hr_win'.le) ((le_max_right _ _).trans ((le_max_right _ _).trans hw')))
      have hm := hK_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun q : Λ × ℝ × Three => A.pFwd q.1 q.2.1 q.2.2)
        (f' := fderiv ℝ (fun q : Λ × ℝ × Three => A.pFwd q.1 q.2.1 q.2.2))
        (x := (μ, 0, (0, 0, w.2.2))) (y := (μ, ε, w))
        (fun q hq => ((A.pFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds (hK_hd' hq))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
        (fun q hq => hb_p q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
        ⟨ball_subset_closedBall hμ, ⟨by linarith only [hε_t'], hε_t'.le⟩, hw0⟩
        ⟨ball_subset_closedBall hμ, hε, hw⟩
      have hd : ‖(μ, ε, w) - (μ, 0, (0, 0, w.2.2))‖ ≤ |w.1| + |w.2.1| + |ε| :=
        max_le (by simp; positivity) (max_le (by simp; linarith only [abs_nonneg w.1, abs_nonneg w.2.1])
          (max_le (by simp; linarith only [abs_nonneg w.2.1, abs_nonneg ε])
            (max_le (by simp; linarith only [abs_nonneg w.1, abs_nonneg ε]) (by simp; positivity))))
      simpa [Real.norm_eq_abs] using hm.trans (mul_le_mul_of_nonneg_left hd hL_p.le)
    hgFwd_lip := fun μ hμ ε hε w hw => by
      have h0 : A.gFwd μ 0 (0, 0, w.2.2) = v (A.a μ) := A.gFwd_zero μ w.2.2
      rw [← h0]
      have hw0 : ((0 : ℝ), (0 : ℝ), w.2.2) ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_win' := by
        have hw' := mem_closedBall.mp hw
        rw [Prod.dist_eq, Prod.dist_eq] at hw'
        rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
        exact max_le (by rw [dist_self]; exact hr_win'.le) (max_le (by rw [dist_self]; exact hr_win'.le) ((le_max_right _ _).trans ((le_max_right _ _).trans hw')))
      have hm := hK_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun q : Λ × ℝ × Three => A.gFwd q.1 q.2.1 q.2.2)
        (f' := fderiv ℝ (fun q : Λ × ℝ × Three => A.gFwd q.1 q.2.1 q.2.2))
        (x := (μ, 0, (0, 0, w.2.2))) (y := (μ, ε, w))
        (fun q hq => ((A.gFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds (hK_hd' hq))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
        (fun q hq => hb_g q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
        ⟨ball_subset_closedBall hμ, ⟨by linarith only [hε_t'], hε_t'.le⟩, hw0⟩
        ⟨ball_subset_closedBall hμ, hε, hw⟩
      have hd : ‖(μ, ε, w) - (μ, 0, (0, 0, w.2.2))‖ ≤ |w.1| + |w.2.1| + |ε| :=
        max_le (by simp; positivity) (max_le (by simp; linarith only [abs_nonneg w.1, abs_nonneg w.2.1])
          (max_le (by simp; linarith only [abs_nonneg w.2.1, abs_nonneg ε])
            (max_le (by simp; linarith only [abs_nonneg w.1, abs_nonneg ε]) (by simp; positivity))))
      simpa [Real.norm_eq_abs] using hm.trans (mul_le_mul_of_nonneg_left hd hL_g.le)
    hstep_inj := hstep_inj
  }⟩


/-- Opaque context packaging `TrapCtx`, `CentralData`, and `ε_out`/`C_out`/`ρ_out` constants
so each outward-sheet lemma compiles independently under default heartbeats. -/
private structure SheetCtx {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (T : TrialData A I) (R₀ : ℝ) where
  ctx : TrapCtx A I G T
  C : CentralData A I G R₀
  hR₀ : 0 < R₀
  hk₀ : 0 < A.k_loc μ₀
  hT_cut_trap : 1 / Real.sqrt ctx.ξ_trap + 2 ≤ C.T_cut
  hT_cut_R₀ : R₀ + 1 ≤ C.T_cut
  δ_h : ℝ
  h_h : ℝ
  C_h0 : ℝ
  hδ_h : 0 < δ_h
  hh_h : 0 < h_h
  hC_h0 : 0 < C_h0
  hM0_bd : ∀ μ ∈ ball μ₀ δ_h, ∀ h ∈ Ioo 0 h_h,
    |C.M_star μ h 0 - A.k_loc μ| ≤ C_h0 * h ^ 2
  δ_out : ℝ
  h_out : ℝ
  ε_out : ℝ
  ρ_out : ℝ
  C_s0 : ℝ
  C_s1 : ℝ
  C_out : ℝ
  hδ_out : 0 < δ_out
  hδ_t : δ_out ≤ ctx.δ_t
  hδ_h_le' : δ_out ≤ δ_h
  hδ_c : δ_out ≤ C.δ_c
  hδ_S : δ_out ≤ C.S.δ_H
  hδ_I : δ_out ≤ I.δ_inv
  hδ_a : δ_out ≤ A.δ_a
  hδ_g : δ_out ≤ G.δ_g
  hd_in_pos : 0 < ctx.d_in
  hρ_out : 0 < ρ_out
  hh_out : 0 < h_out
  hε_out : 0 < ε_out
  hε_out_eq : ε_out = h_out ^ 2
  hh_out_t : h_out < Real.sqrt ctx.ε_t
  hh_out_h : h_out < h_h
  hh_out_c : h_out < C.h_c
  hh_out_S : h_out < C.S.h_H
  hε_out_t : ε_out ≤ ctx.ε_t
  hε_out_I : ε_out ≤ I.ε_inv
  hε_out_a : ε_out ≤ A.ε_a
  hε_out_ξ : ε_out ≤ ctx.ξ_trap * ((ctx.d_out / 4) / 2) ^ 2
  hsmall_C : h_out * C.R_big ≤ (ctx.d_out / 4) / 4
  hsmall_CT : h_out * (C.T_cut + 2) ≤ (ctx.d_out / 4) / 4
  hsmall_out : (4 * A.k_loc μ₀) * ε_out ≤ min ((ctx.d_out / 2) / 8) ((ctx.d_out / 4) / 4)
  hsmall_end : C.C_end * h_out ≤ min (ctx.r_trap / 2) (min (ctx.r_win / 8) (1 / 2))
  hsmall_lin : C.C_lin * h_out ≤ ctx.r_win / 8
  hsmall_lin_ρ : C.C_lin * h_out ≤ ρ_out / 2
  hsmall_Rz : h_out * C.R_big ≤ ctx.r_z_win / 2
  hρ_out_eq : ρ_out = min (min (C.r_b / 4) (ctx.r_M_win / 4)) (min (ctx.r_z_win / 4) (ctx.r_u_win / 4))
  hC_s0_eq : C_s0 = 2 * A.k_loc μ₀ + ctx.r_win + ctx.M_off + 1
  hC_s1_eq : C_s1 = (ctx.M_e + 8 * G.γ) * (ctx.M_u + G.r_u + 3) / (ctx.d_out / 4) +
    8 * G.γ * (1 / (ctx.d_out / 4) + 2 * ctx.ξ_trap / (min G.ξ_L G.ξ_R * (ctx.d_out / 4))) + 1
  hC_out_eq : C_out = max (max C_h0 C.C_lin) (max C_s0 C_s1)
  hC_out : 0 < C_out
  hξ_from_Tcut : ∀ W1 : ℝ, C.T_cut + 1 ≤ |W1| → 1 / W1 ^ 2 ≤ ctx.ξ_trap

section SheetCtxLemmas

variable {Λ E : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d : Data Λ E} {μ₀ : Λ}
  {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
  {G : InwardGraphData A I} {T : TrialData A I} {R₀ : ℝ}

private abbrev SheetCtx.d_out_s (S : SheetCtx A I G T R₀) : ℝ := S.ctx.d_out / 2
private abbrev SheetCtx.d_in_s (S : SheetCtx A I G T R₀) : ℝ := S.ctx.d_out / 4

private def SheetCtx.p (S : SheetCtx A I G T R₀) (μ : Λ) : Patches :=
  { left := {u : Plane | u.1 ∈ Ioo (-S.d_out_s) (-S.d_in_s) ∧ |u.2 / u.1 - A.u0 μ| < S.ctx.r_trap}
    right := {u : Plane | u.1 ∈ Ioo S.d_in_s S.d_out_s ∧ |u.2 / u.1 - A.u0 μ| < S.ctx.r_trap} }

private def SheetCtx.L (S : SheetCtx A I G T R₀) (μ : Λ) (ε : ℝ) : Wing :=
  let h := Real.sqrt ε
  { height := fun u => ε * (m_L A G μ (-u.1) (ε / u.1 ^ 2) (u.2 / u.1) - offset (A.a μ))
    window :=
      {q ∈ (A.a μ).s.box |
        let w := toHeight (A.a μ) ε q
        w.1 ∈ Ioo (-S.d_out_s) (-h * S.C.T_cut) ∧ |w.2.1 / w.1 - A.u0 μ| < S.ctx.r_u_win ∧
        |w.2.2 - A.k_loc μ₀| < S.ctx.r_M_win} ∪
      {q ∈ (A.a μ).s.box |
        let w := toHeight (A.a μ) ε q
        w.1 ∈ Ioo (-h * (S.C.T_cut + 1 / 2)) S.d_out_s ∧ |w.2.1| < S.ctx.r_z_win ∧
        |w.2.2 - A.k_loc μ₀| < S.ctx.r_M_win} }

private def SheetCtx.R (S : SheetCtx A I G T R₀) (μ : Λ) (ε : ℝ) : Wing :=
  let h := Real.sqrt ε
  { height := fun u => ε * (m_R A G μ u.1 (ε / u.1 ^ 2) (u.2 / u.1) - offset (A.a μ))
    window :=
      {q ∈ (A.a μ).s.box |
        let w := toHeight (A.a μ) ε q
        w.1 ∈ Ioo (h * S.C.T_cut) S.d_out_s ∧ |w.2.1 / w.1 - A.u0 μ| < S.ctx.r_u_win ∧
        |w.2.2 - A.k_loc μ₀| < S.ctx.r_M_win} ∪
      {q ∈ (A.a μ).s.box |
        let w := toHeight (A.a μ) ε q
        w.1 ∈ Ioo (-S.d_out_s) (h * (S.C.T_cut + 1 / 2)) ∧ |w.2.1| < S.ctx.r_z_win ∧
        |w.2.2 - A.k_loc μ₀| < S.ctx.r_M_win} }


private theorem exists_sheetCtx (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (T : TrialData A I) (ctx : TrapCtx A I G T)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    Nonempty (SheetCtx A I G T R₀) := by
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  obtain ⟨δ₂, d₂, ξ₂, K₂, hδ₂, hδ₂_le, hd₂, hd₂_le, hξ₂, hξ₂_le, hK₂, hsup⟩ :=
    exists_inward_supersolution A I G T
  let T_min : ℝ := max (max (1 / Real.sqrt ctx.ξ_trap + 2) (1 / Real.sqrt ξ₂ + 2)) (R₀ + 1)
  have hT_min : 0 < T_min := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨C, hT_cut_ge⟩ := exists_central_data A I G hR₀ hT_min
  have hT_cut_trap : 1 / Real.sqrt ctx.ξ_trap + 2 ≤ C.T_cut := ((le_max_left _ _).trans (le_max_left _ _)).trans hT_cut_ge
  have hT_cut_R₀ : R₀ + 1 ≤ C.T_cut := (le_max_right _ _).trans hT_cut_ge
  have hT_cut_2 : 1 / Real.sqrt ξ₂ + 1 ≤ C.T_cut := by
    have := ((le_max_right (1 / Real.sqrt ctx.ξ_trap + 2) (1 / Real.sqrt ξ₂ + 2)).trans (le_max_left _ _)).trans hT_cut_ge
    linarith only [this]
  obtain ⟨δ_h, h_h, C_h0, hδ_h, hδ_h_le, hh_h, hh_h_le, hC_h0, hM0_bd⟩ :=
    central_height_O_eps A I G T hR₀ C hδ₂ hd₂ hξ₂ hK₂ hsup hT_cut_2
  let δ_out : ℝ := min (min ctx.δ_t δ_h) (min C.δ_c C.S.δ_H)
  have hδ_out : 0 < δ_out := lt_min (lt_min ctx.hδ_t hδ_h) (lt_min C.hδ_c C.S.hδ_H)
  have hδ_t : δ_out ≤ ctx.δ_t := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_h_le' : δ_out ≤ δ_h := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_c : δ_out ≤ C.δ_c := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_S : δ_out ≤ C.S.δ_H := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_I : δ_out ≤ I.δ_inv := hδ_t.trans ctx.hδ_I
  have hδ_a : δ_out ≤ A.δ_a := hδ_t.trans ctx.hδ_a
  have hδ_g : δ_out ≤ G.δ_g := hδ_t.trans ctx.hδ_g
  let d_out := ctx.d_out / 2
  let d_in := ctx.d_out / 4
  have hd_in_pos : 0 < d_in := by dsimp only [d_in]; linarith only [ctx.hd_out]
  let ρ_out : ℝ := min (min (C.r_b / 4) (ctx.r_M_win / 4)) (min (ctx.r_z_win / 4) (ctx.r_u_win / 4))
  have hρ_out : 0 < ρ_out :=
    lt_min (lt_min (by linarith only [C.hr_b]) (by linarith only [ctx.hr_M_win]))
      (lt_min (by linarith only [ctx.hr_z_win]) (by linarith only [ctx.hr_u_win]))
  let h_out : ℝ := min
    (min (min (Real.sqrt ctx.ε_t) h_h) (min (min C.h_c C.S.h_H) (Real.sqrt (ctx.ξ_trap * (d_in / 2) ^ 2))))
    (min (min (d_in / (4 * C.R_big)) (d_in / (4 * (C.T_cut + 2))))
      (min (Real.sqrt (min (d_out / 8) (d_in / 4) / (4 * A.k_loc μ₀)))
        (min (min (ctx.r_trap / 2) (min (ctx.r_win / 8) (1 / 2)) / C.C_end)
          (min (min (ctx.r_win / 8) (ρ_out / 2) / (C.C_lin + 1)) (ctx.r_z_win / (2 * C.R_big)))))) / 2
  have hh_out_raw : 0 < min
    (min (min (Real.sqrt ctx.ε_t) h_h) (min (min C.h_c C.S.h_H) (Real.sqrt (ctx.ξ_trap * (d_in / 2) ^ 2))))
    (min (min (d_in / (4 * C.R_big)) (d_in / (4 * (C.T_cut + 2))))
      (min (Real.sqrt (min (d_out / 8) (d_in / 4) / (4 * A.k_loc μ₀)))
        (min (min (ctx.r_trap / 2) (min (ctx.r_win / 8) (1 / 2)) / C.C_end)
          (min (min (ctx.r_win / 8) (ρ_out / 2) / (C.C_lin + 1)) (ctx.r_z_win / (2 * C.R_big)))))) := by
    have := ctx.hε_t; have := ctx.hξ_trap; have := C.hR_big; have := C.hT_cut_pos
    have := ctx.hd_out; have := ctx.hr_trap; have := ctx.hr_win; have := C.hC_end
    have := C.hC_lin; have := ctx.hr_z_win
    refine lt_min (lt_min (lt_min (Real.sqrt_pos.mpr ctx.hε_t) hh_h) (lt_min (lt_min C.hh_c C.S.hh_H) (Real.sqrt_pos.mpr (by positivity))))
      (lt_min (lt_min (by positivity) (by positivity))
        (lt_min (Real.sqrt_pos.mpr (div_pos (lt_min (by positivity) (by positivity)) (by positivity)))
          (lt_min (div_pos (lt_min (half_pos ctx.hr_trap) (lt_min (by positivity) (by norm_num))) C.hC_end)
            (lt_min (div_pos (lt_min (by positivity) (half_pos hρ_out)) (by positivity)) (by positivity)))))
  have hh_out : 0 < h_out := half_pos hh_out_raw
  have hh_out_half : h_out < min
    (min (min (Real.sqrt ctx.ε_t) h_h) (min (min C.h_c C.S.h_H) (Real.sqrt (ctx.ξ_trap * (d_in / 2) ^ 2))))
    (min (min (d_in / (4 * C.R_big)) (d_in / (4 * (C.T_cut + 2))))
      (min (Real.sqrt (min (d_out / 8) (d_in / 4) / (4 * A.k_loc μ₀)))
        (min (min (ctx.r_trap / 2) (min (ctx.r_win / 8) (1 / 2)) / C.C_end)
          (min (min (ctx.r_win / 8) (ρ_out / 2) / (C.C_lin + 1)) (ctx.r_z_win / (2 * C.R_big)))))) := half_lt_self hh_out_raw
  let ε_out : ℝ := h_out ^ 2
  have hε_out : 0 < ε_out := sq_pos_of_pos hh_out
  have hh_out_t : h_out < Real.sqrt ctx.ε_t :=
    hh_out_half.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hh_out_h : h_out < h_h :=
    hh_out_half.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hh_out_c : h_out < C.h_c :=
    hh_out_half.trans_le ((((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hh_out_S : h_out < C.S.h_H :=
    hh_out_half.trans_le ((((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hh_out_ξ : h_out ≤ Real.sqrt (ctx.ξ_trap * (d_in / 2) ^ 2) :=
    hh_out_half.le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hε_out_t : ε_out ≤ ctx.ε_t :=
    (pow_le_pow_left₀ hh_out.le hh_out_t.le 2).trans_eq (Real.sq_sqrt ctx.hε_t.le)
  have hε_out_I : ε_out ≤ I.ε_inv := hε_out_t.trans (ctx.hε_t_I.trans (by linarith only [I.hε_inv]))
  have hε_out_a : ε_out ≤ A.ε_a := hε_out_t.trans (ctx.hε_t_a.trans (by linarith only [A.hε_a]))
  have hε_out_ξ : ε_out ≤ ctx.ξ_trap * (d_in / 2) ^ 2 :=
    (pow_le_pow_left₀ hh_out.le hh_out_ξ 2).trans_eq (Real.sq_sqrt (by have := ctx.hξ_trap; positivity))
  have hsmall_C : h_out * C.R_big ≤ d_in / 4 := by
    have h1 : h_out ≤ d_in / (4 * C.R_big) := hh_out_half.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by have := C.hR_big; positivity : 0 < 4 * C.R_big)).mp h1
    linarith only [h2]
  have hsmall_CT : h_out * (C.T_cut + 2) ≤ d_in / 4 := by
    have h1 : h_out ≤ d_in / (4 * (C.T_cut + 2)) := hh_out_half.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by have := C.hT_cut_pos; positivity : 0 < 4 * (C.T_cut + 2))).mp h1
    linarith only [h2]
  have hsmall_out : (4 * A.k_loc μ₀) * ε_out ≤ min (d_out / 8) (d_in / 4) := by
    have h1 : h_out ≤ Real.sqrt (min (d_out / 8) (d_in / 4) / (4 * A.k_loc μ₀)) :=
      hh_out_half.le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have h2 : ε_out ≤ min (d_out / 8) (d_in / 4) / (4 * A.k_loc μ₀) :=
      (pow_le_pow_left₀ hh_out.le h1 2).trans_eq (Real.sq_sqrt (div_nonneg (le_min (by dsimp only [d_out]; linarith only [ctx.hd_out]) (by dsimp only [d_in]; linarith only [ctx.hd_out])) (by linarith only [hk₀])))
    have h3 := (le_div_iff₀ (by linarith only [hk₀] : 0 < 4 * A.k_loc μ₀)).mp h2
    linarith only [h3]
  have hsmall_end : C.C_end * h_out ≤ min (ctx.r_trap / 2) (min (ctx.r_win / 8) (1 / 2)) := by
    have h1 : h_out ≤ min (ctx.r_trap / 2) (min (ctx.r_win / 8) (1 / 2)) / C.C_end :=
      hh_out_half.le.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ C.hC_end).mp h1
    linarith only [h2]
  have hsmall_lin_raw : (C.C_lin + 1) * h_out ≤ min (ctx.r_win / 8) (ρ_out / 2) := by
    have h1 : h_out ≤ min (ctx.r_win / 8) (ρ_out / 2) / (C.C_lin + 1) :=
      hh_out_half.le.trans (((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by have := C.hC_lin; positivity : 0 < C.C_lin + 1)).mp h1
    linarith only [h2]
  have hsmall_lin : C.C_lin * h_out ≤ ctx.r_win / 8 := by
    linarith only [hsmall_lin_raw.trans (min_le_left _ _), hh_out]
  have hsmall_lin_ρ : C.C_lin * h_out ≤ ρ_out / 2 := by
    linarith only [hsmall_lin_raw.trans (min_le_right _ _), hh_out]
  have hsmall_Rz : h_out * C.R_big ≤ ctx.r_z_win / 2 := by
    have h1 : h_out ≤ ctx.r_z_win / (2 * C.R_big) :=
      hh_out_half.le.trans (((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by have := C.hR_big; positivity : 0 < 2 * C.R_big)).mp h1
    linarith only [h2]
  have hξ_from_Tcut : ∀ W1 : ℝ, C.T_cut + 1 ≤ |W1| → 1 / W1 ^ 2 ≤ ctx.ξ_trap := fun W1 hW1 => by
    have h1 : 1 / Real.sqrt ctx.ξ_trap ≤ |W1| := by linarith only [hT_cut_trap, hW1]
    have h2 : (1 / Real.sqrt ctx.ξ_trap) ^ 2 ≤ |W1| ^ 2 :=
      pow_le_pow_left₀ (by have := ctx.hξ_trap; positivity) h1 2
    rw [div_pow, one_pow, Real.sq_sqrt ctx.hξ_trap.le, sq_abs] at h2
    have h3 : 1 ≤ W1 ^ 2 * ctx.ξ_trap := (div_le_iff₀ ctx.hξ_trap).mp h2
    exact (div_le_iff₀ (sq_pos_of_ne_zero (fun h0 => by rw [h0, abs_zero] at hW1; linarith only [hW1, C.hT_cut_pos]))).mpr
      (by rwa [mul_comm])
  -- Define patches `p` and wings `L, R`.
  let C_s0 : ℝ := 2 * A.k_loc μ₀ + ctx.r_win + ctx.M_off + 1
  let C_s1 : ℝ := (ctx.M_e + 8 * G.γ) * (ctx.M_u + G.r_u + 3) / d_in +
    8 * G.γ * (1 / d_in + 2 * ctx.ξ_trap / (min G.ξ_L G.ξ_R * d_in)) + 1
  let C_out : ℝ := max (max C_h0 C.C_lin) (max C_s0 C_s1)
  have hC_out : 0 < C_out := lt_of_lt_of_le hC_h0 ((le_max_left _ _).trans (le_max_left _ _))
  exact ⟨{
    ctx := ctx, C := C, hR₀ := hR₀, hk₀ := hk₀
    hT_cut_trap := hT_cut_trap, hT_cut_R₀ := hT_cut_R₀
    δ_h := δ_h, h_h := h_h, C_h0 := C_h0, hδ_h := hδ_h, hh_h := hh_h, hC_h0 := hC_h0
    hM0_bd := hM0_bd
    δ_out := δ_out, h_out := h_out, ε_out := ε_out, ρ_out := ρ_out
    C_s0 := C_s0, C_s1 := C_s1, C_out := C_out
    hδ_out := hδ_out, hδ_t := hδ_t, hδ_h_le' := hδ_h_le', hδ_c := hδ_c, hδ_S := hδ_S
    hδ_I := hδ_I, hδ_a := hδ_a, hδ_g := hδ_g, hd_in_pos := by rw [ctx.hd_in_eq]; exact half_pos ctx.hd_out
    hρ_out := hρ_out, hh_out := hh_out, hε_out := hε_out, hε_out_eq := rfl
    hh_out_t := hh_out_t, hh_out_h := hh_out_h, hh_out_c := hh_out_c, hh_out_S := hh_out_S
    hε_out_t := hε_out_t, hε_out_I := hε_out_I, hε_out_a := hε_out_a, hε_out_ξ := hε_out_ξ
    hsmall_C := hsmall_C, hsmall_CT := hsmall_CT, hsmall_out := hsmall_out
    hsmall_end := hsmall_end, hsmall_lin := hsmall_lin, hsmall_lin_ρ := hsmall_lin_ρ
    hsmall_Rz := hsmall_Rz, hρ_out_eq := rfl
    hC_s0_eq := rfl, hC_s1_eq := rfl, hC_out_eq := rfl, hC_out := hC_out
    hξ_from_Tcut := hξ_from_Tcut
  }⟩

private lemma SheetCtx.L_d1 (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, ∀ u ∈ (S.p μ).left,
    ContDiffAt ℝ 1 (S.L μ ε).height u ∧ |(S.L μ ε).height u| ≤ S.C_out * ε ∧ ‖fderiv ℝ (S.L μ ε).height u‖ ≤ S.C_out * ε := by
  intro μ hμ ε hε u hu
  have hμt := ball_subset_ball S.hδ_t hμ
  have hμg := ball_subset_ball S.hδ_g hμ
  have hd_pos : 0 < -u.1 := by linarith only [hu.1.2, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
  have hd_gt : S.d_in_s < -u.1 := by linarith only [hu.1.2]
  have hd_lt : -u.1 < S.d_out_s := by linarith only [hu.1.1]
  have hu1_ne : u.1 ≠ 0 := by linarith only [hd_pos]
  have hξ_pos : 0 < ε / u.1 ^ 2 := div_pos hε.1 (sq_pos_of_ne_zero hu1_ne)
  have hξ_le : ε / u.1 ^ 2 ≤ S.ctx.ξ_trap := by
    have h1 : ε ≤ S.ctx.ξ_trap * (S.d_in_s / 2) ^ 2 := hε.2.le.trans S.hε_out_ξ
    have h2 : (S.d_in_s / 2) ^ 2 ≤ u.1 ^ 2 := by nlinarith only [hd_gt, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
    exact (div_le_iff₀ (sq_pos_of_ne_zero hu1_ne)).mpr (h1.trans (mul_le_mul_of_nonneg_left h2 S.ctx.hξ_trap.le))
  let φ : Plane → Three := fun v => (Real.log (-v.1), (ε / v.1 ^ 2) / G.ξ_L, v.2 / v.1)
  have hφ_cd : ContDiffAt ℝ 1 φ u := by
    have h1 : ContDiffAt ℝ 1 (fun v : Plane => Real.log (-v.1)) u :=
      (Real.contDiffAt_log.mpr hd_pos.ne').comp u contDiffAt_fst.neg
    have h2 : ContDiffAt ℝ 1 (fun v : Plane => (ε / v.1 ^ 2) / G.ξ_L) u :=
      ((contDiffAt_const (c := ε)).div (contDiffAt_fst.pow 2) (pow_ne_zero 2 hu1_ne)).div_const G.ξ_L
    have h3 : ContDiffAt ℝ 1 (fun v : Plane => v.2 / v.1) u :=
      contDiffAt_snd.div contDiffAt_fst hu1_ne
    exact h1.prodMk (h2.prodMk h3)
  have hϑ_at : ContDiffAt ℝ 1 (G.ϑ_L μ) (φ u) :=
    (G.L_cd μ hμg).contDiffAt
      ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds
        ⟨mem_univ _, div_pos hξ_pos G.hξ_L, mem_univ _⟩)
  have hcomp_cd : ContDiffAt ℝ 1 (fun v : Plane => G.ϑ_L μ (φ v)) u := hϑ_at.comp u hφ_cd
  have hm0_cd : ContDiffAt ℝ 1 (fun v : Plane => A.m0 μ (v.2 / v.1)) u :=
    contDiffAt_const.sub (contDiffAt_const.mul ((contDiffAt_snd.div contDiffAt_fst hu1_ne).sub contDiffAt_const))
  have hht_cd : ContDiffAt ℝ 1 (S.L μ ε).height u :=
    contDiffAt_const.mul ((hm0_cd.add hcomp_cd).sub contDiffAt_const)
  have hw_in := S.ctx.m_in_win false hμt hε.1 hd_pos (hd_lt.le.trans (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]))
    (by simpa only [neg_sq] using hξ_le) (hu.2.le.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win])))
  simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hw_in
  have hht_bd : |(S.L μ ε).height u| ≤ S.C_out * ε := by
    have hc := S.ctx.hcoeff μ hμt
    have hm_eq : m_L A G μ (-u.1) (ε / u.1 ^ 2) (u.2 / u.1) =
        m_L A G μ (-u.1) (ε / (-u.1) ^ 2) (u.2 / u.1) := by rw [neg_sq]
    have hM_dist : |m_L A G μ (-u.1) (ε / (-u.1) ^ 2) (u.2 / u.1) - A.k_loc μ₀| < S.ctx.r_win := by
      have hw' := mem_ball.mp hw_in.1
      rw [Prod.dist_eq, Prod.dist_eq] at hw'
      have h3 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hw'
      rw [Real.dist_eq] at h3
      exact h3
    have ht := abs_sub (m_L A G μ (-u.1) (ε / (-u.1) ^ 2) (u.2 / u.1)) (offset (A.a μ))
    have ha := abs_add_le (m_L A G μ (-u.1) (ε / (-u.1) ^ 2) (u.2 / u.1) - A.k_loc μ₀) (A.k_loc μ₀)
    rw [sub_add_cancel] at ha
    have hm_abs : |m_L A G μ (-u.1) (ε / u.1 ^ 2) (u.2 / u.1) - offset (A.a μ)| ≤ S.C_s0 := by
      rw [hm_eq]; rw [S.hC_s0_eq]; rw [abs_of_pos S.hk₀] at ha
      linarith only [ht, ha, hM_dist, hc.2.2.1, S.hk₀]
    calc |(S.L μ ε).height u|
        = ε * |m_L A G μ (-u.1) (ε / u.1 ^ 2) (u.2 / u.1) - offset (A.a μ)| := by
            change |ε * _| = _; rw [abs_mul, abs_of_pos hε.1]
      _ ≤ ε * S.C_s0 := mul_le_mul_of_nonneg_left hm_abs hε.1.le
      _ ≤ S.C_out * ε := by
            have hle : S.C_s0 ≤ S.C_out := by rw [S.hC_out_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
            linarith only [mul_le_mul_of_nonneg_right hle hε.1.le]
  have hd1_bd : ‖fderiv ℝ (S.L μ ε).height u‖ ≤ S.C_out * ε := by
    have hc := S.ctx.hcoeff μ hμt
    have h1_d : HasFDerivAt (fun v : Plane => Real.log (-v.1))
        ((-(-u.1)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) u := by
      have hneg : HasFDerivAt (fun v : Plane => -v.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.neg
      exact ((Real.hasDerivAt_log hd_pos.ne').comp_hasFDerivAt u hneg).congr_fderiv
        (by
          show ((-u.1)⁻¹ • -ContinuousLinearMap.fst ℝ ℝ ℝ) =
            (-(-u.1)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ
          apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
          simp only [smul_apply, neg_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]; ring)
    have h2_d : HasFDerivAt (fun v : Plane => (ε / v.1 ^ 2) / G.ξ_L)
        ((-2 * ε / (G.ξ_L * u.1 ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ) u := by
      have hsq : HasDerivAt (fun t : ℝ => (ε / t ^ 2) / G.ξ_L) (-2 * ε / (G.ξ_L * u.1 ^ 3)) u.1 := by
        have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u.1) u.1 := by
          simpa using hasDerivAt_pow 2 u.1
        exact ((hasDerivAt_const u.1 ε).div hd (pow_ne_zero 2 hu1_ne) |>.div_const G.ξ_L).congr_deriv
          (by field_simp [hu1_ne, G.hξ_L.ne']; ring)
      exact hsq.comp_hasFDerivAt u (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h3_d : HasFDerivAt (fun v : Plane => v.2 / v.1)
        ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
      have hinv := (hasDerivAt_inv hu1_ne).comp_hasFDerivAt u (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hmul := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := u)).mul hinv
      exact (hmul.congr_of_eventuallyEq (Eventually.of_forall fun v => by simp [div_eq_mul_inv])).congr_fderiv
        (by apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; field_simp [hu1_ne])
    have hu_r_bd : |u.2 / u.1| ≤ S.ctx.M_u + G.r_u + 1 := by
      have ha := abs_add_le (u.2 / u.1 - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at ha
      linarith only [ha, hu.2, S.ctx.hr_trap_u, S.ctx.hr_u_win_G, G.hr_u, hc.1]
    have h3_n : ‖(-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤
        (S.ctx.M_u + G.r_u + 3) / S.d_in_s := by
      have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp [Prod.norm_def])
      have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp [Prod.norm_def])
      have hn1 : |-(u.2 / u.1 ^ 2)| ≤ (S.ctx.M_u + G.r_u + 1) / S.d_in_s := by
        rw [abs_neg, show u.2 / u.1 ^ 2 = (u.2 / u.1) / u.1 by field_simp [hu1_ne], abs_div,
            show |u.1| = -u.1 by rw [← abs_neg, abs_of_pos hd_pos]]
        exact div_le_div₀ (by have := S.ctx.hM_u; have := G.hr_u; positivity) hu_r_bd (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]) hd_gt.le
      have hn2 : |u.1⁻¹| ≤ 1 / S.d_in_s := by
        rw [abs_inv, show |u.1| = -u.1 by rw [← abs_neg, abs_of_pos hd_pos], one_div]
        exact inv_anti₀ (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]) hd_gt.le
      calc _ ≤ |-(u.2 / u.1 ^ 2)| * 1 + |u.1⁻¹| * 1 := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hfst (abs_nonneg _)
            · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hsnd (abs_nonneg _)
        _ ≤ (S.ctx.M_u + G.r_u + 1) / S.d_in_s + 1 / S.d_in_s := by linarith only [hn1, hn2]
        _ ≤ (S.ctx.M_u + G.r_u + 3) / S.d_in_s := by
            have : (1 : ℝ) / S.d_in_s ≤ 2 / S.d_in_s := div_le_div_of_nonneg_right (by norm_num) (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]).le
            linarith only [this, show (S.ctx.M_u + G.r_u + 1) / S.d_in_s + 2 / S.d_in_s = (S.ctx.M_u + G.r_u + 3) / S.d_in_s by ring]
    have h1_n : ‖(-(-u.1)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 / S.d_in_s := by
      have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp [Prod.norm_def])
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hd_pos, one_div]
      exact (mul_le_of_le_one_right (inv_nonneg.mpr hd_pos.le) hfst).trans (inv_anti₀ (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]) hd_gt.le)
    have h2_n : ‖(-2 * ε / (G.ξ_L * u.1 ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 2 * S.ctx.ξ_trap / (min G.ξ_L G.ξ_R * S.d_in_s) := by
      have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp [Prod.norm_def])
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_right (abs_nonneg _) hfst).trans ?_
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε.1,
          abs_mul, abs_of_pos G.hξ_L, abs_pow, show |u.1| = -u.1 by rw [← abs_neg, abs_of_pos hd_pos]]
      have heq : 2 * ε / (G.ξ_L * (-u.1) ^ 3) = 2 * (ε / u.1 ^ 2) / (G.ξ_L * (-u.1)) := by
        field_simp [G.hξ_L.ne', hd_pos.ne']
      rw [heq]
      exact div_le_div₀ (by have := S.ctx.hξ_trap; positivity) (by linarith only [hξ_le])
        (mul_pos (lt_min G.hξ_L G.hξ_R) (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]))
        (mul_le_mul (min_le_left _ _) hd_gt.le (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]).le G.hξ_L.le)
    have hφ_d := h1_d.prodMk (h2_d.prodMk h3_d)
    have hφ_n : ‖fderiv ℝ φ u‖ ≤ (S.ctx.M_u + G.r_u + 3) / S.d_in_s + (1 / S.d_in_s + 2 * S.ctx.ξ_trap / (min G.ξ_L G.ξ_R * S.d_in_s)) := by
      rw [hφ_d.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by have := S.ctx.hM_u; have := G.hr_u; have := S.ctx.hξ_trap; have := lt_min G.hξ_L G.hξ_R; have := (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]); positivity) fun v => ?_
      have h1v := ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h1_n (norm_nonneg v)))
      have h2v := ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h2_n (norm_nonneg v)))
      have h3v := ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h3_n (norm_nonneg v)))
      have hn : ‖(((-(-u.1)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (((-2 * ε / (G.ξ_L * u.1 ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ))) v‖ ≤
          max (1 / S.d_in_s) (max (2 * S.ctx.ξ_trap / (min G.ξ_L G.ξ_R * S.d_in_s)) ((S.ctx.M_u + G.r_u + 3) / S.d_in_s)) * ‖v‖ := by
        simp only [ContinuousLinearMap.prod_apply, Prod.norm_def]
        exact max_le (h1v.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)))
          (max_le (h2v.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg v)))
            (h3v.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg v))))
      refine hn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      have hp1 : 0 ≤ 1 / S.d_in_s := by have := (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]); positivity
      have hp2 : 0 ≤ 2 * S.ctx.ξ_trap / (min G.ξ_L G.ξ_R * S.d_in_s) := by have := S.ctx.hξ_trap; have := lt_min G.hξ_L G.hξ_R; have := (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]); positivity
      have hp3 : 0 ≤ (S.ctx.M_u + G.r_u + 3) / S.d_in_s := by have := S.ctx.hM_u; have := G.hr_u; have := (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]); positivity
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    have hm0_d : HasFDerivAt (fun v : Plane => A.m0 μ (v.2 / v.1))
        ((-e (A.a μ)) • ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ)) u :=
      ((hasFDerivAt_const (A.k_loc μ) u).sub
        ((hasFDerivAt_const (e (A.a μ)) u).mul (h3_d.sub (hasFDerivAt_const (A.u0 μ) u)))).congr_fderiv
        (by apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring)
    have hϑ_d := (hϑ_at.differentiableAt (by norm_num)).hasFDerivAt
    have hht_d : HasFDerivAt (S.L μ ε).height
        (ε • ((-e (A.a μ)) • ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (fderiv ℝ (G.ϑ_L μ) (φ u)).comp (fderiv ℝ φ u))) u :=
      ((hasFDerivAt_const ε u).mul ((hm0_d.add (hϑ_d.comp u hφ_d)).sub (hasFDerivAt_const (offset (A.a μ)) u))).congr_fderiv
        (by rw [hφ_d.fderiv]; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp)
    have hht_eq : fderiv ℝ (S.L μ ε).height u =
        ε • ((-e (A.a μ)) • ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (fderiv ℝ (G.ϑ_L μ) (φ u)).comp (fderiv ℝ φ u)) := hht_d.fderiv
    rw [hht_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1, mul_comm]
    have hinner : ‖(-e (A.a μ)) • ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (fderiv ℝ (G.ϑ_L μ) (φ u)).comp (fderiv ℝ φ u)‖ ≤ S.C_s1 := by
      have ht1 := norm_add_le
        ((-e (A.a μ)) • ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((fderiv ℝ (G.ϑ_L μ) (φ u)).comp (fderiv ℝ φ u))
      have hn_m0 : ‖(-e (A.a μ)) • ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤
          S.ctx.M_e * ((S.ctx.M_u + G.r_u + 3) / S.d_in_s) := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        exact mul_le_mul hc.2.1 h3_n (norm_nonneg _) S.ctx.hM_e.le
      have hn_ϑ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (G.L_b1 μ hμg (φ u) (div_pos hξ_pos G.hξ_L)) hφ_n (norm_nonneg _) (by linarith only [G.hγ]))
      rw [S.hC_s1_eq]
      have heq : S.ctx.M_e * ((S.ctx.M_u + G.r_u + 3) / S.d_in_s) +
          8 * G.γ * ((S.ctx.M_u + G.r_u + 3) / S.d_in_s + (1 / S.d_in_s + 2 * S.ctx.ξ_trap / (min G.ξ_L G.ξ_R * S.d_in_s))) =
          (S.ctx.M_e + 8 * G.γ) * (S.ctx.M_u + G.r_u + 3) / S.d_in_s +
            8 * G.γ * (1 / S.d_in_s + 2 * S.ctx.ξ_trap / (min G.ξ_L G.ξ_R * S.d_in_s)) := by ring
      linarith only [ht1, hn_m0, hn_ϑ, heq]
    have hle : S.C_s1 ≤ S.C_out := by rw [S.hC_out_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (hinner.trans hle) hε.1.le
  exact ⟨hht_cd, hht_bd, hd1_bd⟩

private lemma SheetCtx.R_d1 (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, ∀ u ∈ (S.p μ).right,
    ContDiffAt ℝ 1 (S.R μ ε).height u ∧ |(S.R μ ε).height u| ≤ S.C_out * ε ∧ ‖fderiv ℝ (S.R μ ε).height u‖ ≤ S.C_out * ε := by
  intro μ hμ ε hε u hu
  have hμt := ball_subset_ball S.hδ_t hμ
  have hμg := ball_subset_ball S.hδ_g hμ
  have hd_pos : 0 < u.1 := by linarith only [hu.1.1, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
  have hd_gt : S.d_in_s < u.1 := hu.1.1
  have hd_lt : u.1 < S.d_out_s := hu.1.2
  have hu1_ne : u.1 ≠ 0 := hd_pos.ne'
  have hξ_pos : 0 < ε / u.1 ^ 2 := div_pos hε.1 (sq_pos_of_pos hd_pos)
  have hξ_le : ε / u.1 ^ 2 ≤ S.ctx.ξ_trap := by
    have h1 : ε ≤ S.ctx.ξ_trap * (S.d_in_s / 2) ^ 2 := hε.2.le.trans S.hε_out_ξ
    have h2 : (S.d_in_s / 2) ^ 2 ≤ u.1 ^ 2 := by nlinarith only [hd_gt, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
    exact (div_le_iff₀ (sq_pos_of_pos hd_pos)).mpr (h1.trans (mul_le_mul_of_nonneg_left h2 S.ctx.hξ_trap.le))
  let φ : Plane → Three := fun v => (Real.log v.1, (ε / v.1 ^ 2) / G.ξ_R, v.2 / v.1)
  have hφ_cd : ContDiffAt ℝ 1 φ u := by
    have h1 : ContDiffAt ℝ 1 (fun v : Plane => Real.log v.1) u :=
      (Real.contDiffAt_log.mpr hd_pos.ne').comp u contDiffAt_fst
    have h2 : ContDiffAt ℝ 1 (fun v : Plane => (ε / v.1 ^ 2) / G.ξ_R) u :=
      ((contDiffAt_const (c := ε)).div (contDiffAt_fst.pow 2) (pow_ne_zero 2 hu1_ne)).div_const G.ξ_R
    have h3 : ContDiffAt ℝ 1 (fun v : Plane => v.2 / v.1) u :=
      contDiffAt_snd.div contDiffAt_fst hu1_ne
    exact h1.prodMk (h2.prodMk h3)
  have hϑ_at : ContDiffAt ℝ 1 (G.ϑ_R μ) (φ u) :=
    (G.R_cd μ hμg).contDiffAt
      ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds
        ⟨mem_univ _, div_pos hξ_pos G.hξ_R, mem_univ _⟩)
  have hcomp_cd : ContDiffAt ℝ 1 (fun v : Plane => G.ϑ_R μ (φ v)) u := hϑ_at.comp u hφ_cd
  have hm0_cd : ContDiffAt ℝ 1 (fun v : Plane => A.m0 μ (v.2 / v.1)) u :=
    contDiffAt_const.sub (contDiffAt_const.mul ((contDiffAt_snd.div contDiffAt_fst hu1_ne).sub contDiffAt_const))
  have hht_cd : ContDiffAt ℝ 1 (S.R μ ε).height u :=
    contDiffAt_const.mul ((hm0_cd.add hcomp_cd).sub contDiffAt_const)
  have hw_in := S.ctx.m_in_win true hμt hε.1 hd_pos (hd_lt.le.trans (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out])) hξ_le
    (hu.2.le.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win])))
  simp only [↓reduceIte, one_mul] at hw_in
  have hht_bd : |(S.R μ ε).height u| ≤ S.C_out * ε := by
    have hc := S.ctx.hcoeff μ hμt
    have hM_dist : |m_R A G μ u.1 (ε / u.1 ^ 2) (u.2 / u.1) - A.k_loc μ₀| < S.ctx.r_win := by
      have hw' := mem_ball.mp hw_in.1
      rw [Prod.dist_eq, Prod.dist_eq] at hw'
      have h3 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hw'
      rw [Real.dist_eq] at h3
      exact h3
    have ht := abs_sub (m_R A G μ u.1 (ε / u.1 ^ 2) (u.2 / u.1)) (offset (A.a μ))
    have ha := abs_add_le (m_R A G μ u.1 (ε / u.1 ^ 2) (u.2 / u.1) - A.k_loc μ₀) (A.k_loc μ₀)
    rw [sub_add_cancel] at ha
    have hm_abs : |m_R A G μ u.1 (ε / u.1 ^ 2) (u.2 / u.1) - offset (A.a μ)| ≤ S.C_s0 := by
      rw [S.hC_s0_eq]; rw [abs_of_pos S.hk₀] at ha
      linarith only [ht, ha, hM_dist, hc.2.2.1, S.hk₀]
    calc |(S.R μ ε).height u|
        = ε * |m_R A G μ u.1 (ε / u.1 ^ 2) (u.2 / u.1) - offset (A.a μ)| := by
            change |ε * _| = _; rw [abs_mul, abs_of_pos hε.1]
      _ ≤ ε * S.C_s0 := mul_le_mul_of_nonneg_left hm_abs hε.1.le
      _ ≤ S.C_out * ε := by
            have hle : S.C_s0 ≤ S.C_out := by rw [S.hC_out_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
            linarith only [mul_le_mul_of_nonneg_right hle hε.1.le]
  have hd1_bd : ‖fderiv ℝ (S.R μ ε).height u‖ ≤ S.C_out * ε := by
    have hc := S.ctx.hcoeff μ hμt
    have h1_d : HasFDerivAt (fun v : Plane => Real.log v.1)
        ((u.1⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
      ((Real.hasDerivAt_log hd_pos.ne').comp_hasFDerivAt u (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
        (by apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp)
    have h2_d : HasFDerivAt (fun v : Plane => (ε / v.1 ^ 2) / G.ξ_R)
        ((-2 * ε / (G.ξ_R * u.1 ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ) u := by
      have hsq : HasDerivAt (fun t : ℝ => (ε / t ^ 2) / G.ξ_R) (-2 * ε / (G.ξ_R * u.1 ^ 3)) u.1 := by
        have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u.1) u.1 := by
          simpa using hasDerivAt_pow 2 u.1
        exact ((hasDerivAt_const u.1 ε).div hd (pow_ne_zero 2 hu1_ne) |>.div_const G.ξ_R).congr_deriv
          (by field_simp [hu1_ne, G.hξ_R.ne']; ring)
      exact hsq.comp_hasFDerivAt u (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h3_d : HasFDerivAt (fun v : Plane => v.2 / v.1)
        ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
      have hinv := (hasDerivAt_inv hu1_ne).comp_hasFDerivAt u (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hmul := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := u)).mul hinv
      exact (hmul.congr_of_eventuallyEq (Eventually.of_forall fun v => by simp [div_eq_mul_inv])).congr_fderiv
        (by apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; field_simp [hu1_ne])
    have hu_r_bd : |u.2 / u.1| ≤ S.ctx.M_u + G.r_u + 1 := by
      have ha := abs_add_le (u.2 / u.1 - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at ha
      linarith only [ha, hu.2, S.ctx.hr_trap_u, S.ctx.hr_u_win_G, G.hr_u, hc.1]
    have h3_n : ‖(-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤
        (S.ctx.M_u + G.r_u + 3) / S.d_in_s := by
      have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp [Prod.norm_def])
      have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp [Prod.norm_def])
      have hn1 : |-(u.2 / u.1 ^ 2)| ≤ (S.ctx.M_u + G.r_u + 1) / S.d_in_s := by
        rw [abs_neg, show u.2 / u.1 ^ 2 = (u.2 / u.1) / u.1 by field_simp [hu1_ne], abs_div, abs_of_pos hd_pos]
        exact div_le_div₀ (by have := S.ctx.hM_u; have := G.hr_u; positivity) hu_r_bd (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]) hd_gt.le
      have hn2 : |u.1⁻¹| ≤ 1 / S.d_in_s := by
        rw [abs_inv, abs_of_pos hd_pos, one_div]; exact inv_anti₀ (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]) hd_gt.le
      calc _ ≤ |-(u.2 / u.1 ^ 2)| * 1 + |u.1⁻¹| * 1 := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hfst (abs_nonneg _)
            · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hsnd (abs_nonneg _)
        _ ≤ (S.ctx.M_u + G.r_u + 1) / S.d_in_s + 1 / S.d_in_s := by linarith only [hn1, hn2]
        _ ≤ (S.ctx.M_u + G.r_u + 3) / S.d_in_s := by
            have : (1 : ℝ) / S.d_in_s ≤ 2 / S.d_in_s := div_le_div_of_nonneg_right (by norm_num) (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]).le
            linarith only [this, show (S.ctx.M_u + G.r_u + 1) / S.d_in_s + 2 / S.d_in_s = (S.ctx.M_u + G.r_u + 3) / S.d_in_s by ring]
    have h1_n : ‖(u.1⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 / S.d_in_s := by
      have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp [Prod.norm_def])
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos, one_div]
      exact (mul_le_of_le_one_right (inv_nonneg.mpr hd_pos.le) hfst).trans (inv_anti₀ (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]) hd_gt.le)
    have h2_n : ‖(-2 * ε / (G.ξ_R * u.1 ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 2 * S.ctx.ξ_trap / (min G.ξ_L G.ξ_R * S.d_in_s) := by
      have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp [Prod.norm_def])
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_right (abs_nonneg _) hfst).trans ?_
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε.1,
          abs_mul, abs_of_pos G.hξ_R, abs_pow, abs_of_pos hd_pos]
      have heq : 2 * ε / (G.ξ_R * u.1 ^ 3) = 2 * (ε / u.1 ^ 2) / (G.ξ_R * u.1) := by
        field_simp [G.hξ_R.ne', hd_pos.ne']
      rw [heq]
      exact div_le_div₀ (by have := S.ctx.hξ_trap; positivity) (by linarith only [hξ_le])
        (mul_pos (lt_min G.hξ_L G.hξ_R) (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]))
        (mul_le_mul (min_le_right _ _) hd_gt.le (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]).le G.hξ_R.le)
    have hφ_d := h1_d.prodMk (h2_d.prodMk h3_d)
    have hφ_n : ‖fderiv ℝ φ u‖ ≤ (S.ctx.M_u + G.r_u + 3) / S.d_in_s + (1 / S.d_in_s + 2 * S.ctx.ξ_trap / (min G.ξ_L G.ξ_R * S.d_in_s)) := by
      rw [hφ_d.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by have := S.ctx.hM_u; have := G.hr_u; have := S.ctx.hξ_trap; have := lt_min G.hξ_L G.hξ_R; have := (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]); positivity) fun v => ?_
      have h1v := ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h1_n (norm_nonneg v)))
      have h2v := ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h2_n (norm_nonneg v)))
      have h3v := ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h3_n (norm_nonneg v)))
      have hn : ‖((u.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (((-2 * ε / (G.ξ_R * u.1 ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ))) v‖ ≤
          max (1 / S.d_in_s) (max (2 * S.ctx.ξ_trap / (min G.ξ_L G.ξ_R * S.d_in_s)) ((S.ctx.M_u + G.r_u + 3) / S.d_in_s)) * ‖v‖ := by
        simp only [ContinuousLinearMap.prod_apply, Prod.norm_def]
        exact max_le (h1v.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)))
          (max_le (h2v.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg v)))
            (h3v.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg v))))
      refine hn.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      have hp1 : 0 ≤ 1 / S.d_in_s := by have := (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]); positivity
      have hp2 : 0 ≤ 2 * S.ctx.ξ_trap / (min G.ξ_L G.ξ_R * S.d_in_s) := by have := S.ctx.hξ_trap; have := lt_min G.hξ_L G.hξ_R; have := (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]); positivity
      have hp3 : 0 ≤ (S.ctx.M_u + G.r_u + 3) / S.d_in_s := by have := S.ctx.hM_u; have := G.hr_u; have := (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]); positivity
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    have hm0_d : HasFDerivAt (fun v : Plane => A.m0 μ (v.2 / v.1))
        ((-e (A.a μ)) • ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ)) u :=
      ((hasFDerivAt_const (A.k_loc μ) u).sub
        ((hasFDerivAt_const (e (A.a μ)) u).mul (h3_d.sub (hasFDerivAt_const (A.u0 μ) u)))).congr_fderiv
        (by apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring)
    have hϑ_d := (hϑ_at.differentiableAt (by norm_num)).hasFDerivAt
    have hht_d : HasFDerivAt (S.R μ ε).height
        (ε • ((-e (A.a μ)) • ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (fderiv ℝ (G.ϑ_R μ) (φ u)).comp (fderiv ℝ φ u))) u :=
      ((hasFDerivAt_const ε u).mul ((hm0_d.add (hϑ_d.comp u hφ_d)).sub (hasFDerivAt_const (offset (A.a μ)) u))).congr_fderiv
        (by rw [hφ_d.fderiv]; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp)
    have hht_eq : fderiv ℝ (S.R μ ε).height u =
        ε • ((-e (A.a μ)) • ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (fderiv ℝ (G.ϑ_R μ) (φ u)).comp (fderiv ℝ φ u)) := hht_d.fderiv
    rw [hht_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hε.1, mul_comm]
    have hinner : ‖(-e (A.a μ)) • ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (fderiv ℝ (G.ϑ_R μ) (φ u)).comp (fderiv ℝ φ u)‖ ≤ S.C_s1 := by
      have ht1 := norm_add_le
        ((-e (A.a μ)) • ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((fderiv ℝ (G.ϑ_R μ) (φ u)).comp (fderiv ℝ φ u))
      have hn_m0 : ‖(-e (A.a μ)) • ((-(u.2 / u.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (u.1⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤
          S.ctx.M_e * ((S.ctx.M_u + G.r_u + 3) / S.d_in_s) := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        exact mul_le_mul hc.2.1 h3_n (norm_nonneg _) S.ctx.hM_e.le
      have hn_ϑ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (G.R_b1 μ hμg (φ u) (div_pos hξ_pos G.hξ_R)) hφ_n (norm_nonneg _) (by linarith only [G.hγ]))
      rw [S.hC_s1_eq]
      have heq : S.ctx.M_e * ((S.ctx.M_u + G.r_u + 3) / S.d_in_s) +
          8 * G.γ * ((S.ctx.M_u + G.r_u + 3) / S.d_in_s + (1 / S.d_in_s + 2 * S.ctx.ξ_trap / (min G.ξ_L G.ξ_R * S.d_in_s))) =
          (S.ctx.M_e + 8 * G.γ) * (S.ctx.M_u + G.r_u + 3) / S.d_in_s +
            8 * G.γ * (1 / S.d_in_s + 2 * S.ctx.ξ_trap / (min G.ξ_L G.ξ_R * S.d_in_s)) := by ring
      linarith only [ht1, hn_m0, hn_ϑ, heq]
    have hle : S.C_s1 ≤ S.C_out := by rw [S.hC_out_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (hinner.trans hle) hε.1.le
  exact ⟨hht_cd, hht_bd, hd1_bd⟩
-- Openness of windows and inclusion into `ball (0,0,k₀) r_win`.

private lemma SheetCtx.wind_L_open (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, IsOpen (S.L μ ε).window := by
  intro μ hμ ε hε
  have hμa := ball_subset_ball S.hδ_a hμ
  have hbox_o : IsOpen (A.a μ).s.box := by rw [A.box_eq μ hμa]; exact isOpen_ball
  have htoH_c : Continuous (toHeight (A.a μ) ε) :=
    continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
      ((((continuous_fst.comp continuous_snd).add ((continuous_fst.pow 2).div_const 2)).div_const ε).add continuous_const))
  have h1 : IsOpen {q ∈ (A.a μ).s.box |
      let w := toHeight (A.a μ) ε q
      w.1 ∈ Ioo (-S.d_out_s) (-Real.sqrt ε * S.C.T_cut) ∧ |w.2.1 / w.1 - A.u0 μ| < S.ctx.r_u_win ∧
      |w.2.2 - A.k_loc μ₀| < S.ctx.r_M_win} := by
    have hne : ∀ q : Three, (toHeight (A.a μ) ε q).1 < -Real.sqrt ε * S.C.T_cut → (toHeight (A.a μ) ε q).1 ≠ 0 :=
      fun q hlt => by have := mul_pos (Real.sqrt_pos.mpr hε.1) (by linarith only [S.C.hT_cut_pos] : 0 < S.C.T_cut); linarith only [hlt, this]
    have ho1 : IsOpen {q : Three | (toHeight (A.a μ) ε q).1 ∈ Ioo (-S.d_out_s) (-Real.sqrt ε * S.C.T_cut)} :=
      isOpen_Ioo.preimage (continuous_fst.comp htoH_c)
    have ho3 : IsOpen {q : Three | |(toHeight (A.a μ) ε q).2.2 - A.k_loc μ₀| < S.ctx.r_M_win} :=
      isOpen_Iio.preimage ((((continuous_snd.comp (continuous_snd.comp htoH_c)).sub continuous_const)).abs)
    have ho2 : IsOpen {q : Three | (toHeight (A.a μ) ε q).1 ∈ Ioo (-S.d_out_s) (-Real.sqrt ε * S.C.T_cut) ∧
        |(toHeight (A.a μ) ε q).2.1 / (toHeight (A.a μ) ε q).1 - A.u0 μ| < S.ctx.r_u_win} := by
      rw [isOpen_iff_mem_nhds]; rintro q ⟨hq1, hq2⟩
      have hc_div : ContinuousAt (fun x : Three => |(toHeight (A.a μ) ε x).2.1 / (toHeight (A.a μ) ε x).1 - A.u0 μ|) q :=
        ((((continuous_fst.comp (continuous_snd.comp htoH_c)).continuousAt.div
          (continuous_fst.comp htoH_c).continuousAt (hne q hq1.2)).sub continuousAt_const)).abs
      exact Filter.inter_mem (ho1.mem_nhds hq1) (hc_div.eventually (gt_mem_nhds hq2))
    have hset : {q ∈ (A.a μ).s.box |
        let w := toHeight (A.a μ) ε q
        w.1 ∈ Ioo (-S.d_out_s) (-Real.sqrt ε * S.C.T_cut) ∧ |w.2.1 / w.1 - A.u0 μ| < S.ctx.r_u_win ∧
        |w.2.2 - A.k_loc μ₀| < S.ctx.r_M_win} =
        ((A.a μ).s.box ∩ {q | (toHeight (A.a μ) ε q).1 ∈ Ioo (-S.d_out_s) (-Real.sqrt ε * S.C.T_cut) ∧
          |(toHeight (A.a μ) ε q).2.1 / (toHeight (A.a μ) ε q).1 - A.u0 μ| < S.ctx.r_u_win}) ∩
        {q | |(toHeight (A.a μ) ε q).2.2 - A.k_loc μ₀| < S.ctx.r_M_win} := by
      ext q; exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
    rw [hset]; exact (hbox_o.inter ho2).inter ho3
  have h2 : IsOpen {q ∈ (A.a μ).s.box |
      let w := toHeight (A.a μ) ε q
      w.1 ∈ Ioo (-Real.sqrt ε * (S.C.T_cut + 1 / 2)) S.d_out_s ∧ |w.2.1| < S.ctx.r_z_win ∧
      |w.2.2 - A.k_loc μ₀| < S.ctx.r_M_win} := by
    have ho1 : IsOpen {q : Three | (toHeight (A.a μ) ε q).1 ∈ Ioo (-Real.sqrt ε * (S.C.T_cut + 1 / 2)) S.d_out_s} :=
      isOpen_Ioo.preimage (continuous_fst.comp htoH_c)
    have ho2 : IsOpen {q : Three | |(toHeight (A.a μ) ε q).2.1| < S.ctx.r_z_win} :=
      isOpen_Iio.preimage (continuous_fst.comp (continuous_snd.comp htoH_c)).abs
    have ho3 : IsOpen {q : Three | |(toHeight (A.a μ) ε q).2.2 - A.k_loc μ₀| < S.ctx.r_M_win} :=
      isOpen_Iio.preimage (((continuous_snd.comp (continuous_snd.comp htoH_c)).sub continuous_const)).abs
    have hset : {q ∈ (A.a μ).s.box |
        let w := toHeight (A.a μ) ε q
        w.1 ∈ Ioo (-Real.sqrt ε * (S.C.T_cut + 1 / 2)) S.d_out_s ∧ |w.2.1| < S.ctx.r_z_win ∧
        |w.2.2 - A.k_loc μ₀| < S.ctx.r_M_win} =
        ((A.a μ).s.box ∩ {q | (toHeight (A.a μ) ε q).1 ∈ Ioo (-Real.sqrt ε * (S.C.T_cut + 1 / 2)) S.d_out_s}) ∩
        ({q | |(toHeight (A.a μ) ε q).2.1| < S.ctx.r_z_win} ∩
         {q | |(toHeight (A.a μ) ε q).2.2 - A.k_loc μ₀| < S.ctx.r_M_win}) := by
      ext q; exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
    rw [hset]; exact (hbox_o.inter ho1).inter (ho2.inter ho3)
  exact h1.union h2

private lemma SheetCtx.wind_R_open (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, IsOpen (S.R μ ε).window := by
  intro μ hμ ε hε
  have hμa := ball_subset_ball S.hδ_a hμ
  have hbox_o : IsOpen (A.a μ).s.box := by rw [A.box_eq μ hμa]; exact isOpen_ball
  have htoH_c : Continuous (toHeight (A.a μ) ε) :=
    continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
      ((((continuous_fst.comp continuous_snd).add ((continuous_fst.pow 2).div_const 2)).div_const ε).add continuous_const))
  have h1 : IsOpen {q ∈ (A.a μ).s.box |
      let w := toHeight (A.a μ) ε q
      w.1 ∈ Ioo (Real.sqrt ε * S.C.T_cut) S.d_out_s ∧ |w.2.1 / w.1 - A.u0 μ| < S.ctx.r_u_win ∧
      |w.2.2 - A.k_loc μ₀| < S.ctx.r_M_win} := by
    have hne : ∀ q : Three, Real.sqrt ε * S.C.T_cut < (toHeight (A.a μ) ε q).1 → (toHeight (A.a μ) ε q).1 ≠ 0 :=
      fun q hgt => by have := mul_pos (Real.sqrt_pos.mpr hε.1) (by linarith only [S.C.hT_cut_pos] : 0 < S.C.T_cut); linarith only [hgt, this]
    have ho1 : IsOpen {q : Three | (toHeight (A.a μ) ε q).1 ∈ Ioo (Real.sqrt ε * S.C.T_cut) S.d_out_s} :=
      isOpen_Ioo.preimage (continuous_fst.comp htoH_c)
    have ho3 : IsOpen {q : Three | |(toHeight (A.a μ) ε q).2.2 - A.k_loc μ₀| < S.ctx.r_M_win} :=
      isOpen_Iio.preimage ((((continuous_snd.comp (continuous_snd.comp htoH_c)).sub continuous_const)).abs)
    have ho2 : IsOpen {q : Three | (toHeight (A.a μ) ε q).1 ∈ Ioo (Real.sqrt ε * S.C.T_cut) S.d_out_s ∧
        |(toHeight (A.a μ) ε q).2.1 / (toHeight (A.a μ) ε q).1 - A.u0 μ| < S.ctx.r_u_win} := by
      rw [isOpen_iff_mem_nhds]; rintro q ⟨hq1, hq2⟩
      have hc_div : ContinuousAt (fun x : Three => |(toHeight (A.a μ) ε x).2.1 / (toHeight (A.a μ) ε x).1 - A.u0 μ|) q :=
        ((((continuous_fst.comp (continuous_snd.comp htoH_c)).continuousAt.div
          (continuous_fst.comp htoH_c).continuousAt (hne q hq1.1)).sub continuousAt_const)).abs
      exact Filter.inter_mem (ho1.mem_nhds hq1) (hc_div.eventually (gt_mem_nhds hq2))
    have hset : {q ∈ (A.a μ).s.box |
        let w := toHeight (A.a μ) ε q
        w.1 ∈ Ioo (Real.sqrt ε * S.C.T_cut) S.d_out_s ∧ |w.2.1 / w.1 - A.u0 μ| < S.ctx.r_u_win ∧
        |w.2.2 - A.k_loc μ₀| < S.ctx.r_M_win} =
        ((A.a μ).s.box ∩ {q | (toHeight (A.a μ) ε q).1 ∈ Ioo (Real.sqrt ε * S.C.T_cut) S.d_out_s ∧
          |(toHeight (A.a μ) ε q).2.1 / (toHeight (A.a μ) ε q).1 - A.u0 μ| < S.ctx.r_u_win}) ∩
        {q | |(toHeight (A.a μ) ε q).2.2 - A.k_loc μ₀| < S.ctx.r_M_win} := by
      ext q; exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
    rw [hset]; exact (hbox_o.inter ho2).inter ho3
  have h2 : IsOpen {q ∈ (A.a μ).s.box |
      let w := toHeight (A.a μ) ε q
      w.1 ∈ Ioo (-S.d_out_s) (Real.sqrt ε * (S.C.T_cut + 1 / 2)) ∧ |w.2.1| < S.ctx.r_z_win ∧
      |w.2.2 - A.k_loc μ₀| < S.ctx.r_M_win} := by
    have ho1 : IsOpen {q : Three | (toHeight (A.a μ) ε q).1 ∈ Ioo (-S.d_out_s) (Real.sqrt ε * (S.C.T_cut + 1 / 2))} :=
      isOpen_Ioo.preimage (continuous_fst.comp htoH_c)
    have ho2 : IsOpen {q : Three | |(toHeight (A.a μ) ε q).2.1| < S.ctx.r_z_win} :=
      isOpen_Iio.preimage (continuous_fst.comp (continuous_snd.comp htoH_c)).abs
    have ho3 : IsOpen {q : Three | |(toHeight (A.a μ) ε q).2.2 - A.k_loc μ₀| < S.ctx.r_M_win} :=
      isOpen_Iio.preimage (((continuous_snd.comp (continuous_snd.comp htoH_c)).sub continuous_const)).abs
    have hset : {q ∈ (A.a μ).s.box |
        let w := toHeight (A.a μ) ε q
        w.1 ∈ Ioo (-S.d_out_s) (Real.sqrt ε * (S.C.T_cut + 1 / 2)) ∧ |w.2.1| < S.ctx.r_z_win ∧
        |w.2.2 - A.k_loc μ₀| < S.ctx.r_M_win} =
        ((A.a μ).s.box ∩ {q | (toHeight (A.a μ) ε q).1 ∈ Ioo (-S.d_out_s) (Real.sqrt ε * (S.C.T_cut + 1 / 2))}) ∩
        ({q | |(toHeight (A.a μ) ε q).2.1| < S.ctx.r_z_win} ∩
         {q | |(toHeight (A.a μ) ε q).2.2 - A.k_loc μ₀| < S.ctx.r_M_win}) := by
      ext q; exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
    rw [hset]; exact (hbox_o.inter ho1).inter (ho2.inter ho3)
  exact h1.union h2

private lemma SheetCtx.wind_sub_box_L (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, ∀ q ∈ (S.L μ ε).window,
    toHeight (A.a μ) ε q ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.ctx.r_win := by
  intro μ hμ ε hε q hq
  have hc := S.ctx.hcoeff μ (ball_subset_ball S.hδ_t hμ)
  rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
  rcases hq with ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩
  · have hxa : |(toHeight (A.a μ) ε q).1| < S.d_out_s := by
      have hneg : (toHeight (A.a μ) ε q).1 < 0 := by
        have := mul_pos (Real.sqrt_pos.mpr hε.1) (by linarith only [S.C.hT_cut_pos] : 0 < S.C.T_cut); linarith only [h1.2, this]
      rw [abs_of_neg hneg]; linarith only [h1.1]
    have hza : |(toHeight (A.a μ) ε q).2.1| < S.ctx.r_win := by
      have hne : (toHeight (A.a μ) ε q).1 ≠ 0 := fun h0 => by
        rw [h0, abs_zero] at hxa
        have := mul_pos (Real.sqrt_pos.mpr hε.1) (by linarith only [S.C.hT_cut_pos] : 0 < S.C.T_cut)
        linarith only [h1.2, h0, this]
      have hu_bd : |(toHeight (A.a μ) ε q).2.1 / (toHeight (A.a μ) ε q).1| ≤ S.ctx.M_u + G.r_u + 1 := by
        have ha := abs_add_le ((toHeight (A.a μ) ε q).2.1 / (toHeight (A.a μ) ε q).1 - A.u0 μ) (A.u0 μ)
        rw [sub_add_cancel] at ha
        linarith only [ha, h2, S.ctx.hr_u_win_G, G.hr_u, hc.1]
      have hmul : |(toHeight (A.a μ) ε q).2.1| = |(toHeight (A.a μ) ε q).1| * |(toHeight (A.a μ) ε q).2.1 / (toHeight (A.a μ) ε q).1| := by
        rw [← abs_mul, mul_div_cancel₀ _ hne]
      rw [hmul]
      have hm := mul_le_mul hxa.le hu_bd (abs_nonneg _) (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out] : 0 ≤ S.d_out_s)
      have hle_d : S.d_out_s ≤ S.ctx.d_out := by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]
      have hm' := mul_le_mul_of_nonneg_right hle_d (by linarith only [S.ctx.hM_u, G.hr_u] : 0 ≤ S.ctx.M_u + G.r_u + 1)
      linarith only [hm, hm', S.ctx.hd_out_rwin, S.ctx.hr_win]
    have hd_le_r : S.d_out_s ≤ S.ctx.r_win := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith only [S.ctx.hM_u, G.hr_u] : (1 : ℝ) ≤ S.ctx.M_u + G.r_u + 1) (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out] : 0 ≤ S.d_out_s)
      have hle_d : S.d_out_s ≤ S.ctx.d_out := by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]
      have hm' := mul_le_mul_of_nonneg_right hle_d (by linarith only [S.ctx.hM_u, G.hr_u] : 0 ≤ S.ctx.M_u + G.r_u + 1)
      linarith only [h1, hm', S.ctx.hd_out_rwin, S.ctx.hr_win]
    exact max_lt (by rw [Real.dist_eq, sub_zero]; exact hxa.trans_le hd_le_r)
      (max_lt (by rw [Real.dist_eq, sub_zero]; exact hza)
        (by rw [Real.dist_eq]; exact h3.trans_le (by rw [S.ctx.hr_win_eq.2]; linarith only [S.ctx.hr_win])))
  · have hxa : |(toHeight (A.a μ) ε q).1| < S.d_out_s := by
      rw [abs_lt]; refine ⟨?_, h1.2⟩
      have hct : Real.sqrt ε * (S.C.T_cut + 1 / 2) ≤ S.d_out_s := by
        have hd_in_eq' : S.d_in_s = S.d_out_s / 2 := (show S.d_in_s = S.d_out_s / 2 by dsimp [SheetCtx.d_in_s, SheetCtx.d_out_s]; ring)
        have h1' : Real.sqrt ε * (S.C.T_cut + 1 / 2) ≤ S.h_out * (S.C.T_cut + 2) :=
          mul_le_mul ((Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le))
            (by linarith only []) (by linarith only [S.C.hT_cut_pos]) S.hh_out.le
        linarith only [h1', S.hsmall_CT, hd_in_eq', S.ctx.hd_out, (show S.d_in_s = S.ctx.d_out / 4 from rfl), (show S.d_out_s = S.ctx.d_out / 2 from rfl)]
      linarith only [h1.1, hct]
    have hd_le_r : S.d_out_s ≤ S.ctx.r_win := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith only [S.ctx.hM_u, G.hr_u] : (1 : ℝ) ≤ S.ctx.M_u + G.r_u + 1) (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out] : 0 ≤ S.d_out_s)
      have hle_d : S.d_out_s ≤ S.ctx.d_out := by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]
      have hm' := mul_le_mul_of_nonneg_right hle_d (by linarith only [S.ctx.hM_u, G.hr_u] : 0 ≤ S.ctx.M_u + G.r_u + 1)
      linarith only [h1, hm', S.ctx.hd_out_rwin, S.ctx.hr_win]
    exact max_lt (by rw [Real.dist_eq, sub_zero]; exact hxa.trans_le hd_le_r)
      (max_lt (by rw [Real.dist_eq, sub_zero]; exact h2.trans_le (by rw [S.ctx.hr_win_eq.1]; linarith only [S.ctx.hr_win]))
        (by rw [Real.dist_eq]; exact h3.trans_le (by rw [S.ctx.hr_win_eq.2]; linarith only [S.ctx.hr_win])))

private lemma SheetCtx.wind_sub_box_R (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, ∀ q ∈ (S.R μ ε).window,
    toHeight (A.a μ) ε q ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.ctx.r_win := by
  intro μ hμ ε hε q hq
  have hc := S.ctx.hcoeff μ (ball_subset_ball S.hδ_t hμ)
  rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
  rcases hq with ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩
  · have hpos : 0 < (toHeight (A.a μ) ε q).1 :=
      lt_trans (mul_pos (Real.sqrt_pos.mpr hε.1) (by linarith only [S.C.hT_cut_pos] : 0 < S.C.T_cut)) h1.1
    have hxa : |(toHeight (A.a μ) ε q).1| < S.d_out_s := by rw [abs_of_pos hpos]; exact h1.2
    have hza : |(toHeight (A.a μ) ε q).2.1| < S.ctx.r_win := by
      have hu_bd : |(toHeight (A.a μ) ε q).2.1 / (toHeight (A.a μ) ε q).1| ≤ S.ctx.M_u + G.r_u + 1 := by
        have ha := abs_add_le ((toHeight (A.a μ) ε q).2.1 / (toHeight (A.a μ) ε q).1 - A.u0 μ) (A.u0 μ)
        rw [sub_add_cancel] at ha
        linarith only [ha, h2, S.ctx.hr_u_win_G, G.hr_u, hc.1]
      have hmul : |(toHeight (A.a μ) ε q).2.1| = |(toHeight (A.a μ) ε q).1| * |(toHeight (A.a μ) ε q).2.1 / (toHeight (A.a μ) ε q).1| := by
        rw [← abs_mul, mul_div_cancel₀ _ hpos.ne']
      rw [hmul]
      have hm := mul_le_mul hxa.le hu_bd (abs_nonneg _) (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out] : 0 ≤ S.d_out_s)
      have hle_d : S.d_out_s ≤ S.ctx.d_out := by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]
      have hm' := mul_le_mul_of_nonneg_right hle_d (by linarith only [S.ctx.hM_u, G.hr_u] : 0 ≤ S.ctx.M_u + G.r_u + 1)
      linarith only [hm, hm', S.ctx.hd_out_rwin, S.ctx.hr_win]
    have hd_le_r : S.d_out_s ≤ S.ctx.r_win := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith only [S.ctx.hM_u, G.hr_u] : (1 : ℝ) ≤ S.ctx.M_u + G.r_u + 1) (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out] : 0 ≤ S.d_out_s)
      have hle_d : S.d_out_s ≤ S.ctx.d_out := by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]
      have hm' := mul_le_mul_of_nonneg_right hle_d (by linarith only [S.ctx.hM_u, G.hr_u] : 0 ≤ S.ctx.M_u + G.r_u + 1)
      linarith only [h1, hm', S.ctx.hd_out_rwin, S.ctx.hr_win]
    exact max_lt (by rw [Real.dist_eq, sub_zero]; exact hxa.trans_le hd_le_r)
      (max_lt (by rw [Real.dist_eq, sub_zero]; exact hza)
        (by rw [Real.dist_eq]; exact h3.trans_le (by rw [S.ctx.hr_win_eq.2]; linarith only [S.ctx.hr_win])))
  · have hxa : |(toHeight (A.a μ) ε q).1| < S.d_out_s := by
      rw [abs_lt]; refine ⟨h1.1, ?_⟩
      have hct : Real.sqrt ε * (S.C.T_cut + 1 / 2) ≤ S.d_out_s := by
        have hd_in_eq' : S.d_in_s = S.d_out_s / 2 := (show S.d_in_s = S.d_out_s / 2 by dsimp [SheetCtx.d_in_s, SheetCtx.d_out_s]; ring)
        have h1' : Real.sqrt ε * (S.C.T_cut + 1 / 2) ≤ S.h_out * (S.C.T_cut + 2) :=
          mul_le_mul ((Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le))
            (by linarith only []) (by linarith only [S.C.hT_cut_pos]) S.hh_out.le
        linarith only [h1', S.hsmall_CT, hd_in_eq', S.ctx.hd_out, (show S.d_in_s = S.ctx.d_out / 4 from rfl), (show S.d_out_s = S.ctx.d_out / 2 from rfl)]
      linarith only [h1.2, hct]
    have hd_le_r : S.d_out_s ≤ S.ctx.r_win := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith only [S.ctx.hM_u, G.hr_u] : (1 : ℝ) ≤ S.ctx.M_u + G.r_u + 1) (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out] : 0 ≤ S.d_out_s)
      have hle_d : S.d_out_s ≤ S.ctx.d_out := by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]
      have hm' := mul_le_mul_of_nonneg_right hle_d (by linarith only [S.ctx.hM_u, G.hr_u] : 0 ≤ S.ctx.M_u + G.r_u + 1)
      linarith only [h1, hm', S.ctx.hd_out_rwin, S.ctx.hr_win]
    exact max_lt (by rw [Real.dist_eq, sub_zero]; exact hxa.trans_le hd_le_r)
      (max_lt (by rw [Real.dist_eq, sub_zero]; exact h2.trans_le (by rw [S.ctx.hr_win_eq.1]; linarith only [S.ctx.hr_win]))
        (by rw [Real.dist_eq]; exact h3.trans_le (by rw [S.ctx.hr_win_eq.2]; linarith only [S.ctx.hr_win])))
-- Exact inward step formulas on `L` and `R`.

private lemma SheetCtx.exact_on_L (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, ∀ d_v ∈ Ioc (0 : ℝ) S.d_out_s,
    ∀ u, |u - A.u0 μ| ≤ S.ctx.r_u_win → ε / d_v ^ 2 ≤ S.ctx.ξ_trap →
      let w := (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u)
      fromHeight (A.a μ) ε w ∈ (A.a μ).s.box →
      let y : Three := (Real.log d_v, (ε / d_v ^ 2) / G.ξ_L, u)
      let y' := y + d_v • G.E_L.B μ y (G.ϑ_L μ y)
      let d' := Real.exp y'.1
      d' ∈ Ioc (0 : ℝ) d_v ∧
      A.Fh μ ε w = (-d', -d' * y'.2.2, m_L A G μ d' (ε / d' ^ 2) y'.2.2) := by
  dsimp only; intro μ hμ ε hε d_v hd u hu hξ _
  have hμg := ball_subset_ball S.hδ_g hμ
  have hE : (ε / d_v ^ 2) / G.ξ_L ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (div_pos hε.1 (sq_pos_of_pos hd.1)) G.hξ_L,
     (div_lt_one G.hξ_L).mpr (lt_of_le_of_lt (hξ.trans S.ctx.hξ_trap_L) (by linarith only [G.hξ_L]))⟩
  have hu_r : u ∈ Icc (A.u0 μ - G.r_u / 2) (A.u0 μ + G.r_u / 2) := by
    have := abs_le.mp (hu.trans S.ctx.hr_u_win_G); exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hEx := G.L_exact μ hμg (Real.log d_v, (ε / d_v ^ 2) / G.ξ_L, u)
    (Real.log_le_log hd.1 (by dsimp [SheetCtx.d_out_s] at *; linarith only [hd.2, S.ctx.hd_out_g, G.hd₀, S.ctx.hd_out])) hE hu_r
  have hd_eq : Real.exp (Real.log d_v) = d_v := Real.exp_log hd.1
  have hε_eq : Real.exp (Real.log d_v) ^ 2 * (G.ξ_L * ((ε / d_v ^ 2) / G.ξ_L)) = ε := by
    rw [hd_eq, mul_div_cancel₀ _ G.hξ_L.ne']; field_simp [hd.1.ne']
  have hd'_le : Real.exp ((Real.log d_v, (ε / d_v ^ 2) / G.ξ_L, u) +
      d_v • G.E_L.B μ (Real.log d_v, (ε / d_v ^ 2) / G.ξ_L, u) (G.ϑ_L μ (Real.log d_v, (ε / d_v ^ 2) / G.ξ_L, u))).1 ≤ d_v := by
    have := hEx.2.1.2; rw [hd_eq] at this; exact this
  refine ⟨⟨Real.exp_pos _, hd'_le⟩, ?_⟩
  have hf := hEx.2.2.2.2; rw [hε_eq, hd_eq] at hf
  have hE' := hEx.2.2.1; rw [hε_eq, hd_eq] at hE'
  let y' := (Real.log d_v, (ε / d_v ^ 2) / G.ξ_L, u) +
    d_v • G.E_L.B μ (Real.log d_v, (ε / d_v ^ 2) / G.ξ_L, u) (G.ϑ_L μ (Real.log d_v, (ε / d_v ^ 2) / G.ξ_L, u))
  have hy'_eq : y' = (Real.log (Real.exp y'.1), (ε / Real.exp y'.1 ^ 2) / G.ξ_L, y'.2.2) :=
    Prod.ext (Real.log_exp y'.1).symm (Prod.ext (by change y'.2.1 = ε / (G.ξ_L * Real.exp y'.1 ^ 2) at hE'; rw [hE']; field_simp [G.hξ_L.ne', (Real.exp_pos y'.1).ne']) rfl)
  have hRHS_eq : (-Real.exp y'.1, -Real.exp y'.1 * y'.2.2, m_L A G μ (Real.exp y'.1) (ε / Real.exp y'.1 ^ 2) y'.2.2) =
      (-Real.exp y'.1, -Real.exp y'.1 * y'.2.2, A.m0 μ y'.2.2 + G.ϑ_L μ y') := by
    dsimp only [m_L]; rw [← hy'_eq]
  rw [hRHS_eq]; exact hf

private lemma SheetCtx.exact_on_R (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, ∀ d_v ∈ Ioc (0 : ℝ) S.d_out_s,
    ∀ u, |u - A.u0 μ| ≤ S.ctx.r_u_win → ε / d_v ^ 2 ≤ S.ctx.ξ_trap →
      let w := (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u)
      fromHeight (A.a μ) ε w ∈ (A.a μ).s.box →
      let y : Three := (Real.log d_v, (ε / d_v ^ 2) / G.ξ_R, u)
      let y' := y + d_v • G.E_R.B μ y (G.ϑ_R μ y)
      let d' := Real.exp y'.1
      d' ∈ Ioc (0 : ℝ) d_v ∧
      I.Gh μ ε w = (d', d' * y'.2.2, m_R A G μ d' (ε / d' ^ 2) y'.2.2) := by
  dsimp only; intro μ hμ ε hε d_v hd u hu hξ _
  have hμg := ball_subset_ball S.hδ_g hμ
  have hE : (ε / d_v ^ 2) / G.ξ_R ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (div_pos hε.1 (sq_pos_of_pos hd.1)) G.hξ_R,
     (div_lt_one G.hξ_R).mpr (lt_of_le_of_lt (hξ.trans S.ctx.hξ_trap_R) (by linarith only [G.hξ_R]))⟩
  have hu_r : u ∈ Icc (A.u0 μ - G.r_u / 2) (A.u0 μ + G.r_u / 2) := by
    have := abs_le.mp (hu.trans S.ctx.hr_u_win_G); exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hEx := G.R_exact μ hμg (Real.log d_v, (ε / d_v ^ 2) / G.ξ_R, u)
    (Real.log_le_log hd.1 (by dsimp [SheetCtx.d_out_s] at *; linarith only [hd.2, S.ctx.hd_out_g, G.hd₀, S.ctx.hd_out])) hE hu_r
  have hd_eq : Real.exp (Real.log d_v) = d_v := Real.exp_log hd.1
  have hε_eq : Real.exp (Real.log d_v) ^ 2 * (G.ξ_R * ((ε / d_v ^ 2) / G.ξ_R)) = ε := by
    rw [hd_eq, mul_div_cancel₀ _ G.hξ_R.ne']; field_simp [hd.1.ne']
  have hd'_le : Real.exp ((Real.log d_v, (ε / d_v ^ 2) / G.ξ_R, u) +
      d_v • G.E_R.B μ (Real.log d_v, (ε / d_v ^ 2) / G.ξ_R, u) (G.ϑ_R μ (Real.log d_v, (ε / d_v ^ 2) / G.ξ_R, u))).1 ≤ d_v := by
    have := hEx.2.1.2; rw [hd_eq] at this; exact this
  refine ⟨⟨Real.exp_pos _, hd'_le⟩, ?_⟩
  have hf := hEx.2.2.2.2; rw [hε_eq, hd_eq] at hf
  have hE' := hEx.2.2.1; rw [hε_eq, hd_eq] at hE'
  let y' := (Real.log d_v, (ε / d_v ^ 2) / G.ξ_R, u) +
    d_v • G.E_R.B μ (Real.log d_v, (ε / d_v ^ 2) / G.ξ_R, u) (G.ϑ_R μ (Real.log d_v, (ε / d_v ^ 2) / G.ξ_R, u))
  have hy'_eq : y' = (Real.log (Real.exp y'.1), (ε / Real.exp y'.1 ^ 2) / G.ξ_R, y'.2.2) :=
    Prod.ext (Real.log_exp y'.1).symm (Prod.ext (by change y'.2.1 = ε / (G.ξ_R * Real.exp y'.1 ^ 2) at hE'; rw [hE']; field_simp [G.hξ_R.ne', (Real.exp_pos y'.1).ne']) rfl)
  have hRHS_eq : (Real.exp y'.1, Real.exp y'.1 * y'.2.2, m_R A G μ (Real.exp y'.1) (ε / Real.exp y'.1 ^ 2) y'.2.2) =
      (Real.exp y'.1, Real.exp y'.1 * y'.2.2, A.m0 μ y'.2.2 + G.ϑ_R μ y') := by
    dsimp only [m_R]; rw [← hy'_eq]
  rw [hRHS_eq]; exact hf
-- Regularity of patches `p`.

private lemma SheetCtx.reg (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, regular (A.a μ).s (S.p μ) := by
  intro μ hμ
  have hμt := ball_subset_ball S.hδ_t hμ
  have hμa := ball_subset_ball S.hδ_a hμ
  have hc := S.ctx.hcoeff μ hμt
  have hlo : IsOpen (S.p μ).left := by
    rw [isOpen_iff_mem_nhds]; rintro u ⟨hu1, hu2⟩
    have hne : u.1 ≠ 0 := by linarith only [hu1.2, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
    have hd : ContinuousAt (fun v : Plane => |v.2 / v.1 - A.u0 μ|) u :=
      ((continuousAt_snd.div continuousAt_fst hne).sub continuousAt_const).abs
    exact Filter.inter_mem ((isOpen_Ioo.preimage continuous_fst).mem_nhds hu1) (hd.eventually (gt_mem_nhds hu2))
  have hro : IsOpen (S.p μ).right := by
    rw [isOpen_iff_mem_nhds]; rintro u ⟨hu1, hu2⟩
    have hne : u.1 ≠ 0 := by linarith only [hu1.1, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
    have hd : ContinuousAt (fun v : Plane => |v.2 / v.1 - A.u0 μ|) u :=
      ((continuousAt_snd.div continuousAt_fst hne).sub continuousAt_const).abs
    exact Filter.inter_mem ((isOpen_Ioo.preimage continuous_fst).mem_nhds hu1) (hd.eventually (gt_mem_nhds hu2))
  let BL : Set Plane := Icc (-S.d_out_s) (-S.d_in_s) ×ˢ Icc (-(S.d_out_s * (S.ctx.M_u + G.r_u + 1))) (S.d_out_s * (S.ctx.M_u + G.r_u + 1))
  let BR : Set Plane := Icc S.d_in_s S.d_out_s ×ˢ Icc (-(S.d_out_s * (S.ctx.M_u + G.r_u + 1))) (S.d_out_s * (S.ctx.M_u + G.r_u + 1))
  have hBL_sub : (S.p μ).left ⊆ BL := fun u ⟨hu1, hu2⟩ => by
    have hd_pos : 0 < -u.1 := by linarith only [hu1.2, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
    have hu_bd : |u.2 / u.1| ≤ S.ctx.M_u + G.r_u + 1 := by
      have ha := abs_add_le (u.2 / u.1 - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at ha
      linarith only [ha, hu2, S.ctx.hr_trap_u, S.ctx.hr_u_win_G, G.hr_u, hc.1]
    have hz_bd : |u.2| ≤ S.d_out_s * (S.ctx.M_u + G.r_u + 1) := by
      have : |u.2| = (-u.1) * |u.2 / u.1| := by
        rw [← abs_of_pos hd_pos, ← abs_mul, neg_mul, abs_neg, mul_div_cancel₀ _ (by linarith only [hd_pos])]
      rw [this]; exact mul_le_mul (by linarith only [hu1.1]) hu_bd (abs_nonneg _) (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out] : 0 ≤ S.d_out_s)
    exact ⟨⟨hu1.1.le, hu1.2.le⟩, abs_le.mp hz_bd⟩
  have hBR_sub : (S.p μ).right ⊆ BR := fun u ⟨hu1, hu2⟩ => by
    have hd_pos : 0 < u.1 := by linarith only [hu1.1, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
    have hu_bd : |u.2 / u.1| ≤ S.ctx.M_u + G.r_u + 1 := by
      have ha := abs_add_le (u.2 / u.1 - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at ha
      linarith only [ha, hu2, S.ctx.hr_trap_u, S.ctx.hr_u_win_G, G.hr_u, hc.1]
    have hz_bd : |u.2| ≤ S.d_out_s * (S.ctx.M_u + G.r_u + 1) := by
      have : |u.2| = u.1 * |u.2 / u.1| := by
        have h1 : u.1 * (u.2 / u.1) = u.2 := mul_div_cancel₀ u.2 hd_pos.ne'
        calc |u.2| = |u.1 * (u.2 / u.1)| := by rw [h1]
          _ = |u.1| * |u.2 / u.1| := abs_mul _ _
          _ = u.1 * |u.2 / u.1| := by rw [abs_of_pos hd_pos]
      rw [this]; exact mul_le_mul hu1.2.le hu_bd (abs_nonneg _) (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out] : 0 ≤ S.d_out_s)
    exact ⟨⟨hu1.1.le, hu1.2.le⟩, abs_le.mp hz_bd⟩
  have hBL_cl : closure (S.p μ).left ⊆ BL := closure_minimal hBL_sub (isClosed_Icc.prod isClosed_Icc)
  have hBR_cl : closure (S.p μ).right ⊆ BR := closure_minimal hBR_sub (isClosed_Icc.prod isClosed_Icc)
  have hlayer_box : ∀ u : Plane, |u.1| ≤ S.d_out_s → |u.2| ≤ S.d_out_s * (S.ctx.M_u + G.r_u + 1) → layer u ∈ (A.a μ).s.box := by
    intro u hx hz; rw [A.box_eq μ hμa, mem_ball, Prod.dist_eq, Prod.dist_eq]
    have h1 : 1 ≤ S.ctx.M_u + G.r_u + 1 := by linarith only [S.ctx.hM_u, G.hr_u]
    have hm := mul_le_mul_of_nonneg_left h1 (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out] : 0 ≤ S.d_out_s)
    have hle_d : S.d_out_s ≤ S.ctx.d_out := by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]
    have hm_d := mul_le_mul_of_nonneg_right hle_d (by linarith only [h1] : 0 ≤ S.ctx.M_u + G.r_u + 1)
    have hsq_d : S.d_out_s ^ 2 ≤ S.ctx.d_out ^ 2 := by nlinarith only [hle_d, S.ctx.hd_out, (show 0 < S.d_out_s by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out])]
    refine max_lt (by simpa [Real.dist_eq, layer] using by linarith only [hx, hm, hm_d, hsq_d, S.ctx.hd_out_box, sq_nonneg S.d_out_s, A.hr_box, S.ctx.hd_out])
      (max_lt ?_ (by simpa [Real.dist_eq, layer] using by linarith only [hz, hm_d, hsq_d, S.ctx.hd_out_box, sq_nonneg S.d_out_s, A.hr_box, S.ctx.hd_out]))
    change |-u.1 ^ 2 / 2 - 0| < A.r_box
    rw [sub_zero, abs_div, abs_neg, abs_of_nonneg (sq_nonneg u.1), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq : u.1 ^ 2 ≤ S.d_out_s ^ 2 := by nlinarith only [sq_abs u.1, hx, abs_nonneg u.1]
    linarith only [hsq, hsq_d, S.ctx.hd_out_box, mul_nonneg S.ctx.hd_out.le (by linarith only [h1] : 0 ≤ S.ctx.M_u + G.r_u + 1), A.hr_box]
  exact ⟨hlo, hro, (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hBL_cl,
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hBR_cl,
    fun u hu => ⟨by linarith only [(hBL_cl hu).1.2, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])], hlayer_box u (abs_le.mpr ⟨(hBL_cl hu).1.1, by linarith only [(hBL_cl hu).1.2, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]), (show 0 < S.d_out_s by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out])]⟩) (abs_le.mpr (hBL_cl hu).2)⟩,
    fun u hu => ⟨by linarith only [(hBR_cl hu).1.1, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])], hlayer_box u (abs_le.mpr ⟨by linarith only [(hBR_cl hu).1.1, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out]), (show 0 < S.d_out_s by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out])], (hBR_cl hu).1.2⟩) (abs_le.mpr (hBR_cl hu).2)⟩⟩
-- Helper: `graph L u` equals `fromHeight` and lies in `L.window` (and same for `R`).

private lemma SheetCtx.graph_L_eq (S : SheetCtx A I G T R₀) (μ : Λ) (ε : ℝ) (u : Plane) :
    graph (S.L μ ε) u = fromHeight (A.a μ) ε (u.1, u.2, m_L A G μ (-u.1) (ε / u.1 ^ 2) (u.2 / u.1)) := rfl

private lemma SheetCtx.graph_R_eq (S : SheetCtx A I G T R₀) (μ : Λ) (ε : ℝ) (u : Plane) :
    graph (S.R μ ε) u = fromHeight (A.a μ) ε (u.1, u.2, m_R A G μ u.1 (ε / u.1 ^ 2) (u.2 / u.1)) := rfl

private lemma SheetCtx.sheet_L (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, sheet (A.a μ).s ε S.C_out (S.p μ).left (S.L μ ε) := by
  intro μ hμ ε hε
  have hμt := ball_subset_ball S.hδ_t hμ
  have hμa := ball_subset_ball S.hδ_a hμ
  have hμg := ball_subset_ball S.hδ_g hμ
  have hμI := ball_subset_ball S.hδ_I hμ
  have hεI : ε ∈ Ioo (-I.ε_inv) I.ε_inv := ⟨by linarith only [hε.1, I.hε_inv], by linarith only [hε.2, S.hε_out_I]⟩
  have hεa : ε ∈ Ioo 0 A.ε_a := ⟨hε.1, by linarith only [hε.2, S.hε_out_a]⟩
  refine ⟨S.wind_L_open μ hμ ε hε, fun q hq => by rcases hq with ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact hb, ?_, ?_⟩
  · intro u hu
    have hd := S.L_d1 μ hμ ε hε u hu
    have hd_pos : 0 < -u.1 := by linarith only [hu.1.2, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
    have hξ_le : ε / (-u.1) ^ 2 ≤ S.ctx.ξ_trap := by
      have h1 : ε ≤ S.ctx.ξ_trap * (S.d_in_s / 2) ^ 2 := hε.2.le.trans S.hε_out_ξ
      have h2 : (S.d_in_s / 2) ^ 2 ≤ (-u.1) ^ 2 := by nlinarith only [hu.1.2, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
      exact (div_le_iff₀ (sq_pos_of_pos hd_pos)).mpr (h1.trans (mul_le_mul_of_nonneg_left h2 S.ctx.hξ_trap.le))
    have hw_in := S.ctx.m_in_win false hμt hε.1 hd_pos (by change -u.1 ≤ S.ctx.d_out; dsimp only [SheetCtx.p, Set.mem_setOf_eq, SheetCtx.d_out_s] at hu; linarith only [hu.1.1, S.ctx.hd_out]) hξ_le
      (hu.2.le.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win])))
    simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hw_in
    have hg_mem : graph (S.L μ ε) u ∈ (S.L μ ε).window := by
      left; rw [S.graph_L_eq, show (u.1, u.2, m_L A G μ (-u.1) (ε / u.1 ^ 2) (u.2 / u.1)) =
          (-(-u.1), -(-u.1) * (u.2 / u.1), m_L A G μ (-u.1) (ε / (-u.1) ^ 2) (u.2 / u.1)) by
            exact Prod.ext (by ring) (Prod.ext (by field_simp [ne_of_lt (by linarith only [hd_pos] : u.1 < 0)]) (by rw [neg_sq]))]
      refine ⟨hw_in.2.1, ?_⟩
      rw [toHeight_fromHeight (A.a μ) hε.1.ne']
      have hM_dist : |m_L A G μ (-u.1) (ε / (-u.1) ^ 2) (u.2 / u.1) - A.k_loc μ₀| < S.ctx.r_M_win := by
        have h := hw_in.2.2; simpa only [neg_sq] using h
      refine ⟨⟨by linarith only [hu.1.1], ?_⟩, ?_, hM_dist⟩
      · have hct : Real.sqrt ε * S.C.T_cut ≤ S.d_in_s / 4 := by
          have := mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le)) (by linarith only [S.C.hT_cut_pos] : 0 ≤ S.C.T_cut)
          have hle' := mul_le_mul_of_nonneg_left (by linarith only [] : S.C.T_cut ≤ S.C.T_cut + 2) S.hh_out.le
          linarith only [this, hle', S.hsmall_CT, (show S.d_in_s = S.ctx.d_out / 4 from rfl)]
        linarith only [hu.1.2, hct, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
      · have heq : -(-u.1) * (u.2 / u.1) / -(-u.1) = u.2 / u.1 := by field_simp [ne_of_lt (by linarith only [hd_pos] : u.1 < 0)]
        rw [heq]; exact lt_of_lt_of_le hu.2 (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win]))
    exact ⟨hg_mem, hd.1, hd.2.1, hd.2.2⟩
  · intro q hq hb1 hb2
    dsimp only [SheetCtx.p, base, Set.mem_setOf_eq] at hb1 hb2
    have hd_pos : 0 < -q.1 := by linarith only [hb1.1.2, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
    have hξ_le : ε / (-q.1) ^ 2 ≤ S.ctx.ξ_trap := by
      have h1 : ε ≤ S.ctx.ξ_trap * (S.d_in_s / 2) ^ 2 := hε.2.le.trans S.hε_out_ξ
      have h2 : (S.d_in_s / 2) ^ 2 ≤ (-q.1) ^ 2 := by nlinarith only [hb1.1.2, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
      exact (div_le_iff₀ (sq_pos_of_pos hd_pos)).mpr (h1.trans (mul_le_mul_of_nonneg_left h2 S.ctx.hξ_trap.le))
    constructor
    · intro heq
      let w := (-(-q.1), -(-q.1) * (q.2.2 / q.1), m_L A G μ (-q.1) (ε / (-q.1) ^ 2) (q.2.2 / q.1))
      have hw_eq : q = fromHeight (A.a μ) ε w := by
        rw [heq, S.graph_L_eq]; congr 1
        exact Prod.ext (by simp [w, base]) (Prod.ext (by simp [w, base]; field_simp [ne_of_lt (by linarith only [hd_pos] : q.1 < 0)]) (by simp [w, base, neg_sq]))
      have hEx := S.exact_on_L μ hμ ε hε (-q.1) ⟨hd_pos, by linarith only [hb1.1.1]⟩ (q.2.2 / q.1)
        (hb1.2.le.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win]))) hξ_le (by rw [← hw_eq]; exact hq)
      have hstep := A.step_fromHeight_eq hμa hεa (by rw [← hw_eq]; simpa [A.box_eq μ hμa] using hq)
      rw [hw_eq, hstep, hEx.2, S.graph_L_eq]
      set y' := (Real.log (-q.1), (ε / (-q.1) ^ 2) / G.ξ_L, q.2.2 / q.1) +
        (-q.1) • G.E_L.B μ (Real.log (-q.1), (ε / (-q.1) ^ 2) / G.ξ_L, q.2.2 / q.1)
          (G.ϑ_L μ (Real.log (-q.1), (ε / (-q.1) ^ 2) / G.ξ_L, q.2.2 / q.1))
      set d' := Real.exp y'.1
      have hbq : base (fromHeight (A.a μ) ε (-d', -d' * y'.2.2, m_L A G μ d' (ε / d' ^ 2) y'.2.2)) = (-d', -d' * y'.2.2) := rfl
      rw [hbq]; congr 1
      have hne' : -d' ≠ 0 := by linarith only [Real.exp_pos y'.1]
      exact Prod.ext rfl (Prod.ext rfl (by simp only [neg_neg, mul_div_cancel_left₀ _ hne', neg_sq]))
    · intro hstep_eq
      let d₂' := -((A.a μ).s.step ε q).1
      let u₂' := ((A.a μ).s.step ε q).2.2 / ((A.a μ).s.step ε q).1
      have hd2_pos : 0 < d₂' := by linarith only [hb2.1.2, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
      have hξ2_le : ε / d₂' ^ 2 ≤ S.ctx.ξ_trap := by
        have h1 : ε ≤ S.ctx.ξ_trap * (S.d_in_s / 2) ^ 2 := hε.2.le.trans S.hε_out_ξ
        have h2 : (S.d_in_s / 2) ^ 2 ≤ d₂' ^ 2 := by nlinarith only [hb2.1.2, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
        exact (div_le_iff₀ (sq_pos_of_pos hd2_pos)).mpr (h1.trans (mul_le_mul_of_nonneg_left h2 S.ctx.hξ_trap.le))
      have hpred := S.ctx.L_trap_pred hμt hε.1 hd2_pos (by dsimp [SheetCtx.d_out_s] at *; linarith only [hb2.1.1, S.ctx.hd_out]) hξ2_le hb2.2.le
      obtain ⟨d', u', hd'_in, hu'_trap, _, _, hpred_eq⟩ := hpred
      have hpred_eq' : (A.a μ).s.step ε (fromHeight (A.a μ) ε (-d', -d' * u', m_L A G μ d' (ε / d' ^ 2) u')) =
          (A.a μ).s.step ε q := by
        rw [hpred_eq, hstep_eq, S.graph_L_eq]
        congr 1; dsimp only [d₂', u₂', base, fromHeight]
        have hne2 : ((A.a μ).s.step ε q).1 ≠ 0 := ne_of_lt (by linarith only [hd2_pos])
        exact Prod.ext (by ring) (Prod.ext (by field_simp [hne2]) (by rw [neg_neg, neg_sq]))
      have hmem' := (S.ctx.m_in_win false hμt hε.1 (by linarith only [hd'_in.1, hd2_pos]) (hd'_in.2.trans (le_rfl))
        ((div_le_div_of_nonneg_left hε.1.le (sq_pos_of_pos hd2_pos) (pow_le_pow_left₀ hd2_pos.le hd'_in.1.le 2)).trans hξ2_le)
        (hu'_trap.le.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win])))).2.1
      simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hmem'
      have hq_eq : fromHeight (A.a μ) ε (-d', -d' * u', m_L A G μ d' (ε / d' ^ 2) u') = q :=
        S.ctx.hstep_inj μ (ball_subset_ball S.hδ_a hμ) ε ⟨hε.1.le, by linarith only [hε.2, S.hε_out_a]⟩
          (by simpa [neg_mul] using hmem') hq hpred_eq'
      have hd'_eq : d' = -q.1 := by have := congrArg Prod.fst hq_eq; simp [fromHeight] at this; linarith only [this]
      have hu'_eq : u' = q.2.2 / q.1 := by
        have h1 := congrArg (fun t : Three => t.2.2) hq_eq; simp [fromHeight] at h1
        rw [hd'_eq] at h1; field_simp [ne_of_lt (by linarith only [hd_pos] : q.1 < 0)]; linarith only [h1]
      rw [← hq_eq, S.graph_L_eq, hd'_eq, hu'_eq]; congr 1
      have hne_q : q.1 ≠ 0 := ne_of_lt (by linarith only [hd_pos])
      exact Prod.ext (by simp [base, fromHeight]) (Prod.ext (by simp [base, fromHeight, mul_div_cancel₀ _ hne_q]) (by simp [base, fromHeight, neg_sq, mul_div_cancel₀ _ hne_q]))

private lemma SheetCtx.sheet_R (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, sheet (A.a μ).s ε S.C_out (S.p μ).right (S.R μ ε) := by
  intro μ hμ ε hε
  have hμt := ball_subset_ball S.hδ_t hμ
  have hμa := ball_subset_ball S.hδ_a hμ
  have hμg := ball_subset_ball S.hδ_g hμ
  have hμI := ball_subset_ball S.hδ_I hμ
  have hεI : ε ∈ Ioo (-I.ε_inv) I.ε_inv := ⟨by linarith only [hε.1, I.hε_inv], by linarith only [hε.2, S.hε_out_I]⟩
  have hεa : ε ∈ Ioo 0 A.ε_a := ⟨hε.1, by linarith only [hε.2, S.hε_out_a]⟩
  refine ⟨S.wind_R_open μ hμ ε hε, fun q hq => by rcases hq with ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact hb, ?_, ?_⟩
  · intro u hu
    have hd := S.R_d1 μ hμ ε hε u hu
    have hd_pos : 0 < u.1 := by linarith only [hu.1.1, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
    have hξ_le : ε / u.1 ^ 2 ≤ S.ctx.ξ_trap := by
      have h1 : ε ≤ S.ctx.ξ_trap * (S.d_in_s / 2) ^ 2 := hε.2.le.trans S.hε_out_ξ
      have h2 : (S.d_in_s / 2) ^ 2 ≤ u.1 ^ 2 := by nlinarith only [hu.1.1, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
      exact (div_le_iff₀ (sq_pos_of_pos hd_pos)).mpr (h1.trans (mul_le_mul_of_nonneg_left h2 S.ctx.hξ_trap.le))
    have hw_in := S.ctx.m_in_win true hμt hε.1 hd_pos (hu.1.2.le.trans (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out])) hξ_le
      (hu.2.le.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win])))
    simp only [↓reduceIte, one_mul] at hw_in
    have hg_mem : graph (S.R μ ε) u ∈ (S.R μ ε).window := by
      left; rw [S.graph_R_eq, show (u.1, u.2, m_R A G μ u.1 (ε / u.1 ^ 2) (u.2 / u.1)) =
          (u.1, u.1 * (u.2 / u.1), m_R A G μ u.1 (ε / u.1 ^ 2) (u.2 / u.1)) by
            exact Prod.ext rfl (Prod.ext (mul_div_cancel₀ u.2 hd_pos.ne').symm rfl)]
      refine ⟨hw_in.2.1, ?_⟩
      rw [toHeight_fromHeight (A.a μ) hε.1.ne']
      have hM_dist : |m_R A G μ u.1 (ε / u.1 ^ 2) (u.2 / u.1) - A.k_loc μ₀| < S.ctx.r_M_win := hw_in.2.2
      refine ⟨⟨?_, hu.1.2⟩, ?_, hM_dist⟩
      · have hct : Real.sqrt ε * S.C.T_cut ≤ S.d_in_s / 4 := by
          have := mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le)) (by linarith only [S.C.hT_cut_pos] : 0 ≤ S.C.T_cut)
          have hle' := mul_le_mul_of_nonneg_left (by linarith only [] : S.C.T_cut ≤ S.C.T_cut + 2) S.hh_out.le
          linarith only [this, hle', S.hsmall_CT, (show S.d_in_s = S.ctx.d_out / 4 from rfl)]
        linarith only [hu.1.1, hct, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
      · rw [mul_div_cancel_left₀ _ hd_pos.ne']
        exact lt_of_lt_of_le hu.2 (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win]))
    exact ⟨hg_mem, hd.1, hd.2.1, hd.2.2⟩
  · intro q hq hb1 hb2
    dsimp only [SheetCtx.p, base, Set.mem_setOf_eq] at hb1 hb2
    have hd_pos : 0 < q.1 := by linarith only [hb1.1.1, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
    have hξ_le : ε / q.1 ^ 2 ≤ S.ctx.ξ_trap := by
      have h1 : ε ≤ S.ctx.ξ_trap * (S.d_in_s / 2) ^ 2 := hε.2.le.trans S.hε_out_ξ
      have h2 : (S.d_in_s / 2) ^ 2 ≤ q.1 ^ 2 := by nlinarith only [hb1.1.1, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
      exact (div_le_iff₀ (sq_pos_of_pos hd_pos)).mpr (h1.trans (mul_le_mul_of_nonneg_left h2 S.ctx.hξ_trap.le))
    constructor
    · intro heq
      have hstep := S.ctx.R_trap_step hμt hε.1 hd_pos (by dsimp [SheetCtx.d_out_s] at *; linarith only [hb1.1.2, S.ctx.hd_out]) hξ_le hb1.2.le
      obtain ⟨hd_st, _, _, _, hM_eq, hstep_eq⟩ := hstep
      have hw_eq : q = fromHeight (A.a μ) ε (q.1, q.1 * (q.2.2 / q.1), m_R A G μ q.1 (ε / q.1 ^ 2) (q.2.2 / q.1)) := by
        rw [heq, S.graph_R_eq]; congr 1; exact Prod.ext rfl (Prod.ext (mul_div_cancel₀ q.2.2 hd_pos.ne').symm rfl)
      rw [hw_eq, hstep_eq, S.graph_R_eq]; congr 1
      simp only [base, fromHeight]
      have hne1 : (A.Fh μ ε (q.1, q.1 * (q.2.2 / q.1), m_R A G μ q.1 (ε / q.1 ^ 2) (q.2.2 / q.1))).1 ≠ 0 := ne_of_gt (lt_trans hd_pos hd_st.1)
      have h1_eq : (A.Fh μ ε (q.1, q.1 * (q.2.2 / q.1), m_R A G μ q.1 (ε / q.1 ^ 2) (q.2.2 / q.1))).2.1 =
          (A.Fh μ ε (q.1, q.1 * (q.2.2 / q.1), m_R A G μ q.1 (ε / q.1 ^ 2) (q.2.2 / q.1))).1 *
            ((A.Fh μ ε (q.1, q.1 * (q.2.2 / q.1), m_R A G μ q.1 (ε / q.1 ^ 2) (q.2.2 / q.1))).2.1 /
              (A.Fh μ ε (q.1, q.1 * (q.2.2 / q.1), m_R A G μ q.1 (ε / q.1 ^ 2) (q.2.2 / q.1))).1) :=
        (mul_div_cancel₀ _ hne1).symm
      exact Prod.ext rfl (Prod.ext (by simpa only [] using h1_eq) (by dsimp only; congr 1; rw [← h1_eq]))
    · intro hstep_eq
      let d₂' := ((A.a μ).s.step ε q).1
      let u₂' := ((A.a μ).s.step ε q).2.2 / ((A.a μ).s.step ε q).1
      have hd2_pos : 0 < d₂' := by linarith only [hb2.1.1, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
      have hξ2_le : ε / d₂' ^ 2 ≤ S.ctx.ξ_trap := by
        have h1 : ε ≤ S.ctx.ξ_trap * (S.d_in_s / 2) ^ 2 := hε.2.le.trans S.hε_out_ξ
        have h2 : (S.d_in_s / 2) ^ 2 ≤ d₂' ^ 2 := by nlinarith only [hb2.1.1, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
        exact (div_le_iff₀ (sq_pos_of_pos hd2_pos)).mpr (h1.trans (mul_le_mul_of_nonneg_left h2 S.ctx.hξ_trap.le))
      have hw2_mem := (S.ctx.m_in_win true hμt hε.1 hd2_pos (hb2.1.2.le.trans (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out])) hξ2_le
        (hb2.2.le.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win]))))
      simp only [↓reduceIte, one_mul] at hw2_mem
      have hEx := S.exact_on_R μ hμ ε hε d₂' ⟨hd2_pos, (hb2.1.2.le.trans (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]))⟩ u₂'
        (hb2.2.le.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win]))) hξ2_le hw2_mem.2.1
      set y' := (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂') +
        d₂' • G.E_R.B μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂')
          (G.ϑ_R μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂'))
      set d' := Real.exp y'.1
      have hw2_r : (d₂', d₂' * u₂', m_R A G μ d₂' (ε / d₂' ^ 2) u₂') ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h :=
        ball_subset_ball S.ctx.hr_win_I hw2_mem.1
      have hFh_Gh := (I.Fh_Gh μ hμI ε hεI _ hw2_r).2
      have hst_eq : (A.a μ).s.step ε q = fromHeight (A.a μ) ε (d₂', d₂' * u₂', m_R A G μ d₂' (ε / d₂' ^ 2) u₂') := by
        rw [hstep_eq, S.graph_R_eq]; congr 1; exact Prod.ext rfl (Prod.ext (mul_div_cancel₀ _ hd2_pos.ne').symm rfl)
      -- Lower bound `d'` using `d₂' = d' + ε * pFwd ≤ d' + 4 * k₀ * ε`:
      have hδ_pos := deltaExt_pos G.E_R.d₀ (Real.log d₂')
      have hδ_eq : d₂' = Real.exp (Real.log d₂') := (Real.exp_log hd2_pos).symm
      have hB1 : |(G.E_R.B μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂')
          (G.ϑ_R μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂'))).1| ≤ G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀) :=
        (by simpa [Real.norm_eq_abs] using norm_fst_le (G.E_R.B μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂') (G.ϑ_R μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂'))) : |((G.E_R.B μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂') (G.ϑ_R μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂'))).1)| ≤ _).trans
          (G.E_R.B_b0 μ (ball_subset_ball G.hδ_R hμg) _ _)
      have hd'_ge : S.d_in_s / 2 ≤ d' := by
        have hFh_eq' : A.Fh μ ε (d', d' * y'.2.2, m_R A G μ d' (ε / d' ^ 2) y'.2.2) =
            (d₂', d₂' * u₂', m_R A G μ d₂' (ε / d₂' ^ 2) u₂') := by rw [← hEx.2]; exact hFh_Gh
        have hB_u : |y'.2.2 - u₂'| ≤ S.ctx.r_u_win / 2 := by
          have hB3 : |(G.E_R.B μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂')
              (G.ϑ_R μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂'))).2.2| ≤ G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀) :=
            (by let v := G.E_R.B μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂') (G.ϑ_R μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂')); simpa [Real.norm_eq_abs] using (norm_snd_le v.2).trans (norm_snd_le v) : |((G.E_R.B μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂') (G.ϑ_R μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂'))).2.2)| ≤ _).trans
              (G.E_R.B_b0 μ (ball_subset_ball G.hδ_R hμg) _ _)
          have hu_d : |y'.2.2 - u₂'| ≤ d₂' * (G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀)) := by
            change |u₂' + d₂' * _ - u₂'| ≤ _; rw [add_sub_cancel_left, abs_mul, abs_of_pos hd2_pos]
            exact mul_le_mul_of_nonneg_left hB3 hd2_pos.le
          have hpR := S.ctx.hd_out_pred_R.trans (min_le_right _ _)
          linarith only [hu_d, mul_le_mul_of_nonneg_right (by dsimp [SheetCtx.d_out_s] at *; linarith only [hb2.1.2, S.ctx.hd_out] : d₂' ≤ 2 * S.ctx.d_out)
            (mul_nonneg G.E_R.hC_B.le (add_nonneg G.E_R.hd₀.le G.E_R.hξ₀.le)), hpR]
        have hξ'_le : ε / d' ^ 2 ≤ S.ctx.ξ_trap := by
          -- Actually bound `d'` directly from `I.pInv_bd`!
          have hGh_1 := congrArg Prod.fst hEx.2
          rw [I.Gh_eq] at hGh_1; change d₂' - ε * I.pInv μ ε _ = d' at hGh_1
          have hpI := S.ctx.hpInv_bd μ hμt ε ⟨by linarith only [hε.1, S.ctx.hε_t], by linarith only [hε.2, S.hε_out_t]⟩
            _ (ball_subset_closedBall hw2_mem.1)
          have hstep_sm : (4 * A.k_loc μ₀) * ε ≤ S.d_in_s / 4 :=
            (mul_le_mul_of_nonneg_left hε.2.le (by linarith only [S.hk₀])).trans (S.hsmall_out.trans (min_le_right _ _))
          have hd'_lo : S.d_in_s / 2 ≤ d' := by nlinarith only [hGh_1, hpI.2, hε.1, hb2.1.1, hstep_sm, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
          have h1 : ε ≤ S.ctx.ξ_trap * (S.d_in_s / 2) ^ 2 := hε.2.le.trans S.hε_out_ξ
          have h2 : (S.d_in_s / 2) ^ 2 ≤ d' ^ 2 := by nlinarith only [hd'_lo, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
          exact (div_le_iff₀ (sq_pos_of_pos hEx.1.1)).mpr (h1.trans (mul_le_mul_of_nonneg_left h2 S.ctx.hξ_trap.le))
        have hGh_1 := congrArg Prod.fst hEx.2
        rw [I.Gh_eq] at hGh_1; change d₂' - ε * I.pInv μ ε _ = d' at hGh_1
        have hpI := S.ctx.hpInv_bd μ hμt ε ⟨by linarith only [hε.1, S.ctx.hε_t], by linarith only [hε.2, S.hε_out_t]⟩
          _ (ball_subset_closedBall hw2_mem.1)
        have hstep_sm : (4 * A.k_loc μ₀) * ε ≤ S.d_in_s / 4 :=
          (mul_le_mul_of_nonneg_left hε.2.le (by linarith only [S.hk₀])).trans (S.hsmall_out.trans (min_le_right _ _))
        nlinarith only [hGh_1, hpI.2, hε.1, hb2.1.1, hstep_sm, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
      have hu'_ru : |y'.2.2 - A.u0 μ| ≤ S.ctx.r_u_win := by
        have ha := abs_add_le (y'.2.2 - u₂') (u₂' - A.u0 μ); rw [sub_add_sub_cancel] at ha
        have hB3 : |(G.E_R.B μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂')
            (G.ϑ_R μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂'))).2.2| ≤ G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀) :=
          (by let v := G.E_R.B μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂') (G.ϑ_R μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂')); simpa [Real.norm_eq_abs] using (norm_snd_le v.2).trans (norm_snd_le v) : |((G.E_R.B μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂') (G.ϑ_R μ (Real.log d₂', (ε / d₂' ^ 2) / G.ξ_R, u₂'))).2.2)| ≤ _).trans
            (G.E_R.B_b0 μ (ball_subset_ball G.hδ_R hμg) _ _)
        have hu_d : |y'.2.2 - u₂'| ≤ d₂' * (G.E_R.C_B * (G.E_R.d₀ + G.E_R.ξ₀)) := by
          change |u₂' + d₂' * _ - u₂'| ≤ _; rw [add_sub_cancel_left, abs_mul, abs_of_pos hd2_pos]
          exact mul_le_mul_of_nonneg_left hB3 hd2_pos.le
        have hpR := S.ctx.hd_out_pred_R.trans (min_le_right _ _)
        linarith only [ha, hu_d, mul_le_mul_of_nonneg_right (by dsimp [SheetCtx.d_out_s] at *; linarith only [hb2.1.2, S.ctx.hd_out] : d₂' ≤ 2 * S.ctx.d_out)
          (mul_nonneg G.E_R.hC_B.le (add_nonneg G.E_R.hd₀.le G.E_R.hξ₀.le)), hpR, hb2.2, S.ctx.hr_trap_u]
      have hξ'_le : ε / d' ^ 2 ≤ S.ctx.ξ_trap := by
        have h1 : ε ≤ S.ctx.ξ_trap * (S.d_in_s / 2) ^ 2 := hε.2.le.trans S.hε_out_ξ
        have h2 : (S.d_in_s / 2) ^ 2 ≤ d' ^ 2 := by nlinarith only [hd'_ge, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
        exact (div_le_iff₀ (sq_pos_of_pos hEx.1.1)).mpr (h1.trans (mul_le_mul_of_nonneg_left h2 S.ctx.hξ_trap.le))
      have hq'_box := (S.ctx.m_in_win true hμt hε.1 hEx.1.1 (hEx.1.2.trans (hb2.1.2.le.trans (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]))) hξ'_le hu'_ru).2.1
      simp only [↓reduceIte, one_mul] at hq'_box
      have hstep_q' : (A.a μ).s.step ε (fromHeight (A.a μ) ε (d', d' * y'.2.2, m_R A G μ d' (ε / d' ^ 2) y'.2.2)) =
          (A.a μ).s.step ε q := by
        rw [A.step_fromHeight_eq hμa hεa (by rw [← A.box_eq μ hμa]; exact hq'_box), ← hEx.2, hFh_Gh, hst_eq]
      have hq_eq : fromHeight (A.a μ) ε (d', d' * y'.2.2, m_R A G μ d' (ε / d' ^ 2) y'.2.2) = q :=
        S.ctx.hstep_inj μ (ball_subset_ball S.hδ_a hμ) ε ⟨hε.1.le, by linarith only [hε.2, S.hε_out_a]⟩ hq'_box hq hstep_q'
      have hd'_eq : d' = q.1 := by have := congrArg Prod.fst hq_eq; simp [fromHeight] at this; linarith only [this]
      have hu'_eq : y'.2.2 = q.2.2 / q.1 := by
        have h1 := congrArg (fun t : Three => t.2.2) hq_eq; simp [fromHeight] at h1
        rw [hd'_eq] at h1; field_simp [hd_pos.ne']; linarith only [h1]
      rw [← hq_eq, S.graph_R_eq, hd'_eq, hu'_eq]; congr 1
      refine Prod.ext (by simp [base, fromHeight]) (Prod.ext (by simp [base, fromHeight, mul_div_cancel₀ _ hd_pos.ne']) (by simp [base, fromHeight, mul_div_cancel₀ _ hd_pos.ne']))
-- Endpoint trap and iterate window membership helpers.

private lemma SheetCtx.W_L_trap (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, ∀ r ∈ Icc (-R₀) R₀,
    let h := Real.sqrt ε
    let W_L : Three := S.C.Ψ_L μ h (r, S.C.Z_star μ h r, S.C.M_star μ h r)
    (-h) * W_L.1 ∈ Ioc (0 : ℝ) (S.d_in_s / 2) ∧ |W_L.2.1 / W_L.1 - A.u0 μ| ≤ S.ctx.r_trap ∧
    1 / W_L.1 ^ 2 ≤ S.ctx.ξ_trap := by
  dsimp only; intro μ hμ ε hε r hr
  have hμc := ball_subset_ball S.hδ_c hμ
  have hh : Real.sqrt ε ∈ Ioo 0 S.C.h_c :=
    ⟨Real.sqrt_pos.mpr hε.1, (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_lt (by rw [Real.sqrt_sq S.hh_out.le]; exact S.hh_out_c)⟩
  have hh_le : Real.sqrt ε ≤ S.h_out := (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le)
  have hr' : r ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have hend := S.C.end_L μ hμc (Real.sqrt ε) hh r hr' _ (S.C.ZM_mem μ hμc (Real.sqrt ε) hh r hr')
  have hbd := S.C.star_iter_L_bd μ hμc (Real.sqrt ε) hh r hr' (S.C.N_step μ (Real.sqrt ε)) le_rfl
  have hbox := S.C.iter_L_box μ hμc (Real.sqrt ε) hh r hr' _ (S.C.ZM_mem μ hμc (Real.sqrt ε) hh r hr') (S.C.N_step μ (Real.sqrt ε)) le_rfl
  have hW1_neg : (S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 ≤ -(S.C.T_cut + 1) := hend.1
  have hW1_abs : S.C.T_cut + 1 ≤ |(S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1| := by
    rw [abs_of_neg (by linarith only [hW1_neg, S.C.hT_cut_pos])]; linarith only [hW1_neg]
  have hW1_ge1 : 1 ≤ |(S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1| := by
    linarith only [hW1_abs, S.C.hT_cut_pos]
  refine ⟨⟨by have := mul_pos (Real.sqrt_pos.mpr hε.1) (by linarith only [hW1_neg, S.C.hT_cut_pos] : 0 < -(S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1); linarith only [this], ?_⟩, ?_, S.hξ_from_Tcut _ hW1_abs⟩
  · have h1 : (-Real.sqrt ε) * (S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 ≤
        Real.sqrt ε * S.C.R_big := by
      have h2 : -(S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 ≤ S.C.R_big := by
        rw [← abs_of_neg (by linarith only [hW1_neg, S.C.hT_cut_pos])]; exact S.C.Ψ_L_eq μ (Real.sqrt ε) ▸ hbox.1
      nlinarith only [h2, Real.sqrt_nonneg ε]
    have h3 := mul_le_mul_of_nonneg_right hh_le S.C.hR_big.le
    linarith only [h1, h3, S.hsmall_C, (show S.d_in_s = S.ctx.d_out / 4 from rfl), S.ctx.hd_out]
  · have hW1_ne : (S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 ≠ 0 :=
      by linarith only [hW1_neg, S.C.hT_cut_pos]
    have heq : (S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).2.1 /
        (S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 - A.u0 μ =
        ((S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).2.1 -
          A.u0 μ * (S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1) /
        (S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 := by
      field_simp [hW1_ne]
    rw [heq, abs_div]
    have h1 := (div_le_self (abs_nonneg _) hW1_ge1).trans
      ((S.C.Ψ_L_eq μ (Real.sqrt ε) ▸ hbd.2.1).trans
        ((mul_le_mul_of_nonneg_left hh_le S.C.hC_end.le).trans (S.hsmall_end.trans (min_le_left _ _))))
    linarith only [h1, S.ctx.hr_trap]

private lemma SheetCtx.W_R_trap (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, ∀ r ∈ Icc (-R₀) R₀,
    let h := Real.sqrt ε
    let W_R : Three := S.C.Ψ_R μ h (r, S.C.Z_star μ h r, S.C.M_star μ h r)
    h * W_R.1 ∈ Ioc (0 : ℝ) (S.d_in_s / 2) ∧ |W_R.2.1 / W_R.1 - A.u0 μ| ≤ S.ctx.r_trap ∧
    1 / W_R.1 ^ 2 ≤ S.ctx.ξ_trap := by
  dsimp only; intro μ hμ ε hε r hr
  have hμc := ball_subset_ball S.hδ_c hμ
  have hh : Real.sqrt ε ∈ Ioo 0 S.C.h_c :=
    ⟨Real.sqrt_pos.mpr hε.1, (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_lt (by rw [Real.sqrt_sq S.hh_out.le]; exact S.hh_out_c)⟩
  have hh_le : Real.sqrt ε ≤ S.h_out := (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le)
  have hr' : r ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have hend := S.C.end_R μ hμc (Real.sqrt ε) hh r hr' _ (S.C.ZM_mem μ hμc (Real.sqrt ε) hh r hr')
  have hbd := S.C.star_iter_R_bd μ hμc (Real.sqrt ε) hh r hr' (S.C.N_step μ (Real.sqrt ε)) le_rfl
  have hbox := S.C.iter_R_box μ hμc (Real.sqrt ε) hh r hr' _ (S.C.ZM_mem μ hμc (Real.sqrt ε) hh r hr') (S.C.N_step μ (Real.sqrt ε)) le_rfl
  have hW1_pos : S.C.T_cut + 1 ≤ (S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 := hend.1
  have hW1_abs : S.C.T_cut + 1 ≤ |(S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1| := by
    rw [abs_of_pos (by linarith only [hW1_pos, S.C.hT_cut_pos])]; exact hW1_pos
  have hW1_ge1 : 1 ≤ |(S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1| := by
    linarith only [hW1_abs, S.C.hT_cut_pos]
  refine ⟨⟨mul_pos (Real.sqrt_pos.mpr hε.1) (by linarith only [hW1_pos, S.C.hT_cut_pos]), ?_⟩, ?_, S.hξ_from_Tcut _ hW1_abs⟩
  · have h1 : Real.sqrt ε * (S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 ≤
        Real.sqrt ε * S.C.R_big :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (S.C.Ψ_R_eq μ (Real.sqrt ε) ▸ hbox.1)) (Real.sqrt_nonneg ε)
    have h3 := mul_le_mul_of_nonneg_right hh_le S.C.hR_big.le
    linarith only [h1, h3, S.hsmall_C, (show S.d_in_s = S.ctx.d_out / 4 from rfl), S.ctx.hd_out]
  · have hW1_ne : (S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 ≠ 0 :=
      by linarith only [hW1_pos, S.C.hT_cut_pos]
    have heq : (S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).2.1 /
        (S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 - A.u0 μ =
        ((S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).2.1 -
          A.u0 μ * (S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1) /
        (S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 := by
      field_simp [hW1_ne]
    rw [heq, abs_div]
    have h1 := (div_le_self (abs_nonneg _) hW1_ge1).trans
      ((S.C.Ψ_R_eq μ (Real.sqrt ε) ▸ hbd.2.1).trans
        ((mul_le_mul_of_nonneg_left hh_le S.C.hC_end.le).trans (S.hsmall_end.trans (min_le_left _ _))))
    linarith only [h1, S.ctx.hr_trap]
-- Iterates of `C.Φ_inv` and `C.Φ_fwd` from `ZM_star` stay in `ball r_win`, `L.window`, and `R.window`.

private lemma SheetCtx.iter_L_win (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, ∀ r ∈ Icc (-R₀) R₀,
    let h := Real.sqrt ε
    ∀ j ≤ S.C.N_step μ h,
      let Y := (S.C.Φ_inv μ h)^[j] (r, S.C.Z_star μ h r, S.C.M_star μ h r)
      scaleH h Y ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.ctx.r_win ∧
      fromHeight (A.a μ) ε (scaleH h Y) ∈ (S.L μ ε).window ∧
      fromHeight (A.a μ) ε (scaleH h Y) ∈ (S.R μ ε).window := by
  dsimp only; intro μ hμ ε hε r hr j hj
  have hμc := ball_subset_ball S.hδ_c hμ
  have hμa := ball_subset_ball S.hδ_a hμ
  have hμt := ball_subset_ball S.hδ_t hμ
  have hh : Real.sqrt ε ∈ Ioo 0 S.C.h_c :=
    ⟨Real.sqrt_pos.mpr hε.1, (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_lt (by rw [Real.sqrt_sq S.hh_out.le]; exact S.hh_out_c)⟩
  have hh_le : Real.sqrt ε ≤ S.h_out := (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le)
  have hr' : r ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have hbox := S.C.iter_L_box μ hμc (Real.sqrt ε) hh r hr' _ (S.C.ZM_mem μ hμc (Real.sqrt ε) hh r hr') j hj
  have hbd := S.C.star_iter_L_bd μ hμc (Real.sqrt ε) hh r hr' j hj
  set Y := (S.C.Φ_inv μ (Real.sqrt ε))^[j] (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)
  have hfb : fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) Y) ∈ (A.a μ).s.box := by
    rw [A.box_eq μ hμa]; simpa [Real.sq_sqrt hε.1.le] using hbox.2.2.2.2
  have hx_a : |Real.sqrt ε * Y.1| < S.d_in_s / 2 := by
    rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hε.1)]
    have h1 := mul_le_mul hh_le hbox.1 (abs_nonneg _) S.hh_out.le
    linarith only [h1, S.hsmall_C, (show S.d_in_s = S.ctx.d_out / 4 from rfl), S.ctx.hd_out]
  have hz_a : |Real.sqrt ε * Y.2.1| < S.ctx.r_z_win := by
    rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hε.1)]
    have h1 := mul_le_mul hh_le hbox.2.1 (abs_nonneg _) S.hh_out.le
    linarith only [h1, S.hsmall_Rz, S.ctx.hr_z_win]
  have hM_a : |Y.2.2 - A.k_loc μ₀| < S.ctx.r_M_win := by
    have ha := abs_add_le (Y.2.2 - A.k_loc μ) (A.k_loc μ - A.k_loc μ₀); rw [sub_add_sub_cancel] at ha
    have he := hbd.2.2.trans ((mul_le_mul_of_nonneg_left hh_le S.C.hC_end.le).trans (S.hsmall_end.trans ((min_le_right _ _).trans (min_le_left _ _))))
    rw [S.ctx.hr_win_eq.2]; linarith only [ha, he, S.ctx.hd_out_mwin_k μ hμt, S.ctx.hr_win]
  have hs_win : scaleH (Real.sqrt ε) Y ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.ctx.r_win := by
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq, scaleH] using hx_a.trans_le (by
        have h1 : 1 ≤ S.ctx.M_u + G.r_u + 1 := by linarith only [S.ctx.hM_u, G.hr_u]
        have hm := mul_le_mul_of_nonneg_left h1 (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out] : 0 ≤ S.d_out_s)
        linarith only [hm, S.ctx.hd_out_rwin, (show S.d_in_s = S.d_out_s / 2 by dsimp [SheetCtx.d_in_s, SheetCtx.d_out_s]; ring), (show S.d_out_s ≤ S.ctx.d_out by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]), (show 0 < S.d_out_s by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]), mul_le_mul_of_nonneg_right (show S.d_out_s ≤ S.ctx.d_out by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]) (by linarith only [h1] : 0 ≤ S.ctx.M_u + G.r_u + 1), S.ctx.hd_out, S.ctx.hr_win]))
      (max_lt (by simpa [Real.dist_eq, scaleH] using hz_a.trans_le (by rw [S.ctx.hr_win_eq.1]; linarith only [S.ctx.hr_win]))
        (by simpa [Real.dist_eq, scaleH] using hM_a.trans_le (by rw [S.ctx.hr_win_eq.2]; linarith only [S.ctx.hr_win])))
  have hL_w : fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) Y) ∈ (S.L μ ε).window := by
    by_cases hcut : Y.1 < -S.C.T_cut
    · left; refine ⟨hfb, ?_⟩
      rw [toHeight_fromHeight (A.a μ) hε.1.ne']
      have hY1_lt : 1 ≤ -Y.1 := by linarith only [hcut, S.C.hT_cut_pos]
      have hY1_ne : Y.1 ≠ 0 := by linarith only [hcut, S.C.hT_cut_pos]
      have hu_d : |Real.sqrt ε * Y.2.1 / (Real.sqrt ε * Y.1) - A.u0 μ| < S.ctx.r_u_win := by
        rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr hε.1).ne',
            show Y.2.1 / Y.1 - A.u0 μ = (Y.2.1 - A.u0 μ * Y.1) / Y.1 by field_simp [hY1_ne], abs_div,
            show |Y.1| = -Y.1 from abs_of_neg (by linarith only [hcut, S.C.hT_cut_pos])]
        exact (div_le_self (abs_nonneg _) hY1_lt).trans_lt
          (hbd.2.1.trans_lt (by
            have h1 := (mul_le_mul_of_nonneg_left hh_le S.C.hC_end.le).trans (S.hsmall_end.trans (min_le_left _ _))
            linarith only [h1, S.ctx.hr_trap_u, S.ctx.hr_u_win]))
      exact ⟨⟨by dsimp only [scaleH]; linarith only [(abs_lt.mp hx_a).1, (show S.d_in_s = S.ctx.d_out / 4 from rfl), (show S.d_out_s = S.ctx.d_out / 2 from rfl), S.ctx.hd_out],
        by dsimp only [scaleH]; have := mul_lt_mul_of_pos_left hcut (Real.sqrt_pos.mpr hε.1); linarith only [this]⟩, hu_d, hM_a⟩
    · right; refine ⟨hfb, ?_⟩
      rw [toHeight_fromHeight (A.a μ) hε.1.ne']
      push Not at hcut
      have hlt := mul_lt_mul_of_pos_left (by linarith only [hcut] : -(S.C.T_cut + 1 / 2) < Y.1) (Real.sqrt_pos.mpr hε.1)
      exact ⟨⟨by dsimp only [scaleH]; linarith only [hlt], by dsimp only [scaleH]; linarith only [(abs_lt.mp hx_a).2, (show S.d_in_s = S.ctx.d_out / 4 from rfl), (show S.d_out_s = S.ctx.d_out / 2 from rfl), S.ctx.hd_out]⟩, hz_a, hM_a⟩
  have hR_w : fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) Y) ∈ (S.R μ ε).window := by
    right; refine ⟨hfb, ?_⟩
    rw [toHeight_fromHeight (A.a μ) hε.1.ne']
    have hk_p := (S.ctx.hcoeff μ hμt).2.2.2.1
    have h1 : Y.1 ≤ r + S.C.C_end * Real.sqrt ε := by
      have : 0 ≤ A.k_loc μ * (j : ℝ) * Real.sqrt ε := mul_nonneg (mul_nonneg (by linarith only [hk_p, S.hk₀]) (Nat.cast_nonneg j)) (Real.sqrt_nonneg ε)
      linarith only [this, (abs_le.mp hbd.1).2]
    have h2 : S.C.C_end * Real.sqrt ε ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hh_le S.C.hC_end.le).trans (S.hsmall_end.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hlt : Real.sqrt ε * Y.1 < Real.sqrt ε * (S.C.T_cut + 1 / 2) :=
      mul_lt_mul_of_pos_left (by linarith only [h1, h2, hr.2, S.hT_cut_R₀]) (Real.sqrt_pos.mpr hε.1)
    exact ⟨⟨by dsimp only [scaleH]; linarith only [(abs_lt.mp hx_a).1, (show S.d_in_s = S.ctx.d_out / 4 from rfl), (show S.d_out_s = S.ctx.d_out / 2 from rfl), S.ctx.hd_out], hlt⟩, hz_a, hM_a⟩
  exact ⟨hs_win, hL_w, hR_w⟩

private lemma SheetCtx.iter_R_win (S : SheetCtx A I G T R₀) : ∀ μ ∈ ball μ₀ S.δ_out, ∀ ε ∈ Ioo 0 S.ε_out, ∀ r ∈ Icc (-R₀) R₀,
    let h := Real.sqrt ε
    ∀ j ≤ S.C.N_step μ h,
      let Y := (S.C.Φ_fwd μ h)^[j] (r, S.C.Z_star μ h r, S.C.M_star μ h r)
      scaleH h Y ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.ctx.r_win ∧
      fromHeight (A.a μ) ε (scaleH h Y) ∈ (S.L μ ε).window ∧
      fromHeight (A.a μ) ε (scaleH h Y) ∈ (S.R μ ε).window := by
  dsimp only; intro μ hμ ε hε r hr j hj
  have hμc := ball_subset_ball S.hδ_c hμ
  have hμa := ball_subset_ball S.hδ_a hμ
  have hμt := ball_subset_ball S.hδ_t hμ
  have hh : Real.sqrt ε ∈ Ioo 0 S.C.h_c :=
    ⟨Real.sqrt_pos.mpr hε.1, (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_lt (by rw [Real.sqrt_sq S.hh_out.le]; exact S.hh_out_c)⟩
  have hh_le : Real.sqrt ε ≤ S.h_out := (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le)
  have hr' : r ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have hbox := S.C.iter_R_box μ hμc (Real.sqrt ε) hh r hr' _ (S.C.ZM_mem μ hμc (Real.sqrt ε) hh r hr') j hj
  have hbd := S.C.star_iter_R_bd μ hμc (Real.sqrt ε) hh r hr' j hj
  set Y := (S.C.Φ_fwd μ (Real.sqrt ε))^[j] (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)
  have hfb : fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) Y) ∈ (A.a μ).s.box := by
    rw [A.box_eq μ hμa]; simpa [Real.sq_sqrt hε.1.le] using hbox.2.2.2.2
  have hx_a : |Real.sqrt ε * Y.1| < S.d_in_s / 2 := by
    rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hε.1)]
    have h1 := mul_le_mul hh_le hbox.1 (abs_nonneg _) S.hh_out.le
    linarith only [h1, S.hsmall_C, (show S.d_in_s = S.ctx.d_out / 4 from rfl), S.ctx.hd_out]
  have hz_a : |Real.sqrt ε * Y.2.1| < S.ctx.r_z_win := by
    rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hε.1)]
    have h1 := mul_le_mul hh_le hbox.2.1 (abs_nonneg _) S.hh_out.le
    linarith only [h1, S.hsmall_Rz, S.ctx.hr_z_win]
  have hM_a : |Y.2.2 - A.k_loc μ₀| < S.ctx.r_M_win := by
    have ha := abs_add_le (Y.2.2 - A.k_loc μ) (A.k_loc μ - A.k_loc μ₀); rw [sub_add_sub_cancel] at ha
    have he := hbd.2.2.trans ((mul_le_mul_of_nonneg_left hh_le S.C.hC_end.le).trans (S.hsmall_end.trans ((min_le_right _ _).trans (min_le_left _ _))))
    rw [S.ctx.hr_win_eq.2]; linarith only [ha, he, S.ctx.hd_out_mwin_k μ hμt, S.ctx.hr_win]
  have hs_win : scaleH (Real.sqrt ε) Y ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.ctx.r_win := by
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq, scaleH] using hx_a.trans_le (by
        have h1 : 1 ≤ S.ctx.M_u + G.r_u + 1 := by linarith only [S.ctx.hM_u, G.hr_u]
        have hm := mul_le_mul_of_nonneg_left h1 (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out] : 0 ≤ S.d_out_s)
        linarith only [hm, S.ctx.hd_out_rwin, (show S.d_in_s = S.d_out_s / 2 by dsimp [SheetCtx.d_in_s, SheetCtx.d_out_s]; ring), (show S.d_out_s ≤ S.ctx.d_out by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]), (show 0 < S.d_out_s by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]), mul_le_mul_of_nonneg_right (show S.d_out_s ≤ S.ctx.d_out by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out]) (by linarith only [h1] : 0 ≤ S.ctx.M_u + G.r_u + 1), S.ctx.hd_out, S.ctx.hr_win]))
      (max_lt (by simpa [Real.dist_eq, scaleH] using hz_a.trans_le (by rw [S.ctx.hr_win_eq.1]; linarith only [S.ctx.hr_win]))
        (by simpa [Real.dist_eq, scaleH] using hM_a.trans_le (by rw [S.ctx.hr_win_eq.2]; linarith only [S.ctx.hr_win])))
  have hR_w : fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) Y) ∈ (S.R μ ε).window := by
    by_cases hcut : S.C.T_cut < Y.1
    · left; refine ⟨hfb, ?_⟩
      rw [toHeight_fromHeight (A.a μ) hε.1.ne']
      have hY1_gt : 1 ≤ Y.1 := by linarith only [hcut, S.C.hT_cut_pos]
      have hY1_pos : 0 < Y.1 := by linarith only [hY1_gt]
      have hu_d : |Real.sqrt ε * Y.2.1 / (Real.sqrt ε * Y.1) - A.u0 μ| < S.ctx.r_u_win := by
        rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr hε.1).ne',
            show Y.2.1 / Y.1 - A.u0 μ = (Y.2.1 - A.u0 μ * Y.1) / Y.1 by field_simp [hY1_pos.ne'], abs_div,
            abs_of_pos hY1_pos]
        exact (div_le_self (abs_nonneg _) hY1_gt).trans_lt
          (hbd.2.1.trans_lt (by
            have h1 := (mul_le_mul_of_nonneg_left hh_le S.C.hC_end.le).trans (S.hsmall_end.trans (min_le_left _ _))
            linarith only [h1, S.ctx.hr_trap_u, S.ctx.hr_u_win]))
      exact ⟨⟨mul_lt_mul_of_pos_left hcut (Real.sqrt_pos.mpr hε.1),
        by dsimp only [scaleH]; linarith only [(abs_lt.mp hx_a).2, (show S.d_in_s = S.ctx.d_out / 4 from rfl), (show S.d_out_s = S.ctx.d_out / 2 from rfl), S.ctx.hd_out]⟩, hu_d, hM_a⟩
    · right; refine ⟨hfb, ?_⟩
      rw [toHeight_fromHeight (A.a μ) hε.1.ne']
      push Not at hcut
      have hlt := mul_lt_mul_of_pos_left (by linarith only [hcut] : Y.1 < S.C.T_cut + 1 / 2) (Real.sqrt_pos.mpr hε.1)
      exact ⟨⟨by dsimp only [scaleH]; linarith only [(abs_lt.mp hx_a).1, (show S.d_in_s = S.ctx.d_out / 4 from rfl), (show S.d_out_s = S.ctx.d_out / 2 from rfl), S.ctx.hd_out], hlt⟩, hz_a, hM_a⟩
  have hL_w : fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) Y) ∈ (S.L μ ε).window := by
    right; refine ⟨hfb, ?_⟩
    rw [toHeight_fromHeight (A.a μ) hε.1.ne']
    have hk_p := (S.ctx.hcoeff μ hμt).2.2.2.1
    have h1 : r - S.C.C_end * Real.sqrt ε ≤ Y.1 := by
      have : 0 ≤ A.k_loc μ * (j : ℝ) * Real.sqrt ε := mul_nonneg (mul_nonneg (by linarith only [hk_p, S.hk₀]) (Nat.cast_nonneg j)) (Real.sqrt_nonneg ε)
      linarith only [this, (abs_le.mp hbd.1).1]
    have h2 : S.C.C_end * Real.sqrt ε ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hh_le S.C.hC_end.le).trans (S.hsmall_end.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hlt : -(Real.sqrt ε * (S.C.T_cut + 1 / 2)) < Real.sqrt ε * Y.1 := by
      have := mul_lt_mul_of_pos_left (by linarith only [h1, h2, hr.1, S.hT_cut_R₀] : -(S.C.T_cut + 1 / 2) < Y.1) (Real.sqrt_pos.mpr hε.1)
      linarith only [this]
    exact ⟨⟨by dsimp only [scaleH]; linarith only [hlt], by dsimp only [scaleH]; linarith only [(abs_lt.mp hx_a).2, (show S.d_in_s = S.ctx.d_out / 4 from rfl), (show S.d_out_s = S.ctx.d_out / 2 from rfl), S.ctx.hd_out]⟩, hz_a, hM_a⟩
  exact ⟨hs_win, hL_w, hR_w⟩

private def Y_of (a : Adapted E) (ε : ℝ) (q : Three) : Three :=
  (q.1 / Real.sqrt ε, q.2.2 / Real.sqrt ε, height a ε q)

private lemma fromHeight_scaleH_Y_of (a : Adapted E) {ε : ℝ} (hε : 0 < ε) (q : Three) :
    fromHeight a ε (scaleH (Real.sqrt ε) (Y_of a ε q)) = q := by
  have h1 : scaleH (Real.sqrt ε) (Y_of a ε q) = toHeight a ε q :=
    Prod.ext (mul_div_cancel₀ q.1 (Real.sqrt_pos.mpr hε).ne')
      (Prod.ext (mul_div_cancel₀ q.2.2 (Real.sqrt_pos.mpr hε).ne') rfl)
  rw [h1, fromHeight_toHeight a hε.ne']

private lemma SheetCtx.Y_of_curve (S : SheetCtx A I G T R₀) (μ : Λ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    Y_of (A.a μ) ε (S.C.curve μ (Real.sqrt ε) r) = (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r) := by
  have hh_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hh_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  dsimp only [Y_of]; rw [S.C.curve_eq, hh_sq]
  have hth := toHeight_fromHeight (A.a μ) hε.ne' (Real.sqrt ε * r, Real.sqrt ε * S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)
  have h1 : (fromHeight (A.a μ) ε (Real.sqrt ε * r, Real.sqrt ε * S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 = Real.sqrt ε * r :=
    congrArg Prod.fst hth
  have h2 : (fromHeight (A.a μ) ε (Real.sqrt ε * r, Real.sqrt ε * S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).2.2 = Real.sqrt ε * S.C.Z_star μ (Real.sqrt ε) r :=
    congrArg (fun t : Three => t.2.1) hth
  have h3 : height (A.a μ) ε (fromHeight (A.a μ) ε (Real.sqrt ε * r, Real.sqrt ε * S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)) = S.C.M_star μ (Real.sqrt ε) r :=
    congrArg (fun t : Three => t.2.2) hth
  exact Prod.ext (by rw [h1, mul_div_cancel_left₀ _ hh_pos.ne'])
    (Prod.ext (by rw [h2, mul_div_cancel_left₀ _ hh_pos.ne']) h3)

private lemma SheetCtx.inc_imp (S : SheetCtx A I G T R₀)
    {μ : Λ} (hμ : μ ∈ ball μ₀ S.δ_out) {ε : ℝ} (hε : ε ∈ Ioo 0 S.ε_out)
    (q : Three)
    (hr' : (Y_of (A.a μ) ε q).1 ∈ Icc (-R₀ - 2) (R₀ + 2))
    (hZM_in : ((Y_of (A.a μ) ε q).2.1, (Y_of (A.a μ) ε q).2.2) ∈ closedBall (A.u0 μ * (Y_of (A.a μ) ε q).1, A.k_loc μ) S.C.r_b) :
    q ∈ incoming (A.a μ).s ε (S.p μ) (S.L μ ε) → S.C.F_L μ (Real.sqrt ε) (Y_of (A.a μ) ε q) = 0 := by
  have hμc := ball_subset_ball S.hδ_c hμ
  have hμt := ball_subset_ball S.hδ_t hμ
  have hμa := ball_subset_ball S.hδ_a hμ
  have hμh := ball_subset_ball S.hδ_h_le' hμ
  have hμI := ball_subset_ball S.hδ_I hμ
  have hμS := ball_subset_ball S.hδ_S hμ
  have hεI : ε ∈ Ioo (-I.ε_inv) I.ε_inv := ⟨by linarith only [hε.1, I.hε_inv], by linarith only [hε.2, S.hε_out_I]⟩
  have hεa : ε ∈ Ioo 0 A.ε_a := ⟨hε.1, by linarith only [hε.2, S.hε_out_a]⟩
  have hε_t_in : ε ∈ Icc (0 : ℝ) S.ctx.ε_t := ⟨hε.1.le, by linarith only [hε.2, S.hε_out_t]⟩
  have hh_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.1.le
  have hh_le : Real.sqrt ε ≤ S.h_out := (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le)
  have hh : Real.sqrt ε ∈ Ioo 0 S.C.h_c := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_c⟩
  have hh_h_in : Real.sqrt ε ∈ Ioo 0 S.h_h := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_h⟩
  have hh_S : Real.sqrt ε ∈ Ioo 0 S.C.S.h_H := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_S⟩
  have hh_pos : 0 < Real.sqrt ε := hh.1
  have hq_from_Y := fromHeight_scaleH_Y_of (A.a μ) hε.1
  have hY_of_curve := S.Y_of_curve μ hε.1

  rintro ⟨u_init, hu_init, n, v, hv0_eq, hvn, hv_win, hv_step⟩
  let Y := (Y_of (A.a μ) ε) q
  have hbox_L := S.C.iter_L_box μ hμc (Real.sqrt ε) hh Y.1 hr' (Y.2.1, Y.2.2) hZM_in
  have hrev : ∀ j ≤ min n (S.C.N_step μ (Real.sqrt ε)),
      v (n - j) = fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[j] Y)) := by
    intro j; induction j with
    | zero => intro _; simp [hvn, Y, hq_from_Y]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hY_next := hbox_L (j + 1) (by omega)
      have hY_cur := hbox_L j (by omega)
      have hnext_box : fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[j + 1] Y)) ∈ (A.a μ).s.box := by
        rw [A.box_eq μ hμa]; simpa [hh_sq] using hY_next.2.2.2.2
      have hstep_next : (A.a μ).s.step ε (fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[j + 1] Y))) =
          v (n - j) := by
        rw [hprev, A.step_fromHeight_eq hμa hεa (by simpa [A.box_eq μ hμa] using hnext_box)]
        have hinv := (S.C.S.inv_eq μ hμS (Real.sqrt ε) hh_S ((S.C.Φ_inv μ (Real.sqrt ε))^[j] Y) hY_cur.1 hY_cur.2.1 hY_cur.2.2.1).2
        have hGh_eq : I.Gh μ ε (scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[j] Y)) =
            scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[j + 1] Y) := by
          rw [Function.iterate_succ_apply', S.C.Φ_inv_eq]; rw [hh_sq] at hinv; exact hinv
        rw [← hGh_eq]; exact congrArg (fromHeight (A.a μ) ε) (I.Fh_Gh μ hμI ε hεI _ (by simpa [hh_sq] using hY_cur.2.2.2.1)).2
      have hsub_eq : n - j = n - (j + 1) + 1 := by omega
      have hv_s : (A.a μ).s.step ε (v (n - (j + 1))) = v (n - j) := by
        rw [hsub_eq]; exact hv_step (n - (j + 1)) (by omega)
      have hvb : v (n - (j + 1)) ∈ (A.a μ).s.box := by rcases hv_win (n - (j + 1)) (by omega) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact hb
      exact S.ctx.hstep_inj μ hμa ε ⟨hε.1.le, by linarith only [hε.2, S.hε_out_a]⟩ hvb hnext_box (hv_s.trans hstep_next.symm)
  have hN_le_n : S.C.N_step μ (Real.sqrt ε) ≤ n := by
    by_contra hlt; push_neg at hlt
    have h0 := hrev n (le_min le_rfl hlt.le)
    rw [Nat.sub_self, hv0_eq] at h0
    have hx1 : (graph (S.L μ ε) u_init).1 < -S.d_in_s := hu_init.1.2
    have hx2 : |((S.C.Φ_inv μ (Real.sqrt ε))^[n] Y).1| ≤ S.C.R_big := (hbox_L n hlt.le).1
    have hx0 : (graph (S.L μ ε) u_init).1 = Real.sqrt ε * ((S.C.Φ_inv μ (Real.sqrt ε))^[n] Y).1 := by
      have := congrArg Prod.fst h0; simpa [fromHeight, scaleH] using this
    have hbd := mul_le_mul hh_le hx2 (abs_nonneg _) S.hh_out.le
    have hneg : -(Real.sqrt ε * S.C.R_big) ≤ Real.sqrt ε * ((S.C.Φ_inv μ (Real.sqrt ε))^[n] Y).1 := by
      have := (abs_le.mp hx2).1; nlinarith only [this, hh_pos]
    have hbd2 := mul_le_mul_of_nonneg_right hh_le S.C.hR_big.le; linarith only [hx1, hx0, hneg, hbd2, S.hsmall_C, (show S.d_in_s = S.ctx.d_out / 4 from rfl), S.ctx.hd_out]
  let m₀ := n - S.C.N_step μ (Real.sqrt ε)
  have hm0_eq : v m₀ = fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) (S.C.Ψ_L μ (Real.sqrt ε) Y)) := by
    rw [S.C.Ψ_L_eq]; exact hrev (S.C.N_step μ (Real.sqrt ε)) (le_min hN_le_n le_rfl)
  have hend := S.C.end_L μ hμc (Real.sqrt ε) hh Y.1 hr' (Y.2.1, Y.2.2) hZM_in
  have hm0_x : (v m₀).1 ≤ -(Real.sqrt ε * (S.C.T_cut + 1)) := by
    have := congrArg Prod.fst hm0_eq; simp [fromHeight, scaleH] at this
    rw [this]; have := mul_le_mul_of_nonneg_left hend.1 hh_pos.le; linarith only [this]
  have hstep_inc : ∀ m < n, (v m).1 + (A.k_loc μ₀ / 4) * ε ≤ (v (m + 1)).1 := fun m hm => by
    have hw_m := S.wind_sub_box_L μ hμ ε hε (v m) (hv_win m hm.le)
    have hvb : v m ∈ (A.a μ).s.box := by rcases hv_win m hm.le with ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact hb
    have hp := S.ctx.hpFwd_bd μ hμt ε ⟨by linarith only [hε.1, S.ctx.hε_t], hε_t_in.2⟩ _ (ball_subset_closedBall hw_m)
    have hs := hv_step m hm
    rw [← fromHeight_toHeight (A.a μ) hε.1.ne' (v m),
        A.step_fromHeight_eq hμa hεa (by rw [fromHeight_toHeight (A.a μ) hε.1.ne']; simpa [A.box_eq μ hμa] using hvb)] at hs
    have hx := congrArg Prod.fst hs
    change (v m).1 + ε * A.pFwd μ ε (toHeight (A.a μ) ε (v m)) = (v (m + 1)).1 at hx
    nlinarith only [hx, hp.1, hε.1]
  have hmono : ∀ a b, a ≤ b → b ≤ n → (v a).1 ≤ (v b).1 := by
    intro a b hab hbn; induction hab with
    | refl => exact le_rfl
    | @step k hak ih =>
      have := hstep_inc k (by omega)
      linarith only [ih (by omega), this, mul_pos (by linarith only [S.hk₀] : 0 < A.k_loc μ₀ / 4) hε.1]
  have hon_L : ∀ m ≤ m₀,
      let d_m := -(v m).1
      d_m ∈ Ioc (0 : ℝ) S.d_out_s ∧ |(v m).2.2 / (v m).1 - A.u0 μ| ≤ S.ctx.r_u_win ∧
      ε / d_m ^ 2 ≤ S.ctx.ξ_trap ∧
      toHeight (A.a μ) ε (v m) = (-d_m, -d_m * ((v m).2.2 / (v m).1), m_L A G μ d_m (ε / d_m ^ 2) ((v m).2.2 / (v m).1)) := by
    intro m; induction m with
    | zero =>
      intro _; rw [hv0_eq]
      have hd_pos : 0 < -u_init.1 := by linarith only [hu_init.1.2, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
      have hξ_le : ε / (-u_init.1) ^ 2 ≤ S.ctx.ξ_trap := by
        have h1 : ε ≤ S.ctx.ξ_trap * (S.d_in_s / 2) ^ 2 := hε.2.le.trans S.hε_out_ξ
        have h2 : (S.d_in_s / 2) ^ 2 ≤ (-u_init.1) ^ 2 := by nlinarith only [hu_init.1.2, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
        exact (div_le_iff₀ (sq_pos_of_pos hd_pos)).mpr (h1.trans (mul_le_mul_of_nonneg_left h2 S.ctx.hξ_trap.le))
      refine ⟨⟨hd_pos, by simp only [graph]; linarith only [hu_init.1.1]⟩,
        hu_init.2.le.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win])), hξ_le, ?_⟩
      rw [S.graph_L_eq, toHeight_fromHeight (A.a μ) hε.1.ne']
      have hne_i : u_init.1 ≠ 0 := by linarith only [hd_pos]
      exact Prod.ext (by simp [base, fromHeight]) (Prod.ext (by simp [base, fromHeight, neg_mul, mul_div_cancel₀ _ hne_i]) (by simp [base, fromHeight, neg_sq]))
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hvm_box : v m ∈ (A.a μ).s.box := by rcases hv_win m (by omega) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact hb
      have hEx := S.exact_on_L μ hμ ε hε (-(v m).1) hprev.1 ((v m).2.2 / (v m).1) hprev.2.1 hprev.2.2.1
        (by rw [← hprev.2.2.2, fromHeight_toHeight (A.a μ) hε.1.ne']; exact hvm_box)
      have hstep_eq : v (m + 1) = fromHeight (A.a μ) ε (A.Fh μ ε (toHeight (A.a μ) ε (v m))) := by
        have hs := A.step_fromHeight_eq hμa hεa (w := toHeight (A.a μ) ε (v m)) (by rw [fromHeight_toHeight (A.a μ) hε.1.ne']; simpa [A.box_eq μ hμa] using hvm_box)
        rw [fromHeight_toHeight (A.a μ) hε.1.ne'] at hs
        rw [← hv_step m (by omega), hs]
      have hto_eq : toHeight (A.a μ) ε (v (m + 1)) = A.Fh μ ε (toHeight (A.a μ) ε (v m)) := by
        rw [hstep_eq, toHeight_fromHeight (A.a μ) hε.1.ne']
      rw [hprev.2.2.2, hEx.2] at hto_eq
      have hmx : (v (m + 1)).1 < -(Real.sqrt ε * (S.C.T_cut + 1 / 2)) := by
        have h1 := hmono (m + 1) m₀ hm (by omega)
        linarith only [h1, hm0_x, hh_pos]
      have houter : (toHeight (A.a μ) ε (v (m + 1))).1 ∈ Ioo (-S.d_out_s) (-Real.sqrt ε * S.C.T_cut) ∧
          |(toHeight (A.a μ) ε (v (m + 1))).2.1 / (toHeight (A.a μ) ε (v (m + 1))).1 - A.u0 μ| < S.ctx.r_u_win := by
        rcases hv_win (m + 1) (by omega) with ⟨_, h1, h2, _⟩ | ⟨_, h1, _, _⟩
        · exact ⟨h1, h2⟩
        · exfalso; change (v (m + 1)).1 ∈ _ at h1; linarith only [h1.1, hmx]
      have hd_next : 0 < -(v (m + 1)).1 := by
        have h1 := congrArg Prod.fst hto_eq; change (v (m + 1)).1 = -_ at h1
        rw [h1]; linarith only [hEx.1.1]
      have hξ_next : ε / (-(v (m + 1)).1) ^ 2 ≤ S.ctx.ξ_trap := by
        have h1 : Real.sqrt ε * (S.C.T_cut + 1) ≤ -(v (m + 1)).1 := by linarith only [hmx, hm0_x, hmono (m + 1) m₀ (by omega) (by omega)]
        have h2 : 1 / (S.C.T_cut + 1) ^ 2 ≤ S.ctx.ξ_trap := S.hξ_from_Tcut (S.C.T_cut + 1) (by rw [abs_of_pos (by linarith only [S.C.hT_cut_pos])])
        have h3 : (Real.sqrt ε * (S.C.T_cut + 1)) ^ 2 ≤ (-(v (m + 1)).1) ^ 2 :=
          pow_le_pow_left₀ (by have := S.C.hT_cut_pos; positivity) h1 2
        rw [mul_pow, hh_sq] at h3
        have h4 : ε / (-(v (m + 1)).1) ^ 2 ≤ 1 / (S.C.T_cut + 1) ^ 2 :=
          (div_le_div_iff₀ (sq_pos_of_pos hd_next) (sq_pos_of_pos (by linarith only [S.C.hT_cut_pos]))).mpr (by linarith only [h3])
        exact h4.trans h2
      refine ⟨⟨hd_next, by have hlo := houter.1.1; change -S.d_out_s < (v (m + 1)).1 at hlo; linarith only [hlo]⟩,
        houter.2.le, hξ_next, ?_⟩
      have hd_val : Real.exp ((Real.log (-(v m).1), ε / (-(v m).1) ^ 2 / G.ξ_L, (v m).2.2 / (v m).1) +
          (-(v m).1) • G.E_L.B μ (Real.log (-(v m).1), ε / (-(v m).1) ^ 2 / G.ξ_L, (v m).2.2 / (v m).1)
            (G.ϑ_L μ (Real.log (-(v m).1), ε / (-(v m).1) ^ 2 / G.ξ_L, (v m).2.2 / (v m).1))).1 = -(v (m + 1)).1 := by
        have := congrArg Prod.fst hto_eq; change (v (m + 1)).1 = -_ at this; linarith only [this]
      have hu_val : ((Real.log (-(v m).1), ε / (-(v m).1) ^ 2 / G.ξ_L, (v m).2.2 / (v m).1) +
          (-(v m).1) • G.E_L.B μ (Real.log (-(v m).1), ε / (-(v m).1) ^ 2 / G.ξ_L, (v m).2.2 / (v m).1)
            (G.ϑ_L μ (Real.log (-(v m).1), ε / (-(v m).1) ^ 2 / G.ξ_L, (v m).2.2 / (v m).1))).2.2 =
          (v (m + 1)).2.2 / (v (m + 1)).1 := by
        have h1 := congrArg (fun t : Three => t.2.1) hto_eq
        change (v (m + 1)).2.2 = -_ * _ at h1
        rw [hd_val] at h1; have hne : (v (m + 1)).1 ≠ 0 := by linarith only [hd_next]
        rw [neg_sq] at h1; field_simp [hne] at h1 ⊢; linarith only [h1]
      rw [hto_eq, hd_val, hu_val]
  have hm0 := (hon_L m₀ le_rfl).2.2.2
  rw [hm0_eq, toHeight_fromHeight (A.a μ) hε.1.ne'] at hm0
  have hM_eq := congrArg (fun t : Three => t.2.2) hm0
  change (S.C.Ψ_L μ (Real.sqrt ε) Y).2.2 =
    m_L A G μ (-(Real.sqrt ε * (S.C.Ψ_L μ (Real.sqrt ε) Y).1))
      (ε / (-(Real.sqrt ε * (S.C.Ψ_L μ (Real.sqrt ε) Y).1)) ^ 2)
      ((Real.sqrt ε * (S.C.Ψ_L μ (Real.sqrt ε) Y).2.1) / (Real.sqrt ε * (S.C.Ψ_L μ (Real.sqrt ε) Y).1)) at hM_eq
  rw [S.C.F_L_eq, S.C.mExact_L_eq]
  dsimp only [m_L, yCoord] at hM_eq ⊢
  have hξ_eq : ε / (-(Real.sqrt ε * (S.C.Ψ_L μ (Real.sqrt ε) Y).1)) ^ 2 / G.ξ_L =
      1 / (G.ξ_L * (S.C.Ψ_L μ (Real.sqrt ε) Y).1 ^ 2) := by
    have hne : (S.C.Ψ_L μ (Real.sqrt ε) Y).1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
    rw [neg_sq, mul_pow, hh_sq]; field_simp [hε.1.ne', G.hξ_L.ne', hne]
  have hu_eq' : (Real.sqrt ε * (S.C.Ψ_L μ (Real.sqrt ε) Y).2.1) / (Real.sqrt ε * (S.C.Ψ_L μ (Real.sqrt ε) Y).1) =
      (S.C.Ψ_L μ (Real.sqrt ε) Y).2.1 / (S.C.Ψ_L μ (Real.sqrt ε) Y).1 :=
    mul_div_mul_left _ _ hh_pos.ne'
  rw [hξ_eq, hu_eq'] at hM_eq
  rw [show -1 * Real.sqrt ε * (S.C.Ψ_L μ (Real.sqrt ε) Y).1 = -(Real.sqrt ε * (S.C.Ψ_L μ (Real.sqrt ε) Y).1) by ring]
  linarith only [hM_eq]
-- Step 2: `outgoing → C.F_R = 0` for any `q` whose `(Y_of (A.a μ) ε) q` is in the central box.

private lemma SheetCtx.out_imp (S : SheetCtx A I G T R₀)
    {μ : Λ} (hμ : μ ∈ ball μ₀ S.δ_out) {ε : ℝ} (hε : ε ∈ Ioo 0 S.ε_out)
    (q : Three)
    (hr' : (Y_of (A.a μ) ε q).1 ∈ Icc (-R₀ - 2) (R₀ + 2))
    (hZM_in : ((Y_of (A.a μ) ε q).2.1, (Y_of (A.a μ) ε q).2.2) ∈ closedBall (A.u0 μ * (Y_of (A.a μ) ε q).1, A.k_loc μ) S.C.r_b) :
    q ∈ outgoing (A.a μ).s ε (S.p μ) (S.R μ ε) → S.C.F_R μ (Real.sqrt ε) (Y_of (A.a μ) ε q) = 0 := by
  have hμc := ball_subset_ball S.hδ_c hμ
  have hμt := ball_subset_ball S.hδ_t hμ
  have hμa := ball_subset_ball S.hδ_a hμ
  have hμh := ball_subset_ball S.hδ_h_le' hμ
  have hμI := ball_subset_ball S.hδ_I hμ
  have hμS := ball_subset_ball S.hδ_S hμ
  have hεI : ε ∈ Ioo (-I.ε_inv) I.ε_inv := ⟨by linarith only [hε.1, I.hε_inv], by linarith only [hε.2, S.hε_out_I]⟩
  have hεa : ε ∈ Ioo 0 A.ε_a := ⟨hε.1, by linarith only [hε.2, S.hε_out_a]⟩
  have hε_t_in : ε ∈ Icc (0 : ℝ) S.ctx.ε_t := ⟨hε.1.le, by linarith only [hε.2, S.hε_out_t]⟩
  have hh_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.1.le
  have hh_le : Real.sqrt ε ≤ S.h_out := (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le)
  have hh : Real.sqrt ε ∈ Ioo 0 S.C.h_c := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_c⟩
  have hh_h_in : Real.sqrt ε ∈ Ioo 0 S.h_h := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_h⟩
  have hh_S : Real.sqrt ε ∈ Ioo 0 S.C.S.h_H := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_S⟩
  have hh_pos : 0 < Real.sqrt ε := hh.1
  have hq_from_Y := fromHeight_scaleH_Y_of (A.a μ) hε.1
  have hY_of_curve := S.Y_of_curve μ hε.1

  rintro ⟨u_end, hu_end, n, v, hv0, hvn, hv_win, hv_step⟩
  let Y := (Y_of (A.a μ) ε) q
  have hbox_R := S.C.iter_R_box μ hμc (Real.sqrt ε) hh Y.1 hr' (Y.2.1, Y.2.2) hZM_in
  have hfwd : ∀ j ≤ min n (S.C.N_step μ (Real.sqrt ε)),
      v j = fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_fwd μ (Real.sqrt ε))^[j] Y)) := by
    intro j; induction j with
    | zero => intro _; simp [hv0, Y, hq_from_Y]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hY_cur := hbox_R j (by omega)
      have hcur_box : fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_fwd μ (Real.sqrt ε))^[j] Y)) ∈ (A.a μ).s.box := by
        rw [A.box_eq μ hμa]; simpa [hh_sq] using hY_cur.2.2.2.2
      rw [← hv_step j (by omega), hprev, A.step_fromHeight_eq hμa hεa (by simpa [A.box_eq μ hμa] using hcur_box)]
      have hfwd_eq := (S.C.S.fwd_eq μ hμS (Real.sqrt ε) hh_S ((S.C.Φ_fwd μ (Real.sqrt ε))^[j] Y) hY_cur.1 hY_cur.2.1 hY_cur.2.2.1).2.2
      rw [Function.iterate_succ_apply', S.C.Φ_fwd_eq]; rw [hh_sq] at hfwd_eq; rw [hfwd_eq]
  have hN_le_n : S.C.N_step μ (Real.sqrt ε) ≤ n := by
    by_contra hlt; push_neg at hlt
    have hn := hfwd n (le_min le_rfl hlt.le)
    rw [hvn] at hn
    have hx1 : S.d_in_s < (graph (S.R μ ε) u_end).1 := hu_end.1.1
    have hx2 : |((S.C.Φ_fwd μ (Real.sqrt ε))^[n] Y).1| ≤ S.C.R_big := (hbox_R n hlt.le).1
    have hx0 : (graph (S.R μ ε) u_end).1 = Real.sqrt ε * ((S.C.Φ_fwd μ (Real.sqrt ε))^[n] Y).1 := by
      have := congrArg Prod.fst hn; simpa [fromHeight, scaleH] using this
    have hbd := mul_le_mul hh_le hx2 (abs_nonneg _) S.hh_out.le
    have hpos_x : Real.sqrt ε * ((S.C.Φ_fwd μ (Real.sqrt ε))^[n] Y).1 ≤ Real.sqrt ε * S.C.R_big := by
      have := (abs_le.mp hx2).2; nlinarith only [this, hh_pos]
    have hbd2 := mul_le_mul_of_nonneg_right hh_le S.C.hR_big.le; linarith only [hx1, hx0, hpos_x, hbd2, S.hsmall_C, (show S.d_in_s = S.ctx.d_out / 4 from rfl), S.ctx.hd_out]
  let N := S.C.N_step μ (Real.sqrt ε)
  have hN_eq : v N = fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) (S.C.Ψ_R μ (Real.sqrt ε) Y)) := by
    rw [S.C.Ψ_R_eq]; exact hfwd N (le_min hN_le_n le_rfl)
  have hend := S.C.end_R μ hμc (Real.sqrt ε) hh Y.1 hr' (Y.2.1, Y.2.2) hZM_in
  have hN_x : Real.sqrt ε * (S.C.T_cut + 1) ≤ (v N).1 := by
    have := congrArg Prod.fst hN_eq; simp [fromHeight, scaleH] at this
    rw [this]; exact mul_le_mul_of_nonneg_left hend.1 hh_pos.le
  have hstep_inc : ∀ m < n, (v m).1 + (A.k_loc μ₀ / 4) * ε ≤ (v (m + 1)).1 := fun m hm => by
    have hw_m := S.wind_sub_box_R μ hμ ε hε (v m) (hv_win m hm.le)
    have hvb : v m ∈ (A.a μ).s.box := by rcases hv_win m hm.le with ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact hb
    have hp := S.ctx.hpFwd_bd μ hμt ε ⟨by linarith only [hε.1, S.ctx.hε_t], hε_t_in.2⟩ _ (ball_subset_closedBall hw_m)
    have hs := hv_step m hm
    rw [← fromHeight_toHeight (A.a μ) hε.1.ne' (v m),
        A.step_fromHeight_eq hμa hεa (by rw [fromHeight_toHeight (A.a μ) hε.1.ne']; simpa [A.box_eq μ hμa] using hvb)] at hs
    have hx := congrArg Prod.fst hs
    change (v m).1 + ε * A.pFwd μ ε (toHeight (A.a μ) ε (v m)) = (v (m + 1)).1 at hx
    nlinarith only [hx, hp.1, hε.1]
  have hmono : ∀ a b, a ≤ b → b ≤ n → (v a).1 ≤ (v b).1 := by
    intro a b hab hbn; induction hab with
    | refl => exact le_rfl
    | @step k hak ih =>
      have := hstep_inc k (by omega)
      linarith only [ih (by omega), this, mul_pos (by linarith only [S.hk₀] : 0 < A.k_loc μ₀ / 4) hε.1]
  -- Backward induction from `n` down to `N`: `v (n - k)` lies in `U_R_outer` and on `m_R`!
  have hon_R : ∀ k ≤ n - N,
      let m := n - k
      let d_m := (v m).1
      d_m ∈ Ioc (0 : ℝ) S.d_out_s ∧ |(v m).2.2 / (v m).1 - A.u0 μ| ≤ S.ctx.r_u_win ∧
      ε / d_m ^ 2 ≤ S.ctx.ξ_trap ∧
      toHeight (A.a μ) ε (v m) = (d_m, d_m * ((v m).2.2 / (v m).1), m_R A G μ d_m (ε / d_m ^ 2) ((v m).2.2 / (v m).1)) := by
    intro k; induction k with
    | zero =>
      intro _; simp only [Nat.sub_zero]; rw [hvn]
      have hd_pos : 0 < u_end.1 := by linarith only [hu_end.1.1, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
      have hξ_le : ε / u_end.1 ^ 2 ≤ S.ctx.ξ_trap := by
        have h1 : ε ≤ S.ctx.ξ_trap * (S.d_in_s / 2) ^ 2 := hε.2.le.trans S.hε_out_ξ
        have h2 : (S.d_in_s / 2) ^ 2 ≤ u_end.1 ^ 2 := by nlinarith only [hu_end.1.1, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]
        exact (div_le_iff₀ (sq_pos_of_pos hd_pos)).mpr (h1.trans (mul_le_mul_of_nonneg_left h2 S.ctx.hξ_trap.le))
      refine ⟨⟨hd_pos, hu_end.1.2.le⟩,
        hu_end.2.le.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win])), hξ_le, ?_⟩
      rw [S.graph_R_eq, toHeight_fromHeight (A.a μ) hε.1.ne']
      exact Prod.ext (by simp [base, fromHeight]) (Prod.ext (by simp [base, fromHeight, mul_div_cancel₀ _ hd_pos.ne']) (by simp [base, fromHeight]))
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hm_eq : n - k = n - (k + 1) + 1 := by omega
      have hvm_box : v (n - (k + 1)) ∈ (A.a μ).s.box := by
        rcases hv_win (n - (k + 1)) (by omega) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact hb
      have hvp_box : v (n - k) ∈ (A.a μ).s.box := by
        rcases hv_win (n - k) (by omega) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact hb
      have hEx := S.exact_on_R μ hμ ε hε (v (n - k)).1 hprev.1 ((v (n - k)).2.2 / (v (n - k)).1)
        hprev.2.1 hprev.2.2.1 (by rw [← hprev.2.2.2, fromHeight_toHeight (A.a μ) hε.1.ne']; exact hvp_box)
      have hvp_win := S.wind_sub_box_R μ hμ ε hε (v (n - k)) (hv_win (n - k) (by omega))
      have hvm_win := S.wind_sub_box_R μ hμ ε hε (v (n - (k + 1))) (hv_win (n - (k + 1)) (by omega))
      have hstep_eq : A.Fh μ ε (toHeight (A.a μ) ε (v (n - (k + 1)))) = toHeight (A.a μ) ε (v (n - k)) := by
        have hs : (A.a μ).s.step ε (v (n - (k + 1))) = v (n - k) := by rw [hm_eq]; exact hv_step (n - (k + 1)) (by omega)
        rw [← fromHeight_toHeight (A.a μ) hε.1.ne' (v (n - (k + 1))),
            A.step_fromHeight_eq hμa hεa (by rw [fromHeight_toHeight (A.a μ) hε.1.ne']; simpa [A.box_eq μ hμa] using hvm_box)] at hs
        rw [← hs, toHeight_fromHeight (A.a μ) hε.1.ne']
      have hto_eq : toHeight (A.a μ) ε (v (n - (k + 1))) = I.Gh μ ε (toHeight (A.a μ) ε (v (n - k))) := by
        have hgf := I.Gh_Fh μ hμI ε hεI _ (ball_subset_ball S.ctx.hr_win_I hvm_win)
          (by rw [hstep_eq]; exact ball_subset_ball S.ctx.hr_win_I hvp_win)
        rw [hstep_eq] at hgf; exact hgf.symm
      rw [hprev.2.2.2, hEx.2] at hto_eq
      have hmx : Real.sqrt ε * (S.C.T_cut + 1 / 2) < (v (n - (k + 1))).1 := by
        have h1 := hmono N (n - (k + 1)) (by omega) (by omega)
        linarith only [h1, hN_x, hh_pos]
      have houter : (toHeight (A.a μ) ε (v (n - (k + 1)))).1 ∈ Ioo (Real.sqrt ε * S.C.T_cut) S.d_out_s ∧
          |(toHeight (A.a μ) ε (v (n - (k + 1)))).2.1 / (toHeight (A.a μ) ε (v (n - (k + 1)))).1 - A.u0 μ| < S.ctx.r_u_win := by
        rcases hv_win (n - (k + 1)) (by omega) with ⟨_, h1, h2, _⟩ | ⟨_, h1, _, _⟩
        · exact ⟨h1, h2⟩
        · exfalso; change (v (n - (k + 1))).1 ∈ _ at h1; linarith only [h1.2, hmx]
      have hd_next : 0 < (v (n - (k + 1))).1 := by
        have h1 := congrArg Prod.fst hto_eq; change (v (n - (k + 1))).1 = _ at h1
        rw [h1]; exact hEx.1.1
      have hξ_next : ε / (v (n - (k + 1))).1 ^ 2 ≤ S.ctx.ξ_trap := by
        have h1 : Real.sqrt ε * (S.C.T_cut + 1) ≤ (v (n - (k + 1))).1 := by
          have hN' := hmono N (n - (k + 1)) (by omega) (by omega)
          linarith only [hN', hN_x]
        have h2 : 1 / (S.C.T_cut + 1) ^ 2 ≤ S.ctx.ξ_trap := S.hξ_from_Tcut (S.C.T_cut + 1) (by rw [abs_of_pos (by linarith only [S.C.hT_cut_pos])])
        have h3 : (Real.sqrt ε * (S.C.T_cut + 1)) ^ 2 ≤ (v (n - (k + 1))).1 ^ 2 :=
          pow_le_pow_left₀ (by have := S.C.hT_cut_pos; positivity) h1 2
        rw [mul_pow, hh_sq] at h3
        have h4 : ε / (v (n - (k + 1))).1 ^ 2 ≤ 1 / (S.C.T_cut + 1) ^ 2 :=
          (div_le_div_iff₀ (sq_pos_of_pos hd_next) (sq_pos_of_pos (by linarith only [S.C.hT_cut_pos]))).mpr (by linarith only [h3])
        exact h4.trans h2
      refine ⟨⟨hd_next, by have hhi := houter.1.2; change (v (n - (k + 1))).1 < S.d_out_s at hhi; exact hhi.le⟩, houter.2.le, hξ_next, ?_⟩
      have hd_val : Real.exp _ = (v (n - (k + 1))).1 := (congrArg Prod.fst hto_eq).symm
      have hu_val : ((Real.log (v (n - k)).1, ε / (v (n - k)).1 ^ 2 / G.ξ_R, (v (n - k)).2.2 / (v (n - k)).1) +
          (v (n - k)).1 • G.E_R.B μ (Real.log (v (n - k)).1, ε / (v (n - k)).1 ^ 2 / G.ξ_R, (v (n - k)).2.2 / (v (n - k)).1)
            (G.ϑ_R μ (Real.log (v (n - k)).1, ε / (v (n - k)).1 ^ 2 / G.ξ_R, (v (n - k)).2.2 / (v (n - k)).1))).2.2 =
          (v (n - (k + 1))).2.2 / (v (n - (k + 1))).1 := by
        have h1 := congrArg (fun t : Three => t.2.1) hto_eq
        change (v (n - (k + 1))).2.2 = _ * _ at h1
        rw [hd_val] at h1; field_simp [hd_next.ne'] at h1 ⊢; linarith only [h1]
      rw [hto_eq, hd_val, hu_val]
  have hN_on := (hon_R (n - N) le_rfl).2.2.2
  rw [show n - (n - N) = N by omega, hN_eq, toHeight_fromHeight (A.a μ) hε.1.ne'] at hN_on
  have hM_eq := congrArg (fun t : Three => t.2.2) hN_on
  change (S.C.Ψ_R μ (Real.sqrt ε) Y).2.2 =
    m_R A G μ (Real.sqrt ε * (S.C.Ψ_R μ (Real.sqrt ε) Y).1)
      (ε / (Real.sqrt ε * (S.C.Ψ_R μ (Real.sqrt ε) Y).1) ^ 2)
      ((Real.sqrt ε * (S.C.Ψ_R μ (Real.sqrt ε) Y).2.1) / (Real.sqrt ε * (S.C.Ψ_R μ (Real.sqrt ε) Y).1)) at hM_eq
  rw [S.C.F_R_eq, S.C.mExact_R_eq]
  dsimp only [m_R, yCoord] at hM_eq ⊢
  have hξ_eq : ε / (Real.sqrt ε * (S.C.Ψ_R μ (Real.sqrt ε) Y).1) ^ 2 / G.ξ_R =
      1 / (G.ξ_R * (S.C.Ψ_R μ (Real.sqrt ε) Y).1 ^ 2) := by
    have hne : (S.C.Ψ_R μ (Real.sqrt ε) Y).1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
    rw [mul_pow, hh_sq]; field_simp [hε.1.ne', G.hξ_R.ne', hne]
  have hu_eq' : (Real.sqrt ε * (S.C.Ψ_R μ (Real.sqrt ε) Y).2.1) / (Real.sqrt ε * (S.C.Ψ_R μ (Real.sqrt ε) Y).1) =
      (S.C.Ψ_R μ (Real.sqrt ε) Y).2.1 / (S.C.Ψ_R μ (Real.sqrt ε) Y).1 :=
    mul_div_mul_left _ _ hh_pos.ne'
  rw [hξ_eq, hu_eq'] at hM_eq
  rw [one_mul]; linarith only [hM_eq]
-- Step 3: `C.F_L = 0 → q ∈ incoming` (given central iterates in `L.window` and `|W_L.u - u₀| ≤ r_trap`).

private lemma SheetCtx.L_from_W (S : SheetCtx A I G T R₀)
    {μ : Λ} (hμ : μ ∈ ball μ₀ S.δ_out) {ε : ℝ} (hε : ε ∈ Ioo 0 S.ε_out)
    (q : Three)
    (hr' : (Y_of (A.a μ) ε q).1 ∈ Icc (-R₀ - 2) (R₀ + 2))
    (hZM_in : ((Y_of (A.a μ) ε q).2.1, (Y_of (A.a μ) ε q).2.2) ∈ closedBall (A.u0 μ * (Y_of (A.a μ) ε q).1, A.k_loc μ) S.C.r_b)
    (hwin_mid : ∀ j ≤ S.C.N_step μ (Real.sqrt ε), fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[j] (Y_of (A.a μ) ε q))) ∈ (S.L μ ε).window)
    (hW_u : |(S.C.Ψ_L μ (Real.sqrt ε) (Y_of (A.a μ) ε q)).2.1 / (S.C.Ψ_L μ (Real.sqrt ε) (Y_of (A.a μ) ε q)).1 - A.u0 μ| ≤ S.ctx.r_trap)
    (hFL0 : S.C.F_L μ (Real.sqrt ε) (Y_of (A.a μ) ε q) = 0) :
    q ∈ incoming (A.a μ).s ε (S.p μ) (S.L μ ε) := by
  have hμc := ball_subset_ball S.hδ_c hμ
  have hμt := ball_subset_ball S.hδ_t hμ
  have hμa := ball_subset_ball S.hδ_a hμ
  have hμh := ball_subset_ball S.hδ_h_le' hμ
  have hμI := ball_subset_ball S.hδ_I hμ
  have hμS := ball_subset_ball S.hδ_S hμ
  have hεI : ε ∈ Ioo (-I.ε_inv) I.ε_inv := ⟨by linarith only [hε.1, I.hε_inv], by linarith only [hε.2, S.hε_out_I]⟩
  have hεa : ε ∈ Ioo 0 A.ε_a := ⟨hε.1, by linarith only [hε.2, S.hε_out_a]⟩
  have hε_t_in : ε ∈ Icc (0 : ℝ) S.ctx.ε_t := ⟨hε.1.le, by linarith only [hε.2, S.hε_out_t]⟩
  have hh_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.1.le
  have hh_le : Real.sqrt ε ≤ S.h_out := (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le)
  have hh : Real.sqrt ε ∈ Ioo 0 S.C.h_c := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_c⟩
  have hh_h_in : Real.sqrt ε ∈ Ioo 0 S.h_h := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_h⟩
  have hh_S : Real.sqrt ε ∈ Ioo 0 S.C.S.h_H := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_S⟩
  have hh_pos : 0 < Real.sqrt ε := hh.1
  have hq_from_Y := fromHeight_scaleH_Y_of (A.a μ) hε.1
  have hY_of_curve := S.Y_of_curve μ hε.1

  let Y := (Y_of (A.a μ) ε) q
  let N := S.C.N_step μ (Real.sqrt ε)
  let W_L := S.C.Ψ_L μ (Real.sqrt ε) Y
  have hend := S.C.end_L μ hμc (Real.sqrt ε) hh Y.1 hr' (Y.2.1, Y.2.2) hZM_in
  have hbox_N := S.C.iter_L_box μ hμc (Real.sqrt ε) hh Y.1 hr' (Y.2.1, Y.2.2) hZM_in N le_rfl
  let d₀ := (-Real.sqrt ε) * W_L.1
  let u₀ := W_L.2.1 / W_L.1
  have hd0_pos : 0 < d₀ := by
    have := mul_pos hh_pos (by linarith only [hend.1, S.C.hT_cut_pos] : 0 < -W_L.1); dsimp [d₀]; linarith only [this]
  have hd0_le : d₀ ≤ S.d_in_s / 2 := by
    have h1 : -W_L.1 ≤ S.C.R_big := by
      rw [← abs_of_neg (by linarith only [hend.1, S.C.hT_cut_pos])]; dsimp only [W_L]; rw [S.C.Ψ_L_eq]; exact hbox_N.1
    have h2 : d₀ ≤ Real.sqrt ε * S.C.R_big := by dsimp [d₀]; nlinarith only [h1, hh_pos]
    linarith only [h2, mul_le_mul_of_nonneg_right hh_le S.C.hR_big.le, S.hsmall_C, (show S.d_in_s = S.ctx.d_out / 4 from rfl), S.ctx.hd_out]
  have hξ0_le : ε / d₀ ^ 2 ≤ S.ctx.ξ_trap := by
    have h1 : 1 / W_L.1 ^ 2 ≤ S.ctx.ξ_trap := S.hξ_from_Tcut W_L.1 (by rw [abs_of_neg (by linarith only [hend.1, S.C.hT_cut_pos])]; linarith only [hend.1])
    have heq : ε / d₀ ^ 2 = 1 / W_L.1 ^ 2 := by
      have hne : W_L.1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
      dsimp [d₀]; rw [neg_mul, neg_sq, mul_pow, hh_sq]; field_simp [hε.1.ne', hne]
    rw [heq]; exact h1
  have hW_m : W_L.2.2 = m_L A G μ d₀ (ε / d₀ ^ 2) u₀ := by
    rw [S.C.F_L_eq, S.C.mExact_L_eq] at hFL0
    dsimp only [m_L, yCoord] at hFL0 ⊢
    have hne : W_L.1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
    have heq : ε / d₀ ^ 2 / G.ξ_L = 1 / (G.ξ_L * W_L.1 ^ 2) := by
      dsimp [d₀]; rw [neg_mul, neg_sq, mul_pow, hh_sq]; field_simp [hε.1.ne', G.hξ_L.ne', hne]
    rw [heq]; rw [show -1 * Real.sqrt ε * W_L.1 = d₀ by dsimp [d₀]; ring] at hFL0; linarith only [hFL0]
  have hW_pt : fromHeight (A.a μ) ε (-d₀, -d₀ * u₀, m_L A G μ d₀ (ε / d₀ ^ 2) u₀) =
      fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) W_L) := by
    congr 1; have hne : W_L.1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
    exact Prod.ext (by dsimp [d₀, scaleH]; ring)
      (Prod.ext (by dsimp [d₀, u₀, scaleH]; field_simp [hne]) hW_m.symm)
  -- Helper: a trapped point with `d ∈ [d₀, d_out)` lies in `L.window` (outer part).
  have hpt_in_Lwin : ∀ d_v u, d₀ ≤ d_v → d_v < S.d_out_s → |u - A.u0 μ| < S.ctx.r_trap →
      ε / d_v ^ 2 ≤ S.ctx.ξ_trap →
      fromHeight (A.a μ) ε (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u) ∈ (S.L μ ε).window := by
    intro d_v u hd_ge hd_lt hu_lt hξ_le
    have hd_p : 0 < d_v := lt_of_lt_of_le hd0_pos hd_ge
    have hw_in := S.ctx.m_in_win false hμt hε.1 hd_p (hd_lt.le.trans (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out])) hξ_le
      (hu_lt.le.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win])))
    simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hw_in
    left; refine ⟨by simpa [neg_mul] using hw_in.2.1, ?_⟩
    rw [toHeight_fromHeight (A.a μ) hε.1.ne']
    have hM_dist : |m_L A G μ d_v (ε / d_v ^ 2) u - A.k_loc μ₀| < S.ctx.r_M_win := hw_in.2.2
    refine ⟨⟨by linarith only [hd_lt], ?_⟩, ?_, hM_dist⟩
    · have hd0_gt : Real.sqrt ε * (S.C.T_cut + 1) ≤ d₀ := by
        have := mul_le_mul_of_nonneg_left hend.1 hh_pos.le; dsimp [d₀]; linarith only [this]
      linarith only [hd_ge, hd0_gt, hh_pos]
    · have : -d_v * u / -d_v = u := mul_div_cancel_left₀ u (by linarith only [hd_p])
      rw [this]; exact lt_of_lt_of_le hu_lt (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win]))
  -- Build chain of length `k` from `(d_k, u_k)` with `d_k ∈ (d_in, d_out)` to `W_L`.
  have hreach_outer' : ∀ (B : ℕ) (d_v u : ℝ), d₀ ≤ d_v → d_v ≤ S.d_in_s → |u - A.u0 μ| ≤ S.ctx.r_trap →
      ε / d_v ^ 2 ≤ S.ctx.ξ_trap →
      fromHeight (A.a μ) ε (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u) ∈ (S.L μ ε).window →
      S.d_in_s + (A.k_loc μ₀ / 4) * ε - d_v ≤ (B : ℝ) * ((A.k_loc μ₀ / 4) * ε) →
      ∃ u_p ∈ (S.p μ).left,
        reaches (A.a μ).s ε (S.L μ ε) (graph (S.L μ ε) u_p)
          (fromHeight (A.a μ) ε (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u)) := by
    intro B; induction B with
    | zero =>
      intro d_v u _ hd_le _ _ _ hB
      exfalso; simp only [Nat.cast_zero, zero_mul] at hB
      linarith only [hB, hd_le, mul_pos (by linarith only [S.hk₀] : 0 < A.k_loc μ₀ / 4) hε.1]
    | succ B ih =>
      intro d_v u hd_ge hd_le hu_le hξ_le hcur_win hB
      have hd_p : 0 < d_v := lt_of_lt_of_le hd0_pos hd_ge
      obtain ⟨d', u', hd'_in, hu'_lt, hd'_lo, hd'_hi, hst_eq⟩ :=
        S.ctx.L_trap_pred hμt hε.1 hd_p (by dsimp [SheetCtx.d_in_s] at *; linarith only [hd_le, S.ctx.hd_out]) hξ_le hu_le
      have hstep_sm : (4 * A.k_loc μ₀) * ε ≤ S.d_in_s / 4 :=
        (mul_le_mul_of_nonneg_left hε.2.le (by linarith only [S.hk₀])).trans (S.hsmall_out.trans (min_le_right _ _))
      have hd'_lt_out : d' < S.d_out_s := by linarith only [hd'_hi, hd_le, hstep_sm, (show S.d_in_s = S.ctx.d_out / 4 from rfl), (show S.d_out_s = S.ctx.d_out / 2 from rfl), S.ctx.hd_out]
      have hξ'_le : ε / d' ^ 2 ≤ S.ctx.ξ_trap :=
        (div_le_div_of_nonneg_left hε.1.le (sq_pos_of_pos hd_p) (pow_le_pow_left₀ hd_p.le hd'_in.1.le 2)).trans hξ_le
      have hpt_win : fromHeight (A.a μ) ε (-d', -d' * u', m_L A G μ d' (ε / d' ^ 2) u') ∈ (S.L μ ε).window :=
        hpt_in_Lwin d' u' (hd_ge.trans hd'_in.1.le) hd'_lt_out hu'_lt hξ'_le
      by_cases hd'_gt : S.d_in_s < d'
      · refine ⟨(-d', -d' * u'), ⟨⟨by linarith only [hd'_lt_out], by linarith only [hd'_gt]⟩, ?_⟩, 1,
          fun j => if j = 0 then fromHeight (A.a μ) ε (-d', -d' * u', m_L A G μ d' (ε / d' ^ 2) u')
                   else fromHeight (A.a μ) ε (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u),
          ?_, by simp, ?_, ?_⟩
        · rw [show -d' * u' / -d' = u' by field_simp [(lt_trans hd_p hd'_in.1).ne']]; exact hu'_lt
        · simp only [↓reduceIte, S.graph_L_eq]; congr 1
          have hne' : d' ≠ 0 := (lt_trans hd_p hd'_in.1).ne'
          exact Prod.ext (by simp [base, fromHeight]) (Prod.ext (by simp [base, fromHeight, mul_div_cancel_left₀ _ hne']) (by simp [base, fromHeight, neg_sq, mul_div_cancel_left₀ _ hne']))
        · intro j hj; by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte, hpt_win, hcur_win]
        · intro j hj; obtain rfl : j = 0 := by omega
          exact hst_eq
      · push_neg at hd'_gt
        obtain ⟨u_p, hu_p, k, w, hw0, hwk, hw_win, hw_step⟩ :=
          ih d' u' (hd_ge.trans hd'_in.1.le) hd'_gt hu'_lt.le hξ'_le hpt_win (by push_cast at hB; linarith only [hB, hd'_lo])
        refine ⟨u_p, hu_p, k + 1,
          fun j => if j ≤ k then w j else fromHeight (A.a μ) ε (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u),
          by simp [hw0], by simp, ?_, ?_⟩
        · intro j hj; by_cases hjk : j ≤ k
          · simp [hjk, hw_win j hjk]
          · simp only [hjk, ↓reduceIte, hcur_win]
        · intro j hj; by_cases hjk : j < k
          · simp only [hjk.le, show j + 1 ≤ k by omega, ↓reduceIte, hw_step j hjk]
          · obtain rfl : j = k := by omega
            change (A.a μ).s.step ε (if j ≤ j then w j else _) = (if j + 1 ≤ j then w (j + 1) else _)
            simp only [le_rfl, show ¬(j + 1 ≤ j) by omega, ↓reduceIte, hwk]
            exact hst_eq
  let B₀ := Nat.ceil ((S.d_in_s + (A.k_loc μ₀ / 4) * ε - d₀) / ((A.k_loc μ₀ / 4) * ε))
  have hB₀ : S.d_in_s + (A.k_loc μ₀ / 4) * ε - d₀ ≤ (B₀ : ℝ) * ((A.k_loc μ₀ / 4) * ε) := by
    have hstep_p : 0 < (A.k_loc μ₀ / 4) * ε := mul_pos (by linarith only [S.hk₀]) hε.1
    exact (div_le_iff₀ hstep_p).mp (Nat.le_ceil _)
  have hW_win : fromHeight (A.a μ) ε (-d₀, -d₀ * u₀, m_L A G μ d₀ (ε / d₀ ^ 2) u₀) ∈ (S.L μ ε).window := by
    rw [hW_pt]; dsimp only [W_L]; rw [S.C.Ψ_L_eq]; exact hwin_mid N le_rfl
  obtain ⟨u_p, hu_p, k, w, hw0, hwk, hw_win, hw_step⟩ :=
    hreach_outer' B₀ d₀ u₀ le_rfl (by linarith only [hd0_le, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]) hW_u hξ0_le hW_win hB₀
  -- Concatenate `w` (length `k`) with `j ↦ fromHeight (scaleH (Φ_inv^[N - j] Y))` (length `N`).
  refine ⟨u_p, hu_p, k + N,
    fun j => if j ≤ k then w j
             else fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[k + N - j] Y)),
    by simp [hw0],
    by by_cases hN0 : N = 0
       · simp only [hN0, Nat.add_zero, le_rfl, ↓reduceIte, hwk, hW_pt]; dsimp only [W_L]; rw [S.C.Ψ_L_eq, show S.C.N_step μ (Real.sqrt ε) = 0 from hN0]; exact hq_from_Y q
       · simp only [show ¬(k + N ≤ k) by omega, ↓reduceIte, Nat.add_sub_cancel_left, Nat.sub_self, Function.iterate_zero_apply]; exact hq_from_Y q,
    ?_, ?_⟩
  · intro j hj; by_cases hjk : j ≤ k
    · simp [hjk, hw_win j hjk]
    · simp only [hjk, ↓reduceIte]; exact hwin_mid (k + N - j) (by omega)
  · intro j hj; by_cases hjk : j < k
    · simp [hjk.le, show j + 1 ≤ k by omega, hw_step j hjk]
    · have hj_eq : j = k ∨ k < j := by omega
      rcases hj_eq with hj_k | hgt
      · simp only [hj_k, le_rfl, ↓reduceIte, show ¬(k + 1 ≤ k) by omega, hwk, hW_pt, S.C.Ψ_L_eq]
        have hidx : k + N - (k + 1) = N - 1 := by omega
        have hN_pos : 1 ≤ N := S.C.hN_step_pos μ hμc (Real.sqrt ε) hh
        rw [hidx]
        have hY_cur := S.C.iter_L_box μ hμc (Real.sqrt ε) hh Y.1 hr' (Y.2.1, Y.2.2) hZM_in (N - 1) (by omega)
        have hY_next := S.C.iter_L_box μ hμc (Real.sqrt ε) hh Y.1 hr' (Y.2.1, Y.2.2) hZM_in N le_rfl
        have hnext_box : fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[N] Y)) ∈ (A.a μ).s.box := by
          rw [A.box_eq μ hμa]; simpa [hh_sq] using hY_next.2.2.2.2
        rw [A.step_fromHeight_eq hμa hεa (w := scaleH (Real.sqrt ε) W_L) (by dsimp only [W_L]; rw [S.C.Ψ_L_eq, ← A.box_eq μ hμa]; exact hnext_box)]
        have hinv := (S.C.S.inv_eq μ hμS (Real.sqrt ε) hh_S ((S.C.Φ_inv μ (Real.sqrt ε))^[N - 1] Y) hY_cur.1 hY_cur.2.1 hY_cur.2.2.1).2
        have hGh_eq : I.Gh μ ε (scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[N - 1] Y)) =
            scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[N] Y) := by
          have hsucc : N = (N - 1) + 1 := by omega
          rw [hsucc, Function.iterate_succ_apply', S.C.Φ_inv_eq]; rw [hh_sq] at hinv; exact hinv
        have hW_eq : scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[N] Y) = scaleH (Real.sqrt ε) W_L := by
          dsimp only [W_L, N]; rw [S.C.Ψ_L_eq]
        rw [← hW_eq, ← hGh_eq, (I.Fh_Gh μ hμI ε hεI _ hY_cur.2.2.2.1).2]
      · simp only [show ¬(j ≤ k) by omega, show ¬(j + 1 ≤ k) by omega, ↓reduceIte]
        have hidx : k + N - j = (k + N - (j + 1)) + 1 := by omega
        have hY_cur := S.C.iter_L_box μ hμc (Real.sqrt ε) hh Y.1 hr' (Y.2.1, Y.2.2) hZM_in (k + N - (j + 1)) (by omega)
        have hY_next := S.C.iter_L_box μ hμc (Real.sqrt ε) hh Y.1 hr' (Y.2.1, Y.2.2) hZM_in (k + N - j) (by omega)
        have hnext_box : fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[k + N - j] Y)) ∈ (A.a μ).s.box := by
          rw [A.box_eq μ hμa]; simpa [hh_sq] using hY_next.2.2.2.2
        rw [A.step_fromHeight_eq hμa hεa (by simpa [A.box_eq μ hμa] using hnext_box)]
        have hinv := (S.C.S.inv_eq μ hμS (Real.sqrt ε) hh_S ((S.C.Φ_inv μ (Real.sqrt ε))^[k + N - (j + 1)] Y) hY_cur.1 hY_cur.2.1 hY_cur.2.2.1).2
        have hGh_eq : I.Gh μ ε (scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[k + N - (j + 1)] Y)) =
            scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[k + N - j] Y) := by
          rw [hidx, Function.iterate_succ_apply', S.C.Φ_inv_eq]; rw [hh_sq] at hinv; exact hinv
        rw [← hGh_eq, (I.Fh_Gh μ hμI ε hεI _ hY_cur.2.2.2.1).2]
-- Step 4: `C.F_R = 0 → q ∈ outgoing` (symmetric!).

private lemma SheetCtx.R_from_W (S : SheetCtx A I G T R₀)
    {μ : Λ} (hμ : μ ∈ ball μ₀ S.δ_out) {ε : ℝ} (hε : ε ∈ Ioo 0 S.ε_out)
    (q : Three)
    (hr' : (Y_of (A.a μ) ε q).1 ∈ Icc (-R₀ - 2) (R₀ + 2))
    (hZM_in : ((Y_of (A.a μ) ε q).2.1, (Y_of (A.a μ) ε q).2.2) ∈ closedBall (A.u0 μ * (Y_of (A.a μ) ε q).1, A.k_loc μ) S.C.r_b)
    (hwin_mid : ∀ j ≤ S.C.N_step μ (Real.sqrt ε), fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_fwd μ (Real.sqrt ε))^[j] (Y_of (A.a μ) ε q))) ∈ (S.R μ ε).window)
    (hW_u : |(S.C.Ψ_R μ (Real.sqrt ε) (Y_of (A.a μ) ε q)).2.1 / (S.C.Ψ_R μ (Real.sqrt ε) (Y_of (A.a μ) ε q)).1 - A.u0 μ| ≤ S.ctx.r_trap)
    (hFR0 : S.C.F_R μ (Real.sqrt ε) (Y_of (A.a μ) ε q) = 0) :
    q ∈ outgoing (A.a μ).s ε (S.p μ) (S.R μ ε) := by
  have hμc := ball_subset_ball S.hδ_c hμ
  have hμt := ball_subset_ball S.hδ_t hμ
  have hμa := ball_subset_ball S.hδ_a hμ
  have hμh := ball_subset_ball S.hδ_h_le' hμ
  have hμI := ball_subset_ball S.hδ_I hμ
  have hμS := ball_subset_ball S.hδ_S hμ
  have hεI : ε ∈ Ioo (-I.ε_inv) I.ε_inv := ⟨by linarith only [hε.1, I.hε_inv], by linarith only [hε.2, S.hε_out_I]⟩
  have hεa : ε ∈ Ioo 0 A.ε_a := ⟨hε.1, by linarith only [hε.2, S.hε_out_a]⟩
  have hε_t_in : ε ∈ Icc (0 : ℝ) S.ctx.ε_t := ⟨hε.1.le, by linarith only [hε.2, S.hε_out_t]⟩
  have hh_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.1.le
  have hh_le : Real.sqrt ε ≤ S.h_out := (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le)
  have hh : Real.sqrt ε ∈ Ioo 0 S.C.h_c := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_c⟩
  have hh_h_in : Real.sqrt ε ∈ Ioo 0 S.h_h := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_h⟩
  have hh_S : Real.sqrt ε ∈ Ioo 0 S.C.S.h_H := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_S⟩
  have hh_pos : 0 < Real.sqrt ε := hh.1
  have hq_from_Y := fromHeight_scaleH_Y_of (A.a μ) hε.1
  have hY_of_curve := S.Y_of_curve μ hε.1

  let Y := (Y_of (A.a μ) ε) q
  let N := S.C.N_step μ (Real.sqrt ε)
  let W_R := S.C.Ψ_R μ (Real.sqrt ε) Y
  have hend := S.C.end_R μ hμc (Real.sqrt ε) hh Y.1 hr' (Y.2.1, Y.2.2) hZM_in
  have hbox_N := S.C.iter_R_box μ hμc (Real.sqrt ε) hh Y.1 hr' (Y.2.1, Y.2.2) hZM_in N le_rfl
  let d₀ := Real.sqrt ε * W_R.1
  let u₀ := W_R.2.1 / W_R.1
  have hd0_pos : 0 < d₀ := mul_pos hh_pos (by linarith only [hend.1, S.C.hT_cut_pos])
  have hd0_le : d₀ ≤ S.d_in_s / 2 := by
    have h1 : W_R.1 ≤ S.C.R_big := (le_abs_self _).trans (by dsimp only [W_R]; rw [S.C.Ψ_R_eq]; exact hbox_N.1)
    have h2 : d₀ ≤ Real.sqrt ε * S.C.R_big := mul_le_mul_of_nonneg_left h1 hh_pos.le
    linarith only [h2, mul_le_mul_of_nonneg_right hh_le S.C.hR_big.le, S.hsmall_C, (show S.d_in_s = S.ctx.d_out / 4 from rfl), S.ctx.hd_out]
  have hξ0_le : ε / d₀ ^ 2 ≤ S.ctx.ξ_trap := by
    have h1 : 1 / W_R.1 ^ 2 ≤ S.ctx.ξ_trap := S.hξ_from_Tcut W_R.1 (by rw [abs_of_pos (by linarith only [hend.1, S.C.hT_cut_pos])]; exact hend.1)
    have heq : ε / d₀ ^ 2 = 1 / W_R.1 ^ 2 := by
      have hne : W_R.1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
      dsimp [d₀]; rw [mul_pow, hh_sq]; field_simp [hε.1.ne', hne]
    rw [heq]; exact h1
  have hW_m : W_R.2.2 = m_R A G μ d₀ (ε / d₀ ^ 2) u₀ := by
    rw [S.C.F_R_eq, S.C.mExact_R_eq] at hFR0
    dsimp only [m_R, yCoord] at hFR0 ⊢
    have hne : W_R.1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
    have heq : ε / d₀ ^ 2 / G.ξ_R = 1 / (G.ξ_R * W_R.1 ^ 2) := by
      dsimp [d₀]; rw [mul_pow, hh_sq]; field_simp [hε.1.ne', G.hξ_R.ne', hne]
    rw [heq]; rw [show (1 : ℝ) * Real.sqrt ε * W_R.1 = d₀ by dsimp [d₀]; ring] at hFR0; linarith only [hFR0]
  have hW_pt : fromHeight (A.a μ) ε (d₀, d₀ * u₀, m_R A G μ d₀ (ε / d₀ ^ 2) u₀) =
      fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) W_R) := by
    congr 1; have hne : W_R.1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
    exact Prod.ext rfl (Prod.ext (by dsimp [d₀, u₀, scaleH]; field_simp [hne]) hW_m.symm)
  have hpt_in_Rwin : ∀ d_v u, d₀ ≤ d_v → d_v < S.d_out_s → |u - A.u0 μ| < S.ctx.r_trap →
      ε / d_v ^ 2 ≤ S.ctx.ξ_trap →
      fromHeight (A.a μ) ε (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u) ∈ (S.R μ ε).window := by
    intro d_v u hd_ge hd_lt hu_lt hξ_le
    have hd_p : 0 < d_v := lt_of_lt_of_le hd0_pos hd_ge
    have hw_in := S.ctx.m_in_win true hμt hε.1 hd_p (hd_lt.le.trans (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out])) hξ_le
      (hu_lt.le.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win])))
    simp only [↓reduceIte, one_mul] at hw_in
    left; refine ⟨hw_in.2.1, ?_⟩
    rw [toHeight_fromHeight (A.a μ) hε.1.ne']
    have hM_dist : |m_R A G μ d_v (ε / d_v ^ 2) u - A.k_loc μ₀| < S.ctx.r_M_win := hw_in.2.2
    refine ⟨⟨?_, hd_lt⟩, ?_, hM_dist⟩
    · have hd0_gt : Real.sqrt ε * (S.C.T_cut + 1) ≤ d₀ := mul_le_mul_of_nonneg_left hend.1 hh_pos.le
      linarith only [hd_ge, hd0_gt, hh_pos]
    · rw [mul_div_cancel_left₀ u hd_p.ne']
      exact lt_of_lt_of_le hu_lt (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win]))
  have hreach_outer : ∀ (B : ℕ) (d_v u : ℝ), d₀ ≤ d_v → d_v ≤ S.d_in_s → |u - A.u0 μ| ≤ S.ctx.r_trap →
      ε / d_v ^ 2 ≤ S.ctx.ξ_trap →
      fromHeight (A.a μ) ε (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u) ∈ (S.R μ ε).window →
      S.d_in_s + (A.k_loc μ₀ / 4) * ε - d_v ≤ (B : ℝ) * ((A.k_loc μ₀ / 4) * ε) →
      ∃ u_p ∈ (S.p μ).right,
        reaches (A.a μ).s ε (S.R μ ε)
          (fromHeight (A.a μ) ε (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u)) (graph (S.R μ ε) u_p) := by
    intro B; induction B with
    | zero =>
      intro d_v u _ hd_le _ _ _ hB
      exfalso; simp only [Nat.cast_zero, zero_mul] at hB
      linarith only [hB, hd_le, mul_pos (by linarith only [S.hk₀] : 0 < A.k_loc μ₀ / 4) hε.1]
    | succ B ih =>
      intro d_v u hd_ge hd_le hu_le hξ_le hcur_win hB
      have hd_p : 0 < d_v := lt_of_lt_of_le hd0_pos hd_ge
      have hst := S.ctx.R_trap_step hμt hε.1 hd_p (by dsimp [SheetCtx.d_in_s] at *; linarith only [hd_le, S.ctx.hd_out]) hξ_le hu_le
      obtain ⟨hd'_in, hu'_lt, hd'_lo, hd'_hi, _, hst_eq⟩ := hst
      set w' := A.Fh μ ε (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u)
      set d' := w'.1
      set u' := w'.2.1 / w'.1
      have hstep_sm : (4 * A.k_loc μ₀) * ε ≤ S.d_in_s / 4 :=
        (mul_le_mul_of_nonneg_left hε.2.le (by linarith only [S.hk₀])).trans (S.hsmall_out.trans (min_le_right _ _))
      have hd'_lt_out : d' < S.d_out_s := by linarith only [hd'_hi, hd_le, hstep_sm, (show S.d_in_s = S.ctx.d_out / 4 from rfl), (show S.d_out_s = S.ctx.d_out / 2 from rfl), S.ctx.hd_out]
      have hξ'_le : ε / d' ^ 2 ≤ S.ctx.ξ_trap :=
        (div_le_div_of_nonneg_left hε.1.le (sq_pos_of_pos hd_p) (pow_le_pow_left₀ hd_p.le hd'_in.1.le 2)).trans hξ_le
      have hpt_win : fromHeight (A.a μ) ε (d', d' * u', m_R A G μ d' (ε / d' ^ 2) u') ∈ (S.R μ ε).window :=
        hpt_in_Rwin d' u' (hd_ge.trans hd'_in.1.le) hd'_lt_out hu'_lt hξ'_le
      by_cases hd'_gt : S.d_in_s < d'
      · refine ⟨(d', d' * u'), ⟨⟨hd'_gt, hd'_lt_out⟩, ?_⟩, 1,
          fun j => if j = 0 then fromHeight (A.a μ) ε (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u)
                   else fromHeight (A.a μ) ε (d', d' * u', m_R A G μ d' (ε / d' ^ 2) u'),
          by simp, ?_, ?_, ?_⟩
        · rw [mul_div_cancel_left₀ u' (by linarith only [hd_p, hd'_in.1] : d' ≠ 0)]; exact hu'_lt
        · simp only [one_ne_zero, ↓reduceIte, S.graph_R_eq]; congr 1
          have hne' : d' ≠ 0 := (lt_trans hd_p hd'_in.1).ne'
          exact Prod.ext (by simp [base, fromHeight]) (Prod.ext (by simp [base, fromHeight, mul_div_cancel_left₀ _ hne']) (by simp [base, fromHeight, mul_div_cancel_left₀ _ hne']))
        · intro j hj; by_cases hj0 : j = 0 <;> simp [hj0, hpt_win, hcur_win]
        · intro j hj; obtain rfl : j = 0 := by omega
          exact hst_eq
      · push_neg at hd'_gt
        obtain ⟨u_p, hu_p, k, w, hw0, hwk, hw_win, hw_step⟩ :=
          ih d' u' (hd_ge.trans hd'_in.1.le) hd'_gt hu'_lt.le hξ'_le hpt_win (by push_cast at hB; linarith only [hB, hd'_lo])
        refine ⟨u_p, hu_p, k + 1,
          fun j => if j = 0 then fromHeight (A.a μ) ε (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u)
                   else w (j - 1),
          by simp, by simp [hwk], ?_, ?_⟩
        · intro j hj; by_cases hj0 : j = 0
          · simp [hj0, hcur_win]
          · simp [hj0, hw_win (j - 1) (by omega)]
        · intro j hj; by_cases hj0 : j = 0
          · simp [hj0, hst_eq, hw0]
          · have hsub : j - 1 + 1 = j := by omega
            have hne1 : j + 1 ≠ 0 := by omega
            simp only [hj0, hne1, ↓reduceIte, Nat.add_sub_cancel]; simpa only [hsub] using hw_step (j - 1) (by omega)
  let B₀ := Nat.ceil ((S.d_in_s + (A.k_loc μ₀ / 4) * ε - d₀) / ((A.k_loc μ₀ / 4) * ε))
  have hB₀ : S.d_in_s + (A.k_loc μ₀ / 4) * ε - d₀ ≤ (B₀ : ℝ) * ((A.k_loc μ₀ / 4) * ε) := by
    have hstep_p : 0 < (A.k_loc μ₀ / 4) * ε := mul_pos (by linarith only [S.hk₀]) hε.1
    exact (div_le_iff₀ hstep_p).mp (Nat.le_ceil _)
  have hW_win : fromHeight (A.a μ) ε (d₀, d₀ * u₀, m_R A G μ d₀ (ε / d₀ ^ 2) u₀) ∈ (S.R μ ε).window := by
    rw [hW_pt]; dsimp only [W_R]; rw [S.C.Ψ_R_eq]; exact hwin_mid N le_rfl
  obtain ⟨u_p, hu_p, k, w, hw0, hwk, hw_win, hw_step⟩ :=
    hreach_outer B₀ d₀ u₀ le_rfl (by linarith only [hd0_le, (show 0 < S.d_in_s by dsimp [SheetCtx.d_in_s]; linarith only [S.ctx.hd_out])]) hW_u hξ0_le hW_win hB₀
  refine ⟨u_p, hu_p, N + k,
    fun j => if j < N then fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_fwd μ (Real.sqrt ε))^[j] Y))
             else w (j - N),
    by by_cases hN0 : N = 0
       · simp only [hN0, lt_self_iff_false, ↓reduceIte, Nat.sub_zero, hw0, hW_pt]; dsimp only [W_R]; rw [S.C.Ψ_R_eq, show S.C.N_step μ (Real.sqrt ε) = 0 from hN0]; simpa only [Function.iterate_zero_apply] using hq_from_Y q
       · simp only [Nat.pos_of_ne_zero hN0, ↓reduceIte, Function.iterate_zero_apply]; exact hq_from_Y q,
    by simp [hwk], ?_, ?_⟩
  · intro j hj; by_cases hjN : j < N
    · simp only [hjN, ↓reduceIte]; exact hwin_mid j hjN.le
    · simp only [hjN, ↓reduceIte]; exact hw_win (j - N) (by omega)
  · intro j hj; by_cases hjN : j < N
    · have hY_cur := S.C.iter_R_box μ hμc (Real.sqrt ε) hh Y.1 hr' (Y.2.1, Y.2.2) hZM_in j hjN.le
      have hcur_box : fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_fwd μ (Real.sqrt ε))^[j] Y)) ∈ (A.a μ).s.box := by
        rw [A.box_eq μ hμa]; simpa [hh_sq] using hY_cur.2.2.2.2
      have hstep_fwd : (A.a μ).s.step ε (fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_fwd μ (Real.sqrt ε))^[j] Y))) =
          fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_fwd μ (Real.sqrt ε))^[j + 1] Y)) := by
        rw [A.step_fromHeight_eq hμa hεa (by simpa [A.box_eq μ hμa] using hcur_box)]
        have hf := (S.C.S.fwd_eq μ hμS (Real.sqrt ε) hh_S ((S.C.Φ_fwd μ (Real.sqrt ε))^[j] Y) hY_cur.1 hY_cur.2.1 hY_cur.2.2.1).2.2
        rw [Function.iterate_succ_apply', S.C.Φ_fwd_eq]; rw [hh_sq] at hf; rw [hf]
      by_cases hj1 : j + 1 < N
      · simp [hjN, hj1, hstep_fwd]
      · have h1N : j + 1 = N := by omega
        simp only [hjN, ↓reduceIte, h1N, lt_self_iff_false, Nat.sub_self, hw0, hW_pt]; dsimp only [W_R]; rw [S.C.Ψ_R_eq]
        rw [hstep_fwd, h1N]
    · simp only [hjN, show ¬(j + 1 < N) by omega, ↓reduceIte]; simpa only [show j - N + 1 = j + 1 - N by omega] using hw_step (j - N) (by omega)

private lemma SheetCtx.central (S : SheetCtx A I G T R₀)
    {μ : Λ} (hμ : μ ∈ ball μ₀ S.δ_out) {ε : ℝ} (hε : ε ∈ Ioo 0 S.ε_out) :
    central (A.a μ) (S.p μ) (S.L μ ε) (S.R μ ε) (A.k_loc μ) ε R₀ S.C_out S.ρ_out (S.C.curve μ (Real.sqrt ε)) := by
  have hμc := ball_subset_ball S.hδ_c hμ
  have hμt := ball_subset_ball S.hδ_t hμ
  have hμa := ball_subset_ball S.hδ_a hμ
  have hμh := ball_subset_ball S.hδ_h_le' hμ
  have hμI := ball_subset_ball S.hδ_I hμ
  have hμS := ball_subset_ball S.hδ_S hμ
  have hεI : ε ∈ Ioo (-I.ε_inv) I.ε_inv := ⟨by linarith only [hε.1, I.hε_inv], by linarith only [hε.2, S.hε_out_I]⟩
  have hεa : ε ∈ Ioo 0 A.ε_a := ⟨hε.1, by linarith only [hε.2, S.hε_out_a]⟩
  have hε_t_in : ε ∈ Icc (0 : ℝ) S.ctx.ε_t := ⟨hε.1.le, by linarith only [hε.2, S.hε_out_t]⟩
  have hh_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.1.le
  have hh_le : Real.sqrt ε ≤ S.h_out := (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le)
  have hh : Real.sqrt ε ∈ Ioo 0 S.C.h_c := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_c⟩
  have hh_h_in : Real.sqrt ε ∈ Ioo 0 S.h_h := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_h⟩
  have hh_S : Real.sqrt ε ∈ Ioo 0 S.C.S.h_H := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_S⟩
  have hh_pos : 0 < Real.sqrt ε := hh.1
  have hq_from_Y := fromHeight_scaleH_Y_of (A.a μ) hε.1
  have hY_of_curve := S.Y_of_curve μ hε.1
  have hheight_curve : ∀ r, height (A.a μ) ε (S.C.curve μ (Real.sqrt ε) r) = S.C.M_star μ (Real.sqrt ε) r := fun r => by
    rw [S.C.curve_eq, hh_sq]; exact (congrArg (fun t : Three => t.2.2) (toHeight_fromHeight (A.a μ) hε.1.ne' _))
  have hh0 : |height (A.a μ) ε (S.C.curve μ (Real.sqrt ε) 0) - A.k_loc μ| ≤ S.C_out * ε := by
    rw [hheight_curve 0]
    have h1 := S.hM0_bd μ hμh (Real.sqrt ε) hh_h_in; rw [hh_sq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by rw [S.hC_out_eq]; exact (le_max_left _ _).trans (le_max_left _ _)) hε.1.le)
  -- Step 5: assemble `central` for all `|r| ≤ R₀`.
  refine ⟨hh0, fun r habs => ?_⟩
  have hr : r ∈ Icc (-R₀) R₀ := abs_le.mp habs
  have hr' : r ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have hr_oo : r ∈ Ioo (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  let q := S.C.curve μ (Real.sqrt ε) r
  have hYq : (Y_of (A.a μ) ε) q = (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r) := hY_of_curve r
  have hZM_bd := S.C.ZM_bd μ hμc (Real.sqrt ε) hh r hr'
  have hZM_mem := S.C.ZM_mem μ hμc (Real.sqrt ε) hh r hr'
  have hF0 := S.C.F_zero μ hμc (Real.sqrt ε) hh r hr'
  have hW_L := S.W_L_trap μ hμ ε hε r hr
  have hW_R := S.W_R_trap μ hμ ε hε r hr
  -- 1. `ContDiffAt ℝ 1 (curve) r`.
  have hcurve_cd : ContDiffAt ℝ 1 (S.C.curve μ (Real.sqrt ε)) r := by
    have hZM_at := (S.C.ZM_cd μ hμc (Real.sqrt ε) hh).contDiffAt (isOpen_Ioo.mem_nhds hr_oo)
    have hfn : ContDiffAt ℝ 1 (fun s : ℝ => fromHeight (A.a μ) ε (Real.sqrt ε * s, Real.sqrt ε * (S.C.Z_star μ (Real.sqrt ε) s), S.C.M_star μ (Real.sqrt ε) s)) r := by
      have h1 : ContDiffAt ℝ 1 (fun s : ℝ => Real.sqrt ε * s) r := contDiffAt_const.mul contDiffAt_id
      have h2 : ContDiffAt ℝ 1 (fun s : ℝ => -(Real.sqrt ε * s) ^ 2 / 2 + ε * (S.C.M_star μ (Real.sqrt ε) s - offset (A.a μ))) r :=
        ((h1.pow 2).neg.div_const 2).add (contDiffAt_const.mul (hZM_at.snd.sub contDiffAt_const))
      have h3 : ContDiffAt ℝ 1 (fun s : ℝ => Real.sqrt ε * S.C.Z_star μ (Real.sqrt ε) s) r :=
        contDiffAt_const.mul hZM_at.fst
      exact h1.prodMk (h2.prodMk h3)
    exact hfn.congr_of_eventuallyEq (Eventually.of_forall fun s => by rw [S.C.curve_eq, hh_sq])
  -- 2. `nearLine`.
  have hq_nl : nearLine (A.a μ) (A.k_loc μ) ε S.ρ_out r q := by
    have hth := toHeight_fromHeight (A.a μ) hε.1.ne' (Real.sqrt ε * r, Real.sqrt ε * S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)
    have hx : q.1 = Real.sqrt ε * r := by dsimp only [q]; rw [S.C.curve_eq, hh_sq]; exact congrArg Prod.fst hth
    have hz : q.2.2 = Real.sqrt ε * S.C.Z_star μ (Real.sqrt ε) r := by dsimp only [q]; rw [S.C.curve_eq, hh_sq]; exact congrArg (fun t : Three => t.2.1) hth
    refine ⟨hx, ?_, ?_⟩
    · rw [hz, mul_div_cancel_left₀ _ hh_pos.ne']
      change |S.C.Z_star μ (Real.sqrt ε) r - A.u0 μ * r| < S.ρ_out
      have h1 : S.C.C_lin * Real.sqrt ε ≤ S.ρ_out / 2 :=
        (mul_le_mul_of_nonneg_left hh_le S.C.hC_lin.le).trans S.hsmall_lin_ρ
      linarith only [hZM_bd.1, h1, S.hρ_out]
    · rw [hheight_curve r]
      have h1 : S.C.C_lin * Real.sqrt ε ≤ S.ρ_out / 2 :=
        (mul_le_mul_of_nonneg_left hh_le S.C.hC_lin.le).trans S.hsmall_lin_ρ
      linarith only [hZM_bd.2, h1, S.hρ_out]
  -- 3. `q ∈ incoming ∩ outgoing`.
  have hq_inc : q ∈ incoming (A.a μ).s ε (S.p μ) (S.L μ ε) :=
    (S.L_from_W hμ hε) q (by rw [hYq]; exact hr') (by rw [hYq]; exact hZM_mem)
      (fun j hj => by rw [hYq]; exact (S.iter_L_win μ hμ ε hε r hr j hj).2.1)
      (by rw [hYq]; exact hW_L.2.1) (by rw [hYq]; exact hF0.1)
  have hq_out : q ∈ outgoing (A.a μ).s ε (S.p μ) (S.R μ ε) :=
    (S.R_from_W hμ hε) q (by rw [hYq]; exact hr') (by rw [hYq]; exact hZM_mem)
      (fun j hj => by rw [hYq]; exact (S.iter_R_win μ hμ ε hε r hr j hj).2.2)
      (by rw [hYq]; exact hW_R.2.1) (by rw [hYq]; exact hF0.2)
  -- 4. `transverse`.
  have hq_tr : transverse (incoming (A.a μ).s ε (S.p μ) (S.L μ ε)) (outgoing (A.a μ).s ε (S.p μ) (S.R μ ε)) q := by
    let F_raw : Three → Plane := fun Y => (S.C.F_L μ (Real.sqrt ε) Y, S.C.F_R μ (Real.sqrt ε) Y)
    let F : Three → Plane := fun x => F_raw ((Y_of (A.a μ) ε) x)
    have hY_d : HasFDerivAt (Y_of (A.a μ) ε)
        (((Real.sqrt ε)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          (((Real.sqrt ε)⁻¹ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
            ((ε⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) +
             ((q.1 / ε) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))))) q := by
      have h1 : HasFDerivAt (fun x : Three => x.1 / Real.sqrt ε) ((Real.sqrt ε)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q :=
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := q)).mul_const (Real.sqrt ε)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [div_eq_mul_inv]) |>.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨a, b, c⟩; simp [mul_comm])
      have h2 : HasFDerivAt (fun x : Three => x.2.2 / Real.sqrt ε) ((Real.sqrt ε)⁻¹ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q :=
        ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := q)).mul_const (Real.sqrt ε)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [div_eq_mul_inv]) |>.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨a, b, c⟩; simp [mul_comm])
      have h3 : HasFDerivAt (fun x : Three => height (A.a μ) ε x)
          ((ε⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) +
           ((q.1 / ε) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) q := by
        have hsq : HasFDerivAt (fun x : Three => x.1 ^ 2 / 2) (q.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q :=
          ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := q)).pow 2).mul_const (2 : ℝ)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [div_eq_mul_inv]) |>.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨a, b, c⟩; simp [pow_one]; ring)
        have hsum0 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := q)).add hsq
        have hsum1 : HasFDerivAt (fun x : Three => (x.2.1 + x.1 ^ 2 / 2) / ε) (ε⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) + q.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) q :=
          ((hsum0.mul_const ε⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [div_eq_mul_inv])).congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨a, b, c⟩; simp [mul_comm])
        have hsum := hsum1.add (hasFDerivAt_const (offset (A.a μ)) q)
        exact hsum.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨a, b, c⟩; simp [div_eq_inv_mul]; ring)
      exact h1.prodMk (h2.prodMk h3)
    have hY_surj : Function.Surjective (fderiv ℝ (Y_of (A.a μ) ε) q) := by
      rw [hY_d.fderiv]; rintro ⟨a, b, c⟩
      refine ⟨(Real.sqrt ε * a, ε * c - q.1 * (Real.sqrt ε * a), Real.sqrt ε * b), ?_⟩
      refine Prod.ext (by simp [inv_mul_cancel_left₀ hh_pos.ne']) (Prod.ext (by simp [inv_mul_cancel_left₀ hh_pos.ne']) ?_)
      simp; field_simp [hε.1.ne']; ring
    have hY_cd : ContDiffAt ℝ 1 (Y_of (A.a μ) ε) q := by
      have h1 : ContDiffAt ℝ 1 (fun x : Three => x.1 / Real.sqrt ε) q := contDiffAt_fst.div_const _
      have h2 : ContDiffAt ℝ 1 (fun x : Three => x.2.2 / Real.sqrt ε) q := contDiffAt_snd.snd.div_const _
      have h3 : ContDiffAt ℝ 1 (fun x : Three => height (A.a μ) ε x) q :=
        ((contDiffAt_snd.fst.add ((contDiffAt_fst.pow 2).div_const 2)).div_const ε).add contDiffAt_const
      exact h1.prodMk (h2.prodMk h3)
    have hFraw_cd : ContDiffAt ℝ 1 F_raw ((Y_of (A.a μ) ε) q) := by
      rw [hYq]; exact S.C.F_cd μ hμc (Real.sqrt ε) hh r hr' _ hZM_mem
    have hF_cd : ContDiffAt ℝ 1 F q := hFraw_cd.comp q hY_cd
    have hF_surj : Function.Surjective (fderiv ℝ F q) := by
      have hcomp := ((hFraw_cd.differentiableAt (by norm_num)).hasFDerivAt.comp q (hY_cd.differentiableAt (by norm_num)).hasFDerivAt).fderiv
      rw [show F = F_raw ∘ (Y_of (A.a μ) ε) from rfl, hcomp]
      exact (by rw [hYq]; exact S.C.F_surj μ hμc (Real.sqrt ε) hh r hr' : Function.Surjective (fderiv ℝ F_raw ((Y_of (A.a μ) ε) q))).comp hY_surj
    -- Open neighborhood where `(Y_of (A.a μ) ε) x` stays in the central box, all central iterates stay in `L.window ∩ R.window`, and `|W_L/W_R.u - u₀| < r_trap`.
    have hΦ_inv_cont : ∀ j : ℕ, ContinuousAt (fun x : Three => (S.C.Φ_inv μ (Real.sqrt ε))^[j] ((Y_of (A.a μ) ε) x)) q := by
      intro j; induction j with
      | zero => exact hY_cd.continuousAt
      | succ j ih =>
        have hstep_c : ContinuousAt (S.C.Φ_inv μ (Real.sqrt ε)) ((S.C.Φ_inv μ (Real.sqrt ε))^[j] ((Y_of (A.a μ) ε) q)) := by
          have hH : ContDiffAt ℝ (4 : ℕ) (fun Y : Three => S.C.S.H_inv μ (Real.sqrt ε) Y) ((S.C.Φ_inv μ (Real.sqrt ε))^[j] ((Y_of (A.a μ) ε) q)) :=
            (S.C.S.inv_cd.contDiffAt ((isOpen_ball.prod (isOpen_univ.prod isOpen_Ioo)).mem_nhds ⟨hμS, mem_univ _, ⟨by linarith only [hh_S.1, S.C.S.hh_H], hh_S.2⟩⟩)).comp _ (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
          exact (contDiffAt_id.sub ((contDiffAt_const (c := Real.sqrt ε)).smul hH)).continuousAt.congr (Eventually.of_forall fun Y => (S.C.Φ_inv_eq μ (Real.sqrt ε) Y).symm)
        exact (ContinuousAt.comp (f := fun x : Three => (S.C.Φ_inv μ (Real.sqrt ε))^[j] ((Y_of (A.a μ) ε) x)) (g := S.C.Φ_inv μ (Real.sqrt ε)) hstep_c ih).congr (Eventually.of_forall fun x => (Function.iterate_succ_apply' _ j ((Y_of (A.a μ) ε) x)).symm)
    have hΦ_fwd_cont : ∀ j : ℕ, ContinuousAt (fun x : Three => (S.C.Φ_fwd μ (Real.sqrt ε))^[j] ((Y_of (A.a μ) ε) x)) q := by
      intro j; induction j with
      | zero => exact hY_cd.continuousAt
      | succ j ih =>
        have hstep_c : ContinuousAt (S.C.Φ_fwd μ (Real.sqrt ε)) ((S.C.Φ_fwd μ (Real.sqrt ε))^[j] ((Y_of (A.a μ) ε) q)) := by
          have hH : ContDiffAt ℝ (4 : ℕ) (fun Y : Three => S.C.S.H_fwd μ (Real.sqrt ε) Y) ((S.C.Φ_fwd μ (Real.sqrt ε))^[j] ((Y_of (A.a μ) ε) q)) :=
            (S.C.S.fwd_cd.contDiffAt ((isOpen_ball.prod (isOpen_univ.prod isOpen_Ioo)).mem_nhds ⟨hμS, mem_univ _, ⟨by linarith only [hh_S.1, S.C.S.hh_H], hh_S.2⟩⟩)).comp _ (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
          exact (contDiffAt_id.add ((contDiffAt_const (c := Real.sqrt ε)).smul hH)).continuousAt.congr (Eventually.of_forall fun Y => (S.C.Φ_fwd_eq μ (Real.sqrt ε) Y).symm)
        exact (ContinuousAt.comp (f := fun x : Three => (S.C.Φ_fwd μ (Real.sqrt ε))^[j] ((Y_of (A.a μ) ε) x)) (g := S.C.Φ_fwd μ (Real.sqrt ε)) hstep_c ih).congr (Eventually.of_forall fun x => (Function.iterate_succ_apply' _ j ((Y_of (A.a μ) ε) x)).symm)
    have hsc_cont : Continuous (fun Y : Three => fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) Y)) := by
      have h1 : Continuous (scaleH (Real.sqrt ε)) :=
        (continuous_const.mul continuous_fst).prodMk ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
      have h2 : Continuous (fromHeight (A.a μ) ε) :=
        continuous_fst.prodMk ((((continuous_fst.pow 2).neg.div_const 2).add (continuous_const.mul ((continuous_snd.comp continuous_snd).sub continuous_const))).prodMk (continuous_fst.comp continuous_snd))
      exact h2.comp h1
    have hev_box : ∀ᶠ x in 𝓝 q, ((Y_of (A.a μ) ε) x).1 ∈ Icc (-R₀ - 2) (R₀ + 2) ∧
        (((Y_of (A.a μ) ε) x).2.1, ((Y_of (A.a μ) ε) x).2.2) ∈ closedBall (A.u0 μ * ((Y_of (A.a μ) ε) x).1, A.k_loc μ) S.C.r_b := by
      have h1 : ∀ᶠ x in 𝓝 q, ((Y_of (A.a μ) ε) x).1 ∈ Ioo (-R₀ - 2) (R₀ + 2) :=
        (continuous_fst.continuousAt.comp hY_cd.continuousAt).eventually (isOpen_Ioo.mem_nhds (by change (Y_of (A.a μ) ε q).1 ∈ _; rw [hYq]; exact hr_oo))
      have h2 : ∀ᶠ x in 𝓝 q, dist (((Y_of (A.a μ) ε) x).2.1, ((Y_of (A.a μ) ε) x).2.2) (A.u0 μ * ((Y_of (A.a μ) ε) x).1, A.k_loc μ) < S.C.r_b := by
        have hc_d : ContinuousAt (fun x : Three => dist (((Y_of (A.a μ) ε) x).2.1, ((Y_of (A.a μ) ε) x).2.2) (A.u0 μ * ((Y_of (A.a μ) ε) x).1, A.k_loc μ)) q :=
          (hY_cd.continuousAt.snd).dist ((continuousAt_const.mul hY_cd.continuousAt.fst).prodMk continuousAt_const)
        have hlt0 : dist (((Y_of (A.a μ) ε) q).2.1, ((Y_of (A.a μ) ε) q).2.2) (A.u0 μ * ((Y_of (A.a μ) ε) q).1, A.k_loc μ) < S.C.r_b := by
          rw [hYq, Prod.dist_eq]
          refine max_lt (by
              have h1 : S.C.C_lin * Real.sqrt ε ≤ S.ρ_out / 2 :=
                (mul_le_mul_of_nonneg_left hh_le S.C.hC_lin.le).trans S.hsmall_lin_ρ
              have hρb : S.ρ_out ≤ S.C.r_b / 4 := by rw [S.hρ_out_eq]; exact (min_le_left _ _).trans (min_le_left _ _)
              simpa [Real.dist_eq] using hZM_bd.1.trans_lt (by linarith only [h1, hρb, S.C.hr_b]))
            (by
              have h1 : S.C.C_lin * Real.sqrt ε ≤ S.ρ_out / 2 :=
                (mul_le_mul_of_nonneg_left hh_le S.C.hC_lin.le).trans S.hsmall_lin_ρ
              have hρb : S.ρ_out ≤ S.C.r_b / 4 := by rw [S.hρ_out_eq]; exact (min_le_left _ _).trans (min_le_left _ _)
              simpa [Real.dist_eq] using hZM_bd.2.trans_lt (by linarith only [h1, hρb, S.C.hr_b]))
        exact hc_d.eventually (gt_mem_nhds hlt0)
      filter_upwards [h1, h2] with x hx1 hx2
      exact ⟨Ioo_subset_Icc_self hx1, ball_subset_closedBall hx2⟩
    have hev_win_L : ∀ᶠ x in 𝓝 q, ∀ j ≤ S.C.N_step μ (Real.sqrt ε),
        fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[j] ((Y_of (A.a μ) ε) x))) ∈ (S.L μ ε).window := by
      have hfin : ∀ᶠ x in 𝓝 q, ∀ j ∈ Finset.range (S.C.N_step μ (Real.sqrt ε) + 1),
          fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_inv μ (Real.sqrt ε))^[j] ((Y_of (A.a μ) ε) x))) ∈ (S.L μ ε).window := by
        rw [Filter.eventually_all_finset]
        intro j hj
        have hj' : j ≤ S.C.N_step μ (Real.sqrt ε) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (ContinuousAt.comp (x := q) hsc_cont.continuousAt (hΦ_inv_cont j)).eventually
          ((S.wind_L_open μ hμ ε hε).mem_nhds (by dsimp only [Function.comp_apply]; rw [hYq]; exact (S.iter_L_win μ hμ ε hε r hr j hj').2.1))
      filter_upwards [hfin] with x hx j hj using hx j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hev_win_R : ∀ᶠ x in 𝓝 q, ∀ j ≤ S.C.N_step μ (Real.sqrt ε),
        fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_fwd μ (Real.sqrt ε))^[j] ((Y_of (A.a μ) ε) x))) ∈ (S.R μ ε).window := by
      have hfin : ∀ᶠ x in 𝓝 q, ∀ j ∈ Finset.range (S.C.N_step μ (Real.sqrt ε) + 1),
          fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_fwd μ (Real.sqrt ε))^[j] ((Y_of (A.a μ) ε) x))) ∈ (S.R μ ε).window := by
        rw [Filter.eventually_all_finset]
        intro j hj
        have hj' : j ≤ S.C.N_step μ (Real.sqrt ε) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (ContinuousAt.comp (x := q) hsc_cont.continuousAt (hΦ_fwd_cont j)).eventually
          ((S.wind_R_open μ hμ ε hε).mem_nhds (by dsimp only [Function.comp_apply]; rw [hYq]; exact (S.iter_R_win μ hμ ε hε r hr j hj').2.2))
      filter_upwards [hfin] with x hx j hj using hx j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hev_uL : ∀ᶠ x in 𝓝 q,
        |(S.C.Ψ_L μ (Real.sqrt ε) ((Y_of (A.a μ) ε) x)).2.1 / (S.C.Ψ_L μ (Real.sqrt ε) ((Y_of (A.a μ) ε) x)).1 - A.u0 μ| ≤ S.ctx.r_trap := by
      have hΨ_c : ContinuousAt (fun x : Three => S.C.Ψ_L μ (Real.sqrt ε) ((Y_of (A.a μ) ε) x)) q := by
        rw [S.C.Ψ_L_eq]; exact hΦ_inv_cont (S.C.N_step μ (Real.sqrt ε))
      have hW1_ne : (S.C.Ψ_L μ (Real.sqrt ε) ((Y_of (A.a μ) ε) q)).1 ≠ 0 := by
        rw [hYq]; have := (S.C.end_L μ hμc (Real.sqrt ε) hh r hr' _ hZM_mem).1; linarith only [this, S.C.hT_cut_pos]
      have hdiv_c : ContinuousAt (fun x : Three => |(S.C.Ψ_L μ (Real.sqrt ε) ((Y_of (A.a μ) ε) x)).2.1 / (S.C.Ψ_L μ (Real.sqrt ε) ((Y_of (A.a μ) ε) x)).1 - A.u0 μ|) q :=
        (((continuous_fst.comp continuous_snd).continuousAt.comp hΨ_c).div (continuous_fst.continuousAt.comp hΨ_c) hW1_ne |>.sub continuousAt_const).abs
      have hlt0 : |(S.C.Ψ_L μ (Real.sqrt ε) ((Y_of (A.a μ) ε) q)).2.1 / (S.C.Ψ_L μ (Real.sqrt ε) ((Y_of (A.a μ) ε) q)).1 - A.u0 μ| < S.ctx.r_trap := by
        rw [hYq]
        have h1 := (S.C.star_iter_L_bd μ hμc (Real.sqrt ε) hh r hr' (S.C.N_step μ (Real.sqrt ε)) le_rfl).2.1
        have hend0 := (S.C.end_L μ hμc (Real.sqrt ε) hh r hr' _ hZM_mem).1
        have hW1_ge1 : 1 ≤ |(S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1| := by
          rw [abs_of_neg (by linarith only [hend0, S.C.hT_cut_pos])]; linarith only [hend0, S.C.hT_cut_pos]
        have hne0 : (S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 ≠ 0 := by
          linarith only [hend0, S.C.hT_cut_pos]
        rw [show (S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).2.1 /
            (S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 - A.u0 μ =
            ((S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).2.1 -
              A.u0 μ * (S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1) /
            (S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 by field_simp [hne0], abs_div]
        exact (div_le_self (abs_nonneg _) hW1_ge1).trans_lt
          ((S.C.Ψ_L_eq μ (Real.sqrt ε) ▸ h1).trans_lt
            (((mul_le_mul_of_nonneg_left hh_le S.C.hC_end.le).trans (S.hsmall_end.trans (min_le_left _ _))).trans_lt (half_lt_self S.ctx.hr_trap)))
      filter_upwards [hdiv_c.eventually (gt_mem_nhds hlt0)] with x hx; exact hx.le
    have hev_uR : ∀ᶠ x in 𝓝 q,
        |(S.C.Ψ_R μ (Real.sqrt ε) ((Y_of (A.a μ) ε) x)).2.1 / (S.C.Ψ_R μ (Real.sqrt ε) ((Y_of (A.a μ) ε) x)).1 - A.u0 μ| ≤ S.ctx.r_trap := by
      have hΨ_c : ContinuousAt (fun x : Three => S.C.Ψ_R μ (Real.sqrt ε) ((Y_of (A.a μ) ε) x)) q := by
        rw [S.C.Ψ_R_eq]; exact hΦ_fwd_cont (S.C.N_step μ (Real.sqrt ε))
      have hW1_ne : (S.C.Ψ_R μ (Real.sqrt ε) ((Y_of (A.a μ) ε) q)).1 ≠ 0 := by
        rw [hYq]; have := (S.C.end_R μ hμc (Real.sqrt ε) hh r hr' _ hZM_mem).1; linarith only [this, S.C.hT_cut_pos]
      have hdiv_c : ContinuousAt (fun x : Three => |(S.C.Ψ_R μ (Real.sqrt ε) ((Y_of (A.a μ) ε) x)).2.1 / (S.C.Ψ_R μ (Real.sqrt ε) ((Y_of (A.a μ) ε) x)).1 - A.u0 μ|) q :=
        (((continuous_fst.comp continuous_snd).continuousAt.comp hΨ_c).div (continuous_fst.continuousAt.comp hΨ_c) hW1_ne |>.sub continuousAt_const).abs
      have hlt0 : |(S.C.Ψ_R μ (Real.sqrt ε) ((Y_of (A.a μ) ε) q)).2.1 / (S.C.Ψ_R μ (Real.sqrt ε) ((Y_of (A.a μ) ε) q)).1 - A.u0 μ| < S.ctx.r_trap := by
        rw [hYq]
        have h1 := (S.C.star_iter_R_bd μ hμc (Real.sqrt ε) hh r hr' (S.C.N_step μ (Real.sqrt ε)) le_rfl).2.1
        have hend0 := (S.C.end_R μ hμc (Real.sqrt ε) hh r hr' _ hZM_mem).1
        have hW1_ge1 : 1 ≤ |(S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1| := by
          rw [abs_of_pos (by linarith only [hend0, S.C.hT_cut_pos])]; linarith only [hend0, S.C.hT_cut_pos]
        have hne0 : (S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 ≠ 0 := by
          linarith only [hend0, S.C.hT_cut_pos]
        rw [show (S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).2.1 /
            (S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 - A.u0 μ =
            ((S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).2.1 -
              A.u0 μ * (S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1) /
            (S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)).1 by field_simp [hne0], abs_div]
        exact (div_le_self (abs_nonneg _) hW1_ge1).trans_lt
          ((S.C.Ψ_R_eq μ (Real.sqrt ε) ▸ h1).trans_lt
            (((mul_le_mul_of_nonneg_left hh_le S.C.hC_end.le).trans (S.hsmall_end.trans (min_le_left _ _))).trans_lt (half_lt_self S.ctx.hr_trap)))
      filter_upwards [hdiv_c.eventually (gt_mem_nhds hlt0)] with x hx; exact hx.le
    refine ⟨F, hF_cd, hF_surj, ?_⟩
    filter_upwards [hev_box, hev_win_L, hev_win_R, hev_uL, hev_uR] with x hbx hwL hwR huL huR
    exact ⟨⟨(S.inc_imp hμ hε) x hbx.1 hbx.2, (S.L_from_W hμ hε) x hbx.1 hbx.2 hwL huL⟩,
           ⟨(S.out_imp hμ hε) x hbx.1 hbx.2, (S.R_from_W hμ hε) x hbx.1 hbx.2 hwR huR⟩⟩
  -- 5. Uniqueness on `nearLine`.
  have hq_uniq : ∀ w ∈ incoming (A.a μ).s ε (S.p μ) (S.L μ ε) ∩ outgoing (A.a μ).s ε (S.p μ) (S.R μ ε),
      nearLine (A.a μ) (A.k_loc μ) ε S.ρ_out r w → w = q := by
    intro w ⟨hw_in, hw_out⟩ hwnl
    have hYw_1 : (Y_of (A.a μ) ε w).1 = r := by dsimp only [Y_of]; rw [hwnl.1, mul_div_cancel_left₀ _ hh_pos.ne']
    have hZM_w : ((Y_of (A.a μ) ε w).2.1, (Y_of (A.a μ) ε w).2.2) ∈ closedBall (A.u0 μ * (Y_of (A.a μ) ε w).1, A.k_loc μ) S.C.r_b := by
      have hρb : S.ρ_out ≤ S.C.r_b := by rw [S.hρ_out_eq]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith only [S.C.hr_b])
      rw [hYw_1, mem_closedBall, Prod.dist_eq]
      exact max_le (by dsimp only [Y_of]; rw [Real.dist_eq]; exact hwnl.2.1.le.trans hρb)
        (by dsimp only [Y_of]; rw [Real.dist_eq]; exact hwnl.2.2.le.trans hρb)
    have hFL0 := (S.inc_imp hμ hε) w (by rw [hYw_1]; exact hr') hZM_w hw_in
    have hFR0 := (S.out_imp hμ hε) w (by rw [hYw_1]; exact hr') hZM_w hw_out
    have heq_ZM := S.C.uniq μ hμc (Real.sqrt ε) hh r hr' (((Y_of (A.a μ) ε) w).2.1, ((Y_of (A.a μ) ε) w).2.2) (by rw [← hYw_1]; exact hZM_w)
      (by rw [show (r, ((Y_of (A.a μ) ε) w).2.1, ((Y_of (A.a μ) ε) w).2.2) = (Y_of (A.a μ) ε) w from Prod.ext hYw_1.symm rfl]; exact hFL0)
      (by rw [show (r, ((Y_of (A.a μ) ε) w).2.1, ((Y_of (A.a μ) ε) w).2.2) = (Y_of (A.a μ) ε) w from Prod.ext hYw_1.symm rfl]; exact hFR0)
    rw [← hq_from_Y w, ← hq_from_Y q, show (Y_of (A.a μ) ε) w = (Y_of (A.a μ) ε) q by
      rw [hYq]; exact Prod.ext hYw_1 heq_ZM]
  -- 6. Quantitative bounds `|q.2.2 - (v/k)*q.1| ≤ C_out * ε` and `|height q - k| ≤ C_out * √ε`.
  have hq_z : |q.2.2 - (v (A.a μ) / A.k_loc μ) * q.1| ≤ S.C_out * ε := by
    have hth := toHeight_fromHeight (A.a μ) hε.1.ne' (Real.sqrt ε * r, Real.sqrt ε * S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)
    have hx : q.1 = Real.sqrt ε * r := by dsimp only [q]; rw [S.C.curve_eq, hh_sq]; exact congrArg Prod.fst hth
    have hz : q.2.2 = Real.sqrt ε * S.C.Z_star μ (Real.sqrt ε) r := by dsimp only [q]; rw [S.C.curve_eq, hh_sq]; exact congrArg (fun t : Three => t.2.1) hth
    rw [hx, hz, show Real.sqrt ε * S.C.Z_star μ (Real.sqrt ε) r - (v (A.a μ) / A.k_loc μ) * (Real.sqrt ε * r) =
        Real.sqrt ε * (S.C.Z_star μ (Real.sqrt ε) r - A.u0 μ * r) by dsimp [AdaptedLocalData.u0]; ring,
        abs_mul, abs_of_pos hh_pos]
    calc Real.sqrt ε * |S.C.Z_star μ (Real.sqrt ε) r - A.u0 μ * r|
        ≤ Real.sqrt ε * (S.C.C_lin * Real.sqrt ε) := mul_le_mul_of_nonneg_left hZM_bd.1 hh_pos.le
      _ = S.C.C_lin * ε := by rw [← mul_assoc, mul_comm (Real.sqrt ε) S.C.C_lin, mul_assoc, ← sq, hh_sq]
      _ ≤ S.C_out * ε := mul_le_mul_of_nonneg_right (by rw [S.hC_out_eq]; exact (le_max_right _ _).trans (le_max_left _ _)) hε.1.le
  have hq_M : |height (A.a μ) ε q - A.k_loc μ| ≤ S.C_out * Real.sqrt ε := by
    rw [hheight_curve r]
    exact hZM_bd.2.trans (mul_le_mul_of_nonneg_right (by rw [S.hC_out_eq]; exact (le_max_right _ _).trans (le_max_left _ _)) hh_pos.le)
  exact ⟨hcurve_cd, hq_nl, ⟨hq_inc, hq_out⟩, hq_tr, hq_uniq, hq_z, hq_M⟩

end SheetCtxLemmas

/-- Main entry point of `OutwardSheets.lean`: builds `OutwardSheetData A I G R₀` with fixed
regular patches `p`, exact `C^1` wings `L, R`, contractive outward ratio traps on both sides,
and the unique central intersection `central`. -/
theorem exists_outward_sheet_data {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hstep_inj : ∀ μ ∈ ball μ₀ A.δ_a, ∀ ε ∈ Ico 0 A.ε_a, InjOn ((A.a μ).s.step ε) (A.a μ).s.box) :
    Nonempty (OutwardSheetData A I G R₀) := by
  obtain ⟨T⟩ := exists_trial_data A I
  obtain ⟨ctx⟩ := exists_trapCtx A I G T hstep_inj
  obtain ⟨S⟩ := exists_sheetCtx A I G T ctx hR₀
  exact ⟨{
    hR₀ := hR₀, δ_out := S.δ_out, ε_out := S.ε_out, C_out := S.C_out, ρ_out := S.ρ_out
    r_trap := S.ctx.r_trap, ξ_trap := S.ctx.ξ_trap, d_out := S.d_out_s, d_in := S.d_in_s
    r_win := S.ctx.r_win, r_u_win := S.ctx.r_u_win, r_z_win := S.ctx.r_z_win, r_M_win := S.ctx.r_M_win
    C := S.C, p := S.p, L := S.L, R := S.R
    hδ_out := S.hδ_out, hδ_le := S.hδ_c, hδ_I := S.hδ_I, hδ_a := S.hδ_a
    hε_out := S.hε_out, hε_le_a := S.hε_out_a, hε_le_I := S.hε_out_I
    hε_sq := by rw [S.hε_out_eq, Real.sqrt_sq S.hh_out.le]; exact S.hh_out_c.le
    hC_out := S.hC_out, hρ_out := S.hρ_out
    hr_trap := S.ctx.hr_trap, hr_trap_lt_u_win := by linarith only [S.ctx.hr_trap_u, S.ctx.hr_u_win], hr_trap_u := S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win_G])
    hξ_trap := S.ctx.hξ_trap, hξ_trap_L := S.ctx.hξ_trap_L, hξ_trap_R := S.ctx.hξ_trap_R
    hT_cut_trap := S.hT_cut_trap, hd_out := by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out], hd_out_g := by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out_g, S.ctx.hd_out]
    hd_in_eq := by dsimp [SheetCtx.d_in_s, SheetCtx.d_out_s]; ring, hr_win := S.ctx.hr_win, hr_win_I := S.ctx.hr_win_I
    hr_u_win := S.ctx.hr_u_win, hr_u_win_G := S.ctx.hr_u_win_G
    hr_z_win := S.ctx.hr_z_win, hr_M_win := S.ctx.hr_M_win
    hC_h0_bound := fun μ hμ ε hε => by
      have hh_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.1.le
      rw [S.C.curve_eq, hh_sq]
      have hth := congrArg (fun t : Three => t.2.2) (toHeight_fromHeight (A.a μ) hε.1.ne' (Real.sqrt ε * 0, Real.sqrt ε * S.C.Z_star μ (Real.sqrt ε) 0, S.C.M_star μ (Real.sqrt ε) 0))
      change height (A.a μ) ε _ = _ at hth; rw [hth]
      have hh_le : Real.sqrt ε ≤ S.h_out := (Real.sqrt_le_sqrt (hε.2.le.trans_eq S.hε_out_eq)).trans_eq (Real.sqrt_sq S.hh_out.le)
      have hh_h_in : Real.sqrt ε ∈ Ioo 0 S.h_h := ⟨Real.sqrt_pos.mpr hε.1, hh_le.trans_lt S.hh_out_h⟩
      have h1 := S.hM0_bd μ (ball_subset_ball S.hδ_h_le' hμ) (Real.sqrt ε) hh_h_in; rw [hh_sq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by rw [S.hC_out_eq]; exact (le_max_left _ _).trans (le_max_left _ _)) hε.1.le)
    hreg := S.reg
    hp_left_eq := fun _ _ => rfl, hp_right_eq := fun _ _ => rfl
    hL_height := fun _ _ _ _ _ => rfl, hR_height := fun _ _ _ _ _ => rfl
    hL_win := fun _ _ _ _ => rfl, hR_win := fun _ _ _ _ => rfl
    hsheet_L := S.sheet_L, hsheet_R := S.sheet_R
    hcentral := fun μ hμ ε hε => S.central hμ hε
    hpFwd_win_bd := fun μ hμ ε hε w hw =>
      S.ctx.hpFwd_bd μ (ball_subset_ball S.hδ_t hμ) ε ⟨by linarith only [hε.1, S.ctx.hε_t], hε.2.le.trans S.hε_out_t⟩ w (ball_subset_closedBall hw)
    hpInv_win_bd := fun μ hμ ε hε w hw =>
      S.ctx.hpInv_bd μ (ball_subset_ball S.hδ_t hμ) ε ⟨by linarith only [hε.1, S.ctx.hε_t], hε.2.le.trans S.hε_out_t⟩ w (ball_subset_closedBall hw)
    hpFwd_tight_bd := fun μ hμ ε hε w hw =>
      S.ctx.hpFwd_tight_bd μ (ball_subset_ball S.hδ_t hμ) ε ⟨by linarith only [hε.1, S.ctx.hε_t], hε.2.le.trans S.hε_out_t⟩ w (ball_subset_closedBall hw)
    hpInv_tight_bd := fun μ hμ ε hε w hw =>
      S.ctx.hpInv_tight_bd μ (ball_subset_ball S.hδ_t hμ) ε ⟨by linarith only [hε.1, S.ctx.hε_t], hε.2.le.trans S.hε_out_t⟩ w (ball_subset_closedBall hw)
    hL_exact_box := fun μ hμ ε hε d_v hd u hu hξ => by
      have h := S.ctx.m_in_win false (ball_subset_ball S.hδ_t hμ) hε.1 hd.1 (hd.2.trans (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out])) hξ (hu.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win])))
      simpa only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] using h
    hR_exact_box := fun μ hμ ε hε d_v hd u hu hξ => by
      have h := S.ctx.m_in_win true (ball_subset_ball S.hδ_t hμ) hε.1 hd.1 (hd.2.trans (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out])) hξ (hu.trans (S.ctx.hr_trap_u.trans (by linarith only [S.ctx.hr_u_win])))
      simpa only [↓reduceIte, one_mul] using h
    hL_trap_pred := fun μ hμ ε hε d_v hd u hu hξ => by
      obtain ⟨d', u', hd', hu', hlo, hhi, hst⟩ := S.ctx.L_trap_pred (ball_subset_ball S.hδ_t hμ) hε.1 hd.1 (by dsimp [SheetCtx.d_out_s] at hd; linarith only [hd.2, S.ctx.hd_out]) hξ hu
      have hε_le : ε ≤ S.ctx.d_out ^ 2 * S.ctx.ξ_trap := by
        have h1 := (div_le_iff₀ (sq_pos_of_pos hd.1)).mp hξ
        calc ε ≤ S.ctx.ξ_trap * d_v ^ 2 := h1
          _ ≤ S.ctx.ξ_trap * S.ctx.d_out ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.1.le (by dsimp [SheetCtx.d_out_s] at hd; linarith only [hd.2, S.ctx.hd_out]) 2) S.ctx.hξ_trap.le
          _ = S.ctx.d_out ^ 2 * S.ctx.ξ_trap := mul_comm _ _
      have hstep_sm : (4 * A.k_loc μ₀) * ε ≤ (S.ctx.d_out / 2) / 8 := by
        have h1 := mul_le_mul_of_nonneg_left hε.2.le (by linarith only [S.hk₀] : 0 ≤ 4 * A.k_loc μ₀)
        exact h1.trans (S.hsmall_out.trans (min_le_left _ _))
      refine ⟨d', u', ⟨hd'.1, ?_⟩, hu', hlo, hhi, hst⟩
      dsimp [SheetCtx.d_out_s] at hd ⊢; linarith only [hhi, hstep_sm, hd.2, S.ctx.hd_out]
    hR_trap_step := fun μ hμ ε hε d_v hd u hu hξ => by
      obtain ⟨hd', hu', hlo, hhi, hM, hst⟩ := S.ctx.R_trap_step (ball_subset_ball S.hδ_t hμ) hε.1 hd.1 (by dsimp [SheetCtx.d_out_s] at hd; linarith only [hd.2, S.ctx.hd_out]) hξ hu
      have hstep_sm : (4 * A.k_loc μ₀) * ε ≤ (S.ctx.d_out / 2) / 8 := by
        have h1 := mul_le_mul_of_nonneg_left hε.2.le (by linarith only [S.hk₀] : 0 ≤ 4 * A.k_loc μ₀)
        exact h1.trans (S.hsmall_out.trans (min_le_left _ _))
      refine ⟨⟨hd'.1, ?_⟩, hu', hlo, hhi, hM, hst⟩
      dsimp [SheetCtx.d_out_s] at hd ⊢; linarith only [hhi, hstep_sm, hd.2, S.ctx.hd_out]
    hW_L_trap := S.W_L_trap, hW_R_trap := S.W_R_trap
    hiter_L_win := S.iter_L_win, hiter_R_win := S.iter_R_win
    hwind_sub_box_L := S.wind_sub_box_L, hwind_sub_box_R := S.wind_sub_box_R
    hM_u_bd := fun μ hμ => by
      have hc := (S.ctx.hcoeff μ (ball_subset_ball S.hδ_t hμ)).1
      have hr1 := S.ctx.hd_out_rwin; rw [← show 2 * S.ctx.r_z_win = S.ctx.r_win by rw [S.ctx.hr_win_eq.1]; ring] at hr1
      have hdiv : S.ctx.M_u + G.r_u + 1 ≤ S.ctx.r_z_win / (2 * S.d_out_s) :=
        (le_div_iff₀ (by dsimp [SheetCtx.d_out_s]; linarith only [S.ctx.hd_out] : 0 < 2 * S.d_out_s)).mpr (by dsimp [SheetCtx.d_out_s]; linarith only [hr1, mul_nonneg (by linarith only [S.ctx.hM_u, G.hr_u] : 0 ≤ S.ctx.M_u + G.r_u + 1) S.ctx.hd_out.le])
      linarith only [hc, hdiv]
    hstep_inj := fun μ hμ ε hε => S.ctx.hstep_inj μ (ball_subset_ball S.hδ_a hμ) ε ⟨hε.1, hε.2.trans_le S.hε_out_a⟩
    hsmall_out := S.hsmall_out
    hsmall_C := by rw [S.hε_out_eq, Real.sqrt_sq S.hh_out.le]; exact S.hsmall_C
    hsmall_CT := by rw [S.hε_out_eq, Real.sqrt_sq S.hh_out.le]; exact S.hsmall_CT
    hL_exact_on_L := S.exact_on_L, hR_exact_on_R := S.exact_on_R
  }⟩

end OutwardSheets

end Passage24.Proof
