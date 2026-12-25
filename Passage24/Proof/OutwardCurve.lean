module

public import Passage24.Proof.OutwardSheets

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global extended central curve across the fold and both wings (Theorem 2.4)

Layer 5 of the proof of Theorem 2.4 (`OutwardCurve.lean`):
1. `contDiffAt_one_glue_zero`: a 1D `C^1` gluing lemma at `0` from matching left/right
   derivative limits.
2. `φReparam`: degree-4 strictly increasing reparameterization of `[0, 1]` onto `[0, p_step 0]`
   matching the derivative ratio `deriv (p_step) 0` at the endpoints.
3. `γ_ext`: global extension of `C.curve μ h ∘ φ` by integer iterates of `stepFwd` and
   `stepInvH` over `Icc (-M_out - 1) (M_out + 1)`.
4. Uniform bands `N_in = n₀ + N_1`, `M_out = n₀ + N_2`, `c_cnt = d_in / (16 * k₀) > 0`
   ensuring `incoming ∩ outgoing`, `graph L` / `graph R` membership on the two wing bands,
   `C^1` regularity with nonzero velocity, `InjOn`, and mutual central coverage.
5. Exports `OutwardCurveData` and `exists_outward_curve_data` (consumed by `Suspension.lean`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace Passage24.Proof

section OutwardCurve

variable {Λ E : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d : Data Λ E} {μ₀ : Λ}

/-! ### 1. 1D `C^1` gluing lemma at `0` and degree-4 reparameterization `φReparam` -/

/-- If `f : ℝ → Three` is continuous at `0`, `C^1` on `(-r, 0) ∪ (0, r)`, and `deriv f t → L`
as `t → 0` through `t ≠ 0`, then `HasDerivAt f L 0` and `ContDiffAt ℝ 1 f 0`. -/
lemma contDiffAt_one_glue_zero {f : ℝ → Three} {r : ℝ} {L : Three} (hr : 0 < r)
    (hcont : ContinuousAt f 0)
    (hcd_pos : ∀ t ∈ Ioo (0 : ℝ) r, ContDiffAt ℝ 1 f t)
    (hcd_neg : ∀ t ∈ Ioo (-r) 0, ContDiffAt ℝ 1 f t)
    (hlim : Tendsto (deriv f) (𝓝[≠] 0) (𝓝 L)) :
    HasDerivAt f L 0 ∧ ContDiffAt ℝ 1 f 0 := by
  have hderiv_at : HasDerivAt f L 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro η hη
    have hlim' : ∀ᶠ x in 𝓝[≠] (0 : ℝ), dist (deriv f x) L < η / 2 :=
      Metric.tendsto_nhds.mp hlim (η / 2) (half_pos hη)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim'
    obtain ⟨δ₁, hδ₁, hbd⟩ := hlim'
    let δ := min δ₁ r
    have hδ : 0 < δ := lt_min hδ₁ hr
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t ht ht0 => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    rw [mem_compl_iff, mem_singleton_iff] at ht0
    let g : ℝ → Three := fun x => f x - x • L
    have hgd : ∀ x ∈ Ioo (-δ) δ, x ≠ 0 → HasDerivAt g (deriv f x - L) x := fun x hx hx0 => by
      have hfd : DifferentiableAt ℝ f x := by
        rcases lt_or_gt_of_ne hx0 with hneg | hpos
        · exact (hcd_neg x ⟨by linarith only [hx.1, min_le_right δ₁ r], hneg⟩).differentiableAt (by norm_num)
        · exact (hcd_pos x ⟨hpos, by linarith only [hx.2, min_le_right δ₁ r]⟩).differentiableAt (by norm_num)
      exact hfd.hasDerivAt.sub (((hasDerivAt_id' x).smul_const L).congr_deriv (one_smul ℝ L))
    have hg_norm : ∀ x ∈ Ioo (-δ) δ, x ≠ 0 → ‖deriv f x - L‖ ≤ η / 2 := fun x hx hx0 => by
      have hx_b : dist x 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero]
        exact (abs_lt.mpr hx).trans_le (min_le_left _ _)
      exact (dist_eq_norm (deriv f x) L ▸ (hbd hx_b hx0).le)
    have hmvt : ‖g t - g 0‖ ≤ (η / 2) * |t| := by
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have h_sub : ∀ s ∈ Ioo t 0, ‖g s - g t‖ ≤ (η / 2) * (s - t) := fun s hs => by
          have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
            (f' := fun x => deriv f x - L) (C := η / 2) (a := t) (b := s)
            (fun x hx => (hgd x ⟨by linarith only [(abs_lt.mp ht).1, hx.1], by linarith only [hx.2, hs.2, hδ]⟩ (by linarith only [hx.2, hs.2])).hasDerivWithinAt)
            (fun x hx => hg_norm x ⟨by linarith only [(abs_lt.mp ht).1, hx.1], by linarith only [hx.2, hs.2, hδ]⟩ (by linarith only [hx.2, hs.2]))
            s ⟨hs.1.le, le_rfl⟩
          exact h
        have hg0_cont : ContinuousAt g 0 := hcont.sub (continuous_id.smul continuous_const).continuousAt
        have htl : Tendsto (fun s => ‖g s - g t‖) (𝓝[<] 0) (𝓝 ‖g 0 - g t‖) :=
          ((hg0_cont.tendsto.mono_left nhdsWithin_le_nhds).sub_const (g t)).norm
        have htr : Tendsto (fun s => (η / 2) * (s - t)) (𝓝[<] 0) (𝓝 ((η / 2) * (0 - t))) :=
          ((tendsto_id.sub_const t).const_mul (η / 2)).mono_left nhdsWithin_le_nhds
        have hlim_le := le_of_tendsto_of_tendsto htl htr (Filter.eventually_of_mem (Ioo_mem_nhdsLT hneg) h_sub)
        rw [norm_sub_rev] at hlim_le; simpa [abs_of_neg hneg] using hlim_le
      · have h_sub : ∀ s ∈ Ioo (0 : ℝ) t, ‖g t - g s‖ ≤ (η / 2) * (t - s) := fun s hs => by
          have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
            (f' := fun x => deriv f x - L) (C := η / 2) (a := s) (b := t)
            (fun x hx => (hgd x ⟨by linarith only [hx.1, hs.1, hδ], by linarith only [hx.2, (abs_lt.mp ht).2]⟩ (by linarith only [hx.1, hs.1])).hasDerivWithinAt)
            (fun x hx => hg_norm x ⟨by linarith only [hx.1, hs.1, hδ], by linarith only [hx.2, (abs_lt.mp ht).2]⟩ (by linarith only [hx.1, hs.1]))
            t ⟨hs.2.le, le_rfl⟩
          exact h
        have hg0_cont : ContinuousAt g 0 := hcont.sub (continuous_id.smul continuous_const).continuousAt
        have htl : Tendsto (fun s => ‖g t - g s‖) (𝓝[>] 0) (𝓝 ‖g t - g 0‖) :=
          ((tendsto_const_nhds.sub (hg0_cont.tendsto.mono_left nhdsWithin_le_nhds))).norm
        have htr : Tendsto (fun s => (η / 2) * (t - s)) (𝓝[>] 0) (𝓝 ((η / 2) * (t - 0))) :=
          ((tendsto_const_nhds.sub tendsto_id).const_mul (η / 2)).mono_left nhdsWithin_le_nhds
        have hlim_le := le_of_tendsto_of_tendsto htl htr (Filter.eventually_of_mem (Ioo_mem_nhdsGT hpos) h_sub)
        simpa [abs_of_pos hpos] using hlim_le
    have hsc : t⁻¹ • (f (0 + t) - f 0) - L = t⁻¹ • (g t - g 0) := by
      rw [zero_add]
      have hg_sub : g t - g 0 = f t - f 0 - t • L := by dsimp only [g]; rw [zero_smul, sub_zero]; abel
      rw [hg_sub, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ ht0, one_smul, ← smul_sub]
    rw [dist_eq_norm, hsc, norm_smul, Real.norm_eq_abs, abs_inv]
    calc |t|⁻¹ * ‖g t - g 0‖
        ≤ |t|⁻¹ * ((η / 2) * |t|) := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg t))
      _ = η / 2 := by field_simp [abs_ne_zero.mpr ht0]
      _ < η := by linarith only [hη]
  have hderiv_cont : ContinuousAt (deriv f) 0 := by
    rw [continuousAt_iff_continuous_left'_right']
    have h : Tendsto (deriv f) (𝓝[≠] 0) (𝓝 (deriv f 0)) := by rwa [hderiv_at.deriv]
    exact ⟨h.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_lt hx),
           h.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)⟩
  have hdiff_ev : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f t := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr, hr⟩] with t ht
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · exact (hcd_neg t ⟨ht.1, hneg⟩).differentiableAt (by norm_num)
    · exact hderiv_at.differentiableAt
    · exact (hcd_pos t ⟨hpos, ht.2⟩).differentiableAt (by norm_num)
  have h1 : ContDiffAt ℝ 1 f 0 := contDiffAt_one_iff.mpr
    ⟨fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (deriv f t),
     Ioo (-r) r, isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr, hr⟩,
     fun t ht => by
       have hd_t : ContinuousAt (deriv f) t := by
         rcases lt_trichotomy t 0 with hneg | rfl | hpos
         · have hcd := ((hcd_neg t ⟨ht.1, hneg⟩).fderiv_right (m := 0) (by norm_num)).continuousAt
           exact ((ContinuousLinearMap.apply ℝ Three 1).continuous.continuousAt.comp hcd).congr
             (Eventually.of_forall fun _ => by simp [fderiv_apply_one_eq_deriv])
         · exact hderiv_cont
         · have hcd := ((hcd_pos t ⟨hpos, ht.2⟩).fderiv_right (m := 0) (by norm_num)).continuousAt
           exact ((ContinuousLinearMap.apply ℝ Three 1).continuous.continuousAt.comp hcd).congr
             (Eventually.of_forall fun _ => by simp [fderiv_apply_one_eq_deriv])
       exact ((ContinuousLinearMap.smulRightL ℝ ℝ Three (1 : ℝ →L[ℝ] ℝ)).continuous.continuousAt.comp hd_t).continuousWithinAt,
     fun t ht => by
       rcases lt_trichotomy t 0 with hneg | rfl | hpos
       · exact ((hcd_neg t ⟨ht.1, hneg⟩).differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt
       · exact hderiv_at.differentiableAt.hasDerivAt.hasFDerivAt
       · exact ((hcd_pos t ⟨hpos, ht.2⟩).differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt⟩
  exact ⟨hderiv_at, h1⟩

/-- Degree-4 reparameterization mapping `[0, 1]` diffeomorphically onto `[0, p₀]` with
`φ'(1) / φ'(0) = d₀`. -/
def φReparam (p₀ d₀ s : ℝ) : ℝ :=
  (2 * p₀ / (1 + d₀)) * (s + (d₀ - 1) * (s ^ 3 - s ^ 4 / 2))

lemma φReparam_zero (p₀ d₀ : ℝ) : φReparam p₀ d₀ 0 = 0 := by simp [φReparam]

lemma φReparam_one {p₀ d₀ : ℝ} (hd : 1 + d₀ ≠ 0) : φReparam p₀ d₀ 1 = p₀ := by
  dsimp only [φReparam]; field_simp [hd]; ring

lemma φReparam_hasDerivAt (p₀ d₀ s : ℝ) :
    HasDerivAt (φReparam p₀ d₀)
      ((2 * p₀ / (1 + d₀)) * (1 + (d₀ - 1) * (3 * s ^ 2 - 2 * s ^ 3))) s := by
  have h1 : HasDerivAt (fun t : ℝ => t + (d₀ - 1) * (t ^ 3 - t ^ 4 / 2))
      (1 + (d₀ - 1) * (3 * s ^ 2 - 2 * s ^ 3)) s := by
    have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    have h4 : HasDerivAt (fun t : ℝ => t ^ 4 / 2) (2 * s ^ 3) s :=
      ((hasDerivAt_pow 4 s).div_const 2).congr_deriv (by ring)
    exact (hasDerivAt_id' s).add ((h3.sub h4).const_mul (d₀ - 1))
  exact h1.const_mul (2 * p₀ / (1 + d₀))

lemma φReparam_deriv_zero (p₀ d₀ : ℝ) :
    deriv (φReparam p₀ d₀) 0 = 2 * p₀ / (1 + d₀) := by
  rw [(φReparam_hasDerivAt p₀ d₀ 0).deriv]; ring

lemma φReparam_deriv_one (p₀ d₀ : ℝ) :
    deriv (φReparam p₀ d₀) 1 = d₀ * (2 * p₀ / (1 + d₀)) := by
  rw [(φReparam_hasDerivAt p₀ d₀ 1).deriv]; ring

lemma φReparam_contDiff (p₀ d₀ : ℝ) : ContDiff ℝ ∞ (φReparam p₀ d₀) := by
  unfold φReparam; fun_prop

lemma φReparam_deriv_bounds {p₀ d₀ s : ℝ} (hp₀ : 0 < p₀) (hd : d₀ ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hs : s ∈ Icc (0 : ℝ) 1) :
    let c := 2 * p₀ / (1 + d₀)
    c / 2 ≤ deriv (φReparam p₀ d₀) s ∧ deriv (φReparam p₀ d₀) s ≤ 3 * c / 2 := by
  dsimp only
  rw [(φReparam_hasDerivAt p₀ d₀ s).deriv]
  have hc : 0 < 2 * p₀ / (1 + d₀) := div_pos (by linarith only [hp₀]) (by linarith only [hd.1])
  have hp_lo : 0 ≤ 3 * s ^ 2 - 2 * s ^ 3 := by nlinarith only [hs.1, hs.2, sq_nonneg s]
  have hp_hi : 3 * s ^ 2 - 2 * s ^ 3 ≤ 1 := by nlinarith only [hs.1, hs.2, sq_nonneg (s - 1)]
  have h1 : -(1 / 2 : ℝ) ≤ (d₀ - 1) * (3 * s ^ 2 - 2 * s ^ 3) := by
    nlinarith only [hd.1, hd.2, hp_lo, hp_hi]
  have h2 : (d₀ - 1) * (3 * s ^ 2 - 2 * s ^ 3) ≤ 1 / 2 := by
    nlinarith only [hd.1, hd.2, hp_lo, hp_hi]
  exact ⟨by nlinarith only [hc, h1], by nlinarith only [hc, h2]⟩

lemma φReparam_strictMonoOn {p₀ d₀ : ℝ} (hp₀ : 0 < p₀) (hd : d₀ ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    StrictMonoOn (φReparam p₀ d₀) (Icc 0 1) := by
  have hc : 0 < 2 * p₀ / (1 + d₀) := div_pos (by linarith only [hp₀]) (by linarith only [hd.1])
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (φReparam_contDiff p₀ d₀).continuous.continuousOn fun s hs => ?_
  rw [interior_Icc] at hs
  have hb := φReparam_deriv_bounds hp₀ hd ⟨hs.1.le, hs.2.le⟩
  linarith only [hb.1, hc]

/-! ### 2. `OutwardCurveData` interface for `Suspension.lean` -/

/-- Packaged extended `C^1` curve `γ_ext` across the fold and both regular wing bands. -/
structure OutwardCurveData {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (R₀ : ℝ) (S : OutwardSheetData A I G R₀) where
  δ_cur : ℝ
  ε_cur : ℝ
  c_cnt : ℝ
  n_in : Λ → ℝ → ℕ
  m_out : Λ → ℝ → ℕ
  γ_ext : Λ → ℝ → ℝ → Three
  hδ_cur : 0 < δ_cur
  hδ_le : δ_cur ≤ S.δ_out
  hε_cur : 0 < ε_cur
  hε_le : ε_cur ≤ S.ε_out
  hc_cnt : 0 < c_cnt
  hN_in_pos : ∀ μ ∈ ball μ₀ δ_cur, ∀ ε ∈ Ioo 0 ε_cur, 2 ≤ n_in μ ε
  hband_gap : ∀ μ ∈ ball μ₀ δ_cur, ∀ ε ∈ Ioo 0 ε_cur,
    n_in μ ε + 3 ≤ m_out μ ε ∧ c_cnt ≤ ((m_out μ ε : ℝ) - (n_in μ ε : ℝ) - 3) * ε
  hγ_cd : ∀ μ ∈ ball μ₀ δ_cur, ∀ ε ∈ Ioo 0 ε_cur,
    ∀ s ∈ Icc (-(m_out μ ε : ℝ) - 1) ((m_out μ ε : ℝ) + 1),
      ContDiffAt ℝ 1 (γ_ext μ ε) s ∧ deriv (γ_ext μ ε) s ≠ 0
  hγ_step : ∀ μ ∈ ball μ₀ δ_cur, ∀ ε ∈ Ioo 0 ε_cur,
    ∀ s ∈ Icc (-(m_out μ ε : ℝ) - 1) (m_out μ ε : ℝ),
      (A.a μ).s.step ε (γ_ext μ ε s) = γ_ext μ ε (s + 1)
  hγ_box : ∀ μ ∈ ball μ₀ δ_cur, ∀ ε ∈ Ioo 0 ε_cur,
    ∀ s ∈ Icc (-(m_out μ ε : ℝ) - 1) ((m_out μ ε : ℝ) + 1),
      γ_ext μ ε s ∈ (A.a μ).s.box
  hγ_inj : ∀ μ ∈ ball μ₀ δ_cur, ∀ ε ∈ Ioo 0 ε_cur,
    InjOn (γ_ext μ ε) (Icc (-(m_out μ ε : ℝ) - 1) ((m_out μ ε : ℝ) + 1))
  hγ_inter : ∀ μ ∈ ball μ₀ δ_cur, ∀ ε ∈ Ioo 0 ε_cur,
    ∀ s ∈ Icc (-(m_out μ ε : ℝ)) (m_out μ ε : ℝ),
      γ_ext μ ε s ∈ incoming (A.a μ).s ε (S.p μ) (S.L μ ε) ∩
        outgoing (A.a μ).s ε (S.p μ) (S.R μ ε)
  hγ_L : ∀ μ ∈ ball μ₀ δ_cur, ∀ ε ∈ Ioo 0 ε_cur,
    ∀ s ∈ Icc (-(m_out μ ε : ℝ)) (-(n_in μ ε : ℝ)),
      base (γ_ext μ ε s) ∈ (S.p μ).left ∧ γ_ext μ ε s = graph (S.L μ ε) (base (γ_ext μ ε s))
  hγ_R : ∀ μ ∈ ball μ₀ δ_cur, ∀ ε ∈ Ioo 0 ε_cur,
    ∀ s ∈ Icc (n_in μ ε : ℝ) (m_out μ ε : ℝ),
      base (γ_ext μ ε s) ∈ (S.p μ).right ∧ γ_ext μ ε s = graph (S.R μ ε) (base (γ_ext μ ε s))
  hγ_central_of_s : ∀ μ ∈ ball μ₀ δ_cur, ∀ ε ∈ Ioo 0 ε_cur,
    ∀ s ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (-R₀) R₀, γ_ext μ ε s = S.C.curve μ (Real.sqrt ε) r
  hγ_central_of_r : ∀ μ ∈ ball μ₀ δ_cur, ∀ ε ∈ Ioo 0 ε_cur,
    ∀ r ∈ Icc (-R₀) R₀, ∃ s ∈ Ioo (-(n_in μ ε : ℝ) + 1) ((n_in μ ε : ℝ) - 1),
      γ_ext μ ε s = S.C.curve μ (Real.sqrt ε) r

/-! ### 3. Internal context `CurveCtx` and modular proof lemmas -/

private structure CurveCtx (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (R₀ : ℝ) (S : OutwardSheetData A I G R₀) where
  δ_cur : ℝ
  h_cur : ℝ
  ε_cur : ℝ
  c_cnt : ℝ
  hδ_cur : 0 < δ_cur
  hδ_le : δ_cur ≤ S.δ_out
  hδ_H : δ_cur ≤ S.C.S.δ_H
  hh_cur : 0 < h_cur
  hh_H : h_cur < S.C.S.h_H
  hε_cur : 0 < ε_cur
  hε_cur_eq : ε_cur = h_cur ^ 2
  hε_le : ε_cur ≤ S.ε_out
  hc_cnt : 0 < c_cnt
  hc_cnt_eq : c_cnt = S.d_in / (16 * A.k_loc μ₀)
  hk_bd : ∀ μ ∈ ball μ₀ δ_cur, |A.k_loc μ - A.k_loc μ₀| ≤ A.k_loc μ₀ / 8
  hsmall_Cp : S.C.C_p * h_cur ≤ A.k_loc μ₀ / 8
  hsmall_R : 3 * A.k_loc μ₀ * h_cur ≤ min (1 / 2) R₀
  hsmall_Rbig : h_cur * S.C.R_big ≤ S.d_in / 16
  hsmall_step : A.k_loc μ₀ * ε_cur ≤ S.d_in / 128

section CurveCtxLemmas

variable {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
  {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}

private def CurveCtx.stepFwd (_K : CurveCtx A I G R₀ S) (μ : Λ) (ε : ℝ) (q : Three) : Three :=
  (A.a μ).s.step ε q

private def CurveCtx.stepInvH (_K : CurveCtx A I G R₀ S) (μ : Λ) (ε : ℝ) (q : Three) : Three :=
  fromHeight (A.a μ) ε (I.Gh μ ε (toHeight (A.a μ) ε q))

private def CurveCtx.N1 (_K : CurveCtx A I G R₀ S) (ε : ℝ) : ℕ :=
  Nat.ceil ((17 / 16 : ℝ) * S.d_in / ((15 / 16 : ℝ) * A.k_loc μ₀ * ε))

private def CurveCtx.N2 (_K : CurveCtx A I G R₀ S) (ε : ℝ) : ℕ :=
  Nat.floor ((22 / 16 : ℝ) * S.d_in / ((17 / 16 : ℝ) * A.k_loc μ₀ * ε))

private def CurveCtx.n_in (K : CurveCtx A I G R₀ S) (μ : Λ) (ε : ℝ) : ℕ :=
  S.C.N_step μ (Real.sqrt ε) + K.N1 ε

private def CurveCtx.m_out (K : CurveCtx A I G R₀ S) (μ : Λ) (ε : ℝ) : ℕ :=
  S.C.N_step μ (Real.sqrt ε) + K.N2 ε

private def CurveCtx.φ (_K : CurveCtx A I G R₀ S) (μ : Λ) (ε : ℝ) (s : ℝ) : ℝ :=
  let h := Real.sqrt ε
  φReparam (S.C.p_step μ h 0) (deriv (S.C.p_step μ h) 0) s

private def CurveCtx.γ0 (K : CurveCtx A I G R₀ S) (μ : Λ) (ε : ℝ) (s : ℝ) : Three :=
  S.C.curve μ (Real.sqrt ε) (K.φ μ ε s)

private def CurveCtx.γ_ext (K : CurveCtx A I G R₀ S) (μ : Λ) (ε : ℝ) (s : ℝ) : Three :=
  let k : ℤ := ⌊s⌋
  let τ : ℝ := s - (k : ℝ)
  if 0 ≤ k then (K.stepFwd μ ε)^[k.toNat] (K.γ0 μ ε τ)
  else (K.stepInvH μ ε)^[(-k).toNat] (K.γ0 μ ε τ)

private lemma exists_curveCtx (S : OutwardSheetData A I G R₀) :
    Nonempty (CurveCtx A I G R₀ S) := by
  have hk₀ : 0 < A.k_loc μ₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hd_in : 0 < S.d_in := by rw [S.hd_in_eq]; linarith only [S.hd_out]
  have hk_cont : ContinuousAt A.k_loc μ₀ :=
    A.k_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self A.hδ_a))
  obtain ⟨δ_k, hδ_k, hδ_k_bd⟩ := Metric.continuousAt_iff.mp hk_cont (A.k_loc μ₀ / 8) (by positivity)
  let δ_cur := min (min S.δ_out δ_k) S.C.S.δ_H
  have hδ_cur : 0 < δ_cur := lt_min (lt_min S.hδ_out hδ_k) S.C.S.hδ_H
  let h_cur := min
    (min (min (Real.sqrt S.ε_out) (S.C.S.h_H / 2)) (A.k_loc μ₀ / (8 * S.C.C_p)))
    (min (min (1 / 2) R₀ / (3 * A.k_loc μ₀))
      (min (S.d_in / (16 * S.C.R_big)) (Real.sqrt (S.d_in / (128 * A.k_loc μ₀)))))
  have hh_cur : 0 < h_cur := by
    have := S.hε_out; have := S.C.hC_p; have := S.hR₀; have := S.C.hR_big; have := S.C.S.hh_H
    exact lt_min (lt_min (lt_min (Real.sqrt_pos.mpr S.hε_out) (by positivity)) (by positivity))
      (lt_min (div_pos (lt_min (by norm_num) S.hR₀) (by positivity))
        (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))))
  let ε_cur := h_cur ^ 2
  have hh_H : h_cur < S.C.S.h_H :=
    lt_of_le_of_lt (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)) (by linarith only [S.C.S.hh_H])
  have hε_le : ε_cur ≤ S.ε_out :=
    (pow_le_pow_left₀ hh_cur.le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)) 2).trans_eq
      (Real.sq_sqrt S.hε_out.le)
  have hsmall_Cp : S.C.C_p * h_cur ≤ A.k_loc μ₀ / 8 := by
    have h1 : h_cur ≤ A.k_loc μ₀ / (8 * S.C.C_p) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by have := S.C.hC_p; positivity : 0 < 8 * S.C.C_p)).mp h1
    linarith only [h2]
  have hsmall_R : 3 * A.k_loc μ₀ * h_cur ≤ min (1 / 2) R₀ := by
    have h1 : h_cur ≤ min (1 / 2) R₀ / (3 * A.k_loc μ₀) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 3 * A.k_loc μ₀)).mp h1
    linarith only [h2]
  have hsmall_Rbig : h_cur * S.C.R_big ≤ S.d_in / 16 := by
    have h1 : h_cur ≤ S.d_in / (16 * S.C.R_big) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by have := S.C.hR_big; positivity : 0 < 16 * S.C.R_big)).mp h1
    linarith only [h2]
  have hsmall_step : A.k_loc μ₀ * ε_cur ≤ S.d_in / 128 := by
    have h1 : h_cur ≤ Real.sqrt (S.d_in / (128 * A.k_loc μ₀)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 : ε_cur ≤ S.d_in / (128 * A.k_loc μ₀) :=
      (pow_le_pow_left₀ hh_cur.le h1 2).trans_eq (Real.sq_sqrt (by positivity))
    have h3 := (le_div_iff₀ (by positivity : 0 < 128 * A.k_loc μ₀)).mp h2
    linarith only [h3]
  exact ⟨{
    δ_cur := δ_cur, h_cur := h_cur, ε_cur := ε_cur
    c_cnt := S.d_in / (16 * A.k_loc μ₀)
    hδ_cur := hδ_cur, hδ_le := (min_le_left _ _).trans (min_le_left _ _), hδ_H := min_le_right _ _
    hh_cur := hh_cur, hh_H := hh_H
    hε_cur := sq_pos_of_pos hh_cur, hε_cur_eq := rfl, hε_le := hε_le
    hc_cnt := by positivity, hc_cnt_eq := rfl
    hk_bd := fun μ hμ => (Real.dist_eq _ _ ▸ hδ_k_bd (lt_of_lt_of_le (mem_ball.mp hμ) ((min_le_left _ _).trans (min_le_right _ _)))).le
    hsmall_Cp := hsmall_Cp, hsmall_R := hsmall_R
    hsmall_Rbig := hsmall_Rbig, hsmall_step := hsmall_step
  }⟩

/-! ### 4. Band arithmetic, `φ` bounds, and central/outer iteration lemmas -/

private lemma CurveCtx.hk0 (K : CurveCtx A I G R₀ S) : 0 < A.k_loc μ₀ :=
  A.k_pos μ₀ (mem_ball_self A.hδ_a)

private lemma CurveCtx.hd_in (K : CurveCtx A I G R₀ S) : 0 < S.d_in := by
  rw [S.hd_in_eq]; linarith only [S.hd_out]

private lemma CurveCtx.hh_le (K : CurveCtx A I G R₀ S) {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) :
    Real.sqrt ε ≤ K.h_cur :=
  (Real.sqrt_le_sqrt (hε.2.le.trans_eq K.hε_cur_eq)).trans_eq (Real.sqrt_sq K.hh_cur.le)

private lemma CurveCtx.hh_c (K : CurveCtx A I G R₀ S) {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) :
    Real.sqrt ε ∈ Ioo 0 S.C.h_c :=
  ⟨Real.sqrt_pos.mpr hε.1,
    lt_of_lt_of_le (Real.sqrt_lt_sqrt hε.1.le (lt_of_lt_of_le hε.2 K.hε_le)) S.hε_sq⟩

private lemma CurveCtx.band_arith (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) :
    2 ≤ K.n_in μ ε ∧
    K.n_in μ ε + 3 ≤ K.m_out μ ε ∧
    K.c_cnt ≤ ((K.m_out μ ε : ℝ) - (K.n_in μ ε : ℝ) - 3) * ε ∧
    S.d_in / 16 + ((K.N2 ε : ℝ) + 2) * ((17 / 16 : ℝ) * A.k_loc μ₀ * ε) < (3 / 2 : ℝ) * S.d_in ∧
    (17 / 16 : ℝ) * S.d_in ≤ (K.N1 ε : ℝ) * ((15 / 16 : ℝ) * A.k_loc μ₀ * ε) := by
  have hk0 := K.hk0
  have hd_in := K.hd_in
  have hst : A.k_loc μ₀ * ε ≤ S.d_in / 128 :=
    (mul_le_mul_of_nonneg_left hε.2.le hk0.le).trans K.hsmall_step
  have hden1 : 0 < (15 / 16 : ℝ) * A.k_loc μ₀ * ε := by have := hε.1; positivity
  have hden2 : 0 < (17 / 16 : ℝ) * A.k_loc μ₀ * ε := by have := hε.1; positivity
  have hN1_lo : (17 / 16 : ℝ) * S.d_in ≤ (K.N1 ε : ℝ) * ((15 / 16 : ℝ) * A.k_loc μ₀ * ε) :=
    (div_le_iff₀ hden1).mp (Nat.le_ceil _)
  have hN1_hi : (K.N1 ε : ℝ) < (17 / 16 : ℝ) * S.d_in / ((15 / 16 : ℝ) * A.k_loc μ₀ * ε) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hN2_hi : (K.N2 ε : ℝ) * ((17 / 16 : ℝ) * A.k_loc μ₀ * ε) ≤ (22 / 16 : ℝ) * S.d_in :=
    (le_div_iff₀ hden2).mp (Nat.floor_le (by positivity))
  have hN2_lo : (22 / 16 : ℝ) * S.d_in / ((17 / 16 : ℝ) * A.k_loc μ₀ * ε) - 1 < (K.N2 ε : ℝ) :=
    Nat.sub_one_lt_floor _
  have hratio : 128 ≤ S.d_in / (A.k_loc μ₀ * ε) :=
    (le_div_iff₀ (mul_pos hk0 hε.1)).mpr (by linarith only [hst])
  have hN1_eq : (17 / 16 : ℝ) * S.d_in / ((15 / 16 : ℝ) * A.k_loc μ₀ * ε) =
      (17 / 15 : ℝ) * (S.d_in / (A.k_loc μ₀ * ε)) := by field_simp [hk0.ne', hε.1.ne']
  have hN2_eq : (22 / 16 : ℝ) * S.d_in / ((17 / 16 : ℝ) * A.k_loc μ₀ * ε) =
      (22 / 17 : ℝ) * (S.d_in / (A.k_loc μ₀ * ε)) := by field_simp [hk0.ne', hε.1.ne']
  have hgap_r : (1 / 16 : ℝ) * (S.d_in / (A.k_loc μ₀ * ε)) ≤ (K.N2 ε : ℝ) - (K.N1 ε : ℝ) - 3 := by
    rw [hN1_eq] at hN1_hi; rw [hN2_eq] at hN2_lo; linarith only [hN1_hi, hN2_lo, hratio]
  have hN_in_2 : 2 ≤ K.n_in μ ε := by
    have h1 : (2 : ℝ) ≤ (K.N1 ε : ℝ) := by
      have hle' := (div_le_iff₀ hden1).mpr hN1_lo
      rw [hN1_eq] at hle'; linarith only [hle', hratio]
    have h2 : 2 ≤ K.N1 ε := by exact_mod_cast h1
    dsimp only [CurveCtx.n_in]; omega
  have hN1_N2 : K.N1 ε + 3 ≤ K.N2 ε := by
    have hpos : (0 : ℝ) < S.d_in / (A.k_loc μ₀ * ε) := by have := hε.1; positivity
    have hreal : (K.N1 ε : ℝ) + 3 ≤ (K.N2 ε : ℝ) := by linarith only [hgap_r, hpos]
    exact_mod_cast hreal
  have hband : K.n_in μ ε + 3 ≤ K.m_out μ ε := by
    dsimp only [CurveCtx.n_in, CurveCtx.m_out]; omega
  have hcnt : K.c_cnt ≤ ((K.m_out μ ε : ℝ) - (K.n_in μ ε : ℝ) - 3) * ε := by
    have hsub : (K.m_out μ ε : ℝ) - (K.n_in μ ε : ℝ) = (K.N2 ε : ℝ) - (K.N1 ε : ℝ) := by
      dsimp only [CurveCtx.n_in, CurveCtx.m_out]; push_cast; ring
    rw [hsub, K.hc_cnt_eq]
    calc S.d_in / (16 * A.k_loc μ₀)
        = (1 / 16 : ℝ) * (S.d_in / (A.k_loc μ₀ * ε)) * ε := by field_simp [hk0.ne', hε.1.ne']
      _ ≤ ((K.N2 ε : ℝ) - (K.N1 ε : ℝ) - 3) * ε := mul_le_mul_of_nonneg_right hgap_r hε.1.le
  have hup : S.d_in / 16 + ((K.N2 ε : ℝ) + 2) * ((17 / 16 : ℝ) * A.k_loc μ₀ * ε) < (3 / 2 : ℝ) * S.d_in := by
    linarith only [hN2_hi, hst, hd_in]
  exact ⟨hN_in_2, hband, hcnt, hup, hN1_lo⟩

private lemma CurveCtx.p0_bounds (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) :
    let h := Real.sqrt ε
    (3 / 4 : ℝ) * A.k_loc μ₀ * h ≤ S.C.p_step μ h 0 ∧
    S.C.p_step μ h 0 ≤ (5 / 4 : ℝ) * A.k_loc μ₀ * h ∧
    deriv (S.C.p_step μ h) 0 ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
  dsimp only
  have hμc := ball_subset_ball (K.hδ_le.trans S.hδ_le) hμ
  have hh := K.hh_c hε
  have hh_le := K.hh_le hε
  have hk := abs_le.mp (K.hk_bd μ hμ)
  have hCp : S.C.C_p * Real.sqrt ε ≤ A.k_loc μ₀ / 8 :=
    (mul_le_mul_of_nonneg_left hh_le S.C.hC_p.le).trans K.hsmall_Cp
  have hp := abs_le.mp (S.C.p_step_bd μ hμc (Real.sqrt ε) hh 0 ⟨by linarith only [S.hR₀], by linarith only [S.hR₀]⟩)
  have hd := S.C.p_step_deriv μ hμc (Real.sqrt ε) hh 0 ⟨by linarith only [S.hR₀], by linarith only [S.hR₀]⟩
  exact ⟨by nlinarith only [hp.1, hk.1, hCp, hh.1], by nlinarith only [hp.2, hk.2, hCp, hh.1], hd⟩

private lemma CurveCtx.φ_props (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) :
    K.φ μ ε 0 = 0 ∧
    K.φ μ ε 1 = S.C.p_step μ (Real.sqrt ε) 0 ∧
    deriv (K.φ μ ε) 1 = deriv (S.C.p_step μ (Real.sqrt ε)) 0 * deriv (K.φ μ ε) 0 ∧
    StrictMonoOn (K.φ μ ε) (Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (K.φ μ ε) s) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, K.φ μ ε s ∈ Icc (0 : ℝ) (min (1 / 2) R₀)) ∧
    ContDiff ℝ ∞ (K.φ μ ε) := by
  have hp := K.p0_bounds hμ hε
  have hp0 : 0 < S.C.p_step μ (Real.sqrt ε) 0 := by
    have := K.hk0; have := (K.hh_c hε).1; linarith only [hp.1, mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) K.hk0) (K.hh_c hε).1]
  have h1d : 1 + deriv (S.C.p_step μ (Real.sqrt ε)) 0 ≠ 0 := by linarith only [hp.2.2.1]
  have hmono : StrictMonoOn (K.φ μ ε) (Icc 0 1) := φReparam_strictMonoOn hp0 hp.2.2
  have h0 : K.φ μ ε 0 = 0 := φReparam_zero _ _
  have h1 : K.φ μ ε 1 = S.C.p_step μ (Real.sqrt ε) 0 := φReparam_one h1d
  have hdp : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (K.φ μ ε) s := fun s hs => by
    have hb := φReparam_deriv_bounds hp0 hp.2.2 hs
    dsimp only at hb
    have hc : 0 < 2 * S.C.p_step μ (Real.sqrt ε) 0 / (1 + deriv (S.C.p_step μ (Real.sqrt ε)) 0) :=
      div_pos (by linarith only [hp0]) (by linarith only [hp.2.2.1])
    exact lt_of_lt_of_le (half_pos hc) hb.1
  have hrange : ∀ s ∈ Icc (0 : ℝ) 1, K.φ μ ε s ∈ Icc (0 : ℝ) (min (1 / 2) R₀) := fun s hs => by
    have hlo : 0 ≤ K.φ μ ε s := h0 ▸ hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1
    have hhi : K.φ μ ε s ≤ S.C.p_step μ (Real.sqrt ε) 0 :=
      h1 ▸ hmono.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2
    have hle_R : S.C.p_step μ (Real.sqrt ε) 0 ≤ min (1 / 2) R₀ := by
      have h1 := mul_le_mul_of_nonneg_left (K.hh_le hε) (by have := K.hk0; positivity : 0 ≤ 3 * A.k_loc μ₀)
      have hp_pos : 0 ≤ A.k_loc μ₀ * Real.sqrt ε := mul_nonneg K.hk0.le (K.hh_c hε).1.le
      linarith only [hp.2.1, h1, K.hsmall_R, hp_pos]
    exact ⟨hlo, hhi.trans hle_R⟩
  have hd_eq : deriv (K.φ μ ε) 1 = deriv (S.C.p_step μ (Real.sqrt ε)) 0 * deriv (K.φ μ ε) 0 := by
    have h0' : deriv (K.φ μ ε) 0 = 2 * S.C.p_step μ (Real.sqrt ε) 0 / (1 + deriv (S.C.p_step μ (Real.sqrt ε)) 0) :=
      φReparam_deriv_zero _ _
    have h1' : deriv (K.φ μ ε) 1 = deriv (S.C.p_step μ (Real.sqrt ε)) 0 *
        (2 * S.C.p_step μ (Real.sqrt ε) 0 / (1 + deriv (S.C.p_step μ (Real.sqrt ε)) 0)) :=
      φReparam_deriv_one _ _
    rw [h1', h0']
  exact ⟨h0, h1, hd_eq, hmono, hdp, hrange, φReparam_contDiff _ _⟩

private lemma CurveCtx.stepFwd_stepInvH (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {q : Three}
    (hq_win : toHeight (A.a μ) ε q ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win) :
    K.stepInvH μ ε q ∈ (A.a μ).s.box ∧ K.stepFwd μ ε (K.stepInvH μ ε q) = q := by
  have hμI := ball_subset_ball (K.hδ_le.trans S.hδ_I) hμ
  have hμa := ball_subset_ball (K.hδ_le.trans S.hδ_a) hμ
  have hεI : ε ∈ Ioo (-I.ε_inv) I.ε_inv :=
    ⟨by linarith only [hε.1, I.hε_inv], (hε.2.trans_le K.hε_le).trans_le S.hε_le_I⟩
  have hεa : ε ∈ Ioo 0 A.ε_a := ⟨hε.1, (hε.2.trans_le K.hε_le).trans_le S.hε_le_a⟩
  have hfh := I.Fh_Gh μ hμI ε hεI _ (ball_subset_ball S.hr_win_I hq_win)
  have hbox : K.stepInvH μ ε q ∈ (A.a μ).s.box := by
    rw [A.box_eq μ hμa]; exact hfh.1.2.2
  refine ⟨hbox, ?_⟩
  dsimp only [CurveCtx.stepFwd, CurveCtx.stepInvH]
  rw [A.step_fromHeight_eq hμa hεa (by rw [← A.box_eq μ hμa]; exact hbox), hfh.2,
      fromHeight_toHeight (A.a μ) hε.1.ne']

private lemma CurveCtx.stepInvH_stepFwd (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {q : Three}
    (hq_box : q ∈ (A.a μ).s.box)
    (hq_win : toHeight (A.a μ) ε q ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win)
    (hq_next : toHeight (A.a μ) ε (K.stepFwd μ ε q) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win) :
    K.stepInvH μ ε (K.stepFwd μ ε q) = q := by
  have hμI := ball_subset_ball (K.hδ_le.trans S.hδ_I) hμ
  have hμa := ball_subset_ball (K.hδ_le.trans S.hδ_a) hμ
  have hεI : ε ∈ Ioo (-I.ε_inv) I.ε_inv :=
    ⟨by linarith only [hε.1, I.hε_inv], (hε.2.trans_le K.hε_le).trans_le S.hε_le_I⟩
  have hεa : ε ∈ Ioo 0 A.ε_a := ⟨hε.1, (hε.2.trans_le K.hε_le).trans_le S.hε_le_a⟩
  have hst : K.stepFwd μ ε q = fromHeight (A.a μ) ε (A.Fh μ ε (toHeight (A.a μ) ε q)) := by
    have h := A.step_fromHeight_eq hμa hεa (w := toHeight (A.a μ) ε q)
      (by rw [fromHeight_toHeight (A.a μ) hε.1.ne', ← A.box_eq μ hμa]; exact hq_box)
    rwa [fromHeight_toHeight (A.a μ) hε.1.ne'] at h
  have hto_eq : toHeight (A.a μ) ε (K.stepFwd μ ε q) = A.Fh μ ε (toHeight (A.a μ) ε q) := by
    rw [hst, toHeight_fromHeight (A.a μ) hε.1.ne']
  dsimp only [CurveCtx.stepInvH]
  rw [hto_eq, I.Gh_Fh μ hμI ε hεI _ (ball_subset_ball S.hr_win_I hq_win)
    (by rw [← hto_eq]; exact ball_subset_ball S.hr_win_I hq_next),
    fromHeight_toHeight (A.a μ) hε.1.ne']

private lemma CurveCtx.central_iter_L (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {r : ℝ} (hr : r ∈ Icc (-R₀) R₀) :
    let h := Real.sqrt ε
    ∀ j ≤ S.C.N_step μ h,
      let Y := (S.C.Φ_inv μ h)^[j] (r, S.C.Z_star μ h r, S.C.M_star μ h r)
      (K.stepInvH μ ε)^[j] (S.C.curve μ h r) = fromHeight (A.a μ) ε (scaleH h Y) ∧
      scaleH h Y ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win ∧
      fromHeight (A.a μ) ε (scaleH h Y) ∈ (S.L μ ε).window ∧
      fromHeight (A.a μ) ε (scaleH h Y) ∈ (S.R μ ε).window := by
  dsimp only
  have hμo := ball_subset_ball K.hδ_le hμ
  have hμc := ball_subset_ball (K.hδ_le.trans S.hδ_le) hμ
  have hεo : ε ∈ Ioo 0 S.ε_out := ⟨hε.1, hε.2.trans_le K.hε_le⟩
  have hh := K.hh_c hε
  have hhh := Real.sq_sqrt hε.1.le
  have hr' : r ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  intro j; induction j with
  | zero =>
    intro hj
    have hw := S.hiter_L_win μ hμo ε hεo r hr 0 hj
    refine ⟨?_, hw.1, hw.2.1, hw.2.2⟩
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, S.C.curve_eq, hhh]
    rfl
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hw := S.hiter_L_win μ hμo ε hεo r hr (j + 1) hj
    have hcur_box := S.C.iter_L_box μ hμc (Real.sqrt ε) hh r hr' _
      (S.C.ZM_mem μ hμc (Real.sqrt ε) hh r hr') j (by omega)
    have hinv_eq := (S.C.S.inv_eq μ (ball_subset_ball K.hδ_H hμ) (Real.sqrt ε)
      ⟨hh.1, (K.hh_le hε).trans_lt K.hh_H⟩ _ hcur_box.1 hcur_box.2.1 hcur_box.2.2.1).2
    refine ⟨?_, hw.1, hw.2.1, hw.2.2⟩
    rw [Function.iterate_succ_apply', hprev.1, CurveCtx.stepInvH,
        toHeight_fromHeight (A.a μ) hε.1.ne', Function.iterate_succ_apply', S.C.Φ_inv_eq]
    rw [hhh] at hinv_eq; rw [hinv_eq]

private lemma CurveCtx.central_iter_R (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {r : ℝ} (hr : r ∈ Icc (-R₀) R₀) :
    let h := Real.sqrt ε
    ∀ j ≤ S.C.N_step μ h,
      let Y := (S.C.Φ_fwd μ h)^[j] (r, S.C.Z_star μ h r, S.C.M_star μ h r)
      (K.stepFwd μ ε)^[j] (S.C.curve μ h r) = fromHeight (A.a μ) ε (scaleH h Y) ∧
      scaleH h Y ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win ∧
      fromHeight (A.a μ) ε (scaleH h Y) ∈ (S.L μ ε).window ∧
      fromHeight (A.a μ) ε (scaleH h Y) ∈ (S.R μ ε).window := by
  dsimp only
  have hμo := ball_subset_ball K.hδ_le hμ
  have hμc := ball_subset_ball (K.hδ_le.trans S.hδ_le) hμ
  have hμa := ball_subset_ball (K.hδ_le.trans S.hδ_a) hμ
  have hεo : ε ∈ Ioo 0 S.ε_out := ⟨hε.1, hε.2.trans_le K.hε_le⟩
  have hεa : ε ∈ Ioo 0 A.ε_a := ⟨hε.1, lt_of_lt_of_le hεo.2 S.hε_le_a⟩
  have hh := K.hh_c hε
  have hhh := Real.sq_sqrt hε.1.le
  have hr' : r ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  intro j; induction j with
  | zero =>
    intro hj
    have hw := S.hiter_R_win μ hμo ε hεo r hr 0 hj
    refine ⟨?_, hw.1, hw.2.1, hw.2.2⟩
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, S.C.curve_eq, hhh]
    rfl
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hw := S.hiter_R_win μ hμo ε hεo r hr (j + 1) hj
    have hcur_box := S.C.iter_R_box μ hμc (Real.sqrt ε) hh r hr' _
      (S.C.ZM_mem μ hμc (Real.sqrt ε) hh r hr') j (by omega)
    have hbox_pt : fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) ((S.C.Φ_fwd μ (Real.sqrt ε))^[j]
        (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r))) ∈ ball (0 : Three) A.r_box := by
      simpa [hhh] using hcur_box.2.2.2.2
    have hfwd_eq := (S.C.S.fwd_eq μ (ball_subset_ball K.hδ_H hμ) (Real.sqrt ε)
      ⟨hh.1, (K.hh_le hε).trans_lt K.hh_H⟩ _ hcur_box.1 hcur_box.2.1 hcur_box.2.2.1).2.2
    refine ⟨?_, hw.1, hw.2.1, hw.2.2⟩
    rw [Function.iterate_succ_apply', hprev.1, CurveCtx.stepFwd,
        A.step_fromHeight_eq hμa hεa hbox_pt, Function.iterate_succ_apply', S.C.Φ_fwd_eq]
    rw [hhh] at hfwd_eq; rw [hfwd_eq]

private lemma CurveCtx.outer_win_of_L (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {d_v u : ℝ}
    (hd_pos : 0 < d_v) (hd_lt : d_v < S.d_out)
    (hd_cut : Real.sqrt ε * (S.C.T_cut + 1) ≤ d_v)
    (hu : |u - A.u0 μ| ≤ S.r_trap) (hξ : ε / d_v ^ 2 ≤ S.ξ_trap) :
    let q := fromHeight (A.a μ) ε (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u)
    q ∈ (A.a μ).s.box ∧ q ∈ (S.L μ ε).window ∧ q ∈ (S.R μ ε).window := by
  dsimp only
  have hμo := ball_subset_ball K.hδ_le hμ
  have hεo : ε ∈ Ioo 0 S.ε_out := ⟨hε.1, hε.2.trans_le K.hε_le⟩
  have hex := S.hL_exact_box μ hμo ε hεo d_v ⟨hd_pos, hd_lt.le⟩ u hu hξ
  have hL_w : fromHeight (A.a μ) ε (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u) ∈ (S.L μ ε).window := by
    rw [S.hL_win μ hμo ε hεo]; left; refine ⟨hex.2.1, ?_⟩
    rw [toHeight_fromHeight (A.a μ) hε.1.ne']
    refine ⟨⟨by linarith only [hd_lt], by linarith only [hd_cut, Real.sqrt_pos.mpr hε.1]⟩, ?_, hex.2.2⟩
    have : -d_v * u / -d_v = u := mul_div_cancel_left₀ u (by linarith only [hd_pos])
    rw [this]; exact lt_of_le_of_lt hu S.hr_trap_lt_u_win
  have hR_w : fromHeight (A.a μ) ε (-d_v, -d_v * u, m_L A G μ d_v (ε / d_v ^ 2) u) ∈ (S.R μ ε).window := by
    rw [S.hR_win μ hμo ε hεo]; right; refine ⟨hex.2.1, ?_⟩
    rw [toHeight_fromHeight (A.a μ) hε.1.ne']
    have hz_bd : |-d_v * u| < S.r_z_win := by
      have hu0 := S.hM_u_bd μ hμo
      have hu_abs : |u| < S.r_z_win / (2 * S.d_out) := by
        have ha := abs_add_le (u - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at ha
        linarith only [ha, hu, S.hr_trap_u, hu0, G.hr_u]
      have hmul : |-d_v * u| = d_v * |u| := by rw [abs_mul, abs_neg, abs_of_pos hd_pos]
      rw [hmul]
      have h1 := mul_lt_mul_of_pos_left hu_abs hd_pos
      have h2 : d_v * (S.r_z_win / (2 * S.d_out)) ≤ S.d_out * (S.r_z_win / (2 * S.d_out)) :=
        mul_le_mul_of_nonneg_right hd_lt.le (div_nonneg S.hr_z_win.le (by linarith only [S.hd_out]))
      have h3 : S.d_out * (S.r_z_win / (2 * S.d_out)) = S.r_z_win / 2 := by field_simp [S.hd_out.ne']
      linarith only [h1, h2, h3, S.hr_z_win]
    exact ⟨⟨by linarith only [hd_lt], by
      have := mul_pos (Real.sqrt_pos.mpr hε.1) (by linarith only [S.C.hT_cut_pos] : 0 < S.C.T_cut + 1 / 2)
      linarith only [hd_pos, this]⟩, hz_bd, hex.2.2⟩
  exact ⟨hex.2.1, hL_w, hR_w⟩

private lemma CurveCtx.outer_win_of_R (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {d_v u : ℝ}
    (hd_pos : 0 < d_v) (hd_lt : d_v < S.d_out)
    (hd_cut : Real.sqrt ε * (S.C.T_cut + 1) ≤ d_v)
    (hu : |u - A.u0 μ| ≤ S.r_trap) (hξ : ε / d_v ^ 2 ≤ S.ξ_trap) :
    let q := fromHeight (A.a μ) ε (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u)
    q ∈ (A.a μ).s.box ∧ q ∈ (S.L μ ε).window ∧ q ∈ (S.R μ ε).window := by
  dsimp only
  have hμo := ball_subset_ball K.hδ_le hμ
  have hεo : ε ∈ Ioo 0 S.ε_out := ⟨hε.1, hε.2.trans_le K.hε_le⟩
  have hex := S.hR_exact_box μ hμo ε hεo d_v ⟨hd_pos, hd_lt.le⟩ u hu hξ
  have hR_w : fromHeight (A.a μ) ε (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u) ∈ (S.R μ ε).window := by
    rw [S.hR_win μ hμo ε hεo]; left; refine ⟨hex.2.1, ?_⟩
    rw [toHeight_fromHeight (A.a μ) hε.1.ne']
    refine ⟨⟨by linarith only [hd_cut, Real.sqrt_pos.mpr hε.1], hd_lt⟩, ?_, hex.2.2⟩
    rw [mul_div_cancel_left₀ u hd_pos.ne']
    exact lt_of_le_of_lt hu S.hr_trap_lt_u_win
  have hL_w : fromHeight (A.a μ) ε (d_v, d_v * u, m_R A G μ d_v (ε / d_v ^ 2) u) ∈ (S.L μ ε).window := by
    rw [S.hL_win μ hμo ε hεo]; right; refine ⟨hex.2.1, ?_⟩
    rw [toHeight_fromHeight (A.a μ) hε.1.ne']
    have hz_bd : |d_v * u| < S.r_z_win := by
      have hu0 := S.hM_u_bd μ hμo
      have hu_abs : |u| < S.r_z_win / (2 * S.d_out) := by
        have ha := abs_add_le (u - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at ha
        linarith only [ha, hu, S.hr_trap_u, hu0, G.hr_u]
      have hmul : |d_v * u| = d_v * |u| := by rw [abs_mul, abs_of_pos hd_pos]
      rw [hmul]
      have h1 := mul_lt_mul_of_pos_left hu_abs hd_pos
      have h2 : d_v * (S.r_z_win / (2 * S.d_out)) ≤ S.d_out * (S.r_z_win / (2 * S.d_out)) :=
        mul_le_mul_of_nonneg_right hd_lt.le (div_nonneg S.hr_z_win.le (by linarith only [S.hd_out]))
      have h3 : S.d_out * (S.r_z_win / (2 * S.d_out)) = S.r_z_win / 2 := by field_simp [S.hd_out.ne']
      linarith only [h1, h2, h3, S.hr_z_win]
    exact ⟨⟨by
      have := mul_pos (Real.sqrt_pos.mpr hε.1) (by linarith only [S.C.hT_cut_pos] : 0 < S.C.T_cut + 1 / 2)
      linarith only [hd_pos, this], hd_lt⟩, hz_bd, hex.2.2⟩
  exact ⟨hex.2.1, hL_w, hR_w⟩

private lemma CurveCtx.outer_iter_L (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {r : ℝ} (hr : r ∈ Icc (-R₀) R₀) :
    let h := Real.sqrt ε
    let n₀ := S.C.N_step μ h
    let W_L := S.C.Ψ_L μ h (r, S.C.Z_star μ h r, S.C.M_star μ h r)
    let d₀ := (-h) * W_L.1
    ∀ m ≤ K.N2 ε + 2,
      ∃ d_m u_m,
        d_m ∈ Ioc (0 : ℝ) ((3 / 2 : ℝ) * S.d_in) ∧
        |u_m - A.u0 μ| ≤ S.r_trap ∧
        ε / d_m ^ 2 ≤ S.ξ_trap ∧
        Real.sqrt ε * (S.C.T_cut + 1) ≤ d_m ∧
        d₀ + (m : ℝ) * ((15 / 16 : ℝ) * A.k_loc μ₀ * ε) ≤ d_m ∧
        d_m ≤ d₀ + (m : ℝ) * ((17 / 16 : ℝ) * A.k_loc μ₀ * ε) ∧
        (K.stepInvH μ ε)^[m] ((K.stepInvH μ ε)^[n₀] (S.C.curve μ h r)) =
          fromHeight (A.a μ) ε (-d_m, -d_m * u_m, m_L A G μ d_m (ε / d_m ^ 2) u_m) := by
  dsimp only
  have hμo := ball_subset_ball K.hδ_le hμ
  have hμc := ball_subset_ball (K.hδ_le.trans S.hδ_le) hμ
  have hμa := ball_subset_ball (K.hδ_le.trans S.hδ_a) hμ
  have hεo : ε ∈ Ioo 0 S.ε_out := ⟨hε.1, hε.2.trans_le K.hε_le⟩
  have hεa : ε ∈ Ioo 0 A.ε_a := ⟨hε.1, lt_of_lt_of_le hεo.2 S.hε_le_a⟩
  have hh := K.hh_c hε
  have hh_le := K.hh_le hε
  have hhh := Real.sq_sqrt hε.1.le
  have hr' : r ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have hW_tr := S.hW_L_trap μ hμo ε hεo r hr
  have hend := S.C.end_L μ hμc (Real.sqrt ε) hh r hr' _ (S.C.ZM_mem μ hμc (Real.sqrt ε) hh r hr')
  have hbox_N := S.C.iter_L_box μ hμc (Real.sqrt ε) hh r hr' _
    (S.C.ZM_mem μ hμc (Real.sqrt ε) hh r hr') (S.C.N_step μ (Real.sqrt ε)) le_rfl
  have hFL0 := (S.C.F_zero μ hμc (Real.sqrt ε) hh r hr').1
  set W_L := S.C.Ψ_L μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)
  set d₀ := (-Real.sqrt ε) * W_L.1
  set u₀ := W_L.2.1 / W_L.1
  have hd0_pos : 0 < d₀ := hW_tr.1.1
  have hd0_le16 : d₀ ≤ S.d_in / 16 := by
    have h1 : -W_L.1 ≤ S.C.R_big := by
      rw [← abs_of_neg (by linarith only [hend.1, S.C.hT_cut_pos])]
      dsimp only [W_L]; rw [S.C.Ψ_L_eq]; exact hbox_N.1
    have h2 : d₀ ≤ Real.sqrt ε * S.C.R_big := by dsimp [d₀]; nlinarith only [h1, hh.1]
    exact h2.trans ((mul_le_mul_of_nonneg_right hh_le S.C.hR_big.le).trans K.hsmall_Rbig)
  have hd0_cut : Real.sqrt ε * (S.C.T_cut + 1) ≤ d₀ := by
    have := mul_le_mul_of_nonneg_left hend.1 hh.1.le; dsimp [d₀]; linarith only [this]
  have hξ0 : ε / d₀ ^ 2 ≤ S.ξ_trap := by
    have heq : ε / d₀ ^ 2 = 1 / W_L.1 ^ 2 := by
      have hne : W_L.1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
      dsimp [d₀]; rw [neg_mul, neg_sq, mul_pow, hhh]; field_simp [hε.1.ne', hne]
    rw [heq]; exact hW_tr.2.2
  have hW_m : W_L.2.2 = m_L A G μ d₀ (ε / d₀ ^ 2) u₀ := by
    rw [S.C.F_L_eq, S.C.mExact_L_eq] at hFL0
    dsimp only [m_L, yCoord] at hFL0 ⊢
    have hne : W_L.1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
    have heq : ε / d₀ ^ 2 / G.ξ_L = 1 / (G.ξ_L * W_L.1 ^ 2) := by
      dsimp [d₀]; rw [neg_mul, neg_sq, mul_pow, hhh]; field_simp [hε.1.ne', G.hξ_L.ne', hne]
    rw [heq, show -1 * Real.sqrt ε * W_L.1 = d₀ by dsimp [d₀]; ring] at *
    linarith only [hFL0]
  have hW_pt : (K.stepInvH μ ε)^[S.C.N_step μ (Real.sqrt ε)] (S.C.curve μ (Real.sqrt ε) r) =
      fromHeight (A.a μ) ε (-d₀, -d₀ * u₀, m_L A G μ d₀ (ε / d₀ ^ 2) u₀) := by
    rw [(K.central_iter_L hμ hε hr _ le_rfl).1,
        show (S.C.Φ_inv μ (Real.sqrt ε))^[S.C.N_step μ (Real.sqrt ε)] = S.C.Ψ_L μ (Real.sqrt ε) from (S.C.Ψ_L_eq _ _).symm]
    show fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) W_L) = _
    have hne : W_L.1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
    congr 1
    exact Prod.ext (by dsimp [d₀, scaleH]; ring)
      (Prod.ext (by dsimp [d₀, u₀, scaleH]; field_simp [hne]) hW_m)
  have hup := (K.band_arith hμ hε).2.2.2.1
  have h32 : (3 / 2 : ℝ) * S.d_in = S.d_out / 2 + S.d_out / 4 := by rw [S.hd_in_eq]; ring
  intro m; induction m with
  | zero =>
    intro _
    exact ⟨d₀, u₀, ⟨hd0_pos, by linarith only [hd0_le16, K.hd_in]⟩, hW_tr.2.1, hξ0, hd0_cut,
      by simp, by simp, by simpa only [Function.iterate_zero_apply] using hW_pt⟩
  | succ m ih =>
    intro hm
    obtain ⟨d_m, u_m, hd_m, hu_m, hξ_m, hcut_m, hlo_m, hhi_m, heq_m⟩ := ih (by omega)
    obtain ⟨d', u', hd'_in, hu'_lt, _, _, hst⟩ :=
      S.hL_trap_pred μ hμo ε hεo d_m ⟨hd_m.1, by linarith only [hd_m.2, h32]⟩ u_m hu_m hξ_m
    have hξ' : ε / d' ^ 2 ≤ S.ξ_trap :=
      (div_le_div_of_nonneg_left hε.1.le (sq_pos_of_pos hd_m.1) (pow_le_pow_left₀ hd_m.1.le hd'_in.1.le 2)).trans hξ_m
    have hcur_win := (S.hL_exact_box μ hμo ε hεo d_m ⟨hd_m.1, by linarith only [hd_m.2, S.hd_in_eq, S.hd_out]⟩ u_m hu_m hξ_m).1
    have hpred_box := (S.hL_exact_box μ hμo ε hεo d' ⟨lt_trans hd_m.1 hd'_in.1, hd'_in.2⟩ u' hu'_lt.le hξ').2.1
    have hpred_win := (S.hL_exact_box μ hμo ε hεo d' ⟨lt_trans hd_m.1 hd'_in.1, hd'_in.2⟩ u' hu'_lt.le hξ').1
    have hstep_tight := S.hpFwd_tight_bd μ hμo ε hεo _ hpred_win
    have hdx_eq : -d' + ε * A.pFwd μ ε (-d', -d' * u', m_L A G μ d' (ε / d' ^ 2) u') = -d_m := by
      have hs := A.step_fromHeight_eq hμa hεa (by rw [← A.box_eq μ hμa]; exact hpred_box)
      rw [hs] at hst
      have h1 := congrArg Prod.fst hst
      change -d' + ε * A.pFwd μ ε (-d', -d' * u', m_L A G μ d' (ε / d' ^ 2) u') = -d_m at h1
      exact h1
    have hlo' : d₀ + ((m + 1 : ℕ) : ℝ) * ((15 / 16 : ℝ) * A.k_loc μ₀ * ε) ≤ d' := by
      push_cast; nlinarith only [hlo_m, hdx_eq, hstep_tight.1, hε.1]
    have hhi' : d' ≤ d₀ + ((m + 1 : ℕ) : ℝ) * ((17 / 16 : ℝ) * A.k_loc μ₀ * ε) := by
      push_cast; nlinarith only [hhi_m, hdx_eq, hstep_tight.2, hε.1]
    have hd'_lt32 : d' ≤ (3 / 2 : ℝ) * S.d_in := by
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (K.N2 ε : ℝ) + 2 := by exact_mod_cast hm
      have hmul := mul_le_mul_of_nonneg_right hm_le (by have := K.hk0; have := hε.1; positivity : 0 ≤ (17 / 16 : ℝ) * A.k_loc μ₀ * ε)
      linarith only [hhi', hd0_le16, hmul, hup]
    have hinv_eq : K.stepInvH μ ε (fromHeight (A.a μ) ε (-d_m, -d_m * u_m, m_L A G μ d_m (ε / d_m ^ 2) u_m)) =
        fromHeight (A.a μ) ε (-d', -d' * u', m_L A G μ d' (ε / d' ^ 2) u') := by
      have hback := K.stepInvH_stepFwd hμ hε hpred_box
        (by rw [toHeight_fromHeight (A.a μ) hε.1.ne']; exact hpred_win)
        (by dsimp only [CurveCtx.stepFwd]; rw [hst, toHeight_fromHeight (A.a μ) hε.1.ne']; exact hcur_win)
      dsimp only [CurveCtx.stepFwd] at hback
      rwa [hst] at hback
    refine ⟨d', u', ⟨lt_trans hd_m.1 hd'_in.1, hd'_lt32⟩, hu'_lt.le, hξ', hcut_m.trans hd'_in.1.le,
      hlo', hhi', ?_⟩
    rw [Function.iterate_succ_apply', heq_m, hinv_eq]

private lemma CurveCtx.outer_iter_R (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {r : ℝ} (hr : r ∈ Icc (-R₀) R₀) :
    let h := Real.sqrt ε
    let n₀ := S.C.N_step μ h
    let W_R := S.C.Ψ_R μ h (r, S.C.Z_star μ h r, S.C.M_star μ h r)
    let d₀ := h * W_R.1
    ∀ m ≤ K.N2 ε + 2,
      ∃ d_m u_m,
        d_m ∈ Ioc (0 : ℝ) ((3 / 2 : ℝ) * S.d_in) ∧
        |u_m - A.u0 μ| ≤ S.r_trap ∧
        ε / d_m ^ 2 ≤ S.ξ_trap ∧
        Real.sqrt ε * (S.C.T_cut + 1) ≤ d_m ∧
        d₀ + (m : ℝ) * ((15 / 16 : ℝ) * A.k_loc μ₀ * ε) ≤ d_m ∧
        d_m ≤ d₀ + (m : ℝ) * ((17 / 16 : ℝ) * A.k_loc μ₀ * ε) ∧
        (K.stepFwd μ ε)^[m] ((K.stepFwd μ ε)^[n₀] (S.C.curve μ h r)) =
          fromHeight (A.a μ) ε (d_m, d_m * u_m, m_R A G μ d_m (ε / d_m ^ 2) u_m) := by
  dsimp only
  have hμo := ball_subset_ball K.hδ_le hμ
  have hμc := ball_subset_ball (K.hδ_le.trans S.hδ_le) hμ
  have hεo : ε ∈ Ioo 0 S.ε_out := ⟨hε.1, hε.2.trans_le K.hε_le⟩
  have hh := K.hh_c hε
  have hh_le := K.hh_le hε
  have hhh := Real.sq_sqrt hε.1.le
  have hr' : r ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have hW_tr := S.hW_R_trap μ hμo ε hεo r hr
  have hend := S.C.end_R μ hμc (Real.sqrt ε) hh r hr' _ (S.C.ZM_mem μ hμc (Real.sqrt ε) hh r hr')
  have hbox_N := S.C.iter_R_box μ hμc (Real.sqrt ε) hh r hr' _
    (S.C.ZM_mem μ hμc (Real.sqrt ε) hh r hr') (S.C.N_step μ (Real.sqrt ε)) le_rfl
  have hFR0 := (S.C.F_zero μ hμc (Real.sqrt ε) hh r hr').2
  set W_R := S.C.Ψ_R μ (Real.sqrt ε) (r, S.C.Z_star μ (Real.sqrt ε) r, S.C.M_star μ (Real.sqrt ε) r)
  set d₀ := Real.sqrt ε * W_R.1
  set u₀ := W_R.2.1 / W_R.1
  have hd0_pos : 0 < d₀ := hW_tr.1.1
  have hd0_le16 : d₀ ≤ S.d_in / 16 := by
    have h1 : W_R.1 ≤ S.C.R_big := (le_abs_self _).trans (by dsimp only [W_R]; rw [S.C.Ψ_R_eq]; exact hbox_N.1)
    have h2 : d₀ ≤ Real.sqrt ε * S.C.R_big := mul_le_mul_of_nonneg_left h1 hh.1.le
    exact h2.trans ((mul_le_mul_of_nonneg_right hh_le S.C.hR_big.le).trans K.hsmall_Rbig)
  have hd0_cut : Real.sqrt ε * (S.C.T_cut + 1) ≤ d₀ := mul_le_mul_of_nonneg_left hend.1 hh.1.le
  have hξ0 : ε / d₀ ^ 2 ≤ S.ξ_trap := by
    have heq : ε / d₀ ^ 2 = 1 / W_R.1 ^ 2 := by
      have hne : W_R.1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
      dsimp [d₀]; rw [mul_pow, hhh]; field_simp [hε.1.ne', hne]
    rw [heq]; exact hW_tr.2.2
  have hW_m : W_R.2.2 = m_R A G μ d₀ (ε / d₀ ^ 2) u₀ := by
    rw [S.C.F_R_eq, S.C.mExact_R_eq] at hFR0
    dsimp only [m_R, yCoord] at hFR0 ⊢
    have hne : W_R.1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
    have heq : ε / d₀ ^ 2 / G.ξ_R = 1 / (G.ξ_R * W_R.1 ^ 2) := by
      dsimp [d₀]; rw [mul_pow, hhh]; field_simp [hε.1.ne', G.hξ_R.ne', hne]
    rw [heq, show (1 : ℝ) * Real.sqrt ε * W_R.1 = d₀ by dsimp [d₀]; ring] at *
    linarith only [hFR0]
  have hW_pt : (K.stepFwd μ ε)^[S.C.N_step μ (Real.sqrt ε)] (S.C.curve μ (Real.sqrt ε) r) =
      fromHeight (A.a μ) ε (d₀, d₀ * u₀, m_R A G μ d₀ (ε / d₀ ^ 2) u₀) := by
    rw [(K.central_iter_R hμ hε hr _ le_rfl).1,
        show (S.C.Φ_fwd μ (Real.sqrt ε))^[S.C.N_step μ (Real.sqrt ε)] = S.C.Ψ_R μ (Real.sqrt ε) from (S.C.Ψ_R_eq _ _).symm]
    show fromHeight (A.a μ) ε (scaleH (Real.sqrt ε) W_R) = _
    have hne : W_R.1 ≠ 0 := by linarith only [hend.1, S.C.hT_cut_pos]
    congr 1
    exact Prod.ext rfl (Prod.ext (by dsimp [d₀, u₀, scaleH]; field_simp [hne]) hW_m)
  have hup := (K.band_arith hμ hε).2.2.2.1
  have h32 : (3 / 2 : ℝ) * S.d_in = S.d_out / 2 + S.d_out / 4 := by rw [S.hd_in_eq]; ring
  intro m; induction m with
  | zero =>
    intro _
    exact ⟨d₀, u₀, ⟨hd0_pos, by linarith only [hd0_le16, K.hd_in]⟩, hW_tr.2.1, hξ0, hd0_cut,
      by simp, by simp, by simpa only [Function.iterate_zero_apply] using hW_pt⟩
  | succ m ih =>
    intro hm
    obtain ⟨d_m, u_m, hd_m, hu_m, hξ_m, hcut_m, hlo_m, hhi_m, heq_m⟩ := ih (by omega)
    have hst := S.hR_trap_step μ hμo ε hεo d_m ⟨hd_m.1, by linarith only [hd_m.2, h32]⟩ u_m hu_m hξ_m
    obtain ⟨hd'_in, hu'_lt, _, _, _, hst_eq⟩ := hst
    set w' := A.Fh μ ε (d_m, d_m * u_m, m_R A G μ d_m (ε / d_m ^ 2) u_m)
    set d' := w'.1
    set u' := w'.2.1 / w'.1
    have hξ' : ε / d' ^ 2 ≤ S.ξ_trap :=
      (div_le_div_of_nonneg_left hε.1.le (sq_pos_of_pos hd_m.1) (pow_le_pow_left₀ hd_m.1.le hd'_in.1.le 2)).trans hξ_m
    have hcur_win := (S.hR_exact_box μ hμo ε hεo d_m ⟨hd_m.1, by linarith only [hd_m.2, S.hd_in_eq, S.hd_out]⟩ u_m hu_m hξ_m).1
    have hstep_tight := S.hpFwd_tight_bd μ hμo ε hεo _ hcur_win
    have hdx_eq : d' = d_m + ε * A.pFwd μ ε (d_m, d_m * u_m, m_R A G μ d_m (ε / d_m ^ 2) u_m) := rfl
    have hlo' : d₀ + ((m + 1 : ℕ) : ℝ) * ((15 / 16 : ℝ) * A.k_loc μ₀ * ε) ≤ d' := by
      push_cast; nlinarith only [hlo_m, hdx_eq, hstep_tight.1, hε.1]
    have hhi' : d' ≤ d₀ + ((m + 1 : ℕ) : ℝ) * ((17 / 16 : ℝ) * A.k_loc μ₀ * ε) := by
      push_cast; nlinarith only [hhi_m, hdx_eq, hstep_tight.2, hε.1]
    have hd'_lt32 : d' ≤ (3 / 2 : ℝ) * S.d_in := by
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (K.N2 ε : ℝ) + 2 := by exact_mod_cast hm
      have hmul := mul_le_mul_of_nonneg_right hm_le (by have := K.hk0; have := hε.1; positivity : 0 ≤ (17 / 16 : ℝ) * A.k_loc μ₀ * ε)
      linarith only [hhi', hd0_le16, hmul, hup]
    refine ⟨d', u', ⟨lt_trans hd_m.1 hd'_in.1, hd'_lt32⟩, hu'_lt.le, hξ', hcut_m.trans hd'_in.1.le,
      hlo', hhi', ?_⟩
    rw [Function.iterate_succ_apply', heq_m, CurveCtx.stepFwd, hst_eq]

private lemma CurveCtx.γ_ext_in_box_win (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {s : ℝ}
    (hs : s ∈ Icc (-(K.m_out μ ε : ℝ) - 1) ((K.m_out μ ε : ℝ) + 1)) :
    K.γ_ext μ ε s ∈ (A.a μ).s.box ∧
    toHeight (A.a μ) ε (K.γ_ext μ ε s) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win ∧
    K.γ_ext μ ε s ∈ (S.L μ ε).window ∧
    K.γ_ext μ ε s ∈ (S.R μ ε).window := by
  let k : ℤ := ⌊s⌋
  let τ : ℝ := s - (k : ℝ)
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le s), by linarith only [Int.lt_floor_add_one s]⟩
  have hφ_r := (K.φ_props hμ hε).2.2.2.2.2.1 τ hτ
  have hr : K.φ μ ε τ ∈ Icc (-R₀) R₀ := ⟨by linarith only [hφ_r.1, S.hR₀], hφ_r.2.trans (min_le_right _ _)⟩
  have hk_lo : -(K.m_out μ ε : ℤ) - 1 ≤ k := by
    have : ((-(K.m_out μ ε : ℤ) - 1 : ℤ) : ℝ) ≤ s := by push_cast; exact hs.1
    exact Int.le_floor.mpr this
  have hk_hi : k ≤ (K.m_out μ ε : ℤ) + 1 := by
    have h1 : (k : ℝ) ≤ s := Int.floor_le s
    have h2 : (k : ℝ) ≤ (((K.m_out μ ε : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith only [h1, hs.2]
    exact_mod_cast h2
  set n₀ := S.C.N_step μ (Real.sqrt ε)
  have hμo := ball_subset_ball K.hδ_le hμ
  have hεo : ε ∈ Ioo 0 S.ε_out := ⟨hε.1, hε.2.trans_le K.hε_le⟩
  by_cases hkn : 0 ≤ k
  · have hge : K.γ_ext μ ε s = (K.stepFwd μ ε)^[k.toNat] (K.γ0 μ ε τ) := by
      dsimp only [CurveCtx.γ_ext]; simp [hkn, k, τ]
    rw [hge]
    by_cases hle : k.toNat ≤ n₀
    · have hc := K.central_iter_R hμ hε hr k.toNat hle
      have hbox := (S.hsheet_L μ hμo ε hεo).2.1 hc.2.2.1
      have hge' : (K.stepFwd μ ε)^[k.toNat] (K.γ0 μ ε τ) =
          fromHeight (A.a μ) ε (scaleH (Real.sqrt ε)
            ((S.C.Φ_fwd μ (Real.sqrt ε))^[k.toNat]
              (K.φ μ ε τ, S.C.Z_star μ (Real.sqrt ε) (K.φ μ ε τ), S.C.M_star μ (Real.sqrt ε) (K.φ μ ε τ)))) := hc.1
      rw [hge']
      refine ⟨hbox, ?_, hc.2.2.1, hc.2.2.2⟩
      rw [toHeight_fromHeight (A.a μ) hε.1.ne']
      exact hc.2.1
    · have hm_le : k.toNat - n₀ ≤ K.N2 ε + 2 := by
        dsimp only [CurveCtx.m_out] at hk_hi; omega
      have hadd : k.toNat = (k.toNat - n₀) + n₀ := by omega
      have hiter : (K.stepFwd μ ε)^[k.toNat] (K.γ0 μ ε τ) =
          (K.stepFwd μ ε)^[k.toNat - n₀] ((K.stepFwd μ ε)^[n₀] (S.C.curve μ (Real.sqrt ε) (K.φ μ ε τ))) := by
        calc (K.stepFwd μ ε)^[k.toNat] (K.γ0 μ ε τ)
            = (K.stepFwd μ ε)^[(k.toNat - n₀) + n₀] (K.γ0 μ ε τ) := by rw [← hadd]
          _ = (K.stepFwd μ ε)^[k.toNat - n₀] ((K.stepFwd μ ε)^[n₀] (K.γ0 μ ε τ)) := Function.iterate_add_apply _ _ _ _
          _ = _ := rfl
      rw [hiter]
      obtain ⟨d_m, u_m, hd_m, hu_m, hξ_m, hcut_m, _, _, heq_m⟩ := K.outer_iter_R hμ hε hr (k.toNat - n₀) hm_le
      have hlt_out : d_m < S.d_out := by linarith only [hd_m.2, S.hd_in_eq, S.hd_out]
      have hw := K.outer_win_of_R hμ hε hd_m.1 hlt_out hcut_m hu_m hξ_m
      have hb := (S.hR_exact_box μ (ball_subset_ball K.hδ_le hμ) ε ⟨hε.1, hε.2.trans_le K.hε_le⟩ d_m ⟨hd_m.1, hlt_out.le⟩ u_m hu_m hξ_m).1
      rw [heq_m, toHeight_fromHeight (A.a μ) hε.1.ne']
      exact ⟨hw.1, hb, hw.2.1, hw.2.2⟩
  · push Not at hkn
    have hge : K.γ_ext μ ε s = (K.stepInvH μ ε)^[(-k).toNat] (K.γ0 μ ε τ) := by
      dsimp only [CurveCtx.γ_ext]; simp [show ¬(0 ≤ k) by omega, k, τ]
    rw [hge]
    by_cases hle : (-k).toNat ≤ n₀
    · have hc := K.central_iter_L hμ hε hr (-k).toNat hle
      have hbox := (S.hsheet_L μ hμo ε hεo).2.1 hc.2.2.1
      have hge' : (K.stepInvH μ ε)^[(-k).toNat] (K.γ0 μ ε τ) =
          fromHeight (A.a μ) ε (scaleH (Real.sqrt ε)
            ((S.C.Φ_inv μ (Real.sqrt ε))^[(-k).toNat]
              (K.φ μ ε τ, S.C.Z_star μ (Real.sqrt ε) (K.φ μ ε τ), S.C.M_star μ (Real.sqrt ε) (K.φ μ ε τ)))) := hc.1
      rw [hge']
      refine ⟨hbox, ?_, hc.2.2.1, hc.2.2.2⟩
      rw [toHeight_fromHeight (A.a μ) hε.1.ne']
      exact hc.2.1
    · have hm_le : (-k).toNat - n₀ ≤ K.N2 ε + 2 := by
        dsimp only [CurveCtx.m_out] at hk_lo; omega
      have hadd : (-k).toNat = ((-k).toNat - n₀) + n₀ := by omega
      have hiter : (K.stepInvH μ ε)^[(-k).toNat] (K.γ0 μ ε τ) =
          (K.stepInvH μ ε)^[(-k).toNat - n₀] ((K.stepInvH μ ε)^[n₀] (S.C.curve μ (Real.sqrt ε) (K.φ μ ε τ))) := by
        calc (K.stepInvH μ ε)^[(-k).toNat] (K.γ0 μ ε τ)
            = (K.stepInvH μ ε)^[((-k).toNat - n₀) + n₀] (K.γ0 μ ε τ) := by rw [← hadd]
          _ = (K.stepInvH μ ε)^[(-k).toNat - n₀] ((K.stepInvH μ ε)^[n₀] (K.γ0 μ ε τ)) := Function.iterate_add_apply _ _ _ _
          _ = _ := rfl
      rw [hiter]
      obtain ⟨d_m, u_m, hd_m, hu_m, hξ_m, hcut_m, _, _, heq_m⟩ := K.outer_iter_L hμ hε hr ((-k).toNat - n₀) hm_le
      have hlt_out : d_m < S.d_out := by linarith only [hd_m.2, S.hd_in_eq, S.hd_out]
      have hw := K.outer_win_of_L hμ hε hd_m.1 hlt_out hcut_m hu_m hξ_m
      have hb := (S.hL_exact_box μ (ball_subset_ball K.hδ_le hμ) ε ⟨hε.1, hε.2.trans_le K.hε_le⟩ d_m ⟨hd_m.1, hlt_out.le⟩ u_m hu_m hξ_m).1
      rw [heq_m, toHeight_fromHeight (A.a μ) hε.1.ne']
      exact ⟨hw.1, hb, hw.2.1, hw.2.2⟩

private lemma CurveCtx.γ_ext_step (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {s : ℝ}
    (hs : s ∈ Icc (-(K.m_out μ ε : ℝ) - 1) (K.m_out μ ε : ℝ)) :
    K.stepFwd μ ε (K.γ_ext μ ε s) = K.γ_ext μ ε (s + 1) := by
  let k : ℤ := ⌊s⌋
  let τ : ℝ := s - (k : ℝ)
  have hfl : ⌊s + 1⌋ = k + 1 := Int.floor_add_one s
  have hτ_eq : (s + 1) - ((k + 1 : ℤ) : ℝ) = τ := by push_cast; ring
  by_cases hkn : 0 ≤ k
  · have hkn1 : 0 ≤ k + 1 := by omega
    have hto : (k + 1).toNat = k.toNat + 1 := by omega
    dsimp only [CurveCtx.γ_ext]
    rw [show ⌊s + 1⌋ = ⌊s⌋ + 1 from hfl]
    have hkn' : 0 ≤ ⌊s⌋ := hkn
    have hkn1' : 0 ≤ ⌊s⌋ + 1 := hkn1
    have hto' : (⌊s⌋ + 1).toNat = ⌊s⌋.toNat + 1 := hto
    simp only [hkn', hkn1', ↓reduceIte, hto', Function.iterate_succ_apply']
    congr 2; push_cast; ring
  · push Not at hkn
    have h1 : K.γ_ext μ ε (s + 1) ∈ (A.a μ).s.box ∧
        toHeight (A.a μ) ε (K.γ_ext μ ε (s + 1)) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win :=
      ⟨(K.γ_ext_in_box_win hμ hε ⟨by linarith only [hs.1], by linarith only [hs.2]⟩).1,
       (K.γ_ext_in_box_win hμ hε ⟨by linarith only [hs.1], by linarith only [hs.2]⟩).2.1⟩
    have hγ_s : K.γ_ext μ ε s = K.stepInvH μ ε (K.γ_ext μ ε (s + 1)) := by
      by_cases hlast : k = -1
      · have h0 : k + 1 = 0 := by omega
        dsimp only [CurveCtx.γ_ext]
        rw [show ⌊s + 1⌋ = k + 1 from hfl, h0, show ⌊s⌋ = -1 from hlast]
        simp only [le_refl, show ¬(0 ≤ (-1 : ℤ)) by omega, ↓reduceIte, Int.toNat_zero,
          Function.iterate_zero_apply, show (-(-1 : ℤ)).toNat = 1 by decide, Function.iterate_one]
        congr 2; push_cast; ring
      · have hneg1 : k + 1 < 0 := by omega
        have hto : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
        dsimp only [CurveCtx.γ_ext]
        rw [show ⌊s + 1⌋ = ⌊s⌋ + 1 from hfl]
        have hn1 : ¬(0 ≤ ⌊s⌋) := by change ¬(0 ≤ k); omega
        have hn2 : ¬(0 ≤ ⌊s⌋ + 1) := by change ¬(0 ≤ k + 1); omega
        have hto' : (-⌊s⌋).toNat = (-(⌊s⌋ + 1)).toNat + 1 := hto
        simp only [hn1, hn2, ↓reduceIte, hto', Function.iterate_succ_apply']
        congr 2; push_cast; ring
    rw [hγ_s]
    exact (K.stepFwd_stepInvH hμ hε h1.2).2

private lemma CurveCtx.γ_ext_L (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {s : ℝ}
    (hs : s ∈ Icc (-(K.m_out μ ε : ℝ)) (-(K.n_in μ ε : ℝ))) :
    base (K.γ_ext μ ε s) ∈ (S.p μ).left ∧ K.γ_ext μ ε s = graph (S.L μ ε) (base (K.γ_ext μ ε s)) := by
  let k : ℤ := ⌊s⌋
  let τ : ℝ := s - (k : ℝ)
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le s), by linarith only [Int.lt_floor_add_one s]⟩
  have hφ_r := (K.φ_props hμ hε).2.2.2.2.2.1 τ hτ
  have hr : K.φ μ ε τ ∈ Icc (-R₀) R₀ := ⟨by linarith only [hφ_r.1, S.hR₀], hφ_r.2.trans (min_le_right _ _)⟩
  have hba := K.band_arith hμ hε
  have hk_lo : -(K.m_out μ ε : ℤ) ≤ k := Int.le_floor.mpr (by push_cast; exact hs.1)
  have hk_hi : k ≤ -(K.n_in μ ε : ℤ) := by
    have h1 : (k : ℝ) ≤ s := Int.floor_le s
    exact_mod_cast (by push_cast; linarith only [h1, hs.2] : (k : ℝ) ≤ ((-(K.n_in μ ε : ℤ) : ℤ) : ℝ))
  have hkn : ¬(0 ≤ k) := by omega
  set n₀ := S.C.N_step μ (Real.sqrt ε)
  set m := (-k).toNat - n₀
  have hm_lo : K.N1 ε ≤ m := by dsimp only [CurveCtx.n_in, m] at *; omega
  have hm_hi : m ≤ K.N2 ε := by dsimp only [CurveCtx.m_out, m] at *; omega
  have hge : K.γ_ext μ ε s =
      (K.stepInvH μ ε)^[m] ((K.stepInvH μ ε)^[n₀] (S.C.curve μ (Real.sqrt ε) (K.φ μ ε τ))) := by
    dsimp only [CurveCtx.γ_ext]; simp only [k, hkn, ↓reduceIte, τ]
    rw [← Function.iterate_add_apply, show m + n₀ = (-k).toNat by dsimp only [CurveCtx.n_in, m] at *; omega]; rfl
  obtain ⟨d_m, u_m, hd_m, hu_m, _, _, hlo_m, hhi_m, heq_m⟩ := K.outer_iter_L hμ hε hr m (by omega)
  have hW_tr := S.hW_L_trap μ (ball_subset_ball K.hδ_le hμ) ε ⟨hε.1, hε.2.trans_le K.hε_le⟩ _ hr
  have hd_gt : S.d_in < d_m := by
    have hm_r : (K.N1 ε : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    have hmul := mul_le_mul_of_nonneg_right hm_r (by have := K.hk0; have := hε.1; positivity : 0 ≤ (15 / 16 : ℝ) * A.k_loc μ₀ * ε)
    linarith only [hlo_m, hmul, hba.2.2.2.2, hW_tr.1.1, K.hd_in]
  have hd_lt : d_m < S.d_out := by linarith only [hd_m.2, S.hd_in_eq, S.hd_out]
  have hu_lt : |u_m - A.u0 μ| < S.r_trap := by
    have hstep_pos : m ≠ 0 := by
      have : 2 ≤ K.N1 ε := by
        have h1 := hba.2.2.2.2
        have h2 := (mul_le_mul_of_nonneg_left hε.2.le K.hk0.le).trans K.hsmall_step
        have : (2 : ℝ) ≤ (K.N1 ε : ℝ) := by nlinarith only [h1, h2, K.hd_in]
        exact_mod_cast this
      omega
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hstep_pos
    obtain ⟨d_p, u_p, hd_p, hu_p, hξ_p, _, _, _, heq_p⟩ := K.outer_iter_L hμ hε hr m' (by omega)
    have h32 : (3 / 2 : ℝ) * S.d_in = S.d_out / 2 + S.d_out / 4 := by rw [S.hd_in_eq]; ring
    obtain ⟨d', u', hd'_in, hu'_lt, _, _, hst⟩ :=
      S.hL_trap_pred μ (ball_subset_ball K.hδ_le hμ) ε ⟨hε.1, hε.2.trans_le K.hε_le⟩ d_p
        ⟨hd_p.1, by linarith only [hd_p.2, h32]⟩ u_p hu_p hξ_p
    have hcur_win := (S.hL_exact_box μ (ball_subset_ball K.hδ_le hμ) ε ⟨hε.1, hε.2.trans_le K.hε_le⟩ d_p
      ⟨hd_p.1, by linarith only [hd_p.2, S.hd_in_eq, S.hd_out]⟩ u_p hu_p hξ_p).1
    have hpred_box := (S.hL_exact_box μ (ball_subset_ball K.hδ_le hμ) ε ⟨hε.1, hε.2.trans_le K.hε_le⟩ d'
      ⟨lt_trans hd_p.1 hd'_in.1, hd'_in.2⟩ u' hu'_lt.le
      ((div_le_div_of_nonneg_left hε.1.le (sq_pos_of_pos hd_p.1) (pow_le_pow_left₀ hd_p.1.le hd'_in.1.le 2)).trans hξ_p)).2.1
    have hpred_win := (S.hL_exact_box μ (ball_subset_ball K.hδ_le hμ) ε ⟨hε.1, hε.2.trans_le K.hε_le⟩ d'
      ⟨lt_trans hd_p.1 hd'_in.1, hd'_in.2⟩ u' hu'_lt.le
      ((div_le_div_of_nonneg_left hε.1.le (sq_pos_of_pos hd_p.1) (pow_le_pow_left₀ hd_p.1.le hd'_in.1.le 2)).trans hξ_p)).1
    have hinv_eq : K.stepInvH μ ε (fromHeight (A.a μ) ε (-d_p, -d_p * u_p, m_L A G μ d_p (ε / d_p ^ 2) u_p)) =
        fromHeight (A.a μ) ε (-d', -d' * u', m_L A G μ d' (ε / d' ^ 2) u') := by
      have hback := K.stepInvH_stepFwd hμ hε hpred_box
        (by rw [toHeight_fromHeight (A.a μ) hε.1.ne']; exact hpred_win)
        (by dsimp only [CurveCtx.stepFwd]; rw [hst, toHeight_fromHeight (A.a μ) hε.1.ne']; exact hcur_win)
      dsimp only [CurveCtx.stepFwd] at hback; rwa [hst] at hback
    have heq2 : fromHeight (A.a μ) ε (-d_m, -d_m * u_m, m_L A G μ d_m (ε / d_m ^ 2) u_m) =
        fromHeight (A.a μ) ε (-d', -d' * u', m_L A G μ d' (ε / d' ^ 2) u') := by
      rw [← heq_m, hm', Function.iterate_succ_apply', heq_p, hinv_eq]
    have hd_eq : d_m = d' := by have := congrArg Prod.fst heq2; simp [fromHeight] at this; linarith only [this]
    have hu_eq : u_m = u' := by
      have h1 := congrArg (fun t : Three => t.2.2) heq2; simp [fromHeight] at h1
      rw [hd_eq] at h1
      have hne' : -d' ≠ 0 := by linarith only [hd_p.1, hd'_in.1]
      exact mul_left_cancel₀ hne' (by linarith only [h1])
    rwa [hu_eq]
  rw [hge, heq_m]
  have hne : -d_m ≠ 0 := by linarith only [hd_m.1]
  refine ⟨?_, ?_⟩
  · rw [S.hp_left_eq μ (ball_subset_ball K.hδ_le hμ)]
    simp only [Set.mem_setOf_eq, base, fromHeight]
    refine ⟨⟨by linarith only [hd_lt], by linarith only [hd_gt]⟩, ?_⟩
    rw [mul_div_cancel_left₀ u_m hne]; exact hu_lt
  · rw [graph, S.hL_height μ (ball_subset_ball K.hδ_le hμ) ε ⟨hε.1, hε.2.trans_le K.hε_le⟩]
    simp only [base, fromHeight, neg_neg, neg_sq, mul_div_cancel_left₀ u_m hne]

private lemma CurveCtx.γ_ext_R (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {s : ℝ}
    (hs : s ∈ Icc (K.n_in μ ε : ℝ) (K.m_out μ ε : ℝ)) :
    base (K.γ_ext μ ε s) ∈ (S.p μ).right ∧ K.γ_ext μ ε s = graph (S.R μ ε) (base (K.γ_ext μ ε s)) := by
  let k : ℤ := ⌊s⌋
  let τ : ℝ := s - (k : ℝ)
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le s), by linarith only [Int.lt_floor_add_one s]⟩
  have hφ_r := (K.φ_props hμ hε).2.2.2.2.2.1 τ hτ
  have hr : K.φ μ ε τ ∈ Icc (-R₀) R₀ := ⟨by linarith only [hφ_r.1, S.hR₀], hφ_r.2.trans (min_le_right _ _)⟩
  have hba := K.band_arith hμ hε
  have hk_lo : (K.n_in μ ε : ℤ) ≤ k := Int.le_floor.mpr (by push_cast; exact hs.1)
  have hk_hi : k ≤ (K.m_out μ ε : ℤ) := by
    have h1 : (k : ℝ) ≤ s := Int.floor_le s
    exact_mod_cast (by linarith only [h1, hs.2] : (k : ℝ) ≤ (K.m_out μ ε : ℝ))
  have hkn : 0 ≤ k := by omega
  set n₀ := S.C.N_step μ (Real.sqrt ε)
  set m := k.toNat - n₀
  have hm_lo : K.N1 ε ≤ m := by dsimp only [CurveCtx.n_in, m] at *; omega
  have hm_hi : m ≤ K.N2 ε := by dsimp only [CurveCtx.m_out, m] at *; omega
  have hge : K.γ_ext μ ε s =
      (K.stepFwd μ ε)^[m] ((K.stepFwd μ ε)^[n₀] (S.C.curve μ (Real.sqrt ε) (K.φ μ ε τ))) := by
    dsimp only [CurveCtx.γ_ext]; simp only [k, hkn, ↓reduceIte, τ]
    rw [← Function.iterate_add_apply, show m + n₀ = k.toNat by dsimp only [CurveCtx.n_in, m] at *; omega]; rfl
  obtain ⟨d_m, u_m, hd_m, _, _, _, hlo_m, _, heq_m⟩ := K.outer_iter_R hμ hε hr m (by omega)
  have hW_tr := S.hW_R_trap μ (ball_subset_ball K.hδ_le hμ) ε ⟨hε.1, hε.2.trans_le K.hε_le⟩ _ hr
  have hd_gt : S.d_in < d_m := by
    have hm_r : (K.N1 ε : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
    have hmul := mul_le_mul_of_nonneg_right hm_r (by have := K.hk0; have := hε.1; positivity : 0 ≤ (15 / 16 : ℝ) * A.k_loc μ₀ * ε)
    linarith only [hlo_m, hmul, hba.2.2.2.2, hW_tr.1.1, K.hd_in]
  have hd_lt : d_m < S.d_out := by linarith only [hd_m.2, S.hd_in_eq, S.hd_out]
  have hu_lt : |u_m - A.u0 μ| < S.r_trap := by
    have hstep_pos : m ≠ 0 := by
      have : 2 ≤ K.N1 ε := by
        have h1 := hba.2.2.2.2
        have h2 := (mul_le_mul_of_nonneg_left hε.2.le K.hk0.le).trans K.hsmall_step
        have : (2 : ℝ) ≤ (K.N1 ε : ℝ) := by nlinarith only [h1, h2, K.hd_in]
        exact_mod_cast this
      omega
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hstep_pos
    obtain ⟨d_p, u_p, hd_p, hu_p, hξ_p, _, _, _, heq_p⟩ := K.outer_iter_R hμ hε hr m' (by omega)
    have h32 : (3 / 2 : ℝ) * S.d_in = S.d_out / 2 + S.d_out / 4 := by rw [S.hd_in_eq]; ring
    obtain ⟨hd'_in, hu'_lt, _, _, _, hst_eq⟩ :=
      S.hR_trap_step μ (ball_subset_ball K.hδ_le hμ) ε ⟨hε.1, hε.2.trans_le K.hε_le⟩ d_p
        ⟨hd_p.1, by linarith only [hd_p.2, h32]⟩ u_p hu_p hξ_p
    have heq2 : fromHeight (A.a μ) ε (d_m, d_m * u_m, m_R A G μ d_m (ε / d_m ^ 2) u_m) =
        fromHeight (A.a μ) ε ((A.Fh μ ε (d_p, d_p * u_p, m_R A G μ d_p (ε / d_p ^ 2) u_p)).1,
          (A.Fh μ ε (d_p, d_p * u_p, m_R A G μ d_p (ε / d_p ^ 2) u_p)).1 *
            ((A.Fh μ ε (d_p, d_p * u_p, m_R A G μ d_p (ε / d_p ^ 2) u_p)).2.1 /
              (A.Fh μ ε (d_p, d_p * u_p, m_R A G μ d_p (ε / d_p ^ 2) u_p)).1),
          m_R A G μ (A.Fh μ ε (d_p, d_p * u_p, m_R A G μ d_p (ε / d_p ^ 2) u_p)).1
            (ε / (A.Fh μ ε (d_p, d_p * u_p, m_R A G μ d_p (ε / d_p ^ 2) u_p)).1 ^ 2)
            ((A.Fh μ ε (d_p, d_p * u_p, m_R A G μ d_p (ε / d_p ^ 2) u_p)).2.1 /
              (A.Fh μ ε (d_p, d_p * u_p, m_R A G μ d_p (ε / d_p ^ 2) u_p)).1)) := by
      rw [← heq_m, hm', Function.iterate_succ_apply', heq_p, CurveCtx.stepFwd, hst_eq]
    have hd_eq : d_m = (A.Fh μ ε (d_p, d_p * u_p, m_R A G μ d_p (ε / d_p ^ 2) u_p)).1 := by
      have := congrArg Prod.fst heq2; simpa [fromHeight] using this
    have hu_eq : u_m = (A.Fh μ ε (d_p, d_p * u_p, m_R A G μ d_p (ε / d_p ^ 2) u_p)).2.1 /
        (A.Fh μ ε (d_p, d_p * u_p, m_R A G μ d_p (ε / d_p ^ 2) u_p)).1 := by
      have h1 := congrArg (fun t : Three => t.2.2) heq2; simp [fromHeight] at h1
      rw [hd_eq] at h1; field_simp [(lt_trans hd_p.1 hd'_in.1).ne'] at h1 ⊢; linarith only [h1]
    rwa [hu_eq]
  rw [hge, heq_m]
  have hne : d_m ≠ 0 := hd_m.1.ne'
  refine ⟨?_, ?_⟩
  · rw [S.hp_right_eq μ (ball_subset_ball K.hδ_le hμ)]
    simp only [Set.mem_setOf_eq, base, fromHeight]
    refine ⟨⟨hd_gt, hd_lt⟩, ?_⟩
    rw [mul_div_cancel_left₀ u_m hne]; exact hu_lt
  · rw [graph, S.hR_height μ (ball_subset_ball K.hδ_le hμ) ε ⟨hε.1, hε.2.trans_le K.hε_le⟩]
    simp only [base, fromHeight, mul_div_cancel_left₀ u_m hne]

private lemma CurveCtx.γ_ext_inter (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {s : ℝ}
    (hs : s ∈ Icc (-(K.m_out μ ε : ℝ)) (K.m_out μ ε : ℝ)) :
    K.γ_ext μ ε s ∈ incoming (A.a μ).s ε (S.p μ) (S.L μ ε) ∩
      outgoing (A.a μ).s ε (S.p μ) (S.R μ ε) := by
  have hba := K.band_arith hμ hε
  constructor
  · by_cases hL : s ≤ -(K.n_in μ ε : ℝ)
    · have h := K.γ_ext_L hμ hε ⟨hs.1, hL⟩
      exact ⟨base (K.γ_ext μ ε s), h.1, 0, fun _ => K.γ_ext μ ε s, h.2, rfl,
        fun _ _ => (K.γ_ext_in_box_win hμ hε ⟨by linarith only [hs.1], by linarith only [hs.2]⟩).2.2.1,
        fun j hj => by omega⟩
    · push Not at hL
      let k := Nat.ceil (s + (K.n_in μ ε : ℝ))
      have hk_lo : s + (K.n_in μ ε : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
      have hk_hi : (k : ℝ) < s + (K.n_in μ ε : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith only [hL])
      have hmn : (K.n_in μ ε : ℝ) + 3 ≤ (K.m_out μ ε : ℝ) := by exact_mod_cast hba.2.1
      have hs0 : s - (k : ℝ) ∈ Icc (-(K.m_out μ ε : ℝ)) (-(K.n_in μ ε : ℝ)) :=
        ⟨by linarith only [hk_hi, hmn], by linarith only [hk_lo]⟩
      have hL0 := K.γ_ext_L hμ hε hs0
      refine ⟨base (K.γ_ext μ ε (s - (k : ℝ))), hL0.1, k,
        fun j => K.γ_ext μ ε (s - (k : ℝ) + (j : ℝ)),
        by simp only [Nat.cast_zero, add_zero]; exact hL0.2,
        by congr 1; ring, ?_, ?_⟩
      · intro j hj
        have hjr : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        exact (K.γ_ext_in_box_win hμ hε ⟨by linarith only [hs0.1, hj0], by linarith only [hjr, hs.2]⟩).2.2.1
      · intro j hj
        have hjr : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have hst := K.γ_ext_step hμ hε (s := s - (k : ℝ) + (j : ℝ))
          ⟨by linarith only [hs0.1, hj0], by linarith only [hjr, hs.2]⟩
        dsimp only
        rw [show s - (k : ℝ) + ((j + 1 : ℕ) : ℝ) = s - (k : ℝ) + (j : ℝ) + 1 by push_cast; ring]
        exact hst
  · by_cases hR : (K.n_in μ ε : ℝ) ≤ s
    · have h := K.γ_ext_R hμ hε ⟨hR, hs.2⟩
      exact ⟨base (K.γ_ext μ ε s), h.1, 0, fun _ => K.γ_ext μ ε s, rfl, h.2,
        fun _ _ => (K.γ_ext_in_box_win hμ hε ⟨by linarith only [hs.1], by linarith only [hs.2]⟩).2.2.2,
        fun j hj => by omega⟩
    · push Not at hR
      let k := Nat.ceil ((K.n_in μ ε : ℝ) - s)
      have hk_lo : (K.n_in μ ε : ℝ) - s ≤ (k : ℝ) := Nat.le_ceil _
      have hk_hi : (k : ℝ) < (K.n_in μ ε : ℝ) - s + 1 := Nat.ceil_lt_add_one (by linarith only [hR])
      have hmn : (K.n_in μ ε : ℝ) + 3 ≤ (K.m_out μ ε : ℝ) := by exact_mod_cast hba.2.1
      have hs0 : s + (k : ℝ) ∈ Icc (K.n_in μ ε : ℝ) (K.m_out μ ε : ℝ) :=
        ⟨by linarith only [hk_lo], by linarith only [hk_hi, hmn]⟩
      have hR0 := K.γ_ext_R hμ hε hs0
      refine ⟨base (K.γ_ext μ ε (s + (k : ℝ))), hR0.1, k,
        fun j => K.γ_ext μ ε (s + (j : ℝ)),
        by simp only [Nat.cast_zero, add_zero], hR0.2, ?_, ?_⟩
      · intro j hj
        have hjr : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        exact (K.γ_ext_in_box_win hμ hε ⟨by linarith only [hs.1, hj0], by linarith only [hjr, hs0.2]⟩).2.2.2
      · intro j hj
        have hjr : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have hst := K.γ_ext_step hμ hε (s := s + (j : ℝ))
          ⟨by linarith only [hs.1, hj0], by linarith only [hjr, hs0.2]⟩
        dsimp only
        rw [show s + ((j + 1 : ℕ) : ℝ) = s + (j : ℝ) + 1 by push_cast; ring]
        exact hst

private lemma CurveCtx.stepFwd_cd (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {q : Three} (hq : q ∈ (A.a μ).s.box) :
    ContDiffAt ℝ 1 (K.stepFwd μ ε) q := by
  have hμa := ball_subset_ball (K.hδ_le.trans S.hδ_a) hμ
  have hεa : ε ∈ Ioo 0 A.ε_a := ⟨hε.1, lt_of_lt_of_le (hε.2.trans_le K.hε_le) S.hε_le_a⟩
  have hopen : IsOpen (ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball (0 : Three) A.r_box)) :=
    isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
  have hmem : (μ, ε, q) ∈ ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball (0 : Three) A.r_box) :=
    ⟨hμa, ⟨by linarith only [hεa.1, A.hε_a], hεa.2⟩, by rwa [← A.box_eq μ hμa]⟩
  have hc1 := ((A.step_cd.contDiffAt (hopen.mem_nhds hmem)).of_le (by decide : ((1 : ℕ) : WithTop ℕ∞) ≤ ((6 : ℕ) : WithTop ℕ∞)))
  have harg : ContDiffAt ℝ 1 (fun x : Three => (μ, ε, x)) q :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  exact hc1.comp (f := fun x : Three => (μ, ε, x)) q harg

private lemma CurveCtx.stepInvH_cd (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {q : Three}
    (hq : toHeight (A.a μ) ε q ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win) :
    ContDiffAt ℝ 1 (K.stepInvH μ ε) q := by
  have hμI := ball_subset_ball (K.hδ_le.trans S.hδ_I) hμ
  have hμa := ball_subset_ball (K.hδ_le.trans S.hδ_a) hμ
  have hεI : ε ∈ Ioo (-I.ε_inv) I.ε_inv :=
    ⟨by linarith only [hε.1, I.hε_inv], lt_of_lt_of_le (hε.2.trans_le K.hε_le) S.hε_le_I⟩
  have hto_cd : ContDiffAt ℝ 1 (toHeight (A.a μ) ε) q := by
    have h1 : ContDiffAt ℝ 1 (fun p : Three => (p.1, p.2.2, (p.2.1 + p.1 ^ 2 / 2) / ε + offset (A.a μ))) q := by fun_prop
    exact h1
  have hfrom_cd : ContDiffAt ℝ 1 (fromHeight (A.a μ) ε) (I.Gh μ ε (toHeight (A.a μ) ε q)) := by
    unfold fromHeight; fun_prop
  have hopen : IsOpen (ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h)) :=
    isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
  have hmem : (μ, ε, toHeight (A.a μ) ε q) ∈
      ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h) :=
    ⟨hμI, hεI, ball_subset_ball S.hr_win_I hq⟩
  have hG1 := ((I.Gh_cd.contDiffAt (hopen.mem_nhds hmem)).of_le (by decide : ((1 : ℕ) : WithTop ℕ∞) ≤ ((6 : ℕ) : WithTop ℕ∞)))
  have harg : ContDiffAt ℝ 1 (fun x : Three => (μ, ε, x)) (toHeight (A.a μ) ε q) :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have hG_cd : ContDiffAt ℝ 1 (I.Gh μ ε) (toHeight (A.a μ) ε q) :=
    hG1.comp (f := fun x : Three => (μ, ε, x)) (toHeight (A.a μ) ε q) harg
  exact hfrom_cd.comp q (hG_cd.comp q hto_cd)

private lemma CurveCtx.γ0_cd (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ 1 (K.γ0 μ ε) s ∧ deriv (K.γ0 μ ε) s ≠ 0 := by
  have hμo := ball_subset_ball K.hδ_le hμ
  have hεo : ε ∈ Ioo 0 S.ε_out := ⟨hε.1, hε.2.trans_le K.hε_le⟩
  have hφ := K.φ_props hμ hε
  have hφ_r := hφ.2.2.2.2.2.1 s hs
  have hcent := (S.hcentral μ hμo ε hεo).2 (K.φ μ ε s)
    (abs_le.mpr ⟨by linarith only [hφ_r.1, S.hR₀], hφ_r.2.trans (min_le_right _ _)⟩)
  have hφ_cd : ContDiffAt ℝ 1 (K.φ μ ε) s := (hφ.2.2.2.2.2.2.of_le (by simp)).contDiffAt
  have hcd : ContDiffAt ℝ 1 (K.γ0 μ ε) s := hcent.1.comp s hφ_cd
  have hder : deriv (K.γ0 μ ε) s = deriv (K.φ μ ε) s • deriv (S.C.curve μ (Real.sqrt ε)) (K.φ μ ε s) :=
    ((hcent.1.differentiableAt (by norm_num)).hasDerivAt.scomp s
      (hφ_cd.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hc_fst : (deriv (S.C.curve μ (Real.sqrt ε)) (K.φ μ ε s)).1 = Real.sqrt ε := by
    have h1 : HasDerivAt (fun r => (S.C.curve μ (Real.sqrt ε) r).1) (Real.sqrt ε) (K.φ μ ε s) := by
      have heq : (fun r => (S.C.curve μ (Real.sqrt ε) r).1) = fun r => Real.sqrt ε * r :=
        funext fun r => by rw [S.C.curve_eq]; rfl
      rw [heq]; simpa using (hasDerivAt_id' (K.φ μ ε s)).const_mul (Real.sqrt ε)
    have h2 : HasDerivAt (fun r => (S.C.curve μ (Real.sqrt ε) r).1)
        (deriv (S.C.curve μ (Real.sqrt ε)) (K.φ μ ε s)).1 (K.φ μ ε s) :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt _
        (hcent.1.differentiableAt (by norm_num)).hasDerivAt
    exact h2.unique h1
  have hne : deriv (K.γ0 μ ε) s ≠ 0 := by
    intro h0
    have h1 := congrArg Prod.fst h0
    rw [hder] at h1; simp only [Prod.smul_fst, smul_eq_mul, hc_fst] at h1
    exact (mul_pos (hφ.2.2.2.2.1 s hs) (Real.sqrt_pos.mpr hε.1)).ne' h1
  exact ⟨hcd, hne⟩

private lemma CurveCtx.γ_ext_cd_on_Ioo (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) :
    ContDiffAt ℝ 1 (K.γ_ext μ ε) 0 ∧ deriv (K.γ_ext μ ε) 0 ≠ 0 ∧
    ∀ s ∈ Ioo (-1 / 2 : ℝ) 1, ContDiffAt ℝ 1 (K.γ_ext μ ε) s ∧ deriv (K.γ_ext μ ε) s ≠ 0 := by
  have hμo := ball_subset_ball K.hδ_le hμ
  have hμc := ball_subset_ball (K.hδ_le.trans S.hδ_le) hμ
  have hεo : ε ∈ Ioo 0 S.ε_out := ⟨hε.1, hε.2.trans_le K.hε_le⟩
  have hh := K.hh_c hε
  have hφ := K.φ_props hμ hε
  have hpos_eq : ∀ t ∈ Ioo (0 : ℝ) 1, K.γ_ext μ ε t = K.γ0 μ ε t := fun t ht => by
    have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht.1], by push_cast; linarith only [ht.2]⟩
    dsimp only [CurveCtx.γ_ext]; simp [hfl]
  have hneg_eq : ∀ t ∈ Ioo (-1 / 2 : ℝ) 0, K.γ_ext μ ε t = K.stepInvH μ ε (K.γ0 μ ε (t + 1)) := fun t ht => by
    have hfl : ⌊t⌋ = -1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht.1], by push_cast; linarith only [ht.2]⟩
    dsimp only [CurveCtx.γ_ext]
    simp only [hfl, show ¬(0 ≤ (-1 : ℤ)) by omega, ↓reduceIte, show (-(-1 : ℤ)).toNat = 1 by decide,
      Function.iterate_one]; congr 2; push_cast; ring
  have hcd_pos : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ContDiffAt ℝ 1 (K.γ_ext μ ε) t := fun t ht =>
    (K.γ0_cd hμ hε ⟨ht.1.le, by linarith only [ht.2]⟩).1.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨ht.1, by linarith only [ht.2]⟩) hpos_eq)
  have hba := K.band_arith hμ hε
  have hM : (2 : ℝ) ≤ (K.m_out μ ε : ℝ) := by exact_mod_cast (by omega : 2 ≤ K.m_out μ ε)
  have hcd_neg : ∀ t ∈ Ioo (-1 / 2 : ℝ) 0, ContDiffAt ℝ 1 (K.γ_ext μ ε) t := fun t ht => by
    have h1 := K.γ0_cd hμ hε (s := t + 1) ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hγ1 : K.γ_ext μ ε (t + 1) = K.γ0 μ ε (t + 1) := by
      have hfl : ⌊t + 1⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht.1], by push_cast; linarith only [ht.2]⟩
      dsimp only [CurveCtx.γ_ext]; simp [hfl]
    have hwin1 : toHeight (A.a μ) ε (K.γ0 μ ε (t + 1)) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win := by
      have := (K.γ_ext_in_box_win hμ hε (s := t + 1) ⟨by linarith only [hM, ht.1], by linarith only [hM, ht.2]⟩).2.1
      rwa [hγ1] at this
    have hinv_cd := (K.stepInvH_cd hμ hε hwin1).comp t
      (h1.1.comp (f := fun x : ℝ => x + 1) t (contDiffAt_id.add contDiffAt_const))
    exact hinv_cd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hneg_eq)
  have hγ0_0 : K.γ_ext μ ε 0 = K.γ0 μ ε 0 := by dsimp only [CurveCtx.γ_ext]; simp
  have hγ0_1 : K.γ0 μ ε 1 = K.stepFwd μ ε (K.γ0 μ ε 0) := by
    dsimp only [CurveCtx.γ0]
    rw [hφ.2.1, hφ.1, CurveCtx.stepFwd, ← S.C.step_curve μ hμc (Real.sqrt ε) hh 0 ⟨by linarith only [S.hR₀], by linarith only [S.hR₀]⟩]
    rw [Real.sq_sqrt hε.1.le]
  have hwin_01 : ∀ s ∈ Icc (0 : ℝ) 1,
      K.γ0 μ ε s ∈ (A.a μ).s.box ∧
      toHeight (A.a μ) ε (K.γ0 μ ε s) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win := fun s hs => by
    have hφ_r := hφ.2.2.2.2.2.1 s hs
    have hr : K.φ μ ε s ∈ Icc (-R₀) R₀ := ⟨by linarith only [hφ_r.1, S.hR₀], hφ_r.2.trans (min_le_right _ _)⟩
    have hc := K.central_iter_L hμ hε hr 0 (Nat.zero_le _)
    have hbox := (S.hsheet_L μ hμo ε hεo).2.1 hc.2.2.1
    have h0 : K.γ0 μ ε s = fromHeight (A.a μ) ε (scaleH (Real.sqrt ε)
        (K.φ μ ε s, S.C.Z_star μ (Real.sqrt ε) (K.φ μ ε s), S.C.M_star μ (Real.sqrt ε) (K.φ μ ε s))) := by
      simpa only [CurveCtx.γ0, Function.iterate_zero_apply] using hc.1
    refine ⟨h0 ▸ hbox, ?_⟩
    rw [h0, toHeight_fromHeight (A.a μ) hε.1.ne']
    simpa only [Function.iterate_zero_apply] using hc.2.1
  have hval_lim : K.stepInvH μ ε (K.γ0 μ ε 1) = K.γ0 μ ε 0 := by
    rw [hγ0_1]
    exact K.stepInvH_stepFwd hμ hε (hwin_01 0 ⟨le_rfl, zero_le_one⟩).1
      (hwin_01 0 ⟨le_rfl, zero_le_one⟩).2 (by rw [← hγ0_1]; exact (hwin_01 1 ⟨zero_le_one, le_rfl⟩).2)
  have hcont_0 : ContinuousAt (K.γ_ext μ ε) 0 := by
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · have h1c : ContinuousAt (fun t : ℝ => K.γ0 μ ε (t + 1)) 0 := by
        have hg1 := (K.γ0_cd hμ hε ⟨zero_le_one, le_rfl⟩).1.continuousAt
        rw [← zero_add (1 : ℝ)] at hg1
        exact hg1.comp (f := fun t : ℝ => t + 1) (continuous_id.add continuous_const).continuousAt
      have hl : Tendsto (fun t => K.stepInvH μ ε (K.γ0 μ ε (t + 1))) (𝓝[<] 0) (𝓝 (K.γ_ext μ ε 0)) := by
        rw [hγ0_0, ← hval_lim]
        have hsc := (K.stepInvH_cd hμ hε (hwin_01 1 ⟨zero_le_one, le_rfl⟩).2).continuousAt
        rw [← zero_add (1 : ℝ)] at hsc
        simpa only [Function.comp_def, zero_add] using
          (hsc.comp (f := fun t : ℝ => K.γ0 μ ε (t + 1)) h1c).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
      exact hl.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)) fun t ht => (hneg_eq t ht).symm)
    · have hr' : Tendsto (K.γ0 μ ε) (𝓝[>] 0) (𝓝 (K.γ_ext μ ε 0)) := by
        rw [hγ0_0]
        exact (K.γ0_cd hμ hε ⟨le_rfl, zero_le_one⟩).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact hr'.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun t ht => (hpos_eq t ht).symm)
  -- Matching derivative limit at `0`!
  set L := deriv (K.γ0 μ ε) 0
  have hL_eq : fderiv ℝ (K.stepInvH μ ε) (K.γ0 μ ε 1) (deriv (K.γ0 μ ε) 1) = L := by
    have hcomp_id : (fun r => K.stepInvH μ ε (S.C.curve μ (Real.sqrt ε) (S.C.p_step μ (Real.sqrt ε) r))) =ᶠ[𝓝 0]
        S.C.curve μ (Real.sqrt ε) := by
      have hc0 := (S.hcentral μ hμo ε hεo).2 0 (by simp [S.hR₀.le])
      have hpc : ContinuousAt (S.C.p_step μ (Real.sqrt ε)) 0 :=
        (S.C.p_step_cd μ hμc (Real.sqrt ε) hh).continuousOn.continuousAt
          (isOpen_Ioo.mem_nhds ⟨by linarith only [S.hR₀], by linarith only [S.hR₀]⟩)
      have hopen_win := (isOpen_ball : IsOpen (ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win))
      have hto_cont : ContinuousAt (toHeight (A.a μ) ε) (K.γ0 μ ε 0) := by
        show ContinuousAt (fun p : Three => (p.1, p.2.2, (p.2.1 + p.1 ^ 2 / 2) / ε + offset (A.a μ))) _; fun_prop
      have hto_cont1 : ContinuousAt (toHeight (A.a μ) ε) (K.γ0 μ ε 1) := by
        show ContinuousAt (fun p : Three => (p.1, p.2.2, (p.2.1 + p.1 ^ 2 / 2) / ε + offset (A.a μ))) _; fun_prop
      have hc_ev := (hwin_01 0 ⟨le_rfl, zero_le_one⟩).1
      have hw0_ev := hto_cont.eventually (hopen_win.mem_nhds (hwin_01 0 ⟨le_rfl, zero_le_one⟩).2)
      have hw1_ev := hto_cont1.eventually (hopen_win.mem_nhds (hwin_01 1 ⟨zero_le_one, le_rfl⟩).2)
      have hγ0_at0 : K.γ0 μ ε 0 = S.C.curve μ (Real.sqrt ε) 0 := by simp [CurveCtx.γ0, hφ.1]
      have hγ0_at1 : K.γ0 μ ε 1 = S.C.curve μ (Real.sqrt ε) (S.C.p_step μ (Real.sqrt ε) 0) := by simp [CurveCtx.γ0, hφ.2.1]
      have hstep_ev := ((S.hcentral μ hμo ε hεo).2 0 (by simp [S.hR₀.le])).1.continuousAt.eventually
        (isOpen_ball.mem_nhds (by rw [← hγ0_at0, ← A.box_eq μ (ball_subset_ball (K.hδ_le.trans S.hδ_a) hμ)]; exact hc_ev))
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith only [S.hR₀], by linarith only [S.hR₀]⟩ : (0 : ℝ) ∈ Ioo (-R₀ - 1) (R₀ + 1)),
        hstep_ev,
        ((S.hcentral μ hμo ε hεo).2 0 (by simp [S.hR₀.le])).1.continuousAt.eventually (by rwa [hγ0_at0] at hw0_ev),
        (((S.hcentral μ hμo ε hεo).2 (S.C.p_step μ (Real.sqrt ε) 0)
          (abs_le.mpr ⟨by linarith only [(hφ.2.2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩).1, hφ.2.1, S.hR₀],
            by rw [← hφ.2.1]; exact (hφ.2.2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩).2.trans (min_le_right _ _)⟩)).1.continuousAt.comp hpc).eventually
          (by rwa [hγ0_at1] at hw1_ev)] with r hr hbx hw0 hw1
      have hst := S.C.step_curve μ hμc (Real.sqrt ε) hh r ⟨hr.1.le, hr.2.le⟩
      rw [Real.sq_sqrt hε.1.le] at hst
      rw [← hst]
      exact K.stepInvH_stepFwd hμ hε (by rwa [A.box_eq μ (ball_subset_ball (K.hδ_le.trans S.hδ_a) hμ)])
        hw0 (by dsimp only [CurveCtx.stepFwd]; rwa [hst])
    have hc0 := ((S.hcentral μ hμo ε hεo).2 0 (by simp [S.hR₀.le])).1.differentiableAt (by norm_num)
    have hc1 := ((S.hcentral μ hμo ε hεo).2 (S.C.p_step μ (Real.sqrt ε) 0)
      (abs_le.mpr ⟨by linarith only [(hφ.2.2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩).1, hφ.2.1, S.hR₀],
        by rw [← hφ.2.1]; exact (hφ.2.2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩).2.trans (min_le_right _ _)⟩)).1.differentiableAt (by norm_num)
    have hpd0 : DifferentiableAt ℝ (S.C.p_step μ (Real.sqrt ε)) 0 :=
      ((S.C.p_step_cd μ hμc (Real.sqrt ε) hh).contDiffAt
        (isOpen_Ioo.mem_nhds ⟨by linarith only [S.hR₀], by linarith only [S.hR₀]⟩)).differentiableAt (by norm_num)
    have hinv_d0 : DifferentiableAt ℝ (K.stepInvH μ ε) (S.C.curve μ (Real.sqrt ε) (S.C.p_step μ (Real.sqrt ε) 0)) :=
      (K.stepInvH_cd hμ hε (by simpa [CurveCtx.γ0, hφ.2.1] using (hwin_01 1 ⟨zero_le_one, le_rfl⟩).2)).differentiableAt (by norm_num)
    have hchain1 := ((hinv_d0.hasFDerivAt.comp_hasDerivAt 0
      (hc1.hasDerivAt.scomp 0 hpd0.hasDerivAt)).congr_of_eventuallyEq hcomp_id.symm).unique hc0.hasDerivAt
    have hdγ0 : deriv (K.γ0 μ ε) 0 = deriv (K.φ μ ε) 0 • deriv (S.C.curve μ (Real.sqrt ε)) 0 := by
      have hc0' := hc0.hasDerivAt; rw [← hφ.1] at hc0'
      have := (hc0'.scomp 0 ((hφ.2.2.2.2.2.2.differentiable (by simp)) 0).hasDerivAt).deriv
      change deriv (S.C.curve μ (Real.sqrt ε) ∘ K.φ μ ε) 0 = _
      exact this.trans (by rw [hφ.1])
    have hdγ1 : deriv (K.γ0 μ ε) 1 = deriv (K.φ μ ε) 1 • deriv (S.C.curve μ (Real.sqrt ε)) (S.C.p_step μ (Real.sqrt ε) 0) := by
      have hc1' := hc1.hasDerivAt; rw [← hφ.2.1] at hc1'
      have := (hc1'.scomp 1 ((hφ.2.2.2.2.2.2.differentiable (by simp)) 1).hasDerivAt).deriv
      change deriv (S.C.curve μ (Real.sqrt ε) ∘ K.φ μ ε) 1 = _
      exact this.trans (by rw [hφ.2.1])
    dsimp only [L]
    rw [hdγ1, hdγ0, hφ.2.2.1, show K.γ0 μ ε 1 = S.C.curve μ (Real.sqrt ε) (S.C.p_step μ (Real.sqrt ε) 0) by simp [CurveCtx.γ0, hφ.2.1]]
    rw [map_smul, mul_comm (deriv (S.C.p_step μ (Real.sqrt ε)) 0), mul_smul]
    rw [map_smul] at hchain1
    exact congrArg (deriv (K.φ μ ε) 0 • ·) hchain1
  have hlim : Tendsto (deriv (K.γ_ext μ ε)) (𝓝[≠] 0) (𝓝 L) := by
    rw [show 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 by rw [← nhdsWithin_union, Iio_union_Ioi]]
    rw [tendsto_sup]
    constructor
    · have hc_d : ContinuousAt (fun t : ℝ => fderiv ℝ (K.stepInvH μ ε) (K.γ0 μ ε (t + 1)) (deriv (K.γ0 μ ε) (t + 1))) 0 := by
        have h1 := ((K.stepInvH_cd hμ hε (hwin_01 1 ⟨zero_le_one, le_rfl⟩).2).fderiv_right (m := 0) (by norm_num)).continuousAt
        have h2 := ((K.γ0_cd hμ hε ⟨zero_le_one, le_rfl⟩).1.fderiv_right (m := 0) (by norm_num)).continuousAt
        have h2d : ContinuousAt (deriv (K.γ0 μ ε)) 1 := by
          have := (ContinuousLinearMap.apply ℝ Three 1).continuous.continuousAt.comp h2
          exact this.congr (Eventually.of_forall fun _ => by simp [fderiv_apply_one_eq_deriv])
        have hg : ContinuousAt (fun t : ℝ => K.γ0 μ ε (t + 1)) 0 := by
          have hg1 := (K.γ0_cd hμ hε ⟨zero_le_one, le_rfl⟩).1.continuousAt
          rw [← zero_add (1 : ℝ)] at hg1
          exact hg1.comp (f := fun t : ℝ => t + 1) (continuous_id.add continuous_const).continuousAt
        have h1' : ContinuousAt (fun t : ℝ => fderiv ℝ (K.stepInvH μ ε) (K.γ0 μ ε (t + 1))) 0 := by
          rw [← zero_add (1 : ℝ)] at h1
          exact h1.comp (f := fun t : ℝ => K.γ0 μ ε (t + 1)) hg
        have h2d' : ContinuousAt (fun t : ℝ => deriv (K.γ0 μ ε) (t + 1)) 0 := by
          rw [← zero_add (1 : ℝ)] at h2d
          exact h2d.comp (f := fun t : ℝ => t + 1) (continuous_id.add continuous_const).continuousAt
        exact h1'.clm_apply h2d'
      have htl := hc_d.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
      rw [zero_add, hL_eq] at htl
      refine htl.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)) fun t ht => ?_)
      have hev : K.γ_ext μ ε =ᶠ[𝓝 t] fun x => K.stepInvH μ ε (K.γ0 μ ε (x + 1)) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hneg_eq
      rw [Filter.EventuallyEq.deriv_eq hev]
      have hγ1_cd := (K.γ0_cd hμ hε (s := t + 1) ⟨by linarith only [ht.1], by linarith only [ht.2]⟩).1
      have hγ1_eq : K.γ_ext μ ε (t + 1) = K.γ0 μ ε (t + 1) := by
        have hfl : ⌊t + 1⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht.1], by push_cast; linarith only [ht.2]⟩
        dsimp only [CurveCtx.γ_ext]; simp [hfl]
      have hwin1 : toHeight (A.a μ) ε (K.γ0 μ ε (t + 1)) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win := by
        have := (K.γ_ext_in_box_win hμ hε (s := t + 1) ⟨by linarith only [hM, ht.1], by linarith only [hM, ht.2]⟩).2.1
        rwa [hγ1_eq] at this
      exact (((K.stepInvH_cd hμ hε hwin1).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        (((hγ1_cd.differentiableAt (by norm_num)).hasDerivAt.scomp t
          ((hasDerivAt_id' t).add_const 1)).congr_deriv (one_smul _ _))).deriv.symm
    · have hc_d : ContinuousAt (deriv (K.γ0 μ ε)) 0 := by
        have h2 := ((K.γ0_cd hμ hε ⟨le_rfl, zero_le_one⟩).1.fderiv_right (m := 0) (by norm_num)).continuousAt
        exact ((ContinuousLinearMap.apply ℝ Three 1).continuous.continuousAt.comp h2).congr
          (Eventually.of_forall fun _ => by simp [fderiv_apply_one_eq_deriv])
      refine (hc_d.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun t ht => ?_)
      exact (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hpos_eq)).symm
  have hglue := contDiffAt_one_glue_zero (by norm_num : (0 : ℝ) < 1 / 2) hcont_0
    (fun t ht => hcd_pos t ht) (fun t ht => hcd_neg t ⟨by linarith only [ht.1], ht.2⟩) hlim
  have hL_ne : deriv (K.γ_ext μ ε) 0 ≠ 0 := by
    rw [hglue.1.deriv]; exact (K.γ0_cd hμ hε ⟨le_rfl, zero_le_one⟩).2
  refine ⟨hglue.2, hL_ne, fun s hs => ?_⟩
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · have h1 := K.γ0_cd hμ hε (s := s + 1) ⟨by linarith only [hs.1], by linarith only [hneg]⟩
    have hγ1_eq : K.γ_ext μ ε (s + 1) = K.γ0 μ ε (s + 1) := by
      have hfl : ⌊s + 1⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [hs.1], by push_cast; linarith only [hneg]⟩
      dsimp only [CurveCtx.γ_ext]; simp [hfl]
    have hcd_s := hcd_neg s ⟨hs.1, hneg⟩
    have hder_ne : deriv (K.γ_ext μ ε) s ≠ 0 := by
      intro h0
      have hfwd_ev : (fun t => K.stepFwd μ ε (K.γ_ext μ ε t)) =ᶠ[𝓝 s] fun t => K.γ0 μ ε (t + 1) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hs.1, hneg⟩] with t ht
        rw [hneg_eq t ht, (K.stepFwd_stepInvH hμ hε (by
          have hγt : K.γ_ext μ ε (t + 1) = K.γ0 μ ε (t + 1) := by
            have hfl : ⌊t + 1⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht.1], by push_cast; linarith only [ht.2]⟩
            dsimp only [CurveCtx.γ_ext]; simp [hfl]
          rw [← hγt]
          exact (K.γ_ext_in_box_win hμ hε (s := t + 1) ⟨by linarith only [hM, ht.1], by linarith only [hM, ht.2]⟩).2.1)).2]
      have hb_s := (K.γ_ext_in_box_win hμ hε (s := s) ⟨by linarith only [hM, hs.1], by linarith only [hM, hneg]⟩).1
      have hd1 := (((K.stepFwd_cd hμ hε hb_s).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
        (hcd_s.differentiableAt (by norm_num)).hasDerivAt).congr_of_eventuallyEq hfwd_ev.symm
      have hd2 : HasDerivAt (fun t => K.γ0 μ ε (t + 1)) (deriv (K.γ0 μ ε) (s + 1)) s := by
        simpa only [Function.comp_def, one_smul] using
          ((h1.1.differentiableAt (by norm_num)).hasDerivAt.scomp s ((hasDerivAt_id' s).add_const 1))
      have heq := hd1.unique hd2
      rw [h0, map_zero] at heq
      exact h1.2 heq.symm
    exact ⟨hcd_s, hder_ne⟩
  · exact ⟨hglue.2, hL_ne⟩
  · have h1 := K.γ0_cd hμ hε ⟨hpos.le, hs.2.le⟩
    have hev := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hpos, hs.2⟩) hpos_eq
    exact ⟨h1.1.congr_of_eventuallyEq hev, by rw [Filter.EventuallyEq.deriv_eq hev]; exact h1.2⟩

private lemma CurveCtx.γ_ext_cd (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {s : ℝ}
    (hs : s ∈ Icc (-(K.m_out μ ε : ℝ) - 1) ((K.m_out μ ε : ℝ) + 1)) :
    ContDiffAt ℝ 1 (K.γ_ext μ ε) s ∧ deriv (K.γ_ext μ ε) s ≠ 0 := by
  have hba := K.band_arith hμ hε
  have hM_ge : (5 : ℝ) ≤ (K.m_out μ ε : ℝ) := by exact_mod_cast (by omega : 5 ≤ K.m_out μ ε)
  have hbase := (K.γ_ext_cd_on_Ioo hμ hε).2.2
  have hpos_eq : ∀ t ∈ Ioo (0 : ℝ) 1, K.γ_ext μ ε t = K.γ0 μ ε t := fun t ht => by
    have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht.1], by push_cast; linarith only [ht.2]⟩
    dsimp only [CurveCtx.γ_ext]; simp [hfl]
  have hneg_eq : ∀ t ∈ Ioo (-1 / 2 : ℝ) 0, K.γ_ext μ ε t = K.stepInvH μ ε (K.γ0 μ ε (t + 1)) := fun t ht => by
    have hfl : ⌊t⌋ = -1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht.1], by push_cast; linarith only [ht.2]⟩
    dsimp only [CurveCtx.γ_ext]
    simp only [hfl, show ¬(0 ≤ (-1 : ℤ)) by omega, ↓reduceIte, show (-(-1 : ℤ)).toNat = 1 by decide,
      Function.iterate_one]; congr 2; push_cast; ring
  have hshift_fwd : ∀ (k : ℕ) (t : ℝ), t ∈ Ioo (-1 / 2 : ℝ) 1 →
      K.γ_ext μ ε (t + (k : ℝ)) = (K.stepFwd μ ε)^[k] (K.γ_ext μ ε t) := by
    intro k; induction k with
    | zero => intro t _; simp
    | succ k _ =>
      intro t ht
      by_cases ht0 : 0 ≤ t
      · have hfl_t : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht0], by push_cast; linarith only [ht.2]⟩
        have hfl_tk : ⌊t + ((k + 1 : ℕ) : ℝ)⌋ = (k + 1 : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht0], by push_cast; linarith only [ht.2]⟩
        dsimp only [CurveCtx.γ_ext]
        rw [hfl_tk, hfl_t]
        simp only [show (0 : ℤ) ≤ (k + 1 : ℤ) by omega, le_refl, ↓reduceIte, Int.toNat_zero,
          Function.iterate_zero_apply, show ((k + 1 : ℤ)).toNat = k + 1 by omega]
        congr 2 <;> push_cast <;> ring
      · push Not at ht0
        have hfl_t : ⌊t⌋ = -1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht.1], by push_cast; linarith only [ht0]⟩
        have hfl_tk : ⌊t + ((k + 1 : ℕ) : ℝ)⌋ = (k : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht.1], by push_cast; linarith only [ht0]⟩
        have hγ0_win : toHeight (A.a μ) ε (K.γ0 μ ε (t + 1)) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win := by
          have hγ1 : K.γ_ext μ ε (t + 1) = K.γ0 μ ε (t + 1) := by
            have hfl1 : ⌊t + 1⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht.1], by push_cast; linarith only [ht0]⟩
            dsimp only [CurveCtx.γ_ext]; simp [hfl1]
          have := (K.γ_ext_in_box_win hμ hε (s := t + 1) ⟨by linarith only [hM_ge, ht.1], by linarith only [hM_ge, ht0]⟩).2.1
          rwa [hγ1] at this
        have hstep0 : K.stepFwd μ ε (K.γ_ext μ ε t) = K.γ0 μ ε (t + 1) := by
          rw [hneg_eq t ⟨ht.1, ht0⟩]; exact (K.stepFwd_stepInvH hμ hε hγ0_win).2
        rw [Function.iterate_succ_apply, hstep0]
        dsimp only [CurveCtx.γ_ext]; rw [hfl_tk]
        simp only [show (0 : ℤ) ≤ (k : ℤ) by omega, ↓reduceIte, Int.toNat_natCast]
        congr 2; push_cast; ring
  have hshift_inv : ∀ (k : ℕ) (t : ℝ), t ∈ Ioo (-1 / 2 : ℝ) 1 →
      K.γ_ext μ ε (t - (k : ℝ)) = (K.stepInvH μ ε)^[k] (K.γ_ext μ ε t) := by
    intro k; induction k with
    | zero => intro t _; simp
    | succ k _ =>
      intro t ht
      by_cases ht0 : 0 ≤ t
      · have hfl_t : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht0], by push_cast; linarith only [ht.2]⟩
        have hfl_tk : ⌊t - ((k + 1 : ℕ) : ℝ)⌋ = -(k + 1 : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht0], by push_cast; linarith only [ht.2]⟩
        dsimp only [CurveCtx.γ_ext]; rw [hfl_tk, hfl_t]
        simp only [show ¬(0 ≤ -(k + 1 : ℤ)) by omega, le_refl, ↓reduceIte, Int.toNat_zero,
          Function.iterate_zero_apply, show (- -(k + 1 : ℤ)).toNat = k + 1 by omega]
        congr 2 <;> push_cast <;> ring
      · push Not at ht0
        have hfl_t : ⌊t⌋ = -1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht.1], by push_cast; linarith only [ht0]⟩
        have hfl_tk : ⌊t - ((k + 1 : ℕ) : ℝ)⌋ = -(k + 2 : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht.1], by push_cast; linarith only [ht0]⟩
        dsimp only [CurveCtx.γ_ext]; rw [hfl_tk, hfl_t]
        simp only [show ¬(0 ≤ -(k + 2 : ℤ)) by omega, show ¬(0 ≤ (-1 : ℤ)) by omega, ↓reduceIte,
          show (- -(k + 2 : ℤ)).toNat = (k + 1) + 1 by omega, show (-(-1 : ℤ)).toNat = 1 by decide,
          Function.iterate_one]
        rw [Function.iterate_succ_apply]
        congr 2 <;> push_cast <;> ring
  let k : ℤ := ⌊s + 1 / 4⌋
  have hτ : s - (k : ℝ) ∈ Ioo (-1 / 2 : ℝ) 1 :=
    ⟨by have h2 : (k : ℝ) ≤ s + 1 / 4 := Int.floor_le (s + 1 / 4); linarith only [h2],
     by have h1 : s + 1 / 4 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 4); linarith only [h1]⟩
  by_cases hkn : 0 ≤ k
  · have hstep_cd : ∀ (n : ℕ) (t : ℝ), t ∈ Ioo (-1 / 2 : ℝ) 1 →
        t + (n : ℝ) ≤ (K.m_out μ ε : ℝ) + 1 →
        ContDiffAt ℝ 1 (K.γ_ext μ ε) (t + (n : ℝ)) ∧ deriv (K.γ_ext μ ε) (t + (n : ℝ)) ≠ 0 := by
      intro n; induction n with
      | zero => intro t ht _; simpa only [Nat.cast_zero, add_zero] using hbase t ht
      | succ n ih =>
        intro t ht hn
        have hprev := ih t ht (by push_cast at hn; linarith only [hn])
        have hev : K.γ_ext μ ε =ᶠ[𝓝 (t + ((n + 1 : ℕ) : ℝ))] fun x => K.stepFwd μ ε (K.γ_ext μ ε (x - 1)) := by
          filter_upwards [isOpen_Ioo.mem_nhds (s := Ioo (((n + 1 : ℕ) : ℝ) - 1 / 2) (((n + 1 : ℕ) : ℝ) + 1))
            ⟨by linarith only [ht.1], by linarith only [ht.2]⟩] with x hx
          have hx_t : x - ((n + 1 : ℕ) : ℝ) ∈ Ioo (-1 / 2 : ℝ) 1 :=
            ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
          have hs1 := hshift_fwd (n + 1) (x - ((n + 1 : ℕ) : ℝ)) hx_t
          have hs0 := hshift_fwd n (x - ((n + 1 : ℕ) : ℝ)) hx_t
          rw [sub_add_cancel] at hs1
          rw [show x - ((n + 1 : ℕ) : ℝ) + (n : ℝ) = x - 1 by push_cast; ring] at hs0
          rw [hs1, Function.iterate_succ_apply', ← hs0]
        have hbw := K.γ_ext_in_box_win hμ hε (s := t + (n : ℝ))
          ⟨by linarith only [ht.1, hM_ge, show (0 : ℝ) ≤ n from Nat.cast_nonneg n], by push_cast at hn; linarith only [hn]⟩
        have hsub_eq : t + ((n + 1 : ℕ) : ℝ) - 1 = t + (n : ℝ) := by push_cast; ring
        have hcd_pre : ContDiffAt ℝ 1 (fun x : ℝ => K.γ_ext μ ε (x - 1)) (t + ((n + 1 : ℕ) : ℝ)) := by
          have hp := hprev.1; rw [← hsub_eq] at hp
          exact hp.comp (f := fun x : ℝ => x - 1) _ (contDiffAt_id.sub contDiffAt_const)
        have hstep_at : ContDiffAt ℝ 1 (K.stepFwd μ ε) (K.γ_ext μ ε (t + ((n + 1 : ℕ) : ℝ) - 1)) := by
          rw [hsub_eq]; exact K.stepFwd_cd hμ hε hbw.1
        have hcd := (hstep_at.comp (f := fun x : ℝ => K.γ_ext μ ε (x - 1)) _ hcd_pre).congr_of_eventuallyEq hev
        have hne : deriv (K.γ_ext μ ε) (t + ((n + 1 : ℕ) : ℝ)) ≠ 0 := by
          intro h0
          have hw1 := (K.γ_ext_in_box_win hμ hε (s := t + ((n + 1 : ℕ) : ℝ))
            ⟨by linarith only [ht.1, hM_ge, show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) from Nat.cast_nonneg (n + 1)], hn⟩).2.1
          have hadd_eq : t + (n : ℝ) + 1 = t + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
          have hto_cont : ContinuousAt (toHeight (A.a μ) ε) (K.γ_ext μ ε (t + (n : ℝ) + 1)) := by
            show ContinuousAt (fun p : Three => (p.1, p.2.2, (p.2.1 + p.1 ^ 2 / 2) / ε + offset (A.a μ))) _; fun_prop
          have hcont_next : ContinuousAt (fun x : ℝ => toHeight (A.a μ) ε (K.γ_ext μ ε (x + 1))) (t + (n : ℝ)) := by
            have hc1 : ContinuousAt (K.γ_ext μ ε) (t + (n : ℝ) + 1) := by rw [hadd_eq]; exact hcd.continuousAt
            have hc2 : ContinuousAt (fun x : ℝ => K.γ_ext μ ε (x + 1)) (t + (n : ℝ)) :=
              hc1.comp (f := fun x : ℝ => x + 1) (continuous_id.add continuous_const).continuousAt
            exact (show ContinuousAt (toHeight (A.a μ) ε) (K.γ_ext μ ε ((fun x : ℝ => x + 1) (t + (n : ℝ)))) from hto_cont).comp
              (f := fun x : ℝ => K.γ_ext μ ε (x + 1)) hc2
          have hcont_cur : ContinuousAt (fun x : ℝ => toHeight (A.a μ) ε (K.γ_ext μ ε x)) (t + (n : ℝ)) := by
            have hto0 : ContinuousAt (toHeight (A.a μ) ε) (K.γ_ext μ ε (t + (n : ℝ))) := by
              show ContinuousAt (fun p : Three => (p.1, p.2.2, (p.2.1 + p.1 ^ 2 / 2) / ε + offset (A.a μ))) _; fun_prop
            exact hto0.comp hprev.1.continuousAt
          have hbox_ev := hprev.1.continuousAt.eventually
            (isOpen_ball.mem_nhds (by rw [← A.box_eq μ (ball_subset_ball (K.hδ_le.trans S.hδ_a) hμ)]; exact hbw.1))
          have hw0_ev := hcont_cur.eventually (isOpen_ball.mem_nhds hbw.2.1)
          have hw1_ev := hcont_next.eventually (isOpen_ball.mem_nhds (show (fun x : ℝ => toHeight (A.a μ) ε (K.γ_ext μ ε (x + 1))) (t + (n : ℝ)) ∈ _ by dsimp only; rwa [hadd_eq]))
          have hev_inv : (fun x => K.stepInvH μ ε (K.γ_ext μ ε (x + 1))) =ᶠ[𝓝 (t + (n : ℝ))] K.γ_ext μ ε := by
            filter_upwards [isOpen_Ioo.mem_nhds (s := Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1))
              ⟨by linarith only [ht.1], by linarith only [ht.2]⟩, hbox_ev, hw0_ev, hw1_ev] with x hx hbx hw0 hw1'
            have hx_t : x - (n : ℝ) ∈ Ioo (-1 / 2 : ℝ) 1 := ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
            have hs1 := hshift_fwd (n + 1) (x - (n : ℝ)) hx_t
            have hs0 := hshift_fwd n (x - (n : ℝ)) hx_t
            rw [show x - (n : ℝ) + ((n + 1 : ℕ) : ℝ) = x + 1 by push_cast; ring] at hs1
            rw [sub_add_cancel] at hs0
            have hst : K.γ_ext μ ε (x + 1) = K.stepFwd μ ε (K.γ_ext μ ε x) := by
              rw [hs1, Function.iterate_succ_apply', ← hs0]
            rw [hst]
            exact K.stepInvH_stepFwd hμ hε (by rwa [A.box_eq μ (ball_subset_ball (K.hδ_le.trans S.hδ_a) hμ)])
              hw0 (by rw [← hst]; exact hw1')
          have hinv_at : DifferentiableAt ℝ (K.stepInvH μ ε) (K.γ_ext μ ε (t + (n : ℝ) + 1)) := by
            rw [hadd_eq]; exact (K.stepInvH_cd hμ hε hw1).differentiableAt (by norm_num)
          have hcd_at : DifferentiableAt ℝ (K.γ_ext μ ε) (t + (n : ℝ) + 1) := by
            rw [hadd_eq]; exact hcd.differentiableAt (by norm_num)
          have hd_shift : HasDerivAt (fun x : ℝ => K.γ_ext μ ε (x + 1)) (deriv (K.γ_ext μ ε) (t + (n : ℝ) + 1)) (t + (n : ℝ)) := by
            simpa only [Function.comp_def, one_smul] using
              (hcd_at.hasDerivAt.scomp (t + (n : ℝ)) ((hasDerivAt_id' (t + (n : ℝ))).add_const 1))
          have h1 := (hinv_at.hasFDerivAt.comp_hasDerivAt (t + (n : ℝ)) hd_shift).congr_of_eventuallyEq hev_inv.symm
          have h2 := h1.unique (hprev.1.differentiableAt (by norm_num)).hasDerivAt
          rw [hadd_eq, h0, map_zero] at h2; exact hprev.2 h2.symm
        exact ⟨hcd, hne⟩
    have hle_k : (s - (k : ℝ)) + (k.toNat : ℝ) ≤ (K.m_out μ ε : ℝ) + 1 := by
      have : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hkn
      rw [this]; linarith only [hs.2]
    have h := hstep_cd k.toNat (s - (k : ℝ)) hτ hle_k
    have hs_eq : s - (k : ℝ) + (k.toNat : ℝ) = s := by
      have : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hkn
      rw [this]; ring
    rwa [hs_eq] at h
  · push Not at hkn
    have hstep_cd : ∀ (n : ℕ) (t : ℝ), t ∈ Ioo (-1 / 2 : ℝ) 1 →
        -(K.m_out μ ε : ℝ) - 1 ≤ t - (n : ℝ) →
        ContDiffAt ℝ 1 (K.γ_ext μ ε) (t - (n : ℝ)) ∧ deriv (K.γ_ext μ ε) (t - (n : ℝ)) ≠ 0 := by
      intro n; induction n with
      | zero => intro t ht _; simpa only [Nat.cast_zero, sub_zero] using hbase t ht
      | succ n ih =>
        intro t ht hn
        have hprev := ih t ht (by push_cast at hn; linarith only [hn])
        have hev : K.γ_ext μ ε =ᶠ[𝓝 (t - ((n + 1 : ℕ) : ℝ))] fun x => K.stepInvH μ ε (K.γ_ext μ ε (x + 1)) := by
          filter_upwards [isOpen_Ioo.mem_nhds (s := Ioo (-((n + 1 : ℕ) : ℝ) - 1 / 2) (-((n + 1 : ℕ) : ℝ) + 1))
            ⟨by linarith only [ht.1], by linarith only [ht.2]⟩] with x hx
          have hx_t : x + ((n + 1 : ℕ) : ℝ) ∈ Ioo (-1 / 2 : ℝ) 1 :=
            ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
          have hs1 := hshift_inv (n + 1) (x + ((n + 1 : ℕ) : ℝ)) hx_t
          have hs0 := hshift_inv n (x + ((n + 1 : ℕ) : ℝ)) hx_t
          rw [add_sub_cancel_right] at hs1
          rw [show x + ((n + 1 : ℕ) : ℝ) - (n : ℝ) = x + 1 by push_cast; ring] at hs0
          rw [hs1, Function.iterate_succ_apply', ← hs0]
        have hbw := (K.γ_ext_in_box_win hμ hε (s := t - (n : ℝ)) ⟨by push_cast at hn; linarith only [hn],
          by linarith only [ht.2, hM_ge, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]⟩).2.1
        have hadd_eq : t - ((n + 1 : ℕ) : ℝ) + 1 = t - (n : ℝ) := by push_cast; ring
        have hcd_pre : ContDiffAt ℝ 1 (fun x : ℝ => K.γ_ext μ ε (x + 1)) (t - ((n + 1 : ℕ) : ℝ)) := by
          have hp := hprev.1; rw [← hadd_eq] at hp
          exact hp.comp (f := fun x : ℝ => x + 1) _ (contDiffAt_id.add contDiffAt_const)
        have hinv_at : ContDiffAt ℝ 1 (K.stepInvH μ ε) (K.γ_ext μ ε (t - ((n + 1 : ℕ) : ℝ) + 1)) := by
          rw [hadd_eq]; exact K.stepInvH_cd hμ hε hbw
        have hcd := (hinv_at.comp (f := fun x : ℝ => K.γ_ext μ ε (x + 1)) _ hcd_pre).congr_of_eventuallyEq hev
        have hne : deriv (K.γ_ext μ ε) (t - ((n + 1 : ℕ) : ℝ)) ≠ 0 := by
          intro h0
          have hsub_eq : t - (n : ℝ) - 1 = t - ((n + 1 : ℕ) : ℝ) := by push_cast; ring
          have hto_cont : ContinuousAt (toHeight (A.a μ) ε) (K.γ_ext μ ε (t - (n : ℝ))) := by
            show ContinuousAt (fun p : Three => (p.1, p.2.2, (p.2.1 + p.1 ^ 2 / 2) / ε + offset (A.a μ))) _; fun_prop
          have hw0_ev := (hto_cont.comp hprev.1.continuousAt).eventually (isOpen_ball.mem_nhds hbw)
          have hev_f : (fun x => K.stepFwd μ ε (K.γ_ext μ ε (x - 1))) =ᶠ[𝓝 (t - (n : ℝ))] K.γ_ext μ ε := by
            filter_upwards [isOpen_Ioo.mem_nhds (s := Ioo (-(n : ℝ) - 1 / 2) (-(n : ℝ) + 1))
              ⟨by linarith only [ht.1], by linarith only [ht.2]⟩, hw0_ev] with x hx hbx
            have hx_t : x + (n : ℝ) ∈ Ioo (-1 / 2 : ℝ) 1 := ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
            have hs1 := hshift_inv (n + 1) (x + (n : ℝ)) hx_t
            have hs0 := hshift_inv n (x + (n : ℝ)) hx_t
            rw [show x + (n : ℝ) - ((n + 1 : ℕ) : ℝ) = x - 1 by push_cast; ring] at hs1
            rw [add_sub_cancel_right] at hs0
            have hst : K.γ_ext μ ε (x - 1) = K.stepInvH μ ε (K.γ_ext μ ε x) := by
              rw [hs1, Function.iterate_succ_apply', ← hs0]
            rw [hst]
            exact (K.stepFwd_stepInvH hμ hε hbx).2
          have hbw1 := (K.γ_ext_in_box_win hμ hε (s := t - ((n + 1 : ℕ) : ℝ)) ⟨hn,
            by linarith only [ht.2, hM_ge, show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) from Nat.cast_nonneg (n + 1)]⟩).1
          have hfwd_at : DifferentiableAt ℝ (K.stepFwd μ ε) (K.γ_ext μ ε (t - (n : ℝ) - 1)) := by
            rw [hsub_eq]; exact (K.stepFwd_cd hμ hε hbw1).differentiableAt (by norm_num)
          have hcd_at : DifferentiableAt ℝ (K.γ_ext μ ε) (t - (n : ℝ) - 1) := by
            rw [hsub_eq]; exact hcd.differentiableAt (by norm_num)
          have hd_shift : HasDerivAt (fun x : ℝ => K.γ_ext μ ε (x - 1)) (deriv (K.γ_ext μ ε) (t - (n : ℝ) - 1)) (t - (n : ℝ)) := by
            simpa only [Function.comp_def, one_smul] using
              (hcd_at.hasDerivAt.scomp (t - (n : ℝ)) ((hasDerivAt_id' (t - (n : ℝ))).sub_const 1))
          have h1 := (hfwd_at.hasFDerivAt.comp_hasDerivAt (t - (n : ℝ)) hd_shift).congr_of_eventuallyEq hev_f.symm
          have h2 := h1.unique (hprev.1.differentiableAt (by norm_num)).hasDerivAt
          rw [hsub_eq, h0, map_zero] at h2; exact hprev.2 h2.symm
        exact ⟨hcd, hne⟩
    have hle_k : -(K.m_out μ ε : ℝ) - 1 ≤ (s - (k : ℝ)) - ((-k).toNat : ℝ) := by
      have : ((-k).toNat : ℝ) = -(k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -k)
      rw [this]; linarith only [hs.1]
    have h := hstep_cd (-k).toNat (s - (k : ℝ)) hτ hle_k
    have hs_eq : s - (k : ℝ) - ((-k).toNat : ℝ) = s := by
      have : ((-k).toNat : ℝ) = -(k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -k)
      rw [this]; ring
    rwa [hs_eq] at h

private lemma CurveCtx.γ_ext_inj (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) :
    InjOn (K.γ_ext μ ε) (Icc (-(K.m_out μ ε : ℝ) - 1) ((K.m_out μ ε : ℝ) + 1)) := by
  have hμo := ball_subset_ball K.hδ_le hμ
  have hμa := ball_subset_ball (K.hδ_le.trans S.hδ_a) hμ
  have hμc := ball_subset_ball (K.hδ_le.trans S.hδ_le) hμ
  have hεo : ε ∈ Ioo 0 S.ε_out := ⟨hε.1, hε.2.trans_le K.hε_le⟩
  have hεa : ε ∈ Ioo 0 A.ε_a := ⟨hε.1, lt_of_lt_of_le hεo.2 S.hε_le_a⟩
  have hh := K.hh_c hε
  have hφ := K.φ_props hμ hε
  have hp0 := K.p0_bounds hμ hε
  have hstep_x : ∀ s ∈ Icc (-(K.m_out μ ε : ℝ) - 1) (K.m_out μ ε : ℝ),
      (K.γ_ext μ ε s).1 + (15 / 16 : ℝ) * A.k_loc μ₀ * ε ≤ (K.γ_ext μ ε (s + 1)).1 := fun s hs => by
    have hbw := K.γ_ext_in_box_win hμ hε (s := s) ⟨hs.1, by linarith only [hs.2]⟩
    have hst := K.γ_ext_step hμ hε hs
    rw [← fromHeight_toHeight (A.a μ) hε.1.ne' (K.γ_ext μ ε s), CurveCtx.stepFwd,
        A.step_fromHeight_eq hμa hεa (by rw [fromHeight_toHeight (A.a μ) hε.1.ne', ← A.box_eq μ hμa]; exact hbw.1)] at hst
    have h1 := congrArg Prod.fst hst
    simp [fromHeight, AdaptedLocalData.Fh] at h1
    change (K.γ_ext μ ε s).1 + ε * A.pFwd μ ε (toHeight (A.a μ) ε (K.γ_ext μ ε s)) = (K.γ_ext μ ε (s + 1)).1 at h1
    have hp := (S.hpFwd_tight_bd μ hμo ε hεo _ hbw.2.1).1
    nlinarith only [h1, hp, hε.1]
  have hstep_x_iter : ∀ (n : ℕ) (s : ℝ), s ∈ Icc (-(K.m_out μ ε : ℝ) - 1) ((K.m_out μ ε : ℝ) + 1 - (n : ℝ)) →
      (K.γ_ext μ ε s).1 + (n : ℝ) * ((15 / 16 : ℝ) * A.k_loc μ₀ * ε) ≤ (K.γ_ext μ ε (s + (n : ℝ))).1 := by
    intro n; induction n with
    | zero => intro s _; simp
    | succ n ih =>
      intro s hs
      have h1 := ih s ⟨hs.1, by push_cast at hs; linarith only [hs.2]⟩
      have h2 := hstep_x (s + (n : ℝ)) ⟨by linarith only [hs.1, show (0 : ℝ) ≤ n from Nat.cast_nonneg n],
        by push_cast at hs; linarith only [hs.2]⟩
      rw [show s + (n : ℝ) + 1 = s + ((n + 1 : ℕ) : ℝ) by push_cast; ring] at h2
      have h_eq : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
      rw [h_eq] at h2 ⊢; linarith only [h1, h2]
  have hγ0_inj : ∀ τ₁ τ₂, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → K.γ0 μ ε τ₁ = K.γ0 μ ε τ₂ → τ₁ = τ₂ :=
    fun τ₁ τ₂ h1 h2 heq => by
      have hx := congrArg Prod.fst heq
      simp only [CurveCtx.γ0, S.C.curve_eq, fromHeight] at hx
      exact hφ.2.2.2.1.injOn h1 h2 (mul_left_cancel₀ hh.1.ne' hx)
  have hnot_lt : ∀ s₁ s₂, s₁ ∈ Icc (-(K.m_out μ ε : ℝ) - 1) ((K.m_out μ ε : ℝ) + 1) →
      s₂ ∈ Icc (-(K.m_out μ ε : ℝ) - 1) ((K.m_out μ ε : ℝ) + 1) →
      s₁ < s₂ → K.γ_ext μ ε s₁ ≠ K.γ_ext μ ε s₂ := by
    intro s₁ s₂ hs₁ hs₂ hlt heq
    let k₁ : ℤ := ⌊s₁⌋
    let k₂ : ℤ := ⌊s₂⌋
    let τ₁ : ℝ := s₁ - (k₁ : ℝ)
    let τ₂ : ℝ := s₂ - (k₂ : ℝ)
    have hτ₁ : τ₁ ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le s₁), by linarith only [Int.lt_floor_add_one s₁]⟩
    have hτ₂ : τ₂ ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le s₂), by linarith only [Int.lt_floor_add_one s₂]⟩
    have hk_le : k₁ ≤ k₂ := Int.floor_mono hlt.le
    have hinv_iter : ∀ (n : ℕ) (a b : ℝ),
        a ∈ Icc (-(K.m_out μ ε : ℝ) - 1) ((K.m_out μ ε : ℝ) + 1 - (n : ℝ)) →
        b ∈ Icc (-(K.m_out μ ε : ℝ) - 1) ((K.m_out μ ε : ℝ) + 1 - (n : ℝ)) →
        K.γ_ext μ ε (a + (n : ℝ)) = K.γ_ext μ ε (b + (n : ℝ)) → K.γ_ext μ ε a = K.γ_ext μ ε b := by
      intro n; induction n with
      | zero => intro a b _ _ h; simpa using h
      | succ n ih =>
        intro a b ha hb h
        have hstep_ab : K.stepFwd μ ε (K.γ_ext μ ε (a + (n : ℝ))) = K.stepFwd μ ε (K.γ_ext μ ε (b + (n : ℝ))) := by
          rw [K.γ_ext_step hμ hε (s := a + (n : ℝ)) ⟨by linarith only [ha.1, show (0 : ℝ) ≤ n from Nat.cast_nonneg n], by push_cast at ha; linarith only [ha.2]⟩,
              K.γ_ext_step hμ hε (s := b + (n : ℝ)) ⟨by linarith only [hb.1, show (0 : ℝ) ≤ n from Nat.cast_nonneg n], by push_cast at hb; linarith only [hb.2]⟩]
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h
        have hba := (K.γ_ext_in_box_win hμ hε (s := a + (n : ℝ)) ⟨by linarith only [ha.1, show (0 : ℝ) ≤ n from Nat.cast_nonneg n], by push_cast at ha; linarith only [ha.2]⟩).1
        have hbb := (K.γ_ext_in_box_win hμ hε (s := b + (n : ℝ)) ⟨by linarith only [hb.1, show (0 : ℝ) ≤ n from Nat.cast_nonneg n], by push_cast at hb; linarith only [hb.2]⟩).1
        have heq_n := S.hstep_inj μ hμo ε ⟨hε.1.le, hε.2.trans_le K.hε_le⟩ hba hbb hstep_ab
        exact ih a b ⟨ha.1, by push_cast at ha; linarith only [ha.2]⟩ ⟨hb.1, by push_cast at hb; linarith only [hb.2]⟩ heq_n
    have hfwd_iter : ∀ (n : ℕ) (a b : ℝ),
        a ∈ Icc (-(K.m_out μ ε : ℝ) - 1) ((K.m_out μ ε : ℝ) + 1 - (n : ℝ)) →
        b ∈ Icc (-(K.m_out μ ε : ℝ) - 1) ((K.m_out μ ε : ℝ) + 1 - (n : ℝ)) →
        K.γ_ext μ ε a = K.γ_ext μ ε b → K.γ_ext μ ε (a + (n : ℝ)) = K.γ_ext μ ε (b + (n : ℝ)) := by
      intro n; induction n with
      | zero => intro a b _ _ h; simpa using h
      | succ n ih =>
        intro a b ha hb h
        have hn := ih a b ⟨ha.1, by push_cast at ha; linarith only [ha.2]⟩ ⟨hb.1, by push_cast at hb; linarith only [hb.2]⟩ h
        have hst_a := K.γ_ext_step hμ hε (s := a + (n : ℝ)) ⟨by linarith only [ha.1, show (0 : ℝ) ≤ n from Nat.cast_nonneg n], by push_cast at ha; linarith only [ha.2]⟩
        have hst_b := K.γ_ext_step hμ hε (s := b + (n : ℝ)) ⟨by linarith only [hb.1, show (0 : ℝ) ≤ n from Nat.cast_nonneg n], by push_cast at hb; linarith only [hb.2]⟩
        rw [show a + ((n + 1 : ℕ) : ℝ) = a + (n : ℝ) + 1 by push_cast; ring,
            show b + ((n + 1 : ℕ) : ℝ) = b + (n : ℝ) + 1 by push_cast; ring, ← hst_a, ← hst_b, hn]
    have hγ0_at : ∀ τ ∈ Ico (0 : ℝ) 1, K.γ_ext μ ε τ = K.γ0 μ ε τ := fun τ hτ => by
      have hfl : ⌊τ⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; exact hτ.1, by push_cast; linarith only [hτ.2]⟩
      dsimp only [CurveCtx.γ_ext]; simp [hfl]
    have hM5 : (5 : ℝ) ≤ (K.m_out μ ε : ℝ) := by have := K.band_arith hμ hε; exact_mod_cast (by omega : 5 ≤ K.m_out μ ε)
    have hγ1_x : ∀ τ ∈ Ico (0 : ℝ) 1, (K.γ_ext μ ε (τ + 1)).1 = Real.sqrt ε * S.C.p_step μ (Real.sqrt ε) (K.φ μ ε τ) :=
      fun τ hτ => by
        have hst := K.γ_ext_step hμ hε (s := τ) ⟨by linarith only [hτ.1, hM5], by linarith only [hτ.2, hM5]⟩
        have hsc := S.C.step_curve μ hμc (Real.sqrt ε) hh (K.φ μ ε τ)
          ⟨by linarith only [(hφ.2.2.2.2.2.1 τ ⟨hτ.1, hτ.2.le⟩).1, S.hR₀], by linarith only [(hφ.2.2.2.2.2.1 τ ⟨hτ.1, hτ.2.le⟩).2.trans (min_le_right _ _), S.hR₀]⟩
        rw [Real.sq_sqrt hε.1.le] at hsc
        rw [← hst, hγ0_at τ hτ, CurveCtx.γ0, CurveCtx.stepFwd, hsc]
        simp [S.C.curve_eq, fromHeight]
    have hstrict_x : ∀ τ₁ τ₂, τ₁ ∈ Ico (0 : ℝ) 1 → τ₂ ∈ Ico (0 : ℝ) 1 →
        (K.γ_ext μ ε τ₁).1 < (K.γ_ext μ ε (τ₂ + 1)).1 := fun τ₁ τ₂ h1 h2 => by
      rw [hγ0_at τ₁ h1, hγ1_x τ₂ h2]
      have hmono_p : StrictMonoOn (S.C.p_step μ (Real.sqrt ε)) (Icc (-R₀ - 1) (R₀ + 1)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          ((S.C.p_step_cd μ hμc (Real.sqrt ε) hh).continuousOn.mono fun x hx => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)
          (fun x hx => by
            rw [interior_Icc] at hx
            have := (S.C.p_step_deriv μ hμc (Real.sqrt ε) hh x ⟨hx.1.le, hx.2.le⟩).1
            linarith only [this])
      have hp_le : K.φ μ ε 1 ≤ S.C.p_step μ (Real.sqrt ε) (K.φ μ ε τ₂) := by
        rw [hφ.2.1]
        exact hmono_p.monotoneOn ⟨by linarith only [S.hR₀], by linarith only [S.hR₀]⟩
          ⟨by linarith only [(hφ.2.2.2.2.2.1 τ₂ ⟨h2.1, h2.2.le⟩).1, S.hR₀],
           by linarith only [(hφ.2.2.2.2.2.1 τ₂ ⟨h2.1, h2.2.le⟩).2.trans (min_le_right _ _)]⟩
          (hφ.2.2.2.2.2.1 τ₂ ⟨h2.1, h2.2.le⟩).1
      have hφ_lt : K.φ μ ε τ₁ < K.φ μ ε 1 := hφ.2.2.2.1 ⟨h1.1, h1.2.le⟩ ⟨zero_le_one, le_rfl⟩ h1.2
      simp only [CurveCtx.γ0, S.C.curve_eq, fromHeight]
      exact mul_lt_mul_of_pos_left (hφ_lt.trans_le hp_le) hh.1
    by_cases hkeq : k₁ = k₂
    · have hk_eq_r : (k₁ : ℝ) = (k₂ : ℝ) := by exact_mod_cast hkeq
      have hτ_lt : τ₁ < τ₂ := by dsimp only [τ₁, τ₂]; linarith only [hlt, hk_eq_r]
      by_cases hkn : 0 ≤ k₁
      · have hk_r : (k₁.toNat : ℝ) = (k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hkn
        have h0 := hinv_iter k₁.toNat τ₁ τ₂
          ⟨by linarith only [hτ₁.1, hM5], by dsimp [τ₁]; linarith only [hs₂.2, hk_r, hlt]⟩
          ⟨by linarith only [hτ₂.1, hM5], by dsimp [τ₂]; linarith only [hs₂.2, hk_r, hk_eq_r]⟩
          (by rw [show τ₁ + (k₁.toNat : ℝ) = s₁ by dsimp [τ₁]; linarith only [hk_r],
                  show τ₂ + (k₁.toNat : ℝ) = s₂ by dsimp [τ₂]; linarith only [hk_r, hk_eq_r]]; exact heq)
        rw [hγ0_at τ₁ hτ₁, hγ0_at τ₂ hτ₂] at h0
        exact hτ_lt.ne (hγ0_inj τ₁ τ₂ ⟨hτ₁.1, hτ₁.2.le⟩ ⟨hτ₂.1, hτ₂.2.le⟩ h0)
      · have hk_r : ((-k₁).toNat : ℝ) = -(k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -k₁)
        have h0 := hfwd_iter (-k₁).toNat s₁ s₂
          ⟨hs₁.1, by dsimp [τ₁] at hτ₁; linarith only [hτ₁.2, hM5, hk_r]⟩
          ⟨hs₂.1, by dsimp [τ₂] at hτ₂; linarith only [hτ₂.2, hM5, hk_r, hk_eq_r]⟩
          heq
        rw [show s₁ + ((-k₁).toNat : ℝ) = τ₁ by dsimp [τ₁]; linarith only [hk_r],
            show s₂ + ((-k₁).toNat : ℝ) = τ₂ by dsimp [τ₂]; linarith only [hk_r, hk_eq_r],
            hγ0_at τ₁ hτ₁, hγ0_at τ₂ hτ₂] at h0
        exact hτ_lt.ne (hγ0_inj τ₁ τ₂ ⟨hτ₁.1, hτ₁.2.le⟩ ⟨hτ₂.1, hτ₂.2.le⟩ h0)
    · have hk_lt : k₁ < k₂ := lt_of_le_of_ne hk_le hkeq
      by_cases hk1_nn : 0 ≤ k₁
      · set m := (k₂ - k₁).toNat
        have hm_pos : 1 ≤ m := by omega
        have hk_r : (k₁.toNat : ℝ) = (k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk1_nn
        have hm_r : (m : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k₂ - k₁)
        have h0 := hinv_iter k₁.toNat τ₁ (τ₂ + (m : ℝ))
          ⟨by linarith only [hτ₁.1, hM5], by dsimp [τ₁]; linarith only [hs₁.2, hk_r]⟩
          ⟨by linarith only [hτ₂.1, hM5, show (0 : ℝ) ≤ m from Nat.cast_nonneg m],
           by dsimp [τ₂]; linarith only [hs₂.2, hk_r, hm_r]⟩
          (by rw [show τ₁ + (k₁.toNat : ℝ) = s₁ by dsimp [τ₁]; linarith only [hk_r],
                  show τ₂ + (m : ℝ) + (k₁.toNat : ℝ) = s₂ by dsimp [τ₂]; linarith only [hk_r, hm_r]]; exact heq)
        have hx1 := hstrict_x τ₁ τ₂ hτ₁ hτ₂
        have hx2 := hstep_x_iter (m - 1) (τ₂ + 1)
          ⟨by linarith only [hτ₂.1, hM5], by
            have hsub_r : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_pos]; norm_num
            have hk1_r_nn : (0 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk1_nn
            dsimp [τ₂]; linarith only [hs₂.2, hm_r, hsub_r, hk1_r_nn]⟩
        have hpos_m : 0 ≤ ((m - 1 : ℕ) : ℝ) * ((15 / 16 : ℝ) * A.k_loc μ₀ * ε) := by have := K.hk0; have := hε.1; positivity
        have heq_m : τ₂ + 1 + ((m - 1 : ℕ) : ℝ) = τ₂ + (m : ℝ) := by
          have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_pos]; norm_num
          linarith only [this]
        rw [heq_m] at hx2
        have hx_eq := congrArg Prod.fst h0
        linarith only [hx1, hx2, hpos_m, hx_eq]
      · by_cases hk2_np : k₂ ≤ 0
        · set n := (-k₂).toNat
          have hn_r : (n : ℝ) = -(k₂ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -k₂)
          have h0 := hfwd_iter (n + 1) s₁ s₂
            ⟨hs₁.1, by
              have hk1_le : (k₁ : ℝ) ≤ (k₂ : ℝ) - 1 := by exact_mod_cast (by omega : k₁ ≤ k₂ - 1)
              push_cast; dsimp [τ₁] at hτ₁; linarith only [hn_r, hk1_le, hτ₁.2, hM5]⟩
            ⟨hs₂.1, by
              push_cast; dsimp [τ₂] at hτ₂; linarith only [hn_r, hτ₂.2, hM5]⟩
            heq
          set m := (k₂ - k₁ - 1).toNat
          have hm_r : (m : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) - 1 := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k₂ - k₁ - 1)
          have hx1 := hstep_x_iter m (s₁ + ((n + 1 : ℕ) : ℝ))
            ⟨by linarith only [hs₁.1, show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) from Nat.cast_nonneg (n + 1)],
             by push_cast; dsimp [τ₁] at hτ₁; linarith only [hm_r, hn_r, hτ₁.2, hM5]⟩
          have hpos_m : 0 ≤ (m : ℝ) * ((15 / 16 : ℝ) * A.k_loc μ₀ * ε) := by have := K.hk0; have := hε.1; positivity
          have heq_s1 : s₁ + ((n + 1 : ℕ) : ℝ) + (m : ℝ) = τ₁ := by push_cast; dsimp [τ₁]; linarith only [hm_r, hn_r]
          have heq_s2 : s₂ + ((n + 1 : ℕ) : ℝ) = τ₂ + 1 := by push_cast; dsimp [τ₂]; linarith only [hn_r]
          rw [heq_s1] at hx1; rw [heq_s2] at h0
          have hx2 := hstrict_x τ₁ τ₂ hτ₁ hτ₂
          have hx_eq := congrArg Prod.fst h0
          linarith only [hx1, hx2, hpos_m, hx_eq]
        · push Not at hk1_nn hk2_np
          have hdiff : (2 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by exact_mod_cast (by omega : 2 ≤ k₂ - k₁)
          have hk1_r : ((-k₁).toNat : ℝ) = -(k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -k₁)
          have hk2_r : (k₂.toNat : ℝ) = (k₂ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk2_np.le
          have hx1 := hstep_x_iter (-k₁).toNat s₁
            ⟨hs₁.1, by dsimp [τ₁] at hτ₁; linarith only [hk1_r, hτ₁.2, hM5]⟩
          have hx2 := hstep_x_iter k₂.toNat τ₂
            ⟨by linarith only [hτ₂.1, hM5], by dsimp [τ₂]; linarith only [hk2_r, hs₂.2]⟩
          rw [hk1_r, show s₁ + -(k₁ : ℝ) = τ₁ by dsimp [τ₁]; ring] at hx1
          rw [hk2_r, show τ₂ + (k₂ : ℝ) = s₂ by dsimp [τ₂]; ring] at hx2
          have hτ1_hi : (K.γ_ext μ ε τ₁).1 ≤ Real.sqrt ε * S.C.p_step μ (Real.sqrt ε) 0 := by
            rw [hγ0_at τ₁ hτ₁, CurveCtx.γ0, S.C.curve_eq, fromHeight]
            exact mul_le_mul_of_nonneg_left (hφ.2.1 ▸ hφ.2.2.2.1.monotoneOn ⟨hτ₁.1, hτ₁.2.le⟩ ⟨zero_le_one, le_rfl⟩ hτ₁.2.le) hh.1.le
          have hτ2_lo : 0 ≤ (K.γ_ext μ ε τ₂).1 := by
            rw [hγ0_at τ₂ hτ₂, CurveCtx.γ0, S.C.curve_eq, fromHeight]
            exact mul_nonneg hh.1.le (hφ.2.2.2.2.2.1 τ₂ ⟨hτ₂.1, hτ₂.2.le⟩).1
          have hp0_hi : Real.sqrt ε * S.C.p_step μ (Real.sqrt ε) 0 ≤ (5 / 4 : ℝ) * A.k_loc μ₀ * ε := by
            have hmul := mul_le_mul_of_nonneg_left hp0.2.1 hh.1.le
            calc Real.sqrt ε * S.C.p_step μ (Real.sqrt ε) 0
                ≤ Real.sqrt ε * ((5 / 4 : ℝ) * A.k_loc μ₀ * Real.sqrt ε) := hmul
              _ = (5 / 4 : ℝ) * A.k_loc μ₀ * (Real.sqrt ε * Real.sqrt ε) := by ring
              _ = (5 / 4 : ℝ) * A.k_loc μ₀ * ε := by rw [Real.mul_self_sqrt hε.1.le]
          have hx_eq := congrArg Prod.fst heq
          have hsum_ge : (2 : ℝ) ≤ -(k₁ : ℝ) + (k₂ : ℝ) := by linarith only [hdiff]
          have hke : 0 < A.k_loc μ₀ * ε := mul_pos K.hk0 hε.1
          have hadd : (-(k₁ : ℝ) + (k₂ : ℝ)) * ((15 / 16 : ℝ) * (A.k_loc μ₀ * ε)) ≤ (5 / 4 : ℝ) * (A.k_loc μ₀ * ε) := by
            linarith only [hx1, hx2, hτ1_hi, hτ2_lo, hp0_hi, hx_eq]
          nlinarith only [hadd, hsum_ge, hke]
  intro s₁ hs₁ s₂ hs₂ heq
  rcases lt_trichotomy s₁ s₂ with hlt | he | hgt
  · exact absurd heq (hnot_lt s₁ s₂ hs₁ hs₂ hlt)
  · exact he
  · exact absurd heq.symm (hnot_lt s₂ s₁ hs₂ hs₁ hgt)

private lemma CurveCtx.γ_ext_central_of_r (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {r : ℝ} (hr : r ∈ Icc (-R₀) R₀) :
    ∃ s ∈ Ioo (-(K.n_in μ ε : ℝ) + 1) ((K.n_in μ ε : ℝ) - 1),
      K.γ_ext μ ε s = S.C.curve μ (Real.sqrt ε) r := by
  have hμc := ball_subset_ball (K.hδ_le.trans S.hδ_le) hμ
  have hμo := ball_subset_ball K.hδ_le hμ
  have hεo : ε ∈ Ioo 0 S.ε_out := ⟨hε.1, hε.2.trans_le K.hε_le⟩
  have hh := K.hh_c hε
  have hh_le := K.hh_le hε
  have hφ := K.φ_props hμ hε
  have hk := abs_le.mp (K.hk_bd μ hμ)
  have hCp : S.C.C_p * Real.sqrt ε ≤ A.k_loc μ₀ / 8 :=
    (mul_le_mul_of_nonneg_left hh_le S.C.hC_p.le).trans K.hsmall_Cp
  set h := Real.sqrt ε
  set p := S.C.p_step μ h
  set δ_lo := (3 / 4 : ℝ) * A.k_loc μ₀ * h
  set δ_hi := (5 / 4 : ℝ) * A.k_loc μ₀ * h
  have hδ_lo : 0 < δ_lo := by have := K.hk0; have := hh.1; positivity
  have hδ_hi_half : δ_hi ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hh_le (by have := K.hk0; positivity : 0 ≤ 3 * A.k_loc μ₀)
    dsimp only [δ_hi]; linarith only [this, K.hsmall_R.trans (min_le_left _ _), mul_nonneg K.hk0.le hh.1.le]
  have hp_cont : ContinuousOn p (Icc (-R₀ - 1) (R₀ + 1)) :=
    (S.C.p_step_cd μ hμc h hh).continuousOn.mono fun x hx => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hp_lo : ∀ x ∈ Icc (-R₀ - 1) (R₀ + 1), x + δ_lo ≤ p x := fun x hx => by
    have hb := abs_le.mp (S.C.p_step_bd μ hμc h hh x hx)
    dsimp only [δ_lo]; nlinarith only [hb.1, hk.1, hCp, hh.1]
  have hp_hi : ∀ x ∈ Icc (-R₀ - 1) (R₀ + 1), p x ≤ x + δ_hi := fun x hx => by
    have hb := abs_le.mp (S.C.p_step_bd μ hμc h hh x hx)
    dsimp only [δ_hi]; nlinarith only [hb.2, hk.2, hCp, hh.1]
  have hp_mono : StrictMonoOn p (Icc (-R₀ - 1) (R₀ + 1)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hp_cont
      (fun x hx => by rw [interior_Icc] at hx; linarith only [(S.C.p_step_deriv μ hμc h hh x ⟨hx.1.le, hx.2.le⟩).1])
  have hR0_le_Rbig : R₀ ≤ S.C.R_big := by
    have := (S.C.iter_R_box μ hμc h hh R₀ ⟨by linarith only [S.hR₀], by linarith only [S.hR₀]⟩ _
      (S.C.ZM_mem μ hμc h hh R₀ ⟨by linarith only [S.hR₀], by linarith only [S.hR₀]⟩) 0 (Nat.zero_le _)).1
    simpa only [Function.iterate_zero_apply, abs_of_pos S.hR₀] using this
  have hba := K.band_arith hμ hε
  have hk_lt_Nin : ∀ k : ℕ, (k : ℝ) * δ_lo ≤ R₀ + δ_hi → (k : ℝ) + 2 < (K.n_in μ ε : ℝ) := by
    intro k hk_bd
    have hR0_h : h * R₀ ≤ S.d_in / 16 :=
      (mul_le_mul_of_nonneg_left hR0_le_Rbig hh.1.le).trans
        ((mul_le_mul_of_nonneg_right hh_le S.C.hR_big.le).trans K.hsmall_Rbig)
    have hst : A.k_loc μ₀ * ε ≤ S.d_in / 128 :=
      (mul_le_mul_of_nonneg_left hε.2.le K.hk0.le).trans K.hsmall_step
    have hsq : h * h = ε := Real.mul_self_sqrt hε.1.le
    have h1 : ((k : ℝ) + 2) * ((3 / 4 : ℝ) * A.k_loc μ₀ * ε) ≤ S.d_in / 16 + (11 / 4 : ℝ) * A.k_loc μ₀ * ε := by
      have hm := mul_le_mul_of_nonneg_left hk_bd hh.1.le
      have hheq : h * ((k : ℝ) * δ_lo) = (k : ℝ) * ((3 / 4 : ℝ) * A.k_loc μ₀ * ε) := by
        dsimp only [δ_lo]; rw [show h * ((k : ℝ) * ((3 / 4 : ℝ) * A.k_loc μ₀ * h)) = (k : ℝ) * ((3 / 4 : ℝ) * A.k_loc μ₀ * (h * h)) by ring, hsq]
      have hhi_eq : h * δ_hi = (5 / 4 : ℝ) * A.k_loc μ₀ * ε := by
        dsimp only [δ_hi]; rw [show h * ((5 / 4 : ℝ) * A.k_loc μ₀ * h) = (5 / 4 : ℝ) * A.k_loc μ₀ * (h * h) by ring, hsq]
      linarith only [hm, hheq, hhi_eq, hR0_h, mul_nonneg K.hk0.le hε.1.le]
    have h2 : (K.n_in μ ε : ℝ) * ((3 / 4 : ℝ) * A.k_loc μ₀ * ε) ≥ (17 / 20 : ℝ) * S.d_in := by
      have hN1_le : (K.N1 ε : ℝ) ≤ (K.n_in μ ε : ℝ) := by
        dsimp only [CurveCtx.n_in]; push_cast
        linarith only [show (0 : ℝ) ≤ (S.C.N_step μ h : ℝ) from Nat.cast_nonneg _]
      have hm := mul_le_mul_of_nonneg_right hN1_le (by have := K.hk0; have := hε.1; positivity : 0 ≤ (3 / 4 : ℝ) * A.k_loc μ₀ * ε)
      linarith only [hm, hba.2.2.2.2, mul_nonneg K.hk0.le hε.1.le]
    have hlt_mul : ((k : ℝ) + 2) * ((3 / 4 : ℝ) * A.k_loc μ₀ * ε) < (K.n_in μ ε : ℝ) * ((3 / 4 : ℝ) * A.k_loc μ₀ * ε) := by
      linarith only [h1, h2, hst, K.hd_in]
    exact lt_of_mul_lt_mul_right hlt_mul (by have := K.hk0; have := hε.1; positivity)
  have hcurve_win : ∀ x ∈ Icc (-R₀) R₀,
      S.C.curve μ h x ∈ (A.a μ).s.box ∧
      toHeight (A.a μ) ε (S.C.curve μ h x) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) S.r_win :=
    fun x hx => by
      have hc := K.central_iter_L hμ hε hx 0 (Nat.zero_le _)
      have hbox := (S.hsheet_L μ hμo ε hεo).2.1 hc.2.2.1
      have h0 : S.C.curve μ h x = fromHeight (A.a μ) ε (scaleH h (x, S.C.Z_star μ h x, S.C.M_star μ h x)) := by
        simpa only [Function.iterate_zero_apply] using hc.1
      refine ⟨h0 ▸ hbox, ?_⟩
      rw [h0, toHeight_fromHeight (A.a μ) hε.1.ne']
      simpa only [Function.iterate_zero_apply] using hc.2.1
  have hinv_curve : ∀ x ∈ Icc (-R₀) R₀, p x ∈ Icc (-R₀) R₀ →
      K.stepInvH μ ε (S.C.curve μ h (p x)) = S.C.curve μ h x := fun x hx hpx => by
    have hst := S.C.step_curve μ hμc h hh x ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    rw [Real.sq_sqrt hε.1.le] at hst
    have hw := hcurve_win x hx
    have hwp := hcurve_win (p x) hpx
    have hb := K.stepInvH_stepFwd hμ hε hw.1 hw.2 (by dsimp only [CurveCtx.stepFwd]; rw [hst]; exact hwp.2)
    dsimp only [CurveCtx.stepFwd] at hb; rwa [hst] at hb
  have hinv_curve_ext : ∀ x ∈ Icc (-R₀ - 1) (R₀ + 1),
      K.γ_ext μ ε 0 = S.C.curve μ h 0 → True := fun _ _ _ => trivial
  clear hinv_curve_ext
  have hγ_step_fwd : ∀ (k : ℕ) (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 → (k : ℝ) ≤ (K.m_out μ ε : ℝ) →
      K.γ_ext μ ε ((k : ℝ) + τ) = (K.stepFwd μ ε)^[k] (K.γ0 μ ε τ) := by
    intro k τ hτ hk_le
    by_cases hτ1 : τ < 1
    · have hfl : ⌊(k : ℝ) + τ⌋ = (k : ℤ) := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [hτ.1], by push_cast; linarith only [hτ1]⟩
      dsimp only [CurveCtx.γ_ext]; simp [hfl]
    · have hτ_eq : τ = 1 := le_antisymm hτ.2 (not_lt.mp hτ1)
      subst hτ_eq
      have hfl : ⌊(k : ℝ) + 1⌋ = ((k + 1 : ℕ) : ℤ) := by
        rw [show (k : ℝ) + 1 = (((k + 1 : ℕ) : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
      dsimp only [CurveCtx.γ_ext]
      rw [hfl]
      simp only [show (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) by omega, ↓reduceIte, Int.toNat_natCast,
        show (k : ℝ) + 1 - (((k + 1 : ℕ) : ℤ) : ℝ) = 0 by push_cast; ring]
      rw [Function.iterate_succ_apply]
      congr 1; dsimp only [CurveCtx.γ0]
      rw [hφ.1, hφ.2.1, CurveCtx.stepFwd]
      have hsc := S.C.step_curve μ hμc h hh 0 ⟨by linarith only [S.hR₀], by linarith only [S.hR₀]⟩
      rw [Real.sq_sqrt hε.1.le] at hsc; exact hsc
  have hnin2 : (2 : ℝ) ≤ (K.n_in μ ε : ℝ) := by exact_mod_cast hba.1
  have hmn3 : (K.n_in μ ε : ℝ) + 3 ≤ (K.m_out μ ε : ℝ) := by exact_mod_cast hba.2.1
  by_cases hr_nn : 0 ≤ r
  · -- Forward walk from `0` to `r` via `p`.
    have hfwd : ∀ (B : ℕ) (k : ℕ),
        p^[k] 0 ∈ Icc (0 : ℝ) r →
        (k : ℝ) * δ_lo ≤ p^[k] 0 →
        ContinuousOn (fun τ => p^[k] (K.φ μ ε τ)) (Icc 0 1) →
        (∀ τ ∈ Icc (0 : ℝ) 1, p^[k] (K.φ μ ε τ) ∈ Icc (p^[k] 0) (p^[k + 1] 0)) →
        (∀ τ ∈ Icc (0 : ℝ) 1, (K.stepFwd μ ε)^[k] (K.γ0 μ ε τ) = S.C.curve μ h (p^[k] (K.φ μ ε τ))) →
        r - p^[k] 0 ≤ (B : ℝ) * δ_lo →
        ∃ s ∈ Ioo (-(K.n_in μ ε : ℝ) + 1) ((K.n_in μ ε : ℝ) - 1), K.γ_ext μ ε s = S.C.curve μ h r := by
      intro B; induction B with
      | zero =>
        intro k hx hkd hcont hseg heq hB
        simp only [Nat.cast_zero, zero_mul] at hB
        have hxr : p^[k] 0 = r := le_antisymm hx.2 (by linarith only [hB])
        have hk_n := hk_lt_Nin k (by linarith only [hkd, hx.2, hr.2, show 0 < δ_hi by have := K.hk0; have := hh.1; positivity])
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        refine ⟨(k : ℝ), ⟨by linarith only [hk_nn, hnin2], by linarith only [hk_n]⟩, ?_⟩
        have h := hγ_step_fwd k 0 ⟨le_rfl, zero_le_one⟩ (by linarith only [hk_n, hmn3])
        rw [add_zero] at h; rw [h, heq 0 ⟨le_rfl, zero_le_one⟩, hφ.1, hxr]
      | succ B ih =>
        intro k hx hkd hcont hseg heq hB
        have hx_lo : p^[k] 0 + δ_lo ≤ p^[k + 1] 0 := by
          rw [Function.iterate_succ_apply']
          exact hp_lo _ ⟨by linarith only [hx.1, S.hR₀], by linarith only [hx.2, hr.2]⟩
        have hx_hi : p^[k + 1] 0 ≤ p^[k] 0 + δ_hi := by
          rw [Function.iterate_succ_apply']
          exact hp_hi _ ⟨by linarith only [hx.1, S.hR₀], by linarith only [hx.2, hr.2]⟩
        by_cases hreach : r ≤ p^[k + 1] 0
        · have h0_v : p^[k] (K.φ μ ε 0) = p^[k] 0 := by rw [hφ.1]
          have h1_v : p^[k] (K.φ μ ε 1) = p^[k + 1] 0 := by
            rw [hφ.2.1, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
          obtain ⟨τ, hτ, hτ_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont
            (show r ∈ Icc ((fun τ => p^[k] (K.φ μ ε τ)) 0) ((fun τ => p^[k] (K.φ μ ε τ)) 1) from
              ⟨by dsimp only; rw [h0_v]; exact hx.2, by dsimp only; rw [h1_v]; exact hreach⟩)
          have hk_n := hk_lt_Nin k (by linarith only [hkd, hx.2, hr.2, show 0 < δ_hi by have := K.hk0; have := hh.1; positivity])
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          refine ⟨(k : ℝ) + τ, ⟨by linarith only [hτ.1, hk_nn, hnin2], by linarith only [hτ.2, hk_n]⟩, ?_⟩
          rw [hγ_step_fwd k τ hτ (by linarith only [hk_n, hmn3]), heq τ hτ]
          exact congrArg (S.C.curve μ h) hτ_eq
        · push Not at hreach
          have hsub : ∀ τ ∈ Icc (0 : ℝ) 1, p^[k] (K.φ μ ε τ) ∈ Icc (-R₀ - 1) (R₀ + 1) := fun τ hτ =>
            ⟨by linarith only [(hseg τ hτ).1, hx.1, S.hR₀], by linarith only [(hseg τ hτ).2, hreach, hr.2]⟩
          have hseg' : ∀ τ ∈ Icc (0 : ℝ) 1, p^[k + 1] (K.φ μ ε τ) ∈ Icc (p^[k + 1] 0) (p^[k + 2] 0) := fun τ hτ => by
            have hseg2 : p^[k] (K.φ μ ε τ) ≤ p^[k + 1] 0 := (hseg τ hτ).2
            rw [Function.iterate_succ_apply' (f := p) (n := k) (K.φ μ ε τ),
                Function.iterate_succ_apply' (f := p) (n := k + 1) 0,
                Function.iterate_succ_apply' (f := p) (n := k) 0]
            have hpk1_mem : p^[k + 1] 0 ∈ Icc (-R₀ - 1) (R₀ + 1) :=
              ⟨by linarith only [hx.1, hx_lo, hδ_lo, S.hR₀], by linarith only [hreach, hr.2]⟩
            exact ⟨hp_mono.monotoneOn ⟨by linarith only [hx.1, S.hR₀], by linarith only [hx.2, hr.2]⟩ (hsub τ hτ) (hseg τ hτ).1,
                   hp_mono.monotoneOn (hsub τ hτ) (by rwa [← Function.iterate_succ_apply' (f := p) (n := k) 0])
                     (by rwa [← Function.iterate_succ_apply' (f := p) (n := k) 0])⟩
          have hcont' : ContinuousOn (fun τ => p^[k + 1] (K.φ μ ε τ)) (Icc 0 1) := by
            have heq_f : (fun τ => p^[k + 1] (K.φ μ ε τ)) = fun τ => p (p^[k] (K.φ μ ε τ)) :=
              funext fun τ => Function.iterate_succ_apply' p k _
            rw [heq_f]; exact hp_cont.comp hcont hsub
          have heq' : ∀ τ ∈ Icc (0 : ℝ) 1, (K.stepFwd μ ε)^[k + 1] (K.γ0 μ ε τ) = S.C.curve μ h (p^[k + 1] (K.φ μ ε τ)) := fun τ hτ => by
            have hst := S.C.step_curve μ hμc h hh _ (hsub τ hτ)
            rw [Real.sq_sqrt hε.1.le] at hst
            rw [Function.iterate_succ_apply', heq τ hτ, CurveCtx.stepFwd, Function.iterate_succ_apply', hst]
          exact ih (k + 1) ⟨by linarith only [hx.1, hx_lo, hδ_lo], hreach.le⟩
            (by push_cast; linarith only [hkd, hx_lo]) hcont' hseg' heq'
            (by push_cast at hB; linarith only [hB, hx_lo])
    let B₀ := Nat.ceil (r / δ_lo)
    have hB₀ : r - 0 ≤ (B₀ : ℝ) * δ_lo := by rw [sub_zero]; exact (div_le_iff₀ hδ_lo).mp (Nat.le_ceil _)
    have hseg0 : ∀ τ ∈ Icc (0 : ℝ) 1, K.φ μ ε τ ∈ Icc 0 (p 0) := fun τ hτ =>
      ⟨(hφ.2.2.2.2.2.1 τ hτ).1, hφ.2.1 ▸ hφ.2.2.2.1.monotoneOn hτ ⟨zero_le_one, le_rfl⟩ hτ.2⟩
    exact hfwd B₀ 0 ⟨le_rfl, hr_nn⟩ (by simp) hφ.2.2.2.2.2.2.continuous.continuousOn hseg0 (fun _ _ => rfl) hB₀
  · -- Backward walk from `0` to `r` via IVT-defined preimages of `p`.
    push Not at hr_nn
    have hpre : ∀ x ∈ Icc r 0, ∃ x' ∈ Icc (x - δ_hi) (x - δ_lo), p x' = x := fun x hx => by
      have ha_mem : x - δ_hi ∈ Icc (-R₀ - 1) (R₀ + 1) := ⟨by linarith only [hx.1, hr.1, hδ_hi_half], by linarith only [hx.2, S.hR₀, show 0 < δ_hi by have := K.hk0; have := hh.1; positivity]⟩
      have hb_mem : x - δ_lo ∈ Icc (-R₀ - 1) (R₀ + 1) := ⟨by linarith only [hx.1, hr.1, hδ_hi_half, (by dsimp [δ_lo, δ_hi]; linarith only [mul_pos K.hk0 hh.1] : δ_lo ≤ δ_hi)], by linarith only [hx.2, S.hR₀, hδ_lo]⟩
      have hpa : p (x - δ_hi) ≤ x := by linarith only [hp_hi (x - δ_hi) ha_mem]
      have hpb : x ≤ p (x - δ_lo) := by linarith only [hp_lo (x - δ_lo) hb_mem]
      have hsub : Icc (x - δ_hi) (x - δ_lo) ⊆ Icc (-R₀ - 1) (R₀ + 1) := fun t ht =>
        ⟨by linarith only [ht.1, ha_mem.1], by linarith only [ht.2, hb_mem.2]⟩
      have hle_ab : x - δ_hi ≤ x - δ_lo := by have := hk.1; have := hk.2; dsimp [δ_lo, δ_hi]; linarith only [mul_pos K.hk0 hh.1]
      exact intermediate_value_Icc hle_ab (hp_cont.mono hsub) ⟨hpa, hpb⟩
    have hinv_s : ∀ (k : ℕ) (x : ℝ), x ∈ Icc r 0 → (k : ℝ) ≤ (K.m_out μ ε : ℝ) →
        K.γ_ext μ ε (-(k : ℝ)) = S.C.curve μ h x →
        p^[k] x = 0 →
        (∀ i ≤ k, p^[i] x ∈ Icc x 0) →
        ∀ B : ℕ, x - r ≤ (B : ℝ) * δ_lo → (k : ℝ) * δ_lo ≤ -x →
        ∃ s ∈ Ioo (-(K.n_in μ ε : ℝ) + 1) ((K.n_in μ ε : ℝ) - 1), K.γ_ext μ ε s = S.C.curve μ h r := by
      intro k x hx hk_m hγk hpk0 hall_x B; induction B generalizing k x with
      | zero =>
        intro hB hkd
        simp only [Nat.cast_zero, zero_mul] at hB
        have hxr : x = r := le_antisymm (by linarith only [hB]) hx.1
        have hk_n := hk_lt_Nin k (by linarith only [hkd, hx.1, hr.1, show 0 < δ_hi by have := K.hk0; have := hh.1; positivity])
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        refine ⟨-(k : ℝ), ⟨by linarith only [hk_n], by linarith only [hk_nn, hnin2]⟩, by rwa [hxr] at hγk⟩
      | succ B ih =>
        intro hB hkd
        obtain ⟨x', hx', hpx'⟩ := hpre x hx
        have hx'_mem : x' ∈ Icc (-R₀ - 1) (R₀ + 1) := ⟨by linarith only [hx'.1, hx.1, hr.1, hδ_hi_half], by linarith only [hx'.2, hx.2, S.hR₀, hδ_lo]⟩
        have hpk1_0 : p^[k + 1] x' = 0 := by rw [Function.iterate_succ_apply, hpx', hpk0]
        have hall_x' : ∀ i ≤ k + 1, p^[i] x' ∈ Icc x' 0 := fun i hi => by
          cases i with
          | zero => dsimp only [Function.iterate_zero_apply]; exact ⟨le_rfl, by linarith only [hx'.2, hx.2, hδ_lo]⟩
          | succ i =>
            rw [Function.iterate_succ_apply, hpx']
            have h1 := hall_x i (by omega)
            exact ⟨by linarith only [h1.1, hx'.2, hδ_lo], h1.2⟩
        have hk_n := hk_lt_Nin k (by linarith only [hkd, hx.1, hr.1, show 0 < δ_hi by have := K.hk0; have := hh.1; positivity])
        have hstep_x' : K.γ_ext μ ε (-((k + 1 : ℕ) : ℝ)) = S.C.curve μ h x' := by
          have hlo_m : -(K.m_out μ ε : ℝ) - 1 ≤ -((k + 1 : ℕ) : ℝ) := by
            push_cast; linarith only [hk_n, hmn3]
          have hhi_m : -((k + 1 : ℕ) : ℝ) ≤ (K.m_out μ ε : ℝ) := by
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            push_cast; linarith only [hk_nn, hmn3, hnin2]
          have hst := K.γ_ext_step hμ hε (s := -((k + 1 : ℕ) : ℝ)) ⟨hlo_m, hhi_m⟩
          rw [show -((k + 1 : ℕ) : ℝ) + 1 = -(k : ℝ) by push_cast; ring, hγk] at hst
          have hsc := S.C.step_curve μ hμc h hh x' hx'_mem
          rw [Real.sq_sqrt hε.1.le] at hsc
          change (A.a μ).s.step ε (S.C.curve μ h x') = S.C.curve μ h (p x') at hsc
          rw [hpx'] at hsc
          have hb1 := (K.γ_ext_in_box_win hμ hε (s := -((k + 1 : ℕ) : ℝ)) ⟨hlo_m, by linarith only [hhi_m]⟩).1
          have hb2 : S.C.curve μ h x' ∈ (A.a μ).s.box := by
            have := S.C.iter_L_box μ hμc h hh x' ⟨by linarith only [hx'_mem.1], by linarith only [hx'_mem.2]⟩ _
              (S.C.ZM_mem μ hμc h hh x' ⟨by linarith only [hx'_mem.1], by linarith only [hx'_mem.2]⟩) 0 (Nat.zero_le _)
            rw [A.box_eq μ (ball_subset_ball (K.hδ_le.trans S.hδ_a) hμ)]
            simpa only [Function.iterate_zero_apply, S.C.curve_eq, scaleH] using this.2.2.2.2
          exact S.hstep_inj μ hμo ε ⟨hε.1.le, hε.2.trans_le K.hε_le⟩ hb1 hb2 (hst.trans hsc.symm)
        by_cases hreach : x' ≤ r
        · -- `r ∈ [x', x]` ⇒ `p^[k + 1] r ∈ [0, p 0] = [φ 0, φ 1]`, pick `τ ∈ [0, 1]` and cancel `stepFwd^[k + 1]`!
          have hbrack : ∀ i ≤ k + 1, p^[i] r ∈ Icc (p^[i] x') (p^[i] x) := fun i hi => by
            induction i with
            | zero => exact ⟨hreach, hx.1⟩
            | succ i ihi =>
              have hprev := ihi (by omega)
              have hlo_i := hall_x' i (by omega)
              have hhi_i := hall_x i (by omega)
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
              have hm1 : p^[i] x' ∈ Icc (-R₀ - 1) (R₀ + 1) := ⟨by linarith only [hlo_i.1, hx'_mem.1], by linarith only [hlo_i.2, S.hR₀]⟩
              have hm2 : p^[i] x ∈ Icc (-R₀ - 1) (R₀ + 1) := ⟨by linarith only [hhi_i.1, hx.1, hr.1], by linarith only [hhi_i.2, S.hR₀]⟩
              have hmr : p^[i] r ∈ Icc (-R₀ - 1) (R₀ + 1) := ⟨by linarith only [hprev.1, hm1.1], by linarith only [hprev.2, hm2.2]⟩
              exact ⟨hp_mono.monotoneOn hm1 hmr hprev.1, hp_mono.monotoneOn hmr hm2 hprev.2⟩
          have hpr_box : ∀ i ≤ k + 1, p^[i] r ∈ Icc (-R₀ - 1) (R₀ + 1) := fun i hi => by
            have hb := hbrack i hi
            have hlo_i := hall_x' i hi
            have hhi_i : p^[i] x ≤ p 0 := by
              cases i with
              | zero => exact hx.2.trans (by linarith only [hp_lo 0 ⟨by linarith only [S.hR₀], by linarith only [S.hR₀]⟩, hδ_lo])
              | succ i =>
                have := hall_x i (by omega)
                rw [Function.iterate_succ_apply']
                exact hp_mono.monotoneOn ⟨by linarith only [this.1, hx.1, hr.1], by linarith only [this.2, S.hR₀]⟩
                  ⟨by linarith only [S.hR₀], by linarith only [S.hR₀]⟩ this.2
            exact ⟨by linarith only [hb.1, hlo_i.1, hx'_mem.1], by linarith only [hb.2, hhi_i, (hφ.2.2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩).2.trans (min_le_right _ _), hφ.2.1]⟩
          have hpr_01 : p^[k + 1] r ∈ Icc (K.φ μ ε 0) (K.φ μ ε 1) := by
            have hb := hbrack (k + 1) le_rfl
            have hlo : 0 ≤ p^[k + 1] r := by have := hb.1; rwa [hpk1_0] at this
            have hhi : p^[k + 1] r ≤ p 0 := by
              have := hb.2; rwa [Function.iterate_succ_apply' (f := p) (n := k) x, hpk0] at this
            rw [hφ.1, hφ.2.1]; exact ⟨hlo, hhi⟩
          obtain ⟨τ, hτ, hτ_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
            hφ.2.2.2.2.2.2.continuous.continuousOn hpr_01
          have hfwd_c : (K.stepFwd μ ε)^[k + 1] (S.C.curve μ h r) = S.C.curve μ h (p^[k + 1] r) := by
            have : ∀ j ≤ k + 1, (K.stepFwd μ ε)^[j] (S.C.curve μ h r) = S.C.curve μ h (p^[j] r) := by
              intro j hj; induction j with
              | zero => simp
              | succ j ihj =>
                have hst := S.C.step_curve μ hμc h hh (p^[j] r) (hpr_box j (by omega))
                rw [Real.sq_sqrt hε.1.le] at hst
                rw [Function.iterate_succ_apply', ihj (by omega), CurveCtx.stepFwd, hst, Function.iterate_succ_apply']
            exact this (k + 1) le_rfl
          have hlo_m : -(K.m_out μ ε : ℝ) - 1 ≤ -((k + 1 : ℕ) : ℝ) := by
            have := hba.2.1; push_cast; linarith only [hk_n, (by exact_mod_cast this : (K.n_in μ ε : ℝ) + 3 ≤ (K.m_out μ ε : ℝ))]
          have hfwd_γ : (K.stepFwd μ ε)^[k + 1] (K.γ_ext μ ε (-((k + 1 : ℕ) : ℝ) + τ)) = K.γ_ext μ ε τ := by
            have : ∀ j ≤ k + 1, (K.stepFwd μ ε)^[j] (K.γ_ext μ ε (-((k + 1 : ℕ) : ℝ) + τ)) =
                K.γ_ext μ ε (-((k + 1 : ℕ) : ℝ) + τ + (j : ℝ)) := by
              intro j hj; induction j with
              | zero => simp
              | succ j ihj =>
                have hst := K.γ_ext_step hμ hε (s := -((k + 1 : ℕ) : ℝ) + τ + (j : ℝ))
                  ⟨by linarith only [hlo_m, hτ.1, show (0 : ℝ) ≤ j from Nat.cast_nonneg j],
                   by have := hba.2.1; push_cast; linarith only [hτ.2, (by exact_mod_cast (by omega : j ≤ k) : (j : ℝ) ≤ (k : ℝ)), (by exact_mod_cast this : (K.n_in μ ε : ℝ) + 3 ≤ (K.m_out μ ε : ℝ)), (by exact_mod_cast hba.1 : (2 : ℝ) ≤ (K.n_in μ ε : ℝ))]⟩
                rw [Function.iterate_succ_apply', ihj (by omega), hst]; congr 1; push_cast; ring
            simpa only [show -((k + 1 : ℕ) : ℝ) + τ + ((k + 1 : ℕ) : ℝ) = τ by ring] using this (k + 1) le_rfl
          have hγτ_eq : K.γ_ext μ ε τ = S.C.curve μ h (p^[k + 1] r) := by
            have := hγ_step_fwd 0 τ hτ (by exact_mod_cast Nat.zero_le (K.m_out μ ε))
            simp only [Nat.cast_zero, zero_add, Function.iterate_zero_apply] at this
            rw [this, CurveCtx.γ0, hτ_eq]
          have hcancel : ∀ (j : ℕ) (a b : Three),
              (∀ i < j, (K.stepFwd μ ε)^[i] a ∈ (A.a μ).s.box ∧ (K.stepFwd μ ε)^[i] b ∈ (A.a μ).s.box) →
              (K.stepFwd μ ε)^[j] a = (K.stepFwd μ ε)^[j] b → a = b := by
            intro j a b hb heq; induction j generalizing a b with
            | zero => simpa using heq
            | succ j ihj =>
              have h1 := ihj (K.stepFwd μ ε a) (K.stepFwd μ ε b)
                (fun i hi => by simpa only [Function.iterate_succ_apply] using hb (i + 1) (by omega))
                (by simpa only [Function.iterate_succ_apply] using heq)
              exact S.hstep_inj μ hμo ε ⟨hε.1.le, hε.2.trans_le K.hε_le⟩ (hb 0 (by omega)).1 (hb 0 (by omega)).2 h1
          have hq_eq : K.γ_ext μ ε (-((k + 1 : ℕ) : ℝ) + τ) = S.C.curve μ h r :=
            hcancel (k + 1) _ _ (fun i hi => by
              constructor
              · have : (K.stepFwd μ ε)^[i] (K.γ_ext μ ε (-((k + 1 : ℕ) : ℝ) + τ)) = K.γ_ext μ ε (-((k + 1 : ℕ) : ℝ) + τ + (i : ℝ)) := by
                  clear hcancel
                  induction i with
                  | zero => simp
                  | succ i ihi =>
                    have hst := K.γ_ext_step hμ hε (s := -((k + 1 : ℕ) : ℝ) + τ + (i : ℝ))
                      ⟨by linarith only [hlo_m, hτ.1, show (0 : ℝ) ≤ i from Nat.cast_nonneg i],
                       by have := hba.2.1; push_cast; linarith only [hτ.2, (by exact_mod_cast (by omega : i ≤ k) : (i : ℝ) ≤ (k : ℝ)), (by exact_mod_cast this : (K.n_in μ ε : ℝ) + 3 ≤ (K.m_out μ ε : ℝ)), (by exact_mod_cast hba.1 : (2 : ℝ) ≤ (K.n_in μ ε : ℝ))]⟩
                    rw [Function.iterate_succ_apply', ihi (by omega), hst]; congr 1; push_cast; ring
                rw [this]
                exact (K.γ_ext_in_box_win hμ hε (s := -((k + 1 : ℕ) : ℝ) + τ + (i : ℝ))
                  ⟨by linarith only [hlo_m, hτ.1, show (0 : ℝ) ≤ i from Nat.cast_nonneg i],
                   by have := hba.2.1; push_cast; linarith only [hτ.2, (by exact_mod_cast (by omega : i ≤ k + 1) : (i : ℝ) ≤ (k + 1 : ℝ)), (by exact_mod_cast this : (K.n_in μ ε : ℝ) + 3 ≤ (K.m_out μ ε : ℝ)), (by exact_mod_cast hba.1 : (2 : ℝ) ≤ (K.n_in μ ε : ℝ))]⟩).1
              · have : (K.stepFwd μ ε)^[i] (S.C.curve μ h r) = S.C.curve μ h (p^[i] r) := by
                  clear hcancel
                  induction i with
                  | zero => simp
                  | succ i ihi =>
                    have hst := S.C.step_curve μ hμc h hh (p^[i] r) (hpr_box i (by omega))
                    rw [Real.sq_sqrt hε.1.le] at hst
                    rw [Function.iterate_succ_apply', ihi (by omega), CurveCtx.stepFwd, hst, Function.iterate_succ_apply']
                rw [this]
                have hpi := hpr_box i hi.le
                have hbx := (S.C.iter_L_box μ hμc h hh (p^[i] r) ⟨by linarith only [hpi.1], by linarith only [hpi.2]⟩ _
                  (S.C.ZM_mem μ hμc h hh (p^[i] r) ⟨by linarith only [hpi.1], by linarith only [hpi.2]⟩) 0 (Nat.zero_le _)).2.2.2.2
                rw [A.box_eq μ (ball_subset_ball (K.hδ_le.trans S.hδ_a) hμ)]
                simpa only [Function.iterate_zero_apply, S.C.curve_eq, scaleH] using hbx)
              (by rw [hfwd_γ, hγτ_eq, hfwd_c])
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          refine ⟨-((k + 1 : ℕ) : ℝ) + τ, ⟨by push_cast; linarith only [hτ.1, hk_n], by push_cast; linarith only [hτ.2, hk_nn, hnin2]⟩, hq_eq⟩
        · push Not at hreach
          have hkm1 : ((k + 1 : ℕ) : ℝ) ≤ (K.m_out μ ε : ℝ) := by
            push_cast; linarith only [hk_n, hmn3]
          exact ih (k + 1) x' ⟨hreach.le, by linarith only [hx'.2, hx.2, hδ_lo]⟩ hkm1 hstep_x' hpk1_0 hall_x'
            (by push_cast at hB; linarith only [hB, hx'.2])
            (by push_cast; linarith only [hkd, hx'.2])
    let B₀ := Nat.ceil (-r / δ_lo)
    have hB₀ : 0 - r ≤ (B₀ : ℝ) * δ_lo := by rw [zero_sub]; exact (div_le_iff₀ hδ_lo).mp (Nat.le_ceil _)
    have hγ0 : K.γ_ext μ ε 0 = S.C.curve μ h 0 := by dsimp only [CurveCtx.γ_ext]; simp [CurveCtx.γ0, hφ.1, h]
    exact hinv_s 0 0 ⟨hr_nn.le, le_rfl⟩ (by simp) (by simpa using hγ0) rfl (fun i hi => by have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi; subst hi0; exact ⟨le_rfl, le_rfl⟩) B₀ hB₀ (by simp)

private lemma CurveCtx.γ_ext_central_of_s (K : CurveCtx A I G R₀ S) {μ : Λ} (hμ : μ ∈ ball μ₀ K.δ_cur)
    {ε : ℝ} (hε : ε ∈ Ioo 0 K.ε_cur) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ r ∈ Icc (-R₀) R₀, K.γ_ext μ ε s = S.C.curve μ (Real.sqrt ε) r := by
  have hφ := K.φ_props hμ hε
  have hφ_r := hφ.2.2.2.2.2.1 s hs
  refine ⟨K.φ μ ε s, ⟨by linarith only [hφ_r.1, S.hR₀], hφ_r.2.trans (min_le_right _ _)⟩, ?_⟩
  by_cases hs1 : s < 1
  · have hfl : ⌊s⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; exact hs.1, by push_cast; linarith only [hs1]⟩
    dsimp only [CurveCtx.γ_ext]; simp [hfl, CurveCtx.γ0]
  · have hs_eq : s = 1 := le_antisymm hs.2 (not_lt.mp hs1)
    subst hs_eq
    have hfl : ⌊(1 : ℝ)⌋ = 1 := Int.floor_one
    dsimp only [CurveCtx.γ_ext]
    rw [hfl]
    simp only [show (0 : ℤ) ≤ 1 by omega, ↓reduceIte, Int.toNat_one, Function.iterate_one,
      show (1 : ℝ) - ((1 : ℤ) : ℝ) = 0 by push_cast; ring, CurveCtx.γ0, hφ.1, hφ.2.1, CurveCtx.stepFwd]
    have hst := S.C.step_curve μ (ball_subset_ball (K.hδ_le.trans S.hδ_le) hμ) (Real.sqrt ε) (K.hh_c hε)
      0 ⟨by linarith only [S.hR₀], by linarith only [S.hR₀]⟩
    rw [Real.sq_sqrt hε.1.le] at hst; exact hst

/-- Construct the globally extended `C^1` central curve `γ_ext` across the fold and both wings. -/
theorem exists_outward_curve_data (S : OutwardSheetData A I G R₀) :
    Nonempty (OutwardCurveData A I G R₀ S) := by
  obtain ⟨K⟩ := exists_curveCtx S
  exact ⟨{
    δ_cur := K.δ_cur
    ε_cur := K.ε_cur
    c_cnt := K.c_cnt
    n_in := K.n_in
    m_out := K.m_out
    γ_ext := K.γ_ext
    hδ_cur := K.hδ_cur
    hδ_le := K.hδ_le
    hε_cur := K.hε_cur
    hε_le := K.hε_le
    hc_cnt := K.hc_cnt
    hN_in_pos := fun _ hμ _ hε => (K.band_arith hμ hε).1
    hband_gap := fun _ hμ _ hε => ⟨(K.band_arith hμ hε).2.1, (K.band_arith hμ hε).2.2.1⟩
    hγ_cd := fun _ hμ _ hε _ hs => K.γ_ext_cd hμ hε hs
    hγ_step := fun _ hμ _ hε _ hs => K.γ_ext_step hμ hε hs
    hγ_box := fun _ hμ _ hε _ hs => (K.γ_ext_in_box_win hμ hε hs).1
    hγ_inj := fun _ hμ _ hε => K.γ_ext_inj hμ hε
    hγ_inter := fun _ hμ _ hε _ hs => K.γ_ext_inter hμ hε hs
    hγ_L := fun _ hμ _ hε _ hs => K.γ_ext_L hμ hε hs
    hγ_R := fun _ hμ _ hε _ hs => K.γ_ext_R hμ hε hs
    hγ_central_of_s := fun _ hμ _ hε _ hs => K.γ_ext_central_of_s hμ hε hs
    hγ_central_of_r := fun _ hμ _ hε _ hr => K.γ_ext_central_of_r hμ hε hr
  }⟩

end CurveCtxLemmas

end OutwardCurve

end Passage24.Proof
