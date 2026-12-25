module

public import Passage24.Proof.Suspension

/-!
# Theorem 2.4, Step 6: Local centering, compact cover, and assembly

Assembles the full statement `Passage24.theorem_2_4` from:
- `exists_adapted_family` (`AdaptedCoords.lean`)
- `Suspension.exists_flight_time_lb` (`Suspension.lean`)
- `AdaptedLocalData.exists_heightInverse` (`InwardMap.lean`)
- `exists_inward_graphs` (`InwardGraphs.lean`)
- `exists_outward_sheet_data` (`OutwardSheets.lean`)
- `exists_outward_curve_data` (`OutwardCurve.lean`)
- `Suspension.exists_local_suspension` (`Suspension.lean`)
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Classical

namespace Passage24.Proof

/-! ### 1. Vertical `z`-shift on slice coordinates -/

private def shift3 (z₀ : ℝ) (q : Three) : Three := (q.1, q.2.1, q.2.2 + z₀)

private lemma shift3_zero (q : Three) : shift3 0 q = q := by
  ext <;> simp [shift3]

private lemma shift3_neg_add (z₀ : ℝ) (q : Three) : shift3 (-z₀) (shift3 z₀ q) = q := by
  ext <;> simp [shift3]

private lemma shift3_add_neg (z₀ : ℝ) (q : Three) : shift3 z₀ (shift3 (-z₀) q) = q := by
  ext <;> simp [shift3]

private lemma shift3_sub (z₀ : ℝ) (a b : Three) : shift3 (-z₀) a - shift3 (-z₀) b = a - b := by
  ext <;> simp [shift3]

private lemma ζ_shift3 (z₀ : ℝ) (q : Three) : ζ (shift3 z₀ q) = ζ q := by
  simp [ζ, shift3]

private lemma layer_shift (z₀ : ℝ) (p : Plane) : layer (p.1, p.2 + z₀) = shift3 z₀ (layer p) := by
  ext <;> simp [layer, shift3]

private lemma shift3_cd : ContDiff ℝ ∞ (fun p : ℝ × Three => shift3 p.1 p.2) :=
  contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk (contDiff_snd.snd.snd.add contDiff_fst))

private def shift3Homeomorph (z₀ : ℝ) : Three ≃ₜ Three where
  toFun := shift3 z₀
  invFun := shift3 (-z₀)
  left_inv := shift3_neg_add z₀
  right_inv := shift3_add_neg z₀
  continuous_toFun := continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_const))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_const))

private lemma shift3_hasFDerivAt (z₀ : ℝ) (q : Three) :
    HasFDerivAt (shift3 z₀) (ContinuousLinearMap.id ℝ Three) q := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := q)
  have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := q)
  have h3 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := q)).add
    (hasFDerivAt_const z₀ q)
  refine (h1.prodMk (h2.prodMk h3)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro ⟨x, y, z⟩
  ext <;> simp

private lemma shift3_norm_le (z₀ : ℝ) (q : Three) : ‖shift3 z₀ q‖ ≤ ‖q‖ + |z₀| := by
  have hq1 : |q.1| ≤ ‖q‖ := by
    have : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
    simpa [Real.norm_eq_abs] using this
  have hq2 : |q.2.1| ≤ ‖q‖ := by
    have : ‖q.2.1‖ ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
    simpa [Real.norm_eq_abs] using this
  have hq3 : |q.2.2| ≤ ‖q‖ := by
    have : ‖q.2.2‖ ≤ ‖q‖ := (norm_snd_le q.2).trans (norm_snd_le q)
    simpa [Real.norm_eq_abs] using this
  have hz : 0 ≤ |z₀| := abs_nonneg z₀
  show max |q.1| (max |q.2.1| |q.2.2 + z₀|) ≤ ‖q‖ + |z₀|
  exact max_le (by linarith only [hq1, hz]) (max_le (by linarith only [hq2, hz])
    ((abs_add_le q.2.2 z₀).trans (by linarith only [hq3])))

/-! ### 2. Recentering `AdaptedLocalData` -/

private def AdaptedLocalData.recenter {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀)
    {μ₁ : Λ} (hμ₁ : μ₁ ∈ closedBall μ₀ (A.δ_a / 2)) : AdaptedLocalData d μ₁ :=
  have hsub : ball μ₁ (A.δ_a / 2) ⊆ ball μ₀ A.δ_a := fun μ hμ => by
    rw [mem_ball]
    calc dist μ μ₀ ≤ dist μ μ₁ + dist μ₁ μ₀ := dist_triangle μ μ₁ μ₀
      _ < A.δ_a / 2 + A.δ_a / 2 := add_lt_add_of_lt_of_le (mem_ball.mp hμ) (mem_closedBall.mp hμ₁)
      _ = A.δ_a := add_halves A.δ_a
  { δ_a := A.δ_a / 2
    ε_a := A.ε_a
    r_box := A.r_box
    r_col := A.r_col
    a := A.a
    k_loc := A.k_loc
    l_loc := A.l_loc
    hδ_a := half_pos A.hδ_a
    hε_a := A.hε_a
    hr_box := A.hr_box
    hr_col := A.hr_col
    embed_cd := A.embed_cd.mono (prod_mono hsub Subset.rfl)
    step_cd := A.step_cd.mono (prod_mono hsub Subset.rfl)
    quad_cd := A.quad_cd.mono (prod_mono hsub Subset.rfl)
    coeff_cd := A.coeff_cd.mono (prod_mono hsub Subset.rfl)
    χ_cd := A.χ_cd.mono (prod_mono hsub Subset.rfl)
    off_cont := A.off_cont.mono hsub
    v_cont := A.v_cont.mono hsub
    e_cont := A.e_cont.mono hsub
    k_cont := A.k_cont.mono hsub
    l_cont := A.l_cont.mono hsub
    box_eq := fun μ hμ => A.box_eq μ (hsub hμ)
    collar_eq := fun μ hμ => A.collar_eq μ (hsub hμ)
    exp_spec := fun μ hμ => A.exp_spec μ (hsub hμ)
    G0 := fun μ hμ => A.G0 μ (hsub hμ)
    e_ne := fun μ hμ => A.e_ne μ (hsub hμ)
    k_pos := fun μ hμ => A.k_pos μ (hsub hμ)
    l_lt_k := fun μ hμ => A.l_lt_k μ (hsub hμ)
    kl_sum := fun μ hμ => A.kl_sum μ (hsub hμ)
    kl_prod := fun μ hμ => A.kl_prod μ (hsub hμ) }

/-! ### 3. Monotonicity lemmas for `adapted`, `passage`, `central`, `suspends` -/

private lemma adapted_mono {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ : Λ} {a : Adapted E} {ε₁ ε₂ : ℝ}
    (hle : ε₂ ≤ ε₁) (h : adapted d μ a ε₁) : adapted d μ a ε₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun ε hε => h.2.2.2.2.2 ε ⟨hε.1, hε.2.trans_le hle⟩⟩

private lemma sheet_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Slice E} {ε C₁ C₂ : ℝ} {D : Set Plane} {W : Wing}
    (hε : 0 ≤ ε) (hC : C₁ ≤ C₂) (hs : sheet s ε C₁ D W) : sheet s ε C₂ D W :=
  ⟨hs.1, hs.2.1, fun u hu => by
    obtain ⟨h1, h2, h3, h4⟩ := hs.2.2.1 u hu
    have hmul : C₁ * ε ≤ C₂ * ε := mul_le_mul_of_nonneg_right hC hε
    exact ⟨h1, h2, h3.trans hmul, h4.trans hmul⟩, hs.2.2.2⟩

private lemma follows_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Tube E} {s : Slice E} {ε δ₁ δ₂ : ℝ} {A : Strip E} {a b c : ℝ} {D : Set Plane} {W : Wing}
    (hδ : δ₂ ≤ δ₁) (hf : follows T s ε δ₁ A a b c D W) : follows T s ε δ₂ A a b c D W :=
  ⟨hf.1, hf.2.1, hδ.trans hf.2.2.1, hf.2.2.2⟩

private lemma passage_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Tube E} {s : Slice E} {ε C₁ C₂ δ₁ δ₂ : ℝ} {p : Patches} {L R : Wing} {A : Strip E}
    (hε : 0 ≤ ε) (hC : C₁ ≤ C₂) (hδ : δ₂ ≤ δ₁)
    (hp : passage T s ε C₁ δ₁ p L R A) : passage T s ε C₂ δ₂ p L R A :=
  ⟨sheet_mono hε hC hp.1, sheet_mono hε hC hp.2.1, hp.2.2.1, fun a =>
    let ⟨h1, b, c, d_t, e_t, hb, hbc, hcd, hde, he, hfL, hfR⟩ := hp.2.2.2 a
    ⟨h1, b, c, d_t, e_t, hb, hbc, hcd, hde, he, follows_mono hδ hfL, follows_mono hδ hfR⟩⟩

private lemma suspends_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Tube E} {a : Adapted E} {p : Patches} {L R : Wing} {ε R₀ δ₁ δ₂ : ℝ}
    {curve : ℝ → Three} {A : Strip E} (hδ : δ₂ ≤ δ₁)
    (hs : suspends T a p L R ε R₀ δ₁ curve A) : suspends T a p L R ε R₀ δ₂ curve A :=
  ⟨fun r hr =>
    let ⟨x, b, c, t, u, w, hb, hbc, hct, htu, huw, hw, hfL, hfR, hh, hsp⟩ := hs.1 r hr
    ⟨x, b, c, t, u, w, hb, hbc, hct, htu, huw, hw, follows_mono hδ hfL, follows_mono hδ hfR, hh, hsp⟩,
   fun x =>
    let ⟨r, hr, b, c, t, u, w, hb, hbc, hct, htu, huw, hw, hfL, hfR, hh, hsp⟩ := hs.2 x
    ⟨r, hr, b, c, t, u, w, hb, hbc, hct, htu, huw, hw, follows_mono hδ hfL, follows_mono hδ hfR, hh, hsp⟩⟩

private lemma central_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Adapted E} {p : Patches} {L R : Wing} {k ε R₀ C₁ C₂ ρ₁ ρ₂ : ℝ} {curve : ℝ → Three}
    (hε : 0 < ε) (hC : C₁ ≤ C₂) (hρ : ρ₂ ≤ ρ₁) (hsmall : C₁ * Real.sqrt ε < ρ₂)
    (hc : central a p L R k ε R₀ C₁ ρ₁ curve) : central a p L R k ε R₀ C₂ ρ₂ curve := by
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  refine ⟨hc.1.trans (mul_le_mul_of_nonneg_right hC hε.le), fun r hr => ?_⟩
  obtain ⟨hcd, hnl, hmem, htr, huniq, hz, hM⟩ := hc.2 r hr
  have hz_div : |(curve r).2.2 / Real.sqrt ε - (v a / k) * r| ≤ C₁ * Real.sqrt ε := by
    have heq : (curve r).2.2 / Real.sqrt ε - (v a / k) * r =
        ((curve r).2.2 - (v a / k) * (curve r).1) / Real.sqrt ε := by
      rw [hnl.1]; field_simp [hsq.ne']
    rw [heq, abs_div, abs_of_pos hsq]
    calc |(curve r).2.2 - (v a / k) * (curve r).1| / Real.sqrt ε
        ≤ (C₁ * ε) / Real.sqrt ε := div_le_div_of_nonneg_right hz hsq.le
      _ = (C₁ * (Real.sqrt ε * Real.sqrt ε)) / Real.sqrt ε := by rw [Real.mul_self_sqrt hε.le]
      _ = C₁ * Real.sqrt ε := by field_simp [hsq.ne']
  exact ⟨hcd, ⟨hnl.1, hz_div.trans_lt hsmall, hM.trans_lt hsmall⟩, hmem, htr,
    fun w hw hwnl => huniq w hw ⟨hwnl.1, hwnl.2.1.trans_le hρ, hwnl.2.2.trans_le hρ⟩,
    hz.trans (mul_le_mul_of_nonneg_right hC hε.le),
    hM.trans (mul_le_mul_of_nonneg_right hC hsq.le)⟩

/-! ### 4. Local `AdaptedLocalData` with centering, injectivity, and flight-time bound -/

private lemma exists_adapted_local_data {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) (μ₀ : Λ) {k₀ l₀ : ℝ} (hstr : strong d μ₀ k₀ l₀) :
    ∃ (A : AdaptedLocalData d μ₀) (τ_min : ℝ),
      0 < τ_min ∧
      (∀ μ ∈ ball μ₀ A.δ_a, ∀ k' l', strong d μ k' l' →
        adapted d μ (A.a μ) A.ε_a ∧ A.k_loc μ = k') ∧
      (∀ μ ∈ ball μ₀ A.δ_a, ∀ ε ∈ Ico 0 A.ε_a, InjOn ((A.a μ).s.step ε) (A.a μ).s.box) ∧
      (∀ μ ∈ ball μ₀ A.δ_a, ∀ ε ∈ Ico 0 A.ε_a, ∀ q ∈ (A.a μ).s.box,
        ∀ t γ, flight (d.tube μ ε) ((A.a μ).s.embed ε q) t γ → τ_min ≤ t) := by
  obtain ⟨δ_μ, ε₁, r_box, r_col, a_raw, hδ_μ, hε₁, hr_box, hr_col,
    hemb_raw, hstep_raw, hquad_raw, hcoeff_raw, hχ_raw, _, _, _, hraw_spec⟩ :=
    exists_adapted_family d μ₀ hstr.1 6 (by norm_num)
  obtain ⟨δ_f, ε_f, r_f, τ_min, hδ_f, hε_f, hr_f, hτ_min, hτ_lb_raw⟩ :=
    Suspension.exists_flight_time_lb d μ₀ hstr.1.1.1
  have hlay_cd : ContDiff ℝ ∞ layer :=
    contDiff_fst.prodMk (((contDiff_fst.pow 2).neg.div_const 2).prodMk contDiff_snd)
  have hlay0 : layer (0 : Plane) = (0 : Three) := by
    ext <;> simp [layer]
  have had0 : adapted d μ₀ (a_raw μ₀) ε₁ := (hraw_spec μ₀ (mem_ball_self hδ_μ)).2.2.2.2.2 k₀ l₀ hstr
  have he0_ne : e (a_raw μ₀) ≠ 0 := had0.2.2.1
  -- Center `z₀(μ)` via 1D `parametric_localInverse` on `G_c(μ, 0, z) = 0`.
  let G_val : Λ × ℝ → ℝ := fun p => ((a_raw p.1).coeff 0 (layer (0, p.2))).2.1
  have hG_val_cd : ContDiffAt ℝ (6 : ℕ) G_val (μ₀, 0) := by
    have hmem : (μ₀, (0 : ℝ), layer (0, (0 : ℝ))) ∈
        ball μ₀ δ_μ ×ˢ (Ioo (-ε₁) ε₁ ×ˢ ball (0 : Three) r_box) := by
      rw [show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, hlay0]
      exact ⟨mem_ball_self hδ_μ, ⟨neg_lt_zero.mpr hε₁, hε₁⟩, mem_ball_self hr_box⟩
    have hopen : IsOpen (ball μ₀ δ_μ ×ˢ (Ioo (-ε₁) ε₁ ×ˢ ball (0 : Three) r_box)) :=
      isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
    have harg : ContDiffAt ℝ (6 : ℕ) (fun p : Λ × ℝ => (p.1, (0 : ℝ), layer (0, p.2))) (μ₀, 0) :=
      contDiffAt_fst.prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk
        ((hlay_cd.of_le (by simp : ((6 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp (μ₀, (0 : ℝ))
          ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_snd)))
    exact ((hcoeff_raw.contDiffAt (hopen.mem_nhds hmem)).snd.fst).comp
      (g := fun q : Λ × ℝ × Three => ((a_raw q.1).coeff q.2.1 q.2.2).2.1) (μ₀, 0) harg
  have hG_val_0 : G_val (μ₀, 0) = 0 := had0.2.1
  have hG_val_deriv : HasDerivAt (fun z : ℝ => G_val (μ₀, z)) (e (a_raw μ₀)) 0 := by
    have hmem : (μ₀, (0 : ℝ), layer (0 : Plane)) ∈
        ball μ₀ δ_μ ×ˢ (Ioo (-ε₁) ε₁ ×ˢ ball (0 : Three) r_box) := by
      rw [hlay0]; exact ⟨mem_ball_self hδ_μ, ⟨neg_lt_zero.mpr hε₁, hε₁⟩, mem_ball_self hr_box⟩
    have hopen : IsOpen (ball μ₀ δ_μ ×ˢ (Ioo (-ε₁) ε₁ ×ˢ ball (0 : Three) r_box)) :=
      isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
    have hval_cd : ContDiffAt ℝ (6 : ℕ) (fun u : Plane => (values (a_raw μ₀) u).2.1) 0 :=
      ((hcoeff_raw.contDiffAt (hopen.mem_nhds hmem)).snd.fst).comp
        (g := fun q : Λ × ℝ × Three => ((a_raw q.1).coeff q.2.1 q.2.2).2.1) (0 : Plane)
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk
          ((hlay_cd.of_le (by simp : ((6 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt)))
    exact ((hval_cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  have hG_bij : Function.Bijective (fderiv ℝ (fun z : ℝ => G_val (μ₀, z)) 0) := by
    have hsm : ∀ z : ℝ, fderiv ℝ (fun t : ℝ => G_val (μ₀, t)) 0 z = z * e (a_raw μ₀) := fun z => by
      conv_lhs => rw [show z = z • (1 : ℝ) by simp]
      rw [map_smul, smul_eq_mul, fderiv_apply_one_eq_deriv, hG_val_deriv.deriv]
    constructor
    · intro x y hxy; rw [hsm x, hsm y] at hxy; exact mul_right_cancel₀ he0_ne hxy
    · intro y; refine ⟨y / e (a_raw μ₀), ?_⟩; rw [hsm]; exact div_mul_cancel₀ y he0_ne
  obtain ⟨Z_inv, δ_z, δ_x_z, δ_y_z, hδ_z, hδ_xz, hδ_yz, hZ_cd, hZ0, hZ_spec, hZ_left⟩ :=
    parametric_localInverse (m := 6) (by omega) hG_val_cd hG_bij
  rw [hG_val_0] at hZ_cd hZ0 hZ_spec hZ_left
  let z₀ : Λ → ℝ := fun μ => Z_inv (μ, 0)
  have hz0_cd : ContDiffOn ℝ (6 : ℕ) z₀ (ball μ₀ δ_z) := fun μ hμ =>
    ((hZ_cd.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hμ, mem_ball_self hδ_yz⟩)).comp μ
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have hz0_0 : z₀ μ₀ = 0 := hZ0
  have hz0_eq : ∀ μ ∈ ball μ₀ δ_z, G_val (μ, z₀ μ) = 0 :=
    fun μ hμ => (hZ_spec μ hμ 0 (mem_ball_self hδ_yz)).2
  have hz0_strong : ∀ μ ∈ ball μ₀ (min δ_z δ_μ), ∀ k' l', strong d μ k' l' → z₀ μ = 0 := by
    intro μ hμ k' l' hst
    have h0 : G_val (μ, 0) = 0 := ((hraw_spec μ (ball_subset_ball (min_le_right _ _) hμ)).2.2.2.2.2 k' l' hst).2.1
    have hZ := hZ_left μ (ball_subset_ball (min_le_left _ _) hμ) 0 (mem_ball_self hδ_xz) (by rw [h0]; exact mem_ball_self hδ_yz)
    rw [h0] at hZ; exact hZ
  -- Continuity of `z₀`, `embed`, and `step` at `(μ₀, 0, 0)`.
  have hemb0_eq : (a_raw μ₀).s.embed 0 0 = d.surface μ₀ 0 := by
    have hh := had0.1.2 0 (by rw [hlay0, (hraw_spec μ₀ (mem_ball_self hδ_μ)).1]; exact mem_ball_self hr_box)
    simpa [hlay0, had0.1.1] using hh.2.2.2.1
  have hstep0_eq : (a_raw μ₀).s.step 0 0 = 0 := by
    have h := (hraw_spec μ₀ (mem_ball_self hδ_μ)).2.2.1 0 ⟨le_rfl, hε₁⟩ |>.2 0 (mem_ball_self hr_box)
    have h0 : (b (0 : Three).1 * ζ (0 : Three), (0 : ℝ), (0 : ℝ)) +
        (ζ (0 : Three)) ^ 2 • (a_raw μ₀).quadratic 0 + (0 : ℝ) • (a_raw μ₀).coeff 0 0 = (0 : Three) := by
      simp [ζ]
    rw [h0] at h; exact sub_eq_zero.mp h
  have hz0_cont : ContinuousAt z₀ μ₀ := (hz0_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hδ_z))).continuousAt
  have hz0_ev := Metric.eventually_nhds_iff.mp
    (hz0_cont.eventually (by rw [hz0_0]; exact Metric.ball_mem_nhds (0 : ℝ) (show 0 < r_box / 4 by positivity)))
  obtain ⟨r_z_sm, hr_z_sm, hz0_small⟩ := hz0_ev
  have hemb_cont : ContinuousAt (fun p : Λ × ℝ × Three => (a_raw p.1).s.embed p.2.1 (shift3 (z₀ p.1) p.2.2))
      (μ₀, 0, 0) := by
    have h1 := (hemb_raw.contDiffAt ((isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)).mem_nhds
      (show (μ₀, (0 : ℝ), (0 : Three)) ∈ ball μ₀ δ_μ ×ˢ (Ioo (-ε₁) ε₁ ×ˢ ball 0 r_col) from
        ⟨mem_ball_self hδ_μ, ⟨neg_lt_zero.mpr hε₁, hε₁⟩, mem_ball_self (hr_box.trans hr_col)⟩))).continuousAt
    have h2 : ContinuousAt (fun p : Λ × ℝ × Three => (p.1, p.2.1, shift3 (z₀ p.1) p.2.2)) (μ₀, 0, 0) :=
      continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk
        (ContinuousAt.comp (g := fun q : ℝ × Three => shift3 q.1 q.2)
          (f := fun p : Λ × ℝ × Three => (z₀ p.1, p.2.2))
          shift3_cd.continuous.continuousAt
          ((hz0_cont.comp (g := z₀) (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd.snd)))
    exact h1.comp_of_eq h2 (by simp [hz0_0, shift3_zero])
  have hstep_cont : ContinuousAt (fun p : Λ × ℝ × Three => shift3 (-z₀ p.1) ((a_raw p.1).s.step p.2.1 (shift3 (z₀ p.1) p.2.2)))
      (μ₀, 0, 0) := by
    have h1 := (hstep_raw.contDiffAt ((isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)).mem_nhds
      (show (μ₀, (0 : ℝ), (0 : Three)) ∈ ball μ₀ δ_μ ×ˢ (Ioo (-ε₁) ε₁ ×ˢ ball 0 r_box) from
        ⟨mem_ball_self hδ_μ, ⟨neg_lt_zero.mpr hε₁, hε₁⟩, mem_ball_self hr_box⟩))).continuousAt
    have h2 : ContinuousAt (fun p : Λ × ℝ × Three => (p.1, p.2.1, shift3 (z₀ p.1) p.2.2)) (μ₀, 0, 0) :=
      continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk
        (ContinuousAt.comp (g := fun q : ℝ × Three => shift3 q.1 q.2)
          (f := fun p : Λ × ℝ × Three => (z₀ p.1, p.2.2))
          shift3_cd.continuous.continuousAt
          ((hz0_cont.comp (g := z₀) (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd.snd)))
    have h3 : ContinuousAt (fun p : Λ × ℝ × Three => (-z₀ p.1, (a_raw p.1).s.step p.2.1 (shift3 (z₀ p.1) p.2.2))) (μ₀, 0, 0) :=
      ((hz0_cont.comp (g := z₀) (f := Prod.fst) continuousAt_fst).neg).prodMk (h1.comp_of_eq h2 (by simp [hz0_0, shift3_zero]))
    exact shift3_cd.continuous.continuousAt.comp h3
  obtain ⟨ρ_em, hρ_em, hρ_em_bd⟩ := Metric.eventually_nhds_iff.mp
    (hemb_cont.eventually (show ball (d.surface μ₀ 0) (r_f / 2) ∈ 𝓝 ((a_raw μ₀).s.embed 0 (shift3 (z₀ μ₀) 0)) by
      rw [hz0_0, shift3_zero, hemb0_eq]; exact Metric.ball_mem_nhds (d.surface μ₀ 0) (half_pos hr_f)))
  let r_col' : ℝ := min (r_box / 2) ρ_em
  have hr_col' : 0 < r_col' := lt_min (half_pos hr_box) hρ_em
  obtain ⟨ρ_st, hρ_st, hρ_st_bd⟩ := Metric.eventually_nhds_iff.mp
    (hstep_cont.eventually (show ball (0 : Three) r_col' ∈ 𝓝 (shift3 (-z₀ μ₀) ((a_raw μ₀).s.step 0 (shift3 (z₀ μ₀) 0))) by
      rw [hz0_0, shift3_zero, hstep0_eq, neg_zero, shift3_zero]; exact Metric.ball_mem_nhds (0 : Three) hr_col'))
  let r_box' : ℝ := min (r_col' / 2) ρ_st
  have hr_box' : 0 < r_box' := lt_min (half_pos hr_col') hρ_st
  have hr_bc : r_box' < r_col' := (min_le_left _ _).trans_lt (half_lt_self hr_col')
  let δ_1 : ℝ := min (min (min δ_μ δ_z) (min δ_f r_z_sm)) (min ρ_em ρ_st)
  have hδ_1 : 0 < δ_1 := lt_min (lt_min (lt_min hδ_μ hδ_z) (lt_min hδ_f hr_z_sm)) (lt_min hρ_em hρ_st)
  let ε_1' : ℝ := min (min ε₁ ε_f) (min ρ_em ρ_st)
  have hε_1' : 0 < ε_1' := lt_min (lt_min hε₁ hε_f) (lt_min hρ_em hρ_st)
  have hz0_bd : ∀ μ ∈ ball μ₀ δ_1, |z₀ μ| < r_box / 4 := fun μ hμ => by
    have h := hz0_small (lt_of_lt_of_le (mem_ball.mp hμ) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    simpa [Real.dist_eq] using h
  have hshift_col : ∀ μ ∈ ball μ₀ δ_1, ∀ q ∈ ball (0 : Three) r_col', shift3 (z₀ μ) q ∈ ball (0 : Three) r_box := by
    intro μ hμ q hq
    rw [mem_ball_zero_iff] at hq ⊢
    have := shift3_norm_le (z₀ μ) q
    have h1 : ‖q‖ < r_box / 2 := hq.trans_le (min_le_left _ _)
    have h2 := hz0_bd μ hμ
    linarith only [this, h1, h2, hr_box]
  have hshift_box : ∀ μ ∈ ball μ₀ δ_1, ∀ q ∈ ball (0 : Three) r_box', shift3 (z₀ μ) q ∈ ball (0 : Three) r_box :=
    fun μ hμ q hq => hshift_col μ hμ q (ball_subset_ball hr_bc.le hq)
  have hshift_plane : ∀ μ ∈ ball μ₀ δ_1, ∀ u ∈ ball (0 : Plane) r_box', (u.1, u.2 + z₀ μ) ∈ ball (0 : Plane) r_box := by
    intro μ hμ u hu
    rw [mem_ball_zero_iff] at hu ⊢
    have hrb_le : r_box' ≤ r_box / 4 := (min_le_left _ _).trans (by dsimp [r_col']; linarith only [min_le_left (r_box / 2) ρ_em])
    have hu_lt : ‖u‖ < r_box / 4 := hu.trans_le hrb_le
    have h1 : |u.1| < r_box / 4 := (by simpa [Real.norm_eq_abs] using norm_fst_le u : |u.1| ≤ ‖u‖).trans_lt hu_lt
    have h2 : |u.2| < r_box / 4 := (by simpa [Real.norm_eq_abs] using norm_snd_le u : |u.2| ≤ ‖u‖).trans_lt hu_lt
    have h3 := hz0_bd μ hμ
    show max |u.1| |u.2 + z₀ μ| < r_box
    exact max_lt (by linarith only [h1, hr_box]) ((abs_add_le u.2 (z₀ μ)).trans_lt (by linarith only [h2, h3, hr_box]))
  have hstep_maps : ∀ μ ∈ ball μ₀ δ_1, ∀ ε ∈ Ioo (-ε_1') ε_1', ∀ q ∈ ball (0 : Three) r_box',
      shift3 (-z₀ μ) ((a_raw μ).s.step ε (shift3 (z₀ μ) q)) ∈ ball (0 : Three) r_col' := by
    intro μ hμ ε hε q hq
    rw [mem_ball]; refine hρ_st_bd (y := (μ, ε, q)) ?_
    have hε_le : ε_1' ≤ ρ_st := (min_le_right _ _).trans (min_le_right _ _)
    have hq_lt : dist q 0 < ρ_st := lt_of_lt_of_le (mem_ball.mp hq) (min_le_right _ _)
    exact max_lt (lt_of_lt_of_le (mem_ball.mp hμ) ((min_le_right _ _).trans (min_le_right _ _)))
      (max_lt (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith only [hε.1, hε_le], hε.2.trans_le hε_le⟩) hq_lt)
  have hemb_rf : ∀ μ ∈ ball μ₀ δ_1, ∀ ε ∈ Ioo (-ε_1') ε_1', ∀ q ∈ ball (0 : Three) r_col',
      (a_raw μ).s.embed ε (shift3 (z₀ μ) q) ∈ ball (d.surface μ₀ 0) (r_f / 2) := by
    intro μ hμ ε hε q hq
    rw [mem_ball]; refine hρ_em_bd (y := (μ, ε, q)) ?_
    have hε_le : ε_1' ≤ ρ_em := (min_le_right _ _).trans (min_le_left _ _)
    have hq_lt : dist q 0 < ρ_em := lt_of_lt_of_le (mem_ball.mp hq) (min_le_right _ _)
    exact max_lt (lt_of_lt_of_le (mem_ball.mp hμ) ((min_le_right _ _).trans (min_le_left _ _)))
      (max_lt (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith only [hε.1, hε_le], hε.2.trans_le hε_le⟩) hq_lt)
  -- Define shifted slice family `a_loc`.
  let a_loc : Λ → Adapted E := fun μ =>
    { s :=
        { box := ball 0 r_box'
          collar := ball 0 r_col'
          embed := fun ε q => (a_raw μ).s.embed ε (shift3 (z₀ μ) q)
          step := fun ε q => shift3 (-z₀ μ) ((a_raw μ).s.step ε (shift3 (z₀ μ) q)) }
      χ := fun u => (a_raw μ).χ (u.1, u.2 + z₀ μ)
      quadratic := fun q => (a_raw μ).quadratic (shift3 (z₀ μ) q)
      coeff := fun ε q => (a_raw μ).coeff ε (shift3 (z₀ μ) q) }
  -- `C^6` regularity of `a_loc`.
  have hδ1_μ : δ_1 ≤ δ_μ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ1_z : δ_1 ≤ δ_z := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε1'_ε1 : ε_1' ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hopen_em : IsOpen (ball μ₀ δ_μ ×ˢ (Ioo (-ε₁) ε₁ ×ˢ ball (0 : Three) r_col)) :=
    isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
  have hopen_bx : IsOpen (ball μ₀ δ_μ ×ˢ (Ioo (-ε₁) ε₁ ×ˢ ball (0 : Three) r_box)) :=
    isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
  have hsh_cd_3 : ∀ p ∈ ball μ₀ δ_1 ×ˢ (Ioo (-ε_1') ε_1' ×ˢ ball (0 : Three) r_col'),
      ContDiffAt ℝ (6 : ℕ) (fun q : Λ × ℝ × Three => (q.1, q.2.1, shift3 (z₀ q.1) q.2.2)) p := fun p hp =>
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
      ((shift3_cd.of_le (by simp : ((6 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp p
        (((hz0_cd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hδ1_z hp.1))).comp p contDiffAt_fst).prodMk
          contDiffAt_snd.snd)))
  have hemb_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => (a_loc p.1).s.embed p.2.1 p.2.2)
      (ball μ₀ δ_1 ×ˢ (Ioo (-ε_1') ε_1' ×ˢ ball 0 r_col')) := fun p hp =>
    ((hemb_raw.contDiffAt (x := (p.1, p.2.1, shift3 (z₀ p.1) p.2.2)) (hopen_em.mem_nhds
      ⟨ball_subset_ball hδ1_μ hp.1, ⟨by linarith only [hp.2.1.1, hε1'_ε1], hp.2.1.2.trans_le hε1'_ε1⟩,
        ball_subset_ball hr_col.le (hshift_col p.1 hp.1 p.2.2 hp.2.2)⟩)).comp
      (g := fun q : Λ × ℝ × Three => (a_raw q.1).s.embed q.2.1 q.2.2)
      (f := fun q : Λ × ℝ × Three => (q.1, q.2.1, shift3 (z₀ q.1) q.2.2)) p (hsh_cd_3 p hp)).contDiffWithinAt
  have hstep_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => (a_loc p.1).s.step p.2.1 p.2.2)
      (ball μ₀ δ_1 ×ˢ (Ioo (-ε_1') ε_1' ×ˢ ball 0 r_box')) := fun p hp => by
    have hsh := hsh_cd_3 p ⟨hp.1, hp.2.1, ball_subset_ball hr_bc.le hp.2.2⟩
    have hst := (hstep_raw.contDiffAt (x := (p.1, p.2.1, shift3 (z₀ p.1) p.2.2)) (hopen_bx.mem_nhds
      ⟨ball_subset_ball hδ1_μ hp.1, ⟨by linarith only [hp.2.1.1, hε1'_ε1], hp.2.1.2.trans_le hε1'_ε1⟩,
        hshift_box p.1 hp.1 p.2.2 hp.2.2⟩)).comp
      (g := fun q : Λ × ℝ × Three => (a_raw q.1).s.step q.2.1 q.2.2)
      (f := fun q : Λ × ℝ × Three => (q.1, q.2.1, shift3 (z₀ q.1) q.2.2)) p hsh
    exact ((shift3_cd.of_le (by simp : ((6 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp p
      ((((hz0_cd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hδ1_z hp.1))).comp p contDiffAt_fst).neg).prodMk hst)).contDiffWithinAt
  have hquad_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × Three => (a_loc p.1).quadratic p.2)
      (ball μ₀ δ_1 ×ˢ ball 0 r_box') := fun p hp => by
    have harg : ContDiffAt ℝ (6 : ℕ) (fun q : Λ × Three => (q.1, shift3 (z₀ q.1) q.2)) p :=
      contDiffAt_fst.prodMk ((shift3_cd.of_le (by simp : ((6 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp p
        (((hz0_cd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hδ1_z hp.1))).comp p contDiffAt_fst).prodMk contDiffAt_snd))
    exact ((hquad_raw.contDiffAt (x := (p.1, shift3 (z₀ p.1) p.2)) ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨ball_subset_ball hδ1_μ hp.1, hshift_box p.1 hp.1 p.2 hp.2⟩)).comp
      (g := fun q : Λ × Three => (a_raw q.1).quadratic q.2)
      (f := fun q : Λ × Three => (q.1, shift3 (z₀ q.1) q.2)) p harg).contDiffWithinAt
  have hcoeff_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => (a_loc p.1).coeff p.2.1 p.2.2)
      (ball μ₀ δ_1 ×ˢ (Ioo (-ε_1') ε_1' ×ˢ ball 0 r_box')) := fun p hp =>
    ((hcoeff_raw.contDiffAt (x := (p.1, p.2.1, shift3 (z₀ p.1) p.2.2)) (hopen_bx.mem_nhds
      ⟨ball_subset_ball hδ1_μ hp.1, ⟨by linarith only [hp.2.1.1, hε1'_ε1], hp.2.1.2.trans_le hε1'_ε1⟩,
        hshift_box p.1 hp.1 p.2.2 hp.2.2⟩)).comp
      (g := fun q : Λ × ℝ × Three => (a_raw q.1).coeff q.2.1 q.2.2)
      (f := fun q : Λ × ℝ × Three => (q.1, q.2.1, shift3 (z₀ q.1) q.2.2)) p
      (hsh_cd_3 p ⟨hp.1, hp.2.1, ball_subset_ball hr_bc.le hp.2.2⟩)).contDiffWithinAt
  have hχ_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × Plane => (a_loc p.1).χ p.2)
      (ball μ₀ δ_1 ×ˢ ball 0 r_box') := fun p hp => by
    have harg : ContDiffAt ℝ (6 : ℕ) (fun q : Λ × Plane => (q.1, (q.2.1, q.2.2 + z₀ q.1))) p :=
      contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.add
        ((hz0_cd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hδ1_z hp.1))).comp p contDiffAt_fst)))
    exact ((hχ_raw.contDiffAt (x := (p.1, (p.2.1, p.2.2 + z₀ p.1))) ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨ball_subset_ball hδ1_μ hp.1, hshift_plane p.1 hp.1 p.2 hp.2⟩)).comp
      (g := fun q : Λ × Plane => (a_raw q.1).χ q.2)
      (f := fun q : Λ × Plane => (q.1, (q.2.1, q.2.2 + z₀ q.1))) p harg).contDiffWithinAt
  -- `exactSlice` and expansion for `a_loc`.
  have hexp_loc : ∀ μ ∈ ball μ₀ δ_1, ∀ ε ∈ Ico 0 ε_1',
      exactSlice (d.tube μ ε) (a_loc μ).s ε ∧
      ∀ q ∈ ball (0 : Three) r_box',
        (a_loc μ).s.step ε q - q = (b q.1 * ζ q, 0, 0) + (ζ q) ^ 2 • (a_loc μ).quadratic q +
          ε • (a_loc μ).coeff ε q := by
    intro μ hμ ε hε
    have hε_ioo : ε ∈ Ioo (-ε_1') ε_1' := ⟨by linarith only [hε.1, hε.2], hε.2⟩
    obtain ⟨hex, hst_exp⟩ := (hraw_spec μ (ball_subset_ball hδ1_μ hμ)).2.2.1 ε ⟨hε.1, hε.2.trans_le hε1'_ε1⟩
    obtain ⟨_, _, _, hraw_isEmb, hraw_reg, hraw_st⟩ := hex
    constructor
    · refine ⟨⟨r_box', hr_box', rfl⟩, isOpen_ball, ball_subset_ball hr_bc.le, ?_, ?_, ?_⟩
      · let ι : (ball (0 : Three) r_col') → (a_raw μ).s.collar :=
          fun q => ⟨shift3 (z₀ μ) q.1, by rw [(hraw_spec μ (ball_subset_ball hδ1_μ hμ)).2.1]; exact ball_subset_ball hr_col.le (hshift_col μ hμ q.1 q.2)⟩
        have hι_emb : Topology.IsEmbedding ι :=
          (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp
            ((shift3Homeomorph (z₀ μ)).isEmbedding.comp Topology.IsEmbedding.subtypeVal)
        exact hraw_isEmb.comp hι_emb
      · intro q hq
        have hq' : shift3 (z₀ μ) q ∈ (a_raw μ).s.collar := by
          rw [(hraw_spec μ (ball_subset_ball hδ1_μ hμ)).2.1]
          exact ball_subset_ball hr_col.le (hshift_col μ hμ q hq)
        obtain ⟨hreg, hcd, hinj⟩ := hraw_reg _ hq'
        have hfd : fderiv ℝ ((a_loc μ).s.embed ε) q = fderiv ℝ ((a_raw μ).s.embed ε) (shift3 (z₀ μ) q) := by
          have hc := ((hcd.differentiableAt (by simp)).hasFDerivAt.comp q (shift3_hasFDerivAt (z₀ μ) q)).fderiv
          have : (a_loc μ).s.embed ε = (a_raw μ).s.embed ε ∘ shift3 (z₀ μ) := rfl
          rw [this]; simpa using hc
        exact ⟨hreg, hcd.comp q (shift3_cd.contDiffAt.comp q (contDiffAt_const.prodMk contDiffAt_id) |>.of_le (by simp)),
          by rw [hfd]; exact hinj⟩
      · intro q hq
        have hq' : shift3 (z₀ μ) q ∈ (a_raw μ).s.box := by
          rw [(hraw_spec μ (ball_subset_ball hδ1_μ hμ)).1]; exact hshift_box μ hμ q hq
        obtain ⟨hscd, _, hP, hfl⟩ := hraw_st _ hq'
        refine ⟨(shift3_cd.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id) |>.of_le (by simp)).comp q
            (hscd.comp q (shift3_cd.contDiffAt.comp q (contDiffAt_const.prodMk contDiffAt_id) |>.of_le (by simp))),
          hstep_maps μ hμ ε hε_ioo q hq, ?_, hfl⟩
        change (d.tube μ ε).P ((a_raw μ).s.embed ε (shift3 (z₀ μ) q)) =
          (a_raw μ).s.embed ε (shift3 (z₀ μ) (shift3 (-z₀ μ) ((a_raw μ).s.step ε (shift3 (z₀ μ) q))))
        rw [shift3_add_neg]; exact hP
    · intro q hq
      have h := hst_exp (shift3 (z₀ μ) q) (hshift_box μ hμ q hq)
      change shift3 (-z₀ μ) ((a_raw μ).s.step ε (shift3 (z₀ μ) q)) - q = _
      rw [show shift3 (-z₀ μ) ((a_raw μ).s.step ε (shift3 (z₀ μ) q)) - q =
          (a_raw μ).s.step ε (shift3 (z₀ μ) q) - shift3 (z₀ μ) q by
        rw [← shift3_neg_add (z₀ μ) q, shift3_sub, shift3_neg_add]]
      rw [ζ_shift3] at h
      exact h
  -- `G0`, `C^5` regularity of `offset, v, e, tr_loc`, and strong roots `k_loc, l_loc`.
  have hG0_loc : ∀ μ ∈ ball μ₀ δ_1, (values (a_loc μ) 0).2.1 = 0 := fun μ hμ => by
    change ((a_raw μ).coeff 0 (shift3 (z₀ μ) (layer (0 : Plane)))).2.1 = 0
    rw [← layer_shift, show ((0 : Plane).1, (0 : Plane).2 + z₀ μ) = (0, z₀ μ) by ext <;> simp]
    exact hz0_eq μ (ball_subset_ball hδ1_z hμ)
  have hG_fd_cd : ∀ w : Plane, ContDiffOn ℝ (5 : ℕ)
      (fun μ => fderiv ℝ (fun p : Plane => (values (a_loc μ) p).2.1) 0 w) (ball μ₀ δ_1) := fun w μ hμ => by
    let G_j : Λ × Plane → ℝ := fun q => ((a_loc q.1).coeff 0 (layer q.2)).2.1
    have hopen : IsOpen (ball μ₀ δ_1 ×ˢ (Ioo (-ε_1') ε_1' ×ˢ ball (0 : Three) r_box')) :=
      isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
    have hmem : (μ, (0 : ℝ), layer 0) ∈ ball μ₀ δ_1 ×ˢ (Ioo (-ε_1') ε_1' ×ˢ ball (0 : Three) r_box') := by
      rw [hlay0]; exact ⟨hμ, ⟨neg_lt_zero.mpr hε_1', hε_1'⟩, mem_ball_self hr_box'⟩
    have hGj : ContDiffAt ℝ (6 : ℕ) G_j (μ, 0) :=
      ((hcoeff_cd.contDiffAt (hopen.mem_nhds hmem)).snd.fst).comp
        (g := fun p : Λ × ℝ × Three => ((a_loc p.1).coeff p.2.1 p.2.2).2.1) (μ, (0 : Plane))
        (contDiffAt_fst.prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk
          ((hlay_cd.of_le (by simp : ((6 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp (μ, (0 : Plane)) contDiffAt_snd)))
    have hfd_at : ContDiffAt ℝ (5 : ℕ) (fun μ' => fderiv ℝ G_j (μ', 0) (0, w)) μ :=
      ((hGj.fderiv_right (m := (5 : ℕ)) (by norm_cast)).comp μ
        (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
    have hev : (fun μ' => fderiv ℝ (fun p : Plane => (values (a_loc μ') p).2.1) 0 w) =ᶠ[𝓝 μ]
        fun μ' => fderiv ℝ G_j (μ', 0) (0, w) := by
      filter_upwards [isOpen_ball.mem_nhds hμ] with μ' hμ'
      have hmem' : (μ', (0 : ℝ), layer 0) ∈ ball μ₀ δ_1 ×ˢ (Ioo (-ε_1') ε_1' ×ˢ ball (0 : Three) r_box') := by
        rw [hlay0]; exact ⟨hμ', ⟨neg_lt_zero.mpr hε_1', hε_1'⟩, mem_ball_self hr_box'⟩
      have hGj' : ContDiffAt ℝ (6 : ℕ) G_j (μ', 0) :=
        ((hcoeff_cd.contDiffAt (hopen.mem_nhds hmem')).snd.fst).comp
          (g := fun p : Λ × ℝ × Three => ((a_loc p.1).coeff p.2.1 p.2.2).2.1) (μ', (0 : Plane))
          (contDiffAt_fst.prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk
            ((hlay_cd.of_le (by simp : ((6 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp (μ', (0 : Plane)) contDiffAt_snd)))
      exact congrArg (fun T => T w) (((hGj'.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : Plane)
        ((hasFDerivAt_const μ' (0 : Plane)).prodMk (hasFDerivAt_id (0 : Plane)))).fderiv)
    exact (hfd_at.congr_of_eventuallyEq hev).contDiffWithinAt
  have hoff_cont : ContinuousOn (fun μ => offset (a_loc μ)) (ball μ₀ δ_1) := fun μ hμ => by
    have hopen : IsOpen (ball μ₀ δ_1 ×ˢ (Ioo (-ε_1') ε_1' ×ˢ ball (0 : Three) r_box')) :=
      isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
    have hmem : (μ, (0 : ℝ), (0 : Three)) ∈ ball μ₀ δ_1 ×ˢ (Ioo (-ε_1') ε_1' ×ˢ ball (0 : Three) r_box') :=
      ⟨hμ, ⟨neg_lt_zero.mpr hε_1', hε_1'⟩, mem_ball_self hr_box'⟩
    have hc := (hcoeff_cd.contDiffAt (hopen.mem_nhds hmem)).fst.continuousAt.comp
      (g := fun p : Λ × ℝ × Three => ((a_loc p.1).coeff p.2.1 p.2.2).1) (f := fun μ' => (μ', (0 : ℝ), (0 : Three)))
      (continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const))
    exact (hc.congr (Eventually.of_forall fun μ' => by change ((a_loc μ').coeff 0 0).1 = ((a_loc μ').coeff 0 (layer 0)).1; rw [hlay0])).continuousWithinAt
  have hv_cont : ContinuousOn (fun μ => v (a_loc μ)) (ball μ₀ δ_1) := fun μ hμ => by
    have hopen : IsOpen (ball μ₀ δ_1 ×ˢ (Ioo (-ε_1') ε_1' ×ˢ ball (0 : Three) r_box')) :=
      isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
    have hmem : (μ, (0 : ℝ), (0 : Three)) ∈ ball μ₀ δ_1 ×ˢ (Ioo (-ε_1') ε_1' ×ˢ ball (0 : Three) r_box') :=
      ⟨hμ, ⟨neg_lt_zero.mpr hε_1', hε_1'⟩, mem_ball_self hr_box'⟩
    have hc := (hcoeff_cd.contDiffAt (hopen.mem_nhds hmem)).snd.snd.continuousAt.comp
      (g := fun p : Λ × ℝ × Three => ((a_loc p.1).coeff p.2.1 p.2.2).2.2) (f := fun μ' => (μ', (0 : ℝ), (0 : Three)))
      (continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const))
    exact (hc.congr (Eventually.of_forall fun μ' => by change ((a_loc μ').coeff 0 0).2.2 = ((a_loc μ').coeff 0 (layer 0)).2.2; rw [hlay0])).continuousWithinAt
  have he_cont : ContinuousOn (fun μ => e (a_loc μ)) (ball μ₀ δ_1) := (hG_fd_cd (0, 1)).continuousOn
  let tr_loc : Λ → ℝ := fun μ => fderiv ℝ (fun p : Plane => (values (a_loc μ) p).2.1) 0 (1, 0)
  have htr_cont : ContinuousOn tr_loc (ball μ₀ δ_1) := (hG_fd_cd (1, 0)).continuousOn
  let det_loc : Λ → ℝ := fun μ => e (a_loc μ) * v (a_loc μ)
  let disc : Λ → ℝ := fun μ => tr_loc μ ^ 2 - 4 * det_loc μ
  let k_loc : Λ → ℝ := fun μ => (-tr_loc μ + Real.sqrt (disc μ)) / 2
  let l_loc : Λ → ℝ := fun μ => (-tr_loc μ - Real.sqrt (disc μ)) / 2
  have hdet_cont : ContinuousOn det_loc (ball μ₀ δ_1) := he_cont.mul hv_cont
  have hdisc_cont : ContinuousOn disc (ball μ₀ δ_1) := (htr_cont.pow 2).sub (continuousOn_const.mul hdet_cont)
  have hk_cont : ContinuousOn k_loc (ball μ₀ δ_1) :=
    (htr_cont.neg.add (Real.continuous_sqrt.comp_continuousOn hdisc_cont)).div_const 2
  have hl_cont : ContinuousOn l_loc (ball μ₀ δ_1) :=
    (htr_cont.neg.sub (Real.continuous_sqrt.comp_continuousOn hdisc_cont)).div_const 2
  -- At `μ₀`, `a_loc μ₀ = a_raw μ₀` (with shrunk boxes), so `e ≠ 0`, `disc = (k₀ - l₀)^2 > 0`, `k_loc = k₀ > 0`.
  have hvalues_eq_strong : ∀ μ ∈ ball μ₀ δ_1, ∀ k' l', strong d μ k' l' →
      a_loc μ = { s := { box := ball 0 r_box', collar := ball 0 r_col',
                         embed := (a_raw μ).s.embed, step := (a_raw μ).s.step },
                  χ := (a_raw μ).χ, quadratic := (a_raw μ).quadratic, coeff := (a_raw μ).coeff } ∧
      tr_loc μ = -(k' + l') ∧ det_loc μ = k' * l' ∧ disc μ = (k' - l') ^ 2 ∧
      k_loc μ = k' ∧ l_loc μ = l' := by
    intro μ hμ k' l' hst
    have hz := hz0_strong μ (ball_subset_ball (le_min hδ1_z hδ1_μ) hμ) k' l' hst
    have hEq : a_loc μ = { s := { box := ball 0 r_box', collar := ball 0 r_col',
                                  embed := (a_raw μ).s.embed, step := (a_raw μ).s.step },
                           χ := (a_raw μ).χ, quadratic := (a_raw μ).quadratic, coeff := (a_raw μ).coeff } := by
      dsimp only [a_loc]; simp [hz, shift3_zero]
    have had := (hraw_spec μ (ball_subset_ball hδ1_μ hμ)).2.2.2.2.2 k' l' hst
    have htr : tr_loc μ = -(k' + l') := by
      dsimp only [tr_loc]; rw [hEq]
      change fderiv ℝ (fun p : Plane => (values (a_raw μ) p).2.1) 0 (1, 0) = -(k' + l')
      linarith only [had.2.2.2.1, hst.2.2.2.1]
    have hdet : det_loc μ = k' * l' := by
      dsimp only [det_loc]; rw [hEq]
      change e (a_raw μ) * v (a_raw μ) = k' * l'
      linarith only [had.2.2.2.2.1, hst.2.2.2.2.1]
    have hds : disc μ = (k' - l') ^ 2 := by dsimp only [disc]; rw [htr, hdet]; ring
    have hsq : Real.sqrt (disc μ) = k' - l' := by
      rw [hds, Real.sqrt_sq (by linarith only [hst.2.2.2.2.2.2])]
    exact ⟨hEq, htr, hdet, hds,
      by dsimp only [k_loc]; rw [htr, hsq]; ring,
      by dsimp only [l_loc]; rw [htr, hsq]; ring⟩
  have h0_s := hvalues_eq_strong μ₀ (mem_ball_self hδ_1) k₀ l₀ hstr
  have he0_loc : e (a_loc μ₀) ≠ 0 := by
    rw [h0_s.1]; exact he0_ne
  have hdisc0_pos : 0 < disc μ₀ := by rw [h0_s.2.2.2.1]; exact sq_pos_of_pos (by linarith only [hstr.2.2.2.2.2.2])
  have hk0_pos : 0 < k_loc μ₀ := by rw [h0_s.2.2.2.2.1]; exact hstr.2.2.2.2.2.1
  have hnhd_ok : ∀ᶠ μ in 𝓝 μ₀, e (a_loc μ) ≠ 0 ∧ 0 < disc μ ∧ 0 < k_loc μ := by
    have h1 := (he_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ_1))).eventually_ne he0_loc
    have h2 := (hdisc_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ_1))).eventually (isOpen_Ioi.mem_nhds hdisc0_pos)
    have h3 := (hk_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ_1))).eventually (isOpen_Ioi.mem_nhds hk0_pos)
    filter_upwards [h1, h2, h3] with μ a b c; exact ⟨a, b, c⟩
  obtain ⟨δ_ok, hδ_ok, hδ_ok_spec⟩ := Metric.eventually_nhds_iff.mp hnhd_ok
  let δ_a0 : ℝ := min δ_1 δ_ok
  have hδ_a0 : 0 < δ_a0 := lt_min hδ_1 hδ_ok
  let A0 : AdaptedLocalData d μ₀ :=
    { δ_a := δ_a0, ε_a := ε_1', r_box := r_box', r_col := r_col'
      a := a_loc, k_loc := k_loc, l_loc := l_loc
      hδ_a := hδ_a0, hε_a := hε_1', hr_box := hr_box', hr_col := hr_bc
      embed_cd := hemb_cd.mono (prod_mono (ball_subset_ball (min_le_left _ _)) Subset.rfl)
      step_cd := hstep_cd.mono (prod_mono (ball_subset_ball (min_le_left _ _)) Subset.rfl)
      quad_cd := hquad_cd.mono (prod_mono (ball_subset_ball (min_le_left _ _)) Subset.rfl)
      coeff_cd := hcoeff_cd.mono (prod_mono (ball_subset_ball (min_le_left _ _)) Subset.rfl)
      χ_cd := hχ_cd.mono (prod_mono (ball_subset_ball (min_le_left _ _)) Subset.rfl)
      off_cont := hoff_cont.mono (ball_subset_ball (min_le_left _ _))
      v_cont := hv_cont.mono (ball_subset_ball (min_le_left _ _))
      e_cont := he_cont.mono (ball_subset_ball (min_le_left _ _))
      k_cont := hk_cont.mono (ball_subset_ball (min_le_left _ _))
      l_cont := hl_cont.mono (ball_subset_ball (min_le_left _ _))
      box_eq := fun _ _ => rfl
      collar_eq := fun _ _ => rfl
      exp_spec := fun μ hμ => hexp_loc μ (ball_subset_ball (min_le_left _ _) hμ)
      G0 := fun μ hμ => hG0_loc μ (ball_subset_ball (min_le_left _ _) hμ)
      e_ne := fun μ hμ => (hδ_ok_spec (lt_of_lt_of_le (mem_ball.mp hμ) (min_le_right _ _))).1
      k_pos := fun μ hμ => (hδ_ok_spec (lt_of_lt_of_le (mem_ball.mp hμ) (min_le_right _ _))).2.2
      l_lt_k := fun μ hμ => by
        have hd := (hδ_ok_spec (lt_of_lt_of_le (mem_ball.mp hμ) (min_le_right _ _))).2.1
        have hsq : 0 < Real.sqrt (disc μ) := Real.sqrt_pos.mpr hd
        dsimp only [k_loc, l_loc]; linarith only [hsq]
      kl_sum := fun μ _ => by dsimp only [k_loc, l_loc, tr_loc]; ring
      kl_prod := fun μ hμ => by
        have hd := (hδ_ok_spec (lt_of_lt_of_le (mem_ball.mp hμ) (min_le_right _ _))).2.1
        dsimp only [k_loc, l_loc, disc, det_loc]
        nlinarith only [Real.sq_sqrt hd.le] }
  -- Use `A0.exists_heightInverse` to get `InjOn (step ε)` on a slightly shrunk `r_box''`.
  obtain ⟨I0⟩ := A0.exists_heightInverse
  have hstep_A0_cont : ContinuousAt (fun p : Λ × ℝ × Three => (A0.a p.1).s.step p.2.1 p.2.2) (μ₀, 0, 0) :=
    (A0.step_cd.contDiffAt ((isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)).mem_nhds
      ⟨mem_ball_self A0.hδ_a, ⟨neg_lt_zero.mpr A0.hε_a, A0.hε_a⟩, mem_ball_self A0.hr_box⟩)).continuousAt
  obtain ⟨ρ_inj, hρ_inj, hρ_inj_bd⟩ := Metric.eventually_nhds_iff.mp
    (hstep_A0_cont.eventually (show ball (0 : Three) I0.r_inj ∈ 𝓝 ((A0.a μ₀).s.step 0 0) by
      rw [show (A0.a μ₀).s.step 0 0 = (0 : Three) by
        change shift3 (-z₀ μ₀) ((a_raw μ₀).s.step 0 (shift3 (z₀ μ₀) 0)) = 0
        rw [hz0_0, shift3_zero, hstep0_eq, neg_zero, shift3_zero]]
      exact Metric.ball_mem_nhds (0 : Three) I0.hr_inj))
  let δ_2 : ℝ := min I0.δ_inv ρ_inj
  let ε_2 : ℝ := min I0.ε_inv ρ_inj
  let r_box'' : ℝ := min I0.r_inj ρ_inj
  have hδ_2 : 0 < δ_2 := lt_min I0.hδ_inv hρ_inj
  have hε_2 : 0 < ε_2 := lt_min I0.hε_inv hρ_inj
  have hr_box'' : 0 < r_box'' := lt_min I0.hr_inj hρ_inj
  have hδ2_a0 : δ_2 ≤ A0.δ_a := (min_le_left _ _).trans I0.hδ_le
  have hε2_a0 : ε_2 ≤ A0.ε_a := (min_le_left _ _).trans I0.hε_le
  have hr_box''_a0 : r_box'' ≤ r_box' := (min_le_left _ _).trans I0.hr_inj_le
  have hr_box''_col : r_box'' < r_col' := hr_box''_a0.trans_lt hr_bc
  let a_fin : Λ → Adapted E := fun μ =>
    { s := { box := ball 0 r_box'', collar := ball 0 r_col',
             embed := (a_loc μ).s.embed, step := (a_loc μ).s.step }
      χ := (a_loc μ).χ, quadratic := (a_loc μ).quadratic, coeff := (a_loc μ).coeff }
  let A : AdaptedLocalData d μ₀ :=
    { δ_a := δ_2, ε_a := ε_2, r_box := r_box'', r_col := r_col'
      a := a_fin, k_loc := k_loc, l_loc := l_loc
      hδ_a := hδ_2, hε_a := hε_2, hr_box := hr_box'', hr_col := hr_box''_col
      embed_cd := A0.embed_cd.mono (prod_mono (ball_subset_ball hδ2_a0) (prod_mono (Ioo_subset_Ioo (neg_le_neg hε2_a0) hε2_a0) Subset.rfl))
      step_cd := A0.step_cd.mono (prod_mono (ball_subset_ball hδ2_a0) (prod_mono (Ioo_subset_Ioo (neg_le_neg hε2_a0) hε2_a0) (ball_subset_ball hr_box''_a0)))
      quad_cd := A0.quad_cd.mono (prod_mono (ball_subset_ball hδ2_a0) (ball_subset_ball hr_box''_a0))
      coeff_cd := A0.coeff_cd.mono (prod_mono (ball_subset_ball hδ2_a0) (prod_mono (Ioo_subset_Ioo (neg_le_neg hε2_a0) hε2_a0) (ball_subset_ball hr_box''_a0)))
      χ_cd := A0.χ_cd.mono (prod_mono (ball_subset_ball hδ2_a0) (ball_subset_ball hr_box''_a0))
      off_cont := A0.off_cont.mono (ball_subset_ball hδ2_a0)
      v_cont := A0.v_cont.mono (ball_subset_ball hδ2_a0)
      e_cont := A0.e_cont.mono (ball_subset_ball hδ2_a0)
      k_cont := A0.k_cont.mono (ball_subset_ball hδ2_a0)
      l_cont := A0.l_cont.mono (ball_subset_ball hδ2_a0)
      box_eq := fun _ _ => rfl
      collar_eq := fun _ _ => rfl
      exp_spec := fun μ hμ ε hε => by
        obtain ⟨⟨_, hcol, _, hemb, hreg, hst⟩, hexp⟩ :=
          A0.exp_spec μ (ball_subset_ball hδ2_a0 hμ) ε ⟨hε.1, hε.2.trans_le hε2_a0⟩
        exact ⟨⟨⟨r_box'', hr_box'', rfl⟩, hcol, ball_subset_ball hr_box''_col.le, hemb, hreg,
          fun q hq => hst q (ball_subset_ball hr_box''_a0 hq)⟩,
          fun q hq => hexp q (ball_subset_ball hr_box''_a0 hq)⟩
      G0 := fun μ hμ => A0.G0 μ (ball_subset_ball hδ2_a0 hμ)
      e_ne := fun μ hμ => A0.e_ne μ (ball_subset_ball hδ2_a0 hμ)
      k_pos := fun μ hμ => A0.k_pos μ (ball_subset_ball hδ2_a0 hμ)
      l_lt_k := fun μ hμ => A0.l_lt_k μ (ball_subset_ball hδ2_a0 hμ)
      kl_sum := fun μ hμ => A0.kl_sum μ (ball_subset_ball hδ2_a0 hμ)
      kl_prod := fun μ hμ => A0.kl_prod μ (ball_subset_ball hδ2_a0 hμ) }
  refine ⟨A, τ_min, hτ_min, ?_, ?_, ?_⟩
  · intro μ hμ k' l' hst
    have hμ1 : μ ∈ ball μ₀ δ_1 := ball_subset_ball (hδ2_a0.trans (min_le_left _ _)) hμ
    have hs := hvalues_eq_strong μ hμ1 k' l' hst
    have had := (hraw_spec μ (ball_subset_ball hδ1_μ hμ1)).2.2.2.2.2 k' l' hst
    have hsub_b : ball (0 : Three) r_box'' ⊆ ball (0 : Three) r_box :=
      ball_subset_ball (hr_box''_a0.trans ((min_le_left _ _).trans ((half_le_self hr_col'.le).trans (min_le_left _ _)) |>.trans (half_le_self hr_box.le)))
    have hsub_c : ball (0 : Three) r_col' ⊆ ball (0 : Three) r_col :=
      ball_subset_ball ((min_le_left _ _).trans ((half_le_self hr_box.le).trans hr_col.le))
    have hval_eq : values (a_fin μ) = values (a_raw μ) := by
      funext u; change (a_loc μ).coeff 0 (layer u) = (a_raw μ).coeff 0 (layer u); rw [hs.1]
    have hol : onLayer d μ (a_fin μ) := by
      refine ⟨by change (a_loc μ).χ 0 = 0; rw [hs.1]; exact had.1.1, fun u hu => ?_⟩
      have hu' : layer u ∈ (a_raw μ).s.box := by
        rw [(hraw_spec μ (ball_subset_ball hδ1_μ hμ1)).1]; exact hsub_b hu
      have hh := had.1.2 u hu'
      have hχeq : (a_fin μ).χ = (a_raw μ).χ := by change (a_loc μ).χ = (a_raw μ).χ; rw [hs.1]
      have hemb_eq : (a_fin μ).s.embed = (a_raw μ).s.embed := by change (a_loc μ).s.embed = (a_raw μ).s.embed; rw [hs.1]
      simpa only [hχeq, hemb_eq, hval_eq] using hh
    refine ⟨⟨hol, by rw [hval_eq]; exact had.2.1,
      by dsimp only [e]; rw [hval_eq]; exact had.2.2.1,
      by rw [hval_eq]; exact had.2.2.2.1,
      by dsimp only [e, v]; rw [hval_eq]; exact had.2.2.2.2.1,
      fun ε hε => ?_⟩, hs.2.2.2.2.1⟩
    have hex := (A.exp_spec μ hμ ε hε).1
    have hε_raw : ε ∈ Ico 0 ε₁ := ⟨hε.1, (hε.2.trans_le hε2_a0).trans_le hε1'_ε1⟩
    refine ⟨hex, fun q hq => ?_⟩
    have hq_raw : q ∈ (a_raw μ).s.box := by rw [(hraw_spec μ (ball_subset_ball hδ1_μ hμ1)).1]; exact hsub_b hq
    have h2 := (had.2.2.2.2.2 ε hε_raw).2 q hq_raw
    have hst_eq : (A.a μ).s.step = (a_raw μ).s.step := by change (a_loc μ).s.step = (a_raw μ).s.step; rw [hs.1]
    have hemb_eq : (A.a μ).s.embed = (a_raw μ).s.embed := by change (a_loc μ).s.embed = (a_raw μ).s.embed; rw [hs.1]
    have hq_eq : (A.a μ).quadratic = (a_raw μ).quadratic := by change (a_loc μ).quadratic = (a_raw μ).quadratic; rw [hs.1]
    have hc_eq : (A.a μ).coeff = (a_raw μ).coeff := by change (a_loc μ).coeff = (a_raw μ).coeff; rw [hs.1]
    simpa only [hst_eq, hemb_eq, hq_eq, hc_eq] using h2
  · intro μ hμ ε hε q₁ hq₁ q₂ hq₂ heq
    have hμI : μ ∈ ball μ₀ I0.δ_inv := ball_subset_ball (min_le_left _ _) hμ
    have hεI : ε ∈ Ioo (-I0.ε_inv) I0.ε_inv :=
      ⟨by linarith only [hε.1, I0.hε_inv], hε.2.trans_le (min_le_left _ _)⟩
    have hmap : ∀ q ∈ ball (0 : Three) r_box'', (A0.a μ).s.step ε q ∈ ball (0 : Three) I0.r_inj := fun q hq => by
      rw [mem_ball]; refine hρ_inj_bd (y := (μ, ε, q)) ?_
      have hq_lt : dist q 0 < ρ_inj := lt_of_lt_of_le (mem_ball.mp hq) (min_le_right _ _)
      exact max_lt (lt_of_lt_of_le (mem_ball.mp hμ) (min_le_right _ _))
        (max_lt (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hε.1]; exact hε.2.trans_le (min_le_right _ _)) hq_lt)
    have hq1I : q₁ ∈ ball (0 : Three) I0.r_inj := ball_subset_ball (min_le_left _ _) hq₁
    have hq2I : q₂ ∈ ball (0 : Three) I0.r_inj := ball_subset_ball (min_le_left _ _) hq₂
    have h1 := I0.stepInv_step μ hμI ε hεI q₁ hq1I (hmap q₁ hq₁)
    have h2 := I0.stepInv_step μ hμI ε hεI q₂ hq2I (hmap q₂ hq₂)
    rw [← h1, ← h2]
    exact congrArg (I0.stepInv μ ε) heq
  · intro μ hμ ε hε q hq t γ hfl
    have hμ1 : μ ∈ ball μ₀ δ_1 := ball_subset_ball (hδ2_a0.trans (min_le_left _ _)) hμ
    have hμf : μ ∈ ball μ₀ δ_f := ball_subset_ball ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hμ1
    have hεf : ε ∈ Ico 0 ε_f := ⟨hε.1, (hε.2.trans_le (hε2_a0.trans ((min_le_left _ _).trans (min_le_right _ _))))⟩
    have hε_ioo : ε ∈ Ioo (-ε_1') ε_1' := ⟨by linarith only [hε.1, hε_1'], hε.2.trans_le hε2_a0⟩
    have hx := hemb_rf μ hμ1 ε hε_ioo q (ball_subset_ball hr_box''_col.le hq)
    exact hτ_lb_raw μ hμf ε hεf _ hx t γ hfl

/-! ### 5. Full theorem assembly -/

/-- Proof of `Passage24.theorem_2_4` by two-level finite compact covering. -/
theorem theorem_2_4_proof {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) (K : Set Λ) (k l : Λ → ℝ) (hc : IsCompact K)
    (h : ∀ μ ∈ K, strong d μ (k μ) (l μ)) :
    ∃ (a : Λ → Adapted E) (ε₁ : ℝ), 0 < ε₁ ∧ (∀ μ ∈ K, adapted d μ (a μ) ε₁) ∧
    ∀ R₀ : ℝ, 0 < R₀ →
      ∃ (ε₀ C δ ρ : ℝ), 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧ 0 < C ∧ 0 < δ ∧ 0 < ρ ∧
      ∀ μ ∈ K, ∃ p, regular (a μ).s p ∧
      ∀ ε ∈ Ioo 0 ε₀, ∃ L R A curve,
        passage (d.tube μ ε) (a μ).s ε C δ p L R A ∧
        central (a μ) p L R (k μ) ε R₀ C ρ curve ∧
        suspends (d.tube μ ε) (a μ) p L R ε R₀ δ curve A := by
  by_cases hK : K.Nonempty
  · -- Level 1: finite compact cover of `K` by `ball μ_i (A_i.δ_a / 2)`.
    choose A_of τ_of hτ_of had_of hinj_of hlb_of using
      fun (μ : K) => exists_adapted_local_data d μ.1 (h μ.1 μ.2)
    obtain ⟨s₁_set, hs₁_sub, hs₁_fin, hs₁_cov⟩ := hc.elim_finite_subcover_image
      (c := fun μ : K => ball μ.1 ((A_of μ).δ_a / 2))
      (fun _ _ => isOpen_ball)
      (fun μ hμ => mem_iUnion₂.mpr ⟨⟨μ, hμ⟩, mem_univ _, mem_ball_self (half_pos (A_of ⟨μ, hμ⟩).hδ_a)⟩)
    let s₁_fin := hs₁_fin.toFinset
    have hs₁_ne : s₁_fin.Nonempty := by
      obtain ⟨μ₀, hμ₀⟩ := hK
      rcases mem_iUnion₂.mp (hs₁_cov hμ₀) with ⟨i, hi, _⟩
      exact ⟨i, hs₁_fin.mem_toFinset.mpr hi⟩
    let idx_of : ∀ μ ∈ K, K := fun μ hμ => (mem_iUnion₂.mp (hs₁_cov hμ)).choose
    have hidx_mem : ∀ μ (hμ : μ ∈ K), idx_of μ hμ ∈ s₁_fin := fun μ hμ =>
      hs₁_fin.mem_toFinset.mpr (mem_iUnion₂.mp (hs₁_cov hμ)).choose_spec.1
    have hidx_ball : ∀ μ (hμ : μ ∈ K), μ ∈ ball (idx_of μ hμ).1 ((A_of (idx_of μ hμ)).δ_a / 2) := fun μ hμ =>
      (mem_iUnion₂.mp (hs₁_cov hμ)).choose_spec.2
    let dummy : Adapted E := ⟨⟨∅, ∅, fun _ _ => 0, fun _ _ => 0⟩, id, fun _ => 0, fun _ _ => 0⟩
    let a : Λ → Adapted E := fun μ =>
      if hμ : μ ∈ K then (A_of (idx_of μ hμ)).a μ else dummy
    let ε₁ : ℝ := s₁_fin.inf' hs₁_ne (fun i => (A_of i).ε_a)
    have hε₁ : 0 < ε₁ := (Finset.lt_inf'_iff hs₁_ne).mpr fun i _ => (A_of i).hε_a
    refine ⟨a, ε₁, hε₁, ?_, ?_⟩
    · intro μ hμ
      dsimp only [a]; rw [dite_eq_left hμ]
      have hμ_b : μ ∈ ball (idx_of μ hμ).1 (A_of (idx_of μ hμ)).δ_a :=
        ball_subset_ball (half_le_self (A_of (idx_of μ hμ)).hδ_a.le) (hidx_ball μ hμ)
      exact adapted_mono (Finset.inf'_le (fun i => (A_of i).ε_a) (hidx_mem μ hμ))
        (had_of (idx_of μ hμ) μ hμ_b (k μ) (l μ) (h μ hμ)).1
    -- Level 2: given `R₀ > 0`, cover each compact `K_i = K ∩ closedBall i.1 (A_i.δ_a / 2)`.
    · intro R₀ hR₀
      have hlocal : ∀ (i : K),
          ∃ (ε_i C_i δ_i ρ_i : ℝ), 0 < ε_i ∧ 0 < C_i ∧ 0 < δ_i ∧ 0 < ρ_i ∧
            ∀ μ ∈ K ∩ closedBall i.1 ((A_of i).δ_a / 2), ∃ p, regular ((A_of i).a μ).s p ∧
            ∀ ε ∈ Ioo 0 ε_i, ∃ L R A_st curve,
              passage (d.tube μ ε) ((A_of i).a μ).s ε C_i δ_i p L R A_st ∧
              central ((A_of i).a μ) p L R (k μ) ε R₀ C_i ρ_i curve ∧
              suspends (d.tube μ ε) ((A_of i).a μ) p L R ε R₀ δ_i curve A_st := by
        intro i
        let K_i : Set Λ := K ∩ closedBall i.1 ((A_of i).δ_a / 2)
        have hKi_cp : IsCompact K_i := hc.inter_right isClosed_closedBall
        have hKi_ne : K_i.Nonempty := ⟨i.1, i.2, mem_closedBall_self (half_pos (A_of i).hδ_a).le⟩
        have hpt : ∀ (q : K_i),
            ∃ (δ_q ε_q C_q d_q ρ_q : ℝ), 0 < δ_q ∧ 0 < ε_q ∧ 0 < C_q ∧ 0 < d_q ∧ 0 < ρ_q ∧
              ∀ μ ∈ ball q.1 δ_q ∩ K_i, ∃ p, regular ((A_of i).a μ).s p ∧
              ∀ ε ∈ Ioo 0 ε_q, ∃ L R A_st curve,
                passage (d.tube μ ε) ((A_of i).a μ).s ε C_q d_q p L R A_st ∧
                central ((A_of i).a μ) p L R (k μ) ε R₀ C_q ρ_q curve ∧
                suspends (d.tube μ ε) ((A_of i).a μ) p L R ε R₀ d_q curve A_st := by
          intro q
          let A_q : AdaptedLocalData d q.1 := (A_of i).recenter q.2.2
          have hsub_q : ball q.1 A_q.δ_a ⊆ ball i.1 (A_of i).δ_a := fun μ hμ => by
            rw [mem_ball]
            calc dist μ i.1 ≤ dist μ q.1 + dist q.1 i.1 := dist_triangle μ q.1 i.1
              _ < (A_of i).δ_a / 2 + (A_of i).δ_a / 2 :=
                  add_lt_add_of_lt_of_le (mem_ball.mp hμ) (mem_closedBall.mp q.2.2)
              _ = (A_of i).δ_a := add_halves _
          obtain ⟨I_q⟩ := A_q.exists_heightInverse
          obtain ⟨G_q, _⟩ := exists_inward_graphs A_q I_q (γ_req := 1) one_pos
          have hinj_q : ∀ μ ∈ ball q.1 A_q.δ_a, ∀ ε ∈ Ico 0 A_q.ε_a, InjOn ((A_q.a μ).s.step ε) (A_q.a μ).s.box :=
            fun μ hμ ε hε => hinj_of i μ (hsub_q hμ) ε hε
          obtain ⟨S_q⟩ := exists_outward_sheet_data A_q I_q G_q hR₀ hinj_q
          obtain ⟨O_q⟩ := exists_outward_curve_data S_q
          refine ⟨O_q.δ_cur, O_q.ε_cur, S_q.C_out, O_q.c_cnt * τ_of i, S_q.ρ_out,
            O_q.hδ_cur, O_q.hε_cur, S_q.hC_out, mul_pos O_q.hc_cnt (hτ_of i), S_q.hρ_out, ?_⟩
          intro μ ⟨hμ_cur, hμ_Ki⟩
          have hμ_out : μ ∈ ball q.1 S_q.δ_out := ball_subset_ball O_q.hδ_le hμ_cur
          have hμ_a : μ ∈ ball q.1 A_q.δ_a := ball_subset_ball S_q.hδ_a hμ_out
          have hk_eq : A_q.k_loc μ = k μ := (had_of i μ (hsub_q hμ_a) (k μ) (l μ) (h μ hμ_Ki.1)).2
          refine ⟨S_q.p μ, S_q.hreg μ hμ_out, fun ε hε => ?_⟩
          have hε_out : ε ∈ Ioo 0 S_q.ε_out := ⟨hε.1, hε.2.trans_le O_q.hε_le⟩
          have hε_a : ε ∈ Ico 0 A_q.ε_a := ⟨hε.1.le, hε_out.2.trans_le S_q.hε_le_a⟩
          obtain ⟨A_st, hpass, hsusp⟩ := Suspension.exists_local_suspension A_q I_q G_q R₀ S_q O_q hμ_cur
            (h μ hμ_Ki.1).1.1.1 hε (hτ_of i) (hlb_of i μ (hsub_q hμ_a) ε hε_a)
          have hcent := S_q.hcentral μ hμ_out ε hε_out
          rw [hk_eq] at hcent
          exact ⟨S_q.L μ ε, S_q.R μ ε, A_st, S_q.C.curve μ (Real.sqrt ε), hpass, hcent, hsusp⟩
        choose δ_q ε_q C_q d_q ρ_q hδ_q hε_q hC_q hd_q hρ_q hspec_q using hpt
        obtain ⟨t_set, _, ht_fin, ht_cov⟩ := hKi_cp.elim_finite_subcover_image
          (c := fun q : K_i => ball q.1 (δ_q q))
          (fun _ _ => isOpen_ball)
          (fun μ hμ => mem_iUnion₂.mpr ⟨⟨μ, hμ⟩, mem_univ _, mem_ball_self (hδ_q ⟨μ, hμ⟩)⟩)
        let t_fin := ht_fin.toFinset
        have ht_ne : t_fin.Nonempty := by
          obtain ⟨μ₀, hμ₀⟩ := hKi_ne
          rcases mem_iUnion₂.mp (ht_cov hμ₀) with ⟨q, hq, _⟩
          exact ⟨q, ht_fin.mem_toFinset.mpr hq⟩
        let ε_i_raw : ℝ := t_fin.inf' ht_ne ε_q
        let C_i : ℝ := t_fin.sup' ht_ne C_q
        let δ_i : ℝ := t_fin.inf' ht_ne d_q
        let ρ_i : ℝ := t_fin.inf' ht_ne ρ_q
        have hε_i_raw : 0 < ε_i_raw := (Finset.lt_inf'_iff ht_ne).mpr fun q _ => hε_q q
        have hC_i : 0 < C_i := by obtain ⟨q, hq⟩ := ht_ne; exact (hC_q q).trans_le (Finset.le_sup' C_q hq)
        have hδ_i : 0 < δ_i := (Finset.lt_inf'_iff ht_ne).mpr fun q _ => hd_q q
        have hρ_i : 0 < ρ_i := (Finset.lt_inf'_iff ht_ne).mpr fun q _ => hρ_q q
        let ε_i : ℝ := min ε_i_raw ((ρ_i / (2 * C_i)) ^ 2)
        refine ⟨ε_i, C_i, δ_i, ρ_i, lt_min hε_i_raw (sq_pos_of_pos (by positivity)), hC_i, hδ_i, hρ_i, ?_⟩
        intro μ hμ
        rcases mem_iUnion₂.mp (ht_cov hμ) with ⟨q, hq, hμq⟩
        have hqt : q ∈ t_fin := ht_fin.mem_toFinset.mpr hq
        obtain ⟨p, hreg, hε_spec⟩ := hspec_q q μ ⟨hμq, hμ⟩
        refine ⟨p, hreg, fun ε hε => ?_⟩
        have hε_in : ε ∈ Ioo 0 (ε_q q) :=
          ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (Finset.inf'_le ε_q hqt))⟩
        obtain ⟨L, R, A_st, curve, hpass, hcent, hsusp⟩ := hε_spec ε hε_in
        have hsq_lt : Real.sqrt ε < ρ_i / (2 * C_i) := by
          have h1 : ε < (ρ_i / (2 * C_i)) ^ 2 := hε.2.trans_le (min_le_right _ _)
          calc Real.sqrt ε < Real.sqrt ((ρ_i / (2 * C_i)) ^ 2) := Real.sqrt_lt_sqrt hε.1.le h1
            _ = ρ_i / (2 * C_i) := Real.sqrt_sq (by positivity)
        have hC_small : C_q q * Real.sqrt ε < ρ_i := by
          calc C_q q * Real.sqrt ε ≤ C_i * Real.sqrt ε :=
                mul_le_mul_of_nonneg_right (Finset.le_sup' C_q hqt) (Real.sqrt_nonneg _)
            _ < C_i * (ρ_i / (2 * C_i)) := mul_lt_mul_of_pos_left hsq_lt hC_i
            _ = ρ_i / 2 := by field_simp [hC_i.ne']
            _ < ρ_i := half_lt_self hρ_i
        exact ⟨L, R, A_st, curve,
          passage_mono hε.1.le (Finset.le_sup' C_q hqt) (Finset.inf'_le d_q hqt) hpass,
          central_mono hε.1 (Finset.le_sup' C_q hqt) (Finset.inf'_le ρ_q hqt) hC_small hcent,
          suspends_mono (Finset.inf'_le d_q hqt) hsusp⟩
      choose ε_i C_i δ_i ρ_i hε_i hC_i hδ_i hρ_i hspec_i using hlocal
      let ε_cur_all : ℝ := s₁_fin.inf' hs₁_ne ε_i
      let C : ℝ := s₁_fin.sup' hs₁_ne C_i
      let δ : ℝ := s₁_fin.inf' hs₁_ne δ_i
      let ρ : ℝ := s₁_fin.inf' hs₁_ne ρ_i
      have hε_cur_all : 0 < ε_cur_all := (Finset.lt_inf'_iff hs₁_ne).mpr fun i _ => hε_i i
      have hC : 0 < C := by
        obtain ⟨i, hi⟩ := hs₁_ne; exact (hC_i i).trans_le (Finset.le_sup' C_i hi)
      have hδ : 0 < δ := (Finset.lt_inf'_iff hs₁_ne).mpr fun i _ => hδ_i i
      have hρ : 0 < ρ := (Finset.lt_inf'_iff hs₁_ne).mpr fun i _ => hρ_i i
      let ε₀ : ℝ := min (min ε₁ ε_cur_all) ((ρ / (2 * C)) ^ 2)
      have hε₀ : 0 < ε₀ := lt_min (lt_min hε₁ hε_cur_all) (sq_pos_of_pos (by positivity))
      refine ⟨ε₀, C, δ, ρ, hε₀, (min_le_left _ _).trans (min_le_left _ _), hC, hδ, hρ, ?_⟩
      intro μ hμ
      let i := idx_of μ hμ
      have hi : i ∈ s₁_fin := hidx_mem μ hμ
      have hμ_Ki : μ ∈ K ∩ closedBall i.1 ((A_of i).δ_a / 2) := ⟨hμ, ball_subset_closedBall (hidx_ball μ hμ)⟩
      obtain ⟨p, hreg, hε_spec⟩ := hspec_i i μ hμ_Ki
      have ha_eq : a μ = (A_of i).a μ := by dsimp only [a]; exact dite_eq_left hμ
      rw [ha_eq]
      refine ⟨p, hreg, fun ε hε => ?_⟩
      have hε_in : ε ∈ Ioo 0 (ε_i i) :=
        ⟨hε.1, hε.2.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (Finset.inf'_le ε_i hi))⟩
      obtain ⟨L, R, A_st, curve, hpass, hcent, hsusp⟩ := hε_spec ε hε_in
      have hsq_lt : Real.sqrt ε < ρ / (2 * C) := by
        have h1 : ε < (ρ / (2 * C)) ^ 2 := hε.2.trans_le (min_le_right _ _)
        calc Real.sqrt ε < Real.sqrt ((ρ / (2 * C)) ^ 2) := Real.sqrt_lt_sqrt hε.1.le h1
          _ = ρ / (2 * C) := Real.sqrt_sq (by positivity)
      have hC_small : C_i i * Real.sqrt ε < ρ := by
        calc C_i i * Real.sqrt ε ≤ C * Real.sqrt ε :=
              mul_le_mul_of_nonneg_right (Finset.le_sup' C_i hi) (Real.sqrt_nonneg _)
          _ < C * (ρ / (2 * C)) := mul_lt_mul_of_pos_left hsq_lt hC
          _ = ρ / 2 := by field_simp [hC.ne']
          _ < ρ := half_lt_self hρ
      exact ⟨L, R, A_st, curve,
        passage_mono hε.1.le (Finset.le_sup' C_i hi) (Finset.inf'_le δ_i hi) hpass,
        central_mono hε.1 (Finset.le_sup' C_i hi) (Finset.inf'_le ρ_i hi) hC_small hcent,
        suspends_mono (Finset.inf'_le δ_i hi) hsusp⟩
  · -- Empty `K` case.
    let dummy : Adapted E := ⟨⟨∅, ∅, fun _ _ => 0, fun _ _ => 0⟩, id, fun _ => 0, fun _ _ => 0⟩
    refine ⟨fun _ => dummy, 1, one_pos, fun μ hμ => absurd ⟨μ, hμ⟩ hK, fun _ _ => ?_⟩
    exact ⟨1, 1, 1, 1, one_pos, le_rfl, one_pos, one_pos, one_pos, fun μ hμ => absurd ⟨μ, hμ⟩ hK⟩

end Passage24.Proof
