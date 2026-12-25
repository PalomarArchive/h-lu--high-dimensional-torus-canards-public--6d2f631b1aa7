module

public import Passage24.Statement
public import Passage24.Proof.SeeleyAndCentre
public import Passage24.Proof.CentreManifold
public import Passage24.Proof.InvariantGraph
public import Passage24.Proof.GlobalGraph

/-!
# Local Parametric `C^r` Centre Manifold (Theorem 2.4, Lemma 2.2 Step 1)

From `simpleFold d μ₀` and any `r ≥ 2`, builds a local parametric `C^r` centre slice
`(embed₀, step₀)` and fixed-surface coordinate map `q_surf` using:
- Seeley half-space extension (`exists_seeley_extension_at`) of `(μ, ε, y) ↦ (d.tube μ ε).P y`,
- Hyperbolic splitting (`exists_hyperbolic_splitting`) and adapted Lyapunov norms (`AdaptedSpace`),
- Rescaled centre shear norm (`shear_three_rescaled_norm`),
- Smooth compactly supported cutoff (`exists_small_cutoff`) with parameter rescaling `σ`,
- Global `C^r` invariant graph (`exists_global_invariant_graph`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff

namespace Passage24.Proof

/-! ### Helper 1: Continuous left inverse implies topological embedding -/

private lemma isEmbedding_of_continuous_leftInverse {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → X}
    (hf : Continuous f) (hg : Continuous g) (hinv : Function.LeftInverse g f) :
    Topology.IsEmbedding f := by
  refine ⟨⟨?_⟩, hinv.injective⟩
  rw [TopologicalSpace.ext_iff]
  intro s
  constructor
  · intro hs
    exact ⟨g ⁻¹' s, hs.preimage hg, by ext x; simp [hinv x]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ht.preimage hf

/-! ### Helper 2: Spectral projection has rank 3 -/

private lemma spectral_proj_finrank_eq_three {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) (μ : Λ) (w : Plane) (hspec : spectral d μ w) :
    Module.finrank ℝ (LinearMap.range (d.proj μ w).toLinearMap) = 3 := by
  obtain ⟨hD_inj, _, _, hproj_idem, _, ⟨z, hz_not, _, hproj_iff⟩, _⟩ := hspec
  let D := fderiv ℝ (d.surface μ) w
  let T : Three →ₗ[ℝ] E :=
    { toFun := fun q => D (q.1, q.2.1) + q.2.2 • z
      map_add' := fun a b => by
        change D (a.1 + b.1, a.2.1 + b.2.1) + (a.2.2 + b.2.2) • z =
          (D (a.1, a.2.1) + a.2.2 • z) + (D (b.1, b.2.1) + b.2.2 • z)
        rw [show ((a.1 + b.1, a.2.1 + b.2.1) : Plane) = (a.1, a.2.1) + (b.1, b.2.1) from rfl,
          map_add, add_smul]
        abel
      map_smul' := fun c a => by
        change D (c * a.1, c * a.2.1) + (c * a.2.2) • z = c • (D (a.1, a.2.1) + a.2.2 • z)
        rw [show ((c * a.1, c * a.2.1) : Plane) = c • (a.1, a.2.1) from rfl,
          map_smul, mul_smul, smul_add] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    change D (q.1, q.2.1) + q.2.2 • z = 0 at hq
    have hq3 : q.2.2 = 0 := by
      by_contra hne
      apply hz_not
      refine ⟨-(q.2.2⁻¹ • (q.1, q.2.1)), ?_⟩
      rw [map_neg, map_smul]
      have h1 : q.2.2 • z = -D (q.1, q.2.1) := eq_neg_of_add_eq_zero_right hq
      have h2 := congrArg (fun x : E => q.2.2⁻¹ • x) h1
      simpa [smul_smul, hne, smul_neg] using h2.symm
    have hD0 : D (q.1, q.2.1) = 0 := by simpa [hq3] using hq
    have hp0 : (q.1, q.2.1) = (0, 0) :=
      hD_inj (by change D (q.1, q.2.1) = D 0; rw [map_zero]; exact hD0)
    exact Prod.ext (congrArg (fun p : Plane => p.1) hp0)
      (Prod.ext (congrArg (fun p : Plane => p.2) hp0) hq3)
  have hT_range : LinearMap.range T = LinearMap.range (d.proj μ w).toLinearMap := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      have hfix : d.proj μ w (T q) = T q := (hproj_iff (T q)).mpr ⟨(q.1, q.2.1), q.2.2, rfl⟩
      exact ⟨T q, hfix⟩
    · rintro ⟨x, rfl⟩
      have hfix : d.proj μ w (d.proj μ w x) = d.proj μ w x := (hproj_idem x).1
      obtain ⟨p, a, hpa⟩ := (hproj_iff (d.proj μ w x)).mp hfix
      exact ⟨(p.1, p.2, a), hpa.symm⟩
  rw [← hT_range, LinearMap.finrank_range_of_inj hT_inj]
  simp [Three]

/-! ### Helper 3: Quantitative Sylvester uniqueness lemma -/

/-- Quantitative Sylvester uniqueness lemma: if `L_tilde` is close to `diag(D_sA, D_uA)`,
`S_w` is close to `C_3`, and `L_tilde ∘ B ≈ B ∘ S_w`, then `B = 0`. -/
private lemma exists_linear_sylvester_tol
    {E_sA E_uA : Type}
    [NormedAddCommGroup E_sA] [NormedSpace ℝ E_sA] [FiniteDimensional ℝ E_sA]
    [NormedAddCommGroup E_uA] [NormedSpace ℝ E_uA] [FiniteDimensional ℝ E_uA]
    (C_3 : Three ≃L[ℝ] Three) (D_sA : E_sA →L[ℝ] E_sA) (D_uA : E_uA ≃L[ℝ] E_uA)
    {μ_c lam : ℝ} (hμ : 1 ≤ μ_c) (hlam0 : 0 ≤ lam) (hgap : lam * μ_c < 1)
    (hC : ‖C_3.toContinuousLinearMap‖ ≤ μ_c)
    (hCinv : ‖C_3.symm.toContinuousLinearMap‖ ≤ μ_c)
    (hDs : ‖D_sA‖ ≤ lam)
    (hDu_inv : ‖D_uA.symm.toContinuousLinearMap‖ ≤ lam) :
    ∃ η_lin : ℝ, 0 < η_lin ∧
      ∀ (L_tilde : (E_sA × E_uA) →L[ℝ] (E_sA × E_uA))
        (S_w : Three →L[ℝ] Three)
        (B : Three →L[ℝ] (E_sA × E_uA)),
        ‖L_tilde - ContinuousLinearMap.prodMap D_sA D_uA.toContinuousLinearMap‖ ≤ η_lin →
        ‖S_w - C_3.toContinuousLinearMap‖ ≤ η_lin →
        ‖L_tilde.comp B - B.comp S_w‖ ≤ η_lin * ‖B‖ →
        B = 0 := by
  have hμ_pos : 0 < μ_c := lt_of_lt_of_le zero_lt_one hμ
  have hgap_sl : 0 < 1 - lam * μ_c := sub_pos.mpr hgap
  set d : ℝ := (1 - lam * μ_c) / (4 * μ_c)
  have hd_pos : 0 < d := div_pos hgap_sl (mul_pos (by norm_num) hμ_pos)
  set lam' : ℝ := lam + d
  have hlam'_pos : 0 < lam' := by linarith
  have hgap' : lam' * μ_c < 1 := by
    have : d * μ_c = (1 - lam * μ_c) / 4 := by dsimp [d]; field_simp
    linarith
  set sl : ℝ := 1 - lam' * μ_c
  have hsl_pos : 0 < sl := sub_pos.mpr hgap'
  -- Pick `η_lin > 0` so that `(1 - η_lin * max μ_c lam') ≥ 1/2`, and both block ratios are `< 1`
  set M0 : ℝ := μ_c + lam' + 2
  have hM0_pos : 0 < M0 := by linarith
  set η_lin : ℝ := min (sl / (16 * M0 ^ 2)) (1 / (4 * M0))
  have hη_pos : 0 < η_lin :=
    lt_min (div_pos hsl_pos (mul_pos (by norm_num) (sq_pos_of_pos hM0_pos)))
           (div_pos zero_lt_one (mul_pos (by norm_num) hM0_pos))
  have hη_le_sl : η_lin * (8 * M0 ^ 2) < sl := by
    have h1 : η_lin ≤ sl / (16 * M0 ^ 2) := min_le_left _ _
    have h2 : η_lin * (16 * M0 ^ 2) ≤ sl :=
      (mul_le_mul_of_nonneg_right h1 (mul_nonneg (by norm_num) (sq_nonneg _))).trans_eq (by field_simp)
    have hpos : 0 < η_lin * (8 * M0 ^ 2) := mul_pos hη_pos (mul_pos (by norm_num) (sq_pos_of_pos hM0_pos))
    linarith only [h2, hpos]
  have hη_le_14 : η_lin * (4 * M0) ≤ 1 := by
    have h1 : η_lin ≤ 1 / (4 * M0) := min_le_right _ _
    calc η_lin * (4 * M0) ≤ (1 / (4 * M0)) * (4 * M0) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (by norm_num) hM0_pos.le)
      _ = 1 := by field_simp
  have hη_μ_lt : η_lin * μ_c < 1 := by
    have : η_lin * μ_c ≤ η_lin * M0 := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
    linarith
  have hη_l_lt : η_lin * lam' < 1 := by
    have : η_lin * lam' ≤ η_lin * M0 := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
    linarith
  have hμ_inv_le : μ_c / (1 - η_lin * μ_c) ≤ μ_c + 2 * μ_c ^ 2 * η_lin := by
    have hden_pos : 0 < 1 - η_lin * μ_c := sub_pos.mpr hη_μ_lt
    have hden_ge : 1 / 2 ≤ 1 - η_lin * μ_c := by
      have : η_lin * μ_c ≤ η_lin * M0 := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
      linarith
    rw [div_le_iff₀ hden_pos]
    have hsq : 0 ≤ η_lin * μ_c ^ 2 := mul_nonneg hη_pos.le (sq_nonneg _)
    have h1 : μ_c ≤ (μ_c + 2 * μ_c ^ 2 * η_lin) * (1 - η_lin * μ_c) ↔
        μ_c * (η_lin * μ_c) ≤ 2 * μ_c ^ 2 * η_lin * (1 - η_lin * μ_c) := by constructor <;> intro h <;> linarith
    rw [h1]
    have h2 : μ_c * (η_lin * μ_c) = μ_c ^ 2 * η_lin := by ring
    rw [h2]
    have h3 : μ_c ^ 2 * η_lin * 1 ≤ μ_c ^ 2 * η_lin * (2 * (1 - η_lin * μ_c)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sq_nonneg _) hη_pos.le)
    linarith
  have hl_inv_le : lam' / (1 - η_lin * lam') ≤ lam' + 2 * lam' ^ 2 * η_lin := by
    have hden_pos : 0 < 1 - η_lin * lam' := sub_pos.mpr hη_l_lt
    have hden_ge : 1 / 2 ≤ 1 - η_lin * lam' := by
      have : η_lin * lam' ≤ η_lin * M0 := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
      linarith
    rw [div_le_iff₀ hden_pos]
    have h1 : lam' ≤ (lam' + 2 * lam' ^ 2 * η_lin) * (1 - η_lin * lam') ↔
        lam' ^ 2 * η_lin ≤ 2 * lam' ^ 2 * η_lin * (1 - η_lin * lam') := by
      constructor <;> intro h <;> linarith
    rw [h1]
    have h3 : lam' ^ 2 * η_lin * 1 ≤ lam' ^ 2 * η_lin * (2 * (1 - η_lin * lam')) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sq_nonneg _) hη_pos.le)
    linarith
  refine ⟨η_lin, hη_pos, fun L_tilde S_w B hL_diff hS_diff hdef => ?_⟩
  let D_diag := ContinuousLinearMap.prodMap D_sA D_uA.toContinuousLinearMap
  let E_op := L_tilde.comp B - B.comp S_w
  -- Invert `S_w` using `isUnit_clm_of_norm_sub_le`
  obtain ⟨uS, huS_eq, huS_norm⟩ :=
    isUnit_clm_of_norm_sub_le C_3 hμ_pos.le hη_pos.le hCinv hη_μ_lt hS_diff
  -- Extract the 4 blocks of `L_tilde`
  let fst_h := ContinuousLinearMap.fst ℝ E_sA E_uA
  let snd_h := ContinuousLinearMap.snd ℝ E_sA E_uA
  let inl_h := ContinuousLinearMap.inl ℝ E_sA E_uA
  let inr_h := ContinuousLinearMap.inr ℝ E_sA E_uA
  let A_ss : E_sA →L[ℝ] E_sA := fst_h.comp (L_tilde.comp inl_h)
  let A_su : E_uA →L[ℝ] E_sA := fst_h.comp (L_tilde.comp inr_h)
  let A_us : E_sA →L[ℝ] E_uA := snd_h.comp (L_tilde.comp inl_h)
  let A_uu : E_uA →L[ℝ] E_uA := snd_h.comp (L_tilde.comp inr_h)
  have hAss_b : ‖A_ss‖ ≤ lam' + η_lin := by
    have hd : ‖A_ss - D_sA‖ ≤ η_lin :=
      ContinuousLinearMap.opNorm_le_bound _ hη_pos.le fun x => by
        have h1 : ‖(L_tilde - D_diag) (x, 0)‖ ≤ η_lin * ‖(x, (0 : E_uA))‖ :=
          (L_tilde - D_diag).le_opNorm (x, 0) |>.trans (mul_le_mul_of_nonneg_right hL_diff (norm_nonneg _))
        have h2 : ‖(x, (0 : E_uA))‖ = ‖x‖ := by rw [Prod.norm_def]; simp [norm_nonneg]
        rw [h2] at h1
        exact (norm_fst_le ((L_tilde - D_diag) (x, 0))).trans h1
    have htri : ‖A_ss‖ ≤ ‖D_sA‖ + ‖A_ss - D_sA‖ := by
      simpa [add_sub_cancel] using norm_add_le D_sA (A_ss - D_sA)
    linarith
  have hAsu_b : ‖A_su‖ ≤ η_lin :=
    ContinuousLinearMap.opNorm_le_bound _ hη_pos.le fun x => by
      have h1 : ‖(L_tilde - D_diag) (0, x)‖ ≤ η_lin * ‖((0 : E_sA), x)‖ :=
        (L_tilde - D_diag).le_opNorm (0, x) |>.trans (mul_le_mul_of_nonneg_right hL_diff (norm_nonneg _))
      have h2 : ‖((0 : E_sA), x)‖ = ‖x‖ := by rw [Prod.norm_def]; simp [norm_nonneg]
      rw [h2] at h1
      have heq : (A_su x) = ((L_tilde - D_diag) (0, x)).1 := by
        change (L_tilde (0, x)).1 = (L_tilde (0, x)).1 - D_sA 0
        rw [map_zero, sub_zero]
      rw [heq]
      exact (norm_fst_le _).trans h1
  have hAus_b : ‖A_us‖ ≤ η_lin :=
    ContinuousLinearMap.opNorm_le_bound _ hη_pos.le fun x => by
      have h1 : ‖(L_tilde - D_diag) (x, 0)‖ ≤ η_lin * ‖(x, (0 : E_uA))‖ :=
        (L_tilde - D_diag).le_opNorm (x, 0) |>.trans (mul_le_mul_of_nonneg_right hL_diff (norm_nonneg _))
      have h2' : ‖(x, (0 : E_uA))‖ = ‖x‖ := by rw [Prod.norm_def]; simp [norm_nonneg]
      rw [h2'] at h1
      have heq : (A_us x) = ((L_tilde - D_diag) (x, 0)).2 := by
        change (L_tilde (x, 0)).2 = (L_tilde (x, 0)).2 - D_uA 0
        rw [map_zero, sub_zero]
      rw [heq]
      exact (norm_snd_le _).trans h1
  have hAuu_diff : ‖A_uu - D_uA.toContinuousLinearMap‖ ≤ η_lin :=
    ContinuousLinearMap.opNorm_le_bound _ hη_pos.le fun x => by
      have h1 : ‖(L_tilde - D_diag) (0, x)‖ ≤ η_lin * ‖((0 : E_sA), x)‖ :=
        (L_tilde - D_diag).le_opNorm (0, x) |>.trans (mul_le_mul_of_nonneg_right hL_diff (norm_nonneg _))
      have h2 : ‖((0 : E_sA), x)‖ = ‖x‖ := by rw [Prod.norm_def]; simp [norm_nonneg]
      rw [h2] at h1
      exact (norm_snd_le ((L_tilde - D_diag) (0, x))).trans h1
  obtain ⟨uU, huU_eq, huU_norm⟩ :=
    isUnit_clm_of_norm_sub_le D_uA hlam'_pos.le hη_pos.le (hDu_inv.trans (by linarith)) hη_l_lt hAuu_diff
  -- Decompose `B = (B_s, B_u)`
  let B_s : Three →L[ℝ] E_sA := fst_h.comp B
  let B_u : Three →L[ℝ] E_uA := snd_h.comp B
  have hBs_le : ‖B_s‖ ≤ ‖B‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q =>
    (norm_fst_le (B q)).trans (B.le_opNorm q)
  have hBu_le : ‖B_u‖ ≤ ‖B‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q =>
    (norm_snd_le (B q)).trans (B.le_opNorm q)
  have hB_eq_max : ‖B‖ ≤ max ‖B_s‖ ‖B_u‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) (le_max_left _ _)) fun q => by
      rw [Prod.norm_def]
      exact max_le
        ((B_s.le_opNorm q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg q)))
        ((B_u.le_opNorm q).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg q)))
  -- Bound `‖B_s‖`
  have hBs_est : ‖B_s‖ ≤ ((lam' + 3 * η_lin) * (μ_c / (1 - η_lin * μ_c))) * ‖B‖ := by
    have hBs_id : B_s = (A_ss.comp B_s + A_su.comp B_u - fst_h.comp E_op).comp uS.symm.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun q => by
        have hsq : S_w (uS.symm q) = q := by rw [← huS_eq]; exact uS.apply_symm_apply q
        have hsplit : B (uS.symm q) = (B_s (uS.symm q), 0) + (0, B_u (uS.symm q)) := by
          ext <;> simp [B_s, B_u, fst_h, snd_h]
        change (B q).1 = (L_tilde (B_s (uS.symm q), 0)).1 + (L_tilde (0, B_u (uS.symm q))).1 -
          ((L_tilde (B (uS.symm q))).1 - (B (S_w (uS.symm q))).1)
        rw [hsq, ← Prod.fst_add, ← map_add, ← hsplit]
        abel
    have hnum : ‖A_ss.comp B_s + A_su.comp B_u - fst_h.comp E_op‖ ≤ (lam' + 3 * η_lin) * ‖B‖ := by
      have h1 : ‖A_ss.comp B_s‖ ≤ (lam' + η_lin) * ‖B‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hAss_b hBs_le (norm_nonneg _) (by linarith))
      have h2 : ‖A_su.comp B_u‖ ≤ η_lin * ‖B‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hAsu_b hBu_le (norm_nonneg _) hη_pos.le)
      have h3 : ‖fst_h.comp E_op‖ ≤ η_lin * ‖B‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hη_pos.le (norm_nonneg _)) fun q =>
          (norm_fst_le (E_op q)).trans ((E_op.le_opNorm q).trans (mul_le_mul_of_nonneg_right hdef (norm_nonneg q)))
      have ht1 := norm_sub_le (A_ss.comp B_s + A_su.comp B_u) (fst_h.comp E_op)
      have ht2 := norm_add_le (A_ss.comp B_s) (A_su.comp B_u)
      linarith
    rw [hBs_id]
    have hcomp := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hnum huS_norm (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _)))
    exact hcomp.trans_eq (by ring)
  -- Bound `‖B_u‖`
  have hBu_est : ‖B_u‖ ≤ ((lam' / (1 - η_lin * lam')) * (μ_c + 3 * η_lin)) * ‖B‖ := by
    have hBu_id : B_u = uU.symm.toContinuousLinearMap.comp (B_u.comp S_w - A_us.comp B_s + snd_h.comp E_op) :=
      ContinuousLinearMap.ext fun q => by
        have hsplit : B q = (B_s q, 0) + (0, B_u q) := by ext <;> simp [B_s, B_u, fst_h, snd_h]
        have hinner : B_u (S_w q) - A_us (B_s q) + (E_op q).2 = uU (B_u q) := by
          change B_u (S_w q) - A_us (B_s q) + (E_op q).2 = uU.toContinuousLinearMap (B_u q)
          rw [huU_eq]
          change (B (S_w q)).2 - (L_tilde (B_s q, 0)).2 + ((L_tilde (B q)).2 - (B (S_w q)).2) =
            (L_tilde (0, B_u q)).2
          have hlt : (L_tilde (B q)).2 = (L_tilde (B_s q, 0)).2 + (L_tilde (0, B_u q)).2 := by
            conv_lhs => rw [hsplit, map_add]
            rfl
          rw [hlt]; abel
        change B_u q = uU.symm (B_u (S_w q) - A_us (B_s q) + (E_op q).2)
        rw [hinner, uU.symm_apply_apply]
    have hSw_b : ‖S_w‖ ≤ μ_c + η_lin := by
      have htri : ‖S_w‖ ≤ ‖C_3.toContinuousLinearMap‖ + ‖S_w - C_3.toContinuousLinearMap‖ := by
        simpa [add_sub_cancel] using norm_add_le C_3.toContinuousLinearMap (S_w - C_3.toContinuousLinearMap)
      linarith
    have hnum : ‖B_u.comp S_w - A_us.comp B_s + snd_h.comp E_op‖ ≤ (μ_c + 3 * η_lin) * ‖B‖ := by
      have h1 : ‖B_u.comp S_w‖ ≤ (μ_c + η_lin) * ‖B‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul hBu_le hSw_b (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
      have h2 : ‖A_us.comp B_s‖ ≤ η_lin * ‖B‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hAus_b hBs_le (norm_nonneg _) hη_pos.le)
      have h3 : ‖snd_h.comp E_op‖ ≤ η_lin * ‖B‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hη_pos.le (norm_nonneg _)) fun q =>
          (norm_snd_le (E_op q)).trans ((E_op.le_opNorm q).trans (mul_le_mul_of_nonneg_right hdef (norm_nonneg q)))
      have ht1 := norm_add_le (B_u.comp S_w - A_us.comp B_s) (snd_h.comp E_op)
      have ht2 := norm_sub_le (B_u.comp S_w) (A_us.comp B_s)
      linarith
    rw [hBu_id]
    have hcomp := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul huU_norm hnum (norm_nonneg _) (div_nonneg hlam'_pos.le (sub_pos.mpr hη_l_lt).le))
    exact hcomp.trans_eq (by ring)
  -- Both contraction factors are `< 1`!
  have hfac1 : (lam' + 3 * η_lin) * (μ_c / (1 - η_lin * μ_c)) < 1 := by
    have h1 : (lam' + 3 * η_lin) * (μ_c / (1 - η_lin * μ_c)) ≤
        (lam' + 3 * η_lin) * (μ_c + 2 * μ_c ^ 2 * η_lin) :=
      mul_le_mul_of_nonneg_left hμ_inv_le (by linarith only [hlam'_pos, hη_pos])
    have h_c1 : 2 * μ_c ^ 2 * η_lin ≤ μ_c := by
      have h2m : 2 * μ_c * η_lin ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left (show μ_c ≤ M0 by linarith only [hlam'_pos]) hη_pos.le
        linarith only [hm, hη_le_14]
      exact (mul_le_mul_of_nonneg_right h2m hμ_pos.le).trans_eq' (by ring) |>.trans_eq (one_mul _)
    have h_c2 : 3 * η_lin * (2 * μ_c ^ 2 * η_lin) ≤ 3 * η_lin * M0 :=
      mul_le_mul_of_nonneg_left (h_c1.trans (by linarith only [hlam'_pos])) (by linarith only [hη_pos])
    have h_c3 : lam' * (2 * μ_c ^ 2 * η_lin) ≤ 2 * M0 ^ 2 * η_lin := by
      have hlm : lam' * μ_c ≤ 1 := hgap'.le
      have hlm2 : lam' * μ_c ^ 2 ≤ μ_c :=
        (mul_le_mul_of_nonneg_right hlm hμ_pos.le).trans_eq' (by ring) |>.trans_eq (one_mul _)
      have h1' : lam' * (2 * μ_c ^ 2 * η_lin) ≤ 2 * μ_c * η_lin :=
        (mul_le_mul_of_nonneg_right hlm2 (mul_nonneg zero_le_two hη_pos.le)).trans_eq' (by ring) |>.trans_eq (by ring)
      have hM1 : 1 ≤ M0 := by linarith only [hμ, hlam'_pos]
      have hμ_sq : μ_c ≤ M0 ^ 2 :=
        (show μ_c ≤ M0 by linarith only [hlam'_pos]).trans
          ((le_mul_of_one_le_right hM0_pos.le hM1).trans_eq (sq M0).symm)
      exact h1'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_sq zero_le_two) hη_pos.le)
    have hM1 : 1 ≤ M0 := by linarith only [hμ, hlam'_pos]
    have hM_le_sq : M0 ≤ M0 ^ 2 := (le_mul_of_one_le_right hM0_pos.le hM1).trans_eq (sq M0).symm
    have h_t1 : 3 * η_lin * μ_c ≤ 3 * η_lin * M0 ^ 2 :=
      mul_le_mul_of_nonneg_left ((show μ_c ≤ M0 by linarith only [hlam'_pos]).trans hM_le_sq)
        (mul_nonneg (by norm_num) hη_pos.le)
    have h_t2 : 3 * η_lin * M0 ≤ 3 * η_lin * M0 ^ 2 :=
      mul_le_mul_of_nonneg_left hM_le_sq (mul_nonneg (by norm_num) hη_pos.le)
    have hexp : (lam' + 3 * η_lin) * (μ_c + 2 * μ_c ^ 2 * η_lin) =
        lam' * μ_c + (3 * η_lin * μ_c + lam' * (2 * μ_c ^ 2 * η_lin) + 3 * η_lin * (2 * μ_c ^ 2 * η_lin)) := by ring
    have h_sl : sl = 1 - lam' * μ_c := rfl
    linarith only [h1, hexp, h_t1, h_t2, h_c2, h_c3, hη_le_sl, h_sl]
  have hfac2 : (lam' / (1 - η_lin * lam')) * (μ_c + 3 * η_lin) < 1 := by
    have h1 : (lam' / (1 - η_lin * lam')) * (μ_c + 3 * η_lin) ≤
        (lam' + 2 * lam' ^ 2 * η_lin) * (μ_c + 3 * η_lin) :=
      mul_le_mul_of_nonneg_right hl_inv_le (by linarith only [hμ_pos, hη_pos])
    have h_c1 : 2 * lam' ^ 2 * η_lin ≤ lam' := by
      have h2l : 2 * lam' * η_lin ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left (show lam' ≤ M0 by linarith only [hμ_pos]) hη_pos.le
        linarith only [hm, hη_le_14]
      exact (mul_le_mul_of_nonneg_right h2l hlam'_pos.le).trans_eq' (by ring) |>.trans_eq (one_mul _)
    have h_c2 : 3 * η_lin * (2 * lam' ^ 2 * η_lin) ≤ 3 * η_lin * M0 :=
      mul_le_mul_of_nonneg_left (h_c1.trans (by linarith only [hμ_pos])) (by linarith only [hη_pos])
    have h_c3 : μ_c * (2 * lam' ^ 2 * η_lin) ≤ 2 * M0 ^ 2 * η_lin := by
      have hlm : lam' * μ_c ≤ 1 := hgap'.le
      have hlm2 : μ_c * lam' ^ 2 ≤ lam' :=
        (mul_le_mul_of_nonneg_right hlm hlam'_pos.le).trans_eq' (by ring) |>.trans_eq (one_mul _)
      have h1' : μ_c * (2 * lam' ^ 2 * η_lin) ≤ 2 * lam' * η_lin :=
        (mul_le_mul_of_nonneg_right hlm2 (mul_nonneg zero_le_two hη_pos.le)).trans_eq' (by ring) |>.trans_eq (by ring)
      have hM1 : 1 ≤ M0 := by linarith only [hμ, hlam'_pos]
      have hl_sq : lam' ≤ M0 ^ 2 :=
        (show lam' ≤ M0 by linarith only [hμ_pos]).trans
          ((le_mul_of_one_le_right hM0_pos.le hM1).trans_eq (sq M0).symm)
      exact h1'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl_sq zero_le_two) hη_pos.le)
    have hM1 : 1 ≤ M0 := by linarith only [hμ, hlam'_pos]
    have hM_le_sq : M0 ≤ M0 ^ 2 := (le_mul_of_one_le_right hM0_pos.le hM1).trans_eq (sq M0).symm
    have h_t1 : 3 * η_lin * lam' ≤ 3 * η_lin * M0 ^ 2 :=
      mul_le_mul_of_nonneg_left ((show lam' ≤ M0 by linarith only [hμ_pos]).trans hM_le_sq)
        (mul_nonneg (by norm_num) hη_pos.le)
    have h_t2 : 3 * η_lin * M0 ≤ 3 * η_lin * M0 ^ 2 :=
      mul_le_mul_of_nonneg_left hM_le_sq (mul_nonneg (by norm_num) hη_pos.le)
    have hexp : (lam' + 2 * lam' ^ 2 * η_lin) * (μ_c + 3 * η_lin) =
        lam' * μ_c + (3 * η_lin * lam' + μ_c * (2 * lam' ^ 2 * η_lin) + 3 * η_lin * (2 * lam' ^ 2 * η_lin)) := by ring
    have h_sl : sl = 1 - lam' * μ_c := rfl
    linarith only [h1, hexp, h_t1, h_t2, h_c2, h_c3, hη_le_sl, h_sl]
  set θ : ℝ := max ((lam' + 3 * η_lin) * (μ_c / (1 - η_lin * μ_c)))
                   ((lam' / (1 - η_lin * lam')) * (μ_c + 3 * η_lin))
  have hθ_lt : θ < 1 := max_lt hfac1 hfac2
  have hB_le : ‖B‖ ≤ θ * ‖B‖ := hB_eq_max.trans (max_le
    (hBs_est.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hBu_est.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))
  have hB0 : ‖B‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hne)
    nlinarith
  exact norm_eq_zero.mp hB0

/-! ### Helper 4: Linear splitting of `E = Three × E_h` at the simple fold -/

private lemma centre_hyperbolic_linear_splitting {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) (μ₀ : Λ) (hsf : simpleFold d μ₀) :
    let D₀ := fderiv ℝ (d.surface μ₀) 0
    let L₀ := lin d μ₀ 0
    let proj₀ := d.proj μ₀ 0
    let E_h := LinearMap.ker proj₀.toLinearMap
    ∃ (p₀ : Plane) (e_E : (Three × E_h) ≃L[ℝ] E) (L_h : E_h →L[ℝ] E_h),
      (∀ (q : Three) (h : E_h),
        e_E.symm (L₀ (e_E (q, h))) = ((q.1 + p₀.1 * q.2.2, q.2.1 + p₀.2 * q.2.2, q.2.2), L_h h)) ∧
      (∀ p : Plane, e_E.symm (D₀ p) = ((p.1, p.2, 0), 0)) ∧
      (∀ (q : Three) (h : E_h), (e_E.symm (proj₀ (e_E (q, h)))).1 = q) ∧
      (∀ (x y : ℝ) (a b : E_h), x ^ 2 + y ^ 2 = 1 →
        L_h a = x • a - y • b → L_h b = y • a + x • b → a = 0 ∧ b = 0) := by
  intro D₀ L₀ proj₀ E_h
  have hspec0 : spectral d μ₀ 0 := by
    have h := hsf.1.2.self_of_nhds
    exact h.2.2.2.2.2
  have hν0 : d.ν μ₀ 0 = 1 := hsf.2.1
  obtain ⟨hD_inj, _, hLD, hproj_comm, hhyp, ⟨z₀, hz₀_not, hLz₀, hproj_iff⟩, _⟩ := hspec0
  rw [hν0, one_smul] at hLz₀
  obtain ⟨p₀, hp₀⟩ := hLz₀
  -- Build the continuous linear map `Three × E_h →L[ℝ] E`
  let f_lin : Three × E_h →ₗ[ℝ] E :=
    { toFun := fun qh => D₀ (qh.1.1, qh.1.2.1) + qh.1.2.2 • z₀ + qh.2.1
      map_add' := fun a b => by
        change D₀ (a.1.1 + b.1.1, a.1.2.1 + b.1.2.1) + (a.1.2.2 + b.1.2.2) • z₀ + (a.2.1 + b.2.1) =
          (D₀ (a.1.1, a.1.2.1) + a.1.2.2 • z₀ + a.2.1) + (D₀ (b.1.1, b.1.2.1) + b.1.2.2 • z₀ + b.2.1)
        rw [show ((a.1.1 + b.1.1, a.1.2.1 + b.1.2.1) : Plane) = (a.1.1, a.1.2.1) + (b.1.1, b.1.2.1) from rfl,
          map_add, add_smul]
        abel
      map_smul' := fun c a => by
        change D₀ (c * a.1.1, c * a.1.2.1) + (c * a.1.2.2) • z₀ + c • a.2.1 =
          c • (D₀ (a.1.1, a.1.2.1) + a.1.2.2 • z₀ + a.2.1)
        rw [show ((c * a.1.1, c * a.1.2.1) : Plane) = c • (a.1.1, a.1.2.1) from rfl,
          map_smul, mul_smul, smul_add, smul_add] }
  have hf_bij : Function.Bijective f_lin := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro qh hqh
      change D₀ (qh.1.1, qh.1.2.1) + qh.1.2.2 • z₀ + qh.2.1 = 0 at hqh
      have hp_fix : proj₀ (D₀ (qh.1.1, qh.1.2.1) + qh.1.2.2 • z₀) =
          D₀ (qh.1.1, qh.1.2.1) + qh.1.2.2 • z₀ :=
        (hproj_iff _).mpr ⟨(qh.1.1, qh.1.2.1), qh.1.2.2, rfl⟩
      have hp_ker : proj₀ qh.2.1 = 0 := qh.2.2
      have hpart1 : D₀ (qh.1.1, qh.1.2.1) + qh.1.2.2 • z₀ = 0 := by
        have := congrArg proj₀ hqh
        rw [map_add, hp_fix, hp_ker, add_zero, map_zero] at this
        exact this
      have hpart2 : qh.2.1 = 0 := by rwa [hpart1, zero_add] at hqh
      have hq3 : qh.1.2.2 = 0 := by
        by_contra hne
        apply hz₀_not
        refine ⟨-(qh.1.2.2⁻¹ • (qh.1.1, qh.1.2.1)), ?_⟩
        rw [map_neg, map_smul]
        have h1 : qh.1.2.2 • z₀ = -D₀ (qh.1.1, qh.1.2.1) := eq_neg_of_add_eq_zero_right hpart1
        have h2 := congrArg (fun x : E => qh.1.2.2⁻¹ • x) h1
        simpa [smul_smul, hne, smul_neg] using h2.symm
      have hp0 : (qh.1.1, qh.1.2.1) = (0, 0) :=
        hD_inj (by change D₀ (qh.1.1, qh.1.2.1) = D₀ 0; rw [map_zero]; simpa [hq3] using hpart1)
      exact Prod.ext
        (Prod.ext (congrArg (fun p : Plane => p.1) hp0)
          (Prod.ext (congrArg (fun p : Plane => p.2) hp0) hq3))
        (Subtype.ext hpart2)
    · intro y
      have hpy : proj₀ (proj₀ y) = proj₀ y := (hproj_comm y).1
      obtain ⟨p, a, hpa⟩ := (hproj_iff (proj₀ y)).mp hpy
      have hk : y - proj₀ y ∈ E_h := by
        change proj₀ (y - proj₀ y) = 0
        rw [map_sub, hpy, sub_self]
      refine ⟨((p.1, p.2, a), ⟨y - proj₀ y, hk⟩), ?_⟩
      change D₀ p + a • z₀ + (y - proj₀ y) = y
      rw [← hpa, add_sub_cancel]
  let e_E : (Three × E_h) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective f_lin hf_bij).toContinuousLinearEquiv
  have hLh_mem : ∀ h : E_h, L₀ h.1 ∈ E_h := fun h => by
    change proj₀ (L₀ h.1) = 0
    rw [(hproj_comm h.1).2, show proj₀ h.1 = 0 from h.2, map_zero]
  let L_h : E_h →L[ℝ] E_h :=
    LinearMap.mkContinuous
      { toFun := fun h => ⟨L₀ h.1, hLh_mem h⟩
        map_add' := fun a b => Subtype.ext (map_add L₀ a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul L₀ c a.1) }
      ‖L₀‖ (fun h => L₀.le_opNorm h.1)
  refine ⟨p₀, e_E, L_h, ?_, ?_, ?_, ?_⟩
  · intro q h
    apply e_E.injective
    rw [e_E.apply_symm_apply]
    change L₀ (D₀ (q.1, q.2.1) + q.2.2 • z₀ + h.1) =
      D₀ (q.1 + p₀.1 * q.2.2, q.2.1 + p₀.2 * q.2.2) + q.2.2 • z₀ + L₀ h.1
    rw [map_add, map_add, hLD, map_smul]
    have hLz : L₀ z₀ = D₀ p₀ + z₀ := by
      calc L₀ z₀ = (L₀ z₀ - z₀) + z₀ := (sub_add_cancel _ _).symm
        _ = D₀ p₀ + z₀ := by rw [hp₀]
    rw [hLz, smul_add]
    have hDsp : D₀ (q.1 + p₀.1 * q.2.2, q.2.1 + p₀.2 * q.2.2) = D₀ (q.1, q.2.1) + q.2.2 • D₀ p₀ := by
      rw [show ((q.1 + p₀.1 * q.2.2, q.2.1 + p₀.2 * q.2.2) : Plane) =
            (q.1, q.2.1) + q.2.2 • p₀ by ext <;> simp [mul_comm],
        map_add, map_smul]
    rw [hDsp]; abel
  · intro p
    apply e_E.injective
    rw [e_E.apply_symm_apply]
    change D₀ p = D₀ p + (0 : ℝ) • z₀ + (0 : E)
    simp
  · intro q h
    have hp_fix : proj₀ (D₀ (q.1, q.2.1) + q.2.2 • z₀) = D₀ (q.1, q.2.1) + q.2.2 • z₀ :=
      (hproj_iff _).mpr ⟨(q.1, q.2.1), q.2.2, rfl⟩
    have hp_ker : proj₀ h.1 = 0 := h.2
    have heq : proj₀ (e_E (q, h)) = e_E (q, 0) := by
      change proj₀ (D₀ (q.1, q.2.1) + q.2.2 • z₀ + h.1) = D₀ (q.1, q.2.1) + q.2.2 • z₀ + (0 : E)
      rw [map_add, hp_fix, hp_ker, add_zero]
    rw [heq, e_E.symm_apply_apply]
  · intro x y a b hxy ha hb
    have h := hhyp x y a.1 b.1 hxy a.2 b.2
      (congrArg Subtype.val ha) (congrArg Subtype.val hb)
    exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩

/-! ### Helper 5: Cutoff, parameter rescaling, and global graph invocation -/

private lemma exists_global_modified_centre_graph
    {Λ E_sA E_uA : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E_sA] [NormedSpace ℝ E_sA] [FiniteDimensional ℝ E_sA]
    [NormedAddCommGroup E_uA] [NormedSpace ℝ E_uA] [FiniteDimensional ℝ E_uA]
    (C_3 : Three ≃L[ℝ] Three) (D_sA : E_sA →L[ℝ] E_sA) (D_uA : E_uA ≃L[ℝ] E_uA)
    {μ_c lam : ℝ} (hμ : 1 ≤ μ_c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (r : ℕ) (hr : 1 ≤ r)
    (hC : ‖C_3.toContinuousLinearMap‖ ≤ μ_c)
    (hCinv : ‖C_3.symm.toContinuousLinearMap‖ ≤ μ_c)
    (hDs : ‖D_sA‖ ≤ lam)
    (hDu_inv : ‖D_uA.symm.toContinuousLinearMap‖ ≤ lam)
    (hgap : lam * μ_c ^ (r + 1) < 1)
    {F_raw : (Λ × ℝ × Three) × (E_sA × E_uA) → Three × (E_sA × E_uA)}
    (hF_cd : ContDiffAt ℝ (r + 1) F_raw 0)
    (hF_0 : F_raw 0 = 0)
    (hF_d0 : ∀ (vq : Three) (vh : E_sA × E_uA),
      fderiv ℝ F_raw 0 ((0, 0, vq), vh) = (C_3 vq, (D_sA vh.1, D_uA vh.2))) :
    ∃ (σ ρ_agree : ℝ)
      (g_tot : (Λ × ℝ × Three) × (E_sA × E_uA) → Three × (E_sA × E_uA))
      (u : (Λ × ℝ × Three) → E_sA × E_uA),
      0 < σ ∧ σ ≤ 1 ∧ 0 < ρ_agree ∧
      ContDiffBounded (r + 1) g_tot ∧
      ContDiffBounded r u ∧
      u 0 = 0 ∧
      (∀ (vq : Three) (vh : E_sA × E_uA), fderiv ℝ g_tot 0 ((0, 0, vq), vh) = 0) ∧
      (∀ x, ‖u x‖ ≤ 1) ∧
      (∀ x, ‖fderiv ℝ u x‖ ≤ 1) ∧
      (∀ (dμ : Λ) (ε : ℝ) (q : Three) (h : E_sA × E_uA),
        ‖((dμ, ε, q), h)‖ < ρ_agree →
        (C_3 q, (D_sA h.1, D_uA h.2)) + g_tot ((dμ, ε, q), h) = F_raw ((σ • dμ, σ * ε, q), h)) ∧
      (∀ x, (u (x.1, x.2.1, C_3 x.2.2 + (g_tot (x, u x)).1)).1 =
        D_sA (u x).1 + (g_tot (x, u x)).2.1) ∧
      (∀ x, (u (x.1, x.2.1, C_3 x.2.2 + (g_tot (x, u x)).1)).2 =
        D_uA (u x).2 + (g_tot (x, u x)).2.2) ∧
      (∀ (dμ : Λ) (ε : ℝ) (q : Three) (h : E_sA × E_uA),
        ‖h‖ ≤ 1 →
        (C_3 q, (D_sA h.1, D_uA h.2)) + g_tot ((dμ, ε, q), h) = (q, h) →
        h = u (dμ, ε, q)) := by
  let E_c := Λ × ℝ × Three
  let E_h := E_sA × E_uA
  let E_tot := E_c × E_h
  -- Lift `C_3` to `C_ext` on `E_c = Λ × ℝ × Three`
  let C_ext_fwd : E_c →L[ℝ] E_c :=
    (ContinuousLinearMap.fst ℝ Λ (ℝ × Three)).prod
      (((ContinuousLinearMap.fst ℝ ℝ Three).comp (ContinuousLinearMap.snd ℝ Λ (ℝ × Three))).prod
        (C_3.toContinuousLinearMap.comp
          ((ContinuousLinearMap.snd ℝ ℝ Three).comp (ContinuousLinearMap.snd ℝ Λ (ℝ × Three)))))
  let C_ext_inv : E_c →L[ℝ] E_c :=
    (ContinuousLinearMap.fst ℝ Λ (ℝ × Three)).prod
      (((ContinuousLinearMap.fst ℝ ℝ Three).comp (ContinuousLinearMap.snd ℝ Λ (ℝ × Three))).prod
        (C_3.symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.snd ℝ ℝ Three).comp (ContinuousLinearMap.snd ℝ Λ (ℝ × Three)))))
  let C_ext : E_c ≃L[ℝ] E_c :=
    ContinuousLinearEquiv.equivOfInverse C_ext_fwd C_ext_inv
      (fun x => Prod.ext rfl (Prod.ext rfl (C_3.symm_apply_apply x.2.2)))
      (fun x => Prod.ext rfl (Prod.ext rfl (C_3.apply_symm_apply x.2.2)))
  have hCext : ‖C_ext.toContinuousLinearMap‖ ≤ μ_c :=
    ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hμ) fun x => by
      refine max_le ?_ (max_le ?_ ?_)
      · exact (norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg x) hμ)
      · exact ((norm_fst_le x.2).trans (norm_snd_le x)).trans (le_mul_of_one_le_left (norm_nonneg x) hμ)
      · exact ((C_3.toContinuousLinearMap.le_opNorm x.2.2).trans
          (mul_le_mul hC ((norm_snd_le x.2).trans (norm_snd_le x)) (norm_nonneg _) (zero_le_one.trans hμ)))
  have hCext_inv : ‖C_ext.symm.toContinuousLinearMap‖ ≤ μ_c :=
    ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hμ) fun x => by
      refine max_le ?_ (max_le ?_ ?_)
      · exact (norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg x) hμ)
      · exact ((norm_fst_le x.2).trans (norm_snd_le x)).trans (le_mul_of_one_le_left (norm_nonneg x) hμ)
      · exact ((C_3.symm.toContinuousLinearMap.le_opNorm x.2.2).trans
          (mul_le_mul hCinv ((norm_snd_le x.2).trans (norm_snd_le x)) (norm_nonneg _) (zero_le_one.trans hμ)))
  obtain ⟨δ, hδ_pos, hgraph⟩ :=
    exists_global_invariant_graph C_ext D_sA D_uA hμ hlam0 hlam1 r hr hCext hCext_inv hDs hDu_inv hgap
  -- Define linear part `L_main` and remainder `R_raw = F_raw - L_main`
  let L_main : E_tot →L[ℝ] Three × E_h :=
    (C_3.toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ ℝ Three).comp
        ((ContinuousLinearMap.snd ℝ Λ (ℝ × Three)).comp (ContinuousLinearMap.fst ℝ E_c E_h)))).prod
    ((D_sA.comp ((ContinuousLinearMap.fst ℝ E_sA E_uA).comp (ContinuousLinearMap.snd ℝ E_c E_h))).prod
     (D_uA.toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ E_sA E_uA).comp (ContinuousLinearMap.snd ℝ E_c E_h))))
  let R_raw : E_tot → Three × E_h := fun p => F_raw p - L_main p
  have hR_cd : ContDiffAt ℝ (r + 1) R_raw 0 := hF_cd.sub L_main.contDiff.contDiffAt
  have hR_0 : R_raw 0 = 0 := by simp [R_raw, hF_0]
  let M : E_tot →L[ℝ] Three × E_h := fderiv ℝ R_raw 0
  have hM_vanish : ∀ (vq : Three) (vh : E_h), M ((0, 0, vq), vh) = 0 := by
    intro vq vh
    have hfd_R : fderiv ℝ R_raw 0 = fderiv ℝ F_raw 0 - L_main :=
      ((hF_cd.differentiableAt (by exact_mod_cast (by omega : r + 1 ≠ 0))).hasFDerivAt.sub
        L_main.hasFDerivAt).fderiv
    change (fderiv ℝ R_raw 0) ((0, 0, vq), vh) = 0
    rw [hfd_R, sub_apply, hF_d0 vq vh]
    exact Prod.ext
      (by change C_3 vq - C_3 vq = 0; exact sub_self _)
      (Prod.ext
        (by change D_sA vh.1 - D_sA vh.1 = 0; exact sub_self _)
        (by change D_uA vh.2 - D_uA vh.2 = 0; exact sub_self _))
  have hM_only_param : ∀ p : E_tot, M p = M ((p.1.1, p.1.2.1, 0), 0) := by
    intro p
    have hsp : p = ((p.1.1, p.1.2.1, 0), 0) + ((0, 0, p.1.2.2), p.2) :=
      Prod.ext
        (Prod.ext (by change p.1.1 = p.1.1 + 0; rw [add_zero])
          (Prod.ext (by change p.1.2.1 = p.1.2.1 + 0; rw [add_zero])
            (by change p.1.2.2 = 0 + p.1.2.2; rw [zero_add])))
        (by change p.2 = 0 + p.2; rw [zero_add])
    conv_lhs => rw [hsp, map_add, hM_vanish, add_zero]
  let R_nl : E_tot → Three × E_h := fun p => R_raw p - M p
  have hRnl_cd : ContDiffAt ℝ (r + 1) R_nl 0 := hR_cd.sub M.contDiff.contDiffAt
  have hRnl_0 : R_nl 0 = 0 := by simp [R_nl, hR_0]
  have hRnl_d0 : fderiv ℝ R_nl 0 = 0 := by
    have := ((hR_cd.differentiableAt (by exact_mod_cast (by omega : r + 1 ≠ 0))).hasFDerivAt.sub
      M.hasFDerivAt).fderiv
    exact this.trans (sub_self _)
  -- Apply `exists_small_cutoff` to `R_nl` at tolerance `δ / 2`
  obtain ⟨ρ_nl, g_nl, hρnl_pos, hgnl_cd, hgnl_eq, hgnl_b, hdgnl_b, ⟨ρ_gnl_supp, hρgnl_supp_pos, hgnl_zero⟩⟩ :=
    exists_small_cutoff r hRnl_cd hRnl_0 hRnl_d0 (half_pos hδ_pos)
  have hgnl_cdb : ContDiffBounded (r + 1) g_nl :=
    contDiffBounded_of_vanishes_outside hgnl_cd hρgnl_supp_pos hgnl_zero
  -- Build a fixed `C^∞` compactly supported cutoff `χ_lin` on `E_tot` equal to `1` on `ball 0 1`
  obtain ⟨q_sq, c₁, c₂, hc₁, hc₂, hq_cd, hq_b⟩ := exists_smooth_sq_norm E_tot
  let χ_lin : E_tot → ℝ := fun p => smoothBump (q_sq p / (4 * c₂))
  have hχ_cd : ContDiff ℝ (r + 1) χ_lin :=
    (smoothBump_contDiff (r + 1)).comp (hq_cd.of_le (by simp) |>.div_const _)
  have hχ_one : ∀ p, ‖p‖ ≤ 1 → χ_lin p = 1 := fun p hp => by
    apply smoothBump_of_le
    have h1 : q_sq p ≤ c₂ := (hq_b p).2.trans (by
      have : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
      nlinarith)
    rw [div_le_iff₀ (mul_pos (by norm_num) hc₂)]; linarith
  set R_χ : ℝ := Real.sqrt (4 * c₂ / c₁) + 1
  have hRχ_pos : 0 < R_χ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  have hχ_zero : ∀ p, R_χ ≤ ‖p‖ → χ_lin p = 0 := fun p hp => by
    apply smoothBump_of_ge
    have h1 : 4 * c₂ / c₁ ≤ ‖p‖ ^ 2 := by
      calc 4 * c₂ / c₁ = (Real.sqrt (4 * c₂ / c₁)) ^ 2 :=
            (Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hc₂.le) hc₁.le)).symm
        _ ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    have h2 : 4 * c₂ ≤ q_sq p := by
      have : 4 * c₂ ≤ c₁ * ‖p‖ ^ 2 := (div_le_iff₀ hc₁).mp h1 |>.trans_eq (mul_comm _ _)
      linarith [(hq_b p).1]
    exact (one_le_div (mul_pos (by norm_num) hc₂)).mpr h2
  let m_cut : E_tot → Three × E_h := fun p => χ_lin p • M p
  have hmcut_cd : ContDiff ℝ (r + 1) m_cut := hχ_cd.smul M.contDiff
  have hmcut_zero : ∀ p, R_χ ≤ ‖p‖ → m_cut p = 0 := fun p hp => by
    simp [m_cut, hχ_zero p hp]
  have hmcut_cdb : ContDiffBounded (r + 1) m_cut :=
    contDiffBounded_of_vanishes_outside hmcut_cd hRχ_pos hmcut_zero
  obtain ⟨B_m0, hBm0, hBm0_b⟩ := hmcut_cdb.bounded
  obtain ⟨B_m1, hBm1, hBm1_b⟩ := hmcut_cdb.fderiv_cdb.bounded
  set C_M : ℝ := max B_m0 B_m1
  have hCM_nn : 0 ≤ C_M := hBm0.trans (le_max_left _ _)
  -- Rescaling factor `σ ∈ (0, 1]`
  set σ : ℝ := min 1 (δ / (2 * (C_M + 1)))
  have hσ_pos : 0 < σ :=
    lt_min zero_lt_one (div_pos hδ_pos (mul_pos zero_lt_two (by linarith)))
  have hσ_le1 : σ ≤ 1 := min_le_left _ _
  have hσ_CM : σ * C_M ≤ δ / 2 := by
    have h1 : σ ≤ δ / (2 * (C_M + 1)) := min_le_right _ _
    have h2 : C_M ≤ C_M + 1 := by linarith
    calc σ * C_M ≤ (δ / (2 * (C_M + 1))) * (C_M + 1) :=
          mul_le_mul h1 h2 hCM_nn (div_nonneg hδ_pos.le (mul_nonneg zero_le_two (by linarith)))
      _ = δ / 2 := by field_simp
  let S_σ : E_tot →L[ℝ] E_tot :=
    ((σ • ContinuousLinearMap.fst ℝ Λ (ℝ × Three)).prod
      (((σ • ContinuousLinearMap.fst ℝ ℝ Three).prod
        (ContinuousLinearMap.snd ℝ ℝ Three)).comp (ContinuousLinearMap.snd ℝ Λ (ℝ × Three)))).comp
        (ContinuousLinearMap.fst ℝ E_c E_h)
    |>.prod (ContinuousLinearMap.snd ℝ E_c E_h)
  have hSσ_norm : ‖S_σ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      rw [one_mul, Prod.norm_def]
      refine max_le ?_ (norm_snd_le p)
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · change ‖σ • p.1.1‖ ≤ ‖p‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
        exact (mul_le_mul_of_nonneg_left ((norm_fst_le p.1).trans (norm_fst_le p)) hσ_pos.le).trans
          (by nlinarith [norm_nonneg p])
      · rw [Prod.norm_def]
        refine max_le ?_ ((norm_snd_le p.1.2).trans ((norm_snd_le p.1).trans (norm_fst_le p)))
        change ‖σ • p.1.2.1‖ ≤ ‖p‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
        exact (mul_le_mul_of_nonneg_left ((norm_fst_le p.1.2).trans ((norm_snd_le p.1).trans (norm_fst_le p)))
          hσ_pos.le).trans (by nlinarith [norm_nonneg p])
  have hM_Sσ : ∀ p : E_tot, M (S_σ p) = σ • M p := fun p => by
    rw [hM_only_param (S_σ p), hM_only_param p]
    have h1 : ((S_σ p).1.1, (S_σ p).1.2.1, (0 : Three)) = σ • (p.1.1, p.1.2.1, (0 : Three)) :=
      Prod.ext rfl (Prod.ext rfl (by change (0 : Three) = σ • (0 : Three); rw [smul_zero]))
    have h2 : (((S_σ p).1.1, (S_σ p).1.2.1, (0 : Three)), (0 : E_h)) =
        σ • ((p.1.1, p.1.2.1, (0 : Three)), (0 : E_h)) := by
      change (_, 0) = (σ • _, σ • 0)
      rw [h1, smul_zero]
    rw [h2, map_smul]
  -- Total perturbation `g_tot p = g_nl (S_σ p) + σ • m_cut p`
  let g_tot : E_tot → Three × E_h := fun p => g_nl (S_σ p) + σ • m_cut p
  have hg_tot_cdb : ContDiffBounded (r + 1) g_tot :=
    (hgnl_cdb.comp_derivBounded (ContDiffDerivBounded.clm S_σ)).add (hmcut_cdb.smul_const σ)
  have hg_tot_b : ∀ p, ‖g_tot p‖ ≤ δ := fun p => by
    have h1 : ‖g_nl (S_σ p)‖ ≤ δ / 2 := hgnl_b (S_σ p)
    have h2 : ‖σ • m_cut p‖ ≤ δ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
      exact (mul_le_mul_of_nonneg_left ((hBm0_b p).trans (le_max_left _ _)) hσ_pos.le).trans hσ_CM
    exact (norm_add_le _ _).trans (by linarith)
  have hdg_tot_b : ∀ p, ‖fderiv ℝ g_tot p‖ ≤ δ := fun p => by
    have hfd1 := ((hgnl_cd.differentiable (by exact_mod_cast (by omega : r + 1 ≠ 0))) (S_σ p)).hasFDerivAt.comp p
      S_σ.hasFDerivAt
    have hfd2 := ((hmcut_cd.differentiable (by exact_mod_cast (by omega : r + 1 ≠ 0))) p).hasFDerivAt.const_smul σ
    have hfd := (hfd1.add hfd2).fderiv
    change ‖fderiv ℝ g_tot p‖ ≤ δ
    rw [show fderiv ℝ g_tot p = (fderiv ℝ g_nl (S_σ p)).comp S_σ + σ • fderiv ℝ m_cut p from
      (hfd1.add hfd2).fderiv]
    have h1 : ‖(fderiv ℝ g_nl (S_σ p)).comp S_σ‖ ≤ δ / 2 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (hdgnl_b (S_σ p)) hSσ_norm (norm_nonneg _) (half_pos hδ_pos).le).trans (by linarith))
    have h2 : ‖σ • fderiv ℝ m_cut p‖ ≤ δ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
      exact (mul_le_mul_of_nonneg_left ((hBm1_b p).trans (le_max_right _ _)) hσ_pos.le).trans hσ_CM
    exact (norm_add_le _ _).trans (by linarith)
  -- Agreement with `F_raw (S_σ p)` on `ball 0 (min 1 ρ_nl)`
  set ρ_agree : ℝ := min 1 ρ_nl
  have hρ_agree_pos : 0 < ρ_agree := lt_min zero_lt_one hρnl_pos
  have h_agree : ∀ (dμ : Λ) (ε : ℝ) (q : Three) (h : E_h),
      ‖((dμ, ε, q), h)‖ < ρ_agree →
      (C_3 q, (D_sA h.1, D_uA h.2)) + g_tot ((dμ, ε, q), h) = F_raw ((σ • dμ, σ * ε, q), h) := by
    intro dμ ε q h hlt
    set p : E_tot := ((dμ, ε, q), h)
    have hp1 : ‖p‖ ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
    have hSp : S_σ p ∈ Metric.ball 0 ρ_nl := by
      rw [Metric.mem_ball, dist_zero_right]
      exact ((S_σ.le_opNorm p).trans (mul_le_mul_of_nonneg_right hSσ_norm (norm_nonneg p))).trans_lt
        (by rw [one_mul]; exact hlt.trans_le (min_le_right _ _))
    have hgt : g_tot p = R_raw (S_σ p) := by
      change g_nl (S_σ p) + σ • (χ_lin p • M p) = R_raw (S_σ p)
      rw [hχ_one p hp1, one_smul, hgnl_eq (S_σ p) hSp, ← hM_Sσ p]
      exact sub_add_cancel _ _
    rw [hgt]
    change L_main (S_σ p) + (F_raw (S_σ p) - L_main (S_σ p)) = F_raw (S_σ p)
    exact add_sub_cancel _ _
  -- Check `fderiv ℝ g_tot 0 = 0`!
  -- Wait: `fderiv ℝ (fun p => σ • m_cut p) 0 = σ • M`, NOT `0`!
  -- Look at the plan: the lemma should only assert `∀ vq vh, fderiv ℝ g_tot 0 ((0, 0, vq), vh) = 0`!
  -- Split `g_tot` into `(g_c, g_s, g_u)` and invoke `exists_global_invariant_graph`
  let ι_c : Three →L[ℝ] E_c :=
    (0 : Three →L[ℝ] Λ).prod ((0 : Three →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Three))
  let g_c : E_tot → E_c := fun p => ι_c (g_tot p).1
  let g_s : E_tot → E_sA := fun p => (g_tot p).2.1
  let g_u : E_tot → E_uA := fun p => (g_tot p).2.2
  have hgc_cdb : ContDiffBounded (r + 1) g_c :=
    ContDiffBounded.clm_comp_left ι_c
      (ContDiffBounded.clm_comp_left (ContinuousLinearMap.fst ℝ Three E_h) hg_tot_cdb)
  have hgs_cdb : ContDiffBounded (r + 1) g_s :=
    ContDiffBounded.clm_comp_left
      ((ContinuousLinearMap.fst ℝ E_sA E_uA).comp (ContinuousLinearMap.snd ℝ Three E_h)) hg_tot_cdb
  have hgu_cdb : ContDiffBounded (r + 1) g_u :=
    ContDiffBounded.clm_comp_left
      ((ContinuousLinearMap.snd ℝ E_sA E_uA).comp (ContinuousLinearMap.snd ℝ Three E_h)) hg_tot_cdb
  have hιc_norm : ∀ q : Three, ‖ι_c q‖ = ‖q‖ := fun q => by
    change max ‖(0 : Λ)‖ (max ‖(0 : ℝ)‖ ‖q‖) = ‖q‖
    simp [norm_nonneg]
  have hg_b : ∀ p, ‖g_c p‖ ≤ δ ∧ ‖g_s p‖ ≤ δ ∧ ‖g_u p‖ ≤ δ := fun p =>
    ⟨by rw [hιc_norm]; exact (norm_fst_le (g_tot p)).trans (hg_tot_b p),
     ((norm_fst_le (g_tot p).2).trans (norm_snd_le (g_tot p))).trans (hg_tot_b p),
     ((norm_snd_le (g_tot p).2).trans (norm_snd_le (g_tot p))).trans (hg_tot_b p)⟩
  have hdg_b : ∀ p, ‖fderiv ℝ g_c p‖ ≤ δ ∧ ‖fderiv ℝ g_s p‖ ≤ δ ∧ ‖fderiv ℝ g_u p‖ ≤ δ := fun p => by
    have hfd_tot := (hg_tot_cdb.of_le (Nat.succ_pos r) |>.differentiable p).hasFDerivAt
    refine ⟨?_, ?_, ?_⟩
    · have hfd_c := ((ι_c.comp (ContinuousLinearMap.fst ℝ Three E_h)).hasFDerivAt.comp p hfd_tot).fderiv
      change ‖fderiv ℝ g_c p‖ ≤ δ
      rw [show fderiv ℝ g_c p = (ι_c.comp (ContinuousLinearMap.fst ℝ Three E_h)).comp (fderiv ℝ g_tot p) from hfd_c]
      refine ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => ?_
      change ‖ι_c ((fderiv ℝ g_tot p v).1)‖ ≤ δ * ‖v‖
      rw [hιc_norm]
      exact (norm_fst_le _).trans (((fderiv ℝ g_tot p).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hdg_tot_b p) (norm_nonneg v)))
    · have hfd_s := ((((ContinuousLinearMap.fst ℝ E_sA E_uA).comp
        (ContinuousLinearMap.snd ℝ Three E_h))).hasFDerivAt.comp p hfd_tot).fderiv
      change ‖fderiv ℝ g_s p‖ ≤ δ
      rw [show fderiv ℝ g_s p = ((ContinuousLinearMap.fst ℝ E_sA E_uA).comp
        (ContinuousLinearMap.snd ℝ Three E_h)).comp (fderiv ℝ g_tot p) from hfd_s]
      refine ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => ?_
      exact ((norm_fst_le _).trans (norm_snd_le _)).trans (((fderiv ℝ g_tot p).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hdg_tot_b p) (norm_nonneg v)))
    · have hfd_u := ((((ContinuousLinearMap.snd ℝ E_sA E_uA).comp
        (ContinuousLinearMap.snd ℝ Three E_h))).hasFDerivAt.comp p hfd_tot).fderiv
      change ‖fderiv ℝ g_u p‖ ≤ δ
      rw [show fderiv ℝ g_u p = ((ContinuousLinearMap.snd ℝ E_sA E_uA).comp
        (ContinuousLinearMap.snd ℝ Three E_h)).comp (fderiv ℝ g_tot p) from hfd_u]
      refine ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => ?_
      exact ((norm_snd_le _).trans (norm_snd_le _)).trans (((fderiv ℝ g_tot p).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hdg_tot_b p) (norm_nonneg v)))
  obtain ⟨u, hu_cdb, hu_bd, hdu_bd, hu_invs, hu_invu, huniq_two, _⟩ :=
    hgraph g_c g_s g_u hgc_cdb hgs_cdb hgu_cdb hg_b hdg_b
  -- `g_tot 0 = 0` so `u 0 = 0` by `huniq_two` on the constant zero orbit
  have hg_tot_0 : g_tot 0 = 0 := by
    simp [g_tot, hgnl_eq 0 (by simpa using hρnl_pos), hRnl_0, m_cut]
  have hu_0 : u 0 = 0 := by
    have := huniq_two (fun _ => 0) (fun _ => by simp) (fun _ => by
      simp [C_ext, C_ext_fwd, g_c, g_s, g_u, hg_tot_0]) 0
    exact this.symm
  -- `fderiv ℝ g_tot 0` vanishes on `(0, 0, vq, vh)`
  have hfg_vanish : ∀ (vq : Three) (vh : E_h), fderiv ℝ g_tot 0 ((0, 0, vq), vh) = 0 := by
    intro vq vh
    have hfd1 := ((hgnl_cd.differentiable (by exact_mod_cast (by omega : r + 1 ≠ 0))) (S_σ 0)).hasFDerivAt.comp 0
      S_σ.hasFDerivAt
    have hfd2 := ((hmcut_cd.differentiable (by exact_mod_cast (by omega : r + 1 ≠ 0))) 0).hasFDerivAt.const_smul σ
    have hgnl_d0 : fderiv ℝ g_nl 0 = 0 := by
      have hev : g_nl =ᶠ[𝓝 0] R_nl :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hρnl_pos) fun p hp => hgnl_eq p hp
      rw [hev.fderiv_eq, hRnl_d0]
    have hm_d0 : fderiv ℝ m_cut 0 = M := by
      have hev : m_cut =ᶠ[𝓝 0] M :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun p hp => by
          simp [m_cut, hχ_one p (by rw [Metric.mem_ball, dist_zero_right] at hp; exact hp.le)]
      rw [hev.fderiv_eq, M.fderiv]
    rw [show fderiv ℝ g_tot 0 = (fderiv ℝ g_nl (S_σ 0)).comp S_σ + σ • fderiv ℝ m_cut 0 from
      (hfd1.add hfd2).fderiv]
    change (fderiv ℝ g_nl (S_σ 0)) (S_σ ((0, 0, vq), vh)) + σ • (fderiv ℝ m_cut 0) ((0, 0, vq), vh) = 0
    rw [map_zero, hgnl_d0, hm_d0, hM_vanish vq vh]
    simp
  exact ⟨σ, ρ_agree, g_tot, u, hσ_pos, hσ_le1, hρ_agree_pos, hg_tot_cdb, hu_cdb, hu_0,
    hfg_vanish, hu_bd, hdu_bd, h_agree,
    fun x => by
      have hx : C_ext x + g_c (x, u x) = (x.1, x.2.1, C_3 x.2.2 + (g_tot (x, u x)).1) :=
        Prod.ext (by change x.1 + 0 = x.1; rw [add_zero])
          (Prod.ext (by change x.2.1 + 0 = x.2.1; rw [add_zero]) rfl)
      have := hu_invs x
      rwa [hx] at this,
    fun x => by
      have hx : C_ext x + g_c (x, u x) = (x.1, x.2.1, C_3 x.2.2 + (g_tot (x, u x)).1) :=
        Prod.ext (by change x.1 + 0 = x.1; rw [add_zero])
          (Prod.ext (by change x.2.1 + 0 = x.2.1; rw [add_zero]) rfl)
      have := hu_invu x
      rwa [hx] at this,
    fun dμ ε q h hh hfix =>
      (huniq_two (fun _ => ((dμ, ε, q), h)) (fun _ => hh) (fun _ => by
        refine ⟨?_, ?_, ?_⟩
        · have h1 := congrArg Prod.fst hfix
          exact Prod.ext (by change dμ = dμ + 0; rw [add_zero])
            (Prod.ext (by change ε = ε + 0; rw [add_zero]) h1.symm)
        · exact (congrArg (fun p : Three × E_h => p.2.1) hfix).symm
        · exact (congrArg (fun p : Three × E_h => p.2.2) hfix).symm) 0)⟩

/-! ### Helper 6: Tangent space of centre slice equals range of spectral projection -/

private lemma centre_tangent_eq_proj_range {Λ E E_sA E_uA : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E_sA] [NormedSpace ℝ E_sA] [FiniteDimensional ℝ E_sA]
    [NormedAddCommGroup E_uA] [NormedSpace ℝ E_uA] [FiniteDimensional ℝ E_uA]
    (d : Data Λ E) (μ₀ : Λ)
    (C_3 sc : Three ≃L[ℝ] Three) (D_sA : E_sA →L[ℝ] E_sA) (D_uA : E_uA ≃L[ℝ] E_uA)
    {μ_c lam : ℝ} (hμ : 1 ≤ μ_c) (hlam0 : 0 ≤ lam) (hgap : lam * μ_c < 1)
    (hC : ‖C_3.toContinuousLinearMap‖ ≤ μ_c)
    (hCinv : ‖C_3.symm.toContinuousLinearMap‖ ≤ μ_c)
    (hDs : ‖D_sA‖ ≤ lam)
    (hDu_inv : ‖D_uA.symm.toContinuousLinearMap‖ ≤ lam)
    (Φ : (Three × (E_sA × E_uA)) ≃L[ℝ] E)
    (hΦ_proj₀ : ∀ (q_s : Three) (h : E_sA × E_uA), (Φ.symm (d.proj μ₀ 0 (Φ (q_s, h)))).1 = q_s)
    (hΦ_L₀ : ∀ (h : E_sA × E_uA), (Φ.symm (lin d μ₀ 0 (Φ (0, h)))).2 = (D_sA h.1, D_uA h.2))
    (embed₀ : Λ → ℝ → Three → E) (step₀ : Λ → ℝ → Three → Three) (q_surf : Λ → Plane → Three)
    (hP_inj : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0), Function.Injective (fderiv ℝ (embed₀ p.1 0) (q_surf p.1 p.2)))
    (hL_cont : ContinuousAt (fun p : Λ × Plane => lin d p.1 p.2) (μ₀, 0))
    (hQ_cont : ContinuousAt (fun p : Λ × Plane => d.proj p.1 p.2) (μ₀, 0))
    (hS_cont : ContinuousAt (fun p : Λ × Plane => fderiv ℝ (step₀ p.1 0) (q_surf p.1 p.2)) (μ₀, 0))
    (hS_0 : sc.toContinuousLinearMap.comp
      ((fderiv ℝ (step₀ μ₀ 0) (q_surf μ₀ 0)).comp sc.symm.toContinuousLinearMap) = C_3.toContinuousLinearMap)
    (hinter : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
      spectral d p.1 p.2 ∧
      (lin d p.1 p.2).comp (fderiv ℝ (embed₀ p.1 0) (q_surf p.1 p.2)) =
        (fderiv ℝ (embed₀ p.1 0) (q_surf p.1 p.2)).comp (fderiv ℝ (step₀ p.1 0) (q_surf p.1 p.2))) :
    ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
      Set.range (fderiv ℝ (embed₀ p.1 0) (q_surf p.1 p.2)) = Set.range (d.proj p.1 p.2) := by
  let E_h := E_sA × E_uA
  obtain ⟨η_lin, hη_pos, hSylv⟩ :=
    exists_linear_sylvester_tol C_3 D_sA D_uA hμ hlam0 hgap hC hCinv hDs hDu_inv
  let π_c : E →L[ℝ] Three := (ContinuousLinearMap.fst ℝ Three E_h).comp Φ.symm.toContinuousLinearMap
  let π_h : E →L[ℝ] E_h := (ContinuousLinearMap.snd ℝ Three E_h).comp Φ.symm.toContinuousLinearMap
  let ι_c : Three →L[ℝ] E := Φ.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Three E_h)
  let ι_h : E_h →L[ℝ] E := Φ.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Three E_h)
  have hπc_proj₀ : ∀ y : E, π_c (d.proj μ₀ 0 y) = π_c y := fun y => by
    have h := hΦ_proj₀ (Φ.symm y).1 (Φ.symm y).2
    simpa [π_c] using h
  have hsplit_E : ∀ y : E, ι_c (π_c y) + ι_h (π_h y) = y := fun y => by
    change Φ ((Φ.symm y).1, 0) + Φ (0, (Φ.symm y).2) = y
    rw [← map_add, show ((Φ.symm y).1, (0 : E_h)) + (0, (Φ.symm y).2) = Φ.symm y by ext <;> simp,
      Φ.apply_symm_apply]
  let D_diag : E_h →L[ℝ] E_h := ContinuousLinearMap.prodMap D_sA D_uA.toContinuousLinearMap
  have hLtilde_0 : π_h.comp ((lin d μ₀ 0).comp ι_h) = D_diag :=
    ContinuousLinearMap.ext fun h => by
      change (Φ.symm (lin d μ₀ 0 (Φ (0, h)))).2 = (D_sA h.1, D_uA h.2)
      exact hΦ_L₀ h
  -- Continuity of the 4 smallness conditions at `(μ₀, 0)`
  have hLtilde_cont : ContinuousAt (fun p : Λ × Plane =>
      ‖π_h.comp ((lin d p.1 p.2).comp ι_h) - D_diag‖) (μ₀, 0) :=
    (((((ContinuousLinearMap.compL ℝ E_h E E_h) π_h).continuous.comp
      (((ContinuousLinearMap.compL ℝ E_h E E).flip ι_h).continuous.comp
        continuous_id)).continuousAt.comp hL_cont).sub continuousAt_const).norm
  have hSsc_cont : ContinuousAt (fun p : Λ × Plane =>
      ‖sc.toContinuousLinearMap.comp
        ((fderiv ℝ (step₀ p.1 0) (q_surf p.1 p.2)).comp sc.symm.toContinuousLinearMap) -
        C_3.toContinuousLinearMap‖) (μ₀, 0) :=
    (((((ContinuousLinearMap.compL ℝ Three Three Three) sc.toContinuousLinearMap).continuous.comp
      (((ContinuousLinearMap.compL ℝ Three Three Three).flip sc.symm.toContinuousLinearMap).continuous.comp
        continuous_id)).continuousAt.comp hS_cont).sub continuousAt_const).norm
  have hQdiff_cont : ContinuousAt (fun p : Λ × Plane => ‖d.proj μ₀ 0 - d.proj p.1 p.2‖) (μ₀, 0) :=
    (continuousAt_const.sub hQ_cont).norm
  have hc1 : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
      ‖π_h.comp ((lin d p.1 p.2).comp ι_h) - D_diag‖ < η_lin := by
    have h0 : ‖π_h.comp ((lin d μ₀ 0).comp ι_h) - D_diag‖ = 0 := by rw [hLtilde_0, sub_self, norm_zero]
    exact hLtilde_cont.eventually (h0 ▸ Iio_mem_nhds hη_pos)
  have hc2 : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
      ‖sc.toContinuousLinearMap.comp
        ((fderiv ℝ (step₀ p.1 0) (q_surf p.1 p.2)).comp sc.symm.toContinuousLinearMap) -
        C_3.toContinuousLinearMap‖ < η_lin := by
    have h0 : ‖sc.toContinuousLinearMap.comp
        ((fderiv ℝ (step₀ μ₀ 0) (q_surf μ₀ 0)).comp sc.symm.toContinuousLinearMap) -
        C_3.toContinuousLinearMap‖ = 0 := by rw [hS_0, sub_self, norm_zero]
    exact hSsc_cont.eventually (h0 ▸ Iio_mem_nhds hη_pos)
  have hc3 : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
      ‖π_c‖ * ‖ι_c‖ * ‖d.proj μ₀ 0 - d.proj p.1 p.2‖ < 1 / 2 := by
    have hcont : ContinuousAt (fun p : Λ × Plane => ‖π_c‖ * ‖ι_c‖ * ‖d.proj μ₀ 0 - d.proj p.1 p.2‖) (μ₀, 0) :=
      continuousAt_const.mul hQdiff_cont
    have h0 : ‖π_c‖ * ‖ι_c‖ * ‖d.proj μ₀ 0 - d.proj μ₀ 0‖ = 0 := by simp
    exact hcont.eventually (h0 ▸ Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hc4 : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
      ‖π_h‖ * ‖lin d p.1 p.2‖ * ‖ι_c‖ * (2 * ‖π_c‖ * ‖ι_h‖ * ‖d.proj μ₀ 0 - d.proj p.1 p.2‖) < η_lin := by
    have hcont : ContinuousAt (fun p : Λ × Plane =>
        ‖π_h‖ * ‖lin d p.1 p.2‖ * ‖ι_c‖ * (2 * ‖π_c‖ * ‖ι_h‖ * ‖d.proj μ₀ 0 - d.proj p.1 p.2‖)) (μ₀, 0) :=
      ((continuousAt_const.mul hL_cont.norm).mul continuousAt_const).mul
        (continuousAt_const.mul hQdiff_cont)
    have h0 : ‖π_h‖ * ‖lin d μ₀ 0‖ * ‖ι_c‖ * (2 * ‖π_c‖ * ‖ι_h‖ * ‖d.proj μ₀ 0 - d.proj μ₀ 0‖) = 0 := by simp
    exact hcont.eventually (h0 ▸ Iio_mem_nhds hη_pos)
  filter_upwards [hP_inj, hinter, hc1, hc2, hc3, hc4] with p hPinj ⟨hspec, hcomm⟩ h1 h2 h3 h4
  set Q_w := d.proj p.1 p.2
  set L_w := lin d p.1 p.2
  set P_w := fderiv ℝ (embed₀ p.1 0) (q_surf p.1 p.2)
  set S_w := fderiv ℝ (step₀ p.1 0) (q_surf p.1 p.2)
  set S_w_sc := sc.toContinuousLinearMap.comp (S_w.comp sc.symm.toContinuousLinearMap)
  set L_tilde := π_h.comp (L_w.comp ι_h)
  set K_w : Three →L[ℝ] E := (ContinuousLinearMap.id ℝ E - Q_w).comp (P_w.comp sc.symm.toContinuousLinearMap)
  set B : Three →L[ℝ] E_h := π_h.comp K_w
  set ε_Q : ℝ := 2 * ‖π_c‖ * ‖ι_h‖ * ‖d.proj μ₀ 0 - Q_w‖
  have hQ_idem : ∀ z, Q_w (Q_w z) = Q_w z := fun z => (hspec.2.2.2.1 z).1
  have hQ_comm : ∀ z, Q_w (L_w z) = L_w (Q_w z) := fun z => (hspec.2.2.2.1 z).2
  have hQK : ∀ q, Q_w (K_w q) = 0 := fun q => by
    change Q_w (P_w (sc.symm q) - Q_w (P_w (sc.symm q))) = 0
    rw [map_sub, hQ_idem, sub_self]
  -- Bound `‖π_c.comp K_w‖ ≤ ε_Q * ‖B‖`
  have hπcK_le : ‖π_c.comp K_w‖ ≤ ε_Q * ‖B‖ := by
    have hstep : ‖π_c.comp K_w‖ ≤
        (‖π_c‖ * ‖ι_c‖ * ‖d.proj μ₀ 0 - Q_w‖) * ‖π_c.comp K_w‖ +
        (‖π_c‖ * ‖ι_h‖ * ‖d.proj μ₀ 0 - Q_w‖) * ‖B‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
          (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)))
        fun q => ?_
      have hid : π_c (K_w q) = π_c ((d.proj μ₀ 0 - Q_w) (ι_c (π_c (K_w q)) + ι_h (B q))) := by
        rw [show ι_c (π_c (K_w q)) + ι_h (B q) = K_w q from hsplit_E (K_w q),
          sub_apply, map_sub, hπc_proj₀ (K_w q), hQK q, map_zero, sub_zero]
      change ‖π_c (K_w q)‖ ≤ _
      rw [hid]
      have htri : ‖ι_c (π_c (K_w q)) + ι_h (B q)‖ ≤ ‖ι_c‖ * ‖π_c.comp K_w‖ * ‖q‖ + ‖ι_h‖ * ‖B‖ * ‖q‖ := by
        have ht := norm_add_le (ι_c (π_c (K_w q))) (ι_h (B q))
        have ha : ‖ι_c (π_c (K_w q))‖ ≤ ‖ι_c‖ * (‖π_c.comp K_w‖ * ‖q‖) :=
          (ι_c.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((π_c.comp K_w).le_opNorm q) (norm_nonneg _))
        have hb : ‖ι_h (B q)‖ ≤ ‖ι_h‖ * (‖B‖ * ‖q‖) :=
          (ι_h.le_opNorm _).trans (mul_le_mul_of_nonneg_left (B.le_opNorm q) (norm_nonneg _))
        linarith only [ht, ha, hb]
      calc ‖π_c ((d.proj μ₀ 0 - Q_w) (ι_c (π_c (K_w q)) + ι_h (B q)))‖
          ≤ ‖π_c‖ * (‖d.proj μ₀ 0 - Q_w‖ * ‖ι_c (π_c (K_w q)) + ι_h (B q)‖) :=
            (π_c.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((d.proj μ₀ 0 - Q_w).le_opNorm _) (norm_nonneg _))
        _ ≤ ‖π_c‖ * (‖d.proj μ₀ 0 - Q_w‖ * (‖ι_c‖ * ‖π_c.comp K_w‖ * ‖q‖ + ‖ι_h‖ * ‖B‖ * ‖q‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (norm_nonneg _)) (norm_nonneg _)
        _ = ((‖π_c‖ * ‖ι_c‖ * ‖d.proj μ₀ 0 - Q_w‖) * ‖π_c.comp K_w‖ +
             (‖π_c‖ * ‖ι_h‖ * ‖d.proj μ₀ 0 - Q_w‖) * ‖B‖) * ‖q‖ := by ring
    have hhalf : (‖π_c‖ * ‖ι_c‖ * ‖d.proj μ₀ 0 - Q_w‖) * ‖π_c.comp K_w‖ ≤ (1 / 2) * ‖π_c.comp K_w‖ :=
      mul_le_mul_of_nonneg_right h3.le (norm_nonneg _)
    have hcomb : (1 / 2) * ‖π_c.comp K_w‖ ≤ (‖π_c‖ * ‖ι_h‖ * ‖d.proj μ₀ 0 - Q_w‖) * ‖B‖ := by
      linarith only [hstep, hhalf]
    have hfin : ‖π_c.comp K_w‖ ≤ (2 * ‖π_c‖ * ‖ι_h‖ * ‖d.proj μ₀ 0 - Q_w‖) * ‖B‖ := by
      linarith only [hcomb]
    exact hfin
  -- Defect bound `‖L_tilde.comp B - B.comp S_w_sc‖ ≤ η_lin * ‖B‖`
  have hLK : L_w.comp K_w = K_w.comp S_w_sc :=
    ContinuousLinearMap.ext fun q => by
      have hc := congrArg (fun T : Three →L[ℝ] E => T (sc.symm q)) hcomm
      change L_w (P_w (sc.symm q)) = P_w (S_w (sc.symm q)) at hc
      change L_w (P_w (sc.symm q) - Q_w (P_w (sc.symm q))) =
        P_w (sc.symm (sc (S_w (sc.symm q)))) - Q_w (P_w (sc.symm (sc (S_w (sc.symm q)))))
      rw [sc.symm_apply_apply, map_sub, ← hQ_comm, hc]
  have hdef : ‖L_tilde.comp B - B.comp S_w_sc‖ ≤ η_lin * ‖B‖ := by
    have heq : L_tilde.comp B - B.comp S_w_sc = -(π_h.comp (L_w.comp (ι_c.comp (π_c.comp K_w)))) :=
      ContinuousLinearMap.ext fun q => by
        have hlk := congrArg (fun T : Three →L[ℝ] E => π_h (T q)) hLK
        change π_h (L_w (K_w q)) = B (S_w_sc q) at hlk
        have hsp : π_h (L_w (K_w q)) = π_h (L_w (ι_c (π_c (K_w q)))) + L_tilde (B q) := by
          conv_lhs => rw [← hsplit_E (K_w q), map_add, map_add]
          rfl
        change L_tilde (B q) - B (S_w_sc q) = -π_h (L_w (ι_c (π_c (K_w q))))
        rw [← hlk, hsp]; abel
    rw [heq, norm_neg]
    have hnorm : ‖π_h.comp (L_w.comp (ι_c.comp (π_c.comp K_w)))‖ ≤
        ‖π_h‖ * ‖L_w‖ * ‖ι_c‖ * (ε_Q * ‖B‖) := by
      have ha := ContinuousLinearMap.opNorm_comp_le π_h (L_w.comp (ι_c.comp (π_c.comp K_w)))
      have hb := ContinuousLinearMap.opNorm_comp_le L_w (ι_c.comp (π_c.comp K_w))
      have hc := ContinuousLinearMap.opNorm_comp_le ι_c (π_c.comp K_w)
      have h1 : ‖π_h.comp (L_w.comp (ι_c.comp (π_c.comp K_w)))‖ ≤ ‖π_h‖ * (‖L_w‖ * (‖ι_c‖ * ‖π_c.comp K_w‖)) :=
        ha.trans (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))) (norm_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hπcK_le (norm_nonneg ι_c)) (norm_nonneg L_w))
        (norm_nonneg π_h)
      exact (h1.trans h2).trans_eq (by ring)
    exact (hnorm.trans_eq (by
        rw [← mul_assoc] : ‖π_h‖ * ‖L_w‖ * ‖ι_c‖ * (ε_Q * ‖B‖) =
          (‖π_h‖ * ‖L_w‖ * ‖ι_c‖ * ε_Q) * ‖B‖)).trans
      (mul_le_mul_of_nonneg_right h4.le (norm_nonneg B))
  -- Apply Sylvester uniqueness
  have hB0 : B = 0 := hSylv L_tilde S_w_sc B h1.le h2.le hdef
  have hπcK0 : π_c.comp K_w = 0 := norm_eq_zero.mp (le_antisymm
    (by simpa [hB0] using hπcK_le) (norm_nonneg _))
  have hK0 : ∀ q : Three, K_w q = 0 := fun q => by
    rw [← hsplit_E (K_w q)]
    have ha : π_c (K_w q) = 0 := congrArg (fun T : Three →L[ℝ] Three => T q) hπcK0
    have hb : π_h (K_w q) = 0 := congrArg (fun T : Three →L[ℝ] E_h => T q) hB0
    simp [ha, hb]
  have hsub : LinearMap.range P_w.toLinearMap ≤ LinearMap.range Q_w.toLinearMap := by
    rintro _ ⟨q, rfl⟩
    have h0 := hK0 (sc q)
    change P_w (sc.symm (sc q)) - Q_w (P_w (sc.symm (sc q))) = 0 at h0
    rw [sc.symm_apply_apply, sub_eq_zero] at h0
    exact ⟨P_w q, h0.symm⟩
  have hfr_eq : Module.finrank ℝ (LinearMap.range Q_w.toLinearMap) ≤
      Module.finrank ℝ (LinearMap.range P_w.toLinearMap) := by
    rw [spectral_proj_finrank_eq_three d p.1 p.2 hspec, LinearMap.finrank_range_of_inj hPinj]
    simp [Three]
  have hlin_eq : LinearMap.range P_w.toLinearMap = LinearMap.range Q_w.toLinearMap :=
    Submodule.eq_of_le_of_finrank_le hsub hfr_eq
  exact congrArg (fun s : Submodule ℝ E => (s : Set E)) hlin_eq

private lemma local_intertwining_and_lin_cont {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) (μ₀ : Λ) {y₀ : E} {r : ℕ} (hr : 2 ≤ r) {δ_P r₂ : ℝ}
    (hδP_pos : 0 < δ_P) (hr₂_pos : 0 < r₂)
    (P_ext_swap : (Λ × E) × ℝ → E) (P_tilde : Λ × ℝ × E → E)
    (hPext_cd : ContDiffOn ℝ (r + 2 : ℕ) P_ext_swap (Metric.ball (μ₀, y₀) δ_P ×ˢ Ioo (-δ_P) δ_P))
    (hPtilde_def : ∀ p, P_tilde p = P_ext_swap ((p.1, p.2.2), p.2.1))
    (hPtilde_eq : ∀ μ ε y, μ ∈ Metric.ball μ₀ δ_P → ε ∈ Ico 0 δ_P → y ∈ Metric.ball y₀ δ_P →
      P_tilde (μ, ε, y) = (d.tube μ ε).P y)
    (embed₀ : Λ → ℝ → Three → E) (step₀ : Λ → ℝ → Three → Three) (q_surf : Λ → Plane → Three)
    (hembed_cd : ContDiff ℝ r (fun p : Λ × ℝ × Three => embed₀ p.1 p.2.1 p.2.2))
    (hstep_cd : ContDiff ℝ r (fun p : Λ × ℝ × Three => step₀ p.1 p.2.1 p.2.2))
    (hqsurf_0 : q_surf μ₀ 0 = 0)
    (hqsurf_cont : ContinuousAt (Function.uncurry q_surf) (μ₀, 0))
    (hsurf_cont : ContinuousAt (Function.uncurry d.surface) (μ₀, 0))
    (hy₀ : d.surface μ₀ 0 = y₀)
    (hqsurf_spec : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0), spectral d p.1 p.2)
    (hsurf_inter : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
      embed₀ p.1 0 (q_surf p.1 p.2) = d.surface p.1 p.2 ∧
      step₀ p.1 0 (q_surf p.1 p.2) = q_surf p.1 p.2)
    (hr₂_bd : ∀ μ q, dist (μ, (0 : ℝ), q) (μ₀, 0, 0) < r₂ →
      dist μ μ₀ < δ_P ∧ dist (embed₀ μ 0 q) y₀ < δ_P ∧
      (d.tube μ 0).P (embed₀ μ 0 q) = embed₀ μ 0 (step₀ μ 0 q)) :
    (∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
      spectral d p.1 p.2 ∧
      (lin d p.1 p.2).comp (fderiv ℝ (embed₀ p.1 0) (q_surf p.1 p.2)) =
        (fderiv ℝ (embed₀ p.1 0) (q_surf p.1 p.2)).comp (fderiv ℝ (step₀ p.1 0) (q_surf p.1 p.2))) ∧
    ContinuousAt (fun p : Λ × Plane => lin d p.1 p.2) (μ₀, 0) := by
  have hopen_P : IsOpen (Metric.ball (μ₀, y₀) δ_P ×ˢ Ioo (-δ_P) δ_P) :=
    Metric.isOpen_ball.prod isOpen_Ioo
  have hPtilde_at : ∀ μ y, dist μ μ₀ < δ_P → dist y y₀ < δ_P →
      ContDiffAt ℝ (r + 2 : ℕ) P_tilde (μ, 0, y) := fun μ y hμ hy => by
    have hmem : ((μ, y), (0 : ℝ)) ∈ Metric.ball (μ₀, y₀) δ_P ×ˢ Ioo (-δ_P) δ_P :=
      ⟨by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hμ hy, neg_lt_zero.mpr hδP_pos, hδP_pos⟩
    have hswap : ContDiff ℝ (r + 2 : ℕ) (fun p : Λ × ℝ × E => ((p.1, p.2.2), p.2.1)) :=
      (contDiff_fst.prodMk contDiff_snd.snd).prodMk contDiff_snd.fst
    have heq : P_tilde = fun p : Λ × ℝ × E => P_ext_swap ((p.1, p.2.2), p.2.1) := funext hPtilde_def
    rw [heq]
    exact (hPext_cd.contDiffAt (hopen_P.mem_nhds hmem)).comp (μ, 0, y) hswap.contDiffAt
  constructor
  · have hq_in_r2 : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
        dist (p.1, (0 : ℝ), q_surf p.1 p.2) (μ₀, 0, 0) < r₂ := by
      obtain ⟨r_q, hr_q, hr_q_spec⟩ := Metric.eventually_nhds_iff.mp
        (hqsurf_cont.eventually (Metric.ball_mem_nhds (q_surf μ₀ 0) hr₂_pos))
      refine Metric.eventually_nhds_iff.mpr ⟨min r₂ r_q, lt_min hr₂_pos hr_q, fun p hp => ?_⟩
      have hp1 : dist p.1 μ₀ < r₂ := by
        rw [Prod.dist_eq] at hp
        exact (le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))
      have hp2 : dist (q_surf p.1 p.2) 0 < r₂ := by
        have h := Metric.mem_ball.mp (hr_q_spec (hp.trans_le (min_le_right _ _)))
        change dist (q_surf p.1 p.2) (q_surf μ₀ 0) < r₂ at h
        rwa [hqsurf_0] at h
      have hp0 : dist (0 : ℝ) 0 < r₂ := by rw [dist_self]; exact hr₂_pos
      exact max_lt hp1 (max_lt hp0 hp2)
    filter_upwards [hqsurf_spec, hsurf_inter, hq_in_r2] with p hspec ⟨hemb_s, hstep_s⟩ hin
    refine ⟨hspec, ?_⟩
    obtain ⟨hdμ, hdy, _⟩ := hr₂_bd p.1 (q_surf p.1 p.2) hin
    have hPt_at := hPtilde_at p.1 (embed₀ p.1 0 (q_surf p.1 p.2)) hdμ hdy
    have hev_eq : (fun q => (d.tube p.1 0).P (embed₀ p.1 0 q)) =ᶠ[𝓝 (q_surf p.1 p.2)]
        (fun q => embed₀ p.1 0 (step₀ p.1 0 q)) := by
      have hopen : IsOpen {q : Three | dist (p.1, (0 : ℝ), q) (μ₀, 0, 0) < r₂} :=
        isOpen_lt ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).dist continuous_const)
          continuous_const
      filter_upwards [hopen.mem_nhds hin] with q hq
      exact (hr₂_bd p.1 q hq).2.2
    have hP_diff : DifferentiableAt ℝ (d.tube p.1 0).P (embed₀ p.1 0 (q_surf p.1 p.2)) := by
      have hev_P : (d.tube p.1 0).P =ᶠ[𝓝 (embed₀ p.1 0 (q_surf p.1 p.2))] (fun y => P_tilde (p.1, 0, y)) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds _ (sub_pos.mpr hdy)) fun y hy => by
          have hy' : dist y y₀ < δ_P := by
            have := dist_triangle y (embed₀ p.1 0 (q_surf p.1 p.2)) y₀
            have hy_lt := Metric.mem_ball.mp hy
            linarith only [this, hy_lt]
          exact (hPtilde_eq p.1 0 y hdμ ⟨le_rfl, hδP_pos⟩ hy').symm
      have hid : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) (embed₀ p.1 0 (q_surf p.1 p.2)) :=
        hasFDerivAt_id _
      have harg := (hasFDerivAt_const p.1 _).prodMk ((hasFDerivAt_const (0 : ℝ) _).prodMk hid)
      have hdiff_Pt := ((hPt_at.differentiableAt (by exact_mod_cast (by omega : r + 2 ≠ 0))).hasFDerivAt.comp
        (embed₀ p.1 0 (q_surf p.1 p.2)) harg).differentiableAt
      exact hev_P.differentiableAt_iff.mpr hdiff_Pt
    have hd_emb_q : DifferentiableAt ℝ (embed₀ p.1 0) (q_surf p.1 p.2) := by
      have hid : HasFDerivAt (fun q : Three => q) (ContinuousLinearMap.id ℝ Three) (q_surf p.1 p.2) :=
        hasFDerivAt_id _
      have harg := (hasFDerivAt_const p.1 _).prodMk ((hasFDerivAt_const (0 : ℝ) _).prodMk hid)
      have hfd : HasFDerivAt (fun w : Λ × ℝ × Three => embed₀ w.1 w.2.1 w.2.2) _ (p.1, (0 : ℝ), q_surf p.1 p.2) :=
        (hembed_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (p.1, 0, q_surf p.1 p.2)).hasFDerivAt
      exact (hfd.comp (q_surf p.1 p.2) harg).differentiableAt
    have hd_step_q : DifferentiableAt ℝ (step₀ p.1 0) (q_surf p.1 p.2) := by
      have hid : HasFDerivAt (fun q : Three => q) (ContinuousLinearMap.id ℝ Three) (q_surf p.1 p.2) :=
        hasFDerivAt_id _
      have harg := (hasFDerivAt_const p.1 _).prodMk ((hasFDerivAt_const (0 : ℝ) _).prodMk hid)
      have hfd : HasFDerivAt (fun w : Λ × ℝ × Three => step₀ w.1 w.2.1 w.2.2) _ (p.1, (0 : ℝ), q_surf p.1 p.2) :=
        (hstep_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (p.1, 0, q_surf p.1 p.2)).hasFDerivAt
      exact (hfd.comp (q_surf p.1 p.2) harg).differentiableAt
    have hfd_L := (hP_diff.hasFDerivAt.comp (q_surf p.1 p.2) hd_emb_q.hasFDerivAt).fderiv
    have hfd_R : fderiv ℝ (fun q => embed₀ p.1 0 (step₀ p.1 0 q)) (q_surf p.1 p.2) =
        (fderiv ℝ (embed₀ p.1 0) (step₀ p.1 0 (q_surf p.1 p.2))).comp
          (fderiv ℝ (step₀ p.1 0) (q_surf p.1 p.2)) := by
      have h1 : HasFDerivAt (embed₀ p.1 0) (fderiv ℝ (embed₀ p.1 0) (step₀ p.1 0 (q_surf p.1 p.2)))
          (step₀ p.1 0 (q_surf p.1 p.2)) := by
        rw [hstep_s]; exact hd_emb_q.hasFDerivAt
      exact (HasFDerivAt.comp (𝕜 := ℝ) (q_surf p.1 p.2) h1 hd_step_q.hasFDerivAt).fderiv
    have heq_fd : fderiv ℝ (fun q => (d.tube p.1 0).P (embed₀ p.1 0 q)) (q_surf p.1 p.2) =
        fderiv ℝ (fun q => embed₀ p.1 0 (step₀ p.1 0 q)) (q_surf p.1 p.2) :=
      Filter.EventuallyEq.fderiv_eq hev_eq
    have hcomb : fderiv ℝ (d.tube p.1 0).P (embed₀ p.1 0 (q_surf p.1 p.2)) ∘SL
          fderiv ℝ (embed₀ p.1 0) (q_surf p.1 p.2) =
        fderiv ℝ (embed₀ p.1 0) (step₀ p.1 0 (q_surf p.1 p.2)) ∘SL
          fderiv ℝ (step₀ p.1 0) (q_surf p.1 p.2) :=
      hfd_L.symm.trans (heq_fd.trans hfd_R)
    rw [hemb_s, hstep_s] at hcomb
    exact hcomb
  · have hP_cd_0 : ContDiffAt ℝ 2 (fun p : Λ × E => (d.tube p.1 0).P p.2) (μ₀, y₀) := by
      have h1 : ContDiffAt ℝ (r + 2 : ℕ) (fun p : Λ × E => P_tilde (p.1, 0, p.2)) (μ₀, y₀) :=
        (hPtilde_at μ₀ y₀ (by rw [dist_self]; exact hδP_pos) (by rw [dist_self]; exact hδP_pos)).comp
          (μ₀, y₀) (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
      have h2 := h1.of_le (by exact_mod_cast (by omega : 2 ≤ r + 2) :
        ((2 : ℕ) : WithTop ℕ∞) ≤ ((r + 2 : ℕ) : WithTop ℕ∞))
      have hmem_P : Metric.ball μ₀ δ_P ×ˢ Metric.ball y₀ δ_P ∈ 𝓝 (μ₀, y₀) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (Metric.ball_mem_nhds μ₀ hδP_pos) (Metric.ball_mem_nhds y₀ hδP_pos)
      exact h2.congr_of_eventuallyEq (Filter.eventually_of_mem hmem_P
        fun p hp => (hPtilde_eq p.1 0 p.2 hp.1 ⟨le_rfl, hδP_pos⟩ hp.2).symm)
    have hfd_cont : ContinuousAt (fderiv ℝ (fun p : Λ × E => (d.tube p.1 0).P p.2)) (μ₀, y₀) :=
      (hP_cd_0.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).continuousAt
    have harg : ContinuousAt (fun p : Λ × Plane => (p.1, d.surface p.1 p.2)) (μ₀, 0) :=
      continuousAt_fst.prodMk hsurf_cont
    have hcomp := (((ContinuousLinearMap.compL ℝ E (Λ × E) E).flip (ContinuousLinearMap.inr ℝ Λ E)).continuous.continuousAt.comp
      (hfd_cont.comp_of_eq harg (Prod.ext rfl hy₀)))
    have hev_lin : (fun p : Λ × Plane => lin d p.1 p.2) =ᶠ[𝓝 (μ₀, 0)]
        (fun p : Λ × Plane => (fderiv ℝ (fun w : Λ × E => (d.tube w.1 0).P w.2) (p.1, d.surface p.1 p.2)).comp
          (ContinuousLinearMap.inr ℝ Λ E)) := by
      filter_upwards [harg.eventually (by
        have h := hP_cd_0.eventually (by norm_num)
        rwa [← hy₀] at h)] with p hp
      have hd := (hp.differentiableAt (by norm_num)).hasFDerivAt
      have hid : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) (d.surface p.1 p.2) :=
        hasFDerivAt_id _
      exact (hd.comp (d.surface p.1 p.2) ((hasFDerivAt_const p.1 _).prodMk hid)).fderiv
    exact hcomp.congr_of_eventuallyEq hev_lin

/-! ### Main Theorem: Local parametric `C^r` centre manifold -/

private lemma exists_centre_manifold_finish {Λ E E_sA E_uA : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E_sA] [NormedSpace ℝ E_sA] [FiniteDimensional ℝ E_sA]
    [NormedAddCommGroup E_uA] [NormedSpace ℝ E_uA] [FiniteDimensional ℝ E_uA]
    (d : Data Λ E) (μ₀ : Λ) {r : ℕ} (hr : 2 ≤ r) {y₀ : E} (hy₀ : d.surface μ₀ 0 = y₀)
    (hlayer : ∀ᶠ p in 𝓝 (μ₀, (0 : Plane)),
      ContDiffAt ℝ ∞ (Function.uncurry d.surface) p ∧
      ContDiffAt ℝ ∞ (Function.uncurry d.ν) p ∧
      ContDiffAt ℝ ∞ (Function.uncurry d.proj) p ∧
      ContDiffAt ℝ ∞ (Function.uncurry d.drift) p ∧
      (d.tube p.1 0).P (d.surface p.1 p.2) = d.surface p.1 p.2 ∧ spectral d p.1 p.2)
    (hP_data : ∀ᶠ w in 𝓝[{p : Λ × ℝ × E | 0 ≤ p.2.1}] (μ₀, 0, y₀),
      w.2.2 ∈ (d.tube w.1 w.2.1).region ∧
      ContDiffWithinAt ℝ ∞ (fun p : Λ × ℝ × E => (d.tube p.1 p.2.1).P p.2.2) {p | 0 ≤ p.2.1} w ∧
      ∃ t γ, flight (d.tube w.1 w.2.1) w.2.2 t γ)
    {δ_P : ℝ} (hδP_pos : 0 < δ_P)
    (P_ext_swap : (Λ × E) × ℝ → E) (P_tilde : Λ × ℝ × E → E)
    (hPext_cd : ContDiffOn ℝ (r + 2 : ℕ) P_ext_swap (Metric.ball (μ₀, y₀) δ_P ×ˢ Ioo (-δ_P) δ_P))
    (hPtilde_def : ∀ p, P_tilde p = P_ext_swap ((p.1, p.2.2), p.2.1))
    (hPtilde_eq : ∀ μ ε y, μ ∈ Metric.ball μ₀ δ_P → ε ∈ Ico 0 δ_P → y ∈ Metric.ball y₀ δ_P →
      P_tilde (μ, ε, y) = (d.tube μ ε).P y)
    (C_3 sc : Three ≃L[ℝ] Three) (D_sA : E_sA →L[ℝ] E_sA) (D_uA : E_uA ≃L[ℝ] E_uA)
    {μ_c lam : ℝ} (hμ_c : 1 ≤ μ_c) (hlam_pos : 0 < lam) (hgap_1 : lam * μ_c < 1)
    (hC3_norm : ‖C_3.toContinuousLinearMap‖ ≤ μ_c)
    (hC3_inv_norm : ‖C_3.symm.toContinuousLinearMap‖ ≤ μ_c)
    (hDsA_norm : ‖D_sA‖ ≤ lam)
    (hDuA_inv_norm : ‖D_uA.symm.toContinuousLinearMap‖ ≤ lam)
    (Φ : (Three × (E_sA × E_uA)) ≃L[ℝ] E)
    (hΦ_proj₀ : ∀ (q_s : Three) (h : E_sA × E_uA), (Φ.symm (d.proj μ₀ 0 (Φ (q_s, h)))).1 = q_s)
    (hΦ_L₀_full : ∀ (q_s : Three) (h : E_sA × E_uA),
      Φ.symm (lin d μ₀ 0 (Φ (q_s, h))) = (C_3 q_s, (D_sA h.1, D_uA h.2)))
    (hΦ_D : ∀ p : Plane, Φ.symm (fderiv ℝ (d.surface μ₀) 0 p) = (sc (p.1, p.2, 0), 0))
    (F_raw : (Λ × ℝ × Three) × (E_sA × E_uA) → Three × (E_sA × E_uA))
    (hF_def : ∀ p, F_raw p = Φ.symm (P_tilde (μ₀ + p.1.1, p.1.2.1, y₀ + Φ (p.1.2.2, p.2)) - y₀))
    (hF_0 : F_raw 0 = 0)
    {σ ρ_agree : ℝ} (hσ_pos : 0 < σ) (hρ_agree_pos : 0 < ρ_agree)
    (g_tot : (Λ × ℝ × Three) × (E_sA × E_uA) → Three × (E_sA × E_uA))
    (u : Λ × ℝ × Three → E_sA × E_uA)
    (hg_tot_cdb : ContDiffBounded (r + 1) g_tot)
    (hu_cdb : ContDiffBounded r u)
    (hu_0 : u 0 = 0)
    (hfg_vanish : ∀ (vq : Three) (vh : E_sA × E_uA), fderiv ℝ g_tot 0 ((0, 0, vq), vh) = 0)
    (h_agree : ∀ (dμ : Λ) (ε : ℝ) (q : Three) (h : E_sA × E_uA),
      ‖((dμ, ε, q), h)‖ < ρ_agree →
      (C_3 q, (D_sA h.1, D_uA h.2)) + g_tot ((dμ, ε, q), h) = F_raw ((σ • dμ, σ * ε, q), h))
    (hu_invs : ∀ x : Λ × ℝ × Three,
      (u (x.1, x.2.1, C_3 x.2.2 + (g_tot (x, u x)).1)).1 = D_sA (u x).1 + (g_tot (x, u x)).2.1)
    (hu_invu : ∀ x : Λ × ℝ × Three,
      (u (x.1, x.2.1, C_3 x.2.2 + (g_tot (x, u x)).1)).2 = D_uA (u x).2 + (g_tot (x, u x)).2.2)
    (huniq_fix : ∀ (dμ : Λ) (ε : ℝ) (q : Three) (h : E_sA × E_uA),
      ‖h‖ ≤ 1 →
      (C_3 q, (D_sA h.1, D_uA h.2)) + g_tot ((dμ, ε, q), h) = (q, h) → h = u (dμ, ε, q)) :
    ∃ (r_μ ε_ext r_box r_col r_w : ℝ)
      (embed₀ : Λ → ℝ → Three → E)
      (step₀ : Λ → ℝ → Three → Three)
      (q_surf : Λ → Plane → Three),
      0 < r_μ ∧ 0 < ε_ext ∧ 0 < r_box ∧ r_box < r_col ∧ 0 < r_w ∧
      ContDiff ℝ r (fun p : Λ × ℝ × Three => embed₀ p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ r (fun p : Λ × ℝ × Three => step₀ p.1 p.2.1 p.2.2) ∧
      embed₀ μ₀ 0 0 = y₀ ∧
      step₀ μ₀ 0 0 = 0 ∧
      q_surf μ₀ 0 = 0 ∧
      fderiv ℝ (q_surf μ₀) 0 =
        LinearMap.toContinuousLinearMap
          { toFun := fun p : Plane => (p.1, p.2, (0 : ℝ))
            map_add' := fun _ _ => by ext <;> simp
            map_smul' := fun _ _ => by ext <;> simp } ∧
      (∀ μ ∈ Metric.ball μ₀ r_μ, ∀ ε ∈ Ioo (-ε_ext) ε_ext,
        Topology.IsEmbedding (embed₀ μ ε) ∧
        ∀ q : Three, Function.Injective (fderiv ℝ (embed₀ μ ε) q)) ∧
      (∀ μ ∈ Metric.ball μ₀ r_μ, ∀ ε ∈ Ico 0 ε_ext,
        (∀ q ∈ Metric.ball (0 : Three) r_col, embed₀ μ ε q ∈ (d.tube μ ε).region) ∧
        (∀ q ∈ Metric.ball (0 : Three) r_box,
          step₀ μ ε q ∈ Metric.ball (0 : Three) r_col ∧
          (d.tube μ ε).P (embed₀ μ ε q) = embed₀ μ ε (step₀ μ ε q) ∧
          ∃ t γ, flight (d.tube μ ε) (embed₀ μ ε q) t γ)) ∧
      (∀ μ ∈ Metric.ball μ₀ r_μ, ∀ w ∈ Metric.ball (0 : Plane) r_w,
        q_surf μ w ∈ Metric.ball (0 : Three) r_box ∧
        ContDiffAt ℝ ∞ (Function.uncurry q_surf) (μ, w) ∧
        embed₀ μ 0 (q_surf μ w) = d.surface μ w ∧
        step₀ μ 0 (q_surf μ w) = q_surf μ w ∧
        spectral d μ w ∧
        Set.range (fderiv ℝ (embed₀ μ 0) (q_surf μ w)) = Set.range (d.proj μ w)) := by
  -- Define unscaled `embed₀`, `step₀`, `q_surf` using `Φ` directly
  let paramMap : Λ × ℝ × Three → Λ × ℝ × Three := fun p => (σ⁻¹ • (p.1 - μ₀), σ⁻¹ * p.2.1, sc p.2.2)
  let embed₀ : Λ → ℝ → Three → E := fun μ ε q => y₀ + Φ (sc q, u (paramMap (μ, ε, q)))
  let step₀ : Λ → ℝ → Three → Three := fun μ ε q =>
    sc.symm (C_3 (sc q) + (g_tot (paramMap (μ, ε, q), u (paramMap (μ, ε, q)))).1)
  let q_surf : Λ → Plane → Three := fun μ w => sc.symm (Φ.symm (d.surface μ w - y₀)).1
  let h_surf : Λ × Plane → E_sA × E_uA := fun p => (Φ.symm (d.surface p.1 p.2 - y₀)).2
  let proj_c : E →L[ℝ] Three := sc.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ Three (E_sA × E_uA)).comp Φ.symm.toContinuousLinearMap)
  -- Smoothness
  have hparam_cd : ContDiff ℝ r paramMap :=
    ((contDiff_const.smul (contDiff_fst.sub contDiff_const)).prodMk
      ((contDiff_const.mul contDiff_snd.fst).prodMk (sc.contDiff.comp contDiff_snd.snd))).of_le
      (by simp : ((r : ℕ) : WithTop ℕ∞) ≤ ∞)
  have hembed_cd : ContDiff ℝ r (fun p : Λ × ℝ × Three => embed₀ p.1 p.2.1 p.2.2) :=
    contDiff_const.add ((Φ.contDiff.of_le (by simp : ((r : ℕ) : WithTop ℕ∞) ≤ ∞)).comp
      (((sc.contDiff.of_le (by simp : ((r : ℕ) : WithTop ℕ∞) ≤ ∞)).comp contDiff_snd.snd).prodMk
        (hu_cdb.contDiff.comp hparam_cd)))
  have hstep_cd : ContDiff ℝ r (fun p : Λ × ℝ × Three => step₀ p.1 p.2.1 p.2.2) :=
    (sc.symm.contDiff.of_le (by simp : ((r : ℕ) : WithTop ℕ∞) ≤ ∞)).comp
      (((C_3.contDiff.of_le (by simp : ((r : ℕ) : WithTop ℕ∞) ≤ ∞)).comp
          ((sc.contDiff.of_le (by simp : ((r : ℕ) : WithTop ℕ∞) ≤ ∞)).comp contDiff_snd.snd)).add
        ((contDiff_fst.comp (hg_tot_cdb.contDiff.of_le (by exact_mod_cast Nat.le_succ r))).comp
          (hparam_cd.prodMk (hu_cdb.contDiff.comp hparam_cd))))
  -- Values at base point
  have hpm_0 : paramMap (μ₀, 0, 0) = 0 :=
    Prod.ext (by change σ⁻¹ • (μ₀ - μ₀) = 0; rw [sub_self, smul_zero])
      (Prod.ext (by change σ⁻¹ * 0 = 0; rw [mul_zero]) (map_zero sc))
  have hembed_0 : embed₀ μ₀ 0 0 = y₀ := by
    change y₀ + Φ (sc 0, u (paramMap (μ₀, 0, 0))) = y₀
    rw [hpm_0, hu_0, map_zero, show Φ ((0 : Three), (0 : E_sA × E_uA)) = 0 from map_zero Φ, add_zero]
  have hgtot_0 : g_tot 0 = 0 := by
    have h := h_agree 0 0 0 0 (by
      rw [show ((0 : Λ), (0 : ℝ), (0 : Three)) = (0 : Λ × ℝ × Three) from rfl,
          show ((0 : Λ × ℝ × Three), (0 : E_sA × E_uA)) = 0 from rfl, norm_zero]
      exact hρ_agree_pos)
    have h0L : (C_3 0, (D_sA 0, D_uA 0)) = 0 := by rw [map_zero, map_zero, map_zero]; rfl
    have h0R : ((σ • (0 : Λ), σ * (0 : ℝ), (0 : Three)), (0 : E_sA × E_uA)) = 0 := by
      rw [smul_zero, mul_zero]; rfl
    rw [show (0 : E_sA × E_uA).1 = 0 from rfl, show (0 : E_sA × E_uA).2 = 0 from rfl,
      h0L, h0R, hF_0] at h
    exact (zero_add (g_tot ((0, 0, 0), 0))).symm.trans h
  have hstep_0 : step₀ μ₀ 0 0 = 0 := by
    change sc.symm (C_3 (sc 0) + (g_tot (paramMap (μ₀, 0, 0), u (paramMap (μ₀, 0, 0)))).1) = 0
    rw [hpm_0, hu_0, show ((0 : Λ × ℝ × Three), (0 : E_sA × E_uA)) = 0 from rfl, hgtot_0,
      map_zero, map_zero, show (0 : Three × (E_sA × E_uA)).1 = 0 from rfl, add_zero, map_zero]
  have hqsurf_0 : q_surf μ₀ 0 = 0 := by simp [q_surf, hy₀]
  -- Differential of `q_surf μ₀` at `0`
  have hqsurf_d0 : fderiv ℝ (q_surf μ₀) 0 =
      LinearMap.toContinuousLinearMap
        { toFun := fun p : Plane => (p.1, p.2, (0 : ℝ))
          map_add' := fun _ _ => by ext <;> simp
          map_smul' := fun _ _ => by ext <;> simp } := by
    have hid : HasFDerivAt (fun p : Plane => p) (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
      hasFDerivAt_id (0 : Plane)
    have hsurf_d : DifferentiableAt ℝ (d.surface μ₀) 0 :=
      ((hlayer.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp 0
        ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid)).differentiableAt
    have hfd := (proj_c.hasFDerivAt.comp 0
      (hsurf_d.hasFDerivAt.sub (hasFDerivAt_const y₀ (0 : Plane)))).fderiv
    rw [show fderiv ℝ (q_surf μ₀) 0 = _ from hfd]
    apply ContinuousLinearMap.ext; intro p
    change sc.symm (Φ.symm (fderiv ℝ (d.surface μ₀) 0 p - 0)).1 = (p.1, p.2, 0)
    rw [sub_zero, hΦ_D p, sc.symm_apply_apply]
  -- Global embedding & immersion
  have hleft_inv : ∀ μ ε, Function.LeftInverse (fun y => proj_c (y - y₀)) (embed₀ μ ε) := fun μ ε q => by
    change sc.symm (Φ.symm (y₀ + Φ (sc q, u (paramMap (μ, ε, q))) - y₀)).1 = q
    rw [add_sub_cancel_left, Φ.symm_apply_apply, sc.symm_apply_apply]
  have h_emb_imm : ∀ (μ : Λ) (ε : ℝ),
      Topology.IsEmbedding (embed₀ μ ε) ∧ ∀ q : Three, Function.Injective (fderiv ℝ (embed₀ μ ε) q) := by
    intro μ ε
    have hcont_e : Continuous (embed₀ μ ε) :=
      hembed_cd.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hcont_g : Continuous (fun y => proj_c (y - y₀)) :=
      proj_c.continuous.comp (continuous_id.sub continuous_const)
    refine ⟨isEmbedding_of_continuous_leftInverse hcont_e hcont_g (hleft_inv μ ε), fun q => ?_⟩
    have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) q := hasFDerivAt_id q
    have harg_d := (hasFDerivAt_const μ q).prodMk ((hasFDerivAt_const ε q).prodMk hid)
    have hfd_em : HasFDerivAt (fun p : Λ × ℝ × Three => embed₀ p.1 p.2.1 p.2.2)
        (fderiv ℝ (fun p : Λ × ℝ × Three => embed₀ p.1 p.2.1 p.2.2) (μ, ε, q)) (μ, ε, q) :=
      (hembed_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (μ, ε, q)).hasFDerivAt
    have hd_e : DifferentiableAt ℝ (embed₀ μ ε) q :=
      (HasFDerivAt.comp (g := fun p : Λ × ℝ × Three => embed₀ p.1 p.2.1 p.2.2) q hfd_em harg_d).differentiableAt
    have hcomp_id : proj_c.comp (fderiv ℝ (embed₀ μ ε) q) = ContinuousLinearMap.id ℝ Three := by
      have hfd := (proj_c.hasFDerivAt.comp q hd_e.hasFDerivAt).fderiv
      have heq : (proj_c ∘ embed₀ μ ε) = fun x => x + proj_c y₀ := funext fun z => by
        have h := hleft_inv μ ε z
        change proj_c (embed₀ μ ε z - y₀) = z at h
        rw [map_sub] at h
        exact eq_add_of_sub_eq h
      have h1 : fderiv ℝ (proj_c ∘ embed₀ μ ε) q = ContinuousLinearMap.id ℝ Three := by
        rw [heq]
        exact ((hasFDerivAt_id q).add (hasFDerivAt_const (proj_c y₀) q)).congr_fderiv (add_zero _) |>.fderiv
      exact hfd.symm.trans h1
    intro v₁ v₂ hv
    have := congrArg proj_c hv
    change (proj_c.comp (fderiv ℝ (embed₀ μ ε) q)) v₁ = (proj_c.comp (fderiv ℝ (embed₀ μ ε) q)) v₂ at this
    rwa [hcomp_id] at this
  -- Exact local `step₀` derivative at `(μ₀, 0, 0)`
  have hS_0 : sc.toContinuousLinearMap.comp
      ((fderiv ℝ (step₀ μ₀ 0) (q_surf μ₀ 0)).comp sc.symm.toContinuousLinearMap) = C_3.toContinuousLinearMap := by
    rw [hqsurf_0]
    let f_s : Three → Three := fun q_s => C_3 q_s + (g_tot ((0, 0, q_s), u (0, 0, q_s))).1
    have hfs_eq : (fun q_s => sc (step₀ μ₀ 0 (sc.symm q_s))) = f_s := funext fun q_s => by
      simp [step₀, f_s, paramMap]
    let i_c : Three →L[ℝ] (Λ × ℝ × Three) :=
      (0 : Three →L[ℝ] Λ).prod ((0 : Three →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Three))
    have hi_0 : i_c 0 = 0 := map_zero i_c
    have hu_d0 : HasFDerivAt (fun q_s : Three => u (i_c q_s)) ((fderiv ℝ u 0).comp i_c) 0 :=
      (show HasFDerivAt u (fderiv ℝ u 0) (i_c 0) by
        rw [hi_0]; exact ((hu_cdb.of_le (by omega : 1 ≤ r)).differentiable 0).hasFDerivAt).comp 0 i_c.hasFDerivAt
    have hg_d0 : HasFDerivAt (fun q_s : Three => g_tot (i_c q_s, u (i_c q_s)))
        ((fderiv ℝ g_tot 0).comp (i_c.prod ((fderiv ℝ u 0).comp i_c))) 0 :=
      (show HasFDerivAt g_tot (fderiv ℝ g_tot 0) (i_c 0, u (i_c 0)) by
        rw [hi_0, hu_0]
        exact ((hg_tot_cdb.of_le (by omega : 1 ≤ r + 1)).differentiable 0).hasFDerivAt).comp 0
        (i_c.hasFDerivAt.prodMk hu_d0)
    have hfs_fd : HasFDerivAt f_s _ 0 :=
      C_3.toContinuousLinearMap.hasFDerivAt.add
        ((ContinuousLinearMap.fst ℝ Three (E_sA × E_uA)).hasFDerivAt.comp 0 hg_d0)
    have hfs_d0 : fderiv ℝ f_s 0 = C_3.toContinuousLinearMap := by
      rw [hfs_fd.fderiv]
      apply ContinuousLinearMap.ext; intro vq
      change C_3 vq + (fderiv ℝ g_tot 0 ((0, 0, vq), _)).1 = C_3 vq
      rw [hfg_vanish vq _, Prod.fst_zero, add_zero]
    have hst_d : DifferentiableAt ℝ (step₀ μ₀ 0) 0 := by
      have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) (0 : Three) :=
        hasFDerivAt_id (0 : Three)
      have harg_d := (hasFDerivAt_const μ₀ (0 : Three)).prodMk ((hasFDerivAt_const (0 : ℝ) (0 : Three)).prodMk hid)
      have hfd_st : HasFDerivAt (fun p : Λ × ℝ × Three => step₀ p.1 p.2.1 p.2.2) _ (μ₀, (0 : ℝ), (0 : Three)) :=
        (hstep_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (μ₀, 0, 0)).hasFDerivAt
      exact (hfd_st.comp (0 : Three) harg_d).differentiableAt
    have hchain := (sc.toContinuousLinearMap.hasFDerivAt.comp 0
      ((show HasFDerivAt (step₀ μ₀ 0) (fderiv ℝ (step₀ μ₀ 0) 0) (sc.symm 0) by
          rw [map_zero]; exact hst_d.hasFDerivAt).comp 0 sc.symm.toContinuousLinearMap.hasFDerivAt)).fderiv
    change fderiv ℝ (fun q_s => sc (step₀ μ₀ 0 (sc.symm q_s))) 0 = _ at hchain
    rw [hfs_eq, hfs_d0] at hchain
    exact hchain.symm
  -- Continuity of `(μ, q) ↦ fderiv ℝ (step₀ μ 0) q`
  have hS_cont_joint : ContinuousAt (fun p : Λ × Three => fderiv ℝ (step₀ p.1 0) p.2) (μ₀, 0) := by
    let F_st : Λ × Three → Three := fun p => step₀ p.1 0 p.2
    have hFst_cd : ContDiff ℝ r F_st :=
      hstep_cd.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    have hfd_cont : Continuous (fderiv ℝ F_st) :=
      (hFst_cd.fderiv_right (m := (1 : ℕ∞ω)) (by exact_mod_cast (by omega : r ≥ 2))).continuous
    have heq_fd : ∀ p : Λ × Three, fderiv ℝ (step₀ p.1 0) p.2 =
        (fderiv ℝ F_st p).comp (ContinuousLinearMap.inr ℝ Λ Three) := fun p => by
      have hd : HasFDerivAt F_st (fderiv ℝ F_st p) (p.1, p.2) :=
        (hFst_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) p).hasFDerivAt
      have hid : HasFDerivAt (fun q : Three => q) (ContinuousLinearMap.id ℝ Three) p.2 := hasFDerivAt_id p.2
      exact (hd.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk hid)).fderiv
    have hcomp_cont : Continuous (fun p : Λ × Three => (fderiv ℝ F_st p).comp (ContinuousLinearMap.inr ℝ Λ Three)) :=
      ((ContinuousLinearMap.compL ℝ Three (Λ × Three) Three).flip (ContinuousLinearMap.inr ℝ Λ Three)).continuous.comp hfd_cont
    exact (hcomp_cont.congr fun p => (heq_fd p).symm).continuousAt
  -- Shrink radii
  have hpm_cont : Continuous (fun p : Λ × ℝ × Three => paramMap p) := hparam_cd.continuous
  have hP_pull : ∀ᶠ p : Λ × ℝ × Three in 𝓝[{p | 0 ≤ p.2.1}] (μ₀, 0, 0),
      embed₀ p.1 p.2.1 p.2.2 ∈ (d.tube p.1 p.2.1).region ∧
      ∃ t γ, flight (d.tube p.1 p.2.1) (embed₀ p.1 p.2.1 p.2.2) t γ := by
    have hc : Continuous (fun p : Λ × ℝ × Three => (p.1, p.2.1, embed₀ p.1 p.2.1 p.2.2)) :=
      continuous_fst.prodMk (continuous_snd.fst.prodMk hembed_cd.continuous)
    have ht : Tendsto (fun p : Λ × ℝ × Three => (p.1, p.2.1, embed₀ p.1 p.2.1 p.2.2))
        (𝓝[{p | 0 ≤ p.2.1}] (μ₀, 0, 0)) (𝓝[{w : Λ × ℝ × E | 0 ≤ w.2.1}] (μ₀, 0, y₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hc.tendsto (μ₀, 0, 0)).mono_left nhdsWithin_le_nhds |>.trans (by rw [hembed_0]))
        (eventually_nhdsWithin_of_forall fun _ hp => hp)
    exact (ht.eventually hP_data).mono fun _ hp => ⟨hp.1, hp.2.2⟩
  obtain ⟨r₁, hr₁_pos, hr₁_spec⟩ := Metric.mem_nhdsWithin_iff.mp hP_pull
  have h_in_agree : ∀ᶠ p : Λ × ℝ × Three in 𝓝 (μ₀, 0, 0),
      ‖(paramMap p, u (paramMap p))‖ < ρ_agree ∧
      dist p.1 μ₀ < δ_P ∧ |p.2.1| < δ_P ∧ dist (embed₀ p.1 p.2.1 p.2.2) y₀ < δ_P := by
    have hc1 : Continuous (fun p : Λ × ℝ × Three => ‖(paramMap p, u (paramMap p))‖) :=
      (hpm_cont.prodMk (hu_cdb.continuous.comp hpm_cont)).norm
    have hc2 : Continuous (fun p : Λ × ℝ × Three => dist p.1 μ₀) := continuous_fst.dist continuous_const
    have hc3 : Continuous (fun p : Λ × ℝ × Three => |p.2.1|) := continuous_snd.fst.abs
    have hc4 : Continuous (fun p : Λ × ℝ × Three => dist (embed₀ p.1 p.2.1 p.2.2) y₀) :=
      hembed_cd.continuous.dist continuous_const
    exact ((hc1.tendsto (μ₀, 0, 0)).eventually (by
        rw [hpm_0, hu_0]; exact gt_mem_nhds (by simpa using hρ_agree_pos))).and
      (((hc2.tendsto (μ₀, 0, 0)).eventually (gt_mem_nhds (by simpa using hδP_pos))).and
      (((hc3.tendsto (μ₀, 0, 0)).eventually (gt_mem_nhds (by simpa using hδP_pos))).and
      ((hc4.tendsto (μ₀, 0, 0)).eventually (by
        rw [hembed_0]; exact gt_mem_nhds (by simpa using hδP_pos)))))
  obtain ⟨r₂, hr₂_pos, hr₂_spec⟩ := Metric.eventually_nhds_iff.mp h_in_agree
  set r_col : ℝ := min r₁ r₂ / 2
  have hr_col_pos : 0 < r_col := half_pos (lt_min hr₁_pos hr₂_pos)
  have hstep_in_col : ∀ᶠ p : Λ × ℝ × Three in 𝓝 (μ₀, 0, 0), ‖step₀ p.1 p.2.1 p.2.2‖ < r_col :=
    (hstep_cd.continuous.norm.tendsto (μ₀, 0, 0)).eventually
      (by rw [hstep_0]; exact gt_mem_nhds (by simpa using hr_col_pos))
  obtain ⟨r₃, hr₃_pos, hr₃_spec⟩ := Metric.eventually_nhds_iff.mp hstep_in_col
  set r_box : ℝ := min (r_col / 2) (r₃ / 2)
  have hr_box_pos : 0 < r_box := lt_min (half_pos hr_col_pos) (half_pos hr₃_pos)
  have hr_box_lt_col : r_box < r_col := (min_le_left _ _).trans_lt (half_lt_self hr_col_pos)
  -- Surface & intertwining helper
  have hqsurf_cd_ev : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
      ContDiffAt ℝ ∞ (Function.uncurry q_surf) p ∧
      (d.tube p.1 0).P (d.surface p.1 p.2) = d.surface p.1 p.2 ∧
      spectral d p.1 p.2 := by
    filter_upwards [hlayer] with p hp
    exact ⟨proj_c.contDiff.contDiffAt.comp p (hp.1.sub contDiffAt_const), hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  have hqsurf_cont : ContinuousAt (Function.uncurry q_surf) (μ₀, 0) :=
    hqsurf_cd_ev.self_of_nhds.1.continuousAt
  have hqsurf_small : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
      ‖q_surf p.1 p.2‖ < r_box ∧
      ‖((σ⁻¹ • (p.1 - μ₀), (0 : ℝ), sc (q_surf p.1 p.2)), h_surf p)‖ < ρ_agree ∧
      ‖h_surf p‖ ≤ 1 ∧
      dist p.1 μ₀ < δ_P ∧ dist (d.surface p.1 p.2) y₀ < δ_P := by
    have hsurf_cont : ContinuousAt (Function.uncurry d.surface) (μ₀, 0) :=
      hlayer.self_of_nhds.1.continuousAt
    have h1 := hqsurf_cont.norm.eventually (gt_mem_nhds (by simpa [hqsurf_0] using hr_box_pos))
    have hcomp_h : ContinuousAt h_surf (μ₀, 0) :=
      continuous_snd.continuousAt.comp (Φ.symm.continuous.continuousAt.comp (hsurf_cont.sub continuousAt_const))
    have hcomp_tot : ContinuousAt (fun p : Λ × Plane =>
        ((σ⁻¹ • (p.1 - μ₀), (0 : ℝ), sc (q_surf p.1 p.2)), h_surf p)) (μ₀, 0) :=
      ((((continuousAt_fst.sub continuousAt_const).const_smul σ⁻¹).prodMk
        (continuousAt_const.prodMk (sc.continuous.continuousAt.comp hqsurf_cont))).prodMk hcomp_h)
    have h2 : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
        ‖((σ⁻¹ • (p.1 - μ₀), (0 : ℝ), sc (q_surf p.1 p.2)), h_surf p)‖ < ρ_agree :=
      hcomp_tot.norm.eventually (gt_mem_nhds (by
        have h0 : ((σ⁻¹ • (μ₀ - μ₀), (0 : ℝ), sc (q_surf μ₀ 0)), h_surf (μ₀, 0)) = 0 := by
          simp [h_surf, hqsurf_0, hy₀]
        change ‖((σ⁻¹ • (μ₀ - μ₀), (0 : ℝ), sc (q_surf μ₀ 0)), h_surf (μ₀, 0))‖ < ρ_agree
        rw [h0, norm_zero]; exact hρ_agree_pos))
    have h3 : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0), ‖h_surf p‖ ≤ 1 :=
      (hcomp_h.norm.eventually (gt_mem_nhds (by
        have h0 : h_surf (μ₀, 0) = 0 := by simp [h_surf, hy₀]
        change ‖h_surf (μ₀, 0)‖ < 1
        rw [h0, norm_zero]; exact zero_lt_one))).mono fun _ h => h.le
    have h4 : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0), dist p.1 μ₀ < δ_P :=
      (continuousAt_fst.dist continuousAt_const).eventually
        (gt_mem_nhds (by change dist μ₀ μ₀ < δ_P; rw [dist_self]; exact hδP_pos))
    have h5 : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0), dist (d.surface p.1 p.2) y₀ < δ_P :=
      (hsurf_cont.dist continuousAt_const).eventually
        (gt_mem_nhds (by change dist (d.surface μ₀ 0) y₀ < δ_P; rw [hy₀, dist_self]; exact hδP_pos))
    exact h1.and (h2.and (h3.and (h4.and h5)))
  have hsurf_inter : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
      embed₀ p.1 0 (q_surf p.1 p.2) = d.surface p.1 p.2 ∧
      step₀ p.1 0 (q_surf p.1 p.2) = q_surf p.1 p.2 := by
    filter_upwards [hqsurf_cd_ev, hqsurf_small] with p ⟨_, hfixP, _⟩ ⟨_, hlt_a, hh_le1, hdμ, hdy⟩
    let q := q_surf p.1 p.2
    let h := h_surf p
    have hΦ_eq : y₀ + Φ (sc q, h) = d.surface p.1 p.2 := by
      have hsc : sc q = (Φ.symm (d.surface p.1 p.2 - y₀)).1 := sc.apply_symm_apply _
      rw [hsc]
      change y₀ + Φ (Φ.symm (d.surface p.1 p.2 - y₀)) = d.surface p.1 p.2
      rw [Φ.apply_symm_apply, add_sub_cancel]
    have hF_fix : F_raw ((σ • (σ⁻¹ • (p.1 - μ₀)), σ * 0, sc q), h) = (sc q, h) := by
      rw [hF_def, smul_smul, mul_inv_cancel₀ hσ_pos.ne', one_smul, add_sub_cancel, mul_zero, hΦ_eq,
        hPtilde_eq p.1 0 (d.surface p.1 p.2) hdμ ⟨le_rfl, hδP_pos⟩ hdy, hfixP]
      have : d.surface p.1 p.2 - y₀ = Φ (sc q, h) := by rw [← hΦ_eq, add_sub_cancel_left]
      rw [this, Φ.symm_apply_apply]
    have hgt_fix : (C_3 (sc q), (D_sA h.1, D_uA h.2)) + g_tot ((σ⁻¹ • (p.1 - μ₀), 0, sc q), h) = (sc q, h) := by
      rw [h_agree (σ⁻¹ • (p.1 - μ₀)) 0 (sc q) h hlt_a, hF_fix]
    have hh_eq_u : h = u (paramMap (p.1, 0, q)) := by
      have hu_eq := huniq_fix (σ⁻¹ • (p.1 - μ₀)) 0 (sc q) h hh_le1 hgt_fix
      simpa [paramMap] using hu_eq
    refine ⟨?_, ?_⟩
    · change y₀ + Φ (sc q, u (paramMap (p.1, 0, q))) = d.surface p.1 p.2
      rw [← hh_eq_u, hΦ_eq]
    · change sc.symm (C_3 (sc q) + (g_tot (paramMap (p.1, 0, q), u (paramMap (p.1, 0, q)))).1) = q
      rw [← hh_eq_u]
      have h1 : C_3 (sc q) + (g_tot ((σ⁻¹ • (p.1 - μ₀), 0, sc q), h)).1 = sc q := congrArg Prod.fst hgt_fix
      simp [paramMap, h1]
  have hr₂_step_eq : ∀ μ ε q, ‖(paramMap (μ, ε, q), u (paramMap (μ, ε, q)))‖ < ρ_agree →
      dist μ μ₀ < δ_P → ε ∈ Ico 0 δ_P → dist (embed₀ μ ε q) y₀ < δ_P →
      (d.tube μ ε).P (embed₀ μ ε q) = embed₀ μ ε (step₀ μ ε q) := by
    intro μ ε q hlt_a hdμ hε_ico hdy
    set x_c : Λ × ℝ × Three := paramMap (μ, ε, q)
    have hpm0 : (σ⁻¹ • (μ - μ₀), σ⁻¹ * ε, sc q) = x_c := rfl
    have h1 := h_agree (σ⁻¹ • (μ - μ₀)) (σ⁻¹ * ε) (sc q) (u x_c) hlt_a
    have harg_F : ((σ • (σ⁻¹ • (μ - μ₀)), σ * (σ⁻¹ * ε), sc q), u x_c) = ((μ - μ₀, ε, sc q), u x_c) := by
      rw [smul_smul, mul_inv_cancel₀ hσ_pos.ne', one_smul, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
    have hF_eq : F_raw ((μ - μ₀, ε, sc q), u x_c) = Φ.symm ((d.tube μ ε).P (embed₀ μ ε q) - y₀) := by
      rw [hF_def, add_sub_cancel, show y₀ + Φ (sc q, u x_c) = embed₀ μ ε q from rfl,
        hPtilde_eq μ ε (embed₀ μ ε q) hdμ hε_ico hdy]
    rw [harg_F, hF_eq] at h1
    have hpm_step : (x_c.1, x_c.2.1, C_3 x_c.2.2 + (g_tot (x_c, u x_c)).1) = paramMap (μ, ε, step₀ μ ε q) :=
      Prod.ext rfl (Prod.ext rfl (sc.apply_symm_apply _).symm)
    have hpair : (C_3 (sc q), (D_sA (u x_c).1, D_uA (u x_c).2)) + g_tot (x_c, u x_c) =
        (sc (step₀ μ ε q), u (paramMap (μ, ε, step₀ μ ε q))) := by
      refine Prod.ext (sc.apply_symm_apply _).symm (Prod.ext ?_ ?_)
      · exact (hu_invs x_c).symm.trans (congrArg (fun z => (u z).1) hpm_step)
      · exact (hu_invu x_c).symm.trans (congrArg (fun z => (u z).2) hpm_step)
    have h3 := congrArg (fun x => y₀ + Φ x) (h1.symm.trans hpair)
    rwa [Φ.apply_symm_apply, add_sub_cancel] at h3
  have hcomm_and_L := local_intertwining_and_lin_cont d μ₀ hr hδP_pos hr₂_pos
    P_ext_swap P_tilde hPext_cd hPtilde_def hPtilde_eq
    embed₀ step₀ q_surf hembed_cd hstep_cd hqsurf_0 hqsurf_cont
    hlayer.self_of_nhds.1.continuousAt hy₀
    (hqsurf_cd_ev.mono fun _ h => h.2.2) hsurf_inter
    (fun μ q hin => by
      have hm := hr₂_spec hin
      exact ⟨hm.2.1, hm.2.2.2, hr₂_step_eq μ 0 q hm.1 hm.2.1 ⟨le_rfl, hδP_pos⟩ hm.2.2.2⟩)
  have hQ_cont : ContinuousAt (fun p : Λ × Plane => d.proj p.1 p.2) (μ₀, 0) :=
    hlayer.self_of_nhds.2.2.1.continuousAt
  have hS_cont : ContinuousAt (fun p : Λ × Plane => fderiv ℝ (step₀ p.1 0) (q_surf p.1 p.2)) (μ₀, 0) :=
    hS_cont_joint.comp_of_eq (continuousAt_fst.prodMk hqsurf_cont) (Prod.ext rfl hqsurf_0)
  have htan_ev : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
      Set.range (fderiv ℝ (embed₀ p.1 0) (q_surf p.1 p.2)) = Set.range (d.proj p.1 p.2) :=
    centre_tangent_eq_proj_range d μ₀ C_3 sc D_sA D_uA hμ_c hlam_pos.le hgap_1
      hC3_norm hC3_inv_norm hDsA_norm hDuA_inv_norm Φ hΦ_proj₀
      (fun h => (congrArg Prod.snd (hΦ_L₀_full 0 h)))
      embed₀ step₀ q_surf
      (Eventually.of_forall fun p => (h_emb_imm p.1 0).2 (q_surf p.1 p.2))
      hcomm_and_L.2 hQ_cont hS_cont hS_0 hcomm_and_L.1
  have hall_surf : ∀ᶠ p : Λ × Plane in 𝓝 (μ₀, 0),
      q_surf p.1 p.2 ∈ Metric.ball (0 : Three) r_box ∧
      ContDiffAt ℝ ∞ (Function.uncurry q_surf) p ∧
      embed₀ p.1 0 (q_surf p.1 p.2) = d.surface p.1 p.2 ∧
      step₀ p.1 0 (q_surf p.1 p.2) = q_surf p.1 p.2 ∧
      spectral d p.1 p.2 ∧
      Set.range (fderiv ℝ (embed₀ p.1 0) (q_surf p.1 p.2)) = Set.range (d.proj p.1 p.2) := by
    filter_upwards [hqsurf_small, hqsurf_cd_ev, hsurf_inter, htan_ev] with p hsm hcd hint htan
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hsm.1,
      hcd.1, hint.1, hint.2, hcd.2.2, htan⟩
  obtain ⟨r₄, hr₄_pos, hr₄_spec⟩ := Metric.eventually_nhds_iff.mp hall_surf
  set r_μ : ℝ := min (min r_col r_box) r₄
  set ε_ext : ℝ := min r_col r_box
  set r_w : ℝ := r₄
  refine ⟨r_μ, ε_ext, r_box, r_col, r_w, embed₀, step₀, q_surf,
    lt_min (lt_min hr_col_pos hr_box_pos) hr₄_pos,
    lt_min hr_col_pos hr_box_pos,
    hr_box_pos, hr_box_lt_col, hr₄_pos,
    hembed_cd, hstep_cd, hembed_0, hstep_0, hqsurf_0, hqsurf_d0,
    fun μ _ ε _ => h_emb_imm μ ε, ?_, ?_⟩
  · intro μ hμ ε hε
    have hμ_col : dist μ μ₀ < r_col := (Metric.mem_ball.mp hμ).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε_col : |ε| < r_col := by rw [abs_of_nonneg hε.1]; exact hε.2.trans_le (min_le_left _ _)
    have hball_r1 : ∀ q ∈ Metric.ball (0 : Three) r_col, dist (μ, ε, q) (μ₀, 0, 0) < r₁ := fun q hq => by
      have hq' : ‖q‖ < r_col := by simpa [Metric.mem_ball, dist_zero_right] using hq
      have hcol_le : r_col < r₁ := (half_lt_self (lt_min hr₁_pos hr₂_pos)).trans_le (min_le_left _ _)
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero, dist_zero_right]
      exact (max_lt hμ_col (max_lt hε_col hq')).trans hcol_le
    have hball_r2 : ∀ q ∈ Metric.ball (0 : Three) r_col, dist (μ, ε, q) (μ₀, 0, 0) < r₂ := fun q hq => by
      have hq' : ‖q‖ < r_col := by simpa [Metric.mem_ball, dist_zero_right] using hq
      have hcol_le : r_col < r₂ := (half_lt_self (lt_min hr₁_pos hr₂_pos)).trans_le (min_le_right _ _)
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero, dist_zero_right]
      exact (max_lt hμ_col (max_lt hε_col hq')).trans hcol_le
    refine ⟨fun q hq => (hr₁_spec ⟨hball_r1 q hq, hε.1⟩).1, fun q hq => ?_⟩
    have hq_r3 : dist (μ, ε, q) (μ₀, 0, 0) < r₃ := by
      have hμ_b : dist μ μ₀ < r_box := (Metric.mem_ball.mp hμ).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hε_b : |ε| < r_box := by rw [abs_of_nonneg hε.1]; exact hε.2.trans_le (min_le_right _ _)
      have hq_b : ‖q‖ < r_box := by simpa [Metric.mem_ball, dist_zero_right] using hq
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero, dist_zero_right]
      exact (max_lt hμ_b (max_lt hε_b hq_b)).trans ((min_le_right _ _).trans_lt (half_lt_self hr₃_pos))
    have hstep_mem : step₀ μ ε q ∈ Metric.ball (0 : Three) r_col := by
      simpa [Metric.mem_ball, dist_zero_right] using hr₃_spec hq_r3
    have hq_col : q ∈ Metric.ball (0 : Three) r_col := Metric.ball_subset_ball hr_box_lt_col.le hq
    obtain ⟨hlt_a, hdμ, hε_lt, hdy⟩ := hr₂_spec (hball_r2 q hq_col)
    have hε_ico : ε ∈ Ico 0 δ_P := ⟨hε.1, by rwa [abs_of_nonneg hε.1] at hε_lt⟩
    exact ⟨hstep_mem, hr₂_step_eq μ ε q hlt_a hdμ hε_ico hdy, (hr₁_spec ⟨hball_r1 q hq_col, hε.1⟩).2⟩
  · intro μ hμ w hw
    have hlt : dist (μ, w) (μ₀, (0 : Plane)) < r₄ := by
      rw [Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hμ).trans_le (min_le_right _ _)) (Metric.mem_ball.mp hw)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := @hr₄_spec (μ, w) hlt
    exact ⟨h1, h2, h3, h4, h5, h6⟩

set_option linter.style.haveILetI false in
theorem exists_centre_manifold {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) (μ₀ : Λ) (hsf : simpleFold d μ₀) (r : ℕ) (hr : 2 ≤ r) :
    ∃ (r_μ ε_ext r_box r_col r_w : ℝ)
      (embed₀ : Λ → ℝ → Three → E)
      (step₀ : Λ → ℝ → Three → Three)
      (q_surf : Λ → Plane → Three),
      0 < r_μ ∧ 0 < ε_ext ∧ 0 < r_box ∧ r_box < r_col ∧ 0 < r_w ∧
      ContDiff ℝ r (fun p : Λ × ℝ × Three => embed₀ p.1 p.2.1 p.2.2) ∧
      ContDiff ℝ r (fun p : Λ × ℝ × Three => step₀ p.1 p.2.1 p.2.2) ∧
      embed₀ μ₀ 0 0 = d.surface μ₀ 0 ∧
      step₀ μ₀ 0 0 = 0 ∧
      q_surf μ₀ 0 = 0 ∧
      fderiv ℝ (q_surf μ₀) 0 =
        LinearMap.toContinuousLinearMap
          { toFun := fun p : Plane => (p.1, p.2, (0 : ℝ))
            map_add' := fun _ _ => by ext <;> simp
            map_smul' := fun _ _ => by ext <;> simp } ∧
      (∀ μ ∈ Metric.ball μ₀ r_μ, ∀ ε ∈ Ioo (-ε_ext) ε_ext,
        Topology.IsEmbedding (embed₀ μ ε) ∧
        ∀ q : Three, Function.Injective (fderiv ℝ (embed₀ μ ε) q)) ∧
      (∀ μ ∈ Metric.ball μ₀ r_μ, ∀ ε ∈ Ico 0 ε_ext,
        (∀ q ∈ Metric.ball (0 : Three) r_col, embed₀ μ ε q ∈ (d.tube μ ε).region) ∧
        (∀ q ∈ Metric.ball (0 : Three) r_box,
          step₀ μ ε q ∈ Metric.ball (0 : Three) r_col ∧
          (d.tube μ ε).P (embed₀ μ ε q) = embed₀ μ ε (step₀ μ ε q) ∧
          ∃ t γ, flight (d.tube μ ε) (embed₀ μ ε q) t γ)) ∧
      (∀ μ ∈ Metric.ball μ₀ r_μ, ∀ w ∈ Metric.ball (0 : Plane) r_w,
        q_surf μ w ∈ Metric.ball (0 : Three) r_box ∧
        ContDiffAt ℝ ∞ (Function.uncurry q_surf) (μ, w) ∧
        embed₀ μ 0 (q_surf μ w) = d.surface μ w ∧
        step₀ μ 0 (q_surf μ w) = q_surf μ w ∧
        spectral d μ w ∧
        Set.range (fderiv ℝ (embed₀ μ 0) (q_surf μ w)) = Set.range (d.proj μ w)) := by
  set y₀ : E := d.surface μ₀ 0
  have hflow : flowData d μ₀ := hsf.1.1
  have hlayer : ∀ᶠ p in 𝓝 (μ₀, (0 : Plane)),
      ContDiffAt ℝ ∞ (Function.uncurry d.surface) p ∧
      ContDiffAt ℝ ∞ (Function.uncurry d.ν) p ∧
      ContDiffAt ℝ ∞ (Function.uncurry d.proj) p ∧
      ContDiffAt ℝ ∞ (Function.uncurry d.drift) p ∧
      (d.tube p.1 0).P (d.surface p.1 p.2) = d.surface p.1 p.2 ∧ spectral d p.1 p.2 := hsf.1.2
  have hP_data : ∀ᶠ w in 𝓝[{p : Λ × ℝ × E | 0 ≤ p.2.1}] (μ₀, 0, y₀),
      w.2.2 ∈ (d.tube w.1 w.2.1).region ∧
      ContDiffWithinAt ℝ ∞ (fun p : Λ × ℝ × E => (d.tube p.1 p.2.1).P p.2.2) {p | 0 ≤ p.2.1} w ∧
      ∃ t γ, flight (d.tube w.1 w.2.1) w.2.2 t γ := hflow.2.2.2.1
  -- Swap equivalence `(Λ × E) × ℝ ≃L[ℝ] Λ × ℝ × E` for Seeley extension
  let swapCLE : ((Λ × E) × ℝ) ≃L[ℝ] (Λ × ℝ × E) :=
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℝ Λ E |>.comp (ContinuousLinearMap.fst ℝ (Λ × E) ℝ)).prod
        ((ContinuousLinearMap.snd ℝ (Λ × E) ℝ).prod
          (ContinuousLinearMap.snd ℝ Λ E |>.comp (ContinuousLinearMap.fst ℝ (Λ × E) ℝ))))
      (((ContinuousLinearMap.fst ℝ Λ (ℝ × E)).prod
        ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ Λ (ℝ × E)))).prod
        ((ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ Λ (ℝ × E))))
      (fun _ => rfl) (fun _ => rfl)
  let f_P : (Λ × E) × ℝ → E := fun w => (d.tube w.1.1 w.2).P w.1.2
  have hfP_nhds : ∀ᶠ p in 𝓝[{q : (Λ × E) × ℝ | 0 ≤ q.2}] ((μ₀, y₀), 0),
      ContDiffWithinAt ℝ (r + 2) f_P {q : (Λ × E) × ℝ | 0 ≤ q.2} p := by
    have htend : Tendsto swapCLE (𝓝[{q : (Λ × E) × ℝ | 0 ≤ q.2}] ((μ₀, y₀), 0))
        (𝓝[{p : Λ × ℝ × E | 0 ≤ p.2.1}] (μ₀, 0, y₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within swapCLE
        ((swapCLE.continuous.tendsto ((μ₀, y₀), 0)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hq => hq)
    have hP_cd := (htend.eventually hP_data).mono fun p hp => hp.2.1
    exact hP_cd.mono fun p hp =>
      (hp.of_le (by simp : ((r + 2 : ℕ) : WithTop ℕ∞) ≤ ∞)).comp p swapCLE.contDiff.contDiffWithinAt
        (fun _ hq => hq)
  obtain ⟨δ_P, P_ext_swap, hδP_pos, hPext_cd, hPext_eq⟩ :=
    exists_seeley_extension_at (r + 2) hfP_nhds
  let P_tilde : Λ × ℝ × E → E := fun p => P_ext_swap ((p.1, p.2.2), p.2.1)
  have hPtilde_cd : ContDiffAt ℝ (r + 2) P_tilde (μ₀, 0, y₀) := by
    have hmem : ((μ₀, y₀), (0 : ℝ)) ∈ Metric.ball (μ₀, y₀) δ_P ×ˢ Ioo (-δ_P) δ_P :=
      ⟨Metric.mem_ball_self hδP_pos, neg_lt_zero.mpr hδP_pos, hδP_pos⟩
    have hopen : IsOpen (Metric.ball (μ₀, y₀) δ_P ×ˢ Ioo (-δ_P) δ_P) :=
      Metric.isOpen_ball.prod isOpen_Ioo
    exact (hPext_cd.contDiffAt (hopen.mem_nhds hmem)).comp (μ₀, 0, y₀)
      swapCLE.symm.contDiff.contDiffAt
  have hPtilde_eq : ∀ (μ : Λ) (ε : ℝ) (y : E),
      μ ∈ Metric.ball μ₀ δ_P → ε ∈ Ico 0 δ_P → y ∈ Metric.ball y₀ δ_P →
      P_tilde (μ, ε, y) = (d.tube μ ε).P y := fun μ ε y hμ hε hy =>
    hPext_eq ((μ, y), ε) ⟨by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hμ) (Metric.mem_ball.mp hy), hε⟩
  have hPtilde_0 : P_tilde (μ₀, 0, y₀) = y₀ := by
    rw [hPtilde_eq μ₀ 0 y₀ (Metric.mem_ball_self hδP_pos) ⟨le_rfl, hδP_pos⟩ (Metric.mem_ball_self hδP_pos)]
    exact hlayer.self_of_nhds.2.2.2.2.1
  have hPtilde_dy0 : fderiv ℝ (fun y => P_tilde (μ₀, 0, y)) y₀ = lin d μ₀ 0 := by
    have hev : (fun y => P_tilde (μ₀, 0, y)) =ᶠ[𝓝 y₀] (d.tube μ₀ 0).P :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds y₀ hδP_pos) fun y hy =>
        hPtilde_eq μ₀ 0 y (Metric.mem_ball_self hδP_pos) ⟨le_rfl, hδP_pos⟩ hy
    exact hev.fderiv_eq
  -- Linear splitting and hyperbolic decomposition
  let E_h := LinearMap.ker (d.proj μ₀ 0).toLinearMap
  obtain ⟨p₀, e_E, L_h, heE_L, heE_D, heE_proj, hLh_hyp⟩ :=
    centre_hyperbolic_linear_splitting d μ₀ hsf
  obtain ⟨E_s, E_u, lam, N, hcompl, hlam_pos, hlam_lt1, hN_pos, _, _, D_s, D_u,
      hDs_val, hDu_val, hDs_pow, hDu_pow⟩ :=
    exists_hyperbolic_splitting L_h hLh_hyp
  let e_h : (E_s × E_u) ≃L[ℝ] E_h :=
    (Submodule.prodEquivOfIsCompl E_s E_u hcompl).toContinuousLinearEquiv
  let E_sA := AdaptedSpace E_s D_s lam N
  let E_uA := AdaptedSpace E_u D_u.symm.toContinuousLinearMap lam N
  letI : NormedAddCommGroup E_sA := AdaptedSpace.mkNormedAddCommGroup D_s hlam_pos hN_pos
  letI : NormedSpace ℝ E_sA := AdaptedSpace.mkNormedSpace D_s hlam_pos hN_pos
  letI : NormedAddCommGroup E_uA :=
    AdaptedSpace.mkNormedAddCommGroup D_u.symm.toContinuousLinearMap hlam_pos hN_pos
  letI : NormedSpace ℝ E_uA :=
    AdaptedSpace.mkNormedSpace D_u.symm.toContinuousLinearMap hlam_pos hN_pos
  let e_s : E_s ≃L[ℝ] E_sA := AdaptedSpace.equiv D_s hlam_pos hN_pos
  let e_u : E_u ≃L[ℝ] E_uA := AdaptedSpace.equiv D_u.symm.toContinuousLinearMap hlam_pos hN_pos
  letI : FiniteDimensional ℝ E_sA := Module.Finite.equiv e_s.toLinearEquiv
  letI : FiniteDimensional ℝ E_uA := Module.Finite.equiv e_u.toLinearEquiv
  let D_sA : E_sA →L[ℝ] E_sA := AdaptedSpace.conjCLM D_s hlam_pos hN_pos hDs_pow
  let D_uA_inv : E_uA →L[ℝ] E_uA :=
    AdaptedSpace.conjCLM D_u.symm.toContinuousLinearMap hlam_pos hN_pos hDu_pow
  let D_uA : E_uA ≃L[ℝ] E_uA := (e_u.symm.trans D_u).trans e_u
  have hDsA_norm : ‖D_sA‖ ≤ lam := AdaptedSpace.opNorm_conjCLM_le D_s hlam_pos hN_pos hDs_pow
  have hDuA_inv_eq : D_uA.symm.toContinuousLinearMap = D_uA_inv :=
    ContinuousLinearMap.ext fun _ => rfl
  have hDuA_inv_norm : ‖D_uA.symm.toContinuousLinearMap‖ ≤ lam := by
    rw [hDuA_inv_eq]
    exact AdaptedSpace.opNorm_conjCLM_le D_u.symm.toContinuousLinearMap hlam_pos hN_pos hDu_pow
  -- Choose `δ_c > 0` so `lam * (1 + δ_c) ^ (r + 1) < 1`, then rescale centre shear
  have hcont_c : ContinuousAt (fun t : ℝ => lam * (1 + t) ^ (r + 1)) 0 :=
    continuousAt_const.mul ((continuousAt_const.add continuousAt_id).pow (r + 1))
  obtain ⟨δ_c₀, hδc₀_pos, hδc₀_spec⟩ :=
    Metric.continuousAt_iff.mp hcont_c (1 - lam) (sub_pos.mpr hlam_lt1)
  set δ_c : ℝ := δ_c₀ / 2
  have hδc_pos : 0 < δ_c := half_pos hδc₀_pos
  have hgap : lam * (1 + δ_c) ^ (r + 1) < 1 := by
    have hdist : dist δ_c 0 < δ_c₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδc_pos]; exact half_lt_self hδc₀_pos
    have h := hδc₀_spec hdist
    rw [Real.dist_eq] at h
    have h0 : lam * (1 + 0) ^ (r + 1) = lam := by ring
    rw [h0] at h
    linarith only [(abs_lt.mp h).2]
  obtain ⟨C_3, sc, hC3_conj, hC3_norm, hC3_inv_norm⟩ := shear_three_rescaled_norm p₀ hδc_pos
  have hgap_1 : lam * (1 + δ_c) < 1 :=
    (mul_le_mul_of_nonneg_left (by
      have : (1 + δ_c) ^ 1 ≤ (1 + δ_c) ^ (r + 1) := pow_le_pow_right₀ (by linarith only [hδc_pos]) (by omega)
      simpa using this) hlam_pos.le).trans_lt hgap
  -- Combined adapted equivalence `Φ : Three × (E_sA × E_uA) ≃L[ℝ] E`
  let Φ : (Three × (E_sA × E_uA)) ≃L[ℝ] E :=
    (sc.symm.prodCongr ((e_s.symm.prodCongr e_u.symm).trans e_h)).trans e_E
  have hΦ_proj₀ : ∀ (q_s : Three) (h : E_sA × E_uA), (Φ.symm (d.proj μ₀ 0 (Φ (q_s, h)))).1 = q_s := by
    intro q_s h
    change sc ((e_E.symm (d.proj μ₀ 0 (e_E (sc.symm q_s, e_h (e_s.symm h.1, e_u.symm h.2))))).1) = q_s
    rw [heE_proj, sc.apply_symm_apply]
  have hΦ_L₀_full : ∀ (q_s : Three) (h : E_sA × E_uA),
      Φ.symm (lin d μ₀ 0 (Φ (q_s, h))) = (C_3 q_s, (D_sA h.1, D_uA h.2)) := by
    intro q_s h
    have he := heE_L (sc.symm q_s) (e_h (e_s.symm h.1, e_u.symm h.2))
    apply Prod.ext
    · change sc (e_E.symm (lin d μ₀ 0 (e_E (sc.symm q_s, e_h (e_s.symm h.1, e_u.symm h.2))))).1 = C_3 q_s
      rw [he]
      have hc := hC3_conj (sc.symm q_s)
      rw [sc.apply_symm_apply] at hc
      have hc2 := congrArg sc hc
      rw [sc.apply_symm_apply] at hc2
      exact hc2.symm
    · have hLh_split : L_h (e_h (e_s.symm h.1, e_u.symm h.2)) =
          e_h (D_s (e_s.symm h.1), D_u (e_u.symm h.2)) := by
        rw [show e_h (e_s.symm h.1, e_u.symm h.2) = (e_s.symm h.1 : E_h) + (e_u.symm h.2 : E_h) from rfl,
          map_add, ← hDs_val, ← hDu_val]
        rfl
      change (e_s.prodCongr e_u) (e_h.symm (e_E.symm (lin d μ₀ 0 (e_E (sc.symm q_s, e_h (e_s.symm h.1, e_u.symm h.2))))).2) =
        (D_sA h.1, D_uA h.2)
      rw [he, hLh_split, e_h.symm_apply_apply]
      rfl
  -- Define `F_raw` and invoke `exists_global_modified_centre_graph`
  let F_raw : (Λ × ℝ × Three) × (E_sA × E_uA) → Three × (E_sA × E_uA) := fun p =>
    Φ.symm (P_tilde (μ₀ + p.1.1, p.1.2.1, y₀ + Φ (p.1.2.2, p.2)) - y₀)
  have hF_cd : ContDiffAt ℝ (r + 1) F_raw 0 := by
    have harg : ContDiffAt ℝ (r + 1)
        (fun p : (Λ × ℝ × Three) × (E_sA × E_uA) => (μ₀ + p.1.1, p.1.2.1, y₀ + Φ (p.1.2.2, p.2))) 0 :=
      (contDiffAt_const.add contDiffAt_fst.fst).prodMk
        (contDiffAt_fst.snd.fst.prodMk
          (contDiffAt_const.add (Φ.contDiff.contDiffAt.comp 0
            (contDiffAt_fst.snd.snd.prodMk contDiffAt_snd))))
    have h0_eq : (μ₀ + (0 : Λ), (0 : ℝ), y₀ + Φ ((0 : Three), (0 : E_sA × E_uA))) = (μ₀, 0, y₀) := by
      simp
    have hP1 : ContDiffAt ℝ (r + 1) P_tilde
        (μ₀ + (0 : Λ), (0 : ℝ), y₀ + Φ ((0 : Three), (0 : E_sA × E_uA))) := by
      simpa only [h0_eq] using hPtilde_cd.of_le (by exact_mod_cast (by omega : r + 1 ≤ r + 2))
    exact Φ.symm.contDiff.contDiffAt.comp 0 ((hP1.comp 0 harg).sub contDiffAt_const)
  have hF_0 : F_raw 0 = 0 := by
    change Φ.symm (P_tilde (μ₀ + 0, 0, y₀ + Φ (0, 0)) - y₀) = 0
    rw [add_zero, show Φ ((0 : Three), (0 : E_sA × E_uA)) = 0 from map_zero Φ, add_zero, hPtilde_0,
      sub_self, map_zero]
  have hF_d0 : ∀ (vq : Three) (vh : E_sA × E_uA),
      fderiv ℝ F_raw 0 ((0, 0, vq), vh) = (C_3 vq, (D_sA vh.1, D_uA vh.2)) := by
    intro vq vh
    have hslice : HasFDerivAt (fun x : Three × (E_sA × E_uA) => Φ.symm (P_tilde (μ₀, 0, y₀ + Φ x) - y₀))
        (Φ.symm.toContinuousLinearMap.comp ((lin d μ₀ 0).comp Φ.toContinuousLinearMap)) 0 := by
      have h1 : HasFDerivAt (fun y => P_tilde (μ₀, 0, y)) (lin d μ₀ 0) y₀ := by
        rw [← hPtilde_dy0]
        have hd_t : DifferentiableAt ℝ P_ext_swap ((μ₀, y₀), 0) :=
          (hPext_cd.contDiffAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
            ⟨Metric.mem_ball_self hδP_pos, neg_lt_zero.mpr hδP_pos, hδP_pos⟩)).differentiableAt
            (by exact_mod_cast (by omega : r + 2 ≠ 0))
        have hd_y : HasFDerivAt (fun y => P_tilde (μ₀, 0, y)) _ y₀ :=
          hd_t.hasFDerivAt.comp y₀
            (((hasFDerivAt_const μ₀ y₀).prodMk (hasFDerivAt_id y₀)).prodMk (hasFDerivAt_const (0 : ℝ) y₀))
        exact hd_y.differentiableAt.hasFDerivAt
      have hshift : HasFDerivAt (fun x : Three × (E_sA × E_uA) => y₀ + Φ x) Φ.toContinuousLinearMap 0 :=
        ((hasFDerivAt_const y₀ (0 : Three × (E_sA × E_uA))).add Φ.toContinuousLinearMap.hasFDerivAt).congr_fderiv
          (zero_add _)
      have h2 : HasFDerivAt (fun x : Three × (E_sA × E_uA) => P_tilde (μ₀, 0, y₀ + Φ x))
          ((lin d μ₀ 0).comp Φ.toContinuousLinearMap) 0 := by
        have h1' : HasFDerivAt (fun y => P_tilde (μ₀, 0, y)) (lin d μ₀ 0) (y₀ + Φ 0) := by
          rwa [map_zero, add_zero]
        exact h1'.comp 0 hshift
      have h3 : HasFDerivAt (fun x : Three × (E_sA × E_uA) => P_tilde (μ₀, 0, y₀ + Φ x) - y₀)
          ((lin d μ₀ 0).comp Φ.toContinuousLinearMap) 0 :=
        (h2.sub (hasFDerivAt_const y₀ (0 : Three × (E_sA × E_uA)))).congr_fderiv (sub_zero _)
      exact Φ.symm.toContinuousLinearMap.hasFDerivAt.comp 0 h3
    let incl : (Three × (E_sA × E_uA)) →L[ℝ] ((Λ × ℝ × Three) × (E_sA × E_uA)) :=
      (((0 : Three × (E_sA × E_uA) →L[ℝ] Λ).prod
        ((0 : Three × (E_sA × E_uA) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.fst ℝ Three (E_sA × E_uA)))).prod
        (ContinuousLinearMap.snd ℝ Three (E_sA × E_uA)))
    have hfull_fd : HasFDerivAt (fun x : Three × (E_sA × E_uA) => F_raw (incl x))
        ((fderiv ℝ F_raw 0).comp incl) 0 := by
      have hdF : HasFDerivAt F_raw (fderiv ℝ F_raw 0) (incl 0) := by
        rw [show incl 0 = 0 from map_zero incl]
        exact (hF_cd.differentiableAt (by exact_mod_cast (by omega : r + 1 ≠ 0))).hasFDerivAt
      exact hdF.comp 0 incl.hasFDerivAt
    have heq_f : (fun x : Three × (E_sA × E_uA) => F_raw (incl x)) =
        fun x => Φ.symm (P_tilde (μ₀, 0, y₀ + Φ x) - y₀) := funext fun x => by
      simp [F_raw, incl]
    rw [heq_f] at hfull_fd
    have hclm_eq := hfull_fd.unique hslice
    have happ := congrArg (fun T : Three × (E_sA × E_uA) →L[ℝ] Three × (E_sA × E_uA) => T (vq, vh)) hclm_eq
    change fderiv ℝ F_raw 0 ((0, 0, vq), vh) = Φ.symm (lin d μ₀ 0 (Φ (vq, vh))) at happ
    exact happ.trans (hΦ_L₀_full vq vh)
  obtain ⟨σ, ρ_agree, g_tot, u, hσ_pos, hσ_le1, hρ_agree_pos, hg_tot_cdb, hu_cdb, hu_0,
      hfg_vanish, hu_bd, hdu_bd, h_agree, hu_invs, hu_invu, huniq_fix⟩ :=
    exists_global_modified_centre_graph C_3 D_sA D_uA
      (by linarith only [hδc_pos] : 1 ≤ 1 + δ_c) hlam_pos.le hlam_lt1 r (by omega)
      hC3_norm hC3_inv_norm hDsA_norm hDuA_inv_norm hgap hF_cd hF_0 hF_d0
  have hΦ_D : ∀ p : Plane, Φ.symm (fderiv ℝ (d.surface μ₀) 0 p) = (sc (p.1, p.2, 0), 0) := fun p => by
    refine Prod.ext ?_ ?_
    · change sc (e_E.symm (fderiv ℝ (d.surface μ₀) 0 p)).1 = sc (p.1, p.2, 0)
      rw [heE_D p]
    · have h2 : (e_E.symm (fderiv ℝ (d.surface μ₀) 0 p)).2 = 0 := congrArg Prod.snd (heE_D p)
      change (e_s (e_h.symm (e_E.symm (fderiv ℝ (d.surface μ₀) 0 p)).2).1,
              e_u (e_h.symm (e_E.symm (fderiv ℝ (d.surface μ₀) 0 p)).2).2) = (0, 0)
      rw [h2, map_zero]
      exact Prod.ext (map_zero e_s) (map_zero e_u)
  exact exists_centre_manifold_finish d μ₀ hr rfl hlayer hP_data hδP_pos
    P_ext_swap P_tilde hPext_cd (fun _ => rfl) hPtilde_eq
    C_3 sc D_sA D_uA (by linarith only [hδc_pos] : 1 ≤ 1 + δ_c) hlam_pos hgap_1
    hC3_norm hC3_inv_norm hDsA_norm hDuA_inv_norm Φ hΦ_proj₀ hΦ_L₀_full hΦ_D
    F_raw (fun _ => rfl) hF_0 hσ_pos hρ_agree_pos g_tot u
    hg_tot_cdb hu_cdb hu_0 hfg_vanish h_agree hu_invs hu_invu huniq_fix

/-- Convenience corollary packaging the output of `exists_centre_manifold` as `exactSlice`. -/
theorem exactSlice_of_centre_manifold {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) {μ₀ : Λ} {r : ℕ} (hr : 1 ≤ r)
    {r_μ ε_ext r_box r_col : ℝ}
    {embed₀ : Λ → ℝ → Three → E} {step₀ : Λ → ℝ → Three → Three}
    (hr_box : 0 < r_box) (hr_col : r_box < r_col)
    (hembed_cd : ContDiff ℝ r (fun p : Λ × ℝ × Three => embed₀ p.1 p.2.1 p.2.2))
    (hstep_cd : ContDiff ℝ r (fun p : Λ × ℝ × Three => step₀ p.1 p.2.1 p.2.2))
    (hemb : ∀ μ ∈ Metric.ball μ₀ r_μ, ∀ ε ∈ Ioo (-ε_ext) ε_ext,
      Topology.IsEmbedding (embed₀ μ ε) ∧ ∀ q : Three, Function.Injective (fderiv ℝ (embed₀ μ ε) q))
    (hinv : ∀ μ ∈ Metric.ball μ₀ r_μ, ∀ ε ∈ Ico 0 ε_ext,
      (∀ q ∈ Metric.ball (0 : Three) r_col, embed₀ μ ε q ∈ (d.tube μ ε).region) ∧
      (∀ q ∈ Metric.ball (0 : Three) r_box,
        step₀ μ ε q ∈ Metric.ball (0 : Three) r_col ∧
        (d.tube μ ε).P (embed₀ μ ε q) = embed₀ μ ε (step₀ μ ε q) ∧
        ∃ t γ, flight (d.tube μ ε) (embed₀ μ ε q) t γ))
    {μ : Λ} (hμ : μ ∈ Metric.ball μ₀ r_μ) {ε : ℝ} (hε : ε ∈ Ico 0 ε_ext) :
    exactSlice (d.tube μ ε) ⟨Metric.ball 0 r_box, Metric.ball 0 r_col, embed₀ μ, step₀ μ⟩ ε := by
  have hε_ioo : ε ∈ Ioo (-ε_ext) ε_ext := ⟨by linarith only [hε.1, hε.2], hε.2⟩
  refine ⟨⟨r_box, hr_box, rfl⟩, Metric.isOpen_ball, Metric.ball_subset_ball hr_col.le,
    (hemb μ hμ ε hε_ioo).1.comp Topology.IsEmbedding.subtypeVal, ?_, ?_⟩
  · intro q hq
    refine ⟨(hinv μ hμ ε hε).1 q hq,
      ((hembed_cd.of_le (by exact_mod_cast hr)).contDiffAt.comp q
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))),
      (hemb μ hμ ε hε_ioo).2 q⟩
  · intro q hq
    refine ⟨((hstep_cd.of_le (by exact_mod_cast hr)).contDiffAt.comp q
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))),
      (hinv μ hμ ε hε).2 q hq⟩

end Passage24.Proof
