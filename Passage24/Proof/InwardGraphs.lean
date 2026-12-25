module

public import Passage24.Statement
public import Passage24.Proof.InwardHelpers
public import Passage24.Proof.FlowGraph
public import Passage24.Proof.GlobalGraph
public import Passage24.Proof.InwardMap
public import Passage24.Proof.InwardMapBuild

/-!
# Inward graphs for Theorem 2.4 (Lemma 8.1)

Given `E : A.InwardExtData I pos` with small `γ := max ((E.C_B + E.C_R) * (E.d₀ + E.ξ₀)) (E.C_ϑ * E.ξ₀)`:
1. Global `C^2` diffeomorphism `B_f(y) = y + deltaExt E.d₀ y.1 • E.B μ y (f y)` with sharp
   inverse derivative bounds `‖D(B_f⁻¹)(B_f y)‖ ≤ 1 + 4 δ(y.1) γ`.
2. Contractive graph transform `T` preserving `GoodClass γ` (`C^2`, `|f| ≤ γ`, `‖Df‖ ≤ 8 γ`,
   `‖D²f‖ ≤ 1`), contracting sup-norm on `Q_L = {L ≤ y.1 ∧ 0 < y.2.1}` at rate `1 - δ(L)/2`.
3. `C^{1,1}` fixed point `ϑ_σ` via `contDiffOn_one_of_uniform_lip_quadrant`, exact invariance,
   supersolution bound `|ϑ_σ - ϑ̄| ≤ K_sup * exp y.1` on `{y.1 ≤ log d₀ ∧ y.2.1 ∈ (0, 1]}`,
   and Landau–Kolmogorov `C^1` bound `‖D(ϑ_σ - ϑ̄)‖ ≤ C_1 * √(exp y.1)` on `y.2.1 ∈ [c_E, 1/2]`.
4. Combined two-sided export `exists_inward_graphs`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace Passage24.Proof

/-! ### 1. Uniform second-derivative bound for `deltaExt` and global `C^2` inverse -/

private lemma deltaExt_second_deriv_unif :
    ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ d₀ lam : ℝ, |deriv (deriv (deltaExt d₀)) lam| ≤ C₂ * deltaExt d₀ lam := by
  let g₀ : ℝ → ℝ := fun t => 1 - pRamp (t / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hg₀_cd : ContDiff ℝ ∞ g₀ :=
    contDiff_const.sub (pRamp_contDiff.comp (contDiff_id.div_const _))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.log 2)).exists_bound_of_continuousOn
    (contDiff_infty_iff_deriv.mp hg₀_cd).2.continuous.continuousOn
  have hM_all : ∀ t : ℝ, |deriv g₀ t| ≤ max M 0 := fun t => by
    by_cases h1 : t < 0
    · have hev : g₀ =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds h1) fun s hs => by
          dsimp only [g₀]; rw [pRamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs.le hlog2.le), sub_zero]
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
    · by_cases h2 : Real.log 2 < t
      · have hev : g₀ =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds h2) fun s hs => by
            dsimp only [g₀]; rw [pRamp_of_one_le ((one_le_div hlog2).mpr hs.le), sub_self]
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
      · exact (show |deriv g₀ t| ≤ M by simpa [Real.norm_eq_abs] using hM t ⟨le_of_not_gt h1, le_of_not_gt h2⟩).trans
          (le_max_left _ _)
  refine ⟨1 + max M 0, by linarith only [le_max_right M 0], fun d₀ lam => ?_⟩
  let g : ℝ → ℝ := fun t => g₀ (t - Real.log d₀)
  have hdeq : deriv (deltaExt d₀) = fun t => deltaExt d₀ t * g t := funext fun t => by
    simpa [g, g₀] using (deltaExt_hasDerivAt d₀ t).deriv
  have hg_d : HasDerivAt g (deriv g₀ (lam - Real.log d₀)) lam := by
    have := ((contDiff_infty_iff_deriv.mp hg₀_cd).1 (lam - Real.log d₀)).hasDerivAt.comp lam
      ((hasDerivAt_id' lam).sub_const (Real.log d₀))
    simpa only [mul_one, Function.comp_def] using this
  have hδ_d : HasDerivAt (deltaExt d₀) (deltaExt d₀ lam * g lam) lam := by
    simpa [g, g₀] using deltaExt_hasDerivAt d₀ lam
  have hd2 : HasDerivAt (deriv (deltaExt d₀))
      ((deltaExt d₀ lam * g lam) * g lam + deltaExt d₀ lam * deriv g₀ (lam - Real.log d₀)) lam := by
    rw [hdeq]; exact hδ_d.mul hg_d
  rw [hd2.deriv]
  have hgp : g lam ∈ Icc (0 : ℝ) 1 := by
    have hm := pRamp_mem_Icc ((lam - Real.log d₀) / Real.log 2)
    exact ⟨by dsimp [g, g₀]; linarith only [hm.2], by dsimp [g, g₀]; linarith only [hm.1]⟩
  have hdp := deltaExt_pos d₀ lam
  calc |(deltaExt d₀ lam * g lam) * g lam + deltaExt d₀ lam * deriv g₀ (lam - Real.log d₀)|
      ≤ |(deltaExt d₀ lam * g lam) * g lam| + |deltaExt d₀ lam * deriv g₀ (lam - Real.log d₀)| :=
        abs_add_le _ _
    _ = deltaExt d₀ lam * (g lam) ^ 2 + deltaExt d₀ lam * |deriv g₀ (lam - Real.log d₀)| := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hdp.le hgp.1) hgp.1), abs_mul, abs_of_pos hdp]; ring
    _ ≤ deltaExt d₀ lam * 1 + deltaExt d₀ lam * max M 0 := add_le_add
        (mul_le_mul_of_nonneg_left (by nlinarith only [hgp.1, hgp.2]) hdp.le)
        (mul_le_mul_of_nonneg_left (hM_all _) hdp.le)
    _ = (1 + max M 0) * deltaExt d₀ lam := by ring

/-- Global `C^2` inverse of `F y = y + g y` when `ContDiff ℝ 2 g` and `‖fderiv ℝ g y‖ ≤ 1/2`. -/
lemma global_c2_inverse {g : Three → Three} (hg : ContDiff ℝ 2 g)
    (hb : ∀ y, ‖fderiv ℝ g y‖ ≤ 1 / 2) :
    ∃ (Finv : Three → Three),
      ContDiff ℝ 2 Finv ∧
      (∀ y, Finv (y + g y) = y) ∧
      (∀ y', Finv y' + g (Finv y') = y') ∧
      (∀ y, ∃ u : Three ≃L[ℝ] Three,
        u.toContinuousLinearMap = ContinuousLinearMap.id ℝ Three + fderiv ℝ g y ∧
        fderiv ℝ Finv (y + g y) = u.symm.toContinuousLinearMap ∧
        ‖u.symm.toContinuousLinearMap‖ ≤ 1 / (1 - ‖fderiv ℝ g y‖)) := by
  let F : Three → Three := fun y => y + g y
  have hF_cd : ContDiff ℝ 2 F := contDiff_id.add hg
  have hg_lip : ∀ x y, ‖g x - g y‖ ≤ (1 / 2) * ‖x - y‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hg.differentiable (by norm_num) z).hasFDerivAt.hasFDerivWithinAt)
      (fun z _ => hb z) (mem_univ y) (mem_univ x)
  have hbij : Function.Bijective F := by
    constructor
    · intro x y hxy
      have h1 : x - y = -(g x - g y) :=
        eq_neg_of_add_eq_zero_left (by
          rw [show x - y + (g x - g y) = (x + g x) - (y + g y) by abel,
            show x + g x = y + g y from hxy, sub_self])
      have hn : ‖x - y‖ ≤ (1 / 2) * ‖x - y‖ := by
        calc ‖x - y‖ = ‖-(g x - g y)‖ := congrArg norm h1
          _ = ‖g x - g y‖ := norm_neg _
          _ ≤ (1 / 2) * ‖x - y‖ := hg_lip x y
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [norm_nonneg (x - y), hn]))
    · intro y'
      let φ : Three → Three := fun x => y' - g x
      let K : NNReal := ⟨1 / 2, by norm_num⟩
      have hφ : ContractingWith K φ := by
        refine ⟨show K < 1 by exact_mod_cast (show (1 / 2 : ℝ) < 1 by norm_num), fun x y => ?_⟩
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
        have h : ‖φ x - φ y‖ ≤ (1 / 2) * ‖x - y‖ := by
          calc ‖φ x - φ y‖ = ‖g y - g x‖ := by dsimp only [φ]; rw [sub_sub_sub_cancel_left]
            _ = ‖g x - g y‖ := norm_sub_rev _ _
            _ ≤ (1 / 2) * ‖x - y‖ := hg_lip x y
        calc ENNReal.ofReal ‖φ x - φ y‖
            ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ‖x - y‖) := ENNReal.ofReal_le_ofReal h
          _ = (K : ENNReal) * ENNReal.ofReal ‖x - y‖ := by
              rw [ENNReal.ofReal_mul (by norm_num)]
              congr 1; exact ENNReal.ofReal_eq_coe_nnreal (by norm_num)
      obtain ⟨x, hx, _⟩ := hφ.exists_fixedPoint 0 (edist_ne_top _ _)
      refine ⟨x, ?_⟩
      change x + g x = y'
      have hx' : y' - g x = x := hx
      exact (eq_sub_iff_add_eq.mp hx'.symm)
  let Finv : Three → Three := Function.surjInv hbij.2
  have hleft : ∀ y, Finv (F y) = y := fun y =>
    hbij.1 (Function.surjInv_eq hbij.2 (F y))
  have hright : ∀ y', F (Finv y') = y' := Function.surjInv_eq hbij.2
  have hunit : ∀ y, ∃ u : Three ≃L[ℝ] Three,
      u.toContinuousLinearMap = ContinuousLinearMap.id ℝ Three + fderiv ℝ g y ∧
      ‖u.symm.toContinuousLinearMap‖ ≤ 1 / (1 - ‖fderiv ℝ g y‖) := fun y => by
    have hCi : ‖(ContinuousLinearEquiv.refl ℝ Three).symm.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    have hsub : ‖(ContinuousLinearMap.id ℝ Three + fderiv ℝ g y) -
        (ContinuousLinearEquiv.refl ℝ Three).toContinuousLinearMap‖ ≤ ‖fderiv ℝ g y‖ := by
      have : (ContinuousLinearMap.id ℝ Three + fderiv ℝ g y) -
          (ContinuousLinearEquiv.refl ℝ Three).toContinuousLinearMap = fderiv ℝ g y := by
        apply ContinuousLinearMap.ext; intro v; simp
      rw [this]
    obtain ⟨u, hu, hnu⟩ := isUnit_clm_of_norm_sub_le (ContinuousLinearEquiv.refl ℝ Three)
      zero_le_one (norm_nonneg _) hCi (by linarith only [hb y]) hsub
    exact ⟨u, hu, by simpa using hnu⟩
  have hstrict : ∀ y, HasStrictFDerivAt F (ContinuousLinearMap.id ℝ Three + fderiv ℝ g y) y :=
    fun y => by
      have hfd : HasFDerivAt F (ContinuousLinearMap.id ℝ Three + fderiv ℝ g y) y :=
        (hasFDerivAt_id y).add (hg.differentiable (by norm_num) y).hasFDerivAt
      have hs := hF_cd.contDiffAt.hasStrictFDerivAt hfd (by norm_num)
      exact hs
  have hFinv_hfd : ∀ y, ∃ u : Three ≃L[ℝ] Three,
      u.toContinuousLinearMap = ContinuousLinearMap.id ℝ Three + fderiv ℝ g y ∧
      HasStrictFDerivAt Finv u.symm.toContinuousLinearMap (F y) ∧
      ‖u.symm.toContinuousLinearMap‖ ≤ 1 / (1 - ‖fderiv ℝ g y‖) ∧
      ContDiffAt ℝ 2 Finv (F y) := fun y => by
    obtain ⟨u, hu, hnu⟩ := hunit y
    have hs : HasStrictFDerivAt F (u : Three →L[ℝ] Three) y := by
      simpa only [hu] using hstrict y
    let e := hs.toOpenPartialHomeomorph F
    have hmem : y ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
    have hmem_t : F y ∈ e.target := e.map_source hmem
    have hev : Finv =ᶠ[𝓝 (F y)] e.symm :=
      Filter.eventually_of_mem (e.open_target.mem_nhds hmem_t) fun z hz => by
        have h1 : F (e.symm z) = z := e.right_inv hz
        calc Finv z = Finv (F (e.symm z)) := by rw [h1]
          _ = e.symm z := hleft (e.symm z)
    have hloc : HasStrictFDerivAt (hs.localInverse F u y) u.symm.toContinuousLinearMap (F y) :=
      hs.to_localInverse
    have hFinv_s : HasStrictFDerivAt Finv u.symm.toContinuousLinearMap (F y) :=
      hloc.congr_of_eventuallyEq hev.symm
    have hcd_loc : ContDiffAt ℝ 2 (hs.localInverse F u y) (F y) :=
      hF_cd.contDiffAt.to_localInverse hs.hasFDerivAt (by norm_num)
    exact ⟨u, hu, hFinv_s, hnu, hcd_loc.congr_of_eventuallyEq hev⟩
  refine ⟨Finv, contDiff_iff_contDiffAt.mpr fun y' => ?_, hleft, hright, fun y => ?_⟩
  · obtain ⟨u, _, _, _, hcd⟩ := hFinv_hfd (Finv y')
    rwa [hright y'] at hcd
  · obtain ⟨u, hu, hfs, hnu, _⟩ := hFinv_hfd y
    exact ⟨u, hu, hfs.hasFDerivAt.fderiv, hnu⟩

/-! ### 2. `GoodClass`, derivative bounds for `B_f` and `T f` -/

/-- Admissible `C^2` graph class on `Three`. -/
def GoodClass (γ : ℝ) (f : Three → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧
  (∀ y, |f y| ≤ γ) ∧
  (∀ y, ‖fderiv ℝ f y‖ ≤ 8 * γ) ∧
  (∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ 1)

/-- Second-derivative bound for composition `h(y) = E(y, f y)` when `‖Df‖ ≤ 1, ‖D²f‖ ≤ 1`. -/
private lemma c2_graph_comp_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Three × ℝ → F} {f : Three → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : 8 * γ ≤ 1)
    (hE : ContDiff ℝ 2 E) (hf : ContDiff ℝ 2 f)
    (hE1 : ∀ q, ‖fderiv ℝ E q‖ ≤ γ)
    (hE2 : ∀ q, ‖fderiv ℝ (fderiv ℝ E) q‖ ≤ γ)
    (hf1 : ∀ y, ‖fderiv ℝ f y‖ ≤ 8 * γ)
    (hf2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ 1) :
    let h : Three → F := fun y => E (y, f y)
    ContDiff ℝ 2 h ∧
    (∀ y, ‖fderiv ℝ h y‖ ≤ γ) ∧
    (∀ y, ‖fderiv ℝ (fderiv ℝ h) y‖ ≤ 2 * γ) := by
  let Γ : Three → Three × ℝ := fun y => (y, f y)
  have hΓ_cd : ContDiff ℝ 2 Γ := contDiff_id.prodMk hf
  have hΓ_fd : ∀ y, fderiv ℝ Γ y = (ContinuousLinearMap.id ℝ Three).prod (fderiv ℝ f y) := fun y =>
    ((hasFDerivAt_id y).prodMk (hf.differentiable (by norm_num) y).hasFDerivAt).fderiv
  have hΓ_n : ∀ y, ‖fderiv ℝ Γ y‖ ≤ 1 := fun y => by
    rw [hΓ_fd y]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      exact max_le (by simp) ((ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_of_le_one_left (norm_nonneg v) ((hf1 y).trans hγ1)))
  have hh_fd : ∀ y, fderiv ℝ (fun z => E (Γ z)) y = (fderiv ℝ E (Γ y)).comp (fderiv ℝ Γ y) := fun y =>
    ((hE.differentiable (by norm_num) (Γ y)).hasFDerivAt.comp y
      (hΓ_cd.differentiable (by norm_num) y).hasFDerivAt).fderiv
  refine ⟨hE.comp hΓ_cd, fun y => ?_, fun y => ?_⟩
  · change ‖fderiv ℝ (fun z => E (Γ z)) y‖ ≤ γ
    rw [hh_fd y]
    exact ContinuousLinearMap.opNorm_le_bound _ hγ0 fun v =>
      ((fderiv ℝ E (Γ y)).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left ((fderiv ℝ Γ y).le_opNorm v) (norm_nonneg _)).trans
          (mul_le_mul (hE1 _) (mul_le_of_le_one_left (norm_nonneg v) (hΓ_n y))
            (mul_nonneg (norm_nonneg _) (norm_nonneg v)) hγ0))
  · change ‖fderiv ℝ (fderiv ℝ (fun z => E (Γ z))) y‖ ≤ 2 * γ
    rw [show fderiv ℝ (fun z => E (Γ z)) = fun z => (fderiv ℝ E (Γ z)).comp (fderiv ℝ Γ z) from
      funext hh_fd]
    have hDE : HasFDerivAt (fun z => fderiv ℝ E (Γ z))
        ((fderiv ℝ (fderiv ℝ E) (Γ y)).comp (fderiv ℝ Γ y)) y :=
      ((hE.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) (Γ y)).hasFDerivAt.comp y
        (hΓ_cd.differentiable (by norm_num) y).hasFDerivAt
    have hDΓ : HasFDerivAt (fderiv ℝ Γ)
        (fderiv ℝ (fderiv ℝ Γ) y) y :=
      ((hΓ_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
    have hcomp_d :=
      (ContinuousLinearMap.compL ℝ Three (Three × ℝ) F).isBoundedBilinearMap.hasFDerivAt
        (fderiv ℝ E (Γ y), fderiv ℝ Γ y) |>.comp y (hDE.prodMk hDΓ)
    have hD2Γ_n : ‖fderiv ℝ (fderiv ℝ Γ) y‖ ≤ 1 := by
      rw [show fderiv ℝ Γ = fun z => (ContinuousLinearMap.id ℝ Three).prod (fderiv ℝ f z) from
        funext hΓ_fd]
      let liftS : (Three →L[ℝ] ℝ) →L[ℝ] (Three →L[ℝ] Three × ℝ) :=
        LinearMap.mkContinuous
          { toFun := fun L => (0 : Three →L[ℝ] Three).prod L
            map_add' := fun L₁ L₂ => by apply ContinuousLinearMap.ext; intro v; simp
            map_smul' := fun r L => by apply ContinuousLinearMap.ext; intro v; simp }
          1
          (fun L => ContinuousLinearMap.opNorm_le_bound _ (by rw [one_mul]; exact norm_nonneg L) fun v => by
            rw [one_mul]; exact max_le (by simp [mul_nonneg (norm_nonneg L) (norm_nonneg v)]) (ContinuousLinearMap.le_opNorm L v))
      have hd_g : HasFDerivAt (fun z => (ContinuousLinearMap.id ℝ Three).prod (fderiv ℝ f z))
          (liftS.comp (fderiv ℝ (fderiv ℝ f) y)) y := by
        have h1 := (liftS.hasFDerivAt.comp y
          ((hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt).const_add
          ((ContinuousLinearMap.id ℝ Three).prod (0 : Three →L[ℝ] ℝ))
        refine h1.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        apply ContinuousLinearMap.ext; intro v; simp [liftS]
      rw [hd_g.fderiv]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
        ContinuousLinearMap.opNorm_le_bound _ (by rw [one_mul]; exact norm_nonneg v) fun w => by
          rw [one_mul]
          change ‖((0 : Three), fderiv ℝ (fderiv ℝ f) y v w)‖ ≤ ‖v‖ * ‖w‖
          exact max_le (by simp [mul_nonneg (norm_nonneg v) (norm_nonneg w)])
            ((ContinuousLinearMap.le_opNorm _ w).trans
              (mul_le_mul_of_nonneg_right
                ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_of_le_one_left (norm_nonneg v) (hf2 y)))
                (norm_nonneg w)))
    have hfd_eval : ∀ v w : Three,
        fderiv ℝ (fun z => (fderiv ℝ E (Γ z)).comp (fderiv ℝ Γ z)) y v w =
          fderiv ℝ E (Γ y) (fderiv ℝ (fderiv ℝ Γ) y v w) +
          fderiv ℝ (fderiv ℝ E) (Γ y) (fderiv ℝ Γ y v) (fderiv ℝ Γ y w) := by
      intro v w
      have hfd := hcomp_d.fderiv
      change fderiv ℝ (fun z => (fderiv ℝ E (Γ z)).comp (fderiv ℝ Γ z)) y = _ at hfd
      rw [hfd]
      simp [ContinuousLinearMap.compL_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hγ0]) fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith only [hγ0]) (norm_nonneg v)) fun w => ?_
    rw [hfd_eval v w]
    have ht1 : ‖fderiv ℝ E (Γ y) (fderiv ℝ (fderiv ℝ Γ) y v w)‖ ≤ γ * ‖v‖ * ‖w‖ :=
      ((fderiv ℝ E (Γ y)).le_opNorm _).trans
        ((mul_le_mul (hE1 _)
          ((ContinuousLinearMap.le_opNorm _ w).trans
            (mul_le_mul_of_nonneg_right
              ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_of_le_one_left (norm_nonneg v) hD2Γ_n))
              (norm_nonneg w)))
          (norm_nonneg _) hγ0).trans_eq (by ring))
    have ht2 : ‖fderiv ℝ (fderiv ℝ E) (Γ y) (fderiv ℝ Γ y v) (fderiv ℝ Γ y w)‖ ≤ γ * ‖v‖ * ‖w‖ :=
      ((fderiv ℝ (fderiv ℝ E) (Γ y) _).le_opNorm _).trans
        ((mul_le_mul
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hE2 _) ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_of_le_one_left (norm_nonneg v) (hΓ_n y)))
              (norm_nonneg _) hγ0))
          ((ContinuousLinearMap.le_opNorm _ w).trans (mul_le_of_le_one_left (norm_nonneg w) (hΓ_n y)))
          (norm_nonneg _) (mul_nonneg hγ0 (norm_nonneg v))))
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

/-- Scalar multiplication `h(y) = δ(y.1) • k(y)` `C^2` bounds. -/
private lemma c2_delta_smul_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d₀ C_δ2 K : ℝ} (hK : 0 ≤ K) (hC2 : 1 ≤ C_δ2)
    (hδ2 : ∀ lam, |deriv (deriv (deltaExt d₀)) lam| ≤ C_δ2 * deltaExt d₀ lam)
    {k : Three → F} (hk : ContDiff ℝ 2 k)
    (hk0 : ∀ y, ‖k y‖ ≤ K)
    (hk1 : ∀ y, ‖fderiv ℝ k y‖ ≤ K)
    (hk2 : ∀ y, ‖fderiv ℝ (fderiv ℝ k) y‖ ≤ 2 * K) :
    let δ : Three → ℝ := fun y => deltaExt d₀ y.1
    (∀ y, ‖fderiv ℝ (fun z => δ z • k z) y‖ ≤ 2 * δ y * K) ∧
    (∀ y, ‖fderiv ℝ (fderiv ℝ (fun z => δ z • k z)) y‖ ≤ (C_δ2 + 4) * δ y * K) := by
  let L₁ : Three →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  have hL1_n : ‖L₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_fst_le y
  let δ : Three → ℝ := fun y => deltaExt d₀ y.1
  have hδ_pos : ∀ y, 0 < δ y := fun y => deltaExt_pos d₀ y.1
  have hδ_fd1 : ∀ y, fderiv ℝ δ y = deriv (deltaExt d₀) y.1 • L₁ := fun y =>
    (((deltaExt_contDiff d₀).differentiable (by simp) y.1).hasDerivAt.comp_hasFDerivAt y L₁.hasFDerivAt).fderiv
  have hδ_1n : ∀ y, ‖fderiv ℝ δ y‖ ≤ δ y := fun y => by
    rw [hδ_fd1 y]
    refine ContinuousLinearMap.opNorm_le_bound _ (hδ_pos y).le fun v => ?_
    change |deriv (deltaExt d₀) y.1 * v.1| ≤ δ y * ‖v‖
    rw [abs_mul, abs_of_nonneg (deltaExt_deriv_nonneg d₀ y.1)]
    exact mul_le_mul (deltaExt_deriv_le d₀ y.1) (norm_fst_le v) (abs_nonneg _) (hδ_pos y).le
  have hδ_d1 : ∀ t, DifferentiableAt ℝ (deriv (deltaExt d₀)) t := fun t =>
    ((contDiff_infty_iff_deriv.mp (deltaExt_contDiff d₀)).2.differentiable (by simp)) t
  have hδ_fd2 : ∀ y, fderiv ℝ (fderiv ℝ δ) y = (deriv (deriv (deltaExt d₀)) y.1 • L₁).smulRight L₁ :=
    fun y => by
      rw [show fderiv ℝ δ = fun z => deriv (deltaExt d₀) z.1 • L₁ from funext hδ_fd1]
      exact (((hδ_d1 y.1).hasDerivAt.comp_hasFDerivAt y L₁.hasFDerivAt).smul_const L₁).fderiv
  have hδ_2n : ∀ y, ‖fderiv ℝ (fderiv ℝ δ) y‖ ≤ C_δ2 * δ y := fun y => by
    rw [hδ_fd2 y]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith only [hC2]) (hδ_pos y).le) fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (by linarith only [hC2]) (hδ_pos y).le) (norm_nonneg v)) fun w => ?_
    change |deriv (deriv (deltaExt d₀)) y.1 * v.1 * w.1| ≤ C_δ2 * δ y * ‖v‖ * ‖w‖
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hδ2 y.1) (norm_fst_le v) (abs_nonneg _)
      (mul_nonneg (by linarith only [hC2]) (hδ_pos y).le))
      (norm_fst_le w) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith only [hC2]) (hδ_pos y).le) (norm_nonneg v))
  have hδ_cd : ContDiff ℝ 2 δ := ((deltaExt_contDiff d₀).of_le (by simp)).comp L₁.contDiff
  have hfd_sm : ∀ y, fderiv ℝ (fun z => δ z • k z) y =
      δ y • fderiv ℝ k y + (fderiv ℝ δ y).smulRight (k y) := fun y =>
    ((hδ_cd.differentiable (by norm_num) y).hasFDerivAt.smul
      (hk.differentiable (by norm_num) y).hasFDerivAt).fderiv
  refine ⟨fun y => ?_, fun y => ?_⟩
  · rw [hfd_sm y]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (by norm_num) (hδ_pos y).le) hK) fun v => ?_
    change ‖δ y • fderiv ℝ k y v + fderiv ℝ δ y v • k y‖ ≤ 2 * δ y * K * ‖v‖
    have t1 : ‖δ y • fderiv ℝ k y v‖ ≤ δ y * K * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ_pos y)]
      exact (mul_le_mul_of_nonneg_left ((fderiv ℝ k y).le_opNorm v) (hδ_pos y).le).trans
        (by exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hk1 y) (norm_nonneg v)) (hδ_pos y).le).trans_eq (by ring))
    have t2 : ‖fderiv ℝ δ y v • k y‖ ≤ δ y * K * ‖v‖ := by
      rw [norm_smul]
      exact (mul_le_mul ((fderiv ℝ δ y).le_opNorm v) (hk0 y) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg v))).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hδ_1n y) (norm_nonneg v)) hK).trans_eq (by ring))
    exact (norm_add_le _ _).trans ((add_le_add t1 t2).trans_eq (by ring))
  · have hfd_sm_eq : fderiv ℝ (fun z => δ z • k z) = fun z => δ z • fderiv ℝ k z + (fderiv ℝ δ z).smulRight (k z) :=
      funext hfd_sm
    have hd1 := (hδ_cd.differentiable (by norm_num) y).hasFDerivAt.smul
      ((hk.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
    have hd2 := (ContinuousLinearMap.smulRightL ℝ Three F).isBoundedBilinearMap.hasFDerivAt (fderiv ℝ δ y, k y) |>.comp y
      (((hδ_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt.prodMk
      (hk.differentiable (by norm_num) y).hasFDerivAt)
    have hd := hd1.add hd2
    have hD2_nn : 0 ≤ (C_δ2 + 4) * δ y * K := mul_nonneg (mul_nonneg (by linarith only [hC2]) (hδ_pos y).le) hK
    have hfd_tot := hd.fderiv
    change fderiv ℝ (fun z => δ z • fderiv ℝ k z + (fderiv ℝ δ z).smulRight (k z)) y = _ at hfd_tot
    rw [hfd_sm_eq, hfd_tot]
    refine ContinuousLinearMap.opNorm_le_bound _ hD2_nn fun v =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD2_nn (norm_nonneg v)) fun w => ?_
    have hsimp_vw : (δ y • fderiv ℝ (fderiv ℝ k) y + (fderiv ℝ δ y).smulRight (fderiv ℝ k y) +
      ((ContinuousLinearMap.smulRightL ℝ Three F).isBoundedBilinearMap.deriv (fderiv ℝ δ y, k y)).comp
        ((fderiv ℝ (fderiv ℝ δ) y).prod (fderiv ℝ k y))) v w =
      δ y • fderiv ℝ (fderiv ℝ k) y v w + fderiv ℝ δ y v • fderiv ℝ k y w +
      (fderiv ℝ (fderiv ℝ δ) y v w • k y + fderiv ℝ δ y w • fderiv ℝ k y v) := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        IsBoundedBilinearMap.deriv_apply]
      change δ y • fderiv ℝ (fderiv ℝ k) y v w + fderiv ℝ δ y v • fderiv ℝ k y w +
        (fderiv ℝ δ y w • fderiv ℝ k y v + fderiv ℝ (fderiv ℝ δ) y v w • k y) = _
      abel
    change ‖(δ y • fderiv ℝ (fderiv ℝ k) y + (fderiv ℝ δ y).smulRight (fderiv ℝ k y) +
      ((ContinuousLinearMap.smulRightL ℝ Three F).isBoundedBilinearMap.deriv (fderiv ℝ δ y, k y)).comp
        ((fderiv ℝ (fderiv ℝ δ) y).prod (fderiv ℝ k y))) v w‖ ≤
      (C_δ2 + 4) * δ y * K * ‖v‖ * ‖w‖
    rw [hsimp_vw]
    have t1 : ‖δ y • fderiv ℝ (fderiv ℝ k) y v w‖ ≤ 2 * δ y * K * ‖v‖ * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ_pos y)]
      have hvw := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ k) y v) w).trans
        (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (hk2 y) (norm_nonneg v))) (norm_nonneg w))
      exact (mul_le_mul_of_nonneg_left hvw (hδ_pos y).le).trans_eq (by ring)
    have t2 : ‖fderiv ℝ δ y v • fderiv ℝ k y w‖ ≤ δ y * K * ‖v‖ * ‖w‖ := by
      rw [norm_smul]
      exact (mul_le_mul ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hδ_1n y) (norm_nonneg v)))
        ((ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right (hk1 y) (norm_nonneg w)))
        (norm_nonneg _) (mul_nonneg (hδ_pos y).le (norm_nonneg v))).trans_eq (by ring)
    have t3 : ‖fderiv ℝ (fderiv ℝ δ) y v w • k y‖ ≤ C_δ2 * δ y * K * ‖v‖ * ‖w‖ := by
      rw [norm_smul]
      have hvw := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ δ) y v) w).trans
        (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (hδ_2n y) (norm_nonneg v))) (norm_nonneg w))
      exact (mul_le_mul hvw (hk0 y) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hC2]) (hδ_pos y).le) (norm_nonneg v)) (norm_nonneg w))).trans_eq (by ring)
    have t4 : ‖fderiv ℝ δ y w • fderiv ℝ k y v‖ ≤ δ y * K * ‖v‖ * ‖w‖ := by
      rw [norm_smul]
      exact (mul_le_mul ((ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right (hδ_1n y) (norm_nonneg w)))
        ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hk1 y) (norm_nonneg v)))
        (norm_nonneg _) (mul_nonneg (hδ_pos y).le (norm_nonneg w))).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
      ((add_le_add (add_le_add t1 t2) (add_le_add t3 t4)).trans_eq (by ring))

/-! ### 3. Graph transform on `InwardExtData` and `C^{1,1}` fixed point -/

set_option maxHeartbeats 800000 in
/-- Exact `C^{1,1}` invariant graph `ϑ_σ` and `O(d)` / `O(√d)` comparison with `ϑ̄` for one side. -/
theorem graph_transform_c11 {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} {pos : Bool}
    (E_ext : A.InwardExtData I pos) {C_δ2 γ : ℝ}
    (hC_δ2 : 1 ≤ C_δ2)
    (hδ2 : ∀ d₀ lam : ℝ, |deriv (deriv (deltaExt d₀)) lam| ≤ C_δ2 * deltaExt d₀ lam)
    (hγ_pos : 0 < γ)
    (hγ_B : (E_ext.C_B + E_ext.C_R) * (E_ext.d₀ + E_ext.ξ₀) ≤ γ)
    (hγ_θ : E_ext.C_ϑ * E_ext.ξ₀ ≤ γ)
    (hγ_small : (36 + 3 * C_δ2) * γ ≤ 1)
    (hξA : E_ext.ξ₀ * E_ext.A_hi ≤ 1 / 16)
    (h4dξA : 4 * E_ext.d₀ * E_ext.ξ₀ * E_ext.A_hi ≤ 1 / 8)
    {μ : Λ} (hμ : μ ∈ ball μ₀ E_ext.δ_m) :
    let K_sup := max (4 * γ / E_ext.d₀) (4 * E_ext.C_def)
    ∃ ϑ : Three → ℝ,
      ContDiffOn ℝ 1 ϑ (univ ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      (∀ y, 0 < y.2.1 → |ϑ y| ≤ γ) ∧
      (∀ y, 0 < y.2.1 → ‖fderiv ℝ ϑ y‖ ≤ 8 * γ) ∧
      (∀ y z, 0 < y.2.1 → 0 < z.2.1 → ‖fderiv ℝ ϑ y - fderiv ℝ ϑ z‖ ≤ ‖y - z‖) ∧
      (∀ y, 0 < y.2.1 →
        let δ := deltaExt E_ext.d₀ y.1
        ϑ (y + δ • E_ext.B μ y (ϑ y)) = (1 - δ) * ϑ y + δ * E_ext.R μ y (ϑ y)) ∧
      (∀ y, y.1 ≤ Real.log E_ext.d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
        |ϑ y - E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ) (y.2.1, y.2.2)| ≤ K_sup * Real.exp y.1) ∧
      (∀ y, y.1 ≤ Real.log E_ext.d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
        ∃ z : Three, y.1 ≤ z.1 ∧ z.2.1 ∈ Ioc (0 : ℝ) 1 ∧
          z + deltaExt E_ext.d₀ z.1 • E_ext.B μ z (ϑ z) = y) ∧
      (∀ c_E : ℝ, 0 < c_E → c_E < 1 / 2 →
        ∃ C_1 : ℝ, 0 < C_1 ∧ ∀ y, y.1 ≤ Real.log (E_ext.d₀ / 2) → y.2.1 ∈ Icc c_E (1 / 2) →
          ‖fderiv ℝ (fun z => ϑ z - E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ) (z.2.1, z.2.2)) y‖ ≤
            C_1 * Real.sqrt (Real.exp y.1)) := by
  have hγ_8 : 8 * γ ≤ 1 := by nlinarith only [hC_δ2, hγ_pos, hγ_small]
  have hγ_cb : E_ext.C_B * (E_ext.d₀ + E_ext.ξ₀) ≤ γ := by
    have : 0 ≤ E_ext.C_R * (E_ext.d₀ + E_ext.ξ₀) := mul_nonneg E_ext.hC_R.le (add_nonneg E_ext.hd₀.le E_ext.hξ₀.le)
    linarith only [hγ_B, this]
  have hγ_cr : E_ext.C_R * (E_ext.d₀ + E_ext.ξ₀) ≤ γ := by
    have : 0 ≤ E_ext.C_B * (E_ext.d₀ + E_ext.ξ₀) := mul_nonneg E_ext.hC_B.le (add_nonneg E_ext.hd₀.le E_ext.hξ₀.le)
    linarith only [hγ_B, this]
  let δ : Three → ℝ := fun y => deltaExt E_ext.d₀ y.1
  have hδ_pos : ∀ y, 0 < δ y := fun y => deltaExt_pos E_ext.d₀ y.1
  have hδ_le1 : ∀ y, δ y ≤ 1 := fun y =>
    (deltaExt_le E_ext.hd₀ y.1).trans (by linarith only [E_ext.d₀_le_half])
  have hB_cd : ContDiff ℝ 2 (fun q : Three × ℝ => E_ext.B μ q.1 q.2) :=
    (E_ext.B_cd μ hμ).of_le (by norm_num)
  have hR_cd : ContDiff ℝ 2 (fun q : Three × ℝ => E_ext.R μ q.1 q.2) :=
    (E_ext.R_cd μ hμ).of_le (by norm_num)
  -- One step of the graph transform preserving `GoodClass γ`
  have hstep : ∀ f : Three → ℝ, GoodClass γ f →
      ∃ (Finv : Three → Three) (Tf : Three → ℝ),
        (∀ y, Finv (y + δ y • E_ext.B μ y (f y)) = y) ∧
        (∀ y', Finv y' + δ (Finv y') • E_ext.B μ (Finv y') (f (Finv y')) = y') ∧
        (∀ y, Tf (y + δ y • E_ext.B μ y (f y)) = (1 - δ y) * f y + δ y * E_ext.R μ y (f y)) ∧
        GoodClass γ Tf := by
    intro f ⟨hf_cd, hf0, hf1, hf2⟩
    let kB : Three → Three := fun y => E_ext.B μ y (f y)
    let kR : Three → ℝ := fun y => E_ext.R μ y (f y) - f y
    have hkB := c2_graph_comp_bound hγ_pos.le hγ_8 hB_cd hf_cd
      (fun q => (E_ext.B_b1 μ hμ q.1 q.2).trans hγ_cb)
      (fun q => (E_ext.B_b2 μ hμ q.1 q.2).trans hγ_cb) hf1 hf2
    have hRcomp := c2_graph_comp_bound hγ_pos.le hγ_8 hR_cd hf_cd
      (fun q => (E_ext.R_b1 μ hμ q.1 q.2).trans hγ_cr)
      (fun q => (E_ext.R_b2 μ hμ q.1 q.2).trans hγ_cr) hf1 hf2
    have hgB := c2_delta_smul_bound hγ_pos.le hC_δ2 (hδ2 E_ext.d₀) hkB.1
      (fun y => (E_ext.B_b0 μ hμ y (f y)).trans hγ_cb) hkB.2.1 hkB.2.2
    let gB : Three → Three := fun y => δ y • kB y
    have hgB_cd : ContDiff ℝ 2 gB :=
      (((deltaExt_contDiff E_ext.d₀).of_le (by simp)).comp contDiff_fst).smul hkB.1
    have hgB_half : ∀ y, ‖fderiv ℝ gB y‖ ≤ 1 / 2 := fun y =>
      (hgB.1 y).trans (by nlinarith only [hδ_le1 y, hγ_8, hγ_pos])
    obtain ⟨Finv, hFinv_cd, hleft, hright, hFinv_d⟩ := global_c2_inverse hgB_cd hgB_half
    let r_f : Three → ℝ := fun y => f y + δ y * (E_ext.R μ y (f y) - f y)
    have hr_eq : ∀ y, r_f y = (1 - δ y) * f y + δ y * E_ext.R μ y (f y) := fun y => by
      dsimp only [r_f]; ring
    have hr_cd : ContDiff ℝ 2 r_f :=
      hf_cd.add ((((deltaExt_contDiff E_ext.d₀).of_le (by simp)).comp contDiff_fst).mul
        (hRcomp.1.sub hf_cd))
    let Tf : Three → ℝ := fun y' => r_f (Finv y')
    have hTf_cd : ContDiff ℝ 2 Tf := hr_cd.comp hFinv_cd
    have hTf_eq : ∀ y, Tf (y + gB y) = (1 - δ y) * f y + δ y * E_ext.R μ y (f y) := fun y => by
      dsimp only [Tf]; rw [hleft y, hr_eq y]
    -- `|Tf| ≤ γ`
    have hTf0 : ∀ y', |Tf y'| ≤ γ := fun y' => by
      set y := Finv y'
      have hy' : y' = y + gB y := (hright y').symm
      rw [hy', hTf_eq y]
      have hd0 := (hδ_pos y).le
      have hd1 := hδ_le1 y
      have hR0 : |E_ext.R μ y (f y)| ≤ γ := (E_ext.R_b0 μ hμ y (f y)).trans hγ_cr
      calc |(1 - δ y) * f y + δ y * E_ext.R μ y (f y)|
          ≤ |(1 - δ y) * f y| + |δ y * E_ext.R μ y (f y)| := abs_add_le _ _
        _ = (1 - δ y) * |f y| + δ y * |E_ext.R μ y (f y)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hd1]), abs_of_nonneg hd0]
        _ ≤ (1 - δ y) * γ + δ y * γ := add_le_add
            (mul_le_mul_of_nonneg_left (hf0 y) (by linarith only [hd1]))
            (mul_le_mul_of_nonneg_left hR0 hd0)
        _ = γ := by ring
    -- `‖fderiv ℝ Tf‖ ≤ 8 * γ`
    have hDδ_n : ∀ y, ‖fderiv ℝ δ y‖ ≤ δ y := fun y => by
      let L₁ : Three →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
      have hfd : fderiv ℝ δ y = deriv (deltaExt E_ext.d₀) y.1 • L₁ :=
        (((deltaExt_contDiff E_ext.d₀).differentiable (by simp) y.1).hasDerivAt.comp_hasFDerivAt y L₁.hasFDerivAt).fderiv
      rw [hfd]
      exact ContinuousLinearMap.opNorm_le_bound _ (hδ_pos y).le fun v => by
        change |deriv (deltaExt E_ext.d₀) y.1 * v.1| ≤ δ y * ‖v‖
        rw [abs_mul, abs_of_nonneg (deltaExt_deriv_nonneg E_ext.d₀ y.1)]
        exact mul_le_mul (deltaExt_deriv_le E_ext.d₀ y.1) (norm_fst_le v) (abs_nonneg _) (hδ_pos y).le
    have hDr_1 : ∀ y, ‖fderiv ℝ r_f y‖ ≤ (1 - δ y) * (8 * γ) + 3 * δ y * γ := fun y => by
      have hd_δ : HasFDerivAt δ (fderiv ℝ δ y) y :=
        ((((deltaExt_contDiff E_ext.d₀).of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞)).comp
          (contDiff_fst (E := ℝ) (F := ℝ × ℝ))).differentiable (by norm_num : ((2 : ℕ) : WithTop ℕ∞) ≠ 0) y).hasFDerivAt
      have hd_Rf : HasFDerivAt (fun z => E_ext.R μ z (f z)) (fderiv ℝ (fun z => E_ext.R μ z (f z)) y) y :=
        (hRcomp.1.differentiable (by norm_num) y).hasFDerivAt
      have hd_f : HasFDerivAt f (fderiv ℝ f y) y := (hf_cd.differentiable (by norm_num) y).hasFDerivAt
      have hd_r : HasFDerivAt r_f
          ((1 - δ y) • fderiv ℝ f y + δ y • fderiv ℝ (fun z => E_ext.R μ z (f z)) y +
            (E_ext.R μ y (f y) - f y) • fderiv ℝ δ y) y := by
        have h := hd_f.add (hd_δ.mul (hd_Rf.sub hd_f))
        refine h.congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro v; simp [sub_eq_add_neg]; ring
      rw [hd_r.fderiv]
      have hd0 := (hδ_pos y).le; have hd1 := hδ_le1 y
      have hRf_diff : |E_ext.R μ y (f y) - f y| ≤ 2 * γ :=
        (abs_sub _ _).trans (add_le_add ((E_ext.R_b0 μ hμ y (f y)).trans hγ_cr) (hf0 y) |>.trans_eq (by ring))
      refine ContinuousLinearMap.opNorm_le_bound _ (by nlinarith only [hd0, hd1, hγ_pos]) fun v => ?_
      change ‖(1 - δ y) • fderiv ℝ f y v + δ y • fderiv ℝ (fun z => E_ext.R μ z (f z)) y v +
        (E_ext.R μ y (f y) - f y) • fderiv ℝ δ y v‖ ≤ ((1 - δ y) * (8 * γ) + 3 * δ y * γ) * ‖v‖
      have t1 : ‖(1 - δ y) • fderiv ℝ f y v‖ ≤ (1 - δ y) * (8 * γ) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hd1])]
        exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (hf1 y) (norm_nonneg v))) (by linarith only [hd1])).trans_eq (by ring)
      have t2 : ‖δ y • fderiv ℝ (fun z => E_ext.R μ z (f z)) y v‖ ≤ δ y * γ * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ_pos y)]
        exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (hRcomp.2.1 y) (norm_nonneg v))) hd0).trans_eq (by ring)
      have t3 : ‖(E_ext.R μ y (f y) - f y) • fderiv ℝ δ y v‖ ≤ 2 * δ y * γ * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hRf_diff ((ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (hDδ_n y) (norm_nonneg v))) (norm_nonneg _)
          (by linarith only [hγ_pos])).trans_eq (by ring)
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        ((add_le_add (add_le_add t1 t2) t3).trans_eq (by ring))
    have hTf1 : ∀ y', ‖fderiv ℝ Tf y'‖ ≤ 8 * γ := fun y' => by
      set y := Finv y'
      have hy' : y' = y + gB y := (hright y').symm
      obtain ⟨u, _, hfd_inv, hnu⟩ := hFinv_d y
      have hcomp : fderiv ℝ Tf (y + gB y) = (fderiv ℝ r_f y).comp u.symm.toContinuousLinearMap := by
        have h1 : HasFDerivAt Finv u.symm.toContinuousLinearMap (y + gB y) := by
          have h := (hFinv_cd.differentiable (by norm_num) (y + gB y)).hasFDerivAt
          rw [hfd_inv] at h; exact h
        have h2 : HasFDerivAt r_f (fderiv ℝ r_f y) (Finv (y + gB y)) := by
          rw [hleft y]; exact (hr_cd.differentiable (by norm_num) y).hasFDerivAt
        exact (h2.comp (y + gB y) h1).fderiv
      rw [hy', hcomp]
      have hdγ : 2 * δ y * γ ≤ 1 / 2 := by nlinarith only [hδ_le1 y, hγ_8, hγ_pos]
      have hnu_lin : ‖u.symm.toContinuousLinearMap‖ ≤ 1 + 4 * δ y * γ := by
        have hgB1 : ‖fderiv ℝ gB y‖ ≤ 2 * δ y * γ := hgB.1 y
        have h1 : 1 - 2 * δ y * γ ≤ 1 - ‖fderiv ℝ gB y‖ := by linarith only [hgB1]
        have h2 : 1 / (1 - ‖fderiv ℝ gB y‖) ≤ 1 / (1 - 2 * δ y * γ) :=
          div_le_div_of_nonneg_left zero_le_one (by linarith only [hdγ]) h1
        have h3 : 1 / (1 - 2 * δ y * γ) ≤ 1 + 4 * δ y * γ := by
          rw [div_le_iff₀ (by linarith only [hdγ])]
          nlinarith only [hdγ, mul_nonneg (hδ_pos y).le hγ_pos.le]
        exact hnu.trans (h2.trans h3)
      have hprod : (1 + 4 * δ y * γ) * ((1 - δ y) * (8 * γ) + 3 * δ y * γ) ≤ 8 * γ := by
        have hδ0 := (hδ_pos y).le; have hδ1 := hδ_le1 y
        have h1 : (1 - δ y) * (8 * γ) + 3 * δ y * γ = 8 * γ - 5 * δ y * γ := by ring
        rw [h1]
        have h2 : (1 + 4 * δ y * γ) * (8 * γ - 5 * δ y * γ) =
            8 * γ - δ y * γ * (5 - 32 * γ + 20 * δ y * γ) := by ring
        rw [h2]
        have h3 : 0 ≤ δ y * γ * (5 - 32 * γ + 20 * δ y * γ) :=
          mul_nonneg (mul_nonneg hδ0 hγ_pos.le) (by nlinarith only [hγ_8, hδ0, hγ_pos])
        linarith only [h3]
      exact ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hγ_pos]) fun v =>
        ((fderiv ℝ r_f y).le_opNorm _).trans
          ((mul_le_mul (hDr_1 y) ((ContinuousLinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right hnu_lin (norm_nonneg v))) (norm_nonneg _)
            (by nlinarith only [hδ_pos y, hδ_le1 y, hγ_pos])).trans
            (by rw [← mul_assoc, mul_comm _ (1 + 4 * δ y * γ)]; exact mul_le_mul_of_nonneg_right hprod (norm_nonneg v)))
    -- Tighter 2nd derivative of `r_f = (1 - δ) * f + δ * R_f` directly!
    have hDr_2_tight : ∀ y, ‖fderiv ℝ (fderiv ℝ r_f) y‖ ≤ (1 - δ y) + (2 * C_δ2 + 20) * δ y * γ := fun y => by
      let g_rf : Three → ℝ := fun z => δ z * (E_ext.R μ z (f z) - f z)
      have hδ_cd : ContDiff ℝ 2 δ := ((deltaExt_contDiff E_ext.d₀).of_le (by simp)).comp contDiff_fst
      have hkR_cd : ContDiff ℝ 2 kR := hRcomp.1.sub hf_cd
      have hL1 : ‖(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) : Three →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_fst_le v
      have hδ_2n : ‖fderiv ℝ (fderiv ℝ δ) y‖ ≤ C_δ2 * δ y := by
        let L₁ : Three →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
        have hfd1 : fderiv ℝ δ = fun z => deriv (deltaExt E_ext.d₀) z.1 • L₁ :=
          funext fun z => (((deltaExt_contDiff E_ext.d₀).differentiable (by simp) z.1).hasDerivAt.comp_hasFDerivAt z L₁.hasFDerivAt).fderiv
        have hd1 : DifferentiableAt ℝ (deriv (deltaExt E_ext.d₀)) y.1 :=
          ((contDiff_infty_iff_deriv.mp (deltaExt_contDiff E_ext.d₀)).2.differentiable (by simp)) y.1
        have hfd2 : fderiv ℝ (fderiv ℝ δ) y = (deriv (deriv (deltaExt E_ext.d₀)) y.1 • L₁).smulRight L₁ := by
          rw [hfd1]; exact (((hd1.hasDerivAt.comp_hasFDerivAt y L₁.hasFDerivAt).smul_const L₁).fderiv)
        rw [hfd2]
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith only [hC_δ2]) (hδ_pos y).le) fun v =>
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (by linarith only [hC_δ2]) (hδ_pos y).le) (norm_nonneg v)) fun w => ?_
        change |deriv (deriv (deltaExt E_ext.d₀)) y.1 * v.1 * w.1| ≤ C_δ2 * δ y * ‖v‖ * ‖w‖
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hδ2 E_ext.d₀ y.1) (norm_fst_le v) (abs_nonneg _)
          (mul_nonneg (by linarith only [hC_δ2]) (hδ_pos y).le))
          (norm_fst_le w) (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by linarith only [hC_δ2]) (hδ_pos y).le) (norm_nonneg v))
      have hfd_r : fderiv ℝ r_f = fun z =>
          (1 - δ z) • fderiv ℝ f z + δ z • fderiv ℝ (fun w => E_ext.R μ w (f w)) z +
          (fderiv ℝ δ z).smulRight (kR z) := funext fun z => by
        have hd := ((hf_cd.differentiable (by norm_num) z).hasFDerivAt).add
          ((hδ_cd.differentiable (by norm_num) z).hasFDerivAt.smul
            (hkR_cd.differentiable (by norm_num) z).hasFDerivAt)
        have hfd := hd.fderiv
        change fderiv ℝ r_f z = _ at hfd
        rw [hfd]
        have hsub : fderiv ℝ kR z = fderiv ℝ (fun w => E_ext.R μ w (f w)) z - fderiv ℝ f z :=
          ((hRcomp.1.differentiable (by norm_num) z).hasFDerivAt.sub
            (hf_cd.differentiable (by norm_num) z).hasFDerivAt).fderiv
        apply ContinuousLinearMap.ext; intro v
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hsub, sub_apply, smul_eq_mul]
        dsimp only [kR]; ring
      have hd_1δ : HasFDerivAt (fun z => 1 - δ z) (-fderiv ℝ δ y) y :=
        (hδ_cd.differentiable (by norm_num) y).hasFDerivAt.const_sub 1
      have hd_t1 := hd_1δ.smul
        ((hf_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
      have hd_t2 := (hδ_cd.differentiable (by norm_num) y).hasFDerivAt.smul
        ((hRcomp.1.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
      have hd_t3 := ((ContinuousLinearMap.smulRightL ℝ Three ℝ).isBoundedBilinearMap.hasFDerivAt
        (fderiv ℝ δ y, kR y)).comp y
        (((hδ_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt.prodMk
          (hkR_cd.differentiable (by norm_num) y).hasFDerivAt)
      have hfd_tot := ((hd_t1.add hd_t2).add hd_t3).fderiv
      change fderiv ℝ (fun z =>
        (1 - δ z) • fderiv ℝ f z + δ z • fderiv ℝ (fun w => E_ext.R μ w (f w)) z +
        (fderiv ℝ δ z).smulRight (kR z)) y = _ at hfd_tot
      rw [hfd_r, hfd_tot]
      have hd0 := (hδ_pos y).le; have hd1 := hδ_le1 y
      have hkR0 : |kR y| ≤ 2 * γ :=
        (abs_sub _ _).trans (add_le_add ((E_ext.R_b0 μ hμ y (f y)).trans hγ_cr) (hf0 y) |>.trans_eq (by ring))
      have hkR1 : ‖fderiv ℝ kR y‖ ≤ 9 * γ := by
        have h := ((hRcomp.1.differentiable (by norm_num) y).hasFDerivAt.sub
          (hf_cd.differentiable (by norm_num) y).hasFDerivAt).fderiv
        change ‖fderiv ℝ kR y‖ ≤ 9 * γ
        have h' : fderiv ℝ kR y = fderiv ℝ (fun z => E_ext.R μ z (f z)) y - fderiv ℝ f y := h
        rw [h']; exact (norm_sub_le _ _).trans (by linarith only [hRcomp.2.1 y, hf1 y])
      have hBnd_nn : 0 ≤ (1 - δ y) + (2 * C_δ2 + 20) * δ y * γ := by
        nlinarith only [hd0, hd1, hC_δ2, hγ_pos, mul_nonneg hd0 hγ_pos.le]
      refine ContinuousLinearMap.opNorm_le_bound _ hBnd_nn fun v =>
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBnd_nn (norm_nonneg v)) fun w => ?_
      have hsimp_vw :
          ((1 - δ y) • fderiv ℝ (fderiv ℝ f) y + (-fderiv ℝ δ y).smulRight (fderiv ℝ f y) +
            (δ y • fderiv ℝ (fderiv ℝ (fun z => E_ext.R μ z (f z))) y +
              (fderiv ℝ δ y).smulRight (fderiv ℝ (fun z => E_ext.R μ z (f z)) y)) +
            ((ContinuousLinearMap.smulRightL ℝ Three ℝ).isBoundedBilinearMap.deriv (fderiv ℝ δ y, kR y)).comp
              ((fderiv ℝ (fderiv ℝ δ) y).prod (fderiv ℝ kR y))) v w =
          (1 - δ y) * fderiv ℝ (fderiv ℝ f) y v w - fderiv ℝ δ y v * fderiv ℝ f y w +
          (δ y * fderiv ℝ (fderiv ℝ (fun z => E_ext.R μ z (f z))) y v w +
            fderiv ℝ δ y v * fderiv ℝ (fun z => E_ext.R μ z (f z)) y w) +
          (fderiv ℝ (fderiv ℝ δ) y v w * kR y + fderiv ℝ δ y w * fderiv ℝ kR y v) := by
        have hsr : ∀ (a : Three →L[ℝ] ℝ) (b : ℝ) (c : Three),
            ContinuousLinearMap.smulRightL ℝ Three ℝ a b c = a c * b := fun _ _ _ => rfl
        simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          IsBoundedBilinearMap.deriv_apply, smul_eq_mul, hsr]
        ring
      change ‖((1 - δ y) • fderiv ℝ (fderiv ℝ f) y + (-fderiv ℝ δ y).smulRight (fderiv ℝ f y) +
            (δ y • fderiv ℝ (fderiv ℝ (fun z => E_ext.R μ z (f z))) y +
              (fderiv ℝ δ y).smulRight (fderiv ℝ (fun z => E_ext.R μ z (f z)) y)) +
            ((ContinuousLinearMap.smulRightL ℝ Three ℝ).isBoundedBilinearMap.deriv (fderiv ℝ δ y, kR y)).comp
              ((fderiv ℝ (fderiv ℝ δ) y).prod (fderiv ℝ kR y))) v w‖ ≤
        ((1 - δ y) + (2 * C_δ2 + 20) * δ y * γ) * ‖v‖ * ‖w‖
      rw [hsimp_vw, Real.norm_eq_abs]
      have hnv := norm_nonneg v; have hnw := norm_nonneg w
      have hb_d1v : |fderiv ℝ δ y v| ≤ δ y * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hDδ_n y) hnv)
      have hb_d1w : |fderiv ℝ δ y w| ≤ δ y * ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right (hDδ_n y) hnw)
      have hb_f2 : |fderiv ℝ (fderiv ℝ f) y v w| ≤ ‖v‖ * ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_of_le_one_left hnv (hf2 y))) hnw)
      have hb_f1w : |fderiv ℝ f y w| ≤ 8 * γ * ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right (hf1 y) hnw)
      have hb_R2 : |fderiv ℝ (fderiv ℝ (fun z => E_ext.R μ z (f z))) y v w| ≤ 2 * γ * ‖v‖ * ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hRcomp.2.2 y) hnv)) hnw)
      have hb_R1w : |fderiv ℝ (fun z => E_ext.R μ z (f z)) y w| ≤ γ * ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right (hRcomp.2.1 y) hnw)
      have hb_d2 : |fderiv ℝ (fderiv ℝ δ) y v w| ≤ C_δ2 * δ y * ‖v‖ * ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hδ_2n hnv)) hnw)
      have hb_kR1v : |fderiv ℝ kR y v| ≤ 9 * γ * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hkR1 hnv)
      calc |(1 - δ y) * fderiv ℝ (fderiv ℝ f) y v w - fderiv ℝ δ y v * fderiv ℝ f y w +
            (δ y * fderiv ℝ (fderiv ℝ (fun z => E_ext.R μ z (f z))) y v w +
              fderiv ℝ δ y v * fderiv ℝ (fun z => E_ext.R μ z (f z)) y w) +
            (fderiv ℝ (fderiv ℝ δ) y v w * kR y + fderiv ℝ δ y w * fderiv ℝ kR y v)|
          ≤ (1 - δ y) * |fderiv ℝ (fderiv ℝ f) y v w| + |fderiv ℝ δ y v| * |fderiv ℝ f y w| +
            (δ y * |fderiv ℝ (fderiv ℝ (fun z => E_ext.R μ z (f z))) y v w| +
              |fderiv ℝ δ y v| * |fderiv ℝ (fun z => E_ext.R μ z (f z)) y w|) +
            (|fderiv ℝ (fderiv ℝ δ) y v w| * |kR y| + |fderiv ℝ δ y w| * |fderiv ℝ kR y v|) := by
              refine (abs_add_le _ _).trans (add_le_add
                ((abs_add_le _ _).trans (add_le_add
                  ((abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg (by linarith only [hd1]), abs_mul]))
                  ((abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hd0, abs_mul]))))
                ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])))
        _ ≤ (1 - δ y) * (‖v‖ * ‖w‖) + (δ y * ‖v‖) * (8 * γ * ‖w‖) +
            (δ y * (2 * γ * ‖v‖ * ‖w‖) + (δ y * ‖v‖) * (γ * ‖w‖)) +
            ((C_δ2 * δ y * ‖v‖ * ‖w‖) * (2 * γ) + (δ y * ‖w‖) * (9 * γ * ‖v‖)) := by
              gcongr
        _ = ((1 - δ y) + (2 * C_δ2 + 20) * δ y * γ) * ‖v‖ * ‖w‖ := by ring
    have hTf2 : ∀ y', ‖fderiv ℝ (fderiv ℝ Tf) y'‖ ≤ 1 := fun y' => by
      set y := Finv y'
      have hy' : y' = y + gB y := (hright y').symm
      obtain ⟨u, hu, hfd_inv, hnu⟩ := hFinv_d y
      let Bf : Three → Three := fun z => z + gB z
      have hBf_cd : ContDiff ℝ 2 Bf := contDiff_id.add hgB_cd
      -- `fderiv ℝ (fderiv ℝ r_f) y v w = fderiv ℝ (fderiv ℝ Tf) (Bf y) (DBf y v) (DBf y w) + fderiv ℝ Tf (Bf y) (D²Bf y v w)`
      have hchain1 : fderiv ℝ r_f = fun z => (fderiv ℝ Tf (Bf z)).comp (fderiv ℝ Bf z) := funext fun z => by
        have hcomp : Tf ∘ Bf = r_f := funext fun w => by dsimp [Tf, Bf]; rw [hleft w]
        rw [← hcomp]
        exact ((hTf_cd.differentiable (by norm_num) (Bf z)).hasFDerivAt.comp z
          (hBf_cd.differentiable (by norm_num) z).hasFDerivAt).fderiv
      have hbl := (ContinuousLinearMap.compL ℝ Three Three ℝ).isBoundedBilinearMap.hasFDerivAt
        (fderiv ℝ Tf (Bf y), fderiv ℝ Bf y)
      have hchain2 := hbl.comp y
        ((((hTf_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) (Bf y)).hasFDerivAt.comp y
          (hBf_cd.differentiable (by norm_num) y).hasFDerivAt).prodMk
        ((hBf_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt)
      have heval : ∀ v w : Three,
          fderiv ℝ (fderiv ℝ Tf) (Bf y) (fderiv ℝ Bf y v) (fderiv ℝ Bf y w) =
            fderiv ℝ (fderiv ℝ r_f) y v w - fderiv ℝ Tf (Bf y) (fderiv ℝ (fderiv ℝ Bf) y v w) := by
        intro v w
        have h := hchain2.fderiv
        change fderiv ℝ (fun z => (fderiv ℝ Tf (Bf z)).comp (fderiv ℝ Bf z)) y = _ at h
        rw [← hchain1] at h
        have happ := congrArg (fun M : Three →L[ℝ] Three →L[ℝ] ℝ => M v w) h
        change fderiv ℝ (fderiv ℝ r_f) y v w =
          fderiv ℝ Tf (Bf y) (fderiv ℝ (fderiv ℝ Bf) y v w) +
          fderiv ℝ (fderiv ℝ Tf) (Bf y) (fderiv ℝ Bf y v) (fderiv ℝ Bf y w) at happ
        linarith only [happ]
      have hD2Bf : ‖fderiv ℝ (fderiv ℝ Bf) y‖ ≤ (C_δ2 + 4) * δ y * γ := by
        have h1 : fderiv ℝ Bf = fun z => ContinuousLinearMap.id ℝ Three + fderiv ℝ gB z :=
          funext fun z => ((hasFDerivAt_id z).add (hgB_cd.differentiable (by norm_num) z).hasFDerivAt).fderiv
        have h2 : fderiv ℝ (fun z => ContinuousLinearMap.id ℝ Three + fderiv ℝ gB z) y =
            fderiv ℝ (fderiv ℝ gB) y :=
          (((hgB_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt.const_add _).fderiv
        rw [h1, h2]; exact hgB.2 y
      have hDBf_u : fderiv ℝ Bf y = u.toContinuousLinearMap := by
        rw [hu]; exact ((hasFDerivAt_id y).add (hgB_cd.differentiable (by norm_num) y).hasFDerivAt).fderiv
      have hdγ : 2 * δ y * γ ≤ 1 / 2 := by nlinarith only [hδ_le1 y, hγ_8, hγ_pos]
      have hnu_lin : ‖u.symm.toContinuousLinearMap‖ ≤ 1 + 4 * δ y * γ := by
        have h1 : 1 - 2 * δ y * γ ≤ 1 - ‖fderiv ℝ gB y‖ := by linarith only [hgB.1 y]
        have h2 : 1 / (1 - ‖fderiv ℝ gB y‖) ≤ 1 / (1 - 2 * δ y * γ) :=
          div_le_div_of_nonneg_left zero_le_one (by linarith only [hdγ]) h1
        have h3 : 1 / (1 - 2 * δ y * γ) ≤ 1 + 4 * δ y * γ := by
          rw [div_le_iff₀ (by linarith only [hdγ])]
          nlinarith only [hdγ, mul_nonneg (hδ_pos y).le hγ_pos.le]
        exact hnu.trans (h2.trans h3)
      have hcoeff : (1 + 4 * δ y * γ) ^ 2 *
          (((1 - δ y) + (2 * C_δ2 + 20) * δ y * γ) + (8 * γ) * ((C_δ2 + 4) * δ y * γ)) ≤ 1 := by
        have hδ0 := (hδ_pos y).le; have hδ1 := hδ_le1 y
        have hdγ_nn : 0 ≤ δ y * γ := mul_nonneg hδ0 hγ_pos.le
        have hsq : (1 + 4 * δ y * γ) ^ 2 ≤ 1 + 12 * δ y * γ := by
          nlinarith only [hdγ, hdγ_nn]
        have hsum : (1 - δ y) + (2 * C_δ2 + 20) * δ y * γ + (8 * γ) * ((C_δ2 + 4) * δ y * γ) ≤
            1 - δ y + (3 * C_δ2 + 24) * δ y * γ := by
          have : 8 * γ * ((C_δ2 + 4) * δ y * γ) ≤ 1 * ((C_δ2 + 4) * δ y * γ) :=
            mul_le_mul_of_nonneg_right hγ_8 (mul_nonneg (mul_nonneg (by linarith only [hC_δ2]) hδ0) hγ_pos.le)
          linarith only [this]
        have hsum_nn : 0 ≤ (1 - δ y) + (2 * C_δ2 + 20) * δ y * γ + (8 * γ) * ((C_δ2 + 4) * δ y * γ) := by
          have h1 : 0 ≤ (2 * C_δ2 + 20) * δ y * γ := mul_nonneg (mul_nonneg (by linarith only [hC_δ2]) hδ0) hγ_pos.le
          have h2 : 0 ≤ (8 * γ) * ((C_δ2 + 4) * δ y * γ) :=
            mul_nonneg (by linarith only [hγ_pos]) (mul_nonneg (mul_nonneg (by linarith only [hC_δ2]) hδ0) hγ_pos.le)
          linarith only [hδ1, h1, h2]
        have hprod1 : (1 + 12 * δ y * γ) * (1 - δ y + (3 * C_δ2 + 24) * δ y * γ) ≤
            1 - δ y + δ y * ((36 + 3 * C_δ2) * γ) := by
          have h12 : 0 ≤ 12 * δ y * γ := by linarith only [hdγ_nn]
          have hC_nn : 0 ≤ (3 * C_δ2 + 24) * γ := mul_nonneg (by linarith only [hC_δ2]) hγ_pos.le
          have hexp : (1 + 12 * δ y * γ) * (1 - δ y + (3 * C_δ2 + 24) * δ y * γ) =
              1 - δ y + δ y * ((36 + 3 * C_δ2) * γ) +
              12 * δ y * γ * (δ y * ((3 * C_δ2 + 24) * γ) - δ y) := by ring
          rw [hexp]
          have hsub_le : (3 * C_δ2 + 24) * γ ≤ 1 := by linarith only [hγ_small, hγ_pos]
          have : δ y * ((3 * C_δ2 + 24) * γ) - δ y ≤ 0 := by nlinarith only [hδ0, hsub_le]
          nlinarith only [h12, this]
        calc (1 + 4 * δ y * γ) ^ 2 * (((1 - δ y) + (2 * C_δ2 + 20) * δ y * γ) + (8 * γ) * ((C_δ2 + 4) * δ y * γ))
            ≤ (1 + 12 * δ y * γ) * (1 - δ y + (3 * C_δ2 + 24) * δ y * γ) :=
              mul_le_mul hsq hsum hsum_nn (by linarith only [hdγ_nn])
          _ ≤ 1 - δ y + δ y * ((36 + 3 * C_δ2) * γ) := hprod1
          _ ≤ 1 := by
              have := mul_le_of_le_one_right hδ0 hγ_small
              linarith only [this]
      rw [hy']
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
        ContinuousLinearMap.opNorm_le_bound _ (by rw [one_mul]; exact norm_nonneg a) fun b => ?_
      rw [one_mul]
      let v := u.symm a; let w := u.symm b
      have ha : fderiv ℝ Bf y v = a := by rw [hDBf_u]; exact u.apply_symm_apply a
      have hb : fderiv ℝ Bf y w = b := by rw [hDBf_u]; exact u.apply_symm_apply b
      change |fderiv ℝ (fderiv ℝ Tf) (Bf y) a b| ≤ ‖a‖ * ‖b‖
      rw [← ha, ← hb, heval v w, ha, hb]
      have hvn : ‖v‖ ≤ (1 + 4 * δ y * γ) * ‖a‖ :=
        (u.symm.toContinuousLinearMap.le_opNorm a).trans (mul_le_mul_of_nonneg_right hnu_lin (norm_nonneg a))
      have hwn : ‖w‖ ≤ (1 + 4 * δ y * γ) * ‖b‖ :=
        (u.symm.toContinuousLinearMap.le_opNorm b).trans (mul_le_mul_of_nonneg_right hnu_lin (norm_nonneg b))
      have h1 : |fderiv ℝ (fderiv ℝ r_f) y v w| ≤ ((1 - δ y) + (2 * C_δ2 + 20) * δ y * γ) * ‖v‖ * ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hDr_2_tight y) (norm_nonneg v)))
          (norm_nonneg w))
      have h2 : |fderiv ℝ Tf (Bf y) (fderiv ℝ (fderiv ℝ Bf) y v w)| ≤ (8 * γ) * ((C_δ2 + 4) * δ y * γ) * ‖v‖ * ‖w‖ :=
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hTf1 (Bf y))
          ((ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right
            ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hD2Bf (norm_nonneg v)))
            (norm_nonneg w))) (norm_nonneg _) (by linarith only [hγ_pos]))).trans_eq (by ring)
      calc |fderiv ℝ (fderiv ℝ r_f) y v w - fderiv ℝ Tf (Bf y) (fderiv ℝ (fderiv ℝ Bf) y v w)|
          ≤ (((1 - δ y) + (2 * C_δ2 + 20) * δ y * γ) + (8 * γ) * ((C_δ2 + 4) * δ y * γ)) * (‖v‖ * ‖w‖) :=
            (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        _ ≤ (((1 - δ y) + (2 * C_δ2 + 20) * δ y * γ) + (8 * γ) * ((C_δ2 + 4) * δ y * γ)) *
            (((1 + 4 * δ y * γ) * ‖a‖) * ((1 + 4 * δ y * γ) * ‖b‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hvn hwn (norm_nonneg _)
              (mul_nonneg (by nlinarith only [hδ_pos y, hγ_pos]) (norm_nonneg a)))
              (by
                have hδ0 := (hδ_pos y).le; have hδ1 := hδ_le1 y
                have h1 : 0 ≤ (2 * C_δ2 + 20) * δ y * γ := mul_nonneg (mul_nonneg (by linarith only [hC_δ2]) hδ0) hγ_pos.le
                have h2 : 0 ≤ (8 * γ) * ((C_δ2 + 4) * δ y * γ) :=
                  mul_nonneg (by linarith only [hγ_pos]) (mul_nonneg (mul_nonneg (by linarith only [hC_δ2]) hδ0) hγ_pos.le)
                linarith only [hδ1, h1, h2])
        _ = ((1 + 4 * δ y * γ) ^ 2 *
              (((1 - δ y) + (2 * C_δ2 + 20) * δ y * γ) + (8 * γ) * ((C_δ2 + 4) * δ y * γ))) * (‖a‖ * ‖b‖) := by ring
        _ ≤ 1 * (‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (norm_nonneg a) (norm_nonneg b))
        _ = ‖a‖ * ‖b‖ := one_mul _
    exact ⟨Finv, Tf, hleft, hright, hTf_eq, hTf_cd, hTf0, hTf1, hTf2⟩
  -- Contraction on `Q_L = {L ≤ y.1 ∧ 0 < y.2.1}`
  have hBinv_pres : ∀ f : Three → ℝ, ∀ Finv : Three → Three,
      (∀ y', Finv y' + δ (Finv y') • E_ext.B μ (Finv y') (f (Finv y')) = y') →
      ∀ L : ℝ, ∀ y', L ≤ y'.1 → 0 < y'.2.1 → L ≤ (Finv y').1 ∧ 0 < (Finv y').2.1 := by
    intro f Finv hright L y' hL hE
    set y := Finv y'
    have h1 := congrArg Prod.fst (hright y')
    have h2 := congrArg (fun t : Three => t.2.1) (hright y')
    change y.1 + δ y * (E_ext.B μ y (f y)).1 = y'.1 at h1
    change y.2.1 + δ y * (E_ext.B μ y (f y)).2.1 = y'.2.1 at h2
    have hyE : 0 < y.2.1 := (E_ext.B_E_sign μ hμ y (f y)).1.mp (by linarith only [h2, hE])
    have hBneg : (E_ext.B μ y (f y)).1 ≤ 0 := E_ext.B_lam_neg μ hμ y (f y) hyE.le
    exact ⟨by nlinarith only [h1, hL, hδ_pos y, hBneg], hyE⟩
  have hcontr : ∀ (f₁ f₂ : Three → ℝ) (Finv₁ Finv₂ : Three → Three) (Tf₁ Tf₂ : Three → ℝ),
      GoodClass γ f₁ → GoodClass γ f₂ →
      (∀ y, Finv₁ (y + δ y • E_ext.B μ y (f₁ y)) = y) →
      (∀ y', Finv₁ y' + δ (Finv₁ y') • E_ext.B μ (Finv₁ y') (f₁ (Finv₁ y')) = y') →
      (∀ y, Finv₂ (y + δ y • E_ext.B μ y (f₂ y)) = y) →
      (∀ y', Finv₂ y' + δ (Finv₂ y') • E_ext.B μ (Finv₂ y') (f₂ (Finv₂ y')) = y') →
      (∀ y, Tf₁ (y + δ y • E_ext.B μ y (f₁ y)) = (1 - δ y) * f₁ y + δ y * E_ext.R μ y (f₁ y)) →
      (∀ y, Tf₂ (y + δ y • E_ext.B μ y (f₂ y)) = (1 - δ y) * f₂ y + δ y * E_ext.R μ y (f₂ y)) →
      GoodClass γ Tf₁ →
      ∀ (L M : ℝ), 0 ≤ M →
      (∀ y, L ≤ y.1 → 0 < y.2.1 → |f₁ y - f₂ y| ≤ M) →
      ∀ y', L ≤ y'.1 → 0 < y'.2.1 →
        |Tf₁ y' - Tf₂ y'| ≤ (1 - deltaExt E_ext.d₀ L / 2) * M := by
    intro f₁ f₂ Finv₁ Finv₂ Tf₁ Tf₂ _ _ _ _ _ hr2 hT1 hT2 hG1 L M hM hbd y' hL hE
    set y₂ := Finv₂ y'
    have ⟨hy2L, hy2E⟩ := hBinv_pres f₂ Finv₂ hr2 L y' hL hE
    have hy'_eq : y' = y₂ + δ y₂ • E_ext.B μ y₂ (f₂ y₂) := (hr2 y').symm
    let z₁ := y₂ + δ y₂ • E_ext.B μ y₂ (f₁ y₂)
    have hsp : Tf₁ y' - Tf₂ y' = (Tf₁ y' - Tf₁ z₁) + (Tf₁ z₁ - Tf₂ y') := by ring
    rw [hsp]
    have hlip_Tf1 : |Tf₁ y' - Tf₁ z₁| ≤ (8 * γ) * ‖y' - z₁‖ :=
      convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w _ => (hG1.1.differentiable (by norm_num) w).hasFDerivAt.hasFDerivWithinAt)
        (fun w _ => hG1.2.2.1 w) (mem_univ z₁) (mem_univ y')
    have hB_diff : ‖y' - z₁‖ ≤ δ y₂ * γ * |f₁ y₂ - f₂ y₂| := by
      have : y' - z₁ = δ y₂ • (E_ext.B μ y₂ (f₂ y₂) - E_ext.B μ y₂ (f₁ y₂)) := by
        rw [hy'_eq]; dsimp only [z₁]; rw [smul_sub]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (hδ_pos y₂)]
      have hl : ‖E_ext.B μ y₂ (f₂ y₂) - E_ext.B μ y₂ (f₁ y₂)‖ ≤ γ * |f₂ y₂ - f₁ y₂| :=
        convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f' := fun t => (fderiv ℝ (fun q : Three × ℝ => E_ext.B μ q.1 q.2) (y₂, t)).comp
            ((0 : ℝ →L[ℝ] Three).prod (ContinuousLinearMap.id ℝ ℝ)))
          (fun t _ => ((hB_cd.differentiable (by norm_num) (y₂, t)).hasFDerivAt.comp t
            ((hasFDerivAt_const y₂ t).prodMk (hasFDerivAt_id t))).hasFDerivWithinAt)
          (fun t _ => ContinuousLinearMap.opNorm_le_bound _ hγ_pos.le fun s =>
            ((fderiv ℝ (fun q : Three × ℝ => E_ext.B μ q.1 q.2) (y₂, t)).le_opNorm ((0 : Three), s)).trans
              (mul_le_mul ((E_ext.B_b1 μ hμ y₂ t).trans hγ_cb)
                (max_le (by simp only [norm_zero]; exact norm_nonneg s) le_rfl)
                (norm_nonneg _) hγ_pos.le))
          (mem_univ (f₁ y₂)) (mem_univ (f₂ y₂))
      rw [abs_sub_comm] at hl
      exact (mul_le_mul_of_nonneg_left hl (hδ_pos y₂).le).trans_eq (by ring)
    have hR_diff : |E_ext.R μ y₂ (f₁ y₂) - E_ext.R μ y₂ (f₂ y₂)| ≤ γ * |f₁ y₂ - f₂ y₂| :=
      convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f' := fun t => (fderiv ℝ (fun q : Three × ℝ => E_ext.R μ q.1 q.2) (y₂, t)).comp
          ((0 : ℝ →L[ℝ] Three).prod (ContinuousLinearMap.id ℝ ℝ)))
        (fun t _ => ((hR_cd.differentiable (by norm_num) (y₂, t)).hasFDerivAt.comp t
          ((hasFDerivAt_const y₂ t).prodMk (hasFDerivAt_id t))).hasFDerivWithinAt)
        (fun t _ => ContinuousLinearMap.opNorm_le_bound _ hγ_pos.le fun s =>
          ((fderiv ℝ (fun q : Three × ℝ => E_ext.R μ q.1 q.2) (y₂, t)).le_opNorm ((0 : Three), s)).trans
            (mul_le_mul ((E_ext.R_b1 μ hμ y₂ t).trans hγ_cr)
              (max_le (by simp only [norm_zero]; exact norm_nonneg s) le_rfl)
              (norm_nonneg _) hγ_pos.le))
        (mem_univ (f₂ y₂)) (mem_univ (f₁ y₂))
    have ht1 : |Tf₁ y' - Tf₁ z₁| ≤ 8 * δ y₂ * γ ^ 2 * |f₁ y₂ - f₂ y₂| :=
      hlip_Tf1.trans ((mul_le_mul_of_nonneg_left hB_diff (by linarith only [hγ_pos])).trans_eq (by ring))
    have ht2 : |Tf₁ z₁ - Tf₂ y'| ≤ (1 - δ y₂ + δ y₂ * γ) * |f₁ y₂ - f₂ y₂| := by
      rw [hT1 y₂, hy'_eq, hT2 y₂]
      have : ((1 - δ y₂) * f₁ y₂ + δ y₂ * E_ext.R μ y₂ (f₁ y₂)) -
          ((1 - δ y₂) * f₂ y₂ + δ y₂ * E_ext.R μ y₂ (f₂ y₂)) =
          (1 - δ y₂) * (f₁ y₂ - f₂ y₂) + δ y₂ * (E_ext.R μ y₂ (f₁ y₂) - E_ext.R μ y₂ (f₂ y₂)) := by ring
      rw [this]
      calc |(1 - δ y₂) * (f₁ y₂ - f₂ y₂) + δ y₂ * (E_ext.R μ y₂ (f₁ y₂) - E_ext.R μ y₂ (f₂ y₂))|
          ≤ |(1 - δ y₂) * (f₁ y₂ - f₂ y₂)| + |δ y₂ * (E_ext.R μ y₂ (f₁ y₂) - E_ext.R μ y₂ (f₂ y₂))| := abs_add_le _ _
        _ = (1 - δ y₂) * |f₁ y₂ - f₂ y₂| + δ y₂ * |E_ext.R μ y₂ (f₁ y₂) - E_ext.R μ y₂ (f₂ y₂)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hδ_le1 y₂]), abs_of_pos (hδ_pos y₂)]
        _ ≤ (1 - δ y₂) * |f₁ y₂ - f₂ y₂| + δ y₂ * (γ * |f₁ y₂ - f₂ y₂|) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hR_diff (hδ_pos y₂).le)
        _ = (1 - δ y₂ + δ y₂ * γ) * |f₁ y₂ - f₂ y₂| := by ring
    have hcoeff : 1 - δ y₂ + δ y₂ * γ + 8 * δ y₂ * γ ^ 2 ≤ 1 - deltaExt E_ext.d₀ L / 2 := by
      have hmono : deltaExt E_ext.d₀ L ≤ δ y₂ := deltaExt_monotone E_ext.d₀ hy2L
      have hsmall : γ + 8 * γ ^ 2 ≤ 1 / 2 := by nlinarith only [hγ_pos, hγ_8]
      nlinarith only [hmono, hsmall, hδ_pos y₂]
    calc |(Tf₁ y' - Tf₁ z₁) + (Tf₁ z₁ - Tf₂ y')|
        ≤ (1 - δ y₂ + δ y₂ * γ + 8 * δ y₂ * γ ^ 2) * |f₁ y₂ - f₂ y₂| :=
          (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
      _ ≤ (1 - deltaExt E_ext.d₀ L / 2) * M :=
          mul_le_mul hcoeff (hbd y₂ hy2L hy2E) (abs_nonneg _)
            (by linarith only [deltaExt_le E_ext.hd₀ L, E_ext.d₀_le_half])
  -- Iterate starting from `f_0 y = θbar(y.2.1, y.2.2)`
  let f0 : Three → ℝ := fun y => E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ) (y.2.1, y.2.2)
  have hf0_good : GoodClass γ f0 := by
    let Lp : Three →L[ℝ] Plane := ContinuousLinearMap.snd ℝ ℝ Plane
    have hLp_n : ‖Lp‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact norm_snd_le v
    have hθ_cd : ContDiff ℝ 2 (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ)) :=
      (E_ext.θbar_cdb μ hμ).contDiff.of_le (by norm_num)
    have hfd1 : ∀ y, fderiv ℝ f0 y = (fderiv ℝ (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ)) (Lp y)).comp Lp := fun y =>
      ((hθ_cd.differentiable (by norm_num) (Lp y)).hasFDerivAt.comp y Lp.hasFDerivAt).fderiv
    refine ⟨hθ_cd.comp Lp.contDiff,
      fun y => (E_ext.θbar_b0 μ hμ (Lp y)).trans hγ_θ,
      fun y => ?_,
      fun y => ?_⟩
    · rw [hfd1 y]
      exact ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hγ_pos]) fun v =>
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((E_ext.θbar_b1 μ hμ (Lp y)).trans hγ_θ)
          ((Lp.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hLp_n (norm_nonneg v)).trans_eq (one_mul _)))
          (norm_nonneg _) hγ_pos.le)).trans (mul_le_mul_of_nonneg_right (by linarith only [hγ_pos]) (norm_nonneg v))
    · rw [show fderiv ℝ f0 = fun z => (fderiv ℝ (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ)) (Lp z)).comp Lp from funext hfd1]
      have hfd2 : fderiv ℝ (fun z => (fderiv ℝ (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ)) (Lp z)).comp Lp) y =
          ((ContinuousLinearMap.compL ℝ Three Plane ℝ).flip Lp).comp
            ((fderiv ℝ (fderiv ℝ (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ))) (Lp y)).comp Lp) :=
        (((ContinuousLinearMap.compL ℝ Three Plane ℝ).flip Lp).hasFDerivAt.comp y
          (((hθ_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) (Lp y)).hasFDerivAt.comp y
            Lp.hasFDerivAt)).fderiv
      rw [hfd2]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
        ContinuousLinearMap.opNorm_le_bound _ (by rw [one_mul]; exact norm_nonneg v) fun w => ?_
      rw [one_mul]
      change |fderiv ℝ (fderiv ℝ (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ))) (Lp y) (Lp v) (Lp w)| ≤ ‖v‖ * ‖w‖
      have hv := (Lp.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hLp_n (norm_nonneg v)).trans_eq (one_mul _))
      have hw := (Lp.le_opNorm w).trans ((mul_le_mul_of_nonneg_right hLp_n (norm_nonneg w)).trans_eq (one_mul _))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul ((E_ext.θbar_b2 μ hμ (Lp y)).trans (hγ_θ.trans (by linarith only [hγ_8, hγ_pos])))
            hv (norm_nonneg _) zero_le_one))
          hw (norm_nonneg _) (by rw [one_mul]; exact norm_nonneg v) |>.trans_eq (by ring))
  -- Build the sequence `fseq : ℕ → Three → ℝ`
  let seqF : ℕ → {f : Three → ℝ // GoodClass γ f} :=
    Nat.rec ⟨f0, hf0_good⟩ fun _ s =>
      let h := hstep s.1 s.2
      ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.2.2⟩
  let fseq : ℕ → Three → ℝ := fun n => (seqF n).1
  have hgood : ∀ n, GoodClass γ (fseq n) := fun n => (seqF n).2
  have hstep_n : ∀ n, ∃ Finv : Three → Three,
      (∀ y, Finv (y + δ y • E_ext.B μ y (fseq n y)) = y) ∧
      (∀ y', Finv y' + δ (Finv y') • E_ext.B μ (Finv y') (fseq n (Finv y')) = y') ∧
      (∀ y, fseq (n + 1) (y + δ y • E_ext.B μ y (fseq n y)) =
        (1 - δ y) * fseq n y + δ y * E_ext.R μ y (fseq n y)) := fun n => by
    have h := hstep (seqF n).1 (seqF n).2
    refine ⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1,
      h.choose_spec.choose_spec.2.2.1⟩
  -- Geometric convergence on every `Q_L`
  have hgeom_diff : ∀ L : ℝ, ∀ n : ℕ, ∀ y, L ≤ y.1 → 0 < y.2.1 →
      |fseq (n + 1) y - fseq n y| ≤ (1 - deltaExt E_ext.d₀ L / 2) ^ n * (2 * γ) := by
    intro L n
    induction n with
    | zero =>
      intro y _ _
      simp only [pow_zero, one_mul]
      exact (abs_sub _ _).trans ((add_le_add ((hgood 1).2.1 y) ((hgood 0).2.1 y)).trans_eq (by ring))
    | succ n ih =>
      intro y hL hE
      obtain ⟨Finv1, hl1, hr1, hT1⟩ := hstep_n (n + 1)
      obtain ⟨Finv0, hl0, hr0, hT0⟩ := hstep_n n
      have hq_nn : 0 ≤ (1 - deltaExt E_ext.d₀ L / 2) ^ n * (2 * γ) :=
        mul_nonneg (pow_nonneg (by linarith only [deltaExt_le E_ext.hd₀ L, E_ext.d₀_le_half]) n)
          (by linarith only [hγ_pos])
      exact (hcontr (fseq (n + 1)) (fseq n) Finv1 Finv0 (fseq (n + 2)) (fseq (n + 1))
        (hgood (n + 1)) (hgood n) hl1 hr1 hl0 hr0 hT1 hT0 (hgood (n + 2))
        L ((1 - deltaExt E_ext.d₀ L / 2) ^ n * (2 * γ)) hq_nn ih y hL hE).trans_eq (by ring)
  -- Uniform Cauchy on `Q_L`
  have hcauchy_Q : ∀ L : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∀ y, L ≤ y.1 → 0 < y.2.1 → |fseq m y - fseq n y| ≤ ε := by
    intro L ε hε
    let q : ℝ := 1 - deltaExt E_ext.d₀ L / 2
    have hq0 : 0 ≤ q := by dsimp [q]; linarith only [deltaExt_le E_ext.hd₀ L, E_ext.d₀_le_half]
    have hq1 : q < 1 := by dsimp [q]; linarith only [deltaExt_pos E_ext.d₀ L]
    have htend : Tendsto (fun n : ℕ => q ^ n * (4 * γ / deltaExt E_ext.d₀ L)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (4 * γ / deltaExt E_ext.d₀ L)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    have htail : ∀ N' k : ℕ, ∀ y, L ≤ y.1 → 0 < y.2.1 →
        |fseq (N' + k) y - fseq N' y| ≤ q ^ N' * (4 * γ / deltaExt E_ext.d₀ L) := by
      intro N' k y hL hE
      have hsum : ∀ k : ℕ, |fseq (N' + k) y - fseq N' y| ≤
          ∑ i ∈ Finset.range k, q ^ (N' + i) * (2 * γ) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          calc |fseq (N' + (k + 1)) y - fseq N' y|
              ≤ |fseq (N' + k + 1) y - fseq (N' + k) y| + |fseq (N' + k) y - fseq N' y| := by
                have := abs_add_le (fseq (N' + k + 1) y - fseq (N' + k) y) (fseq (N' + k) y - fseq N' y)
                rwa [sub_add_sub_cancel] at this
            _ ≤ q ^ (N' + k) * (2 * γ) + ∑ i ∈ Finset.range k, q ^ (N' + i) * (2 * γ) :=
                add_le_add (hgeom_diff L (N' + k) y hL hE) ih
            _ = ∑ i ∈ Finset.range (k + 1), q ^ (N' + i) * (2 * γ) := by
                rw [Finset.sum_range_succ, add_comm]
      have hgeo : ∑ i ∈ Finset.range k, q ^ (N' + i) * (2 * γ) ≤ q ^ N' * (4 * γ / deltaExt E_ext.d₀ L) := by
        have heq : ∑ i ∈ Finset.range k, q ^ (N' + i) * (2 * γ) =
            (q ^ N' * (2 * γ)) * ∑ i ∈ Finset.range k, q ^ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
        rw [heq, geom_sum_eq hq1.ne]
        have hbd : (q ^ k - 1) / (q - 1) ≤ 1 / (1 - q) := by
          have h1 : (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) := by
            rw [← neg_div_neg_eq]; congr 1 <;> ring
          rw [h1]; exact div_le_div_of_nonneg_right (by linarith only [pow_nonneg hq0 k]) (by linarith only [hq1])
        have hinv : 1 / (1 - q) = 2 / deltaExt E_ext.d₀ L := by
          dsimp [q]; field_simp [(deltaExt_pos E_ext.d₀ L).ne']; ring
        exact (mul_le_mul_of_nonneg_left (hbd.trans_eq hinv) (mul_nonneg (pow_nonneg hq0 N') (by linarith only [hγ_pos]))).trans_eq (by ring)
      exact (hsum k).trans hgeo
    refine ⟨N, fun m hm n hn y hL hE => ?_⟩
    have hNb := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hq0 N)
      (div_nonneg (by linarith only [hγ_pos]) (deltaExt_pos E_ext.d₀ L).le))] at hNb
    by_cases hmn : n ≤ m
    · have := htail n (m - n) y hL hE
      rw [Nat.add_sub_of_le hmn] at this
      have hqm : q ^ n ≤ q ^ N := pow_le_pow_of_le_one hq0 hq1.le hn
      exact this.trans ((mul_le_mul_of_nonneg_right hqm
        (div_nonneg (by linarith only [hγ_pos]) (deltaExt_pos E_ext.d₀ L).le)).trans hNb.le)
    · have hnm : m ≤ n := le_of_not_ge hmn
      have := htail m (n - m) y hL hE
      rw [Nat.add_sub_of_le hnm, abs_sub_comm] at this
      have hqm : q ^ m ≤ q ^ N := pow_le_pow_of_le_one hq0 hq1.le hm
      exact this.trans ((mul_le_mul_of_nonneg_right hqm
        (div_nonneg (by linarith only [hγ_pos]) (deltaExt_pos E_ext.d₀ L).le)).trans hNb.le)
  -- Define pointwise limit `ϑ` on `{0 < y.2.1}`
  have hpt_cauchy : ∀ y : Three, 0 < y.2.1 → CauchySeq (fun n => fseq n y) := fun y hE =>
    Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := hcauchy_Q y.1 (ε / 2) (half_pos hε)
      exact ⟨N, fun m hm n hn => by rw [Real.dist_eq]; exact (hN m hm n hn y le_rfl hE).trans_lt (half_lt_self hε)⟩
  let ϑ : Three → ℝ := fun y =>
    if hE : 0 < y.2.1 then (cauchySeq_tendsto_of_complete (hpt_cauchy y hE)).choose else 0
  have hϑ_tend : ∀ y, 0 < y.2.1 → Tendsto (fun n => fseq n y) atTop (𝓝 (ϑ y)) := fun y hE => by
    simp only [ϑ, hE, ↓reduceDIte]
    exact (cauchySeq_tendsto_of_complete (hpt_cauchy y hE)).choose_spec
  have hϑ_unif : ∀ L : ℝ, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ y, L ≤ y.1 → 0 < y.2.1 →
      |fseq n y - ϑ y| ≤ ε := fun L ε hε => by
    obtain ⟨N, hN⟩ := hcauchy_Q L ε hε
    refine ⟨N, fun n hn y hL hE => ?_⟩
    exact le_of_tendsto (tendsto_const_nhds.sub (hϑ_tend y hE)).abs
      (eventually_atTop.mpr ⟨N, fun m hm => hN n hn m hm y hL hE⟩)
  -- `C^{1,1}` regularity via `contDiffOn_one_of_uniform_lip_quadrant` on every `Ioi L × (0, ∞) × ℝ`
  have hfn_lip : ∀ n x y, ‖fderiv ℝ (fseq n) x - fderiv ℝ (fseq n) y‖ ≤ ‖x - y‖ := fun n x y => by
    simpa only [one_mul] using
      convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ => (((hgood n).1.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable
          (by norm_num) z).hasFDerivAt.hasFDerivWithinAt)
        (fun z _ => (hgood n).2.2.2 z) (mem_univ y) (mem_univ x)
  have hreg_L : ∀ L : ℝ,
      ContDiffOn ℝ 1 ϑ (Ioi L ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      (∀ x ∈ Ioi L ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)),
        ∀ y ∈ Ioi L ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)),
        ‖fderiv ℝ ϑ x - fderiv ℝ ϑ y‖ ≤ ‖x - y‖) ∧
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ Ioi L ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)),
        ‖fderiv ℝ (fseq n) x - fderiv ℝ ϑ x‖ ≤ ε) := fun L => by
    simpa only [one_mul] using contDiffOn_one_of_uniform_lip_quadrant zero_lt_one
      (fun n x _ => (hgood n).1.differentiable (by norm_num) x)
      (fun ε hε => by
        obtain ⟨N, hN⟩ := hϑ_unif L ε hε
        exact ⟨N, fun n hn x hx => hN n hn x hx.1.le hx.2.1⟩)
      (fun n x _ y _ => by simpa only [one_mul] using hfn_lip n x y)
  have hϑ_cd : ContDiffOn ℝ 1 ϑ (univ ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) := fun y hy => by
    have hmem : y ∈ Ioi (y.1 - 1) ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := ⟨by change y.1 - 1 < y.1; linarith, hy.2.1, trivial⟩
    have hopen : IsOpen (Ioi (y.1 - 1) ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) :=
      isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_univ)
    exact ((hreg_L (y.1 - 1)).1.contDiffAt (hopen.mem_nhds hmem)).contDiffWithinAt
  have hϑ_0 : ∀ y, 0 < y.2.1 → |ϑ y| ≤ γ := fun y hE =>
    le_of_tendsto (hϑ_tend y hE).abs (Eventually.of_forall fun n => (hgood n).2.1 y)
  have hϑ_1 : ∀ y, 0 < y.2.1 → ‖fderiv ℝ ϑ y‖ ≤ 8 * γ := fun y hE => by
    have ht : Tendsto (fun n => fderiv ℝ (fseq n) y) atTop (𝓝 (fderiv ℝ ϑ y)) :=
      Metric.tendsto_atTop.mpr fun ε hε => by
        obtain ⟨N, hN⟩ := (hreg_L (y.1 - 1)).2.2 (ε / 2) (half_pos hε)
        exact ⟨N, fun n hn => by
          rw [dist_eq_norm]
          exact (hN n hn y ⟨by change y.1 - 1 < y.1; linarith, hE, trivial⟩).trans_lt (half_lt_self hε)⟩
    exact le_of_tendsto ht.norm (Eventually.of_forall fun n => (hgood n).2.2.1 y)
  have hϑ_lip : ∀ y z, 0 < y.2.1 → 0 < z.2.1 → ‖fderiv ℝ ϑ y - fderiv ℝ ϑ z‖ ≤ ‖y - z‖ :=
    fun y z hy hz => (hreg_L (min y.1 z.1 - 1)).2.1
      y ⟨by change min y.1 z.1 - 1 < y.1; linarith [min_le_left y.1 z.1], hy, trivial⟩
      z ⟨by change min y.1 z.1 - 1 < z.1; linarith [min_le_right y.1 z.1], hz, trivial⟩
  -- Exact graph invariance on `{0 < y.2.1}`
  have hinv : ∀ y, 0 < y.2.1 →
      ϑ (y + δ y • E_ext.B μ y (ϑ y)) = (1 - δ y) * ϑ y + δ y * E_ext.R μ y (ϑ y) := by
    intro y hE
    let y' := y + δ y • E_ext.B μ y (ϑ y)
    have hy'E : 0 < y'.2.1 := (E_ext.B_E_sign μ hμ y (ϑ y)).1.mpr hE
    have hL : min y.1 y'.1 - 1 ≤ y'.1 := by linarith [min_le_right y.1 y'.1]
    have hlim_rhs : Tendsto (fun n => (1 - δ y) * fseq n y + δ y * E_ext.R μ y (fseq n y)) atTop
        (𝓝 ((1 - δ y) * ϑ y + δ y * E_ext.R μ y (ϑ y))) :=
      (tendsto_const_nhds.mul (hϑ_tend y hE)).add
        (tendsto_const_nhds.mul ((hR_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp (hϑ_tend y hE)))
    have hlim_lhs : Tendsto (fun n => fseq (n + 1) (y + δ y • E_ext.B μ y (fseq n y))) atTop (𝓝 (ϑ y')) := by
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      obtain ⟨N1, hN1⟩ := hϑ_unif (min y.1 y'.1 - 1) (ε / 2) (half_pos hε)
      have hy_t : Tendsto (fun n => y + δ y • E_ext.B μ y (fseq n y)) atTop (𝓝 y') :=
        tendsto_const_nhds.add (tendsto_const_nhds.smul
          ((hB_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp (hϑ_tend y hE)))
      have hopen : IsOpen (Ioi (min y.1 y'.1 - 1) ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) :=
        isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_univ)
      have hev1 : ∀ᶠ n in atTop, y + δ y • E_ext.B μ y (fseq n y) ∈
          Ioi (min y.1 y'.1 - 1) ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
        hy_t.eventually (hopen.mem_nhds ⟨by change min y.1 y'.1 - 1 < y'.1; linarith [min_le_right y.1 y'.1], hy'E, trivial⟩)
      have hϑ_c : Tendsto (fun n => ϑ (y + δ y • E_ext.B μ y (fseq n y))) atTop (𝓝 (ϑ y')) :=
        (hϑ_cd.continuousOn.continuousAt
          ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, hy'E, trivial⟩)).tendsto.comp hy_t
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hϑ_c (ε / 2) (half_pos hε)
      obtain ⟨N3, hN3⟩ := eventually_atTop.mp hev1
      refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
      have h1 : N1 ≤ n + 1 := by omega
      have h2 : N2 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
      have h3 : N3 ≤ n := (le_max_right _ _).trans hn
      have hm := hN3 n h3
      rw [Real.dist_eq]
      calc |fseq (n + 1) (y + δ y • E_ext.B μ y (fseq n y)) - ϑ y'|
          ≤ |fseq (n + 1) (y + δ y • E_ext.B μ y (fseq n y)) - ϑ (y + δ y • E_ext.B μ y (fseq n y))| +
            |ϑ (y + δ y • E_ext.B μ y (fseq n y)) - ϑ y'| := by
              have := abs_add_le (fseq (n + 1) (y + δ y • E_ext.B μ y (fseq n y)) - ϑ (y + δ y • E_ext.B μ y (fseq n y)))
                (ϑ (y + δ y • E_ext.B μ y (fseq n y)) - ϑ y')
              rwa [sub_add_sub_cancel] at this
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hN1 (n + 1) h1 _ hm.1.le hm.2.1)
            (by simpa [Real.dist_eq] using hN2 n h2)
        _ = ε := add_halves ε
    have hseq_eq : ∀ n, fseq (n + 1) (y + δ y • E_ext.B μ y (fseq n y)) =
        (1 - δ y) * fseq n y + δ y * E_ext.R μ y (fseq n y) := fun n => by
      obtain ⟨_, _, _, hT⟩ := hstep_n n; exact hT y
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n => (hseq_eq n).symm)
  -- Supersolution bound `|ϑ y - f0 y| ≤ K_sup * exp y.1` on `{y.1 ≤ log d₀ ∧ y.2.1 ∈ (0, 1]}`
  let K_sup : ℝ := max (4 * γ / E_ext.d₀) (4 * E_ext.C_def)
  have hK_sup_pos : 0 < K_sup := lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hγ_pos) E_ext.hd₀) (le_max_left _ _)
  have hsup_step : ∀ y, y.1 ≤ Real.log E_ext.d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
      let y' := y + δ y • E_ext.B μ y (ϑ y)
      |ϑ y - f0 y| ≤ K_sup * Real.exp y.1 → |ϑ y' - f0 y'| ≤ K_sup * Real.exp y'.1 := by
    intro y hlam hE y' hprev
    have hδ_eq : δ y = Real.exp y.1 := deltaExt_eq_exp hlam
    have hδ0 := (hδ_pos y).le; have hδ1 := hδ_le1 y
    let z0 := y + δ y • E_ext.B μ y (f0 y)
    have hsp : ϑ y' - f0 y' =
        (1 - δ y) * (ϑ y - f0 y) +
        δ y * (E_ext.R μ y (ϑ y) - E_ext.R μ y (f0 y)) +
        (f0 z0 - f0 y') +
        (((1 - δ y) * f0 y + δ y * E_ext.R μ y (f0 y)) - f0 z0) := by
      have hi := hinv y hE.1
      change ϑ y' = _ at hi
      rw [hi]; ring
    have hR_d : |E_ext.R μ y (ϑ y) - E_ext.R μ y (f0 y)| ≤ γ * |ϑ y - f0 y| :=
      convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f' := fun t => (fderiv ℝ (fun q : Three × ℝ => E_ext.R μ q.1 q.2) (y, t)).comp
          ((0 : ℝ →L[ℝ] Three).prod (ContinuousLinearMap.id ℝ ℝ)))
        (fun t _ => ((hR_cd.differentiable (by norm_num) (y, t)).hasFDerivAt.comp t
          ((hasFDerivAt_const y t).prodMk (hasFDerivAt_id t))).hasFDerivWithinAt)
        (fun t _ => ContinuousLinearMap.opNorm_le_bound _ hγ_pos.le fun s =>
          ((fderiv ℝ (fun q : Three × ℝ => E_ext.R μ q.1 q.2) (y, t)).le_opNorm ((0 : Three), s)).trans
            (mul_le_mul ((E_ext.R_b1 μ hμ y t).trans hγ_cr)
              (max_le (by simp only [norm_zero]; exact norm_nonneg s) le_rfl) (norm_nonneg _) hγ_pos.le))
        (mem_univ (f0 y)) (mem_univ (ϑ y))
    have hB_d : ‖z0 - y'‖ ≤ δ y * γ * |ϑ y - f0 y| := by
      have : z0 - y' = δ y • (E_ext.B μ y (f0 y) - E_ext.B μ y (ϑ y)) := by
        dsimp only [z0, y']; rw [smul_sub]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (hδ_pos y)]
      have hl : ‖E_ext.B μ y (f0 y) - E_ext.B μ y (ϑ y)‖ ≤ γ * |f0 y - ϑ y| :=
        convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f' := fun t => (fderiv ℝ (fun q : Three × ℝ => E_ext.B μ q.1 q.2) (y, t)).comp
            ((0 : ℝ →L[ℝ] Three).prod (ContinuousLinearMap.id ℝ ℝ)))
          (fun t _ => ((hB_cd.differentiable (by norm_num) (y, t)).hasFDerivAt.comp t
            ((hasFDerivAt_const y t).prodMk (hasFDerivAt_id t))).hasFDerivWithinAt)
          (fun t _ => ContinuousLinearMap.opNorm_le_bound _ hγ_pos.le fun s =>
            ((fderiv ℝ (fun q : Three × ℝ => E_ext.B μ q.1 q.2) (y, t)).le_opNorm ((0 : Three), s)).trans
              (mul_le_mul ((E_ext.B_b1 μ hμ y t).trans hγ_cb)
                (max_le (by simp only [norm_zero]; exact norm_nonneg s) le_rfl) (norm_nonneg _) hγ_pos.le))
          (mem_univ (ϑ y)) (mem_univ (f0 y))
      rw [abs_sub_comm] at hl
      exact (mul_le_mul_of_nonneg_left hl hδ0).trans_eq (by ring)
    have hf0_d : |f0 z0 - f0 y'| ≤ γ * ‖z0 - y'‖ :=
      convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w _ => (hf0_good.1.differentiable (by norm_num) w).hasFDerivAt.hasFDerivWithinAt)
        (fun w _ => by
          let Lp : Three →L[ℝ] Plane := ContinuousLinearMap.snd ℝ ℝ Plane
          have hfd := (((E_ext.θbar_cdb μ hμ).contDiff.of_le (by norm_num) : ContDiff ℝ 2 _).differentiable
            (by norm_num) (Lp w)).hasFDerivAt.comp w Lp.hasFDerivAt |>.fderiv
          change ‖fderiv ℝ (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ) ∘ Lp) w‖ ≤ γ
          rw [hfd]
          exact ContinuousLinearMap.opNorm_le_bound _ hγ_pos.le fun v =>
            ((fderiv ℝ (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ)) (Lp w)).le_opNorm (Lp v)).trans
              (mul_le_mul ((E_ext.θbar_b1 μ hμ (Lp w)).trans hγ_θ) (norm_snd_le v) (norm_nonneg _) hγ_pos.le))
        (mem_univ y') (mem_univ z0)
    have hdef : |((1 - δ y) * f0 y + δ y * E_ext.R μ y (f0 y)) - f0 z0| ≤ E_ext.C_def * (Real.exp y.1) ^ 2 := by
      rw [abs_sub_comm]
      exact E_ext.defect_θbar μ hμ y (f0 y) hlam ⟨hE.1.le, hE.2⟩ rfl
    have hD_step : |ϑ y' - f0 y'| ≤ (1 - δ y / 2) * |ϑ y - f0 y| + E_ext.C_def * (Real.exp y.1) ^ 2 := by
      rw [hsp]
      have t1 : |(1 - δ y) * (ϑ y - f0 y)| = (1 - δ y) * |ϑ y - f0 y| := by
        rw [abs_mul, abs_of_nonneg (by linarith only [hδ1])]
      have t2 : |δ y * (E_ext.R μ y (ϑ y) - E_ext.R μ y (f0 y))| ≤ δ y * γ * |ϑ y - f0 y| := by
        rw [abs_mul, abs_of_nonneg hδ0]; exact (mul_le_mul_of_nonneg_left hR_d hδ0).trans_eq (by ring)
      have t3 : |f0 z0 - f0 y'| ≤ δ y * γ ^ 2 * |ϑ y - f0 y| :=
        hf0_d.trans ((mul_le_mul_of_nonneg_left hB_d hγ_pos.le).trans_eq (by ring))
      have hcoef : 1 - δ y + δ y * γ + δ y * γ ^ 2 ≤ 1 - δ y / 2 := by
        have : γ + γ ^ 2 ≤ 1 / 2 := by nlinarith only [hγ_pos, hγ_8]
        nlinarith only [this, hδ0]
      calc _ ≤ ((1 - δ y) * |ϑ y - f0 y| + δ y * γ * |ϑ y - f0 y|) + δ y * γ ^ 2 * |ϑ y - f0 y| +
            E_ext.C_def * (Real.exp y.1) ^ 2 :=
            (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add (le_of_eq t1) t2)) t3)) hdef)
        _ = (1 - δ y + δ y * γ + δ y * γ ^ 2) * |ϑ y - f0 y| + E_ext.C_def * (Real.exp y.1) ^ 2 := by ring
        _ ≤ (1 - δ y / 2) * |ϑ y - f0 y| + E_ext.C_def * (Real.exp y.1) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)) le_rfl
    have hexp_lo : (1 - δ y / 4) * Real.exp y.1 ≤ Real.exp y'.1 := by
      have hBl := (E_ext.B_lam_bound μ hμ y (ϑ y) ⟨hE.1.le, hE.2⟩).1
      have h1 : -δ y / 4 ≤ δ y * (E_ext.B μ y (ϑ y)).1 := by
        have : -E_ext.ξ₀ * y.2.1 * E_ext.A_hi ≥ -(1 / 4) := by
          have : E_ext.ξ₀ * y.2.1 * E_ext.A_hi ≤ E_ext.ξ₀ * 1 * E_ext.A_hi := by
            have hA_nn : 0 ≤ E_ext.A_hi := le_trans E_ext.hA_lo.le E_ext.hA_hi
            have hξ_nn : 0 ≤ E_ext.ξ₀ := E_ext.hξ₀.le
            have h1 : E_ext.ξ₀ * y.2.1 ≤ E_ext.ξ₀ * 1 := mul_le_mul_of_nonneg_left hE.2 hξ_nn
            exact mul_le_mul_of_nonneg_right h1 hA_nn
          linarith only [this, hξA]
        nlinarith only [hBl, this, hδ0]
      have h2 : 1 - δ y / 4 ≤ Real.exp (δ y * (E_ext.B μ y (ϑ y)).1) :=
        (by linarith only [h1] : 1 - δ y / 4 ≤ δ y * (E_ext.B μ y (ϑ y)).1 + 1).trans (Real.add_one_le_exp _)
      change (1 - δ y / 4) * Real.exp y.1 ≤ Real.exp (y.1 + δ y * (E_ext.B μ y (ϑ y)).1)
      rw [Real.exp_add, mul_comm (Real.exp y.1)]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos y.1).le
    have hCdef_le : E_ext.C_def ≤ K_sup / 4 := by
      have : 4 * E_ext.C_def ≤ K_sup := le_max_right _ _; linarith only [this]
    calc |ϑ y' - f0 y'|
        ≤ (1 - δ y / 2) * (K_sup * Real.exp y.1) + (K_sup / 4) * (Real.exp y.1) ^ 2 :=
          hD_step.trans (add_le_add
            (mul_le_mul_of_nonneg_left hprev (by linarith only [hδ1]))
            (mul_le_mul_of_nonneg_right hCdef_le (sq_nonneg _)))
      _ = K_sup * ((1 - δ y / 4) * Real.exp y.1) := by rw [← hδ_eq]; ring
      _ ≤ K_sup * Real.exp y'.1 := mul_le_mul_of_nonneg_left hexp_lo hK_sup_pos.le
  -- Surjectivity of `B_ϑ` on `{0 < y.2.1}` via limit of `z_n := Finv_n y`
  have hBϑ_surj : ∀ y : Three, y.1 ≤ Real.log E_ext.d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
      ∃ z : Three, z + δ z • E_ext.B μ z (ϑ z) = y := by
    intro y _ hE
    have h_all : ∀ y', 0 < y'.2.1 → ∃ z, z + δ z • E_ext.B μ z (ϑ z) = y' := fun y' hE' => by
      let zseq : ℕ → Three := fun n => (hstep_n n).choose y'
      have hz_eq : ∀ n, zseq n + δ (zseq n) • E_ext.B μ (zseq n) (fseq n (zseq n)) = y' := fun n =>
        (hstep_n n).choose_spec.2.1 y'
      have hz_in : ∀ n, y'.1 ≤ (zseq n).1 ∧ 0 < (zseq n).2.1 := fun n =>
        hBinv_pres (fseq n) (hstep_n n).choose (hstep_n n).choose_spec.2.1 y'.1 y' le_rfl hE'
      have hz_diff : ∀ m n, ‖zseq m - zseq n‖ ≤ 2 * (δ (zseq n) * γ * |fseq m (zseq n) - fseq n (zseq n)|) := fun m n => by
        have hd : zseq m - zseq n = -(δ (zseq m) • E_ext.B μ (zseq m) (fseq m (zseq m)) -
            δ (zseq n) • E_ext.B μ (zseq n) (fseq n (zseq n))) := by
          apply eq_neg_of_add_eq_zero_left
          have hsub : (zseq m + δ (zseq m) • E_ext.B μ (zseq m) (fseq m (zseq m))) -
              (zseq n + δ (zseq n) • E_ext.B μ (zseq n) (fseq n (zseq n))) = 0 := by
            rw [hz_eq m, hz_eq n, sub_self]
          rw [← hsub]; abel
        have hsp : δ (zseq m) • E_ext.B μ (zseq m) (fseq m (zseq m)) -
            δ (zseq n) • E_ext.B μ (zseq n) (fseq n (zseq n)) =
            (δ (zseq m) • E_ext.B μ (zseq m) (fseq m (zseq m)) - δ (zseq n) • E_ext.B μ (zseq n) (fseq m (zseq n))) +
            δ (zseq n) • (E_ext.B μ (zseq n) (fseq m (zseq n)) - E_ext.B μ (zseq n) (fseq n (zseq n))) := by
          rw [smul_sub]; abel
        have h1 : ‖δ (zseq m) • E_ext.B μ (zseq m) (fseq m (zseq m)) -
            δ (zseq n) • E_ext.B μ (zseq n) (fseq m (zseq n))‖ ≤ (1 / 2) * ‖zseq m - zseq n‖ := by
          have hmid : ‖δ (zseq m) • E_ext.B μ (zseq m) (fseq m (zseq m)) -
              δ (zseq n) • E_ext.B μ (zseq n) (fseq m (zseq n))‖ ≤
              |δ (zseq m) - δ (zseq n)| * ‖E_ext.B μ (zseq m) (fseq m (zseq m))‖ +
              δ (zseq n) * ‖E_ext.B μ (zseq m) (fseq m (zseq m)) - E_ext.B μ (zseq n) (fseq m (zseq n))‖ := by
            rw [show _ - _ = (δ (zseq m) - δ (zseq n)) • E_ext.B μ (zseq m) (fseq m (zseq m)) +
                δ (zseq n) • (E_ext.B μ (zseq m) (fseq m (zseq m)) - E_ext.B μ (zseq n) (fseq m (zseq n))) by
              rw [sub_smul, smul_sub]; abel]
            exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hδ_pos _)])
          have hδl : |δ (zseq m) - δ (zseq n)| ≤ ‖zseq m - zseq n‖ := by
            let L₁ : Three →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
            simpa only [one_mul, Real.norm_eq_abs] using
              convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
                (f := δ) (f' := fun w => deriv (deltaExt E_ext.d₀) w.1 • L₁)
                (fun w _ => (((deltaExt_contDiff E_ext.d₀).differentiable (by simp) w.1).hasDerivAt.comp_hasFDerivAt w L₁.hasFDerivAt).hasFDerivWithinAt)
                (fun w _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                  change |deriv (deltaExt E_ext.d₀) w.1 * v.1| ≤ 1 * ‖v‖
                  rw [one_mul, abs_mul, abs_of_nonneg (deltaExt_deriv_nonneg E_ext.d₀ w.1)]
                  exact (mul_le_mul ((deltaExt_deriv_le E_ext.d₀ w.1).trans (hδ_le1 w)) (norm_fst_le v) (abs_nonneg _) zero_le_one).trans_eq (by ring))
                (mem_univ (zseq n)) (mem_univ (zseq m))
          have hfl : |fseq m (zseq m) - fseq m (zseq n)| ≤ (8 * γ) * ‖zseq m - zseq n‖ :=
            convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
              (fun w _ => (hgood m).1.differentiable (by norm_num) w |>.hasFDerivAt.hasFDerivWithinAt)
              (fun w _ => (hgood m).2.2.1 w) (mem_univ (zseq n)) (mem_univ (zseq m))
          have hBl : ‖E_ext.B μ (zseq m) (fseq m (zseq m)) - E_ext.B μ (zseq n) (fseq m (zseq n))‖ ≤
              γ * ‖zseq m - zseq n‖ :=
            (convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
              (fun q _ => (hB_cd.differentiable (by norm_num) q).hasFDerivAt.hasFDerivWithinAt)
              (fun q _ => (E_ext.B_b1 μ hμ q.1 q.2).trans hγ_cb)
              (mem_univ (zseq n, fseq m (zseq n))) (mem_univ (zseq m, fseq m (zseq m)))).trans
              (mul_le_mul_of_nonneg_left (max_le le_rfl (hfl.trans (mul_le_of_le_one_left (norm_nonneg _) hγ_8))) hγ_pos.le)
          calc _ ≤ ‖zseq m - zseq n‖ * γ + 1 * (γ * ‖zseq m - zseq n‖) :=
                hmid.trans (add_le_add (mul_le_mul hδl ((E_ext.B_b0 μ hμ _ _).trans hγ_cb) (norm_nonneg _) (norm_nonneg _))
                  (mul_le_mul (hδ_le1 _) hBl (norm_nonneg _) zero_le_one))
            _ = (2 * γ) * ‖zseq m - zseq n‖ := by ring
            _ ≤ (1 / 2) * ‖zseq m - zseq n‖ := mul_le_mul_of_nonneg_right (by linarith only [hγ_8]) (norm_nonneg _)
        have h2 : ‖δ (zseq n) • (E_ext.B μ (zseq n) (fseq m (zseq n)) - E_ext.B μ (zseq n) (fseq n (zseq n)))‖ ≤
            δ (zseq n) * γ * |fseq m (zseq n) - fseq n (zseq n)| := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ_pos _)]
          have hBl := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
            (f' := fun t => (fderiv ℝ (fun q : Three × ℝ => E_ext.B μ q.1 q.2) (zseq n, t)).comp
              ((0 : ℝ →L[ℝ] Three).prod (ContinuousLinearMap.id ℝ ℝ)))
            (fun t _ => ((hB_cd.differentiable (by norm_num) (zseq n, t)).hasFDerivAt.comp t
              ((hasFDerivAt_const (zseq n) t).prodMk (hasFDerivAt_id t))).hasFDerivWithinAt)
            (fun t _ => ContinuousLinearMap.opNorm_le_bound _ hγ_pos.le fun s =>
              ((fderiv ℝ (fun q : Three × ℝ => E_ext.B μ q.1 q.2) (zseq n, t)).le_opNorm ((0 : Three), s)).trans
                (mul_le_mul ((E_ext.B_b1 μ hμ (zseq n) t).trans hγ_cb)
                  (max_le (by simp only [norm_zero]; exact norm_nonneg s) le_rfl) (norm_nonneg _) hγ_pos.le))
            (mem_univ (fseq n (zseq n))) (mem_univ (fseq m (zseq n)))
          rw [Real.norm_eq_abs] at hBl
          exact (mul_le_mul_of_nonneg_left hBl (hδ_pos _).le).trans_eq (by ring)
        have htot : ‖zseq m - zseq n‖ ≤ (1 / 2) * ‖zseq m - zseq n‖ +
            δ (zseq n) * γ * |fseq m (zseq n) - fseq n (zseq n)| := by
          calc ‖zseq m - zseq n‖
              = ‖δ (zseq m) • E_ext.B μ (zseq m) (fseq m (zseq m)) -
                  δ (zseq n) • E_ext.B μ (zseq n) (fseq n (zseq n))‖ := by rw [hd, norm_neg]
            _ ≤ ‖δ (zseq m) • E_ext.B μ (zseq m) (fseq m (zseq m)) -
                  δ (zseq n) • E_ext.B μ (zseq n) (fseq m (zseq n))‖ +
                ‖δ (zseq n) • (E_ext.B μ (zseq n) (fseq m (zseq n)) -
                  E_ext.B μ (zseq n) (fseq n (zseq n)))‖ := by rw [hsp]; exact norm_add_le _ _
            _ ≤ (1 / 2) * ‖zseq m - zseq n‖ + δ (zseq n) * γ * |fseq m (zseq n) - fseq n (zseq n)| :=
                add_le_add h1 h2
        linarith only [htot]
      have hz_c : CauchySeq zseq := Metric.cauchySeq_iff.mpr fun ε hε => by
        obtain ⟨N, hN⟩ := hcauchy_Q y'.1 (ε / (4 * γ)) (div_pos hε (by linarith only [hγ_pos]))
        refine ⟨N, fun m hm n hn => ?_⟩
        rw [dist_eq_norm]
        have h1 := hz_diff m n
        have h2 : |fseq m (zseq n) - fseq n (zseq n)| ≤ ε / (4 * γ) :=
          hN m hm n hn (zseq n) (hz_in n).1 (hz_in n).2
        have h3 : δ (zseq n) * γ * |fseq m (zseq n) - fseq n (zseq n)| ≤ ε / 4 := by
          calc _ ≤ 1 * γ * (ε / (4 * γ)) :=
                mul_le_mul (mul_le_mul (hδ_le1 _) le_rfl hγ_pos.le zero_le_one) h2 (abs_nonneg _) (by linarith only [hγ_pos])
            _ = ε / 4 := by field_simp [hγ_pos.ne']
        linarith only [h1, h3, hε]
      obtain ⟨z, hz_t⟩ := cauchySeq_tendsto_of_complete hz_c
      have hzE_nn : 0 ≤ z.2.1 := ge_of_tendsto (continuous_fst.comp continuous_snd |>.continuousAt.tendsto.comp hz_t) (Eventually.of_forall fun n => (hz_in n).2.le)
      have hzE_pos : 0 < z.2.1 := by
        by_contra hc; push Not at hc
        have hzE0 : z.2.1 = 0 := le_antisymm hc hzE_nn
        have hB2_0 : ∀ t : ℝ, (E_ext.B μ z t).2.1 = 0 := fun t => (E_ext.B_E_sign μ hμ z t).2 hzE0
        have hB2_lim : Tendsto (fun n => (E_ext.B μ (zseq n) (fseq n (zseq n))).2.1) atTop (𝓝 0) :=
          Metric.tendsto_atTop.mpr fun ε hε => by
            have hLip : ∀ n, |(E_ext.B μ (zseq n) (fseq n (zseq n))).2.1| ≤ γ * ‖zseq n - z‖ := fun n => by
              rw [← sub_zero ((E_ext.B μ (zseq n) (fseq n (zseq n))).2.1), ← hB2_0 (fseq n (zseq n))]
              have hl := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
                (fun q _ => (hB_cd.differentiable (by norm_num) q).hasFDerivAt.hasFDerivWithinAt)
                (fun q _ => (E_ext.B_b1 μ hμ q.1 q.2).trans hγ_cb)
                (mem_univ (z, fseq n (zseq n))) (mem_univ (zseq n, fseq n (zseq n)))
              have hcomp : |(E_ext.B μ (zseq n) (fseq n (zseq n))).2.1 - (E_ext.B μ z (fseq n (zseq n))).2.1| ≤
                  ‖E_ext.B μ (zseq n) (fseq n (zseq n)) - E_ext.B μ z (fseq n (zseq n))‖ :=
                (norm_fst_le (E_ext.B μ (zseq n) (fseq n (zseq n)) - E_ext.B μ z (fseq n (zseq n))).2).trans
                  (norm_snd_le (E_ext.B μ (zseq n) (fseq n (zseq n)) - E_ext.B μ z (fseq n (zseq n))))
              have harg : ‖((zseq n, fseq n (zseq n)) : Three × ℝ) - (z, fseq n (zseq n))‖ = ‖zseq n - z‖ := by
                change max ‖zseq n - z‖ |fseq n (zseq n) - fseq n (zseq n)| = ‖zseq n - z‖
                rw [sub_self, abs_zero, max_eq_left (norm_nonneg _)]
              exact hcomp.trans (hl.trans_eq (by rw [harg]))
            obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_t (ε / γ) (div_pos hε hγ_pos)
            refine ⟨N, fun n hn => ?_⟩
            rw [Real.dist_eq, sub_zero]
            calc _ ≤ γ * ‖zseq n - z‖ := hLip n
              _ < γ * (ε / γ) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN n hn) hγ_pos
              _ = ε := mul_div_cancel₀ ε hγ_pos.ne'
        have hyE_lim : Tendsto (fun n => (zseq n).2.1 + δ (zseq n) * (E_ext.B μ (zseq n) (fseq n (zseq n))).2.1) atTop (𝓝 0) := by
          have := (continuous_fst.comp continuous_snd |>.continuousAt.tendsto.comp hz_t).add
            ((((deltaExt_contDiff E_ext.d₀).continuous.comp continuous_fst).continuousAt.tendsto.comp hz_t).mul hB2_lim)
          simpa [hzE0] using this
        have hyE_const : Tendsto (fun n => (zseq n).2.1 + δ (zseq n) * (E_ext.B μ (zseq n) (fseq n (zseq n))).2.1) atTop (𝓝 y'.2.1) :=
          tendsto_const_nhds.congr fun n => (congrArg (fun t : Three => t.2.1) (hz_eq n)).symm
        linarith only [tendsto_nhds_unique hyE_const hyE_lim, hE']
      have hft : Tendsto (fun n => fseq n (zseq n)) atTop (𝓝 (ϑ z)) :=
        Metric.tendsto_atTop.mpr fun ε hε => by
          obtain ⟨N1, hN1⟩ := hϑ_unif y'.1 (ε / 2) (half_pos hε)
          obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp
            ((hϑ_cd.continuousOn.continuousAt
              ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, hzE_pos, trivial⟩)).tendsto.comp hz_t)
            (ε / 2) (half_pos hε)
          refine ⟨max N1 N2, fun n hn => ?_⟩
          rw [Real.dist_eq]
          calc |fseq n (zseq n) - ϑ z|
              ≤ |fseq n (zseq n) - ϑ (zseq n)| + |ϑ (zseq n) - ϑ z| := by
                have := abs_add_le (fseq n (zseq n) - ϑ (zseq n)) (ϑ (zseq n) - ϑ z)
                rwa [sub_add_sub_cancel] at this
            _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt
                (hN1 n ((le_max_left _ _).trans hn) _ (hz_in n).1 (hz_in n).2)
                (by simpa [Real.dist_eq] using hN2 n ((le_max_right _ _).trans hn))
            _ = ε := add_halves ε
      have hlim : Tendsto (fun n => zseq n + δ (zseq n) • E_ext.B μ (zseq n) (fseq n (zseq n))) atTop
          (𝓝 (z + δ z • E_ext.B μ z (ϑ z))) :=
        hz_t.add ((((deltaExt_contDiff E_ext.d₀).continuous.comp continuous_fst).continuousAt.tendsto.comp hz_t).smul
          (hB_cd.continuous.continuousAt.tendsto.comp (hz_t.prodMk_nhds hft)))
      exact ⟨z, tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hz_eq n).symm)⟩
    exact h_all y hE.1
  have hsup : ∀ y, y.1 ≤ Real.log E_ext.d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
      |ϑ y - f0 y| ≤ K_sup * Real.exp y.1 := by
    have hbase : ∀ y, Real.log (E_ext.d₀ / 2) ≤ y.1 → y.1 ≤ Real.log E_ext.d₀ → 0 < y.2.1 →
        |ϑ y - f0 y| ≤ K_sup * Real.exp y.1 := fun y hlo _ hE => by
      have h1 : |ϑ y - f0 y| ≤ 2 * γ := (abs_sub _ _).trans (add_le_add (hϑ_0 y hE) (hf0_good.2.1 y) |>.trans_eq (by ring))
      have h2 : E_ext.d₀ / 2 ≤ Real.exp y.1 := by
        simpa [Real.exp_log (half_pos E_ext.hd₀)] using Real.exp_le_exp.mpr hlo
      have h3 : 4 * γ / E_ext.d₀ ≤ K_sup := le_max_left _ _
      calc |ϑ y - f0 y| ≤ 2 * γ := h1
        _ = (4 * γ / E_ext.d₀) * (E_ext.d₀ / 2) := by field_simp [E_ext.hd₀.ne']; ring
        _ ≤ K_sup * Real.exp y.1 := mul_le_mul h3 h2 (half_pos E_ext.hd₀).le hK_sup_pos.le
    intro y hlam hE
    -- Pull `y` backwards `k` steps until `z.1 ≥ log (d₀ / 2)`!
    let ε_y : ℝ := (Real.exp y.1) ^ 2 * (E_ext.ξ₀ * y.2.1)
    have hε_y_pos : 0 < ε_y := mul_pos (sq_pos_of_pos (Real.exp_pos y.1)) (mul_pos E_ext.hξ₀ hE.1)
    have hback_step : ∀ w : Three, w.1 < Real.log (E_ext.d₀ / 2) → w.2.1 ∈ Ioc (0 : ℝ) 1 →
        (Real.exp w.1) ^ 2 * (E_ext.ξ₀ * w.2.1) = ε_y →
        ∃ z : Three, z + δ z • E_ext.B μ z (ϑ z) = w ∧
          z.1 ≤ Real.log E_ext.d₀ ∧ z.2.1 ∈ Ioc (0 : ℝ) 1 ∧
          (Real.exp z.1) ^ 2 * (E_ext.ξ₀ * z.2.1) = ε_y ∧
          Real.exp z.1 - Real.exp w.1 ≥ (E_ext.A_lo / 2) * ε_y := by
      intro w hw_lam hw_E hw_ε
      obtain ⟨z, hz_eq⟩ := hBϑ_surj w (hw_lam.le.trans (Real.log_le_log (half_pos E_ext.hd₀) (by linarith only [E_ext.hd₀]))) hw_E
      have hz_1 : z.1 + δ z * (E_ext.B μ z (ϑ z)).1 = w.1 := congrArg Prod.fst hz_eq
      have hz_2 : z.2.1 + δ z * (E_ext.B μ z (ϑ z)).2.1 = w.2.1 := congrArg (fun t : Three => t.2.1) hz_eq
      have hzE_pos : 0 < z.2.1 := (E_ext.B_E_sign μ hμ z (ϑ z)).1.mp (by linarith only [hz_2, hw_E.1])
      have hzE_le1 : z.2.1 ≤ 1 := by
        have := E_ext.B_E_nonneg μ hμ z (ϑ z)
        nlinarith only [hz_2, hw_E.2, hδ_pos z, this]
      have hB_b := E_ext.B_lam_bound μ hμ z (ϑ z) ⟨hzE_pos.le, hzE_le1⟩
      have hdz_le : δ z ≤ 2 * E_ext.d₀ := deltaExt_le E_ext.hd₀ z.1
      have hstep_lo : -1 / 16 ≤ δ z * (E_ext.B μ z (ϑ z)).1 := by
        have h1 : E_ext.ξ₀ * z.2.1 * E_ext.A_hi ≤ E_ext.ξ₀ * E_ext.A_hi := by
          have hA_nn : 0 ≤ E_ext.A_hi := le_trans E_ext.hA_lo.le E_ext.hA_hi
          have hξ_nn : 0 ≤ E_ext.ξ₀ := E_ext.hξ₀.le
          have hE1 : E_ext.ξ₀ * z.2.1 ≤ E_ext.ξ₀ * 1 := mul_le_mul_of_nonneg_left hzE_le1 hξ_nn
          simpa [mul_one] using mul_le_mul_of_nonneg_right hE1 hA_nn
        have h2 : -E_ext.ξ₀ * E_ext.A_hi ≤ (E_ext.B μ z (ϑ z)).1 := by linarith only [hB_b.1, h1]
        have hdz_nn : 0 ≤ δ z := (hδ_pos z).le
        have h3 : δ z * (-E_ext.ξ₀ * E_ext.A_hi) ≤ δ z * (E_ext.B μ z (ϑ z)).1 :=
          mul_le_mul_of_nonneg_left h2 hdz_nn
        have h4 : -(2 * E_ext.d₀) * (E_ext.ξ₀ * E_ext.A_hi) ≤ δ z * (-E_ext.ξ₀ * E_ext.A_hi) := by
          have hξA_nn : 0 ≤ E_ext.ξ₀ * E_ext.A_hi := mul_nonneg E_ext.hξ₀.le (le_trans E_ext.hA_lo.le E_ext.hA_hi)
          linarith only [mul_le_mul_of_nonneg_right hdz_le hξA_nn]
        linarith only [h3, h4, h4dξA]
      have hhalf_le : Real.exp z.1 / 2 ≤ Real.exp w.1 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (δ z * (E_ext.B μ z (ϑ z)).1) := by
          have := Real.add_one_le_exp (δ z * (E_ext.B μ z (ϑ z)).1); linarith only [this, hstep_lo]
        rw [← hz_1, Real.exp_add]
        nlinarith only [h1, Real.exp_pos z.1]
      have hdw_lt : Real.exp w.1 < E_ext.d₀ / 2 := by
        simpa [Real.exp_log (half_pos E_ext.hd₀)] using Real.exp_lt_exp.mpr hw_lam
      have hz_lam : z.1 ≤ Real.log E_ext.d₀ := by
        rw [← Real.exp_le_exp, Real.exp_log E_ext.hd₀]; linarith only [hhalf_le, hdw_lt]
      have hδz_eq : δ z = Real.exp z.1 := deltaExt_eq_exp hz_lam
      have hE_form : w.2.1 = z.2.1 * Real.exp (-2 * δ z * (E_ext.B μ z (ϑ z)).1) := by
        rw [← hz_2]; exact E_ext.B_E_formula μ hμ z (ϑ z) ⟨hzE_pos.le, hzE_le1⟩
      have hz_ε : (Real.exp z.1) ^ 2 * (E_ext.ξ₀ * z.2.1) = ε_y := by
        rw [← hw_ε, ← hz_1, hE_form, Real.exp_add, mul_pow]
        have he1 : (Real.exp (δ z * (E_ext.B μ z (ϑ z)).1)) ^ 2 = Real.exp (2 * δ z * (E_ext.B μ z (ϑ z)).1) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [he1]
        have hcan : Real.exp (2 * δ z * (E_ext.B μ z (ϑ z)).1) * Real.exp (-2 * δ z * (E_ext.B μ z (ϑ z)).1) = 1 := by
          rw [← Real.exp_add]; simp
        calc (Real.exp z.1) ^ 2 * (E_ext.ξ₀ * z.2.1)
            = (Real.exp z.1) ^ 2 * (E_ext.ξ₀ * z.2.1) * 1 := (mul_one _).symm
          _ = (Real.exp z.1) ^ 2 * (E_ext.ξ₀ * z.2.1) *
              (Real.exp (2 * δ z * (E_ext.B μ z (ϑ z)).1) * Real.exp (-2 * δ z * (E_ext.B μ z (ϑ z)).1)) := by rw [hcan]
          _ = (Real.exp z.1) ^ 2 * Real.exp (2 * δ z * (E_ext.B μ z (ϑ z)).1) *
              (E_ext.ξ₀ * (z.2.1 * Real.exp (-2 * δ z * (E_ext.B μ z (ϑ z)).1))) := by ring
      have hgap : Real.exp z.1 - Real.exp w.1 ≥ (E_ext.A_lo / 2) * ε_y := by
        have hx_le : δ z * (E_ext.B μ z (ϑ z)).1 ≤ -(Real.exp z.1 * E_ext.ξ₀ * z.2.1 * E_ext.A_lo) := by
          rw [hδz_eq]; nlinarith only [hB_b.2, Real.exp_pos z.1]
        have hx_hi : Real.exp z.1 * E_ext.ξ₀ * z.2.1 * E_ext.A_lo ≤ 1 := by
          have hdz_le' : Real.exp z.1 ≤ E_ext.d₀ := by simpa [Real.exp_log E_ext.hd₀] using Real.exp_le_exp.mpr hz_lam
          have hA_lo_nn : 0 ≤ E_ext.A_lo := E_ext.hA_lo.le
          have hA_hi : E_ext.A_lo ≤ E_ext.A_hi := E_ext.hA_hi
          have hξ_nn : 0 ≤ E_ext.ξ₀ := E_ext.hξ₀.le
          have h1 : Real.exp z.1 * E_ext.ξ₀ * z.2.1 * E_ext.A_lo ≤ E_ext.d₀ * E_ext.ξ₀ * 1 * E_ext.A_hi := by
            have hA_nn : 0 ≤ E_ext.A_lo := E_ext.hA_lo.le
            have hξ_nn : 0 ≤ E_ext.ξ₀ := E_ext.hξ₀.le
            have h_dξ : Real.exp z.1 * E_ext.ξ₀ ≤ E_ext.d₀ * E_ext.ξ₀ :=
              mul_le_mul_of_nonneg_right hdz_le' hξ_nn
            have h_dξE : Real.exp z.1 * E_ext.ξ₀ * z.2.1 ≤ E_ext.d₀ * E_ext.ξ₀ * 1 :=
              mul_le_mul h_dξ hzE_le1 hzE_pos.le (mul_nonneg E_ext.hd₀.le hξ_nn)
            exact mul_le_mul h_dξE E_ext.hA_hi hA_nn (by simp [mul_nonneg E_ext.hd₀.le hξ_nn])
          linarith only [h1, h4dξA]
        -- For `t ∈ [0, 1]`, `exp (-t) ≤ 1 - t / 2`!
        have hexp_hi : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.exp (-t) ≤ 1 - t / 2 := fun t ht0 ht1 => by
          have hquad : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
            have := Real.sum_le_exp_of_nonneg ht0 3
            simp [Finset.sum_range_succ, Nat.factorial] at this
            linarith only [this]
          have hprod : 1 ≤ (1 - t / 2) * (1 + t + t ^ 2 / 2) := by
            have : (1 - t / 2) * (1 + t + t ^ 2 / 2) = 1 + t / 2 * (1 - t ^ 2 / 2) := by ring
            rw [this]; nlinarith only [ht0, ht1]
          calc Real.exp (-t) = Real.exp (-t) * 1 := (mul_one _).symm
            _ ≤ Real.exp (-t) * ((1 - t / 2) * (1 + t + t ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
            _ = (1 - t / 2) * (Real.exp (-t) * (1 + t + t ^ 2 / 2)) := by ring
            _ ≤ (1 - t / 2) * (Real.exp (-t) * Real.exp t) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad (Real.exp_pos _).le) (by linarith only [ht1])
            _ = 1 - t / 2 := by rw [← Real.exp_add]; simp
        have hstep_r : Real.exp w.1 ≤ Real.exp z.1 * (1 - (Real.exp z.1 * E_ext.ξ₀ * z.2.1 * E_ext.A_lo) / 2) := by
          rw [← hz_1, Real.exp_add]
          have hnn : 0 ≤ Real.exp z.1 * E_ext.ξ₀ * z.2.1 * E_ext.A_lo :=
            mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos z.1).le E_ext.hξ₀.le) hzE_pos.le) E_ext.hA_lo.le
          exact mul_le_mul_of_nonneg_left
            ((Real.exp_le_exp.mpr hx_le).trans (hexp_hi _ hnn hx_hi)) (Real.exp_pos z.1).le
        have : Real.exp z.1 * ((Real.exp z.1 * E_ext.ξ₀ * z.2.1 * E_ext.A_lo) / 2) = (E_ext.A_lo / 2) * ε_y := by
          rw [← hz_ε]; ring
        linarith only [hstep_r, this]
      exact ⟨z, hz_eq, hz_lam, ⟨hzE_pos, hzE_le1⟩, hz_ε, hgap⟩
    have hind : ∀ n : ℕ, ∀ w : Three, w.1 ≤ Real.log E_ext.d₀ → w.2.1 ∈ Ioc (0 : ℝ) 1 →
        (Real.exp w.1) ^ 2 * (E_ext.ξ₀ * w.2.1) = ε_y →
        E_ext.d₀ - Real.exp w.1 ≤ n * ((E_ext.A_lo / 2) * ε_y) →
        |ϑ w - f0 w| ≤ K_sup * Real.exp w.1 := by
      intro n
      induction n with
      | zero =>
        intro w hw_lam hw_E _ hrem
        have hdw_ge : E_ext.d₀ ≤ Real.exp w.1 := by simp at hrem; linarith only [hrem]
        have hw_lo : Real.log (E_ext.d₀ / 2) ≤ w.1 := by
          rw [← Real.exp_le_exp, Real.exp_log (half_pos E_ext.hd₀)]; linarith only [hdw_ge, E_ext.hd₀]
        exact hbase w hw_lo hw_lam hw_E.1
      | succ n ih =>
        intro w hw_lam hw_E hw_ε hrem
        by_cases hband : Real.log (E_ext.d₀ / 2) ≤ w.1
        · exact hbase w hband hw_lam hw_E.1
        · push Not at hband
          obtain ⟨z, hz_eq, hz_lam, hz_E, hz_ε, hgap⟩ := hback_step w hband hw_E hw_ε
          have hrem_z : E_ext.d₀ - Real.exp z.1 ≤ n * ((E_ext.A_lo / 2) * ε_y) := by
            push_cast at hrem; linarith only [hrem, hgap]
          have hDz := ih z hz_lam hz_E hz_ε hrem_z
          have hstep_D := hsup_step z hz_lam hz_E hDz
          rwa [hz_eq] at hstep_D
    have hstep_pos : 0 < (E_ext.A_lo / 2) * ε_y := mul_pos (half_pos E_ext.hA_lo) hε_y_pos
    obtain ⟨n, hn⟩ := exists_nat_gt ((E_ext.d₀ - Real.exp y.1) / ((E_ext.A_lo / 2) * ε_y))
    exact hind n y hlam hE rfl (by
      have := (div_lt_iff₀ hstep_pos).mp hn; linarith only [this])
  -- Landau–Kolmogorov `C^1` bound on `y.1 ≤ log (d₀ / 2)`, `y.2.1 ∈ [c_E, 1/2]`
  have hc1 : ∀ c_E : ℝ, 0 < c_E → c_E < 1 / 2 →
      ∃ C_1 : ℝ, 0 < C_1 ∧ ∀ y, y.1 ≤ Real.log (E_ext.d₀ / 2) → y.2.1 ∈ Icc c_E (1 / 2) →
        ‖fderiv ℝ (fun z => ϑ z - f0 z) y‖ ≤ C_1 * Real.sqrt (Real.exp y.1) := by
    intro c_E hc_E hc_half
    let s0 : ℝ := min (Real.log 2 / 2) (c_E / 2)
    have hs0 : 0 < s0 := lt_min (half_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))) (half_pos hc_E)
    let C_1 : ℝ := max (3 * max (8 * K_sup) 4) (16 * γ / s0)
    have hK_nn : 0 ≤ K_sup := hK_sup_pos.le
    refine ⟨C_1, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) (le_trans (by
      have : (4 : ℝ) ≤ max (8 * K_sup) 4 := le_max_right _ _; linarith only [this]) (le_max_left _ _)), fun y hlam hE => ?_⟩
    have hdy_pos : 0 < Real.exp y.1 := Real.exp_pos y.1
    have hsq_pos : 0 < Real.sqrt (Real.exp y.1) := Real.sqrt_pos.mpr hdy_pos
    have hfd_sub : fderiv ℝ (fun z => ϑ z - f0 z) y = fderiv ℝ ϑ y - fderiv ℝ f0 y :=
      ((hϑ_cd.differentiableOn (by norm_num) y ⟨trivial, lt_of_lt_of_le hc_E hE.1, trivial⟩).differentiableAt
        ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, lt_of_lt_of_le hc_E hE.1, trivial⟩) |>.hasFDerivAt.sub
        (hf0_good.1.differentiable (by norm_num) y).hasFDerivAt).fderiv
    by_cases hbig : s0 ≤ Real.sqrt (Real.exp y.1)
    · have hbd : ‖fderiv ℝ (fun z => ϑ z - f0 z) y‖ ≤ 16 * γ := by
        rw [hfd_sub]
        exact (norm_sub_le _ _).trans (by linarith only [hϑ_1 y (lt_of_lt_of_le hc_E hE.1), hf0_good.2.2.1 y])
      calc ‖fderiv ℝ (fun z => ϑ z - f0 z) y‖ ≤ 16 * γ := hbd
        _ = (16 * γ / s0) * s0 := by field_simp [hs0.ne']
        _ ≤ C_1 * Real.sqrt (Real.exp y.1) := mul_le_mul (le_max_right _ _) hbig hs0.le (by positivity)
    · push Not at hbig
      let s_m : ℝ := Real.sqrt (Real.exp y.1)
      let U : Set Three := {z | z.1 ≤ Real.log E_ext.d₀ ∧ z.2.1 ∈ Ioc (0 : ℝ) 1 ∧ |z.1 - y.1| ≤ s0}
      have hbox : ∀ z, ‖z - y‖ ≤ s_m → z ∈ U := fun z hz => by
        have h1 : |z.1 - y.1| ≤ s_m := (norm_fst_le (z - y)).trans hz
        have h2 : |z.2.1 - y.2.1| ≤ s_m := ((norm_fst_le (z - y).2).trans (norm_snd_le (z - y))).trans hz
        have hlog_b : s_m ≤ Real.log 2 := (hbig.le.trans (min_le_left _ _)).trans (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
        have hE_b : s_m ≤ c_E / 2 := hbig.le.trans (min_le_right _ _)
        refine ⟨?_, ⟨?_, ?_⟩, h1.trans hbig.le⟩
        · have hlog2 : Real.log E_ext.d₀ = Real.log (E_ext.d₀ / 2) + Real.log 2 := by
            rw [← Real.log_mul (half_pos E_ext.hd₀).ne' (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; ring
          linarith only [(abs_le.mp h1).2, hlam, hlog_b, hlog2]
        · linarith only [(abs_le.mp h2).1, hE.1, hE_b, hc_E]
        · linarith only [(abs_le.mp h2).2, hE.2, hE_b, hc_half]
      have hA_bd : ∀ z ∈ U, |ϑ z - f0 z| ≤ 2 * K_sup * Real.exp y.1 := fun z hz => by
        have h1 := hsup z hz.1 hz.2.1
        have hexp : Real.exp z.1 ≤ 2 * Real.exp y.1 := by
          have hs : s0 ≤ Real.log 2 := (min_le_left _ _).trans (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
          have : z.1 ≤ y.1 + Real.log 2 := by linarith only [(abs_le.mp hz.2.2).2, hs]
          calc Real.exp z.1 ≤ Real.exp (y.1 + Real.log 2) := Real.exp_le_exp.mpr this
            _ = Real.exp y.1 * 2 := by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            _ = 2 * Real.exp y.1 := mul_comm _ _
        exact h1.trans ((mul_le_mul_of_nonneg_left hexp hK_sup_pos.le).trans_eq (by ring))
      have hlip_g : ∀ z ∈ U, ‖fderiv ℝ (fun w => ϑ w - f0 w) z - fderiv ℝ (fun w => ϑ w - f0 w) y‖ ≤ 2 * ‖z - y‖ := fun z hz => by
        have hdz : fderiv ℝ (fun w => ϑ w - f0 w) z = fderiv ℝ ϑ z - fderiv ℝ f0 z :=
          ((hϑ_cd.differentiableOn (by norm_num) z ⟨trivial, hz.2.1.1, trivial⟩).differentiableAt
            ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, hz.2.1.1, trivial⟩) |>.hasFDerivAt.sub
            (hf0_good.1.differentiable (by norm_num) z).hasFDerivAt).fderiv
        rw [hdz, hfd_sub]
        have hf0_l : ‖fderiv ℝ f0 z - fderiv ℝ f0 y‖ ≤ ‖z - y‖ := by
          simpa only [one_mul] using convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun w _ => ((hf0_good.1.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) w).hasFDerivAt.hasFDerivWithinAt)
            (fun w _ => hf0_good.2.2.2 w) (mem_univ y) (mem_univ z)
        calc ‖(fderiv ℝ ϑ z - fderiv ℝ f0 z) - (fderiv ℝ ϑ y - fderiv ℝ f0 y)‖
            = ‖(fderiv ℝ ϑ z - fderiv ℝ ϑ y) - (fderiv ℝ f0 z - fderiv ℝ f0 y)‖ := by congr 1; abel
          _ ≤ ‖fderiv ℝ ϑ z - fderiv ℝ ϑ y‖ + ‖fderiv ℝ f0 z - fderiv ℝ f0 y‖ := norm_sub_le _ _
          _ ≤ ‖z - y‖ + ‖z - y‖ := add_le_add (hϑ_lip z y hz.2.1.1 (lt_of_lt_of_le hc_E hE.1)) hf0_l
          _ = 2 * ‖z - y‖ := by ring
      have hfd_cont_U : ContinuousOn (fderiv ℝ (fun w => ϑ w - f0 w)) U := by
        have hc1' : ContinuousOn (fun w => fderiv ℝ ϑ w - fderiv ℝ f0 w) U :=
          ((hϑ_cd.continuousOn_fderiv_of_isOpen (isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)) le_rfl).mono
            (fun w (hw : w ∈ U) => ⟨trivial, hw.2.1.1, trivial⟩)).sub
          ((hf0_good.1.continuous_fderiv (by norm_num)).continuousOn)
        exact hc1'.congr fun w (hw : w ∈ U) =>
          ((hϑ_cd.differentiableOn (by norm_num) w ⟨trivial, hw.2.1.1, trivial⟩).differentiableAt
            ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, hw.2.1.1, trivial⟩) |>.hasFDerivAt.sub
            (hf0_good.1.differentiable (by norm_num) w).hasFDerivAt).fderiv
      have hlk := norm_fderiv_le_of_lip_three hsq_pos
        (by positivity : 0 ≤ 2 * K_sup * Real.exp y.1) (by norm_num : (0 : ℝ) < 2)
        (fun z (hz : z ∈ U) => (hϑ_cd.differentiableOn (by norm_num) z ⟨trivial, hz.2.1.1, trivial⟩).differentiableAt
          ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, hz.2.1.1, trivial⟩) |>.sub
          (hf0_good.1.differentiable (by norm_num) z))
        hfd_cont_U hA_bd hlip_g
        (fun v hv => Or.inl fun t ht => hbox (y + t • v) (by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          have hvn : ‖v‖ = 1 := by
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Prod.norm_def]
          rw [hvn, mul_one]; exact ht.2))
      have hsq_eq : Real.exp y.1 / s_m = s_m := by
        dsimp [s_m]; rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hdy_pos.le]
      calc ‖fderiv ℝ (fun z => ϑ z - f0 z) y‖
          ≤ 3 * max (2 * Real.sqrt (2 * K_sup * Real.exp y.1 * 2)) (4 * (2 * K_sup * Real.exp y.1) / s_m) := hlk
        _ ≤ (3 * max (8 * K_sup) 4) * s_m := by
            have h1 : 4 * (2 * K_sup * Real.exp y.1) / s_m = (8 * K_sup) * s_m := by
              calc 4 * (2 * K_sup * Real.exp y.1) / s_m
                  = (8 * K_sup) * (Real.exp y.1 / s_m) := by ring
                _ = (8 * K_sup) * s_m := by rw [hsq_eq]
            have h2 : 2 * Real.sqrt (2 * K_sup * Real.exp y.1 * 2) ≤ max (8 * K_sup) 4 * s_m := by
              have hrt' : Real.sqrt (2 * K_sup * Real.exp y.1 * 2) = 2 * Real.sqrt K_sup * s_m := by
                rw [show 2 * K_sup * Real.exp y.1 * 2 = 4 * K_sup * Real.exp y.1 by ring,
                  Real.sqrt_mul (by linarith only [hK_sup_pos]),
                  Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
                  show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
              rw [hrt']
              have h4 : 4 * Real.sqrt K_sup ≤ max (8 * K_sup) 4 := by
                by_cases hK1 : K_sup ≤ 1
                · exact le_trans (by
                    have : Real.sqrt K_sup ≤ 1 := Real.sqrt_le_one.mpr hK1
                    linarith only [this]) (le_max_right _ _)
                · push Not at hK1
                  have hsq_le : Real.sqrt K_sup ≤ K_sup := by
                    rw [Real.sqrt_le_iff]; exact ⟨hK_sup_pos.le, by nlinarith only [hK1]⟩
                  exact le_trans (by linarith only [hsq_le, hK1]) (le_max_left _ _)
              exact (show 2 * (2 * Real.sqrt K_sup * s_m) = (4 * Real.sqrt K_sup) * s_m by ring) ▸
                mul_le_mul_of_nonneg_right h4 hsq_pos.le
            rw [h1]
            have h3 : max (2 * Real.sqrt (2 * K_sup * Real.exp y.1 * 2)) ((8 * K_sup) * s_m) ≤ max (8 * K_sup) 4 * s_m :=
              max_le h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq_pos.le)
            linarith only [h3]
        _ ≤ C_1 * s_m := mul_le_mul_of_nonneg_right (le_max_left _ _) hsq_pos.le
  have hsurj_out : ∀ y : Three, y.1 ≤ Real.log E_ext.d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
      ∃ z : Three, y.1 ≤ z.1 ∧ z.2.1 ∈ Ioc (0 : ℝ) 1 ∧
        z + deltaExt E_ext.d₀ z.1 • E_ext.B μ z (ϑ z) = y := fun y hlam hE => by
    obtain ⟨z, hz_eq⟩ := hBϑ_surj y hlam hE
    have hz_1 : z.1 + δ z * (E_ext.B μ z (ϑ z)).1 = y.1 := congrArg Prod.fst hz_eq
    have hz_2 : z.2.1 + δ z * (E_ext.B μ z (ϑ z)).2.1 = y.2.1 := congrArg (fun t : Three => t.2.1) hz_eq
    have hzE_pos : 0 < z.2.1 := (E_ext.B_E_sign μ hμ z (ϑ z)).1.mp (by linarith only [hz_2, hE.1])
    have hzE_le1 : z.2.1 ≤ 1 := by
      have := E_ext.B_E_nonneg μ hμ z (ϑ z)
      nlinarith only [hz_2, hE.2, hδ_pos z, this]
    have hlam_le : y.1 ≤ z.1 := by
      have := E_ext.B_lam_neg μ hμ z (ϑ z) hzE_pos.le
      nlinarith only [hz_1, hδ_pos z, this]
    exact ⟨z, hlam_le, ⟨hzE_pos, hzE_le1⟩, hz_eq⟩
  exact ⟨ϑ, hϑ_cd, hϑ_0, hϑ_1, hϑ_lip, hinv, hsup, hsurj_out, hc1⟩

/-! ### 4. Combined two-sided inward graph package for `CentralTransverse.lean` -/

/-- Packaged two-sided `C^{1,1}` inward graphs `m_L` (`pos = false`) and `m_R` (`pos = true`)
in physical `(d, ξ, u)` coordinates on a common parameter ball `ball μ₀ δ_g`. -/
structure InwardGraphData {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData) where
  δ_g : ℝ
  d₀ : ℝ
  ξ_L : ℝ
  ξ_R : ℝ
  r_u : ℝ
  r_ϑ : ℝ
  C_ϑ : ℝ
  A_lo : ℝ
  A_hi : ℝ
  K_sup : ℝ
  γ : ℝ
  ϑ_L : Λ → Three → ℝ
  ϑ_R : Λ → Three → ℝ
  θbar_L : Λ → Plane → ℝ
  θbar_R : Λ → Plane → ℝ
  E_L : A.InwardExtData I false
  E_R : A.InwardExtData I true
  hδ_g : 0 < δ_g
  hδ_le : δ_g ≤ I.δ_inv
  hδ_L : δ_g ≤ E_L.δ_m
  hδ_R : δ_g ≤ E_R.δ_m
  hd₀ : 0 < d₀
  hd₀_L : d₀ ≤ E_L.d₀
  hd₀_R : d₀ ≤ E_R.d₀
  hξ_L : 0 < ξ_L
  hξ_R : 0 < ξ_R
  hξ_L_eq : ξ_L = E_L.ξ₀
  hξ_R_eq : ξ_R = E_R.ξ₀
  hr_u : 0 < r_u
  hr_u_L : r_u ≤ E_L.r_u
  hr_u_R : r_u ≤ E_R.r_u
  hr_ϑ : 0 < r_ϑ
  hr_ϑ_L : r_ϑ ≤ E_L.r_ϑ
  hr_ϑ_R : r_ϑ ≤ E_R.r_ϑ
  hC_ϑ : 0 < C_ϑ
  hA_lo : 0 < A_lo
  hA_hi : A_lo ≤ A_hi
  hK_sup : 0 < K_sup
  hγ : 0 < γ
  L_b0_rϑ : ∀ μ ∈ ball μ₀ δ_g, ∀ y, 0 < y.2.1 → |ϑ_L μ y| ≤ E_L.r_ϑ / 2
  R_b0_rϑ : ∀ μ ∈ ball μ₀ δ_g, ∀ y, 0 < y.2.1 → |ϑ_R μ y| ≤ E_R.r_ϑ / 2
  /-- `C^{1,1}` regularity, bounds, invariance, and `O(d)` / `O(√d)` comparison. -/
  L_cd : ∀ μ ∈ ball μ₀ δ_g, ContDiffOn ℝ 1 (ϑ_L μ) (univ ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)))
  R_cd : ∀ μ ∈ ball μ₀ δ_g, ContDiffOn ℝ 1 (ϑ_R μ) (univ ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)))
  L_b0 : ∀ μ ∈ ball μ₀ δ_g, ∀ y, 0 < y.2.1 → |ϑ_L μ y| ≤ γ
  R_b0 : ∀ μ ∈ ball μ₀ δ_g, ∀ y, 0 < y.2.1 → |ϑ_R μ y| ≤ γ
  L_b1 : ∀ μ ∈ ball μ₀ δ_g, ∀ y, 0 < y.2.1 → ‖fderiv ℝ (ϑ_L μ) y‖ ≤ 8 * γ
  R_b1 : ∀ μ ∈ ball μ₀ δ_g, ∀ y, 0 < y.2.1 → ‖fderiv ℝ (ϑ_R μ) y‖ ≤ 8 * γ
  L_lip : ∀ μ ∈ ball μ₀ δ_g, ∀ y z, 0 < y.2.1 → 0 < z.2.1 → ‖fderiv ℝ (ϑ_L μ) y - fderiv ℝ (ϑ_L μ) z‖ ≤ ‖y - z‖
  R_lip : ∀ μ ∈ ball μ₀ δ_g, ∀ y z, 0 < y.2.1 → 0 < z.2.1 → ‖fderiv ℝ (ϑ_R μ) y - fderiv ℝ (ϑ_R μ) z‖ ≤ ‖y - z‖
  L_sup : ∀ μ ∈ ball μ₀ δ_g, ∀ y, y.1 ≤ Real.log d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
    |ϑ_L μ y - θbar_L μ (y.2.1, y.2.2)| ≤ K_sup * Real.exp y.1
  R_sup : ∀ μ ∈ ball μ₀ δ_g, ∀ y, y.1 ≤ Real.log d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
    |ϑ_R μ y - θbar_R μ (y.2.1, y.2.2)| ≤ K_sup * Real.exp y.1
  L_surj : ∀ μ ∈ ball μ₀ δ_g, ∀ y, y.1 ≤ Real.log d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
    ∃ z : Three, y.1 ≤ z.1 ∧ z.2.1 ∈ Ioc (0 : ℝ) 1 ∧
      z + deltaExt E_L.d₀ z.1 • E_L.B μ z (ϑ_L μ z) = y
  R_surj : ∀ μ ∈ ball μ₀ δ_g, ∀ y, y.1 ≤ Real.log d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
    ∃ z : Three, y.1 ≤ z.1 ∧ z.2.1 ∈ Ioc (0 : ℝ) 1 ∧
      z + deltaExt E_R.d₀ z.1 • E_R.B μ z (ϑ_R μ z) = y
  L_c1 : ∀ c_E : ℝ, 0 < c_E → c_E < 1 / 2 →
    ∃ C_1 : ℝ, 0 < C_1 ∧ ∀ μ ∈ ball μ₀ δ_g, ∀ y, y.1 ≤ Real.log (d₀ / 2) → y.2.1 ∈ Icc c_E (1 / 2) →
      ‖fderiv ℝ (fun z => ϑ_L μ z - θbar_L μ (z.2.1, z.2.2)) y‖ ≤ C_1 * Real.sqrt (Real.exp y.1)
  R_c1 : ∀ c_E : ℝ, 0 < c_E → c_E < 1 / 2 →
    ∃ C_1 : ℝ, 0 < C_1 ∧ ∀ μ ∈ ball μ₀ δ_g, ∀ y, y.1 ≤ Real.log (d₀ / 2) → y.2.1 ∈ Icc c_E (1 / 2) →
      ‖fderiv ℝ (fun z => ϑ_R μ z - θbar_R μ (z.2.1, z.2.2)) y‖ ≤ C_1 * Real.sqrt (Real.exp y.1)
  θbar_L_eq : ∀ μ, θbar_L μ = E_L.θbar ξ_L (A.v1ParamOf μ)
  θbar_R_eq : ∀ μ, θbar_R μ = E_R.θbar ξ_R (A.v1ParamOf μ)
  L_exact : ∀ μ ∈ ball μ₀ δ_g, ∀ y,
    y.1 ≤ Real.log d₀ → y.2.1 ∈ Ioo (0 : ℝ) 1 →
    y.2.2 ∈ Icc (A.u0 μ - r_u / 2) (A.u0 μ + r_u / 2) →
    let d := Real.exp y.1; let ε := d ^ 2 * (ξ_L * y.2.1)
    let y' := y + d • E_L.B μ y (ϑ_L μ y)
    let d' := Real.exp y'.1
    ε ∈ Ioo 0 I.ε_inv ∧ (0 < d ∧ d' ≤ d) ∧ y'.2.1 = ε / (ξ_L * d' ^ 2) ∧
    (-d, -d * y.2.2, A.m0 μ y.2.2 + ϑ_L μ y) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h ∧
    A.Fh μ ε (-d, -d * y.2.2, A.m0 μ y.2.2 + ϑ_L μ y) =
      (-d', -d' * y'.2.2, A.m0 μ y'.2.2 + ϑ_L μ y')
  R_exact : ∀ μ ∈ ball μ₀ δ_g, ∀ y,
    y.1 ≤ Real.log d₀ → y.2.1 ∈ Ioo (0 : ℝ) 1 →
    y.2.2 ∈ Icc (A.u0 μ - r_u / 2) (A.u0 μ + r_u / 2) →
    let d := Real.exp y.1; let ε := d ^ 2 * (ξ_R * y.2.1)
    let y' := y + d • E_R.B μ y (ϑ_R μ y)
    let d' := Real.exp y'.1
    ε ∈ Ioo 0 I.ε_inv ∧ (0 < d ∧ d' ≤ d) ∧ y'.2.1 = ε / (ξ_R * d' ^ 2) ∧
    (d, d * y.2.2, A.m0 μ y.2.2 + ϑ_R μ y) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h ∧
    I.Gh μ ε (d, d * y.2.2, A.m0 μ y.2.2 + ϑ_R μ y) =
      (d', d' * y'.2.2, A.m0 μ y'.2.2 + ϑ_R μ y')

set_option maxHeartbeats 800000 in
/-- Main entry point for `InwardGraphs.lean`: constructs `InwardGraphData` with arbitrarily small
`γ ≤ γ_req`. -/
theorem exists_inward_graphs {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    {γ_req : ℝ} (hγ_req : 0 < γ_req) :
    ∃ G : InwardGraphData A I, G.γ ≤ γ_req := by
  classical
  obtain ⟨C_δ2, hC_δ2, hδ2⟩ := deltaExt_second_deriv_unif
  let γ_0 : ℝ := 1 / (36 + 3 * C_δ2)
  have hγ_0 : 0 < γ_0 := by dsimp [γ_0]; positivity
  let γ : ℝ := min γ_req γ_0
  have hγ_pos : 0 < γ := lt_min hγ_req hγ_0
  have hγ_small : (36 + 3 * C_δ2) * γ ≤ 1 := by
    have h1 : γ ≤ γ_0 := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 36 + 3 * C_δ2)
    have h3 : (36 + 3 * C_δ2) * γ_0 = 1 := by dsimp [γ_0]; field_simp
    linarith only [h2, h3]
  obtain ⟨E_L, hLB, hLrϑ, hLθ, hLξA, hL4d⟩ := A.exists_inwardExtData I false hγ_pos
  obtain ⟨E_R, hRB, hRrϑ, hRθ, hRξA, hR4d⟩ := A.exists_inwardExtData I true hγ_pos
  let δ_g := min E_L.δ_m E_R.δ_m
  let d₀ := min E_L.d₀ E_R.d₀
  let r_u := min E_L.r_u E_R.r_u
  let r_ϑ := min E_L.r_ϑ E_R.r_ϑ
  let γ_L : ℝ := min γ (E_L.r_ϑ / 2)
  let γ_R : ℝ := min γ (E_R.r_ϑ / 2)
  have hγ_L_pos : 0 < γ_L := lt_min hγ_pos (half_pos E_L.hr_ϑ)
  have hγ_R_pos : 0 < γ_R := lt_min hγ_pos (half_pos E_R.hr_ϑ)
  have hϑL_ex : ∀ μ ∈ ball μ₀ E_L.δ_m, _ := fun μ hμ =>
    graph_transform_c11 E_L hC_δ2 hδ2 hγ_L_pos (le_min hLB hLrϑ) (le_min hLθ E_L.θbar_r_ϑ)
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hγ_small) hLξA hL4d hμ
  have hϑR_ex : ∀ μ ∈ ball μ₀ E_R.δ_m, _ := fun μ hμ =>
    graph_transform_c11 E_R hC_δ2 hδ2 hγ_R_pos (le_min hRB hRrϑ) (le_min hRθ E_R.θbar_r_ϑ)
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hγ_small) hRξA hR4d hμ
  -- Build `ϑ_L, ϑ_R` by Classical.choose
  let ϑ_L : Λ → Three → ℝ := fun μ =>
    if hμ : μ ∈ ball μ₀ E_L.δ_m then (hϑL_ex μ hμ).choose else 0
  let ϑ_R : Λ → Three → ℝ := fun μ =>
    if hμ : μ ∈ ball μ₀ E_R.δ_m then (hϑR_ex μ hμ).choose else 0
  have hspec_L : ∀ μ (hμ : μ ∈ ball μ₀ E_L.δ_m),
      let K_L := max (4 * γ_L / E_L.d₀) (4 * E_L.C_def)
      ContDiffOn ℝ 1 (ϑ_L μ) (univ ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      (∀ y, 0 < y.2.1 → |ϑ_L μ y| ≤ γ_L) ∧
      (∀ y, 0 < y.2.1 → ‖fderiv ℝ (ϑ_L μ) y‖ ≤ 8 * γ_L) ∧
      (∀ y z, 0 < y.2.1 → 0 < z.2.1 → ‖fderiv ℝ (ϑ_L μ) y - fderiv ℝ (ϑ_L μ) z‖ ≤ ‖y - z‖) ∧
      (∀ y, 0 < y.2.1 →
        let δ := deltaExt E_L.d₀ y.1
        ϑ_L μ (y + δ • E_L.B μ y (ϑ_L μ y)) = (1 - δ) * ϑ_L μ y + δ * E_L.R μ y (ϑ_L μ y)) ∧
      (∀ y, y.1 ≤ Real.log E_L.d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
        |ϑ_L μ y - E_L.θbar E_L.ξ₀ (A.v1ParamOf μ) (y.2.1, y.2.2)| ≤ K_L * Real.exp y.1) ∧
      (∀ y, y.1 ≤ Real.log E_L.d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
        ∃ z : Three, y.1 ≤ z.1 ∧ z.2.1 ∈ Ioc (0 : ℝ) 1 ∧
          z + deltaExt E_L.d₀ z.1 • E_L.B μ z (ϑ_L μ z) = y) ∧
      (∀ c_E : ℝ, 0 < c_E → c_E < 1 / 2 →
        ∃ C_1 : ℝ, 0 < C_1 ∧ ∀ y, y.1 ≤ Real.log (E_L.d₀ / 2) → y.2.1 ∈ Icc c_E (1 / 2) →
          ‖fderiv ℝ (fun z => ϑ_L μ z - E_L.θbar E_L.ξ₀ (A.v1ParamOf μ) (z.2.1, z.2.2)) y‖ ≤
            C_1 * Real.sqrt (Real.exp y.1)) := fun μ hμ => by
    simp only [ϑ_L, hμ, ↓reduceDIte]; exact (hϑL_ex μ hμ).choose_spec
  have hspec_R : ∀ μ (hμ : μ ∈ ball μ₀ E_R.δ_m),
      let K_R := max (4 * γ_R / E_R.d₀) (4 * E_R.C_def)
      ContDiffOn ℝ 1 (ϑ_R μ) (univ ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      (∀ y, 0 < y.2.1 → |ϑ_R μ y| ≤ γ_R) ∧
      (∀ y, 0 < y.2.1 → ‖fderiv ℝ (ϑ_R μ) y‖ ≤ 8 * γ_R) ∧
      (∀ y z, 0 < y.2.1 → 0 < z.2.1 → ‖fderiv ℝ (ϑ_R μ) y - fderiv ℝ (ϑ_R μ) z‖ ≤ ‖y - z‖) ∧
      (∀ y, 0 < y.2.1 →
        let δ := deltaExt E_R.d₀ y.1
        ϑ_R μ (y + δ • E_R.B μ y (ϑ_R μ y)) = (1 - δ) * ϑ_R μ y + δ * E_R.R μ y (ϑ_R μ y)) ∧
      (∀ y, y.1 ≤ Real.log E_R.d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
        |ϑ_R μ y - E_R.θbar E_R.ξ₀ (A.v1ParamOf μ) (y.2.1, y.2.2)| ≤ K_R * Real.exp y.1) ∧
      (∀ y, y.1 ≤ Real.log E_R.d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
        ∃ z : Three, y.1 ≤ z.1 ∧ z.2.1 ∈ Ioc (0 : ℝ) 1 ∧
          z + deltaExt E_R.d₀ z.1 • E_R.B μ z (ϑ_R μ z) = y) ∧
      (∀ c_E : ℝ, 0 < c_E → c_E < 1 / 2 →
        ∃ C_1 : ℝ, 0 < C_1 ∧ ∀ y, y.1 ≤ Real.log (E_R.d₀ / 2) → y.2.1 ∈ Icc c_E (1 / 2) →
          ‖fderiv ℝ (fun z => ϑ_R μ z - E_R.θbar E_R.ξ₀ (A.v1ParamOf μ) (z.2.1, z.2.2)) y‖ ≤
            C_1 * Real.sqrt (Real.exp y.1)) := fun μ hμ => by
    simp only [ϑ_R, hμ, ↓reduceDIte]; exact (hϑR_ex μ hμ).choose_spec
  let K_sup := max (max (4 * γ / E_L.d₀) (4 * E_L.C_def)) (max (4 * γ / E_R.d₀) (4 * E_R.C_def))
  have hK_sup : 0 < K_sup := lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hγ_pos) E_L.hd₀)
    ((le_max_left _ _).trans (le_max_left _ _))
  -- Actually `C_1` in `graph_transform_c11` depends ONLY on `(c_E, K_L, γ)` — not on `μ`!
  -- Here `hspec_L` gave `∃ C_1` inside `∀ μ`; we give the explicit uniform formula right here:
  let c1_of : ℝ → ℝ → ℝ → ℝ := fun c_E K_s γ_s =>
    let s0 := min (Real.log 2 / 2) (c_E / 2)
    max (3 * max (8 * K_s) 4) (9 * γ_s / s0)
  have hC1_bd : ∀ {pos : Bool} {μ : Λ} (E_ext : A.InwardExtData I pos) (ϑ_s : Three → ℝ) (K_s : ℝ)
      (hμ : μ ∈ ball μ₀ E_ext.δ_m)
      (hcd : ContDiffOn ℝ 1 ϑ_s (univ ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))))
      (h1 : ∀ y, 0 < y.2.1 → ‖fderiv ℝ ϑ_s y‖ ≤ 8 * γ)
      (hlip : ∀ y z, 0 < y.2.1 → 0 < z.2.1 → ‖fderiv ℝ ϑ_s y - fderiv ℝ ϑ_s z‖ ≤ ‖y - z‖)
      (hsup_s : ∀ y, y.1 ≤ Real.log E_ext.d₀ → y.2.1 ∈ Ioc (0 : ℝ) 1 →
        |ϑ_s y - E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ) (y.2.1, y.2.2)| ≤ K_s * Real.exp y.1)
      (hK_s : 0 < K_s) (hγ_θs : E_ext.C_ϑ * E_ext.ξ₀ ≤ γ)
      {c_E : ℝ} (hc_E : 0 < c_E) (hc_half : c_E < 1 / 2)
      {y : Three} (hlam : y.1 ≤ Real.log (E_ext.d₀ / 2)) (hE : y.2.1 ∈ Icc c_E (1 / 2)),
      ‖fderiv ℝ (fun z => ϑ_s z - E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ) (z.2.1, z.2.2)) y‖ ≤
        c1_of c_E K_s γ * Real.sqrt (Real.exp y.1) := by
    intro pos μ E_ext ϑ_s K_s hμ hcd h1 hlip hsup_s hK_s hγ_θs c_E hc_E hc_half y hlam hE
    let f0 : Three → ℝ := fun z => E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ) (z.2.1, z.2.2)
    have hγ_8 : 8 * γ ≤ 1 := by nlinarith only [hC_δ2, hγ_pos, hγ_small]
    have hf0_cd : ContDiff ℝ 2 f0 :=
      ((E_ext.θbar_cdb μ hμ).contDiff.of_le (by norm_num)).comp contDiff_snd
    have hf0_1 : ∀ z, ‖fderiv ℝ f0 z‖ ≤ γ := fun z => by
      let Lp : Three →L[ℝ] Plane := ContinuousLinearMap.snd ℝ ℝ Plane
      have hfd := (((E_ext.θbar_cdb μ hμ).contDiff.of_le (by norm_num) : ContDiff ℝ 2 _).differentiable
        (by norm_num) (Lp z)).hasFDerivAt.comp z Lp.hasFDerivAt |>.fderiv
      change ‖fderiv ℝ (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ) ∘ Lp) z‖ ≤ γ
      rw [hfd]
      exact ContinuousLinearMap.opNorm_le_bound _ hγ_pos.le fun v =>
        ((fderiv ℝ (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ)) (Lp z)).le_opNorm (Lp v)).trans
          (mul_le_mul ((E_ext.θbar_b1 μ hμ (Lp z)).trans hγ_θs) (norm_snd_le v) (norm_nonneg _) hγ_pos.le)
    have hf0_2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f0) z‖ ≤ 1 := fun z => by
      let Lp : Three →L[ℝ] Plane := ContinuousLinearMap.snd ℝ ℝ Plane
      have hθ_cd : ContDiff ℝ 2 (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ)) :=
        (E_ext.θbar_cdb μ hμ).contDiff.of_le (by norm_num)
      have hfd1 : fderiv ℝ f0 = fun w => (fderiv ℝ (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ)) (Lp w)).comp Lp :=
        funext fun w => ((hθ_cd.differentiable (by norm_num) (Lp w)).hasFDerivAt.comp w Lp.hasFDerivAt).fderiv
      have hfd2 := (((ContinuousLinearMap.compL ℝ Three Plane ℝ).flip Lp).hasFDerivAt.comp z
        (((hθ_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) (Lp z)).hasFDerivAt.comp z
          Lp.hasFDerivAt)).fderiv
      change fderiv ℝ (fun w => (fderiv ℝ (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ)) (Lp w)).comp Lp) z = _ at hfd2
      rw [hfd1, hfd2]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
        ContinuousLinearMap.opNorm_le_bound _ (by rw [one_mul]; exact norm_nonneg v) fun w => by
          rw [one_mul]
          change |fderiv ℝ (fderiv ℝ (E_ext.θbar E_ext.ξ₀ (A.v1ParamOf μ))) (Lp z) (Lp v) (Lp w)| ≤ ‖v‖ * ‖w‖
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul ((E_ext.θbar_b2 μ hμ (Lp z)).trans (hγ_θs.trans (by linarith only [hγ_8, hγ_pos])))
                (norm_snd_le v) (norm_nonneg _) zero_le_one))
              (norm_snd_le w) (norm_nonneg _) (by rw [one_mul]; exact norm_nonneg v) |>.trans_eq (by ring))
    let s0 := min (Real.log 2 / 2) (c_E / 2)
    have hs0 : 0 < s0 := lt_min (half_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))) (half_pos hc_E)
    have hdy_pos := Real.exp_pos y.1
    have hsq_pos := Real.sqrt_pos.mpr hdy_pos
    have hfd_sub : fderiv ℝ (fun z => ϑ_s z - f0 z) y = fderiv ℝ ϑ_s y - fderiv ℝ f0 y :=
      ((hcd.differentiableOn (by norm_num) y ⟨trivial, lt_of_lt_of_le hc_E hE.1, trivial⟩).differentiableAt
        ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, lt_of_lt_of_le hc_E hE.1, trivial⟩) |>.hasFDerivAt.sub
        (hf0_cd.differentiable (by norm_num) y).hasFDerivAt).fderiv
    by_cases hbig : s0 ≤ Real.sqrt (Real.exp y.1)
    · have hbd : ‖fderiv ℝ (fun z => ϑ_s z - f0 z) y‖ ≤ 9 * γ := by
        rw [hfd_sub]; exact (norm_sub_le _ _).trans (by linarith only [h1 y (lt_of_lt_of_le hc_E hE.1), hf0_1 y])
      calc _ ≤ 9 * γ := hbd
        _ = (9 * γ / s0) * s0 := by field_simp [hs0.ne']
        _ ≤ c1_of c_E K_s γ * Real.sqrt (Real.exp y.1) :=
            mul_le_mul (le_max_right _ _) hbig hs0.le (lt_of_lt_of_le (by positivity) (le_max_left _ _)).le
    · push Not at hbig
      let s_m := Real.sqrt (Real.exp y.1)
      let U : Set Three := {z | z.1 ≤ Real.log E_ext.d₀ ∧ z.2.1 ∈ Ioc (0 : ℝ) 1 ∧ |z.1 - y.1| ≤ s0}
      have hbox : ∀ z, ‖z - y‖ ≤ s_m → z ∈ U := fun z hz => by
        have h1' : |z.1 - y.1| ≤ s_m := (norm_fst_le (z - y)).trans hz
        have h2' : |z.2.1 - y.2.1| ≤ s_m := ((norm_fst_le (z - y).2).trans (norm_snd_le (z - y))).trans hz
        have hlog_b : s_m ≤ Real.log 2 := (hbig.le.trans (min_le_left _ _)).trans (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
        have hE_b : s_m ≤ c_E / 2 := hbig.le.trans (min_le_right _ _)
        refine ⟨?_, ⟨?_, ?_⟩, h1'.trans hbig.le⟩
        · have : Real.log E_ext.d₀ = Real.log (E_ext.d₀ / 2) + Real.log 2 := by
            rw [← Real.log_mul (half_pos E_ext.hd₀).ne' (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
          linarith only [(abs_le.mp h1').2, hlam, hlog_b, this]
        · linarith only [(abs_le.mp h2').1, hE.1, hE_b, hc_E]
        · linarith only [(abs_le.mp h2').2, hE.2, hE_b, hc_half]
      have hA_bd : ∀ z ∈ U, |ϑ_s z - f0 z| ≤ 2 * K_s * Real.exp y.1 := fun z hz => by
        have hexp : Real.exp z.1 ≤ 2 * Real.exp y.1 := by
          have hs : s0 ≤ Real.log 2 := (min_le_left _ _).trans (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
          calc Real.exp z.1 ≤ Real.exp (y.1 + Real.log 2) := Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hz.2.2).2, hs])
            _ = 2 * Real.exp y.1 := by rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
        exact (hsup_s z hz.1 hz.2.1).trans ((mul_le_mul_of_nonneg_left hexp hK_s.le).trans_eq (by ring))
      have hlip_g : ∀ z ∈ U, ‖fderiv ℝ (fun w => ϑ_s w - f0 w) z - fderiv ℝ (fun w => ϑ_s w - f0 w) y‖ ≤ 2 * ‖z - y‖ := fun z hz => by
        have hdz : fderiv ℝ (fun w => ϑ_s w - f0 w) z = fderiv ℝ ϑ_s z - fderiv ℝ f0 z :=
          ((hcd.differentiableOn (by norm_num) z ⟨trivial, hz.2.1.1, trivial⟩).differentiableAt
            ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, hz.2.1.1, trivial⟩) |>.hasFDerivAt.sub
            (hf0_cd.differentiable (by norm_num) z).hasFDerivAt).fderiv
        rw [hdz, hfd_sub]
        have hf0_l : ‖fderiv ℝ f0 z - fderiv ℝ f0 y‖ ≤ ‖z - y‖ := by
          simpa only [one_mul] using convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun w _ => ((hf0_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num) w).hasFDerivAt.hasFDerivWithinAt)
            (fun w _ => hf0_2 w) (mem_univ y) (mem_univ z)
        calc ‖(fderiv ℝ ϑ_s z - fderiv ℝ f0 z) - (fderiv ℝ ϑ_s y - fderiv ℝ f0 y)‖
            = ‖(fderiv ℝ ϑ_s z - fderiv ℝ ϑ_s y) - (fderiv ℝ f0 z - fderiv ℝ f0 y)‖ := by congr 1; abel
          _ ≤ ‖fderiv ℝ ϑ_s z - fderiv ℝ ϑ_s y‖ + ‖fderiv ℝ f0 z - fderiv ℝ f0 y‖ := norm_sub_le _ _
          _ ≤ ‖z - y‖ + ‖z - y‖ := add_le_add (hlip z y hz.2.1.1 (lt_of_lt_of_le hc_E hE.1)) hf0_l
          _ = 2 * ‖z - y‖ := by ring
      have hfd_cont_U : ContinuousOn (fderiv ℝ (fun w => ϑ_s w - f0 w)) U :=
        (((hcd.continuousOn_fderiv_of_isOpen (isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)) le_rfl).mono
          (fun w (hw : w ∈ U) => ⟨trivial, hw.2.1.1, trivial⟩)).sub
          (hf0_cd.continuous_fderiv (by norm_num)).continuousOn).congr fun w (hw : w ∈ U) =>
            ((hcd.differentiableOn (by norm_num) w ⟨trivial, hw.2.1.1, trivial⟩).differentiableAt
              ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, hw.2.1.1, trivial⟩) |>.hasFDerivAt.sub
              (hf0_cd.differentiable (by norm_num) w).hasFDerivAt).fderiv
      have hlk := norm_fderiv_le_of_lip_three hsq_pos
        (by positivity : 0 ≤ 2 * K_s * Real.exp y.1) (by norm_num : (0 : ℝ) < 2)
        (fun z (hz : z ∈ U) => (hcd.differentiableOn (by norm_num) z ⟨trivial, hz.2.1.1, trivial⟩).differentiableAt
          ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, hz.2.1.1, trivial⟩) |>.sub
          (hf0_cd.differentiable (by norm_num) z))
        hfd_cont_U hA_bd hlip_g
        (fun v hv => Or.inl fun t ht => hbox (y + t • v) (by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          have hvn : ‖v‖ = 1 := by rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Prod.norm_def]
          rw [hvn, mul_one]; exact ht.2))
      have hsq_eq : Real.exp y.1 / s_m = s_m := by
        dsimp [s_m]; rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hdy_pos.le]
      calc _ ≤ 3 * max (2 * Real.sqrt (2 * K_s * Real.exp y.1 * 2)) (4 * (2 * K_s * Real.exp y.1) / s_m) := hlk
        _ ≤ (3 * max (8 * K_s) 4) * s_m := by
            have h1' : 4 * (2 * K_s * Real.exp y.1) / s_m = (8 * K_s) * s_m := by
              calc 4 * (2 * K_s * Real.exp y.1) / s_m
                  = (8 * K_s) * (Real.exp y.1 / s_m) := by ring
                _ = (8 * K_s) * s_m := by rw [hsq_eq]
            have h2' : 2 * Real.sqrt (2 * K_s * Real.exp y.1 * 2) ≤ max (8 * K_s) 4 * s_m := by
              have hrt' : Real.sqrt (2 * K_s * Real.exp y.1 * 2) = 2 * Real.sqrt K_s * s_m := by
                rw [show 2 * K_s * Real.exp y.1 * 2 = 4 * K_s * Real.exp y.1 by ring,
                  Real.sqrt_mul (by linarith only [hK_s]),
                  Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
                  show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
              rw [hrt']
              have h4 : 4 * Real.sqrt K_s ≤ max (8 * K_s) 4 := by
                by_cases hK1 : K_s ≤ 1
                · exact le_trans (by
                    have : Real.sqrt K_s ≤ 1 := Real.sqrt_le_one.mpr hK1
                    linarith only [this]) (le_max_right _ _)
                · push Not at hK1
                  have hsq_le : Real.sqrt K_s ≤ K_s := by
                    rw [Real.sqrt_le_iff]; exact ⟨hK_s.le, by nlinarith only [hK1]⟩
                  exact le_trans (by linarith only [hsq_le, hK1]) (le_max_left _ _)
              exact (show 2 * (2 * Real.sqrt K_s * s_m) = (4 * Real.sqrt K_s) * s_m by ring) ▸
                mul_le_mul_of_nonneg_right h4 hsq_pos.le
            rw [h1']
            have h3' : max (2 * Real.sqrt (2 * K_s * Real.exp y.1 * 2)) ((8 * K_s) * s_m) ≤ max (8 * K_s) 4 * s_m :=
              max_le h2' (mul_le_mul_of_nonneg_right (le_max_left _ _) hsq_pos.le)
            linarith only [h3']
        _ ≤ c1_of c_E K_s γ * s_m := mul_le_mul_of_nonneg_right (le_max_left _ _) hsq_pos.le
  refine ⟨{
    δ_g := δ_g
    d₀ := d₀
    ξ_L := E_L.ξ₀
    ξ_R := E_R.ξ₀
    r_u := r_u
    r_ϑ := r_ϑ
    C_ϑ := max E_L.C_ϑ E_R.C_ϑ
    A_lo := min E_L.A_lo E_R.A_lo
    A_hi := max E_L.A_hi E_R.A_hi
    K_sup := K_sup
    γ := γ
    ϑ_L := ϑ_L
    ϑ_R := ϑ_R
    θbar_L := fun μ => E_L.θbar E_L.ξ₀ (A.v1ParamOf μ)
    θbar_R := fun μ => E_R.θbar E_R.ξ₀ (A.v1ParamOf μ)
    E_L := E_L
    E_R := E_R
    hδ_g := lt_min E_L.hδ_m E_R.hδ_m
    hδ_le := (min_le_left _ _).trans E_L.hδ_le
    hδ_L := min_le_left _ _
    hδ_R := min_le_right _ _
    hd₀ := lt_min E_L.hd₀ E_R.hd₀
    hd₀_L := min_le_left _ _
    hd₀_R := min_le_right _ _
    hξ_L := E_L.hξ₀
    hξ_R := E_R.hξ₀
    hξ_L_eq := rfl
    hξ_R_eq := rfl
    hr_u := lt_min E_L.hr_u E_R.hr_u
    hr_u_L := min_le_left _ _
    hr_u_R := min_le_right _ _
    hr_ϑ := lt_min E_L.hr_ϑ E_R.hr_ϑ
    hr_ϑ_L := min_le_left _ _
    hr_ϑ_R := min_le_right _ _
    hC_ϑ := lt_of_lt_of_le E_L.hC_ϑ (le_max_left _ _)
    hA_lo := lt_min E_L.hA_lo E_R.hA_lo
    hA_hi := (min_le_left _ _).trans (E_L.hA_hi.trans (le_max_left _ _))
    hK_sup := hK_sup
    hγ := hγ_pos
    L_b0_rϑ := fun μ hμ y hE => ((hspec_L μ (ball_subset_ball (min_le_left _ _) hμ)).2.1 y hE).trans (min_le_right _ _)
    R_b0_rϑ := fun μ hμ y hE => ((hspec_R μ (ball_subset_ball (min_le_right _ _) hμ)).2.1 y hE).trans (min_le_right _ _)
    L_cd := fun μ hμ => (hspec_L μ (ball_subset_ball (min_le_left _ _) hμ)).1
    R_cd := fun μ hμ => (hspec_R μ (ball_subset_ball (min_le_right _ _) hμ)).1
    L_b0 := fun μ hμ y hE => ((hspec_L μ (ball_subset_ball (min_le_left _ _) hμ)).2.1 y hE).trans (min_le_left _ _)
    R_b0 := fun μ hμ y hE => ((hspec_R μ (ball_subset_ball (min_le_right _ _) hμ)).2.1 y hE).trans (min_le_left _ _)
    L_b1 := fun μ hμ y hE => ((hspec_L μ (ball_subset_ball (min_le_left _ _) hμ)).2.2.1 y hE).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    R_b1 := fun μ hμ y hE => ((hspec_R μ (ball_subset_ball (min_le_right _ _) hμ)).2.2.1 y hE).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    L_lip := fun μ hμ => (hspec_L μ (ball_subset_ball (min_le_left _ _) hμ)).2.2.2.1
    R_lip := fun μ hμ => (hspec_R μ (ball_subset_ball (min_le_right _ _) hμ)).2.2.2.1
    L_sup := fun μ hμ y hlam hE =>
      ((hspec_L μ (ball_subset_ball (min_le_left _ _) hμ)).2.2.2.2.2.1 y
        (hlam.trans (Real.log_le_log (lt_min E_L.hd₀ E_R.hd₀) (min_le_left _ _))) hE).trans
        (mul_le_mul_of_nonneg_right
          ((max_le_max (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) E_L.hd₀.le) le_rfl).trans
            (le_max_left _ _))
          (Real.exp_pos _).le)
    R_sup := fun μ hμ y hlam hE =>
      ((hspec_R μ (ball_subset_ball (min_le_right _ _) hμ)).2.2.2.2.2.1 y
        (hlam.trans (Real.log_le_log (lt_min E_L.hd₀ E_R.hd₀) (min_le_right _ _))) hE).trans
        (mul_le_mul_of_nonneg_right
          ((max_le_max (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) E_R.hd₀.le) le_rfl).trans
            (le_max_right _ _))
          (Real.exp_pos _).le)
    L_surj := fun μ hμ y hlam hE =>
      (hspec_L μ (ball_subset_ball (min_le_left _ _) hμ)).2.2.2.2.2.2.1 y
        (hlam.trans (Real.log_le_log (lt_min E_L.hd₀ E_R.hd₀) (min_le_left _ _))) hE
    R_surj := fun μ hμ y hlam hE =>
      (hspec_R μ (ball_subset_ball (min_le_right _ _) hμ)).2.2.2.2.2.2.1 y
        (hlam.trans (Real.log_le_log (lt_min E_L.hd₀ E_R.hd₀) (min_le_right _ _))) hE
    L_c1 := fun c_E hc_E hc_half =>
      ⟨c1_of c_E K_sup γ, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun μ hμ y hlam hE =>
        hC1_bd E_L (ϑ_L μ) K_sup (ball_subset_ball (min_le_left _ _) hμ)
          (hspec_L μ (ball_subset_ball (min_le_left _ _) hμ)).1
          (fun z hz => ((hspec_L μ (ball_subset_ball (min_le_left _ _) hμ)).2.2.1 z hz).trans
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))
          (hspec_L μ (ball_subset_ball (min_le_left _ _) hμ)).2.2.2.1
          (fun z hzl hzE => ((hspec_L μ (ball_subset_ball (min_le_left _ _) hμ)).2.2.2.2.2.1 z hzl hzE).trans
            (mul_le_mul_of_nonneg_right
              ((max_le_max (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) E_L.hd₀.le) le_rfl).trans
                (le_max_left _ _))
              (Real.exp_pos _).le))
          hK_sup hLθ hc_E hc_half
          (hlam.trans (Real.log_le_log (half_pos (lt_min E_L.hd₀ E_R.hd₀)) (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))) hE⟩
    R_c1 := fun c_E hc_E hc_half =>
      ⟨c1_of c_E K_sup γ, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun μ hμ y hlam hE =>
        hC1_bd E_R (ϑ_R μ) K_sup (ball_subset_ball (min_le_right _ _) hμ)
          (hspec_R μ (ball_subset_ball (min_le_right _ _) hμ)).1
          (fun z hz => ((hspec_R μ (ball_subset_ball (min_le_right _ _) hμ)).2.2.1 z hz).trans
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))
          (hspec_R μ (ball_subset_ball (min_le_right _ _) hμ)).2.2.2.1
          (fun z hzl hzE => ((hspec_R μ (ball_subset_ball (min_le_right _ _) hμ)).2.2.2.2.2.1 z hzl hzE).trans
            (mul_le_mul_of_nonneg_right
              ((max_le_max (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) E_R.hd₀.le) le_rfl).trans
                (le_max_right _ _))
              (Real.exp_pos _).le))
          hK_sup hRθ hc_E hc_half
          (hlam.trans (Real.log_le_log (half_pos (lt_min E_L.hd₀ E_R.hd₀)) (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))) hE⟩
    θbar_L_eq := fun _ => rfl
    θbar_R_eq := fun _ => rfl
    L_exact := fun μ hμ y hlam hE hu => by
      have hμL := ball_subset_ball (min_le_left _ _) hμ
      have hlamL : y.1 ≤ Real.log E_L.d₀ := hlam.trans (Real.log_le_log (lt_min E_L.hd₀ E_R.hd₀) (min_le_left _ _))
      have huL : y.2.2 ∈ Icc (A.u0 μ - E_L.r_u / 2) (A.u0 μ + E_L.r_u / 2) :=
        ⟨by linarith only [hu.1, min_le_left E_L.r_u E_R.r_u], by linarith only [hu.2, min_le_left E_L.r_u E_R.r_u]⟩
      have hϑ_bd : |ϑ_L μ y| ≤ E_L.r_ϑ :=
        (((hspec_L μ hμL).2.1 y hE.1).trans (min_le_right _ _)).trans (by linarith only [E_L.hr_ϑ])
      have hex := E_L.exact_inward μ hμL y (ϑ_L μ y) hlamL hE huL hϑ_bd
      have hδ_eq := deltaExt_eq_exp hlamL
      have hinv_eq := (hspec_L μ hμL).2.2.2.2.1 y hE.1
      rw [hδ_eq] at hex hinv_eq
      simpa only [sideSgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, hinv_eq] using hex
    R_exact := fun μ hμ y hlam hE hu => by
      have hμR := ball_subset_ball (min_le_right _ _) hμ
      have hlamR : y.1 ≤ Real.log E_R.d₀ := hlam.trans (Real.log_le_log (lt_min E_L.hd₀ E_R.hd₀) (min_le_right _ _))
      have huR : y.2.2 ∈ Icc (A.u0 μ - E_R.r_u / 2) (A.u0 μ + E_R.r_u / 2) :=
        ⟨by linarith only [hu.1, min_le_right E_L.r_u E_R.r_u], by linarith only [hu.2, min_le_right E_L.r_u E_R.r_u]⟩
      have hϑ_bd : |ϑ_R μ y| ≤ E_R.r_ϑ :=
        (((hspec_R μ hμR).2.1 y hE.1).trans (min_le_right _ _)).trans (by linarith only [E_R.hr_ϑ])
      have hex := E_R.exact_inward μ hμR y (ϑ_R μ y) hlamR hE huR hϑ_bd
      have hδ_eq := deltaExt_eq_exp hlamR
      have hinv_eq := (hspec_R μ hμR).2.2.2.2.1 y hE.1
      rw [hδ_eq] at hex hinv_eq
      simpa only [sideSgn, ↓reduceIte, one_mul, hinv_eq] using hex
  }, min_le_left _ _⟩

end Passage24.Proof
