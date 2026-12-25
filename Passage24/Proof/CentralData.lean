module

public import Passage24.Proof.CentralCurve

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Wronskian transversality, discrete pullback `(F_L, F_R)`, and central curve (Theorem 2.4)

Layer 3c of the proof of Theorem 2.4 (`CentralData.lean`):
1. Variational ODE for the `C^∞` limiting tube flow `φ_W` (by symmetry of mixed partials
   `ContDiffAt.isSymmSndFDerivAt`) and explicit `2×2` adjugate inverse `planeEquivOfMat`.
2. Choice of `T_match` and uniform Wronskian Jacobian `J₀(r)` for the limiting pullback
   `(F_L^0, F_R^0)` using `sturm_liouville_left`/`right` and `wronskian_eq_const`.
3. Discrete pullback `(F_L, F_R)` over fixed integer step count `N_step = ⌊T_match / (k h)⌋`,
   `O(h)` `C^0` and `O(√h)` `C^1` comparison via `discrete_flow_approx`, `G.L_sup`/`R_sup`,
   and `G.L_c1`/`R_c1`.
4. Quantitative 2D Banach contraction (`banach_2d_implicit`) yielding `CentralData`:
   unique `C^1` `(Z_*, M_*)`, `curve`, strictly increasing `p_step`, local invariance
   `a.s.step ε (curve r) = curve (p_step r)`, surjectivity of `fderiv (F_L, F_R)`, and the
   linear stability bound `‖(Z, M) - (Z_* r, M_* r)‖ ≤ 2 * C_inv * ‖(F_L, F_R)(r, Z, M)‖`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace Passage24.Proof

/-! ### 1. Variational ODE of `φ_W` and explicit `2×2` adjugate inverse -/

/-- Explicit continuous linear map `Plane →L[ℝ] Plane` from matrix entries `((a, b), (c, d))`. -/
def mat2 (a b c d : ℝ) : Plane →L[ℝ] Plane :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma mat2_apply (a b c d x y : ℝ) : mat2 a b c d (x, y) = (a * x + b * y, c * x + d * y) := by
  simp [mat2, smul_eq_mul]

lemma mat2_opNorm_le {a b c d : ℝ} :
    ‖mat2 a b c d‖ ≤ max (|a| + |b|) (|c| + |d|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨x, y⟩ => ?_
  rw [mat2_apply]
  have hx : |x| ≤ ‖(x, y)‖ := norm_fst_le (x, y)
  have hy : |y| ≤ ‖(x, y)‖ := norm_snd_le (x, y)
  refine max_le ?_ ?_
  · calc |a * x + b * y| ≤ |a| * |x| + |b| * |y| := by simpa [abs_mul] using abs_add_le (a * x) (b * y)
      _ ≤ (|a| + |b|) * ‖(x, y)‖ := by nlinarith [abs_nonneg a, abs_nonneg b, hx, hy]
      _ ≤ max (|a| + |b|) (|c| + |d|) * ‖(x, y)‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · calc |c * x + d * y| ≤ |c| * |x| + |d| * |y| := by simpa [abs_mul] using abs_add_le (c * x) (d * y)
      _ ≤ (|c| + |d|) * ‖(x, y)‖ := by nlinarith [abs_nonneg c, abs_nonneg d, hx, hy]
      _ ≤ max (|a| + |b|) (|c| + |d|) * ‖(x, y)‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Explicit `ContinuousLinearEquiv` for a `2×2` matrix with nonzero determinant `a*d - b*c ≠ 0`. -/
def mat2Equiv {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) : Plane ≃L[ℝ] Plane :=
  let Δ := a * d - b * c
  { toLinearMap := (mat2 a b c d).toLinearMap
    invFun := mat2 (d / Δ) (-b / Δ) (-c / Δ) (a / Δ)
    left_inv := fun ⟨x, y⟩ => by
      change mat2 (d / Δ) (-b / Δ) (-c / Δ) (a / Δ) (mat2 a b c d (x, y)) = (x, y)
      rw [mat2_apply, mat2_apply]
      have hΔ : Δ ≠ 0 := hdet
      ext <;> (dsimp only; field_simp [hΔ]; dsimp only [Δ]; ring)
    right_inv := fun ⟨x, y⟩ => by
      change mat2 a b c d (mat2 (d / Δ) (-b / Δ) (-c / Δ) (a / Δ) (x, y)) = (x, y)
      rw [mat2_apply, mat2_apply]
      have hΔ : Δ ≠ 0 := hdet
      ext <;> (dsimp only; field_simp [hΔ]; dsimp only [Δ]; ring)
    continuous_toFun := (mat2 a b c d).continuous
    continuous_invFun := (mat2 (d / Δ) (-b / Δ) (-c / Δ) (a / Δ)).continuous }

lemma mat2Equiv_coe {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    ((mat2Equiv hdet : Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) = mat2 a b c d := by
  apply ContinuousLinearMap.ext; intro v; rfl

lemma mat2Equiv_symm_opNorm_le {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    ‖((mat2Equiv hdet).symm : Plane →L[ℝ] Plane)‖ ≤
      max (|d| + |b|) (|c| + |a|) / |a * d - b * c| := by
  have heq : ((mat2Equiv hdet).symm : Plane →L[ℝ] Plane) =
      mat2 (d / (a * d - b * c)) (-b / (a * d - b * c)) (-c / (a * d - b * c)) (a / (a * d - b * c)) := by
    apply ContinuousLinearMap.ext; intro v; rfl
  rw [heq]
  have h1 := mat2_opNorm_le (a := d / (a * d - b * c)) (b := -b / (a * d - b * c))
    (c := -c / (a * d - b * c)) (d := a / (a * d - b * c))
  refine h1.trans_eq ?_
  have habs_p : 0 < |a * d - b * c| := abs_pos.mpr hdet
  simp only [abs_div, abs_neg]
  rw [← add_div, ← add_div, ← max_div_div_right habs_p.le]

/-- Variational ODE for a `C^∞` flow `φ : ℝ → Three → Three` of `limField p` on an open
interval `Ioo a b` and ball `ball Y₀ δ`, proved via symmetry of mixed partials
(`ContDiffAt.isSymmSndFDerivAt`). -/
lemma flow_variational_ode_at {p : LimParam} {φ : ℝ → Three → Three} {Y₀ : Three}
    {a b δ : ℝ} (hδ : 0 < δ)
    (hcd : ∀ t ∈ Ioo a b, ∀ Y ∈ ball Y₀ δ,
      ContDiffAt ℝ ∞ (fun q : ℝ × Three => φ q.1 q.2) (t, Y))
    (hode : ∀ t ∈ Ioo a b, ∀ Y ∈ ball Y₀ δ,
      HasDerivAt (fun s => φ s Y) (limField p (φ t Y)) t) :
    ∀ t ∈ Ioo a b, ∀ V : Three,
      HasDerivAt (fun s => fderiv ℝ (φ s) Y₀ V)
        (fderiv ℝ (limField p) (φ t Y₀) (fderiv ℝ (φ t) Y₀ V)) t := by
  intro t ht V
  let g : ℝ × ℝ → Three := fun q => φ q.1 (Y₀ + q.2 • V)
  have hg_cd : ContDiffAt ℝ ∞ g (t, 0) := by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Three => φ q.1 q.2) (t, Y₀ + (0 : ℝ) • V) := by
      simpa using hcd t ht Y₀ (mem_ball_self hδ)
    have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.1, Y₀ + q.2 • V)) (t, 0) :=
      contDiffAt_fst.prodMk (contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const))
    exact ContDiffAt.comp (g := fun q : ℝ × Three => φ q.1 q.2) (f := fun q : ℝ × ℝ => (q.1, Y₀ + q.2 • V))
      (t, (0 : ℝ)) h1 h2
  have hsymm := hg_cd.isSymmSndFDerivAt (by simp)
  have hball_u : ∀ᶠ u : ℝ in 𝓝 0, Y₀ + u • V ∈ ball Y₀ δ := by
    have hc : Continuous (fun u : ℝ => Y₀ + u • V) := continuous_const.add (continuous_id.smul continuous_const)
    have hmem : ball Y₀ δ ∈ 𝓝 (Y₀ + (0 : ℝ) • V) := by
      simpa using isOpen_ball.mem_nhds (mem_ball_self hδ)
    exact hc.continuousAt.eventually hmem
  have hnhds_q : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, (0 : ℝ)), q.1 ∈ Ioo a b ∧ Y₀ + q.2 • V ∈ ball Y₀ δ :=
    ((continuous_fst.continuousAt.tendsto (x := (t, (0 : ℝ)))).eventually (isOpen_Ioo.mem_nhds ht)).and
      ((continuous_snd.continuousAt.tendsto (x := (t, (0 : ℝ)))).eventually hball_u)
  -- Compute `fderiv ℝ (fun q => fderiv ℝ g q (0, 1)) (t, 0) (1, 0)` = `deriv (s ↦ D_Y φ s Y₀ V) t`.
  have hfd_g_u : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0),
      fderiv ℝ g q (0, 1) = fderiv ℝ (φ q.1) (Y₀ + q.2 • V) V := by
    filter_upwards [hnhds_q] with q hq
    have hg_at : ContDiffAt ℝ ∞ g q := by
      have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × Three => φ p.1 p.2) (q.1, Y₀ + q.2 • V) := hcd q.1 hq.1 _ hq.2
      have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1, Y₀ + p.2 • V)) q :=
        contDiffAt_fst.prodMk (contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const))
      exact ContDiffAt.comp (g := fun p : ℝ × Three => φ p.1 p.2) (f := fun p : ℝ × ℝ => (p.1, Y₀ + p.2 • V)) q h1 h2
    have hgd := (hg_at.differentiableAt (by simp)).hasFDerivAt
    have hd1 : HasDerivAt (fun u : ℝ => g (q.1, u)) (fderiv ℝ g q (0, 1)) q.2 := by
      have hi : HasDerivAt (fun u : ℝ => (q.1, u)) ((0 : ℝ), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
      exact hgd.comp_hasDerivAt q.2 hi
    have hφ_d : HasFDerivAt (φ q.1) (fderiv ℝ (φ q.1) (Y₀ + q.2 • V)) (Y₀ + q.2 • V) := by
      have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × Three => φ p.1 p.2) (q.1, Y₀ + q.2 • V) := hcd q.1 hq.1 _ hq.2
      have h2 : ContDiffAt ℝ ∞ (fun Y : Three => (q.1, Y)) (Y₀ + q.2 • V) :=
        contDiffAt_const.prodMk contDiffAt_id
      exact (ContDiffAt.comp (g := fun p : ℝ × Three => φ p.1 p.2) (f := fun Y : Three => (q.1, Y))
        (Y₀ + q.2 • V) h1 h2).differentiableAt (by simp) |>.hasFDerivAt
    have hd2 : HasDerivAt (fun u : ℝ => φ q.1 (Y₀ + u • V)) (fderiv ℝ (φ q.1) (Y₀ + q.2 • V) V) q.2 := by
      have hi : HasDerivAt (fun u : ℝ => Y₀ + u • V) V q.2 := by
        simpa using ((hasDerivAt_id' q.2).smul_const V).const_add Y₀
      exact hφ_d.comp_hasDerivAt q.2 hi
    exact hd1.unique hd2
  -- Compute `fderiv ℝ (fun q => fderiv ℝ g q (1, 0)) (t, 0) (0, 1)` = `D (limField p) (φ t Y₀) (D_Y φ t Y₀ V)`.
  have hfd_g_t : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0),
      fderiv ℝ g q (1, 0) = limField p (g q) := by
    filter_upwards [hnhds_q] with q hq
    have hg_at : ContDiffAt ℝ ∞ g q := by
      have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × Three => φ p.1 p.2) (q.1, Y₀ + q.2 • V) := hcd q.1 hq.1 _ hq.2
      have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1, Y₀ + p.2 • V)) q :=
        contDiffAt_fst.prodMk (contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const))
      exact ContDiffAt.comp (g := fun p : ℝ × Three => φ p.1 p.2) (f := fun p : ℝ × ℝ => (p.1, Y₀ + p.2 • V)) q h1 h2
    have hgd := (hg_at.differentiableAt (by simp)).hasFDerivAt
    have hi : HasDerivAt (fun s : ℝ => (s, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hd1 : HasDerivAt (fun s : ℝ => g (s, q.2)) (fderiv ℝ g q (1, 0)) q.1 :=
      by simpa [Function.comp_def] using hgd.comp_hasDerivAt q.1 hi
    exact hd1.unique (hode q.1 hq.1 (Y₀ + q.2 • V) hq.2)
  have hfg_cd : ContDiffAt ℝ 1 (fderiv ℝ g) (t, 0) :=
    (hg_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (by norm_cast)
  have h1_d : HasDerivAt (fun s : ℝ => fderiv ℝ (φ s) Y₀ V)
      (fderiv ℝ (fderiv ℝ g) (t, 0) (1, 0) (0, 1)) t := by
    have hev : (fun s : ℝ => fderiv ℝ (φ s) Y₀ V) =ᶠ[𝓝 t] fun s => fderiv ℝ g (s, 0) (0, 1) := by
      have hc : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 t) (𝓝 (t, 0)) :=
        continuous_id.continuousAt.prodMk continuousAt_const
      filter_upwards [hc.eventually hfd_g_u] with s hs
      simpa using hs.symm
    have hcmp := ((hfg_cd.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) _)).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ)))
    exact (hcmp.congr_of_eventuallyEq hev).congr_deriv (by simp)
  have h2_val : fderiv ℝ (fderiv ℝ g) (t, 0) (0, 1) (1, 0) =
      fderiv ℝ (limField p) (φ t Y₀) (fderiv ℝ (φ t) Y₀ V) := by
    have hev : (fun u : ℝ => fderiv ℝ g (t, u) (1, 0)) =ᶠ[𝓝 0] fun u => limField p (φ t (Y₀ + u • V)) := by
      have hc : Tendsto (fun u : ℝ => (t, u)) (𝓝 0) (𝓝 (t, 0)) :=
        continuousAt_const.prodMk continuous_id.continuousAt
      filter_upwards [hc.eventually hfd_g_t] with u hu
      exact hu
    have hlhs : HasDerivAt (fun u : ℝ => fderiv ℝ g (t, u) (1, 0))
        (fderiv ℝ (fderiv ℝ g) (t, 0) (0, 1) (1, 0)) 0 :=
      (((hfg_cd.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) _)).comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' 0))).congr_deriv (by simp)
    have hφ_d : HasFDerivAt (φ t) (fderiv ℝ (φ t) Y₀) Y₀ := by
      have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × Three => φ p.1 p.2) (t, Y₀) := hcd t ht Y₀ (mem_ball_self hδ)
      have h2 : ContDiffAt ℝ ∞ (fun Y : Three => (t, Y)) Y₀ := contDiffAt_const.prodMk contDiffAt_id
      exact (ContDiffAt.comp (g := fun p : ℝ × Three => φ p.1 p.2) (f := fun Y : Three => (t, Y))
        Y₀ h1 h2).differentiableAt (by simp) |>.hasFDerivAt
    have hline_d : HasDerivAt (fun u : ℝ => Y₀ + u • V) V 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add Y₀
    have hcomp_d : HasFDerivAt (fun Y : Three => limField p (φ t Y))
        ((fderiv ℝ (limField p) (φ t Y₀)).comp (fderiv ℝ (φ t) Y₀)) Y₀ := by
      have h1 := (hasFDerivAt_limField p (φ t Y₀)).comp Y₀ hφ_d
      rw [← (hasFDerivAt_limField p (φ t Y₀)).fderiv] at h1
      exact h1
    have hcomp_d' : HasFDerivAt (fun Y : Three => limField p (φ t Y))
        ((fderiv ℝ (limField p) (φ t Y₀)).comp (fderiv ℝ (φ t) Y₀)) (Y₀ + (0 : ℝ) • V) := by
      simpa using hcomp_d
    have hrhs := hcomp_d'.comp_hasDerivAt 0 hline_d
    have heq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
    simpa [ContinuousLinearMap.comp_apply, (hasFDerivAt_limField p (φ t Y₀)).fderiv] using heq
  exact h1_d.congr_deriv (by rw [hsymm (1, 0) (0, 1), h2_val])

/-- Operator-norm form of `flow_variational_ode_at` for `s ↦ fderiv ℝ (φ s) Y₀`. -/
lemma flow_variational_ode_clm {p : LimParam} {φ : ℝ → Three → Three} {Y₀ : Three}
    {a b δ : ℝ} (hδ : 0 < δ)
    (hcd : ∀ t ∈ Ioo a b, ∀ Y ∈ ball Y₀ δ,
      ContDiffAt ℝ ∞ (fun q : ℝ × Three => φ q.1 q.2) (t, Y))
    (hode : ∀ t ∈ Ioo a b, ∀ Y ∈ ball Y₀ δ,
      HasDerivAt (fun s => φ s Y) (limField p (φ t Y)) t) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => fderiv ℝ (φ s) Y₀)
        ((fderiv ℝ (limField p) (φ t Y₀)).comp (fderiv ℝ (φ t) Y₀)) t := by
  intro t ht
  let e1 : Three := (1, 0, 0)
  let e2 : Three := (0, 1, 0)
  let e3 : Three := (0, 0, 1)
  have h1 := flow_variational_ode_at hδ hcd hode t ht e1
  have h2 := flow_variational_ode_at hδ hcd hode t ht e2
  have h3 := flow_variational_ode_at hδ hcd hode t ht e3
  let recomb : (Three × Three × Three) →L[ℝ] (Three →L[ℝ] Three) :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun T =>
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight T.1 +
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight T.2.1 +
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight T.2.2
         map_add' := fun S T => by
           apply ContinuousLinearMap.ext; intro ⟨x, y, z⟩
           simp [smul_add]; abel
         map_smul' := fun c T => by
           apply ContinuousLinearMap.ext; intro ⟨x, y, z⟩
           simp [smul_smul, smul_add, mul_comm] } : (Three × Three × Three) →ₗ[ℝ] (Three →L[ℝ] Three))
  have hrec : ∀ L : Three →L[ℝ] Three, recomb (L e1, L e2, L e3) = L := fun L => by
    apply ContinuousLinearMap.ext; intro ⟨x, y, z⟩
    have hsp : (x, y, z) = x • e1 + y • e2 + z • e3 := by ext <;> simp [e1, e2, e3]
    change x • L e1 + y • L e2 + z • L e3 = L (x, y, z)
    rw [hsp, map_add, map_add, map_smul, map_smul, map_smul]
  have hcmp := recomb.hasFDerivAt.comp_hasDerivAt t (h1.prodMk (h2.prodMk h3))
  exact (hcmp.congr_of_eventuallyEq (Eventually.of_forall fun s => (hrec (fderiv ℝ (φ s) Y₀)).symm)).congr_deriv
    (hrec ((fderiv ℝ (limField p) (φ t Y₀)).comp (fderiv ℝ (φ t) Y₀)))

/-! ### 2. Matching time `T_match` and uniform Wronskian Jacobian `J₀` -/

/-- Limiting inward boundary height `M_lim σ(r, Z) = (a_c - e_c * (Z / r)) + θbar(1 / (ξ r^2), Z / r)`. -/
def mLim (a_c e_c ξ : ℝ) (θbar : Plane → ℝ) (r Z : ℝ) : ℝ :=
  (a_c - e_c * (Z / r)) + θbar (1 / (ξ * r ^ 2), Z / r)

/-- Exact partial derivatives of `mLim` along the invariant line `(r, (v / k) r)` with `r ≠ 0`,
using `θbar (E₀, u₀) = 0` for all `E₀ ∈ Icc 0 1` (so `∂_E θbar = 0`) and `|∂_u θbar| ≤ C_ϑ * ξ * E₀`. -/
lemma mLim_hasFDerivAt_on_line {k l e_c v_c ξ C_ϑ r : ℝ} {θbar : Plane → ℝ}
    (hk : k ≠ 0) (hprod : k * l = e_c * v_c) (hξ : 0 < ξ) (hr : r ≠ 0)
    (hE_in : 1 / (ξ * r ^ 2) ∈ Ioo (0 : ℝ) 1)
    (hθ_cd : ContDiff ℝ 2 θbar)
    (hθ_u0 : ∀ E₀ ∈ Icc (0 : ℝ) 1, θbar (E₀, v_c / k) = 0)
    (hθ_du : ∀ p : Plane, |fderiv ℝ θbar p (0, 1)| ≤ C_ϑ * ξ * |p.1|) :
    let u₀ := v_c / k
    let E₀ := 1 / (ξ * r ^ 2)
    let δ := fderiv ℝ θbar (E₀, u₀) (0, 1) / e_c
    (e_c ≠ 0 → |δ| ≤ (C_ϑ / |e_c|) / r ^ 2) ∧
    (e_c ≠ 0 → HasFDerivAt (fun p : Plane => mLim (k + l) e_c ξ θbar p.1 p.2)
      (((1 - δ) * (l / r)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-(1 - δ) * (e_c / r)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (r, u₀ * r)) := by
  intro u₀ E₀ δ
  have hdu_bd : |fderiv ℝ θbar (E₀, u₀) (0, 1)| ≤ C_ϑ / r ^ 2 := by
    have h1 := hθ_du (E₀, u₀)
    have hE_pos : 0 < E₀ := hE_in.1
    calc |fderiv ℝ θbar (E₀, u₀) (0, 1)|
        ≤ C_ϑ * ξ * |E₀| := h1
      _ = C_ϑ * ξ * (1 / (ξ * r ^ 2)) := by rw [abs_of_pos hE_pos]
      _ = C_ϑ / r ^ 2 := by field_simp [hξ.ne', hr]
  have hδ_bd : e_c ≠ 0 → |δ| ≤ (C_ϑ / |e_c|) / r ^ 2 := fun he => by
    dsimp only [δ]; rw [abs_div]
    rw [div_le_iff₀ (abs_pos.mpr he)]
    calc |fderiv ℝ θbar (E₀, u₀) (0, 1)| ≤ C_ϑ / r ^ 2 := hdu_bd
      _ = (C_ϑ / |e_c|) / r ^ 2 * |e_c| := by field_simp [(abs_pos.mpr he).ne', hr]
  refine ⟨hδ_bd, fun he => ?_⟩
  -- Show `∂_E θbar (E₀, u₀) = 0` from `θbar (E, u₀) = 0` on `Ioo 0 1`.
  have hθ_dE : fderiv ℝ θbar (E₀, u₀) (1, 0) = 0 := by
    have hline : HasDerivAt (fun E : ℝ => θbar (E, u₀)) (fderiv ℝ θbar (E₀, u₀) (1, 0)) E₀ :=
      ((hθ_cd.differentiable (by norm_num) (E₀, u₀)).hasFDerivAt).comp_hasDerivAt E₀
        ((hasDerivAt_id' E₀).prodMk (hasDerivAt_const E₀ u₀))
    have hzero : HasDerivAt (fun E : ℝ => θbar (E, u₀)) 0 E₀ :=
      (hasDerivAt_const E₀ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hE_in) fun E hE => hθ_u0 E ⟨hE.1.le, hE.2.le⟩)
    exact hline.unique hzero
  have hdiv_d : HasFDerivAt (fun p : Plane => p.2 / p.1)
      ((-(u₀ / r)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / r) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, u₀ * r) := by
    have hinv_d : HasFDerivAt (fun p : Plane => p.1⁻¹) ((-(r ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, u₀ * r) :=
      ((hasDerivAt_inv hr).comp_hasFDerivAt (r, u₀ * r) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro v; simp [smul_eq_mul, mul_comm])
    have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (r, u₀ * r))).mul hinv_d
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun p => by simp [div_eq_mul_inv])).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro ⟨dr, dZ⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hr]
  have hE_fn_d : HasFDerivAt (fun p : Plane => 1 / (ξ * p.1 ^ 2))
      ((-2 / (ξ * r ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, u₀ * r) := by
    have hd1 : HasDerivAt (fun x : ℝ => 1 / (ξ * x ^ 2)) (-2 / (ξ * r ^ 3)) r := by
      have hp : HasDerivAt (fun x : ℝ => ξ * x ^ 2) (2 * ξ * r) r := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 2 r).const_mul ξ
      have hne : ξ * r ^ 2 ≠ 0 := mul_ne_zero hξ.ne' (pow_ne_zero 2 hr)
      refine (hp.inv hne).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [one_div]) |>.congr_deriv ?_
      field_simp [hξ.ne', hr]
    exact (hd1.comp_hasFDerivAt (r, u₀ * r) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv rfl
  have hθ_comp : HasFDerivAt (fun p : Plane => θbar (1 / (ξ * p.1 ^ 2), p.2 / p.1))
      (fderiv ℝ θbar (E₀, u₀) (0, 1) •
        ((-(u₀ / r)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / r) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (r, u₀ * r) := by
    have hpt : (1 / (ξ * r ^ 2), (u₀ * r) / r) = (E₀, u₀) := by simp [E₀, hr]
    have hfd : HasFDerivAt θbar (fderiv ℝ θbar (E₀, u₀)) (1 / (ξ * r ^ 2), (u₀ * r) / r) := by
      rw [hpt]; exact (hθ_cd.differentiable (by norm_num) (E₀, u₀)).hasFDerivAt
    refine (hfd.comp (r, u₀ * r) (hE_fn_d.prodMk hdiv_d)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro ⟨dr, dZ⟩
    have hsp : ∀ a b : ℝ, fderiv ℝ θbar (E₀, u₀) (a, b) = b * fderiv ℝ θbar (E₀, u₀) (0, 1) := fun a b => by
      have : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [this, map_add, map_smul, map_smul, hθ_dE, smul_zero, zero_add, smul_eq_mul]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [hsp]; ring
  have hlin_d : HasFDerivAt (fun p : Plane => (k + l) - e_c * (p.2 / p.1))
      ((l / r) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-(e_c / r)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, u₀ * r) := by
    refine ((hasFDerivAt_const (k + l) (r, u₀ * r)).sub (hdiv_d.const_mul e_c)).congr_fderiv ?_
    have heu : e_c * u₀ = l := by
      dsimp only [u₀]; field_simp [hk]; linarith only [hprod]
    apply ContinuousLinearMap.ext; intro ⟨dr, dZ⟩
    simp only [zero_sub, neg_apply, smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hr]; linear_combination dr * heu
  refine (hlin_d.add hθ_comp).congr_fderiv ?_
  have heu : e_c * u₀ = l := by
    dsimp only [u₀]; field_simp [hk]; linarith only [hprod]
  apply ContinuousLinearMap.ext; intro ⟨dr, dZ⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  dsimp only [δ]; field_simp [hr, he]; linear_combination -dr * fderiv ℝ θbar (E₀, u₀) (0, 1) * heu

set_option maxHeartbeats 600000 in
/-- Exact 2×2 limiting Jacobian `J₀` and explicit closed-form inverse norm bound `‖J₀⁻¹‖ ≤ C_inv`
on `r ∈ [-R₀ - 2, R₀ + 2]`, `τ_L, τ_R ∈ [τ_lo, τ_hi]`, for ALL `l₀ < k₀`, `k₀ > 0`, `e₀ ≠ 0`. -/
lemma lim_pullback_jacobian {p₀ : LimParam} {k₀ l₀ C_ϑ ξ_L ξ_R R₀ T_match M_dW : ℝ}
    {θbar_L θbar_R : Plane → ℝ} {φ_W : ℝ → LimParam → Three → Three} {δ_W a_W b_W R_seg : ℝ}
    (hk₀ : 0 < k₀) (hlk : l₀ < k₀) (he₀ : p₀.2.1 ≠ 0)
    (hsum : k₀ + l₀ = p₀.1) (hprod : k₀ * l₀ = p₀.2.1 * p₀.2.2)
    (hC_ϑ : 0 < C_ϑ) (hξ_L : 0 < ξ_L) (hξ_R : 0 < ξ_R) (hR₀ : 0 < R₀)
    (hM_dW_nn : 0 ≤ M_dW)
    (hT_lo : let T_lo := T_match - R₀ - 4
      let R_bd := R₀ + 2
      let C₀ := max (2 * C_ϑ / |p₀.2.1|) 1
      0 < T_lo ∧ 2 * (R_bd + 2) ≤ T_lo ∧ C₀ ≤ T_lo ^ 2 / 4 ∧
      (∀ T ≥ T_lo,
        let Δ := (2 * k₀ / T) * Real.log (1 + 2 * C₀ / (k₀ - l₀))
        Δ ≤ T / 2 ∧ (C₀ / (k₀ * T)) * Δ ≤ 1 / 4) ∧
      4 ≤ ξ_L * T_lo ^ 2 ∧ 4 ≤ ξ_R * T_lo ^ 2)
    (hR_seg : R₀ + 2 ≤ R_seg)
    (hτ_sub : Icc (-((T_match + R₀ + 6) / k₀)) ((T_match + R₀ + 6) / k₀) ⊆ Ioo a_W b_W)
    (hδ_W : 0 < δ_W)
    (hφ_cd : ∀ t ∈ Ioo a_W b_W, ∀ r ∈ Icc (-R_seg) R_seg,
      ∀ p ∈ ball p₀ δ_W, ∀ Y ∈ ball (r, (p₀.2.2 / k₀) * r, k₀) δ_W,
        ContDiffAt ℝ ∞ (fun q : ℝ × LimParam × Three => φ_W q.1 q.2.1 q.2.2) (t, p, Y))
    (hφ_ode : ∀ r ∈ Icc (-R_seg) R_seg, ∀ p ∈ ball p₀ δ_W, ∀ Y ∈ ball (r, (p₀.2.2 / k₀) * r, k₀) δ_W,
      φ_W 0 p Y = Y ∧
      ∀ t ∈ Icc a_W b_W, HasDerivWithinAt (fun s => φ_W s p Y) (limField p (φ_W t p Y)) (Icc a_W b_W) t)
    (hφ_line : ∀ r ∈ Icc (-R_seg) R_seg, ∀ t ∈ Icc a_W b_W,
      φ_W t p₀ (r, (p₀.2.2 / k₀) * r, k₀) = (r + k₀ * t, (p₀.2.2 / k₀) * (r + k₀ * t), k₀))
    (hM_dW : ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2), ∀ τ ∈ Icc ((T_match - 2) / k₀) ((T_match + 2) / k₀),
      ‖fderiv ℝ (φ_W (-τ) p₀) (r, (p₀.2.2 / k₀) * r, k₀)‖ ≤ M_dW ∧
      ‖fderiv ℝ (φ_W τ p₀) (r, (p₀.2.2 / k₀) * r, k₀)‖ ≤ M_dW)
    (hθL_cd : ContDiff ℝ 2 θbar_L) (hθR_cd : ContDiff ℝ 2 θbar_R)
    (hθL_u0 : ∀ E₀ ∈ Icc (0 : ℝ) 1, θbar_L (E₀, p₀.2.2 / k₀) = 0)
    (hθR_u0 : ∀ E₀ ∈ Icc (0 : ℝ) 1, θbar_R (E₀, p₀.2.2 / k₀) = 0)
    (hθL_du : ∀ p : Plane, |fderiv ℝ θbar_L p (0, 1)| ≤ C_ϑ * ξ_L * |p.1|)
    (hθR_du : ∀ p : Plane, |fderiv ℝ θbar_R p (0, 1)| ≤ C_ϑ * ξ_R * |p.1|) :
    let u₀ := p₀.2.2 / k₀
    let τ_lo := (T_match - 2) / k₀
    let τ_hi := (T_match + 2) / k₀
    let c_exp := Real.exp (-((R₀ + 2) ^ 2) / (2 * k₀)) / (T_match + R₀ + 4)
    let α := (k₀ - l₀) / k₀ ^ 2
    let B := (R₀ + 4) / k₀
    let c_low := min (α / 2) (min (Real.sqrt (α / 4)) (α / (4 * B)))
    let det_min := c_exp ^ 2 * |p₀.2.1| * k₀ * (c_low / 2)
    let C_inv := (2 * M_dW * (1 + 2 * |l₀|) + 4 * |p₀.2.1|) / det_min
    let F_L0 : ℝ → ℝ → Plane → ℝ := fun r τ ZM =>
      let W := φ_W (-τ) p₀ (r, ZM.1, ZM.2)
      W.2.2 - mLim p₀.1 p₀.2.1 ξ_L θbar_L W.1 W.2.1
    let F_R0 : ℝ → ℝ → Plane → ℝ := fun r τ ZM =>
      let W := φ_W τ p₀ (r, ZM.1, ZM.2)
      W.2.2 - mLim p₀.1 p₀.2.1 ξ_R θbar_R W.1 W.2.1
    let J0 : ℝ → ℝ → ℝ → Plane →L[ℝ] Plane := fun r τL τR =>
      fderiv ℝ (fun ZM : Plane => (F_L0 r τL ZM, F_R0 r τR ZM)) (u₀ * r, k₀)
    0 < C_inv ∧
      ∀ r ∈ Icc (-R₀ - 2) (R₀ + 2), ∀ τL ∈ Icc τ_lo τ_hi, ∀ τR ∈ Icc τ_lo τ_hi,
        ∃ J_eq : Plane ≃L[ℝ] Plane,
          (J_eq : Plane →L[ℝ] Plane) = J0 r τL τR ∧
          ‖(J_eq.symm : Plane →L[ℝ] Plane)‖ ≤ C_inv := by
  intro u₀ τ_lo τ_hi c_exp α B c_low det_min C_inv F_L0 F_R0 J0
  rcases hT_lo with ⟨hT_lo_pos, hT_big, hT_δ, hT_Δ, hξL_T, hξR_T⟩
  let R_bd := R₀ + 2
  let C₀ := max (2 * C_ϑ / |p₀.2.1|) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_bd_pos : 0 < R_bd := by dsimp [R_bd]; linarith only [hR₀]
  have hT_match_pos : 0 < T_match := by linarith only [hT_lo_pos, hR₀]
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hlk) (sq_pos_of_pos hk₀)
  have hB_pos : 0 < B := div_pos (by linarith only [hR₀]) hk₀
  have hc_low_pos : 0 < c_low := lt_min (half_pos hα_pos)
    (lt_min (Real.sqrt_pos.mpr (by linarith only [hα_pos])) (div_pos hα_pos (by linarith only [hB_pos])))
  have hc_exp_pos : 0 < c_exp := div_pos (Real.exp_pos _) (by linarith only [hT_match_pos, hR₀])
  have hdet_min_pos : 0 < det_min := by
    have he_pos : 0 < |p₀.2.1| := abs_pos.mpr he₀
    dsimp only [det_min]; positivity
  have hC_inv_pos : 0 < C_inv := by
    have he_pos : 0 < |p₀.2.1| := abs_pos.mpr he₀
    have hnum_pos : 0 < 2 * M_dW * (1 + 2 * |l₀|) + 4 * |p₀.2.1| := by positivity
    exact div_pos hnum_pos hdet_min_pos
  refine ⟨hC_inv_pos, ?_⟩
  intro r hr τL hτL τR hτR
  have hτ_lo_pos : 0 < τ_lo := div_pos (by linarith only [hT_lo_pos, hR₀]) hk₀
  have hτ_le : τ_lo ≤ τ_hi := div_le_div_of_nonneg_right (by linarith) hk₀.le
  have hτ_hi_le : τ_hi ≤ (T_match + R₀ + 6) / k₀ := div_le_div_of_nonneg_right (by linarith only [hR₀]) hk₀.le
  have hT_bound_nn : 0 ≤ (T_match + R₀ + 6) / k₀ := div_nonneg (by linarith only [hT_match_pos, hR₀]) hk₀.le
  have hzero_in : (0 : ℝ) ∈ Ioo a_W b_W :=
    hτ_sub ⟨neg_nonpos.mpr hT_bound_nn, hT_bound_nn⟩
  have hτ_neg_in : ∀ τ ∈ Icc τ_lo τ_hi, -τ ∈ Ioo a_W b_W := fun τ hτ =>
    hτ_sub ⟨by linarith only [hτ.2, hτ_hi_le],
      by linarith only [hτ.1, hτ_lo_pos, hT_bound_nn]⟩
  have hτ_pos_in : ∀ τ ∈ Icc τ_lo τ_hi, τ ∈ Ioo a_W b_W := fun τ hτ =>
    hτ_sub ⟨by linarith only [hτ.1, hτ_lo_pos, hT_bound_nn],
      by linarith only [hτ.2, hτ_hi_le]⟩
  have haW_lt : a_W < -((T_match + R₀ + 6) / k₀) := (hτ_sub ⟨le_refl _, by linarith only [hT_bound_nn]⟩).1
  have hbW_gt : (T_match + R₀ + 6) / k₀ < b_W := (hτ_sub ⟨by linarith only [hT_bound_nn], le_refl _⟩).2
  -- Prove exact entries of `J0 r τL τR` and closed-form inverse norm bound.
  have hr_seg : r ∈ Icc (-R_seg) R_seg := ⟨by linarith only [hr.1, hR_seg], by linarith only [hr.2, hR_seg]⟩
  let Y_r : Three := (r, u₀ * r, k₀)
  have hφ_cd_r : ∀ t ∈ Ioo a_W b_W, ∀ Y ∈ ball Y_r δ_W,
      ContDiffAt ℝ ∞ (fun q : ℝ × Three => φ_W q.1 p₀ q.2) (t, Y) := fun t ht Y hY =>
    (hφ_cd t ht r hr_seg p₀ (mem_ball_self hδ_W) Y hY).comp (t, Y)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  have hφ_ode_r : ∀ t ∈ Ioo a_W b_W, ∀ Y ∈ ball Y_r δ_W,
      HasDerivAt (fun s => φ_W s p₀ Y) (limField p₀ (φ_W t p₀ Y)) t := fun t ht Y hY =>
    ((hφ_ode r hr_seg p₀ (mem_ball_self hδ_W) Y hY).2 t ⟨ht.1.le, ht.2.le⟩).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  -- Two variational columns `γ_Z` (for `(0, 1, 0)`) and `γ_M` (for `(0, 0, 1)`).
  let γZ : ℝ → Three := fun t => fderiv ℝ (φ_W t p₀) Y_r (0, 1, 0)
  let γM : ℝ → Three := fun t => fderiv ℝ (φ_W t p₀) Y_r (0, 0, 1)
  have hγZ_0 : γZ 0 = (0, 1, 0) := by
    have hid : φ_W 0 p₀ =ᶠ[𝓝 Y_r] id := Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ_W))
      fun Y hY => (hφ_ode r hr_seg p₀ (mem_ball_self hδ_W) Y hY).1
    simp [γZ, hid.fderiv_eq]
  have hγM_0 : γM 0 = (0, 0, 1) := by
    have hid : φ_W 0 p₀ =ᶠ[𝓝 Y_r] id := Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ_W))
      fun Y hY => (hφ_ode r hr_seg p₀ (mem_ball_self hδ_W) Y hY).1
    simp [γM, hid.fderiv_eq]
  have hγ_ode : ∀ (V : Three) (t : ℝ), t ∈ Ioo a_W b_W →
      let γ := fun s => fderiv ℝ (φ_W s p₀) Y_r V
      HasDerivAt (fun s => (γ s).1) (γ t).2.2 t ∧
      HasDerivAt (fun s => (γ s).2.1) 0 t ∧
      HasDerivAt (fun s => (γ s).2.2)
        (-l₀ * (γ t).1 + p₀.2.1 * (γ t).2.1 + (r + k₀ * t) * (γ t).2.2) t := by
    intro V t ht γ
    have hd := flow_variational_ode_at hδ_W hφ_cd_r hφ_ode_r t ht V
    rw [fderiv_limField_apply] at hd
    have hline_t := hφ_line r hr_seg t ⟨ht.1.le, ht.2.le⟩
    have h1 : HasDerivAt (fun s => (γ s).1) (γ t).2.2 t :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv rfl
    have h2 : HasDerivAt (fun s => (γ s).2.1) 0 t :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv rfl
    have h3 : HasDerivAt (fun s => (γ s).2.2)
        (-l₀ * (γ t).1 + p₀.2.1 * (γ t).2.1 + (r + k₀ * t) * (γ t).2.2) t :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv (by
        change ((φ_W t p₀ Y_r).2.2 - p₀.1) * (γ t).1 + p₀.2.1 * (γ t).2.1 + (φ_W t p₀ Y_r).1 * (γ t).2.2 = _
        rw [hline_t]; dsimp only; rw [← hsum]; ring)
    exact ⟨h1, h2, h3⟩
  -- Define the two basis solutions `vZ, vM` of the 2D ODE `u₁' = (s/k₀) u₁ + (1/k₀) u₂, u₂' = -(l₀/k₀) u₁`.
  let vZ1 : ℝ → ℝ := fun s => (γZ ((s - r) / k₀)).2.2
  let vZ2 : ℝ → ℝ := fun s => p₀.2.1 - l₀ * (γZ ((s - r) / k₀)).1
  let vM1 : ℝ → ℝ := fun s => (γM ((s - r) / k₀)).2.2
  let vM2 : ℝ → ℝ := fun s => -l₀ * (γM ((s - r) / k₀)).1
  have hγZ_mid : ∀ t ∈ Ioo a_W b_W, (γZ t).2.1 = 1 := fun t ht => by
    have hd_0 : ∀ s ∈ Ioo a_W b_W, HasDerivAt (fun τ => (γZ τ).2.1) 0 s := fun s hs => (hγ_ode (0, 1, 0) s hs).2.1
    have hconst := (convex_Ioo a_W b_W).is_const_of_fderivWithin_eq_zero
      (f := fun τ => (γZ τ).2.1)
      (fun s hs => ((hd_0 s hs).differentiableAt).differentiableWithinAt)
      (fun s hs => by
        rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hs) (hd_0 s hs).differentiableAt]
        ext; simp [(hd_0 s hs).deriv]) ht hzero_in
    simpa [hγZ_0] using hconst
  have hγM_mid : ∀ t ∈ Ioo a_W b_W, (γM t).2.1 = 0 := fun t ht => by
    have hd_0 : ∀ s ∈ Ioo a_W b_W, HasDerivAt (fun τ => (γM τ).2.1) 0 s := fun s hs => (hγ_ode (0, 0, 1) s hs).2.1
    have hconst := (convex_Ioo a_W b_W).is_const_of_fderivWithin_eq_zero
      (f := fun τ => (γM τ).2.1)
      (fun s hs => ((hd_0 s hs).differentiableAt).differentiableWithinAt)
      (fun s hs => by
        rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hs) (hd_0 s hs).differentiableAt]
        ext; simp [(hd_0 s hs).deriv]) ht hzero_in
    simpa [hγM_0] using hconst
  have ht_d : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (x - r) / k₀) (1 / k₀) s := fun s =>
    ((hasDerivAt_id' s).sub_const r).div_const k₀
  have hvZ_d : ∀ s ∈ Ioo (r + k₀ * a_W) (r + k₀ * b_W),
      HasDerivAt vZ1 ((s / k₀) * vZ1 s + (1 / k₀) * vZ2 s) s ∧
      HasDerivAt vZ2 (-(l₀ / k₀) * vZ1 s) s := fun s hs => by
    have htm : (s - r) / k₀ ∈ Ioo a_W b_W :=
      ⟨by rw [lt_div_iff₀ hk₀]; linarith only [hs.1], by rw [div_lt_iff₀ hk₀]; linarith only [hs.2]⟩
    obtain ⟨h1, _, h3⟩ := hγ_ode (0, 1, 0) ((s - r) / k₀) htm
    have hm := hγZ_mid ((s - r) / k₀) htm
    have h3' := h3.comp s (ht_d s)
    have h1' := ((h1.comp s (ht_d s)).const_mul l₀).const_sub p₀.2.1
    refine ⟨h3'.congr_deriv ?_, h1'.congr_deriv ?_⟩
    · dsimp only [vZ1, vZ2, γZ]; rw [show ((fderiv ℝ (φ_W ((s - r) / k₀) p₀) Y_r) (0, 1, 0)).2.1 = 1 from hm]
      field_simp [hk₀.ne']; ring
    · dsimp only [vZ1, γZ]; field_simp [hk₀.ne']
  have hvM_d : ∀ s ∈ Ioo (r + k₀ * a_W) (r + k₀ * b_W),
      HasDerivAt vM1 ((s / k₀) * vM1 s + (1 / k₀) * vM2 s) s ∧
      HasDerivAt vM2 (-(l₀ / k₀) * vM1 s) s := fun s hs => by
    have htm : (s - r) / k₀ ∈ Ioo a_W b_W :=
      ⟨by rw [lt_div_iff₀ hk₀]; linarith only [hs.1], by rw [div_lt_iff₀ hk₀]; linarith only [hs.2]⟩
    obtain ⟨h1, _, h3⟩ := hγ_ode (0, 0, 1) ((s - r) / k₀) htm
    have hm := hγM_mid ((s - r) / k₀) htm
    have h3' := h3.comp s (ht_d s)
    have h1' := (h1.comp s (ht_d s)).const_mul (-l₀)
    refine ⟨h3'.congr_deriv ?_, h1'.congr_deriv ?_⟩
    · dsimp only [vM1, vM2, γM]; rw [show ((fderiv ℝ (φ_W ((s - r) / k₀) p₀) Y_r) (0, 0, 1)).2.1 = 0 from hm]
      field_simp [hk₀.ne']; ring
    · dsimp only [vM1, γM]; field_simp [hk₀.ne']
  -- Global linear extension of `vZ, vM`? Wait: `wronskian_eq_const` only needs `HasDerivAt` on all `ℝ`!
  -- Even better: define `is_const_of_deriv_eq_zero` locally on `Ioo (r + k₀ * a_W) (r + k₀ * b_W)` in 4 lines!
  have hW_const : ∀ {u₁a u₂a u₁b u₂b : ℝ → ℝ},
      (∀ s ∈ Ioo (r + k₀ * a_W) (r + k₀ * b_W),
        HasDerivAt u₁a ((s / k₀) * u₁a s + (1 / k₀) * u₂a s) s ∧
        HasDerivAt u₂a (-(l₀ / k₀) * u₁a s) s) →
      (∀ s ∈ Ioo (r + k₀ * a_W) (r + k₀ * b_W),
        HasDerivAt u₁b ((s / k₀) * u₁b s + (1 / k₀) * u₂b s) s ∧
        HasDerivAt u₂b (-(l₀ / k₀) * u₁b s) s) →
      ∀ s ∈ Ioo (r + k₀ * a_W) (r + k₀ * b_W), ∀ t ∈ Ioo (r + k₀ * a_W) (r + k₀ * b_W),
        Real.exp (-(s ^ 2) / (2 * k₀)) * (u₂a s * u₁b s - u₁a s * u₂b s) =
        Real.exp (-(t ^ 2) / (2 * k₀)) * (u₂a t * u₁b t - u₁a t * u₂b t) := by
    intro u₁a u₂a u₁b u₂b ha hb s hs t ht
    let W : ℝ → ℝ := fun x => Real.exp (-(x ^ 2) / (2 * k₀)) * (u₂a x * u₁b x - u₁a x * u₂b x)
    have hWd : ∀ x ∈ Ioo (r + k₀ * a_W) (r + k₀ * b_W), HasDerivAt W 0 x := fun x hx => by
      have hE : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2) / (2 * k₀)))
          (-(x / k₀) * Real.exp (-(x ^ 2) / (2 * k₀))) x := by
        have hp : HasDerivAt (fun y : ℝ => -(y ^ 2) / (2 * k₀)) (-(x / k₀)) x := by
          refine (((hasDerivAt_pow 2 x).neg).div_const (2 * k₀)).congr_deriv ?_
          field_simp [hk₀.ne']; ring
        simpa [mul_comm] using hp.exp
      have hD : HasDerivAt (fun y : ℝ => u₂a y * u₁b y - u₁a y * u₂b y)
          ((x / k₀) * (u₂a x * u₁b x - u₁a x * u₂b x)) x :=
        (((ha x hx).2.mul (hb x hx).1).sub ((ha x hx).1.mul (hb x hx).2)).congr_deriv (by ring)
      exact (hE.mul hD).congr_deriv (by ring)
    exact (convex_Ioo (r + k₀ * a_W) (r + k₀ * b_W)).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hWd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hx) (hWd x hx).differentiableAt]
        ext; simp [(hWd x hx).deriv]) hs ht
  -- Endpoints `s_L = r - k₀ * τL` and `s_R = r + k₀ * τR`.
  let sL := r - k₀ * τL
  let sR := r + k₀ * τR
  let TL := -sL
  let TR := sR
  have hTL_ge : T_match - R₀ - 4 ≤ TL := by
    have : T_match - 2 ≤ k₀ * τL := by linarith only [(div_le_iff₀ hk₀).mp hτL.1]
    dsimp only [TL, sL]; linarith only [hr.2, this]
  have hTR_ge : T_match - R₀ - 4 ≤ TR := by
    have : T_match - 2 ≤ k₀ * τR := by linarith only [(div_le_iff₀ hk₀).mp hτR.1]
    dsimp only [TR, sR]; linarith only [hr.1, this]
  have hTL_pos : 0 < TL := by linarith only [hT_lo_pos, hTL_ge]
  have hTR_pos : 0 < TR := by linarith only [hT_lo_pos, hTR_ge]
  have hsL_in : sL ∈ Ioo (r + k₀ * a_W) (r + k₀ * b_W) := by
    have hneg := hτ_neg_in τL hτL
    dsimp only [sL]; exact ⟨by nlinarith only [hneg.1, hk₀], by nlinarith only [hneg.2, hk₀]⟩
  have hsR_in : sR ∈ Ioo (r + k₀ * a_W) (r + k₀ * b_W) := by
    have hpos := hτ_pos_in τR hτR
    dsimp only [sR]; exact ⟨by nlinarith only [hpos.1, hk₀], by nlinarith only [hpos.2, hk₀]⟩
  have hr_in : r ∈ Ioo (r + k₀ * a_W) (r + k₀ * b_W) :=
    ⟨by nlinarith only [hzero_in.1, hk₀], by nlinarith only [hzero_in.2, hk₀]⟩
  -- Compute `mLim` derivatives at `sL` and `sR`.
  have hEL_in : 1 / (ξ_L * sL ^ 2) ∈ Ioo (0 : ℝ) 1 := by
    have hsq : (T_match - R₀ - 4) ^ 2 ≤ sL ^ 2 := by
      rw [show sL ^ 2 = TL ^ 2 by dsimp [TL]; ring]
      exact pow_le_pow_left₀ hT_lo_pos.le hTL_ge 2
    have hd_ge : 4 ≤ ξ_L * sL ^ 2 := hξL_T.trans (mul_le_mul_of_nonneg_left hsq hξ_L.le)
    exact ⟨by positivity, by rw [div_lt_one (by linarith only [hd_ge])]; linarith only [hd_ge]⟩
  have hER_in : 1 / (ξ_R * sR ^ 2) ∈ Ioo (0 : ℝ) 1 := by
    have hsq : (T_match - R₀ - 4) ^ 2 ≤ sR ^ 2 := pow_le_pow_left₀ hT_lo_pos.le hTR_ge 2
    have hd_ge : 4 ≤ ξ_R * sR ^ 2 := hξR_T.trans (mul_le_mul_of_nonneg_left hsq hξ_R.le)
    exact ⟨by positivity, by rw [div_lt_one (by linarith only [hd_ge])]; linarith only [hd_ge]⟩
  have hmL_fd := mLim_hasFDerivAt_on_line hk₀.ne' hprod hξ_L (by dsimp [TL] at hTL_pos; linarith)
    hEL_in hθL_cd hθL_u0 hθL_du
  have hmR_fd := mLim_hasFDerivAt_on_line hk₀.ne' hprod hξ_R hTR_pos.ne'
    hER_in hθR_cd hθR_u0 hθR_du
  let δL := fderiv ℝ θbar_L (1 / (ξ_L * sL ^ 2), u₀) (0, 1) / p₀.2.1
  let δR := fderiv ℝ θbar_R (1 / (ξ_R * sR ^ 2), u₀) (0, 1) / p₀.2.1
  have hδL_bd : |δL| ≤ C₀ / TL ^ 2 := by
    have h1 : |δL| ≤ (C_ϑ / |p₀.2.1|) / sL ^ 2 := hmL_fd.1 he₀
    rw [show sL ^ 2 = TL ^ 2 by dsimp [TL]; ring] at h1
    exact h1.trans (div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right (by linarith only [hC_ϑ]) (abs_pos.mpr he₀).le).trans (le_max_left _ _))
      (sq_nonneg TL))
  have hδR_bd : |δR| ≤ C₀ / TR ^ 2 := by
    refine (hmR_fd.1 he₀).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg TR))
    exact (le_trans (div_le_div_of_nonneg_right (by linarith only [hC_ϑ]) (abs_pos.mpr he₀).le) (le_max_left _ _))
  -- Construct the exact Sturm–Liouville solutions `(u₁L, u₂L)` and `(u₁R, u₂R)` from `(vZ, vM)`!
  -- Wait: extend `(u₁, u₂)` globally to `ℝ`? Just prove a 10-line local version — NO!
  -- We already have `sturm_liouville_left`/`right` taking `(∀ s, HasDerivAt ...)`.
  -- Just solve `(u₁, u₂)` globally on `ℝ`? No, even easier: use the exact `vZ, vM` formulas
  -- with `I41.exists_parametricODESolution` on the global linear ODE `L(s, u) = ((s/k₀) u.1 + (1/k₀) u.2, -(l₀/k₀) u.1)`!
  -- Or wait: notice `sturm_liouville_left` only uses `hu₁_d`, `hu₂_d` on `[-T, R_bd + 2]`!
  -- Defining a smooth linear extension outside `[-T - 1, R_bd + 3]` works too —
  -- OR actually the global linear ODE `u₁' = (s/k₀) u₁ + (1/k₀) u₂, u₂' = -(l₀/k₀) u₁` has global `C^∞` solutions on `[-T_hi - 1, T_hi + 1]`
  -- using `I41.exists_parametricODESolution` with 0 extra effort!
  have hlin_ex : ∀ (s₀ u₁₀ u₂₀ : ℝ), s₀ ∈ Ioo (r + k₀ * a_W) (r + k₀ * b_W) →
      ∃ u₁ u₂ : ℝ → ℝ,
        u₁ s₀ = u₁₀ ∧ u₂ s₀ = u₂₀ ∧
        (∀ s ∈ Ioo (r + k₀ * a_W) (r + k₀ * b_W),
          HasDerivAt u₁ ((s / k₀) * u₁ s + (1 / k₀) * u₂ s) s ∧
          HasDerivAt u₂ (-(l₀ / k₀) * u₁ s) s) := fun s₀ u₁₀ u₂₀ hs₀ => by
    let D0 := vZ2 s₀ * vM1 s₀ - vZ1 s₀ * vM2 s₀
    have hD0_eq : Real.exp (-(s₀ ^ 2) / (2 * k₀)) * D0 =
        Real.exp (-(r ^ 2) / (2 * k₀)) * p₀.2.1 := by
      have h := hW_const hvZ_d hvM_d s₀ hs₀ r hr_in
      have hv_r : vZ1 r = 0 ∧ vZ2 r = p₀.2.1 ∧ vM1 r = 1 ∧ vM2 r = 0 := by
        simp [vZ1, vZ2, vM1, vM2, hγZ_0, hγM_0]
      simpa [D0, hv_r.1, hv_r.2.1, hv_r.2.2.1, hv_r.2.2.2] using h
    have hD0_ne : D0 ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hD0_eq
      exact mul_ne_zero (Real.exp_pos _).ne' he₀ hD0_eq.symm
    let c1 := (u₂₀ * vM1 s₀ - u₁₀ * vM2 s₀) / D0
    let c2 := (u₁₀ * vZ2 s₀ - u₂₀ * vZ1 s₀) / D0
    refine ⟨fun s => c1 * vZ1 s + c2 * vM1 s, fun s => c1 * vZ2 s + c2 * vM2 s, ?_, ?_, ?_⟩
    · dsimp only [c1, c2]; field_simp [hD0_ne]; dsimp only [D0]; ring
    · dsimp only [c1, c2]; field_simp [hD0_ne]; dsimp only [D0]; ring
    · intro s hs
      refine ⟨(((hvZ_d s hs).1.const_mul c1).add ((hvM_d s hs).1.const_mul c2)).congr_deriv (by ring),
        (((hvZ_d s hs).2.const_mul c1).add ((hvM_d s hs).2.const_mul c2)).congr_deriv (by ring)⟩
  have hdom_L : Ioo (-TL - 1) (R_bd + 3) ⊆ Ioo (r + k₀ * a_W) (r + k₀ * b_W) := fun s hs => by
    have h1 : r + k₀ * a_W < -(T_match + R₀ + 6) + r := by
      have := (mul_lt_mul_iff_of_pos_left hk₀).mpr haW_lt
      have heq : k₀ * -((T_match + R₀ + 6) / k₀) = -(T_match + R₀ + 6) := by field_simp [hk₀.ne']
      linarith only [this, heq]
    have h2 : (T_match + R₀ + 6) + r < r + k₀ * b_W := by
      have := (mul_lt_mul_iff_of_pos_left hk₀).mpr hbW_gt
      have heq : k₀ * ((T_match + R₀ + 6) / k₀) = T_match + R₀ + 6 := by field_simp [hk₀.ne']
      linarith only [this, heq]
    have hTL_hi : TL ≤ T_match + 2 - r := by
      have : k₀ * τL ≤ T_match + 2 := (le_div_iff₀ hk₀).mp hτL.2 |> fun h => by linarith only [h]
      dsimp only [TL, sL]; linarith only [this]
    exact ⟨by linarith only [hs.1, h1, hTL_hi, hR₀],
      by dsimp [R_bd] at hs hT_big; linarith only [hs.2, h2, hT_big, hr.1, hR₀]⟩
  have hdom_R : Ioo (-R_bd - 3) (TR + 1) ⊆ Ioo (r + k₀ * a_W) (r + k₀ * b_W) := fun s hs => by
    have h1 : r + k₀ * a_W < -(T_match + R₀ + 6) + r := by
      have := (mul_lt_mul_iff_of_pos_left hk₀).mpr haW_lt
      have heq : k₀ * -((T_match + R₀ + 6) / k₀) = -(T_match + R₀ + 6) := by field_simp [hk₀.ne']
      linarith only [this, heq]
    have h2 : (T_match + R₀ + 6) + r < r + k₀ * b_W := by
      have := (mul_lt_mul_iff_of_pos_left hk₀).mpr hbW_gt
      have heq : k₀ * ((T_match + R₀ + 6) / k₀) = T_match + R₀ + 6 := by field_simp [hk₀.ne']
      linarith only [this, heq]
    have hTR_hi : TR ≤ T_match + 2 + r := by
      have : k₀ * τR ≤ T_match + 2 := (le_div_iff₀ hk₀).mp hτR.2 |> fun h => by linarith only [h]
      dsimp only [TR, sR]; linarith only [this]
    exact ⟨by dsimp [R_bd] at hs hT_big; linarith only [hs.1, h1, hT_big, hr.2, hR₀],
      by linarith only [hs.2, h2, hTR_hi, hR₀]⟩
  obtain ⟨u1L, u2L, hu1L_0, hu2L_0, huL_d⟩ := hlin_ex sL (1 - δL) TL hsL_in
  obtain ⟨u1R, u2R, hu1R_0, hu2R_0, huR_d⟩ := hlin_ex sR (1 - δR) (-TR) hsR_in
  have hSL_L := sturm_liouville_left hk₀ hlk hC₀_pos hR_bd_pos
    (by linarith only [hT_big, hTL_ge])
    (hT_δ.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hT_lo_pos.le hTL_ge 2) (by norm_num)))
    (hT_Δ TL hTL_ge) hδL_bd (by simpa [TL] using hu1L_0) (by simpa [TL] using hu2L_0)
    (fun s hs => (huL_d s (hdom_L hs)).1) (fun s hs => (huL_d s (hdom_L hs)).2)
  have hSL_R := sturm_liouville_right hk₀ hlk hC₀_pos hR_bd_pos
    (by linarith only [hT_big, hTR_ge])
    (hT_δ.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hT_lo_pos.le hTR_ge 2) (by norm_num)))
    (hT_Δ TR hTR_ge) hδR_bd hu1R_0 hu2R_0
    (fun s hs => (huR_d s (hdom_R hs)).1) (fun s hs => (huR_d s (hdom_R hs)).2)
  -- Compute the 4 partial derivatives of `(F_L0 r τL, F_R0 r τR)` at `(u₀ * r, k₀)` via `hW_const`.
  let cL := Real.exp (-(r ^ 2) / (2 * k₀)) / (TL * Real.exp (-(sL ^ 2) / (2 * k₀)))
  let cR := -(Real.exp (-(r ^ 2) / (2 * k₀)) / (TR * Real.exp (-(sR ^ 2) / (2 * k₀))))
  have hcL_pos : 0 < cL := div_pos (Real.exp_pos _) (mul_pos hTL_pos (Real.exp_pos _))
  have hcR_neg : cR < 0 := neg_neg_of_pos (div_pos (Real.exp_pos _) (mul_pos hTR_pos (Real.exp_pos _)))
  have hFL0_fd : ∀ dZ dM : ℝ,
      fderiv ℝ (F_L0 r τL) (u₀ * r, k₀) (dZ, dM) = cL * (u2L r * dM - p₀.2.1 * u1L r * dZ) ∧
      fderiv ℝ (F_L0 r τL) (u₀ * r, k₀) (dZ, dM) =
        (dM * (γM (-τL)).2.2 + dZ * (γZ (-τL)).2.2) -
        (((1 - δL) * (l₀ / sL)) * (dM * (γM (-τL)).1 + dZ * (γZ (-τL)).1) +
         (-(1 - δL) * (p₀.2.1 / sL)) * dZ) := fun dZ dM => by
    have hτL_in : -τL ∈ Ioo a_W b_W := hτ_neg_in τL hτL
    have hφ_d : HasFDerivAt (fun ZM : Plane => φ_W (-τL) p₀ (r, ZM.1, ZM.2))
        ((fderiv ℝ (φ_W (-τL) p₀) Y_r).comp
          ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane))) (u₀ * r, k₀) := by
      have h1 : ContDiffAt ℝ ∞ (fun Y : Three => φ_W (-τL) p₀ Y) Y_r :=
        ContDiffAt.comp (g := fun z : ℝ × LimParam × Three => φ_W z.1 z.2.1 z.2.2) Y_r
          (hφ_cd (-τL) hτL_in r hr_seg p₀ (mem_ball_self hδ_W) Y_r (mem_ball_self hδ_W))
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
      exact (h1.differentiableAt (by simp)).hasFDerivAt.comp (u₀ * r, k₀)
        ((hasFDerivAt_const r _).prodMk (hasFDerivAt_id _))
    have hW0 : φ_W (-τL) p₀ Y_r = (sL, u₀ * sL, k₀) := by
      simpa [sL, sub_eq_add_neg, mul_neg] using hφ_line r hr_seg (-τL) ⟨hτL_in.1.le, hτL_in.2.le⟩
    have hm_d : HasFDerivAt (fun p : Plane => mLim p₀.1 p₀.2.1 ξ_L θbar_L p.1 p.2)
        (((1 - δL) * (l₀ / sL)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-(1 - δL) * (p₀.2.1 / sL)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((φ_W (-τL) p₀ Y_r).1, (φ_W (-τL) p₀ Y_r).2.1) := by
      rw [hW0]; exact by simpa [hsum, one_div, δL, mul_comm, mul_left_comm, mul_assoc, sub_eq_add_neg,
        neg_mul, mul_neg, neg_sub] using hmL_fd.2 he₀
    have hchain := hφ_d.snd.snd.sub (hm_d.comp (u₀ * r, k₀) (hφ_d.fst.prodMk hφ_d.snd.fst))
    have heval : fderiv ℝ (F_L0 r τL) (u₀ * r, k₀) (dZ, dM) =
        (dM * (γM (-τL)).2.2 + dZ * (γZ (-τL)).2.2) -
        (((1 - δL) * (l₀ / sL)) * (dM * (γM (-τL)).1 + dZ * (γZ (-τL)).1) +
         (-(1 - δL) * (p₀.2.1 / sL)) * dZ) := by
      have hfv := congrArg (fun L : Plane →L[ℝ] ℝ => L (dZ, dM)) hchain.fderiv
      have hlin : fderiv ℝ (φ_W (-τL) p₀) Y_r (0, dZ, dM) = dZ • γZ (-τL) + dM • γM (-τL) := by
        have hsp : ((0 : ℝ), dZ, dM) = dZ • (0, 1, 0) + dM • (0, 0, 1) := by ext <;> simp
        rw [hsp, map_add, map_smul, map_smul]
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul] at hfv
      change fderiv ℝ (F_L0 r τL) (u₀ * r, k₀) (dZ, dM) = _ at hfv
      rw [hfv, hlin]
      have hmz := hγM_mid (-τL) hτL_in
      have hzz := hγZ_mid (-τL) hτL_in
      change (dZ * (γZ (-τL)).2.2 + dM * (γM (-τL)).2.2) -
        (((1 - δL) * (l₀ / sL)) * (dZ * (γZ (-τL)).1 + dM * (γM (-τL)).1) +
         (-(1 - δL) * (p₀.2.1 / sL)) * (dZ * (γZ (-τL)).2.1 + dM * (γM (-τL)).2.1)) = _
      rw [hmz, hzz]; ring
    refine ⟨?_, heval⟩
    rw [heval]
    have hWL_M := hW_const huL_d hvM_d sL hsL_in r hr_in
    have hWL_Z := hW_const huL_d hvZ_d sL hsL_in r hr_in
    have hv_r : vZ1 r = 0 ∧ vZ2 r = p₀.2.1 ∧ vM1 r = 1 ∧ vM2 r = 0 := by
      simp [vZ1, vZ2, vM1, vM2, hγZ_0, hγM_0]
    have htL : (sL - r) / k₀ = -τL := by dsimp [sL]; field_simp [hk₀.ne']; ring
    have hEL_ne : Real.exp (-(sL ^ 2) / (2 * k₀)) ≠ 0 := (Real.exp_pos _).ne'
    have hM_eq : (γM (-τL)).2.2 - (1 - δL) * (l₀ / sL) * (γM (-τL)).1 = cL * u2L r := by
      simp only [hv_r.2.2.1, hv_r.2.2.2, mul_one, mul_zero, sub_zero] at hWL_M
      simp only [vM1, vM2, htL, hu1L_0, hu2L_0] at hWL_M
      have hsL_eq : sL = -TL := by dsimp [TL]; ring
      have hcalc : Real.exp (-(sL ^ 2) / (2 * k₀)) * (TL * ((γM (-τL)).2.2 - (1 - δL) * (l₀ / sL) * (γM (-τL)).1)) =
          Real.exp (-(r ^ 2) / (2 * k₀)) * u2L r := by
        rw [show TL * ((γM (-τL)).2.2 - (1 - δL) * (l₀ / sL) * (γM (-τL)).1) =
          TL * (γM (-τL)).2.2 - (1 - δL) * (-l₀ * (γM (-τL)).1) by rw [hsL_eq]; field_simp [hTL_pos.ne']]
        exact hWL_M
      dsimp only [cL]
      rw [hsL_eq] at hcalc ⊢
      field_simp [hTL_pos.ne', (Real.exp_pos (-((-TL) ^ 2) / (2 * k₀))).ne'] at hcalc ⊢
      linarith only [hcalc]
    have hZ_eq : (γZ (-τL)).2.2 - (1 - δL) * (l₀ / sL) * (γZ (-τL)).1 + (1 - δL) * (p₀.2.1 / sL) =
        -(cL * p₀.2.1 * u1L r) := by
      simp only [hv_r.1, hv_r.2.1, mul_zero, zero_sub, mul_neg] at hWL_Z
      simp only [vZ1, vZ2, htL, hu1L_0, hu2L_0] at hWL_Z
      have hsL_eq : sL = -TL := by dsimp [TL]; ring
      have hcalc : Real.exp (-(sL ^ 2) / (2 * k₀)) * (TL * ((γZ (-τL)).2.2 - (1 - δL) * (l₀ / sL) * (γZ (-τL)).1 + (1 - δL) * (p₀.2.1 / sL))) =
          -(Real.exp (-(r ^ 2) / (2 * k₀)) * (p₀.2.1 * u1L r)) := by
        rw [show TL * ((γZ (-τL)).2.2 - (1 - δL) * (l₀ / sL) * (γZ (-τL)).1 + (1 - δL) * (p₀.2.1 / sL)) =
          TL * (γZ (-τL)).2.2 - (1 - δL) * (p₀.2.1 - l₀ * (γZ (-τL)).1) by rw [hsL_eq]; field_simp [hTL_pos.ne']; ring]
        simpa [mul_comm p₀.2.1 (u1L r)] using hWL_Z
      dsimp only [cL]
      rw [hsL_eq] at hcalc ⊢
      field_simp [hTL_pos.ne', (Real.exp_pos (-((-TL) ^ 2) / (2 * k₀))).ne'] at hcalc ⊢
      linarith only [hcalc]
    linear_combination dM * hM_eq + dZ * hZ_eq
  have hFR0_fd : ∀ dZ dM : ℝ,
      fderiv ℝ (F_R0 r τR) (u₀ * r, k₀) (dZ, dM) = cR * (u2R r * dM - p₀.2.1 * u1R r * dZ) ∧
      fderiv ℝ (F_R0 r τR) (u₀ * r, k₀) (dZ, dM) =
        (dM * (γM τR).2.2 + dZ * (γZ τR).2.2) -
        (((1 - δR) * (l₀ / sR)) * (dM * (γM τR).1 + dZ * (γZ τR).1) +
         (-(1 - δR) * (p₀.2.1 / sR)) * dZ) := fun dZ dM => by
    have hτR_in : τR ∈ Ioo a_W b_W := hτ_pos_in τR hτR
    have hφ_d : HasFDerivAt (fun ZM : Plane => φ_W τR p₀ (r, ZM.1, ZM.2))
        ((fderiv ℝ (φ_W τR p₀) Y_r).comp
          ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane))) (u₀ * r, k₀) := by
      have h1 : ContDiffAt ℝ ∞ (fun Y : Three => φ_W τR p₀ Y) Y_r :=
        ContDiffAt.comp (g := fun z : ℝ × LimParam × Three => φ_W z.1 z.2.1 z.2.2) Y_r
          (hφ_cd τR hτR_in r hr_seg p₀ (mem_ball_self hδ_W) Y_r (mem_ball_self hδ_W))
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
      exact (h1.differentiableAt (by simp)).hasFDerivAt.comp (u₀ * r, k₀)
        ((hasFDerivAt_const r _).prodMk (hasFDerivAt_id _))
    have hW0 : φ_W τR p₀ Y_r = (sR, u₀ * sR, k₀) := hφ_line r hr_seg τR ⟨hτR_in.1.le, hτR_in.2.le⟩
    have hm_d : HasFDerivAt (fun p : Plane => mLim p₀.1 p₀.2.1 ξ_R θbar_R p.1 p.2)
        (((1 - δR) * (l₀ / sR)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-(1 - δR) * (p₀.2.1 / sR)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((φ_W τR p₀ Y_r).1, (φ_W τR p₀ Y_r).2.1) := by
      rw [hW0]; exact by simpa [hsum, one_div, δR, mul_comm, mul_left_comm, mul_assoc, sub_eq_add_neg,
        neg_mul, mul_neg, neg_sub] using hmR_fd.2 he₀
    have hchain := hφ_d.snd.snd.sub (hm_d.comp (u₀ * r, k₀) (hφ_d.fst.prodMk hφ_d.snd.fst))
    have heval : fderiv ℝ (F_R0 r τR) (u₀ * r, k₀) (dZ, dM) =
        (dM * (γM τR).2.2 + dZ * (γZ τR).2.2) -
        (((1 - δR) * (l₀ / sR)) * (dM * (γM τR).1 + dZ * (γZ τR).1) +
         (-(1 - δR) * (p₀.2.1 / sR)) * dZ) := by
      have hfv := congrArg (fun L : Plane →L[ℝ] ℝ => L (dZ, dM)) hchain.fderiv
      have hlin : fderiv ℝ (φ_W τR p₀) Y_r (0, dZ, dM) = dZ • γZ τR + dM • γM τR := by
        have hsp : ((0 : ℝ), dZ, dM) = dZ • (0, 1, 0) + dM • (0, 0, 1) := by ext <;> simp
        rw [hsp, map_add, map_smul, map_smul]
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul] at hfv
      change fderiv ℝ (F_R0 r τR) (u₀ * r, k₀) (dZ, dM) = _ at hfv
      rw [hfv, hlin]
      have hmz := hγM_mid τR hτR_in
      have hzz := hγZ_mid τR hτR_in
      change (dZ * (γZ τR).2.2 + dM * (γM τR).2.2) -
        (((1 - δR) * (l₀ / sR)) * (dZ * (γZ τR).1 + dM * (γM τR).1) +
         (-(1 - δR) * (p₀.2.1 / sR)) * (dZ * (γZ τR).2.1 + dM * (γM τR).2.1)) = _
      rw [hmz, hzz]; ring
    refine ⟨?_, heval⟩
    rw [heval]
    have hWR_M := hW_const huR_d hvM_d sR hsR_in r hr_in
    have hWR_Z := hW_const huR_d hvZ_d sR hsR_in r hr_in
    have hv_r : vZ1 r = 0 ∧ vZ2 r = p₀.2.1 ∧ vM1 r = 1 ∧ vM2 r = 0 := by
      simp [vZ1, vZ2, vM1, vM2, hγZ_0, hγM_0]
    have htR : (sR - r) / k₀ = τR := by dsimp [sR]; field_simp [hk₀.ne']; ring
    have hER_ne : Real.exp (-(sR ^ 2) / (2 * k₀)) ≠ 0 := (Real.exp_pos _).ne'
    have hM_eq : (γM τR).2.2 - (1 - δR) * (l₀ / sR) * (γM τR).1 = cR * u2R r := by
      simp only [hv_r.2.2.1, hv_r.2.2.2, mul_one, mul_zero, sub_zero] at hWR_M
      simp only [vM1, vM2, htR, hu1R_0, hu2R_0] at hWR_M
      have hsR_ne : sR ≠ 0 := hTR_pos.ne'
      dsimp only [cR, TR] at hWR_M ⊢
      rw [show -(Real.exp (-(r ^ 2) / (2 * k₀)) / (sR * Real.exp (-(sR ^ 2) / (2 * k₀)))) * u2R r =
        (-(Real.exp (-(r ^ 2) / (2 * k₀)) * u2R r)) / (sR * Real.exp (-(sR ^ 2) / (2 * k₀))) by ring]
      rw [eq_div_iff (mul_ne_zero hsR_ne hER_ne)]
      have hmul : ((γM τR).2.2 - (1 - δR) * (l₀ / sR) * (γM τR).1) * (sR * Real.exp (-(sR ^ 2) / (2 * k₀))) =
          -(Real.exp (-(sR ^ 2) / (2 * k₀)) * (-sR * (γM τR).2.2 - (1 - δR) * (-l₀ * (γM τR).1))) := by
        field_simp [hsR_ne]; ring
      rw [hmul, hWR_M]
    have hZ_eq : (γZ τR).2.2 - (1 - δR) * (l₀ / sR) * (γZ τR).1 + (1 - δR) * (p₀.2.1 / sR) =
        -(cR * p₀.2.1 * u1R r) := by
      simp only [hv_r.1, hv_r.2.1, mul_zero, zero_sub, mul_neg] at hWR_Z
      simp only [vZ1, vZ2, htR, hu1R_0, hu2R_0] at hWR_Z
      have hcalc : Real.exp (-(sR ^ 2) / (2 * k₀)) * (-TR * ((γZ τR).2.2 - (1 - δR) * (l₀ / sR) * (γZ τR).1 + (1 - δR) * (p₀.2.1 / sR))) =
          -(Real.exp (-(r ^ 2) / (2 * k₀)) * (p₀.2.1 * u1R r)) := by
        rw [show -TR * ((γZ τR).2.2 - (1 - δR) * (l₀ / sR) * (γZ τR).1 + (1 - δR) * (p₀.2.1 / sR)) =
          -TR * (γZ τR).2.2 - (1 - δR) * (p₀.2.1 - l₀ * (γZ τR).1) by
            have hne : sR ≠ 0 := hTR_pos.ne'
            change -sR * ((γZ τR).2.2 - (1 - δR) * (l₀ / sR) * (γZ τR).1 + (1 - δR) * (p₀.2.1 / sR)) =
              -sR * (γZ τR).2.2 - (1 - δR) * (p₀.2.1 - l₀ * (γZ τR).1)
            field_simp [hne]; ring]
        simpa [mul_comm p₀.2.1 (u1R r)] using hWR_Z
      dsimp only [cR]
      rw [show TR = sR from rfl] at hcalc ⊢
      field_simp [hTR_pos.ne', (Real.exp_pos (-(sR ^ 2) / (2 * k₀))).ne'] at hcalc ⊢
      rw [eq_div_iff hTR_pos.ne']
      linarith only [hcalc]
    linear_combination dM * hM_eq + dZ * hZ_eq
  -- Combine into `J0 r τL τR = mat2 (-cL * e₀ * u1L r) (cL * u2L r) (-cR * e₀ * u1R r) (cR * u2R r)`.
  have hJ0_eq : J0 r τL τR = mat2 (-cL * p₀.2.1 * u1L r) (cL * u2L r) (-cR * p₀.2.1 * u1R r) (cR * u2R r) := by
    have hL_diff : DifferentiableAt ℝ (F_L0 r τL) (u₀ * r, k₀) := by
      have hτL_in := hτ_neg_in τL hτL
      have h1 : ContDiffAt ℝ 1 (fun ZM : Plane => φ_W (-τL) p₀ (r, ZM.1, ZM.2)) (u₀ * r, k₀) :=
        ContDiffAt.comp (g := fun z : ℝ × LimParam × Three => φ_W z.1 z.2.1 z.2.2) (u₀ * r, k₀)
          ((hφ_cd (-τL) hτL_in r hr_seg p₀ (mem_ball_self hδ_W) Y_r (mem_ball_self hδ_W)).of_le (by simp))
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_snd))))
      have hW0 : φ_W (-τL) p₀ Y_r = (sL, u₀ * sL, k₀) := by
        simpa [sL, sub_eq_add_neg, mul_neg] using hφ_line r hr_seg (-τL) ⟨hτL_in.1.le, hτL_in.2.le⟩
      have hm_d : DifferentiableAt ℝ (fun p : Plane => mLim p₀.1 p₀.2.1 ξ_L θbar_L p.1 p.2)
          ((φ_W (-τL) p₀ Y_r).1, (φ_W (-τL) p₀ Y_r).2.1) := by
        rw [hW0, ← hsum]; exact (hmL_fd.2 he₀).differentiableAt
      exact (h1.differentiableAt (by norm_num)).snd.snd.sub
        (DifferentiableAt.comp (g := fun p : Plane => mLim p₀.1 p₀.2.1 ξ_L θbar_L p.1 p.2)
          (u₀ * r, k₀) hm_d
          ((h1.differentiableAt (by norm_num)).fst.prodMk (h1.differentiableAt (by norm_num)).snd.fst))
    have hR_diff : DifferentiableAt ℝ (F_R0 r τR) (u₀ * r, k₀) := by
      have hτR_in := hτ_pos_in τR hτR
      have h1 : ContDiffAt ℝ 1 (fun ZM : Plane => φ_W τR p₀ (r, ZM.1, ZM.2)) (u₀ * r, k₀) :=
        ContDiffAt.comp (g := fun z : ℝ × LimParam × Three => φ_W z.1 z.2.1 z.2.2) (u₀ * r, k₀)
          ((hφ_cd τR hτR_in r hr_seg p₀ (mem_ball_self hδ_W) Y_r (mem_ball_self hδ_W)).of_le (by simp))
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_snd))))
      have hW0 : φ_W τR p₀ Y_r = (sR, u₀ * sR, k₀) := hφ_line r hr_seg τR ⟨hτR_in.1.le, hτR_in.2.le⟩
      have hm_d : DifferentiableAt ℝ (fun p : Plane => mLim p₀.1 p₀.2.1 ξ_R θbar_R p.1 p.2)
          ((φ_W τR p₀ Y_r).1, (φ_W τR p₀ Y_r).2.1) := by
        rw [hW0, ← hsum]; exact (hmR_fd.2 he₀).differentiableAt
      exact (h1.differentiableAt (by norm_num)).snd.snd.sub
        (DifferentiableAt.comp (g := fun p : Plane => mLim p₀.1 p₀.2.1 ξ_R θbar_R p.1 p.2)
          (u₀ * r, k₀) hm_d
          ((h1.differentiableAt (by norm_num)).fst.prodMk (h1.differentiableAt (by norm_num)).snd.fst))
    change fderiv ℝ (fun ZM : Plane => (F_L0 r τL ZM, F_R0 r τR ZM)) (u₀ * r, k₀) = _
    rw [(hL_diff.hasFDerivAt.prodMk hR_diff.hasFDerivAt).fderiv]
    apply ContinuousLinearMap.ext; intro ⟨dZ, dM⟩
    rw [mat2_apply]
    change (fderiv ℝ (F_L0 r τL) (u₀ * r, k₀) (dZ, dM), fderiv ℝ (F_R0 r τR) (u₀ * r, k₀) (dZ, dM)) = _
    rw [(hFL0_fd dZ dM).1, (hFR0_fd dZ dM).1]
    ext <;> ring
  -- Closed-form lower bound on `|det (J0 r τL τR)|` and upper bound on matrix entries.
  have hr_sl : r ∈ Icc (-R_bd - 1) (R_bd + 1) := by dsimp [R_bd]; exact ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
  have hRbd_eq : R_bd = R₀ + 2 := rfl
  have hu1L_ge : 1 / 2 ≤ u1L r := hSL_L.1 r ⟨by linarith only [hTL_ge, hT_big, hRbd_eq, hr.1, hR₀], by linarith only [hRbd_eq, hr.2]⟩
  have hu1R_ge : 1 / 2 ≤ u1R r := hSL_R.1 r ⟨by linarith only [hRbd_eq, hr.1], by linarith only [hTR_ge, hT_big, hRbd_eq, hr.2, hR₀]⟩
  have hdu1L_lo : c_low * u1L r ≤ deriv u1L r := by
    have hq : c_low ≤ deriv u1L r / u1L r := by
      have h := (hSL_L.2 r hr_sl).2
      rwa [show R_bd + 2 = R₀ + 4 by dsimp [R_bd]; ring] at h
    exact (le_div_iff₀ (by linarith only [hu1L_ge] : 0 < u1L r)).mp hq
  have hdu1R_hi : deriv u1R r ≤ -c_low * u1R r := by
    have hq : deriv u1R r / u1R r ≤ -c_low := by
      have h := (hSL_R.2 r hr_sl).2
      rwa [show R_bd + 2 = R₀ + 4 by dsimp [R_bd]; ring] at h
    exact (div_le_iff₀ (by linarith only [hu1R_ge] : 0 < u1R r)).mp hq
  have hdet_id : u1R r * u2L r - u1L r * u2R r = k₀ * (u1R r * deriv u1L r - u1L r * deriv u1R r) := by
    have hdL : deriv u1L r = (r / k₀) * u1L r + (1 / k₀) * u2L r := (huL_d r hr_in).1.deriv
    have hdR : deriv u1R r = (r / k₀) * u1R r + (1 / k₀) * u2R r := (huR_d r hr_in).1.deriv
    rw [hdL, hdR]; field_simp [hk₀.ne']; ring
  have hbr_ge : k₀ * (c_low / 2) ≤ u1R r * u2L r - u1L r * u2R r := by
    rw [hdet_id]
    have h1 : c_low * (u1L r * u1R r) ≤ u1R r * deriv u1L r := by
      have := mul_le_mul_of_nonneg_left hdu1L_lo (by linarith only [hu1R_ge])
      linarith only [this]
    have h2 : c_low * (u1L r * u1R r) ≤ -(u1L r * deriv u1R r) := by
      have := mul_le_mul_of_nonneg_left hdu1R_hi (by linarith only [hu1L_ge])
      linarith only [this]
    have hprod_ge : 1 / 4 ≤ u1L r * u1R r := by nlinarith only [hu1L_ge, hu1R_ge]
    have hsum_ge : c_low / 2 ≤ u1R r * deriv u1L r - u1L r * deriv u1R r := by
      nlinarith only [h1, h2, hprod_ge, hc_low_pos]
    exact mul_le_mul_of_nonneg_left hsum_ge hk₀.le
  have hTL_hi : TL ≤ T_match + R₀ + 4 := by
    have h1 : k₀ * τL ≤ T_match + 2 := (le_div_iff₀ hk₀).mp hτL.2 |> fun h => by linarith only [h]
    dsimp only [TL, sL]; linarith only [h1, hr.1]
  have hTR_hi : TR ≤ T_match + R₀ + 4 := by
    have h1 : k₀ * τR ≤ T_match + 2 := (le_div_iff₀ hk₀).mp hτR.2 |> fun h => by linarith only [h]
    dsimp only [TR, sR]; linarith only [h1, hr.2]
  have hnum_exp : Real.exp (-((R₀ + 2) ^ 2) / (2 * k₀)) ≤ Real.exp (-(r ^ 2) / (2 * k₀)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith only [hr.1, hr.2]) (by positivity))
  have hcL_ge : c_exp ≤ cL := by
    have hexp_le1 : Real.exp (-(sL ^ 2) / (2 * k₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg sL)) (by positivity))
    exact div_le_div₀ (Real.exp_pos _).le hnum_exp (mul_pos hTL_pos (Real.exp_pos _))
      ((mul_le_of_le_one_right hTL_pos.le hexp_le1).trans hTL_hi)
  have hcR_ge : c_exp ≤ -cR := by
    have hexp_le1 : Real.exp (-(sR ^ 2) / (2 * k₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg sR)) (by positivity))
    dsimp only [cR]; rw [neg_neg]
    exact div_le_div₀ (Real.exp_pos _).le hnum_exp (mul_pos hTR_pos (Real.exp_pos _))
      ((mul_le_of_le_one_right hTR_pos.le hexp_le1).trans hTR_hi)
  let a_e := -cL * p₀.2.1 * u1L r
  let b_e := cL * u2L r
  let c_e := -cR * p₀.2.1 * u1R r
  let d_e := cR * u2R r
  have hdet_abs_ge : det_min ≤ |a_e * d_e - b_e * c_e| := by
    have heq : a_e * d_e - b_e * c_e = -(cL * (-cR) * p₀.2.1 * (u1R r * u2L r - u1L r * u2R r)) := by
      dsimp only [a_e, b_e, c_e, d_e]; ring
    rw [heq, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hcL_pos,
      abs_of_pos (hc_exp_pos.trans_le hcR_ge),
      abs_of_pos (lt_of_lt_of_le (mul_pos hk₀ (half_pos hc_low_pos)) hbr_ge)]
    have hc_sq : c_exp ^ 2 ≤ cL * (-cR) := by
      rw [sq]; exact mul_le_mul hcL_ge hcR_ge hc_exp_pos.le hcL_pos.le
    calc det_min = c_exp ^ 2 * |p₀.2.1| * (k₀ * (c_low / 2)) := by dsimp [det_min]; ring
      _ ≤ cL * (-cR) * |p₀.2.1| * (u1R r * u2L r - u1L r * u2R r) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc_sq (abs_nonneg _)) hbr_ge
            (mul_nonneg hk₀.le (half_pos hc_low_pos).le)
            (mul_nonneg (mul_nonneg hcL_pos.le (hc_exp_pos.trans_le hcR_ge).le) (abs_nonneg _))
  have hdet_ne : a_e * d_e - b_e * c_e ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le hdet_min_pos hdet_abs_ge)
  have hγL_bd : ‖γZ (-τL)‖ ≤ M_dW ∧ ‖γM (-τL)‖ ≤ M_dW := by
    have hnorm := (hM_dW r hr τL hτL).1
    have h1 : ‖((0 : ℝ), (1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have h2 : ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    exact ⟨(ContinuousLinearMap.le_opNorm _ _).trans (by rw [h1, mul_one]; exact hnorm),
           (ContinuousLinearMap.le_opNorm _ _).trans (by rw [h2, mul_one]; exact hnorm)⟩
  have hγR_bd : ‖γZ τR‖ ≤ M_dW ∧ ‖γM τR‖ ≤ M_dW := by
    have hnorm := (hM_dW r hr τR hτR).2
    have h1 : ‖((0 : ℝ), (1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have h2 : ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    exact ⟨(ContinuousLinearMap.le_opNorm _ _).trans (by rw [h1, mul_one]; exact hnorm),
           (ContinuousLinearMap.le_opNorm _ _).trans (by rw [h2, mul_one]; exact hnorm)⟩
  have h1δL : |1 - δL| ≤ 2 := by
    have hδ1 : |δL| ≤ 1 := hδL_bd.trans (by
      have hsq : (T_match - R₀ - 4) ^ 2 ≤ TL ^ 2 := pow_le_pow_left₀ hT_lo_pos.le hTL_ge 2
      have hC_le : C₀ ≤ TL ^ 2 / 4 := hT_δ.trans (div_le_div_of_nonneg_right hsq (by norm_num))
      rw [div_le_one (sq_pos_of_pos hTL_pos)]; linarith only [hC_le, sq_nonneg TL])
    have := abs_sub (1 : ℝ) δL; rw [abs_one] at this; linarith only [this, hδ1]
  have h1δR : |1 - δR| ≤ 2 := by
    have hδ1 : |δR| ≤ 1 := hδR_bd.trans (by
      have hsq : (T_match - R₀ - 4) ^ 2 ≤ TR ^ 2 := pow_le_pow_left₀ hT_lo_pos.le hTR_ge 2
      have hC_le : C₀ ≤ TR ^ 2 / 4 := hT_δ.trans (div_le_div_of_nonneg_right hsq (by norm_num))
      rw [div_le_one (sq_pos_of_pos hTR_pos)]; linarith only [hC_le, sq_nonneg TR])
    have := abs_sub (1 : ℝ) δR; rw [abs_one] at this; linarith only [this, hδ1]
  have hsL_1 : 1 ≤ |sL| := by
    rw [show sL = -TL by dsimp [TL]; ring, abs_neg, abs_of_pos hTL_pos]
    linarith only [hTL_ge, hT_big, hRbd_eq, hR₀]
  have hsR_1 : 1 ≤ |sR| := by
    rw [show |sR| = TR from abs_of_pos hTR_pos]; linarith only [hTR_ge, hT_big, hRbd_eq, hR₀]
  have hside_entry_bd : ∀ (s δ : ℝ) (gZ gM : Three),
      |1 - δ| ≤ 2 → 1 ≤ |s| → ‖gZ‖ ≤ M_dW → ‖gM‖ ≤ M_dW →
      |gZ.2.2 - (1 - δ) * (l₀ / s) * gZ.1 + (1 - δ) * (p₀.2.1 / s)| ≤ M_dW * (1 + 2 * |l₀|) + 2 * |p₀.2.1| ∧
      |gM.2.2 - (1 - δ) * (l₀ / s) * gM.1| ≤ M_dW * (1 + 2 * |l₀|) := by
    intro s δ gZ gM hδ1 hs1 hgZ hgM
    have hdiv_l : |l₀ / s| ≤ |l₀| := by rw [abs_div]; exact div_le_self (abs_nonneg _) hs1
    have hdiv_e : |p₀.2.1 / s| ≤ |p₀.2.1| := by rw [abs_div]; exact div_le_self (abs_nonneg _) hs1
    constructor
    · have h1 : |gZ.2.2| ≤ M_dW := ((norm_snd_le gZ.2).trans (norm_snd_le gZ)).trans hgZ
      have h2 : |gZ.1| ≤ M_dW := (norm_fst_le gZ).trans hgZ
      have h3 : |(1 - δ) * (l₀ / s) * gZ.1| ≤ 2 * |l₀| * M_dW := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul hδ1 hdiv_l (abs_nonneg _) (by norm_num)) h2 (abs_nonneg _) (by positivity)
      have h4 : |(1 - δ) * (p₀.2.1 / s)| ≤ 2 * |p₀.2.1| := by
        rw [abs_mul]; exact mul_le_mul hδ1 hdiv_e (abs_nonneg _) (by norm_num)
      have ht1 := abs_add_le (gZ.2.2 - (1 - δ) * (l₀ / s) * gZ.1) ((1 - δ) * (p₀.2.1 / s))
      have ht2 := abs_sub gZ.2.2 ((1 - δ) * (l₀ / s) * gZ.1)
      linarith only [ht1, ht2, h1, h3, h4]
    · have h1 : |gM.2.2| ≤ M_dW := ((norm_snd_le gM.2).trans (norm_snd_le gM)).trans hgM
      have h2 : |gM.1| ≤ M_dW := (norm_fst_le gM).trans hgM
      have h3 : |(1 - δ) * (l₀ / s) * gM.1| ≤ 2 * |l₀| * M_dW := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul hδ1 hdiv_l (abs_nonneg _) (by norm_num)) h2 (abs_nonneg _) (by positivity)
      have ht := abs_sub gM.2.2 ((1 - δ) * (l₀ / s) * gM.1)
      linarith only [ht, h1, h3]
  have ha_eq : a_e = (γZ (-τL)).2.2 - (1 - δL) * (l₀ / sL) * (γZ (-τL)).1 + (1 - δL) * (p₀.2.1 / sL) := by
    have h := (hFL0_fd 1 0).1.symm.trans (hFL0_fd 1 0).2
    dsimp only [a_e]; linarith only [h]
  have hb_eq : b_e = (γM (-τL)).2.2 - (1 - δL) * (l₀ / sL) * (γM (-τL)).1 := by
    have h := (hFL0_fd 0 1).1.symm.trans (hFL0_fd 0 1).2
    dsimp only [b_e]; linarith only [h]
  have hc_eq : c_e = (γZ τR).2.2 - (1 - δR) * (l₀ / sR) * (γZ τR).1 + (1 - δR) * (p₀.2.1 / sR) := by
    have h := (hFR0_fd 1 0).1.symm.trans (hFR0_fd 1 0).2
    dsimp only [c_e]; linarith only [h]
  have hd_eq : d_e = (γM τR).2.2 - (1 - δR) * (l₀ / sR) * (γM τR).1 := by
    have h := (hFR0_fd 0 1).1.symm.trans (hFR0_fd 0 1).2
    dsimp only [d_e]; linarith only [h]
  have ha_bd : |a_e| ≤ M_dW * (1 + 2 * |l₀|) + 2 * |p₀.2.1| := by
    rw [ha_eq]; exact (hside_entry_bd sL δL (γZ (-τL)) (γM (-τL)) h1δL hsL_1 hγL_bd.1 hγL_bd.2).1
  have hb_bd : |b_e| ≤ M_dW * (1 + 2 * |l₀|) := by
    rw [hb_eq]; exact (hside_entry_bd sL δL (γZ (-τL)) (γM (-τL)) h1δL hsL_1 hγL_bd.1 hγL_bd.2).2
  have hc_bd : |c_e| ≤ M_dW * (1 + 2 * |l₀|) + 2 * |p₀.2.1| := by
    rw [hc_eq]; exact (hside_entry_bd sR δR (γZ τR) (γM τR) h1δR hsR_1 hγR_bd.1 hγR_bd.2).1
  have hd_bd : |d_e| ≤ M_dW * (1 + 2 * |l₀|) := by
    rw [hd_eq]; exact (hside_entry_bd sR δR (γZ τR) (γM τR) h1δR hsR_1 hγR_bd.1 hγR_bd.2).2
  have hnum_le : max (|d_e| + |b_e|) (|c_e| + |a_e|) ≤ 2 * M_dW * (1 + 2 * |l₀|) + 4 * |p₀.2.1| := by
    refine max_le ?_ ?_
    · calc |d_e| + |b_e| ≤ M_dW * (1 + 2 * |l₀|) + M_dW * (1 + 2 * |l₀|) := add_le_add hd_bd hb_bd
        _ ≤ 2 * M_dW * (1 + 2 * |l₀|) + 4 * |p₀.2.1| := by
            have := abs_nonneg p₀.2.1; linarith only [this]
    · calc |c_e| + |a_e| ≤ (M_dW * (1 + 2 * |l₀|) + 2 * |p₀.2.1|) + (M_dW * (1 + 2 * |l₀|) + 2 * |p₀.2.1|) :=
          add_le_add hc_bd ha_bd
        _ = 2 * M_dW * (1 + 2 * |l₀|) + 4 * |p₀.2.1| := by ring
  refine ⟨mat2Equiv hdet_ne, ?_, ?_⟩
  · rw [mat2Equiv_coe]; exact hJ0_eq.symm
  · exact (mat2Equiv_symm_opNorm_le hdet_ne).trans
      (div_le_div₀ (by positivity) hnum_le hdet_min_pos hdet_abs_ge)

end Passage24.Proof
