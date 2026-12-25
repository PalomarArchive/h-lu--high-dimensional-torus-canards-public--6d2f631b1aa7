module

public import Passage24.Statement
public import Passage24.Proof.InwardHelpers
public import Passage24.Proof.GlobalGraph
public import I41.Common.Flow

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Height coordinates and global `C^4` flow of the clamped leading field `Ṽ_1`

Helper module for `Passage24.Proof.InwardGraphs`:
1. Height coordinates `(x, z, M)` (`fromHeight`, `toHeight`, `sideSgn`).
2. `ContDiffBounded m` for `bumpIcc`, `clampIcc`, and the clamped leading divided vector field
   `v1Field(ξ₀, u₀, k, e, v)`.
3. Uniform global `C^4` flow `v1Flow` of `v1Field` on `[0, 1] × Three` via
   `I41.exists_parametricODESolution` and Grönwall uniqueness, with exact box-clamping outside
   `K_box` yielding global `ContDiffBounded 4` bounds on `v1Flow 1 - v1Lin 1` of size `O(|ξ₀|)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace Passage24.Proof

/-! ### 1. Height coordinates `(x, z, M)` -/

/-- Map from height coordinates `(x, z, M)` to adapted slice coordinates `(x, y, z)`. -/
def fromHeight {E : Type} (a : Adapted E) (ε : ℝ) (w : Three) : Three :=
  (w.1, -w.1 ^ 2 / 2 + ε * (w.2.2 - offset a), w.2.1)

/-- Map from adapted slice coordinates `(x, y, z)` to height coordinates `(x, z, M)`. -/
def toHeight {E : Type} (a : Adapted E) (ε : ℝ) (q : Three) : Three :=
  (q.1, q.2.2, height a ε q)

lemma base_fromHeight {E : Type} (a : Adapted E) (ε : ℝ) (w : Three) :
    base (fromHeight a ε w) = (w.1, w.2.1) := rfl

lemma ζ_fromHeight {E : Type} (a : Adapted E) (ε : ℝ) (w : Three) :
    ζ (fromHeight a ε w) = ε * (w.2.2 - offset a) := by
  simp only [ζ, fromHeight]; ring

lemma height_fromHeight {E : Type} (a : Adapted E) {ε : ℝ} (hε : ε ≠ 0) (w : Three) :
    height a ε (fromHeight a ε w) = w.2.2 := by
  simp only [height, ζ_fromHeight, mul_div_cancel_left₀ _ hε]; ring

lemma toHeight_fromHeight {E : Type} (a : Adapted E) {ε : ℝ} (hε : ε ≠ 0) (w : Three) :
    toHeight a ε (fromHeight a ε w) = w := by
  rcases w with ⟨x, z, M⟩
  have h := height_fromHeight a hε (x, z, M)
  exact Prod.ext rfl (Prod.ext rfl h)

lemma fromHeight_toHeight {E : Type} (a : Adapted E) {ε : ℝ} (hε : ε ≠ 0) (q : Three) :
    fromHeight a ε (toHeight a ε q) = q := by
  rcases q with ⟨x, y, z⟩
  simp only [fromHeight, toHeight, height, ζ]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  field_simp [hε]; ring

lemma fromHeight_contDiff {E : Type} (a : Adapted E) (ε : ℝ) :
    ContDiff ℝ ∞ (fromHeight a ε) := by
  unfold fromHeight
  exact contDiff_fst.prodMk
    (((contDiff_fst.pow 2).neg.div_const 2 |>.add
      (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).sub contDiff_const))).prodMk
      (contDiff_fst.comp contDiff_snd))

/-- Sign helper for the two inward charts (`false` = left `x < 0`, `true` = right `x > 0`). -/
def sideSgn (pos : Bool) : ℝ := if pos then 1 else -1

lemma sideSgn_sq (pos : Bool) : sideSgn pos ^ 2 = 1 := by
  cases pos <;> simp [sideSgn]

lemma abs_sideSgn (pos : Bool) : |sideSgn pos| = 1 := by
  cases pos <;> simp [sideSgn]

lemma sideSgn_ne_zero (pos : Bool) : sideSgn pos ≠ 0 := by
  cases pos <;> norm_num [sideSgn]

/-! ### 2. `clampIcc` constancy helpers and `ContDiffBounded` -/

lemma clampIcc_eq_of_le_low {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ a - δ) :
    clampIcc a b δ x = clampIcc a b δ (a - δ) := by
  dsimp only [clampIcc]
  have hcont := (bumpIcc_contDiff a b δ).continuous
  have hz : ∫ s in x..(a - δ), bumpIcc a b δ s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      have hs' : s ∈ Icc x (a - δ) := by rwa [uIcc_of_le hx] at hs
      exact bumpIcc_eq_zero_of_le hδ hs'.2]
    exact intervalIntegral.integral_zero
  rw [(intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable a (a - δ)) (hcont.intervalIntegrable (a - δ) x)).symm,
    intervalIntegral.integral_symm x (a - δ), hz, neg_zero, add_zero]

lemma clampIcc_eq_of_ge_high {a b δ x : ℝ} (hδ : 0 < δ) (hx : b + δ ≤ x) :
    clampIcc a b δ x = clampIcc a b δ (b + δ) := by
  dsimp only [clampIcc]
  have hcont := (bumpIcc_contDiff a b δ).continuous
  have hz : ∫ s in (b + δ)..x, bumpIcc a b δ s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      have hs' : s ∈ Icc (b + δ) x := by rwa [uIcc_of_le hx] at hs
      exact bumpIcc_eq_zero_of_ge hδ hs'.1]
    exact intervalIntegral.integral_zero
  rw [(intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable a (b + δ)) (hcont.intervalIntegrable (b + δ) x)).symm,
    hz, add_zero]

lemma clampIcc_shift (c r δ t : ℝ) :
    clampIcc (c - r) (c + r) δ t = c + clampIcc (-r) r δ (t - c) := by
  have hb : ∀ s : ℝ, bumpIcc (c - r) (c + r) δ s = bumpIcc (-r) r δ (s - c) := fun s => by
    simp only [bumpIcc]; congr 3 <;> ring
  dsimp only [clampIcc]
  have hch := intervalIntegral.integral_comp_sub_right (bumpIcc (-r) r δ) c (a := c - r) (b := t)
  rw [show ∫ s in (c - r)..t, bumpIcc (c - r) (c + r) δ s =
      ∫ s in (c - r)..t, bumpIcc (-r) r δ (s - c) from
        intervalIntegral.integral_congr fun s _ => hb s, hch]
  rw [show c - r - c = -r by ring]; ring

lemma bumpIcc_shift (c r δ t : ℝ) :
    bumpIcc (c - r) (c + r) δ t = bumpIcc (-r) r δ (t - c) := by
  simp only [bumpIcc]; congr 3 <;> ring

/-- The canonical CLM `ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)` sending `d` to `toSpanSingleton ℝ d`. -/
def toSpanCLM : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun d => ContinuousLinearMap.toSpanSingleton ℝ d
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
    1
    (fun d => ContinuousLinearMap.opNorm_le_bound _ (by rw [one_mul]; exact abs_nonneg d) fun x => by
      simp [Real.norm_eq_abs, mul_comm])

/-- Any `C^∞` scalar function vanishing outside a compact interval is `ContDiffBounded m`. -/
lemma contDiffBounded_of_compactSupport_real {a b : ℝ} (m : ℕ) :
    ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → (∀ t : ℝ, t ∉ Icc a b → g t = 0) →
      ContDiffBounded m g := by
  induction m with
  | zero =>
    intro g hg hz
    by_cases hab : a ≤ b
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
      refine ⟨hg.continuous, max M 0, le_max_right _ _, fun t => ?_⟩
      by_cases ht : t ∈ Icc a b
      · exact (hM t ht).trans (le_max_left _ _)
      · simp [hz t ht]
    · refine ⟨hg.continuous, 0, le_rfl, fun t => ?_⟩
      have ht : t ∉ Icc a b := fun h => hab (h.1.trans h.2)
      simp [hz t ht]
  | succ m ih =>
    intro g hg hz
    have h0 : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖g t‖ ≤ M := (ih hg hz).bounded
    have hgd : Differentiable ℝ g := hg.differentiable (by simp)
    have hg'_cd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    have hg'_z : ∀ t : ℝ, t ∉ Icc a b → deriv g t = 0 := fun t ht => by
      have hev : g =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht) fun s hs => hz s hs
      rw [hev.deriv_eq, deriv_const]
    have hfd : ∀ t : ℝ, HasFDerivAt g (toSpanCLM (deriv g t)) t := fun t =>
      (hgd t).hasDerivAt.hasFDerivAt
    exact ContDiffBounded.of_hasFDerivAt h0 hfd ((ih hg'_cd hg'_z).clm_comp_left toSpanCLM)

lemma contDiffBounded_bumpIcc (a b δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    ContDiffBounded m (bumpIcc a b δ) :=
  contDiffBounded_of_compactSupport_real m (bumpIcc_contDiff a b δ)
    (fun t ht => by
      by_cases h1 : t < a - δ
      · exact bumpIcc_eq_zero_of_le hδ h1.le
      · exact bumpIcc_eq_zero_of_ge hδ (le_of_not_gt fun h2 => ht ⟨le_of_not_gt h1, h2.le⟩))

lemma contDiffBounded_clampIcc {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (m : ℕ) :
    ContDiffBounded m (clampIcc a b δ) := by
  have hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖clampIcc a b δ t‖ ≤ M :=
    ⟨max |a - δ| |b + δ|, (abs_nonneg _).trans (le_max_left _ _), fun t => by
      have hm := clampIcc_mem_Icc hab hδ t
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have := neg_abs_le (a - δ); linarith only [this, hm.1, le_max_left |a - δ| |b + δ|]
      · have := le_abs_self (b + δ); linarith only [this, hm.2, le_max_right |a - δ| |b + δ|]⟩
  cases m with
  | zero => exact ⟨(clampIcc_contDiff a b δ).continuous, hb⟩
  | succ m =>
    exact ContDiffBounded.of_hasFDerivAt hb
      (fun t => (clampIcc_hasDerivAt a b δ t).hasFDerivAt)
      ((contDiffBounded_bumpIcc a b δ hδ m).clm_comp_left toSpanCLM)

lemma ContDiffBounded.mul_real {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f g : E → ℝ} (hf : ContDiffBounded m f) (hg : ContDiffBounded m g) :
    ContDiffBounded m (fun x => f x * g x) :=
  hf.bilinear_apply (ContinuousLinearMap.mul ℝ ℝ) hg

lemma ContDiffBounded.comp_clm {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {f : F → G} (hf : ContDiffBounded m f) (L : E →L[ℝ] F) :
    ContDiffBounded m (fun x => f (L x)) := by
  have hL : ContDiffDerivBounded m L := by
    cases m with
    | zero => exact L.continuous
    | succ m => exact ⟨L.differentiable, by
        have heq : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
        rw [heq]; exact ContDiffBounded.const L⟩
  exact hf.comp_derivBounded hL

lemma contDiffBounded_of_iteratedFDeriv_le {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {f : E → F} {C : ℝ} (hC : 0 ≤ C)
    (hf : ContDiff ℝ m f)
    (hb : ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C) :
    ContDiffBounded m f := by
  induction m generalizing F f with
  | zero =>
    exact ⟨hf.continuous, C, hC, fun x => by
      simpa [norm_iteratedFDeriv_zero] using hb 0 le_rfl x⟩
  | succ m ih =>
    have h0 : Continuous f ∧ ∃ M, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M :=
      ⟨hf.continuous, C, hC, fun x => by simpa [norm_iteratedFDeriv_zero] using hb 0 (Nat.zero_le _) x⟩
    have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
    have hf' : ContDiff ℝ m (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
    have hbf' : ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖ ≤ C := fun k hk x => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hb (k + 1) (Nat.succ_le_succ hk) x
    exact ⟨h0, hdiff, ih hf' hbf'⟩

/-- Local affine-right composition formula for `iteratedFDeriv`. -/
lemma iteratedFDeriv_comp_affine_right {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {f : F → G} (c : F) (L : E →L[ℝ] F) {x : E}
    (hf : ContDiffAt ℝ k f (c + L x)) :
    iteratedFDeriv ℝ k (fun q => f (c + L q)) x =
      (iteratedFDeriv ℝ k f (c + L x)).compContinuousLinearMap (fun _ => L) := by
  induction k generalizing f x with
  | zero =>
    ext v; simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    let compC : ContinuousMultilinearMap ℝ (fun _ : Fin k => F) G →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => E) G :=
      LinearMap.mkContinuous
        { toFun := fun M => M.compContinuousLinearMap (fun _ => L)
          map_add' := fun M₁ M₂ => by ext v; simp
          map_smul' := fun r M => by ext v; simp }
        (∏ _i : Fin k, ‖L‖)
        (fun M => by
          simpa [mul_comm] using ContinuousMultilinearMap.norm_compContinuousLinearMap_le M (fun _ => L))
    have hnb : ∀ᶠ q in 𝓝 x, ContDiffAt ℝ k f (c + L q) :=
      (continuous_const.add L.continuous).continuousAt.eventually
        ((hf.of_le (by exact_mod_cast (Nat.le_succ k) : ((k : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞))).eventually
          (by simp))
    have hev : iteratedFDeriv ℝ k (fun r => f (c + L r)) =ᶠ[𝓝 x]
        fun q => compC (iteratedFDeriv ℝ k f (c + L q)) :=
      hnb.mono fun q hq => ih hq
    have hfd_f : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (c + L x) :=
      (hf.iteratedFDeriv_right (m := (1 : ℕ)) (by exact_mod_cast (by omega : 1 + k ≤ k + 1))).differentiableAt
        (by simp)
    have hfd_rhs : HasFDerivAt (fun q => compC (iteratedFDeriv ℝ k f (c + L q)))
        (compC.comp ((fderiv ℝ (iteratedFDeriv ℝ k f) (c + L x)).comp L)) x :=
      compC.hasFDerivAt.comp x (hfd_f.hasFDerivAt.comp x (L.hasFDerivAt.const_add c))
    have hfd_eq : fderiv ℝ (iteratedFDeriv ℝ k (fun r => f (c + L r))) x =
        compC.comp ((fderiv ℝ (iteratedFDeriv ℝ k f) (c + L x)).comp L) :=
      hev.fderiv_eq.trans hfd_rhs.fderiv
    ext v
    rw [iteratedFDeriv_succ_apply_left, hfd_eq]
    simp [compC, iteratedFDeriv_succ_apply_left]
    rfl

/-! ### 3. Clamped leading divided vector field `Ṽ_1` -/

/-- Parameter vector `(u₀, k, e, v)` for `Ṽ_1`. -/
abbrev V1Param := ℝ × ℝ × ℝ × ℝ

def v1E (r_u r_ϑ : ℝ) (μ : V1Param) (p : Three) : ℝ :=
  let E_c := clampIcc 0 1 (1 / 4) p.1
  let u_c := clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1
  let θ_c := clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) p.2.2
  2 * E_c ^ 2 * (μ.2.1 - μ.2.2.1 * (u_c - μ.1) + θ_c)

def v1U (r_u r_ϑ : ℝ) (μ : V1Param) (p : Three) : ℝ :=
  let E_c := clampIcc 0 1 (1 / 4) p.1
  let u_c := clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1
  let θ_c := clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) p.2.2
  E_c * (u_c * (μ.2.1 - μ.2.2.1 * (u_c - μ.1) + θ_c) - μ.2.2.2)

def v1Th (r_u r_ϑ : ℝ) (μ : V1Param) (p : Three) : ℝ :=
  μ.2.2.1 * bumpIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 * v1U r_u r_ϑ μ p

def v1Pert (r_u r_ϑ : ℝ) (μ : V1Param) (p : Three) : Three :=
  (v1E r_u r_ϑ μ p, v1U r_u r_ϑ μ p, v1Th r_u r_ϑ μ p)

def v1Field (r_u r_ϑ ξ₀ : ℝ) (μ : V1Param) (p : Three) : Three :=
  (ξ₀ * v1E r_u r_ϑ μ p, ξ₀ * v1U r_u r_ϑ μ p, -p.2.2 + ξ₀ * v1Th r_u r_ϑ μ p)

def v1Lin (t : ℝ) (p : Three) : Three := (p.1, p.2.1, Real.exp (-t) * p.2.2)

lemma v1Field_contDiff_joint (r_u r_ϑ : ℝ) :
    ContDiff ℝ ∞ (fun q : (ℝ × V1Param) × Three => v1Field r_u r_ϑ q.1.1 q.1.2 q.2) := by
  have hξ : ContDiff ℝ ∞ (fun q : (ℝ × V1Param) × Three => q.1.1) := contDiff_fst.comp contDiff_fst
  have hu0 : ContDiff ℝ ∞ (fun q : (ℝ × V1Param) × Three => q.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hk : ContDiff ℝ ∞ (fun q : (ℝ × V1Param) × Three => q.1.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have he : ContDiff ℝ ∞ (fun q : (ℝ × V1Param) × Three => q.1.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
  have hv : ContDiff ℝ ∞ (fun q : (ℝ × V1Param) × Three => q.1.2.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
  have hE : ContDiff ℝ ∞ (fun q : (ℝ × V1Param) × Three => clampIcc 0 1 (1 / 4) q.2.1) :=
    (clampIcc_contDiff _ _ _).comp (contDiff_fst.comp contDiff_snd)
  have hu : ContDiff ℝ ∞ (fun q : (ℝ × V1Param) × Three =>
      clampIcc (q.1.2.1 - r_u) (q.1.2.1 + r_u) (r_u / 2) q.2.2.1) := by
    have heq : (fun q : (ℝ × V1Param) × Three =>
        clampIcc (q.1.2.1 - r_u) (q.1.2.1 + r_u) (r_u / 2) q.2.2.1) =
      fun q => q.1.2.1 + clampIcc (-r_u) r_u (r_u / 2) (q.2.2.1 - q.1.2.1) :=
      funext fun q => clampIcc_shift _ _ _ _
    rw [heq]
    exact hu0.add ((clampIcc_contDiff _ _ _).comp
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).sub hu0))
  have hb : ContDiff ℝ ∞ (fun q : (ℝ × V1Param) × Three =>
      bumpIcc (q.1.2.1 - r_u) (q.1.2.1 + r_u) (r_u / 2) q.2.2.1) := by
    have heq : (fun q : (ℝ × V1Param) × Three =>
        bumpIcc (q.1.2.1 - r_u) (q.1.2.1 + r_u) (r_u / 2) q.2.2.1) =
      fun q => bumpIcc (-r_u) r_u (r_u / 2) (q.2.2.1 - q.1.2.1) :=
      funext fun q => bumpIcc_shift _ _ _ _
    rw [heq]
    exact (bumpIcc_contDiff _ _ _).comp
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).sub hu0)
  have hθ : ContDiff ℝ ∞ (fun q : (ℝ × V1Param) × Three => clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) q.2.2.2) :=
    (clampIcc_contDiff _ _ _).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hM := (hk.sub (he.mul (hu.sub hu0))).add hθ
  have hc1 := ((contDiff_const (c := (2 : ℝ))).mul (hE.pow 2)).mul hM
  have hc2 := hE.mul ((hu.mul hM).sub hv)
  have hc3 := (he.mul hb).mul hc2
  exact (hξ.mul hc1).prodMk ((hξ.mul hc2).prodMk
    ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).neg.add (hξ.mul hc3)))

lemma v1Pert_contDiffBounded {r_u r_ϑ : ℝ} (hr_u : 0 < r_u) (hr_ϑ : 0 < r_ϑ)
    (μ : V1Param) (m : ℕ) : ContDiffBounded m (v1Pert r_u r_ϑ μ) := by
  let p1 : Three →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let p2 : Three →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let p3 : Three →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hE : ContDiffBounded m (fun p : Three => clampIcc 0 1 (1 / 4) p.1) :=
    (contDiffBounded_clampIcc (by norm_num) (by norm_num) m).comp_clm p1
  have hu : ContDiffBounded m (fun p : Three => clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1) :=
    (contDiffBounded_clampIcc (by linarith only [hr_u]) (half_pos hr_u) m).comp_clm p2
  have hb : ContDiffBounded m (fun p : Three => bumpIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1) :=
    (contDiffBounded_bumpIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) (half_pos hr_u) m).comp_clm p2
  have hθ : ContDiffBounded m (fun p : Three => clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) p.2.2) :=
    (contDiffBounded_clampIcc (by linarith only [hr_ϑ]) (half_pos hr_ϑ) m).comp_clm p3
  have hM := ((ContDiffBounded.const μ.2.1).sub
    ((hu.sub (ContDiffBounded.const μ.1)).smul_const μ.2.2.1)).add hθ
  have hc1 := ((hE.mul_real hE).smul_const (2 : ℝ)).mul_real hM
  have hc2 := hE.mul_real ((hu.mul_real hM).sub (ContDiffBounded.const μ.2.2.2))
  have hc3 := (hb.smul_const μ.2.2.1).mul_real hc2
  have hprod := hc1.prodMk (hc2.prodMk hc3)
  have heq : (fun p : Three =>
      ((2 : ℝ) • (clampIcc 0 1 (1 / 4) p.1 * clampIcc 0 1 (1 / 4) p.1) *
          (μ.2.1 - μ.2.2.1 • (clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 - μ.1) +
            clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) p.2.2),
       clampIcc 0 1 (1 / 4) p.1 *
          (clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 *
            (μ.2.1 - μ.2.2.1 • (clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 - μ.1) +
              clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) p.2.2) - μ.2.2.2),
       μ.2.2.1 • bumpIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 *
          (clampIcc 0 1 (1 / 4) p.1 *
            (clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 *
              (μ.2.1 - μ.2.2.1 • (clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 - μ.1) +
                clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) p.2.2) - μ.2.2.2)))) = v1Pert r_u r_ϑ μ := by
    funext p
    have hsm : ∀ (a b : ℝ), a • b = a * b := fun _ _ => smul_eq_mul _ _
    simp only [v1Pert, v1E, v1U, v1Th, hsm, sq]
  exact heq ▸ hprod

lemma v1Pert_bound_direct {r_u r_ϑ : ℝ} (hr_u : 0 < r_u) (hr_ϑ : 0 < r_ϑ)
    {μ₀ : V1Param} {δ_p : ℝ} (hδ_p : 0 < δ_p) :
    ∃ M_p : ℝ, 0 < M_p ∧ ∀ μ ∈ Metric.closedBall μ₀ δ_p, ∀ p : Three,
      ‖v1Pert r_u r_ϑ μ p‖ ≤ M_p := by
  let U : ℝ := |μ₀.1| + δ_p + 2 * r_u
  let K : ℝ := |μ₀.2.1| + δ_p
  let E_b : ℝ := |μ₀.2.2.1| + δ_p
  let V : ℝ := |μ₀.2.2.2| + δ_p
  let M_hi : ℝ := K + E_b * (2 * r_u) + 2 * r_ϑ
  let B_E : ℝ := 4 * M_hi
  let B_u : ℝ := 2 * (U * M_hi + V)
  let B_θ : ℝ := E_b * B_u
  have hK0 : 0 ≤ K := add_nonneg (abs_nonneg _) hδ_p.le
  have hE0 : 0 ≤ E_b := add_nonneg (abs_nonneg _) hδ_p.le
  have hU0 : 0 ≤ U := add_nonneg (add_nonneg (abs_nonneg _) hδ_p.le) (by linarith only [hr_u])
  have hV0 : 0 ≤ V := add_nonneg (abs_nonneg _) hδ_p.le
  have hM0 : 0 ≤ M_hi := add_nonneg (add_nonneg hK0 (mul_nonneg hE0 (by linarith only [hr_u])))
    (by linarith only [hr_ϑ])
  have hBE0 : 0 ≤ B_E := mul_nonneg (by norm_num) hM0
  have hBu0 : 0 ≤ B_u := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hU0 hM0) hV0)
  have hBθ0 : 0 ≤ B_θ := mul_nonneg hE0 hBu0
  refine ⟨1 + B_E + B_u + B_θ, by linarith only [hBE0, hBu0, hBθ0], fun μ hμ p => ?_⟩
  have hdist : dist μ μ₀ ≤ δ_p := Metric.mem_closedBall.mp hμ
  rw [Prod.dist_eq] at hdist
  have hd1 : |μ.1 - μ₀.1| ≤ δ_p := (le_max_left _ _).trans hdist
  have h2 := (le_max_right _ _).trans hdist; rw [Prod.dist_eq] at h2
  have hd2 : |μ.2.1 - μ₀.2.1| ≤ δ_p := (le_max_left _ _).trans h2
  have h3 := (le_max_right _ _).trans h2; rw [Prod.dist_eq] at h3
  have hd3 : |μ.2.2.1 - μ₀.2.2.1| ≤ δ_p := (le_max_left _ _).trans h3
  have hd4 : |μ.2.2.2 - μ₀.2.2.2| ≤ δ_p := (le_max_right _ _).trans h3
  have hμ1 : |μ.1| ≤ |μ₀.1| + δ_p := by
    have := abs_add_le (μ.1 - μ₀.1) μ₀.1; rw [sub_add_cancel] at this; linarith only [this, hd1]
  have hμ2 : |μ.2.1| ≤ K := by
    have := abs_add_le (μ.2.1 - μ₀.2.1) μ₀.2.1; rw [sub_add_cancel] at this; linarith only [this, hd2]
  have hμ3 : |μ.2.2.1| ≤ E_b := by
    have := abs_add_le (μ.2.2.1 - μ₀.2.2.1) μ₀.2.2.1; rw [sub_add_cancel] at this; linarith only [this, hd3]
  have hμ4 : |μ.2.2.2| ≤ V := by
    have := abs_add_le (μ.2.2.2 - μ₀.2.2.2) μ₀.2.2.2; rw [sub_add_cancel] at this; linarith only [this, hd4]
  have hEc := clampIcc_mem_Icc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 4) p.1
  have huc := clampIcc_mem_Icc (show μ.1 - r_u ≤ μ.1 + r_u by linarith only [hr_u]) (half_pos hr_u) p.2.1
  have hθc := clampIcc_mem_Icc (show -r_ϑ ≤ r_ϑ by linarith only [hr_ϑ]) (half_pos hr_ϑ) p.2.2
  have hE_abs : |clampIcc 0 1 (1 / 4) p.1| ≤ 5 / 4 := by
    rw [abs_le]; constructor <;> linarith only [hEc.1, hEc.2]
  have hu_diff : |clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 - μ.1| ≤ 2 * r_u := by
    rw [abs_le]; constructor <;> linarith only [huc.1, huc.2, hr_u]
  have hu_abs : |clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1| ≤ U := by
    have := abs_add_le (clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 - μ.1) μ.1
    rw [sub_add_cancel] at this; dsimp [U]; linarith only [this, hu_diff, hμ1]
  have hθ_abs : |clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) p.2.2| ≤ 2 * r_ϑ := by
    rw [abs_le]; constructor <;> linarith only [hθc.1, hθc.2, hr_ϑ]
  set M_val := μ.2.1 - μ.2.2.1 * (clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 - μ.1) +
    clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) p.2.2
  have hM_abs : |M_val| ≤ M_hi :=
    calc |M_val| ≤ |μ.2.1 - μ.2.2.1 * (clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 - μ.1)| +
            |clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) p.2.2| := abs_add_le _ _
      _ ≤ (|μ.2.1| + |μ.2.2.1 * (clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 - μ.1)|) +
            |clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) p.2.2| := add_le_add_left (abs_sub _ _) _
      _ ≤ (K + E_b * (2 * r_u)) + 2 * r_ϑ := by
          rw [abs_mul]; exact add_le_add
            (add_le_add hμ2 (mul_le_mul hμ3 hu_diff (abs_nonneg _) hE0)) hθ_abs
  have hc1 : |v1E r_u r_ϑ μ p| ≤ B_E := by
    dsimp only [v1E, B_E]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    calc 2 * |clampIcc 0 1 (1 / 4) p.1| ^ 2 * |M_val|
        ≤ 2 * (5 / 4) ^ 2 * M_hi :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) hE_abs 2) (by norm_num)) hM_abs (abs_nonneg _) (by norm_num)
      _ ≤ 4 * M_hi := by linarith only [hM0]
  have hc2 : |v1U r_u r_ϑ μ p| ≤ B_u := by
    dsimp only [v1U, B_u]; rw [abs_mul]
    have hinner : |clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 * M_val - μ.2.2.2| ≤
        U * M_hi + V := by
      calc _ ≤ |clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 * M_val| + |μ.2.2.2| := abs_sub _ _
        _ = |clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1| * |M_val| + |μ.2.2.2| := by rw [abs_mul]
        _ ≤ U * M_hi + V := add_le_add (mul_le_mul hu_abs hM_abs (abs_nonneg _) hU0) hμ4
    exact mul_le_mul (by linarith only [hE_abs]) hinner (abs_nonneg _) (by norm_num)
  have hbp := bumpIcc_mem_Icc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1
  have hc3 : |v1Th r_u r_ϑ μ p| ≤ B_θ := by
    dsimp only [v1Th, B_θ]; rw [abs_mul, abs_mul, abs_of_nonneg hbp.1]
    have hmul : |μ.2.2.1| * bumpIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p.2.1 ≤ E_b :=
      (mul_le_of_le_one_right (abs_nonneg _) hbp.2).trans hμ3
    exact mul_le_mul hmul hc2 (abs_nonneg _) hE0
  change max |v1E r_u r_ϑ μ p| (max |v1U r_u r_ϑ μ p| |v1Th r_u r_ϑ μ p|) ≤ 1 + B_E + B_u + B_θ
  exact max_le (by linarith only [hc1, hBu0, hBθ0])
    (max_le (by linarith only [hc2, hBE0, hBθ0]) (by linarith only [hc3, hBE0, hBu0]))

/-- Key clamping invariance: if two points `p₁, p₂ ∈ Three` agree on the active coordinates
and lie on the same outer side for inactive coordinates, then `v1Pert` agrees on them. -/
lemma v1Pert_eq_of_same_side {r_u r_ϑ : ℝ} (hr_u : 0 < r_u) (hr_ϑ : 0 < r_ϑ)
    (μ : V1Param) {p₁ p₂ : Three}
    (h1 : (p₁.1 ≤ -(1/4) ∧ p₂.1 ≤ -(1/4)) ∨ ((5/4 : ℝ) ≤ p₁.1 ∧ (5/4 : ℝ) ≤ p₂.1) ∨ p₁.1 = p₂.1)
    (h2 : (p₁.2.1 ≤ μ.1 - 3 * r_u / 2 ∧ p₂.2.1 ≤ μ.1 - 3 * r_u / 2) ∨
          (μ.1 + 3 * r_u / 2 ≤ p₁.2.1 ∧ μ.1 + 3 * r_u / 2 ≤ p₂.2.1) ∨ p₁.2.1 = p₂.2.1)
    (h3 : (p₁.2.2 ≤ -(3 * r_ϑ / 2) ∧ p₂.2.2 ≤ -(3 * r_ϑ / 2)) ∨
          (3 * r_ϑ / 2 ≤ p₁.2.2 ∧ 3 * r_ϑ / 2 ≤ p₂.2.2) ∨ p₁.2.2 = p₂.2.2) :
    v1Pert r_u r_ϑ μ p₁ = v1Pert r_u r_ϑ μ p₂ := by
  have he1 : clampIcc 0 1 (1 / 4) p₁.1 = clampIcc 0 1 (1 / 4) p₂.1 := by
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | h
    · exact (clampIcc_eq_of_le_low (by norm_num) (by linarith only [a])).trans
        (clampIcc_eq_of_le_low (by norm_num) (by linarith only [b])).symm
    · exact (clampIcc_eq_of_ge_high (by norm_num) (by linarith only [a])).trans
        (clampIcc_eq_of_ge_high (by norm_num) (by linarith only [b])).symm
    · rw [h]
  have he2 : clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p₁.2.1 =
      clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p₂.2.1 ∧
      bumpIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p₁.2.1 =
      bumpIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) p₂.2.1 := by
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ | h
    · exact ⟨(clampIcc_eq_of_le_low (half_pos hr_u) (by linarith only [a])).trans
              (clampIcc_eq_of_le_low (half_pos hr_u) (by linarith only [b])).symm,
             by rw [bumpIcc_eq_zero_of_le (half_pos hr_u) (by linarith only [a]),
                    bumpIcc_eq_zero_of_le (half_pos hr_u) (by linarith only [b])]⟩
    · exact ⟨(clampIcc_eq_of_ge_high (half_pos hr_u) (by linarith only [a])).trans
              (clampIcc_eq_of_ge_high (half_pos hr_u) (by linarith only [b])).symm,
             by rw [bumpIcc_eq_zero_of_ge (half_pos hr_u) (by linarith only [a]),
                    bumpIcc_eq_zero_of_ge (half_pos hr_u) (by linarith only [b])]⟩
    · exact ⟨by rw [h], by rw [h]⟩
  have he3 : clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) p₁.2.2 = clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) p₂.2.2 := by
    rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ | h
    · exact (clampIcc_eq_of_le_low (half_pos hr_ϑ) (by linarith only [a])).trans
        (clampIcc_eq_of_le_low (half_pos hr_ϑ) (by linarith only [b])).symm
    · exact (clampIcc_eq_of_ge_high (half_pos hr_ϑ) (by linarith only [a])).trans
        (clampIcc_eq_of_ge_high (half_pos hr_ϑ) (by linarith only [b])).symm
    · rw [h]
  simp only [v1Pert, v1E, v1U, v1Th, he1, he2.1, he2.2, he3]

/-! ### 4. Global uniqueness and `C^4` flow `v1Flow` -/

/-- Global uniqueness on `[a, b]` forward (`γ₁ a = γ₂ a`). -/
lemma ode_unique_Icc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {K : ℝ}
    (hlip : ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖)
    {γ₁ γ₂ : ℝ → E} {a b : ℝ}
    (h0 : γ₁ a = γ₂ a)
    (h1 : ∀ t ∈ Icc a b, HasDerivWithinAt γ₁ (f (γ₁ t)) (Icc a b) t)
    (h2 : ∀ t ∈ Icc a b, HasDerivWithinAt γ₂ (f (γ₂ t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, γ₁ t = γ₂ t := by
  have hc1 : ContinuousOn γ₁ (Icc a b) := fun t ht => (h1 t ht).continuousWithinAt
  have hc2 : ContinuousOn γ₂ (Icc a b) := fun t ht => (h2 t ht).continuousWithinAt
  have hsub := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun t => γ₁ t - γ₂ t) (f' := fun t => f (γ₁ t) - f (γ₂ t)) (K := K) (a := a) (b := b)
    (hc1.sub hc2)
    (fun t ht => ((h1 t ⟨ht.1, ht.2.le⟩).sub (h2 t ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) fun x hx => ⟨ht.1.trans hx.1, hx.2⟩))
    (by simp [h0])
    (fun t _ => hlip (γ₁ t) (γ₂ t))
  intro t ht; exact sub_eq_zero.mp (hsub t ht)

/-- Global uniqueness on `[a, b]` backward (`γ₁ b = γ₂ b`). -/
lemma ode_unique_Icc_back {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {K : ℝ}
    (hlip : ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖)
    {γ₁ γ₂ : ℝ → E} {a b : ℝ}
    (h0 : γ₁ b = γ₂ b)
    (h1 : ∀ t ∈ Icc a b, HasDerivWithinAt γ₁ (f (γ₁ t)) (Icc a b) t)
    (h2 : ∀ t ∈ Icc a b, HasDerivWithinAt γ₂ (f (γ₂ t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, γ₁ t = γ₂ t := by
  have hflip : ∀ {γ : ℝ → E}, (∀ t ∈ Icc a b, HasDerivWithinAt γ (f (γ t)) (Icc a b) t) →
      ∀ s ∈ Icc 0 (b - a), HasDerivWithinAt (fun τ => γ (b - τ)) (-f (γ (b - s))) (Icc 0 (b - a)) s :=
    fun hγ s hs => by
      have hm : b - s ∈ Icc a b := ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
      have hin : HasDerivWithinAt (fun τ : ℝ => b - τ) (-1) (Icc 0 (b - a)) s := by
        have h' : HasDerivAt (fun τ : ℝ => b - τ) (0 - 1) s :=
          (hasDerivAt_const s b).sub (hasDerivAt_id' s)
        simpa only [zero_sub] using h'.hasDerivWithinAt
      have hmap : MapsTo (fun τ : ℝ => b - τ) (Icc 0 (b - a)) (Icc a b) := fun τ hτ =>
        ⟨by linarith only [hτ.2], by linarith only [hτ.1]⟩
      have hc := HasDerivWithinAt.scomp s (hγ (b - s) hm) hin hmap
      simpa only [Function.comp_def, neg_one_smul] using hc
  have heq := ode_unique_Icc (f := fun x => -f x)
    (fun x y => by rw [show -f x - -f y = -(f x - f y) by abel, norm_neg]; exact hlip x y)
    (by simpa using h0) (hflip h1) (hflip h2)
  intro t ht
  have := heq (b - t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  simpa using this

/-- Derivative of `t ↦ v1Lin t q`. -/
lemma v1Lin_hasDerivAt (t : ℝ) (q : Three) :
    HasDerivAt (fun s => v1Lin s q) (0, 0, -Real.exp (-t) * q.2.2) t := by
  have h3 : HasDerivAt (fun s : ℝ => Real.exp (-s) * q.2.2) (-Real.exp (-t) * q.2.2) t := by
    have h := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).mul_const q.2.2
    exact h.congr_deriv (by ring)
  exact (hasDerivAt_const t q.1).prodMk ((hasDerivAt_const t q.2.1).prodMk h3)

/-- Global `C^4` flow of `v1Field` on `[0, 1]` over a small parameter ball around `(0, μ₀)`. -/
theorem exists_v1Flow_pert {r_u r_ϑ : ℝ} (hr_u : 0 < r_u) (hr_ϑ : 0 < r_ϑ)
    (μ₀ : V1Param) :
    ∃ (δ_p ξ_max C_g : ℝ) (φ : ℝ → V1Param → ℝ → Three → Three),
      0 < δ_p ∧ 0 < ξ_max ∧ 0 < C_g ∧
      (∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p, ∀ p : Three,
        φ ξ₀ μ 0 p = p ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun s => φ ξ₀ μ s p) (v1Field r_u r_ϑ ξ₀ μ (φ ξ₀ μ t p)) (Icc 0 1) t) ∧
        (∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
          φ ξ₀ μ (s + t) p = φ ξ₀ μ s (φ ξ₀ μ t p))) ∧
      (∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p,
        let g : Three → Three := fun p => φ ξ₀ μ 1 p - v1Lin 1 p
        ContDiffBounded 4 g ∧
        ∀ k ≤ 4, ∀ p, ‖iteratedFDeriv ℝ k g p‖ ≤ C_g * |ξ₀|) ∧
      (∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p, ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ p : Three, ‖φ ξ₀ μ t p - v1Lin t p‖ ≤ C_g * |ξ₀|) ∧
      (∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p, ∀ t ∈ Icc (0 : ℝ) 1,
        ContDiff ℝ 5 (fun p : Three => φ ξ₀ μ t p)) := by
  let a₁ : ℝ := -1
  let b₁ : ℝ := 2
  let a₂ : ℝ := μ₀.1 - 3 * r_u
  let b₂ : ℝ := μ₀.1 + 3 * r_u
  let a₃ : ℝ := -4 * Real.exp 1 * r_ϑ
  let b₃ : ℝ := 4 * Real.exp 1 * r_ϑ
  have ha₁b₁ : a₁ ≤ b₁ := by dsimp [a₁, b₁]; norm_num
  have ha₂b₂ : a₂ ≤ b₂ := by dsimp [a₂, b₂]; linarith only [hr_u]
  have ha₃b₃ : a₃ ≤ b₃ := by dsimp [a₃, b₃]; linarith only [mul_pos (Real.exp_pos 1) hr_ϑ]
  let K_box : Set Three := Icc a₁ b₁ ×ˢ (Icc a₂ b₂ ×ˢ Icc a₃ b₃)
  have hK_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_ne : K_box.Nonempty := ⟨(0, μ₀.1, 0),
    ⟨by dsimp [a₁]; norm_num, by dsimp [b₁]; norm_num⟩,
    ⟨by dsimp [a₂]; linarith only [hr_u], by dsimp [b₂]; linarith only [hr_u]⟩,
    ⟨by dsimp [a₃]; linarith only [mul_pos (Real.exp_pos 1) hr_ϑ],
     by dsimp [b₃]; linarith only [mul_pos (Real.exp_pos 1) hr_ϑ]⟩⟩
  let F : (ℝ × V1Param) × Three → Three := fun q => v1Field r_u r_ϑ q.1.1 q.1.2 q.2
  have hF_cd : ContDiffOn ℝ ∞ F univ := (v1Field_contDiff_joint r_u r_ϑ).contDiffOn
  -- Apply `I41.exists_parametricODESolution` around every `(0, μ₀, y₀)` with `y₀ ∈ K_box`.
  have hloc : ∀ y₀ : Three, y₀ ∈ K_box →
      ∃ (r : ℝ) (S : I41.ParametricODESolution 0 1 F univ (0, μ₀) y₀ (fun t => v1Lin t y₀)),
        0 < r ∧
        (∀ q ∈ Metric.ball ((0, μ₀), y₀) r,
          ContDiffAt ℝ 6 S.solMap q ∧
          S.solMap q ⟨0, le_rfl, zero_le_one⟩ = q.2 ∧
          ∀ t : Icc (0 : ℝ) 1,
            HasDerivWithinAt (fun s => S.solMap q (I41.clampIcc 0 1 zero_le_one s))
              (F (q.1, S.solMap q t)) (Icc 0 1) t) ∧
        (∃ M : ℝ, 0 < M ∧ ∀ q ∈ Metric.ball ((0, μ₀), y₀) r,
          ∀ k ≤ 5, ‖iteratedFDeriv ℝ k S.solMap q‖ ≤ M) := by
    intro y₀ _
    obtain ⟨S⟩ := I41.exists_parametricODESolution
      (a := 0) (b := 1) (lam₀ := (0, μ₀)) (x₀ := y₀) (u₀ := fun t => v1Lin t y₀)
      le_rfl zero_le_one isOpen_univ hF_cd
      (fun _ _ => mem_univ _) (Prod.ext rfl (Prod.ext rfl (by simp [v1Lin])))
      (fun t _ => by
        have hd := (v1Lin_hasDerivAt t y₀).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
        exact hd.congr_deriv (Prod.ext (by simp [F, v1Field])
          (Prod.ext (by simp [F, v1Field]) (by simp [F, v1Field, v1Lin]))))
    have hcd_ev : ∀ᶠ q in 𝓝 ((0, μ₀), y₀), ContDiffAt ℝ 6 S.solMap q :=
      (S.contDiff_solMap.of_le (by simp : ((6 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).eventually
        (by simp)
    have hev := hcd_ev.and ((S.solMap_zero.mono fun q hq => hq le_rfl zero_le_one).and
      (S.solMap_derivWithin.mono fun q hq => hq zero_le_one))
    obtain ⟨r₀, hr₀, hr₀_spec⟩ := Metric.eventually_nhds_iff.mp hev
    have hcont_it : ∀ k ≤ 5, ContinuousOn (iteratedFDeriv ℝ k S.solMap)
        (Metric.closedBall ((0, μ₀), y₀) (r₀ / 2)) := fun k hk q hq =>
      ((hr₀_spec ((Metric.mem_closedBall.mp hq).trans_lt (half_lt_self hr₀))).1.continuousAt_iteratedFDeriv
        (by exact_mod_cast (by omega : k ≤ 6))).continuousWithinAt
    have hb_k : ∀ k : ℕ, ∃ Mk : ℝ, k ≤ 5 →
        ∀ q ∈ Metric.closedBall ((0, μ₀), y₀) (r₀ / 2), ‖iteratedFDeriv ℝ k S.solMap q‖ ≤ Mk := fun k => by
      by_cases hk : k ≤ 5
      · obtain ⟨Mk, hMk⟩ := (isCompact_closedBall ((0, μ₀), y₀) (r₀ / 2)).exists_bound_of_continuousOn
          (hcont_it k hk)
        exact ⟨Mk, fun _ => hMk⟩
      · exact ⟨0, fun h => (hk h).elim⟩
    choose Mk hMk using hb_k
    let M : ℝ := 1 + max (Mk 0) (max (Mk 1) (max (Mk 2) (max (Mk 3) (max (Mk 4) (Mk 5)))))
    refine ⟨r₀ / 2, S, half_pos hr₀,
      fun q hq => hr₀_spec ((Metric.mem_ball.mp hq).trans (half_lt_self hr₀)),
      M, ?_, fun q hq k hk => ?_⟩
    · have h0 : 0 ≤ Mk 0 := (norm_nonneg _).trans
        (hMk 0 (by omega) ((0, μ₀), y₀) (Metric.mem_closedBall_self (half_pos hr₀).le))
      dsimp only [M]; linarith only [h0, le_max_left (Mk 0) (max (Mk 1) (max (Mk 2) (max (Mk 3) (max (Mk 4) (Mk 5)))))]
    · have h1 := hMk k hk q (Metric.ball_subset_closedBall hq)
      have h2 : Mk k ≤ max (Mk 0) (max (Mk 1) (max (Mk 2) (max (Mk 3) (max (Mk 4) (Mk 5))))) := by
        interval_cases k
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      dsimp only [M]; linarith only [h1, h2]
  choose rad S_loc hrad_pos hS_spec hM_ex using hloc
  obtain ⟨t_fin, ht_sub⟩ := hK_comp.elim_finite_subcover
    (fun y : K_box => Metric.ball y.1 (rad y.1 y.2))
    (fun _ => Metric.isOpen_ball)
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hrad_pos y hy)⟩)
  have ht_ne : t_fin.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; subst hempty
    obtain ⟨y, hy⟩ := hK_ne; have := ht_sub hy; simp at this
  choose M_loc hM_loc_pos hM_loc_bd using fun (y : K_box) => hM_ex y.1 y.2
  let M_sup : ℝ := t_fin.sup' ht_ne M_loc
  have hM_sup_pos : 0 < M_sup := by
    obtain ⟨y, hy⟩ := ht_ne; exact (hM_loc_pos y).trans_le (Finset.le_sup' M_loc hy)
  -- Lebesgue number for `t_fin` covering `K_box`
  have hleb : ∃ δ_leb : ℝ, 0 < δ_leb ∧
      ∀ p ∈ K_box, ∃ y ∈ t_fin, dist p y.1 + δ_leb < rad y.1 y.2 := by
    let g_fn : Three → ℝ := fun p => t_fin.sup' ht_ne fun y => rad y.1 y.2 - dist p y.1
    have hg_cont : Continuous g_fn :=
      Continuous.finset_sup'_apply ht_ne fun y _ =>
        continuous_const.sub (continuous_id.dist continuous_const)
    have hg_pos : ∀ p ∈ K_box, 0 < g_fn p := fun p hp => by
      obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.mp (ht_sub hp)
      exact (sub_pos.mpr (Metric.mem_ball.mp hpy)).trans_le
        (Finset.le_sup' (fun z : K_box => rad z.1 z.2 - dist p z.1) hy)
    obtain ⟨p₀, hp₀, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hg_cont.continuousOn
    refine ⟨g_fn p₀ / 2, half_pos (hg_pos p₀ hp₀), fun p hp => ?_⟩
    obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_sup' ht_ne
      (fun z : K_box => rad z.1 z.2 - dist p z.1)
    exact ⟨y, hy, by
      have hmin : g_fn p₀ ≤ g_fn p := hp₀_min hp
      have heq_y : g_fn p = rad y.1 y.2 - dist p y.1 := hyeq
      linarith only [hmin, heq_y, hg_pos p₀ hp₀]⟩
  obtain ⟨δ_leb, hδ_leb_pos, hleb_spec⟩ := hleb
  obtain ⟨M_pert, hM_pert_pos, hM_pert⟩ := v1Pert_bound_direct hr_u hr_ϑ hδ_leb_pos
  let δ_p : ℝ := min δ_leb (min (r_u / 4) 1)
  have hδ_p_pos : 0 < δ_p := lt_min hδ_leb_pos (lt_min (by linarith only [hr_u]) zero_lt_one)
  let ξ_max : ℝ := min δ_p (min (1 / (4 * M_pert))
    (min (r_u / (4 * M_pert)) (r_ϑ / (2 * M_pert))))
  have hξ_max_pos : 0 < ξ_max :=
    lt_min hδ_p_pos (lt_min (div_pos zero_lt_one (by linarith only [hM_pert_pos]))
      (lt_min (div_pos hr_u (by linarith only [hM_pert_pos]))
        (div_pos hr_ϑ (by linarith only [hM_pert_pos]))))
  -- Global Lipschitz constant of `v1Field` for fixed `(ξ₀, μ)`
  have hlip_field : ∀ ξ₀ μ, ∃ K_L : ℝ,
      ∀ x y : Three, ‖v1Field r_u r_ϑ ξ₀ μ x - v1Field r_u r_ϑ ξ₀ μ y‖ ≤ K_L * ‖x - y‖ := by
    intro ξ₀ μ
    obtain ⟨Lp, _, hLp⟩ := (v1Pert_contDiffBounded hr_u hr_ϑ μ 1).fderiv_cdb.bounded
    refine ⟨1 + |ξ₀| * Lp, fun x y => ?_⟩
    have hdiff_p : ‖v1Pert r_u r_ϑ μ x - v1Pert r_u r_ϑ μ y‖ ≤ Lp * ‖x - y‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (v1Pert_contDiffBounded hr_u hr_ϑ μ 1).differentiable z)
        (fun z _ => hLp z) convex_univ (mem_univ y) (mem_univ x)
    have hsplit : v1Field r_u r_ϑ ξ₀ μ x - v1Field r_u r_ϑ ξ₀ μ y =
        (0, 0, -(x.2.2 - y.2.2)) + ξ₀ • (v1Pert r_u r_ϑ μ x - v1Pert r_u r_ϑ μ y) := by
      ext <;> simp [v1Field, v1Pert] <;> ring
    rw [hsplit]
    have h1 : ‖((0 : ℝ), (0 : ℝ), -(x.2.2 - y.2.2))‖ ≤ ‖x - y‖ := by
      change max |(0 : ℝ)| (max |(0 : ℝ)| |-(x.2.2 - y.2.2)|) ≤ ‖x - y‖
      simp only [abs_zero, abs_neg]
      exact max_le (norm_nonneg _) (max_le (norm_nonneg _)
        ((norm_snd_le (x - y).2).trans (norm_snd_le (x - y))))
    calc _ ≤ ‖((0 : ℝ), (0 : ℝ), -(x.2.2 - y.2.2))‖ +
            ‖ξ₀ • (v1Pert r_u r_ϑ μ x - v1Pert r_u r_ϑ μ y)‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ + |ξ₀| * (Lp * ‖x - y‖) := add_le_add h1
          (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hdiff_p (abs_nonneg _))
      _ = (1 + |ξ₀| * Lp) * ‖x - y‖ := by ring
  -- Distance helper for any chart `y` covering `p`
  have hdist_ball : ∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p, ∀ p : Three, ∀ y : K_box,
      dist p y.1 + δ_leb < rad y.1 y.2 → dist ((ξ₀, μ), p) ((0, μ₀), y.1) < rad y.1 y.2 := by
    intro ξ₀ hξ μ hμ p y hdy
    rw [Prod.dist_eq]
    have h1d : dist (ξ₀, μ) (0, μ₀) < δ_leb := by
      rw [Prod.dist_eq]
      exact max_lt (by
          rw [Real.dist_eq, sub_zero]
          exact hξ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        ((Metric.mem_ball.mp hμ).trans_le (min_le_left _ _))
    exact max_lt (h1d.trans_le (by linarith only [hdy, dist_nonneg (x := p) (y := y.1)]))
      (by linarith only [hdy, hδ_leb_pos])
  -- `M_pert * |ξ₀|` margin helper
  have hMp_lt : ∀ ξ₀, |ξ₀| < ξ_max →
      M_pert * |ξ₀| < 1 / 4 ∧ M_pert * |ξ₀| < r_u / 4 ∧ M_pert * |ξ₀| < r_ϑ / 2 := fun ξ₀ hξ => by
    have h1 : |ξ₀| < 1 / (4 * M_pert) := hξ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : |ξ₀| < r_u / (4 * M_pert) :=
      hξ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h3 : |ξ₀| < r_ϑ / (2 * M_pert) :=
      hξ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨(mul_lt_mul_of_pos_left h1 hM_pert_pos).trans_eq (by field_simp [hM_pert_pos.ne']),
      (mul_lt_mul_of_pos_left h2 hM_pert_pos).trans_eq (by field_simp [hM_pert_pos.ne']),
      (mul_lt_mul_of_pos_left h3 hM_pert_pos).trans_eq (by field_simp [hM_pert_pos.ne'])⟩
  -- Box clamping projection onto `K_box`
  let clampK : Three → Three := fun p =>
    (max a₁ (min b₁ p.1), max a₂ (min b₂ p.2.1), max a₃ (min b₃ p.2.2))
  have hclampK_mem : ∀ p : Three, clampK p ∈ K_box := fun p =>
    ⟨⟨le_max_left _ _, max_le ha₁b₁ (min_le_left _ _)⟩,
     ⟨le_max_left _ _, max_le ha₂b₂ (min_le_left _ _)⟩,
     ⟨le_max_left _ _, max_le ha₃b₃ (min_le_left _ _)⟩⟩
  let chooseY : Three → K_box := fun p =>
    if hp : p ∈ K_box then (hleb_spec p hp).choose else ⟨(0, μ₀.1, 0),
      ⟨by dsimp [a₁]; norm_num, by dsimp [b₁]; norm_num⟩,
      ⟨by dsimp [a₂]; linarith only [hr_u], by dsimp [b₂]; linarith only [hr_u]⟩,
      ⟨by dsimp [a₃]; linarith only [mul_pos (Real.exp_pos 1) hr_ϑ],
       by dsimp [b₃]; linarith only [mul_pos (Real.exp_pos 1) hr_ϑ]⟩⟩
  let φ_box : ℝ → V1Param → ℝ → Three → Three := fun ξ₀ μ t p =>
    (S_loc (chooseY p).1 (chooseY p).2).solMap ((ξ₀, μ), p) (I41.clampIcc 0 1 zero_le_one t)
  have hφ_box_ode : ∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p, ∀ p ∈ K_box,
      φ_box ξ₀ μ 0 p = p ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => φ_box ξ₀ μ s p)
          (v1Field r_u r_ϑ ξ₀ μ (φ_box ξ₀ μ t p)) (Icc 0 1) t := by
    intro ξ₀ hξ μ hμ p hp
    have hsp := (hleb_spec p hp).choose_spec
    have hcy : chooseY p = (hleb_spec p hp).choose := by simp [chooseY, hp]
    have hspec := (hS_spec (chooseY p).1 (chooseY p).2) ((ξ₀, μ), p)
      (by rw [hcy]; exact hdist_ball ξ₀ hξ μ hμ p _ hsp.2)
    have hcl0 : I41.clampIcc 0 1 zero_le_one 0 = ⟨0, le_rfl, zero_le_one⟩ :=
      Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
    refine ⟨?_, fun t ht => ?_⟩
    · dsimp only [φ_box]; rw [hcl0]; exact hspec.2.1
    · have hcl : I41.clampIcc 0 1 zero_le_one t = ⟨t, ht⟩ :=
        Set.projIcc_of_mem zero_le_one ht
      simpa only [φ_box, F, hcl] using hspec.2.2 ⟨t, ht⟩
  have hφ_box_eq_S : ∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p, ∀ y : K_box,
      ∀ p ∈ K_box, dist p y.1 + δ_leb < rad y.1 y.2 →
      ∀ t : Icc (0 : ℝ) 1,
        φ_box ξ₀ μ t p = (S_loc y.1 y.2).solMap ((ξ₀, μ), p) t := by
    intro ξ₀ hξ μ hμ y p hp hdy t
    obtain ⟨K_L, hKL⟩ := hlip_field ξ₀ μ
    have h1 := hφ_box_ode ξ₀ hξ μ hμ p hp
    have hspec := hS_spec y.1 y.2 ((ξ₀, μ), p) (hdist_ball ξ₀ hξ μ hμ p y hdy)
    have hcl0 : I41.clampIcc 0 1 zero_le_one 0 = ⟨0, le_rfl, zero_le_one⟩ :=
      Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
    have huniq := ode_unique_Icc hKL
      (f := v1Field r_u r_ϑ ξ₀ μ)
      (γ₁ := fun s => φ_box ξ₀ μ s p)
      (γ₂ := fun s => (S_loc y.1 y.2).solMap ((ξ₀, μ), p) (I41.clampIcc 0 1 zero_le_one s))
      (a := 0) (b := 1)
      (by rw [h1.1, hcl0, hspec.2.1]) h1.2
      (fun s hs => by
        have hcl : I41.clampIcc 0 1 zero_le_one s = ⟨s, hs⟩ :=
          Set.projIcc_of_mem zero_le_one hs
        simpa only [F, hcl] using hspec.2.2 ⟨s, hs⟩)
      t.1 t.2
    have hclt : I41.clampIcc 0 1 zero_le_one t.1 = t :=
      Set.projIcc_of_mem zero_le_one t.2
    simpa only [hclt] using huniq
  -- `O(|ξ₀|)` bound on `φ_box t p - v1Lin t p` for `p ∈ K_box`
  have hpert_bd : ∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p, ∀ p ∈ K_box, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖φ_box ξ₀ μ t p - v1Lin t p‖ ≤ M_pert * |ξ₀| := by
    intro ξ₀ hξ μ hμ p hp t ht
    have hμ_cb : μ ∈ Metric.closedBall μ₀ δ_leb :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hμ)
    have hode := hφ_box_ode ξ₀ hξ μ hμ p hp
    have h1 : |(φ_box ξ₀ μ t p).1 - p.1| ≤ M_pert * |ξ₀| := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc (0 : ℝ) t)
        (f := fun τ => (φ_box ξ₀ μ τ p).1)
        (f' := fun τ => ξ₀ * v1E r_u r_ϑ μ (φ_box ξ₀ μ τ p))
        (C := M_pert * |ξ₀|)
        (fun s (hs : s ∈ Icc 0 t) =>
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
            ((hode.2 s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)))
        (fun s _ => by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((norm_fst_le _).trans (hM_pert μ hμ_cb _)) (abs_nonneg _))
        (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
      rw [hode.1, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmvt
      exact hmvt.trans (mul_le_of_le_one_right (mul_nonneg hM_pert_pos.le (abs_nonneg _)) ht.2)
    have h2 : |(φ_box ξ₀ μ t p).2.1 - p.2.1| ≤ M_pert * |ξ₀| := by
      let p2 : Three →L[ℝ] ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc (0 : ℝ) t)
        (f := fun τ => (φ_box ξ₀ μ τ p).2.1)
        (f' := fun τ => ξ₀ * v1U r_u r_ϑ μ (φ_box ξ₀ μ τ p))
        (C := M_pert * |ξ₀|)
        (fun s (hs : s ∈ Icc 0 t) => p2.hasFDerivAt.comp_hasDerivWithinAt s
          ((hode.2 s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)))
        (fun s _ => by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (((norm_fst_le _).trans (norm_snd_le _)).trans (hM_pert μ hμ_cb _)) (abs_nonneg _))
        (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
      rw [hode.1, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmvt
      exact hmvt.trans (mul_le_of_le_one_right (mul_nonneg hM_pert_pos.le (abs_nonneg _)) ht.2)
    have h3 : |(φ_box ξ₀ μ t p).2.2 - Real.exp (-t) * p.2.2| ≤ M_pert * |ξ₀| := by
      let p3 : Three →L[ℝ] ℝ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      let ψ : ℝ → ℝ := fun τ => Real.exp τ * (φ_box ξ₀ μ τ p).2.2
      have hψ_d : ∀ s ∈ Icc (0 : ℝ) t,
          HasDerivWithinAt ψ (Real.exp s * (ξ₀ * v1Th r_u r_ϑ μ (φ_box ξ₀ μ s p))) (Icc 0 t) s :=
        fun s hs => by
          have hc := p3.hasFDerivAt.comp_hasDerivWithinAt s
            ((hode.2 s ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
          exact ((Real.hasDerivAt_exp s).hasDerivWithinAt.mul hc).congr_deriv (by
            change Real.exp s * (φ_box ξ₀ μ s p).2.2 +
                Real.exp s * (-(φ_box ξ₀ μ s p).2.2 + ξ₀ * v1Th r_u r_ϑ μ (φ_box ξ₀ μ s p)) = _
            ring)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ψ) (f' := fun s => Real.exp s * (ξ₀ * v1Th r_u r_ϑ μ (φ_box ξ₀ μ s p)))
        (C := Real.exp t * (M_pert * |ξ₀|)) hψ_d
        (fun s hs => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s), abs_mul, mul_comm |ξ₀|]
          exact mul_le_mul (Real.exp_le_exp.mpr hs.2)
            (mul_le_mul_of_nonneg_right
              (((norm_snd_le _).trans (norm_snd_le _)).trans (hM_pert μ hμ_cb _)) (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos t).le)
        (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
      rw [show ψ 0 = p.2.2 by simp [ψ, hode.1], Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
        abs_of_nonneg ht.1] at hmvt
      have hdiv : |ψ t - p.2.2| * Real.exp (-t) ≤ M_pert * |ξ₀| := by
        calc |ψ t - p.2.2| * Real.exp (-t)
            ≤ (Real.exp t * (M_pert * |ξ₀|) * t) * Real.exp (-t) :=
              mul_le_mul_of_nonneg_right hmvt (Real.exp_pos _).le
          _ = (Real.exp t * Real.exp (-t)) * (M_pert * |ξ₀| * t) := by ring
          _ = M_pert * |ξ₀| * t := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          _ ≤ M_pert * |ξ₀| := mul_le_of_le_one_right (mul_nonneg hM_pert_pos.le (abs_nonneg _)) ht.2
      have heq : (φ_box ξ₀ μ t p).2.2 - Real.exp (-t) * p.2.2 = (ψ t - p.2.2) * Real.exp (-t) := by
        dsimp only [ψ]; rw [sub_mul, mul_comm (Real.exp t), mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, mul_one]; ring
      rwa [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
    change max |(φ_box ξ₀ μ t p).1 - p.1|
      (max |(φ_box ξ₀ μ t p).2.1 - p.2.1| |(φ_box ξ₀ μ t p).2.2 - Real.exp (-t) * p.2.2|) ≤ M_pert * |ξ₀|
    exact max_le h1 (max_le h2 h3)
  -- Global flow definition
  let φ : ℝ → V1Param → ℝ → Three → Three := fun ξ₀ μ t p =>
    v1Lin t p + (φ_box ξ₀ μ t (clampK p) - v1Lin t (clampK p))
  -- Key ODE helper for ANY box-clamped extension `(q, r) ↦ v1Lin t q + (φ_box t r - v1Lin t r)`
  have hshift_ode : ∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p, ∀ q r : Three, r ∈ K_box →
      (q.1 ≤ -(1/2) ∧ r.1 ≤ -(1/2) ∨ (3/2 : ℝ) ≤ q.1 ∧ (3/2 : ℝ) ≤ r.1 ∨ q.1 = r.1) →
      (q.2.1 ≤ μ₀.1 - 2 * r_u ∧ r.2.1 ≤ μ₀.1 - 2 * r_u ∨
        μ₀.1 + 2 * r_u ≤ q.2.1 ∧ μ₀.1 + 2 * r_u ≤ r.2.1 ∨ q.2.1 = r.2.1) →
      (q.2.2 ≤ -3 * Real.exp 1 * r_ϑ ∧ r.2.2 ≤ -3 * Real.exp 1 * r_ϑ ∨
        3 * Real.exp 1 * r_ϑ ≤ q.2.2 ∧ 3 * Real.exp 1 * r_ϑ ≤ r.2.2 ∨ q.2.2 = r.2.2) →
      ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ => v1Lin τ q + (φ_box ξ₀ μ τ r - v1Lin τ r))
          (v1Field r_u r_ϑ ξ₀ μ (v1Lin s q + (φ_box ξ₀ μ s r - v1Lin s r))) (Icc 0 1) s := by
    intro ξ₀ hξ μ hμ q r hr hc1 hc2 hc3 s hs
    have hbc := hφ_box_ode ξ₀ hξ μ hμ r hr
    have hbd := hpert_bd ξ₀ hξ μ hμ r hr s hs
    obtain ⟨hmp1, hmp2, hmp3⟩ := hMp_lt ξ₀ hξ
    have hu_abs_μ : |μ.1 - μ₀.1| < r_u / 4 := by
      have hd : dist μ μ₀ < δ_p := Metric.mem_ball.mp hμ
      rw [Prod.dist_eq] at hd
      exact ((le_max_left _ _).trans_lt hd).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hprod : 1 ≤ Real.exp (-s) * Real.exp 1 := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith only [hs.2])
    have hpert_eq : v1Pert r_u r_ϑ μ (v1Lin s q + (φ_box ξ₀ μ s r - v1Lin s r)) =
        v1Pert r_u r_ϑ μ (φ_box ξ₀ μ s r) := by
      apply v1Pert_eq_of_same_side hr_u hr_ϑ μ
      · have hd1 : |(φ_box ξ₀ μ s r).1 - r.1| < 1 / 4 :=
          ((norm_fst_le _).trans hbd).trans_lt hmp1
        rcases hc1 with ⟨hq, hr'⟩ | ⟨hq, hr'⟩ | heq
        · exact Or.inl ⟨by dsimp [v1Lin]; linarith only [hq, (abs_lt.mp hd1).2],
            by linarith only [hr', (abs_lt.mp hd1).2]⟩
        · exact Or.inr (Or.inl ⟨by dsimp [v1Lin]; linarith only [hq, (abs_lt.mp hd1).1],
            by linarith only [hr', (abs_lt.mp hd1).1]⟩)
        · exact Or.inr (Or.inr (by dsimp [v1Lin]; rw [heq]; ring))
      · have hd2 : |(φ_box ξ₀ μ s r).2.1 - r.2.1| < r_u / 4 :=
          (((norm_fst_le _).trans (norm_snd_le _)).trans hbd).trans_lt hmp2
        rcases hc2 with ⟨hq, hr'⟩ | ⟨hq, hr'⟩ | heq
        · exact Or.inl ⟨by dsimp [v1Lin]; linarith only [hq, (abs_lt.mp hd2).2, (abs_lt.mp hu_abs_μ).1, hr_u],
            by linarith only [hr', (abs_lt.mp hd2).2, (abs_lt.mp hu_abs_μ).1, hr_u]⟩
        · exact Or.inr (Or.inl ⟨by dsimp [v1Lin]; linarith only [hq, (abs_lt.mp hd2).1, (abs_lt.mp hu_abs_μ).2, hr_u],
            by linarith only [hr', (abs_lt.mp hd2).1, (abs_lt.mp hu_abs_μ).2, hr_u]⟩)
        · exact Or.inr (Or.inr (by dsimp [v1Lin]; rw [heq]; ring))
      · have hd3 : |(φ_box ξ₀ μ s r).2.2 - Real.exp (-s) * r.2.2| < r_ϑ / 2 :=
          (((norm_snd_le _).trans (norm_snd_le _)).trans hbd).trans_lt hmp3
        rcases hc3 with ⟨hq, hr'⟩ | ⟨hq, hr'⟩ | heq
        · have hq' : Real.exp (-s) * q.2.2 ≤ -3 * r_ϑ :=
            (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le).trans (by nlinarith only [hprod, hr_ϑ])
          have hr'' : Real.exp (-s) * r.2.2 ≤ -3 * r_ϑ :=
            (mul_le_mul_of_nonneg_left hr' (Real.exp_pos _).le).trans (by nlinarith only [hprod, hr_ϑ])
          exact Or.inl ⟨by dsimp [v1Lin]; linarith only [hq', (abs_lt.mp hd3).2, hr_ϑ],
            by linarith only [hr'', (abs_lt.mp hd3).2, hr_ϑ]⟩
        · have hq' : 3 * r_ϑ ≤ Real.exp (-s) * q.2.2 :=
            (by nlinarith only [hprod, hr_ϑ] : 3 * r_ϑ ≤ Real.exp (-s) * (3 * Real.exp 1 * r_ϑ)).trans
              (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le)
          have hr'' : 3 * r_ϑ ≤ Real.exp (-s) * r.2.2 :=
            (by nlinarith only [hprod, hr_ϑ] : 3 * r_ϑ ≤ Real.exp (-s) * (3 * Real.exp 1 * r_ϑ)).trans
              (mul_le_mul_of_nonneg_left hr' (Real.exp_pos _).le)
          exact Or.inr (Or.inl ⟨by dsimp [v1Lin]; linarith only [hq', (abs_lt.mp hd3).1, hr_ϑ],
            by linarith only [hr'', (abs_lt.mp hd3).1, hr_ϑ]⟩)
        · exact Or.inr (Or.inr (by dsimp [v1Lin]; rw [heq]; ring))
    have hd := (v1Lin_hasDerivAt s q).hasDerivWithinAt.add
      ((hbc.2 s hs).sub (v1Lin_hasDerivAt s r).hasDerivWithinAt)
    refine hd.congr_deriv ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change 0 + (ξ₀ * v1E r_u r_ϑ μ (φ_box ξ₀ μ s r) - 0) =
        ξ₀ * v1E r_u r_ϑ μ (v1Lin s q + (φ_box ξ₀ μ s r - v1Lin s r))
      rw [show v1E r_u r_ϑ μ (φ_box ξ₀ μ s r) = v1E r_u r_ϑ μ (v1Lin s q + (φ_box ξ₀ μ s r - v1Lin s r)) from
        congrArg Prod.fst hpert_eq.symm]; ring
    · change 0 + (ξ₀ * v1U r_u r_ϑ μ (φ_box ξ₀ μ s r) - 0) =
        ξ₀ * v1U r_u r_ϑ μ (v1Lin s q + (φ_box ξ₀ μ s r - v1Lin s r))
      rw [show v1U r_u r_ϑ μ (φ_box ξ₀ μ s r) = v1U r_u r_ϑ μ (v1Lin s q + (φ_box ξ₀ μ s r - v1Lin s r)) from
        congrArg (fun z => z.2.1) hpert_eq.symm]; ring
    · change -Real.exp (-s) * q.2.2 + ((-(φ_box ξ₀ μ s r).2.2 +
          ξ₀ * v1Th r_u r_ϑ μ (φ_box ξ₀ μ s r)) - (-Real.exp (-s) * r.2.2)) =
        -(v1Lin s q + (φ_box ξ₀ μ s r - v1Lin s r)).2.2 +
          ξ₀ * v1Th r_u r_ϑ μ (v1Lin s q + (φ_box ξ₀ μ s r - v1Lin s r))
      rw [show v1Th r_u r_ϑ μ (φ_box ξ₀ μ s r) = v1Th r_u r_ϑ μ (v1Lin s q + (φ_box ξ₀ μ s r - v1Lin s r)) from
        congrArg (fun z => z.2.2) hpert_eq.symm]
      change -Real.exp (-s) * q.2.2 + (-(φ_box ξ₀ μ s r).2.2 +
          ξ₀ * v1Th r_u r_ϑ μ (v1Lin s q + (φ_box ξ₀ μ s r - v1Lin s r)) - -Real.exp (-s) * r.2.2) =
        -(Real.exp (-s) * q.2.2 + ((φ_box ξ₀ μ s r).2.2 - Real.exp (-s) * r.2.2)) +
          ξ₀ * v1Th r_u r_ϑ μ (v1Lin s q + (φ_box ξ₀ μ s r - v1Lin s r))
      ring
  -- `φ` solves `v1Field` globally on `[0, 1]`!
  have hφ_ode : ∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p, ∀ p : Three,
      φ ξ₀ μ 0 p = p ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => φ ξ₀ μ s p) (v1Field r_u r_ϑ ξ₀ μ (φ ξ₀ μ t p)) (Icc 0 1) t := by
    intro ξ₀ hξ μ hμ p
    refine ⟨by simp [φ, v1Lin, (hφ_box_ode ξ₀ hξ μ hμ (clampK p) (hclampK_mem p)).1], fun t ht => ?_⟩
    apply hshift_ode ξ₀ hξ μ hμ p (clampK p) (hclampK_mem p)
    · by_cases hlo : p.1 < a₁
      · exact Or.inl ⟨by dsimp [a₁] at hlo; linarith only [hlo],
          by dsimp [clampK, a₁, b₁]; rw [min_eq_right (by linarith only [hlo]),
            max_eq_left (by linarith only [hlo])]; norm_num⟩
      · by_cases hhi : b₁ < p.1
        · exact Or.inr (Or.inl ⟨by dsimp [b₁] at hhi; linarith only [hhi],
            by dsimp [clampK, a₁, b₁]; rw [min_eq_left hhi.le, max_eq_right (by norm_num)]; norm_num⟩)
        · exact Or.inr (Or.inr (by dsimp [clampK]; rw [min_eq_right (le_of_not_gt hhi),
            max_eq_right (le_of_not_gt hlo)]))
    · by_cases hlo : p.2.1 < a₂
      · exact Or.inl ⟨by dsimp [a₂] at hlo; linarith only [hlo, hr_u],
          by dsimp [clampK, a₂, b₂]; rw [min_eq_right (by linarith only [hlo, hr_u]),
            max_eq_left (by linarith only [hlo])]; linarith only [hr_u]⟩
      · by_cases hhi : b₂ < p.2.1
        · exact Or.inr (Or.inl ⟨by dsimp [b₂] at hhi; linarith only [hhi, hr_u],
            by dsimp [clampK, a₂, b₂]; rw [min_eq_left hhi.le,
              max_eq_right (by linarith only [hr_u])]; linarith only [hr_u]⟩)
        · exact Or.inr (Or.inr (by dsimp [clampK]; rw [min_eq_right (le_of_not_gt hhi),
            max_eq_right (le_of_not_gt hlo)]))
    · have he_p := mul_pos (Real.exp_pos 1) hr_ϑ
      by_cases hlo : p.2.2 < a₃
      · exact Or.inl ⟨by dsimp [a₃] at hlo; linarith only [hlo, he_p],
          by dsimp [clampK, a₃, b₃]; rw [min_eq_right (by linarith only [hlo, he_p]),
            max_eq_left (by linarith only [hlo])]; linarith only [he_p]⟩
      · by_cases hhi : b₃ < p.2.2
        · exact Or.inr (Or.inl ⟨by dsimp [b₃] at hhi; linarith only [hhi, he_p],
            by dsimp [clampK, a₃, b₃]; rw [min_eq_left hhi.le,
              max_eq_right (by linarith only [he_p])]; linarith only [he_p]⟩)
        · exact Or.inr (Or.inr (by dsimp [clampK]; rw [min_eq_right (le_of_not_gt hhi),
            max_eq_right (le_of_not_gt hlo)]))
    · exact ht
  -- Semigroup property
  have hφ_semi : ∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p, ∀ p : Three,
      ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
        φ ξ₀ μ (s + t) p = φ ξ₀ μ s (φ ξ₀ μ t p) := by
    intro ξ₀ hξ μ hμ p s t hs ht hst
    obtain ⟨K_L, hKL⟩ := hlip_field ξ₀ μ
    have h1 := hφ_ode ξ₀ hξ μ hμ p
    have h2 := hφ_ode ξ₀ hξ μ hμ (φ ξ₀ μ t p)
    have hshift : ∀ τ ∈ Icc (0 : ℝ) s,
        HasDerivWithinAt (fun u => φ ξ₀ μ (u + t) p)
          (v1Field r_u r_ϑ ξ₀ μ (φ ξ₀ μ (τ + t) p)) (Icc 0 s) τ := fun τ hτ => by
      have hm : τ + t ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hτ.1, ht], by linarith only [hτ.2, hst]⟩
      have hmap : MapsTo (fun u : ℝ => u + t) (Icc 0 s) (Icc 0 1) := fun u hu =>
        ⟨by linarith only [hu.1, ht], by linarith only [hu.2, hst]⟩
      have hc := HasDerivWithinAt.scomp τ (h1.2 (τ + t) hm)
        ((hasDerivAt_id' τ).add_const t).hasDerivWithinAt hmap
      simpa only [Function.comp_def, one_smul] using hc
    exact ode_unique_Icc hKL (by simp [h2.1]) hshift
      (fun τ hτ => (h2.2 τ ⟨hτ.1, hτ.2.trans (by linarith only [ht, hst])⟩).mono
        (Icc_subset_Icc_right (by linarith only [ht, hst])))
      s ⟨hs, le_rfl⟩
  -- Shared local representation of `g(t, q) := φ(ξ₀, μ, t, q) - v1Lin t q` near ANY `p ∈ Three`
  have hlocal_rep : ∀ (p : Three),
      ∃ (y : K_box) (π : Three → Three) (Lπ : Three →L[ℝ] Three),
        y ∈ t_fin ∧ π p ∈ K_box ∧ dist (π p) y.1 + δ_leb < rad y.1 y.2 ∧
        ContDiff ℝ ∞ π ∧ ‖Lπ‖ ≤ 1 ∧
        (∀ q : Three, π q = π p + Lπ (q - p)) ∧
        ∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p, ∀ t : Icc (0 : ℝ) 1,
          (fun q => φ ξ₀ μ t q - v1Lin t q) =ᶠ[𝓝 p]
            fun q => (S_loc y.1 y.2).solMap ((ξ₀, μ), π q) t - v1Lin t (π q) := by
    intro p
    let c1 : Bool := decide (p.1 < -(1/2) ∨ (3/2 : ℝ) < p.1)
    let π_1 : ℝ → ℝ := fun x =>
      if p.1 < -(1/2) then -(1/2) else if (3/2 : ℝ) < p.1 then 3/2 else x
    let π_2 : ℝ → ℝ := fun u =>
      if p.2.1 < μ₀.1 - 2 * r_u then μ₀.1 - 2 * r_u
      else if μ₀.1 + 2 * r_u < p.2.1 then μ₀.1 + 2 * r_u else u
    let π_3 : ℝ → ℝ := fun θ =>
      if p.2.2 < -3 * Real.exp 1 * r_ϑ then -3 * Real.exp 1 * r_ϑ
      else if 3 * Real.exp 1 * r_ϑ < p.2.2 then 3 * Real.exp 1 * r_ϑ else θ
    let π : Three → Three := fun q => (π_1 q.1, π_2 q.2.1, π_3 q.2.2)
    let l1 : ℝ →L[ℝ] ℝ := if p.1 < -(1/2) then 0 else if (3/2 : ℝ) < p.1 then 0 else .id ℝ ℝ
    let l2 : ℝ →L[ℝ] ℝ := if p.2.1 < μ₀.1 - 2 * r_u then 0 else if μ₀.1 + 2 * r_u < p.2.1 then 0 else .id ℝ ℝ
    let l3 : ℝ →L[ℝ] ℝ := if p.2.2 < -3 * Real.exp 1 * r_ϑ then 0
      else if 3 * Real.exp 1 * r_ϑ < p.2.2 then 0 else .id ℝ ℝ
    let Lπ : Three →L[ℝ] Three :=
      (l1.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).prod
      ((l2.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
       (l3.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
    have hLπ_norm : ‖Lπ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      have hl_bd : ∀ (l : ℝ →L[ℝ] ℝ) (x : ℝ),
          (l = 0 ∨ l = .id ℝ ℝ) → ‖l x‖ ≤ |x| := fun l x hl => by
        rcases hl with rfl | rfl <;> simp
      have h1' : ‖l1 v.1‖ ≤ ‖v‖ := (hl_bd l1 v.1 (by dsimp [l1]; split_ifs <;> simp)).trans (norm_fst_le v)
      have h2' : ‖l2 v.2.1‖ ≤ ‖v‖ := (hl_bd l2 v.2.1 (by dsimp [l2]; split_ifs <;> simp)).trans
        ((norm_fst_le v.2).trans (norm_snd_le v))
      have h3' : ‖l3 v.2.2‖ ≤ ‖v‖ := (hl_bd l3 v.2.2 (by dsimp [l3]; split_ifs <;> simp)).trans
        ((norm_snd_le v.2).trans (norm_snd_le v))
      exact max_le h1' (max_le h2' h3')
    have hπ_aff : ∀ q : Three, π q = π p + Lπ (q - p) := fun q => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp [π, π_1, Lπ, l1]; split_ifs <;> simp
      · dsimp [π, π_2, Lπ, l2]; split_ifs <;> simp
      · dsimp [π, π_3, Lπ, l3]; split_ifs <;> simp
    have hπ_cd : ContDiff ℝ ∞ π := by
      have : π = fun q => π p + Lπ (q - p) := funext hπ_aff
      rw [this]; exact contDiff_const.add (Lπ.contDiff.comp (contDiff_id.sub contDiff_const))
    have hπp_in : π p ∈ K_box := by
      have he_p := mul_pos (Real.exp_pos 1) hr_ϑ
      refine ⟨?_, ?_, ?_⟩
      · dsimp [π, π_1, a₁, b₁]
        by_cases h1 : p.1 < -(1/2)
        · simp only [h1, ↓reduceIte]; norm_num
        · by_cases h2 : (3/2 : ℝ) < p.1
          · simp only [h1, h2, ↓reduceIte]; norm_num
          · simp only [h1, h2, ↓reduceIte]; constructor <;> linarith only [le_of_not_gt h1, le_of_not_gt h2]
      · dsimp [π, π_2, a₂, b₂]
        by_cases h1 : p.2.1 < μ₀.1 - 2 * r_u
        · simp only [h1, ↓reduceIte]; constructor <;> linarith only [hr_u]
        · by_cases h2 : μ₀.1 + 2 * r_u < p.2.1
          · simp only [h1, h2, ↓reduceIte]; constructor <;> linarith only [hr_u]
          · simp only [h1, h2, ↓reduceIte]; constructor <;> linarith only [le_of_not_gt h1, le_of_not_gt h2, hr_u]
      · dsimp [π, π_3, a₃, b₃]
        by_cases h1 : p.2.2 < -3 * Real.exp 1 * r_ϑ
        · simp only [h1, ↓reduceIte]; constructor <;> linarith only [he_p]
        · by_cases h2 : 3 * Real.exp 1 * r_ϑ < p.2.2
          · simp only [h1, h2, ↓reduceIte]; constructor <;> linarith only [he_p]
          · simp only [h1, h2, ↓reduceIte]; constructor <;> linarith only [le_of_not_gt h1, le_of_not_gt h2, he_p]
    have hsp := (hleb_spec (π p) hπp_in).choose_spec
    let y : K_box := (hleb_spec (π p) hπp_in).choose
    refine ⟨y, π, Lπ, hsp.1, hπp_in, hsp.2, hπ_cd, hLπ_norm, hπ_aff, fun ξ₀ hξ μ hμ t => ?_⟩
    have hopen : ∀ᶠ q : Three in 𝓝 p,
        (π q ∈ K_box ∧ dist (π q) y.1 + δ_leb < rad y.1 y.2) ∧
        (p.1 < -(1/2) → q.1 ≤ -(1/2)) ∧ ((3/2 : ℝ) < p.1 → (3/2 : ℝ) ≤ q.1) ∧
        (p.2.1 < μ₀.1 - 2 * r_u → q.2.1 ≤ μ₀.1 - 2 * r_u) ∧
        (μ₀.1 + 2 * r_u < p.2.1 → μ₀.1 + 2 * r_u ≤ q.2.1) ∧
        (p.2.2 < -3 * Real.exp 1 * r_ϑ → q.2.2 ≤ -3 * Real.exp 1 * r_ϑ) ∧
        (3 * Real.exp 1 * r_ϑ < p.2.2 → 3 * Real.exp 1 * r_ϑ ≤ q.2.2) := by
      have hK_int : ∀ᶠ q : Three in 𝓝 p, π q ∈ K_box := by
        have h1 : ∀ᶠ q : Three in 𝓝 p, a₁ ≤ (π q).1 ∧ (π q).1 ≤ b₁ := by
          by_cases h : p.1 < -(1/2)
          · exact Eventually.of_forall fun _ => by change a₁ ≤ π_1 _ ∧ π_1 _ ≤ b₁; dsimp [π_1, a₁, b₁]; simp only [h, ↓reduceIte]; norm_num
          · by_cases h' : (3/2 : ℝ) < p.1
            · exact Eventually.of_forall fun _ => by change a₁ ≤ π_1 _ ∧ π_1 _ ≤ b₁; dsimp [π_1, a₁, b₁]; simp only [h, h', ↓reduceIte]; norm_num
            · exact ((continuous_fst.continuousAt.eventually
                (Ioi_mem_nhds (show a₁ < p.1 by dsimp [a₁]; linarith only [le_of_not_gt h]))).and
                (continuous_fst.continuousAt.eventually
                (Iio_mem_nhds (show p.1 < b₁ by dsimp [b₁]; linarith only [le_of_not_gt h'])))).mono fun q hq => by
                change a₁ ≤ π_1 q.1 ∧ π_1 q.1 ≤ b₁; dsimp [π_1]; simp only [h, h', ↓reduceIte]; exact ⟨hq.1.le, hq.2.le⟩
        have h2 : ∀ᶠ q : Three in 𝓝 p, a₂ ≤ (π q).2.1 ∧ (π q).2.1 ≤ b₂ := by
          by_cases h : p.2.1 < μ₀.1 - 2 * r_u
          · exact Eventually.of_forall fun _ => by change a₂ ≤ π_2 _ ∧ π_2 _ ≤ b₂; dsimp [π_2, a₂, b₂]; simp only [h, ↓reduceIte]; constructor <;> linarith only [hr_u]
          · by_cases h' : μ₀.1 + 2 * r_u < p.2.1
            · exact Eventually.of_forall fun _ => by change a₂ ≤ π_2 _ ∧ π_2 _ ≤ b₂; dsimp [π_2, a₂, b₂]; simp only [h, h', ↓reduceIte]; constructor <;> linarith only [hr_u]
            · exact (((continuous_fst.comp continuous_snd).continuousAt.eventually
                (Ioi_mem_nhds (show a₂ < p.2.1 by dsimp [a₂]; linarith only [le_of_not_gt h, hr_u]))).and
                ((continuous_fst.comp continuous_snd).continuousAt.eventually
                (Iio_mem_nhds (show p.2.1 < b₂ by dsimp [b₂]; linarith only [le_of_not_gt h', hr_u])))).mono fun q hq => by
                change a₂ ≤ π_2 q.2.1 ∧ π_2 q.2.1 ≤ b₂; dsimp [π_2]; simp only [h, h', ↓reduceIte]; exact ⟨hq.1.le, hq.2.le⟩
        have h3 : ∀ᶠ q : Three in 𝓝 p, a₃ ≤ (π q).2.2 ∧ (π q).2.2 ≤ b₃ := by
          have he_p := mul_pos (Real.exp_pos 1) hr_ϑ
          by_cases h : p.2.2 < -3 * Real.exp 1 * r_ϑ
          · exact Eventually.of_forall fun _ => by change a₃ ≤ π_3 _ ∧ π_3 _ ≤ b₃; dsimp [π_3, a₃, b₃]; simp only [h, ↓reduceIte]; constructor <;> linarith only [he_p]
          · by_cases h' : 3 * Real.exp 1 * r_ϑ < p.2.2
            · exact Eventually.of_forall fun _ => by change a₃ ≤ π_3 _ ∧ π_3 _ ≤ b₃; dsimp [π_3, a₃, b₃]; simp only [h, h', ↓reduceIte]; constructor <;> linarith only [he_p]
            · exact (((continuous_snd.comp continuous_snd).continuousAt.eventually
                (Ioi_mem_nhds (show a₃ < p.2.2 by dsimp [a₃]; linarith only [le_of_not_gt h, he_p]))).and
                ((continuous_snd.comp continuous_snd).continuousAt.eventually
                (Iio_mem_nhds (show p.2.2 < b₃ by dsimp [b₃]; linarith only [le_of_not_gt h', he_p])))).mono fun q hq => by
                change a₃ ≤ π_3 q.2.2 ∧ π_3 q.2.2 ≤ b₃; dsimp [π_3]; simp only [h, h', ↓reduceIte]; exact ⟨hq.1.le, hq.2.le⟩
        exact (h1.and (h2.and h3)).mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩
      have hd_ev : ∀ᶠ q : Three in 𝓝 p, dist (π q) y.1 + δ_leb < rad y.1 y.2 :=
        ((hπ_cd.continuous.dist continuous_const).add continuous_const).continuousAt.eventually
          (Iio_mem_nhds hsp.2)
      have mk_lt : ∀ (f : Three → ℝ) (c : ℝ), Continuous f →
          ∀ᶠ q in 𝓝 p, f p < c → f q ≤ c := fun f c hf => by
        by_cases h : f p < c
        · exact (hf.continuousAt.eventually (Iio_mem_nhds h)).mono fun _ hq _ => hq.le
        · exact Eventually.of_forall fun _ hc => (h hc).elim
      have mk_gt : ∀ (f : Three → ℝ) (c : ℝ), Continuous f →
          ∀ᶠ q in 𝓝 p, c < f p → c ≤ f q := fun f c hf => by
        by_cases h : c < f p
        · exact (hf.continuousAt.eventually (Ioi_mem_nhds h)).mono fun _ hq _ => hq.le
        · exact Eventually.of_forall fun _ hc => (h hc).elim
      exact (hK_int.and hd_ev).and
        ((mk_lt Prod.fst _ continuous_fst).and
        ((mk_gt Prod.fst _ continuous_fst).and
        ((mk_lt (fun q => q.2.1) _ (continuous_fst.comp continuous_snd)).and
        ((mk_gt (fun q => q.2.1) _ (continuous_fst.comp continuous_snd)).and
        ((mk_lt (fun q => q.2.2) _ (continuous_snd.comp continuous_snd)).and
         (mk_gt (fun q => q.2.2) _ (continuous_snd.comp continuous_snd)))))))
    refine hopen.mono fun q hq => ?_
    obtain ⟨K_L, hKL⟩ := hlip_field ξ₀ μ
    have hψ := hshift_ode ξ₀ hξ μ hμ q (π q) hq.1.1
      (by by_cases h : p.1 < -(1/2)
          · exact Or.inl ⟨hq.2.1 h, by dsimp [π, π_1]; simp only [h, ↓reduceIte]; rfl⟩
          · by_cases h' : (3/2 : ℝ) < p.1
            · exact Or.inr (Or.inl ⟨hq.2.2.1 h', by dsimp [π, π_1]; simp only [h, h', ↓reduceIte]; rfl⟩)
            · exact Or.inr (Or.inr (by dsimp [π, π_1]; simp only [h, h', ↓reduceIte])))
      (by by_cases h : p.2.1 < μ₀.1 - 2 * r_u
          · exact Or.inl ⟨hq.2.2.2.1 h, by dsimp [π, π_2]; simp only [h, ↓reduceIte]; rfl⟩
          · by_cases h' : μ₀.1 + 2 * r_u < p.2.1
            · exact Or.inr (Or.inl ⟨hq.2.2.2.2.1 h', by dsimp [π, π_2]; simp only [h, h', ↓reduceIte]; rfl⟩)
            · exact Or.inr (Or.inr (by dsimp [π, π_2]; simp only [h, h', ↓reduceIte])))
      (by by_cases h : p.2.2 < -3 * Real.exp 1 * r_ϑ
          · exact Or.inl ⟨hq.2.2.2.2.2.1 h, by dsimp [π, π_3]; simp only [h, ↓reduceIte]; rfl⟩
          · by_cases h' : 3 * Real.exp 1 * r_ϑ < p.2.2
            · exact Or.inr (Or.inl ⟨hq.2.2.2.2.2.2 h', by dsimp [π, π_3]; simp only [h, h', ↓reduceIte]; rfl⟩)
            · exact Or.inr (Or.inr (by dsimp [π, π_3]; simp only [h, h', ↓reduceIte])))
    have huniq := ode_unique_Icc hKL
      (by simp [(hφ_ode ξ₀ hξ μ hμ q).1, (hφ_box_ode ξ₀ hξ μ hμ (π q) hq.1.1).1, v1Lin])
      (hφ_ode ξ₀ hξ μ hμ q).2 hψ t.1 t.2
    have hsol := hφ_box_eq_S ξ₀ hξ μ hμ y (π q) hq.1.1 hq.1.2 t
    change φ ξ₀ μ t.1 q - v1Lin t.1 q = (S_loc y.1 y.2).solMap ((ξ₀, μ), π q) t - v1Lin t.1 (π q)
    rw [huniq, hsol]; abel
  -- `g(t, ·)` is `C^∞` globally!
  have hg_cd : ∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiff ℝ 5 (fun p : Three => φ ξ₀ μ t p - v1Lin t p) := by
    intro ξ₀ hξ μ hμ t ht
    rw [contDiff_iff_contDiffAt]
    intro p
    obtain ⟨y, π, _, _, _, hdy, hπ_cd, _, _, hev⟩ := hlocal_rep p
    have hS_at := (hS_spec y.1 y.2 ((ξ₀, μ), π p) (hdist_ball ξ₀ hξ μ hμ (π p) y hdy)).1
    let evalT : C(Icc (0 : ℝ) 1, Three) →L[ℝ] Three := ContinuousMap.evalCLM ℝ ⟨t, ht⟩
    have h1 : ContDiffAt ℝ 5 (fun q : Three => (S_loc y.1 y.2).solMap ((ξ₀, μ), π q) ⟨t, ht⟩) p :=
      evalT.contDiff.contDiffAt.comp p ((hS_at.of_le (by norm_cast)).comp p
        (contDiffAt_const.prodMk (hπ_cd.of_le (by simp)).contDiffAt))
    have h2 : ContDiffAt ℝ 5 (fun q : Three => v1Lin t (π q)) p := by
      unfold v1Lin
      exact ((contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))).comp hπ_cd).of_le (by simp) |>.contDiffAt
    exact (h1.sub h2).congr_of_eventuallyEq (hev ξ₀ hξ μ hμ ⟨t, ht⟩)
  -- Uniform `O(|ξ₀|)` bound on `iteratedFDeriv ℝ k (φ ξ₀ μ 1 - v1Lin 1)` for `k ≤ 4`
  have hderiv_bd : ∀ k ≤ 4,
      ∀ ξ₀, |ξ₀| < ξ_max → ∀ μ ∈ Metric.ball μ₀ δ_p, ∀ p : Three,
        ‖iteratedFDeriv ℝ k (fun q => φ ξ₀ μ 1 q - v1Lin 1 q) p‖ ≤ M_sup * |ξ₀| := by
    intro k hk ξ₀ hξ μ hμ p
    obtain ⟨y, π, Lπ, hy_fin, _, hdy, _, hLπ_norm, hπ_aff, hev⟩ := hlocal_rep p
    have hM_y : M_loc y ≤ M_sup := Finset.le_sup' M_loc hy_fin
    let eval1 : C(Icc (0 : ℝ) 1, Three) →L[ℝ] Three :=
      ContinuousMap.evalCLM ℝ ⟨1, zero_le_one, le_rfl⟩
    have heval1_norm : ‖eval1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
      rw [one_mul]; exact ContinuousMap.norm_coe_le_norm f ⟨1, zero_le_one, le_rfl⟩
    let S_eval : (ℝ × V1Param) × Three → Three := fun z => eval1 ((S_loc y.1 y.2).solMap z)
    let inrL : Three →L[ℝ] (ℝ × V1Param) × Three := ContinuousLinearMap.inr ℝ (ℝ × V1Param) Three
    let inl1 : (ℝ × V1Param) × Three := (((1 : ℝ), (0 : V1Param)), (0 : Three))
    let c_off : ℝ → (ℝ × V1Param) × Three := fun ξ => ((ξ, μ), π p - Lπ p)
    have hL_norm : ‖inrL.comp Lπ‖ ≤ 1 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hinr : ‖inrL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]; exact max_le (by simp [inrL]) le_rfl
      exact (mul_le_mul hinr hLπ_norm (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hinl1_norm : ‖inl1‖ ≤ 1 := by
      change max (max |(1 : ℝ)| ‖(0 : V1Param)‖) ‖(0 : Three)‖ ≤ 1; simp
    have hdist_seg : ∀ ξ : ℝ, |ξ| ≤ |ξ₀| → dist ((ξ, μ), π p) ((0, μ₀), y.1) < rad y.1 y.2 :=
      fun ξ hξ_le => hdist_ball ξ (hξ_le.trans_lt hξ) μ hμ (π p) y hdy
    -- `H(ξ) := fun q => S_eval ((ξ, μ), π q) - v1Lin 1 (π q)` vanishes near `p` at `ξ = 0`!
    have hH0 : (fun q => S_eval ((0, μ), π q) - v1Lin 1 (π q)) =ᶠ[𝓝 p] fun _ => (0 : Three) := by
      have h0_lt : |(0 : ℝ)| < ξ_max := by simpa using hξ_max_pos
      have hev0 := hev 0 h0_lt μ hμ ⟨1, zero_le_one, le_rfl⟩
      refine hev0.mono fun q hq => ?_
      obtain ⟨K_L, hKL⟩ := hlip_field 0 μ
      have huniq := ode_unique_Icc hKL (by simp [(hφ_ode 0 h0_lt μ hμ q).1, v1Lin])
        (hφ_ode 0 h0_lt μ hμ q).2
        (fun s _ => ((v1Lin_hasDerivAt s q).hasDerivWithinAt (s := Icc (0 : ℝ) 1)).congr_deriv (by
          dsimp [v1Field, v1Lin]; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
        1 ⟨zero_le_one, le_rfl⟩
      exact hq.symm.trans (sub_eq_zero.mpr huniq)
    -- Apply MVT on `ξ ∈ uIcc 0 ξ₀` to `ξ ↦ iteratedFDeriv ℝ k (fun q => S_eval ((ξ, μ), π q) - v1Lin 1 (π q)) p v`!
    have hev1 : (fun q => φ ξ₀ μ 1 q - v1Lin 1 q) =ᶠ[𝓝 p]
        fun q => S_eval ((ξ₀, μ), π q) - v1Lin 1 (π q) :=
      hev ξ₀ hξ μ hμ ⟨1, zero_le_one, le_rfl⟩
    rw [(hev1.iteratedFDeriv ℝ k).eq_of_nhds]
    refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hM_sup_pos.le (abs_nonneg _)) fun v => ?_
    let ψ : ℝ → Three := fun ξ =>
      iteratedFDeriv ℝ k (fun q => S_eval ((ξ, μ), π q) - v1Lin 1 (π q)) p v
    have hψ0 : ψ 0 = 0 := by
      dsimp only [ψ]; rw [(hH0.iteratedFDeriv ℝ k).eq_of_nhds]
      cases k with
      | zero => simp
      | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; rfl
    have hS_at_seg : ∀ ξ : ℝ, |ξ| ≤ |ξ₀| → ContDiffAt ℝ 6 S_eval ((ξ, μ), π p) := fun ξ hξ_le =>
      eval1.contDiff.contDiffAt.comp _ (hS_spec y.1 y.2 ((ξ, μ), π p) (hdist_seg ξ hξ_le)).1
    have hψ_d : ∀ ξ ∈ uIcc 0 ξ₀,
        HasDerivAt ψ (iteratedFDeriv ℝ (k + 1) S_eval ((ξ, μ), π p)
          (Fin.cons inl1 (fun i => inrL (Lπ (v i))))) ξ := fun ξ hξm => by
      have hξ_le : |ξ| ≤ |ξ₀| := by
        rcases le_or_gt 0 ξ₀ with h0 | h0
        · rw [uIcc_of_le h0] at hξm; rw [abs_of_nonneg hξm.1, abs_of_nonneg h0]; exact hξm.2
        · rw [uIcc_of_ge h0.le] at hξm; rw [abs_of_nonpos hξm.2, abs_of_neg h0]; linarith only [hξm.1]
      have hS_at := hS_at_seg ξ hξ_le
      have hψ_eq : ψ =ᶠ[𝓝 ξ] fun τ =>
          iteratedFDeriv ℝ k S_eval ((τ, μ), π p) (fun i => inrL (Lπ (v i))) -
            iteratedFDeriv ℝ k (fun q => v1Lin 1 (π q)) p v := by
        have hball_τ : ∀ᶠ τ : ℝ in 𝓝 ξ, dist ((τ, μ), π p) ((0, μ₀), y.1) < rad y.1 y.2 :=
          ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt.eventually
            (Metric.isOpen_ball.mem_nhds (hdist_seg ξ hξ_le))
        refine hball_τ.mono fun τ hτ => ?_
        dsimp only [ψ]
        have hSτ : ContDiffAt ℝ k S_eval ((τ, μ), π p) :=
          (eval1.contDiff.contDiffAt.comp _ (hS_spec y.1 y.2 ((τ, μ), π p) hτ).1).of_le
            (by exact_mod_cast (by omega : k ≤ 6))
        have hπ_cd_p : ContDiffAt ℝ k (fun q : Three => ((τ, μ), π q)) p := by
          have heq : (fun q => ((τ, μ), π q)) = fun q => c_off τ + (inrL.comp Lπ) q :=
            funext fun q => by dsimp [c_off, inrL]; rw [hπ_aff q]; ext <;> simp <;> ring
          rw [heq]; exact contDiffAt_const.add (inrL.comp Lπ).contDiff.contDiffAt
        have hlin_c : ContDiffAt ℝ k (fun q => v1Lin 1 (π q)) p := by
          have h1 : ContDiff ℝ ∞ (fun q : Three => π q) := by
            have : π = fun q => π p + Lπ (q - p) := funext hπ_aff
            rw [this]; exact contDiff_const.add (Lπ.contDiff.comp (contDiff_id.sub contDiff_const))
          have hv : ContDiff ℝ ∞ (v1Lin 1) := by
            unfold v1Lin
            exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
              ((contDiff_const (c := Real.exp (-1))).mul (contDiff_snd.comp contDiff_snd)))
          exact ((hv.comp h1).of_le (by simp)).contDiffAt
        have hsub : iteratedFDeriv ℝ k ((fun q => S_eval ((τ, μ), π q)) - fun q => v1Lin 1 (π q)) p =
            iteratedFDeriv ℝ k (fun q => S_eval ((τ, μ), π q)) p -
              iteratedFDeriv ℝ k (fun q => v1Lin 1 (π q)) p :=
          iteratedFDeriv_sub_apply (x := p)
            (ContDiffAt.comp (g := S_eval) p hSτ hπ_cd_p) hlin_c
        change (iteratedFDeriv ℝ k ((fun q => S_eval ((τ, μ), π q)) - fun q => v1Lin 1 (π q)) p) v = _
        rw [hsub]
        change (iteratedFDeriv ℝ k (fun q => S_eval ((τ, μ), π q)) p) v -
            (iteratedFDeriv ℝ k (fun q => v1Lin 1 (π q)) p) v = _
        congr 1
        have hcr : iteratedFDeriv ℝ k (fun q => S_eval ((τ, μ), π q)) p =
            (iteratedFDeriv ℝ k S_eval ((τ, μ), π p)).compContinuousLinearMap (fun _ => inrL.comp Lπ) := by
          have heq : (fun q => S_eval ((τ, μ), π q)) = fun q => S_eval (c_off τ + (inrL.comp Lπ) q) :=
            funext fun q => by
              dsimp [c_off, inrL]; rw [hπ_aff q]; congr 1
              exact Prod.ext (add_zero _).symm (by
                show π p + Lπ (q - p) = (π p - Lπ p) + Lπ q
                rw [map_sub]; abel)
          rw [heq]
          have hpt : c_off τ + (inrL.comp Lπ) p = ((τ, μ), π p) := by
            dsimp [c_off, inrL]; exact Prod.ext (add_zero _) (by
              show (π p - Lπ p) + Lπ p = π p; abel)
          have hsh := iteratedFDeriv_comp_affine_right (c_off τ) (inrL.comp Lπ) (x := p) (hpt.symm ▸ hSτ)
          rwa [hpt] at hsh
        rw [hcr]; rfl
      have hF_fd : HasDerivAt (fun τ : ℝ => iteratedFDeriv ℝ k S_eval ((τ, μ), π p))
          (fderiv ℝ (iteratedFDeriv ℝ k S_eval) ((ξ, μ), π p) inl1) ξ := by
        have hcd : DifferentiableAt ℝ (iteratedFDeriv ℝ k S_eval) ((ξ, μ), π p) :=
          (hS_at.iteratedFDeriv_right (m := (1 : ℕ)) (by exact_mod_cast (by omega : 1 + k ≤ 6))).differentiableAt
            (by simp)
        have hin : HasDerivAt (fun τ : ℝ => ((τ, μ), π p)) inl1 ξ :=
          ((hasDerivAt_id' ξ).prodMk (hasDerivAt_const ξ μ)).prodMk (hasDerivAt_const ξ (π p))
        exact hcd.hasFDerivAt.comp_hasDerivAt ξ hin
      let evCLM : ContinuousMultilinearMap ℝ (fun _ : Fin k => (ℝ × V1Param) × Three) Three →L[ℝ] Three :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => (ℝ × V1Param) × Three) Three
          (fun i => inrL (Lπ (v i)))
      have hev_d := (evCLM.hasFDerivAt.comp_hasDerivAt ξ hF_fd).sub_const
        (iteratedFDeriv ℝ k (fun q => v1Lin 1 (π q)) p v)
      exact (hev_d.congr_of_eventuallyEq hψ_eq).congr_deriv (by
        change (fderiv ℝ (iteratedFDeriv ℝ k S_eval) ((ξ, μ), π p) inl1) (fun i => inrL (Lπ (v i))) = _
        rw [iteratedFDeriv_succ_apply_left]; rfl)
    have hnorm_bd : ∀ ξ ∈ uIcc 0 ξ₀,
        ‖iteratedFDeriv ℝ (k + 1) S_eval ((ξ, μ), π p) (Fin.cons inl1 (fun i => inrL (Lπ (v i))))‖ ≤
          M_sup * ∏ i : Fin k, ‖v i‖ := fun ξ hξm => by
      have hξ_le : |ξ| ≤ |ξ₀| := by
        rcases le_or_gt 0 ξ₀ with h0 | h0
        · rw [uIcc_of_le h0] at hξm; rw [abs_of_nonneg hξm.1, abs_of_nonneg h0]; exact hξm.2
        · rw [uIcc_of_ge h0.le] at hξm; rw [abs_of_nonpos hξm.2, abs_of_neg h0]; linarith only [hξm.1]
      have hd := hdist_seg ξ hξ_le
      have hS_bd : ‖iteratedFDeriv ℝ (k + 1) S_eval ((ξ, μ), π p)‖ ≤ M_sup :=
        calc ‖iteratedFDeriv ℝ (k + 1) S_eval ((ξ, μ), π p)‖
            ≤ ‖eval1‖ * ‖iteratedFDeriv ℝ (k + 1) (S_loc y.1 y.2).solMap ((ξ, μ), π p)‖ :=
              ContinuousLinearMap.norm_iteratedFDeriv_comp_left eval1
                ((hS_spec y.1 y.2 ((ξ, μ), π p) hd).1) (by exact_mod_cast (by omega : k + 1 ≤ 6))
          _ ≤ 1 * M_loc y := mul_le_mul heval1_norm (hM_loc_bd y _ hd (k + 1) (by omega))
              (norm_nonneg _) zero_le_one
          _ = M_loc y := one_mul _
          _ ≤ M_sup := hM_y
      have hle_op : ‖iteratedFDeriv ℝ (k + 1) S_eval ((ξ, μ), π p)
            (Fin.cons inl1 (fun i => inrL (Lπ (v i))))‖ ≤
          ‖iteratedFDeriv ℝ (k + 1) S_eval ((ξ, μ), π p)‖ *
            ∏ i : Fin (k + 1), ‖Fin.cons (α := fun _ => (ℝ × V1Param) × Three)
              inl1 (fun j => inrL (Lπ (v j))) i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      have hprod_eq : ∏ i : Fin (k + 1), ‖Fin.cons (α := fun _ => (ℝ × V1Param) × Three)
            inl1 (fun j => inrL (Lπ (v j))) i‖ =
          ‖inl1‖ * ∏ i : Fin k, ‖(inrL.comp Lπ) (v i)‖ := by
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, ContinuousLinearMap.comp_apply]
      have hprod_le : ∏ i : Fin k, ‖(inrL.comp Lπ) (v i)‖ ≤ ∏ i : Fin k, ‖v i‖ := by
        have hgen : ∀ (n : ℕ) (w : Fin n → Three), ∏ i : Fin n, ‖(inrL.comp Lπ) (w i)‖ ≤ ∏ i : Fin n, ‖w i‖ := by
          intro n; induction n with
          | zero => intro _; simp
          | succ n ihn =>
            intro w
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
            exact mul_le_mul
              (((inrL.comp Lπ).le_opNorm (w 0)).trans
                (by simpa using mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)))
              (ihn fun i => w i.succ)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
        exact hgen k v
      calc _ ≤ ‖iteratedFDeriv ℝ (k + 1) S_eval ((ξ, μ), π p)‖ *
              (‖inl1‖ * ∏ i : Fin k, ‖(inrL.comp Lπ) (v i)‖) := by rwa [hprod_eq] at hle_op
        _ ≤ M_sup * (1 * ∏ i : Fin k, ‖v i‖) :=
            mul_le_mul hS_bd (mul_le_mul hinl1_norm hprod_le
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one)
              (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
              hM_sup_pos.le
        _ = M_sup * ∏ i : Fin k, ‖v i‖ := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := uIcc 0 ξ₀) (f := ψ)
      (f' := fun ξ => iteratedFDeriv ℝ (k + 1) S_eval ((ξ, μ), π p) (Fin.cons inl1 (fun i => inrL (Lπ (v i)))))
      (C := M_sup * ∏ i : Fin k, ‖v i‖)
      (fun ξ hξm => (hψ_d ξ hξm).hasDerivWithinAt) hnorm_bd
      (convex_uIcc 0 ξ₀) left_mem_uIcc right_mem_uIcc
    rw [hψ0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
    exact hmvt.trans_eq (by ring)
  refine ⟨δ_p, ξ_max, max M_sup M_pert, φ, hδ_p_pos, hξ_max_pos,
    lt_of_lt_of_le hM_sup_pos (le_max_left _ _),
    fun ξ₀ hξ μ hμ p => ⟨(hφ_ode ξ₀ hξ μ hμ p).1, (hφ_ode ξ₀ hξ μ hμ p).2,
      fun s t hs ht hst => hφ_semi ξ₀ hξ μ hμ p s t hs ht hst⟩,
    ?_, ?_, ?_⟩
  · intro ξ₀ hξ μ hμ
    have hbd_all : ∀ k ≤ 4, ∀ p,
        ‖iteratedFDeriv ℝ k (fun q => φ ξ₀ μ 1 q - v1Lin 1 q) p‖ ≤
          max M_sup M_pert * |ξ₀| := fun k hk p =>
      (hderiv_bd k hk ξ₀ hξ μ hμ p).trans
        (mul_le_mul_of_nonneg_right (le_max_left M_sup M_pert) (abs_nonneg _))
    exact ⟨contDiffBounded_of_iteratedFDeriv_le
        (mul_nonneg (hM_sup_pos.le.trans (le_max_left _ _)) (abs_nonneg _))
        ((hg_cd ξ₀ hξ μ hμ 1 ⟨zero_le_one, le_rfl⟩).of_le (by norm_cast)) hbd_all,
      hbd_all⟩
  · intro ξ₀ hξ μ hμ t ht p
    have hbd := hpert_bd ξ₀ hξ μ hμ (clampK p) (hclampK_mem p) t ht
    have heq : φ ξ₀ μ t p - v1Lin t p = φ_box ξ₀ μ t (clampK p) - v1Lin t (clampK p) := by
      dsimp only [φ]; abel
    rw [heq]
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_right M_sup M_pert) (abs_nonneg _))
  · intro ξ₀ hξ μ hμ t ht
    have h1 := hg_cd ξ₀ hξ μ hμ t ht
    have h2 : ContDiff ℝ 5 (fun p : Three => v1Lin t p) := by
      unfold v1Lin
      exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
    have heq : (fun p : Three => φ ξ₀ μ t p - v1Lin t p + v1Lin t p) = fun p => φ ξ₀ μ t p :=
      funext fun p => sub_add_cancel _ _
    exact heq ▸ h1.add h2

/-! ### 5. The `C^3` flow-invariant graph `ϑ̄(E₀, u)` via `exists_global_invariant_graph` -/

/-- Exact `C^3` flow-invariant graph `ϑ̄(E₀, u)` of `v1Field` with `‖ϑ̄‖_{C^2} ≤ C_ϑ * ξ₀`,
`ϑ̄(0, u) = 0`, `ϑ̄(E₀, μ.1) = 0` on `[0, 1]` (when `μ.1 * μ.2.1 = μ.2.2.2`), and the exact PDE
`Dϑ̄ · (ξ₀ v1E, ξ₀ v1U) = -ϑ̄ + ξ₀ v1Th`. -/
theorem exists_v1FlowGraph {r_u r_ϑ : ℝ} (hr_u : 0 < r_u) (hr_ϑ : 0 < r_ϑ)
    (μ₀ : V1Param) :
    ∃ (δ_p ξ_1 C_ϑ : ℝ) (θbar : ℝ → V1Param → Plane → ℝ),
      0 < δ_p ∧ 0 < ξ_1 ∧ 0 < C_ϑ ∧
      ∀ ξ₀, 0 < ξ₀ → ξ₀ < ξ_1 → ∀ μ ∈ Metric.ball μ₀ δ_p,
        let f := θbar ξ₀ μ
        ContDiffBounded 3 f ∧
        (∀ p, |f p| ≤ C_ϑ * ξ₀) ∧
        (∀ p, ‖fderiv ℝ f p‖ ≤ C_ϑ * ξ₀) ∧
        (∀ p, ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ C_ϑ * ξ₀) ∧
        (∀ u, f (0, u) = 0) ∧
        (∀ p, |f p| ≤ C_ϑ * ξ₀ * |p.1|) ∧
        (∀ p, |fderiv ℝ f p (0, 1)| ≤ C_ϑ * ξ₀ * |p.1|) ∧
        (0 < μ.2.1 → μ.1 * μ.2.1 = μ.2.2.2 → ∀ E₀ ∈ Icc (0 : ℝ) 1, f (E₀, μ.1) = 0) ∧
        (∀ p : Plane,
          fderiv ℝ f p (ξ₀ * v1E r_u r_ϑ μ (p.1, p.2, f p),
                        ξ₀ * v1U r_u r_ϑ μ (p.1, p.2, f p)) =
            -f p + ξ₀ * v1Th r_u r_ϑ μ (p.1, p.2, f p)) := by
  have hlam0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hlam1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let C_id : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.refl ℝ Plane
  let D_s : ℝ →L[ℝ] ℝ := (Real.exp (-1)) • ContinuousLinearMap.id ℝ ℝ
  let D_u : (Fin 0 → ℝ) ≃L[ℝ] (Fin 0 → ℝ) := ContinuousLinearEquiv.refl ℝ (Fin 0 → ℝ)
  have hC_n : ‖C_id.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => by simp [C_id]
  have hCi_n : ‖C_id.symm.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => by simp [C_id]
  have hDs_n : ‖D_s‖ ≤ Real.exp (-1) := ContinuousLinearMap.opNorm_le_bound _ hlam0
    fun v => by simp [D_s, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-1))]
  have hDu_n : ‖D_u.symm.toContinuousLinearMap‖ ≤ Real.exp (-1) :=
    ContinuousLinearMap.opNorm_le_bound _ hlam0 fun v => by
      have hv0 : v = 0 := Subsingleton.elim _ _
      rw [hv0, map_zero, norm_zero, mul_zero]
  obtain ⟨δ_gg, hδ_gg_pos, hgg⟩ := exists_global_invariant_graph C_id D_s D_u
    le_rfl hlam0 hlam1 3 (by omega) hC_n hCi_n hDs_n hDu_n (by simp [hlam1])
  obtain ⟨δ_p, ξ_max, C_g, φ, hδ_p_pos, hξ_max_pos, hCg_pos, hφ_ode, hφ_g, hφ_t, _⟩ :=
    exists_v1Flow_pert hr_u hr_ϑ μ₀
  obtain ⟨M_pert, hM_pert_pos, hM_pert⟩ := v1Pert_bound_direct hr_u hr_ϑ hδ_p_pos
  -- Choose `δ_eff ≤ min δ_gg (1/64)` and `K` so rescaled `g_s` has `C^4` norm `≤ δ_eff` AND
  -- `K ≥ M_pert` (so `|ϑ(t)| ≤ K * ξ₀` is forward-invariant for all `t ∈ [0, 1]`!).
  let δ_eff : ℝ := min δ_gg (1 / 64)
  have hδ_eff_pos : 0 < δ_eff := lt_min hδ_gg_pos (by norm_num)
  let K : ℝ := max (max (C_g / δ_eff) M_pert) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_ge1 : 1 ≤ K := le_max_right _ _
  have hK_ge_M : M_pert ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hCg_div_K : C_g / K ≤ δ_eff := by
    rw [div_le_iff₀ hK_pos]
    have : C_g / δ_eff ≤ K := (le_max_left _ _).trans (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_right this hδ_eff_pos.le
    rw [div_mul_cancel₀ _ hδ_eff_pos.ne'] at hmul
    linarith only [hmul]
  let ξ_1 : ℝ := min ξ_max (min (δ_eff / C_g) (1 / K))
  have hξ_1_pos : 0 < ξ_1 := lt_min hξ_max_pos (lt_min (div_pos hδ_eff_pos hCg_pos) (div_pos zero_lt_one hK_pos))
  -- Build `θbar` using `Classical.choose` on the good region `(0, ξ_1) × ball μ₀ δ_p`.
  have hex : ∀ (ξ₀ : ℝ) (μ : V1Param), 0 < ξ₀ → ξ₀ < ξ_1 → μ ∈ Metric.ball μ₀ δ_p →
      ∃ f : Plane → ℝ,
        ContDiffBounded 3 f ∧
        (∀ p, |f p| ≤ K * ξ₀) ∧
        (∀ p, ‖fderiv ℝ f p‖ ≤ K * ξ₀) ∧
        (∀ p, ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ K * ξ₀) ∧
        (∀ u, f (0, u) = 0) ∧
        (∀ p, |f p| ≤ K * ξ₀ * |p.1|) ∧
        (∀ p, |fderiv ℝ f p (0, 1)| ≤ K * ξ₀ * |p.1|) ∧
        (0 < μ.2.1 → μ.1 * μ.2.1 = μ.2.2.2 → ∀ E₀ ∈ Icc (0 : ℝ) 1, f (E₀, μ.1) = 0) ∧
        (∀ p : Plane,
          fderiv ℝ f p (ξ₀ * v1E r_u r_ϑ μ (p.1, p.2, f p),
                        ξ₀ * v1U r_u r_ϑ μ (p.1, p.2, f p)) =
            -f p + ξ₀ * v1Th r_u r_ϑ μ (p.1, p.2, f p)) := by
    intro ξ₀ μ hξ0 hξ1 hμ
    have hξ_lt : |ξ₀| < ξ_max := by rw [abs_of_pos hξ0]; exact hξ1.trans_le (min_le_left _ _)
    let s₀ : ℝ := K * ξ₀
    have hs₀_pos : 0 < s₀ := mul_pos hK_pos hξ0
    have hs₀_le1 : s₀ ≤ 1 := by
      have : ξ₀ ≤ 1 / K := hξ1.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc K * ξ₀ ≤ K * (1 / K) := mul_le_mul_of_nonneg_left this hK_pos.le
        _ = 1 := mul_one_div_cancel hK_pos.ne'
    have hCgξ_le : C_g * ξ₀ ≤ δ_eff := by
      have : ξ₀ ≤ δ_eff / C_g := hξ1.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc C_g * ξ₀ ≤ C_g * (δ_eff / C_g) := mul_le_mul_of_nonneg_left this hCg_pos.le
        _ = δ_eff := mul_div_cancel₀ _ hCg_pos.ne'
    let g : Three → Three := fun p => φ ξ₀ μ 1 p - v1Lin 1 p
    obtain ⟨hg_cdb, hg_bd⟩ := hφ_g ξ₀ hξ_lt μ hμ
    -- Linear maps for rescaling `Plane × (ℝ × (Fin 0 → ℝ)) → Three`
    let S_sc : Plane × (ℝ × (Fin 0 → ℝ)) →L[ℝ] Three :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane _)).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane _)).prod
       (s₀ • ((ContinuousLinearMap.fst ℝ ℝ (Fin 0 → ℝ)).comp (ContinuousLinearMap.snd ℝ Plane _))))
    have hS_sc_norm : ‖S_sc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul]
      refine max_le ((norm_fst_le w.1).trans (norm_fst_le w))
        (max_le ((norm_snd_le w.1).trans (norm_fst_le w)) ?_)
      change |s₀ * w.2.1| ≤ ‖w‖
      rw [abs_mul, abs_of_pos hs₀_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs₀_le1).trans
        ((norm_fst_le w.2).trans (norm_snd_le w))
    let p_c : Three →L[ℝ] Plane :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    let p_s : Three →L[ℝ] ℝ :=
      s₀⁻¹ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    have hpc_norm : ‖p_c‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul]; exact max_le (norm_fst_le w) ((norm_fst_le w.2).trans (norm_snd_le w))
    have hps_norm : ‖p_s‖ ≤ s₀⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs₀_pos.le)
      fun w => by
        change |s₀⁻¹ * w.2.2| ≤ s₀⁻¹ * ‖w‖
        rw [abs_mul, abs_of_pos (inv_pos.mpr hs₀_pos)]
        exact mul_le_mul_of_nonneg_left ((norm_snd_le w.2).trans (norm_snd_le w))
          (inv_nonneg.mpr hs₀_pos.le)
    let g_c : Plane × (ℝ × (Fin 0 → ℝ)) → Plane := fun w => p_c (g (S_sc w))
    let g_s : Plane × (ℝ × (Fin 0 → ℝ)) → ℝ := fun w => p_s (g (S_sc w))
    let g_u : Plane × (ℝ × (Fin 0 → ℝ)) → (Fin 0 → ℝ) := fun _ => 0
    have hgc_cdb : ContDiffBounded 4 g_c := (hg_cdb.comp_clm S_sc).clm_comp_left p_c
    have hgs_cdb : ContDiffBounded 4 g_s := (hg_cdb.comp_clm S_sc).clm_comp_left p_s
    have hgu_cdb : ContDiffBounded 4 g_u := ContDiffBounded.const 0
    -- Norm bounds on `iteratedFDeriv ℝ j g_c` and `g_s` for `j ≤ 4`
    have hgc_it : ∀ j ≤ 4, ∀ w, ‖iteratedFDeriv ℝ j g_c w‖ ≤ δ_eff := fun j hj w => by
      have h1 : ‖iteratedFDeriv ℝ j g_c w‖ ≤ ‖p_c‖ * ‖iteratedFDeriv ℝ j (fun q => g (S_sc q)) w‖ :=
        ContinuousLinearMap.norm_iteratedFDeriv_comp_left p_c
          (((hg_cdb.contDiff).comp S_sc.contDiff).contDiffAt) (by exact_mod_cast hj)
      have h2 := iteratedFDeriv_comp_affine_right (0 : Three) S_sc (x := w)
        (f := g) (by simpa using (hg_cdb.contDiff.of_le (by exact_mod_cast hj)).contDiffAt)
      have h3 : ‖iteratedFDeriv ℝ j (fun q => g (S_sc q)) w‖ ≤ ‖iteratedFDeriv ℝ j g (S_sc w)‖ := by
        have heq_f : (fun q => g (0 + S_sc q)) = fun q => g (S_sc q) := by funext q; simp
        rw [← heq_f, h2, zero_add]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        have hpr : ∏ _i : Fin j, ‖S_sc‖ ≤ 1 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_one₀ (norm_nonneg _) hS_sc_norm
        exact (mul_le_mul_of_nonneg_left hpr (norm_nonneg _)).trans_eq (mul_one _)
      calc _ ≤ 1 * (C_g * |ξ₀|) := h1.trans (mul_le_mul hpc_norm
              (h3.trans (hg_bd j hj (S_sc w))) (norm_nonneg _) zero_le_one)
        _ = C_g * ξ₀ := by rw [one_mul, abs_of_pos hξ0]
        _ ≤ δ_eff := hCgξ_le
    have hgs_it : ∀ j ≤ 4, ∀ w, ‖iteratedFDeriv ℝ j g_s w‖ ≤ δ_eff := fun j hj w => by
      have h1 : ‖iteratedFDeriv ℝ j g_s w‖ ≤ ‖p_s‖ * ‖iteratedFDeriv ℝ j (fun q => g (S_sc q)) w‖ :=
        ContinuousLinearMap.norm_iteratedFDeriv_comp_left p_s
          (((hg_cdb.contDiff).comp S_sc.contDiff).contDiffAt) (by exact_mod_cast hj)
      have h2 := iteratedFDeriv_comp_affine_right (0 : Three) S_sc (x := w)
        (f := g) (by simpa using (hg_cdb.contDiff.of_le (by exact_mod_cast hj)).contDiffAt)
      have h3 : ‖iteratedFDeriv ℝ j (fun q => g (S_sc q)) w‖ ≤ ‖iteratedFDeriv ℝ j g (S_sc w)‖ := by
        have heq_f : (fun q => g (0 + S_sc q)) = fun q => g (S_sc q) := by funext q; simp
        rw [← heq_f, h2, zero_add]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        have hpr : ∏ _i : Fin j, ‖S_sc‖ ≤ 1 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_one₀ (norm_nonneg _) hS_sc_norm
        exact (mul_le_mul_of_nonneg_left hpr (norm_nonneg _)).trans_eq (mul_one _)
      calc _ ≤ s₀⁻¹ * (C_g * |ξ₀|) := h1.trans (mul_le_mul hps_norm
              (h3.trans (hg_bd j hj (S_sc w))) (norm_nonneg _) (inv_nonneg.mpr hs₀_pos.le))
        _ = C_g / K := by rw [abs_of_pos hξ0]; dsimp only [s₀]; field_simp [hK_pos.ne', hξ0.ne']
        _ ≤ δ_eff := hCg_div_K
    -- Apply `exists_global_invariant_graph`!
    obtain ⟨u_hat, hu_cdb, hu_b0, hu_b1, hu_inv_s, _, _, hu_uniq⟩ :=
      hgg g_c g_s g_u hgc_cdb hgs_cdb hgu_cdb
        (fun w => ⟨(show ‖g_c w‖ ≤ δ_eff by simpa [norm_iteratedFDeriv_zero] using hgc_it 0 (by omega) w).trans (min_le_left _ _),
                   (show ‖g_s w‖ ≤ δ_eff by simpa [norm_iteratedFDeriv_zero] using hgs_it 0 (by omega) w).trans (min_le_left _ _),
                   by change ‖(0 : Fin 0 → ℝ)‖ ≤ δ_gg; rw [norm_zero]; exact hδ_gg_pos.le⟩)
        (fun w => ⟨(show ‖fderiv ℝ g_c w‖ ≤ δ_eff by simpa [norm_iteratedFDeriv_one] using hgc_it 1 (by omega) w).trans (min_le_left _ _),
                   (show ‖fderiv ℝ g_s w‖ ≤ δ_eff by simpa [norm_iteratedFDeriv_one] using hgs_it 1 (by omega) w).trans (min_le_left _ _),
                   by rw [show fderiv ℝ g_u w = 0 from (hasFDerivAt_const _ w).fderiv, norm_zero]; exact hδ_gg_pos.le⟩)
    let u : Plane → ℝ := fun p => (u_hat p).1
    let f : Plane → ℝ := fun p => s₀ * u p
    have hu_r_cdb : ContDiffBounded 3 u := hu_cdb.clm_comp_left (ContinuousLinearMap.fst ℝ ℝ (Fin 0 → ℝ))
    have hf_cdb : ContDiffBounded 3 f := hu_r_cdb.smul_const s₀
    have hu_abs : ∀ p, |u p| ≤ 1 := fun p => (norm_fst_le (u_hat p)).trans (hu_b0 p)
    have hdu_bd : ∀ p, ‖fderiv ℝ u p‖ ≤ 1 := fun p => by
      have hd := (hu_cdb.differentiable p).hasFDerivAt
      have heq : fderiv ℝ u p = (ContinuousLinearMap.fst ℝ ℝ (Fin 0 → ℝ)).comp (fderiv ℝ u_hat p) :=
        ((ContinuousLinearMap.fst ℝ ℝ (Fin 0 → ℝ)).hasFDerivAt.comp p hd).fderiv
      rw [heq]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]; exact (norm_fst_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
          (by simpa using mul_le_mul_of_nonneg_right (hu_b1 p) (norm_nonneg v)))
    -- Exact invariance of `f`: `(φ ξ₀ μ 1 (p.1, p.2, f p)).2.2 = f ((φ ξ₀ μ 1 (p.1, p.2, f p)).1, (φ ξ₀ μ 1 (p.1, p.2, f p)).2.1)`
    have hf_step : ∀ p : Plane,
        let q := φ ξ₀ μ 1 (p.1, p.2, f p)
        q.2.2 = f (q.1, q.2.1) := fun p => by
      have hs := hu_inv_s p
      have h1 : C_id p + g_c (p, u_hat p) = ((φ ξ₀ μ 1 (p.1, p.2, f p)).1, (φ ξ₀ μ 1 (p.1, p.2, f p)).2.1) := by
        dsimp [C_id, g_c, p_c, g, S_sc, v1Lin, f, u]; ext <;> simp
      rw [h1] at hs
      have h2 := congrArg (s₀ * ·) hs
      dsimp only [D_s, g_s, p_s, g, S_sc, v1Lin, f, u] at h2
      simp only [smul_eq_mul, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] at h2
      change s₀ * (u_hat ((φ ξ₀ μ 1 (p.1, p.2, s₀ * (u_hat p).1)).1,
              (φ ξ₀ μ 1 (p.1, p.2, s₀ * (u_hat p).1)).2.1)).1 =
          s₀ * (Real.exp (-1) * (u_hat p).1 +
            s₀⁻¹ * ((φ ξ₀ μ 1 (p.1, p.2, s₀ * (u_hat p).1)).2.2 -
              Real.exp (-1) * (s₀ * (u_hat p).1))) at h2
      have hmul : s₀ * (Real.exp (-1) * (u_hat p).1 +
          s₀⁻¹ * ((φ ξ₀ μ 1 (p.1, p.2, s₀ * (u_hat p).1)).2.2 -
            Real.exp (-1) * (s₀ * (u_hat p).1))) =
          (φ ξ₀ μ 1 (p.1, p.2, s₀ * (u_hat p).1)).2.2 := by
        field_simp [hs₀_pos.ne']; ring
      exact (h2.trans hmul).symm
    -- Uniqueness helper for backward orbits of `φ ξ₀ μ 1` with `|q.2.2| ≤ s₀`!
    have hf_uniq : ∀ (z : ℕ → Three),
        (∀ n, |(z n).2.2| ≤ s₀) →
        (∀ n, z n = φ ξ₀ μ 1 (z (n + 1))) →
        (z 0).2.2 = f ((z 0).1, (z 0).2.1) := fun z hzb hzstep => by
      let zh : ℕ → Plane × (ℝ × (Fin 0 → ℝ)) := fun n => (((z n).1, (z n).2.1), (s₀⁻¹ * (z n).2.2, 0))
      have hres := hu_uniq inferInstance zh
        (fun n => by
          change max |s₀⁻¹ * (z n).2.2| ‖(0 : Fin 0 → ℝ)‖ ≤ 1
          rw [norm_zero, max_eq_left (abs_nonneg _), abs_mul, abs_of_pos (inv_pos.mpr hs₀_pos)]
          exact (inv_mul_le_iff₀ hs₀_pos).mpr (by linarith only [hzb n]))
        (fun n => by
          have hs := hzstep n
          have hsc : S_sc (zh (n + 1)) = z (n + 1) := by
            dsimp [S_sc, zh]
            refine Prod.ext rfl (Prod.ext rfl ?_)
            change s₀ * (s₀⁻¹ * (z (n + 1)).2.2) = (z (n + 1)).2.2
            field_simp [hs₀_pos.ne']
          refine ⟨?_, ?_, Subsingleton.elim _ _⟩
          · dsimp [C_id, g_c, p_c, g, v1Lin, zh]; rw [hsc, hs]
            exact Prod.ext (by simp [add_sub_cancel]) (by simp [add_sub_cancel])
          · dsimp [D_s, g_s, p_s, g, v1Lin, zh]; rw [hsc, hs]
            have h1 : (D_s (s₀⁻¹ * (z (n + 1)).2.2)) = Real.exp (-1) * (s₀⁻¹ * (z (n + 1)).2.2) := rfl
            have h2 : p_s (φ ξ₀ μ 1 (z (n + 1)) - ((z (n + 1)).1, (z (n + 1)).2.1,
                Real.exp (-1) * (z (n + 1)).2.2)) =
                s₀⁻¹ * ((φ ξ₀ μ 1 (z (n + 1))).2.2 - Real.exp (-1) * (z (n + 1)).2.2) := rfl
            have h3 : (φ ξ₀ μ 1 (z (n + 1))).2.2 = (z n).2.2 := congrArg (fun q : Three => q.2.2) hs.symm
            rw [h3] at h2 ⊢
            change s₀⁻¹ * (z n).2.2 = Real.exp (-1) * (s₀⁻¹ * (z (n + 1)).2.2) +
              p_s (φ ξ₀ μ 1 (z (n + 1)) - ((z (n + 1)).1, (z (n + 1)).2.1,
                Real.exp (-1) * (z (n + 1)).2.2))
            rw [h2]; field_simp [hs₀_pos.ne']; ring)
      have h0 := congrArg (fun p : ℝ × (Fin 0 → ℝ) => s₀ * p.1) hres
      change s₀ * (s₀⁻¹ * (z 0).2.2) = s₀ * (u_hat ((z 0).1, (z 0).2.1)).1 at h0
      rwa [show s₀ * (s₀⁻¹ * (z 0).2.2) = (z 0).2.2 by field_simp [hs₀_pos.ne']] at h0
    -- Uniform `C^2` bound `‖fderiv ℝ (fderiv ℝ u) p‖ ≤ 1` via 1-step `sSup` contraction!
    have hdu2_bd : ∀ p : Plane, ‖fderiv ℝ (fderiv ℝ u) p‖ ≤ 1 := by
      have hdu_cdb : ContDiffBounded 2 (fderiv ℝ u) := hu_r_cdb.fderiv_cdb
      have hdu2_cdb : ContDiffBounded 1 (fderiv ℝ (fderiv ℝ u)) := hdu_cdb.fderiv_cdb
      obtain ⟨M₂, hM₂_nn, hM₂⟩ := hdu2_cdb.bounded
      let S₂ : ℝ := sSup (range fun x : Plane => ‖fderiv ℝ (fderiv ℝ u) x‖)
      have hbdd : BddAbove (range fun x : Plane => ‖fderiv ℝ (fderiv ℝ u) x‖) :=
        ⟨M₂, by rintro _ ⟨x, rfl⟩; exact hM₂ x⟩
      have hS₂_nn : 0 ≤ S₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ u) 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
      have hS₂_ge : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ S₂ := fun x => le_csSup hbdd ⟨x, rfl⟩
      -- Map `Φ(x) := x + g_c(x, (u x, 0))` is a global bijection of `Plane`
      let ψ : Plane → Plane × (ℝ × (Fin 0 → ℝ)) := fun x => (x, (u x, 0))
      let Φ : Plane → Plane := fun x => x + g_c (ψ x)
      have hψ_d : ∀ x, HasFDerivAt ψ ((ContinuousLinearMap.id ℝ Plane).prod
          ((fderiv ℝ u x).prod (0 : Plane →L[ℝ] (Fin 0 → ℝ)))) x := fun x =>
        (hasFDerivAt_id x).prodMk ((hu_r_cdb.differentiable x).hasFDerivAt.prodMk (hasFDerivAt_const _ x))
      have hψ_dn : ∀ x, ‖fderiv ℝ ψ x‖ ≤ 1 := fun x => by
        rw [(hψ_d x).fderiv]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          rw [one_mul]; refine max_le le_rfl (max_le ?_ ?_)
          · exact ((fderiv ℝ u x).le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right (hdu_bd x) (norm_nonneg v))
          · change ‖(0 : Fin 0 → ℝ)‖ ≤ ‖v‖; rw [norm_zero]; exact norm_nonneg v
      have hdg_ψ : ∀ x, ‖fderiv ℝ (fun y => g_c (ψ y)) x‖ ≤ δ_eff := fun x => by
        have hc := ((hgc_cdb.differentiable (ψ x)).hasFDerivAt.comp x (hψ_d x)).fderiv
        rw [show (fun y => g_c (ψ y)) = g_c ∘ ψ from rfl, hc]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h1 : ‖fderiv ℝ g_c (ψ x)‖ ≤ δ_eff := by simpa [norm_iteratedFDeriv_one] using hgc_it 1 (by omega) (ψ x)
        exact (mul_le_mul h1 (by rw [← (hψ_d x).fderiv]; exact hψ_dn x) (norm_nonneg _) hδ_eff_pos.le).trans_eq (mul_one _)
      have hΦ_surj : Function.Surjective Φ := fun y => by
        have hlip : LipschitzWith ⟨δ_eff, hδ_eff_pos.le⟩ (fun x : Plane => y - g_c (ψ x)) :=
          lipschitzWith_of_nnNorm_fderiv_le
            (fun x => (differentiableAt_const y).sub ((hgc_cdb.differentiable _).comp x (hψ_d x).differentiableAt))
            (fun x => by
              change ‖fderiv ℝ (fun z => y - g_c (ψ z)) x‖ ≤ δ_eff
              rw [fderiv_const_sub, norm_neg]
              exact hdg_ψ x)
        have hK : (⟨δ_eff, hδ_eff_pos.le⟩ : NNReal) < 1 := by
          change δ_eff < 1; exact (min_le_right _ _).trans_lt (by norm_num)
        let hc : ContractingWith ⟨δ_eff, hδ_eff_pos.le⟩ (fun x : Plane => y - g_c (ψ x)) := ⟨hK, hlip⟩
        have hf := hc.fixedPoint_isFixedPt
        change y - g_c (ψ (hc.fixedPoint (fun x : Plane => y - g_c (ψ x)))) =
          hc.fixedPoint (fun x : Plane => y - g_c (ψ x)) at hf
        refine ⟨hc.fixedPoint (fun x : Plane => y - g_c (ψ x)), Prod.ext ?_ ?_⟩
        · have := congrArg Prod.fst hf
          change y.1 - (g_c (ψ _)).1 = _ at this
          change _ + (g_c (ψ _)).1 = y.1
          linarith only [this]
        · have := congrArg Prod.snd hf
          change y.2 - (g_c (ψ _)).2 = _ at this
          change _ + (g_c (ψ _)).2 = y.2
          linarith only [this]
      -- One-step bound `‖fderiv ℝ (fderiv ℝ u) (Φ x)‖ ≤ (1/2) * S₂ + 1/2` for ALL `x`!
      have hstep_S₂ : ∀ x : Plane, ‖fderiv ℝ (fderiv ℝ u) (Φ x)‖ ≤ (1 / 2) * S₂ + 1 / 2 := fun x => by
        let A : Plane →L[ℝ] Plane := fderiv ℝ Φ x
        have hA_d : HasFDerivAt Φ A x := ((hasFDerivAt_id x).add
          ((hgc_cdb.differentiable (ψ x)).hasFDerivAt.comp x (hψ_d x))).congr_fderiv (by
            exact ((hasFDerivAt_id x).add
              ((hgc_cdb.differentiable (ψ x)).hasFDerivAt.comp x (hψ_d x))).fderiv.symm)
        have hA_sub : ‖A - ContinuousLinearMap.id ℝ Plane‖ ≤ δ_eff := by
          have : A = ContinuousLinearMap.id ℝ Plane + fderiv ℝ (fun y => g_c (ψ y)) x := by
            have h1 := ((hasFDerivAt_id x).add
              ((hgc_cdb.differentiable (ψ x)).hasFDerivAt.comp x (hψ_d x))).fderiv
            have h2 := ((hgc_cdb.differentiable (ψ x)).hasFDerivAt.comp x (hψ_d x)).fderiv
            exact h1.trans (congrArg (ContinuousLinearMap.id ℝ Plane + ·) h2.symm)
          rw [this, add_sub_cancel_left]; exact hdg_ψ x
        have hδ_le164 : δ_eff ≤ 1 / 64 := min_le_right _ _
        obtain ⟨A_inv, hA_eq, hAi_norm0⟩ := isUnit_clm_of_norm_sub_le C_id zero_le_one hδ_eff_pos.le
          hCi_n (by linarith only [hδ_le164]) hA_sub
        have hAi_norm : ‖A_inv.symm.toContinuousLinearMap‖ ≤ 1 / (1 - δ_eff) := by
          simpa using hAi_norm0
        -- Differentiate `u(Φ(y)) = e⁻¹ u(y) + g_s(ψ(y))` twice at `x`!
        let lhs : Plane → ℝ := fun y => u (Φ y)
        let rhs : Plane → ℝ := fun y => Real.exp (-1) * u y + g_s (ψ y)
        have h_eq : lhs = rhs := funext fun y => by
          have hs := hu_inv_s y
          have hu_sub : (u_hat y).2 = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
          have heq_p : (y, (u y, (0 : Fin 0 → ℝ))) = (y, u_hat y) :=
            Prod.ext rfl (Prod.ext rfl hu_sub.symm)
          change (u_hat (C_id y + g_c (y, (u y, 0)))).1 = D_s (u_hat y).1 + g_s (y, (u y, 0))
          rw [heq_p]; exact hs
        -- Shared `emb` and `fderiv ℝ ψ` derivative, factored once so compilation is instant!
        let emb : (Plane →L[ℝ] ℝ) →L[ℝ] (Plane →L[ℝ] Plane × (ℝ × (Fin 0 → ℝ))) :=
          LinearMap.mkContinuous
            { toFun := fun T => (0 : Plane →L[ℝ] Plane).prod (T.prod 0)
              map_add' := fun T₁ T₂ => by
                apply ContinuousLinearMap.ext; intro v
                exact Prod.ext (by simp) (Prod.ext (by simp) (Subsingleton.elim _ _))
              map_smul' := fun r T => by
                apply ContinuousLinearMap.ext; intro v
                exact Prod.ext (by simp) (Prod.ext (by simp) (Subsingleton.elim _ _)) }
            1 (fun T => ContinuousLinearMap.opNorm_le_bound _ (by rw [one_mul]; exact norm_nonneg T) fun v => by
              rw [one_mul]
              exact max_le
                (by simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.prod_apply, zero_apply, norm_zero]
                    exact mul_nonneg (norm_nonneg T) (norm_nonneg v))
                (max_le
                  (by simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.prod_apply]
                      exact T.le_opNorm v)
                  (by simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.prod_apply, zero_apply, norm_zero]
                      exact mul_nonneg (norm_nonneg T) (norm_nonneg v))))
        have hemb_n : ‖emb‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
        have hψ_fd_eq : fderiv ℝ ψ = fun y =>
            ((ContinuousLinearMap.id ℝ Plane).prod (0 : Plane →L[ℝ] ℝ × (Fin 0 → ℝ))) + emb (fderiv ℝ u y) :=
          funext fun y => by
            rw [(hψ_d y).fderiv]
            apply ContinuousLinearMap.ext; intro v
            exact Prod.ext (by simp [emb]) (Prod.ext (by simp [emb]) (Subsingleton.elim _ _))
        have hψ_fd_hfd : HasFDerivAt (fderiv ℝ ψ) (emb.comp (fderiv ℝ (fderiv ℝ u) x)) x := by
          rw [hψ_fd_eq]
          exact (emb.hasFDerivAt.comp x (hdu_cdb.differentiable x).hasFDerivAt).const_add _
        have hψ2_bd : ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ S₂ := by
          rw [hψ_fd_hfd.fderiv]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul hemb_n (hS₂_ge x) (norm_nonneg (fderiv ℝ (fderiv ℝ u) x)) zero_le_one).trans_eq (one_mul _))
        have hb : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) x) x :=
          hψ_fd_hfd.congr_fderiv hψ_fd_hfd.fderiv.symm
        have hfd1_l : ∀ y, fderiv ℝ lhs y = (fderiv ℝ u (Φ y)).comp (fderiv ℝ Φ y) := fun y => by
          have hdΦ := (hasFDerivAt_id y).add ((hgc_cdb.differentiable (ψ y)).hasFDerivAt.comp y (hψ_d y))
          have hcomp := (hu_r_cdb.differentiable (Φ y)).hasFDerivAt.comp y hdΦ
          have hΦeq : fderiv ℝ Φ y = _ := hdΦ.fderiv
          rw [hΦeq]; exact hcomp.fderiv
        have hfd1_r : ∀ y, fderiv ℝ rhs y = Real.exp (-1) • fderiv ℝ u y +
            (fderiv ℝ g_s (ψ y)).comp (fderiv ℝ ψ y) := fun y => by
          have hd1 := (hu_r_cdb.differentiable y).hasFDerivAt.const_mul (Real.exp (-1))
          have hd2 := (hgs_cdb.differentiable (ψ y)).hasFDerivAt.comp y (hψ_d y)
          rw [(hψ_d y).fderiv]; exact (hd1.add hd2).fderiv
        -- Bound `‖fderiv ℝ (fderiv ℝ rhs) x‖ ≤ e⁻¹ * S₂ + δ_eff * (1 + S₂)`
        have hbd_r : ‖fderiv ℝ (fderiv ℝ rhs) x‖ ≤ Real.exp (-1) * S₂ + δ_eff * (1 + S₂) := by
          have h1 : HasFDerivAt (fun y => Real.exp (-1) • fderiv ℝ u y)
              (Real.exp (-1) • fderiv ℝ (fderiv ℝ u) x) x :=
            (hdu_cdb.differentiable x).hasFDerivAt.const_smul (Real.exp (-1))
          have hd_gs := ((hgs_cdb.fderiv_cdb.differentiable (ψ x)).hasFDerivAt.comp x (hψ_d x)).clm_comp hb
          have hfd2_r := (h1.add hd_gs).fderiv
          rw [show fderiv ℝ rhs = fun y => Real.exp (-1) • fderiv ℝ u y +
              (fderiv ℝ g_s (ψ y)).comp (fderiv ℝ ψ y) from funext hfd1_r]
          change ‖fderiv ℝ ((fun y => Real.exp (-1) • fderiv ℝ u y) +
              (fun y => (fderiv ℝ g_s ∘ ψ) y ∘SL fderiv ℝ ψ y)) x‖ ≤ _
          rw [hfd2_r]
          have hgs1 : ‖fderiv ℝ g_s (ψ x)‖ ≤ δ_eff := by simpa [norm_iteratedFDeriv_one] using hgs_it 1 (by omega) (ψ x)
          have hgs2 : ‖fderiv ℝ (fderiv ℝ g_s) (ψ x)‖ ≤ δ_eff := by
            rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ g_s), norm_iteratedFDeriv_fderiv]
            exact hgs_it 2 (by omega) (ψ x)
          have hterm1 : ‖Real.exp (-1) • fderiv ℝ (fderiv ℝ u) x‖ ≤ Real.exp (-1) * S₂ :=
            ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.exp_pos (-1)).le hS₂_nn) fun v =>
              ContinuousLinearMap.opNorm_le_bound _
                (mul_nonneg (mul_nonneg (Real.exp_pos (-1)).le hS₂_nn) (norm_nonneg v)) fun w => by
                change |Real.exp (-1) * ((fderiv ℝ (fderiv ℝ u) x v) w)| ≤ _
                rw [abs_mul, abs_of_pos (Real.exp_pos (-1))]
                exact (mul_le_mul_of_nonneg_left
                  ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
                    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hS₂_ge x) (norm_nonneg v)))
                    (norm_nonneg w))) (Real.exp_pos (-1)).le).trans_eq (by ring)
          have hterm2 : ‖(ContinuousLinearMap.compL ℝ Plane (Plane × (ℝ × (Fin 0 → ℝ))) ℝ)
                ((fderiv ℝ g_s ∘ ψ) x) ∘SL fderiv ℝ (fderiv ℝ ψ) x +
              (ContinuousLinearMap.compL ℝ Plane (Plane × (ℝ × (Fin 0 → ℝ))) ℝ).flip (fderiv ℝ ψ x) ∘SL
                fderiv ℝ (fderiv ℝ g_s) (ψ x) ∘SL
                ((ContinuousLinearMap.id ℝ Plane).prod ((fderiv ℝ u x).prod 0))‖ ≤
              δ_eff * (1 + S₂) := by
            refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hδ_eff_pos.le (by linarith only [hS₂_nn])) fun v => ?_
            refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hδ_eff_pos.le (by linarith only [hS₂_nn])) (norm_nonneg v)) fun w => ?_
            rw [← (hψ_d x).fderiv]
            change ‖(fderiv ℝ g_s (ψ x)) ((fderiv ℝ (fderiv ℝ ψ) x v) w) +
                (fderiv ℝ (fderiv ℝ g_s) (ψ x) (fderiv ℝ ψ x v)) (fderiv ℝ ψ x w)‖ ≤ _
            have t1 : ‖(fderiv ℝ (fderiv ℝ g_s) (ψ x) (fderiv ℝ ψ x v)) (fderiv ℝ ψ x w)‖ ≤ δ_eff * ‖v‖ * ‖w‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
                ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hgs2
                  ((ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right (hψ_dn x) (norm_nonneg v)).trans_eq (one_mul _)))
                  (norm_nonneg _) hδ_eff_pos.le))
                ((ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right (hψ_dn x) (norm_nonneg w)).trans_eq (one_mul _)))
                (norm_nonneg _) (mul_nonneg hδ_eff_pos.le (norm_nonneg v)))
            have t2 : ‖(fderiv ℝ g_s (ψ x)) ((fderiv ℝ (fderiv ℝ ψ) x v) w)‖ ≤ δ_eff * S₂ * ‖v‖ * ‖w‖ :=
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hgs1
                ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
                  ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hψ2_bd (norm_nonneg v)))
                  (norm_nonneg w)))
                (norm_nonneg _) hδ_eff_pos.le)).trans_eq (by ring)
            exact (norm_add_le _ _).trans ((add_le_add t2 t1).trans_eq (by ring))
          exact (norm_add_le (Real.exp (-1) • fderiv ℝ (fderiv ℝ u) x) _).trans (add_le_add hterm1 hterm2)
        -- Lower-bound LHS via `fderiv ℝ (fderiv ℝ u) (Φ x) (A v) (A w)`!
        have hgc1 : ‖fderiv ℝ g_c (ψ x)‖ ≤ δ_eff := by simpa [norm_iteratedFDeriv_one] using hgc_it 1 (by omega) (ψ x)
        have hgc2 : ‖fderiv ℝ (fderiv ℝ g_c) (ψ x)‖ ≤ δ_eff := by
          rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ g_c), norm_iteratedFDeriv_fderiv]
          exact hgc_it 2 (by omega) (ψ x)
        have hΦ_fd_eq : fderiv ℝ Φ = fun y => ContinuousLinearMap.id ℝ Plane +
            (fderiv ℝ g_c (ψ y)).comp (fderiv ℝ ψ y) := funext fun y => by
          have hd := (hasFDerivAt_id y).add ((hgc_cdb.differentiable (ψ y)).hasFDerivAt.comp y (hψ_d y))
          exact hd.fderiv.trans (by rw [(hψ_d y).fderiv])
        have hΦ_hc := ((hgc_cdb.fderiv_cdb.differentiable (ψ x)).hasFDerivAt.comp x (hψ_d x)).clm_comp hb
        have hΦ_hfd := hΦ_fd_eq ▸ hΦ_hc.const_add (ContinuousLinearMap.id ℝ Plane)
        have hΦ2_bd : ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ δ_eff * (1 + S₂) := by
          rw [hΦ_hfd.fderiv]
          refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hδ_eff_pos.le (by linarith only [hS₂_nn])) fun v => ?_
          refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hδ_eff_pos.le (by linarith only [hS₂_nn])) (norm_nonneg v)) fun w => ?_
          rw [← (hψ_d x).fderiv]
          change ‖(fderiv ℝ g_c (ψ x)) ((fderiv ℝ (fderiv ℝ ψ) x v) w) +
              (fderiv ℝ (fderiv ℝ g_c) (ψ x) (fderiv ℝ ψ x v)) (fderiv ℝ ψ x w)‖ ≤ _
          have t1 : ‖(fderiv ℝ (fderiv ℝ g_c) (ψ x) (fderiv ℝ ψ x v)) (fderiv ℝ ψ x w)‖ ≤ δ_eff * ‖v‖ * ‖w‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hgc2
                ((ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right (hψ_dn x) (norm_nonneg v)).trans_eq (one_mul _)))
                (norm_nonneg _) hδ_eff_pos.le))
              ((ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right (hψ_dn x) (norm_nonneg w)).trans_eq (one_mul _)))
              (norm_nonneg _) (mul_nonneg hδ_eff_pos.le (norm_nonneg v)))
          have t2 : ‖(fderiv ℝ g_c (ψ x)) ((fderiv ℝ (fderiv ℝ ψ) x v) w)‖ ≤ δ_eff * S₂ * ‖v‖ * ‖w‖ :=
            ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hgc1
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
                ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hψ2_bd (norm_nonneg v)))
                (norm_nonneg w)))
              (norm_nonneg _) hδ_eff_pos.le)).trans_eq (by ring)
          exact (norm_add_le _ _).trans ((add_le_add t2 t1).trans_eq (by ring))
        -- Chain rule on `fderiv ℝ lhs = fun y => (fderiv ℝ u (Φ y)).comp (fderiv ℝ Φ y)`
        have hfd2_l_diff : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) x) x :=
          hΦ_hfd.congr_fderiv hΦ_hfd.fderiv.symm
        have ha_u := (hdu_cdb.differentiable (Φ x)).hasFDerivAt.comp x hA_d
        have hfd2_l := (ha_u.clm_comp hfd2_l_diff).fderiv
        have hterm_eq : ∀ v w : Plane,
            (fderiv ℝ (fderiv ℝ u) (Φ x) (A v)) (A w) + (fderiv ℝ u (Φ x)) ((fderiv ℝ (fderiv ℝ Φ) x v) w) =
            (fderiv ℝ (fderiv ℝ rhs) x v) w := fun v w => by
          have h1 := congrArg (fun T => (T v) w) (congrFun (congrArg (fderiv ℝ) (h_eq ▸ funext hfd1_l)) x)
          change ((fderiv ℝ (fderiv ℝ rhs) x) v) w =
            ((fderiv ℝ (fun y => (fderiv ℝ u ∘ Φ) y ∘SL fderiv ℝ Φ y) x) v) w at h1
          rw [hfd2_l] at h1
          exact (add_comm _ _).trans h1.symm
        have hbd_main : ∀ v' w' : Plane,
            ‖(fderiv ℝ (fderiv ℝ u) (Φ x) v') w'‖ ≤
              (Real.exp (-1) * S₂ + 2 * δ_eff * (1 + S₂)) / (1 - δ_eff) ^ 2 * ‖v'‖ * ‖w'‖ := fun v' w' => by
          set v := A_inv.symm v'
          set w := A_inv.symm w'
          have hAv : A v = v' := by rw [← hA_eq]; exact A_inv.apply_symm_apply v'
          have hAw : A w = w' := by rw [← hA_eq]; exact A_inv.apply_symm_apply w'
          have hv : ‖v‖ ≤ ‖v'‖ / (1 - δ_eff) := by
            simpa [div_eq_mul_inv, mul_comm] using (A_inv.symm.toContinuousLinearMap.le_opNorm v').trans
              (mul_le_mul_of_nonneg_right hAi_norm (norm_nonneg v'))
          have hw : ‖w‖ ≤ ‖w'‖ / (1 - δ_eff) := by
            simpa [div_eq_mul_inv, mul_comm] using (A_inv.symm.toContinuousLinearMap.le_opNorm w').trans
              (mul_le_mul_of_nonneg_right hAi_norm (norm_nonneg w'))
          have hsplit := hterm_eq v w; rw [hAv, hAw] at hsplit
          have hrem : ‖(fderiv ℝ u (Φ x)) ((fderiv ℝ (fderiv ℝ Φ) x v) w)‖ ≤ δ_eff * (1 + S₂) * ‖v‖ * ‖w‖ :=
            ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hdu_bd (Φ x))
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
                ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hΦ2_bd (norm_nonneg v)))
                (norm_nonneg w)))
              (norm_nonneg _) zero_le_one)).trans_eq (by ring)
          have hrhs_n : ‖(fderiv ℝ (fderiv ℝ rhs) x v) w‖ ≤ (Real.exp (-1) * S₂ + δ_eff * (1 + S₂)) * ‖v‖ * ‖w‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hbd_r (norm_nonneg v)))
              (norm_nonneg w))
          have hsum : ‖(fderiv ℝ (fderiv ℝ u) (Φ x) v') w'‖ ≤
              (Real.exp (-1) * S₂ + 2 * δ_eff * (1 + S₂)) * (‖v‖ * ‖w‖) := by
            have heq' : (fderiv ℝ (fderiv ℝ u) (Φ x) v') w' =
                (fderiv ℝ (fderiv ℝ rhs) x v) w - (fderiv ℝ u (Φ x)) ((fderiv ℝ (fderiv ℝ Φ) x v) w) := by
              rw [← hsplit]; abel
            rw [heq']; exact (norm_sub_le _ _).trans ((add_le_add hrhs_n hrem).trans_eq (by ring))
          have hvw : ‖v‖ * ‖w‖ ≤ ‖v'‖ * ‖w'‖ / (1 - δ_eff) ^ 2 := by
            calc ‖v‖ * ‖w‖ ≤ (‖v'‖ / (1 - δ_eff)) * (‖w'‖ / (1 - δ_eff)) :=
                  mul_le_mul hv hw (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith only [hδ_le164]))
              _ = ‖v'‖ * ‖w'‖ / (1 - δ_eff) ^ 2 := by rw [div_mul_div_comm, sq]
          exact (hsum.trans (mul_le_mul_of_nonneg_left hvw
            (add_nonneg (mul_nonneg (Real.exp_pos (-1)).le hS₂_nn)
              (mul_nonneg (by linarith only [hδ_eff_pos]) (by linarith only [hS₂_nn]))))).trans_eq (by ring)
        have hnorm_Φ : ‖fderiv ℝ (fderiv ℝ u) (Φ x)‖ ≤
            (Real.exp (-1) * S₂ + 2 * δ_eff * (1 + S₂)) / (1 - δ_eff) ^ 2 :=
          ContinuousLinearMap.opNorm_le_bound _
            (div_nonneg (add_nonneg (mul_nonneg (Real.exp_pos (-1)).le hS₂_nn)
              (mul_nonneg (by linarith only [hδ_eff_pos]) (by linarith only [hS₂_nn]))) (sq_nonneg _))
            fun v' => ContinuousLinearMap.opNorm_le_bound _
              (mul_nonneg (div_nonneg (add_nonneg (mul_nonneg (Real.exp_pos (-1)).le hS₂_nn)
                (mul_nonneg (by linarith only [hδ_eff_pos]) (by linarith only [hS₂_nn]))) (sq_nonneg _))
                (norm_nonneg v'))
              fun w' => hbd_main v' w'
        have hexp_lt : Real.exp (-1) ≤ 2 / 5 := by
          have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
          have hval : (∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 5 / 2 := by
            norm_num [Finset.sum_range_succ, Nat.factorial]
          rw [hval] at hsum
          rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith only [hsum])
        have hcoeff : (Real.exp (-1) + 2 * δ_eff) / (1 - δ_eff) ^ 2 ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith only [hδ_le164])) (by norm_num)]
          nlinarith only [hexp_lt, hδ_le164, hδ_eff_pos]
        have hconst : (2 * δ_eff) / (1 - δ_eff) ^ 2 ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith only [hδ_le164])) (by norm_num)]
          nlinarith only [hδ_le164, hδ_eff_pos]
        exact hnorm_Φ.trans (by
          rw [show (Real.exp (-1) * S₂ + 2 * δ_eff * (1 + S₂)) / (1 - δ_eff) ^ 2 =
            ((Real.exp (-1) + 2 * δ_eff) / (1 - δ_eff) ^ 2) * S₂ + (2 * δ_eff) / (1 - δ_eff) ^ 2 by ring]
          exact add_le_add (mul_le_mul_of_nonneg_right hcoeff hS₂_nn) hconst)
      have hS₂_le : S₂ ≤ (1 / 2) * S₂ + 1 / 2 :=
        csSup_le (range_nonempty _) (by rintro _ ⟨y, rfl⟩; obtain ⟨x, rfl⟩ := hΦ_surj y; exact hstep_S₂ x)
      intro p; linarith only [hS₂_ge p, hS₂_le]
    -- `f (0, u) = 0` for all `u` (constant fixed point `(0, u, 0)`!)
    have hf_E0 : ∀ u : ℝ, f (0, u) = 0 := fun u => by
      have hfp : ∀ t ∈ Icc (0 : ℝ) 1, φ ξ₀ μ t (0, u, 0) = (0, u, 0) := by
        have hKL_ex : ∃ K_L : ℝ, ∀ x y : Three, ‖v1Field r_u r_ϑ ξ₀ μ x - v1Field r_u r_ϑ ξ₀ μ y‖ ≤ K_L * ‖x - y‖ := by
          obtain ⟨Lp, _, hLp⟩ := (v1Pert_contDiffBounded hr_u hr_ϑ μ 1).fderiv_cdb.bounded
          refine ⟨1 + |ξ₀| * Lp, fun x y => ?_⟩
          have hd := Convex.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ => (v1Pert_contDiffBounded hr_u hr_ϑ μ 1).differentiable z)
            (fun z _ => hLp z) convex_univ (mem_univ y) (mem_univ x)
          have hsp : v1Field r_u r_ϑ ξ₀ μ x - v1Field r_u r_ϑ ξ₀ μ y =
              (0, 0, -(x.2.2 - y.2.2)) + ξ₀ • (v1Pert r_u r_ϑ μ x - v1Pert r_u r_ϑ μ y) := by
            ext <;> simp [v1Field, v1Pert] <;> ring
          rw [hsp]
          have h1 : ‖((0 : ℝ), (0 : ℝ), -(x.2.2 - y.2.2))‖ ≤ ‖x - y‖ := by
            have hnorm_eq : ‖((0 : ℝ), (0 : ℝ), -(x.2.2 - y.2.2))‖ = |x.2.2 - y.2.2| := by
              change max ‖(0 : ℝ)‖ (max ‖(0 : ℝ)‖ ‖-(x.2.2 - y.2.2)‖) = |x.2.2 - y.2.2|
              simp [abs_sub_comm]
            rw [hnorm_eq]
            exact (norm_snd_le (x - y).2).trans (norm_snd_le (x - y))
          have h2 : ‖ξ₀ • (v1Pert r_u r_ϑ μ x - v1Pert r_u r_ϑ μ y)‖ ≤ |ξ₀| * Lp * ‖x - y‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans_eq (by ring)
          exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        obtain ⟨KL, hKL⟩ := hKL_ex
        exact ode_unique_Icc hKL (hφ_ode ξ₀ hξ_lt μ hμ (0, u, 0)).1 (hφ_ode ξ₀ hξ_lt μ hμ (0, u, 0)).2.1
          (fun t _ => (hasDerivAt_const t ((0 : ℝ), u, (0 : ℝ))).hasDerivWithinAt.congr_deriv (by
            have hc0 : clampIcc 0 1 (1 / 4) 0 = 0 := clampIcc_eq_self (by norm_num) ⟨le_rfl, zero_le_one⟩
            dsimp only [v1Field, v1E, v1U, v1Th]
            rw [hc0]; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))))
      exact (hf_uniq (fun _ => (0, u, 0)) (fun _ => by simp [hs₀_pos.le])
        (fun _ => (hfp 1 ⟨zero_le_one, le_rfl⟩).symm)).symm
    -- `f (E₀, μ.1) = 0` for `E₀ ∈ [0, 1]` when `0 < μ.2.1` and `μ.1 * μ.2.1 = μ.2.2.2`!
    have hf_u0 : 0 < μ.2.1 → μ.1 * μ.2.1 = μ.2.2.2 → ∀ E₀ ∈ Icc (0 : ℝ) 1, f (E₀, μ.1) = 0 := by
      intro hk_pos hu0k E₀ hE₀
      let Eseq : ℕ → ℝ := fun n => E₀ / (1 + 2 * ξ₀ * μ.2.1 * E₀ * n)
      have hden_pos : ∀ n : ℕ, 0 < 1 + 2 * ξ₀ * μ.2.1 * E₀ * n := fun n => by
        have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hξ0.le) hk_pos.le)
          (mul_nonneg hE₀.1 (Nat.cast_nonneg n))
        linarith only [this]
      have hEseq_mem : ∀ n : ℕ, Eseq n ∈ Icc (0 : ℝ) 1 := fun n => by
        constructor
        · exact div_nonneg hE₀.1 (hden_pos n).le
        · rw [div_le_one (hden_pos n)]
          have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hξ0.le) hk_pos.le)
            (mul_nonneg hE₀.1 (Nat.cast_nonneg n))
          linarith only [hE₀.2, this]
      have hflow_E : ∀ n : ℕ, φ ξ₀ μ 1 (Eseq (n + 1), μ.1, 0) = (Eseq n, μ.1, 0) := fun n => by
        let α := 2 * ξ₀ * μ.2.1
        have hα_pos : 0 < α := mul_pos (mul_pos (by norm_num) hξ0) hk_pos
        let efun : ℝ → ℝ := fun t => Eseq (n + 1) / (1 - α * Eseq (n + 1) * t)
        have hden_t : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - α * Eseq (n + 1) * t := fun t ht => by
          have h1 : α * Eseq (n + 1) * t ≤ α * Eseq (n + 1) :=
            mul_le_of_le_one_right (mul_nonneg hα_pos.le (hEseq_mem (n + 1)).1) ht.2
          have h2 : α * Eseq (n + 1) = (α * E₀) / (1 + α * E₀ * (n + 1)) := by
            dsimp [Eseq, α]; push_cast; ring
          have h3 : α * Eseq (n + 1) < 1 := by
            rw [h2, div_lt_one (by simpa [α] using hden_pos (n + 1))]
            have hnn : 0 ≤ α * E₀ * (n : ℝ) := mul_nonneg (mul_nonneg hα_pos.le hE₀.1) (Nat.cast_nonneg n)
            have hexp : α * E₀ * ((n : ℝ) + 1) = α * E₀ * (n : ℝ) + α * E₀ := by ring
            have hpos_aE : 0 ≤ α * E₀ := mul_nonneg hα_pos.le hE₀.1
            linarith only [hnn, hexp, hpos_aE]
          linarith only [h1, h3]
        have he1_eq : efun 1 = Eseq n := by
          have hd1 : 1 + α * E₀ * ((n : ℝ) + 1) ≠ 0 := by
            have := (hden_pos (n + 1)).ne'; push_cast at this; convert this using 1
          have hd0 : 1 + α * E₀ * (n : ℝ) ≠ 0 := by
            have := (hden_pos n).ne'; convert this using 1
          have hE : Eseq (n + 1) = E₀ / (1 + α * E₀ * ((n : ℝ) + 1)) := by
            dsimp only [Eseq, α]; push_cast; rfl
          have hEn : Eseq n = E₀ / (1 + α * E₀ * (n : ℝ)) := by
            dsimp only [Eseq, α]
          have hden_eq : 1 - α * Eseq (n + 1) * 1 =
              (1 + α * E₀ * (n : ℝ)) / (1 + α * E₀ * ((n : ℝ) + 1)) := by
            rw [hE]; field_simp [hd1]; ring
          dsimp only [efun]; rw [hden_eq, hE, hEn, div_div_div_cancel_right₀ hd1]
        have hefun_mem : ∀ t ∈ Icc (0 : ℝ) 1, efun t ∈ Icc (0 : ℝ) 1 := fun t ht => by
          have hmono : efun t ≤ efun 1 := by
            dsimp [efun]
            exact div_le_div_of_nonneg_left (hEseq_mem (n + 1)).1 (hden_t 1 ⟨zero_le_one, le_rfl⟩)
              (by have := mul_nonneg hα_pos.le (hEseq_mem (n + 1)).1; nlinarith only [this, ht.2])
          exact ⟨div_nonneg (hEseq_mem (n + 1)).1 (hden_t t ht).le,
            hmono.trans (he1_eq.le.trans (hEseq_mem n).2)⟩
        have hKL_ex : ∃ K_L : ℝ, ∀ x y : Three, ‖v1Field r_u r_ϑ ξ₀ μ x - v1Field r_u r_ϑ ξ₀ μ y‖ ≤ K_L * ‖x - y‖ := by
          obtain ⟨Lp, _, hLp⟩ := (v1Pert_contDiffBounded hr_u hr_ϑ μ 1).fderiv_cdb.bounded
          refine ⟨1 + |ξ₀| * Lp, fun x y => ?_⟩
          have hd := Convex.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ => (v1Pert_contDiffBounded hr_u hr_ϑ μ 1).differentiable z)
            (fun z _ => hLp z) convex_univ (mem_univ y) (mem_univ x)
          have hsp : v1Field r_u r_ϑ ξ₀ μ x - v1Field r_u r_ϑ ξ₀ μ y =
              (0, 0, -(x.2.2 - y.2.2)) + ξ₀ • (v1Pert r_u r_ϑ μ x - v1Pert r_u r_ϑ μ y) := by
            ext <;> simp [v1Field, v1Pert] <;> ring
          rw [hsp]
          have h1 : ‖((0 : ℝ), (0 : ℝ), -(x.2.2 - y.2.2))‖ ≤ ‖x - y‖ := by
            have hnorm_eq : ‖((0 : ℝ), (0 : ℝ), -(x.2.2 - y.2.2))‖ = |x.2.2 - y.2.2| := by
              change max ‖(0 : ℝ)‖ (max ‖(0 : ℝ)‖ ‖-(x.2.2 - y.2.2)‖) = |x.2.2 - y.2.2|
              simp [abs_sub_comm]
            rw [hnorm_eq]
            exact (norm_snd_le (x - y).2).trans (norm_snd_le (x - y))
          have h2 : ‖ξ₀ • (v1Pert r_u r_ϑ μ x - v1Pert r_u r_ϑ μ y)‖ ≤ |ξ₀| * Lp * ‖x - y‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans_eq (by ring)
          exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        obtain ⟨KL, hKL⟩ := hKL_ex
        have huniq := ode_unique_Icc hKL
          (γ₁ := fun t => φ ξ₀ μ t (Eseq (n + 1), μ.1, 0))
          (γ₂ := fun t => (efun t, μ.1, 0))
          (by rw [(hφ_ode ξ₀ hξ_lt μ hμ _).1]; simp [efun])
          (hφ_ode ξ₀ hξ_lt μ hμ _).2.1
          (fun t ht => by
            have hd_den : HasDerivAt (fun s : ℝ => 1 - α * Eseq (n + 1) * s) (-(α * Eseq (n + 1))) t := by
              have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul (α * Eseq (n + 1)))
              exact h.congr_deriv (by ring)
            have hd_e : HasDerivAt efun (α * (efun t) ^ 2) t :=
              ((hasDerivAt_const t (Eseq (n + 1))).div hd_den (hden_t t ht).ne').congr_deriv (by
                dsimp [efun]; field_simp [(hden_t t ht).ne']; ring)
            have hcu : clampIcc (μ.1 - r_u) (μ.1 + r_u) (r_u / 2) μ.1 = μ.1 :=
              clampIcc_eq_self (half_pos hr_u) ⟨by linarith only [hr_u], by linarith only [hr_u]⟩
            have hcθ : clampIcc (-r_ϑ) r_ϑ (r_ϑ / 2) 0 = 0 :=
              clampIcc_eq_self (half_pos hr_ϑ) ⟨by linarith only [hr_ϑ], by linarith only [hr_ϑ]⟩
            have hde' : HasDerivWithinAt efun (α * (efun t) ^ 2) (Icc 0 1) t := hd_e.hasDerivWithinAt
            exact (hde'.prodMk ((hasDerivAt_const t μ.1).hasDerivWithinAt.prodMk
              (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)).congr_deriv (by
              have hcE : clampIcc 0 1 (1 / 4) (efun t) = efun t :=
                clampIcc_eq_self (by norm_num) (hefun_mem t ht)
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · dsimp only [v1Field, v1E]; rw [hcE, hcu, hcθ]; simp [α]; ring
              · dsimp only [v1Field, v1U]; rw [hcE, hcu, hcθ]; simp [hu0k]
              · dsimp only [v1Field, v1Th, v1U]; rw [hcE, hcu, hcθ]; simp [hu0k]))
          1 ⟨zero_le_one, le_rfl⟩
        simpa [he1_eq] using huniq
      have hres := hf_uniq (fun n => (Eseq n, μ.1, 0)) (fun _ => by simp [hs₀_pos.le])
        (fun n => (hflow_E n).symm)
      simpa [Eseq] using hres.symm
    -- Flow invariance for ALL `t ∈ [0, 1]`!
    have hf_flow : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : Plane,
        (φ ξ₀ μ t (p.1, p.2, f p)).2.2 = f ((φ ξ₀ μ t (p.1, p.2, f p)).1, (φ ξ₀ μ t (p.1, p.2, f p)).2.1) := by
      intro t ht p
      let Φ : Plane → Plane := fun x => x + g_c (x, (u x, 0))
      have hΦ_surj : Function.Surjective Φ := fun y => by
        let ψ : Plane → Plane × (ℝ × (Fin 0 → ℝ)) := fun x => (x, (u x, 0))
        have hψ_d : ∀ x, HasFDerivAt ψ ((ContinuousLinearMap.id ℝ Plane).prod
            ((fderiv ℝ u x).prod 0)) x := fun x =>
          (hasFDerivAt_id x).prodMk ((hu_r_cdb.differentiable x).hasFDerivAt.prodMk (hasFDerivAt_const _ x))
        have hdg_ψ : ∀ x, ‖fderiv ℝ (fun z => g_c (ψ z)) x‖ ≤ δ_eff := fun x => by
          have hc := ((hgc_cdb.differentiable (ψ x)).hasFDerivAt.comp x (hψ_d x)).fderiv
          rw [show fderiv ℝ (fun z => g_c (ψ z)) x = _ from hc]
          have h1 : ‖fderiv ℝ g_c (ψ x)‖ ≤ δ_eff := by simpa [norm_iteratedFDeriv_one] using hgc_it 1 (by omega) (ψ x)
          have h2 : ‖((ContinuousLinearMap.id ℝ Plane).prod ((fderiv ℝ u x).prod (0 : Plane →L[ℝ] (Fin 0 → ℝ))))‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
              rw [one_mul]; exact max_le le_rfl (max_le
                (((fderiv ℝ u x).le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right (hdu_bd x) (norm_nonneg v)))
                (by change ‖(0 : Fin 0 → ℝ)‖ ≤ ‖v‖; rw [norm_zero]; exact norm_nonneg v))
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul h1 h2 (norm_nonneg _) hδ_eff_pos.le).trans_eq (mul_one _))
        have hlip : LipschitzWith ⟨δ_eff, hδ_eff_pos.le⟩ (fun x : Plane => y - g_c (ψ x)) :=
          lipschitzWith_of_nnNorm_fderiv_le
            (fun x => (differentiableAt_const y).sub ((hgc_cdb.differentiable _).comp x (hψ_d x).differentiableAt))
            (fun x => by
              change ‖fderiv ℝ (fun z => y - g_c (ψ z)) x‖ ≤ δ_eff
              rw [fderiv_const_sub, norm_neg]
              exact hdg_ψ x)
        let hc : ContractingWith ⟨δ_eff, hδ_eff_pos.le⟩ (fun x : Plane => y - g_c (ψ x)) :=
          ⟨(min_le_right _ _).trans_lt (by norm_num), hlip⟩
        have hf := hc.fixedPoint_isFixedPt
        change y - g_c (ψ (hc.fixedPoint _)) = hc.fixedPoint _ at hf
        exact ⟨hc.fixedPoint _, Prod.ext
          (by have := congrArg Prod.fst hf; change (y - g_c (ψ (hc.fixedPoint _))).1 = _ at this
              change (hc.fixedPoint _).1 + (g_c (ψ (hc.fixedPoint _))).1 = y.1
              have : y.1 - (g_c (ψ (hc.fixedPoint _))).1 = (hc.fixedPoint _).1 := this
              linarith only [this])
          (by have := congrArg Prod.snd hf
              have : y.2 - (g_c (ψ (hc.fixedPoint _))).2 = (hc.fixedPoint _).2 := this
              change (hc.fixedPoint _).2 + (g_c (ψ (hc.fixedPoint _))).2 = y.2
              linarith only [this])⟩
      let q_base : ℕ → Plane := Nat.rec p fun _ prev => (hΦ_surj prev).choose
      let z : ℕ → Three := fun n => φ ξ₀ μ t ((q_base n).1, (q_base n).2, f (q_base n))
      -- Bound `|φ_3(s, w)| ≤ s₀` whenever `|w.2.2| ≤ s₀`!
      have hth_inv : ∀ w : Three, |w.2.2| ≤ s₀ → ∀ s ∈ Icc (0 : ℝ) 1,
          |(φ ξ₀ μ s w).2.2| ≤ s₀ := fun w hw s hs => by
        let η : ℝ → ℝ := fun τ => Real.exp τ * (φ ξ₀ μ τ w).2.2
        have hη_d : ∀ τ ∈ Icc (0 : ℝ) s,
            HasDerivWithinAt η (Real.exp τ * (ξ₀ * v1Th r_u r_ϑ μ (φ ξ₀ μ τ w))) (Icc 0 s) τ :=
          fun τ hτ => by
            let p3 : Three →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
            have hc := p3.hasFDerivAt.comp_hasDerivWithinAt τ
              (((hφ_ode ξ₀ hξ_lt μ hμ w).2.1 τ ⟨hτ.1, hτ.2.trans hs.2⟩).mono (Icc_subset_Icc_right hs.2))
            exact ((Real.hasDerivAt_exp τ).hasDerivWithinAt.mul hc).congr_deriv (by
              change Real.exp τ * (φ ξ₀ μ τ w).2.2 +
                Real.exp τ * (-(φ ξ₀ μ τ w).2.2 + ξ₀ * v1Th r_u r_ϑ μ (φ ξ₀ μ τ w)) = _; ring)
        have hmvt : |η s - η 0| ≤ (Real.exp s - 1) * (M_pert * ξ₀) := by
          have hb : ∀ τ ∈ Icc (0 : ℝ) s,
              |Real.exp τ * (ξ₀ * v1Th r_u r_ϑ μ (φ ξ₀ μ τ w))| ≤ (M_pert * ξ₀) * Real.exp τ := fun τ _ => by
            rw [abs_mul, abs_of_pos (Real.exp_pos τ), abs_mul, abs_of_pos hξ0]
            have h1 : |v1Th r_u r_ϑ μ (φ ξ₀ μ τ w)| ≤ M_pert :=
              ((norm_snd_le _).trans (norm_snd_le _)).trans
                (hM_pert μ (Metric.ball_subset_closedBall hμ) (φ ξ₀ μ τ w))
            calc Real.exp τ * (ξ₀ * |v1Th r_u r_ϑ μ (φ ξ₀ μ τ w)|)
                ≤ Real.exp τ * (ξ₀ * M_pert) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hξ0.le) (Real.exp_pos τ).le
              _ = M_pert * ξ₀ * Real.exp τ := by ring
          have hup : η s - η 0 ≤ (M_pert * ξ₀) * (Real.exp s - 1) := by
            let gup : ℝ → ℝ := fun τ => (M_pert * ξ₀) * Real.exp τ - η τ
            have h_d : ∀ τ ∈ Icc (0 : ℝ) s,
                HasDerivWithinAt gup ((M_pert * ξ₀) * Real.exp τ - Real.exp τ * (ξ₀ * v1Th r_u r_ϑ μ (φ ξ₀ μ τ w))) (Icc 0 s) τ :=
              fun τ hτ => ((Real.hasDerivAt_exp τ).const_mul (M_pert * ξ₀)).hasDerivWithinAt.sub (hη_d τ hτ)
            have hcont : ContinuousOn gup (Icc 0 s) := fun τ hτ => (h_d τ hτ).continuousWithinAt
            have hnn : gup 0 ≤ gup s :=
              (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hcont
                (fun τ hτ => (h_d τ (interior_subset hτ)).mono interior_subset)
                (fun τ hτ => by
                  have hsub := interior_subset hτ
                  have h1 := (abs_le.mp (hb τ ⟨hsub.1, hsub.2⟩)).2
                  linarith only [h1])) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
            have h0 : gup 0 = M_pert * ξ₀ - η 0 := by dsimp [gup]; rw [Real.exp_zero, mul_one]
            have hs' : gup s = M_pert * ξ₀ * Real.exp s - η s := rfl
            linarith only [hnn, h0, hs']
          have hlo : -((M_pert * ξ₀) * (Real.exp s - 1)) ≤ η s - η 0 := by
            let glo : ℝ → ℝ := fun τ => η τ + (M_pert * ξ₀) * Real.exp τ
            have h_d : ∀ τ ∈ Icc (0 : ℝ) s,
                HasDerivWithinAt glo (Real.exp τ * (ξ₀ * v1Th r_u r_ϑ μ (φ ξ₀ μ τ w)) + (M_pert * ξ₀) * Real.exp τ) (Icc 0 s) τ :=
              fun τ hτ => (hη_d τ hτ).add ((Real.hasDerivAt_exp τ).const_mul (M_pert * ξ₀)).hasDerivWithinAt
            have hcont : ContinuousOn glo (Icc 0 s) := fun τ hτ => (h_d τ hτ).continuousWithinAt
            have hnn : glo 0 ≤ glo s :=
              (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hcont
                (fun τ hτ => (h_d τ (interior_subset hτ)).mono interior_subset)
                (fun τ hτ => by
                  have hsub := interior_subset hτ
                  have h1 := (abs_le.mp (hb τ ⟨hsub.1, hsub.2⟩)).1
                  linarith only [h1])) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
            have h0 : glo 0 = η 0 + M_pert * ξ₀ := by dsimp [glo]; rw [Real.exp_zero, mul_one]
            have hs' : glo s = η s + M_pert * ξ₀ * Real.exp s := rfl
            linarith only [hnn, h0, hs']
          rw [abs_le]; constructor <;> linarith only [hlo, hup]
        have hη0 : η 0 = w.2.2 := by simp [η, (hφ_ode ξ₀ hξ_lt μ hμ w).1]
        have hηs : |η s| ≤ Real.exp s * s₀ := by
          have h1 : |η s| ≤ |η 0| + |η s - η 0| := by
            have := abs_add_le (η 0) (η s - η 0); rwa [add_sub_cancel] at this
          rw [hη0] at h1 hmvt
          have hMle : M_pert * ξ₀ ≤ s₀ := mul_le_mul_of_nonneg_right hK_ge_M hξ0.le
          have hexp1 : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp hs.1)
          have h2 : (Real.exp s - 1) * (M_pert * ξ₀) ≤ (Real.exp s - 1) * s₀ :=
            mul_le_mul_of_nonneg_left hMle hexp1
          have h3 : |w.2.2| + (Real.exp s - 1) * s₀ = (|w.2.2| - s₀) + Real.exp s * s₀ := by ring
          linarith only [h1, hw, hmvt, h2, h3]
        calc |(φ ξ₀ μ s w).2.2| = Real.exp (-s) * |η s| := by
              dsimp [η]; rw [abs_mul, abs_of_pos (Real.exp_pos s), ← mul_assoc, ← Real.exp_add,
                neg_add_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp (-s) * (Real.exp s * s₀) := mul_le_mul_of_nonneg_left hηs (Real.exp_pos _).le
          _ = s₀ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      -- Wait: `hcomm` above is easiest using the autonomous `m`-step flow!
      -- Define `ψ_ext(s, w)` for `s ∈ [0, 2]` as `φ(1, φ(s - 1, w))` for `s ≥ 1`!
      -- Then for ANY `t ∈ [0, 1]`, `φ(1, φ(t, w)) = ψ_ext(1 + t, w) = φ(t, φ(1, w))`!
      have hcomm' : ∀ w : Three, φ ξ₀ μ 1 (φ ξ₀ μ t w) = φ ξ₀ μ t (φ ξ₀ μ 1 w) := fun w => by
        have h1 : φ ξ₀ μ (1 - t) (φ ξ₀ μ t w) = φ ξ₀ μ 1 w := by
          have := (hφ_ode ξ₀ hξ_lt μ hμ w).2.2 (1 - t) t (by linarith only [ht.2]) ht.1 (by linarith)
          rw [show (1 - t) + t = 1 by ring] at this
          exact this.symm
        have h3 := (hφ_ode ξ₀ hξ_lt μ hμ (φ ξ₀ μ t w)).2.2 t (1 - t) ht.1 (by linarith only [ht.2]) (by linarith)
        rw [show t + (1 - t) = 1 by ring] at h3
        rw [h3, h1]
      have hz_step : ∀ n : ℕ, z n = φ ξ₀ μ 1 (z (n + 1)) := fun n => by
        dsimp only [z]; rw [hcomm']
        have hprev : Φ (q_base (n + 1)) = q_base n := (hΦ_surj (q_base n)).choose_spec
        have hφ1 : φ ξ₀ μ 1 ((q_base (n + 1)).1, (q_base (n + 1)).2, f (q_base (n + 1))) =
            ((q_base n).1, (q_base n).2, f (q_base n)) := by
          have hxy : ((φ ξ₀ μ 1 ((q_base (n + 1)).1, (q_base (n + 1)).2, f (q_base (n + 1)))).1,
              (φ ξ₀ μ 1 ((q_base (n + 1)).1, (q_base (n + 1)).2, f (q_base (n + 1)))).2.1) = q_base n := by
            have heq : Φ (q_base (n + 1)) =
                ((φ ξ₀ μ 1 ((q_base (n + 1)).1, (q_base (n + 1)).2, f (q_base (n + 1)))).1,
                 (φ ξ₀ μ 1 ((q_base (n + 1)).1, (q_base (n + 1)).2, f (q_base (n + 1)))).2.1) := by
              dsimp only [Φ, g_c, p_c, g, S_sc, v1Lin, f, u]
              exact Prod.ext (by simp [add_sub_cancel]) (by simp [add_sub_cancel])
            exact heq.symm.trans hprev
          have hz3 := hf_step (q_base (n + 1))
          dsimp only at hz3
          rw [hxy] at hz3
          have hx := congrArg Prod.fst hxy
          have hy := congrArg Prod.snd hxy
          exact Prod.ext hx (Prod.ext hy hz3)
        rw [hφ1]
      exact hf_uniq z (fun n => hth_inv _ (by
        dsimp [f]; rw [abs_mul, abs_of_pos hs₀_pos]
        exact mul_le_of_le_one_right hs₀_pos.le (hu_abs _)) t ht) hz_step
    -- Differentiate `hf_flow` at `t = 0` to get the exact PDE!
    have hf_pde : ∀ p : Plane,
        fderiv ℝ f p (ξ₀ * v1E r_u r_ϑ μ (p.1, p.2, f p),
                      ξ₀ * v1U r_u r_ϑ μ (p.1, p.2, f p)) =
          -f p + ξ₀ * v1Th r_u r_ϑ μ (p.1, p.2, f p) := fun p => by
      let q : Three := (p.1, p.2, f p)
      have hode := hφ_ode ξ₀ hξ_lt μ hμ q
      have hbase_d : HasDerivWithinAt
          (fun t => ((φ ξ₀ μ t q).1, (φ ξ₀ μ t q).2.1))
          (ξ₀ * v1E r_u r_ϑ μ q, ξ₀ * v1U r_u r_ϑ μ q) (Icc 0 1) 0 := by
        let p12 : Three →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        have hd := p12.hasFDerivAt.comp_hasDerivWithinAt 0 (hode.2.1 0 ⟨le_rfl, zero_le_one⟩)
        exact hd.congr_deriv (by
          change ((v1Field r_u r_ϑ ξ₀ μ (φ ξ₀ μ 0 q)).1, (v1Field r_u r_ϑ ξ₀ μ (φ ξ₀ μ 0 q)).2.1) = _
          rw [hode.1]; rfl)
      have hlhs_d : HasDerivWithinAt
          (fun t => (φ ξ₀ μ t q).2.2)
          (-f p + ξ₀ * v1Th r_u r_ϑ μ q) (Icc 0 1) 0 := by
        let p3 : Three →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        have hd := p3.hasFDerivAt.comp_hasDerivWithinAt 0 (hode.2.1 0 ⟨le_rfl, zero_le_one⟩)
        exact hd.congr_deriv (by
          change (v1Field r_u r_ϑ ξ₀ μ (φ ξ₀ μ 0 q)).2.2 = _
          rw [hode.1]; rfl)
      have hrhs_d : HasDerivWithinAt
          (fun t => f ((φ ξ₀ μ t q).1, (φ ξ₀ μ t q).2.1))
          (fderiv ℝ f p (ξ₀ * v1E r_u r_ϑ μ q, ξ₀ * v1U r_u r_ϑ μ q)) (Icc 0 1) 0 := by
        have hf_at : HasFDerivAt f (fderiv ℝ f p) ((φ ξ₀ μ 0 q).1, (φ ξ₀ μ 0 q).2.1) := by
          rw [hode.1]; exact (hf_cdb.differentiable p).hasFDerivAt
        exact hf_at.comp_hasDerivWithinAt 0 hbase_d
      have hcongr : ∀ t ∈ Icc (0 : ℝ) 1, (φ ξ₀ μ t q).2.2 = f ((φ ξ₀ μ t q).1, (φ ξ₀ μ t q).2.1) :=
        fun t ht => hf_flow t ht p
      have heq_d : HasDerivWithinAt (fun t => (φ ξ₀ μ t q).2.2)
          (fderiv ℝ f p (ξ₀ * v1E r_u r_ϑ μ q, ξ₀ * v1U r_u r_ϑ μ q)) (Icc 0 1) 0 :=
        hrhs_d.congr (fun t ht => hcongr t ht) (hcongr 0 ⟨le_rfl, zero_le_one⟩)
      exact (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ heq_d hlhs_d
    -- MVT bounds from `f (0, u) = 0`!
    have hf_0_bd : ∀ p : Plane, |f p| ≤ K * ξ₀ * |p.1| := fun p => by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fun E₀ : ℝ => f (E₀, p.2)) (s := univ) (C := K * ξ₀)
        (fun E₀ _ => by
          have hin : HasFDerivAt (fun x : ℝ => (x, p.2))
              ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) E₀ :=
            (hasFDerivAt_id E₀).prodMk (hasFDerivAt_const p.2 E₀)
          exact ((hf_cdb.differentiable (E₀, p.2)).hasFDerivAt.comp E₀ hin).differentiableAt)
        (fun E₀ _ => by
          have hin : HasFDerivAt (fun x : ℝ => (x, p.2))
              ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) E₀ :=
            (hasFDerivAt_id E₀).prodMk (hasFDerivAt_const p.2 E₀)
          have hfd_f : HasFDerivAt f (fderiv ℝ f (E₀, p.2)) (E₀, p.2) :=
            (hf_cdb.differentiable (E₀, p.2)).hasFDerivAt
          have hc := (hfd_f.comp E₀ hin).fderiv
          change ‖fderiv ℝ (f ∘ fun x : ℝ => (x, p.2)) E₀‖ ≤ K * ξ₀
          rw [hc]
          refine ContinuousLinearMap.opNorm_le_bound _ hs₀_pos.le fun t => ?_
          have h1 : ‖fderiv ℝ f (E₀, p.2)‖ ≤ s₀ := by
            have hd := ((hu_r_cdb.differentiable (E₀, p.2)).hasFDerivAt.const_mul s₀).fderiv
            rw [show f = fun q => s₀ * u q from rfl, hd, norm_smul, Real.norm_eq_abs, abs_of_pos hs₀_pos]
            exact mul_le_of_le_one_right hs₀_pos.le (hdu_bd _)
          calc ‖(fderiv ℝ f (E₀, p.2)) (t, 0)‖ ≤ ‖fderiv ℝ f (E₀, p.2)‖ * ‖((t : ℝ), (0 : ℝ))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ s₀ * |t| := mul_le_mul h1 (by change max |t| |(0 : ℝ)| ≤ |t|; simp)
                (norm_nonneg _) hs₀_pos.le)
        convex_univ (mem_univ 0) (mem_univ p.1)
      simpa [hf_E0 p.2, Real.norm_eq_abs] using hmvt
    have hdf_u_bd : ∀ p : Plane, |fderiv ℝ f p (0, 1)| ≤ K * ξ₀ * |p.1| := fun p => by
      have hd0 : fderiv ℝ f (0, p.2) (0, 1) = 0 := by
        have h1 : HasDerivAt (fun u : ℝ => f (0, u)) (fderiv ℝ f (0, p.2) (0, 1)) p.2 :=
          (hf_cdb.differentiable (0, p.2)).hasFDerivAt.comp_hasDerivAt p.2
            ((hasDerivAt_const p.2 (0 : ℝ)).prodMk (hasDerivAt_id' p.2))
        have h2 : HasDerivAt (fun u : ℝ => f (0, u)) 0 p.2 := by
          have : (fun u : ℝ => f (0, u)) = fun _ => (0 : ℝ) := funext hf_E0
          rw [this]; exact hasDerivAt_const p.2 (0 : ℝ)
        exact h1.unique h2
      have hfd2_f : ∀ q : Plane, ‖fderiv ℝ (fderiv ℝ f) q‖ ≤ s₀ := fun q => by
        have heq : fderiv ℝ f = fun r => s₀ • fderiv ℝ u r := funext fun r =>
          ((hu_r_cdb.differentiable r).hasFDerivAt.const_mul s₀).fderiv
        have hd : fderiv ℝ (fun r => s₀ • fderiv ℝ u r) q = s₀ • fderiv ℝ (fderiv ℝ u) q :=
          ((hu_r_cdb.fderiv_cdb.differentiable q).hasFDerivAt.const_smul s₀).fderiv
        rw [heq, hd]
        exact ContinuousLinearMap.opNorm_le_bound _ hs₀_pos.le fun v =>
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hs₀_pos.le (norm_nonneg v)) fun w => by
            change |s₀ * ((fderiv ℝ (fderiv ℝ u) q v) w)| ≤ s₀ * ‖v‖ * ‖w‖
            rw [abs_mul, abs_of_pos hs₀_pos]
            exact (mul_le_mul_of_nonneg_left
              (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
                ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hdu2_bd q) (norm_nonneg v)))
                (norm_nonneg w))).trans_eq (by rw [one_mul])) hs₀_pos.le).trans_eq (by ring)
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fun E₀ : ℝ => fderiv ℝ f (E₀, p.2) (0, 1)) (s := univ) (C := s₀)
        (fun E₀ _ => (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).differentiableAt.comp E₀
          ((hf_cdb.fderiv_cdb.differentiable (E₀, p.2)).comp E₀
            ((hasFDerivAt_id E₀).prodMk (hasFDerivAt_const p.2 E₀)).differentiableAt))
        (fun E₀ _ => by
          have hd_ev : HasFDerivAt (fun E₀ : ℝ => fderiv ℝ f (E₀, p.2) (0, 1))
              ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
                ((fderiv ℝ (fderiv ℝ f) (E₀, p.2)).comp
                  ((ContinuousLinearMap.id ℝ ℝ).prod 0))) E₀ :=
            (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp E₀
              ((hf_cdb.fderiv_cdb.differentiable (E₀, p.2)).hasFDerivAt.comp E₀
                ((hasFDerivAt_id E₀).prodMk (hasFDerivAt_const p.2 E₀)))
          rw [hd_ev.fderiv]
          refine ContinuousLinearMap.opNorm_le_bound _ hs₀_pos.le fun t => ?_
          change ‖(fderiv ℝ (fderiv ℝ f) (E₀, p.2) (t, 0)) (0, 1)‖ ≤ s₀ * ‖t‖
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by
            have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by change max |(0 : ℝ)| |(1 : ℝ)| = 1; simp
            rw [h01, mul_one]
            exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hfd2_f _)
              (by change max |t| |(0 : ℝ)| ≤ |t|; simp)
              (norm_nonneg _) hs₀_pos.le)))
        convex_univ (mem_univ 0) (mem_univ p.1)
      simpa [hd0, Real.norm_eq_abs] using hmvt
    refine ⟨f, hf_cdb,
      fun p => by
        dsimp only [f]; rw [abs_mul, abs_of_pos hs₀_pos]
        exact mul_le_of_le_one_right hs₀_pos.le (hu_abs p),
      fun p => by
        have hd := ((hu_r_cdb.differentiable p).hasFDerivAt.const_mul s₀).fderiv
        rw [show f = fun q => s₀ * u q from rfl, hd, norm_smul, Real.norm_eq_abs, abs_of_pos hs₀_pos]
        exact mul_le_of_le_one_right hs₀_pos.le (hdu_bd p),
      fun p => by
        have heq : fderiv ℝ f = fun r => s₀ • fderiv ℝ u r := funext fun r =>
          ((hu_r_cdb.differentiable r).hasFDerivAt.const_mul s₀).fderiv
        have hd : fderiv ℝ (fun r => s₀ • fderiv ℝ u r) p = s₀ • fderiv ℝ (fderiv ℝ u) p :=
          ((hu_r_cdb.fderiv_cdb.differentiable p).hasFDerivAt.const_smul s₀).fderiv
        rw [heq, hd]
        exact ContinuousLinearMap.opNorm_le_bound _ hs₀_pos.le fun v =>
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hs₀_pos.le (norm_nonneg v)) fun w => by
            change |s₀ * ((fderiv ℝ (fderiv ℝ u) p v) w)| ≤ s₀ * ‖v‖ * ‖w‖
            rw [abs_mul, abs_of_pos hs₀_pos]
            exact (mul_le_mul_of_nonneg_left
              (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
                ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hdu2_bd p) (norm_nonneg v)))
                (norm_nonneg w))).trans_eq (by rw [one_mul])) hs₀_pos.le).trans_eq (by ring),
      hf_E0, hf_0_bd, hdf_u_bd, hf_u0, hf_pde⟩
  open Classical in
  let θbar : ℝ → V1Param → Plane → ℝ := fun ξ₀ μ =>
    if h : 0 < ξ₀ ∧ ξ₀ < ξ_1 ∧ μ ∈ Metric.ball μ₀ δ_p then
      (hex ξ₀ μ h.1 h.2.1 h.2.2).choose
    else fun _ => 0
  refine ⟨δ_p, ξ_1, K, θbar, hδ_p_pos, hξ_1_pos, hK_pos, fun ξ₀ hξ0 hξ1 μ hμ => ?_⟩
  have hsp := (hex ξ₀ μ hξ0 hξ1 hμ).choose_spec
  have heq : θbar ξ₀ μ = (hex ξ₀ μ hξ0 hξ1 hμ).choose := by
    dsimp only [θbar]; rw [dite_eq_left ⟨hξ0, hξ1, hμ⟩]
  dsimp only
  rw [heq]
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1,
    hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1,
    hsp.2.2.2.2.2.2.2.2⟩

end Passage24.Proof
