module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Higher-Order Fiber Contraction Regularity for Composition Fixed-Point Equations

This module develops a self-contained $C^k$ ($k \in \mathbb{N}$) regularity bootstrap for
functional fixed-point equations of composition type on bounded open sets $U$ of finite-dimensional
real normed spaces with compact closure $K = \overline{U}$:
$$
  u(y) = F\bigl(p(y),\, u(\psi(y))\bigr) \qquad (y \in K).
$$
Such equations govern the graph transform and its derivative equations in Fenichel's persistence
theorem for normally hyperbolic invariant manifolds.

Rather than invoking Faà di Bruno higher-order chain rules on jet bundles, the proof uses the
recursive continuous-extension regularity predicate `PaperLib.Dynamics.ContDiffExtOn`:

1. **Geometric contraction with vanishing forcing (`tendsto_zero_of_le_add_mul`)**:
   if $0 \le e_n$, $0 \le q < 1$, $e_{n+1} \le \delta_n + q e_n$, and $\delta_n \to 0$, then
   $e_n \to 0$.
2. **Continuous-extension $C^k$ calculus (`ContDiffExtOn`)**:
   $f$ is $C^k$ on an open set $U \subseteq K$ with continuous extensions of all derivatives up to
   order $k$ to $K$, closed under addition, continuous bilinear maps, composition with $C^k$ maps
   on open neighborhoods, self-composition along $\psi \colon (K, U) \to (K, U)$, and operator
   inversion (`Ring.inverse`).
3. **Affine $C^k$ fiber contraction (`contDiffExtOn_affineFixedPoint`)**:
   if $v(y) = a(y) + \mathcal{L}(y)(v(\psi(y)))$ on $K = \overline{U}$ with
   $\|\mathcal{L}(y)\| \le \kappa$, $\|D\psi(y)\| \le C$, and $\kappa C^k < 1$, then
   `ContDiffExtOn K U k v` follows by induction on $k$ via Picard iteration and uniform
   differentiation under the limit (`hasFDerivAt_of_tendstoUniformlyOn`).
4. **Nonlinear $C^k$ composition fixed-point regularity (`contDiffExtOn_compFixedPoint`)**:
   if $u(y) = F(p(y), u(\psi(y)))$ on $K = \overline{U}$ with $\|D_2 F\| \le \kappa$,
   $\|D\psi\| \le C$, and $\kappa C^k < 1$, then the base $C^1$ step yields an affine fixed-point
   equation for $Du$, and `contDiffExtOn_affineFixedPoint` upgrades $u$ to `ContDiffExtOn K U k u`
   (hence `ContDiffOn ℝ k u U`).

## Main declarations

* `PaperLib.Dynamics.tendsto_zero_of_le_add_mul`: convergence to zero for contractive recurrences
  with vanishing inhomogeneous error.
* `PaperLib.Dynamics.ContDiffExtOn`: recursive $C^k$-on-$U$ regularity with continuous derivative
  extensions to $K$.
* `PaperLib.Dynamics.contDiffExtOn_affineFixedPoint`: $C^k$ regularity for affine composition
  fixed-point equations under the spectral-gap condition $\kappa C^k < 1$.
* `PaperLib.Dynamics.contDiffExtOn_compFixedPoint`: $C^k$ regularity for nonlinear composition
  fixed-point equations $u(y) = F(p(y), u(\psi(y)))$ under $\kappa C^k < 1$.

## References

* M. W. Hirsch and C. C. Pugh, *Stable manifolds and hyperbolic sets*, Global Analysis
  (Proc. Sympos. Pure Math., Vol. XIV, Berkeley, Calif., 1968), Amer. Math. Soc., 1970,
  pp. 133–163, Section 1 (Fiber Contraction Theorem).
* M. W. Hirsch, C. C. Pugh, and M. Shub, *Invariant Manifolds*, Lecture Notes in Mathematics
  **583**, Springer, 1977, Chapter 3.
* N. Fenichel, *Persistence and smoothness of invariant manifolds for flows*, Indiana Univ.
  Math. J. **21** (1971), 193–226.
-/

public section

namespace PaperLib.Dynamics

open Set Filter Topology Metric ContinuousLinearMap

/-! ### Contractive Scalar Recurrence with Vanishing Forcing -/

/-- If a nonnegative sequence satisfies `e (n + 1) ≤ δ n + q * e n` with `0 ≤ q < 1` and
`δ n → 0`, then `e n → 0`. -/
theorem tendsto_zero_of_le_add_mul {e δ : ℕ → ℝ} {q : ℝ}
    (he : ∀ n, 0 ≤ e n) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hrec : ∀ n, e (n + 1) ≤ δ n + q * e n)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hη : 0 < (1 - q) * (ε / 2) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hδ) ((1 - q) * (ε / 2)) hη
  have hstep : ∀ m : ℕ, e (N + m) ≤ ε / 2 + q ^ m * e N := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith [he N]
    | succ m ih =>
      have hδm : δ (N + m) ≤ (1 - q) * (ε / 2) := by
        have h := hN (N + m) (Nat.le_add_right N m)
        rw [Real.dist_eq, sub_zero] at h
        exact (le_abs_self _).trans h.le
      calc
        e (N + (m + 1)) = e ((N + m) + 1) := by ring_nf
        _ ≤ δ (N + m) + q * e (N + m) := hrec (N + m)
        _ ≤ (1 - q) * (ε / 2) + q * (ε / 2 + q ^ m * e N) := by
          gcongr
        _ = ε / 2 + q ^ (m + 1) * e N := by ring
  have hpow : Tendsto (fun m : ℕ ↦ q ^ m * e N) atTop (𝓝 (0 * e N)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (e N)
  rw [zero_mul] at hpow
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (half_pos hε)
  refine ⟨N + M, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm : M ≤ M + m := Nat.le_add_right M m
  have hqm : q ^ (M + m) * e N < ε / 2 := by
    have h := hM (M + m) hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hq0 _) (he N))] at h
    exact h
  have hbound : e (N + (M + m)) < ε := by
    have hs := hstep (M + m)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he _)]
  simpa [Nat.add_assoc] using hbound

/-! ### Recursive $C^k$ Regularity with Continuous Derivative Extensions -/

section ContDiffExtOn

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map `f : E → F` satisfies `ContDiffExtOn K U k f` if `f` is continuous on `K` and,
recursively for `k = m + 1`, admits a map `f' : E → (E →L[ℝ] F)` giving the Fréchet derivative
of `f` at every point of `U` and itself satisfying `ContDiffExtOn K U m f'`. -/
def ContDiffExtOn (K U : Set E) :
    (k : ℕ) → {F : Type u} → [NormedAddCommGroup F] → [NormedSpace ℝ F] → (E → F) → Prop
  | 0, _, _, _, f => ContinuousOn f K
  | k + 1, _, _, _, f => ContinuousOn f K ∧
      ∃ f' : E → (E →L[ℝ] _), (∀ y ∈ U, HasFDerivAt f (f' y) y) ∧ ContDiffExtOn K U k f'

variable {F G H : Type u}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Characterization of `ContDiffExtOn` at order `0`. -/
@[simp] lemma contDiffExtOn_zero_iff {K U : Set E} {f : E → F} :
    ContDiffExtOn K U 0 f ↔ ContinuousOn f K :=
  Iff.rfl

/-- Characterization of `ContDiffExtOn` at order `k + 1`. -/
lemma contDiffExtOn_succ_iff {K U : Set E} {k : ℕ} {f : E → F} :
    ContDiffExtOn K U (k + 1) f ↔
      ContinuousOn f K ∧
        ∃ f' : E → (E →L[ℝ] F), (∀ y ∈ U, HasFDerivAt f (f' y) y) ∧ ContDiffExtOn K U k f' :=
  Iff.rfl

/-- Any map with `ContDiffExtOn K U k f` is continuous on `K`. -/
theorem ContDiffExtOn.continuousOn {K U : Set E} {k : ℕ} {f : E → F}
    (hf : ContDiffExtOn K U k f) : ContinuousOn f K := by
  cases k with
  | zero => exact hf
  | succ _ => exact hf.1

/-- Monotonicity of `ContDiffExtOn` in the smoothness order `k`. -/
theorem ContDiffExtOn.of_le {K U : Set E} {m k : ℕ} {f : E → F}
    (hf : ContDiffExtOn K U k f) (hmk : m ≤ k) : ContDiffExtOn K U m f := by
  induction m generalizing k F with
  | zero => exact hf.continuousOn
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨hfc, f', hf', hfk⟩ := hf
      exact ⟨hfc, f', hf', ih hfk (Nat.le_of_succ_le_succ hmk)⟩

/-- `ContDiffExtOn K U k f` implies `ContDiffOn ℝ k f U` whenever `U ⊆ K` is open. -/
theorem ContDiffExtOn.contDiffOn {K U : Set E} {k : ℕ} {f : E → F}
    (hU : IsOpen U) (hUK : U ⊆ K) (hf : ContDiffExtOn K U k f) :
    ContDiffOn ℝ k f U := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hf.mono hUK
  | succ k ih =>
    obtain ⟨_, f', hf', hfk⟩ := hf
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun y hy ↦ (hf' y hy).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · simp
    · have hcd : ContDiffOn ℝ k f' U := ih hfk
      refine hcd.congr fun y hy ↦ ?_
      exact (hf' y hy).fderiv

/-- Any map `ContDiffOn ℝ k f W` on an open set `W ⊇ K` satisfies `ContDiffExtOn K U k f`
whenever `U ⊆ K`. -/
theorem contDiffExtOn_of_contDiffOn {K U W : Set E} {k : ℕ} {f : E → F}
    (hW : IsOpen W) (hKW : K ⊆ W) (hUK : U ⊆ K) (hf : ContDiffOn ℝ k f W) :
    ContDiffExtOn K U k f := by
  induction k generalizing F with
  | zero =>
    exact hf.continuousOn.mono hKW
  | succ k ih =>
    have hcd := (contDiffOn_succ_iff_fderiv_of_isOpen hW).mp (by simpa using hf)
    refine ⟨hf.continuousOn.mono hKW, fderiv ℝ f, fun y hy ↦ ?_, ih (by simpa using hcd.2.2)⟩
    exact ((hcd.1 y (hKW (hUK hy))).differentiableAt (hW.mem_nhds (hKW (hUK hy)))).hasFDerivAt

/-- Constant maps satisfy `ContDiffExtOn K U k` for every `k`. -/
theorem contDiffExtOn_const {K U : Set E} (k : ℕ) (c : F) :
    ContDiffExtOn K U k (fun _ ↦ c) := by
  induction k generalizing F with
  | zero => exact continuousOn_const
  | succ k ih =>
    exact ⟨continuousOn_const, fun _ ↦ 0, fun y _ ↦ hasFDerivAt_const c y, ih 0⟩

/-- The identity map satisfies `ContDiffExtOn K U k` for every `k`. -/
theorem contDiffExtOn_id {K U : Set E} (hUK : U ⊆ K) (k : ℕ) :
    ContDiffExtOn K U k (id : E → E) :=
  contDiffExtOn_of_contDiffOn isOpen_univ (subset_univ _) hUK contDiffOn_id

/-- Congruence of `ContDiffExtOn` for functions agreeing on `K` (with `U ⊆ K` open). -/
theorem ContDiffExtOn.congr {K U : Set E} {k : ℕ} {f g : E → F}
    (hU : IsOpen U) (hUK : U ⊆ K) (hf : ContDiffExtOn K U k f) (hfg : EqOn f g K) :
    ContDiffExtOn K U k g := by
  cases k with
  | zero => exact ContinuousOn.congr hf hfg.symm
  | succ k =>
    obtain ⟨hfc, f', hf', hfk⟩ := hf
    refine ⟨ContinuousOn.congr hfc hfg.symm, f', fun y hy ↦ ?_, hfk⟩
    exact (hf' y hy).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ (hfg (hUK hz)).symm)

/-- Sum of two `ContDiffExtOn` maps. -/
theorem ContDiffExtOn.add {K U : Set E} {k : ℕ} {f g : E → F}
    (hf : ContDiffExtOn K U k f) (hg : ContDiffExtOn K U k g) :
    ContDiffExtOn K U k (fun y ↦ f y + g y) := by
  induction k generalizing F with
  | zero => exact ContinuousOn.add hf hg
  | succ k ih =>
    obtain ⟨hfc, f', hf', hfk⟩ := hf
    obtain ⟨hgc, g', hg', hgk⟩ := hg
    refine ⟨hfc.add hgc, fun y ↦ f' y + g' y, fun y hy ↦ (hf' y hy).add (hg' y hy), ih hfk hgk⟩

/-- Negation of a `ContDiffExtOn` map. -/
theorem ContDiffExtOn.neg {K U : Set E} {k : ℕ} {f : E → F}
    (hf : ContDiffExtOn K U k f) :
    ContDiffExtOn K U k (fun y ↦ -f y) := by
  induction k generalizing F with
  | zero => exact ContinuousOn.neg hf
  | succ k ih =>
    obtain ⟨hfc, f', hf', hfk⟩ := hf
    exact ⟨hfc.neg, fun y ↦ -f' y, fun y hy ↦ (hf' y hy).neg, ih hfk⟩

/-- Difference of two `ContDiffExtOn` maps. -/
theorem ContDiffExtOn.sub {K U : Set E} {k : ℕ} {f g : E → F}
    (hf : ContDiffExtOn K U k f) (hg : ContDiffExtOn K U k g) :
    ContDiffExtOn K U k (fun y ↦ f y - g y) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Post-composition of a `ContDiffExtOn` map with a continuous linear map. -/
theorem ContDiffExtOn.clm_comp_left {K U : Set E} {k : ℕ} (L : F →L[ℝ] G) {f : E → F}
    (hf : ContDiffExtOn K U k f) :
    ContDiffExtOn K U k (fun y ↦ L (f y)) := by
  induction k generalizing F G with
  | zero => exact L.continuous.comp_continuousOn hf
  | succ k ih =>
    obtain ⟨hfc, f', hf', hfk⟩ := hf
    exact ⟨L.continuous.comp_continuousOn hfc, fun y ↦ L.comp (f' y),
      fun y hy ↦ L.hasFDerivAt.comp y (hf' y hy),
      ih (ContinuousLinearMap.compL ℝ E F G L) hfk⟩

/-- Product pairing of two `ContDiffExtOn` maps. -/
theorem ContDiffExtOn.prodMk {K U : Set E} {k : ℕ} {f : E → F} {g : E → G}
    (hf : ContDiffExtOn K U k f) (hg : ContDiffExtOn K U k g) :
    ContDiffExtOn K U k (fun y ↦ (f y, g y)) := by
  induction k generalizing F G with
  | zero => exact ContinuousOn.prodMk hf hg
  | succ k ih =>
    obtain ⟨hfc, f', hf', hfk⟩ := hf
    obtain ⟨hgc, g', hg', hgk⟩ := hg
    let e : ((E →L[ℝ] F) × (E →L[ℝ] G)) →L[ℝ] (E →L[ℝ] F × G) :=
      LinearMap.mkContinuous
        { toFun := fun p ↦ p.1.prod p.2
          map_add' := fun p q ↦ by ext x <;> rfl
          map_smul' := fun c p ↦ by ext x <;> rfl }
        1 (fun p ↦ by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
          have h1 : ‖p.1 x‖ ≤ ‖p‖ * ‖x‖ :=
            (p.1.le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg x))
          have h2 : ‖p.2 x‖ ≤ ‖p‖ * ‖x‖ :=
            (p.2.le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg x))
          calc
            ‖(p.1.prod p.2) x‖ = max ‖p.1 x‖ ‖p.2 x‖ := rfl
            _ ≤ ‖p‖ * ‖x‖ := max_le h1 h2
            _ = 1 * ‖p‖ * ‖x‖ := by ring)
    refine ⟨hfc.prodMk hgc, fun y ↦ (f' y).prod (g' y), fun y hy ↦ (hf' y hy).prodMk (hg' y hy), ?_⟩
    exact (ih hfk hgk).clm_comp_left e

/-- Application of a continuous bilinear map `B : F →L[ℝ] G →L[ℝ] H` to a pair of
`ContDiffExtOn` maps. -/
theorem ContDiffExtOn.bilinear_apply {K U : Set E} {k : ℕ} (B : F →L[ℝ] G →L[ℝ] H)
    {f : E → F} {g : E → G}
    (hf : ContDiffExtOn K U k f) (hg : ContDiffExtOn K U k g) :
    ContDiffExtOn K U k (fun y ↦ B (f y) (g y)) := by
  induction k generalizing F G H with
  | zero =>
    exact (B.isBoundedBilinearMap.continuous).comp_continuousOn (ContinuousOn.prodMk hf hg)
  | succ k ih =>
    have hf_le : ContDiffExtOn K U k f := hf.of_le (Nat.le_succ k)
    have hg_le : ContDiffExtOn K U k g := hg.of_le (Nat.le_succ k)
    obtain ⟨hfc, f', hf', hfk⟩ := hf
    obtain ⟨hgc, g', hg', hgk⟩ := hg
    have hcont : ContinuousOn (fun y ↦ B (f y) (g y)) K :=
      (B.isBoundedBilinearMap.continuous).comp_continuousOn (hfc.prodMk hgc)
    let B₁ : (E →L[ℝ] F) →L[ℝ] G →L[ℝ] (E →L[ℝ] H) :=
      LinearMap.mkContinuous₂
        (LinearMap.mk₂ ℝ (fun L v ↦ (B.flip v).comp L)
          (fun _ _ _ ↦ by ext x; simp) (fun _ _ _ ↦ by ext x; simp)
          (fun _ _ _ ↦ by ext x; simp) (fun _ _ _ ↦ by ext x; simp))
        ‖B‖ (fun L v ↦ by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
          calc
            ‖B (L x) v‖ ≤ ‖B‖ * ‖L x‖ * ‖v‖ := B.le_opNorm₂ (L x) v
            _ ≤ ‖B‖ * (‖L‖ * ‖x‖) * ‖v‖ := by gcongr; exact L.le_opNorm x
            _ = ‖B‖ * ‖L‖ * ‖v‖ * ‖x‖ := by ring)
    let B₂ : F →L[ℝ] (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] H) :=
      LinearMap.mkContinuous₂
        (LinearMap.mk₂ ℝ (fun u M ↦ (B u).comp M)
          (fun _ _ _ ↦ by ext x; simp) (fun _ _ _ ↦ by ext x; simp)
          (fun _ _ _ ↦ by ext x; simp) (fun _ _ _ ↦ by ext x; simp))
        ‖B‖ (fun u M ↦ by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
          calc
            ‖B u (M x)‖ ≤ ‖B‖ * ‖u‖ * ‖M x‖ := B.le_opNorm₂ u (M x)
            _ ≤ ‖B‖ * ‖u‖ * (‖M‖ * ‖x‖) := by gcongr; exact M.le_opNorm x
            _ = ‖B‖ * ‖u‖ * ‖M‖ * ‖x‖ := by ring)
    refine ⟨hcont, fun y ↦ B₁ (f' y) (g y) + B₂ (f y) (g' y), fun y hy ↦ ?_, ?_⟩
    · have hbd := B.isBoundedBilinearMap.hasFDerivAt (f y, g y)
      have hcomp : HasFDerivAt (fun x ↦ B (f x) (g x))
          ((B.isBoundedBilinearMap.deriv (f y, g y)).comp ((f' y).prod (g' y))) y := by
        simpa [Function.comp_def] using hbd.comp y ((hf' y hy).prodMk (hg' y hy))
      convert hcomp using 1
      ext x
      change B (f' y x) (g y) + B (f y) (g' y x) =
        B (f y) (g' y x) + B (f' y x) (g y)
      exact add_comm _ _
    · exact (ih B₁ hfk hg_le).add (ih B₂ hf_le hgk)

/-- Composition of two continuous linear map valued `ContDiffExtOn` families. -/
theorem ContDiffExtOn.clm_comp {K U : Set E} {k : ℕ}
    {f : E → (G →L[ℝ] H)} {g : E → (F →L[ℝ] G)}
    (hf : ContDiffExtOn K U k f) (hg : ContDiffExtOn K U k g) :
    ContDiffExtOn K U k (fun y ↦ (f y).comp (g y)) :=
  ContDiffExtOn.bilinear_apply (ContinuousLinearMap.compL ℝ F G H) hf hg

/-- Application of a continuous linear map valued `ContDiffExtOn` family to a `ContDiffExtOn`
vector-valued map. -/
theorem ContDiffExtOn.clm_apply {K U : Set E} {k : ℕ}
    {f : E → (F →L[ℝ] G)} {g : E → F}
    (hf : ContDiffExtOn K U k f) (hg : ContDiffExtOn K U k g) :
    ContDiffExtOn K U k (fun y ↦ f y (g y)) :=
  ContDiffExtOn.bilinear_apply (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hf hg

/-- Composition of a `ContDiffExtOn` map `u : E → F` with an endomorphism `ψ : (K, U) → (K, U)`
also satisfying `ContDiffExtOn K U k ψ`. -/
theorem ContDiffExtOn.comp_self {K U : Set E} {k : ℕ} {ψ : E → E} {u : E → F}
    (hψK : MapsTo ψ K K) (hψU : MapsTo ψ U U)
    (hψ : ContDiffExtOn K U k ψ) (hu : ContDiffExtOn K U k u) :
    ContDiffExtOn K U k (u ∘ ψ) := by
  induction k generalizing F with
  | zero => exact ContinuousOn.comp hu hψ hψK
  | succ k ih =>
    have hψ_le : ContDiffExtOn K U k ψ := hψ.of_le (Nat.le_succ k)
    obtain ⟨hψc, ψ', hψ', hψk⟩ := hψ
    obtain ⟨huc, u', hu', huk⟩ := hu
    refine ⟨huc.comp hψc hψK, fun y ↦ (u' (ψ y)).comp (ψ' y), fun y hy ↦ ?_, ?_⟩
    · exact (hu' (ψ y) (hψU hy)).comp y (hψ' y hy)
    · exact (ih hψ_le huk).clm_comp hψk

/-- Post-composition of a `ContDiffExtOn` map `f : E → F` with a `ContDiffOn ℝ k g W` map on an
open neighborhood `W` of `f '' K`. -/
theorem comp_contDiffExtOn {K U : Set E} {W : Set F} {k : ℕ} {g : F → G} {f : E → F}
    (hW : IsOpen W) (hfW : MapsTo f K W) (hUK : U ⊆ K)
    (hg : ContDiffOn ℝ k g W) (hf : ContDiffExtOn K U k f) :
    ContDiffExtOn K U k (g ∘ f) := by
  induction k generalizing G with
  | zero => exact hg.continuousOn.comp hf hfW
  | succ k ih =>
    have hf_le : ContDiffExtOn K U k f := hf.of_le (Nat.le_succ k)
    obtain ⟨hfc, f', hf', hfk⟩ := hf
    have hgcd := (contDiffOn_succ_iff_fderiv_of_isOpen hW).mp (by simpa using hg)
    refine ⟨hg.continuousOn.comp hfc hfW, fun y ↦ (fderiv ℝ g (f y)).comp (f' y),
      fun y hy ↦ ?_, ?_⟩
    · have hgd : HasFDerivAt g (fderiv ℝ g (f y)) (f y) :=
        ((hgcd.1 (f y) (hfW (hUK hy))).differentiableAt
          (hW.mem_nhds (hfW (hUK hy)))).hasFDerivAt
      exact hgd.comp y (hf' y hy)
    · exact (ih (by simpa using hgcd.2.2) hf_le).clm_comp hfk

/-- Operator inversion `Ring.inverse` preserves `ContDiffExtOn` on invertible operator families
in a complete normed algebra. -/
theorem ContDiffExtOn.ringInverse {R : Type u} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {K U : Set E} {k : ℕ} {f : E → R}
    (hUK : U ⊆ K) (hf_unit : ∀ y ∈ K, IsUnit (f y)) (hf : ContDiffExtOn K U k f) :
    ContDiffExtOn K U k (fun y ↦ Ring.inverse (f y)) := by
  have hcd : ContDiffOn ℝ k (Ring.inverse : R → R) {x : R | IsUnit x} := by
    intro x hx
    obtain ⟨u, rfl⟩ := hx
    exact (contDiffAt_ringInverse ℝ u).contDiffWithinAt
  have hmaps : MapsTo f K {x : R | IsUnit x} := fun y hy ↦ hf_unit y hy
  exact comp_contDiffExtOn Units.isOpen hmaps hUK hcd hf

end ContDiffExtOn

/-! ### Auxiliary Continuous-Map Fixed-Point and Uniform-Convergence Helpers -/

section FixedPointHelpers

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
/-- On `K = closure U`, any norm bound `‖f' y‖ ≤ C` on `U` extends by continuity to `K`. -/
private lemma norm_le_on_closure {U : Set E} {f' : E → F} {C : ℝ}
    (hc : ContinuousOn f' (closure U)) (hU : ∀ y ∈ U, ‖f' y‖ ≤ C) :
    ∀ y ∈ closure U, ‖f' y‖ ≤ C := by
  intro y hy
  have hcont_sub : Continuous (fun z : closure U ↦ ‖f' z.1‖) :=
    continuous_norm.comp (continuousOn_iff_continuous_domRestrict.mp hc)
  have hdense : Dense {z : closure U | z.1 ∈ U} := by
    intro z
    rw [_root_.mem_closure_iff]
    intro o ho hzo
    rw [isOpen_induced_iff] at ho
    obtain ⟨V, hV, rfl⟩ := ho
    obtain ⟨w, hwV, hwU⟩ := _root_.mem_closure_iff.mp z.2 V hV hzo
    exact ⟨⟨w, subset_closure hwU⟩, hwV, hwU⟩
  have hclosed_sub : IsClosed {z : closure U | ‖f' z.1‖ ≤ C} :=
    isClosed_le hcont_sub continuous_const
  have hsub : {z : closure U | z.1 ∈ U} ⊆ {z : closure U | ‖f' z.1‖ ≤ C} :=
    fun z hz ↦ hU z.1 hz
  have hcl_sub := closure_minimal hsub hclosed_sub
  rw [hdense.closure_eq] at hcl_sub
  exact hcl_sub (mem_univ ⟨y, hy⟩)

omit [NormedSpace ℝ E] in
/-- Existence and uniqueness of a continuous fixed point of a contracting affine composition
operator `v y = a y + ℒ y (v (ψ y))` on a compact set `K`. -/
private theorem exists_unique_affine_continuous_fixedPoint
    {K : Set E} (hK : IsCompact K) {ψ : E → E} {a : E → F} {ℒ : E → (F →L[ℝ] F)}
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hψK : MapsTo ψ K K) (hψc : ContinuousOn ψ K)
    (hac : ContinuousOn a K) (hℒc : ContinuousOn ℒ K)
    (hℒb : ∀ y ∈ K, ‖ℒ y‖ ≤ κ) :
    ∃ v : E → F, ContinuousOn v K ∧ (∀ y ∈ K, v y = a y + ℒ y (v (ψ y))) ∧
      ∀ w : E → F, ContinuousOn w K → (∀ y ∈ K, w y = a y + ℒ y (w (ψ y))) → EqOn w v K := by
  classical
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ψK : C(K, K) :=
    ⟨fun y ↦ ⟨ψ y.1, hψK y.2⟩,
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hψc) _⟩
  let aK : C(K, F) := ⟨fun y ↦ a y.1, continuousOn_iff_continuous_domRestrict.mp hac⟩
  let ℒK : C(K, F →L[ℝ] F) := ⟨fun y ↦ ℒ y.1, continuousOn_iff_continuous_domRestrict.mp hℒc⟩
  let T : C(K, F) → C(K, F) := fun f ↦
    ⟨fun y ↦ aK y + ℒK y (f (ψK y)),
      aK.continuous.add
        ((ContinuousLinearMap.id ℝ (F →L[ℝ] F)).isBoundedBilinearMap.continuous.comp
          (ℒK.continuous.prodMk (f.continuous.comp ψK.continuous)))⟩
  let κNN : NNReal := ⟨κ, hκ0⟩
  have hT_contr : ContractingWith κNN T := by
    refine ⟨by exact_mod_cast hκ1, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y ↦ ?_
    change ‖(aK y + ℒK y (f (ψK y))) - (aK y + ℒK y (g (ψK y)))‖ ≤ κ * dist f g
    rw [add_sub_add_left_eq_sub, ← map_sub]
    calc
      ‖ℒK y (f (ψK y) - g (ψK y))‖ ≤ ‖ℒK y‖ * ‖f (ψK y) - g (ψK y)‖ := (ℒK y).le_opNorm _
      _ ≤ κ * ‖(f - g) (ψK y)‖ := by
        rw [← ContinuousMap.sub_apply]
        gcongr
        exact hℒb y.1 y.2
      _ ≤ κ * ‖f - g‖ := by
        gcongr
        exact ContinuousMap.norm_coe_le_norm (f - g) (ψK y)
      _ = κ * dist f g := by rw [← dist_eq_norm]
  obtain ⟨vK, hvK_fix, -, -⟩ := hT_contr.exists_fixedPoint 0 (edist_ne_top _ _)
  let v : E → F := fun y ↦ if hy : y ∈ K then vK ⟨y, hy⟩ else 0
  have hv_eq : ∀ y (hy : y ∈ K), v y = vK ⟨y, hy⟩ := fun y hy ↦ by simp [v, hy]
  have hvc : ContinuousOn v K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : K.domRestrict v = vK := funext fun y ↦ hv_eq y.1 y.2
    rw [hfun]
    exact vK.continuous
  have hv_fix : ∀ y ∈ K, v y = a y + ℒ y (v (ψ y)) := fun y hy ↦ by
    rw [hv_eq y hy, hv_eq (ψ y) (hψK hy)]
    have h := congrArg (fun f : C(K, F) ↦ f ⟨y, hy⟩) hvK_fix.symm
    exact h
  refine ⟨v, hvc, hv_fix, fun w hwc hw_fix y hy ↦ ?_⟩
  let wK : C(K, F) := ⟨fun z ↦ w z.1, continuousOn_iff_continuous_domRestrict.mp hwc⟩
  have hwK_fix : Function.IsFixedPt T wK := by
    ext z
    exact (hw_fix z.1 z.2).symm
  have hweq : wK = vK :=
    (hT_contr.fixedPoint_unique hwK_fix).trans (hT_contr.fixedPoint_unique hvK_fix).symm
  rw [hv_eq y hy]
  exact congrArg (fun f : C(K, F) ↦ f ⟨y, hy⟩) hweq

/-- If `ψ` maps `U` into `U` and is continuous on `closure U`, then `ψ` maps `closure U` into
`closure U`. -/
private lemma mapsTo_closure_of_continuousOn {X : Type*} [TopologicalSpace X]
    {U : Set X} {ψ : X → X} (hψU : MapsTo ψ U U) (hψc : ContinuousOn ψ (closure U)) :
    MapsTo ψ (closure U) (closure U) := by
  intro y hy
  have hmem : ψ y ∈ closure (ψ '' U) := by
    rw [mem_closure_iff_nhds]
    intro s hs
    have hpre : ψ ⁻¹' s ∈ 𝓝[closure U] y := hψc y hy hs
    rw [mem_nhdsWithin] at hpre
    obtain ⟨t, ht_open, hyt, ht_sub⟩ := hpre
    obtain ⟨z, hzt, hzU⟩ := _root_.mem_closure_iff.mp hy t ht_open hyt
    exact ⟨ψ z, ht_sub ⟨hzt, subset_closure hzU⟩, z, hzU, rfl⟩
  exact closure_mono (image_subset_iff.mpr hψU) hmem

end FixedPointHelpers

/-! ### Affine $C^k$ Fiber Contraction Regularity -/

section AffineFiberContraction

universe u

/-- Bilinear operator `(M, N) ↦ (L ↦ M ∘ L ∘ N)` on continuous linear maps. -/
private noncomputable def mkCompOp (E G : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :
    (G →L[ℝ] G) →L[ℝ] (E →L[ℝ] E) →L[ℝ] ((E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G)) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun (M : G →L[ℝ] G) (N : E →L[ℝ] E) ↦
        LinearMap.mkContinuous
          { toFun := fun L : E →L[ℝ] G ↦ M.comp (L.comp N)
            map_add' := fun L₁ L₂ ↦ by ext x; simp
            map_smul' := fun c L ↦ by ext x; simp }
          (‖M‖ * ‖N‖) (fun L ↦ by
            calc
              ‖M.comp (L.comp N)‖ ≤ ‖M‖ * ‖L.comp N‖ := opNorm_comp_le _ _
              _ ≤ ‖M‖ * (‖L‖ * ‖N‖) := by gcongr; exact opNorm_comp_le _ _
              _ = ‖M‖ * ‖N‖ * ‖L‖ := by ring))
      (fun _ _ _ ↦ by ext L x; simp)
      (fun _ _ _ ↦ by ext L x; simp)
      (fun _ _ _ ↦ by ext L x; simp)
      (fun _ _ _ ↦ by ext L x; simp))
    1 (fun M N ↦ by
      refine opNorm_le_bound _ (by positivity) fun L ↦ ?_
      change ‖M.comp (L.comp N)‖ ≤ 1 * ‖M‖ * ‖N‖ * ‖L‖
      calc
        ‖M.comp (L.comp N)‖ ≤ ‖M‖ * ‖L.comp N‖ := opNorm_comp_le _ _
        _ ≤ ‖M‖ * (‖L‖ * ‖N‖) := by gcongr; exact opNorm_comp_le _ _
        _ = 1 * ‖M‖ * ‖N‖ * ‖L‖ := by ring)

private lemma mkCompOp_apply {E G : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : G →L[ℝ] G) (N : E →L[ℝ] E) (L : E →L[ℝ] G) :
    mkCompOp E G M N L = M.comp (L.comp N) := by
  ext x; rfl

/-- Bilinear evaluation `(T, w) ↦ T.flip w` on `(E →L[ℝ] (G →L[ℝ] G)) × G`. -/
private noncomputable def flipEvalCLM (E G : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :
    (E →L[ℝ] (G →L[ℝ] G)) →L[ℝ] G →L[ℝ] (E →L[ℝ] G) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (T : E →L[ℝ] (G →L[ℝ] G)) (w : G) ↦ T.flip w)
      (fun _ _ _ ↦ by ext x; simp)
      (fun _ _ _ ↦ by ext x; simp)
      (fun _ _ _ ↦ by ext x; simp)
      (fun _ _ _ ↦ by ext x; simp))
    1 (fun T w ↦ by
      refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
      change ‖T x w‖ ≤ 1 * ‖T‖ * ‖w‖ * ‖x‖
      calc
        ‖T x w‖ ≤ ‖T x‖ * ‖w‖ := (T x).le_opNorm w
        _ ≤ (‖T‖ * ‖x‖) * ‖w‖ := by gcongr; exact T.le_opNorm x
        _ = 1 * ‖T‖ * ‖w‖ * ‖x‖ := by ring)

private lemma flipEvalCLM_apply {E G : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E →L[ℝ] (G →L[ℝ] G)) (w : G) :
    flipEvalCLM E G T w = T.flip w := by
  ext x; rfl

private lemma continuousOn_flipEval {E G : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set E} {f : E → (E →L[ℝ] (G →L[ℝ] G))} {g : E → G}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun y ↦ (f y).flip (g y)) s := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hfδ⟩ := Metric.continuousWithinAt_iff.mp (hf y hy)
    (ε / (2 * (‖g y‖ + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, hgδ⟩ := Metric.continuousWithinAt_iff.mp (hg y hy)
    (min 1 (ε / (2 * (‖f y‖ + 1)))) (lt_min one_pos (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hzd ↦ ?_⟩
  have h1 : ‖f z - f y‖ < ε / (2 * (‖g y‖ + 1)) := by
    simpa [dist_eq_norm] using hfδ hz (lt_of_lt_of_le hzd (min_le_left _ _))
  have h2_all := hgδ hz (lt_of_lt_of_le hzd (min_le_right _ _))
  rw [dist_eq_norm] at h2_all
  have h2a : ‖g z - g y‖ < 1 := lt_of_lt_of_le h2_all (min_le_left _ _)
  have h2b : ‖g z - g y‖ < ε / (2 * (‖f y‖ + 1)) := lt_of_lt_of_le h2_all (min_le_right _ _)
  rw [dist_eq_norm]
  have hsplit : (f z).flip (g z) - (f y).flip (g y) =
      (f z - f y).flip (g z) + (f y).flip (g z - g y) := by
    ext x; simp [map_sub, add_comm]
  rw [hsplit]
  have hgz : ‖g z‖ ≤ ‖g y‖ + 1 := by
    have := norm_sub_norm_le (g z) (g y)
    linarith
  have hA : ‖(f z - f y).flip (g z)‖ ≤ ‖f z - f y‖ * ‖g z‖ := by
    simpa [ContinuousLinearMap.opNorm_flip] using (f z - f y).flip.le_opNorm (g z)
  have hB : ‖(f y).flip (g z - g y)‖ ≤ ‖f y‖ * ‖g z - g y‖ := by
    simpa [ContinuousLinearMap.opNorm_flip] using (f y).flip.le_opNorm (g z - g y)
  have hA' : ‖f z - f y‖ * ‖g z‖ < ε / 2 := by
    calc ‖f z - f y‖ * ‖g z‖ ≤ ‖f z - f y‖ * (‖g y‖ + 1) := by gcongr
      _ < (ε / (2 * (‖g y‖ + 1))) * (‖g y‖ + 1) := by gcongr
      _ = ε / 2 := by field_simp
  have hB' : ‖f y‖ * ‖g z - g y‖ < ε / 2 := by
    calc ‖f y‖ * ‖g z - g y‖ ≤ (‖f y‖ + 1) * ‖g z - g y‖ := by gcongr; linarith
      _ < (‖f y‖ + 1) * (ε / (2 * (‖f y‖ + 1))) := by gcongr
      _ = ε / 2 := by field_simp
  calc ‖(f z - f y).flip (g z) + (f y).flip (g z - g y)‖
      ≤ ‖(f z - f y).flip (g z)‖ + ‖(f y).flip (g z - g y)‖ := norm_add_le _ _
    _ ≤ ‖f z - f y‖ * ‖g z‖ + ‖f y‖ * ‖g z - g y‖ := add_le_add hA hB
    _ < ε / 2 + ε / 2 := add_lt_add hA' hB'
    _ = ε := add_halves ε

private def affinePicard {E G : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ψ : E → E) (a : E → G) (ℒ : E → (G →L[ℝ] G)) : ℕ → E → G
  | 0 => fun _ ↦ 0
  | n + 1 => fun y ↦ a y + ℒ y (affinePicard ψ a ℒ n (ψ y))

private noncomputable def affinePicardDeriv {E G : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ψ : E → E) (ψ' : E → (E →L[ℝ] E)) (a : E → G) (a' : E → (E →L[ℝ] G))
    (ℒ : E → (G →L[ℝ] G)) (ℒ' : E → (E →L[ℝ] (G →L[ℝ] G))) : ℕ → E → (E →L[ℝ] G)
  | 0 => fun _ ↦ 0
  | n + 1 => fun y ↦
      (a' y + (ℒ' y).flip (affinePicard ψ a ℒ n (ψ y))) +
        (ℒ y).comp ((affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y)).comp (ψ' y))

variable {E G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ E] in
/-- **Base $C^1$ step for affine composition fixed-point equations**:
if `v` is continuous on compact `K = closure U` (`U` open), solves
`v y = a y + ℒ y (v (ψ y))` on `K`, where `ψ, a, ℒ` satisfy `ContDiffExtOn K U 1` with
`‖ℒ y‖ ≤ κ`, `‖ψ' y‖ ≤ C`, and `κ * C < 1`, then `v` is $C^1$ on `U` with continuous derivative
extension `v'` on `K` satisfying the differentiated affine fixed-point equation. -/
private theorem contDiffExtOn_one_affineFixedPoint
    {U : Set E} (hU : IsOpen U) (hK : IsCompact (closure U))
    {ψ : E → E} {a : E → G} {ℒ : E → (G →L[ℝ] G)} {v : E → G}
    {C κ : ℝ} (hC : 1 ≤ C) (hκ0 : 0 ≤ κ) (hκC : κ * C < 1)
    (hψU : MapsTo ψ U U)
    {ψ' : E → (E →L[ℝ] E)} (hψc : ContinuousOn ψ (closure U))
    (hψ_d : ∀ y ∈ U, HasFDerivAt ψ (ψ' y) y) (hψ'c : ContinuousOn ψ' (closure U))
    (hψ'b : ∀ y ∈ closure U, ‖ψ' y‖ ≤ C)
    {a' : E → (E →L[ℝ] G)} (hac : ContinuousOn a (closure U))
    (ha_d : ∀ y ∈ U, HasFDerivAt a (a' y) y) (ha'c : ContinuousOn a' (closure U))
    {ℒ' : E → (E →L[ℝ] (G →L[ℝ] G))} (hℒc : ContinuousOn ℒ (closure U))
    (hℒ_d : ∀ y ∈ U, HasFDerivAt ℒ (ℒ' y) y) (hℒ'c : ContinuousOn ℒ' (closure U))
    (hℒb : ∀ y ∈ closure U, ‖ℒ y‖ ≤ κ)
    (hvc : ContinuousOn v (closure U))
    (hv_fix : ∀ y ∈ closure U, v y = a y + ℒ y (v (ψ y))) :
    ∃ v' : E → (E →L[ℝ] G),
      ContinuousOn v' (closure U) ∧
      (∀ y ∈ U, HasFDerivAt v (v' y) y) ∧
      ∀ y ∈ closure U,
        v' y = (a' y + ((ℒ' y).flip (v (ψ y)))) + (ℒ y).comp ((v' (ψ y)).comp (ψ' y)) := by
  let K : Set E := closure U
  have hψK : MapsTo ψ K K := mapsTo_closure_of_continuousOn hψU hψc
  have hκ1 : κ < 1 := by nlinarith
  let ℳ : E → ((E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G)) := fun y ↦ mkCompOp E G (ℒ y) (ψ' y)
  have hℳ_bound : ∀ y ∈ K, ‖ℳ y‖ ≤ κ * C := fun y hy ↦ by
    apply ContinuousLinearMap.opNorm_le_bound (ℳ y) (mul_nonneg hκ0 (by linarith))
    intro L
    rw [show ℳ y L = (ℒ y).comp (L.comp (ψ' y)) from mkCompOp_apply _ _ _]
    calc
      ‖(ℒ y).comp (L.comp (ψ' y))‖ ≤ ‖ℒ y‖ * ‖L.comp (ψ' y)‖ := opNorm_comp_le _ _
      _ ≤ ‖ℒ y‖ * (‖L‖ * ‖ψ' y‖) := by gcongr; exact opNorm_comp_le _ _
      _ ≤ κ * (‖L‖ * C) := by
        gcongr
        · exact hℒb y hy
        · exact hψ'b y hy
      _ = κ * C * ‖L‖ := by ring
  have hℳc : ContinuousOn ℳ K :=
    (mkCompOp E G).isBoundedBilinearMap.continuous.comp_continuousOn (hℒc.prodMk hψ'c)
  let b : E → (E →L[ℝ] G) := fun y ↦ a' y + (ℒ' y).flip (v (ψ y))
  have hbc : ContinuousOn b K :=
    ha'c.add (continuousOn_flipEval hℒ'c (hvc.comp hψc hψK))
  obtain ⟨v', hv'c, hv'_fix, -⟩ :=
    exists_unique_affine_continuous_fixedPoint hK (by positivity) hκC hψK hψc hbc hℳc hℳ_bound
  have hv'_eq : ∀ y ∈ K,
      v' y = (a' y + (ℒ' y).flip (v (ψ y))) + (ℒ y).comp ((v' (ψ y)).comp (ψ' y)) := by
    intro y hy
    have h := hv'_fix y hy
    dsimp only [b, ℳ] at h
    rw [mkCompOp_apply] at h
    exact h
  have hu_cont : ∀ n, ContinuousOn (affinePicard ψ a ℒ n) K := by
    intro n
    induction n with
    | zero => exact continuousOn_const
    | succ n ih => exact hac.add (hℒc.clm_apply (ih.comp hψc hψK))
  have hu_deriv : ∀ n, ∀ y ∈ U,
      HasFDerivAt (affinePicard ψ a ℒ n) (affinePicardDeriv ψ ψ' a a' ℒ ℒ' n y) y := by
    intro n
    induction n with
    | zero => intro y _; exact hasFDerivAt_const 0 y
    | succ n ih =>
      intro y hy
      have hcomp : HasFDerivAt (fun z ↦ affinePicard ψ a ℒ n (ψ z))
          ((affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y)).comp (ψ' y)) y :=
        (ih (ψ y) (hψU hy)).comp y (hψ_d y hy)
      have hbil := (ContinuousLinearMap.id ℝ (G →L[ℝ] G)).isBoundedBilinearMap.hasFDerivAt
        (ℒ y, affinePicard ψ a ℒ n (ψ y))
      have hprod : HasFDerivAt (fun z ↦ ℒ z (affinePicard ψ a ℒ n (ψ z)))
          (((ContinuousLinearMap.id ℝ (G →L[ℝ] G)).isBoundedBilinearMap.deriv
            (ℒ y, affinePicard ψ a ℒ n (ψ y))).comp
            ((ℒ' y).prod ((affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y)).comp (ψ' y)))) y := by
        simpa [Function.comp_def] using hbil.comp y ((hℒ_d y hy).prodMk hcomp)
      have hsum : HasFDerivAt (affinePicard ψ a ℒ (n + 1)) _ y := (ha_d y hy).add hprod
      have hLeq : affinePicardDeriv ψ ψ' a a' ℒ ℒ' (n + 1) y =
          a' y + ((ContinuousLinearMap.id ℝ (G →L[ℝ] G)).isBoundedBilinearMap.deriv
            (ℒ y, affinePicard ψ a ℒ n (ψ y))).comp
            ((ℒ' y).prod ((affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y)).comp (ψ' y))) := by
        ext x
        change a' y x + ℒ' y x (affinePicard ψ a ℒ n (ψ y)) +
            ℒ y (affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y) (ψ' y x)) =
          a' y x + (ℒ y (affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y) (ψ' y x)) +
            ℒ' y x (affinePicard ψ a ℒ n (ψ y)))
        abel
      rw [hLeq]
      exact hsum
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨v', hv'c, fun y hy ↦ absurd (subset_closure hy) (by simp [K, hKe]),
      fun y hy ↦ absurd hy (by simp [K, hKe])⟩
  obtain ⟨y₀, -, hy₀⟩ := hK.exists_isMaxOn hKne (continuous_norm.comp_continuousOn hvc)
  have hM₀ : 0 ≤ ‖v y₀‖ := norm_nonneg _
  have hvb : ∀ y ∈ K, ‖v y‖ ≤ ‖v y₀‖ := fun y hy ↦ hy₀ hy
  have hu_diff : ∀ n, ∀ y ∈ K, ‖affinePicard ψ a ℒ n y - v y‖ ≤ κ ^ n * ‖v y₀‖ := by
    intro n
    induction n with
    | zero =>
      intro y hy
      simpa [affinePicard] using hvb y hy
    | succ n ih =>
      intro y hy
      change ‖(a y + ℒ y (affinePicard ψ a ℒ n (ψ y))) - v y‖ ≤ κ ^ (n + 1) * ‖v y₀‖
      rw [hv_fix y hy, add_sub_add_left_eq_sub, ← map_sub]
      calc
        ‖ℒ y (affinePicard ψ a ℒ n (ψ y) - v (ψ y))‖
            ≤ ‖ℒ y‖ * ‖affinePicard ψ a ℒ n (ψ y) - v (ψ y)‖ := (ℒ y).le_opNorm _
        _ ≤ κ * (κ ^ n * ‖v y₀‖) := by
          gcongr
          · exact hℒb y hy
          · exact ih (ψ y) (hψK hy)
        _ = κ ^ (n + 1) * ‖v y₀‖ := by ring
  obtain ⟨y₁, -, hy₁⟩ := hK.exists_isMaxOn hKne (continuous_norm.comp_continuousOn hℒ'c)
  have hMℒ' : 0 ≤ ‖ℒ' y₁‖ := norm_nonneg _
  have hℒ'b : ∀ y ∈ K, ‖ℒ' y‖ ≤ ‖ℒ' y₁‖ := fun y hy ↦ hy₁ hy
  have hL_cont : ∀ n, ContinuousOn (affinePicardDeriv ψ ψ' a a' ℒ ℒ' n) K := by
    intro n
    induction n with
    | zero => exact continuousOn_const
    | succ n ih =>
      have h1 : ContinuousOn (fun y ↦ a' y + (ℒ' y).flip
          (affinePicard ψ a ℒ n (ψ y))) K :=
        ha'c.add (continuousOn_flipEval hℒ'c ((hu_cont n).comp hψc hψK))
      have h2 : ContinuousOn (fun y ↦ ℳ y (affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y))) K :=
        hℳc.clm_apply (ih.comp hψc hψK)
      exact (h1.add h2).congr fun y _ ↦ by
        dsimp only [affinePicardDeriv, ℳ, Pi.add_apply]
        rw [mkCompOp_apply]
  let e : ℕ → ℝ := fun n ↦ sSup ((fun y ↦ ‖affinePicardDeriv ψ ψ' a a' ℒ ℒ' n y - v' y‖) '' K)
  have he_bdd : ∀ n, BddAbove ((fun y ↦ ‖affinePicardDeriv ψ ψ' a a' ℒ ℒ' n y - v' y‖) '' K) :=
    fun n ↦ (hK.image_of_continuousOn
      (continuous_norm.comp_continuousOn ((hL_cont n).sub hv'c))).bddAbove
  have he_le : ∀ n, ∀ y ∈ K, ‖affinePicardDeriv ψ ψ' a a' ℒ ℒ' n y - v' y‖ ≤ e n :=
    fun n y hy ↦ le_csSup (he_bdd n) ⟨y, hy, rfl⟩
  have he_nn : ∀ n, 0 ≤ e n := fun n ↦ by
    obtain ⟨y, hy⟩ := hKne
    exact (norm_nonneg _).trans (he_le n y hy)
  let δ : ℕ → ℝ := fun n ↦ ‖ℒ' y₁‖ * (κ ^ n * ‖v y₀‖)
  have he_rec : ∀ n, e (n + 1) ≤ δ n + (κ * C) * e n := fun n ↦ by
    refine csSup_le (hKne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    change ‖((a' y + (ℒ' y).flip (affinePicard ψ a ℒ n (ψ y))) +
      (ℒ y).comp ((affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y)).comp (ψ' y))) - v' y‖ ≤ _
    rw [hv'_eq y hy]
    have hsub :
        ((a' y + (ℒ' y).flip (affinePicard ψ a ℒ n (ψ y))) +
          (ℒ y).comp ((affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y)).comp (ψ' y))) -
          ((a' y + (ℒ' y).flip (v (ψ y))) + (ℒ y).comp ((v' (ψ y)).comp (ψ' y))) =
        (ℒ' y).flip (affinePicard ψ a ℒ n (ψ y) - v (ψ y)) +
          (ℒ y).comp ((affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y) - v' (ψ y)).comp (ψ' y)) := by
      ext x
      simp only [add_apply, sub_apply, comp_apply, flip_apply, map_sub]
      abel
    rw [hsub]
    have h1 : ‖(ℒ' y).flip (affinePicard ψ a ℒ n (ψ y) - v (ψ y))‖ ≤
        ‖ℒ' y₁‖ * (κ ^ n * ‖v y₀‖) := by
      have hfl : ‖(ℒ' y).flip (affinePicard ψ a ℒ n (ψ y) - v (ψ y))‖ ≤
          ‖ℒ' y‖ * ‖affinePicard ψ a ℒ n (ψ y) - v (ψ y)‖ := by
        simpa [ContinuousLinearMap.opNorm_flip] using
          ((ℒ' y).flip).le_opNorm (affinePicard ψ a ℒ n (ψ y) - v (ψ y))
      exact hfl.trans (mul_le_mul (hℒ'b y hy) (hu_diff n (ψ y) (hψK hy)) (norm_nonneg _) hMℒ')
    have h2 : ‖(ℒ y).comp ((affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y) - v' (ψ y)).comp (ψ' y))‖ ≤
        (κ * C) * e n := by
      have hmul1 : ‖affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y) - v' (ψ y)‖ * ‖ψ' y‖ ≤ e n * C :=
        mul_le_mul (he_le n (ψ y) (hψK hy)) (hψ'b y hy) (norm_nonneg _) (he_nn n)
      calc
        _ ≤ ‖ℒ y‖ * ‖(affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y) - v' (ψ y)).comp (ψ' y)‖ :=
          opNorm_comp_le _ _
        _ ≤ ‖ℒ y‖ * (‖affinePicardDeriv ψ ψ' a a' ℒ ℒ' n (ψ y) - v' (ψ y)‖ * ‖ψ' y‖) := by
          gcongr; exact opNorm_comp_le _ _
        _ ≤ κ * (e n * C) := mul_le_mul (hℒb y hy) hmul1 (by positivity) hκ0
        _ = (κ * C) * e n := by ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ κ ^ n * ‖v y₀‖) atTop (𝓝 (0 * ‖v y₀‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const ‖v y₀‖
    simpa [δ] using h1.const_mul ‖ℒ' y₁‖
  have he_tendsto : Tendsto e atTop (𝓝 0) :=
    tendsto_zero_of_le_add_mul he_nn (by positivity) hκC he_rec hδ_tendsto
  have hL_unif : TendstoUniformlyOn (affinePicardDeriv ψ ψ' a a' ℒ ℒ') v' atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp he_tendsto) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn y hy ↦ ?_⟩
    have hlt : e n < ε := by
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (he_nn n)] at h
      exact h
    rw [dist_comm, dist_eq_norm]
    exact (he_le n y (subset_closure hy)).trans_lt hlt
  have hu_pt : ∀ y ∈ U, Tendsto (fun n ↦ affinePicard ψ a ℒ n y) atTop (𝓝 (v y)) := by
    intro y hy
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 : Tendsto (fun n : ℕ ↦ κ ^ n * ‖v y₀‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const ‖v y₀‖
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h1) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : κ ^ n * ‖v y₀‖ < ε := by
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hκ0 _) hM₀)] at h
      exact h
    rw [dist_eq_norm]
    exact (hu_diff n y (subset_closure hy)).trans_lt hlt
  exact ⟨v', hv'c,
    fun y hy ↦ hasFDerivAt_of_tendstoUniformlyOn hU hL_unif hu_deriv hu_pt hy, hv'_eq⟩

/-- **Higher-order $C^k$ affine fiber contraction theorem**: if `v` is continuous on compact
`K = closure U` (`U` open), satisfies `v y = a y + ℒ y (v (ψ y))` on `K`, where `ψ, a, ℒ` satisfy
`ContDiffExtOn K U k`, `‖ℒ y‖ ≤ κ` on `K`, `‖fderiv ℝ ψ y‖ ≤ C` on `U` (with `1 ≤ C`), and
`κ * C ^ k < 1`, then `ContDiffExtOn K U k v`. -/
theorem contDiffExtOn_affineFixedPoint
    {U : Set E} (hU : IsOpen U) (hK : IsCompact (closure U))
    {ψ : E → E} {a : E → G} {ℒ : E → (G →L[ℝ] G)} {v : E → G}
    {C κ : ℝ} {k : ℕ}
    (hC : 1 ≤ C) (hκ0 : 0 ≤ κ) (hκC : κ * C ^ k < 1)
    (hψU : MapsTo ψ U U)
    (hψ_cd : ContDiffExtOn (closure U) U k ψ)
    (hψ_bound : 1 ≤ k → ∀ y ∈ U, ‖fderiv ℝ ψ y‖ ≤ C)
    (ha_cd : ContDiffExtOn (closure U) U k a)
    (hℒ_cd : ContDiffExtOn (closure U) U k ℒ)
    (hℒ_bound : ∀ y ∈ closure U, ‖ℒ y‖ ≤ κ)
    (hv_cont : ContinuousOn v (closure U))
    (hv_fix : ∀ y ∈ closure U, v y = a y + ℒ y (v (ψ y))) :
    ContDiffExtOn (closure U) U k v := by
  induction k generalizing G κ with
  | zero => exact hv_cont
  | succ k ih =>
    have hψ_le : ContDiffExtOn (closure U) U k ψ := hψ_cd.of_le (Nat.le_succ k)
    have ha_le : ContDiffExtOn (closure U) U k a := ha_cd.of_le (Nat.le_succ k)
    have hℒ_le : ContDiffExtOn (closure U) U k ℒ := hℒ_cd.of_le (Nat.le_succ k)
    have hψK : MapsTo ψ (closure U) (closure U) :=
      mapsTo_closure_of_continuousOn hψU hψ_cd.continuousOn
    obtain ⟨hψc, ψ', hψ_d, hψ'k⟩ := hψ_cd
    obtain ⟨hac, a', ha_d, ha'k⟩ := ha_cd
    obtain ⟨hℒc, ℒ', hℒ_d, hℒ'k⟩ := hℒ_cd
    have hψ'b : ∀ y ∈ closure U, ‖ψ' y‖ ≤ C :=
      norm_le_on_closure hψ'k.continuousOn fun y hy ↦ by
        rw [← (hψ_d y hy).fderiv]
        exact hψ_bound (Nat.succ_pos k) y hy
    have hCk_ge : 1 ≤ C ^ k := one_le_pow₀ hC
    have hκC1 : κ * C < 1 := by
      have hle : C ≤ C ^ (k + 1) := by
        calc
          C = C * 1 := (mul_one C).symm
          _ ≤ C * C ^ k := by gcongr
          _ = C ^ (k + 1) := by ring
      nlinarith
    obtain ⟨v', hv'c, hv'_d, hv'_fix⟩ :=
      contDiffExtOn_one_affineFixedPoint hU hK hC hκ0 hκC1 hψU hψc hψ_d hψ'k.continuousOn
        hψ'b hac ha_d ha'k.continuousOn hℒc hℒ_d hℒ'k.continuousOn hℒ_bound hv_cont hv_fix
    refine ⟨hv_cont, v', hv'_d, ?_⟩
    cases k with
    | zero => exact hv'c
    | succ m =>
      have hκCm : κ * C ^ (m + 1) < 1 := by
        have hle : C ^ (m + 1) ≤ C ^ (m + 1 + 1) := by
          calc
            C ^ (m + 1) = C ^ (m + 1) * 1 := (mul_one _).symm
            _ ≤ C ^ (m + 1) * C := by gcongr
            _ = C ^ (m + 1 + 1) := by ring
        nlinarith
      have hv_m : ContDiffExtOn (closure U) U (m + 1) v :=
        ih hκ0 hκCm hψ_le (fun _ ↦ hψ_bound (Nat.succ_pos _))
          ha_le hℒ_le hℒ_bound hv_cont hv_fix
      let b : E → (E →L[ℝ] G) := fun y ↦ a' y + flipEvalCLM E G (ℒ' y) (v (ψ y))
      let ℳ : E → ((E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G)) := fun y ↦ mkCompOp E G (ℒ y) (ψ' y)
      have hb_cd : ContDiffExtOn (closure U) U (m + 1) b :=
        ha'k.add (ContDiffExtOn.bilinear_apply (flipEvalCLM E G) hℒ'k
          (hψ_le.comp_self hψK hψU hv_m))
      have hℳ_cd : ContDiffExtOn (closure U) U (m + 1) ℳ :=
        ContDiffExtOn.bilinear_apply (mkCompOp E G) hℒ_le hψ'k
      have hℳ_bound : ∀ y ∈ closure U, ‖ℳ y‖ ≤ κ * C := fun y hy ↦ by
        refine opNorm_le_bound _ (by positivity) fun L ↦ ?_
        rw [show ℳ y L = (ℒ y).comp (L.comp (ψ' y)) from mkCompOp_apply _ _ _]
        calc
          ‖(ℒ y).comp (L.comp (ψ' y))‖ ≤ ‖ℒ y‖ * ‖L.comp (ψ' y)‖ := opNorm_comp_le _ _
          _ ≤ ‖ℒ y‖ * (‖L‖ * ‖ψ' y‖) := by gcongr; exact opNorm_comp_le _ _
          _ ≤ κ * (‖L‖ * C) := by
            gcongr
            · exact hℒ_bound y hy
            · exact hψ'b y hy
          _ = κ * C * ‖L‖ := by ring
      have hκC_next : (κ * C) * C ^ (m + 1) < 1 := by
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hκC
      exact ih (κ := κ * C) (by positivity) hκC_next hψ_le
        (fun _ ↦ hψ_bound (Nat.succ_pos _)) hb_cd hℳ_cd hℳ_bound hv'c
        (fun y hy ↦ by simpa only [b, ℳ, flipEvalCLM_apply, mkCompOp_apply] using hv'_fix y hy)

end AffineFiberContraction

/-! ### Nonlinear $C^k$ Composition Fixed-Point Regularity -/

section NonlinearFiberContraction

universe u

variable {E P G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Higher-order $C^k$ nonlinear composition fixed-point theorem**: if `u : E → G` is continuous
on compact `K = closure U` (`U` open), maps `K` into `closedBall 0 R`, and solves
`u y = F (p y, u (ψ y))` on `K`, where:
- `ψ : (K, U) → (K, U)` has `ContDiffExtOn K U k ψ` with `‖fderiv ℝ ψ y‖ ≤ C` on `U` (`1 ≤ C`),
- `p : E → P` has `ContDiffExtOn K U k p`,
- `F : P × G → G` is `ContDiffOn ℝ k F W` on an open `W ⊇ (p '' K) ×ˢ closedBall 0 R`,
- `F` maps `(p '' K) ×ˢ closedBall 0 R` into `closedBall 0 R`, and
- for `1 ≤ k`, the partial derivative `D₂F` satisfies `‖D₂F (p y, z)‖ ≤ κ` on `K × closedBall 0 R`
  with `κ * C ^ k < 1`,
then `ContDiffExtOn K U k u` (and in particular `ContDiffOn ℝ k u U`). -/
theorem contDiffExtOn_compFixedPoint
    {U : Set E} {W : Set (P × G)} {ψ : E → E} {p : E → P} {F : P × G → G} {u : E → G}
    {R C κ : ℝ} {k : ℕ}
    (hU : IsOpen U) (hK : IsCompact (closure U))
    (hW : IsOpen W) (hW_sub : (p '' closure U) ×ˢ closedBall (0 : G) R ⊆ W)
    (hR : 0 ≤ R) (hC : 1 ≤ C) (hκ0 : 0 ≤ κ) (hκC : κ * C ^ k < 1)
    (hψU : MapsTo ψ U U)
    (hψ_cd : ContDiffExtOn (closure U) U k ψ)
    (hψ_bound : 1 ≤ k → ∀ y ∈ U, ‖fderiv ℝ ψ y‖ ≤ C)
    (hp_cd : ContDiffExtOn (closure U) U k p)
    (hF_cd : ContDiffOn ℝ k F W)
    (hF_maps : ∀ y ∈ closure U, ∀ z ∈ closedBall (0 : G) R, F (p y, z) ∈ closedBall (0 : G) R)
    (hD₂F_bound : 1 ≤ k → ∀ y ∈ closure U, ∀ z ∈ closedBall (0 : G) R,
      ‖(fderiv ℝ F (p y, z)).comp (inr ℝ P G)‖ ≤ κ)
    (hu_cont : ContinuousOn u (closure U))
    (hu_mem : ∀ y ∈ closure U, u y ∈ closedBall (0 : G) R)
    (hu_fix : ∀ y ∈ closure U, u y = F (p y, u (ψ y))) :
    ContDiffExtOn (closure U) U k u := by
  let K : Set E := closure U
  cases k with
  | zero => exact hu_cont
  | succ k =>
    have hψ_le_all : ∀ j ≤ k, ContDiffExtOn K U j ψ :=
      fun _ hj ↦ hψ_cd.of_le (Nat.le_trans hj (Nat.le_succ k))
    have hp_le_all : ∀ j ≤ k, ContDiffExtOn K U j p :=
      fun _ hj ↦ hp_cd.of_le (Nat.le_trans hj (Nat.le_succ k))
    have hψK : MapsTo ψ K K := mapsTo_closure_of_continuousOn hψU hψ_cd.continuousOn
    obtain ⟨hψc, ψ', hψ_d, hψ'k⟩ := hψ_cd
    obtain ⟨hpc, p', hp_d, hp'k⟩ := hp_cd
    have hψ'b : ∀ y ∈ K, ‖ψ' y‖ ≤ C :=
      norm_le_on_closure hψ'k.continuousOn fun y hy ↦ by
        rw [← (hψ_d y hy).fderiv]
        exact hψ_bound (Nat.succ_pos k) y hy
    have hCk_ge : 1 ≤ C ^ k := one_le_pow₀ hC
    have hκC1 : κ * C < 1 := by
      have hle : C ≤ C ^ (k + 1) := by
        calc
          C = C * 1 := (mul_one C).symm
          _ ≤ C * C ^ k := by gcongr
          _ = C ^ (k + 1) := by ring
      nlinarith
    have hκ1 : κ < 1 := by nlinarith
    have hFcd := (contDiffOn_succ_iff_fderiv_of_isOpen hW).mp (by simpa using hF_cd)
    let D₁F : P × G → (P →L[ℝ] G) := fun q ↦ (fderiv ℝ F q).comp (inl ℝ P G)
    let D₂F : P × G → (G →L[ℝ] G) := fun q ↦ (fderiv ℝ F q).comp (inr ℝ P G)
    have hD₁F_cd : ContDiffOn ℝ k D₁F W :=
      ((ContinuousLinearMap.compL ℝ P (P × G) G).flip (inl ℝ P G)).contDiff.comp_contDiffOn
        (by simpa using hFcd.2.2)
    have hD₂F_cd : ContDiffOn ℝ k D₂F W :=
      ((ContinuousLinearMap.compL ℝ G (P × G) G).flip (inr ℝ P G)).contDiff.comp_contDiffOn
        (by simpa using hFcd.2.2)
    have hF_hasFDeriv : ∀ q ∈ W, HasFDerivAt F (fderiv ℝ F q) q := fun q hq ↦
      ((hFcd.1 q hq).differentiableAt (hW.mem_nhds hq)).hasFDerivAt
    have hD₂F_b : ∀ y ∈ K, ∀ z ∈ closedBall (0 : G) R, ‖D₂F (p y, z)‖ ≤ κ :=
      hD₂F_bound (Nat.succ_pos k)
    have hF_lip : ∀ y ∈ K, ∀ z₁ ∈ closedBall (0 : G) R, ∀ z₂ ∈ closedBall (0 : G) R,
        ‖F (p y, z₁) - F (p y, z₂)‖ ≤ κ * ‖z₁ - z₂‖ := by
      intro y hy z₁ hz₁ z₂ hz₂
      have hconv : Convex ℝ (closedBall (0 : G) R) := convex_closedBall 0 R
      have hdiff : ∀ z ∈ closedBall (0 : G) R,
          HasFDerivWithinAt (fun w : G ↦ F (p y, w)) (D₂F (p y, z)) (closedBall (0 : G) R) z := by
        intro z hz
        have hpair : HasFDerivAt (fun w : G ↦ (p y, w)) (inr ℝ P G) z :=
          (hasFDerivAt_const (p y) z).prodMk (hasFDerivAt_id z)
        exact ((hF_hasFDeriv (p y, z) (hW_sub ⟨⟨y, hy, rfl⟩, hz⟩)).comp z hpair).hasFDerivWithinAt
      exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff
        (fun z hz ↦ hD₂F_b y hy z hz) hz₂ hz₁
    have hstep1 : ∃ u' : E → (E →L[ℝ] G),
        ContinuousOn u' K ∧
        (∀ y ∈ U, HasFDerivAt u (u' y) y) ∧
        ∀ y ∈ K, u' y = (D₁F (p y, u (ψ y))).comp (p' y) +
          (D₂F (p y, u (ψ y))).comp ((u' (ψ y)).comp (ψ' y)) := by
      rcases K.eq_empty_or_nonempty with hKe | hKne
      · refine ⟨fun _ ↦ 0, continuousOn_const,
          fun y hy ↦ absurd (subset_closure hy) (by simp [K, hKe]),
          fun y hy ↦ absurd hy (by simp [hKe])⟩
      let a₁ : E → (E →L[ℝ] G) := fun y ↦ (D₁F (p y, u (ψ y))).comp (p' y)
      let ℳ₁ : E → ((E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G)) :=
        fun y ↦ mkCompOp E G (D₂F (p y, u (ψ y))) (ψ' y)
      have hpu_maps : MapsTo (fun y ↦ (p y, u (ψ y))) K W := fun y hy ↦
        hW_sub ⟨⟨y, hy, rfl⟩, hu_mem (ψ y) (hψK hy)⟩
      have hpu_cont : ContinuousOn (fun y ↦ (p y, u (ψ y))) K :=
        hpc.prodMk (hu_cont.comp hψc hψK)
      have ha₁c : ContinuousOn a₁ K :=
        (ContinuousLinearMap.compL ℝ E P G).isBoundedBilinearMap.continuous.comp_continuousOn
          ((hD₁F_cd.continuousOn.comp hpu_cont hpu_maps).prodMk hp'k.continuousOn)
      have hℳ₁c : ContinuousOn ℳ₁ K :=
        (mkCompOp E G).isBoundedBilinearMap.continuous.comp_continuousOn
          ((hD₂F_cd.continuousOn.comp hpu_cont hpu_maps).prodMk hψ'k.continuousOn)
      have hℳ₁b : ∀ y ∈ K, ‖ℳ₁ y‖ ≤ κ * C := fun y hy ↦ by
        refine opNorm_le_bound _ (by positivity) fun L ↦ ?_
        rw [show ℳ₁ y L = (D₂F (p y, u (ψ y))).comp (L.comp (ψ' y)) from mkCompOp_apply _ _ _]
        calc
          ‖(D₂F (p y, u (ψ y))).comp (L.comp (ψ' y))‖
              ≤ ‖D₂F (p y, u (ψ y))‖ * ‖L.comp (ψ' y)‖ := opNorm_comp_le _ _
          _ ≤ ‖D₂F (p y, u (ψ y))‖ * (‖L‖ * ‖ψ' y‖) := by gcongr; exact opNorm_comp_le _ _
          _ ≤ κ * (‖L‖ * C) := by
            gcongr
            · exact hD₂F_b y hy (u (ψ y)) (hu_mem (ψ y) (hψK hy))
            · exact hψ'b y hy
          _ = κ * C * ‖L‖ := by ring
      obtain ⟨u', hu'c, hu'_fix, -⟩ :=
        exists_unique_affine_continuous_fixedPoint hK (by positivity) hκC1 hψK hψc ha₁c hℳ₁c hℳ₁b
      let w : ℕ → E → G := Nat.rec (fun _ ↦ 0) (fun _ prev y ↦ F (p y, prev (ψ y)))
      let L : ℕ → E → (E →L[ℝ] G) :=
        Nat.rec (fun _ ↦ 0) (fun n prev y ↦
          (D₁F (p y, w n (ψ y))).comp (p' y) +
            (D₂F (p y, w n (ψ y))).comp ((prev (ψ y)).comp (ψ' y)))
      have hw_mem : ∀ n, ∀ y ∈ K, w n y ∈ closedBall (0 : G) R := by
        intro n
        induction n with
        | zero => intro y _; exact mem_closedBall_self hR
        | succ n ih => intro y hy; exact hF_maps y hy (w n (ψ y)) (ih (ψ y) (hψK hy))
      have hw_cont : ∀ n, ContinuousOn (w n) K := by
        intro n
        induction n with
        | zero => exact continuousOn_const
        | succ n ih =>
          refine hF_cd.continuousOn.comp (hpc.prodMk (ih.comp hψc hψK)) fun y hy ↦ ?_
          exact hW_sub ⟨⟨y, hy, rfl⟩, hw_mem n (ψ y) (hψK hy)⟩
      have hw_deriv : ∀ n, ∀ y ∈ U, HasFDerivAt (w n) (L n y) y := by
        intro n
        induction n with
        | zero => intro y _; exact hasFDerivAt_const 0 y
        | succ n ih =>
          intro y hy
          have hqW : (p y, w n (ψ y)) ∈ W :=
            hW_sub ⟨⟨y, subset_closure hy, rfl⟩, hw_mem n (ψ y) (hψK (subset_closure hy))⟩
          have hcomp_w : HasFDerivAt (fun z ↦ w n (ψ z)) ((L n (ψ y)).comp (ψ' y)) y :=
            (ih (ψ y) (hψU hy)).comp y (hψ_d y hy)
          have htot : HasFDerivAt (w (n + 1))
              ((fderiv ℝ F (p y, w n (ψ y))).comp ((p' y).prod ((L n (ψ y)).comp (ψ' y)))) y := by
            simpa [w, Function.comp_def] using
              (hF_hasFDeriv (p y, w n (ψ y)) hqW).comp y ((hp_d y hy).prodMk hcomp_w)
          have hLeq : L (n + 1) y =
              (fderiv ℝ F (p y, w n (ψ y))).comp ((p' y).prod ((L n (ψ y)).comp (ψ' y))) := by
            ext x
            have hsplit : (p' y x, L n (ψ y) (ψ' y x)) =
                inl ℝ P G (p' y x) + inr ℝ P G (L n (ψ y) (ψ' y x)) := by
              ext <;> simp
            change D₁F (p y, w n (ψ y)) (p' y x) + D₂F (p y, w n (ψ y)) (L n (ψ y) (ψ' y x)) =
              fderiv ℝ F (p y, w n (ψ y)) (p' y x, L n (ψ y) (ψ' y x))
            rw [hsplit, map_add]
            rfl
          rw [hLeq]
          exact htot
      have hw_diff : ∀ n, ∀ y ∈ K, ‖w n y - u y‖ ≤ κ ^ n * R := by
        intro n
        induction n with
        | zero =>
          intro y hy
          have h := mem_closedBall_zero_iff.mp (hu_mem y hy)
          simpa [w] using h
        | succ n ih =>
          intro y hy
          change ‖F (p y, w n (ψ y)) - u y‖ ≤ κ ^ (n + 1) * R
          rw [hu_fix y hy]
          calc
            ‖F (p y, w n (ψ y)) - F (p y, u (ψ y))‖
                ≤ κ * ‖w n (ψ y) - u (ψ y)‖ :=
              hF_lip y hy (w n (ψ y)) (hw_mem n (ψ y) (hψK hy))
                (u (ψ y)) (hu_mem (ψ y) (hψK hy))
            _ ≤ κ * (κ ^ n * R) := by gcongr; exact ih (ψ y) (hψK hy)
            _ = κ ^ (n + 1) * R := by ring
      obtain ⟨yp, -, hyp⟩ :=
        hK.exists_isMaxOn hKne (continuous_norm.comp_continuousOn hp'k.continuousOn)
      let Mp : ℝ := ‖p' yp‖
      have hMp : 0 ≤ Mp := norm_nonneg _
      have hp'b : ∀ y ∈ K, ‖p' y‖ ≤ Mp := fun y hy ↦ hyp hy
      obtain ⟨yu, -, hyu⟩ := hK.exists_isMaxOn hKne (continuous_norm.comp_continuousOn hu'c)
      let Mu : ℝ := ‖u' yu‖
      have hMu : 0 ≤ Mu := norm_nonneg _
      have hu'b : ∀ y ∈ K, ‖u' y‖ ≤ Mu := fun y hy ↦ hyu hy
      let S : Set (P × G) := (p '' K) ×ˢ closedBall (0 : G) R
      have hS_comp : IsCompact S := (hK.image_of_continuousOn hpc).prod (isCompact_closedBall 0 R)
      have hD₁_uc : UniformContinuousOn D₁F S :=
        hS_comp.uniformContinuousOn_of_continuous (hD₁F_cd.continuousOn.mono hW_sub)
      have hD₂_uc : UniformContinuousOn D₂F S :=
        hS_comp.uniformContinuousOn_of_continuous (hD₂F_cd.continuousOn.mono hW_sub)
      have hL_cont : ∀ n, ContinuousOn (L n) K := by
        intro n
        induction n with
        | zero => exact continuousOn_const
        | succ n ih =>
          have hpw_c : ContinuousOn (fun y ↦ (p y, w n (ψ y))) K :=
            hpc.prodMk ((hw_cont n).comp hψc hψK)
          have hpw_m : MapsTo (fun y ↦ (p y, w n (ψ y))) K W := fun y hy ↦
            hW_sub ⟨⟨y, hy, rfl⟩, hw_mem n (ψ y) (hψK hy)⟩
          exact ((ContinuousLinearMap.compL ℝ E P G).isBoundedBilinearMap.continuous
            |>.comp_continuousOn
              ((hD₁F_cd.continuousOn.comp hpw_c hpw_m).prodMk hp'k.continuousOn)).add
            ((mkCompOp E G).isBoundedBilinearMap.continuous.comp_continuousOn
              ((hD₂F_cd.continuousOn.comp hpw_c hpw_m).prodMk hψ'k.continuousOn) |> fun hmc ↦
              (ContinuousLinearMap.id ℝ
                ((E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G))).isBoundedBilinearMap.continuous.comp_continuousOn
                (hmc.prodMk (ih.comp hψc hψK)))
      let e : ℕ → ℝ := fun n ↦ sSup ((fun y ↦ ‖L n y - u' y‖) '' K)
      have he_bdd : ∀ n, BddAbove ((fun y ↦ ‖L n y - u' y‖) '' K) := fun n ↦
        (hK.image_of_continuousOn
          (continuous_norm.comp_continuousOn ((hL_cont n).sub hu'c))).bddAbove
      have he_le : ∀ n, ∀ y ∈ K, ‖L n y - u' y‖ ≤ e n := fun n y hy ↦
        le_csSup (he_bdd n) ⟨y, hy, rfl⟩
      have he_nn : ∀ n, 0 ≤ e n := fun n ↦ by
        obtain ⟨y₀, hy₀⟩ := hKne
        exact (norm_nonneg _).trans (he_le n y₀ hy₀)
      let err : ℕ → E → ℝ := fun n y ↦
        ‖D₁F (p y, w n (ψ y)) - D₁F (p y, u (ψ y))‖ * Mp +
          ‖D₂F (p y, w n (ψ y)) - D₂F (p y, u (ψ y))‖ * (Mu * C)
      have herr_cont : ∀ n, ContinuousOn (err n) K := fun n ↦ by
        have hpw_c : ContinuousOn (fun y ↦ (p y, w n (ψ y))) K :=
          hpc.prodMk ((hw_cont n).comp hψc hψK)
        have hpw_m : MapsTo (fun y ↦ (p y, w n (ψ y))) K W := fun y hy ↦
          hW_sub ⟨⟨y, hy, rfl⟩, hw_mem n (ψ y) (hψK hy)⟩
        exact ((continuous_norm.comp_continuousOn
          ((hD₁F_cd.continuousOn.comp hpw_c hpw_m).sub
            (hD₁F_cd.continuousOn.comp hpu_cont hpu_maps))).mul continuousOn_const).add
          ((continuous_norm.comp_continuousOn
            ((hD₂F_cd.continuousOn.comp hpw_c hpw_m).sub
              (hD₂F_cd.continuousOn.comp hpu_cont hpu_maps))).mul continuousOn_const)
      let δ : ℕ → ℝ := fun n ↦ sSup ((err n) '' K)
      have hδ_bdd : ∀ n, BddAbove ((err n) '' K) := fun n ↦
        (hK.image_of_continuousOn (herr_cont n)).bddAbove
      have hδ_le : ∀ n, ∀ y ∈ K, err n y ≤ δ n := fun n y hy ↦
        le_csSup (hδ_bdd n) ⟨y, hy, rfl⟩
      have hδ_nn : ∀ n, 0 ≤ δ n := fun n ↦ by
        obtain ⟨y₀, hy₀⟩ := hKne
        have h0 : 0 ≤ err n y₀ := by dsimp [err]; positivity
        exact h0.trans (hδ_le n y₀ hy₀)
      have he_rec : ∀ n, e (n + 1) ≤ δ n + (κ * C) * e n := fun n ↦ by
        refine csSup_le (hKne.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hfix : u' y = (D₁F (p y, u (ψ y))).comp (p' y) +
            (D₂F (p y, u (ψ y))).comp ((u' (ψ y)).comp (ψ' y)) := by
          simpa only [a₁, ℳ₁, mkCompOp_apply] using hu'_fix y hy
        change ‖((D₁F (p y, w n (ψ y))).comp (p' y) +
          (D₂F (p y, w n (ψ y))).comp ((L n (ψ y)).comp (ψ' y))) - u' y‖ ≤ _
        rw [hfix]
        have hdecomp :
            ((D₁F (p y, w n (ψ y))).comp (p' y) +
              (D₂F (p y, w n (ψ y))).comp ((L n (ψ y)).comp (ψ' y))) -
            ((D₁F (p y, u (ψ y))).comp (p' y) +
              (D₂F (p y, u (ψ y))).comp ((u' (ψ y)).comp (ψ' y))) =
            ((D₁F (p y, w n (ψ y)) - D₁F (p y, u (ψ y))).comp (p' y) +
              (D₂F (p y, w n (ψ y)) - D₂F (p y, u (ψ y))).comp ((u' (ψ y)).comp (ψ' y))) +
            (D₂F (p y, w n (ψ y))).comp (((L n (ψ y) - u' (ψ y))).comp (ψ' y)) := by
          ext x
          simp only [add_apply, sub_apply, comp_apply, map_sub]
          abel
        rw [hdecomp]
        have h1 : ‖(D₁F (p y, w n (ψ y)) - D₁F (p y, u (ψ y))).comp (p' y)‖ ≤
            ‖D₁F (p y, w n (ψ y)) - D₁F (p y, u (ψ y))‖ * Mp :=
          (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (hp'b y hy) (norm_nonneg _))
        have h2 : ‖(D₂F (p y, w n (ψ y)) - D₂F (p y, u (ψ y))).comp
            ((u' (ψ y)).comp (ψ' y))‖ ≤
            ‖D₂F (p y, w n (ψ y)) - D₂F (p y, u (ψ y))‖ * (Mu * C) := by
          calc
            _ ≤ ‖D₂F (p y, w n (ψ y)) - D₂F (p y, u (ψ y))‖ * ‖(u' (ψ y)).comp (ψ' y)‖ :=
              opNorm_comp_le _ _
            _ ≤ ‖D₂F (p y, w n (ψ y)) - D₂F (p y, u (ψ y))‖ * (‖u' (ψ y)‖ * ‖ψ' y‖) := by
              gcongr; exact opNorm_comp_le _ _
            _ ≤ ‖D₂F (p y, w n (ψ y)) - D₂F (p y, u (ψ y))‖ * (Mu * C) := by
              gcongr
              · exact hu'b (ψ y) (hψK hy)
              · exact hψ'b y hy
        have h3 : ‖(D₂F (p y, w n (ψ y))).comp (((L n (ψ y) - u' (ψ y))).comp (ψ' y))‖ ≤
            (κ * C) * e n := by
          have hmul1 : ‖L n (ψ y) - u' (ψ y)‖ * ‖ψ' y‖ ≤ e n * C :=
            mul_le_mul (he_le n (ψ y) (hψK hy)) (hψ'b y hy) (norm_nonneg _) (he_nn n)
          calc
            _ ≤ ‖D₂F (p y, w n (ψ y))‖ * ‖((L n (ψ y) - u' (ψ y))).comp (ψ' y)‖ :=
              opNorm_comp_le _ _
            _ ≤ ‖D₂F (p y, w n (ψ y))‖ * (‖L n (ψ y) - u' (ψ y)‖ * ‖ψ' y‖) := by
              gcongr; exact opNorm_comp_le _ _
            _ ≤ κ * (e n * C) :=
              mul_le_mul (hD₂F_b y hy (w n (ψ y)) (hw_mem n (ψ y) (hψK hy))) hmul1
                (by positivity) hκ0
            _ = (κ * C) * e n := by ring
        have h12 : ‖(D₁F (p y, w n (ψ y)) - D₁F (p y, u (ψ y))).comp (p' y) +
            (D₂F (p y, w n (ψ y)) - D₂F (p y, u (ψ y))).comp ((u' (ψ y)).comp (ψ' y))‖ ≤ δ n :=
          ((norm_add_le _ _).trans (add_le_add h1 h2)).trans (hδ_le n y hy)
        exact (norm_add_le _ _).trans (add_le_add h12 h3)
      have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hε1 : 0 < ε / (2 * (Mp + 1)) := by positivity
        have hε2 : 0 < ε / (2 * (Mu * C + 1)) := by positivity
        obtain ⟨η₁, hη₁, hD₁_η⟩ :=
          Metric.uniformContinuousOn_iff.mp hD₁_uc (ε / (2 * (Mp + 1))) hε1
        obtain ⟨η₂, hη₂, hD₂_η⟩ :=
          Metric.uniformContinuousOn_iff.mp hD₂_uc (ε / (2 * (Mu * C + 1))) hε2
        let η : ℝ := min η₁ η₂
        have hη : 0 < η := lt_min hη₁ hη₂
        have hpow : Tendsto (fun n : ℕ ↦ κ ^ n * R) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const R
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) η hη
        refine ⟨N, fun n hn ↦ ?_⟩
        have hkn : κ ^ n * R < η := by
          have h := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hκ0 _) hR)] at h
          exact h
        have hδ_lt : δ n ≤ ε * ((Mp / (2 * (Mp + 1))) + (Mu * C / (2 * (Mu * C + 1)))) := by
          refine csSup_le (hKne.image _) ?_
          rintro _ ⟨y, hy, rfl⟩
          have hq₁S : (p y, w n (ψ y)) ∈ S := ⟨⟨y, hy, rfl⟩, hw_mem n (ψ y) (hψK hy)⟩
          have hq₂S : (p y, u (ψ y)) ∈ S := ⟨⟨y, hy, rfl⟩, hu_mem (ψ y) (hψK hy)⟩
          have hdist : dist (p y, w n (ψ y)) (p y, u (ψ y)) < η := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
            exact (hw_diff n (ψ y) (hψK hy)).trans_lt hkn
          have hd1 : ‖D₁F (p y, w n (ψ y)) - D₁F (p y, u (ψ y))‖ < ε / (2 * (Mp + 1)) := by
            rw [← dist_eq_norm]
            exact hD₁_η _ hq₁S _ hq₂S (hdist.trans_le (min_le_left _ _))
          have hd2 : ‖D₂F (p y, w n (ψ y)) - D₂F (p y, u (ψ y))‖ < ε / (2 * (Mu * C + 1)) := by
            rw [← dist_eq_norm]
            exact hD₂_η _ hq₁S _ hq₂S (hdist.trans_le (min_le_right _ _))
          have hm1 : ‖D₁F (p y, w n (ψ y)) - D₁F (p y, u (ψ y))‖ * Mp ≤
              ε * (Mp / (2 * (Mp + 1))) := by
            have h := mul_le_mul_of_nonneg_right hd1.le hMp
            calc
              _ ≤ ε / (2 * (Mp + 1)) * Mp := h
              _ = ε * (Mp / (2 * (Mp + 1))) := by ring
          have hm2 : ‖D₂F (p y, w n (ψ y)) - D₂F (p y, u (ψ y))‖ * (Mu * C) ≤
              ε * (Mu * C / (2 * (Mu * C + 1))) := by
            have h := mul_le_mul_of_nonneg_right hd2.le (by positivity : 0 ≤ Mu * C)
            calc
              _ ≤ ε / (2 * (Mu * C + 1)) * (Mu * C) := h
              _ = ε * (Mu * C / (2 * (Mu * C + 1))) := by ring
          dsimp [err]
          linarith
        have hfrac1 : Mp / (2 * (Mp + 1)) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hfrac2 : Mu * C / (2 * (Mu * C + 1)) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hδ_strict : δ n < ε := by
          have hsum : Mp / (2 * (Mp + 1)) + Mu * C / (2 * (Mu * C + 1)) < 1 := by linarith
          have hmul : ε * (Mp / (2 * (Mp + 1)) + Mu * C / (2 * (Mu * C + 1))) < ε * 1 :=
            mul_lt_mul_of_pos_left hsum hε
          linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nn n)]
        exact hδ_strict
      have he_tendsto : Tendsto e atTop (𝓝 0) :=
        tendsto_zero_of_le_add_mul he_nn (by positivity) hκC1 he_rec hδ_tendsto
      have hL_unif : TendstoUniformlyOn L u' atTop U := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp he_tendsto) ε hε
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn y hy ↦ ?_⟩
        have hlt : e n < ε := by
          have h := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (he_nn n)] at h
          exact h
        rw [dist_comm, dist_eq_norm]
        exact (he_le n y (subset_closure hy)).trans_lt hlt
      have hw_pt : ∀ y ∈ U, Tendsto (fun n ↦ w n y) atTop (𝓝 (u y)) := by
        intro y hy
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hpow : Tendsto (fun n : ℕ ↦ κ ^ n * R) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const R
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hlt : κ ^ n * R < ε := by
          have h := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hκ0 _) hR)] at h
          exact h
        rw [dist_eq_norm]
        exact (hw_diff n y (subset_closure hy)).trans_lt hlt
      refine ⟨u', hu'c, fun y hy ↦ hasFDerivAt_of_tendstoUniformlyOn hU hL_unif hw_deriv hw_pt hy,
        fun y hy ↦ ?_⟩
      simpa only [a₁, ℳ₁, mkCompOp_apply] using hu'_fix y hy
    obtain ⟨u', hu'c, hu'_d, hu'_fix⟩ := hstep1
    have hboot : ∀ m : ℕ, m ≤ k + 1 → ContDiffExtOn K U m u := by
      intro m
      induction m with
      | zero => intro _; exact hu_cont
      | succ m ihm =>
        intro hm
        refine ⟨hu_cont, u', hu'_d, ?_⟩
        cases m with
        | zero => exact hu'c
        | succ j =>
          have hj_le : j + 1 ≤ k := Nat.le_of_succ_le_succ hm
          have hu_j : ContDiffExtOn K U (j + 1) u := ihm (Nat.le_trans hj_le (Nat.le_succ k))
          have hψ_j : ContDiffExtOn K U (j + 1) ψ := hψ_le_all (j + 1) hj_le
          have hp_j : ContDiffExtOn K U (j + 1) p := hp_le_all (j + 1) hj_le
          have hpu_j : ContDiffExtOn K U (j + 1) (fun y ↦ (p y, u (ψ y))) :=
            hp_j.prodMk (hψ_j.comp_self hψK hψU hu_j)
          have hpu_maps : MapsTo (fun y ↦ (p y, u (ψ y))) K W := fun y hy ↦
            hW_sub ⟨⟨y, hy, rfl⟩, hu_mem (ψ y) (hψK hy)⟩
          have hD₁_j : ContDiffExtOn K U (j + 1) (fun y ↦ D₁F (p y, u (ψ y))) :=
            comp_contDiffExtOn hW hpu_maps subset_closure
              (hD₁F_cd.of_le (by exact_mod_cast hj_le)) hpu_j
          have hD₂_j : ContDiffExtOn K U (j + 1) (fun y ↦ D₂F (p y, u (ψ y))) :=
            comp_contDiffExtOn hW hpu_maps subset_closure
              (hD₂F_cd.of_le (by exact_mod_cast hj_le)) hpu_j
          let a₁ : E → (E →L[ℝ] G) := fun y ↦ (D₁F (p y, u (ψ y))).comp (p' y)
          let ℳ₁ : E → ((E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G)) :=
            fun y ↦ mkCompOp E G (D₂F (p y, u (ψ y))) (ψ' y)
          have ha₁_j : ContDiffExtOn K U (j + 1) a₁ :=
            hD₁_j.clm_comp (hp'k.of_le hj_le)
          have hℳ₁_j : ContDiffExtOn K U (j + 1) ℳ₁ :=
            ContDiffExtOn.bilinear_apply (mkCompOp E G) hD₂_j (hψ'k.of_le hj_le)
          have hℳ₁_b : ∀ y ∈ K, ‖ℳ₁ y‖ ≤ κ * C := fun y hy ↦ by
            refine opNorm_le_bound _ (by positivity) fun L ↦ ?_
            rw [show ℳ₁ y L = (D₂F (p y, u (ψ y))).comp (L.comp (ψ' y)) from mkCompOp_apply _ _ _]
            calc
              ‖(D₂F (p y, u (ψ y))).comp (L.comp (ψ' y))‖
                  ≤ ‖D₂F (p y, u (ψ y))‖ * ‖L.comp (ψ' y)‖ := opNorm_comp_le _ _
              _ ≤ ‖D₂F (p y, u (ψ y))‖ * (‖L‖ * ‖ψ' y‖) := by gcongr; exact opNorm_comp_le _ _
              _ ≤ κ * (‖L‖ * C) := by
                gcongr
                · exact hD₂F_b y hy (u (ψ y)) (hu_mem (ψ y) (hψK hy))
                · exact hψ'b y hy
              _ = κ * C * ‖L‖ := by ring
          have hκC_j : (κ * C) * C ^ (j + 1) < 1 := by
            have hpow_le : C ^ (j + 1 + 1) ≤ C ^ (k + 1) :=
              pow_le_pow_right₀ hC (Nat.add_le_add_right hj_le 1)
            have heq : (κ * C) * C ^ (j + 1) = κ * C ^ (j + 1 + 1) := by ring
            rw [heq]
            exact (mul_le_mul_of_nonneg_left hpow_le hκ0).trans_lt hκC
          exact contDiffExtOn_affineFixedPoint hU hK hC (by positivity) hκC_j hψU hψ_j
            (fun _ ↦ hψ_bound (Nat.succ_pos k)) ha₁_j hℳ₁_j hℳ₁_b hu'c
            (fun y hy ↦ by simpa only [a₁, ℳ₁, mkCompOp_apply] using hu'_fix y hy)
    exact hboot (k + 1) le_rfl

end NonlinearFiberContraction

end PaperLib.Dynamics
