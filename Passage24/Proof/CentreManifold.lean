module

public import Passage24.Proof.SeeleyAndCentre
public import PaperLib.Dynamics.Flow.Fenichel.FiberContraction

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Adapted norms, global `C^r` invariant graph theorem, and local centre manifold

Module 2 of the proof of `Passage24.theorem_2_4`:
1. Single-field adapted-norm wrapper `AdaptedSpace` turning `‖T^N‖ ≤ lam^N` into `‖T_ad‖ ≤ lam`,
   plus Jordan-block rescaling `scaleThree` / `shear_three_rescaled_norm` on `Three`.
2. `ContDiffBounded` and `ContDiffDerivBounded` calculus on Banach spaces (closed under
   arithmetic, products, bilinear maps, composition, CLM inversion, and diffeomorphism inverses).
3. Two-map fixed-base fiber contraction bootstrap (`contDiffBounded_of_twoMap_affineFixedPoint`
   and `contDiffBounded_of_twoMap_compFixedPoint`).
4. Global `C^r` invariant graph theorem (`exists_global_invariant_graph`) allowing `Subsingleton E_u`.
5. Specialization to Seeley-extended return maps `P̃` (`exists_centre_manifold`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff NNReal

namespace Passage24.Proof

/-! ### Section 1: Adapted-norm wrapper `AdaptedSpace` and `E_c` rescaling -/

/-- Single-field wrapper carrying the finite-sum Lyapunov adapted norm `adaptedNorm T lam N`. -/
structure AdaptedSpace (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) (lam : ℝ) (N : ℕ) where
  val : V

namespace AdaptedSpace

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : V →L[ℝ] V} {lam : ℝ} {N : ℕ}

@[ext] lemma ext {x y : AdaptedSpace V T lam N} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Make `AdaptedSpace` a normed group using `adaptedNorm T lam N`. -/
@[reducible]
def mkNormedAddCommGroup (T : V →L[ℝ] V) {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 0 < N) :
    NormedAddCommGroup (AdaptedSpace V T lam N) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  norm x := adaptedNorm T lam N x.val
  dist x y := adaptedNorm T lam N (x.val - y.val)
  dist_self x := by
    simp only [sub_self, adaptedNorm, map_zero, norm_zero, mul_zero, Finset.sum_const_zero]
  dist_comm x y := by
    have : x.val - y.val = (-1 : ℝ) • (y.val - x.val) := by simp
    rw [this, adaptedNorm_smul T hlam N (-1)]; simp
  dist_triangle x y z := by
    have : x.val - z.val = (x.val - y.val) + (y.val - z.val) := by abel
    rw [this]; exact adaptedNorm_add_le T hlam N _ _
  eq_of_dist_eq_zero := by
    intro x y h
    have hle : ‖x.val - y.val‖ ≤ adaptedNorm T lam N (x.val - y.val) :=
      norm_le_adaptedNorm T hlam hN _
    have h0 : ‖x.val - y.val‖ = 0 := le_antisymm (h ▸ hle) (norm_nonneg _)
    exact ext (sub_eq_zero.mp (norm_eq_zero.mp h0))
  dist_eq x y := by
    have : x.val - y.val = (-1 : ℝ) • (-x.val + y.val) := by
      simp [sub_eq_add_neg, add_comm]
    change adaptedNorm T lam N (x.val - y.val) = adaptedNorm T lam N (-x.val + y.val)
    rw [this, adaptedNorm_smul T hlam N (-1)]; simp

/-- Make `AdaptedSpace` a real normed space using `adaptedNorm T lam N`. -/
@[reducible]
def mkNormedSpace (T : V →L[ℝ] V) {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 0 < N) :
    letI := mkNormedAddCommGroup T hlam hN
    NormedSpace ℝ (AdaptedSpace V T lam N) :=
  letI := mkNormedAddCommGroup T hlam hN
  { smul := fun c x => ⟨c • x.val⟩
    one_smul := fun _ => ext (one_smul ℝ _)
    mul_smul := fun _ _ _ => ext (mul_smul _ _ _)
    smul_zero := fun _ => ext (smul_zero _)
    smul_add := fun _ _ _ => ext (smul_add _ _ _)
    add_smul := fun _ _ _ => ext (add_smul _ _ _)
    zero_smul := fun x => ext (zero_smul ℝ x.val)
    norm_smul_le := fun c x => by
      change adaptedNorm T lam N (c • x.val) ≤ |c| * adaptedNorm T lam N x.val
      exact (adaptedNorm_smul T hlam N c x.val).le }

/-- Continuous linear equivalence between `V` and `AdaptedSpace V T lam N`. -/
def equiv (T : V →L[ℝ] V) {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 0 < N) :
    letI := mkNormedAddCommGroup T hlam hN
    letI := mkNormedSpace T hlam hN
    V ≃L[ℝ] AdaptedSpace V T lam N :=
  letI := mkNormedAddCommGroup T hlam hN
  letI := mkNormedSpace T hlam hN
  let C : ℝ := ∑ k ∈ Finset.range N, lam⁻¹ ^ k * ‖T ^ k‖
  let toF : V →L[ℝ] AdaptedSpace V T lam N :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨x⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      C
      (fun x => by
        change adaptedNorm T lam N x ≤ C * ‖x‖
        exact adaptedNorm_le_mul_norm T hlam N x)
  let invF : AdaptedSpace V T lam N →L[ℝ] V :=
    LinearMap.mkContinuous
      { toFun := fun x => x.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun x => by
        change ‖x.val‖ ≤ 1 * adaptedNorm T lam N x.val
        rw [one_mul]; exact norm_le_adaptedNorm T hlam hN x.val)
  ContinuousLinearEquiv.equivOfInverse toF invF (fun _ => rfl) (fun _ => rfl)

/-- Conjugated operator `T_ad` on `AdaptedSpace` with `‖T_ad‖ ≤ lam`. -/
def conjCLM (T : V →L[ℝ] V) {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 0 < N)
    (hpow : ‖T ^ N‖ ≤ lam ^ N) :
    letI := mkNormedAddCommGroup T hlam hN
    letI := mkNormedSpace T hlam hN
    AdaptedSpace V T lam N →L[ℝ] AdaptedSpace V T lam N :=
  letI := mkNormedAddCommGroup T hlam hN
  letI := mkNormedSpace T hlam hN
  LinearMap.mkContinuous
    { toFun := fun x => ⟨T x.val⟩
      map_add' := fun x y => ext (by change T (x.val + y.val) = T x.val + T y.val; exact map_add T x.val y.val)
      map_smul' := fun c x => ext (by change T (c • x.val) = c • T x.val; exact map_smul T c x.val) }
    lam
    (fun x => by
      change adaptedNorm T lam N (T x.val) ≤ lam * adaptedNorm T lam N x.val
      exact adaptedNorm_contraction T hlam hN hpow x.val)

set_option linter.style.haveILetI false in
lemma opNorm_conjCLM_le (T : V →L[ℝ] V) {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 0 < N)
    (hpow : ‖T ^ N‖ ≤ lam ^ N) :
    letI := mkNormedAddCommGroup T hlam hN
    letI := mkNormedSpace T hlam hN
    ‖conjCLM T hlam hN hpow‖ ≤ lam := by
  letI := mkNormedAddCommGroup T hlam hN
  letI := mkNormedSpace T hlam hN
  exact LinearMap.mkContinuous_norm_le _ hlam.le _

end AdaptedSpace

/-- Rescale the third coordinate of `Three = ℝ × ℝ × ℝ` by `s > 0`:
`(x, y, z) ↦ (x, y, s * z)`. -/
def scaleThree (s : ℝ) (hs : 0 < s) : Three ≃L[ℝ] Three :=
  let mkLin : ∀ (t : ℝ), 0 < t → Three →L[ℝ] Three := fun t ht =>
    LinearMap.mkContinuous
      { toFun := fun q => (q.1, q.2.1, t * q.2.2)
        map_add' := fun _ _ => by ext <;> simp [mul_add]
        map_smul' := fun c q => by ext <;> simp [mul_left_comm] }
      (max 1 t)
      (fun q => by
        refine max_le ?_ (max_le ?_ ?_)
        · change |q.1| ≤ max 1 t * ‖q‖
          calc |q.1| ≤ 1 * ‖q‖ := by
                rw [one_mul]; change |q.1| ≤ max |q.1| (max |q.2.1| |q.2.2|); exact le_max_left _ _
            _ ≤ max 1 t * ‖q‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        · change |q.2.1| ≤ max 1 t * ‖q‖
          calc |q.2.1| ≤ 1 * ‖q‖ := by
                rw [one_mul]; change |q.2.1| ≤ max |q.1| (max |q.2.1| |q.2.2|)
                exact (le_max_left _ _).trans (le_max_right _ _)
            _ ≤ max 1 t * ‖q‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        · change |t * q.2.2| ≤ max 1 t * ‖q‖
          rw [abs_mul, abs_of_pos ht]
          calc t * |q.2.2| ≤ max 1 t * ‖q‖ := by
                refine mul_le_mul (le_max_right _ _) ?_ (abs_nonneg _) (by positivity)
                change |q.2.2| ≤ max |q.1| (max |q.2.1| |q.2.2|)
                exact (le_max_right _ _).trans (le_max_right _ _))
  ContinuousLinearEquiv.equivOfInverse (mkLin s hs) (mkLin s⁻¹ (inv_pos.mpr hs))
    (fun q => by
      change (q.1, q.2.1, s⁻¹ * (s * q.2.2)) = q
      rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul])
    (fun q => by
      change (q.1, q.2.1, s * (s⁻¹ * q.2.2)) = q
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul])

/-- Conjugating a shear `(x, y, z) ↦ (x + p.1 * z, y + p.2 * z, z)` by `sc`
yields operator norm `≤ 1 + δ` for both `C` and `C⁻¹`. -/
lemma shear_three_rescaled_norm (p : Plane) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C : Three ≃L[ℝ] Three) (sc : Three ≃L[ℝ] Three),
      (∀ q : Three, sc.symm (C (sc q)) = (q.1 + p.1 * q.2.2, q.2.1 + p.2 * q.2.2, q.2.2)) ∧
      ‖C.toContinuousLinearMap‖ ≤ 1 + δ ∧ ‖C.symm.toContinuousLinearMap‖ ≤ 1 + δ := by
  set s : ℝ := δ / (‖p‖ + 1)
  have hs : 0 < s := by positivity
  let sc := scaleThree s hs
  have hs_mul : s * ‖p‖ ≤ δ := by
    have h1 : ‖p‖ ≤ ‖p‖ + 1 := by linarith
    calc s * ‖p‖ ≤ s * (‖p‖ + 1) := mul_le_mul_of_nonneg_left h1 hs.le
      _ = δ := div_mul_cancel₀ δ (by positivity)
  have hmk : ∀ (a : Plane), ‖a‖ = ‖p‖ →
      ∀ q : Three, ‖(q.1 + s * a.1 * q.2.2, q.2.1 + s * a.2 * q.2.2, q.2.2)‖ ≤ (1 + δ) * ‖q‖ := by
    intro a ha q
    have hq1 : |q.1| ≤ ‖q‖ := le_max_left _ _
    have hq2 : |q.2.1| ≤ ‖q‖ := (le_max_left _ _).trans (le_max_right _ _)
    have hq3 : |q.2.2| ≤ ‖q‖ := (le_max_right _ _).trans (le_max_right _ _)
    have ha1 : |a.1| ≤ ‖p‖ := ha ▸ le_max_left _ _
    have ha2 : |a.2| ≤ ‖p‖ := ha ▸ le_max_right _ _
    refine max_le ?_ (max_le ?_ ?_)
    · change |q.1 + s * a.1 * q.2.2| ≤ (1 + δ) * ‖q‖
      calc |q.1 + s * a.1 * q.2.2| ≤ |q.1| + s * |a.1| * |q.2.2| := by
            have := abs_add_le q.1 (s * a.1 * q.2.2)
            rwa [abs_mul, abs_mul, abs_of_pos hs] at this
        _ ≤ ‖q‖ + s * ‖p‖ * ‖q‖ := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left ha1 hs.le) hq3
              (abs_nonneg _) (by positivity)
            linarith
        _ ≤ (1 + δ) * ‖q‖ := by nlinarith [norm_nonneg q]
    · change |q.2.1 + s * a.2 * q.2.2| ≤ (1 + δ) * ‖q‖
      calc |q.2.1 + s * a.2 * q.2.2| ≤ |q.2.1| + s * |a.2| * |q.2.2| := by
            have := abs_add_le q.2.1 (s * a.2 * q.2.2)
            rwa [abs_mul, abs_mul, abs_of_pos hs] at this
        _ ≤ ‖q‖ + s * ‖p‖ * ‖q‖ := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left ha2 hs.le) hq3
              (abs_nonneg _) (by positivity)
            linarith
        _ ≤ (1 + δ) * ‖q‖ := by nlinarith [norm_nonneg q]
    · change |q.2.2| ≤ (1 + δ) * ‖q‖
      calc |q.2.2| ≤ ‖q‖ := hq3
        _ ≤ (1 + δ) * ‖q‖ := by nlinarith [norm_nonneg q]
  let toF : Three →L[ℝ] Three :=
    LinearMap.mkContinuous
      { toFun := fun q => (q.1 + s * p.1 * q.2.2, q.2.1 + s * p.2 * q.2.2, q.2.2)
        map_add' := fun a b => by ext <;> simp <;> ring
        map_smul' := fun c a => by ext <;> simp <;> ring }
      (1 + δ) (hmk p rfl)
  let invF : Three →L[ℝ] Three :=
    LinearMap.mkContinuous
      { toFun := fun q => (q.1 + s * (-p.1) * q.2.2, q.2.1 + s * (-p.2) * q.2.2, q.2.2)
        map_add' := fun a b => by ext <;> simp <;> ring
        map_smul' := fun c a => by ext <;> simp <;> ring }
      (1 + δ) (hmk (-p) (norm_neg p))
  let C : Three ≃L[ℝ] Three :=
    ContinuousLinearEquiv.equivOfInverse toF invF
      (fun q => by ext <;> simp [toF, invF])
      (fun q => by ext <;> simp [toF, invF])
  refine ⟨C, sc.symm, fun q => ?_,
    LinearMap.mkContinuous_norm_le _ (by positivity) (hmk p rfl),
    LinearMap.mkContinuous_norm_le _ (by positivity) (hmk (-p) (norm_neg p))⟩
  show (q.1 + s * p.1 * (s⁻¹ * q.2.2), q.2.1 + s * p.2 * (s⁻¹ * q.2.2), s * (s⁻¹ * q.2.2)) = _
  ext <;> field_simp [hs.ne']

/-! ### Section 2: `ContDiffBounded` and `ContDiffDerivBounded` calculus -/

/-- `f : E → F` is `C^k` with globally bounded derivatives of all orders `0, …, k`. -/
def ContDiffBounded {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ℕ → (E → F) → Prop
  | 0, f => Continuous f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M
  | k + 1, f => (Continuous f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M) ∧
      Differentiable ℝ f ∧ ContDiffBounded k (fderiv ℝ f)

/-- `ψ : E → F` is `C^k` with globally bounded derivatives of orders `1, …, k` (allowing
linear growth of `ψ` itself, e.g. `C_v` and `C_v⁻¹`). -/
def ContDiffDerivBounded {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ℕ → (E → F) → Prop
  | 0, ψ => Continuous ψ
  | k + 1, ψ => Differentiable ℝ ψ ∧ ContDiffBounded k (fderiv ℝ ψ)

section CDBCalculus

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma ContDiffBounded.continuous {k : ℕ} {f : E → F} (h : ContDiffBounded k f) : Continuous f := by
  cases k with
  | zero => exact h.1
  | succ _ => exact h.1.1

lemma ContDiffBounded.bounded {k : ℕ} {f : E → F} (h : ContDiffBounded k f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  cases k with
  | zero => exact h.2
  | succ _ => exact h.1.2

lemma ContDiffBounded.differentiable {k : ℕ} {f : E → F} (h : ContDiffBounded (k + 1) f) :
    Differentiable ℝ f := h.2.1

lemma ContDiffBounded.fderiv_cdb {k : ℕ} {f : E → F} (h : ContDiffBounded (k + 1) f) :
    ContDiffBounded k (fderiv ℝ f) := h.2.2

lemma ContDiffBounded.of_le {j k : ℕ} {f : E → F} (h : ContDiffBounded k f) (hjk : j ≤ k) :
    ContDiffBounded j f := by
  induction j generalizing k F f with
  | zero => exact ⟨h.continuous, h.bounded⟩
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => exact ⟨h.1, h.2.1, ih h.2.2 (Nat.le_of_succ_le_succ hjk)⟩

lemma ContDiffBounded.contDiff {k : ℕ} {f : E → F} (h : ContDiffBounded k f) :
    ContDiff ℝ k f := by
  induction k generalizing F f with
  | zero => rw [Nat.cast_zero, contDiff_zero]; exact h.continuous
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    exact ⟨h.2.1, by simp, ih h.2.2⟩

lemma ContDiffBounded.toDerivBounded {k : ℕ} {f : E → F} (h : ContDiffBounded k f) :
    ContDiffDerivBounded k f := by
  cases k with
  | zero => exact h.continuous
  | succ _ => exact ⟨h.2.1, h.2.2⟩

lemma ContDiffBounded.of_hasFDerivAt {k : ℕ} {f : E → F} {f' : E → (E →L[ℝ] F)}
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M)
    (hd : ∀ x, HasFDerivAt f (f' x) x)
    (hf' : ContDiffBounded k f') : ContDiffBounded (k + 1) f := by
  have hdiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have heq : fderiv ℝ f = f' := funext fun x => (hd x).fderiv
  exact ⟨⟨hdiff.continuous, hb⟩, hdiff, heq ▸ hf'⟩

lemma ContDiffDerivBounded.continuous {k : ℕ} {ψ : E → F} (h : ContDiffDerivBounded k ψ) :
    Continuous ψ := by
  cases k with
  | zero => exact h
  | succ _ => exact h.1.continuous

lemma ContDiffDerivBounded.of_le {j k : ℕ} {ψ : E → F} (h : ContDiffDerivBounded k ψ)
    (hjk : j ≤ k) : ContDiffDerivBounded j ψ := by
  cases j with
  | zero => exact h.continuous
  | succ j =>
    cases k with
    | zero => omega
    | succ k => exact ⟨h.1, h.2.of_le (Nat.le_of_succ_le_succ hjk)⟩

lemma ContDiffDerivBounded.contDiff {k : ℕ} {ψ : E → F} (h : ContDiffDerivBounded k ψ) :
    ContDiff ℝ k ψ := by
  cases k with
  | zero => rw [Nat.cast_zero, contDiff_zero]; exact h
  | succ k =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    exact ⟨h.1, by simp, h.2.contDiff⟩

lemma ContDiffDerivBounded.lipschitz {k : ℕ} {ψ : E → F} (h : ContDiffDerivBounded (k + 1) ψ) :
    ∃ L : ℝ≥0, LipschitzWith L ψ := by
  obtain ⟨M, hM, hb⟩ := h.2.bounded
  exact ⟨⟨M, hM⟩, lipschitzWith_of_nnNorm_fderiv_le h.1 fun x => by
    change ‖fderiv ℝ ψ x‖ ≤ M; exact hb x⟩

lemma ContDiffBounded.const {k : ℕ} (c : F) : ContDiffBounded k (fun _ : E => c) := by
  induction k generalizing F c with
  | zero => exact ⟨continuous_const, ‖c‖, norm_nonneg c, fun _ => le_rfl⟩
  | succ k ih =>
    exact ContDiffBounded.of_hasFDerivAt ⟨‖c‖, norm_nonneg c, fun _ => le_rfl⟩
      (fun x => hasFDerivAt_const c x) (ih (0 : E →L[ℝ] F))

lemma ContDiffBounded.add {k : ℕ} {f g : E → F}
    (hf : ContDiffBounded k f) (hg : ContDiffBounded k g) :
    ContDiffBounded k (fun x => f x + g x) := by
  induction k generalizing F f g with
  | zero =>
    obtain ⟨Mf, hMf, hfb⟩ := hf.bounded
    obtain ⟨Mg, hMg, hgb⟩ := hg.bounded
    exact ⟨hf.continuous.add hg.continuous, Mf + Mg, by positivity,
      fun x => (norm_add_le _ _).trans (add_le_add (hfb x) (hgb x))⟩
  | succ k ih =>
    obtain ⟨Mf, hMf, hfb⟩ := hf.bounded
    obtain ⟨Mg, hMg, hgb⟩ := hg.bounded
    exact ContDiffBounded.of_hasFDerivAt
      ⟨Mf + Mg, by positivity, fun x => (norm_add_le _ _).trans (add_le_add (hfb x) (hgb x))⟩
      (fun x => (hf.2.1 x).hasFDerivAt.add (hg.2.1 x).hasFDerivAt)
      (ih hf.2.2 hg.2.2)

lemma ContDiffBounded.neg {k : ℕ} {f : E → F} (hf : ContDiffBounded k f) :
    ContDiffBounded k (fun x => -f x) := by
  induction k generalizing F f with
  | zero =>
    obtain ⟨M, hM, hb⟩ := hf.bounded
    exact ⟨hf.continuous.neg, M, hM, fun x => by rw [norm_neg]; exact hb x⟩
  | succ k ih =>
    exact ContDiffBounded.of_hasFDerivAt
      (let ⟨M, hM, hb⟩ := hf.bounded; ⟨M, hM, fun x => by rw [norm_neg]; exact hb x⟩)
      (fun x => (hf.2.1 x).hasFDerivAt.neg)
      (ih hf.2.2)

lemma ContDiffBounded.sub {k : ℕ} {f g : E → F}
    (hf : ContDiffBounded k f) (hg : ContDiffBounded k g) :
    ContDiffBounded k (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma ContDiffBounded.smul_const {k : ℕ} (c : ℝ) {f : E → F} (hf : ContDiffBounded k f) :
    ContDiffBounded k (fun x => c • f x) := by
  induction k generalizing F f with
  | zero =>
    obtain ⟨M, hM, hb⟩ := hf.bounded
    exact ⟨continuous_const.smul hf.continuous, |c| * M, by positivity, fun x => by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)⟩
  | succ k ih =>
    obtain ⟨M, hM, hb⟩ := hf.bounded
    exact ContDiffBounded.of_hasFDerivAt
      ⟨|c| * M, by positivity, fun x => by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)⟩
      (fun x => (hf.2.1 x).hasFDerivAt.const_smul c)
      (ih hf.2.2)

lemma ContDiffBounded.clm_comp_left {k : ℕ} (L : F →L[ℝ] G) {f : E → F}
    (hf : ContDiffBounded k f) : ContDiffBounded k (fun x => L (f x)) := by
  induction k generalizing F G f with
  | zero =>
    obtain ⟨M, hM, hb⟩ := hf.bounded
    exact ⟨L.continuous.comp hf.continuous, ‖L‖ * M, by positivity,
      fun x => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg L))⟩
  | succ k ih =>
    obtain ⟨M, hM, hb⟩ := hf.bounded
    let postL : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] G) := (ContinuousLinearMap.compL ℝ E F G) L
    exact ContDiffBounded.of_hasFDerivAt
      ⟨‖L‖ * M, by positivity,
        fun x => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg L))⟩
      (fun x => L.hasFDerivAt.comp x (hf.2.1 x).hasFDerivAt)
      (ih postL hf.2.2)

lemma ContDiffBounded.prodMk {k : ℕ} {f : E → F} {g : E → G}
    (hf : ContDiffBounded k f) (hg : ContDiffBounded k g) :
    ContDiffBounded k (fun x => (f x, g x)) := by
  induction k generalizing F G f g with
  | zero =>
    obtain ⟨Mf, hMf, hfb⟩ := hf.bounded
    obtain ⟨Mg, hMg, hgb⟩ := hg.bounded
    exact ⟨hf.continuous.prodMk hg.continuous, max Mf Mg, by positivity,
      fun x => max_le ((hfb x).trans (le_max_left _ _)) ((hgb x).trans (le_max_right _ _))⟩
  | succ k ih =>
    obtain ⟨Mf, hMf, hfb⟩ := hf.bounded
    obtain ⟨Mg, hMg, hgb⟩ := hg.bounded
    let pairCLM : (E →L[ℝ] F) × (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] F × G) :=
      LinearMap.mkContinuous
        { toFun := fun p => p.1.prod p.2
          map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
          map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl }
        1
        (fun p => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
          rw [one_mul]; exact max_le
            ((p.1.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg v)))
            ((p.2.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg v))))
    exact ContDiffBounded.of_hasFDerivAt
      ⟨max Mf Mg, by positivity,
        fun x => max_le ((hfb x).trans (le_max_left _ _)) ((hgb x).trans (le_max_right _ _))⟩
      (fun x => (hf.2.1 x).hasFDerivAt.prodMk (hg.2.1 x).hasFDerivAt)
      ((ih hf.2.2 hg.2.2).clm_comp_left pairCLM)

/-- Bilinear application preserves `ContDiffBounded k`. -/
lemma ContDiffBounded.bilinear_apply {k : ℕ} (B : F →L[ℝ] G →L[ℝ] H)
    {f : E → F} {g : E → G} (hf : ContDiffBounded k f) (hg : ContDiffBounded k g) :
    ContDiffBounded k (fun x => B (f x) (g x)) := by
  induction k generalizing F G H f g with
  | zero =>
    obtain ⟨Mf, hMf, hfb⟩ := hf.bounded
    obtain ⟨Mg, hMg, hgb⟩ := hg.bounded
    refine ⟨(B.continuous.comp hf.continuous).clm_apply hg.continuous,
      ‖B‖ * Mf * Mg, by positivity, fun x => ?_⟩
    calc ‖B (f x) (g x)‖ ≤ ‖B (f x)‖ * ‖g x‖ := (B (f x)).le_opNorm _
      _ ≤ (‖B‖ * ‖f x‖) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
      _ ≤ (‖B‖ * Mf) * Mg :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hfb x) (norm_nonneg B)) (hgb x)
            (norm_nonneg _) (by positivity)
  | succ k ih =>
    obtain ⟨Mf, hMf, hfb⟩ := hf.bounded
    obtain ⟨Mg, hMg, hgb⟩ := hg.bounded
    let B₁ : (E →L[ℝ] F) →L[ℝ] G →L[ℝ] (E →L[ℝ] H) :=
      LinearMap.mkContinuous₂
        { toFun := fun L =>
            { toFun := fun y => (B.flip y).comp L
              map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp
              map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp }
          map_add' := fun _ _ => LinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => by simp
          map_smul' := fun _ _ => LinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => by simp }
        ‖B‖
        (fun L y => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
          calc ‖B (L v) y‖ ≤ ‖B (L v)‖ * ‖y‖ := (B (L v)).le_opNorm y
            _ ≤ (‖B‖ * ‖L v‖) * ‖y‖ :=
                mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg y)
            _ ≤ (‖B‖ * (‖L‖ * ‖v‖)) * ‖y‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg B)) (norm_nonneg y)
            _ = ‖B‖ * ‖L‖ * ‖y‖ * ‖v‖ := by ring)
    let B₂ : F →L[ℝ] (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] H) :=
      LinearMap.mkContinuous₂
        { toFun := fun x =>
            { toFun := fun L => (B x).comp L
              map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp
              map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp }
          map_add' := fun _ _ => LinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => by simp
          map_smul' := fun _ _ => LinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => by simp }
        ‖B‖
        (fun x L => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
          calc ‖B x (L v)‖ ≤ ‖B x‖ * ‖L v‖ := (B x).le_opNorm _
            _ ≤ (‖B‖ * ‖x‖) * (‖L‖ * ‖v‖) :=
                mul_le_mul (B.le_opNorm x) (L.le_opNorm v) (norm_nonneg _) (by positivity)
            _ = ‖B‖ * ‖x‖ * ‖L‖ * ‖v‖ := by ring)
    have hfd : ∀ x, HasFDerivAt (fun y => B (f y) (g y))
        (B₁ (fderiv ℝ f x) (g x) + B₂ (f x) (fderiv ℝ g x)) x := fun x => by
      have h1 := (B.hasFDerivAt.comp x (hf.2.1 x).hasFDerivAt).clm_apply (hg.2.1 x).hasFDerivAt
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      change B (f x) (fderiv ℝ g x v) + B (fderiv ℝ f x v) (g x) =
        B (fderiv ℝ f x v) (g x) + B (f x) (fderiv ℝ g x v)
      exact add_comm _ _
    refine ContDiffBounded.of_hasFDerivAt ⟨‖B‖ * Mf * Mg, by positivity, fun x => ?_⟩ hfd
      ((ih B₁ hf.2.2 (hg.of_le (Nat.le_succ k))).add (ih B₂ (hf.of_le (Nat.le_succ k)) hg.2.2))
    calc ‖B (f x) (g x)‖ ≤ ‖B (f x)‖ * ‖g x‖ := (B (f x)).le_opNorm _
      _ ≤ (‖B‖ * ‖f x‖) * ‖g x‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖B‖ * Mf * Mg := mul_le_mul (mul_le_mul_of_nonneg_left (hfb x) (norm_nonneg B))
          (hgb x) (norm_nonneg _) (by positivity)

lemma ContDiffBounded.clm_comp {k : ℕ} {f : E → (G →L[ℝ] H)} {g : E → (F →L[ℝ] G)}
    (hf : ContDiffBounded k f) (hg : ContDiffBounded k g) :
    ContDiffBounded k (fun x => (f x).comp (g x)) :=
  hf.bilinear_apply (ContinuousLinearMap.compL ℝ F G H) hg

lemma ContDiffBounded.comp_derivBounded {k : ℕ} {f : F → G} {ψ : E → F}
    (hf : ContDiffBounded k f) (hψ : ContDiffDerivBounded k ψ) :
    ContDiffBounded k (fun x => f (ψ x)) := by
  induction k generalizing E F G f ψ with
  | zero =>
    obtain ⟨M, hM, hb⟩ := hf.bounded
    exact ⟨hf.continuous.comp hψ, M, hM, fun x => hb (ψ x)⟩
  | succ k ih =>
    obtain ⟨M, hM, hb⟩ := hf.bounded
    have hfd : ∀ x, HasFDerivAt (fun y => f (ψ y)) ((fderiv ℝ f (ψ x)).comp (fderiv ℝ ψ x)) x :=
      fun x => (hf.2.1 (ψ x)).hasFDerivAt.comp x (hψ.1 x).hasFDerivAt
    exact ContDiffBounded.of_hasFDerivAt ⟨M, hM, fun x => hb (ψ x)⟩ hfd
      ((ih hf.2.2 (hψ.of_le (Nat.le_succ k))).clm_comp hψ.2)

lemma ContDiffBounded.comp {k : ℕ} {f : F → G} {g : E → F}
    (hf : ContDiffBounded k f) (hg : ContDiffBounded k g) :
    ContDiffBounded k (fun x => f (g x)) :=
  hf.comp_derivBounded hg.toDerivBounded

lemma ContDiffDerivBounded.add {k : ℕ} {ψ₁ ψ₂ : E → F}
    (h₁ : ContDiffDerivBounded k ψ₁) (h₂ : ContDiffDerivBounded k ψ₂) :
    ContDiffDerivBounded k (fun x => ψ₁ x + ψ₂ x) := by
  cases k with
  | zero => exact Continuous.add h₁ h₂
  | succ _ =>
    have hd : Differentiable ℝ (fun x => ψ₁ x + ψ₂ x) := h₁.1.add h₂.1
    have heq : fderiv ℝ (fun x => ψ₁ x + ψ₂ x) = fun x => fderiv ℝ ψ₁ x + fderiv ℝ ψ₂ x :=
      funext fun x => ((h₁.1 x).hasFDerivAt.add (h₂.1 x).hasFDerivAt).fderiv
    exact ⟨hd, heq ▸ h₁.2.add h₂.2⟩

lemma ContDiffDerivBounded.clm {k : ℕ} (L : E →L[ℝ] F) :
    ContDiffDerivBounded k L := by
  cases k with
  | zero => exact L.continuous
  | succ _ =>
    have heq : fderiv ℝ L = fun _ => L := funext fun x => L.hasFDerivAt.fderiv
    exact ⟨L.differentiable, heq ▸ ContDiffBounded.const L⟩

/-- `ContDiffBounded k` is preserved under CLM inversion when `‖(A x)⁻¹‖ ≤ K` uniformly. -/
lemma ContDiffBounded.clm_inverse {k : ℕ} [CompleteSpace F]
    {A : E → (F →L[ℝ] F)} (hA : ContDiffBounded k A)
    {K : ℝ} (hK : 0 ≤ K)
    (hunit : ∀ x, ∃ u : F ≃L[ℝ] F, u.toContinuousLinearMap = A x ∧ ‖u.symm.toContinuousLinearMap‖ ≤ K) :
    ContDiffBounded k (fun x => Ring.inverse (A x)) := by
  have hinv_eq : ∀ x, ∀ u : F ≃L[ℝ] F, u.toContinuousLinearMap = A x →
      Ring.inverse (A x) = u.symm.toContinuousLinearMap := by
    intro x u hu
    rw [← hu]
    let uu : (F →L[ℝ] F)ˣ :=
      ⟨u.toContinuousLinearMap, u.symm.toContinuousLinearMap,
        ContinuousLinearMap.ext fun y => u.apply_symm_apply y,
        ContinuousLinearMap.ext fun y => u.symm_apply_apply y⟩
    exact Ring.inverse_unit uu
  have hinv_bd : ∀ x, ‖Ring.inverse (A x)‖ ≤ K := fun x => by
    obtain ⟨u, hu, hle⟩ := hunit x
    rwa [hinv_eq x u hu]
  have hri_at : ∀ x, HasFDerivAt (Ring.inverse : (F →L[ℝ] F) → (F →L[ℝ] F))
      (-(ContinuousLinearMap.mulLeftRight ℝ (F →L[ℝ] F)
        (Ring.inverse (A x)) (Ring.inverse (A x)))) (A x) := fun x => by
    obtain ⟨u, hu, _⟩ := hunit x
    let uu : (F →L[ℝ] F)ˣ :=
      ⟨u.toContinuousLinearMap, u.symm.toContinuousLinearMap,
        ContinuousLinearMap.ext fun y => u.apply_symm_apply y,
        ContinuousLinearMap.ext fun y => u.symm_apply_apply y⟩
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) uu
    have hu1 : (↑uu : F →L[ℝ] F) = A x := hu
    have hu2 : (↑uu⁻¹ : F →L[ℝ] F) = Ring.inverse (A x) := by
      rw [← hu1, Ring.inverse_unit]
    rw [hu1, hu2] at h
    exact h
  induction k generalizing E A with
  | zero =>
    have hcont : Continuous (fun x => Ring.inverse (A x)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hri_at x).continuousAt.comp hA.continuous.continuousAt
    exact ⟨hcont, K, hK, hinv_bd⟩
  | succ k ih =>
    have hinv_k : ContDiffBounded k (fun x => Ring.inverse (A x)) :=
      ih (hA.of_le (Nat.le_succ k)) hunit hinv_eq hinv_bd hri_at
    -- `d(A⁻¹)(v) = -(A⁻¹ ∘ (dA v) ∘ A⁻¹)` via two calls to `ContDiffBounded.clm_comp`.
    let leftM : E → (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) := fun x =>
      ContinuousLinearMap.compL ℝ F F F (Ring.inverse (A x))
    let rightM : E → (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) := fun x =>
      (ContinuousLinearMap.compL ℝ F F F).flip (Ring.inverse (A x))
    let dInv : E → (E →L[ℝ] F →L[ℝ] F) := fun x =>
      -((leftM x).comp ((rightM x).comp (fderiv ℝ A x)))
    have hfd : ∀ x, HasFDerivAt (fun y => Ring.inverse (A y)) (dInv x) x := fun x => by
      refine ((hri_at x).comp x (hA.2.1 x).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      refine ContinuousLinearMap.ext fun y => ?_
      change -(Ring.inverse (A x) ((fderiv ℝ A x v) (Ring.inverse (A x) y))) =
        -(Ring.inverse (A x) ((fderiv ℝ A x v) (Ring.inverse (A x) y)))
      rfl
    have hL1 : ContDiffBounded k leftM :=
      hinv_k.clm_comp_left (ContinuousLinearMap.compL ℝ F F F)
    have hL2 : ContDiffBounded k rightM :=
      hinv_k.clm_comp_left (ContinuousLinearMap.compL ℝ F F F).flip
    have hderiv_cdb : ContDiffBounded k dInv :=
      (hL1.clm_comp (hL2.clm_comp hA.2.2)).neg
    exact ContDiffBounded.of_hasFDerivAt ⟨K, hK, hinv_bd⟩ hfd hderiv_cdb

/-- Any function `ContDiff ℝ k f` that vanishes outside a closed ball is `ContDiffBounded k`. -/
lemma contDiffBounded_of_vanishes_outside [FiniteDimensional ℝ E] {k : ℕ} {f : E → F}
    (hf : ContDiff ℝ k f) {ρ : ℝ} (hρ : 0 < ρ) (hzero : ∀ x, ρ ≤ ‖x‖ → f x = 0) :
    ContDiffBounded k f := by
  induction k generalizing F f ρ with
  | zero =>
    have hcont : Continuous f := by rw [← contDiff_zero (𝕜 := ℝ)]; exact hf
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨hcont, max 0 M, le_max_left _ _, fun x => ?_⟩
    by_cases hx : ‖x‖ ≤ ρ
    · exact (hM x (by simpa [mem_closedBall_zero_iff] using hx)).trans (le_max_right _ _)
    · rw [hzero x (not_le.mp hx).le, norm_zero]; exact le_max_left _ _
  | succ k ih =>
    have hcont : Continuous f := hf.continuous
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn hcont.continuousOn
    have hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B :=
      ⟨max 0 M, le_max_left _ _, fun x => by
        by_cases hx : ‖x‖ ≤ ρ
        · exact (hM x (by simpa [mem_closedBall_zero_iff] using hx)).trans (le_max_right _ _)
        · rw [hzero x (not_le.mp hx).le, norm_zero]; exact le_max_left _ _⟩
    have hdf_cd : ContDiff ℝ k (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hdf_zero : ∀ x, ρ + 1 ≤ ‖x‖ → fderiv ℝ f x = 0 := fun x hx => by
      have hev : f =ᶠ[𝓝 x] fun _ => (0 : F) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : ρ < ‖x‖)]
          with y hy
        exact hzero y hy.le
      rw [hev.fderiv_eq, fderiv_const_apply]
    exact ⟨⟨hcont, hb⟩, hf.differentiable (by simp), ih hdf_cd (by linarith) hdf_zero⟩

/-- Homeomorphism inverse of a `ContDiffDerivBounded (k + 1)` map with uniformly bounded
inverse derivative is `ContDiffDerivBounded (k + 1)`. -/
lemma ContDiffDerivBounded.homeomorph_symm {k : ℕ} [CompleteSpace E]
    {ψ : E ≃ₜ E} (hψ : ContDiffDerivBounded (k + 1) ψ)
    {K : ℝ} (hK : 0 ≤ K)
    (hunit : ∀ x, ∃ u : E ≃L[ℝ] E,
      u.toContinuousLinearMap = fderiv ℝ ψ x ∧ ‖u.symm.toContinuousLinearMap‖ ≤ K) :
    ContDiffDerivBounded (k + 1) ψ.symm := by
  have hinv_d : ∀ y, HasFDerivAt ψ.symm (Ring.inverse (fderiv ℝ ψ (ψ.symm y))) y := by
    intro y
    obtain ⟨u, hu, _⟩ := hunit (ψ.symm y)
    have hfd : HasFDerivAt ψ (u : E →L[ℝ] E) (ψ.symm y) := by
      rw [hu]; exact (hψ.1 (ψ.symm y)).hasFDerivAt
    have heq : Ring.inverse (fderiv ℝ ψ (ψ.symm y)) = u.symm.toContinuousLinearMap := by
      rw [← hu]
      let uu : (E →L[ℝ] E)ˣ :=
        ⟨u.toContinuousLinearMap, u.symm.toContinuousLinearMap,
          ContinuousLinearMap.ext fun z => u.apply_symm_apply z,
          ContinuousLinearMap.ext fun z => u.symm_apply_apply z⟩
      exact Ring.inverse_unit uu
    rw [heq]
    exact HasFDerivAt.of_local_left_inverse ψ.symm.continuous.continuousAt
      (f' := u) (by simpa [ψ.apply_symm_apply] using hfd)
      (Eventually.of_forall fun z => ψ.apply_symm_apply z)
  have hdiff : Differentiable ℝ ψ.symm := fun y => (hinv_d y).differentiableAt
  have heq : fderiv ℝ ψ.symm = fun y => Ring.inverse (fderiv ℝ ψ (ψ.symm y)) :=
    funext fun y => (hinv_d y).fderiv
  have hboot : ∀ m : ℕ, m ≤ k → ContDiffDerivBounded (m + 1) ψ.symm := by
    intro m; induction m with
    | zero =>
      intro _
      have hA : ContDiffBounded 0 (fun y => fderiv ℝ ψ (ψ.symm y)) :=
        (hψ.2.of_le (Nat.zero_le k)).comp_derivBounded ψ.symm.continuous
      exact ⟨hdiff, heq ▸ hA.clm_inverse hK (fun y => hunit (ψ.symm y))⟩
    | succ m ih =>
      intro hm
      have hprev : ContDiffDerivBounded (m + 1) ψ.symm := ih (Nat.le_of_succ_le hm)
      have hA : ContDiffBounded (m + 1) (fun y => fderiv ℝ ψ (ψ.symm y)) :=
        (hψ.2.of_le hm).comp_derivBounded hprev
      exact ⟨hdiff, heq ▸ hA.clm_inverse hK (fun y => hunit (ψ.symm y))⟩
  exact hboot k le_rfl

/-- If `f` is `ContDiffBounded k` on `E` and `g : F → G` is `C^k` with `F` finite-dimensional,
then `g ∘ f` is `ContDiffBounded k`. -/
lemma ContDiffBounded.comp_contDiff_of_finiteDim [FiniteDimensional ℝ F] {k : ℕ}
    {g : F → G} {f : E → F} (hg : ContDiff ℝ k g) (hf : ContDiffBounded k f) :
    ContDiffBounded k (fun x => g (f x)) := by
  obtain ⟨M, hM, hfb⟩ := hf.bounded
  obtain ⟨q, c₁, c₂, hc₁, hc₂, hq_cd, hq_b⟩ := exists_smooth_sq_norm F
  set ρ : ℝ := M + 1
  set R : ℝ := Real.sqrt (4 * c₂ / c₁) * ρ + 1
  have hρ_pos : 0 < ρ := by positivity
  have hR_pos : 0 < R := by positivity
  let χ : F → ℝ := fun y => smoothBump (q y / (c₁ * R ^ 2))
  have hχ_cd : ContDiff ℝ k χ :=
    ((smoothBump_contDiff k).comp ((hq_cd.of_le (by simp)).div_const _))
  have hχ_one : ∀ y, ‖y‖ ≤ M → χ y = 1 := fun y hy => by
    apply smoothBump_of_le
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsq : ‖y‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg y) (by linarith) 2
    have hR2 : (4 * c₂ / c₁) * ρ ^ 2 ≤ R ^ 2 := by
      have : Real.sqrt (4 * c₂ / c₁) * ρ ≤ R := by dsimp [R]; linarith
      have := pow_le_pow_left₀ (by positivity) this 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
    calc q y * 4 ≤ c₂ * ‖y‖ ^ 2 * 4 := by linarith [(hq_b y).2]
      _ ≤ 4 * c₂ * ρ ^ 2 := by nlinarith
      _ = c₁ * ((4 * c₂ / c₁) * ρ ^ 2) := by field_simp [hc₁.ne']
      _ ≤ 1 * (c₁ * R ^ 2) := by nlinarith
  have hχ_zero : ∀ y, R ≤ ‖y‖ → χ y = 0 := fun y hy => by
    apply smoothBump_of_ge
    rw [one_le_div (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR_pos.le hy 2) hc₁.le).trans (hq_b y).1
  let g_cut : F → G := fun y => χ y • g y
  have hg_cut_cdb : ContDiffBounded k g_cut :=
    contDiffBounded_of_vanishes_outside (hχ_cd.smul hg) hR_pos
      (fun y hy => by simp [g_cut, hχ_zero y hy])
  have heq : (fun x => g (f x)) = fun x => g_cut (f x) :=
    funext fun x => by simp [g_cut, hχ_one (f x) (hfb x)]
  rw [heq]
  exact hg_cut_cdb.comp hf

end CDBCalculus

end Passage24.Proof
