module

public import Passage24.Statement
public import PaperLib.Dynamics.Flow.Fenichel.FiberContraction
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Seeley half-space extension, spectral splitting, and global `C^r` centre manifold

Module 1 of the proof of `Passage24.theorem_2_4`:
1. Vandermonde-based Seeley half-space `C^r` extension (`seeleyExtend`).
2. Smooth radial cutoff via `expNegInvGlue` with compact support and small `C^1` norm.
3. Complexified spectral splitting `E_h = E_s ⊕ E_u` from `hyperbolic`, with finite-sum
   Lyapunov adapted norms (`‖D_s‖, ‖D_u⁻¹‖ ≤ λ < 1`).
4. Global `C^r` centre manifold via Banach fixed point on bounded Lipschitz maps
   and recursive `ContDiffBounded` bootstrap, with bounded two-sided orbit uniqueness
   and tangent-space identification.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff NNReal

namespace Passage24.Proof

/-! ### Section 1: Vandermonde-based Seeley half-space `C^r` extension -/

/-- Negative geometric reflection nodes `c_j = -2^j`. -/
def seeleyNode (r : ℕ) (j : Fin (r + 1)) : ℝ := -((2 : ℝ) ^ (j : ℕ))

lemma seeleyNode_neg (r : ℕ) (j : Fin (r + 1)) : seeleyNode r j < 0 := by
  unfold seeleyNode; exact neg_neg_of_pos (by positivity)

lemma seeleyNode_injective (r : ℕ) : Function.Injective (seeleyNode r) := by
  intro i j hij
  unfold seeleyNode at hij
  have h1 : (2 : ℝ) ^ (i : ℕ) = (2 : ℝ) ^ (j : ℕ) := by linarith
  have h2 : (i : ℕ) = (j : ℕ) := by
    exact_mod_cast (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h1)
  exact Fin.ext h2

/-- Seeley extension weights solving `∑ j, a_j * (-2^j)^m = 1` for all `0 ≤ m ≤ r`. -/
def seeleyWeights (r : ℕ) : Fin (r + 1) → ℝ :=
  let V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := (Matrix.vandermonde (seeleyNode r)).transpose
  V⁻¹.mulVec (fun _ => 1)

lemma seeleyWeights_spec (r : ℕ) (m : ℕ) (hm : m ≤ r) :
    ∑ j : Fin (r + 1), seeleyWeights r j * (seeleyNode r j) ^ m = 1 := by
  let V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := (Matrix.vandermonde (seeleyNode r)).transpose
  have hdet_ne : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (seeleyNode_injective r)
  have hmul : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hdet_ne)
  have hvec : V.mulVec (seeleyWeights r) = fun _ => 1 := by
    change V.mulVec (V⁻¹.mulVec (fun _ => 1)) = _
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  let idx : Fin (r + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have h := congrFun hvec idx
  simpa [V, Matrix.mulVec, dotProduct, Matrix.vandermonde, mul_comm, idx] using h

/-- General Seeley half-space reflection extension with arbitrary weights and negative nodes. -/
def reflectExtend {W F : Type*} [AddCommGroup F] [Module ℝ F] {M : ℕ}
    (a c : Fin (M + 1) → ℝ) (f : W × ℝ → F) (p : W × ℝ) : F :=
  if 0 ≤ p.2 then f p else ∑ j : Fin (M + 1), a j • f (p.1, c j * p.2)

/-- Seeley `C^r` extension of `f` from `W × [0, ∞)` to `W × ℝ`. -/
def seeleyExtend {W F : Type*} [AddCommGroup F] [Module ℝ F] (r : ℕ)
    (f : W × ℝ → F) (p : W × ℝ) : F :=
  reflectExtend (seeleyWeights r) (seeleyNode r) f p

lemma reflectExtend_eq_of_nonneg {W F : Type*} [AddCommGroup F] [Module ℝ F] {M : ℕ}
    (a c : Fin (M + 1) → ℝ) (f : W × ℝ → F) {p : W × ℝ} (hp : 0 ≤ p.2) :
    reflectExtend a c f p = f p := by
  simp [reflectExtend, hp]

lemma seeleyExtend_eq_of_nonneg {W F : Type*} [AddCommGroup F] [Module ℝ F] (r : ℕ)
    (f : W × ℝ → F) {p : W × ℝ} (hp : 0 ≤ p.2) :
    seeleyExtend r f p = f p :=
  reflectExtend_eq_of_nonneg _ _ f hp

lemma reflectExtend_continuousOn {W F : Type*}
    [TopologicalSpace W] [NormedAddCommGroup F] [NormedSpace ℝ F] {M : ℕ}
    {a c : Fin (M + 1) → ℝ} (hc : ∀ j, c j < 0) (ha0 : ∑ j, a j = 1)
    {U : Set W} (_hU : IsOpen U) {f : W × ℝ → F} (hf : ContinuousOn f (U ×ˢ Ici 0)) :
    ContinuousOn (reflectExtend a c f) (U ×ˢ univ) := by
  let g : W × ℝ → F := fun p => ∑ j : Fin (M + 1), a j • f (p.1, c j * p.2)
  have hg_cont : ContinuousOn g (U ×ˢ Iic 0) := by
    have hterm : ∀ j : Fin (M + 1), ContinuousOn (fun p : W × ℝ => a j • f (p.1, c j * p.2)) (U ×ˢ Iic 0) :=
      fun j => continuousOn_const.smul (hf.comp
        (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, mul_nonneg_of_nonpos_of_nonpos (hc j).le hp.2⟩)
    intro p hp
    have hsum : ContinuousWithinAt (fun q : W × ℝ => ∑ j ∈ (Finset.univ : Finset (Fin (M + 1))),
        a j • f (q.1, c j * q.2)) (U ×ˢ Iic 0) p := by
      refine Finset.induction_on Finset.univ continuousWithinAt_const fun j s hj ih => ?_
      have hadd : ContinuousWithinAt
          (fun q : W × ℝ => a j • f (q.1, c j * q.2) + ∑ i ∈ s, a i • f (q.1, c i * q.2))
          (U ×ˢ Iic 0) p := (hterm j p hp).add ih
      simpa only [Finset.sum_insert hj] using hadd
    exact hsum
  have heq_f : EqOn (reflectExtend a c f) f (U ×ˢ Ici 0) := fun p hp =>
    reflectExtend_eq_of_nonneg a c f hp.2
  have heq_g : EqOn (reflectExtend a c f) g (U ×ˢ Iic 0) := by
    intro p hp
    by_cases h0 : 0 ≤ p.2
    · have hp0 : p.2 = 0 := le_antisymm hp.2 h0
      have hp_eq : p = (p.1, 0) := Prod.ext rfl hp0
      have : reflectExtend a c f p = f p := reflectExtend_eq_of_nonneg a c f h0
      rw [this, hp_eq]
      simp only [g, mul_zero, ← Finset.sum_smul, ha0, one_smul]
    · simp [reflectExtend, h0, g]
  intro p hp
  have h1 : ContinuousWithinAt (reflectExtend a c f) (U ×ˢ Ici 0) p := by
    by_cases h0 : 0 ≤ p.2
    · exact (hf p ⟨hp.1, h0⟩).congr heq_f (heq_f ⟨hp.1, h0⟩)
    · have hbot : 𝓝[U ×ˢ Ici 0] p = ⊥ := by
        rw [← Filter.empty_mem_iff_bot, mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨{q : W × ℝ | q.2 < 0},
          (isOpen_Iio.preimage continuous_snd).mem_nhds (lt_of_not_ge h0),
          fun q ⟨hq1, hq2⟩ => not_le_of_gt hq1 hq2.2⟩
      rw [ContinuousWithinAt, hbot]; exact tendsto_bot
  have h2 : ContinuousWithinAt (reflectExtend a c f) (U ×ˢ Iic 0) p := by
    by_cases h0 : p.2 ≤ 0
    · exact (hg_cont p ⟨hp.1, h0⟩).congr heq_g (heq_g ⟨hp.1, h0⟩)
    · have hbot : 𝓝[U ×ˢ Iic 0] p = ⊥ := by
        rw [← Filter.empty_mem_iff_bot, mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨{q : W × ℝ | 0 < q.2},
          (isOpen_Ioi.preimage continuous_snd).mem_nhds (lt_of_not_ge h0),
          fun q ⟨hq1, hq2⟩ => not_le_of_gt hq1 hq2.2⟩
      rw [ContinuousWithinAt, hbot]; exact tendsto_bot
  have hunion : U ×ˢ (univ : Set ℝ) = (U ×ˢ Ici 0) ∪ (U ×ˢ Iic 0) := by
    ext q; simp only [mem_prod, mem_univ, and_true, mem_union, mem_Ici, mem_Iic]
    exact ⟨fun hq => (le_total 0 q.2).imp (fun h => ⟨hq, h⟩) (fun h => ⟨hq, h⟩),
      fun h => h.elim And.left And.left⟩
  rw [hunion]
  exact h1.union h2

/-- Glue two `HasFDerivWithinAt` on `{q | 0 ≤ q.2}` and `{q | q.2 ≤ 0}` with the same derivative `L`. -/
lemma hasFDerivAt_of_halfSpaces {W F : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : W × ℝ → F} {L : W × ℝ →L[ℝ] F} {p : W × ℝ}
    (hpos : HasFDerivWithinAt f L {q : W × ℝ | 0 ≤ q.2} p)
    (hneg : HasFDerivWithinAt f L {q : W × ℝ | q.2 ≤ 0} p) :
    HasFDerivAt f L p := by
  have hunion : ({q : W × ℝ | 0 ≤ q.2} ∪ {q : W × ℝ | q.2 ≤ 0}) = univ := by
    ext q; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total 0 q.2
  rw [← hasFDerivWithinAt_univ, ← hunion]
  exact hpos.union hneg

/-- Split a continuous linear map `W × ℝ →L[ℝ] F` into its `W` and `ℝ` components. -/
def splitCLM {W F : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (W × ℝ →L[ℝ] F) ≃L[ℝ] (W →L[ℝ] F) × F :=
  let toF : (W × ℝ →L[ℝ] F) →L[ℝ] (W →L[ℝ] F) × F :=
    LinearMap.mkContinuous
      { toFun := fun L => (L.comp (ContinuousLinearMap.inl ℝ W ℝ), L (0, 1))
        map_add' := fun L₁ L₂ => by ext <;> simp
        map_smul' := fun r L => by ext <;> simp }
      1 (fun L => by
        rw [one_mul]; refine max_le ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun w => ?_
          simpa using L.le_opNorm (w, (0 : ℝ))
        · simpa using L.le_opNorm ((0 : W), (1 : ℝ)))
  let invF : (W →L[ℝ] F) × F →L[ℝ] (W × ℝ →L[ℝ] F) :=
    LinearMap.mkContinuous
      { toFun := fun p => p.1.comp (ContinuousLinearMap.fst ℝ W ℝ) +
          (ContinuousLinearMap.snd ℝ W ℝ).smulRight p.2
        map_add' := fun p₁ p₂ => by ext v <;> simp [ContinuousLinearMap.smulRight_apply]
        map_smul' := fun r p => by ext v <;> simp [ContinuousLinearMap.smulRight_apply] }
      2 (fun p => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        have h1 : ‖p.1 v.1‖ ≤ ‖p‖ * ‖v‖ :=
          (p.1.le_opNorm v.1).trans (mul_le_mul (norm_fst_le p) (norm_fst_le v) (norm_nonneg _) (norm_nonneg _))
        have h2 : ‖v.2 • p.2‖ ≤ ‖p‖ * ‖v‖ := by
          rw [norm_smul, mul_comm]
          exact mul_le_mul (norm_snd_le p) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _)
        calc ‖p.1 v.1 + v.2 • p.2‖ ≤ ‖p.1 v.1‖ + ‖v.2 • p.2‖ := norm_add_le _ _
          _ ≤ 2 * ‖p‖ * ‖v‖ := by linarith)
  ContinuousLinearEquiv.equivOfInverse toF invF
    (fun L => ContinuousLinearMap.ext fun v => by
      change L (v.1, 0) + v.2 • L (0, 1) = L v
      have : v = (v.1, (0 : ℝ)) + v.2 • ((0 : W), (1 : ℝ)) := by ext <;> simp
      conv_rhs => rw [this]
      rw [map_add, map_smul])
    (fun p => by
      ext v
      · simp [toF, invF, ContinuousLinearMap.smulRight_apply]
      · simp [toF, invF, ContinuousLinearMap.smulRight_apply])

/-- General inductive Seeley regularity: if `∑ a_j c_j^m = 1` for all `m ≤ k` and `f` is `C^k`
on `U ×ˢ Ici 0` (`U` open), then `reflectExtend a c f` is `C^k` on `U ×ˢ univ`. -/
theorem reflectExtend_contDiffOn {W F : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M : ℕ} {a c : Fin (M + 1) → ℝ} (hc : ∀ j, c j < 0) :
    ∀ (k : ℕ), (∀ m ≤ k, ∑ j : Fin (M + 1), a j * c j ^ m = 1) →
      ∀ {U : Set W} (_hU : IsOpen U) {f : W × ℝ → F},
        ContDiffOn ℝ k f (U ×ˢ Ici 0) →
        ContDiffOn ℝ k (reflectExtend a c f) (U ×ˢ univ) := by
  intro k
  induction k generalizing F a with
  | zero =>
    intro ha U hU f hf
    rw [Nat.cast_zero, contDiffOn_zero] at hf ⊢
    exact reflectExtend_continuousOn hc (by simpa using ha 0 le_rfl) hU hf
  | succ k ih =>
    intro ha U hU f hf
    have hS_open : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
    have huniq : UniqueDiffOn ℝ (U ×ˢ Ici (0 : ℝ)) := fun p hp =>
      (hU.uniqueDiffOn p.1 hp.1).prod (uniqueDiffOn_Ici 0 p.2 hp.2)
    have hf_cd : ContDiffOn ℝ (k + 1) f (U ×ˢ Ici 0) := by simpa using hf
    have hfd_cd : ContDiffOn ℝ k (fderivWithin ℝ f (U ×ˢ Ici 0)) (U ×ˢ Ici 0) :=
      (contDiffOn_succ_iff_fderivWithin huniq).mp hf_cd |>.2.2
    let f' : W × ℝ → (W × ℝ →L[ℝ] F) := fderivWithin ℝ f (U ×ˢ Ici 0)
    let f₁ : W × ℝ → (W →L[ℝ] F) := fun p => (splitCLM (f' p)).1
    let f₂ : W × ℝ → F := fun p => (splitCLM (f' p)).2
    have hf₁_cd : ContDiffOn ℝ k f₁ (U ×ˢ Ici 0) :=
      (ContinuousLinearMap.fst ℝ (W →L[ℝ] F) F |>.comp splitCLM.toContinuousLinearMap).contDiff.comp_contDiffOn hfd_cd
    have hf₂_cd : ContDiffOn ℝ k f₂ (U ×ˢ Ici 0) :=
      (ContinuousLinearMap.snd ℝ (W →L[ℝ] F) F |>.comp splitCLM.toContinuousLinearMap).contDiff.comp_contDiffOn hfd_cd
    have ha' : ∀ m ≤ k, ∑ j, a j * c j ^ m = 1 := fun m hm => ha m (Nat.le_succ_of_le hm)
    have hac' : ∀ m ≤ k, ∑ j, (a j * c j) * c j ^ m = 1 := fun m hm => by
      have := ha (m + 1) (Nat.add_le_add_right hm 1)
      simpa [pow_succ', mul_assoc] using this
    have ha0 : ∑ j : Fin (M + 1), a j = 1 := by simpa using ha 0 (Nat.zero_le _)
    have ha1 : ∑ j : Fin (M + 1), a j * c j = 1 := by
      simpa using ha 1 (Nat.succ_le_succ (Nat.zero_le _))
    have hE1_cd : ContDiffOn ℝ k (reflectExtend a c f₁) (U ×ˢ univ) := ih ha' hU hf₁_cd
    have hE2_cd : ContDiffOn ℝ k (reflectExtend (fun j => a j * c j) c f₂) (U ×ˢ univ) :=
      ih hac' hU hf₂_cd
    let G : W × ℝ → (W × ℝ →L[ℝ] F) := fun p =>
      (splitCLM (W := W) (F := F)).symm
        (reflectExtend a c f₁ p, reflectExtend (fun j => a j * c j) c f₂ p)
    have hG_cd : ContDiffOn ℝ k G (U ×ˢ univ) :=
      (splitCLM (W := W) (F := F)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
        (hE1_cd.prodMk hE2_cd)
    have hG_apply : ∀ (p : W × ℝ) (v : W × ℝ),
        G p v = reflectExtend a c f₁ p v.1 + v.2 • reflectExtend (fun j => a j * c j) c f₂ p :=
      fun _ _ => rfl
    have hG_deriv : ∀ p ∈ U ×ˢ (univ : Set ℝ), HasFDerivAt (reflectExtend a c f) (G p) p := by
      intro p hp
      have hGp_nonneg : ∀ q ∈ U ×ˢ Ici (0 : ℝ), G q = f' q := fun q hq =>
        ContinuousLinearMap.ext fun v => by
          rw [hG_apply]
          simp only [reflectExtend_eq_of_nonneg _ _ _ hq.2, f₁, f₂]
          change f' q (v.1, 0) + v.2 • f' q (0, 1) = f' q v
          have hv : v = (v.1, (0 : ℝ)) + v.2 • ((0 : W), (1 : ℝ)) := by ext <;> simp
          conv_rhs => rw [hv]
          rw [map_add, map_smul]
      let scaleLin : Fin (M + 1) → (W × ℝ →L[ℝ] W × ℝ) := fun j =>
        (ContinuousLinearMap.fst ℝ W ℝ).prod (c j • ContinuousLinearMap.snd ℝ W ℝ)
      have hG_neg : ∀ q ∈ U ×ˢ Iic (0 : ℝ),
          G q = ∑ j : Fin (M + 1), a j • (f' (q.1, c j * q.2)).comp (scaleLin j) := by
        intro q hq
        refine ContinuousLinearMap.ext fun v => ?_
        rw [hG_apply]
        have hrhs : (∑ j : Fin (M + 1), a j • (f' (q.1, c j * q.2)).comp (scaleLin j)) v =
            ∑ j : Fin (M + 1), a j • f' (q.1, c j * q.2) (v.1, c j * v.2) := by
          simp [scaleLin, smul_eq_mul]
        rw [hrhs]
        have hdecomp : ∀ j : Fin (M + 1),
            f' (q.1, c j * q.2) (v.1, c j * v.2) =
              f' (q.1, c j * q.2) (v.1, 0) + v.2 • (c j • f' (q.1, c j * q.2) (0, 1)) := fun j => by
          have hv : (v.1, c j * v.2) = (v.1, (0 : ℝ)) + v.2 • (c j • ((0 : W), (1 : ℝ))) := by
            ext <;> simp [mul_comm]
          conv_lhs => rw [hv]
          rw [map_add, map_smul, map_smul]
        simp_rw [hdecomp, smul_add, Finset.sum_add_distrib]
        congr 1
        · by_cases h0 : 0 ≤ q.2
          · have hq0 : q.2 = 0 := le_antisymm hq.2 h0
            have hq_eq : q = (q.1, 0) := Prod.ext rfl hq0
            rw [reflectExtend_eq_of_nonneg _ _ _ h0, hq_eq]
            have hf1_eq : f₁ (q.1, 0) v.1 = f' (q.1, 0) (v.1, 0) := rfl
            rw [hf1_eq]
            simp only [mul_zero, ← Finset.sum_smul, ha0, one_smul]
          · simp only [reflectExtend, h0, ↓reduceIte]
            have hsum_apply : ∀ (s : Finset (Fin (M + 1))),
                (∑ j ∈ s, a j • f₁ (q.1, c j * q.2)) v.1 =
                  ∑ j ∈ s, a j • f' (q.1, c j * q.2) (v.1, 0) := by
              intro s; induction s using Finset.induction_on with
              | empty => simp
              | insert j s hj ih =>
                rw [Finset.sum_insert hj, Finset.sum_insert hj, add_apply,
                  smul_apply, ih]; rfl
            exact hsum_apply Finset.univ
        · by_cases h0 : 0 ≤ q.2
          · have hq0 : q.2 = 0 := le_antisymm hq.2 h0
            have hq_eq : q = (q.1, 0) := Prod.ext rfl hq0
            rw [reflectExtend_eq_of_nonneg _ _ _ h0, hq_eq]
            simp only [mul_zero]
            have hstep : ∀ j : Fin (M + 1),
                a j • (v.2 • (c j • f' (q.1, 0) (0, 1))) =
                  (a j * c j) • (v.2 • f' (q.1, 0) (0, 1)) := fun j => by
              rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
            simp_rw [hstep, ← Finset.sum_smul, ha1, one_smul]
            rfl
          · simp only [reflectExtend, h0, ↓reduceIte, f₂]
            change v.2 • ∑ j, (a j * c j) • f' (q.1, c j * q.2) (0, 1) =
              ∑ j, a j • (v.2 • (c j • f' (q.1, c j * q.2) (0, 1)))
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
      have hfd_pos_at : ∀ q ∈ U ×ˢ Ici (0 : ℝ),
          HasFDerivWithinAt f (f' q) (U ×ˢ Ici 0) q := fun q hq =>
        ((hf_cd.differentiableOn (by simp) q hq)).hasFDerivWithinAt
      have hfd_g_at : ∀ q ∈ U ×ˢ Iic (0 : ℝ),
          HasFDerivWithinAt (fun r => ∑ j : Fin (M + 1), a j • f (r.1, c j * r.2))
            (G q) (U ×ˢ Iic 0) q := by
        intro q hq
        rw [hG_neg q hq]
        refine HasFDerivWithinAt.fun_sum fun j _ => ?_
        have hlin : HasFDerivWithinAt (fun r : W × ℝ => (r.1, c j * r.2)) (scaleLin j)
            (U ×ˢ Iic 0) q := (scaleLin j).hasFDerivAt.hasFDerivWithinAt
        have hmaps : MapsTo (fun r : W × ℝ => (r.1, c j * r.2)) (U ×ˢ Iic 0) (U ×ˢ Ici 0) :=
          fun r hr => ⟨hr.1, mul_nonneg_of_nonpos_of_nonpos (hc j).le hr.2⟩
        exact ((hfd_pos_at (q.1, c j * q.2) (hmaps hq)).comp q hlin hmaps).const_smul (a j)
      have heq_f : EqOn (reflectExtend a c f) f (U ×ˢ Ici 0) := fun q hq =>
        reflectExtend_eq_of_nonneg a c f hq.2
      have heq_g : EqOn (reflectExtend a c f)
          (fun r => ∑ j : Fin (M + 1), a j • f (r.1, c j * r.2)) (U ×ˢ Iic 0) := by
        intro q hq
        by_cases h0 : 0 ≤ q.2
        · have hq0 : q.2 = 0 := le_antisymm hq.2 h0
          have hq_eq : q = (q.1, 0) := Prod.ext rfl hq0
          rw [reflectExtend_eq_of_nonneg a c f h0]
          conv_lhs => rw [hq_eq]
          simp only [hq0, mul_zero, ← Finset.sum_smul, ha0, one_smul]
        · simp [reflectExtend, h0]
      by_cases hgt : 0 < p.2
      · have hopen_p : IsOpen (U ×ˢ Ioi (0 : ℝ)) := hU.prod isOpen_Ioi
        have hmem_p : p ∈ U ×ˢ Ioi (0 : ℝ) := ⟨hp.1, hgt⟩
        have h1 : HasFDerivWithinAt (reflectExtend a c f) (f' p) (U ×ˢ Ici 0) p :=
          (hfd_pos_at p ⟨hp.1, hgt.le⟩).congr heq_f (heq_f ⟨hp.1, hgt.le⟩)
        rw [hGp_nonneg p ⟨hp.1, hgt.le⟩]
        exact h1.hasFDerivAt (mem_of_superset (hopen_p.mem_nhds hmem_p)
          (prod_mono_right Ioi_subset_Ici_self))
      · by_cases hlt : p.2 < 0
        · have hopen_p : IsOpen (U ×ˢ Iio (0 : ℝ)) := hU.prod isOpen_Iio
          have hmem_p : p ∈ U ×ˢ Iio (0 : ℝ) := ⟨hp.1, hlt⟩
          have h1 := (hfd_g_at p ⟨hp.1, hlt.le⟩).congr heq_g (heq_g ⟨hp.1, hlt.le⟩)
          exact h1.hasFDerivAt (mem_of_superset (hopen_p.mem_nhds hmem_p)
            (prod_mono_right Iio_subset_Iic_self))
        · have hp0 : p.2 = 0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          have hpos : HasFDerivWithinAt (reflectExtend a c f) (G p) {q : W × ℝ | 0 ≤ q.2} p := by
            have h1 := (hfd_pos_at p ⟨hp.1, hp0.ge⟩).congr heq_f (heq_f ⟨hp.1, hp0.ge⟩)
            rw [← hGp_nonneg p ⟨hp.1, hp0.ge⟩] at h1
            have hnhd : U ×ˢ Ici (0 : ℝ) ∈ 𝓝[{q : W × ℝ | 0 ≤ q.2}] p :=
              Filter.mem_of_superset
                (inter_mem_nhdsWithin {q : W × ℝ | 0 ≤ q.2}
                  (continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hp.1)))
                (fun q ⟨hq1, hq2⟩ => ⟨hq2, hq1⟩)
            exact h1.mono_of_mem_nhdsWithin hnhd
          have hneg : HasFDerivWithinAt (reflectExtend a c f) (G p) {q : W × ℝ | q.2 ≤ 0} p := by
            have h1 := (hfd_g_at p ⟨hp.1, hp0.le⟩).congr heq_g (heq_g ⟨hp.1, hp0.le⟩)
            have hnhd : U ×ˢ Iic (0 : ℝ) ∈ 𝓝[{q : W × ℝ | q.2 ≤ 0}] p :=
              Filter.mem_of_superset
                (inter_mem_nhdsWithin {q : W × ℝ | q.2 ≤ 0}
                  (continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hp.1)))
                (fun q ⟨hq1, hq2⟩ => ⟨hq2, hq1⟩)
            exact h1.mono_of_mem_nhdsWithin hnhd
          exact hasFDerivAt_of_halfSpaces hpos hneg
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hS_open]
    refine ⟨fun p hp => (hG_deriv p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hG_cd.congr fun p hp => (hG_deriv p hp).fderiv

/-- Main Seeley extension theorem: extends `C^r` functions on `U ×ˢ Ici 0` (`U` open) to
`C^r` functions on `U ×ˢ univ`. -/
theorem seeleyExtend_contDiffOn {W F : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (r : ℕ) {U : Set W} (hU : IsOpen U) {f : W × ℝ → F}
    (hf : ContDiffOn ℝ r f (U ×ˢ Ici 0)) :
    ContDiffOn ℝ r (seeleyExtend r f) (U ×ˢ univ) :=
  reflectExtend_contDiffOn (seeleyNode_neg r) r (seeleyWeights_spec r) hU hf

/-- Version of Seeley extension returning `ContDiffAt` at points `(w₀, 0)` from
`ContDiffWithinAt` on `{p | 0 ≤ p.2}` near `(w₀, 0)`. -/
theorem exists_seeley_extension_at {W F : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (r : ℕ) {w₀ : W} {f : W × ℝ → F}
    (hf : ∀ᶠ p in 𝓝[{q : W × ℝ | 0 ≤ q.2}] (w₀, 0),
      ContDiffWithinAt ℝ r f {q : W × ℝ | 0 ≤ q.2} p) :
    ∃ (δ : ℝ) (g : W × ℝ → F), 0 < δ ∧
      ContDiffOn ℝ r g (Metric.ball w₀ δ ×ˢ Ioo (-δ) δ) ∧
      ∀ p ∈ Metric.ball w₀ δ ×ˢ Ico 0 δ, g p = f p := by
  obtain ⟨s, hs, hsub⟩ := (Metric.mem_nhdsWithin_iff.mp hf)
  -- Pick `δ > 0` small enough that `(p.1, c_j * p.2)` stays inside `ball (w₀, 0) s` for all `j`!
  set M_node : ℝ := (2 : ℝ) ^ r
  have hM_ge : 1 ≤ M_node := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  set δ : ℝ := s / (2 * M_node)
  have hδ_pos : 0 < δ := by positivity
  have hball_in : ∀ p ∈ Metric.ball w₀ δ ×ˢ Ico (0 : ℝ) s, p ∈ Metric.ball (w₀, (0 : ℝ)) s := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist p.1 w₀ < s := (Metric.mem_ball.mp hp.1).trans_le (by
      dsimp [δ]; rw [div_le_iff₀ (by positivity)]; nlinarith)
    have h2 : dist p.2 0 < s := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hp.2.1]; exact hp.2.2
    exact max_lt h1 h2
  -- Construct a smooth cutoff? Even simpler: define `f_res` on `ball w₀ δ ×ˢ Ici 0`?
  -- Since `reflectExtend` at `p.2 ∈ (-δ, 0)` evaluates at `c_j * p.2 ∈ (0, M_node * δ] = (0, s/2]`,
  -- we only need `reflectExtend` on `ball w₀ δ ×ˢ Ioo (-δ) δ` directly!
  let a := seeleyWeights r
  let c := seeleyNode r
  refine ⟨δ, reflectExtend a c f, hδ_pos, ?_, fun p hp => reflectExtend_eq_of_nonneg a c f hp.2.1⟩
  -- Restrict to `U := ball w₀ δ` and `Ioo (-δ) δ` by replacing `f` with `f_cut` on `Ici 0`,
  -- or apply `reflectExtend_contDiffOn` with `f`? Use a smooth bump `ψ : ℝ → ℝ` equal to `1` on `[0, s/2]`
  -- and `0` on `[3s/4, ∞)` so `fun p => ψ p.2 • f p` is `C^r` on all of `ball w₀ δ ×ˢ Ici 0`!
  let ψ : ℝ → ℝ := fun t =>
    expNegInvGlue (3 * s / 4 - t) / (expNegInvGlue (3 * s / 4 - t) + expNegInvGlue (t - s / 2))
  have hψ_den_pos : ∀ t : ℝ, 0 < expNegInvGlue (3 * s / 4 - t) + expNegInvGlue (t - s / 2) := by
    intro t
    by_cases ht : t < 3 * s / 4
    · linarith [expNegInvGlue.pos_of_pos (show 0 < 3 * s / 4 - t by linarith),
        expNegInvGlue.nonneg (t - s / 2)]
    · linarith [expNegInvGlue.nonneg (3 * s / 4 - t),
        expNegInvGlue.pos_of_pos (show 0 < t - s / 2 by linarith)]
  have hψ_cd : ContDiff ℝ r ψ :=
    ((expNegInvGlue.contDiff (n := (r : ℕ∞))).comp (contDiff_const.sub contDiff_id)).div
      (((expNegInvGlue.contDiff (n := (r : ℕ∞))).comp (contDiff_const.sub contDiff_id)).add
        ((expNegInvGlue.contDiff (n := (r : ℕ∞))).comp (contDiff_id.sub contDiff_const)))
      (fun t => (hψ_den_pos t).ne')
  have hψ_one : ∀ t ≤ s / 2, ψ t = 1 := fun t ht => by
    have h0 : expNegInvGlue (t - s / 2) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    have hp : 0 < expNegInvGlue (3 * s / 4 - t) := expNegInvGlue.pos_of_pos (by linarith)
    simp [ψ, h0, hp.ne']
  have hψ_zero : ∀ t ≥ 3 * s / 4, ψ t = 0 := fun t ht => by
    simp [ψ, expNegInvGlue.zero_of_nonpos (show 3 * s / 4 - t ≤ 0 by linarith)]
  let f_cut : W × ℝ → F := fun p => ψ p.2 • f p
  have hf_cut_cd : ContDiffOn ℝ r f_cut (Metric.ball w₀ δ ×ˢ Ici 0) := by
    intro p hp
    by_cases hlt : p.2 < s
    · have hp_s : p ∈ Metric.ball (w₀, (0 : ℝ)) s := hball_in p ⟨hp.1, hp.2, hlt⟩
      have hfp : ContDiffWithinAt ℝ r f {q : W × ℝ | 0 ≤ q.2} p := hsub ⟨hp_s, hp.2⟩
      have hfp' : ContDiffWithinAt ℝ r f (Metric.ball w₀ δ ×ˢ Ici 0) p :=
        hfp.mono fun q hq => hq.2
      exact ((hψ_cd.comp contDiff_snd).contDiffAt.contDiffWithinAt).smul hfp'
    · have hgt : 3 * s / 4 < p.2 := by linarith [not_lt.mp hlt]
      have hev : f_cut =ᶠ[𝓝 p] fun _ => (0 : F) := by
        have hopen : IsOpen ((univ : Set W) ×ˢ Ioi (3 * s / 4)) := isOpen_univ.prod isOpen_Ioi
        filter_upwards [hopen.mem_nhds ⟨trivial, hgt⟩] with q hq
        simp [f_cut, hψ_zero q.2 hq.2.le]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hext_cd : ContDiffOn ℝ r (reflectExtend a c f_cut) (Metric.ball w₀ δ ×ˢ univ) :=
    reflectExtend_contDiffOn (seeleyNode_neg r) r (seeleyWeights_spec r) Metric.isOpen_ball hf_cut_cd
  refine (hext_cd.mono (prod_mono_right (subset_univ _))).congr fun p hp => ?_
  by_cases h0 : 0 ≤ p.2
  · have hle : p.2 ≤ s / 2 := by
      have hδs : δ ≤ s / 2 := by dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith [hp.2.2]
    simp [reflectExtend, h0, f_cut, hψ_one p.2 hle]
  · simp only [reflectExtend, h0, ↓reduceIte, f_cut]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc_le : c j * p.2 ≤ s / 2 := by
      have hcj : -c j ≤ M_node := by
        dsimp [c, seeleyNode, M_node]
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_of_lt_succ j.isLt)
        linarith
      have hneg_p : -p.2 < δ := by linarith [hp.2.1]
      have h1 : c j * p.2 = (-c j) * (-p.2) := by ring
      rw [h1]
      calc (-c j) * (-p.2) ≤ M_node * δ := by nlinarith [seeleyNode_neg r j]
        _ = s / 2 := by dsimp [δ]; field_simp [show M_node ≠ 0 by positivity]
    simp [hψ_one (c j * p.2) hc_le]

/-! ### Section 2: Smooth radial cutoff via `expNegInvGlue` -/

/-- Smooth radial cutoff `χ_rad : E → ℝ` equal to `1` on `‖x‖ ≤ r/2` and `0` on `‖x‖ ≥ r`,
using `expNegInvGlue` on a Euclidean squared norm. -/
def smoothBump (s : ℝ) : ℝ :=
  expNegInvGlue (1 - s) / (expNegInvGlue (1 - s) + expNegInvGlue (s - 1 / 4))

lemma smoothBump_den_pos (s : ℝ) :
    0 < expNegInvGlue (1 - s) + expNegInvGlue (s - 1 / 4) := by
  by_cases hs : s < 1
  · linarith [expNegInvGlue.pos_of_pos (show 0 < 1 - s by linarith),
      expNegInvGlue.nonneg (s - 1 / 4)]
  · linarith [expNegInvGlue.nonneg (1 - s),
      expNegInvGlue.pos_of_pos (show 0 < s - 1 / 4 by linarith)]

lemma smoothBump_contDiff (r : ℕ) : ContDiff ℝ r smoothBump :=
  ((expNegInvGlue.contDiff (n := (r : ℕ∞))).comp (contDiff_const.sub contDiff_id)).div
    (((expNegInvGlue.contDiff (n := (r : ℕ∞))).comp (contDiff_const.sub contDiff_id)).add
      ((expNegInvGlue.contDiff (n := (r : ℕ∞))).comp (contDiff_id.sub contDiff_const)))
    (fun s => (smoothBump_den_pos s).ne')

lemma smoothBump_of_le {s : ℝ} (hs : s ≤ 1 / 4) : smoothBump s = 1 := by
  have h0 : expNegInvGlue (s - 1 / 4) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  have hp : 0 < expNegInvGlue (1 - s) := expNegInvGlue.pos_of_pos (by linarith)
  dsimp [smoothBump]; rw [h0, add_zero, div_self hp.ne']

lemma smoothBump_of_ge {s : ℝ} (hs : 1 ≤ s) : smoothBump s = 0 := by
  simp [smoothBump, expNegInvGlue.zero_of_nonpos (show 1 - s ≤ 0 by linarith)]

lemma smoothBump_mem_Icc (s : ℝ) : smoothBump s ∈ Icc (0 : ℝ) 1 := by
  have ha := expNegInvGlue.nonneg (1 - s)
  have hb := expNegInvGlue.nonneg (s - 1 / 4)
  have hd := smoothBump_den_pos s
  exact ⟨div_nonneg ha hd.le, (div_le_one hd).mpr (by linarith)⟩

/-- Given a finite-dimensional real normed space `E`, build a `C^∞` squared norm `q : E → ℝ`
equivalent to `‖·‖²` (pulled back from `EuclideanSpace ℝ (Fin d)`). -/
lemma exists_smooth_sq_norm (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ (q : E → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ ContDiff ℝ ∞ q ∧
      (∀ x, c₁ * ‖x‖ ^ 2 ≤ q x ∧ q x ≤ c₂ * ‖x‖ ^ 2) := by
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (b.equivFun.trans (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let q : E → ℝ := fun x => ‖e x‖ ^ 2
  have hq_cd : ContDiff ℝ ∞ q := by
    have heq : q = fun x => ∑ i : Fin (Module.finrank ℝ E), (e x i) ^ 2 := by
      ext x; simp [q, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [heq]
    exact ContDiff.sum fun i _ =>
      ((EuclideanSpace.proj i).comp e.toContinuousLinearMap).contDiff.pow 2
  have hup : ∀ x, ‖e x‖ ≤ ‖e.toContinuousLinearMap‖ * ‖x‖ := fun x =>
    e.toContinuousLinearMap.le_opNorm x
  have hlo : ∀ x, ‖x‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x‖ := fun x => by
    simpa using e.symm.toContinuousLinearMap.le_opNorm (e x)
  set M1 : ℝ := max 1 ‖e.symm.toContinuousLinearMap‖
  set M2 : ℝ := max 1 ‖e.toContinuousLinearMap‖
  refine ⟨q, M1⁻¹ ^ 2, M2 ^ 2, by positivity, by positivity, hq_cd, fun x => ⟨?_, ?_⟩⟩
  · have hx : ‖x‖ ≤ M1 * ‖e x‖ := (hlo x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have h1 : M1⁻¹ * ‖x‖ ≤ ‖e x‖ := by
      rw [inv_mul_le_iff₀ (by positivity : 0 < M1)]; exact hx
    calc M1⁻¹ ^ 2 * ‖x‖ ^ 2 = (M1⁻¹ * ‖x‖) ^ 2 := by ring
      _ ≤ ‖e x‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  · have hx : ‖e x‖ ≤ M2 * ‖x‖ := (hup x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    calc ‖e x‖ ^ 2 ≤ (M2 * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = M2 ^ 2 * ‖x‖ ^ 2 := by ring

/-- Smooth compactly supported cutoff `χ : E → ℝ` equal to `1` near `0`, `0` outside a small ball,
with `‖g x‖` and `‖fderiv ℝ g x‖` arbitrarily small when `f 0 = 0` and `fderiv ℝ f 0 = 0`. -/
theorem exists_small_cutoff {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (r : ℕ) {f : E → F} (hf : ContDiffAt ℝ (r + 1) f 0)
    (hf0 : f 0 = 0) (hdf0 : fderiv ℝ f 0 = 0) {α : ℝ} (hα : 0 < α) :
    ∃ (δ : ℝ) (g : E → F), 0 < δ ∧ ContDiff ℝ (r + 1) g ∧
      (∀ x ∈ Metric.ball 0 δ, g x = f x) ∧
      (∀ x, ‖g x‖ ≤ α) ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ α) ∧
      (∃ ρ : ℝ, 0 < ρ ∧ ∀ x, ρ ≤ ‖x‖ → g x = 0) := by
  -- Use Euclidean squared norm `q(x) = ∑ (e x i)^2` with explicit quadratic derivative bound
  -- `‖fderiv ℝ q x‖ ≤ 2 * M2^2 * ‖x‖`!
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (b.equivFun.trans (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let q : E → ℝ := fun x => ∑ i : Fin (Module.finrank ℝ E), (e x i) ^ 2
  have hq_cd : ContDiff ℝ ∞ q :=
    ContDiff.sum fun i _ =>
      ((EuclideanSpace.proj i).comp e.toContinuousLinearMap).contDiff.pow 2
  have hq_eq : ∀ x, q x = ‖e x‖ ^ 2 := fun x => by
    simp [q, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  set M1 : ℝ := max 1 ‖e.symm.toContinuousLinearMap‖
  set M2 : ℝ := max 1 ‖e.toContinuousLinearMap‖
  have hM1_pos : 0 < M1 := by positivity
  have hM2_pos : 0 < M2 := by positivity
  set c₁ : ℝ := M1⁻¹ ^ 2
  set c₂ : ℝ := M2 ^ 2
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hq_b : ∀ x, c₁ * ‖x‖ ^ 2 ≤ q x ∧ q x ≤ c₂ * ‖x‖ ^ 2 := fun x => by
    rw [hq_eq]
    constructor
    · have hlo : ‖x‖ ≤ M1 * ‖e x‖ := calc
        ‖x‖ = ‖e.symm (e x)‖ := by simp
        _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x‖ := e.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ M1 * ‖e x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      have h1 : M1⁻¹ * ‖x‖ ≤ ‖e x‖ := by rwa [inv_mul_le_iff₀ hM1_pos]
      calc c₁ * ‖x‖ ^ 2 = (M1⁻¹ * ‖x‖) ^ 2 := by dsimp [c₁]; ring
        _ ≤ ‖e x‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    · have hup : ‖e x‖ ≤ M2 * ‖x‖ :=
        (e.toContinuousLinearMap.le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      calc ‖e x‖ ^ 2 ≤ (M2 * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hup 2
        _ = c₂ * ‖x‖ ^ 2 := by dsimp [c₂]; ring
  have hq_fderiv_norm : ∀ x, ‖fderiv ℝ q x‖ ≤ 2 * c₂ * ‖x‖ := fun x => by
    let lin_q : E →L[ℝ] ℝ := ∑ i : Fin (Module.finrank ℝ E),
      (2 * e x i) • ((EuclideanSpace.proj i).comp e.toContinuousLinearMap)
    have hfd : HasFDerivAt q lin_q x := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have hi : HasFDerivAt (fun y : E => e y i)
          ((EuclideanSpace.proj i).comp e.toContinuousLinearMap) x :=
        ((EuclideanSpace.proj i).comp e.toContinuousLinearMap).hasFDerivAt
      have hsq : HasFDerivAt (fun y : E => (e y i) ^ 2)
          ((2 * e x i) • ((EuclideanSpace.proj i).comp e.toContinuousLinearMap)) x := by
        have hmul := hi.mul hi
        simp_rw [← pow_two] at hmul
        refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
        change e x i * e v i + e x i * e v i = (2 * e x i) * e v i; ring
      exact hsq
    rw [hfd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hlin_eq : lin_q v = ∑ i : Fin (Module.finrank ℝ E), (2 * e x i) * e v i := by
      simp [lin_q]
    rw [hlin_eq, Real.norm_eq_abs]
    have hcs : |∑ i : Fin (Module.finrank ℝ E), e x i * e v i| ≤ ‖e x‖ * ‖e v‖ := by
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |e x i|) (fun i => |e v i|)
      calc |∑ i, e x i * e v i|
          ≤ ∑ i, |e x i * e v i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |e x i| * |e v i| := by simp_rw [abs_mul]
        _ ≤ Real.sqrt (∑ i, |e x i| ^ 2) * Real.sqrt (∑ i, |e v i| ^ 2) := h1
        _ = ‖e x‖ * ‖e v‖ := by simp [EuclideanSpace.norm_eq, sq_abs]
    have hmul : ∑ i, (2 * e x i) * e v i = 2 * ∑ i, e x i * e v i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hx : ‖e x‖ ≤ M2 * ‖x‖ :=
      (e.toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hv : ‖e v‖ ≤ M2 * ‖v‖ :=
      (e.toContinuousLinearMap.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    calc 2 * |∑ i, e x i * e v i|
        ≤ 2 * (‖e x‖ * ‖e v‖) := by linarith
      _ ≤ 2 * ((M2 * ‖x‖) * (M2 * ‖v‖)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hx hv (norm_nonneg _) (by positivity)) (by norm_num)
      _ = 2 * c₂ * ‖x‖ * ‖v‖ := by dsimp [c₂]; ring
  -- Bound `|deriv smoothBump s| ≤ B` globally
  have hdB_cont : Continuous (fun s => |deriv smoothBump s|) :=
    ((smoothBump_contDiff 1).continuous_deriv le_rfl).abs
  obtain ⟨B_der, hB_der⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hdB_cont.continuousOn
  set B : ℝ := max 1 B_der
  have hB_pos : 0 < B := by positivity
  have hder_sb : ∀ s : ℝ, |deriv smoothBump s| ≤ B := fun s => by
    by_cases h0 : s < 0
    · have hev : smoothBump =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds (show s < 1 / 4 by linarith)] with t ht
        exact smoothBump_of_le ht.le
      rw [hev.deriv_eq]; simp [hB_pos.le]
    · by_cases h1 : 1 < s
      · have hev : smoothBump =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds h1] with t ht
          exact smoothBump_of_ge ht.le
        rw [hev.deriv_eq]; simp [hB_pos.le]
      · have := hB_der s ⟨not_lt.mp h0, not_lt.mp h1⟩
        rw [Real.norm_eq_abs, abs_abs] at this
        exact this.trans (le_max_right _ _)
  -- Choose `η` AFTER `B`, then `ρ` so `‖fderiv f x‖ ≤ η` on `ball 0 ρ`!
  set K_grad : ℝ := 1 + 2 * B * c₂ / c₁
  have hKg_pos : 0 < K_grad := by positivity
  set η : ℝ := α / K_grad
  have hη_pos : 0 < η := by positivity
  obtain ⟨s₀, hs₀, hfs⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by simp))
  have hdf_cont : ContinuousAt (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 0) (by simp)).continuousAt
  obtain ⟨ρ₁, hρ₁, hρ₁_b⟩ := Metric.continuousAt_iff.mp hdf_cont η hη_pos
  set ρ : ℝ := min (min (s₀ / 2) (ρ₁ / 2)) 1
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le_one : ρ ≤ 1 := min_le_right _ _
  let χ : E → ℝ := fun x => smoothBump (q x / (c₁ * ρ ^ 2))
  have hχ_cd : ContDiff ℝ (r + 1) χ :=
    (smoothBump_contDiff (r + 1)).comp ((hq_cd.of_le (by simp)).div_const _)
  have hχ_supp : ∀ x, ρ ≤ ‖x‖ → χ x = 0 := fun x hx => by
    apply smoothBump_of_ge
    rw [one_le_div (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hx 2) hc₁.le).trans (hq_b x).1
  set δ : ℝ := ρ * Real.sqrt (c₁ / (4 * c₂))
  have hδ_pos : 0 < δ := by positivity
  have hχ_one : ∀ x ∈ Metric.ball 0 δ, χ x = 1 := fun x hx => by
    apply smoothBump_of_le
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hxn : ‖x‖ < δ := by simpa [mem_ball_zero_iff] using hx
    have hsq : ‖x‖ ^ 2 ≤ ρ ^ 2 * (c₁ / (4 * c₂)) := by
      have := pow_le_pow_left₀ (norm_nonneg x) hxn.le 2
      rwa [show δ ^ 2 = ρ ^ 2 * (c₁ / (4 * c₂)) by dsimp [δ]; rw [mul_pow, Real.sq_sqrt (by positivity)]] at this
    calc q x * 4 ≤ c₂ * ‖x‖ ^ 2 * 4 := by linarith [(hq_b x).2]
      _ ≤ c₂ * (ρ ^ 2 * (c₁ / (4 * c₂))) * 4 := by nlinarith
      _ = 1 * (c₁ * ρ ^ 2) := by field_simp [hc₂.ne']
  let g : E → F := fun x => χ x • f x
  have hg_cd : ContDiff ℝ (r + 1) g := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hlt : ‖x‖ < s₀
    · exact hχ_cd.contDiffAt.smul (hfs (by simpa [mem_ball_zero_iff] using hlt))
    · have hgt : ρ < ‖x‖ := by
        have : ρ ≤ s₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have hev : g =ᶠ[𝓝 x] fun _ => (0 : F) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        simp [g, hχ_supp y hy.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hdf_le : ∀ x, ‖x‖ ≤ ρ → ‖fderiv ℝ f x‖ ≤ η := fun x hx => by
    have hlt : dist x 0 < ρ₁ := by
      rw [dist_zero_right]
      have : ρ ≤ ρ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have := hρ₁_b hlt
    rw [hdf0, dist_zero_right] at this
    exact this.le
  have hf_le : ∀ x, ‖x‖ ≤ ρ → ‖f x‖ ≤ η * ‖x‖ := fun x hx => by
    have hconv : Convex ℝ (Metric.closedBall (0 : E) ρ) := convex_closedBall 0 ρ
    have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := f) (f' := fderiv ℝ f) (C := η)
      (fun y hy => by
        have hy_s : y ∈ Metric.ball (0 : E) s₀ := by
          rw [mem_ball_zero_iff]
          have h1 : ‖y‖ ≤ ρ := by simpa [mem_closedBall_zero_iff] using hy
          have h2 : ρ ≤ s₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        exact ((hfs hy_s).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => hdf_le y (by simpa [mem_closedBall_zero_iff] using hy))
      (Metric.mem_closedBall_self hρ_pos.le)
      (by simpa [mem_closedBall_zero_iff] using hx)
    simpa [hf0] using hmvt
  have hderiv_lt : ∀ y : E, ‖y‖ < ρ → ‖fderiv ℝ g y‖ ≤ α := fun y hy => by
    have hys : y ∈ Metric.ball (0 : E) s₀ := by
      rw [mem_ball_zero_iff]
      have : ρ ≤ s₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hfd_χ : HasFDerivAt χ
        ((deriv smoothBump (q y / (c₁ * ρ ^ 2)) / (c₁ * ρ ^ 2)) • fderiv ℝ q y) y := by
      have h1 : HasFDerivAt (fun w => q w / (c₁ * ρ ^ 2)) ((c₁ * ρ ^ 2)⁻¹ • fderiv ℝ q y) y := by
        have hq' := ((hq_cd.differentiable (by simp)) y).hasFDerivAt.const_smul (c₁ * ρ ^ 2)⁻¹
        have heq : (fun w => q w / (c₁ * ρ ^ 2)) = fun w => (c₁ * ρ ^ 2)⁻¹ • q w :=
          funext fun w => by simp [div_eq_inv_mul]
        rw [heq]; exact hq'
      have h2 := (((smoothBump_contDiff 1).differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0))
        (q y / (c₁ * ρ ^ 2))).hasDerivAt.comp_hasFDerivAt y h1
      exact h2.congr_fderiv (ContinuousLinearMap.ext fun v => by
        change deriv smoothBump (q y / (c₁ * ρ ^ 2)) • ((c₁ * ρ ^ 2)⁻¹ * fderiv ℝ q y v) =
          (deriv smoothBump (q y / (c₁ * ρ ^ 2)) / (c₁ * ρ ^ 2)) * fderiv ℝ q y v
        simp only [smul_eq_mul, div_eq_mul_inv]; ring)
    have hfd_g : HasFDerivAt g
        (χ y • fderiv ℝ f y + (deriv smoothBump (q y / (c₁ * ρ ^ 2)) / (c₁ * ρ ^ 2)) •
          (fderiv ℝ q y).smulRight (f y)) y := by
      have hf_at : HasFDerivAt f (fderiv ℝ f y) y :=
        ((hfs hys).differentiableAt (by simp)).hasFDerivAt
      refine (hfd_χ.smul hf_at).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      exact congrArg (χ y • fderiv ℝ f y v + ·)
        (smul_smul (deriv smoothBump (q y / (c₁ * ρ ^ 2)) / (c₁ * ρ ^ 2)) (fderiv ℝ q y v) (f y)).symm
    rw [hfd_g.fderiv]
    have hχm := smoothBump_mem_Icc (q y / (c₁ * ρ ^ 2))
    have hterm1 : ‖χ y • fderiv ℝ f y‖ ≤ η := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχm.1]
      calc χ y * ‖fderiv ℝ f y‖ ≤ 1 * η :=
            mul_le_mul hχm.2 (hdf_le y hy.le) (norm_nonneg _) zero_le_one
        _ = η := one_mul η
    have hterm2 : ‖(deriv smoothBump (q y / (c₁ * ρ ^ 2)) / (c₁ * ρ ^ 2)) •
        (fderiv ℝ q y).smulRight (f y)‖ ≤ (2 * B * c₂ / c₁) * η := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < c₁ * ρ ^ 2)]
      have hsr : ‖(fderiv ℝ q y).smulRight (f y)‖ ≤ ‖fderiv ℝ q y‖ * ‖f y‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
          rw [ContinuousLinearMap.smulRight_apply, norm_smul]
          calc ‖fderiv ℝ q y v‖ * ‖f y‖
              ≤ (‖fderiv ℝ q y‖ * ‖v‖) * ‖f y‖ :=
                mul_le_mul_of_nonneg_right ((fderiv ℝ q y).le_opNorm v) (norm_nonneg _)
            _ = ‖fderiv ℝ q y‖ * ‖f y‖ * ‖v‖ := by ring
      calc |deriv smoothBump (q y / (c₁ * ρ ^ 2))| / (c₁ * ρ ^ 2) *
            ‖(fderiv ℝ q y).smulRight (f y)‖
          ≤ (B / (c₁ * ρ ^ 2)) * (‖fderiv ℝ q y‖ * ‖f y‖) :=
            mul_le_mul (div_le_div_of_nonneg_right (hder_sb _) (by positivity))
              hsr (norm_nonneg _) (by positivity)
        _ ≤ (B / (c₁ * ρ ^ 2)) * ((2 * c₂ * ‖y‖) * (η * ‖y‖)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (hq_fderiv_norm y) (hf_le y hy.le)
              (norm_nonneg _) (by positivity)) (by positivity)
        _ ≤ (B / (c₁ * ρ ^ 2)) * (2 * c₂ * η * ρ ^ 2) := by
            have hsq : ‖y‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy.le 2
            have heq : (2 * c₂ * ‖y‖) * (η * ‖y‖) = 2 * c₂ * η * ‖y‖ ^ 2 := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
        _ = (2 * B * c₂ / c₁) * η := by field_simp [hc₁.ne', hρ_pos.ne']
    calc ‖χ y • fderiv ℝ f y + (deriv smoothBump (q y / (c₁ * ρ ^ 2)) / (c₁ * ρ ^ 2)) •
            (fderiv ℝ q y).smulRight (f y)‖
        ≤ η + (2 * B * c₂ / c₁) * η := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      _ = K_grad * η := by dsimp [K_grad]; ring
      _ = α := mul_div_cancel₀ α hKg_pos.ne'
  refine ⟨δ, g, hδ_pos, hg_cd, fun x hx => by simp [g, hχ_one x hx], ?_, ?_,
    ⟨ρ, hρ_pos, fun x hx => by simp [g, hχ_supp x hx]⟩⟩
  · intro x
    by_cases hx : ‖x‖ ≤ ρ
    · have hχm := smoothBump_mem_Icc (q x / (c₁ * ρ ^ 2))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχm.1]
      calc χ x * ‖f x‖ ≤ 1 * (η * ‖x‖) :=
            mul_le_mul hχm.2 (hf_le x hx) (norm_nonneg _) zero_le_one
        _ ≤ η * 1 := by nlinarith [hρ_le_one, hη_pos]
        _ = α / K_grad := by ring
        _ ≤ α := div_le_self hα.le (by
            have : 0 ≤ 2 * B * c₂ / c₁ := by positivity
            dsimp [K_grad]; linarith)
    · rw [show g x = 0 by simp [g, hχ_supp x (not_le.mp hx).le], norm_zero]; exact hα.le
  · intro x
    by_cases hx : ‖x‖ < ρ
    · exact hderiv_lt x hx
    · by_cases hgt : ρ < ‖x‖
      · have hev : g =ᶠ[𝓝 x] fun _ => (0 : F) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
          simp [g, hχ_supp y hy.le]
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact hα.le
      · have hxn : ‖x‖ = ρ := le_antisymm (not_lt.mp hgt) (not_lt.mp hx)
        have hseq : Tendsto (fun n : ℕ => (1 - (1 : ℝ) / ((n : ℝ) + 2)) • x) atTop (𝓝 x) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)).congr (fun n => by
              change 1 / (↑(n + 1) + (1 : ℝ)) = 1 / (↑n + 2)
              push_cast; ring)
          have h2 : Tendsto (fun n : ℕ => (1 - (1 : ℝ) / ((n : ℝ) + 2)) • x) atTop
              (𝓝 ((1 - (0 : ℝ)) • x)) :=
            (tendsto_const_nhds.sub h1).smul_const x
          simpa using h2
        have hcont_g : Continuous (fun y => ‖fderiv ℝ g y‖) :=
          ((hg_cd.fderiv_right (m := 0) (by simp)).continuous).norm
        refine le_of_tendsto (hcont_g.continuousAt.tendsto.comp hseq) (Eventually.of_forall fun n => ?_)
        have hpos_coef : 0 < 1 - (1 : ℝ) / ((n : ℝ) + 2) := by
          have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          linarith
        have hlt_n : ‖(1 - (1 : ℝ) / ((n : ℝ) + 2)) • x‖ < ρ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos_coef, hxn]
          nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
        exact hderiv_lt _ hlt_n

/-! ### Section 3: Finite-sum Lyapunov adapted norm and hyperbolic spectral splitting -/

/-- Finite-sum Lyapunov adapted norm `∑_{k<N} λ^{-k} ‖T^k x‖`. -/
def adaptedNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) (lam : ℝ) (N : ℕ) (x : V) : ℝ :=
  ∑ k ∈ Finset.range N, lam⁻¹ ^ k * ‖(T ^ k) x‖

lemma adaptedNorm_nonneg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) (x : V) :
    0 ≤ adaptedNorm T lam N x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) _) (norm_nonneg _)

lemma norm_le_adaptedNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 0 < N) (x : V) :
    ‖x‖ ≤ adaptedNorm T lam N x := by
  have hmem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
  have := Finset.single_le_sum (f := fun k => lam⁻¹ ^ k * ‖(T ^ k) x‖)
    (fun _ _ => mul_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) _) (norm_nonneg _)) hmem
  change ‖x‖ ≤ ∑ k ∈ Finset.range N, lam⁻¹ ^ k * ‖(T ^ k) x‖
  simpa using this

lemma adaptedNorm_le_mul_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) (x : V) :
    adaptedNorm T lam N x ≤ (∑ k ∈ Finset.range N, lam⁻¹ ^ k * ‖T ^ k‖) * ‖x‖ := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  calc lam⁻¹ ^ k * ‖(T ^ k) x‖ ≤ lam⁻¹ ^ k * (‖T ^ k‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((T ^ k).le_opNorm x) (pow_nonneg (inv_nonneg.mpr hlam.le) _)
    _ = lam⁻¹ ^ k * ‖T ^ k‖ * ‖x‖ := by ring

lemma adaptedNorm_add_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) (x y : V) :
    adaptedNorm T lam N (x + y) ≤ adaptedNorm T lam N x + adaptedNorm T lam N y := by
  unfold adaptedNorm; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (inv_nonneg.mpr hlam.le) _)

lemma adaptedNorm_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) {lam : ℝ} (_hlam : 0 < lam) (N : ℕ) (c : ℝ) (x : V) :
    adaptedNorm T lam N (c • x) = |c| * adaptedNorm T lam N x := by
  unfold adaptedNorm; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, norm_smul, Real.norm_eq_abs]; ring

/-- Key 3-line contraction inequality: if `‖T^N‖ ≤ lam^N`, then `‖T x‖_ad ≤ lam * ‖x‖_ad`. -/
lemma adaptedNorm_contraction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (_hN : 0 < N)
    (hpow : ‖T ^ N‖ ≤ lam ^ N) (x : V) :
    adaptedNorm T lam N (T x) ≤ lam * adaptedNorm T lam N x := by
  have hshift : adaptedNorm T lam N (T x) =
      lam * (∑ k ∈ Finset.range N, lam⁻¹ ^ (k + 1) * ‖(T ^ (k + 1)) x‖) := by
    unfold adaptedNorm; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (T ^ k) (T x) = (T ^ (k + 1)) x := by
      change (T ^ k * T) x = (T ^ (k + 1)) x; rw [pow_succ]
    rw [h1, pow_succ' lam⁻¹ k]
    field_simp [hlam.ne']
  have htel : ∑ k ∈ Finset.range N, lam⁻¹ ^ (k + 1) * ‖(T ^ (k + 1)) x‖ + ‖x‖ =
      adaptedNorm T lam N x + lam⁻¹ ^ N * ‖(T ^ N) x‖ := by
    have h1 := Finset.sum_range_succ (fun k => lam⁻¹ ^ k * ‖(T ^ k) x‖) N
    have h2 := Finset.sum_range_succ' (fun k => lam⁻¹ ^ k * ‖(T ^ k) x‖) N
    simp only [pow_zero, one_mul, one_apply_eq_self] at h2
    unfold adaptedNorm; linarith
  have hlast : lam⁻¹ ^ N * ‖(T ^ N) x‖ ≤ ‖x‖ := by
    calc lam⁻¹ ^ N * ‖(T ^ N) x‖
        ≤ lam⁻¹ ^ N * (‖T ^ N‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((T ^ N).le_opNorm x) (by positivity)
      _ ≤ lam⁻¹ ^ N * (lam ^ N * ‖x‖) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg x)) (by positivity)
      _ = (lam⁻¹ * lam) ^ N * ‖x‖ := by rw [mul_pow]; ring
      _ = ‖x‖ := by rw [inv_mul_cancel₀ hlam.ne', one_pow, one_mul]
  rw [hshift]
  exact mul_le_mul_of_nonneg_left (by linarith) hlam.le

/-- From Gelfand's formula, if `spectralRadius ℂ A < r`, there exists `N ≥ 1` with `‖A^N‖ ≤ r^N`. -/
lemma exists_pow_norm_le_of_spectralRadius_lt {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A : V →L[ℂ] V) {r : ℝ} (hr : 0 < r)
    (hspec : spectralRadius ℂ A < ENNReal.ofReal r) :
    ∃ N : ℕ, 0 < N ∧ ‖A ^ N‖ ≤ r ^ N := by
  have : CompleteSpace (V →L[ℂ] V) := FiniteDimensional.completeSpace ℂ _
  have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ))) < ENNReal.ofReal r :=
    htend.eventually (gt_mem_nhds hspec)
  obtain ⟨N, hN⟩ := (hev.and (eventually_ge_atTop (1 : ℕ))).exists
  refine ⟨N, hN.2, ?_⟩
  have hlt : ‖A ^ N‖ ^ (1 / (N : ℝ)) < r :=
    (ENNReal.ofReal_lt_ofReal_iff hr).mp hN.1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.2
  calc ‖A ^ N‖ = (‖A ^ N‖ ^ (1 / (N : ℝ))) ^ (N : ℝ) := by
        rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hNpos.ne', Real.rpow_one]
    _ = (‖A ^ N‖ ^ (1 / (N : ℝ))) ^ N := Real.rpow_natCast _ N
    _ ≤ r ^ N := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hlt.le N

/-- Convert a real matrix `M : Matrix (Fin m) (Fin m) ℝ` to its complexified CLM on `Fin m → ℂ`. -/
def complexifyCLM {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
  (Matrix.toLin' (M.map Complex.ofReal)).toContinuousLinearMap

/-- Real part of a complex vector `v : Fin m → ℂ`. -/
def vecRe {m : ℕ} (v : Fin m → ℂ) : Fin m → ℝ := fun i => (v i).re
/-- Complex conjugation on `Fin m → ℂ`. -/
def vecConj {m : ℕ} (v : Fin m → ℂ) : Fin m → ℂ := fun i => starRingEnd ℂ (v i)

lemma complexifyCLM_apply_re_im {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℂ) :
    (fun i => (complexifyCLM M v i).re) = M.mulVec (fun i => (v i).re) ∧
      (fun i => (complexifyCLM M v i).im) = M.mulVec (fun i => (v i).im) := by
  constructor <;> (ext i; simp [complexifyCLM, Matrix.mulVec, dotProduct,
    Matrix.toLin'_apply, Matrix.map_apply, Complex.re_sum, Complex.im_sum])

lemma complexifyCLM_conj {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℂ) :
    complexifyCLM M (vecConj v) = vecConj (complexifyCLM M v) := by
  ext i
  simp [complexifyCLM, vecConj, Matrix.mulVec, dotProduct, Matrix.toLin'_apply, Matrix.map_apply,
    map_sum, map_mul]

set_option maxHeartbeats 600000 in
/-- Hyperbolic splitting of a real linear map `L : E_h →L[ℝ] E_h` with no eigenvalues on `|μ| = 1`.
Splits `E_h = E_s ⊕ E_u` into `L`-invariant subspaces with `L|_{E_u}` invertible, and gives
`lam ∈ (0, 1)` and `N ≥ 1` with `‖D_s^N‖ ≤ lam^N` and `‖(D_u⁻¹)^N‖ ≤ lam^N`. -/
theorem exists_hyperbolic_splitting {E_h : Type}
    [NormedAddCommGroup E_h] [NormedSpace ℝ E_h] [FiniteDimensional ℝ E_h]
    (L : E_h →L[ℝ] E_h)
    (hhyp : ∀ (x y : ℝ) (a b : E_h), x ^ 2 + y ^ 2 = 1 →
      L a = x • a - y • b → L b = y • a + x • b → a = 0 ∧ b = 0) :
    ∃ (E_s E_u : Submodule ℝ E_h) (lam : ℝ) (N : ℕ),
      IsCompl E_s E_u ∧ 0 < lam ∧ lam < 1 ∧ 0 < N ∧
      (∀ x ∈ E_s, L x ∈ E_s) ∧ (∀ x ∈ E_u, L x ∈ E_u) ∧
      ∃ (D_s : E_s →L[ℝ] E_s) (D_u : E_u ≃L[ℝ] E_u),
        (∀ x : E_s, (D_s x : E_h) = L x) ∧
        (∀ x : E_u, (D_u x : E_h) = L x) ∧
        ‖D_s ^ N‖ ≤ lam ^ N ∧ ‖D_u.symm.toContinuousLinearMap ^ N‖ ≤ lam ^ N := by
  let m := Module.finrank ℝ E_h
  let b := Module.finBasis ℝ E_h
  let e : (Fin m → ℝ) ≃L[ℝ] E_h := b.equivFun.symm.toContinuousLinearEquiv
  let M : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix b b L.toLinearMap
  have hML : ∀ x : Fin m → ℝ, e (M.mulVec x) = L (e x) := fun x => by
    have := LinearMap.toMatrix_mulVec_repr b b L.toLinearMap (e x)
    apply e.symm.injective
    rw [e.symm_apply_apply]; ext i
    have hi := congrFun this i
    simpa [M, e, Module.Basis.equivFun] using hi
  let A_clm : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := complexifyCLM M
  let A : Module.End ℂ (Fin m → ℂ) := A_clm.toLinearMap
  have hA_no_unit : ∀ μ : ℂ, ‖μ‖ = 1 → A.genEigenspace μ ⊤ = ⊥ := by
    intro μ hμ; by_contra hne
    have hne1 : A.eigenspace μ ≠ ⊥ := by
      intro h1; apply hne
      rw [eq_bot_iff]; intro v hv
      obtain ⟨k, hk⟩ := Module.End.mem_maxGenEigenspace A μ v |>.mp hv
      induction k with
      | zero => simpa using hk
      | succ k ih =>
        have hw : (A - μ • (1 : Module.End ℂ (Fin m → ℂ))) (((A - μ • 1) ^ k) v) = 0 := by
          rw [← mul_apply_eq_comp, ← pow_succ']; exact hk
        have hw0 : ((A - μ • 1) ^ k) v = 0 := by
          have : ((A - μ • 1) ^ k) v ∈ A.eigenspace μ :=
            Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hw)
          rw [h1] at this; exact this
        exact ih hw0
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne1
    have hv_eig : A_clm v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have hre_im := complexifyCLM_apply_re_im M v
    have h1 : M.mulVec (vecRe v) = μ.re • vecRe v - μ.im • (fun i => (v i).im) := by
      ext i
      have hre := congrFun hre_im.1 i
      have he := congrArg Complex.re (congrFun hv_eig i)
      simp only [vecRe, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re] at he ⊢
      exact hre.symm.trans he
    have h2 : M.mulVec (fun i => (v i).im) = μ.im • vecRe v + μ.re • (fun i => (v i).im) := by
      ext i
      have him := congrFun hre_im.2 i
      have he := congrArg Complex.im (congrFun hv_eig i)
      simp only [vecRe, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_im] at he ⊢
      rw [← him]; change (A_clm v i).im = _; linarith
    have hsq : μ.re ^ 2 + μ.im ^ 2 = 1 := by
      have := congrArg (fun t : ℝ => t ^ 2) hμ
      rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    have hzero := hhyp μ.re μ.im (e (vecRe v)) (e (fun i => (v i).im)) hsq
      (by rw [← hML, h1, map_sub, map_smul, map_smul])
      (by rw [← hML, h2, map_add, map_smul, map_smul])
    apply hv_ne; ext i; apply Complex.ext
    · exact congrFun (e.injective (hzero.1.trans (map_zero e).symm)) i
    · exact congrFun (e.injective (hzero.2.trans (map_zero e).symm)) i
  -- Stable and unstable complex generalized eigenspace sums
  let WsC : Submodule ℂ (Fin m → ℂ) := ⨆ μ : {μ : ℂ // ‖μ‖ < 1}, A.maxGenEigenspace μ.1
  let WuC : Submodule ℂ (Fin m → ℂ) := ⨆ μ : {μ : ℂ // 1 < ‖μ‖}, A.maxGenEigenspace μ.1
  have hsup_top : WsC ⊔ WuC = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top A]
    refine iSup_le fun μ => ?_
    rcases lt_trichotomy ‖μ‖ 1 with hlt | heq | hgt
    · exact le_trans (le_iSup (fun μ' : {μ : ℂ // ‖μ‖ < 1} => A.maxGenEigenspace μ'.1) ⟨μ, hlt⟩)
        le_sup_left
    · change A.genEigenspace μ ⊤ ≤ _; rw [hA_no_unit μ heq]; exact bot_le
    · exact le_trans (le_iSup (fun μ' : {μ : ℂ // 1 < ‖μ‖} => A.maxGenEigenspace μ'.1) ⟨μ, hgt⟩)
        le_sup_right
  have hdisj : Disjoint WsC WuC := by
    have hind : iSupIndep A.maxGenEigenspace := Module.End.independent_genEigenspace A ⊤
    have h1 := hind.disjoint_biSup_biSup (s := {μ : ℂ | ‖μ‖ < 1}) (t := {μ : ℂ | 1 < ‖μ‖})
      (Set.disjoint_left.mpr fun μ h1' h2' => by
        change ‖μ‖ < 1 at h1'; change 1 < ‖μ‖ at h2'; linarith)
    simpa [WsC, WuC, iSup_subtype] using h1
  have hconj_mem : ∀ (μ : ℂ) (k : ℕ) (v : Fin m → ℂ),
      ((A - μ • (1 : Module.End ℂ (Fin m → ℂ))) ^ k) v = 0 →
      ((A - (starRingEnd ℂ μ) • (1 : Module.End ℂ (Fin m → ℂ))) ^ k) (vecConj v) = 0 := by
    intro μ k v hv
    have hiter : ∀ j (w : Fin m → ℂ),
        ((A - (starRingEnd ℂ μ) • (1 : Module.End ℂ (Fin m → ℂ))) ^ j) (vecConj w) =
          vecConj (((A - μ • (1 : Module.End ℂ (Fin m → ℂ))) ^ j) w) := by
      intro j w; induction j generalizing w with
      | zero => simp
      | succ j ihj =>
        rw [pow_succ', mul_apply_eq_comp, ihj, pow_succ', mul_apply_eq_comp]
        ext i
        have hAc := congrFun (complexifyCLM_conj M (((A - μ • 1) ^ j) w)) i
        simpa [A, A_clm, vecConj, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_mul] using hAc
    rw [hiter, hv]; ext i; simp [vecConj]
  let ι : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℂ) :=
    { toFun := fun x i => (x i : ℂ)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  let Es0 : Submodule ℝ (Fin m → ℝ) := (WsC.restrictScalars ℝ).comap ι
  let Eu0 : Submodule ℝ (Fin m → ℝ) := (WuC.restrictScalars ℝ).comap ι
  have hA_ι : ∀ x : Fin m → ℝ, A_clm (ι x) = ι (M.mulVec x) := fun x => by
    ext i; apply Complex.ext
    · simpa [ι, A_clm] using congrFun (complexifyCLM_apply_re_im M (ι x)).1 i
    · have him : (fun j => (ι x j).im) = 0 := by ext j; simp [ι]
      have h2 := congrFun (complexifyCLM_apply_re_im M (ι x)).2 i
      rw [him] at h2; simpa [ι, A_clm] using h2
  have hWs_inv : ∀ v ∈ WsC, A_clm v ∈ WsC := by
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | mem μ w hw =>
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A μ.1 w).mp hw
      refine Submodule.mem_iSup_of_mem μ ((Module.End.mem_maxGenEigenspace A μ.1 (A_clm w)).mpr ⟨k, ?_⟩)
      have hc : Commute (A - μ.1 • (1 : Module.End ℂ (Fin m → ℂ))) A :=
        (Commute.refl A).sub_left ((Commute.one_left A).smul_left μ.1)
      have hcomm : ((A - μ.1 • (1 : Module.End ℂ (Fin m → ℂ))) ^ k) (A w) =
          A (((A - μ.1 • 1) ^ k) w) :=
        congrArg (fun f : Module.End ℂ (Fin m → ℂ) => f w) (hc.pow_left k)
      change ((A - μ.1 • 1) ^ k) (A w) = 0
      rw [hcomm, hk, map_zero]
    | zero => simp
    | add v₁ v₂ _ _ ih₁ ih₂ => rw [map_add]; exact WsC.add_mem ih₁ ih₂
  have hWu_inv : ∀ v ∈ WuC, A_clm v ∈ WuC := by
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | mem μ w hw =>
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A μ.1 w).mp hw
      refine Submodule.mem_iSup_of_mem μ ((Module.End.mem_maxGenEigenspace A μ.1 (A_clm w)).mpr ⟨k, ?_⟩)
      have hc : Commute (A - μ.1 • (1 : Module.End ℂ (Fin m → ℂ))) A :=
        (Commute.refl A).sub_left ((Commute.one_left A).smul_left μ.1)
      have hcomm : ((A - μ.1 • 1) ^ k) (A w) = A (((A - μ.1 • 1) ^ k) w) :=
        congrArg (fun f : Module.End ℂ (Fin m → ℂ) => f w) (hc.pow_left k)
      change ((A - μ.1 • 1) ^ k) (A w) = 0
      rw [hcomm, hk, map_zero]
    | zero => simp
    | add v₁ v₂ _ _ ih₁ ih₂ => rw [map_add]; exact WuC.add_mem ih₁ ih₂
  have hcompl0 : IsCompl Es0 Eu0 := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]; intro x ⟨hxs, hxu⟩
      have h0 : ι x ∈ WsC ⊓ WuC := ⟨hxs, hxu⟩
      rw [hdisj.eq_bot] at h0
      ext i
      have hi : (x i : ℂ) = 0 := congrFun h0 i
      exact_mod_cast hi
    · rw [codisjoint_iff, eq_top_iff]; intro x _
      have hx : ι x ∈ WsC ⊔ WuC := by rw [hsup_top]; trivial
      obtain ⟨ws, hws, wu, hwu, hsum⟩ := Submodule.mem_sup.mp hx
      have hconj_s : vecConj ws ∈ WsC := by
        clear hsum hwu wu
        induction hws using Submodule.iSup_induction' with
        | mem μ v hv =>
          obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A μ.1 v).mp hv
          refine Submodule.mem_iSup_of_mem ⟨starRingEnd ℂ μ.1, by simpa using μ.2⟩ ?_
          exact (Module.End.mem_maxGenEigenspace A _ _).mpr ⟨k, hconj_mem μ.1 k v hk⟩
        | zero =>
          have : vecConj (0 : Fin m → ℂ) = 0 := by ext i; simp [vecConj]
          rw [this]; exact WsC.zero_mem
        | add v₁ v₂ _ _ ih₁ ih₂ =>
          have : vecConj (v₁ + v₂) = vecConj v₁ + vecConj v₂ := by ext i; simp [vecConj]
          rw [this]; exact WsC.add_mem ih₁ ih₂
      have hconj_u : vecConj wu ∈ WuC := by
        clear hsum hws hconj_s ws
        induction hwu using Submodule.iSup_induction' with
        | mem μ v hv =>
          obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A μ.1 v).mp hv
          refine Submodule.mem_iSup_of_mem ⟨starRingEnd ℂ μ.1, by simpa using μ.2⟩ ?_
          exact (Module.End.mem_maxGenEigenspace A _ _).mpr ⟨k, hconj_mem μ.1 k v hk⟩
        | zero =>
          have : vecConj (0 : Fin m → ℂ) = 0 := by ext i; simp [vecConj]
          rw [this]; exact WuC.zero_mem
        | add v₁ v₂ _ _ ih₁ ih₂ =>
          have : vecConj (v₁ + v₂) = vecConj v₁ + vecConj v₂ := by ext i; simp [vecConj]
          rw [this]; exact WuC.add_mem ih₁ ih₂
      refine Submodule.mem_sup.mpr ⟨vecRe ws, ?_, vecRe wu, ?_, ?_⟩
      · change ι (vecRe ws) ∈ WsC
        have : ι (vecRe ws) = ((1 / 2 : ℂ) • (ws + vecConj ws)) := by
          ext i; simp [ι, vecRe, vecConj, Complex.add_conj]
        rw [this]; exact WsC.smul_mem _ (WsC.add_mem hws hconj_s)
      · change ι (vecRe wu) ∈ WuC
        have : ι (vecRe wu) = ((1 / 2 : ℂ) • (wu + vecConj wu)) := by
          ext i; simp [ι, vecRe, vecConj, Complex.add_conj]
        rw [this]; exact WuC.smul_mem _ (WuC.add_mem hwu hconj_u)
      · ext i; have := congrArg Complex.re (congrFun hsum i)
        simpa [ι, vecRe] using this
  let E_s : Submodule ℝ E_h := Es0.map e.toLinearMap
  let E_u : Submodule ℝ E_h := Eu0.map e.toLinearMap
  have hcompl : IsCompl E_s E_u := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]; rintro _ ⟨⟨xs, hxs, rfl⟩, ⟨xu, hxu, heq⟩⟩
      have h0 : xs = xu := e.injective heq.symm
      have : xs ∈ Es0 ⊓ Eu0 := ⟨hxs, h0 ▸ hxu⟩
      rw [hcompl0.1.eq_bot] at this
      have hxs0 : xs = 0 := this
      change e xs = 0; rw [hxs0, map_zero]
    · rw [codisjoint_iff, eq_top_iff]; intro y _
      have : e.symm y ∈ Es0 ⊔ Eu0 := by rw [hcompl0.2.eq_top]; trivial
      obtain ⟨xs, hxs, xu, hxu, hsum⟩ := Submodule.mem_sup.mp this
      exact Submodule.mem_sup.mpr ⟨e xs, ⟨xs, hxs, rfl⟩, e xu, ⟨xu, hxu, rfl⟩,
        by rw [← map_add, hsum, e.apply_symm_apply]⟩
  have hEs_inv : ∀ y ∈ E_s, L y ∈ E_s := by
    rintro _ ⟨xs, hxs, rfl⟩
    refine ⟨M.mulVec xs, ?_, hML xs⟩
    change ι (M.mulVec xs) ∈ WsC; rw [← hA_ι]; exact hWs_inv _ hxs
  have hEu_inv : ∀ y ∈ E_u, L y ∈ E_u := by
    rintro _ ⟨xu, hxu, rfl⟩
    refine ⟨M.mulVec xu, ?_, hML xu⟩
    change ι (M.mulVec xu) ∈ WuC; rw [← hA_ι]; exact hWu_inv _ hxu
  -- Restrict `A_clm` to `WsC` and `WuC` to apply `spectralRadius_lt_of_forall_lt`!
  let AsC : WsC →L[ℂ] WsC :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => ⟨A_clm v.1, hWs_inv v.1 v.2⟩
        map_add' := fun v w => Subtype.ext (map_add A_clm v.1 w.1)
        map_smul' := fun c v => Subtype.ext (map_smul A_clm c v.1) }
  let AuC_lm : Module.End ℂ WuC :=
    { toFun := fun v => ⟨A_clm v.1, hWu_inv v.1 v.2⟩
      map_add' := fun v w => Subtype.ext (map_add A_clm v.1 w.1)
      map_smul' := fun c v => Subtype.ext (map_smul A_clm c v.1) }
  have hAuC_inj : Function.Injective AuC_lm := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hv0 : A_clm v.1 = 0 := congrArg Subtype.val hv
    have hmem0 : v.1 ∈ A.genEigenspace 0 ⊤ :=
      Module.End.mem_genEigenspace_top.mpr ⟨1, by simpa [A] using hv0⟩
    have hle0 : A.genEigenspace 0 ⊤ ≤ WsC :=
      le_iSup (fun μ' : {μ : ℂ // ‖μ‖ < 1} => A.genEigenspace μ'.1 ⊤) ⟨0, by norm_num⟩
    have : v.1 ∈ WsC ⊓ WuC := ⟨hle0 hmem0, v.2⟩
    rw [hdisj.eq_bot] at this; exact Subtype.ext this
  let AuC_equiv : WuC ≃L[ℂ] WuC :=
    (LinearEquiv.ofBijective AuC_lm
      ⟨hAuC_inj, LinearMap.injective_iff_surjective.mp hAuC_inj⟩).toContinuousLinearEquiv
  -- Eigenvalue norm bounds on `WsC` (`< 1`) and `WuC` (`> 1`) → `spectralRadius < 1`!
  have hAs_spec : spectralRadius ℂ AsC < 1 := by
    have : CompleteSpace (WsC →L[ℂ] WsC) := FiniteDimensional.completeSpace ℂ _
    by_cases hsub : Subsingleton WsC
    · have : spectrum ℂ AsC = ∅ := by
        ext μ; simp only [mem_empty_iff_false, iff_false]
        intro hμ; apply hμ
        exact ⟨⟨0, 0, ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _,
          ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩,
          ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩
      simp [spectralRadius]
    · have : Nontrivial WsC := not_subsingleton_iff_nontrivial.mp hsub
      have hlt : ∀ μ ∈ spectrum ℂ AsC, ‖μ‖ < 1 := by
        intro μ hμ
        by_contra hge; push Not at hge
        have hμ' : ¬ IsUnit (μ • (1 : WsC →L[ℂ] WsC) - AsC) := by
          simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hμ
        let T : WsC →L[ℂ] WsC := μ • (1 : WsC →L[ℂ] WsC) - AsC
        have hnot_inj : ¬ Function.Injective T := by
          intro hinj
          have hbij : Function.Bijective T.toLinearMap :=
            ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
          let inv := (LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv
          exact hμ' ⟨⟨inv.toContinuousLinearMap, inv.symm.toContinuousLinearMap,
            ContinuousLinearMap.ext fun x => inv.apply_symm_apply x,
            ContinuousLinearMap.ext fun x => inv.symm_apply_apply x⟩, rfl⟩
        obtain ⟨a, b', hab, hne⟩ := Function.not_injective_iff.mp hnot_inj
        set v : WsC := a - b'
        have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
        have heig : A v.1 = μ • v.1 := by
          have h0 : T v = 0 := by simp [v, map_sub, hab]
          have := congrArg Subtype.val h0
          simp [T, AsC, sub_eq_zero] at this; exact this.symm
        have hmem : v.1 ∈ A.maxGenEigenspace μ :=
          (Module.End.mem_maxGenEigenspace A μ v.1).mpr ⟨1, by rw [pow_one]; exact sub_eq_zero.mpr heig⟩
        have hdisj_μ : Disjoint (A.maxGenEigenspace μ) WsC := by
          have hind : iSupIndep A.maxGenEigenspace := Module.End.independent_genEigenspace A ⊤
          have := hind.disjoint_biSup_biSup (s := {μ}) (t := {ν : ℂ | ‖ν‖ < 1})
            (Set.disjoint_left.mpr fun ν hν1 hν2 => by
              change ν = μ at hν1; change ‖ν‖ < 1 at hν2; rw [hν1] at hν2; linarith)
          simpa [WsC, iSup_subtype] using this
        have : v.1 ∈ A.maxGenEigenspace μ ⊓ WsC := ⟨hmem, v.2⟩
        rw [hdisj_μ.eq_bot] at this; exact hv_ne (Subtype.ext this)
      obtain ⟨μ₀, hμ₀, hmax⟩ := spectrum.exists_nnNorm_eq_spectralRadius AsC
      have hlt₀ : (‖μ₀‖₊ : ENNReal) < 1 := by exact_mod_cast hlt μ₀ hμ₀
      rwa [← hmax]
  have hAu_inv_spec : spectralRadius ℂ (AuC_equiv.symm.toContinuousLinearMap) < 1 := by
    have : CompleteSpace (WuC →L[ℂ] WuC) := FiniteDimensional.completeSpace ℂ _
    by_cases hsub : Subsingleton WuC
    · have : spectrum ℂ AuC_equiv.symm.toContinuousLinearMap = ∅ := by
        ext μ; simp only [mem_empty_iff_false, iff_false]
        intro hμ; apply hμ
        exact ⟨⟨0, 0, ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _,
          ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩,
          ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩
      simp [spectralRadius]
    · have : Nontrivial WuC := not_subsingleton_iff_nontrivial.mp hsub
      have hlt : ∀ μ ∈ spectrum ℂ AuC_equiv.symm.toContinuousLinearMap, ‖μ‖ < 1 := by
        intro μ hμ
        by_contra hge; push Not at hge
        have hμ' : ¬ IsUnit (μ • (1 : WuC →L[ℂ] WuC) - AuC_equiv.symm.toContinuousLinearMap) := by
          simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hμ
        let T : WuC →L[ℂ] WuC :=
          μ • (1 : WuC →L[ℂ] WuC) - AuC_equiv.symm.toContinuousLinearMap
        have hnot_inj : ¬ Function.Injective T := by
          intro hinj
          have hbij : Function.Bijective T.toLinearMap :=
            ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
          let inv := (LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv
          exact hμ' ⟨⟨inv.toContinuousLinearMap, inv.symm.toContinuousLinearMap,
            ContinuousLinearMap.ext fun x => inv.apply_symm_apply x,
            ContinuousLinearMap.ext fun x => inv.symm_apply_apply x⟩, rfl⟩
        obtain ⟨a, b', hab, hne⟩ := Function.not_injective_iff.mp hnot_inj
        set v : WuC := a - b'
        have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
        have heig_inv : AuC_equiv.symm v = μ • v := by
          have : T v = 0 := by simp [v, map_sub, hab]
          exact (sub_eq_zero.mp this).symm
        have hμ_ne : μ ≠ 0 := by
          intro h0; rw [h0, zero_smul] at heig_inv
          exact hv_ne (AuC_equiv.symm.injective (heig_inv.trans (map_zero _).symm))
        have heig : A v.1 = μ⁻¹ • v.1 := by
          have h1 : AuC_equiv (AuC_equiv.symm v) = AuC_equiv (μ • v) := congrArg AuC_equiv heig_inv
          rw [AuC_equiv.apply_symm_apply, map_smul] at h1
          have h2 : μ⁻¹ • v.1 = (AuC_equiv v).1 := by
            have := congrArg (fun w : WuC => μ⁻¹ • w.1) h1
            simpa [smul_smul, inv_mul_cancel₀ hμ_ne] using this
          exact h2.symm
        have hinv_le : ‖μ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hge
        have hmem : v.1 ∈ A.maxGenEigenspace μ⁻¹ :=
          (Module.End.mem_maxGenEigenspace A μ⁻¹ v.1).mpr ⟨1, by rw [pow_one]; exact sub_eq_zero.mpr heig⟩
        have hdisj_μ : Disjoint (A.maxGenEigenspace μ⁻¹) WuC := by
          have hind : iSupIndep A.maxGenEigenspace := Module.End.independent_genEigenspace A ⊤
          have := hind.disjoint_biSup_biSup (s := {μ⁻¹}) (t := {ν : ℂ | 1 < ‖ν‖})
            (Set.disjoint_left.mpr fun ν hν1 hν2 => by
              change ν = μ⁻¹ at hν1; change 1 < ‖ν‖ at hν2; rw [hν1] at hν2; linarith)
          simpa [WuC, iSup_subtype] using this
        have : v.1 ∈ A.maxGenEigenspace μ⁻¹ ⊓ WuC := ⟨hmem, v.2⟩
        rw [hdisj_μ.eq_bot] at this; exact hv_ne (Subtype.ext this)
      obtain ⟨μ₀, hμ₀, hmax⟩ := spectrum.exists_nnNorm_eq_spectralRadius AuC_equiv.symm.toContinuousLinearMap
      have hlt₀ : (‖μ₀‖₊ : ENNReal) < 1 := by exact_mod_cast hlt μ₀ hμ₀
      rwa [← hmax]
  set ρ_max : ENNReal := max (spectralRadius ℂ AsC) (spectralRadius ℂ AuC_equiv.symm.toContinuousLinearMap)
  have hρ_lt : ρ_max < 1 := max_lt hAs_spec hAu_inv_spec
  have hρ_fin : ρ_max ≠ ⊤ := (lt_of_lt_of_le hρ_lt le_top).ne
  set lam : ℝ := (ρ_max.toReal + 1) / 2
  have hρ_real_lt : ρ_max.toReal < 1 := by
    have := ENNReal.toReal_strict_mono (by simp : (1 : ENNReal) ≠ ⊤) hρ_lt
    simpa using this
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith [ENNReal.toReal_nonneg (a := ρ_max)]
  have hlam_lt : lam < 1 := by dsimp [lam]; linarith
  set lam' : ℝ := (ρ_max.toReal + lam) / 2
  have hlam'_pos : 0 < lam' := by dsimp [lam']; linarith [ENNReal.toReal_nonneg (a := ρ_max)]
  have hlam'_lt : lam' < lam := by dsimp [lam', lam]; linarith
  have hspec_s' : spectralRadius ℂ AsC < ENNReal.ofReal lam' := by
    calc spectralRadius ℂ AsC ≤ ρ_max := le_max_left _ _
      _ = ENNReal.ofReal ρ_max.toReal := (ENNReal.ofReal_toReal hρ_fin).symm
      _ < ENNReal.ofReal lam' := ENNReal.ofReal_lt_ofReal_iff hlam'_pos |>.mpr (by dsimp [lam', lam]; linarith)
  have hspec_u' : spectralRadius ℂ AuC_equiv.symm.toContinuousLinearMap < ENNReal.ofReal lam' := by
    calc spectralRadius ℂ AuC_equiv.symm.toContinuousLinearMap ≤ ρ_max := le_max_right _ _
      _ = ENNReal.ofReal ρ_max.toReal := (ENNReal.ofReal_toReal hρ_fin).symm
      _ < ENNReal.ofReal lam' := ENNReal.ofReal_lt_ofReal_iff hlam'_pos |>.mpr (by dsimp [lam', lam]; linarith)
  let D_s : E_s →L[ℝ] E_s :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => ⟨L x.1, hEs_inv x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (map_add L x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul L c x.1) }
  let D_u_lm : E_u →ₗ[ℝ] E_u :=
    { toFun := fun x => ⟨L x.1, hEu_inv x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add L x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul L c x.1) }
  have hDu_inj : Function.Injective D_u_lm := by
    rw [injective_iff_map_eq_zero]; rintro ⟨_, ⟨xu, hxu, rfl⟩⟩ hx
    have h0 : L (e xu) = 0 := congrArg Subtype.val hx
    have hM0 : M.mulVec xu = 0 := e.injective (by rw [hML, h0, map_zero])
    have hA0 : A_clm (ι xu) = 0 := by rw [hA_ι, hM0, map_zero]
    have hAu0 : AuC_equiv ⟨ι xu, hxu⟩ = 0 := Subtype.ext hA0
    have hι0 : ι xu = 0 := congrArg Subtype.val (AuC_equiv.injective (hAu0.trans (map_zero _).symm))
    apply Subtype.ext
    have hxu0 : xu = 0 := by
      ext i; have hi : (xu i : ℂ) = 0 := congrFun hι0 i; exact_mod_cast hi
    change e xu = 0; rw [hxu0, map_zero]
  let D_u : E_u ≃L[ℝ] E_u :=
    (LinearEquiv.ofBijective D_u_lm
      ⟨hDu_inj, LinearMap.injective_iff_surjective.mp hDu_inj⟩).toContinuousLinearEquiv
  let js : E_s →L[ℝ] WsC :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => ⟨ι (e.symm x.1), by
          obtain ⟨xs, hxs, hxe⟩ := x.2
          have : e.symm x.1 = xs := by rw [← hxe]; exact e.symm_apply_apply xs
          rw [this]; exact hxs⟩
        map_add' := fun x y => Subtype.ext (by simp [map_add])
        map_smul' := fun c x => Subtype.ext (by simp [map_smul]) }
  have hjs_norm : ∀ x : E_s, ‖x‖ ≤ ‖e.toContinuousLinearMap‖ * ‖js x‖ := fun x => by
    have h1 : ‖e.symm x.1‖ ≤ ‖(js x).1‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
      have : |(e.symm x.1 i : ℝ)| = ‖(ι (e.symm x.1) i : ℂ)‖ := by simp [ι]
      calc ‖e.symm x.1 i‖ = ‖(js x).1 i‖ := this
        _ ≤ ‖(js x).1‖ := norm_le_pi_norm _ i
    calc ‖x‖ = ‖e (e.symm x.1)‖ := by change ‖x.1‖ = _; rw [e.apply_symm_apply]
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm x.1‖ := e.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖js x‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have hjs_comm : ∀ (n : ℕ) (x : E_s), js ((D_s ^ n) x) = (AsC ^ n) (js x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x; rw [pow_succ', pow_succ']; apply Subtype.ext
      have h1 : js ((D_s ^ n) x) = (AsC ^ n) (js x) := ih x
      change ι (e.symm (L ((D_s ^ n) x).1)) = A_clm ((AsC ^ n) (js x)).1
      rw [← h1]
      have : e.symm (L ((D_s ^ n) x).1) = M.mulVec (e.symm ((D_s ^ n) x).1) :=
        e.injective (by rw [e.apply_symm_apply, hML, e.apply_symm_apply])
      rw [this]; exact (hA_ι _).symm
  let ju : E_u →L[ℝ] WuC :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => ⟨ι (e.symm x.1), by
          obtain ⟨xu, hxu, hxe⟩ := x.2
          have : e.symm x.1 = xu := by rw [← hxe]; exact e.symm_apply_apply xu
          rw [this]; exact hxu⟩
        map_add' := fun x y => Subtype.ext (by simp [map_add])
        map_smul' := fun c x => Subtype.ext (by simp [map_smul]) }
  have hju_norm : ∀ x : E_u, ‖x‖ ≤ ‖e.toContinuousLinearMap‖ * ‖ju x‖ := fun x => by
    have h1 : ‖e.symm x.1‖ ≤ ‖(ju x).1‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
      have : |(e.symm x.1 i : ℝ)| = ‖(ι (e.symm x.1) i : ℂ)‖ := by simp [ι]
      calc ‖e.symm x.1 i‖ = ‖(ju x).1 i‖ := this
        _ ≤ ‖(ju x).1‖ := norm_le_pi_norm _ i
    calc ‖x‖ = ‖e (e.symm x.1)‖ := by change ‖x.1‖ = _; rw [e.apply_symm_apply]
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm x.1‖ := e.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖ju x‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have hju_comm_fwd : ∀ x : E_u, ju (D_u x) = AuC_equiv (ju x) := fun x => by
    apply Subtype.ext
    change ι (e.symm (L x.1)) = A_clm (ι (e.symm x.1))
    have : e.symm (L x.1) = M.mulVec (e.symm x.1) :=
      e.injective (by rw [e.apply_symm_apply, hML, e.apply_symm_apply])
    rw [this, hA_ι]
  have hju_comm : ∀ (n : ℕ) (x : E_u),
      ju ((D_u.symm.toContinuousLinearMap ^ n) x) =
        (AuC_equiv.symm.toContinuousLinearMap ^ n) (ju x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x; rw [pow_succ', pow_succ']
      change ju (D_u.symm ((D_u.symm.toContinuousLinearMap ^ n) x)) =
        AuC_equiv.symm ((AuC_equiv.symm.toContinuousLinearMap ^ n) (ju x))
      rw [← ih x]
      apply AuC_equiv.injective
      rw [← hju_comm_fwd, D_u.apply_symm_apply, AuC_equiv.apply_symm_apply]
  set C_eq : ℝ := ‖e.toContinuousLinearMap‖ * max ‖js‖ ‖ju‖
  have ht_s := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius AsC).eventually
    (gt_mem_nhds hspec_s')
  have ht_u := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius AuC_equiv.symm.toContinuousLinearMap).eventually
    (gt_mem_nhds hspec_u')
  have hratio : Tendsto (fun n : ℕ => C_eq * (lam' / lam) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hlam_pos).mpr hlam'_lt)).const_mul C_eq
  obtain ⟨N, hNs, hNu, hNC, hNpos⟩ :=
    (ht_s.and (ht_u.and ((hratio.eventually (Iic_mem_nhds zero_lt_one)).and (eventually_ge_atTop 1)))).exists
  have hpow_le : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (T : W →L[ℂ] W),
      ENNReal.ofReal (‖T ^ N‖ ^ (1 / (N : ℝ))) < ENNReal.ofReal lam' → ‖T ^ N‖ ≤ lam' ^ N := by
    intro W _ _ T hlt
    have h1 := (ENNReal.ofReal_lt_ofReal_iff hlam'_pos).mp hlt
    have hNp : (0 : ℝ) < N := by exact_mod_cast hNpos
    calc ‖T ^ N‖ = (‖T ^ N‖ ^ (1 / (N : ℝ))) ^ (N : ℝ) := by
          rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hNp.ne', Real.rpow_one]
      _ = (‖T ^ N‖ ^ (1 / (N : ℝ))) ^ N := Real.rpow_natCast _ N
      _ ≤ lam' ^ N := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h1.le N
  have hDs_N : ‖D_s ^ N‖ ≤ lam ^ N := by
    refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hlam_pos.le N) fun x => ?_
    have hAsN : ‖AsC ^ N‖ ≤ lam' ^ N := hpow_le AsC hNs
    calc ‖(D_s ^ N) x‖
        ≤ ‖e.toContinuousLinearMap‖ * ‖js ((D_s ^ N) x)‖ := hjs_norm _
      _ = ‖e.toContinuousLinearMap‖ * ‖(AsC ^ N) (js x)‖ := by rw [hjs_comm]
      _ ≤ ‖e.toContinuousLinearMap‖ * (‖AsC ^ N‖ * (‖js‖ * ‖x‖)) := by
          refine mul_le_mul_of_nonneg_left (((AsC ^ N).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (js.le_opNorm x) (ContinuousLinearMap.opNorm_nonneg (AsC ^ N))))
            (ContinuousLinearMap.opNorm_nonneg e.toContinuousLinearMap)
      _ ≤ C_eq * ‖AsC ^ N‖ * ‖x‖ := by
          have hjm : ‖js‖ ≤ max ‖js‖ ‖ju‖ := le_max_left _ _
          have he0 : 0 ≤ ‖e.toContinuousLinearMap‖ := norm_nonneg _
          have hA0 : 0 ≤ ‖AsC ^ N‖ := ContinuousLinearMap.opNorm_nonneg _
          have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
          dsimp [C_eq]
          calc ‖e.toContinuousLinearMap‖ * (‖AsC ^ N‖ * (‖js‖ * ‖x‖))
              = (‖e.toContinuousLinearMap‖ * ‖js‖) * (‖AsC ^ N‖ * ‖x‖) := by ring
            _ ≤ (‖e.toContinuousLinearMap‖ * max ‖js‖ ‖ju‖) * (‖AsC ^ N‖ * ‖x‖) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjm he0) (mul_nonneg hA0 hx0)
            _ = ‖e.toContinuousLinearMap‖ * max ‖js‖ ‖ju‖ * ‖AsC ^ N‖ * ‖x‖ := by ring
      _ ≤ C_eq * lam' ^ N * ‖x‖ := by
          have hC0 : 0 ≤ C_eq := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAsN hC0) (norm_nonneg _)
      _ = (C_eq * (lam' / lam) ^ N) * (lam ^ N * ‖x‖) := by
          have hne : lam ^ N ≠ 0 := pow_ne_zero N hlam_pos.ne'
          have hdiv : (lam' / lam) ^ N * lam ^ N = lam' ^ N := by
            rw [div_pow, div_mul_cancel₀ _ hne]
          calc C_eq * lam' ^ N * ‖x‖
              = C_eq * ((lam' / lam) ^ N * lam ^ N) * ‖x‖ := by rw [hdiv]
            _ = (C_eq * (lam' / lam) ^ N) * (lam ^ N * ‖x‖) := by ring
      _ ≤ 1 * (lam ^ N * ‖x‖) :=
          mul_le_mul_of_nonneg_right hNC (mul_nonneg (pow_nonneg hlam_pos.le N) (norm_nonneg _))
      _ = lam ^ N * ‖x‖ := one_mul _
  have hDu_N : ‖D_u.symm.toContinuousLinearMap ^ N‖ ≤ lam ^ N := by
    refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hlam_pos.le N) fun x => ?_
    have hAuN : ‖AuC_equiv.symm.toContinuousLinearMap ^ N‖ ≤ lam' ^ N :=
      hpow_le AuC_equiv.symm.toContinuousLinearMap hNu
    calc ‖(D_u.symm.toContinuousLinearMap ^ N) x‖
        ≤ ‖e.toContinuousLinearMap‖ * ‖ju ((D_u.symm.toContinuousLinearMap ^ N) x)‖ := hju_norm _
      _ = ‖e.toContinuousLinearMap‖ * ‖(AuC_equiv.symm.toContinuousLinearMap ^ N) (ju x)‖ := by
          rw [hju_comm]
      _ ≤ ‖e.toContinuousLinearMap‖ * (‖AuC_equiv.symm.toContinuousLinearMap ^ N‖ * (‖ju‖ * ‖x‖)) := by
          refine mul_le_mul_of_nonneg_left (((AuC_equiv.symm.toContinuousLinearMap ^ N).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (ju.le_opNorm x)
              (ContinuousLinearMap.opNorm_nonneg (AuC_equiv.symm.toContinuousLinearMap ^ N))))
            (ContinuousLinearMap.opNorm_nonneg e.toContinuousLinearMap)
      _ ≤ C_eq * ‖AuC_equiv.symm.toContinuousLinearMap ^ N‖ * ‖x‖ := by
          have hjm : ‖ju‖ ≤ max ‖js‖ ‖ju‖ := le_max_right _ _
          have he0 : 0 ≤ ‖e.toContinuousLinearMap‖ := norm_nonneg _
          have hA0 : 0 ≤ ‖AuC_equiv.symm.toContinuousLinearMap ^ N‖ :=
            ContinuousLinearMap.opNorm_nonneg _
          have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
          dsimp [C_eq]
          calc ‖e.toContinuousLinearMap‖ * (‖AuC_equiv.symm.toContinuousLinearMap ^ N‖ * (‖ju‖ * ‖x‖))
              = (‖e.toContinuousLinearMap‖ * ‖ju‖) * (‖AuC_equiv.symm.toContinuousLinearMap ^ N‖ * ‖x‖) := by ring
            _ ≤ (‖e.toContinuousLinearMap‖ * max ‖js‖ ‖ju‖) * (‖AuC_equiv.symm.toContinuousLinearMap ^ N‖ * ‖x‖) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjm he0) (mul_nonneg hA0 hx0)
            _ = ‖e.toContinuousLinearMap‖ * max ‖js‖ ‖ju‖ * ‖AuC_equiv.symm.toContinuousLinearMap ^ N‖ * ‖x‖ := by ring
      _ ≤ C_eq * lam' ^ N * ‖x‖ := by
          have hC0 : 0 ≤ C_eq := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAuN hC0) (norm_nonneg _)
      _ = (C_eq * (lam' / lam) ^ N) * (lam ^ N * ‖x‖) := by
          have hne : lam ^ N ≠ 0 := pow_ne_zero N hlam_pos.ne'
          have hdiv : (lam' / lam) ^ N * lam ^ N = lam' ^ N := by
            rw [div_pow, div_mul_cancel₀ _ hne]
          calc C_eq * lam' ^ N * ‖x‖
              = C_eq * ((lam' / lam) ^ N * lam ^ N) * ‖x‖ := by rw [hdiv]
            _ = (C_eq * (lam' / lam) ^ N) * (lam ^ N * ‖x‖) := by ring
      _ ≤ 1 * (lam ^ N * ‖x‖) :=
          mul_le_mul_of_nonneg_right hNC (mul_nonneg (pow_nonneg hlam_pos.le N) (norm_nonneg _))
      _ = lam ^ N * ‖x‖ := one_mul _
  exact ⟨E_s, E_u, lam, N, hcompl, hlam_pos, hlam_lt, hNpos, hEs_inv, hEu_inv,
    D_s, D_u, fun _ => rfl, fun _ => rfl, hDs_N, hDu_N⟩

end Passage24.Proof
