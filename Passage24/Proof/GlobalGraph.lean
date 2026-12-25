module

public import Passage24.Proof.InvariantGraph

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Nonlinear two-map fiber contraction and global `C^r` invariant graph theorem

Module 2b of the proof of `Passage24.theorem_2_4`:
1. `contDiffBounded_of_twoMap_compFixedPoint`: streamlined `C^k` bootstrap for nonlinear
   two-map fixed-base functional equations with globally `ContDiffBounded (k + 1)` kernels.
2. `exists_global_invariant_graph`: global `C^r` invariant graph theorem for
   `(ξ, s, u) ↦ (C ξ + F₁, D_s s + F₂s, D_u u + F₂u)` (supporting `Subsingleton E_u`, so it
   serves both the local centre manifold and the flow graph `m̄_σ` of Lemma 8.1).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric BoundedContinuousFunction
open scoped ContDiff NNReal

namespace Passage24.Proof

/-! ### Section 1: Streamlined helpers for `contDiffBounded_of_twoMap_compFixedPoint` -/

/-- Pull out the `i`-th partial derivative of a CLM on a binary product. -/
def partialFst {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] :
    (A × B →L[ℝ] C) →L[ℝ] (A →L[ℝ] C) :=
  (ContinuousLinearMap.compL ℝ A (A × B) C).flip (ContinuousLinearMap.inl ℝ A B)

def partialSnd {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] :
    (A × B →L[ℝ] C) →L[ℝ] (B →L[ℝ] C) :=
  (ContinuousLinearMap.compL ℝ B (A × B) C).flip (ContinuousLinearMap.inr ℝ A B)

def partialMid {A B C D : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D] :
    (A × (B × C) →L[ℝ] D) →L[ℝ] (B →L[ℝ] D) :=
  (ContinuousLinearMap.compL ℝ B (A × (B × C)) D).flip
    ((ContinuousLinearMap.inr ℝ A (B × C)).comp (ContinuousLinearMap.inl ℝ B C))

def partialLast {A B C D : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D] :
    (A × (B × C) →L[ℝ] D) →L[ℝ] (C →L[ℝ] D) :=
  (ContinuousLinearMap.compL ℝ C (A × (B × C)) D).flip
    ((ContinuousLinearMap.inr ℝ A (B × C)).comp (ContinuousLinearMap.inr ℝ B C))

private def clmProdTo {E G_s G_u : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G_s] [NormedSpace ℝ G_s]
    [NormedAddCommGroup G_u] [NormedSpace ℝ G_u] :
    (E →L[ℝ] G_s) × (E →L[ℝ] G_u) →L[ℝ] (E →L[ℝ] G_s × G_u) :=
  LinearMap.mkContinuous
    ({ toFun := fun p => p.1.prod p.2
       map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
       map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl } :
      (E →L[ℝ] G_s) × (E →L[ℝ] G_u) →ₗ[ℝ] (E →L[ℝ] G_s × G_u))
    1
    (fun p => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      rw [one_mul]; exact max_le
        ((p.1.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg v)))
        ((p.2.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg v))))

private lemma norm_clmProdTo_le {E G_s G_u : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G_s] [NormedSpace ℝ G_s]
    [NormedAddCommGroup G_u] [NormedSpace ℝ G_u] :
    ‖clmProdTo (E := E) (G_s := G_s) (G_u := G_u)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Build the linear operator `L ↦ (M.comp L).comp Dψ` as a `ContDiffBounded k` function. -/
private def mkCompOp {E G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : G →L[ℝ] H) (Dψ : E →L[ℝ] E) : (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] H) :=
  ((ContinuousLinearMap.compL ℝ E G H) M).comp ((ContinuousLinearMap.compL ℝ E E G).flip Dψ)

private lemma mkCompOp_norm_le {E G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : G →L[ℝ] H) (Dψ : E →L[ℝ] E) :
    ‖mkCompOp M Dψ‖ ≤ ‖M‖ * ‖Dψ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      change ‖M (L (Dψ v))‖ ≤ _
      calc ‖M (L (Dψ v))‖ ≤ ‖M‖ * ‖L (Dψ v)‖ := M.le_opNorm _
        _ ≤ ‖M‖ * (‖L‖ * ‖Dψ v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (ContinuousLinearMap.opNorm_nonneg M)
        _ ≤ ‖M‖ * (‖L‖ * (‖Dψ‖ * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Dψ.le_opNorm v) (ContinuousLinearMap.opNorm_nonneg L))
              (ContinuousLinearMap.opNorm_nonneg M)
        _ = ‖M‖ * ‖Dψ‖ * ‖L‖ * ‖v‖ := by ring

private lemma mkCompOp_cdb {E G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} {M : E → (G →L[ℝ] H)} {Dψ : E → (E →L[ℝ] E)}
    (hM : ContDiffBounded k M) (hDψ : ContDiffBounded k Dψ) :
    ContDiffBounded k (fun x => mkCompOp (M x) (Dψ x)) := by
  have h1 : ContDiffBounded k (fun x => (ContinuousLinearMap.compL ℝ E G H) (M x)) :=
    ContDiffBounded.clm_comp_left
      (F := G →L[ℝ] H) (G := (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] H))
      (ContinuousLinearMap.compL ℝ E G H) hM
  have h2 : ContDiffBounded k (fun x => ((ContinuousLinearMap.compL ℝ E E G).flip) (Dψ x)) :=
    ContDiffBounded.clm_comp_left
      (F := E →L[ℝ] E) (G := (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G))
      (ContinuousLinearMap.compL ℝ E E G).flip hDψ
  exact h1.clm_comp h2

/-- Global Lipschitz constant of a `ContDiffBounded 1` map. -/
private lemma ContDiffBounded.lipschitz_one {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiffBounded 1 f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL, hb⟩ := hf.2.2.bounded
  refine ⟨L, hL, fun x y => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hf.2.1 z).hasFDerivAt.hasFDerivWithinAt)
    (fun z _ => hb z) (mem_univ y) (mem_univ x)

/-- Mean-value bound on a nonlinear map `Φ_s(p, v)` with `‖D₂ Φ_s‖ ≤ κ`. -/
private lemma mvt_second_arg {P V G : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : P × V → G} (hΦ : Differentiable ℝ Φ) {κ : ℝ} (_hκ : 0 ≤ κ)
    (hD2 : ∀ p v, ‖partialSnd (fderiv ℝ Φ (p, v))‖ ≤ κ)
    (p : P) (v₁ v₂ : V) :
    ‖Φ (p, v₁) - Φ (p, v₂)‖ ≤ κ * ‖v₁ - v₂‖ := by
  have hd : ∀ v : V, HasFDerivAt (fun w => Φ (p, w)) (partialSnd (fderiv ℝ Φ (p, v))) v :=
    fun v => ((hΦ (p, v)).hasFDerivAt.comp v ((hasFDerivAt_const p v).prodMk (hasFDerivAt_id v))).congr_fderiv
      (ContinuousLinearMap.ext fun w => rfl)
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v _ => (hd v).hasFDerivWithinAt)
    (fun v _ => hD2 p v) (mem_univ v₂) (mem_univ v₁)

/-- Mean-value bound on a nonlinear map `Φ_u(p, v₁, v₂)` with `‖D₂ Φ_u‖ + ‖D₃ Φ_u‖ ≤ κ`. -/
private lemma mvt_mid_last_arg {P V G : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : P × (V × V) → G} (hΦ : Differentiable ℝ Φ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hD23 : ∀ p v₁ v₂,
      ‖partialMid (fderiv ℝ Φ (p, v₁, v₂))‖ + ‖partialLast (fderiv ℝ Φ (p, v₁, v₂))‖ ≤ κ)
    (p : P) (v₁ v₂ w₁ w₂ : V) :
    ‖Φ (p, v₁, v₂) - Φ (p, w₁, w₂)‖ ≤ κ * max ‖v₁ - w₁‖ ‖v₂ - w₂‖ := by
  have hd : ∀ z : V × V, HasFDerivAt (fun q : V × V => Φ (p, q))
      ((fderiv ℝ Φ (p, z)).comp (ContinuousLinearMap.inr ℝ P (V × V))) z :=
    fun z => ((hΦ (p, z)).hasFDerivAt.comp z ((hasFDerivAt_const p z).prodMk (hasFDerivAt_id z))).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have hb : ∀ z : V × V, ‖(fderiv ℝ Φ (p, z)).comp (ContinuousLinearMap.inr ℝ P (V × V))‖ ≤ κ :=
    fun z => ContinuousLinearMap.opNorm_le_bound _ hκ fun dv => by
      have hdecomp : dv = (dv.1, 0) + (0, dv.2) := by ext <;> simp
      change ‖fderiv ℝ Φ (p, z) (0, dv)‖ ≤ κ * ‖dv‖
      have h0 : ((0 : P), dv) = ((0 : P), (dv.1, (0 : V))) + ((0 : P), ((0 : V), dv.2)) := by
        ext <;> simp
      rw [h0, map_add]
      have h1 : ‖fderiv ℝ Φ (p, z) (0, dv.1, 0)‖ ≤ ‖partialMid (fderiv ℝ Φ (p, z))‖ * ‖dv‖ :=
        ((partialMid (fderiv ℝ Φ (p, z))).le_opNorm dv.1).trans
          (mul_le_mul_of_nonneg_left (norm_fst_le dv) (ContinuousLinearMap.opNorm_nonneg _))
      have h2 : ‖fderiv ℝ Φ (p, z) (0, 0, dv.2)‖ ≤ ‖partialLast (fderiv ℝ Φ (p, z))‖ * ‖dv‖ :=
        ((partialLast (fderiv ℝ Φ (p, z))).le_opNorm dv.2).trans
          (mul_le_mul_of_nonneg_left (norm_snd_le dv) (ContinuousLinearMap.opNorm_nonneg _))
      have h3 : (‖partialMid (fderiv ℝ Φ (p, z))‖ + ‖partialLast (fderiv ℝ Φ (p, z))‖) * ‖dv‖ ≤
          κ * ‖dv‖ := mul_le_mul_of_nonneg_right (hD23 p z.1 z.2) (norm_nonneg dv)
      linarith [norm_add_le (fderiv ℝ Φ (p, z) (0, dv.1, 0)) (fderiv ℝ Φ (p, z) (0, 0, dv.2))]
  have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd z).hasFDerivWithinAt)
    (fun z _ => hb z) (mem_univ (w₁, w₂)) (mem_univ (v₁, v₂))
  exact this

set_option maxHeartbeats 800000 in
/-- Two-map fixed-base nonlinear fiber contraction on all of `E_c` with globally
`ContDiffBounded (k + 1)` kernels `Φ_s, Φ_u`. -/
theorem contDiffBounded_of_twoMap_compFixedPoint
    {E_c P_s P_u G_s G_u : Type}
    [NormedAddCommGroup E_c] [NormedSpace ℝ E_c]
    [NormedAddCommGroup P_s] [NormedSpace ℝ P_s]
    [NormedAddCommGroup P_u] [NormedSpace ℝ P_u]
    [NormedAddCommGroup G_s] [NormedSpace ℝ G_s] [CompleteSpace G_s]
    [NormedAddCommGroup G_u] [NormedSpace ℝ G_u] [CompleteSpace G_u]
    {k : ℕ} {μ_c κ : ℝ} (hμ : 1 ≤ μ_c) (hκ : 0 ≤ κ) (hgap : κ * μ_c ^ k < 1)
    {ψ_s ψ_u : E_c → E_c}
    (hψs : ContDiffDerivBounded k ψ_s) (hψu : ContDiffDerivBounded k ψ_u)
    (hDψs : 1 ≤ k → ∀ x, ‖fderiv ℝ ψ_s x‖ ≤ μ_c)
    (hDψu : 1 ≤ k → ∀ x, ‖fderiv ℝ ψ_u x‖ ≤ μ_c)
    {p_s : E_c → P_s} {p_u : E_c → P_u}
    (hps : ContDiffBounded k p_s) (hpu : ContDiffBounded k p_u)
    {Φ_s : P_s × (G_s × G_u) → G_s}
    {Φ_u : P_u × ((G_s × G_u) × (G_s × G_u)) → G_u}
    (hΦs : ContDiffBounded (k + 1) Φ_s) (hΦu : ContDiffBounded (k + 1) Φ_u)
    (hDΦs : ∀ p v, ‖partialSnd (fderiv ℝ Φ_s (p, v))‖ ≤ κ)
    (hDΦu : ∀ p v₁ v₂,
      ‖partialMid (fderiv ℝ Φ_u (p, v₁, v₂))‖ + ‖partialLast (fderiv ℝ Φ_u (p, v₁, v₂))‖ ≤ κ)
    {u : E_c → G_s × G_u} (hu_cont : Continuous u) (hu_bd : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, ‖u x‖ ≤ R)
    (hfix_s : ∀ x, (u x).1 = Φ_s (p_s x, u (ψ_s x)))
    (hfix_u : ∀ x, (u x).2 = Φ_u (p_u x, u x, u (ψ_u x))) :
    ContDiffBounded k u := by
  cases k with
  | zero => exact ⟨hu_cont, hu_bd⟩
  | succ k =>
    have hμ_pos : 0 < μ_c := lt_of_lt_of_le zero_lt_one hμ
    have hgap1 : κ * μ_c < 1 := by
      have hpow : μ_c ^ 1 ≤ μ_c ^ (k + 1) := pow_le_pow_right₀ hμ (Nat.succ_le_succ (Nat.zero_le k))
      rw [pow_one] at hpow
      exact (mul_le_mul_of_nonneg_left hpow hκ).trans_lt hgap
    have hκ_lt1 : κ < 1 := by nlinarith
    have hDψs' : ∀ x, ‖fderiv ℝ ψ_s x‖ ≤ μ_c := hDψs (Nat.succ_pos k)
    have hDψu' : ∀ x, ‖fderiv ℝ ψ_u x‖ ≤ μ_c := hDψu (Nat.succ_pos k)
    let toCLM := clmProdTo (E := E_c) (G_s := G_s) (G_u := G_u)
    have hto_norm : ‖toCLM‖ ≤ 1 := norm_clmProdTo_le
    let W := (E_c →L[ℝ] G_s) × (E_c →L[ℝ] G_u)
    -- Step 1: Global `C^1` via Picard iteration + `tendsto_zero_of_le_add_mul`!
    obtain ⟨R, hR, huR⟩ := hu_bd
    obtain ⟨BΦs, hBΦs, hBΦs_b⟩ := hΦs.bounded
    obtain ⟨BΦu, hBΦu, hBΦu_b⟩ := hΦu.bounded
    let u_bcf : E_c →ᵇ G_s × G_u := BoundedContinuousFunction.ofNormedAddCommGroup u hu_cont R huR
    let T_val : (E_c →ᵇ G_s × G_u) → (E_c →ᵇ G_s × G_u) := fun v =>
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => (Φ_s (p_s x, v (ψ_s x)), Φ_u (p_u x, v x, v (ψ_u x))))
        ((hΦs.continuous.comp (hps.continuous.prodMk (v.continuous.comp hψs.continuous))).prodMk
          (hΦu.continuous.comp (hpu.continuous.prodMk
            (v.continuous.prodMk (v.continuous.comp hψu.continuous)))))
        (max BΦs BΦu)
        (fun x => max_le ((hBΦs_b _).trans (le_max_left _ _)) ((hBΦu_b _).trans (le_max_right _ _)))
    have hT_val_fix : T_val u_bcf = u_bcf := by
      ext x
      · exact (hfix_s x).symm
      · exact (hfix_u x).symm
    have hT_val_dist : ∀ v₁ v₂, dist (T_val v₁) (T_val v₂) ≤ κ * dist v₁ v₂ := fun v₁ v₂ =>
      bcf_dist_le_of_forall (by positivity) fun x => by
        rw [dist_eq_norm]; refine max_le ?_ ?_
        · change ‖Φ_s (p_s x, v₁ (ψ_s x)) - Φ_s (p_s x, v₂ (ψ_s x))‖ ≤ _
          exact (mvt_second_arg hΦs.differentiable hκ hDΦs _ _ _).trans
            (mul_le_mul_of_nonneg_left
              (by rw [← dist_eq_norm]
                  exact BoundedContinuousFunction.dist_coe_le_dist (f := v₁) (g := v₂) (ψ_s x)) hκ)
        · change ‖Φ_u (p_u x, v₁ x, v₁ (ψ_u x)) - Φ_u (p_u x, v₂ x, v₂ (ψ_u x))‖ ≤ _
          exact (mvt_mid_last_arg hΦu.differentiable hκ hDΦu _ _ _ _ _).trans
            (mul_le_mul_of_nonneg_left (max_le
              (by rw [← dist_eq_norm]
                  exact BoundedContinuousFunction.dist_coe_le_dist (f := v₁) (g := v₂) x)
              (by rw [← dist_eq_norm]
                  exact BoundedContinuousFunction.dist_coe_le_dist (f := v₁) (g := v₂) (ψ_u x))) hκ)
    let vseq : ℕ → (E_c →ᵇ G_s × G_u) := fun n => T_val^[n] 0
    have hv_diff : ∀ n, dist (vseq n) u_bcf ≤ κ ^ n * ‖u_bcf‖ := by
      intro n; induction n with
      | zero => simp [vseq, dist_comm]
      | succ n ih =>
        have hst : vseq (n + 1) = T_val (vseq n) := Function.iterate_succ_apply' T_val n 0
        rw [hst]; conv_lhs => rw [← hT_val_fix]
        calc dist (T_val (vseq n)) (T_val u_bcf) ≤ κ * dist (vseq n) u_bcf := hT_val_dist _ _
          _ ≤ κ * (κ ^ n * ‖u_bcf‖) := mul_le_mul_of_nonneg_left ih hκ
          _ = κ ^ (n + 1) * ‖u_bcf‖ := by ring
    -- Partial derivatives evaluated along any `v : E_c → G_s × G_u`
    let D₁s := fun (v : E_c → G_s × G_u) x => partialFst (fderiv ℝ Φ_s (p_s x, v (ψ_s x)))
    let D₂s := fun (v : E_c → G_s × G_u) x => partialSnd (fderiv ℝ Φ_s (p_s x, v (ψ_s x)))
    let D₁u := fun (v : E_c → G_s × G_u) x => partialFst (fderiv ℝ Φ_u (p_u x, v x, v (ψ_u x)))
    let D₂u := fun (v : E_c → G_s × G_u) x => partialMid (fderiv ℝ Φ_u (p_u x, v x, v (ψ_u x)))
    let D₃u := fun (v : E_c → G_s × G_u) x => partialLast (fderiv ℝ Φ_u (p_u x, v x, v (ψ_u x)))
    let a_s := fun (v : E_c → G_s × G_u) x => (D₁s v x).comp (fderiv ℝ p_s x)
    let a_u := fun (v : E_c → G_s × G_u) x => (D₁u v x).comp (fderiv ℝ p_u x)
    let M_s := fun (v : E_c → G_s × G_u) x =>
      (mkCompOp (D₂s v x) (fderiv ℝ ψ_s x)).comp toCLM
    let M_u1 := fun (v : E_c → G_s × G_u) x =>
      (mkCompOp (D₃u v x) (fderiv ℝ ψ_u x)).comp toCLM
    let M_u2 := fun (v : E_c → G_s × G_u) x =>
      (mkCompOp (D₂u v x) (ContinuousLinearMap.id ℝ E_c)).comp toCLM
    -- Uniform bounds on `M_s` and `M_u1 + M_u2` for EVERY `v`!
    have hMs_b : ∀ v x, ‖M_s v x‖ ≤ κ * μ_c := fun v x => by
      calc ‖M_s v x‖ ≤ ‖mkCompOp (D₂s v x) (fderiv ℝ ψ_s x)‖ * ‖toCLM‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖D₂s v x‖ * ‖fderiv ℝ ψ_s x‖) * 1 :=
            mul_le_mul (mkCompOp_norm_le _ _) hto_norm (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
        _ ≤ κ * μ_c := by
            rw [mul_one]; exact mul_le_mul (hDΦs _ _) (hDψs' x) (ContinuousLinearMap.opNorm_nonneg _) hκ
    have hMu_b : ∀ v x, ‖M_u1 v x‖ + ‖M_u2 v x‖ ≤ κ * μ_c := fun v x => by
      have h1 : ‖M_u1 v x‖ ≤ ‖D₃u v x‖ * μ_c := by
        calc ‖M_u1 v x‖ ≤ ‖mkCompOp (D₃u v x) (fderiv ℝ ψ_u x)‖ * ‖toCLM‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖D₃u v x‖ * ‖fderiv ℝ ψ_u x‖) * 1 :=
              mul_le_mul (mkCompOp_norm_le _ _) hto_norm (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
          _ ≤ ‖D₃u v x‖ * μ_c := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left (hDψu' x) (ContinuousLinearMap.opNorm_nonneg _)
      have h2 : ‖M_u2 v x‖ ≤ ‖D₂u v x‖ * μ_c := by
        have hid : ‖ContinuousLinearMap.id ℝ E_c‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
        calc ‖M_u2 v x‖ ≤ ‖mkCompOp (D₂u v x) (ContinuousLinearMap.id ℝ E_c)‖ * ‖toCLM‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖D₂u v x‖ * 1) * 1 :=
              mul_le_mul ((mkCompOp_norm_le _ _).trans
                (mul_le_mul_of_nonneg_left hid (ContinuousLinearMap.opNorm_nonneg _)))
                hto_norm (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
          _ ≤ ‖D₂u v x‖ * μ_c := by nlinarith [ContinuousLinearMap.opNorm_nonneg (D₂u v x)]
      have h3 : (‖D₂u v x‖ + ‖D₃u v x‖) * μ_c ≤ κ * μ_c :=
        mul_le_mul_of_nonneg_right (hDΦu _ _ _) hμ_pos.le
      linarith
    obtain ⟨BdΦs, hBdΦs, hBdΦs_b⟩ := hΦs.2.2.bounded
    obtain ⟨BdΦu, hBdΦu, hBdΦu_b⟩ := hΦu.2.2.bounded
    obtain ⟨Bps, hBps, hBps_b⟩ := hps.2.2.bounded
    obtain ⟨Bpu, hBpu, hBpu_b⟩ := hpu.2.2.bounded
    obtain ⟨LdΦs, hLdΦs, hLdΦs_lip⟩ := (hΦs.2.2.of_le (Nat.succ_pos k)).lipschitz_one
    obtain ⟨LdΦu, hLdΦu, hLdΦu_lip⟩ := (hΦu.2.2.of_le (Nat.succ_pos k)).lipschitz_one
    have has_b : ∀ v x, ‖a_s v x‖ ≤ BdΦs * Bps := fun v x =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (((partialFst (A := P_s) (B := G_s × G_u) (C := G_s)).le_opNorm _).trans
          (by have := hBdΦs_b (p_s x, v (ψ_s x))
              have hn : ‖partialFst (A := P_s) (B := G_s × G_u) (C := G_s)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
                  rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg L)
                    fun z => by simpa [partialFst] using L.le_opNorm (z, 0)
              nlinarith [ContinuousLinearMap.opNorm_nonneg (fderiv ℝ Φ_s (p_s x, v (ψ_s x)))]))
          (hBps_b x) (ContinuousLinearMap.opNorm_nonneg _) hBdΦs)
    have hau_b : ∀ v x, ‖a_u v x‖ ≤ BdΦu * Bpu := fun v x =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (((partialFst (A := P_u) (B := (G_s × G_u) × (G_s × G_u)) (C := G_u)).le_opNorm _).trans
          (by have := hBdΦu_b (p_u x, v x, v (ψ_u x))
              have hn : ‖partialFst (A := P_u) (B := (G_s × G_u) × (G_s × G_u)) (C := G_u)‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
                  rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg L)
                    fun z => by simpa [partialFst] using L.le_opNorm (z, 0)
              nlinarith [ContinuousLinearMap.opNorm_nonneg (fderiv ℝ Φ_u (p_u x, v x, v (ψ_u x)))]))
          (hBpu_b x) (ContinuousLinearMap.opNorm_nonneg _) hBdΦu)
    have hcont_of_v : ∀ (v : E_c → G_s × G_u), Continuous v →
        Continuous (a_s v) ∧ Continuous (a_u v) ∧ Continuous (M_s v) ∧
        Continuous (M_u1 v) ∧ Continuous (M_u2 v) := fun v hv => by
      have harg_s : Continuous (fun x => (p_s x, v (ψ_s x))) :=
        hps.continuous.prodMk (hv.comp hψs.continuous)
      have harg_u : Continuous (fun x => (p_u x, v x, v (ψ_u x))) :=
        hpu.continuous.prodMk (hv.prodMk (hv.comp hψu.continuous))
      have hdΦs_c := hΦs.2.2.continuous.comp harg_s
      have hdΦu_c := hΦu.2.2.continuous.comp harg_u
      refine ⟨(partialFst.continuous.comp hdΦs_c).clm_comp hps.2.2.continuous,
              (partialFst.continuous.comp hdΦu_c).clm_comp hpu.2.2.continuous,
              ?_, ?_, ?_⟩
      · exact ((mkCompOp_cdb (k := 0)
          ⟨partialSnd.continuous.comp hdΦs_c, BdΦs, hBdΦs, fun x =>
            (ContinuousLinearMap.opNorm_le_bound _ hBdΦs fun z => by
              calc ‖fderiv ℝ Φ_s (p_s x, v (ψ_s x)) (0, z)‖
                  ≤ ‖fderiv ℝ Φ_s (p_s x, v (ψ_s x))‖ * ‖((0 : P_s), z)‖ :=
                    (fderiv ℝ Φ_s _).le_opNorm _
                _ ≤ BdΦs * ‖z‖ := mul_le_mul (hBdΦs_b _) (by simp) (norm_nonneg _) hBdΦs)⟩
          (hψs.2.of_le (Nat.zero_le _))).continuous).clm_comp continuous_const
      · exact ((mkCompOp_cdb (k := 0)
          ⟨partialLast.continuous.comp hdΦu_c, BdΦu, hBdΦu, fun x =>
            (ContinuousLinearMap.opNorm_le_bound _ hBdΦu fun z => by
              calc ‖fderiv ℝ Φ_u (p_u x, v x, v (ψ_u x)) (0, 0, z)‖
                  ≤ ‖fderiv ℝ Φ_u (p_u x, v x, v (ψ_u x))‖ * ‖((0 : P_u), ((0 : G_s × G_u), z))‖ :=
                    (fderiv ℝ Φ_u _).le_opNorm _
                _ ≤ BdΦu * ‖z‖ := mul_le_mul (hBdΦu_b _) (by simp) (norm_nonneg _) hBdΦu)⟩
          (hψu.2.of_le (Nat.zero_le _))).continuous).clm_comp continuous_const
      · exact ((mkCompOp_cdb (k := 0)
          ⟨partialMid.continuous.comp hdΦu_c, BdΦu, hBdΦu, fun x =>
            (ContinuousLinearMap.opNorm_le_bound _ hBdΦu fun z => by
              calc ‖fderiv ℝ Φ_u (p_u x, v x, v (ψ_u x)) (0, z, 0)‖
                  ≤ ‖fderiv ℝ Φ_u (p_u x, v x, v (ψ_u x))‖ * ‖((0 : P_u), (z, (0 : G_s × G_u)))‖ :=
                    (fderiv ℝ Φ_u _).le_opNorm _
                _ ≤ BdΦu * ‖z‖ := mul_le_mul (hBdΦu_b _) (by simp) (norm_nonneg _) hBdΦu)⟩
          (ContDiffBounded.const (ContinuousLinearMap.id ℝ E_c))).continuous).clm_comp continuous_const
    -- Derivative operator `T_der v w`
    let B0 : ℝ := max (BdΦs * Bps) (BdΦu * Bpu)
    let T_der : ∀ (v : E_c → G_s × G_u), Continuous v → (E_c →ᵇ W) → (E_c →ᵇ W) := fun v hv w =>
      let hc := hcont_of_v v hv
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => (a_s v x + M_s v x (w (ψ_s x)),
                   a_u v x + M_u1 v x (w (ψ_u x)) + M_u2 v x (w x)))
        ((hc.1.add (hc.2.2.1.clm_apply (w.continuous.comp hψs.continuous))).prodMk
          ((hc.2.1.add (hc.2.2.2.1.clm_apply (w.continuous.comp hψu.continuous))).add
            (hc.2.2.2.2.clm_apply w.continuous)))
        (B0 + κ * μ_c * ‖w‖)
        (fun x => max_le
          ((norm_add_le _ _).trans (add_le_add ((has_b v x).trans (le_max_left _ _))
            (((M_s v x).le_opNorm _).trans
              (mul_le_mul (hMs_b v x) (w.norm_coe_le_norm _) (norm_nonneg _) (by positivity)))))
          (by
            have h1 := ((M_u1 v x).le_opNorm (w (ψ_u x))).trans
              (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (ContinuousLinearMap.opNorm_nonneg _))
            have h2 := ((M_u2 v x).le_opNorm (w x)).trans
              (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (ContinuousLinearMap.opNorm_nonneg _))
            have hsum : ‖M_u1 v x (w (ψ_u x))‖ + ‖M_u2 v x (w x)‖ ≤ κ * μ_c * ‖w‖ := by
              calc _ ≤ (‖M_u1 v x‖ + ‖M_u2 v x‖) * ‖w‖ := by linarith
                _ ≤ κ * μ_c * ‖w‖ := mul_le_mul_of_nonneg_right (hMu_b v x) (norm_nonneg w)
            have htri := (norm_add_le (a_u v x + M_u1 v x (w (ψ_u x))) (M_u2 v x (w x))).trans
              (add_le_add (norm_add_le _ _) le_rfl)
            linarith [hau_b v x, le_max_right (BdΦs * Bps) (BdΦu * Bpu)]))
    let q₁ : ℝ≥0 := ⟨κ * μ_c, by positivity⟩
    have hTu_contr : ContractingWith q₁ (T_der u hu_cont) :=
      ⟨hgap1, LipschitzWith.of_dist_le_mul fun w₁ w₂ =>
        bcf_dist_le_of_forall (by positivity) fun x => by
          rw [dist_eq_norm]; refine max_le ?_ ?_
          · change ‖(a_s u x + M_s u x (w₁ (ψ_s x))) - (a_s u x + M_s u x (w₂ (ψ_s x)))‖ ≤ _
            rw [add_sub_add_left_eq_sub, ← map_sub]
            exact ((M_s u x).le_opNorm _).trans
              (mul_le_mul (hMs_b u x)
                (by rw [← dist_eq_norm]
                    exact BoundedContinuousFunction.dist_coe_le_dist (f := w₁) (g := w₂) (ψ_s x))
                (norm_nonneg _) (by positivity))
          · change ‖(a_u u x + M_u1 u x (w₁ (ψ_u x)) + M_u2 u x (w₁ x)) -
                (a_u u x + M_u1 u x (w₂ (ψ_u x)) + M_u2 u x (w₂ x))‖ ≤ _
            have heq : (a_u u x + M_u1 u x (w₁ (ψ_u x)) + M_u2 u x (w₁ x)) -
                (a_u u x + M_u1 u x (w₂ (ψ_u x)) + M_u2 u x (w₂ x)) =
                M_u1 u x (w₁ (ψ_u x) - w₂ (ψ_u x)) + M_u2 u x (w₁ x - w₂ x) := by
              rw [map_sub, map_sub]; abel
            rw [heq]
            have ha : ‖M_u1 u x (w₁ (ψ_u x) - w₂ (ψ_u x))‖ ≤ ‖M_u1 u x‖ * dist w₁ w₂ :=
              ((M_u1 u x).le_opNorm (w₁ (ψ_u x) - w₂ (ψ_u x))).trans
                (mul_le_mul_of_nonneg_left
                  (by rw [← dist_eq_norm]
                      exact BoundedContinuousFunction.dist_coe_le_dist (f := w₁) (g := w₂) (ψ_u x))
                  (ContinuousLinearMap.opNorm_nonneg _))
            have hb : ‖M_u2 u x (w₁ x - w₂ x)‖ ≤ ‖M_u2 u x‖ * dist w₁ w₂ :=
              ((M_u2 u x).le_opNorm (w₁ x - w₂ x)).trans
                (mul_le_mul_of_nonneg_left
                  (by rw [← dist_eq_norm]
                      exact BoundedContinuousFunction.dist_coe_le_dist (f := w₁) (g := w₂) x)
                  (ContinuousLinearMap.opNorm_nonneg _))
            have hsum : (‖M_u1 u x‖ + ‖M_u2 u x‖) * dist w₁ w₂ ≤ κ * μ_c * dist w₁ w₂ :=
              mul_le_mul_of_nonneg_right (hMu_b u x) dist_nonneg
            calc ‖M_u1 u x (w₁ (ψ_u x) - w₂ (ψ_u x)) + M_u2 u x (w₁ x - w₂ x)‖
                ≤ ‖M_u1 u x (w₁ (ψ_u x) - w₂ (ψ_u x))‖ + ‖M_u2 u x (w₁ x - w₂ x)‖ :=
                  norm_add_le _ _
              _ ≤ ‖M_u1 u x‖ * dist w₁ w₂ + ‖M_u2 u x‖ * dist w₁ w₂ := add_le_add ha hb
              _ = (‖M_u1 u x‖ + ‖M_u2 u x‖) * dist w₁ w₂ := (add_mul _ _ _).symm
              _ ≤ κ * μ_c * dist w₁ w₂ := hsum⟩
    let wstar : E_c →ᵇ W := hTu_contr.fixedPoint (T_der u hu_cont)
    have hwstar_s : ∀ x, (wstar x).1 = a_s u x + M_s u x (wstar (ψ_s x)) := fun x =>
      (congrArg (fun f : E_c →ᵇ W => (f x).1) hTu_contr.fixedPoint_isFixedPt).symm
    have hwstar_u : ∀ x, (wstar x).2 = a_u u x + M_u1 u x (wstar (ψ_u x)) + M_u2 u x (wstar x) :=
      fun x => (congrArg (fun f : E_c →ᵇ W => (f x).2) hTu_contr.fixedPoint_isFixedPt).symm
    -- Derivative induction for `vseq n`
    let Lseq : ℕ → (E_c →ᵇ W) := Nat.rec 0 fun n L => T_der (vseq n) (vseq n).continuous L
    have hL_deriv : ∀ n x, HasFDerivAt (vseq n) (toCLM (Lseq n x)) x := by
      intro n; induction n with
      | zero => intro x; exact (hasFDerivAt_const (0 : G_s × G_u) x).congr_fderiv
                  (ContinuousLinearMap.ext fun _ => rfl)
      | succ n ih =>
        intro x
        have hst : vseq (n + 1) = T_val (vseq n) := Function.iterate_succ_apply' T_val n 0
        rw [hst]
        have h1 : HasFDerivAt (fun y => Φ_s (p_s y, vseq n (ψ_s y)))
            (a_s (vseq n) x + M_s (vseq n) x (Lseq n (ψ_s x))) x := by
          have harg := (hps.2.1 x).hasFDerivAt.prodMk
            ((ih (ψ_s x)).comp x (hψs.1 x).hasFDerivAt)
          refine ((hΦs.2.1 _).hasFDerivAt.comp x harg).congr_fderiv
            (ContinuousLinearMap.ext fun z => ?_)
          change fderiv ℝ Φ_s (p_s x, vseq n (ψ_s x))
              (fderiv ℝ p_s x z, toCLM (Lseq n (ψ_s x)) (fderiv ℝ ψ_s x z)) =
            fderiv ℝ Φ_s (p_s x, vseq n (ψ_s x)) (fderiv ℝ p_s x z, 0) +
              fderiv ℝ Φ_s (p_s x, vseq n (ψ_s x)) (0, toCLM (Lseq n (ψ_s x)) (fderiv ℝ ψ_s x z))
          rw [← map_add]; congr 1; ext <;> simp
        have h2 : HasFDerivAt (fun y => Φ_u (p_u y, vseq n y, vseq n (ψ_u y)))
            (a_u (vseq n) x + M_u1 (vseq n) x (Lseq n (ψ_u x)) + M_u2 (vseq n) x (Lseq n x)) x := by
          have harg := (hpu.2.1 x).hasFDerivAt.prodMk
            ((ih x).prodMk ((ih (ψ_u x)).comp x (hψu.1 x).hasFDerivAt))
          refine ((hΦu.2.1 _).hasFDerivAt.comp x harg).congr_fderiv
            (ContinuousLinearMap.ext fun z => ?_)
          change fderiv ℝ Φ_u (p_u x, vseq n x, vseq n (ψ_u x))
              (fderiv ℝ p_u x z, toCLM (Lseq n x) z, toCLM (Lseq n (ψ_u x)) (fderiv ℝ ψ_u x z)) =
            fderiv ℝ Φ_u (p_u x, vseq n x, vseq n (ψ_u x)) (fderiv ℝ p_u x z, 0, 0) +
              fderiv ℝ Φ_u (p_u x, vseq n x, vseq n (ψ_u x)) (0, 0, toCLM (Lseq n (ψ_u x)) (fderiv ℝ ψ_u x z)) +
              fderiv ℝ Φ_u (p_u x, vseq n x, vseq n (ψ_u x)) (0, toCLM (Lseq n x) z, 0)
          rw [← map_add, ← map_add]; congr 1; ext <;> simp
        exact (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
    -- Contraction with global Lipschitz forcing `δ n = C_lip * (κ ^ n * ‖u_bcf‖) → 0`!
    let C_lip : ℝ := max (LdΦs * (Bps + μ_c * ‖wstar‖)) (LdΦu * (Bpu + 2 * μ_c * ‖wstar‖))
    let e : ℕ → ℝ := fun n => dist (Lseq n) wstar
    let δ : ℕ → ℝ := fun n => C_lip * (κ ^ n * ‖u_bcf‖)
    have hrec : ∀ n, e (n + 1) ≤ δ n + (κ * μ_c) * e n := fun n =>
      bcf_dist_le_of_forall (by positivity) fun x => by
        rw [dist_eq_norm]; refine max_le ?_ ?_
        · change ‖(a_s (vseq n) x + M_s (vseq n) x (Lseq n (ψ_s x))) - (wstar x).1‖ ≤ _
          rw [hwstar_s x]
          have hdΦ : ‖fderiv ℝ Φ_s (p_s x, vseq n (ψ_s x)) - fderiv ℝ Φ_s (p_s x, u (ψ_s x))‖ ≤
              LdΦs * dist (vseq n) u_bcf := by
            have := hLdΦs_lip (p_s x, vseq n (ψ_s x)) (p_s x, u (ψ_s x))
            have hsub : ‖(p_s x, vseq n (ψ_s x)) - (p_s x, u (ψ_s x))‖ =
                dist (vseq n (ψ_s x)) (u (ψ_s x)) := by
              rw [dist_eq_norm]; change max ‖p_s x - p_s x‖ _ = _; simp
            rw [hsub] at this
            exact this.trans (mul_le_mul_of_nonneg_left
              (BoundedContinuousFunction.dist_coe_le_dist (f := vseq n) (g := u_bcf) (ψ_s x)) hLdΦs)
          have hpert : ‖(a_s (vseq n) x - a_s u x) + (M_s (vseq n) x (wstar (ψ_s x)) - M_s u x (wstar (ψ_s x)))‖ ≤
              δ n := by
            have h_a : ‖a_s (vseq n) x - a_s u x‖ ≤ (LdΦs * dist (vseq n) u_bcf) * Bps := by
              refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
              change ‖(fderiv ℝ Φ_s (p_s x, vseq n (ψ_s x)) - fderiv ℝ Φ_s (p_s x, u (ψ_s x)))
                  (fderiv ℝ p_s x z, 0)‖ ≤ _
              calc _ ≤ ‖fderiv ℝ Φ_s (p_s x, vseq n (ψ_s x)) - fderiv ℝ Φ_s (p_s x, u (ψ_s x))‖ *
                      ‖(fderiv ℝ p_s x z, (0 : G_s × G_u))‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ (LdΦs * dist (vseq n) u_bcf) * (Bps * ‖z‖) :=
                    mul_le_mul hdΦ (by
                      simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
                      exact ((fderiv ℝ p_s x).le_opNorm z).trans
                        (mul_le_mul_of_nonneg_right (hBps_b x) (norm_nonneg z)))
                      (norm_nonneg _) (by positivity)
                _ = (LdΦs * dist (vseq n) u_bcf) * Bps * ‖z‖ := by ring
            have h_m : ‖M_s (vseq n) x (wstar (ψ_s x)) - M_s u x (wstar (ψ_s x))‖ ≤
                (LdΦs * dist (vseq n) u_bcf) * (μ_c * ‖wstar‖) := by
              refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
              change ‖(fderiv ℝ Φ_s (p_s x, vseq n (ψ_s x)) - fderiv ℝ Φ_s (p_s x, u (ψ_s x)))
                  (0, toCLM (wstar (ψ_s x)) (fderiv ℝ ψ_s x z))‖ ≤ _
              calc _ ≤ ‖fderiv ℝ Φ_s (p_s x, vseq n (ψ_s x)) - fderiv ℝ Φ_s (p_s x, u (ψ_s x))‖ *
                      ‖toCLM (wstar (ψ_s x)) (fderiv ℝ ψ_s x z)‖ := by
                    simpa using (fderiv ℝ Φ_s (p_s x, vseq n (ψ_s x)) - fderiv ℝ Φ_s (p_s x, u (ψ_s x))).le_opNorm
                      ((0 : P_s), toCLM (wstar (ψ_s x)) (fderiv ℝ ψ_s x z))
                _ ≤ (LdΦs * dist (vseq n) u_bcf) * (μ_c * ‖wstar‖ * ‖z‖) := by
                    refine mul_le_mul hdΦ ?_ (norm_nonneg _) (by positivity)
                    calc ‖toCLM (wstar (ψ_s x)) (fderiv ℝ ψ_s x z)‖
                        ≤ ‖toCLM (wstar (ψ_s x))‖ * ‖fderiv ℝ ψ_s x z‖ := (toCLM _).le_opNorm _
                      _ ≤ (1 * ‖wstar‖) * (μ_c * ‖z‖) :=
                          mul_le_mul
                            ((toCLM.le_opNorm _).trans (mul_le_mul hto_norm (wstar.norm_coe_le_norm _)
                              (norm_nonneg _) zero_le_one))
                            (((fderiv ℝ ψ_s x).le_opNorm z).trans
                              (mul_le_mul_of_nonneg_right (hDψs' x) (norm_nonneg z)))
                            (norm_nonneg _) (by positivity)
                      _ = μ_c * ‖wstar‖ * ‖z‖ := by ring
                _ = (LdΦs * dist (vseq n) u_bcf) * (μ_c * ‖wstar‖) * ‖z‖ := by ring
            have hsum : (LdΦs * (Bps + μ_c * ‖wstar‖)) * dist (vseq n) u_bcf ≤ δ n :=
              mul_le_mul (le_max_left _ _) (hv_diff n) dist_nonneg (by positivity)
            linarith [norm_add_le (a_s (vseq n) x - a_s u x)
              (M_s (vseq n) x (wstar (ψ_s x)) - M_s u x (wstar (ψ_s x)))]
          have hlin : ‖M_s (vseq n) x (Lseq n (ψ_s x) - wstar (ψ_s x))‖ ≤ (κ * μ_c) * e n :=
            ((M_s (vseq n) x).le_opNorm _).trans
              (mul_le_mul (hMs_b _ _)
                (by rw [← dist_eq_norm]
                    exact BoundedContinuousFunction.dist_coe_le_dist (f := Lseq n) (g := wstar) (ψ_s x))
                (norm_nonneg _) (by positivity))
          have hsplit : (a_s (vseq n) x + M_s (vseq n) x (Lseq n (ψ_s x))) -
              (a_s u x + M_s u x (wstar (ψ_s x))) =
              ((a_s (vseq n) x - a_s u x) + (M_s (vseq n) x (wstar (ψ_s x)) - M_s u x (wstar (ψ_s x)))) +
                M_s (vseq n) x (Lseq n (ψ_s x) - wstar (ψ_s x)) := by
            rw [map_sub]; abel
          rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add hpert hlin)
        · change ‖(a_u (vseq n) x + M_u1 (vseq n) x (Lseq n (ψ_u x)) + M_u2 (vseq n) x (Lseq n x)) -
              (wstar x).2‖ ≤ _
          rw [hwstar_u x]
          have hdΦ : ‖fderiv ℝ Φ_u (p_u x, vseq n x, vseq n (ψ_u x)) -
              fderiv ℝ Φ_u (p_u x, u x, u (ψ_u x))‖ ≤ LdΦu * dist (vseq n) u_bcf := by
            have := hLdΦu_lip (p_u x, vseq n x, vseq n (ψ_u x)) (p_u x, u x, u (ψ_u x))
            have hsub : ‖(p_u x, vseq n x, vseq n (ψ_u x)) - (p_u x, u x, u (ψ_u x))‖ ≤
                dist (vseq n) u_bcf := by
              refine max_le (by simp [dist_nonneg]) (max_le ?_ ?_)
              · change ‖vseq n x - u x‖ ≤ _
                rw [← dist_eq_norm]
                exact BoundedContinuousFunction.dist_coe_le_dist (f := vseq n) (g := u_bcf) x
              · change ‖vseq n (ψ_u x) - u (ψ_u x)‖ ≤ _
                rw [← dist_eq_norm]
                exact BoundedContinuousFunction.dist_coe_le_dist (f := vseq n) (g := u_bcf) (ψ_u x)
            exact this.trans (mul_le_mul_of_nonneg_left hsub hLdΦu)
          have hpert : ‖(a_u (vseq n) x - a_u u x) +
              (M_u1 (vseq n) x (wstar (ψ_u x)) - M_u1 u x (wstar (ψ_u x))) +
              (M_u2 (vseq n) x (wstar x) - M_u2 u x (wstar x))‖ ≤ δ n := by
            have h_a : ‖a_u (vseq n) x - a_u u x‖ ≤ (LdΦu * dist (vseq n) u_bcf) * Bpu := by
              refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
              change ‖(fderiv ℝ Φ_u (p_u x, vseq n x, vseq n (ψ_u x)) -
                fderiv ℝ Φ_u (p_u x, u x, u (ψ_u x))) (fderiv ℝ p_u x z, 0, 0)‖ ≤ _
              calc _ ≤ ‖fderiv ℝ Φ_u (p_u x, vseq n x, vseq n (ψ_u x)) -
                        fderiv ℝ Φ_u (p_u x, u x, u (ψ_u x))‖ *
                      ‖(fderiv ℝ p_u x z, ((0 : G_s × G_u), (0 : G_s × G_u)))‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ (LdΦu * dist (vseq n) u_bcf) * (Bpu * ‖z‖) :=
                    mul_le_mul hdΦ (by
                      simp only [Prod.norm_def, norm_zero, max_self, max_eq_left (norm_nonneg _)]
                      exact ((fderiv ℝ p_u x).le_opNorm z).trans
                        (mul_le_mul_of_nonneg_right (hBpu_b x) (norm_nonneg z)))
                      (norm_nonneg _) (by positivity)
                _ = (LdΦu * dist (vseq n) u_bcf) * Bpu * ‖z‖ := by ring
            have h_m1 : ‖M_u1 (vseq n) x (wstar (ψ_u x)) - M_u1 u x (wstar (ψ_u x))‖ ≤
                (LdΦu * dist (vseq n) u_bcf) * (μ_c * ‖wstar‖) := by
              refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
              change ‖(fderiv ℝ Φ_u (p_u x, vseq n x, vseq n (ψ_u x)) -
                fderiv ℝ Φ_u (p_u x, u x, u (ψ_u x)))
                (0, 0, toCLM (wstar (ψ_u x)) (fderiv ℝ ψ_u x z))‖ ≤ _
              calc _ ≤ ‖fderiv ℝ Φ_u (p_u x, vseq n x, vseq n (ψ_u x)) -
                        fderiv ℝ Φ_u (p_u x, u x, u (ψ_u x))‖ *
                      ‖toCLM (wstar (ψ_u x)) (fderiv ℝ ψ_u x z)‖ := by
                    simpa using (fderiv ℝ Φ_u (p_u x, vseq n x, vseq n (ψ_u x)) -
                      fderiv ℝ Φ_u (p_u x, u x, u (ψ_u x))).le_opNorm
                      ((0 : P_u), ((0 : G_s × G_u), toCLM (wstar (ψ_u x)) (fderiv ℝ ψ_u x z)))
                _ ≤ (LdΦu * dist (vseq n) u_bcf) * (μ_c * ‖wstar‖ * ‖z‖) := by
                    refine mul_le_mul hdΦ ?_ (norm_nonneg _) (by positivity)
                    calc ‖toCLM (wstar (ψ_u x)) (fderiv ℝ ψ_u x z)‖
                        ≤ ‖toCLM (wstar (ψ_u x))‖ * ‖fderiv ℝ ψ_u x z‖ := (toCLM _).le_opNorm _
                      _ ≤ (1 * ‖wstar‖) * (μ_c * ‖z‖) :=
                          mul_le_mul
                            ((toCLM.le_opNorm _).trans (mul_le_mul hto_norm (wstar.norm_coe_le_norm _)
                              (norm_nonneg _) zero_le_one))
                            (((fderiv ℝ ψ_u x).le_opNorm z).trans
                              (mul_le_mul_of_nonneg_right (hDψu' x) (norm_nonneg z)))
                            (norm_nonneg _) (by positivity)
                      _ = μ_c * ‖wstar‖ * ‖z‖ := by ring
                _ = (LdΦu * dist (vseq n) u_bcf) * (μ_c * ‖wstar‖) * ‖z‖ := by ring
            have h_m2 : ‖M_u2 (vseq n) x (wstar x) - M_u2 u x (wstar x)‖ ≤
                (LdΦu * dist (vseq n) u_bcf) * (μ_c * ‖wstar‖) := by
              refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
              change ‖(fderiv ℝ Φ_u (p_u x, vseq n x, vseq n (ψ_u x)) -
                fderiv ℝ Φ_u (p_u x, u x, u (ψ_u x)))
                (0, toCLM (wstar x) z, 0)‖ ≤ _
              calc _ ≤ ‖fderiv ℝ Φ_u (p_u x, vseq n x, vseq n (ψ_u x)) -
                        fderiv ℝ Φ_u (p_u x, u x, u (ψ_u x))‖ *
                      ‖toCLM (wstar x) z‖ := by
                    simpa using (fderiv ℝ Φ_u (p_u x, vseq n x, vseq n (ψ_u x)) -
                      fderiv ℝ Φ_u (p_u x, u x, u (ψ_u x))).le_opNorm
                      ((0 : P_u), (toCLM (wstar x) z, (0 : G_s × G_u)))
                _ ≤ (LdΦu * dist (vseq n) u_bcf) * (μ_c * ‖wstar‖ * ‖z‖) := by
                    refine mul_le_mul hdΦ ?_ (norm_nonneg _) (by positivity)
                    calc ‖toCLM (wstar x) z‖
                        ≤ ‖toCLM (wstar x)‖ * ‖z‖ := (toCLM _).le_opNorm z
                      _ ≤ (1 * ‖wstar‖) * ‖z‖ :=
                          mul_le_mul_of_nonneg_right
                            ((toCLM.le_opNorm _).trans (mul_le_mul hto_norm (wstar.norm_coe_le_norm _)
                              (norm_nonneg _) zero_le_one))
                            (norm_nonneg z)
                      _ ≤ μ_c * ‖wstar‖ * ‖z‖ := by
                          exact mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_right hμ (norm_nonneg wstar)) (norm_nonneg z)
                _ = (LdΦu * dist (vseq n) u_bcf) * (μ_c * ‖wstar‖) * ‖z‖ := by ring
            have hsum : (LdΦu * (Bpu + 2 * μ_c * ‖wstar‖)) * dist (vseq n) u_bcf ≤ δ n :=
              mul_le_mul (le_max_right _ _) (hv_diff n) dist_nonneg (by positivity)
            have htri := (norm_add_le ((a_u (vseq n) x - a_u u x) +
                (M_u1 (vseq n) x (wstar (ψ_u x)) - M_u1 u x (wstar (ψ_u x))))
                (M_u2 (vseq n) x (wstar x) - M_u2 u x (wstar x))).trans
              (add_le_add (norm_add_le _ _) le_rfl)
            linarith
          have hlin : ‖M_u1 (vseq n) x (Lseq n (ψ_u x) - wstar (ψ_u x)) +
              M_u2 (vseq n) x (Lseq n x - wstar x)‖ ≤ (κ * μ_c) * e n := by
            have ha : ‖M_u1 (vseq n) x (Lseq n (ψ_u x) - wstar (ψ_u x))‖ ≤ ‖M_u1 (vseq n) x‖ * e n :=
              ((M_u1 (vseq n) x).le_opNorm (Lseq n (ψ_u x) - wstar (ψ_u x))).trans
                (mul_le_mul_of_nonneg_left
                  (by rw [← dist_eq_norm]
                      exact BoundedContinuousFunction.dist_coe_le_dist (f := Lseq n) (g := wstar) (ψ_u x))
                  (ContinuousLinearMap.opNorm_nonneg _))
            have hb : ‖M_u2 (vseq n) x (Lseq n x - wstar x)‖ ≤ ‖M_u2 (vseq n) x‖ * e n :=
              ((M_u2 (vseq n) x).le_opNorm (Lseq n x - wstar x)).trans
                (mul_le_mul_of_nonneg_left
                  (by rw [← dist_eq_norm]
                      exact BoundedContinuousFunction.dist_coe_le_dist (f := Lseq n) (g := wstar) x)
                  (ContinuousLinearMap.opNorm_nonneg _))
            have hsum := mul_le_mul_of_nonneg_right (hMu_b (vseq n) x) (dist_nonneg (x := Lseq n) (y := wstar))
            linarith [norm_add_le (M_u1 (vseq n) x (Lseq n (ψ_u x) - wstar (ψ_u x)))
              (M_u2 (vseq n) x (Lseq n x - wstar x))]
          have hsplit : (a_u (vseq n) x + M_u1 (vseq n) x (Lseq n (ψ_u x)) + M_u2 (vseq n) x (Lseq n x)) -
              (a_u u x + M_u1 u x (wstar (ψ_u x)) + M_u2 u x (wstar x)) =
              ((a_u (vseq n) x - a_u u x) +
                (M_u1 (vseq n) x (wstar (ψ_u x)) - M_u1 u x (wstar (ψ_u x))) +
                (M_u2 (vseq n) x (wstar x) - M_u2 u x (wstar x))) +
              (M_u1 (vseq n) x (Lseq n (ψ_u x) - wstar (ψ_u x)) +
                M_u2 (vseq n) x (Lseq n x - wstar x)) := by
            rw [map_sub, map_sub]; abel
          rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add hpert hlin)
    have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      have hp : Tendsto (fun n : ℕ => κ ^ n * ‖u_bcf‖) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ hκ_lt1).mul_const ‖u_bcf‖
      simpa [δ] using hp.const_mul C_lip
    have he_tend : Tendsto e atTop (𝓝 0) :=
      PaperLib.Dynamics.tendsto_zero_of_le_add_mul (fun _ => dist_nonneg) (by positivity) hgap1
        hrec hδ_tend
    have hL_unif : TendstoUniformly (fun n x => toCLM (Lseq n x)) (fun x => toCLM (wstar x)) atTop := by
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp he_tend) ε hε
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
      have hlt : e n < ε := by
        have h := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
      rw [dist_comm, dist_eq_norm, ← map_sub]
      calc ‖toCLM (Lseq n x - wstar x)‖ ≤ 1 * e n :=
            (toCLM.le_opNorm _).trans (mul_le_mul hto_norm
              (by rw [← dist_eq_norm]
                  exact BoundedContinuousFunction.dist_coe_le_dist (f := Lseq n) (g := wstar) x)
              (norm_nonneg _) zero_le_one)
        _ < ε := by linarith
    have hv_pt : ∀ x, Tendsto (fun n => vseq n x) atTop (𝓝 (u x)) := fun x => by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hp : Tendsto (fun n : ℕ => κ ^ n * ‖u_bcf‖) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ hκ_lt1).mul_const ‖u_bcf‖
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hp) ε hε
      exact ⟨N, fun n hn => by
        have hlt := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
        exact (BoundedContinuousFunction.dist_coe_le_dist (f := vseq n) (g := u_bcf) x).trans_lt
          ((hv_diff n).trans_lt hlt)⟩
    have hfd_u : ∀ x, HasFDerivAt u (toCLM (wstar x)) x :=
      hasFDerivAt_of_tendstoUniformly hL_unif hL_deriv hv_pt
    -- Step 2: Bootstrap `∀ m ≤ k + 1, ContDiffBounded m u` using `contDiffBounded_of_twoMap_affineFixedPoint`!
    have hboot : ∀ m : ℕ, m ≤ k + 1 → ContDiffBounded m u := by
      intro m; induction m with
      | zero => intro _; exact ⟨hu_cont, R, hR, huR⟩
      | succ m ihm =>
        intro hm
        cases m with
        | zero =>
          exact ContDiffBounded.of_hasFDerivAt ⟨R, hR, huR⟩ hfd_u
            (ContDiffBounded.clm_comp_left (F := W) (G := E_c →L[ℝ] G_s × G_u) toCLM
              ⟨wstar.continuous, ‖wstar‖, norm_nonneg wstar, wstar.norm_coe_le_norm⟩)
        | succ j =>
          have hj_le : j + 1 ≤ k := Nat.le_of_succ_le_succ hm
          have hj_le' : j + 1 ≤ k + 1 := Nat.le_succ_of_le hj_le
          have hu_j : ContDiffBounded (j + 1) u := ihm hj_le'
          have harg_s : ContDiffBounded (j + 1) (fun x => (p_s x, u (ψ_s x))) :=
            (hps.of_le hj_le').prodMk (hu_j.comp_derivBounded (hψs.of_le hj_le'))
          have harg_u : ContDiffBounded (j + 1) (fun x => (p_u x, u x, u (ψ_u x))) :=
            (hpu.of_le hj_le').prodMk (hu_j.prodMk (hu_j.comp_derivBounded (hψu.of_le hj_le')))
          have hdΦs_j : ContDiffBounded (j + 1) (fun x => fderiv ℝ Φ_s (p_s x, u (ψ_s x))) :=
            (hΦs.2.2.of_le hj_le').comp harg_s
          have hdΦu_j : ContDiffBounded (j + 1) (fun x => fderiv ℝ Φ_u (p_u x, u x, u (ψ_u x))) :=
            (hΦu.2.2.of_le hj_le').comp harg_u
          have has_j : ContDiffBounded (j + 1) (a_s u) :=
            (ContDiffBounded.clm_comp_left partialFst hdΦs_j).clm_comp (hps.2.2.of_le hj_le)
          have hau_j : ContDiffBounded (j + 1) (a_u u) :=
            (ContDiffBounded.clm_comp_left partialFst hdΦu_j).clm_comp (hpu.2.2.of_le hj_le)
          have hMs_j : ContDiffBounded (j + 1) (M_s u) :=
            (mkCompOp_cdb (ContDiffBounded.clm_comp_left partialSnd hdΦs_j)
              (hψs.2.of_le hj_le)).clm_comp (ContDiffBounded.const toCLM)
          have hMu1_j : ContDiffBounded (j + 1) (M_u1 u) :=
            (mkCompOp_cdb (ContDiffBounded.clm_comp_left partialLast hdΦu_j)
              (hψu.2.of_le hj_le)).clm_comp (ContDiffBounded.const toCLM)
          have hMu2_j : ContDiffBounded (j + 1) (M_u2 u) :=
            (mkCompOp_cdb (ContDiffBounded.clm_comp_left partialMid hdΦu_j)
              (ContDiffBounded.const (ContinuousLinearMap.id ℝ E_c))).clm_comp
              (ContDiffBounded.const toCLM)
          have hgap_j : (κ * μ_c) * μ_c ^ (j + 1) < 1 := by
            have hpow : μ_c ^ (j + 2) ≤ μ_c ^ (k + 1) :=
              pow_le_pow_right₀ hμ (Nat.add_le_add_right hj_le 1)
            have heq : (κ * μ_c) * μ_c ^ (j + 1) = κ * μ_c ^ (j + 2) := by ring
            rw [heq]; exact (mul_le_mul_of_nonneg_left hpow hκ).trans_lt hgap
          have hw_j : ContDiffBounded (j + 1) wstar :=
            contDiffBounded_of_twoMap_affineFixedPoint hμ (by positivity) hgap_j
              (hψs.of_le hj_le') (hψu.of_le hj_le')
              (fun _ => hDψs') (fun _ => hDψu')
              has_j hau_j hMs_j hMu1_j hMu2_j (hMs_b u) (hMu_b u)
              wstar.continuous ⟨‖wstar‖, norm_nonneg wstar, wstar.norm_coe_le_norm⟩
              hwstar_s hwstar_u
          exact ContDiffBounded.of_hasFDerivAt ⟨R, hR, huR⟩ hfd_u
            (ContDiffBounded.clm_comp_left (F := W) (G := E_c →L[ℝ] G_s × G_u) toCLM hw_j)
    exact hboot (k + 1) le_rfl

/-! ## Section 2: Global `C^r` invariant graph theorem -/

/-- Logarithmic radial bump cutoff on a finite-dimensional real normed space:
equal to `1` on the closed unit ball, `0` outside a ball of radius `R ≥ 1`, with both
`‖fderiv ℝ β v‖ ≤ η` and `‖fderiv ℝ β v‖ * ‖v‖ ≤ η` globally. -/
lemma exists_log_radial_cutoff {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (β : W → ℝ) (R : ℝ), 1 ≤ R ∧ ContDiff ℝ r β ∧
      (∀ v, β v ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v, ‖v‖ ≤ 1 → β v = 1) ∧
      (∀ v, R ≤ ‖v‖ → β v = 0) ∧
      (∀ v, ‖fderiv ℝ β v‖ ≤ η) ∧
      (∀ v, ‖fderiv ℝ β v‖ * ‖v‖ ≤ η) := by
  let b := Module.finBasis ℝ W
  let e : W ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
    (b.equivFun.trans (EuclideanSpace.equiv (Fin (Module.finrank ℝ W)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let q : W → ℝ := fun v => ‖e v‖ ^ 2
  have hq_cd : ContDiff ℝ ∞ q := by
    have heq : q = fun v => ∑ i : Fin (Module.finrank ℝ W), (e v i) ^ 2 := by
      ext v; simp [q, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [heq]
    exact ContDiff.sum fun i _ =>
      ((EuclideanSpace.proj i).comp e.toContinuousLinearMap).contDiff.pow 2
  set M1 : ℝ := max 1 ‖e.symm.toContinuousLinearMap‖
  set M2 : ℝ := max 1 ‖e.toContinuousLinearMap‖
  have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM2_pos : 0 < M2 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he_up : ∀ v, ‖e v‖ ≤ M2 * ‖v‖ := fun v =>
    (e.toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))
  have he_lo : ∀ v, ‖v‖ ≤ M1 * ‖e v‖ := fun v => by
    have h1 : ‖v‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e v‖ := by
      simpa using e.symm.toContinuousLinearMap.le_opNorm (e v)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg (e v)))
  -- Derivative bound for `q` via coordinates
  have hq_fderiv : ∀ v, HasFDerivAt q
      (∑ i : Fin (Module.finrank ℝ W),
        (2 * e v i) • ((EuclideanSpace.proj i).comp e.toContinuousLinearMap)) v := by
    intro v
    have heq : q = fun w => ∑ i : Fin (Module.finrank ℝ W), (e w i) ^ 2 := by
      ext w; simp [q, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [heq]
    refine HasFDerivAt.fun_sum fun i _ => ?_
    let L : W →L[ℝ] ℝ := (EuclideanSpace.proj i).comp e.toContinuousLinearMap
    have hL : HasFDerivAt L L v := L.hasFDerivAt
    have hpow := hL.pow 2
    exact hpow.congr_fderiv (ContinuousLinearMap.ext fun h => by simp [L])
  have hq_norm_le : ∀ v h, ‖fderiv ℝ q v h‖ ≤ 2 * ‖e v‖ * ‖e h‖ := by
    intro v h
    rw [(hq_fderiv v).fderiv]
    have hsum : (∑ i : Fin (Module.finrank ℝ W),
        (2 * e v i) • ((EuclideanSpace.proj i).comp e.toContinuousLinearMap)) h =
        2 * ∑ i : Fin (Module.finrank ℝ W), e v i * e h i := by
      simp [Finset.mul_sum, mul_assoc]
    rw [hsum, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs : |∑ i : Fin (Module.finrank ℝ W), e v i * e h i| ≤ ‖e v‖ * ‖e h‖ := by
      have h1 : (∑ i : Fin (Module.finrank ℝ W), e v i * e h i) ^ 2 ≤
          (∑ i, (e v i) ^ 2) * (∑ i, (e h i) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => e v i) (fun i => e h i)
      have hsq : |∑ i : Fin (Module.finrank ℝ W), e v i * e h i| ^ 2 ≤ (‖e v‖ * ‖e h‖) ^ 2 := by
        rw [sq_abs, mul_pow]
        simpa [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          using h1
      nlinarith [abs_nonneg (∑ i : Fin (Module.finrank ℝ W), e v i * e h i),
        mul_nonneg (norm_nonneg (e v)) (norm_nonneg (e h))]
    linarith
  -- Uniform bound on `|deriv smoothBump|` on `[0, 1]` (and `0` outside)
  have hsb_cd : ContDiff ℝ 1 smoothBump := smoothBump_contDiff 1
  have hsb_d_cont : Continuous (deriv smoothBump) := hsb_cd.continuous_deriv le_rfl
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hsb_d_cont.continuousOn
  set B : ℝ := max 1 B0
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsb_d_le : ∀ s : ℝ, |deriv smoothBump s| ≤ B := by
    intro s
    by_cases hs0 : s < 1 / 4
    · have hev : smoothBump =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hs0] with t ht
        exact smoothBump_of_le ht.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hB_pos.le
    · by_cases hs1 : 1 < s
      · have hev : smoothBump =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hs1] with t ht
          exact smoothBump_of_ge ht.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact hB_pos.le
      · have hmem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        exact (by simpa [Real.norm_eq_abs] using hB0 s hmem : |deriv smoothBump s| ≤ B0).trans
          (le_max_right 1 B0)
  set K : ℝ := max (max 1 (4 * Real.log (1 + M2 ^ 2))) (2 * B * M1 * M2 / η)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
  set R : ℝ := M1 * Real.exp (K / 2)
  have hR_ge1 : 1 ≤ R := by
    have : 1 ≤ Real.exp (K / 2) := Real.one_le_exp (by linarith)
    nlinarith [show (1 : ℝ) ≤ M1 from le_max_left _ _]
  let β : W → ℝ := fun v => smoothBump (Real.log (1 + q v) / K)
  have hlog_pos : ∀ v, 0 < 1 + q v := fun v => by have := sq_nonneg ‖e v‖; positivity
  have hβ_cd : ContDiff ℝ r β := by
    have hs : ContDiff ℝ r (fun v => Real.log (1 + q v) / K) :=
      (((contDiff_const.add (hq_cd.of_le (by simp))).log fun v => (hlog_pos v).ne').div_const K)
    exact (smoothBump_contDiff r).comp hs
  have hβ_fd : ∀ v, HasFDerivAt β
      ((deriv smoothBump (Real.log (1 + q v) / K) / (K * (1 + q v))) • fderiv ℝ q v) v := by
    intro v
    have hq_d : HasFDerivAt q (fderiv ℝ q v) v := by
      rw [(hq_fderiv v).fderiv]; exact hq_fderiv v
    have hs1 : HasFDerivAt (fun w => 1 + q w) (fderiv ℝ q v) v := hq_d.const_add (1 : ℝ)
    have hs2 : HasFDerivAt (fun w => Real.log (1 + q w)) ((1 + q v)⁻¹ • fderiv ℝ q v) v :=
      hs1.log (hlog_pos v).ne'
    have hs3 : HasFDerivAt (fun w => Real.log (1 + q w) / K)
        (K⁻¹ • ((1 + q v)⁻¹ • fderiv ℝ q v)) v := by
      have h := hs2.const_mul K⁻¹
      simpa [div_eq_inv_mul] using h
    have hsb_d : HasDerivAt smoothBump (deriv smoothBump (Real.log (1 + q v) / K))
        (Real.log (1 + q v) / K) := (hsb_cd.differentiable (by norm_num) _).hasDerivAt
    refine (hsb_d.comp_hasFDerivAt v hs3).congr_fderiv ?_
    ext h
    simp only [smul_apply, smul_eq_mul]
    field_simp
  refine ⟨β, R, hR_ge1, hβ_cd, fun v => smoothBump_mem_Icc _, ?_, ?_, ?_, ?_⟩
  · intro v hv
    apply smoothBump_of_le
    have hqv : q v ≤ M2 ^ 2 := by
      calc ‖e v‖ ^ 2 ≤ (M2 * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (he_up v) 2
        _ ≤ (M2 * 1) ^ 2 := pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hv hM2_pos.le) 2
        _ = M2 ^ 2 := by ring
    have hlog : Real.log (1 + q v) ≤ Real.log (1 + M2 ^ 2) :=
      Real.log_le_log (hlog_pos v) (by linarith)
    have hK4 : 4 * Real.log (1 + M2 ^ 2) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
    exact (div_le_iff₀ hK_pos).mpr (by linarith)
  · intro v hv
    apply smoothBump_of_ge
    have hev : Real.exp (K / 2) ≤ ‖e v‖ := by
      have h1 : R ≤ M1 * ‖e v‖ := hv.trans (he_lo v)
      exact le_of_mul_le_mul_left h1 hM1_pos
    have hqv : Real.exp K ≤ 1 + q v := by
      have h2 : Real.exp K = (Real.exp (K / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : (Real.exp (K / 2)) ^ 2 ≤ ‖e v‖ ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hev 2
      linarith
    have hlog : K ≤ Real.log (1 + q v) := by
      have := Real.log_le_log (Real.exp_pos K) hqv
      rwa [Real.log_exp] at this
    exact (one_le_div hK_pos).mpr hlog
  · intro v
    rw [(hβ_fd v).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hη.le fun h => ?_
    simp only [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (mul_pos hK_pos (hlog_pos v))]
    have hq_b := hq_norm_le v h
    rw [Real.norm_eq_abs] at hq_b
    have hfrac : ‖e v‖ / (1 + q v) ≤ 1 := by
      rw [div_le_one (hlog_pos v)]
      dsimp [q]; nlinarith [sq_nonneg (‖e v‖ - 1)]
    have hK_b : 2 * B * M1 * M2 / η ≤ K := le_max_right _ _
    have hKB : 2 * B * M2 / K ≤ η := by
      have hM1 : 1 ≤ M1 := le_max_left _ _
      have h1 : 2 * B * M2 ≤ 2 * B * M1 * M2 := by nlinarith [mul_pos hB_pos hM2_pos]
      exact (div_le_iff₀ hK_pos).mpr (by
        have := (div_le_iff₀ hη).mp hK_b; linarith)
    calc |deriv smoothBump (Real.log (1 + q v) / K)| / (K * (1 + q v)) * |fderiv ℝ q v h|
        ≤ B / (K * (1 + q v)) * (2 * ‖e v‖ * ‖e h‖) :=
          mul_le_mul (div_le_div_of_nonneg_right (hsb_d_le _) (by positivity)) hq_b
            (abs_nonneg _) (by positivity)
      _ = (2 * B / K) * (‖e v‖ / (1 + q v)) * ‖e h‖ := by field_simp
      _ ≤ (2 * B / K) * 1 * (M2 * ‖h‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity)) (he_up h)
            (norm_nonneg _) (by positivity)
      _ = (2 * B * M2 / K) * ‖h‖ := by ring
      _ ≤ η * ‖h‖ := mul_le_mul_of_nonneg_right hKB (norm_nonneg h)
  · intro v
    have hnorm : ‖fderiv ℝ β v‖ ≤ 2 * B * M2 / K * (‖e v‖ / (1 + q v)) := by
      rw [(hβ_fd v).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      simp only [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (mul_pos hK_pos (hlog_pos v))]
      have hq_b := hq_norm_le v h
      rw [Real.norm_eq_abs] at hq_b
      calc |deriv smoothBump (Real.log (1 + q v) / K)| / (K * (1 + q v)) * |fderiv ℝ q v h|
          ≤ B / (K * (1 + q v)) * (2 * ‖e v‖ * ‖e h‖) :=
            mul_le_mul (div_le_div_of_nonneg_right (hsb_d_le _) (by positivity)) hq_b
              (abs_nonneg _) (by positivity)
        _ = (2 * B / K) * (‖e v‖ / (1 + q v)) * ‖e h‖ := by field_simp
        _ ≤ (2 * B / K) * (‖e v‖ / (1 + q v)) * (M2 * ‖h‖) :=
            mul_le_mul_of_nonneg_left (he_up h) (by positivity)
        _ = 2 * B * M2 / K * (‖e v‖ / (1 + q v)) * ‖h‖ := by ring
    have hfrac : ‖e v‖ ^ 2 / (1 + q v) ≤ 1 := by
      rw [div_le_one (hlog_pos v)]; dsimp [q]; linarith
    have hK_b : 2 * B * M1 * M2 / η ≤ K := le_max_right _ _
    have hKB : 2 * B * M1 * M2 / K ≤ η :=
      (div_le_iff₀ hK_pos).mpr (by have := (div_le_iff₀ hη).mp hK_b; linarith)
    calc ‖fderiv ℝ β v‖ * ‖v‖
        ≤ (2 * B * M2 / K * (‖e v‖ / (1 + q v))) * (M1 * ‖e v‖) :=
          mul_le_mul hnorm (he_lo v) (norm_nonneg v) (by positivity)
      _ = (2 * B * M1 * M2 / K) * (‖e v‖ ^ 2 / (1 + q v)) := by ring
      _ ≤ (2 * B * M1 * M2 / K) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ ≤ η := by linarith

/-- Small-ball smooth clamp on a finite-dimensional real normed space:
equals `id` on `‖p‖ ≤ δ`, vanishes for `‖p‖ ≥ C_norm * δ`, and has `‖clamp p‖ ≤ C_norm * δ`
where `C_norm` is independent of `δ`. -/
lemma exists_small_clamp_family {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (r : ℕ) :
    ∃ (C_norm : ℝ), 1 ≤ C_norm ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (β : P → ℝ), ContDiff ℝ r β ∧
        (∀ p, β p ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ p, ‖p‖ ≤ δ → β p = 1) ∧
        (∀ p, C_norm * δ ≤ ‖p‖ → β p = 0) := by
  obtain ⟨q, c₁, c₂, hc₁, hc₂, hq_cd, hq_b⟩ := exists_smooth_sq_norm P
  set C_norm : ℝ := max 1 (2 * Real.sqrt (c₂ / c₁))
  refine ⟨C_norm, le_max_left _ _, fun δ hδ => ?_⟩
  let β : P → ℝ := fun p => smoothBump (q p / (4 * c₂ * δ ^ 2))
  refine ⟨β, (smoothBump_contDiff r).comp ((hq_cd.of_le (by simp)).div_const _),
    fun p => smoothBump_mem_Icc _, ?_, ?_⟩
  · intro p hp
    apply smoothBump_of_le
    rw [div_le_iff₀ (by positivity)]
    have h1 := (hq_b p).2
    have h2 : ‖p‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    nlinarith
  · intro p hp
    apply smoothBump_of_ge
    rw [one_le_div (by positivity)]
    have h1 := (hq_b p).1
    have h2 : 2 * Real.sqrt (c₂ / c₁) * δ ≤ ‖p‖ :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le).trans hp
    have h3 : (2 * Real.sqrt (c₂ / c₁) * δ) ^ 2 ≤ ‖p‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have hsq : (2 * Real.sqrt (c₂ / c₁) * δ) ^ 2 = 4 * (c₂ / c₁) * δ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hsq] at h3
    calc 4 * c₂ * δ ^ 2 = c₁ * (4 * (c₂ / c₁) * δ ^ 2) := by field_simp
      _ ≤ c₁ * ‖p‖ ^ 2 := mul_le_mul_of_nonneg_left h3 hc₁.le
      _ ≤ q p := h1

/-- Helper: if `G : E_c × F → H` is `ContDiffBounded k` and `u : E_c → F` is `ContDiffBounded k`,
then `z ↦ G (z, u z)` is `ContDiffBounded k`. -/
lemma ContDiffBounded.comp_id_prod {E_c F H : Type}
    [NormedAddCommGroup E_c] [NormedSpace ℝ E_c]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} {G : E_c × F → H} {u : E_c → F}
    (hG : ContDiffBounded k G) (hu : ContDiffBounded k u) :
    ContDiffBounded k (fun z => G (z, u z)) := by
  induction k generalizing H G with
  | zero =>
    obtain ⟨B, hB, hGb⟩ := hG.2
    exact ⟨hG.1.comp (continuous_id.prodMk hu.1), B, hB, fun z => hGb (z, u z)⟩
  | succ k ih =>
    obtain ⟨B, hB, hGb⟩ := hG.1.2
    have hfd : ∀ z, HasFDerivAt (fun x => G (x, u x))
        (partialFst (fderiv ℝ G (z, u z)) +
         (partialSnd (fderiv ℝ G (z, u z))).comp (fderiv ℝ u z)) z := by
      intro z
      refine ((hG.2.1 (z, u z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).prodMk (hu.2.1 z).hasFDerivAt)).congr_fderiv ?_
      ext v
      have hsplit : (v, fderiv ℝ u z v) = (v, (0 : F)) + ((0 : E_c), fderiv ℝ u z v) := by
        ext <;> simp
      change fderiv ℝ G (z, u z) (v, fderiv ℝ u z v) =
        fderiv ℝ G (z, u z) (v, 0) + fderiv ℝ G (z, u z) (0, fderiv ℝ u z v)
      rw [hsplit, map_add]
    have hdG : ContDiffBounded k (fun z => fderiv ℝ G (z, u z)) :=
      ih hG.2.2 (hu.of_le (Nat.le_succ k))
    have h1 : ContDiffBounded k (fun z => partialFst (fderiv ℝ G (z, u z))) :=
      hdG.clm_comp_left partialFst
    have h2 : ContDiffBounded k (fun z => (partialSnd (fderiv ℝ G (z, u z))).comp (fderiv ℝ u z)) :=
      (hdG.clm_comp_left partialSnd).clm_comp hu.2.2
    exact ContDiffBounded.of_hasFDerivAt ⟨B, hB, fun z => hGb (z, u z)⟩ hfd (h1.add h2)

/-- Helper: if `‖B - C‖ ≤ ε` with `ε * ‖C⁻¹‖ < 1`, then `B` is invertible with
`‖B⁻¹‖ ≤ ‖C⁻¹‖ / (1 - ε * ‖C⁻¹‖)`. -/
lemma isUnit_clm_of_norm_sub_le {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : E ≃L[ℝ] E) {B : E →L[ℝ] E} {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 ≤ ε)
    (hCinv : ‖C.symm.toContinuousLinearMap‖ ≤ μ) (hεμ : ε * μ < 1)
    (hBC : ‖B - C.toContinuousLinearMap‖ ≤ ε) :
    ∃ u : E ≃L[ℝ] E, u.toContinuousLinearMap = B ∧
      ‖u.symm.toContinuousLinearMap‖ ≤ μ / (1 - ε * μ) := by
  have hB_lip : ∀ x y, ‖(B - C.toContinuousLinearMap) x - (B - C.toContinuousLinearMap) y‖ ≤
      ε * ‖x - y‖ := fun x y => by
    rw [← map_sub]
    exact ((B - C.toContinuousLinearMap).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hBC (norm_nonneg _))
  obtain ⟨ψ, hψ_eq, hψ_lip⟩ := exists_homeomorph_perturbation C hμ hε hCinv hεμ hB_lip
  have hψ_is_B : ∀ x, ψ x = B x := fun x => by
    rw [hψ_eq x]; change C x + (B x - C x) = B x; abel
  let leq : E ≃ₗ[ℝ] E :=
    { toFun := B
      invFun := ψ.symm
      left_inv := fun x => by rw [← hψ_is_B x]; exact ψ.symm_apply_apply x
      right_inv := fun y => by rw [← hψ_is_B (ψ.symm y)]; exact ψ.apply_symm_apply y
      map_add' := B.map_add
      map_smul' := B.map_smul }
  let cle : E ≃L[ℝ] E :=
    { leq with
      continuous_toFun := B.continuous
      continuous_invFun := ψ.symm.continuous }
  refine ⟨cle, ContinuousLinearMap.ext fun _ => rfl, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := sub_pos.mpr hεμ; positivity) fun y => ?_
  have h0 : ψ.symm 0 = 0 := by
    have h1 : ψ 0 = 0 := by rw [hψ_is_B 0, map_zero]
    have h2 : ψ.symm (ψ 0) = 0 := ψ.symm_apply_apply 0
    rwa [h1] at h2
  have := hψ_lip y 0
  rwa [h0, sub_zero, sub_zero] at this

/-- Mean-value Lipschitz bound from a uniform operator-norm bound on `fderiv`. -/
private lemma lipschitz_of_fderiv_le {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Differentiable ℝ f) {L : ℝ}
    (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (x y : E) :
    ‖f x - f y‖ ≤ L * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hf z).hasFDerivAt.hasFDerivWithinAt)
    (fun z _ => hb z) (mem_univ y) (mem_univ x)

/-- Smoothness of `Ring.inverse ∘ B` when `B x` is invertible for every `x`,
proved directly by induction on `r` using `hasFDerivAt_ringInverse`. -/
private lemma contDiff_ringInverse_of_unit {X E : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r : ℕ} {B : X → (E →L[ℝ] E)} (hB : ContDiff ℝ r B)
    (hunit : ∀ x, ∃ u : E ≃L[ℝ] E, u.toContinuousLinearMap = B x) :
    ContDiff ℝ r (fun x => Ring.inverse (B x)) := by
  have hinv_eq : ∀ x, ∀ u : E ≃L[ℝ] E, u.toContinuousLinearMap = B x →
      Ring.inverse (B x) = u.symm.toContinuousLinearMap := by
    intro x u hu; rw [← hu]
    let uu : (E →L[ℝ] E)ˣ :=
      ⟨u.toContinuousLinearMap, u.symm.toContinuousLinearMap,
        ContinuousLinearMap.ext fun y => u.apply_symm_apply y,
        ContinuousLinearMap.ext fun y => u.symm_apply_apply y⟩
    exact Ring.inverse_unit uu
  have hri_at : ∀ x, HasFDerivAt (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (-(ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)
        (Ring.inverse (B x)) (Ring.inverse (B x)))) (B x) := fun x => by
    obtain ⟨u, hu⟩ := hunit x
    let uu : (E →L[ℝ] E)ˣ :=
      ⟨u.toContinuousLinearMap, u.symm.toContinuousLinearMap,
        ContinuousLinearMap.ext fun y => u.apply_symm_apply y,
        ContinuousLinearMap.ext fun y => u.symm_apply_apply y⟩
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) uu
    have hu1 : (↑uu : E →L[ℝ] E) = B x := hu
    have hu2 : (↑uu⁻¹ : E →L[ℝ] E) = Ring.inverse (B x) := by
      rw [← hu1, Ring.inverse_unit]
    rw [hu1, hu2] at h; exact h
  induction r generalizing B with
  | zero =>
    change ContDiff ℝ 0 (fun x => Ring.inverse (B x))
    rw [contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      (hri_at x).continuousAt.comp hB.continuous.continuousAt
  | succ r ih =>
    have hinv_r : ContDiff ℝ r (fun x => Ring.inverse (B x)) :=
      ih (hB.of_le (by exact_mod_cast Nat.le_succ r))
        (fun x => hunit x) (fun x u hu => hinv_eq x u hu) (fun x => hri_at x)
    let leftM : X → (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := fun x =>
      ContinuousLinearMap.compL ℝ E E E (Ring.inverse (B x))
    let rightM : X → (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := fun x =>
      (ContinuousLinearMap.compL ℝ E E E).flip (Ring.inverse (B x))
    let dInv : X → (X →L[ℝ] E →L[ℝ] E) := fun x =>
      -((leftM x).comp ((rightM x).comp (fderiv ℝ B x)))
    have hfd : ∀ x, HasFDerivAt (fun y => Ring.inverse (B y)) (dInv x) x := fun x => by
      refine ((hri_at x).comp x (hB.differentiable (by simp) x).hasFDerivAt).congr_fderiv ?_
      ext v y; rfl
    have hcd_d : ContDiff ℝ r dInv := by
      have hL1 : ContDiff ℝ r leftM := (ContinuousLinearMap.compL ℝ E E E).contDiff.comp hinv_r
      have hL2 : ContDiff ℝ r rightM := (ContinuousLinearMap.compL ℝ E E E).flip.contDiff.comp hinv_r
      have hdB : ContDiff ℝ r (fderiv ℝ B) := hB.fderiv_right (by norm_cast)
      exact (hL1.clm_comp (hL2.clm_comp hdB)).neg
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hfd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun y => Ring.inverse (B y)) = dInv from funext fun x => (hfd x).fderiv]
    exact hcd_d

set_option maxHeartbeats 1200000 in

/-- Closedness of `{f : α →ᵇ β | ‖f‖ ≤ 1 ∧ UniformContinuous f}` without
`PseudoMetricSpace` vs `SeminormedAddGroup` diamond. -/
private lemma isClosed_norm_le_and_uc_bcf {α β : Type}
    [PseudoMetricSpace α] [NormedAddCommGroup β] :
    IsClosed {f : α →ᵇ β | ‖f‖ ≤ 1 ∧ UniformContinuous (f : α → β)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro F f hF htend
  refine ⟨?_, uniformContinuous_of_tendstoUniformly (fun n => (hF n).2)
    (tendstoUniformly_of_tendsto_bcf htend)⟩
  exact le_of_tendsto htend.norm (Filter.Eventually.of_forall fun n => (hF n).1)

/-- Pointwise norm bound on distance in `α →ᵇ β`, avoiding `PseudoMetricSpace` vs
`SeminormedAddGroup` diamond during `isDefEq`. -/
private lemma bcf_normed_dist_le {α β : Type} [TopologicalSpace α] [NormedAddCommGroup β]
    {f g : α →ᵇ β} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x - g x‖ ≤ C) :
    dist f g ≤ C :=
  (BoundedContinuousFunction.dist_le hC).mpr fun x => by rw [dist_eq_norm]; exact h x

/-- Pure-real arithmetic bound for `Φ_s` derivative contraction. -/
private lemma deriv_kernels_small_s_bound
    {μ_c lam η δ M_p R_max : ℝ}
    (hμ : 1 ≤ μ_c) (hlam0 : 0 ≤ lam) (hη_pos : 0 < η) (hη_lt1 : η < 1)
    (hδ_pos : 0 < δ) (hMp_ge1 : 1 ≤ M_p) (hRmax_ge1 : 1 ≤ R_max)
    (hδ_inv : M_p * δ * (1 + R_max) * μ_c ≤ η)
    (hδ_err : 16 * M_p * δ * (μ_c / (1 - η)) ^ 2 *
      (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam) ≤ η) :
    let μ_c' := μ_c / (1 - η)
    (M_p * δ + η * (M_p * δ * (1 + R_max))) * μ_c' +
      (lam * R_max + M_p * δ * (1 + R_max)) * (μ_c' ^ 2 * (M_p * δ * (1 + η))) ≤ 6 * η := by
  intro μ_c'
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt1
  have hμ'_ge1 : 1 ≤ μ_c' := (one_le_div h1η_pos).mpr (by linarith)
  have hMδ_pos : 0 ≤ M_p * δ := by positivity
  have hMδR_pos : 0 ≤ M_p * δ * (1 + R_max) := by positivity
  have hMδR_le1 : M_p * δ * (1 + R_max) ≤ 1 := by
    calc M_p * δ * (1 + R_max) ≤ M_p * δ * (1 + R_max) * μ_c :=
          le_mul_of_one_le_right hMδR_pos hμ
      _ ≤ η := hδ_inv
      _ ≤ 1 := hη_lt1.le
  have h1 : (M_p * δ + η * (M_p * δ * (1 + R_max))) * μ_c' ≤
      2 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam) := by
    have ha : M_p * δ + η * (M_p * δ * (1 + R_max)) ≤ 2 * (M_p * δ * (1 + R_max)) := by
      have h_a1 : M_p * δ ≤ M_p * δ * (1 + R_max) :=
        le_mul_of_one_le_right hMδ_pos (by linarith)
      have h_a2 : η * (M_p * δ * (1 + R_max)) ≤ 1 * (M_p * δ * (1 + R_max)) :=
        mul_le_mul_of_nonneg_right hη_lt1.le hMδR_pos
      linarith
    have hb : 2 * (M_p * δ * (1 + R_max)) * μ_c' ≤
        2 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam) := by
      have hp1 : μ_c' ≤ μ_c' ^ 2 := by
        simpa [sq] using mul_le_mul_of_nonneg_right hμ'_ge1 (by linarith : 0 ≤ μ_c')
      have hp2 : 1 + R_max ≤ (1 + R_max) ^ 2 := by
        simpa [sq] using mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 1 + R_max) (by linarith : 0 ≤ 1 + R_max)
      calc 2 * (M_p * δ * (1 + R_max)) * μ_c'
          = 2 * M_p * δ * μ_c' * (1 + R_max) := by ring
        _ ≤ 2 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 := by
            refine mul_le_mul ?_ hp2 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hp1 (by positivity)
        _ ≤ 2 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) :=
            le_mul_of_one_le_right (by positivity) (by linarith)
        _ ≤ 2 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam) :=
            le_mul_of_one_le_right (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_right ha (by linarith)).trans hb
  have h2 : (lam * R_max + M_p * δ * (1 + R_max)) * (μ_c' ^ 2 * (M_p * δ * (1 + η))) ≤
      4 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam) := by
    have hA : lam * R_max + M_p * δ * (1 + R_max) ≤ (1 + lam) * (1 + R_max) := by
      have ha1 : lam * R_max ≤ lam * (1 + R_max) :=
        mul_le_mul_of_nonneg_left (by linarith) hlam0
      have ha2 : M_p * δ * (1 + R_max) ≤ 1 + R_max :=
        hMδR_le1.trans (by linarith)
      linarith
    have hB : μ_c' ^ 2 * (M_p * δ * (1 + η)) ≤ 2 * M_p * δ * μ_c' ^ 2 := by
      have hb1 : M_p * δ * (1 + η) ≤ 2 * M_p * δ := by
        have := mul_le_mul_of_nonneg_left (by linarith : 1 + η ≤ 2) hMδ_pos
        linarith
      calc μ_c' ^ 2 * (M_p * δ * (1 + η))
          ≤ μ_c' ^ 2 * (2 * M_p * δ) := mul_le_mul_of_nonneg_left hb1 (sq_nonneg _)
        _ = 2 * M_p * δ * μ_c' ^ 2 := by ring
    calc (lam * R_max + M_p * δ * (1 + R_max)) * (μ_c' ^ 2 * (M_p * δ * (1 + η)))
        ≤ ((1 + lam) * (1 + R_max)) * (2 * M_p * δ * μ_c' ^ 2) :=
          mul_le_mul hA hB (by positivity) (by positivity)
      _ = 2 * M_p * δ * μ_c' ^ 2 * (1 + R_max) * (1 + lam) := by ring
      _ ≤ 4 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam) := by
          have hp2 : 1 + R_max ≤ (1 + R_max) ^ 2 := by
            simpa [sq] using mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 1 + R_max) (by linarith : 0 ≤ 1 + R_max)
          have hstep : 2 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ≤
              4 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) := by
            calc 2 * M_p * δ * μ_c' ^ 2 * (1 + R_max)
                ≤ 4 * M_p * δ * μ_c' ^ 2 * (1 + R_max) := by
                  have : 0 ≤ M_p * δ * μ_c' ^ 2 * (1 + R_max) := by positivity
                  linarith
              _ ≤ 4 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 :=
                  mul_le_mul_of_nonneg_left hp2 (by positivity)
              _ ≤ 4 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) :=
                  le_mul_of_one_le_right (by positivity) (by linarith)
          exact mul_le_mul_of_nonneg_right hstep (by linarith)
  linarith

/-- Pure-real arithmetic bound for `Φ_u` derivative contraction. -/
private lemma deriv_kernels_small_u_bound
    {μ_c lam η δ M_p R_max : ℝ}
    (hμ : 1 ≤ μ_c) (hlam0 : 0 ≤ lam) (hη_pos : 0 < η) (hη_lt1 : η < 1)
    (hδ_pos : 0 < δ) (hMp_ge1 : 1 ≤ M_p) (hRmax_ge1 : 1 ≤ R_max)
    (hδ_err : 16 * M_p * δ * (μ_c / (1 - η)) ^ 2 *
      (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam) ≤ η)
    (hκ_lt1 : lam * (1 + η) * (μ_c / (1 - η)) + 6 * η < 1) :
    let μ_c' := μ_c / (1 - η)
    lam * η * μ_c' +
      lam * (2 * R_max * (M_p * δ * (1 + η)) + (M_p * δ + 2 * η * (M_p * δ * (1 + R_max)))) ≤
      6 * η := by
  intro μ_c'
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt1
  have hμ'_ge1 : 1 ≤ μ_c' := (one_le_div h1η_pos).mpr (by linarith)
  have hMδ_pos : 0 ≤ M_p * δ := by positivity
  have hlam_μ'_le1 : lam * μ_c' ≤ 1 := by
    have h1 : lam * μ_c' ≤ lam * (1 + η) * μ_c' := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 1 + η) hlam0)
        (by linarith : 0 ≤ μ_c')
      linarith
    linarith
  have hterm1 : lam * η * μ_c' ≤ 2 * η := by
    calc lam * η * μ_c' = η * (lam * μ_c') := by ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hlam_μ'_le1 hη_pos.le
      _ ≤ 2 * η := by linarith
  have hinner : 2 * R_max * (M_p * δ * (1 + η)) +
      (M_p * δ + 2 * η * (M_p * δ * (1 + R_max))) ≤ 7 * M_p * δ * (1 + R_max) := by
    have ha : 2 * R_max * (M_p * δ * (1 + η)) ≤ 4 * M_p * δ * R_max := by
      have h1 : 1 + η ≤ 2 := by linarith
      calc 2 * R_max * (M_p * δ * (1 + η))
          = (2 * M_p * δ * R_max) * (1 + η) := by ring
        _ ≤ (2 * M_p * δ * R_max) * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * M_p * δ * R_max := by ring
    have hb : 2 * η * (M_p * δ * (1 + R_max)) ≤ 2 * M_p * δ * (1 + R_max) := by
      have h1 : 2 * η ≤ 2 := by linarith
      calc 2 * η * (M_p * δ * (1 + R_max))
          = (M_p * δ * (1 + R_max)) * (2 * η) := by ring
        _ ≤ (M_p * δ * (1 + R_max)) * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * M_p * δ * (1 + R_max) := by ring
    have hc : M_p * δ ≤ M_p * δ * (1 + R_max) := le_mul_of_one_le_right hMδ_pos (by linarith)
    have hd : 4 * M_p * δ * R_max ≤ 4 * M_p * δ * (1 + R_max) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hterm2 : lam * (7 * M_p * δ * (1 + R_max)) ≤
      16 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam) := by
    have hp1 : 1 ≤ μ_c' ^ 2 := one_le_pow₀ hμ'_ge1
    have hp2 : 1 + R_max ≤ (1 + R_max) ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 1 + R_max) (by linarith : 0 ≤ 1 + R_max)
    calc lam * (7 * M_p * δ * (1 + R_max))
        ≤ (1 + lam) * (16 * M_p * δ * (1 + R_max)) :=
          mul_le_mul (by linarith) (by linarith [mul_nonneg hMδ_pos (by linarith : 0 ≤ 1 + R_max)])
            (by positivity) (by linarith)
      _ = 16 * M_p * δ * (1 + R_max) * (1 + lam) := by ring
      _ ≤ 16 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          calc 16 * M_p * δ * (1 + R_max)
              ≤ 16 * M_p * δ * μ_c' ^ 2 * (1 + R_max) :=
                mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hp1) (by linarith)
            _ ≤ 16 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 :=
                mul_le_mul_of_nonneg_left hp2 (by positivity)
            _ ≤ 16 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) :=
                le_mul_of_one_le_right (by positivity) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hinner hlam0
  linarith

set_option maxHeartbeats 600000 in
/-- Standalone truncated stable-direction derivative kernel `Φ_s`. -/
private lemma exists_deriv_kernel_s
    {E_c E_s E_u : Type}
    [NormedAddCommGroup E_c] [NormedSpace ℝ E_c] [FiniteDimensional ℝ E_c]
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [FiniteDimensional ℝ E_s]
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] [FiniteDimensional ℝ E_u]
    (C : E_c ≃L[ℝ] E_c) (D_s : E_s →L[ℝ] E_s)
    {μ_c lam η δ : ℝ} (hμ : 1 ≤ μ_c) (hlam0 : 0 ≤ lam)
    (hη_pos : 0 < η) (hη_lt14 : η ≤ 1 / 4) (hδ_pos : 0 < δ)
    (r : ℕ) (hr : 1 ≤ r)
    (hCinv : ‖C.symm.toContinuousLinearMap‖ ≤ μ_c)
    (hDs : ‖D_s‖ ≤ lam)
    {C_ps R_W M_p R_max : ℝ}
    (hCps_le : C_ps ≤ M_p) (hRW_le : R_W ≤ R_max)
    (hMp_ge1 : 1 ≤ M_p) (hRmax_ge1 : 1 ≤ R_max) (hCps_ge1 : 1 ≤ C_ps) (hRW_ge1 : 1 ≤ R_W)
    (hδ_inv : M_p * δ * (1 + R_max) * μ_c ≤ η)
    (hδ_err : 16 * M_p * δ * (μ_c / (1 - η)) ^ 2 *
      (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam) ≤ η)
    (hδ_c0_μ : 2 * δ * μ_c ≤ η / 2)
    (hκ_lt1 : lam * (1 + η) * (μ_c / (1 - η)) + 6 * η < 1)
    {β_W : ((E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)) → ℝ}
    (hβW_cd : ContDiff ℝ r β_W)
    (hβW_Icc : ∀ v, β_W v ∈ Set.Icc (0 : ℝ) 1)
    (hβW_1 : ∀ v, ‖v‖ ≤ 1 → β_W v = 1)
    (hβW_0 : ∀ v, R_W ≤ ‖v‖ → β_W v = 0)
    (hβW_d : ∀ v, ‖fderiv ℝ β_W v‖ ≤ η)
    (hβW_vd : ∀ v, ‖fderiv ℝ β_W v‖ * ‖v‖ ≤ η)
    {β_ps : ((E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_s) × (E_s × E_u →L[ℝ] E_s)) → ℝ}
    (hβps_cd : ContDiff ℝ r β_ps)
    (hβps_Icc : ∀ p, β_ps p ∈ Set.Icc (0 : ℝ) 1)
    (hβps_1 : ∀ p, ‖p‖ ≤ δ → β_ps p = 1)
    (hβps_0 : ∀ p, C_ps * δ ≤ ‖p‖ → β_ps p = 0) :
    let W := (E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)
    let P_s := (E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_s) × (E_s × E_u →L[ℝ] E_s)
    let μ_c' := μ_c / (1 - η)
    let κ := lam * (1 + η) * μ_c' + 6 * η
    let toCLM : W →L[ℝ] (E_c →L[ℝ] E_s × E_u) := clmProdTo
    ∃ Φ_s : P_s × W → (E_c →L[ℝ] E_s),
      ContDiffBounded r Φ_s ∧
      (∀ (p : P_s) (v : W), ‖partialSnd (fderiv ℝ Φ_s (p, v))‖ ≤ κ) ∧
      (∀ (p : P_s) (v : W), ‖p‖ ≤ δ → ‖v‖ ≤ 1 →
        Φ_s (p, v) = (D_s.comp v.1 + p.2.2.1 + p.2.2.2.comp (toCLM v)).comp
          (Ring.inverse (C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v)))) ∧
      (∀ (p : P_s) (v : W), ‖p‖ ≤ δ → ‖v‖ ≤ 1 → ‖Φ_s (p, v)‖ ≤ 1) ∧
      (∀ (p : P_s) (v : W), ‖p‖ ≤ δ → ‖v‖ ≤ 1 →
        ∃ u_cl : E_c ≃L[ℝ] E_c,
          u_cl.toContinuousLinearMap = C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v) ∧
          ‖u_cl.symm.toContinuousLinearMap‖ ≤ μ_c') ∧
      Differentiable ℝ Φ_s ∧
      (∃ BΦs : ℝ, 0 ≤ BΦs ∧ ∀ a b, ‖Φ_s a - Φ_s b‖ ≤ BΦs * ‖a - b‖) := by
  intro W P_s μ_c' κ toCLM
  have hη_lt1 : η < 1 := by linarith
  have h2δμ_lt : (2 * δ) * μ_c < 1 := by linarith only [hδ_c0_μ, hη_lt14]
  have hμ_pos : 0 < μ_c := lt_of_lt_of_le zero_lt_one hμ
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt1
  have hμ'_ge1 : 1 ≤ μ_c' := (one_le_div h1η_pos).mpr (by linarith)
  have hκ_pos : 0 < κ :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hlam0 (by linarith)) (zero_le_one.trans hμ'_ge1))
      (by linarith)
  have hto_norm : ‖toCLM‖ ≤ 1 := norm_clmProdTo_le
  let χ_W : W → W := fun v => β_W v • v
  have hχW_cd : ContDiff ℝ r χ_W := hβW_cd.smul contDiff_id
  have hχW_norm : ∀ v, ‖χ_W v‖ ≤ R_W := fun v => by
    by_cases hv : ‖v‖ ≤ R_W
    · change ‖β_W v • v‖ ≤ R_W
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβW_Icc v).1]
      exact (mul_le_mul_of_nonneg_right (hβW_Icc v).2 (norm_nonneg v)).trans (by linarith)
    · change ‖β_W v • v‖ ≤ R_W
      rw [hβW_0 v (not_le.mp hv).le, zero_smul, norm_zero]; linarith
  have hχW_d : ∀ v, ‖fderiv ℝ χ_W v‖ ≤ 1 + η := fun v => by
    have hfd : HasFDerivAt χ_W ((β_W v) • ContinuousLinearMap.id ℝ W +
        (fderiv ℝ β_W v).smulRight v) v :=
      (((hβW_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) v).hasFDerivAt).smul
        (hasFDerivAt_id v)).congr_fderiv (ContinuousLinearMap.ext fun h => by rfl)
    rw [hfd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    change ‖β_W v • h + (fderiv ℝ β_W v h) • v‖ ≤ (1 + η) * ‖h‖
    calc ‖β_W v • h + (fderiv ℝ β_W v h) • v‖
        ≤ ‖β_W v • h‖ + ‖(fderiv ℝ β_W v h) • v‖ := norm_add_le _ _
      _ = β_W v * ‖h‖ + |fderiv ℝ β_W v h| * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hβW_Icc v).1]
      _ ≤ 1 * ‖h‖ + (‖fderiv ℝ β_W v‖ * ‖h‖) * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hβW_Icc v).2 (norm_nonneg h))
            (mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using (fderiv ℝ β_W v).le_opNorm h) (norm_nonneg v))
      _ = (1 + ‖fderiv ℝ β_W v‖ * ‖v‖) * ‖h‖ := by ring
      _ ≤ (1 + η) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith [hβW_vd v]) (norm_nonneg h)
  -- Helper `B_s(p, v)` and `B_u(p, v)`
  let B_s : P_s × W → (E_c →L[ℝ] E_c) := fun ⟨p, v⟩ =>
    C.toContinuousLinearMap +
      β_ps p • (p.1 + p.2.1.comp (toCLM (χ_W v)))
  have hBs_close : ∀ pv : P_s × W, ‖B_s pv - C.toContinuousLinearMap‖ ≤ η / μ_c := by
    rintro ⟨p, v⟩
    dsimp only [B_s]; rw [add_sub_cancel_left]
    by_cases hp : ‖p‖ ≤ C_ps * δ
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβps_Icc p).1]
      have hp1 : ‖p.1‖ ≤ C_ps * δ := (norm_fst_le p).trans hp
      have hp21 : ‖p.2.1‖ ≤ C_ps * δ := (norm_fst_le p.2).trans ((norm_snd_le p).trans hp)
      have hχ : ‖toCLM (χ_W v)‖ ≤ R_max :=
        ((toCLM.le_opNorm _).trans (mul_le_mul hto_norm (hχW_norm v) (norm_nonneg _) zero_le_one)).trans
          (by linarith [hRW_le])
      have hinner : ‖p.1 + p.2.1.comp (toCLM (χ_W v))‖ ≤ M_p * δ * (1 + R_max) := by
        calc ‖p.1 + p.2.1.comp (toCLM (χ_W v))‖
            ≤ ‖p.1‖ + ‖p.2.1‖ * ‖toCLM (χ_W v)‖ :=
              (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))
          _ ≤ C_ps * δ + (C_ps * δ) * R_max :=
              add_le_add hp1 (mul_le_mul hp21 hχ (norm_nonneg _) (by positivity))
          _ = C_ps * δ * (1 + R_max) := by ring
          _ ≤ M_p * δ * (1 + R_max) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hCps_le) hδ_pos.le) (by linarith)
      calc β_ps p * ‖p.1 + p.2.1.comp (toCLM (χ_W v))‖
          ≤ 1 * (M_p * δ * (1 + R_max)) :=
            mul_le_mul (hβps_Icc p).2 hinner (norm_nonneg _) zero_le_one
        _ ≤ η / μ_c := by rw [one_mul, le_div_iff₀ hμ_pos]; exact hδ_inv
    · rw [hβps_0 p (not_le.mp hp).le, zero_smul, norm_zero]; positivity
  have hBs_unit : ∀ pv, ∃ u_cl : E_c ≃L[ℝ] E_c,
      u_cl.toContinuousLinearMap = B_s pv ∧ ‖u_cl.symm.toContinuousLinearMap‖ ≤ μ_c' := fun pv => by
    have hεμ : (η / μ_c) * μ_c = η := div_mul_cancel₀ η hμ_pos.ne'
    obtain ⟨u_cl, hu1, hu2⟩ := isUnit_clm_of_norm_sub_le C hμ_pos.le (by positivity) hCinv
      (by rwa [hεμ]) (hBs_close pv)
    exact ⟨u_cl, hu1, by rwa [hεμ] at hu2⟩
  let Φ_s : P_s × W → (E_c →L[ℝ] E_s) := fun ⟨p, v⟩ =>
    (β_ps p) • (((D_s.comp (χ_W v).1) +
      β_W v • (p.2.2.1 + p.2.2.2.comp (toCLM v))).comp (Ring.inverse (B_s (p, v))))
  have hΦs_cd : ContDiff ℝ r Φ_s := by
    have hB_cd : ContDiff ℝ r B_s := by
      have h1 : ContDiff ℝ r (fun pv : P_s × W => pv.1.1) :=
        contDiff_fst.comp contDiff_fst
      have h2 : ContDiff ℝ r (fun pv : P_s × W => pv.1.2.1.comp (toCLM (χ_W pv.2))) :=
        (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).clm_comp
          (toCLM.contDiff.comp (hχW_cd.comp contDiff_snd))
      exact contDiff_const.add ((hβps_cd.comp contDiff_fst).smul (h1.add h2))
    have hinv_cd : ContDiff ℝ r (fun pv => Ring.inverse (B_s pv)) :=
      contDiff_ringInverse_of_unit hB_cd (fun pv => let ⟨u_cl, hu1, _⟩ := hBs_unit pv; ⟨u_cl, hu1⟩)
    have hN1 : ContDiff ℝ r (fun pv : P_s × W => D_s.comp (χ_W pv.2).1) :=
      contDiff_const.clm_comp (contDiff_fst.comp (hχW_cd.comp contDiff_snd))
    have hN2 : ContDiff ℝ r (fun pv : P_s × W =>
        β_W pv.2 • (pv.1.2.2.1 + pv.1.2.2.2.comp (toCLM pv.2))) :=
      (hβW_cd.comp contDiff_snd).smul
        ((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).add
          ((contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).clm_comp
            (toCLM.contDiff.comp contDiff_snd)))
    exact (hβps_cd.comp contDiff_fst).smul ((hN1.add hN2).clm_comp hinv_cd)
  have hΦs_zero : ∀ pv : P_s × W, max (C_ps * δ) R_W ≤ ‖pv‖ → Φ_s pv = 0 := by
    rintro ⟨p, v⟩ hpv
    rw [Prod.norm_def] at hpv
    by_cases hp : C_ps * δ ≤ ‖p‖
    · simp [Φ_s, hβps_0 p hp]
    · have hv : R_W ≤ ‖v‖ := by
        have : C_ps * δ ≤ max (C_ps * δ) R_W := le_max_left _ _
        have : R_W ≤ max (C_ps * δ) R_W := le_max_right _ _
        rcases le_max_iff.mp hpv with h | h
        · linarith
        · linarith
      simp [Φ_s, χ_W, hβW_0 v hv]
  have hΦs_cdb : ContDiffBounded r Φ_s :=
    contDiffBounded_of_vanishes_outside hΦs_cd (by positivity) hΦs_zero
  have hDΦs_b : ∀ p v, ‖partialSnd (fderiv ℝ Φ_s (p, v))‖ ≤ κ := by
    intro p v
    by_cases hp : C_ps * δ ≤ ‖p‖
    · have hzero_fn : (fun w => Φ_s (p, w)) = fun _ => 0 := funext fun w => by simp [Φ_s, hβps_0 p hp]
      have hfd : partialSnd (fderiv ℝ Φ_s (p, v)) = fderiv ℝ (fun w => Φ_s (p, w)) v := by
        have h := ((hΦs_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (p, v)).hasFDerivAt.comp v
          ((hasFDerivAt_const p v).prodMk (hasFDerivAt_id v)))
        exact (h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)).fderiv.symm
      rw [hfd, hzero_fn, fderiv_const_apply, norm_zero]; exact hκ_pos.le
    · push Not at hp
      -- Compute `fderiv` of `w ↦ Φ_s (p, w)` explicitly
      obtain ⟨u_cl, hu1, hu2⟩ := hBs_unit (p, v)
      let Bv := B_s (p, v)
      let invBv : E_c →L[ℝ] E_c := Ring.inverse Bv
      have hinv_eq : invBv = u_cl.symm.toContinuousLinearMap := by
        change Ring.inverse (B_s (p, v)) = _
        rw [← hu1]
        let uu : (E_c →L[ℝ] E_c)ˣ :=
          ⟨u_cl.toContinuousLinearMap, u_cl.symm.toContinuousLinearMap,
            ContinuousLinearMap.ext fun y => u_cl.apply_symm_apply y,
            ContinuousLinearMap.ext fun y => u_cl.symm_apply_apply y⟩
        exact Ring.inverse_unit uu
      have hinv_norm : ‖invBv‖ ≤ μ_c' := by rwa [hinv_eq]
      let p21_d : W →L[ℝ] (E_c →L[ℝ] E_c) :=
        (ContinuousLinearMap.compL ℝ E_c (E_s × E_u) E_c p.2.1).comp toCLM
      let p222_d : W →L[ℝ] (E_c →L[ℝ] E_s) :=
        (ContinuousLinearMap.compL ℝ E_c (E_s × E_u) E_s p.2.2.2).comp toCLM
      let Ds_fst : W →L[ℝ] (E_c →L[ℝ] E_s) :=
        (ContinuousLinearMap.compL ℝ E_c E_s E_s D_s).comp (ContinuousLinearMap.fst ℝ _ _)
      have hp21_b : ‖p.2.1‖ ≤ M_p * δ := ((norm_fst_le p.2).trans ((norm_snd_le p).trans hp.le)).trans
        (by nlinarith [hCps_le, hδ_pos])
      have hp221_b : ‖p.2.2.1‖ ≤ M_p * δ :=
        ((norm_fst_le p.2.2).trans ((norm_snd_le p.2).trans ((norm_snd_le p).trans hp.le))).trans
          (by nlinarith [hCps_le, hδ_pos])
      have hp222_b : ‖p.2.2.2‖ ≤ M_p * δ :=
        ((norm_snd_le p.2.2).trans ((norm_snd_le p.2).trans ((norm_snd_le p).trans hp.le))).trans
          (by nlinarith [hCps_le, hδ_pos])
      have hfd_χ : HasFDerivAt χ_W (fderiv ℝ χ_W v) v := (hχW_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) v).hasFDerivAt
      have hfd_βW : HasFDerivAt β_W (fderiv ℝ β_W v) v := (hβW_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) v).hasFDerivAt
      have hfd_Bs : HasFDerivAt (fun w => B_s (p, w))
          ((β_ps p) • (p21_d.comp (fderiv ℝ χ_W v))) v := by
        have h1 : HasFDerivAt (fun w => p.1 + p21_d (χ_W w)) (p21_d.comp (fderiv ℝ χ_W v)) v :=
          (p21_d.hasFDerivAt.comp v hfd_χ).const_add p.1
        exact (h1.const_smul (β_ps p)).const_add C.toContinuousLinearMap
      let uu : (E_c →L[ℝ] E_c)ˣ :=
        ⟨u_cl.toContinuousLinearMap, u_cl.symm.toContinuousLinearMap,
          ContinuousLinearMap.ext fun y => u_cl.apply_symm_apply y,
          ContinuousLinearMap.ext fun y => u_cl.symm_apply_apply y⟩
      have hfd_inv : HasFDerivAt (fun w => Ring.inverse (B_s (p, w)))
          (-(ContinuousLinearMap.mulLeftRight ℝ (E_c →L[ℝ] E_c) invBv invBv).comp
            ((β_ps p) • (p21_d.comp (fderiv ℝ χ_W v)))) v := by
        have hri := hasFDerivAt_ringInverse (𝕜 := ℝ) uu
        have h1 : (↑uu : E_c →L[ℝ] E_c) = B_s (p, v) := hu1
        have h2 : (↑uu⁻¹ : E_c →L[ℝ] E_c) = invBv := hinv_eq.symm
        rw [h1, h2] at hri
        exact hri.comp v hfd_Bs
      let N_v : W → (E_c →L[ℝ] E_s) := fun w =>
        (Ds_fst (χ_W w)) + β_W w • (p.2.2.1 + p222_d w)
      have hfd_Nv : HasFDerivAt N_v
          (Ds_fst.comp (fderiv ℝ χ_W v) +
            ((β_W v) • p222_d + (fderiv ℝ β_W v).smulRight (p.2.2.1 + p222_d v))) v := by
        have h1 : HasFDerivAt (fun w => Ds_fst (χ_W w)) (Ds_fst.comp (fderiv ℝ χ_W v)) v :=
          Ds_fst.hasFDerivAt.comp v hfd_χ
        have h2 : HasFDerivAt (fun w => β_W w • (p.2.2.1 + p222_d w))
            ((β_W v) • p222_d + (fderiv ℝ β_W v).smulRight (p.2.2.1 + p222_d v)) v :=
          (hfd_βW.smul (p222_d.hasFDerivAt.const_add p.2.2.1)).congr_fderiv
            (ContinuousLinearMap.ext fun h => by rfl)
        exact h1.add h2
      have hfd_comp : HasFDerivAt (fun w => Φ_s (p, w))
          ((β_ps p) • ((((ContinuousLinearMap.compL ℝ E_c E_c E_s).flip invBv).comp
            (Ds_fst.comp (fderiv ℝ χ_W v) +
              ((β_W v) • p222_d + (fderiv ℝ β_W v).smulRight (p.2.2.1 + p222_d v)))) +
            (ContinuousLinearMap.compL ℝ E_c E_c E_s (N_v v)).comp
              (-(ContinuousLinearMap.mulLeftRight ℝ (E_c →L[ℝ] E_c) invBv invBv).comp
                ((β_ps p) • (p21_d.comp (fderiv ℝ χ_W v)))))) v := by
        have hclm := (ContinuousLinearMap.compL ℝ E_c E_c E_s).hasFDerivAt_of_bilinear hfd_Nv hfd_inv
        have hfull := hclm.const_smul (β_ps p)
        refine hfull.congr_fderiv (ContinuousLinearMap.ext fun dw => ContinuousLinearMap.ext fun y => ?_)
        simp only [smul_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR_apply,
          ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.smulRight_apply,
          smul_add, smul_neg, map_add, map_neg, map_smul]
        dsimp only [invBv, Bv]
        exact add_comm _ _
      have hfd_eq : partialSnd (fderiv ℝ Φ_s (p, v)) = fderiv ℝ (fun w => Φ_s (p, w)) v := by
        have h := ((hΦs_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (p, v)).hasFDerivAt.comp v
          ((hasFDerivAt_const p v).prodMk (hasFDerivAt_id v)))
        exact (h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)).fderiv.symm
      rw [hfd_eq, hfd_comp.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ hκ_pos.le fun dw => ?_
      change ‖β_ps p • (((Ds_fst (fderiv ℝ χ_W v dw) +
          (β_W v • p222_d dw + (fderiv ℝ β_W v dw) • (p.2.2.1 + p222_d v))).comp invBv) +
          (N_v v).comp (-(invBv.comp ((β_ps p • p21_d (fderiv ℝ χ_W v dw)).comp invBv))))‖ ≤ κ * ‖dw‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβps_Icc p).1]
      have hN_b : ‖N_v v‖ ≤ lam * R_max + M_p * δ * (1 + R_max) := by
        by_cases hv : ‖v‖ ≤ R_W
        · have h1 : ‖Ds_fst (χ_W v)‖ ≤ lam * R_max :=
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hDs ((norm_fst_le _).trans (hχW_norm v)) (norm_nonneg _) hlam0)).trans
              (by nlinarith [hRW_le, hlam0])
          have h2 : ‖β_W v • (p.2.2.1 + p222_d v)‖ ≤ M_p * δ * (1 + R_max) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβW_Icc v).1]
            have hpv_b : ‖p.2.2.1 + p222_d v‖ ≤ M_p * δ * (1 + R_max) := by
              calc ‖p.2.2.1 + p222_d v‖
                  ≤ ‖p.2.2.1‖ + ‖p.2.2.2‖ * ‖toCLM v‖ :=
                    (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))
                _ ≤ M_p * δ + M_p * δ * R_max := add_le_add hp221_b (mul_le_mul hp222_b
                    (((toCLM.le_opNorm v).trans (mul_le_mul hto_norm hv (norm_nonneg _) zero_le_one)).trans
                      (by linarith [hRW_le])) (norm_nonneg _) (by positivity))
                _ = M_p * δ * (1 + R_max) := by ring
            exact (mul_le_mul (hβW_Icc v).2 hpv_b (norm_nonneg _) zero_le_one).trans (by linarith)
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
        · have : N_v v = 0 := by simp [N_v, χ_W, hβW_0 v (not_le.mp hv).le]
          rw [this, norm_zero]; positivity
      have ht1 : ‖(Ds_fst (fderiv ℝ χ_W v dw)).comp invBv‖ ≤ lam * (1 + η) * μ_c' * ‖dw‖ := by
        calc ‖(Ds_fst (fderiv ℝ χ_W v dw)).comp invBv‖
            ≤ ‖Ds_fst (fderiv ℝ χ_W v dw)‖ * ‖invBv‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (lam * ((1 + η) * ‖dw‖)) * μ_c' := mul_le_mul
              ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hDs
                ((norm_fst_le _).trans (((fderiv ℝ χ_W v).le_opNorm dw).trans
                  (mul_le_mul_of_nonneg_right (hχW_d v) (norm_nonneg dw))))
                (norm_nonneg _) hlam0)) hinv_norm (norm_nonneg _) (by positivity)
          _ = lam * (1 + η) * μ_c' * ‖dw‖ := by ring
      have ht2 : ‖(β_W v • p222_d dw + (fderiv ℝ β_W v dw) • (p.2.2.1 + p222_d v)).comp invBv‖ ≤
          (M_p * δ + η * (M_p * δ * (1 + R_max))) * μ_c' * ‖dw‖ := by
        have ha : ‖β_W v • p222_d dw‖ ≤ M_p * δ * ‖dw‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβW_Icc v).1]
          calc β_W v * ‖p.2.2.2.comp (toCLM dw)‖
              ≤ 1 * (‖p.2.2.2‖ * (1 * ‖dw‖)) := mul_le_mul (hβW_Icc v).2
                ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_left ((toCLM.le_opNorm dw).trans
                    (mul_le_mul_of_nonneg_right hto_norm (norm_nonneg dw))) (norm_nonneg _)))
                (norm_nonneg _) zero_le_one
            _ ≤ M_p * δ * ‖dw‖ := by nlinarith [hp222_b, norm_nonneg dw]
        have hb : ‖(fderiv ℝ β_W v dw) • (p.2.2.1 + p222_d v)‖ ≤
            η * (M_p * δ * (1 + R_max)) * ‖dw‖ := by
          by_cases hv : ‖v‖ ≤ R_W
          · rw [norm_smul, Real.norm_eq_abs]
            have h1_op : |fderiv ℝ β_W v dw| ≤ ‖fderiv ℝ β_W v‖ * ‖dw‖ := by
              simpa [Real.norm_eq_abs] using (fderiv ℝ β_W v).le_opNorm dw
            have h1 : |fderiv ℝ β_W v dw| ≤ η * ‖dw‖ :=
              h1_op.trans (mul_le_mul_of_nonneg_right (hβW_d v) (norm_nonneg dw))
            have hpv_b : ‖p.2.2.1 + p222_d v‖ ≤ M_p * δ * (1 + R_max) := by
              calc ‖p.2.2.1 + p222_d v‖
                  ≤ ‖p.2.2.1‖ + ‖p.2.2.2‖ * ‖toCLM v‖ :=
                    (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))
                _ ≤ M_p * δ + M_p * δ * R_max := add_le_add hp221_b (mul_le_mul hp222_b
                    (((toCLM.le_opNorm v).trans (mul_le_mul hto_norm hv (norm_nonneg _) zero_le_one)).trans
                      (by linarith [hRW_le])) (norm_nonneg _) (by positivity))
                _ = M_p * δ * (1 + R_max) := by ring
            calc |fderiv ℝ β_W v dw| * ‖p.2.2.1 + p222_d v‖
                ≤ (η * ‖dw‖) * (M_p * δ * (1 + R_max)) :=
                  mul_le_mul h1 hpv_b (norm_nonneg _) (by positivity)
              _ = η * (M_p * δ * (1 + R_max)) * ‖dw‖ := by ring
          · have hzero : fderiv ℝ β_W v = 0 := by
              have hev : β_W =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
                filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
                  (by linarith [not_le.mp hv] : R_W < ‖v‖)] with w hw
                exact hβW_0 w hw.le
              rw [hev.fderiv_eq, fderiv_const_apply]
            simp [hzero]; positivity
        calc ‖(β_W v • p222_d dw + (fderiv ℝ β_W v dw) • (p.2.2.1 + p222_d v)).comp invBv‖
            ≤ ‖β_W v • p222_d dw + (fderiv ℝ β_W v dw) • (p.2.2.1 + p222_d v)‖ * ‖invBv‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (M_p * δ * ‖dw‖ + η * (M_p * δ * (1 + R_max)) * ‖dw‖) * μ_c' :=
              mul_le_mul ((norm_add_le _ _).trans (add_le_add ha hb)) hinv_norm (norm_nonneg _) (by positivity)
          _ = (M_p * δ + η * (M_p * δ * (1 + R_max))) * μ_c' * ‖dw‖ := by ring
      have ht3 : ‖(N_v v).comp (-(invBv.comp ((β_ps p • p21_d (fderiv ℝ χ_W v dw)).comp invBv)))‖ ≤
          (lam * R_max + M_p * δ * (1 + R_max)) * (μ_c' ^ 2 * (M_p * δ * (1 + η))) * ‖dw‖ := by
        have hdb : ‖β_ps p • p21_d (fderiv ℝ χ_W v dw)‖ ≤ M_p * δ * (1 + η) * ‖dw‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβps_Icc p).1]
          calc β_ps p * ‖p.2.1.comp (toCLM (fderiv ℝ χ_W v dw))‖
              ≤ 1 * (‖p.2.1‖ * (1 * ((1 + η) * ‖dw‖))) := mul_le_mul (hβps_Icc p).2
                ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_left ((toCLM.le_opNorm _).trans
                    (mul_le_mul hto_norm (((fderiv ℝ χ_W v).le_opNorm dw).trans
                      (mul_le_mul_of_nonneg_right (hχW_d v) (norm_nonneg dw))) (norm_nonneg _) zero_le_one))
                    (norm_nonneg _))) (norm_nonneg _) zero_le_one
            _ ≤ M_p * δ * (1 + η) * ‖dw‖ := by
                have hm := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hp21_b (by linarith : 0 ≤ 1 + η)) (norm_nonneg dw)
                linarith
        have hdinv : ‖-(invBv.comp ((β_ps p • p21_d (fderiv ℝ χ_W v dw)).comp invBv))‖ ≤
            μ_c' ^ 2 * (M_p * δ * (1 + η)) * ‖dw‖ := by
          rw [norm_neg]
          calc ‖invBv.comp ((β_ps p • p21_d (fderiv ℝ χ_W v dw)).comp invBv)‖
              ≤ ‖invBv‖ * (‖β_ps p • p21_d (fderiv ℝ χ_W v dw)‖ * ‖invBv‖) :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
            _ ≤ μ_c' * ((M_p * δ * (1 + η) * ‖dw‖) * μ_c') :=
                mul_le_mul hinv_norm (mul_le_mul hdb hinv_norm (norm_nonneg _) (by positivity))
                  (by positivity) (by positivity)
            _ = μ_c' ^ 2 * (M_p * δ * (1 + η)) * ‖dw‖ := by ring
        calc ‖(N_v v).comp (-(invBv.comp ((β_ps p • p21_d (fderiv ℝ χ_W v dw)).comp invBv)))‖
            ≤ (lam * R_max + M_p * δ * (1 + R_max)) * (μ_c' ^ 2 * (M_p * δ * (1 + η)) * ‖dw‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul hN_b hdinv (norm_nonneg _) (by positivity))
          _ = (lam * R_max + M_p * δ * (1 + R_max)) * (μ_c' ^ 2 * (M_p * δ * (1 + η))) * ‖dw‖ := by ring
      have hsmall : (M_p * δ + η * (M_p * δ * (1 + R_max))) * μ_c' +
          (lam * R_max + M_p * δ * (1 + R_max)) * (μ_c' ^ 2 * (M_p * δ * (1 + η))) ≤ 6 * η :=
        deriv_kernels_small_s_bound hμ hlam0 hη_pos hη_lt1 hδ_pos hMp_ge1 hRmax_ge1 hδ_inv hδ_err
      have htot : ‖(Ds_fst (fderiv ℝ χ_W v dw) +
          (β_W v • p222_d dw + (fderiv ℝ β_W v dw) • (p.2.2.1 + p222_d v))).comp invBv +
          (N_v v).comp (-(invBv.comp ((β_ps p • p21_d (fderiv ℝ χ_W v dw)).comp invBv)))‖ ≤ κ * ‖dw‖ := by
        have hsplit : (Ds_fst (fderiv ℝ χ_W v dw) +
            (β_W v • p222_d dw + (fderiv ℝ β_W v dw) • (p.2.2.1 + p222_d v))).comp invBv =
            (Ds_fst (fderiv ℝ χ_W v dw)).comp invBv +
            (β_W v • p222_d dw + (fderiv ℝ β_W v dw) • (p.2.2.1 + p222_d v)).comp invBv := by
          ext y; rfl
        rw [hsplit]
        set t1 := (Ds_fst (fderiv ℝ χ_W v dw)).comp invBv
        set t2 := (β_W v • p222_d dw + (fderiv ℝ β_W v dw) • (p.2.2.1 + p222_d v)).comp invBv
        set t3 := (N_v v).comp (-(invBv.comp ((β_ps p • p21_d (fderiv ℝ χ_W v dw)).comp invBv)))
        have htri : ‖t1 + t2 + t3‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ :=
          (norm_add_le (t1 + t2) t3).trans (add_le_add (norm_add_le t1 t2) le_rfl)
        have hsum : (lam * (1 + η) * μ_c' +
            (M_p * δ + η * (M_p * δ * (1 + R_max))) * μ_c' +
            (lam * R_max + M_p * δ * (1 + R_max)) * (μ_c' ^ 2 * (M_p * δ * (1 + η)))) * ‖dw‖ ≤
            κ * ‖dw‖ := mul_le_mul_of_nonneg_right (by dsimp [κ]; linarith only [hsmall]) (norm_nonneg dw)
        linarith only [htri, ht1, ht2, ht3, hsum]
      exact (mul_le_mul (hβps_Icc p).2 htot (norm_nonneg _) zero_le_one).trans (by linarith)
  have hΦs_exact : ∀ (p : P_s) (v : W), ‖p‖ ≤ δ → ‖v‖ ≤ 1 →
      Φ_s (p, v) = (D_s.comp v.1 + p.2.2.1 + p.2.2.2.comp (toCLM v)).comp
        (Ring.inverse (C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v))) := by
    intro p v hp hv
    simp [Φ_s, B_s, χ_W, hβps_1 p hp, hβW_1 v hv, add_assoc]
  have hΦs_norm1 : ∀ (p : P_s) (v : W), ‖p‖ ≤ δ → ‖v‖ ≤ 1 → ‖Φ_s (p, v)‖ ≤ 1 := by
    intro p v hp hv
    rw [hΦs_exact p v hp hv]
    have hbu := hBs_unit (p, v)
    obtain ⟨u_cl, hu1, hu2⟩ := hbu
    have hinv_n : ‖Ring.inverse (C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v))‖ ≤ μ_c' := by
      have heq_B : B_s (p, v) = C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v) := by
        simp [B_s, χ_W, hβps_1 p hp, hβW_1 v hv, add_assoc]
      rw [← heq_B, ← hu1]
      let uu : (E_c →L[ℝ] E_c)ˣ :=
        ⟨u_cl.toContinuousLinearMap, u_cl.symm.toContinuousLinearMap,
          ContinuousLinearMap.ext fun y => u_cl.apply_symm_apply y,
          ContinuousLinearMap.ext fun y => u_cl.symm_apply_apply y⟩
      have hinv_eq_uu : Ring.inverse (u_cl.toContinuousLinearMap) = u_cl.symm.toContinuousLinearMap :=
        Ring.inverse_unit uu
      rwa [hinv_eq_uu]
    have hnum : ‖D_s.comp v.1 + p.2.2.1 + p.2.2.2.comp (toCLM v)‖ ≤ lam + 2 * δ := by
      have h1 : ‖D_s.comp v.1‖ ≤ lam :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul hDs ((norm_fst_le v).trans hv) (norm_nonneg _) hlam0).trans (by linarith))
      have h2 : ‖p.2.2.1‖ ≤ δ := (norm_fst_le p.2.2).trans ((norm_snd_le p.2).trans ((norm_snd_le p).trans hp))
      have hto_v : ‖toCLM v‖ ≤ 1 :=
        (toCLM.le_opNorm v).trans ((mul_le_mul hto_norm hv (norm_nonneg v) zero_le_one).trans (by norm_num))
      have h3 : ‖p.2.2.2.comp (toCLM v)‖ ≤ δ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul ((norm_snd_le p.2.2).trans ((norm_snd_le p.2).trans ((norm_snd_le p).trans hp)))
            hto_v (norm_nonneg _) hδ_pos.le).trans (by linarith))
      linarith [norm_add_le (D_s.comp v.1 + p.2.2.1) (p.2.2.2.comp (toCLM v)),
        norm_add_le (D_s.comp v.1) p.2.2.1]
    calc _ ≤ (lam + 2 * δ) * μ_c' := (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hnum hinv_n (norm_nonneg _) (by positivity))
      _ ≤ κ := by
          have h2 : μ_c' ≤ 2 * μ_c := by
            dsimp [μ_c']; rw [div_le_iff₀ h1η_pos]
            have := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ 1 - η) (by linarith : 0 ≤ 2 * μ_c)
            linarith
          have h2δμ' : 2 * δ * μ_c' ≤ 6 * η := by
            have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * δ)
            linarith [hδ_c0_μ]
          have hlam_cmp : lam * μ_c' ≤ lam * (1 + η) * μ_c' := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 1 + η) hlam0) (by linarith : 0 ≤ μ_c')
            linarith
          dsimp [κ]; linarith
      _ ≤ 1 := hκ_lt1.le
  have hBs_unit_exact : ∀ (p : P_s) (v : W), ‖p‖ ≤ δ → ‖v‖ ≤ 1 →
      ∃ u_cl : E_c ≃L[ℝ] E_c,
        u_cl.toContinuousLinearMap = C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v) ∧
        ‖u_cl.symm.toContinuousLinearMap‖ ≤ μ_c' := by
    intro p v hp hv
    obtain ⟨u_cl, hu1, hu2⟩ := hBs_unit (p, v)
    have heq_B : B_s (p, v) = C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v) := by
      simp [B_s, χ_W, hβps_1 p hp, hβW_1 v hv, add_assoc]
    exact ⟨u_cl, hu1.trans heq_B, hu2⟩
  have hΦs_diff : Differentiable ℝ Φ_s := hΦs_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0))
  have hΦs_lip_ex : ∃ BΦs : ℝ, 0 ≤ BΦs ∧ ∀ a b, ‖Φ_s a - Φ_s b‖ ≤ BΦs * ‖a - b‖ := by
    obtain ⟨B, hB, hBb⟩ := (hΦs_cdb.of_le hr).2.2.bounded
    exact ⟨B, hB, lipschitz_of_fderiv_le hΦs_diff hBb⟩
  exact ⟨Φ_s, hΦs_cdb, hDΦs_b, hΦs_exact, hΦs_norm1, hBs_unit_exact, hΦs_diff, hΦs_lip_ex⟩

set_option maxHeartbeats 600000 in
/-- Standalone truncated unstable-direction derivative kernel `Φ_u`. -/
private lemma exists_deriv_kernel_u
    {E_c E_s E_u : Type}
    [NormedAddCommGroup E_c] [NormedSpace ℝ E_c] [FiniteDimensional ℝ E_c]
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [FiniteDimensional ℝ E_s]
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] [FiniteDimensional ℝ E_u]
    (C : E_c ≃L[ℝ] E_c) (D_u : E_u ≃L[ℝ] E_u)
    {μ_c lam η δ : ℝ} (hμ : 1 ≤ μ_c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hη_pos : 0 < η) (hη_lt1 : η < 1) (hδ_pos : 0 < δ)
    (r : ℕ) (hr : 1 ≤ r)
    (hC : ‖C.toContinuousLinearMap‖ ≤ μ_c)
    (hCinv : ‖C.symm.toContinuousLinearMap‖ ≤ μ_c)
    (hDu_inv : ‖D_u.symm.toContinuousLinearMap‖ ≤ lam)
    {C_pu R_WW M_p R_max : ℝ}
    (hCpu_le : C_pu ≤ M_p) (hRWW_le : R_WW ≤ R_max)
    (hMp_ge1 : 1 ≤ M_p) (hRmax_ge1 : 1 ≤ R_max) (hCpu_ge1 : 1 ≤ C_pu) (hRWW_ge1 : 1 ≤ R_WW)
    (hδ_inv : M_p * δ * (1 + R_max) * μ_c ≤ η)
    (hδ_err : 16 * M_p * δ * (μ_c / (1 - η)) ^ 2 *
      (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam) ≤ η)
    (hδ_le_η : δ ≤ η)
    (hδ_c0_μ : 2 * δ * μ_c ≤ η / 2)
    (hκ_lt1 : lam * (1 + η) * (μ_c / (1 - η)) + 6 * η < 1)
    {β_WW : (((E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)) × ((E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u))) → ℝ}
    (hβWW_cd : ContDiff ℝ r β_WW)
    (hβWW_Icc : ∀ v, β_WW v ∈ Set.Icc (0 : ℝ) 1)
    (hβWW_1 : ∀ v, ‖v‖ ≤ 1 → β_WW v = 1)
    (hβWW_0 : ∀ v, R_WW ≤ ‖v‖ → β_WW v = 0)
    (hβWW_d : ∀ v, ‖fderiv ℝ β_WW v‖ ≤ η)
    (hβWW_vd : ∀ v, ‖fderiv ℝ β_WW v‖ * ‖v‖ ≤ η)
    {β_pu : ((E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_u) × (E_s × E_u →L[ℝ] E_u)) → ℝ}
    (hβpu_cd : ContDiff ℝ r β_pu)
    (hβpu_Icc : ∀ p, β_pu p ∈ Set.Icc (0 : ℝ) 1)
    (hβpu_1 : ∀ p, ‖p‖ ≤ δ → β_pu p = 1)
    (hβpu_0 : ∀ p, C_pu * δ ≤ ‖p‖ → β_pu p = 0) :
    let W := (E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)
    let P_u := (E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_u) × (E_s × E_u →L[ℝ] E_u)
    let μ_c' := μ_c / (1 - η)
    let κ := lam * (1 + η) * μ_c' + 6 * η
    let toCLM : W →L[ℝ] (E_c →L[ℝ] E_s × E_u) := clmProdTo
    ∃ Φ_u : P_u × (W × W) → (E_c →L[ℝ] E_u),
      ContDiffBounded r Φ_u ∧
      (∀ (p : P_u) (v₁ v₂ : W),
        ‖partialMid (fderiv ℝ Φ_u (p, v₁, v₂))‖ + ‖partialLast (fderiv ℝ Φ_u (p, v₁, v₂))‖ ≤ κ) ∧
      (∀ (p : P_u) (v₁ v₂ : W), ‖p‖ ≤ δ → ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 →
        Φ_u (p, v₁, v₂) = D_u.symm.toContinuousLinearMap.comp
          (v₂.2.comp (C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v₁)) -
            p.2.2.1 - p.2.2.2.comp (toCLM v₁))) ∧
      (∀ (p : P_u) (v₁ v₂ : W), ‖p‖ ≤ δ → ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 → ‖Φ_u (p, v₁, v₂)‖ ≤ 1) ∧
      Differentiable ℝ Φ_u ∧
      (∃ BΦu : ℝ, 0 ≤ BΦu ∧ ∀ a b, ‖Φ_u a - Φ_u b‖ ≤ BΦu * ‖a - b‖) := by
  intro W P_u μ_c' κ toCLM
  have hμ_pos : 0 < μ_c := lt_of_lt_of_le zero_lt_one hμ
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt1
  have hμ'_ge1 : 1 ≤ μ_c' := (one_le_div h1η_pos).mpr (by linarith)
  have hκ_pos : 0 < κ :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hlam0 (by linarith)) (zero_le_one.trans hμ'_ge1))
      (by linarith)
  have hto_norm : ‖toCLM‖ ≤ 1 := norm_clmProdTo_le
  let B_u : P_u × (W × W) → (E_c →L[ℝ] E_c) := fun ⟨p, v₁, v₂⟩ =>
    C.toContinuousLinearMap +
      β_pu p • (p.1 + p.2.1.comp (toCLM (β_WW (v₁, v₂) • v₁)))
  have hBu_close : ∀ pv : P_u × (W × W), ‖B_u pv - C.toContinuousLinearMap‖ ≤ η / μ_c := by
    rintro ⟨p, v₁, v₂⟩
    dsimp only [B_u]; rw [add_sub_cancel_left]
    by_cases hp : ‖p‖ ≤ C_pu * δ
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβpu_Icc p).1]
      have hp1 : ‖p.1‖ ≤ C_pu * δ := (norm_fst_le p).trans hp
      have hp21 : ‖p.2.1‖ ≤ C_pu * δ := (norm_fst_le p.2).trans ((norm_snd_le p).trans hp)
      have hv1_b : ‖β_WW (v₁, v₂) • v₁‖ ≤ R_WW := by
        by_cases hv : ‖(v₁, v₂)‖ ≤ R_WW
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβWW_Icc _).1]
          exact (mul_le_mul_of_nonneg_right (hβWW_Icc _).2 (norm_nonneg v₁)).trans
            (by simpa using (norm_fst_le (v₁, v₂)).trans hv)
        · rw [hβWW_0 _ (not_le.mp hv).le, zero_smul, norm_zero]; linarith
      have hχ : ‖toCLM (β_WW (v₁, v₂) • v₁)‖ ≤ R_max :=
        ((toCLM.le_opNorm _).trans (mul_le_mul hto_norm hv1_b (norm_nonneg _) zero_le_one)).trans
          (by linarith [hRWW_le])
      have hinner : ‖p.1 + p.2.1.comp (toCLM (β_WW (v₁, v₂) • v₁))‖ ≤ M_p * δ * (1 + R_max) := by
        calc ‖p.1 + p.2.1.comp (toCLM (β_WW (v₁, v₂) • v₁))‖
            ≤ ‖p.1‖ + ‖p.2.1‖ * ‖toCLM (β_WW (v₁, v₂) • v₁)‖ :=
              (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))
          _ ≤ C_pu * δ + (C_pu * δ) * R_max :=
              add_le_add hp1 (mul_le_mul hp21 hχ (norm_nonneg _) (by positivity))
          _ = C_pu * δ * (1 + R_max) := by ring
          _ ≤ M_p * δ * (1 + R_max) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hCpu_le) hδ_pos.le) (by linarith)
      calc β_pu p * ‖p.1 + p.2.1.comp (toCLM (β_WW (v₁, v₂) • v₁))‖
          ≤ 1 * (M_p * δ * (1 + R_max)) :=
            mul_le_mul (hβpu_Icc p).2 hinner (norm_nonneg _) zero_le_one
        _ ≤ η / μ_c := by rw [one_mul, le_div_iff₀ hμ_pos]; exact hδ_inv
    · rw [hβpu_0 p (not_le.mp hp).le, zero_smul, norm_zero]; positivity
  -- Smoothness & uniform inverse bounds for `B_s` and `B_u`
  have hBu_unit : ∀ pv, ∃ u_cl : E_c ≃L[ℝ] E_c,
      u_cl.toContinuousLinearMap = B_u pv ∧ ‖u_cl.symm.toContinuousLinearMap‖ ≤ μ_c' := fun pv => by
    have hεμ : (η / μ_c) * μ_c = η := div_mul_cancel₀ η hμ_pos.ne'
    obtain ⟨u_cl, hu1, hu2⟩ := isUnit_clm_of_norm_sub_le C hμ_pos.le (by positivity) hCinv
      (by rwa [hεμ]) (hBu_close pv)
    exact ⟨u_cl, hu1, by rwa [hεμ] at hu2⟩
  -- Define `Φ_s` and `Φ_u`
  let Φ_u : P_u × (W × W) → (E_c →L[ℝ] E_u) := fun ⟨p, v₁, v₂⟩ =>
    (β_pu p) • (D_u.symm.toContinuousLinearMap.comp
      ((β_WW (v₁, v₂) • v₂.2).comp (B_u (p, v₁, v₂)) -
        β_WW (v₁, v₂) • (p.2.2.1 + p.2.2.2.comp (toCLM v₁))))
  -- Vanishing outside compact balls ⇒ `ContDiffBounded r` for `Φ_s` and `Φ_u`!
  have hΦu_cd : ContDiff ℝ r Φ_u := by
    have hB_cd : ContDiff ℝ r B_u := by
      have h1 : ContDiff ℝ r (fun pv : P_u × (W × W) => pv.1.1) :=
        contDiff_fst.comp contDiff_fst
      have h2 : ContDiff ℝ r (fun pv : P_u × (W × W) =>
          pv.1.2.1.comp (toCLM (β_WW pv.2 • pv.2.1))) :=
        (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).clm_comp
          (toCLM.contDiff.comp ((hβWW_cd.comp contDiff_snd).smul (contDiff_fst.comp contDiff_snd)))
      exact contDiff_const.add ((hβpu_cd.comp contDiff_fst).smul (h1.add h2))
    have hN1 : ContDiff ℝ r (fun pv : P_u × (W × W) =>
        (β_WW pv.2 • pv.2.2.2).comp (B_u pv)) :=
      ((hβWW_cd.comp contDiff_snd).smul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).clm_comp hB_cd
    have hN2 : ContDiff ℝ r (fun pv : P_u × (W × W) =>
        β_WW pv.2 • (pv.1.2.2.1 + pv.1.2.2.2.comp (toCLM pv.2.1))) :=
      (hβWW_cd.comp contDiff_snd).smul
        ((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).add
          ((contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).clm_comp
            (toCLM.contDiff.comp (contDiff_fst.comp contDiff_snd))))
    exact (hβpu_cd.comp contDiff_fst).smul (contDiff_const.clm_comp (hN1.sub hN2))
  have hΦu_zero : ∀ pv : P_u × (W × W), max (C_pu * δ) R_WW ≤ ‖pv‖ → Φ_u pv = 0 := by
    rintro ⟨p, v₁, v₂⟩ hpv
    rw [Prod.norm_def] at hpv
    by_cases hp : C_pu * δ ≤ ‖p‖
    · simp [Φ_u, hβpu_0 p hp]
    · have hv : R_WW ≤ ‖(v₁, v₂)‖ := by
        have : C_pu * δ ≤ max (C_pu * δ) R_WW := le_max_left _ _
        have : R_WW ≤ max (C_pu * δ) R_WW := le_max_right _ _
        rcases le_max_iff.mp hpv with h | h
        · linarith
        · linarith
      simp [Φ_u, hβWW_0 (v₁, v₂) hv]
  have hΦu_cdb : ContDiffBounded r Φ_u :=
    contDiffBounded_of_vanishes_outside hΦu_cd (by positivity) hΦu_zero
  -- Derivative contraction bounds `hDΦs` and `hDΦu` globally!
  have hDΦu_b : ∀ p v₁ v₂,
      ‖partialMid (fderiv ℝ Φ_u (p, v₁, v₂))‖ + ‖partialLast (fderiv ℝ Φ_u (p, v₁, v₂))‖ ≤ κ := by
    intro p v₁ v₂
    by_cases hp : C_pu * δ ≤ ‖p‖
    · have hzero_fn : (fun w : W × W => Φ_u (p, w)) = fun _ => 0 :=
        funext fun w => by simp [Φ_u, hβpu_0 p hp]
      have hm : partialMid (fderiv ℝ Φ_u (p, v₁, v₂)) = 0 := by
        have hΦu_d : HasFDerivAt Φ_u (fderiv ℝ Φ_u (p, v₁, v₂)) (p, v₁, v₂) :=
          (hΦu_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (p, v₁, v₂)).hasFDerivAt
        have hpath : HasFDerivAt (fun w : W => (p, (w, v₂)))
            ((0 : W →L[ℝ] P_u).prod ((ContinuousLinearMap.id ℝ W).prod (0 : W →L[ℝ] W))) v₁ :=
          (hasFDerivAt_const p v₁).prodMk ((hasFDerivAt_id v₁).prodMk (hasFDerivAt_const v₂ v₁))
        have h := hΦu_d.comp v₁ hpath
        have h1 : partialMid (fderiv ℝ Φ_u (p, v₁, v₂)) = fderiv ℝ (fun w => Φ_u (p, w, v₂)) v₁ :=
          (h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)).fderiv.symm
        rw [h1, show (fun w => Φ_u (p, w, v₂)) = fun _ => 0 from funext fun w => by simp [Φ_u, hβpu_0 p hp],
          fderiv_const_apply]
      have hl : partialLast (fderiv ℝ Φ_u (p, v₁, v₂)) = 0 := by
        have hΦu_d : HasFDerivAt Φ_u (fderiv ℝ Φ_u (p, v₁, v₂)) (p, v₁, v₂) :=
          (hΦu_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (p, v₁, v₂)).hasFDerivAt
        have hpath : HasFDerivAt (fun w : W => (p, (v₁, w)))
            ((0 : W →L[ℝ] P_u).prod ((0 : W →L[ℝ] W).prod (ContinuousLinearMap.id ℝ W))) v₂ :=
          (hasFDerivAt_const p v₂).prodMk ((hasFDerivAt_const v₁ v₂).prodMk (hasFDerivAt_id v₂))
        have h := hΦu_d.comp v₂ hpath
        have h1 : partialLast (fderiv ℝ Φ_u (p, v₁, v₂)) = fderiv ℝ (fun w => Φ_u (p, v₁, w)) v₂ :=
          (h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)).fderiv.symm
        rw [h1, show (fun w => Φ_u (p, v₁, w)) = fun _ => 0 from funext fun w => by simp [Φ_u, hβpu_0 p hp],
          fderiv_const_apply]
      simp [hm, hl, hκ_pos.le]
    · push Not at hp
      have hp21_b : ‖p.2.1‖ ≤ M_p * δ := ((norm_fst_le p.2).trans ((norm_snd_le p).trans hp.le)).trans
        (by nlinarith [hCpu_le, hδ_pos])
      have hp221_b : ‖p.2.2.1‖ ≤ M_p * δ :=
        ((norm_fst_le p.2.2).trans ((norm_snd_le p.2).trans ((norm_snd_le p).trans hp.le))).trans
          (by nlinarith [hCpu_le, hδ_pos])
      have hp222_b : ‖p.2.2.2‖ ≤ M_p * δ :=
        ((norm_snd_le p.2.2).trans ((norm_snd_le p.2).trans ((norm_snd_le p).trans hp.le))).trans
          (by nlinarith [hCpu_le, hδ_pos])
      have hBu_norm : ‖B_u (p, v₁, v₂)‖ ≤ μ_c' := by
        have hbc := hBu_close (p, v₁, v₂)
        have h1 : ‖B_u (p, v₁, v₂)‖ ≤ μ_c + η / μ_c := by
          have := norm_sub_le (B_u (p, v₁, v₂) - C.toContinuousLinearMap) (-C.toContinuousLinearMap)
          simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
          linarith
        have h2 : μ_c + η / μ_c ≤ μ_c' := by
          dsimp [μ_c']; rw [le_div_iff₀ h1η_pos]
          have : η / μ_c * (1 - η) ≤ η * μ_c := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hμ_pos]
            have h1 : 1 - η ≤ μ_c ^ 2 := by nlinarith [hμ, hη_pos]
            have := mul_le_mul_of_nonneg_left h1 hη_pos.le
            linarith
          linarith [mul_comm μ_c η]
        linarith
      -- Joint derivative bound on `w : W × W ↦ Φ_u (p, w)` gives both `partialMid` and `partialLast`!
      let w0 : W × W := (v₁, v₂)
      have hβ_fd := (hβWW_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) w0).hasFDerivAt
      have hβ_d_b : ‖fderiv ℝ β_WW w0‖ ≤ η := hβWW_d w0
      have hβ_vd_b : ‖fderiv ℝ β_WW w0‖ * ‖w0‖ ≤ η := hβWW_vd w0
      have hβ_zero_of : ¬ ‖w0‖ ≤ R_WW → fderiv ℝ β_WW w0 = 0 := fun h => by
        have hev : β_WW =ᶠ[𝓝 w0] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp h)] with w hw
          exact hβWW_0 w hw.le
        rw [hev.fderiv_eq, fderiv_const_apply]
      let p21_d : W →L[ℝ] (E_c →L[ℝ] E_c) :=
        (ContinuousLinearMap.compL ℝ E_c (E_s × E_u) E_c p.2.1).comp toCLM
      let p222_d : W →L[ℝ] (E_c →L[ℝ] E_u) :=
        (ContinuousLinearMap.compL ℝ E_c (E_s × E_u) E_u p.2.2.2).comp toCLM
      have hfd_Bu : HasFDerivAt (fun w : W × W => B_u (p, w))
          ((β_pu p) • (p21_d.comp ((β_WW w0) • ContinuousLinearMap.fst ℝ W W +
            (fderiv ℝ β_WW w0).smulRight w0.1))) w0 := by
        have hsm := hβ_fd.smul (ContinuousLinearMap.fst ℝ W W).hasFDerivAt
        exact ((p21_d.hasFDerivAt.comp w0 hsm).const_add p.1 |>.const_smul (β_pu p)).const_add
          C.toContinuousLinearMap
      have hfd_v2 : HasFDerivAt (fun w : W × W => β_WW w • w.2.2)
          ((β_WW w0) • ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ W W)) +
            (fderiv ℝ β_WW w0).smulRight w0.2.2) w0 :=
        (hβ_fd.smul ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ W W)).hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun _ => rfl)
      have hfd_err : HasFDerivAt (fun w : W × W => β_WW w • (p.2.2.1 + p222_d w.1))
          ((β_WW w0) • (p222_d.comp (ContinuousLinearMap.fst ℝ W W)) +
            (fderiv ℝ β_WW w0).smulRight (p.2.2.1 + p222_d w0.1)) w0 :=
        (hβ_fd.smul ((p222_d.hasFDerivAt.comp w0 (ContinuousLinearMap.fst ℝ W W).hasFDerivAt).const_add p.2.2.1)).congr_fderiv
          (ContinuousLinearMap.ext fun _ => rfl)
      have hfd_comp : HasFDerivAt (fun w : W × W => (β_WW w • w.2.2).comp (B_u (p, w)))
          (((ContinuousLinearMap.compL ℝ E_c E_c E_u).flip (B_u (p, w0))).comp
            ((β_WW w0) • ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ W W)) +
              (fderiv ℝ β_WW w0).smulRight w0.2.2) +
            (ContinuousLinearMap.compL ℝ E_c E_c E_u (β_WW w0 • w0.2.2)).comp
              ((β_pu p) • (p21_d.comp ((β_WW w0) • ContinuousLinearMap.fst ℝ W W +
                (fderiv ℝ β_WW w0).smulRight w0.1)))) w0 := by
        have hclm := (ContinuousLinearMap.compL ℝ E_c E_c E_u).hasFDerivAt_of_bilinear hfd_v2 hfd_Bu
        refine hclm.congr_fderiv (ContinuousLinearMap.ext fun dw => ContinuousLinearMap.ext fun y => ?_)
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR_apply,
          smul_apply, smul_add, map_add, map_smul]
        abel_nf
      have hfd_Φu_w : HasFDerivAt (fun w : W × W => Φ_u (p, w))
          ((β_pu p) • ((ContinuousLinearMap.compL ℝ E_c E_u E_u D_u.symm.toContinuousLinearMap).comp
            ((((ContinuousLinearMap.compL ℝ E_c E_c E_u).flip (B_u (p, w0))).comp
              ((β_WW w0) • ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ W W)) +
                (fderiv ℝ β_WW w0).smulRight w0.2.2) +
              (ContinuousLinearMap.compL ℝ E_c E_c E_u (β_WW w0 • w0.2.2)).comp
                ((β_pu p) • (p21_d.comp ((β_WW w0) • ContinuousLinearMap.fst ℝ W W +
                  (fderiv ℝ β_WW w0).smulRight w0.1)))) -
              ((β_WW w0) • (p222_d.comp (ContinuousLinearMap.fst ℝ W W)) +
                (fderiv ℝ β_WW w0).smulRight (p.2.2.1 + p222_d w0.1))))) w0 := by
        exact ((ContinuousLinearMap.compL ℝ E_c E_u E_u D_u.symm.toContinuousLinearMap).hasFDerivAt.comp w0
          (hfd_comp.sub hfd_err)).const_smul (β_pu p)
      have hnorm_Bu_d : ∀ dw : W × W,
          ‖(β_pu p) • p21_d ((β_WW w0) • dw.1 + (fderiv ℝ β_WW w0 dw) • w0.1)‖ ≤
            M_p * δ * (1 + η) * ‖dw‖ := fun dw => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβpu_Icc p).1]
        have harg : ‖(β_WW w0) • dw.1 + (fderiv ℝ β_WW w0 dw) • w0.1‖ ≤ (1 + η) * ‖dw‖ := by
          calc ‖(β_WW w0) • dw.1 + (fderiv ℝ β_WW w0 dw) • w0.1‖
              ≤ β_WW w0 * ‖dw.1‖ + |fderiv ℝ β_WW w0 dw| * ‖w0.1‖ := by
                refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβWW_Icc w0).1]
                · rw [norm_smul, Real.norm_eq_abs]
            _ ≤ 1 * ‖dw‖ + (‖fderiv ℝ β_WW w0‖ * ‖dw‖) * ‖w0‖ :=
                add_le_add (mul_le_mul (hβWW_Icc w0).2 (norm_fst_le dw) (norm_nonneg _) zero_le_one)
                  (mul_le_mul (by simpa [Real.norm_eq_abs] using (fderiv ℝ β_WW w0).le_opNorm dw)
                    (norm_fst_le w0) (norm_nonneg _) (by positivity))
            _ = (1 + ‖fderiv ℝ β_WW w0‖ * ‖w0‖) * ‖dw‖ := by ring
            _ ≤ (1 + η) * ‖dw‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg dw)
        calc β_pu p * ‖p.2.1.comp (toCLM ((β_WW w0) • dw.1 + (fderiv ℝ β_WW w0 dw) • w0.1))‖
            ≤ 1 * (M_p * δ * (1 * ((1 + η) * ‖dw‖))) := mul_le_mul (hβpu_Icc p).2
              ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul hp21_b ((toCLM.le_opNorm _).trans
                  (mul_le_mul hto_norm harg (norm_nonneg _) zero_le_one))
                  (norm_nonneg _) (by positivity))) (norm_nonneg _) zero_le_one
          _ = M_p * δ * (1 + η) * ‖dw‖ := by ring
      have hmid_eq : ∀ dw₁ : W, partialMid (fderiv ℝ Φ_u (p, v₁, v₂)) dw₁ =
          fderiv ℝ (fun w : W × W => Φ_u (p, w)) w0 (dw₁, 0) := fun dw₁ => by
        have h1 := ((hΦu_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (p, w0)).hasFDerivAt.comp w0
          ((hasFDerivAt_const p w0).prodMk (hasFDerivAt_id w0))).fderiv
        exact (congrArg (fun L : W × W →L[ℝ] (E_c →L[ℝ] E_u) => L (dw₁, 0)) h1).symm
      have hlast_eq : ∀ dw₂ : W, partialLast (fderiv ℝ Φ_u (p, v₁, v₂)) dw₂ =
          fderiv ℝ (fun w : W × W => Φ_u (p, w)) w0 (0, dw₂) := fun dw₂ => by
        have h1 := ((hΦu_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (p, w0)).hasFDerivAt.comp w0
          ((hasFDerivAt_const p w0).prodMk (hasFDerivAt_id w0))).fderiv
        exact (congrArg (fun L : W × W →L[ℝ] (E_c →L[ℝ] E_u) => L (0, dw₂)) h1).symm
      have h_est_mid : ‖partialMid (fderiv ℝ Φ_u (p, v₁, v₂))‖ ≤
          lam * (η * μ_c' + R_max * (M_p * δ * (1 + η)) + (M_p * δ + η * (M_p * δ * (1 + R_max)))) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dw₁ => ?_
        rw [hmid_eq dw₁, hfd_Φu_w.fderiv]
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          add_apply, sub_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.smulRight_apply,
          Prod.snd_zero, smul_zero, zero_add]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβpu_Icc p).1]
        have hdwn : ‖(dw₁, (0 : W))‖ = ‖dw₁‖ := by simp [Prod.norm_def]
        have ht1 : ‖((fderiv ℝ β_WW w0 (dw₁, 0)) • w0.2.2).comp (B_u (p, w0))‖ ≤ η * μ_c' * ‖dw₁‖ := by
          calc ‖((fderiv ℝ β_WW w0 (dw₁, 0)) • w0.2.2).comp (B_u (p, w0))‖
              ≤ (|fderiv ℝ β_WW w0 (dw₁, 0)| * ‖w0.2.2‖) * ‖B_u (p, w0)‖ :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_right (by rw [norm_smul, Real.norm_eq_abs]) (norm_nonneg _))
            _ ≤ ((‖fderiv ℝ β_WW w0‖ * ‖dw₁‖) * ‖w0‖) * μ_c' :=
                mul_le_mul (mul_le_mul
                  (by simpa [hdwn, Real.norm_eq_abs] using (fderiv ℝ β_WW w0).le_opNorm (dw₁, (0 : W)))
                  ((norm_snd_le w0.2).trans (norm_snd_le w0)) (norm_nonneg _) (by positivity))
                  hBu_norm (norm_nonneg _) (by positivity)
            _ = (‖fderiv ℝ β_WW w0‖ * ‖w0‖) * μ_c' * ‖dw₁‖ := by ring
            _ ≤ η * μ_c' * ‖dw₁‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ_vd_b (by positivity)) (norm_nonneg dw₁)
        have ht2 : ‖(β_WW w0 • w0.2.2).comp
            (β_pu p • p21_d (β_WW w0 • dw₁ + (fderiv ℝ β_WW w0 (dw₁, 0)) • w0.1))‖ ≤
            R_max * (M_p * δ * (1 + η)) * ‖dw₁‖ := by
          have hv2 : ‖β_WW w0 • w0.2.2‖ ≤ R_max := by
            by_cases hw : ‖w0‖ ≤ R_WW
            · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβWW_Icc w0).1]
              exact (mul_le_mul (hβWW_Icc w0).2 ((norm_snd_le w0.2).trans ((norm_snd_le w0).trans hw))
                (norm_nonneg _) zero_le_one).trans (by linarith [hRWW_le])
            · rw [hβWW_0 w0 (not_le.mp hw).le, zero_smul, norm_zero]; linarith
          calc _ ≤ R_max * (M_p * δ * (1 + η) * ‖(dw₁, (0 : W))‖) :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul hv2 (hnorm_Bu_d (dw₁, 0)) (norm_nonneg _) (by positivity))
            _ = R_max * (M_p * δ * (1 + η)) * ‖dw₁‖ := by rw [hdwn]; ring
        have ht3 : ‖β_WW w0 • p222_d dw₁ + (fderiv ℝ β_WW w0 (dw₁, 0)) • (p.2.2.1 + p222_d w0.1)‖ ≤
            (M_p * δ + η * (M_p * δ * (1 + R_max))) * ‖dw₁‖ := by
          have ha : ‖β_WW w0 • p222_d dw₁‖ ≤ M_p * δ * ‖dw₁‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβWW_Icc w0).1]
            calc β_WW w0 * ‖p.2.2.2.comp (toCLM dw₁)‖
                ≤ 1 * (M_p * δ * (1 * ‖dw₁‖)) := mul_le_mul (hβWW_Icc w0).2
                  ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                    (mul_le_mul hp222_b ((toCLM.le_opNorm dw₁).trans
                      (mul_le_mul_of_nonneg_right hto_norm (norm_nonneg dw₁))) (norm_nonneg _) (by positivity)))
                  (norm_nonneg _) zero_le_one
              _ = M_p * δ * ‖dw₁‖ := by ring
          have hb : ‖(fderiv ℝ β_WW w0 (dw₁, 0)) • (p.2.2.1 + p222_d w0.1)‖ ≤
              η * (M_p * δ * (1 + R_max)) * ‖dw₁‖ := by
            by_cases hw : ‖w0‖ ≤ R_WW
            · rw [norm_smul, Real.norm_eq_abs]
              have h1_op : |fderiv ℝ β_WW w0 (dw₁, 0)| ≤ ‖fderiv ℝ β_WW w0‖ * ‖dw₁‖ := by
                simpa [hdwn, Real.norm_eq_abs] using (fderiv ℝ β_WW w0).le_opNorm (dw₁, (0 : W))
              have h1 : |fderiv ℝ β_WW w0 (dw₁, 0)| ≤ η * ‖dw₁‖ :=
                h1_op.trans (mul_le_mul_of_nonneg_right hβ_d_b (norm_nonneg dw₁))
              have h2 : ‖p.2.2.1 + p222_d w0.1‖ ≤ M_p * δ * (1 + R_max) := by
                calc ‖p.2.2.1 + p222_d w0.1‖
                    ≤ ‖p.2.2.1‖ + ‖p.2.2.2‖ * ‖toCLM w0.1‖ :=
                      (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))
                  _ ≤ M_p * δ + M_p * δ * R_max := add_le_add hp221_b (mul_le_mul hp222_b
                      (((toCLM.le_opNorm w0.1).trans (mul_le_mul hto_norm ((norm_fst_le w0).trans hw)
                        (norm_nonneg _) zero_le_one)).trans (by linarith [hRWW_le]))
                      (norm_nonneg _) (by positivity))
                  _ = M_p * δ * (1 + R_max) := by ring
              calc |fderiv ℝ β_WW w0 (dw₁, 0)| * ‖p.2.2.1 + p222_d w0.1‖
                  ≤ (η * ‖dw₁‖) * (M_p * δ * (1 + R_max)) :=
                    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                _ = η * (M_p * δ * (1 + R_max)) * ‖dw₁‖ := by ring
            · simp [hβ_zero_of hw]; positivity
          exact (norm_add_le _ _).trans (by linarith)
        have htot : ‖D_u.symm.toContinuousLinearMap.comp
            ((((fderiv ℝ β_WW w0 (dw₁, 0)) • w0.2.2).comp (B_u (p, w0)) +
              (β_WW w0 • w0.2.2).comp (β_pu p • p21_d (β_WW w0 • dw₁ + (fderiv ℝ β_WW w0 (dw₁, 0)) • w0.1))) -
              (β_WW w0 • p222_d dw₁ + (fderiv ℝ β_WW w0 (dw₁, 0)) • (p.2.2.1 + p222_d w0.1)))‖ ≤
            lam * (η * μ_c' + R_max * (M_p * δ * (1 + η)) + (M_p * δ + η * (M_p * δ * (1 + R_max)))) * ‖dw₁‖ := by
          have harg_b : ‖(((fderiv ℝ β_WW w0 (dw₁, 0)) • w0.2.2).comp (B_u (p, w0)) +
              (β_WW w0 • w0.2.2).comp (β_pu p • p21_d (β_WW w0 • dw₁ + (fderiv ℝ β_WW w0 (dw₁, 0)) • w0.1))) -
              (β_WW w0 • p222_d dw₁ + (fderiv ℝ β_WW w0 (dw₁, 0)) • (p.2.2.1 + p222_d w0.1))‖ ≤
              (η * μ_c' + R_max * (M_p * δ * (1 + η)) + (M_p * δ + η * (M_p * δ * (1 + R_max)))) * ‖dw₁‖ := by
            have hsub := norm_sub_le
              (((fderiv ℝ β_WW w0 (dw₁, 0)) • w0.2.2).comp (B_u (p, w0)) +
                (β_WW w0 • w0.2.2).comp (β_pu p • p21_d (β_WW w0 • dw₁ + (fderiv ℝ β_WW w0 (dw₁, 0)) • w0.1)))
              (β_WW w0 • p222_d dw₁ + (fderiv ℝ β_WW w0 (dw₁, 0)) • (p.2.2.1 + p222_d w0.1))
            have hadd := norm_add_le
              (((fderiv ℝ β_WW w0 (dw₁, 0)) • w0.2.2).comp (B_u (p, w0)))
              ((β_WW w0 • w0.2.2).comp (β_pu p • p21_d (β_WW w0 • dw₁ + (fderiv ℝ β_WW w0 (dw₁, 0)) • w0.1)))
            linarith
          have hmul := mul_le_mul hDu_inv harg_b (norm_nonneg _) hlam0
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by linarith)
        have hres := mul_le_mul (hβpu_Icc p).2 htot (norm_nonneg _) zero_le_one
        rw [one_mul] at hres
        exact hres
      have h_est_last : ‖partialLast (fderiv ℝ Φ_u (p, v₁, v₂))‖ ≤
          lam * ((1 + η) * μ_c' + R_max * (M_p * δ * (1 + η)) + η * (M_p * δ * (1 + R_max))) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dw₂ => ?_
        rw [hlast_eq dw₂, hfd_Φu_w.fderiv]
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          add_apply, sub_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.smulRight_apply,
          map_zero, smul_zero, zero_add]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβpu_Icc p).1]
        have hdwn : ‖((0 : W), dw₂)‖ = ‖dw₂‖ := by simp [Prod.norm_def]
        have ht1 : ‖(β_WW w0 • dw₂.2 + (fderiv ℝ β_WW w0 (0, dw₂)) • w0.2.2).comp (B_u (p, w0))‖ ≤
            (1 + η) * μ_c' * ‖dw₂‖ := by
          have ha : ‖β_WW w0 • dw₂.2‖ ≤ ‖dw₂‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβWW_Icc w0).1]
            exact (mul_le_mul (hβWW_Icc w0).2 (norm_snd_le dw₂) (norm_nonneg _) zero_le_one).trans (by linarith)
          have hb : ‖(fderiv ℝ β_WW w0 (0, dw₂)) • w0.2.2‖ ≤ η * ‖dw₂‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            calc |fderiv ℝ β_WW w0 (0, dw₂)| * ‖w0.2.2‖
                ≤ (‖fderiv ℝ β_WW w0‖ * ‖dw₂‖) * ‖w0‖ := mul_le_mul
                  (by simpa [hdwn, Real.norm_eq_abs] using (fderiv ℝ β_WW w0).le_opNorm ((0 : W), dw₂))
                  ((norm_snd_le w0.2).trans (norm_snd_le w0)) (norm_nonneg _) (by positivity)
              _ = (‖fderiv ℝ β_WW w0‖ * ‖w0‖) * ‖dw₂‖ := by ring
              _ ≤ η * ‖dw₂‖ := mul_le_mul_of_nonneg_right hβ_vd_b (norm_nonneg dw₂)
          calc _ ≤ ((1 + η) * ‖dw₂‖) * μ_c' := (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul ((norm_add_le _ _).trans (by linarith)) hBu_norm (norm_nonneg _) (by positivity))
            _ = (1 + η) * μ_c' * ‖dw₂‖ := by ring
        have ht2 : ‖(β_WW w0 • w0.2.2).comp (β_pu p • p21_d ((fderiv ℝ β_WW w0 (0, dw₂)) • w0.1))‖ ≤
            R_max * (M_p * δ * (1 + η)) * ‖dw₂‖ := by
          have hv2 : ‖β_WW w0 • w0.2.2‖ ≤ R_max := by
            by_cases hw : ‖w0‖ ≤ R_WW
            · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβWW_Icc w0).1]
              exact (mul_le_mul (hβWW_Icc w0).2 ((norm_snd_le w0.2).trans ((norm_snd_le w0).trans hw))
                (norm_nonneg _) zero_le_one).trans (by linarith [hRWW_le])
            · rw [hβWW_0 w0 (not_le.mp hw).le, zero_smul, norm_zero]; linarith
          have harg := hnorm_Bu_d (0, dw₂)
          simp only [smul_zero, zero_add] at harg
          calc _ ≤ R_max * (M_p * δ * (1 + η) * ‖((0 : W), dw₂)‖) :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul hv2 harg (norm_nonneg _) (by positivity))
            _ = R_max * (M_p * δ * (1 + η)) * ‖dw₂‖ := by rw [hdwn]; ring
        have ht3 : ‖(fderiv ℝ β_WW w0 (0, dw₂)) • (p.2.2.1 + p222_d w0.1)‖ ≤
            η * (M_p * δ * (1 + R_max)) * ‖dw₂‖ := by
          by_cases hw : ‖w0‖ ≤ R_WW
          · rw [norm_smul, Real.norm_eq_abs]
            have h1_op : |fderiv ℝ β_WW w0 (0, dw₂)| ≤ ‖fderiv ℝ β_WW w0‖ * ‖dw₂‖ := by
              simpa [hdwn, Real.norm_eq_abs] using (fderiv ℝ β_WW w0).le_opNorm ((0 : W), dw₂)
            have h1 : |fderiv ℝ β_WW w0 (0, dw₂)| ≤ η * ‖dw₂‖ :=
              h1_op.trans (mul_le_mul_of_nonneg_right hβ_d_b (norm_nonneg dw₂))
            have h2 : ‖p.2.2.1 + p222_d w0.1‖ ≤ M_p * δ * (1 + R_max) := by
              calc ‖p.2.2.1 + p222_d w0.1‖
                  ≤ ‖p.2.2.1‖ + ‖p.2.2.2‖ * ‖toCLM w0.1‖ :=
                    (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))
                _ ≤ M_p * δ + M_p * δ * R_max := add_le_add hp221_b (mul_le_mul hp222_b
                    (((toCLM.le_opNorm w0.1).trans (mul_le_mul hto_norm ((norm_fst_le w0).trans hw)
                      (norm_nonneg _) zero_le_one)).trans (by linarith [hRWW_le]))
                    (norm_nonneg _) (by positivity))
                _ = M_p * δ * (1 + R_max) := by ring
            calc |fderiv ℝ β_WW w0 (0, dw₂)| * ‖p.2.2.1 + p222_d w0.1‖
                ≤ (η * ‖dw₂‖) * (M_p * δ * (1 + R_max)) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ = η * (M_p * δ * (1 + R_max)) * ‖dw₂‖ := by ring
          · simp [hβ_zero_of hw]; positivity
        have htot : ‖D_u.symm.toContinuousLinearMap.comp
            (((β_WW w0 • dw₂.2 + (fderiv ℝ β_WW w0 (0, dw₂)) • w0.2.2).comp (B_u (p, w0)) +
              (β_WW w0 • w0.2.2).comp (β_pu p • p21_d ((fderiv ℝ β_WW w0 (0, dw₂)) • w0.1))) -
              (fderiv ℝ β_WW w0 (0, dw₂)) • (p.2.2.1 + p222_d w0.1))‖ ≤
            lam * ((1 + η) * μ_c' + R_max * (M_p * δ * (1 + η)) + η * (M_p * δ * (1 + R_max))) * ‖dw₂‖ := by
          have harg_b : ‖((β_WW w0 • dw₂.2 + (fderiv ℝ β_WW w0 (0, dw₂)) • w0.2.2).comp (B_u (p, w0)) +
              (β_WW w0 • w0.2.2).comp (β_pu p • p21_d ((fderiv ℝ β_WW w0 (0, dw₂)) • w0.1))) -
              (fderiv ℝ β_WW w0 (0, dw₂)) • (p.2.2.1 + p222_d w0.1)‖ ≤
              ((1 + η) * μ_c' + R_max * (M_p * δ * (1 + η)) + η * (M_p * δ * (1 + R_max))) * ‖dw₂‖ := by
            have hsub := norm_sub_le
              ((β_WW w0 • dw₂.2 + (fderiv ℝ β_WW w0 (0, dw₂)) • w0.2.2).comp (B_u (p, w0)) +
                (β_WW w0 • w0.2.2).comp (β_pu p • p21_d ((fderiv ℝ β_WW w0 (0, dw₂)) • w0.1)))
              ((fderiv ℝ β_WW w0 (0, dw₂)) • (p.2.2.1 + p222_d w0.1))
            have hadd := norm_add_le
              ((β_WW w0 • dw₂.2 + (fderiv ℝ β_WW w0 (0, dw₂)) • w0.2.2).comp (B_u (p, w0)))
              ((β_WW w0 • w0.2.2).comp (β_pu p • p21_d ((fderiv ℝ β_WW w0 (0, dw₂)) • w0.1)))
            linarith
          have hmul := mul_le_mul hDu_inv harg_b (norm_nonneg _) hlam0
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by linarith)
        have hres := mul_le_mul (hβpu_Icc p).2 htot (norm_nonneg _) zero_le_one
        rw [one_mul] at hres
        exact hres

      dsimp [κ]
      have := deriv_kernels_small_u_bound hμ hlam0 hη_pos hη_lt1 hδ_pos hMp_ge1 hRmax_ge1 hδ_err hκ_lt1
      linarith
  -- On `‖p‖ ≤ δ ∧ ‖v‖ ≤ 1`, `Φ_s` and `Φ_u` equal the EXACT un-truncated formulas!
  have hΦu_exact : ∀ (p : P_u) (v₁ v₂ : W), ‖p‖ ≤ δ → ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 →
      Φ_u (p, v₁, v₂) = D_u.symm.toContinuousLinearMap.comp
        (v₂.2.comp (C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v₁)) -
          p.2.2.1 - p.2.2.2.comp (toCLM v₁)) := by
    intro p v₁ v₂ hp hv₁ hv₂
    have hv12 : ‖(v₁, v₂)‖ ≤ 1 := by rw [Prod.norm_def]; exact max_le hv₁ hv₂
    simp only [Φ_u, B_u, hβpu_1 p hp, hβWW_1 (v₁, v₂) hv12, one_smul, sub_add_eq_sub_sub, add_assoc]
  have hΦu_norm1 : ∀ (p : P_u) (v₁ v₂ : W), ‖p‖ ≤ δ → ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 → ‖Φ_u (p, v₁, v₂)‖ ≤ 1 := by
    intro p v₁ v₂ hp hv₁ hv₂
    rw [hΦu_exact p v₁ v₂ hp hv₁ hv₂]
    have hBu_n : ‖C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v₁)‖ ≤ μ_c' := by
      have hp1 : ‖p.1‖ ≤ δ := (norm_fst_le p).trans hp
      have hto_v1 : ‖toCLM v₁‖ ≤ 1 :=
        (toCLM.le_opNorm v₁).trans ((mul_le_mul hto_norm hv₁ (norm_nonneg v₁) zero_le_one).trans (by norm_num))
      have hp21 : ‖p.2.1.comp (toCLM v₁)‖ ≤ δ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul ((norm_fst_le p.2).trans ((norm_snd_le p).trans hp))
            hto_v1 (norm_nonneg _) hδ_pos.le).trans (by linarith))
      have : ‖C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v₁)‖ ≤ μ_c + 2 * δ := by
        linarith [norm_add_le (C.toContinuousLinearMap + p.1) (p.2.1.comp (toCLM v₁)),
          norm_add_le C.toContinuousLinearMap p.1, hC]
      have : μ_c + 2 * δ ≤ μ_c' := by
        dsimp [μ_c']; rw [le_div_iff₀ h1η_pos]
        have h1 : 2 * δ * (1 - η) ≤ η := by
          have : 2 * δ * (1 - η) ≤ 2 * δ * μ_c :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith [hδ_c0_μ]
        have h2 : μ_c * (1 - η) = μ_c - μ_c * η := by ring
        have h3 : η ≤ μ_c * η := le_mul_of_one_le_left hη_pos.le hμ
        linarith
      linarith
    have hnum : ‖v₂.2.comp (C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v₁)) -
        p.2.2.1 - p.2.2.2.comp (toCLM v₁)‖ ≤ μ_c' + 2 * δ := by
      have h1 : ‖v₂.2.comp (C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v₁))‖ ≤ μ_c' :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul ((norm_snd_le v₂).trans hv₂) hBu_n (norm_nonneg _) zero_le_one).trans (by linarith))
      have h2 : ‖p.2.2.1‖ ≤ δ := (norm_fst_le p.2.2).trans ((norm_snd_le p.2).trans ((norm_snd_le p).trans hp))
      have hto_v1 : ‖toCLM v₁‖ ≤ 1 :=
        (toCLM.le_opNorm v₁).trans ((mul_le_mul hto_norm hv₁ (norm_nonneg v₁) zero_le_one).trans (by norm_num))
      have h3 : ‖p.2.2.2.comp (toCLM v₁)‖ ≤ δ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul ((norm_snd_le p.2.2).trans ((norm_snd_le p.2).trans ((norm_snd_le p).trans hp)))
            hto_v1 (norm_nonneg _) hδ_pos.le).trans (by linarith))
      linarith [norm_sub_le (v₂.2.comp (C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v₁)) - p.2.2.1)
        (p.2.2.2.comp (toCLM v₁)),
        norm_sub_le (v₂.2.comp (C.toContinuousLinearMap + p.1 + p.2.1.comp (toCLM v₁))) p.2.2.1]
    calc _ ≤ lam * (μ_c' + 2 * δ) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hDu_inv hnum (norm_nonneg _) hlam0)
      _ ≤ κ := by
          have ha : lam * μ_c' ≤ lam * (1 + η) * μ_c' := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 1 + η) hlam0) (by linarith : 0 ≤ μ_c')
            linarith
          have hb : lam * (2 * δ) ≤ 6 * η := by
            have h1 : lam * δ ≤ lam * η := mul_le_mul_of_nonneg_left hδ_le_η hlam0
            have h2 : lam * η ≤ 1 * η := mul_le_mul_of_nonneg_right hlam1.le hη_pos.le
            linarith
          dsimp [κ]; linarith
      _ ≤ 1 := hκ_lt1.le
  have hΦu_diff : Differentiable ℝ Φ_u := hΦu_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0))
  have hΦu_lip_ex : ∃ BΦu : ℝ, 0 ≤ BΦu ∧ ∀ a b, ‖Φ_u a - Φ_u b‖ ≤ BΦu * ‖a - b‖ := by
    set R0 : ℝ := max (C_pu * δ) R_WW + 1
    have hcd_d : ContDiff ℝ 0 (fderiv ℝ Φ_u) := by
      have h1 : ContDiff ℝ 1 Φ_u := hΦu_cd.of_le (by exact_mod_cast hr)
      exact h1.fderiv_right (by norm_cast)
    have hd_zero : ∀ x : P_u × (W × W), R0 ≤ ‖x‖ → fderiv ℝ Φ_u x = 0 := fun x hx => by
      have hev : Φ_u =ᶠ[𝓝 x] fun _ => (0 : E_c →L[ℝ] E_u) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (by dsimp [R0] at *; linarith [not_le.mp (not_le_of_gt (by linarith : max (C_pu * δ) R_WW < ‖x‖))] : max (C_pu * δ) R_WW < ‖x‖)] with y hy
        exact hΦu_zero y hy.le
      rw [hev.fderiv_eq, fderiv_const_apply]
    obtain ⟨B, hB, hBb⟩ := (contDiffBounded_of_vanishes_outside hcd_d (by positivity) hd_zero).bounded
    exact ⟨B, hB, lipschitz_of_fderiv_le hΦu_diff hBb⟩
  exact ⟨Φ_u, hΦu_cdb, hDΦu_b, hΦu_exact, hΦu_norm1, hΦu_diff, hΦu_lip_ex⟩

/-- Orbit uniqueness for the global invariant graph (two-sided bounded orbits, and
backward-time bounded orbits when `Subsingleton E_u`). -/
private lemma global_graph_orbit_uniqueness
    {E_c E_s E_u : Type}
    [NormedAddCommGroup E_c] [NormedSpace ℝ E_c]
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s]
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
    (C : E_c ≃L[ℝ] E_c) (D_s : E_s →L[ℝ] E_s) (D_u : E_u ≃L[ℝ] E_u)
    {lam δ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hδ_pos : 0 < δ)
    (hδ_c0_lam : δ ≤ (1 - lam) / 8)
    (hDs : ‖D_s‖ ≤ lam) (hDu_inv : ‖D_u.symm.toContinuousLinearMap‖ ≤ lam)
    {g_c : E_c × (E_s × E_u) → E_c}
    {g_s : E_c × (E_s × E_u) → E_s}
    {g_u : E_c × (E_s × E_u) → E_u}
    (hg_c_lip : ∀ p q, ‖g_c p - g_c q‖ ≤ δ * ‖p - q‖)
    (hg_s_lip : ∀ p q, ‖g_s p - g_s q‖ ≤ δ * ‖p - q‖)
    (hg_u_lip : ∀ p q, ‖g_u p - g_u q‖ ≤ δ * ‖p - q‖)
    {u : E_c → E_s × E_u} {ψ : E_c ≃ₜ E_c}
    (hψ_eq : ∀ x, ψ x = C x + g_c (x, u x))
    (hu_bd : ∀ x, ‖u x‖ ≤ 1)
    (hu_lip : LipschitzWith 1 u)
    (hu_inv_s : ∀ x, (u (ψ x)).1 = D_s (u x).1 + g_s (x, u x))
    (hu_inv_u : ∀ x, (u (ψ x)).2 = D_u (u x).2 + g_u (x, u x)) :
    (∀ z : ℤ → E_c × (E_s × E_u),
      (∀ n, ‖(z n).2‖ ≤ 1) →
      (∀ n, (z (n + 1)).1 = C (z n).1 + g_c (z n) ∧
            (z (n + 1)).2.1 = D_s (z n).2.1 + g_s (z n) ∧
            (z (n + 1)).2.2 = D_u (z n).2.2 + g_u (z n)) →
      ∀ n, (z n).2 = u (z n).1) ∧
    (Subsingleton E_u →
      ∀ z : ℕ → E_c × (E_s × E_u),
        (∀ n, ‖(z n).2‖ ≤ 1) →
        (∀ n, (z n).1 = C (z (n + 1)).1 + g_c (z (n + 1)) ∧
              (z n).2.1 = D_s (z (n + 1)).2.1 + g_s (z (n + 1)) ∧
              (z n).2.2 = D_u (z (n + 1)).2.2 + g_u (z (n + 1))) →
        (z 0).2 = u (z 0).1) := by
  -- Bounded two-sided orbit uniqueness
  have huniq_two : ∀ z : ℤ → E_c × (E_s × E_u),
      (∀ n, ‖(z n).2‖ ≤ 1) →
      (∀ n, (z (n + 1)).1 = C (z n).1 + g_c (z n) ∧
            (z (n + 1)).2.1 = D_s (z n).2.1 + g_s (z n) ∧
            (z (n + 1)).2.2 = D_u (z n).2.2 + g_u (z n)) →
      ∀ n, (z n).2 = u (z n).1 := by
    intro z hz_bd hz_step
    let e_s : ℤ → ℝ := fun n => ‖(z n).2.1 - (u (z n).1).1‖
    let e_u : ℤ → ℝ := fun n => ‖(z n).2.2 - (u (z n).1).2‖
    have hψ_z : ∀ n, ‖(z (n + 1)).1 - ψ (z n).1‖ ≤ δ * max (e_s n) (e_u n) := fun n => by
      rw [(hz_step n).1, hψ_eq (z n).1]
      have heq : (C (z n).1 + g_c (z n)) - (C (z n).1 + g_c ((z n).1, u (z n).1)) =
          g_c ((z n).1, (z n).2) - g_c ((z n).1, u (z n).1) := by abel
      rw [heq]
      exact (hg_c_lip _ _).trans (mul_le_mul_of_nonneg_left (by simp [Prod.norm_def, e_s, e_u]) hδ_pos.le)
    have hstep_s : ∀ n, e_s (n + 1) ≤ (lam + 2 * δ) * max (e_s n) (e_u n) := fun n => by
      have h1 : ‖(z (n + 1)).2.1 - (u (ψ (z n).1)).1‖ ≤ (lam + δ) * max (e_s n) (e_u n) := by
        rw [(hz_step n).2.1, hu_inv_s (z n).1]
        have heq : (D_s (z n).2.1 + g_s (z n)) - (D_s (u (z n).1).1 + g_s ((z n).1, u (z n).1)) =
            D_s ((z n).2.1 - (u (z n).1).1) + (g_s ((z n).1, (z n).2) - g_s ((z n).1, u (z n).1)) := by
          rw [map_sub]; abel
        rw [heq]
        have ha : ‖D_s ((z n).2.1 - (u (z n).1).1)‖ ≤ lam * max (e_s n) (e_u n) :=
          (D_s.le_opNorm _).trans (mul_le_mul hDs (le_max_left _ _) (norm_nonneg _) hlam0)
        have hb : ‖g_s ((z n).1, (z n).2) - g_s ((z n).1, u (z n).1)‖ ≤ δ * max (e_s n) (e_u n) :=
          (hg_s_lip _ _).trans (mul_le_mul_of_nonneg_left (by simp [Prod.norm_def, e_s, e_u]) hδ_pos.le)
        linarith [norm_add_le (D_s ((z n).2.1 - (u (z n).1).1))
          (g_s ((z n).1, (z n).2) - g_s ((z n).1, u (z n).1))]
      have h2 : ‖(u (ψ (z n).1)).1 - (u (z (n + 1)).1).1‖ ≤ δ * max (e_s n) (e_u n) := by
        have hlip1 : ‖u (ψ (z n).1) - u (z (n + 1)).1‖ ≤ ‖(z (n + 1)).1 - ψ (z n).1‖ := by
          rw [norm_sub_rev (z (n + 1)).1]
          simpa [dist_eq_norm] using hu_lip.dist_le_mul (ψ (z n).1) (z (n + 1)).1
        exact ((norm_fst_le (u (ψ (z n).1) - u (z (n + 1)).1)).trans hlip1).trans (hψ_z n)
      calc e_s (n + 1) ≤ ‖(z (n + 1)).2.1 - (u (ψ (z n).1)).1‖ +
            ‖(u (ψ (z n).1)).1 - (u (z (n + 1)).1).1‖ := by
              simpa [e_s, sub_add_sub_cancel] using
                norm_add_le ((z (n + 1)).2.1 - (u (ψ (z n).1)).1) ((u (ψ (z n).1)).1 - (u (z (n + 1)).1).1)
        _ ≤ (lam + 2 * δ) * max (e_s n) (e_u n) := by linarith
    have hstep_u : ∀ n, e_u n ≤ (lam + 2 * δ) * max (max (e_s n) (e_u n)) (e_u (n + 1)) := fun n => by
      have h1 : D_u ((z n).2.2 - (u (z n).1).2) =
          ((z (n + 1)).2.2 - (u (ψ (z n).1)).2) - (g_u ((z n).1, (z n).2) - g_u ((z n).1, u (z n).1)) := by
        rw [map_sub, (hz_step n).2.2, hu_inv_u (z n).1]; abel
      have h2 : e_u n ≤ lam * (‖(z (n + 1)).2.2 - (u (ψ (z n).1)).2‖ + δ * max (e_s n) (e_u n)) := by
        have hpr_eq : ‖((z n).1, (z n).2) - ((z n).1, u (z n).1)‖ ≤ max (e_s n) (e_u n) := by
          rw [Prod.norm_def]
          refine max_le ?_ ?_
          · change ‖(z n).1 - (z n).1‖ ≤ _
            rw [sub_self, norm_zero]
            exact (norm_nonneg _).trans (le_max_left _ _)
          · rw [Prod.norm_def]
            exact max_le (le_max_left _ _) (le_max_right _ _)
        have hsym := congrArg D_u.symm h1
        rw [D_u.symm_apply_apply] at hsym
        conv_lhs => dsimp only [e_u]; rw [hsym]
        have hgu_b : ‖g_u ((z n).1, (z n).2) - g_u ((z n).1, u (z n).1)‖ ≤ δ * max (e_s n) (e_u n) :=
          (hg_u_lip ((z n).1, (z n).2) ((z n).1, u (z n).1)).trans
            (mul_le_mul_of_nonneg_left hpr_eq hδ_pos.le)
        exact (D_u.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul hDu_inv ((norm_sub_le _ _).trans (add_le_add le_rfl hgu_b))
            (norm_nonneg _) hlam0)
      have h3 : ‖(z (n + 1)).2.2 - (u (ψ (z n).1)).2‖ ≤ e_u (n + 1) + δ * max (e_s n) (e_u n) := by
        have hu_d : ‖(u (z (n + 1)).1).2 - (u (ψ (z n).1)).2‖ ≤ δ * max (e_s n) (e_u n) :=
          ((norm_snd_le _).trans (by simpa [dist_eq_norm] using hu_lip.dist_le_mul (z (n + 1)).1 (ψ (z n).1))).trans
            (hψ_z n)
        calc ‖(z (n + 1)).2.2 - (u (ψ (z n).1)).2‖
            ≤ e_u (n + 1) + ‖(u (z (n + 1)).1).2 - (u (ψ (z n).1)).2‖ := by
              simpa [e_u, sub_add_sub_cancel] using
                norm_add_le ((z (n + 1)).2.2 - (u (z (n + 1)).1).2) ((u (z (n + 1)).1).2 - (u (ψ (z n).1)).2)
          _ ≤ e_u (n + 1) + δ * max (e_s n) (e_u n) := by linarith
      calc e_u n ≤ lam * (e_u (n + 1) + 2 * δ * max (e_s n) (e_u n)) := by nlinarith
        _ ≤ lam * (max (max (e_s n) (e_u n)) (e_u (n + 1)) +
              2 * δ * max (max (e_s n) (e_u n)) (e_u (n + 1))) :=
            mul_le_mul_of_nonneg_left (add_le_add (le_max_right _ _)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))) hlam0
        _ ≤ (lam + 2 * δ) * max (max (e_s n) (e_u n)) (e_u (n + 1)) := by
            have h0 : 0 ≤ max (max (e_s n) (e_u n)) (e_u (n + 1)) :=
              le_trans (norm_nonneg _) (le_max_right _ _)
            have hl2δ : lam * (1 + 2 * δ) ≤ lam + 2 * δ := by
              have := mul_le_mul_of_nonneg_right hlam1.le (by positivity : 0 ≤ 2 * δ)
              linarith
            calc lam * (max (max (e_s n) (e_u n)) (e_u (n + 1)) +
                    2 * δ * max (max (e_s n) (e_u n)) (e_u (n + 1)))
                = (lam * (1 + 2 * δ)) * max (max (e_s n) (e_u n)) (e_u (n + 1)) := by ring
              _ ≤ (lam + 2 * δ) * max (max (e_s n) (e_u n)) (e_u (n + 1)) :=
                  mul_le_mul_of_nonneg_right hl2δ h0
    set M : ℝ := ⨆ n : ℤ, max (e_s n) (e_u n)
    have hbdd_M : BddAbove (Set.range fun n : ℤ => max (e_s n) (e_u n)) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨n, rfl⟩
      have h1 : ‖(z n).2 - u (z n).1‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hz_bd n, hu_bd (z n).1])
      exact max_le ((norm_fst_le _).trans h1) ((norm_snd_le _).trans h1)
    have hle_M : ∀ n : ℤ, max (e_s n) (e_u n) ≤ M := fun n => le_ciSup hbdd_M n
    have hM_nonneg : 0 ≤ M := (norm_nonneg ((z 0).2.1 - (u (z 0).1).1)).trans ((le_max_left _ _).trans (hle_M 0))
    have hM_contr : M ≤ (lam + 2 * δ) * M := by
      refine ciSup_le fun n => max_le ?_ ?_
      · have hs := hstep_s (n - 1)
        rw [show (n - 1 : ℤ) + 1 = n by omega] at hs
        exact hs.trans (mul_le_mul_of_nonneg_left (hle_M (n - 1)) (by positivity))
      · exact (hstep_u n).trans (mul_le_mul_of_nonneg_left
          (max_le (hle_M n) ((le_max_right _ _).trans (hle_M (n + 1)))) (by positivity))
    have hM_zero : M = 0 := by
      have : lam + 2 * δ < 1 := by linarith
      nlinarith
    intro n
    have h0 : max (e_s n) (e_u n) = 0 := le_antisymm (by linarith [hle_M n]) (le_trans (norm_nonneg _) (le_max_left _ _))
    have h1 : e_s n = 0 := le_antisymm ((le_max_left _ _).trans h0.le) (norm_nonneg _)
    have h2 : e_u n = 0 := le_antisymm ((le_max_right _ _).trans h0.le) (norm_nonneg _)
    ext
    · exact sub_eq_zero.mp (norm_eq_zero.mp h1)
    · exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  -- Backward-time uniqueness when `Subsingleton E_u`
  have huniq_back : Subsingleton E_u →
      ∀ z : ℕ → E_c × (E_s × E_u),
        (∀ n, ‖(z n).2‖ ≤ 1) →
        (∀ n, (z n).1 = C (z (n + 1)).1 + g_c (z (n + 1)) ∧
              (z n).2.1 = D_s (z (n + 1)).2.1 + g_s (z (n + 1)) ∧
              (z n).2.2 = D_u (z (n + 1)).2.2 + g_u (z (n + 1))) →
        (z 0).2 = u (z 0).1 := by
    intro hsub z hz_bd hz_step
    let e_s : ℕ → ℝ := fun n => ‖(z n).2.1 - (u (z n).1).1‖
    have he_u : ∀ n, (z n).2.2 = (u (z n).1).2 := fun _ => Subsingleton.elim _ _
    have hstep : ∀ n, e_s n ≤ (lam + 2 * δ) * e_s (n + 1) := fun n => by
      have hpr_d : ‖((z (n + 1)).1, (z (n + 1)).2) - ((z (n + 1)).1, u (z (n + 1)).1)‖ = e_s (n + 1) := by
        rw [Prod.norm_def]
        change max ‖(z (n + 1)).1 - (z (n + 1)).1‖ ‖(z (n + 1)).2 - u (z (n + 1)).1‖ = e_s (n + 1)
        rw [sub_self, norm_zero, max_eq_right (norm_nonneg _), Prod.norm_def]
        change max (e_s (n + 1)) ‖(z (n + 1)).2.2 - (u (z (n + 1)).1).2‖ = e_s (n + 1)
        rw [he_u (n + 1), sub_self, norm_zero, max_eq_left (norm_nonneg _)]
      have hψ_d : ‖(z n).1 - ψ (z (n + 1)).1‖ ≤ δ * e_s (n + 1) := by
        rw [(hz_step n).1, hψ_eq (z (n + 1)).1]
        have heq : (C (z (n + 1)).1 + g_c (z (n + 1))) -
            (C (z (n + 1)).1 + g_c ((z (n + 1)).1, u (z (n + 1)).1)) =
            g_c ((z (n + 1)).1, (z (n + 1)).2) - g_c ((z (n + 1)).1, u (z (n + 1)).1) := by abel
        rw [heq]
        exact (hg_c_lip _ _).trans (by rw [hpr_d])
      have h1 : ‖(z n).2.1 - (u (ψ (z (n + 1)).1)).1‖ ≤ (lam + δ) * e_s (n + 1) := by
        rw [(hz_step n).2.1, hu_inv_s (z (n + 1)).1]
        have heq : (D_s (z (n + 1)).2.1 + g_s (z (n + 1))) -
            (D_s (u (z (n + 1)).1).1 + g_s ((z (n + 1)).1, u (z (n + 1)).1)) =
            D_s ((z (n + 1)).2.1 - (u (z (n + 1)).1).1) +
            (g_s ((z (n + 1)).1, (z (n + 1)).2) - g_s ((z (n + 1)).1, u (z (n + 1)).1)) := by
          rw [map_sub]; abel
        rw [heq]
        have ha : ‖D_s ((z (n + 1)).2.1 - (u (z (n + 1)).1).1)‖ ≤ lam * e_s (n + 1) :=
          (D_s.le_opNorm _).trans (mul_le_mul_of_nonneg_right hDs (norm_nonneg _))
        have hb : ‖g_s ((z (n + 1)).1, (z (n + 1)).2) - g_s ((z (n + 1)).1, u (z (n + 1)).1)‖ ≤
            δ * e_s (n + 1) := (hg_s_lip _ _).trans (by rw [hpr_d])
        linarith [norm_add_le (D_s ((z (n + 1)).2.1 - (u (z (n + 1)).1).1))
          (g_s ((z (n + 1)).1, (z (n + 1)).2) - g_s ((z (n + 1)).1, u (z (n + 1)).1))]
      have h2 : ‖(u (ψ (z (n + 1)).1)).1 - (u (z n).1).1‖ ≤ δ * e_s (n + 1) := by
        have hlip1 : ‖u (ψ (z (n + 1)).1) - u (z n).1‖ ≤ ‖(z n).1 - ψ (z (n + 1)).1‖ := by
          rw [norm_sub_rev (z n).1]
          simpa [dist_eq_norm] using hu_lip.dist_le_mul (ψ (z (n + 1)).1) (z n).1
        exact ((norm_fst_le (u (ψ (z (n + 1)).1) - u (z n).1)).trans hlip1).trans hψ_d
      calc e_s n ≤ ‖(z n).2.1 - (u (ψ (z (n + 1)).1)).1‖ + ‖(u (ψ (z (n + 1)).1)).1 - (u (z n).1).1‖ := by
            simpa [e_s, sub_add_sub_cancel] using
              norm_add_le ((z n).2.1 - (u (ψ (z (n + 1)).1)).1) ((u (ψ (z (n + 1)).1)).1 - (u (z n).1).1)
        _ ≤ (lam + 2 * δ) * e_s (n + 1) := by linarith
    have hpow : ∀ n, e_s 0 ≤ (lam + 2 * δ) ^ n * 2 := fun n => by
      have hgen : ∀ k m, e_s m ≤ (lam + 2 * δ) ^ k * e_s (m + k) := fun k => by
        induction k with
        | zero => intro m; simp
        | succ k ih =>
          intro m
          calc e_s m ≤ (lam + 2 * δ) ^ k * e_s (m + k) := ih m
            _ ≤ (lam + 2 * δ) ^ k * ((lam + 2 * δ) * e_s (m + k + 1)) :=
                mul_le_mul_of_nonneg_left (hstep (m + k)) (by positivity)
            _ = (lam + 2 * δ) ^ (k + 1) * e_s (m + (k + 1)) := by rw [← add_assoc]; ring
      have hb : e_s n ≤ 2 := by
        have h1 : ‖(z n).2 - u (z n).1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [hz_bd n, hu_bd (z n).1])
        exact (norm_fst_le ((z n).2 - u (z n).1)).trans h1
      have h0n : e_s 0 ≤ (lam + 2 * δ) ^ n * e_s n := by simpa using hgen n 0
      exact h0n.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    have h0 : e_s 0 = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      have hlim : Filter.Tendsto (fun n : ℕ => (lam + 2 * δ) ^ n * 2) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith : lam + 2 * δ < 1)).mul_const 2
      exact ge_of_tendsto hlim (Filter.Eventually.of_forall hpow)
    ext
    · exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    · exact he_u 0
  exact ⟨huniq_two, huniq_back⟩

set_option maxHeartbeats 600000 in
/-- Higher-order `C^r` bootstrap for the global invariant graph from its `C^1` fixed point. -/
private lemma global_graph_bootstrap_cr
    {E_c E_s E_u : Type}
    [NormedAddCommGroup E_c] [NormedSpace ℝ E_c] [FiniteDimensional ℝ E_c]
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [FiniteDimensional ℝ E_s]
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] [FiniteDimensional ℝ E_u]
    (C : E_c ≃L[ℝ] E_c)
    {μ_c η δ κ : ℝ} (hμ : 1 ≤ μ_c) (hη_pos : 0 < η) (hη_lt1 : η < 1) (hδ_pos : 0 < δ)
    (hκ_pos : 0 < κ) (hδ_c0_μ : 2 * δ * μ_c ≤ η / 2)
    (r : ℕ) (hr : 1 ≤ r)
    (hκ_gap : κ * (μ_c / (1 - η)) ^ (r - 1) < 1)
    (hCinv : ‖C.symm.toContinuousLinearMap‖ ≤ μ_c)
    {g_c : E_c × (E_s × E_u) → E_c}
    {g_s : E_c × (E_s × E_u) → E_s}
    {g_u : E_c × (E_s × E_u) → E_u}
    (hgc : ContDiffBounded (r + 1) g_c)
    (hgs : ContDiffBounded (r + 1) g_s)
    (hgu : ContDiffBounded (r + 1) g_u)
    (hdg_b : ∀ p, ‖fderiv ℝ g_c p‖ ≤ δ ∧ ‖fderiv ℝ g_s p‖ ≤ δ ∧ ‖fderiv ℝ g_u p‖ ≤ δ)
    {u : E_c → E_s × E_u} {ψ : E_c ≃ₜ E_c}
    (hψ_eq : ∀ x, ψ x = C x + g_c (x, u x))
    (hψ_fwd_lip : ∀ x₁ x₂, ‖ψ x₁ - ψ x₂‖ ≤ (μ_c / (1 - η)) * ‖x₁ - x₂‖)
    (hψ_inv_lip : ∀ y₁ y₂, ‖ψ.symm y₁ - ψ.symm y₂‖ ≤ (μ_c / (1 - η)) * ‖y₁ - y₂‖)
    (hu_bd : ∀ x, ‖u x‖ ≤ 1)
    (hdu_bd : ∀ x, ‖fderiv ℝ u x‖ ≤ 1)
    {Φ_s : ((E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_s) × (E_s × E_u →L[ℝ] E_s)) ×
      ((E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)) → (E_c →L[ℝ] E_s)}
    {Φ_u : ((E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_u) × (E_s × E_u →L[ℝ] E_u)) ×
      (((E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)) × ((E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u))) → (E_c →L[ℝ] E_u)}
    (hΦs_cdb : ContDiffBounded r Φ_s) (hΦu_cdb : ContDiffBounded r Φ_u)
    (hDΦs_b : ∀ p v, ‖partialSnd (fderiv ℝ Φ_s (p, v))‖ ≤ κ)
    (hDΦu_b : ∀ p v₁ v₂,
      ‖partialMid (fderiv ℝ Φ_u (p, v₁, v₂))‖ + ‖partialLast (fderiv ℝ Φ_u (p, v₁, v₂))‖ ≤ κ)
    {wstar : E_c → ((E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u))}
    (hwstar_cont : Continuous wstar)
    (hwstar_bd : ∀ x, ‖wstar x‖ ≤ 1)
    (hfd_u : ∀ x, HasFDerivAt u (clmProdTo (wstar x)) x)
    (hwstar_fix_s : ∀ x, (wstar x).1 =
      Φ_s ((partialFst (fderiv ℝ g_c (ψ.symm x, u (ψ.symm x))),
            partialSnd (fderiv ℝ g_c (ψ.symm x, u (ψ.symm x))),
            partialFst (fderiv ℝ g_s (ψ.symm x, u (ψ.symm x))),
            partialSnd (fderiv ℝ g_s (ψ.symm x, u (ψ.symm x)))), wstar (ψ.symm x)))
    (hwstar_fix_u : ∀ x, (wstar x).2 =
      Φ_u ((partialFst (fderiv ℝ g_c (x, u x)),
            partialSnd (fderiv ℝ g_c (x, u x)),
            partialFst (fderiv ℝ g_u (x, u x)),
            partialSnd (fderiv ℝ g_u (x, u x))), wstar x, wstar (ψ x))) :
    ContDiffBounded r u := by
  let μ_c' : ℝ := μ_c / (1 - η)
  have hμ_pos : 0 < μ_c := lt_of_lt_of_le zero_lt_one hμ
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt1
  have hμ'_ge1 : 1 ≤ μ_c' := (one_le_div h1η_pos).mpr (by linarith)
  let W := (E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)
  let toCLM : W →L[ℝ] (E_c →L[ℝ] E_s × E_u) := clmProdTo
  let D₁c := fun q => partialFst (fderiv ℝ g_c q)
  let D₂c := fun q => partialSnd (fderiv ℝ g_c q)
  have hD₁c_b : ∀ q, ‖D₁c q‖ ≤ δ := fun q => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_c q (v, 0)‖ ≤ δ * ‖v‖
    calc ‖fderiv ℝ g_c q (v, 0)‖ ≤ ‖fderiv ℝ g_c q‖ * ‖(v, (0 : E_s × E_u))‖ := (fderiv ℝ g_c q).le_opNorm _
      _ = ‖fderiv ℝ g_c q‖ * ‖v‖ := by simp [Prod.norm_def]
      _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right (hdg_b q).1 (norm_nonneg v)
  have hD₂c_b : ∀ q, ‖D₂c q‖ ≤ δ := fun q => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_c q (0, v)‖ ≤ δ * ‖v‖
    calc ‖fderiv ℝ g_c q (0, v)‖ ≤ ‖fderiv ℝ g_c q‖ * ‖((0 : E_c), v)‖ := (fderiv ℝ g_c q).le_opNorm _
      _ = ‖fderiv ℝ g_c q‖ * ‖v‖ := by simp [Prod.norm_def]
      _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right (hdg_b q).1 (norm_nonneg v)
  let ps_of := fun (x : E_c) =>
    (partialFst (fderiv ℝ g_c (ψ.symm x, u (ψ.symm x))),
     partialSnd (fderiv ℝ g_c (ψ.symm x, u (ψ.symm x))),
     partialFst (fderiv ℝ g_s (ψ.symm x, u (ψ.symm x))),
     partialSnd (fderiv ℝ g_s (ψ.symm x, u (ψ.symm x))))
  let pu_of := fun (x : E_c) =>
    (partialFst (fderiv ℝ g_c (x, u x)),
     partialSnd (fderiv ℝ g_c (x, u x)),
     partialFst (fderiv ℝ g_u (x, u x)),
     partialSnd (fderiv ℝ g_u (x, u x)))
  -- Step C: Bootstrap `∀ j, 1 ≤ j → j ≤ r → ContDiffBounded j u` via `contDiffBounded_of_twoMap_compFixedPoint`!
  have hboot : ∀ j : ℕ, 1 ≤ j → j ≤ r → ContDiffBounded j u := by
    intro j hj; induction j with
    | zero => omega
    | succ k ih =>
      intro hkr
      cases k with
      | zero =>
        exact ContDiffBounded.of_hasFDerivAt ⟨1, zero_le_one, hu_bd⟩ hfd_u
          (ContDiffBounded.clm_comp_left (F := W) (G := E_c →L[ℝ] E_s × E_u) toCLM
            ⟨hwstar_cont, 1, zero_le_one, hwstar_bd⟩)
      | succ k =>
        have hk_ge1 : 1 ≤ k + 1 := Nat.succ_pos k
        have hk_le : k + 1 ≤ r := Nat.le_of_succ_le hkr
        have hu_k : ContDiffBounded (k + 1) u := ih hk_ge1 hk_le
        -- `ψ` and `ψ.symm` are `ContDiffDerivBounded (k + 1)`
        have hψ_cdb : ContDiffDerivBounded (k + 1) ψ := by
          have hgc_u : ContDiffBounded (k + 1) (fun x => g_c (x, u x)) :=
            (hgc.of_le (Nat.le_succ_of_le hk_le)).comp_id_prod hu_k
          have hψ_eq_fn : (ψ : E_c → E_c) = fun x => C x + g_c (x, u x) := funext hψ_eq
          rw [hψ_eq_fn]
          have hC_cdb : ContDiffDerivBounded (k + 1) (fun x => C x) :=
            ⟨C.differentiable, by
              have : fderiv ℝ (fun x => C x) = fun _ => C.toContinuousLinearMap :=
                funext fun _ => C.toContinuousLinearMap.fderiv
              rw [this]; exact ContDiffBounded.const _⟩
          exact hC_cdb.add hgc_u.toDerivBounded
        have hψ_unit : ∀ x, ∃ u_cl : E_c ≃L[ℝ] E_c,
            u_cl.toContinuousLinearMap = fderiv ℝ ψ x ∧ ‖u_cl.symm.toContinuousLinearMap‖ ≤ μ_c' := fun x => by
          have hfd_x : fderiv ℝ ψ x = C.toContinuousLinearMap +
              D₁c (x, u x) + (D₂c (x, u x)).comp (fderiv ℝ u x) := by
            have heq : (ψ : E_c → E_c) = fun z => C z + g_c (z, u z) := funext hψ_eq
            have h1 := ((hgc.of_le (Nat.succ_pos r)).differentiable (x, u x)).hasFDerivAt.comp x
              ((hasFDerivAt_id x).prodMk (hu_k.2.1 x).hasFDerivAt)
            have h2 := C.toContinuousLinearMap.hasFDerivAt.add h1
            have h2' : HasFDerivAt ψ (C.toContinuousLinearMap +
                D₁c (x, u x) + (D₂c (x, u x)).comp (fderiv ℝ u x)) x := by
              rw [heq]
              refine h2.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
              have hsp : (h, fderiv ℝ u x h) = (h, 0) + (0, fderiv ℝ u x h) := by ext <;> simp
              change C h + fderiv ℝ g_c (x, u x) (h, fderiv ℝ u x h) =
                C h + fderiv ℝ g_c (x, u x) (h, 0) + fderiv ℝ g_c (x, u x) (0, fderiv ℝ u x h)
              rw [hsp, map_add, add_assoc]
            exact h2'.fderiv
          have hclose : ‖fderiv ℝ ψ x - C.toContinuousLinearMap‖ ≤ η / μ_c := by
            rw [hfd_x]
            have h1 : ‖D₁c (x, u x) + (D₂c (x, u x)).comp (fderiv ℝ u x)‖ ≤ 2 * δ := by
              calc ‖D₁c (x, u x) + (D₂c (x, u x)).comp (fderiv ℝ u x)‖
                  ≤ δ + δ * 1 := (norm_add_le _ _).trans (add_le_add (hD₁c_b _)
                    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                      (mul_le_mul (hD₂c_b _) (hdu_bd x) (norm_nonneg _) hδ_pos.le)))
                _ = 2 * δ := by ring
            have h2 : 2 * δ ≤ η / μ_c := by rw [le_div_iff₀ hμ_pos]; linarith [hδ_c0_μ]
            calc ‖C.toContinuousLinearMap + D₁c (x, u x) + (D₂c (x, u x)).comp (fderiv ℝ u x) -
                  C.toContinuousLinearMap‖
                = ‖D₁c (x, u x) + (D₂c (x, u x)).comp (fderiv ℝ u x)‖ := by congr 1; abel
              _ ≤ η / μ_c := h1.trans h2
          have hεμ : (η / μ_c) * μ_c = η := div_mul_cancel₀ η hμ_pos.ne'
          obtain ⟨u_cl, hu1, hu2⟩ := isUnit_clm_of_norm_sub_le C hμ_pos.le (div_nonneg hη_pos.le hμ_pos.le) hCinv
            (by rwa [hεμ]) hclose
          exact ⟨u_cl, hu1, by rwa [hεμ] at hu2⟩
        have hψi_cdb : ContDiffDerivBounded (k + 1) ψ.symm :=
          hψ_cdb.homeomorph_symm (by positivity) hψ_unit
        have hDψ : ∀ x, ‖fderiv ℝ ψ x‖ ≤ μ_c' := fun _ =>
          norm_fderiv_le_of_lipschitz ℝ
            (LipschitzWith.of_dist_le_mul (K := ⟨μ_c', by positivity⟩) fun a b => by
              rw [dist_eq_norm, dist_eq_norm]; exact hψ_fwd_lip a b)
        have hDψi : ∀ x, ‖fderiv ℝ ψ.symm x‖ ≤ μ_c' := fun _ =>
          norm_fderiv_le_of_lipschitz ℝ
            (LipschitzWith.of_dist_le_mul (K := ⟨μ_c', by positivity⟩) fun a b => by
              rw [dist_eq_norm, dist_eq_norm]; exact hψ_inv_lip a b)
        -- `ps_of` and `pu_of` are `ContDiffBounded (k + 1)`
        have hdg_c : ContDiffBounded (k + 1) (fun x => fderiv ℝ g_c (x, u x)) :=
          (hgc.2.2.of_le hk_le).comp_id_prod hu_k
        have hdg_s : ContDiffBounded (k + 1) (fun x => fderiv ℝ g_s (x, u x)) :=
          (hgs.2.2.of_le hk_le).comp_id_prod hu_k
        have hdg_u : ContDiffBounded (k + 1) (fun x => fderiv ℝ g_u (x, u x)) :=
          (hgu.2.2.of_le hk_le).comp_id_prod hu_k
        have hpu_cdb : ContDiffBounded (k + 1) (pu_of) :=
          (hdg_c.clm_comp_left partialFst).prodMk
            ((hdg_c.clm_comp_left partialSnd).prodMk
              ((hdg_u.clm_comp_left partialFst).prodMk (hdg_u.clm_comp_left partialSnd)))
        have hps_cdb : ContDiffBounded (k + 1) (ps_of) :=
          ((hdg_c.clm_comp_left partialFst).comp_derivBounded hψi_cdb).prodMk
            (((hdg_c.clm_comp_left partialSnd).comp_derivBounded hψi_cdb).prodMk
              (((hdg_s.clm_comp_left partialFst).comp_derivBounded hψi_cdb).prodMk
                ((hdg_s.clm_comp_left partialSnd).comp_derivBounded hψi_cdb)))
        have hgap_k : κ * μ_c' ^ (k + 1) < 1 := by
          have : k + 1 ≤ r - 1 := by omega
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ'_ge1 this) hκ_pos.le).trans_lt hκ_gap
        have hw_cdb : ContDiffBounded (k + 1) wstar :=
          contDiffBounded_of_twoMap_compFixedPoint hμ'_ge1 hκ_pos.le hgap_k
            hψi_cdb hψ_cdb (fun _ => hDψi) (fun _ => hDψ)
            hps_cdb hpu_cdb
            (hΦs_cdb.of_le (by omega : k + 1 + 1 ≤ r))
            (hΦu_cdb.of_le (by omega : k + 1 + 1 ≤ r))
            hDΦs_b hDΦu_b
            hwstar_cont
            ⟨1, zero_le_one, hwstar_bd⟩
            hwstar_fix_s hwstar_fix_u
        exact ContDiffBounded.of_hasFDerivAt ⟨1, zero_le_one, hu_bd⟩ hfd_u
          (ContDiffBounded.clm_comp_left (F := W) (G := E_c →L[ℝ] E_s × E_u) toCLM hw_cdb)
  exact hboot r hr le_rfl

set_option maxHeartbeats 800000 in
/-- Step B: `C^1` regularity of the global invariant graph via the derivative contraction `T_L`. -/
private lemma global_graph_c1
    {E_c E_s E_u : Type}
    [NormedAddCommGroup E_c] [NormedSpace ℝ E_c] [FiniteDimensional ℝ E_c]
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [FiniteDimensional ℝ E_s]
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] [FiniteDimensional ℝ E_u]
    (C : E_c ≃L[ℝ] E_c) (D_s : E_s →L[ℝ] E_s) (D_u : E_u ≃L[ℝ] E_u)
    {μ_c lam η δ : ℝ} (hμ : 1 ≤ μ_c) (hlam0 : 0 ≤ lam)
    (hη_pos : 0 < η) (hη_lt14 : η ≤ 1 / 4) (hδ_pos : 0 < δ)
    (r : ℕ) (hr : 1 ≤ r)
    (hCinv : ‖C.symm.toContinuousLinearMap‖ ≤ μ_c)
    (hδ_c0_μ : 2 * δ * μ_c ≤ η / 2)
    (hκ_lt1 : lam * (1 + η) * (μ_c / (1 - η)) + 6 * η < 1)
    {g_c : E_c × (E_s × E_u) → E_c}
    {g_s : E_c × (E_s × E_u) → E_s}
    {g_u : E_c × (E_s × E_u) → E_u}
    (hgc : ContDiffBounded (r + 1) g_c)
    (hgs : ContDiffBounded (r + 1) g_s)
    (hgu : ContDiffBounded (r + 1) g_u)
    (hdg_b : ∀ p, ‖fderiv ℝ g_c p‖ ≤ δ ∧ ‖fderiv ℝ g_s p‖ ≤ δ ∧ ‖fderiv ℝ g_u p‖ ≤ δ)
    (hg_c_lip : ∀ p q, ‖g_c p - g_c q‖ ≤ δ * ‖p - q‖)
    {Φ_s : ((E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_s) × (E_s × E_u →L[ℝ] E_s)) ×
      ((E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)) → (E_c →L[ℝ] E_s)}
    {Φ_u : ((E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_u) × (E_s × E_u →L[ℝ] E_u)) ×
      (((E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)) × ((E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u))) → (E_c →L[ℝ] E_u)}
    (hΦs_diff : Differentiable ℝ Φ_s) (hΦu_diff : Differentiable ℝ Φ_u)
    (hΦs_lip_ex : ∃ BΦs : ℝ, 0 ≤ BΦs ∧ ∀ a b, ‖Φ_s a - Φ_s b‖ ≤ BΦs * ‖a - b‖)
    (hΦu_lip_ex : ∃ BΦu : ℝ, 0 ≤ BΦu ∧ ∀ a b, ‖Φ_u a - Φ_u b‖ ≤ BΦu * ‖a - b‖)
    (hDΦs_b : ∀ p v, ‖partialSnd (fderiv ℝ Φ_s (p, v))‖ ≤ lam * (1 + η) * (μ_c / (1 - η)) + 6 * η)
    (hDΦu_b : ∀ p v₁ v₂,
      ‖partialMid (fderiv ℝ Φ_u (p, v₁, v₂))‖ + ‖partialLast (fderiv ℝ Φ_u (p, v₁, v₂))‖ ≤
        lam * (1 + η) * (μ_c / (1 - η)) + 6 * η)
    (hΦs_exact : ∀ (p : (E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_s) × (E_s × E_u →L[ℝ] E_s))
      (v : (E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)), ‖p‖ ≤ δ → ‖v‖ ≤ 1 →
      Φ_s (p, v) = (D_s.comp v.1 + p.2.2.1 + p.2.2.2.comp (clmProdTo v)).comp
        (Ring.inverse (C.toContinuousLinearMap + p.1 + p.2.1.comp (clmProdTo v))))
    (hΦu_exact : ∀ (p : (E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_u) × (E_s × E_u →L[ℝ] E_u))
      (v₁ v₂ : (E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)), ‖p‖ ≤ δ → ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 →
      Φ_u (p, v₁, v₂) = D_u.symm.toContinuousLinearMap.comp
        (v₂.2.comp (C.toContinuousLinearMap + p.1 + p.2.1.comp (clmProdTo v₁)) -
          p.2.2.1 - p.2.2.2.comp (clmProdTo v₁)))
    (hΦs_norm1 : ∀ (p : (E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_s) × (E_s × E_u →L[ℝ] E_s))
      (v : (E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)), ‖p‖ ≤ δ → ‖v‖ ≤ 1 → ‖Φ_s (p, v)‖ ≤ 1)
    (hΦu_norm1 : ∀ (p : (E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_u) × (E_s × E_u →L[ℝ] E_u))
      (v₁ v₂ : (E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)), ‖p‖ ≤ δ → ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 → ‖Φ_u (p, v₁, v₂)‖ ≤ 1)
    (hBs_unit_exact : ∀ (p : (E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_s) × (E_s × E_u →L[ℝ] E_s))
      (v : (E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)), ‖p‖ ≤ δ → ‖v‖ ≤ 1 →
      ∃ u_cl : E_c ≃L[ℝ] E_c,
        u_cl.toContinuousLinearMap = C.toContinuousLinearMap + p.1 + p.2.1.comp (clmProdTo v) ∧
        ‖u_cl.symm.toContinuousLinearMap‖ ≤ μ_c / (1 - η))
    {S : Set (E_c →ᵇ E_s × E_u)}
    (hS_eq : S = {v : E_c →ᵇ E_s × E_u | ‖v‖ ≤ 1 ∧ LipschitzWith 1 (v : E_c → E_s × E_u)})
    (hΓ : S → S) {q₀ : ℝ≥0} (hΓ_contr : ContractingWith q₀ hΓ)
    (uS : S) (hu_fix_pt : hΓ uS = uS)
    (ψOf : ∀ v ∈ S, E_c ≃ₜ E_c)
    (hψOf_eq : ∀ v (hv : v ∈ S) x, ψOf v hv x = C x + g_c (x, v x))
    (hψOf_fwd_lip : ∀ v (hv : v ∈ S) x₁ x₂, ‖ψOf v hv x₁ - ψOf v hv x₂‖ ≤ (μ_c / (1 - η)) * ‖x₁ - x₂‖)
    (hψOf_lip : ∀ v (hv : v ∈ S) y₁ y₂, ‖(ψOf v hv).symm y₁ - (ψOf v hv).symm y₂‖ ≤ (μ_c / (1 - η)) * ‖y₁ - y₂‖)
    (hΓ_fst : ∀ v (hv : v ∈ S) x,
      ((hΓ ⟨v, hv⟩).1 x).1 = D_s (v ((ψOf v hv).symm x)).1 + g_s ((ψOf v hv).symm x, v ((ψOf v hv).symm x)))
    (hΓ_snd : ∀ v (hv : v ∈ S) x,
      ((hΓ ⟨v, hv⟩).1 x).2 = D_u.symm ((v (ψOf v hv x)).2 - g_u (x, v x))) :
    let W := (E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)
    let u : E_c → E_s × E_u := uS.1
    let ψ : E_c ≃ₜ E_c := ψOf uS.1 uS.2
    ∃ wstar : E_c → W,
      Continuous wstar ∧
      (∀ x, ‖wstar x‖ ≤ 1) ∧
      (∀ x, HasFDerivAt u (clmProdTo (wstar x)) x) ∧
      (∀ x, ‖fderiv ℝ u x‖ ≤ 1) ∧
      (∀ x, (wstar x).1 =
        Φ_s ((partialFst (fderiv ℝ g_c (ψ.symm x, u (ψ.symm x))),
              partialSnd (fderiv ℝ g_c (ψ.symm x, u (ψ.symm x))),
              partialFst (fderiv ℝ g_s (ψ.symm x, u (ψ.symm x))),
              partialSnd (fderiv ℝ g_s (ψ.symm x, u (ψ.symm x)))), wstar (ψ.symm x))) ∧
      (∀ x, (wstar x).2 =
        Φ_u ((partialFst (fderiv ℝ g_c (x, u x)),
              partialSnd (fderiv ℝ g_c (x, u x)),
              partialFst (fderiv ℝ g_u (x, u x)),
              partialSnd (fderiv ℝ g_u (x, u x))), wstar x, wstar (ψ x))) := by
  intro W u ψ
  let μ_c' : ℝ := μ_c / (1 - η)
  let κ : ℝ := lam * (1 + η) * μ_c' + 6 * η
  let Gspace : Type := E_c →ᵇ E_s × E_u
  let P_s := (E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_s) × (E_s × E_u →L[ℝ] E_s)
  let P_u := (E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) × (E_c →L[ℝ] E_u) × (E_s × E_u →L[ℝ] E_u)
  let toCLM : W →L[ℝ] (E_c →L[ℝ] E_s × E_u) := clmProdTo
  have hto_norm : ‖toCLM‖ ≤ 1 := norm_clmProdTo_le
  have hη_lt1 : η < 1 := by linarith
  have h2δμ_lt : (2 * δ) * μ_c < 1 := by linarith only [hδ_c0_μ, hη_lt14]
  have hμ_pos : 0 < μ_c := lt_of_lt_of_le zero_lt_one hμ
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη_lt1
  have hμ'_ge1 : 1 ≤ μ_c' := (one_le_div h1η_pos).mpr (by linarith)
  have hκ_pos : 0 < κ :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hlam0 (by linarith)) (zero_le_one.trans hμ'_ge1))
      (by linarith)
  have hq0_lt : (q₀ : ℝ) < 1 := hΓ_contr.1
  let u_bcf : Gspace := uS.1
  have hu_S : u_bcf ∈ {v : Gspace | ‖v‖ ≤ 1 ∧ LipschitzWith 1 (v : E_c → E_s × E_u)} := by
    rw [← hS_eq]; exact uS.2
  have hψ_eq : ∀ x, ψ x = C x + g_c (x, u x) := hψOf_eq uS.1 uS.2
  have hlip_zero : LipschitzWith 1 ((0 : Gspace) : E_c → E_s × E_u) :=
    LipschitzWith.of_dist_le_mul fun _ _ => by simp
  have h0_mem : (0 : Gspace) ∈ S := by rw [hS_eq]; exact ⟨by simp [norm_zero], hlip_zero⟩
  let D₁c := fun q => partialFst (fderiv ℝ g_c q)
  let D₂c := fun q => partialSnd (fderiv ℝ g_c q)
  let D₁s := fun q => partialFst (fderiv ℝ g_s q)
  let D₂s := fun q => partialSnd (fderiv ℝ g_s q)
  let D₁u := fun q => partialFst (fderiv ℝ g_u q)
  let D₂u := fun q => partialSnd (fderiv ℝ g_u q)
  have hD₁c_b : ∀ q, ‖D₁c q‖ ≤ δ := fun q => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_c q (v, 0)‖ ≤ δ * ‖v‖
    exact ((fderiv ℝ g_c q).le_opNorm _).trans (by rw [Prod.norm_def]; simp only [norm_zero, max_eq_left (norm_nonneg v)]; exact mul_le_mul_of_nonneg_right (hdg_b q).1 (norm_nonneg v))
  have hD₂c_b : ∀ q, ‖D₂c q‖ ≤ δ := fun q => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_c q (0, v)‖ ≤ δ * ‖v‖
    exact ((fderiv ℝ g_c q).le_opNorm _).trans (by rw [Prod.norm_def]; simp only [norm_zero, max_eq_right (norm_nonneg v)]; exact mul_le_mul_of_nonneg_right (hdg_b q).1 (norm_nonneg v))
  have hD₁s_b : ∀ q, ‖D₁s q‖ ≤ δ := fun q => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_s q (v, 0)‖ ≤ δ * ‖v‖
    exact ((fderiv ℝ g_s q).le_opNorm _).trans (by rw [Prod.norm_def]; simp only [norm_zero, max_eq_left (norm_nonneg v)]; exact mul_le_mul_of_nonneg_right (hdg_b q).2.1 (norm_nonneg v))
  have hD₂s_b : ∀ q, ‖D₂s q‖ ≤ δ := fun q => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_s q (0, v)‖ ≤ δ * ‖v‖
    exact ((fderiv ℝ g_s q).le_opNorm _).trans (by rw [Prod.norm_def]; simp only [norm_zero, max_eq_right (norm_nonneg v)]; exact mul_le_mul_of_nonneg_right (hdg_b q).2.1 (norm_nonneg v))
  have hD₁u_b : ∀ q, ‖D₁u q‖ ≤ δ := fun q => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_u q (v, 0)‖ ≤ δ * ‖v‖
    exact ((fderiv ℝ g_u q).le_opNorm _).trans (by rw [Prod.norm_def]; simp only [norm_zero, max_eq_left (norm_nonneg v)]; exact mul_le_mul_of_nonneg_right (hdg_b q).2.2 (norm_nonneg v))
  have hD₂u_b : ∀ q, ‖D₂u q‖ ≤ δ := fun q => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_u q (0, v)‖ ≤ δ * ‖v‖
    exact ((fderiv ℝ g_u q).le_opNorm _).trans (by rw [Prod.norm_def]; simp only [norm_zero, max_eq_right (norm_nonneg v)]; exact mul_le_mul_of_nonneg_right (hdg_b q).2.2 (norm_nonneg v))
  have h_lip_of_S : ∀ v (hv : v ∈ S), LipschitzWith 1 (v : E_c → E_s × E_u) := fun v hv => by
    have : v ∈ {w : Gspace | ‖w‖ ≤ 1 ∧ LipschitzWith 1 (w : E_c → E_s × E_u)} := by rwa [← hS_eq]
    exact this.2
  -- Step B: `C^1` regularity of `u` via derivative fixed point on `{L : E_c →ᵇ W | ‖L‖ ≤ 1 ∧ UniformContinuous L}`
  let Wspace : Type := E_c →ᵇ W
  let Lset : Set Wspace := {L | ‖L‖ ≤ 1 ∧ UniformContinuous (L : E_c → W)}
  have hL_closed : IsClosed Lset := isClosed_norm_le_and_uc_bcf
  have : Nonempty Lset :=
    ⟨⟨0, ⟨le_of_eq (norm_zero (E := Wspace)) |>.trans zero_le_one, uniformContinuous_const⟩⟩⟩
  have : CompleteSpace Lset := hL_closed.completeSpace_coe
  -- Build parameter maps `p_s_of, p_u_of` for any `v ∈ S`
  let ps_of : (E_c → E_s × E_u) → (E_c → E_c) → E_c → P_s := fun v ψv x =>
    (D₁c (ψv x, v (ψv x)), D₂c (ψv x, v (ψv x)), D₁s (ψv x, v (ψv x)), D₂s (ψv x, v (ψv x)))
  let pu_of : (E_c → E_s × E_u) → E_c → P_u := fun v x =>
    (D₁c (x, v x), D₂c (x, v x), D₁u (x, v x), D₂u (x, v x))
  have hps_le_δ : ∀ v ψv x, ‖ps_of v ψv x‖ ≤ δ := fun v ψv x => by
    simp only [ps_of]
    exact max_le (hD₁c_b _) (max_le (hD₂c_b _) (max_le (hD₁s_b _) (hD₂s_b _)))
  have hpu_le_δ : ∀ v x, ‖pu_of v x‖ ≤ δ := fun v x => by
    simp only [pu_of]
    exact max_le (hD₁c_b _) (max_le (hD₂c_b _) (max_le (hD₁u_b _) (hD₂u_b _)))
  -- Derivative operator `T_L` for any `(v, hv) ∈ S` (pure Metric Lipschitz/UC, zero UniformSpace diamond!)
  obtain ⟨B2c, hB2c, hlc⟩ := (hgc.2.2.of_le hr).lipschitz_one
  obtain ⟨B2s, hB2s, hls⟩ := (hgs.2.2.of_le hr).lipschitz_one
  obtain ⟨B2u, hB2u, hlu⟩ := (hgu.2.2.of_le hr).lipschitz_one
  set B2 : ℝ := max B2c (max B2s B2u)
  have hB2_nn : 0 ≤ B2 := hB2c.trans (le_max_left _ _)
  obtain ⟨BΦs, hBΦs, hΦs_lip⟩ := hΦs_lip_ex
  obtain ⟨BΦu, hBΦu, hΦu_lip⟩ := hΦu_lip_ex
  have hp1_d : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E_c × (E_s × E_u) → F)
      (p q : E_c × (E_s × E_u)) {Bg : ℝ}, 0 ≤ Bg →
      (∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ Bg * ‖a - b‖) →
      ‖partialFst (fderiv ℝ g p) - partialFst (fderiv ℝ g q)‖ ≤ Bg * ‖p - q‖ := fun g p q _ hBg hg =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBg (norm_nonneg _)) fun h => by
      change ‖(fderiv ℝ g p - fderiv ℝ g q) (h, 0)‖ ≤ _
      exact ((fderiv ℝ g p - fderiv ℝ g q).le_opNorm (h, 0)).trans
        (by simpa using mul_le_mul_of_nonneg_right (hg p q) (norm_nonneg (h, (0 : E_s × E_u))))
  have hp2_d : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E_c × (E_s × E_u) → F)
      (p q : E_c × (E_s × E_u)) {Bg : ℝ}, 0 ≤ Bg →
      (∀ a b, ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ Bg * ‖a - b‖) →
      ‖partialSnd (fderiv ℝ g p) - partialSnd (fderiv ℝ g q)‖ ≤ Bg * ‖p - q‖ := fun g p q _ hBg hg =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBg (norm_nonneg _)) fun h => by
      change ‖(fderiv ℝ g p - fderiv ℝ g q) (0, h)‖ ≤ _
      exact ((fderiv ℝ g p - fderiv ℝ g q).le_opNorm (0, h)).trans
        (by simpa using mul_le_mul_of_nonneg_right (hg p q) (norm_nonneg ((0 : E_c), h)))
  have hps_lip : ∀ (v : S) (x y : E_c),
      ‖ps_of v.1 (ψOf v.1 v.2).symm x - ps_of v.1 (ψOf v.1 v.2).symm y‖ ≤ (B2 * μ_c') * ‖x - y‖ := fun v x y => by
    set a := (ψOf v.1 v.2).symm x; set b := (ψOf v.1 v.2).symm y
    have hab : ‖a - b‖ ≤ μ_c' * ‖x - y‖ := hψOf_lip v.1 v.2 x y
    have hvab : ‖v.1 a - v.1 b‖ ≤ ‖a - b‖ := by simpa [dist_eq_norm] using (h_lip_of_S v.1 v.2).dist_le_mul a b
    have harg : ‖((a, v.1 a) : E_c × (E_s × E_u)) - (b, v.1 b)‖ ≤ μ_c' * ‖x - y‖ := by
      rw [Prod.norm_def]
      exact (max_le le_rfl hvab).trans hab
    simp only [ps_of]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · exact (hp1_d g_c _ _ hB2c hlc).trans ((mul_le_mul (le_max_left _ _) harg (norm_nonneg _) hB2_nn).trans_eq (mul_assoc _ _ _).symm)
    · exact (hp2_d g_c _ _ hB2c hlc).trans ((mul_le_mul (le_max_left _ _) harg (norm_nonneg _) hB2_nn).trans_eq (mul_assoc _ _ _).symm)
    · exact (hp1_d g_s _ _ hB2s hls).trans ((mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) harg (norm_nonneg _) hB2_nn).trans_eq (mul_assoc _ _ _).symm)
    · exact (hp2_d g_s _ _ hB2s hls).trans ((mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) harg (norm_nonneg _) hB2_nn).trans_eq (mul_assoc _ _ _).symm)
  have hpu_lip : ∀ (v : S) (x y : E_c),
      ‖pu_of v.1 x - pu_of v.1 y‖ ≤ B2 * ‖x - y‖ := fun v x y => by
    have hvxy : ‖v.1 x - v.1 y‖ ≤ ‖x - y‖ := by simpa [dist_eq_norm] using (h_lip_of_S v.1 v.2).dist_le_mul x y
    have harg : ‖((x, v.1 x) : E_c × (E_s × E_u)) - (y, v.1 y)‖ ≤ ‖x - y‖ := by
      rw [Prod.norm_def]
      exact max_le le_rfl hvxy
    simp only [pu_of]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · exact (hp1_d g_c _ _ hB2c hlc).trans (mul_le_mul (le_max_left _ _) harg (norm_nonneg _) hB2_nn)
    · exact (hp2_d g_c _ _ hB2c hlc).trans (mul_le_mul (le_max_left _ _) harg (norm_nonneg _) hB2_nn)
    · exact (hp1_d g_u _ _ hB2u hlu).trans (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) harg (norm_nonneg _) hB2_nn)
    · exact (hp2_d g_u _ _ hB2u hlu).trans (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) harg (norm_nonneg _) hB2_nn)
  let T_L : S → Lset → Lset := fun v L =>
    let ψv := ψOf v.1 v.2
    let f : E_c → W := fun x =>
      (Φ_s (ps_of v.1 ψv.symm x, L.1 (ψv.symm x)),
       Φ_u (pu_of v.1 x, L.1 x, L.1 (ψv x)))
    have hbd : ∀ x, ‖f x‖ ≤ 1 := fun x => by
      rw [Prod.norm_def]
      exact max_le
        (hΦs_norm1 _ _ (hps_le_δ _ _ _) ((L.1.norm_coe_le_norm _).trans L.2.1))
        (hΦu_norm1 _ _ _ (hpu_le_δ _ _) ((L.1.norm_coe_le_norm _).trans L.2.1)
          ((L.1.norm_coe_le_norm _).trans L.2.1))
    have huc : UniformContinuous f := by
      rw [Metric.uniformContinuous_iff]
      intro ε hε
      set MΦ : ℝ := max 1 (max BΦs BΦu)
      have hMΦ_pos : 0 < MΦ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h2MΦ_pos : 0 < 2 * MΦ := mul_pos zero_lt_two hMΦ_pos
      set ε' : ℝ := ε / (2 * MΦ)
      have hε'_pos : 0 < ε' := div_pos hε h2MΦ_pos
      obtain ⟨ρ_L, hρL_pos, hρL⟩ := Metric.uniformContinuous_iff.mp L.2.2 ε' hε'_pos
      have hB2μ'_nn : 0 ≤ B2 * μ_c' := mul_nonneg hB2_nn (zero_le_one.trans hμ'_ge1)
      have hden1_pos : 0 < B2 * μ_c' + 1 := add_pos_of_nonneg_of_pos hB2μ'_nn zero_lt_one
      have hμ'_pos : 0 < μ_c' := lt_of_lt_of_le zero_lt_one hμ'_ge1
      have hden2_pos : 0 < 2 * μ_c' := mul_pos zero_lt_two hμ'_pos
      set δ_x : ℝ := min (ε' / (B2 * μ_c' + 1)) (ρ_L / (2 * μ_c'))
      have hδx_pos : 0 < δ_x := lt_min (div_pos hε'_pos hden1_pos) (div_pos hρL_pos hden2_pos)
      refine ⟨δ_x, hδx_pos, fun x y hxy => ?_⟩
      rw [dist_eq_norm] at hxy ⊢
      have hxy1 : ‖x - y‖ < ε' / (B2 * μ_c' + 1) := hxy.trans_le (min_le_left _ _)
      have hxy2 : ‖x - y‖ < ρ_L / (2 * μ_c') := hxy.trans_le (min_le_right _ _)
      have hps_le : ‖ps_of v.1 ψv.symm x - ps_of v.1 ψv.symm y‖ ≤ ε' := by
        have h1 : B2 * μ_c' * ‖x - y‖ ≤ (B2 * μ_c' + 1) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (by linarith only []) (norm_nonneg _)
        have h2 : (B2 * μ_c' + 1) * ‖x - y‖ ≤ (B2 * μ_c' + 1) * (ε' / (B2 * μ_c' + 1)) :=
          mul_le_mul_of_nonneg_left hxy1.le hden1_pos.le
        have h3 : (B2 * μ_c' + 1) * (ε' / (B2 * μ_c' + 1)) = ε' := mul_div_cancel₀ ε' hden1_pos.ne'
        exact (hps_lip v x y).trans (h1.trans (h2.trans_eq h3))
      have hpu_le : ‖pu_of v.1 x - pu_of v.1 y‖ ≤ ε' := by
        have h1 : B2 * ‖x - y‖ ≤ (B2 * μ_c' + 1) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (by linarith only [le_mul_of_one_le_right hB2_nn hμ'_ge1]) (norm_nonneg _)
        have h2 : (B2 * μ_c' + 1) * ‖x - y‖ ≤ (B2 * μ_c' + 1) * (ε' / (B2 * μ_c' + 1)) :=
          mul_le_mul_of_nonneg_left hxy1.le hden1_pos.le
        have h3 : (B2 * μ_c' + 1) * (ε' / (B2 * μ_c' + 1)) = ε' := mul_div_cancel₀ ε' hden1_pos.ne'
        exact (hpu_lip v x y).trans (h1.trans (h2.trans_eq h3))
      have hμ'xy_lt : μ_c' * ‖x - y‖ < ρ_L := by
        have h1 : μ_c' * ‖x - y‖ < μ_c' * (ρ_L / (2 * μ_c')) := mul_lt_mul_of_pos_left hxy2 hμ'_pos
        have h2 : μ_c' * (ρ_L / (2 * μ_c')) = ρ_L / 2 := by field_simp
        exact h1.trans (h2.trans_lt (half_lt_self hρL_pos))
      have hL_symm : ‖L.1 (ψv.symm x) - L.1 (ψv.symm y)‖ ≤ ε' := by
        have hd : dist (ψv.symm x) (ψv.symm y) < ρ_L := by
          rw [dist_eq_norm]; exact (hψOf_lip v.1 v.2 x y).trans_lt hμ'xy_lt
        have := hρL hd; rw [dist_eq_norm] at this; exact this.le
      have hL_fwd : ‖L.1 (ψv x) - L.1 (ψv y)‖ ≤ ε' := by
        have hd : dist (ψv x) (ψv y) < ρ_L := by
          rw [dist_eq_norm]; exact (hψOf_fwd_lip v.1 v.2 x y).trans_lt hμ'xy_lt
        have := hρL hd; rw [dist_eq_norm] at this; exact this.le
      have hL_self : ‖L.1 x - L.1 y‖ ≤ ε' := by
        have hd : dist x y < ρ_L := by
          rw [dist_eq_norm]; exact (le_mul_of_one_le_left (norm_nonneg _) hμ'_ge1).trans_lt hμ'xy_lt
        have := hρL hd; rw [dist_eq_norm] at this; exact this.le
      have hM_eq : MΦ * ε' = ε / 2 := by
        dsimp only [ε']
        have hMne : MΦ ≠ 0 := hMΦ_pos.ne'
        field_simp [hMne]
      have hmax_le : ‖f x - f y‖ ≤ ε / 2 := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · have hp : ‖(ps_of v.1 ψv.symm x, L.1 (ψv.symm x)) - (ps_of v.1 ψv.symm y, L.1 (ψv.symm y))‖ ≤ ε' :=
            max_le hps_le hL_symm
          exact ((hΦs_lip _ _).trans (mul_le_mul_of_nonneg_left hp hBΦs)).trans
            ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε'_pos.le).trans_eq hM_eq)
        · have hp : ‖(pu_of v.1 x, L.1 x, L.1 (ψv x)) - (pu_of v.1 y, L.1 y, L.1 (ψv y))‖ ≤ ε' :=
            max_le hpu_le (max_le hL_self hL_fwd)
          exact ((hΦu_lip _ _).trans (mul_le_mul_of_nonneg_left hp hBΦu)).trans
            ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε'_pos.le).trans_eq hM_eq)
      exact hmax_le.trans_lt (half_lt_self hε)
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup f huc.continuous 1 hbd,
     ⟨(BoundedContinuousFunction.norm_le zero_le_one).mpr hbd, huc⟩⟩
  let q_κ : ℝ≥0 := ⟨κ, hκ_pos.le⟩
  have hTL_contr : ∀ v : S, ContractingWith q_κ (T_L v) := fun v =>
    ⟨hκ_lt1, LipschitzWith.of_dist_le_mul fun L₁ L₂ => by
      change dist (T_L v L₁).1 (T_L v L₂).1 ≤ κ * dist L₁.1 L₂.1
      refine bcf_normed_dist_le (mul_nonneg hκ_pos.le dist_nonneg) fun x => ?_
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · exact (mvt_second_arg hΦs_diff hκ_pos.le hDΦs_b _ _ _).trans
          (mul_le_mul_of_nonneg_left (by
            rw [← dist_eq_norm]
            exact BoundedContinuousFunction.dist_coe_le_dist (f := L₁.1) (g := L₂.1) _) hκ_pos.le)
      · exact (mvt_mid_last_arg hΦu_diff hκ_pos.le hDΦu_b _ _ _ _ _).trans
          (mul_le_mul_of_nonneg_left (max_le
            (by rw [← dist_eq_norm]
                exact BoundedContinuousFunction.dist_coe_le_dist (f := L₁.1) (g := L₂.1) x)
            (by rw [← dist_eq_norm]
                exact BoundedContinuousFunction.dist_coe_le_dist (f := L₁.1) (g := L₂.1) _)) hκ_pos.le)⟩
  let wstar_L : Lset := (hTL_contr uS).fixedPoint (T_L uS)
  let wstar : E_c → W := wstar_L.1
  have hwstar_fix_s : ∀ x, (wstar x).1 = Φ_s (ps_of u ψ.symm x, wstar (ψ.symm x)) := fun x =>
    (congrArg (fun p : Lset => (p.1 x).1) (hTL_contr uS).fixedPoint_isFixedPt).symm
  have hwstar_fix_u : ∀ x, (wstar x).2 = Φ_u (pu_of u x, wstar x, wstar (ψ x)) := fun x =>
    (congrArg (fun p : Lset => (p.1 x).2) (hTL_contr uS).fixedPoint_isFixedPt).symm
  -- Iterate `(v_n, L_n)` starting from `(0, 0)` to prove `HasFDerivAt u (toCLM (wstar x)) x`!
  let vseq : ℕ → S := Nat.rec ⟨0, h0_mem⟩ fun _ v => hΓ v
  let Lseq : ℕ → Lset := Nat.rec ⟨0, ⟨le_of_eq (norm_zero (E := Wspace)) |>.trans zero_le_one, uniformContinuous_const⟩⟩ fun n L => T_L (vseq n) L
  -- One-step differentiability of `Γ` (used by induction on `n` below)
  have hstep_deriv : ∀ (vn : S) (Ln : Lset),
      (∀ z, HasFDerivAt vn.1 (toCLM (Ln.1 z)) z) →
      ∀ x, HasFDerivAt (hΓ vn).1 (toCLM ((T_L vn Ln).1 x)) x := by
    intro vn Ln hfd_vn x
    set ψn := ψOf vn.1 vn.2
    have hfd_ψn : ∀ z, HasFDerivAt ψn
        (C.toContinuousLinearMap + D₁c (z, vn.1 z) + (D₂c (z, vn.1 z)).comp (toCLM (Ln.1 z))) z := by
      intro z
      have hgc_d := (hgc.of_le (Nat.succ_pos r)).differentiable (z, vn.1 z) |>.hasFDerivAt.comp z
        ((hasFDerivAt_id z).prodMk (hfd_vn z))
      have heq : ψn = fun t => C t + g_c (t, vn.1 t) := funext (hψOf_eq vn.1 vn.2)
      rw [heq]
      refine (C.toContinuousLinearMap.hasFDerivAt.add hgc_d).congr_fderiv ?_
      ext h
      have hsp : (h, toCLM (Ln.1 z) h) = (h, 0) + (0, toCLM (Ln.1 z) h) := by ext <;> simp
      change C h + fderiv ℝ g_c (z, vn.1 z) (h, toCLM (Ln.1 z) h) =
        C h + fderiv ℝ g_c (z, vn.1 z) (h, 0) + fderiv ℝ g_c (z, vn.1 z) (0, toCLM (Ln.1 z) h)
      rw [hsp, map_add, add_assoc]
    have hfd_ψni : HasFDerivAt ψn.symm
        (Ring.inverse (C.toContinuousLinearMap + D₁c (ψn.symm x, vn.1 (ψn.symm x)) +
          (D₂c (ψn.symm x, vn.1 (ψn.symm x))).comp (toCLM (Ln.1 (ψn.symm x))))) x := by
      set y := ψn.symm x
      obtain ⟨u_cl, hu1, _⟩ := hBs_unit_exact (ps_of vn.1 ψn.symm x) (Ln.1 y)
        (hps_le_δ _ _ _) ((Ln.1.norm_coe_le_norm _).trans Ln.2.1)
      rw [← hu1]
      let uu : (E_c →L[ℝ] E_c)ˣ :=
        ⟨u_cl.toContinuousLinearMap, u_cl.symm.toContinuousLinearMap,
          ContinuousLinearMap.ext fun z => u_cl.apply_symm_apply z,
          ContinuousLinearMap.ext fun z => u_cl.symm_apply_apply z⟩
      have hinv_eq_uu : Ring.inverse u_cl.toContinuousLinearMap = u_cl.symm.toContinuousLinearMap := Ring.inverse_unit uu
      rw [hinv_eq_uu]
      refine HasFDerivAt.of_local_left_inverse (g := ψn.symm) (f := ψn) (f' := u_cl)
        ψn.symm.continuous.continuousAt ?_
        (Filter.Eventually.of_forall fun z => ψn.apply_symm_apply z)
      rw [hu1]
      exact hfd_ψn y
    have hfd_s : HasFDerivAt (fun z => D_s (vn.1 (ψn.symm z)).1 + g_s (ψn.symm z, vn.1 (ψn.symm z)))
        (Φ_s (ps_of vn.1 ψn.symm x, Ln.1 (ψn.symm x))) x := by
      set y := ψn.symm x
      have hgs_d := (hgs.of_le (Nat.succ_pos r)).differentiable (y, vn.1 y) |>.hasFDerivAt.comp y
        ((hasFDerivAt_id y).prodMk (hfd_vn y))
      have h1 : HasFDerivAt (fun w => D_s (vn.1 w).1 + g_s (w, vn.1 w))
          (D_s.comp (Ln.1 y).1 + D₁s (y, vn.1 y) + (D₂s (y, vn.1 y)).comp (toCLM (Ln.1 y))) y := by
        refine ((D_s.hasFDerivAt.comp y ((ContinuousLinearMap.fst ℝ E_s E_u).hasFDerivAt.comp y (hfd_vn y))).add
          hgs_d).congr_fderiv ?_
        ext h
        have hsp : (h, toCLM (Ln.1 y) h) = (h, 0) + (0, toCLM (Ln.1 y) h) := by ext <;> simp
        change D_s ((Ln.1 y).1 h) + fderiv ℝ g_s (y, vn.1 y) (h, toCLM (Ln.1 y) h) =
          D_s ((Ln.1 y).1 h) + fderiv ℝ g_s (y, vn.1 y) (h, 0) + fderiv ℝ g_s (y, vn.1 y) (0, toCLM (Ln.1 y) h)
        rw [hsp, map_add, add_assoc]
      refine (h1.comp x hfd_ψni).congr_fderiv ?_
      rw [hΦs_exact _ _ (hps_le_δ _ _ _) ((Ln.1.norm_coe_le_norm _).trans Ln.2.1)]
    have hfd_u : HasFDerivAt (fun z => D_u.symm ((vn.1 (ψn z)).2 - g_u (z, vn.1 z)))
        (Φ_u (pu_of vn.1 x, Ln.1 x, Ln.1 (ψn x))) x := by
      have hgu_d := (hgu.of_le (Nat.succ_pos r)).differentiable (x, vn.1 x) |>.hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hfd_vn x))
      have hvnψ : HasFDerivAt (fun z => (vn.1 (ψn z)).2)
          ((Ln.1 (ψn x)).2.comp (C.toContinuousLinearMap + D₁c (x, vn.1 x) +
            (D₂c (x, vn.1 x)).comp (toCLM (Ln.1 x)))) x :=
        (ContinuousLinearMap.snd ℝ E_s E_u).hasFDerivAt.comp x ((hfd_vn (ψn x)).comp x (hfd_ψn x))
      refine (D_u.symm.toContinuousLinearMap.hasFDerivAt.comp x (hvnψ.sub hgu_d)).congr_fderiv ?_
      rw [hΦu_exact _ _ _ (hpu_le_δ _ _) ((Ln.1.norm_coe_le_norm _).trans Ln.2.1)
        ((Ln.1.norm_coe_le_norm _).trans Ln.2.1)]
      ext h
      have hsp : (h, toCLM (Ln.1 x) h) = (h, 0) + (0, toCLM (Ln.1 x) h) := by ext <;> simp
      change D_u.symm ((Ln.1 (ψn x)).2 _ - fderiv ℝ g_u (x, vn.1 x) (h, toCLM (Ln.1 x) h)) =
        D_u.symm ((Ln.1 (ψn x)).2 _ - fderiv ℝ g_u (x, vn.1 x) (h, 0) -
          fderiv ℝ g_u (x, vn.1 x) (0, toCLM (Ln.1 x) h))
      rw [hsp, map_add, sub_add_eq_sub_sub]
    have hfn_eq : (hΓ vn).1 = fun z =>
        (D_s (vn.1 (ψn.symm z)).1 + g_s (ψn.symm z, vn.1 (ψn.symm z)),
         D_u.symm ((vn.1 (ψn z)).2 - g_u (z, vn.1 z))) := by
      funext z; ext
      · exact hΓ_fst vn.1 vn.2 z
      · exact hΓ_snd vn.1 vn.2 z
    rw [hfn_eq]
    have hTL_eval : (T_L vn Ln).1 x =
        (Φ_s (ps_of vn.1 ψn.symm x, Ln.1 (ψn.symm x)),
         Φ_u (pu_of vn.1 x, Ln.1 x, Ln.1 (ψn x))) := rfl
    rw [hTL_eval]
    exact (hfd_s.prodMk hfd_u).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hL_deriv : ∀ n x, HasFDerivAt (vseq n).1 (toCLM ((Lseq n).1 x)) x := by
    intro n; induction n with
    | zero => intro x; exact (hasFDerivAt_const (0 : E_s × E_u) x).congr_fderiv
                (ContinuousLinearMap.ext fun _ => rfl)
    | succ n ih => exact hstep_deriv (vseq n) (Lseq n) ih
  -- Geometric convergence of `vseq n → uS` and `Lseq n → wstar_L`
  have hv_conv : ∀ n, dist (vseq n).1 u_bcf ≤ q₀ ^ n := fun n => by
    induction n with
    | zero => simpa [vseq, u_bcf, dist_eq_norm] using hu_S.1
    | succ n ih =>
      have := hΓ_contr.2.dist_le_mul (vseq n) uS
      rw [hu_fix_pt] at this
      change dist (vseq (n + 1)).1 u_bcf ≤ (q₀ : ℝ) ^ (n + 1)
      have h2 : dist (vseq (n + 1)).1 u_bcf ≤ (q₀ : ℝ) * dist (vseq n).1 u_bcf := this
      calc dist (vseq (n + 1)).1 u_bcf ≤ (q₀ : ℝ) * (q₀ : ℝ) ^ n :=
            h2.trans (mul_le_mul_of_nonneg_left ih q₀.2)
        _ = (q₀ : ℝ) ^ (n + 1) := by ring
  -- Uniform convergence `Lseq n → wstar_L` via `PaperLib.Dynamics.tendsto_zero_of_le_add_mul`!
  have hL_diff_p : ∃ L_p : ℝ, 0 ≤ L_p ∧ ∀ (n : ℕ) (x : E_c),
      ‖ps_of (vseq n).1 (ψOf (vseq n).1 (vseq n).2).symm x - ps_of u ψ.symm x‖ ≤
        L_p * dist (vseq n).1 u_bcf ∧
      ‖pu_of (vseq n).1 x - pu_of u x‖ ≤ L_p * dist (vseq n).1 u_bcf := by
    have hμ'δ1_nn : 0 ≤ μ_c' * δ + 1 :=
      add_nonneg (mul_nonneg (zero_le_one.trans hμ'_ge1) hδ_pos.le) zero_le_one
    refine ⟨B2 * (μ_c' * δ + 1), mul_nonneg hB2_nn hμ'δ1_nn, fun n x => ⟨?_, ?_⟩⟩
    · set vn := vseq n
      set y₁ := (ψOf vn.1 vn.2).symm x; set y₂ := ψ.symm x
      have hy : ‖y₁ - y₂‖ ≤ μ_c' * (δ * dist vn.1 u_bcf) := by
        have h := homeomorph_perturbation_symm_dist C hμ_pos.le h2δμ_lt
          hCinv (hψOf_eq vn.1 vn.2) hψ_eq
          (fun a b => by
            have hv1 : ‖vn.1 a - vn.1 b‖ ≤ ‖a - b‖ := by simpa [dist_eq_norm] using (h_lip_of_S vn.1 vn.2).dist_le_mul a b
            exact (hg_c_lip _ _).trans ((mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact max_le le_rfl hv1) hδ_pos.le).trans
              (mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (norm_nonneg _))))
          (D := δ * dist vn.1 u_bcf)
          (fun a => (hg_c_lip _ _).trans (mul_le_mul_of_nonneg_left (by
            have : ‖vn.1 a - u a‖ ≤ dist vn.1 u_bcf := by
              rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (f := vn.1) (g := u_bcf) a
            rw [Prod.norm_def]; exact max_le (by change ‖a - a‖ ≤ _; rw [sub_self, norm_zero]; exact dist_nonneg) this) hδ_pos.le)) x
        exact h.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hμ_pos.le h1η_pos (by linarith only [hδ_c0_μ, hη_pos])) (mul_nonneg hδ_pos.le dist_nonneg))
      have harg : ‖((y₁, vn.1 y₁) : E_c × (E_s × E_u)) - (y₂, u y₂)‖ ≤ (μ_c' * δ + 1) * dist vn.1 u_bcf := by
        rw [Prod.norm_def]
        refine max_le (by change ‖y₁ - y₂‖ ≤ _; linarith only [hy, dist_nonneg (x := vn.1) (y := u_bcf)]) ?_
        calc ‖vn.1 y₁ - u y₂‖ ≤ ‖vn.1 y₁ - vn.1 y₂‖ + ‖vn.1 y₂ - u y₂‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (vn.1 y₁ - vn.1 y₂) (vn.1 y₂ - u y₂)
          _ ≤ ‖y₁ - y₂‖ + dist vn.1 u_bcf := add_le_add
              (by simpa [dist_eq_norm] using (h_lip_of_S vn.1 vn.2).dist_le_mul y₁ y₂)
              (by rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (f := vn.1) (g := u_bcf) y₂)
          _ ≤ (μ_c' * δ + 1) * dist vn.1 u_bcf := by linarith only [hy]
      simp only [ps_of]
      refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
      · exact (hp1_d g_c _ _ hB2c hlc).trans ((mul_le_mul (le_max_left _ _) harg (norm_nonneg _) hB2_nn).trans_eq (mul_assoc _ _ _).symm)
      · exact (hp2_d g_c _ _ hB2c hlc).trans ((mul_le_mul (le_max_left _ _) harg (norm_nonneg _) hB2_nn).trans_eq (mul_assoc _ _ _).symm)
      · exact (hp1_d g_s _ _ hB2s hls).trans ((mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) harg (norm_nonneg _) hB2_nn).trans_eq (mul_assoc _ _ _).symm)
      · exact (hp2_d g_s _ _ hB2s hls).trans ((mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) harg (norm_nonneg _) hB2_nn).trans_eq (mul_assoc _ _ _).symm)
    · set vn := vseq n
      have harg : ‖((x, vn.1 x) : E_c × (E_s × E_u)) - (x, u x)‖ ≤ (μ_c' * δ + 1) * dist vn.1 u_bcf := by
        have h1 : ‖vn.1 x - u x‖ ≤ dist vn.1 u_bcf := by
          rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (f := vn.1) (g := u_bcf) x
        have hnorm_eq : ‖((x, vn.1 x) : E_c × (E_s × E_u)) - (x, u x)‖ ≤ ‖vn.1 x - u x‖ := by
          rw [Prod.norm_def]; exact max_le (by change ‖x - x‖ ≤ _; rw [sub_self, norm_zero]; exact norm_nonneg _) le_rfl
        have h1_le : 1 ≤ μ_c' * δ + 1 := by linarith only [mul_nonneg (zero_le_one.trans hμ'_ge1) hδ_pos.le]
        exact (hnorm_eq.trans h1).trans (le_mul_of_one_le_left dist_nonneg h1_le)
      simp only [pu_of]
      refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
      · exact (hp1_d g_c _ _ hB2c hlc).trans ((mul_le_mul (le_max_left _ _) harg (norm_nonneg _) hB2_nn).trans_eq (mul_assoc _ _ _).symm)
      · exact (hp2_d g_c _ _ hB2c hlc).trans ((mul_le_mul (le_max_left _ _) harg (norm_nonneg _) hB2_nn).trans_eq (mul_assoc _ _ _).symm)
      · exact (hp1_d g_u _ _ hB2u hlu).trans ((mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) harg (norm_nonneg _) hB2_nn).trans_eq (mul_assoc _ _ _).symm)
      · exact (hp2_d g_u _ _ hB2u hlu).trans ((mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) harg (norm_nonneg _) hB2_nn).trans_eq (mul_assoc _ _ _).symm)
  obtain ⟨L_p, hLp, hLp_b⟩ := hL_diff_p
  -- Uniform modulus of continuity of `wstar`
  have hw_unif : UniformContinuous wstar := wstar_L.2.2
  have hL_tendsto : Filter.Tendsto (fun n => dist (Lseq n).1 wstar_L.1) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set MΦ : ℝ := max 1 (max BΦs BΦu)
    have hMΦ_pos : 0 < MΦ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h2MΦ_pos : 0 < 2 * MΦ := by linarith
    have hμ'δ1_pos : 0 < μ_c' * δ + 1 :=
      by linarith [mul_nonneg (zero_le_one.trans hμ'_ge1) hδ_pos.le]
    set δ_seq : ℕ → ℝ := fun n => dist (T_L (vseq n) wstar_L).1 (T_L uS wstar_L).1
    have hδ_lim : Filter.Tendsto δ_seq Filter.atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro τ hτ
      have hτ2M_pos : 0 < τ / (2 * MΦ) := div_pos hτ h2MΦ_pos
      obtain ⟨ρ_τ, hρτ_pos, hρτ⟩ := Metric.uniformContinuous_iff.mp hw_unif (τ / (2 * MΦ)) hτ2M_pos
      have hq0_lim : Filter.Tendsto (fun n : ℕ => (q₀ : ℝ) ^ n) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one q₀.2 hq0_lt
      set tol : ℝ := min (τ / (2 * MΦ * (L_p + 1))) (ρ_τ / (2 * (μ_c' * δ + 1)))
      have htol_pos : 0 < tol :=
        lt_min (div_pos hτ (mul_pos h2MΦ_pos (by linarith)))
          (div_pos hρτ_pos (by linarith))
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hq0_lim) tol htol_pos
      refine ⟨N, fun n hn => ?_⟩
      have hvn : dist (vseq n).1 u_bcf < tol := by
        have h1 := hN n hn
        exact (hv_conv n).trans_lt ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using h1))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      refine lt_of_le_of_lt (bcf_normed_dist_le (div_nonneg hτ.le zero_le_two) fun x => ?_) (half_lt_self hτ)
      rw [Prod.norm_def]
      set vn := vseq n; set ψn := ψOf vn.1 vn.2
      have hψ_d : ‖ψn x - ψ x‖ ≤ δ * dist vn.1 u_bcf := by
        rw [hψOf_eq vn.1 vn.2 x, hψ_eq x]
        have : (C x + g_c (x, vn.1 x)) - (C x + g_c (x, u x)) = g_c (x, vn.1 x) - g_c (x, u x) := by abel
        rw [this]
        have hvx : ‖vn.1 x - u x‖ ≤ dist vn.1 u_bcf := by
          rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (f := vn.1) (g := u_bcf) x
        exact (hg_c_lip _ _).trans (mul_le_mul_of_nonneg_left (by
          rw [Prod.norm_def]
          exact max_le (by change ‖x - x‖ ≤ _; rw [sub_self, norm_zero]; exact dist_nonneg) hvx) hδ_pos.le)
      have hψi_d : ‖ψn.symm x - ψ.symm x‖ ≤ μ_c' * δ * dist vn.1 u_bcf := by
        have h := homeomorph_perturbation_symm_dist C hμ_pos.le h2δμ_lt
          hCinv (hψOf_eq vn.1 vn.2) hψ_eq
          (fun a b => by
            have hv1 : ‖vn.1 a - vn.1 b‖ ≤ ‖a - b‖ := by simpa [dist_eq_norm] using (h_lip_of_S vn.1 vn.2).dist_le_mul a b
            exact (hg_c_lip _ _).trans ((mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact max_le le_rfl hv1) hδ_pos.le).trans
              (mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (norm_nonneg _))))
          (D := δ * dist vn.1 u_bcf)
          (fun a => (hg_c_lip _ _).trans (mul_le_mul_of_nonneg_left (by
            have : ‖vn.1 a - u a‖ ≤ dist vn.1 u_bcf := by
              rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (f := vn.1) (g := u_bcf) a
            rw [Prod.norm_def]; exact max_le (by change ‖a - a‖ ≤ _; rw [sub_self, norm_zero]; exact dist_nonneg) this) hδ_pos.le)) x
        exact (h.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hμ_pos.le h1η_pos (by linarith only [hδ_c0_μ, hη_pos]))
          (mul_nonneg hδ_pos.le dist_nonneg))).trans_eq (mul_assoc _ _ _).symm
      have htol1 : dist vn.1 u_bcf < τ / (2 * MΦ * (L_p + 1)) := hvn.trans_le (min_le_left _ _)
      have htol2 : dist vn.1 u_bcf < ρ_τ / (2 * (μ_c' * δ + 1)) := hvn.trans_le (min_le_right _ _)
      have hps_lt : ‖ps_of vn.1 ψn.symm x - ps_of u ψ.symm x‖ ≤ τ / (2 * MΦ) := by
        have h1 := (hLp_b n x).1
        have h2 : L_p * dist vn.1 u_bcf ≤ (L_p + 1) * (τ / (2 * MΦ * (L_p + 1))) :=
          (mul_le_mul_of_nonneg_right (by linarith : L_p ≤ L_p + 1) dist_nonneg).trans
            (mul_le_mul_of_nonneg_left htol1.le (by linarith))
        have h3 : (L_p + 1) * (τ / (2 * MΦ * (L_p + 1))) = τ / (2 * MΦ) := by field_simp
        linarith
      have hpu_lt : ‖pu_of vn.1 x - pu_of u x‖ ≤ τ / (2 * MΦ) := by
        have h1 := (hLp_b n x).2
        have h2 : L_p * dist vn.1 u_bcf ≤ (L_p + 1) * (τ / (2 * MΦ * (L_p + 1))) :=
          (mul_le_mul_of_nonneg_right (by linarith : L_p ≤ L_p + 1) dist_nonneg).trans
            (mul_le_mul_of_nonneg_left htol1.le (by linarith))
        have h3 : (L_p + 1) * (τ / (2 * MΦ * (L_p + 1))) = τ / (2 * MΦ) := by field_simp
        linarith
      have hwi_lt : ‖wstar (ψn.symm x) - wstar (ψ.symm x)‖ ≤ τ / (2 * MΦ) := by
        have hd : dist (ψn.symm x) (ψ.symm x) < ρ_τ := by
          rw [dist_eq_norm]
          have h1 : μ_c' * δ * dist vn.1 u_bcf ≤ (μ_c' * δ + 1) * dist vn.1 u_bcf :=
            mul_le_mul_of_nonneg_right (by linarith only []) dist_nonneg
          have h2 : (μ_c' * δ + 1) * dist vn.1 u_bcf < (μ_c' * δ + 1) * (ρ_τ / (2 * (μ_c' * δ + 1))) :=
            mul_lt_mul_of_pos_left htol2 hμ'δ1_pos
          have h3 : (μ_c' * δ + 1) * (ρ_τ / (2 * (μ_c' * δ + 1))) = ρ_τ / 2 := by field_simp
          exact hψi_d.trans_lt (h1.trans_lt ((h2.trans_eq h3).trans (half_lt_self hρτ_pos)))
        exact (by simpa [dist_eq_norm] using (hρτ hd).le)
      have hw_lt : ‖wstar (ψn x) - wstar (ψ x)‖ ≤ τ / (2 * MΦ) := by
        have hd : dist (ψn x) (ψ x) < ρ_τ := by
          rw [dist_eq_norm]
          have h1 : δ * dist vn.1 u_bcf ≤ (μ_c' * δ + 1) * dist vn.1 u_bcf :=
            mul_le_mul_of_nonneg_right (by
              have : δ ≤ μ_c' * δ := le_mul_of_one_le_left hδ_pos.le hμ'_ge1
              linarith only [this]) dist_nonneg
          have h2 : (μ_c' * δ + 1) * dist vn.1 u_bcf < (μ_c' * δ + 1) * (ρ_τ / (2 * (μ_c' * δ + 1))) :=
            mul_lt_mul_of_pos_left htol2 hμ'δ1_pos
          have h3 : (μ_c' * δ + 1) * (ρ_τ / (2 * (μ_c' * δ + 1))) = ρ_τ / 2 := by field_simp
          exact hψ_d.trans_lt (h1.trans_lt ((h2.trans_eq h3).trans (half_lt_self hρτ_pos)))
        exact (by simpa [dist_eq_norm] using (hρτ hd).le)
      refine max_le ?_ ?_
      · have hprod : ‖(ps_of vn.1 ψn.symm x, wstar (ψn.symm x)) - (ps_of u ψ.symm x, wstar (ψ.symm x))‖ ≤
            τ / (2 * MΦ) := max_le hps_lt hwi_lt
        calc _ ≤ BΦs * (τ / (2 * MΦ)) := (hΦs_lip _ _).trans (mul_le_mul_of_nonneg_left hprod hBΦs)
          _ ≤ MΦ * (τ / (2 * MΦ)) := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hτ2M_pos.le
          _ = τ / 2 := by field_simp
      · have hprod : ‖(pu_of vn.1 x, wstar x, wstar (ψn x)) - (pu_of u x, wstar x, wstar (ψ x))‖ ≤
            τ / (2 * MΦ) := max_le hpu_lt (max_le (by
              change ‖wstar x - wstar x‖ ≤ τ / (2 * MΦ)
              rw [sub_self, norm_zero]; exact hτ2M_pos.le) hw_lt)
        calc _ ≤ BΦu * (τ / (2 * MΦ)) := (hΦu_lip _ _).trans (mul_le_mul_of_nonneg_left hprod hBΦu)
          _ ≤ MΦ * (τ / (2 * MΦ)) := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hτ2M_pos.le
          _ = τ / 2 := by field_simp
    have hrec : ∀ n, dist (Lseq (n + 1)).1 wstar_L.1 ≤ δ_seq n + κ * dist (Lseq n).1 wstar_L.1 := by
      intro n
      have hfix : T_L uS wstar_L = wstar_L := (hTL_contr uS).fixedPoint_isFixedPt
      calc dist (T_L (vseq n) (Lseq n)).1 wstar_L.1
          = dist (T_L (vseq n) (Lseq n)).1 (T_L uS wstar_L).1 := by rw [hfix]
        _ ≤ dist (T_L (vseq n) (Lseq n)).1 (T_L (vseq n) wstar_L).1 +
            dist (T_L (vseq n) wstar_L).1 (T_L uS wstar_L).1 := dist_triangle _ _ _
        _ ≤ κ * dist (Lseq n).1 wstar_L.1 + δ_seq n :=
            add_le_add ((hTL_contr (vseq n)).2.dist_le_mul (Lseq n) wstar_L) le_rfl
        _ = δ_seq n + κ * dist (Lseq n).1 wstar_L.1 := add_comm _ _
    have hzero := PaperLib.Dynamics.tendsto_zero_of_le_add_mul
      (e := fun n => dist (Lseq n).1 wstar_L.1)
      (fun _ => dist_nonneg) hκ_pos.le hκ_lt1 hrec hδ_lim
    exact (Metric.tendsto_atTop.mp hzero) ε hε
  -- Convert `Lseq n → wstar_L` to `TendstoUniformly` and apply `hasFDerivAt_of_tendstoUniformly`!
  have hL_unif : TendstoUniformly (fun n x => toCLM ((Lseq n).1 x)) (fun x => toCLM (wstar x)) Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hL_tendsto) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
    have hlt : dist (Lseq n).1 wstar_L.1 < ε := by
      have := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at this
    rw [dist_comm, dist_eq_norm, ← map_sub]
    calc ‖toCLM ((Lseq n).1 x - wstar x)‖
        ≤ 1 * dist (Lseq n).1 wstar_L.1 :=
          (toCLM.le_opNorm _).trans (mul_le_mul hto_norm
            (by rw [← dist_eq_norm]
                exact BoundedContinuousFunction.dist_coe_le_dist (f := (Lseq n).1) (g := wstar_L.1) x)
            (norm_nonneg _) zero_le_one)
      _ < ε := by linarith only [hlt]
  have hv_pt : ∀ x, Filter.Tendsto (fun n => (vseq n).1 x) Filter.atTop (𝓝 (u x)) := fun x => by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hp : Filter.Tendsto (fun n : ℕ => (q₀ : ℝ) ^ n) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one q₀.2 hq0_lt
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hp) ε hε
    exact ⟨N, fun n hn => by
      have hlt : (q₀ : ℝ) ^ n < ε := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn)
      exact (BoundedContinuousFunction.dist_coe_le_dist (f := (vseq n).1) (g := u_bcf) x).trans_lt
        ((hv_conv n).trans_lt hlt)⟩
  have hfd_u : ∀ x, HasFDerivAt u (toCLM (wstar x)) x :=
    hasFDerivAt_of_tendstoUniformly hL_unif hL_deriv hv_pt
  have hdu_bd : ∀ x, ‖fderiv ℝ u x‖ ≤ 1 := fun x => by
    rw [(hfd_u x).fderiv]
    exact (toCLM.le_opNorm _).trans
      ((mul_le_mul hto_norm ((wstar_L.1.norm_coe_le_norm x).trans wstar_L.2.1) (norm_nonneg _) zero_le_one).trans
        (by linarith))
  exact ⟨wstar, wstar_L.1.continuous,
    fun x => (wstar_L.1.norm_coe_le_norm x).trans wstar_L.2.1,
    hfd_u, hdu_bd, hwstar_fix_s, hwstar_fix_u⟩

set_option maxHeartbeats 600000 in
theorem exists_global_invariant_graph
    {E_c E_s E_u : Type}
    [NormedAddCommGroup E_c] [NormedSpace ℝ E_c] [FiniteDimensional ℝ E_c]
    [NormedAddCommGroup E_s] [NormedSpace ℝ E_s] [FiniteDimensional ℝ E_s]
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] [FiniteDimensional ℝ E_u]
    (C : E_c ≃L[ℝ] E_c) (D_s : E_s →L[ℝ] E_s) (D_u : E_u ≃L[ℝ] E_u)
    {μ_c lam : ℝ} (hμ : 1 ≤ μ_c) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (r : ℕ) (hr : 1 ≤ r)
    (hC : ‖C.toContinuousLinearMap‖ ≤ μ_c)
    (hCinv : ‖C.symm.toContinuousLinearMap‖ ≤ μ_c)
    (hDs : ‖D_s‖ ≤ lam)
    (hDu_inv : ‖D_u.symm.toContinuousLinearMap‖ ≤ lam)
    (hgap : lam * μ_c ^ (r + 1) < 1) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (g_c : E_c × (E_s × E_u) → E_c)
      (g_s : E_c × (E_s × E_u) → E_s)
      (g_u : E_c × (E_s × E_u) → E_u),
      ContDiffBounded (r + 1) g_c →
      ContDiffBounded (r + 1) g_s →
      ContDiffBounded (r + 1) g_u →
      (∀ p, ‖g_c p‖ ≤ δ ∧ ‖g_s p‖ ≤ δ ∧ ‖g_u p‖ ≤ δ) →
      (∀ p, ‖fderiv ℝ g_c p‖ ≤ δ ∧ ‖fderiv ℝ g_s p‖ ≤ δ ∧ ‖fderiv ℝ g_u p‖ ≤ δ) →
      ∃ u : E_c → E_s × E_u,
        ContDiffBounded r u ∧
        (∀ x, ‖u x‖ ≤ 1) ∧
        (∀ x, ‖fderiv ℝ u x‖ ≤ 1) ∧
        (∀ x, (u (C x + g_c (x, u x))).1 = D_s (u x).1 + g_s (x, u x)) ∧
        (∀ x, (u (C x + g_c (x, u x))).2 = D_u (u x).2 + g_u (x, u x)) ∧
        (∀ z : ℤ → E_c × (E_s × E_u),
          (∀ n, ‖(z n).2‖ ≤ 1) →
          (∀ n, (z (n + 1)).1 = C (z n).1 + g_c (z n) ∧
                (z (n + 1)).2.1 = D_s (z n).2.1 + g_s (z n) ∧
                (z (n + 1)).2.2 = D_u (z n).2.2 + g_u (z n)) →
          ∀ n, (z n).2 = u (z n).1) ∧
        (Subsingleton E_u →
          ∀ z : ℕ → E_c × (E_s × E_u),
            (∀ n, ‖(z n).2‖ ≤ 1) →
            (∀ n, (z n).1 = C (z (n + 1)).1 + g_c (z (n + 1)) ∧
                  (z n).2.1 = D_s (z (n + 1)).2.1 + g_s (z (n + 1)) ∧
                  (z n).2.2 = D_u (z (n + 1)).2.2 + g_u (z (n + 1))) →
            (z 0).2 = u (z 0).1) := by
  have hμ_pos : 0 < μ_c := lt_of_lt_of_le zero_lt_one hμ
  -- Choose strict gap slack `η > 0` first (depending only on `μ_c, lam, r`).
  have hgap_r : lam * μ_c ^ r < 1 := by
    have : μ_c ^ r ≤ μ_c ^ (r + 1) := pow_le_pow_right₀ hμ (Nat.le_succ r)
    exact (mul_le_mul_of_nonneg_left this hlam0).trans_lt hgap
  -- Pick explicit `η` using `ContinuousAt`!
  have hcont_g : ContinuousAt (fun η : ℝ =>
      (lam * (1 + η) * (μ_c / (1 - η)) + 6 * η) * (μ_c / (1 - η)) ^ (r - 1)) 0 := by
    have hd : ContinuousAt (fun η : ℝ => μ_c / (1 - η)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    exact ((((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul hd).add
      (continuousAt_const.mul continuousAt_id))).mul (hd.pow (r - 1))
  have hval_0 : (lam * (1 + 0) * (μ_c / (1 - 0)) + 6 * 0) * (μ_c / (1 - 0)) ^ (r - 1) < 1 := by
    have heq : (lam * (1 + 0) * (μ_c / (1 - 0)) + 6 * 0) * (μ_c / (1 - 0)) ^ (r - 1) =
        lam * μ_c ^ r := by
      have hr1 : 1 + (r - 1) = r := Nat.add_sub_cancel' hr
      calc (lam * (1 + 0) * (μ_c / (1 - 0)) + 6 * 0) * (μ_c / (1 - 0)) ^ (r - 1)
          = lam * (μ_c ^ 1 * μ_c ^ (r - 1)) := by ring
        _ = lam * μ_c ^ (1 + (r - 1)) := by rw [← pow_add]
        _ = lam * μ_c ^ r := by rw [hr1]
    rwa [heq]
  obtain ⟨η₀, hη₀_pos, hη₀_spec⟩ :=
    Metric.continuousAt_iff.mp hcont_g (1 - lam * μ_c ^ r) (sub_pos.mpr hgap_r)
  set η : ℝ := min (min (η₀ / 2) (1 / 4)) ((1 - lam) / 8)
  have hη_pos : 0 < η := by
    have : 0 < 1 - lam := sub_pos.mpr hlam1
    positivity
  have hη_lt14 : η ≤ 1 / 4 := (min_le_right _ _).trans' (min_le_left _ _)
  have hη_lt1 : η < 1 := by linarith
  have h1η_pos : 0 < 1 - η := by linarith
  have hη_lt_lam : η ≤ (1 - lam) / 8 := min_le_right _ _
  have hη_gap : (lam * (1 + η) * (μ_c / (1 - η)) + 6 * η) * (μ_c / (1 - η)) ^ (r - 1) < 1 := by
    have hdist : dist η 0 < η₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      have : η ≤ η₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have := hη₀_spec hdist
    rw [Real.dist_eq] at this
    have heq : (lam * (1 + 0) * (μ_c / (1 - 0)) + 6 * 0) * (μ_c / (1 - 0)) ^ (r - 1) =
        lam * μ_c ^ r := by
      have hr1 : 1 + (r - 1) = r := Nat.add_sub_cancel' hr
      calc (lam * (1 + 0) * (μ_c / (1 - 0)) + 6 * 0) * (μ_c / (1 - 0)) ^ (r - 1)
          = lam * (μ_c ^ 1 * μ_c ^ (r - 1)) := by ring
        _ = lam * μ_c ^ (1 + (r - 1)) := by rw [← pow_add]
        _ = lam * μ_c ^ r := by rw [hr1]
    rw [heq] at this
    linarith [(abs_lt.mp this).2]
  set μ_c' : ℝ := μ_c / (1 - η)
  set κ : ℝ := lam * (1 + η) * μ_c' + 6 * η
  have hμ'_ge1 : 1 ≤ μ_c' := by
    rw [one_le_div h1η_pos]; linarith
  have hμ_le_μ' : μ_c ≤ μ_c' := by
    rw [le_div_iff₀ h1η_pos]
    exact mul_le_of_le_one_right hμ_pos.le (by linarith only [hη_pos])
  have hκ_pos : 0 < κ :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hlam0 (by linarith only [hη_pos])) (zero_le_one.trans hμ'_ge1))
      (by linarith only [hη_pos])
  have hκ_gap : κ * μ_c' ^ (r - 1) < 1 := hη_gap
  have hκ_lt1 : κ < 1 :=
    (le_mul_of_one_le_right hκ_pos.le (one_le_pow₀ hμ'_ge1)).trans_lt hκ_gap
  -- Construct radial cutoffs on `W` and `W × W` and parameter clamps on `P_s` and `P_u`.
  let W : Type := (E_c →L[ℝ] E_s) × (E_c →L[ℝ] E_u)
  let P_s : Type := (E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) ×
                    (E_c →L[ℝ] E_s) × (E_s × E_u →L[ℝ] E_s)
  let P_u : Type := (E_c →L[ℝ] E_c) × (E_s × E_u →L[ℝ] E_c) ×
                    (E_c →L[ℝ] E_u) × (E_s × E_u →L[ℝ] E_u)
  let toCLM : W →L[ℝ] (E_c →L[ℝ] E_s × E_u) := clmProdTo
  have hto_norm : ‖toCLM‖ ≤ 1 := norm_clmProdTo_le
  obtain ⟨β_W, R_W, hRW_ge1, hβW_cd, hβW_Icc, hβW_1, hβW_0, hβW_d, hβW_vd⟩ :=
    exists_log_radial_cutoff (W := W) r hη_pos
  obtain ⟨β_WW, R_WW, hRWW_ge1, hβWW_cd, hβWW_Icc, hβWW_1, hβWW_0, hβWW_d, hβWW_vd⟩ :=
    exists_log_radial_cutoff (W := W × W) r hη_pos
  obtain ⟨C_ps, hCps_ge1, hclamp_ps⟩ := exists_small_clamp_family (P := P_s) r
  obtain ⟨C_pu, hCpu_ge1, hclamp_pu⟩ := exists_small_clamp_family (P := P_u) r
  set M_p : ℝ := max C_ps C_pu
  have hMp_ge1 : 1 ≤ M_p := hCps_ge1.trans (le_max_left _ _)
  set R_max : ℝ := max R_W R_WW
  have hRmax_ge1 : 1 ≤ R_max := hRW_ge1.trans (le_max_left _ _)
  -- Choose `δ > 0` small enough for ALL C^0, C^1, and C^r kernel bounds simultaneously!
  set δ_inv : ℝ := η / (M_p * μ_c * (1 + R_max))
  set δ_err : ℝ := η / (16 * M_p * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam))
  set δ_c0 : ℝ := min ((1 - lam) / 8) (η / (4 * μ_c))
  set δ : ℝ := min (min δ_inv δ_err) δ_c0
  have hδ_pos : 0 < δ := by
    have : 0 < 1 - lam := sub_pos.mpr hlam1
    positivity
  have hδ_inv : M_p * δ * (1 + R_max) * μ_c ≤ η := by
    have h1 : δ ≤ δ_inv := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ_inv * (M_p * μ_c * (1 + R_max)) = η := by
      dsimp [δ_inv]; field_simp
    calc M_p * δ * (1 + R_max) * μ_c
        = δ * (M_p * μ_c * (1 + R_max)) := by ring
      _ ≤ δ_inv * (M_p * μ_c * (1 + R_max)) := mul_le_mul_of_nonneg_right h1
          (mul_nonneg (mul_nonneg (zero_le_one.trans hMp_ge1) hμ_pos.le) (by linarith))
      _ = η := h2
  have hδ_err : 16 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam) ≤ η := by
    have h1 : δ ≤ δ_err := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : δ_err * (16 * M_p * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam)) = η := by
      dsimp [δ_err]; field_simp
    calc 16 * M_p * δ * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam)
        = δ * (16 * M_p * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam)) := by ring
      _ ≤ δ_err * (16 * M_p * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam)) :=
          mul_le_mul_of_nonneg_right h1
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              (mul_nonneg (by norm_num) (zero_le_one.trans hMp_ge1))
              (sq_nonneg _)) (sq_nonneg _)) (by linarith)) (by linarith))
      _ = η := h2
  have hδ_c0_lam : δ ≤ (1 - lam) / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_c0_μ : 2 * δ * μ_c ≤ η / 2 := by
    have h1 : δ ≤ η / (4 * μ_c) := (min_le_right _ _).trans (min_le_right _ _)
    calc 2 * δ * μ_c ≤ 2 * (η / (4 * μ_c)) * μ_c :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hμ_pos.le
      _ = η / 2 := by field_simp; ring
  have h2δμ_lt : (2 * δ) * μ_c < 1 := by linarith only [hδ_c0_μ, hη_lt14]
  have hδ_le_η : δ ≤ η := by
    have h1 : δ ≤ δ_err := (min_le_left _ _).trans (min_le_right _ _)
    have hden : 1 ≤ 16 * M_p * μ_c' ^ 2 * (1 + R_max) ^ 2 * (1 + μ_c) * (1 + lam) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (by linarith only [hMp_ge1]) (one_le_pow₀ hμ'_ge1))
            (one_le_pow₀ (by linarith only [hRmax_ge1])))
          (by linarith only [hμ]))
        (by linarith only [hlam0])
    have : δ_err ≤ η := div_le_self hη_pos.le hden
    linarith
  have hδ_le_1 : δ ≤ 1 := by linarith
  -- Obtain the parameter clamps at scale `δ`
  obtain ⟨β_ps, hβps_cd, hβps_Icc, hβps_1, hβps_0⟩ := hclamp_ps δ hδ_pos
  obtain ⟨β_pu, hβpu_cd, hβpu_Icc, hβpu_1, hβpu_0⟩ := hclamp_pu δ hδ_pos
  refine ⟨δ, hδ_pos, fun g_c g_s g_u hgc hgs hgu hg_b hdg_b => ?_⟩
  -- Abbreviations
  let D₁c := fun p => partialFst (fderiv ℝ g_c p)
  let D₂c := fun p => partialSnd (fderiv ℝ g_c p)
  let D₁s := fun p => partialFst (fderiv ℝ g_s p)
  let D₂s := fun p => partialSnd (fderiv ℝ g_s p)
  let D₁u := fun p => partialFst (fderiv ℝ g_u p)
  let D₂u := fun p => partialSnd (fderiv ℝ g_u p)
  have hD₁c_b : ∀ p, ‖D₁c p‖ ≤ δ := fun p => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_c p (v, 0)‖ ≤ δ * ‖v‖
    calc ‖fderiv ℝ g_c p (v, 0)‖ ≤ ‖fderiv ℝ g_c p‖ * ‖(v, (0 : E_s × E_u))‖ :=
          (fderiv ℝ g_c p).le_opNorm _
      _ = ‖fderiv ℝ g_c p‖ * ‖v‖ := by simp [Prod.norm_def]
      _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right (hdg_b p).1 (norm_nonneg v)
  have hD₂c_b : ∀ p, ‖D₂c p‖ ≤ δ := fun p => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_c p (0, v)‖ ≤ δ * ‖v‖
    calc ‖fderiv ℝ g_c p (0, v)‖ ≤ ‖fderiv ℝ g_c p‖ * ‖((0 : E_c), v)‖ :=
          (fderiv ℝ g_c p).le_opNorm _
      _ = ‖fderiv ℝ g_c p‖ * ‖v‖ := by simp [Prod.norm_def]
      _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right (hdg_b p).1 (norm_nonneg v)
  have hD₁s_b : ∀ p, ‖D₁s p‖ ≤ δ := fun p => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_s p (v, 0)‖ ≤ δ * ‖v‖
    calc ‖fderiv ℝ g_s p (v, 0)‖ ≤ ‖fderiv ℝ g_s p‖ * ‖(v, (0 : E_s × E_u))‖ :=
          (fderiv ℝ g_s p).le_opNorm _
      _ = ‖fderiv ℝ g_s p‖ * ‖v‖ := by simp [Prod.norm_def]
      _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right (hdg_b p).2.1 (norm_nonneg v)
  have hD₂s_b : ∀ p, ‖D₂s p‖ ≤ δ := fun p => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_s p (0, v)‖ ≤ δ * ‖v‖
    calc ‖fderiv ℝ g_s p (0, v)‖ ≤ ‖fderiv ℝ g_s p‖ * ‖((0 : E_c), v)‖ :=
          (fderiv ℝ g_s p).le_opNorm _
      _ = ‖fderiv ℝ g_s p‖ * ‖v‖ := by simp [Prod.norm_def]
      _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right (hdg_b p).2.1 (norm_nonneg v)
  have hD₁u_b : ∀ p, ‖D₁u p‖ ≤ δ := fun p => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_u p (v, 0)‖ ≤ δ * ‖v‖
    calc ‖fderiv ℝ g_u p (v, 0)‖ ≤ ‖fderiv ℝ g_u p‖ * ‖(v, (0 : E_s × E_u))‖ :=
          (fderiv ℝ g_u p).le_opNorm _
      _ = ‖fderiv ℝ g_u p‖ * ‖v‖ := by simp [Prod.norm_def]
      _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right (hdg_b p).2.2 (norm_nonneg v)
  have hD₂u_b : ∀ p, ‖D₂u p‖ ≤ δ := fun p => ContinuousLinearMap.opNorm_le_bound _ hδ_pos.le fun v => by
    change ‖fderiv ℝ g_u p (0, v)‖ ≤ δ * ‖v‖
    calc ‖fderiv ℝ g_u p (0, v)‖ ≤ ‖fderiv ℝ g_u p‖ * ‖((0 : E_c), v)‖ :=
          (fderiv ℝ g_u p).le_opNorm _
      _ = ‖fderiv ℝ g_u p‖ * ‖v‖ := by simp [Prod.norm_def]
      _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right (hdg_b p).2.2 (norm_nonneg v)
  -- Lipschitz bounds on `g_c, g_s, g_u`
  have hg_c_lip : ∀ p q, ‖g_c p - g_c q‖ ≤ δ * ‖p - q‖ :=
    lipschitz_of_fderiv_le (hgc.of_le (Nat.succ_pos r)).differentiable (fun x => (hdg_b x).1)
  have hg_s_lip : ∀ p q, ‖g_s p - g_s q‖ ≤ δ * ‖p - q‖ :=
    lipschitz_of_fderiv_le (hgs.of_le (Nat.succ_pos r)).differentiable (fun x => (hdg_b x).2.1)
  have hg_u_lip : ∀ p q, ‖g_u p - g_u q‖ ≤ δ * ‖p - q‖ :=
    lipschitz_of_fderiv_le (hgu.of_le (Nat.succ_pos r)).differentiable (fun x => (hdg_b x).2.2)
  -- Step A: `C^0` 1-Lipschitz graph transform on `{v : E_c →ᵇ E_s × E_u | ‖v‖ ≤ 1 ∧ LipschitzWith 1 v}`
  let Gspace : Type := E_c →ᵇ E_s × E_u
  let S : Set Gspace := {v | ‖v‖ ≤ 1 ∧ LipschitzWith 1 (v : E_c → E_s × E_u)}
  have hS_closed : IsClosed S := by
    change IsClosed ({v : Gspace | ‖v‖ ≤ 1} ∩ {v : Gspace | LipschitzWith 1 (v : E_c → E_s × E_u)})
    refine IsClosed.inter (isClosed_le continuous_norm continuous_const) ?_
    have heq : {v : Gspace | LipschitzWith 1 (v : E_c → E_s × E_u)} =
        ⋂ (x : E_c) (y : E_c), {v : Gspace | dist (v x) (v y) ≤ dist x y} := by
      ext v; simp [lipschitzWith_iff_dist_le_mul]
    rw [heq]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((BoundedContinuousFunction.evalCLM ℝ x).continuous.dist
        (BoundedContinuousFunction.evalCLM ℝ y).continuous) continuous_const
  have hlip_zero : LipschitzWith 1 ((0 : Gspace) : E_c → E_s × E_u) :=
    LipschitzWith.of_dist_le_mul fun _ _ => by simp
  have : Nonempty S := ⟨⟨0, by exact ⟨by simp, hlip_zero⟩⟩⟩
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have h_homeo_of : ∀ v ∈ S, ∃ ψ : E_c ≃ₜ E_c,
      (∀ x, ψ x = C x + g_c (x, v x)) ∧
      (∀ y₁ y₂, ‖ψ.symm y₁ - ψ.symm y₂‖ ≤ μ_c' * ‖y₁ - y₂‖) := by
    intro v hv
    have hg_lip : ∀ x y, ‖g_c (x, v x) - g_c (y, v y)‖ ≤ (2 * δ) * ‖x - y‖ := fun x y => by
      have hv1 : ‖v x - v y‖ ≤ ‖x - y‖ := by
        simpa [dist_eq_norm] using hv.2.dist_le_mul x y
      have hprod : ‖((x, v x) : E_c × (E_s × E_u)) - (y, v y)‖ ≤ ‖x - y‖ := by
        rw [Prod.norm_def]; exact max_le le_rfl hv1
      calc ‖g_c (x, v x) - g_c (y, v y)‖ ≤ δ * ‖(x, v x) - (y, v y)‖ := hg_c_lip _ _
        _ ≤ δ * ‖x - y‖ := mul_le_mul_of_nonneg_left hprod hδ_pos.le
        _ ≤ (2 * δ) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (norm_nonneg _)
    have h2δμ : (2 * δ) * μ_c < 1 := by linarith
    obtain ⟨ψ, hψ, hlip⟩ := exists_homeomorph_perturbation C hμ_pos.le (mul_nonneg zero_le_two hδ_pos.le) hCinv h2δμ hg_lip
    refine ⟨ψ, hψ, fun y₁ y₂ => (hlip y₁ y₂).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact div_le_div_of_nonneg_left hμ_pos.le h1η_pos (by linarith)
  let ψOf : ∀ v ∈ S, E_c ≃ₜ E_c := fun v hv => (h_homeo_of v hv).choose
  have hψOf_eq : ∀ v (hv : v ∈ S) x, ψOf v hv x = C x + g_c (x, v x) :=
    fun v hv => (h_homeo_of v hv).choose_spec.1
  have hψOf_lip : ∀ v (hv : v ∈ S) y₁ y₂, ‖(ψOf v hv).symm y₁ - (ψOf v hv).symm y₂‖ ≤ μ_c' * ‖y₁ - y₂‖ :=
    fun v hv => (h_homeo_of v hv).choose_spec.2
  have hψOf_fwd_lip : ∀ v (hv : v ∈ S) x₁ x₂, ‖ψOf v hv x₁ - ψOf v hv x₂‖ ≤ μ_c' * ‖x₁ - x₂‖ := by
    intro v hv x₁ x₂
    have hv1 : ‖v x₁ - v x₂‖ ≤ ‖x₁ - x₂‖ := by simpa [dist_eq_norm] using hv.2.dist_le_mul x₁ x₂
    have hprod : ‖((x₁, v x₁) : E_c × (E_s × E_u)) - (x₂, v x₂)‖ ≤ ‖x₁ - x₂‖ := by
      rw [Prod.norm_def]; exact max_le le_rfl hv1
    rw [hψOf_eq v hv x₁, hψOf_eq v hv x₂]
    have heq : (C x₁ + g_c (x₁, v x₁)) - (C x₂ + g_c (x₂, v x₂)) =
        C (x₁ - x₂) + (g_c (x₁, v x₁) - g_c (x₂, v x₂)) := by rw [map_sub]; abel
    rw [heq]
    calc ‖C (x₁ - x₂) + (g_c (x₁, v x₁) - g_c (x₂, v x₂))‖
        ≤ μ_c * ‖x₁ - x₂‖ + δ * ‖x₁ - x₂‖ :=
          (norm_add_le _ _).trans (add_le_add
            ((C.toContinuousLinearMap.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))
            ((hg_c_lip _ _).trans (mul_le_mul_of_nonneg_left hprod hδ_pos.le)))
      _ = (μ_c + δ) * ‖x₁ - x₂‖ := by ring
      _ ≤ μ_c' * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right (by
          rw [le_div_iff₀ h1η_pos]
          have h1 : (μ_c + δ) * (1 - η) ≤ μ_c - η * μ_c + δ := by nlinarith only [hδ_pos, hη_pos]
          have h2 : δ ≤ η * μ_c := hδ_le_η.trans (le_mul_of_one_le_right hη_pos.le hμ)
          linarith only [h1, h2]) (norm_nonneg _)
  -- Graph transform map `Γ` on `S`
  have hΓ_bound : ∀ v (hv : v ∈ S) x,
      ‖(D_s (v ((ψOf v hv).symm x)).1 + g_s ((ψOf v hv).symm x, v ((ψOf v hv).symm x)),
        D_u.symm ((v (ψOf v hv x)).2 - g_u (x, v x)))‖ ≤ 1 := by
    intro v hv x
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖D_s (v ((ψOf v hv).symm x)).1 + g_s ((ψOf v hv).symm x, v ((ψOf v hv).symm x))‖
          ≤ lam * 1 + δ := (norm_add_le _ _).trans (add_le_add
            ((D_s.le_opNorm _).trans (mul_le_mul hDs ((norm_fst_le _).trans
              ((v.norm_coe_le_norm _).trans hv.1)) (norm_nonneg _) hlam0))
            (hg_b _).2.1)
        _ ≤ 1 := by linarith
    · calc ‖D_u.symm ((v (ψOf v hv x)).2 - g_u (x, v x))‖
          ≤ lam * (1 + δ) := (D_u.symm.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul hDu_inv
              ((norm_sub_le _ _).trans (add_le_add
                ((norm_snd_le _).trans ((v.norm_coe_le_norm _).trans hv.1))
                (hg_b _).2.2))
              (norm_nonneg _) hlam0)
        _ ≤ 1 := by nlinarith only [hlam0, hlam1, hδ_c0_lam, hδ_pos]
  have hΓ_lip : ∀ v (hv : v ∈ S),
      LipschitzWith 1 (fun x =>
        (D_s (v ((ψOf v hv).symm x)).1 + g_s ((ψOf v hv).symm x, v ((ψOf v hv).symm x)),
         D_u.symm ((v (ψOf v hv x)).2 - g_u (x, v x)))) := by
    intro v hv
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    change max ‖_ - _‖ ‖_ - _‖ ≤ ‖x₁ - x₂‖
    -- Direct check using `μ_c' ≤ 2 * μ_c` and `hκ_lt1`!
    refine max_le ?_ ?_
    · set y₁ := (ψOf v hv).symm x₁; set y₂ := (ψOf v hv).symm x₂
      have hy : ‖y₁ - y₂‖ ≤ μ_c' * ‖x₁ - x₂‖ := hψOf_lip v hv x₁ x₂
      have hvy : ‖v y₁ - v y₂‖ ≤ ‖y₁ - y₂‖ := by simpa [dist_eq_norm] using hv.2.dist_le_mul y₁ y₂
      have hpr : ‖((y₁, v y₁) : E_c × (E_s × E_u)) - (y₂, v y₂)‖ ≤ ‖y₁ - y₂‖ := by
        rw [Prod.norm_def]; exact max_le le_rfl hvy
      have heq : (D_s (v y₁).1 + g_s (y₁, v y₁)) - (D_s (v y₂).1 + g_s (y₂, v y₂)) =
          D_s ((v y₁).1 - (v y₂).1) + (g_s (y₁, v y₁) - g_s (y₂, v y₂)) := by rw [map_sub]; abel
      rw [heq]
      calc ‖D_s ((v y₁).1 - (v y₂).1) + (g_s (y₁, v y₁) - g_s (y₂, v y₂))‖
          ≤ lam * ‖y₁ - y₂‖ + δ * ‖y₁ - y₂‖ :=
            (norm_add_le _ _).trans (add_le_add
              ((D_s.le_opNorm _).trans (mul_le_mul hDs ((norm_fst_le (v y₁ - v y₂)).trans hvy)
                (norm_nonneg _) hlam0))
              ((hg_s_lip _ _).trans (mul_le_mul_of_nonneg_left hpr hδ_pos.le)))
        _ = (lam + δ) * ‖y₁ - y₂‖ := by ring
        _ ≤ (lam + δ) * μ_c' * ‖x₁ - x₂‖ :=
            (mul_le_mul_of_nonneg_left hy (add_nonneg hlam0 hδ_pos.le)).trans_eq (by ring)
        _ ≤ 1 * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right (by
            have : (lam + δ) * μ_c' ≤ lam * (1 + η) * μ_c' + 6 * η := by
              have hδμ : δ * μ_c' ≤ η := by
                have h2 : μ_c' ≤ 2 * μ_c := by
                  dsimp [μ_c']; rw [div_le_iff₀ h1η_pos]; nlinarith only [hμ, hη_lt14]
                have h3 : δ * μ_c' ≤ 2 * δ * μ_c := by
                  have := mul_le_mul_of_nonneg_left h2 hδ_pos.le
                  linarith only [this]
                linarith only [h3, hδ_c0_μ, hη_pos]
              have hnn : 0 ≤ lam * η * μ_c' := mul_nonneg (mul_nonneg hlam0 hη_pos.le) (zero_le_one.trans hμ'_ge1)
              linarith only [hδμ, hη_pos, hnn]
            linarith only [this, hκ_lt1]) (norm_nonneg _)
        _ = ‖x₁ - x₂‖ := one_mul _
    · set y₁ := ψOf v hv x₁; set y₂ := ψOf v hv x₂
      have hy : ‖y₁ - y₂‖ ≤ μ_c' * ‖x₁ - x₂‖ := hψOf_fwd_lip v hv x₁ x₂
      have hvy : ‖v y₁ - v y₂‖ ≤ ‖y₁ - y₂‖ := by simpa [dist_eq_norm] using hv.2.dist_le_mul y₁ y₂
      have hvx : ‖v x₁ - v x₂‖ ≤ ‖x₁ - x₂‖ := by simpa [dist_eq_norm] using hv.2.dist_le_mul x₁ x₂
      have hpr : ‖((x₁, v x₁) : E_c × (E_s × E_u)) - (x₂, v x₂)‖ ≤ ‖x₁ - x₂‖ := by
        rw [Prod.norm_def]; exact max_le le_rfl hvx
      have heq : D_u.symm ((v y₁).2 - g_u (x₁, v x₁)) - D_u.symm ((v y₂).2 - g_u (x₂, v x₂)) =
          D_u.symm (((v y₁).2 - (v y₂).2) - (g_u (x₁, v x₁) - g_u (x₂, v x₂))) := by
        rw [← map_sub]; congr 1; abel
      rw [heq]
      calc ‖D_u.symm (((v y₁).2 - (v y₂).2) - (g_u (x₁, v x₁) - g_u (x₂, v x₂)))‖
          ≤ lam * (‖y₁ - y₂‖ + δ * ‖x₁ - x₂‖) :=
            (D_u.symm.toContinuousLinearMap.le_opNorm _).trans
              (mul_le_mul hDu_inv
                ((norm_sub_le _ _).trans (add_le_add
                  ((norm_snd_le (v y₁ - v y₂)).trans hvy)
                  ((hg_u_lip _ _).trans (mul_le_mul_of_nonneg_left hpr hδ_pos.le))))
                (norm_nonneg _) hlam0)
        _ ≤ lam * (μ_c' * ‖x₁ - x₂‖ + δ * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hy le_rfl) hlam0
        _ = (lam * μ_c' + lam * δ) * ‖x₁ - x₂‖ := by ring
        _ ≤ 1 * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right (by
            have : lam * μ_c' + lam * δ ≤ lam * (1 + η) * μ_c' + 6 * η := by
              have h1 : lam * δ ≤ lam * η * μ_c' := by
                calc lam * δ ≤ lam * η := mul_le_mul_of_nonneg_left hδ_le_η hlam0
                  _ ≤ lam * η * μ_c' := le_mul_of_one_le_right (mul_nonneg hlam0 hη_pos.le) hμ'_ge1
              linarith only [h1, hη_pos]
            linarith only [this, hκ_lt1]) (norm_nonneg _)
        _ = ‖x₁ - x₂‖ := one_mul _
  let Γ : S → S := fun ⟨v, hv⟩ =>
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x =>
        (D_s (v ((ψOf v hv).symm x)).1 + g_s ((ψOf v hv).symm x, v ((ψOf v hv).symm x)),
         D_u.symm ((v (ψOf v hv x)).2 - g_u (x, v x))))
      (hΓ_lip v hv).continuous 1 (hΓ_bound v hv),
     ⟨BoundedContinuousFunction.norm_le zero_le_one |>.mpr (hΓ_bound v hv), hΓ_lip v hv⟩⟩
  -- Contraction factor for `Γ` is `lam + δ * (1 + 2 * μ_c') < 1`!
  have hq0_lt : lam + δ * (1 + 2 * μ_c') < 1 := by
    have h2 : μ_c' ≤ 2 * μ_c := by
      dsimp [μ_c']; rw [div_le_iff₀ h1η_pos]
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ 1 - η) (by linarith : 0 ≤ 2 * μ_c)
      linarith
    have hδμ' : 2 * δ * μ_c' ≤ η := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two hδ_pos.le)
      linarith [hδ_c0_μ]
    linarith [hδ_c0_lam, hη_lt_lam]
  let q0_val : ℝ := lam + δ * (1 + 2 * μ_c')
  have hq0_nn : 0 ≤ q0_val := add_nonneg hlam0 (mul_nonneg hδ_pos.le (by linarith))
  let q₀ : ℝ≥0 := ⟨q0_val, hq0_nn⟩
  have hΓ_contr : ContractingWith q₀ Γ := ⟨hq0_lt, LipschitzWith.of_dist_le_mul fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ => by
    change dist (Γ ⟨v₁, hv₁⟩).1 (Γ ⟨v₂, hv₂⟩).1 ≤ q0_val * dist v₁ v₂
    have hC_nn : 0 ≤ q0_val * dist v₁ v₂ := mul_nonneg hq0_nn dist_nonneg
    refine (BoundedContinuousFunction.dist_le (f := (Γ ⟨v₁, hv₁⟩).1) (g := (Γ ⟨v₂, hv₂⟩).1) hC_nn).mpr fun x => ?_
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    refine max_le ?_ ?_
    · set y₁ := (ψOf v₁ hv₁).symm x; set y₂ := (ψOf v₂ hv₂).symm x
      have hy_dist : ‖y₁ - y₂‖ ≤ μ_c' * (δ * dist v₁ v₂) := by
        have h_lip_v1 : ∀ a b, ‖g_c (a, v₁ a) - g_c (b, v₁ b)‖ ≤ (2 * δ) * ‖a - b‖ := fun a b => by
          have hv1 : ‖v₁ a - v₁ b‖ ≤ ‖a - b‖ := by simpa [dist_eq_norm] using hv₁.2.dist_le_mul a b
          have hpr : ‖((a, v₁ a) : E_c × (E_s × E_u)) - (b, v₁ b)‖ ≤ ‖a - b‖ := by
            rw [Prod.norm_def]; exact max_le le_rfl hv1
          have h1 : ‖g_c (a, v₁ a) - g_c (b, v₁ b)‖ ≤ δ * ‖a - b‖ :=
            (hg_c_lip _ _).trans (mul_le_mul_of_nonneg_left hpr hδ_pos.le)
          exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (norm_nonneg (a - b)))
        have h_diff_v : ∀ a, ‖g_c (a, v₁ a) - g_c (a, v₂ a)‖ ≤ δ * dist v₁ v₂ := fun a => by
          have hva : ‖v₁ a - v₂ a‖ ≤ dist v₁ v₂ := by
            rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (f := v₁) (g := v₂) a
          have hpr : ‖((a, v₁ a) : E_c × (E_s × E_u)) - (a, v₂ a)‖ ≤ dist v₁ v₂ := by
            rw [Prod.norm_def]
            exact max_le (by change ‖a - a‖ ≤ _; rw [sub_self, norm_zero]; exact dist_nonneg) hva
          exact (hg_c_lip _ _).trans (mul_le_mul_of_nonneg_left hpr hδ_pos.le)
        have h := homeomorph_perturbation_symm_dist C hμ_pos.le h2δμ_lt
          hCinv (hψOf_eq v₁ hv₁) (hψOf_eq v₂ hv₂) h_lip_v1 h_diff_v x
        exact h.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hμ_pos.le h1η_pos (by linarith only [hδ_c0_μ, hη_pos]))
          (mul_nonneg hδ_pos.le dist_nonneg))
      have hv_diff : ‖v₁ y₁ - v₂ y₂‖ ≤ ‖y₁ - y₂‖ + dist v₁ v₂ := by
        calc ‖v₁ y₁ - v₂ y₂‖ = ‖(v₁ y₁ - v₁ y₂) + (v₁ y₂ - v₂ y₂)‖ := by congr 1; abel
          _ ≤ ‖v₁ y₁ - v₁ y₂‖ + ‖v₁ y₂ - v₂ y₂‖ := norm_add_le _ _
          _ ≤ ‖y₁ - y₂‖ + dist v₁ v₂ := add_le_add
              (by simpa [dist_eq_norm] using hv₁.2.dist_le_mul y₁ y₂)
              (by rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (f := v₁) (g := v₂) y₂)
      have hpr : ‖((y₁, v₁ y₁) : E_c × (E_s × E_u)) - (y₂, v₂ y₂)‖ ≤ ‖y₁ - y₂‖ + dist v₁ v₂ := by
        rw [Prod.norm_def]
        exact max_le (le_add_of_nonneg_right dist_nonneg) hv_diff
      change ‖(D_s (v₁ y₁).1 + g_s (y₁, v₁ y₁)) - (D_s (v₂ y₂).1 + g_s (y₂, v₂ y₂))‖ ≤ _
      have heq : (D_s (v₁ y₁).1 + g_s (y₁, v₁ y₁)) - (D_s (v₂ y₂).1 + g_s (y₂, v₂ y₂)) =
          D_s ((v₁ y₁).1 - (v₂ y₂).1) + (g_s (y₁, v₁ y₁) - g_s (y₂, v₂ y₂)) := by rw [map_sub]; abel
      rw [heq]
      calc ‖D_s ((v₁ y₁).1 - (v₂ y₂).1) + (g_s (y₁, v₁ y₁) - g_s (y₂, v₂ y₂))‖
          ≤ (lam + δ) * (‖y₁ - y₂‖ + dist v₁ v₂) := by
            have h1 := (D_s.le_opNorm ((v₁ y₁).1 - (v₂ y₂).1)).trans
              (mul_le_mul hDs ((norm_fst_le (v₁ y₁ - v₂ y₂)).trans hv_diff) (norm_nonneg _) hlam0)
            have h2 := (hg_s_lip _ _).trans (mul_le_mul_of_nonneg_left hpr hδ_pos.le)
            linarith [norm_add_le (D_s ((v₁ y₁).1 - (v₂ y₂).1)) (g_s (y₁, v₁ y₁) - g_s (y₂, v₂ y₂))]
        _ ≤ (lam + δ) * (μ_c' * δ * dist v₁ v₂ + dist v₁ v₂) :=
            mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hlam0 hδ_pos.le)
        _ = (lam + δ + (lam + δ) * μ_c' * δ) * dist v₁ v₂ := by ring
        _ ≤ (lam + δ * (1 + 2 * μ_c')) * dist v₁ v₂ :=
            mul_le_mul_of_nonneg_right (by
              have h1 : (lam + δ) * μ_c' * δ ≤ 2 * μ_c' * δ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hδ_pos.le
              linarith) dist_nonneg
    · set y₁ := ψOf v₁ hv₁ x; set y₂ := ψOf v₂ hv₂ x
      have hy_dist : ‖y₁ - y₂‖ ≤ δ * dist v₁ v₂ := by
        dsimp only [y₁, y₂]
        rw [hψOf_eq v₁ hv₁ x, hψOf_eq v₂ hv₂ x]
        have heq : (C x + g_c (x, v₁ x)) - (C x + g_c (x, v₂ x)) =
            g_c (x, v₁ x) - g_c (x, v₂ x) := by abel
        rw [heq]
        exact (hg_c_lip _ _).trans (mul_le_mul_of_nonneg_left (by
          have : ‖v₁ x - v₂ x‖ ≤ dist v₁ v₂ := by
            rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (f := v₁) (g := v₂) x
          simpa [Prod.norm_def] using this) hδ_pos.le)
      have hv_diff : ‖v₁ y₁ - v₂ y₂‖ ≤ (1 + δ) * dist v₁ v₂ := by
        calc ‖v₁ y₁ - v₂ y₂‖ = ‖(v₁ y₁ - v₁ y₂) + (v₁ y₂ - v₂ y₂)‖ := by congr 1; abel
          _ ≤ ‖y₁ - y₂‖ + dist v₁ v₂ := (norm_add_le _ _).trans (add_le_add
              (by simpa [dist_eq_norm] using hv₁.2.dist_le_mul y₁ y₂)
              (by rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (f := v₁) (g := v₂) y₂))
          _ ≤ (1 + δ) * dist v₁ v₂ := by linarith
      have hgu_diff : ‖g_u (x, v₁ x) - g_u (x, v₂ x)‖ ≤ δ * dist v₁ v₂ :=
        (hg_u_lip _ _).trans (mul_le_mul_of_nonneg_left (by
          have : ‖v₁ x - v₂ x‖ ≤ dist v₁ v₂ := by
            rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (f := v₁) (g := v₂) x
          simpa [Prod.norm_def] using this) hδ_pos.le)
      change ‖D_u.symm ((v₁ y₁).2 - g_u (x, v₁ x)) - D_u.symm ((v₂ y₂).2 - g_u (x, v₂ x))‖ ≤ _
      have heq : D_u.symm ((v₁ y₁).2 - g_u (x, v₁ x)) - D_u.symm ((v₂ y₂).2 - g_u (x, v₂ x)) =
          D_u.symm (((v₁ y₁).2 - (v₂ y₂).2) - (g_u (x, v₁ x) - g_u (x, v₂ x))) := by
        rw [← map_sub]; congr 1; abel
      rw [heq]
      calc ‖D_u.symm (((v₁ y₁).2 - (v₂ y₂).2) - (g_u (x, v₁ x) - g_u (x, v₂ x)))‖
          ≤ lam * ((1 + δ) * dist v₁ v₂ + δ * dist v₁ v₂) :=
            (D_u.symm.toContinuousLinearMap.le_opNorm _).trans
              (mul_le_mul hDu_inv
                ((norm_sub_le _ _).trans (add_le_add
                  ((norm_snd_le (v₁ y₁ - v₂ y₂)).trans hv_diff) hgu_diff))
                (norm_nonneg _) hlam0)
        _ = (lam + 2 * lam * δ) * dist v₁ v₂ := by ring
        _ ≤ (lam + δ * (1 + 2 * μ_c')) * dist v₁ v₂ :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hlam1, hμ'_ge1, hδ_pos]) dist_nonneg⟩
  -- Fixed point `u : S`
  let uS : S := hΓ_contr.fixedPoint Γ
  let u_bcf : Gspace := uS.1
  let u : E_c → E_s × E_u := u_bcf
  have hu_S : u_bcf ∈ S := uS.2
  have hu_fix_pt : Γ uS = uS := hΓ_contr.fixedPoint_isFixedPt
  let ψ : E_c ≃ₜ E_c := ψOf u_bcf hu_S
  have hψ_eq : ∀ x, ψ x = C x + g_c (x, u x) := hψOf_eq u_bcf hu_S
  have hu_bd : ∀ x, ‖u x‖ ≤ 1 := fun x => (u_bcf.norm_coe_le_norm x).trans hu_S.1
  have hu_lip : LipschitzWith 1 u := hu_S.2
  have hu_inv_s : ∀ x, (u (ψ x)).1 = D_s (u x).1 + g_s (x, u x) := fun x => by
    have h := congrArg (fun p : S => (p.1 (ψ x)).1) hu_fix_pt
    have h2 : D_s (u (ψ.symm (ψ x))).1 + g_s (ψ.symm (ψ x), u (ψ.symm (ψ x))) = (u (ψ x)).1 := h
    rw [ψ.symm_apply_apply] at h2
    exact h2.symm
  have hu_inv_u : ∀ x, (u (ψ x)).2 = D_u (u x).2 + g_u (x, u x) := fun x => by
    have h := congrArg (fun p : S => (p.1 x).2) hu_fix_pt
    have h2 : D_u.symm ((u (ψ x)).2 - g_u (x, u x)) = (u x).2 := h
    have h3 := congrArg D_u h2
    rw [D_u.apply_symm_apply] at h3
    calc (u (ψ x)).2 = ((u (ψ x)).2 - g_u (x, u x)) + g_u (x, u x) := (sub_add_cancel _ _).symm
      _ = D_u (u x).2 + g_u (x, u x) := by rw [h3]
  -- Obtain truncated derivative kernels `Φ_s, Φ_u` via standalone helper
  obtain ⟨Φ_s, hΦs_cdb, hDΦs_b, hΦs_exact, hΦs_norm1, hBs_unit_exact, hΦs_diff, hΦs_lip_ex⟩ :=
    exists_deriv_kernel_s C D_s hμ hlam0 hη_pos hη_lt14 hδ_pos r hr hCinv hDs
      (le_max_left C_ps C_pu) (le_max_left R_W R_WW) hMp_ge1 hRmax_ge1 hCps_ge1 hRW_ge1
      hδ_inv hδ_err hδ_c0_μ hκ_lt1
      hβW_cd hβW_Icc hβW_1 hβW_0 hβW_d hβW_vd
      hβps_cd hβps_Icc hβps_1 hβps_0
  obtain ⟨Φ_u, hΦu_cdb, hDΦu_b, hΦu_exact, hΦu_norm1, hΦu_diff, hΦu_lip_ex⟩ :=
    exists_deriv_kernel_u C D_u hμ hlam0 hlam1 hη_pos hη_lt1 hδ_pos r hr hC hCinv hDu_inv
      (le_max_right C_ps C_pu) (le_max_right R_W R_WW) hMp_ge1 hRmax_ge1 hCpu_ge1 hRWW_ge1
      hδ_inv hδ_err hδ_le_η hδ_c0_μ hκ_lt1
      hβWW_cd hβWW_Icc hβWW_1 hβWW_0 hβWW_d hβWW_vd
      hβpu_cd hβpu_Icc hβpu_1 hβpu_0
  obtain ⟨wstar, hwstar_cont, hwstar_bd, hfd_u, hdu_bd, hwstar_fix_s, hwstar_fix_u⟩ :=
    global_graph_c1 C D_s D_u hμ hlam0 hη_pos hη_lt14 hδ_pos r hr hCinv hδ_c0_μ hκ_lt1
      hgc hgs hgu hdg_b hg_c_lip hΦs_diff hΦu_diff hΦs_lip_ex hΦu_lip_ex hDΦs_b hDΦu_b
      hΦs_exact hΦu_exact hΦs_norm1 hΦu_norm1 hBs_unit_exact
      rfl Γ hΓ_contr uS hu_fix_pt ψOf hψOf_eq hψOf_fwd_lip hψOf_lip
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hu_cr : ContDiffBounded r u :=
    global_graph_bootstrap_cr C hμ hη_pos hη_lt1 hδ_pos hκ_pos hδ_c0_μ r hr hκ_gap hCinv
      hgc hgs hgu hdg_b hψ_eq (hψOf_fwd_lip u_bcf hu_S) (hψOf_lip u_bcf hu_S)
      hu_bd hdu_bd hΦs_cdb hΦu_cdb hDΦs_b hDΦu_b hwstar_cont hwstar_bd
      hfd_u hwstar_fix_s hwstar_fix_u
  obtain ⟨huniq_two, huniq_back⟩ :=
    global_graph_orbit_uniqueness C D_s D_u hlam0 hlam1 hδ_pos hδ_c0_lam hDs hDu_inv
      hg_c_lip hg_s_lip hg_u_lip hψ_eq hu_bd hu_lip hu_inv_s hu_inv_u
  exact ⟨u, hu_cr, hu_bd, hdu_bd, fun x => by rw [← hψ_eq]; exact hu_inv_s x,
    fun x => by rw [← hψ_eq]; exact hu_inv_u x, huniq_two, huniq_back⟩

end Passage24.Proof
