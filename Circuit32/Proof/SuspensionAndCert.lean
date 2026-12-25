module

public import Circuit32.Proof.OrbitsAndUniqueness
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiffMap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Torus suspension and certificate for `Circuit32.theorem_3_2`

Layer 4 of the proof of Theorem 3.2:
1. Smooth monotone transition function `ramp` built from `Real.expNegInvGlue`.
2. Circuit return map `Ψ`, inverse `Ψ_inv`, and `C¹` `1`-periodic return time `T_ret ≥ T_min > 0`.
3. Exact return characterization and global flow invariance of `suspension c H_star`.
4. Two-stage `C¹` embedded mapping-torus parametrization `F : ℝ × ℝ → M` proving
   `torus c V (suspension c H_star)`.
5. `certificate c d V b H_star` and assembly of `Circuit32.theorem_3_2`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped Manifold

namespace Circuit32.Proof

/-! ### Smooth monotone transition function `ramp` -/

/-- Smooth monotone transition `0 → 1` on `[0, 1]` built from `expNegInvGlue`. -/
def ramp (t : ℝ) : ℝ :=
  expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1 - t))

lemma ramp_den_pos (t : ℝ) : 0 < expNegInvGlue t + expNegInvGlue (1 - t) := by
  by_cases ht : t ≤ 0
  · have h1 : 0 < expNegInvGlue (1 - t) := expNegInvGlue.pos_of_pos (by linarith)
    linarith [expNegInvGlue.nonneg t]
  · push Not at ht
    have h1 : 0 < expNegInvGlue t := expNegInvGlue.pos_of_pos ht
    linarith [expNegInvGlue.nonneg (1 - t)]

lemma ramp_contDiff : ContDiff ℝ 1 ramp :=
  (expNegInvGlue.contDiff (n := (1 : ℕ∞))).div
    ((expNegInvGlue.contDiff (n := (1 : ℕ∞))).add
      ((expNegInvGlue.contDiff (n := (1 : ℕ∞))).comp (contDiff_const.sub contDiff_id)))
    (fun t => (ramp_den_pos t).ne')

lemma ramp_of_nonpos {t : ℝ} (ht : t ≤ 0) : ramp t = 0 := by
  simp [ramp, expNegInvGlue.zero_of_nonpos ht]

lemma ramp_of_one_le {t : ℝ} (ht : 1 ≤ t) : ramp t = 1 := by
  have h0 : expNegInvGlue (1 - t) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  have hpos : 0 < expNegInvGlue t := expNegInvGlue.pos_of_pos (by linarith)
  simp [ramp, h0, hpos.ne']

lemma ramp_mem_Icc (t : ℝ) : ramp t ∈ Icc (0 : ℝ) 1 := by
  have ha := expNegInvGlue.nonneg t
  have hb := expNegInvGlue.nonneg (1 - t)
  have hd := ramp_den_pos t
  exact ⟨div_nonneg ha hd.le, (div_le_one hd).mpr (by linarith)⟩

lemma ramp_monotone : Monotone ramp := by
  intro t₁ t₂ hle
  have h1 := expNegInvGlue.monotone hle
  have h2 := expNegInvGlue.monotone (show 1 - t₂ ≤ 1 - t₁ by linarith)
  have ha₁ := expNegInvGlue.nonneg t₁
  have hb₂ := expNegInvGlue.nonneg (1 - t₂)
  dsimp only [ramp]
  rw [div_le_div_iff₀ (ramp_den_pos t₁) (ramp_den_pos t₂)]
  nlinarith

lemma ramp_deriv_nonneg (t : ℝ) : 0 ≤ deriv ramp t :=
  ramp_monotone.deriv_nonneg

/-! ### Circuit return map `Ψ`, inverse `Ψ_inv`, and return time `T_ret` -/

variable {n : ℕ} [NeZero n] {S U M V : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [T2Space M] [ChartedSpace V M]
  {c : Circuit n S U M} {d : Mixed n S U} {b : Bounds}

/-- Iterated angular map along the circuit starting at section `0`. -/
def φ_circ (h3 : estimates d b) (hb : b.tests) : ℕ → ℝ → ℝ
  | 0, θ => θ
  | k + 1, θ => Θ_of h3 hb (H_star h3 hb) (H_star_admissible h3 hb) (Fin.ofNat n k)
      (φ_circ h3 hb k θ)

/-- Full-circuit angular return map on section `0`. -/
def Ψ_map (h3 : estimates d b) (hb : b.tests) : ℝ → ℝ := φ_circ h3 hb n

/-- Full-circuit return time on section `0`. -/
def T_ret (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, τ_leg h2 h3 hb (Fin.ofNat n k) (φ_circ h3 hb k θ)

lemma deriv_H_star_mem_SlopeSpace (h3 : estimates d b) (hb : b.tests) :
    ∃ V : SlopeSpace n S U b.p, ∀ j θ, V.val j θ = deriv (H_star h3 hb j) θ := by
  set Hs := H_star h3 hb
  set hHs := H_star_admissible h3 hb
  have hC1 := H_star_contDiff h3 hb
  have hper : ∀ j θ, deriv (Hs j) (θ + 1) = deriv (Hs j) θ := fun j θ => by
    have heq : (fun t => Hs j (t + 1)) = Hs j := funext fun t => admissible_per hHs j t
    have hd_s : HasDerivAt (Hs j) (deriv (Hs j) (θ + 1)) (θ + 1) :=
      (((hC1 j).1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)) (θ + 1)).hasDerivAt
    have hd_t : HasDerivAt (fun t : ℝ => t + 1) 1 θ := (hasDerivAt_id θ).add_const 1
    have h1 := hd_s.scomp θ hd_t
    change HasDerivAt (fun t => Hs j (t + 1)) ((1 : ℝ) • deriv (Hs j) (θ + 1)) θ at h1
    rw [one_smul, heq] at h1
    exact h1.deriv.symm
  refine ⟨toSlope (fun j θ => deriv (Hs j) θ)
    (fun j => (hC1 j).1.continuous_deriv (by norm_num))
    hper (fun j θ => (hC1 j).2 θ), fun j θ => toSlope_apply _ _ _ _ j θ⟩

lemma φ_circ_props (h3 : estimates d b) (hb : b.tests) (k : ℕ) :
    ContDiff ℝ 1 (φ_circ h3 hb k) ∧
      (∀ θ, φ_circ h3 hb k (θ + 1) = φ_circ h3 hb k θ + 1) ∧
      (∀ θ, b.m ^ k ≤ deriv (φ_circ h3 hb k) θ) ∧
      StrictMono (φ_circ h3 hb k) ∧
      Function.Bijective (φ_circ h3 hb k) := by
  obtain ⟨V, hV⟩ := deriv_H_star_mem_SlopeSpace h3 hb
  set Hs := H_star h3 hb
  set hHs := H_star_admissible h3 hb
  have hC1 : ∀ j, ContDiff ℝ 1 (Hs j) := fun j => (H_star_contDiff h3 hb j).1
  have hΘ_c1 : ∀ j, ContDiff ℝ 1 (Θ_of h3 hb Hs hHs j) := fun j => by
    refine contDiff_one_iff_deriv.mpr
      ⟨fun θ => (Θ_of_hasDerivAt h3 hb hHs hC1 V hV j θ).differentiableAt, ?_⟩
    have : deriv (Θ_of h3 hb Hs hHs j) = lam_at h3 hb Hs hHs V j :=
      funext fun θ => (Θ_of_hasDerivAt h3 hb hHs hC1 V hV j θ).deriv
    rw [this]; exact lam_at_continuous h3 hb hHs V j
  induction k with
  | zero =>
    refine ⟨contDiff_id, fun θ => rfl, fun θ => by simp [φ_circ], strictMono_id,
      Function.bijective_id⟩
  | succ m ih =>
    obtain ⟨hc1, hper, hder, hmono, hbij⟩ := ih
    refine ⟨(hΘ_c1 _).comp hc1,
      fun θ => by simp [φ_circ, hper θ, Θ_of_add_one h3 hb hHs],
      fun θ => ?_,
      (Θ_of_strictMono h3 hb hHs _).comp hmono,
      (Θ_of_bijective h3 hb hHs _).comp hbij⟩
    have hd1 := Θ_of_hasDerivAt h3 hb hHs hC1 V hV (Fin.ofNat n m) (φ_circ h3 hb m θ)
    have hd2 := (hc1.differentiable (by norm_num) θ).hasDerivAt
    have hcomp := hd1.comp θ hd2
    change b.m ^ (m + 1) ≤ deriv (Θ_of h3 hb Hs hHs (Fin.ofNat n m) ∘ φ_circ h3 hb m) θ
    rw [hcomp.deriv, pow_succ']
    exact mul_le_mul (lam_at_bounds h3 hb hHs V _ _).1 (hder θ)
      (pow_nonneg (bounds_m_pos h3 hb).le m) (lam_at_pos h3 hb hHs V _ _).le

lemma Ψ_map_props (h3 : estimates d b) (hb : b.tests) :
    ContDiff ℝ 1 (Ψ_map h3 hb) ∧
      (∀ θ, Ψ_map h3 hb (θ + 1) = Ψ_map h3 hb θ + 1) ∧
      (∀ θ, 0 < deriv (Ψ_map h3 hb) θ) ∧
      Function.Bijective (Ψ_map h3 hb) := by
  obtain ⟨hc1, hper, hder, _, hbij⟩ := φ_circ_props h3 hb n
  exact ⟨hc1, hper, fun θ => lt_of_lt_of_le (pow_pos (bounds_m_pos h3 hb) n) (hder θ), hbij⟩

/-- Inverse of the full-circuit angular return map `Ψ_map`. -/
def Ψ_inv (h3 : estimates d b) (hb : b.tests) : ℝ → ℝ :=
  Function.surjInv (Ψ_map_props h3 hb).2.2.2.surjective

lemma Ψ_map_Ψ_inv (h3 : estimates d b) (hb : b.tests) (θ : ℝ) :
    Ψ_map h3 hb (Ψ_inv h3 hb θ) = θ :=
  Function.surjInv_eq (Ψ_map_props h3 hb).2.2.2.surjective θ

lemma Ψ_inv_Ψ_map (h3 : estimates d b) (hb : b.tests) (θ : ℝ) :
    Ψ_inv h3 hb (Ψ_map h3 hb θ) = θ :=
  (Ψ_map_props h3 hb).2.2.2.injective (Ψ_map_Ψ_inv h3 hb _)

lemma Ψ_inv_add_one (h3 : estimates d b) (hb : b.tests) (θ : ℝ) :
    Ψ_inv h3 hb (θ + 1) = Ψ_inv h3 hb θ + 1 :=
  (Ψ_map_props h3 hb).2.2.2.injective <| by
    rw [Ψ_map_Ψ_inv, (Ψ_map_props h3 hb).2.1, Ψ_map_Ψ_inv]

lemma Ψ_inv_add_int (h3 : estimates d b) (hb : b.tests) (θ : ℝ) (k : ℤ) :
    Ψ_inv h3 hb (θ + (k : ℝ)) = Ψ_inv h3 hb θ + (k : ℝ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have ih' : Ψ_inv h3 hb (θ + (m : ℝ)) = Ψ_inv h3 hb θ + (m : ℝ) := by simpa using ih
    push_cast
    rw [show θ + ((m : ℝ) + 1) = (θ + (m : ℝ)) + 1 by ring, Ψ_inv_add_one h3 hb, ih']; ring
  | pred m ih =>
    have hstep := Ψ_inv_add_one h3 hb (θ + (-(m : ℝ) - 1))
    have ih' : Ψ_inv h3 hb (θ + -(m : ℝ)) = Ψ_inv h3 hb θ + -(m : ℝ) := by simpa using ih
    rw [show (θ + (-(m : ℝ) - 1)) + 1 = θ + -(m : ℝ) by ring] at hstep
    push_cast; linarith

lemma Ψ_map_add_int (h3 : estimates d b) (hb : b.tests) (θ : ℝ) (k : ℤ) :
    Ψ_map h3 hb (θ + (k : ℝ)) = Ψ_map h3 hb θ + (k : ℝ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have ih' : Ψ_map h3 hb (θ + (m : ℝ)) = Ψ_map h3 hb θ + (m : ℝ) := by simpa using ih
    push_cast
    rw [show θ + ((m : ℝ) + 1) = (θ + (m : ℝ)) + 1 by ring, (Ψ_map_props h3 hb).2.1, ih']; ring
  | pred m ih =>
    have hstep := (Ψ_map_props h3 hb).2.1 (θ + (-(m : ℝ) - 1))
    have ih' : Ψ_map h3 hb (θ + -(m : ℝ)) = Ψ_map h3 hb θ + -(m : ℝ) := by simpa using ih
    rw [show (θ + (-(m : ℝ) - 1)) + 1 = θ + -(m : ℝ) by ring] at hstep
    push_cast; linarith

lemma Ψ_inv_strictMono (h3 : estimates d b) (hb : b.tests) : StrictMono (Ψ_inv h3 hb) := by
  obtain ⟨_, _, _, hmono, _⟩ := φ_circ_props h3 hb n
  intro a b' hab
  by_contra hle; push_neg at hle
  have := hmono.monotone hle
  change Ψ_map h3 hb (Ψ_inv h3 hb b') ≤ Ψ_map h3 hb (Ψ_inv h3 hb a) at this
  rw [Ψ_map_Ψ_inv, Ψ_map_Ψ_inv] at this; linarith

lemma Ψ_inv_continuous (h3 : estimates d b) (hb : b.tests) : Continuous (Ψ_inv h3 hb) := by
  have hm := pow_pos (bounds_m_pos h3 hb) n
  have hlip : ∀ θ₁ θ₂, |Ψ_inv h3 hb θ₁ - Ψ_inv h3 hb θ₂| ≤ (b.m ^ n)⁻¹ * |θ₁ - θ₂| := by
    intro θ₁ θ₂
    obtain ⟨hc1, _, hder, _, _⟩ := φ_circ_props h3 hb n
    have hlow : ∀ x y, x ≤ y → b.m ^ n * (y - x) ≤ Ψ_map h3 hb y - Ψ_map h3 hb x := by
      intro x y hxy
      have hm' : Monotone (fun t => Ψ_map h3 hb t - b.m ^ n * t) :=
        monotone_of_deriv_nonneg
          (fun t => (hc1.differentiable (by norm_num) t).sub (differentiableAt_id.const_mul _))
          fun t => by
            have hd : HasDerivAt (fun s => Ψ_map h3 hb s - b.m ^ n * s)
                (deriv (Ψ_map h3 hb) t - b.m ^ n) t :=
              (hc1.differentiable (by norm_num) t).hasDerivAt.sub
                (((hasDerivAt_id t).const_mul _).congr_deriv (mul_one _))
            have hdt : b.m ^ n ≤ deriv (Ψ_map h3 hb) t := hder t
            rw [hd.deriv]; linarith
      linarith [hm' hxy]
    rcases le_total θ₁ θ₂ with hle | hle
    · have h1 := hlow _ _ ((Ψ_inv_strictMono h3 hb).monotone hle)
      rw [Ψ_map_Ψ_inv, Ψ_map_Ψ_inv] at h1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((Ψ_inv_strictMono h3 hb).monotone hle)),
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      calc Ψ_inv h3 hb θ₂ - Ψ_inv h3 hb θ₁
          = (b.m ^ n)⁻¹ * (b.m ^ n * (Ψ_inv h3 hb θ₂ - Ψ_inv h3 hb θ₁)) := by field_simp [hm.ne']
        _ ≤ (b.m ^ n)⁻¹ * (θ₂ - θ₁) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm.le)
    · have h1 := hlow _ _ ((Ψ_inv_strictMono h3 hb).monotone hle)
      rw [Ψ_map_Ψ_inv, Ψ_map_Ψ_inv] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr ((Ψ_inv_strictMono h3 hb).monotone hle)),
          abs_of_nonneg (sub_nonneg.mpr hle)]
      calc Ψ_inv h3 hb θ₁ - Ψ_inv h3 hb θ₂
          = (b.m ^ n)⁻¹ * (b.m ^ n * (Ψ_inv h3 hb θ₁ - Ψ_inv h3 hb θ₂)) := by field_simp [hm.ne']
        _ ≤ (b.m ^ n)⁻¹ * (θ₁ - θ₂) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm.le)
  exact (LipschitzWith.of_dist_le_mul (K := ⟨(b.m ^ n)⁻¹, inv_nonneg.mpr hm.le⟩) fun a b' => by
    change dist (Ψ_inv h3 hb a) (Ψ_inv h3 hb b') ≤ (b.m ^ n)⁻¹ * dist a b'
    rw [Real.dist_eq, Real.dist_eq]; exact hlip a b').continuous

lemma Ψ_inv_props (h3 : estimates d b) (hb : b.tests) :
    ContDiff ℝ 1 (Ψ_inv h3 hb) ∧ ∀ θ, 0 < deriv (Ψ_inv h3 hb) θ := by
  obtain ⟨hΨ_c1, _, hΨ_der, _⟩ := Ψ_map_props h3 hb
  have hhd : ∀ θ, HasDerivAt (Ψ_inv h3 hb) (deriv (Ψ_map h3 hb) (Ψ_inv h3 hb θ))⁻¹ θ := fun θ =>
    ((hΨ_c1.differentiable (by norm_num) (Ψ_inv h3 hb θ)).hasDerivAt).of_local_left_inverse
      (Ψ_inv_continuous h3 hb).continuousAt (hΨ_der _).ne'
      (Eventually.of_forall fun φ => Ψ_map_Ψ_inv h3 hb φ)
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun θ => (hhd θ).differentiableAt, ?_⟩, fun θ => ?_⟩
  · have : deriv (Ψ_inv h3 hb) = fun θ => (deriv (Ψ_map h3 hb) (Ψ_inv h3 hb θ))⁻¹ :=
      funext fun θ => (hhd θ).deriv
    rw [this]
    exact ((hΨ_c1.continuous_deriv (by norm_num)).comp (Ψ_inv_continuous h3 hb)).inv₀
      (fun θ => (hΨ_der _).ne')
  · rw [(hhd θ).deriv]; exact inv_pos.mpr (hΨ_der _)

lemma T_ret_props (hf : isFlow c V) (hs : sections c V) (h1 : firstHits c)
    (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) :
    ContDiff ℝ 1 (T_ret h2 h3 hb) ∧
      (∀ θ, T_ret h2 h3 hb (θ + 1) = T_ret h2 h3 hb θ) ∧
      (∃ T_min > 0, ∀ θ, T_min ≤ T_ret h2 h3 hb θ) ∧
      (∀ θ, first c 0 (c.chart 0 (θ, H_star h3 hb 0 θ)) (T_ret h2 h3 hb θ) ∧
        c.flow (T_ret h2 h3 hb θ) (c.chart 0 (θ, H_star h3 hb 0 θ)) =
          c.chart 0 (Ψ_map h3 hb θ, H_star h3 hb 0 (Ψ_map h3 hb θ))) := by
  set Hs := H_star h3 hb
  have hc1 : ContDiff ℝ 1 (T_ret h2 h3 hb) := by
    unfold T_ret
    exact ContDiff.sum fun k _ =>
      (τ_leg_contDiff h1 h2 h3 hb (Fin.ofNat n k)).comp (φ_circ_props h3 hb k).1
  have hper : ∀ θ, T_ret h2 h3 hb (θ + 1) = T_ret h2 h3 hb θ := fun θ => by
    unfold T_ret
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(φ_circ_props h3 hb k).2.1 θ, τ_leg_add_one hs h2 h3 hb]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := τ_leg_exists_min hs h1 h2 h3 hb
  have hmin : ∃ T_min > 0, ∀ θ, T_min ≤ T_ret h2 h3 hb θ := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
    refine ⟨(n : ℝ) * δ₀, mul_pos hn_pos hδ₀_pos, fun θ => ?_⟩
    unfold T_ret
    calc (n : ℝ) * δ₀ = ∑ _k ∈ Finset.range n, δ₀ := by simp
      _ ≤ ∑ k ∈ Finset.range n, τ_leg h2 h3 hb (Fin.ofNat n k) (φ_circ h3 hb k θ) :=
          Finset.sum_le_sum fun k _ => hδ₀_le _ _
  have hret : ∀ θ, first c 0 (c.chart 0 (θ, Hs 0 θ)) (T_ret h2 h3 hb θ) ∧
      c.flow (T_ret h2 h3 hb θ) (c.chart 0 (θ, Hs 0 θ)) =
        c.chart 0 (Ψ_map h3 hb θ, Hs 0 (Ψ_map h3 hb θ)) := by
    intro θ
    let x_seq : ℕ → Point S U := fun k => (φ_circ h3 hb k θ, Hs (Fin.ofNat n k) (φ_circ h3 hb k θ))
    let t_seq : ℕ → ℝ := fun k => τ_leg h2 h3 hb (Fin.ofNat n k) (φ_circ h3 hb k θ)
    have hlegs : ∀ k < n, leg c ((0 : Fin n) + Fin.ofNat n k) (x_seq k) (x_seq (k + 1)) (t_seq k) := by
      intro k _
      have hspec := τ_leg_spec h2 h3 hb (Fin.ofNat n k) (φ_circ h3 hb k θ)
      have hmod : Fin.ofNat n k + 1 = Fin.ofNat n (k + 1) := by
        simpa using (fin_add_ofNat_mod (0 : Fin n) k).symm
      dsimp only [x_seq, t_seq, φ_circ]
      rw [zero_add]
      rw [hmod] at hspec
      exact hspec
    have hfirst := h1.2 0 x_seq t_seq hlegs
    have hsum := flow_sum_legs hf hlegs
    have hx0 : x_seq 0 = (θ, Hs 0 θ) := by simp [x_seq, φ_circ, Fin.ofNat]
    have hxn : x_seq n = (Ψ_map h3 hb θ, Hs 0 (Ψ_map h3 hb θ)) := by
      simp [x_seq, Ψ_map, Fin.ofNat]
    have hfin0 : (0 : Fin n) + Fin.ofNat n n = 0 := fin_add_ofNat_n 0
    exact ⟨by simpa [hx0, T_ret, t_seq] using hfirst,
           by simpa [hx0, hxn, hfin0, T_ret, t_seq] using hsum.2⟩
  exact ⟨hc1, hper, hmin, hret⟩

lemma T_ret_add_int (hf : isFlow c V) (hs : sections c V) (h1 : firstHits c)
    (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) (θ : ℝ) (k : ℤ) :
    T_ret h2 h3 hb (θ + (k : ℝ)) = T_ret h2 h3 hb θ := by
  have hper := (T_ret_props hf hs h1 h2 h3 hb).2.1
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have ih' : T_ret h2 h3 hb (θ + (m : ℝ)) = T_ret h2 h3 hb θ := by simpa using ih
    push_cast
    rw [show θ + ((m : ℝ) + 1) = (θ + (m : ℝ)) + 1 by ring, hper, ih']
  | pred m ih =>
    have hstep := hper (θ + (-(m : ℝ) - 1))
    have ih' : T_ret h2 h3 hb (θ + -(m : ℝ)) = T_ret h2 h3 hb θ := by simpa using ih
    rw [show (θ + (-(m : ℝ) - 1)) + 1 = θ + -(m : ℝ) by ring] at hstep
    push_cast; exact hstep.symm.trans ih'

/-! ### Return characterization and global flow invariance of `suspension c H_star` -/

lemma suspension_eq_ret (hf : isFlow c V) (h1 : firstHits c) (h2 : coverage c d)
    (h3 : estimates d b) (hb : b.tests) :
    suspension c (H_star h3 hb) =
      {x | ∃ θ t, t ∈ Icc 0 (T_ret h2 h3 hb θ) ∧
        x = c.flow t (c.chart 0 (θ, H_star h3 hb 0 θ))} := by
  set Hs := H_star h3 hb
  set hHs := H_star_admissible h3 hb
  ext x; constructor
  · rintro ⟨j, θ, φ, t, u, hleg, hu, rfl⟩
    have ht_eq : t = τ_leg h2 h3 hb j θ := τ_leg_unique h2 h3 hb hleg
    subst ht_eq
    set m : ℕ := j.val
    have hm_lt : m < n := j.isLt
    let φ_back : ℕ → ℝ := Nat.rec θ fun r ψ =>
      Θ_inv h3 hb Hs hHs (Fin.ofNat n (m - 1 - r)) ψ
    let φ_seq : ℕ → ℝ := fun k => φ_circ h3 hb k (φ_back m)
    have hback_eq : ∀ k ≤ m, φ_seq (m - k) = φ_back k := by
      intro k hk
      induction hd : m - k generalizing k with
      | zero =>
        have hkm : k = m := by omega
        subst hkm; simp [φ_seq, φ_circ]
      | succ r ih =>
        have hd1 : m - (k + 1) = r := by omega
        have hstep := ih (k + 1) (by omega) hd1
        have hsub1 : m - 1 - k = r := by omega
        change Θ_of h3 hb Hs hHs (Fin.ofNat n r) (φ_seq r) = φ_back k
        rw [hstep]
        change Θ_of h3 hb Hs hHs (Fin.ofNat n r)
          (Θ_inv h3 hb Hs hHs (Fin.ofNat n (m - 1 - k)) (φ_back k)) = φ_back k
        rw [hsub1, Θ_of_Θ_inv]
    have hφ_m : φ_seq m = θ := by
      have := hback_eq 0 (Nat.zero_le m); simpa [φ_back] using this
    let x_seq : ℕ → Point S U := fun k => (φ_seq k, Hs (Fin.ofNat n k) (φ_seq k))
    let t_seq : ℕ → ℝ := fun k => τ_leg h2 h3 hb (Fin.ofNat n k) (φ_seq k)
    have hlegs : ∀ k < n, leg c ((0 : Fin n) + Fin.ofNat n k) (x_seq k) (x_seq (k + 1)) (t_seq k) := by
      intro k _
      have hspec := τ_leg_spec h2 h3 hb (Fin.ofNat n k) (φ_seq k)
      have hmod : Fin.ofNat n k + 1 = Fin.ofNat n (k + 1) := by
        simpa using (fin_add_ofNat_mod (0 : Fin n) k).symm
      dsimp only [x_seq, t_seq]
      rw [zero_add]
      change leg c (Fin.ofNat n k) (φ_seq k, Hs (Fin.ofNat n k) (φ_seq k))
        (Θ_of h3 hb Hs hHs (Fin.ofNat n k) (φ_seq k),
          Hs (Fin.ofNat n (k + 1)) (Θ_of h3 hb Hs hHs (Fin.ofNat n k) (φ_seq k)))
        (τ_leg h2 h3 hb (Fin.ofNat n k) (φ_seq k))
      rw [← hmod]
      exact hspec
    have hsum_m := flow_sum_legs hf (fun k hk => hlegs k (lt_trans hk hm_lt))
    set S_m : ℝ := ∑ k ∈ Finset.range m, t_seq k
    have hxm : c.chart ((0 : Fin n) + Fin.ofNat n m) (x_seq m) = c.chart j (θ, Hs j θ) := by
      have hj : Fin.ofNat n m = j := by ext; simp [m, Nat.mod_eq_of_lt hm_lt]
      rw [zero_add, hj]; dsimp only [x_seq]; rw [hj, hφ_m]
    have htm : t_seq m = τ_leg h2 h3 hb j θ := by
      have hj : Fin.ofNat n m = j := by ext; simp [m, Nat.mod_eq_of_lt hm_lt]
      dsimp only [t_seq]; rw [hj, hφ_m]
    have hdom_u : (u, c.flow S_m (c.chart 0 (x_seq 0))) ∈ c.dom := by
      rw [hsum_m.2, hxm]
      exact (hf.2.2.1 _).2.2.out (hf.2.2.1 _).1 hleg.2.2.1.2.1 hu
    have hcoc := hf.2.2.2 S_m (c.chart 0 (x_seq 0)) hsum_m.1 u
    have hS_m_nn : 0 ≤ S_m := Finset.sum_nonneg fun k _ => (τ_leg_pos h2 h3 hb _ _).le
    have hS_hi : S_m + u ≤ T_ret h2 h3 hb (φ_back m) := by
      calc S_m + u ≤ S_m + t_seq m := by linarith [hu.2, htm]
        _ = ∑ k ∈ Finset.range (m + 1), t_seq k := (Finset.sum_range_succ _ _).symm
        _ ≤ ∑ k ∈ Finset.range n, t_seq k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hm_lt))
              fun k _ _ => (τ_leg_pos h2 h3 hb _ _).le
        _ = T_ret h2 h3 hb (φ_back m) := rfl
    refine ⟨φ_back m, S_m + u, ⟨by linarith [hu.1], hS_hi⟩, ?_⟩
    have hx0 : x_seq 0 = (φ_back m, Hs 0 (φ_back m)) := by simp [x_seq, φ_seq, φ_circ, Fin.ofNat]
    rw [← hx0, ← hcoc.2 (hcoc.1.mp hdom_u), hsum_m.2, hxm]
  · rintro ⟨θ, t, ht, rfl⟩
    let x_seq : ℕ → Point S U := fun k => (φ_circ h3 hb k θ, Hs (Fin.ofNat n k) (φ_circ h3 hb k θ))
    let t_seq : ℕ → ℝ := fun k => τ_leg h2 h3 hb (Fin.ofNat n k) (φ_circ h3 hb k θ)
    have hlegs : ∀ k < n, leg c ((0 : Fin n) + Fin.ofNat n k) (x_seq k) (x_seq (k + 1)) (t_seq k) := by
      intro k _
      have hspec := τ_leg_spec h2 h3 hb (Fin.ofNat n k) (φ_circ h3 hb k θ)
      have hmod : Fin.ofNat n k + 1 = Fin.ofNat n (k + 1) := by
        simpa using (fin_add_ofNat_mod (0 : Fin n) k).symm
      dsimp only [x_seq, t_seq, φ_circ]
      rw [zero_add]
      rw [hmod] at hspec
      exact hspec
    have hx0 : x_seq 0 = (θ, Hs 0 θ) := by simp [x_seq, φ_circ, Fin.ofNat]
    by_cases hfull : t = T_ret h2 h3 hb θ
    · have hsum_n := flow_sum_legs hf hlegs
      rw [hfull]
      change c.flow (∑ k ∈ Finset.range n, t_seq k) (c.chart 0 (θ, Hs 0 θ)) ∈ _
      rw [← hx0, hsum_n.2, fin_add_ofNat_n]
      have hleg0 := τ_leg_spec h2 h3 hb 0 (x_seq n).1
      have hxn_eq : x_seq n = ((x_seq n).1, Hs 0 (x_seq n).1) :=
        Prod.ext rfl (by dsimp only [x_seq]; rw [show Fin.ofNat n n = 0 by ext; simp [Fin.ofNat]])
      exact ⟨0, (x_seq n).1, _, _, 0, hleg0, ⟨le_rfl, hleg0.2.2.1.1.le⟩,
        by rw [hxn_eq]; exact (hf.2.2.1 _).2.1.symm⟩
    · have hlt : t < ∑ k ∈ Finset.range n, t_seq k := lt_of_le_of_ne ht.2 hfull
      classical
      let P : ℕ → Prop := fun m => t < ∑ k ∈ Finset.range m, t_seq k
      have hPex : ∃ m, P m := ⟨n, hlt⟩
      let m₀ := Nat.find hPex
      have hm₀ : t < ∑ k ∈ Finset.range m₀, t_seq k := Nat.find_spec hPex
      have hm₀_le : m₀ ≤ n := Nat.find_min' hPex hlt
      cases hm : m₀ with
      | zero => rw [hm] at hm₀; simp at hm₀; linarith [ht.1]
      | succ m =>
        rw [hm] at hm₀ hm₀_le
        have hm_lt : m < n := by omega
        have hprev : ∑ k ∈ Finset.range m, t_seq k ≤ t :=
          not_lt.mp (Nat.find_min hPex (by rw [show Nat.find hPex = m₀ from rfl, hm]; omega))
        rw [Finset.sum_range_succ] at hm₀
        have hsum_m := flow_sum_legs hf (fun k hk => hlegs k (lt_trans hk hm_lt))
        have hleg_m := hlegs m hm_lt
        set S_m : ℝ := ∑ k ∈ Finset.range m, t_seq k
        have hdom_u : (t - S_m, c.flow S_m (c.chart 0 (x_seq 0))) ∈ c.dom := by
          rw [hsum_m.2]
          exact (hf.2.2.1 _).2.2.out (hf.2.2.1 _).1 hleg_m.2.2.1.2.1 ⟨by linarith, by linarith⟩
        have hcoc := hf.2.2.2 S_m (c.chart 0 (x_seq 0)) hsum_m.1 (t - S_m)
        have hmod : (0 : Fin n) + Fin.ofNat n m = Fin.ofNat n m := zero_add _
        have hmod' : Fin.ofNat n m + 1 = Fin.ofNat n (m + 1) := by
          simpa using (fin_add_ofNat_mod (0 : Fin n) m).symm
        refine ⟨Fin.ofNat n m, φ_circ h3 hb m θ, φ_circ h3 hb (m + 1) θ, t_seq m, t - S_m,
          by
            rw [hmod] at hleg_m
            change leg c (Fin.ofNat n m)
              (φ_circ h3 hb m θ, Hs (Fin.ofNat n m) (φ_circ h3 hb m θ))
              (φ_circ h3 hb (m + 1) θ, Hs (Fin.ofNat n m + 1) (φ_circ h3 hb (m + 1) θ))
              (t_seq m)
            rw [hmod']; exact hleg_m, ⟨by linarith, by linarith⟩, ?_⟩
        rw [← hx0, show t = S_m + (t - S_m) by ring,
            ← hcoc.2 (hcoc.1.mp hdom_u), hsum_m.2]
        simp [x_seq, hmod]

/-- Every point of `c.chart 0 (θ, H_star 0 θ)` generates a global flow orbit contained in
`suspension c H_star`. -/
lemma exists_complete_orbit_on_susp (hf : isFlow c V) (hs : sections c V) (h1 : firstHits c)
    (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) (θ : ℝ) :
    ∃ γ : ℝ → M, complete c γ ∧ γ 0 = c.chart 0 (θ, H_star h3 hb 0 θ) ∧
      ∀ s, γ s ∈ suspension c (H_star h3 hb) := by
  set Hs := H_star h3 hb
  obtain ⟨_, _, ⟨T_min, hT_min_pos, hT_min_le⟩, hret⟩ := T_ret_props hf hs h1 h2 h3 hb
  let ψ : ℤ → ℝ := fun j => Int.casesOn j
    (fun k => (Ψ_map h3 hb)^[k] θ)
    (fun k => (Ψ_inv h3 hb)^[k + 1] θ)
  have hψ_succ : ∀ j : ℤ, ψ (j + 1) = Ψ_map h3 hb (ψ j) := by
    intro j; cases j with
    | ofNat k =>
      change (Ψ_map h3 hb)^[k + 1] θ = Ψ_map h3 hb ((Ψ_map h3 hb)^[k] θ)
      exact Function.iterate_succ_apply' _ _ _
    | negSucc k =>
      cases k with
      | zero =>
        change θ = Ψ_map h3 hb (Ψ_inv h3 hb θ)
        exact (Ψ_map_Ψ_inv h3 hb θ).symm
      | succ m =>
        change (Ψ_inv h3 hb)^[m + 1] θ = Ψ_map h3 hb ((Ψ_inv h3 hb)^[m + 2] θ)
        rw [Function.iterate_succ_apply' (Ψ_inv h3 hb) (m + 1) θ, Ψ_map_Ψ_inv]
  let τ : ℤ → ℝ := fun j => Int.casesOn j
    (fun k => ∑ r ∈ Finset.range k, T_ret h2 h3 hb (ψ r))
    (fun k => -∑ r ∈ Finset.range (k + 1), T_ret h2 h3 hb (ψ (-(r + 1 : ℤ))))
  have hτ_succ : ∀ j : ℤ, τ (j + 1) = τ j + T_ret h2 h3 hb (ψ j) := by
    intro j; cases j with
    | ofNat k =>
      change ∑ r ∈ Finset.range (k + 1), T_ret h2 h3 hb (ψ r) =
        ∑ r ∈ Finset.range k, T_ret h2 h3 hb (ψ r) + T_ret h2 h3 hb (ψ k)
      exact Finset.sum_range_succ _ k
    | negSucc k =>
      cases k with
      | zero =>
        change (0 : ℝ) = -∑ r ∈ Finset.range 1, T_ret h2 h3 hb (ψ (-(r + 1 : ℤ))) +
          T_ret h2 h3 hb (ψ (-1))
        simp
      | succ m =>
        change -∑ r ∈ Finset.range (m + 1), T_ret h2 h3 hb (ψ (-(r + 1 : ℤ))) =
          -∑ r ∈ Finset.range (m + 2), T_ret h2 h3 hb (ψ (-(r + 1 : ℤ))) +
            T_ret h2 h3 hb (ψ (Int.negSucc (m + 1)))
        rw [show m + 2 = (m + 1) + 1 by rfl, Finset.sum_range_succ _ (m + 1)]
        have hns : Int.negSucc (m + 1) = -(((m + 1 : ℕ) : ℤ) + 1) := rfl
        rw [hns]; ring
  have hτ_dt : ∀ j : ℤ, T_min ≤ τ (j + 1) - τ j := fun j => by
    rw [hτ_succ]; linarith [hT_min_le (ψ j)]
  have hτ_top : Tendsto τ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_intCast_atTop_atTop.atTop_mul_const hT_min_pos)
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with j hj
    induction j using Int.induction_on with
    | zero =>
      simp only [Int.cast_zero, zero_mul]
      exact (show τ 0 = 0 from by change ∑ r ∈ Finset.range 0, T_ret h2 h3 hb (ψ r) = 0; simp).ge
    | succ m ih =>
      have h := hτ_dt (m : ℤ); have ih' := ih (by omega)
      push_cast at h ih' ⊢; linarith
    | pred m _ => omega
  have hτ_bot : Tendsto τ atBot atBot := by
    have hmul : Tendsto (fun j : ℤ => (j : ℝ) * T_min) atBot atBot := by
      have := ((tendsto_intCast_atTop_atTop.comp tendsto_neg_atBot_atTop).atTop_mul_const hT_min_pos)
      exact (tendsto_neg_atTop_atBot.comp this).congr fun j => by simp
    refine tendsto_atBot_mono' atBot ?_ hmul
    filter_upwards [eventually_le_atBot (0 : ℤ)] with j hj
    induction j using Int.induction_on with
    | zero =>
      simp only [Int.cast_zero, zero_mul]
      exact (show τ 0 = 0 from by change ∑ r ∈ Finset.range 0, T_ret h2 h3 hb (ψ r) = 0; simp).le
    | succ m _ => omega
    | pred m ih =>
      have h := hτ_dt (-(m : ℤ) - 1); have ih' := ih (by omega)
      rw [show (-(m : ℤ) - 1) + 1 = -(m : ℤ) by ring] at h; push_cast at *; linarith
  have hcover : ∀ s : ℝ, ∃ j : ℤ, τ j ≤ s ∧ s < τ (j + 1) := by
    intro s
    obtain ⟨a, ha⟩ := Filter.eventually_atBot.mp (hτ_bot.eventually (eventually_le_atBot s))
    obtain ⟨b', hb'⟩ := Filter.eventually_atTop.mp (hτ_top.eventually (eventually_gt_atTop s))
    let P : ℕ → Prop := fun m => s < τ (a + (m : ℤ))
    have hPex : ∃ m : ℕ, P m :=
      ⟨(max b' a - a).toNat, by
        dsimp only [P]
        rw [show a + ((max b' a - a).toNat : ℤ) = max b' a by omega]
        exact hb' (max b' a) (le_max_left _ _)⟩
    classical
    let m₀ := @Nat.find P (Classical.decPred P) hPex
    have hm₀ : s < τ (a + (m₀ : ℤ)) := @Nat.find_spec P (Classical.decPred P) hPex
    cases hm : m₀ with
    | zero => rw [hm] at hm₀; exact absurd (ha a le_rfl) (by simpa using hm₀.not_ge)
    | succ m =>
      rw [hm] at hm₀
      have hprev : τ (a + (m : ℤ)) ≤ s :=
        not_lt.mp (@Nat.find_min P (Classical.decPred P) hPex m (by
          rw [show @Nat.find P (Classical.decPred P) hPex = m₀ from rfl, hm]; omega))
      exact ⟨a + (m : ℤ), hprev, by
        rw [show a + (m : ℤ) + 1 = a + ((m + 1 : ℕ) : ℤ) by push_cast; ring]
        exact hm₀⟩
  let p_seq : ℤ → M := fun j => c.chart 0 (ψ j, Hs 0 (ψ j))
  have hstep_dom : ∀ j : ℤ, (τ (j + 1) - τ j, p_seq j) ∈ c.dom ∧
      c.flow (τ (j + 1) - τ j) (p_seq j) = p_seq (j + 1) := fun j => by
    rw [hτ_succ, add_sub_cancel_left]
    exact ⟨(hret (ψ j)).1.2.1, by simpa [p_seq, hψ_succ] using (hret (ψ j)).2⟩
  -- For any `a : ℤ` and `k : ℕ`, flowing by `τ (a + k) - τ a` maps `p_seq a` to `p_seq (a + k)`
  have hjump : ∀ (a : ℤ) (k : ℕ), (τ (a + (k : ℤ)) - τ a, p_seq a) ∈ c.dom ∧
      c.flow (τ (a + (k : ℤ)) - τ a) (p_seq a) = p_seq (a + (k : ℤ)) := by
    intro a k
    induction k with
    | zero => simpa using ⟨(hf.2.2.1 (p_seq a)).1, (hf.2.2.1 (p_seq a)).2.1⟩
    | succ m ih =>
      have hst := hstep_dom (a + (m : ℤ))
      have hcoc := hf.2.2.2 (τ (a + (m : ℤ)) - τ a) (p_seq a) ih.1
        (τ (a + (m : ℤ) + 1) - τ (a + (m : ℤ)))
      have hdom' : (τ (a + (m : ℤ) + 1) - τ (a + (m : ℤ)),
          c.flow (τ (a + (m : ℤ)) - τ a) (p_seq a)) ∈ c.dom := by rw [ih.2]; exact hst.1
      have hsum : (τ (a + (m : ℤ)) - τ a) + (τ (a + (m : ℤ) + 1) - τ (a + (m : ℤ))) =
          τ (a + ((m + 1 : ℕ) : ℤ)) - τ a := by
        rw [show a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 by push_cast; ring]; ring
      refine ⟨hsum ▸ hcoc.1.mp hdom', ?_⟩
      rw [← hsum, ← hcoc.2 (hcoc.1.mp hdom'), ih.2, hst.2,
          show a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 by push_cast; ring]
  -- Define `γ s` by the unique interval `[τ j, τ (j+1))`
  let γ : ℝ → M := fun s =>
    let j := Classical.choose (hcover s)
    c.flow (s - τ j) (p_seq j)
  have hγ_eq : ∀ s (j : ℤ), τ j ≤ s → s ≤ τ (j + 1) → γ s = c.flow (s - τ j) (p_seq j) := by
    intro s j hj_lo hj_hi
    set j' := Classical.choose (hcover s)
    have hj' := Classical.choose_spec (hcover s)
    have hτ_mono : StrictMono τ := by
      intro a b' hab
      have haux : ∀ k : ℕ, τ a + (k : ℝ) * T_min ≤ τ (a + (k : ℤ)) := fun k => by
        induction k with
        | zero => simp
        | succ m ih =>
          have h := hτ_dt (a + (m : ℤ)); push_cast
          rw [show a + ((m : ℤ) + 1) = (a + (m : ℤ)) + 1 by ring]; linarith
      have hk_eq : b' = a + ((b' - a).toNat : ℤ) := by omega
      have h1 : (1 : ℝ) ≤ ((b' - a).toNat : ℝ) := by exact_mod_cast (by omega : 1 ≤ (b' - a).toNat)
      have h := haux (b' - a).toNat; rw [← hk_eq] at h; nlinarith
    rcases lt_or_eq_of_le hj_hi with hlt | heq_s
    · have hjeq : j' = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1' | h2'
        · have h1 := hτ_mono.monotone (show j' + 1 ≤ j by omega)
          linarith [hj_lo, hj'.2]
        · have h1 := hτ_mono.monotone (show j + 1 ≤ j' by omega)
          linarith [hj'.1, hlt]
      change c.flow (s - τ j') (p_seq j') = c.flow (s - τ j) (p_seq j)
      rw [hjeq]
    · have hjeq : j' = j + 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1' | h2'
        · have h1 := hτ_mono.monotone (show j' + 1 ≤ j + 1 by omega)
          linarith [hj'.2, heq_s]
        · have h1 := hτ_mono.monotone (show (j + 1) + 1 ≤ j' by omega)
          have h4 := hτ_dt (j + 1)
          linarith [hj'.1, heq_s]
      change c.flow (s - τ j') (p_seq j') = c.flow (s - τ j) (p_seq j)
      rw [hjeq, heq_s, sub_self, (hf.2.2.1 _).2.1, ← (hstep_dom j).2]
  have hγ_le : ∀ s₁ s₂, s₁ ≤ s₂ → (s₂ - s₁, γ s₁) ∈ c.dom ∧ c.flow (s₂ - s₁) (γ s₁) = γ s₂ := by
    intro s₁ s₂ hle
    obtain ⟨j₁, hj₁_lo, hj₁_hi⟩ := hcover s₁
    obtain ⟨j₂, hj₂_lo, hj₂_hi⟩ := hcover s₂
    have hτ_mono : StrictMono τ := by
      intro a b' hab
      have haux : ∀ k : ℕ, τ a + (k : ℝ) * T_min ≤ τ (a + (k : ℤ)) := fun k => by
        induction k with
        | zero => simp
        | succ m ih =>
          have h := hτ_dt (a + (m : ℤ)); push_cast
          rw [show a + ((m : ℤ) + 1) = (a + (m : ℤ)) + 1 by ring]; linarith
      have hk_eq : b' = a + ((b' - a).toNat : ℤ) := by omega
      have h1 : (1 : ℝ) ≤ ((b' - a).toNat : ℝ) := by exact_mod_cast (by omega : 1 ≤ (b' - a).toNat)
      have h := haux (b' - a).toNat; rw [← hk_eq] at h; nlinarith
    have hj_le : j₁ ≤ j₂ := by
      by_contra hlt; push_neg at hlt
      have : j₂ + 1 ≤ j₁ := by omega
      linarith [hτ_mono.monotone this]
    rw [hγ_eq s₁ j₁ hj₁_lo hj₁_hi.le, hγ_eq s₂ j₂ hj₂_lo hj₂_hi.le]
    have hdom₁ : (s₁ - τ j₁, p_seq j₁) ∈ c.dom :=
      (hf.2.2.1 _).2.2.out (hf.2.2.1 _).1 (hstep_dom j₁).1 ⟨by linarith, by linarith⟩
    have hdom₂ : (s₂ - τ j₂, p_seq j₂) ∈ c.dom :=
      (hf.2.2.1 _).2.2.out (hf.2.2.1 _).1 (hstep_dom j₂).1 ⟨by linarith, by linarith⟩
    have hjp := hjump j₁ (j₂ - j₁).toNat
    have hj_eq : j₁ + ((j₂ - j₁).toNat : ℤ) = j₂ := by omega
    rw [hj_eq] at hjp
    have hcoc_j := hf.2.2.2 (τ j₂ - τ j₁) (p_seq j₁) hjp.1 (s₂ - τ j₂)
    have hdom_s2_from_j1 : (s₂ - τ j₁, p_seq j₁) ∈ c.dom ∧
        c.flow (s₂ - τ j₁) (p_seq j₁) = c.flow (s₂ - τ j₂) (p_seq j₂) := by
      have hsum : (τ j₂ - τ j₁) + (s₂ - τ j₂) = s₂ - τ j₁ := by ring
      have hd' : (s₂ - τ j₂, c.flow (τ j₂ - τ j₁) (p_seq j₁)) ∈ c.dom := by rw [hjp.2]; exact hdom₂
      exact ⟨hsum ▸ hcoc_j.1.mp hd', by rw [← hsum, ← hcoc_j.2 (hcoc_j.1.mp hd'), hjp.2]⟩
    have hcoc₁ := hf.2.2.2 (s₁ - τ j₁) (p_seq j₁) hdom₁ (s₂ - s₁)
    have hsum₁ : (s₁ - τ j₁) + (s₂ - s₁) = s₂ - τ j₁ := by ring
    refine ⟨hcoc₁.1.mpr (hsum₁ ▸ hdom_s2_from_j1.1), ?_⟩
    rw [hcoc₁.2 (hsum₁ ▸ hdom_s2_from_j1.1), hsum₁, hdom_s2_from_j1.2]
  have hcomp : complete c γ := by
    intro s t
    rcases le_total 0 t with ht | ht
    · have h := hγ_le s (s + t) (by linarith)
      exact ⟨by simpa using h.1, by simpa using h.2.symm⟩
    · have h := hγ_le (s + t) s (by linarith)
      have hd_fwd : (-t, γ (s + t)) ∈ c.dom := by simpa using h.1
      have hf_fwd : c.flow (-t) (γ (s + t)) = γ s := by simpa using h.2
      have hcoc := hf.2.2.2 (-t) (γ (s + t)) hd_fwd t
      rw [hf_fwd, show -t + t = 0 by ring] at hcoc
      exact ⟨hcoc.1.mpr (hf.2.2.1 _).1, by
        rw [hcoc.2 (hf.2.2.1 _).1, (hf.2.2.1 _).2.1]⟩
  refine ⟨γ, hcomp, ?_, fun s => ?_⟩
  · have hτ0 : τ 0 = 0 := by change ∑ r ∈ Finset.range 0, T_ret h2 h3 hb (ψ r) = 0; simp
    have hψ0 : ψ 0 = θ := rfl
    have hτ1 : 0 ≤ τ (0 + 1) := by have := hτ_dt 0; linarith [hτ0]
    rw [hγ_eq 0 0 (by linarith [hτ0]) hτ1, hτ0, sub_zero, (hf.2.2.1 _).2.1]
    simp [p_seq, hψ0]
  · rw [suspension_eq_ret hf h1 h2 h3 hb]
    obtain ⟨j, hj_lo, hj_hi⟩ := hcover s
    refine ⟨ψ j, s - τ j, ⟨by linarith, by rw [hτ_succ] at hj_hi; linarith⟩, ?_⟩
    exact hγ_eq s j hj_lo hj_hi.le

lemma suspension_invariant (hf : isFlow c V) (hs : sections c V) (h1 : firstHits c)
    (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) :
    ∀ x ∈ suspension c (H_star h3 hb), ∀ t, (t, x) ∈ c.dom ∧ c.flow t x ∈ suspension c (H_star h3 hb) := by
  intro x hx t
  rw [suspension_eq_ret hf h1 h2 h3 hb] at hx
  obtain ⟨θ, s, _, rfl⟩ := hx
  obtain ⟨γ, hcomp, hγ0, hγ_mem⟩ := exists_complete_orbit_on_susp hf hs h1 h2 h3 hb θ
  have hx_eq : c.flow s (c.chart 0 (θ, H_star h3 hb 0 θ)) = γ s := by
    rw [← hγ0, ← (hcomp 0 s).2, zero_add]
  rw [hx_eq]
  exact ⟨(hcomp s t).1, by rw [← (hcomp s t).2]; exact hγ_mem (s + t)⟩

/-! ### Two-stage `C¹` embedded torus parametrization `F : ℝ × ℝ → M` -/

set_option maxHeartbeats 400000 in
theorem suspension_torus (hf : isFlow c V) (hs : sections c V) (h1 : firstHits c)
    (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) :
    torus c V (suspension c (H_star h3 hb)) := by
  set Hs := H_star h3 hb
  set hHs := H_star_admissible h3 hb
  have hHs_c1 : ContDiff ℝ 1 (Hs 0) := (H_star_contDiff h3 hb 0).1
  obtain ⟨hΨ_c1, hΨ_per, hΨ_der, hΨ_bij⟩ := Ψ_map_props h3 hb
  obtain ⟨hΨi_c1, hΨi_der⟩ := Ψ_inv_props h3 hb
  obtain ⟨hT_c1, hT_per, ⟨T_min, hT_min_pos, hT_min_le⟩, hret⟩ :=
    T_ret_props hf hs h1 h2 h3 hb
  set c₀ : ℝ := T_min / 2
  have hc₀_pos : 0 < c₀ := half_pos hT_min_pos
  have hc₀_lt_T : ∀ θ, c₀ < T_ret h2 h3 hb θ := fun θ => by
    dsimp [c₀]; linarith [hT_min_le θ, hT_min_pos]
  let ρ : ℝ → ℝ := fun s => ramp (4 * (s - 1 / 8))
  let β : ℝ → ℝ := fun s => ramp (8 / 3 * (s - 1 / 2))
  have hρ_c1 : ContDiff ℝ 1 ρ := ramp_contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hβ_c1 : ContDiff ℝ 1 β := ramp_contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hρ_zero : ∀ s ≤ (1 / 8 : ℝ), ρ s = 0 := fun s hs => ramp_of_nonpos (by linarith)
  have hρ_one : ∀ s ≥ (3 / 8 : ℝ), ρ s = 1 := fun s hs => ramp_of_one_le (by linarith)
  have hβ_zero : ∀ s ≤ (1 / 2 : ℝ), β s = 0 := fun s hs => ramp_of_nonpos (by linarith)
  have hβ_one : ∀ s ≥ (7 / 8 : ℝ), β s = 1 := fun s hs => ramp_of_one_le (by linarith)
  have hβ_mono : Monotone β := fun s₁ s₂ h => ramp_monotone (by linarith)
  have hβ_der_nn : ∀ s, 0 ≤ deriv β s := fun s => hβ_mono.deriv_nonneg
  let h₀ : ℝ × ℝ → ℝ := fun p => (1 - ρ p.2) * p.1 + ρ p.2 * Ψ_inv h3 hb p.1
  let σ₀ : ℝ × ℝ → ℝ := fun p => c₀ * p.2 + β p.2 * (T_ret h2 h3 hb (Ψ_inv h3 hb p.1) - c₀)
  let F₀ : ℝ × ℝ → M := fun p => c.flow (σ₀ p) (c.chart 0 (h₀ p, Hs 0 (h₀ p)))
  let F : ℝ × ℝ → M := fun p => F₀ (p.1, p.2 - (⌊p.2⌋ : ℝ))
  have hσ₀_bounds : ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 →
      0 ≤ σ₀ p ∧ σ₀ p ≤ T_ret h2 h3 hb (h₀ p) := by
    intro p hp
    by_cases hs1 : p.2 ≤ 1 / 2
    · have hb0 := hβ_zero p.2 hs1
      have hσ : σ₀ p = c₀ * p.2 := by simp [σ₀, hb0]
      have h1 : c₀ * p.2 ≤ T_ret h2 h3 hb (h₀ p) := by
        have := hc₀_lt_T (h₀ p); nlinarith [hp.2]
      rw [hσ]; exact ⟨mul_nonneg hc₀_pos.le hp.1, h1⟩
    · push_neg at hs1
      have hr1 := hρ_one p.2 (by linarith)
      have hh : h₀ p = Ψ_inv h3 hb p.1 := by simp [h₀, hr1]
      have hβm := ramp_mem_Icc (8 / 3 * (p.2 - 1 / 2))
      have hT := hc₀_lt_T (Ψ_inv h3 hb p.1)
      rw [hh]; constructor
      · dsimp [σ₀]; nlinarith [hβm.1, hp.1]
      · dsimp [σ₀]; nlinarith [hβm.2, hp.2]
  have hσ₀_lt : ∀ p : ℝ × ℝ, p.2 ∈ Ico (0 : ℝ) 1 →
      0 ≤ σ₀ p ∧ σ₀ p < T_ret h2 h3 hb (h₀ p) := by
    intro p hp
    by_cases hs1 : p.2 ≤ 1 / 2
    · have hb0 := hβ_zero p.2 hs1
      have hσ : σ₀ p = c₀ * p.2 := by simp [σ₀, hb0]
      rw [hσ]; exact ⟨mul_nonneg hc₀_pos.le hp.1, by nlinarith [hc₀_lt_T (h₀ p), hp.2]⟩
    · push_neg at hs1
      have hr1 := hρ_one p.2 (by linarith)
      have hh : h₀ p = Ψ_inv h3 hb p.1 := by simp [h₀, hr1]
      have hβm := ramp_mem_Icc (8 / 3 * (p.2 - 1 / 2))
      have hT := hc₀_lt_T (Ψ_inv h3 hb p.1)
      rw [hh]; constructor
      · dsimp [σ₀]; nlinarith [hβm.1, hp.1]
      · dsimp [σ₀]; nlinarith [hβm.2, hp.2]
  have hσ₀_dom : ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 →
      (σ₀ p, c.chart 0 (h₀ p, Hs 0 (h₀ p))) ∈ c.dom := fun p hp =>
    (hf.2.2.1 _).2.2.out (hf.2.2.1 _).1 (hret (h₀ p)).1.2.1 (hσ₀_bounds p hp)
  have hF_per1 : ∀ p : ℝ × ℝ, ∀ k : ℤ, F (p.1 + (k : ℝ), p.2) = F p := by
    intro p k
    have hh : h₀ (p.1 + (k : ℝ), p.2 - (⌊p.2⌋ : ℝ)) = h₀ (p.1, p.2 - (⌊p.2⌋ : ℝ)) + (k : ℝ) := by
      dsimp [h₀]; rw [Ψ_inv_add_int h3 hb]; ring
    have hσ : σ₀ (p.1 + (k : ℝ), p.2 - (⌊p.2⌋ : ℝ)) = σ₀ (p.1, p.2 - (⌊p.2⌋ : ℝ)) := by
      dsimp [σ₀]; rw [Ψ_inv_add_int h3 hb, T_ret_add_int hf hs h1 h2 h3 hb]
    have hchart : c.chart 0 (h₀ (p.1, p.2 - (⌊p.2⌋ : ℝ)) + (k : ℝ),
        Hs 0 (h₀ (p.1, p.2 - (⌊p.2⌋ : ℝ)) + (k : ℝ))) =
        c.chart 0 (h₀ (p.1, p.2 - (⌊p.2⌋ : ℝ)), Hs 0 (h₀ (p.1, p.2 - (⌊p.2⌋ : ℝ)))) := by
      have hin1 : inside (h₀ (p.1, p.2 - (⌊p.2⌋ : ℝ)), Hs 0 (h₀ (p.1, p.2 - (⌊p.2⌋ : ℝ)))) :=
        (hHs.1 0 _).2
      have hin2 : inside (h₀ (p.1, p.2 - (⌊p.2⌋ : ℝ)) + (k : ℝ),
          Hs 0 (h₀ (p.1, p.2 - (⌊p.2⌋ : ℝ)) + (k : ℝ))) := (hHs.1 0 _).2
      exact (((hs 0 _ hin1).1 _ hin2).mpr ⟨⟨k, rfl⟩, (admissible_per_int hHs 0 _ k).symm⟩).symm
    change F₀ (p.1 + (k : ℝ), p.2 - (⌊p.2⌋ : ℝ)) = F₀ (p.1, p.2 - (⌊p.2⌋ : ℝ))
    dsimp only [F₀]; rw [hh, hσ, hchart]
  have hF_per2 : ∀ p : ℝ × ℝ, ∀ k : ℤ, F (p.1, p.2 + (k : ℝ)) = F p := by
    intro p k
    dsimp only [F]
    rw [Int.floor_add_intCast]; push_cast; ring_nf
  -- Local agreement near integers: `F(θ, s) = c.flow (c₀ * (s - k)) (c.chart 0 (θ, Hs 0 θ))`
  have hF_near_int : ∀ (k : ℤ) (θ s : ℝ), s ∈ Ioo ((k : ℝ) - 1 / 8) ((k : ℝ) + 1 / 8) →
      F (θ, s) = c.flow (c₀ * (s - (k : ℝ))) (c.chart 0 (θ, Hs 0 θ)) := by
    intro k θ s hsm
    by_cases hge : (k : ℝ) ≤ s
    · have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨hge, by linarith [hsm.2]⟩
      have hsr : s - (k : ℝ) ≤ 1 / 8 := by linarith [hsm.2]
      dsimp only [F, F₀]; rw [hfl]
      simp only [h₀, σ₀, hρ_zero _ hsr, hβ_zero _ (show s - (k : ℝ) ≤ 1 / 2 by linarith),
        sub_zero, one_mul, zero_mul, add_zero]
    · push Not at hge
      have hfl : ⌊s⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hsm.1], by push_cast; linarith⟩
      have hs' : s - ((k - 1 : ℤ) : ℝ) ∈ Ioo (7 / 8 : ℝ) 1 := by
        push_cast; exact ⟨by linarith [hsm.1], by linarith⟩
      dsimp only [F, F₀]; rw [hfl]
      have hh : h₀ (θ, s - ((k - 1 : ℤ) : ℝ)) = Ψ_inv h3 hb θ := by
        have h38 : (3 / 8 : ℝ) ≤ s - ((k - 1 : ℤ) : ℝ) := by linarith [hs'.1]
        simp only [h₀, hρ_one _ h38, sub_self, zero_mul, one_mul, zero_add]
      have hσ : σ₀ (θ, s - ((k - 1 : ℤ) : ℝ)) =
          T_ret h2 h3 hb (Ψ_inv h3 hb θ) + c₀ * (s - (k : ℝ)) := by
        dsimp [σ₀]; rw [hβ_one _ hs'.1.le]; push_cast; ring
      rw [hh, hσ]
      have hdomT := (hret (Ψ_inv h3 hb θ)).1.2.1
      have hcoc := hf.2.2.2 (T_ret h2 h3 hb (Ψ_inv h3 hb θ))
        (c.chart 0 (Ψ_inv h3 hb θ, Hs 0 (Ψ_inv h3 hb θ))) hdomT (c₀ * (s - (k : ℝ)))
      have hdom_sum : (T_ret h2 h3 hb (Ψ_inv h3 hb θ) + c₀ * (s - (k : ℝ)),
          c.chart 0 (Ψ_inv h3 hb θ, Hs 0 (Ψ_inv h3 hb θ))) ∈ c.dom := by
        rw [← hσ, ← hh]
        exact hσ₀_dom (θ, s - ((k - 1 : ℤ) : ℝ)) ⟨by linarith [hs'.1], hs'.2.le⟩
      rw [← hcoc.2 hdom_sum, (hret (Ψ_inv h3 hb θ)).2, Ψ_map_Ψ_inv]
  -- Helper: `C¹` and immersion for any composition `c.flow (σ p) (c.chart 0 (h p, Hs 0 (h p)))`
  have hlocal_imm : ∀ (p₀ : ℝ × ℝ) (σ h : ℝ × ℝ → ℝ),
      ContDiffAt ℝ 1 σ p₀ → ContDiffAt ℝ 1 h p₀ →
      (σ p₀, c.chart 0 (h p₀, Hs 0 (h p₀))) ∈ c.dom →
      Function.Injective (fderiv ℝ (fun p => (σ p, h p)) p₀) →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) 1
        (fun p => c.flow (σ p) (c.chart 0 (h p, Hs 0 (h p)))) p₀ ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V)
        (fun p => c.flow (σ p) (c.chart 0 (h p, Hs 0 (h p)))) p₀) := by
    intro p₀ σ h hσ_c1 hh_c1 hdom_p₀ hinj_lin
    set t₀ : ℝ := σ p₀
    set η₀ : ℝ := h p₀
    set y₀ : Point S U := (η₀, Hs 0 η₀)
    set z₀ : M := c.chart 0 y₀
    have h0_dom : (0, z₀) ∈ c.dom := (hf.2.2.1 z₀).1
    -- Define the 4-factor decomposition near `p₀`:
    -- `p ↦ (σ p - t₀, h p) ↦ (u, (η, Hs 0 η)) ↦ c.flow u (c.chart 0 y) ↦ c.flow t₀ w`
    let g₁ : ℝ × ℝ → ℝ × ℝ := fun p => (σ p - t₀, h p)
    let g₂ : ℝ × ℝ → ℝ × Point S U := fun q => (q.1, (q.2, Hs 0 q.2))
    let g₃ : ℝ × Point S U → M := fun r => c.flow r.1 (c.chart 0 r.2)
    let g₄ : M → M := fun w => c.flow t₀ w
    have hcomp_ev : (fun p => c.flow (σ p) (c.chart 0 (h p, Hs 0 (h p)))) =ᶠ[𝓝 p₀]
        (g₄ ∘ g₃ ∘ g₂ ∘ g₁) := by
      have hopen : IsOpen c.dom := hf.1
      have hpair_c : ContinuousAt (fun p => (h p, Hs 0 (h p))) p₀ :=
        hh_c1.continuousAt.prodMk (hHs_c1.continuous.continuousAt.comp hh_c1.continuousAt)
      have hchart_c : ContinuousAt (fun p => c.chart 0 (h p, Hs 0 (h p))) p₀ :=
        ((hs 0 y₀ (hHs.1 0 η₀).2).2.2.2.1.continuousAt).comp_of_eq hpair_c rfl
      have hg1_c : ContinuousAt (fun p => (σ p, c.chart 0 (h p, Hs 0 (h p)))) p₀ :=
        hσ_c1.continuousAt.prodMk hchart_c
      have hg1_0_c : ContinuousAt (fun p => (σ p - t₀, c.chart 0 (h p, Hs 0 (h p)))) p₀ :=
        (hσ_c1.continuousAt.sub continuousAt_const).prodMk hchart_c
      filter_upwards [hg1_c.eventually (hopen.mem_nhds hdom_p₀),
        hg1_0_c.eventually (hopen.mem_nhds (by simpa [t₀] using h0_dom))] with p hdp hdp0
      have hcoc := hf.2.2.2 (σ p - t₀) (c.chart 0 (h p, Hs 0 (h p))) hdp0 t₀
      have hsum : (σ p - t₀) + t₀ = σ p := by ring
      have hdp' : ((σ p - t₀) + t₀, c.chart 0 (h p, Hs 0 (h p))) ∈ c.dom := by
        rw [hsum]; exact hdp
      change c.flow (σ p) (c.chart 0 (h p, Hs 0 (h p))) =
        c.flow t₀ (c.flow (σ p - t₀) (c.chart 0 (h p, Hs 0 (h p))))
      rw [hcoc.2 hdp', hsum]
    have hg1_c1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 1 g₁ p₀ :=
      ((hσ_c1.sub contDiffAt_const).prodMk hh_c1).contMDiffAt
    have hg2_c1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Point S U) 1 g₂ (0, η₀) :=
      (contDiff_fst.prodMk (contDiff_snd.prodMk (hHs_c1.comp contDiff_snd))).contDiffAt.contMDiffAt
    have hg3_c1 : ContMDiffAt 𝓘(ℝ, ℝ × Point S U) 𝓘(ℝ, V) 1 g₃ (0, y₀) := by
      have hf_at : ContMDiffAt ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) 1 (Function.uncurry c.flow) (0, z₀) :=
        hf.2.1.contMDiffAt (hf.1.mem_nhds h0_dom)
      have hfst : ContMDiffAt 𝓘(ℝ, ℝ × Point S U) 𝓘(ℝ, ℝ) 1 (fun r : ℝ × Point S U => r.1) (0, y₀) :=
        contDiff_fst.contDiffAt.contMDiffAt
      have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × Point S U) 𝓘(ℝ, Point S U) 1 (fun r : ℝ × Point S U => r.2) (0, y₀) :=
        contDiff_snd.contDiffAt.contMDiffAt
      have hinner : ContMDiffAt 𝓘(ℝ, ℝ × Point S U) ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, V)) 1
          (fun r : ℝ × Point S U => (r.1, c.chart 0 r.2)) (0, y₀) :=
        hfst.prodMk ((hs 0 y₀ (hHs.1 0 η₀).2).2.2.2.1.comp (0, y₀) hsnd)
      exact hf_at.comp (0, y₀) hinner
    have hg4_c1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) 1 g₄ z₀ := by
      have hf_at : ContMDiffAt ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) 1 (Function.uncurry c.flow) (t₀, z₀) :=
        hf.2.1.contMDiffAt (hf.1.mem_nhds hdom_p₀)
      exact hf_at.comp z₀ (contMDiffAt_const.prodMk contMDiffAt_id)
    have hg1_eq : g₁ p₀ = (0, η₀) := by simp [g₁, t₀, η₀]
    have hg2_eq : g₂ (0, η₀) = (0, y₀) := rfl
    have hg3_eq : g₃ (0, y₀) = z₀ := (hf.2.2.1 z₀).2.1
    have h12_c1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Point S U) 1 (g₂ ∘ g₁) p₀ :=
      hg2_c1.comp_of_eq hg1_c1 hg1_eq
    have h123_c1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) 1 (g₃ ∘ g₂ ∘ g₁) p₀ :=
      hg3_c1.comp_of_eq h12_c1 (by dsimp [Function.comp]; rw [hg1_eq, hg2_eq])
    have hcomp_c1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) 1 (g₄ ∘ g₃ ∘ g₂ ∘ g₁) p₀ :=
      hg4_c1.comp_of_eq h123_c1 (by dsimp [Function.comp]; rw [hg1_eq, hg2_eq, hg3_eq])
    refine ⟨hcomp_c1.congr_of_eventuallyEq hcomp_ev, ?_⟩
    -- Injectivity of `mfderiv` via composition of 4 injective derivatives!
    have hmd_g1 := hg1_c1.mdifferentiableAt (by norm_num)
    have hmd_g2 := hg2_c1.mdifferentiableAt (by norm_num)
    have hmd_g3 := hg3_c1.mdifferentiableAt (by norm_num)
    have hmd_g4 := hg4_c1.mdifferentiableAt (by norm_num)
    have hinj1 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g₁ p₀) := by
      rw [mfderiv_eq_fderiv]
      have hg1_fd : fderiv ℝ g₁ p₀ = fderiv ℝ (fun p => (σ p, h p)) p₀ := by
        have h1 : HasFDerivAt (fun p => (σ p, h p) - (t₀, (0 : ℝ)))
            (fderiv ℝ (fun p => (σ p, h p)) p₀) p₀ :=
          ((hσ_c1.prodMk hh_c1).differentiableAt (by norm_num)).hasFDerivAt.sub_const (t₀, (0 : ℝ))
        have heq_g1 : g₁ = fun p => (σ p, h p) - (t₀, (0 : ℝ)) :=
          funext fun p => by simp [g₁, Prod.sub_def]
        rw [heq_g1]; exact h1.fderiv
      rw [hg1_fd]; exact hinj_lin
    have hinj2 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Point S U) g₂ ((0 : ℝ), η₀)) := by
      rw [mfderiv_eq_fderiv]
      intro v₁ v₂ hv
      have hfd_fst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, η₀) :=
        hasFDerivAt_fst
      have hfd_snd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, η₀) :=
        hasFDerivAt_snd
      have hfd_Hs : HasFDerivAt (fun q : ℝ × ℝ => Hs 0 q.2)
          ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (Hs 0) η₀)).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) ((0 : ℝ), η₀) :=
        ((hHs_c1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)) η₀).hasDerivAt.hasFDerivAt.comp
          ((0 : ℝ), η₀) hfd_snd
      have hfd : HasFDerivAt g₂
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
              ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (Hs 0) η₀)).comp
                (ContinuousLinearMap.snd ℝ ℝ ℝ)))) ((0 : ℝ), η₀) :=
        hfd_fst.prodMk (hfd_snd.prodMk hfd_Hs)
      rw [hfd.fderiv] at hv
      have h1 : v₁.1 = v₂.1 := congrArg (fun r : ℝ × Point S U => r.1) hv
      have h2 : v₁.2 = v₂.2 := congrArg (fun r : ℝ × Point S U => r.2.1) hv
      exact Prod.ext h1 h2
    have hinj3 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × Point S U) 𝓘(ℝ, V) g₃ (0, y₀)) :=
      (hs 0 y₀ (hHs.1 0 η₀).2).2.2.2.2.1
    have hinj4 : Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) g₄ z₀) := by
      have hneg_dom : (-t₀, c.flow t₀ z₀) ∈ c.dom := by
        have := (hf.2.2.2 t₀ z₀ hdom_p₀ (-t₀)).1.mpr (by simpa using (hf.2.2.1 z₀).1)
        exact this
      have hinv_c1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) 1 (fun w => c.flow (-t₀) w) (c.flow t₀ z₀) :=
        (hf.2.1.contMDiffAt (hf.1.mem_nhds hneg_dom)).comp _
          (contMDiffAt_const.prodMk contMDiffAt_id)
      have hleft_ev : ((fun w => c.flow (-t₀) w) ∘ g₄) =ᶠ[𝓝 z₀] id := by
        have hc : ContinuousAt (fun w => (t₀, w)) z₀ := continuousAt_const.prodMk continuousAt_id
        filter_upwards [hc.eventually (hf.1.mem_nhds hdom_p₀)] with w hdw
        have hcoc := hf.2.2.2 t₀ w hdw (-t₀)
        change c.flow (-t₀) (c.flow t₀ w) = w
        rw [hcoc.2 (by simpa using (hf.2.2.1 w).1), add_neg_cancel, (hf.2.2.1 w).2.1]
      have hcomp_id := mfderiv_comp z₀ (hinv_c1.mdifferentiableAt (by norm_num)) hmd_g4
      have heq_id : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ((fun w => c.flow (-t₀) w) ∘ g₄) z₀ =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) z₀) := by
        rw [hleft_ev.mfderiv_eq]; exact mfderiv_id
      intro v₁ v₂ hv
      have hmap := congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w => c.flow (-t₀) w) (c.flow t₀ z₀)) hv
      have h1 := congrArg (fun L => L v₁) (hcomp_id.symm.trans heq_id)
      have h2 := congrArg (fun L => L v₂) (hcomp_id.symm.trans heq_id)
      exact h1.symm.trans (hmap.trans h2)
    rw [hcomp_ev.mfderiv_eq]
    have hmd_g2' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Point S U) g₂ (g₁ p₀) := by
      rwa [hg1_eq]
    have hmd_g3' : MDifferentiableAt 𝓘(ℝ, ℝ × Point S U) 𝓘(ℝ, V) g₃ ((g₂ ∘ g₁) p₀) := by
      change MDifferentiableAt _ _ g₃ (g₂ (g₁ p₀)); rwa [hg1_eq, hg2_eq]
    have hmd_g4' : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) g₄ ((g₃ ∘ g₂ ∘ g₁) p₀) := by
      change MDifferentiableAt _ _ g₄ (g₃ (g₂ (g₁ p₀))); rwa [hg1_eq, hg2_eq, hg3_eq]
    have h12 := mfderiv_comp p₀ hmd_g2' hmd_g1
    have h123 := mfderiv_comp p₀ hmd_g3' (hmd_g2'.comp p₀ hmd_g1)
    have h1234 := mfderiv_comp p₀ hmd_g4' (hmd_g3'.comp p₀ (hmd_g2'.comp p₀ hmd_g1))
    change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) (g₄ ∘ (g₃ ∘ (g₂ ∘ g₁))) p₀)
    rw [h1234, h123, h12]
    have hinj4' : Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) g₄ ((g₃ ∘ g₂ ∘ g₁) p₀)) := by
      have hp : (g₃ ∘ g₂ ∘ g₁) p₀ = z₀ := by change g₃ (g₂ (g₁ p₀)) = z₀; rw [hg1_eq, hg2_eq, hg3_eq]
      rw [hp]; exact hinj4
    have hinj3' : Function.Injective (mfderiv 𝓘(ℝ, ℝ × Point S U) 𝓘(ℝ, V) g₃ ((g₂ ∘ g₁) p₀)) := by
      have hp : (g₂ ∘ g₁) p₀ = (0, y₀) := by change g₂ (g₁ p₀) = (0, y₀); rw [hg1_eq, hg2_eq]
      rw [hp]; exact hinj3
    have hinj2' : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Point S U) g₂ (g₁ p₀)) := by
      rw [hg1_eq]; exact hinj2
    exact hinj4'.comp (hinj3'.comp (hinj2'.comp hinj1))
  -- Prove `ContMDiff 1 F` and immersion at every `p : ℝ × ℝ`
  have hF_c1_imm : ∀ p : ℝ × ℝ,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) 1 F p ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) F p) := by
    intro p
    set k : ℤ := ⌊p.2⌋
    set s' : ℝ := p.2 - (k : ℝ)
    have hs'_mem : s' ∈ Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le p.2), by linarith [Int.lt_floor_add_one p.2]⟩
    by_cases hnear : s' < 1 / 8
    · -- Use the clean chart `F(θ, s) = c.flow (c₀ * (s - k)) (c.chart 0 (θ, Hs 0 θ))` on `Ioo (k-1/8) (k+1/8)`
      have hev : F =ᶠ[𝓝 p] fun q => c.flow (c₀ * (q.2 - (k : ℝ))) (c.chart 0 (q.1, Hs 0 q.1)) := by
        have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo ((k : ℝ) - 1 / 8) ((k : ℝ) + 1 / 8)) :=
          isOpen_univ.prod isOpen_Ioo
        filter_upwards [hopen.mem_nhds ⟨trivial, by linarith [hs'_mem.1], by linarith⟩] with q hq
        exact hF_near_int k q.1 q.2 hq.2
      have hloc := hlocal_imm p (fun q => c₀ * (q.2 - (k : ℝ))) (fun q => q.1)
        (contDiff_const.mul (contDiff_snd.sub contDiff_const)).contDiffAt
        contDiff_fst.contDiffAt
        (by
          have hσp : c₀ * (p.2 - (k : ℝ)) ∈ Icc 0 (T_ret h2 h3 hb p.1) :=
            ⟨mul_nonneg hc₀_pos.le hs'_mem.1, by nlinarith [hc₀_lt_T p.1]⟩
          exact (hf.2.2.1 _).2.2.out (hf.2.2.1 _).1 (hret p.1).1.2.1 hσp)
        (by
          have hfd : HasFDerivAt (fun q : ℝ × ℝ => (c₀ * (q.2 - (k : ℝ)), q.1))
              ((c₀ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
            (((hasFDerivAt_snd).sub_const (k : ℝ)).const_mul c₀).prodMk hasFDerivAt_fst
          rw [hfd.fderiv]; intro v₁ v₂ hv
          exact Prod.ext (congrArg Prod.snd hv)
            (mul_left_cancel₀ hc₀_pos.ne' (congrArg Prod.fst hv)))
      exact ⟨hloc.1.congr_of_eventuallyEq hev, by rw [hev.mfderiv_eq]; exact hloc.2⟩
    · -- Interior `s' ∈ (0, 1)`: `F(q) = F₀(q.1, q.2 - k)` locally
      push_neg at hnear
      have hev : F =ᶠ[𝓝 p] fun q => F₀ (q.1, q.2 - (k : ℝ)) := by
        have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo (k : ℝ) ((k : ℝ) + 1)) :=
          isOpen_univ.prod isOpen_Ioo
        filter_upwards [hopen.mem_nhds ⟨trivial, by linarith, by linarith [hs'_mem.2]⟩] with q hq
        have hfl : ⌊q.2⌋ = k := Int.floor_eq_iff.mpr ⟨hq.2.1.le, hq.2.2⟩
        dsimp only [F]; rw [hfl]
      let σk : ℝ × ℝ → ℝ := fun q => σ₀ (q.1, q.2 - (k : ℝ))
      let hk : ℝ × ℝ → ℝ := fun q => h₀ (q.1, q.2 - (k : ℝ))
      have hρ_at : DifferentiableAt ℝ ρ s' := (hρ_c1.differentiable (by norm_num) s')
      have hβ_at : DifferentiableAt ℝ β s' := (hβ_c1.differentiable (by norm_num) s')
      have hTΨi_c1 : ContDiff ℝ 1 (fun θ => T_ret h2 h3 hb (Ψ_inv h3 hb θ)) := hT_c1.comp hΨi_c1
      have hσk_c1 : ContDiffAt ℝ 1 σk p :=
        ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).add
          ((hβ_c1.comp (contDiff_snd.sub contDiff_const)).mul
            ((hTΨi_c1.comp contDiff_fst).sub contDiff_const))).contDiffAt
      have hhk_c1 : ContDiffAt ℝ 1 hk p :=
        (((contDiff_const.sub (hρ_c1.comp (contDiff_snd.sub contDiff_const))).mul contDiff_fst).add
          ((hρ_c1.comp (contDiff_snd.sub contDiff_const)).mul (hΨi_c1.comp contDiff_fst))).contDiffAt
      have hloc := hlocal_imm p σk hk hσk_c1 hhk_c1
        (hσ₀_dom (p.1, s') ⟨hs'_mem.1, hs'_mem.2.le⟩)
        (by
          -- 2×2 Jacobian of `(σk, hk)` at `p` has `∂_θ σk * ∂_s hk = 0`, `∂_s σk > 0`, `∂_θ hk > 0`!
          set a := deriv (fun θ => T_ret h2 h3 hb (Ψ_inv h3 hb θ)) p.1
          set σ_θ := β s' * a
          set σ_s := c₀ + deriv β s' * (T_ret h2 h3 hb (Ψ_inv h3 hb p.1) - c₀)
          set h_θ := (1 - ρ s') + ρ s' * deriv (Ψ_inv h3 hb) p.1
          set h_s := deriv ρ s' * (Ψ_inv h3 hb p.1 - p.1)
          have hσ_s_pos : 0 < σ_s := by
            have hdβ : 0 ≤ deriv β s' := hβ_der_nn s'
            have hTlt : c₀ < T_ret h2 h3 hb (Ψ_inv h3 hb p.1) := hc₀_lt_T (Ψ_inv h3 hb p.1)
            dsimp [σ_s]; nlinarith
          have hh_θ_pos : 0 < h_θ := by
            have hm := ramp_mem_Icc (4 * (s' - 1 / 8))
            have h1 := hΨi_der p.1
            have h0 : 0 ≤ ρ s' := hm.1
            have hle : ρ s' ≤ 1 := hm.2
            dsimp [h_θ]
            by_cases hρ0 : ρ s' = 0
            · rw [hρ0]; norm_num
            · have : 0 < ρ s' := lt_of_le_of_ne h0 (Ne.symm hρ0)
              nlinarith
          have hdisj : σ_θ * h_s = 0 := by
            by_cases hs_half : s' < 1 / 2
            · simp [σ_θ, hβ_zero s' hs_half.le]
            · push Not at hs_half
              have hev_ρ : ρ =ᶠ[𝓝 s'] fun _ => (1 : ℝ) := by
                filter_upwards [Ioi_mem_nhds (show (3 / 8 : ℝ) < s' by linarith)] with t ht
                exact hρ_one t ht.le
              have hdρ : deriv ρ s' = 0 := by rw [hev_ρ.deriv_eq]; simp
              simp [h_s, hdρ]
          have hfd_fst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
            hasFDerivAt_fst
          have hfd_snd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
            hasFDerivAt_snd
          have hfd_σ : HasFDerivAt σk
              (σ_θ • ContinuousLinearMap.fst ℝ ℝ ℝ + σ_s • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
            have hf1 : HasFDerivAt (fun q : ℝ × ℝ => c₀ * (q.2 - (k : ℝ)))
                (c₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
              (hfd_snd.sub_const (k : ℝ)).const_mul c₀
            have hf2 : HasFDerivAt (fun q : ℝ × ℝ => β (q.2 - (k : ℝ)))
                (deriv β s' • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
              have hb' := hβ_at.hasDerivAt.comp_hasFDerivAt p (hfd_snd.sub_const (k : ℝ))
              exact hb'.congr_fderiv (by ext v <;> simp [mul_comm])
            have hf3 : HasFDerivAt (fun q : ℝ × ℝ => T_ret h2 h3 hb (Ψ_inv h3 hb q.1) - c₀)
                (a • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
              have ht' := ((hTΨi_c1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)) p.1).hasDerivAt.comp_hasFDerivAt p hfd_fst
              exact (ht'.sub_const c₀).congr_fderiv (by ext v <;> simp [a, mul_comm])
            refine (hf1.add (hf2.mul hf3)).congr_fderiv ?_
            refine ContinuousLinearMap.ext fun v => ?_
            change (c₀ * v.2 + (β (p.2 - (k : ℝ)) * (a * v.1) +
              (T_ret h2 h3 hb (Ψ_inv h3 hb p.1) - c₀) * (deriv β s' * v.2))) =
              σ_θ * v.1 + σ_s * v.2
            dsimp only [σ_θ, σ_s, s']; ring
          have hfd_h : HasFDerivAt hk
              (h_θ • ContinuousLinearMap.fst ℝ ℝ ℝ + h_s • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
            have hf1 : HasFDerivAt (fun q : ℝ × ℝ => ρ (q.2 - (k : ℝ)))
                (deriv ρ s' • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
              have hr' := hρ_at.hasDerivAt.comp_hasFDerivAt p (hfd_snd.sub_const (k : ℝ))
              exact hr'.congr_fderiv (by ext v <;> simp [mul_comm])
            have hf2 : HasFDerivAt (fun q : ℝ × ℝ => Ψ_inv h3 hb q.1)
                (deriv (Ψ_inv h3 hb) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
              have hp' := ((hΨi_c1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)) p.1).hasDerivAt.comp_hasFDerivAt p hfd_fst
              exact hp'.congr_fderiv (by ext v <;> simp [mul_comm])
            refine (((hasFDerivAt_const (1 : ℝ) p |>.sub hf1).mul hfd_fst).add
              (hf1.mul hf2)).congr_fderiv ?_
            ext v <;> (simp [h_θ, h_s]; ring)
          rw [(hfd_σ.prodMk hfd_h).fderiv]
          intro v₁ v₂ hv
          have heq1 : σ_θ * (v₁.1 - v₂.1) + σ_s * (v₁.2 - v₂.2) = 0 := by
            have := congrArg Prod.fst hv
            change σ_θ * v₁.1 + σ_s * v₁.2 = σ_θ * v₂.1 + σ_s * v₂.2 at this
            linarith
          have heq2 : h_θ * (v₁.1 - v₂.1) + h_s * (v₁.2 - v₂.2) = 0 := by
            have := congrArg Prod.snd hv
            change h_θ * v₁.1 + h_s * v₁.2 = h_θ * v₂.1 + h_s * v₂.2 at this
            linarith
          have hdet_ne : σ_s * h_θ ≠ 0 := (mul_pos hσ_s_pos hh_θ_pos).ne'
          have hdx : (σ_s * h_θ) * (v₁.1 - v₂.1) = 0 := by
            calc (σ_s * h_θ) * (v₁.1 - v₂.1)
                = (σ_s * h_θ - σ_θ * h_s) * (v₁.1 - v₂.1) := by rw [hdisj, sub_zero]
              _ = σ_s * (h_θ * (v₁.1 - v₂.1) + h_s * (v₁.2 - v₂.2)) -
                    h_s * (σ_θ * (v₁.1 - v₂.1) + σ_s * (v₁.2 - v₂.2)) := by ring
              _ = 0 := by rw [heq1, heq2]; ring
          have hdx0 : v₁.1 - v₂.1 = 0 := (mul_eq_zero.mp hdx).resolve_left hdet_ne
          have hdy0 : v₁.2 - v₂.2 = 0 := by
            rw [hdx0, mul_zero, zero_add] at heq1
            exact (mul_eq_zero.mp heq1).resolve_left hσ_s_pos.ne'
          exact Prod.ext (sub_eq_zero.mp hdx0) (sub_eq_zero.mp hdy0))
      exact ⟨hloc.1.congr_of_eventuallyEq hev, by rw [hev.mfderiv_eq]; exact hloc.2⟩
  -- Range equality `Set.range F = suspension c Hs`
  have hrange : Set.range F = suspension c Hs := by
    rw [suspension_eq_ret hf h1 h2 h3 hb]
    ext x; constructor
    · rintro ⟨p, rfl⟩
      have hs' : p.2 - (⌊p.2⌋ : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le p.2), by linarith [Int.lt_floor_add_one p.2]⟩
      exact ⟨h₀ (p.1, p.2 - (⌊p.2⌋ : ℝ)), σ₀ (p.1, p.2 - (⌊p.2⌋ : ℝ)),
        hσ₀_bounds _ hs', rfl⟩
    · rintro ⟨η, t, ht, rfl⟩
      by_cases hfull : t = T_ret h2 h3 hb η
      · refine ⟨(Ψ_map h3 hb η, 0), ?_⟩
        change c.flow (σ₀ (Ψ_map h3 hb η, 0 - (⌊(0 : ℝ)⌋ : ℝ)))
          (c.chart 0 (h₀ (Ψ_map h3 hb η, 0 - (⌊(0 : ℝ)⌋ : ℝ)),
            Hs 0 (h₀ (Ψ_map h3 hb η, 0 - (⌊(0 : ℝ)⌋ : ℝ))))) =
          c.flow t (c.chart 0 (η, Hs 0 η))
        have hσ0 : σ₀ (Ψ_map h3 hb η, 0 - (⌊(0 : ℝ)⌋ : ℝ)) = 0 := by
          simp [σ₀, hβ_zero 0 (by norm_num)]
        have hh0 : h₀ (Ψ_map h3 hb η, 0 - (⌊(0 : ℝ)⌋ : ℝ)) = Ψ_map h3 hb η := by
          simp [h₀, hρ_zero 0 (by norm_num)]
        rw [hσ0, hh0, (hf.2.2.1 _).2.1, hfull, (hret η).2]
      · have ht_lt : t < T_ret h2 h3 hb η := lt_of_le_of_ne ht.2 hfull
        by_cases hlow : t ≤ c₀ / 2
        · set s' : ℝ := t / c₀
          have hs'_mem : s' ∈ Icc (0 : ℝ) (1 / 2) :=
            ⟨div_nonneg ht.1 hc₀_pos.le, by rw [div_le_iff₀ hc₀_pos]; linarith⟩
          -- `θ ↦ h₀ (θ, s')` is strictly increasing, continuous, and unbounded, hence surjective!
          have hsurj : ∃ θ, h₀ (θ, s') = η := by
            have hcont : Continuous (fun θ => h₀ (θ, s')) := by
              change Continuous (fun θ => (1 - ρ s') * θ + ρ s' * Ψ_inv h3 hb θ)
              exact (continuous_const.mul continuous_id).add
                (continuous_const.mul (Ψ_inv_continuous h3 hb))
            have hadd : ∀ θ (k : ℤ), h₀ (θ + (k : ℝ), s') = h₀ (θ, s') + (k : ℝ) := fun θ k => by
              dsimp [h₀]; rw [Ψ_inv_add_int h3 hb]; ring
            set K : ℤ := ⌈|η - h₀ (0, s')|⌉ + 1
            have ha : h₀ ((-K : ℤ), s') ≤ η := by
              have := hadd 0 (-K); simp only [zero_add] at this; rw [this]
              have : (K : ℝ) ≥ |η - h₀ (0, s')| + 1 := by
                have := Int.le_ceil |η - h₀ (0, s')|; push_cast [K]; linarith
              push_cast; linarith [neg_abs_le (η - h₀ (0, s'))]
            have hb' : η ≤ h₀ ((K : ℤ), s') := by
              have := hadd 0 K; simp only [zero_add] at this; rw [this]
              have : (K : ℝ) ≥ |η - h₀ (0, s')| + 1 := by
                have := Int.le_ceil |η - h₀ (0, s')|; push_cast [K]; linarith
              linarith [le_abs_self (η - h₀ (0, s'))]
            obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc
              (show ((-K : ℤ) : ℝ) ≤ (K : ℤ) by
                have hK0 : (0 : ℝ) ≤ K := by
                  have := Int.le_ceil |η - h₀ (0, s')|
                  push_cast [K]; linarith [abs_nonneg (η - h₀ (0, s'))]
                push_cast; linarith)
              hcont.continuousOn ⟨ha, hb'⟩
            exact ⟨θ, hθ⟩
          obtain ⟨θ, hθ⟩ := hsurj
          have hfl : ⌊s'⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; exact hs'_mem.1, by norm_num; linarith [hs'_mem.2]⟩
          refine ⟨(θ, s'), ?_⟩
          dsimp only [F, F₀]; rw [hfl]; simp only [Int.cast_zero, sub_zero]
          have hσ : σ₀ (θ, s') = t := by
            simp [σ₀, hβ_zero s' hs'_mem.2, s', mul_div_cancel₀ _ hc₀_pos.ne']
          rw [hσ, hθ]
        · push_neg at hlow
          set θ : ℝ := Ψ_map h3 hb η
          have hΨiθ : Ψ_inv h3 hb θ = η := Ψ_inv_Ψ_map h3 hb η
          let g : ℝ → ℝ := fun s => c₀ * s + β s * (T_ret h2 h3 hb η - c₀)
          have hg_c : Continuous g := (continuous_const.mul continuous_id).add
            (hβ_c1.continuous.mul continuous_const)
          have hg_lo : g (1 / 2) ≤ t := by dsimp [g]; rw [hβ_zero _ le_rfl]; linarith
          have hg_hi : t ≤ g 1 := by
            simp only [g, hβ_one _ (by norm_num : (7 / 8 : ℝ) ≤ 1), one_mul, mul_one]; linarith
          obtain ⟨s', hs'_mem, hgs'⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
            hg_c.continuousOn ⟨hg_lo, hg_hi⟩
          have hs'_lt : s' < 1 := by
            by_contra hge; push_neg at hge
            have : s' = 1 := le_antisymm hs'_mem.2 hge
            rw [this] at hgs'; simp [g, hβ_one _ (by norm_num : (7 / 8 : ℝ) ≤ 1)] at hgs'
            linarith
          have hfl : ⌊s'⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hs'_mem.1], by norm_num; exact hs'_lt⟩
          refine ⟨(θ, s'), ?_⟩
          dsimp only [F, F₀]; rw [hfl]; simp only [Int.cast_zero, sub_zero]
          have hh : h₀ (θ, s') = η := by simp [h₀, hρ_one s' (by linarith [hs'_mem.1]), hΨiθ]
          have hσ : σ₀ (θ, s') = t := by
            change c₀ * s' + β s' * (T_ret h2 h3 hb (Ψ_inv h3 hb θ) - c₀) = t
            rw [hΨiθ]; exact hgs'
          rw [hh, hσ]
  -- Exact injectivity modulo `ℤ × ℤ`
  have hinj_mod : ∀ p₁ p₂ : ℝ × ℝ, F p₁ = F p₂ ↔ same p₁.1 p₂.1 ∧ same p₁.2 p₂.2 := by
    intro p₁ p₂; constructor
    · intro hFeq
      set s₁ : ℝ := p₁.2 - (⌊p₁.2⌋ : ℝ)
      set s₂ : ℝ := p₂.2 - (⌊p₂.2⌋ : ℝ)
      have hs₁ : s₁ ∈ Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le p₁.2), by linarith [Int.lt_floor_add_one p₁.2]⟩
      have hs₂ : s₂ ∈ Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le p₂.2), by linarith [Int.lt_floor_add_one p₂.2]⟩
      set h₁ := h₀ (p₁.1, s₁); set h₂ := h₀ (p₂.1, s₂)
      set t₁ := σ₀ (p₁.1, s₁); set t₂ := σ₀ (p₂.1, s₂)
      have ht₁ := hσ₀_lt (p₁.1, s₁) hs₁
      have ht₂ := hσ₀_lt (p₂.1, s₂) hs₂
      have hf_eq : c.flow t₁ (c.chart 0 (h₁, Hs 0 h₁)) = c.flow t₂ (c.chart 0 (h₂, Hs 0 h₂)) := hFeq
      -- First prove `t₁ = t₂` using `first c 0 _ (T_ret _)`!
      have ht_eq : t₁ = t₂ := by
        rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
        · exfalso
          have hdom1 := hσ₀_dom (p₁.1, s₁) ⟨hs₁.1, hs₁.2.le⟩
          have hdom2 := hσ₀_dom (p₂.1, s₂) ⟨hs₂.1, hs₂.2.le⟩
          have hdom_neg : (-t₁, c.flow t₁ (c.chart 0 (h₁, Hs 0 h₁))) ∈ c.dom :=
            (hf.2.2.2 t₁ _ hdom1 (-t₁)).1.mpr (by simpa using (hf.2.2.1 _).1)
          have hcoc2 := hf.2.2.2 t₂ _ hdom2 (-t₁)
          have hdom_diff : (t₂ - t₁, c.chart 0 (h₂, Hs 0 h₂)) ∈ c.dom :=
            (hf.2.2.1 _).2.2.out (hf.2.2.1 _).1 hdom2 ⟨by linarith, by linarith⟩
          have hhit : c.flow (t₂ - t₁) (c.chart 0 (h₂, Hs 0 h₂)) ∈ c.sectionSet 0 := by
            have := hcoc2.2 (by simpa [sub_eq_add_neg] using hdom_diff)
            rw [← hf_eq] at this
            have hback := (hf.2.2.2 t₁ _ hdom1 (-t₁)).2 (by simpa using (hf.2.2.1 _).1)
            rw [add_neg_cancel, (hf.2.2.1 _).2.1] at hback
            rw [show t₂ - t₁ = t₂ + (-t₁) by ring, ← this, hback]
            exact (hs 0 (h₁, Hs 0 h₁) (hHs.1 0 h₁).2).2.1.self_of_nhds
          exact (hret h₂).1.2.2.2 (t₂ - t₁) ⟨by linarith, by linarith⟩ hhit
        · exact heq
        · exfalso
          have hdom1 := hσ₀_dom (p₁.1, s₁) ⟨hs₁.1, hs₁.2.le⟩
          have hdom2 := hσ₀_dom (p₂.1, s₂) ⟨hs₂.1, hs₂.2.le⟩
          have hcoc1 := hf.2.2.2 t₁ _ hdom1 (-t₂)
          have hdom_diff : (t₁ - t₂, c.chart 0 (h₁, Hs 0 h₁)) ∈ c.dom :=
            (hf.2.2.1 _).2.2.out (hf.2.2.1 _).1 hdom1 ⟨by linarith, by linarith⟩
          have hhit : c.flow (t₁ - t₂) (c.chart 0 (h₁, Hs 0 h₁)) ∈ c.sectionSet 0 := by
            have := hcoc1.2 (by simpa [sub_eq_add_neg] using hdom_diff)
            rw [hf_eq] at this
            have hback := (hf.2.2.2 t₂ _ hdom2 (-t₂)).2 (by simpa using (hf.2.2.1 _).1)
            rw [add_neg_cancel, (hf.2.2.1 _).2.1] at hback
            rw [show t₁ - t₂ = t₁ + (-t₂) by ring, ← this, hback]
            exact (hs 0 (h₂, Hs 0 h₂) (hHs.1 0 h₂).2).2.1.self_of_nhds
          exact (hret h₁).1.2.2.2 (t₁ - t₂) ⟨by linarith, by linarith⟩ hhit
      -- Apply `c.flow (-t₁)` to get `c.chart 0 (h₁, Hs 0 h₁) = c.chart 0 (h₂, Hs 0 h₂)`
      have hchart_eq : c.chart 0 (h₁, Hs 0 h₁) = c.chart 0 (h₂, Hs 0 h₂) := by
        have hdom1 := hσ₀_dom (p₁.1, s₁) ⟨hs₁.1, hs₁.2.le⟩
        have hdom2 : (t₁, c.chart 0 (h₂, Hs 0 h₂)) ∈ c.dom := by
          rw [ht_eq]; exact hσ₀_dom (p₂.1, s₂) ⟨hs₂.1, hs₂.2.le⟩
        have h1' := (hf.2.2.2 t₁ _ hdom1 (-t₁)).2 (by simpa using (hf.2.2.1 _).1)
        have h2' := (hf.2.2.2 t₁ _ hdom2 (-t₁)).2 (by simpa using (hf.2.2.1 _).1)
        rw [add_neg_cancel, (hf.2.2.1 _).2.1] at h1' h2'
        rw [← h1', ← h2']; congr 1; rw [ht_eq] at hf_eq ⊢; exact hf_eq
      have hsame_h : same h₁ h₂ :=
        ((hs 0 (h₁, Hs 0 h₁) (hHs.1 0 h₁).2).1 (h₂, Hs 0 h₂) (hHs.1 0 h₂).2).mp hchart_eq |>.1
      by_cases hlow : t₁ ≤ c₀ / 2
      · have hs₁_le : s₁ ≤ 1 / 2 := by
          by_contra hgt; push_neg at hgt
          have : c₀ / 2 < t₁ := by
            dsimp [t₁, σ₀]; have := (ramp_mem_Icc (8 / 3 * (s₁ - 1 / 2))).1
            nlinarith [hc₀_lt_T (Ψ_inv h3 hb p₁.1)]
          linarith
        have hs₂_le : s₂ ≤ 1 / 2 := by
          by_contra hgt; push_neg at hgt
          have : c₀ / 2 < t₂ := by
            dsimp [t₂, σ₀]; have := (ramp_mem_Icc (8 / 3 * (s₂ - 1 / 2))).1
            nlinarith [hc₀_lt_T (Ψ_inv h3 hb p₂.1)]
          linarith
        have hs_eq : s₁ = s₂ := by
          have ht1' : t₁ = c₀ * s₁ := by simp [t₁, σ₀, hβ_zero s₁ hs₁_le]
          have ht2' : t₂ = c₀ * s₂ := by simp [t₂, σ₀, hβ_zero s₂ hs₂_le]
          exact mul_left_cancel₀ hc₀_pos.ne' (ht1'.symm.trans (ht_eq.trans ht2'))
        have hsame2 : same p₁.2 p₂.2 := ⟨⌊p₂.2⌋ - ⌊p₁.2⌋, by push_cast; linarith⟩
        obtain ⟨m, hm⟩ := hsame_h
        have hmono : StrictMono (fun θ => h₀ (θ, s₁)) := by
          intro a b' hab
          have hm1 := ramp_mem_Icc (4 * (s₁ - 1 / 8))
          have hψ := Ψ_inv_strictMono h3 hb hab
          have hr0 : 0 ≤ ρ s₁ := hm1.1
          have hr1 : ρ s₁ ≤ 1 := hm1.2
          change (1 - ρ s₁) * a + ρ s₁ * Ψ_inv h3 hb a < (1 - ρ s₁) * b' + ρ s₁ * Ψ_inv h3 hb b'
          by_cases hρ0 : ρ s₁ = 0
          · rw [hρ0]; linarith
          · have : 0 < ρ s₁ := lt_of_le_of_ne hr0 (Ne.symm hρ0)
            nlinarith
        have h1eq : h₀ (p₁.1 + (m : ℝ), s₁) = h₀ (p₂.1, s₁) := by
          rw [show h₀ (p₁.1 + (m : ℝ), s₁) = h₁ + (m : ℝ) by dsimp [h₀, h₁]; rw [Ψ_inv_add_int h3 hb]; ring,
              ← hm]
          change h₀ (p₂.1, s₂) = h₀ (p₂.1, s₁); rw [hs_eq]
        exact ⟨⟨m, hmono.injective h1eq |>.symm⟩, hsame2⟩
      · push_neg at hlow
        have hs₁_gt : 1 / 2 < s₁ := by
          by_contra hle; push_neg at hle
          have : t₁ ≤ c₀ / 2 := by simp [t₁, σ₀, hβ_zero s₁ hle]; nlinarith
          linarith
        have hs₂_gt : 1 / 2 < s₂ := by
          by_contra hle; push_neg at hle
          have : t₂ ≤ c₀ / 2 := by simp [t₂, σ₀, hβ_zero s₂ hle]; nlinarith
          linarith
        have hh₁ : h₁ = Ψ_inv h3 hb p₁.1 := by simp [h₁, h₀, hρ_one s₁ (by linarith)]
        have hh₂ : h₂ = Ψ_inv h3 hb p₂.1 := by simp [h₂, h₀, hρ_one s₂ (by linarith)]
        obtain ⟨m, hm⟩ := hsame_h
        have hsame1 : same p₁.1 p₂.1 := by
          refine ⟨m, ?_⟩
          have := congrArg (Ψ_map h3 hb) hm
          rw [hh₁, hh₂, Ψ_map_add_int h3 hb, Ψ_map_Ψ_inv, Ψ_map_Ψ_inv] at this
          exact this
        have hT_eq : T_ret h2 h3 hb (Ψ_inv h3 hb p₁.1) = T_ret h2 h3 hb (Ψ_inv h3 hb p₂.1) := by
          rw [← hh₁, ← hh₂, hm, T_ret_add_int hf hs h1 h2 h3 hb]
        have hs_mono : StrictMono (fun s => c₀ * s + β s * (T_ret h2 h3 hb (Ψ_inv h3 hb p₁.1) - c₀)) := by
          intro a b' hab
          have := hβ_mono hab.le; have := hc₀_lt_T (Ψ_inv h3 hb p₁.1); nlinarith
        have hs_eq : s₁ = s₂ := hs_mono.injective (by
          change t₁ = c₀ * s₂ + β s₂ * (T_ret h2 h3 hb (Ψ_inv h3 hb p₁.1) - c₀)
          rw [hT_eq]; exact ht_eq)
        have hsame2 : same p₁.2 p₂.2 := by
          refine ⟨⌊p₂.2⌋ - ⌊p₁.2⌋, ?_⟩
          have hs_eq' : p₁.2 - (⌊p₁.2⌋ : ℝ) = p₂.2 - (⌊p₂.2⌋ : ℝ) := hs_eq
          push_cast; linarith
        exact ⟨hsame1, hsame2⟩
    · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      have h1' : p₂ = (p₁.1 + (k₁ : ℝ), p₁.2 + (k₂ : ℝ)) := Prod.ext hk₁ hk₂
      rw [h1', show F (p₁.1 + (k₁ : ℝ), p₁.2 + (k₂ : ℝ)) = F (p₁.1 + (k₁ : ℝ), p₁.2) from
          hF_per2 (p₁.1 + (k₁ : ℝ), p₁.2) k₂, hF_per1 p₁ k₁]
  refine ⟨⟨F, hrange, fun p => (hF_c1_imm p).1.contMDiffWithinAt,
    fun p => (hF_c1_imm p).2, hinj_mod⟩,
    suspension_invariant hf hs h1 h2 h3 hb⟩

/-! ### Certificate assembly -/

theorem H_star_certificate (hf : isFlow c V) (hs : sections c V) (h1 : firstHits c)
    (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) :
    certificate c d V b (H_star h3 hb) := by
  set Hs := H_star h3 hb
  set hHs := H_star_admissible h3 hb
  refine ⟨fun A hA => ⟨T_op_raw h3 hb A hA,
    ⟨T_op_raw_admissible h3 hb hA, T_op_raw_step h3 hb hA⟩,
    fun B hB => step_unique h3 hb hA hB.2 (T_op_raw_step h3 hb hA)⟩, ?_⟩
  refine ⟨G_seq h3 hb, G_seq_zero h3 hb,
    fun j => ⟨G_seq_admissible h3 hb j, G_seq_step h3 hb j⟩, ?_⟩
  obtain ⟨hlo, hhi, herr⟩ := G_seq_supNorm_bounds h3 hb
  refine ⟨hlo, hhi, herr, fun i θ => ?_⟩
  have hmem_iff : c.chart i (θ, 0) ∈ suspension c Hs ↔ Hs i θ = 0 := by
    constructor
    · intro hmem
      have hsec : c.chart i (θ, 0) ∈ c.sectionSet i := (hs i (θ, 0) (by simp [inside])).2.1.self_of_nhds
      have htr : c.chart i (θ, 0) ∈ trace c Hs i := by
        rw [← suspension_inter_sectionSet hf hs h1 h2 h3 hb i]; exact ⟨hmem, hsec⟩
      obtain ⟨φ, hφ⟩ := htr
      obtain ⟨hsame, heq⟩ := ((hs i (θ, 0) (by simp [inside])).1 (φ, Hs i φ) (hHs.1 i φ).2).mp hφ.symm
      obtain ⟨k, hk⟩ := hsame
      change φ = θ + (k : ℝ) at hk
      change (0 : S × U) = Hs i φ at heq
      rw [hk] at heq
      change (0 : S × U) = H_star h3 hb i (θ + (k : ℝ)) at heq
      rw [admissible_per_int hHs i θ k] at heq
      exact heq.symm
    · intro h0
      have hsec : c.chart i (θ, 0) ∈ c.sectionSet i := (hs i (θ, 0) (by simp [inside])).2.1.self_of_nhds
      have htr : c.chart i (θ, 0) ∈ trace c Hs i := ⟨θ, by simp [h0]⟩
      rw [← suspension_inter_sectionSet hf hs h1 h2 h3 hb i] at htr
      exact htr.1
  refine ⟨hmem_iff, fun I h0I _ => ⟨fun h => hmem_iff.mp (by simpa [(hf.2.2.1 _).2.1] using h 0 h0I),
    fun h t _ => (suspension_invariant hf hs h1 h2 h3 hb _ (hmem_iff.mpr h) t).2⟩, ?_⟩
  intro j hlt T _ hTit hxT
  obtain ⟨γ, hγ_it, hγ0⟩ := hTit _ hxT
  have hx_susp : c.chart i (θ, 0) ∈ suspension c Hs :=
    (itinerary_properties hf hs h1 h2 h3 hb hγ_it).1 ⟨0, hγ0⟩
  have hH0 : Hs i θ = 0 := hmem_iff.mp hx_susp
  have hbdd : ∀ k t, ‖(Hs - G_seq h3 hb j) k t‖ ≤ 2 := fun k t =>
    (norm_sub_le _ _).trans (by linarith [(hHs.1 k t).2, (G_seq_admissible h3 hb j).1 k t |>.2])
  have hle : ‖G_seq h3 hb j i θ‖ ≤ supNorm (Hs - G_seq h3 hb j) := by
    have := norm_le_supNorm hbdd i θ
    simpa [Pi.sub_apply, hH0] using this
  linarith [herr j]

end Circuit32.Proof
