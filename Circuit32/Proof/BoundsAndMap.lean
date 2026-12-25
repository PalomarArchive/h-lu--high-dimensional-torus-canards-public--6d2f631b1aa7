module

public import Circuit32.Statement
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Bounds, implicit angular lift, and graph transform for `Circuit32.theorem_3_2`

Layer 1 of the proof of Theorem 3.2:
1. Positivity and algebraic consequences of `estimates d b` and `b.tests`
   (working uniformly for arbitrary `[NeZero n]` and possibly 0-dimensional `S, U`).
2. Global MVT/Lipschitz/periodicity estimates for `d.f` and `d.ab` on `inside`.
3. Unique implicit angular lift `Θ_of`, its inverse `Θ_inv`, and Lipschitz bounds.
4. Graph transform `T_op_raw`, preservation of `admissible b.p`, `step` uniqueness.
5. Complete metric space `AdmissibleSpace` (via `Fin n → ℝ →ᵇ S × U`), `b.q`-contraction,
   Banach fixed point `H_star`, Picard iterates `G_seq`, and error bounds (3.7).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped Manifold BoundedContinuousFunction

namespace Circuit32.Proof

/-- Slope contraction factor from the last inequality of `Bounds.tests`. -/
def qSlope (b : Bounds) : ℝ :=
  (b.D * (b.mHi + b.p * b.J) + b.p * b.J) / b.mLo

section BasicBounds

variable {n : ℕ} [NeZero n] {S U : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {d : Mixed n S U} {b : Bounds}

lemma inside_zero (θ : ℝ) : inside (S := S) (U := U) (θ, (0 : S × U)) := by
  simp [inside]

lemma inside_iff {w : Point S U} : inside w ↔ w.2 ∈ closedBall (0 : S × U) 1 := by
  simp [inside, Metric.mem_closedBall, dist_zero_right]

lemma norm_fst_le_of_pair {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    {z : α × β} {r : ℝ} (h : ‖z‖ ≤ r) : ‖z.1‖ ≤ r :=
  (le_max_left _ _).trans h

lemma norm_snd_le_of_pair {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    {z : α × β} {r : ℝ} (h : ‖z‖ ≤ r) : ‖z.2‖ ≤ r :=
  (le_max_right _ _).trans h

lemma bounds_alpha_pos (h3 : estimates d b) : 0 < b.α := h3.1

lemma bounds_alpha_le_beta (h3 : estimates d b) : b.α ≤ b.β := by
  have h := (h3.2 0 (0, (0 : S × U)) (inside_zero 0)).2.2.2.2.1
  exact h.1.trans h.2

lemma bounds_beta_pos (h3 : estimates d b) : 0 < b.β :=
  lt_of_lt_of_le (bounds_alpha_pos h3) (bounds_alpha_le_beta h3)

lemma bounds_C_nonneg (h3 : estimates d b) : 0 ≤ b.C :=
  (norm_nonneg _).trans (h3.2 0 (0, (0 : S × U)) (inside_zero 0)).2.2.2.2.2.1

lemma bounds_r_nonneg (h3 : estimates d b) : 0 ≤ b.r :=
  (norm_nonneg _).trans (h3.2 0 (0, (0 : S × U)) (inside_zero 0)).2.2.2.2.2.2.1

lemma bounds_E_nonneg (h3 : estimates d b) : 0 ≤ b.E :=
  (norm_nonneg _).trans (h3.2 0 (0, (0 : S × U)) (inside_zero 0)).2.2.2.2.2.2.2.1

lemma bounds_D_nonneg (h3 : estimates d b) : 0 ≤ b.D :=
  (norm_nonneg _).trans (h3.2 0 (0, (0 : S × U)) (inside_zero 0)).2.2.2.2.2.2.2.2

lemma bounds_p_pos (hb : b.tests) : 0 < b.p := hb.1

lemma bounds_r_add_D_lt_one (hb : b.tests) : b.r + b.D < 1 := hb.2.1

lemma bounds_Cp_lt_one (hb : b.tests) : b.C * b.p < 1 :=
  lt_of_lt_of_le hb.2.2.1 (min_le_left _ _)

lemma bounds_Cp_lt_alpha (hb : b.tests) : b.C * b.p < b.α :=
  lt_of_lt_of_le hb.2.2.1 (min_le_right _ _)

lemma bounds_Cp_nonneg (h3 : estimates d b) (hb : b.tests) : 0 ≤ b.C * b.p :=
  mul_nonneg (bounds_C_nonneg h3) (bounds_p_pos hb).le

lemma bounds_one_sub_Cp_pos (hb : b.tests) : 0 < 1 - b.C * b.p :=
  sub_pos.mpr (bounds_Cp_lt_one hb)

lemma bounds_one_add_Cp_pos (h3 : estimates d b) (hb : b.tests) : 0 < 1 + b.C * b.p := by
  linarith [bounds_Cp_nonneg h3 hb]

lemma bounds_g_nonneg (h3 : estimates d b) (hb : b.tests) : 0 ≤ b.g :=
  div_nonneg (bounds_C_nonneg h3) (bounds_one_sub_Cp_pos hb).le

lemma bounds_m_pos (h3 : estimates d b) (hb : b.tests) : 0 < b.m :=
  div_pos (sub_pos.mpr (bounds_Cp_lt_alpha hb)) (bounds_one_add_Cp_pos h3 hb)

lemma bounds_m_le_M (h3 : estimates d b) (hb : b.tests) : b.m ≤ b.M := by
  unfold Bounds.m Bounds.M
  have h1 := bounds_one_sub_Cp_pos hb
  have h2 := bounds_one_add_Cp_pos h3 hb
  have h3' := bounds_alpha_le_beta h3
  have h4 := bounds_Cp_nonneg h3 hb
  have hα := bounds_alpha_pos h3
  have hαCp := bounds_Cp_lt_alpha hb
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

lemma bounds_M_pos (h3 : estimates d b) (hb : b.tests) : 0 < b.M :=
  lt_of_lt_of_le (bounds_m_pos h3 hb) (bounds_m_le_M h3 hb)

lemma bounds_mLo_pos (h3 : estimates d b) (hb : b.tests) : 0 < b.mLo :=
  lt_min zero_lt_one (bounds_m_pos h3 hb)

lemma bounds_mLo_le_one : b.mLo ≤ 1 := min_le_left _ _
lemma bounds_mLo_le_m : b.mLo ≤ b.m := min_le_right _ _
lemma bounds_one_le_mHi : 1 ≤ b.mHi := le_max_left _ _
lemma bounds_M_le_mHi : b.M ≤ b.mHi := le_max_right _ _

lemma bounds_mHi_pos : 0 < b.mHi := lt_of_lt_of_le zero_lt_one bounds_one_le_mHi

lemma bounds_J_nonneg (h3 : estimates d b) (hb : b.tests) : 0 ≤ b.J :=
  mul_nonneg (bounds_g_nonneg h3 hb) bounds_mHi_pos.le

lemma bounds_q_nonneg (h3 : estimates d b) (hb : b.tests) : 0 ≤ b.q := by
  unfold Bounds.q
  have hD := bounds_D_nonneg h3
  have hp := (bounds_p_pos hb).le
  have hg := bounds_g_nonneg h3 hb
  positivity

lemma bounds_q_lt_one (hb : b.tests) : b.q < 1 := hb.2.2.2.2.1

lemma bounds_slope_test (hb : b.tests) :
    b.E + b.D * b.p * b.mHi ≤ b.p * b.mLo := hb.2.2.2.1

lemma bounds_qSlope_nonneg (h3 : estimates d b) (hb : b.tests) : 0 ≤ qSlope b := by
  unfold qSlope
  have hD := bounds_D_nonneg h3
  have hp := (bounds_p_pos hb).le
  have hmHi := bounds_mHi_pos (b := b).le
  have hJ := bounds_J_nonneg h3 hb
  have hmLo := bounds_mLo_pos h3 hb
  positivity

lemma bounds_qSlope_lt_one (hb : b.tests) : qSlope b < 1 := hb.2.2.2.2.2

/-! ### Periodicity, partial derivatives, and MVT bounds for `d.f` and `d.ab` -/

lemma f_add_int (h3 : estimates d b) (i : Fin n) (θ : ℝ) (z : S × U) (hz : ‖z‖ ≤ 1) (k : ℤ) :
    d.f i (θ + (k : ℝ), z) = d.f i (θ, z) + (k : ℝ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hstep : d.f i ((θ + (m : ℝ)) + 1, z) = d.f i (θ + (m : ℝ), z) + 1 :=
      (h3.2 i (θ + (m : ℝ), z) hz).2.2.1
    have ih' : d.f i (θ + (m : ℝ), z) = d.f i (θ, z) + (m : ℝ) := by simpa using ih
    push_cast
    rw [show θ + ((m : ℝ) + 1) = (θ + (m : ℝ)) + 1 by ring, hstep, ih']; ring
  | pred m ih =>
    have hstep : d.f i ((θ + (-(m : ℝ) - 1)) + 1, z) = d.f i (θ + (-(m : ℝ) - 1), z) + 1 :=
      (h3.2 i (θ + (-(m : ℝ) - 1), z) hz).2.2.1
    have ih' : d.f i (θ + -(m : ℝ), z) = d.f i (θ, z) + -(m : ℝ) := by simpa using ih
    rw [show (θ + (-(m : ℝ) - 1)) + 1 = θ + -(m : ℝ) by ring] at hstep
    push_cast; linarith

lemma ab_add_int (h3 : estimates d b) (i : Fin n) (θ : ℝ) (z : S × U) (hz : ‖z‖ ≤ 1) (k : ℤ) :
    d.ab i (θ + (k : ℝ), z) = d.ab i (θ, z) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hstep : d.ab i ((θ + (m : ℝ)) + 1, z) = d.ab i (θ + (m : ℝ), z) :=
      (h3.2 i (θ + (m : ℝ), z) hz).2.2.2.1
    have ih' : d.ab i (θ + (m : ℝ), z) = d.ab i (θ, z) := by simpa using ih
    push_cast
    rw [show θ + ((m : ℝ) + 1) = (θ + (m : ℝ)) + 1 by ring, hstep, ih']
  | pred m ih =>
    have hstep : d.ab i ((θ + (-(m : ℝ) - 1)) + 1, z) = d.ab i (θ + (-(m : ℝ) - 1), z) :=
      (h3.2 i (θ + (-(m : ℝ) - 1), z) hz).2.2.2.1
    have ih' : d.ab i (θ + -(m : ℝ), z) = d.ab i (θ, z) := by simpa using ih
    rw [show (θ + (-(m : ℝ) - 1)) + 1 = θ + -(m : ℝ) by ring] at hstep
    push_cast; exact hstep.symm.trans ih'

lemma f_hasDerivAt_theta (h3 : estimates d b) (i : Fin n) (θ : ℝ) (z : S × U) (hz : ‖z‖ ≤ 1) :
    HasDerivAt (fun t => d.f i (t, z)) (deriv (fun t => d.f i (t, z)) θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t, z)) ((1 : ℝ), (0 : S × U)) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ z)
  have h2 := ((h3.2 i (θ, z) hz).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ h1
  exact h2.differentiableAt.hasDerivAt

lemma ab_hasDerivAt_theta (h3 : estimates d b) (i : Fin n) (θ : ℝ) (z : S × U) (hz : ‖z‖ ≤ 1) :
    HasDerivAt (fun t => d.ab i (t, z)) (deriv (fun t => d.ab i (t, z)) θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t, z)) ((1 : ℝ), (0 : S × U)) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ z)
  have h2 := ((h3.2 i (θ, z) hz).2.1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ h1
  exact h2.differentiableAt.hasDerivAt

lemma f_hasFDerivAt_z (h3 : estimates d b) (i : Fin n) (θ : ℝ) (z : S × U) (hz : ‖z‖ ≤ 1) :
    HasFDerivAt (fun u => d.f i (θ, u)) (fderiv ℝ (fun u => d.f i (θ, u)) z) z :=
  (((h3.2 i (θ, z) hz).1.differentiableAt (by norm_num)).hasFDerivAt.comp z
    ((hasFDerivAt_const θ z).prodMk (hasFDerivAt_id z))).differentiableAt.hasFDerivAt

lemma ab_hasFDerivAt_z (h3 : estimates d b) (i : Fin n) (θ : ℝ) (z : S × U) (hz : ‖z‖ ≤ 1) :
    HasFDerivAt (fun u => d.ab i (θ, u)) (fderiv ℝ (fun u => d.ab i (θ, u)) z) z :=
  (((h3.2 i (θ, z) hz).2.1.differentiableAt (by norm_num)).hasFDerivAt.comp z
    ((hasFDerivAt_const θ z).prodMk (hasFDerivAt_id z))).differentiableAt.hasFDerivAt

lemma f_fderiv_apply (h3 : estimates d b) (i : Fin n) (w : Point S U) (hw : inside w)
    (v : Point S U) :
    fderiv ℝ (d.f i) w v =
      v.1 * deriv (fun θ => d.f i (θ, w.2)) w.1 +
        fderiv ℝ (fun z => d.f i (w.1, z)) w.2 v.2 := by
  have hhd := ((h3.2 i w hw).1.differentiableAt (by norm_num)).hasFDerivAt
  have hdir : HasDerivAt (fun t : ℝ => (t, w.2)) ((1 : ℝ), (0 : S × U)) w.1 :=
    (hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2)
  have h1 : fderiv ℝ (d.f i) w (1, 0) = deriv (fun θ => d.f i (θ, w.2)) w.1 :=
    (hhd.comp_hasDerivAt w.1 hdir).deriv.symm
  have h2 : fderiv ℝ (d.f i) w (0, v.2) = fderiv ℝ (fun z => d.f i (w.1, z)) w.2 v.2 := by
    have hcomp := HasFDerivAt.comp (𝕜 := ℝ) w.2 hhd
      ((hasFDerivAt_const (𝕜 := ℝ) w.1 w.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) w.2))
    exact (congrArg (fun L : S × U →L[ℝ] ℝ => L v.2) hcomp.fderiv).symm
  have hdecomp : v = v.1 • ((1 : ℝ), (0 : S × U)) + (0, v.2) := by ext <;> simp
  conv_lhs => rw [hdecomp]
  rw [map_add, map_smul, h1, h2, smul_eq_mul]

lemma ab_fderiv_apply (h3 : estimates d b) (i : Fin n) (w : Point S U) (hw : inside w)
    (v : Point S U) :
    fderiv ℝ (d.ab i) w v =
      v.1 • deriv (fun θ => d.ab i (θ, w.2)) w.1 +
        fderiv ℝ (fun z => d.ab i (w.1, z)) w.2 v.2 := by
  have hhd := ((h3.2 i w hw).2.1.differentiableAt (by norm_num)).hasFDerivAt
  have hdir : HasDerivAt (fun t : ℝ => (t, w.2)) ((1 : ℝ), (0 : S × U)) w.1 :=
    (hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2)
  have h1 : fderiv ℝ (d.ab i) w (1, 0) = deriv (fun θ => d.ab i (θ, w.2)) w.1 :=
    (hhd.comp_hasDerivAt w.1 hdir).deriv.symm
  have h2 : fderiv ℝ (d.ab i) w (0, v.2) = fderiv ℝ (fun z => d.ab i (w.1, z)) w.2 v.2 := by
    have hcomp := HasFDerivAt.comp (𝕜 := ℝ) w.2 hhd
      ((hasFDerivAt_const (𝕜 := ℝ) w.1 w.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) w.2))
    exact (congrArg (fun L : S × U →L[ℝ] S × U => L v.2) hcomp.fderiv).symm
  have hdecomp : v = v.1 • ((1 : ℝ), (0 : S × U)) + (0, v.2) := by ext <;> simp
  conv_lhs => rw [hdecomp]
  rw [map_add, map_smul, h1, h2]

lemma f_theta_bounds (h3 : estimates d b) (i : Fin n) (z : S × U) (hz : ‖z‖ ≤ 1)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    b.α * (θ₂ - θ₁) ≤ d.f i (θ₂, z) - d.f i (θ₁, z) ∧
      d.f i (θ₂, z) - d.f i (θ₁, z) ≤ b.β * (θ₂ - θ₁) := by
  have hdiff : Differentiable ℝ (fun t => d.f i (t, z)) :=
    fun t => (f_hasDerivAt_theta h3 i t z hz).differentiableAt
  constructor
  · have hm : Monotone (fun t => d.f i (t, z) - b.α * t) :=
      monotone_of_deriv_nonneg (fun t => (hdiff t).sub (differentiableAt_id.const_mul b.α))
        fun t => by
          have hd : HasDerivAt (fun s => d.f i (s, z) - b.α * s)
              (deriv (fun s => d.f i (s, z)) t - b.α) t :=
            (f_hasDerivAt_theta h3 i t z hz).sub
              (((hasDerivAt_id t).const_mul b.α).congr_deriv (mul_one _))
          rw [hd.deriv]; linarith [(h3.2 i (t, z) hz).2.2.2.2.1.1]
    linarith [hm hθ]
  · have ha : Antitone (fun t => d.f i (t, z) - b.β * t) :=
      antitone_of_deriv_nonpos (fun t => (hdiff t).sub (differentiableAt_id.const_mul b.β))
        fun t => by
          have hd : HasDerivAt (fun s => d.f i (s, z) - b.β * s)
              (deriv (fun s => d.f i (s, z)) t - b.β) t :=
            (f_hasDerivAt_theta h3 i t z hz).sub
              (((hasDerivAt_id t).const_mul b.β).congr_deriv (mul_one _))
          rw [hd.deriv]; linarith [(h3.2 i (t, z) hz).2.2.2.2.1.2]
    linarith [ha hθ]

lemma f_z_lip (h3 : estimates d b) (i : Fin n) (θ : ℝ)
    {z₁ z₂ : S × U} (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1) :
    |d.f i (θ, z₁) - d.f i (θ, z₂)| ≤ b.C * ‖z₁ - z₂‖ := by
  have h := (convex_closedBall (0 : S × U) 1).norm_image_sub_le_of_norm_fderiv_le
    (f := fun z => d.f i (θ, z))
    (fun z hz => (f_hasFDerivAt_z h3 i θ z
      (by simpa [mem_closedBall, dist_zero_right] using hz)).differentiableAt)
    (fun z hz => (h3.2 i (θ, z)
      (by simpa [inside, mem_closedBall, dist_zero_right] using hz)).2.2.2.2.2.1)
    (by simpa [mem_closedBall, dist_zero_right] using hz₂)
    (by simpa [mem_closedBall, dist_zero_right] using hz₁)
  simpa [Real.norm_eq_abs] using h

lemma ab_theta_lip (h3 : estimates d b) (i : Fin n) (z : S × U) (hz : ‖z‖ ≤ 1)
    (θ₁ θ₂ : ℝ) :
    ‖d.ab i (θ₁, z) - d.ab i (θ₂, z)‖ ≤ b.E * |θ₁ - θ₂| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun t => d.ab i (t, z)) (s := univ)
    (fun t _ => (ab_hasDerivAt_theta h3 i t z hz).differentiableAt)
    (fun t _ => (h3.2 i (t, z) hz).2.2.2.2.2.2.2.1)
    convex_univ (mem_univ θ₂) (mem_univ θ₁)
  simpa [Real.norm_eq_abs] using h

lemma ab_z_lip (h3 : estimates d b) (i : Fin n) (θ : ℝ)
    {z₁ z₂ : S × U} (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1) :
    ‖d.ab i (θ, z₁) - d.ab i (θ, z₂)‖ ≤ b.D * ‖z₁ - z₂‖ :=
  (convex_closedBall (0 : S × U) 1).norm_image_sub_le_of_norm_fderiv_le
    (f := fun z => d.ab i (θ, z))
    (fun z hz => (ab_hasFDerivAt_z h3 i θ z
      (by simpa [mem_closedBall, dist_zero_right] using hz)).differentiableAt)
    (fun z hz => (h3.2 i (θ, z)
      (by simpa [inside, mem_closedBall, dist_zero_right] using hz)).2.2.2.2.2.2.2.2)
    (by simpa [mem_closedBall, dist_zero_right] using hz₂)
    (by simpa [mem_closedBall, dist_zero_right] using hz₁)

lemma ab_lip (h3 : estimates d b) (i : Fin n)
    {θ₁ θ₂ : ℝ} {z₁ z₂ : S × U} (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1) :
    ‖d.ab i (θ₁, z₁) - d.ab i (θ₂, z₂)‖ ≤ b.E * |θ₁ - θ₂| + b.D * ‖z₁ - z₂‖ := by
  calc ‖d.ab i (θ₁, z₁) - d.ab i (θ₂, z₂)‖
      = ‖(d.ab i (θ₁, z₁) - d.ab i (θ₂, z₁)) + (d.ab i (θ₂, z₁) - d.ab i (θ₂, z₂))‖ := by
        congr 1; abel
    _ ≤ ‖d.ab i (θ₁, z₁) - d.ab i (θ₂, z₁)‖ + ‖d.ab i (θ₂, z₁) - d.ab i (θ₂, z₂)‖ :=
        norm_add_le _ _
    _ ≤ b.E * |θ₁ - θ₂| + b.D * ‖z₁ - z₂‖ :=
        add_le_add (ab_theta_lip h3 i z₁ hz₁ θ₁ θ₂) (ab_z_lip h3 i θ₂ hz₁ hz₂)

lemma ab_norm_le_one (h3 : estimates d b) (hb : b.tests) (i : Fin n)
    (θ : ℝ) {z : S × U} (hz : ‖z‖ ≤ 1) :
    ‖d.ab i (θ, z)‖ ≤ 1 := by
  have h1 := (h3.2 i (θ, 0) (inside_zero θ)).2.2.2.2.2.2.1
  have h2 := ab_z_lip h3 i θ hz (by simp : ‖(0 : S × U)‖ ≤ 1)
  have h3' := bounds_r_add_D_lt_one hb
  have hD := bounds_D_nonneg h3
  calc ‖d.ab i (θ, z)‖
      = ‖d.ab i (θ, 0) + (d.ab i (θ, z) - d.ab i (θ, 0))‖ := by congr 1; abel
    _ ≤ ‖d.ab i (θ, 0)‖ + ‖d.ab i (θ, z) - d.ab i (θ, 0)‖ := norm_add_le _ _
    _ ≤ b.r + b.D * ‖z - 0‖ := add_le_add h1 h2
    _ = b.r + b.D * ‖z‖ := by rw [sub_zero]
    _ ≤ b.r + b.D * 1 := by gcongr
    _ ≤ 1 := by linarith

/-! ### Implicit angular lift `Θ_of` and its inverse `Θ_inv` -/

lemma admissible_norm_le {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (θ : ℝ) :
    ‖H i θ‖ ≤ 1 := (hH.1 i θ).2

lemma admissible_per {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (θ : ℝ) :
    H i (θ + 1) = H i θ := (hH.1 i θ).1

lemma admissible_per_int {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (θ : ℝ) (k : ℤ) :
    H i (θ + (k : ℝ)) = H i θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have ih' : H i (θ + (m : ℝ)) = H i θ := by simpa using ih
    push_cast
    rw [show θ + ((m : ℝ) + 1) = (θ + (m : ℝ)) + 1 by ring, admissible_per hH i, ih']
  | pred m ih =>
    have hstep := admissible_per hH i (θ + (-(m : ℝ) - 1))
    have ih' : H i (θ + -(m : ℝ)) = H i θ := by simpa using ih
    rw [show (θ + (-(m : ℝ) - 1)) + 1 = θ + -(m : ℝ) by ring] at hstep
    push_cast; exact hstep.symm.trans ih'

lemma admissible_lip {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (θ φ : ℝ) :
    ‖H i θ - H i φ‖ ≤ b.p * |θ - φ| := hH.2 i θ φ

lemma admissible_continuous (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) : Continuous (H i) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨b.p, (bounds_p_pos hb).le⟩) fun θ φ => ?_).continuous
  change dist (H i θ) (H i φ) ≤ b.p * dist θ φ
  rw [dist_eq_norm, Real.dist_eq]
  exact admissible_lip hH i θ φ

lemma pair_norm_le_one {H : Graphs n S U} (hH : admissible b.p H)
    (i : Fin n) (θ φ : ℝ) : ‖((H i θ).1, (H (i + 1) φ).2)‖ ≤ 1 :=
  max_le ((le_max_left ‖(H i θ).1‖ ‖(H i θ).2‖).trans (admissible_norm_le hH i θ))
    ((le_max_right ‖(H (i + 1) φ).1‖ ‖(H (i + 1) φ).2‖).trans (admissible_norm_le hH (i + 1) φ))

lemma phi_map_contracting (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (θ : ℝ) :
    ContractingWith ⟨b.C * b.p, bounds_Cp_nonneg h3 hb⟩
      (fun φ => d.f i (θ, (H i θ).1, (H (i + 1) φ).2)) := by
  refine ⟨by exact_mod_cast bounds_Cp_lt_one hb, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun φ₁ φ₂ => ?_
  rw [Real.dist_eq, Real.dist_eq]
  change |d.f i (θ, (H i θ).1, (H (i + 1) φ₁).2) - d.f i (θ, (H i θ).1, (H (i + 1) φ₂).2)| ≤
    b.C * b.p * |φ₁ - φ₂|
  have h1 := f_z_lip h3 i θ (pair_norm_le_one hH i θ φ₁) (pair_norm_le_one hH i θ φ₂)
  have h2 : ‖((H i θ).1, (H (i + 1) φ₁).2) - ((H i θ).1, (H (i + 1) φ₂).2)‖ ≤ b.p * |φ₁ - φ₂| := by
    rw [Prod.mk_sub_mk, sub_self]
    change max ‖(0 : S)‖ ‖(H (i + 1) φ₁).2 - (H (i + 1) φ₂).2‖ ≤ b.p * |φ₁ - φ₂|
    rw [norm_zero, max_eq_right (norm_nonneg _)]
    exact (norm_snd_le_of_pair (admissible_lip hH (i + 1) φ₁ φ₂))
  calc |d.f i (θ, (H i θ).1, (H (i + 1) φ₁).2) - d.f i (θ, (H i θ).1, (H (i + 1) φ₂).2)|
      ≤ b.C * ‖((H i θ).1, (H (i + 1) φ₁).2) - ((H i θ).1, (H (i + 1) φ₂).2)‖ := h1
    _ ≤ b.C * (b.p * |φ₁ - φ₂|) := mul_le_mul_of_nonneg_left h2 (bounds_C_nonneg h3)
    _ = b.C * b.p * |φ₁ - φ₂| := by ring

/-- Unique implicit angular lift `Θ` solving `φ = d.f i (θ, (H i θ).1, (H (i+1) φ).2)`. -/
def Θ_of (h3 : estimates d b) (hb : b.tests)
    (H : Graphs n S U) (hH : admissible b.p H) (i : Fin n) (θ : ℝ) : ℝ :=
  ContractingWith.fixedPoint _ (phi_map_contracting h3 hb hH i θ)

lemma Θ_of_eq (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (θ : ℝ) :
    d.f i (θ, (H i θ).1, (H (i + 1) (Θ_of h3 hb H hH i θ)).2) = Θ_of h3 hb H hH i θ :=
  (phi_map_contracting h3 hb hH i θ).fixedPoint_isFixedPt

lemma Θ_of_spec (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (θ φ : ℝ) :
    φ = d.f i (θ, (H i θ).1, (H (i + 1) φ).2) ↔ φ = Θ_of h3 hb H hH i θ := by
  constructor
  · intro h
    exact (phi_map_contracting h3 hb hH i θ).fixedPoint_unique h.symm
  · rintro rfl
    exact (Θ_of_eq h3 hb hH i θ).symm

lemma Θ_of_add_one (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (θ : ℝ) :
    Θ_of h3 hb H hH i (θ + 1) = Θ_of h3 hb H hH i θ + 1 := by
  symm
  refine (Θ_of_spec h3 hb hH i (θ + 1) (Θ_of h3 hb H hH i θ + 1)).mp ?_
  rw [admissible_per hH i θ, admissible_per hH (i + 1) (Θ_of h3 hb H hH i θ)]
  have hstep := (h3.2 i (θ, (H i θ).1, (H (i + 1) (Θ_of h3 hb H hH i θ)).2)
    (pair_norm_le_one hH i θ (Θ_of h3 hb H hH i θ))).2.2.1
  rw [hstep, Θ_of_eq h3 hb hH i θ]

lemma Θ_of_add_int (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (θ : ℝ) (k : ℤ) :
    Θ_of h3 hb H hH i (θ + (k : ℝ)) = Θ_of h3 hb H hH i θ + (k : ℝ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have ih' : Θ_of h3 hb H hH i (θ + (m : ℝ)) = Θ_of h3 hb H hH i θ + (m : ℝ) := by simpa using ih
    push_cast
    rw [show θ + ((m : ℝ) + 1) = (θ + (m : ℝ)) + 1 by ring, Θ_of_add_one h3 hb hH i, ih']; ring
  | pred m ih =>
    have hstep := Θ_of_add_one h3 hb hH i (θ + (-(m : ℝ) - 1))
    have ih' : Θ_of h3 hb H hH i (θ + -(m : ℝ)) = Θ_of h3 hb H hH i θ + -(m : ℝ) := by simpa using ih
    rw [show (θ + (-(m : ℝ) - 1)) + 1 = θ + -(m : ℝ) by ring] at hstep
    push_cast; linarith

lemma Θ_of_bounds (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    b.m * (θ₂ - θ₁) ≤ Θ_of h3 hb H hH i θ₂ - Θ_of h3 hb H hH i θ₁ ∧
      Θ_of h3 hb H hH i θ₂ - Θ_of h3 hb H hH i θ₁ ≤ b.M * (θ₂ - θ₁) := by
  set φ₁ := Θ_of h3 hb H hH i θ₁
  set φ₂ := Θ_of h3 hb H hH i θ₂
  set z₁ : S × U := ((H i θ₁).1, (H (i + 1) φ₁).2)
  set z₂ : S × U := ((H i θ₂).1, (H (i + 1) φ₂).2)
  have hz₁ : ‖z₁‖ ≤ 1 := pair_norm_le_one hH i θ₁ φ₁
  have hz₂ : ‖z₂‖ ≤ 1 := pair_norm_le_one hH i θ₂ φ₂
  have hdiff : φ₂ - φ₁ = (d.f i (θ₂, z₂) - d.f i (θ₁, z₂)) + (d.f i (θ₁, z₂) - d.f i (θ₁, z₁)) := by
    change Θ_of h3 hb H hH i θ₂ - Θ_of h3 hb H hH i θ₁ = _
    rw [← Θ_of_eq h3 hb hH i θ₂, ← Θ_of_eq h3 hb hH i θ₁]
    ring
  have htb := f_theta_bounds h3 i z₂ hz₂ hθ
  have hzd : |d.f i (θ₁, z₂) - d.f i (θ₁, z₁)| ≤ b.C * b.p * max (θ₂ - θ₁) |φ₂ - φ₁| := by
    have h1 := f_z_lip h3 i θ₁ hz₂ hz₁
    have h2 : ‖z₂ - z₁‖ ≤ b.p * max (θ₂ - θ₁) |φ₂ - φ₁| := by
      have hp := (bounds_p_pos hb).le
      refine max_le ?_ ?_
      · calc ‖(H i θ₂).1 - (H i θ₁).1‖
            ≤ ‖H i θ₂ - H i θ₁‖ := le_max_left _ _
          _ ≤ b.p * |θ₂ - θ₁| := admissible_lip hH i θ₂ θ₁
          _ = b.p * (θ₂ - θ₁) := by rw [abs_of_nonneg (sub_nonneg.mpr hθ)]
          _ ≤ b.p * max (θ₂ - θ₁) |φ₂ - φ₁| := mul_le_mul_of_nonneg_left (le_max_left _ _) hp
      · calc ‖(H (i + 1) φ₂).2 - (H (i + 1) φ₁).2‖
            ≤ ‖H (i + 1) φ₂ - H (i + 1) φ₁‖ := le_max_right _ _
          _ ≤ b.p * |φ₂ - φ₁| := admissible_lip hH (i + 1) φ₂ φ₁
          _ ≤ b.p * max (θ₂ - θ₁) |φ₂ - φ₁| := mul_le_mul_of_nonneg_left (le_max_right _ _) hp
    calc |d.f i (θ₁, z₂) - d.f i (θ₁, z₁)|
        ≤ b.C * ‖z₂ - z₁‖ := h1
      _ ≤ b.C * (b.p * max (θ₂ - θ₁) |φ₂ - φ₁|) := mul_le_mul_of_nonneg_left h2 (bounds_C_nonneg h3)
      _ = b.C * b.p * max (θ₂ - θ₁) |φ₂ - φ₁| := by ring
  have hzd_lo : -(b.C * b.p * max (θ₂ - θ₁) |φ₂ - φ₁|) ≤ d.f i (θ₁, z₂) - d.f i (θ₁, z₁) :=
    (abs_le.mp hzd).1
  have hzd_hi : d.f i (θ₁, z₂) - d.f i (θ₁, z₁) ≤ b.C * b.p * max (θ₂ - θ₁) |φ₂ - φ₁| :=
    (abs_le.mp hzd).2
  have hCp_nn := bounds_Cp_nonneg h3 hb
  have hnonneg : 0 ≤ φ₂ - φ₁ := by
    by_contra hlt
    push_neg at hlt
    have habs : |φ₂ - φ₁| = -(φ₂ - φ₁) := abs_of_neg hlt
    have hmax : max (θ₂ - θ₁) |φ₂ - φ₁| ≤ (θ₂ - θ₁) + (-(φ₂ - φ₁)) :=
      max_le (by linarith) (by linarith)
    have hineq : b.α * (θ₂ - θ₁) - b.C * b.p * ((θ₂ - θ₁) - (φ₂ - φ₁)) ≤ φ₂ - φ₁ := by
      have := mul_le_mul_of_nonneg_left hmax hCp_nn
      linarith
    have h1 := bounds_one_sub_Cp_pos hb
    have h2 := sub_pos.mpr (bounds_Cp_lt_alpha hb)
    nlinarith
  have hmax : max (θ₂ - θ₁) |φ₂ - φ₁| ≤ (θ₂ - θ₁) + (φ₂ - φ₁) := by
    rw [abs_of_nonneg hnonneg]
    exact max_le (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hmax hCp_nn
  constructor
  · have h1 := bounds_one_add_Cp_pos h3 hb
    unfold Bounds.m
    rw [div_mul_eq_mul_div, div_le_iff₀ h1]
    linarith
  · have h1 := bounds_one_sub_Cp_pos hb
    unfold Bounds.M
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    linarith

lemma Θ_of_strictMono (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) :
    StrictMono (Θ_of h3 hb H hH i) := by
  intro θ₁ θ₂ hθ
  have h := (Θ_of_bounds h3 hb hH i hθ.le).1
  have hm := bounds_m_pos h3 hb
  nlinarith

lemma Θ_of_continuous (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) :
    Continuous (Θ_of h3 hb H hH i) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨b.M, (bounds_M_pos h3 hb).le⟩) fun θ₁ θ₂ => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total θ₁ θ₂ with hle | hle
  · have hbds := Θ_of_bounds h3 hb hH i hle
    have hnn : 0 ≤ Θ_of h3 hb H hH i θ₂ - Θ_of h3 hb H hH i θ₁ :=
      (mul_nonneg (bounds_m_pos h3 hb).le (sub_nonneg.mpr hle)).trans hbds.1
    rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hbds.2
  · have hbds := Θ_of_bounds h3 hb hH i hle
    have hnn : 0 ≤ Θ_of h3 hb H hH i θ₁ - Θ_of h3 hb H hH i θ₂ :=
      (mul_nonneg (bounds_m_pos h3 hb).le (sub_nonneg.mpr hle)).trans hbds.1
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hbds.2

lemma Θ_of_bijective (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) :
    Function.Bijective (Θ_of h3 hb H hH i) := by
  refine ⟨(Θ_of_strictMono h3 hb hH i).injective, fun φ => ?_⟩
  have hm := bounds_m_pos h3 hb
  set a : ℝ := -(|φ - Θ_of h3 hb H hH i 0| / b.m)
  set c : ℝ := |φ - Θ_of h3 hb H hH i 0| / b.m
  have ha_le : a ≤ 0 := neg_nonpos.mpr (div_nonneg (abs_nonneg _) hm.le)
  have hc_ge : 0 ≤ c := div_nonneg (abs_nonneg _) hm.le
  have hfa : Θ_of h3 hb H hH i a ≤ φ := by
    have h := (Θ_of_bounds h3 hb hH i ha_le).1
    have hmul : b.m * (0 - a) = |φ - Θ_of h3 hb H hH i 0| := by
      dsimp [a]; rw [sub_neg_eq_add, zero_add, mul_div_cancel₀ _ hm.ne']
    linarith [neg_abs_le (φ - Θ_of h3 hb H hH i 0)]
  have hfc : φ ≤ Θ_of h3 hb H hH i c := by
    have h := (Θ_of_bounds h3 hb hH i hc_ge).1
    have hmul : b.m * (c - 0) = |φ - Θ_of h3 hb H hH i 0| := by
      dsimp [c]; rw [sub_zero, mul_div_cancel₀ _ hm.ne']
    linarith [le_abs_self (φ - Θ_of h3 hb H hH i 0)]
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (ha_le.trans hc_ge)
    (Θ_of_continuous h3 hb hH i).continuousOn ⟨hfa, hfc⟩
  exact ⟨θ, hθ⟩

/-- Inverse of the implicit angular lift `Θ_of`. -/
def Θ_inv (h3 : estimates d b) (hb : b.tests)
    (H : Graphs n S U) (hH : admissible b.p H) (i : Fin n) : ℝ → ℝ :=
  Function.surjInv (Θ_of_bijective h3 hb hH i).surjective

lemma Θ_of_Θ_inv (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (φ : ℝ) :
    Θ_of h3 hb H hH i (Θ_inv h3 hb H hH i φ) = φ :=
  Function.surjInv_eq (Θ_of_bijective h3 hb hH i).surjective φ

lemma Θ_inv_Θ_of (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (θ : ℝ) :
    Θ_inv h3 hb H hH i (Θ_of h3 hb H hH i θ) = θ :=
  (Θ_of_bijective h3 hb hH i).injective (Θ_of_Θ_inv h3 hb hH i _)

lemma Θ_inv_add_one (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (φ : ℝ) :
    Θ_inv h3 hb H hH i (φ + 1) = Θ_inv h3 hb H hH i φ + 1 :=
  (Θ_of_bijective h3 hb hH i).injective <| by
    rw [Θ_of_Θ_inv, Θ_of_add_one, Θ_of_Θ_inv]

lemma Θ_inv_strictMono (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) :
    StrictMono (Θ_inv h3 hb H hH i) := by
  intro φ₁ φ₂ hφ
  by_contra hle
  push_neg at hle
  have := (Θ_of_strictMono h3 hb hH i).monotone hle
  rw [Θ_of_Θ_inv, Θ_of_Θ_inv] at this
  linarith

lemma Θ_inv_lip (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) (φ₁ φ₂ : ℝ) :
    |Θ_inv h3 hb H hH i φ₁ - Θ_inv h3 hb H hH i φ₂| ≤ b.m⁻¹ * |φ₁ - φ₂| := by
  have hm := bounds_m_pos h3 hb
  rcases le_total φ₁ φ₂ with hle | hle
  · have hθ : Θ_inv h3 hb H hH i φ₁ ≤ Θ_inv h3 hb H hH i φ₂ :=
      (Θ_inv_strictMono h3 hb hH i).monotone hle
    have hbds := (Θ_of_bounds h3 hb hH i hθ).1
    rw [Θ_of_Θ_inv, Θ_of_Θ_inv] at hbds
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hθ),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    calc Θ_inv h3 hb H hH i φ₂ - Θ_inv h3 hb H hH i φ₁
        = b.m⁻¹ * (b.m * (Θ_inv h3 hb H hH i φ₂ - Θ_inv h3 hb H hH i φ₁)) := by
          field_simp [hm.ne']
      _ ≤ b.m⁻¹ * (φ₂ - φ₁) := mul_le_mul_of_nonneg_left hbds (inv_nonneg.mpr hm.le)
  · have hθ : Θ_inv h3 hb H hH i φ₂ ≤ Θ_inv h3 hb H hH i φ₁ :=
      (Θ_inv_strictMono h3 hb hH i).monotone hle
    have hbds := (Θ_of_bounds h3 hb hH i hθ).1
    rw [Θ_of_Θ_inv, Θ_of_Θ_inv] at hbds
    rw [abs_of_nonneg (sub_nonneg.mpr hθ), abs_of_nonneg (sub_nonneg.mpr hle)]
    calc Θ_inv h3 hb H hH i φ₁ - Θ_inv h3 hb H hH i φ₂
        = b.m⁻¹ * (b.m * (Θ_inv h3 hb H hH i φ₁ - Θ_inv h3 hb H hH i φ₂)) := by
          field_simp [hm.ne']
      _ ≤ b.m⁻¹ * (φ₁ - φ₂) := mul_le_mul_of_nonneg_left hbds (inv_nonneg.mpr hm.le)

lemma Θ_inv_continuous (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) (i : Fin n) :
    Continuous (Θ_inv h3 hb H hH i) := by
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨b.m⁻¹, inv_nonneg.mpr (bounds_m_pos h3 hb).le⟩) fun φ₁ φ₂ => ?_).continuous
  change dist (Θ_inv h3 hb H hH i φ₁) (Θ_inv h3 hb H hH i φ₂) ≤ b.m⁻¹ * dist φ₁ φ₂
  rw [Real.dist_eq, Real.dist_eq]
  exact Θ_inv_lip h3 hb hH i φ₁ φ₂

lemma Θ_of_diff_le (h3 : estimates d b) (hb : b.tests)
    {H₁ H₂ : Graphs n S U} (hH₁ : admissible b.p H₁) (hH₂ : admissible b.p H₂)
    {Δ : ℝ} (hΔ : ∀ i θ, ‖H₁ i θ - H₂ i θ‖ ≤ Δ) (i : Fin n) (θ : ℝ) :
    |Θ_of h3 hb H₁ hH₁ i θ - Θ_of h3 hb H₂ hH₂ i θ| ≤ b.g * Δ := by
  set φ₁ := Θ_of h3 hb H₁ hH₁ i θ
  set φ₂ := Θ_of h3 hb H₂ hH₂ i θ
  have h1 : |φ₁ - φ₂| = |d.f i (θ, (H₁ i θ).1, (H₁ (i + 1) φ₁).2) -
      d.f i (θ, (H₂ i θ).1, (H₂ (i + 1) φ₂).2)| := by
    rw [Θ_of_eq h3 hb hH₁ i θ, Θ_of_eq h3 hb hH₂ i θ]
  have h2 := f_z_lip h3 i θ (pair_norm_le_one hH₁ i θ φ₁) (pair_norm_le_one hH₂ i θ φ₂)
  have h3' : ‖((H₁ i θ).1, (H₁ (i + 1) φ₁).2) - ((H₂ i θ).1, (H₂ (i + 1) φ₂).2)‖ ≤
      Δ + b.p * |φ₁ - φ₂| := by
    have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans (hΔ i θ)
    have hpb : 0 ≤ b.p * |φ₁ - φ₂| := mul_nonneg (bounds_p_pos hb).le (abs_nonneg _)
    refine max_le ?_ ?_
    · calc ‖(H₁ i θ).1 - (H₂ i θ).1‖
          ≤ ‖H₁ i θ - H₂ i θ‖ := le_max_left _ _
        _ ≤ Δ := hΔ i θ
        _ ≤ Δ + b.p * |φ₁ - φ₂| := le_add_of_nonneg_right hpb
    · calc ‖(H₁ (i + 1) φ₁).2 - (H₂ (i + 1) φ₂).2‖
          ≤ ‖H₁ (i + 1) φ₁ - H₂ (i + 1) φ₂‖ := le_max_right _ _
        _ = ‖(H₁ (i + 1) φ₁ - H₂ (i + 1) φ₁) + (H₂ (i + 1) φ₁ - H₂ (i + 1) φ₂)‖ := by
            congr 1; abel
        _ ≤ ‖H₁ (i + 1) φ₁ - H₂ (i + 1) φ₁‖ + ‖H₂ (i + 1) φ₁ - H₂ (i + 1) φ₂‖ :=
            norm_add_le _ _
        _ ≤ Δ + b.p * |φ₁ - φ₂| := add_le_add (hΔ (i + 1) φ₁) (admissible_lip hH₂ (i + 1) φ₁ φ₂)
  have hineq : |φ₁ - φ₂| ≤ b.C * (Δ + b.p * |φ₁ - φ₂|) := by
    calc |φ₁ - φ₂|
        = |d.f i (θ, (H₁ i θ).1, (H₁ (i + 1) φ₁).2) -
            d.f i (θ, (H₂ i θ).1, (H₂ (i + 1) φ₂).2)| := h1
      _ ≤ b.C * ‖((H₁ i θ).1, (H₁ (i + 1) φ₁).2) - ((H₂ i θ).1, (H₂ (i + 1) φ₂).2)‖ := h2
      _ ≤ b.C * (Δ + b.p * |φ₁ - φ₂|) := mul_le_mul_of_nonneg_left h3' (bounds_C_nonneg h3)
  have h1Cp := bounds_one_sub_Cp_pos hb
  unfold Bounds.g
  rw [div_mul_eq_mul_div, le_div_iff₀ h1Cp]
  linarith

/-! ### Graph transform `T_op_raw`, admissibility, and `step` uniqueness -/

/-- The graph transform (3.5) acting on `admissible b.p` graph families. -/
def T_op_raw (h3 : estimates d b) (hb : b.tests)
    (H : Graphs n S U) (hH : admissible b.p H) : Graphs n S U :=
  fun i θ =>
    ((d.ab (i - 1) (Θ_inv h3 hb H hH (i - 1) θ,
        (H (i - 1) (Θ_inv h3 hb H hH (i - 1) θ)).1, (H i θ).2)).1,
     (d.ab i (θ, (H i θ).1, (H (i + 1) (Θ_of h3 hb H hH i θ)).2)).2)

lemma T_op_raw_inBoxes (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) :
    inBoxes (T_op_raw h3 hb H hH) := by
  intro i θ
  have hpair_sub : ∀ ψ φ : ℝ, ‖((H (i - 1) ψ).1, (H i φ).2)‖ ≤ 1 := fun ψ φ => by
    have := pair_norm_le_one hH (i - 1) ψ φ; simpa [sub_add_cancel] using this
  constructor
  · apply Prod.ext
    · dsimp [T_op_raw]
      rw [Θ_inv_add_one h3 hb hH (i - 1) θ, admissible_per hH (i - 1), admissible_per hH i]
      exact congrArg Prod.fst ((h3.2 (i - 1)
        (Θ_inv h3 hb H hH (i - 1) θ, (H (i - 1) (Θ_inv h3 hb H hH (i - 1) θ)).1, (H i θ).2)
        (hpair_sub (Θ_inv h3 hb H hH (i - 1) θ) θ)).2.2.2.1)
    · dsimp [T_op_raw]
      rw [admissible_per hH i, Θ_of_add_one h3 hb hH i θ, admissible_per hH (i + 1)]
      exact congrArg Prod.snd ((h3.2 i
        (θ, (H i θ).1, (H (i + 1) (Θ_of h3 hb H hH i θ)).2)
        (pair_norm_le_one hH i θ (Θ_of h3 hb H hH i θ))).2.2.2.1)
  · refine max_le ?_ ?_
    · exact (le_max_left _ _).trans (ab_norm_le_one h3 hb (i - 1) _
        (hpair_sub (Θ_inv h3 hb H hH (i - 1) θ) θ))
    · exact (le_max_right _ _).trans (ab_norm_le_one h3 hb i _
        (pair_norm_le_one hH i θ (Θ_of h3 hb H hH i θ)))

lemma T_op_raw_admissible (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) :
    admissible b.p (T_op_raw h3 hb H hH) := by
  refine ⟨T_op_raw_inBoxes h3 hb hH, fun i θ₁ θ₂ => ?_⟩
  have hE := bounds_E_nonneg h3
  have hD := bounds_D_nonneg h3
  have hp := (bounds_p_pos hb).le
  have hm := bounds_m_pos h3 hb
  have hmLo := bounds_mLo_pos h3 hb
  have htest := bounds_slope_test hb
  refine max_le ?_ ?_
  · -- S-component at `(i, θ₁)` vs `(i, θ₂)` via `Θ_inv (i - 1)`
    set ψ₁ := Θ_inv h3 hb H hH (i - 1) θ₁
    set ψ₂ := Θ_inv h3 hb H hH (i - 1) θ₂
    have hz₁ : ‖((H (i - 1) ψ₁).1, (H i θ₁).2)‖ ≤ 1 := by
      have := pair_norm_le_one hH (i - 1) ψ₁ θ₁; simpa [sub_add_cancel] using this
    have hz₂ : ‖((H (i - 1) ψ₂).1, (H i θ₂).2)‖ ≤ 1 := by
      have := pair_norm_le_one hH (i - 1) ψ₂ θ₂; simpa [sub_add_cancel] using this
    have hψ : |ψ₁ - ψ₂| ≤ b.m⁻¹ * |θ₁ - θ₂| := Θ_inv_lip h3 hb hH (i - 1) θ₁ θ₂
    have hzd : ‖((H (i - 1) ψ₁).1, (H i θ₁).2) - ((H (i - 1) ψ₂).1, (H i θ₂).2)‖ ≤
        b.p * max |ψ₁ - ψ₂| |θ₁ - θ₂| := by
      refine max_le ?_ ?_
      · exact (norm_fst_le_of_pair (z := H (i - 1) ψ₁ - H (i - 1) ψ₂) le_rfl).trans
          ((admissible_lip hH (i - 1) ψ₁ ψ₂).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hp))
      · exact (norm_snd_le_of_pair (z := H i θ₁ - H i θ₂) le_rfl).trans
          ((admissible_lip hH i θ₁ θ₂).trans
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hp))
    have hmax : max |ψ₁ - ψ₂| |θ₁ - θ₂| ≤ (b.mHi / b.mLo) * |θ₁ - θ₂| := by
      refine max_le ?_ ?_
      · calc |ψ₁ - ψ₂|
            ≤ b.m⁻¹ * |θ₁ - θ₂| := hψ
          _ ≤ b.mLo⁻¹ * |θ₁ - θ₂| :=
              mul_le_mul_of_nonneg_right (inv_anti₀ hmLo bounds_mLo_le_m) (abs_nonneg _)
          _ = (1 / b.mLo) * |θ₁ - θ₂| := by rw [one_div]
          _ ≤ (b.mHi / b.mLo) * |θ₁ - θ₂| :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right bounds_one_le_mHi hmLo.le)
                (abs_nonneg _)
      · have h1 : (1 : ℝ) ≤ b.mHi / b.mLo := by
          rw [one_le_div hmLo]; exact bounds_mLo_le_one.trans bounds_one_le_mHi
        simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (θ₁ - θ₂))
    have hcoeff : b.E * b.m⁻¹ + b.D * b.p * (b.mHi / b.mLo) ≤ b.p := by
      have hEm : b.E * b.m⁻¹ ≤ b.E / b.mLo := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hmLo bounds_mLo_le_m) hE
      have hsum : (b.E + b.D * b.p * b.mHi) / b.mLo ≤ b.p := by
        rw [div_le_iff₀ hmLo]; exact htest
      calc b.E * b.m⁻¹ + b.D * b.p * (b.mHi / b.mLo)
          ≤ b.E / b.mLo + b.D * b.p * (b.mHi / b.mLo) := by linarith
        _ = (b.E + b.D * b.p * b.mHi) / b.mLo := by ring
        _ ≤ b.p := hsum
    calc ‖(T_op_raw h3 hb H hH i θ₁).1 - (T_op_raw h3 hb H hH i θ₂).1‖
        ≤ ‖d.ab (i - 1) (ψ₁, (H (i - 1) ψ₁).1, (H i θ₁).2) -
            d.ab (i - 1) (ψ₂, (H (i - 1) ψ₂).1, (H i θ₂).2)‖ := le_max_left _ _
      _ ≤ b.E * |ψ₁ - ψ₂| + b.D * ‖((H (i - 1) ψ₁).1, (H i θ₁).2) - ((H (i - 1) ψ₂).1, (H i θ₂).2)‖ :=
          ab_lip h3 (i - 1) hz₁ hz₂
      _ ≤ b.E * (b.m⁻¹ * |θ₁ - θ₂|) + b.D * (b.p * ((b.mHi / b.mLo) * |θ₁ - θ₂|)) :=
          add_le_add (mul_le_mul_of_nonneg_left hψ hE)
            (mul_le_mul_of_nonneg_left (hzd.trans (mul_le_mul_of_nonneg_left hmax hp)) hD)
      _ = (b.E * b.m⁻¹ + b.D * b.p * (b.mHi / b.mLo)) * |θ₁ - θ₂| := by ring
      _ ≤ b.p * |θ₁ - θ₂| := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  · -- U-component at `(i, θ₁)` vs `(i, θ₂)` via `Θ_of i`
    set φ₁ := Θ_of h3 hb H hH i θ₁
    set φ₂ := Θ_of h3 hb H hH i θ₂
    have hz₁ : ‖((H i θ₁).1, (H (i + 1) φ₁).2)‖ ≤ 1 := pair_norm_le_one hH i θ₁ φ₁
    have hz₂ : ‖((H i θ₂).1, (H (i + 1) φ₂).2)‖ ≤ 1 := pair_norm_le_one hH i θ₂ φ₂
    have hφ : |φ₁ - φ₂| ≤ b.M * |θ₁ - θ₂| := by
      rcases le_total θ₁ θ₂ with hle | hle
      · have hbds := Θ_of_bounds h3 hb hH i hle
        have hnn : 0 ≤ φ₂ - φ₁ := (mul_nonneg hm.le (sub_nonneg.mpr hle)).trans hbds.1
        rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hbds.2
      · have hbds := Θ_of_bounds h3 hb hH i hle
        have hnn : 0 ≤ φ₁ - φ₂ := (mul_nonneg hm.le (sub_nonneg.mpr hle)).trans hbds.1
        rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hbds.2
    have hmax : max |θ₁ - θ₂| |φ₁ - φ₂| ≤ b.mHi * |θ₁ - θ₂| :=
      max_le (by simpa using mul_le_mul_of_nonneg_right bounds_one_le_mHi (abs_nonneg (θ₁ - θ₂)))
        (hφ.trans (mul_le_mul_of_nonneg_right bounds_M_le_mHi (abs_nonneg _)))
    have hzd : ‖((H i θ₁).1, (H (i + 1) φ₁).2) - ((H i θ₂).1, (H (i + 1) φ₂).2)‖ ≤
        b.p * b.mHi * |θ₁ - θ₂| := by
      have hzd' : ‖((H i θ₁).1, (H (i + 1) φ₁).2) - ((H i θ₂).1, (H (i + 1) φ₂).2)‖ ≤
          b.p * max |θ₁ - θ₂| |φ₁ - φ₂| := by
        refine max_le ?_ ?_
        · exact (norm_fst_le_of_pair (z := H i θ₁ - H i θ₂) le_rfl).trans
            ((admissible_lip hH i θ₁ θ₂).trans
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hp))
        · exact (norm_snd_le_of_pair (z := H (i + 1) φ₁ - H (i + 1) φ₂) le_rfl).trans
            ((admissible_lip hH (i + 1) φ₁ φ₂).trans
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hp))
      calc ‖((H i θ₁).1, (H (i + 1) φ₁).2) - ((H i θ₂).1, (H (i + 1) φ₂).2)‖
          ≤ b.p * max |θ₁ - θ₂| |φ₁ - φ₂| := hzd'
        _ ≤ b.p * (b.mHi * |θ₁ - θ₂|) := mul_le_mul_of_nonneg_left hmax hp
        _ = b.p * b.mHi * |θ₁ - θ₂| := by ring
    have hcoeff : b.E + b.D * b.p * b.mHi ≤ b.p :=
      htest.trans (by nlinarith [bounds_mLo_le_one (b := b)])
    calc ‖(T_op_raw h3 hb H hH i θ₁).2 - (T_op_raw h3 hb H hH i θ₂).2‖
        ≤ ‖d.ab i (θ₁, (H i θ₁).1, (H (i + 1) φ₁).2) -
            d.ab i (θ₂, (H i θ₂).1, (H (i + 1) φ₂).2)‖ := le_max_right _ _
      _ ≤ b.E * |θ₁ - θ₂| + b.D * ‖((H i θ₁).1, (H (i + 1) φ₁).2) - ((H i θ₂).1, (H (i + 1) φ₂).2)‖ :=
          ab_lip h3 i hz₁ hz₂
      _ ≤ b.E * |θ₁ - θ₂| + b.D * (b.p * b.mHi * |θ₁ - θ₂|) := by linarith [mul_le_mul_of_nonneg_left hzd hD]
      _ = (b.E + b.D * b.p * b.mHi) * |θ₁ - θ₂| := by ring
      _ ≤ b.p * |θ₁ - θ₂| := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)

lemma T_op_raw_step (h3 : estimates d b) (hb : b.tests)
    {H : Graphs n S U} (hH : admissible b.p H) :
    step d H (T_op_raw h3 hb H hH) := by
  intro i
  refine ⟨Θ_of h3 hb H hH i, Θ_of_bijective h3 hb hH i, fun θ => ?_⟩
  refine ⟨Θ_of_spec h3 hb hH i θ, ?_⟩
  apply Prod.ext
  · dsimp [T_op_raw]
    have hidx : (i + 1) - 1 = i := by simp
    rw [hidx, Θ_inv_Θ_of h3 hb hH i θ]
  · rfl

lemma step_unique (h3 : estimates d b) (hb : b.tests)
    {H K₁ K₂ : Graphs n S U} (hH : admissible b.p H)
    (hs₁ : step d H K₁) (hs₂ : step d H K₂) : K₁ = K₂ := by
  funext i θ
  apply Prod.ext
  · obtain ⟨Θ₁, hbij₁, hspec₁⟩ := hs₁ (i - 1)
    obtain ⟨Θ₂, hbij₂, hspec₂⟩ := hs₂ (i - 1)
    have hΘeq : Θ₁ = Θ₂ := funext fun t =>
      (((hspec₂ t).1 (Θ₁ t)).mp (((hspec₁ t).1 (Θ₁ t)).mpr rfl))
    obtain ⟨t, ht⟩ := hbij₁.surjective θ
    have ht₂ : Θ₂ t = θ := hΘeq ▸ ht
    have h1 := congrArg Prod.fst (hspec₁ t).2
    have h2 := congrArg Prod.fst (hspec₂ t).2
    have hidx : (i - 1) + 1 = i := by simp
    rw [hidx, ht] at h1
    rw [hidx, ht₂] at h2
    exact h1.symm.trans h2
  · obtain ⟨Θ₁, _, hspec₁⟩ := hs₁ i
    obtain ⟨Θ₂, _, hspec₂⟩ := hs₂ i
    have hΘeq : Θ₁ θ = Θ₂ θ := ((hspec₂ θ).1 (Θ₁ θ)).mp (((hspec₁ θ).1 (Θ₁ θ)).mpr rfl)
    have h1 := congrArg Prod.snd (hspec₁ θ).2
    have h2 := congrArg Prod.snd (hspec₂ θ).2
    rw [hΘeq] at h1
    exact h1.symm.trans h2

lemma step_eq_T_op_raw (h3 : estimates d b) (hb : b.tests)
    {H K : Graphs n S U} (hH : admissible b.p H) (hs : step d H K) :
    K = T_op_raw h3 hb H hH :=
  step_unique h3 hb hH hs (T_op_raw_step h3 hb hH)

/-! ### `supNorm` helpers, complete metric space `AdmissibleSpace`, and Banach fixed point -/

lemma supNorm_le_of_forall {H : Graphs n S U} {M : ℝ}
    (h : ∀ i θ, ‖H i θ‖ ≤ M) : supNorm H ≤ M :=
  ciSup_le fun i => ciSup_le fun θ => h i θ

lemma norm_le_supNorm {H : Graphs n S U} {M : ℝ} (h : ∀ i θ, ‖H i θ‖ ≤ M)
    (i : Fin n) (θ : ℝ) : ‖H i θ‖ ≤ supNorm H := by
  have hb₁ : BddAbove (range fun t => ‖H i t‖) := ⟨M, by rintro _ ⟨t, rfl⟩; exact h i t⟩
  have hb₂ : BddAbove (range fun j => ⨆ t, ‖H j t‖) :=
    ⟨M, by rintro _ ⟨j, rfl⟩; exact ciSup_le fun t => h j t⟩
  exact (le_ciSup hb₁ θ).trans (le_ciSup hb₂ i)

lemma supNorm_nonneg {H : Graphs n S U} {M : ℝ} (h : ∀ i θ, ‖H i θ‖ ≤ M) :
    0 ≤ supNorm H :=
  (norm_nonneg (H 0 0)).trans (norm_le_supNorm h 0 0)

/-- ambient complete space of families of bounded continuous maps `Fin n → ℝ →ᵇ S × U`. -/
abbrev BCFGraphs (n : ℕ) (S U : Type)
    [NormedAddCommGroup S] [NormedAddCommGroup U] := Fin n → (ℝ →ᵇ S × U)

/-- Closed subtype of `BCFGraphs` corresponding to `admissible p`. -/
def AdmissibleSpace (n : ℕ) (S U : Type)
    [NormedAddCommGroup S] [NormedAddCommGroup U] (p : ℝ) : Set (BCFGraphs n S U) :=
  {H | admissible p (fun i θ => H i θ)}

lemma isClosed_AdmissibleSpace (p : ℝ) : IsClosed (AdmissibleSpace n S U p) := by
  have h1 : IsClosed {H : BCFGraphs n S U | ∀ i θ, H i (θ + 1) = H i θ} := by
    simp_rw [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun θ =>
      isClosed_eq ((BoundedContinuousFunction.evalCLM ℝ (θ + 1)).continuous.comp (continuous_apply i))
        ((BoundedContinuousFunction.evalCLM ℝ θ).continuous.comp (continuous_apply i))
  have h2 : IsClosed {H : BCFGraphs n S U | ∀ i θ, ‖H i θ‖ ≤ 1} := by
    simp_rw [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun θ =>
      isClosed_le ((BoundedContinuousFunction.evalCLM ℝ θ).continuous.comp (continuous_apply i)).norm
        continuous_const
  have h3 : IsClosed {H : BCFGraphs n S U | ∀ i θ φ, ‖H i θ - H i φ‖ ≤ p * |θ - φ|} := by
    simp_rw [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun θ => isClosed_iInter fun φ =>
      isClosed_le ((((BoundedContinuousFunction.evalCLM ℝ θ).continuous.comp (continuous_apply i)).sub
        ((BoundedContinuousFunction.evalCLM ℝ φ).continuous.comp (continuous_apply i))).norm)
        continuous_const
  have heq : AdmissibleSpace n S U p =
      ({H | ∀ i θ, H i (θ + 1) = H i θ} ∩ {H | ∀ i θ, ‖H i θ‖ ≤ 1}) ∩
        {H | ∀ i θ φ, ‖H i θ - H i φ‖ ≤ p * |θ - φ|} := by
    ext H; simp [AdmissibleSpace, admissible, inBoxes, forall_and]
  rw [heq]
  exact (h1.inter h2).inter h3

instance instCompleteSpace_AdmissibleSpace (p : ℝ) :
    CompleteSpace (AdmissibleSpace n S U p) :=
  (isClosed_AdmissibleSpace p).completeSpace_coe

lemma zero_mem_AdmissibleSpace (hb : b.tests) :
    (0 : BCFGraphs n S U) ∈ AdmissibleSpace n S U b.p := by
  refine ⟨fun i θ => ⟨rfl, by simp⟩, fun i θ φ => ?_⟩
  simp only [Pi.zero_apply, FunLike.coe_zero, sub_self, norm_zero]
  exact mul_nonneg (bounds_p_pos hb).le (abs_nonneg _)

/-- Convert an `admissible b.p` graph family into an element of `AdmissibleSpace`. -/
def toAdmissible (hb : b.tests)
    (H : Graphs n S U) (hH : admissible b.p H) : AdmissibleSpace n S U b.p :=
  ⟨fun i => BoundedContinuousFunction.mkOfBound
    ⟨H i, admissible_continuous hb hH i⟩ 2
    (fun θ φ => by
      change dist (H i θ) (H i φ) ≤ 2
      calc dist (H i θ) (H i φ) ≤ ‖H i θ‖ + ‖H i φ‖ := dist_le_norm_add_norm _ _
        _ ≤ 1 + 1 := add_le_add (admissible_norm_le hH i θ) (admissible_norm_le hH i φ)
        _ = 2 := by norm_num),
   hH⟩

lemma toAdmissible_apply (hb : b.tests)
    (H : Graphs n S U) (hH : admissible b.p H) (i : Fin n) (θ : ℝ) :
    (toAdmissible hb H hH).val i θ = H i θ := by
  simp [toAdmissible]

lemma dist_eq_supNorm_sub (H₁ H₂ : AdmissibleSpace n S U b.p) :
    dist H₁ H₂ = supNorm ((fun i θ => H₁.val i θ) - (fun i θ => H₂.val i θ)) := by
  have hdist_nn : 0 ≤ dist H₁ H₂ := dist_nonneg
  have hpt : ∀ i θ, ‖H₁.val i θ - H₂.val i θ‖ ≤ dist H₁ H₂ := fun i θ => by
    rw [← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist θ).trans (dist_le_pi_dist H₁.val H₂.val i)
  apply le_antisymm
  · rw [Subtype.dist_eq, dist_pi_le_iff (supNorm_nonneg (H := (fun i θ => H₁.val i θ) - (fun i θ => H₂.val i θ)) hpt)]
    intro i
    rw [BoundedContinuousFunction.dist_le (supNorm_nonneg (H := (fun i θ => H₁.val i θ) - (fun i θ => H₂.val i θ)) hpt)]
    intro θ
    rw [dist_eq_norm]
    exact norm_le_supNorm (H := (fun i θ => H₁.val i θ) - (fun i θ => H₂.val i θ)) hpt i θ
  · exact supNorm_le_of_forall hpt

lemma supNorm_coe_eq_norm {H : BCFGraphs n S U} :
    supNorm (fun i θ => H i θ) = ‖H‖ := by
  have hpt : ∀ i θ, ‖H i θ‖ ≤ ‖H‖ := fun i θ =>
    (BoundedContinuousFunction.norm_coe_le_norm (H i) θ).trans (norm_le_pi_norm H i)
  apply le_antisymm
  · exact supNorm_le_of_forall hpt
  · refine (pi_norm_le_iff_of_nonneg (supNorm_nonneg hpt)).mpr fun i => ?_
    refine (BoundedContinuousFunction.norm_le (supNorm_nonneg hpt)).mpr fun θ => ?_
    exact norm_le_supNorm hpt i θ

/-- The graph transform as a self-map on `AdmissibleSpace n S U b.p`. -/
def T_op (h3 : estimates d b) (hb : b.tests)
    (H : AdmissibleSpace n S U b.p) : AdmissibleSpace n S U b.p :=
  toAdmissible hb (T_op_raw h3 hb (fun i θ => H.val i θ) H.2)
    (T_op_raw_admissible h3 hb H.2)

lemma T_op_apply (h3 : estimates d b) (hb : b.tests)
    (H : AdmissibleSpace n S U b.p) (i : Fin n) (θ : ℝ) :
    (T_op h3 hb H).val i θ = T_op_raw h3 hb (fun j t => H.val j t) H.2 i θ := by
  simp [T_op, toAdmissible_apply]

lemma T_op_raw_diff_le (h3 : estimates d b) (hb : b.tests)
    {H₁ H₂ : Graphs n S U} (hH₁ : admissible b.p H₁) (hH₂ : admissible b.p H₂)
    {Δ : ℝ} (hΔ : ∀ i θ, ‖H₁ i θ - H₂ i θ‖ ≤ Δ) (i : Fin n) (θ : ℝ) :
    ‖T_op_raw h3 hb H₁ hH₁ i θ - T_op_raw h3 hb H₂ hH₂ i θ‖ ≤ b.q * Δ := by
  have hD := bounds_D_nonneg h3
  have hp := (bounds_p_pos hb).le
  have hg := bounds_g_nonneg h3 hb
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans (hΔ i θ)
  have hpgΔ : 0 ≤ b.p * b.g * Δ := by positivity
  refine max_le ?_ ?_
  · -- S-component at `(i, θ)`
    set t := Θ_inv h3 hb H₁ hH₁ (i - 1) θ
    set θ' := Θ_of h3 hb H₂ hH₂ (i - 1) t
    have hθ_eq : Θ_of h3 hb H₁ hH₁ (i - 1) t = θ := Θ_of_Θ_inv h3 hb hH₁ (i - 1) θ
    have hθ_diff : |θ - θ'| ≤ b.g * Δ := by
      rw [← hθ_eq]
      exact Θ_of_diff_le h3 hb hH₁ hH₂ hΔ (i - 1) t
    have ht' : Θ_inv h3 hb H₂ hH₂ (i - 1) θ' = t := Θ_inv_Θ_of h3 hb hH₂ (i - 1) t
    have hz₁ : ‖((H₁ (i - 1) t).1, (H₁ i θ).2)‖ ≤ 1 := by
      have := pair_norm_le_one hH₁ (i - 1) t θ; simpa [sub_add_cancel] using this
    have hz₂ : ‖((H₂ (i - 1) t).1, (H₂ i θ').2)‖ ≤ 1 := by
      have := pair_norm_le_one hH₂ (i - 1) t θ'; simpa [sub_add_cancel] using this
    have hzd : ‖((H₁ (i - 1) t).1, (H₁ i θ).2) - ((H₂ (i - 1) t).1, (H₂ i θ').2)‖ ≤
        (1 + b.p * b.g) * Δ := by
      refine max_le ?_ ?_
      · calc ‖(H₁ (i - 1) t).1 - (H₂ (i - 1) t).1‖
            ≤ ‖H₁ (i - 1) t - H₂ (i - 1) t‖ := le_max_left _ _
          _ ≤ Δ := hΔ (i - 1) t
          _ ≤ (1 + b.p * b.g) * Δ := by linarith
      · calc ‖(H₁ i θ).2 - (H₂ i θ').2‖
            ≤ ‖H₁ i θ - H₂ i θ'‖ := le_max_right _ _
          _ = ‖(H₁ i θ - H₂ i θ) + (H₂ i θ - H₂ i θ')‖ := by congr 1; abel
          _ ≤ ‖H₁ i θ - H₂ i θ‖ + ‖H₂ i θ - H₂ i θ'‖ := norm_add_le _ _
          _ ≤ Δ + b.p * |θ - θ'| := add_le_add (hΔ i θ) (admissible_lip hH₂ i θ θ')
          _ ≤ Δ + b.p * (b.g * Δ) := by gcongr
          _ = (1 + b.p * b.g) * Δ := by ring
    have hterm1 : ‖(T_op_raw h3 hb H₁ hH₁ i θ).1 - (T_op_raw h3 hb H₂ hH₂ i θ').1‖ ≤
        b.D * (1 + b.p * b.g) * Δ := by
      dsimp [T_op_raw]; rw [ht']
      calc ‖(d.ab (i - 1) (t, (H₁ (i - 1) t).1, (H₁ i θ).2)).1 -
              (d.ab (i - 1) (t, (H₂ (i - 1) t).1, (H₂ i θ').2)).1‖
          ≤ ‖d.ab (i - 1) (t, (H₁ (i - 1) t).1, (H₁ i θ).2) -
              d.ab (i - 1) (t, (H₂ (i - 1) t).1, (H₂ i θ').2)‖ := le_max_left _ _
        _ ≤ b.D * ‖((H₁ (i - 1) t).1, (H₁ i θ).2) - ((H₂ (i - 1) t).1, (H₂ i θ').2)‖ :=
            ab_z_lip h3 (i - 1) t hz₁ hz₂
        _ ≤ b.D * ((1 + b.p * b.g) * Δ) := mul_le_mul_of_nonneg_left hzd hD
        _ = b.D * (1 + b.p * b.g) * Δ := by ring
    have hterm2 : ‖(T_op_raw h3 hb H₂ hH₂ i θ').1 - (T_op_raw h3 hb H₂ hH₂ i θ).1‖ ≤
        b.p * b.g * Δ := by
      calc ‖(T_op_raw h3 hb H₂ hH₂ i θ').1 - (T_op_raw h3 hb H₂ hH₂ i θ).1‖
          ≤ ‖T_op_raw h3 hb H₂ hH₂ i θ' - T_op_raw h3 hb H₂ hH₂ i θ‖ := le_max_left _ _
        _ ≤ b.p * |θ' - θ| := admissible_lip (T_op_raw_admissible h3 hb hH₂) i θ' θ
        _ = b.p * |θ - θ'| := by rw [abs_sub_comm]
        _ ≤ b.p * (b.g * Δ) := mul_le_mul_of_nonneg_left hθ_diff hp
        _ = b.p * b.g * Δ := by ring
    calc ‖(T_op_raw h3 hb H₁ hH₁ i θ).1 - (T_op_raw h3 hb H₂ hH₂ i θ).1‖
        = ‖((T_op_raw h3 hb H₁ hH₁ i θ).1 - (T_op_raw h3 hb H₂ hH₂ i θ').1) +
            ((T_op_raw h3 hb H₂ hH₂ i θ').1 - (T_op_raw h3 hb H₂ hH₂ i θ).1)‖ := by
          congr 1; abel
      _ ≤ ‖(T_op_raw h3 hb H₁ hH₁ i θ).1 - (T_op_raw h3 hb H₂ hH₂ i θ').1‖ +
          ‖(T_op_raw h3 hb H₂ hH₂ i θ').1 - (T_op_raw h3 hb H₂ hH₂ i θ).1‖ := norm_add_le _ _
      _ ≤ b.D * (1 + b.p * b.g) * Δ + b.p * b.g * Δ := add_le_add hterm1 hterm2
      _ = b.q * Δ := by unfold Bounds.q; ring
  · -- U-component at `(i, θ)`
    set φ₁ := Θ_of h3 hb H₁ hH₁ i θ
    set φ₂ := Θ_of h3 hb H₂ hH₂ i θ
    have hφ_diff : |φ₁ - φ₂| ≤ b.g * Δ := Θ_of_diff_le h3 hb hH₁ hH₂ hΔ i θ
    have hz₁ : ‖((H₁ i θ).1, (H₁ (i + 1) φ₁).2)‖ ≤ 1 := pair_norm_le_one hH₁ i θ φ₁
    have hz₂ : ‖((H₂ i θ).1, (H₂ (i + 1) φ₂).2)‖ ≤ 1 := pair_norm_le_one hH₂ i θ φ₂
    have hzd : ‖((H₁ i θ).1, (H₁ (i + 1) φ₁).2) - ((H₂ i θ).1, (H₂ (i + 1) φ₂).2)‖ ≤
        (1 + b.p * b.g) * Δ := by
      refine max_le ?_ ?_
      · calc ‖(H₁ i θ).1 - (H₂ i θ).1‖
            ≤ ‖H₁ i θ - H₂ i θ‖ := le_max_left _ _
          _ ≤ Δ := hΔ i θ
          _ ≤ (1 + b.p * b.g) * Δ := by linarith
      · calc ‖(H₁ (i + 1) φ₁).2 - (H₂ (i + 1) φ₂).2‖
            ≤ ‖H₁ (i + 1) φ₁ - H₂ (i + 1) φ₂‖ := le_max_right _ _
          _ = ‖(H₁ (i + 1) φ₁ - H₂ (i + 1) φ₁) + (H₂ (i + 1) φ₁ - H₂ (i + 1) φ₂)‖ := by
              congr 1; abel
          _ ≤ ‖H₁ (i + 1) φ₁ - H₂ (i + 1) φ₁‖ + ‖H₂ (i + 1) φ₁ - H₂ (i + 1) φ₂‖ :=
              norm_add_le _ _
          _ ≤ Δ + b.p * |φ₁ - φ₂| := add_le_add (hΔ (i + 1) φ₁) (admissible_lip hH₂ (i + 1) φ₁ φ₂)
          _ ≤ Δ + b.p * (b.g * Δ) := by gcongr
          _ = (1 + b.p * b.g) * Δ := by ring
    calc ‖(T_op_raw h3 hb H₁ hH₁ i θ).2 - (T_op_raw h3 hb H₂ hH₂ i θ).2‖
        ≤ ‖d.ab i (θ, (H₁ i θ).1, (H₁ (i + 1) φ₁).2) -
            d.ab i (θ, (H₂ i θ).1, (H₂ (i + 1) φ₂).2)‖ := le_max_right _ _
      _ ≤ b.D * ‖((H₁ i θ).1, (H₁ (i + 1) φ₁).2) - ((H₂ i θ).1, (H₂ (i + 1) φ₂).2)‖ :=
          ab_z_lip h3 i θ hz₁ hz₂
      _ ≤ b.D * ((1 + b.p * b.g) * Δ) := mul_le_mul_of_nonneg_left hzd hD
      _ ≤ b.q * Δ := by unfold Bounds.q; nlinarith

lemma T_op_contracting (h3 : estimates d b) (hb : b.tests) :
    ContractingWith (⟨b.q, bounds_q_nonneg h3 hb⟩ : NNReal) (T_op h3 hb) := by
  refine ⟨by exact_mod_cast bounds_q_lt_one hb, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun H₁ H₂ => ?_
  have hΔ : ∀ i θ, ‖H₁.val i θ - H₂.val i θ‖ ≤ dist H₁ H₂ := fun i θ => by
    rw [← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist θ).trans (dist_le_pi_dist H₁.val H₂.val i)
  change dist (T_op h3 hb H₁).val (T_op h3 hb H₂).val ≤ b.q * dist H₁ H₂
  rw [dist_pi_le_iff (mul_nonneg (bounds_q_nonneg h3 hb) dist_nonneg)]
  intro i
  rw [BoundedContinuousFunction.dist_le (mul_nonneg (bounds_q_nonneg h3 hb) dist_nonneg)]
  intro θ
  rw [dist_eq_norm, T_op_apply, T_op_apply]
  exact T_op_raw_diff_le h3 hb H₁.2 H₂.2 hΔ i θ

/-- The unique fixed point of `T_op` in `AdmissibleSpace n S U b.p`. -/
def H_star_pt (h3 : estimates d b) (hb : b.tests) : AdmissibleSpace n S U b.p :=
  haveI : Nonempty (AdmissibleSpace n S U b.p) := ⟨⟨0, zero_mem_AdmissibleSpace hb⟩⟩
  ContractingWith.fixedPoint _ (T_op_contracting h3 hb)

/-- The fixed-point graph family `H_*` as a `Graphs n S U`. -/
def H_star (h3 : estimates d b) (hb : b.tests) : Graphs n S U :=
  fun i θ => (H_star_pt h3 hb).val i θ

lemma H_star_admissible (h3 : estimates d b) (hb : b.tests) :
    admissible b.p (H_star h3 hb) := (H_star_pt h3 hb).2

lemma T_op_H_star_pt (h3 : estimates d b) (hb : b.tests) :
    T_op h3 hb (H_star_pt h3 hb) = H_star_pt h3 hb :=
  haveI : Nonempty (AdmissibleSpace n S U b.p) := ⟨⟨0, zero_mem_AdmissibleSpace hb⟩⟩
  (T_op_contracting h3 hb).fixedPoint_isFixedPt

lemma T_op_raw_H_star (h3 : estimates d b) (hb : b.tests) :
    T_op_raw h3 hb (H_star h3 hb) (H_star_admissible h3 hb) = H_star h3 hb := by
  funext i θ
  change T_op_raw h3 hb (fun j t => (H_star_pt h3 hb).val j t) (H_star_pt h3 hb).2 i θ =
    (H_star_pt h3 hb).val i θ
  rw [← T_op_apply h3 hb (H_star_pt h3 hb) i θ]
  exact congrArg (fun X : AdmissibleSpace n S U b.p => X.val i θ) (T_op_H_star_pt h3 hb)

lemma H_star_step (h3 : estimates d b) (hb : b.tests) :
    step d (H_star h3 hb) (H_star h3 hb) := by
  have h := T_op_raw_step h3 hb (H_star_admissible h3 hb)
  rwa [T_op_raw_H_star h3 hb] at h

/-- Picard iterates starting from `0` in `AdmissibleSpace n S U b.p`. -/
def G_seq_pt (h3 : estimates d b) (hb : b.tests) : ℕ → AdmissibleSpace n S U b.p :=
  fun j => (T_op h3 hb)^[j] ⟨0, zero_mem_AdmissibleSpace hb⟩

/-- Picard iterates `G j` as `Graphs n S U`. -/
def G_seq (h3 : estimates d b) (hb : b.tests) (j : ℕ) : Graphs n S U :=
  fun i θ => (G_seq_pt h3 hb j).val i θ

lemma G_seq_zero (h3 : estimates d b) (hb : b.tests) : G_seq h3 hb 0 = 0 := rfl

lemma G_seq_admissible (h3 : estimates d b) (hb : b.tests) (j : ℕ) :
    admissible b.p (G_seq h3 hb j) := (G_seq_pt h3 hb j).2

lemma G_seq_succ (h3 : estimates d b) (hb : b.tests) (j : ℕ) :
    G_seq h3 hb (j + 1) = T_op_raw h3 hb (G_seq h3 hb j) (G_seq_admissible h3 hb j) := by
  funext i θ
  change ((T_op h3 hb)^[j + 1] ⟨0, zero_mem_AdmissibleSpace hb⟩).val i θ = _
  rw [Function.iterate_succ_apply']
  exact T_op_apply h3 hb (G_seq_pt h3 hb j) i θ

lemma G_seq_step (h3 : estimates d b) (hb : b.tests) (j : ℕ) :
    step d (G_seq h3 hb j) (G_seq h3 hb (j + 1)) := by
  rw [G_seq_succ]
  exact T_op_raw_step h3 hb (G_seq_admissible h3 hb j)

lemma G_seq_dist_H_star (h3 : estimates d b) (hb : b.tests) (j : ℕ) :
    dist (H_star_pt h3 hb) (G_seq_pt h3 hb j) ≤
      b.q ^ j * supNorm (G_seq h3 hb 1) / (1 - b.q) := by
  have : Nonempty (AdmissibleSpace n S U b.p) := ⟨⟨0, zero_mem_AdmissibleSpace hb⟩⟩
  have h := (T_op_contracting h3 hb).apriori_dist_iterate_fixedPoint_le
    ⟨0, zero_mem_AdmissibleSpace hb⟩ j
  have hdist1 : dist (⟨0, zero_mem_AdmissibleSpace hb⟩ : AdmissibleSpace n S U b.p)
      (T_op h3 hb ⟨0, zero_mem_AdmissibleSpace hb⟩) = supNorm (G_seq h3 hb 1) := by
    rw [dist_comm, dist_eq_supNorm_sub]
    congr 1; funext i θ
    change (G_seq_pt h3 hb 1).val i θ - (0 : S × U) = G_seq h3 hb 1 i θ
    simp [G_seq]
  rw [dist_comm]
  change dist (G_seq_pt h3 hb j) (H_star_pt h3 hb) ≤ _
  rw [hdist1] at h
  change dist (G_seq_pt h3 hb j) (H_star_pt h3 hb) ≤
    supNorm (G_seq h3 hb 1) * b.q ^ j / (1 - b.q) at h
  linarith [show supNorm (G_seq h3 hb 1) * b.q ^ j / (1 - b.q) =
    b.q ^ j * supNorm (G_seq h3 hb 1) / (1 - b.q) by ring]

lemma G_seq_supNorm_bounds (h3 : estimates d b) (hb : b.tests) :
    let R := supNorm (G_seq h3 hb 1)
    R / (1 + b.q) ≤ supNorm (H_star h3 hb) ∧
    supNorm (H_star h3 hb) ≤ R / (1 - b.q) ∧
    ∀ j, supNorm (H_star h3 hb - G_seq h3 hb j) ≤ b.q ^ j * R / (1 - b.q) := by
  have hq0 := bounds_q_nonneg h3 hb
  have hq1 := bounds_q_lt_one hb
  have herr : ∀ j, supNorm (H_star h3 hb - G_seq h3 hb j) ≤
      b.q ^ j * supNorm (G_seq h3 hb 1) / (1 - b.q) := fun j => by
    have heq : H_star h3 hb - G_seq h3 hb j =
        (fun i θ => (H_star_pt h3 hb).val i θ) - (fun i θ => (G_seq_pt h3 hb j).val i θ) := rfl
    rw [heq, ← dist_eq_supNorm_sub (H_star_pt h3 hb) (G_seq_pt h3 hb j)]
    exact G_seq_dist_H_star h3 hb j
  have hhi : supNorm (H_star h3 hb) ≤ supNorm (G_seq h3 hb 1) / (1 - b.q) := by
    have h0 := herr 0
    simp only [G_seq_zero, sub_zero, pow_zero, one_mul] at h0
    exact h0
  have hlo : supNorm (G_seq h3 hb 1) / (1 + b.q) ≤ supNorm (H_star h3 hb) := by
    have h1 : dist (G_seq_pt h3 hb 1) (H_star_pt h3 hb) ≤
        b.q * dist (G_seq_pt h3 hb 0) (H_star_pt h3 hb) := by
      have hc := (T_op_contracting h3 hb).2.dist_le_mul (G_seq_pt h3 hb 0) (H_star_pt h3 hb)
      rw [T_op_H_star_pt h3 hb] at hc
      exact hc
    have h0eq : dist (G_seq_pt h3 hb 0) (H_star_pt h3 hb) = supNorm (H_star h3 hb) := by
      rw [dist_comm, dist_eq_supNorm_sub]
      change supNorm (H_star h3 hb - 0) = supNorm (H_star h3 hb)
      simp
    have h1eq : dist (G_seq_pt h3 hb 1) (G_seq_pt h3 hb 0) = supNorm (G_seq h3 hb 1) := by
      rw [dist_eq_supNorm_sub]
      change supNorm (G_seq h3 hb 1 - 0) = supNorm (G_seq h3 hb 1)
      simp
    have htri : supNorm (G_seq h3 hb 1) ≤ (1 + b.q) * supNorm (H_star h3 hb) := by
      calc supNorm (G_seq h3 hb 1)
          = dist (G_seq_pt h3 hb 1) (G_seq_pt h3 hb 0) := h1eq.symm
        _ ≤ dist (G_seq_pt h3 hb 1) (H_star_pt h3 hb) +
            dist (H_star_pt h3 hb) (G_seq_pt h3 hb 0) := dist_triangle _ _ _
        _ ≤ b.q * dist (G_seq_pt h3 hb 0) (H_star_pt h3 hb) +
            dist (G_seq_pt h3 hb 0) (H_star_pt h3 hb) := by rw [dist_comm (H_star_pt h3 hb)]; gcongr
        _ = (1 + b.q) * supNorm (H_star h3 hb) := by rw [h0eq]; ring
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact ⟨hlo, hhi, herr⟩

end BasicBounds
end Circuit32.Proof
