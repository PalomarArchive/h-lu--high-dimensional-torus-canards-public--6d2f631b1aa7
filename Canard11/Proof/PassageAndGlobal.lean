module

public import Canard11.Proof.ReturnAndFold

/-!
# Passage cylinder, third torus in `F_witness`, and backward escape in `G_witness`

We construct:
- The global 1D passage ODE `u̇ = ε * Uglob u 0 ε` on `{g = 0, Y = 0, z = 0}`,
  showing it is strictly increasing and crosses `[-7/1024, 7/1024]` in finite time `T_ε`.
- `L_wing = R_wing = ⟨fun _ => 0, s_slice.box⟩`, `A_strip ε`, `δVal := 1 / 64`, `CVal := 1`.
- `passage` for both `F_witness` and `G_witness`, and `crossesFold A_strip`.
- `T_global`, `torus (speed F_witness ε) T_global`, `cylinder (A_strip ε) ⊆ T_global`.
- Backward escape in `G_witness`: no compact invariant set intersects `cylinder (A_strip ε)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff NNReal

namespace Canard11.Proof

/-! ### Constants and wings -/

def CVal : ℝ := 1
def δVal : ℝ := 1 / 64

lemma CVal_pos : 0 < CVal := by unfold CVal; norm_num
lemma δVal_pos : 0 < δVal := by unfold δVal; norm_num

/-- Both slow wings lie identically on the layer surface `y = -x^2 / 2`. -/
def wingZero : Wing where
  height _ := 0
  window := s_slice.box

/-- Upper bound on `Uglob u 0 ε` for all `u ∈ ℝ` and `ε ∈ [0, ε₀Val]`. -/
lemma Uglob_zero_z_le_one {u ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ ε₀Val) :
    Uglob u 0 ε ≤ 1 := by
  rw [Uglob, show uPoly (uLoc u) 0 ε = (pPoly (uLoc u) 0 ε) ^ 2 by simp [uPoly]]
  have hP_le : (pPoly (uLoc u) 0 ε) ^ 2 ≤ 1 := by
    have hr_nn : 0 ≤ rSq (uLoc u) 0 ε := by unfold rSq; positivity
    have hr_le : rSq (uLoc u) 0 ε ≤ 1 / 2 := by
      unfold rSq
      have h1 : (uLoc u + 4 * ε) ^ 2 ≤ (1 / 2 + 4 / 100 : ℝ) ^ 2 := by
        have habs : |uLoc u + 4 * ε| ≤ 1 / 2 + 4 / 100 := by
          have := abs_add_le (uLoc u) (4 * ε)
          have h2 : |uLoc u| ≤ 1 / 2 := uLoc_abs_le_half u
          have h3 : |4 * ε| = 4 * ε := abs_of_nonneg (by linarith)
          unfold ε₀Val at hε1; linarith
        have := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at this
      have h2 : ((0 : ℝ) - 4 * ε) ^ 2 ≤ (4 / 100 : ℝ) ^ 2 := by
        unfold ε₀Val at hε1; nlinarith
      linarith
    have hP_abs : |pPoly (uLoc u) 0 ε| ≤ 1 := by
      unfold ε₀Val at hε1
      unfold pPoly; rw [abs_mul]
      have h1 : |rSq (uLoc u) 0 ε - ε ^ 2| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg ε]
      have h2 : |4 * ε ^ 2 - rSq (uLoc u) 0 ε| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg ε]
      nlinarith [abs_nonneg (rSq (uLoc u) 0 ε - ε ^ 2), abs_nonneg (4 * ε ^ 2 - rSq (uLoc u) 0 ε)]
    have := pow_le_pow_left₀ (abs_nonneg _) hP_abs 2
    rwa [sq_abs, one_pow] at this
  have hch0 : 0 ≤ chi u := chi_nonneg u
  have hch1 : chi u ≤ 1 := chi_le_one u
  calc chi u * (pPoly (uLoc u) 0 ε) ^ 2 + (1 - chi u)
      ≤ chi u * 1 + (1 - chi u) := add_le_add_left (mul_le_mul_of_nonneg_left hP_le hch0) _
    _ = 1 := by ring

/-- Exact upper bound `Uglob u 0 ε ≤ 1 / 16` on the local region `|u| ≤ 1 / 16`. -/
lemma Uglob_zero_z_le_local {u ε : ℝ} (hu : |u| ≤ 1 / 16) (hε0 : 0 ≤ ε) (hε1 : ε ≤ ε₀Val) :
    Uglob u 0 ε ≤ 1 / 16 := by
  have hb := (poly_bounds_in_collar hu (by norm_num : |(0 : ℝ)| ≤ 1 / 32) hε0 hε1).1
  exact (le_abs_self _).trans hb

/-! ### Invariance of `{g = 0, Y = 0, z = 0}` under `flowSec` -/

lemma flowSec_on_line_invariants {ε : ℝ} {u₀ t : ℝ} :
    let x := flowSec ε t ((u₀, 0), (pFun u₀, 0))
    x.1.2 = 0 ∧ Yval x.1.1 x.2.1 = 0 ∧ x.2.2 = 0 := by
  have hγ := trajF_solution ε 0 ((u₀, 0), (pFun u₀, 0))
  have hg : (flowSec ε t ((u₀, 0), (pFun u₀, 0))).1.2 = 0 := by
    have := g_eq_exp_of_F hγ t
    change (flowSec ε t ((u₀, 0), (pFun u₀, 0))).1.2 =
      Real.exp (-t) * (flowSec ε 0 ((u₀, 0), (pFun u₀, 0))).1.2 at this
    rw [this, flowSec_zero]; simp
  have hY : Yval (flowSec ε t ((u₀, 0), (pFun u₀, 0))).1.1
      (flowSec ε t ((u₀, 0), (pFun u₀, 0))).2.1 = 0 := by
    have hiff := Yval_zero_iff_of_F hγ 0 t
    change Yval (flowSec ε 0 ((u₀, 0), (pFun u₀, 0))).1.1
        (flowSec ε 0 ((u₀, 0), (pFun u₀, 0))).2.1 = 0 ↔
      Yval (flowSec ε t ((u₀, 0), (pFun u₀, 0))).1.1
        (flowSec ε t ((u₀, 0), (pFun u₀, 0))).2.1 = 0 at hiff
    rw [flowSec_zero] at hiff
    exact hiff.mp (by simp [Yval])
  have hz : (flowSec ε t ((u₀, 0), (pFun u₀, 0))).2.2 = 0 := by
    have hiff := z_zero_iff_of_F hγ 0 t
    change (flowSec ε 0 ((u₀, 0), (pFun u₀, 0))).2.2 = 0 ↔
      (flowSec ε t ((u₀, 0), (pFun u₀, 0))).2.2 = 0 at hiff
    rw [flowSec_zero] at hiff
    exact hiff.mp rfl
  exact ⟨hg, hY, hz⟩

/-- Along any solution starting on `{g = 0, Y = 0, z = 0}`, the `u`-component obeys
`u̇ = ε * Uglob u 0 ε` (since `|pFun u| ≤ 1/32 ≤ 1/4`, so `eta (pFun u) 0 = 1`!). -/
lemma u_line_hasDerivAt (ε u₀ t : ℝ) :
    let u := fun s => (flowSec ε s ((u₀, 0), (pFun u₀, 0))).1.1
    HasDerivAt u (ε * Uglob (u t) 0 ε) t := by
  intro u
  have hd := hasDerivAt_fst_of_prod (hasDerivAt_fst_of_prod
    (flowSec_hasDerivAt ε ((u₀, 0), (pFun u₀, 0)) t))
  obtain ⟨_, hY, hz⟩ := flowSec_on_line_invariants (ε := ε) (u₀ := u₀) (t := t)
  have hy_eq : (flowSec ε t ((u₀, 0), (pFun u₀, 0))).2.1 = pFun (u t) :=
    sub_eq_zero.mp hY
  have he : eta (flowSec ε t ((u₀, 0), (pFun u₀, 0))).2.1
      (flowSec ε t ((u₀, 0), (pFun u₀, 0))).2.2 = 1 := by
    rw [hy_eq, hz]
    exact eta_eq_one (by linarith [pFun_abs_le (u t)]) (by norm_num)
  refine hd.congr_deriv ?_
  change eta (flowSec ε t ((u₀, 0), (pFun u₀, 0))).2.1
      (flowSec ε t ((u₀, 0), (pFun u₀, 0))).2.2 *
    (Yval (u t) (flowSec ε t ((u₀, 0), (pFun u₀, 0))).2.1 +
      ε * Uglob (u t) (flowSec ε t ((u₀, 0), (pFun u₀, 0))).2.2 ε) =
    ε * Uglob (u t) 0 ε
  rw [he, hY, hz]; ring

/-- Trajectory starting at `(u₀, 0, pFun u₀, 0)` stays on the line for all `t`. -/
lemma flowSec_on_line_eq (ε u₀ t : ℝ) :
    let u := (flowSec ε t ((u₀, 0), (pFun u₀, 0))).1.1
    flowSec ε t ((u₀, 0), (pFun u₀, 0)) = ((u, 0), (pFun u, 0)) := by
  intro u
  obtain ⟨hg, hY, hz⟩ := flowSec_on_line_invariants (ε := ε) (u₀ := u₀) (t := t)
  ext
  · rfl
  · exact hg
  · exact sub_eq_zero.mp hY
  · exact hz

/-- For any `ε > 0` and `u₀`, `t ↦ u(t)` is strictly increasing and tends to `±∞`. -/
lemma u_line_strictMono_and_bounds {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ) :
    let u := fun t => (flowSec ε t ((u₀, 0), (pFun u₀, 0))).1.1
    StrictMono u ∧ Tendsto u atTop atTop ∧ Tendsto u atBot atBot := by
  intro u
  obtain ⟨c, hc, hle⟩ := Uglob_zero_z_lower_bound hε
  have hder : ∀ t, c * ε ≤ deriv u t := fun t => by
    rw [(u_line_hasDerivAt ε u₀ t).deriv]
    nlinarith [hle (u t)]
  have hdiff : Differentiable ℝ u := fun t => (u_line_hasDerivAt ε u₀ t).differentiableAt
  have hmono : StrictMono u :=
    strictMono_of_deriv_pos fun t => lt_of_lt_of_le (by positivity) (hder t)
  have htop : Tendsto u atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (show Tendsto (fun t => u 0 + (c * ε) * t) atTop atTop from
        tendsto_atTop_add_const_left atTop (u 0)
          (Tendsto.const_mul_atTop (mul_pos hc hε) tendsto_id))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hge := Convex.mul_sub_le_image_sub_of_le_deriv convex_univ hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun s _ => hder s) 0 (mem_univ 0) t (mem_univ t) ht
    linarith
  have hbot : Tendsto u atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_
      (show Tendsto (fun t => u 0 + (c * ε) * t) atBot atBot from
        tendsto_atBot_add_const_left atBot (u 0)
          (Tendsto.const_mul_atBot (mul_pos hc hε) tendsto_id))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have hge := Convex.mul_sub_le_image_sub_of_le_deriv convex_univ hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun s _ => hder s) t (mem_univ t) 0 (mem_univ 0) ht
    linarith
  exact ⟨hmono, htop, hbot⟩

/-! ### The passage orbit `uPass ε` and strip `A_strip ε` -/

/-- Starting point of the passage cylinder. -/
def uEntry : ℝ := -7 / 1024
/-- Exit point of the passage cylinder. -/
def uExit : ℝ := 7 / 1024

/-- The `u`-coordinate of the passage trajectory starting at `uEntry`. -/
def uPass (ε t : ℝ) : ℝ :=
  (flowSec ε t ((uEntry, 0), (pFun uEntry, 0))).1.1

lemma uPass_zero (ε : ℝ) : uPass ε 0 = uEntry := by
  simp [uPass, flowSec_zero]

lemma uPass_hasDerivAt (ε t : ℝ) :
    HasDerivAt (uPass ε) (ε * Uglob (uPass ε t) 0 ε) t :=
  u_line_hasDerivAt ε uEntry t

lemma uPass_continuous (ε : ℝ) : Continuous (uPass ε) :=
  continuous_iff_continuousAt.mpr fun t => (uPass_hasDerivAt ε t).continuousAt

/-- Exact crossing time `TPass ε > 0` such that `uPass ε (TPass ε) = uExit`. -/
lemma exists_TPass {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ uPass ε T = uExit := by
  obtain ⟨hmono, htop, _⟩ := u_line_strictMono_and_bounds hε uEntry
  obtain ⟨T₁, hT₁⟩ := (htop.eventually_ge_atTop uExit).exists
  have hT₁_nn : 0 ≤ T₁ := by
    by_contra hlt; push Not at hlt
    have hlt' : uPass ε T₁ < uPass ε 0 := hmono hlt
    rw [uPass_zero] at hlt'
    have : uEntry < uExit := by unfold uEntry uExit; norm_num
    change uExit ≤ uPass ε T₁ at hT₁
    linarith
  have hmem : uExit ∈ Icc (uPass ε 0) (uPass ε T₁) := by
    rw [uPass_zero]; exact ⟨by unfold uEntry uExit; norm_num, hT₁⟩
  obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc hT₁_nn (uPass_continuous ε).continuousOn hmem
  have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 => by
    rw [← h0, uPass_zero] at hT_eq; unfold uEntry uExit at hT_eq; norm_num at hT_eq
  exact ⟨T, hT_pos, hT_eq⟩

def TPass (ε : ℝ) : ℝ :=
  if h : 0 < ε then (exists_TPass h).choose else 1

lemma TPass_pos {ε : ℝ} (hε : 0 < ε) : 0 < TPass ε := by
  simp only [TPass, hε, ↓reduceDIte]
  exact (exists_TPass hε).choose_spec.1

lemma uPass_TPass {ε : ℝ} (hε : 0 < ε) : uPass ε (TPass ε) = uExit := by
  simp only [TPass, hε, ↓reduceDIte]
  exact (exists_TPass hε).choose_spec.2

/-- Exact crossing time `t_hit` at which `uPass ε` reaches a target `v ∈ [uEntry, uExit]`. -/
lemma exists_uPass_hit {ε : ℝ} (hε : 0 < ε) {v : ℝ} (hv1 : uEntry ≤ v) (hv2 : v ≤ uExit) :
    ∃ t ∈ Icc 0 (TPass ε), uPass ε t = v := by
  have hmem : v ∈ Icc (uPass ε 0) (uPass ε (TPass ε)) := by
    rw [uPass_zero, uPass_TPass hε]; exact ⟨hv1, hv2⟩
  exact intermediate_value_Icc (TPass_pos hε).le (uPass_continuous ε).continuousOn hmem

/-- Physical slow-time lower bound: moving `u` from `v₁` to `v₂` inside `[-1/16, 1/16]`
takes slow time `ε * (t₂ - t₁) ≥ 16 * (v₂ - v₁)`. -/
lemma slow_time_ge_of_uPass {ε : ℝ} (hε : 0 < ε) (hε1 : ε < ε₀Val) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc 0 (TPass ε)) (ht₂ : t₂ ∈ Icc 0 (TPass ε)) (hle : t₁ ≤ t₂) :
    16 * (uPass ε t₂ - uPass ε t₁) ≤ ε * (t₂ - t₁) := by
  obtain ⟨hmono, _, _⟩ := u_line_strictMono_and_bounds hε uEntry
  have hder : ∀ s ∈ Icc t₁ t₂, deriv (uPass ε) s ≤ ε / 16 := by
    intro s hs
    rw [(uPass_hasDerivAt ε s).deriv]
    have hlo : uEntry ≤ uPass ε s := by
      rw [← uPass_zero ε]; exact hmono.monotone (ht₁.1.trans hs.1)
    have hhi : uPass ε s ≤ uExit := by
      rw [← uPass_TPass hε]; exact hmono.monotone (hs.2.trans ht₂.2)
    have habs : |uPass ε s| ≤ 1 / 16 :=
      abs_le.mpr ⟨by unfold uEntry at hlo; linarith, by unfold uExit at hhi; linarith⟩
    have hub := Uglob_zero_z_le_local habs hε.le hε1.le
    nlinarith
  have hmvt := (convex_Icc t₁ t₂).image_sub_le_mul_sub_of_deriv_le
    (uPass_continuous ε).continuousOn
    (fun s _ => (uPass_hasDerivAt ε s).differentiableAt.differentiableWithinAt)
    (fun s hs => hder s (interior_subset hs)) t₁ ⟨le_rfl, hle⟩ t₂ ⟨hle, le_rfl⟩ hle
  linarith

/-- The passage cylinder `A_strip ε`, swept by the exact orbits on `{g = 0, Y = 0, z = 0}`. -/
def A_strip (ε : ℝ) : Strip Section where
  path q := (q.1 + TPass ε * q.2, ((uPass ε (TPass ε * q.2), 0), (pFun (uPass ε (TPass ε * q.2)), 0)))
  duration _ := TPass ε

/-- Inside `[-1/16, 1/16]`, `(uPass ε t, 0, pFun (uPass ε t), 0)` is strictly inside `s_slice.box`
and `D_open`. -/
lemma uPass_mem_s_slice_box {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 (TPass ε)) :
    (uPass ε t, pFun (uPass ε t), (0 : ℝ)) ∈ s_slice.box := by
  obtain ⟨hmono, _, _⟩ := u_line_strictMono_and_bounds hε uEntry
  have hlo : uEntry ≤ uPass ε t := by rw [← uPass_zero ε]; exact hmono.monotone ht.1
  have hhi : uPass ε t ≤ uExit := by rw [← uPass_TPass hε]; exact hmono.monotone ht.2
  have habs : |uPass ε t| ≤ 9 / 1024 :=
    abs_le.mpr ⟨by unfold uEntry at hlo; linarith, by unfold uExit at hhi; linarith⟩
  rw [s_slice, Metric.mem_ball, dist_zero_right]
  change max |uPass ε t| (max |pFun (uPass ε t)| |(0 : ℝ)|) < 1 / 64
  refine max_lt (by linarith) (max_lt ?_ (by norm_num))
  rw [pFun_eq_on_local (by linarith), abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [abs_le.mp habs]

lemma uPass_mem_D_open {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 (TPass ε)) :
    ((uPass ε t, (0 : ℝ)), (pFun (uPass ε t), (0 : ℝ))) ∈ D_open := by
  obtain ⟨hmono, _, _⟩ := u_line_strictMono_and_bounds hε uEntry
  have hlo : uEntry ≤ uPass ε t := by rw [← uPass_zero ε]; exact hmono.monotone ht.1
  have hhi : uPass ε t ≤ uExit := by rw [← uPass_TPass hε]; exact hmono.monotone ht.2
  have habs : |uPass ε t| ≤ 9 / 1024 :=
    abs_le.mpr ⟨by unfold uEntry at hlo; linarith, by unfold uExit at hhi; linarith⟩
  refine ⟨by linarith, by norm_num, by linarith [pFun_abs_le (uPass ε t)], by norm_num⟩

/-- Exact sheet property for `wingZero` (holds identically for both `F_witness` and `G_witness`!). -/
lemma sheet_wingZero {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) (D : Set Plane)
    (hD : ∀ u ∈ D, layer u ∈ s_slice.box) :
    sheet s_slice ε CVal D wingZero := by
  refine ⟨Metric.isOpen_ball, Subset.rfl, ?_, ?_⟩
  · intro u hu
    have hgr : graph wingZero u = layer u := by simp [graph, wingZero, layer]
    refine ⟨by rw [hgr]; exact hD u hu, contDiffAt_const, ?_, ?_⟩
    · simp only [wingZero, abs_zero]; exact mul_nonneg CVal_pos.le hε.1.le
    · simp only [wingZero, fderiv_const_apply, norm_zero]; exact mul_nonneg CVal_pos.le hε.1.le
  · intro q hq _ _
    have hq_norm : max |q.1| (max |q.2.1| |q.2.2|) < 1 / 64 := by
      simpa [s_slice, Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hq
    have hqx : |q.1| < 1 / 8 := by
      have h1 : |q.1| < 1 / 64 := lt_of_le_of_lt (le_max_left _ _) hq_norm
      linarith
    have hstay := flowSec_box_to_collar ⟨hε.1.le, hε.2⟩ hq 1 ⟨zero_le_one, le_rfl⟩
    have hsx : |(s_slice.step ε q).1| < 1 / 8 := by
      have h1 : |(flowSec ε 1 (s_slice.embed ε q)).1.1| < 1 / 16 := hstay.2.1
      change |(P_ret ε (s_slice.embed ε q)).1.1| < 1 / 8
      change |(flowSec ε 1 (s_slice.embed ε q)).1.1| < 1 / 8
      linarith
    have hiff := Yval_zero_iff_of_F (trajF_solution ε 0 (s_slice.embed ε q)) 0 1
    change Yval (flowSec ε 0 (s_slice.embed ε q)).1.1 (flowSec ε 0 (s_slice.embed ε q)).2.1 = 0 ↔
      Yval (flowSec ε 1 (s_slice.embed ε q)).1.1 (flowSec ε 1 (s_slice.embed ε q)).2.1 = 0 at hiff
    rw [flowSec_zero] at hiff
    have hq_eq : q = graph wingZero (base q) ↔ Yval q.1 q.2.1 = 0 := by
      simp only [graph, wingZero, base, Yval, add_zero, pFun_eq_on_local hqx.le]
      constructor
      · intro h; have hy := congrArg (fun a : Three => a.2.1) h; dsimp only at hy; linarith
      · intro h; refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; linarith
    have hs_eq : s_slice.step ε q = graph wingZero (base (s_slice.step ε q)) ↔
        Yval (s_slice.step ε q).1 (s_slice.step ε q).2.1 = 0 := by
      simp only [graph, wingZero, base, Yval, add_zero, pFun_eq_on_local hsx.le]
      constructor
      · intro h; have hy := congrArg (fun a : Three => a.2.1) h; dsimp only at hy; linarith
      · intro h; refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp only; linarith
    rw [hq_eq, hs_eq]
    exact hiff

/-- Embedded `C¹` annulus property for `A_strip ε` in `F_witness`. -/
lemma annulus_A_strip_F {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) :
    annulus (tube F_witness D_open P_ret ε) (A_strip ε) := by
  have hT_pos : 0 < TPass ε := TPass_pos hε.1
  constructor
  · intro q hq
    have ht_mem : TPass ε * q.2 ∈ Icc 0 (TPass ε) :=
      ⟨mul_nonneg hT_pos.le hq.1, mul_le_of_le_one_right hT_pos.le hq.2⟩
    have hpath_eq : (A_strip ε).path = fun r : Plane =>
        (r.1 + TPass ε * r.2, flowSec ε (TPass ε * r.2) ((uEntry, 0), (pFun uEntry, 0))) := by
      funext r
      simp only [A_strip]
      exact congrArg (Prod.mk (r.1 + TPass ε * r.2))
        (flowSec_on_line_eq ε uEntry (TPass ε * r.2)).symm
    have hsm : ContDiffAt ℝ 1 (A_strip ε).path q := by
      rw [hpath_eq]
      have h1 : ContDiffAt ℝ 1 (fun r : Plane => r.1 + TPass ε * r.2) q :=
        contDiffAt_fst.add (contDiffAt_const.mul contDiffAt_snd)
      have hu : ContDiffAt ℝ 1 (fun r : Plane => uPass ε (TPass ε * r.2)) q := by
        have hu_sm : ContDiff ℝ 1 (uPass ε) :=
          contDiff_one_iff_deriv.mpr
            ⟨fun t => (uPass_hasDerivAt ε t).differentiableAt, by
              have heq : deriv (uPass ε) = fun t => ε * Uglob (uPass ε t) 0 ε :=
                funext fun t => (uPass_hasDerivAt ε t).deriv
              rw [heq]
              exact continuous_const.mul (Uglob_contDiff.continuous.comp
                ((uPass_continuous ε).prodMk (continuous_const.prodMk continuous_const)))⟩
        exact hu_sm.contDiffAt.comp q (contDiffAt_const.mul contDiffAt_snd)
      have hp : ContDiffAt ℝ 1 (fun r : Plane => pFun (uPass ε (TPass ε * r.2))) q :=
        (pFun_contDiff.contDiffAt.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).comp q hu
      have h2 : ContDiffAt ℝ 1 (fun r : Plane =>
          ((uPass ε (TPass ε * r.2), (0 : ℝ)), (pFun (uPass ε (TPass ε * r.2)), (0 : ℝ)))) q :=
        (hu.prodMk contDiffAt_const).prodMk (hp.prodMk contDiffAt_const)
      have hfun_eq : (fun r : Plane =>
          (r.1 + TPass ε * r.2, flowSec ε (TPass ε * r.2) ((uEntry, 0), (pFun uEntry, 0)))) =
          (fun r : Plane => (r.1 + TPass ε * r.2,
            ((uPass ε (TPass ε * r.2), (0 : ℝ)), (pFun (uPass ε (TPass ε * r.2)), (0 : ℝ))))) :=
        funext fun r => congrArg (Prod.mk _) (flowSec_on_line_eq ε uEntry (TPass ε * r.2))
      rw [hfun_eq]
      exact h1.prodMk h2
    have hdt : HasDerivAt (fun t => (A_strip ε).path (q.1, t))
        ((A_strip ε).duration q.1 • (tube F_witness D_open P_ret ε).field ((A_strip ε).path q)) q.2 := by
      have h1 : HasDerivAt (fun t => q.1 + TPass ε * t) (TPass ε) q.2 :=
        (((hasDerivAt_id q.2).const_mul (TPass ε)).const_add q.1).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t => flowSec ε (TPass ε * t) ((uEntry, 0), (pFun uEntry, 0)))
          (TPass ε • speedSecF ε (flowSec ε (TPass ε * q.2) ((uEntry, 0), (pFun uEntry, 0)))) q.2 := by
        have hcomp := HasDerivAt.scomp q.2
          (flowSec_hasDerivAt ε ((uEntry, 0), (pFun uEntry, 0)) (TPass ε * q.2))
          (((hasDerivAt_id q.2).const_mul (TPass ε)).congr_deriv (by ring))
        exact hcomp
      have heq_f : (fun t => (A_strip ε).path (q.1, t)) =
          fun t => (q.1 + TPass ε * t, flowSec ε (TPass ε * t) ((uEntry, 0), (pFun uEntry, 0))) :=
        funext fun t => congrFun hpath_eq (q.1, t)
      rw [heq_f]
      have hpt_eq : (A_strip ε).path q =
          (q.1 + TPass ε * q.2, flowSec ε (TPass ε * q.2) ((uEntry, 0), (pFun uEntry, 0))) :=
        congrFun hpath_eq q
      rw [hpt_eq]
      exact (h1.prodMk h2).congr_deriv (by
        simp only [A_strip, tube, speed, F_witness, speedSecF, Prod.smul_mk, smul_eq_mul, mul_one])
    have hinj : Function.Injective (fderiv ℝ (A_strip ε).path q) := by
      have hdiff : DifferentiableAt ℝ (A_strip ε).path q := hsm.differentiableAt (by norm_num)
      have hda : HasDerivAt (fun a => (A_strip ε).path (a, q.2)) (1, 0) q.1 := by
        have : (fun a => (A_strip ε).path (a, q.2)) =
            fun a => (a + TPass ε * q.2, ((uPass ε (TPass ε * q.2), 0),
              (pFun (uPass ε (TPass ε * q.2)), 0))) := rfl
        rw [this]
        exact (((hasDerivAt_id q.1).add_const _).prodMk (hasDerivAt_const q.1 _))
      have hfa : fderiv ℝ (A_strip ε).path q (1, 0) = (1, 0) :=
        (hdiff.hasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => (a, q.2)) q.1
          ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).unique hda
      have hft : fderiv ℝ (A_strip ε).path q (0, 1) =
          (TPass ε, TPass ε • speedSecF ε (flowSec ε (TPass ε * q.2) ((uEntry, 0), (pFun uEntry, 0)))) := by
        have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (q.1, t)) q.2
          ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
        have huq := hcomp.unique hdt
        rw [huq]
        have hpt_eq : (A_strip ε).path q =
            (q.1 + TPass ε * q.2, flowSec ε (TPass ε * q.2) ((uEntry, 0), (pFun uEntry, 0))) :=
          congrFun hpath_eq q
        rw [hpt_eq]
        simp only [A_strip, tube, speed, F_witness, speedSecF, Prod.smul_mk, smul_eq_mul, mul_one]
      have hupos : 0 < (speedSecF ε (flowSec ε (TPass ε * q.2) ((uEntry, 0), (pFun uEntry, 0)))).1.1 := by
        change 0 < eta _ _ * (Yval _ _ + ε * Uglob _ _ ε)
        have hline := flowSec_on_line_invariants (ε := ε) (u₀ := uEntry) (t := TPass ε * q.2)
        have hy_eq : (flowSec ε (TPass ε * q.2) ((uEntry, 0), (pFun uEntry, 0))).2.1 =
            pFun (uPass ε (TPass ε * q.2)) := sub_eq_zero.mp hline.2.1
        have hY_eq : Yval (flowSec ε (TPass ε * q.2) ((uEntry, 0), (pFun uEntry, 0))).1.1
            (flowSec ε (TPass ε * q.2) ((uEntry, 0), (pFun uEntry, 0))).2.1 = 0 := hline.2.1
        rw [hy_eq, hline.2.2, eta_eq_one (by linarith [pFun_abs_le (uPass ε (TPass ε * q.2))]) (by norm_num)]
        change 0 < 1 * (Yval (flowSec ε (TPass ε * q.2) ((uEntry, 0), (pFun uEntry, 0))).1.1
            (pFun (uPass ε (TPass ε * q.2))) + ε * Uglob _ 0 ε)
        rw [← hy_eq, hY_eq, zero_add, one_mul]
        exact mul_pos hε.1 (Uglob_zero_z_pos hε.1 _)
      intro v₁ v₂ hv
      have hsub : fderiv ℝ (A_strip ε).path q (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
      have hdecomp : v₁ - v₂ = (v₁.1 - v₂.1) • (1, 0) + (v₁.2 - v₂.2) • (0, 1) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, hfa, hft] at hsub
      have h2_eq : (v₁.2 - v₂.2) * (TPass ε *
          (speedSecF ε (flowSec ε (TPass ε * q.2) ((uEntry, 0), (pFun uEntry, 0)))).1.1) = 0 := by
        have := congrArg (fun a : Lift => a.2.1.1) hsub
        simpa [mul_assoc] using this
      have hpos_prod : 0 < TPass ε *
          (speedSecF ε (flowSec ε (TPass ε * q.2) ((uEntry, 0), (pFun uEntry, 0)))).1.1 :=
        mul_pos hT_pos hupos
      have hv2 : v₁.2 = v₂.2 := sub_eq_zero.mp ((mul_eq_zero.mp h2_eq).resolve_right hpos_prod.ne')
      have h1_eq : v₁.1 - v₂.1 = 0 := by
        have := congrArg (fun a : Lift => a.1) hsub
        simpa [hv2] using this
      have hv1 : v₁.1 = v₂.1 := sub_eq_zero.mp h1_eq
      ext <;> assumption
    exact ⟨hsm, hinj, uPass_mem_D_open hε.1 ht_mem, by simp [tube, speed, F_witness], hT_pos, hdt⟩
  · -- Injectivity modulo integer shifts in entry label `a`
    intro a ha b hb
    obtain ⟨hmono, _, _⟩ := u_line_strictMono_and_bounds hε.1 uEntry
    constructor
    · rintro ⟨m, hθ, hsec⟩
      simp only [tube, ContinuousLinearMap.id_apply, ite_self, A_strip] at hθ hsec
      have hu_eq : uPass ε (TPass ε * b.2) = uPass ε (TPass ε * a.2) := by
        have := congrArg (fun x : Section => x.1.1) hsec
        simpa using this
      have ht_eq : TPass ε * b.2 = TPass ε * a.2 := hmono.injective hu_eq
      have h2_eq : a.2 = b.2 := (mul_left_cancel₀ hT_pos.ne' ht_eq).symm
      refine ⟨⟨m, by linarith⟩, h2_eq⟩
    · rintro ⟨⟨m, hm⟩, h2⟩
      refine ⟨m, ?_, ?_⟩
      · simp [A_strip, hm, h2]; ring
      · simp [tube, A_strip, h2]

/-- `annulus` also holds for `G_witness` because `A_strip ε` stays entirely in `D_open`. -/
lemma annulus_A_strip_G {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) :
    annulus (tube G_witness D_open P_ret ε) (A_strip ε) := by
  have hF := annulus_A_strip_F hε
  refine ⟨fun q hq => ?_, hF.2⟩
  obtain ⟨hsm, hinj, hmem, hpos1, hdur, hdt⟩ := hF.1 q hq
  have hfg : G_witness ε ((A_strip ε).path q) = F_witness ε ((A_strip ε).path q) :=
    (((agree_F_G.2.2 _ hmem).2 ε ⟨hε.1.le, hε.2⟩ ((A_strip ε).path q).1).1).symm
  have hsp : speed G_witness ε ((A_strip ε).path q) = speed F_witness ε ((A_strip ε).path q) := by
    simp [speed, hfg]
  exact ⟨hsm, hinj, hmem, by dsimp only [tube]; rw [hsp]; exact hpos1, hdur,
    by dsimp only [tube]; rw [hsp]; exact hdt⟩

/-- `reaches` lemma for points on the passage line inside `s_slice.box`. -/
lemma reaches_wingZero_of_uPass {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc 0 (TPass ε)) (ht₂ : t₂ ∈ Icc 0 (TPass ε))
    (hstep_int : ∃ n : ℕ, t₂ = t₁ + (n : ℝ)) :
    reaches s_slice ε wingZero
      (uPass ε t₁, -uPass ε t₁ ^ 2 / 2, 0) (uPass ε t₂, -uPass ε t₂ ^ 2 / 2, 0) := by
  obtain ⟨n, rfl⟩ := hstep_int
  refine ⟨n, fun j => (uPass ε (t₁ + j), -uPass ε (t₁ + j) ^ 2 / 2, 0), by simp, by simp, ?_, ?_⟩
  · intro j hj
    have htj : t₁ + (j : ℝ) ∈ Icc 0 (TPass ε) :=
      ⟨by linarith [ht₁.1, Nat.cast_nonneg (α := ℝ) j],
       by linarith [ht₂.2, (Nat.cast_le (α := ℝ)).mpr hj]⟩
    have hbox := uPass_mem_s_slice_box hε.1 htj
    have hlo : uEntry ≤ uPass ε (t₁ + j) := by
      rw [← uPass_zero ε]; exact (u_line_strictMono_and_bounds hε.1 uEntry).1.monotone htj.1
    have hhi : uPass ε (t₁ + j) ≤ uExit := by
      rw [← uPass_TPass hε.1]; exact (u_line_strictMono_and_bounds hε.1 uEntry).1.monotone htj.2
    have hpf : pFun (uPass ε (t₁ + j)) = -uPass ε (t₁ + j) ^ 2 / 2 :=
      pFun_eq_on_local (abs_le.mpr ⟨by unfold uEntry at hlo; linarith, by unfold uExit at hhi; linarith⟩)
    change (uPass ε (t₁ + j), -uPass ε (t₁ + j) ^ 2 / 2, (0 : ℝ)) ∈ s_slice.box
    rw [← hpf]; exact hbox
  · intro j hj
    have htj : t₁ + (j : ℝ) ∈ Icc 0 (TPass ε) :=
      ⟨by linarith [ht₁.1, Nat.cast_nonneg (α := ℝ) j],
       by linarith [ht₂.2, (Nat.cast_le (α := ℝ)).mpr hj.le]⟩
    have htj1 : t₁ + ((j + 1 : ℕ) : ℝ) ∈ Icc 0 (TPass ε) :=
      ⟨by linarith [ht₁.1, Nat.cast_nonneg (α := ℝ) (j + 1)],
       by linarith [ht₂.2, (Nat.cast_le (α := ℝ)).mpr hj]⟩
    have hpf_of : ∀ s ∈ Icc 0 (TPass ε), pFun (uPass ε s) = -uPass ε s ^ 2 / 2 := fun s hs => by
      have hlo : uEntry ≤ uPass ε s := by
        rw [← uPass_zero ε]; exact (u_line_strictMono_and_bounds hε.1 uEntry).1.monotone hs.1
      have hhi : uPass ε s ≤ uExit := by
        rw [← uPass_TPass hε.1]; exact (u_line_strictMono_and_bounds hε.1 uEntry).1.monotone hs.2
      exact pFun_eq_on_local (abs_le.mpr ⟨by unfold uEntry at hlo; linarith, by unfold uExit at hhi; linarith⟩)
    have hflow : flowSec ε 1 ((uPass ε (t₁ + j), 0), (pFun (uPass ε (t₁ + j)), 0)) =
        ((uPass ε (t₁ + (j + 1 : ℕ)), 0), (pFun (uPass ε (t₁ + (j + 1 : ℕ))), 0)) := by
      have h1 : flowSec ε (t₁ + j) ((uEntry, 0), (pFun uEntry, 0)) =
          ((uPass ε (t₁ + j), 0), (pFun (uPass ε (t₁ + j)), 0)) :=
        flowSec_on_line_eq ε uEntry (t₁ + j)
      have h2 : flowSec ε (t₁ + (j + 1 : ℕ)) ((uEntry, 0), (pFun uEntry, 0)) =
          ((uPass ε (t₁ + (j + 1 : ℕ)), 0), (pFun (uPass ε (t₁ + (j + 1 : ℕ))), 0)) :=
        flowSec_on_line_eq ε uEntry (t₁ + (j + 1 : ℕ))
      rw [← h1, ← flowSec_add, show (1 : ℝ) + (t₁ + (j : ℝ)) = t₁ + ((j + 1 : ℕ) : ℝ) by push_cast; ring, h2]
    change let r := flowSec ε 1 ((uPass ε (t₁ + j), 0), (-uPass ε (t₁ + j) ^ 2 / 2, 0))
      (r.1.1, r.2.1, r.2.2) = (uPass ε (t₁ + (j + 1 : ℕ)), -uPass ε (t₁ + (j + 1 : ℕ)) ^ 2 / 2, 0)
    rw [← hpf_of _ htj, hflow, hpf_of _ htj1]

/-- For small `ε > 0`, `u` advances by at most `ε / 16 < 1 / 1600` per fast turn,
so every hit `t ∈ [0, TPass ε]` is reached from `p_patches.left` forward and reaches `p_patches.right` forward! -/
lemma passage_F {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) :
    passage (tube F_witness D_open P_ret ε) s_slice ε CVal δVal p_patches
      wingZero wingZero (A_strip ε) := by
  have hT_pos : 0 < TPass ε := TPass_pos hε.1
  have hshL : sheet s_slice ε CVal p_patches.left wingZero :=
    sheet_wingZero hε _ fun u hu => (regular_s_slice.2.2.2.2.1 u (subset_closure hu)).2
  have hshR : sheet s_slice ε CVal p_patches.right wingZero :=
    sheet_wingZero hε _ fun u hu => (regular_s_slice.2.2.2.2.2 u (subset_closure hu)).2
  obtain ⟨hmono, _, _⟩ := u_line_strictMono_and_bounds hε.1 uEntry
  have hstep_u : ∀ s ∈ Icc 0 (TPass ε), s + 1 ∈ Icc 0 (TPass ε) →
      uPass ε (s + 1) - uPass ε s ≤ 1 / 1600 := by
    intro s hs hs1
    have h := slow_time_ge_of_uPass hε.1 hε.2 hs hs1 (by linarith)
    have hεv : ε < 1 / 100 := hε.2
    linarith
  have hpf_of : ∀ s ∈ Icc 0 (TPass ε), pFun (uPass ε s) = -uPass ε s ^ 2 / 2 := fun s hs => by
    have hlo : uEntry ≤ uPass ε s := by rw [← uPass_zero ε]; exact hmono.monotone hs.1
    have hhi : uPass ε s ≤ uExit := by rw [← uPass_TPass hε.1]; exact hmono.monotone hs.2
    exact pFun_eq_on_local (abs_le.mpr ⟨by unfold uEntry at hlo; linarith, by unfold uExit at hhi; linarith⟩)
  -- Helper: find a hit in `Ioo (-1/128) (-1/256)` with `t - n` for some `n : ℕ`
  have hreach_in : ∀ s ∈ Icc 0 (TPass ε),
      (uPass ε s, -uPass ε s ^ 2 / 2, (0 : ℝ)) ∈ incoming s_slice ε p_patches wingZero := by
    intro s hs
    by_cases hleft : uPass ε s < -1 / 256
    · -- Already in `p_patches.left` (length 0 chain)!
      have hlo : uEntry ≤ uPass ε s := by rw [← uPass_zero ε]; exact hmono.monotone hs.1
      have hmemL : (uPass ε s, (0 : ℝ)) ∈ p_patches.left :=
        ⟨⟨by unfold uEntry at hlo; linarith, hleft⟩, by norm_num⟩
      refine ⟨(uPass ε s, 0), hmemL, 0, fun _ => (uPass ε s, -uPass ε s ^ 2 / 2, 0),
        by simp [graph, wingZero], rfl, ?_, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
      intro _ _
      have := uPass_mem_s_slice_box hε.1 hs
      rwa [hpf_of s hs] at this
    · push Not at hleft
      -- Step backward by `n = ⌈s⌉₊` or find `k ∈ ℕ` with `s - k ∈ [0, TPass ε]` and `uPass ε (s - k) ∈ (-1/128, -1/256)`.
      let k : ℕ := ⌊s⌋₊
      have hks : ∀ m : ℕ, m ≤ k → s - (m : ℝ) ∈ Icc 0 (TPass ε) := fun m hm =>
        ⟨by have : (m : ℝ) ≤ s := (Nat.cast_le.mpr hm).trans (Nat.floor_le hs.1); linarith,
         by linarith [hs.2, Nat.cast_nonneg (α := ℝ) m]⟩
      let S := {m : ℕ | m ≤ k ∧ uPass ε (s - m) < -1 / 256}
      have hS_ne : S.Nonempty := by
        refine ⟨k, le_rfl, ?_⟩
        have hsmall : s - (k : ℝ) ≤ 1 := by
          have := Nat.lt_floor_add_one s; linarith
        have h0 : uPass ε (s - k) - uPass ε 0 ≤ 1 / 1600 := by
          have h := slow_time_ge_of_uPass hε.1 hε.2 ⟨le_rfl, hT_pos.le⟩ (hks k le_rfl) (hks k le_rfl).1
          have hεv : ε < 1 / 100 := hε.2
          have hmul : ε * ((s - (k : ℝ)) - 0) ≤ ε * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hε.1.le
          linarith
        rw [uPass_zero] at h0; unfold uEntry at h0; linarith
      set m₀ : ℕ := Nat.find hS_ne
      have hm₀_spec : m₀ ≤ k ∧ uPass ε (s - m₀) < -1 / 256 := Nat.find_spec hS_ne
      have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero fun h0 => by
        have hlt := hm₀_spec.2
        rw [h0, Nat.cast_zero, sub_zero] at hlt; linarith
      have hprev_ge : -1 / 256 ≤ uPass ε (s - (m₀ - 1 : ℕ)) := by
        by_contra hlt; push Not at hlt
        have hmin := Nat.find_min hS_ne (by omega : m₀ - 1 < m₀)
        exact hmin ⟨le_trans (Nat.sub_le _ _) hm₀_spec.1, hlt⟩
      have hstep_m : uPass ε (s - (m₀ - 1 : ℕ)) - uPass ε (s - m₀) ≤ 1 / 1600 := by
        have heq : (s - (m₀ : ℝ)) + 1 = s - ((m₀ - 1 : ℕ) : ℝ) := by
          have : (m₀ : ℝ) = ((m₀ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hm₀_pos).symm
          linarith
        rw [← heq]
        exact hstep_u (s - m₀) (hks m₀ hm₀_spec.1)
          (by rw [heq]; exact hks (m₀ - 1) (le_trans (Nat.sub_le _ _) hm₀_spec.1))
      have hmemL : (uPass ε (s - m₀), (0 : ℝ)) ∈ p_patches.left :=
        ⟨⟨by
          have h1 : -1 / 256 ≤ uPass ε (s - (m₀ - 1 : ℕ)) := hprev_ge
          have h2 : uPass ε (s - (m₀ - 1 : ℕ)) - uPass ε (s - m₀) ≤ 1 / 1600 := hstep_m
          linarith, hm₀_spec.2⟩, by norm_num⟩
      refine ⟨(uPass ε (s - m₀), 0), hmemL, ?_⟩
      simpa [graph, wingZero] using reaches_wingZero_of_uPass hε (hks m₀ hm₀_spec.1) hs ⟨m₀, by ring⟩
  have hreach_out : ∀ s ∈ Icc 0 (TPass ε),
      (uPass ε s, -uPass ε s ^ 2 / 2, (0 : ℝ)) ∈ outgoing s_slice ε p_patches wingZero := by
    intro s hs
    by_cases hright : 1 / 256 < uPass ε s
    · have hhi : uPass ε s ≤ uExit := by rw [← uPass_TPass hε.1]; exact hmono.monotone hs.2
      have hmemR : (uPass ε s, (0 : ℝ)) ∈ p_patches.right :=
        ⟨⟨hright, by unfold uExit at hhi; linarith⟩, by norm_num⟩
      refine ⟨(uPass ε s, 0), hmemR, 0, fun _ => (uPass ε s, -uPass ε s ^ 2 / 2, 0),
        rfl, by simp [graph, wingZero], ?_, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
      intro _ _
      have := uPass_mem_s_slice_box hε.1 hs
      rwa [hpf_of s hs] at this
    · push Not at hright
      let k : ℕ := ⌊TPass ε - s⌋₊
      have hks : ∀ m : ℕ, m ≤ k → s + (m : ℝ) ∈ Icc 0 (TPass ε) := fun m hm =>
        ⟨by linarith [hs.1, Nat.cast_nonneg (α := ℝ) m],
         by have : (m : ℝ) ≤ TPass ε - s := (Nat.cast_le.mpr hm).trans (Nat.floor_le (by linarith [hs.2])); linarith⟩
      let S := {m : ℕ | m ≤ k ∧ 1 / 256 < uPass ε (s + m)}
      have hS_ne : S.Nonempty := by
        refine ⟨k, le_rfl, ?_⟩
        have hsmall : TPass ε - (s + k) ≤ 1 := by
          have := Nat.lt_floor_add_one (TPass ε - s); linarith
        have h0 : uPass ε (TPass ε) - uPass ε (s + k) ≤ 1 / 1600 := by
          have h := slow_time_ge_of_uPass hε.1 hε.2 (hks k le_rfl) ⟨hT_pos.le, le_rfl⟩ (hks k le_rfl).2
          have hεv : ε < 1 / 100 := hε.2
          have hmul : ε * (TPass ε - (s + (k : ℝ))) ≤ ε * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hε.1.le
          linarith
        rw [uPass_TPass hε.1] at h0; unfold uExit at h0; linarith
      set m₀ : ℕ := Nat.find hS_ne
      have hm₀_spec : m₀ ≤ k ∧ 1 / 256 < uPass ε (s + m₀) := Nat.find_spec hS_ne
      have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero fun h0 => by
        have hlt := hm₀_spec.2
        rw [h0, Nat.cast_zero, add_zero] at hlt; linarith
      have hprev_le : uPass ε (s + (m₀ - 1 : ℕ)) ≤ 1 / 256 := by
        by_contra hlt; push Not at hlt
        have hmin := Nat.find_min hS_ne (by omega : m₀ - 1 < m₀)
        exact hmin ⟨le_trans (Nat.sub_le _ _) hm₀_spec.1, hlt⟩
      have hstep_m : uPass ε (s + m₀) - uPass ε (s + (m₀ - 1 : ℕ)) ≤ 1 / 1600 := by
        have heq : (s + ((m₀ - 1 : ℕ) : ℝ)) + 1 = s + (m₀ : ℝ) := by
          have : (m₀ : ℝ) = ((m₀ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hm₀_pos).symm
          linarith
        rw [← heq]
        exact hstep_u (s + (m₀ - 1 : ℕ))
          (hks (m₀ - 1) (le_trans (Nat.sub_le _ _) hm₀_spec.1))
          (by rw [heq]; exact hks m₀ hm₀_spec.1)
      have hmemR : (uPass ε (s + m₀), (0 : ℝ)) ∈ p_patches.right :=
        ⟨⟨hm₀_spec.2, by
          have h1 : uPass ε (s + (m₀ - 1 : ℕ)) ≤ 1 / 256 := hprev_le
          have h2 : uPass ε (s + m₀) - uPass ε (s + (m₀ - 1 : ℕ)) ≤ 1 / 1600 := hstep_m
          linarith⟩, by norm_num⟩
      refine ⟨(uPass ε (s + m₀), 0), hmemR, ?_⟩
      simpa [graph, wingZero] using reaches_wingZero_of_uPass hε hs (hks m₀ hm₀_spec.1) ⟨m₀, rfl⟩
  refine ⟨hshL, hshR, annulus_A_strip_F hε, ?_⟩
  intro a
  constructor
  · intro t ht hhit
    rcases hhit with ⟨m, hm⟩
    have hts : TPass ε * t ∈ Icc 0 (TPass ε) :=
      ⟨mul_nonneg hT_pos.le ht.1, mul_le_of_le_one_right hT_pos.le ht.2⟩
    refine ⟨(uPass ε (TPass ε * t), -uPass ε (TPass ε * t) ^ 2 / 2, 0),
      ⟨hreach_in _ hts, hreach_out _ hts⟩, m, ?_, ?_⟩
    · simpa [A_strip] using hm
    · simp only [tube, ContinuousLinearMap.id_apply, ite_self, A_strip, s_slice]
      rw [hpf_of _ hts]
  · -- Pick four hits `b < c < d < e` inside `p_patches.left` and `p_patches.right`.
    have hhit_in : ∀ {v₁ v₂ : ℝ}, uEntry ≤ v₁ → v₁ < v₂ → v₂ ≤ uExit →
        1 / 1600 < v₂ - v₁ →
        ∃ t ∈ Icc (0 : ℝ) 1, hit (A_strip ε) a t ∧
          uPass ε (TPass ε * t) ∈ Ioo v₁ v₂ := by
      intro v₁ v₂ h1 h12 h2 hgap
      obtain ⟨s₁, hs₁, hvs₁⟩ := exists_uPass_hit hε.1 h1 (h12.le.trans h2)
      obtain ⟨s₂, hs₂, hvs₂⟩ := exists_uPass_hit hε.1 (h1.trans h12.le) h2
      have hs12 : s₁ < s₂ := (show StrictMono (uPass ε) from hmono).lt_iff_lt.mp
        (by rw [hvs₁, hvs₂]; exact h12)
      have hdur : 1 < s₂ - s₁ := by
        have h := slow_time_ge_of_uPass hε.1 hε.2 hs₁ hs₂ hs12.le
        have hεv : ε < 1 / 100 := hε.2
        have hv : 1 / 1600 < uPass ε s₂ - uPass ε s₁ := by rw [hvs₁, hvs₂]; exact hgap
        nlinarith
      -- Pick `m' = ⌊a + s₁⌋ + 1` so `a + s₁ < m' ≤ a + s₁ + 1 < a + s₂`!
      set m' : ℤ := ⌊a + s₁⌋ + 1
      have hm'_lo : a + s₁ < (m' : ℝ) := by exact_mod_cast Int.lt_floor_add_one (a + s₁)
      have hm'_hi : (m' : ℝ) ≤ a + s₁ + 1 := by
        have : (⌊a + s₁⌋ : ℝ) ≤ a + s₁ := Int.floor_le _
        push_cast [m']; linarith
      set t : ℝ := ((m' : ℝ) - a) / TPass ε
      have hs_gt : s₁ < TPass ε * t := by
        have : TPass ε * t = (m' : ℝ) - a := mul_div_cancel₀ _ hT_pos.ne'
        linarith
      have hs_lt : TPass ε * t < s₂ := by
        have : TPass ε * t = (m' : ℝ) - a := mul_div_cancel₀ _ hT_pos.ne'
        linarith
      refine ⟨t, ⟨?_, ?_⟩, ⟨m', ?_⟩, ?_, ?_⟩
      · exact div_nonneg (by linarith [hs₁.1]) hT_pos.le
      · exact (div_le_one hT_pos).mpr (by linarith [hs₂.2])
      · change a + TPass ε * t = (m' : ℝ)
        rw [mul_div_cancel₀ _ hT_pos.ne']; ring
      · rw [← hvs₁]; exact hmono hs_gt
      · rw [← hvs₂]; exact hmono hs_lt
    obtain ⟨b, hb_mem, hb_hit, hb_u⟩ := hhit_in (v₁ := -7 / 1024) (v₂ := -6 / 1024)
      (by unfold uEntry; norm_num) (by norm_num) (by unfold uExit; norm_num) (by norm_num)
    obtain ⟨c, hc_mem, hc_hit, hc_u⟩ := hhit_in (v₁ := -5 / 1024) (v₂ := -4 / 1024)
      (by unfold uEntry; norm_num) (by norm_num) (by unfold uExit; norm_num) (by norm_num)
    obtain ⟨d, hd_mem, hd_hit, hd_u⟩ := hhit_in (v₁ := 4 / 1024) (v₂ := 5 / 1024)
      (by unfold uEntry; norm_num) (by norm_num) (by unfold uExit; norm_num) (by norm_num)
    obtain ⟨e, he_mem, he_hit, he_u⟩ := hhit_in (v₁ := 6 / 1024) (v₂ := 7 / 1024)
      (by unfold uEntry; norm_num) (by norm_num) (by unfold uExit; norm_num) (by norm_num)
    have hbc : b < c :=
      lt_of_mul_lt_mul_left ((show StrictMono (uPass ε) from hmono).lt_iff_lt.mp
        (by linarith [hb_u.2, hc_u.1])) hT_pos.le
    have hcd : c < d :=
      lt_of_mul_lt_mul_left ((show StrictMono (uPass ε) from hmono).lt_iff_lt.mp
        (by linarith [hc_u.2, hd_u.1])) hT_pos.le
    have hde : d < e :=
      lt_of_mul_lt_mul_left ((show StrictMono (uPass ε) from hmono).lt_iff_lt.mp
        (by linarith [hd_u.2, he_u.1])) hT_pos.le
    refine ⟨b, c, d, e, hb_mem.1, hbc, hcd, hde, he_mem.2, ?_, ?_⟩
    · refine ⟨hb_hit, hc_hit, ?_, ?_⟩
      · have h := slow_time_ge_of_uPass hε.1 hε.2
          ⟨mul_nonneg hT_pos.le hb_mem.1, mul_le_of_le_one_right hT_pos.le hb_mem.2⟩
          ⟨mul_nonneg hT_pos.le hc_mem.1, mul_le_of_le_one_right hT_pos.le hc_mem.2⟩
          (mul_le_mul_of_nonneg_left hbc.le hT_pos.le)
        change δVal ≤ ε * TPass ε * (c - b)
        unfold δVal; linarith [hb_u.2, hc_u.1]
      · intro t ht hhit
        rcases hhit with ⟨m, hm⟩
        have hts : TPass ε * t ∈ Icc 0 (TPass ε) :=
          ⟨mul_nonneg hT_pos.le (hb_mem.1.trans ht.1),
           mul_le_of_le_one_right hT_pos.le (ht.2.trans hc_mem.2)⟩
        have hu_lo : -1 / 128 < uPass ε (TPass ε * t) :=
          lt_of_lt_of_le (show -1 / 128 < uPass ε (TPass ε * b) by linarith [hb_u.1])
            ((show StrictMono (uPass ε) from hmono).monotone (mul_le_mul_of_nonneg_left ht.1 hT_pos.le))
        have hu_hi : uPass ε (TPass ε * t) < -1 / 256 :=
          lt_of_le_of_lt ((show StrictMono (uPass ε) from hmono).monotone (mul_le_mul_of_nonneg_left ht.2 hT_pos.le))
            (show uPass ε (TPass ε * c) < -1 / 256 by linarith [hc_u.2])
        refine ⟨(uPass ε (TPass ε * t), 0), ⟨⟨hu_lo, hu_hi⟩, by norm_num⟩, m, ?_, ?_⟩
        · simpa [A_strip] using hm
        · simp only [tube, ContinuousLinearMap.id_apply, ite_self, A_strip, s_slice, graph, wingZero, add_zero]
          rw [hpf_of _ hts]
    · refine ⟨hd_hit, he_hit, ?_, ?_⟩
      · have h := slow_time_ge_of_uPass hε.1 hε.2
          ⟨mul_nonneg hT_pos.le hd_mem.1, mul_le_of_le_one_right hT_pos.le hd_mem.2⟩
          ⟨mul_nonneg hT_pos.le he_mem.1, mul_le_of_le_one_right hT_pos.le he_mem.2⟩
          (mul_le_mul_of_nonneg_left hde.le hT_pos.le)
        change δVal ≤ ε * TPass ε * (e - d)
        unfold δVal; linarith [hd_u.2, he_u.1]
      · intro t ht hhit
        rcases hhit with ⟨m, hm⟩
        have hts : TPass ε * t ∈ Icc 0 (TPass ε) :=
          ⟨mul_nonneg hT_pos.le (hd_mem.1.trans ht.1),
           mul_le_of_le_one_right hT_pos.le (ht.2.trans he_mem.2)⟩
        have hu_lo : 1 / 256 < uPass ε (TPass ε * t) :=
          lt_of_lt_of_le (show 1 / 256 < uPass ε (TPass ε * d) by linarith [hd_u.1])
            ((show StrictMono (uPass ε) from hmono).monotone (mul_le_mul_of_nonneg_left ht.1 hT_pos.le))
        have hu_hi : uPass ε (TPass ε * t) < 1 / 128 :=
          lt_of_le_of_lt ((show StrictMono (uPass ε) from hmono).monotone (mul_le_mul_of_nonneg_left ht.2 hT_pos.le))
            (show uPass ε (TPass ε * e) < 1 / 128 by linarith [he_u.2])
        refine ⟨(uPass ε (TPass ε * t), 0), ⟨⟨hu_lo, hu_hi⟩, by norm_num⟩, m, ?_, ?_⟩
        · simpa [A_strip] using hm
        · simp only [tube, ContinuousLinearMap.id_apply, ite_self, A_strip, s_slice, graph, wingZero, add_zero]
          rw [hpf_of _ hts]

lemma passage_G {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) :
    passage (tube G_witness D_open P_ret ε) s_slice ε CVal δVal p_patches
      wingZero wingZero (A_strip ε) := by
  have hF := passage_F hε
  refine ⟨hF.1, hF.2.1, annulus_A_strip_G hε, hF.2.2.2⟩

/-- Each generator of `A_strip ε` crosses `u = 0, g = 0, y = 0, z = 0` at a section hit
whose norm is `O(ε)`, hence `< r` for small `ε`. -/
lemma crossesFold_A_strip : crossesFold A_strip := by
  intro r hr
  refine ⟨min (1 / 200) r, lt_min (by norm_num) hr, fun ε hε a => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε_small : ε < 1 / 200 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε_lt : ε < 1 / 100 := by linarith
  have hε_r : ε < r := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hT_pos : 0 < TPass ε := TPass_pos hε0
  obtain ⟨hmono, _, _⟩ := u_line_strictMono_and_bounds hε0 uEntry
  obtain ⟨s₁, hs₁, hvs₁⟩ := exists_uPass_hit hε0 (v := 0) (by unfold uEntry; norm_num) (by unfold uExit; norm_num)
  obtain ⟨s₂, hs₂, hvs₂⟩ := exists_uPass_hit hε0 (v := ε) (by unfold uEntry; linarith) (by unfold uExit; linarith)
  have hs12 : s₁ < s₂ := (show StrictMono (uPass ε) from hmono).lt_iff_lt.mp
    (by rw [hvs₁, hvs₂]; exact hε0)
  have hdur : 1 < s₂ - s₁ := by
    have h := slow_time_ge_of_uPass hε0 hε_lt hs₁ hs₂ hs12.le
    rw [hvs₁, hvs₂] at h
    have h16 : 16 ≤ s₂ - s₁ := le_of_mul_le_mul_left (by linarith) hε0
    linarith
  set m' : ℤ := ⌊a + s₁⌋ + 1
  have hm'_lo : a + s₁ < (m' : ℝ) := by exact_mod_cast Int.lt_floor_add_one (a + s₁)
  have hm'_hi : (m' : ℝ) ≤ a + s₁ + 1 := by
    have : (⌊a + s₁⌋ : ℝ) ≤ a + s₁ := Int.floor_le _
    push_cast [m']; linarith
  set t : ℝ := ((m' : ℝ) - a) / TPass ε
  have ht_mul : TPass ε * t = (m' : ℝ) - a := mul_div_cancel₀ _ hT_pos.ne'
  have hu_pos : 0 < uPass ε (TPass ε * t) :=
    calc (0 : ℝ) = uPass ε s₁ := hvs₁.symm
      _ < uPass ε (TPass ε * t) := (show StrictMono (uPass ε) from hmono) (by linarith)
  have hu_lt : uPass ε (TPass ε * t) < ε :=
    calc uPass ε (TPass ε * t) < uPass ε s₂ := (show StrictMono (uPass ε) from hmono) (by linarith)
      _ = ε := hvs₂
  refine ⟨t, ⟨div_nonneg (by linarith [hs₁.1]) hT_pos.le,
      (div_le_one hT_pos).mpr (by linarith [hs₂.2])⟩,
    ⟨m', by change a + TPass ε * t = (m' : ℝ); linarith⟩, ?_⟩
  change max (max |uPass ε (TPass ε * t)| |(0 : ℝ)|) (max |pFun (uPass ε (TPass ε * t))| |(0 : ℝ)|) < r
  refine max_lt (max_lt (by rw [abs_of_pos hu_pos]; linarith) (by simp [hr]))
    (max_lt ?_ (by simp [hr]))
  rw [pFun_eq_on_local (by rw [abs_of_pos hu_pos]; linarith), abs_div, abs_neg,
    abs_of_nonneg (sq_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-! ### Global invariant two-torus `T_global` in `F_witness` -/

/-- The global invariant 2-torus `{ (θ, u, 0, pFun u, 0) : (θ, u) ∈ T² }` of `speed F_witness ε`. -/
def T_global : Set Space :=
  Set.range (project ∘ fun p : Plane => (p.1, (p.2, 0), (pFun p.2, 0)))

lemma cylinder_subset_T_global (ε : ℝ) : cylinder (A_strip ε) ⊆ T_global := by
  rintro x ⟨⟨a, t⟩, _, rfl⟩
  exact ⟨(a + TPass ε * t, uPass ε (TPass ε * t)), rfl⟩

lemma torus_T_global (ε : ℝ) : torus (speed F_witness ε) T_global := by
  let ι : Plane → Lift := fun p => (p.1, (p.2, 0), (pFun p.2, 0))
  constructor
  · -- invariance of `T_global` under `speed F_witness ε`
    rintro ⟨θ, ⟨u, g⟩, ⟨y, z⟩⟩ hmem
    rcases hmem with ⟨⟨θ₀, u₀⟩, heq⟩
    rcases (project_eq_iff (ι (θ₀, u₀)) (θ, (u, g), (y, z))).mp heq with ⟨_, _, hg, hyz⟩
    have hg0 : g = 0 := hg.symm
    have hy0 : y = pFun u := by
      have h := congrArg Prod.fst hyz
      change pFun u₀ = y at h
      have hpu := ((project_eq_iff (ι (θ₀, u₀)) (θ, (u, g), (y, z))).mp heq).2.1
      rcases hpu with ⟨m, hm⟩
      change u₀ = u + (m : ℝ) at hm
      rw [hm, periodic_int_add pFun_periodic m] at h
      exact h.symm
    have hz0 : z = 0 := (congrArg Prod.snd hyz).symm
    subst hg0 hy0 hz0
    refine ⟨trajF ε θ ((u, 0), (pFun u, 0)), trajF_zero _ _ _, trajF_solution _ _ _, fun t => ?_⟩
    refine ⟨(θ + t, (flowSec ε t ((u, 0), (pFun u, 0))).1.1), ?_⟩
    change project ((θ + t, ((flowSec ε t ((u, 0), (pFun u, 0))).1.1, 0),
        (pFun (flowSec ε t ((u, 0), (pFun u, 0))).1.1, 0))) =
      project (θ + t, flowSec ε t ((u, 0), (pFun u, 0)))
    rw [flowSec_on_line_eq ε u t]
  · -- `C¹` embedding `ι`
    refine ⟨ι, rfl, ?_, ?_, ?_⟩
    · exact (contDiff_fst.prodMk
        ((contDiff_snd.prodMk contDiff_const).prodMk
          ((pFun_contDiff.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_snd |>.prodMk contDiff_const)))
    · intro p v₁ v₂ hv
      have hd : HasFDerivAt ι
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0).prod
              ((pDeriv p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0))) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).prodMk
          ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)).prodMk (hasFDerivAt_const 0 p)).prodMk
            ((((pFun_hasDerivAt p.2).hasFDerivAt.comp p
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))).congr_fderiv
                (by apply ContinuousLinearMap.ext; intro v; simp; ring)).prodMk
              (hasFDerivAt_const 0 p)))
      rw [hd.fderiv] at hv
      have h1 : v₁.1 = v₂.1 := congrArg (fun a : Lift => a.1) hv
      have h2 : v₁.2 = v₂.2 := congrArg (fun a : Lift => a.2.1.1) hv
      ext <;> assumption
    · intro p q
      rw [project_eq_iff]
      simp only [ι, true_and, and_true, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨k, hk⟩, ⟨m, hm⟩, _⟩
        exact ⟨⟨-k, by push_cast at hk ⊢; linarith⟩, ⟨-m, by push_cast at hm ⊢; linarith⟩⟩
      · rintro ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
        exact ⟨⟨-k, by push_cast at hk ⊢; linarith⟩, ⟨-m, by push_cast at hm ⊢; linarith⟩,
          by rw [hm, periodic_int_add pFun_periodic m]⟩

/-! ### Backward escape in `G_witness`: no compact invariant set hits `cylinder (A_strip ε)` -/

/-- Any global solution of `speed G_witness ε` starting on `cylinder (A_strip ε)` has
`g(t) → -∞` as `t → -∞`, so no compact invariant set contains any point of `cylinder (A_strip ε)`. -/
lemma disjoint_compact_invariant_G {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val)
    (K : Set Space) (hK : IsCompact K) (hinv : invariant (speed G_witness ε) K) :
    Disjoint K (cylinder (A_strip ε)) := by
  rw [Set.disjoint_left]
  intro x hxK hxcyl
  rcases hxcyl with ⟨⟨a, s⟩, hs, rfl⟩
  obtain ⟨γ, hγ0, hγsol, hγK⟩ := hinv ((A_strip ε).path (a, s)) hxK
  -- On `γ`, `Yval ≡ 0` and `z ≡ 0` for all `t ∈ ℝ`!
  have hY0 : ∀ t, Yval (γ t).2.1.1 (γ t).2.2.1 = 0 := fun t =>
    (Yval_zero_iff_of_G hγsol 0 t).mp (by rw [hγ0]; simp [A_strip, Yval])
  have hz0 : ∀ t, (γ t).2.2.2 = 0 := fun t =>
    (z_zero_iff_of_G hγsol 0 t).mp (by rw [hγ0]; rfl)
  -- Therefore `u(t)` obeys `u̇ = ε * Uglob u 0 ε ≥ c * ε > 0` for ALL `t ∈ ℝ`!
  have hu_ode : ∀ t, HasDerivAt (fun r => (γ r).2.1.1) (ε * Uglob (γ t).2.1.1 0 ε) t := by
    intro t
    have hd := hasDerivAt_fst_of_prod (hasDerivAt_fst_of_prod (hasDerivAt_snd_of_prod (hγsol t)))
    have hy_eq : (γ t).2.2.1 = pFun (γ t).2.1.1 := sub_eq_zero.mp (hY0 t)
    have he : eta (γ t).2.2.1 (γ t).2.2.2 = 1 := by
      rw [hy_eq, hz0 t]; exact eta_eq_one (by linarith [pFun_abs_le (γ t).2.1.1]) (by norm_num)
    refine hd.congr_deriv ?_
    change eta (γ t).2.2.1 (γ t).2.2.2 *
      (Yval (γ t).2.1.1 (γ t).2.2.1 + ε * Uglob (γ t).2.1.1 (γ t).2.2.2 ε) = _
    rw [he, hY0 t, hz0 t]; ring
  obtain ⟨c, hc, hU_lb⟩ := Uglob_zero_z_lower_bound hε.1
  have hu_der_lb : ∀ t, c * ε ≤ deriv (fun r => (γ r).2.1.1) t := fun t => by
    rw [(hu_ode t).deriv]; nlinarith [hU_lb (γ t).2.1.1, hε.1]
  have hu_der_ub : ∀ t, deriv (fun r => (γ r).2.1.1) t ≤ ε := fun t => by
    rw [(hu_ode t).deriv]; nlinarith [Uglob_zero_z_le_one (u := (γ t).2.1.1) hε.1.le hε.2.le, hε.1]
  have hu_diff : Differentiable ℝ (fun r => (γ r).2.1.1) := fun t => (hu_ode t).differentiableAt
  have hu_bot : Tendsto (fun r => (γ r).2.1.1) atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_
      (show Tendsto (fun t => (γ 0).2.1.1 + (c * ε) * t) atBot atBot from
        tendsto_atBot_add_const_left atBot (γ 0).2.1.1
          (Tendsto.const_mul_atBot (mul_pos hc hε.1) tendsto_id))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have hge := Convex.mul_sub_le_image_sub_of_le_deriv convex_univ
      hu_diff.continuous.continuousOn hu_diff.differentiableOn
      (fun r _ => hu_der_lb r) t (mem_univ t) 0 (mem_univ 0) ht
    linarith
  -- `g(0) = 0`, and `d/dt (e^t g(t)) = e^t * flatGlue ε * psi (u(t)) ≥ 0`.
  set Fg : ℝ → ℝ := fun t => Real.exp t * (γ t).2.1.2
  have hFg_deriv : ∀ t, HasDerivAt Fg (Real.exp t * flatGlue ε * psi (γ t).2.1.1) t := by
    intro t
    have hg := hasDerivAt_snd_of_prod (hasDerivAt_fst_of_prod (hasDerivAt_snd_of_prod (hγsol t)))
    refine ((Real.hasDerivAt_exp t).mul hg).congr_deriv ?_
    change Real.exp t * (γ t).2.1.2 +
      Real.exp t * (-(γ t).2.1.2 + flatGlue ε * psi (γ t).2.1.1) = _
    ring
  have hFg_mono : Monotone Fg :=
    monotone_of_deriv_nonneg (fun t => (hFg_deriv t).differentiableAt) fun t => by
      rw [(hFg_deriv t).deriv]
      exact mul_nonneg (mul_nonneg (Real.exp_pos t).le (flatGlue_nonneg ε)) (psi_nonneg _)
  -- Find `t₁ < t₂ < 0` where `u(t₁) = -11/16` and `u(t₂) = -9/16` (so `u ∈ [5/16, 7/16] - 1` and `psi = 1`!).
  obtain ⟨tL, htL⟩ := (hu_bot.eventually_le_atBot (-11 / 16 : ℝ)).exists
  have htL_neg : tL < 0 := by
    by_contra hge; push Not at hge
    have hge0 : (γ 0).2.1.1 ≤ (γ tL).2.1.1 :=
      (monotone_of_deriv_nonneg hu_diff fun r => le_trans (mul_nonneg hc.le hε.1.le) (hu_der_lb r)) hge
    rw [hγ0] at hge0
    have hlo : uEntry ≤ uPass ε (TPass ε * s) := by
      rw [← uPass_zero ε]
      exact (u_line_strictMono_and_bounds hε.1 uEntry).1.monotone (mul_nonneg (TPass_pos hε.1).le hs.1)
    change uPass ε (TPass ε * s) ≤ (γ tL).2.1.1 at hge0
    unfold uEntry at hlo; linarith
  have hmid_hi : (-9 / 16 : ℝ) ≤ (γ 0).2.1.1 := by
    rw [hγ0]
    have hlo : uEntry ≤ uPass ε (TPass ε * s) := by
      rw [← uPass_zero ε]
      exact (u_line_strictMono_and_bounds hε.1 uEntry).1.monotone (mul_nonneg (TPass_pos hε.1).le hs.1)
    change (-9 / 16 : ℝ) ≤ uPass ε (TPass ε * s)
    unfold uEntry at hlo; linarith
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc htL_neg.le
    hu_diff.continuous.continuousOn (show (-11 / 16 : ℝ) ∈ Icc (γ tL).2.1.1 (γ 0).2.1.1 from
      ⟨htL, by linarith⟩)
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc ht₁_mem.2
    hu_diff.continuous.continuousOn (show (-9 / 16 : ℝ) ∈ Icc (γ t₁).2.1.1 (γ 0).2.1.1 from
      ⟨by linarith, hmid_hi⟩)
  have ht12 : t₁ < t₂ := by
    by_contra hge; push Not at hge
    have hmono_u : Monotone (fun r => (γ r).2.1.1) :=
      monotone_of_deriv_nonneg hu_diff fun r => le_trans (mul_nonneg hc.le hε.1.le) (hu_der_lb r)
    have := hmono_u hge; linarith
  -- On `[t₁, t₂]`, `psi (u(t)) = 1`, so `Fg(t₂) - Fg(t₁) ≥ (t₂ - t₁) * exp(t₁) * flatGlue ε > 0`.
  have hFg_gap : 0 < Fg t₂ - Fg t₁ := by
    have hmono_u : Monotone (fun r => (γ r).2.1.1) :=
      monotone_of_deriv_nonneg hu_diff fun r => le_trans (mul_nonneg hc.le hε.1.le) (hu_der_lb r)
    have hder_lb : ∀ r ∈ interior (Icc t₁ t₂), Real.exp t₁ * flatGlue ε ≤ deriv Fg r := by
      intro r hr'
      have hr : r ∈ Icc t₁ t₂ := interior_subset hr'
      rw [(hFg_deriv r).deriv]
      have hu_lo : -11 / 16 ≤ (γ r).2.1.1 := by rw [← ht₁_eq]; exact hmono_u hr.1
      have hu_hi : (γ r).2.1.1 ≤ -9 / 16 := by rw [← ht₂_eq]; exact hmono_u hr.2
      have hpsi : psi (γ r).2.1.1 = 1 := by
        rw [← psi_periodic (γ r).2.1.1]
        exact psi_eq_one_of_mem (by linarith) (by linarith)
      rw [hpsi, mul_one]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr.1) (flatGlue_nonneg ε)
    have hge := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc t₁ t₂)
      (continuous_iff_continuousAt.mpr fun r => (hFg_deriv r).continuousAt).continuousOn
      (fun r _ => (hFg_deriv r).differentiableAt.differentiableWithinAt)
      hder_lb t₁ (left_mem_Icc.mpr ht12.le) t₂ (right_mem_Icc.mpr ht12.le) ht12.le
    have hpos : 0 < Real.exp t₁ * flatGlue ε * (t₂ - t₁) :=
      mul_pos (mul_pos (Real.exp_pos t₁) (flatGlue_pos hε.1)) (by linarith)
    linarith
  have hFg_t2_le : Fg t₂ ≤ 0 := by
    have h0 : Fg 0 = 0 := by simp [Fg, hγ0, A_strip]
    exact (hFg_mono ht₂_mem.2).trans h0.le
  have hFg_t1_neg : Fg t₁ < 0 := by linarith
  -- Since `K` is compact, the `g`-coordinate is bounded on `K`!
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn (s := K))
  -- For all `t ≤ t₁`, `g(t) = exp(-t) * Fg(t) ≤ exp(-t) * Fg(t₁) → -∞` as `t → -∞`!
  have h_unb : ∀ t ≤ t₁, (γ t).2.1.2 ≤ Real.exp (-t) * Fg t₁ := by
    intro t ht
    have h1 : Fg t ≤ Fg t₁ := hFg_mono ht
    have h2 : Real.exp (-t) * Fg t ≤ Real.exp (-t) * Fg t₁ :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    simpa [Fg, ← mul_assoc, ← Real.exp_add] using h2
  have hneg_pos : 0 < -Fg t₁ := by linarith
  set T₀ : ℝ := min t₁ (-Real.log ((max M 0 + 2) / (-Fg t₁)))
  have hT₀_le : T₀ ≤ t₁ := min_le_left _ _
  have hg_big : (γ T₀).2.1.2 < -(max M 0 + 1) := by
    have hexp_ge : (max M 0 + 2) / (-Fg t₁) ≤ Real.exp (-T₀) := by
      have h1 : Real.log ((max M 0 + 2) / (-Fg t₁)) ≤ -T₀ := by
        have hmin : T₀ ≤ -Real.log ((max M 0 + 2) / (-Fg t₁)) :=
          min_le_right t₁ (-Real.log ((max M 0 + 2) / (-Fg t₁)))
        linarith
      calc (max M 0 + 2) / (-Fg t₁)
          = Real.exp (Real.log ((max M 0 + 2) / (-Fg t₁))) :=
            (Real.exp_log (div_pos (by linarith [le_max_right M 0]) hneg_pos)).symm
        _ ≤ Real.exp (-T₀) := Real.exp_le_exp.mpr h1
    have hmul : max M 0 + 2 ≤ Real.exp (-T₀) * (-Fg t₁) :=
      (div_le_iff₀ hneg_pos).mp hexp_ge
    have hle := h_unb T₀ hT₀_le
    linarith [show Real.exp (-T₀) * (-Fg t₁) = -(Real.exp (-T₀) * Fg t₁) by ring]
  have hbound_K : |(γ T₀).2.1.2| ≤ M := by
    have := hM (project (γ T₀)) (hγK T₀)
    simpa [project, Real.norm_eq_abs] using this
  linarith [(abs_le.mp hbound_K).1, le_max_left M 0]

end Canard11.Proof

