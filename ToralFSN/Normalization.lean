module

public import ToralFSN.Matching
public import I41.Common.Flow
public import I41.Common.PeriodicGlue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

/-! ### Section 1: First equation of (2.2) (fast divergence-integral formula) along a fast periodic orbit -/

/-- Divergence of the fast vector field `X ↦ f(X, s, μ, 0)` at `X`. -/
def fastDiv (sys : System) (μ : ℝ) (s : Plane) (X : Plane) : ℝ :=
  I41.trace2 (fderiv ℝ (fun Y => sys.fast ((μ, 0), Y, s)) X)

private lemma det2_map_eq (M : Plane →L[ℝ] Plane) (u v : Plane) :
    I41.det2 (M u) (M v) = I41.det2 (M (1, 0)) (M (0, 1)) * I41.det2 u v := by
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hu, hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simp only [I41.det2_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

private lemma eqOn_periodicize_fast {f : Plane → Plane} {Γ u₀ : ℝ → Plane} {T : ℝ}
    (hT : 0 < T) (hΓ0 : u₀ 0 = Γ 0) (hclose : Γ T = Γ 0)
    (hu_per : ∀ t, u₀ (t + T) = u₀ t)
    (hf_cd : ∀ t ∈ Icc 0 T, ContDiffAt ℝ ∞ f (Γ t))
    (hΓ_d : ∀ t ∈ Icc 0 T, HasDerivAt Γ (f (Γ t)) t)
    (hu_d : ∀ t, HasDerivAt u₀ (f (u₀ t)) t) : EqOn u₀ Γ (Icc 0 T) := by
  obtain ⟨L, ball, hb, hLip⟩ :=
    ((hf_cd 0 ⟨le_rfl, hT.le⟩).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  have h1 : ∀ᶠ t in 𝓝 0, u₀ t ∈ ball := (hu_d 0).continuousAt.preimage_mem_nhds (by rwa [hΓ0])
  have h2 : ∀ᶠ t in 𝓝 0, Γ t ∈ ball := (hΓ_d 0 ⟨le_rfl, hT.le⟩).continuousAt.preimage_mem_nhds hb
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  let δ' := min (δ / 2) (T / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (half_pos hT)
  have hδ'_T : δ' < T := (min_le_right _ _).trans_lt (half_lt_self hT)
  have hsub_δ : Icc 0 δ' ⊆ Icc 0 T := fun t ht => ⟨ht.1, ht.2.trans hδ'_T.le⟩
  have hmem_δ : ∀ t ∈ Icc 0 δ', u₀ t ∈ ball ∧ Γ t ∈ ball := fun t ht =>
    hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
              exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  have heq_δ := ODE_solution_unique_of_mem_Icc_right (a := 0) (b := δ')
    (v := fun _ => f) (s := fun _ => ball) (K := L)
    (fun _ _ => hLip)
    (continuous_iff_continuousAt.mpr fun t => (hu_d t).continuousAt).continuousOn
    (fun t _ => (hu_d t).hasDerivWithinAt)
    (fun t ht => (hmem_δ t (Ico_subset_Icc_self ht)).1)
    (fun t ht => (hΓ_d t (hsub_δ ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hΓ_d t (hsub_δ (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (fun t ht => (hmem_δ t (Ico_subset_Icc_self ht)).2) hΓ0
  have heq_mid : u₀ (δ' / 2) = Γ (δ' / 2) :=
    heq_δ ⟨(half_pos hδ'_pos).le, (half_lt_self hδ'_pos).le⟩
  have heq_oo : EqOn u₀ Γ (Ioo 0 T) :=
    (trajectoryUnique isOpen_Ioo isPreconnected_Ioo
      (show δ' / 2 ∈ Ioo 0 T from ⟨half_pos hδ'_pos, (half_lt_self hδ'_pos).trans hδ'_T⟩)
      (fun t ht => hf_cd t (Ioo_subset_Icc_self ht))
      (fun t ht => hΓ_d t (Ioo_subset_Icc_self ht))
      (fun t _ => hu_d t) heq_mid.symm).symm
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact hΓ0
  · rcases eq_or_lt_of_le ht.2 with htT_eq | htT
    · rw [htT_eq, show u₀ T = u₀ 0 by simpa only [zero_add] using hu_per 0, hΓ0, hclose]
    · exact heq_oo ⟨ht0, htT⟩

/-- First equation of (2.2) (`paper/cycles.tex`, lines 26–35): along a fast periodic orbit of period `T > 0` with transverse scalar section
`(test, coord, fromCoord)` and scalar displacement `D`, `log (1 + D_r) = ∫₀ᵀ div_X f`. -/
theorem fastCycle_div_integral {sys : System} {μ : ℝ} {s : Plane} {T r₀ : ℝ}
    {Γ : ℝ → Plane} {test coord : Plane → ℝ} {fromCoord : ℝ → Plane} {D : ℝ → ℝ}
    (hT : 0 < T) (hpath : fastPath sys μ (Γ 0, s) T Γ) (hclose : Γ T = Γ 0)
    (hfrom0 : fromCoord r₀ = Γ 0)
    (htest_cd : SmoothNear test (Γ 0)) (hcoord_cd : SmoothNear coord (Γ 0))
    (hfrom_cd : SmoothNear fromCoord r₀) (hD_cd : SmoothNear D r₀) (hD0 : D r₀ = 0)
    (htest_from : ∀ᶠ r in 𝓝 r₀, test (fromCoord r) = 0)
    (hcoord_from : ∀ᶠ r in 𝓝 r₀, coord (fromCoord r) = r)
    (hrec : ∀ᶠ X in 𝓝 (Γ 0), test X = 0 → fromCoord (coord X) = X)
    (htrans : fderiv ℝ test (Γ 0) (sys.fast ((μ, 0), Γ 0, s)) ≠ 0)
    (hobs : ∀ᶠ q : ℝ × ℝ in 𝓝 (r₀, T), ∀ p : ℝ → Plane,
      fastPath sys μ (fromCoord q.1, s) q.2 p → test (p q.2) = 0 → coord (p q.2) = q.1 + D q.1) :
    1 + deriv D r₀ = Real.exp (∫ t in (0 : ℝ)..T, fastDiv sys μ s (Γ t)) ∧
    Real.log (1 + deriv D r₀) = ∫ t in (0 : ℝ)..T, fastDiv sys μ s (Γ t) := by
  let f : ℝ × Plane → Plane := fun q => sys.fast ((μ, 0), q.2, s)
  let U : Set (ℝ × Plane) := {q | ((μ, 0), q.2, s) ∈ sys.dom}
  have hU_open : IsOpen U := sys.opened.preimage (by fun_prop)
  have hf_cdOn : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
    sys.smoothFast.comp (f := fun q : ℝ × Plane => ((μ, (0 : ℝ)), q.2, s)) (by fun_prop) (fun _ hq => hq)
  have hΓ_d : ∀ t ∈ Icc 0 T, HasDerivAt Γ (f (0, Γ t)) t := fun t ht => (hpath.2 t ht).2
  have hΓ_mem : ∀ t ∈ Icc 0 T, (0, Γ t) ∈ U := fun t ht => (hpath.2 t ht).1
  obtain ⟨u₀, hu₀_d, hu₀_per, hu₀_rng, hu₀_0⟩ := I41.periodicize_closed_curve
    (field := fun X => f (0, X)) hT (fun t ht => (hΓ_d t ht).hasDerivWithinAt) hclose
  have hu₀_mem : ∀ t : ℝ, (0, u₀ t) ∈ U := fun t => by
    have hm : u₀ t ∈ Γ '' Icc 0 T := hu₀_rng ▸ mem_range_self t
    obtain ⟨val, hv, he⟩ := hm; exact he ▸ hΓ_mem val hv
  have hEq : EqOn u₀ Γ (Icc 0 T) := eqOn_periodicize_fast (f := fun X => f (0, X)) hT hu₀_0 hclose
    hu₀_per (fun t ht => (hf_cdOn.contDiffAt (hU_open.mem_nhds (hΓ_mem t ht))).comp _
      (contDiffAt_const.prodMk contDiffAt_id)) hΓ_d hu₀_d
  let a : ℝ := -T / 2
  let b : ℝ := 3 * T / 2
  have ha : a < 0 := by dsimp only [a]; linarith only [hT]
  have hb : 0 < b := by dsimp only [b]; linarith only [hT]
  have hT_oo : T ∈ Ioo a b := ⟨by dsimp only [a]; linarith only [hT], by dsimp only [b]; linarith only [hT]⟩
  have hT_cc : T ∈ Icc a b := Ioo_subset_Icc_self hT_oo
  obtain ⟨sol⟩ := I41.exists_parametricODESolution ha.le hb.le hU_open hf_cdOn
    (fun t _ => hu₀_mem t) hu₀_0 (fun t _ => (hu₀_d t).hasDerivWithinAt)
  obtain ⟨run, hrun0, hrun_tr, hrun_sm⟩ := trajectoryFamily (base := (0, Γ 0)) ha hb hU_open hf_cdOn
    (fun t _ => hu₀_mem t) hu₀_0 (fun t _ => hu₀_d t)
  have hrun_eq_sol : (fun X => run (0, X) T) =ᶠ[𝓝 (Γ 0)] (fun X => sol.solMap (0, X) ⟨T, hT_cc⟩) := by
    have ht : Tendsto (fun X : Plane => ((0 : ℝ), X)) (𝓝 (Γ 0)) (𝓝 (0, Γ 0)) :=
      (continuous_const.prodMk continuous_id).tendsto (Γ 0)
    filter_upwards [ht.eventually hrun_tr, ht.eventually (tracksNear (base := (0, Γ 0)) ha hb sol)]
      with X h1 h2
    have h := trackUnique ha hb hU_open hf_cdOn h1 h2 hT_oo
    have hcl : I41.clampIcc a b (ha.le.trans hb.le) T = ⟨T, hT_cc⟩ :=
      Subtype.ext (I41.clampIcc_of_mem (ha.le.trans hb.le) hT_cc)
    simpa only [runAt, hcl] using h
  let A : Plane →L[ℝ] Plane := fderiv ℝ (fun X => run (0, X) T) (Γ 0)
  let v₀ : Plane := f (0, Γ 0)
  let w₀ : Plane := deriv fromCoord r₀
  have hliouv : I41.det2 (A (1, 0)) (A (0, 1)) =
      Real.exp (∫ t in (0 : ℝ)..T, fastDiv sys μ s (Γ t)) := by
    have hAeq : A = fderiv ℝ (fun X => sol.solMap (0, X) ⟨T, hT_cc⟩) (Γ 0) := hrun_eq_sol.fderiv_eq
    rw [hAeq]
    have h := I41.liouville_formula ha.le hb.le hU_open hf_cdOn (fun t _ => hu₀_mem t) sol hT_cc
    refine h.trans (congrArg Real.exp (intervalIntegral.integral_congr fun t ht => ?_))
    rw [uIcc_of_le hT.le] at ht
    simp only [fastDiv, f, hEq ht]
  have hw₀_test : fderiv ℝ test (Γ 0) w₀ = 0 := by
    have h1 := (htest_cd.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq r₀
      (hfrom_cd.atBase.differentiableAt (by simp)).hasDerivAt hfrom0.symm
    exact h1.unique ((hasDerivAt_const r₀ (0 : ℝ)).congr_of_eventuallyEq htest_from)
  have hw₀_ne : w₀ ≠ 0 := by
    intro hw0
    have h1 := (hcoord_cd.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq r₀
      (hfrom_cd.atBase.differentiableAt (by simp)).hasDerivAt hfrom0.symm
    have he := h1.unique ((hasDerivAt_id' r₀).congr_of_eventuallyEq hcoord_from)
    change fderiv ℝ coord (Γ 0) w₀ = 1 at he
    rw [hw0, map_zero] at he; exact zero_ne_one he
  have hdet_ne : I41.det2 v₀ w₀ ≠ 0 := by
    intro hd0
    have hcol : ∃ c : ℝ, v₀ = c • w₀ := by
      simp only [I41.det2_apply] at hd0
      by_cases hw1 : w₀.1 ≠ 0
      · refine ⟨v₀.1 / w₀.1, Prod.ext ?_ ?_⟩
        · simp [div_mul_cancel₀ _ hw1]
        · simp only [Prod.smul_snd, smul_eq_mul]; field_simp [hw1]; linarith only [hd0]
      · push Not at hw1
        have hw2 : w₀.2 ≠ 0 := fun h2 => hw₀_ne (Prod.ext hw1 h2)
        refine ⟨v₀.2 / w₀.2, Prod.ext ?_ ?_⟩
        · simp only [Prod.smul_fst, smul_eq_mul, hw1, mul_zero]
          have : v₀.1 * w₀.2 = 0 := by rw [hw1, mul_zero, sub_zero] at hd0; exact hd0
          exact (mul_eq_zero.mp this).resolve_right hw2
        · simp [div_mul_cancel₀ _ hw2]
    obtain ⟨c, hc⟩ := hcol
    apply htrans; change fderiv ℝ test (Γ 0) v₀ = 0
    rw [hc, map_smul, hw₀_test, smul_zero]
  have hA_diff : DifferentiableAt ℝ (fun X => run (0, X) T) (Γ 0) := by
    have hcd : ContDiffAt ℝ ∞ (fun X : Plane => run (0, X) T) (Γ 0) :=
      (hrun_sm T hT_oo).atBase.comp (g := fun q : (ℝ × Plane) × ℝ => run q.1 q.2) (Γ 0)
        ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)
    exact hcd.differentiableAt (by simp)
  have hAv : A v₀ = v₀ := by
    have hshift : ∀ᶠ h : ℝ in 𝓝 0, run (0, u₀ h) T = u₀ h := by
      have hu_t : Tendsto (fun h : ℝ => ((0 : ℝ), u₀ h)) (𝓝 0) (𝓝 (0, Γ 0)) := by
        have hc : ContinuousAt (fun h : ℝ => ((0 : ℝ), u₀ h)) 0 :=
          continuousAt_const.prodMk_nhds (hu₀_d 0).continuousAt
        simpa only [hu₀_0] using hc.tendsto
      filter_upwards [hu_t.eventually hrun_tr] with h hh
      have hsh : Tracks f U a b (0, u₀ h) (fun t => u₀ (t + h)) :=
        ⟨by simp, fun t _ => ⟨hu₀_mem (t + h), (hu₀_d (t + h)).comp_add_const t h⟩⟩
      exact (trackUnique ha hb hU_open hf_cdOn hh hsh hT_oo).trans (by rw [add_comm, hu₀_per h])
    have h1 := (hA_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hu₀_d 0) hu₀_0.symm).unique
      ((hu₀_d 0).congr_of_eventuallyEq hshift)
    simpa only [A, v₀, hu₀_0] using h1
  let φ : ℝ × ℝ → Plane := fun rq => run (0, fromCoord rq.1) rq.2
  have hφ0 : φ (r₀, T) = Γ 0 := by
    change run (0, fromCoord r₀) T = Γ 0
    rw [hfrom0, hrun0 hT_cc, show T = 0 + T by ring, hu₀_per 0, hu₀_0]
  have hφ_sm : SmoothNear φ (r₀, T) := by
    have hpair : SmoothNear (fun rq : ℝ × ℝ => (((0 : ℝ), fromCoord rq.1), rq.2)) (r₀, T) := by
      filter_upwards [(continuous_fst.tendsto (r₀, T)).eventually hfrom_cd] with rq hr
      exact (contDiffAt_const.prodMk (hr.comp rq contDiffAt_fst)).prodMk contDiffAt_snd
    have ht : Tendsto (fun rq : ℝ × ℝ => (((0 : ℝ), fromCoord rq.1), rq.2)) (𝓝 (r₀, T)) (𝓝 ((0, Γ 0), T)) := by
      simpa only [hfrom0] using hpair.atBase.continuousAt.tendsto
    filter_upwards [hpair, ht.eventually (hrun_sm T hT_oo)] with rq hp hsm
    exact hsm.comp rq hp
  have hφ_t : Tendsto φ (𝓝 (r₀, T)) (𝓝 (Γ 0)) := by
    simpa only [hφ0] using hφ_sm.atBase.continuousAt.tendsto
  have hφ_dT : HasDerivAt (fun t => φ (r₀, t)) v₀ T := by
    have h1 : (fun t => φ (r₀, t)) = fun t => run (0, Γ 0) t := by
      funext t; change run (0, fromCoord r₀) t = _; rw [hfrom0]
    rw [h1]
    have h2 : HasDerivAt (run (0, Γ 0)) (f (0, u₀ T)) T :=
      (hu₀_d T).congr_of_eventuallyEq
        ((isOpen_Ioo.eventually_mem hT_oo).mono fun t ht => hrun0 (Ioo_subset_Icc_self ht))
    simpa only [v₀, show u₀ T = Γ 0 by rw [show T = 0 + T by ring, hu₀_per 0, hu₀_0]] using h2
  have htest_φ_sm : SmoothNear (fun rq : ℝ × ℝ => test (φ rq)) (r₀, T) :=
    SmoothNear.comp (fn := φ) (by rwa [hφ0]) hφ_sm
  have htest_φ_dT : HasDerivAt (fun t => test (φ (r₀, t))) (fderiv ℝ test (Γ 0) v₀) T :=
    (htest_cd.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq T hφ_dT hφ0.symm
  obtain ⟨τ, hτ_g⟩ := implicit_scalar htest_φ_sm
    (by rw [hφ0, ← hfrom0]; exact htest_from.self_of_nhds) htest_φ_dT htrans
  have hτ_0 : τ r₀ = T := hτ_g.initial
  have hτ_d : HasDerivAt τ (deriv τ r₀) r₀ := (hτ_g.smooth.atBase.differentiableAt (by simp)).hasDerivAt
  have hτ_pair_t : Tendsto (fun r => (r, τ r)) (𝓝 r₀) (𝓝 (r₀, T)) := by
    have hc : ContinuousAt (fun r => (r, τ r)) r₀ := continuousAt_id.prodMk hτ_d.continuousAt
    simpa only [hτ_0] using hc.tendsto
  have hret_eq : (fun r => φ (r, τ r)) =ᶠ[𝓝 r₀] fun r => fromCoord (r + D r) := by
    have hr_tr : ∀ᶠ r in 𝓝 r₀, Tracks f U a b (0, fromCoord r) (run (0, fromCoord r)) := by
      have hc : ContinuousAt (fun r : ℝ => ((0 : ℝ), fromCoord r)) r₀ :=
        continuousAt_const.prodMk hfrom_cd.atBase.continuousAt
      have ht : Tendsto (fun r : ℝ => ((0 : ℝ), fromCoord r)) (𝓝 r₀) (𝓝 (0, Γ 0)) :=
        hc.tendsto.trans (by rw [hfrom0])
      exact ht.eventually hrun_tr
    have hτ_oo : ∀ᶠ r in 𝓝 r₀, τ r < b :=
      hτ_d.continuousAt.tendsto.eventually (isOpen_Iio.eventually_mem (show τ r₀ ∈ Iio b from hτ_0.symm ▸ hT_oo.2))
    filter_upwards [hr_tr, hτ_oo, hτ_g.solves, hτ_pair_t.eventually hobs,
      (hφ_t.comp hτ_pair_t).eventually hrec] with r htr hτb hcut hob hr'
    have hfp : fastPath sys μ (fromCoord r, s) (τ r) (run (0, fromCoord r)) :=
      ⟨htr.1, fun t ht => htr.2 t ⟨ha.trans_le ht.1, ht.2.trans_lt hτb⟩⟩
    have hco : coord (φ (r, τ r)) = r + D r := hob (run (0, fromCoord r)) hfp hcut
    rw [← hco]; exact (hr' hcut).symm
  have hLHS : HasDerivAt (fun r => φ (r, τ r)) (A w₀ + deriv τ r₀ • v₀) r₀ := by
    have hcomp := (hφ_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq r₀
      ((hasDerivAt_id' r₀).prodMk hτ_d) (by rw [hτ_0])
    have hv_eq : ((1 : ℝ), deriv τ r₀) = ((1 : ℝ), (0 : ℝ)) + deriv τ r₀ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hfr : fderiv ℝ φ (r₀, T) (1, 0) = A w₀ := by
      have h1 : HasDerivAt (fun r => φ (r, T)) (fderiv ℝ φ (r₀, T) (1, 0)) r₀ :=
        (hφ_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, T)) r₀
          ((hasDerivAt_id' r₀).prodMk (hasDerivAt_const r₀ T))
      have h2 : HasDerivAt (fun r => φ (r, T)) (A w₀) r₀ :=
        hA_diff.hasFDerivAt.comp_hasDerivAt_of_eq r₀
          (hfrom_cd.atBase.differentiableAt (by simp)).hasDerivAt hfrom0.symm
      exact h1.unique h2
    have hft : fderiv ℝ φ (r₀, T) (0, 1) = v₀ := by
      have h1 : HasDerivAt (fun t => φ (r₀, t)) (fderiv ℝ φ (r₀, T) (0, 1)) T :=
        (hφ_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt T
          ((hasDerivAt_const T r₀).prodMk (hasDerivAt_id' T))
      exact h1.unique hφ_dT
    have heval : fderiv ℝ φ (r₀, T) (1, deriv τ r₀) = A w₀ + deriv τ r₀ • v₀ := by
      rw [hv_eq, map_add, map_smul, hfr, hft]
    rwa [heval] at hcomp
  have hRHS : HasDerivAt (fun r => fromCoord (r + D r)) ((1 + deriv D r₀) • w₀) r₀ := by
    have hd1 : HasDerivAt (fun r => r + D r) (1 + deriv D r₀) r₀ :=
      (hasDerivAt_id' r₀).add (hD_cd.atBase.differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt fromCoord w₀ r₀ := (hfrom_cd.atBase.differentiableAt (by simp)).hasDerivAt
    exact hd2.scomp_of_eq r₀ hd1 (by simp [hD0])
  have hAw : A w₀ = (1 + deriv D r₀) • w₀ - deriv τ r₀ • v₀ :=
    eq_sub_of_add_eq (hLHS.unique (hRHS.congr_of_eventuallyEq hret_eq))
  have hdet_eq : 1 + deriv D r₀ = Real.exp (∫ t in (0 : ℝ)..T, fastDiv sys μ s (Γ t)) := by
    have h1 : I41.det2 (A v₀) (A w₀) = (1 + deriv D r₀) * I41.det2 v₀ w₀ := by
      rw [hAv, hAw]; simp only [I41.det2_apply, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have h2 : I41.det2 (A v₀) (A w₀) = I41.det2 (A (1, 0)) (A (0, 1)) * I41.det2 v₀ w₀ :=
      det2_map_eq A v₀ w₀
    exact mul_right_cancel₀ hdet_ne (h1.symm.trans (h2.trans (by rw [hliouv])))
  exact ⟨hdet_eq, by rw [hdet_eq, Real.log_exp]⟩

/-- First equation of (2.2) (fast divergence identity) instantiated along the normalized cycle surface of a `SimpleII` system. -/
theorem SimpleII.divIntegral {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart) :
    ∀ᶠ args in 𝓝 (0 : Sect),
      let st := surface m args
      args.1 = Real.log (1 + raw.dr (raw.point chart (sheet m args))) ∧
      args.1 = ∫ t in (0 : ℝ)..ret.duration st,
        fastDiv sys args.2.2 (chart.embed (sheet m args)).2 (ret.path st t).1 := by
  have hsh_t : Tendsto (sheet m) (𝓝 (0 : Sect)) (𝓝 0) := hyp.nearSheet
  have hsf_t : Tendsto (surface m) (𝓝 (0 : Sect)) (𝓝 0) := by
    have h : surface m = fun args => frozen (sheet m args) := rfl
    rw [h]; exact nearFrozen.comp hsh_t
  have hpt_t : Tendsto (fun args : Sect => raw.point chart (sheet m args)) (𝓝 0) (𝓝 0) :=
    hyp.data.nearPoint.comp hsh_t
  have hobs_t : Tendsto (fun args : Sect => (sheet m args, ret.duration (surface m args)))
      (𝓝 0) (𝓝 ((0 : LayerArg), cyc.period)) :=
    hsh_t.prodMk_nhds (ret.nearTime.comp hsf_t)
  have hemb_t : Tendsto chart.embed (𝓝 0) (𝓝 (cyc.ref 0)) := by
    simpa only [hyp.data.coordinates.through] using hyp.data.coordinates.embed.atBase.continuousAt.tendsto
  have hX_t : Tendsto (fun args : Sect => (chart.embed (sheet m args)).1) (𝓝 0) (𝓝 (cyc.orbit 0)) :=
    (hemb_t.comp hsh_t).fst_nhds
  have hst_t : Tendsto (fun args : Sect => ((sheet m args).1, chart.embed (sheet m args)))
      (𝓝 0) (𝓝 ((0 : ℝ), cyc.ref 0)) :=
    hsh_t.fst_nhds.prodMk_nhds (hemb_t.comp hsh_t)
  have htest_cd0 : SmoothNear chart.test (cyc.orbit 0) := by
    have ht : Tendsto (fun X : Plane => (X, (0 : Plane))) (𝓝 (cyc.orbit 0)) (𝓝 (cyc.ref 0)) :=
      (continuous_id.prodMk continuous_const).tendsto (cyc.orbit 0)
    filter_upwards [ht.eventually hyp.data.coordinates.cut.1] with X hX
    exact hX.comp (g := chart.cut) X (contDiffAt_id.prodMk contDiffAt_const)
  have htrans_0 : fderiv ℝ chart.test (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0)) ≠ 0 := by
    have h1 : HasDerivAt (fun t => chart.test (cyc.orbit t))
        (fderiv ℝ chart.test (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0))) 0 :=
      (htest_cd0.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (cyc.motion 0)
    exact h1.deriv.symm.trans_ne hyp.data.coordinates.cut.2.2
  have htrans_ev : ∀ᶠ arg : LayerArg in 𝓝 0,
      fderiv ℝ chart.test (chart.embed arg).1 (sys.fast ((arg.1, 0), chart.embed arg)) ≠ 0 := by
    have h0_emb : chart.embed 0 = cyc.ref 0 := hyp.data.coordinates.through
    have hc_f : ContinuousAt (fun arg : LayerArg =>
        fderiv ℝ chart.test (chart.embed arg).1 (sys.fast ((arg.1, 0), chart.embed arg))) 0 := by
      have hdt : ContinuousAt (fun arg : LayerArg => fderiv ℝ chart.test (chart.embed arg).1) 0 :=
        (htest_cd0.atBase.fderiv_right (m := 0) (by simp)).continuousAt.comp_of_eq
          hyp.data.coordinates.embed.atBase.continuousAt.fst (by rw [h0_emb]; rfl)
      have hsp : ContinuousAt (fun arg : LayerArg => sys.fast ((arg.1, 0), chart.embed arg)) 0 :=
        ((sys.smoothFast.contDiffAt (sys.opened.mem_nhds (cyc.inside 0))).continuousAt).comp_of_eq
          ((continuous_fst.continuousAt.prodMk continuousAt_const).prodMk
            hyp.data.coordinates.embed.atBase.continuousAt)
          (by rw [h0_emb]; rfl)
      exact hdt.clm_apply hsp
    have h0_ne : fderiv ℝ chart.test (chart.embed 0).1 (sys.fast (((0 : LayerArg).1, 0), chart.embed 0)) ≠ 0 := by
      rw [h0_emb]; exact htrans_0
    exact hc_f.eventually_ne h0_ne
  filter_upwards [hyp.onSheet,
    hsf_t.eventually ret.segments, hsf_t.eventually ret.windowTime,
    hsf_t.eventually ret.first, hsf_t.eventually ret.land,
    hsh_t.eventually hyp.data.undo.eventually_nhds,
    hsh_t.eventually hyp.data.regularLabel,
    hsh_t.eventually hyp.data.smoothLabel.eventually_nhds,
    hsh_t.eventually hyp.data.coordinates.embed.eventually_nhds,
    hsh_t.eventually hyp.data.coordinates.onCut.eventually_nhds,
    hsh_t.eventually hyp.data.coordinates.left.eventually_nhds,
    hst_t.eventually hyp.data.coordinates.right.eventually_nhds,
    hst_t.eventually hyp.data.coordinates.fast.eventually_nhds,
    hsh_t.eventually (ret.frozenFixed hyp.data),
    hsh_t.eventually htrans_ev,
    hX_t.eventually htest_cd0.eventually_nhds,
    hX_t.eventually hyp.data.regular.eventually_nhds,
    hpt_t.eventually hyp.data.smooth.eventually_nhds,
    hobs_t.eventually hyp.data.observed.eventually_nhds] with
      args hg seg hw hh hl hundo_ev hregL hsmL hemb_cd hcut_ev hleft_ev hright_ev hfast_ev
      hfix htrans htest_cd hreg_cd hD_cd hobs_ev
  let arg₀ := sheet m args
  let r₀ := raw.label chart arg₀
  let s₀ := (chart.embed arg₀).2
  let μ := args.2.2
  have harg₀_fst : arg₀.1 = μ := rfl
  have hfp : fastPath sys μ (chart.embed arg₀) (ret.duration (surface m args))
      (fun t => (ret.path (surface m args) t).1) := seg.fast hw
  have hclose : (ret.path (surface m args) (ret.duration (surface m args))).1 =
      (ret.path (surface m args) 0).1 := by
    have h1 : ret.path (surface m args) (ret.duration (surface m args)) =
        chart.embed (layerImage ret.K arg₀) := hl
    have h2 : layerImage ret.K arg₀ = arg₀ := by
      have hK1 : (ret.K (frozen arg₀)).1 = 0 := hfix hg.1
      rw [imageFormula, hK1, add_zero]
      exact Prod.ext rfl (Prod.ext rfl rfl)
    rw [h1, h2, seg.start]; rfl
  have hstart : (ret.path (surface m args) 0).1 = (chart.embed arg₀).1 := congrArg Prod.fst seg.start
  let lbl : ℝ × ℝ → ℝ := fun qr => raw.label chart (line arg₀ qr.2) - qr.1
  have hlbl_sm : SmoothNear lbl (r₀, arg₀.2.1) := by
    have ht : Tendsto (fun qr : ℝ × ℝ => line arg₀ qr.2) (𝓝 (r₀, arg₀.2.1)) (𝓝 arg₀) :=
      (continuous_const.prodMk (continuous_snd.prodMk continuous_const)).tendsto (r₀, arg₀.2.1)
    filter_upwards [ht.eventually hsmL] with qr hqr
    exact (hqr.comp (g := raw.label chart) qr (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_const))).sub contDiffAt_fst
  have hlbl_0 : lbl (r₀, arg₀.2.1) = 0 := by simp [lbl, r₀, line]
  have hlbl_d : HasDerivAt (fun x => lbl (r₀, x)) (deriv (fun x => raw.label chart (line arg₀ x)) arg₀.2.1)
      arg₀.2.1 := by
    have h1 : HasDerivAt (fun x => raw.label chart (line arg₀ x))
        (deriv (fun x => raw.label chart (line arg₀ x)) arg₀.2.1) arg₀.2.1 :=
      ((hsmL.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq arg₀.2.1
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)))
        (Prod.ext rfl (Prod.ext rfl rfl))).differentiableAt.hasDerivAt
    exact h1.sub_const r₀
  obtain ⟨xOf, hx_g⟩ := implicit_scalar hlbl_sm hlbl_0 hlbl_d hregL
  let fromC : ℝ → Plane := fun r => (chart.embed (line arg₀ (xOf r))).1
  have hx_t : Tendsto (fun r => line arg₀ (xOf r)) (𝓝 r₀) (𝓝 arg₀) := by
    have hc : ContinuousAt (fun r => line arg₀ (xOf r)) r₀ :=
      continuousAt_const.prodMk (hx_g.smooth.atBase.continuousAt.prodMk continuousAt_const)
    simpa only [hx_g.initial, line, Prod.mk.eta] using hc.tendsto
  have hfrom0 : fromC r₀ = (ret.path (surface m args) 0).1 := by
    simp only [fromC, hx_g.initial, line, Prod.mk.eta, hstart]
  have hfrom_cd : SmoothNear fromC r₀ := by
    filter_upwards [hx_g.smooth, hx_t.eventually hemb_cd] with r hr he
    exact (he.comp r (contDiffAt_const.prodMk (hr.prodMk contDiffAt_const))).fst
  have htest_from : ∀ᶠ r in 𝓝 r₀, chart.test (fromC r) = 0 := hx_t.eventually hcut_ev
  have hcoord_from : ∀ᶠ r in 𝓝 r₀, raw.coord (fromC r) = r := by
    filter_upwards [hx_g.solves] with r hr
    exact sub_eq_zero.mp hr
  have hslow_line : ∀ᶠ r in 𝓝 r₀, (chart.embed (line arg₀ (xOf r))).2 = s₀ := by
    have hs₀ : raw.slowInverse (arg₀.1, arg₀.2.2) = s₀ := hundo_ev.self_of_nhds.2
    filter_upwards [hx_t.eventually hundo_ev] with r hu
    exact hu.2.symm.trans hs₀
  have hrec : ∀ᶠ X in 𝓝 (ret.path (surface m args) 0).1,
      chart.test X = 0 → fromC (raw.coord X) = X := by
    rw [hstart]
    have ht_st : Tendsto (fun X : Plane => (μ, (X, s₀))) (𝓝 (chart.embed arg₀).1) (𝓝 (arg₀.1, chart.embed arg₀)) :=
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).tendsto _
    have hfast_0 : chart.fast (μ, (chart.embed arg₀).1, s₀) = arg₀.2.1 :=
      congrArg Prod.fst hleft_ev.self_of_nhds
    have hslow_0 : chart.slow (μ, s₀) = arg₀.2.2 :=
      congrArg Prod.snd hleft_ev.self_of_nhds
    have hpair_t : Tendsto (fun X : Plane => (raw.coord X, chart.fast (μ, (X, s₀))))
        (𝓝 (chart.embed arg₀).1) (𝓝 (r₀, arg₀.2.1)) := by
      have hc1 : ContinuousAt raw.coord (chart.embed arg₀).1 := hreg_cd.self_of_nhds.continuousAt
      have hc2 : ContinuousAt (fun X : Plane => chart.fast (μ, (X, s₀))) (chart.embed arg₀).1 :=
        (hfast_ev.self_of_nhds.continuousAt).comp_of_eq
          (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)) rfl
      simpa only [r₀, Raw.label, hfast_0] using (hc1.prodMk hc2).tendsto
    filter_upwards [ht_st.eventually hright_ev, hpair_t.eventually hx_g.unique] with X hr huniq hcut
    have hemb_X : chart.embed (line arg₀ (chart.fast (μ, (X, s₀)))) = (X, s₀) := by
      have hread_eq : chart.read (μ, (X, s₀)) = (chart.fast (μ, (X, s₀)), arg₀.2.2) := by
        simp only [Chart.read]; exact Prod.ext rfl hslow_0
      have h1 := hr hcut
      rw [hread_eq] at h1
      exact h1
    have hlbl_zero : lbl (raw.coord X, chart.fast (μ, (X, s₀))) = 0 := by
      simp only [lbl, Raw.label, hemb_X, sub_self]
    have hx_eq : xOf (raw.coord X) = chart.fast (μ, (X, s₀)) := huniq.mp hlbl_zero
    simp only [fromC, hx_eq, hemb_X]
  have hobs : ∀ᶠ q : ℝ × ℝ in 𝓝 (r₀, ret.duration (surface m args)), ∀ p : ℝ → Plane,
      fastPath sys μ (fromC q.1, s₀) q.2 p → chart.test (p q.2) = 0 →
        raw.coord (p q.2) = q.1 + raw.disp ((μ, s₀), q.1) := by
    have ht_o : Tendsto (fun q : ℝ × ℝ => (line arg₀ (xOf q.1), q.2))
        (𝓝 (r₀, ret.duration (surface m args))) (𝓝 (arg₀, ret.duration (surface m args))) := by
      have hc1 : ContinuousAt (fun q : ℝ × ℝ => xOf q.1) (r₀, ret.duration (surface m args)) :=
        ContinuousAt.comp (g := xOf) (f := Prod.fst) hx_g.smooth.atBase.continuousAt
          (continuous_fst.continuousAt (x := (r₀, ret.duration (surface m args))))
      have hc : ContinuousAt (fun q : ℝ × ℝ => (line arg₀ (xOf q.1), q.2))
          (r₀, ret.duration (surface m args)) :=
        (continuousAt_const.prodMk (hc1.prodMk continuousAt_const)).prodMk continuousAt_snd
      exact hc.tendsto.trans (by simp [hx_g.initial, line])
    filter_upwards [ht_o.eventually hobs_ev,
      (continuous_fst.tendsto (r₀, ret.duration (surface m args))).eventually hx_g.solves,
      (continuous_fst.tendsto (r₀, ret.duration (surface m args))).eventually hslow_line] with q hob hco hsl p hp ht
    have hemb_q : chart.embed (line arg₀ (xOf q.1)) = (fromC q.1, s₀) := Prod.ext rfl hsl
    have hpt_eq : raw.point chart (line arg₀ (xOf q.1)) = ((μ, s₀), q.1) :=
      Prod.ext (Prod.ext rfl hsl) (sub_eq_zero.mp hco)
    have h1 := hob p (by rwa [hemb_q]) ht
    rw [hpt_eq] at h1
    exact h1.1
  have hfp' : fastPath sys μ ((ret.path (surface m args) 0).1, s₀) (ret.duration (surface m args))
      (fun t => (ret.path (surface m args) t).1) := by
    simpa only [hstart, s₀, Prod.mk.eta] using hfp
  have hD_sm : SmoothNear (fun r => raw.disp ((μ, s₀), r)) r₀ := by
    have ht : Tendsto (fun r : ℝ => ((μ, s₀), r)) (𝓝 r₀) (𝓝 (raw.point chart arg₀)) :=
      (continuous_const.prodMk continuous_id).tendsto r₀
    filter_upwards [ht.eventually hD_cd] with r hr
    exact hr.comp r (contDiffAt_const.prodMk contDiffAt_id)
  have hdiv := fastCycle_div_integral (sys := sys) (μ := μ) (s := s₀)
    (T := ret.duration (surface m args)) (r₀ := r₀)
    (Γ := fun t => (ret.path (surface m args) t).1)
    (test := chart.test) (coord := raw.coord) (fromCoord := fromC)
    (D := fun r => raw.disp ((μ, s₀), r))
    hh.1 hfp' hclose hfrom0
    (hstart.symm ▸ htest_cd) (hstart.symm ▸ hreg_cd) hfrom_cd hD_sm hg.1
    htest_from hcoord_from hrec (by rw [hstart]; exact htrans) hobs
  have hdr_eq : deriv (fun r => raw.disp ((μ, s₀), r)) r₀ = raw.dr (raw.point chart arg₀) :=
    ((hD_cd.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r₀
      ((hasDerivAt_const r₀ (μ, s₀)).prodMk (hasDerivAt_id' r₀))).deriv
  have hdiv2 : Real.log (1 + raw.dr (raw.point chart arg₀)) =
      ∫ t in (0 : ℝ)..ret.duration (surface m args), fastDiv sys μ s₀ (ret.path (surface m args) t).1 := by
    rw [← hdr_eq]; exact hdiv.2
  exact ⟨hg.2.symm, hg.2.symm.trans hdiv2⟩

/-! ### Section 2: Canonical orthogonal section and `FastData` for any `Cycle sys` -/

/-- The fast velocity along a nonconstant reference periodic orbit never vanishes. -/
theorem Cycle.speed_ne_zero {sys : System} (cyc : Cycle sys) :
    sys.fast (0, cyc.orbit 0, 0) ≠ 0 := by
  intro hv0
  have hconst : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0)) t := by
    intro t; rw [hv0]; exact hasDerivAt_const t (cyc.orbit 0)
  have hcd : ∀ t ∈ Ioo (-cyc.period) (2 * cyc.period),
      ContDiffAt ℝ ∞ (fun X => sys.fast (0, X, 0)) (cyc.orbit t) := fun t _ =>
    (sys.smoothFast.contDiffAt (sys.opened.mem_nhds (cyc.inside t))).comp (cyc.orbit t)
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have heq : EqOn cyc.orbit (fun _ => cyc.orbit 0) (Ioo (-cyc.period) (2 * cyc.period)) :=
    trajectoryUnique isOpen_Ioo isPreconnected_Ioo cyc.zero_mem hcd
      (fun t _ => cyc.motion t) (fun t _ => hconst t) rfl
  have hhalf : cyc.period / 2 ∈ Ioo 0 cyc.period := ⟨half_pos cyc.positive, half_lt_self cyc.positive⟩
  exact cyc.first (cyc.period / 2) hhalf
    (heq ⟨by linarith [cyc.positive], by linarith [cyc.positive]⟩)

/-- Canonical orthogonal section functional centered at `p₀` with normal `v₀`. -/
def canonTest (p₀ v₀ : Plane) (X : Plane) : ℝ :=
  (X.1 - p₀.1) * v₀.1 + (X.2 - p₀.2) * v₀.2

/-- Canonical scalar section coordinate along `(-v₀.2, v₀.1)`. -/
def canonCoord (p₀ v₀ : Plane) (X : Plane) : ℝ :=
  ((X.1 - p₀.1) * (-v₀.2) + (X.2 - p₀.2) * v₀.1) / (v₀.1 ^ 2 + v₀.2 ^ 2)

/-- Inverse parameterization of the canonical orthogonal section. -/
def canonFromCoord (p₀ v₀ : Plane) (r : ℝ) : Plane :=
  (p₀.1 + r * (-v₀.2), p₀.2 + r * v₀.1)

/-- Canonical orthogonal section chart for a reference cycle. -/
def canonChart (p₀ v₀ : Plane) : Chart where
  test := canonTest p₀ v₀
  fast := fun arg => canonCoord p₀ v₀ arg.2.1
  slow := Prod.snd
  embed := fun arg => (canonFromCoord p₀ v₀ arg.2.1, arg.2.2)

private lemma canon_normSq_pos {v₀ : Plane} (hv : v₀ ≠ 0) : 0 < v₀.1 ^ 2 + v₀.2 ^ 2 := by
  by_contra h; push Not at h
  have h1 : v₀.1 ^ 2 = 0 := by nlinarith [sq_nonneg v₀.1, sq_nonneg v₀.2]
  have h2 : v₀.2 ^ 2 = 0 := by nlinarith [sq_nonneg v₀.1, sq_nonneg v₀.2]
  exact hv (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))

private lemma canon_recover {p₀ v₀ X : Plane} (hns_ne : v₀.1 ^ 2 + v₀.2 ^ 2 ≠ 0)
    (hcut : canonTest p₀ v₀ X = 0) : canonFromCoord p₀ v₀ (canonCoord p₀ v₀ X) = X := by
  unfold canonTest at hcut
  apply Prod.ext
  · unfold canonFromCoord canonCoord; field_simp [hns_ne]; linear_combination -v₀.1 * hcut
  · unfold canonFromCoord canonCoord; field_simp [hns_ne]; linear_combination -v₀.2 * hcut

private lemma canon_coord_from {p₀ v₀ : Plane} (hns_ne : v₀.1 ^ 2 + v₀.2 ^ 2 ≠ 0) (r : ℝ) :
    canonCoord p₀ v₀ (canonFromCoord p₀ v₀ r) = r := by
  unfold canonCoord canonFromCoord; field_simp [hns_ne]; ring

theorem canonSectionChart {sys : System} (cyc : Cycle sys) :
    SectionChart cyc (canonChart (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0))) := by
  set p₀ := cyc.orbit 0
  set v₀ := sys.fast (0, p₀, 0)
  have hns : 0 < v₀.1 ^ 2 + v₀.2 ^ 2 := canon_normSq_pos cyc.speed_ne_zero
  have hns_ne : v₀.1 ^ 2 + v₀.2 ^ 2 ≠ 0 := hns.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (canonFromCoord p₀ v₀ 0, (0 : Plane)) = (p₀, 0)
    simp [canonFromCoord]
  · refine ⟨Eventually.of_forall fun _ => by unfold Chart.cut canonChart canonTest; fun_prop,
      by change ((cyc.orbit 0).1 - p₀.1) * v₀.1 + ((cyc.orbit 0).2 - p₀.2) * v₀.2 = 0
         change (p₀.1 - p₀.1) * v₀.1 + (p₀.2 - p₀.2) * v₀.2 = 0; ring, ?_⟩
    have hd1 : HasDerivAt (fun t => (cyc.orbit t).1 - p₀.1) v₀.1 0 :=
      (derivFst (cyc.motion 0)).sub_const p₀.1
    have hd2 : HasDerivAt (fun t => (cyc.orbit t).2 - p₀.2) v₀.2 0 :=
      (derivSnd (cyc.motion 0)).sub_const p₀.2
    have hsum : HasDerivAt (fun t => ((cyc.orbit t).1 - p₀.1) * v₀.1 + ((cyc.orbit t).2 - p₀.2) * v₀.2)
        (v₀.1 * v₀.1 + v₀.2 * v₀.2) 0 := (hd1.mul_const v₀.1).add (hd2.mul_const v₀.2)
    have hd : HasDerivAt (fun t => (canonChart p₀ v₀).cut (cyc.ref t)) (v₀.1 ^ 2 + v₀.2 ^ 2) 0 := by
      have : v₀.1 * v₀.1 + v₀.2 * v₀.2 = v₀.1 ^ 2 + v₀.2 ^ 2 := by ring
      rw [this] at hsum; exact hsum
    rw [hd.deriv]; exact hns_ne
  · exact Eventually.of_forall fun _ => by unfold canonChart; fun_prop
  · exact Eventually.of_forall fun _ => by unfold canonChart canonCoord; fun_prop
  · exact Eventually.of_forall fun _ => by unfold canonChart canonFromCoord; fun_prop
  · refine Eventually.of_forall fun arg => ?_
    simp only [Chart.cut, canonChart, canonTest, canonFromCoord]; ring
  · refine Eventually.of_forall fun arg => Prod.ext (canon_coord_from hns_ne arg.2.1) rfl
  · refine Eventually.of_forall fun arg hcut => Prod.ext (canon_recover hns_ne hcut) rfl

private lemma fastPath_eq {sys : System} {μ : ℝ} {s : Plane} {t : ℝ} {p q : ℝ → Plane}
    (ht : 0 ≤ t) (h0 : p 0 = q 0)
    (hp : fastPath sys μ (p 0, s) t p) (hq : fastPath sys μ (q 0, s) t q) :
    EqOn p q (Icc 0 t) := by
  let f : Plane → Plane := fun X => sys.fast ((μ, 0), X, s)
  have hK : ∀ τ ∈ Icc 0 t, ∃ L ball, ball ∈ 𝓝 (q τ) ∧ LipschitzOnWith L f ball := fun τ hτ => by
    have hcd : ContDiffAt ℝ ∞ f (q τ) :=
      (sys.smoothFast.contDiffAt (sys.opened.mem_nhds (hq.2 τ hτ).1)).comp (q τ)
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
    exact (hcd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  let S : Set ℝ := {u ∈ Icc 0 t | EqOn p q (Icc 0 u)}
  have h0S : 0 ∈ S := ⟨⟨le_rfl, ht⟩, fun τ hτ => by
    have : τ = 0 := le_antisymm hτ.2 hτ.1; rw [this]; exact h0⟩
  have hbdd : BddAbove S := ⟨t, fun _ hu => hu.1.2⟩
  let u := sSup S
  have hu_mem : u ∈ Icc 0 t := ⟨le_csSup hbdd h0S, csSup_le ⟨0, h0S⟩ fun _ hv => hv.1.2⟩
  have hcont_p : ContinuousOn p (Icc 0 t) := fun τ hτ => (hp.2 τ hτ).2.continuousAt.continuousWithinAt
  have hcont_q : ContinuousOn q (Icc 0 t) := fun τ hτ => (hq.2 τ hτ).2.continuousAt.continuousWithinAt
  have hu_eq : EqOn p q (Icc 0 u) := by
    intro τ hτ
    rcases lt_or_eq_of_le hτ.2 with hlt | hτu
    · obtain ⟨v, hvS, hτv⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hlt
      exact hvS.2 ⟨hτ.1, hτv.le⟩
    · rw [hτu]
      by_cases hu0 : u = 0
      · rw [hu0]; exact h0
      · have hu_pos : 0 < u := lt_of_le_of_ne hu_mem.1 (Ne.symm hu0)
        have hnh : Tendsto p (𝓝[<] u) (𝓝 (p u)) :=
          (hp.2 u hu_mem).2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hnh' : Tendsto q (𝓝[<] u) (𝓝 (q u)) :=
          (hq.2 u hu_mem).2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hev : p =ᶠ[𝓝[<] u] q := by
          filter_upwards [Ioo_mem_nhdsLT hu_pos] with τ hτ
          obtain ⟨v, hvS, hτv⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hτ.2
          exact hvS.2 ⟨hτ.1.le, hτv.le⟩
        exact tendsto_nhds_unique (hnh.congr' hev) hnh'
  have hu_t : u = t := by
    by_contra hne
    have hu_lt : u < t := lt_of_le_of_ne hu_mem.2 hne
    obtain ⟨L, ball, hb, hLip⟩ := hK u hu_mem
    have h1 : ∀ᶠ τ in 𝓝 u, p τ ∈ ball :=
      (hp.2 u hu_mem).2.continuousAt.preimage_mem_nhds (by rwa [hu_eq ⟨hu_mem.1, le_rfl⟩])
    have h2 : ∀ᶠ τ in 𝓝 u, q τ ∈ ball :=
      (hq.2 u hu_mem).2.continuousAt.preimage_mem_nhds hb
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
    let u' := min t (u + δ / 2)
    have hu_u' : u < u' := lt_min hu_lt (by linarith only [hδ])
    have hmem_u' : ∀ τ ∈ Icc u u', p τ ∈ ball ∧ q τ ∈ ball := fun τ hτ =>
      hball (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
                have : τ ≤ u + δ / 2 := hτ.2.trans (min_le_right _ _)
                linarith only [this, hδ])
    have heq_ext := ODE_solution_unique_of_mem_Icc_right (a := u) (b := u')
      (v := fun _ => f) (s := fun _ => ball) (K := L)
      (fun _ _ => hLip)
      (hcont_p.mono fun τ hτ => ⟨hu_mem.1.trans hτ.1, hτ.2.trans (min_le_left _ _)⟩)
      (fun τ hτ => (hp.2 τ ⟨hu_mem.1.trans hτ.1, hτ.2.le.trans (min_le_left _ _)⟩).2.hasDerivWithinAt)
      (fun τ hτ => (hmem_u' τ (Ico_subset_Icc_self hτ)).1)
      (hcont_q.mono fun τ hτ => ⟨hu_mem.1.trans hτ.1, hτ.2.trans (min_le_left _ _)⟩)
      (fun τ hτ => (hq.2 τ ⟨hu_mem.1.trans hτ.1, hτ.2.le.trans (min_le_left _ _)⟩).2.hasDerivWithinAt)
      (fun τ hτ => (hmem_u' τ (Ico_subset_Icc_self hτ)).2)
      (hu_eq ⟨hu_mem.1, le_rfl⟩)
    have hu'_S : u' ∈ S := ⟨⟨hu_mem.1.trans hu_u'.le, min_le_left _ _⟩, fun τ hτ => by
      by_cases hτu : τ ≤ u
      · exact hu_eq ⟨hτ.1, hτu⟩
      · exact heq_ext ⟨le_of_not_ge hτu, hτ.2⟩⟩
    exact not_lt_of_ge (le_csSup hbdd hu'_S) hu_u'
  rw [hu_t] at hu_eq
  exact hu_eq

/-- Agreement of `raw.integral` with the fast-layer trajectory integral `∫₀^T g dt`
at every nearby fast-layer return near `cyc.period` (not only on the cycle locus `D = 0`). -/
def ObservedAllReturns {sys : System} (cyc : Cycle sys) (chart : Chart) (raw : Raw) : Prop :=
  ∀ᶠ pair in 𝓝 ((0 : LayerArg), cyc.period), ∀ path,
    fastPath sys pair.1.1 (chart.embed pair.1) pair.2 path → chart.test (path pair.2) = 0 →
      raw.integral (raw.point chart pair.1) =
        integratedSlow sys pair.1.1 (chart.embed pair.1).2 pair.2 path

/-- Existence of a canonical `FastData` package (with smooth `raw.integral` agreeing with the
trajectory integral at every nearby fast-layer return) constructed directly from `Return` on the
canonical orthogonal section chart of `cyc`. -/
theorem Cycle.exists_canonFastData {sys : System} (cyc : Cycle sys) :
    ∃ raw : Raw,
      raw.coord = canonCoord (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0)) ∧
      raw.fromCoord = canonFromCoord (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0)) ∧
      raw.slowInverse = Prod.snd ∧
      SmoothNear raw.integral 0 ∧
      FastData cyc (canonChart (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0))) raw ∧
      ObservedAllReturns cyc (canonChart (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0))) raw := by
  set p₀ := cyc.orbit 0
  set v₀ := sys.fast (0, p₀, 0)
  set chart := canonChart p₀ v₀
  have hns : 0 < v₀.1 ^ 2 + v₀.2 ^ 2 := canon_normSq_pos cyc.speed_ne_zero
  have hns_ne : v₀.1 ^ 2 + v₀.2 ^ 2 ≠ 0 := hns.ne'
  have hsc : SectionChart cyc chart := canonSectionChart cyc
  obtain ⟨ret⟩ := hsc.returnExists
  let toInput : RawArg → Input := fun pt => ((pt.1.1, 0), (pt.2, pt.1.2))
  let raw : Raw := {
    coord := canonCoord p₀ v₀
    fromCoord := canonFromCoord p₀ v₀
    slowInverse := Prod.snd
    disp := fun pt => (ret.K (toInput pt)).1
    integral := fun pt => (ret.K (toInput pt)).2
  }
  have hto_sm : SmoothNear toInput 0 := Eventually.of_forall fun _ => by unfold toInput; fun_prop
  have hK_sm : SmoothNear (fun pt : RawArg => ret.K (toInput pt)) 0 :=
    SmoothNear.comp (fn := toInput) (by change SmoothNear ret.K 0; exact ret.smooth) hto_sm
  have hdisp_sm : SmoothNear raw.disp 0 := hK_sm.mono fun _ hp => hp.fst
  have hint_sm : SmoothNear raw.integral 0 := hK_sm.mono fun _ hp => hp.snd
  have hobs_all : ∀ᶠ pair in 𝓝 ((0 : LayerArg), cyc.period), ∀ path,
      fastPath sys pair.1.1 (chart.embed pair.1) pair.2 path → chart.test (path pair.2) = 0 →
        let pt := raw.point chart pair.1
        raw.coord (path pair.2) = pt.2 + raw.disp pt ∧
        raw.integral pt = integratedSlow sys pair.1.1 (chart.embed pair.1).2 pair.2 path := by
    have hfr_t : Tendsto (fun pair : LayerArg × ℝ => (frozen pair.1, pair.2))
        (𝓝 (0, cyc.period)) (𝓝 (0, cyc.period)) := by
      have hc : Continuous (fun pair : LayerArg × ℝ => (frozen pair.1, pair.2)) := by unfold frozen; fun_prop
      exact hc.tendsto (0, cyc.period)
    have hwin_t : ∀ᶠ pair : LayerArg × ℝ in 𝓝 (0, cyc.period), pair.2 ∈ cyc.window :=
      (continuous_snd.tendsto (0, cyc.period)).eventually (isOpen_Ioo.eventually_mem cyc.period_mem)
    have hpos_t : ∀ᶠ pair : LayerArg × ℝ in 𝓝 (0, cyc.period), 0 ≤ pair.2 :=
      ((continuous_snd.tendsto (0, cyc.period)).eventually (isOpen_Ioi.eventually_mem cyc.positive)).mono
        fun _ h => le_of_lt h
    filter_upwards [hfr_t.fst_nhds.eventually ret.segments,
      hfr_t.fst_nhds.eventually ret.read,
      hfr_t.fst_nhds.eventually ret.integral,
      hfr_t.eventually ret.timeGraph.unique,
      hwin_t, hpos_t] with pair seg hread hint huniq hwin hpos path hpath hcut
    set pt := raw.point chart pair.1
    have hpt_val : pt = ((pair.1.1, pair.1.2.2), pair.1.2.1) :=
      Prod.ext rfl (canon_coord_from hns_ne pair.1.2.1)
    have hto_eq : toInput pt = frozen pair.1 := by rw [hpt_val]; rfl
    have hq_fp : fastPath sys pair.1.1 (chart.embed pair.1) pair.2
        (fun t => (ret.path (frozen pair.1) t).1) := seg.fast hwin
    have hfp_q : fastPath sys pair.1.1 ((ret.path (frozen pair.1) 0).1, pair.1.2.2) pair.2
        (fun t => (ret.path (frozen pair.1) t).1) := by
      have h0 : (ret.path (frozen pair.1) 0).1 = (chart.embed pair.1).1 := congrArg Prod.fst seg.start
      have h2 : (chart.embed pair.1).2 = pair.1.2.2 := rfl
      refine ⟨rfl, fun val hv => ?_⟩
      have h := hq_fp.2 val hv
      rw [h2] at h; exact h
    have hEq : EqOn path (fun t => (ret.path (frozen pair.1) t).1) (Icc 0 pair.2) :=
      fastPath_eq hpos (hpath.1.trans hq_fp.1.symm)
        (by rw [hpath.1]; exact hpath) hfp_q
    have hdur : ret.duration (frozen pair.1) = pair.2 :=
      huniq.mp (by
        change chart.test (ret.path (frozen pair.1) pair.2).1 = 0
        have he := hEq ⟨hpos, le_rfl⟩
        change path pair.2 = (ret.path (frozen pair.1) pair.2).1 at he
        rw [← he]; exact hcut)
    constructor
    · have h1 := congrArg Prod.fst hread
      rw [hdur] at h1
      change canonCoord p₀ v₀ (ret.path (frozen pair.1) pair.2).1 =
        pair.1.2.1 + (ret.K (frozen pair.1)).1 at h1
      rw [hEq ⟨hpos, le_rfl⟩]
      change canonCoord p₀ v₀ (ret.path (frozen pair.1) pair.2).1 = pt.2 + (ret.K (toInput pt)).1
      rw [hto_eq, show pt.2 = pair.1.2.1 by rw [hpt_val]]
      exact h1
    · change (ret.K (toInput pt)).2 = integratedSlow sys pair.1.1 (chart.embed pair.1).2 pair.2 path
      rw [hto_eq, hint, hdur]
      change chartIntegral sys chart (pair.1.1, 0) (ret.path (frozen pair.1)) pair.2 = _
      rw [seg.pushIntegral hwin]
      have hpush : ∀ v : Plane, chart.push (pair.1.1, (chart.embed pair.1).2) v = v := by
        intro v
        have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := (pair.1.1, (chart.embed pair.1).2))).fderiv
        change fderiv ℝ Prod.snd (pair.1.1, (chart.embed pair.1).2) (0, v) = v
        rw [h]; rfl
      rw [hpush]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hpos] at ht
      have het : path t = (ret.path (frozen pair.1) t).1 := hEq ht
      change sys.slow ((pair.1.1, 0), (ret.path (frozen pair.1) t).1, (chart.embed pair.1).2) =
        sys.slow ((pair.1.1, 0), path t, (chart.embed pair.1).2)
      rw [het]
  refine ⟨raw, rfl, rfl, rfl, hint_sm, ⟨hsc, ?_, ?_, ?_, ?_, ?_, hdisp_sm, ?_⟩, ?_⟩
  · change canonCoord p₀ v₀ p₀ = 0; unfold canonCoord; simp
  · exact Eventually.of_forall fun _ => by unfold raw canonCoord; fun_prop
  · exact Eventually.of_forall fun _ => by unfold raw canonFromCoord; fun_prop
  · exact Eventually.of_forall fun X hcut => canon_recover hns_ne hcut
  · exact Eventually.of_forall fun _ => rfl
  · exact hobs_all.mono fun _ h path hpath hcut =>
      let ⟨h1, h2⟩ := h path hpath hcut; ⟨h1, fun _ => h2⟩
  · exact hobs_all.mono fun _ h path hpath hcut => (h path hpath hcut).2

/-- Deterministic canonical `Raw` data attached to any reference cycle `cyc`. -/
def canonRaw {sys : System} (cyc : Cycle sys) : Raw := cyc.exists_canonFastData.choose

theorem canonRaw_fastData {sys : System} (cyc : Cycle sys) :
    FastData cyc (canonChart (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0))) (canonRaw cyc) :=
  cyc.exists_canonFastData.choose_spec.2.2.2.2.1

theorem canonRaw_observedAllReturns {sys : System} (cyc : Cycle sys) :
    ObservedAllReturns cyc (canonChart (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0))) (canonRaw cyc) :=
  cyc.exists_canonFastData.choose_spec.2.2.2.2.2

theorem canonRaw_smoothIntegral {sys : System} (cyc : Cycle sys) :
    SmoothNear (canonRaw cyc).integral 0 :=
  cyc.exists_canonFastData.choose_spec.2.2.2.1

/-! ### Section 3: Normalization of a simple type II fold into `SimpleII` coordinates -/

/-- Nondegenerate fold (2.1), balance `B(0) = 0`, and smooth `raw.integral` hypotheses in raw fast-section coordinates. -/
structure CanonicalFold {sys : System} (cyc : Cycle sys) (chart : Chart) (raw : Raw) : Prop where
  data : FastData cyc chart raw
  smoothInt : SmoothNear raw.integral 0
  disp0 : raw.disp 0 = 0
  dr0 : raw.dr 0 = 0
  drr0 : fderiv ℝ raw.dr 0 (0, 1) ≠ 0
  transSlow : ∃ v : Plane, fderiv ℝ raw.disp 0 ((0, v), 0) ≠ 0
  balanced : raw.integral 0 = 0

private lemma smoothDrift_of_smoothIntegral {sys : System} {cyc : Cycle sys}
    {chart : Chart} {raw : Raw} {m : Sect → ℝ}
    (hd : FastData cyc chart raw) (hi : SmoothNear raw.integral 0)
    (hm : SmoothNear m 0) (hm0 : m 0 = 0) : SmoothNear (raw.drift chart m) 0 := by
  have hsh0 : sheet m 0 = 0 := by unfold sheet; rw [hm0]; rfl
  have hsh_sm : SmoothNear (sheet m) 0 := by
    filter_upwards [hm] with args hargs
    exact contDiffAt_snd.snd.prodMk (contDiffAt_fst.prodMk (hargs.prodMk contDiffAt_snd.fst))
  have hpt_sm : SmoothNear (fun args : Sect => raw.point chart (sheet m args)) 0 := by
    have hsh_t : Tendsto (sheet m) (𝓝 0) (𝓝 0) := by
      simpa only [hsh0] using hsh_sm.atBase.continuousAt.tendsto
    have hemb_sm : SmoothNear (fun args : Sect => chart.embed (sheet m args)) 0 :=
      SmoothNear.comp (fn := sheet m) (by rw [hsh0]; exact hd.coordinates.embed) hsh_sm
    have hlbl_sm : SmoothNear (fun args : Sect => raw.label chart (sheet m args)) 0 :=
      SmoothNear.comp (fn := sheet m) (by rw [hsh0]; exact hd.smoothLabel) hsh_sm
    filter_upwards [hemb_sm, hlbl_sm] with args he hl
    exact (contDiffAt_snd.snd.prodMk he.snd).prodMk hl
  have hpt0 : raw.point chart (sheet m 0) = 0 := by rw [hsh0, hd.pointZero]
  have hpt_t : Tendsto (fun args : Sect => raw.point chart (sheet m args)) (𝓝 0) (𝓝 0) := by
    simpa only [hpt0] using hpt_sm.atBase.continuousAt.tendsto
  have hs_t : Tendsto (fun args : Sect => (raw.point chart (sheet m args)).1) (𝓝 0) (𝓝 0) :=
    hpt_t.fst_nhds
  filter_upwards [hpt_sm, hpt_t.eventually hi, hs_t.eventually hd.coordinates.slow.eventually_nhds]
    with args hpt hi' hs'
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ chart.slow) (raw.point chart (sheet m args)).1 :=
    hs'.self_of_nhds.fderiv_right (by simp)
  exact (hdf.comp args hpt.fst).clm_apply (contDiffAt_const.prodMk (hi'.comp args hpt))

private lemma canonFold_disp0 {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    (hf : CanonicalFold cyc chart raw) :
    ∃ r_fold : ℝ × Plane → ℝ,
      ZeroGraph (fun q : (ℝ × Plane) × ℝ => raw.dr q) (0, 0) r_fold ∧
      let val : ℝ × Plane → ℝ := fun ms => raw.disp (ms, r_fold ms)
      val 0 = 0 ∧ SmoothNear val 0 ∧
      ∃ v : Plane, fderiv ℝ val 0 (0, v) ≠ 0 := by
  have hdr_sm : SmoothNear raw.dr 0 :=
    hf.data.smooth.mono fun pt hp => (hp.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hdr_d : HasDerivAt (fun r => raw.dr (0, r)) (fderiv ℝ raw.dr 0 (0, 1)) 0 :=
    (hdr_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 (0 : ℝ × Plane)).prodMk (hasDerivAt_id' 0))
  obtain ⟨r_fold, hrg⟩ := implicit_scalar hdr_sm hf.dr0 hdr_d hf.drr0
  have hr0 : r_fold 0 = 0 := hrg.initial
  have hr0_mk : r_fold (0, (0, 0)) = 0 := hrg.initial
  refine ⟨r_fold, hrg, ?_, ?_, ?_⟩
  · change raw.disp (0, r_fold 0) = 0; rw [hr0]; exact hf.disp0
  · have hpair : SmoothNear (fun ms : ℝ × Plane => (ms, r_fold ms)) 0 :=
      hrg.smooth.mono fun _ hp => contDiffAt_id.prodMk hp
    exact SmoothNear.comp (fn := fun ms : ℝ × Plane => (ms, r_fold ms))
      (by change SmoothNear raw.disp (0, r_fold 0); rw [hr0]; exact hf.data.smooth) hpair
  · obtain ⟨v, hv⟩ := hf.transSlow
    refine ⟨v, ?_⟩
    have hv_d : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
    have hlin : HasDerivAt (fun t : ℝ => ((0 : ℝ), t • v)) (0, v) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hv_d
    have hr_d : HasDerivAt (fun t : ℝ => r_fold (0, t • v)) (deriv (fun t : ℝ => r_fold (0, t • v)) 0) 0 :=
      ((hrg.smooth.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        hlin (by simp only [zero_smul]; rfl)).differentiableAt.hasDerivAt
    have hcomp := (hf.data.smooth.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hlin.prodMk hr_d) (by
        simp only [zero_smul]
        exact Prod.ext rfl (hr0_mk.symm))
    have hev : fderiv ℝ raw.disp 0 (((0 : ℝ), v), deriv (fun t : ℝ => r_fold (0, t • v)) 0) =
        fderiv ℝ raw.disp 0 ((0, v), 0) := by
      have hsplit : (((0 : ℝ), v), deriv (fun t : ℝ => r_fold (0, t • v)) 0) =
          (((0 : ℝ), v), (0 : ℝ)) + deriv (fun t : ℝ => r_fold (0, t • v)) 0 • ((0 : ℝ × Plane), (1 : ℝ)) := by
        ext <;> simp
      rw [hsplit, map_add, map_smul, show fderiv ℝ raw.disp 0 (0, 1) = raw.dr 0 from rfl,
        hf.dr0, smul_zero, add_zero]
    have hpair : SmoothNear (fun ms : ℝ × Plane => (ms, r_fold ms)) 0 :=
      hrg.smooth.mono fun _ hp => contDiffAt_id.prodMk hp
    have hval_sm := SmoothNear.comp (fn := fun ms : ℝ × Plane => (ms, r_fold ms))
      (by change SmoothNear raw.disp (0, r_fold 0); rw [hr0]; exact hf.data.smooth) hpair
    have h1 := (hval_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hlin (by simp only [zero_smul]; rfl)
    have h2 : fderiv ℝ (fun ms : ℝ × Plane => raw.disp (ms, r_fold ms)) 0 (0, v) =
        fderiv ℝ raw.disp 0 ((0, v), 0) := by
      have h1' : HasDerivAt (fun t : ℝ => raw.disp ((0, t • v), r_fold (0, t • v)))
          (fderiv ℝ raw.disp 0 ((0, v), 0)) 0 := by rwa [hev] at hcomp
      exact h1.unique h1'
    exact h2.symm ▸ hv

/-- Normalize `(chart, raw)` into `(chart_new, raw_new, m)` satisfying (2.1)–(2.3),
with `log (1 + D_r) = x` identically and `m_{xx}(0) = -1` for BOTH signs of `D_{rr}(0)`. -/
theorem normalized_of_fold {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    (hf : CanonicalFold cyc chart raw) :
    ∃ (chart_new : Chart) (raw_new : Raw) (m : Sect → ℝ),
      FastData cyc chart_new raw_new ∧
      SmoothNear raw_new.integral 0 ∧
      chart_new.test = chart.test ∧
      raw_new.coord = raw.coord ∧
      raw_new.fromCoord = raw.fromCoord ∧
      raw_new.disp = raw.disp ∧
      raw_new.integral = raw.integral ∧
      SmoothNear m 0 ∧
      (∀ᶠ args in 𝓝 (0 : Plane), m (0, args) = 0 ∧ fderiv ℝ m (0, args) (axis 1) = 0) ∧
      HasDerivAt (deriv (fun xx => m (axis xx))) (-1) 0 ∧
      (∀ᶠ args in 𝓝 (0 : Sect),
        let pt := raw_new.point chart_new (sheet m args)
        raw_new.disp pt = 0 ∧ Real.log (1 + raw_new.dr pt) = args.1) ∧
      (ObservedAllReturns cyc chart raw → ObservedAllReturns cyc chart_new raw_new) := by
  set drr₀ := fderiv ℝ raw.dr 0 (0, 1)
  have hdrr₀ : drr₀ ≠ 0 := hf.drr0
  have hdr0_eq : raw.dr ((0, 0), 0) = 0 := hf.dr0
  have hdisp0_eq : raw.disp ((0, 0), 0) = 0 := hf.disp0
  obtain ⟨r_fold, hrf_g, hval0, hval_sm, v, hv_ne⟩ := canonFold_disp0 hf
  have hrf0_mk : r_fold (0, (0, 0)) = 0 := hrf_g.initial
  let y_fn : ℝ × Plane → ℝ := fun ms => drr₀ * raw.disp (ms, r_fold ms)
  have hy_sm : SmoothNear y_fn 0 := hval_sm.mono fun _ hp => contDiffAt_const.mul hp
  have hy_0 : y_fn 0 = 0 := by simp [y_fn, hval0]
  have hy_dv : fderiv ℝ y_fn 0 (0, v) ≠ 0 := by
    have h1 : fderiv ℝ y_fn 0 (0, v) = drr₀ * fderiv ℝ (fun ms => raw.disp (ms, r_fold ms)) 0 (0, v) := by
      have hd := (hval_sm.atBase.differentiableAt (by simp)).hasFDerivAt.const_mul drr₀
      rw [hd.fderiv]; rfl
    rw [h1]; exact mul_ne_zero hdrr₀ hv_ne
  set gy : Plane := (fderiv ℝ y_fn 0 (0, (1, 0)), fderiv ℝ y_fn 0 (0, (0, 1)))
  have hgy_ne : gy ≠ 0 := by
    intro hg0
    apply hy_dv
    have hv_eq : ((0 : ℝ), v) = v.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) + v.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
      ext <;> simp
    rw [hv_eq, map_add, map_smul, map_smul]
    have h1 : fderiv ℝ y_fn 0 (0, (1, 0)) = 0 := congrArg Prod.fst hg0
    have h2 : fderiv ℝ y_fn 0 (0, (0, 1)) = 0 := congrArg Prod.snd hg0
    rw [h1, h2, smul_zero, smul_zero, add_zero]
  let z_fn : ℝ × Plane → ℝ := fun ms => ms.2.1 * (-gy.2) + ms.2.2 * gy.1
  let slow_new : ℝ × Plane → Plane := fun ms => (y_fn ms, z_fn ms)
  have hslow_sm : SmoothNear slow_new 0 := by
    filter_upwards [hy_sm] with ms hms
    exact hms.prodMk (by unfold z_fn; fun_prop)
  have hslow_0_mk : slow_new (0, (0, 0)) = (0, 0) := Prod.ext hy_0 (by change 0 * (-gy.2) + 0 * gy.1 = 0; ring)
  let F_s : (ℝ × Plane) × Plane → Plane := fun q => slow_new (q.1.1, q.2) - q.1.2
  have hFs_sm : SmoothNear F_s (0, 0) := by
    have ht : Tendsto (fun q : (ℝ × Plane) × Plane => (q.1.1, q.2)) (𝓝 (0, 0)) (𝓝 0) :=
      (continuous_fst.fst.prodMk continuous_snd).tendsto (0, 0)
    filter_upwards [ht.eventually hslow_sm] with q hq
    exact (hq.comp q (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have hFs_inv : (fderiv ℝ F_s (0, 0) ∘L ContinuousLinearMap.inr ℝ (ℝ × Plane) Plane).IsInvertible := by
    apply invertible_of_ker
    intro w hw
    have hF_slice : HasFDerivAt (fun s : Plane => F_s (0, s))
        (fderiv ℝ F_s (0, 0) ∘L ContinuousLinearMap.inr ℝ (ℝ × Plane) Plane) 0 :=
      (hFs_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp (0 : Plane)
        (hasFDerivAt_prodMk_right (0 : ℝ × Plane) (0 : Plane))
    have hd_lin : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const w
    have hd_y : HasDerivAt (fun t : ℝ => y_fn (0, t • w)) (gy.1 * w.1 + gy.2 * w.2) 0 := by
      have hw_eq : ((0 : ℝ), w) = w.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) + w.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
        ext <;> simp
      have h := (hy_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hd_lin) (by simp only [zero_smul]; rfl)
      have hev : fderiv ℝ y_fn 0 (0, w) = gy.1 * w.1 + gy.2 * w.2 := by
        rw [hw_eq, map_add, map_smul, map_smul]; simp only [gy, smul_eq_mul]; ring
      rwa [hev] at h
    have hd_z : HasDerivAt (fun t : ℝ => z_fn (0, t • w)) ((-gy.2) * w.1 + gy.1 * w.2) 0 := by
      have h : (fun t : ℝ => z_fn (0, t • w)) = fun t => t * ((-gy.2) * w.1 + gy.1 * w.2) := by
        funext t; simp [z_fn]; ring
      rw [h]; simpa using (hasDerivAt_id' (0 : ℝ)).mul_const ((-gy.2) * w.1 + gy.1 * w.2)
    have hd_both : HasDerivAt (fun t : ℝ => F_s (0, t • w))
        ((fderiv ℝ F_s (0, 0) ∘L ContinuousLinearMap.inr ℝ (ℝ × Plane) Plane) w) 0 :=
      hF_slice.comp_hasDerivAt_of_eq (f := fun t : ℝ => t • w) 0 hd_lin (zero_smul ℝ w).symm
    have hd_eq : HasDerivAt (fun t : ℝ => F_s (0, t • w))
        (gy.1 * w.1 + gy.2 * w.2, (-gy.2) * w.1 + gy.1 * w.2) 0 := by
      simpa [F_s, slow_new] using hd_y.prodMk hd_z
    rw [hd_both.unique hd_eq] at hw
    have hns : 0 < gy.1 ^ 2 + gy.2 ^ 2 := canon_normSq_pos hgy_ne
    have h1' : gy.1 * w.1 + gy.2 * w.2 = 0 := congrArg Prod.fst hw
    have h2' : (-gy.2) * w.1 + gy.1 * w.2 = 0 := congrArg Prod.snd hw
    have hw1 : (gy.1 ^ 2 + gy.2 ^ 2) * w.1 = 0 := by linear_combination gy.1 * h1' - gy.2 * h2'
    have hw2 : (gy.1 ^ 2 + gy.2 ^ 2) * w.2 = 0 := by linear_combination gy.2 * h1' + gy.1 * h2'
    exact Prod.ext ((mul_eq_zero.mp hw1).resolve_left hns.ne') ((mul_eq_zero.mp hw2).resolve_left hns.ne')
  obtain ⟨s_of, hs_g⟩ := implicit_near hFs_sm (by change slow_new (0, (0, 0)) - (0, 0) = 0; rw [hslow_0_mk, sub_self]) hFs_inv
  have hs0_mk : s_of (0, (0, 0)) = (0, 0) := hs_g.initial
  let G_r : RawArg × ℝ → ℝ := fun q => Real.log (1 + raw.dr (q.1.1, q.2)) - q.1.2
  have hdr_sm : SmoothNear raw.dr 0 :=
    hf.data.smooth.mono fun pt hp => (hp.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hGr_sm : SmoothNear G_r (0, 0) := by
    have hc_t : Continuous (fun q : RawArg × ℝ => (q.1.1, q.2)) := by fun_prop
    have ht : Tendsto (fun q : RawArg × ℝ => (q.1.1, q.2)) (𝓝 (0, 0)) (𝓝 0) := hc_t.tendsto (0, 0)
    have hpos : ∀ᶠ q : RawArg × ℝ in 𝓝 (0, 0), 1 + raw.dr (q.1.1, q.2) ≠ 0 := by
      have hc : ContinuousAt (fun q : RawArg × ℝ => 1 + raw.dr (q.1.1, q.2)) (0, 0) :=
        continuousAt_const.add (hdr_sm.atBase.continuousAt.comp_of_eq hc_t.continuousAt rfl)
      exact hc.eventually_ne (by change 1 + raw.dr ((0, 0), 0) ≠ 0; rw [hdr0_eq]; norm_num)
    filter_upwards [ht.eventually hdr_sm, hpos] with q hq hp
    exact ((contDiffAt_const.add (hq.comp q (contDiffAt_fst.fst.prodMk contDiffAt_snd))).log hp).sub contDiffAt_fst.snd
  have hGr_d : HasDerivAt (fun r => G_r (0, r)) drr₀ 0 := by
    have hd_dr : HasDerivAt (fun r => raw.dr (0, r)) drr₀ 0 :=
      (hdr_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ × Plane)).prodMk (hasDerivAt_id' 0))
    have hlog := (hd_dr.const_add (1 : ℝ)).log (by change 1 + raw.dr ((0, 0), 0) ≠ 0; rw [hdr0_eq]; norm_num)
    have he : drr₀ / (1 + raw.dr (0, 0)) = drr₀ := by
      change drr₀ / (1 + raw.dr ((0, 0), 0)) = drr₀; rw [hdr0_eq]; ring
    rw [he] at hlog
    exact hlog.sub_const (0 : ℝ)
  obtain ⟨r_of, hr_g⟩ := implicit_scalar hGr_sm
    (by change Real.log (1 + raw.dr ((0, 0), 0)) - 0 = 0; rw [hdr0_eq]; simp) hGr_d hdrr₀
  have hr0_mk : r_of ((0, (0, 0)), 0) = 0 := hr_g.initial
  let chart_new : Chart := {
    test := chart.test
    fast := fun arg => Real.log (1 + raw.dr ((arg.1, arg.2.2), raw.coord arg.2.1))
    slow := slow_new
    embed := fun arg =>
      let s := s_of (arg.1, arg.2.2)
      let r := r_of ((arg.1, s), arg.2.1)
      (raw.fromCoord r, s)
  }
  let raw_new : Raw := {
    coord := raw.coord
    fromCoord := raw.fromCoord
    slowInverse := s_of
    disp := raw.disp
    integral := raw.integral
  }
  let D_sh : Sect × ℝ → ℝ := fun q =>
    let μ := q.1.2.2
    let s := s_of (μ, (q.2, q.1.2.1))
    raw.disp ((μ, s), r_of ((μ, s), q.1.1))
  have hs_c0 : Continuous (fun q : Sect × ℝ => (q.1.2.2, (q.2, q.1.2.1))) := by fun_prop
  have hs_t0 : Tendsto (fun q : Sect × ℝ => (q.1.2.2, (q.2, q.1.2.1))) (𝓝 (0, 0)) (𝓝 (0 : ℝ × Plane)) :=
    hs_c0.tendsto (0, 0)
  have hr_arg_c0 : ContinuousAt (fun q : Sect × ℝ => ((q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))), q.1.1)) (0, 0) :=
    ((continuous_fst.snd.snd.continuousAt).prodMk
      (hs_g.smooth.atBase.continuousAt.comp_of_eq hs_c0.continuousAt rfl)).prodMk
      continuous_fst.fst.continuousAt
  have hr_arg_t0 : Tendsto (fun q : Sect × ℝ => ((q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))), q.1.1))
      (𝓝 (0, 0)) (𝓝 (0 : RawArg)) :=
    hr_arg_c0.tendsto.trans (by change 𝓝 ((0, s_of (0, (0, 0))), 0) ≤ _; rw [hs0_mk]; rfl)
  have hDsh_sm : SmoothNear D_sh (0, 0) := by
    have hpt_sm : SmoothNear (fun q : Sect × ℝ =>
        ((q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))),
          r_of ((q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))), q.1.1))) (0, 0) := by
      filter_upwards [hs_t0.eventually hs_g.smooth, hr_arg_t0.eventually hr_g.smooth] with q hqs hqr
      have hs' : ContDiffAt ℝ ∞ (fun q' : Sect × ℝ => s_of (q'.1.2.2, (q'.2, q'.1.2.1))) q :=
        hqs.comp q (contDiffAt_fst.snd.snd.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd.fst))
      have harg' : ContDiffAt ℝ ∞ (fun q' : Sect × ℝ =>
          ((q'.1.2.2, s_of (q'.1.2.2, (q'.2, q'.1.2.1))), q'.1.1)) q :=
        (contDiffAt_fst.snd.snd.prodMk hs').prodMk contDiffAt_fst.fst
      exact (contDiffAt_fst.snd.snd.prodMk hs').prodMk (hqr.comp q harg')
    exact SmoothNear.comp (fn := fun q : Sect × ℝ =>
        ((q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))),
          r_of ((q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))), q.1.1)))
      (by change SmoothNear raw.disp ((0, s_of (0, (0, 0))), r_of ((0, s_of (0, (0, 0))), 0))
          rw [hs0_mk, hr0_mk]; exact hf.data.smooth) hpt_sm
  have hDsh_y_eq : ∀ᶠ q : Sect × ℝ in 𝓝 (0, 0),
      q.1.1 = 0 → D_sh q = drr₀⁻¹ * q.2 := by
    have hms_c : ContinuousAt (fun q : Sect × ℝ => (q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1)))) (0, 0) :=
      hr_arg_c0.fst
    have hms_t : Tendsto (fun q : Sect × ℝ => (q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1)))) (𝓝 (0, 0)) (𝓝 0) :=
      hr_arg_t0.fst_nhds
    have hrf_pair_t : Tendsto (fun q : Sect × ℝ =>
        (((q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))), (0 : ℝ)),
          r_fold (q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have hc : ContinuousAt (fun q : Sect × ℝ =>
          (((q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))), (0 : ℝ)),
            r_fold (q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))))) (0, 0) :=
        (hms_c.prodMk continuousAt_const).prodMk
          (hrf_g.smooth.atBase.continuousAt.comp_of_eq hms_c (by change (0, s_of (0, (0, 0))) = 0; rw [hs0_mk]; rfl))
      exact hc.tendsto.trans (by
        change 𝓝 (((0, s_of (0, (0, 0))), 0), r_fold (0, s_of (0, (0, 0)))) ≤ _
        rw [hs0_mk, hrf0_mk]; rfl)
    filter_upwards [hs_t0.eventually hs_g.solves, hms_t.eventually hrf_g.solves,
      hrf_pair_t.eventually hr_g.unique] with q hqs hqrf hqru hx0
    have hy_eq : y_fn (q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))) = q.2 :=
      congrArg Prod.fst (sub_eq_zero.mp hqs)
    have hr0_eq : r_of ((q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))), 0) =
        r_fold (q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))) :=
      hqru.mp (by simp [G_r, hqrf])
    change raw.disp ((q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))),
      r_of ((q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))), q.1.1)) = drr₀⁻¹ * q.2
    rw [hx0, hr0_eq]
    have : drr₀ * raw.disp ((q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1))),
        r_fold (q.1.2.2, s_of (q.1.2.2, (q.2, q.1.2.1)))) = q.2 := hy_eq
    field_simp [hdrr₀]; linarith only [this]
  have hDsh_dy : HasDerivAt (fun y : ℝ => D_sh (0, y)) drr₀⁻¹ 0 := by
    have hline : Tendsto (fun y : ℝ => ((0 : Sect), y)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have hev : (fun y : ℝ => D_sh (0, y)) =ᶠ[𝓝 0] fun y => drr₀⁻¹ * y := by
      filter_upwards [hline.eventually hDsh_y_eq] with y hy
      exact hy rfl
    simpa using ((hasDerivAt_id' 0).const_mul drr₀⁻¹).congr_of_eventuallyEq hev
  obtain ⟨m, hm_g⟩ := implicit_scalar hDsh_sm
    (by change raw.disp ((0, s_of (0, (0, 0))), r_of ((0, s_of (0, (0, 0))), 0)) = 0
        rw [hs0_mk, hr0_mk]; exact hdisp0_eq) hDsh_dy (inv_ne_zero hdrr₀)
  have hm0_0 : m 0 = 0 := hm_g.initial
  have hfrom_props : ∀ᶠ r in 𝓝 (0 : ℝ), raw.coord (raw.fromCoord r) = r ∧ chart.test (raw.fromCoord r) = 0 := by
    have hlbl_sm : SmoothNear (raw.label chart) 0 := hf.data.smoothLabel
    have hreg0 : deriv (fun x => raw.label chart (line 0 x)) 0 ≠ 0 :=
      hf.data.regularLabel.self_of_nhds
    let L0 : ℝ × ℝ → ℝ := fun qr => raw.label chart (line 0 qr.2) - qr.1
    have hL0_sm : SmoothNear L0 (0, 0) := by
      have ht : Tendsto (fun qr : ℝ × ℝ => line 0 qr.2) (𝓝 (0, 0)) (𝓝 0) :=
        (continuous_const.prodMk (continuous_snd.prodMk continuous_const)).tendsto (0, 0)
      filter_upwards [ht.eventually hlbl_sm] with qr hqr
      exact (hqr.comp (g := raw.label chart) qr (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_const))).sub contDiffAt_fst
    have hL0_d : HasDerivAt (fun x => L0 (0, x)) (deriv (fun x => raw.label chart (line 0 x)) 0) 0 :=
      (((hlbl_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const 0 _).prodMk ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 _))) rfl).differentiableAt.hasDerivAt).sub_const 0
    have hl0 : raw.label chart 0 = 0 := congrArg Prod.snd hf.data.pointZero
    obtain ⟨x0, hx0⟩ := implicit_scalar hL0_sm (by change raw.label chart 0 - 0 = 0; rw [hl0, sub_zero]) hL0_d hreg0
    have hx0_t : Tendsto (fun r => line 0 (x0 r)) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun r => line 0 (x0 r)) 0 :=
        continuousAt_const.prodMk (hx0.smooth.atBase.continuousAt.prodMk continuousAt_const)
      exact hc.tendsto.trans (by simp [hx0.initial, line])
    filter_upwards [hx0.solves, hx0_t.eventually hf.data.undo, hx0_t.eventually hf.data.coordinates.onCut]
      with r hr hu hc
    have hlbl_r : raw.label chart (line 0 (x0 r)) = r := sub_eq_zero.mp hr
    have hrec_r : raw.fromCoord r = (chart.embed (line 0 (x0 r))).1 := by
      have h1 := hu.1; rw [hlbl_r] at h1; exact h1
    exact ⟨by rw [hrec_r]; exact hlbl_r, by rw [hrec_r]; exact hc⟩
  have hfast_new : FastData cyc chart_new raw_new := by
    have hr0_from : raw.fromCoord 0 = cyc.orbit 0 := by
      simpa only [hf.data.origin] using hf.data.recovers.self_of_nhds hf.data.coordinates.cut.2.1
    have hsc_new : SectionChart cyc chart_new := by
      have hs_c : Continuous (fun arg : ℝ × Sect => (arg.1, arg.2.2)) := by fun_prop
      have hs_t : Tendsto (fun arg : ℝ × Sect => (arg.1, arg.2.2)) (𝓝 0) (𝓝 0) := hs_c.tendsto 0
      have hr_c : ContinuousAt (fun arg : ℝ × Sect => ((arg.1, s_of (arg.1, arg.2.2)), arg.2.1)) 0 :=
        (continuous_fst.continuousAt.prodMk
          (hs_g.smooth.atBase.continuousAt.comp_of_eq hs_c.continuousAt rfl)).prodMk
          continuous_snd.fst.continuousAt
      have hr_t : Tendsto (fun arg : ℝ × Sect => ((arg.1, s_of (arg.1, arg.2.2)), arg.2.1))
          (𝓝 0) (𝓝 (0 : RawArg)) := hr_c.tendsto.trans (by
            change 𝓝 ((0, s_of (0, (0, 0))), 0) ≤ 𝓝 ((0, (0, 0)), 0); rw [hs0_mk])
      have hrf_c : ContinuousAt (fun arg : ℝ × Sect => r_of ((arg.1, s_of (arg.1, arg.2.2)), arg.2.1)) 0 :=
        hr_g.smooth.atBase.continuousAt.comp_of_eq hr_c (by
          change ((0, s_of (0, (0, 0))), 0) = ((0, (0, 0)), 0); rw [hs0_mk])
      have hrf_t : Tendsto (fun arg : ℝ × Sect => r_of ((arg.1, s_of (arg.1, arg.2.2)), arg.2.1))
          (𝓝 0) (𝓝 0) := hrf_c.tendsto.trans (by
            change 𝓝 (r_of ((0, s_of (0, (0, 0))), 0)) ≤ 𝓝 0; rw [hs0_mk, hr0_mk])
      refine ⟨?_, hf.data.coordinates.cut, hslow_sm, ?_, ?_, ?_, ?_, ?_⟩
      · change (raw.fromCoord (r_of ((0, s_of (0, (0, 0))), 0)), s_of (0, (0, 0))) = (cyc.orbit 0, 0)
        rw [hs0_mk, hr0_mk, hr0_from]; rfl
      · have hrc : ContinuousAt (fun arg : ℝ × State => ((arg.1, arg.2.2), raw.coord arg.2.1)) (0, cyc.ref 0) :=
          (continuousAt_fst.prodMk continuousAt_snd.snd).prodMk
            (hf.data.regular.atBase.continuousAt.comp_of_eq continuousAt_snd.fst rfl)
        have ht_r : Tendsto (fun arg : ℝ × State => ((arg.1, arg.2.2), raw.coord arg.2.1))
            (𝓝 (0, cyc.ref 0)) (𝓝 (0 : RawArg)) :=
          hrc.tendsto.trans (by simp [Cycle.ref, hf.data.origin])
        have hpos : ∀ᶠ arg : ℝ × State in 𝓝 (0, cyc.ref 0),
            1 + raw.dr ((arg.1, arg.2.2), raw.coord arg.2.1) ≠ 0 :=
          (continuousAt_const.add (hdr_sm.atBase.continuousAt.comp_of_eq hrc
            (by simp [Cycle.ref, hf.data.origin]))).eventually_ne (by simp [Cycle.ref, hf.data.origin, hdr0_eq])
        filter_upwards [ht_r.eventually hdr_sm, hpos,
          (continuous_snd.fst.tendsto ((0 : ℝ), cyc.ref 0)).eventually hf.data.regular] with arg h1 h2 h3
        exact (contDiffAt_const.add (h1.comp arg
          ((contDiffAt_fst.prodMk contDiffAt_snd.snd).prodMk (h3.comp arg contDiffAt_snd.fst)))).log h2
      · filter_upwards [hs_t.eventually hs_g.smooth, hr_t.eventually hr_g.smooth,
          hrf_t.eventually hf.data.inverse] with arg h1 h2 h3
        have hs' : ContDiffAt ℝ ∞ (fun a' : ℝ × Sect => s_of (a'.1, a'.2.2)) arg :=
          h1.comp arg (contDiffAt_fst.prodMk contDiffAt_snd.snd)
        have hr' : ContDiffAt ℝ ∞ (fun a' : ℝ × Sect => r_of ((a'.1, s_of (a'.1, a'.2.2)), a'.2.1)) arg :=
          h2.comp arg ((contDiffAt_fst.prodMk hs').prodMk contDiffAt_snd.fst)
        exact (h3.comp arg hr').prodMk hs'
      · exact (hrf_t.eventually hfrom_props).mono fun _ h => h.2
      · filter_upwards [hs_t.eventually hs_g.solves, hr_t.eventually hr_g.solves,
          hrf_t.eventually hfrom_props] with arg hs hr hc
        apply Prod.ext
        · change Real.log (1 + raw.dr ((arg.1, s_of (arg.1, arg.2.2)),
            raw.coord (raw.fromCoord (r_of ((arg.1, s_of (arg.1, arg.2.2)), arg.2.1))))) = arg.2.1
          rw [hc.1]; exact sub_eq_zero.mp hr
        · exact sub_eq_zero.mp hs
      · have hs_cs : Continuous (fun arg : ℝ × State => (arg.1, arg.2.2)) := by fun_prop
        have hst_c : ContinuousAt (fun arg : ℝ × State => ((arg.1, slow_new (arg.1, arg.2.2)), arg.2.2))
            (0, cyc.ref 0) :=
          (continuousAt_fst.prodMk (hslow_sm.atBase.continuousAt.comp_of_eq hs_cs.continuousAt rfl)).prodMk
            continuousAt_snd.snd
        have hst_t : Tendsto (fun arg : ℝ × State => ((arg.1, slow_new (arg.1, arg.2.2)), arg.2.2))
            (𝓝 (0, cyc.ref 0)) (𝓝 (0, 0)) :=
          hst_c.tendsto.trans (by
            change 𝓝 ((0, slow_new (0, (0, 0))), (0, 0)) ≤ _
            rw [hslow_0_mk]; rfl)
        have hc1 : ContinuousAt (fun arg : ℝ × State => raw.coord arg.2.1) (0, cyc.ref 0) :=
          hf.data.regular.atBase.continuousAt.comp_of_eq continuousAt_snd.fst rfl
        have hc2 : ContinuousAt (fun arg : ℝ × State =>
            raw.dr ((arg.1, arg.2.2), raw.coord arg.2.1)) (0, cyc.ref 0) :=
          hdr_sm.atBase.continuousAt.comp_of_eq (hs_cs.continuousAt.prodMk hc1)
            (by simp [Cycle.ref, hf.data.origin])
        have hc3 : ContinuousAt (fun arg : ℝ × State =>
            Real.log (1 + raw.dr ((arg.1, arg.2.2), raw.coord arg.2.1))) (0, cyc.ref 0) :=
          (continuousAt_const.add hc2).log (by simp [Cycle.ref, hf.data.origin, hdr0_eq])
        have hrt_t : Tendsto (fun arg : ℝ × State =>
            (((arg.1, arg.2.2), Real.log (1 + raw.dr ((arg.1, arg.2.2), raw.coord arg.2.1))),
              raw.coord arg.2.1)) (𝓝 (0, cyc.ref 0)) (𝓝 (0, 0)) :=
          ((hs_cs.continuousAt.prodMk hc3).prodMk hc1).tendsto.trans
            (by simp [Cycle.ref, hf.data.origin, hdr0_eq])
        filter_upwards [hst_t.eventually hs_g.unique, hrt_t.eventually hr_g.unique,
          (continuous_snd.fst.tendsto ((0 : ℝ), cyc.ref 0)).eventually hf.data.recovers] with arg hsu hru hrec hcut
        have hs_eq : s_of (arg.1, slow_new (arg.1, arg.2.2)) = arg.2.2 := hsu.mp (by simp [F_s])
        have hr_eq : r_of ((arg.1, arg.2.2), Real.log (1 + raw.dr ((arg.1, arg.2.2), raw.coord arg.2.1))) =
            raw.coord arg.2.1 := hru.mp (by simp [G_r])
        apply Prod.ext
        · change raw.fromCoord (r_of ((arg.1, s_of (arg.1, slow_new (arg.1, arg.2.2))),
            Real.log (1 + raw.dr ((arg.1, arg.2.2), raw.coord arg.2.1)))) = arg.2.1
          rw [hs_eq, hr_eq]; exact hrec hcut
        · exact hs_eq
    refine ⟨hsc_new, hf.data.origin, hf.data.regular, hf.data.inverse, hf.data.recovers, ?_, hf.data.smooth, ?_⟩
    · have hst_c : ContinuousAt (fun arg : ℝ × Plane => ((arg.1, slow_new arg), arg.2)) 0 :=
        (continuousAt_fst.prodMk hslow_sm.atBase.continuousAt).prodMk continuousAt_snd
      have hst_t : Tendsto (fun arg : ℝ × Plane => ((arg.1, slow_new arg), arg.2)) (𝓝 0) (𝓝 (0, 0)) :=
        hst_c.tendsto.trans (by
          change 𝓝 ((0, slow_new (0, (0, 0))), (0, 0)) ≤ _
          rw [hslow_0_mk]; rfl)
      filter_upwards [hst_t.eventually hs_g.unique] with arg hsu
      exact hsu.mp (by simp [F_s])
    · have hc_emb : ContinuousAt (fun pair : LayerArg × ℝ => (pair.1.1, chart_new.embed pair.1)) (0, cyc.period) :=
        continuous_fst.fst.continuousAt.prodMk
          (hsc_new.embed.atBase.continuousAt.comp_of_eq continuous_fst.continuousAt rfl)
      have hemb_new_t : Tendsto (fun pair : LayerArg × ℝ => (pair.1.1, chart_new.embed pair.1))
          (𝓝 (0, cyc.period)) (𝓝 ((0 : ℝ), cyc.ref 0)) :=
        hc_emb.tendsto.trans (by simp [hsc_new.through])
      have hc_read : ContinuousAt (fun pair : LayerArg × ℝ => chart.read (pair.1.1, chart_new.embed pair.1))
          (0, cyc.period) :=
        hf.data.coordinates.smoothRead.atBase.continuousAt.comp_of_eq hc_emb (by simp [hsc_new.through])
      have harg_old_t : Tendsto (fun pair : LayerArg × ℝ =>
          ((pair.1.1, chart.read (pair.1.1, chart_new.embed pair.1)), pair.2))
          (𝓝 (0, cyc.period)) (𝓝 ((0 : LayerArg), cyc.period)) :=
        ((continuous_fst.fst.continuousAt.prodMk hc_read).prodMk continuous_snd.continuousAt).tendsto.trans
          (by simp [hsc_new.through, hf.data.coordinates.read_zero])
      filter_upwards [hemb_new_t.eventually hf.data.coordinates.right,
        (continuous_fst.tendsto ((0 : LayerArg), cyc.period)).eventually hsc_new.onCut,
        harg_old_t.eventually hf.data.observed] with pair hr_old hc_new hobs_old path hpath hcut
      let arg_old : LayerArg := (pair.1.1, chart.read (pair.1.1, chart_new.embed pair.1))
      have hemb_eq : chart.embed arg_old = chart_new.embed pair.1 := hr_old hc_new
      have hpt_eq : raw.point chart arg_old = raw_new.point chart_new pair.1 := by
        simp only [Raw.point, Raw.label, raw_new, hemb_eq]; rfl
      have h1 := hobs_old path (by rwa [hemb_eq]) hcut
      rwa [hpt_eq, hemb_eq] at h1
  have hcoord_from : ∀ᶠ r in 𝓝 (0 : ℝ), raw.coord (raw.fromCoord r) = r := hfrom_props.mono fun _ h => h.1
  have hm_sm : SmoothNear m 0 := hm_g.smooth
  have hm_rim : ∀ᶠ args in 𝓝 (0 : Plane), m (0, args) = 0 ∧ fderiv ℝ m (0, args) (axis 1) = 0 := by
    have hpt_c : Continuous (fun zμ : Plane => (((0 : ℝ), zμ), (0 : ℝ))) := by fun_prop
    have hpt_t : Tendsto (fun zμ : Plane => (((0 : ℝ), zμ), (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) := hpt_c.tendsto 0
    have hdy_0 : fderiv ℝ D_sh (0, 0) (0, 1) = drr₀⁻¹ :=
      ((hDsh_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) (0 : Sect)).prodMk (hasDerivAt_id' 0))).unique hDsh_dy
    have hdy_cont : ContinuousAt (fun zμ : Plane => fderiv ℝ D_sh ((0, zμ), (0 : ℝ)) (0, 1)) 0 :=
      (((hDsh_sm.atBase.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).comp_of_eq
        hpt_c.continuousAt rfl)
    have hdy_ne : ∀ᶠ zμ : Plane in 𝓝 0, fderiv ℝ D_sh ((0, zμ), (0 : ℝ)) (0, 1) ≠ 0 :=
      hdy_cont.eventually_ne (by
        change fderiv ℝ D_sh (0, 0) (0, 1) ≠ 0; rw [hdy_0]; exact inv_ne_zero hdrr₀)
    have hst_c : ContinuousAt (fun zμ : Plane => ((zμ.2, s_of (zμ.2, (0, zμ.1))), (0 : ℝ))) 0 :=
      (continuous_snd.continuousAt.prodMk
        (hs_g.smooth.atBase.continuousAt.comp_of_eq
          (continuous_snd.continuousAt.prodMk (continuousAt_const.prodMk continuous_fst.continuousAt))
          (by simp))).prodMk continuousAt_const
    have hst_t : Tendsto (fun zμ : Plane => ((zμ.2, s_of (zμ.2, (0, zμ.1))), (0 : ℝ))) (𝓝 0) (𝓝 (0 : RawArg)) :=
      hst_c.tendsto.trans (by change 𝓝 ((0, s_of (0, (0, 0))), 0) ≤ 𝓝 ((0, (0, 0)), 0); rw [hs0_mk])
    have hpos_dr_ev : ∀ᶠ q : RawArg in 𝓝 (0 : RawArg), 0 < 1 + raw.dr (q.1, r_of q) := by
      have hc : ContinuousAt (fun q : RawArg => 1 + raw.dr (q.1, r_of q)) 0 :=
        continuousAt_const.add (hdr_sm.atBase.continuousAt.comp_of_eq
          (continuousAt_fst.prodMk hr_g.smooth.atBase.continuousAt) (by
            change ((0, (0, 0)), r_of ((0, (0, 0)), 0)) = 0; rw [hr0_mk]; rfl))
      exact continuousAt_const.eventually_lt hc (by
        change 0 < 1 + raw.dr ((0, (0, 0)), r_of ((0, (0, 0)), 0)); rw [hr0_mk]; exact by
          change 0 < 1 + raw.dr ((0, 0), 0); rw [hdr0_eq]; norm_num)
    have hrf_disp_t : Tendsto (fun zμ : Plane => ((zμ.2, s_of (zμ.2, (0, zμ.1))),
        r_of ((zμ.2, s_of (zμ.2, (0, zμ.1))), 0))) (𝓝 0) (𝓝 (0 : RawArg)) := by
      have hc : ContinuousAt (fun q : RawArg => (q.1, r_of q)) 0 :=
        continuousAt_fst.prodMk hr_g.smooth.atBase.continuousAt
      exact (hc.tendsto.comp hst_t).trans (by
        change 𝓝 ((0, (0, 0)), r_of ((0, (0, 0)), 0)) ≤ 𝓝 ((0, (0, 0)), 0); rw [hr0_mk])
    filter_upwards [hpt_t.eventually hDsh_y_eq, hpt_t.eventually hm_g.unique,
      ((continuous_const.prodMk continuous_id).tendsto (0 : Plane)).eventually hm_sm,
      ((continuous_const.prodMk continuous_id).tendsto (0 : Plane)).eventually hm_g.solves.eventually_nhds,
      hpt_t.eventually hDsh_sm, hdy_ne, hst_t.eventually hr_g.smooth,
      hst_t.eventually hr_g.solves, hst_t.eventually hpos_dr_ev,
      hrf_disp_t.eventually hf.data.smooth] with
        zμ hDy hmu hm_cd hsol_ev hDsh_cd hdy_ne' hr_sm' hr_sol hpos_dr hdisp_cd
    have hm0 : m (0, zμ) = 0 := hmu.mp (by rw [hDy rfl, mul_zero])
    refine ⟨hm0, ?_⟩
    have hsol_x : ∀ᶠ x : ℝ in 𝓝 0, D_sh ((x, zμ), m (x, zμ)) = 0 :=
      ((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually hsol_ev
    have hdx_D : fderiv ℝ D_sh ((0, zμ), 0) (axis 1, 0) = 0 := by
      have hd_r : HasDerivAt (fun x : ℝ => r_of ((zμ.2, s_of (zμ.2, (0, zμ.1))), x))
          (deriv (fun x : ℝ => r_of ((zμ.2, s_of (zμ.2, (0, zμ.1))), x)) 0) 0 :=
        ((hr_sm'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const (0 : ℝ) _).prodMk (hasDerivAt_id' 0))).differentiableAt.hasDerivAt
      have hdr_0 : raw.dr ((zμ.2, s_of (zμ.2, (0, zμ.1))), r_of ((zμ.2, s_of (zμ.2, (0, zμ.1))), 0)) = 0 := by
        have hlog : Real.log (1 + raw.dr ((zμ.2, s_of (zμ.2, (0, zμ.1))),
            r_of ((zμ.2, s_of (zμ.2, (0, zμ.1))), 0))) = 0 := sub_eq_zero.mp hr_sol
        have h1 := Real.exp_log hpos_dr
        rw [hlog, Real.exp_zero] at h1; linarith only [h1]
      have h1 : HasDerivAt (fun x : ℝ => D_sh ((x, zμ), 0)) (fderiv ℝ D_sh ((0, zμ), 0) (axis 1, 0)) 0 :=
        (hDsh_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (((x : ℝ), zμ), (0 : ℝ))) 0
          (((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) zμ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
      have h2 : HasDerivAt (fun x : ℝ => D_sh ((x, zμ), 0)) 0 0 := by
        have hcomp := (hdisp_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const (0 : ℝ) (zμ.2, s_of (zμ.2, (0, zμ.1)))).prodMk hd_r)
        have hev : fderiv ℝ raw.disp ((zμ.2, s_of (zμ.2, (0, zμ.1))), r_of ((zμ.2, s_of (zμ.2, (0, zμ.1))), 0))
            (0, deriv (fun x : ℝ => r_of ((zμ.2, s_of (zμ.2, (0, zμ.1))), x)) 0) = 0 := by
          have hs : ((0 : ℝ × Plane), deriv (fun x : ℝ => r_of ((zμ.2, s_of (zμ.2, (0, zμ.1))), x)) 0) =
              deriv (fun x : ℝ => r_of ((zμ.2, s_of (zμ.2, (0, zμ.1))), x)) 0 • ((0 : ℝ × Plane), (1 : ℝ)) := by
            ext <;> simp
          rw [hs, map_smul, show fderiv ℝ raw.disp _ (0, 1) = raw.dr _ from rfl, hdr_0, smul_zero]
        rwa [hev] at hcomp
      exact h1.unique h2
    have hd_all : fderiv ℝ D_sh ((0, zμ), 0) (axis 1, 0) +
        fderiv ℝ D_sh ((0, zμ), 0) (0, 1) * fderiv ℝ m (0, zμ) (axis 1) = 0 := by
      have hm_d : HasDerivAt (fun x : ℝ => m (x, zμ)) (fderiv ℝ m (0, zμ) (axis 1)) 0 :=
        (hm_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) zμ))
      have h1 := (hDsh_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) zμ)).prodMk hm_d) (by simp [hm0])
      have hv_sp : (((1 : ℝ), (0 : Plane)), fderiv ℝ m (0, zμ) (axis 1)) =
          (axis 1, (0 : ℝ)) + fderiv ℝ m (0, zμ) (axis 1) • ((0 : Sect), (1 : ℝ)) := by
        ext <;> simp [axis]
      rw [hv_sp, map_add, map_smul, smul_eq_mul] at h1
      have hsum : fderiv ℝ D_sh ((0, zμ), 0) (axis 1, 0) +
          fderiv ℝ m (0, zμ) (axis 1) * fderiv ℝ D_sh ((0, zμ), 0) (0, 1) = 0 :=
        h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hsol_x)
      linarith only [hsum]
    rw [hdx_D, zero_add] at hd_all
    exact (mul_eq_zero.mp hd_all).resolve_left hdy_ne'
  have hm_curv : HasDerivAt (deriv (fun xx => m (axis xx))) (-1) 0 := by
    let mx : ℝ → ℝ := fun x => m (axis x)
    let rx : ℝ → ℝ := fun x => r_of ((0, s_of (0, (mx x, 0))), x)
    have hmx_0 : mx 0 = 0 := hm_rim.self_of_nhds.1
    have hmx_d0 : HasDerivAt mx 0 0 := by
      have h := (hm_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := axis) 0
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : Plane)))
      have he : fderiv ℝ m 0 (axis 1) = 0 := hm_rim.self_of_nhds.2
      exact he ▸ h
    have hmx_c : ContinuousAt (fun x : ℝ => ((0 : ℝ), s_of (0, (mx x, 0)))) 0 :=
      continuousAt_const.prodMk
        (hs_g.smooth.atBase.continuousAt.comp_of_eq
          (continuousAt_const.prodMk (hmx_d0.continuousAt.prodMk continuousAt_const))
          (by change ((0 : ℝ), (mx 0, (0 : ℝ))) = (0, (0, 0)); rw [hmx_0]))
    have hmx_t : Tendsto (fun x : ℝ => ((0 : ℝ), s_of (0, (mx x, 0)))) (𝓝 0) (𝓝 (0 : ℝ × Plane)) := by
      have he : ((0 : ℝ), s_of (0, (mx 0, 0))) = (0 : ℝ × Plane) := by rw [hmx_0, hs0_mk]; rfl
      exact hmx_c.tendsto.trans (by rw [he])
    have hrx_arg_t : Tendsto (fun x : ℝ => (((0 : ℝ), s_of (0, (mx x, 0))), x)) (𝓝 0) (𝓝 (0 : RawArg)) :=
      (hmx_c.prodMk continuousAt_id).tendsto.trans (by
        have he : (((0 : ℝ), s_of (0, (mx 0, 0))), (0 : ℝ)) = (0 : RawArg) := by rw [hmx_0, hs0_mk]; rfl
        change 𝓝 (((0 : ℝ), s_of (0, (mx 0, 0))), (0 : ℝ)) ≤ 𝓝 (0 : RawArg); rw [he])
    have hlog_x : ∀ᶠ x : ℝ in 𝓝 0,
        Real.log (1 + raw.dr ((0, s_of (0, (mx x, 0))), rx x)) = x := by
      filter_upwards [hrx_arg_t.eventually hr_g.solves] with x hx
      exact sub_eq_zero.mp hx
    have hsol_x : ∀ᶠ x : ℝ in 𝓝 0, D_sh (axis x, mx x) = 0 := by
      have ht : Tendsto axis (𝓝 0) (𝓝 (0 : Sect)) := (continuous_id.prodMk continuous_const).tendsto 0
      exact ht.eventually hm_g.solves
    have hmx_cd0 : ContDiffAt ℝ ∞ mx 0 :=
      hm_sm.atBase.comp (f := axis) 0 (contDiffAt_id.prodMk contDiffAt_const)
    have hs_mx_cd0 : ContDiffAt ℝ ∞ (fun x : ℝ => s_of (0, (mx x, 0))) 0 := by
      have hs0_cd : ContDiffAt ℝ ∞ s_of ((0 : ℝ), (mx 0, (0 : ℝ))) := by
        rw [hmx_0]; exact hs_g.smooth.atBase
      exact hs0_cd.comp (f := fun x : ℝ => ((0 : ℝ), (mx x, (0 : ℝ)))) 0
        (contDiffAt_const.prodMk (hmx_cd0.prodMk contDiffAt_const))
    have hrx_sm0 : ContDiffAt ℝ ∞ rx 0 := by
      have hr0_cd : ContDiffAt ℝ ∞ r_of (((0 : ℝ), s_of (0, (mx 0, 0))), (0 : ℝ)) := by
        rw [hmx_0, hs0_mk]; exact hr_g.smooth.atBase
      exact hr0_cd.comp (f := fun x : ℝ => (((0 : ℝ), s_of (0, (mx x, 0))), x)) 0
        ((contDiffAt_const.prodMk hs_mx_cd0).prodMk contDiffAt_id)
    have hrx_0 : rx 0 = 0 := by
      change r_of ((0, s_of (0, (mx 0, 0))), 0) = 0; rw [hmx_0, hs0_mk, hr0_mk]
    have hrx_d0 : HasDerivAt rx drr₀⁻¹ 0 := by
      have hd_rx : HasDerivAt rx (deriv rx 0) 0 := (hrx_sm0.differentiableAt (by simp)).hasDerivAt
      have hd_s : HasDerivAt (fun x : ℝ => s_of (0, (mx x, 0))) 0 0 := by
        have hc := (hs_g.smooth.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hmx_d0.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
          (by rw [hmx_0]; rfl)
        exact (map_zero (fderiv ℝ s_of (0, (0, 0)))) ▸ hc
      have hd_dr : HasDerivAt (fun x : ℝ => raw.dr ((0, s_of (0, (mx x, 0))), rx x))
          (drr₀ * deriv rx 0) 0 := by
        have h := (hdr_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
          (((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hd_s).prodMk hd_rx) (by
            change ((0, (0, 0)), 0) = ((0, s_of (0, (mx 0, 0))), rx 0); rw [hmx_0, hs0_mk, hrx_0])
        have hev : fderiv ℝ raw.dr 0 (((0 : ℝ), (0 : Plane)), deriv rx 0) = drr₀ * deriv rx 0 := by
          have hs : (((0 : ℝ), (0 : Plane)), deriv rx 0) = deriv rx 0 • ((0 : ℝ × Plane), (1 : ℝ)) := by
            ext <;> simp
          rw [hs, map_smul, smul_eq_mul, mul_comm]
        rwa [hev] at h
      have hlog_d := (hd_dr.const_add (1 : ℝ)).log (by
        change 1 + raw.dr ((0, s_of (0, (mx 0, 0))), rx 0) ≠ 0
        rw [hmx_0, hs0_mk, hrx_0]; change 1 + raw.dr ((0, 0), 0) ≠ 0; rw [hdr0_eq]; norm_num)
      have h1 : drr₀ * deriv rx 0 / (1 + raw.dr ((0, s_of (0, (mx 0, 0))), rx 0)) = 1 :=
        hlog_d.unique ((hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq hlog_x)
      have h0dr : raw.dr ((0, s_of (0, (mx 0, 0))), rx 0) = 0 := by
        rw [hmx_0, hs0_mk, hrx_0]; exact hdr0_eq
      rw [h0dr, add_zero, div_one] at h1
      have hder : deriv rx 0 = drr₀⁻¹ := by field_simp [hdrr₀] at h1 ⊢; linarith only [h1]
      rwa [hder] at hd_rx
    let g_x : ℝ → ℝ := fun x => fderiv ℝ D_sh (axis x, mx x) (axis 1, 0)
    let g_y : ℝ → ℝ := fun x => fderiv ℝ D_sh (axis x, mx x) (0, 1)
    have hax_mx_c : ContinuousAt (fun x : ℝ => (axis x, mx x)) 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.prodMk hmx_d0.continuousAt
    have hax_mx_t : Tendsto (fun x : ℝ => (axis x, mx x)) (𝓝 0) (𝓝 (0, 0)) :=
      hax_mx_c.tendsto.trans (by
        have he : (axis 0, mx 0) = ((0 : Sect), (0 : ℝ)) := by rw [hmx_0]; rfl
        rw [he])
    have hg_y_0 : g_y 0 = drr₀⁻¹ := by
      have he : (axis 0, mx 0) = ((0 : Sect), (0 : ℝ)) := by rw [hmx_0]; rfl
      change fderiv ℝ D_sh (axis 0, mx 0) (0, 1) = drr₀⁻¹
      rw [he]
      exact ((hDsh_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) (0 : Sect)).prodMk (hasDerivAt_id' 0))).unique hDsh_dy
    have hmx_deriv_eq : (fun x => deriv mx x) =ᶠ[𝓝 0] fun x => -g_x x / g_y x := by
      have hgy_ne : ∀ᶠ x : ℝ in 𝓝 0, g_y x ≠ 0 :=
        (((hDsh_sm.atBase.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).comp_of_eq
          hax_mx_c (by rw [hmx_0]; rfl)).eventually_ne
          (by change g_y 0 ≠ 0; rw [hg_y_0]; exact inv_ne_zero hdrr₀)
      filter_upwards [hax_mx_t.eventually hDsh_sm,
        ((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually hm_sm,
        hsol_x.eventually_nhds, hgy_ne] with x hDcd hmcd hsx hgyne
      have hd_m : HasDerivAt mx (deriv mx x) x :=
        ((hmcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := axis) x
          ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0 : Plane)))).differentiableAt.hasDerivAt
      have hd_comp := (hDcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ => (axis t, mx t)) x
        (((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0 : Plane))).prodMk hd_m)
      have hv_sp : (((1 : ℝ), (0 : Plane)), deriv mx x) = (axis 1, (0 : ℝ)) + deriv mx x • ((0 : Sect), (1 : ℝ)) := by
        ext <;> simp [axis]
      have hsum : g_x x + deriv mx x * g_y x = 0 := by
        rw [hv_sp, map_add, map_smul, smul_eq_mul] at hd_comp
        exact hd_comp.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hsx)
      field_simp [hgyne]; linarith only [hsum]
    have hg_x_d0 : HasDerivAt g_x drr₀⁻¹ 0 := by
      have hpos_x : ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + raw.dr ((0, s_of (0, (mx x, 0))), rx x) := by
        have hc : ContinuousAt (fun x : ℝ => 1 + raw.dr ((0, s_of (0, (mx x, 0))), rx x)) 0 :=
          continuousAt_const.add (hdr_sm.atBase.continuousAt.comp_of_eq
            (hmx_c.prodMk hrx_d0.continuousAt) (by
              change ((0, s_of (0, (mx 0, 0))), rx 0) = ((0, (0, 0)), 0); rw [hmx_0, hs0_mk, hrx_0]))
        exact continuousAt_const.eventually_lt hc (by
          change 0 < 1 + raw.dr ((0, s_of (0, (mx 0, 0))), rx 0)
          rw [hmx_0, hs0_mk, hrx_0]; change 0 < 1 + raw.dr ((0, 0), 0); rw [hdr0_eq]; norm_num)
      have hdisp_pt_t : Tendsto (fun x : ℝ => ((0, s_of (0, (mx x, 0))), rx x)) (𝓝 0) (𝓝 (0 : RawArg)) :=
        (hmx_c.prodMk hrx_d0.continuousAt).tendsto.trans (by
          have he : ((0, s_of (0, (mx 0, 0))), rx 0) = (0 : RawArg) := by rw [hmx_0, hs0_mk, hrx_0]; rfl
          rw [he])
      have hg_x_eq : g_x =ᶠ[𝓝 0] fun x => (Real.exp x - 1) * deriv (fun t => r_of ((0, s_of (0, (mx x, 0))), t)) x := by
        filter_upwards [hlog_x, hpos_x, hrx_arg_t.eventually hr_g.smooth,
          hax_mx_t.eventually hDsh_sm, hdisp_pt_t.eventually hf.data.smooth] with x hlog hpos hrx_sm' hDcd hdisp_cd
        have hdr_eq : raw.dr ((0, s_of (0, (mx x, 0))), rx x) = Real.exp x - 1 := by
          have h1 := Real.exp_log hpos
          rw [hlog] at h1; linarith only [h1]
        have hd_r : HasDerivAt (fun t => r_of ((0, s_of (0, (mx x, 0))), t))
            (deriv (fun t => r_of ((0, s_of (0, (mx x, 0))), t)) x) x :=
          ((hrx_sm'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            (f := fun t : ℝ => ((0, s_of (0, (mx x, 0))), t)) x
            ((hasDerivAt_const x _).prodMk (hasDerivAt_id' x))).differentiableAt.hasDerivAt
        have h1 : HasDerivAt (fun t => D_sh (axis t, mx x)) (g_x x) x :=
          (hDcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            (f := fun t : ℝ => (axis t, mx x)) x
            (((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0 : Plane))).prodMk (hasDerivAt_const x (mx x)))
        have h2 : HasDerivAt (fun t => D_sh (axis t, mx x))
            (raw.dr ((0, s_of (0, (mx x, 0))), rx x) *
              deriv (fun t => r_of ((0, s_of (0, (mx x, 0))), t)) x) x := by
          have h := (hdisp_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            (f := fun t : ℝ => ((0, s_of (0, (mx x, 0))), r_of ((0, s_of (0, (mx x, 0))), t))) x
            ((hasDerivAt_const x ((0 : ℝ), s_of (0, (mx x, 0)))).prodMk hd_r)
          have hev : fderiv ℝ raw.disp ((0, s_of (0, (mx x, 0))), rx x)
              (0, deriv (fun t => r_of ((0, s_of (0, (mx x, 0))), t)) x) =
              raw.dr ((0, s_of (0, (mx x, 0))), rx x) *
                deriv (fun t => r_of ((0, s_of (0, (mx x, 0))), t)) x := by
            have hs : ((0 : ℝ × Plane), deriv (fun t => r_of ((0, s_of (0, (mx x, 0))), t)) x) =
                deriv (fun t => r_of ((0, s_of (0, (mx x, 0))), t)) x • ((0 : ℝ × Plane), (1 : ℝ)) := by
              ext <;> simp
            rw [hs, map_smul, smul_eq_mul, mul_comm]; rfl
          rwa [hev] at h
        rw [h1.unique h2, hdr_eq]
      have hd_exp : HasDerivAt (fun x => Real.exp x - 1) 1 0 := by
        simpa using (Real.hasDerivAt_exp 0).sub_const 1
      have hd_r0 : HasDerivAt (fun x => deriv (fun t => r_of ((0, s_of (0, (mx x, 0))), t)) x)
          (deriv (fun x => deriv (fun t => r_of ((0, s_of (0, (mx x, 0))), t)) x) 0) 0 := by
        have h1 : ContDiffAt ℝ ∞ (fun x : ℝ => fderiv ℝ r_of ((0, s_of (0, (mx x, 0))), x) (0, 1)) 0 := by
          have hrf0 : ContDiffAt ℝ ∞ (fderiv ℝ r_of) (((0 : ℝ), s_of (0, (mx 0, 0))), (0 : ℝ)) := by
            rw [hmx_0, hs0_mk]; exact hr_g.smooth.atBase.fderiv_right (by simp)
          exact (hrf0.comp (f := fun x : ℝ => (((0 : ℝ), s_of (0, (mx x, 0))), x)) 0
            ((contDiffAt_const.prodMk hs_mx_cd0).prodMk contDiffAt_id)).clm_apply contDiffAt_const
        have heq : (fun x => deriv (fun t => r_of ((0, s_of (0, (mx x, 0))), t)) x) =ᶠ[𝓝 0]
            fun x => fderiv ℝ r_of ((0, s_of (0, (mx x, 0))), x) (0, 1) := by
          filter_upwards [hrx_arg_t.eventually hr_g.smooth] with x hrx_sm'
          exact ((hrx_sm'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            (f := fun t : ℝ => ((0, s_of (0, (mx x, 0))), t)) x
            ((hasDerivAt_const x _).prodMk (hasDerivAt_id' x))).deriv
        exact ((h1.congr_of_eventuallyEq heq).differentiableAt (by simp)).hasDerivAt
      have hmul := hd_exp.mul hd_r0
      have hval_r0 : deriv (fun t => r_of ((0, s_of (0, (mx 0, 0))), t)) 0 = drr₀⁻¹ := by
        have h : (fun t => r_of ((0, s_of (0, (mx 0, 0))), t)) = fun t => r_of (0, t) := by
          funext t; rw [hmx_0, hs0_mk]; rfl
        rw [h]
        have hd1 : HasDerivAt (fun t => r_of (0, t)) (deriv (fun t => r_of (0, t)) 0) 0 :=
          ((hr_g.smooth.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            (f := fun t : ℝ => ((0 : ℝ × Plane), t)) 0
            ((hasDerivAt_const (0 : ℝ) (0 : ℝ × Plane)).prodMk (hasDerivAt_id' 0))).differentiableAt.hasDerivAt
        have hd2 := (hdr_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ × Plane)).prodMk hd1) (by
            change ((0, (0, 0)), (0 : ℝ)) = ((0, (0, 0)), r_of ((0, (0, 0)), 0)); rw [hr0_mk])
        have hlog := (hd2.const_add (1 : ℝ)).log (by
          change 1 + raw.dr ((0, (0, 0)), r_of ((0, (0, 0)), 0)) ≠ 0
          rw [hr0_mk]; change 1 + raw.dr ((0, 0), 0) ≠ 0; rw [hdr0_eq]; norm_num)
        have hsol_t : (fun t : ℝ => Real.log (1 + raw.dr (0, r_of (0, t)))) =ᶠ[𝓝 0] fun t => t :=
          (((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).eventually hr_g.solves).mono fun t ht => sub_eq_zero.mp ht
        have h1 := hlog.unique ((hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq hsol_t)
        have hev : fderiv ℝ raw.dr 0 ((0 : ℝ × Plane), deriv (fun t => r_of (0, t)) 0) =
            drr₀ * deriv (fun t => r_of (0, t)) 0 := by
          have hs : ((0 : ℝ × Plane), deriv (fun t => r_of (0, t)) 0) =
              deriv (fun t => r_of (0, t)) 0 • ((0 : ℝ × Plane), (1 : ℝ)) := by ext <;> simp
          rw [hs, map_smul, smul_eq_mul, mul_comm]
        have h0dr : raw.dr ((0 : ℝ × Plane), r_of (0, 0)) = 0 := by
          change raw.dr ((0, (0, 0)), r_of ((0, (0, 0)), 0)) = 0; rw [hr0_mk]; exact hdr0_eq
        rw [hev] at h1
        change (drr₀ * deriv (fun t => r_of (0, t)) 0) / (1 + raw.dr ((0 : ℝ × Plane), r_of (0, 0))) = 1 at h1
        rw [h0dr, add_zero, div_one] at h1
        have hder : deriv (fun t => r_of (0, t)) 0 = drr₀⁻¹ := by
          field_simp [hdrr₀] at h1 ⊢; linarith only [h1]
        exact hder
      have hmul' : HasDerivAt (fun x => (Real.exp x - 1) * deriv (fun t => r_of ((0, s_of (0, (mx x, 0))), t)) x)
          drr₀⁻¹ 0 := by
        have h0exp : Real.exp (0 : ℝ) - 1 = 0 := by simp
        convert hmul using 1
        rw [h0exp, hval_r0]; ring
      exact hmul'.congr_of_eventuallyEq hg_x_eq
    have hg_x_0 : g_x 0 = 0 := by
      have h1 : -g_x 0 / g_y 0 = 0 := by
        have he := hmx_deriv_eq.self_of_nhds
        exact he.symm.trans hmx_d0.deriv
      rw [hg_y_0] at h1
      have h2 := (div_eq_zero_iff.mp h1).resolve_right (inv_ne_zero hdrr₀)
      linarith only [h2]
    have hg_y_d : HasDerivAt g_y (deriv g_y 0) 0 := by
      have h1 : ContDiffAt ℝ ∞ g_y 0 := by
        have hD0 : ContDiffAt ℝ ∞ (fderiv ℝ D_sh) (axis 0, mx 0) := by
          rw [hmx_0]; exact hDsh_sm.atBase.fderiv_right (by simp)
        exact (hD0.comp (f := fun x : ℝ => (axis x, mx x)) 0
          ((contDiffAt_id.prodMk contDiffAt_const).prodMk hmx_cd0)).clm_apply contDiffAt_const
      exact (h1.differentiableAt (by simp)).hasDerivAt
    have hdiv := (hg_x_d0.neg.div hg_y_d (by rw [hg_y_0]; exact inv_ne_zero hdrr₀))
    have hval : (-drr₀⁻¹ * g_y 0 - (-g_x) 0 * deriv g_y 0) / g_y 0 ^ 2 = -1 := by
      change (-drr₀⁻¹ * g_y 0 - -g_x 0 * deriv g_y 0) / g_y 0 ^ 2 = -1
      rw [hg_x_0, hg_y_0]; field_simp [hdrr₀]; ring
    have hdiv' : HasDerivAt (fun x => -g_x x / g_y x) (-1) 0 := by
      rw [hval] at hdiv; exact hdiv
    exact hdiv'.congr_of_eventuallyEq hmx_deriv_eq
  have honSheet : ∀ᶠ args in 𝓝 (0 : Sect),
      let pt := raw_new.point chart_new (sheet m args)
      raw_new.disp pt = 0 ∧ Real.log (1 + raw_new.dr pt) = args.1 := by
    have hs_c : ContinuousAt (fun args : Sect => (args.2.2, s_of (args.2.2, (m args, args.2.1)))) 0 :=
      continuous_snd.snd.continuousAt.prodMk
        (hs_g.smooth.atBase.continuousAt.comp_of_eq
          (continuous_snd.snd.continuousAt.prodMk (hm_sm.atBase.continuousAt.prodMk continuous_snd.fst.continuousAt))
          (by change (0, (m 0, 0)) = 0; rw [hm0_0]; rfl))
    have hr_c : ContinuousAt (fun args : Sect => ((args.2.2, s_of (args.2.2, (m args, args.2.1))), args.1)) 0 :=
      hs_c.prodMk continuous_fst.continuousAt
    have hr_t : Tendsto (fun args : Sect => ((args.2.2, s_of (args.2.2, (m args, args.2.1))), args.1))
        (𝓝 (0 : Sect)) (𝓝 (0 : RawArg)) :=
      hr_c.tendsto.trans (by change 𝓝 ((0, s_of (0, (m 0, 0))), 0) ≤ _; rw [hm0_0, hs0_mk]; rfl)
    have hrf_t : Tendsto (fun args : Sect => r_of ((args.2.2, s_of (args.2.2, (m args, args.2.1))), args.1))
        (𝓝 (0 : Sect)) (𝓝 0) :=
      (hr_g.smooth.atBase.continuousAt.comp_of_eq hr_c (by
        change ((0, s_of (0, (m 0, 0))), 0) = 0; rw [hm0_0, hs0_mk]; rfl)).tendsto.trans
        (by change 𝓝 (r_of ((0, s_of (0, (m 0, 0))), 0)) ≤ _; rw [hm0_0, hs0_mk, hr0_mk])
    filter_upwards [hm_g.solves, hr_t.eventually hr_g.solves, hrf_t.eventually hfrom_props] with args hms hrs hco
    have hpt_eq : raw_new.point chart_new (sheet m args) =
        ((args.2.2, s_of (args.2.2, (m args, args.2.1))),
          r_of ((args.2.2, s_of (args.2.2, (m args, args.2.1))), args.1)) := by
      simp only [Raw.point, Raw.label, raw_new, chart_new, sheet, hco.1]
    rw [hpt_eq]
    exact ⟨hms, sub_eq_zero.mp hrs⟩
  exact ⟨chart_new, raw_new, m, hfast_new, hf.smoothInt, rfl, rfl, rfl, rfl, rfl, hm_sm, hm_rim, hm_curv, honSheet,
    fun hall => by
      have hsc_new : SectionChart cyc chart_new := hfast_new.coordinates
      have hc_emb : ContinuousAt (fun pair : LayerArg × ℝ => (pair.1.1, chart_new.embed pair.1)) (0, cyc.period) :=
        continuous_fst.fst.continuousAt.prodMk
          (hsc_new.embed.atBase.continuousAt.comp_of_eq continuous_fst.continuousAt rfl)
      have hemb_new_t : Tendsto (fun pair : LayerArg × ℝ => (pair.1.1, chart_new.embed pair.1))
          (𝓝 (0, cyc.period)) (𝓝 ((0 : ℝ), cyc.ref 0)) :=
        hc_emb.tendsto.trans (by simp [hsc_new.through])
      have hc_read : ContinuousAt (fun pair : LayerArg × ℝ => chart.read (pair.1.1, chart_new.embed pair.1))
          (0, cyc.period) :=
        hf.data.coordinates.smoothRead.atBase.continuousAt.comp_of_eq hc_emb (by simp [hsc_new.through])
      have harg_old_t : Tendsto (fun pair : LayerArg × ℝ =>
          ((pair.1.1, chart.read (pair.1.1, chart_new.embed pair.1)), pair.2))
          (𝓝 (0, cyc.period)) (𝓝 ((0 : LayerArg), cyc.period)) :=
        ((continuous_fst.fst.continuousAt.prodMk hc_read).prodMk continuous_snd.continuousAt).tendsto.trans
          (by simp [hsc_new.through, hf.data.coordinates.read_zero])
      filter_upwards [hemb_new_t.eventually hf.data.coordinates.right,
        (continuous_fst.tendsto ((0 : LayerArg), cyc.period)).eventually hsc_new.onCut,
        harg_old_t.eventually hall] with pair hr_old hc_new hall_old path hpath hcut
      let arg_old : LayerArg := (pair.1.1, chart.read (pair.1.1, chart_new.embed pair.1))
      have hemb_eq : chart.embed arg_old = chart_new.embed pair.1 := hr_old hc_new
      have hpt_eq : raw.point chart arg_old = raw_new.point chart_new pair.1 := by
        simp only [Raw.point, Raw.label, raw_new, hemb_eq]; rfl
      have h1 := hall_old path (by rwa [hemb_eq]) hcut
      rwa [hpt_eq, hemb_eq] at h1⟩

/-- §2.1 shear `z' = z - (V_x(0)/U_x(0)) y`: kills `V_x(0)` while preserving (2.1)–(2.3)
and produces the intrinsic drift coefficients `cf : Coeff` from actual derivatives. -/
theorem shear_normalized {sys : System} {cyc : Cycle sys} {chart₀ : Chart} {raw₀ : Raw} {m₀ : Sect → ℝ}
    (hf : CanonicalFold cyc chart₀ raw₀)
    (hm₀_sm : SmoothNear m₀ 0)
    (hm₀_rim : ∀ᶠ args in 𝓝 (0 : Plane), m₀ (0, args) = 0 ∧ fderiv ℝ m₀ (0, args) (axis 1) = 0)
    (hm₀_bend : HasDerivAt (deriv (fun xx => m₀ (axis xx))) (-1) 0)
    (hm₀_sheet : ∀ᶠ args in 𝓝 (0 : Sect),
      let pt := raw₀.point chart₀ (sheet m₀ args)
      raw₀.disp pt = 0 ∧ Real.log (1 + raw₀.dr pt) = args.1)
    (hUx : (fderiv ℝ (raw₀.drift chart₀ m₀) 0 (axis 1)).1 ≠ 0) :
    ∃ (chart_n : Chart) (raw_n : Raw) (m_n : Sect → ℝ) (cf : Coeff),
      FastData cyc chart_n raw_n ∧
      (raw_n.disp 0 = 0 ∧ raw_n.dr 0 = 0 ∧ fderiv ℝ raw_n.dr 0 (0, 1) ≠ 0 ∧
        ∃ vec : Plane, fderiv ℝ raw_n.disp 0 ((0, vec), 0) ≠ 0) ∧
      raw_n.integral 0 = 0 ∧
      SmoothNear m_n 0 ∧
      (∀ᶠ args in 𝓝 (0 : Plane), m_n (0, args) = 0 ∧ fderiv ℝ m_n (0, args) (axis 1) = 0) ∧
      HasDerivAt (deriv (fun xx => m_n (axis xx))) (-1) 0 ∧
      (∀ᶠ args in 𝓝 (0 : Sect),
        let pt := raw_n.point chart_n (sheet m_n args)
        raw_n.disp pt = 0 ∧ Real.log (1 + raw_n.dr pt) = args.1) ∧
      (∀ vec, fderiv ℝ (raw_n.drift chart_n m_n) 0 vec = driftLinear cf vec) ∧
      HasDerivAt (deriv (fun xx => raw_n.drift chart_n m_n (axis xx))) (2 * cf.γ, 2 * cf.η) 0 ∧
      let c : ℝ := (fderiv ℝ (raw₀.drift chart₀ m₀) 0 (axis 1)).2 /
        (fderiv ℝ (raw₀.drift chart₀ m₀) 0 (axis 1)).1
      chart_n.test = chart₀.test ∧
      chart_n.fast = chart₀.fast ∧
      (∀ ms : ℝ × Plane, chart_n.slow ms = ((chart₀.slow ms).1, (chart₀.slow ms).2 - c * (chart₀.slow ms).1)) ∧
      (∀ arg : ℝ × Sect, chart_n.embed arg = chart₀.embed (arg.1, (arg.2.1, (arg.2.2.1, arg.2.2.2 + c * arg.2.2.1)))) ∧
      raw_n.coord = raw₀.coord ∧
      raw_n.fromCoord = raw₀.fromCoord ∧
      (∀ arg : ℝ × Plane, raw_n.slowInverse arg = raw₀.slowInverse (arg.1, (arg.2.1, arg.2.2 + c * arg.2.1))) ∧
      raw_n.disp = raw₀.disp ∧
      raw_n.integral = raw₀.integral ∧
      (∀ᶠ args in 𝓝 (0 : Sect), m_n args = m₀ (args.1, (args.2.1 + c * m_n args, args.2.2))) ∧
      (ObservedAllReturns cyc chart₀ raw₀ → ObservedAllReturns cyc chart_n raw_n) := by
  let c : ℝ := (fderiv ℝ (raw₀.drift chart₀ m₀) 0 (axis 1)).2 /
    (fderiv ℝ (raw₀.drift chart₀ m₀) 0 (axis 1)).1
  let M_c : Plane →L[ℝ] Plane :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ)
  let M_ci : Plane →L[ℝ] Plane :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ + c • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hM_li : ∀ yz : Plane, M_c (M_ci yz) = yz := fun yz => Prod.ext rfl (by simp [M_c, M_ci])
  have hM_ri : ∀ yz : Plane, M_ci (M_c yz) = yz := fun yz => Prod.ext rfl (by simp [M_c, M_ci])
  let chart_n : Chart := {
    test := chart₀.test
    fast := chart₀.fast
    slow := fun ms => M_c (chart₀.slow ms)
    embed := fun arg => chart₀.embed (arg.1, (arg.2.1, M_ci arg.2.2))
  }
  let raw_n : Raw := {
    coord := raw₀.coord
    fromCoord := raw₀.fromCoord
    slowInverse := fun arg => raw₀.slowInverse (arg.1, M_ci arg.2)
    disp := raw₀.disp
    integral := raw₀.integral
  }
  have hfold_n : raw_n.disp 0 = 0 ∧ raw_n.dr 0 = 0 ∧ fderiv ℝ raw_n.dr 0 (0, 1) ≠ 0 ∧
      ∃ vec : Plane, fderiv ℝ raw_n.disp 0 ((0, vec), 0) ≠ 0 :=
    ⟨hf.disp0, hf.dr0, hf.drr0, hf.transSlow⟩
  have hbal_n : raw_n.integral 0 = 0 := hf.balanced
  -- Verify `FastData cyc chart_n raw_n`
  have hfast_n : FastData cyc chart_n raw_n := by
    have hinv_t : Tendsto (fun arg : ℝ × Sect => (arg.1, (arg.2.1, M_ci arg.2.2))) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun arg : ℝ × Sect => (arg.1, (arg.2.1, M_ci arg.2.2))) :=
        continuous_fst.prodMk (continuous_snd.fst.prodMk (M_ci.continuous.comp continuous_snd.snd))
      have he : ((0 : ℝ), ((0 : ℝ), M_ci (0 : Plane))) = (0 : ℝ × Sect) := by rw [map_zero]; rfl
      exact (hc.tendsto 0).trans (by change 𝓝 ((0 : ℝ), ((0 : ℝ), M_ci (0 : Plane))) ≤ _; rw [he])
    have hsc_n : SectionChart cyc chart_n := by
      refine ⟨?_, hf.data.coordinates.cut, ?_, hf.data.coordinates.fast, ?_, ?_, ?_, ?_⟩
      · change chart₀.embed (0, (0, M_ci 0)) = cyc.ref 0
        rw [map_zero]; exact hf.data.coordinates.through
      · exact hf.data.coordinates.slow.mono fun ms hms => (M_c.contDiff.contDiffAt).comp ms hms
      · filter_upwards [hinv_t.eventually hf.data.coordinates.embed] with arg harg
        exact harg.comp (g := chart₀.embed) arg
          (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk ((M_ci.contDiff.contDiffAt).comp arg contDiffAt_snd.snd)))
      · exact hinv_t.eventually hf.data.coordinates.onCut
      · filter_upwards [hinv_t.eventually hf.data.coordinates.left] with arg hl
        change (chart₀.fast (arg.1, chart₀.embed (arg.1, (arg.2.1, M_ci arg.2.2))),
          M_c (chart₀.slow (arg.1, (chart₀.embed (arg.1, (arg.2.1, M_ci arg.2.2))).2))) = arg.2
        have h1 : chart₀.fast (arg.1, chart₀.embed (arg.1, (arg.2.1, M_ci arg.2.2))) = arg.2.1 :=
          congrArg Prod.fst hl
        have h2 : chart₀.slow (arg.1, (chart₀.embed (arg.1, (arg.2.1, M_ci arg.2.2))).2) = M_ci arg.2.2 :=
          congrArg Prod.snd hl
        exact Prod.ext h1 (by rw [h2, hM_li])
      · filter_upwards [hf.data.coordinates.right] with arg hr hcut
        change chart₀.embed (arg.1, (chart₀.fast arg, M_ci (M_c (chart₀.slow (arg.1, arg.2.2))))) = arg.2
        rw [hM_ri]; exact hr hcut
    refine ⟨hsc_n, hf.data.origin, hf.data.regular, hf.data.inverse, hf.data.recovers, ?_, hf.data.smooth, ?_⟩
    · filter_upwards [hf.data.slowBack] with arg hb
      change raw₀.slowInverse (arg.1, M_ci (M_c (chart₀.slow arg))) = arg.2
      rw [hM_ri]; exact hb
    · have hpair_t : Tendsto (fun pair : LayerArg × ℝ =>
          ((pair.1.1, (pair.1.2.1, M_ci pair.1.2.2)), pair.2)) (𝓝 (0, cyc.period)) (𝓝 (0, cyc.period)) := by
        have hc : Continuous (fun pair : LayerArg × ℝ =>
            ((pair.1.1, (pair.1.2.1, M_ci pair.1.2.2)), pair.2)) :=
          (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
            (M_ci.continuous.comp continuous_fst.snd.snd))).prodMk continuous_snd
        exact (hc.tendsto (0, cyc.period)).trans (by
          change 𝓝 ((0, (0, M_ci 0)), cyc.period) ≤ 𝓝 (0, cyc.period)
          rw [map_zero]; rfl)
      filter_upwards [hpair_t.eventually hf.data.observed] with pair hobs path hpath hcut
      exact hobs path hpath hcut
  -- Implicitly solve `y - m₀ (x, (z' + c * y, μ)) = 0` for `y = m_n (x, (z', μ))`
  let F_m : Sect × ℝ → ℝ := fun q => q.2 - m₀ (q.1.1, (q.1.2.1 + c * q.2, q.1.2.2))
  have hm₀_0 : m₀ 0 = 0 := hm₀_rim.self_of_nhds.1
  have hm₀_dz0 : fderiv ℝ m₀ 0 (0, (1, 0)) = 0 := by
    have ht : (fun z : ℝ => m₀ (0, (z, 0))) =ᶠ[𝓝 0] fun _ => 0 :=
      (((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually hm₀_rim).mono fun _ h => h.1
    have h1 := (hm₀_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ht)
  have harg_c : Continuous (fun q : Sect × ℝ => (q.1.1, (q.1.2.1 + c * q.2, q.1.2.2))) := by fun_prop
  have hFm_sm : SmoothNear F_m (0, 0) := by
    have harg_t : Tendsto (fun q : Sect × ℝ => (q.1.1, (q.1.2.1 + c * q.2, q.1.2.2))) (𝓝 (0, 0)) (𝓝 0) :=
      (harg_c.tendsto (0, 0)).trans (by simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]; rfl)
    filter_upwards [harg_t.eventually hm₀_sm] with q hq
    exact contDiffAt_snd.sub (hq.comp q (contDiffAt_fst.fst.prodMk
      ((contDiffAt_fst.snd.fst.add (contDiffAt_const.mul contDiffAt_snd)).prodMk contDiffAt_fst.snd.snd)))
  have hFm_dy : HasDerivAt (fun y : ℝ => F_m (0, y)) 1 0 := by
    have h1 := (hm₀_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        (((hasDerivAt_id' (0 : ℝ)).const_mul c).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
      (by simp only [mul_zero]; rfl)
    have h2 : fderiv ℝ m₀ 0 (0, (c * 1, 0)) = 0 := by
      have : ((0 : ℝ), (c * 1, (0 : ℝ))) = c • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by ext <;> simp
      rw [this, map_smul, hm₀_dz0, smul_zero]
    rw [h2] at h1
    have hsub := (hasDerivAt_id' (0 : ℝ)).sub h1
    convert hsub using 1
    · funext y; change y - m₀ (0, (0 + c * y, 0)) = y - m₀ (0, (c * y, 0)); rw [zero_add]
    · ring
  obtain ⟨m_n, hm_g⟩ := implicit_scalar hFm_sm
    (by change (0 : ℝ) - m₀ (0, (0 + c * 0, 0)) = 0; rw [mul_zero, add_zero]; change 0 - m₀ 0 = 0; rw [hm₀_0, sub_zero])
    hFm_dy one_ne_zero
  have hm_n_sm : SmoothNear m_n 0 := hm_g.smooth
  have hm_n_0 : m_n 0 = 0 := hm_g.initial
  let φ_sh : Sect → Sect := fun args => (args.1, (args.2.1 + c * m_n args, args.2.2))
  have hφ_sh_0 : φ_sh 0 = 0 := by change (0, (0 + c * m_n 0, 0)) = 0; rw [hm_n_0]; simp
  have hφ_sh_sm : SmoothNear φ_sh 0 :=
    hm_n_sm.mono fun _ h => contDiffAt_fst.prodMk
      ((contDiffAt_snd.fst.add (contDiffAt_const.mul h)).prodMk contDiffAt_snd.snd)
  have hφ_sh_t : Tendsto φ_sh (𝓝 0) (𝓝 0) := by
    simpa only [hφ_sh_0] using hφ_sh_sm.atBase.continuousAt.tendsto
  have hm_n_rim : ∀ᶠ args in 𝓝 (0 : Plane), m_n (0, args) = 0 ∧ fderiv ℝ m_n (0, args) (axis 1) = 0 := by
    have hpt_c : Continuous (fun zμ : Plane => (((0 : ℝ), zμ), (0 : ℝ))) := by fun_prop
    have hpt_t : Tendsto (fun zμ : Plane => (((0 : ℝ), zμ), (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) := hpt_c.tendsto 0
    have hzμ_t : Tendsto (fun zμ : Plane => ((0 : ℝ), zμ)) (𝓝 0) (𝓝 (0 : Sect)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have hm₀_dz_ev : ∀ᶠ zμ : Plane in 𝓝 0, fderiv ℝ m₀ (0, zμ) (0, (1, 0)) = 0 := by
      filter_upwards [hzμ_t.eventually hm₀_sm, hm₀_rim.eventually_nhds] with zμ hms hrim
      have h1 : (fun z : ℝ => m₀ (0, (z, zμ.2))) =ᶠ[𝓝 zμ.1] fun _ => 0 :=
        ((continuous_id.prodMk continuous_const).tendsto zμ.1 |>.eventually hrim).mono fun _ h => h.1
      have hd := (hms.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt zμ.1
        ((hasDerivAt_const zμ.1 (0 : ℝ)).prodMk ((hasDerivAt_id' zμ.1).prodMk (hasDerivAt_const zμ.1 zμ.2)))
      exact hd.unique ((hasDerivAt_const zμ.1 (0 : ℝ)).congr_of_eventuallyEq h1)
    filter_upwards [hm₀_rim, hm₀_dz_ev, hpt_t.eventually hm_g.unique,
      hzμ_t.eventually hm_n_sm, hzμ_t.eventually hm_g.solves.eventually_nhds,
      hzμ_t.eventually hm₀_sm] with zμ hrim hdz huniq hm_cd hsol_ev hm₀_cd
    have hm0 : m_n (0, zμ) = 0 := huniq.mp (by change 0 - m₀ (0, (zμ.1 + c * 0, zμ.2)) = 0; simp [hrim.1])
    refine ⟨hm0, ?_⟩
    have hsol_x : (fun x : ℝ => m_n (x, zμ) - m₀ (x, (zμ.1 + c * m_n (x, zμ), zμ.2))) =ᶠ[𝓝 0] fun _ => 0 :=
      ((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually hsol_ev
    have hdm_x : HasDerivAt (fun x : ℝ => m_n (x, zμ)) (fderiv ℝ m_n (0, zμ) (axis 1)) 0 :=
      (hm_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) zμ))
    have hcomp := (hm₀_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id' (0 : ℝ)).prodMk
        (((hdm_x.const_mul c).const_add zμ.1).prodMk (hasDerivAt_const (0 : ℝ) zμ.2)))
      (by simp [hm0])
    have hev : fderiv ℝ m₀ (0, zμ) (1, (c * fderiv ℝ m_n (0, zμ) (axis 1), 0)) = 0 := by
      have : ((1 : ℝ), (c * fderiv ℝ m_n (0, zμ) (axis 1), (0 : ℝ))) =
          axis 1 + (c * fderiv ℝ m_n (0, zμ) (axis 1)) • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
        ext <;> simp [axis]
      rw [this, map_add, map_smul, hrim.2, hdz, smul_zero, add_zero]
    rw [hev] at hcomp
    have hdiff := (hdm_x.sub hcomp).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hsol_x)
    linarith only [hdiff]
  -- Curvature: `m_n_{xx}(0) = -1`
  have hm_n_bend : HasDerivAt (deriv (fun xx => m_n (axis xx))) (-1) 0 := by
    let h : ℝ → ℝ := fun x => m_n (axis x)
    let ψ : ℝ → Sect := fun x => φ_sh (axis x)
    let A : ℝ → ℝ := fun x => fderiv ℝ m₀ (ψ x) (axis 1)
    let B : ℝ → ℝ := fun x => 1 - c * fderiv ℝ m₀ (ψ x) (0, (1, 0))
    have hh0 : h 0 = 0 := hm_n_rim.self_of_nhds.1
    have hh_d0 : HasDerivAt h 0 0 := by
      have hd := (hm_n_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : Plane)))
      have he : fderiv ℝ m_n 0 (1, 0) = 0 := hm_n_rim.self_of_nhds.2
      rwa [he] at hd
    have hψ_d0 : HasDerivAt ψ (axis 1) 0 := by
      have h1 := (hasDerivAt_id' (0 : ℝ)).prodMk
        (((hh_d0.const_mul c).const_add (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
      convert h1 using 1
      · funext x; change (x, (0 + c * h x, 0)) = (x, (0 + c * h x, 0)); rfl
      · ext <;> simp [axis]
    have hψ_0 : ψ 0 = 0 := by change (0, (0 + c * h 0, 0)) = 0; rw [hh0]; simp
    have hψ_t : Tendsto ψ (𝓝 0) (𝓝 0) := by
      simpa only [hψ_0] using hψ_d0.continuousAt.tendsto
    have hsol_x : ∀ᶠ x : ℝ in 𝓝 0, h x = m₀ (ψ x) := by
      have ht : Tendsto axis (𝓝 0) (𝓝 (0 : Sect)) := (continuous_id.prodMk continuous_const).tendsto 0
      exact (ht.eventually hm_g.solves).mono fun x hx => sub_eq_zero.mp hx
    have hB0 : B 0 = 1 := by simp [B, hψ_0, hm₀_dz0]
    have hA0 : A 0 = 0 := by
      change fderiv ℝ m₀ (ψ 0) (axis 1) = 0; rw [hψ_0]; exact hm₀_rim.self_of_nhds.2
    have hB_c : ContinuousAt B 0 :=
      continuousAt_const.sub (continuousAt_const.mul
        (((hm₀_sm.atBase.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).comp_of_eq
          hψ_d0.continuousAt hψ_0))
    have hder_eq : (fun x => deriv h x) =ᶠ[𝓝 0] fun x => A x / B x := by
      have hBne : ∀ᶠ x : ℝ in 𝓝 0, B x ≠ 0 := hB_c.eventually_ne (by rw [hB0]; norm_num)
      have hax_t : Tendsto axis (𝓝 0) (𝓝 (0 : Sect)) := (continuous_id.prodMk continuous_const).tendsto 0
      filter_upwards [hax_t.eventually hm_n_sm, hψ_t.eventually hm₀_sm,
        hsol_x.eventually_nhds, hBne] with x hmx hm₀x hsx hBx
      have hhd : HasDerivAt h (deriv h x) x :=
        ((hmx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0 : Plane)))).differentiableAt.hasDerivAt
      have hψd : HasDerivAt ψ (1, (c * deriv h x, 0)) x := by
        have h1 := (hasDerivAt_id' x).prodMk
          (((hhd.const_mul c).const_add (0 : ℝ)).prodMk (hasDerivAt_const x (0 : ℝ)))
        exact h1
      have hcomp := (hm₀x.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hψd
      have hsp : ((1 : ℝ), (c * deriv h x, (0 : ℝ))) =
          axis 1 + (c * deriv h x) • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by ext <;> simp [axis]
      rw [hsp, map_add, map_smul, smul_eq_mul] at hcomp
      have heq := hhd.unique (hcomp.congr_of_eventuallyEq hsx)
      field_simp [hBx]; dsimp only [A, B]; linarith only [heq]
    have hA_d0 : HasDerivAt A (-1) 0 := by
      have hA_da : HasDerivAt A (fderiv ℝ (fderiv ℝ m₀) 0 (axis 1) (axis 1)) 0 := by
        have hfd : HasFDerivAt (fun s : Sect => fderiv ℝ m₀ s (axis 1))
            ((ContinuousLinearMap.apply ℝ ℝ (axis 1)).comp (fderiv ℝ (fderiv ℝ m₀) 0)) 0 :=
          (ContinuousLinearMap.apply ℝ ℝ (axis 1)).hasFDerivAt.comp 0
            ((hm₀_sm.atBase.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
        exact hfd.comp_hasDerivAt_of_eq 0 hψ_d0 hψ_0.symm
      have hbend_0 : fderiv ℝ (fderiv ℝ m₀) 0 (axis 1) (axis 1) = -1 := by
        have hax_t : Tendsto axis (𝓝 0) (𝓝 (0 : Sect)) := (continuous_id.prodMk continuous_const).tendsto 0
        have heq_d : (fun x => deriv (fun t => m₀ (axis t)) x) =ᶠ[𝓝 0]
            fun x => fderiv ℝ m₀ (axis x) (axis 1) := by
          filter_upwards [hax_t.eventually hm₀_sm] with x hx
          exact ((hx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0 : Plane)))).deriv
        have hd_m₀ : HasFDerivAt (fun s : Sect => fderiv ℝ m₀ s (axis 1))
            ((ContinuousLinearMap.apply ℝ ℝ (axis 1)).comp (fderiv ℝ (fderiv ℝ m₀) 0)) 0 :=
          (ContinuousLinearMap.apply ℝ ℝ (axis 1)).hasFDerivAt.comp 0
            ((hm₀_sm.atBase.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
        have h1 := hd_m₀.comp_hasDerivAt 0
          ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : Plane)))
        exact h1.unique (hm₀_bend.congr_of_eventuallyEq heq_d.symm)
      rwa [hbend_0] at hA_da
    have hB_d0 : HasDerivAt B (deriv B 0) 0 := by
      have hfd : HasFDerivAt (fun s : Sect => fderiv ℝ m₀ s (0, (1, 0)))
          ((ContinuousLinearMap.apply ℝ ℝ (0, (1, 0))).comp (fderiv ℝ (fderiv ℝ m₀) 0)) 0 :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))).hasFDerivAt.comp
          (f := fderiv ℝ m₀) 0
          ((hm₀_sm.atBase.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
      exact (((hfd.comp_hasDerivAt_of_eq 0 hψ_d0 hψ_0.symm).const_mul c).const_sub 1).differentiableAt.hasDerivAt
    have hdiv := hA_d0.div hB_d0 (by rw [hB0]; norm_num)
    have hval : (-1 * B 0 - A 0 * deriv B 0) / B 0 ^ 2 = -1 := by rw [hA0, hB0]; ring
    rw [hval] at hdiv
    exact hdiv.congr_of_eventuallyEq hder_eq
  -- `onSheet` and drift formula
  have hpt_eq_ev : ∀ᶠ args in 𝓝 (0 : Sect),
      raw_n.point chart_n (sheet m_n args) = raw₀.point chart₀ (sheet m₀ (φ_sh args)) := by
    filter_upwards [hm_g.solves] with args hms
    have hme : m_n args = m₀ (φ_sh args) := sub_eq_zero.mp hms
    have hemb : chart_n.embed (sheet m_n args) = chart₀.embed (sheet m₀ (φ_sh args)) := by
      change chart₀.embed (args.2.2, (args.1, M_ci (m_n args, args.2.1))) =
        chart₀.embed (args.2.2, (args.1, (m₀ (φ_sh args), args.2.1 + c * m_n args)))
      congr 1; ext <;> simp [M_ci, hme]
    simp only [Raw.point, Raw.label, raw_n, hemb]; rfl
  have hm_n_sheet : ∀ᶠ args in 𝓝 (0 : Sect),
      let pt := raw_n.point chart_n (sheet m_n args)
      raw_n.disp pt = 0 ∧ Real.log (1 + raw_n.dr pt) = args.1 := by
    filter_upwards [hpt_eq_ev, hφ_sh_t.eventually hm₀_sheet] with args hpt hs
    rw [hpt]; exact hs
  have hdrift_eq : (raw_n.drift chart_n m_n) =ᶠ[𝓝 0] fun args => M_c (raw₀.drift chart₀ m₀ (φ_sh args)) := by
    have hsh₀_t : Tendsto (fun args : Sect => (raw₀.point chart₀ (sheet m₀ (φ_sh args))).1) (𝓝 0) (𝓝 0) := by
      have h0 : sheet m₀ 0 = 0 := by unfold sheet; rw [hm₀_0]; rfl
      have hc0 : ContinuousAt (sheet m₀) 0 := by
        have hm := hm₀_sm.atBase.continuousAt; unfold sheet; fun_prop
      have hc_pt : ContinuousAt (fun arg : LayerArg => (raw₀.point chart₀ arg).1) 0 :=
        continuous_fst.continuousAt.prodMk hf.data.coordinates.embed.atBase.continuousAt.snd
      have ht1 : Tendsto (sheet m₀) (𝓝 0) (𝓝 0) := by simpa only [h0] using hc0.tendsto
      have ht2 : Tendsto (fun arg : LayerArg => (raw₀.point chart₀ arg).1) (𝓝 0) (𝓝 0) :=
        hc_pt.tendsto.trans (by
          change 𝓝 (0, (chart₀.embed 0).2) ≤ _
          rw [hf.data.coordinates.through]; rfl)
      exact (ht2.comp ht1).comp hφ_sh_t
    filter_upwards [hpt_eq_ev, hsh₀_t.eventually hf.data.coordinates.slow.eventually_nhds] with args hpt hs_cd
    have hfd := M_c.hasFDerivAt.comp (raw₀.point chart₀ (sheet m₀ (φ_sh args))).1
      (hs_cd.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (⇑M_c ∘ chart₀.slow) (raw_n.point chart_n (sheet m_n args)).1
        (0, raw₀.integral (raw_n.point chart_n (sheet m_n args))) =
      M_c (fderiv ℝ chart₀.slow (raw₀.point chart₀ (sheet m₀ (φ_sh args))).1
        (0, raw₀.integral (raw₀.point chart₀ (sheet m₀ (φ_sh args)))))
    rw [hpt, hfd.fderiv]; rfl
  have hdrift_n_sm : SmoothNear (raw_n.drift chart_n m_n) 0 :=
    smoothDrift_of_smoothIntegral hfast_n hf.smoothInt hm_n_sm hm_n_0
  have hdrift_0_sm : SmoothNear (raw₀.drift chart₀ m₀) 0 :=
    smoothDrift_of_smoothIntegral hf.data hf.smoothInt hm₀_sm hm₀_0
  have hVx_zero : (fderiv ℝ (raw_n.drift chart_n m_n) 0 (axis 1)).2 = 0 := by
    have hφ_ax : HasDerivAt (fun x : ℝ => φ_sh (axis x)) (axis 1) 0 := by
      have hm_d0 : HasDerivAt (fun x : ℝ => m_n (axis x)) 0 0 := by
        have hd := (hm_n_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : Plane)))
        have he : fderiv ℝ m_n 0 (1, 0) = 0 := hm_n_rim.self_of_nhds.2
        rwa [he] at hd
      have h1 := (hasDerivAt_id' (0 : ℝ)).prodMk
        (((hm_d0.const_mul c).const_add (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
      convert h1 using 1
      · funext x; rfl
      · ext <;> simp [axis]
    have hd_0 : HasDerivAt (fun x => raw₀.drift chart₀ m₀ (φ_sh (axis x)))
        (fderiv ℝ (raw₀.drift chart₀ m₀) 0 (axis 1)) 0 :=
      (hdrift_0_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hφ_ax
        hφ_sh_0.symm
    have hd_lhs : HasDerivAt (fun x => M_c (raw₀.drift chart₀ m₀ (φ_sh (axis x))))
        (M_c (fderiv ℝ (raw₀.drift chart₀ m₀) 0 (axis 1))) 0 :=
      M_c.hasFDerivAt.comp_hasDerivAt 0 hd_0
    have hcomp : HasDerivAt (fun x => raw_n.drift chart_n m_n (axis x))
        (fderiv ℝ (raw_n.drift chart_n m_n) 0 (axis 1)) 0 :=
      (hdrift_n_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := axis) 0
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : Plane)))
    have hL : HasDerivAt (fun x => raw_n.drift chart_n m_n (axis x))
        (M_c (fderiv ℝ (raw₀.drift chart₀ m₀) 0 (axis 1))) 0 :=
      hd_lhs.congr_of_eventuallyEq (((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually hdrift_eq)
    have heq2 : (fderiv ℝ (raw_n.drift chart_n m_n) 0 (axis 1)).2 =
        (M_c (fderiv ℝ (raw₀.drift chart₀ m₀) 0 (axis 1))).2 :=
      congrArg Prod.snd (hcomp.unique hL)
    rw [heq2]; change (fderiv ℝ (raw₀.drift chart₀ m₀) 0 (axis 1)).2 -
      c * (fderiv ℝ (raw₀.drift chart₀ m₀) 0 (axis 1)).1 = 0
    dsimp only [c]; field_simp [hUx]; ring
  let d0 := fderiv ℝ (raw_n.drift chart_n m_n) 0
  let d2 := deriv (deriv (fun xx => raw_n.drift chart_n m_n (axis xx))) 0
  let cf : Coeff := {
    a := -(d0 (axis 1)).1
    e := (d0 (0, 1, 0)).1
    β := (d0 (0, 1, 0)).2
    p := (d0 (0, 0, 1)).1
    q := (d0 (0, 0, 1)).2
    γ := d2.1 / 2
    η := d2.2 / 2
  }
  have hlin : ∀ vec : Sect, fderiv ℝ (raw_n.drift chart_n m_n) 0 vec = driftLinear cf vec := by
    intro vec
    have hv : vec = vec.1 • axis 1 + vec.2.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
        vec.2.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp [axis]
    change d0 vec = _
    conv_lhs => rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, driftLinear, cf]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, driftLinear, cf, show (d0 (axis 1)).2 = 0 from hVx_zero]
      ring
  have hquad : HasDerivAt (deriv (fun xx => raw_n.drift chart_n m_n (axis xx))) (2 * cf.γ, 2 * cf.η) 0 := by
    have hsm1 : ContDiffAt ℝ ∞ (fun xx => raw_n.drift chart_n m_n (axis xx)) 0 :=
      hdrift_n_sm.atBase.comp (f := axis) 0 (contDiffAt_id.prodMk contDiffAt_const)
    have hsm2 : ContDiffAt ℝ ∞ (deriv (fun xx => raw_n.drift chart_n m_n (axis xx))) 0 := by
      have h1 : ContDiffAt ℝ ∞ (fun x : ℝ => fderiv ℝ (raw_n.drift chart_n m_n) (axis x) (axis 1)) 0 :=
        ((hdrift_n_sm.atBase.fderiv_right (by simp)).comp (f := axis) 0
          (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
      refine h1.congr_of_eventuallyEq ?_
      have hax_t : Tendsto axis (𝓝 0) (𝓝 (0 : Sect)) := (continuous_id.prodMk continuous_const).tendsto 0
      filter_upwards [hax_t.eventually hdrift_n_sm] with x hx
      exact ((hx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0 : Plane)))).deriv
    have hd := (hsm2.differentiableAt (by simp)).hasDerivAt
    have he : deriv (deriv (fun xx => raw_n.drift chart_n m_n (axis xx))) 0 = (2 * cf.γ, 2 * cf.η) :=
      Prod.ext (by dsimp only [cf, d2]; ring) (by dsimp only [cf, d2]; ring)
    rwa [he] at hd
  refine ⟨chart_n, raw_n, m_n, cf, hfast_n, hfold_n, hbal_n, hm_n_sm, hm_n_rim, hm_n_bend, hm_n_sheet, hlin, hquad,
    rfl, rfl,
    fun ms => Prod.ext rfl (by simp [chart_n, M_c, c]),
    fun arg => by simp [chart_n, M_ci, c],
    rfl, rfl,
    fun arg => by simp [raw_n, M_ci, c],
    rfl, rfl,
    hm_g.solves.mono fun _ h => sub_eq_zero.mp h,
    fun hall => by
      have hpair_t : Tendsto (fun pair : LayerArg × ℝ =>
          ((pair.1.1, (pair.1.2.1, M_ci pair.1.2.2)), pair.2)) (𝓝 (0, cyc.period)) (𝓝 (0, cyc.period)) := by
        have hc : Continuous (fun pair : LayerArg × ℝ =>
            ((pair.1.1, (pair.1.2.1, M_ci pair.1.2.2)), pair.2)) :=
          (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
            (M_ci.continuous.comp continuous_fst.snd.snd))).prodMk continuous_snd
        exact (hc.tendsto (0, cyc.period)).trans (by
          change 𝓝 ((0, (0, M_ci 0)), cyc.period) ≤ 𝓝 (0, cyc.period)
          rw [map_zero]; rfl)
      filter_upwards [hpair_t.eventually hall] with pair hall_old path hpath hcut
      exact hall_old path hpath hcut⟩

/-- Bundle holding the base normalized coordinates `(chart, raw, m)` from `normalized_of_fold`. -/
structure FoldBase {sys : System} (cyc : Cycle sys) where
  chart : Chart
  raw : Raw
  m : Sect → ℝ
  data : FastData cyc chart raw
  smoothInt : SmoothNear raw.integral 0
  fold : CanonicalFold cyc chart raw
  smoothM : SmoothNear m 0
  rim : ∀ᶠ args in 𝓝 (0 : Plane), m (0, args) = 0 ∧ fderiv ℝ m (0, args) (axis 1) = 0
  bend : HasDerivAt (deriv (fun xx => m (axis xx))) (-1) 0
  onSheet : ∀ᶠ args in 𝓝 (0 : Sect),
    let pt := raw.point chart (sheet m args)
    raw.disp pt = 0 ∧ Real.log (1 + raw.dr pt) = args.1

/-- Deterministic base normalization of a canonical fold. -/
def foldBaseNorm {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    (hf : CanonicalFold cyc chart raw) : FoldBase cyc :=
  let h := normalized_of_fold hf
  let cn := h.choose
  let rn := h.choose_spec.choose
  let m := h.choose_spec.choose_spec.choose
  let hs := h.choose_spec.choose_spec.choose_spec
  { chart := cn
    raw := rn
    m := m
    data := hs.1
    smoothInt := hs.2.1
    fold := ⟨hs.1, hs.2.1,
      by rw [hs.2.2.2.2.2.1]; exact hf.disp0,
      by change fderiv ℝ rn.disp 0 (0, 1) = 0; rw [hs.2.2.2.2.2.1]; exact hf.dr0,
      by change fderiv ℝ (fun a => fderiv ℝ rn.disp a (0, 1)) 0 (0, 1) ≠ 0
         rw [hs.2.2.2.2.2.1]; exact hf.drr0,
      by rw [hs.2.2.2.2.2.1]; exact hf.transSlow,
      by rw [hs.2.2.2.2.2.2.1]; exact hf.balanced⟩
    smoothM := hs.2.2.2.2.2.2.2.1
    rim := hs.2.2.2.2.2.2.2.2.1
    bend := hs.2.2.2.2.2.2.2.2.2.1
    onSheet := hs.2.2.2.2.2.2.2.2.2.2.1 }

/-- Bundle holding the fully normalized (base + §2.1 shear) coordinates and intrinsic `cf`. -/
structure FoldSheared {sys : System} (cyc : Cycle sys) where
  chart : Chart
  raw : Raw
  m : Sect → ℝ
  cf : Coeff
  data : FastData cyc chart raw
  fold : raw.disp 0 = 0 ∧ raw.dr 0 = 0 ∧ fderiv ℝ raw.dr 0 (0, 1) ≠ 0 ∧
    ∃ vec : Plane, fderiv ℝ raw.disp 0 ((0, vec), 0) ≠ 0
  balanced : raw.integral 0 = 0
  smoothM : SmoothNear m 0
  rim : ∀ᶠ args in 𝓝 (0 : Plane), m (0, args) = 0 ∧ fderiv ℝ m (0, args) (axis 1) = 0
  bend : HasDerivAt (deriv (fun xx => m (axis xx))) (-1) 0
  onSheet : ∀ᶠ args in 𝓝 (0 : Sect),
    let pt := raw.point chart (sheet m args)
    raw.disp pt = 0 ∧ Real.log (1 + raw.dr pt) = args.1
  linear : ∀ vec, fderiv ℝ (raw.drift chart m) 0 vec = driftLinear cf vec
  quadratic : HasDerivAt (deriv (fun xx => raw.drift chart m (axis xx))) (2 * cf.γ, 2 * cf.η) 0

theorem foldSheared_of_base {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    (hf : CanonicalFold cyc chart raw)
    (hUx : (fderiv ℝ ((foldBaseNorm hf).raw.drift (foldBaseNorm hf).chart (foldBaseNorm hf).m)
      0 (axis 1)).1 ≠ 0) : Nonempty (FoldSheared cyc) := by
  let b := foldBaseNorm hf
  obtain ⟨cn, rn, m, cf, hfd, hfn, hbal, hms, hrim, hbend, hsh, hlin, hquad, _⟩ :=
    shear_normalized b.fold b.smoothM b.rim b.bend b.onSheet hUx
  exact ⟨⟨cn, rn, m, cf, hfd, hfn, hbal, hms, hrim, hbend, hsh, hlin, hquad⟩⟩

/-- Deterministic sheared normalization of a canonical fold with `U_x(0) ≠ 0`. -/
def foldShearedNorm {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    (hf : CanonicalFold cyc chart raw)
    (hUx : (fderiv ℝ ((foldBaseNorm hf).raw.drift (foldBaseNorm hf).chart (foldBaseNorm hf).m)
      0 (axis 1)).1 ≠ 0) : FoldSheared cyc :=
  (foldSheared_of_base hf hUx).some

/-- Non-vacuous Definition 2.1 (simple type II crossing) stated purely for a reference cycle
`cyc : Cycle sys` using its canonical orthogonal section and the §2.1 coordinate normalization. -/
structure CycleSimpleII {sys : System} (cyc : Cycle sys) : Prop where
  fold : CanonicalFold cyc (canonChart (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0))) (canonRaw cyc)
  ux_ne : (fderiv ℝ ((foldBaseNorm fold).raw.drift (foldBaseNorm fold).chart (foldBaseNorm fold).m)
    0 (axis 1)).1 ≠ 0
  simple : (foldShearedNorm fold ux_ne).cf.simple

/-- Intrinsic drift coefficients extracted from the §2.1-normalized cycle coordinates. -/
def CycleSimpleII.coeff {sys : System} {cyc : Cycle sys} (h : CycleSimpleII cyc) : Coeff :=
  (foldShearedNorm h.fold h.ux_ne).cf

/-- Coordinate-existence bridge: any `CycleSimpleII cyc` yields normalized `(chart, raw, m)`
satisfying `SimpleII cyc chart raw m h.coeff`. -/
theorem CycleSimpleII.exists_simpleII {sys : System} {cyc : Cycle sys} (h : CycleSimpleII cyc) :
    ∃ (chart_n : Chart) (raw_n : Raw) (m : Sect → ℝ), SimpleII cyc chart_n raw_n m h.coeff := by
  let s := foldShearedNorm h.fold h.ux_ne
  exact ⟨s.chart, s.raw, s.m, s.data, s.fold, s.balanced, s.smoothM, s.rim, s.bend,
    s.onSheet, s.linear, s.quadratic, h.simple⟩

end ToralFSN
