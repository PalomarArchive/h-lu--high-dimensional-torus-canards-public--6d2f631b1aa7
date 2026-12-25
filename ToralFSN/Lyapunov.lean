module

public import ToralFSN.NormalForm
public import ToralFSN.Oscillatory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff ComplexConjugate
namespace ToralFSN

set_option linter.unusedSectionVars false

/-! ### Part 1: Finite-regularity implicit function theorem and calculus helpers -/

section CalcHelpers

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Local `C^k` zero graph, with uniqueness in a joint neighborhood. -/
structure ZeroGraphC (k : ℕ) (fn : E × V → V) (base : E × V) (branch : E → V) : Prop where
  initial : branch base.1 = base.2
  contDiff : ∀ᶠ par in 𝓝 base.1, ContDiffAt ℝ k branch par
  solves : ∀ᶠ par in 𝓝 base.1, fn (par, branch par) = 0
  unique : ∀ᶠ pt in 𝓝 base, fn pt = 0 ↔ branch pt.1 = pt.2

theorem implicit_near_C [CompleteSpace E] [CompleteSpace V] (k : ℕ) (hk : k ≠ 0)
    {fn : E × V → V} {base : E × V}
    (hs : ∀ᶠ pt in 𝓝 base, ContDiffAt ℝ k fn pt) (hz : fn base = 0)
    (hi : (fderiv ℝ fn base ∘L ContinuousLinearMap.inr ℝ E V).IsInvertible) :
    ∃ branch, ZeroGraphC k fn base branch := by
  have hn : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have hb : ContDiffAt ℝ k fn base := hs.self_of_nhds
  let branch := hb.implicitFunction hn hi
  have init : branch base.1 = base.2 := hb.implicitFunction_apply_self hn hi
  have sol : ∀ᶠ par in 𝓝 base.1, fn (par, branch par) = 0 := by
    simpa only [hz] using hb.eventually_apply_implicitFunction hn hi
  have unq : ∀ᶠ pt in 𝓝 base, fn pt = 0 ↔ branch pt.1 = pt.2 := by
    simpa only [hz] using hb.eventually_apply_eq_iff_implicitFunction hn hi
  refine ⟨branch, init, ?_, sol, unq⟩
  have hpair : Tendsto (fun par => (par, branch par)) (𝓝 base.1) (𝓝 base) := by
    have hc : ContinuousAt branch base.1 := (hb.contDiffAt_implicitFunction hn hi).continuousAt
    simpa only [init, id_eq, Prod.mk.eta] using (continuousAt_id.prodMk hc).tendsto
  have hd : ContinuousAt (fun pt => fderiv ℝ fn pt ∘L ContinuousLinearMap.inr ℝ E V) base :=
    (hb.continuousAt_fderiv hn).clm_comp continuousAt_const
  filter_upwards [sol, hpair.eventually hs, hpair.eventually unq.eventually_nhds,
    hpair.eventually (hd.eventually hi.eventually_nhds)] with par hp hsp hu hip
  let loc := hsp.implicitFunction hn hip
  have hloc : ContDiffAt ℝ k loc par := hsp.contDiffAt_implicitFunction hn hip
  have hl : loc par = branch par := hsp.implicitFunction_apply_self hn hip
  have hg : Tendsto (fun val => (val, loc val)) (𝓝 par) (𝓝 (par, branch par)) := by
    simpa only [hl, id_eq] using (continuousAt_id.prodMk hloc.continuousAt).tendsto
  apply hloc.congr_of_eventuallyEq
  filter_upwards [hg.eventually hu, hsp.eventually_apply_implicitFunction hn hip] with val huv hv
  exact huv.mp (hv.trans hp)

private lemma contDiffAt_quad_taylor [CompleteSpace E] {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) :
    (fun t : ℝ => f t - (f 0 + t • deriv f 0)) =O[𝓝 (0 : ℝ)] fun t => t ^ 2 := by
  have hd_nb : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f t := hf.eventually (by norm_num)
  have hd_c : ContinuousAt (deriv f) 0 :=
    ((hf.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const)
  have hdd : DifferentiableAt ℝ (deriv f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.clm_apply
      (differentiableAt_const (1 : ℝ))
  have hlin : (fun t : ℝ => deriv f t - deriv f 0) =O[𝓝 (0 : ℝ)] fun t => t := by
    simpa only [sub_zero] using hdd.isBigO_sub
  obtain ⟨C, hCpos, hC⟩ := hlin.exists_pos
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.mp (hd_nb.and hC.bound)
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  have htr : |t| < r := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
  have hd_s : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ : ℝ => f τ - f 0 - τ • deriv f 0) (deriv f s - deriv f 0) s := by
    intro s hs
    have hsm : |s| ≤ |t| := by
      rcases le_total 0 t with h0 | h0
      · rw [Set.uIcc_of_le h0] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
      · rw [Set.uIcc_of_ge h0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
    have hds : dist s 0 < r := by rw [dist_zero_right, Real.norm_eq_abs]; linarith
    have hdf : HasDerivAt f (deriv f s) s := ((hrb hds).1.differentiableAt (by norm_num)).hasDerivAt
    exact ((hdf.sub_const (f 0)).sub ((hasDerivAt_id s).smul_const (deriv f 0))).congr_deriv (by simp)
  have hc_s : ContinuousOn (fun s : ℝ => deriv f s - deriv f 0) (Set.uIcc 0 t) := by
    intro s hs
    have hsm : |s| ≤ |t| := by
      rcases le_total 0 t with h0 | h0
      · rw [Set.uIcc_of_le h0] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
      · rw [Set.uIcc_of_ge h0] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
    have hds : dist s 0 < r := by rw [dist_zero_right, Real.norm_eq_abs]; linarith
    have hcs : ContinuousAt (deriv f) s :=
      ((hrb hds).1.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const
    exact (hcs.sub continuousAt_const).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_s hc_s.intervalIntegrable
  have hval : f t - (f 0 + t • deriv f 0) = ∫ s in (0 : ℝ)..t, (deriv f s - deriv f 0) := by
    have : f t - (f 0 + t • deriv f 0) = (f t - f 0 - t • deriv f 0) - (f 0 - f 0 - (0 : ℝ) • deriv f 0) := by
      simp [sub_add_eq_sub_sub]
    rw [this, hftc]
  rw [hval, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
  have hle : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖deriv f s - deriv f 0‖ ≤ C * |t| := by
    intro s hs
    have hsi := Set.uIoc_subset_uIcc hs
    have hsm : |s| ≤ |t| := by
      rcases le_total 0 t with h0 | h0
      · rw [Set.uIcc_of_le h0] at hsi
        rw [abs_of_nonneg hsi.1, abs_of_nonneg h0]; exact hsi.2
      · rw [Set.uIcc_of_ge h0] at hsi
        rw [abs_of_nonpos hsi.2, abs_of_nonpos h0]; linarith [hsi.1]
    have hds : dist s 0 < r := by rw [dist_zero_right, Real.norm_eq_abs]; linarith
    calc ‖deriv f s - deriv f 0‖ ≤ C * ‖s‖ := (hrb hds).2
      _ = C * |s| := by rw [Real.norm_eq_abs]
      _ ≤ C * |t| := mul_le_mul_of_nonneg_left hsm hCpos.le
  calc ‖∫ s in (0 : ℝ)..t, (deriv f s - deriv f 0)‖
      ≤ (C * |t|) * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hle
    _ = C * |t| ^ 2 := by rw [sub_zero]; ring
    _ = C * t ^ 2 := by rw [sq_abs]

private lemma contDiffAt_even_sub_isBigO_sq {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (heven : ∀ᶠ x : ℝ in 𝓝 0, f (-x) = f x) :
    deriv f 0 = 0 ∧ (fun x : ℝ => f x - f 0) =O[𝓝 (0 : ℝ)] fun x => x ^ 2 := by
  have h1 : HasDerivAt f (deriv f 0) 0 := (hf.differentiableAt (by norm_num)).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ => f (-x)) (-deriv f 0) 0 := by
    have h1' : HasDerivAt f (deriv f 0) (-0) := by simpa using h1
    simpa [Function.comp_def] using h1'.comp (0 : ℝ) (hasDerivAt_neg 0)
  have h3 : HasDerivAt f (-deriv f 0) 0 := h2.congr_of_eventuallyEq (heven.mono fun _ h => h.symm)
  have hd0 : deriv f 0 = 0 := by linarith [h1.unique h3]
  refine ⟨hd0, ?_⟩
  simpa [hd0] using contDiffAt_quad_taylor hf

private lemma hasDerivAt_of_comp_sq_isBigO {f : ℝ → ℝ} {c : ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (h0 : f 0 = 0)
    (hO : (fun r : ℝ => f (r ^ 2) - c * r ^ 2) =O[𝓝 (0 : ℝ)] fun r => r ^ 4) :
    HasDerivAt f c 0 := by
  have hd : HasDerivAt f (deriv f 0) 0 := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hq : (fun t : ℝ => f t - deriv f 0 * t) =O[𝓝 (0 : ℝ)] fun t => t ^ 2 := by
    have h1 := contDiffAt_quad_taylor hf
    exact h1.congr (fun t => by simp [h0, smul_eq_mul, mul_comm]) (fun _ => rfl)
  have hsq_t : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2 : Continuous fun r : ℝ => r ^ 2).tendsto 0
  have hq_r : (fun r : ℝ => f (r ^ 2) - deriv f 0 * r ^ 2) =O[𝓝 (0 : ℝ)] fun r => r ^ 4 := by
    have h := hq.comp_tendsto hsq_t
    exact h.congr (fun _ => rfl) (fun r => by dsimp only [Function.comp_apply]; ring)
  have hdiff : (fun r : ℝ => (c - deriv f 0) * r ^ 2) =O[𝓝 (0 : ℝ)] fun r => r ^ 4 :=
    (hq_r.sub hO).congr (fun r => by ring) (fun _ => rfl)
  have hceq : c - deriv f 0 = 0 := by
    obtain ⟨C, hCpos, hC⟩ := hdiff.exists_pos
    by_contra hne
    have hlt : 0 < |c - deriv f 0| := abs_pos.mpr hne
    have hsm : ∀ᶠ r : ℝ in 𝓝 0, C * r ^ 2 < |c - deriv f 0| := by
      have hc : ContinuousAt (fun r : ℝ => C * r ^ 2) 0 := by fun_prop
      exact hc.eventually (by simpa using gt_mem_nhds hlt)
    have hpick : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [eventually_mem_nhdsWithin, hsm.filter_mono nhdsWithin_le_nhds,
        hC.bound.filter_mono nhdsWithin_le_nhds] with r hr hsm' hbd
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r),
        abs_of_nonneg (by positivity : 0 ≤ r ^ 4)] at hbd
      have h1 : |c - deriv f 0| * r ^ 2 ≤ (C * r ^ 2) * r ^ 2 := by linarith
      have h2 : |c - deriv f 0| ≤ C * r ^ 2 := le_of_mul_le_mul_right h1 (sq_pos_of_pos hr)
      linarith
    have hpick : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [eventually_mem_nhdsWithin, hsm.filter_mono nhdsWithin_le_nhds,
        hC.bound.filter_mono nhdsWithin_le_nhds] with r hr hsm' hbd
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r),
        abs_of_nonneg (by positivity : 0 ≤ r ^ 4)] at hbd
      have h1 : |c - deriv f 0| * r ^ 2 ≤ (C * r ^ 2) * r ^ 2 := by linarith
      have h2 : |c - deriv f 0| ≤ C * r ^ 2 := le_of_mul_le_mul_right h1 (sq_pos_of_pos hr)
      linarith
    exact (nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))).ne (by simpa only [eventually_false_iff_eq_bot] using hpick)
  have hdeq : deriv f 0 = c := by linarith
  rwa [hdeq] at hd

private lemma eq_zero_of_mul_pow_isBigO {v : E} {n : ℕ}
    (h : (fun t : ℝ => t ^ n • v) =O[𝓝 (0 : ℝ)] fun t => t ^ (n + 1)) : v = 0 := by
  by_contra hne
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
  obtain ⟨C, hCpos, hC⟩ := h.exists_pos
  have hsm : ∀ᶠ t : ℝ in 𝓝 0, C * |t| < ‖v‖ := by
    have hc : ContinuousAt (fun t : ℝ => C * |t|) 0 := by fun_prop
    exact hc.eventually (by simpa using gt_mem_nhds hpos)
  have hf : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [eventually_mem_nhdsWithin, hsm.filter_mono nhdsWithin_le_nhds,
      hC.bound.filter_mono nhdsWithin_le_nhds] with t ht hsm' hbd
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht n),
      Real.norm_eq_abs, abs_of_pos (pow_pos ht (n + 1))] at hbd
    rw [abs_of_pos ht] at hsm'
    have h1 : t ^ n * ‖v‖ ≤ t ^ n * (C * t) := by
      calc t ^ n * ‖v‖ ≤ C * t ^ (n + 1) := hbd
        _ = t ^ n * (C * t) := by ring
    have h2 : ‖v‖ ≤ C * t := le_of_mul_le_mul_left h1 (pow_pos ht n)
    linarith
  exact (nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))).ne (by simpa only [eventually_false_iff_eq_bot] using hf)

private lemma iteratedDeriv_eq_of_sub_isBigO_pow4 [CompleteSpace E] {f g : ℝ → E}
    (hf : ContDiffAt ℝ 4 f 0) (hg : ContDiffAt ℝ 4 g 0)
    (hO : (fun t : ℝ => f t - g t) =O[𝓝 (0 : ℝ)] fun t => t ^ 4) :
    iteratedDeriv 2 f 0 = iteratedDeriv 2 g 0 ∧ iteratedDeriv 3 f 0 = iteratedDeriv 3 g 0 := by
  let h : ℝ → E := fun t => f t - g t
  have hh : ContDiffAt ℝ 4 h 0 := hf.sub hg
  have hO3 : (fun t : ℝ => h t - (h 0 + t • iteratedDeriv 1 h 0 +
      (t ^ 2 / 2) • iteratedDeriv 2 h 0 + (t ^ 3 / 6) • iteratedDeriv 3 h 0))
      =O[𝓝 (0 : ℝ)] fun t => t ^ 4 := by
    have hcont4 : ContinuousAt (fun x : ℝ => ‖iteratedFDeriv ℝ 4 h x‖) 0 :=
      (hh.continuousAt_iteratedFDeriv (by norm_num : ((4 : ℕ) : ℕ∞ω) ≤ 4)).norm
    let M : ℝ := ‖iteratedFDeriv ℝ 4 h 0‖ + 1
    obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.mp
      ((hh.eventually (by norm_num)).and (hcont4.eventually (gt_mem_nhds (lt_add_one _))))
    refine IsBigO.of_bound (M / 6) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    have htr : |t| < r := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    have ht_eq := map_add_eq_sum_add_integral_iteratedFDeriv (n := 3) (f := h) (x := 0) (y := t)
      (fun s hs => by
        have hds : dist (0 + s • t) 0 < r := by
          rw [zero_add, dist_zero_right, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans_lt htr
        exact (hrb hds).1.of_le (by norm_num))
    have hsum : ∑ i ∈ Finset.range 4,
        (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i h 0 (fun _ => t) =
        h 0 + t • iteratedDeriv 1 h 0 + (t ^ 2 / 2) • iteratedDeriv 2 h 0 +
          (t ^ 3 / 6) • iteratedDeriv 3 h 0 := by
      have hid : ∀ k : ℕ, iteratedFDeriv ℝ k h 0 (fun _ => t) = t ^ k • iteratedDeriv k h 0 := fun k => by
        rw [iteratedDeriv_eq_iteratedFDeriv]
        have := (iteratedFDeriv ℝ k h 0).map_smul_univ (fun _ : Fin k => t) (fun _ => (1 : ℝ))
        simpa [smul_eq_mul, Finset.prod_const, Finset.card_fin] using this
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        hid, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        show Nat.factorial 3 = 6 by norm_num, Nat.cast_one, Nat.cast_ofNat, inv_one,
        pow_zero, pow_one, iteratedDeriv_zero, smul_smul, div_eq_mul_inv]
      have h1_eq' : (2 : ℝ)⁻¹ * t ^ 2 = t ^ 2 / 2 := by ring
      have h2_eq' : (6 : ℝ)⁻¹ * t ^ 3 = t ^ 3 / 6 := by ring
      rw [mul_one, one_mul, one_smul, h1_eq', h2_eq']
      simp only [div_eq_mul_inv]
    rw [zero_add, hsum] at ht_eq
    have hrem_eq : h t - (h 0 + t • iteratedDeriv 1 h 0 + (t ^ 2 / 2) • iteratedDeriv 2 h 0 +
        (t ^ 3 / 6) • iteratedDeriv 3 h 0) =
        (6 : ℝ)⁻¹ • ∫ s in (0 : ℝ)..1, (1 - s) ^ 3 • iteratedFDeriv ℝ 4 h (s • t) (fun _ => t) := by
      have h3f : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [ht_eq]; simp [h3f]
    rw [hrem_eq, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (6 : ℝ)⁻¹),
      Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
    have hbd_s : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - s) ^ 3 • iteratedFDeriv ℝ 4 h (s • t) (fun _ => t)‖ ≤ M * t ^ 4 := fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hds : dist (s • t) 0 < r := by
        rw [dist_zero_right, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans_lt htr
      have hml := (iteratedFDeriv ℝ 4 h (s • t)).le_opNorm (fun _ => t)
      have htn4 : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      simp only [Finset.prod_const, Finset.card_fin, Real.norm_eq_abs, htn4] at hml
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith [hs.2]) 3)]
      have ht4_nn : 0 ≤ t ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg (t ^ 2)
      have hbd1 : (1 - s) ^ 3 ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
      have hbd2 : ‖iteratedFDeriv ℝ 4 h (s • t) (fun _ => t)‖ ≤ M * t ^ 4 :=
        hml.trans (mul_le_mul_of_nonneg_right (hrb hds).2.le ht4_nn)
      have h1_nn : 0 ≤ (1 - s) ^ 3 := pow_nonneg (by linarith [hs.2]) 3
      calc (1 - s) ^ 3 * ‖iteratedFDeriv ℝ 4 h (s • t) (fun _ => t)‖
          ≤ 1 * (M * t ^ 4) := mul_le_mul hbd1 hbd2 (norm_nonneg _) zero_le_one
        _ = M * t ^ 4 := one_mul _
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_s
    simp only [sub_zero, abs_one, mul_one] at hint
    have : (6 : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..1, (1 - s) ^ 3 • iteratedFDeriv ℝ 4 h (s • t) (fun _ => t)‖ ≤
        (6 : ℝ)⁻¹ * (M * t ^ 4) := mul_le_mul_of_nonneg_left hint (by positivity)
    linarith
  have hpoly : (fun t : ℝ => h 0 + t • iteratedDeriv 1 h 0 +
      (t ^ 2 / 2) • iteratedDeriv 2 h 0 + (t ^ 3 / 6) • iteratedDeriv 3 h 0)
      =O[𝓝 (0 : ℝ)] fun t => t ^ 4 :=
    (hO.sub hO3).congr (fun t => by dsimp only [h]; rw [sub_sub_cancel]) (fun _ => rfl)
  have h0_eq : h 0 = 0 := by
    have ht : Tendsto (fun t : ℝ => h 0 + t • iteratedDeriv 1 h 0 +
        (t ^ 2 / 2) • iteratedDeriv 2 h 0 + (t ^ 3 / 6) • iteratedDeriv 3 h 0) (𝓝 0) (𝓝 (h 0)) := by
      have hc : Continuous (fun t : ℝ => h 0 + t • iteratedDeriv 1 h 0 +
          (t ^ 2 / 2) • iteratedDeriv 2 h 0 + (t ^ 3 / 6) • iteratedDeriv 3 h 0) := by fun_prop
      simpa using hc.tendsto 0
    have hz : Tendsto (fun t : ℝ => h 0 + t • iteratedDeriv 1 h 0 +
        (t ^ 2 / 2) • iteratedDeriv 2 h 0 + (t ^ 3 / 6) • iteratedDeriv 3 h 0) (𝓝 0) (𝓝 0) :=
      hpoly.trans_tendsto (by simpa using (continuous_pow 4 : Continuous fun t : ℝ => t ^ 4).tendsto 0)
    exact tendsto_nhds_unique ht hz
  have hpow_le : ∀ {m k : ℕ}, m ≤ k → (fun t : ℝ => t ^ k) =O[𝓝 (0 : ℝ)] fun t => t ^ m := by
    intro m k hmk
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have h1 : |t| ≤ 1 := by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht; exact ht.le
    rw [one_mul, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_of_le_one (abs_nonneg t) h1 hmk
  have h1_eq : iteratedDeriv 1 h 0 = 0 := by
    have h2t : (fun t : ℝ => (t ^ 2 / 2) • iteratedDeriv 2 h 0) =O[𝓝 (0 : ℝ)] fun t => t ^ 2 :=
      IsBigO.of_bound (‖iteratedDeriv 2 h 0‖ / 2) (Eventually.of_forall fun t => by
        rw [norm_smul, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num, Real.norm_eq_abs]; ring_nf; rfl)
    have h3t : (fun t : ℝ => (t ^ 3 / 6) • iteratedDeriv 3 h 0) =O[𝓝 (0 : ℝ)] fun t => t ^ 2 :=
      (IsBigO.of_bound (‖iteratedDeriv 3 h 0‖ / 6) (Eventually.of_forall fun t => by
        rw [norm_smul, Real.norm_eq_abs, abs_div, show |(6 : ℝ)| = 6 by norm_num, Real.norm_eq_abs]; ring_nf; rfl)).trans
        (hpow_le (by omega : 2 ≤ 3))
    have h1O : (fun t : ℝ => t ^ 1 • iteratedDeriv 1 h 0) =O[𝓝 (0 : ℝ)] fun t => t ^ 2 :=
      ((hpoly.trans (hpow_le (by omega : 2 ≤ 4))).sub (h2t.add h3t)).congr
        (fun t => by rw [h0_eq]; simp) (fun _ => rfl)
    exact eq_zero_of_mul_pow_isBigO h1O
  have h2_eq : iteratedDeriv 2 h 0 = 0 := by
    have h3O : (fun t : ℝ => (t ^ 3 / 6) • iteratedDeriv 3 h 0) =O[𝓝 (0 : ℝ)] fun t => t ^ 3 :=
      IsBigO.of_bound (‖iteratedDeriv 3 h 0‖ / 6) (Eventually.of_forall fun t => by
        rw [norm_smul, Real.norm_eq_abs, abs_div, show |(6 : ℝ)| = 6 by norm_num, Real.norm_eq_abs]; ring_nf; rfl)
    have h2O : (fun t : ℝ => t ^ 2 • iteratedDeriv 2 h 0) =O[𝓝 (0 : ℝ)] fun t => t ^ 3 := by
      have hp := (hpoly.trans (hpow_le (by omega : 3 ≤ 4))).sub h3O
      have h2half : (fun t : ℝ => (t ^ 2 / 2) • iteratedDeriv 2 h 0) =O[𝓝 (0 : ℝ)] fun t => t ^ 3 :=
        hp.congr (fun t => by rw [h0_eq, h1_eq]; simp) (fun _ => rfl)
      exact (h2half.const_smul_left (2 : ℝ)).congr
        (fun t => by dsimp only [Pi.smul_apply]; rw [smul_smul]; congr 1; ring) (fun _ => rfl)
    exact eq_zero_of_mul_pow_isBigO h2O
  have h3_eq : iteratedDeriv 3 h 0 = 0 := by
    have h3half : (fun t : ℝ => (t ^ 3 / 6) • iteratedDeriv 3 h 0) =O[𝓝 (0 : ℝ)] fun t => t ^ 4 :=
      hpoly.congr (fun t => by rw [h0_eq, h1_eq, h2_eq]; simp) (fun _ => rfl)
    exact eq_zero_of_mul_pow_isBigO
      ((h3half.const_smul_left (6 : ℝ)).congr
        (fun t => by dsimp only [Pi.smul_apply]; rw [smul_smul]; congr 1; ring) (fun _ => rfl))
  have hs2 : iteratedDeriv 2 h 0 = iteratedDeriv 2 f 0 - iteratedDeriv 2 g 0 := by
    dsimp only [h]; exact iteratedDeriv_sub (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
  have hs3 : iteratedDeriv 3 h 0 = iteratedDeriv 3 f 0 - iteratedDeriv 3 g 0 := by
    dsimp only [h]; exact iteratedDeriv_sub (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
  exact ⟨sub_eq_zero.mp (hs2 ▸ h2_eq), sub_eq_zero.mp (hs3 ▸ h3_eq)⟩

private lemma second_symm {F : E → V} {u₀ : E} (hF : ContDiffAt ℝ 2 F u₀) (u v : E) :
    second F u₀ u v = second F u₀ v u :=
  (hF.isSymmSndFDerivAt (by simp)).eq u v

private lemma thirdDiff_symm_01 {F : E → V} {u₀ : E} (hF : ContDiffAt ℝ 3 F u₀) (u v w : E) :
    thirdDiff F u₀ u v w = thirdDiff F u₀ v u w := by
  have hd : ContDiffAt ℝ 2 (fderiv ℝ F) u₀ := hF.fderiv_right (m := 2) (by norm_num)
  have h := (hd.isSymmSndFDerivAt (by simp)).eq u v
  exact DFunLike.congr_fun h w

private lemma thirdDiff_symm_12 {F : E → V} {u₀ : E} (hF : ContDiffAt ℝ 3 F u₀) (u v w : E) :
    thirdDiff F u₀ u v w = thirdDiff F u₀ u w v := by
  have hnb : ∀ᶠ x in 𝓝 u₀, ContDiffAt ℝ 2 F x := (hF.eventually (by norm_num)).mono fun _ hx => hx.of_le (by norm_num)
  have heq : (fun x => second F x v w) =ᶠ[𝓝 u₀] fun x => second F x w v :=
    hnb.mono fun x hx => second_symm hx v w
  have hs_d : DifferentiableAt ℝ (second F) u₀ :=
    (hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num) |>.differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun x => second F x v w) ((ContinuousLinearMap.apply ℝ V w).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] V) v).comp (thirdDiff F u₀))) u₀ :=
    ((hs_d.hasFDerivAt.clm_apply (hasFDerivAt_const v u₀)).clm_apply (hasFDerivAt_const w u₀)).congr_fderiv (by
      ext u; simp [thirdDiff])
  have h2 : HasFDerivAt (fun x => second F x w v) ((ContinuousLinearMap.apply ℝ V v).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] V) w).comp (thirdDiff F u₀))) u₀ :=
    ((hs_d.hasFDerivAt.clm_apply (hasFDerivAt_const w u₀)).clm_apply (hasFDerivAt_const v u₀)).congr_fderiv (by
      ext u; simp [thirdDiff])
  exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq heq)) u

private lemma iteratedDeriv_comp_le3 {F : E → V} {γ : ℝ → E}
    (hF : ContDiffAt ℝ 3 F (γ 0)) (hγ : ContDiffAt ℝ 3 γ 0) :
    iteratedDeriv 2 (F ∘ γ) 0 =
      second F (γ 0) (deriv γ 0) (deriv γ 0) + fderiv ℝ F (γ 0) (iteratedDeriv 2 γ 0) ∧
    iteratedDeriv 3 (F ∘ γ) 0 =
      thirdDiff F (γ 0) (deriv γ 0) (deriv γ 0) (deriv γ 0) +
      (3 : ℝ) • second F (γ 0) (deriv γ 0) (iteratedDeriv 2 γ 0) +
      fderiv ℝ F (γ 0) (iteratedDeriv 3 γ 0) := by
  have hγ_t : Tendsto γ (𝓝 0) (𝓝 (γ 0)) := hγ.continuousAt.tendsto
  have hd1_eq : deriv (F ∘ γ) =ᶠ[𝓝 0] fun t => fderiv ℝ F (γ t) (deriv γ t) := by
    filter_upwards [hγ.eventually (by norm_num), hγ_t.eventually (hF.eventually (by norm_num))] with t hγt hFt
    exact ((hFt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (hγt.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd2_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (deriv (F ∘ γ))
      (second F (γ t) (deriv γ t) (deriv γ t) + fderiv ℝ F (γ t) (iteratedDeriv 2 γ t)) t := by
    filter_upwards [hγ.eventually (by norm_num), hγ_t.eventually (hF.eventually (by norm_num)),
      hd1_eq.eventually_nhds] with t hγt hFt heqt
    have hγ1 : HasDerivAt γ (deriv γ t) t := (hγt.differentiableAt (by norm_num)).hasDerivAt
    have hγ2 : HasDerivAt (deriv γ) (iteratedDeriv 2 γ t) t := by
      have hdd := ((hγt.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num) |>.clm_apply
        (differentiableAt_const (1 : ℝ))).hasDerivAt
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hdd
    have hFd : HasFDerivAt (fderiv ℝ F) (second F (γ t)) (γ t) :=
      ((hFt.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have hDF : HasDerivAt (fun s => fderiv ℝ F (γ s)) (second F (γ t) (deriv γ t)) t :=
      hFd.comp_hasDerivAt t hγ1
    exact (hDF.clm_apply hγ2).congr_of_eventuallyEq heqt
  have h2_eq : iteratedDeriv 2 (F ∘ γ) =ᶠ[𝓝 0]
      fun t => second F (γ t) (deriv γ t) (deriv γ t) + fderiv ℝ F (γ t) (iteratedDeriv 2 γ t) :=
    hd2_ev.mono fun t ht => by rw [iteratedDeriv_succ, iteratedDeriv_one, ht.deriv]
  have h2_0 : iteratedDeriv 2 (F ∘ γ) 0 =
      second F (γ 0) (deriv γ 0) (deriv γ 0) + fderiv ℝ F (γ 0) (iteratedDeriv 2 γ 0) :=
    h2_eq.self_of_nhds
  -- Now differentiate once more at t = 0
  have hγ0 : HasDerivAt γ (deriv γ 0) 0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hγ1_d : HasDerivAt (deriv γ) (iteratedDeriv 2 γ 0) 0 := by
    have hdd := ((hγ.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num) |>.clm_apply
      (differentiableAt_const (1 : ℝ))).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hdd
  have hγ2_d : HasDerivAt (iteratedDeriv 2 γ) (iteratedDeriv 3 γ 0) 0 := by
    have hd2_sm : ContDiffAt ℝ 1 (iteratedDeriv 2 γ) 0 := by
      have h1 := ((hγ.fderiv_right (m := 2) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ))))
      have h2 := (h1.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [iteratedDeriv_succ, iteratedDeriv_one])
    simpa only [iteratedDeriv_succ] using (hd2_sm.differentiableAt (by norm_num)).hasDerivAt
  have hSd : HasDerivAt (fun t => second F (γ t)) (thirdDiff F (γ 0) (deriv γ 0)) 0 :=
    (((hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hγ0
  have hFd : HasDerivAt (fun t => fderiv ℝ F (γ t)) (second F (γ 0) (deriv γ 0)) 0 :=
    ((hF.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hγ0
  have hA := (hSd.clm_apply hγ1_d).clm_apply hγ1_d
  have hB := hFd.clm_apply hγ2_d
  have h3 := (hA.add hB).congr_of_eventuallyEq h2_eq
  have hsym := second_symm (hF.of_le (by norm_num)) (iteratedDeriv 2 γ 0) (deriv γ 0)
  refine ⟨h2_0, ?_⟩
  rw [iteratedDeriv_succ, h3.deriv]
  simp only [add_apply, hsym, show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, one_smul]; abel

end CalcHelpers

/-! ### Part 2: Complexification of `Sect`, `CriticalEigData`, and `firstLyapunov` -/

abbrev SectC := ℂ × ℂ × ℂ

def ofRealSect (v : Sect) : SectC := (v.1, v.2.1, v.2.2)

def conjSect (v : SectC) : SectC := (conj v.1, conj v.2.1, conj v.2.2)

def reSect (v : SectC) : Sect := (v.1.re, v.2.1.re, v.2.2.re)

def imSect (v : SectC) : Sect := (v.1.im, v.2.1.im, v.2.2.im)

private lemma sectC_ext {u v : SectC} (h1 : u.1 = v.1) (h2 : u.2.1 = v.2.1) (h3 : u.2.2 = v.2.2) :
    u = v := Prod.ext h1 (Prod.ext h2 h3)

@[simp] lemma ofRealSect_zero : ofRealSect 0 = 0 := rfl

@[simp] lemma reSect_fst (v : SectC) : (reSect v).1 = v.1.re := rfl
@[simp] lemma reSect_snd_fst (v : SectC) : (reSect v).2.1 = v.2.1.re := rfl
@[simp] lemma reSect_snd_snd (v : SectC) : (reSect v).2.2 = v.2.2.re := rfl
@[simp] lemma imSect_fst (v : SectC) : (imSect v).1 = v.1.im := rfl
@[simp] lemma imSect_snd_fst (v : SectC) : (imSect v).2.1 = v.2.1.im := rfl
@[simp] lemma imSect_snd_snd (v : SectC) : (imSect v).2.2 = v.2.2.im := rfl

@[simp] lemma ofRealSect_sub (u v : Sect) : ofRealSect (u - v) = ofRealSect u - ofRealSect v :=
  sectC_ext (by simp [ofRealSect]) (by simp [ofRealSect]) (by simp [ofRealSect])

@[simp] lemma ofRealSect_neg (v : Sect) : ofRealSect (-v) = -ofRealSect v :=
  sectC_ext (by simp [ofRealSect]) (by simp [ofRealSect]) (by simp [ofRealSect])

@[simp] lemma ofRealSect_add (u v : Sect) : ofRealSect (u + v) = ofRealSect u + ofRealSect v := by
  exact sectC_ext (by simp [ofRealSect]) (by simp [ofRealSect]) (by simp [ofRealSect])

@[simp] lemma ofRealSect_smul (r : ℝ) (v : Sect) : ofRealSect (r • v) = (r : ℂ) • ofRealSect v := by
  exact sectC_ext (by simp [ofRealSect]) (by simp [ofRealSect]) (by simp [ofRealSect])

lemma ofRealSect_eq_re_im (v : SectC) : v = ofRealSect (reSect v) + Complex.I • ofRealSect (imSect v) := by
  apply sectC_ext <;> apply Complex.ext <;> simp [ofRealSect, reSect, imSect]

lemma conjSect_eq_re_im (v : SectC) : conjSect v = ofRealSect (reSect v) - Complex.I • ofRealSect (imSect v) := by
  apply sectC_ext <;> apply Complex.ext <;> simp [conjSect, ofRealSect, reSect, imSect]

@[simp] lemma conjSect_add (u v : SectC) : conjSect (u + v) = conjSect u + conjSect v :=
  sectC_ext (by simp [conjSect]) (by simp [conjSect]) (by simp [conjSect])

@[simp] lemma conjSect_sub (u v : SectC) : conjSect (u - v) = conjSect u - conjSect v :=
  sectC_ext (by simp [conjSect]) (by simp [conjSect]) (by simp [conjSect])

@[simp] lemma conjSect_smul (c : ℂ) (v : SectC) : conjSect (c • v) = conj c • conjSect v :=
  sectC_ext (by simp [conjSect]) (by simp [conjSect]) (by simp [conjSect])

@[simp] lemma conjSect_conjSect (v : SectC) : conjSect (conjSect v) = v :=
  sectC_ext (by simp [conjSect]) (by simp [conjSect]) (by simp [conjSect])

@[simp] lemma conjSect_ofReal (v : Sect) : conjSect (ofRealSect v) = ofRealSect v :=
  sectC_ext (by simp [conjSect, ofRealSect]) (by simp [conjSect, ofRealSect]) (by simp [conjSect, ofRealSect])

/-- `ℂ`-linear extension of a real linear map `Sect →L[ℝ] Sect`. -/
def ext1 (A : Sect →L[ℝ] Sect) (v : SectC) : SectC :=
  ofRealSect (A (reSect v)) + Complex.I • ofRealSect (A (imSect v))

/-- `ℂ`-bilinear extension of a real bilinear map `Sect →L[ℝ] Sect →L[ℝ] Sect`. -/
def ext2 (B : Sect →L[ℝ] Sect →L[ℝ] Sect) (u v : SectC) : SectC :=
  (ofRealSect (B (reSect u) (reSect v)) - ofRealSect (B (imSect u) (imSect v))) +
  Complex.I • (ofRealSect (B (reSect u) (imSect v)) + ofRealSect (B (imSect u) (reSect v)))

/-- `ℂ`-trilinear extension of a real trilinear map `Sect →L[ℝ] Sect →L[ℝ] Sect →L[ℝ] Sect`. -/
def ext3 (C : Sect →L[ℝ] Sect →L[ℝ] Sect →L[ℝ] Sect) (u v w : SectC) : SectC :=
  (ofRealSect (C (reSect u) (reSect v) (reSect w))
    - ofRealSect (C (reSect u) (imSect v) (imSect w))
    - ofRealSect (C (imSect u) (reSect v) (imSect w))
    - ofRealSect (C (imSect u) (imSect v) (reSect w))) +
  Complex.I • (ofRealSect (C (reSect u) (reSect v) (imSect w))
    + ofRealSect (C (reSect u) (imSect v) (reSect w))
    + ofRealSect (C (imSect u) (reSect v) (reSect w))
    - ofRealSect (C (imSect u) (imSect v) (imSect w)))

@[simp] lemma ext1_ofReal (A : Sect →L[ℝ] Sect) (v : Sect) :
    ext1 A (ofRealSect v) = ofRealSect (A v) := by
  have hr : reSect (ofRealSect v) = v := by ext <;> simp [reSect, ofRealSect]
  have hi : imSect (ofRealSect v) = 0 := by ext <;> simp [imSect, ofRealSect]
  simp [ext1, hr, hi]

lemma ext1_add (A : Sect →L[ℝ] Sect) (u v : SectC) :
    ext1 A (u + v) = ext1 A u + ext1 A v := by
  have hr : reSect (u + v) = reSect u + reSect v := by ext <;> simp [reSect]
  have hi : imSect (u + v) = imSect u + imSect v := by ext <;> simp [imSect]
  simp only [ext1, hr, hi, map_add, ofRealSect_add, smul_add]; abel

lemma ext1_sub (A : Sect →L[ℝ] Sect) (u v : SectC) :
    ext1 A (u - v) = ext1 A u - ext1 A v := by
  have hr : reSect (u - v) = reSect u - reSect v := by ext <;> simp [reSect]
  have hi : imSect (u - v) = imSect u - imSect v := by ext <;> simp [imSect]
  simp only [ext1, hr, hi, map_sub]
  apply sectC_ext <;> apply Complex.ext <;> simp [ofRealSect] <;> ring

lemma ext1_smul (A : Sect →L[ℝ] Sect) (c : ℂ) (v : SectC) :
    ext1 A (c • v) = c • ext1 A v := by
  have hr : reSect (c • v) = c.re • reSect v - c.im • imSect v := by
    apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [reSect, Complex.mul_re] <;> ring
  have hi : imSect (c • v) = c.re • imSect v + c.im • reSect v := by
    apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [imSect, Complex.mul_im] <;> ring
  simp only [ext1, hr, hi, map_sub, map_add, map_smul]
  apply sectC_ext <;> apply Complex.ext <;> simp [ofRealSect, Complex.mul_re, Complex.mul_im] <;> ring

lemma ext1_conj (A : Sect →L[ℝ] Sect) (v : SectC) :
    ext1 A (conjSect v) = conjSect (ext1 A v) := by
  have hr : reSect (conjSect v) = reSect v := by ext <;> simp [reSect, conjSect]
  have hi : imSect (conjSect v) = -imSect v := by ext <;> simp [imSect, conjSect]
  simp only [ext1, hr, hi, map_neg]
  apply sectC_ext <;> apply Complex.ext <;> simp [ofRealSect, conjSect] <;> ring

@[simp] lemma ext2_ofReal (B : Sect →L[ℝ] Sect →L[ℝ] Sect) (u v : Sect) :
    ext2 B (ofRealSect u) (ofRealSect v) = ofRealSect (B u v) := by
  have hru : reSect (ofRealSect u) = u := by ext <;> simp [reSect, ofRealSect]
  have hiu : imSect (ofRealSect u) = 0 := by ext <;> simp [imSect, ofRealSect]
  have hrv : reSect (ofRealSect v) = v := by ext <;> simp [reSect, ofRealSect]
  have hiv : imSect (ofRealSect v) = 0 := by ext <;> simp [imSect, ofRealSect]
  simp [ext2, hru, hiu, hrv, hiv]

lemma ext2_add_left (B : Sect →L[ℝ] Sect →L[ℝ] Sect) (u₁ u₂ v : SectC) :
    ext2 B (u₁ + u₂) v = ext2 B u₁ v + ext2 B u₂ v := by
  have hr : reSect (u₁ + u₂) = reSect u₁ + reSect u₂ := by ext <;> simp [reSect]
  have hi : imSect (u₁ + u₂) = imSect u₁ + imSect u₂ := by ext <;> simp [imSect]
  simp only [ext2, hr, hi, map_add, add_apply, ofRealSect_add, smul_add]; abel

lemma ext2_add_right (B : Sect →L[ℝ] Sect →L[ℝ] Sect) (u v₁ v₂ : SectC) :
    ext2 B u (v₁ + v₂) = ext2 B u v₁ + ext2 B u v₂ := by
  have hr : reSect (v₁ + v₂) = reSect v₁ + reSect v₂ := by ext <;> simp [reSect]
  have hi : imSect (v₁ + v₂) = imSect v₁ + imSect v₂ := by ext <;> simp [imSect]
  simp only [ext2, hr, hi, map_add, ofRealSect_add, smul_add]; abel

lemma ext2_smul_left (B : Sect →L[ℝ] Sect →L[ℝ] Sect) (c : ℂ) (u v : SectC) :
    ext2 B (c • u) v = c • ext2 B u v := by
  have hr : reSect (c • u) = c.re • reSect u - c.im • imSect u := by
    apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [reSect, Complex.mul_re] <;> ring
  have hi : imSect (c • u) = c.re • imSect u + c.im • reSect u := by
    apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [imSect, Complex.mul_im] <;> ring
  simp only [ext2, hr, hi, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply]
  apply sectC_ext <;> apply Complex.ext <;> simp [ofRealSect, Complex.mul_re, Complex.mul_im] <;> ring

lemma ext2_smul_right (B : Sect →L[ℝ] Sect →L[ℝ] Sect) (c : ℂ) (u v : SectC) :
    ext2 B u (c • v) = c • ext2 B u v := by
  have hr : reSect (c • v) = c.re • reSect v - c.im • imSect v := by
    apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [reSect, Complex.mul_re] <;> ring
  have hi : imSect (c • v) = c.re • imSect v + c.im • reSect v := by
    apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [imSect, Complex.mul_im] <;> ring
  simp only [ext2, hr, hi, map_sub, map_add, map_smul]
  apply sectC_ext <;> apply Complex.ext <;> simp [ofRealSect, Complex.mul_re, Complex.mul_im] <;> ring

lemma ext2_symm {B : Sect →L[ℝ] Sect →L[ℝ] Sect} (hB : ∀ x y, B x y = B y x) (u v : SectC) :
    ext2 B u v = ext2 B v u := by
  simp only [ext2, hB (reSect u) (reSect v), hB (imSect u) (imSect v),
    hB (reSect u) (imSect v), hB (imSect u) (reSect v)]
  abel

lemma ext2_conj (B : Sect →L[ℝ] Sect →L[ℝ] Sect) (u v : SectC) :
    ext2 B (conjSect u) (conjSect v) = conjSect (ext2 B u v) := by
  have hru : reSect (conjSect u) = reSect u := by ext <;> simp [reSect, conjSect]
  have hiu : imSect (conjSect u) = -imSect u := by ext <;> simp [imSect, conjSect]
  have hrv : reSect (conjSect v) = reSect v := by ext <;> simp [reSect, conjSect]
  have hiv : imSect (conjSect v) = -imSect v := by ext <;> simp [imSect, conjSect]
  simp only [ext2, hru, hiu, hrv, hiv, map_neg, neg_apply]
  apply sectC_ext <;> apply Complex.ext <;> simp [ofRealSect, conjSect] <;> ring

@[simp] lemma ext3_ofReal (C : Sect →L[ℝ] Sect →L[ℝ] Sect →L[ℝ] Sect) (u v w : Sect) :
    ext3 C (ofRealSect u) (ofRealSect v) (ofRealSect w) = ofRealSect (C u v w) := by
  have hru : reSect (ofRealSect u) = u := by ext <;> simp [reSect, ofRealSect]
  have hiu : imSect (ofRealSect u) = 0 := by ext <;> simp [imSect, ofRealSect]
  have hrv : reSect (ofRealSect v) = v := by ext <;> simp [reSect, ofRealSect]
  have hiv : imSect (ofRealSect v) = 0 := by ext <;> simp [imSect, ofRealSect]
  have hrw : reSect (ofRealSect w) = w := by ext <;> simp [reSect, ofRealSect]
  have hiw : imSect (ofRealSect w) = 0 := by ext <;> simp [imSect, ofRealSect]
  simp [ext3, hru, hiu, hrv, hiv, hrw, hiw]

lemma ext3_add_0 (C : Sect →L[ℝ] Sect →L[ℝ] Sect →L[ℝ] Sect) (u₁ u₂ v w : SectC) :
    ext3 C (u₁ + u₂) v w = ext3 C u₁ v w + ext3 C u₂ v w := by
  have hr : reSect (u₁ + u₂) = reSect u₁ + reSect u₂ := by ext <;> simp [reSect]
  have hi : imSect (u₁ + u₂) = imSect u₁ + imSect u₂ := by ext <;> simp [imSect]
  simp only [ext3, hr, hi, map_add, add_apply, ofRealSect_add, ofRealSect_sub, smul_add]
  apply sectC_ext <;> apply Complex.ext <;> simp <;> ring

lemma ext3_add_1 (C : Sect →L[ℝ] Sect →L[ℝ] Sect →L[ℝ] Sect) (u v₁ v₂ w : SectC) :
    ext3 C u (v₁ + v₂) w = ext3 C u v₁ w + ext3 C u v₂ w := by
  have hr : reSect (v₁ + v₂) = reSect v₁ + reSect v₂ := by ext <;> simp [reSect]
  have hi : imSect (v₁ + v₂) = imSect v₁ + imSect v₂ := by ext <;> simp [imSect]
  simp only [ext3, hr, hi, map_add, add_apply, ofRealSect_add, ofRealSect_sub, smul_add]
  apply sectC_ext <;> apply Complex.ext <;> simp <;> ring

lemma ext3_add_2 (C : Sect →L[ℝ] Sect →L[ℝ] Sect →L[ℝ] Sect) (u v w₁ w₂ : SectC) :
    ext3 C u v (w₁ + w₂) = ext3 C u v w₁ + ext3 C u v w₂ := by
  have hr : reSect (w₁ + w₂) = reSect w₁ + reSect w₂ := by ext <;> simp [reSect]
  have hi : imSect (w₁ + w₂) = imSect w₁ + imSect w₂ := by ext <;> simp [imSect]
  simp only [ext3, hr, hi, map_add, ofRealSect_add, ofRealSect_sub, smul_add]
  apply sectC_ext <;> apply Complex.ext <;> simp <;> ring

lemma ext3_smul_0 (C : Sect →L[ℝ] Sect →L[ℝ] Sect →L[ℝ] Sect) (c : ℂ) (u v w : SectC) :
    ext3 C (c • u) v w = c • ext3 C u v w := by
  have hr : reSect (c • u) = c.re • reSect u - c.im • imSect u := by
    apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [reSect, Complex.mul_re] <;> ring
  have hi : imSect (c • u) = c.re • imSect u + c.im • reSect u := by
    apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [imSect, Complex.mul_im] <;> ring
  simp only [ext3, hr, hi, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply]
  apply sectC_ext <;> apply Complex.ext <;> simp [ofRealSect, Complex.mul_re, Complex.mul_im] <;> ring

lemma ext3_smul_1 (C : Sect →L[ℝ] Sect →L[ℝ] Sect →L[ℝ] Sect) (c : ℂ) (u v w : SectC) :
    ext3 C u (c • v) w = c • ext3 C u v w := by
  have hr : reSect (c • v) = c.re • reSect v - c.im • imSect v := by
    apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [reSect, Complex.mul_re] <;> ring
  have hi : imSect (c • v) = c.re • imSect v + c.im • reSect v := by
    apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [imSect, Complex.mul_im] <;> ring
  simp only [ext3, hr, hi, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply]
  apply sectC_ext <;> apply Complex.ext <;> simp [ofRealSect, Complex.mul_re, Complex.mul_im] <;> ring

lemma ext3_smul_2 (C : Sect →L[ℝ] Sect →L[ℝ] Sect →L[ℝ] Sect) (c : ℂ) (u v w : SectC) :
    ext3 C u v (c • w) = c • ext3 C u v w := by
  have hr : reSect (c • w) = c.re • reSect w - c.im • imSect w := by
    apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [reSect, Complex.mul_re] <;> ring
  have hi : imSect (c • w) = c.re • imSect w + c.im • reSect w := by
    apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [imSect, Complex.mul_im] <;> ring
  simp only [ext3, hr, hi, map_sub, map_add, map_smul]
  apply sectC_ext <;> apply Complex.ext <;> simp [ofRealSect, Complex.mul_re, Complex.mul_im] <;> ring

lemma ext3_symm_01 {C : Sect →L[ℝ] Sect →L[ℝ] Sect →L[ℝ] Sect}
    (hC : ∀ x y z, C x y z = C y x z) (u v w : SectC) :
    ext3 C u v w = ext3 C v u w := by
  simp only [ext3, hC (reSect u) (reSect v), hC (reSect u) (imSect v),
    hC (imSect u) (reSect v), hC (imSect u) (imSect v)]
  abel

lemma ext3_symm_12 {C : Sect →L[ℝ] Sect →L[ℝ] Sect →L[ℝ] Sect}
    (hC : ∀ x y z, C x y z = C x z y) (u v w : SectC) :
    ext3 C u v w = ext3 C u w v := by
  simp only [ext3, hC (reSect u) (reSect v) (reSect w), hC (reSect u) (imSect v) (imSect w),
    hC (imSect u) (reSect v) (reSect w), hC (imSect u) (imSect v) (reSect w),
    hC (reSect u) (reSect v) (imSect w), hC (reSect u) (imSect v) (reSect w),
    hC (imSect u) (reSect v) (imSect w), hC (imSect u) (imSect v) (imSect w)]
  abel

lemma ext3_conj (C : Sect →L[ℝ] Sect →L[ℝ] Sect →L[ℝ] Sect) (u v w : SectC) :
    ext3 C (conjSect u) (conjSect v) (conjSect w) = conjSect (ext3 C u v w) := by
  have hru : reSect (conjSect u) = reSect u := by ext <;> simp [reSect, conjSect]
  have hiu : imSect (conjSect u) = -imSect u := by ext <;> simp [imSect, conjSect]
  have hrv : reSect (conjSect v) = reSect v := by ext <;> simp [reSect, conjSect]
  have hiv : imSect (conjSect v) = -imSect v := by ext <;> simp [imSect, conjSect]
  have hrw : reSect (conjSect w) = reSect w := by ext <;> simp [reSect, conjSect]
  have hiw : imSect (conjSect w) = -imSect w := by ext <;> simp [imSect, conjSect]
  simp only [ext3, hru, hiu, hrv, hiv, hrw, hiw, map_neg, neg_apply]
  apply sectC_ext <;> apply Complex.ext <;> simp [ofRealSect, conjSect] <;> ring

/-- Eigenvector and homological-equation data defining the first Lyapunov coefficient
    under the paper's normalization `q.1 = 1`, `dual q = 1`. -/
structure CriticalEigData (F : Sect → Sect) (u₀ : Sect) (lam : ℂ) where
  q : SectC
  dual : SectC →ₗ[ℂ] ℂ
  h11 : SectC
  h20 : SectC
  eigR : ext1 (fderiv ℝ F u₀) q = lam • q
  norm1 : q.1 = 1
  dual_eig : ∀ v : SectC, dual (ext1 (fderiv ℝ F u₀) v) = lam * dual v
  dual_norm : dual q = 1
  eq_h11 : h11 - ext1 (fderiv ℝ F u₀) h11 = ext2 (second F u₀) q (conjSect q)
  eq_h20 : lam ^ 2 • h20 - ext1 (fderiv ℝ F u₀) h20 = ext2 (second F u₀) q q

/-- Formula `Re(λ̄ c₃)` from a `CriticalEigData`. -/
def firstLyapunovVal (F : Sect → Sect) (u₀ : Sect) (lam : ℂ) (ed : CriticalEigData F u₀ lam) : ℝ :=
  ((1 / 2 : ℂ) * conj lam * ed.dual
    (ext3 (thirdDiff F u₀) ed.q ed.q (conjSect ed.q) +
     (2 : ℂ) • ext2 (second F u₀) ed.q ed.h11 +
     ext2 (second F u₀) (conjSect ed.q) ed.h20)).re

/-- First Lyapunov coefficient of `F` at `u₀` for eigenvalue `lam` (normalized to `q.1 = 1`). -/
def firstLyapunov (F : Sect → Sect) (u₀ : Sect) (lam : ℂ) : ℝ := by
  classical
  exact if h : Nonempty (CriticalEigData F u₀ lam) then firstLyapunovVal F u₀ lam (Classical.choice h) else 0

/-- Conjugate `CriticalEigData` for eigenvalue `conj lam`. -/
def CriticalEigData.conjData {F : Sect → Sect} {u₀ : Sect} {lam : ℂ}
    (ed : CriticalEigData F u₀ lam) (hF2 : ContDiffAt ℝ 2 F u₀) : CriticalEigData F u₀ (conj lam) where
  q := conjSect ed.q
  dual :=
    { toFun := fun v => conj (ed.dual (conjSect v))
      map_add' := fun u v => by simp [map_add]
      map_smul' := fun c v => by simp [map_smul] }
  h11 := conjSect ed.h11
  h20 := conjSect ed.h20
  eigR := by rw [ext1_conj, ed.eigR, conjSect_smul]
  norm1 := by simp [conjSect, ed.norm1]
  dual_eig := fun v => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ← ext1_conj, conjSect_conjSect, ed.dual_eig, map_mul]
  dual_norm := by simp only [LinearMap.coe_mk, AddHom.coe_mk, conjSect_conjSect, ed.dual_norm, map_one]
  eq_h11 := by
    have h := congrArg conjSect ed.eq_h11
    rw [conjSect_sub, ← ext1_conj, ← ext2_conj, conjSect_conjSect] at h
    rw [conjSect_conjSect]
    exact h
  eq_h20 := by
    have h := congrArg conjSect ed.eq_h20
    simpa [conjSect_sub, conjSect_smul, ext1_conj, ext2_conj, map_pow] using h

lemma firstLyapunovVal_conjData {F : Sect → Sect} {u₀ : Sect} {lam : ℂ}
    (ed : CriticalEigData F u₀ lam) (hF2 : ContDiffAt ℝ 2 F u₀) :
    firstLyapunovVal F u₀ (conj lam) (ed.conjData hF2) = firstLyapunovVal F u₀ lam ed := by
  unfold firstLyapunovVal CriticalEigData.conjData
  simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHomCompTriple.comp_apply, RingHom.id_apply,
    conjSect_add, conjSect_smul, conjSect_conjSect, ext3_conj, ext2_conj, map_ofNat]
  rw [← Complex.conj_re]
  congr 1
  simp only [map_mul, map_div₀, map_one, map_ofNat, RingHomCompTriple.comp_apply, RingHom.id_apply,
    conjSect_conjSect]
  congr 3 <;> simp only [← ext3_conj, ← ext2_conj, conjSect_conjSect]

/-- Uniqueness of `CriticalEigData` and nonresonance injectivity from a real diagonalization. -/
private lemma diag_eigData {F : Sect → Sect} {u₀ : Sect} {lam : ℂ} {μ₃ : ℝ}
    (P : CState ≃L[ℝ] Sect)
    (hconj : ∀ u : CState, fderiv ℝ F u₀ (P u) = P (lam * u.1, μ₃ * u.2))
    (hlam_norm : ‖lam‖ = 1) (hlam_im : lam.im ≠ 0) (hlam3 : lam ^ 3 ≠ 1) (hμ3 : |μ₃| ≠ 1)
    (hq1 : (let q_raw : SectC := (1 / 2 : ℂ) • (ofRealSect (P (1, 0)) - Complex.I • ofRealSect (P (Complex.I, 0))); q_raw.1) ≠ 0)
    (hF2 : ContDiffAt ℝ 2 F u₀) :
    (∀ v : SectC, v - ext1 (fderiv ℝ F u₀) v = 0 → v = 0) ∧
    (∀ v : SectC, lam ^ 2 • v - ext1 (fderiv ℝ F u₀) v = 0 → v = 0) ∧
    (∃ ed : CriticalEigData F u₀ lam,
      ed.q = (let q_raw : SectC := (1 / 2 : ℂ) • (ofRealSect (P (1, 0)) - Complex.I • ofRealSect (P (Complex.I, 0))); q_raw.1⁻¹ • q_raw) ∧
      ∀ ed' : CriticalEigData F u₀ lam, firstLyapunovVal F u₀ lam ed' = firstLyapunovVal F u₀ lam ed) := by
  let A := fderiv ℝ F u₀
  let u₁ := ofRealSect (P (1, 0))
  let u₂ := ofRealSect (P (Complex.I, 0))
  let u₃ := ofRealSect (P (0, 1))
  let q_raw : SectC := (1 / 2 : ℂ) • (u₁ - Complex.I • u₂)
  let q_bar : SectC := conjSect q_raw
  have hPinv : ∀ v : SectC, ∃ c₁ c₂ c₃ : ℂ, v = c₁ • q_raw + c₂ • q_bar + c₃ • u₃ := by
    intro v
    let a := P.symm (reSect v)
    let b := P.symm (imSect v)
    let α : ℂ := a.1.re + Complex.I * b.1.re
    let β : ℂ := a.1.im + Complex.I * b.1.im
    let c₃ : ℂ := a.2 + Complex.I * b.2
    refine ⟨α + Complex.I * β, α - Complex.I * β, c₃, ?_⟩
    have hexp : ∀ u : CState, ofRealSect (P u) = (u.1.re : ℂ) • u₁ + (u.1.im : ℂ) • u₂ + (u.2 : ℂ) • u₃ := by
      intro u
      have hu : u = u.1.re • ((1 : ℂ), (0 : ℝ)) + u.1.im • (Complex.I, (0 : ℝ)) + u.2 • ((0 : ℂ), (1 : ℝ)) := by
        apply Prod.ext
        · apply Complex.ext <;> simp
        · simp
      conv_lhs => rw [hu, map_add, map_add, map_smul, map_smul, map_smul]
      simp [u₁, u₂, u₃]
    rw [ofRealSect_eq_re_im v,
      show reSect v = P a from (P.apply_symm_apply _).symm,
      show imSect v = P b from (P.apply_symm_apply _).symm,
      hexp a, hexp b]
    dsimp only [q_raw, q_bar, α, β, c₃]
    have hqb : conjSect ((1 / 2 : ℂ) • (u₁ - Complex.I • u₂)) = (1 / 2 : ℂ) • (u₁ + Complex.I • u₂) := by
      apply sectC_ext <;> apply Complex.ext <;> simp [u₁, u₂, ofRealSect, conjSect] <;> ring
    rw [hqb]
    apply sectC_ext <;> apply Complex.ext <;> simp [u₁, u₂, u₃, ofRealSect] <;> ring
  have hAu1 : ext1 A u₁ = (lam.re : ℂ) • u₁ + (lam.im : ℂ) • u₂ := by
    change ext1 A (ofRealSect (P (1, 0))) = _
    rw [ext1_ofReal, hconj (1, 0)]
    have h1 : (lam * 1, μ₃ * (0 : ℝ)) = lam.re • ((1 : ℂ), (0 : ℝ)) + lam.im • (Complex.I, (0 : ℝ)) := by
      apply Prod.ext
      · apply Complex.ext <;> simp
      · simp
    rw [h1, map_add, map_smul, map_smul]; simp [u₁, u₂]
  have hAu2 : ext1 A u₂ = -(lam.im : ℂ) • u₁ + (lam.re : ℂ) • u₂ := by
    change ext1 A (ofRealSect (P (Complex.I, 0))) = _
    rw [ext1_ofReal, hconj (Complex.I, 0)]
    have h1 : (lam * Complex.I, μ₃ * (0 : ℝ)) =
        (-lam.im) • ((1 : ℂ), (0 : ℝ)) + lam.re • (Complex.I, (0 : ℝ)) := by
      apply Prod.ext
      · apply Complex.ext <;> simp
      · simp
    rw [h1, map_add, map_smul, map_smul]; simp [u₁, u₂]
  have hAu3 : ext1 A u₃ = (μ₃ : ℂ) • u₃ := by
    change ext1 A (ofRealSect (P (0, 1))) = _
    rw [ext1_ofReal, hconj (0, 1)]
    have h1 : (lam * 0, μ₃ * (1 : ℝ)) = μ₃ • ((0 : ℂ), (1 : ℝ)) := by ext <;> simp
    rw [h1, map_smul]; simp [u₃]
  have hAq : ext1 A q_raw = lam • q_raw := by
    dsimp only [q_raw]
    rw [ext1_smul, ext1_sub, ext1_smul, hAu1, hAu2]
    apply sectC_ext <;> apply Complex.ext <;> simp [u₁, u₂, ofRealSect, Complex.mul_re, Complex.mul_im] <;> ring
  have hAqb : ext1 A q_bar = conj lam • q_bar := by
    dsimp only [q_bar]; rw [ext1_conj, hAq, conjSect_smul]
  -- Define dual coordinate functionals in the basis (q_raw, q_bar, u₃)
  let L₁ : SectC →ₗ[ℂ] ℂ :=
    { toFun := fun v => (P.symm (reSect v)).1 + Complex.I * (P.symm (imSect v)).1
      map_add' := fun u v => by
        have hr : reSect (u + v) = reSect u + reSect v := by ext <;> simp [reSect]
        have hi : imSect (u + v) = imSect u + imSect v := by ext <;> simp [imSect]
        simp only [hr, hi, map_add, Prod.fst_add]; ring
      map_smul' := fun c v => by
        have hr : reSect (c • v) = c.re • reSect v - c.im • imSect v := by
          apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [reSect, Complex.mul_re] <;> ring
        have hi : imSect (c • v) = c.re • imSect v + c.im • reSect v := by
          apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [imSect, Complex.mul_im] <;> ring
        simp only [hr, hi, map_sub, map_add, map_smul, Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
          Complex.real_smul, RingHom.id_apply, smul_eq_mul]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring }
  let L₂ : SectC →ₗ[ℂ] ℂ :=
    { toFun := fun v => conj (L₁ (conjSect v))
      map_add' := fun u v => by simp [map_add]
      map_smul' := fun c v => by simp [map_smul] }
  let L₃ : SectC →ₗ[ℂ] ℂ :=
    { toFun := fun v => ((P.symm (reSect v)).2 : ℂ) + Complex.I * ((P.symm (imSect v)).2 : ℂ)
      map_add' := fun u v => by
        have hr : reSect (u + v) = reSect u + reSect v := by ext <;> simp [reSect]
        have hi : imSect (u + v) = imSect u + imSect v := by ext <;> simp [imSect]
        simp only [hr, hi, map_add, Prod.snd_add, Complex.ofReal_add]; ring
      map_smul' := fun c v => by
        have hr : reSect (c • v) = c.re • reSect v - c.im • imSect v := by
          apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [reSect, Complex.mul_re] <;> ring
        have hi : imSect (c • v) = c.re • imSect v + c.im • reSect v := by
          apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [imSect, Complex.mul_im] <;> ring
        simp only [hr, hi, map_sub, map_add, map_smul, Prod.snd_sub, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, RingHom.id_apply]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring }
  have hL_basis :
      L₁ q_raw = 1 ∧ L₁ q_bar = 0 ∧ L₁ u₃ = 0 ∧
      L₂ q_raw = 0 ∧ L₂ q_bar = 1 ∧ L₂ u₃ = 0 ∧
      L₃ q_raw = 0 ∧ L₃ q_bar = 0 ∧ L₃ u₃ = 1 := by
    have hre_of : ∀ x : Sect, reSect (ofRealSect x) = x := fun x => by ext <;> simp [reSect, ofRealSect]
    have him_of : ∀ x : Sect, imSect (ofRealSect x) = 0 := fun x => by ext <;> simp [imSect, ofRealSect]
    have hL1u1 : L₁ u₁ = 1 := by
      simp [L₁, u₁, hre_of, him_of, P.symm_apply_apply]
    have hL1u2 : L₁ u₂ = Complex.I := by
      simp [L₁, u₂, hre_of, him_of, P.symm_apply_apply]
    have hL1u3 : L₁ u₃ = 0 := by
      simp [L₁, u₃, hre_of, him_of, P.symm_apply_apply]
    have hL3u1 : L₃ u₁ = 0 := by
      simp [L₃, u₁, hre_of, him_of, P.symm_apply_apply]
    have hL3u2 : L₃ u₂ = 0 := by
      simp [L₃, u₂, hre_of, him_of, P.symm_apply_apply]
    have hL3u3 : L₃ u₃ = 1 := by
      simp [L₃, u₃, hre_of, him_of, P.symm_apply_apply]
    have hqb_eq : conjSect ((1 / 2 : ℂ) • (u₁ - Complex.I • u₂)) = (1 / 2 : ℂ) • (u₁ + Complex.I • u₂) := by
      apply sectC_ext <;> apply Complex.ext <;> simp [u₁, u₂, ofRealSect, conjSect] <;> ring
    have h1q : L₁ q_raw = 1 := by
      dsimp only [q_raw]; rw [map_smul, map_sub, map_smul, hL1u1, hL1u2]
      simp only [smul_eq_mul, Complex.I_mul_I]; ring
    have h1qb : L₁ q_bar = 0 := by
      dsimp only [q_bar, q_raw]; rw [hqb_eq, map_smul, map_add, map_smul, hL1u1, hL1u2]
      simp only [smul_eq_mul, Complex.I_mul_I]; ring
    have h3q : L₃ q_raw = 0 := by
      dsimp only [q_raw]; rw [map_smul, map_sub, map_smul, hL3u1, hL3u2]; simp
    have h3qb : L₃ q_bar = 0 := by
      dsimp only [q_bar, q_raw]; rw [hqb_eq, map_smul, map_add, map_smul, hL3u1, hL3u2]; simp
    refine ⟨h1q, h1qb, hL1u3, ?_, ?_, ?_, h3q, h3qb, hL3u3⟩
    · show conj (L₁ (conjSect q_raw)) = 0; simp [show conjSect q_raw = q_bar from rfl, h1qb]
    · show conj (L₁ (conjSect q_bar)) = 1; simp [q_bar, h1q]
    · show conj (L₁ (conjSect u₃)) = 0; rw [show conjSect u₃ = u₃ from conjSect_ofReal _, hL1u3, map_zero]
  have hL_eig : ∀ v : SectC,
      L₁ (ext1 A v) = lam * L₁ v ∧ L₂ (ext1 A v) = conj lam * L₂ v ∧ L₃ (ext1 A v) = (μ₃ : ℂ) * L₃ v := by
    intro v
    obtain ⟨c₁, c₂, c₃, rfl⟩ := hPinv v
    simp only [ext1_add, ext1_smul, hAq, hAqb, hAu3, map_add, map_smul, smul_eq_mul,
      hL_basis.1, hL_basis.2.1, hL_basis.2.2.1, hL_basis.2.2.2.1, hL_basis.2.2.2.2.1,
      hL_basis.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.2.2]
    exact ⟨by ring, by ring, by ring⟩
  have hL_zero : ∀ v : SectC, L₁ v = 0 → L₂ v = 0 → L₃ v = 0 → v = 0 := by
    intro v h1 h2 h3
    obtain ⟨c₁, c₂, c₃, rfl⟩ := hPinv v
    simp only [map_add, map_smul, smul_eq_mul,
      hL_basis.1, hL_basis.2.1, hL_basis.2.2.1, hL_basis.2.2.2.1, hL_basis.2.2.2.2.1,
      hL_basis.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.2.2] at h1 h2 h3
    have hc1 : c₁ = 0 := by simpa using h1
    have hc2 : c₂ = 0 := by simpa using h2
    have hc3 : c₃ = 0 := by simpa using h3
    simp [hc1, hc2, hc3]
  have hlam_ne1 : lam ≠ 1 := fun h => hlam_im (by simp [h])
  have hconj_ne1 : conj lam ≠ 1 := fun h => hlam_im (by simpa using congrArg Complex.im h)
  have hμ3_ne1 : (μ₃ : ℂ) ≠ 1 := fun h => hμ3 (by have := congrArg Complex.re h; simp at this; simp [this])
  have hlam2_ne_lam : lam ^ 2 ≠ lam := fun h => by
    have hnz : lam ≠ 0 := fun hz => by rw [hz, norm_zero] at hlam_norm; norm_num at hlam_norm
    exact hlam_ne1 (mul_left_cancel₀ hnz (by rw [← sq, h, mul_one]))
  have hlam2_ne_conj : lam ^ 2 ≠ conj lam := fun h => by
    have hmul : lam * conj lam = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm]; norm_num
    exact hlam3 (by calc lam ^ 3 = lam * lam ^ 2 := by ring
      _ = lam * conj lam := by rw [h]
      _ = 1 := hmul)
  have hlam2_ne_μ3 : lam ^ 2 ≠ (μ₃ : ℂ) := fun h => by
    have := congrArg (fun z : ℂ => ‖z‖) h
    rw [norm_pow, hlam_norm, one_pow, Complex.norm_real, Real.norm_eq_abs] at this
    exact hμ3 this.symm
  have hsolve : ∀ (s : ℂ) (rhs : SectC), s ≠ lam → s ≠ conj lam → s ≠ (μ₃ : ℂ) →
      ∃! x : SectC, s • x - ext1 A x = rhs := by
    intro s rhs h1 h2 h3
    have hsol : ∃ x : SectC, s • x - ext1 A x = rhs := by
      refine ⟨(L₁ rhs / (s - lam)) • q_raw + (L₂ rhs / (s - conj lam)) • q_bar +
        (L₃ rhs / (s - (μ₃ : ℂ))) • u₃, ?_⟩
      obtain ⟨r₁, r₂, r₃, hr⟩ := hPinv rhs
      rw [hr]
      simp only [map_add, map_smul, smul_eq_mul,
        hL_basis.1, hL_basis.2.1, hL_basis.2.2.1, hL_basis.2.2.2.1, hL_basis.2.2.2.2.1,
        hL_basis.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.2.2,
        mul_one, mul_zero, add_zero, zero_add, smul_add, smul_smul, ext1_add, ext1_smul, hAq, hAqb, hAu3]
      have hs1 : s * (r₁ / (s - lam)) - r₁ / (s - lam) * lam = r₁ := by field_simp [sub_ne_zero.mpr h1]
      have hs2 : s * (r₂ / (s - conj lam)) - r₂ / (s - conj lam) * conj lam = r₂ := by field_simp [sub_ne_zero.mpr h2]
      have hs3 : s * (r₃ / (s - (μ₃ : ℂ))) - r₃ / (s - (μ₃ : ℂ)) * (μ₃ : ℂ) = r₃ := by field_simp [sub_ne_zero.mpr h3]
      calc _ = (s * (r₁ / (s - lam)) - r₁ / (s - lam) * lam) • q_raw +
               (s * (r₂ / (s - conj lam)) - r₂ / (s - conj lam) * conj lam) • q_bar +
               (s * (r₃ / (s - (μ₃ : ℂ))) - r₃ / (s - (μ₃ : ℂ)) * (μ₃ : ℂ)) • u₃ := by
                 simp only [sub_smul, mul_smul]; abel
        _ = r₁ • q_raw + r₂ • q_bar + r₃ • u₃ := by rw [hs1, hs2, hs3]
    obtain ⟨x, hx⟩ := hsol
    refine ⟨x, hx, fun y hy => ?_⟩
    have hdiff : s • (y - x) - ext1 A (y - x) = 0 := by rw [smul_sub, ext1_sub, sub_sub_sub_comm, hx, hy, sub_self]
    have hd1 : (s - lam) * L₁ (y - x) = 0 := by
      have h := congrArg L₁ hdiff; simp only [map_sub, map_smul, map_zero, smul_eq_mul, (hL_eig _).1] at h
      rw [sub_mul, map_sub]; exact h
    have hd2 : (s - conj lam) * L₂ (y - x) = 0 := by
      have h := congrArg L₂ hdiff; simp only [map_sub, map_smul, map_zero, smul_eq_mul, (hL_eig _).2.1] at h
      rw [sub_mul, map_sub]; exact h
    have hd3 : (s - (μ₃ : ℂ)) * L₃ (y - x) = 0 := by
      have h := congrArg L₃ hdiff; simp only [map_sub, map_smul, map_zero, smul_eq_mul, (hL_eig _).2.2] at h
      rw [sub_mul, map_sub]; exact h
    exact sub_eq_zero.mp (hL_zero _
      ((mul_eq_zero.mp hd1).resolve_left (sub_ne_zero.mpr h1))
      ((mul_eq_zero.mp hd2).resolve_left (sub_ne_zero.mpr h2))
      ((mul_eq_zero.mp hd3).resolve_left (sub_ne_zero.mpr h3)))
  have hinj1 : ∀ v : SectC, v - ext1 A v = 0 → v = 0 := fun v hv => by
    obtain ⟨_, _, hunq⟩ := hsolve 1 0 hlam_ne1.symm hconj_ne1.symm hμ3_ne1.symm
    exact (hunq v (by simpa using hv)).trans (hunq 0 (by simp [ext1, reSect, imSect, show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl])).symm
  have hinj2 : ∀ v : SectC, lam ^ 2 • v - ext1 A v = 0 → v = 0 := fun v hv => by
    obtain ⟨_, _, hunq⟩ := hsolve (lam ^ 2) 0 hlam2_ne_lam hlam2_ne_conj hlam2_ne_μ3
    exact (hunq v hv).trans (hunq 0 (by simp [ext1, reSect, imSect, show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl])).symm
  -- Build normalized CriticalEigData
  let s₀ : ℂ := q_raw.1
  let q₀ : SectC := s₀⁻¹ • q_raw
  let p₀ : SectC →ₗ[ℂ] ℂ := s₀ • L₁
  have hq0_eig : ext1 A q₀ = lam • q₀ := by
    dsimp only [q₀]; rw [ext1_smul, hAq, smul_comm]
  have hq0_n1 : q₀.1 = 1 := by
    change s₀⁻¹ * s₀ = 1; exact inv_mul_cancel₀ hq1
  have hp0_eig : ∀ v, p₀ (ext1 A v) = lam * p₀ v := fun v => by
    dsimp only [p₀]; simp only [LinearMap.smul_apply, smul_eq_mul, (hL_eig v).1]; ring
  have hp0_n : p₀ q₀ = 1 := by
    change s₀ * L₁ (s₀⁻¹ • q_raw) = 1
    rw [map_smul, smul_eq_mul, hL_basis.1, mul_one, mul_inv_cancel₀ hq1]
  obtain ⟨h11₀, hh11₀, h11_u⟩ := hsolve 1 (ext2 (second F u₀) q₀ (conjSect q₀))
    hlam_ne1.symm hconj_ne1.symm hμ3_ne1.symm
  obtain ⟨h20₀, hh20₀, h20_u⟩ := hsolve (lam ^ 2) (ext2 (second F u₀) q₀ q₀)
    hlam2_ne_lam hlam2_ne_conj hlam2_ne_μ3
  let ed : CriticalEigData F u₀ lam :=
    ⟨q₀, p₀, h11₀, h20₀, hq0_eig, hq0_n1, hp0_eig, hp0_n, by simpa using hh11₀, hh20₀⟩
  refine ⟨hinj1, hinj2, ed, rfl, fun ed' => ?_⟩
  -- Uniqueness of q, dual, h11, h20
  have hq'_eq : ed'.q = ed.q := by
    have h2 : (lam - conj lam) * L₂ ed'.q = 0 := by
      have := congrArg L₂ ed'.eigR; rw [(hL_eig _).2.1, map_smul, smul_eq_mul] at this; linear_combination -this
    have h3 : (lam - (μ₃ : ℂ)) * L₃ ed'.q = 0 := by
      have := congrArg L₃ ed'.eigR; rw [(hL_eig _).2.2, map_smul, smul_eq_mul] at this; linear_combination -this
    have hne_conj : lam ≠ conj lam := fun h => hlam_im (by
      have := congrArg Complex.im h; simp at this; linarith)
    have hne_μ3 : lam ≠ (μ₃ : ℂ) := fun h => hlam_im (by simp [h])
    have hl2 : L₂ ed'.q = 0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne_conj)
    have hl3 : L₃ ed'.q = 0 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne_μ3)
    obtain ⟨c₁, c₂, c₃, hdec⟩ := hPinv ed'.q
    simp only [hdec, map_add, map_smul, smul_eq_mul,
      hL_basis.1, hL_basis.2.1, hL_basis.2.2.1, hL_basis.2.2.2.1, hL_basis.2.2.2.2.1,
      hL_basis.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.2.2] at hl2 hl3
    have hc2 : c₂ = 0 := by simpa using hl2
    have hc3 : c₃ = 0 := by simpa using hl3
    have hq_sc : ed'.q = (c₁ * s₀) • ed.q := by
      rw [hdec, hc2, hc3]; simp [ed, q₀, smul_smul, mul_assoc, mul_inv_cancel₀ (show s₀ ≠ 0 from hq1)]
    have hcs : c₁ * s₀ = 1 := by
      have := congrArg Prod.fst hq_sc; rw [ed'.norm1, Prod.smul_fst, smul_eq_mul, ed.norm1, mul_one] at this
      exact this.symm
    rw [hq_sc, hcs, one_smul]
  have hp'_eq : ed'.dual = ed.dual := by
    have hne_conj : lam ≠ conj lam := fun h => hlam_im (by
      have := congrArg Complex.im h; simp at this; linarith)
    have hne_μ3 : lam ≠ (μ₃ : ℂ) := fun h => hlam_im (by simp [h])
    have hd_qb : ed'.dual q_bar = 0 := by
      have := ed'.dual_eig q_bar; rw [hAqb, map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.mp (by linear_combination this : (conj lam - lam) * ed'.dual q_bar = 0)).resolve_left
        (sub_ne_zero.mpr hne_conj.symm)
    have hd_u3 : ed'.dual u₃ = 0 := by
      have := ed'.dual_eig u₃; rw [hAu3, map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.mp (by linear_combination this : ((μ₃ : ℂ) - lam) * ed'.dual u₃ = 0)).resolve_left
        (sub_ne_zero.mpr hne_μ3.symm)
    have hd_qr : ed'.dual q_raw = s₀ := by
      have h1 : ed'.dual q₀ = 1 := by change ed'.dual ed.q = 1; rw [← hq'_eq]; exact ed'.dual_norm
      dsimp only [q₀] at h1; rw [map_smul, smul_eq_mul] at h1
      calc ed'.dual q_raw = s₀ * (s₀⁻¹ * ed'.dual q_raw) := by field_simp [show s₀ ≠ 0 from hq1]
        _ = s₀ := by rw [h1, mul_one]
    apply LinearMap.ext; intro v
    obtain ⟨c₁, c₂, c₃, rfl⟩ := hPinv v
    simp only [map_add, map_smul, smul_eq_mul, hd_qr, hd_qb, hd_u3,
      ed, p₀, LinearMap.smul_apply, hL_basis.1, hL_basis.2.1, hL_basis.2.2.1]
    ring
  have hh11'_eq : ed'.h11 = ed.h11 := h11_u ed'.h11 (by simpa [hq'_eq] using ed'.eq_h11)
  have hh20'_eq : ed'.h20 = ed.h20 := h20_u ed'.h20 (by simpa [hq'_eq] using ed'.eq_h20)
  unfold firstLyapunovVal
  rw [hq'_eq, hp'_eq, hh11'_eq, hh20'_eq]

private lemma fourier_proj {ι : Type} (s : Finset ι) (wt : ι → ℤ) (coeff : ι → SectC) (m : ℤ)
    (hall : ∀ θ : ℝ, ∑ i ∈ s, Complex.exp (Complex.I * (wt i : ℂ) * θ) • coeff i = 0) :
    ∑ i ∈ s, (if wt i = m then coeff i else 0) = 0 := by
  have hcomp : ∀ (L : SectC →ₗ[ℂ] ℂ), ∑ i ∈ s, (if wt i = m then L (coeff i) else 0) = 0 := by
    intro L
    have hint : (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ i ∈ s, Complex.exp (Complex.I * ((wt i - m : ℤ) : ℂ) * θ) * L (coeff i) = 0 := by
      have hz : ∀ θ : ℝ, ∑ i ∈ s, Complex.exp (Complex.I * ((wt i - m : ℤ) : ℂ) * θ) * L (coeff i) = 0 := fun θ => by
        have h0 := congrArg (fun v => Complex.exp (-(Complex.I * (m : ℂ) * θ)) * L v) (hall θ)
        simp only [map_zero, mul_zero, map_sum, Finset.mul_sum, map_smul, smul_eq_mul] at h0
        convert h0 using 2 with i
        rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      simp only [Int.cast_sub] at hz ⊢
      simp only [hz, intervalIntegral.integral_zero, smul_zero]
    have hcont_fin : ∀ t' : Finset ι, Continuous (fun θ : ℝ => ∑ i ∈ t',
        Complex.exp (Complex.I * ((wt i - m : ℤ) : ℂ) * θ) * L (coeff i)) := by
      intro t'; classical
      induction t' using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert b u hb ihu =>
        have hb_eq : (fun θ : ℝ => ∑ i ∈ insert b u,
              Complex.exp (Complex.I * ((wt i - m : ℤ) : ℂ) * θ) * L (coeff i)) =
            fun θ : ℝ => Complex.exp (Complex.I * ((wt b - m : ℤ) : ℂ) * θ) * L (coeff b) +
              ∑ i ∈ u, Complex.exp (Complex.I * ((wt i - m : ℤ) : ℂ) * θ) * L (coeff i) :=
          funext fun θ => Finset.sum_insert hb
        rw [hb_eq]; exact (by fun_prop : Continuous _).add ihu
    have hswap : ∀ s' : Finset ι,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ i ∈ s', Complex.exp (Complex.I * ((wt i - m : ℤ) : ℂ) * θ) * L (coeff i) =
        ∑ i ∈ s', ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((wt i - m : ℤ) : ℂ) * θ) * L (coeff i) := by
      intro s'
      classical
      induction s' using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        have h1 : (fun θ : ℝ => ∑ i ∈ insert a t,
              Complex.exp (Complex.I * ((wt i - m : ℤ) : ℂ) * θ) * L (coeff i)) =
            fun θ : ℝ => Complex.exp (Complex.I * ((wt a - m : ℤ) : ℂ) * θ) * L (coeff a) +
              ∑ i ∈ t, Complex.exp (Complex.I * ((wt i - m : ℤ) : ℂ) * θ) * L (coeff i) :=
          funext fun θ => Finset.sum_insert ha
        rw [h1, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((hcont_fin t).intervalIntegrable _ _), ih, Finset.sum_insert ha]
    rw [hswap s, Finset.smul_sum] at hint
    convert hint using 2 with i
    rw [intervalIntegral.integral_mul_const, ← smul_mul_assoc, integral_exp_int_mul_I (wt i - m)]
    by_cases hwm : wt i = m
    · simp [hwm]
    · simp [hwm, sub_ne_zero.mpr hwm]
  let π1 : SectC →ₗ[ℂ] ℂ := LinearMap.fst ℂ ℂ (ℂ × ℂ)
  let π2 : SectC →ₗ[ℂ] ℂ := (LinearMap.fst ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ (ℂ × ℂ))
  let π3 : SectC →ₗ[ℂ] ℂ := (LinearMap.snd ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ (ℂ × ℂ))
  have h1 := hcomp π1; have h2 := hcomp π2; have h3 := hcomp π3
  have hs1 : (∑ i ∈ s, if wt i = m then coeff i else 0).1 = ∑ i ∈ s, if wt i = m then (coeff i).1 else 0 := by
    change π1 (∑ i ∈ s, _) = _; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp [π1]
  have hs2 : (∑ i ∈ s, if wt i = m then coeff i else 0).2.1 = ∑ i ∈ s, if wt i = m then (coeff i).2.1 else 0 := by
    change π2 (∑ i ∈ s, _) = _; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp [π2]
  have hs3 : (∑ i ∈ s, if wt i = m then coeff i else 0).2.2 = ∑ i ∈ s, if wt i = m then (coeff i).2.2 else 0 := by
    change π3 (∑ i ∈ s, _) = _; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp [π3]
  exact sectC_ext (hs1.trans h1) (hs2.trans h2) (hs3.trans h3)

/-- Fundamental identification of `firstLyapunovVal` with `Re(λ̄ c₃)` for ANY `C⁴` centre parametrization. -/
theorem firstLyapunov_eq_of_centreParam {F : Sect → Sect} {u₀ : Sect} {lam c3 : ℂ}
    {Φ : ℂ → Sect} (ed : CriticalEigData F u₀ lam)
    (hF : ContDiffAt ℝ 4 F u₀) (hF0 : F u₀ = u₀)
    (hlam_norm : ‖lam‖ = 1)
    (hinj1 : ∀ v : SectC, v - ext1 (fderiv ℝ F u₀) v = 0 → v = 0)
    (hinj2 : ∀ v : SectC, lam ^ 2 • v - ext1 (fderiv ℝ F u₀) v = 0 → v = 0)
    (hΦ : ContDiffAt ℝ 4 Φ 0) (hΦ0 : Φ 0 = u₀)
    (hΦ1 : ∀ w : ℂ, ofRealSect (fderiv ℝ Φ 0 w) = w • ed.q + conj w • conjSect ed.q)
    (hconj : (fun w : ℂ => F (Φ w) - Φ (lam * w + c3 * w * (‖w‖ ^ 2 : ℝ))) =O[𝓝 (0 : ℂ)] fun w => ‖w‖ ^ 4) :
    firstLyapunovVal F u₀ lam ed = (conj lam * c3).re := by
  let A := fderiv ℝ F u₀
  let B := second F u₀
  let C := thirdDiff F u₀
  let eθ : ℝ → ℂ := fun θ => Complex.exp (Complex.I * θ)
  let ray : ℝ → ℝ → ℂ := fun θ t => (t : ℂ) * eθ θ
  let ψθ : ℝ → ℝ → ℂ := fun θ t => (t : ℂ) * (lam * eθ θ) + ((t ^ 3 : ℝ) : ℂ) * (c3 * eθ θ)
  have hB_sym : ∀ x y, B x y = B y x := second_symm (hF.of_le (by norm_num))
  have hC01 : ∀ x y z, C x y z = C y x z := thirdDiff_symm_01 (hF.of_le (by norm_num))
  have hC12 : ∀ x y z, C x y z = C x z y := thirdDiff_symm_12 (hF.of_le (by norm_num))
  have hΦB_sym : ∀ x y, second Φ 0 x y = second Φ 0 y x := second_symm (hΦ.of_le (by norm_num))
  have hΦC01 : ∀ x y z, thirdDiff Φ 0 x y z = thirdDiff Φ 0 y x z := thirdDiff_symm_01 (hΦ.of_le (by norm_num))
  have hΦC12 : ∀ x y z, thirdDiff Φ 0 x y z = thirdDiff Φ 0 x z y := thirdDiff_symm_12 (hΦ.of_le (by norm_num))
  -- Expand Φ₂ and Φ₃ in basis (1, I) using z = (1/2)(z + z̄) and y = (1/(2i))(z - z̄)
  let p₁ : ℂ := 1
  let p₂ : ℂ := Complex.I
  let f2 := fun (z₁ z₂ : ℂ) => ofRealSect (second Φ 0 z₁ z₂)
  let f3 := fun (z₁ z₂ z₃ : ℂ) => ofRealSect (thirdDiff Φ 0 z₁ z₂ z₃)
  let h20_Φ : SectC := (1 / 4 : ℂ) • (f2 p₁ p₁ - f2 p₂ p₂ - (2 : ℂ) • Complex.I • f2 p₁ p₂)
  let h11_Φ : SectC := (1 / 4 : ℂ) • (f2 p₁ p₁ + f2 p₂ p₂)
  let h30_Φ : SectC := (1 / 8 : ℂ) • (f3 p₁ p₁ p₁ - (3 : ℂ) • f3 p₁ p₂ p₂ -
      Complex.I • ((3 : ℂ) • f3 p₁ p₁ p₂ - f3 p₂ p₂ p₂))
  let h21_Φ : SectC := (1 / 8 : ℂ) • (f3 p₁ p₁ p₁ + f3 p₁ p₂ p₂ -
      Complex.I • (f3 p₁ p₁ p₂ + f3 p₂ p₂ p₂))
  have hΦ2_exp : ∀ z : ℂ, ofRealSect (second Φ 0 z z) =
      z ^ 2 • h20_Φ + (2 : ℂ) • (z * conj z) • h11_Φ + (conj z) ^ 2 • conjSect h20_Φ := by
    intro z
    have hz : z = z.re • p₁ + z.im • p₂ := by apply Complex.ext <;> simp [p₁, p₂]
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, add_apply, smul_apply, hΦB_sym p₂ p₁, ofRealSect_add, ofRealSect_smul]
    dsimp only [h20_Φ, h11_Φ, f2]
    apply sectC_ext <;> apply Complex.ext <;>
      simp [ofRealSect, conjSect, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two] <;> ring
  have hΦ3_exp : ∀ z : ℂ, ofRealSect (thirdDiff Φ 0 z z z) =
      z ^ 3 • h30_Φ + (3 : ℂ) • (z ^ 2 * conj z) • h21_Φ +
      (3 : ℂ) • (z * conj z ^ 2) • conjSect h21_Φ + (conj z) ^ 3 • conjSect h30_Φ := by
    intro z
    have hz : z = z.re • p₁ + z.im • p₂ := by apply Complex.ext <;> simp [p₁, p₂]
    conv_lhs => rw [hz]
    have h121 : thirdDiff Φ 0 p₁ p₂ p₁ = thirdDiff Φ 0 p₁ p₁ p₂ := hΦC12 p₁ p₂ p₁
    have h211 : thirdDiff Φ 0 p₂ p₁ p₁ = thirdDiff Φ 0 p₁ p₁ p₂ := (hΦC01 p₂ p₁ p₁).trans (hΦC12 p₁ p₂ p₁)
    have h212 : thirdDiff Φ 0 p₂ p₁ p₂ = thirdDiff Φ 0 p₁ p₂ p₂ := hΦC01 p₂ p₁ p₂
    have h221 : thirdDiff Φ 0 p₂ p₂ p₁ = thirdDiff Φ 0 p₁ p₂ p₂ := (hΦC12 p₂ p₂ p₁).trans (hΦC01 p₂ p₁ p₂)
    simp only [map_add, map_smul, add_apply, smul_apply, h121, h211, h212, h221,
      ofRealSect_add, ofRealSect_smul]
    dsimp only [h30_Φ, h21_Φ, f3]
    apply sectC_ext <;> apply Complex.ext <;>
      simp [ofRealSect, conjSect, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_two, pow_three] <;> ring
  -- For every θ, compare order 2 and order 3 derivatives along the ray t ↦ t e^{iθ}
  have hray_eq : ∀ θ : ℝ,
      (eθ θ ^ 2 • (ext2 B ed.q ed.q + ext1 A h20_Φ - lam ^ 2 • h20_Φ) +
       (2 : ℂ) • (ext2 B ed.q (conjSect ed.q) + ext1 A h11_Φ - h11_Φ) +
       conj (eθ θ) ^ 2 • conjSect (ext2 B ed.q ed.q + ext1 A h20_Φ - lam ^ 2 • h20_Φ) = 0) ∧
      (∀ (h11e : h11_Φ = ed.h11) (h20e : h20_Φ = ed.h20),
        let R1 := ext3 C ed.q ed.q (conjSect ed.q) + (2 : ℂ) • ext2 B ed.q ed.h11 +
          ext2 B (conjSect ed.q) ed.h20 + ext1 A h21_Φ - lam • h21_Φ - (2 : ℂ) • (c3 • ed.q)
        let R3 := ext3 C ed.q ed.q ed.q + (3 : ℂ) • ext2 B ed.q ed.h20 + ext1 A h30_Φ - lam ^ 3 • h30_Φ
        eθ θ ^ 3 • R3 + (3 : ℂ) • eθ θ • R1 +
          (3 : ℂ) • conj (eθ θ) • conjSect R1 + conj (eθ θ) ^ 3 • conjSect R3 = 0) := by
    intro θ
    have he_norm : ‖eθ θ‖ = 1 := by simp [eθ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hmul_conj : eθ θ * conj (eθ θ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he_norm]; norm_num
    have hlm : lam * conj lam = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm]; norm_num
    have hray_sm : ContDiffAt ℝ 4 (ray θ) 0 := by
      have h1 : ContDiff ℝ 4 (fun t : ℝ => (t : ℂ) * eθ θ) :=
        (Complex.ofRealCLM.contDiff (n := 4)).mul contDiff_const
      exact h1.contDiffAt
    have hψ_sm : ContDiffAt ℝ 4 (ψθ θ) 0 := by
      have h1 : ContDiff ℝ 4 (fun t : ℝ => (t : ℂ) * (lam * eθ θ) + ((t ^ 3 : ℝ) : ℂ) * (c3 * eθ θ)) :=
        ((Complex.ofRealCLM.contDiff (n := 4)).mul contDiff_const).add
          (((Complex.ofRealCLM.contDiff (n := 4)).comp (contDiff_id.pow 3)).mul contDiff_const)
      exact h1.contDiffAt
    have hray0 : ray θ 0 = 0 := by simp [ray]
    have hψ0 : ψθ θ 0 = 0 := by simp [ψθ]
    have hγ1_sm : ContDiffAt ℝ 4 (Φ ∘ ray θ) 0 := (by rwa [hray0] : ContDiffAt ℝ 4 Φ (ray θ 0)).comp 0 hray_sm
    have hγ2_sm : ContDiffAt ℝ 4 (Φ ∘ ψθ θ) 0 := (by rwa [hψ0] : ContDiffAt ℝ 4 Φ (ψθ θ 0)).comp 0 hψ_sm
    have hf_sm : ContDiffAt ℝ 4 (F ∘ (Φ ∘ ray θ)) 0 :=
      (by rwa [Function.comp_apply, hray0, hΦ0] : ContDiffAt ℝ 4 F ((Φ ∘ ray θ) 0)).comp 0 hγ1_sm
    have hO_ray : (fun t : ℝ => (F ∘ (Φ ∘ ray θ)) t - (Φ ∘ ψθ θ) t) =O[𝓝 (0 : ℝ)] fun t => t ^ 4 := by
      have hrt : Tendsto (ray θ) (𝓝 (0 : ℝ)) (𝓝 0) := by simpa [hray0] using hray_sm.continuousAt.tendsto
      have h1 := hconj.comp_tendsto hrt
      refine h1.congr (fun t => ?_) (fun t => ?_)
      · dsimp only [Function.comp_apply, ray, ψθ]
        have hnm : ‖(t : ℂ) * eθ θ‖ ^ 2 = t ^ 2 := by
          rw [norm_mul, he_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have heq_arg : lam * ((t : ℂ) * eθ θ) + c3 * ((t : ℂ) * eθ θ) * ((‖(t : ℂ) * eθ θ‖ ^ 2 : ℝ) : ℂ) =
            (t : ℂ) * (lam * eθ θ) + ((t ^ 3 : ℝ) : ℂ) * (c3 * eθ θ) := by
          rw [hnm]; push_cast; ring
        rw [heq_arg]
      · dsimp only [Function.comp_apply]
        rw [norm_mul, he_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          show |t| ^ 4 = t ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
    have ⟨he2, he3⟩ := iteratedDeriv_eq_of_sub_isBigO_pow4 hf_sm hγ2_sm hO_ray
    -- Derivatives of ray θ and ψθ θ at 0
    have hray_d1 : deriv (ray θ) 0 = eθ θ := by
      have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).mul_const (eθ θ)
      simpa [ray] using hd.deriv
    have hray_d2 : iteratedDeriv 2 (ray θ) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (ray θ) = fun _ => eθ θ := funext fun t => by
        simpa [ray] using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const (eθ θ)).deriv
      simp [hd1]
    have hray_d3 : iteratedDeriv 3 (ray θ) 0 = 0 := by
      rw [iteratedDeriv_succ]
      have hd2 : iteratedDeriv 2 (ray θ) = fun _ => 0 := funext fun t => by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hd1 : deriv (ray θ) = fun _ => eθ θ := funext fun s => by
          simpa [ray] using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).mul_const (eθ θ)).deriv
        simp [hd1]
      simp [hd2]
    have hψ_d1_fn : ∀ t, deriv (ψθ θ) t = lam * eθ θ + ((3 * t ^ 2 : ℝ) : ℂ) * (c3 * eθ θ) := fun t => by
      have hd1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const (lam * eθ θ)
      have hd2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pow 3 t)).mul_const (c3 * eθ θ))
      have hd : HasDerivAt (ψθ θ) (lam * eθ θ + ((3 * t ^ 2 : ℝ) : ℂ) * (c3 * eθ θ)) t := by
        convert hd1.add hd2 using 1
        · funext s; simp [ψθ]
        · simp only [Complex.ofRealCLM_apply]; push_cast; ring
      exact hd.deriv
    have hψ_d1 : deriv (ψθ θ) 0 = lam * eθ θ := by simp [hψ_d1_fn]
    have hψ_d2_fn : ∀ t, iteratedDeriv 2 (ψθ θ) t = ((6 * t : ℝ) : ℂ) * (c3 * eθ θ) := fun t => by
      rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (ψθ θ) = fun s => lam * eθ θ + ((3 * s ^ 2 : ℝ) : ℂ) * (c3 * eθ θ) from funext hψ_d1_fn]
      have hd : HasDerivAt (fun s : ℝ => lam * eθ θ + ((3 * s ^ 2 : ℝ) : ℂ) * (c3 * eθ θ))
          (((6 * t : ℝ) : ℂ) * (c3 * eθ θ)) t := by
        have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_pow 2 t).const_mul 3)).mul_const (c3 * eθ θ)).const_add (lam * eθ θ)
        convert h1 using 1
        · funext s; simp only [Function.comp_apply, Complex.ofRealCLM_apply]
        · dsimp only [Complex.ofRealCLM_apply]; push_cast; ring
      exact hd.deriv
    have hψ_d2 : iteratedDeriv 2 (ψθ θ) 0 = 0 := by simp [hψ_d2_fn]
    have hψ_d3 : iteratedDeriv 3 (ψθ θ) 0 = (6 : ℂ) * (c3 * eθ θ) := by
      rw [iteratedDeriv_succ, show iteratedDeriv 2 (ψθ θ) = fun s => ((6 * s : ℝ) : ℂ) * (c3 * eθ θ) from funext hψ_d2_fn]
      have hd := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id 0).const_mul 6)).mul_const (c3 * eθ θ))
      simpa using hd.deriv
    -- Apply Faà di Bruno to Φ ∘ ray θ, Φ ∘ ψθ θ, and F ∘ (Φ ∘ ray θ)
    have hΦ_ray : ContDiffAt ℝ 3 Φ (ray θ 0) := by rw [hray0]; exact hΦ.of_le (by norm_num)
    have hΦ_ψ : ContDiffAt ℝ 3 Φ (ψθ θ 0) := by rw [hψ0]; exact hΦ.of_le (by norm_num)
    have hF_γ : ContDiffAt ℝ 3 F ((Φ ∘ ray θ) 0) := by
      rw [Function.comp_apply, hray0, hΦ0]; exact hF.of_le (by norm_num)
    obtain ⟨hγ1_2, hγ1_3⟩ := iteratedDeriv_comp_le3 hΦ_ray (hray_sm.of_le (by norm_num))
    obtain ⟨hγ2_2, hγ2_3⟩ := iteratedDeriv_comp_le3 hΦ_ψ (hψ_sm.of_le (by norm_num))
    obtain ⟨hF_2, hF_3⟩ := iteratedDeriv_comp_le3 hF_γ (hγ1_sm.of_le (by norm_num))
    have hγ1_1 : deriv (Φ ∘ ray θ) 0 = fderiv ℝ Φ 0 (eθ θ) := by
      have hΦd : HasFDerivAt Φ (fderiv ℝ Φ 0) (ray θ 0) := by
        rw [hray0]; exact (hΦ.differentiableAt (by norm_num)).hasFDerivAt
      rw [(hΦd.comp_hasDerivAt 0 (hray_sm.differentiableAt (by norm_num)).hasDerivAt).deriv, hray_d1]
    rw [hray0, hray_d1, hray_d2, map_zero, add_zero] at hγ1_2
    rw [hray0, hray_d1, hray_d2, hray_d3, map_zero, smul_zero, map_zero, add_zero, add_zero] at hγ1_3
    rw [hψ0, hψ_d1, hψ_d2, map_zero, add_zero] at hγ2_2
    rw [hψ0, hψ_d1, hψ_d2, hψ_d3, map_zero, smul_zero, add_zero] at hγ2_3
    simp only [Function.comp_apply, hray0, hΦ0, hγ1_1, hγ1_2, hγ1_3] at hF_2 hF_3
    rw [hF_2, hγ2_2] at he2
    rw [hF_3, hγ2_3] at he3
    have hof2 := congrArg ofRealSect he2
    have hof3 := congrArg ofRealSect he3
    have hD1 : ofRealSect (fderiv ℝ Φ 0 (eθ θ)) = eθ θ • ed.q + conj (eθ θ) • conjSect ed.q := hΦ1 (eθ θ)
    have hB_eq : ∀ u v : Sect, ofRealSect (B u v) = ext2 B (ofRealSect u) (ofRealSect v) := fun u v => (ext2_ofReal B u v).symm
    have hC_eq : ∀ u v w : Sect, ofRealSect (C u v w) = ext3 C (ofRealSect u) (ofRealSect v) (ofRealSect w) :=
      fun u v w => (ext3_ofReal C u v w).symm
    have hA_eq : ∀ u : Sect, ofRealSect (A u) = ext1 A (ofRealSect u) := fun u => (ext1_ofReal A u).symm
    constructor
    · -- Order 2 Fourier identity
      change ofRealSect (B (fderiv ℝ Φ 0 (eθ θ)) (fderiv ℝ Φ 0 (eθ θ)) + A (second Φ 0 (eθ θ) (eθ θ))) =
        ofRealSect (second Φ 0 (lam * eθ θ) (lam * eθ θ)) at hof2
      simp only [ofRealSect_add, hA_eq, hB_eq, hD1, hΦ2_exp, conj_mul, map_mul,
        ext2_add_left, ext2_add_right, ext2_smul_left, ext2_smul_right,
        ext1_add, ext1_smul, smul_smul, mul_pow,
        show lam * eθ θ * (conj lam * conj (eθ θ)) = 1 by calc _ = (lam * conj lam) * (eθ θ * conj (eθ θ)) := by ring
          _ = 1 := by rw [hlm, hmul_conj, mul_one],
        show eθ θ * conj (eθ θ) = 1 from hmul_conj,
        ext2_symm hB_sym (conjSect ed.q) ed.q] at hof2
      have hsub := sub_eq_zero.mpr hof2
      simp only [conjSect_add, conjSect_sub, conjSect_smul, ← ext1_conj, ← ext2_conj, map_pow]
      rw [← hsub]
      simp only [smul_add, smul_sub, smul_smul, ← ext2_conj,
        show eθ θ * conj (eθ θ) = 1 from hmul_conj,
        show conj (eθ θ) * eθ θ = 1 by rw [mul_comm, hmul_conj],
        mul_one, one_mul, pow_two]
      module
    · -- Order 3 Fourier identity (once h11_Φ = ed.h11 and h20_Φ = ed.h20)
      intro h11e h20e
      change ofRealSect (C (fderiv ℝ Φ 0 (eθ θ)) (fderiv ℝ Φ 0 (eθ θ)) (fderiv ℝ Φ 0 (eθ θ)) +
        (3 : ℝ) • B (fderiv ℝ Φ 0 (eθ θ)) (second Φ 0 (eθ θ) (eθ θ)) +
        A (thirdDiff Φ 0 (eθ θ) (eθ θ) (eθ θ))) =
        ofRealSect (thirdDiff Φ 0 (lam * eθ θ) (lam * eθ θ) (lam * eθ θ) +
          fderiv ℝ Φ 0 ((6 : ℂ) * (c3 * eθ θ))) at hof3
      simp only [ofRealSect_add, ofRealSect_smul, Complex.real_smul,
        hA_eq, hB_eq, hC_eq, hD1, hΦ2_exp, hΦ3_exp, h11e, h20e,
        hΦ1 ((6 : ℂ) * (c3 * eθ θ)), conj_mul, map_mul, map_ofNat,
        ext3_add_0, ext3_add_1, ext3_add_2, ext3_smul_0, ext3_smul_1, ext3_smul_2,
        ext2_add_left, ext2_add_right, ext2_smul_left, ext2_smul_right,
        ext1_add, ext1_smul, smul_smul, mul_pow,
        show lam * eθ θ * (conj lam * conj (eθ θ)) = 1 by calc _ = (lam * conj lam) * (eθ θ * conj (eθ θ)) := by ring
          _ = 1 := by rw [hlm, hmul_conj, mul_one],
        show eθ θ * conj (eθ θ) = 1 from hmul_conj,
        ext3_symm_01 hC01 (conjSect ed.q) ed.q,
        ext3_symm_12 hC12 ed.q (conjSect ed.q) ed.q,
        ext3_symm_01 hC01 (conjSect ed.q) (conjSect ed.q) ed.q,
        ext3_symm_12 hC12 (conjSect ed.q) ed.q (conjSect ed.q),
        ext3_symm_12 hC12 ed.q (conjSect ed.q) (conjSect ed.q),
        ext2_symm hB_sym (conjSect ed.h20) ed.q,
        ext2_symm hB_sym ed.h11 (conjSect ed.q),
        ← ext2_conj, ← ext3_conj] at hof3
      have hsub := sub_eq_zero.mpr hof3
      have hqqq_swap : ext3 C (conjSect ed.q) (conjSect ed.q) ed.q =
          ext3 C ed.q (conjSect ed.q) (conjSect ed.q) :=
        (ext3_symm_12 hC12 (conjSect ed.q) (conjSect ed.q) ed.q).trans
          (ext3_symm_01 hC01 (conjSect ed.q) ed.q (conjSect ed.q))
      rw [hqqq_swap] at hsub
      have hh11_real : conjSect ed.h11 = ed.h11 := by
        rw [← h11e]; apply sectC_ext <;> apply Complex.ext <;> simp [h11_Φ, f2, ofRealSect, conjSect]
      have hc1_eq : conjSect (ext2 B ed.q ed.h11) = ext2 B (conjSect ed.q) ed.h11 := by
        rw [← ext2_conj, hh11_real]
      have hc2_eq : conjSect (ext2 B (conjSect ed.q) ed.h20) = ext2 B ed.q (conjSect ed.h20) := by
        rw [← ext2_conj]; simp only [conjSect_conjSect]
      have hc3_eq : conjSect (ext3 C ed.q ed.q (conjSect ed.q)) = ext3 C ed.q (conjSect ed.q) (conjSect ed.q) := by
        rw [← ext3_conj]; simp only [conjSect_conjSect]
        rw [ext3_symm_12 hC12, ext3_symm_01 hC01]
      simp only [conjSect_add, conjSect_sub, conjSect_smul, ← ext1_conj,
        conjSect_conjSect, map_pow, map_ofNat, hc1_eq, hc2_eq, hc3_eq, ← ext2_conj, ← ext3_conj]
      have he_21 : eθ θ ^ 2 * conj (eθ θ) = eθ θ := by
        calc eθ θ ^ 2 * conj (eθ θ) = eθ θ * (eθ θ * conj (eθ θ)) := by ring
          _ = eθ θ := by rw [hmul_conj, mul_one]
      have he_12 : eθ θ * conj (eθ θ) ^ 2 = conj (eθ θ) := by
        calc eθ θ * conj (eθ θ) ^ 2 = (eθ θ * conj (eθ θ)) * conj (eθ θ) := by ring
          _ = conj (eθ θ) := by rw [hmul_conj, one_mul]
      have hl_21 : lam ^ 2 * conj lam = lam := by
        calc lam ^ 2 * conj lam = lam * (lam * conj lam) := by ring
          _ = lam := by rw [hlm, mul_one]
      have hl_12 : lam * conj lam ^ 2 = conj lam := by
        calc lam * conj lam ^ 2 = (lam * conj lam) * conj lam := by ring
          _ = conj lam := by rw [hlm, one_mul]
      have hreord : lam ^ 2 * eθ θ ^ 2 * (conj lam * conj (eθ θ)) = lam * eθ θ := by
        calc lam ^ 2 * eθ θ ^ 2 * (conj lam * conj (eθ θ))
            = (eθ θ ^ 2 * conj (eθ θ)) * (lam ^ 2 * conj lam) := by ring
          _ = lam * eθ θ := by rw [he_21, hl_21]; ring
      have hreord' : lam * eθ θ * (conj lam ^ 2 * conj (eθ θ) ^ 2) = conj lam * conj (eθ θ) := by
        calc lam * eθ θ * (conj lam ^ 2 * conj (eθ θ) ^ 2)
            = (eθ θ * conj (eθ θ) ^ 2) * (lam * conj lam ^ 2) := by ring
          _ = conj lam * conj (eθ θ) := by rw [he_12, hl_12]; ring
      have he_21' : conj (eθ θ) * eθ θ ^ 2 = eθ θ := by rw [mul_comm, he_21]
      have he_12' : conj (eθ θ) ^ 2 * eθ θ = conj (eθ θ) := by rw [mul_comm, he_12]
      have hl_21' : conj lam * lam ^ 2 = lam := by rw [mul_comm, hl_21]
      have hl_12' : conj lam ^ 2 * lam = conj lam := by rw [mul_comm, hl_12]
      have hreord_a : lam ^ 2 * (eθ θ ^ 2 * (conj lam * conj (eθ θ))) = lam * eθ θ := by
        rw [← mul_assoc, hreord]
      have hreord_a' : lam * (eθ θ * (conj lam ^ 2 * conj (eθ θ) ^ 2)) = conj lam * conj (eθ θ) := by
        rw [← mul_assoc, hreord']
      have he_r1 : conj (eθ θ) * (eθ θ * eθ θ) = eθ θ := by
        calc conj (eθ θ) * (eθ θ * eθ θ) = (eθ θ * conj (eθ θ)) * eθ θ := by ring
          _ = eθ θ := by rw [hmul_conj, one_mul]
      have he_r2 : eθ θ * (conj (eθ θ) * conj (eθ θ)) = conj (eθ θ) := by
        calc eθ θ * (conj (eθ θ) * conj (eθ θ)) = (eθ θ * conj (eθ θ)) * conj (eθ θ) := by ring
          _ = conj (eθ θ) := by rw [hmul_conj, one_mul]
      rw [← hsub]
      simp only [smul_add, smul_sub, smul_smul, mul_pow, mul_assoc,
        show lam * conj lam = 1 from hlm, show conj lam * lam = 1 by rw [mul_comm, hlm],
        show eθ θ * conj (eθ θ) = 1 from hmul_conj, show conj (eθ θ) * eθ θ = 1 by rw [mul_comm, hmul_conj],
        hreord, hreord', hreord_a, hreord_a', he_21, he_21', he_12, he_12', he_r1, he_r2,
        hl_21, hl_21', hl_12, hl_12', one_mul, mul_one]
      norm_num
      module
  -- Extract modes 2 and 0 from order 2
  let P2 := ext2 B ed.q ed.q + ext1 A h20_Φ - lam ^ 2 • h20_Φ
  let P0 := ext2 B ed.q (conjSect ed.q) + ext1 A h11_Φ - h11_Φ
  have hP2_poly : ∀ θ : ℝ, ∑ i ∈ (Finset.univ : Finset (Fin 3)),
      Complex.exp (Complex.I * ((![(2 : ℤ), 0, -2] i : ℤ) : ℂ) * θ) •
      ![P2, (2 : ℂ) • P0, conjSect P2] i = 0 := fun θ => by
    have h := (hray_eq θ).1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * θ) = eθ θ ^ 2 := by
      dsimp only [eθ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * θ) = conj (eθ θ) ^ 2 := by
      dsimp only [eθ]; rw [← Complex.exp_conj, ← Complex.exp_nat_mul]; congr 1; simp [Complex.conj_ofReal]; ring
    rw [h1, h2]; simpa [P2, P0] using h
  have hP2_zero : P2 = 0 := by
    have := fourier_proj Finset.univ ![(2 : ℤ), 0, -2] ![P2, (2 : ℂ) • P0, conjSect P2] 2 hP2_poly
    simpa [Fin.sum_univ_three] using this
  have hP0_zero : P0 = 0 := by
    have := fourier_proj Finset.univ ![(2 : ℤ), 0, -2] ![P2, (2 : ℂ) • P0, conjSect P2] 0 hP2_poly
    have h2 : (2 : ℂ) • P0 = 0 := by simpa [Fin.sum_univ_three] using this
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hh20_eq : h20_Φ = ed.h20 := sub_eq_zero.mp (hinj2 (h20_Φ - ed.h20) (by
    rw [smul_sub, ext1_sub]
    have h1 : lam ^ 2 • h20_Φ - ext1 A h20_Φ = ext2 B ed.q ed.q := by
      rw [show lam ^ 2 • h20_Φ - ext1 A h20_Φ = -P2 + ext2 B ed.q ed.q by dsimp only [P2]; abel,
        hP2_zero, neg_zero, zero_add]
    have h2 : lam ^ 2 • ed.h20 - ext1 A ed.h20 = ext2 B ed.q ed.q := ed.eq_h20
    rw [show (lam ^ 2 • h20_Φ - lam ^ 2 • ed.h20) - (ext1 A h20_Φ - ext1 A ed.h20) =
      (lam ^ 2 • h20_Φ - ext1 A h20_Φ) - (lam ^ 2 • ed.h20 - ext1 A ed.h20) by abel, h1, h2, sub_self]))
  have hh11_eq : h11_Φ = ed.h11 := sub_eq_zero.mp (hinj1 (h11_Φ - ed.h11) (by
    rw [ext1_sub]
    have h1 : h11_Φ - ext1 A h11_Φ = ext2 B ed.q (conjSect ed.q) := by
      rw [show h11_Φ - ext1 A h11_Φ = -P0 + ext2 B ed.q (conjSect ed.q) by dsimp only [P0]; abel,
        hP0_zero, neg_zero, zero_add]
    have h2 : ed.h11 - ext1 A ed.h11 = ext2 B ed.q (conjSect ed.q) := ed.eq_h11
    rw [show (h11_Φ - ed.h11) - (ext1 A h11_Φ - ext1 A ed.h11) =
      (h11_Φ - ext1 A h11_Φ) - (ed.h11 - ext1 A ed.h11) by abel, h1, h2, sub_self]))
  -- Extract mode 1 from order 3
  let R1 := ext3 C ed.q ed.q (conjSect ed.q) + (2 : ℂ) • ext2 B ed.q ed.h11 +
    ext2 B (conjSect ed.q) ed.h20 + ext1 A h21_Φ - lam • h21_Φ - (2 : ℂ) • (c3 • ed.q)
  let R3 := ext3 C ed.q ed.q ed.q + (3 : ℂ) • ext2 B ed.q ed.h20 + ext1 A h30_Φ - lam ^ 3 • h30_Φ
  have hP3_poly : ∀ θ : ℝ, ∑ i ∈ (Finset.univ : Finset (Fin 4)),
      Complex.exp (Complex.I * ((![(3 : ℤ), 1, -1, -3] i : ℤ) : ℂ) * θ) •
      ![R3, (3 : ℂ) • R1, (3 : ℂ) • conjSect R1, conjSect R3] i = 0 := fun θ => by
    have h := (hray_eq θ).2 hh11_eq hh20_eq
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : Complex.exp (Complex.I * ((3 : ℤ) : ℂ) * θ) = eθ θ ^ 3 := by
      dsimp only [eθ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * θ) = eθ θ := by
      dsimp only [eθ]; congr 1; push_cast; ring
    have h3 : Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * θ) = conj (eθ θ) := by
      dsimp only [eθ]; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
    have h4 : Complex.exp (Complex.I * ((-3 : ℤ) : ℂ) * θ) = conj (eθ θ) ^ 3 := by
      dsimp only [eθ]; rw [← Complex.exp_conj, ← Complex.exp_nat_mul]; congr 1; simp [Complex.conj_ofReal]; ring
    rw [h1, h2, h3, h4]
    rw [show eθ θ • (3 : ℂ) • R1 = (3 : ℂ) • eθ θ • R1 from smul_comm _ _ _,
        show conj (eθ θ) • (3 : ℂ) • conjSect R1 = (3 : ℂ) • conj (eθ θ) • conjSect R1 from smul_comm _ _ _]
    exact h
  have hR1_zero : R1 = 0 := by
    have := fourier_proj Finset.univ ![(3 : ℤ), 1, -1, -3]
      ![R3, (3 : ℂ) • R1, (3 : ℂ) • conjSect R1, conjSect R3] 1 hP3_poly
    have h3 : (3 : ℂ) • R1 = 0 := by simpa [Fin.sum_univ_four] using this
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have hdual := congrArg ed.dual hR1_zero
  dsimp only [R1, A] at hdual
  simp only [map_zero, map_sub, map_add, map_smul, ed.dual_eig, ed.dual_norm, smul_eq_mul, mul_one] at hdual
  have hc3_eq : c3 = (1 / 2 : ℂ) * ed.dual
      (ext3 C ed.q ed.q (conjSect ed.q) + (2 : ℂ) • ext2 B ed.q ed.h11 +
        ext2 B (conjSect ed.q) ed.h20) := by
    have hd_eq : ed.dual (ext3 C ed.q ed.q (conjSect ed.q) + (2 : ℂ) • ext2 B ed.q ed.h11 +
        ext2 B (conjSect ed.q) ed.h20) - 2 * c3 = 0 := by
      simp only [map_add, map_smul, smul_eq_mul] at hdual ⊢; linear_combination hdual
    linear_combination -hd_eq / 2
  unfold firstLyapunovVal
  rw [hc3_eq]; congr 1
  dsimp only [B, C]; ring

/-! ### Part 3: §5.4 Step 1 (`ψ`, `C_*`, eqs. (5.13)–(5.15)) and Steps 2–3 (`κ`, eq. (5.17), (2.13)) -/

/-- Complete §5.4 Lyapunov coefficient data and equation (2.13). -/
structure LyapunovData {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit) where
  nf : NormalFormData hyp ret red hc
  ψ : ℝ × CPar → ℝ
  Cstar : ℝ × CPar → ℝ
  H : ℝ × ℝ → ℝ
  κ : ℝ → ℂ
  contDiffPsi : ∀ᶠ q : ℝ × CPar in 𝓝 (0, 0), ContDiffAt ℝ 6 ψ q
  contDiffCstar : ∀ᶠ q : ℝ × CPar in 𝓝 (0, 0), ContDiffAt ℝ 6 Cstar q
  smoothH : SmoothNear H (0, 0)
  smoothKappa : SmoothNear κ 0
  psiSolves : ∀ᶠ q : ℝ × CPar in 𝓝 (0, 0), nf.B1 ((q.1, ψ q), q.2) = 0
  psiZero : ∀ᶠ p : CPar in 𝓝 0, ψ (0, p) = 0
  CstarDef : ∀ q : ℝ × CPar, Cstar q = nf.C1 ((q.1, ψ q), q.2)
  psiDeriv : HasDerivAt (fun I : ℝ => ψ (I, 0)) (-2 * cf.η / cf.β) 0
  CstarDeriv : HasDerivAt (fun I : ℝ => Cstar (I, 0)) (2 * cf.cubic) 0
  CstarParam : ∀ᶠ p : CPar in 𝓝 0, Cstar (0, p) = p.1 * H (p.1, p.2 ^ 2)
  HZero : H (0, 0) = cf.rho
  kappaZero : κ 0 = 1
  exactFormula : ∀ᶠ δ : ℝ in 𝓝 0, δ ≠ 0 →
    firstLyapunov (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2)))
      (nf.A ((0, 0), (0, δ))) = deriv (fun I : ℝ => Cstar (I, (0, δ))) 0 / (2 * ‖κ δ‖ ^ 2)
  asymptotic : (fun eps : ℝ =>
    firstLyapunov (step ret.K (curve crit eps)) (branch (curve crit eps))
      (upper ret.K branch rate (curve crit eps)) - cf.cubic) =O[𝓝[>] (0 : ℝ)] fun eps => eps

/-- Step 1a of §5.4: construct `ψ` solving `B₁((I, ψ(I, p)), p) = 0`, with `ψ(0, p) = 0` and `ψ_I(0, 0) = -2η/β`. -/
private lemma lyapunov_B1_psi {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (ha : 0 < cf.a) (nf : NormalFormData hyp ret red hc) :
    ∃ ψ : ℝ × CPar → ℝ,
      (∀ᶠ q : ℝ × CPar in 𝓝 (0, 0), ContDiffAt ℝ 6 ψ q) ∧
      (∀ᶠ q : ℝ × CPar in 𝓝 (0, 0), nf.B1 ((q.1, ψ q), q.2) = 0) ∧
      (∀ᶠ p : CPar in 𝓝 0, ψ (0, p) = 0) ∧
      HasDerivAt (fun I : ℝ => ψ (I, 0)) (-2 * cf.η / cf.β) 0 := by
  have hβ_ne : cf.β ≠ 0 := fun h => hyp.simple.1 (by simp [h])
  have hB1_Z : ∀ᶠ Z : ℝ in 𝓝 0, nf.B1 ((0, Z), 0) = cf.β * Z := by
    have ht : Tendsto (fun Z : ℝ => (((0 : ℂ), Z), (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).tendsto 0
    filter_upwards [ht.eventually nf.avgZ] with Z hZ
    have h0 := (avgDriftZ hyp ret ha 0 Z).self_of_nhds
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hZ
    rw [show nf.B1 ((0, Z), 0) = nf.B1 ((0, Z), (0, 0)) from rfl, hZ, h0]
    simp [rotAvg, fromW_zero ha]
  have hB1_dZ : HasDerivAt (fun Z : ℝ => nf.B1 ((0, Z), 0)) cf.β 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul cf.β).congr_of_eventuallyEq hB1_Z
  have hB1_dI : HasDerivAt (fun I : ℝ => nf.B1 ((I, 0), 0)) (2 * cf.η) 0 := by
    have hcd : ContDiffAt ℝ 2 (fun I : ℝ => nf.B1 ((I, 0), 0)) 0 :=
      ContDiffAt.comp (g := nf.B1) (f := fun I : ℝ => ((I, (0 : ℝ)), (0 : CPar))) 0
        (nf.contDiffB1.self_of_nhds.of_le (by norm_num))
        ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)
    have h0 : nf.B1 ((0, 0), 0) = 0 := (nf.fixesZero.self_of_nhds).2.2.2.1
    have hO : (fun r : ℝ => nf.B1 ((r ^ 2, 0), 0) - 2 * cf.η * r ^ 2) =O[𝓝 (0 : ℝ)] fun r => r ^ 4 := by
      have ht : Tendsto (fun r : ℝ => ((((r : ℂ), (0 : ℝ)), (0 : ℝ)))) (𝓝 0) (𝓝 (0, 0)) :=
        ((Complex.continuous_ofReal.prodMk continuous_const).prodMk continuous_const).tendsto 0
      have havg := ((avgR2_asymp ha).comp_tendsto (Complex.continuous_ofReal.tendsto 0)).const_mul_left cf.η
      refine havg.congr' ?_ (Eventually.of_forall fun r => by
        simp [Complex.norm_real, Real.norm_eq_abs,
          show |r| ^ 4 = r ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]])
      filter_upwards [ht.eventually nf.avgZ,
        (Complex.continuous_ofReal.tendsto 0).eventually (avgDriftZ hyp ret ha 0 0)] with r h1 h2
      have hnm : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [hnm] at h1 ⊢
      rw [show nf.B1 ((r ^ 2, 0), 0) = nf.B1 ((r ^ 2, 0), (0, 0)) from rfl, h1, h2]
      dsimp only [Function.comp_apply]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    exact hasDerivAt_of_comp_sq_isBigO hcd h0 hO
  let G : (ℝ × CPar) × ℝ → ℝ := fun q => nf.B1 ((q.1.1, q.2), q.1.2)
  have hG_sm : ∀ᶠ q : (ℝ × CPar) × ℝ in 𝓝 ((0, 0), 0), ContDiffAt ℝ 6 G q := by
    have ht : Tendsto (fun q : (ℝ × CPar) × ℝ => ((q.1.1, q.2), q.1.2)) (𝓝 ((0, 0), 0)) (𝓝 ((0, 0), 0)) :=
      ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd).tendsto _
    filter_upwards [ht.eventually nf.contDiffB1] with q hq
    exact hq.comp q ((contDiffAt_fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd)
  have hG_0 : G ((0, 0), 0) = 0 := (nf.fixesZero.self_of_nhds).2.2.2.1
  have hG_inv : (fderiv ℝ G ((0, 0), 0) ∘L ContinuousLinearMap.inr ℝ (ℝ × CPar) ℝ).IsInvertible := by
    apply invertible_scalar
    change fderiv ℝ G ((0, 0), 0) ((0, 0), 1) ≠ 0
    have hd : HasDerivAt (fun Z : ℝ => G ((0, 0), Z)) (fderiv ℝ G ((0, 0), 0) ((0, 0), 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := G) (f := fun Z : ℝ => (((0 : ℝ), (0 : CPar)), Z)) (0 : ℝ)
        (hG_sm.self_of_nhds.differentiableAt (by norm_num)).hasFDerivAt
        ((hasDerivAt_const (0 : ℝ) ((0 : ℝ), (0 : CPar))).prodMk (hasDerivAt_id (0 : ℝ)))
    rwa [hd.unique hB1_dZ]
  obtain ⟨ψ, hψ⟩ := implicit_near_C 6 (by norm_num) hG_sm hG_0 hG_inv
  have hψ_z : ∀ᶠ p : CPar in 𝓝 0, ψ (0, p) = 0 := by
    have ht : Tendsto (fun p : CPar => (((0 : ℝ), p), (0 : ℝ))) (𝓝 0) (𝓝 ((0, 0), 0)) :=
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).tendsto 0
    filter_upwards [nf.fixesZero, ht.eventually hψ.unique] with p hfp hu
    exact hu.mp hfp.2.2.2.1
  have hψ_dI : HasDerivAt (fun I : ℝ => ψ (I, 0)) (-2 * cf.η / cf.β) 0 := by
    have hψ_I_cd : ContDiffAt ℝ 6 (fun I : ℝ => ψ (I, (0 : CPar))) 0 :=
      ContDiffAt.comp (g := ψ) (f := fun I : ℝ => (I, (0 : CPar))) (0 : ℝ)
        hψ.contDiff.self_of_nhds (contDiffAt_id.prodMk contDiffAt_const)
    have hdψ : HasDerivAt (fun I : ℝ => ψ (I, 0)) (deriv (fun I => ψ (I, 0)) 0) 0 :=
      (hψ_I_cd.differentiableAt (by norm_num)).hasDerivAt
    have hdB : HasFDerivAt nf.B1 (fderiv ℝ nf.B1 ((0, 0), 0)) ((0, 0), 0) :=
      (nf.contDiffB1.self_of_nhds.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasDerivAt (fun I : ℝ => nf.B1 ((I, ψ (I, 0)), 0))
        (fderiv ℝ nf.B1 ((0, 0), 0) ((1, deriv (fun I => ψ (I, 0)) 0), 0)) 0 := by
      have harg : HasDerivAt (fun I : ℝ => ((I, ψ (I, 0)), (0 : CPar)))
          ((1, deriv (fun I => ψ (I, 0)) 0), 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).prodMk hdψ).prodMk (hasDerivAt_const (0 : ℝ) (0 : CPar))
      have hdB' : HasFDerivAt nf.B1 (fderiv ℝ nf.B1 ((0, 0), 0)) ((0, ψ (0, 0)), (0 : CPar)) := by
        rw [show ψ (0, 0) = 0 from hψ.initial]; exact hdB
      exact HasFDerivAt.comp_hasDerivAt (l := nf.B1) (f := fun I : ℝ => ((I, ψ (I, 0)), (0 : CPar)))
        (0 : ℝ) hdB' harg
    have hzero : HasDerivAt (fun I : ℝ => nf.B1 ((I, ψ (I, 0)), 0)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      have ht : Tendsto (fun I : ℝ => (I, (0 : CPar))) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_id.prodMk continuous_const).tendsto 0
      exact ht.eventually hψ.solves
    have hlin_sum : fderiv ℝ nf.B1 ((0, 0), 0) ((1, deriv (fun I => ψ (I, 0)) 0), 0) =
        2 * cf.η + cf.β * deriv (fun I => ψ (I, 0)) 0 := by
      have hsplit : (((1 : ℝ), deriv (fun I => ψ (I, 0)) 0), (0 : CPar)) =
          ((1, 0), 0) + deriv (fun I => ψ (I, 0)) 0 • ((0, 1), 0) := by ext <;> simp
      rw [hsplit, map_add, map_smul, smul_eq_mul]
      have h1 : fderiv ℝ nf.B1 ((0, 0), 0) ((1, 0), 0) = 2 * cf.η :=
        (HasFDerivAt.comp_hasDerivAt (l := nf.B1) (f := fun I : ℝ => ((I, (0 : ℝ)), (0 : CPar)))
          (0 : ℝ) hdB (((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).prodMk
          (hasDerivAt_const (0 : ℝ) (0 : CPar)))).unique hB1_dI
      have h2 : fderiv ℝ nf.B1 ((0, 0), 0) ((0, 1), 0) = cf.β :=
        (HasFDerivAt.comp_hasDerivAt (l := nf.B1) (f := fun Z : ℝ => (((0 : ℝ), Z), (0 : CPar)))
          (0 : ℝ) hdB (((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))).prodMk
          (hasDerivAt_const (0 : ℝ) (0 : CPar)))).unique hB1_dZ
      rw [h1, h2]; ring
    have heq : 2 * cf.η + cf.β * deriv (fun I => ψ (I, 0)) 0 = 0 := by
      rw [← hlin_sum]; exact hcomp.unique hzero
    have hd_val : deriv (fun I => ψ (I, 0)) 0 = -2 * cf.η / cf.β := by
      field_simp [hβ_ne]; linarith
    rwa [hd_val] at hdψ
  exact ⟨ψ, hψ.contDiff, hψ.solves, hψ_z, hψ_dI⟩

/-- Step 1b of §5.4: compute `C₁` derivatives and `C_*(I, p) = C₁((I, ψ(I, p)), p)` (eq. (5.14)). -/
private lemma lyapunov_C1_Cstar {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (ha : 0 < cf.a) (nf : NormalFormData hyp ret red hc)
    {ψ : ℝ × CPar → ℝ}
    (hψ_cd : ∀ᶠ q : ℝ × CPar in 𝓝 (0, 0), ContDiffAt ℝ 6 ψ q)
    (hψ_z0 : ψ (0, 0) = 0)
    (hψ_dI : HasDerivAt (fun I : ℝ => ψ (I, 0)) (-2 * cf.η / cf.β) 0) :
    let Cstar : ℝ × CPar → ℝ := fun q => nf.C1 ((q.1, ψ q), q.2)
    (∀ᶠ q : ℝ × CPar in 𝓝 (0, 0), ContDiffAt ℝ 6 Cstar q) ∧
    HasDerivAt (fun I : ℝ => Cstar (I, 0)) (2 * cf.cubic) 0 := by
  have hβ_ne : cf.β ≠ 0 := fun h => hyp.simple.1 (by simp [h])
  have hC1_Z : ∀ᶠ Z : ℝ in 𝓝 0, nf.C1 ((0, Z), 0) = cf.e * Z / cf.a := by
    obtain ⟨r1, hr1, hrb1⟩ := Metric.eventually_nhds_iff.mp nf.avgI
    obtain ⟨r2, hr2, hrb2⟩ := Metric.eventually_nhds_iff.mp nf.contDiffC1
    let r := min r1 r2
    have hr : 0 < r := lt_min hr1 hr2
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with Z hZ
    have hZr : |Z| < r := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hZ
    have hC1_cdZ : ContDiffAt ℝ 6 nf.C1 ((0, Z), 0) := hrb2 (by
      rw [Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right, dist_zero_right]
      simp only [norm_zero, Real.norm_eq_abs, max_lt_iff]
      exact ⟨⟨hr.trans_le (min_le_right _ _), hZr.trans_le (min_le_right _ _)⟩, hr.trans_le (min_le_right _ _)⟩)
    have hcont : ContinuousAt (fun t : ℝ => nf.C1 ((t ^ 2, Z), 0)) 0 :=
      ContinuousAt.comp (g := nf.C1) (f := fun t : ℝ => ((t ^ 2, Z), (0 : CPar)))
        (by simpa using hC1_cdZ.continuousAt) (by fun_prop)
    have hlim_rhs : Tendsto (fun t : ℝ =>
        (1 / 2 : ℝ) * (cf.e * Z / cf.a) * (rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 2) t / t ^ 2) +
        (cf.γ / (6 * cf.a)) * (rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 4) t / t ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (cf.e * Z / cf.a)) := by
      have h1 : Tendsto (fun t : ℝ =>
          rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 2) t / t ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 2) := by
        have hO := ((avgER2_asymp ha).comp_tendsto (Complex.continuous_ofReal.tendsto 0)).mono
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        obtain ⟨C, _, hC⟩ := hO.exists_pos
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [eventually_mem_nhdsWithin, hC.bound,
          nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun t : ℝ => C * t ^ 2) 0).eventually
            (by simpa using gt_mem_nhds hε))] with t ht hbd hlt
        simp only [Function.comp_apply, Real.dist_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          show |t| ^ 4 = t ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul],
          abs_of_pos (pow_pos ht 4)] at hbd ⊢
        have hdiv : |rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 2) t / t ^ 2 - 2| =
            |rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 2) t - 2 * t ^ 2| / t ^ 2 := by
          rw [show rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 2) t / t ^ 2 - 2 =
            (rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 2) t - 2 * t ^ 2) / t ^ 2 by
              field_simp [ht.ne'], abs_div, abs_of_pos (sq_pos_of_pos ht)]
        rw [hdiv, div_lt_iff₀ (sq_pos_of_pos ht)]
        calc _ ≤ C * t ^ 4 := hbd
          _ = (C * t ^ 2) * t ^ 2 := by ring
          _ < ε * t ^ 2 := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos ht)
      have h2 : Tendsto (fun t : ℝ =>
          rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 4) t / t ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hO := ((avgER4_asymp ha).comp_tendsto (Complex.continuous_ofReal.tendsto 0)).mono
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        obtain ⟨C, _, hC⟩ := hO.exists_pos
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [eventually_mem_nhdsWithin, hC.bound,
          nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun t : ℝ => 6 * t ^ 2 + C * t ^ 4) 0).eventually
            (by simpa using gt_mem_nhds hε))] with t ht hbd hlt
        simp only [Function.comp_apply, Real.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs,
          show |t| ^ 4 = t ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul],
          show |t| ^ 6 = t ^ 6 by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul],
          abs_of_pos (pow_pos ht 6)] at hbd ⊢
        rw [abs_div, abs_of_pos (sq_pos_of_pos ht), div_lt_iff₀ (sq_pos_of_pos ht)]
        have htri : |rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 4) t| ≤
            6 * t ^ 4 + C * t ^ 6 := by
          have := abs_add_le (rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 4) t - 6 * t ^ 4) (6 * t ^ 4)
          have hpos6 : 0 < 6 * t ^ 4 := mul_pos (by norm_num) (pow_pos ht 4)
          simp only [sub_add_cancel, abs_of_pos hpos6] at this
          linarith
        calc _ ≤ 6 * t ^ 4 + C * t ^ 6 := htri
          _ = (6 * t ^ 2 + C * t ^ 4) * t ^ 2 := by ring
          _ < ε * t ^ 2 := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos ht)
      have := (h1.const_mul ((1 / 2 : ℝ) * (cf.e * Z / cf.a))).add (h2.const_mul (cf.γ / (6 * cf.a)))
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have hlim_eq : Tendsto (fun t : ℝ => nf.C1 ((t ^ 2, Z), 0)) (𝓝[>] (0 : ℝ)) (𝓝 (cf.e * Z / cf.a)) := by
      refine hlim_rhs.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr),
        nhdsWithin_le_nhds ((Complex.continuous_ofReal.tendsto 0).eventually (avgDriftI hyp ret ha 0 Z))]
        with t ht htr hdr
      have htm : |t| < r := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using htr
      have havg := hrb1 (y := (((t : ℂ), Z), (0 : ℝ))) (by
        rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
        exact ⟨⟨by simpa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using htm.trans_le (min_le_left _ _),
                by simpa [dist_zero_right, Real.norm_eq_abs] using hZr.trans_le (min_le_left _ _)⟩,
               by simpa [dist_zero_right] using hr.trans_le (min_le_left _ _)⟩)
      have hnm : ‖(t : ℂ)‖ ^ 2 = t ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [hnm] at havg
      rw [show nf.C1 ((t ^ 2, Z), 0) = nf.C1 ((t ^ 2, Z), (0, 0)) from rfl]
      have hmul : t ^ 2 * nf.C1 ((t ^ 2, Z), (0, 0)) =
          (1 / 2 : ℝ) * (cf.e * Z / cf.a) * rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 2) t +
          (cf.γ / (6 * cf.a)) * rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 4) t := by
        rw [havg, hdr]; ring
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
      rw [← mul_div_cancel_left₀ (nf.C1 ((t ^ 2, Z), (0, 0))) ht2, hmul]
      field_simp [ht2]
    exact tendsto_nhds_unique (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim_eq
  let Cstar : ℝ × CPar → ℝ := fun q => nf.C1 ((q.1, ψ q), q.2)
  have hCstar_cd : ∀ᶠ q : ℝ × CPar in 𝓝 (0, 0), ContDiffAt ℝ 6 Cstar q := by
    have ht : Tendsto (fun q : ℝ × CPar => ((q.1, ψ q), q.2)) (𝓝 (0, 0)) (𝓝 ((0, 0), 0)) := by
      have hc' : ContinuousAt ψ (0, 0) := hψ_cd.self_of_nhds.continuousAt
      simpa [hψ_z0] using ((continuousAt_fst.prodMk hc').prodMk continuousAt_snd).tendsto
    filter_upwards [hψ_cd, ht.eventually nf.contDiffC1] with q hψq hC1q
    exact hC1q.comp q ((contDiffAt_fst.prodMk hψq).prodMk contDiffAt_snd)
  have hC1_dZ : HasDerivAt (fun Z : ℝ => nf.C1 ((0, Z), 0)) (cf.e / cf.a) 0 := by
    have hd : HasDerivAt (fun Z : ℝ => (cf.e / cf.a) * Z) (cf.e / cf.a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (cf.e / cf.a)
    exact hd.congr_of_eventuallyEq (hC1_Z.mono fun Z hZ => by dsimp only; rw [hZ]; ring)
  have hC1_dI : HasDerivAt (fun I : ℝ => nf.C1 ((I, 0), 0)) (cf.γ / cf.a) 0 := by
    have hcd : ContDiffAt ℝ 2 (fun I : ℝ => nf.C1 ((I, 0), 0)) 0 :=
      ContDiffAt.comp (g := nf.C1) (f := fun I : ℝ => ((I, (0 : ℝ)), (0 : CPar))) 0
        (nf.contDiffC1.self_of_nhds.of_le (by norm_num))
        ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)
    have h0 : nf.C1 ((0, 0), 0) = 0 := by simpa using hC1_Z.self_of_nhds
    have hO : (fun r : ℝ => nf.C1 ((r ^ 2, 0), 0) - cf.γ / cf.a * r ^ 2) =O[𝓝 (0 : ℝ)] fun r => r ^ 4 := by
      have ht : Tendsto (fun r : ℝ => (((r : ℂ), (0 : ℝ)), (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
        ((Complex.continuous_ofReal.prodMk continuous_const).prodMk continuous_const).tendsto 0
      have hO6 := ((avgER4_asymp ha).comp_tendsto (Complex.continuous_ofReal.tendsto 0)).const_mul_left (cf.γ / (6 * cf.a))
      obtain ⟨C, _, hC⟩ := hO6.exists_pos
      refine IsBigO.of_bound C ?_
      filter_upwards [ht.eventually nf.avgI,
        (Complex.continuous_ofReal.tendsto 0).eventually (avgDriftI hyp ret ha 0 0), hC.bound]
        with r h1 h2 hbd
      have hnm : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hnm4 : ‖(r : ℂ)‖ ^ 4 = r ^ 4 := by rw [Complex.norm_real, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      have hnm6 : ‖(r : ℂ)‖ ^ 6 = r ^ 6 := by rw [Complex.norm_real, Real.norm_eq_abs, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
      simp only [Function.comp_apply, hnm, hnm4, hnm6, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ r ^ 4),
        abs_of_nonneg (by positivity : 0 ≤ r ^ 6)] at h1 h2 hbd ⊢
      by_cases hr : r = 0
      · subst hr; simp [h0]
      · have hsq : 0 < r ^ 2 := sq_pos_of_ne_zero hr
        have hmul_eq : r ^ 2 * (nf.C1 ((r ^ 2, 0), 0) - cf.γ / cf.a * r ^ 2) =
            cf.γ / (6 * cf.a) * (rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 4) r - 6 * r ^ 4) := by
          rw [mul_sub, show r ^ 2 * nf.C1 ((r ^ 2, 0), 0) = r ^ 2 * nf.C1 ((r ^ 2, 0), (0, 0)) from rfl, h1, h2]
          simp only [zero_mul, mul_zero, add_zero, zero_add, zero_div]; ring
        have h1' : r ^ 2 * |nf.C1 ((r ^ 2, 0), 0) - cf.γ / cf.a * r ^ 2| ≤ r ^ 2 * (C * r ^ 4) := by
          calc r ^ 2 * |nf.C1 ((r ^ 2, 0), 0) - cf.γ / cf.a * r ^ 2|
              = |r ^ 2| * |nf.C1 ((r ^ 2, 0), 0) - cf.γ / cf.a * r ^ 2| := by rw [abs_of_pos hsq]
            _ = |r ^ 2 * (nf.C1 ((r ^ 2, 0), 0) - cf.γ / cf.a * r ^ 2)| := (abs_mul _ _).symm
            _ = |cf.γ / (6 * cf.a) * (rotAvg (fun z => Real.exp ((fromW cf.a z).2 / cf.a) * (fromW cf.a z).1 ^ 4) r - 6 * r ^ 4)| := by rw [hmul_eq]
            _ ≤ C * r ^ 6 := hbd
            _ = r ^ 2 * (C * r ^ 4) := by ring
        exact le_of_mul_le_mul_left h1' hsq
    exact hasDerivAt_of_comp_sq_isBigO hcd h0 hO
  have hCstar_dI : HasDerivAt (fun I : ℝ => Cstar (I, 0)) (2 * cf.cubic) 0 := by
    have hdC : HasFDerivAt nf.C1 (fderiv ℝ nf.C1 ((0, 0), 0)) ((0, 0), 0) :=
      (nf.contDiffC1.self_of_nhds.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasDerivAt (fun I : ℝ => nf.C1 ((I, ψ (I, 0)), 0))
        (fderiv ℝ nf.C1 ((0, 0), 0) ((1, -2 * cf.η / cf.β), 0)) 0 := by
      have harg : HasDerivAt (fun I : ℝ => ((I, ψ (I, 0)), (0 : CPar)))
          ((1, -2 * cf.η / cf.β), 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).prodMk hψ_dI).prodMk (hasDerivAt_const (0 : ℝ) (0 : CPar))
      have hdC' : HasFDerivAt nf.C1 (fderiv ℝ nf.C1 ((0, 0), 0)) ((0, ψ (0, 0)), (0 : CPar)) := by
        rw [hψ_z0]; exact hdC
      exact HasFDerivAt.comp_hasDerivAt (l := nf.C1) (f := fun I : ℝ => ((I, ψ (I, 0)), (0 : CPar)))
        (0 : ℝ) hdC' harg
    have hlin : fderiv ℝ nf.C1 ((0, 0), 0) ((1, -2 * cf.η / cf.β), 0) = 2 * cf.cubic := by
      have hsplit : (((1 : ℝ), -2 * cf.η / cf.β), (0 : CPar)) =
          ((1, 0), 0) + (-2 * cf.η / cf.β) • ((0, 1), 0) := by ext <;> simp
      rw [hsplit, map_add, map_smul, smul_eq_mul]
      have h1 : fderiv ℝ nf.C1 ((0, 0), 0) ((1, 0), 0) = cf.γ / cf.a :=
        (HasFDerivAt.comp_hasDerivAt (l := nf.C1) (f := fun I : ℝ => ((I, (0 : ℝ)), (0 : CPar)))
          (0 : ℝ) hdC (((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).prodMk
          (hasDerivAt_const (0 : ℝ) (0 : CPar)))).unique hC1_dI
      have h2 : fderiv ℝ nf.C1 ((0, 0), 0) ((0, 1), 0) = cf.e / cf.a :=
        (HasFDerivAt.comp_hasDerivAt (l := nf.C1) (f := fun Z : ℝ => (((0 : ℝ), Z), (0 : CPar)))
          (0 : ℝ) hdC (((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))).prodMk
          (hasDerivAt_const (0 : ℝ) (0 : CPar)))).unique hC1_dZ
      rw [h1, h2]; unfold Coeff.cubic; field_simp [ha.ne', hβ_ne]; ring
    rwa [hlin] at hcomp
  exact ⟨hCstar_cd, hCstar_dI⟩

/-- Step 1c of §5.4: eq. (5.15), `C_*(0, (ν, δ)) = ν H(ν, δ²)` with `H(0, 0) = ρ`. -/
private lemma lyapunov_H_param {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (nf : NormalFormData hyp ret red hc)
    {ψ Cstar : ℝ × CPar → ℝ}
    (hCstar_cd : ∀ᶠ q : ℝ × CPar in 𝓝 (0, 0), ContDiffAt ℝ 6 Cstar q)
    (hψ_z : ∀ᶠ p : CPar in 𝓝 0, ψ (0, p) = 0)
    (hCstar_def : ∀ q : ℝ × CPar, Cstar q = nf.C1 ((q.1, ψ q), q.2)) :
    ∃ H : ℝ × ℝ → ℝ,
      SmoothNear H (0, 0) ∧
      (∀ᶠ p : CPar in 𝓝 0, Cstar (0, p) = p.1 * H (p.1, p.2 ^ 2)) ∧
      H (0, 0) = cf.rho := by
  let f : ℝ × ℝ → ℝ := fun q => modulusSq ret.K branch rate (crit q.2 + q.2 * q.1, q.2) - 1
  have hf_sm : SmoothNear f (0, 0) := by
    have harg_c : ContinuousAt (fun q : ℝ × ℝ => (crit q.2 + q.2 * q.1, q.2)) ((0 : ℝ), (0 : ℝ)) :=
      (ContinuousAt.comp (g := crit) (f := Prod.snd) hc.smooth.atBase.continuousAt
        (continuousAt_snd (p := ((0 : ℝ), (0 : ℝ)))) |>.add
        ((continuousAt_snd (p := ((0 : ℝ), (0 : ℝ)))).mul (continuousAt_fst (p := ((0 : ℝ), (0 : ℝ)))))).prodMk
        (continuousAt_snd (p := ((0 : ℝ), (0 : ℝ))))
    have ht : Tendsto (fun q : ℝ × ℝ => (crit q.2 + q.2 * q.1, q.2)) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (0 : Params)) := by
      have h0 : (crit 0 + 0 * (0 : ℝ), (0 : ℝ)) = (0 : Params) := by
        simp [hc.initial]
      exact h0 ▸ harg_c.tendsto
    filter_upwards [(continuous_snd.tendsto ((0 : ℝ), (0 : ℝ))).eventually hc.smooth,
      ht.eventually red.smoothModulus] with q hcq hmq
    exact (hmq.comp q (((hcq.comp q contDiffAt_snd).add (contDiffAt_snd.mul contDiffAt_fst)).prodMk
      contDiffAt_snd)).sub contDiffAt_const
  have hf_z : ∀ᶠ v : ℝ in 𝓝 0, f (v, 0) = 0 :=
    Eventually.of_forall fun v => by
      change modulusSq ret.K branch rate (crit 0 + 0 * v, 0) - 1 = 0
      rw [show (crit 0 + 0 * v, (0 : ℝ)) = (0 : Params) by simp [hc.initial], red.modZero, sub_self]
  obtain ⟨hm_sm, hm_fac, hm_0⟩ := smoothDiv hf_sm hf_z
  let mfun : ℝ × ℝ → ℝ := fun q => hadamardDiv f (q.2, q.1)
  have hmfun_sm : SmoothNear mfun (0, 0) :=
    SmoothNear.comp (fn := Prod.swap) (gn := hadamardDiv f) hm_sm
      (Eventually.of_forall fun q => contDiffAt_snd.prodMk contDiffAt_fst)
  have hmfun_z : ∀ᶠ ε : ℝ in 𝓝 0, mfun (ε, 0) = 0 := by
    have hcont : ContinuousAt (fun ε : ℝ => mfun (ε, 0)) 0 :=
      ContinuousAt.comp (g := mfun) (f := fun ε : ℝ => (ε, (0 : ℝ)))
        hmfun_sm.atBase.continuousAt (continuousAt_id.prodMk continuousAt_const)
    have ht_fac : Tendsto (fun ε : ℝ => ((0 : ℝ), ε)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have hz_ne : ∀ᶠ ε : ℝ in 𝓝 0, ε ≠ 0 → mfun (ε, 0) = 0 := by
      filter_upwards [ht_fac.eventually hm_fac, hc.near.eventually red.unitIff, hc.solves]
        with ε hfac hu hsol hε
      have h0 : f (0, ε) = 0 := by
        change modulusSq ret.K branch rate (crit ε + ε * 0, ε) - 1 = 0
        rw [mul_zero, add_zero]
        change modulusSq ret.K branch rate (curve crit ε) - 1 = 0
        rw [hu.mp hsol, sub_self]
      rw [h0] at hfac
      exact (mul_eq_zero.mp hfac.symm).resolve_left hε
    have hlim : Tendsto (fun ε : ℝ => mfun (ε, 0)) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_mem_nhdsWithin, hz_ne.filter_mono nhdsWithin_le_nhds] with ε hε h
        exact (h hε).symm)
    have heq_0 : mfun (0, 0) = 0 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim
    filter_upwards [hz_ne] with ε h
    by_cases hε : ε = 0
    · subst hε; exact heq_0
    · exact h hε
  obtain ⟨hH_sm', hH_fac', hH_0'⟩ := smoothDiv hmfun_sm hmfun_z
  let H : ℝ × ℝ → ℝ := fun q => hadamardDiv mfun (q.2, q.1)
  have hH_sm : SmoothNear H (0, 0) :=
    SmoothNear.comp (fn := Prod.swap) (gn := hadamardDiv mfun) hH_sm'
      (Eventually.of_forall fun q => contDiffAt_snd.prodMk contDiffAt_fst)
  have hH_0 : H (0, 0) = cf.rho := by
    have h1 : H (0, 0) = fderiv ℝ mfun (0, 0) (0, 1) := hH_0'.self_of_nhds
    have hm_val : ∀ᶠ v : ℝ in 𝓝 0, mfun (0, v) = fderiv ℝ (modulusSq ret.K branch rate) 0 (deriv crit 0 + v, 1) := by
      filter_upwards [hm_0,
        (continuous_id.prodMk continuous_const).tendsto (0 : ℝ) |>.eventually hf_sm] with v hv hfv
      change hadamardDiv f (v, 0) = _
      rw [hv]
      have hd_m : HasFDerivAt (modulusSq ret.K branch rate) (fderiv ℝ (modulusSq ret.K branch rate) 0)
          (crit 0 + 0 * v, (0 : ℝ)) := by
        rw [show (crit 0 + 0 * v, (0 : ℝ)) = (0 : Params) by simp [hc.initial]]
        exact (red.smoothModulus.atBase.differentiableAt (by simp)).hasFDerivAt
      have hd_c : HasDerivAt crit (deriv crit 0) 0 :=
        (hc.smooth.atBase.differentiableAt (by simp)).hasDerivAt
      have harg : HasDerivAt (fun ε : ℝ => (crit ε + ε * v, ε)) (deriv crit 0 + v, 1) 0 := by
        simpa using (hd_c.add ((hasDerivAt_id (0 : ℝ)).mul_const v)).prodMk (hasDerivAt_id (0 : ℝ))
      have hdf := ((HasFDerivAt.comp_hasDerivAt (l := modulusSq ret.K branch rate)
        (f := fun ε : ℝ => (crit ε + ε * v, ε)) (0 : ℝ) hd_m harg).sub_const 1).deriv
      have hdf' := (HasFDerivAt.comp_hasDerivAt (l := f)
        (f := fun ε : ℝ => (v, ε)) (0 : ℝ)
        (hfv.differentiableAt (by simp)).hasFDerivAt
        ((hasDerivAt_const (0 : ℝ) v).prodMk (hasDerivAt_id (0 : ℝ)))).deriv
      exact hdf'.symm.trans hdf
    have hmod_mu : fderiv ℝ (modulusSq ret.K branch rate) 0 (1, 0) = cf.rho := by
      have hd_m := (red.smoothModulus.atBase.differentiableAt (by simp)).hasFDerivAt
      have hd_log := (hd_m.log (by rw [red.modZero]; norm_num)).congr_of_eventuallyEq red.logEq
      rw [red.modZero, inv_one, one_smul] at hd_log
      rw [← red.logMu, partialMu, hd_log.fderiv]
    have h0_crit : fderiv ℝ (modulusSq ret.K branch rate) 0 (deriv crit 0, 1) = 0 := by
      have := hm_val.self_of_nhds
      rw [hmfun_z.self_of_nhds, add_zero] at this
      exact this.symm
    have hlin_mv : ∀ᶠ v : ℝ in 𝓝 0, mfun (0, v) = cf.rho * v := by
      filter_upwards [hm_val] with v hv
      rw [hv, show (deriv crit 0 + v, (1 : ℝ)) = (deriv crit 0, 1) + v • (1, 0) by ext <;> simp,
        map_add, map_smul, smul_eq_mul, h0_crit, zero_add, hmod_mu, mul_comm]
    have hd_rhs : HasDerivAt (fun v : ℝ => mfun (0, v)) cf.rho 0 :=
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul cf.rho : HasDerivAt (fun v : ℝ => cf.rho * v) cf.rho 0).congr_of_eventuallyEq hlin_mv
    have hd_lhs : HasDerivAt (fun v : ℝ => mfun (0, v)) (fderiv ℝ mfun (0, 0) (0, 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := mfun) (f := fun v : ℝ => ((0 : ℝ), v)) (0 : ℝ)
        (hmfun_sm.atBase.differentiableAt (by simp)).hasFDerivAt
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
    rw [h1, hd_lhs.unique hd_rhs]
  have hCstar_par : ∀ᶠ p : CPar in 𝓝 0, Cstar (0, p) = p.1 * H (p.1, p.2 ^ 2) := by
    have ht : Tendsto (fun p : CPar => (p.1, p.2 ^ 2)) (𝓝 0) (𝓝 (0, 0)) := by
      have hc' : Continuous (fun p : CPar => (p.1, p.2 ^ 2)) := by fun_prop
      simpa using hc'.tendsto 0
    have ht2 : Tendsto (fun p : CPar => (p.2 ^ 2, p.1)) (𝓝 0) (𝓝 (0, 0)) := by
      have hc' : Continuous (fun p : CPar => (p.2 ^ 2, p.1)) := by fun_prop
      simpa using hc'.tendsto 0
    have hprod_ev : ∀ᶠ p : CPar in 𝓝 0, p.2 ^ 2 * Cstar (0, p) = p.2 ^ 2 * (p.1 * H (p.1, p.2 ^ 2)) := by
      filter_upwards [hψ_z, nf.specMod, ht.eventually hm_fac, ht2.eventually hH_fac'] with p hψp hsm hf1 hf2
      rw [hCstar_def, hψp]
      have h1 := nf.normSqA ((0, 0), p)
      rw [h1] at hsm
      have h2 : f (p.1, p.2 ^ 2) = p.2 ^ 2 * nf.C1 ((0, 0), p) := by
        change modulusSq ret.K branch rate (scaledPar crit p.1 p.2) - 1 = _
        linarith
      rw [← h2, hf1, show hadamardDiv f (p.1, p.2 ^ 2) = mfun (p.2 ^ 2, p.1) from rfl, hf2]
      simp only [smul_eq_mul]; ring
    obtain ⟨r1, hr1, hb1⟩ := Metric.eventually_nhds_iff.mp hprod_ev
    obtain ⟨r2, hr2, hb2⟩ := Metric.eventually_nhds_iff.mp
      (((continuous_const.prodMk continuous_id).tendsto (0 : CPar)).eventually hCstar_cd)
    obtain ⟨r3, hr3, hb3⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hH_sm)
    let r := min r1 (min r2 r3)
    have hr : 0 < r := lt_min hr1 (lt_min hr2 hr3)
    filter_upwards [Metric.ball_mem_nhds (0 : CPar) hr] with p hp
    by_cases hδ : p.2 = 0
    · have hp_m : dist p 0 < r := Metric.mem_ball.mp hp
      have hp1 : |p.1| < r := by
        rw [Prod.dist_eq, max_lt_iff] at hp_m
        simpa [dist_zero_right, Real.norm_eq_abs] using hp_m.1
      have hne_eq : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ), Cstar (0, (p.1, δ)) = p.1 * H (p.1, δ ^ 2) := by
        filter_upwards [eventually_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr)] with δ hδ' hδr
        have hdm : dist (p.1, δ) (0 : CPar) < r1 := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [dist_zero_right, Real.norm_eq_abs] using hp1.trans_le (min_le_left _ _),
            by simpa [dist_zero_right] using (Metric.mem_ball.mp hδr).trans_le (min_le_left _ _)⟩
        exact mul_left_cancel₀ (pow_ne_zero 2 hδ') (hb1 hdm)
      have hcL : ContinuousAt (fun δ : ℝ => Cstar (0, (p.1, δ))) 0 :=
        ContinuousAt.comp (g := Cstar) (f := fun δ : ℝ => ((0 : ℝ), (p.1, δ)))
          ((hb2 (by rw [Prod.dist_eq, max_lt_iff] at hp_m ⊢
                    exact ⟨hp_m.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
                      by simp [hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))]⟩)).continuousAt)
          (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
      have hb3' : ContDiffAt ℝ ∞ H (p.1, (0 : ℝ) ^ 2) := by
        rw [← hδ]
        exact hb3 (by
          rw [Prod.dist_eq, max_lt_iff] at hp_m ⊢
          exact ⟨hp_m.1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
            by simpa [dist_zero_right, hδ] using hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)
      have hcR : ContinuousAt (fun δ : ℝ => p.1 * H (p.1, δ ^ 2)) 0 :=
        continuousAt_const.mul (ContinuousAt.comp (g := H) (f := fun δ : ℝ => (p.1, δ ^ 2))
          hb3'.continuousAt (continuousAt_const.prodMk (continuousAt_id.pow 2)))
      have heq0 := tendsto_nhds_unique (hcL.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcR.tendsto.mono_left nhdsWithin_le_nhds).congr' (hne_eq.mono fun _ h => h.symm))
      rwa [show p = (p.1, 0) by ext <;> [rfl; exact hδ]]
    · exact mul_left_cancel₀ (pow_ne_zero 2 hδ) (hb1 ((Metric.mem_ball.mp hp).trans_le (min_le_left _ _)))
  exact ⟨H, hH_sm, hCstar_par, hH_0⟩

/-- Step 2 of §5.4: construct `X₁` and smooth scaling factor `κ` with `κ(0) = 1`. -/
private lemma lyapunov_kappa {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (ha : 0 < cf.a) (nf : NormalFormData hyp ret red hc) :
    let X1 : CState × ℝ → ℝ := fun q => (fromW cf.a (nf.fromNF (q.1, (0, q.2))).1).1
    let κ : ℝ → ℂ := fun δ => (1 / 2 : ℂ) *
      ((fderiv ℝ (fun u : CState => X1 (u, δ)) 0 (1, 0) : ℂ) -
       Complex.I * (fderiv ℝ (fun u : CState => X1 (u, δ)) 0 (Complex.I, 0) : ℂ))
    SmoothNear X1 (0, 0) ∧ SmoothNear κ 0 ∧ κ 0 = 1 := by
  let X1 : CState × ℝ → ℝ := fun q => (fromW cf.a (nf.fromNF (q.1, (0, q.2))).1).1
  have hX1_sm : SmoothNear X1 (0, 0) := by
    have ht : Tendsto (fun q : CState × ℝ => (q.1, ((0 : ℝ), q.2))) (𝓝 (0, 0)) (𝓝 (0, 0)) :=
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).tendsto _
    have hfw_t : Tendsto (fun q : CState × ℝ => (nf.fromNF (q.1, (0, q.2))).1) (𝓝 (0, 0)) (𝓝 0) := by
      have h1 := nf.smoothFrom.atBase.continuousAt.fst.tendsto.comp ht
      have h0 : (nf.fromNF ((0 : CState), (0 : CPar))).1 = 0 := by
        rw [(nf.fixesZero.self_of_nhds).2.1]; rfl
      rw [show (nf.fromNF (0, 0)).1 = 0 from h0] at h1
      exact h1
    filter_upwards [ht.eventually nf.smoothFrom, hfw_t.eventually (fromW_smooth ha)] with q hfn hfw
    exact (hfw.comp q ((hfn.comp q (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).fst)).fst
  let κ : ℝ → ℂ := fun δ => (1 / 2 : ℂ) *
    ((fderiv ℝ (fun u : CState => X1 (u, δ)) 0 (1, 0) : ℂ) -
     Complex.I * (fderiv ℝ (fun u : CState => X1 (u, δ)) 0 (Complex.I, 0) : ℂ))
  have hκ_sm : SmoothNear κ 0 := by
    have ht : Tendsto (fun δ : ℝ => ((0 : CState), δ)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have hfd_sm : SmoothNear (fun δ : ℝ => fderiv ℝ X1 ((0 : CState), δ)) 0 :=
      (hX1_sm.derivative).comp (Eventually.of_forall fun _ => contDiffAt_const.prodMk contDiffAt_id)
    have hκ_eq : ∀ᶠ δ : ℝ in 𝓝 0, κ δ = (1 / 2 : ℂ) *
        ((fderiv ℝ X1 ((0 : CState), δ) ((1, 0), 0) : ℂ) -
         Complex.I * (fderiv ℝ X1 ((0 : CState), δ) ((Complex.I, 0), 0) : ℂ)) := by
      filter_upwards [ht.eventually hX1_sm] with δ hδ
      have hcomp : ∀ v : CState, fderiv ℝ (fun u : CState => X1 (u, δ)) 0 v =
          fderiv ℝ X1 ((0 : CState), δ) (v, 0) := fun v => by
        have h := HasFDerivAt.comp (g := X1) (f := fun x : CState => (x, δ)) (0 : CState)
          (hδ.differentiableAt (by simp)).hasFDerivAt
          ((hasFDerivAt_id (0 : CState)).prodMk (hasFDerivAt_const δ (0 : CState)))
        exact DFunLike.congr_fun h.fderiv v
      simp only [κ, hcomp]
    filter_upwards [hfd_sm, hκ_eq.eventually_nhds] with δ hfd heq
    have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => (fderiv ℝ X1 ((0 : CState), t) ((1, 0), 0) : ℂ)) δ :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp δ (hfd.clm_apply contDiffAt_const)
    have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => (fderiv ℝ X1 ((0 : CState), t) ((Complex.I, 0), 0) : ℂ)) δ :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp δ (hfd.clm_apply contDiffAt_const)
    exact (contDiffAt_const.mul (h1.sub (contDiffAt_const.mul h2))).congr_of_eventuallyEq heq
  have hκ_0 : κ 0 = 1 := by
    have hev : (fun u : CState => X1 (u, 0)) =ᶠ[𝓝 (0 : CState)] fun u => (fromW cf.a u.1).1 := by
      have ht : Tendsto (fun u : CState => (u, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_id.prodMk continuous_const).tendsto 0
      exact (ht.eventually nf.deltaZero).mono fun u hu => by simp [X1, hu.2.1]
    have hd : HasFDerivAt (fun u : CState => (fromW cf.a u.1).1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((fderiv ℝ (fromW cf.a) 0).comp (ContinuousLinearMap.fst ℝ ℂ ℝ))) 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0
        (HasFDerivAt.comp (g := fromW cf.a) (f := fun u : CState => u.1) 0
          ((fromW_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
          (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt)
    have hfd_eq := (hd.congr_of_eventuallyEq hev).fderiv
    simp only [κ, hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', fromW_fderiv_zero ha]
    norm_num
  exact ⟨hX1_sm, hκ_sm, hκ_0⟩

private lemma div_sq_half_cancel (a b c : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
    b ^ 2 / 2 * a / (b ^ 2 * c) = a / (2 * c) := by
  field_simp [hb, hc]

/-- Conjugacy remainder bound `F(Φ_δ(z)) - Φ_δ(λ z + c₃ z |z|²) = O(|z|⁴)` for fixed `δ ≠ 0`. -/
private lemma lyapunov_exactAtDelta_conj {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (nf : NormalFormData hyp ret red hc)
    {ψ : ℝ × CPar → ℝ} {δ k_δ C0 : ℝ} {κδ : ℂ}
    (hδ : δ ≠ 0) (hκne : κδ ≠ 0)
    (hlam_norm : ‖nf.A ((0, 0), (0, δ))‖ = 1)
    (hQp : ContDiffAt ℝ ∞ nf.Q (0, (0, δ)))
    (hSp : ContDiffAt ℝ ∞ nf.toSect (0, (0, δ)))
    (htc : ∀ᶠ x in 𝓝 ((0 : CState), ((0 : ℝ), δ)), x.2.2 ≠ 0 →
      nf.toSect (nf.Q x, x.2) = step ret.K (scaledPar crit x.2.1 x.2.2) (nf.toSect x))
    (hnf : ∀ᶠ x in 𝓝 ((0 : CState), ((0 : ℝ), δ)),
      nf.Q x = (x.1.1 * nf.A ((‖x.1.1‖ ^ 2, x.1.2), x.2),
        x.1.2 + x.2.2 ^ 2 * nf.B1 ((‖x.1.1‖ ^ 2, x.1.2), x.2)) + x.2.2 ^ 6 • nf.rem x)
    (hfz1 : nf.Q (0, (0, δ)) = 0)
    (hfz4 : nf.B1 ((0, 0), (0, δ)) = 0)
    (hψz : ψ (0, (0, δ)) = 0)
    (hψc : ContDiffAt ℝ 6 ψ (0, (0, δ)))
    (hAc : ContDiffAt ℝ 6 nf.A ((0, 0), (0, δ)))
    (hBc : ContDiffAt ℝ 6 nf.B1 ((0, 0), (0, δ)))
    (hrem0 : ∀ᶠ x in 𝓝 ((0 : CState), ((0 : ℝ), δ)), ‖nf.rem x‖ ≤ C0 * ‖x.1‖ ^ 10)
    (hk_def : k_δ = deriv (fun I : ℝ => ψ (I, (0, δ))) 0)
    (hB_k : fderiv ℝ nf.B1 ((0, 0), (0, δ)) ((1, 0), 0) +
      k_δ * fderiv ℝ nf.B1 ((0, 0), (0, δ)) ((0, 1), 0) = 0) :
    let p : CPar := (0, δ)
    let F : Sect → Sect := step ret.K (curve crit (δ ^ 2))
    let lam : ℂ := nf.A ((0, 0), p)
    let sc : ℂ → ℂ := fun z => z / ((δ : ℂ) * κδ)
    let Φ_δ : ℂ → Sect := fun z => nf.toSect ((sc z, k_δ * ‖sc z‖ ^ 2), p)
    let c_tilde : ℂ := deriv (fun I : ℝ => nf.A ((I, ψ (I, p)), p)) 0
    let c3 : ℂ := c_tilde / ((δ : ℂ) ^ 2 * ((‖κδ‖ ^ 2 : ℝ) : ℂ))
    (fun z : ℂ => F (Φ_δ z) - Φ_δ (lam * z + c3 * z * (‖z‖ ^ 2 : ℝ))) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 := by
  let p : CPar := (0, δ)
  let par : Params := curve crit (δ ^ 2)
  have hpar_eq : scaledPar crit 0 δ = par := by simp [scaledPar, par, curve]
  let F : Sect → Sect := step ret.K par
  let lam : ℂ := nf.A ((0, 0), p)
  let sc : ℂ → ℂ := fun z => z / ((δ : ℂ) * κδ)
  let Φ_δ : ℂ → Sect := fun z => nf.toSect ((sc z, k_δ * ‖sc z‖ ^ 2), p)
  let gA : ℝ → ℂ := fun I => nf.A ((I, ψ (I, p)), p)
  let c_tilde : ℂ := deriv gA 0
  let c3 : ℂ := c_tilde / ((δ : ℂ) ^ 2 * ((‖κδ‖ ^ 2 : ℝ) : ℂ))
  have hgA_cd : ContDiffAt ℝ 2 gA 0 := by
    have hAc2 : ContDiffAt ℝ 2 nf.A ((0, ψ (0, p)), p) := by rw [hψz]; exact hAc.of_le (by norm_num)
    exact ContDiffAt.comp (g := nf.A) (f := fun I : ℝ => ((I, ψ (I, p)), p)) (0 : ℝ) hAc2
      ((contDiffAt_id.prodMk
        ((hψc.of_le (by norm_num : (2 : ℕ∞ω) ≤ 6)).comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const))).prodMk contDiffAt_const)
  have hgA_0 : gA 0 = lam := by dsimp only [gA, lam]; rw [hψz]
  let g_sc : ℂ → CState := fun z => (sc z, k_δ * ‖sc z‖ ^ 2)
  let g_sc' : ℂ → CState := fun z => (sc (lam * z + c3 * z * (‖z‖ ^ 2 : ℝ)), k_δ * ‖sc (lam * z + c3 * z * (‖z‖ ^ 2 : ℝ))‖ ^ 2)
  have hsc_c3 : ∀ z : ℂ, sc (lam * z + c3 * z * (‖z‖ ^ 2 : ℝ)) = lam * sc z + c_tilde * sc z * (‖sc z‖ ^ 2 : ℝ) := fun z => by
    have hnm : ‖sc z‖ ^ 2 = ‖z‖ ^ 2 / (δ ^ 2 * ‖κδ‖ ^ 2) := by
      dsimp only [sc]; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow, sq_abs]
    dsimp only [sc, c3]; rw [hnm]; push_cast
    have h1 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ
    have h3 : (‖κδ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hκne)
    field_simp [h1, hκne, h3]
  have hgsc_t : Tendsto g_sc (𝓝 0) (𝓝 0) := by
    have : Continuous g_sc := by unfold g_sc sc; fun_prop
    have h0 : g_sc 0 = (0 : CState) := by simp [g_sc, sc]
    exact h0 ▸ this.tendsto 0
  have hgsc'_t : Tendsto g_sc' (𝓝 0) (𝓝 0) := by
    have : Continuous g_sc' := by unfold g_sc' sc; fun_prop
    have h0 : g_sc' 0 = (0 : CState) := by simp [g_sc', sc]
    exact h0 ▸ this.tendsto 0
  have hsc_O : sc =O[𝓝 (0 : ℂ)] fun z => ‖z‖ :=
    IsBigO.of_bound ‖((δ : ℂ) * κδ)⁻¹‖ (Eventually.of_forall fun z => by
      simp only [sc, div_eq_mul_inv, norm_mul, norm_norm]; linarith)
  have hgsc_O : g_sc =O[𝓝 (0 : ℂ)] fun z => ‖z‖ := by
    have h2 : (fun z : ℂ => k_δ * ‖sc z‖ ^ 2) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ := by
      have hs := (hsc_O.norm_left.mul hsc_O.norm_left).const_mul_left k_δ
      have hsq : (fun z : ℂ => ‖z‖ * ‖z‖) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ :=
        IsBigO.of_bound 1 (by
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
          have h1 : ‖z‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
          simp only [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg z)), norm_norm]
          nlinarith [norm_nonneg z])
      exact (hs.trans hsq).congr (fun z => by simp [pow_two]) (fun _ => rfl)
    obtain ⟨C1, hC1⟩ := hsc_O.bound
    obtain ⟨C2, hC2⟩ := h2.bound
    refine IsBigO.of_bound (max C1 C2) ?_
    filter_upwards [hC1, hC2] with z hz1 hz2
    change max ‖sc z‖ ‖k_δ * ‖sc z‖ ^ 2‖ ≤ max C1 C2 * ‖‖z‖‖
    exact max_le (hz1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (hz2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hI_O : (fun z : ℂ => ‖sc z‖ ^ 2) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 2 :=
    hsc_O.norm_left.pow 2
  have hI_t : Tendsto (fun z : ℂ => ‖sc z‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun z : ℂ => ‖sc z‖ ^ 2) := by unfold sc; fun_prop
    simpa [sc] using this.tendsto 0
  have hψ_err : (fun z : ℂ => k_δ * ‖sc z‖ ^ 2 - ψ (‖sc z‖ ^ 2, p)) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 := by
    have hcd : ContDiffAt ℝ 2 (fun I : ℝ => ψ (I, p)) 0 :=
      (hψc.of_le (by norm_num)).comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const)
    have hq := (contDiffAt_quad_taylor hcd).comp_tendsto hI_t
    refine hq.neg_left.congr (fun z => by simp [show ψ (0, p) = 0 from hψz, hk_def, smul_eq_mul]; ring) (fun _ => by ring) |>.trans
      ((hI_O.pow 2).congr (fun z => by simp [pow_two]) (fun _ => by ring))
  have hrem_O : (fun z : ℂ => δ ^ 6 • nf.rem (g_sc z, p)) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 := by
    have ht : Tendsto (fun z : ℂ => (g_sc z, p)) (𝓝 0) (𝓝 (0, p)) := hgsc_t.prodMk_nhds tendsto_const_nhds
    have h10 : (fun z : ℂ => nf.rem (g_sc z, p)) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 10 :=
      (IsBigO.of_bound C0 (f := fun z : ℂ => nf.rem (g_sc z, p)) (g := fun z : ℂ => ‖g_sc z‖ ^ 10)
        ((ht.eventually hrem0).mono fun z hz => by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 10)]; exact hz)).trans (hgsc_O.norm_left.pow 10)
    have h10_4 : (fun z : ℂ => ‖z‖ ^ 10) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 :=
      IsBigO.of_bound 1 (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
        have h1 : ‖z‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
        rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_of_le_one (norm_nonneg z) h1 (by omega))
    exact (h10.trans h10_4).const_smul_left (δ ^ 6)
  have hfst_O : (fun z : ℂ => sc z * (nf.A ((‖sc z‖ ^ 2, k_δ * ‖sc z‖ ^ 2), p) -
      (lam + c_tilde * (‖sc z‖ ^ 2 : ℝ)))) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 := by
    have hA_tay : (fun z : ℂ => gA (‖sc z‖ ^ 2) - (lam + c_tilde * (‖sc z‖ ^ 2 : ℝ))) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 :=
      ((contDiffAt_quad_taylor hgA_cd).comp_tendsto hI_t).congr
        (fun z => by simp [hgA_0, c_tilde, Complex.real_smul]; ring) (fun _ => rfl)
        |>.trans ((hI_O.pow 2).congr (fun _ => rfl) (fun _ => by ring))
    have hA_lip : (fun z : ℂ => nf.A ((‖sc z‖ ^ 2, k_δ * ‖sc z‖ ^ 2), p) - gA (‖sc z‖ ^ 2))
        =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 := by
      have hlip : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
          ‖nf.A ((q.1, q.2), p) - nf.A ((q.1, ψ (q.1, p)), p)‖ ≤
            (‖fderiv ℝ nf.A ((0, 0), p)‖ + 1) * |q.2 - ψ (q.1, p)| := by
        have hfd_c : ContinuousAt (fun x : (ℝ × ℝ) × CPar => fderiv ℝ nf.A x) ((0, 0), p) :=
          (hAc.fderiv_right (m := 1) (by norm_num)).continuousAt
        obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.mp
          ((hAc.eventually (by norm_num)).and
            (hfd_c.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ nf.A ((0, 0), p)‖))))
        have hψc0 : ContinuousAt (fun I : ℝ => ψ (I, p)) 0 :=
          ContinuousAt.comp (g := ψ) (f := fun I : ℝ => (I, p)) hψc.continuousAt
            (continuousAt_id.prodMk continuousAt_const)
        have hψ_ball : ∀ᶠ I : ℝ in 𝓝 0, ψ (I, p) ∈ Metric.ball (0 : ℝ) r :=
          hψc0.eventually (show Metric.ball (0 : ℝ) r ∈ 𝓝 ((fun I : ℝ => ψ (I, p)) 0) by
            dsimp only; rw [show ψ (0, p) = 0 from hψz]; exact Metric.ball_mem_nhds (0 : ℝ) hr)
        filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) hr,
          (continuous_fst.tendsto (0, 0)).eventually hψ_ball]
          with q hqr hψr
        have hqm := Metric.mem_ball.mp hqr
        rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff] at hqm
        have hψm : |ψ (q.1, p)| < r := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hψr
        have hseg : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
            dist ((q.1, ψ (q.1, p) + s * (q.2 - ψ (q.1, p))), p) ((0, 0), p) < r := fun s hs => by
          rw [Set.uIcc_of_le zero_le_one] at hs
          rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_lt_iff, max_lt_iff]
          refine ⟨⟨by simpa [dist_zero_right] using hqm.1, ?_⟩, hr⟩
          rw [dist_zero_right, Real.norm_eq_abs]
          have hconv : |ψ (q.1, p) + s * (q.2 - ψ (q.1, p))| ≤ max |ψ (q.1, p)| |q.2| := by
            rw [show ψ (q.1, p) + s * (q.2 - ψ (q.1, p)) = (1 - s) * ψ (q.1, p) + s * q.2 by ring]
            calc |(1 - s) * ψ (q.1, p) + s * q.2|
                ≤ (1 - s) * |ψ (q.1, p)| + s * |q.2| := by
                  refine (abs_add_le _ _).trans ?_
                  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
              _ ≤ (1 - s) * max |ψ (q.1, p)| |q.2| + s * max |ψ (q.1, p)| |q.2| :=
                  add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [hs.2]))
                    (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1)
              _ = max |ψ (q.1, p)| |q.2| := by ring
          exact hconv.trans_lt (max_lt hψm (by simpa [Real.norm_eq_abs] using hqm.2))
        have hd_s : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun τ : ℝ => nf.A ((q.1, ψ (q.1, p) + τ * (q.2 - ψ (q.1, p))), p))
              (fderiv ℝ nf.A ((q.1, ψ (q.1, p) + s * (q.2 - ψ (q.1, p))), p) ((0, q.2 - ψ (q.1, p)), 0)) s :=
          fun s hs => HasFDerivAt.comp_hasDerivAt (l := nf.A) s
            ((hrb (hseg s hs)).1.differentiableAt (by norm_num)).hasFDerivAt
            (((hasDerivAt_const s q.1).prodMk
              (((hasDerivAt_id s).mul_const (q.2 - ψ (q.1, p))).const_add (ψ (q.1, p)))).prodMk
              (hasDerivAt_const s p) |>.congr_deriv (by simp))
        have hc_s : ContinuousOn (fun s : ℝ =>
            fderiv ℝ nf.A ((q.1, ψ (q.1, p) + s * (q.2 - ψ (q.1, p))), p) ((0, q.2 - ψ (q.1, p)), 0)) (Set.uIcc 0 1) := by
          intro s hs
          have hfc := ((hrb (hseg s hs)).1.fderiv_right (m := 1) (by norm_num)).continuousAt
          exact ((ContinuousAt.comp (g := fderiv ℝ nf.A)
            (f := fun τ : ℝ => ((q.1, ψ (q.1, p) + τ * (q.2 - ψ (q.1, p))), p)) hfc (by fun_prop)).clm_apply
            continuousAt_const).continuousWithinAt
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_s hc_s.intervalIntegrable
        rw [show nf.A ((q.1, q.2), p) - nf.A ((q.1, ψ (q.1, p)), p) = ∫ s in (0 : ℝ)..1, _ by simpa using hftc.symm]
        have hbd_s : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
            ‖fderiv ℝ nf.A ((q.1, ψ (q.1, p) + s * (q.2 - ψ (q.1, p))), p) ((0, q.2 - ψ (q.1, p)), 0)‖ ≤
              (‖fderiv ℝ nf.A ((0, 0), p)‖ + 1) * |q.2 - ψ (q.1, p)| := fun s hs => by
          calc _ ≤ ‖fderiv ℝ nf.A _‖ * ‖(((0 : ℝ), q.2 - ψ (q.1, p)), (0 : CPar))‖ := (fderiv ℝ nf.A _).le_opNorm _
            _ ≤ (‖fderiv ℝ nf.A ((0, 0), p)‖ + 1) * |q.2 - ψ (q.1, p)| := by
                have hn : ‖(((0 : ℝ), q.2 - ψ (q.1, p)), (0 : CPar))‖ = |q.2 - ψ (q.1, p)| := by
                  simp [Prod.norm_def, Real.norm_eq_abs]
                rw [hn]; gcongr; exact (hrb (hseg s (Set.uIoc_subset_uIcc hs))).2.le
        simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hbd_s
      have ht2 : Tendsto (fun z : ℂ => (‖sc z‖ ^ 2, k_δ * ‖sc z‖ ^ 2)) (𝓝 0) (𝓝 (0, 0)) := by
        have : Continuous (fun z : ℂ => (‖sc z‖ ^ 2, k_δ * ‖sc z‖ ^ 2)) := by unfold sc; fun_prop
        simpa [sc] using this.tendsto 0
      have hbo : IsBigO (𝓝 0) (fun z : ℂ => nf.A ((‖sc z‖ ^ 2, k_δ * ‖sc z‖ ^ 2), p) - gA (‖sc z‖ ^ 2))
          (fun z => k_δ * ‖sc z‖ ^ 2 - ψ (‖sc z‖ ^ 2, p)) :=
        IsBigO.of_bound (‖fderiv ℝ nf.A ((0, 0), p)‖ + 1) ((ht2.eventually hlip).mono fun z hz => by
          rw [Real.norm_eq_abs]; exact hz)
      exact hbo.trans hψ_err
    have h3_4 : (fun z : ℂ => ‖z‖ * ‖z‖ ^ 4) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 :=
      IsBigO.of_bound 1 (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
        have h1 : ‖z‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
        rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        nlinarith [pow_nonneg (norm_nonneg z) 4])
    exact ((hsc_O.mul (hA_lip.add hA_tay)).trans h3_4).congr (fun z => by ring) (fun _ => rfl)
  have hsnd_O : (fun z : ℂ =>
      (k_δ * ‖sc z‖ ^ 2 + δ ^ 2 * nf.B1 ((‖sc z‖ ^ 2, k_δ * ‖sc z‖ ^ 2), p)) -
        k_δ * ‖lam * sc z + c_tilde * sc z * (‖sc z‖ ^ 2 : ℝ)‖ ^ 2) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 := by
    have hB1_O : (fun z : ℂ => nf.B1 ((‖sc z‖ ^ 2, k_δ * ‖sc z‖ ^ 2), p)) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 := by
      let b : ℝ → ℝ := fun I => nf.B1 ((I, k_δ * I), p)
      have hBc2 : ContDiffAt ℝ 2 nf.B1 ((0, k_δ * 0), p) := by
        simpa only [mul_zero] using hBc.of_le (by norm_num : (2 : ℕ∞ω) ≤ 6)
      have hb_cd : ContDiffAt ℝ 2 b 0 :=
        ContDiffAt.comp (g := nf.B1) (f := fun I : ℝ => ((I, k_δ * I), p)) (0 : ℝ) hBc2
          ((contDiffAt_id.prodMk (contDiffAt_const.mul contDiffAt_id)).prodMk contDiffAt_const)
      have hb0 : b 0 = 0 := by dsimp only [b]; rw [mul_zero]; exact hfz4
      have hbd0 : deriv b 0 = 0 := by
        have hd := HasFDerivAt.comp_hasDerivAt (l := nf.B1)
          (f := fun I : ℝ => ((I, k_δ * I), p)) (0 : ℝ)
          (by simpa only [mul_zero] using (hBc.differentiableAt (by norm_num)).hasFDerivAt :
            HasFDerivAt nf.B1 (fderiv ℝ nf.B1 ((0, 0), p)) ((0, k_δ * 0), p))
          (((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_id (0 : ℝ)).const_mul k_δ)).prodMk (hasDerivAt_const (0 : ℝ) p))
        have hsp : (((1 : ℝ), k_δ), (0 : CPar)) = ((1, 0), 0) + k_δ • ((0, 1), 0) := by ext <;> simp
        have h1 : deriv b 0 = fderiv ℝ nf.B1 ((0, 0), p) ((1, k_δ * 1), 0) := hd.deriv
        rw [mul_one, hsp, map_add, map_smul, smul_eq_mul] at h1
        exact h1.trans hB_k
      exact ((contDiffAt_quad_taylor hb_cd).comp_tendsto hI_t).congr
        (fun z => by simp [b, hb0, hbd0]) (fun _ => rfl)
        |>.trans ((hI_O.pow 2).congr (fun _ => rfl) (fun _ => by ring))
    have hnm_O : (fun z : ℂ => ‖lam * sc z + c_tilde * sc z * (‖sc z‖ ^ 2 : ℝ)‖ ^ 2 - ‖sc z‖ ^ 2)
        =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 := by
      have heq : ∀ z : ℂ, ‖lam * sc z + c_tilde * sc z * (‖sc z‖ ^ 2 : ℝ)‖ ^ 2 - ‖sc z‖ ^ 2 =
          ‖sc z‖ ^ 4 * (2 * (conj lam * c_tilde).re + ‖c_tilde‖ ^ 2 * ‖sc z‖ ^ 2) := fun z => by
        have hfac : lam * sc z + c_tilde * sc z * (‖sc z‖ ^ 2 : ℝ) = sc z * (lam + c_tilde * (‖sc z‖ ^ 2 : ℝ)) := by ring
        rw [hfac, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq (lam + _),
          Complex.normSq_add, Complex.normSq_eq_norm_sq lam, hlam_norm, one_pow,
          Complex.normSq_mul, Complex.normSq_eq_norm_sq c_tilde,
          show Complex.normSq ((‖sc z‖ ^ 2 : ℝ) : ℂ) = ‖sc z‖ ^ 4 by rw [Complex.normSq_ofReal]; ring]
        have hcross : (lam * conj (c_tilde * (‖sc z‖ ^ 2 : ℝ))).re = (conj lam * c_tilde).re * ‖sc z‖ ^ 2 := by
          rw [map_mul, Complex.conj_ofReal, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero, ← Complex.conj_re, map_mul, Complex.conj_conj]
        rw [hcross]; ring
      have hbd_f : (fun z : ℂ => 2 * (conj lam * c_tilde).re + ‖c_tilde‖ ^ 2 * ‖sc z‖ ^ 2)
          =O[𝓝 (0 : ℂ)] fun _ => (1 : ℝ) := by
        have hc' : Continuous (fun z : ℂ => 2 * (conj lam * c_tilde).re + ‖c_tilde‖ ^ 2 * ‖sc z‖ ^ 2) := by
          unfold sc; fun_prop
        exact (hc'.tendsto 0).isBigO_one ℝ
      exact ((hI_O.pow 2).mul hbd_f).congr (fun z => by rw [heq z]; ring) (fun _ => by ring)
    exact ((hB1_O.const_mul_left (δ ^ 2)).sub (hnm_O.const_mul_left k_δ)).congr (fun z => by ring) (fun _ => rfl)
  have hQ_O : (fun z : ℂ => nf.Q (g_sc z, p) - g_sc' z) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 := by
    have hpair_O : (fun z : ℂ =>
        (sc z * (nf.A ((‖sc z‖ ^ 2, k_δ * ‖sc z‖ ^ 2), p) - (lam + c_tilde * (‖sc z‖ ^ 2 : ℝ))),
         (k_δ * ‖sc z‖ ^ 2 + δ ^ 2 * nf.B1 ((‖sc z‖ ^ 2, k_δ * ‖sc z‖ ^ 2), p)) -
           k_δ * ‖lam * sc z + c_tilde * sc z * (‖sc z‖ ^ 2 : ℝ)‖ ^ 2)) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 := by
      obtain ⟨C1, hC1⟩ := hfst_O.bound
      obtain ⟨C2, hC2⟩ := hsnd_O.bound
      refine IsBigO.of_bound (max C1 C2) ?_
      filter_upwards [hC1, hC2] with z hz1 hz2
      change max ‖_‖ ‖_‖ ≤ max C1 C2 * ‖‖z‖ ^ 4‖
      exact max_le (hz1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        (hz2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    refine (hpair_O.add hrem_O).congr' ?_ (Eventually.of_forall fun _ => rfl)
    have ht : Tendsto (fun z : ℂ => (g_sc z, p)) (𝓝 0) (𝓝 (0, p)) := hgsc_t.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hnf] with z hnz
    rw [hnz]; simp only [g_sc, g_sc', hsc_c3]
    apply Prod.ext
    · simp [Prod.fst_add, Prod.fst_sub, Prod.smul_fst]; ring
    · simp [Prod.snd_add, Prod.snd_sub, Prod.smul_snd]; ring
  have hlip_S : ∀ᶠ w : CState × CState in 𝓝 (0, 0),
      ‖nf.toSect (w.1, p) - nf.toSect (w.2, p)‖ ≤
        (‖fderiv ℝ (fun u : CState => nf.toSect (u, p)) 0‖ + 1) * ‖w.1 - w.2‖ := by
    have hS1 : ContDiffAt ℝ 2 (fun u : CState => nf.toSect (u, p)) 0 :=
      (hSp.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp (0 : CState) (contDiffAt_id.prodMk contDiffAt_const)
    have hfd_c : ContinuousAt (fderiv ℝ (fun u : CState => nf.toSect (u, p))) 0 :=
      (hS1.fderiv_right (m := 1) (by norm_num)).continuousAt
    obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.mp
      ((hS1.eventually (by norm_num)).and
        (hfd_c.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ (fun u : CState => nf.toSect (u, p)) 0‖))))
    filter_upwards [Metric.ball_mem_nhds ((0 : CState), (0 : CState)) hr] with w hw
    have hwm := Metric.mem_ball.mp hw
    rw [Prod.dist_eq, max_lt_iff] at hwm
    have hseg : ∀ s ∈ Set.uIcc (0 : ℝ) 1, dist (w.2 + s • (w.1 - w.2)) 0 < r := fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [dist_zero_right, show w.2 + s • (w.1 - w.2) = (1 - s) • w.2 + s • w.1 by
        rw [sub_smul, one_smul, smul_sub]; abel]
      have h1 : ‖w.1‖ < r := by simpa [dist_zero_right] using hwm.1
      have h2 : ‖w.2‖ < r := by simpa [dist_zero_right] using hwm.2
      calc ‖(1 - s) • w.2 + s • w.1‖ ≤ (1 - s) * ‖w.2‖ + s * ‖w.1‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1]
        _ < (1 - s) * r + s * r := by
            by_cases hs0 : s = 0
            · subst hs0; simpa using h2
            · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h2.le (by linarith [hs.2]))
                (mul_lt_mul_of_pos_left h1 (lt_of_le_of_ne hs.1 (Ne.symm hs0)))
        _ = r := by ring
    have hd_s : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => nf.toSect (w.2 + τ • (w.1 - w.2), p))
          (fderiv ℝ (fun u => nf.toSect (u, p)) (w.2 + s • (w.1 - w.2)) (w.1 - w.2)) s := fun s hs =>
      HasFDerivAt.comp_hasDerivAt (l := fun u : CState => nf.toSect (u, p)) s
        ((hrb (hseg s hs)).1.differentiableAt (by norm_num)).hasFDerivAt
        (((hasDerivAt_id s).smul_const (w.1 - w.2)).const_add w.2 |>.congr_deriv (one_smul _ _))
    have hc_s : ContinuousOn (fun s : ℝ =>
        fderiv ℝ (fun u => nf.toSect (u, p)) (w.2 + s • (w.1 - w.2)) (w.1 - w.2)) (Set.uIcc 0 1) := by
      intro s hs
      have hfc := ((hrb (hseg s hs)).1.fderiv_right (m := 1) (by norm_num)).continuousAt
      exact ((ContinuousAt.comp (g := fderiv ℝ (fun u => nf.toSect (u, p)))
        (f := fun τ : ℝ => w.2 + τ • (w.1 - w.2)) hfc (by fun_prop)).clm_apply continuousAt_const).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_s hc_s.intervalIntegrable
    rw [show nf.toSect (w.1, p) - nf.toSect (w.2, p) =
        ∫ s in (0 : ℝ)..1, fderiv ℝ (fun u => nf.toSect (u, p)) (w.2 + s • (w.1 - w.2)) (w.1 - w.2) by
      simpa only [one_smul, zero_smul, add_zero, add_sub_cancel] using hftc.symm]
    have hbd_s : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖fderiv ℝ (fun u => nf.toSect (u, p)) (w.2 + s • (w.1 - w.2)) (w.1 - w.2)‖ ≤
          (‖fderiv ℝ (fun u : CState => nf.toSect (u, p)) 0‖ + 1) * ‖w.1 - w.2‖ :=
      fun s hs => calc _ ≤ ‖fderiv ℝ (fun u => nf.toSect (u, p)) _‖ * ‖w.1 - w.2‖ := (fderiv ℝ _ _).le_opNorm _
        _ ≤ (‖fderiv ℝ (fun u : CState => nf.toSect (u, p)) 0‖ + 1) * ‖w.1 - w.2‖ := by
            gcongr; exact (hrb (hseg s (Set.uIoc_subset_uIcc hs))).2.le
    simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hbd_s
  have hQ_to : ∀ᶠ z : ℂ in 𝓝 0, F (Φ_δ z) = nf.toSect (nf.Q (g_sc z, p), p) :=
    ((hgsc_t.prodMk_nhds tendsto_const_nhds).eventually htc).mono fun z hz => by
      dsimp only [F, Φ_δ]; rw [hz hδ, hpar_eq]
  have hQt : Tendsto (fun z : ℂ => nf.Q (g_sc z, p)) (𝓝 0) (𝓝 0) := by
    have hc' : Tendsto (fun z : ℂ => nf.Q (g_sc z, p)) (𝓝 0) (𝓝 (nf.Q (0, p))) :=
      (hQp.comp (0 : CState) (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.tendsto.comp hgsc_t
    exact hfz1 ▸ hc'
  exact ((IsBigO.of_bound (‖fderiv ℝ (fun u : CState => nf.toSect (u, p)) 0‖ + 1)
    ((hQt.prodMk_nhds hgsc'_t).eventually hlip_S)).trans hQ_O).congr'
    (hQ_to.mono fun z hz => by dsimp only; rw [← hz]) (Eventually.of_forall fun _ => rfl)

/-- Step 3a of §5.4: exact formula (5.17) and uniqueness of `firstLyapunovVal` at a single `δ ≠ 0`. -/
private lemma lyapunov_exactAtDelta {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (ha : 0 < cf.a) (nf : NormalFormData hyp ret red hc)
    {ψ Cstar : ℝ × CPar → ℝ}
    (hCstar_def : ∀ q : ℝ × CPar, Cstar q = nf.C1 ((q.1, ψ q), q.2))
    {δ : ℝ} (hδ : δ ≠ 0)
    (hQp : ContDiffAt ℝ ∞ nf.Q (0, (0, δ)))
    (hfp : ContDiffAt ℝ ∞ nf.fromNF (0, (0, δ)))
    (htp : ContDiffAt ℝ ∞ nf.toNF (0, (0, δ)))
    (hSp : ContDiffAt ℝ ∞ nf.toSect (0, (0, δ)))
    (hcj : ∀ᶠ x in 𝓝 ((0 : CState), ((0 : ℝ), δ)),
      nf.toNF (nf.fromNF x, x.2) = x.1 ∧ nf.fromNF (nf.toNF x, x.2) = x.1 ∧
      nf.fromNF (nf.Q x, x.2) = mapW ret.K cf branch crit (nf.fromNF x, x.2))
    (htc : ∀ᶠ x in 𝓝 ((0 : CState), ((0 : ℝ), δ)), x.2.2 ≠ 0 →
      nf.toSect (nf.Q x, x.2) = step ret.K (scaledPar crit x.2.1 x.2.2) (nf.toSect x))
    (hnf : ∀ᶠ x in 𝓝 ((0 : CState), ((0 : ℝ), δ)),
      nf.Q x = (x.1.1 * nf.A ((‖x.1.1‖ ^ 2, x.1.2), x.2),
        x.1.2 + x.2.2 ^ 2 * nf.B1 ((‖x.1.1‖ ^ 2, x.1.2), x.2)) + x.2.2 ^ 6 • nf.rem x)
    (hfz : nf.Q (0, (0, δ)) = 0 ∧ nf.fromNF (0, (0, δ)) = 0 ∧ nf.toNF (0, (0, δ)) = 0 ∧
      nf.B1 ((0, 0), (0, δ)) = 0 ∧ nf.toSect (0, (0, δ)) = branch (scaledPar crit 0 δ))
    (hlinQ : ∀ u : CState, fderiv ℝ (nf.Q ∘ fun x => (id x, (0, δ))) 0 u =
      (nf.A ((0, 0), (0, δ)) * u.1,
       (1 + δ ^ 2 * deriv (fun Z => nf.B1 ((0, Z), (0, δ))) 0) * u.2))
    (hsw : 1 + δ ^ 2 * deriv (fun Z => nf.B1 ((0, Z), (0, δ))) 0 = lambda3 rate (scaledPar crit 0 δ))
    (hsm : ‖nf.A ((0, 0), (0, δ))‖ ^ 2 = modulusSq ret.K branch rate (scaledPar crit 0 δ))
    (hsup : 0 < δ → nf.A ((0, 0), (0, δ)) = upper ret.K branch rate (scaledPar crit 0 δ))
    (hslo : δ < 0 → nf.A ((0, 0), (0, δ)) = conj (upper ret.K branch rate (scaledPar crit 0 δ)))
    (hψz : ψ (0, (0, δ)) = 0)
    (hψc : ContDiffAt ℝ 6 ψ (0, (0, δ)))
    (hψs : ∀ᶠ q in 𝓝 ((0 : ℝ), ((0 : ℝ), δ)), nf.B1 ((q.1, ψ q), q.2) = 0)
    (hAc : ContDiffAt ℝ 6 nf.A ((0, 0), (0, δ)))
    (hBc : ContDiffAt ℝ 6 nf.B1 ((0, 0), (0, δ)))
    (hCc : ContDiffAt ℝ 6 nf.C1 ((0, 0), (0, δ)))
    {C0 : ℝ} (hrem0 : ∀ᶠ x in 𝓝 ((0 : CState), ((0 : ℝ), δ)), ‖nf.rem x‖ ≤ C0 * ‖x.1‖ ^ 10)
    (hX1d : ∀ᶠ x in 𝓝 ((0 : CState), δ),
      ContDiffAt ℝ ∞ (fun q : CState × ℝ => (fromW cf.a (nf.fromNF (q.1, (0, q.2))).1).1) x)
    (hKsm : ContDiffAt ℝ ∞ ret.K (curve crit (δ ^ 2), branch (curve crit (δ ^ 2))))
    (hbrs : ret.K (curve crit (δ ^ 2), branch (curve crit (δ ^ 2))) = 0)
    (hunit : logPair ret.K branch rate (curve crit (δ ^ 2)) = 0 ↔
      modulusSq ret.K branch rate (curve crit (δ ^ 2)) = 1)
    (hcs : logPair ret.K branch rate (curve crit (δ ^ 2)) = 0)
    (hdisc : discr ret.K branch rate (curve crit (δ ^ 2)) < 0)
    (hκne : (1 / 2 : ℂ) *
      ((fderiv ℝ (fun u : CState => (fromW cf.a (nf.fromNF (u, (0, δ))).1).1) 0 (1, 0) : ℂ) -
       Complex.I * (fderiv ℝ (fun u : CState => (fromW cf.a (nf.fromNF (u, (0, δ))).1).1) 0 (Complex.I, 0) : ℂ)) ≠ 0)
    (hA1 : (nf.A ((0, 0), (0, δ))).re > 0 ∧
      3 * (nf.A ((0, 0), (0, δ))).re ^ 2 > (nf.A ((0, 0), (0, δ))).im ^ 2)
    (hμ3ne : |lambda3 rate (curve crit (δ ^ 2))| ≠ 1) :
    let κδ : ℂ := (1 / 2 : ℂ) *
      ((fderiv ℝ (fun u : CState => (fromW cf.a (nf.fromNF (u, (0, δ))).1).1) 0 (1, 0) : ℂ) -
       Complex.I * (fderiv ℝ (fun u : CState => (fromW cf.a (nf.fromNF (u, (0, δ))).1).1) 0 (Complex.I, 0) : ℂ))
    firstLyapunov (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2)))
      (nf.A ((0, 0), (0, δ))) = deriv (fun I : ℝ => Cstar (I, (0, δ))) 0 / (2 * ‖κδ‖ ^ 2) ∧
    ∀ ed₁ ed₂ : CriticalEigData (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2)))
        (nf.A ((0, 0), (0, δ))),
      firstLyapunovVal (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2)))
        (nf.A ((0, 0), (0, δ))) ed₁ =
      firstLyapunovVal (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2)))
        (nf.A ((0, 0), (0, δ))) ed₂ := by
  let p : CPar := (0, δ)
  let par : Params := curve crit (δ ^ 2)
  have hpar_eq : scaledPar crit 0 δ = par := by simp [scaledPar, par, curve]
  let X1 : CState × ℝ → ℝ := fun q => (fromW cf.a (nf.fromNF (q.1, (0, q.2))).1).1
  let κδ : ℂ := (1 / 2 : ℂ) *
    ((fderiv ℝ (fun u : CState => X1 (u, δ)) 0 (1, 0) : ℂ) -
     Complex.I * (fderiv ℝ (fun u : CState => X1 (u, δ)) 0 (Complex.I, 0) : ℂ))
  let F : Sect → Sect := step ret.K par
  let u₀ : Sect := branch par
  let lam : ℂ := nf.A ((0, 0), p)
  let μ₃ : ℝ := 1 + δ ^ 2 * deriv (fun Z => nf.B1 ((0, Z), p)) 0
  have hF_sm : ContDiffAt ℝ 4 F u₀ := by
    have hKc : ContDiffAt ℝ 4 (fun x : Sect => ret.K (par, x)) u₀ :=
      (hKsm.of_le (by simp)).comp u₀ (contDiffAt_const.prodMk contDiffAt_id)
    exact (contDiffAt_fst.add hKc.fst).prodMk
      ((contDiffAt_snd.fst.add (hKc.snd.fst.const_smul par.2)).prodMk
       (contDiffAt_snd.snd.add (hKc.snd.snd.const_smul par.2)))
  have hF0 : F u₀ = u₀ := by
    change (u₀.1 + (ret.K (par, u₀)).1, u₀.2.1 + par.2 * (ret.K (par, u₀)).2.1,
      u₀.2.2 + par.2 * (ret.K (par, u₀)).2.2) = u₀
    rw [show ret.K (par, u₀) = 0 from hbrs]
    simp
  let Pp : CState →L[ℝ] Sect := fderiv ℝ (fun u : CState => nf.toSect (u, p)) 0
  let Qp : Sect →L[ℝ] CState := (fderiv ℝ (fun u : CState => nf.toNF (u, p)) 0).comp
    (((fderiv ℝ (wChart cf.a) 0).comp
      ((δ⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
       ((δ ^ 2)⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))).prod
     ((δ ^ 2)⁻¹ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
  have hto_d : HasFDerivAt (fun u : CState => nf.toNF (u, p)) (fderiv ℝ (fun u : CState => nf.toNF (u, p)) 0) 0 :=
    ((htp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
  have hfr_d : HasFDerivAt (fun u : CState => nf.fromNF (u, p)) (fderiv ℝ (fun u : CState => nf.fromNF (u, p)) 0) 0 :=
    ((hfp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
  have hPp_eq : ∀ w : CState, Pp w =
      let df := fderiv ℝ (fun u => nf.fromNF (u, p)) 0 w
      let dw := fderiv ℝ (fromW cf.a) 0 df.1
      (δ * dw.1, δ ^ 2 * dw.2, δ ^ 2 * df.2) := fun w => by
    have hfw_0 : HasFDerivAt (fromW cf.a) (fderiv ℝ (fromW cf.a) 0) (nf.fromNF (0, p)).1 := by
      rw [hfz.2.1]; exact ((fromW_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
    have hfr1 := (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp (0 : CState) hfr_d
    have hfw_d := HasFDerivAt.comp (g := fromW cf.a) (f := fun u : CState => (nf.fromNF (u, p)).1) (0 : CState) hfw_0 hfr1
    have htot : HasFDerivAt (fun u : CState => nf.toSect (u, p)) _ 0 :=
      (((hfw_d.fst.const_mul δ).prodMk ((hfw_d.snd.const_mul (δ ^ 2)).prodMk (hfr_d.snd.const_mul (δ ^ 2)))).const_add
        (branch par)).congr_of_eventuallyEq (Eventually.of_forall fun u => by
          dsimp only; rw [nf.toSectDef (u, p)]; simp [p, hpar_eq])
    exact DFunLike.congr_fun htot.fderiv w
  have hPp_Qp : ∀ v : Sect, Pp (Qp v) = v := fun v => by
    have hinv_nf : ∀ w : CState, fderiv ℝ (fun u => nf.fromNF (u, p)) 0 (fderiv ℝ (fun u => nf.toNF (u, p)) 0 w) = w := fun w => by
      have hev : ((fun u => nf.fromNF (u, p)) ∘ fun u => nf.toNF (u, p)) =ᶠ[𝓝 (0 : CState)] id :=
        (((continuous_id.prodMk continuous_const).tendsto 0).eventually hcj).mono fun x hx => hx.2.1
      have hfr_d' : HasFDerivAt (fun u => nf.fromNF (u, p)) (fderiv ℝ (fun u => nf.fromNF (u, p)) 0) (nf.toNF (0, p)) := by
        rw [hfz.2.2.1]; exact hfr_d
      exact DFunLike.congr_fun ((hfr_d'.comp (0 : CState) hto_d).unique
        ((hasFDerivAt_id (0 : CState)).congr_of_eventuallyEq hev)) w
    have hinv_fw : ∀ x : ℝ × ℝ, fderiv ℝ (fromW cf.a) 0 (fderiv ℝ (wChart cf.a) 0 x) = x := fun x => by
      have hfw_d' : HasFDerivAt (fromW cf.a) (fderiv ℝ (fromW cf.a) 0) (wChart cf.a 0) := by
        rw [show wChart cf.a 0 = 0 from wChart_zero cf.a]
        exact ((fromW_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
      exact DFunLike.congr_fun ((hfw_d'.comp (0 : ℝ × ℝ)
        ((wChart_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt).unique
        ((hasFDerivAt_id (0 : ℝ × ℝ)).congr_of_eventuallyEq (fromW_wChart ha))) x
    rw [hPp_eq]; simp only [Qp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      hinv_nf, hinv_fw]
    apply Prod.ext
    · field_simp [hδ]
    · apply Prod.ext <;> field_simp [hδ]
  have hQp_Pp : ∀ u : CState, Qp (Pp u) = u := fun u => by
    have hinv_nf' : ∀ w : CState, fderiv ℝ (fun u => nf.toNF (u, p)) 0 (fderiv ℝ (fun u => nf.fromNF (u, p)) 0 w) = w := fun w => by
      have hev : ((fun u => nf.toNF (u, p)) ∘ fun u => nf.fromNF (u, p)) =ᶠ[𝓝 (0 : CState)] id :=
        (((continuous_id.prodMk continuous_const).tendsto 0).eventually hcj).mono fun x hx => hx.1
      have hto_d' : HasFDerivAt (fun u => nf.toNF (u, p)) (fderiv ℝ (fun u => nf.toNF (u, p)) 0) (nf.fromNF (0, p)) := by
        rw [hfz.2.1]; exact hto_d
      exact DFunLike.congr_fun ((hto_d'.comp (0 : CState) hfr_d).unique
        ((hasFDerivAt_id (0 : CState)).congr_of_eventuallyEq hev)) w
    have hinv_wc : ∀ w : ℂ, fderiv ℝ (wChart cf.a) 0 (fderiv ℝ (fromW cf.a) 0 w) = w := fun w => by
      have hwc_d' : HasFDerivAt (wChart cf.a) (fderiv ℝ (wChart cf.a) 0) (fromW cf.a 0) := by
        rw [show fromW cf.a 0 = 0 from fromW_zero ha]
        exact ((wChart_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
      exact DFunLike.congr_fun ((hwc_d'.comp (0 : ℂ)
        ((fromW_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt).unique
        ((hasFDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (wChart_fromW ha))) w
    rw [hPp_eq u]
    simp only [Qp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [inv_mul_cancel_left₀ hδ, inv_mul_cancel_left₀ (pow_ne_zero 2 hδ), inv_mul_cancel_left₀ (pow_ne_zero 2 hδ)]
    rw [hinv_wc, hinv_nf']
  let P_δ : CState ≃L[ℝ] Sect :=
    { toLinearEquiv :=
        { toFun := Pp, invFun := Qp, left_inv := hQp_Pp, right_inv := hPp_Qp
          map_add' := Pp.map_add, map_smul' := Pp.map_smul }
      continuous_toFun := Pp.continuous
      continuous_invFun := Qp.continuous }
  have hconj_lin : ∀ u : CState, fderiv ℝ F u₀ (P_δ u) = P_δ (lam * u.1, μ₃ * u.2) := fun u => by
    have hQ_d : HasFDerivAt (fun x : CState => nf.Q (x, p)) (fderiv ℝ (fun x : CState => nf.Q (x, p)) 0) 0 :=
      ((hQp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
    have hS_d : HasFDerivAt (fun x : CState => nf.toSect (x, p)) Pp 0 :=
      ((hSp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
    have hF_d : HasFDerivAt F (fderiv ℝ F u₀) u₀ := (hF_sm.differentiableAt (by norm_num)).hasFDerivAt
    have hto0 : nf.toSect (0, p) = u₀ := by dsimp only [p, u₀]; rw [hfz.2.2.2.2, hpar_eq]
    have hev : (fun x : CState => nf.toSect (nf.Q (x, p), p)) =ᶠ[𝓝 (0 : CState)] fun x => F (nf.toSect (x, p)) :=
      (((continuous_id.prodMk continuous_const).tendsto 0).eventually htc).mono fun x hx => by
        have hx' := hx hδ; change nf.toSect (nf.Q (x, p), p) = step ret.K (scaledPar crit 0 δ) (nf.toSect (x, p)) at hx'
        dsimp only
        rw [hx', hpar_eq]
    have h1 := HasFDerivAt.comp (g := fun x : CState => nf.toSect (x, p))
      (f := fun x : CState => nf.Q (x, p)) (0 : CState) (by rw [hfz.1]; exact hS_d) hQ_d
    have h2 := (HasFDerivAt.comp (g := F) (f := fun x : CState => nf.toSect (x, p)) (0 : CState)
      (by rw [hto0]; exact hF_d) hS_d).congr_of_eventuallyEq hev
    have heq := DFunLike.congr_fun (h1.unique h2) u
    change Pp (fderiv ℝ (nf.Q ∘ fun x => (id x, (0, δ))) 0 u) = fderiv ℝ F u₀ (Pp u) at heq
    rw [hlinQ u] at heq
    exact heq.symm
  have hlam_norm : ‖lam‖ = 1 := by
    have hsq : ‖lam‖ ^ 2 = 1 := by rw [show ‖lam‖ ^ 2 = modulusSq ret.K branch rate (scaledPar crit 0 δ) from hsm, hpar_eq, hunit.mp hcs]
    nlinarith [norm_nonneg lam]
  have hlam_im : lam.im ≠ 0 := by
    have hu_pos := upperPositive hdisc
    rcases lt_or_gt_of_ne hδ with hn | hp
    · rw [show lam = conj (upper ret.K branch rate par) by dsimp only [lam, p]; rw [hslo hn, hpar_eq],
        Complex.conj_im]
      exact neg_ne_zero.mpr hu_pos.ne'
    · rw [show lam = upper ret.K branch rate par by dsimp only [lam, p]; rw [hsup hp, hpar_eq]]
      exact hu_pos.ne'
  have hlam3 : lam ^ 3 ≠ 1 := fun h3 => by
    have him3 : (lam ^ 3).im = lam.im * (3 * lam.re ^ 2 - lam.im ^ 2) := by
      simp [pow_three, Complex.mul_im, Complex.mul_re]; ring
    rw [h3, Complex.one_im] at him3
    have hpos : 0 < 3 * lam.re ^ 2 - lam.im ^ 2 := by linarith [hA1.2]
    exact hlam_im ((mul_eq_zero.mp him3.symm).resolve_right hpos.ne')
  have hμ3 : |μ₃| ≠ 1 := by
    rw [show μ₃ = lambda3 rate par by dsimp only [μ₃, p]; rw [hsw, hpar_eq]]; exact hμ3ne
  have hq_raw_1 : ((1 / 2 : ℂ) • (ofRealSect (P_δ (1, 0)) - Complex.I • ofRealSect (P_δ (Complex.I, 0)))).1 =
      (δ : ℂ) * κδ := by
    have hP1 : ∀ u : CState, (P_δ u).1 = δ * fderiv ℝ (fun x : CState => X1 (x, δ)) 0 u := fun u => by
      have h1 : HasFDerivAt (fun x : CState => (nf.toSect (x, p)).1)
          ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp Pp) 0 :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp (0 : CState)
          (((hSp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt)
      have h2 : HasFDerivAt (fun x : CState => (branch par).1 + δ * X1 (x, δ))
          (δ • fderiv ℝ (fun x : CState => X1 (x, δ)) 0) 0 := by
        have hdX := ((hX1d.self_of_nhds.comp (0 : CState) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          (by simp)).hasFDerivAt
        exact (hdX.const_mul δ).const_add (branch par).1
      have heq : (fun x : CState => (nf.toSect (x, p)).1) =ᶠ[𝓝 (0 : CState)] fun x => (branch par).1 + δ * X1 (x, δ) :=
        Eventually.of_forall fun x => by dsimp only; rw [nf.toSectDef (x, p)]; simp [p, hpar_eq, X1]
      exact DFunLike.congr_fun ((h1.congr_of_eventuallyEq heq.symm).unique h2) u
    simp only [Prod.smul_fst, Prod.fst_sub, ofRealSect, smul_eq_mul, hP1, κδ]
    push_cast; ring
  have hq1_ne : ((1 / 2 : ℂ) • (ofRealSect (P_δ (1, 0)) - Complex.I • ofRealSect (P_δ (Complex.I, 0)))).1 ≠ 0 := by
    rw [hq_raw_1]; exact mul_ne_zero (by exact_mod_cast hδ) hκne
  obtain ⟨hinj1, hinj2, ed, hed_q, hed_uniq⟩ := diag_eigData P_δ hconj_lin hlam_norm hlam_im hlam3 hμ3 hq1_ne (hF_sm.of_le (by norm_num))
  -- Build centre parametrization Φ_δ(z) = toSect((z/(δκδ), k_δ ‖z/(δκδ)‖²), (0, δ))
  let k_δ : ℝ := deriv (fun I : ℝ => ψ (I, p)) 0
  let sc : ℂ → ℂ := fun z => z / ((δ : ℂ) * κδ)
  let Φ_δ : ℂ → Sect := fun z => nf.toSect ((sc z, k_δ * ‖sc z‖ ^ 2), p)
  have hB_k : fderiv ℝ nf.B1 ((0, 0), p) ((1, 0), 0) + k_δ * fderiv ℝ nf.B1 ((0, 0), p) ((0, 1), 0) = 0 := by
    have hdψ : HasDerivAt (fun I : ℝ => ψ (I, p)) k_δ 0 := by
      have h := HasFDerivAt.comp_hasDerivAt (l := ψ) (f := fun I : ℝ => (I, p)) (0 : ℝ)
        (hψc.differentiableAt (by norm_num)).hasFDerivAt
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p))
      exact h.congr_deriv h.deriv.symm
    have hdB : HasFDerivAt nf.B1 (fderiv ℝ nf.B1 ((0, 0), p)) ((0, ψ (0, p)), p) := by
      rw [hψz]; exact (hBc.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := HasFDerivAt.comp_hasDerivAt (l := nf.B1)
      (f := fun I : ℝ => ((I, ψ (I, p)), p)) (0 : ℝ) hdB
      (((hasDerivAt_id (0 : ℝ)).prodMk hdψ).prodMk (hasDerivAt_const (0 : ℝ) p))
    have hz : HasDerivAt (fun I : ℝ => nf.B1 ((I, ψ (I, p)), p)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually hψs)
    have heq := hcomp.unique hz
    have hsp : (((1 : ℝ), k_δ), (0 : CPar)) = ((1, 0), 0) + k_δ • ((0, 1), 0) := by ext <;> simp
    rw [hsp, map_add, map_smul, smul_eq_mul] at heq; exact heq
  let mulInv : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := sc
      map_add' := fun a b => by dsimp only [sc]; ring
      map_smul' := fun r z => by dsimp only [sc]; simp [Complex.real_smul, mul_div_assoc] }
  have hsc_eq_mul : sc = mulInv := rfl
  have hΦ_sm : ContDiffAt ℝ 4 Φ_δ 0 := by
    have hsc_sm : ContDiff ℝ 4 sc := mulInv.contDiff
    have hnm_sm : ContDiff ℝ 4 (fun z : ℂ => k_δ * ‖sc z‖ ^ 2) := by
      have : (fun z : ℂ => k_δ * ‖sc z‖ ^ 2) = fun z => k_δ * ((sc z).re ^ 2 + (sc z).im ^ 2) :=
        funext fun z => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [this]
      exact contDiff_const.mul
        (((Complex.reCLM.contDiff.comp hsc_sm).pow 2).add ((Complex.imCLM.contDiff.comp hsc_sm).pow 2))
    have hS4 : ContDiffAt ℝ 4 (fun u : CState => nf.toSect (u, p)) 0 :=
      (hSp.of_le (by simp)).comp (0 : CState) (contDiffAt_id.prodMk contDiffAt_const)
    have hf0 : (sc 0, k_δ * ‖sc 0‖ ^ 2) = (0 : CState) := by simp [sc]
    exact ContDiffAt.comp (g := fun u : CState => nf.toSect (u, p))
      (f := fun z : ℂ => (sc z, k_δ * ‖sc z‖ ^ 2)) (0 : ℂ) (hf0 ▸ hS4)
      (hsc_sm.contDiffAt.prodMk hnm_sm.contDiffAt)
  have hΦ0 : Φ_δ 0 = u₀ := by
    dsimp only [Φ_δ, sc, p, u₀]
    rw [zero_div, norm_zero, zero_pow (by norm_num), mul_zero,
      show nf.toSect ((0, 0), 0, δ) = nf.toSect (0, (0, δ)) from rfl, hfz.2.2.2.2, hpar_eq]
  have hΦ1 : ∀ z : ℂ, ofRealSect (fderiv ℝ Φ_δ 0 z) = z • ed.q + conj z • conjSect ed.q := fun z => by
    have hsc_d : HasFDerivAt sc mulInv 0 := mulInv.hasFDerivAt
    have hnm_d : HasFDerivAt (fun x : ℂ => k_δ * ‖sc x‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) 0 := by
      have hsc0 : sc 0 = 0 := by simp [sc]
      have h1 : HasFDerivAt (fun x : ℂ => (sc x).re ^ 2 + (sc x).im ^ 2) (0 : ℂ →L[ℝ] ℝ) 0 := by
        have hd_r := Complex.reCLM.hasFDerivAt.comp (0 : ℂ) hsc_d
        have hd_i := Complex.imCLM.hasFDerivAt.comp (0 : ℂ) hsc_d
        have hr0 : (Complex.reCLM ∘ sc) 0 = 0 := by simp [hsc0]
        have hi0 : (Complex.imCLM ∘ sc) 0 = 0 := by simp [hsc0]
        have hadd := (hd_r.pow 2).add (hd_i.pow 2)
        convert hadd using 1
        · funext x; rfl
        · simp [hsc0]
      simpa only [smul_zero] using (h1.const_mul k_δ).congr_of_eventuallyEq (Eventually.of_forall fun x => by
        dsimp only; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring)
    have hS_d : HasFDerivAt (fun u : CState => nf.toSect (u, p)) Pp 0 :=
      ((hSp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
    have hf0 : (sc 0, k_δ * ‖sc 0‖ ^ 2) = (0 : CState) := by simp [sc]
    have hcomp := HasFDerivAt.comp (g := fun u : CState => nf.toSect (u, p))
      (f := fun x : ℂ => (sc x, k_δ * ‖sc x‖ ^ 2)) (0 : ℂ) (hf0 ▸ hS_d) (hsc_d.prodMk hnm_d)
    change ofRealSect (fderiv ℝ ((fun u => nf.toSect (u, p)) ∘ fun x => (sc x, k_δ * ‖sc x‖ ^ 2)) 0 z) = _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply]
    change ofRealSect (P_δ (sc z, 0)) = _
    have hq_raw_def : ed.q = ((δ : ℂ) * κδ)⁻¹ •
        ((1 / 2 : ℂ) • (ofRealSect (P_δ (1, 0)) - Complex.I • ofRealSect (P_δ (Complex.I, 0)))) := by
      rw [hed_q]; dsimp only; rw [hq_raw_1]
    rw [hq_raw_def]
    have hP_exp : P_δ (sc z, 0) = (sc z).re • P_δ (1, 0) + (sc z).im • P_δ (Complex.I, 0) := by
      have : (sc z, (0 : ℝ)) = (sc z).re • ((1 : ℂ), (0 : ℝ)) + (sc z).im • (Complex.I, (0 : ℝ)) := by
        apply Prod.ext <;> [apply Complex.ext <;> simp; simp]
      conv_lhs => rw [this, map_add, map_smul, map_smul]
    rw [hP_exp, ofRealSect_add, ofRealSect_smul, ofRealSect_smul]
    have hδ_c : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ
    apply sectC_ext <;> apply Complex.ext <;>
      simp [ofRealSect, conjSect, sc, div_eq_mul_inv, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
      field_simp [mul_ne_zero hδ_c hκne] <;> ring
  -- Compute c_tilde and c3
  let gA : ℝ → ℂ := fun I => nf.A ((I, ψ (I, p)), p)
  let c_tilde : ℂ := deriv gA 0
  let c3 : ℂ := c_tilde / ((δ : ℂ) ^ 2 * ((‖κδ‖ ^ 2 : ℝ) : ℂ))
  have hgA_cd : ContDiffAt ℝ 2 gA 0 := by
    have hAc2 : ContDiffAt ℝ 2 nf.A ((0, ψ (0, p)), p) := by rw [hψz]; exact hAc.of_le (by norm_num)
    exact ContDiffAt.comp (g := nf.A) (f := fun I : ℝ => ((I, ψ (I, p)), p)) (0 : ℝ) hAc2
      ((contDiffAt_id.prodMk
        ((hψc.of_le (by norm_num : (2 : ℕ∞ω) ≤ 6)).comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const))).prodMk contDiffAt_const)
  have hgA_0 : gA 0 = lam := by dsimp only [gA, lam]; rw [hψz]
  have hconj_Φ : (fun z : ℂ => F (Φ_δ z) - Φ_δ (lam * z + c3 * z * (‖z‖ ^ 2 : ℝ))) =O[𝓝 (0 : ℂ)] fun z => ‖z‖ ^ 4 :=
    lyapunov_exactAtDelta_conj nf hδ hκne hlam_norm hQp hSp htc hnf hfz.1 hfz.2.2.2.1 hψz hψc hAc hBc hrem0 rfl hB_k
  have hL_eq := firstLyapunov_eq_of_centreParam ed hF_sm hF0 hlam_norm hinj1 hinj2 hΦ_sm hΦ0 hΦ1 hconj_Φ
  have hre_ct : (conj lam * c_tilde).re = (δ ^ 2 / 2) * deriv (fun I : ℝ => Cstar (I, p)) 0 := by
    have hdgA : HasDerivAt gA c_tilde 0 := (hgA_cd.differentiableAt (by norm_num)).hasDerivAt
    have hL_d : HasDerivAt (fun I : ℝ => ‖gA I‖ ^ 2) (2 * (conj lam * c_tilde).re) 0 := by
      have heq : (fun I : ℝ => ‖gA I‖ ^ 2) = fun I => (gA I).re ^ 2 + (gA I).im ^ 2 :=
        funext fun I => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [heq]
      exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdgA).pow 2).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdgA).pow 2)).congr_deriv (by
          simp [hgA_0, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring)
    have hR_d : HasDerivAt (fun I : ℝ => 1 + δ ^ 2 * Cstar (I, p))
        (δ ^ 2 * deriv (fun I : ℝ => Cstar (I, p)) 0) 0 := by
      have hCc2 : ContDiffAt ℝ 2 nf.C1 ((0, ψ (0, p)), p) := by rw [hψz]; exact hCc.of_le (by norm_num)
      have hc_cd : ContDiffAt ℝ 2 (fun I : ℝ => Cstar (I, p)) 0 := by
        rw [show (fun I : ℝ => Cstar (I, p)) = fun I => nf.C1 ((I, ψ (I, p)), p) from
          funext fun I => hCstar_def (I, p)]
        exact ContDiffAt.comp (g := nf.C1) (f := fun I : ℝ => ((I, ψ (I, p)), p)) (0 : ℝ) hCc2
          ((contDiffAt_id.prodMk
            ((hψc.of_le (by norm_num : (2 : ℕ∞ω) ≤ 6)).comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const))).prodMk contDiffAt_const)
      have hc_d : HasDerivAt (fun I : ℝ => Cstar (I, p)) (deriv (fun I : ℝ => Cstar (I, p)) 0) 0 :=
        (hc_cd.differentiableAt (by norm_num)).hasDerivAt
      exact (hc_d.const_mul (δ ^ 2)).const_add 1
    have hlr : (fun I : ℝ => ‖gA I‖ ^ 2) = fun I => 1 + δ ^ 2 * Cstar (I, p) :=
      funext fun I => by simpa [gA, hCstar_def] using nf.normSqA ((I, ψ (I, p)), p)
    linarith [hL_d.unique (hlr ▸ hR_d)]
  have hre_c3 : (conj lam * c3).re = deriv (fun I : ℝ => Cstar (I, p)) 0 / (2 * ‖κδ‖ ^ 2) := by
    dsimp only [c3]
    rw [show conj lam * (c_tilde / ((δ : ℂ) ^ 2 * ((‖κδ‖ ^ 2 : ℝ) : ℂ))) =
        (conj lam * c_tilde) / (((δ ^ 2 * ‖κδ‖ ^ 2 : ℝ) : ℂ)) by push_cast; ring,
      Complex.div_ofReal_re, hre_ct]
    exact div_sq_half_cancel (deriv (fun I : ℝ => Cstar (I, p)) 0) δ (‖κδ‖ ^ 2) hδ
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hκne))
  have hfl : firstLyapunov F u₀ lam = firstLyapunovVal F u₀ lam ed := by
    unfold firstLyapunov; rw [dif_pos ⟨ed⟩]; exact hed_uniq (Classical.choice ⟨ed⟩)
  exact ⟨by rw [hfl, hL_eq, hre_c3], fun ed₁ ed₂ => (hed_uniq ed₁).trans (hed_uniq ed₂).symm⟩

/-- Steps 2–3 of §5.4 and equation (2.13): construct `LyapunovData` (no `L ≠ 0` hypothesis). -/
theorem SimpleII.lyapunov {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (ha : 0 < cf.a) :
    Nonempty (LyapunovData hyp ret red hc) := by
  obtain ⟨nf⟩ := hyp.normalForm ret red hc ha
  obtain ⟨ψ, hψ_cd, hψ_sol, hψ_z, hψ_dI⟩ := lyapunov_B1_psi hyp ret red hc ha nf
  let Cstar : ℝ × CPar → ℝ := fun q => nf.C1 ((q.1, ψ q), q.2)
  obtain ⟨hCstar_cd, hCstar_dI⟩ := lyapunov_C1_Cstar hyp ret red hc ha nf hψ_cd hψ_z.self_of_nhds hψ_dI
  obtain ⟨H, hH_sm, hCstar_par, hH_0⟩ := lyapunov_H_param hyp ret red hc nf hCstar_cd hψ_z (fun _ => rfl)
  obtain ⟨hX1_sm, hκ_sm, hκ_0⟩ := lyapunov_kappa hyp ret red hc ha nf
  let κ : ℝ → ℂ := fun δ => (1 / 2 : ℂ) *
    ((fderiv ℝ (fun u : CState => (fromW cf.a (nf.fromNF (u, (0, δ))).1).1) 0 (1, 0) : ℂ) -
     Complex.I * (fderiv ℝ (fun u : CState => (fromW cf.a (nf.fromNF (u, (0, δ))).1).1) 0 (Complex.I, 0) : ℂ))
  have hβ_ne : cf.β ≠ 0 := fun h => hyp.simple.1 (by simp [h])
  have hsq_t : Tendsto (fun δ : ℝ => δ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2 : Continuous fun δ : ℝ => δ ^ 2).tendsto 0
  have hpar_t : Tendsto (fun δ : ℝ => curve crit (δ ^ 2)) (𝓝 0) (𝓝 0) := by
    have hsq_c : ContinuousAt (fun δ : ℝ => δ ^ 2) (0 : ℝ) :=
      (continuous_pow 2 : Continuous fun δ : ℝ => δ ^ 2).continuousAt
    have hc1 : ContinuousAt (fun δ : ℝ => crit (δ ^ 2)) (0 : ℝ) :=
      ContinuousAt.comp (g := crit) (f := fun δ : ℝ => δ ^ 2)
        (by simpa using hc.smooth.atBase.continuousAt) hsq_c
    have h0 : curve crit ((0 : ℝ) ^ 2) = (0 : Params) := by simp [curve, hc.initial]
    exact h0 ▸ (hc1.prodMk hsq_c).tendsto
  have hκ_ne : ∀ᶠ δ : ℝ in 𝓝 0, κ δ ≠ 0 :=
    hκ_sm.atBase.continuousAt.eventually_ne (by change κ 0 ≠ 0; rw [show κ 0 = 1 from hκ_0]; norm_num)
  have hA_near1 : ∀ᶠ δ : ℝ in 𝓝 0,
      (nf.A ((0, 0), (0, δ))).re > 0 ∧ 3 * (nf.A ((0, 0), (0, δ))).re ^ 2 > (nf.A ((0, 0), (0, δ))).im ^ 2 := by
    have hAc : ContinuousAt (fun δ : ℝ => nf.A ((0, 0), (0, δ))) 0 :=
      ContinuousAt.comp (g := nf.A) (f := fun δ : ℝ => (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), δ)))
        nf.contDiffA.self_of_nhds.continuousAt (by fun_prop)
    have h1 : nf.A ((0, 0), (0, (0 : ℝ))) = 1 := nf.A_init ((0, 0), 0)
    exact (continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp hAc) (by simp [h1])).and
      (((Complex.continuous_im.continuousAt.comp hAc).pow 2).eventually_lt
        (continuousAt_const.mul ((Complex.continuous_re.continuousAt.comp hAc).pow 2)) (by simp [h1]))
  have hμ3_ne : ∀ᶠ δ : ℝ in 𝓝 0, δ ≠ 0 → |lambda3 rate (curve crit (δ ^ 2))| ≠ 1 := by
    obtain ⟨C, _, hC⟩ := (red.weakExpansion hc).exists_pos
    have hsm : ∀ᶠ δ : ℝ in 𝓝 0, C * δ ^ 2 < |cf.β| :=
      (by fun_prop : ContinuousAt (fun δ : ℝ => C * δ ^ 2) 0).eventually (by simpa using gt_mem_nhds (abs_pos.mpr hβ_ne))
    have hsm2 : ∀ᶠ δ : ℝ in 𝓝 0, (|cf.β| + C * δ ^ 2) * δ ^ 2 < 1 :=
      (by fun_prop : ContinuousAt (fun δ : ℝ => (|cf.β| + C * δ ^ 2) * δ ^ 2) 0).eventually (by simpa using gt_mem_nhds one_pos)
    filter_upwards [hsq_t.eventually hC.bound, hsm, hsm2] with δ hbd hlt hlt1 hδ
    have hbd' : |lambda3 rate (curve crit (δ ^ 2)) - (1 + cf.β * δ ^ 2)| ≤ C * (δ ^ 2) ^ 2 := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δ), abs_of_nonneg (sq_nonneg (δ ^ 2))] using hbd
    have hpos : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
    have hne0 : lambda3 rate (curve crit (δ ^ 2)) - 1 ≠ 0 := fun hz => by
      have h1 : |cf.β| * δ ^ 2 ≤ C * (δ ^ 2) ^ 2 := by
        rw [show lambda3 rate (curve crit (δ ^ 2)) - (1 + cf.β * δ ^ 2) =
            (lambda3 rate (curve crit (δ ^ 2)) - 1) - cf.β * δ ^ 2 by ring,
          hz, zero_sub, abs_neg, abs_mul, abs_of_pos hpos] at hbd'
        exact hbd'
      have h2 : |cf.β| ≤ C * δ ^ 2 := le_of_mul_le_mul_right (by nlinarith) hpos
      linarith
    have hpos_l : 0 < lambda3 rate (curve crit (δ ^ 2)) := by
      have htri := abs_add_le (lambda3 rate (curve crit (δ ^ 2)) - (1 + cf.β * δ ^ 2)) (cf.β * δ ^ 2)
      rw [show lambda3 rate (curve crit (δ ^ 2)) - (1 + cf.β * δ ^ 2) + cf.β * δ ^ 2 =
        lambda3 rate (curve crit (δ ^ 2)) - 1 by ring, abs_mul, abs_of_pos hpos] at htri
      have habs : |lambda3 rate (curve crit (δ ^ 2)) - 1| < 1 := lt_of_le_of_lt (by nlinarith) hlt1
      linarith [(abs_lt.mp habs).1]
    rw [abs_of_pos hpos_l]; exact fun h => hne0 (sub_eq_zero.mpr h)
  have ht_cp : Tendsto (fun δ : ℝ => ((0 : ℝ), δ)) (𝓝 0) (𝓝 (0 : CPar)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  have ht_st : Tendsto (fun δ : ℝ => ((0 : CState), ((0 : ℝ), δ))) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0
  have ht_p : Tendsto (fun δ : ℝ => ((0 : ℝ), ((0 : ℝ), δ))) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0
  have ht_r : Tendsto (fun δ : ℝ => (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), δ))) (𝓝 0) (𝓝 ((0, 0), 0)) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0
  have hexact_both : ∀ᶠ δ : ℝ in 𝓝 0, δ ≠ 0 →
      firstLyapunov (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2)))
        (nf.A ((0, 0), (0, δ))) = deriv (fun I : ℝ => Cstar (I, (0, δ))) 0 / (2 * ‖κ δ‖ ^ 2) ∧
      ∀ ed₁ ed₂ : CriticalEigData (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2)))
          (nf.A ((0, 0), (0, δ))),
        firstLyapunovVal (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2)))
          (nf.A ((0, 0), (0, δ))) ed₁ =
        firstLyapunovVal (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2)))
          (nf.A ((0, 0), (0, δ))) ed₂ := by
    filter_upwards [
      ht_st.eventually nf.smoothQ, ht_st.eventually nf.smoothFrom, ht_st.eventually nf.smoothTo,
      ht_st.eventually nf.smoothToSect, ht_st.eventually nf.conjugacy.eventually_nhds,
      ht_st.eventually nf.toSectConj.eventually_nhds, ht_st.eventually nf.nfForm.eventually_nhds,
      ht_cp.eventually nf.fixesZero, ht_cp.eventually nf.linearQ, ht_cp.eventually nf.specWeak,
      ht_cp.eventually nf.specMod, ht_cp.eventually nf.specUpper, ht_cp.eventually nf.specLower,
      ht_cp.eventually hψ_z, ht_p.eventually hψ_cd, ht_p.eventually hψ_sol.eventually_nhds,
      ht_r.eventually nf.contDiffA, ht_r.eventually nf.contDiffB1, ht_r.eventually nf.contDiffC1,
      ht_st.eventually nf.remBound0.choose_spec.2.eventually_nhds,
      ((continuous_const.prodMk continuous_id).tendsto 0).eventually hX1_sm.eventually_nhds,
      hpar_t.eventually (red.graph.nearPlace.eventually red.layer.smooth),
      hpar_t.eventually red.graph.solves,
      hsq_t.eventually (hc.near.eventually red.unitIff),
      hsq_t.eventually hc.solves,
      hsq_t.eventually (red.negativeDiscr ha hc),
      hκ_ne, hA_near1, hμ3_ne]
      with δ hQp hfp htp hSp hcj htc hnf hfz hlinQ hsw hsm hsup hslo hψz hψc hψs hAc hBc hCc
        hrem0 hX1d hKsm hbrs hunit hcs hdisc hκne hA1 hμ3ne hδ
    exact lyapunov_exactAtDelta hyp ret red hc ha nf (fun _ => rfl) hδ hQp hfp htp hSp hcj htc hnf
      hfz hlinQ hsw hsm hsup hslo hψz hψc hψs hAc hBc hCc hrem0 hX1d hKsm hbrs hunit hcs
      (hdisc (sq_pos_of_ne_zero hδ)) hκne hA1 (hμ3ne hδ)
  have hexact : ∀ᶠ δ : ℝ in 𝓝 0, δ ≠ 0 →
      firstLyapunov (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2)))
        (nf.A ((0, 0), (0, δ))) = deriv (fun I : ℝ => Cstar (I, (0, δ))) 0 / (2 * ‖κ δ‖ ^ 2) :=
    hexact_both.mono fun _ h hδ => (h hδ).1
  have hexact_u : ∀ᶠ δ : ℝ in 𝓝 0, δ ≠ 0 →
      ∀ ed₁ ed₂ : CriticalEigData (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2)))
          (nf.A ((0, 0), (0, δ))),
        firstLyapunovVal (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2)))
          (nf.A ((0, 0), (0, δ))) ed₁ =
        firstLyapunovVal (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2)))
          (nf.A ((0, 0), (0, δ))) ed₂ :=
    hexact_both.mono fun _ h hδ => (h hδ).2
  let g : ℝ → ℝ := fun δ => deriv (fun I : ℝ => Cstar (I, (0, δ))) 0 / (2 * ‖κ δ‖ ^ 2)
  have hg_cd : ContDiffAt ℝ 2 g 0 := by
    have hnum_eq : ∀ᶠ δ : ℝ in 𝓝 0, deriv (fun I : ℝ => Cstar (I, (0, δ))) 0 =
        fderiv ℝ Cstar ((0 : ℝ), (0, δ)) (1, 0) := by
      filter_upwards [ht_p.eventually hCstar_cd] with δ hδ
      exact (HasFDerivAt.comp_hasDerivAt (l := Cstar) (f := fun I : ℝ => (I, ((0 : ℝ), δ))) (0 : ℝ)
        (hδ.differentiableAt (by norm_num)).hasFDerivAt
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) ((0 : ℝ), δ)))).deriv
    have hnum_cd : ContDiffAt ℝ 2 (fun δ : ℝ => fderiv ℝ Cstar ((0 : ℝ), (0, δ)) (1, 0)) 0 :=
      (ContDiffAt.comp (g := fderiv ℝ Cstar) (f := fun δ : ℝ => ((0 : ℝ), ((0 : ℝ), δ))) (0 : ℝ)
        (hCstar_cd.self_of_nhds.fderiv_right (m := 2) (by norm_num))
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).clm_apply contDiffAt_const
    have hden_cd : ContDiffAt ℝ 2 (fun δ : ℝ => 2 * ‖κ δ‖ ^ 2) 0 := by
      have hκ2 := hκ_sm.atBase.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
      have heq : (fun δ : ℝ => 2 * ‖κ δ‖ ^ 2) = fun δ => 2 * ((κ δ).re ^ 2 + (κ δ).im ^ 2) :=
        funext fun δ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [heq]
      exact contDiffAt_const.mul
        (((Complex.reCLM.contDiff.contDiffAt.comp (0 : ℝ) hκ2).pow 2).add
         ((Complex.imCLM.contDiff.contDiffAt.comp (0 : ℝ) hκ2).pow 2))
    exact (hnum_cd.congr_of_eventuallyEq hnum_eq).div hden_cd (by
      change 2 * ‖κ 0‖ ^ 2 ≠ 0; rw [show κ 0 = 1 from hκ_0]; norm_num)
  have hg_0 : g 0 = cf.cubic := by
    dsimp only [g]
    rw [show (fun I : ℝ => Cstar (I, (0, (0 : ℝ)))) = fun I => Cstar (I, 0) from rfl,
      hCstar_dI.deriv, show κ 0 = 1 from hκ_0]
    norm_num
  have hfl_conj : ∀ (F : Sect → Sect) (u₀ : Sect) (lam : ℂ), ContDiffAt ℝ 2 F u₀ →
      (∀ ed₁ ed₂ : CriticalEigData F u₀ lam, firstLyapunovVal F u₀ lam ed₁ = firstLyapunovVal F u₀ lam ed₂) →
      (∀ ed₁ ed₂ : CriticalEigData F u₀ (conj lam), firstLyapunovVal F u₀ (conj lam) ed₁ = firstLyapunovVal F u₀ (conj lam) ed₂) →
      firstLyapunov F u₀ (conj lam) = firstLyapunov F u₀ lam := fun F u₀ lam hF2 hu₁ hu₂ => by
    unfold firstLyapunov
    have hiff : Nonempty (CriticalEigData F u₀ lam) ↔ Nonempty (CriticalEigData F u₀ (conj lam)) :=
      ⟨fun ⟨e⟩ => ⟨e.conjData hF2⟩, fun ⟨e⟩ => ⟨by simpa using e.conjData hF2⟩⟩
    by_cases hne : Nonempty (CriticalEigData F u₀ lam)
    · rw [dif_pos hne, dif_pos (hiff.mp hne)]
      have ed := Classical.choice hne
      rw [hu₂ _ (ed.conjData hF2), firstLyapunovVal_conjData ed hF2]
      exact hu₁ ed (Classical.choice hne)
    · rw [dif_neg hne, dif_neg (mt hiff.mpr hne)]
  have hg_even : ∀ᶠ δ : ℝ in 𝓝 0, g (-δ) = g δ := by
    have hneg_t : Tendsto (fun δ : ℝ => -δ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    filter_upwards [hexact, hneg_t.eventually hexact, hexact_u, hneg_t.eventually hexact_u,
      ht_cp.eventually nf.specUpper, ht_cp.eventually nf.specLower,
      hneg_t.eventually (ht_cp.eventually nf.specUpper),
      hneg_t.eventually (ht_cp.eventually nf.specLower),
      hpar_t.eventually (red.graph.nearPlace.eventually red.layer.smooth)]
      with δ hpos hneg hu hnu hsup hslo hnsup hnslo hKsm
    by_cases hδ : δ = 0
    · subst hδ; simp
    · have h1 := hpos hδ
      have h2 := hneg (neg_ne_zero.mpr hδ)
      rw [neg_sq] at h2
      have h1u := hu hδ
      have h2u := hnu (neg_ne_zero.mpr hδ)
      rw [neg_sq] at h2u
      have hF2 : ContDiffAt ℝ 2 (step ret.K (curve crit (δ ^ 2))) (branch (curve crit (δ ^ 2))) := by
        have hKc := (hKsm.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp (branch (curve crit (δ ^ 2)))
          (contDiffAt_const.prodMk contDiffAt_id)
        exact (contDiffAt_fst.add hKc.fst).prodMk
          ((contDiffAt_snd.fst.add (contDiffAt_const.mul hKc.snd.fst)).prodMk
           (contDiffAt_snd.snd.add (contDiffAt_const.mul hKc.snd.snd)))
      rw [show g δ = deriv (fun I : ℝ => Cstar (I, (0, δ))) 0 / (2 * ‖κ δ‖ ^ 2) from rfl,
          show g (-δ) = deriv (fun I : ℝ => Cstar (I, (0, -δ))) 0 / (2 * ‖κ (-δ)‖ ^ 2) from rfl,
          ← h1, ← h2]
      rcases lt_or_gt_of_ne hδ with hn | hp
      · have ha1 : nf.A ((0, 0), (0, δ)) = conj (upper ret.K branch rate (curve crit (δ ^ 2))) := by
          simpa [scaledPar, curve] using hslo hn
        have ha2 : nf.A ((0, 0), (0, -δ)) = upper ret.K branch rate (curve crit (δ ^ 2)) := by
          simpa [scaledPar, curve] using hnsup (neg_pos.mpr hn)
        rw [ha1] at h1u ⊢; rw [ha2] at h2u ⊢
        exact (hfl_conj _ _ _ hF2 h2u h1u).symm
      · have ha1 : nf.A ((0, 0), (0, δ)) = upper ret.K branch rate (curve crit (δ ^ 2)) := by
          simpa [scaledPar, curve] using hsup hp
        have ha2 : nf.A ((0, 0), (0, -δ)) = conj (upper ret.K branch rate (curve crit (δ ^ 2))) := by
          simpa [scaledPar, curve] using hnslo (neg_lt_zero.mpr hp)
        rw [ha1] at h1u ⊢; rw [ha2] at h2u ⊢
        exact hfl_conj _ _ _ hF2 h1u h2u
  have hg_O : (fun δ : ℝ => g δ - cf.cubic) =O[𝓝 (0 : ℝ)] fun δ => δ ^ 2 := by
    simpa [hg_0] using (contDiffAt_even_sub_isBigO_sq hg_cd hg_even).2
  have hasymp : (fun eps : ℝ =>
      firstLyapunov (step ret.K (curve crit eps)) (branch (curve crit eps))
        (upper ret.K branch rate (curve crit eps)) - cf.cubic) =O[𝓝[>] (0 : ℝ)] fun eps => eps := by
    have hsqrt_t : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hg_O.comp_tendsto hsqrt_t).congr'
      (by
        filter_upwards [eventually_mem_nhdsWithin,
          hsqrt_t.eventually hexact,
          hsqrt_t.eventually (ht_cp.eventually nf.specUpper)] with eps he h_ex h_sup
        have hpos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr he
        have heq1 := h_ex hpos.ne'
        have heq2 : nf.A ((0, 0), (0, Real.sqrt eps)) = upper ret.K branch rate (curve crit eps) := by
          simpa [scaledPar, curve, Real.sq_sqrt he.le] using h_sup hpos
        rw [Real.sq_sqrt he.le, heq2] at heq1
        exact congrArg (fun x => x - cf.cubic) heq1.symm)
      (by
        filter_upwards [eventually_mem_nhdsWithin] with eps he
        exact Real.sq_sqrt he.le)
  exact ⟨⟨nf, ψ, Cstar, H, κ, hψ_cd, hCstar_cd, hH_sm, hκ_sm, hψ_sol, hψ_z, fun _ => rfl,
    hψ_dI, hCstar_dI, hCstar_par, hH_0, hκ_0, hexact, hasymp⟩⟩

end ToralFSN
