module

public import ToralFSN.Implicit
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff
namespace ToralFSN

set_option linter.unusedSectionVars false

variable {E F P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Hadamard quotient along the last real coordinate. -/
def hadamardDiv (f : E × ℝ → F) (p : E × ℝ) : F :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ f (p.1, s * p.2) (0, 1)

private lemma mem_ball_scale {x₀ : E} {r s : ℝ} {p : E × ℝ}
    (hp : dist p (x₀, 0) < r / 2) (hr : 0 < r) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
    (p.1, s * p.2) ∈ Metric.ball (x₀, 0) r := by
  rw [Set.uIcc_of_le zero_le_one] at hs
  rw [Prod.dist_eq] at hp
  rw [Metric.mem_ball, Prod.dist_eq]
  refine max_lt (((le_max_left _ _).trans_lt hp).trans (half_lt_self hr)) ?_
  have h2 : |p.2| < r / 2 := by
    simpa [dist_zero_right, Real.norm_eq_abs] using (le_max_right _ _).trans_lt hp
  simp only [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
  calc s * |p.2| ≤ 1 * |p.2| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
    _ = |p.2| := one_mul _
    _ < r / 2 := h2
    _ < r := half_lt_self hr

private lemma mem_ball_neg_scale {x₀ : E} {r s : ℝ} {p : E × ℝ}
    (hp : dist p (x₀, 0) < r / 2) (hr : 0 < r) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
    (p.1, -(s * p.2)) ∈ Metric.ball (x₀, 0) r := by
  have := mem_ball_scale hp hr hs
  rw [Metric.mem_ball, Prod.dist_eq] at this ⊢
  simpa [dist_zero_right, Real.norm_eq_abs, abs_neg] using this

private lemma mem_ball_sqrt_arg {p₀ : E} {ρ : ℝ} {q : E × ℝ}
    (h1 : dist q.1 p₀ < ρ / 2) (hpos : 0 < q.2) (h2 : q.2 < (ρ / 2) ^ 2) (hρ : 0 < ρ) :
    (q.1, Real.sqrt q.2) ∈ Metric.ball (p₀, 0) ρ := by
  rw [Metric.mem_ball, Prod.dist_eq]
  refine max_lt (h1.trans (half_lt_self hρ)) ?_
  simp only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt q.2 < Real.sqrt ((ρ / 2) ^ 2) := Real.sqrt_lt_sqrt hpos.le h2
    _ = ρ / 2 := Real.sqrt_sq (half_pos hρ).le
    _ < ρ := half_lt_self hρ

private lemma smooth_of_contDiffOn_top {U : Set E} {g : E → F} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) : SmoothNear g x := by
  filter_upwards [hU.mem_nhds hx] with p hp
  exact contDiffAt_infty.mpr fun n => (hg.contDiffAt (hU.mem_nhds hp)).of_le (by exact_mod_cast le_top)

theorem smoothDiv {f : E × ℝ → F} {x₀ : E}
    (hs : SmoothNear f (x₀, 0)) (hz : ∀ᶠ x in 𝓝 x₀, f (x, 0) = 0) :
    SmoothNear (hadamardDiv f) (x₀, 0) ∧
    (∀ᶠ p in 𝓝 (x₀, 0), f p = p.2 • hadamardDiv f p) ∧
    (∀ᶠ x in 𝓝 x₀, hadamardDiv f (x, 0) = fderiv ℝ f (x, 0) (0, 1)) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hs
  let u : Set (E × ℝ) := Metric.ball (x₀, 0) (r / 2)
  have hu_open : IsOpen u := Metric.isOpen_ball
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun p : E × ℝ => fun s : ℝ => fderiv ℝ f (p.1, s * p.2) (0, 1)))
      (u ×ˢ Set.uIcc (0 : ℝ) 1) := by
    intro q hq
    have hfat : ContDiffAt ℝ ∞ f (q.1.1, q.2 * q.1.2) :=
      hball (mem_ball_scale (Metric.mem_ball.mp hq.1) hr hq.2)
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) (q.1.1, q.2 * q.1.2) := hfat.fderiv_right (by simp)
    have harg : ContDiffAt ℝ ∞ (fun w : (E × ℝ) × ℝ => (w.1.1, w.2 * w.1.2)) q :=
      contDiffAt_fst.fst.prodMk (contDiffAt_snd.mul contDiffAt_fst.snd)
    exact (((hfd.comp q harg).clm_apply contDiffAt_const).of_le
      (by simp : ((⊤ : ℕ∞) : ℕ∞ω) ≤ ∞)).contDiffWithinAt
  have hsm_on : ContDiffOn ℝ (⊤ : ℕ∞) (hadamardDiv f) u :=
    hF.parametric_intervalIntegral hu_open
  have hsm : SmoothNear (hadamardDiv f) (x₀, 0) :=
    smooth_of_contDiffOn_top hu_open (Metric.mem_ball_self (half_pos hr)) hsm_on
  have hfac : ∀ᶠ p in 𝓝 (x₀, 0), f p = p.2 • hadamardDiv f p := by
    filter_upwards [hu_open.mem_nhds (Metric.mem_ball_self (half_pos hr)),
      (continuous_fst.tendsto (x₀, 0)).eventually hz] with p hp hzp
    let φ : ℝ → F := fun s => f (p.1, s * p.2)
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt φ (p.2 • fderiv ℝ f (p.1, s * p.2) (0, 1)) s := by
      intro s hs'
      have hfat : ContDiffAt ℝ ∞ f (p.1, s * p.2) :=
        hball (mem_ball_scale (Metric.mem_ball.mp hp) hr hs')
      have hmul : HasDerivAt (fun t : ℝ => t * p.2) p.2 s := by
        simpa using (hasDerivAt_id' s).mul_const p.2
      have hinner : HasDerivAt (fun t : ℝ => (p.1, t * p.2)) ((0 : E), p.2) s :=
        (hasDerivAt_const s p.1).prodMk hmul
      have hcomp := (hfat.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hinner
      have heq : fderiv ℝ f (p.1, s * p.2) (0, p.2) =
          p.2 • fderiv ℝ f (p.1, s * p.2) (0, 1) := by
        rw [show ((0 : E), p.2) = p.2 • ((0 : E), (1 : ℝ)) by ext <;> simp, map_smul]
      rwa [heq] at hcomp
    have hcont : ContinuousOn (fun s : ℝ => p.2 • fderiv ℝ f (p.1, s * p.2) (0, 1))
        (Set.uIcc 0 1) := by
      intro s hs'
      have hfat : ContDiffAt ℝ ∞ f (p.1, s * p.2) :=
        hball (mem_ball_scale (Metric.mem_ball.mp hp) hr hs')
      have hfd := (hfat.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt
      have harg : ContinuousAt (fun t : ℝ => (p.1, t * p.2)) s := by fun_prop
      have h1 : ContinuousAt (fun t : ℝ => fderiv ℝ f (p.1, t * p.2) (0, 1)) s :=
        (hfd.comp_of_eq harg rfl).clm_apply continuousAt_const
      exact (continuousAt_const.smul h1).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    rw [intervalIntegral.integral_smul] at hftc
    rw [hadamardDiv]
    simpa [φ, hzp] using hftc.symm
  have hval : ∀ᶠ x in 𝓝 x₀, hadamardDiv f (x, 0) = fderiv ℝ f (x, 0) (0, 1) :=
    Eventually.of_forall fun x => by simp [hadamardDiv]
  exact ⟨hsm, hfac, hval⟩

/-- Symmetry preservation of the Hadamard quotient. -/
theorem hadamardDiv_neg_eq {f : E × ℝ → F} {x₀ : E}
    (hs : SmoothNear f (x₀, 0)) (heven : ∀ᶠ p in 𝓝 (x₀, 0), f (p.1, -p.2) = f p) :
    ∀ᶠ p in 𝓝 (x₀, 0), hadamardDiv f (p.1, -p.2) = -hadamardDiv f p := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hs.and heven.eventually_nhds)
  refine Metric.eventually_nhds_iff.mpr ⟨r / 2, half_pos hr, fun p hp => ?_⟩
  unfold hadamardDiv
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s hs' => ?_
  have hpt := hball (mem_ball_scale hp hr hs')
  have hm := hball (mem_ball_neg_scale hp hr hs')
  let flip : E × ℝ →L[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).prod (-(ContinuousLinearMap.snd ℝ E ℝ))
  have hcomp : HasFDerivAt (fun q : E × ℝ => f (q.1, -q.2))
      ((fderiv ℝ f (p.1, -(s * p.2))).comp flip) (p.1, s * p.2) :=
    (hm.1.differentiableAt (by simp)).hasFDerivAt.comp (p.1, s * p.2) flip.hasFDerivAt
  have hpt_f := (hpt.1.differentiableAt (by simp)).hasFDerivAt
  have heq := hcomp.unique (hpt_f.congr_of_eventuallyEq hpt.2)
  have happ := DFunLike.congr_fun heq (0, 1)
  have hflip : flip (0, 1) = (0, -1) := by ext <;> simp [flip]
  rw [ContinuousLinearMap.comp_apply, hflip,
    show ((0 : E), (-1 : ℝ)) = -((0 : E), (1 : ℝ)) by ext <;> simp, map_neg] at happ
  dsimp only
  rw [show s * -p.2 = -(s * p.2) by ring]
  exact (neg_eq_iff_eq_neg.mpr happ.symm).symm

theorem hadamardDiv_even_of_odd {f : E × ℝ → F} {x₀ : E}
    (hs : SmoothNear f (x₀, 0)) (hodd : ∀ᶠ p in 𝓝 (x₀, 0), f (p.1, -p.2) = -f p) :
    ∀ᶠ p in 𝓝 (x₀, 0), hadamardDiv f (p.1, -p.2) = hadamardDiv f p := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hs.and hodd.eventually_nhds)
  refine Metric.eventually_nhds_iff.mpr ⟨r / 2, half_pos hr, fun p hp => ?_⟩
  unfold hadamardDiv
  refine intervalIntegral.integral_congr fun s hs' => ?_
  have hpt := hball (mem_ball_scale hp hr hs')
  have hm := hball (mem_ball_neg_scale hp hr hs')
  let flip : E × ℝ →L[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).prod (-(ContinuousLinearMap.snd ℝ E ℝ))
  have hcomp : HasFDerivAt (fun q : E × ℝ => f (q.1, -q.2))
      ((fderiv ℝ f (p.1, -(s * p.2))).comp flip) (p.1, s * p.2) :=
    (hm.1.differentiableAt (by simp)).hasFDerivAt.comp (p.1, s * p.2) flip.hasFDerivAt
  have hneg : HasFDerivAt (fun q : E × ℝ => -f q) (-(fderiv ℝ f (p.1, s * p.2))) (p.1, s * p.2) :=
    (hpt.1.differentiableAt (by simp)).hasFDerivAt.neg
  have heq := hcomp.unique (hneg.congr_of_eventuallyEq hpt.2)
  have happ := DFunLike.congr_fun heq (0, 1)
  have hflip : flip (0, 1) = (0, -1) := by ext <;> simp [flip]
  rw [ContinuousLinearMap.comp_apply, hflip,
    show ((0 : E), (-1 : ℝ)) = -((0 : E), (1 : ℝ)) by ext <;> simp,
    map_neg, neg_apply] at happ
  dsimp only
  rw [show s * -p.2 = -(s * p.2) by ring]
  exact neg_inj.mp happ

/-- Even smooth decomposition: `f(p, x) = f(p, 0) + x^2 • h(p, x)` with `h` smooth and even. -/
theorem smoothDiv_even {f : E × ℝ → F} {x₀ : E}
    (hs : SmoothNear f (x₀, 0)) (heven : ∀ᶠ p in 𝓝 (x₀, 0), f (p.1, -p.2) = f p) :
    ∃ h : E × ℝ → F, SmoothNear h (x₀, 0) ∧
      (∀ᶠ p in 𝓝 (x₀, 0), h (p.1, -p.2) = h p) ∧
      (∀ᶠ p in 𝓝 (x₀, 0), f p = f (p.1, 0) + (p.2 ^ 2) • h p) := by
  let f₀ : E × ℝ → F := fun p => f p - f (p.1, 0)
  have hf₀_sm : SmoothNear f₀ (x₀, 0) := by
    have hproj : Tendsto (fun p : E × ℝ => (p.1, (0 : ℝ))) (𝓝 (x₀, 0)) (𝓝 (x₀, 0)) :=
      (continuous_fst.prodMk continuous_const).tendsto _
    filter_upwards [hs, hproj.eventually hs] with p hp1 hp2
    exact hp1.sub (hp2.comp p (contDiffAt_fst.prodMk contDiffAt_const))
  have hf₀_ev : ∀ᶠ p in 𝓝 (x₀, 0), f₀ (p.1, -p.2) = f₀ p := by
    filter_upwards [heven] with p hp; simp [f₀, hp]
  obtain ⟨hg_sm, hg_fac, _⟩ := smoothDiv hf₀_sm (Eventually.of_forall fun x => by simp [f₀])
  let g := hadamardDiv f₀
  have hg_odd : ∀ᶠ p in 𝓝 (x₀, 0), g (p.1, -p.2) = -g p := hadamardDiv_neg_eq hf₀_sm hf₀_ev
  have hg_zero : ∀ᶠ x in 𝓝 x₀, g (x, 0) = 0 := by
    have hslice : Tendsto (fun x : E => (x, (0 : ℝ))) (𝓝 x₀) (𝓝 (x₀, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [hslice.eventually hg_odd] with x hx
    simp only [neg_zero] at hx
    have h2 : (2 : ℝ) • g (x, 0) = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hx
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  obtain ⟨hh_sm, hh_fac, _⟩ := smoothDiv hg_sm hg_zero
  refine ⟨hadamardDiv g, hh_sm, hadamardDiv_even_of_odd hg_sm hg_odd, ?_⟩
  filter_upwards [hg_fac, hh_fac] with p hp1 hp2
  change f p - f (p.1, 0) = p.2 • hadamardDiv f₀ p at hp1
  change hadamardDiv f₀ p = p.2 • hadamardDiv g p at hp2
  rw [hp2, smul_smul, ← pow_two] at hp1
  exact eq_add_of_sub_eq' hp1

/-- Helper for finite-order regularity in `s = x^2`: `s^(m/2) r(p, √s)` for `s > 0`, `0` otherwise. -/
def halfPow (m : ℕ) (r : E × ℝ → F) (q : E × ℝ) : F :=
  if 0 < q.2 then (Real.sqrt q.2) ^ m • r (q.1, Real.sqrt q.2) else 0

private lemma norm_halfPow_le {m : ℕ} {r : E × ℝ → F} {C : ℝ} {q : E × ℝ}
    (hC : 0 ≤ C) (hb : 0 < q.2 → ‖r (q.1, Real.sqrt q.2)‖ ≤ C) :
    ‖halfPow m r q‖ ≤ C * |q.2| ^ ((m : ℝ) / 2) := by
  unfold halfPow
  split_ifs with hs
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq : (Real.sqrt q.2) ^ m = |q.2| ^ ((m : ℝ) / 2) := by
      rw [abs_of_pos hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
      congr 1; ring
    rw [hsq, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hb hs) (by positivity)
  · rw [norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)

private lemma exists_norm_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → F} {x₀ : V} (hf : SmoothNear f x₀) :
    ∃ C > 0, ∀ᶠ x in 𝓝 x₀, ‖f x‖ ≤ C := by
  refine ⟨‖f x₀‖ + 1, by positivity, ?_⟩
  filter_upwards [hf.atBase.continuousAt.eventually (Metric.ball_mem_nhds (f x₀) zero_lt_one)] with x hx
  have hx' : ‖f x - f x₀‖ < 1 := by rwa [dist_eq_norm] at hx
  linarith [norm_sub_norm_le (f x) (f x₀)]

private lemma hasFDerivAt_halfPow_zero {m : ℕ} (hm : 3 ≤ m) {r : E × ℝ → F} {p₀ : E}
    (hr : SmoothNear r (p₀, 0)) :
    ∀ᶠ p in 𝓝 p₀, HasFDerivAt (halfPow m r) (0 : E × ℝ →L[ℝ] F) (p, 0) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_bound hr
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  refine Metric.eventually_nhds_iff.mpr ⟨ρ / 2, half_pos hρ, fun p hp => ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [halfPow, lt_irrefl, ↓reduceIte, zero_apply, sub_zero]
  have hδ : 0 < min (ρ / 2) ((ρ / 2) ^ 2) := lt_min (half_pos hρ) (by positivity)
  have hO : (fun h : E × ℝ => halfPow m r ((p, 0) + h)) =O[𝓝 0]
      (fun h : E × ℝ => ‖h‖ ^ ((m : ℝ) / 2)) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    refine Metric.eventually_nhds_iff.mpr ⟨min (ρ / 2) ((ρ / 2) ^ 2), hδ, fun h hh => ?_⟩
    rw [dist_zero_right, Prod.norm_def] at hh
    have hh1 : ‖h.1‖ < ρ / 2 := ((le_max_left _ _).trans_lt hh).trans_le (min_le_left _ _)
    have hh2 : |h.2| < (ρ / 2) ^ 2 := by
      simpa [Real.norm_eq_abs] using ((le_max_right _ _).trans_lt hh).trans_le (min_le_right _ _)
    have hb : 0 < ((p, (0 : ℝ)) + h).2 →
        ‖r (((p, (0 : ℝ)) + h).1, Real.sqrt ((p, (0 : ℝ)) + h).2)‖ ≤ C := by
      intro hpos
      have hd1 : dist (p + h.1) p₀ < ρ / 2 + ρ / 2 := by
        calc dist (p + h.1) p₀ ≤ dist (p + h.1) p + dist p p₀ := dist_triangle _ _ _
          _ = ‖h.1‖ + dist p p₀ := by simp [dist_eq_norm]
          _ < ρ / 2 + ρ / 2 := add_lt_add hh1 hp
      rw [add_halves] at hd1
      apply hball
      rw [Prod.dist_eq]
      refine max_lt hd1 ?_
      simp only [zero_add, Prod.snd_add, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hpos' : 0 < h.2 := by simpa using hpos
      calc Real.sqrt h.2 < Real.sqrt ((ρ / 2) ^ 2) := Real.sqrt_lt_sqrt hpos'.le (abs_lt.mp hh2).2
        _ = ρ / 2 := Real.sqrt_sq (half_pos hρ).le
        _ < ρ := half_lt_self hρ
    have hn := norm_halfPow_le (m := m) (r := r) (q := (p, (0 : ℝ)) + h) hCpos.le hb
    simp only [Prod.snd_add, zero_add] at hn
    calc ‖halfPow m r ((p, 0) + h)‖ ≤ C * |h.2| ^ ((m : ℝ) / 2) := hn
      _ ≤ C * ‖h‖ ^ ((m : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
            (by simpa [Real.norm_eq_abs] using norm_snd_le h) (by positivity)) hCpos.le
      _ = C * |‖h‖ ^ ((m : ℝ) / 2)| := by rw [abs_of_nonneg (by positivity)]
  have ho : (fun h : E × ℝ => ‖h‖ ^ ((m : ℝ) / 2)) =o[𝓝 0] (fun h : E × ℝ => h) := by
    have hm_gt : (1 : ℝ) < (m : ℝ) / 2 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hpow : (0 : ℝ) < (m : ℝ) / 2 - 1 := sub_pos.mpr hm_gt
    have hev : ∀ᶠ h : E × ℝ in 𝓝 0, ‖h‖ ^ ((m : ℝ) / 2 - 1) ≤ c := by
      have ht1 : Tendsto (fun h : E × ℝ => ‖h‖) (𝓝 0) (𝓝 0) := by
        simpa [norm_zero] using (continuous_norm (E := E × ℝ)).continuousAt.tendsto (x := 0)
      have ht2 : Tendsto (fun x : ℝ => x ^ ((m : ℝ) / 2 - 1)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow hpow.ne'] using
          (Real.continuousAt_rpow_const 0 ((m : ℝ) / 2 - 1) (.inr hpow.le)).tendsto
      exact (ht2.comp ht1).eventually (Iic_mem_nhds hc)
    filter_upwards [hev] with h hh
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _), norm_norm]
    by_cases hz : ‖h‖ = 0
    · simp [hz, Real.zero_rpow (by linarith : (m : ℝ) / 2 ≠ 0)]
    · have hpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have hsplit : ‖h‖ ^ ((m : ℝ) / 2) = ‖h‖ ^ ((m : ℝ) / 2 - 1) * ‖h‖ := by
        rw [← Real.rpow_add_one hpos.ne']; ring_nf
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hh hpos.le
  exact hO.trans_isLittleO ho

private lemma hasFDerivAt_halfPow_pos {m : ℕ} (hm : 2 ≤ m) {r : E × ℝ → F} {q : E × ℝ}
    (hs : 0 < q.2) (hr : ContDiffAt ℝ ∞ r (q.1, Real.sqrt q.2)) :
    HasFDerivAt (halfPow m r)
      (((Real.sqrt q.2) ^ m •
          ((fderiv ℝ r (q.1, Real.sqrt q.2)).comp (ContinuousLinearMap.inl ℝ E ℝ))).comp
            (ContinuousLinearMap.fst ℝ E ℝ) +
       (ContinuousLinearMap.snd ℝ E ℝ).smulRight
         (((m : ℝ) / 2) • ((Real.sqrt q.2) ^ (m - 2) • r (q.1, Real.sqrt q.2)) +
          ((1 / 2 : ℝ) • ((Real.sqrt q.2) ^ (m - 1) • fderiv ℝ r (q.1, Real.sqrt q.2) (0, 1))))) q := by
  have heq : halfPow m r =ᶠ[𝓝 q] fun w => (Real.sqrt w.2) ^ m • r (w.1, Real.sqrt w.2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hs] with w hw
    simp [halfPow, hw]
  have hsqrt : HasFDerivAt (fun w : E × ℝ => Real.sqrt w.2)
      ((1 / (2 * Real.sqrt q.2)) • ContinuousLinearMap.snd ℝ E ℝ) q := by
    have hs_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt q.2)) q.2 := by
      have hd := Real.hasDerivAt_rpow_const (x := q.2) (p := (1 / 2 : ℝ)) (Or.inl hs.ne')
      have heq_fn : (fun x : ℝ => x ^ (1 / 2 : ℝ)) = Real.sqrt :=
        funext fun x => (Real.sqrt_eq_rpow x).symm
      rw [heq_fn] at hd
      convert hd using 1
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hs.le,
        ← Real.sqrt_eq_rpow]
      ring
    have hd := hs_d.comp_hasFDerivAt q (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt
    refine hd.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
    simp [smul_eq_mul, one_div]
  have hpow : HasFDerivAt (fun w : E × ℝ => (Real.sqrt w.2) ^ m)
      (((m : ℝ) * (Real.sqrt q.2) ^ (m - 1) * (1 / (2 * Real.sqrt q.2))) •
        ContinuousLinearMap.snd ℝ E ℝ) q := by
    have hpd : ∀ n : ℕ, HasDerivAt (fun x : ℝ => x ^ n) ((n : ℝ) * (Real.sqrt q.2) ^ (n - 1)) (Real.sqrt q.2) := by
      intro n
      have hi := hasDerivAt_id' (Real.sqrt q.2)
      induction n with
      | zero => simpa using hasDerivAt_const (Real.sqrt q.2) (1 : ℝ)
      | succ n ih =>
        have hmul := ih.mul hi
        refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [pow_succ])).congr_deriv ?_
        cases n with
        | zero => simp
        | succ k => simp [pow_succ]; ring
    have hd := (hpd m).comp_hasFDerivAt q hsqrt
    refine hd.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
    simp [mul_assoc, mul_comm, mul_left_comm]
  have harg : HasFDerivAt (fun w : E × ℝ => (w.1, Real.sqrt w.2))
      ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ) +
       (ContinuousLinearMap.inr ℝ E ℝ).comp ((1 / (2 * Real.sqrt q.2)) • ContinuousLinearMap.snd ℝ E ℝ)) q := by
    have hd := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.prodMk hsqrt
    refine hd.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
    simp [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  have hsm := hpow.smul ((hr.differentiableAt (by simp)).hasFDerivAt.comp q harg)
  refine (hsm.congr_of_eventuallyEq heq).congr_fderiv ?_
  have hsq_pos : 0 < Real.sqrt q.2 := Real.sqrt_pos.mpr hs
  have hcancel : (m : ℝ) * (Real.sqrt q.2) ^ (m - 1) * (1 / (2 * Real.sqrt q.2)) =
      (m : ℝ) / 2 * (Real.sqrt q.2) ^ (m - 2) := by
    have hp : (Real.sqrt q.2) ^ (m - 1) = (Real.sqrt q.2) ^ (m - 2) * Real.sqrt q.2 := by
      rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
    rw [hp]; field_simp [hsq_pos.ne']
  have hcancel2 : (Real.sqrt q.2) ^ m * (1 / (2 * Real.sqrt q.2)) =
      (1 / 2 : ℝ) * (Real.sqrt q.2) ^ (m - 1) := by
    have hp : (Real.sqrt q.2) ^ m = (Real.sqrt q.2) ^ (m - 1) * Real.sqrt q.2 := by
      rw [← pow_succ, show m - 1 + 1 = m by omega]
    rw [hp]; field_simp [hsq_pos.ne']
  apply ContinuousLinearMap.ext
  rintro ⟨v₁, v₂⟩
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Function.comp_apply, map_add, map_smul, smul_add, smul_smul, hcancel, hcancel2]
  have hvec : (fderiv ℝ r (q.1, Real.sqrt q.2)) (0, v₂) =
      v₂ • (fderiv ℝ r (q.1, Real.sqrt q.2)) (0, 1) := by
    rw [show ((0 : E), v₂) = v₂ • ((0 : E), (1 : ℝ)) by ext <;> simp, map_smul]
  rw [hvec, smul_smul, smul_eq_mul, add_assoc]
  congr 1
  rw [add_comm]
  congr 1 <;> (congr 1; ring)

private lemma halfPow_continuousAt_zero {m : ℕ} (hm : 1 ≤ m) {r : E × ℝ → F} {p₀ : E}
    (hr : SmoothNear r (p₀, 0)) :
    ∀ᶠ q in 𝓝 (p₀, 0), ContinuousAt (halfPow m r) q := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_bound hr
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hC.and hr)
  let δ := min (ρ / 2) ((ρ / 2) ^ 2)
  have hδ : 0 < δ := lt_min (half_pos hρ) (by positivity)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun q hq => ?_⟩
  rw [Prod.dist_eq] at hq
  rcases lt_trichotomy q.2 0 with hneg | hzeq | hpos
  · have hce : halfPow m r =ᶠ[𝓝 q] 0 := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hneg] with w hw
      simp [halfPow, not_lt.mpr hw.le]
    exact continuousAt_const.congr hce.symm
  · have hq0 : halfPow m r q = 0 := by simp [halfPow, hzeq]
    rw [ContinuousAt, hq0, Metric.tendsto_nhds]
    intro ε hε
    have hmpos : (0 : ℝ) < (m : ℝ) / 2 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hη : 0 < (ε / C) ^ (2 / (m : ℝ)) := Real.rpow_pos_of_pos (div_pos hε hCpos) _
    have hball_nhd : ∀ᶠ z in 𝓝 q, dist z (p₀, 0) < δ :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Prod.dist_eq] using hq)
    have hsnd_nhd : ∀ᶠ z : E × ℝ in 𝓝 q, |z.2| < (ε / C) ^ (2 / (m : ℝ)) :=
      (continuous_abs.comp continuous_snd).continuousAt.eventually
        (gt_mem_nhds (by simpa [hzeq] using hη))
    filter_upwards [hball_nhd, hsnd_nhd] with z hz hzs
    rw [dist_zero_right]
    have hb : 0 < z.2 → ‖r (z.1, Real.sqrt z.2)‖ ≤ C := fun hzp => by
      rw [Prod.dist_eq] at hz
      have h1 := ((le_max_left _ _).trans_lt hz).trans_le (min_le_left _ _)
      have h2 : z.2 < (ρ / 2) ^ 2 := by
        simpa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hzp] using
          ((le_max_right _ _).trans_lt hz).trans_le (min_le_right _ _)
      exact (hball (mem_ball_sqrt_arg h1 hzp h2 hρ)).1
    have hpow_lt : |z.2| ^ ((m : ℝ) / 2) < ε / C := by
      have := Real.rpow_lt_rpow (abs_nonneg z.2) hzs hmpos
      rwa [← Real.rpow_mul (div_pos hε hCpos).le,
        show (2 / (m : ℝ)) * ((m : ℝ) / 2) = 1 by field_simp [(by positivity : (m : ℝ) ≠ 0)],
        Real.rpow_one] at this
    calc ‖halfPow m r z‖ ≤ C * |z.2| ^ ((m : ℝ) / 2) := norm_halfPow_le hCpos.le hb
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hpow_lt hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  · have h1 := ((le_max_left _ _).trans_lt hq).trans_le (min_le_left _ _)
    have h2 : q.2 < (ρ / 2) ^ 2 := by
      simpa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hpos] using
        ((le_max_right _ _).trans_lt hq).trans_le (min_le_right _ _)
    have harg := mem_ball_sqrt_arg h1 hpos h2 hρ
    have hce : halfPow m r =ᶠ[𝓝 q] fun z => (Real.sqrt z.2) ^ m • r (z.1, Real.sqrt z.2) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hpos] with z hz
      simp [halfPow, hz]
    have hpair_ct : ContinuousAt (fun z : E × ℝ => (z.1, Real.sqrt z.2)) q :=
      continuous_fst.continuousAt.prodMk (Real.continuous_sqrt.continuousAt.comp continuous_snd.continuousAt)
    have hsq_ct : ContinuousAt (fun z : E × ℝ => (Real.sqrt z.2) ^ m) q :=
      (Real.continuous_sqrt.continuousAt.comp continuous_snd.continuousAt).pow m
    have hr_ct : ContinuousAt (fun z : E × ℝ => r (z.1, Real.sqrt z.2)) q :=
      (hball harg).2.continuousAt.comp_of_eq hpair_ct rfl
    exact (hsq_ct.smul hr_ct).congr hce.symm

/-- `halfPow m r` is locally `C^k` near `(p₀, 0)` whenever `2 * k < m`. -/
theorem halfPow_contDiffAt : ∀ (k m : ℕ) (_ : 2 * k < m)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r : E × ℝ → F} {p₀ : E},
    SmoothNear r (p₀, 0) → ∀ᶠ q in 𝓝 (p₀, 0), ContDiffAt ℝ k (halfPow m r) q
  | 0, m, hm, _, _, _, _, _, _, _, r, p₀, hr => by
    filter_upwards [(halfPow_continuousAt_zero (m := m) (by omega) hr).eventually_nhds] with q hq
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨{z | ContinuousAt (halfPow m r) z}, hq, fun z hz => hz.continuousWithinAt⟩
  | k + 1, m, hm, E, F, _, _, _, _, _, r, p₀, hr => by
    have h1_sm : SmoothNear (fun q => (fderiv ℝ r q).comp (ContinuousLinearMap.inl ℝ E ℝ)) (p₀, 0) :=
      hr.mono fun q hq => (hq.fderiv_right (by simp)).clm_comp contDiffAt_const
    have h2_sm : SmoothNear (fun q => fderiv ℝ r q (0, 1)) (p₀, 0) :=
      hr.mono fun q hq => (hq.fderiv_right (by simp)).clm_apply contDiffAt_const
    have ih1 := halfPow_contDiffAt k m (by omega) h1_sm
    have ih2 := halfPow_contDiffAt k (m - 2) (by omega) hr
    have ih3 := halfPow_contDiffAt k (m - 1) (by omega) h2_sm
    have hd_zero := hasFDerivAt_halfPow_zero (m := m) (by omega) hr
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hr
    let dFun : E × ℝ → (E × ℝ →L[ℝ] F) := fun q =>
      (halfPow m (fun w => (fderiv ℝ r w).comp (ContinuousLinearMap.inl ℝ E ℝ)) q).comp
        (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.snd ℝ E ℝ).smulRight
        (((m : ℝ) / 2) • halfPow (m - 2) r q +
         ((1 / 2 : ℝ) • halfPow (m - 1) (fun w => fderiv ℝ r w (0, 1)) q))
    have hd_sm : ∀ᶠ q in 𝓝 (p₀, 0), ContDiffAt ℝ k dFun q := by
      filter_upwards [ih1, ih2, ih3] with q h1 h2 h3
      have ha : ContDiffAt ℝ k
          (fun w => (halfPow m (fun u => (fderiv ℝ r u).comp (ContinuousLinearMap.inl ℝ E ℝ)) w).comp
            (ContinuousLinearMap.fst ℝ E ℝ)) q :=
        h1.clm_comp contDiffAt_const
      have hb : ContDiffAt ℝ k
          (fun w => (ContinuousLinearMap.snd ℝ E ℝ).smulRight
            (((m : ℝ) / 2) • halfPow (m - 2) r w +
             ((1 / 2 : ℝ) • halfPow (m - 1) (fun u => fderiv ℝ r u (0, 1)) w))) q :=
        (ContinuousLinearMap.smulRightL ℝ (E × ℝ) F (ContinuousLinearMap.snd ℝ E ℝ)).contDiff.contDiffAt.comp q
          ((contDiffAt_const.smul h2).add (contDiffAt_const.smul h3))
      exact ha.add hb
    have hfd : ∀ᶠ q in 𝓝 (p₀, 0), HasFDerivAt (halfPow m r) (dFun q) q := by
      obtain ⟨δ, hδ, hzero⟩ := Metric.eventually_nhds_iff.mp hd_zero
      refine Metric.eventually_nhds_iff.mpr ⟨min (min δ (ρ / 2)) ((ρ / 2) ^ 2),
        lt_min (lt_min hδ (half_pos hρ)) (by positivity), fun q hq => ?_⟩
      rw [Prod.dist_eq] at hq
      rcases lt_trichotomy q.2 0 with hneg | hzeq | hpos
      · have h0 : halfPow m r =ᶠ[𝓝 q] 0 := by
          filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hneg] with w hw
          simp [halfPow, not_lt.mpr hw.le]
        have hd0 : dFun q = 0 := by simp [dFun, halfPow, not_lt.mpr hneg.le]
        rw [hd0]
        exact (hasFDerivAt_const (0 : F) q).congr_of_eventuallyEq h0
      · have hp_mem : dist q.1 p₀ < δ :=
          ((le_max_left _ _).trans_lt hq).trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have hd0 : dFun q = 0 := by simp [dFun, halfPow, hzeq]
        rw [hd0, show q = (q.1, 0) from Prod.ext rfl hzeq]
        exact hzero hp_mem
      · have h1 := ((le_max_left _ _).trans_lt hq).trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have h2 : q.2 < (ρ / 2) ^ 2 := by
          simpa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hpos] using
            ((le_max_right _ _).trans_lt hq).trans_le (min_le_right _ _)
        have harg := mem_ball_sqrt_arg h1 hpos h2 hρ
        have hpos_d := hasFDerivAt_halfPow_pos (m := m) (by omega) hpos (hball harg)
        have hdeq : dFun q =
            ((Real.sqrt q.2) ^ m •
              ((fderiv ℝ r (q.1, Real.sqrt q.2)).comp (ContinuousLinearMap.inl ℝ E ℝ))).comp
                (ContinuousLinearMap.fst ℝ E ℝ) +
            (ContinuousLinearMap.snd ℝ E ℝ).smulRight
              (((m : ℝ) / 2) • ((Real.sqrt q.2) ^ (m - 2) • r (q.1, Real.sqrt q.2)) +
               ((1 / 2 : ℝ) • ((Real.sqrt q.2) ^ (m - 1) • fderiv ℝ r (q.1, Real.sqrt q.2) (0, 1)))) := by
          simp [dFun, halfPow, hpos]
        rw [hdeq]
        exact hpos_d
    obtain ⟨η, hη, hη_sub⟩ := Metric.eventually_nhds_iff.mp (hfd.and hd_sm)
    refine Metric.eventually_nhds_iff.mpr ⟨η, hη, fun q hq => ?_⟩
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by norm_cast, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨dFun, ⟨Metric.ball (p₀, 0) η, Metric.isOpen_ball.mem_nhds hq, fun w hw => (hη_sub hw).1⟩,
      (hη_sub hq).2⟩

/-- Finite-order Whitney theorem for smooth even functions: `g(p, x^2) = f(p, x)` with `g` locally `C^k`. -/
theorem even_square_contDiff (k : ℕ) {f : E × ℝ → F} {x₀ : E}
    (hs : SmoothNear f (x₀, 0)) (heven : ∀ᶠ p in 𝓝 (x₀, 0), f (p.1, -p.2) = f p) :
    ∃ g : E × ℝ → F, (∀ᶠ q in 𝓝 (x₀, 0), ContDiffAt ℝ k g q) ∧
      (∀ᶠ p in 𝓝 (x₀, 0), g (p.1, p.2 ^ 2) = f p) := by
  have iter : ∀ n : ℕ, ∃ (a : Fin n → E → F) (r : E × ℝ → F),
      (∀ j, SmoothNear (a j) x₀) ∧ SmoothNear r (x₀, 0) ∧
      (∀ᶠ p in 𝓝 (x₀, 0), r (p.1, -p.2) = r p) ∧
      (∀ᶠ p in 𝓝 (x₀, 0), f p = (∑ j : Fin n, (p.2 ^ (2 * j.val)) • a j p.1) +
        (p.2 ^ (2 * n)) • r p) := by
    intro n
    induction n with
    | zero =>
      exact ⟨Fin.elim0, f, fun j => j.elim0, hs, heven, Eventually.of_forall fun _ => by simp⟩
    | succ n ih =>
      obtain ⟨a, r, ha, hr, hrev, hdecomp⟩ := ih
      obtain ⟨h, hh_sm, hh_ev, hh_eq⟩ := smoothDiv_even hr hrev
      refine ⟨Fin.snoc a (fun p => r (p, 0)), h, ?_, hh_sm, hh_ev, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last]
          have hslice : Tendsto (fun x : E => (x, (0 : ℝ))) (𝓝 x₀) (𝓝 (x₀, 0)) :=
            (continuous_id.prodMk continuous_const).tendsto _
          filter_upwards [hslice.eventually hr] with x hx
          exact hx.comp x (contDiffAt_id.prodMk contDiffAt_const)
        · intro i; simp only [Fin.snoc_castSucc]; exact ha i
      · filter_upwards [hdecomp, hh_eq] with p hp1 hp2
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
        rw [hp1, hp2, smul_add, smul_smul, ← pow_add, show 2 * n + 2 = 2 * (n + 1) by ring, add_assoc]
  obtain ⟨a, r, ha, hr, hrev, hdecomp⟩ := iter (k + 1)
  let g : E × ℝ → F := fun q =>
    (∑ j : Fin (k + 1), (q.2 ^ j.val) • a j q.1) + halfPow (2 * (k + 1)) r q
  refine ⟨g, ?_, ?_⟩
  · have hhp := halfPow_contDiffAt k (2 * (k + 1)) (by omega) hr
    have hsum : ∀ᶠ q in 𝓝 (x₀, 0),
        ContDiffAt ℝ k (fun w : E × ℝ => ∑ j : Fin (k + 1), (w.2 ^ j.val) • a j w.1) q := by
      filter_upwards [(continuous_fst.tendsto (x₀, 0)).eventually (eventually_all.mpr ha)] with q hq
      exact ContDiffAt.sum fun j _ =>
        ((contDiffAt_snd.pow j.val).smul ((hq j).comp q contDiffAt_fst)).of_le (by simp)
    filter_upwards [hsum, hhp] with q h1 h2
    exact h1.add h2
  · filter_upwards [hdecomp, hrev] with p hp hrev1
    simp only [g, halfPow]
    have hsum_eq : ∑ j : Fin (k + 1), ((p.2 ^ 2) ^ j.val) • a j p.1 =
        ∑ j : Fin (k + 1), (p.2 ^ (2 * j.val)) • a j p.1 := by
      congr 1 with j; rw [← pow_mul]
    rw [hsum_eq, hp]
    congr 1
    by_cases h0 : p.2 = 0
    · simp [h0]
    · simp only [ite_eq_left (sq_pos_of_ne_zero h0), Real.sqrt_sq_eq_abs]
      have hre : r (p.1, |p.2|) = r p := by
        rcases le_or_gt 0 p.2 with hge | hlt
        · rw [abs_of_nonneg hge]
        · rw [abs_of_neg hlt]; exact hrev1
      rw [hre]
      congr 1
      have : |p.2| ^ (2 * (k + 1)) = (|p.2| ^ 2) ^ (k + 1) := by rw [pow_mul]
      rw [this, sq_abs, ← pow_mul]

/-- Rotation-invariant smooth function on `ℂ × P` descends to a `C^k` function of `(p, ‖w‖^2)`. -/
theorem rotInv_square_contDiff (k : ℕ) {f : ℂ × P → F} {p₀ : P}
    (hs : SmoothNear f (0, p₀))
    (hinv : ∀ᶠ q in 𝓝 ((0 : ℂ), p₀), ∀ t : ℝ, f (Complex.exp (Complex.I * t) * q.1, q.2) = f q) :
    ∃ g : P × ℝ → F, (∀ᶠ q in 𝓝 (p₀, 0), ContDiffAt ℝ k g q) ∧
      (∀ᶠ q in 𝓝 ((0 : ℂ), p₀), g (q.2, ‖q.1‖ ^ 2) = f q) := by
  let fR : P × ℝ → F := fun q => f ((q.2 : ℂ), q.1)
  have hswap : Tendsto (fun q : P × ℝ => ((q.2 : ℂ), q.1)) (𝓝 (p₀, 0)) (𝓝 (0, p₀)) := by
    have : Continuous (fun q : P × ℝ => ((q.2 : ℂ), q.1)) := by fun_prop
    simpa using this.tendsto (p₀, 0)
  have hsmR : SmoothNear fR (p₀, 0) := by
    filter_upwards [hswap.eventually hs] with q hq
    exact hq.comp q ((Complex.ofRealCLM.contDiff.contDiffAt.comp q contDiffAt_snd).prodMk contDiffAt_fst)
  have hevR : ∀ᶠ q in 𝓝 (p₀, 0), fR (q.1, -q.2) = fR q := by
    filter_upwards [hswap.eventually hinv] with q hq
    have := hq Real.pi
    have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    simp only [fR, hexp, neg_one_mul, Complex.ofReal_neg] at this ⊢
    exact this
  obtain ⟨g, hg_sm, hg_eq⟩ := even_square_contDiff k hsmR hevR
  refine ⟨g, hg_sm, ?_⟩
  have htoR : Tendsto (fun q : ℂ × P => (q.2, ‖q.1‖)) (𝓝 (0, p₀)) (𝓝 (p₀, 0)) := by
    have : Continuous (fun q : ℂ × P => (q.2, ‖q.1‖)) := by fun_prop
    simpa using this.tendsto (0, p₀)
  filter_upwards [htoR.eventually hg_eq, hinv] with q hq hi
  have hrot : f ((‖q.1‖ : ℂ), q.2) = f q := by
    have := hi (-q.1.arg)
    have hmul : Complex.exp (Complex.I * ((-q.1.arg : ℝ) : ℂ)) * q.1 = (‖q.1‖ : ℂ) := by
      have hp := Complex.norm_mul_exp_arg_mul_I q.1
      calc Complex.exp (Complex.I * ((-q.1.arg : ℝ) : ℂ)) * q.1
          = Complex.exp (-(q.1.arg * Complex.I)) * ((‖q.1‖ : ℂ) * Complex.exp (q.1.arg * Complex.I)) := by
              rw [hp]; congr 2; push_cast; ring
        _ = (‖q.1‖ : ℂ) * (Complex.exp (-(q.1.arg * Complex.I)) * Complex.exp (q.1.arg * Complex.I)) := by ring
        _ = (‖q.1‖ : ℂ) := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rwa [hmul] at this
  simpa [fR, hrot] using hq

/-- Rotation-equivariant smooth function on `ℂ × P` factors as `w * A(p, ‖w‖^2)` with `A` locally `C^k`. -/
theorem rotEquiv_square_contDiff (k : ℕ) {f : ℂ × P → ℂ} {p₀ : P}
    (hs : SmoothNear f (0, p₀))
    (heq : ∀ᶠ q in 𝓝 ((0 : ℂ), p₀),
      ∀ t : ℝ, f (Complex.exp (Complex.I * t) * q.1, q.2) = Complex.exp (Complex.I * t) * f q) :
    ∃ A : P × ℝ → ℂ, (∀ᶠ q in 𝓝 (p₀, 0), ContDiffAt ℝ k A q) ∧
      (∀ᶠ q in 𝓝 ((0 : ℂ), p₀), q.1 * A (q.2, ‖q.1‖ ^ 2) = f q) := by
  let fR : P × ℝ → ℂ := fun q => f ((q.2 : ℂ), q.1)
  have hswap : Tendsto (fun q : P × ℝ => ((q.2 : ℂ), q.1)) (𝓝 (p₀, 0)) (𝓝 (0, p₀)) := by
    have : Continuous (fun q : P × ℝ => ((q.2 : ℂ), q.1)) := by fun_prop
    simpa using this.tendsto (p₀, 0)
  have hsmR : SmoothNear fR (p₀, 0) := by
    filter_upwards [hswap.eventually hs] with q hq
    exact hq.comp q ((Complex.ofRealCLM.contDiff.contDiffAt.comp q contDiffAt_snd).prodMk contDiffAt_fst)
  have hoddR : ∀ᶠ q in 𝓝 (p₀, 0), fR (q.1, -q.2) = -fR q := by
    filter_upwards [hswap.eventually heq] with q hq
    have := hq Real.pi
    have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    simp only [fR, hexp, neg_one_mul, Complex.ofReal_neg] at this ⊢
    exact this
  have hzeroR : ∀ᶠ p in 𝓝 p₀, fR (p, 0) = 0 := by
    have hslice : Tendsto (fun p : P => (p, (0 : ℝ))) (𝓝 p₀) (𝓝 (p₀, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [hslice.eventually hoddR] with p hp
    simp only [neg_zero] at hp
    have : (2 : ℂ) * fR (p, 0) = 0 := by linear_combination hp
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  obtain ⟨hh_sm, hh_fac, _⟩ := smoothDiv hsmR hzeroR
  have hh_ev : ∀ᶠ q in 𝓝 (p₀, 0), hadamardDiv fR (q.1, -q.2) = hadamardDiv fR q :=
    hadamardDiv_even_of_odd hsmR hoddR
  obtain ⟨A, hA_sm, hA_eq⟩ := even_square_contDiff k hh_sm hh_ev
  refine ⟨A, hA_sm, ?_⟩
  have htoR : Tendsto (fun q : ℂ × P => (q.2, ‖q.1‖)) (𝓝 (0, p₀)) (𝓝 (p₀, 0)) := by
    have : Continuous (fun q : ℂ × P => (q.2, ‖q.1‖)) := by fun_prop
    simpa using this.tendsto (0, p₀)
  filter_upwards [htoR.eventually hA_eq, htoR.eventually hh_fac, heq] with q hA hfac hi
  rw [hA]
  by_cases hw : q.1 = 0
  · have hq0 : q = (0, q.2) := Prod.ext hw rfl
    rw [hq0] at hi ⊢
    simp only [zero_mul, norm_zero, Complex.ofReal_zero]
    have hpi : f (0, q.2) = -f (0, q.2) := by
      have := hi Real.pi
      have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by
        rw [mul_comm, Complex.exp_pi_mul_I]
      simpa only [hexp, mul_zero, neg_one_mul] using this
    exact (mul_eq_zero.mp (show (2 : ℂ) * f (0, q.2) = 0 by
      calc (2 : ℂ) * f (0, q.2) = f (0, q.2) + f (0, q.2) := two_mul _
        _ = f (0, q.2) + (-f (0, q.2)) := by nth_rw 2 [hpi]
        _ = 0 := add_neg_cancel _)).resolve_left (by norm_num) |>.symm
  · have hmul : Complex.exp (Complex.I * (q.1.arg : ℂ)) * (‖q.1‖ : ℂ) = q.1 := by
      have hp := Complex.norm_mul_exp_arg_mul_I q.1
      rw [mul_comm (Complex.exp _) _, mul_comm Complex.I _]
      exact hp
    have hA_val : (‖q.1‖ : ℂ) * hadamardDiv fR (q.2, ‖q.1‖) = f ((‖q.1‖ : ℂ), q.2) := by
      simpa [fR, Complex.real_smul] using hfac.symm
    have hinv : Complex.exp (Complex.I * ((-q.1.arg : ℝ) : ℂ)) * q.1 = (‖q.1‖ : ℂ) := by
      have h1 : Complex.exp (Complex.I * ((-q.1.arg : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (q.1.arg : ℂ)) * (‖q.1‖ : ℂ)) = (‖q.1‖ : ℂ) := by
        rw [← mul_assoc, ← Complex.exp_add,
          show Complex.I * ((-q.1.arg : ℝ) : ℂ) + Complex.I * (q.1.arg : ℂ) = 0 by push_cast; ring,
          Complex.exp_zero, one_mul]
      rwa [hmul] at h1
    have hrot := hi (-q.1.arg)
    rw [hinv] at hrot
    calc q.1 * hadamardDiv fR (q.2, ‖q.1‖)
        = (Complex.exp (Complex.I * (q.1.arg : ℂ)) * (‖q.1‖ : ℂ)) * hadamardDiv fR (q.2, ‖q.1‖) := by
            rw [hmul]
      _ = Complex.exp (Complex.I * (q.1.arg : ℂ)) * f ((‖q.1‖ : ℂ), q.2) := by rw [mul_assoc, hA_val]
      _ = Complex.exp (Complex.I * (q.1.arg : ℂ)) * (Complex.exp (Complex.I * ((-q.1.arg : ℝ) : ℂ)) * f q) := by
            rw [hrot]
      _ = f q := by
            rw [← mul_assoc, ← Complex.exp_add,
              show Complex.I * (q.1.arg : ℂ) + Complex.I * ((-q.1.arg : ℝ) : ℂ) = 0 by push_cast; ring,
              Complex.exp_zero, one_mul]

/-- If `f u = O(‖u‖^(d+1))` near `0`, then all diagonal iterated derivatives of order `≤ d` vanish. -/
theorem diag_iteratedFDeriv_zero_of_isBigO {f : E → F} {d : ℕ}
    (hs : SmoothNear f 0) (hb : f =O[𝓝 (0 : E)] fun u => ‖u‖ ^ (d + 1)) :
    ∀ k ≤ d, ∀ u : E, iteratedFDeriv ℝ k f 0 (fun _ => u) = 0 := by
  obtain ⟨C, hCpos, hC⟩ := hb.exists_pos
  have hcont_rem : ContinuousAt (fun x : E => ‖iteratedFDeriv ℝ (d + 1) f x‖) 0 :=
    (hs.atBase.continuousAt_iteratedFDeriv (by simp : ((d + 1 : ℕ) : ℕ∞ω) ≤ ∞)).norm
  obtain ⟨M, hMpos, hM⟩ : ∃ M > 0, ∀ᶠ x in 𝓝 (0 : E), ‖iteratedFDeriv ℝ (d + 1) f x‖ ≤ M := by
    refine ⟨‖iteratedFDeriv ℝ (d + 1) f 0‖ + 1, by positivity, ?_⟩
    filter_upwards [hcont_rem.eventually (gt_mem_nhds (lt_add_one _))] with x hx
    exact hx.le
  have hzero_all : ∀ u : E, ∀ k ≤ d, iteratedFDeriv ℝ k f 0 (fun _ => u) = 0 := by
    intro u
    have hline : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun t : ℝ => t • u) := by fun_prop
      simpa using this.tendsto 0
    have hsm_t : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ ∞ f (t • u) := hline.eventually hs
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hsm_t.and ((hline.eventually hC.bound).and (hline.eventually hM)))
    let poly : ℕ → F := fun k => (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f 0 (fun _ => u)
    have hrem_bd : ∀ t : ℝ, 0 < t → t < δ →
        ‖∑ j ∈ Finset.range (d + 1), (t ^ j) • poly j‖ ≤
          (C + (d.factorial : ℝ)⁻¹ * M) * ‖u‖ ^ (d + 1) * t ^ (d + 1) := by
      intro t ht htd
      have hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ((d : ℕ∞ω) + 1) f (0 + s • (t • u)) := by
        intro s hs'
        have hm : dist (s * t) 0 < δ := by
          rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs'.1, abs_of_pos ht]
          exact (mul_le_of_le_one_left ht.le hs'.2).trans_lt htd
        rw [zero_add, smul_smul]
        exact (hball hm).1.of_le (by simp)
      have ht_eq := map_add_eq_sum_add_integral_iteratedFDeriv (n := d) hsub
      rw [zero_add] at ht_eq
      have hsum_eq : ∑ j ∈ Finset.range (d + 1),
          (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j f 0 (fun _ => t • u) =
          ∑ j ∈ Finset.range (d + 1), (t ^ j) • poly j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hhom := (iteratedFDeriv ℝ j f 0).map_smul_univ (fun _ => t) (fun _ => u)
        simp only [Finset.prod_const, Finset.card_fin] at hhom
        rw [hhom, smul_smul, smul_smul]
        congr 1; ring
      rw [hsum_eq] at ht_eq
      have hsub_eq : ∑ j ∈ Finset.range (d + 1), (t ^ j) • poly j =
          f (t • u) - (d.factorial : ℝ)⁻¹ • ∫ s in (0 : ℝ)..1,
            (1 - s) ^ d • iteratedFDeriv ℝ (d + 1) f (0 + s • (t • u)) (fun _ => t • u) :=
        eq_sub_of_add_eq ht_eq.symm
      rw [hsub_eq]
      have ht_mem : dist t 0 < δ := by rwa [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]
      have hfb : ‖f (t • u)‖ ≤ C * ‖u‖ ^ (d + 1) * t ^ (d + 1) := by
        have := (hball ht_mem).2.1
        simp only [norm_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow,
          abs_of_nonneg (by positivity : 0 ≤ t ^ (d + 1) * ‖u‖ ^ (d + 1))] at this
        calc ‖f (t • u)‖ ≤ C * (t ^ (d + 1) * ‖u‖ ^ (d + 1)) := this
          _ = C * ‖u‖ ^ (d + 1) * t ^ (d + 1) := by ring
      have hpoint : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          ‖(1 - s) ^ d • iteratedFDeriv ℝ (d + 1) f (0 + s • (t • u)) (fun _ => t • u)‖ ≤
            M * ‖u‖ ^ (d + 1) * t ^ (d + 1) := by
        intro s hs'
        rw [Set.uIcc_of_le zero_le_one] at hs'
        have hm : dist (s * t) 0 < δ := by
          rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs'.1, abs_of_pos ht]
          exact (mul_le_of_le_one_left ht.le hs'.2).trans_lt htd
        rw [zero_add, smul_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (by linarith [hs'.2]) _)]
        have h1d : (1 - s) ^ d ≤ 1 := pow_le_one₀ (by linarith [hs'.2]) (by linarith [hs'.1])
        have hml := (iteratedFDeriv ℝ (d + 1) f ((s * t) • u)).le_opNorm (fun _ => t • u)
        simp only [Finset.prod_const, Finset.card_fin, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht, mul_pow] at hml
        have hbd := mul_le_mul_of_nonneg_right (hball hm).2.2 (by positivity : 0 ≤ (t ^ (d + 1) * ‖u‖ ^ (d + 1)))
        calc (1 - s) ^ d * ‖iteratedFDeriv ℝ (d + 1) f ((s * t) • u) (fun _ => t • u)‖
            ≤ 1 * (M * (t ^ (d + 1) * ‖u‖ ^ (d + 1))) :=
              mul_le_mul h1d (hml.trans hbd) (norm_nonneg _) zero_le_one
          _ = M * ‖u‖ ^ (d + 1) * t ^ (d + 1) := by ring
      have hint_bd : ‖(d.factorial : ℝ)⁻¹ • ∫ s in (0 : ℝ)..1,
          (1 - s) ^ d • iteratedFDeriv ℝ (d + 1) f (0 + s • (t • u)) (fun _ => t • u)‖ ≤
          (d.factorial : ℝ)⁻¹ * M * ‖u‖ ^ (d + 1) * t ^ (d + 1) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hni := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ‖u‖ ^ (d + 1) * t ^ (d + 1))
          (fun s hs' => hpoint s (Set.uIoc_subset_uIcc hs'))
        simp only [sub_zero, abs_one, mul_one] at hni
        calc (d.factorial : ℝ)⁻¹ * _ ≤ (d.factorial : ℝ)⁻¹ * (M * ‖u‖ ^ (d + 1) * t ^ (d + 1)) :=
              mul_le_mul_of_nonneg_left hni (by positivity)
          _ = _ := by ring
      exact (norm_sub_le _ _).trans ((add_le_add hfb hint_bd).trans_eq (by ring))
    have hpoly_zero : ∀ k ≤ d, poly k = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hkd
        have hsum_tail : ∀ t : ℝ, ∑ j ∈ Finset.range (d + 1), (t ^ j) • poly j =
            (t ^ k) • (poly k + ∑ j ∈ Finset.Ico (k + 1) (d + 1), (t ^ (j - k)) • poly j) := by
          intro t
          rw [smul_add, Finset.smul_sum]
          have hlow : ∀ j ∈ Finset.range k, (t ^ j) • poly j = 0 := fun j hj => by
            have hjk : j < k := Finset.mem_range.mp hj
            rw [ih j hjk (by omega), smul_zero]
          have hsplit : Finset.range (d + 1) =
              Finset.range k ∪ ({k} ∪ Finset.Ico (k + 1) (d + 1)) := by
            ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
          rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
              simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hj1 hj2; omega),
            Finset.sum_eq_zero hlow, zero_add,
            Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
              simp only [Finset.mem_singleton, Finset.mem_Ico] at hj1 hj2; omega),
            Finset.sum_singleton]
          refine congrArg (t ^ k • poly k + ·) (Finset.sum_congr rfl fun j hj => ?_)
          rw [smul_smul (t ^ k) (t ^ (j - k)) (poly j), ← pow_add, show k + (j - k) = j by
            have := (Finset.mem_Ico.mp hj).1; omega]
        let tail : ℝ → F := fun t => poly k + ∑ j ∈ Finset.Ico (k + 1) (d + 1), (t ^ (j - k)) • poly j
        have htend : Tendsto tail (𝓝[>] 0) (𝓝 (poly k)) := by
          have hct : Continuous tail := by
            unfold tail
            fun_prop
          have hval : tail 0 = poly k := by
            simp only [tail]
            suffices ∑ j ∈ Finset.Ico (k + 1) (d + 1), ((0 : ℝ) ^ (j - k)) • poly j = 0 by
              rw [this, add_zero]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hpos : j - k ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
            simp [zero_pow hpos]
          rw [← hval]
          exact hct.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        let K := (C + (d.factorial : ℝ)⁻¹ * M) * ‖u‖ ^ (d + 1)
        have hbd_tail : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖tail t‖ ≤ K * t ^ (d + 1 - k) := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with t ht htd
          have htd' : t < δ := by simpa [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht] using htd
          have hr := hrem_bd t ht htd'
          rw [hsum_tail t, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht k)] at hr
          have hpow_eq : t ^ (d + 1) = t ^ k * t ^ (d + 1 - k) := by
            rw [← pow_add, show k + (d + 1 - k) = d + 1 by omega]
          rw [show K * t ^ (d + 1) = t ^ k * (K * t ^ (d + 1 - k)) by rw [hpow_eq]; ring] at hr
          exact le_of_mul_le_mul_left hr (pow_pos ht k)
        have hlim0 : Tendsto (fun t : ℝ => K * t ^ (d + 1 - k)) (𝓝[>] 0) (𝓝 0) := by
          have hct : ContinuousAt (fun t : ℝ => K * t ^ (d + 1 - k)) 0 := by fun_prop
          have hne : d + 1 - k ≠ 0 := by omega
          have hval : K * (0 : ℝ) ^ (d + 1 - k) = 0 := by simp [zero_pow hne]
          exact (hval ▸ hct.tendsto).mono_left nhdsWithin_le_nhds
        have hle0 : ‖poly k‖ ≤ 0 := le_of_tendsto_of_tendsto htend.norm hlim0 hbd_tail
        exact norm_le_zero_iff.mp hle0
    intro k hk
    have := hpoly_zero k hk
    simp only [poly, smul_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at this
    exact this.resolve_left (Nat.factorial_ne_zero k)
  exact fun k hk u => hzero_all u k hk

end ToralFSN
