module

public import Passage24.Statement
public import Passage24.Proof.AdaptedCoords
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth clamps, Landau–Kolmogorov interpolation, and height coordinates for Theorem 2.4

Shared analytical helpers for `InwardGraphs.lean`, `CentralTransverse.lean`,
and `OutwardContinuation.lean`:
1. `C^∞` monotone transition `ramp`, symmetric bump `bumpIcc`, smooth clamp `clampIcc`,
   upper clamp `clampUpper`, and bounded exponential extension `deltaExt`.
2. Landau–Kolmogorov `C^{1,1}` derivative interpolation on a 1D segment and on a
   finite-dimensional box/quadrant, plus `C^1` uniform limit of uniformly `C^{1,1}` maps.
3. Weighted height coordinates `(x, z, M)` from `AdaptedCoords.exists_adapted_family`,
   exact increments `(p, g, q)` of `(eq:increments)`, and quantitative inverse `step_inv`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Passage24.Proof

/-! ### 1. `C^∞` clamps and bounded exponential extension from `expNegInvGlue` -/

/-- `C^∞` monotone transition `0 → 1` on `[0, 1]`. -/
def pRamp (t : ℝ) : ℝ :=
  expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1 - t))

lemma pRamp_den_pos (t : ℝ) : 0 < expNegInvGlue t + expNegInvGlue (1 - t) := by
  by_cases ht : t ≤ 0
  · have h1 : 0 < expNegInvGlue (1 - t) := expNegInvGlue.pos_of_pos (by linarith only [ht])
    linarith only [h1, expNegInvGlue.nonneg t]
  · push Not at ht
    have h1 : 0 < expNegInvGlue t := expNegInvGlue.pos_of_pos ht
    linarith only [h1, expNegInvGlue.nonneg (1 - t)]

lemma pRamp_contDiff : ContDiff ℝ ∞ pRamp :=
  (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).div
    ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).add
      ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)))
    (fun t => (pRamp_den_pos t).ne')

lemma pRamp_of_nonpos {t : ℝ} (ht : t ≤ 0) : pRamp t = 0 := by
  simp [pRamp, expNegInvGlue.zero_of_nonpos ht]

lemma pRamp_of_one_le {t : ℝ} (ht : 1 ≤ t) : pRamp t = 1 := by
  have h0 : expNegInvGlue (1 - t) = 0 := expNegInvGlue.zero_of_nonpos (by linarith only [ht])
  have hpos : 0 < expNegInvGlue t := expNegInvGlue.pos_of_pos (by linarith only [ht])
  simp [pRamp, h0, hpos.ne']

lemma pRamp_mem_Icc (t : ℝ) : pRamp t ∈ Icc (0 : ℝ) 1 := by
  have ha := expNegInvGlue.nonneg t
  have hb := expNegInvGlue.nonneg (1 - t)
  have hd := pRamp_den_pos t
  exact ⟨div_nonneg ha hd.le, (div_le_one hd).mpr (by linarith only [hb])⟩

lemma pRamp_monotone : Monotone pRamp := by
  intro t₁ t₂ hle
  have h1 := expNegInvGlue.monotone hle
  have h2 := expNegInvGlue.monotone (show 1 - t₂ ≤ 1 - t₁ by linarith only [hle])
  have ha₁ := expNegInvGlue.nonneg t₁
  have hb₂ := expNegInvGlue.nonneg (1 - t₂)
  dsimp only [pRamp]
  rw [div_le_div_iff₀ (pRamp_den_pos t₁) (pRamp_den_pos t₂)]
  nlinarith only [h1, h2, ha₁, hb₂]

/-- `C^∞` bump equal to `1` on `[a, b]` and `0` outside `(a - δ, b + δ)`. -/
def bumpIcc (a b δ t : ℝ) : ℝ :=
  pRamp ((t - (a - δ)) / δ) * (1 - pRamp ((t - b) / δ))

lemma bumpIcc_contDiff (a b δ : ℝ) : ContDiff ℝ ∞ (bumpIcc a b δ) :=
  (pRamp_contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
    (contDiff_const.sub (pRamp_contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)))

lemma bumpIcc_mem_Icc (a b δ t : ℝ) : bumpIcc a b δ t ∈ Icc (0 : ℝ) 1 := by
  have h1 := pRamp_mem_Icc ((t - (a - δ)) / δ)
  have h2 := pRamp_mem_Icc ((t - b) / δ)
  exact ⟨mul_nonneg h1.1 (by linarith only [h2.2]),
    (mul_le_mul h1.2 (by linarith only [h2.1]) (by linarith only [h2.2]) zero_le_one).trans_eq
      (mul_one 1)⟩

lemma bumpIcc_eq_one {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc a b) : bumpIcc a b δ t = 1 := by
  have h1 : 1 ≤ (t - (a - δ)) / δ := (one_le_div hδ).mpr (by linarith only [ht.1])
  have h2 : (t - b) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [ht.2]) hδ.le
  simp [bumpIcc, pRamp_of_one_le h1, pRamp_of_nonpos h2]

lemma bumpIcc_eq_zero_of_le {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a - δ) : bumpIcc a b δ t = 0 := by
  have h1 : (t - (a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [ht]) hδ.le
  simp [bumpIcc, pRamp_of_nonpos h1]

lemma bumpIcc_eq_zero_of_ge {a b δ t : ℝ} (hδ : 0 < δ) (ht : b + δ ≤ t) : bumpIcc a b δ t = 0 := by
  have h2 : 1 ≤ (t - b) / δ := (one_le_div hδ).mpr (by linarith only [ht])
  simp [bumpIcc, pRamp_of_one_le h2]

/-- `C^∞` clamp equal to `t` on `[a, b]`, bounded in `[a - δ, b + δ]`, with derivative in `[0, 1]`. -/
def clampIcc (a b δ t : ℝ) : ℝ :=
  a + ∫ s in a..t, bumpIcc a b δ s

lemma clampIcc_contDiff (a b δ : ℝ) : ContDiff ℝ ∞ (clampIcc a b δ) := by
  have hcont : Continuous (bumpIcc a b δ) := (bumpIcc_contDiff a b δ).continuous
  have hd : ∀ t : ℝ, HasDerivAt (clampIcc a b δ) (bumpIcc a b δ t) t := fun t => by
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable a t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont.continuousAt
    exact hftc.const_add a
  exact contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,
    by rw [show deriv (clampIcc a b δ) = bumpIcc a b δ from funext fun t => (hd t).deriv]
       exact bumpIcc_contDiff a b δ⟩

lemma clampIcc_hasDerivAt (a b δ t : ℝ) : HasDerivAt (clampIcc a b δ) (bumpIcc a b δ t) t := by
  have hcont : Continuous (bumpIcc a b δ) := (bumpIcc_contDiff a b δ).continuous
  exact (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable a t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt).const_add a

lemma clampIcc_eq_self {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc a b) : clampIcc a b δ t = t := by
  have heq : ∫ s in a..t, bumpIcc a b δ s = ∫ s in a..t, (1 : ℝ) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      exact bumpIcc_eq_one hδ ⟨hs.1, hs.2.trans ht.2⟩
  rw [clampIcc, heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

lemma clampIcc_mem_Icc {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (t : ℝ) :
    clampIcc a b δ t ∈ Icc (a - δ) (b + δ) := by
  have hcont : Continuous (bumpIcc a b δ) := (bumpIcc_contDiff a b δ).continuous
  constructor
  · by_cases ht : a ≤ t
    · have hnn : 0 ≤ ∫ s in a..t, bumpIcc a b δ s :=
        intervalIntegral.integral_nonneg ht fun s _ => (bumpIcc_mem_Icc a b δ s).1
      change a - δ ≤ a + ∫ s in a..t, bumpIcc a b δ s
      linarith only [hnn, hδ]
    · push Not at ht
      have hsub : ∫ s in t..a, bumpIcc a b δ s ≤ ∫ s in max t (a - δ)..a, (1 : ℝ) := by
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont.intervalIntegrable t (max t (a - δ)))
          (hcont.intervalIntegrable (max t (a - δ)) a)).symm
        rw [hsplit]
        have hz : ∫ s in t..max t (a - δ), bumpIcc a b δ s = 0 := by
          by_cases hle : a - δ ≤ t
          · simp [max_eq_left hle]
          · rw [max_eq_right (le_of_not_ge hle)]
            rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
              rw [uIcc_of_le (le_of_not_ge hle)] at hs
              exact bumpIcc_eq_zero_of_le hδ hs.2]
            exact intervalIntegral.integral_zero
        rw [hz, zero_add]
        exact intervalIntegral.integral_mono_on (μ := volume) (max_le ht.le (by linarith only [hδ]))
          (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
          fun s _ => (bumpIcc_mem_Icc a b δ s).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hsub
      have hflip : ∫ s in a..t, bumpIcc a b δ s = -(∫ s in t..a, bumpIcc a b δ s) :=
        intervalIntegral.integral_symm t a
      rw [clampIcc, hflip]
      linarith only [hsub, le_max_right t (a - δ)]
  · by_cases ht : t ≤ b
    · by_cases hta : a ≤ t
      · rw [clampIcc_eq_self hδ ⟨hta, ht⟩]; linarith only [ht, hδ]
      · push Not at hta
        have hnp : ∫ s in a..t, bumpIcc a b δ s ≤ 0 := by
          rw [intervalIntegral.integral_symm t a]
          have hnn : 0 ≤ ∫ s in t..a, bumpIcc a b δ s :=
            intervalIntegral.integral_nonneg hta.le fun s _ => (bumpIcc_mem_Icc a b δ s).1
          linarith only [hnn]
        change a + ∫ s in a..t, bumpIcc a b δ s ≤ b + δ
        linarith only [hnp, hab, hδ]
    · push Not at ht
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b t)).symm
      rw [clampIcc, hsplit]
      have h1 : a + ∫ s in a..b, bumpIcc a b δ s = b := by
        simpa [clampIcc] using clampIcc_eq_self hδ ⟨hab, le_rfl⟩
      rw [← add_assoc, h1]
      have htail : ∫ s in b..t, bumpIcc a b δ s ≤ ∫ s in b..min t (b + δ), (1 : ℝ) := by
        have hs2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont.intervalIntegrable b (min t (b + δ)))
          (hcont.intervalIntegrable (min t (b + δ)) t)).symm
        rw [hs2]
        have hz : ∫ s in min t (b + δ)..t, bumpIcc a b δ s = 0 := by
          by_cases hle : t ≤ b + δ
          · simp [min_eq_left hle]
          · rw [min_eq_right (le_of_not_ge hle)]
            rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
              rw [uIcc_of_le (le_of_not_ge hle)] at hs
              exact bumpIcc_eq_zero_of_ge hδ hs.1]
            exact intervalIntegral.integral_zero
        rw [hz, add_zero]
        exact intervalIntegral.integral_mono_on (μ := volume) (le_min ht.le (by linarith only [hδ]))
          (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
          fun s _ => (bumpIcc_mem_Icc a b δ s).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at htail
      linarith only [htail, min_le_right t (b + δ)]

lemma clampIcc_monotone (a b δ : ℝ) : Monotone (clampIcc a b δ) :=
  monotone_of_deriv_nonneg (fun t => (clampIcc_hasDerivAt a b δ t).differentiableAt)
    fun t => by rw [(clampIcc_hasDerivAt a b δ t).deriv]; exact (bumpIcc_mem_Icc a b δ t).1

lemma clampIcc_lipschitz (a b δ : ℝ) : ∀ t₁ t₂ : ℝ,
    |clampIcc a b δ t₁ - clampIcc a b δ t₂| ≤ |t₁ - t₂| := fun t₁ t₂ => by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := univ) (f := clampIcc a b δ) (C := 1)
    (fun t _ => (clampIcc_hasDerivAt a b δ t).differentiableAt)
    (fun t _ => by
      rw [(clampIcc_hasDerivAt a b δ t).deriv, Real.norm_eq_abs,
        abs_of_nonneg (bumpIcc_mem_Icc a b δ t).1]
      exact (bumpIcc_mem_Icc a b δ t).2)
    convex_univ (mem_univ t₂) (mem_univ t₁)
  simpa [Real.norm_eq_abs] using h

/-- `C^∞` upper clamp equal to `t` for `t ≤ a`, nondecreasing, bounded above by `a + δ`,
with derivative in `[0, 1]` equal to `0` for `t ≥ a + δ`. -/
def clampUpper (a δ t : ℝ) : ℝ :=
  a + ∫ s in a..t, (1 - pRamp ((s - a) / δ))

lemma clampUpper_hasDerivAt (a δ t : ℝ) :
    HasDerivAt (clampUpper a δ) (1 - pRamp ((t - a) / δ)) t := by
  have hcont : Continuous (fun s : ℝ => 1 - pRamp ((s - a) / δ)) :=
    continuous_const.sub (pRamp_contDiff.continuous.comp ((continuous_id.sub continuous_const).div_const δ))
  exact (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable a t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt).const_add a

lemma clampUpper_contDiff (a δ : ℝ) : ContDiff ℝ ∞ (clampUpper a δ) :=
  contDiff_infty_iff_deriv.mpr ⟨fun t => (clampUpper_hasDerivAt a δ t).differentiableAt,
    by rw [show deriv (clampUpper a δ) = fun t => 1 - pRamp ((t - a) / δ) from
         funext fun t => (clampUpper_hasDerivAt a δ t).deriv]
       exact contDiff_const.sub (pRamp_contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ))⟩

lemma clampUpper_eq_self {a δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) : clampUpper a δ t = t := by
  have heq : ∫ s in a..t, (1 - pRamp ((s - a) / δ)) = ∫ s in a..t, (1 : ℝ) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_ge ht] at hs
      rw [pRamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hs.2]) hδ.le), sub_zero]
  rw [clampUpper, heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring

lemma clampUpper_le {a δ : ℝ} (hδ : 0 < δ) (t : ℝ) : clampUpper a δ t ≤ a + δ := by
  by_cases ht : t ≤ a
  · rw [clampUpper_eq_self hδ ht]; linarith only [ht, hδ]
  · push Not at ht
    have hcont : Continuous (fun s : ℝ => 1 - pRamp ((s - a) / δ)) :=
      continuous_const.sub (pRamp_contDiff.continuous.comp ((continuous_id.sub continuous_const).div_const δ))
    have hs2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable a (min t (a + δ)))
      (hcont.intervalIntegrable (min t (a + δ)) t)).symm
    rw [clampUpper, hs2]
    have hz : ∫ s in min t (a + δ)..t, (1 - pRamp ((s - a) / δ)) = 0 := by
      by_cases hle : t ≤ a + δ
      · simp [min_eq_left hle]
      · rw [min_eq_right (le_of_not_ge hle)]
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
          rw [uIcc_of_le (le_of_not_ge hle)] at hs
          rw [pRamp_of_one_le ((one_le_div hδ).mpr (by linarith only [hs.1])), sub_self]]
        exact intervalIntegral.integral_zero
    rw [hz, add_zero]
    have hb : ∫ s in a..min t (a + δ), (1 - pRamp ((s - a) / δ)) ≤ ∫ s in a..min t (a + δ), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (μ := volume) (le_min ht.le (by linarith only [hδ]))
        (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        fun s _ => by linarith only [(pRamp_mem_Icc ((s - a) / δ)).1]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hb
    linarith only [hb, min_le_right t (a + δ)]

lemma clampUpper_monotone (a δ : ℝ) : Monotone (clampUpper a δ) :=
  monotone_of_deriv_nonneg (fun t => (clampUpper_hasDerivAt a δ t).differentiableAt)
    fun t => by
      rw [(clampUpper_hasDerivAt a δ t).deriv]
      linarith only [(pRamp_mem_Icc ((t - a) / δ)).2]

/-- Smooth nondecreasing extension `δ(λ)` of `exp λ`: equals `exp λ` for `λ ≤ log d₀`,
bounded in `(0, 2 d₀]`, with `δ'(λ) = δ(λ) * g(λ)` for `g(λ) ∈ [0, 1]`. -/
def deltaExt (d₀ lam : ℝ) : ℝ :=
  Real.exp (clampUpper (Real.log d₀) (Real.log 2) lam)

lemma deltaExt_contDiff (d₀ : ℝ) : ContDiff ℝ ∞ (deltaExt d₀) :=
  Real.contDiff_exp.comp (clampUpper_contDiff _ _)

lemma deltaExt_pos (d₀ lam : ℝ) : 0 < deltaExt d₀ lam := Real.exp_pos _

lemma deltaExt_eq_exp {d₀ lam : ℝ} (hlam : lam ≤ Real.log d₀) :
    deltaExt d₀ lam = Real.exp lam := by
  rw [deltaExt, clampUpper_eq_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hlam]

lemma deltaExt_le {d₀ : ℝ} (hd₀ : 0 < d₀) (lam : ℝ) : deltaExt d₀ lam ≤ 2 * d₀ := by
  have h := clampUpper_le (a := Real.log d₀) (δ := Real.log 2) (Real.log_pos (by norm_num)) lam
  calc deltaExt d₀ lam ≤ Real.exp (Real.log d₀ + Real.log 2) := Real.exp_le_exp.mpr h
    _ = Real.exp (Real.log d₀) * Real.exp (Real.log 2) := Real.exp_add _ _
    _ = d₀ * 2 := by rw [Real.exp_log hd₀, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ = 2 * d₀ := mul_comm _ _

lemma deltaExt_monotone (d₀ : ℝ) : Monotone (deltaExt d₀) :=
  Real.exp_monotone.comp (clampUpper_monotone _ _)

lemma deltaExt_hasDerivAt (d₀ lam : ℝ) :
    HasDerivAt (deltaExt d₀)
      (deltaExt d₀ lam * (1 - pRamp ((lam - Real.log d₀) / Real.log 2))) lam :=
  (Real.hasDerivAt_exp _).comp lam (clampUpper_hasDerivAt _ _ lam)

lemma deltaExt_deriv_nonneg (d₀ lam : ℝ) : 0 ≤ deriv (deltaExt d₀) lam := by
  rw [(deltaExt_hasDerivAt d₀ lam).deriv]
  exact mul_nonneg (deltaExt_pos d₀ lam).le
    (by linarith only [(pRamp_mem_Icc ((lam - Real.log d₀) / Real.log 2)).2])

lemma deltaExt_deriv_le (d₀ lam : ℝ) : deriv (deltaExt d₀) lam ≤ deltaExt d₀ lam := by
  rw [(deltaExt_hasDerivAt d₀ lam).deriv]
  exact mul_le_of_le_one_right (deltaExt_pos d₀ lam).le
    (by linarith only [(pRamp_mem_Icc ((lam - Real.log d₀) / Real.log 2)).1])

lemma deltaExt_second_deriv_le {d₀ : ℝ} :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ lam : ℝ, |deriv (deriv (deltaExt d₀)) lam| ≤ C₂ * deltaExt d₀ lam := by
  set g : ℝ → ℝ := fun lam => 1 - pRamp ((lam - Real.log d₀) / Real.log 2)
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_const.sub (pRamp_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hg_d_cd : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg_cd).2.continuous
  -- `deriv g` is supported on `[log d₀, log d₀ + log 2]`, hence uniformly bounded!
  have hcomp : IsCompact (Icc (Real.log d₀) (Real.log d₀ + Real.log 2)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_d_cd.continuousOn
  have hM_all : ∀ lam : ℝ, |deriv g lam| ≤ max M 0 := fun lam => by
    by_cases h1 : lam < Real.log d₀
    · have hev : g =ᶠ[𝓝 lam] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds h1) fun s hs => by
          have hs' : s < Real.log d₀ := hs
          dsimp only [g]
          rw [pRamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hs'])
            (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le), sub_zero]
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
    · by_cases h2 : Real.log d₀ + Real.log 2 < lam
      · have hev : g =ᶠ[𝓝 lam] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds h2) fun s hs => by
            have hs' : Real.log d₀ + Real.log 2 < s := hs
            dsimp only [g]
            rw [pRamp_of_one_le ((one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
              (by linarith only [hs'])), sub_self]
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
      · exact (show |deriv g lam| ≤ M by
          simpa [Real.norm_eq_abs] using hM lam ⟨le_of_not_gt h1, le_of_not_gt h2⟩).trans
          (le_max_left _ _)
  refine ⟨1 + max M 0, by linarith only [le_max_right M 0], fun lam => ?_⟩
  have hdeq : deriv (deltaExt d₀) = fun t => deltaExt d₀ t * g t :=
    funext fun t => (deltaExt_hasDerivAt d₀ t).deriv
  have hd2 : HasDerivAt (deriv (deltaExt d₀))
      ((deltaExt d₀ lam * g lam) * g lam + deltaExt d₀ lam * deriv g lam) lam := by
    rw [hdeq]
    exact (deltaExt_hasDerivAt d₀ lam).mul
      ((hg_cd.differentiable (by simp) lam).hasDerivAt)
  rw [hd2.deriv]
  have hgp := pRamp_mem_Icc ((lam - Real.log d₀) / Real.log 2)
  have hg_b : |g lam| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hgp.2])]; linarith only [hgp.1]
  have hdpos := (deltaExt_pos d₀ lam).le
  calc |(deltaExt d₀ lam * g lam) * g lam + deltaExt d₀ lam * deriv g lam|
      ≤ |deltaExt d₀ lam * g lam * g lam| + |deltaExt d₀ lam * deriv g lam| := abs_add_le _ _
    _ = deltaExt d₀ lam * (|g lam| * |g lam|) + deltaExt d₀ lam * |deriv g lam| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hdpos, mul_assoc]
    _ ≤ deltaExt d₀ lam * 1 + deltaExt d₀ lam * max M 0 :=
        add_le_add (mul_le_mul_of_nonneg_left
          ((mul_le_mul hg_b hg_b (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)) hdpos)
          (mul_le_mul_of_nonneg_left (hM_all lam) hdpos)
    _ = (1 + max M 0) * deltaExt d₀ lam := by ring

/-! ### 2. Landau–Kolmogorov `C^{1,1}` interpolation and `C^1` uniform limit -/

/-- 1D Landau–Kolmogorov inequality from FTC: if `f` is `C^1` on `[0, s]` with `|f 0|, |f s| ≤ A`
and `|f' t - f' 0| ≤ B * t`, then `|f' 0| ≤ 2 * A / s + (B / 2) * s`. -/
lemma deriv_bound_of_lip_1d {f : ℝ → ℝ} {s A B : ℝ} (hs : 0 < s)
    (hf : ∀ t ∈ Icc 0 s, HasDerivAt f (deriv f t) t)
    (hcont : ContinuousOn (deriv f) (Icc 0 s))
    (hA0 : |f 0| ≤ A) (hAs : |f s| ≤ A)
    (hB : ∀ t ∈ Icc 0 s, |deriv f t - deriv f 0| ≤ B * t) :
    |deriv f 0| ≤ 2 * A / s + (B / 2) * s := by
  have hftc : ∫ t in (0 : ℝ)..s, deriv f t = f s - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hf t (by rwa [uIcc_of_le hs.le] at ht))
      (hcont.intervalIntegrable_of_Icc hs.le)
  have hsub : ∫ t in (0 : ℝ)..s, (deriv f t - deriv f 0) = (f s - f 0) - s * deriv f 0 := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable_of_Icc hs.le)
      (continuous_const.intervalIntegrable 0 s), hftc, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
  have hint : |∫ t in (0 : ℝ)..s, (deriv f t - deriv f 0)| ≤ (B / 2) * s ^ 2 := by
    calc |∫ t in (0 : ℝ)..s, (deriv f t - deriv f 0)|
        ≤ ∫ t in (0 : ℝ)..s, |deriv f t - deriv f 0| :=
          intervalIntegral.abs_integral_le_integral_abs hs.le
      _ ≤ ∫ t in (0 : ℝ)..s, B * t :=
          intervalIntegral.integral_mono_on hs.le
            ((hcont.sub continuousOn_const).abs.intervalIntegrable_of_Icc hs.le)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 s)
            hB
      _ = (B / 2) * s ^ 2 := by
          have hid : ∫ t in (0 : ℝ)..s, t = s ^ 2 / 2 := by
            have := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun t : ℝ => t ^ 2 / 2) (f' := fun t : ℝ => t)
              (fun t _ => by
                have h := ((hasDerivAt_id' t).pow 2).mul_const (1 / 2 : ℝ)
                simpa [div_eq_mul_inv] using h.congr_deriv (by ring))
              (continuous_id.intervalIntegrable 0 s)
            simpa using this
          rw [intervalIntegral.integral_const_mul, hid]; ring
  have htri : |s * deriv f 0| ≤ |f s - f 0| + |∫ t in (0 : ℝ)..s, (deriv f t - deriv f 0)| := by
    have : s * deriv f 0 = (f s - f 0) - ∫ t in (0 : ℝ)..s, (deriv f t - deriv f 0) := by
      linarith only [hsub]
    rw [this]; exact abs_sub _ _
  have hf_diff : |f s - f 0| ≤ 2 * A := (abs_sub _ _).trans (by linarith only [hA0, hAs])
  have hmul : s * |deriv f 0| ≤ 2 * A + (B / 2) * s ^ 2 := by
    rw [← abs_of_pos hs, ← abs_mul]
    rw [abs_of_pos hs]
    exact htri.trans (add_le_add hf_diff hint)
  rw [show 2 * A / s + (B / 2) * s = (2 * A + (B / 2) * s ^ 2) / s by field_simp [hs.ne']]
  exact (le_div_iff₀' hs).mpr hmul

/-- Optimal-step Landau–Kolmogorov bound on `[0, s_max]`: if `B > 0` and `A ≥ 0`,
`|f' 0| ≤ 2 * √(A * B)` when `2 * √(A / B) ≤ s_max`, and otherwise
`|f' 0| ≤ 2 * A / s_max + (B / 2) * s_max`. -/
lemma deriv_bound_of_lip_1d_opt {f : ℝ → ℝ} {s_max A B : ℝ}
    (hs_max : 0 < s_max) (hA : 0 ≤ A) (hB_pos : 0 < B)
    (hf : ∀ t ∈ Icc 0 s_max, HasDerivAt f (deriv f t) t)
    (hcont : ContinuousOn (deriv f) (Icc 0 s_max))
    (hA_all : ∀ t ∈ Icc 0 s_max, |f t| ≤ A)
    (hB : ∀ t ∈ Icc 0 s_max, |deriv f t - deriv f 0| ≤ B * t) :
    |deriv f 0| ≤ max (2 * Real.sqrt (A * B)) (4 * A / s_max) := by
  by_cases hA0 : A = 0
  · subst hA0
    have h0 : f 0 = 0 := abs_nonpos_iff.mp (hA_all 0 ⟨le_rfl, hs_max.le⟩)
    have hle : ∀ s ∈ Ioc 0 s_max, |deriv f 0| ≤ (B / 2) * s := fun s hs => by
      have h := deriv_bound_of_lip_1d hs.1
        (fun t ht => hf t ⟨ht.1, ht.2.trans hs.2⟩)
        (hcont.mono (Icc_subset_Icc_right hs.2))
        (hA_all 0 ⟨le_rfl, hs_max.le⟩)
        (hA_all s ⟨hs.1.le, hs.2⟩)
        (fun t ht => hB t ⟨ht.1, ht.2.trans hs.2⟩)
      simpa using h
    have hzero : |deriv f 0| ≤ 0 := by
      by_contra hpos; push Not at hpos
      set s := min s_max (|deriv f 0| / B)
      have hs : s ∈ Ioc 0 s_max := ⟨lt_min hs_max (div_pos hpos hB_pos), min_le_left _ _⟩
      have h1 := hle s hs
      have h2 : (B / 2) * s ≤ |deriv f 0| / 2 := by
        calc (B / 2) * s ≤ (B / 2) * (|deriv f 0| / B) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith only [hB_pos])
          _ = |deriv f 0| / 2 := by field_simp [hB_pos.ne']
      linarith only [h1, h2, hpos]
    exact hzero.trans (by simp [Real.sqrt_zero])
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    set s_opt : ℝ := 2 * Real.sqrt (A / B)
    have hs_opt_pos : 0 < s_opt := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hA_pos hB_pos))
    by_cases hle : s_opt ≤ s_max
    · have h := deriv_bound_of_lip_1d hs_opt_pos
        (fun t ht => hf t ⟨ht.1, ht.2.trans hle⟩)
        (hcont.mono (Icc_subset_Icc_right hle))
        (hA_all 0 ⟨le_rfl, hs_max.le⟩)
        (hA_all s_opt ⟨hs_opt_pos.le, hle⟩)
        (fun t ht => hB t ⟨ht.1, ht.2.trans hle⟩)
      have heq : 2 * A / s_opt + (B / 2) * s_opt = 2 * Real.sqrt (A * B) := by
        have hsq : Real.sqrt (A / B) * Real.sqrt (A / B) = A / B :=
          Real.mul_self_sqrt (div_nonneg hA_pos.le hB_pos.le)
        have hmul : B * Real.sqrt (A / B) = Real.sqrt (A * B) := by
          rw [show B * Real.sqrt (A / B) = Real.sqrt (B ^ 2) * Real.sqrt (A / B) by
            rw [Real.sqrt_sq hB_pos.le]]
          rw [← Real.sqrt_mul (sq_nonneg B)]
          congr 1; field_simp [hB_pos.ne']
        have hdiv : A / Real.sqrt (A / B) = Real.sqrt (A * B) := by
          have hne : Real.sqrt (A / B) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hA_pos hB_pos)).ne'
          calc A / Real.sqrt (A / B) = (B * (A / B)) / Real.sqrt (A / B) := by
                congr 1; field_simp [hB_pos.ne']
            _ = (B * (Real.sqrt (A / B) * Real.sqrt (A / B))) / Real.sqrt (A / B) := by rw [hsq]
            _ = B * Real.sqrt (A / B) := by field_simp [hne]
            _ = Real.sqrt (A * B) := hmul
        dsimp only [s_opt]
        rw [show 2 * A / (2 * Real.sqrt (A / B)) = A / Real.sqrt (A / B) by field_simp, hdiv,
          show (B / 2) * (2 * Real.sqrt (A / B)) = B * Real.sqrt (A / B) by ring, hmul]
        ring
      rw [heq] at h; exact h.trans (le_max_left _ _)
    · push Not at hle
      have h := deriv_bound_of_lip_1d hs_max hf hcont
        (hA_all 0 ⟨le_rfl, hs_max.le⟩) (hA_all s_max ⟨hs_max.le, le_rfl⟩) hB
      have hB_le : (B / 2) * s_max ≤ 2 * A / s_max := by
        have hsq : s_max ^ 2 < s_opt ^ 2 := by nlinarith only [hs_max, hle]
        have hs_opt_sq : s_opt ^ 2 = 4 * A / B := by
          dsimp only [s_opt]; rw [mul_pow, Real.sq_sqrt (div_nonneg hA_pos.le hB_pos.le)]; ring
        rw [hs_opt_sq] at hsq
        have : B * s_max ^ 2 ≤ 4 * A := by
          have := (mul_lt_mul_of_pos_left hsq hB_pos)
          field_simp [hB_pos.ne'] at this; linarith only [this]
        rw [show (B / 2) * s_max = (B * s_max ^ 2) / (2 * s_max) by field_simp [hs_max.ne'],
          show 2 * A / s_max = (4 * A) / (2 * s_max) by field_simp [hs_max.ne']; ring]
        exact div_le_div_of_nonneg_right this (by linarith only [hs_max])
      have hsum : 2 * A / s_max + (B / 2) * s_max ≤ 4 * A / s_max := by
        have h2 : 2 * A / s_max + 2 * A / s_max = 4 * A / s_max := by ring
        linarith only [hB_le, h2]
      exact (h.trans hsum).trans (le_max_right _ _)

/-- Coordinate-wise Landau–Kolmogorov bound on `ℝ × ℝ × ℝ`: if a ray of length `s_max` along
each axis vector `(±1, 0, 0), (0, ±1, 0), (0, 0, ±1)` stays in `U`, then
`‖fderiv ℝ f x‖ ≤ 3 * max (2 * √(A * B)) (4 * A / s_max)`. -/
lemma norm_fderiv_le_of_lip_three {f : Three → ℝ} {U : Set Three} {x : Three}
    {s_max A B : ℝ} (hs_max : 0 < s_max) (hA : 0 ≤ A) (hB_pos : 0 < B)
    (hf : ∀ y ∈ U, DifferentiableAt ℝ f y)
    (hfd_cont : ContinuousOn (fderiv ℝ f) U)
    (hA_all : ∀ y ∈ U, |f y| ≤ A)
    (hB_lip : ∀ y ∈ U, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * ‖y - x‖)
    (hrays : ∀ v ∈ ({((1 : ℝ), (0 : ℝ), (0 : ℝ)), (-1, 0, 0), (0, 1, 0), (0, -1, 0),
        (0, 0, 1), (0, 0, -1)} : Set Three),
      (∀ t ∈ Icc 0 s_max, x + t • v ∈ U) ∨ (∀ t ∈ Icc 0 s_max, x - t • v ∈ U)) :
    ‖fderiv ℝ f x‖ ≤ 3 * max (2 * Real.sqrt (A * B)) (4 * A / s_max) := by
  set M := max (2 * Real.sqrt (A * B)) (4 * A / s_max)
  have hM_nn : 0 ≤ M := (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)).trans (le_max_left _ _)
  have hdir : ∀ v : Three, ‖v‖ = 1 →
      ((∀ t ∈ Icc 0 s_max, x + t • v ∈ U) ∨ (∀ t ∈ Icc 0 s_max, x - t • v ∈ U)) →
      |fderiv ℝ f x v| ≤ M := fun v hvn hray => by
    have hrun : ∀ w : Three, ‖w‖ = 1 → (∀ t ∈ Icc 0 s_max, x + t • w ∈ U) →
        |fderiv ℝ f x w| ≤ M := fun w hwn hseg => by
      let g : ℝ → ℝ := fun t => f (x + t • w)
      have hg_d : ∀ t ∈ Icc 0 s_max, HasDerivAt g (fderiv ℝ f (x + t • w) w) t := fun t ht => by
        have hin : HasDerivAt (fun τ : ℝ => x + τ • w) w t := by
          have := ((hasDerivAt_id' t).smul_const w).const_add x; rwa [one_smul] at this
        exact (hf (x + t • w) (hseg t ht)).hasFDerivAt.comp_hasDerivAt t hin
      have hdg_eq : ∀ t ∈ Icc 0 s_max, deriv g t = fderiv ℝ f (x + t • w) w := fun t ht =>
        (hg_d t ht).deriv
      have hdg_cont : ContinuousOn (deriv g) (Icc 0 s_max) := by
        have hmap : Continuous (fun t : ℝ => x + t • w) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hcomp : ContinuousOn (fun t : ℝ => fderiv ℝ f (x + t • w) w) (Icc 0 s_max) :=
          (hfd_cont.comp hmap.continuousOn fun t ht => hseg t ht).clm_apply continuousOn_const
        exact hcomp.congr fun t ht => hdg_eq t ht
      have hB_g : ∀ t ∈ Icc 0 s_max, |deriv g t - deriv g 0| ≤ B * t := fun t ht => by
        rw [hdg_eq t ht, hdg_eq 0 ⟨le_rfl, hs_max.le⟩, zero_smul, add_zero]
        calc |fderiv ℝ f (x + t • w) w - fderiv ℝ f x w|
            ≤ ‖fderiv ℝ f (x + t • w) - fderiv ℝ f x‖ * ‖w‖ := by
              have h := ContinuousLinearMap.le_opNorm (fderiv ℝ f (x + t • w) - fderiv ℝ f x) w
              rwa [sub_apply, Real.norm_eq_abs] at h
          _ ≤ (B * ‖x + t • w - x‖) * 1 := by
              rw [hwn]; exact mul_le_mul_of_nonneg_right (hB_lip _ (hseg t ht)) zero_le_one
          _ = B * t := by rw [mul_one, add_sub_cancel_left, norm_smul, hwn, mul_one, Real.norm_eq_abs,
              abs_of_nonneg ht.1]
      have h := deriv_bound_of_lip_1d_opt hs_max hA hB_pos
        (fun t ht => by rw [hdg_eq t ht]; exact hg_d t ht) hdg_cont
        (fun t ht => hA_all _ (hseg t ht)) hB_g
      rwa [hdg_eq 0 ⟨le_rfl, hs_max.le⟩, zero_smul, add_zero] at h
    rcases hray with hpos | hneg
    · exact hrun v hvn hpos
    · have := hrun (-v) (by rwa [norm_neg]) (fun t ht => by simpa [sub_eq_add_neg, smul_neg] using hneg t ht)
      rwa [map_neg, abs_neg] at this
  have h1 := hdir (1, 0, 0) (by simp [Prod.norm_def]) (hrays (1, 0, 0) (by simp))
  have h2 := hdir (0, 1, 0) (by simp [Prod.norm_def]) (hrays (0, 1, 0) (by simp))
  have h3 := hdir (0, 0, 1) (by simp [Prod.norm_def]) (hrays (0, 0, 1) (by simp))
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hM_nn]) fun v => ?_
  have hsp : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hsp, map_add, map_add, map_smul, map_smul, map_smul, Real.norm_eq_abs]
  have h1' : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h2' : |v.2.1| ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have h3' : |v.2.2| ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  calc |v.1 * fderiv ℝ f x (1, 0, 0) + v.2.1 * fderiv ℝ f x (0, 1, 0) +
          v.2.2 * fderiv ℝ f x (0, 0, 1)|
      ≤ |v.1 * fderiv ℝ f x (1, 0, 0) + v.2.1 * fderiv ℝ f x (0, 1, 0)| +
          |v.2.2 * fderiv ℝ f x (0, 0, 1)| := abs_add_le _ _
    _ ≤ (|v.1 * fderiv ℝ f x (1, 0, 0)| + |v.2.1 * fderiv ℝ f x (0, 1, 0)|) +
          |v.2.2 * fderiv ℝ f x (0, 0, 1)| := add_le_add_left (abs_add_le _ _) _
    _ = |v.1| * |fderiv ℝ f x (1, 0, 0)| + |v.2.1| * |fderiv ℝ f x (0, 1, 0)| +
          |v.2.2| * |fderiv ℝ f x (0, 0, 1)| := by simp only [abs_mul]
    _ ≤ ‖v‖ * M + ‖v‖ * M + ‖v‖ * M :=
        add_le_add (add_le_add (mul_le_mul h1' h1 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul h2' h2 (abs_nonneg _) (norm_nonneg _)))
          (mul_le_mul h3' h3 (abs_nonneg _) (norm_nonneg _))
    _ = 3 * M * ‖v‖ := by ring
    _ = 3 * M * ‖v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ := by rw [← hsp]

/-- Specialization to a closed quadrant `[L, ∞) × [0, ∞) × ℝ` (unbounded `s_max`!). -/
lemma norm_fderiv_le_of_lip_quadrant {f : Three → ℝ} {L A B : ℝ}
    (hA : 0 ≤ A) (hB_pos : 0 < B)
    (hf : ∀ y ∈ Ici L ×ˢ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)), DifferentiableAt ℝ f y)
    (hfd_cont : ContinuousOn (fderiv ℝ f) (Ici L ×ˢ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ))))
    (hA_all : ∀ y ∈ Ici L ×ˢ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)), |f y| ≤ A)
    (hB_lip : ∀ y ∈ Ici L ×ˢ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)),
      ∀ z ∈ Ici L ×ˢ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)),
      ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ B * ‖y - z‖)
    {x : Three} (hx : x ∈ Ici L ×ˢ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ))) :
    ‖fderiv ℝ f x‖ ≤ 6 * Real.sqrt (A * B) := by
  set s_max : ℝ := max 1 (2 * Real.sqrt (A / B))
  have hs_max : 0 < s_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h := norm_fderiv_le_of_lip_three hs_max hA hB_pos hf hfd_cont hA_all
    (fun y hy => hB_lip y hy x hx)
    (fun v hv => by
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl fun t ht => ⟨by change L ≤ x.1 + t * 1; have h : L ≤ x.1 := hx.1; linarith only [h, ht.1],
          by change 0 ≤ x.2.1 + t * 0; have h : 0 ≤ x.2.1 := hx.2.1; linarith only [h], trivial⟩
      · exact Or.inr fun t ht => ⟨by change L ≤ x.1 - t * (-1); have h : L ≤ x.1 := hx.1; linarith only [h, ht.1],
          by change 0 ≤ x.2.1 - t * 0; have h : 0 ≤ x.2.1 := hx.2.1; linarith only [h], trivial⟩
      · exact Or.inl fun t ht => ⟨by change L ≤ x.1 + t * 0; have h : L ≤ x.1 := hx.1; linarith only [h],
          by change 0 ≤ x.2.1 + t * 1; have h : 0 ≤ x.2.1 := hx.2.1; linarith only [h, ht.1], trivial⟩
      · exact Or.inr fun t ht => ⟨by change L ≤ x.1 - t * 0; have h : L ≤ x.1 := hx.1; linarith only [h],
          by change 0 ≤ x.2.1 - t * (-1); have h : 0 ≤ x.2.1 := hx.2.1; linarith only [h, ht.1], trivial⟩
      · exact Or.inl fun t ht => ⟨by change L ≤ x.1 + t * 0; have h : L ≤ x.1 := hx.1; linarith only [h],
          by change 0 ≤ x.2.1 + t * 0; have h : 0 ≤ x.2.1 := hx.2.1; linarith only [h], trivial⟩
      · exact Or.inl fun t ht => ⟨by change L ≤ x.1 + t * 0; have h : L ≤ x.1 := hx.1; linarith only [h],
          by change 0 ≤ x.2.1 + t * 0; have h : 0 ≤ x.2.1 := hx.2.1; linarith only [h], trivial⟩)
  have hopt : 4 * A / s_max ≤ 2 * Real.sqrt (A * B) := by
    by_cases hA0 : A = 0
    · subst hA0; simp
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hge : 2 * Real.sqrt (A / B) ≤ s_max := le_max_right _ _
      have hpos : 0 < 2 * Real.sqrt (A / B) := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hA_pos hB_pos))
      calc 4 * A / s_max ≤ 4 * A / (2 * Real.sqrt (A / B)) :=
            div_le_div_of_nonneg_left (by linarith only [hA_pos]) hpos hge
        _ = 2 * Real.sqrt (A * B) := by
            have hsq := Real.mul_self_sqrt (div_nonneg hA_pos.le hB_pos.le)
            have hne := (Real.sqrt_pos.mpr (div_pos hA_pos hB_pos)).ne'
            have hmul : B * Real.sqrt (A / B) = Real.sqrt (A * B) := by
              rw [show B * Real.sqrt (A / B) = Real.sqrt (B ^ 2) * Real.sqrt (A / B) by
                rw [Real.sqrt_sq hB_pos.le], ← Real.sqrt_mul (sq_nonneg B)]
              congr 1; field_simp [hB_pos.ne']
            calc 4 * A / (2 * Real.sqrt (A / B))
                = 2 * (A / Real.sqrt (A / B)) := by ring
              _ = 2 * ((B * (A / B)) / Real.sqrt (A / B)) := by congr 2; field_simp [hB_pos.ne']
              _ = 2 * ((B * (Real.sqrt (A / B) * Real.sqrt (A / B))) / Real.sqrt (A / B)) := by
                    rw [hsq]
              _ = 2 * (B * Real.sqrt (A / B)) := by field_simp [hne]
              _ = 2 * Real.sqrt (A * B) := by rw [hmul]
  rw [max_eq_left hopt] at h
  linarith only [h]

/-- On an open convex quadrant `U_open = (L, ∞) × (0, ∞) × ℝ`, a uniform limit of `C^1` functions
with uniformly `B`-Lipschitz derivatives is `C^1` with `B`-Lipschitz derivative. -/
lemma contDiffOn_one_of_uniform_lip_quadrant {f_seq : ℕ → Three → ℝ} {f : Three → ℝ}
    {L B : ℝ} (hB_pos : 0 < B)
    (hdiff : ∀ n, ∀ x ∈ Ioi L ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)), DifferentiableAt ℝ (f_seq n) x)
    (hconv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ Ioi L ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)),
      |f_seq n x - f x| ≤ ε)
    (hlip : ∀ n, ∀ x ∈ Ioi L ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)),
      ∀ y ∈ Ioi L ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)),
      ‖fderiv ℝ (f_seq n) x - fderiv ℝ (f_seq n) y‖ ≤ B * ‖x - y‖) :
    ContDiffOn ℝ 1 f (Ioi L ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
    (∀ x ∈ Ioi L ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)),
      ∀ y ∈ Ioi L ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)),
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ B * ‖x - y‖) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ Ioi L ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)),
      ‖fderiv ℝ (f_seq n) x - fderiv ℝ f x‖ ≤ ε) := by
  let Q : Set Three := Ioi L ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
  have hQ_open : IsOpen Q := isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_univ)
  -- Each `fderiv (f_seq n)` is `B`-Lipschitz on `Q`, hence continuous
  have hfd_cont : ∀ n, ContinuousOn (fderiv ℝ (f_seq n)) Q := fun n x hx =>
    Metric.continuousWithinAt_iff.mpr fun ε hε =>
      ⟨ε / B, div_pos hε hB_pos, fun y hy hdist => by
        rw [dist_eq_norm] at hdist ⊢
        calc ‖fderiv ℝ (f_seq n) y - fderiv ℝ (f_seq n) x‖
            ≤ B * ‖y - x‖ := hlip n y hy x hx
          _ < B * (ε / B) := mul_lt_mul_of_pos_left hdist hB_pos
          _ = ε := mul_div_cancel₀ ε hB_pos.ne'⟩
  -- `fderiv (f_seq n)` is uniformly Cauchy on `Q` by Landau–Kolmogorov!
  have hfd_cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ Q,
      ‖fderiv ℝ (f_seq m) x - fderiv ℝ (f_seq n) x‖ ≤ ε := fun ε hε => by
    set δ : ℝ := (ε / 12) ^ 2 / (2 * B)
    have hδ : 0 < δ := div_pos (sq_pos_of_pos (by linarith only [hε])) (by linarith only [hB_pos])
    obtain ⟨N, hN⟩ := hconv (δ / 2) (half_pos hδ)
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    have hsub_d : ∀ y ∈ Q, DifferentiableAt ℝ (fun z => f_seq m z - f_seq n z) y := fun y hy =>
      (hdiff m y hy).sub (hdiff n y hy)
    have hsub_fd : ∀ y ∈ Q, fderiv ℝ (fun z => f_seq m z - f_seq n z) y =
        fderiv ℝ (f_seq m) y - fderiv ℝ (f_seq n) y := fun y hy =>
      ((hdiff m y hy).hasFDerivAt.sub (hdiff n y hy).hasFDerivAt).fderiv
    have hsub_lip : ∀ y ∈ Q, ‖fderiv ℝ (fun z => f_seq m z - f_seq n z) y -
        fderiv ℝ (fun z => f_seq m z - f_seq n z) x‖ ≤ (2 * B) * ‖y - x‖ := fun y hy => by
      rw [hsub_fd y hy, hsub_fd x hx]
      calc ‖(fderiv ℝ (f_seq m) y - fderiv ℝ (f_seq n) y) -
              (fderiv ℝ (f_seq m) x - fderiv ℝ (f_seq n) x)‖
          = ‖(fderiv ℝ (f_seq m) y - fderiv ℝ (f_seq m) x) -
              (fderiv ℝ (f_seq n) y - fderiv ℝ (f_seq n) x)‖ := by congr 1; abel
        _ ≤ ‖fderiv ℝ (f_seq m) y - fderiv ℝ (f_seq m) x‖ +
              ‖fderiv ℝ (f_seq n) y - fderiv ℝ (f_seq n) x‖ := norm_sub_le _ _
        _ ≤ B * ‖y - x‖ + B * ‖y - x‖ := add_le_add (hlip m y hy x hx) (hlip n y hy x hx)
        _ = (2 * B) * ‖y - x‖ := by ring
    have hsub_A : ∀ y ∈ Q, |f_seq m y - f_seq n y| ≤ δ := fun y hy => by
      have h1 := hN m hm y hy
      have h2 := hN n hn y hy
      calc |f_seq m y - f_seq n y| = |(f_seq m y - f y) - (f_seq n y - f y)| := by ring_nf
        _ ≤ |f_seq m y - f y| + |f_seq n y - f y| := abs_sub _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add h1 h2
        _ = δ := add_halves δ
    have hsub_c : ContinuousOn (fderiv ℝ (fun z => f_seq m z - f_seq n z)) Q :=
      ((hfd_cont m).sub (hfd_cont n)).congr fun y hy => hsub_fd y hy
    set s_max : ℝ := max 1 (2 * Real.sqrt (δ / (2 * B)))
    have hs_max : 0 < s_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlk := norm_fderiv_le_of_lip_three hs_max hδ.le (by linarith only [hB_pos])
      hsub_d hsub_c hsub_A hsub_lip
      (fun v hv => by
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl fun t ht => ⟨by change L < x.1 + t * 1; have h : L < x.1 := hx.1; linarith only [h, ht.1],
            by change 0 < x.2.1 + t * 0; have h : 0 < x.2.1 := hx.2.1; linarith only [h], trivial⟩
        · exact Or.inr fun t ht => ⟨by change L < x.1 - t * (-1); have h : L < x.1 := hx.1; linarith only [h, ht.1],
            by change 0 < x.2.1 - t * 0; have h : 0 < x.2.1 := hx.2.1; linarith only [h], trivial⟩
        · exact Or.inl fun t ht => ⟨by change L < x.1 + t * 0; have h : L < x.1 := hx.1; linarith only [h],
            by change 0 < x.2.1 + t * 1; have h : 0 < x.2.1 := hx.2.1; linarith only [h, ht.1], trivial⟩
        · exact Or.inr fun t ht => ⟨by change L < x.1 - t * 0; have h : L < x.1 := hx.1; linarith only [h],
            by change 0 < x.2.1 - t * (-1); have h : 0 < x.2.1 := hx.2.1; linarith only [h, ht.1], trivial⟩
        · exact Or.inl fun t ht => ⟨by change L < x.1 + t * 0; have h : L < x.1 := hx.1; linarith only [h],
            by change 0 < x.2.1 + t * 0; have h : 0 < x.2.1 := hx.2.1; linarith only [h], trivial⟩
        · exact Or.inl fun t ht => ⟨by change L < x.1 + t * 0; have h : L < x.1 := hx.1; linarith only [h],
            by change 0 < x.2.1 + t * 0; have h : 0 < x.2.1 := hx.2.1; linarith only [h], trivial⟩)
    rw [hsub_fd x hx] at hlk
    have hsqrt_eq : Real.sqrt (δ * (2 * B)) = ε / 12 := by
      dsimp only [δ]; rw [div_mul_cancel₀ _ (by linarith only [hB_pos] : 2 * B ≠ 0),
        Real.sqrt_sq (by linarith only [hε])]
    have hopt : 4 * δ / s_max ≤ 2 * Real.sqrt (δ * (2 * B)) := by
      have hge : 2 * Real.sqrt (δ / (2 * B)) ≤ s_max := le_max_right _ _
      have hpos : 0 < 2 * Real.sqrt (δ / (2 * B)) :=
        mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hδ (by linarith only [hB_pos])))
      calc 4 * δ / s_max ≤ 4 * δ / (2 * Real.sqrt (δ / (2 * B))) :=
            div_le_div_of_nonneg_left (by linarith only [hδ]) hpos hge
        _ = 2 * Real.sqrt (δ * (2 * B)) := by
            have h2B : 0 < 2 * B := by linarith only [hB_pos]
            have hsq := Real.mul_self_sqrt (div_nonneg hδ.le h2B.le)
            have hne := (Real.sqrt_pos.mpr (div_pos hδ h2B)).ne'
            have hmul : (2 * B) * Real.sqrt (δ / (2 * B)) = Real.sqrt (δ * (2 * B)) := by
              rw [show (2 * B) * Real.sqrt (δ / (2 * B)) =
                Real.sqrt ((2 * B) ^ 2) * Real.sqrt (δ / (2 * B)) by rw [Real.sqrt_sq h2B.le],
                ← Real.sqrt_mul (sq_nonneg _)]
              congr 1; field_simp [h2B.ne']
            calc 4 * δ / (2 * Real.sqrt (δ / (2 * B)))
                = 2 * (δ / Real.sqrt (δ / (2 * B))) := by ring
              _ = 2 * (((2 * B) * (δ / (2 * B))) / Real.sqrt (δ / (2 * B))) := by
                    congr 2; field_simp [h2B.ne']
              _ = 2 * (((2 * B) * (Real.sqrt (δ / (2 * B)) * Real.sqrt (δ / (2 * B)))) /
                    Real.sqrt (δ / (2 * B))) := by rw [hsq]
              _ = 2 * ((2 * B) * Real.sqrt (δ / (2 * B))) := by field_simp [hne]
              _ = 2 * Real.sqrt (δ * (2 * B)) := by rw [hmul]
    rw [max_eq_left hopt, hsqrt_eq] at hlk
    calc ‖fderiv ℝ (f_seq m) x - fderiv ℝ (f_seq n) x‖
        ≤ 3 * (2 * (ε / 12)) := hlk
      _ = ε / 2 := by ring
      _ ≤ ε := by linarith only [hε]
  -- Pointwise limit `g : Three → (Three →L[ℝ] ℝ)` on `Q`
  have hpoint_c : ∀ x ∈ Q, CauchySeq (fun n => fderiv ℝ (f_seq n) x) := fun x hx =>
    Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := hfd_cauchy (ε / 2) (half_pos hε)
      exact ⟨N, fun m hm n hn => by rw [dist_eq_norm]; exact (hN m hm n hn x hx).trans_lt (half_lt_self hε)⟩
  let g : Three → (Three →L[ℝ] ℝ) := fun x =>
    if hx : x ∈ Q then (cauchySeq_tendsto_of_complete (hpoint_c x hx)).choose else 0
  have hg_tend : ∀ x ∈ Q, Tendsto (fun n => fderiv ℝ (f_seq n) x) atTop (𝓝 (g x)) := fun x hx => by
    simp only [g, hx, ↓reduceDIte]
    exact (cauchySeq_tendsto_of_complete (hpoint_c x hx)).choose_spec
  have hg_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ Q, ‖fderiv ℝ (f_seq n) x - g x‖ ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := hfd_cauchy ε hε
    refine ⟨N, fun n hn x hx => ?_⟩
    have ht : Tendsto (fun m => ‖fderiv ℝ (f_seq n) x - fderiv ℝ (f_seq m) x‖) atTop
        (𝓝 ‖fderiv ℝ (f_seq n) x - g x‖) :=
      (tendsto_const_nhds.sub (hg_tend x hx)).norm
    exact le_of_tendsto ht (eventually_atTop.mpr ⟨N, fun m hm => hN n hn m hm x hx⟩)
  have hg_lip : ∀ x ∈ Q, ∀ y ∈ Q, ‖g x - g y‖ ≤ B * ‖x - y‖ := fun x hx y hy =>
    le_of_tendsto ((hg_tend x hx).sub (hg_tend y hy)).norm
      (Eventually.of_forall fun n => hlip n x hx y hy)
  have hg_cont : ContinuousOn g Q := fun x hx =>
    Metric.continuousWithinAt_iff.mpr fun ε hε =>
      ⟨ε / B, div_pos hε hB_pos, fun y hy hdist => by
        rw [dist_eq_norm] at hdist ⊢
        calc ‖g y - g x‖ ≤ B * ‖y - x‖ := hg_lip y hy x hx
          _ < B * (ε / B) := mul_lt_mul_of_pos_left hdist hB_pos
          _ = ε := mul_div_cancel₀ ε hB_pos.ne'⟩
  -- Pointwise Fréchet derivative of `f` equals `g x` directly by FTC on `[x, x + h]`!
  have hf_hfd : ∀ x ∈ Q, HasFDerivAt f (g x) x := fun x hx => by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hQ_open x hx
    set r' := min r (c / (2 * B))
    have hr'_pos : 0 < r' := lt_min hr_pos (div_pos hc (by linarith only [hB_pos]))
    filter_upwards [Metric.ball_mem_nhds (0 : Three) hr'_pos] with h hh
    have hhn : ‖h‖ < r' := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Q := fun t ht =>
      hr_sub (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt
          (hhn.trans_le (min_le_left _ _)))
    have hdiff_bound : ∀ n : ℕ, |f_seq n (x + h) - f_seq n x - fderiv ℝ (f_seq n) x h| ≤
        B * ‖h‖ ^ 2 := fun n => by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun τ : ℝ => f_seq n (x + τ • h) - τ * fderiv ℝ (f_seq n) x h)
            (fderiv ℝ (f_seq n) (x + t • h) h - fderiv ℝ (f_seq n) x h) t := fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        have hin : HasDerivAt (fun τ : ℝ => x + τ • h) h t := by
          have := ((hasDerivAt_id' t).smul_const h).const_add x; rwa [one_smul] at this
        have h1 := (hdiff n (x + t • h) (hseg t ht)).hasFDerivAt.comp_hasDerivAt t hin
        have h2 := (hasDerivAt_id' t).mul_const (fderiv ℝ (f_seq n) x h)
        have hsub : HasDerivAt (fun τ : ℝ => f_seq n (x + τ • h) - τ * fderiv ℝ (f_seq n) x h)
            (fderiv ℝ (f_seq n) (x + t • h) h - 1 * fderiv ℝ (f_seq n) x h) t :=
          h1.sub h2
        simpa only [one_mul] using hsub
      have hc' : ContinuousOn
          (fun t : ℝ => fderiv ℝ (f_seq n) (x + t • h) h - fderiv ℝ (f_seq n) x h) (Icc 0 1) :=
        (((hfd_cont n).comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
          fun t ht => hseg t ht).clm_apply continuousOn_const).sub continuousOn_const
      have hftc : ∫ t in (0 : ℝ)..1, (fderiv ℝ (f_seq n) (x + t • h) h - fderiv ℝ (f_seq n) x h) =
          f_seq n (x + h) - f_seq n x - fderiv ℝ (f_seq n) x h := by
        have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hc'.intervalIntegrable_of_Icc zero_le_one)
        rw [h0]; simp only [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero]; ring
      rw [← hftc]
      calc |∫ t in (0 : ℝ)..1, (fderiv ℝ (f_seq n) (x + t • h) h - fderiv ℝ (f_seq n) x h)|
          ≤ ∫ t in (0 : ℝ)..1, |fderiv ℝ (f_seq n) (x + t • h) h - fderiv ℝ (f_seq n) x h| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, (B * ‖h‖ ^ 2) :=
            intervalIntegral.integral_mono_on (μ := volume) zero_le_one
              (hc'.abs.intervalIntegrable_of_Icc zero_le_one)
              (continuous_const.intervalIntegrable 0 1) fun t ht => by
              calc |fderiv ℝ (f_seq n) (x + t • h) h - fderiv ℝ (f_seq n) x h|
                  ≤ ‖fderiv ℝ (f_seq n) (x + t • h) - fderiv ℝ (f_seq n) x‖ * ‖h‖ := by
                    simpa [Real.norm_eq_abs, sub_apply] using
                      ContinuousLinearMap.le_opNorm
                        (fderiv ℝ (f_seq n) (x + t • h) - fderiv ℝ (f_seq n) x) h
                _ ≤ (B * ‖x + t • h - x‖) * ‖h‖ :=
                    mul_le_mul_of_nonneg_right (hlip n _ (hseg t ht) x hx) (norm_nonneg h)
                _ ≤ (B * ‖h‖) * ‖h‖ := by
                    apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
                    apply mul_le_mul_of_nonneg_left _ hB_pos.le
                    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
                    exact mul_le_of_le_one_left (norm_nonneg h) ht.2
                _ = B * ‖h‖ ^ 2 := by ring
        _ = B * ‖h‖ ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have ht_pt : ∀ y ∈ Q, Tendsto (fun n => f_seq n y) atTop (𝓝 (f y)) := fun y hy =>
      Metric.tendsto_atTop.mpr fun ε hε => by
        obtain ⟨N, hN⟩ := hconv (ε / 2) (half_pos hε)
        exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact (hN n hn y hy).trans_lt (half_lt_self hε)⟩
    have hlim : |f (x + h) - f x - g x h| ≤ B * ‖h‖ ^ 2 := by
      have hxt : Tendsto (fun n => |f_seq n (x + h) - f_seq n x - fderiv ℝ (f_seq n) x h|) atTop
          (𝓝 |f (x + h) - f x - g x h|) :=
        (((ht_pt (x + h) (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩)).sub
          (ht_pt x hx)).sub
          (((ContinuousLinearMap.apply ℝ ℝ h).continuous.tendsto (g x)).comp (hg_tend x hx))).abs
      exact le_of_tendsto hxt (Eventually.of_forall hdiff_bound)
    rw [Real.norm_eq_abs]
    have hBh : B * ‖h‖ ≤ c / 2 := by
      calc B * ‖h‖ ≤ B * (c / (2 * B)) :=
            mul_le_mul_of_nonneg_left (hhn.le.trans (min_le_right _ _)) hB_pos.le
        _ = c / 2 := by field_simp [hB_pos.ne']
    calc |f (x + h) - f x - g x h| ≤ B * ‖h‖ ^ 2 := hlim
      _ = (B * ‖h‖) * ‖h‖ := by ring
      _ ≤ (c / 2) * ‖h‖ := mul_le_mul_of_nonneg_right hBh (norm_nonneg h)
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith only [hc]) (norm_nonneg h)
  have hfeq : ∀ x ∈ Q, fderiv ℝ f x = g x := fun x hx => (hf_hfd x hx).fderiv
  have hcd : ContDiffOn ℝ 1 f Q := fun x hx =>
    (contDiffAt_one_iff.mpr ⟨g, Q, hQ_open.mem_nhds hx,
      hg_cont.mono subset_rfl,
      fun y hy => hf_hfd y hy⟩).contDiffWithinAt
  refine ⟨hcd, fun x hx y hy => by rw [hfeq x hx, hfeq y hy]; exact hg_lip x hx y hy,
    fun ε hε => by
      obtain ⟨N, hN⟩ := hg_unif ε hε
      exact ⟨N, fun n hn x hx => by rw [hfeq x hx]; exact hN n hn x hx⟩⟩

end Passage24.Proof

