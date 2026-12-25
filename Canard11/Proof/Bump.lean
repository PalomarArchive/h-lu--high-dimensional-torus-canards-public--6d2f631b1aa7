module

public import Canard11.Statement
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Smooth bump functions and flat transition for `Canard11.theorem_1_1`

We construct:
- `flatGlue`: `expNegInvGlue`, smooth, positive on `(0, ∞)`, zero with all
  derivatives zero on `(-∞, 0]`.
- `uLoc u := u - round u`, locally affine near integers.
- `chi`: smooth `1`-periodic cutoff equal to `1` near `0` (`|uLoc u| ≤ 1/8`) and
  `0` on `[3/16, 13/16] + ℤ`.
- `pFun u := chi u * (-(uLoc u)^2 / 2)`, smooth `1`-periodic layer function
  equal to `-u^2/2` on `[-1/8, 1/8]`.
- `psi`: smooth `1`-periodic bump supported in `(1/4, 1/2) + ℤ`, equal to `1`
  on `[5/16, 7/16] + ℤ`.
- `eta y z`: smooth compactly supported cutoff in `(y, z)` equal to `1` when
  `|y| ≤ 1/4 ∧ |z| ≤ 1/4` and `0` when `|y| ≥ 1/2 ∨ |z| ≥ 1/2`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace Canard11.Proof

/-! ### Flat positive function at `0` -/

/-- Smooth transition function flat at `0` and strictly positive on `(0, ∞)`. -/
def flatGlue (ε : ℝ) : ℝ := expNegInvGlue ε

lemma flatGlue_contDiff : ContDiff ℝ ∞ flatGlue :=
  expNegInvGlue.contDiff

lemma flatGlue_nonneg (ε : ℝ) : 0 ≤ flatGlue ε :=
  expNegInvGlue.nonneg ε

lemma flatGlue_pos {ε : ℝ} (hε : 0 < ε) : 0 < flatGlue ε :=
  expNegInvGlue.pos_of_pos hε

lemma flatGlue_eq_zero {ε : ℝ} (hε : ε ≤ 0) : flatGlue ε = 0 :=
  expNegInvGlue.zero_of_nonpos hε

lemma flatGlue_iteratedDerivWithin_zero (j : ℕ) :
    iteratedDerivWithin j flatGlue (Ici 0) 0 = 0 := by
  have h1 : iteratedDerivWithin j flatGlue (Ici 0) 0 = iteratedDeriv j flatGlue 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (flatGlue_contDiff.contDiffAt.of_le (by simp)) (by simp)
  rw [h1]
  have h2 : iteratedDerivWithin j flatGlue (Iic 0) 0 = iteratedDeriv j flatGlue 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
      (flatGlue_contDiff.contDiffAt.of_le (by simp)) (by simp)
  rw [← h2]
  have heq : EqOn flatGlue (fun _ => (0 : ℝ)) (Iic 0) :=
    fun x hx => flatGlue_eq_zero hx
  rw [iteratedDerivWithin_congr heq (by simp)]
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
    ((contDiff_const (c := (0 : ℝ)) (n := (∞ : ℕ∞ω))).contDiffAt.of_le (by simp)) (by simp)]
  cases j with
  | zero => simp
  | succ k => simp

/-! ### Local centered coordinate `uLoc` -/

/-- Centered fractional part `u - round u ∈ [-1/2, 1/2]`. -/
def uLoc (u : ℝ) : ℝ := u - (round u : ℝ)

lemma uLoc_periodic : Function.Periodic uLoc 1 := by
  intro u
  simp only [uLoc, round_add_one, Int.cast_add, Int.cast_one]
  ring

lemma uLoc_abs_le_half (u : ℝ) : |uLoc u| ≤ 1 / 2 :=
  abs_sub_round u

lemma uLoc_eq_of_abs_lt_half {u : ℝ} (hu : |u| < 1 / 2) : uLoc u = u := by
  have h : round u = 0 := by
    rw [round_eq_zero_iff]
    constructor <;> linarith [(abs_lt.mp hu).1, (abs_lt.mp hu).2]
  simp [uLoc, h]

lemma uLoc_eq_sub_int_of_abs_lt_half {u : ℝ} {k : ℤ} (hu : |u - (k : ℝ)| < 1 / 2) :
    uLoc u = u - (k : ℝ) := by
  have h : u = (u - (k : ℝ)) + (k : ℝ) * 1 := by ring
  rw [h, uLoc_periodic.int_mul k (u - (k : ℝ))]
  simpa using uLoc_eq_of_abs_lt_half hu

lemma uLoc_contDiffAt_of_abs_lt_half {u : ℝ} (hu : |uLoc u| < 1 / 2) :
    ContDiffAt ℝ ∞ uLoc u := by
  set k : ℤ := round u
  have hmem : ∀ᶠ v in 𝓝 u, |v - (k : ℝ)| < 1 / 2 :=
    (isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).mem_nhds hu
  have heq : uLoc =ᶠ[𝓝 u] fun v => v - (k : ℝ) :=
    hmem.mono fun v hv => uLoc_eq_sub_int_of_abs_lt_half hv
  exact (contDiffAt_id.sub contDiffAt_const).congr_of_eventuallyEq heq

/-- If `|uLoc u| = 1/2`, then on a neighborhood of `u`, `|uLoc v| ≥ r` for any `r < 1/2`. -/
lemma eventually_abs_uLoc_gt_of_eq_half {u r : ℝ} (hu : |uLoc u| = 1 / 2) (hr : r < 1 / 2) :
    ∀ᶠ v in 𝓝 u, r < |uLoc v| := by
  set k : ℤ := round u
  have h1 : ∀ᶠ v in 𝓝 u, |v - u| < (1 / 2 - r) / 2 :=
    (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
      (by simp; linarith)
  refine h1.mono fun v hv => ?_
  set m : ℤ := round v
  by_cases hkm : m = k
  · have hsub : uLoc v = (v - u) + uLoc u := by
      show v - (m : ℝ) = (v - u) + (u - (k : ℝ))
      rw [hkm]; ring
    have htri : |uLoc u| - |v - u| ≤ |uLoc v| := by
      rw [hsub]
      have := abs_add_le ((v - u) + uLoc u) (-(v - u))
      simp only [add_neg_cancel_comm, abs_neg] at this
      linarith
    linarith
  · have hdiff : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkm)
    have hsub : (m : ℝ) - (k : ℝ) = (u - (k : ℝ)) - (v - (m : ℝ)) + (v - u) := by ring
    have htri : |(m : ℝ) - (k : ℝ)| ≤ |u - (k : ℝ)| + |v - (m : ℝ)| + |v - u| := by
      rw [hsub]
      calc |(u - (k : ℝ)) - (v - (m : ℝ)) + (v - u)|
          ≤ |(u - (k : ℝ)) - (v - (m : ℝ))| + |v - u| := abs_add_le _ _
        _ ≤ (|u - (k : ℝ)| + |v - (m : ℝ)|) + |v - u| := by gcongr; exact abs_sub _ _
    change |u - (k : ℝ)| = 1 / 2 at hu
    change r < |v - (m : ℝ)|
    linarith

/-! ### Helper: `1`-periodic smooth bump from a `ContDiffBump` -/

/-- A `1`-periodic smooth bump supported in `(c - rOut, c + rOut) + ℤ`
and equal to `1` on `[c - rIn, c + rIn] + ℤ`, provided `0 < rIn < rOut < 1/2`. -/
def perBump (c rIn rOut : ℝ) (hrIn : 0 < rIn) (hlt : rIn < rOut) (_hrOut : rOut < 1 / 2) :
    ℝ → ℝ :=
  let b : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hrIn, hlt⟩
  fun u => b (uLoc (u - c))

lemma perBump_periodic {c rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) (hrOut : rOut < 1 / 2) :
    Function.Periodic (perBump c rIn rOut hrIn hlt hrOut) 1 := by
  intro u
  simp only [perBump]
  rw [show u + 1 - c = (u - c) + 1 by ring, uLoc_periodic]

lemma perBump_nonneg {c rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) (hrOut : rOut < 1 / 2)
    (u : ℝ) : 0 ≤ perBump c rIn rOut hrIn hlt hrOut u :=
  ContDiffBump.nonneg _

lemma perBump_le_one {c rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) (hrOut : rOut < 1 / 2)
    (u : ℝ) : perBump c rIn rOut hrIn hlt hrOut u ≤ 1 :=
  ContDiffBump.le_one _

lemma perBump_eq_one {c rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) (hrOut : rOut < 1 / 2)
    {u : ℝ} (hu : |uLoc (u - c)| ≤ rIn) :
    perBump c rIn rOut hrIn hlt hrOut u = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq] using hu

lemma perBump_eq_zero {c rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) (hrOut : rOut < 1 / 2)
    {u : ℝ} (hu : rOut ≤ |uLoc (u - c)|) :
    perBump c rIn rOut hrIn hlt hrOut u = 0 := by
  apply ContDiffBump.zero_of_le_dist
  simpa [Real.dist_eq] using hu

lemma perBump_contDiff {c rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) (hrOut : rOut < 1 / 2) :
    ContDiff ℝ ∞ (perBump c rIn rOut hrIn hlt hrOut) := by
  let b : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hrIn, hlt⟩
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases h : |uLoc (u - c)| < 1 / 2
  · have hloc : ContDiffAt ℝ ∞ (fun w => uLoc (w - c)) u :=
      (uLoc_contDiffAt_of_abs_lt_half h).comp u (contDiffAt_id.sub contDiffAt_const)
    exact (b.contDiff.contDiffAt (x := uLoc (u - c))).comp u hloc
  · have hhalf : |uLoc (u - c)| = 1 / 2 := le_antisymm (uLoc_abs_le_half _) (le_of_not_gt h)
    have hopen : ∀ᶠ w in 𝓝 u, rOut < |uLoc (w - c)| :=
      (continuous_id.sub continuous_const).continuousAt.tendsto.eventually
        (eventually_abs_uLoc_gt_of_eq_half hhalf hrOut)
    have heq : perBump c rIn rOut hrIn hlt hrOut =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
      hopen.mono fun w hw => perBump_eq_zero hrIn hlt hrOut hw.le
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-! ### Specific cutoffs `chi`, `pFun`, `pDeriv`, `psi`, `eta` -/

/-- Smooth `1`-periodic cutoff equal to `1` on `[-1/8, 1/8] + ℤ` and `0` on `[3/16, 13/16] + ℤ`. -/
def chi : ℝ → ℝ := perBump 0 (1 / 8) (3 / 16) (by norm_num) (by norm_num) (by norm_num)

lemma chi_contDiff : ContDiff ℝ ∞ chi :=
  perBump_contDiff _ _ _

lemma chi_periodic : Function.Periodic chi 1 :=
  perBump_periodic _ _ _

lemma chi_nonneg (u : ℝ) : 0 ≤ chi u := perBump_nonneg _ _ _ u
lemma chi_le_one (u : ℝ) : chi u ≤ 1 := perBump_le_one _ _ _ u

lemma chi_eq_one_of_abs_le {u : ℝ} (hu : |uLoc u| ≤ 1 / 8) : chi u = 1 :=
  perBump_eq_one _ _ _ (by simpa using hu)

lemma chi_eq_one_of_mem {u : ℝ} (hu : |u| ≤ 1 / 8) : chi u = 1 :=
  chi_eq_one_of_abs_le (by rw [uLoc_eq_of_abs_lt_half (by linarith)]; exact hu)

lemma chi_eq_zero_of_abs_ge {u : ℝ} (hu : 3 / 16 ≤ |uLoc u|) : chi u = 0 :=
  perBump_eq_zero _ _ _ (by simpa using hu)

/-- Smooth `1`-periodic layer function equal to `-u^2/2` on `[-1/8, 1/8]`. -/
def pFun (u : ℝ) : ℝ := chi u * (-(uLoc u) ^ 2 / 2)

/-- Derivative of `pFun`. -/
def pDeriv (u : ℝ) : ℝ := deriv pFun u

lemma pFun_periodic : Function.Periodic pFun 1 := by
  intro u
  simp only [pFun, chi_periodic u, uLoc_periodic u]

lemma pFun_contDiff : ContDiff ℝ ∞ pFun := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases h : |uLoc u| < 1 / 2
  · exact chi_contDiff.contDiffAt.mul
      (((uLoc_contDiffAt_of_abs_lt_half h).pow 2).neg.div_const 2)
  · have hhalf : |uLoc u| = 1 / 2 := le_antisymm (uLoc_abs_le_half u) (le_of_not_gt h)
    have hopen : ∀ᶠ v in 𝓝 u, 3 / 16 < |uLoc v| :=
      eventually_abs_uLoc_gt_of_eq_half hhalf (by norm_num)
    have heq : pFun =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
      hopen.mono fun v hv => by simp [pFun, chi_eq_zero_of_abs_ge hv.le]
    exact contDiffAt_const.congr_of_eventuallyEq heq

lemma pDeriv_contDiff : ContDiff ℝ ∞ pDeriv :=
  (show ContDiff ℝ ((∞ : ℕ∞ω) + 1) pFun by simpa using pFun_contDiff).deriv'

lemma pDeriv_periodic : Function.Periodic pDeriv 1 := by
  intro u
  have h1 : HasDerivAt (fun v : ℝ => pFun (v + 1)) (pDeriv (u + 1)) u := by
    have hd : HasDerivAt pFun (deriv pFun (u + 1)) (u + 1) :=
      (pFun_contDiff.differentiable (by simp) (u + 1)).hasDerivAt
    have hsh : HasDerivAt (fun v : ℝ => v + 1) 1 u := (hasDerivAt_id u).add_const (1 : ℝ)
    simpa [pDeriv, Function.comp_def] using hd.comp u hsh
  have h2 : (fun v : ℝ => pFun (v + 1)) = pFun := funext pFun_periodic
  rw [h2] at h1
  exact h1.unique (pFun_contDiff.differentiable (by simp) u).hasDerivAt

lemma pFun_hasDerivAt (u : ℝ) : HasDerivAt pFun (pDeriv u) u :=
  (pFun_contDiff.differentiable (by simp) u).hasDerivAt

lemma pFun_eq_on_local {u : ℝ} (hu : |u| ≤ 1 / 8) : pFun u = -u ^ 2 / 2 := by
  rw [pFun, chi_eq_one_of_mem hu, uLoc_eq_of_abs_lt_half (by linarith), one_mul]

lemma pDeriv_eq_on_local {u : ℝ} (hu : |u| < 1 / 8) : pDeriv u = -u := by
  have hopen : ∀ᶠ v in 𝓝 u, |v| < 1 / 8 :=
    (isOpen_lt continuous_id.abs continuous_const).mem_nhds hu
  have heq : pFun =ᶠ[𝓝 u] fun v => -v ^ 2 / 2 :=
    hopen.mono fun v hv => pFun_eq_on_local hv.le
  have hd : HasDerivAt (fun v : ℝ => -v ^ 2 / 2) (-u) u := by
    have := ((hasDerivAt_pow 2 u).neg).div_const 2
    convert this using 1; ring
  exact (hd.congr_of_eventuallyEq heq).deriv

lemma pFun_abs_le (u : ℝ) : |pFun u| ≤ 1 / 32 := by
  by_cases h : |uLoc u| < 3 / 16
  · rw [pFun, abs_mul, abs_of_nonneg (chi_nonneg u), abs_div, abs_neg,
      abs_of_nonneg (sq_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq : uLoc u ^ 2 ≤ (3 / 16 : ℝ) ^ 2 := by
      have : |uLoc u| ^ 2 ≤ (3 / 16 : ℝ) ^ 2 := by nlinarith [abs_nonneg (uLoc u)]
      rwa [sq_abs] at this
    calc chi u * (uLoc u ^ 2 / 2)
        ≤ 1 * ((3 / 16 : ℝ) ^ 2 / 2) := by
          gcongr; exact chi_le_one u
      _ ≤ 1 / 32 := by norm_num
  · rw [pFun, chi_eq_zero_of_abs_ge (le_of_not_gt h), zero_mul, abs_zero]
    norm_num

lemma pFun_zero : pFun 0 = 0 := by
  rw [pFun_eq_on_local (by norm_num)]; norm_num

lemma pDeriv_zero : pDeriv 0 = 0 := by
  rw [pDeriv_eq_on_local (by norm_num)]; norm_num

/-- Smooth `1`-periodic forcing bump supported in `(1/4, 1/2) + ℤ`,
equal to `1` on `[5/16, 7/16] + ℤ`. -/
def psi : ℝ → ℝ := perBump (3 / 8) (1 / 16) (1 / 8) (by norm_num) (by norm_num) (by norm_num)

lemma psi_contDiff : ContDiff ℝ ∞ psi :=
  perBump_contDiff _ _ _

lemma psi_periodic : Function.Periodic psi 1 :=
  perBump_periodic _ _ _

lemma psi_nonneg (u : ℝ) : 0 ≤ psi u := perBump_nonneg _ _ _ u
lemma psi_le_one (u : ℝ) : psi u ≤ 1 := perBump_le_one _ _ _ u

lemma psi_eq_one_of_mem {u : ℝ} (hlo : 5 / 16 ≤ u) (hhi : u ≤ 7 / 16) : psi u = 1 := by
  apply perBump_eq_one
  have : |u - 3 / 8| ≤ 1 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [uLoc_eq_of_abs_lt_half (by linarith)]
  exact this

lemma psi_eq_zero_of_local {u : ℝ} (hu : |u| ≤ 1 / 4) : psi u = 0 := by
  apply perBump_eq_zero
  have hu' := abs_le.mp hu
  by_cases hlt : -1 / 8 ≤ u
  · -- `u - 3/8 ∈ [-1/2, -1/8]`, so `|uLoc (u - 3/8)| = 3/8 - u ≥ 1/8`
    have hround : uLoc (u - 3 / 8) = u - 3 / 8 := by
      by_cases hstrict : -1 / 8 < u
      · exact uLoc_eq_of_abs_lt_half (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · have heq : u = -1 / 8 := le_antisymm (le_of_not_gt hstrict) hlt
        rw [heq]; norm_num [uLoc]
    rw [hround, abs_of_nonpos (by linarith)]
    linarith
  · -- `u ∈ [-1/4, -1/8)`, so `u - 3/8 + 1 = u + 5/8 ∈ [3/8, 1/2)`
    have heq : uLoc (u - 3 / 8) = u + 5 / 8 := by
      rw [← uLoc_periodic (u - 3 / 8), show u - 3 / 8 + 1 = u + 5 / 8 by ring]
      exact uLoc_eq_of_abs_lt_half (abs_lt.mpr ⟨by linarith, by linarith⟩)
    rw [heq, abs_of_nonneg (by linarith)]
    linarith

/-- Smooth 1D bump at `0` with `rIn = 1/4, rOut = 1/2`. -/
def eta1D : ℝ → ℝ :=
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  b

/-- Smooth compactly supported cutoff in `(y, z)`. -/
def eta (y z : ℝ) : ℝ := eta1D y * eta1D z

lemma eta1D_contDiff : ContDiff ℝ ∞ eta1D :=
  ContDiffBump.contDiff _

lemma eta1D_nonneg (x : ℝ) : 0 ≤ eta1D x := ContDiffBump.nonneg _
lemma eta1D_le_one (x : ℝ) : eta1D x ≤ 1 := ContDiffBump.le_one _

lemma eta1D_eq_one {x : ℝ} (hx : |x| ≤ 1 / 4) : eta1D x = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by simpa [Metric.mem_closedBall, Real.dist_eq] using hx)

lemma eta1D_eq_zero {x : ℝ} (hx : 1 / 2 ≤ |x|) : eta1D x = 0 :=
  ContDiffBump.zero_of_le_dist _ (by simpa [Real.dist_eq] using hx)

lemma eta_contDiff : ContDiff ℝ ∞ (fun p : ℝ × ℝ => eta p.1 p.2) :=
  (eta1D_contDiff.comp contDiff_fst).mul (eta1D_contDiff.comp contDiff_snd)

lemma eta_nonneg (y z : ℝ) : 0 ≤ eta y z := mul_nonneg (eta1D_nonneg y) (eta1D_nonneg z)
lemma eta_le_one (y z : ℝ) : eta y z ≤ 1 :=
  calc eta1D y * eta1D z ≤ 1 * eta1D z := mul_le_mul_of_nonneg_right (eta1D_le_one y) (eta1D_nonneg z)
    _ ≤ 1 := by linarith [eta1D_le_one z]

lemma eta_eq_one {y z : ℝ} (hy : |y| ≤ 1 / 4) (hz : |z| ≤ 1 / 4) : eta y z = 1 := by
  rw [eta, eta1D_eq_one hy, eta1D_eq_one hz, mul_one]

lemma eta_eq_zero_of_y {y z : ℝ} (hy : 1 / 2 ≤ |y|) : eta y z = 0 := by
  rw [eta, eta1D_eq_zero hy, zero_mul]

lemma eta_eq_zero_of_z {y z : ℝ} (hz : 1 / 2 ≤ |z|) : eta y z = 0 := by
  rw [eta, eta1D_eq_zero hz, mul_zero]

end Canard11.Proof
