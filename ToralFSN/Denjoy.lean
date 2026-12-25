module

public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Circle degree-one lifts, rotation numbers, and Denjoy's theorem

This module provides the circle dynamics tools used in the torus construction:
- `liftOfTwoPi`: rescaling a monotone `2π`-periodic lift to `CircleDeg1Lift`.
- `translationNumber_continuous_uniform`: uniform continuity of the translation
  number with respect to uniform perturbations of a continuous lift.
- `exists_periodic_of_rat`: rational translation number implies a periodic orbit.
- `denjoy_dense`: every `C²` orientation-preserving circle diffeomorphism lift
  with irrational translation number has dense forward orbits modulo `ℤ`.
-/

@[expose] public section

open Filter Set Int Function
open scoped Topology

namespace ToralFSN

/-! ### Rescaling `2π`-periodic lifts and translation number -/

/-- Rescale a monotone map `f : ℝ → ℝ` satisfying `f (x + 2π) = f x + 2π` to a
`CircleDeg1Lift` via `x ↦ f (2π x) / (2π)`. -/
noncomputable def liftOfTwoPi (f : ℝ → ℝ) (hmono : Monotone f)
    (hper : ∀ x, f (x + 2 * Real.pi) = f x + 2 * Real.pi) : CircleDeg1Lift where
  toFun x := f (2 * Real.pi * x) / (2 * Real.pi)
  monotone' x y hxy := by
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    exact div_le_div_of_nonneg_right
      (hmono (mul_le_mul_of_nonneg_left hxy h2pi.le)) h2pi.le
  map_add_one' x := by
    have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    have harg : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
    rw [harg, hper, add_div, div_self h2pi]

@[simp]
theorem liftOfTwoPi_apply (f : ℝ → ℝ) (hmono : Monotone f)
    (hper : ∀ x, f (x + 2 * Real.pi) = f x + 2 * Real.pi) (x : ℝ) :
    liftOfTwoPi f hmono hper x = f (2 * Real.pi * x) / (2 * Real.pi) := rfl

theorem liftOfTwoPi_iterate (f : ℝ → ℝ) (hmono : Monotone f)
    (hper : ∀ x, f (x + 2 * Real.pi) = f x + 2 * Real.pi) (n : ℕ) (x : ℝ) :
    ((liftOfTwoPi f hmono hper) ^ n) x = f^[n] (2 * Real.pi * x) / (2 * Real.pi) := by
  induction n with
  | zero =>
    simp [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  | succ n ih =>
    rw [CircleDeg1Lift.coe_pow, Function.iterate_succ_apply', ← CircleDeg1Lift.coe_pow, ih,
      liftOfTwoPi_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne', Function.iterate_succ_apply']

/-- Fractional rotation number in `[0, 1)`. -/
noncomputable def rotNum (f : CircleDeg1Lift) : ℝ :=
  Int.fract f.translationNumber

theorem rotNum_bounds (f : CircleDeg1Lift) : 0 ≤ rotNum f ∧ rotNum f < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-! ### Uniform continuity of the translation number -/

private theorem uniformContinuous_of_circleLift (f : CircleDeg1Lift) (hf : Continuous f) :
    UniformContinuous f := by
  let g : ℝ → ℝ := fun x => f x - x
  have hg_cont : Continuous g := hf.sub continuous_id
  have hg_per : ∀ x, g (x + 1) = g x := fun x => by
    simp [g, f.map_add_one]
  have hg_fract : ∀ x, g (Int.fract x) = g x := fun x => by
    simp [g]
  have hg_uc : UniformContinuousOn g (Icc (-1) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ (ε / 2)) (1 / 2), by positivity, ?_⟩
  intro x y hxy
  have hxy_δ₁ : |x - y| < δ₁ := by
    have := lt_of_lt_of_le hxy (le_trans (min_le_left _ _) (min_le_left _ _))
    simpa [Real.dist_eq] using this
  have hxy_ε : |x - y| < ε / 2 := by
    have := lt_of_lt_of_le hxy (le_trans (min_le_left _ _) (min_le_right _ _))
    simpa [Real.dist_eq] using this
  have hxy_half : |x - y| < 1 / 2 := by
    have := lt_of_lt_of_le hxy (min_le_right _ _)
    simpa [Real.dist_eq] using this
  let k : ℤ := ⌊x⌋
  have hx_mem : x - k ∈ Icc (-1 : ℝ) 2 := by
    have h0 : 0 ≤ x - k := sub_nonneg.mpr (Int.floor_le x)
    have h1 : x - k < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
    exact ⟨by linarith, by linarith⟩
  have hy_mem : y - k ∈ Icc (-1 : ℝ) 2 := by
    have h0 : 0 ≤ x - k := sub_nonneg.mpr (Int.floor_le x)
    have h1 : x - k < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
    have hd := abs_lt.mp hxy_half
    exact ⟨by linarith, by linarith⟩
  have hg_sub : |g x - g y| < ε / 2 := by
    have hfx : g (x - k) = g x := by simp [g, f.map_sub_int]
    have hfy : g (y - k) = g y := by simp [g, f.map_sub_int]
    rw [← hfx, ← hfy]
    have := hδ₁ (x - k) hx_mem (y - k) hy_mem (by simpa [Real.dist_eq] using hxy_δ₁)
    simpa [Real.dist_eq] using this
  have hfx_sub : f x - f y = (g x - g y) + (x - y) := by simp [g]; ring
  rw [Real.dist_eq, hfx_sub]
  calc
    |(g x - g y) + (x - y)| ≤ |g x - g y| + |x - y| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hg_sub hxy_ε
    _ = ε := add_halves ε

private theorem iterate_uniform_close (f : CircleDeg1Lift) (hf : Continuous f) :
    ∀ (n : ℕ) (η : ℝ), 0 < η → ∃ δ > 0, ∀ g : CircleDeg1Lift,
      (∀ x, |g x - f x| < δ) → ∀ x, |(g ^ n) x - (f ^ n) x| < η := by
  have huc := Metric.uniformContinuous_iff.mp (uniformContinuous_of_circleLift f hf)
  intro n
  induction n with
  | zero =>
    intro η hη
    exact ⟨1, zero_lt_one, fun g _ x => by simpa using hη⟩
  | succ n ih =>
    intro η hη
    obtain ⟨η', hη'_pos, hη'⟩ := huc (η / 2) (half_pos hη)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih η' hη'_pos
    refine ⟨min δ₁ (η / 2), by positivity, ?_⟩
    intro g hg x
    have hg1 : ∀ y, |g y - f y| < δ₁ := fun y => lt_of_lt_of_le (hg y) (min_le_left _ _)
    have hg2 : ∀ y, |g y - f y| < η / 2 := fun y => lt_of_lt_of_le (hg y) (min_le_right _ _)
    have hprev : |(g ^ n) x - (f ^ n) x| < η' := hδ₁ g hg1 x
    have hfdiff : |f ((g ^ n) x) - f ((f ^ n) x)| < η / 2 := by
      have := hη' (by simpa [Real.dist_eq] using hprev)
      simpa [Real.dist_eq] using this
    rw [CircleDeg1Lift.coe_pow, Function.iterate_succ_apply',
      CircleDeg1Lift.coe_pow, Function.iterate_succ_apply',
      ← CircleDeg1Lift.coe_pow, ← CircleDeg1Lift.coe_pow]
    calc
      |g ((g ^ n) x) - f ((f ^ n) x)|
          = |(g ((g ^ n) x) - f ((g ^ n) x)) + (f ((g ^ n) x) - f ((f ^ n) x))| := by ring_nf
      _ ≤ |g ((g ^ n) x) - f ((g ^ n) x)| + |f ((g ^ n) x) - f ((f ^ n) x)| := abs_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add (hg2 _) hfdiff
      _ = η := add_halves η

/-- The translation number is continuous with respect to uniform perturbations
around any continuous degree-one circle lift. -/
theorem translationNumber_continuous_uniform (f : CircleDeg1Lift) (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : CircleDeg1Lift,
      (∀ x, |g x - f x| < δ) → |g.translationNumber - f.translationNumber| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε)
  have hN_pos : 0 < (N : ℝ) := lt_trans (by positivity) hN
  have h3N : 3 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).mp hN
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := iterate_uniform_close f hf N 1 zero_lt_one
  refine ⟨δ, hδ_pos, fun g hg => ?_⟩
  have hgn : |(g ^ N) 0 - (f ^ N) 0| < 1 := hδ g hg 0
  have hf_bd : |(f ^ N) 0 - (N : ℝ) * f.translationNumber| ≤ 1 := by
    simpa [Real.dist_eq] using f.dist_pow_map_zero_mul_translationNumber_le N
  have hg_bd : |(g ^ N) 0 - (N : ℝ) * g.translationNumber| ≤ 1 := by
    simpa [Real.dist_eq] using g.dist_pow_map_zero_mul_translationNumber_le N
  have hmul : (N : ℝ) * |g.translationNumber - f.translationNumber| < 3 := by
    have h1 : (N : ℝ) * |g.translationNumber - f.translationNumber| =
        |(N : ℝ) * g.translationNumber - (N : ℝ) * f.translationNumber| := by
      rw [← mul_sub, abs_mul, abs_of_pos hN_pos]
    rw [h1]
    have htri : |(N : ℝ) * g.translationNumber - (N : ℝ) * f.translationNumber| ≤
        |(N : ℝ) * g.translationNumber - (g ^ N) 0| +
          |(g ^ N) 0 - (f ^ N) 0| +
          |(f ^ N) 0 - (N : ℝ) * f.translationNumber| := by
      have heq : (N : ℝ) * g.translationNumber - (N : ℝ) * f.translationNumber =
          ((N : ℝ) * g.translationNumber - (g ^ N) 0) +
            ((g ^ N) 0 - (f ^ N) 0) +
            ((f ^ N) 0 - (N : ℝ) * f.translationNumber) := by ring
      rw [heq]
      calc
        _ ≤ |((N : ℝ) * g.translationNumber - (g ^ N) 0) + ((g ^ N) 0 - (f ^ N) 0)| +
              |(f ^ N) 0 - (N : ℝ) * f.translationNumber| := abs_add_le _ _
        _ ≤ |(N : ℝ) * g.translationNumber - (g ^ N) 0| +
              |(g ^ N) 0 - (f ^ N) 0| +
              |(f ^ N) 0 - (N : ℝ) * f.translationNumber| := by
            gcongr; exact abs_add_le _ _
    have hg_bd' : |(N : ℝ) * g.translationNumber - (g ^ N) 0| ≤ 1 := by
      rwa [abs_sub_comm]
    linarith
  have hlt : |g.translationNumber - f.translationNumber| < 3 / (N : ℝ) :=
    (lt_div_iff₀' hN_pos).mpr hmul
  exact lt_trans hlt h3N

/-- A continuous degree-one circle lift with rational translation number `m / n`
(`n > 0`) admits a point satisfying `(f ^ n) x = x + m`. -/
theorem exists_periodic_of_rat (f : CircleDeg1Lift) (hf : Continuous f)
    {m : ℤ} {n : ℕ} (hn : 0 < n) (h : f.translationNumber = m / n) :
    ∃ x : ℝ, (f ^ n) x = x + m :=
  (f.translationNumber_eq_rat_iff hf hn).mp h

/-! ### Circle distance and irrational rotation combinatorics -/

/-- Distance modulo `ℤ` on `ℝ`, valued in `[0, 1 / 2]`. -/
noncomputable def circDist (x y : ℝ) : ℝ :=
  min (Int.fract (x - y)) (1 - Int.fract (x - y))

theorem circDist_nonneg (x y : ℝ) : 0 ≤ circDist x y :=
  le_min (Int.fract_nonneg _) (by linarith [Int.fract_lt_one (x - y)])

theorem circDist_le_half (x y : ℝ) : circDist x y ≤ 1 / 2 := by
  unfold circDist
  by_cases h : Int.fract (x - y) ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

theorem circDist_le_abs_sub_int (x y : ℝ) (k : ℤ) : circDist x y ≤ |x - y - k| := by
  unfold circDist
  let d := x - y - k
  have hfr : Int.fract (x - y) = Int.fract d := by
    simp [d, Int.fract_sub_intCast]
  rw [hfr]
  have hd_eq : d = Int.fract d + ⌊d⌋ := (Int.fract_add_floor d).symm
  by_cases h0 : ⌊d⌋ = 0
  · have hpos : 0 ≤ d := by rw [hd_eq, h0]; simp [Int.fract_nonneg]
    exact le_trans (min_le_left _ _) (by rw [abs_of_nonneg hpos, hd_eq, h0]; simp)
  · by_cases h1 : ⌊d⌋ = -1
    · have hneg : d ≤ 0 := by rw [hd_eq, h1]; push_cast; linarith [Int.fract_lt_one d]
      refine le_trans (min_le_right _ _) ?_
      rw [abs_of_nonpos hneg]
      have hd_sub : d = Int.fract d - 1 := by
        have h' : d = Int.fract d + ((-1 : ℤ) : ℝ) := by rwa [h1] at hd_eq
        push_cast at h'; linarith
      linarith
    · have habs : 1 ≤ |d| := by
        rcases lt_or_gt_of_ne h0 with hneg | hpos
        · have hle : (⌊d⌋ : ℝ) ≤ -2 := by exact_mod_cast (show ⌊d⌋ ≤ -2 by omega)
          have hdn : d < -1 := by linarith [Int.fract_lt_one d]
          rw [abs_of_neg (by linarith)]; linarith
        · have hge : (1 : ℝ) ≤ ⌊d⌋ := by exact_mod_cast (show 1 ≤ ⌊d⌋ by omega)
          have hdp : 1 ≤ d := by linarith [Int.fract_nonneg d]
          rw [abs_of_nonneg (by linarith)]; exact hdp
      have hcd : min (Int.fract d) (1 - Int.fract d) ≤ 1 / 2 := by
        rw [← hfr]; exact circDist_le_half x y
      linarith

theorem exists_int_abs_eq_circDist (x y : ℝ) :
    ∃ k : ℤ, |x - y - k| = circDist x y := by
  unfold circDist
  by_cases h : Int.fract (x - y) ≤ 1 - Int.fract (x - y)
  · refine ⟨⌊x - y⌋, ?_⟩
    rw [min_eq_left h]
    have heq : x - y - ⌊x - y⌋ = Int.fract (x - y) := (Int.self_sub_floor (x - y)).symm
    rw [heq, abs_of_nonneg (Int.fract_nonneg _)]
  · push_neg at h
    refine ⟨⌊x - y⌋ + 1, ?_⟩
    rw [min_eq_right h.le]
    have heq : x - y - ↑(⌊x - y⌋ + 1) = -(1 - Int.fract (x - y)) := by
      push_cast; linarith [Int.fract_add_floor (x - y)]
    rw [heq, abs_neg, abs_of_pos (by linarith [Int.fract_lt_one (x - y)])]

theorem circDist_pos_of_ne_int {x y : ℝ} (h : ∀ k : ℤ, x - y ≠ k) :
    0 < circDist x y := by
  obtain ⟨k, hk⟩ := exists_int_abs_eq_circDist x y
  rw [← hk]
  exact abs_pos.mpr (sub_ne_zero.mpr (h k))

theorem circDist_irrational_mul_pos {α : ℝ} (hirr : Irrational α) {j : ℕ} (hj : 0 < j) :
    0 < circDist ((j : ℝ) * α) 0 := by
  apply circDist_pos_of_ne_int
  intro k hk
  simp only [sub_zero] at hk
  have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hα : α = (k : ℝ) / (j : ℝ) := (eq_div_iff hjne).mpr (by linarith)
  exact hirr ⟨(k : ℚ) / (j : ℚ), by push_cast; exact hα.symm⟩

private theorem pigeonhole_return (α : ℝ) {M : ℕ} (hM : 0 < M) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ∧ circDist ((q : ℝ) * α) 0 < 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let bucket : Fin (M + 1) → Fin M := fun i =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((i.val : ℝ) * α)), by
      have hnonneg : 0 ≤ (M : ℝ) * Int.fract ((i.val : ℝ) * α) :=
        mul_nonneg hM_pos.le (Int.fract_nonneg _)
      have hlt : (M : ℝ) * Int.fract ((i.val : ℝ) * α) < (M : ℝ) := by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((i.val : ℝ) * α)) hM_pos
      exact Nat.floor_lt hnonneg |>.mpr hlt⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨i, j, hij, hbij⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  wlog hlt : i.val < j.val generalizing i j
  · have hgt : j.val < i.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hij (Fin.ext h.symm))
    exact this j i hij.symm hbij.symm hgt
  refine ⟨j.val - i.val, Nat.sub_pos_of_lt hlt, by omega, ?_⟩
  let b := (bucket i).val
  have hbi : (b : ℝ) ≤ (M : ℝ) * Int.fract ((i.val : ℝ) * α) ∧
      (M : ℝ) * Int.fract ((i.val : ℝ) * α) < (b : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
  have hbj : (b : ℝ) ≤ (M : ℝ) * Int.fract ((j.val : ℝ) * α) ∧
      (M : ℝ) * Int.fract ((j.val : ℝ) * α) < (b : ℝ) + 1 := by
    have hb_eq : (bucket j).val = b := by rw [← hbij]
    rw [← hb_eq]
    exact ⟨Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
  have hfr_abs : |Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)| < 1 / (M : ℝ) := by
    have h1 : (M : ℝ) * (Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)) < 1 := by
      linarith [hbj.2, hbi.1]
    have h2 : -1 < (M : ℝ) * (Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)) := by
      linarith [hbj.1, hbi.2]
    have hmul : |Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)| * (M : ℝ) < 1 := by
      rw [mul_comm, ← abs_of_pos hM_pos, ← abs_mul, abs_lt]
      exact ⟨h2, h1⟩
    exact (lt_div_iff₀ hM_pos).mpr hmul
  let k : ℤ := ⌊(j.val : ℝ) * α⌋ - ⌊(i.val : ℝ) * α⌋
  have hcast : ((j.val - i.val : ℕ) : ℝ) * α - 0 - (k : ℝ) =
      Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α) := by
    rw [Nat.cast_sub hlt.le]
    simp only [k, Int.cast_sub, Int.fract]
    ring
  calc
    circDist (((j.val - i.val : ℕ) : ℝ) * α) 0
        ≤ |((j.val - i.val : ℕ) : ℝ) * α - 0 - (k : ℝ)| := circDist_le_abs_sub_int _ _ k
    _ = |Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)| := by rw [hcast]
    _ < 1 / (M : ℝ) := hfr_abs

/-- For an irrational `α` and any threshold `N`, there exists a closest return time `q > N`. -/
theorem irrational_best_return {α : ℝ} (hirr : Irrational α) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ ∀ j : ℕ, 0 < j → j < q →
      circDist ((q : ℝ) * α) 0 < circDist ((j : ℝ) * α) 0 := by
  by_cases hN : N = 0
  · refine ⟨1, by omega, fun j hj1 hj2 => by omega⟩
  · have hS : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    let ε := (Finset.Icc 1 N).inf' hS (fun j => circDist ((j : ℝ) * α) 0)
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      exact circDist_irrational_mul_pos hirr (Finset.mem_Icc.mp hj).1
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    have hM_pos : 0 < M := by
      by_contra h
      push_neg at h
      have hM0 : M = 0 := by omega
      simp [hM0] at hM
      linarith [div_pos zero_lt_one hε_pos]
    obtain ⟨q₀, hq₀_pos, _, hq₀_lt⟩ := pigeonhole_return α hM_pos
    have h1M_lt : 1 / (M : ℝ) < ε := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hε_pos).mp hM
      linarith
    have hex : ∃ q : ℕ, 0 < q ∧ circDist ((q : ℝ) * α) 0 < ε :=
      ⟨q₀, hq₀_pos, lt_trans hq₀_lt h1M_lt⟩
    classical
    let q := Nat.find hex
    have hq_spec : 0 < q ∧ circDist ((q : ℝ) * α) 0 < ε := Nat.find_spec hex
    have hq_gt : N < q := by
      by_contra hle
      push_neg at hle
      have hmem : q ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hq_spec.1, hle⟩
      have hge : ε ≤ circDist ((q : ℝ) * α) 0 := Finset.inf'_le _ hmem
      linarith [hq_spec.2]
    refine ⟨q, hq_gt, fun j hj_pos hj_lt => ?_⟩
    have hnot : ¬(0 < j ∧ circDist ((j : ℝ) * α) 0 < ε) := Nat.find_min hex hj_lt
    push_neg at hnot
    exact lt_of_lt_of_le hq_spec.2 (hnot hj_pos)

/-- Every forward orbit of an irrational rotation is dense modulo `ℤ`. -/
theorem irrational_rotation_dense {α : ℝ} (hirr : Irrational α)
    (x y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (k : ℤ), |(x + (n : ℝ) * α) - (k : ℝ) - y| < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hM_pos : 0 < M := by
    by_contra h
    push_neg at h
    have hM0 : M = 0 := by omega
    simp [hM0] at hM
    linarith [div_pos zero_lt_one hε]
  obtain ⟨q, hq_pos, _, hq_lt⟩ := pigeonhole_return α hM_pos
  have hδ_lt : circDist ((q : ℝ) * α) 0 < ε := by
    refine lt_trans hq_lt ?_
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
    have := (div_lt_iff₀ hε).mp hM
    linarith
  have hδ_pos : 0 < circDist ((q : ℝ) * α) 0 := circDist_irrational_mul_pos hirr hq_pos
  obtain ⟨p, hp⟩ := exists_int_abs_eq_circDist ((q : ℝ) * α) 0
  let s : ℝ := (q : ℝ) * α - (p : ℝ)
  have hs_abs : |s| = circDist ((q : ℝ) * α) 0 := by simpa [s] using hp
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hs_abs; linarith
  let t : ℝ := Int.fract (y - x)
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  have ht1 : t < 1 := Int.fract_lt_one _
  let fl : ℤ := ⌊y - x⌋
  have hyt : y - x = t + fl := (Int.fract_add_floor (y - x)).symm
  rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
  · have hns_pos : 0 < -s := by linarith
    have hns_lt : -s < ε := by rw [abs_of_neg hs_neg] at hs_abs; linarith
    let m : ℕ := Nat.ceil ((1 - t) / (-s))
    have hm_ge : (1 - t) / (-s) ≤ (m : ℝ) := Nat.le_ceil _
    have hm_lt : (m : ℝ) < (1 - t) / (-s) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 1 - t ≤ (m : ℝ) * (-s) := (div_le_iff₀ hns_pos).mp hm_ge
    have h2 : (m : ℝ) * (-s) < 1 - t + (-s) := by
      have := mul_lt_mul_of_pos_right hm_lt hns_pos
      have hcancel : ((1 - t) / (-s) + 1) * (-s) = 1 - t + (-s) := by
        field_simp [hns_pos.ne']; ring
      linarith
    refine ⟨m * q, (m : ℤ) * p - fl - 1, ?_⟩
    have heq : x + ((m * q : ℕ) : ℝ) * α - (((m : ℤ) * p - fl - 1 : ℤ) : ℝ) - y =
        (m : ℝ) * s + 1 - t := by
      push_cast; simp only [s] at *; linarith
    rw [heq, abs_lt]
    constructor <;> linarith
  · have hs_lt : s < ε := by rw [abs_of_pos hs_pos] at hs_abs; linarith
    let m : ℕ := Nat.ceil (t / s)
    have hm_ge : t / s ≤ (m : ℝ) := Nat.le_ceil _
    have hm_lt : (m : ℝ) < t / s + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : t ≤ (m : ℝ) * s := (div_le_iff₀ hs_pos).mp hm_ge
    have h2 : (m : ℝ) * s < t + s := by
      have := mul_lt_mul_of_pos_right hm_lt hs_pos
      have hcancel : (t / s + 1) * s = t + s := by field_simp [hs_pos.ne']
      linarith
    refine ⟨m * q, (m : ℤ) * p - fl, ?_⟩
    have heq : x + ((m * q : ℕ) : ℝ) * α - (((m : ℤ) * p - fl : ℤ) : ℝ) - y =
        (m : ℝ) * s - t := by
      push_cast; simp only [s] at *; linarith
    rw [heq, abs_lt]
    constructor <;> linarith

/-! ### Elementary total-length bound for disjoint intervals modulo `ℤ` -/

private theorem sum_lengths_le_of_disjoint_Ioo {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b : ι → ℝ) {L R : ℝ} (hLR : L ≤ R)
    (hbounds : ∀ i ∈ s, L ≤ a i ∧ a i ≤ b i ∧ b i ≤ R)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) :
    ∑ i ∈ s, (b i - a i) ≤ R - L := by
  induction hn : s.card using Nat.strong_induction_on generalizing s L with
  | ind n ih =>
    by_cases hne : s.Nonempty
    · by_cases hdeg : ∃ i ∈ s, a i = b i
      · obtain ⟨i, hi, heq⟩ := hdeg
        have hsum : ∑ j ∈ s, (b j - a j) = ∑ j ∈ s.erase i, (b j - a j) := by
          rw [← Finset.add_sum_erase s _ hi, heq, sub_self, zero_add]
        rw [hsum]
        have hcard : (s.erase i).card < n := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem hi
        exact ih _ hcard (s.erase i) hLR
          (fun j hj => hbounds j (Finset.mem_of_mem_erase hj))
          (fun j hj k hk hjk => hdisj j (Finset.mem_of_mem_erase hj)
            k (Finset.mem_of_mem_erase hk) hjk) rfl
      · push_neg at hdeg
        have hlt_all : ∀ i ∈ s, a i < b i := fun i hi =>
          lt_of_le_of_ne (hbounds i hi).2.1 (hdeg i hi)
        obtain ⟨m, hm, hm_min⟩ := s.exists_min_image a hne
        have hbm_le : ∀ i ∈ s.erase m, b m ≤ a i := by
          intro i hi
          have his : i ∈ s := Finset.mem_of_mem_erase hi
          have him : i ≠ m := Finset.ne_of_mem_erase hi
          have ham : a m ≤ a i := hm_min i his
          by_contra hlt
          push_neg at hlt
          let z := (a i + min (b m) (b i)) / 2
          have hhi : a i < min (b m) (b i) := lt_min hlt (hlt_all i his)
          have hzm : z ∈ Ioo (a m) (b m) :=
            ⟨by dsimp only [z]; linarith [hhi], by dsimp only [z]; linarith [min_le_left (b m) (b i), hhi]⟩
          have hzi : z ∈ Ioo (a i) (b i) :=
            ⟨by dsimp only [z]; linarith [hhi], by dsimp only [z]; linarith [min_le_right (b m) (b i), hhi]⟩
          exact (Set.disjoint_left.mp (hdisj m hm i his him.symm) hzm) hzi
        have hcard : (s.erase m).card < n := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem hm
        have hrest : ∑ i ∈ s.erase m, (b i - a i) ≤ R - b m :=
          ih _ hcard (s.erase m) (hbounds m hm).2.2
            (fun i hi => ⟨hbm_le i hi, (hbounds i (Finset.mem_of_mem_erase hi)).2.1,
              (hbounds i (Finset.mem_of_mem_erase hi)).2.2⟩)
            (fun i hi j hj hij => hdisj i (Finset.mem_of_mem_erase hi)
              j (Finset.mem_of_mem_erase hj) hij) rfl
        rw [← Finset.add_sum_erase s _ hm]
        linarith [(hbounds m hm).1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      linarith

/-- If open intervals `Ioo (l i) (r i)` indexed by a finite set `s` are pairwise
disjoint modulo `ℤ`, then the sum of their lengths is at most `1`. -/
theorem sum_lengths_le_one_of_disjoint_mod_int {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (l r : ι → ℝ) (hle : ∀ i ∈ s, l i ≤ r i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, ∀ k : ℤ, (i ≠ j ∨ k ≠ 0) →
      Disjoint (Ioo (l i) (r i)) ((fun x => x + (k : ℝ)) '' Ioo (l j) (r j))) :
    ∑ i ∈ s, (r i - l i) ≤ 1 := by
  let a : ι → ℝ := fun i => l i - (⌊l i⌋ : ℝ)
  let b : ι → ℝ := fun i => r i - (⌊l i⌋ : ℝ)
  have ha0 : ∀ i, 0 ≤ a i := fun i => sub_nonneg.mpr (Int.floor_le (l i))
  have ha1 : ∀ i, a i < 1 := fun i => sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (l i))
  have hlen_le1 : ∀ i ∈ s, r i - l i ≤ 1 := by
    intro i hi
    by_contra hgt
    push_neg at hgt
    let z := l i + 1 + (r i - l i - 1) / 2
    have hz1 : z ∈ Ioo (l i) (r i) := ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩
    have hz2 : z ∈ (fun x => x + ((1 : ℤ) : ℝ)) '' Ioo (l i) (r i) :=
      ⟨z - 1, ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩, by push_cast; ring⟩
    exact Set.disjoint_left.mp (hdisj i hi i hi 1 (Or.inr one_ne_zero)) hz1 hz2
  -- Split each interval `[a i, b i]` into at most two pieces in `[0, 1]`.
  let t : Finset (ι × Bool) := s.biUnion fun i => { (i, false), (i, true) }
  let a' : ι × Bool → ℝ := fun p =>
    if p.2 then 0 else a p.1
  let b' : ι × Bool → ℝ := fun p =>
    if p.2 then max 0 (b p.1 - 1) else min 1 (b p.1)
  have ht_mem : ∀ p ∈ t, p.1 ∈ s := by
    intro p hp
    simp only [t, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨i, hi, rfl | rfl⟩ <;> exact hi
  have hpiece_mem : ∀ i ∈ s, ∀ (flag : Bool) (z : ℝ), z ∈ Ioo (a' (i, flag)) (b' (i, flag)) →
      ∃ k : ℤ, z + (k : ℝ) ∈ Ioo (l i) (r i) := by
    intro i _ flag z hz
    cases flag with
    | false =>
      simp only [a', b', Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hz
      refine ⟨⌊l i⌋, ?_⟩
      simp only [mem_Ioo]
      have h1 : a i + (⌊l i⌋ : ℝ) = l i := by simp [a]
      have h2 : b i + (⌊l i⌋ : ℝ) = r i := by simp [b]
      exact ⟨by linarith [hz.1], by linarith [lt_of_lt_of_le hz.2 (min_le_right _ _)]⟩
    | true =>
      simp only [a', b', ↓reduceIte, mem_Ioo] at hz
      have hb1 : 0 < b i - 1 := by
        by_contra hle; push_neg at hle
        rw [max_eq_left hle] at hz; linarith
      rw [max_eq_right hb1.le] at hz
      refine ⟨⌊l i⌋ + 1, ?_⟩
      simp only [mem_Ioo, Int.cast_add, Int.cast_one]
      have h1 : a i + (⌊l i⌋ : ℝ) = l i := by simp [a]
      have h2 : b i + (⌊l i⌋ : ℝ) = r i := by simp [b]
      exact ⟨by linarith [ha1 i, hz.1], by linarith [hz.2]⟩
  have hsum_eq : ∑ p ∈ t, (b' p - a' p) = ∑ i ∈ s, (r i - l i) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_pair (by simp)]
      have hba : b i - a i = r i - l i := by dsimp only [a, b]; ring
      have hble : b i ≤ a i + 1 := by linarith [hlen_le1 i hi]
      have hle' : a i ≤ b i := by linarith [hle i hi]
      simp only [a', b', Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : b i ≤ 1
      · rw [min_eq_right h1, max_eq_left (by linarith)]; linarith
      · push Not at h1
        rw [min_eq_left h1.le, max_eq_right (by linarith)]; linarith
    · intro i _ j _ hij
      change Disjoint ({(i, false), (i, true)} : Finset (ι × Bool)) {(j, false), (j, true)}
      rw [Finset.disjoint_left]
      intro p hpi hpj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpi hpj
      rcases hpi with rfl | rfl <;> rcases hpj with h | h <;> simp_all
  rw [← hsum_eq]
  have hle_sub : ∑ p ∈ t, (b' p - a' p) ≤ (1 : ℝ) - 0 := by
    refine sum_lengths_le_of_disjoint_Ioo t a' b' zero_le_one ?_ ?_
    · intro p hp
      have hi := ht_mem p hp
      cases hflag : p.2 with
      | false =>
        simp only [a', b', hflag, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ha0 p.1, le_min (ha1 p.1).le (by dsimp only [a, b]; linarith [hle p.1 hi]), min_le_left _ _⟩
      | true =>
        simp only [a', b', hflag, ↓reduceIte]
        exact ⟨le_rfl, le_max_left _ _, max_le zero_le_one (by linarith [ha1 p.1, hlen_le1 p.1 hi])⟩
    · intro p hp q hq hpq
      rw [Set.disjoint_left]
      intro z hzp hzq
      obtain ⟨kp, hkp⟩ := hpiece_mem p.1 (ht_mem p hp) p.2 z (by simpa using hzp)
      obtain ⟨kq, hkq⟩ := hpiece_mem q.1 (ht_mem q hq) q.2 z (by simpa using hzq)
      have hmem : z + (kp : ℝ) ∈ (fun x => x + ((kp - kq : ℤ) : ℝ)) '' Ioo (l q.1) (r q.1) :=
        ⟨z + (kq : ℝ), hkq, by push_cast; ring⟩
      by_cases hij : p.1 ≠ q.1
      · exact Set.disjoint_left.mp (hdisj p.1 (ht_mem p hp) q.1 (ht_mem q hq) (kp - kq)
          (Or.inl hij)) hkp hmem
      · push Not at hij
        have hflag_ne : p.2 ≠ q.2 := fun hf => hpq (Prod.ext hij hf)
        have hk_ne : kp - kq ≠ 0 := by
          cases hp2 : p.2 <;> cases hq2 : q.2
          · exact absurd (hp2.trans hq2.symm) hflag_ne
          · have hb1 : 0 < b q.1 - 1 := by
              simp only [a', b', hq2, ↓reduceIte, mem_Ioo] at hzq
              by_contra hle; push Not at hle; rw [max_eq_left hle] at hzq; linarith
            simp only [a', b', hp2, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hzp
            simp only [a', b', hq2, ↓reduceIte, max_eq_right hb1.le, mem_Ioo] at hzq
            have : b q.1 - 1 ≤ a p.1 := by rw [hij]; linarith [hlen_le1 q.1 (ht_mem q hq)]
            linarith
          · have hb1 : 0 < b p.1 - 1 := by
              simp only [a', b', hp2, ↓reduceIte, mem_Ioo] at hzp
              by_contra hle; push Not at hle; rw [max_eq_left hle] at hzp; linarith
            simp only [a', b', hp2, ↓reduceIte, max_eq_right hb1.le, mem_Ioo] at hzp
            simp only [a', b', hq2, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hzq
            have : b p.1 - 1 ≤ a q.1 := by rw [← hij]; linarith [hlen_le1 p.1 (ht_mem p hp)]
            linarith
          · exact absurd (hp2.trans hq2.symm) hflag_ne
        rw [hij] at hkp
        exact Set.disjoint_left.mp (hdisj q.1 (ht_mem q hq) q.1 (ht_mem q hq) (kp - kq)
          (Or.inr hk_ne)) hkp hmem
  linarith

/-! ### Denjoy's theorem -/

private theorem continuous_of_monotone_denseRange {h : ℝ → ℝ} (hmono : Monotone h)
    (hdense : DenseRange h) : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨u, hu⟩ := hdense.exists_mem_open (s := Ioo (h x - ε) (h x)) isOpen_Ioo
    ⟨h x - ε / 2, by linarith, by linarith⟩
  obtain ⟨v, hv⟩ := hdense.exists_mem_open (s := Ioo (h x) (h x + ε)) isOpen_Ioo
    ⟨h x + ε / 2, by linarith, by linarith⟩
  have hux : u < x := by
    by_contra hle; push Not at hle
    have h1 : h x ≤ h u := hmono hle
    linarith [hu.2]
  have hxv : x < v := by
    by_contra hle; push Not at hle
    have h1 : h v ≤ h x := hmono hle
    linarith [hv.1]
  refine ⟨min (x - u) (v - x), by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hdu : u < y := by linarith [(abs_lt.mp hy).1, min_le_left (x - u) (v - x)]
  have hdv : y < v := by linarith [(abs_lt.mp hy).2, min_le_right (x - u) (v - x)]
  rw [abs_lt]
  exact ⟨by linarith [hmono hdu.le, hu.1], by linarith [hmono hdv.le, hv.2]⟩

private theorem isUnit_of_deriv_pos (f : CircleDeg1Lift)
    (hdiff : Differentiable ℝ f) (hpos : ∀ x, 0 < deriv f x) : IsUnit f := by
  have hcont : Continuous f := hdiff.continuous
  have hsurj : Surjective f := f.continuous_iff_surjective.mp hcont
  have hstrict : StrictMono f := strictMono_of_deriv_pos hpos
  exact f.isUnit_iff_bijective.mpr ⟨hstrict.injective, hsurj⟩

private theorem deriv_add_int (f : CircleDeg1Lift) (hdiff : Differentiable ℝ f) (k : ℤ) (x : ℝ) :
    deriv f (x + (k : ℝ)) = deriv f x := by
  have h1 : HasDerivAt (fun t => f (t + (k : ℝ))) (deriv f (x + (k : ℝ)) * 1) x :=
    (hdiff (x + (k : ℝ))).hasDerivAt.comp x ((hasDerivAt_id x).add_const (k : ℝ))
  have h2 : (fun t => f (t + (k : ℝ))) = fun t => f t + (k : ℝ) := by
    ext t; exact f.map_add_int t k
  rw [h2] at h1
  have h3 : HasDerivAt (fun t => f t + (k : ℝ)) (deriv f x) x :=
    (hdiff x).hasDerivAt.add_const (k : ℝ)
  simpa using h1.unique h3

private theorem log_deriv_lipschitz (f : CircleDeg1Lift)
    (hC2 : ContDiff ℝ 2 f) (hpos : ∀ x, 0 < deriv f x) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ x y : ℝ, |Real.log (deriv f x) - Real.log (deriv f y)| ≤ V * |x - y| := by
  have hdiff : Differentiable ℝ f := hC2.differentiable (by norm_num)
  have hC1_df : ContDiff ℝ 1 (deriv f) := by
    exact hC2.deriv' (n := 1)
  have hcont_df : Continuous (deriv f) := hC1_df.continuous
  have hdiff_df : Differentiable ℝ (deriv f) := hC1_df.differentiable (by norm_num)
  have hcont_d2f : Continuous (deriv (deriv f)) := hC1_df.continuous_deriv (by norm_num)
  have hper_df : ∀ x (k : ℤ), deriv f (x + (k : ℝ)) = deriv f x := fun x k =>
    deriv_add_int f hdiff k x
  have hper_d2f : ∀ x (k : ℤ), deriv (deriv f) (x + (k : ℝ)) = deriv (deriv f) x := by
    intro x k
    have h1 := (hdiff_df (x + (k : ℝ))).hasDerivAt.comp x ((hasDerivAt_id x).add_const (k : ℝ))
    have h2 : (deriv f ∘ fun t : ℝ => id t + (k : ℝ)) = deriv f := by
      ext t; exact hper_df t k
    rw [h2] at h1
    simpa using h1.unique (hdiff_df x).hasDerivAt
  obtain ⟨xm, -, hxm_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hcont_df.continuousOn
  obtain ⟨xK, -, hxK_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hcont_d2f.abs.continuousOn
  let m : ℝ := deriv f xm
  let K : ℝ := |deriv (deriv f) xK|
  have hm_pos : 0 < m := hpos xm
  have hK_nonneg : 0 ≤ K := abs_nonneg _
  have hm_le : ∀ x : ℝ, m ≤ deriv f x := by
    intro x
    have hfr : deriv f (Int.fract x) = deriv f x := by
      have := hper_df (Int.fract x) ⌊x⌋
      rw [Int.fract_add_floor x] at this
      exact this.symm
    rw [← hfr]
    exact hxm_min ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hK_ge : ∀ x : ℝ, |deriv (deriv f) x| ≤ K := by
    intro x
    have hfr : deriv (deriv f) (Int.fract x) = deriv (deriv f) x := by
      have := hper_d2f (Int.fract x) ⌊x⌋
      rw [Int.fract_add_floor x] at this
      exact this.symm
    rw [← hfr]
    exact hxK_max ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  let g : ℝ → ℝ := fun x => Real.log (deriv f x)
  have hg_hasDeriv : ∀ x : ℝ, HasDerivAt g (deriv (deriv f) x / deriv f x) x := fun x =>
    (hdiff_df x).hasDerivAt.log (hpos x).ne'
  have hg_bd : ∀ x : ℝ, ‖deriv g x‖ ≤ K / m := by
    intro x
    rw [(hg_hasDeriv x).deriv, Real.norm_eq_abs, abs_div, abs_of_pos (hpos x)]
    exact div_le_div₀ hK_nonneg (hK_ge x) hm_pos (hm_le x)
  refine ⟨K / m, by positivity, fun x y => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hg_hasDeriv z).differentiableAt) (fun z _ => hg_bd z) convex_univ
    (mem_univ y) (mem_univ x)
  simpa [g, Real.norm_eq_abs] using h

private theorem hasDerivAt_pow_circle (f : CircleDeg1Lift)
    (hdiff : Differentiable ℝ f) (hpos : ∀ x, 0 < deriv f x) :
    ∀ (n : ℕ) (x : ℝ),
      HasDerivAt (f ^ n : CircleDeg1Lift)
        (∏ k ∈ Finset.range n, deriv f ((f ^ k : CircleDeg1Lift) x)) x := by
  intro n
  induction n with
  | zero =>
    intro x
    simpa [CircleDeg1Lift.coe_one] using hasDerivAt_id x
  | succ n ih =>
    intro x
    have hcomp : HasDerivAt (fun t => f ((f ^ n : CircleDeg1Lift) t))
        (deriv f ((f ^ n : CircleDeg1Lift) x) *
          ∏ k ∈ Finset.range n, deriv f ((f ^ k : CircleDeg1Lift) x)) x :=
      (hdiff ((f ^ n : CircleDeg1Lift) x)).hasDerivAt.comp x (ih x)
    have hfun : (fun t => f ((f ^ n : CircleDeg1Lift) t)) = ⇑(f ^ (n + 1) : CircleDeg1Lift) := by
      ext t
      rw [pow_succ', CircleDeg1Lift.mul_apply]
    rw [hfun] at hcomp
    rw [Finset.prod_range_succ, mul_comm]
    exact hcomp

private theorem hasDerivAt_units_inv_pow (u : CircleDeg1Liftˣ)
    (hdiff : Differentiable ℝ (u : CircleDeg1Lift))
    (hpos : ∀ x, 0 < deriv (u : CircleDeg1Lift) x) (q : ℕ) (x : ℝ) :
    let w : CircleDeg1Liftˣ := (u ^ q)⁻¹
    HasDerivAt (w : CircleDeg1Lift)
      (deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) ((w : CircleDeg1Lift) x))⁻¹ x := by
  intro w
  let g : ℝ → ℝ := ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift)
  let ginv : ℝ → ℝ := (w : CircleDeg1Lift)
  have hgd : HasDerivAt g (deriv g (ginv x)) (ginv x) := by
    have h := hasDerivAt_pow_circle (u : CircleDeg1Lift) hdiff hpos q (ginv x)
    have hval : ⇑((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) = ⇑((u : CircleDeg1Lift) ^ q) := by
      simp [Units.val_pow_eq_pow_val]
    rw [← hval] at h
    exact h.differentiableAt.hasDerivAt
  have hg_pos : 0 < deriv g (ginv x) := by
    have h := hasDerivAt_pow_circle (u : CircleDeg1Lift) hdiff hpos q (ginv x)
    have hval : ⇑((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) = ⇑((u : CircleDeg1Lift) ^ q) := by
      simp [Units.val_pow_eq_pow_val]
    rw [← hval] at h
    rw [h.deriv]
    exact Finset.prod_pos fun k _ => hpos _
  have hcont_ginv : ContinuousAt ginv x := by
    have hcont : Continuous ginv := by
      have hsurj : Surjective ginv := fun y =>
        ⟨g y, by
          change (((w * (u ^ q : CircleDeg1Liftˣ) : CircleDeg1Liftˣ) : CircleDeg1Lift) y) = y
          simp [w]⟩
      exact (w : CircleDeg1Lift).continuous_iff_surjective.mpr hsurj
    exact hcont.continuousAt
  have hinv_eq : ∀ᶠ y in 𝓝 x, g (ginv y) = y :=
    Filter.Eventually.of_forall fun y => by
      change ((((u ^ q : CircleDeg1Liftˣ) * w : CircleDeg1Liftˣ) : CircleDeg1Lift) y) = y
      simp [w]
  exact hgd.of_local_left_inverse hcont_ginv hg_pos.ne' hinv_eq

private theorem semiconj_iterate_int (u : CircleDeg1Liftˣ) (h : CircleDeg1Lift) (α : ℝ)
    (hsemi : ∀ x, h ((u : CircleDeg1Lift) x) = h x + α) (n : ℤ) (x : ℝ) :
    h (((u ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x) = h x + (n : ℝ) * α := by
  have hnat : ∀ (m : ℕ) (y : ℝ),
      h (((u ^ m : CircleDeg1Liftˣ) : CircleDeg1Lift) y) = h y + (m : ℝ) * α := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      have hstep : (((u ^ (m + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) y) =
          (u : CircleDeg1Lift) (((u ^ m : CircleDeg1Liftˣ) : CircleDeg1Lift) y) := by
        rw [pow_succ', Units.val_mul, CircleDeg1Lift.mul_apply]
      rw [hstep, hsemi, ih]; push_cast; ring
  cases n with
  | ofNat m =>
    simpa [zpow_natCast] using hnat m x
  | negSucc m =>
    let y := (((u ^ (Int.negSucc m) : CircleDeg1Liftˣ) : CircleDeg1Lift) x)
    have hback : (((u ^ (m + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) y) = x := by
      change (((u ^ (m + 1) : CircleDeg1Liftˣ) * (u ^ (Int.negSucc m) : CircleDeg1Liftˣ) :
        CircleDeg1Liftˣ) : CircleDeg1Lift) x = x
      rw [← zpow_natCast u (m + 1), ← zpow_add]
      have : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
      rw [this, zpow_zero]; rfl
    have hy := hnat (m + 1) y
    rw [hback] at hy
    have hcast : (Int.negSucc m : ℝ) = -((m + 1 : ℕ) : ℝ) := by
      push_cast [Int.cast_negSucc]; ring
    rw [hcast]; linarith

private theorem denjoy_distortion_ge (f : CircleDeg1Lift) (u : CircleDeg1Liftˣ)
    (hu : (u : CircleDeg1Lift) = f)
    (h : CircleDeg1Lift) (α : ℝ) (hsemi : ∀ x, h (f x) = h x + α)
    (hdiff : Differentiable ℝ f) (hpos : ∀ x, 0 < deriv f x)
    {V : ℝ} (hV : ∀ x y : ℝ, |Real.log (deriv f x) - Real.log (deriv f y)| ≤ V * |x - y|)
    {q : ℕ} (hq_pos : 0 < q) (hirr : Irrational α)
    (hbest : ∀ j : ℕ, 0 < j → j < q → circDist ((q : ℝ) * α) 0 < circDist ((j : ℝ) * α) 0)
    (x : ℝ) :
    Real.exp (-V) ≤
      deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) x *
        deriv (((u ^ q)⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift) x := by
  obtain ⟨p, hp⟩ := exists_int_abs_eq_circDist ((q : ℝ) * α) 0
  let δ : ℝ := (q : ℝ) * α - (p : ℝ)
  have hδ_abs : |δ| = circDist ((q : ℝ) * α) 0 := by simpa [δ] using hp
  have hδ_le_half : |δ| ≤ 1 / 2 := hδ_abs ▸ circDist_le_half _ _
  have hδ_pos : 0 < |δ| := hδ_abs ▸ circDist_irrational_mul_pos hirr hq_pos
  have hsemi_u : ∀ t, h ((u : CircleDeg1Lift) t) = h t + α := fun t => by rw [hu]; exact hsemi t
  let w : CircleDeg1Liftˣ := (u ^ q)⁻¹
  let y : ℝ := (w : CircleDeg1Lift) x + (p : ℝ)
  have hwk_eq : ∀ k : ℕ, h (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) x) = h x + (k : ℝ) * α :=
    fun k => by simpa [zpow_natCast] using semiconj_iterate_int u h α hsemi_u k x
  have hwy_eq : ∀ k : ℕ,
      h (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) y) = h x + (k : ℝ) * α - δ := by
    intro k
    have h1 := semiconj_iterate_int u h α hsemi_u k y
    have h2 : h y = h x - δ := by
      rw [show y = (w : CircleDeg1Lift) x + (p : ℝ) from rfl, h.map_add_int]
      have h3 := semiconj_iterate_int u h α hsemi_u (-(q : ℤ)) x
      have hw_eq : (w : CircleDeg1Lift) = ((u ^ (-(q : ℤ)) : CircleDeg1Liftˣ) : CircleDeg1Lift) := by
        simp [w, zpow_neg, zpow_natCast]
      rw [← hw_eq] at h3
      rw [h3]; simp only [Int.cast_neg, Int.cast_natCast, δ]; ring
    rw [h2] at h1; rw [zpow_natCast, Int.cast_natCast] at h1; linarith
  let l : ℕ → ℝ := fun k =>
    min (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) x)
        (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) y)
  let r : ℕ → ℝ := fun k =>
    max (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) x)
        (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) y)
  have hdisj : ∀ i ∈ Finset.range q, ∀ j ∈ Finset.range q, ∀ m : ℤ, (i ≠ j ∨ m ≠ 0) →
      Disjoint (Ioo (l i) (r i)) ((fun t => t + (m : ℝ)) '' Ioo (l j) (r j)) := by
    intro i hi j hj m hne
    rw [Finset.mem_range] at hi hj
    rw [Set.disjoint_left]
    intro z hzi ⟨z', hz', hz_eq⟩
    have hhz : h z = h z' + (m : ℝ) := by rw [← hz_eq, h.map_add_int]
    -- Both `h z - (h x + i * α)` and `h z' - (h x + j * α)` lie between `min 0 (-δ)` and `max 0 (-δ)`.
    have hsame_bd : |((i : ℝ) - (j : ℝ)) * α - (m : ℝ)| ≤ |δ| := by
      have hlo_i : min 0 (-δ) ≤ h z - (h x + (i : ℝ) * α) := by
        have hlo : h (l i) ≤ h z := h.mono hzi.1.le
        have hmin_eq : h (l i) = min (h x + (i : ℝ) * α) (h x + (i : ℝ) * α - δ) := by
          dsimp only [l]; rw [h.monotone.map_min, hwk_eq i, hwy_eq i]
        rw [hmin_eq] at hlo
        rcases le_or_gt 0 δ with hδ0 | hδ0
        · rw [min_eq_right (by linarith)] at hlo ⊢; linarith
        · rw [min_eq_left (by linarith)] at hlo ⊢; linarith
      have hhi_i : h z - (h x + (i : ℝ) * α) ≤ max 0 (-δ) := by
        have hhi' : h z ≤ h (r i) := h.mono hzi.2.le
        have hmax_eq : h (r i) = max (h x + (i : ℝ) * α) (h x + (i : ℝ) * α - δ) := by
          dsimp only [r]; rw [h.monotone.map_max, hwk_eq i, hwy_eq i]
        rw [hmax_eq] at hhi'
        rcases le_or_gt 0 δ with hδ0 | hδ0
        · rw [max_eq_left (by linarith)] at hhi' ⊢; linarith
        · rw [max_eq_right (by linarith)] at hhi' ⊢; linarith
      have hlo_j : min 0 (-δ) ≤ h z' - (h x + (j : ℝ) * α) := by
        have hlo : h (l j) ≤ h z' := h.mono hz'.1.le
        have hmin_eq : h (l j) = min (h x + (j : ℝ) * α) (h x + (j : ℝ) * α - δ) := by
          dsimp only [l]; rw [h.monotone.map_min, hwk_eq j, hwy_eq j]
        rw [hmin_eq] at hlo
        rcases le_or_gt 0 δ with hδ0 | hδ0
        · rw [min_eq_right (by linarith)] at hlo ⊢; linarith
        · rw [min_eq_left (by linarith)] at hlo ⊢; linarith
      have hhi_j : h z' - (h x + (j : ℝ) * α) ≤ max 0 (-δ) := by
        have hhi' : h z' ≤ h (r j) := h.mono hz'.2.le
        have hmax_eq : h (r j) = max (h x + (j : ℝ) * α) (h x + (j : ℝ) * α - δ) := by
          dsimp only [r]; rw [h.monotone.map_max, hwk_eq j, hwy_eq j]
        rw [hmax_eq] at hhi'
        rcases le_or_gt 0 δ with hδ0 | hδ0
        · rw [max_eq_left (by linarith)] at hhi' ⊢; linarith
        · rw [max_eq_right (by linarith)] at hhi' ⊢; linarith
      have hdiff_eq : ((i : ℝ) - (j : ℝ)) * α - (m : ℝ) =
          (h z' - (h x + (j : ℝ) * α)) - (h z - (h x + (i : ℝ) * α)) := by linarith
      rw [hdiff_eq, abs_le]
      rcases le_or_gt 0 δ with hδ0 | hδ0
      · rw [min_eq_right (by linarith)] at hlo_i hlo_j
        rw [max_eq_left (by linarith)] at hhi_i hhi_j
        rw [abs_of_nonneg hδ0]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_left (by linarith)] at hlo_i hlo_j
        rw [max_eq_right (by linarith)] at hhi_i hhi_j
        rw [abs_of_neg hδ0]; exact ⟨by linarith, by linarith⟩
    by_cases hij : i = j
    · subst hij
      have hm_ne : m ≠ 0 := hne.resolve_left (not_not.mpr rfl)
      have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
        have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
        exact_mod_cast this
      simp only [sub_self, zero_mul, zero_sub, abs_neg] at hsame_bd
      linarith
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hcd := hbest (j - i) (by omega) (by omega)
        have hle := circDist_le_abs_sub_int (((j - i : ℕ) : ℝ) * α) 0 (-m)
        have hcast : |((j - i : ℕ) : ℝ) * α - 0 - ((-m : ℤ) : ℝ)| =
            |((i : ℝ) - (j : ℝ)) * α - (m : ℝ)| := by
          rw [Nat.cast_sub hlt.le, Int.cast_neg, sub_zero, ← abs_neg]; ring_nf
        rw [hcast] at hle
        linarith
      · have hcd := hbest (i - j) (by omega) (by omega)
        have hle := circDist_le_abs_sub_int (((i - j : ℕ) : ℝ) * α) 0 m
        have hcast : |((i - j : ℕ) : ℝ) * α - 0 - (m : ℝ)| =
            |((i : ℝ) - (j : ℝ)) * α - (m : ℝ)| := by
          rw [Nat.cast_sub hgt.le, sub_zero]
        rw [hcast] at hle
        linarith
  have hsum_le1 : ∑ k ∈ Finset.range q, (r k - l k) ≤ 1 :=
    sum_lengths_le_one_of_disjoint_mod_int (Finset.range q) l r
      (fun k _ => min_le_max) hdisj
  have habs_eq : ∀ k : ℕ,
      |(((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) x) -
        (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) y)| = r k - l k := by
    intro k
    dsimp only [r, l]
    rw [abs_sub_comm]
    exact (max_sub_min_eq_abs _ _).symm
  have hdq_x_deriv : deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) x =
      ∏ k ∈ Finset.range q, deriv f (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by
    have h := hasDerivAt_pow_circle f hdiff hpos q x
    have hval : ⇑((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) = ⇑(f ^ q) := by
      simp [Units.val_pow_eq_pow_val, hu]
    rw [← hval] at h
    rw [h.deriv]
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 1; simp [Units.val_pow_eq_pow_val, hu]
  have hdq_y_deriv : deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) y =
      ∏ k ∈ Finset.range q, deriv f (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) y) := by
    have h := hasDerivAt_pow_circle f hdiff hpos q y
    have hval : ⇑((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) = ⇑(f ^ q) := by
      simp [Units.val_pow_eq_pow_val, hu]
    rw [← hval] at h
    rw [h.deriv]
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 1; simp [Units.val_pow_eq_pow_val, hu]
  have hlog_x : Real.log (deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) x) =
      ∑ k ∈ Finset.range q,
        Real.log (deriv f (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) x)) := by
    rw [hdq_x_deriv, Real.log_prod]
    intro k _; exact (hpos _).ne'
  have hlog_y : Real.log (deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) y) =
      ∑ k ∈ Finset.range q,
        Real.log (deriv f (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) y)) := by
    rw [hdq_y_deriv, Real.log_prod]
    intro k _; exact (hpos _).ne'
  have hV_nonneg : 0 ≤ V := by
    by_contra hneg; push_neg at hneg
    have h1 := hV 0 1
    have h2 : |Real.log (deriv f 0) - Real.log (deriv f 1)| ≥ 0 := abs_nonneg _
    have h3 : |(0 : ℝ) - 1| = 1 := by norm_num
    rw [h3, mul_one] at h1
    linarith
  have hlog_diff :
      |Real.log (deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) x) -
        Real.log (deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) y)| ≤ V := by
    rw [hlog_x, hlog_y, ← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.range q,
          (Real.log (deriv f (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) x)) -
            Real.log (deriv f (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) y)))|
          ≤ ∑ k ∈ Finset.range q,
              |Real.log (deriv f (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) x)) -
                Real.log (deriv f (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) y))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range q,
            V * |(((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) x) -
              (((u ^ k : CircleDeg1Liftˣ) : CircleDeg1Lift) y)| :=
            Finset.sum_le_sum fun k _ => hV _ _
      _ = V * ∑ k ∈ Finset.range q, (r k - l k) := by
            simp_rw [habs_eq, ← Finset.mul_sum]
      _ ≤ V * 1 := mul_le_mul_of_nonneg_left hsum_le1 hV_nonneg
      _ = V := mul_one V
  have hdiff_uq : Differentiable ℝ ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) := by
    intro t
    have h := hasDerivAt_pow_circle f hdiff hpos q t
    have hval : ⇑((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) = ⇑(f ^ q) := by
      simp [Units.val_pow_eq_pow_val, hu]
    rw [← hval] at h
    exact h.differentiableAt
  have hper_y : deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) y =
      deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) ((w : CircleDeg1Lift) x) :=
    deriv_add_int ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) hdiff_uq p ((w : CircleDeg1Lift) x)
  have hinv_d : deriv (w : CircleDeg1Lift) x =
      (deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) ((w : CircleDeg1Lift) x))⁻¹ := by
    have hdu := hasDerivAt_units_inv_pow u (by rwa [hu]) (by rwa [hu]) q x
    exact hdu.deriv
  have hdx_pos : 0 < deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) x := by
    rw [hdq_x_deriv]; exact Finset.prod_pos fun k _ => hpos _
  have hdy_pos : 0 < deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) y := by
    rw [hdq_y_deriv]; exact Finset.prod_pos fun k _ => hpos _
  have hprod_pos : 0 < deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) x *
      deriv (w : CircleDeg1Lift) x := by
    rw [hinv_d, ← hper_y]; exact mul_pos hdx_pos (inv_pos.mpr hdy_pos)
  have hlog_ge : -V ≤ Real.log (deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) x *
      deriv (w : CircleDeg1Lift) x) := by
    rw [hinv_d, ← hper_y, Real.log_mul hdx_pos.ne' (inv_pos.mpr hdy_pos).ne', Real.log_inv]
    have := (abs_le.mp hlog_diff).1
    linarith
  calc
    Real.exp (-V) ≤ Real.exp (Real.log (deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) x *
        deriv (w : CircleDeg1Lift) x)) := Real.exp_le_exp.mpr hlog_ge
    _ = deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) x *
        deriv (w : CircleDeg1Lift) x := Real.exp_log hprod_pos

/-- **Denjoy's Theorem**: Every `C²` orientation-preserving circle diffeomorphism
lift with irrational translation number has dense forward orbits modulo `ℤ`. -/
theorem denjoy_dense (f : CircleDeg1Lift) (hC2 : ContDiff ℝ 2 f)
    (hpos : ∀ x, 0 < deriv f x) (hirr : Irrational f.translationNumber) :
    ∀ x y : ℝ, ∀ ε > 0, ∃ (n : ℕ) (k : ℤ), |(f ^ n) x - (k : ℝ) - y| < ε := by
  set α := f.translationNumber with hα_def
  have hdiff : Differentiable ℝ f := hC2.differentiable (by norm_num)
  have hunit : IsUnit f := isUnit_of_deriv_pos f hdiff hpos
  obtain ⟨u, hu⟩ := hunit
  -- Semiconjugacy `h` to the irrational translation `R_α`.
  let Rα : CircleDeg1Lift := (CircleDeg1Lift.translate (Multiplicative.ofAdd α) : CircleDeg1Lift)
  have hRα_bij : Bijective Rα :=
    (CircleDeg1Lift.toOrderIso (CircleDeg1Lift.translate (Multiplicative.ofAdd α))).bijective
  have hRα_tau : Rα.translationNumber = α := CircleDeg1Lift.translationNumber_translate α
  have hsemi_ex : ∃ h : CircleDeg1Lift, Semiconj h f Rα :=
    CircleDeg1Lift.semiconj_of_bijective_of_translationNumber_eq
      (CircleDeg1Lift.isUnit_iff_bijective.mp ⟨u, hu⟩) hRα_bij (hRα_tau.symm)
  obtain ⟨h, hsemi_raw⟩ := hsemi_ex
  have hsemi : ∀ x, h (f x) = h x + α := fun x => by
    have := hsemi_raw x
    simpa [Rα, CircleDeg1Lift.translate_apply, add_comm] using this
  -- `h` has dense range because `R_α` has dense orbits modulo `ℤ`.
  have hdense : DenseRange h := by
    intro y
    rw [Metric.mem_closure_range_iff]
    intro ε hε
    obtain ⟨n, k, hnk⟩ := irrational_rotation_dense hirr (h 0) y hε
    refine ⟨(f ^ n) 0 - (k : ℝ), ?_⟩
    rw [Real.dist_eq, h.map_sub_int]
    have hiter : h ((f ^ n) 0) = h 0 + (n : ℝ) * α := by
      have := semiconj_iterate_int u h α (fun t => by rw [hu]; exact hsemi t) n 0
      simpa [zpow_natCast, Units.val_pow_eq_pow_val, hu] using this
    rw [hiter, abs_sub_comm]
    exact hnk
  have hcont_h : Continuous h := continuous_of_monotone_denseRange h.monotone hdense
  -- Prove `h` is injective by contradiction (Denjoy's distortion argument).
  have hstrict_h : StrictMono h := by
    by_contra hnot
    have hex_eq : ∃ a b : ℝ, a < b ∧ h a = h b := by
      by_contra hall
      push_neg at hall
      exact hnot fun a b hab => lt_of_le_of_ne (h.mono hab.le) (hall a b hab)
    obtain ⟨a, b, hab, hheq⟩ := hex_eq
    let c := h a
    let S : Set ℝ := h ⁻¹' {c}
    have hS_ne : S.Nonempty := ⟨a, rfl⟩
    have hS_bddBelow : BddBelow S := ⟨a - 1, fun t ht => by
      by_contra hlt; push_neg at hlt
      have : h t ≤ h (a - 1) := h.mono hlt.le
      rw [show a - 1 = a - ((1 : ℤ) : ℝ) by push_cast; ring, h.map_sub_int] at this
      have ht_c : h t = c := ht
      have h1 : h t ≤ h a - 1 := by simpa using this
      linarith⟩
    have hS_bddAbove : BddAbove S := ⟨b + 1, fun t ht => by
      by_contra hgt; push_neg at hgt
      have : h (b + 1) ≤ h t := h.mono hgt.le
      rw [h.map_add_one] at this
      have : h t = c := ht
      have hb_eq : h b = c := hheq.symm
      linarith⟩
    let a₀ := sInf S
    let b₀ := sSup S
    have hS_closed : IsClosed S := isClosed_singleton.preimage hcont_h
    have ha₀_mem : a₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bddBelow
    have hb₀_mem : b₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bddAbove
    have ha₀_lt_b₀ : a₀ < b₀ :=
      lt_of_le_of_lt (csInf_le hS_bddBelow (show a ∈ S from rfl))
        (lt_of_lt_of_le hab (le_csSup hS_bddAbove (show b ∈ S from hheq.symm)))
    -- Wandering intervals `I_n = (u^n a₀, u^n b₀)` are pairwise disjoint modulo `ℤ`.
    let ln : ℤ → ℝ := fun n => (((u ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) a₀)
    let rn : ℤ → ℝ := fun n => (((u ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) b₀)
    have hsemi_u : ∀ t, h ((u : CircleDeg1Lift) t) = h t + α := fun t => by rw [hu]; exact hsemi t
    have hln_h : ∀ n : ℤ, h (ln n) = c + (n : ℝ) * α := fun n => by
      have := semiconj_iterate_int u h α hsemi_u n a₀
      have ha_c : h a₀ = c := ha₀_mem
      simpa [ln, ha_c] using this
    have hrn_h : ∀ n : ℤ, h (rn n) = c + (n : ℝ) * α := fun n => by
      have := semiconj_iterate_int u h α hsemi_u n b₀
      have hb_c : h b₀ = c := hb₀_mem
      simpa [rn, hb_c] using this
    have hI_disj : ∀ (F : Finset ℤ), ∑ n ∈ F, (rn n - ln n) ≤ 1 := by
      intro F
      refine sum_lengths_le_one_of_disjoint_mod_int F ln rn
        (fun n _ => ((u ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift).mono ha₀_lt_b₀.le) ?_
      intro n _ m _ k hne
      rw [Set.disjoint_left]
      intro z hzn ⟨z', hzm, hz_eq⟩
      have hhz : h z = c + (n : ℝ) * α :=
        le_antisymm (by rw [← hrn_h n]; exact h.mono hzn.2.le)
                    (by rw [← hln_h n]; exact h.mono hzn.1.le)
      have hhz' : h z' = c + (m : ℝ) * α :=
        le_antisymm (by rw [← hrn_h m]; exact h.mono hzm.2.le)
                    (by rw [← hln_h m]; exact h.mono hzm.1.le)
      have hrel : ((n - m : ℤ) : ℝ) * α = (k : ℝ) := by
        have : h z = h z' + (k : ℝ) := by rw [← hz_eq, h.map_add_int]
        push_cast; linarith
      by_cases hnm : n = m
      · subst hnm
        have hk_ne : k ≠ 0 := hne.resolve_left (not_not.mpr rfl)
        simp only [sub_self, Int.cast_zero, zero_mul] at hrel
        exact hk_ne (by exact_mod_cast hrel.symm)
      · have hnm_ne : ((n - m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hnm)
        have hα_rat : α = (k : ℝ) / ((n - m : ℤ) : ℝ) := (eq_div_iff hnm_ne).mpr (by linarith)
        exact hirr ⟨(k : ℚ) / ((n - m : ℤ) : ℚ), by push_cast at hα_rat ⊢; exact hα_rat.symm⟩
    -- Obtain distortion constant `V`.
    obtain ⟨V, hV_nonneg, hV⟩ := log_deriv_lipschitz f hC2 hpos
    let η : ℝ := Real.exp (-V / 2) * (b₀ - a₀)
    have hη_pos : 0 < η := mul_pos (Real.exp_pos _) (sub_pos.mpr ha₀_lt_b₀)
    -- Only finitely many `n : ℤ` have `rn n - ln n ≥ η`.
    have hfin : {n : ℤ | η ≤ rn n - ln n}.Finite := by
      by_contra hinf
      rw [Set.not_finite] at hinf
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
      obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq M
      have hsum_ge : (M : ℝ) * η ≤ ∑ n ∈ F, (rn n - ln n) := by
        calc
          (M : ℝ) * η = ∑ _n ∈ F, η := by simp [hF_card]
          _ ≤ ∑ n ∈ F, (rn n - ln n) := Finset.sum_le_sum fun n hn => hF_sub hn
      have hgt1 : 1 < (M : ℝ) * η := by
        have := (div_lt_iff₀ hη_pos).mp hM; linarith
      linarith [hI_disj F]
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → rn n - ln n < η := by
      refine ⟨hfin.toFinset.sup Int.natAbs, fun n hn => ?_⟩
      by_contra hge; push_neg at hge
      have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hge
      have hle := Finset.le_sup (f := Int.natAbs) hmem
      omega
    -- Pick a closest return time `q > N` and apply Denjoy distortion + MVT + AM-GM.
    obtain ⟨q, hq_gt, hbest⟩ := irrational_best_return hirr N
    have hq_pos : 0 < q := by omega
    let g : ℝ → ℝ := fun t =>
      (((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) t) +
      ((((u ^ q)⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift) t)
    have hg_hasDeriv : ∀ t : ℝ, HasDerivAt g
        (deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) t +
         deriv (((u ^ q)⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift) t) t := by
      intro t
      have h1 := hasDerivAt_pow_circle f hdiff hpos q t
      have hval : ⇑((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) = ⇑(f ^ q) := by
        simp [Units.val_pow_eq_pow_val, hu]
      rw [← hval] at h1
      have h2 := hasDerivAt_units_inv_pow u (by rwa [hu]) (by rwa [hu]) q t
      exact h1.differentiableAt.hasDerivAt.add h2.differentiableAt.hasDerivAt
    obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope g
      (fun t => deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) t +
                deriv (((u ^ q)⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift) t)
      ha₀_lt_b₀
      (fun t _ => (hg_hasDeriv t).continuousAt.continuousWithinAt)
      (fun t _ => hg_hasDeriv t)
    have hprod_ge : Real.exp (-V) ≤
        deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) ξ *
          deriv (((u ^ q)⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift) ξ :=
      denjoy_distortion_ge f u hu h α hsemi hdiff hpos hV hq_pos hirr hbest ξ
    have hA_pos : 0 < deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) ξ := by
      have h1 := hasDerivAt_pow_circle f hdiff hpos q ξ
      have hval : ⇑((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) = ⇑(f ^ q) := by
        simp [Units.val_pow_eq_pow_val, hu]
      rw [← hval] at h1; rw [h1.deriv]
      exact Finset.prod_pos fun k _ => hpos _
    have hB_pos : 0 < deriv (((u ^ q)⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift) ξ := by
      have h2 := hasDerivAt_units_inv_pow u (by rwa [hu]) (by rwa [hu]) q ξ
      rw [h2.deriv]
      refine inv_pos.mpr ?_
      have h1 := hasDerivAt_pow_circle f hdiff hpos q ((((u ^ q)⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift) ξ)
      have hval : ⇑((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) = ⇑(f ^ q) := by
        simp [Units.val_pow_eq_pow_val, hu]
      rw [← hval] at h1; rw [h1.deriv]
      exact Finset.prod_pos fun k _ => hpos _
    have hamgm : 2 * Real.exp (-V / 2) ≤
        deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) ξ +
          deriv (((u ^ q)⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift) ξ := by
      have hsq : (Real.exp (-V / 2)) ^ 2 = Real.exp (-V) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h4 : (2 * Real.exp (-V / 2)) ^ 2 ≤
          (deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) ξ +
            deriv (((u ^ q)⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift) ξ) ^ 2 := by
        nlinarith [sq_nonneg (deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) ξ -
          deriv (((u ^ q)⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift) ξ), hprod_ge, hsq]
      nlinarith [Real.exp_pos (-V / 2), hA_pos, hB_pos, h4]
    have hgb_sub : g b₀ - g a₀ = (rn q - ln q) + (rn (-(q : ℤ)) - ln (-(q : ℤ))) := by
      have hq_inv : ((u ^ q)⁻¹ : CircleDeg1Liftˣ) = u ^ (-(q : ℤ)) := by
        simp [zpow_neg, zpow_natCast]
      have hq_nat : (u ^ q : CircleDeg1Liftˣ) = u ^ (q : ℤ) := by simp [zpow_natCast]
      dsimp only [g, rn, ln]
      rw [hq_inv, hq_nat]; ring
    have hslope_mul : g b₀ - g a₀ =
        (deriv ((u ^ q : CircleDeg1Liftˣ) : CircleDeg1Lift) ξ +
          deriv (((u ^ q)⁻¹ : CircleDeg1Liftˣ) : CircleDeg1Lift) ξ) * (b₀ - a₀) := by
      have := (eq_div_iff (sub_ne_zero.mpr ha₀_lt_b₀.ne')).mp hξ
      linarith
    have hlow : 2 * η ≤ (rn q - ln q) + (rn (-(q : ℤ)) - ln (-(q : ℤ))) := by
      rw [← hgb_sub, hslope_mul]
      calc
        2 * η = 2 * Real.exp (-V / 2) * (b₀ - a₀) := by simp [η]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hamgm (sub_pos.mpr ha₀_lt_b₀).le
    have h1 : rn q - ln q < η := hN (q : ℤ) (by simpa using hq_gt)
    have h2 : rn (-(q : ℤ)) - ln (-(q : ℤ)) < η := hN (-(q : ℤ)) (by simpa using hq_gt)
    linarith
  -- Deduce density of every forward orbit from strict monotonicity of `h`.
  intro x y ε hε
  have hlt1 : h (y - ε) < h y := hstrict_h (by linarith)
  have hlt2 : h y < h (y + ε) := hstrict_h (by linarith)
  let δ := min (h y - h (y - ε)) (h (y + ε) - h y)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨n, k, hnk⟩ := irrational_rotation_dense hirr (h x) (h y) hδ_pos
  refine ⟨n, k, ?_⟩
  have hiter : h ((f ^ n) x - (k : ℝ)) = h x + (n : ℝ) * α - (k : ℝ) := by
    rw [h.map_sub_int]
    have := semiconj_iterate_int u h α (fun t => by rw [hu]; exact hsemi t) n x
    simpa [zpow_natCast, Units.val_pow_eq_pow_val, hu] using this
  have hbd := abs_lt.mp hnk
  have hlo : h (y - ε) < h ((f ^ n) x - (k : ℝ)) := by
    rw [hiter]; linarith [min_le_left (h y - h (y - ε)) (h (y + ε) - h y)]
  have hhi : h ((f ^ n) x - (k : ℝ)) < h (y + ε) := by
    rw [hiter]; linarith [min_le_right (h y - h (y - ε)) (h (y + ε) - h y)]
  have hylo : y - ε < (f ^ n) x - (k : ℝ) := by
    by_contra hle; push_neg at hle; linarith [h.mono hle]
  have hyhi : (f ^ n) x - (k : ℝ) < y + ε := by
    by_contra hge; push_neg at hge; linarith [h.mono hge]
  rw [abs_lt]; constructor <;> linarith

end ToralFSN
