module

public import ToralFSN.Implicit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

/-- The control parameter and the singular parameter, in that order. -/
abbrev Params := ℝ × ℝ

/-- The local return section in normalized coordinates (x,y,z). -/
abbrev Sect := ℝ × ℝ × ℝ

/-- The map in (4.1) with the two slow displacements multiplied by ε. -/
def step (K : Params × Sect → Sect) (par : Params) (pt : Sect) : Sect :=
  (pt.1 + (K (par, pt)).1, pt.2.1 + par.2 * (K (par, pt)).2.1,
    pt.2.2 + par.2 * (K (par, pt)).2.2)

theorem fixed_iff {K : Params × Sect → Sect} {par : Params} {pt : Sect} (hp : par.2 ≠ 0) :
    step K par pt = pt ↔ K (par, pt) = 0 := by
  simp [step, Prod.ext_iff, hp]

/-- Linearization of the divided displacement (4.3), acting on a section vector. -/
def action (a d e j β : ℝ) (vec : Sect) : Sect :=
  (vec.2.1, -a * vec.1 + d * vec.2.1 + e * vec.2.2, j * vec.2.1 + β * vec.2.2)

structure SectionJet (K : Params × Sect → Sect) (a d e j β : ℝ) : Prop where
  smooth : SmoothNear K 0
  zero : K 0 = 0
  linear : ∀ vec, fderiv ℝ K 0 (0, vec) = action a d e j β vec
  fast : a ≠ 0
  weak : β ≠ 0

variable {K : Params × Sect → Sect} {a d e j β : ℝ}

theorem SectionJet.invertible (jet : SectionJet K a d e j β) :
    (fderiv ℝ K 0 ∘L ContinuousLinearMap.inr ℝ Params Sect).IsInvertible := by
  apply invertible_of_ker
  rintro ⟨xx, yy, zz⟩ heq
  change fderiv ℝ K 0 (0, (xx, yy, zz)) = 0 at heq
  rw [jet.linear] at heq
  simp only [action, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at heq
  obtain ⟨rfl, hx, hz⟩ := heq
  have hz' : zz = 0 := by simpa [jet.weak] using hz
  subst zz
  have hx' : xx = 0 := by simpa [jet.fast] using hx
  subst xx
  rfl

theorem SectionJet.branch (jet : SectionJet K a d e j β) :
    ∃ branch, ZeroGraph K 0 branch ∧
      (∀ᶠ par in 𝓝 (0 : Params), step K par (branch par) = branch par) ∧
      (∀ᶠ pair in 𝓝 (0 : Params × Sect), 0 < pair.1.2 →
        (step K pair.1 pair.2 = pair.2 ↔ branch pair.1 = pair.2)) := by
  obtain ⟨branch, hg⟩ := implicit_near jet.smooth jet.zero jet.invertible
  refine ⟨branch, hg, ?_, ?_⟩
  · filter_upwards [hg.solves] with par hp
    simp [step, hp]
  · filter_upwards [hg.unique] with pair hp hpos
    exact (fixed_iff hpos.ne').trans hp

end ToralFSN
