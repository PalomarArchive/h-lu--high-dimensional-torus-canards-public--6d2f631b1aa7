module

public import ToralFSN.Trajectory
public import ToralFSN.Pencil
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

def hit (path : P → ℝ → E) (test : E → ℝ) (point : P × ℝ) : ℝ := test (path point.1 point.2)

def Crosses (path : ℝ → E) (test : E → ℝ) (base : ℝ) : Prop :=
  SmoothNear test (path base) ∧ test (path base) = 0 ∧ deriv (fun time => test (path time)) base ≠ 0

theorem hitTime {path : P → ℝ → E} {test : E → ℝ} {par : P} {base : ℝ}
    (hs : SmoothNear (fun arg : P × ℝ => path arg.1 arg.2) (par, base))
    (hc : Crosses (path par) test base) : ∃ time, ZeroGraph (hit path test) (par, base) time := by
  have ht : SmoothNear (hit path test) (par, base) :=
    SmoothNear.comp (fn := fun arg : P × ℝ => path arg.1 arg.2) hc.1 hs
  exact implicit_scalar ht hc.2.1 ht.slice (ht.slice.deriv.symm.trans_ne hc.2.2)

def FirstHit (path : ℝ → E) (test : E → ℝ) (center : E) (rad time : ℝ) : Prop :=
  0 < time ∧ test (path time) = 0 ∧ dist (path time) center < rad ∧
    ∀ val ∈ Ioo 0 time, test (path val) = 0 → rad ≤ dist (path val) center

theorem positiveSection {P : Type*} [TopologicalSpace P] {base : P} {pred : P → ℝ → Prop}
    (hg : ∀ᶠ pair in 𝓝 (base, (0 : ℝ)), pred pair.1 pair.2) :
    ∃ rad : ℝ, 0 < rad ∧ ∀ᶠ point in 𝓝 base, pred point rad := by
  obtain ⟨reg, hr, win, hw, hsub⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨rad, hrad, hmem⟩ := Metric.mem_nhds_iff.mp hw
  have hin : rad / 2 ∈ win := hmem (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  exact ⟨rad / 2, by linarith, (eventually_mem_set.mpr hr).mono fun pt hp =>
    hsub (show (pt, rad / 2) ∈ reg ×ˢ win from ⟨hp, hin⟩)⟩

theorem firstHit {path : P → ℝ → E} {test : E → ℝ} {ref : ℝ → E} {period : ℝ}
    (hpos : 0 < period) (hper : Function.Periodic ref period)
    (hmin : ∀ time ∈ Ioo 0 period, ref time ≠ ref 0)
    (heq : EqOn (path 0) ref (Icc 0 (period + period / 2)))
    (hs : ∀ time ∈ Icc 0 (period + period / 2),
      SmoothNear (fun arg : P × ℝ => path arg.1 arg.2) (0, time))
    (hsec : ∀ᶠ point in 𝓝 (0 : P), test (path point 0) = 0)
    (hc0 : Crosses (path 0) test 0) (hcT : Crosses (path 0) test period) :
    ∃ ret rad, ZeroGraph (hit path test) (0, period) ret ∧ 0 < rad ∧
      ∀ᶠ point in 𝓝 (0 : P), FirstHit (path point) test (ref 0) rad (ret point) := by
  have hzero : (0 : ℝ) ∈ Icc 0 (period + period / 2) := ⟨le_rfl, by linarith⟩
  have hend : period ∈ Icc 0 (period + period / 2) := ⟨hpos.le, by linarith⟩
  obtain ⟨ret, hg⟩ := hitTime (hs period hend) hcT
  obtain ⟨start, hi⟩ := hitTime (hs 0 hzero) hc0
  have hstart : ∀ᶠ point in 𝓝 (0 : P), start point = 0 := by
    have ht : Tendsto (fun point => (point, (0 : ℝ))) (𝓝 (0 : P)) (𝓝 (0, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hi.unique, hsec] with point hu hz
    exact hu.mp hz
  let pred := fun pair : P × ℝ => fun time =>
    dist (path pair.1 time) (ref 0) < pair.2 → test (path pair.1 time) = 0 →
      time = 0 ∨ time = ret pair.1
  have hlocal : ∀ time ∈ Icc 0 (period + period / 2),
      ∀ᶠ arg in 𝓝 (((0 : P), (0 : ℝ)), time), pred arg.1 arg.2 := by
    intro time ht
    have htend : Tendsto (fun arg : (P × ℝ) × ℝ => (arg.1.1, arg.2)) (𝓝 ((0, 0), time)) (𝓝 (0, time)) :=
      (continuous_fst.fst.prodMk continuous_snd).tendsto _
    by_cases h0 : time = 0
    · subst time
      filter_upwards [htend.eventually hi.unique, htend.fst_nhds.eventually hstart] with arg hu hz _ hh
      exact .inl ((hu.mp hh).symm.trans hz)
    by_cases hT : time = period
    · subst time
      filter_upwards [htend.eventually hg.unique] with arg hu _ hh
      exact .inr (hu.mp hh).symm
    have hne : ref time ≠ ref 0 := by
      rcases lt_or_gt_of_ne hT with hm | hm
      · exact hmin time ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), hm⟩
      · rw [← hper.sub_eq time]; exact hmin _ ⟨by linarith, by linarith [ht.2]⟩
    have hd : 0 < dist (path 0 time) (ref 0) := by rw [heq ht]; exact dist_pos.mpr hne
    have hleft : ContinuousAt (fun arg : (P × ℝ) × ℝ => arg.1.2) ((0, 0), time) := by fun_prop
    have hright : ContinuousAt (fun arg : (P × ℝ) × ℝ => dist (path arg.1.1 arg.2) (ref 0)) ((0, 0), time) :=
      ((hs time ht).atBase.continuousAt.comp_of_eq htend rfl).dist continuousAt_const
    filter_upwards [hleft.eventually_lt hright hd] with arg hlt hgt
    exact False.elim (not_lt_of_ge hlt.le hgt)
  obtain ⟨rad, hr, hu⟩ := positiveSection (pred := fun point rad =>
    ∀ time ∈ Icc 0 (period + period / 2), pred (point, rad) time) (compactUniform isCompact_Icc hlocal)
  have hret : ret 0 = period := hg.initial
  have ht : Tendsto ret (𝓝 0) (𝓝 period) := hret ▸ hg.smooth.atBase.continuousAt.tendsto
  have hb : ∀ᶠ point in 𝓝 (0 : P), ret point ∈ Ioo 0 (period + period / 2) :=
    ht.eventually (isOpen_Ioo.eventually_mem ⟨hpos, by linarith⟩)
  have htarg := (hs period hend).atBase.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds ht)
  change Tendsto (fun point => path point (ret point)) (𝓝 0) (𝓝 (path 0 period)) at htarg
  rw [heq hend, hper.eq] at htarg
  refine ⟨ret, rad, hg, hr, ?_⟩
  filter_upwards [hu, hb, hg.solves, htarg.eventually (Metric.ball_mem_nhds _ hr)] with point hp ht' hz hd
  refine ⟨ht'.1, hz, hd, ?_⟩
  intro val hv hh
  by_contra! hlt
  exact (hp val ⟨hv.1.le, hv.2.le.trans ht'.2.le⟩ hlt hh).elim hv.1.ne' hv.2.ne

end ToralFSN
