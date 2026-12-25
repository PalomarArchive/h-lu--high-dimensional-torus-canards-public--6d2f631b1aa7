module

public import ToralFSN.Encounter
public import ToralFSN.Characteristic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

theorem uniformBall {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    {base : X} {pred : X × V → Prop} (hp : ∀ᶠ pair in 𝓝 (base, (0 : V)), pred pair) :
    ∃ rad : ℝ, 0 < rad ∧ ∀ᶠ par in 𝓝 base, ∀ pt : V, ‖pt‖ ≤ rad → pred (par, pt) := by
  obtain ⟨reg, hr, win, hw, hsub⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨rad, hrad, hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hw
  refine ⟨rad, hrad, ?_⟩
  filter_upwards [hr] with par hpar pt hpt
  exact hsub (show (par, pt) ∈ reg ×ˢ win from ⟨hpar, hsmall (mem_closedBall_zero_iff.mpr hpt)⟩)

def advance (K : Input → Sect) (pt : Input) : Sect := step K pt.1 pt.2

theorem smoothAdvance {K : Input → Sect} (hs : SmoothNear K 0) : SmoothNear (advance K) 0 := by
  filter_upwards [hs] with pt hp
  exact (contDiffAt_snd.fst.add hp.fst).prodMk
    ((contDiffAt_snd.snd.fst.add (contDiffAt_fst.snd.mul hp.snd.fst)).prodMk
      (contDiffAt_snd.snd.snd.add (contDiffAt_fst.snd.mul hp.snd.snd)))

theorem SectionJet.inverse {K : Input → Sect} {a d e j β : ℝ} (jet : SectionJet K a d e j β) :
    ∃ back : Input → Sect, back 0 = 0 ∧ SmoothNear back 0 ∧
      ∀ᶠ pair in 𝓝 (0 : Input), step K pair.1 (back pair) = pair.2 := by
  let pack := fun arg : Input × Sect => (arg.1.1, arg.2)
  let fn := fun arg : Input × Sect => advance K (pack arg) - arg.1.2
  have h0 : advance K 0 = 0 := by unfold advance; simp [step, show K (0, 0) = 0 from jet.zero]
  have hp : SmoothNear pack 0 := Eventually.of_forall fun _ => by unfold pack; fun_prop
  have hs : SmoothNear fn 0 :=
    (SmoothNear.comp (fn := pack) (gn := advance K) (smoothAdvance jet.smooth) hp).mono
      fun _ hh => hh.sub contDiffAt_fst.snd
  have hz : fn 0 = 0 := by change advance K 0 - 0 = 0; rw [h0, sub_zero]
  have hi : (fderiv ℝ fn 0 ∘L ContinuousLinearMap.inr ℝ Input Sect).IsInvertible := by
    apply invertible_of_ker
    intro vec hv
    change fderiv ℝ fn 0 (0, vec) = 0 at hv
    have hc : HasDerivAt (fun val : ℝ => val • vec) vec 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const vec
    have hcurve := (hasDerivAt_const (0 : ℝ) (0 : Input)).prodMk hc
    have hd := hs.along (by simp) hcurve
    have hsame : (fun arg => fn (0, arg)) = step K 0 := by
      funext arg; change step K 0 arg - 0 = _; rw [sub_zero]
    have hstep : DifferentiableAt ℝ (step K 0) 0 := by
      rw [← hsame]; exact (hs.atBase.differentiableAt (by simp)).comp 0 (differentiableAt_const _ |>.prodMk differentiableAt_id)
    have hd' := hstep.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
    have he : fderiv ℝ (step K 0) 0 vec = 0 := by
      rw [hv] at hd
      apply hd'.unique
      simpa only [Function.comp_def, ← hsame] using! hd
    rw [stepDerivative (jet.smooth.atBase.differentiableAt (by simp))] at he
    change vec + scaleSlow 0 (fderiv ℝ K 0 (0, vec)) = 0 at he
    rw [jet.linear] at he
    rcases vec with ⟨xx, yy, zz⟩
    simp [scaleSlow, action, Prod.ext_iff] at he
    obtain ⟨hx, rfl, rfl⟩ := he
    simpa using hx
  obtain ⟨back, hg⟩ := implicit_near hs hz hi
  exact ⟨back, hg.initial, hg.smooth, hg.solves.mono fun _ hh => sub_eq_zero.mp hh⟩

variable {sys : System} {cyc : Cycle sys} {chart : Chart} {points : Set State} {par : Params}

def traceSet (chart : Chart) (par : Params) (rad : ℝ) (points : Set State) : Set Sect :=
  Metric.closedBall 0 rad ∩ (fun pt => chart.embed (par.1, pt)) ⁻¹' points

theorem Return.membership (ret : Return cyc chart) : ∀ᶠ pt in 𝓝 (0 : Input),
    ∀ states, Invariant sys pt.1 states → (chart.launch pt ∈ states ↔ chart.exit pt.1 pt.2 ret.K ∈ states) := by
  filter_upwards [ret.land, ret.segments, ret.windowTime] with pt hl seg hw states hinv
  rw [← hl, ← seg.start]
  constructor
  · intro hm
    obtain ⟨orbit, hs, he, hr⟩ := hinv _ hm
    rw [seg.agree hs cyc.zero_mem he.symm hw]; exact hr (mem_range_self _)
  · intro hm
    obtain ⟨orbit, hs, he, hr⟩ := hinv _ hm
    have hsame : ret.path pt (ret.duration pt) = orbit (ret.duration pt + -ret.duration pt) := by
      rw [add_neg_cancel, he]
    rw [seg.agree (hs.shift (-ret.duration pt)) hw hsame cyc.zero_mem]
    exact hr (mem_range_self _)

theorem Return.twoSided (ret : Return cyc chart) {a d e j β : ℝ} (jet : SectionJet ret.K a d e j β)
    {rad : ℝ} (hr : 0 < rad) : ∃ small : ℝ, 0 < small ∧
    ∀ᶠ par in 𝓝 (0 : Params), ∀ points, Invariant sys par points →
      (∀ pt ∈ traceSet chart par rad points, ‖pt‖ < small) →
      step ret.K par '' traceSet chart par rad points = traceSet chart par rad points := by
  obtain ⟨back, hzero, hs, heq⟩ := jet.inverse
  have hb : Tendsto back (𝓝 0) (𝓝 0) := by simpa only [hzero] using hs.atBase.continuousAt.tendsto
  have hp : Tendsto (fun pt : Input => (pt.1, back pt)) (𝓝 0) (𝓝 0) :=
    (continuous_fst.tendsto (0 : Input)).prodMk_nhds hb
  have hf : Tendsto (advance ret.K) (𝓝 0) (𝓝 0) := by
    have hz : advance ret.K 0 = 0 := by unfold advance; simp [step, show ret.K (0, 0) = 0 from jet.zero]
    simpa only [hz] using (smoothAdvance jet.smooth).atBase.continuousAt.tendsto
  have hall := (ret.membership.and (hp.eventually ret.membership)).and (heq.and
    ((hb.eventually (Metric.closedBall_mem_nhds _ hr)).and (hf.eventually (Metric.closedBall_mem_nhds _ hr))))
  obtain ⟨small, hsm, hu⟩ := uniformBall (base := (0 : Params)) (V := Sect) hall
  refine ⟨small, hsm, ?_⟩
  filter_upwards [hu] with par hw states hinv hsmall
  apply Subset.antisymm
  · rintro pt ⟨prev, hm, rfl⟩
    have hh := hw prev (hsmall prev hm).le
    exact ⟨hh.2.2.2, (hh.1.1 states hinv).mp hm.2⟩
  · intro pt hm
    have hh := hw pt (hsmall pt hm).le
    have hu' := (hh.1.2 states hinv).mpr
    have he : step ret.K par (back (par, pt)) = pt := hh.2.1
    refine ⟨back (par, pt), ⟨hh.2.2.1, hu' ?_⟩, he⟩
    change chart.embed (par.1, step ret.K par (back (par, pt))) ∈ states
    rw [he]; exact hm.2

end ToralFSN
