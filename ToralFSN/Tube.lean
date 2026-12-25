module

public import ToralFSN.Inverse
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

variable {sys : System} {cyc : Cycle sys} {chart : Chart}

def Covers (chart : Chart) (par : Params) (rad : ℝ) (points : Set State) : Prop :=
  ∀ state ∈ points, ∀ orbit, SolutionOf sys par orbit → orbit 0 = state →
    ∃ time pt, pt ∈ traceSet chart par rad points ∧ orbit time = chart.embed (par.1, pt)

theorem barrier {rad small : ℝ} (hs : 0 < small)
    (honly : ∀ pt ∈ Metric.closedBall (0 : Sect) rad, chart.embed (0, pt) ∈ range cyc.ref → pt = 0)
    (hreg : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ pt : Sect, ‖pt‖ ≤ rad → ContDiffAt ℝ ∞ chart.embed (μ, pt)) :
    ∃ region, Tube cyc region ∧ ∀ᶠ par in 𝓝 (0 : Params), ∀ points ⊆ region,
      ∀ pt ∈ traceSet chart par rad points, ‖pt‖ < small := by
  let shell := Metric.closedBall (0 : Sect) rad \ Metric.ball 0 small
  have hcompact : IsCompact shell := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have ha : ∀ pt ∈ shell, ∀ᶠ arg in 𝓝 ((0 : ℝ), pt), chart.embed arg ∉ range cyc.ref := by
    intro pt hm
    have hn : chart.embed (0, pt) ∉ range cyc.ref := by
      intro hin; exact hm.2 ((honly pt hm.1 hin).symm ▸ Metric.mem_ball_self hs)
    have hc := (hreg.self_of_nhds pt (mem_closedBall_zero_iff.mp hm.1)).continuousAt
    exact hc.eventually (cyc.compact.isClosed.isOpen_compl.eventually_mem hn)
  have hb := compactUniform (pred := fun μ pt => chart.embed (μ, pt) ∉ range cyc.ref) hcompact ha
  obtain ⟨width, hw, hwin⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hb.and hreg)
  let box := Metric.closedBall (0 : ℝ) width ×ˢ shell
  have hbox : IsCompact box := (isCompact_closedBall _ _).prod hcompact
  have hc : ContinuousOn chart.embed box := fun arg harg =>
    ((hwin harg.1).2 arg.2 (mem_closedBall_zero_iff.mp harg.2.1)).continuousAt.continuousWithinAt
  refine ⟨(chart.embed '' box)ᶜ, ⟨(hbox.image_of_continuousOn hc).isClosed.isOpen_compl, ?_⟩, ?_⟩
  · rintro state hin ⟨arg, hm, rfl⟩
    exact (hwin hm.1).1 arg.2 hm.2 hin
  filter_upwards [(continuous_fst.tendsto (0 : Params)).eventually (Metric.closedBall_mem_nhds _ hw)]
    with par hp points hsub pt hm
  by_contra! hn
  exact hsub hm.2 ⟨(par.1, pt), ⟨hp, hm.1, by simpa only [Metric.mem_ball, dist_zero_right, not_lt]⟩, rfl⟩

theorem Return.traceTube (ret : Return cyc chart) {a d e j β : ℝ} (jet : SectionJet ret.K a d e j β)
    {outer : ℝ} (hr : 0 < outer) :
    ∃ region rad, Tube cyc region ∧ 0 < rad ∧ rad < outer ∧
    ∀ᶠ par in 𝓝 (0 : Params), ∀ points ⊆ region, IsCompact points → points.Nonempty → Invariant sys par points →
      let hits := traceSet chart par rad points
      IsCompact hits ∧ hits.Nonempty ∧ step ret.K par '' hits = hits ∧ Covers (sys := sys) chart par rad points := by
  obtain ⟨wide, hw, hcont⟩ := uniformBall (base := (0 : ℝ)) (V := Sect) ret.coordinates.embed
  obtain ⟨width, hwidth, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ret.uniqueTrace
  let rad := min (outer / 2) (min wide width)
  have hrad : 0 < rad := lt_min (half_pos hr) (lt_min hw hwidth)
  have hrlt : rad < outer := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hrw : rad ≤ wide := (min_le_right _ _).trans (min_le_left _ _)
  have hrb : rad ≤ width := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨small, hsm, ht⟩ := ret.twoSided jet hrad
  have hreg : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ pt : Sect, ‖pt‖ ≤ rad → ContDiffAt ℝ ∞ chart.embed (μ, pt) :=
    hcont.mono fun _ hc pt hp => hc pt (hp.trans hrw)
  obtain ⟨outerTube, hout, hbar⟩ := barrier (cyc := cyc) (chart := chart) hsm
    (fun _ hp => hsub (Metric.closedBall_subset_closedBall hrb hp)) hreg
  obtain ⟨innerTube, hin, hhit⟩ := ret.coordinates.encounter hrad
  refine ⟨innerTube ∩ outerTube, rad, ⟨hin.1.inter hout.1, subset_inter hin.2 hout.2⟩, hrad, hrlt, ?_⟩
  filter_upwards [hhit, hbar, ht, (continuous_fst.tendsto (0 : Params)).eventually hreg]
    with par hh hb ht' hg points hpts hc hn hv
  have hcov : Covers (sys := sys) chart par rad points := by
    intro state hm orbit hs he
    obtain ⟨time, pt, hp, ha⟩ := hh state (hpts hm).1 orbit hs he
    obtain ⟨full, hfull, hstart, hfullmem⟩ := hv state hm
    have heq := hfull.unique hs (hstart.trans he.symm)
    subst full
    refine ⟨time, pt, ⟨mem_closedBall_zero_iff.mpr hp.le, ?_⟩, ha⟩
    exact hfullmem ⟨time, ha⟩
  refine ⟨?_, ?_, ht' points hv (hb points (hpts.trans inter_subset_right)), hcov⟩
  · have hemb : ContinuousOn (fun pt => chart.embed (par.1, pt)) (Metric.closedBall 0 rad) := by
      intro pt hm
      have ha := (hg pt (mem_closedBall_zero_iff.mp hm)).continuousAt
      exact (ha.comp_of_eq (continuousAt_const.prodMk_nhds continuousAt_id) rfl).continuousWithinAt
    exact (isCompact_closedBall _ _).of_isClosed_subset
      (hemb.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hc.isClosed) inter_subset_left
  · obtain ⟨state, hm⟩ := hn
    obtain ⟨orbit, hs, he, _⟩ := hv state hm
    obtain ⟨_, pt, hp, _⟩ := hcov state hm orbit hs he
    exact ⟨pt, hp⟩

theorem Return.inside (ret : Return cyc chart) {region : Set State} (ht : Tube cyc region) :
    ∀ᶠ pt in 𝓝 (0 : Input), ret.support pt ⊆ region := by
  have htime : ∀ᶠ pt in 𝓝 (0 : Input), ret.duration pt < cyc.period + cyc.period / 2 :=
    ret.nearTime.eventually (gt_mem_nhds (by linarith [cyc.positive]))
  have hu : ∀ᶠ pt in 𝓝 (0 : Input), ∀ time ∈ Icc 0 (cyc.period + cyc.period / 2), ret.path pt time ∈ region := by
    apply compactUniform isCompact_Icc
    intro time hm
    have hw := cyc.window_mem hm
    have hregion : ret.path 0 time ∈ region := by rw [ret.reference hw]; exact ht.2 (mem_range_self _)
    exact (ret.smoothPath time hw).atBase.continuousAt.eventually (ht.1.eventually_mem hregion)
  filter_upwards [htime, hu] with pt hp hh
  rintro state ⟨time, hm, rfl⟩
  exact hh time ⟨hm.1, hm.2.trans hp.le⟩

end ToralFSN
