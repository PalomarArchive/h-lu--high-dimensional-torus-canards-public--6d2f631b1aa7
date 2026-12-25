module

public import ToralFSN.Matching
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

variable {sys : System} {cyc : Cycle sys} {chart : Chart}

def Invariant (sys : System) (par : Params) (points : Set State) : Prop :=
  ∀ state ∈ points, ∃ orbit, SolutionOf sys par orbit ∧ orbit 0 = state ∧ range orbit ⊆ points

def Tube (cyc : Cycle sys) (region : Set State) : Prop := IsOpen region ∧ range cyc.ref ⊆ region

def Encounters (sys : System) (chart : Chart) (rad : ℝ) (pair : Params × State) : Prop :=
  ∀ orbit, SolutionOf sys pair.1 orbit → orbit 0 = pair.2 →
    ∃ time point, ‖point‖ < rad ∧ orbit time = chart.embed (pair.1.1, point)

theorem Cycle.range_eq (cyc : Cycle sys) : cyc.ref '' Icc 0 cyc.period = range cyc.ref := by
  simpa using cyc.repeats.image_Icc cyc.positive 0

theorem Cycle.compact (cyc : Cycle sys) : IsCompact (range cyc.ref) := by
  rw [← cyc.range_eq]
  exact isCompact_Icc.image (continuous_iff_continuousAt.mpr fun time => (cyc.moves time).continuousAt)

theorem SectionChart.localEncounter (sc : SectionChart cyc chart) (phase : ℝ) {rad : ℝ} (hr : 0 < rad) :
    ∀ᶠ pair in 𝓝 ((0 : Params), cyc.ref phase), Encounters sys chart rad pair := by
  let lo := -|phase| - 1
  let hi := |phase| + 1
  let seed := ((0 : Params), cyc.ref phase)
  let ref := fun time => cyc.ref (time + phase)
  have hl : lo < 0 := by unfold lo; linarith [abs_nonneg phase]
  have hu : 0 < hi := by unfold hi; linarith [abs_nonneg phase]
  have hs : -phase ∈ Ioo lo hi := by
    unfold lo hi; constructor <;> linarith [le_abs_self phase, neg_le_abs phase]
  have hz : ref 0 = seed.2 := by unfold ref seed; simp
  have he : ref (-phase) = cyc.ref 0 := by simp [ref]
  have hd (time : ℝ) : HasDerivAt ref (sys.speed (0, ref time)) time :=
    (cyc.moves (time + phase)).comp_add_const time phase
  obtain ⟨run, hu0, ht, hj⟩ := trajectoryFamily (base := seed) (ref := ref) hl hu sys.opened sys.smooth
    (fun time _ => cyc.inside (time + phase)) hz (fun time _ => hd time)
  have hmatch := hu0 (Ioo_subset_Icc_self hs)
  have h0 := hmatch.trans he
  have hc : Crosses (run seed) chart.cut (-phase) := by
    have hr' := hd (-phase)
    rw [he] at hr'
    have hm : HasDerivAt (run seed) (sys.speed (0, cyc.ref 0)) (-phase) :=
      hr'.congr_of_eventuallyEq (hu0.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2))
    have hf := (sc.cut.1.atBase.differentiableAt (by simp)).hasFDerivAt
    refine ⟨by rw [h0]; exact sc.cut.1, by rw [h0]; exact sc.cut.2.1, ?_⟩
    exact ((hf.comp_hasDerivAt_of_eq _ hm h0.symm).deriv.trans
      (hf.comp_hasDerivAt 0 (cyc.moves 0)).deriv.symm).trans_ne sc.cut.2.2
  obtain ⟨time, hg⟩ := hitTime (hj _ hs) hc
  have htend : Tendsto time (𝓝 seed) (𝓝 (-phase)) := by
    have hinit : time seed = -phase := hg.initial
    have hc' : ContinuousAt time seed := hg.smooth.atBase.continuousAt
    simpa only [hinit] using hc'.tendsto
  have har : Tendsto (fun pair => run pair (time pair)) (𝓝 seed) (𝓝 (cyc.ref 0)) := by
    rw [← h0]
    exact (hj _ hs).atBase.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds htend)
  have hdata := (tendsto_id (x := 𝓝 seed)).fst_nhds.fst_nhds.prodMk_nhds har
  have hread := sc.smoothRead.atBase.continuousAt.tendsto.comp hdata
  rw [sc.read_zero] at hread
  filter_upwards [ht, htend.eventually (isOpen_Ioo.eventually_mem hs), hg.solves,
    hdata.eventually sc.right, hread.eventually (Metric.ball_mem_nhds _ hr)] with pair hp hw hh hback hsmall
  intro orbit hsol hstart
  have hagree : EqOn (run pair) orbit (Ioo lo hi) :=
    trajectoryUnique isOpen_Ioo isPreconnected_Ioo (show (0 : ℝ) ∈ Ioo lo hi from ⟨hl, hu⟩)
      (fun val hv => sys.regular (hp.2 val hv).1) (fun val hv => (hp.2 val hv).2)
      (fun val _ => (hsol val).2) (hp.1.trans hstart.symm)
  refine ⟨time pair, chart.read (pair.1.1, run pair (time pair)), ?_, ?_⟩
  · rw [dist_zero_right] at hsmall; exact hsmall
  · rw [← hagree hw]; exact (hback hh).symm

theorem SectionChart.encounter (sc : SectionChart cyc chart) {rad : ℝ} (hr : 0 < rad) :
    ∃ region, Tube cyc region ∧ ∀ᶠ par in 𝓝 (0 : Params), ∀ state ∈ region, Encounters sys chart rad (par, state) := by
  let good := {pair | Encounters sys chart rad pair}
  have hsub : ({0} : Set Params) ×ˢ range cyc.ref ⊆ interior good := by
    rintro ⟨par, state⟩ ⟨rfl : par = 0, phase, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (sc.localEncounter phase hr)
  obtain ⟨pars, region, hp, hv, hinc, hline, hgood⟩ :=
    generalized_tube_lemma isCompact_singleton cyc.compact isOpen_interior hsub
  refine ⟨region, ⟨hv, hline⟩, ?_⟩
  filter_upwards [hp.eventually_mem (hinc (mem_singleton _))] with par hpar state hs
  exact interior_subset (hgood (show (par, state) ∈ pars ×ˢ region from ⟨hpar, hs⟩))

theorem Return.uniqueTrace (ret : Return cyc chart) :
    ∀ᶠ pt in 𝓝 (0 : Sect), chart.embed (0, pt) ∈ range cyc.ref → pt = 0 := by
  have hpair : Tendsto (fun pt : Sect => ((0 : ℝ), pt)) (𝓝 0) (𝓝 0) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have hpos : Tendsto (fun pt : Sect => chart.embed (0, pt)) (𝓝 0) (𝓝 (cyc.ref 0)) := by
    rw [← ret.coordinates.through]; exact ret.coordinates.embed.atBase.continuousAt.tendsto.comp hpair
  have hh := ret.first.self_of_nhds
  rw [ret.time_zero] at hh
  filter_upwards [hpair.eventually ret.coordinates.onCut, hpair.eventually ret.coordinates.left,
    hpos.eventually (Metric.ball_mem_nhds _ ret.positive)] with pt hs hl hsmall hin
  rw [← cyc.range_eq] at hin
  obtain ⟨time, ht, he⟩ := hin
  have he0 : cyc.ref time = cyc.ref 0 := by
    rcases ht.1.eq_or_lt with hz | hz
    · rw [← hz]
    rcases ht.2.eq_or_lt with ht' | ht'
    · rw [ht', cyc.repeats.eq]
    have hm := (ret.reference (cyc.window_mem ⟨ht.1, by linarith [ht.2, cyc.positive]⟩)).trans he
    exact False.elim ((hh.2.2.2 time ⟨hz, ht'⟩ (by rwa [hm])).not_gt (by rw [hm]; exact hsmall))
  change chart.read (0, chart.embed (0, pt)) = pt at hl
  rw [← he, he0, ret.coordinates.read_zero] at hl
  exact hl.symm

end ToralFSN
