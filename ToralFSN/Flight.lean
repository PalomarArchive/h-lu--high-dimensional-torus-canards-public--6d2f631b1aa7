module

public import ToralFSN.System
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

variable {sys : System} {cyc : Cycle sys} {chart : Chart}

def Chart.beginAt (chart : Chart) (point : Input) : Params × Extended :=
  (point.1, chart.launch point, 0)

def physical (run : Input → ℝ → Extended) (point : Input) (time : ℝ) : State := (run point time).1

structure Flight (cyc : Cycle sys) (chart : Chart) (run : Input → ℝ → Extended) : Prop where
  reference : EqOn (run 0) (lifted cyc chart) cyc.window
  tracks : ∀ᶠ point in 𝓝 (0 : Input), Tracks (chart.augment sys) (chart.augDomain sys)
    (-cyc.period) (2 * cyc.period) (chart.beginAt point) (run point)
  smooth : ∀ time ∈ cyc.window, SmoothNear (fun arg : Input × ℝ => run arg.1 arg.2) (0, time)

theorem SectionChart.fly (sc : SectionChart cyc chart) : ∃ run, Flight cyc chart run := by
  have hl := cyc.zero_mem.1
  have hr := cyc.zero_mem.2
  have hz : lifted cyc chart 0 = (chart.beginAt 0).2 := by
    simp [lifted, Chart.beginAt, sc.launch_zero]
  obtain ⟨trajectory, href, ht, hs⟩ := trajectoryFamily (base := chart.beginAt 0) (ref := lifted cyc chart) hl hr
    (chart.openAug sys) (chart.smoothAug sys) (fun time _ => sc.inRegion time) hz
    (fun time _ => sc.lifted_motion time)
  have hb : SmoothNear chart.beginAt 0 :=
    sc.smoothLaunch.mono fun _ hp => contDiffAt_fst.prodMk (hp.prodMk contDiffAt_const)
  refine ⟨fun point => trajectory (chart.beginAt point), ?_, hb.atBase.continuousAt.eventually ht, ?_⟩
  · exact href.mono Ioo_subset_Icc_self
  intro time htime
  let pack := fun arg : Input × ℝ => (chart.beginAt arg.1, arg.2)
  have hp : SmoothNear pack (0, time) := by
    filter_upwards [(continuous_fst.tendsto ((0 : Input), time)).eventually hb] with arg hh
    exact (hh.comp arg contDiffAt_fst).prodMk contDiffAt_snd
  exact SmoothNear.comp (fn := pack) (gn := fun arg => trajectory arg.1 arg.2) (hs time htime) hp

variable {run : Input → ℝ → Extended}

theorem Flight.physical_ref (fl : Flight cyc chart run) : EqOn (physical run 0) cyc.ref cyc.window :=
  fun _ ht => congrArg Prod.fst (fl.reference ht)

theorem Flight.smoothPath (fl : Flight cyc chart run) {time : ℝ} (ht : time ∈ cyc.window) :
    SmoothNear (fun arg : Input × ℝ => physical run arg.1 arg.2) (0, time) :=
  (fl.smooth _ ht).mono fun _ hp => hp.fst

theorem Flight.cross (fl : Flight cyc chart run) (sc : SectionChart cyc chart)
    {time : ℝ} (ht : time ∈ cyc.window) (he : cyc.ref time = cyc.ref 0) :
    Crosses (physical run 0) chart.cut time := by
  have hh : physical run 0 time = cyc.ref 0 := (fl.physical_ref ht).trans he
  have hd : HasDerivAt (physical run 0) (sys.speed (0, cyc.ref 0)) time := by
    have hv := cyc.moves time
    rw [he] at hv
    exact hv.congr_of_eventuallyEq (fl.physical_ref.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht))
  have hf := (sc.cut.1.atBase.differentiableAt (by simp)).hasFDerivAt
  have hf' : HasFDerivAt chart.cut (fderiv ℝ chart.cut (cyc.ref 0)) (physical run 0 time) := by
    rw [hh]; exact hf
  refine ⟨by rw [hh]; exact sc.cut.1, by rw [hh]; exact sc.cut.2.1, ?_⟩
  exact ((hf'.comp_hasDerivAt time hd).deriv.trans
    (hf.comp_hasDerivAt 0 (cyc.moves 0)).deriv.symm).trans_ne sc.cut.2.2

theorem Flight.first (fl : Flight cyc chart run) (sc : SectionChart cyc chart) :
    ∃ ret rad, ZeroGraph (hit (physical run) chart.cut) (0, cyc.period) ret ∧ 0 < rad ∧
      ∀ᶠ point in 𝓝 (0 : Input), FirstHit (physical run point) chart.cut (cyc.ref 0) rad (ret point) := by
  apply firstHit cyc.positive cyc.repeats cyc.minimal (fl.physical_ref.mono cyc.window_mem)
    (fun _ ht => fl.smoothPath (cyc.window_mem ht)) _ (fl.cross sc cyc.zero_mem rfl)
    (fl.cross sc cyc.period_mem cyc.repeats.eq)
  have hp : Tendsto (fun pt : Input => (pt.1.1, pt.2)) (𝓝 0) (𝓝 0) :=
    (continuous_fst.fst.prodMk continuous_snd).tendsto _
  filter_upwards [fl.tracks, hp.eventually sc.onCut] with pt ht hu
  unfold physical
  rw [ht.1]; exact hu

structure Segment (cyc : Cycle sys) (chart : Chart) (point : Input) (path : ℝ → State) : Prop where
  start : path 0 = chart.launch point
  inside : ∀ time ∈ cyc.window, (point.1, path time) ∈ chart.region sys
  moves : ∀ time ∈ cyc.window, HasDerivAt path (sys.speed (point.1, path time)) time

theorem Flight.segments (fl : Flight cyc chart run) :
    ∀ᶠ point in 𝓝 (0 : Input), Segment cyc chart point (physical run point) := by
  filter_upwards [fl.tracks] with pt hp
  exact ⟨congrArg Prod.fst hp.1, fun time ht => (hp.2 time ht).1,
    fun time ht => derivFst (hp.2 time ht).2⟩

def chartIntegral (sys : System) (chart : Chart) (par : Params) (path : ℝ → State) (time : ℝ) : Plane :=
  ∫ val in (0 : ℝ)..time, chart.drift sys (par, path val)

variable {pt : Input} {path : ℝ → State} {time : ℝ}

theorem Cycle.toTime (cyc : Cycle sys) (ht : time ∈ cyc.window) : uIcc 0 time ⊆ cyc.window :=
  (convex_Ioo _ _).ordConnected.uIcc_subset cyc.zero_mem ht

theorem Segment.continuous (seg : Segment cyc chart pt path) {val : ℝ} (hv : val ∈ cyc.window) :
    ContinuousAt (fun arg => (pt.1, path arg)) val := continuousAt_const.prodMk_nhds (seg.moves _ hv).continuousAt

theorem Segment.integrable (seg : Segment cyc chart pt path) (ht : time ∈ cyc.window) :
    IntervalIntegrable (fun val => chart.drift sys (pt.1, path val)) MeasureTheory.volume 0 time := by
  apply ContinuousOn.intervalIntegrable
  intro val hv
  have hw := cyc.toTime ht hv
  exact (((chart.smoothDrift sys).continuousOn.continuousAt ((chart.openRegion sys).mem_nhds
    (seg.inside val hw))).comp_of_eq (seg.continuous hw) rfl).continuousWithinAt

theorem Flight.integrated (fl : Flight cyc chart run) : ∀ᶠ point in 𝓝 (0 : Input),
    ∀ time ∈ cyc.window, (run point time).2 = chartIntegral sys chart point.1 (physical run point) time := by
  filter_upwards [fl.tracks, fl.segments] with point hp seg time ht
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun val => (run point val).2)
    (fun val hv => derivSnd (hp.2 val (cyc.toTime ht hv)).2) (seg.integrable ht)
  rw [hp.1] at he
  simpa only [Chart.beginAt, sub_zero] using! he.symm

theorem Segment.slow (seg : Segment cyc chart pt path) (ht : time ∈ cyc.window) :
    chart.slow (pt.1.1, (path time).2) = chart.slow (pt.1.1, (chart.launch pt).2) +
      pt.1.2 • chartIntegral sys chart pt.1 path time := by
  have hd : ∀ val ∈ uIcc 0 time, HasDerivAt (fun arg => chart.slow (pt.1.1, (path arg).2))
      (pt.1.2 • chart.drift sys (pt.1, path val)) val := by
    intro val hv
    have hw := cyc.toTime ht hv
    have hs : ContDiffAt ℝ ∞ chart.slow (pt.1.1, (path val).2) := interior_subset (seg.inside val hw).2
    have hc := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt val
      ((hasDerivAt_const val pt.1.1).prodMk (derivSnd (seg.moves val hw)))
    have he : ((0 : ℝ), (sys.speed (pt.1, path val)).2) = pt.1.2 • ((0 : ℝ), sys.slow (pt.1, path val)) := by
      simp [System.speed, Prod.smul_mk]
    rw [he, map_smul] at hc
    exact hc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((seg.integrable ht).smul pt.1.2)
  rw [intervalIntegral.integral_smul, seg.start] at he
  exact eq_add_of_sub_eq' he.symm

end ToralFSN
