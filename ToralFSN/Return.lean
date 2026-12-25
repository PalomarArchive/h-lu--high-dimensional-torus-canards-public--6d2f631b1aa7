module

public import ToralFSN.Flight

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

variable {sys : System} {cyc : Cycle sys} {chart : Chart}

/-- A full local first return, including its trajectory, section radius and the divided displacement. -/
structure Return (cyc : Cycle sys) (chart : Chart) where
  K : Input → Sect
  path : Input → ℝ → State
  duration : Input → ℝ
  radius : ℝ
  positive : 0 < radius
  coordinates : SectionChart cyc chart
  reference : EqOn (path 0) cyc.ref cyc.window
  smoothPath : ∀ time ∈ cyc.window, SmoothNear (fun arg : Input × ℝ => path arg.1 arg.2) (0, time)
  segments : ∀ᶠ point in 𝓝 (0 : Input), Segment cyc chart point (path point)
  timeGraph : ZeroGraph (hit path chart.cut) (0, cyc.period) duration
  first : ∀ᶠ point in 𝓝 (0 : Input), FirstHit (path point) chart.cut (cyc.ref 0) radius (duration point)
  smooth : SmoothNear K 0
  read : ∀ᶠ point in 𝓝 (0 : Input),
    chart.read (point.1.1, path point (duration point)) = step K point.1 point.2
  land : ∀ᶠ point in 𝓝 (0 : Input),
    path point (duration point) = chart.exit point.1 point.2 K
  integral : ∀ᶠ point in 𝓝 (0 : Input),
    (K point).2 = chartIntegral sys chart point.1 (path point) (duration point)

theorem SectionChart.returnExists (sc : SectionChart cyc chart) : Nonempty (Return cyc chart) := by
  obtain ⟨run, fl⟩ := sc.fly
  obtain ⟨ret, rad, hg, hr, hh⟩ := fl.first sc
  let arrive := fun point => run point (ret point)
  let endpoint := fun point : Input => (point.1.1, (arrive point).1)
  let disp := fun point : Input => (chart.fast (endpoint point) - point.2.1, (arrive point).2)
  have hret : ret 0 = cyc.period := hg.initial
  have ht : Tendsto ret (𝓝 0) (𝓝 cyc.period) := hret ▸ hg.smooth.atBase.continuousAt.tendsto
  have hwin : ∀ᶠ point in 𝓝 (0 : Input), ret point ∈ cyc.window :=
    ht.eventually (isOpen_Ioo.eventually_mem cyc.period_mem)
  have ha : SmoothNear arrive 0 := by
    have hp : SmoothNear (fun pt => (pt, ret pt)) 0 := hg.smooth.mono fun _ hs => contDiffAt_id.prodMk hs
    have htr : ret 0 ∈ cyc.window := hret.symm ▸ cyc.period_mem
    exact SmoothNear.comp (fn := fun pt => (pt, ret pt)) (gn := fun arg => run arg.1 arg.2)
      (fl.smooth _ htr) hp
  have he : SmoothNear endpoint 0 := ha.mono fun _ hs => contDiffAt_fst.fst.prodMk hs.fst
  have he0 : endpoint 0 = (0, cyc.ref 0) := by
    have har : physical run 0 (ret 0) = cyc.ref 0 := by
      rw [hret, fl.physical_ref cyc.period_mem, cyc.repeats.eq]
    exact Prod.ext rfl har
  have hnear : Tendsto endpoint (𝓝 0) (𝓝 (0, cyc.ref 0)) := by
    simpa only [he0] using he.atBase.continuousAt.tendsto
  have hdiff : SmoothNear disp 0 := by
    filter_upwards [ha, he, hnear.eventually sc.fast] with pt hp hj hf
    exact ((hf.comp pt hj).sub contDiffAt_snd.fst).prodMk hp.snd
  have hint : ∀ᶠ pt in 𝓝 (0 : Input), (disp pt).2 = chartIntegral sys chart pt.1 (physical run pt) (ret pt) := by
    filter_upwards [fl.integrated, hwin] with pt hp hw; exact hp _ hw
  have hp : Tendsto (fun pt : Input => (pt.1.1, pt.2)) (𝓝 0) (𝓝 0) :=
    (continuous_fst.fst.prodMk continuous_snd).tendsto _
  have hread : ∀ᶠ pt in 𝓝 (0 : Input), chart.read (endpoint pt) = step disp pt.1 pt.2 := by
    filter_upwards [hp.eventually sc.left, hint, fl.segments, hwin] with pt hin hi hseg hw
    have hslow := hseg.slow hw
    have hleft : chart.slow (pt.1.1, (chart.launch pt).2) = pt.2.2 := congrArg Prod.snd hin
    rw [hleft, ← hi] at hslow
    apply Prod.ext
    · change chart.fast (endpoint pt) = pt.2.1 + (chart.fast (endpoint pt) - pt.2.1)
      abel
    · exact hslow
  refine ⟨⟨disp, physical run, ret, rad, hr, sc, fl.physical_ref, fun _ ht' => fl.smoothPath ht',
    fl.segments, hg, hh, hdiff, hread, ?_, hint⟩⟩
  filter_upwards [hread, hh, hnear.eventually sc.right] with pt heq hhit hu
  have hemb := hu hhit.2.1
  rw [heq] at hemb
  exact hemb.symm

def SolutionOf (sys : System) (par : Params) (orbit : ℝ → State) : Prop :=
  ∀ time, (par, orbit time) ∈ sys.dom ∧ HasDerivAt orbit (sys.speed (par, orbit time)) time

def PeriodicAt (sys : System) (par : Params) (point : State) (period : ℝ) (support : Set State) : Prop :=
  0 < period ∧ ∃ orbit, SolutionOf sys par orbit ∧ orbit 0 = point ∧ Function.Periodic orbit period ∧
    range orbit = support ∧ ∀ time ∈ Ioo 0 period, orbit time ≠ point

theorem SolutionOf.unique {par : Params} {left right : ℝ → State}
    (hl : SolutionOf sys par left) (hr : SolutionOf sys par right) {start : ℝ}
    (he : left start = right start) : left = right := by
  funext time
  exact trajectoryUnique isOpen_univ isPreconnected_univ (mem_univ start)
    (fun val _ => sys.regular (hl val).1) (fun val _ => (hl val).2) (fun val _ => (hr val).2) he (mem_univ time)

theorem SolutionOf.shift {par : Params} {orbit : ℝ → State} (hs : SolutionOf sys par orbit) (base : ℝ) :
    SolutionOf sys par (fun time => orbit (time + base)) := by
  intro time
  exact ⟨(hs _).1, (hs (time + base)).2.comp_add_const time base⟩

theorem Segment.agree {pt : Input} {path orbit : ℝ → State} (seg : Segment cyc chart pt path)
    (hs : SolutionOf sys pt.1 orbit) {start : ℝ} (ht : start ∈ cyc.window)
    (he : path start = orbit start) : EqOn path orbit cyc.window :=
  trajectoryUnique isOpen_Ioo isPreconnected_Ioo ht (fun time hm => sys.regular (seg.inside time hm).1)
    seg.moves (fun time _ => (hs time).2) he

namespace Return
variable (ret : Return cyc chart)

def support (pt : Input) : Set State := ret.path pt '' Icc 0 (ret.duration pt)

theorem time_zero : ret.duration 0 = cyc.period := ret.timeGraph.initial

theorem nearTime : Tendsto ret.duration (𝓝 0) (𝓝 cyc.period) := by
  have ht : ContinuousAt ret.duration 0 := ret.timeGraph.smooth.atBase.continuousAt
  simpa only [ret.time_zero] using ht.tendsto

theorem windowTime : ∀ᶠ pt in 𝓝 (0 : Input), ret.duration pt ∈ cyc.window :=
  ret.nearTime.eventually (isOpen_Ioo.eventually_mem cyc.period_mem)

theorem periodic : ∀ᶠ pt in 𝓝 (0 : Input), step ret.K pt.1 pt.2 = pt.2 →
    PeriodicAt sys pt.1 (chart.launch pt) (ret.duration pt) (ret.support pt) := by
  filter_upwards [ret.segments, ret.first, ret.windowTime, ret.land] with pt seg hh hw hl hf
  have hclose : ret.path pt (ret.duration pt) = ret.path pt 0 := by
    rw [seg.start, hl, Chart.exit, hf]; rfl
  have hsub : Icc 0 (ret.duration pt) ⊆ cyc.window := by
    simpa only [uIcc_of_le hh.1.le] using cyc.toTime hw
  obtain ⟨orbit, hd, hp, hr, hz⟩ := I41.periodicize_closed_curve
    (field := fun state => sys.speed (pt.1, state)) hh.1
    (fun time ht => (seg.moves time (hsub ht)).hasDerivWithinAt) hclose
  have hs : SolutionOf sys pt.1 orbit := by
    intro time
    have hm := mem_range_self (f := orbit) time
    rw [hr] at hm
    obtain ⟨val, hv, he⟩ := hm
    exact ⟨he ▸ (seg.inside val (hsub hv)).1, hd time⟩
  refine ⟨hh.1, orbit, hs, hz.trans seg.start, hp, hr, ?_⟩
  intro val hv he
  have hval : ret.path pt val = ret.path pt (ret.duration pt) := by
    rw [hclose, seg.agree hs cyc.zero_mem hz.symm (hsub (Ioo_subset_Icc_self hv)), he, seg.start]
  exact not_lt_of_ge (hh.2.2.2 val hv (by rw [hval, hh.2.1])) (by rw [hval]; exact hh.2.2.1)

end Return
end ToralFSN
