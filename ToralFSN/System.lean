module

public import ToralFSN.Hit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

abbrev Plane := ℝ × ℝ
abbrev State := Plane × Plane
abbrev Input := Params × Sect

/-- The two fast and two slow equations (1.1) on an open domain. -/
structure System where
  dom : Set (Params × State)
  fast : Params × State → Plane
  slow : Params × State → Plane
  opened : IsOpen dom
  smoothFast : ContDiffOn ℝ ∞ fast dom
  smoothSlow : ContDiffOn ℝ ∞ slow dom

def System.speed (sys : System) (point : Params × State) : State :=
  (sys.fast point, point.1.2 • sys.slow point)

theorem System.smooth (sys : System) : ContDiffOn ℝ ∞ sys.speed sys.dom :=
  sys.smoothFast.prodMk (contDiffOn_fst.snd.smul sys.smoothSlow)

theorem System.regular (sys : System) {par : Params} {state : State} (hm : (par, state) ∈ sys.dom) :
    ContDiffAt ℝ ∞ (fun pos => sys.speed (par, pos)) state :=
  (sys.smooth.contDiffAt (sys.opened.mem_nhds hm)).comp state (contDiffAt_const.prodMk contDiffAt_id)

/-- Reference cycle in the fast plane, parametrized in fast time. -/
structure Cycle (sys : System) where
  orbit : ℝ → Plane
  period : ℝ
  positive : 0 < period
  periodic : Function.Periodic orbit period
  first : ∀ time ∈ Ioo 0 period, orbit time ≠ orbit 0
  inside : ∀ time, (0, orbit time, 0) ∈ sys.dom
  motion : ∀ time, HasDerivAt orbit (sys.fast (0, orbit time, 0)) time

variable {sys : System}

def Cycle.ref (cyc : Cycle sys) (time : ℝ) : State := (cyc.orbit time, 0)

theorem Cycle.moves (cyc : Cycle sys) (time : ℝ) :
    HasDerivAt cyc.ref (sys.speed (0, cyc.ref time)) time := by
  simpa only [System.speed, Prod.fst_zero, Prod.snd_zero, zero_smul] using!
    (cyc.motion time).prodMk (hasDerivAt_const time (0 : Plane))

theorem Cycle.repeats (cyc : Cycle sys) : Function.Periodic cyc.ref cyc.period := by
  intro time; unfold Cycle.ref; rw [cyc.periodic time]

theorem Cycle.minimal (cyc : Cycle sys) (time : ℝ) (ht : time ∈ Ioo 0 cyc.period) :
    cyc.ref time ≠ cyc.ref 0 := fun he => cyc.first time ht (congrArg Prod.fst he)

def Cycle.window (cyc : Cycle sys) := Ioo (-cyc.period) (2 * cyc.period)

theorem Cycle.zero_mem (cyc : Cycle sys) : 0 ∈ cyc.window :=
  ⟨neg_neg_of_pos cyc.positive, mul_pos (by norm_num) cyc.positive⟩

theorem Cycle.window_mem (cyc : Cycle sys) : Icc 0 (cyc.period + cyc.period / 2) ⊆ cyc.window := by
  intro time ht; exact ⟨cyc.zero_mem.1.trans_le ht.1, by linarith [cyc.positive, ht.2]⟩

theorem Cycle.period_mem (cyc : Cycle sys) : cyc.period ∈ cyc.window :=
  cyc.window_mem ⟨cyc.positive.le, by linarith [cyc.positive]⟩

/-- The fast section, a smooth extension of x, and the two slow coordinates. -/
structure Chart where
  test : Plane → ℝ
  fast : ℝ × State → ℝ
  slow : ℝ × Plane → Plane
  embed : ℝ × Sect → State

def Chart.cut (chart : Chart) (state : State) : ℝ := chart.test state.1

def Chart.read (chart : Chart) (arg : ℝ × State) : Sect :=
  (chart.fast arg, chart.slow (arg.1, arg.2.2))

def Chart.launch (chart : Chart) (point : Input) : State := chart.embed (point.1.1, point.2)

def Chart.exit (chart : Chart) (par : Params) (pt : Sect) (K : Input → Sect) : State :=
  chart.embed (par.1, step K par pt)

structure SectionChart (cyc : Cycle sys) (chart : Chart) : Prop where
  through : chart.embed 0 = cyc.ref 0
  cut : Crosses cyc.ref chart.cut 0
  slow : SmoothNear chart.slow 0
  fast : SmoothNear chart.fast (0, cyc.ref 0)
  embed : SmoothNear chart.embed 0
  onCut : ∀ᶠ arg in 𝓝 (0 : ℝ × Sect), chart.cut (chart.embed arg) = 0
  left : ∀ᶠ arg in 𝓝 (0 : ℝ × Sect), chart.read (arg.1, chart.embed arg) = arg.2
  right : ∀ᶠ arg in 𝓝 ((0 : ℝ), cyc.ref 0), chart.cut arg.2 = 0 →
    chart.embed (arg.1, chart.read arg) = arg.2

variable {cyc : Cycle sys} {chart : Chart}

theorem SectionChart.read_zero (sc : SectionChart cyc chart) : chart.read (0, cyc.ref 0) = 0 := by
  rw [← sc.through]; exact sc.left.self_of_nhds

theorem SectionChart.smoothRead (sc : SectionChart cyc chart) : SmoothNear chart.read (0, cyc.ref 0) := by
  have hpr : SmoothNear (fun arg : ℝ × State => (arg.1, arg.2.2)) (0, cyc.ref 0) :=
    Eventually.of_forall fun _ => by fun_prop
  have hs := SmoothNear.comp (fn := fun arg : ℝ × State => (arg.1, arg.2.2))
    (base := (0, cyc.ref 0)) sc.slow hpr
  filter_upwards [sc.fast, hs] with pt hf hg; exact hf.prodMk hg

theorem SectionChart.smoothLaunch (sc : SectionChart cyc chart) : SmoothNear chart.launch 0 := by
  have hp : SmoothNear (fun pt : Input => (pt.1.1, pt.2)) 0 := Eventually.of_forall fun _ => by fun_prop
  exact SmoothNear.comp (fn := fun pt : Input => (pt.1.1, pt.2)) sc.embed hp

theorem SectionChart.launch_zero (sc : SectionChart cyc chart) : chart.launch 0 = cyc.ref 0 := sc.through

theorem SectionChart.nearLaunch (sc : SectionChart cyc chart) : Tendsto chart.launch (𝓝 0) (𝓝 (cyc.ref 0)) := by
  simpa only [sc.launch_zero] using sc.smoothLaunch.atBase.continuousAt.tendsto

def Chart.push (chart : Chart) (arg : ℝ × Plane) (vec : Plane) : Plane :=
  fderiv ℝ chart.slow arg (0, vec)

def Chart.drift (chart : Chart) (sys : System) (point : Params × State) : Plane :=
  chart.push (point.1.1, point.2.2) (sys.slow point)

def Chart.region (chart : Chart) (sys : System) : Set (Params × State) :=
  sys.dom ∩ (fun point : Params × State => (point.1.1, point.2.2)) ⁻¹'
    interior {arg | ContDiffAt ℝ ∞ chart.slow arg}

theorem Chart.openRegion (chart : Chart) (sys : System) : IsOpen (chart.region sys) :=
  sys.opened.inter (isOpen_interior.preimage (by fun_prop))

theorem SectionChart.inRegion (sc : SectionChart cyc chart) (time : ℝ) : (0, cyc.ref time) ∈ chart.region sys :=
  ⟨cyc.inside time, mem_interior_iff_mem_nhds.mpr sc.slow⟩

theorem Chart.smoothDrift (chart : Chart) (sys : System) : ContDiffOn ℝ ∞ (chart.drift sys) (chart.region sys) := by
  rw [(chart.openRegion sys).contDiffOn_iff]
  intro point hp
  have hs : ContDiffAt ℝ ∞ chart.slow (point.1.1, point.2.2) := interior_subset hp.2
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ chart.slow) (point.1.1, point.2.2) := hs.fderiv_right (by simp)
  have hg := sys.smoothSlow.contDiffAt (sys.opened.mem_nhds hp.1)
  exact (hd.comp point (contDiffAt_fst.fst.prodMk contDiffAt_snd.snd)).clm_apply
    (contDiffAt_const.prodMk hg)

abbrev Extended := State × Plane

def Chart.augment (chart : Chart) (sys : System) (pt : Params × Extended) : Extended :=
  (sys.speed (pt.1, pt.2.1), chart.drift sys (pt.1, pt.2.1))

def Chart.augDomain (chart : Chart) (sys : System) :=
  (fun pt : Params × Extended => (pt.1, pt.2.1)) ⁻¹' chart.region sys

theorem Chart.openAug (chart : Chart) (sys : System) : IsOpen (chart.augDomain sys) :=
  (chart.openRegion sys).preimage (by fun_prop)

theorem Chart.smoothAug (chart : Chart) (sys : System) :
    ContDiffOn ℝ ∞ (chart.augment sys) (chart.augDomain sys) := by
  have hs : ContDiffOn ℝ ∞ (fun pt : Params × State => (sys.speed pt, chart.drift sys pt)) (chart.region sys) :=
    (sys.smooth.mono inter_subset_left).prodMk (chart.smoothDrift sys)
  exact hs.comp (f := fun pt : Params × Extended => (pt.1, pt.2.1)) (by fun_prop) (fun _ hp => hp)

def lifted (cyc : Cycle sys) (chart : Chart) (time : ℝ) : Extended :=
  (cyc.ref time, ∫ val in (0 : ℝ)..time, chart.drift sys (0, cyc.ref val))

theorem SectionChart.lifted_motion (sc : SectionChart cyc chart) (time : ℝ) :
    HasDerivAt (lifted cyc chart) (chart.augment sys (0, lifted cyc chart time)) time := by
  have hc : Continuous (fun val => chart.drift sys (0, cyc.ref val)) := by
    apply continuous_iff_continuousAt.mpr
    intro val
    exact ((chart.smoothDrift sys).continuousOn.continuousAt ((chart.openRegion sys).mem_nhds
      (sc.inRegion val))).comp_of_eq (continuousAt_const.prodMk_nhds (cyc.moves val).continuousAt) rfl
  exact (cyc.moves time).prodMk (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 time) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)

end ToralFSN
