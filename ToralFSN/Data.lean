module

public import ToralFSN.Return
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

abbrev LayerArg := ℝ × Sect
abbrev RawArg := (ℝ × Plane) × ℝ

def frozen (arg : LayerArg) : Input := ((arg.1, 0), arg.2)

def sheet (m : Sect → ℝ) (args : Sect) : LayerArg := (args.2.2, args.1, m args, args.2.1)

def line (arg : LayerArg) (val : ℝ) : LayerArg := (arg.1, val, arg.2.2)

def fastPath (sys : System) (par : ℝ) (initial : State) (time : ℝ) (path : ℝ → Plane) : Prop :=
  path 0 = initial.1 ∧ (∀ val ∈ Icc 0 time,
    ((par, 0), path val, initial.2) ∈ sys.dom ∧
    HasDerivAt path (sys.fast ((par, 0), path val, initial.2)) val)

def integratedSlow (sys : System) (par : ℝ) (start : Plane) (time : ℝ) (path : ℝ → Plane) : Plane :=
  ∫ val in (0 : ℝ)..time, sys.slow ((par, 0), path val, start)

/-- Original scalar r on the fast section, the layer displacement D and the unaveraged B. -/
structure Raw where
  coord : Plane → ℝ
  fromCoord : ℝ → Plane
  slowInverse : ℝ × Plane → Plane
  disp : RawArg → ℝ
  integral : RawArg → Plane

def Raw.label (raw : Raw) (chart : Chart) (arg : LayerArg) := raw.coord (chart.embed arg).1

def Raw.point (raw : Raw) (chart : Chart) (arg : LayerArg) : RawArg :=
  ((arg.1, (chart.embed arg).2), raw.label chart arg)

def Raw.dr (raw : Raw) (arg : RawArg) : ℝ := fderiv ℝ raw.disp arg (0, 1)

def Raw.drift (raw : Raw) (chart : Chart) (m : Sect → ℝ) (args : Sect) : Plane :=
  let pt := raw.point chart (sheet m args)
  chart.push pt.1 (raw.integral pt)

variable {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw} {m : Sect → ℝ} {cf : Coeff}

/-- Matching of the *fast* section data with a one-turn hit near T₀. No ε ≠ 0 returns occur here. -/
structure FastData (cyc : Cycle sys) (chart : Chart) (raw : Raw) : Prop where
  coordinates : SectionChart cyc chart
  origin : raw.coord (cyc.orbit 0) = 0
  regular : SmoothNear raw.coord (cyc.orbit 0)
  inverse : SmoothNear raw.fromCoord 0
  recovers : ∀ᶠ pos in 𝓝 (cyc.orbit 0), chart.test pos = 0 → raw.fromCoord (raw.coord pos) = pos
  slowBack : ∀ᶠ arg in 𝓝 (0 : ℝ × Plane), raw.slowInverse (arg.1, chart.slow arg) = arg.2
  smooth : SmoothNear raw.disp 0
  observed : ∀ᶠ pair in 𝓝 ((0 : LayerArg), cyc.period), ∀ path,
    fastPath sys pair.1.1 (chart.embed pair.1) pair.2 path → chart.test (path pair.2) = 0 →
      let pt := raw.point chart pair.1
      raw.coord (path pair.2) = pt.2 + raw.disp pt ∧
      (raw.disp pt = 0 → raw.integral pt = integratedSlow sys pair.1.1 (chart.embed pair.1).2 pair.2 path)

/-- Definition 2.1 (§2.2): §2.1-normalized coordinates (2.1)–(2.4) together with eq. (2.6)
    (`a e β ≠ 0`, `ρ ≠ 0`); does not formalize (2.5) or (2.8).
    The drift coefficients are specified by derivatives, not by an unspecified remainder. -/
structure SimpleII (cyc : Cycle sys) (chart : Chart) (raw : Raw) (m : Sect → ℝ) (cf : Coeff) : Prop where
  data : FastData cyc chart raw
  fold : raw.disp 0 = 0 ∧ raw.dr 0 = 0 ∧ fderiv ℝ raw.dr 0 (0, 1) ≠ 0 ∧
    ∃ vec : Plane, fderiv ℝ raw.disp 0 ((0, vec), 0) ≠ 0
  balanced : raw.integral 0 = 0
  smooth : SmoothNear m 0
  rim : ∀ᶠ args in 𝓝 (0 : Plane), m (0, args) = 0 ∧ fderiv ℝ m (0, args) (axis 1) = 0
  bend : HasDerivAt (deriv (fun xx => m (axis xx))) (-1) 0
  onSheet : ∀ᶠ args in 𝓝 (0 : Sect),
    let pt := raw.point chart (sheet m args)
    raw.disp pt = 0 ∧ Real.log (1 + raw.dr pt) = args.1
  linear : ∀ vec, fderiv ℝ (raw.drift chart m) 0 vec = driftLinear cf vec
  quadratic : HasDerivAt (deriv (fun xx => raw.drift chart m (axis xx))) (2 * cf.γ, 2 * cf.η) 0
  simple : cf.simple

theorem SimpleII.flat (hyp : SimpleII cyc chart raw m cf) (vec : Sect) : fderiv ℝ m 0 vec = 0 := by
  have hx : fderiv ℝ m 0 (axis 1) = 0 := hyp.rim.self_of_nhds.2
  have hid := hasFDerivAt_id (𝕜 := ℝ) (0 : Plane)
  have hh := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : Plane)).prodMk hid
  have hc := (hyp.smooth.atBase.differentiableAt (by simp)).hasFDerivAt.comp (0 : Plane) hh
  have hz : HasFDerivAt (fun args : Plane => m (0, args)) (0 : Plane →L[ℝ] ℝ) 0 :=
    (hasFDerivAt_const (0 : ℝ) (0 : Plane)).congr_of_eventuallyEq (hyp.rim.mono fun _ hp => hp.1)
  have hrest : fderiv ℝ m 0 (0, vec.2) = 0 := DFunLike.congr_fun (hc.unique hz) vec.2
  have hv : vec = vec.1 • axis 1 + ((0, vec.2) : Sect) := by ext <;> simp [axis]
  calc
    _ = fderiv ℝ m 0 (vec.1 • axis 1 + ((0, vec.2) : Sect)) := congrArg _ hv
    _ = _ := by rw [map_add, map_smul, hx, hrest, smul_zero, zero_add]

theorem SimpleII.origin (hyp : SimpleII cyc chart raw m cf) : m 0 = 0 := hyp.rim.self_of_nhds.1

theorem SimpleII.sheetZero (hyp : SimpleII cyc chart raw m cf) : sheet m 0 = 0 := by
  unfold sheet; rw [hyp.origin]; rfl

theorem SimpleII.nearSheet (hyp : SimpleII cyc chart raw m cf) : Tendsto (sheet m) (𝓝 0) (𝓝 0) := by
  have hc : ContinuousAt (sheet m) 0 := by
    have hm := hyp.smooth.atBase.continuousAt
    unfold sheet; fun_prop
  simpa only [hyp.sheetZero] using hc.tendsto

theorem FastData.pointZero (data : FastData cyc chart raw) : raw.point chart 0 = 0 := by
  simp only [Raw.point, Raw.label, data.coordinates.through, Cycle.ref, data.origin]; rfl

theorem FastData.smoothLabel (data : FastData cyc chart raw) : SmoothNear (raw.label chart) 0 := by
  have hs : SmoothNear (fun arg => (chart.embed arg).1) 0 := data.coordinates.embed.mono fun _ hp => hp.fst
  have hr : SmoothNear raw.coord (chart.embed 0).1 := by rw [data.coordinates.through]; exact data.regular
  exact SmoothNear.comp (fn := fun arg => (chart.embed arg).1) hr hs

theorem FastData.nearPoint (data : FastData cyc chart raw) : Tendsto (raw.point chart) (𝓝 0) (𝓝 0) := by
  have hp := data.coordinates.embed.atBase.continuousAt
  have hc : ContinuousAt (raw.point chart) 0 :=
    (continuousAt_fst.prodMk_nhds hp.snd).prodMk_nhds data.smoothLabel.atBase.continuousAt
  simpa only [data.pointZero] using hc.tendsto

theorem FastData.undo (data : FastData cyc chart raw) : ∀ᶠ arg in 𝓝 (0 : LayerArg),
    raw.fromCoord (raw.label chart arg) = (chart.embed arg).1 ∧
    raw.slowInverse (arg.1, arg.2.2) = (chart.embed arg).2 := by
  have ht : Tendsto chart.embed (𝓝 0) (𝓝 (cyc.ref 0)) := by
    simpa only [data.coordinates.through] using data.coordinates.embed.atBase.continuousAt.tendsto
  filter_upwards [data.coordinates.left, data.coordinates.onCut, ht.fst_nhds.eventually data.recovers,
    data.nearPoint.fst_nhds.eventually data.slowBack] with arg hl hc hu hs
  refine ⟨hu hc, ?_⟩
  change raw.slowInverse (arg.1, chart.slow (arg.1, (chart.embed arg).2)) = (chart.embed arg).2 at hs
  rwa [show chart.slow (arg.1, (chart.embed arg).2) = arg.2.2 from congrArg Prod.snd hl] at hs

theorem FastData.regularLabel (data : FastData cyc chart raw) : ∀ᶠ arg in 𝓝 (0 : LayerArg),
    deriv (fun xx => raw.label chart (line arg xx)) arg.2.1 ≠ 0 := by
  have hlabel : raw.label chart 0 = 0 := congrArg Prod.snd data.pointZero
  let back := fun val => chart.fast (0, raw.fromCoord val, 0)
  have hb : DifferentiableAt ℝ back 0 := by
    have he : raw.fromCoord 0 = cyc.orbit 0 := by
      simpa only [data.origin] using data.recovers.self_of_nhds data.coordinates.cut.2.1
    have hc : ContDiffAt ℝ ∞ chart.fast (0, raw.fromCoord 0, 0) := by rw [he]; exact data.coordinates.fast.atBase
    exact (hc.comp 0 (contDiffAt_const.prodMk (data.inverse.atBase.prodMk contDiffAt_const))).differentiableAt (by simp)
  have hline : HasDerivAt (line 0) (0, axis 1) 0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : Plane)))
  have hd : HasDerivAt (fun xx => raw.label chart (line 0 xx)) (fderiv ℝ (raw.label chart) 0 (0, axis 1)) 0 :=
    data.smoothLabel.along rfl hline
  have hid : (fun xx => back (raw.label chart (line 0 xx))) =ᶠ[𝓝 (0 : ℝ)] fun xx => xx := by
    have hz : raw.slowInverse (0, 0) = 0 := by
      have he := data.undo.self_of_nhds.2
      rw [data.coordinates.through] at he; exact he
    filter_upwards [hline.continuousAt.eventually data.undo, hline.continuousAt.eventually data.coordinates.left]
      with val hu hl
    have hslow : (chart.embed (line 0 val)).2 = 0 := hu.2.symm.trans hz
    unfold back
    rw [hu.1, ← hslow]
    exact congrArg Prod.fst hl
  have he := (hb.hasDerivAt.comp_of_eq 0 hd hlabel.symm).unique ((hasDerivAt_id' 0).congr_of_eventuallyEq hid)
  have hn : fderiv ℝ (raw.label chart) 0 (0, axis 1) ≠ 0 := right_ne_zero_of_mul (he.trans_ne one_ne_zero)
  have hc : ContinuousAt (fun arg => fderiv ℝ (raw.label chart) arg (0, axis 1)) 0 :=
    (data.smoothLabel.derivative.atBase.clm_apply contDiffAt_const).continuousAt
  filter_upwards [hc.eventually_ne hn, data.smoothLabel] with arg hne hs
  have harg : HasDerivAt (line arg) (0, axis 1) arg.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq arg.2.1 harg rfl).deriv.trans_ne hne

end ToralFSN
