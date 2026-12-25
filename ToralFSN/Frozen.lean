module

public import ToralFSN.Data
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

variable {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
  {arg : LayerArg} {path : ℝ → State} {time : ℝ}

theorem nearFrozen : Tendsto frozen (𝓝 0) (𝓝 0) := by
  have hc : Continuous frozen := by unfold frozen; fun_prop
  exact hc.tendsto 0

theorem Segment.freeze (seg : Segment cyc chart (frozen arg) path) (ht : time ∈ cyc.window) :
    (path time).2 = (chart.embed arg).2 := by
  have hd : ∀ val ∈ uIcc 0 time, HasDerivAt (fun val => (path val).2) 0 val := by
    intro val hv
    simpa only [System.speed, frozen, zero_smul] using derivSnd (seg.moves val (cyc.toTime ht hv))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  rw [intervalIntegral.integral_zero, seg.start] at he
  exact sub_eq_zero.mp he.symm

theorem Segment.fast (seg : Segment cyc chart (frozen arg) path) (ht : time ∈ cyc.window) :
    fastPath sys arg.1 (chart.embed arg) time (fun val => (path val).1) := by
  refine ⟨congrArg Prod.fst seg.start, ?_⟩
  intro val hv
  have hw := cyc.toTime ht (Icc_subset_uIcc hv)
  rw [← seg.freeze hw]
  exact ⟨(seg.inside val hw).1, derivFst (seg.moves val hw)⟩

theorem Segment.pushIntegral (seg : Segment cyc chart (frozen arg) path) (ht : time ∈ cyc.window) :
    chartIntegral sys chart (arg.1, 0) path time = chart.push (arg.1, (chart.embed arg).2)
      (integratedSlow sys arg.1 (chart.embed arg).2 time (fun val => (path val).1)) := by
  let drive := fun val => sys.slow ((arg.1, 0), (path val).1, (chart.embed arg).2)
  let op := fderiv ℝ chart.slow (arg.1, (chart.embed arg).2) ∘L ContinuousLinearMap.inr ℝ ℝ Plane
  have hdrive : IntervalIntegrable drive MeasureTheory.volume 0 time := by
    apply ContinuousOn.intervalIntegrable
    intro val hv
    have hw := cyc.toTime ht hv
    have hm : ((arg.1, 0), (path val).1, (chart.embed arg).2) ∈ sys.dom := by
      rw [← seg.freeze hw]; exact (seg.inside val hw).1
    have hc : ContinuousAt (fun par => ((arg.1, (0 : ℝ)), (path par).1, (chart.embed arg).2)) val :=
      continuousAt_const.prodMk_nhds ((seg.moves val hw).continuousAt.fst.prodMk_nhds continuousAt_const)
    exact ((sys.smoothSlow.continuousOn.continuousAt (sys.opened.mem_nhds hm)).comp_of_eq hc rfl).continuousWithinAt
  change _ = op (∫ val in (0 : ℝ)..time, drive val)
  rw [← op.intervalIntegral_comp_comm hdrive]
  apply intervalIntegral.integral_congr
  intro val hv
  simp only [Chart.drift, drive, op, ← seg.freeze (cyc.toTime ht hv)]; rfl

def layerImage (K : Input → Sect) (arg : LayerArg) : LayerArg := (arg.1, step K (arg.1, 0) arg.2)

theorem imageFormula (K : Input → Sect) (arg : LayerArg) :
    layerImage K arg = line arg (arg.2.1 + (K (frozen arg)).1) := by
  simp [layerImage, step, frozen, line]

theorem Return.nearImage (ret : Return cyc chart) : Tendsto (layerImage ret.K) (𝓝 0) (𝓝 0) := by
  have hread : chart.read (0, ret.path 0 (ret.duration 0)) = step ret.K 0 0 := ret.read.self_of_nhds
  rw [ret.time_zero, ret.reference cyc.period_mem, cyc.repeats.eq, ret.coordinates.read_zero] at hread
  have h0 : layerImage ret.K 0 = 0 := Prod.ext rfl hread.symm
  have hc : ContinuousAt (layerImage ret.K) 0 := by
    have hk : ContinuousAt ret.K (frozen 0) := ret.smooth.atBase.continuousAt
    have hs : ContinuousAt (fun arg => ret.K (frozen arg)) 0 := hk.comp nearFrozen
    simp_rw [show layerImage ret.K = fun arg => line arg (arg.2.1 + (ret.K (frozen arg)).1) from funext (imageFormula ret.K)]
    unfold line; fun_prop
  simpa only [h0] using hc.tendsto

theorem Return.observation (ret : Return cyc chart) (data : FastData cyc chart raw) :
    ∀ᶠ arg in 𝓝 (0 : LayerArg),
      let pt := raw.point chart arg
      raw.label chart (layerImage ret.K arg) = pt.2 + raw.disp pt ∧
      (raw.disp pt = 0 → (ret.K (frozen arg)).2 = chart.push pt.1 (raw.integral pt)) := by
  have ht : Tendsto (fun arg => (arg, ret.duration (frozen arg))) (𝓝 0) (𝓝 (0, cyc.period)) :=
    tendsto_id.prodMk_nhds (ret.nearTime.comp nearFrozen)
  filter_upwards [nearFrozen.eventually ret.segments, nearFrozen.eventually ret.windowTime,
    nearFrozen.eventually ret.first, nearFrozen.eventually ret.land, nearFrozen.eventually ret.integral,
    ht.eventually data.observed] with arg seg hw hh hl hi ho
  have hraw := ho _ (seg.fast hw) hh.2.1
  constructor
  · have hland : chart.embed (layerImage ret.K arg) = ret.path (frozen arg) (ret.duration (frozen arg)) := hl.symm
    rw [Raw.label, hland]; exact hraw.1
  · intro hz
    rw [hi, hraw.2 hz]; exact seg.pushIntegral hw

theorem Return.frozenFixed (ret : Return cyc chart) (data : FastData cyc chart raw) :
    ∀ᶠ arg in 𝓝 (0 : LayerArg), raw.disp (raw.point chart arg) = 0 → (ret.K (frozen arg)).1 = 0 := by
  filter_upwards [ret.observation data, data.undo, ret.nearImage.eventually data.undo,
    data.coordinates.left, ret.nearImage.eventually data.coordinates.left] with arg ho hu hv hl hr hz
  have he : raw.label chart (layerImage ret.K arg) = raw.label chart arg := by
    rw [ho.1, hz, add_zero]; rfl
  have hslow : (layerImage ret.K arg).2.2 = arg.2.2 := by rw [imageFormula]; rfl
  have hemp : chart.embed (layerImage ret.K arg) = chart.embed arg := by
    apply Prod.ext
    · rw [← hv.1, ← hu.1, he]
    · rw [← hv.2, ← hu.2, hslow]; rfl
  rw [hemp] at hr
  have hx : arg.2.1 + (ret.K (frozen arg)).1 = arg.2.1 := congrArg Prod.fst (hr.symm.trans hl)
  exact add_eq_left.mp hx

end ToralFSN
