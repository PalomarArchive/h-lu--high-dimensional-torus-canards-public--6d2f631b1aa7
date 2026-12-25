module

public import ToralFSN.Frozen
import Mathlib.Tactic.Linarith

public section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

variable {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw} {m : Sect → ℝ} {cf : Coeff}

theorem scalarConjugacy {coord disp returnDisp : ℝ → ℝ} {base rate left right : ℝ}
    (hc : HasDerivAt coord rate base) (hn : rate ≠ 0) (hd : HasDerivAt disp left (coord base))
    (hf : HasDerivAt returnDisp right base) (hz : returnDisp base = 0)
    (he : ∀ᶠ val in 𝓝 base, coord (val + returnDisp val) = coord val + disp (coord val)) : right = left := by
  have hl := hc.comp_of_eq base ((hasDerivAt_id' base).add hf) (by simp [hz])
  have hr := hc.add (hd.comp base hc)
  have hs := hl.unique (hr.congr_of_eventuallyEq he)
  apply mul_left_cancel₀ hn
  linarith

theorem Return.multiplier (ret : Return cyc chart) (data : FastData cyc chart raw) :
    ∀ᶠ arg in 𝓝 (0 : LayerArg), raw.disp (raw.point chart arg) = 0 →
      (fderiv ℝ ret.K (frozen arg) (0, axis 1)).1 = raw.dr (raw.point chart arg) := by
  filter_upwards [(ret.observation data).eventually_nhds, data.undo.eventually_nhds,
    data.regularLabel, data.smoothLabel, data.nearPoint.eventually data.smooth,
    nearFrozen.eventually ret.smooth, ret.frozenFixed data] with arg ho hu hn hc hd hk hf hz
  let val := arg.2.1
  let label := fun xx => raw.label chart (line arg xx)
  let disp := fun rr => raw.disp ((arg.1, (chart.embed arg).2), rr)
  let moved := fun xx => (ret.K (frozen (line arg xx))).1
  have hline : HasDerivAt (line arg) (0, axis 1) val :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have ht : Tendsto (line arg) (𝓝 val) (𝓝 arg) := hline.continuousAt.tendsto
  have hlabel : HasDerivAt label (deriv label val) val :=
    ((hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq val hline rfl).differentiableAt.hasDerivAt
  have hdisp : HasDerivAt disp (raw.dr (raw.point chart arg)) (label val) :=
    (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (label val)
      ((hasDerivAt_const (label val) (arg.1, (chart.embed arg).2)).prodMk (hasDerivAt_id' _)) rfl
  have hpack : HasDerivAt (fun xx => frozen (line arg xx)) (0, axis 1) val :=
    (hasDerivAt_const _ (arg.1, (0 : ℝ))).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hmove : HasDerivAt moved (fderiv ℝ ret.K (frozen arg) (0, axis 1)).1 val :=
    derivFst ((hk.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq val hpack rfl)
  apply scalarConjugacy hlabel hn hdisp hmove (hf hz)
  filter_upwards [ht.eventually ho, ht.eventually hu] with xx hobs hback
  have he := hobs.1
  have hslow : (chart.embed (line arg xx)).2 = (chart.embed arg).2 :=
    hback.2.symm.trans hu.self_of_nhds.2
  rw [imageFormula, Raw.point, hslow] at he
  exact he

theorem SimpleII.graphMatching (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart) :
    ∀ᶠ args in 𝓝 (0 : Sect), ret.K (surface m args) = (0, raw.drift chart m args) ∧
      (fderiv ℝ ret.K (surface m args) (0, axis 1)).1 = Real.exp args.1 - 1 := by
  have hc : ContinuousAt raw.dr 0 :=
    (hyp.data.smooth.derivative.atBase.clm_apply contDiffAt_const).continuousAt
  have hpos : ∀ᶠ pt in 𝓝 (0 : RawArg), 0 < 1 + raw.dr pt :=
    continuousAt_const.eventually_lt (continuousAt_const.add hc) (by rw [hyp.fold.2.1]; norm_num)
  filter_upwards [hyp.onSheet, hyp.nearSheet.eventually (ret.frozenFixed hyp.data),
    hyp.nearSheet.eventually (ret.observation hyp.data), hyp.nearSheet.eventually (ret.multiplier hyp.data),
    hyp.nearSheet.eventually (hyp.data.nearPoint.eventually hpos)] with args hg hf ho hm hp
  refine ⟨Prod.ext (hf hg.1) (ho.2 hg.1), ?_⟩
  have he := (Real.exp_log hp).symm.trans (congrArg Real.exp hg.2)
  exact (hm hg.1).trans (by linarith)

theorem SimpleII.matching (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart) : Layer ret.K m cf := by
  have hs := hyp.graphMatching ret
  have hsurf : surface m 0 = 0 := by unfold surface; rw [hyp.origin]; rfl
  have hd : raw.drift chart m 0 = 0 := by
    unfold Raw.drift
    rw [hyp.sheetZero, hyp.data.pointZero]
    simp only [hyp.balanced, Chart.push]
    exact map_zero _
  have hz := hs.self_of_nhds.1
  rw [hsurf, hd] at hz
  refine ⟨ret.smooth, hz, hyp.smooth, hyp.origin, hyp.flat, hyp.bend, ?_, hs.mono fun _ he => he.2,
    ?_, hyp.simple⟩
  · exact hs.mono fun _ he => congrArg Prod.fst he.1
  intro vec
  have he : (fun args => (ret.K (surface m args)).2) =ᶠ[𝓝 0] raw.drift chart m :=
    hs.mono fun _ hp => congrArg Prod.snd hp.1
  rw [he.fderiv_eq, hyp.linear]

end ToralFSN
