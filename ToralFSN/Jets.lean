module

public import ToralFSN.Matching
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Filter Topology
open scoped ContDiff
namespace ToralFSN

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

def second (fn : E → V) := fderiv ℝ (fderiv ℝ fn)

def thirdDiff (fn : E → V) := fderiv ℝ (second fn)

theorem SmoothNear.acceleration {fn : E → V} {path : ℝ → E} {vel acc : E}
    (hs : SmoothNear fn 0) (hp : SmoothNear path 0) (hz : path 0 = 0)
    (hv : HasDerivAt path vel 0) (ha : HasDerivAt (deriv path) acc 0) :
    HasDerivAt (deriv (fun val => fn (path val))) (second fn 0 vel vel + fderiv ℝ fn 0 acc) 0 := by
  have hd := (hs.derivative.along hz hv).clm_apply ha
  rw [hz, hv.deriv] at hd
  apply hd.congr_of_eventuallyEq
  have ht : Tendsto path (𝓝 0) (𝓝 0) := by simpa only [hz] using hv.continuousAt.tendsto
  filter_upwards [hp, ht.eventually hs] with val hc hf
  exact ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _
    (hc.differentiableAt (by simp)).hasDerivAt).deriv

theorem derivProj {fn : ℝ → E} {acc : E} (op : E →L[ℝ] V) (hs : SmoothNear fn 0)
    (ha : HasDerivAt (deriv fn) acc 0) : HasDerivAt (deriv (fun val => op (fn val))) (op acc) 0 := by
  apply (op.hasFDerivAt.comp_hasDerivAt _ ha).congr_of_eventuallyEq
  filter_upwards [hs] with val hv
  exact (op.hasFDerivAt.comp_hasDerivAt val (hv.differentiableAt (by simp)).hasDerivAt).deriv

def xUnit : Input := (0, axis 1)
def yUnit : Input := (0, vertical)
def zUnit : Input := (0, third)

def foldPath (m : Sect → ℝ) (val : ℝ) : Input := surface m (axis val)

variable {K : Input → Sect} {m : Sect → ℝ} {cf : Coeff}

theorem Layer.pathSmooth (lay : Layer K m cf) : SmoothNear (foldPath m) 0 :=
  SmoothNear.comp (fn := axis) (gn := surface m) lay.surface_smooth
    (Eventually.of_forall fun _ => by unfold axis; fun_prop)

theorem Layer.pathJet (lay : Layer K m cf) :
    HasDerivAt (foldPath m) xUnit 0 ∧ HasDerivAt (deriv (foldPath m)) (-yUnit) 0 := by
  let height := fun val => m (axis val)
  have hz : HasDerivAt height 0 0 := by
    have hd := lay.graph.along (show axis 0 = 0 from rfl) (axis_deriv 0)
    rw [lay.flat] at hd; exact hd
  have hpath (val slope : ℝ) (hd : HasDerivAt height slope val) :
      HasDerivAt (foldPath m) ((0 : Params), (1 : ℝ), slope, (0 : ℝ)) val := by
    change HasDerivAt (fun x => ((0 : Params), x, height x, (0 : ℝ)))
      ((0 : Params), (1 : ℝ), slope, (0 : ℝ)) val
    exact (hasDerivAt_const val (0 : Params)).prodMk
      ((hasDerivAt_id' val).prodMk (hd.prodMk (hasDerivAt_const val (0 : ℝ))))
  refine ⟨hpath _ _ hz, ?_⟩
  have hacc := (hasDerivAt_const (0 : ℝ) (0 : Params)).prodMk ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk
    (lay.curvature.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
  rw [show -yUnit = ((0 : Params), (0 : ℝ), (-1 : ℝ), (0 : ℝ)) by ext <;> simp [yUnit, vertical]]
  apply hacc.congr_of_eventuallyEq
  filter_upwards [(axis_deriv 0).continuousAt.eventually lay.graph] with val hv
  exact (hpath _ _ ((hv.differentiableAt (by simp)).comp _ (axis_deriv val).differentiableAt).hasDerivAt).deriv

theorem Layer.symmetry (lay : Layer K m cf) (left right : Input) :
    second K 0 left right = second K 0 right left :=
  lay.smooth.atBase.isSymmSndFDerivAt (by simp) left right

theorem Layer.noXZ (lay : Layer K m cf) : (second K 0 xUnit zUnit).1 = 0 := by
  let lineZ := fun val : ℝ => ((0 : ℝ), val, (0 : ℝ))
  have hd : HasDerivAt lineZ (0, 1, 0) 0 := (hasDerivAt_const _ _).prodMk
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hm := lay.graph.along (show lineZ 0 = 0 from rfl) hd
  rw [lay.flat] at hm
  have hp : HasDerivAt (fun val => surface m (lineZ val)) zUnit 0 := by
    change HasDerivAt (fun val => ((0 : Params), (0 : ℝ), m (lineZ val), val))
      ((0 : Params), (0 : ℝ), (0 : ℝ), (1 : ℝ)) 0
    exact (hasDerivAt_const (0 : ℝ) (0 : Params)).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hm.prodMk (hasDerivAt_id' (0 : ℝ))))
  have he := (lay.smooth.derivative.along lay.surface_zero hp).clm_apply (hasDerivAt_const 0 xUnit)
  rw [map_zero, add_zero] at he
  have hmatch : ∀ᶠ val in 𝓝 (0 : ℝ), (fderiv ℝ K (surface m (lineZ val)) xUnit).1 = 0 := by
    filter_upwards [hd.continuousAt.eventually lay.multiplier] with val hv
    simpa only [lineZ, Real.exp_zero, sub_self] using! hv
  rw [lay.symmetry]
  exact (derivFst he).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hmatch)

theorem Layer.cubicCancel (lay : Layer K m cf) :
    (thirdDiff K 0 xUnit xUnit xUnit).1 = 1 + (second K 0 xUnit yUnit).1 := by
  have hz : foldPath m 0 = 0 := lay.surface_zero
  have ha := lay.smooth.derivative.acceleration lay.pathSmooth hz lay.pathJet.1 lay.pathJet.2
  let op : (Input →L[ℝ] Sect) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ Plane).comp (ContinuousLinearMap.apply ℝ Sect xUnit)
  have hs : SmoothNear (fun val => fderiv ℝ K (foldPath m val)) 0 :=
    SmoothNear.comp (fn := foldPath m) (gn := fderiv ℝ K) (by rw [hz]; exact lay.smooth.derivative) lay.pathSmooth
  have hd := derivProj op hs ha
  have he : (fun val => op (fderiv ℝ K (foldPath m val))) =ᶠ[𝓝 (0 : ℝ)] fun val => Real.exp val - 1 :=
    (axis_deriv 0).continuousAt.eventually lay.multiplier
  have hder : deriv (fun val => Real.exp val - 1) = Real.exp :=
    funext fun val => ((Real.hasDerivAt_exp val).sub_const 1).deriv
  have hed := he.deriv
  rw [hder] at hed
  have heq := hd.unique ((Real.hasDerivAt_exp 0).congr_of_eventuallyEq hed)
  rw [map_neg, Real.exp_zero] at heq
  change (thirdDiff K 0 xUnit xUnit xUnit).1 + -(second K 0 yUnit xUnit).1 = 1 at heq
  rw [lay.symmetry yUnit] at heq
  linarith

variable {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}

theorem SimpleII.secondXX (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart) :
    second ret.K 0 xUnit xUnit = (1, 2 * cf.γ + dy ret.K, 2 * cf.η + jy ret.K) := by
  have lay := hyp.matching ret
  have ha := lay.smooth.acceleration lay.pathSmooth (show foldPath m 0 = 0 from lay.surface_zero)
    lay.pathJet.1 lay.pathJet.2
  have he : (fun val => ret.K (foldPath m val)) =ᶠ[𝓝 (0 : ℝ)]
      fun val => ((0 : ℝ), raw.drift chart m (axis val)) :=
    (axis_deriv 0).continuousAt.eventually ((hyp.graphMatching ret).mono fun _ hp => hp.1)
  have hs : SmoothNear (fun val => ret.K (foldPath m val)) 0 :=
    SmoothNear.comp (fn := foldPath m) (gn := ret.K) (by
      rw [show foldPath m 0 = 0 from lay.surface_zero]; exact lay.smooth) lay.pathSmooth
  have hx := derivProj (ContinuousLinearMap.fst ℝ ℝ Plane) hs ha
  have hy := derivProj (ContinuousLinearMap.snd ℝ ℝ Plane) hs ha
  have h1 : (fun val => (ret.K (foldPath m val)).1) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) :=
    he.mono fun _ hp => congrArg Prod.fst hp
  have h2 : (fun val => (ret.K (foldPath m val)).2) =ᶠ[𝓝 (0 : ℝ)] fun val => raw.drift chart m (axis val) :=
    he.mono fun _ hp => congrArg Prod.snd hp
  have hfirst := hx.unique (((hasDerivAt_const 0 (0 : ℝ))).congr_of_eventuallyEq
    (by simpa only [deriv_const'] using! h1.deriv))
  have hsecond := hy.unique (hyp.quadratic.congr_of_eventuallyEq h2.deriv)
  have hz : second ret.K 0 xUnit xUnit + fderiv ℝ ret.K 0 (-yUnit) = (0, 2 * cf.γ, 2 * cf.η) :=
    Prod.ext hfirst hsecond
  rw [map_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add] at hz
  rw [hz]; ext <;> simp [dy, jy, yUnit, lay.normalized]

end ToralFSN
