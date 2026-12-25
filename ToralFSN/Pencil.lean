module

public import ToralFSN.Ordinary
public import ToralFSN.Dependencies
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace ToralFSN

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem SmoothNear.derivative {fn : E → V} {base : E} (hs : SmoothNear fn base) :
    SmoothNear (fderiv ℝ fn) base := hs.mono fun _ hp => hp.fderiv_right (by simp)

theorem SmoothNear.slice {fn : E × ℝ → V} {base : E × ℝ} (hs : SmoothNear fn base) :
    HasDerivAt (fun val => fn (base.1, val)) (fderiv ℝ fn base (0, 1)) base.2 :=
  (hs.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt base.2
    ((hasDerivAt_const base.2 base.1).prodMk (hasDerivAt_id' base.2))

theorem implicit_scalar [CompleteSpace E] {fn : E × ℝ → ℝ} {base : E × ℝ} {vel : ℝ}
    (hs : SmoothNear fn base) (hz : fn base = 0)
    (hd : HasDerivAt (fun val => fn (base.1, val)) vel base.2) (hn : vel ≠ 0) :
    ∃ sel, ZeroGraph fn base sel :=
  implicit_near hs hz (invertible_scalar (by
    change fderiv ℝ fn base (0, 1) ≠ 0
    rwa [hs.slice.unique hd]))

abbrev Columns := Sect × Sect × Sect

def third : Sect := (0, 0, 1)

def mat (cols : Columns) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cols.1.1, cols.2.1.1, cols.2.2.1;
     cols.1.2.1, cols.2.1.2.1, cols.2.2.2.1;
     cols.1.2.2, cols.2.1.2.2, cols.2.2.2.2]

def subDiag (cols : Columns) (fast slow : ℝ) : Columns :=
  ((cols.1.1 - fast, cols.1.2), (cols.2.1.1, cols.2.1.2.1 - slow, cols.2.1.2.2),
    (cols.2.2.1, cols.2.2.2.1, cols.2.2.2.2 - slow))

def place (branch : Params → Sect) (par : Params) : Params × Sect := (par, branch par)

/-- Columns of the divided displacement derivative on the fixed-point branch. -/
def divided (K : Params × Sect → Sect) (branch : Params → Sect) (par : Params) : Columns :=
  (fderiv ℝ K (place branch par) (0, axis 1), fderiv ℝ K (place branch par) (0, vertical),
    fderiv ℝ K (place branch par) (0, third))

def pencilDet (cols : Columns) (eps rate : ℝ) : ℝ :=
  (mat (subDiag cols (eps * rate) rate)).det

/-- The regularized eigenvalue equation (4.5), including ε = 0. -/
def pencil (K : Params × Sect → Sect) (branch : Params → Sect) (arg : Params × ℝ) : ℝ :=
  pencilDet (divided K branch arg.1) arg.1.2 arg.2

variable {K : Params × Sect → Sect} {branch : Params → Sect} {a d e j β : ℝ}

theorem ZeroGraph.atPlace (hg : ZeroGraph K 0 branch) : place branch 0 = 0 := by
  unfold place; rw [hg.data]; rfl

theorem ZeroGraph.smoothPlace (hg : ZeroGraph K 0 branch) : SmoothNear (place branch) 0 :=
  hg.smooth.mono fun _ hp => contDiffAt_id.prodMk hp

theorem ZeroGraph.nearPlace (hg : ZeroGraph K 0 branch) : Tendsto (place branch) (𝓝 0) (𝓝 0) := by
  simpa only [hg.atPlace] using hg.smoothPlace.atBase.continuousAt.tendsto

theorem smoothDivided (hs : SmoothNear K 0) (hg : ZeroGraph K 0 branch) :
    SmoothNear (divided K branch) 0 := by
  filter_upwards [hg.smoothPlace, hg.nearPlace.eventually hs.derivative] with par hp hd
  have hc := hd.comp par hp
  exact (hc.clm_apply contDiffAt_const).prodMk
    ((hc.clm_apply contDiffAt_const).prodMk (hc.clm_apply contDiffAt_const))

theorem smoothDet {fn : E → Columns} {base : E} (hs : SmoothNear fn base) :
    SmoothNear (fun pt => (mat (fn pt)).det) base := by
  simp [mat, Matrix.det_fin_three]
  filter_upwards [hs] with pt hp
  fun_prop

theorem smoothPencil (hs : SmoothNear K 0) (hg : ZeroGraph K 0 branch) (rate : ℝ) :
    SmoothNear (pencil K branch) (0, rate) := by
  apply smoothDet (fn := fun arg : Params × ℝ => subDiag (divided K branch arg.1) (arg.1.2 * arg.2) arg.2)
  filter_upwards [(continuous_fst.tendsto ((0 : Params), rate)).eventually (smoothDivided hs hg)] with arg hd
  unfold subDiag
  fun_prop

theorem SectionJet.dividedZero (jet : SectionJet K a d e j β) (hg : ZeroGraph K 0 branch) :
    divided K branch 0 = ((0, -a, 0), (1, d, j), (0, e, β)) := by
  simp [divided, hg.atPlace, jet.linear, action, axis, vertical, third]

theorem SectionJet.detZero (jet : SectionJet K a d e j β) (hg : ZeroGraph K 0 branch) :
    (mat (divided K branch 0)).det = a * β := by
  rw [jet.dividedZero hg]
  simp [mat, Matrix.det_fin_three]

theorem SectionJet.pencilZero (jet : SectionJet K a d e j β) (hg : ZeroGraph K 0 branch) (rate : ℝ) :
    pencil K branch (0, rate) = a * (β - rate) := by
  simp only [pencil, pencilDet, jet.dividedZero hg, subDiag, Prod.snd_zero, zero_mul, sub_zero]
  exact weakPencil a d e j β rate

theorem SectionJet.weakBranch (jet : SectionJet K a d e j β) (hg : ZeroGraph K 0 branch) :
    ∃ rate, ZeroGraph (pencil K branch) (0, β) rate := by
  have hd : HasDerivAt (fun val => pencil K branch (0, val)) (-a) β := by
    simp_rw [jet.pencilZero hg]
    simpa using ((hasDerivAt_id' β).const_sub β).const_mul a
  exact implicit_scalar (smoothPencil jet.smooth hg β) (by rw [jet.pencilZero hg]; ring) hd
    (neg_ne_zero.mpr jet.fast)

end ToralFSN
