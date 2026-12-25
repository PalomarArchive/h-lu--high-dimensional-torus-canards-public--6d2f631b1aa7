module

public import ToralFSN.Pencil
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Filter Topology Polynomial
open scoped ContDiff
namespace ToralFSN

def scaleSlow (eps : ℝ) (vec : Sect) : Sect := (vec.1, eps * vec.2.1, eps * vec.2.2)

def scaled (cols : Columns) (eps : ℝ) : Columns :=
  (axis 1 + scaleSlow eps cols.1, vertical + scaleSlow eps cols.2.1, third + scaleSlow eps cols.2.2)

/-- Matrix of the actual return derivative, in the three coordinate directions. -/
def jacobian (K : Params × Sect → Sect) (branch : Params → Sect) (par : Params) :=
  let op := fderiv ℝ (step K par) (branch par)
  mat (op (axis 1), op vertical, op third)

def detLog (K : Params × Sect → Sect) (branch : Params → Sect) (par : Params) : ℝ :=
  Real.log (jacobian K branch par).det

def weakValue (eps rate : ℝ) : ℝ := 1 + eps * rate

def sigma (cols : Columns) (eps rate : ℝ) : ℝ :=
  cols.1.1 + eps * (cols.2.1.2.1 + cols.2.2.2.2 - rate)

def quotient (cols : Columns) (rate : ℝ) : ℝ := (mat cols).det / rate

def piTwo (cols : Columns) (eps rate : ℝ) : ℝ := eps * quotient cols rate

def pairProduct (cols : Columns) (eps rate : ℝ) : ℝ :=
  1 + sigma cols eps rate + piTwo cols eps rate

variable {K : Params × Sect → Sect} {branch : Params → Sect}

theorem stepDerivative {par : Params} {pt : Sect} (hd : DifferentiableAt ℝ K (par, pt)) (vec : Sect) :
    fderiv ℝ (step K par) pt vec = vec + scaleSlow par.2 (fderiv ℝ K (par, pt) (0, vec)) := by
  have hu := hasFDerivAt_id (𝕜 := ℝ) pt
  have hk := hd.hasFDerivAt.comp pt ((hasFDerivAt_const (𝕜 := ℝ) par pt).prodMk hu)
  have hs := (hu.fst.add hk.fst).prodMk ((hu.snd.fst.add (hk.snd.fst.const_smul par.2)).prodMk
    (hu.snd.snd.add (hk.snd.snd.const_smul par.2)))
  exact DFunLike.congr_fun hs.fderiv vec

theorem jacobianNear (hs : SmoothNear K 0) (hg : ZeroGraph K 0 branch) :
    ∀ᶠ par in 𝓝 (0 : Params), jacobian K branch par = mat (scaled (divided K branch par) par.2) := by
  filter_upwards [hg.nearPlace.eventually hs] with par hp
  have hd : DifferentiableAt ℝ K (par, branch par) := hp.differentiableAt (by simp)
  simp only [jacobian, stepDerivative hd]; rfl

set_option maxHeartbeats 1000000 in
theorem pencilIdentity (cols : Columns) (eps rate val : ℝ) :
    rate * (mat (scaled cols eps)).charpoly.eval (1 + val) =
      (val - eps * rate) * (rate * (val ^ 2 - sigma cols eps rate * val) + eps * (mat cols).det) -
        val * eps * pencilDet cols eps rate := by
  simp [Matrix.eval_charpoly, Matrix.det_fin_three, Matrix.scalar, pencilDet, subDiag, sigma,
    mat, scaled, axis, vertical, third, scaleSlow]
  ring

theorem factorReal {cols : Columns} {eps rate : ℝ} (hn : rate ≠ 0)
    (hz : pencilDet cols eps rate = 0) (val : ℝ) :
    (mat (scaled cols eps)).charpoly.eval val =
      (val - weakValue eps rate) * ((val - 1) ^ 2 - sigma cols eps rate * (val - 1) + piTwo cols eps rate) := by
  apply mul_left_cancel₀ hn
  have he := pencilIdentity cols eps rate (val - 1)
  rw [add_sub_cancel, hz] at he
  rw [he]
  unfold weakValue piTwo quotient
  field_simp
  ring

theorem factorPoly {cols : Columns} {eps rate : ℝ} (hn : rate ≠ 0)
    (hz : pencilDet cols eps rate = 0) :
    (mat (scaled cols eps)).charpoly = (X - C (weakValue eps rate)) *
      ((X - 1) ^ 2 - C (sigma cols eps rate) * (X - 1) + C (piTwo cols eps rate)) := by
  apply Polynomial.funext
  intro val
  simp [factorReal hn hz]

theorem factorComplex {cols : Columns} {eps rate : ℝ} (hn : rate ≠ 0)
    (hz : pencilDet cols eps rate = 0) (val : ℂ) :
    ((mat (scaled cols eps)).charpoly.map Complex.ofRealHom).eval val =
      (val - weakValue eps rate) * ((val - 1) ^ 2 - sigma cols eps rate * (val - 1) + piTwo cols eps rate) := by
  simp [factorPoly hn hz]

theorem determinantProduct {cols : Columns} {eps rate : ℝ} (hn : rate ≠ 0)
    (hz : pencilDet cols eps rate = 0) :
    (mat (scaled cols eps)).det = weakValue eps rate * pairProduct cols eps rate := by
  have he := factorReal hn hz 0
  rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, Fintype.card_fin] at he
  unfold pairProduct
  linear_combination -he

end ToralFSN
