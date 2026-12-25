module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Palomar statement interface for Theorem 2.2

Standalone Mathlib-only definitions for Haibo Lu, *"Invariant tori at a folded
saddle-node of periodic orbits"* (`paper/cycles.tex`, lines 132–190; frozen
commit `987b4318114ffabc9d88e09bac8d8cf6528e9a8b`). All definitions are pure
term-mode declarations without placeholder holes, shared verbatim as the prefix
of `Challenge.lean` and imported by `ToralFSN.PalomarBridge`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter Topology Asymptotics
open scoped ContDiff ComplexConjugate Polynomial

namespace ToralFSN.Palomar

/-- Parameter pair `(μ, ε)` (control parameter `μ`, singular parameter `ε`). -/
abbrev Params := ℝ × ℝ
/-- Two-dimensional plane (`X` fast variables or `s` slow variables). -/
abbrev Plane := ℝ × ℝ
/-- Full four-dimensional state `(X, s)`. -/
abbrev State := Plane × Plane
/-- Local three-dimensional return section in normalized coordinates `(x, y, z)`. -/
abbrev Sect := ℝ × ℝ × ℝ
/-- Complexification of `Sect`. -/
abbrev SectC := ℂ × ℂ × ℂ
/-- Two-dimensional normal bundle fiber coordinates used in normal hyperbolicity. -/
abbrev Normal := ℝ × ℝ
/-- Combined parameter and section point `((μ, ε), (x, y, z))`. -/
abbrev Input := Params × Sect
/-- Fast-layer parameter and section point `(μ, (x, y, z))`. -/
abbrev LayerArg := ℝ × Sect
/-- Raw layer-return coordinates `((μ, s), r)`. -/
abbrev RawArg := (ℝ × Plane) × ℝ

/-- `fn` is `C^∞` on a single open neighborhood of `base`. -/
def SmoothNear {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (fn : E → V) (base : E) : Prop :=
  ∀ᶠ pt in 𝓝 base, ContDiffAt ℝ ∞ fn pt

/-- Smooth autonomous four-dimensional fast–slow system (1.1) on an open domain. -/
structure System where
  dom : Set (Params × State)
  fast : Params × State → Plane
  slow : Params × State → Plane
  opened : IsOpen dom
  smoothFast : ContDiffOn ℝ ∞ fast dom
  smoothSlow : ContDiffOn ℝ ∞ slow dom

/-- Full vector field `(f, ε g)` of system (1.1) in fast time. -/
def System.speed (sys : System) (point : Params × State) : State :=
  (sys.fast point, point.1.2 • sys.slow point)

/-- Planar divergence `tr D_X f(X, s, μ, 0)` of the frozen fast vector field. -/
def fastDiv (sys : System) (μ : ℝ) (s : Plane) (X : Plane) : ℝ :=
  let A := fderiv ℝ (fun Y => sys.fast ((μ, 0), Y, s)) X
  (A (1, 0)).1 + (A (0, 1)).2

/-- Nonconstant reference fast periodic orbit at `(μ, s, ε) = (0, 0, 0)` of minimal period `T₀ > 0`. -/
structure Cycle (sys : System) where
  orbit : ℝ → Plane
  period : ℝ
  positive : 0 < period
  periodic : Function.Periodic orbit period
  first : ∀ time ∈ Ioo 0 period, orbit time ≠ orbit 0
  inside : ∀ time, (0, orbit time, 0) ∈ sys.dom
  motion : ∀ time, HasDerivAt orbit (sys.fast (0, orbit time, 0)) time

/-- Reference cycle embedded in 4D state space with `s = 0`. -/
def Cycle.ref {sys : System} (cyc : Cycle sys) (time : ℝ) : State := (cyc.orbit time, 0)

/-- Global two-sided solution `ℝ → State` of (1.1) at parameter `par`. -/
def SolutionOf (sys : System) (par : Params) (orbit : ℝ → State) : Prop :=
  ∀ time, (par, orbit time) ∈ sys.dom ∧ HasDerivAt orbit (sys.speed (par, orbit time)) time

/-- Periodic orbit through `point` of minimal positive period `period` with image `support`. -/
def PeriodicAt (sys : System) (par : Params) (point : State) (period : ℝ)
    (support : Set State) : Prop :=
  0 < period ∧ ∃ orbit, SolutionOf sys par orbit ∧ orbit 0 = point ∧
    Function.Periodic orbit period ∧ range orbit = support ∧
    ∀ time ∈ Ioo 0 period, orbit time ≠ point

/-- Full flow-invariance: every point lies on a global two-sided solution contained in `points`. -/
def Invariant (sys : System) (par : Params) (points : Set State) : Prop :=
  ∀ state ∈ points, ∃ orbit, SolutionOf sys par orbit ∧ orbit 0 = state ∧ range orbit ⊆ points

/-- Open flow tube containing the reference cycle `range cyc.ref`. -/
def Tube {sys : System} (cyc : Cycle sys) (region : Set State) : Prop :=
  IsOpen region ∧ range cyc.ref ⊆ region

/-- Transverse crossing of `path` through the zero level of `test` at time `base`. -/
def Crosses {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (path : ℝ → E) (test : E → ℝ) (base : ℝ) : Prop :=
  SmoothNear test (path base) ∧ test (path base) = 0 ∧
    deriv (fun time => test (path time)) base ≠ 0

/-- Local transverse section chart `(test, fast, slow, embed)` near the reference cycle. -/
structure Chart where
  test : Plane → ℝ
  fast : ℝ × State → ℝ
  slow : ℝ × Plane → Plane
  embed : ℝ × Sect → State

/-- The 4D section defining function induced by `chart.test`. -/
def Chart.cut (chart : Chart) (state : State) : ℝ := chart.test state.1

/-- Coordinate readout `(μ, (X, s)) ↦ (x, y, z)` on the section. -/
def Chart.read (chart : Chart) (arg : ℝ × State) : Sect :=
  (chart.fast arg, chart.slow (arg.1, arg.2.2))

/-- Pushforward of a slow vector along `D_s chart.slow(μ, s)`. -/
def Chart.push (chart : Chart) (arg : ℝ × Plane) (vec : Plane) : Plane :=
  fderiv ℝ chart.slow arg (0, vec)

/-- Regularity and local-inverse compatibility of a transverse section chart around `cyc`. -/
structure SectionChart {sys : System} (cyc : Cycle sys) (chart : Chart) : Prop where
  through : chart.embed 0 = cyc.ref 0
  cut : Crosses cyc.ref chart.cut 0
  slow : SmoothNear chart.slow 0
  fast : SmoothNear chart.fast (0, cyc.ref 0)
  embed : SmoothNear chart.embed 0
  onCut : ∀ᶠ arg in 𝓝 (0 : ℝ × Sect), chart.cut (chart.embed arg) = 0
  left : ∀ᶠ arg in 𝓝 (0 : ℝ × Sect), chart.read (arg.1, chart.embed arg) = arg.2
  right : ∀ᶠ arg in 𝓝 ((0 : ℝ), cyc.ref 0), chart.cut arg.2 = 0 →
    chart.embed (arg.1, chart.read arg) = arg.2

/-- Defining function of the orthogonal line through `p₀` normal to `v₀`. -/
def canonTest (p₀ v₀ : Plane) (X : Plane) : ℝ := (X.1 - p₀.1) * v₀.1 + (X.2 - p₀.2) * v₀.2

/-- Scalar coordinate along the orthogonal section normal to `v₀`. -/
def canonCoord (p₀ v₀ : Plane) (X : Plane) : ℝ :=
  ((X.1 - p₀.1) * (-v₀.2) + (X.2 - p₀.2) * v₀.1) / (v₀.1 ^ 2 + v₀.2 ^ 2)

/-- Parameterization of the orthogonal section by scalar coordinate `r`. -/
def canonFromCoord (p₀ v₀ : Plane) (r : ℝ) : Plane := (p₀.1 + r * (-v₀.2), p₀.2 + r * v₀.1)

/-- Canonical orthogonal transverse section chart through `p₀` with normal `v₀`. -/
def canonChart (p₀ v₀ : Plane) : Chart where
  test := canonTest p₀ v₀
  fast := fun arg => canonCoord p₀ v₀ arg.2.1
  slow := Prod.snd
  embed := fun arg => (canonFromCoord p₀ v₀ arg.2.1, arg.2.2)

/-- Solution of the frozen fast layer ODE (`ε = 0`) on `[0, time]`. -/
def fastPath (sys : System) (par : ℝ) (initial : State) (time : ℝ) (path : ℝ → Plane) : Prop :=
  path 0 = initial.1 ∧ ∀ val ∈ Icc 0 time,
    ((par, 0), path val, initial.2) ∈ sys.dom ∧
    HasDerivAt path (sys.fast ((par, 0), path val, initial.2)) val

/-- Integrated slow drift `B = ∫₀^T g(Γ(t), s, μ, 0) dt` along a fast-layer trajectory. -/
def integratedSlow (sys : System) (par : ℝ) (start : Plane) (time : ℝ) (path : ℝ → Plane) : Plane :=
  ∫ val in (0 : ℝ)..time, sys.slow ((par, 0), path val, start)

/-- Coordinate axis map `x ↦ (x, 0, 0)` in `Sect`. -/
def axis (xx : ℝ) : Sect := (xx, 0, 0)

/-- Embedding `(x, z, μ) ↦ (μ, (x, m(x, z, μ), z))` into the frozen layer (`ε = 0`). -/
def sheet (m : Sect → ℝ) (args : Sect) : LayerArg := (args.2.2, args.1, m args, args.2.1)

/-- Embedding `(x, z, μ) ↦ ((μ, 0), (x, m(x, z, μ), z))` into full input space. -/
def surface (m : Sect → ℝ) (args : Sect) : Input := ((args.2.2, 0), args.1, m args, args.2.1)

/-- Raw scalar coordinate `r`, layer displacement `D(r, s, μ)`, and candidate unaveraged drift map
`B(r, s, μ)`. No smoothness is required on `raw.integral` by `Raw` or `FastData` itself: in
`FastData.observed`, `raw.integral` is required to agree with the trajectory integral `∫₀^T g dt`
on the cycle locus `D = 0` (`paper/cycles.tex`, lines 26–35 and 51–66; lines 115–117 note that
eq. (2.9) requires no extension off `M_μ`, and in `SimpleII` on-sheet smoothness follows from
return matching). Smoothness of `raw.integral` is supplied by `SmoothNear raw₀.integral 0` in the
canonical existence conjunct of `canonical_normalization`, or assumed via `CanonicalFold.smoothInt`
for arbitrary normalization inputs; `ObservedAllReturns` strengthens observation to agreement with
`∫₀^T g dt` at every nearby fast-layer return. -/
structure Raw where
  coord : Plane → ℝ
  fromCoord : ℝ → Plane
  slowInverse : ℝ × Plane → Plane
  disp : RawArg → ℝ
  integral : RawArg → Plane

/-- Scalar coordinate `r` corresponding to a section point `arg`. -/
def Raw.label (raw : Raw) (chart : Chart) (arg : LayerArg) : ℝ := raw.coord (chart.embed arg).1

/-- Raw coordinates `((μ, s), r)` corresponding to a section point `arg`. -/
def Raw.point (raw : Raw) (chart : Chart) (arg : LayerArg) : RawArg :=
  ((arg.1, (chart.embed arg).2), raw.label chart arg)

/-- Partial derivative `D_r(r, s, μ)` of the layer displacement. -/
def Raw.dr (raw : Raw) (arg : RawArg) : ℝ := fderiv ℝ raw.disp arg (0, 1)

/-- Integrated drift `(U, V) = D_s(y, z) B` restricted to the cycle surface `y = m(x, z, μ)`. -/
def Raw.drift (raw : Raw) (chart : Chart) (m : Sect → ℝ) (args : Sect) : Plane :=
  let pt := raw.point chart (sheet m args)
  chart.push pt.1 (raw.integral pt)

/-- Fast-layer (`ε = 0`) section return data matching `D` to every nearby return near `T₀` and
encoding the second equation of (2.2) (`B = ∫₀^T g dt`) as an observational condition on the cycle
locus `D = 0` (`paper/cycles.tex`, lines 26–35 and 115–117), without imposing smoothness or
off-locus values on `raw.integral` (see `ObservedAllReturns` for all nearby returns). -/
structure FastData {sys : System} (cyc : Cycle sys) (chart : Chart) (raw : Raw) : Prop where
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

/-- Agreement of `raw.integral` with the fast-layer trajectory integral `∫₀^T g dt`
at every nearby fast-layer return near `cyc.period` (not only on the cycle locus `D = 0`). -/
def ObservedAllReturns {sys : System} (cyc : Cycle sys) (chart : Chart) (raw : Raw) : Prop :=
  ∀ᶠ pair in 𝓝 ((0 : LayerArg), cyc.period), ∀ path,
    fastPath sys pair.1.1 (chart.embed pair.1) pair.2 path → chart.test (path pair.2) = 0 →
      raw.integral (raw.point chart pair.1) =
        integratedSlow sys pair.1.1 (chart.embed pair.1).2 pair.2 path

/-- Nondegenerate fold (2.1) and balance `B(0) = 0` in raw fast-section coordinates. -/
structure CanonicalFold {sys : System} (cyc : Cycle sys) (chart : Chart) (raw : Raw) : Prop where
  data : FastData cyc chart raw
  smoothInt : SmoothNear raw.integral 0
  disp0 : raw.disp 0 = 0
  dr0 : raw.dr 0 = 0
  drr0 : fderiv ℝ raw.dr 0 (0, 1) ≠ 0
  transSlow : ∃ v : Plane, fderiv ℝ raw.disp 0 ((0, v), 0) ≠ 0
  balanced : raw.integral 0 = 0

/-- Integrated-drift coefficients `(a, e, β, p, q, γ, η)` in eq. (2.4). -/
structure Coeff where
  a : ℝ
  e : ℝ
  β : ℝ
  p : ℝ
  q : ℝ
  γ : ℝ
  η : ℝ

/-- Transversality constant `ρ = (p - e q / β) / a` from eq. (2.6). -/
def Coeff.rho (cf : Coeff) : ℝ := (cf.p - cf.e * cf.q / cf.β) / cf.a
/-- Limiting first Lyapunov coefficient `L = (γ - 2 e η / β) / (2 a)` from eq. (2.9). -/
def Coeff.cubic (cf : Coeff) : ℝ := (cf.γ - 2 * cf.e * cf.η / cf.β) / (2 * cf.a)
/-- Simple type II crossing nondegeneracy (2.6): `a e β ≠ 0` and `ρ ≠ 0`. -/
def Coeff.simple (cf : Coeff) : Prop := cf.a * cf.e * cf.β ≠ 0 ∧ cf.rho ≠ 0
/-- Linear part of the integrated drifts `(U, V)` in eq. (2.4). -/
def driftLinear (cf : Coeff) (vec : Sect) : Plane :=
  (-cf.a * vec.1 + cf.e * vec.2.1 + cf.p * vec.2.2, cf.β * vec.2.1 + cf.q * vec.2.2)

/-- Definition 2.1 (§2.2): simple type II crossing hypothesis in §2.1-normalized coordinates
(eqs. (2.1)–(2.4)) together with the algebraic nondegeneracy criteria of eq. (2.6)
(`a e β ≠ 0`, `ρ ≠ 0`); does not formalize the desingularized slow flow (2.5) or the
centre-graph stability exchange (2.8). -/
structure SimpleII {sys : System} (cyc : Cycle sys) (chart : Chart) (raw : Raw)
    (m : Sect → ℝ) (cf : Coeff) : Prop where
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

/-- Return map `P_{μ, ε}(x, y, z) = (x + K₁, y + ε K₂, z + ε K₃)` in eq. (4.1). -/
def step (K : Input → Sect) (par : Params) (pt : Sect) : Sect :=
  (pt.1 + (K (par, pt)).1, pt.2.1 + par.2 * (K (par, pt)).2.1,
    pt.2.2 + par.2 * (K (par, pt)).2.2)

/-- Local smooth first-return map of (1.1) on the section `chart`, smooth down to `ε = 0`. -/
structure LocalReturn {sys : System} (cyc : Cycle sys) (chart : Chart) where
  K : Input → Sect
  path : Input → ℝ → State
  duration : Input → ℝ
  radius : ℝ
  positive : 0 < radius
  reference : EqOn (path 0) cyc.ref (Icc 0 (cyc.period + cyc.period / 2))
  smoothPath : ∀ time ∈ Icc 0 (cyc.period + cyc.period / 2),
    SmoothNear (fun arg : Input × ℝ => path arg.1 arg.2) (0, time)
  solves : ∀ᶠ pt in 𝓝 (0 : Input),
    path pt 0 = chart.embed (pt.1.1, pt.2) ∧
    ∀ time ∈ Icc 0 (cyc.period + cyc.period / 2),
      (pt.1, path pt time) ∈ sys.dom ∧
      HasDerivAt (path pt) (sys.speed (pt.1, path pt time)) time
  timeZero : duration 0 = cyc.period
  smoothDuration : SmoothNear duration 0
  firstHit : ∀ᶠ pt in 𝓝 (0 : Input),
    0 < duration pt ∧
    chart.cut (path pt (duration pt)) = 0 ∧
    dist (path pt (duration pt)) (cyc.ref 0) < radius ∧
    ∀ val ∈ Ioo 0 (duration pt), chart.cut (path pt val) = 0 →
      radius ≤ dist (path pt val) (cyc.ref 0)
  smoothK : SmoothNear K 0
  lands : ∀ᶠ pt in 𝓝 (0 : Input),
    path pt (duration pt) = chart.embed (pt.1.1, step K pt.1 pt.2)

/-- Trajectory image `path pt '' [0, duration pt]` for one return. -/
def LocalReturn.support {sys : System} {cyc : Cycle sys} {chart : Chart}
    (ret : LocalReturn cyc chart) (pt : Input) : Set State :=
  ret.path pt '' Icc 0 (ret.duration pt)

/-- 3×3 Jacobian matrix `DP_{μ, ε}(branch(μ, ε))` in the standard `(x, y, z)` basis. -/
def jacobian (K : Input → Sect) (branch : Params → Sect) (par : Params) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let op := fderiv ℝ (step K par) (branch par)
  let c1 := op (1, 0, 0)
  let c2 := op (0, 1, 0)
  let c3 := op (0, 0, 1)
  !![c1.1, c2.1, c3.1; c1.2.1, c2.2.1, c3.2.1; c1.2.2, c2.2.2, c3.2.2]

/-- Equation (2.10): `S(μ, ε) = log det DP_{μ, ε}(u_*(μ, ε))`. -/
def detLog (K : Input → Sect) (branch : Params → Sect) (par : Params) : ℝ :=
  Real.log (jacobian K branch par).det

/-- Partial derivative `∂_ε fn(par)` of a scalar function of `(μ, ε)`. -/
def partialEps (fn : Params → ℝ) (par : Params) : ℝ := fderiv ℝ fn par (0, 1)

/-- Complexified characteristic polynomial of `DP_{μ, ε}(u_*(μ, ε))`. -/
def spectrumPoly (K : Input → Sect) (branch : Params → Sect) (par : Params) : ℂ[X] :=
  (jacobian K branch par).charpoly.map Complex.ofRealHom

/-- Factorization `poly(λ) = (λ - weak) (λ - left) (λ - right)` over `ℂ`. -/
def split (poly : ℂ[X]) (weak left right : ℂ) : Prop :=
  poly = (Polynomial.X - Polynomial.C weak) * (Polynomial.X - Polynomial.C left) *
    (Polynomial.X - Polynomial.C right)

/-- Presence of a nonreal root on the unit circle (hence a conjugate unit pair). -/
def unitPair (poly : ℂ[X]) : Prop :=
  ∃ val : ℂ, 0 < val.im ∧ ‖val‖ = 1 ∧ poly.IsRoot val

/-- Embedding of `Sect = ℝ³` into `SectC = ℂ³`. -/
def ofRealSect (v : Sect) : SectC := (v.1, v.2.1, v.2.2)
/-- Componentwise complex conjugation on `SectC`. -/
def conjSect (v : SectC) : SectC := (conj v.1, conj v.2.1, conj v.2.2)
/-- Real part of a vector in `SectC`. -/
def reSect (v : SectC) : Sect := (v.1.re, v.2.1.re, v.2.2.re)
/-- Imaginary part of a vector in `SectC`. -/
def imSect (v : SectC) : Sect := (v.1.im, v.2.1.im, v.2.2.im)

/-- Second Fréchet derivative `D² fn`. -/
def second {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (fn : E → V) := fderiv ℝ (fderiv ℝ fn)

/-- Third Fréchet derivative `D³ fn`. -/
def thirdDiff {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (fn : E → V) := fderiv ℝ (second fn)

/-- `ℂ`-linear extension of a real linear map `Sect →L[ℝ] Sect`. -/
def ext1 (A : Sect →L[ℝ] Sect) (v : SectC) : SectC :=
  ofRealSect (A (reSect v)) + Complex.I • ofRealSect (A (imSect v))

/-- `ℂ`-bilinear extension of a real bilinear map on `Sect`. -/
def ext2 (B : Sect →L[ℝ] Sect →L[ℝ] Sect) (u v : SectC) : SectC :=
  (ofRealSect (B (reSect u) (reSect v)) - ofRealSect (B (imSect u) (imSect v))) +
  Complex.I • (ofRealSect (B (reSect u) (imSect v)) + ofRealSect (B (imSect u) (reSect v)))

/-- `ℂ`-trilinear extension of a real trilinear map on `Sect`. -/
def ext3 (C : Sect →L[ℝ] Sect →L[ℝ] Sect →L[ℝ] Sect) (u v w : SectC) : SectC :=
  (ofRealSect (C (reSect u) (reSect v) (reSect w))
    - ofRealSect (C (reSect u) (imSect v) (imSect w))
    - ofRealSect (C (imSect u) (reSect v) (imSect w))
    - ofRealSect (C (imSect u) (imSect v) (reSect w))) +
  Complex.I • (ofRealSect (C (reSect u) (reSect v) (imSect w))
    + ofRealSect (C (reSect u) (imSect v) (reSect w))
    + ofRealSect (C (imSect u) (reSect v) (reSect w))
    - ofRealSect (C (imSect u) (imSect v) (imSect w)))

/-- Normalized eigenpair and homological solutions defining `ℓ(ε)` with `q.1 = 1`, `dual q = 1`. -/
structure CriticalEigData (F : Sect → Sect) (u₀ : Sect) (lam : ℂ) where
  q : SectC
  dual : SectC →ₗ[ℂ] ℂ
  h11 : SectC
  h20 : SectC
  eigR : ext1 (fderiv ℝ F u₀) q = lam • q
  norm1 : q.1 = 1
  dual_eig : ∀ v : SectC, dual (ext1 (fderiv ℝ F u₀) v) = lam * dual v
  dual_norm : dual q = 1
  eq_h11 : h11 - ext1 (fderiv ℝ F u₀) h11 = ext2 (second F u₀) q (conjSect q)
  eq_h20 : lam ^ 2 • h20 - ext1 (fderiv ℝ F u₀) h20 = ext2 (second F u₀) q q

/-- First Lyapunov coefficient `Re(λ̄ c₃)` (Kuznetsov formula) for `q.1 = 1`, `dual q = 1`. -/
def firstLyapunovVal (F : Sect → Sect) (u₀ : Sect) (lam : ℂ) (ed : CriticalEigData F u₀ lam) : ℝ :=
  ((1 / 2 : ℂ) * conj lam * ed.dual
    (ext3 (thirdDiff F u₀) ed.q ed.q (conjSect ed.q) +
     (2 : ℂ) • ext2 (second F u₀) ed.q ed.h11 +
     ext2 (second F u₀) (conjSect ed.q) ed.h20)).re

/-- Doubly `2π`-periodic `Cᵏ` immersion `ℝ × ℝ → State` injective modulo `(2π ℤ)²`. -/
structure EmbeddedTorusParam (k : ℕ∞ω) (F : ℝ × ℝ → State) : Prop where
  contDiff : ContDiff ℝ k F
  per₁ : ∀ θ s, F (θ + 2 * Real.pi, s) = F (θ, s)
  per₂ : ∀ θ s, F (θ, s + 2 * Real.pi) = F (θ, s)
  injMod : ∀ p₁ p₂ : ℝ × ℝ, F p₁ = F p₂ →
    ∃ m n : ℤ, p₁.1 - p₂.1 = (m : ℝ) * (2 * Real.pi) ∧
      p₁.2 - p₂.2 = (n : ℝ) * (2 * Real.pi)
  immersion : ∀ p : ℝ × ℝ, Function.Injective (fderiv ℝ F p)

/-- Image of an embedded `Cᵏ` two-torus in `State`. -/
def IsEmbeddedTorus (k : ℕ∞ω) (T : Set State) : Prop :=
  ∃ F : ℝ × ℝ → State, EmbeddedTorusParam k F ∧ range F = T

/-- Intersection of a state set with the section ball `{u : ‖u‖ ≤ rad}`. -/
def traceSet (chart : Chart) (par : Params) (rad : ℝ) (points : Set State) : Set Sect :=
  Metric.closedBall 0 rad ∩ (fun pt => chart.embed (par.1, pt)) ⁻¹' points

/-- Bifurcation wedge (2.14): `0 < ε < ε₀`, `0 < |μ - μ_*(ε)| < c₀ ε`, `ρ L (μ - μ_*(ε)) < 0`. -/
def InWedge (crit : ℝ → ℝ) (cf : Coeff) (ε₀ c₀ : ℝ) (par : Params) : Prop :=
  0 < par.2 ∧ par.2 < ε₀ ∧ 0 < |par.1 - crit par.2| ∧
  |par.1 - crit par.2| < c₀ * par.2 ∧ cf.rho * cf.cubic * (par.1 - crit par.2) < 0

/-- Scaled section counting box (2.15): `|x - x_*| < r₀ √ε`, `|(y - y_*, z - z_*)| < r₀ ε`. -/
def CountBox (branch : Params → Sect) (r₀ : ℝ) (par : Params) : Set Sect :=
  {q : Sect | |(q - branch par).1| < r₀ * Real.sqrt par.2 ∧
    ‖(q - branch par).2‖ < r₀ * par.2}

/-- One-return 4D variational normal hyperbolicity of the suspended two-torus at a fixed wedge
parameter: a continuous `2π`-periodic invariant splitting `ℝ⁴ = N(θ) ⊕ T(θ)` in an adapted frame
along `chart.embed (par.1, γ θ)` into a 2D normal bundle `N` and the 2D torus tangent bundle `T`
(spanned by `∂_θ (chart.embed (par.1, γ θ))` and `s_f • sys.speed`), transported over each full
return duration `τ(θ) ∈ [τLo, τHi]` (`0 < τLo`), with two-sided tangent bounds
`(1 - ν / 4) ‖w‖ ≤ ‖B θ w‖ ≤ (1 + ν / 4) ‖w‖` strictly dominated by normal contraction
`≤ 1 - ν / 2` (`stableDim` directions) and normal expansion `≥ 1 + ν / 2`
(`2 - stableDim` directions). Together with compactness of the torus and uniform return-time
bounds, this implies full-time dominated normal hyperbolicity for each fixed wedge parameter. -/
def TorusNormalHyperbolicity {sys : System} {cyc : Cycle sys} (chart : Chart)
    (ret : LocalReturn cyc chart) (par : Params) (γ : ℝ → Sect) (Θ : ℝ → ℝ)
    (stableDim : ℕ) : Prop :=
  ∃ (N : ℝ → Normal →L[ℝ] State) (A B : ℝ → Normal →L[ℝ] Normal) (s_f ν τLo τHi : ℝ),
    0 < s_f ∧ 0 < ν ∧ ν < 1 / 2 ∧ 0 < τLo ∧
    (∀ θ, τLo ≤ ret.duration (par, γ θ) ∧ ret.duration (par, γ θ) ≤ τHi) ∧
    Continuous N ∧ (∀ θ, N (θ + 2 * Real.pi) = N θ) ∧
    Continuous A ∧ (∀ θ, A (θ + 2 * Real.pi) = A θ) ∧
    Continuous B ∧ (∀ θ, B (θ + 2 * Real.pi) = B θ) ∧
    (let T_frame : ℝ → Normal → State := fun θ w =>
       w.1 • fderiv ℝ (fun q => chart.embed (par.1, q)) (γ θ) (deriv γ θ) +
       (w.2 * s_f) • sys.speed (par, chart.embed (par.1, γ θ))
     (∀ (θ : ℝ) (v w : Normal), N θ v + T_frame θ w = 0 → v = 0 ∧ w = 0) ∧
     (∀ θ w, ∃ V : ℝ → State,
       V 0 = T_frame θ w ∧
       (∀ t ∈ Icc 0 (ret.duration (par, γ θ)),
         HasDerivAt V (fderiv ℝ (fun st => sys.speed (par, st)) (ret.path (par, γ θ) t) (V t)) t) ∧
       V (ret.duration (par, γ θ)) = T_frame (Θ θ) (B θ w)) ∧
     (∀ θ v, ∃ V : ℝ → State,
       V 0 = N θ v ∧
       (∀ t ∈ Icc 0 (ret.duration (par, γ θ)),
         HasDerivAt V (fderiv ℝ (fun st => sys.speed (par, st)) (ret.path (par, γ θ) t) (V t)) t) ∧
       V (ret.duration (par, γ θ)) = N (Θ θ) (A θ v))) ∧
    (∀ θ w, (1 - ν / 4) * ‖w‖ ≤ ‖B θ w‖ ∧ ‖B θ w‖ ≤ (1 + ν / 4) * ‖w‖) ∧
    (stableDim = 2 → ∀ θ v, ‖A θ v‖ ≤ (1 - ν / 2) * ‖v‖) ∧
    (stableDim = 0 → ∀ θ v, (1 + ν / 2) * ‖v‖ ≤ ‖A θ v‖) ∧
    (stableDim = 1 →
      ∃ (vs vu : ℝ → Normal),
        Continuous vs ∧ Continuous vu ∧
        (∀ θ, vs (θ + 2 * Real.pi) = vs θ) ∧
        (∀ θ, vu (θ + 2 * Real.pi) = vu θ) ∧
        (∀ θ, 3 / 4 ≤ |(vs θ).1 * (vu θ).2 - (vs θ).2 * (vu θ).1|) ∧
        (∀ θ, ∃ μ : ℝ, |μ| ≤ 1 - ν / 2 ∧ A θ (vs θ) = μ • vs (Θ θ)) ∧
        (∀ θ, ∃ μ : ℝ, 1 + ν / 2 ≤ μ ∧ A θ (vu θ) = μ • vu (Θ θ)))

/-- Branch, uniqueness, ordinary-branch asymptotics (2.7), fast divergence identity of eq. (2.2)
on the cycle sheet, and smoothness of `S` (2.10). -/
def BranchConclusion {sys : System} (cyc : Cycle sys) (chart : Chart) (raw : Raw)
    (m : Sect → ℝ) (cf : Coeff) (ret : LocalReturn cyc chart) (branch : Params → Sect) : Prop :=
  (∀ᶠ args in 𝓝 (0 : Sect),
    let st := surface m args
    args.1 = Real.log (1 + raw.dr (raw.point chart (sheet m args))) ∧
    args.1 = ∫ t in (0 : ℝ)..ret.duration st,
      fastDiv sys args.2.2 (chart.embed (sheet m args)).2 (ret.path st t).1) ∧
  branch 0 = 0 ∧ SmoothNear branch 0 ∧
  (∀ᶠ pair in 𝓝 (0 : Input), 0 < pair.1.2 →
    (step ret.K pair.1 pair.2 = pair.2 ↔ branch pair.1 = pair.2)) ∧
  (∀ᶠ par in 𝓝 (0 : Params), step ret.K par (branch par) = branch par) ∧
  (∀ᶠ par in 𝓝 (0 : Params), PeriodicAt sys par (chart.embed (par.1, branch par))
    (ret.duration (par, branch par)) (ret.support (par, branch par))) ∧
  ((fun μ => (branch (μ, 0)).1 - cf.rho * μ) =O[𝓝 (0 : ℝ)] fun μ => μ ^ 2) ∧
  ((fun μ => (branch (μ, 0)).2.2 - (-cf.q / cf.β) * μ) =O[𝓝 (0 : ℝ)] fun μ => μ ^ 2) ∧
  SmoothNear (detLog ret.K branch) 0

/-- Real-sign (`a < 0`) part of Theorem 2.2: three real multipliers and unique compact invariant set. -/
def RealSignConclusion {sys : System} {chart : Chart} (cyc : Cycle sys)
    (ret : LocalReturn cyc chart) (branch : Params → Sect) : Prop :=
  ∃ region : Set State, Tube cyc region ∧
    ∀ᶠ par in 𝓝 (0 : Params), 0 < par.2 →
      (∃ r₁ r₂ r₃ : ℝ, split (spectrumPoly ret.K branch par) r₁ r₂ r₃) ∧
      (∀ points : Set State,
        (points ⊆ region ∧ IsCompact points ∧ points.Nonempty ∧ Invariant sys par points) ↔
          points = ret.support (par, branch par))

/-- Nondegenerate oscillatory (`a > 0`, `L ≠ 0`) torus existence (2.14) with one-return 4D
variational dominated normal hyperbolicity and exact local `C¹` torus count (2.15). Note: extra
geometric regularity of the circle parametrization `γ`, `Θ` and local section-ball validity
(`WedgeCircleData`, `WedgeTorusData`) are established internally in `Solution` without adding
public fields here. -/
def NondegenerateToriConclusion {sys : System} (cyc : Cycle sys) (chart : Chart) (cf : Coeff)
    (ret : LocalReturn cyc chart) (branch : Params → Sect) (crit : ℝ → ℝ) : Prop :=
  ∃ (region : Set State) (rad ε₀ c₀ r₀ C_sh : ℝ) (torusParam : Params → ℝ × ℝ → State)
    (torus : Params → Set State) (γ : Params → ℝ → Sect) (Θ : Params → ℝ → ℝ),
    Tube cyc region ∧ 0 < rad ∧ 0 < ε₀ ∧ 0 < c₀ ∧ 0 < r₀ ∧ 0 < C_sh ∧
    (∀ par, torus par = range (torusParam par)) ∧
    (∀ par, InWedge crit cf ε₀ c₀ par →
      EmbeddedTorusParam 2 (torusParam par) ∧ Invariant sys par (torus par) ∧
      torus par ⊆ region ∧ ContDiff ℝ 2 (γ par) ∧
      (∀ θ, γ par (θ + 2 * Real.pi) = γ par θ ∧
        step ret.K par (γ par θ) = γ par (Θ par θ)) ∧
      traceSet chart par rad (torus par) = range (γ par) ∧
      (∀ q ∈ traceSet chart par rad (torus par),
        |(q - branch par).1| ≤ C_sh * Real.sqrt |par.1 - crit par.2| ∧
        ‖(q - branch par).2‖ ≤ C_sh * Real.sqrt par.2 * Real.sqrt |par.1 - crit par.2|) ∧
      TorusNormalHyperbolicity chart ret par (γ par) (Θ par)
        ((if cf.cubic < 0 then 1 else 0) + (if cf.β < 0 then 1 else 0)) ∧
      traceSet chart par rad (torus par) ⊆ CountBox branch r₀ par ∧
      (∀ T : Set State, IsEmbeddedTorus 1 T → Invariant sys par T → T ⊆ region →
        traceSet chart par rad T ⊆ CountBox branch r₀ par → T = torus par)) ∧
    (∀ ε η : ℝ, 0 < ε → ε < ε₀ → 0 < η →
      ∃ μ : ℝ, InWedge crit cf ε₀ c₀ (μ, ε) ∧ |μ - crit ε| < η ∧
        ∃ state ∈ torus (μ, ε), ∃ T > 0, ∃ sup : Set State,
          sup ⊆ torus (μ, ε) ∧ PeriodicAt sys (μ, ε) state T sup) ∧
    (∀ ε η : ℝ, 0 < ε → ε < ε₀ → 0 < η →
      ∃ μ : ℝ, InWedge crit cf ε₀ c₀ (μ, ε) ∧ |μ - crit ε| < η ∧
        ∀ state ∈ torus (μ, ε), ∀ orb : ℝ → State,
          SolutionOf sys (μ, ε) orb → orb 0 = state → torus (μ, ε) ⊆ closure (range orb)) ∧
    (∀ par, 0 < par.2 → par.2 < ε₀ → |par.1 - crit par.2| < c₀ * par.2 →
      0 ≤ cf.rho * cf.cubic * (par.1 - crit par.2) →
      ∀ T : Set State, IsEmbeddedTorus 1 T → Invariant sys par T → T ⊆ region →
        traceSet chart par rad T ⊆ CountBox branch r₀ par → False)

/-- Oscillatory (`a > 0`) part of Theorem 2.2: (2.11)–(2.13), and for `L ≠ 0`, (2.14)–(2.15). -/
def OscillatoryConclusion {sys : System} (cyc : Cycle sys) (chart : Chart) (cf : Coeff)
    (ret : LocalReturn cyc chart) (branch : Params → Sect) : Prop :=
  ∃ (rate : Params → ℝ) (crit : ℝ → ℝ) (lam : Params → ℂ) (ℓ : ℝ → ℝ),
    SmoothNear rate 0 ∧
    (∀ᶠ par in 𝓝 (0 : Params),
      (spectrumPoly ret.K branch par).IsRoot ((1 + par.2 * rate par : ℝ) : ℂ)) ∧
    (∀ other : Params → ℂ, ContinuousAt other 0 → ∀ᶠ par in 𝓝 (0 : Params), par.2 ≠ 0 →
      (spectrumPoly ret.K branch par).IsRoot (1 + (par.2 : ℂ) * other par) →
        other par = (rate par : ℂ)) ∧
    SmoothNear crit 0 ∧ crit 0 = 0 ∧
    (∀ᶠ par in 𝓝 (0 : Params), 0 < par.2 →
      (unitPair (spectrumPoly ret.K branch par) ↔ crit par.2 = par.1)) ∧
    ((fun eps => crit eps - (cf.β - partialEps (detLog ret.K branch) 0) / cf.rho * eps)
      =O[𝓝 (0 : ℝ)] fun eps => eps ^ 2) ∧
    (∃ cost : ℝ, 0 < cost ∧ ∀ᶠ eps in 𝓝 (0 : ℝ), ∀ phase ∈ Icc (0 : ℝ) 1,
      let sel := ((crit eps, eps), branch (crit eps, eps))
      dist (ret.path sel (phase * ret.duration sel)) (cyc.ref (phase * cyc.period)) ≤
        cost * |eps|) ∧
    ((fun eps => ret.duration ((crit eps, eps), branch (crit eps, eps)) - cyc.period)
      =O[𝓝 (0 : ℝ)] fun eps => eps) ∧
    (∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ᶠ μ in 𝓝 (crit eps),
      0 < (lam (μ, eps)).im ∧
      split (spectrumPoly ret.K branch (μ, eps))
        ((1 + eps * rate (μ, eps) : ℝ) : ℂ) (lam (μ, eps)) (conj (lam (μ, eps)))) ∧
    (∀ᶠ eps in 𝓝 (0 : ℝ), 0 < eps →
      let par := (crit eps, eps)
      let val := lam par
      let lam3 : ℂ := ((1 + eps * rate par : ℝ) : ℂ)
      0 < val.im ∧ ‖val‖ = 1 ∧ val ≠ conj val ∧ val ≠ lam3 ∧ conj val ≠ lam3 ∧
        split (spectrumPoly ret.K branch par) lam3 val (conj val)) ∧
    ((fun eps => (lam (crit eps, eps)).arg - Real.sqrt (cf.a * eps))
      =O[𝓝[>] (0 : ℝ)] fun eps => eps ^ (3 / 2 : ℝ)) ∧
    ((fun eps => (1 + eps * rate (crit eps, eps)) - (1 + cf.β * eps))
      =O[𝓝 (0 : ℝ)] fun eps => eps ^ 2) ∧
    (∀ᶠ eps in 𝓝[>] (0 : ℝ), ∃ slope : ℝ, slope ≠ 0 ∧
      HasDerivAt (fun μ => Real.log ‖lam (μ, eps)‖) slope (crit eps)) ∧
    ((fun eps => deriv (fun μ => Real.log ‖lam (μ, eps)‖) (crit eps) - cf.rho / 2)
      =O[𝓝[>] (0 : ℝ)] fun eps => eps) ∧
    (∀ᶠ eps in 𝓝[>] (0 : ℝ),
      let par := (crit eps, eps)
      Nonempty (CriticalEigData (step ret.K par) (branch par) (lam par)) ∧
      ∀ ed : CriticalEigData (step ret.K par) (branch par) (lam par),
        firstLyapunovVal (step ret.K par) (branch par) (lam par) ed = ℓ eps) ∧
    ((fun eps => ℓ eps - cf.cubic) =O[𝓝[>] (0 : ℝ)] fun eps => eps) ∧
    (cf.cubic ≠ 0 → NondegenerateToriConclusion cyc chart cf ret branch crit)

end ToralFSN.Palomar
