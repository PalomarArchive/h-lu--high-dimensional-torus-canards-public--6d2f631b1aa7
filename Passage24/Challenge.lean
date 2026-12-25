module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Strong passage at a simple fold, Theorem 2.4 of Haibo Lu
Section 2 of paper.tex. The hypotheses use the full section derivative.
An adapted centre slice and the two slow sheets are outputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace Passage24

/-- Coordinates (x,z) on the layer. -/
abbrev Plane := ℝ × ℝ
/-- Coordinates (x,y,z) in a centre slice. -/
abbrev Three := ℝ × ℝ × ℝ
/-- Projection along the graph direction. -/
def base (q : Three) : Plane := (q.1,q.2.2)
/-- The layer surface y = -x²/2. -/
def layer (p : Plane) : Three := (p.1,-p.1^2 / 2,p.2)
/-- The normal displacement from the layer. -/
def ζ (q : Three) : ℝ := q.2.1 + q.1^2 / 2

/-- Local flow in a positive phase tube. The physical phase is the
first coordinate modulo one. A turn changes transverse coordinates by
the involution seam, which can be the identity. P is read at phase zero. -/
structure Tube (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  seam : E →L[ℝ] E
  region : Set E
  field : ℝ × E → ℝ × E
  P : E → E

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A genuine positive first return, parameterized in physical time.
One increasing turn excludes all earlier visits to the section. -/
def flight (T : Tube E) (x : E) (time : ℝ) (γ : ℝ → ℝ × E) : Prop :=
  0 < time ∧ γ 0 = (0,x) ∧ γ time = (1,T.seam (T.P x)) ∧
  ∀ t ∈ Icc 0 time, (γ t).2 ∈ T.region ∧ 0 < (T.field (γ t)).1 ∧
    HasDerivAt γ (T.field (γ t)) t

/-- A fixed local chart, its continuation to a collar, and the return in it. -/
structure Slice (E : Type) where
  box : Set Three
  collar : Set Three
  embed : ℝ → Three → E
  step : ℝ → Three → Three

/-- The chart is an immersion with no repeated points. Its restriction to
the smaller box intertwines the slice dynamics and the physical first hit. -/
def exactSlice (T : Tube E) (s : Slice E) (ε : ℝ) : Prop :=
  (∃ r : ℝ, 0 < r ∧ s.box = Metric.ball 0 r) ∧ IsOpen s.collar ∧ s.box ⊆ s.collar ∧
  Topology.IsEmbedding (fun q : s.collar => s.embed ε q) ∧
  (∀ q ∈ s.collar, s.embed ε q ∈ T.region ∧ ContDiffAt ℝ 1 (s.embed ε) q ∧
    Function.Injective (fderiv ℝ (s.embed ε) q)) ∧
  ∀ q ∈ s.box, ContDiffAt ℝ 1 (s.step ε) q ∧ s.step ε q ∈ s.collar ∧
    T.P (s.embed ε q) = s.embed ε (s.step ε q) ∧ ∃ t γ, flight T (s.embed ε q) t γ

/-- Two fixed relatively compact regular patches in the layer coordinates. -/
structure Patches where
  left : Set Plane
  right : Set Plane

/-- The patches are separated from the fold and lie inside the chart. -/
def regular (s : Slice E) (p : Patches) : Prop :=
  IsOpen p.left ∧ IsOpen p.right ∧ IsCompact (closure p.left) ∧ IsCompact (closure p.right) ∧
  (∀ u ∈ closure p.left, u.1 < 0 ∧ layer u ∈ s.box) ∧
  (∀ u ∈ closure p.right, 0 < u.1 ∧ layer u ∈ s.box)

/-- A sheet is specified by its height on a regular patch and an open
region in which the exact continuation is followed up to the chosen cuts. -/
structure Wing where
  height : Plane → ℝ
  window : Set Three

/-- The height is measured from the layer, not from y = 0. -/
def graph (W : Wing) (u : Plane) : Three :=
  (u.1, -u.1^2 / 2 + W.height u, u.2)

/-- Definition 2.3. A C¹ graph, O(ε) in value and differential, locally
invariant on overlaps. C is chosen before ε. -/
def sheet (s : Slice E) (ε C : ℝ) (D : Set Plane) (W : Wing) : Prop :=
  IsOpen W.window ∧ W.window ⊆ s.box ∧
  (∀ u ∈ D, graph W u ∈ W.window ∧ ContDiffAt ℝ 1 W.height u ∧
    |W.height u| ≤ C*ε ∧ ‖fderiv ℝ W.height u‖ ≤ C*ε) ∧
  ∀ q ∈ s.box, base q ∈ D → base (s.step ε q) ∈ D →
    (q = graph W (base q) ↔ s.step ε q = graph W (base (s.step ε q)))

/-- All finite strings of exact returns in the local window, including length zero. -/
def reaches (s : Slice E) (ε : ℝ) (W : Wing) (a b : Three) : Prop :=
  ∃ (n : ℕ) (u : ℕ → Three), u 0 = a ∧ u n = b ∧
    (∀ j ≤ n, u j ∈ W.window) ∧ ∀ j < n, s.step ε (u j) = u (j+1)

/-- Forward continuation of the left sheet. -/
def incoming (s : Slice E) (ε : ℝ) (p : Patches) (L : Wing) : Set Three :=
  {q | ∃ u ∈ p.left, reaches s ε L (graph L u) q}

/-- Backward continuation of the right sheet. -/
def outgoing (s : Slice E) (ε : ℝ) (p : Patches) (R : Wing) : Set Three :=
  {q | ∃ u ∈ p.right, reaches s ε R q (graph R u)}

/-- A lift of the annulus, labelled by entry circle and fractional flight time. -/
structure Strip (E : Type) where
  path : Plane → ℝ × E
  duration : ℝ → ℝ

/-- Physical equality in the phase tube. -/
def samePoint (T : Tube E) (a b : ℝ × E) : Prop :=
  ∃ m : ℤ, b.1 = a.1 + m ∧ b.2 = if m % 2 = 0 then a.2 else T.seam a.2

/-- Parameter strip of the cylinder before identifying entry labels modulo one. -/
def band : Set Plane := {p | p.2 ∈ Icc 0 1}

/-- An embedded C¹ annulus swept by actual orbits. The second tangent is
a positive multiple of the field, so immersion includes transversality
of both boundary circles. -/
def annulus (T : Tube E) (A : Strip E) : Prop :=
  (∀ q ∈ band, ContDiffAt ℝ 1 A.path q ∧ Function.Injective (fderiv ℝ A.path q) ∧
    (A.path q).2 ∈ T.region ∧ 0 < (T.field (A.path q)).1 ∧ 0 < A.duration q.1 ∧
    HasDerivAt (fun t => A.path (q.1,t)) (A.duration q.1 • T.field (A.path q)) q.2) ∧
  ∀ a ∈ band, ∀ b ∈ band, samePoint T (A.path a) (A.path b) ↔
    (∃ m : ℤ, b.1 = a.1 + m) ∧ a.2 = b.2

/-- A section hit of the specified orbit. -/
def hit (A : Strip E) (a t : ℝ) : Prop := ∃ m : ℤ, (A.path (a,t)).1 = m

/-- A full subsegment between hits in a regular patch with physical slow
time at least δ. Every intervening hit belongs to the very same graph. -/
def follows (T : Tube E) (s : Slice E) (ε δ : ℝ) (A : Strip E) (a b c : ℝ)
    (D : Set Plane) (W : Wing) : Prop :=
  hit A a b ∧ hit A a c ∧ δ ≤ ε * A.duration a * (c-b) ∧
  ∀ t ∈ Icc b c, hit A a t → ∃ u ∈ D, samePoint T (0,s.embed ε (graph W u)) (A.path (a,t))

/-- Definition 2.3 including suspension. Every section hit belongs to
both exact continuations. Each trajectory spends positive slow time
on the left and then on the right. -/
def passage (T : Tube E) (s : Slice E) (ε C δ : ℝ) (p : Patches)
    (L R : Wing) (A : Strip E) : Prop :=
  sheet s ε C p.left L ∧ sheet s ε C p.right R ∧ annulus T A ∧
  ∀ a, (∀ t ∈ Icc 0 1, hit A a t →
    ∃ q ∈ incoming s ε p L ∩ outgoing s ε p R, samePoint T (0,s.embed ε q) (A.path (a,t))) ∧
    ∃ b c d e : ℝ, 0 ≤ b ∧ b < c ∧ c < d ∧ d < e ∧ e ≤ 1 ∧
      follows T s ε δ A a b c p.left L ∧ follows T s ε δ A a d e p.right R

/-- Spectral data on a chart of layer fixed points, centred at a folded
zero. The two coordinates here need not yet be the adapted ones. -/
structure Data (Λ E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  tube : Λ → ℝ → Tube E
  surface : Λ → Plane → E
  ν : Λ → Plane → ℝ
  proj : Λ → Plane → E →L[ℝ] E
  drift : Λ → Plane → Plane

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ E]
  (d : Data Λ E)

/-- The ambient linearization L, before passage to the quotient. -/
def lin (μ : Λ) (u : Plane) : E →L[ℝ] E :=
  fderiv ℝ (d.tube μ 0).P (d.surface μ u)

/-- First variation of the physical return in ε at fixed section point. -/
def variation (μ : Λ) (u : Plane) : E :=
  derivWithin (fun ε => (d.tube μ ε).P (d.surface μ u)) (Ici 0) 0

/-- Exclude the entire complex unit circle on the complementary space.
The two vector equations express L(a+ib) = (x+iy)(a+ib). -/
def hyperbolic (L proj : E →L[ℝ] E) : Prop :=
  ∀ (x y : ℝ) (a b : E), x^2 + y^2 = 1 → proj a = 0 → proj b = 0 →
    L a = x • a - y • b → L b = y • a + x • b → a = 0 ∧ b = 0

/-- The rank-three spectral projection has the two tangent directions
and one more direction, with quotient multiplier ν. This also fixes the
pullback of (2.4), including on the fold. -/
def spectral (μ : Λ) (u : Plane) : Prop :=
  let D := fderiv ℝ (d.surface μ) u
  let L := lin d μ u
  let proj := d.proj μ u
  let ν := d.ν μ u
  let w := proj (variation d μ u)
  Function.Injective D ∧ 0 < ν ∧ (∀ v, L (D v) = D v) ∧
  (∀ z, proj (proj z) = proj z ∧ proj (L z) = L (proj z)) ∧ hyperbolic L proj ∧
  (∃ z, z ∉ Set.range D ∧ L z - ν • z ∈ Set.range D ∧
    ∀ y, proj y = y ↔ ∃ (p : Plane) (a : ℝ), y = D p + a • z) ∧
  D (d.drift μ u) = L w - ν • w

/-- The local autonomous family in a positive phase tube, including the
one-sided parameter convention. No standard slow-fast form is assumed. -/
def flowData (μ : Λ) : Prop :=
  let Ω := {w : Λ × ℝ × E | w.2.2 ∈ (d.tube w.1 w.2.1).region}
  IsOpen Ω ∧
  (∀ z, (d.tube μ 0).seam ((d.tube μ 0).seam z) = z) ∧
  (∀ ε, (d.tube μ ε).seam = (d.tube μ 0).seam) ∧
  (∀ᶠ w in 𝓝[ {w : Λ × ℝ × E | 0 ≤ w.2.1} ] (μ,0,d.surface μ 0),
    w ∈ Ω ∧ ContDiffWithinAt ℝ ∞
      (fun p : Λ × ℝ × E => (d.tube p.1 p.2.1).P p.2.2)
      {p | 0 ≤ p.2.1} w ∧ ∃ t γ, flight (d.tube w.1 w.2.1) w.2.2 t γ) ∧
  ∀ w ∈ Ω, 0 ≤ w.2.1 → ∀ θ : ℝ,
    let T := d.tube w.1 w.2.1
    let Y := T.field (θ,w.2.2)
    T.seam w.2.2 ∈ T.region ∧ T.field (θ+1,T.seam w.2.2) = (Y.1,T.seam Y.2) ∧ 0 < Y.1 ∧
    ContDiffWithinAt ℝ ∞ (fun p : Λ × ℝ × ℝ × E => (d.tube p.1 p.2.1).field p.2.2)
      {p | 0 ≤ p.2.1} (w.1,w.2.1,θ,w.2.2)

/-- A smooth two-dimensional layer fixed surface and its spectral data.
The positive return at its origin has finite least period by the phase lift. -/
def layerFamily (μ : Λ) : Prop :=
  flowData d μ ∧
  ∀ᶠ p in 𝓝 (μ,(0 : Plane)),
    ContDiffAt ℝ ∞ (Function.uncurry d.surface) p ∧
    ContDiffAt ℝ ∞ (Function.uncurry d.ν) p ∧
    ContDiffAt ℝ ∞ (Function.uncurry d.proj) p ∧
    ContDiffAt ℝ ∞ (Function.uncurry d.drift) p ∧
    (d.tube p.1 0).P (d.surface p.1 p.2) = d.surface p.1 p.2 ∧ spectral d p.1 p.2

/-- Differential of the logarithm of the critical multiplier on the surface. -/
def dx (μ : Λ) : Plane →L[ℝ] ℝ := fderiv ℝ (fun u => Real.log (d.ν μ u)) 0

/-- Definition 2.1, including dx nonzero on im(L-I) ∩ T𝒞. -/
def simpleFold (μ : Λ) : Prop :=
  let D := fderiv ℝ (d.surface μ) 0
  let L := lin d μ 0
  layerFamily d μ ∧ d.ν μ 0 = 1 ∧ (∀ y, L y = y ↔ y ∈ Set.range D) ∧
  ∃ p z, L z - z = D p ∧ dx d μ p ≠ 0

/-- Jacobian on the cycle surface at the folded zero. -/
def J (μ : Λ) : Plane →L[ℝ] Plane := fderiv ℝ (d.drift μ) 0
/-- Trace in (2.5). -/
def tr (μ : Λ) : ℝ := (J d μ (1,0)).1 + (J d μ (0,1)).2
/-- Determinant in (2.5). -/
def det (μ : Λ) : ℝ :=
  (J d μ (1,0)).1 * (J d μ (0,1)).2 - (J d μ (0,1)).1 * (J d μ (1,0)).2

/-- Gc = 0 and e ≠ 0 intrinsically, followed by the two real roots
in their prescribed order. There is no nonzero condition on l or B. -/
def strong (μ : Λ) (k l : ℝ) : Prop :=
  simpleFold d μ ∧ d.drift μ 0 = 0 ∧
  (∃ p, dx d μ p = 0 ∧ J d μ p ≠ 0) ∧
  k+l = -tr d μ ∧ k*l = det d μ ∧ 0 < k ∧ l < k

/-- The actual coefficients in (2.6). The first triple is independent
of ε. The second triple is (f,G,H). The change of surface coordinates is χ. -/
structure Adapted (E : Type) where
  s : Slice E
  χ : Plane → Plane
  quadratic : Three → Three
  coeff : ℝ → Three → Three

/-- The removable value at the fold is one. -/
def b (x : ℝ) : ℝ := if x = 0 then 1 else (Real.exp x - 1) / x

/-- (f_c,G_c,H_c), restricted to ε = ζ = 0. -/
def values (a : Adapted E) (p : Plane) : Three := a.coeff 0 (layer p)
/-- Height offset on this parameter slice. -/
def offset (a : Adapted E) : ℝ := (values a 0).1
/-- The second component of slow drift at the folded zero. -/
def v (a : Adapted E) : ℝ := (values a 0).2.2
/-- Transverse derivative G_{c,z}. -/
def e (a : Adapted E) : ℝ := fderiv ℝ (fun p => (values a p).2.1) 0 (0,1)

/-- Lemma 2.2 coordinates along the fixed surface. The derivative of the
slice spans precisely the spectral cluster. The drift formula is (2.7). -/
def onLayer (μ : Λ) (a : Adapted E) : Prop :=
  a.χ 0 = 0 ∧
  ∀ u, layer u ∈ a.s.box →
    let w := a.χ u
    let G := (values a u).2.1
    let H := (values a u).2.2
    ContDiffAt ℝ 2 a.χ u ∧ Function.Bijective (fderiv ℝ a.χ u) ∧
    spectral d μ w ∧ a.s.embed 0 (layer u) = d.surface μ w ∧
    Real.log (d.ν μ w) = u.1 ∧
    Set.range (fderiv ℝ (a.s.embed 0) (layer u)) = Set.range (d.proj μ w) ∧
    d.drift μ w = fderiv ℝ a.χ u (b u.1 * G,-b u.1 * u.1 * H)

/-- A centre slice and its exact local return, with the expansion (2.6)
and the origin data (2.7). These are witnesses in the conclusion. -/
def adapted (μ : Λ) (a : Adapted E) (ε₀ : ℝ) : Prop :=
  onLayer d μ a ∧ (values a 0).2.1 = 0 ∧ e a ≠ 0 ∧
  tr d μ = fderiv ℝ (fun p => (values a p).2.1) 0 (1,0) ∧ det d μ = e a * v a ∧
  ∀ ε ∈ Ico 0 ε₀, exactSlice (d.tube μ ε) a.s ε ∧ ∀ q ∈ a.s.box,
    ContDiffAt ℝ 2 (Function.uncurry a.s.embed) (ε,q) ∧
    ContDiffAt ℝ 2 (Function.uncurry a.coeff) (ε,q) ∧ ContDiffAt ℝ 2 a.quadratic q ∧
    a.s.step ε q - q = (b q.1 * ζ q,0,0) + (ζ q)^2 • a.quadratic q + ε • a.coeff ε q

/-- Two genuine local surfaces with independent conormals in the same
three-dimensional slice. -/
def transverse (A B : Set Three) (q : Three) : Prop :=
  ∃ F : Three → Plane, ContDiffAt ℝ 1 F q ∧ Function.Surjective (fderiv ℝ F q) ∧
    ∀ᶠ x in 𝓝 q, (x ∈ A ↔ (F x).1 = 0) ∧ (x ∈ B ↔ (F x).2 = 0)

/-- The height M of (2.9). -/
def height (a : Adapted E) (ε : ℝ) (q : Three) : ℝ := ζ q / ε + offset a

/-- A neighbourhood about the limiting line in (z/h,M) at fixed r. -/
def nearLine (a : Adapted E) (k ε ρ r : ℝ) (q : Three) : Prop :=
  q.1 = Real.sqrt ε * r ∧ |q.2.2 / Real.sqrt ε - (v a / k)*r| < ρ ∧
    |height a ε q - k| < ρ

/-- The central intersection on the whole closed scale interval. In
particular uniqueness is tested against *every* common point nearby. -/
def central (a : Adapted E) (p : Patches) (L R : Wing) (k ε R₀ C ρ : ℝ)
    (curve : ℝ → Three) : Prop :=
  let A := incoming a.s ε p L
  let B := outgoing a.s ε p R
  |height a ε (curve 0) - k| ≤ C*ε ∧
  ∀ r : ℝ, |r| ≤ R₀ →
    let q := curve r
    ContDiffAt ℝ 1 curve r ∧ nearLine a k ε ρ r q ∧
    q ∈ A ∩ B ∧ transverse A B q ∧
    (∀ w ∈ A ∩ B, nearLine a k ε ρ r w → w = q) ∧
    |q.2.2 - (v a/k)*q.1| ≤ C*ε ∧ |height a ε q - k| ≤ C*Real.sqrt ε

/-- The curve and the suspension generate one another. Every central
point is a hit between the two regular portions of a passage, and every
generator of the strip has a hit on this curve. -/
def suspends (T : Tube E) (a : Adapted E) (p : Patches) (L R : Wing) (ε R₀ δ : ℝ)
    (curve : ℝ → Three) (A : Strip E) : Prop :=
  let crosses := fun (x r : ℝ) =>
    ∃ b c t u w : ℝ, 0 ≤ b ∧ b < c ∧ c < t ∧ t < u ∧ u < w ∧ w ≤ 1 ∧
      follows T a.s ε δ A x b c p.left L ∧ follows T a.s ε δ A x u w p.right R ∧
      hit A x t ∧ samePoint T (0,a.s.embed ε (curve r)) (A.path (x,t))
  (∀ r : ℝ, |r| ≤ R₀ → ∃ x, crosses x r) ∧
  (∀ x, ∃ r : ℝ, |r| ≤ R₀ ∧ crosses x r)

/-- Theorem 2.4. K is any smaller compact parameter patch on which the
folded zeros have been centred. A singleton gives the unparameterized
assertion. The two roots are real, including the permitted case l = v = 0.
The chart is fixed before the central radius. The patches are fixed before ε. -/
theorem theorem_2_4 (K : Set Λ) (k l : Λ → ℝ) (hc : IsCompact K)
    (h : ∀ μ ∈ K, strong d μ (k μ) (l μ)) :
    ∃ (a : Λ → Adapted E) (ε₁ : ℝ), 0 < ε₁ ∧ (∀ μ ∈ K, adapted d μ (a μ) ε₁) ∧
    ∀ R₀ : ℝ, 0 < R₀ →
      ∃ (ε₀ C δ ρ : ℝ), 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧ 0 < C ∧ 0 < δ ∧ 0 < ρ ∧
      ∀ μ ∈ K, ∃ p, regular (a μ).s p ∧
      ∀ ε ∈ Ioo 0 ε₀, ∃ L R A curve,
        passage (d.tube μ ε) (a μ).s ε C δ p L R A ∧
        central (a μ) p L R (k μ) ε R₀ C ρ curve ∧
        suspends (d.tube μ ε) (a μ) p L R ε R₀ δ curve A := by sorry

end Passage24
