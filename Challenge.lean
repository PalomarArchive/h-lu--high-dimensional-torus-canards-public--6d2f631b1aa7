module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Unified audit of the three frozen theorem statements; each body is unchanged. -/

/-!
# A common passage with different global fates
Theorem 1.1 of Haibo Lu, paper.tex 127–155, with the witness manifold
of Section 4. Both angular coordinates are lifted for differentiation.
Compactness and invariance are tested on the actual quotient manifold.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace Canard11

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

/-- Local transverse coordinates ((u,g),(y,z)) at a fast-phase hit. -/
abbrev Section := Plane × Plane
/-- Universal cover, with θ the first factor. -/
abbrev Lift := ℝ × Section
/-- The common manifold T² × ℝ³ of Section 4. -/
abbrev Space := UnitAddCircle × UnitAddCircle × ℝ × Plane
/-- The covering projection, reducing θ and u only. -/
def project (x : Lift) : Space :=
  ((x.1 : UnitAddCircle),(x.2.1.1 : UnitAddCircle),x.2.1.2,x.2.2)

/-- Unscaled fast components and slow drift, depending on ε and state. -/
abbrev Family := ℝ → Lift → Lift
/-- Physical vector field with three fast and two slow components. -/
def speed (F : Family) (ε : ℝ) (x : Lift) : Lift :=
  let w := F ε x
  (w.1,w.2.1,ε • w.2.2)

/-- Joint smoothness up to ε = 0 and descent through both periods. -/
def smooth (F : Family) (ε₀ : ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry F) {x | x.1 ∈ Ico 0 ε₀} ∧
  ∀ ε ∈ Ico 0 ε₀, ∀ x y, project x = project y → F ε x = F ε y

/-- Equality of all physical ε-jets at every point, including order zero. -/
def flat (F G : Family) : Prop :=
  ∀ (x : Lift) (j : ℕ),
    iteratedDerivWithin j (fun ε => speed F ε x) (Ici 0) 0 =
    iteratedDerivWithin j (fun ε => speed G ε x) (Ici 0) 0

/-- Lifted complete trajectory of an autonomous field. -/
def solution (X : Lift → Lift) (γ : ℝ → Lift) : Prop :=
  ∀ t, HasDerivAt γ (X (γ t)) t

/-- Two-sided invariance. Solutions for every initial lift are required
for all real time inside the physical set. -/
def invariant (X : Lift → Lift) (K : Set Space) : Prop :=
  ∀ x, project x ∈ K → ∃ γ, γ 0 = x ∧ solution X γ ∧ ∀ t, project (γ t) ∈ K

/-- A lifted C¹ immersion identifying exactly points congruent modulo
the two source periods. Compactness of the quotient gives embedding. -/
def embedding (ι : Plane → Lift) (K : Set Space) : Prop :=
  Set.range (project ∘ ι) = K ∧ ContDiff ℝ 1 ι ∧
  (∀ p, Function.Injective (fderiv ℝ ι p)) ∧
  ∀ p q, project (ι p) = project (ι q) ↔
    (∃ j : ℤ, q.1 = p.1 + j) ∧ (∃ j : ℤ, q.2 = p.2 + j)

/-- An embedded invariant two-torus, with no rotation-number restriction. -/
def torus (X : Lift → Lift) (K : Set Space) : Prop :=
  invariant X K ∧ ∃ ι, embedding ι K

/-- Continuous normal projections in the trivialization of the tangent
bundle induced by the covering. -/
abbrev Projection := Space → Lift →L[ℝ] Lift

/-- A direct sum modulo the tangent plane. Both normal summands are
nonzero for saddle type. For attraction the unstable summand vanishes. -/
def splitting (ι : Plane → Lift) (P Q : Projection) (saddle : Bool) : Prop :=
  ∀ p, let x := project (ι p)
    P x ≠ 0 ∧ (Q x ≠ 0 ↔ saddle = true) ∧
    ∀ w, P x (P x w) = P x w ∧ Q x (Q x w) = Q x w ∧
      P x (Q x w) = 0 ∧ Q x (P x w) = 0 ∧
      (P x w = 0 ∧ Q x w = 0 ↔ w ∈ Set.range (fderiv ℝ ι p))

/-- The actual variational flow preserves the normal splitting, with
exponential contraction forward on the stable part and backward on the
unstable part. Constants are local to this fixed field and torus. -/
def rates (X : Lift → Lift) (K : Set Space) (P Q : Projection) : Prop :=
  ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧
  ∀ x, project x ∈ K → ∀ w : Lift,
    ∃ γ W : ℝ → Lift, γ 0 = x ∧ solution X γ ∧ W 0 = w ∧
      (∀ t, HasDerivAt W (fderiv ℝ X (γ t) (W t)) t) ∧
      (∀ t, (P (project (γ t)) (W t) = 0 ↔ P (project x) w = 0) ∧
            (Q (project (γ t)) (W t) = 0 ↔ Q (project x) w = 0)) ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖P (project (γ t)) (W t)‖ ≤ C * Real.exp (-lam*t) * ‖P (project x) w‖ ∧
        ‖Q (project (γ (-t))) (W (-t))‖ ≤ C * Real.exp (-lam*t) * ‖Q (project x) w‖

/-- A common torus is tested in the normal quotient of each family.
No uniform-in-ε rate and no condition on tangential rotation is imposed. -/
def normalTorus (X : Lift → Lift) (K : Set Space) (saddle : Bool) : Prop :=
  invariant X K ∧ ∃ ι P Q, embedding ι K ∧ ContinuousOn P K ∧ ContinuousOn Q K ∧
    splitting ι P Q saddle ∧ rates X K P Q

/-- Convergence of compact sets to the entire folded orbit in both
Hausdorff directions. -/
def shrinks (K : ℝ → Set Space) (cycle : Set Space) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧ ∀ ε ∈ Ioo 0 η,
    (∀ x ∈ K ε, ∃ y ∈ cycle, dist x y < r) ∧
    (∀ y ∈ cycle, ∃ x ∈ K ε, dist x y < r)

/-- The common tube restricted to one lift of u. -/
def tube (F : Family) (D : Set Section) (P : ℝ → Section → Section) (ε : ℝ) :
    Tube Section := ⟨ContinuousLinearMap.id ℝ Section,D,speed F ε,P ε⟩

/-- Agreement on an open neighbourhood of the common cycle. The two
local sections and all positive phase trajectories in D are identical. -/
def agree (F G : Family) (ε₀ : ℝ) (D : Set Section) : Prop :=
  IsOpen D ∧ (0 : Section) ∈ D ∧
  ∀ x ∈ D, |x.1.1| < 1/4 ∧ ∀ ε ∈ Ico 0 ε₀, ∀ θ,
    F ε (θ,x) = G ε (θ,x) ∧ 0 < (speed F ε (θ,x)).1

/-- Smooth family of true first returns near the reference point. -/
def returns (F : Family) (D : Set Section) (P : ℝ → Section → Section) : Prop :=
  ∀ᶠ p in 𝓝[{p : ℝ × Section | 0 ≤ p.1}] (0,0),
    ContDiffWithinAt ℝ ∞ (Function.uncurry P) {p | 0 ≤ p.1} p ∧
      ∃ t γ, flight (tube F D P p.1) p.2 t γ

/-- The fast return at frozen slow coordinates. -/
def fast (P : Section → Section) (S u : Plane) : Plane := (P (u,S)).1

/-- A simple fast unit multiplier, the second one contracting, and both
nondegeneracy tests of (2.3) for a standard fast-slow system. -/
def fold (P : Section → Section) : Prop :=
  let A := fderiv ℝ (fast P 0) 0
  P 0 = 0 ∧ ContDiffAt ℝ ∞ P 0 ∧
  ∃ (v : Plane) (w : Plane →L[ℝ] ℝ) (lam : ℝ),
    A v = v ∧ (∀ u, w (A u) = w u) ∧ w v = 1 ∧
    |lam| < 1 ∧ (∀ u, w u = 0 → A u = lam • u) ∧
    (∃ s, w (fderiv ℝ (fun S => fast P S 0) 0 s) ≠ 0) ∧
    w (fderiv ℝ (fun u => fderiv ℝ (fast P 0) u v) 0 v) ≠ 0

/-- A nonconstant layer cycle of finite least period with the integral of
the unscaled slow velocity equal to zero, in physical time. -/
def foldedOrbit (F : Family) (D : Set Section) (P : ℝ → Section → Section)
    (cycle : Set Space) : Prop :=
  returns F D P ∧ fold (P 0) ∧
  ∃ t γ, flight (tube F D P 0) 0 t γ ∧
    (∀ u ∈ Ioo 0 t, project (γ u) ≠ project (γ 0)) ∧
    cycle = (project ∘ γ) '' Icc 0 t ∧
    (∫ u in (0 : ℝ)..t, (F 0 (γ u)).2.2) = 0

/-- The layer section surface consists of fixed points, with critical
multiplier exp(x) and one distinct contracting fast multiplier. -/
def cycleSheet (P : Section → Section) (s : Slice Section) : Prop :=
  ∀ p, layer p ∈ s.box →
    let x := s.embed 0 (layer p)
    let A := fderiv ℝ (fast P x.2) x.1
    P x = x ∧ ContDiffAt ℝ ∞ P x ∧
    ∃ (v w : Plane) (lam : ℝ), v ≠ 0 ∧ w ≠ 0 ∧ A v = Real.exp p.1 • v ∧
      A w = lam • w ∧ |lam| < 1 ∧ lam ≠ Real.exp p.1

/-- A locally invariant centre manifold with ε adjoined. Its tangent at
zero in the fixed slice is the generalized unit eigenspace. -/
def centre (F : Family) (D : Set Section) (P : ℝ → Section → Section)
    (s : Slice Section) (ε₀ : ℝ) : Prop :=
  let L := fderiv ℝ (P 0) 0
  s.embed 0 0 = 0 ∧ cycleSheet (P 0) s ∧
  (∀ w, w ∈ Set.range (fderiv ℝ (s.embed 0) 0) ↔ L (L w - w) = L w - w) ∧
  ∀ ε ∈ Ico 0 ε₀, exactSlice (tube F D P ε) s ε ∧ ∀ q ∈ s.box,
    ContDiffWithinAt ℝ 1 (Function.uncurry s.embed) {p | 0 ≤ p.1} (ε,q)

/-- Physical points on the chosen cylinder, including both end circles. -/
def cylinder (A : Strip Section) : Set Space := (project ∘ A.path) '' band

/-- The crossings approach this particular folded cycle. Each generator
has a section hit arbitrarily close to the folded section point as ε decreases. -/
def crossesFold (A : ℝ → Strip Section) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧ ∀ ε ∈ Ioo 0 η, ∀ a,
    ∃ t ∈ Icc 0 1, hit (A ε) a t ∧ ‖((A ε).path (a,t)).2‖ < r

/-- The two distinct small tori are shared, with the stated normal types
in each system. -/
def common (X Y : Lift → Lift) (attractor saddle : Set Space) : Prop :=
  attractor ≠ saddle ∧
  normalTorus X attractor false ∧ normalTorus Y attractor false ∧
  normalTorus X saddle true ∧ normalTorus Y saddle true

/-- Theorem 1.1. Fixed families, layer cycle, centre, regular patches and
slow-time margin work for every sufficiently small positive ε.
The last quantifier ranges over all compact two-sided invariant sets. -/
theorem theorem_1_1 :
    ∃ (F G : Family) (ε₀ C δ : ℝ) (D : Set Section) (P : ℝ → Section → Section)
      (cycle : Set Space) (s : Slice Section) (p : Patches) (K₁ K₂ : ℝ → Set Space)
      (A : ℝ → Strip Section),
      0 < ε₀ ∧ 0 < C ∧ 0 < δ ∧ smooth F ε₀ ∧ smooth G ε₀ ∧ flat F G ∧ agree F G ε₀ D ∧
      foldedOrbit F D P cycle ∧ foldedOrbit G D P cycle ∧
      centre F D P s ε₀ ∧ centre G D P s ε₀ ∧ regular s p ∧
      shrinks K₁ cycle ∧ shrinks K₂ cycle ∧ crossesFold A ∧
      ∀ ε ∈ Ioo 0 ε₀, ∃ L R,
        passage (tube F D P ε) s ε C δ p L R (A ε) ∧
        passage (tube G D P ε) s ε C δ p L R (A ε) ∧
        common (speed F ε) (speed G ε) (K₁ ε) (K₂ ε) ∧
        (∃ T, torus (speed F ε) T ∧ T ≠ K₁ ε ∧ T ≠ K₂ ε ∧ cylinder (A ε) ⊆ T) ∧
        ∀ K, IsCompact K → invariant (speed G ε) K → Disjoint K (cylinder (A ε)) := by sorry

end Canard11

end
end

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

-- Preserve the original isolated Challenge instance selection after merging imports.
attribute [local instance 2000] NormedField.toNormedSpace

-- Preserve the two automatically generated proof witnesses byte-for-byte at the
-- expression level. This explicit block is the original compiler-generated
-- instance term from the isolated Passage24 statement, not a mathematical change.
theorem layer._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
theorem flight._proof_1 : type_of% @Canard11.flight._proof_1 :=
  fun {E : Type} [inst : NormedAddCommGroup.{0} E] [inst_1 : @NormedSpace.{0, 0} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} E inst)] => @Prod.continuousSMul.{0, 0, 0} Real Real E (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real
  (@SeminormedRing.toPseudoMetricSpace.{0} Real (@SeminormedCommRing.toSeminormedRing.{0} Real (@NormedCommRing.toSeminormedCommRing.{0} Real (@NormedField.toNormedCommRing.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
  (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@UniformSpace.toTopologicalSpace.{0} E (@PseudoMetricSpace.toUniformSpace.{0} E (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} E (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} E inst))))
  (@SemigroupAction.toSMul.{0, 0} Real Real (@Monoid.toSemigroup.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real
  (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))) (@MulAction.toSemigroupAction.{0, 0} Real Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real
  (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))) (@DistribMulAction.toMulAction.{0, 0} Real Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real
  (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))) (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid) (@Module.toDistribMulAction.{0, 0} Real Real (@CommSemiring.toSemiring.{0} Real
  (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))) Real.instAddCommMonoid (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real
  (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))))) (@SemigroupAction.toSMul.{0, 0} Real E (@Monoid.toSemigroup.{0} Real
  (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
  (@MulAction.toSemigroupAction.{0, 0} Real E (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real
  Real.denselyNormedField))))))) (@DistribMulAction.toMulAction.{0, 0} Real E (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real
  (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))) (@AddCommMonoid.toAddMonoid.{0} E (@AddCommGroup.toAddCommMonoid.{0} E (@NormedAddCommGroup.toAddCommGroup.{0} E inst))) (@Module.toDistribMulAction.{0, 0} Real E (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0}
  Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))) (@AddCommGroup.toAddCommMonoid.{0} E (@NormedAddCommGroup.toAddCommGroup.{0} E inst)) (@NormedSpace.toModule.{0, 0}
  Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} E inst) inst_1))))) (@IsModuleTopology.toContinuousSMul.{0, 0} Real (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real (@SeminormedRing.toPseudoMetricSpace.{0} Real (@SeminormedCommRing.toSeminormedRing.{0}
  Real (@NormedCommRing.toSeminormedCommRing.{0} Real (@NormedField.toNormedCommRing.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))) Real Real.instAdd (@SemigroupAction.toSMul.{0, 0} Real Real (@Monoid.toSemigroup.{0} Real
  (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
  (@MulAction.toSemigroupAction.{0, 0} Real Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real
  Real.denselyNormedField))))))) (@DistribMulAction.toMulAction.{0, 0} Real Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real
  (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))) (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid) (@Module.toDistribMulAction.{0, 0} Real Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0}
  Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))) Real.instAddCommMonoid (@Semiring.toModule.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real (@Field.toSemifield.{0} Real (@NormedField.toField.{0}
  Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))))) (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@IsTopologicalSemiring.toIsModuleTopology.{0} Real
  Real.semiring (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real (@SeminormedRing.toPseudoMetricSpace.{0} Real (@SeminormedCommRing.toSeminormedRing.{0} Real (@NormedCommRing.toSeminormedCommRing.{0} Real (@NormedField.toNormedCommRing.{0} Real
  (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))) (@IsTopologicalRing.toIsTopologicalSemiring.{0} Real (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real (@SeminormedRing.toPseudoMetricSpace.{0}
  Real (@SeminormedCommRing.toSeminormedRing.{0} Real (@NormedCommRing.toSeminormedCommRing.{0} Real (@NormedField.toNormedCommRing.{0} Real (@NontriviallyNormedField.toNormedField.{0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))) instIsTopologicalRingReal))) (@PolynormableSpace.continuousSMul.{0, 0} Real E Real.normedField (@NormedAddCommGroup.toAddCommGroup.{0} E inst)
  (@NormedSpace.toModule.{0, 0} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} E inst) inst_1) (@UniformSpace.toTopologicalSpace.{0} E (@PseudoMetricSpace.toUniformSpace.{0} E (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} E (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} E inst))))
  (@instPolynormableSpaceOfIsNormableSpace.{0, 0} Real E Real.normedField (@NormedAddCommGroup.toAddCommGroup.{0} E inst) (@NormedSpace.toModule.{0, 0} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} E inst) inst_1) (@UniformSpace.toTopologicalSpace.{0} E (@PseudoMetricSpace.toUniformSpace.{0}
  E (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} E (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} E inst)))) (@instIsNormableSpace.{0, 0} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} E inst) inst_1)))
attribute [local instance 2000] layer._proof_1 flight._proof_1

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

end
end

/-!
# Cyclic mixed transitions, Theorem 3.2 of Haibo Lu, paper.tex 1019–1161

One fixed positive ε. Points of sections are represented on the angular cover.
The two factors of the normal space use their given norms and the product uses
the maximum norm. The ambient flow need only be defined on its open time domain.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold

namespace Circuit32

-- Preserve the original isolated Challenge instance selection after merging imports.
attribute [local instance 2000] NormedField.toNormedSpace

/-- Equality on the phase circle of circumference one. -/
def same (x y : ℝ) : Prop := ∃ k : ℤ, y = x + k

/-- Lifted coordinates, with either initial or mixed normal components. -/
abbrev Point (S U : Type) := ℝ × S × U

/-- A local flow, the full sections, their box charts and the prescribed leg tubes. -/
structure Circuit (n : ℕ) (S U M : Type) where
  dom : Set (ℝ × M)
  flow : ℝ → M → M
  sectionSet : Fin n → Set M
  chart : Fin n → Point S U → M
  tube : Fin n → Set M

/-- The lift of (3.2) and the joint normal output (a,b). -/
structure Mixed (n : ℕ) (S U : Type) where
  f : Fin n → Point S U → ℝ
  ab : Fin n → Point S U → S × U

/-- The common bounds in (3.3) and the proposed slope. -/
structure Bounds where
  α : ℝ
  β : ℝ
  C : ℝ
  r : ℝ
  E : ℝ
  D : ℝ
  p : ℝ

namespace Bounds
variable (b : Bounds)
/-- Change-of-graph bound for terminal phase. -/
def g : ℝ := b.C / (1 - b.C*b.p)
/-- Lower angular slope bound. -/
def m : ℝ := (b.α - b.C*b.p) / (1 + b.C*b.p)
/-- Upper angular slope bound. -/
def M : ℝ := (b.β + b.C*b.p) / (1 - b.C*b.p)
/-- Lower bound truncated at one. -/
def mLo : ℝ := min 1 b.m
/-- Upper bound enlarged to one. -/
def mHi : ℝ := max 1 b.M
/-- Angular derivative sensitivity. -/
def J : ℝ := b.g * b.mHi
/-- Uniform contraction factor in (3.6). -/
def q : ℝ := b.D * (1 + b.p*b.g) + b.p*b.g
/-- All the numerical tests (3.6), including the slope contraction. -/
def tests : Prop :=
  0 < b.p ∧ b.r + b.D < 1 ∧ b.C*b.p < min 1 b.α ∧
  b.E + b.D*b.p*b.mHi ≤ b.p*b.mLo ∧ b.q < 1 ∧
  (b.D * (b.mHi + b.p*b.J) + b.p*b.J) / b.mLo < 1
end Bounds

variable {n : ℕ} [NeZero n] {S U M V : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [T2Space M] [ChartedSpace V M]

/-- The full lifted closed box. -/
def inside (x : Point S U) : Prop := ‖x.2‖ ≤ 1

variable (c : Circuit n S U M) (d : Mixed n S U)

/-- The partial C¹ flow laws. Time domains on individual trajectories are intervals. -/
def isFlow (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V M] : Prop :=
  IsOpen c.dom ∧
  ContMDiffOn ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) 1 (Function.uncurry c.flow) c.dom ∧
  (∀ x, (0,x) ∈ c.dom ∧ c.flow 0 x = x ∧ OrdConnected {t | (t,x) ∈ c.dom}) ∧
  ∀ t x, (t,x) ∈ c.dom → ∀ u,
    ((u,c.flow t x) ∈ c.dom ↔ (t+u,x) ∈ c.dom) ∧
    ((t+u,x) ∈ c.dom → c.flow u (c.flow t x) = c.flow (t+u) x)

/-- Box coordinates are embedded modulo one and transverse in a flow box.
The local image in the section extends across the box boundary. -/
def sections (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V M] : Prop :=
  ∀ i x, inside x →
    (∀ y, inside y → (c.chart i x = c.chart i y ↔ same x.1 y.1 ∧ x.2 = y.2)) ∧
    (∀ᶠ y in 𝓝 x, c.chart i y ∈ c.sectionSet i) ∧
    (∀ D ∈ 𝓝 x, c.chart i '' D ∈ 𝓝[c.sectionSet i] (c.chart i x)) ∧
    ContMDiffAt 𝓘(ℝ, Point S U) 𝓘(ℝ, V) 1 (c.chart i) x ∧
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × Point S U) 𝓘(ℝ, V)
      (fun y => c.flow y.1 (c.chart i y.2)) (0,x))

/-- A positive first hit of the entire section, including exclusion of earlier hits. -/
def first (i : Fin n) (x : M) (t : ℝ) : Prop :=
  0 < t ∧ (t,x) ∈ c.dom ∧ c.flow t x ∈ c.sectionSet i ∧
    ∀ u ∈ Ioo 0 t, c.flow u x ∉ c.sectionSet i

/-- A physical trip, before using any mixed formula. -/
def leg (i : Fin n) (x y : Point S U) (t : ℝ) : Prop :=
  inside x ∧ inside y ∧ first c (i+1) (c.chart i x) t ∧
  c.flow t (c.chart i x) = c.chart (i+1) y ∧
  ∀ u ∈ Ioo 0 t, c.flow u (c.chart i x) ∈ c.tube i

/-- H1. A local C¹ time at every used initial datum, and first return after
one circuit from any starting section. Indices in Fin n are cyclic. -/
def firstHits : Prop :=
  (∀ i x y t, leg c i x y t →
    ∃ τ : Point S U → ℝ, τ x = t ∧ ContDiffAt ℝ 1 τ x ∧
      ∀ᶠ z in 𝓝 x, first c (i+1) (c.chart i z) (τ z)) ∧
  ∀ (i : Fin n) (x : ℕ → Point S U) (t : ℕ → ℝ),
    (∀ j < n, leg c (i + (Fin.ofNat n j)) (x j) (x (j+1)) (t j)) →
    first c i (c.chart i (x 0)) (∑ j ∈ Finset.range n, t j)

/-- H2. The displayed trip exists for every mixed argument. Conversely,
every physical trip in the tube has precisely the prescribed endpoints.
Uniqueness of duration and path follows from first hit and the flow law. -/
def coverage : Prop :=
  (∀ i w, inside w →
    ∃ t, leg c i (w.1,w.2.1,(d.ab i w).2) (d.f i w,(d.ab i w).1,w.2.2) t) ∧
  ∀ i x y t, leg c i x y t →
    let w := (x.1,x.2.1,y.2.2)
    same (d.f i w) y.1 ∧ d.ab i w = (y.2.1,x.2.2)

/-- H3. Smoothness on neighbourhoods and the joint operator norms in (3.3). -/
def estimates (b : Bounds) : Prop :=
  0 < b.α ∧ ∀ i w, inside w →
    ContDiffAt ℝ 1 (d.f i) w ∧ ContDiffAt ℝ 1 (d.ab i) w ∧
    d.f i (w.1+1,w.2) = d.f i w + 1 ∧ d.ab i (w.1+1,w.2) = d.ab i w ∧
    deriv (fun θ => d.f i (θ,w.2)) w.1 ∈ Icc b.α b.β ∧
    ‖fderiv ℝ (fun z => d.f i (w.1,z)) w.2‖ ≤ b.C ∧
    ‖d.ab i (w.1,0)‖ ≤ b.r ∧ ‖deriv (fun θ => d.ab i (θ,w.2)) w.1‖ ≤ b.E ∧
    ‖fderiv ℝ (fun z => d.ab i (w.1,z)) w.2‖ ≤ b.D

/-- All families, without any regularity restriction. -/
abbrev Graphs (n : ℕ) (S U : Type) := Fin n → ℝ → S × U

/-- Periodic graphs taking values in the closed boxes. -/
def inBoxes (H : Graphs n S U) : Prop :=
  ∀ i θ, H i (θ+1) = H i θ ∧ ‖H i θ‖ ≤ 1

/-- The physical graph on one section. -/
def trace (H : Graphs n S U) (i : Fin n) : Set M :=
  Set.range fun θ => c.chart i (θ,H i θ)

/-- The transitions take each graph onto the next, in both directions. -/
def carried (H : Graphs n S U) : Prop :=
  inBoxes H ∧ ∀ i,
    (∀ θ, ∃ φ t, leg c i (θ,H i θ) (φ,H (i+1) φ) t) ∧
    (∀ φ, ∃ θ t, leg c i (θ,H i θ) (φ,H (i+1) φ) t)

/-- The graph class on which (3.5) acts. -/
def admissible (p : ℝ) (H : Graphs n S U) : Prop :=
  inBoxes H ∧ ∀ i θ φ, ‖H i θ - H i φ‖ ≤ p * |θ-φ|

/-- Construction of (3.5) by the unique implicit angular lift.
The lift covers the line so the terminal component is specified everywhere. -/
def step (H K : Graphs n S U) : Prop :=
  ∀ i, ∃ Θ : ℝ → ℝ, Function.Bijective Θ ∧ ∀ θ,
    (∀ φ, φ = d.f i (θ,(H i θ).1,(H (i+1) φ).2) ↔ φ = Θ θ) ∧
    d.ab i (θ,(H i θ).1,(H (i+1) (Θ θ)).2) = ((K (i+1) (Θ θ)).1,(K i θ).2)

/-- The supremum over sections and phases, with the maximum normal norm. -/
def supNorm (H : Graphs n S U) : ℝ := ⨆ i, ⨆ θ, ‖H i θ‖

/-- Union of the actual closed orbit arcs between graphs. -/
def suspension (H : Graphs n S U) : Set M :=
  {x | ∃ i θ φ t u, leg c i (θ,H i θ) (φ,H (i+1) φ) t ∧
    u ∈ Icc 0 t ∧ x = c.flow u (c.chart i (θ,H i θ))}

/-- A C¹ embedded torus invariant for all positive and negative times.
An injective immersion of the compact quotient is an embedding. -/
def torus (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V M]
    (T : Set M) : Prop :=
  (∃ F : ℝ × ℝ → M, Set.range F = T ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) 1 F ∧
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) F x)) ∧
    ∀ x y, F x = F y ↔ same x.1 y.1 ∧ same x.2 y.2) ∧
  ∀ x ∈ T, ∀ t, (t,x) ∈ c.dom ∧ c.flow t x ∈ T

/-- Complete flow trajectory. The origin of time is arbitrary. -/
def complete (γ : ℝ → M) : Prop :=
  ∀ s t, (t,γ s) ∈ c.dom ∧ γ (s+t) = c.flow t (γ s)

/-- A complete orbit making the prescribed bi-infinite sequence of trips. -/
def itinerary (γ : ℝ → M) : Prop :=
  complete c γ ∧ ∃ (i : ℤ → Fin n) (x : ℤ → Point S U) (t : ℤ → ℝ),
    ∀ j, γ (t j) = c.chart (i j) (x j) ∧ i (j+1) = i j + 1 ∧
      leg c (i j) (x j) (x (j+1)) (t (j+1) - t j)

/-- Actual successive visits, unbounded in both time directions,
enumerating all hits and iterating the first return on the trace. -/
def visits (H : Graphs n S U) (γ : ℝ → M) (i : Fin n) : Prop :=
  ∃ t : ℤ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧ Tendsto t atBot atBot ∧
    (∀ s, γ s ∈ c.sectionSet i ↔ s ∈ Set.range t) ∧
    ∀ j, γ (t j) ∈ trace c H i ∧ first c i (γ (t j)) (t (j+1) - t j)

/-- Membership, the two error estimates (3.7), and the strict exclusion
test against every torus following this itinerary. -/
def certificate (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V M]
    (b : Bounds) (H : Graphs n S U) : Prop :=
  (∀ A, admissible b.p A → ∃! B, admissible b.p B ∧ step d A B) ∧
  ∃ G : ℕ → Graphs n S U, G 0 = 0 ∧
    (∀ j, admissible b.p (G j) ∧ step d (G j) (G (j+1))) ∧
    let R := supNorm (G 1)
    R / (1+b.q) ≤ supNorm H ∧ supNorm H ≤ R / (1-b.q) ∧
    (∀ j, supNorm (H - G j) ≤ b.q^j * R / (1-b.q)) ∧
    ∀ i θ,
      let x := c.chart i (θ,0)
      (x ∈ suspension c H ↔ H i θ = 0) ∧
      (∀ I : Set ℝ, 0 ∈ I → (∀ t ∈ I, (t,x) ∈ c.dom) →
        ((∀ t ∈ I, c.flow t x ∈ suspension c H) ↔ H i θ = 0)) ∧
      ∀ j, b.q^j * R / (1-b.q) < ‖G j i θ‖ →
        ∀ T, torus c V T → (∀ y ∈ T, ∃ γ, itinerary c γ ∧ γ 0 = y) → x ∉ T

/-- Theorem 3.2. Uniqueness ranges over *all* graph families in the boxes.
Both normal spaces may have dimension zero. -/
theorem theorem_3_2 [IsManifold 𝓘(ℝ, V) 1 M]
    (b : Bounds) (hf : isFlow c V) (hs : sections c V)
    (h1 : firstHits c) (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) :
    ∃ H, carried c H ∧ (∀ A, carried c A → A = H) ∧ step d H H ∧
      (∀ i, ContDiff ℝ 1 (H i) ∧ ∀ θ, ‖deriv (H i) θ‖ ≤ b.p) ∧
      torus c V (suspension c H) ∧
      (∀ i, suspension c H ∩ c.sectionSet i = trace c H i) ∧
      (∀ γ, itinerary c γ → Set.range γ ⊆ suspension c H ∧
        ∀ i, visits c H γ i ∧ Set.range γ ∩ c.sectionSet i ⊆ trace c H i) ∧
      certificate c d V b H := by sorry

end Circuit32

end
end
