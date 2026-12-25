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
