module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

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
