module

public import Passage24.Statement
public import Passage24.Proof.FlowGraph
public import Passage24.Proof.AdaptedCoords

/-!
# Height-coordinate return map, local inverse, and extended inward map (Theorem 2.4)

Given a `C^5` adapted local slice family `a : Λ → Adapted E` near `μ₀`:
1. Constructs the height-coordinate forward map `F_h μ ε (x, z, M) = (x + ε p, z + ε g, M + q)`
   matching `a.s.step ε` via `fromHeight`.
2. Applies `AdaptedCoords.parametric_localInverse` to `F_h` (and to `a.s.step`) to obtain
   `C^5` local inverses `G_h` and `step_inv`, and applies `hadamardDiv` to extract `C^4`
   backward increments `(p_inv, g_inv, q_inv)`.
3. For each side `pos : Bool` (`σ = sideSgn pos`), builds the globally `C^2`-bounded extended
   inward map `F̃_σ` in `(λ, E₀, u, ϑ)` glued to the Euler step of `δ * v1Field` using the
   half-radius bump `bumpIcc (u₀ - r_u/2) (u₀ + r_u/2) (r_u/4) u`, proves exact agreement on
   the unclamped box, and proves the `O((exp λ)^2)` one-step defect of `ϑ̄` directly from
   the exact PDE exported by `FlowGraph.exists_v1FlowGraph`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace Passage24.Proof

/-! ### 1. Local `C^5` adapted data with continuous strong roots -/

/-- Bundles a `C^5` adapted slice family on `ball μ₀ δ_a` together with continuous
strong roots `k_loc, l_loc` satisfying `k_loc > 0`, `l_loc < k_loc`, `e ≠ 0`. -/
structure AdaptedLocalData {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) (μ₀ : Λ) where
  δ_a : ℝ
  ε_a : ℝ
  r_box : ℝ
  r_col : ℝ
  a : Λ → Adapted E
  k_loc : Λ → ℝ
  l_loc : Λ → ℝ
  hδ_a : 0 < δ_a
  hε_a : 0 < ε_a
  hr_box : 0 < r_box
  hr_col : r_box < r_col
  embed_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => (a p.1).s.embed p.2.1 p.2.2)
    (ball μ₀ δ_a ×ˢ (Ioo (-ε_a) ε_a ×ˢ ball 0 r_col))
  step_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => (a p.1).s.step p.2.1 p.2.2)
    (ball μ₀ δ_a ×ˢ (Ioo (-ε_a) ε_a ×ˢ ball 0 r_box))
  quad_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × Three => (a p.1).quadratic p.2)
    (ball μ₀ δ_a ×ˢ ball 0 r_box)
  coeff_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => (a p.1).coeff p.2.1 p.2.2)
    (ball μ₀ δ_a ×ˢ (Ioo (-ε_a) ε_a ×ˢ ball 0 r_box))
  χ_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × Plane => (a p.1).χ p.2)
    (ball μ₀ δ_a ×ˢ ball 0 r_box)
  off_cont : ContinuousOn (fun μ => offset (a μ)) (ball μ₀ δ_a)
  v_cont : ContinuousOn (fun μ => v (a μ)) (ball μ₀ δ_a)
  e_cont : ContinuousOn (fun μ => e (a μ)) (ball μ₀ δ_a)
  k_cont : ContinuousOn k_loc (ball μ₀ δ_a)
  l_cont : ContinuousOn l_loc (ball μ₀ δ_a)
  box_eq : ∀ μ ∈ ball μ₀ δ_a, (a μ).s.box = ball 0 r_box
  collar_eq : ∀ μ ∈ ball μ₀ δ_a, (a μ).s.collar = ball 0 r_col
  exp_spec : ∀ μ ∈ ball μ₀ δ_a, ∀ ε ∈ Ico 0 ε_a,
    exactSlice (d.tube μ ε) (a μ).s ε ∧
    ∀ q ∈ ball (0 : Three) r_box,
      (a μ).s.step ε q - q = (b q.1 * ζ q, 0, 0) + (ζ q) ^ 2 • (a μ).quadratic q +
        ε • (a μ).coeff ε q
  G0 : ∀ μ ∈ ball μ₀ δ_a, (values (a μ) 0).2.1 = 0
  e_ne : ∀ μ ∈ ball μ₀ δ_a, e (a μ) ≠ 0
  k_pos : ∀ μ ∈ ball μ₀ δ_a, 0 < k_loc μ
  l_lt_k : ∀ μ ∈ ball μ₀ δ_a, l_loc μ < k_loc μ
  kl_sum : ∀ μ ∈ ball μ₀ δ_a,
    k_loc μ + l_loc μ = -fderiv ℝ (fun p => (values (a μ) p).2.1) 0 (1, 0)
  kl_prod : ∀ μ ∈ ball μ₀ δ_a, k_loc μ * l_loc μ = e (a μ) * v (a μ)

namespace AdaptedLocalData

variable {Λ E : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀)

/-- Linear slope `a_coef = -tr = k + l` on the parameter slice. -/
def aCoef (μ : Λ) : ℝ := A.k_loc μ + A.l_loc μ

/-- Limiting ratio `u₀ = v / k`. -/
def u0 (μ : Λ) : ℝ := v (A.a μ) / A.k_loc μ

/-- Leading height profile `m⁰(μ, u) = k - e * (u - u₀) = aCoef - e * u`. -/
def m0 (μ : Λ) (u : ℝ) : ℝ := A.k_loc μ - e (A.a μ) * (u - A.u0 μ)

/-- Parameter vector for `FlowGraph.exists_v1FlowGraph`. -/
def v1ParamOf (μ : Λ) : V1Param := (A.u0 μ, A.k_loc μ, e (A.a μ), v (A.a μ))

lemma u0_mul_k {μ : Λ} (hμ : μ ∈ ball μ₀ A.δ_a) : A.u0 μ * A.k_loc μ = v (A.a μ) :=
  div_mul_cancel₀ _ (A.k_pos μ hμ).ne'

lemma e_mul_u0 {μ : Λ} (hμ : μ ∈ ball μ₀ A.δ_a) : e (A.a μ) * A.u0 μ = A.l_loc μ := by
  have hk := (A.k_pos μ hμ).ne'
  dsimp only [u0]
  have hp := A.kl_prod μ hμ
  field_simp [hk]; linarith only [hp]

lemma m0_eq_aCoef_sub {μ : Λ} (hμ : μ ∈ ball μ₀ A.δ_a) (u : ℝ) :
    A.m0 μ u = A.aCoef μ - e (A.a μ) * u := by
  dsimp only [m0, aCoef]
  linarith only [A.e_mul_u0 hμ]

lemma m0_u0 (μ : Λ) : A.m0 μ (A.u0 μ) = A.k_loc μ := by
  simp [m0]

lemma off_cd : ContDiffOn ℝ (6 : ℕ) (fun μ => offset (A.a μ)) (ball μ₀ A.δ_a) := fun μ hμ => by
  have hmem : (μ, (0 : ℝ), (0 : Three)) ∈ ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball (0 : Three) A.r_box) :=
    ⟨hμ, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, mem_ball_self A.hr_box⟩
  have hopen : IsOpen (ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball (0 : Three) A.r_box)) :=
    isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
  have hc := A.coeff_cd.contDiffAt (hopen.mem_nhds hmem)
  have h0 : layer (0 : Plane) = (0 : Three) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl); change -((0 : ℝ) ^ 2) / 2 = 0; norm_num
  exact ((hc.comp μ (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))).fst).congr_of_eventuallyEq
    (Eventually.of_forall fun μ' => by change ((A.a μ').coeff 0 (layer 0)).1 = ((A.a μ').coeff 0 0).1; rw [h0])
    |>.contDiffWithinAt

lemma v_cd : ContDiffOn ℝ (6 : ℕ) (fun μ => v (A.a μ)) (ball μ₀ A.δ_a) := fun μ hμ => by
  have hmem : (μ, (0 : ℝ), (0 : Three)) ∈ ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball (0 : Three) A.r_box) :=
    ⟨hμ, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, mem_ball_self A.hr_box⟩
  have hopen : IsOpen (ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball (0 : Three) A.r_box)) :=
    isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
  have hc := A.coeff_cd.contDiffAt (hopen.mem_nhds hmem)
  have h0 : layer (0 : Plane) = (0 : Three) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl); change -((0 : ℝ) ^ 2) / 2 = 0; norm_num
  exact ((hc.comp μ (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))).snd.snd).congr_of_eventuallyEq
    (Eventually.of_forall fun μ' => by change ((A.a μ').coeff 0 (layer 0)).2.2 = ((A.a μ').coeff 0 0).2.2; rw [h0])
    |>.contDiffWithinAt

private lemma G_joint_fderiv_cd (w : Plane) :
    ContDiffOn ℝ (5 : ℕ)
      (fun μ => fderiv ℝ (fun p : Plane => (values (A.a μ) p).2.1) 0 w) (ball μ₀ A.δ_a) := by
  let G_j : Λ × Plane → ℝ := fun q => ((A.a q.1).coeff 0 (layer q.2)).2.1
  have hlay_cd : ContDiff ℝ ∞ layer :=
    contDiff_fst.prodMk (((contDiff_fst.pow 2).neg.div_const 2).prodMk contDiff_snd)
  have h0 : layer (0 : Plane) = (0 : Three) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl); change -((0 : ℝ) ^ 2) / 2 = 0; norm_num
  have hopen_c : IsOpen (ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball (0 : Three) A.r_box)) :=
    isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
  intro μ hμ
  have hmem_c : (μ, (0 : ℝ), layer (0 : Plane)) ∈
      ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball (0 : Three) A.r_box) := by
    rw [h0]; exact ⟨hμ, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, mem_ball_self A.hr_box⟩
  have hlay_comp : ContDiffAt ℝ (6 : ℕ) (fun q : Λ × Plane => layer q.2) (μ, 0) :=
    (hlay_cd.of_le (by simp : ((6 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp (μ, (0 : Plane)) contDiffAt_snd
  have hc_at : ContDiffAt ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => ((A.a p.1).coeff p.2.1 p.2.2).2.1) (μ, (0 : ℝ), layer 0) :=
    (A.coeff_cd.contDiffAt (hopen_c.mem_nhds hmem_c)).snd.fst
  have harg : ContDiffAt ℝ (6 : ℕ) (fun q : Λ × Plane => (q.1, (0 : ℝ), layer q.2)) (μ, 0) :=
    contDiffAt_fst.prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk hlay_comp)
  have hGj_at : ContDiffAt ℝ (6 : ℕ) G_j (μ, 0) :=
    hc_at.comp (g := fun p : Λ × ℝ × Three => ((A.a p.1).coeff p.2.1 p.2.2).2.1) (μ, (0 : Plane)) harg
  have hfd_at : ContDiffAt ℝ (5 : ℕ) (fun μ' => fderiv ℝ G_j (μ', 0) (0, w)) μ :=
    ((hGj_at.fderiv_right (m := (5 : ℕ)) (by norm_cast)).comp μ
      (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
  have hev : (fun μ' => fderiv ℝ (fun p : Plane => (values (A.a μ') p).2.1) 0 w) =ᶠ[𝓝 μ]
      fun μ' => fderiv ℝ G_j (μ', 0) (0, w) := by
    filter_upwards [isOpen_ball.mem_nhds hμ] with μ' hμ'
    have hmem' : (μ', (0 : ℝ), layer (0 : Plane)) ∈
        ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball (0 : Three) A.r_box) := by
      rw [h0]; exact ⟨hμ', ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, mem_ball_self A.hr_box⟩
    have hlay_comp' : ContDiffAt ℝ (6 : ℕ) (fun q : Λ × Plane => layer q.2) (μ', 0) :=
      (hlay_cd.of_le (by simp : ((6 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp (μ', (0 : Plane)) contDiffAt_snd
    have hc_at' : ContDiffAt ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => ((A.a p.1).coeff p.2.1 p.2.2).2.1) (μ', (0 : ℝ), layer 0) :=
      (A.coeff_cd.contDiffAt (hopen_c.mem_nhds hmem')).snd.fst
    have harg' : ContDiffAt ℝ (6 : ℕ) (fun q : Λ × Plane => (q.1, (0 : ℝ), layer q.2)) (μ', 0) :=
      contDiffAt_fst.prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk hlay_comp')
    have hG' : ContDiffAt ℝ (6 : ℕ) G_j (μ', 0) :=
      hc_at'.comp (g := fun p : Λ × ℝ × Three => ((A.a p.1).coeff p.2.1 p.2.2).2.1) (μ', (0 : Plane)) harg'
    have hin : HasFDerivAt (fun p : Plane => (μ', p)) (ContinuousLinearMap.inr ℝ Λ Plane) 0 :=
      (hasFDerivAt_const μ' (0 : Plane)).prodMk (hasFDerivAt_id (0 : Plane))
    have hc := ((hG'.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : Plane) hin).fderiv
    exact congrArg (fun T => T w) hc
  exact (hfd_at.congr_of_eventuallyEq hev).contDiffWithinAt

lemma aCoef_cd : ContDiffOn ℝ (5 : ℕ) A.aCoef (ball μ₀ A.δ_a) := fun _μ hμ =>
  (((A.G_joint_fderiv_cd (1, 0)).contDiffAt (isOpen_ball.mem_nhds hμ)).neg.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hμ) fun μ' hμ' =>
      A.kl_sum μ' hμ')).contDiffWithinAt

lemma e_cd : ContDiffOn ℝ (5 : ℕ) (fun μ => e (A.a μ)) (ball μ₀ A.δ_a) :=
  A.G_joint_fderiv_cd (0, 1)

lemma m0_cd : ContDiffOn ℝ (5 : ℕ) (fun p : Λ × ℝ => A.m0 p.1 p.2) (ball μ₀ A.δ_a ×ˢ univ) := by
  intro p hp
  have ha := (A.aCoef_cd.contDiffAt (isOpen_ball.mem_nhds hp.1)).comp p contDiffAt_fst
  have he := (A.e_cd.contDiffAt (isOpen_ball.mem_nhds hp.1)).comp p contDiffAt_fst
  exact ((ha.sub (he.mul contDiffAt_snd)).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_ball.prod isOpen_univ).mem_nhds hp) fun q hq =>
      A.m0_eq_aCoef_sub hq.1 q.2)).contDiffWithinAt

lemma off_contAt {μ : Λ} (hμ : μ ∈ ball μ₀ A.δ_a) : ContinuousAt (fun μ' => offset (A.a μ')) μ :=
  A.off_cont.continuousAt (isOpen_ball.mem_nhds hμ)

lemma u0_cont : ContinuousOn A.u0 (ball μ₀ A.δ_a) :=
  A.v_cont.div A.k_cont (fun μ hμ => (A.k_pos μ hμ).ne')

lemma aCoef_cont : ContinuousOn A.aCoef (ball μ₀ A.δ_a) := A.k_cont.add A.l_cont

lemma v1ParamOf_cont : ContinuousOn A.v1ParamOf (ball μ₀ A.δ_a) :=
  A.u0_cont.prodMk (A.k_cont.prodMk (A.e_cont.prodMk A.v_cont))

lemma tr_eq {μ : Λ} (hμ : μ ∈ ball μ₀ A.δ_a) :
    fderiv ℝ (fun p => (values (A.a μ) p).2.1) 0 (1, 0) = -A.aCoef μ := by
  dsimp only [aCoef]; linarith only [A.kl_sum μ hμ]

/-! ### 2. Forward height increments `(p_fwd, g_fwd, q_fwd)` and `F_h` -/

/-- Forward `x`-increment divided by `ε` in height coordinates `(x, z, M)`. -/
def pFwd (μ : Λ) (ε : ℝ) (w : Three) : ℝ :=
  let M' := w.2.2 - offset (A.a μ)
  let q := fromHeight (A.a μ) ε w
  b w.1 * M' + ((A.a μ).coeff ε q).1 + ε * M' ^ 2 * ((A.a μ).quadratic q).1

/-- Forward `z`-increment divided by `ε` in height coordinates `(x, z, M)`. -/
def gFwd (μ : Λ) (ε : ℝ) (w : Three) : ℝ :=
  let M' := w.2.2 - offset (A.a μ)
  let q := fromHeight (A.a μ) ε w
  ((A.a μ).coeff ε q).2.2 + ε * M' ^ 2 * ((A.a μ).quadratic q).2.2

/-- Forward `M`-increment in height coordinates `(x, z, M)`. -/
def qFwd (μ : Λ) (ε : ℝ) (w : Three) : ℝ :=
  let M' := w.2.2 - offset (A.a μ)
  let q := fromHeight (A.a μ) ε w
  let p := A.pFwd μ ε w
  ((A.a μ).coeff ε q).2.1 + ε * M' ^ 2 * ((A.a μ).quadratic q).2.1 + w.1 * p + ε * p ^ 2 / 2

/-- Forward return map in height coordinates `(x, z, M)`. -/
def Fh (μ : Λ) (ε : ℝ) (w : Three) : Three :=
  (w.1 + ε * A.pFwd μ ε w, w.2.1 + ε * A.gFwd μ ε w, w.2.2 + A.qFwd μ ε w)

lemma step_fromHeight_eq {μ : Λ} (hμ : μ ∈ ball μ₀ A.δ_a) {ε : ℝ} (hε : ε ∈ Ioo 0 A.ε_a)
    {w : Three} (hw : fromHeight (A.a μ) ε w ∈ ball (0 : Three) A.r_box) :
    (A.a μ).s.step ε (fromHeight (A.a μ) ε w) = fromHeight (A.a μ) ε (A.Fh μ ε w) := by
  have hexp := (A.exp_spec μ hμ ε ⟨hε.1.le, hε.2⟩).2 _ hw
  set q := fromHeight (A.a μ) ε w
  have hζ : ζ q = ε * (w.2.2 - offset (A.a μ)) := ζ_fromHeight (A.a μ) ε w
  have hx : ((A.a μ).s.step ε q).1 = w.1 + ε * A.pFwd μ ε w := by
    have h1 := congrArg Prod.fst hexp
    change ((A.a μ).s.step ε q).1 - q.1 = b q.1 * ζ q + (ζ q) ^ 2 * ((A.a μ).quadratic q).1 +
      ε * ((A.a μ).coeff ε q).1 at h1
    rw [hζ] at h1
    dsimp only [pFwd, q, fromHeight] at h1 ⊢
    linarith only [h1]
  have hz : ((A.a μ).s.step ε q).2.2 = w.2.1 + ε * A.gFwd μ ε w := by
    have h1 := congrArg (fun t : Three => t.2.2) hexp
    change ((A.a μ).s.step ε q).2.2 - q.2.2 = 0 + (ζ q) ^ 2 * ((A.a μ).quadratic q).2.2 +
      ε * ((A.a μ).coeff ε q).2.2 at h1
    rw [hζ] at h1
    dsimp only [gFwd, q, fromHeight] at h1 ⊢
    linarith only [h1]
  have hy : ((A.a μ).s.step ε q).2.1 =
      -(w.1 + ε * A.pFwd μ ε w) ^ 2 / 2 + ε * (w.2.2 + A.qFwd μ ε w - offset (A.a μ)) := by
    have h1 := congrArg (fun t : Three => t.2.1) hexp
    change ((A.a μ).s.step ε q).2.1 - q.2.1 =
      0 + (ζ q) ^ 2 * ((A.a μ).quadratic q).2.1 + ε * ((A.a μ).coeff ε q).2.1 at h1
    rw [hζ] at h1
    dsimp only [qFwd, q, fromHeight] at h1 ⊢
    linarith only [h1]
  exact Prod.ext hx (Prod.ext hy hz)

lemma fromHeight_joint_contDiffOn :
    ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => fromHeight (A.a p.1) p.2.1 p.2.2)
      (ball μ₀ A.δ_a ×ˢ (univ ×ˢ univ)) := by
  intro p hp
  have hoff := A.off_cd.contDiffAt (isOpen_ball.mem_nhds hp.1)
  have hx : ContDiffAt ℝ (6 : ℕ) (fun q : Λ × ℝ × Three => q.2.2.1) p :=
    contDiffAt_snd.snd.fst
  have hz : ContDiffAt ℝ (6 : ℕ) (fun q : Λ × ℝ × Three => q.2.2.2.1) p :=
    contDiffAt_snd.snd.snd.fst
  have hM : ContDiffAt ℝ (6 : ℕ) (fun q : Λ × ℝ × Three => q.2.2.2.2) p :=
    contDiffAt_snd.snd.snd.snd
  have hε : ContDiffAt ℝ (6 : ℕ) (fun q : Λ × ℝ × Three => q.2.1) p := contDiffAt_snd.fst
  have ho : ContDiffAt ℝ (6 : ℕ) (fun q : Λ × ℝ × Three => offset (A.a q.1)) p :=
    hoff.comp p contDiffAt_fst
  exact (hx.prodMk (((hx.pow 2).neg.div_const 2 |>.add (hε.mul (hM.sub ho))).prodMk hz)).contDiffWithinAt

/-- Open domain in `(μ, ε, w)` on which `fromHeight` lands inside `ball 0 r_box`. -/
def heightDom : Set (Λ × ℝ × Three) :=
  {p | p.1 ∈ ball μ₀ A.δ_a ∧ p.2.1 ∈ Ioo (-A.ε_a) A.ε_a ∧
    fromHeight (A.a p.1) p.2.1 p.2.2 ∈ ball (0 : Three) A.r_box}

lemma isOpen_heightDom : IsOpen A.heightDom := by
  have h1 : IsOpen (ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ (univ : Set Three))) :=
    isOpen_ball.prod (isOpen_Ioo.prod isOpen_univ)
  have hcont : ContinuousOn (fun p : Λ × ℝ × Three => fromHeight (A.a p.1) p.2.1 p.2.2)
      (ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ univ)) :=
    (A.fromHeight_joint_contDiffOn.continuousOn).mono (prod_mono subset_rfl (prod_mono (subset_univ _) subset_rfl))
  have heq : A.heightDom = (ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ univ)) ∩
      (fun p : Λ × ℝ × Three => fromHeight (A.a p.1) p.2.1 p.2.2) ⁻¹' ball 0 A.r_box := by
    ext p; simp [heightDom, and_assoc]
  rw [heq]; exact hcont.isOpen_inter_preimage h1 isOpen_ball

lemma pFwd_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => A.pFwd p.1 p.2.1 p.2.2) A.heightDom := by
  intro p hp
  have hfh := A.fromHeight_joint_contDiffOn.contDiffAt
    ((isOpen_ball.prod (isOpen_univ.prod isOpen_univ)).mem_nhds ⟨hp.1, mem_univ _, mem_univ _⟩)
  have harg_c : (p.1, p.2.1, fromHeight (A.a p.1) p.2.1 p.2.2) ∈
      ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball 0 A.r_box) := ⟨hp.1, hp.2.1, hp.2.2⟩
  have hc := (A.coeff_cd.contDiffAt ((isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)).mem_nhds harg_c)).comp p
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hfh))
  have hq := (A.quad_cd.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hp.1, hp.2.2⟩)).comp p
    (contDiffAt_fst.prodMk hfh)
  have hM' := contDiffAt_snd.snd.snd.snd.sub ((A.off_cd.contDiffAt (isOpen_ball.mem_nhds hp.1)).comp p contDiffAt_fst)
  have hb := (b_contDiff.of_le (by simp : ((6 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp p contDiffAt_snd.snd.fst
  exact (((hb.mul hM').add hc.fst).add ((contDiffAt_snd.fst.mul (hM'.pow 2)).mul hq.fst)).contDiffWithinAt

lemma gFwd_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => A.gFwd p.1 p.2.1 p.2.2) A.heightDom := by
  intro p hp
  have hfh := A.fromHeight_joint_contDiffOn.contDiffAt
    ((isOpen_ball.prod (isOpen_univ.prod isOpen_univ)).mem_nhds ⟨hp.1, mem_univ _, mem_univ _⟩)
  have harg_c : (p.1, p.2.1, fromHeight (A.a p.1) p.2.1 p.2.2) ∈
      ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball 0 A.r_box) := ⟨hp.1, hp.2.1, hp.2.2⟩
  have hc := (A.coeff_cd.contDiffAt ((isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)).mem_nhds harg_c)).comp p
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hfh))
  have hq := (A.quad_cd.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hp.1, hp.2.2⟩)).comp p
    (contDiffAt_fst.prodMk hfh)
  have hM' := contDiffAt_snd.snd.snd.snd.sub ((A.off_cd.contDiffAt (isOpen_ball.mem_nhds hp.1)).comp p contDiffAt_fst)
  exact (hc.snd.snd.add ((contDiffAt_snd.fst.mul (hM'.pow 2)).mul hq.snd.snd)).contDiffWithinAt

lemma qFwd_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2) A.heightDom := by
  intro p hp
  have hfh := A.fromHeight_joint_contDiffOn.contDiffAt
    ((isOpen_ball.prod (isOpen_univ.prod isOpen_univ)).mem_nhds ⟨hp.1, mem_univ _, mem_univ _⟩)
  have harg_c : (p.1, p.2.1, fromHeight (A.a p.1) p.2.1 p.2.2) ∈
      ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball 0 A.r_box) := ⟨hp.1, hp.2.1, hp.2.2⟩
  have hc := (A.coeff_cd.contDiffAt ((isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)).mem_nhds harg_c)).comp p
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hfh))
  have hq := (A.quad_cd.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hp.1, hp.2.2⟩)).comp p
    (contDiffAt_fst.prodMk hfh)
  have hM' := contDiffAt_snd.snd.snd.snd.sub ((A.off_cd.contDiffAt (isOpen_ball.mem_nhds hp.1)).comp p contDiffAt_fst)
  have hpf := A.pFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hp)
  exact (((hc.snd.fst.add ((contDiffAt_snd.fst.mul (hM'.pow 2)).mul hq.snd.fst)).add
    (contDiffAt_snd.snd.fst.mul hpf)).add
    ((contDiffAt_snd.fst.mul (hpf.pow 2)).div_const 2)).contDiffWithinAt

lemma Fh_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => A.Fh p.1 p.2.1 p.2.2) A.heightDom := by
  intro p hp
  have h1 := contDiffAt_snd.snd.fst.add (contDiffAt_snd.fst.mul (A.pFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hp)))
  have h2 := contDiffAt_snd.snd.snd.fst.add (contDiffAt_snd.fst.mul (A.gFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hp)))
  have h3 := contDiffAt_snd.snd.snd.snd.add (A.qFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hp))
  exact (h1.prodMk (h2.prodMk h3)).contDiffWithinAt

lemma pFwd_zero (μ : Λ) (M : ℝ) : A.pFwd μ 0 (0, 0, M) = M := by
  have h0 : fromHeight (A.a μ) 0 (0, 0, M) = layer 0 := by simp [fromHeight, layer]
  simp [pFwd, h0, b_zero, offset, values]

lemma gFwd_zero (μ : Λ) (M : ℝ) : A.gFwd μ 0 (0, 0, M) = v (A.a μ) := by
  have h0 : fromHeight (A.a μ) 0 (0, 0, M) = layer 0 := by simp [fromHeight, layer]
  simp [gFwd, h0, v, values]

lemma qFwd_zero_plane (μ : Λ) (p : Plane) (M : ℝ) :
    A.qFwd μ 0 (p.1, p.2, M) = (values (A.a μ) p).2.1 + p.1 * A.pFwd μ 0 (p.1, p.2, M) := by
  have h0 : fromHeight (A.a μ) 0 (p.1, p.2, M) = layer p := by simp [fromHeight, layer]
  simp [qFwd, h0, values]

lemma qFwd_zero (μ : Λ) (hμ : μ ∈ ball μ₀ A.δ_a) (M : ℝ) : A.qFwd μ 0 (0, 0, M) = 0 := by
  have h := A.qFwd_zero_plane μ 0 M
  change A.qFwd μ 0 (0, 0, M) = (values (A.a μ) 0).2.1 + 0 * A.pFwd μ 0 (0, 0, M) at h
  rw [h, A.G0 μ hμ]; ring

lemma Fh_zero (μ : Λ) (hμ : μ ∈ ball μ₀ A.δ_a) (M : ℝ) : A.Fh μ 0 (0, 0, M) = (0, 0, M) := by
  simp [Fh, A.qFwd_zero μ hμ M]

/-- Exact derivative of `qFwd μ 0` at `(0, 0, M)` along `(dx, dz, dM)`. -/
lemma hasFDerivAt_qFwd_zero {μ : Λ} (hμ : μ ∈ ball μ₀ A.δ_a) (M : ℝ) :
    HasFDerivAt (fun w : Three => A.qFwd μ 0 w)
      ((M - A.aCoef μ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
       e (A.a μ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (0, 0, M) := by
  have hmem : (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), M)) ∈ A.heightDom := by
    refine ⟨hμ, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, ?_⟩
    rw [show fromHeight (A.a μ) 0 (0, 0, M) = (0 : Three) by simp [fromHeight]]
    exact mem_ball_self A.hr_box
  have hG_at : ContDiffAt ℝ (6 : ℕ) (fun p : Plane => (values (A.a μ) p).2.1) 0 := by
    have hopen_c : IsOpen (ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball (0 : Three) A.r_box)) :=
      isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
    have hmem_c : (μ, (0 : ℝ), (0 : Three)) ∈ ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball (0 : Three) A.r_box) :=
      ⟨hμ, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, mem_ball_self A.hr_box⟩
    have hc := A.coeff_cd.contDiffAt (hopen_c.mem_nhds hmem_c)
    have hlay : ContDiffAt ℝ (6 : ℕ) layer 0 :=
      (contDiff_fst.prodMk (((contDiff_fst.pow 2).neg.div_const 2).prodMk contDiff_snd)).contDiffAt
    have h0 : layer (0 : Plane) = (0 : Three) := by
      refine Prod.ext rfl (Prod.ext ?_ rfl); change -((0 : ℝ) ^ 2) / 2 = 0; norm_num
    have hin : ContDiffAt ℝ (6 : ℕ) (fun p : Plane => (μ, (0 : ℝ), layer p)) 0 :=
      contDiffAt_const.prodMk (contDiffAt_const.prodMk hlay)
    have hcat : ContDiffAt ℝ (6 : ℕ) (fun q : Λ × ℝ × Three => (A.a q.1).coeff q.2.1 q.2.2) (μ, 0, layer 0) :=
      h0.symm ▸ hc
    exact (hcat.comp (0 : Plane) hin).snd.fst
  have hG_d : HasFDerivAt (fun p : Plane => (values (A.a μ) p).2.1)
      ((-A.aCoef μ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       e (A.a μ) • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
    refine (hG_at.differentiableAt (by norm_num)).hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro ⟨dx, dz⟩
    have hsp : ((dx : ℝ), (dz : ℝ)) = dx • (1, 0) + dz • (0, 1) := by ext <;> simp
    rw [hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, A.tr_eq hμ]
    simp [e]; ring
  have hp_d : HasFDerivAt (fun w : Three => A.pFwd μ 0 w)
      (fderiv ℝ (fun w : Three => A.pFwd μ 0 w) (0, 0, M)) (0, 0, M) := by
    have hc := A.pFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hmem)
    exact ((hc.comp ((0 : ℝ), (0 : ℝ), M) (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by norm_num)).hasFDerivAt
  have hbase_d : HasFDerivAt (fun w : Three => (w.1, w.2.1))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (0, 0, M) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.prodMk
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hsum := (hG_d.comp ((0 : ℝ), (0 : ℝ), M) hbase_d).add
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.mul hp_d)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_fderiv ?_
  · exact A.qFwd_zero_plane μ (w.1, w.2.1) w.2.2
  · apply ContinuousLinearMap.ext; intro ⟨dx, dz, dM⟩
    simp [A.pFwd_zero μ M]; ring

/-! ### 3. Local `C^5` inverse `G_h`, backward increments, and `step_inv` -/

/-- Local inverse data for both `Fh` and `a.s.step`. -/
structure HeightInverseData where
  δ_inv : ℝ
  ε_inv : ℝ
  r_h : ℝ
  r_inj : ℝ
  Gh : Λ → ℝ → Three → Three
  stepInv : Λ → ℝ → Three → Three
  pInv : Λ → ℝ → Three → ℝ
  gInv : Λ → ℝ → Three → ℝ
  qInv : Λ → ℝ → Three → ℝ
  hδ_inv : 0 < δ_inv
  hδ_le : δ_inv ≤ A.δ_a
  hε_inv : 0 < ε_inv
  hε_le : ε_inv ≤ A.ε_a
  hr_h : 0 < r_h
  hr_inj : 0 < r_inj
  hr_inj_le : r_inj ≤ A.r_box
  Gh_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => Gh p.1 p.2.1 p.2.2)
    (ball μ₀ δ_inv ×ˢ (Ioo (-ε_inv) ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_h))
  pInv_cd : ContDiffOn ℝ (5 : ℕ) (fun p : Λ × ℝ × Three => pInv p.1 p.2.1 p.2.2)
    (ball μ₀ δ_inv ×ˢ (Ioo (-ε_inv) ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_h))
  gInv_cd : ContDiffOn ℝ (5 : ℕ) (fun p : Λ × ℝ × Three => gInv p.1 p.2.1 p.2.2)
    (ball μ₀ δ_inv ×ˢ (Ioo (-ε_inv) ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_h))
  qInv_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => qInv p.1 p.2.1 p.2.2)
    (ball μ₀ δ_inv ×ˢ (Ioo (-ε_inv) ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_h))
  stepInv_cd : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => stepInv p.1 p.2.1 p.2.2)
    (ball μ₀ δ_inv ×ˢ (Ioo (-ε_inv) ε_inv ×ˢ ball (0 : Three) r_inj))
  Gh_eq : ∀ μ ε w, Gh μ ε w = (w.1 - ε * pInv μ ε w, w.2.1 - ε * gInv μ ε w, w.2.2 - qInv μ ε w)
  Fh_Gh : ∀ μ ∈ ball μ₀ δ_inv, ∀ ε ∈ Ioo (-ε_inv) ε_inv, ∀ w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_h,
    (μ, ε, Gh μ ε w) ∈ A.heightDom ∧ A.Fh μ ε (Gh μ ε w) = w
  Gh_Fh : ∀ μ ∈ ball μ₀ δ_inv, ∀ ε ∈ Ioo (-ε_inv) ε_inv, ∀ w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_h,
    A.Fh μ ε w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_h → Gh μ ε (A.Fh μ ε w) = w
  step_stepInv : ∀ μ ∈ ball μ₀ δ_inv, ∀ ε ∈ Ioo (-ε_inv) ε_inv, ∀ q ∈ ball (0 : Three) r_inj,
    stepInv μ ε q ∈ ball (0 : Three) A.r_box ∧ (A.a μ).s.step ε (stepInv μ ε q) = q
  stepInv_step : ∀ μ ∈ ball μ₀ δ_inv, ∀ ε ∈ Ioo (-ε_inv) ε_inv, ∀ q ∈ ball (0 : Three) r_inj,
    (A.a μ).s.step ε q ∈ ball (0 : Three) r_inj → stepInv μ ε ((A.a μ).s.step ε q) = q
  pInv_zero : ∀ μ ∈ ball μ₀ δ_inv, ∀ M, ((0 : ℝ), (0 : ℝ), M) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_h →
    pInv μ 0 (0, 0, M) = M
  gInv_zero : ∀ μ ∈ ball μ₀ δ_inv, ∀ M, ((0 : ℝ), (0 : ℝ), M) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_h →
    gInv μ 0 (0, 0, M) = v (A.a μ)
  qInv_zero : ∀ μ ∈ ball μ₀ δ_inv, ∀ M, ((0 : ℝ), (0 : ℝ), M) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_h →
    qInv μ 0 (0, 0, M) = 0
  qInv_zero_fderiv : ∀ μ ∈ ball μ₀ δ_inv, ∀ M, ((0 : ℝ), (0 : ℝ), M) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_h →
    HasFDerivAt (fun w : Three => qInv μ 0 w)
      ((M - A.aCoef μ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
       e (A.a μ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (0, 0, M)

/-- Construct local `C^5` inverses of `Fh` and `a.s.step` via `parametric_localInverse`
and `C^4` backward increments via `hadamardDiv`. -/
lemma exists_heightInverse : Nonempty (A.HeightInverseData) := by
  have hμ0 : μ₀ ∈ ball μ₀ A.δ_a := mem_ball_self A.hδ_a
  have hmem0 : (μ₀, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)) ∈ A.heightDom := by
    refine ⟨hμ0, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, ?_⟩
    rw [show fromHeight (A.a μ₀) 0 (0, 0, A.k_loc μ₀) = (0 : Three) by simp [fromHeight]]
    exact mem_ball_self A.hr_box
  have hFh_at : ContDiffAt ℝ (6 : ℕ) (fun q : (Λ × ℝ) × Three => A.Fh q.1.1 q.1.2 q.2)
      ((μ₀, 0), (0, 0, A.k_loc μ₀)) :=
    (A.Fh_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hmem0)).comp ((μ₀, 0), (0, 0, A.k_loc μ₀))
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  have hFh_fd : HasFDerivAt (fun w : Three => A.Fh μ₀ 0 w)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
         ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
          ((A.k_loc μ₀ - A.aCoef μ₀) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
           e (A.a μ₀) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))))
      (0, 0, A.k_loc μ₀) := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := ((0 : ℝ), (0 : ℝ), A.k_loc μ₀))
    have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      (x := ((0 : ℝ), (0 : ℝ), A.k_loc μ₀))
    have h3 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      (x := ((0 : ℝ), (0 : ℝ), A.k_loc μ₀))).add (A.hasFDerivAt_qFwd_zero hμ0 (A.k_loc μ₀))
    exact (h1.prodMk (h2.prodMk h3)).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [Fh])
  have hFh_bij : Function.Bijective (fderiv ℝ (fun w : Three => A.Fh μ₀ 0 w) (0, 0, A.k_loc μ₀)) := by
    rw [hFh_fd.fderiv]
    constructor
    · intro ⟨x₁, z₁, m₁⟩ ⟨x₂, z₂, m₂⟩ h
      have hx : x₁ = x₂ := congrArg Prod.fst h
      have hz : z₁ = z₂ := congrArg (fun t : Three => t.2.1) h
      have hm := congrArg (fun t : Three => t.2.2) h
      change m₁ + ((A.k_loc μ₀ - A.aCoef μ₀) * x₁ + e (A.a μ₀) * z₁) =
        m₂ + ((A.k_loc μ₀ - A.aCoef μ₀) * x₂ + e (A.a μ₀) * z₂) at hm
      subst hx hz
      exact Prod.ext rfl (Prod.ext rfl (by linarith only [hm]))
    · intro ⟨x, z, m⟩
      refine ⟨(x, z, m - ((A.k_loc μ₀ - A.aCoef μ₀) * x + e (A.a μ₀) * z)), ?_⟩
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change (m - ((A.k_loc μ₀ - A.aCoef μ₀) * x + e (A.a μ₀) * z)) +
        ((A.k_loc μ₀ - A.aCoef μ₀) * x + e (A.a μ₀) * z) = m
      ring
  obtain ⟨G_raw, δ_p1, δ_x1, δ_y1, hδp1, hδx1, hδy1, hG_cd, _, hFG, hGF⟩ :=
    parametric_localInverse (m := 6) (by omega) hFh_at hFh_bij
  have hFh0_eq : A.Fh μ₀ 0 (0, 0, A.k_loc μ₀) = (0, 0, A.k_loc μ₀) := A.Fh_zero μ₀ hμ0 _
  rw [hFh0_eq] at hG_cd hFG hGF
  -- Local inverse of `a.s.step` at `((μ₀, 0), 0)`
  have hstep_at : ContDiffAt ℝ (6 : ℕ) (fun q : (Λ × ℝ) × Three => (A.a q.1.1).s.step q.1.2 q.2)
      ((μ₀, 0), 0) :=
    (A.step_cd.contDiffAt ((isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)).mem_nhds
      ⟨hμ0, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, mem_ball_self A.hr_box⟩)).comp ((μ₀, 0), 0)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  have hstep_fd : HasFDerivAt (fun q : Three => (A.a μ₀).s.step 0 q)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
         ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
      0 := by
    have hq_cd : ContDiffAt ℝ (2 : ℕ) (A.a μ₀).quadratic 0 :=
      ((A.quad_cd.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hμ0, mem_ball_self A.hr_box⟩)).comp 0
        (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_num)
    have hζ_d : HasFDerivAt ζ ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 := by
      have hx : HasFDerivAt (fun q : Three => q.1 ^ 2 / 2) (0 : Three →L[ℝ] ℝ) 0 := by
        have h := (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := (0 : Three))).pow 2).mul_const ((2 : ℝ)⁻¹)
        exact (h.congr_of_eventuallyEq (Eventually.of_forall fun q => by change q.1 ^ 2 * 2⁻¹ = q.1 ^ 2 / 2; ring)).congr_fderiv
          (ContinuousLinearMap.ext fun v => by simp)
      exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.add hx).congr_fderiv
        (by simp)
    have hb_d : HasFDerivAt (fun q : Three => b q.1 * ζ q)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 := by
      have h1 := ((b_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp
        (0 : Three) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
      refine (h1.mul hζ_d).congr_fderiv (ContinuousLinearMap.ext fun v => by
        change b 0 * v.2.1 + ζ 0 * _ = v.2.1; simp [ζ, b_zero])
    have hz2_d : HasFDerivAt (fun q : Three => (ζ q) ^ 2 • (A.a μ₀).quadratic q) (0 : Three →L[ℝ] Three) 0 := by
      have h1 := hζ_d.pow 2
      have h2 := (hq_cd.differentiableAt (by norm_num)).hasFDerivAt
      refine (h1.smul h2).congr_fderiv (ContinuousLinearMap.ext fun v => by
        have hz0 : ζ 0 = 0 := by simp [ζ]
        simp [hz0])
    have hsum := (hasFDerivAt_id (0 : Three)).add
      ((hb_d.prodMk ((hasFDerivAt_const (0 : ℝ) (0 : Three)).prodMk (hasFDerivAt_const (0 : ℝ) (0 : Three)))).add hz2_d)
    have hev : (fun q : Three => (A.a μ₀).s.step 0 q) =ᶠ[𝓝 0]
        fun q : Three => q + ((b q.1 * ζ q, 0, 0) + (ζ q) ^ 2 • (A.a μ₀).quadratic q) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self A.hr_box)] with q hq
      have h := (A.exp_spec μ₀ hμ0 0 ⟨le_rfl, A.hε_a⟩).2 q hq
      rw [zero_smul, add_zero] at h
      exact eq_add_of_sub_eq' h
    refine (hsum.congr_of_eventuallyEq hev).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro ⟨dx, dy, dz⟩
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have hstep_bij : Function.Bijective (fderiv ℝ (fun q : Three => (A.a μ₀).s.step 0 q) 0) := by
    rw [hstep_fd.fderiv]
    constructor
    · intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
      have h1 : x₁ + y₁ = x₂ + y₂ := congrArg Prod.fst h
      have h2 : y₁ = y₂ := congrArg (fun t : Three => t.2.1) h
      have h3 : z₁ = z₂ := congrArg (fun t : Three => t.2.2) h
      exact Prod.ext (by linarith only [h1, h2]) (Prod.ext h2 h3)
    · intro ⟨x, y, z⟩
      exact ⟨(x - y, y, z), Prod.ext (by change (x - y) + y = x; ring) (Prod.ext rfl rfl)⟩
  obtain ⟨S_raw, δ_p2, δ_x2, δ_y2, hδp2, hδx2, hδy2, hS_cd, _, hSS, hSS'⟩ :=
    parametric_localInverse (m := 6) (by omega) hstep_at hstep_bij
  have hstep0_eq : (A.a μ₀).s.step 0 0 = 0 := by
    have h := (A.exp_spec μ₀ hμ0 0 ⟨le_rfl, A.hε_a⟩).2 0 (mem_ball_self A.hr_box)
    simp only [ζ, zero_smul, add_zero] at h
    have h0 : (b (0 : Three).1 * ((0 : Three).2.1 + (0 : Three).1 ^ 2 / 2), (0 : ℝ), (0 : ℝ)) +
        ((0 : Three).2.1 + (0 : Three).1 ^ 2 / 2) ^ 2 • (A.a μ₀).quadratic 0 = (0 : Three) := by
      simp
    rw [h0] at h; exact sub_eq_zero.mp h
  rw [hstep0_eq] at hS_cd hSS hSS'
  -- Shrink radius so `Gh` stays inside `heightDom` and `stepInv` stays inside `ball 0 r_box`
  have hG_cont0 : ContinuousAt (fun q : (Λ × ℝ) × Three => (q.1.1, q.1.2, G_raw q))
      ((μ₀, (0 : ℝ)), ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)) :=
    continuousAt_fst.fst.prodMk (continuousAt_fst.snd.prodMk
      (hG_cd.continuousOn.continuousAt
        ((Metric.isOpen_ball (x := (μ₀, (0 : ℝ))) (ε := δ_p1)).prod
          (Metric.isOpen_ball (x := ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)) (ε := δ_y1)) |>.mem_nhds
          ⟨mem_ball_self hδp1, mem_ball_self hδy1⟩)))
  obtain ⟨δ_hd, hδ_hd, hhd_sub⟩ := Metric.eventually_nhds_iff.mp
    (hG_cont0.eventually (A.isOpen_heightDom.mem_nhds (by
      have hG0 : G_raw ((μ₀, (0 : ℝ)), ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)) = ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) := by
        have := hGF (μ₀, (0 : ℝ)) (mem_ball_self hδp1) ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) (mem_ball_self hδx1)
          (by change A.Fh μ₀ 0 (0, 0, A.k_loc μ₀) ∈ _; rw [hFh0_eq]; exact mem_ball_self hδy1)
        change G_raw ((μ₀, (0 : ℝ)), A.Fh μ₀ 0 (0, 0, A.k_loc μ₀)) = _ at this
        rwa [hFh0_eq] at this
      simpa [hG0] using hmem0)))
  let δ_inv := min A.δ_a (min δ_p1 (min δ_p2 (δ_hd / 2)))
  let ε_inv := min A.ε_a (min δ_p1 (min δ_p2 (δ_hd / 2)))
  let r_h := min δ_x1 (min δ_y1 (δ_hd / 2))
  let r_inj := min A.r_box (min δ_x2 δ_y2)
  have hδ_inv : 0 < δ_inv := lt_min A.hδ_a (lt_min hδp1 (lt_min hδp2 (half_pos hδ_hd)))
  have hε_inv : 0 < ε_inv := lt_min A.hε_a (lt_min hδp1 (lt_min hδp2 (half_pos hδ_hd)))
  have hr_h : 0 < r_h := lt_min hδx1 (lt_min hδy1 (half_pos hδ_hd))
  have hr_inj : 0 < r_inj := lt_min A.hr_box (lt_min hδx2 hδy2)
  -- Wait: `stepInv` needs to land in `ball 0 r_box`, so shrink `r_inj` using continuity at 0
  have hS0 : S_raw ((μ₀, (0 : ℝ)), (0 : Three)) = (0 : Three) := by
    have := hSS' (μ₀, (0 : ℝ)) (mem_ball_self hδp2) (0 : Three) (mem_ball_self hδx2)
      (by rw [show A.a ((μ₀, (0 : ℝ)), (0 : Three)).1.1 = A.a μ₀ from rfl]; change (A.a μ₀).s.step 0 0 ∈ _; rw [hstep0_eq]; exact mem_ball_self hδy2)
    change S_raw ((μ₀, (0 : ℝ)), (A.a μ₀).s.step 0 0) = 0 at this
    rwa [hstep0_eq] at this
  have hS_cont0 : ContinuousAt S_raw ((μ₀, (0 : ℝ)), (0 : Three)) :=
    hS_cd.continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self hδp2, mem_ball_self hδy2⟩)
  obtain ⟨δ_sb, hδ_sb, hsb_sub⟩ := Metric.eventually_nhds_iff.mp
    (hS_cont0.eventually (isOpen_ball.mem_nhds (by rw [hS0]; exact mem_ball_self A.hr_box)))
  let δ_inv' := min δ_inv (δ_sb / 2)
  let ε_inv' := min ε_inv (δ_sb / 2)
  let r_inj' := min r_inj (δ_sb / 2)
  have hδ_inv' : 0 < δ_inv' := lt_min hδ_inv (half_pos hδ_sb)
  have hε_inv' : 0 < ε_inv' := lt_min hε_inv (half_pos hδ_sb)
  have hr_inj' : 0 < r_inj' := lt_min hr_inj (half_pos hδ_sb)
  let w₀ : Three := (0, 0, A.k_loc μ₀)
  let Gh : Λ → ℝ → Three → Three := fun μ ε w => G_raw ((μ, ε), w)
  let stepInv : Λ → ℝ → Three → Three := fun μ ε q => S_raw ((μ, ε), q)
  let pInv : Λ → ℝ → Three → ℝ := fun μ ε w =>
    -hadamardDiv (fun p : (Λ × Three) × ℝ => (Gh p.1.1 p.2 p.1.2).1 - p.1.2.1) ((μ, w), ε)
  let gInv : Λ → ℝ → Three → ℝ := fun μ ε w =>
    -hadamardDiv (fun p : (Λ × Three) × ℝ => (Gh p.1.1 p.2 p.1.2).2.1 - p.1.2.2.1) ((μ, w), ε)
  let qInv : Λ → ℝ → Three → ℝ := fun μ ε w => w.2.2 - (Gh μ ε w).2.2
  have hdom_G : ∀ μ ∈ ball μ₀ δ_inv', ∀ ε ∈ Ioo (-ε_inv') ε_inv',
      ∀ w ∈ ball w₀ r_h,
      (μ, ε) ∈ ball (μ₀, (0 : ℝ)) δ_p1 ∧ w ∈ ball w₀ δ_y1 ∧
      dist ((μ, ε), w) ((μ₀, (0 : ℝ)), w₀) < δ_hd := fun μ hμ ε hε w hw => by
    have hμ_d : dist μ μ₀ < δ_inv := (mem_ball.mp hμ).trans_le (min_le_left _ _)
    have hε_d : |ε| < ε_inv := (abs_lt.mpr hε).trans_le (min_le_left _ _)
    have h1 : (μ, ε) ∈ ball (μ₀, (0 : ℝ)) δ_p1 := by
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (hμ_d.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        (hε_d.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : w ∈ ball w₀ δ_y1 :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw
    have h3 : dist ((μ, ε), w) ((μ₀, (0 : ℝ)), w₀) < δ_hd := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt
        (max_lt
          ((hμ_d.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans (half_lt_self hδ_hd))
          ((hε_d.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans (half_lt_self hδ_hd)))
        (((mem_ball.mp hw).trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans (half_lt_self hδ_hd))
    exact ⟨h1, h2, h3⟩
  have hopen_G : IsOpen (ball μ₀ δ_inv' ×ˢ (Ioo (-ε_inv') ε_inv' ×ˢ ball w₀ r_h)) :=
    isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
  have hGh_cd' : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => Gh p.1 p.2.1 p.2.2)
      (ball μ₀ δ_inv' ×ˢ (Ioo (-ε_inv') ε_inv' ×ˢ ball w₀ r_h)) := fun p hp => by
    obtain ⟨h1, h2, _⟩ := hdom_G p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
    exact ((hG_cd.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨h1, h2⟩)).comp p
      ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)).contDiffWithinAt
  have hG_at : ∀ q, q ∈ ball μ₀ δ_inv' ×ˢ (Ioo (-ε_inv') ε_inv' ×ˢ ball w₀ r_h) →
      ContDiffAt ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => Gh p.1 p.2.1 p.2.2) q := fun q hq =>
    hGh_cd'.contDiffAt (hopen_G.mem_nhds hq)
  have hpInv_cd' : ContDiffOn ℝ (5 : ℕ) (fun p : Λ × ℝ × Three => pInv p.1 p.2.1 p.2.2)
      (ball μ₀ δ_inv' ×ˢ (Ioo (-ε_inv') ε_inv' ×ˢ ball w₀ r_h)) := by
    have hU : IsOpen (ball μ₀ δ_inv' ×ˢ ball w₀ r_h) := isOpen_ball.prod isOpen_ball
    have hfun : ContDiffOn ℝ (6 : ℕ)
        (fun q : (Λ × Three) × ℝ => (Gh q.1.1 q.2 q.1.2).1 - q.1.2.1)
        ((ball μ₀ δ_inv' ×ˢ ball w₀ r_h) ×ˢ Ioo (-ε_inv') ε_inv') := fun q hq => by
      have hc := hG_at (q.1.1, q.2, q.1.2) ⟨hq.1.1, hq.2, hq.1.2⟩
      exact ((hc.comp q (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))).fst.sub
        contDiffAt_fst.snd.fst).contDiffWithinAt
    have hhd := hadamardDiv_contDiffOn (m := 5) hU hε_inv' hfun
    intro p hp
    exact ((hhd.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds ⟨⟨hp.1, hp.2.2⟩, hp.2.1⟩)).comp p
      ((contDiffAt_fst.prodMk contDiffAt_snd.snd).prodMk contDiffAt_snd.fst)).neg.contDiffWithinAt
  have hgInv_cd' : ContDiffOn ℝ (5 : ℕ) (fun p : Λ × ℝ × Three => gInv p.1 p.2.1 p.2.2)
      (ball μ₀ δ_inv' ×ˢ (Ioo (-ε_inv') ε_inv' ×ˢ ball w₀ r_h)) := by
    have hU : IsOpen (ball μ₀ δ_inv' ×ˢ ball w₀ r_h) := isOpen_ball.prod isOpen_ball
    have hfun : ContDiffOn ℝ (6 : ℕ)
        (fun q : (Λ × Three) × ℝ => (Gh q.1.1 q.2 q.1.2).2.1 - q.1.2.2.1)
        ((ball μ₀ δ_inv' ×ˢ ball w₀ r_h) ×ˢ Ioo (-ε_inv') ε_inv') := fun q hq => by
      have hc := hG_at (q.1.1, q.2, q.1.2) ⟨hq.1.1, hq.2, hq.1.2⟩
      exact ((hc.comp q (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))).snd.fst.sub
        contDiffAt_fst.snd.snd.fst).contDiffWithinAt
    have hhd := hadamardDiv_contDiffOn (m := 5) hU hε_inv' hfun
    intro p hp
    exact ((hhd.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds ⟨⟨hp.1, hp.2.2⟩, hp.2.1⟩)).comp p
      ((contDiffAt_fst.prodMk contDiffAt_snd.snd).prodMk contDiffAt_snd.fst)).neg.contDiffWithinAt
  have hqInv_cd' : ContDiffOn ℝ (6 : ℕ) (fun p : Λ × ℝ × Three => qInv p.1 p.2.1 p.2.2)
      (ball μ₀ δ_inv' ×ˢ (Ioo (-ε_inv') ε_inv' ×ˢ ball w₀ r_h)) := fun p hp =>
    (contDiffAt_snd.snd.snd.snd.sub (hG_at p hp).snd.snd).contDiffWithinAt
  have hGh_zero_base : ∀ μ ∈ ball μ₀ δ_inv', ∀ w ∈ ball w₀ r_h,
      (Gh μ 0 w).1 = w.1 ∧ (Gh μ 0 w).2.1 = w.2.1 := fun μ hμ w hw => by
    obtain ⟨h1, h2, _⟩ := hdom_G μ hμ 0 ⟨neg_lt_zero.mpr hε_inv', hε_inv'⟩ w hw
    have h := (hFG (μ, 0) h1 w h2).2
    have hx : (Gh μ 0 w).1 = w.1 := by
      have h' := congrArg Prod.fst h
      change (Gh μ 0 w).1 + 0 * A.pFwd μ 0 (Gh μ 0 w) = w.1 at h'
      linarith only [h']
    have hz : (Gh μ 0 w).2.1 = w.2.1 := by
      have h' := congrArg (fun t : Three => t.2.1) h
      change (Gh μ 0 w).2.1 + 0 * A.gFwd μ 0 (Gh μ 0 w) = w.2.1 at h'
      linarith only [h']
    exact ⟨hx, hz⟩
  have hGh_eq_on : ∀ μ ∈ ball μ₀ δ_inv', ∀ ε ∈ Ioo (-ε_inv') ε_inv',
      ∀ w ∈ ball w₀ r_h,
      Gh μ ε w = (w.1 - ε * pInv μ ε w, w.2.1 - ε * gInv μ ε w, w.2.2 - qInv μ ε w) := by
    intro μ hμ ε hε w hw
    have hU : IsOpen (ball μ₀ δ_inv' ×ˢ ball w₀ r_h) := isOpen_ball.prod isOpen_ball
    have h1 := hadamardDiv_mul hU hε_inv'
      (f := fun q : (Λ × Three) × ℝ => (Gh q.1.1 q.2 q.1.2).1 - q.1.2.1)
      (fun q hq => ((hG_at (q.1.1, q.2, q.1.2) ⟨hq.1.1, hq.2, hq.1.2⟩).comp q
        (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))).fst.sub
        contDiffAt_fst.snd.fst |>.of_le (by norm_num) |>.contDiffWithinAt)
      (fun x hx => sub_eq_zero.mpr (hGh_zero_base x.1 hx.1 x.2 hx.2).1)
      (p := ((μ, w), ε)) ⟨⟨hμ, hw⟩, hε⟩
    have h2 := hadamardDiv_mul hU hε_inv'
      (f := fun q : (Λ × Three) × ℝ => (Gh q.1.1 q.2 q.1.2).2.1 - q.1.2.2.1)
      (fun q hq => ((hG_at (q.1.1, q.2, q.1.2) ⟨hq.1.1, hq.2, hq.1.2⟩).comp q
        (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))).snd.fst.sub
        contDiffAt_fst.snd.snd.fst |>.of_le (by norm_num) |>.contDiffWithinAt)
      (fun x hx => sub_eq_zero.mpr (hGh_zero_base x.1 hx.1 x.2 hx.2).2)
      (p := ((μ, w), ε)) ⟨⟨hμ, hw⟩, hε⟩
    simp only [smul_eq_mul] at h1 h2
    exact Prod.ext (by dsimp [pInv]; linarith only [h1])
      (Prod.ext (by dsimp [gInv]; linarith only [h2]) (by dsimp [qInv]; ring))
  have hGh_M_zero : ∀ μ ∈ ball μ₀ δ_inv', ∀ M, ((0 : ℝ), (0 : ℝ), M) ∈ ball w₀ r_h →
      Gh μ 0 (0, 0, M) = (0, 0, M) := fun μ hμ M hM => by
    obtain ⟨h1, h2, _⟩ := hdom_G μ hμ 0 ⟨neg_lt_zero.mpr hε_inv', hε_inv'⟩ (0, 0, M) hM
    have h := (hFG (μ, 0) h1 (0, 0, M) h2).2
    have h12 := hGh_zero_base μ hμ (0, 0, M) hM
    have hμa : μ ∈ ball μ₀ A.δ_a := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hμ
    have h3 : (Gh μ 0 (0, 0, M)).2.2 + A.qFwd μ 0 (Gh μ 0 (0, 0, M)) = M :=
      congrArg (fun t : Three => t.2.2) h
    have hGq : Gh μ 0 (0, 0, M) = (0, 0, (Gh μ 0 (0, 0, M)).2.2) :=
      Prod.ext h12.1 (Prod.ext h12.2 rfl)
    rw [hGq, A.qFwd_zero μ hμa, add_zero] at h3
    rw [hGq, h3]
  have hqInv_zero_eq : ∀ μ ∈ ball μ₀ δ_inv', ∀ M, ((0 : ℝ), (0 : ℝ), M) ∈ ball w₀ r_h →
      qInv μ 0 (0, 0, M) = 0 := fun μ hμ M hM => by
    simp [qInv, hGh_M_zero μ hμ M hM]
  have hqInv_zero_fd : ∀ μ ∈ ball μ₀ δ_inv', ∀ M, ((0 : ℝ), (0 : ℝ), M) ∈ ball w₀ r_h →
      HasFDerivAt (fun w : Three => qInv μ 0 w)
        ((M - A.aCoef μ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
         e (A.a μ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        (0, 0, M) := fun μ hμ M hM => by
    have hμa : μ ∈ ball μ₀ A.δ_a := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hμ
    have hG_at : ContDiffAt ℝ (6 : ℕ) (fun w : Three => Gh μ 0 w) (0, 0, M) :=
      (hGh_cd'.contDiffAt (hopen_G.mem_nhds ⟨hμ, ⟨neg_lt_zero.mpr hε_inv', hε_inv'⟩, hM⟩)).comp (0, 0, M)
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    have hG0 := hGh_M_zero μ hμ M hM
    have hq_d : HasFDerivAt (fun w : Three => A.qFwd μ 0 w)
        ((M - A.aCoef μ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
         e (A.a μ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        (Gh μ 0 (0, 0, M)) := hG0.symm ▸ A.hasFDerivAt_qFwd_zero hμa M
    have hcomp := hq_d.comp (0, 0, M) (hG_at.differentiableAt (by norm_num)).hasFDerivAt
    have hev : (fun w : Three => qInv μ 0 w) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ), M)] fun w => A.qFwd μ 0 (Gh μ 0 w) := by
      filter_upwards [isOpen_ball.mem_nhds hM] with w hw
      obtain ⟨h1, h2, _⟩ := hdom_G μ hμ 0 ⟨neg_lt_zero.mpr hε_inv', hε_inv'⟩ w hw
      have h3 := congrArg (fun t : Three => t.2.2) (hFG (μ, 0) h1 w h2).2
      change (Gh μ 0 w).2.2 + A.qFwd μ 0 (Gh μ 0 w) = w.2.2 at h3
      dsimp only [qInv]; linarith only [h3]
    refine (hcomp.congr_of_eventuallyEq hev).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    have hbase_d : ∀ᶠ w in 𝓝 ((0 : ℝ), (0 : ℝ), M), (Gh μ 0 w).1 = w.1 ∧ (Gh μ 0 w).2.1 = w.2.1 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hM) fun w hw => hGh_zero_base μ hμ w hw
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp ((0 : ℝ), (0 : ℝ), M)
      (hG_at.differentiableAt (by norm_num)).hasFDerivAt).unique
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.congr_of_eventuallyEq (hbase_d.mono fun _ h => h.1))
    have h2 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp
      ((0 : ℝ), (0 : ℝ), M) (hG_at.differentiableAt (by norm_num)).hasFDerivAt).unique
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.congr_of_eventuallyEq
        (hbase_d.mono fun _ h => h.2))
    have hv1 : (fderiv ℝ (Gh μ 0) (0, 0, M) v).1 = v.1 := congrArg (fun T => T v) h1
    have hv2 : (fderiv ℝ (Gh μ 0) (0, 0, M) v).2.1 = v.2.1 := congrArg (fun T => T v) h2
    change (M - A.aCoef μ) * (fderiv ℝ (Gh μ 0) (0, 0, M) v).1 +
      e (A.a μ) * (fderiv ℝ (Gh μ 0) (0, 0, M) v).2.1 =
      (M - A.aCoef μ) * v.1 + e (A.a μ) * v.2.1
    rw [hv1, hv2]
  have hpInv_zero_eq : ∀ μ ∈ ball μ₀ δ_inv', ∀ M, ((0 : ℝ), (0 : ℝ), M) ∈ ball w₀ r_h →
      pInv μ 0 (0, 0, M) = M := fun μ hμ M hM => by
    have hG_at0 : ContDiffAt ℝ (6 : ℕ) (fun ε : ℝ => Gh μ ε (0, 0, M)) 0 :=
      (hG_at (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), M)) ⟨hμ, ⟨neg_lt_zero.mpr hε_inv', hε_inv'⟩, hM⟩).comp 0
        (f := fun ε : ℝ => (μ, ε, ((0 : ℝ), (0 : ℝ), M)))
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
    have hd1 : deriv (fun ε : ℝ => (Gh μ ε (0, 0, M)).1) 0 = -pInv μ 0 (0, 0, M) := by
      have hp : pInv μ 0 (0, 0, M) = -fderiv ℝ (fun p : (Λ × Three) × ℝ => (Gh p.1.1 p.2 p.1.2).1 - p.1.2.1)
          ((μ, (0, 0, M)), 0) (0, 1) := by
        simp [pInv, hadamardDiv]
      rw [hp, neg_neg]
      have hfull := (hG_at (μ, 0, ((0 : ℝ), (0 : ℝ), M)) ⟨hμ, ⟨neg_lt_zero.mpr hε_inv', hε_inv'⟩, hM⟩).differentiableAt (by norm_num)
      let p0 : (Λ × Three) × ℝ := ((μ, ((0 : ℝ), (0 : ℝ), M)), (0 : ℝ))
      let hf1 := hasFDerivAt_fst (𝕜 := ℝ) (E := Λ × Three) (F := ℝ) (p := p0)
      let hf2 := hasFDerivAt_snd (𝕜 := ℝ) (E := Λ × Three) (F := ℝ) (p := p0)
      have hin := hf1.fst.prodMk (hf2.prodMk hf1.snd)
      have hsub_d := (hfull.hasFDerivAt.comp p0 hin).fst.sub hf1.snd.fst
      have hε_d : HasDerivAt (fun ε : ℝ => (Gh μ ε (0, 0, M)).1)
          (fderiv ℝ (fun p : (Λ × Three) × ℝ => (Gh p.1.1 p.2 p.1.2).1 - p.1.2.1)
            ((μ, (0, 0, M)), 0) (0, 1)) 0 := by
        have hcomp := (hsub_d.comp_hasDerivAt 0
          ((hasDerivAt_const (0 : ℝ) (μ, ((0 : ℝ), (0 : ℝ), M))).prodMk (hasDerivAt_id' 0)))
        rw [← hsub_d.fderiv] at hcomp
        exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun ε => by simp)
      exact hε_d.deriv
    have hd2 : deriv (fun ε : ℝ => (Gh μ ε (0, 0, M)).1) 0 = -M := by
      have hev : (fun ε : ℝ => (Gh μ ε (0, 0, M)).1) =ᶠ[𝓝 0]
          fun ε => -ε * A.pFwd μ ε (Gh μ ε (0, 0, M)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε_inv', hε_inv'⟩] with ε hε
        obtain ⟨h1, h2, _⟩ := hdom_G μ hμ ε hε (0, 0, M) hM
        have h := congrArg Prod.fst (hFG (μ, ε) h1 (0, 0, M) h2).2
        change (Gh μ ε (0, 0, M)).1 + ε * A.pFwd μ ε (Gh μ ε (0, 0, M)) = 0 at h
        linarith only [h]
      have hp_c : ContinuousAt (fun ε : ℝ => A.pFwd μ ε (Gh μ ε (0, 0, M))) 0 := by
        obtain ⟨_, _, h3⟩ := hdom_G μ hμ 0 ⟨neg_lt_zero.mpr hε_inv', hε_inv'⟩ (0, 0, M) hM
        have hG_c : ContinuousAt (fun ε : ℝ => (μ, ε, Gh μ ε (0, 0, M))) 0 :=
          continuousAt_const.prodMk (continuousAt_id.prodMk hG_at0.continuousAt)
        have hpc0 : ContinuousAt (fun p : Λ × ℝ × Three => A.pFwd p.1 p.2.1 p.2.2)
            (μ, (0 : ℝ), Gh μ 0 (0, 0, M)) :=
          A.pFwd_cd.continuousOn.continuousAt (A.isOpen_heightDom.mem_nhds (hhd_sub h3))
        exact hpc0.comp (f := fun ε : ℝ => (μ, ε, Gh μ ε (0, 0, M))) hG_c
      have hd : HasDerivAt (fun ε : ℝ => -ε * A.pFwd μ ε (Gh μ ε (0, 0, M)))
          (-A.pFwd μ 0 (Gh μ 0 (0, 0, M))) 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hlim : Tendsto (fun t : ℝ => -A.pFwd μ t (Gh μ t (0, 0, M))) (𝓝[≠] 0)
            (𝓝 (-A.pFwd μ 0 (Gh μ 0 (0, 0, M)))) := hp_c.neg.mono_left nhdsWithin_le_nhds
        refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
        have ht0 : t ≠ 0 := ht
        simp only [slope_def_field, zero_mul, sub_zero, neg_mul]
        field_simp [ht0]; ring
      rw [hGh_M_zero μ hμ M hM, A.pFwd_zero μ M] at hd
      exact (hd.congr_of_eventuallyEq hev).deriv
    linarith only [hd1, hd2]
  have hgInv_zero_eq : ∀ μ ∈ ball μ₀ δ_inv', ∀ M, ((0 : ℝ), (0 : ℝ), M) ∈ ball w₀ r_h →
      gInv μ 0 (0, 0, M) = v (A.a μ) := fun μ hμ M hM => by
    have hG_at0 : ContDiffAt ℝ (6 : ℕ) (fun ε : ℝ => Gh μ ε (0, 0, M)) 0 :=
      (hG_at (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), M)) ⟨hμ, ⟨neg_lt_zero.mpr hε_inv', hε_inv'⟩, hM⟩).comp 0
        (f := fun ε : ℝ => (μ, ε, ((0 : ℝ), (0 : ℝ), M)))
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
    have hd1 : deriv (fun ε : ℝ => (Gh μ ε (0, 0, M)).2.1) 0 = -gInv μ 0 (0, 0, M) := by
      have hg : gInv μ 0 (0, 0, M) = -fderiv ℝ (fun p : (Λ × Three) × ℝ => (Gh p.1.1 p.2 p.1.2).2.1 - p.1.2.2.1)
          ((μ, (0, 0, M)), 0) (0, 1) := by
        simp [gInv, hadamardDiv]
      rw [hg, neg_neg]
      have hfull := (hG_at (μ, 0, ((0 : ℝ), (0 : ℝ), M)) ⟨hμ, ⟨neg_lt_zero.mpr hε_inv', hε_inv'⟩, hM⟩).differentiableAt (by norm_num)
      let p0 : (Λ × Three) × ℝ := ((μ, ((0 : ℝ), (0 : ℝ), M)), (0 : ℝ))
      let hf1 := hasFDerivAt_fst (𝕜 := ℝ) (E := Λ × Three) (F := ℝ) (p := p0)
      let hf2 := hasFDerivAt_snd (𝕜 := ℝ) (E := Λ × Three) (F := ℝ) (p := p0)
      have hin := hf1.fst.prodMk (hf2.prodMk hf1.snd)
      have hsub_d := (hfull.hasFDerivAt.comp p0 hin).snd.fst.sub hf1.snd.snd.fst
      have hε_d : HasDerivAt (fun ε : ℝ => (Gh μ ε (0, 0, M)).2.1)
          (fderiv ℝ (fun p : (Λ × Three) × ℝ => (Gh p.1.1 p.2 p.1.2).2.1 - p.1.2.2.1)
            ((μ, (0, 0, M)), 0) (0, 1)) 0 := by
        have hcomp := (hsub_d.comp_hasDerivAt 0
          ((hasDerivAt_const (0 : ℝ) (μ, ((0 : ℝ), (0 : ℝ), M))).prodMk (hasDerivAt_id' 0)))
        rw [← hsub_d.fderiv] at hcomp
        exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun ε => by simp)
      exact hε_d.deriv
    have hd2 : deriv (fun ε : ℝ => (Gh μ ε (0, 0, M)).2.1) 0 = -v (A.a μ) := by
      have hev : (fun ε : ℝ => (Gh μ ε (0, 0, M)).2.1) =ᶠ[𝓝 0]
          fun ε => -ε * A.gFwd μ ε (Gh μ ε (0, 0, M)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε_inv', hε_inv'⟩] with ε hε
        obtain ⟨h1, h2, _⟩ := hdom_G μ hμ ε hε (0, 0, M) hM
        have h := congrArg (fun t : Three => t.2.1) (hFG (μ, ε) h1 (0, 0, M) h2).2
        change (Gh μ ε (0, 0, M)).2.1 + ε * A.gFwd μ ε (Gh μ ε (0, 0, M)) = 0 at h
        linarith only [h]
      have hg_c : ContinuousAt (fun ε : ℝ => A.gFwd μ ε (Gh μ ε (0, 0, M))) 0 := by
        obtain ⟨_, _, h3⟩ := hdom_G μ hμ 0 ⟨neg_lt_zero.mpr hε_inv', hε_inv'⟩ (0, 0, M) hM
        have hG_c : ContinuousAt (fun ε : ℝ => (μ, ε, Gh μ ε (0, 0, M))) 0 :=
          continuousAt_const.prodMk (continuousAt_id.prodMk hG_at0.continuousAt)
        have hgc0 : ContinuousAt (fun p : Λ × ℝ × Three => A.gFwd p.1 p.2.1 p.2.2)
            (μ, (0 : ℝ), Gh μ 0 (0, 0, M)) :=
          A.gFwd_cd.continuousOn.continuousAt (A.isOpen_heightDom.mem_nhds (hhd_sub h3))
        exact hgc0.comp (f := fun ε : ℝ => (μ, ε, Gh μ ε (0, 0, M))) hG_c
      have hd : HasDerivAt (fun ε : ℝ => -ε * A.gFwd μ ε (Gh μ ε (0, 0, M)))
          (-A.gFwd μ 0 (Gh μ 0 (0, 0, M))) 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hlim : Tendsto (fun t : ℝ => -A.gFwd μ t (Gh μ t (0, 0, M))) (𝓝[≠] 0)
            (𝓝 (-A.gFwd μ 0 (Gh μ 0 (0, 0, M)))) := hg_c.neg.mono_left nhdsWithin_le_nhds
        refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
        have ht0 : t ≠ 0 := ht
        simp only [slope_def_field, zero_mul, sub_zero, neg_mul]
        field_simp [ht0]; ring
      rw [hGh_M_zero μ hμ M hM, A.gFwd_zero μ M] at hd
      exact (hd.congr_of_eventuallyEq hev).deriv
    linarith only [hd1, hd2]
  exact ⟨{
    δ_inv := δ_inv'
    ε_inv := ε_inv'
    r_h := r_h
    r_inj := r_inj'
    Gh := fun μ ε w => (w.1 - ε * pInv μ ε w, w.2.1 - ε * gInv μ ε w, w.2.2 - qInv μ ε w)
    stepInv := stepInv
    pInv := pInv
    gInv := gInv
    qInv := qInv
    hδ_inv := hδ_inv'
    hδ_le := (min_le_left _ _).trans ((min_le_left _ _))
    hε_inv := hε_inv'
    hε_le := (min_le_left _ _).trans (min_le_left _ _)
    hr_h := hr_h
    hr_inj := hr_inj'
    hr_inj_le := (min_le_left _ _).trans (min_le_left _ _)
    Gh_cd := fun p hp => (hGh_cd' p hp).congr_of_eventuallyEq
      (Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hopen_G.mem_nhds hp)) fun q hq =>
        (hGh_eq_on q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).symm)
      (hGh_eq_on p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).symm
    pInv_cd := hpInv_cd'
    gInv_cd := hgInv_cd'
    qInv_cd := hqInv_cd'
    stepInv_cd := fun p hp => by
      have h1 : (p.1, p.2.1) ∈ ball (μ₀, (0 : ℝ)) δ_p2 := by
        rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
        have hμd := (mem_ball.mp hp.1).trans_le (min_le_left _ _)
        have hεd := (abs_lt.mpr hp.2.1).trans_le (min_le_left _ _)
        exact max_lt
          (hμd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          (hεd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have h2 : p.2.2 ∈ ball (0 : Three) δ_y2 :=
        ball_subset_ball ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hp.2.2
      exact ((hS_cd.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨h1, h2⟩)).comp p
        ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)).contDiffWithinAt
    Gh_eq := fun _ _ _ => rfl
    Fh_Gh := fun μ hμ ε hε w hw => by
      rw [← hGh_eq_on μ hμ ε hε w hw]
      obtain ⟨h1, h2, h3⟩ := hdom_G μ hμ ε hε w hw
      exact ⟨hhd_sub h3, (hFG (μ, ε) h1 w h2).2⟩
    Gh_Fh := fun μ hμ ε hε w hw hFw => by
      rw [← hGh_eq_on μ hμ ε hε (A.Fh μ ε w) hFw]
      obtain ⟨h1, _, _⟩ := hdom_G μ hμ ε hε w hw
      have hwx : w ∈ ball (0, 0, A.k_loc μ₀) δ_x1 := ball_subset_ball (min_le_left _ _) hw
      have hFy : A.Fh μ ε w ∈ ball (0, 0, A.k_loc μ₀) δ_y1 :=
        ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hFw
      exact hGF (μ, ε) h1 w hwx hFy
    step_stepInv := fun μ hμ ε hε q hq => by
      have hμd := (mem_ball.mp hμ).trans_le (min_le_left _ _)
      have hεd := (abs_lt.mpr hε).trans_le (min_le_left _ _)
      have h1 : (μ, ε) ∈ ball (μ₀, (0 : ℝ)) δ_p2 := by
        rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
        exact max_lt
          (hμd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          (hεd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have h2 : q ∈ ball (0 : Three) δ_y2 :=
        ball_subset_ball ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hq
      have h3 : dist ((μ, ε), q) ((μ₀, (0 : ℝ)), 0) < δ_sb := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero]
        exact max_lt
          (max_lt
            (((mem_ball.mp hμ).trans_le (min_le_right _ _)).trans (half_lt_self hδ_sb))
            (((abs_lt.mpr hε).trans_le (min_le_right _ _)).trans (half_lt_self hδ_sb)))
          (((mem_ball.mp hq).trans_le (min_le_right _ _)).trans (half_lt_self hδ_sb))
      exact ⟨hsb_sub h3, (hSS (μ, ε) h1 q h2).2⟩
    stepInv_step := fun μ hμ ε hε q hq hSq => by
      have hμd := (mem_ball.mp hμ).trans_le (min_le_left _ _)
      have hεd := (abs_lt.mpr hε).trans_le (min_le_left _ _)
      have h1 : (μ, ε) ∈ ball (μ₀, (0 : ℝ)) δ_p2 := by
        rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
        exact max_lt
          (hμd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          (hεd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hqx : q ∈ ball (0 : Three) δ_x2 :=
        ball_subset_ball ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hq
      have hSy : (A.a μ).s.step ε q ∈ ball (0 : Three) δ_y2 :=
        ball_subset_ball ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hSq
      exact hSS' (μ, ε) h1 q hqx hSy
    pInv_zero := by dsimp only [w₀] at hpInv_zero_eq; exact hpInv_zero_eq
    gInv_zero := by dsimp only [w₀] at hgInv_zero_eq; exact hgInv_zero_eq
    qInv_zero := by dsimp only [w₀] at hqInv_zero_eq; exact hqInv_zero_eq
    qInv_zero_fderiv := by dsimp only [w₀] at hqInv_zero_fd; exact hqInv_zero_fd
  }⟩

/-! ### 4. Abstract extended inward map interface for `InwardGraphs.lean` -/

/-- Globally `C^2`-bounded extended inward map on `y = (λ, E₀, u) ∈ ℝ³`, `ϑ ∈ ℝ`
for one side (`pos = false` for `x < 0` forward, `pos = true` for `x > 0` backward),
with exact agreement on the unclamped region and `O((exp λ)^2)` defect of `ϑ̄`. -/
structure InwardExtData (I : A.HeightInverseData) (pos : Bool) where
  δ_m : ℝ
  d₀ : ℝ
  ξ₀ : ℝ
  r_u : ℝ
  r_ϑ : ℝ
  C_ϑ : ℝ
  C_B : ℝ
  C_R : ℝ
  C_def : ℝ
  A_lo : ℝ
  A_hi : ℝ
  θbar : ℝ → V1Param → Plane → ℝ
  B : Λ → Three → ℝ → Three
  R : Λ → Three → ℝ → ℝ
  hδ_m : 0 < δ_m
  hδ_le : δ_m ≤ I.δ_inv
  hd₀ : 0 < d₀
  hξ₀ : 0 < ξ₀
  hr_u : 0 < r_u
  hr_ϑ : 0 < r_ϑ
  hC_ϑ : 0 < C_ϑ
  hC_B : 0 < C_B
  hC_R : 0 < C_R
  hC_def : 0 < C_def
  hA_lo : 0 < A_lo
  hA_hi : A_lo ≤ A_hi
  d₀_le_half : d₀ ≤ 1 / 2
  /-- Flow-graph `ϑ̄` properties. -/
  θbar_cdb : ∀ μ ∈ ball μ₀ δ_m, ContDiffBounded 3 (θbar ξ₀ (A.v1ParamOf μ))
  θbar_b0 : ∀ μ ∈ ball μ₀ δ_m, ∀ p, |θbar ξ₀ (A.v1ParamOf μ) p| ≤ C_ϑ * ξ₀
  θbar_b1 : ∀ μ ∈ ball μ₀ δ_m, ∀ p, ‖fderiv ℝ (θbar ξ₀ (A.v1ParamOf μ)) p‖ ≤ C_ϑ * ξ₀
  θbar_b2 : ∀ μ ∈ ball μ₀ δ_m, ∀ p, ‖fderiv ℝ (fderiv ℝ (θbar ξ₀ (A.v1ParamOf μ))) p‖ ≤ C_ϑ * ξ₀
  θbar_E0 : ∀ μ ∈ ball μ₀ δ_m, ∀ u, θbar ξ₀ (A.v1ParamOf μ) (0, u) = 0
  θbar_0_bd : ∀ μ ∈ ball μ₀ δ_m, ∀ p, |θbar ξ₀ (A.v1ParamOf μ) p| ≤ C_ϑ * ξ₀ * |p.1|
  θbar_du_bd : ∀ μ ∈ ball μ₀ δ_m, ∀ p, |fderiv ℝ (θbar ξ₀ (A.v1ParamOf μ)) p (0, 1)| ≤ C_ϑ * ξ₀ * |p.1|
  θbar_u0 : ∀ μ ∈ ball μ₀ δ_m, ∀ E₀ ∈ Icc (0 : ℝ) 1, θbar ξ₀ (A.v1ParamOf μ) (E₀, A.u0 μ) = 0
  θbar_r_ϑ : C_ϑ * ξ₀ ≤ r_ϑ / 2
  /-- Regularity and uniform `C^2` bounds for `B` and `R`. -/
  B_cd : ∀ μ ∈ ball μ₀ δ_m, ContDiff ℝ 3 (fun q : Three × ℝ => B μ q.1 q.2)
  R_cd : ∀ μ ∈ ball μ₀ δ_m, ContDiff ℝ 3 (fun q : Three × ℝ => R μ q.1 q.2)
  B_b0 : ∀ μ ∈ ball μ₀ δ_m, ∀ y ϑ, ‖B μ y ϑ‖ ≤ C_B * (d₀ + ξ₀)
  B_b1 : ∀ μ ∈ ball μ₀ δ_m, ∀ y ϑ, ‖fderiv ℝ (fun q : Three × ℝ => B μ q.1 q.2) (y, ϑ)‖ ≤ C_B * (d₀ + ξ₀)
  B_b2 : ∀ μ ∈ ball μ₀ δ_m, ∀ y ϑ,
    ‖fderiv ℝ (fderiv ℝ (fun q : Three × ℝ => B μ q.1 q.2)) (y, ϑ)‖ ≤ C_B * (d₀ + ξ₀)
  R_b0 : ∀ μ ∈ ball μ₀ δ_m, ∀ y ϑ, |R μ y ϑ| ≤ C_R * (d₀ + ξ₀)
  R_b1 : ∀ μ ∈ ball μ₀ δ_m, ∀ y ϑ, ‖fderiv ℝ (fun q : Three × ℝ => R μ q.1 q.2) (y, ϑ)‖ ≤ C_R * (d₀ + ξ₀)
  R_b2 : ∀ μ ∈ ball μ₀ δ_m, ∀ y ϑ,
    ‖fderiv ℝ (fderiv ℝ (fun q : Three × ℝ => R μ q.1 q.2)) (y, ϑ)‖ ≤ C_R * (d₀ + ξ₀)
  /-- Structure of the `λ` and `E₀` components. -/
  B_lam_neg : ∀ μ ∈ ball μ₀ δ_m, ∀ y ϑ, 0 ≤ y.2.1 → (B μ y ϑ).1 ≤ 0
  B_lam_bound : ∀ μ ∈ ball μ₀ δ_m, ∀ y ϑ, y.2.1 ∈ Icc (0 : ℝ) 1 →
    -ξ₀ * y.2.1 * A_hi ≤ (B μ y ϑ).1 ∧ (B μ y ϑ).1 ≤ -ξ₀ * y.2.1 * A_lo
  B_E_formula : ∀ μ ∈ ball μ₀ δ_m, ∀ y ϑ, y.2.1 ∈ Icc (0 : ℝ) 1 →
    let δ := deltaExt d₀ y.1
    y.2.1 + δ * (B μ y ϑ).2.1 = y.2.1 * Real.exp (-2 * δ * (B μ y ϑ).1)
  B_E_sign : ∀ μ ∈ ball μ₀ δ_m, ∀ y ϑ,
    (y.2.1 + deltaExt d₀ y.1 * (B μ y ϑ).2.1 > 0 ↔ y.2.1 > 0) ∧
    (y.2.1 = 0 → (B μ y ϑ).2.1 = 0)
  B_E_nonneg : ∀ μ ∈ ball μ₀ δ_m, ∀ y ϑ, 0 ≤ (B μ y ϑ).2.1
  /-- One-step `O((exp λ)^2)` defect of `ϑ̄` on `λ ≤ log d₀`, `E₀ ∈ [0, 1]`, `u ∈ ℝ`. -/
  defect_θbar : ∀ μ ∈ ball μ₀ δ_m, ∀ y ϑ,
    y.1 ≤ Real.log d₀ → y.2.1 ∈ Icc (0 : ℝ) 1 →
    ϑ = θbar ξ₀ (A.v1ParamOf μ) (y.2.1, y.2.2) →
    let δ := deltaExt d₀ y.1
    let y' := y + δ • B μ y ϑ
    |θbar ξ₀ (A.v1ParamOf μ) (y'.2.1, y'.2.2) - ((1 - δ) * ϑ + δ * R μ y ϑ)| ≤ C_def * (Real.exp y.1) ^ 2
  /-- Exact agreement with `Fh` (`pos = false`) or `Gh` (`pos = true`) on the unclamped region. -/
  exact_inward : ∀ μ ∈ ball μ₀ δ_m, ∀ y ϑ,
    y.1 ≤ Real.log d₀ → y.2.1 ∈ Ioo (0 : ℝ) 1 →
    y.2.2 ∈ Icc (A.u0 μ - r_u / 2) (A.u0 μ + r_u / 2) → |ϑ| ≤ r_ϑ →
    let d := Real.exp y.1
    let ξ := ξ₀ * y.2.1
    let ε := d ^ 2 * ξ
    let x := sideSgn pos * d
    let z := x * y.2.2
    let M := A.m0 μ y.2.2 + ϑ
    let δ := deltaExt d₀ y.1
    let y' := y + δ • B μ y ϑ
    let ϑ' := (1 - δ) * ϑ + δ * R μ y ϑ
    let d' := Real.exp y'.1
    let x' := sideSgn pos * d'
    let z' := x' * y'.2.2
    let M' := A.m0 μ y'.2.2 + ϑ'
    ε ∈ Ioo 0 I.ε_inv ∧ (0 < d ∧ d' ≤ d) ∧ y'.2.1 = ε / (ξ₀ * d' ^ 2) ∧
    (x, z, M) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h ∧
    (if pos then I.Gh μ ε (x, z, M) else A.Fh μ ε (x, z, M)) = (x', z', M')

/-- Helper: `C^3` bound on the smooth composition `t ↦ b (2 * t)`. -/
lemma b_two_bounds : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    |b t| ≤ M ∧ |deriv b t| ≤ M ∧ |deriv (deriv b) t| ≤ M := by
  have hb1 : Continuous (fun t : ℝ => b t) := b_contDiff.continuous
  have hb2 : Continuous (deriv b) := (b_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
  have hb3 : Continuous (deriv (deriv b)) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp b_contDiff).2).2).continuous
  have h1 := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hb1.continuousOn
  have h2 := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hb2.continuousOn
  have h3 := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hb3.continuousOn
  obtain ⟨M1, hM1⟩ := h1
  obtain ⟨M2, hM2⟩ := h2
  obtain ⟨M3, hM3⟩ := h3
  refine ⟨max (max M1 M2) (max M3 1), by positivity, fun t ht => ?_⟩
  exact ⟨(hM1 t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
         (hM2 t ht).trans ((le_max_right _ _).trans (le_max_left _ _)),
         (hM3 t ht).trans ((le_max_left _ _).trans (le_max_right _ _))⟩

end AdaptedLocalData

end Passage24.Proof
