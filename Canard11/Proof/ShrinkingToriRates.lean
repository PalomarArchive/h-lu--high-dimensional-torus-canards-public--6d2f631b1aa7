module

public import Canard11.Proof.ShrinkingTori

/-!
# Normal projections, splitting, variational rates, and `common_K1_K2`

For `ε ∈ (0, ε₀Val)`:
- `P₁ ε, Q₁ ε` on `K₁ ε` (`r = 2ε`, `saddle = false`, `Q₁ = 0`),
- `P₂ ε, Q₂ ε` on `K₂ ε` (`r = ε`, `saddle = true`, decoupled via `cOf ε`),
- Exact closed-form variational solution `W(t)` along any orbit on `K_circle r ε`,
- `normalTorus` in BOTH `speed F_witness ε` and `speed G_witness ε`,
- `common_K1_K2`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff NNReal

namespace Canard11.Proof

/-! ### Normal projections on `K₁ ε` (attracting) and `K₂ ε` (saddle) -/

def P₁ (ε : ℝ) (x : Space) : Lift →L[ℝ] Lift :=
  α₃_clm.smulRight e₃ + (α₄_clm x).smulRight e₄ + (α₅_clm (2 * ε) ε x).smulRight (e₅ (2 * ε) ε x)

def Q₁ (_ε : ℝ) (_x : Space) : Lift →L[ℝ] Lift := 0

def e₄' (ε : ℝ) (x : Space) : Lift := e₄ + cOf ε x • e₅ ε ε x
def α₅' (ε : ℝ) (x : Space) : Lift →L[ℝ] ℝ := α₅_clm ε ε x - cOf ε x • α₄_clm x

def P₂ (ε : ℝ) (x : Space) : Lift →L[ℝ] Lift :=
  α₃_clm.smulRight e₃ + (α₄_clm x).smulRight (e₄' ε x)

def Q₂ (ε : ℝ) (x : Space) : Lift →L[ℝ] Lift :=
  (α₅' ε x).smulRight (e₅ ε ε x)

lemma continuousOn_P₁ (ε : ℝ) : ContinuousOn (P₁ ε) (K₁ ε) := by
  have h1 : Continuous (fun x : Space => α₃_clm.smulRight e₃) := continuous_const
  have h2 : Continuous (fun x : Space => (α₄_clm x).smulRight e₄) :=
    ((ContinuousLinearMap.smulRightL ℝ Lift Lift).continuous.comp α₄_clm_continuous).clm_apply
      continuous_const
  have h3 : Continuous (fun x : Space => (α₅_clm (2 * ε) ε x).smulRight (e₅ (2 * ε) ε x)) :=
    ((ContinuousLinearMap.smulRightL ℝ Lift Lift).continuous.comp
      (α₅_clm_continuous (2 * ε) ε)).clm_apply (e₅_continuous (2 * ε) ε)
  exact ((h1.add h2).add h3).continuousOn

lemma continuousOn_Q₁ (ε : ℝ) : ContinuousOn (Q₁ ε) (K₁ ε) := continuousOn_const

lemma continuousOn_P₂ {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) : ContinuousOn (P₂ ε) (K₂ ε) := by
  have h1 : ContinuousOn (fun x : Space => α₃_clm.smulRight e₃) (K₂ ε) := continuousOn_const
  have he4' : ContinuousOn (e₄' ε) (K₂ ε) :=
    continuousOn_const.add ((cOf_continuousOn hε).smul (e₅_continuous ε ε).continuousOn)
  have h2 : ContinuousOn (fun x : Space => (α₄_clm x).smulRight (e₄' ε x)) (K₂ ε) :=
    ((ContinuousLinearMap.smulRightL ℝ Lift Lift).continuous.comp_continuousOn
      α₄_clm_continuous.continuousOn).clm_apply he4'
  exact h1.add h2

lemma continuousOn_Q₂ {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) : ContinuousOn (Q₂ ε) (K₂ ε) := by
  have hα5' : ContinuousOn (α₅' ε) (K₂ ε) :=
    (α₅_clm_continuous ε ε).continuousOn.sub ((cOf_continuousOn hε).smul α₄_clm_continuous.continuousOn)
  exact ((ContinuousLinearMap.smulRightL ℝ Lift Lift).continuous.comp_continuousOn hα5').clm_apply
    (e₅_continuous ε ε).continuousOn

/-! ### Exact pairing of dual functionals with basis vectors on `K_circle r ε` -/

lemma dual_pairings {r ε φ θ : ℝ} {m : ℤ}
    (hr0 : 0 < r) (hr2 : r ≤ 2 * ε) (hε : ε ∈ Ioo 0 ε₀Val) :
    let x := project (θ, ((uCirc r ε φ + (m : ℝ), 0), (-uCirc r ε φ ^ 2 / 2, zCirc r ε φ)))
    α₃_clm e₃ = 1 ∧ α₃_clm e₄ = 0 ∧ α₃_clm (e₅ r ε x) = 0 ∧
    α₄_clm x e₃ = 0 ∧ α₄_clm x e₄ = 1 ∧ α₄_clm x (e₅ r ε x) = 0 ∧
    α₅_clm r ε x e₃ = 0 ∧ α₅_clm r ε x e₄ = 0 ∧ α₅_clm r ε x (e₅ r ε x) = 1 := by
  intro x
  obtain ⟨hu, hc, hs⟩ := coords_on_circle hr0 hr2 hε (φ := φ) (θ := θ) (m := m)
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [α₄_clm, e₃]
  · simp [α₄_clm, e₄]
  · simp [α₄_clm, e₅]
  · simp [α₅_clm, e₃]
  · simp [α₅_clm, e₄]
  · change cosOf r ε x * cosOf r ε x + sinOf r ε x * sinOf r ε x = 1
    rw [hc, hs]
    nlinarith [Real.cos_sq_add_sin_sq φ]

lemma dual_pairings_zero {r ε : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2 * ε) (hε : ε ∈ Ioo 0 ε₀Val)
    (p : Plane) :
    let x := project (ι_circle r ε p)
    α₃_clm e₃ = 1 ∧ α₃_clm e₄ = 0 ∧ α₃_clm (e₅ r ε x) = 0 ∧
    α₄_clm x e₃ = 0 ∧ α₄_clm x e₄ = 1 ∧ α₄_clm x (e₅ r ε x) = 0 ∧
    α₅_clm r ε x e₃ = 0 ∧ α₅_clm r ε x e₄ = 0 ∧ α₅_clm r ε x (e₅ r ε x) = 1 := by
  have hp := dual_pairings hr0 hr2 hε (φ := 2 * Real.pi * p.2) (θ := p.1) (m := 0)
  simpa only [Int.cast_zero, add_zero, ι_circle] using hp

lemma range_fderiv_ι_circle_iff {r ε : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2 * ε) (hε : ε ∈ Ioo 0 ε₀Val)
    (p : Plane) (w : Lift) :
    w ∈ Set.range (fderiv ℝ (ι_circle r ε) p) ↔
      α₃_clm w = 0 ∧
      α₄_clm (project (ι_circle r ε p)) w = 0 ∧
      α₅_clm r ε (project (ι_circle r ε p)) w = 0 := by
  set x := project (ι_circle r ε p)
  set φ : ℝ := 2 * Real.pi * p.2
  have hsm : ContDiff ℝ 1 (ι_circle r ε) := (embedding_K_circle hr0 hr2 hε).2.1
  have hdiff : DifferentiableAt ℝ (ι_circle r ε) p := hsm.differentiable (by norm_num) p
  have hfa : fderiv ℝ (ι_circle r ε) p (1, 0) = (1, ((0, 0), (0, 0))) :=
    (hdiff.hasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => (a, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).unique
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1
        (((uCirc r ε φ, 0), (-uCirc r ε φ ^ 2 / 2, zCirc r ε φ)) : Section)))
  have hdu : HasDerivAt (fun s => uCirc r ε (2 * Real.pi * s))
      (-(2 * Real.pi * r * Real.sin φ)) p.2 :=
    ((((Real.hasDerivAt_cos φ).comp p.2
      ((hasDerivAt_id p.2).const_mul (2 * Real.pi))).const_mul r).const_add
        (-4 * ε)).congr_deriv (by ring)
  have hdz : HasDerivAt (fun s => zCirc r ε (2 * Real.pi * s))
      (2 * Real.pi * r * Real.cos φ) p.2 :=
    ((((Real.hasDerivAt_sin φ).comp p.2
      ((hasDerivAt_id p.2).const_mul (2 * Real.pi))).const_mul r).const_add
        (4 * ε)).congr_deriv (by ring)
  have hdy : HasDerivAt (fun s => -(uCirc r ε (2 * Real.pi * s)) ^ 2 / 2)
      (2 * Real.pi * r * uCirc r ε φ * Real.sin φ) p.2 :=
    (((hdu.pow 2).neg).div_const 2).congr_deriv (by ring)
  have hfb : fderiv ℝ (ι_circle r ε) p (0, 1) =
      (0, ((-(2 * Real.pi * r * Real.sin φ), 0),
        (2 * Real.pi * r * uCirc r ε φ * Real.sin φ, 2 * Real.pi * r * Real.cos φ))) :=
    (hdiff.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (p.1, s)) p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).unique
      ((hasDerivAt_const p.2 p.1).prodMk
        ((hdu.prodMk (hasDerivAt_const p.2 (0 : ℝ))).prodMk (hdy.prodMk hdz)))
  obtain ⟨hu, hc, hs⟩ := coords_on_circle hr0 hr2 hε (φ := φ) (θ := p.1) (m := 0)
  have hco : uOf x = uCirc r ε φ ∧ cosOf r ε x = Real.cos φ ∧ sinOf r ε x = Real.sin φ := by
    exact ⟨by simpa [x, ι_circle, φ] using hu,
           by simpa [x, ι_circle, φ] using hc,
           by simpa [x, ι_circle, φ] using hs⟩
  constructor
  · rintro ⟨v, rfl⟩
    have hdecomp : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, hfa, hfb]
    refine ⟨by simp [α₃_clm], ?_, ?_⟩
    · simp only [α₄_clm, hco.1, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul]
      change (v.1 * 0 + v.2 * (2 * Real.pi * r * uCirc r ε φ * Real.sin φ)) +
        uCirc r ε φ * (v.1 * 0 + v.2 * -(2 * Real.pi * r * Real.sin φ)) = 0
      ring
    · simp only [α₅_clm, hco.2.1, hco.2.2, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      change Real.cos φ * (v.1 * 0 + v.2 * -(2 * Real.pi * r * Real.sin φ)) +
        Real.sin φ * (v.1 * 0 + v.2 * (2 * Real.pi * r * Real.cos φ)) = 0
      ring
  · rintro ⟨h3, h4, h5⟩
    have hwg : w.2.1.2 = 0 := h3
    have hwy : w.2.2.1 = -uCirc r ε φ * w.2.1.1 := by
      simp only [α₄_clm, hco.1, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul] at h4
      change w.2.2.1 + uCirc r ε φ * w.2.1.1 = 0 at h4; linarith
    have hcs : Real.cos φ * w.2.1.1 + Real.sin φ * w.2.2.2 = 0 := by
      simp only [α₅_clm, hco.2.1, hco.2.2, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul] at h5
      exact h5
    set s_val : ℝ := (-Real.sin φ * w.2.1.1 + Real.cos φ * w.2.2.2) / (2 * Real.pi * r)
    have hpos : 2 * Real.pi * r ≠ 0 := by positivity
    refine ⟨(w.1, s_val), ?_⟩
    have hdecomp : (w.1, s_val) = w.1 • (1, 0) + s_val • (0, 1) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, hfa, hfb]
    have hwu : s_val * (-(2 * Real.pi * r * Real.sin φ)) = w.2.1.1 := by
      have : s_val * (2 * Real.pi * r) = -Real.sin φ * w.2.1.1 + Real.cos φ * w.2.2.2 :=
        div_mul_cancel₀ _ hpos
      have hsc := Real.sin_sq_add_cos_sq φ
      calc s_val * (-(2 * Real.pi * r * Real.sin φ))
          = -Real.sin φ * (s_val * (2 * Real.pi * r)) := by ring
        _ = -Real.sin φ * (-Real.sin φ * w.2.1.1 + Real.cos φ * w.2.2.2) := by rw [this]
        _ = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * w.2.1.1 -
            Real.cos φ * (Real.cos φ * w.2.1.1 + Real.sin φ * w.2.2.2) := by ring
        _ = w.2.1.1 := by rw [hsc, hcs]; ring
    have hwz : s_val * (2 * Real.pi * r * Real.cos φ) = w.2.2.2 := by
      have : s_val * (2 * Real.pi * r) = -Real.sin φ * w.2.1.1 + Real.cos φ * w.2.2.2 :=
        div_mul_cancel₀ _ hpos
      have hsc := Real.sin_sq_add_cos_sq φ
      calc s_val * (2 * Real.pi * r * Real.cos φ)
          = Real.cos φ * (s_val * (2 * Real.pi * r)) := by ring
        _ = Real.cos φ * (-Real.sin φ * w.2.1.1 + Real.cos φ * w.2.2.2) := by rw [this]
        _ = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * w.2.2.2 -
            Real.sin φ * (Real.cos φ * w.2.1.1 + Real.sin φ * w.2.2.2) := by ring
        _ = w.2.2.2 := by rw [hsc, hcs]; ring
    refine Prod.ext (by simp) (Prod.ext (Prod.ext (by simpa using hwu) (by simp [hwg]))
      (Prod.ext ?_ (by simpa using hwz)))
    rw [hwy]
    change w.1 * 0 + s_val * (2 * Real.pi * r * uCirc r ε φ * Real.sin φ) = -uCirc r ε φ * w.2.1.1
    calc w.1 * 0 + s_val * (2 * Real.pi * r * uCirc r ε φ * Real.sin φ)
        = -uCirc r ε φ * (s_val * (-(2 * Real.pi * r * Real.sin φ))) := by ring
      _ = -uCirc r ε φ * w.2.1.1 := by rw [hwu]

/-! ### `splitting` for `K₁ ε` (`saddle = false`) and `K₂ ε` (`saddle = true`) -/

lemma splitting_K₁ {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) :
    splitting (ι_circle (2 * ε) ε) (P₁ ε) (Q₁ ε) false := by
  intro p
  set x := project (ι_circle (2 * ε) ε p)
  have hpair := dual_pairings_zero (r := 2 * ε) (by linarith [hε.1]) le_rfl hε p
  obtain ⟨h33, h34, h35, h43, h44, h45, h53, h54, h55⟩ := hpair
  have hP_e3 : P₁ ε x e₃ = e₃ := by
    change α₃_clm e₃ • e₃ + α₄_clm x e₃ • e₄ + α₅_clm (2 * ε) ε x e₃ • e₅ (2 * ε) ε x = e₃
    rw [h33, h43, h53]; simp
  have hP_ne : P₁ ε x ≠ 0 := fun h0 => by
    have := congrArg (fun L : Lift →L[ℝ] Lift => (L e₃).2.1.2) h0
    rw [hP_e3] at this; norm_num [e₃] at this
  refine ⟨hP_ne, by simp [Q₁], fun w => ?_⟩
  have hP_app : ∀ v, P₁ ε x v = α₃_clm v • e₃ + α₄_clm x v • e₄ + α₅_clm (2 * ε) ε x v • e₅ (2 * ε) ε x :=
    fun _ => rfl
  have hP3 : α₃_clm (P₁ ε x w) = α₃_clm w := by
    rw [hP_app, map_add, map_add, map_smul, map_smul, map_smul, h33, h34, h35]; simp
  have hP4 : α₄_clm x (P₁ ε x w) = α₄_clm x w := by
    rw [hP_app, map_add, map_add, map_smul, map_smul, map_smul, h43, h44, h45]; simp
  have hP5 : α₅_clm (2 * ε) ε x (P₁ ε x w) = α₅_clm (2 * ε) ε x w := by
    rw [hP_app, map_add, map_add, map_smul, map_smul, map_smul, h53, h54, h55]; simp
  refine ⟨by rw [hP_app (P₁ ε x w), hP3, hP4, hP5, ← hP_app w],
    by simp [Q₁], by simp [Q₁], by simp [Q₁], ?_⟩
  simp only [Q₁, zero_apply, and_true]
  rw [range_fderiv_ι_circle_iff (by linarith [hε.1]) le_rfl hε p w]
  constructor
  · intro h0; rw [← hP3, ← hP4, ← hP5, h0]; simp
  · rintro ⟨h3, h4, h5⟩; rw [hP_app, h3, h4, h5]; simp

lemma splitting_K₂ {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) :
    splitting (ι_circle ε ε) (P₂ ε) (Q₂ ε) true := by
  intro p
  set x := project (ι_circle ε ε p)
  have hpair := dual_pairings_zero (r := ε) hε.1 (by linarith [hε.1]) hε p
  obtain ⟨h33, h34, h35, h43, h44, h45, h53, h54, h55⟩ := hpair
  have h34' : α₃_clm (e₄' ε x) = 0 := by
    change α₃_clm (e₄ + cOf ε x • e₅ ε ε x) = 0
    rw [map_add, map_smul, h34, h35]; simp
  have h44' : α₄_clm x (e₄' ε x) = 1 := by
    change α₄_clm x (e₄ + cOf ε x • e₅ ε ε x) = 1
    rw [map_add, map_smul, h44, h45]; simp
  have h5'3 : α₅' ε x e₃ = 0 := by
    change α₅_clm ε ε x e₃ - cOf ε x * α₄_clm x e₃ = 0
    rw [h53, h43]; ring
  have h5'4' : α₅' ε x (e₄' ε x) = 0 := by
    change α₅_clm ε ε x (e₄ + cOf ε x • e₅ ε ε x) - cOf ε x * α₄_clm x (e₄ + cOf ε x • e₅ ε ε x) = 0
    rw [map_add, map_smul, map_add, map_smul, h54, h55, h44, h45]; simp [smul_eq_mul]
  have h5'5 : α₅' ε x (e₅ ε ε x) = 1 := by
    change α₅_clm ε ε x (e₅ ε ε x) - cOf ε x * α₄_clm x (e₅ ε ε x) = 1
    rw [h55, h45]; ring
  have hP_app : ∀ v, P₂ ε x v = α₃_clm v • e₃ + α₄_clm x v • e₄' ε x := fun _ => rfl
  have hQ_app : ∀ v, Q₂ ε x v = α₅' ε x v • e₅ ε ε x := fun _ => rfl
  have hP_e3 : P₂ ε x e₃ = e₃ := by rw [hP_app, h33, h43]; simp
  have hQ_e5 : Q₂ ε x (e₅ ε ε x) = e₅ ε ε x := by rw [hQ_app, h5'5]; simp
  have hP_ne : P₂ ε x ≠ 0 := fun h0 => by
    have := congrArg (fun L : Lift →L[ℝ] Lift => (L e₃).2.1.2) h0
    rw [hP_e3] at this; norm_num [e₃] at this
  have hQ_ne : Q₂ ε x ≠ 0 := fun h0 => by
    have := congrArg (fun L : Lift →L[ℝ] Lift => α₅' ε x (L (e₅ ε ε x))) h0
    rw [hQ_e5, h5'5] at this; norm_num at this
  refine ⟨hP_ne, ⟨fun _ => rfl, fun _ => hQ_ne⟩, fun w => ?_⟩
  have hP3 : α₃_clm (P₂ ε x w) = α₃_clm w := by
    rw [hP_app, map_add, map_smul, map_smul, h33, h34']; simp
  have hP4 : α₄_clm x (P₂ ε x w) = α₄_clm x w := by
    rw [hP_app, map_add, map_smul, map_smul, h43, h44']; simp
  have hP5' : α₅' ε x (P₂ ε x w) = 0 := by
    rw [hP_app, map_add, map_smul, map_smul, h5'3, h5'4']; simp
  have hQ3 : α₃_clm (Q₂ ε x w) = 0 := by
    rw [hQ_app, map_smul, h35]; simp
  have hQ4 : α₄_clm x (Q₂ ε x w) = 0 := by
    rw [hQ_app, map_smul, h45]; simp
  have hQ5' : α₅' ε x (Q₂ ε x w) = α₅' ε x w := by
    rw [hQ_app, map_smul, h5'5]; simp
  refine ⟨by rw [hP_app (P₂ ε x w), hP3, hP4, ← hP_app w],
    by rw [hQ_app (Q₂ ε x w), hQ5', ← hQ_app w],
    by rw [hP_app (Q₂ ε x w), hQ3, hQ4]; simp,
    by rw [hQ_app (P₂ ε x w), hP5']; simp, ?_⟩
  rw [range_fderiv_ι_circle_iff hε.1 (by linarith [hε.1]) hε p w]
  constructor
  · rintro ⟨hP0, hQ0⟩
    have h3 : α₃_clm w = 0 := by rw [← hP3, hP0]; simp
    have h4 : α₄_clm x w = 0 := by rw [← hP4, hP0]; simp
    have h5' : α₅' ε x w = 0 := by rw [← hQ5', hQ0]; simp
    have h5 : α₅_clm ε ε x w = 0 := by
      change α₅_clm ε ε x w - cOf ε x * α₄_clm x w = 0 at h5'
      rw [h4, mul_zero, sub_zero] at h5'; exact h5'
    exact ⟨h3, h4, h5⟩
  · rintro ⟨h3, h4, h5⟩
    have h5' : α₅' ε x w = 0 := by
      change α₅_clm ε ε x w - cOf ε x * α₄_clm x w = 0; rw [h4, h5]; ring
    exact ⟨by rw [hP_app, h3, h4]; simp, by rw [hQ_app, h5']; simp⟩

/-! ### Exact closed-form variational solution `W(t)` along any circle trajectory -/

lemma exists_circle_variational {r ε : ℝ} (hr : r = ε ∨ r = 2 * ε) (hε : ε ∈ Ioo 0 ε₀Val)
    {x : Lift} (hx : project x ∈ K_circle r ε) (w : Lift) :
    let σ := 5 * ε ^ 2 - 2 * r ^ 2
    ∃ (φ : ℝ → ℝ) (m : ℤ) (a4 a5 : ℝ → ℝ),
      let u := fun t => uCirc r ε (φ t)
      let z := fun t => zCirc r ε (φ t)
      let lam := fun t => 2 * ε * r ^ 2 * σ * z t
      let γ : ℝ → Lift := fun t =>
        (x.1 + t, ((u t + (m : ℝ), 0), (-u t ^ 2 / 2, z t)))
      ∃ W : ℝ → Lift,
        γ 0 = x ∧ (∀ t, HasDerivAt φ (ε * z t) t) ∧
        solution (speed F_witness ε) γ ∧ (∀ t, project (γ t) ∈ K_circle r ε) ∧
        W 0 = w ∧ (∀ t, HasDerivAt W (fderiv ℝ (speed F_witness ε) (γ t) (W t)) t) ∧
        (∀ t, α₃_clm (W t) = Real.exp (-t) * w.2.1.2 ∧
              α₄_clm (project (γ t)) (W t) = a4 t ∧
              α₅_clm r ε (project (γ t)) (W t) = a5 t) ∧
        (∀ t, HasDerivAt a4 (u t * a4 t) t) ∧
        (∀ t, HasDerivAt a5 (lam t * a5 t + Real.cos (φ t) * a4 t) t) ∧
        a4 0 = α₄_clm (project x) w ∧ a5 0 = α₅_clm r ε (project x) w := by
  intro σ
  have hr0 : 0 < r := by rcases hr with rfl | rfl <;> linarith [hε.1]
  have hr2 : r ≤ 2 * ε := by rcases hr with rfl | rfl <;> linarith [hε.1]
  obtain ⟨φ, m, hγ0, hφ_ode, hγ_sol, hγ_mem⟩ := exists_circle_traj hr hε hx
  let u : ℝ → ℝ := fun t => uCirc r ε (φ t)
  let z : ℝ → ℝ := fun t => zCirc r ε (φ t)
  let lam : ℝ → ℝ := fun t => 2 * ε * r ^ 2 * σ * z t
  let γ : ℝ → Lift := fun t => (x.1 + t, ((u t + (m : ℝ), 0), (-u t ^ 2 / 2, z t)))
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ_ode t).continuousAt
  have hu_cont : Continuous u :=
    continuous_const.add (continuous_const.mul (Real.continuous_cos.comp hφ_cont))
  have hz_cont : Continuous z :=
    continuous_const.add (continuous_const.mul (Real.continuous_sin.comp hφ_cont))
  have hlam_cont : Continuous lam := continuous_const.mul hz_cont
  have hz_pos : ∀ t, 0 < z t := fun t => by
    have := (zCirc_bounds (φ t) hr0 hr2 hε.2).1; linarith [hε.1]
  have hc0 := coords_on_circle hr0 hr2 hε (φ := φ 0) (θ := x.1 + 0) (m := m)
  have hα4_0 : w.2.2.1 + u 0 * w.2.1.1 = α₄_clm (project x) w := by
    have h0 : project (γ 0) = project x := congrArg project hγ0
    rw [← h0]; change w.2.2.1 + u 0 * w.2.1.1 = w.2.2.1 + uOf (project (γ 0)) * w.2.1.1
    rw [show uOf (project (γ 0)) = u 0 from hc0.1]
  have hα5_0 : Real.cos (φ 0) * w.2.1.1 + Real.sin (φ 0) * w.2.2.2 = α₅_clm r ε (project x) w := by
    have h0 : project (γ 0) = project x := congrArg project hγ0
    rw [← h0]
    change Real.cos (φ 0) * w.2.1.1 + Real.sin (φ 0) * w.2.2.2 =
      cosOf r ε (project (γ 0)) * w.2.1.1 + sinOf r ε (project (γ 0)) * w.2.2.2
    rw [show cosOf r ε (project (γ 0)) = Real.cos (φ 0) from hc0.2.1,
        show sinOf r ε (project (γ 0)) = Real.sin (φ 0) from hc0.2.2]
  set a4_0 : ℝ := w.2.2.1 + u 0 * w.2.1.1
  set a5_0 : ℝ := Real.cos (φ 0) * w.2.1.1 + Real.sin (φ 0) * w.2.2.2
  set β_0 : ℝ := -Real.sin (φ 0) * w.2.1.1 + Real.cos (φ 0) * w.2.2.2
  let IU : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, u s
  let IL : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, lam s
  let a4 : ℝ → ℝ := fun t => Real.exp (IU t) * a4_0
  let a5 : ℝ → ℝ := fun t =>
    Real.exp (IL t) * (a5_0 + ∫ s in (0 : ℝ)..t, Real.exp (-IL s) * Real.cos (φ s) * a4 s)
  let β : ℝ → ℝ := fun t =>
    z t * (β_0 / z 0 + ∫ s in (0 : ℝ)..t, (ε * r * Real.sin (φ s) * a5 s - Real.sin (φ s) * a4 s) / z s)
  let wu : ℝ → ℝ := fun t => Real.cos (φ t) * a5 t - Real.sin (φ t) * β t
  let wz : ℝ → ℝ := fun t => Real.sin (φ t) * a5 t + Real.cos (φ t) * β t
  let W : ℝ → Lift := fun t => (w.1, ((wu t, Real.exp (-t) * w.2.1.2), (a4 t - u t * wu t, wz t)))
  have hIU_d : ∀ t, HasDerivAt IU (u t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hu_cont.intervalIntegrable 0 t)
      (hu_cont.stronglyMeasurableAtFilter _ _) hu_cont.continuousAt
  have hIL_d : ∀ t, HasDerivAt IL (lam t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hlam_cont.intervalIntegrable 0 t)
      (hlam_cont.stronglyMeasurableAtFilter _ _) hlam_cont.continuousAt
  have ha4_d : ∀ t, HasDerivAt a4 (u t * a4 t) t := fun t => by
    refine (((Real.hasDerivAt_exp (IU t)).comp t (hIU_d t)).mul_const a4_0).congr_deriv ?_
    dsimp only [a4]; ring
  have ha4_cont : Continuous a4 := continuous_iff_continuousAt.mpr fun t => (ha4_d t).continuousAt
  have hIL_cont : Continuous IL := continuous_iff_continuousAt.mpr fun t => (hIL_d t).continuousAt
  have ha5_d : ∀ t, HasDerivAt a5 (lam t * a5 t + Real.cos (φ t) * a4 t) t := fun t => by
    have hcont : Continuous (fun s => Real.exp (-IL s) * Real.cos (φ s) * a4 s) :=
      ((Real.continuous_exp.comp hIL_cont.neg).mul (Real.continuous_cos.comp hφ_cont)).mul ha4_cont
    have hI := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have hE := (Real.hasDerivAt_exp (IL t)).comp t (hIL_d t)
    refine (hE.mul (hI.const_add a5_0)).congr_deriv ?_
    have hcan : Real.exp (IL t) * Real.exp (-IL t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp only [a5]
    calc Real.exp (IL t) * lam t *
            (a5_0 + ∫ s in (0 : ℝ)..t, Real.exp (-IL s) * Real.cos (φ s) * a4 s) +
          Real.exp (IL t) * (Real.exp (-IL t) * Real.cos (φ t) * a4 t)
        = lam t * (Real.exp (IL t) *
            (a5_0 + ∫ s in (0 : ℝ)..t, Real.exp (-IL s) * Real.cos (φ s) * a4 s)) +
          (Real.exp (IL t) * Real.exp (-IL t)) * (Real.cos (φ t) * a4 t) := by ring
      _ = _ := by rw [hcan, one_mul]
  have ha5_cont : Continuous a5 := continuous_iff_continuousAt.mpr fun t => (ha5_d t).continuousAt
  have hdz_d : ∀ t, HasDerivAt z (ε * r * Real.cos (φ t) * z t) t := fun t =>
    ((((Real.hasDerivAt_sin (φ t)).comp t (hφ_ode t)).const_mul r).const_add (4 * ε)).congr_deriv
      (by ring)
  have hdu_d : ∀ t, HasDerivAt u (-ε * r * Real.sin (φ t) * z t) t := fun t =>
    ((((Real.hasDerivAt_cos (φ t)).comp t (hφ_ode t)).const_mul r).const_add (-4 * ε)).congr_deriv
      (by ring)
  have hβ_d : ∀ t, HasDerivAt β
      (ε * r * Real.cos (φ t) * β t + ε * r * Real.sin (φ t) * a5 t - Real.sin (φ t) * a4 t) t := by
    intro t
    have hcont : Continuous (fun s =>
        (ε * r * Real.sin (φ s) * a5 s - Real.sin (φ s) * a4 s) / z s) :=
      (((continuous_const.mul (Real.continuous_sin.comp hφ_cont)).mul ha5_cont).sub
        ((Real.continuous_sin.comp hφ_cont).mul ha4_cont)).div hz_cont fun s => (hz_pos s).ne'
    have hI := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    refine ((hdz_d t).mul (hI.const_add (β_0 / z 0))).congr_deriv ?_
    have hz_ne : z t ≠ 0 := (hz_pos t).ne'
    dsimp only [β]
    field_simp [hz_ne]; ring
  have hW0 : W 0 = w := by
    have ha40 : a4 0 = a4_0 := by simp [a4, IU]
    have ha50 : a5 0 = a5_0 := by simp [a5, IL]
    have hβ0 : β 0 = β_0 := by simp [β]; exact mul_div_cancel₀ β_0 (hz_pos 0).ne'
    have hsc := Real.cos_sq_add_sin_sq (φ 0)
    have hwu0 : wu 0 = w.2.1.1 := by
      simp only [wu, ha50, hβ0, a5_0, β_0]
      calc Real.cos (φ 0) * (Real.cos (φ 0) * w.2.1.1 + Real.sin (φ 0) * w.2.2.2) -
            Real.sin (φ 0) * (-Real.sin (φ 0) * w.2.1.1 + Real.cos (φ 0) * w.2.2.2)
          = (Real.cos (φ 0) ^ 2 + Real.sin (φ 0) ^ 2) * w.2.1.1 := by ring
        _ = w.2.1.1 := by rw [hsc, one_mul]
    have hwz0 : wz 0 = w.2.2.2 := by
      simp only [wz, ha50, hβ0, a5_0, β_0]
      calc Real.sin (φ 0) * (Real.cos (φ 0) * w.2.1.1 + Real.sin (φ 0) * w.2.2.2) +
            Real.cos (φ 0) * (-Real.sin (φ 0) * w.2.1.1 + Real.cos (φ 0) * w.2.2.2)
          = (Real.cos (φ 0) ^ 2 + Real.sin (φ 0) ^ 2) * w.2.2.2 := by ring
        _ = w.2.2.2 := by rw [hsc, one_mul]
    refine Prod.ext rfl (Prod.ext (Prod.ext hwu0 (by simp [W])) (Prod.ext ?_ hwz0))
    change a4 0 - u 0 * wu 0 = w.2.2.1
    rw [ha40, hwu0]; dsimp only [a4_0]; ring
  refine ⟨φ, m, a4, a5, W, hγ0, hφ_ode, hγ_sol, hγ_mem, hW0, ?_, ?_, ha4_d, ha5_d,
    by simpa [a4, IU] using hα4_0, by simpa [a5, IL] using hα5_0⟩
  · -- HasDerivAt W (fderiv (speed F_witness ε) (γ t) (W t)) t
    intro t
    have hcos_d : HasDerivAt (fun s => Real.cos (φ s)) (-Real.sin (φ t) * (ε * z t)) t :=
      (Real.hasDerivAt_cos (φ t)).comp t (hφ_ode t)
    have hsin_d : HasDerivAt (fun s => Real.sin (φ s)) (Real.cos (φ t) * (ε * z t)) t :=
      (Real.hasDerivAt_sin (φ t)).comp t (hφ_ode t)
    have hwu_d := (hcos_d.mul (ha5_d t)).sub (hsin_d.mul (hβ_d t))
    have hwz_d := (hsin_d.mul (ha5_d t)).add (hcos_d.mul (hβ_d t))
    have hwg_d := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).mul_const w.2.1.2
    have hwy_d := (ha4_d t).sub ((hdu_d t).mul hwu_d)
    have hW_d := (hasDerivAt_const t w.1).prodMk ((hwu_d.prodMk hwg_d).prodMk (hwy_d.prodMk hwz_d))
    rw [fderiv_speed_F_on_circle hr hε (W t)]
    refine hW_d.congr_deriv ?_
    have hsc := Real.cos_sq_add_sin_sq (φ t)
    have hα4_t : (W t).2.2.1 + u t * (W t).2.1.1 = a4 t := by simp [W]
    have hα5_t : Real.cos (φ t) * (W t).2.1.1 + Real.sin (φ t) * (W t).2.2.2 = a5 t := by
      change Real.cos (φ t) * (Real.cos (φ t) * a5 t - Real.sin (φ t) * β t) +
        Real.sin (φ t) * (Real.sin (φ t) * a5 t + Real.cos (φ t) * β t) = a5 t
      calc _ = (Real.cos (φ t) ^ 2 + Real.sin (φ t) ^ 2) * a5 t := by ring
        _ = a5 t := by rw [hsc, one_mul]
    have hwu_d_eq :
        -Real.sin (φ t) * (ε * z t) * a5 t + Real.cos (φ t) * (lam t * a5 t + Real.cos (φ t) * a4 t) -
        (Real.cos (φ t) * (ε * z t) * β t +
          Real.sin (φ t) * (ε * r * Real.cos (φ t) * β t + ε * r * Real.sin (φ t) * a5 t -
            Real.sin (φ t) * a4 t)) =
        a4 t + ε * (-(z t + r * Real.sin (φ t)) * wz t +
          2 * r ^ 2 * σ * z t * Real.cos (φ t) * a5 t) := by
      dsimp only [lam, wz]
      calc _ = (Real.cos (φ t) ^ 2 + Real.sin (φ t) ^ 2) * a4 t +
            ε * (-(z t + r * Real.sin (φ t)) * (Real.sin (φ t) * a5 t + Real.cos (φ t) * β t) +
              2 * r ^ 2 * σ * z t * Real.cos (φ t) * a5 t) := by ring
        _ = _ := by rw [hsc, one_mul]
    have hwz_d_eq :
        Real.cos (φ t) * (ε * z t) * a5 t + Real.sin (φ t) * (lam t * a5 t + Real.cos (φ t) * a4 t) +
        (-Real.sin (φ t) * (ε * z t) * β t +
          Real.cos (φ t) * (ε * r * Real.cos (φ t) * β t + ε * r * Real.sin (φ t) * a5 t -
            Real.sin (φ t) * a4 t)) =
        ε * (r * Real.cos (φ t) * wz t + z t * wu t +
          2 * r ^ 2 * σ * z t * Real.sin (φ t) * a5 t) := by
      dsimp only [lam, wu, wz]; ring
    have hwy_d_eq :
        u t * a4 t - (-ε * r * Real.sin (φ t) * z t * wu t + u t *
          (-Real.sin (φ t) * (ε * z t) * a5 t + Real.cos (φ t) * (lam t * a5 t + Real.cos (φ t) * a4 t) -
           (Real.cos (φ t) * (ε * z t) * β t +
            Real.sin (φ t) * (ε * r * Real.cos (φ t) * β t + ε * r * Real.sin (φ t) * a5 t -
              Real.sin (φ t) * a4 t)))) =
        -ε * u t * (-(z t + r * Real.sin (φ t)) * wz t +
          2 * r ^ 2 * σ * z t * Real.cos (φ t) * a5 t) +
        ε * z t * r * Real.sin (φ t) * wu t := by
      rw [hwu_d_eq]; ring
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · simpa [hα4_t, hα5_t, u, z, σ] using hwu_d_eq
    · simp [W]
    · simpa [hα4_t, hα5_t, u, z, σ] using hwy_d_eq
    · simpa [hα4_t, hα5_t, u, z, σ] using hwz_d_eq
  · -- Dual coordinate identities along `W t`
    intro t
    have hct := coords_on_circle hr0 hr2 hε (φ := φ t) (θ := x.1 + t) (m := m)
    have hsc := Real.cos_sq_add_sin_sq (φ t)
    refine ⟨by simp [α₃_clm, W], ?_, ?_⟩
    · simp [α₄_clm, γ, hct.1, W, u]
    · simp only [α₅_clm, γ, hct.2.1, hct.2.2, W, wu, wz,
        add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      change Real.cos (φ t) * (Real.cos (φ t) * a5 t - Real.sin (φ t) * β t) +
        Real.sin (φ t) * (Real.sin (φ t) * a5 t + Real.cos (φ t) * β t) = a5 t
      calc _ = (Real.cos (φ t) ^ 2 + Real.sin (φ t) ^ 2) * a5 t := by ring
        _ = a5 t := by rw [hsc, one_mul]

/-! ### Exponential contraction rates on `K₁ ε` (attracting) and `K₂ ε` (saddle) -/

private lemma ode_1D_exp (f rate : ℝ → ℝ) (hr_c : Continuous rate)
    (hf_d : ∀ t, HasDerivAt f (rate t * f t) t) (t : ℝ) :
    f t = Real.exp (∫ s in (0 : ℝ)..t, rate s) * f 0 := by
  let G : ℝ → ℝ := fun s => Real.exp (-(∫ τ in (0 : ℝ)..s, rate τ)) * f s
  have hG_d : ∀ s, HasDerivAt G 0 s := fun s => by
    have hI := intervalIntegral.integral_hasDerivAt_right (hr_c.intervalIntegrable 0 s)
      (hr_c.stronglyMeasurableAtFilter _ _) hr_c.continuousAt
    have hE := (Real.hasDerivAt_exp (-(∫ τ in (0 : ℝ)..s, rate τ))).comp s hI.neg
    exact (hE.mul (hf_d s)).congr_deriv (by dsimp only [Function.comp_apply, Pi.neg_apply]; ring)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hG_d s).differentiableAt)
    (fun s => (hG_d s).deriv) t 0
  simp only [G, intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] at hconst
  calc f t = Real.exp (∫ τ in (0 : ℝ)..t, rate τ) *
        (Real.exp (-(∫ τ in (0 : ℝ)..t, rate τ)) * f t) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (∫ τ in (0 : ℝ)..t, rate τ) * f 0 := by rw [hconst]

set_option maxHeartbeats 400000 in
lemma normalTorus_K₁_F {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) :
    normalTorus (speed F_witness ε) (K₁ ε) false := by
  have hε0 : 0 < ε := hε.1
  have hr0 : 0 < 2 * ε := by linarith
  have hinv := invariant_K_circle_F (r := 2 * ε) (Or.inr rfl) hε
  have hemb := embedding_K_circle (r := 2 * ε) hr0 le_rfl hε
  have hspl := splitting_K₁ hε
  -- Uniform norm bounds on basis vectors `e₃, e₄, e₅` and duals `α₃, α₄, α₅` on `K₁ ε`
  have hbound_e5 : ∀ y ∈ K₁ ε, ‖e₅ (2 * ε) ε y‖ ≤ 1 := by
    rintro _ ⟨⟨θ, s⟩, rfl⟩
    rw [Function.comp_apply]
    have hc := coords_on_circle hr0 le_rfl hε (φ := 2 * Real.pi * s) (θ := θ) (m := 0)
    simp only [Int.cast_zero, add_zero] at hc
    have hu := (uCirc_bounds (2 * Real.pi * s) hr0 le_rfl hε.2).2.2.2
    have h1 : |Real.cos (2 * Real.pi * s)| ≤ 1 := Real.abs_cos_le_one _
    have h2 : |Real.sin (2 * Real.pi * s)| ≤ 1 := Real.abs_sin_le_one _
    have h3 : |-uCirc (2 * ε) ε (2 * Real.pi * s) * Real.cos (2 * Real.pi * s)| ≤ 1 := by
      rw [abs_mul, abs_neg]; nlinarith [abs_nonneg (uCirc (2 * ε) ε (2 * Real.pi * s))]
    change max |(0 : ℝ)| (max (max |cosOf (2 * ε) ε (project (ι_circle (2 * ε) ε (θ, s)))| |(0 : ℝ)|)
      (max |-uOf (project (ι_circle (2 * ε) ε (θ, s))) * cosOf (2 * ε) ε (project (ι_circle (2 * ε) ε (θ, s)))|
           |sinOf (2 * ε) ε (project (ι_circle (2 * ε) ε (θ, s)))|)) ≤ 1
    dsimp only [ι_circle]
    rw [hc.1, hc.2.1, hc.2.2]
    exact max_le (by norm_num) (max_le (max_le h1 (by norm_num)) (max_le h3 h2))
  have hbound_α4 : ∀ y ∈ K₁ ε, ‖α₄_clm y‖ ≤ 2 := by
    rintro _ ⟨⟨θ, s⟩, rfl⟩
    rw [Function.comp_apply]
    have hc := coords_on_circle hr0 le_rfl hε (φ := 2 * Real.pi * s) (θ := θ) (m := 0)
    simp only [Int.cast_zero, add_zero] at hc
    have hu := (uCirc_bounds (2 * Real.pi * s) hr0 le_rfl hε.2).2.2.2
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    change |w.2.2.1 + uOf (project (ι_circle (2 * ε) ε (θ, s))) * w.2.1.1| ≤ 2 * ‖w‖
    have h1 : |w.2.2.1| ≤ ‖w‖ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : |w.2.1.1| ≤ ‖w‖ :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hu' : |uCirc (2 * ε) ε (2 * Real.pi * s)| ≤ 1 := by linarith
    dsimp only [ι_circle]
    rw [hc.1]
    calc |w.2.2.1 + uCirc (2 * ε) ε (2 * Real.pi * s) * w.2.1.1|
        ≤ |w.2.2.1| + |uCirc (2 * ε) ε (2 * Real.pi * s)| * |w.2.1.1| := by
            have := abs_add_le w.2.2.1 (uCirc (2 * ε) ε (2 * Real.pi * s) * w.2.1.1)
            rwa [abs_mul] at this
      _ ≤ ‖w‖ + 1 * ‖w‖ := add_le_add h1 (mul_le_mul hu' h2 (abs_nonneg _) (by norm_num))
      _ = 2 * ‖w‖ := by ring
  have hbound_α5 : ∀ y ∈ K₁ ε, ‖α₅_clm (2 * ε) ε y‖ ≤ 2 := by
    rintro _ ⟨⟨θ, s⟩, rfl⟩
    rw [Function.comp_apply]
    have hc := coords_on_circle hr0 le_rfl hε (φ := 2 * Real.pi * s) (θ := θ) (m := 0)
    simp only [Int.cast_zero, add_zero] at hc
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    change |cosOf (2 * ε) ε (project (ι_circle (2 * ε) ε (θ, s))) * w.2.1.1 +
      sinOf (2 * ε) ε (project (ι_circle (2 * ε) ε (θ, s))) * w.2.2.2| ≤ 2 * ‖w‖
    have h1 : |w.2.1.1| ≤ ‖w‖ :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have h2 : |w.2.2.2| ≤ ‖w‖ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hcc : |Real.cos (2 * Real.pi * s)| ≤ 1 := Real.abs_cos_le_one _
    have hss : |Real.sin (2 * Real.pi * s)| ≤ 1 := Real.abs_sin_le_one _
    dsimp only [ι_circle]
    rw [hc.2.1, hc.2.2]
    calc |Real.cos (2 * Real.pi * s) * w.2.1.1 + Real.sin (2 * Real.pi * s) * w.2.2.2|
        ≤ |Real.cos (2 * Real.pi * s)| * |w.2.1.1| + |Real.sin (2 * Real.pi * s)| * |w.2.2.2| := by
            have := abs_add_le (Real.cos (2 * Real.pi * s) * w.2.1.1) (Real.sin (2 * Real.pi * s) * w.2.2.2)
            rwa [abs_mul, abs_mul] at this
      _ ≤ 1 * ‖w‖ + 1 * ‖w‖ := add_le_add (mul_le_mul hcc h1 (abs_nonneg _) (by norm_num))
            (mul_le_mul hss h2 (abs_nonneg _) (by norm_num))
      _ = 2 * ‖w‖ := by ring
  refine ⟨hinv, ι_circle (2 * ε) ε, P₁ ε, Q₁ ε, hemb, continuousOn_P₁ ε, continuousOn_Q₁ ε, hspl, ?_⟩
  -- Choose `lam := 24 * ε ^ 6`, `C := 10 * Real.sqrt (1 + ε ^ (-7 : ℤ))`
  set κ : ℝ := 1 / ε ^ 7
  have hκ_pos : 0 < κ := by positivity
  set lam : ℝ := 24 * ε ^ 6
  set C : ℝ := 10 * (1 + Real.sqrt κ)
  have hlam_pos : 0 < lam := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨C, lam, hC_pos, hlam_pos, fun x hx w => ?_⟩
  obtain ⟨φ, m, a4, a5, W, hγ0, hφ_ode, hγ_sol, hγ_mem, hW0, hW_ode, hW_dual,
    ha4_d, ha5_d, ha4_0, ha5_0⟩ := exists_circle_variational (r := 2 * ε) (Or.inr rfl) hε hx w
  let γ : ℝ → Lift := fun t =>
    (x.1 + t, ((uCirc (2 * ε) ε (φ t) + (m : ℝ), 0),
      (-uCirc (2 * ε) ε (φ t) ^ 2 / 2, zCirc (2 * ε) ε (φ t))))
  have hlam_eq : ∀ t, 2 * ε * (2 * ε) ^ 2 * (5 * ε ^ 2 - 2 * (2 * ε) ^ 2) * zCirc (2 * ε) ε (φ t) =
      -24 * ε ^ 5 * zCirc (2 * ε) ε (φ t) := fun t => by ring
  have hlam_ub : ∀ t, -24 * ε ^ 5 * zCirc (2 * ε) ε (φ t) ≤ -48 * ε ^ 6 := fun t => by
    have hz := (zCirc_bounds (φ t) hr0 le_rfl hε.2).1
    nlinarith [pow_pos hε0 5]
  have hu_ub : ∀ t, uCirc (2 * ε) ε (φ t) ≤ -2 * ε := fun t =>
    (uCirc_bounds (φ t) hr0 le_rfl hε.2).2.1
  -- Kernel invariance of `P₁` and `Q₁`
  have hker : ∀ t, (P₁ ε (project (γ t)) (W t) = 0 ↔ P₁ ε (project x) w = 0) ∧
      (Q₁ ε (project (γ t)) (W t) = 0 ↔ Q₁ ε (project x) w = 0) := by
    intro t
    have hP_zero_iff : ∀ y ∈ K₁ ε, ∀ v : Lift,
        P₁ ε y v = 0 ↔ α₃_clm v = 0 ∧ α₄_clm y v = 0 ∧ α₅_clm (2 * ε) ε y v = 0 := by
      rintro _ ⟨⟨θ, s⟩, rfl⟩ v
      rw [Function.comp_apply]
      have hp := dual_pairings_zero hr0 le_rfl hε (θ, s)
      obtain ⟨h33, h34, h35, h43, h44, h45, h53, h54, h55⟩ := hp
      have hP_app : ∀ u, P₁ ε (project (ι_circle (2 * ε) ε (θ, s))) u =
          α₃_clm u • e₃ + α₄_clm (project (ι_circle (2 * ε) ε (θ, s))) u • e₄ +
          α₅_clm (2 * ε) ε (project (ι_circle (2 * ε) ε (θ, s))) u •
            e₅ (2 * ε) ε (project (ι_circle (2 * ε) ε (θ, s))) := fun _ => rfl
      constructor
      · intro h0
        have h3 : α₃_clm (P₁ ε (project (ι_circle (2 * ε) ε (θ, s))) v) = 0 := by rw [h0, map_zero]
        have h4 : α₄_clm (project (ι_circle (2 * ε) ε (θ, s)))
            (P₁ ε (project (ι_circle (2 * ε) ε (θ, s))) v) = 0 := by rw [h0, map_zero]
        have h5 : α₅_clm (2 * ε) ε (project (ι_circle (2 * ε) ε (θ, s)))
            (P₁ ε (project (ι_circle (2 * ε) ε (θ, s))) v) = 0 := by rw [h0, map_zero]
        rw [hP_app, map_add, map_add, map_smul, map_smul, map_smul, h33, h34, h35] at h3
        rw [hP_app, map_add, map_add, map_smul, map_smul, map_smul, h43, h44, h45] at h4
        rw [hP_app, map_add, map_add, map_smul, map_smul, map_smul, h53, h54, h55] at h5
        exact ⟨by simpa using h3, by simpa using h4, by simpa using h5⟩
      · rintro ⟨h3, h4, h5⟩; rw [hP_app, h3, h4, h5]; simp
    rw [hP_zero_iff _ (hγ_mem t), hP_zero_iff _ hx]
    have hφ_c : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ_ode s).continuousAt
    have hu_c : Continuous (fun s => uCirc (2 * ε) ε (φ s)) :=
      continuous_const.add (continuous_const.mul (Real.continuous_cos.comp hφ_c))
    have hl_c : Continuous (fun s =>
        2 * ε * (2 * ε) ^ 2 * (5 * ε ^ 2 - 2 * (2 * ε) ^ 2) * zCirc (2 * ε) ε (φ s)) :=
      continuous_const.mul (continuous_const.add (continuous_const.mul (Real.continuous_sin.comp hφ_c)))
    have ha4_exp : ∀ s, a4 s = Real.exp (∫ τ in (0 : ℝ)..s, uCirc (2 * ε) ε (φ τ)) * a4 0 :=
      ode_1D_exp a4 _ hu_c ha4_d
    have ha5_of_a4_zero : a4 0 = 0 →
        ∀ s, a5 s = Real.exp (∫ τ in (0 : ℝ)..s,
          2 * ε * (2 * ε) ^ 2 * (5 * ε ^ 2 - 2 * (2 * ε) ^ 2) * zCirc (2 * ε) ε (φ τ)) * a5 0 := by
      intro h0
      refine ode_1D_exp a5 _ hl_c fun s => (ha5_d s).congr_deriv ?_
      rw [ha4_exp s, h0, mul_zero, mul_zero, add_zero]
    have hdual_t := hW_dual t
    rw [hdual_t.1, hdual_t.2.1, hdual_t.2.2, ← ha4_0, ← ha5_0]
    refine ⟨?_, by simp [Q₁]⟩
    constructor
    · rintro ⟨hwg, ha4t, ha5t⟩
      have hwg0 : w.2.1.2 = 0 := (mul_eq_zero.mp hwg).resolve_left (Real.exp_pos _).ne'
      have ha40 : a4 0 = 0 := by
        rw [ha4_exp t] at ha4t; exact (mul_eq_zero.mp ha4t).resolve_left (Real.exp_pos _).ne'
      have ha50 : a5 0 = 0 := by
        rw [ha5_of_a4_zero ha40 t] at ha5t
        exact (mul_eq_zero.mp ha5t).resolve_left (Real.exp_pos _).ne'
      exact ⟨hwg0, ha40, ha50⟩
    · rintro ⟨hwg0, ha40, ha50⟩
      exact ⟨by rw [show w.2.1.2 = 0 from hwg0, mul_zero],
             by rw [ha4_exp t, ha40, mul_zero],
             by rw [ha5_of_a4_zero ha40 t, ha50, mul_zero]⟩
  -- Quadratic Lyapunov decay for `a4` and `a5`: `V(t) = a5(t)^2 + ε^(-7) * a4(t)^2`
  let V : ℝ → ℝ := fun t => Real.exp (2 * lam * t) * (a5 t ^ 2 + κ * a4 t ^ 2)
  have hV_anti : Antitone V :=
    antitone_of_deriv_nonpos
      (fun t => (((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (2 * lam))).mul
        (((ha5_d t).pow 2).add (((ha4_d t).pow 2).const_mul κ))).differentiableAt)
      fun t => by
        set lamt := 2 * ε * (2 * ε) ^ 2 * (5 * ε ^ 2 - 2 * (2 * ε) ^ 2) * zCirc (2 * ε) ε (φ t)
        have hlamt_ub : lamt ≤ -48 * ε ^ 6 := by
          dsimp only [lamt]; rw [hlam_eq t]; exact hlam_ub t
        have hut_ub : uCirc (2 * ε) ε (φ t) ≤ -2 * ε := hu_ub t
        have hε_lt : ε < 1 / 100 := hε.2
        have hV_d : HasDerivAt V (Real.exp (2 * lam * t) *
            ((2 * lam + 2 * lamt) * a5 t ^ 2 + 2 * Real.cos (φ t) * a4 t * a5 t +
             (2 * lam + 2 * uCirc (2 * ε) ε (φ t)) * κ * a4 t ^ 2)) t := by
          have hlin : HasDerivAt (fun r : ℝ => 2 * lam * r) (2 * lam) t :=
            ((hasDerivAt_id t).const_mul (2 * lam)).congr_deriv (mul_one _)
          have hE : HasDerivAt (fun r : ℝ => Real.exp (2 * lam * r))
              (Real.exp (2 * lam * t) * (2 * lam)) t :=
            (Real.hasDerivAt_exp (2 * lam * t)).comp t hlin
          have hQ : HasDerivAt (fun r : ℝ => a5 r ^ 2 + κ * a4 r ^ 2)
              (2 * a5 t * (lamt * a5 t + Real.cos (φ t) * a4 t) +
                κ * (2 * a4 t * (uCirc (2 * ε) ε (φ t) * a4 t))) t :=
            (((ha5_d t).pow 2).add (((ha4_d t).pow 2).const_mul κ)).congr_deriv (by
              dsimp only [lamt]; ring)
          exact (hE.mul hQ).congr_deriv (by ring)
        rw [hV_d.deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        -- Complete the square: `(2*lam + 2*lamt) ≤ -48*ε^6`, `2*lam + 2*u ≤ -2*ε`,
        -- product of negative coeffs * κ = 96*ε^7 * ε^(-7) = 96 > 1 = cos(φ)^2!
        have hc1 : 2 * lam + 2 * lamt ≤ -48 * ε ^ 6 := by dsimp only [lam]; linarith
        have hc2 : (2 * lam + 2 * uCirc (2 * ε) ε (φ t)) * κ ≤ -2 / ε ^ 6 := by
          have h5 : ε ^ 5 ≤ 1 / 100 := by
            have h2 : ε ^ 2 ≤ 1 / 100 := by nlinarith
            have h4 : ε ^ 4 ≤ 1 / 100 := by nlinarith [sq_nonneg ε]
            nlinarith
          have h1 : 2 * lam + 2 * uCirc (2 * ε) ε (φ t) ≤ -2 * ε := by
            dsimp only [lam]; nlinarith [hut_ub, h5, hε0]
          calc (2 * lam + 2 * uCirc (2 * ε) ε (φ t)) * κ
              ≤ (-2 * ε) * (1 / ε ^ 7) := mul_le_mul_of_nonneg_right h1 hκ_pos.le
            _ = -2 / ε ^ 6 := by field_simp [hε0.ne']
        have hcos_sq : Real.cos (φ t) ^ 2 ≤ 1 := Real.cos_sq_le_one _
        have hdisc : (2 * Real.cos (φ t) * a4 t * a5 t) ≤
            48 * ε ^ 6 * a5 t ^ 2 + (2 / ε ^ 6) * a4 t ^ 2 := by
          have hsq : 0 ≤ (Real.sqrt (48 * ε ^ 6) * a5 t - Real.cos (φ t) / Real.sqrt (48 * ε ^ 6) * a4 t) ^ 2 :=
            sq_nonneg _
          have hs_pos : 0 < 48 * ε ^ 6 := by positivity
          have hs_sq : Real.sqrt (48 * ε ^ 6) ^ 2 = 48 * ε ^ 6 := Real.sq_sqrt hs_pos.le
          have hs_ne : Real.sqrt (48 * ε ^ 6) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
          have hcs : Real.cos (φ t) ^ 2 / (48 * ε ^ 6) ≤ 2 / ε ^ 6 := by
            rw [div_le_div_iff₀ hs_pos (pow_pos hε0 6)]; nlinarith [pow_pos hε0 6, hcos_sq]
          have hmul : 2 * Real.cos (φ t) * a4 t * a5 t ≤
              48 * ε ^ 6 * a5 t ^ 2 + Real.cos (φ t) ^ 2 / (48 * ε ^ 6) * a4 t ^ 2 := by
            have hexp : (Real.sqrt (48 * ε ^ 6) * a5 t - Real.cos (φ t) / Real.sqrt (48 * ε ^ 6) * a4 t) ^ 2 =
                48 * ε ^ 6 * a5 t ^ 2 - 2 * Real.cos (φ t) * a4 t * a5 t +
                Real.cos (φ t) ^ 2 / (48 * ε ^ 6) * a4 t ^ 2 := by
              field_simp [hs_ne]; rw [hs_sq]; ring
            linarith
          have hcs' : Real.cos (φ t) ^ 2 / (48 * ε ^ 6) * a4 t ^ 2 ≤ 2 / ε ^ 6 * a4 t ^ 2 :=
            mul_le_mul_of_nonneg_right hcs (sq_nonneg (a4 t))
          linarith
        have h1' : (2 * lam + 2 * lamt) * a5 t ^ 2 ≤ -(48 * ε ^ 6) * a5 t ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith : 2 * lam + 2 * lamt ≤ -(48 * ε ^ 6)) (sq_nonneg (a5 t))
        have h2' : (2 * lam + 2 * uCirc (2 * ε) ε (φ t)) * κ * a4 t ^ 2 ≤ -(2 / ε ^ 6) * a4 t ^ 2 :=
          mul_le_mul_of_nonneg_right (by rw [← neg_div]; exact hc2) (sq_nonneg (a4 t))
        linarith
  refine ⟨γ, W, hγ0, hγ_sol, hW0, hW_ode, hker, fun t ht => ?_⟩
  refine ⟨?_, by simp [Q₁]⟩
  have hVt : V t ≤ V 0 := hV_anti ht
  have hV_bound : a5 t ^ 2 + κ * a4 t ^ 2 ≤ Real.exp (-2 * lam * t) * (a5 0 ^ 2 + κ * a4 0 ^ 2) := by
    simp only [V, mul_zero, Real.exp_zero, one_mul] at hVt
    calc a5 t ^ 2 + κ * a4 t ^ 2
        = Real.exp (-2 * lam * t) * (Real.exp (2 * lam * t) * (a5 t ^ 2 + κ * a4 t ^ 2)) := by
            rw [← mul_assoc, ← Real.exp_add, show -2 * lam * t + 2 * lam * t = 0 by ring,
              Real.exp_zero, one_mul]
      _ ≤ Real.exp (-2 * lam * t) * (a5 0 ^ 2 + κ * a4 0 ^ 2) :=
            mul_le_mul_of_nonneg_left hVt (Real.exp_pos _).le
  have hsqrt_init : Real.sqrt (a5 0 ^ 2 + κ * a4 0 ^ 2) ≤ |a5 0| + Real.sqrt κ * |a4 0| := by
    have hrhs_nn : 0 ≤ |a5 0| + Real.sqrt κ * |a4 0| := by positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nn, ?_⟩
    have hsq1 : |a5 0| ^ 2 = a5 0 ^ 2 := sq_abs _
    have hsq2 : (Real.sqrt κ * |a4 0|) ^ 2 = κ * a4 0 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hκ_pos.le, sq_abs]
    have hcross : 0 ≤ 2 * |a5 0| * (Real.sqrt κ * |a4 0|) := by positivity
    calc a5 0 ^ 2 + κ * a4 0 ^ 2
        = |a5 0| ^ 2 + (Real.sqrt κ * |a4 0|) ^ 2 := by rw [hsq1, hsq2]
      _ ≤ |a5 0| ^ 2 + 2 * |a5 0| * (Real.sqrt κ * |a4 0|) + (Real.sqrt κ * |a4 0|) ^ 2 := by linarith
      _ = (|a5 0| + Real.sqrt κ * |a4 0|) ^ 2 := by ring
  have ha5_le : |a5 t| ≤ Real.exp (-lam * t) * (|a5 0| + Real.sqrt κ * |a4 0|) := by
    have h1 : a5 t ^ 2 ≤ Real.exp (-2 * lam * t) * (a5 0 ^ 2 + κ * a4 0 ^ 2) := by
      nlinarith [mul_nonneg hκ_pos.le (sq_nonneg (a4 t))]
    have h2 : |a5 t| ≤ Real.sqrt (Real.exp (-2 * lam * t) * (a5 0 ^ 2 + κ * a4 0 ^ 2)) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (Real.exp_pos _).le,
      show Real.sqrt (Real.exp (-2 * lam * t)) = Real.exp (-lam * t) by
        rw [show -2 * lam * t = ((2 : ℕ) : ℝ) * (-lam * t) by push_cast; ring, Real.exp_nat_mul,
          Real.sqrt_sq (Real.exp_pos _).le]] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hsqrt_init (Real.exp_pos _).le)
  have ha4_le : |a4 t| ≤ Real.exp (-lam * t) * |a4 0| := by
    have h1 : κ * a4 t ^ 2 ≤ Real.exp (-2 * lam * t) * (a5 0 ^ 2 + κ * a4 0 ^ 2) := by
      nlinarith [sq_nonneg (a5 t)]
    -- Simpler direct bound from `a4' = u * a4`, `u ≤ -2*ε ≤ -lam`:
    let G : ℝ → ℝ := fun s => Real.exp (lam * s) * a4 s
    have hG_sq_anti : Antitone (fun s => (G s) ^ 2) :=
      antitone_of_deriv_nonpos
        (fun s => (((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul lam)).mul
          (ha4_d s) |>.pow 2).differentiableAt)
        fun s => by
          have hlin : HasDerivAt (fun r : ℝ => lam * r) lam s :=
            ((hasDerivAt_id s).const_mul lam).congr_deriv (mul_one _)
          have hE : HasDerivAt (fun r : ℝ => Real.exp (lam * r)) (Real.exp (lam * s) * lam) s :=
            (Real.hasDerivAt_exp (lam * s)).comp s hlin
          have hGs_d : HasDerivAt (fun r => G r ^ 2)
              (2 * (lam + uCirc (2 * ε) ε (φ s)) * (Real.exp (lam * s) * a4 s) ^ 2) s :=
            ((hE.mul (ha4_d s)).pow 2).congr_deriv (by
              dsimp only [Pi.mul_apply]; rw [show 2 * ε = ε * 2 by ring]; ring)
          rw [hGs_d.deriv]
          have hε_lt : ε < 1 / 100 := hε.2
          have hu' : lam + uCirc (2 * ε) ε (φ s) ≤ 0 := by
            have h5 : ε ^ 5 ≤ 1 / 100 := by
              have h2 : ε ^ 2 ≤ 1 / 100 := by nlinarith
              have h4 : ε ^ 4 ≤ 1 / 100 := by nlinarith [sq_nonneg ε]
              nlinarith
            dsimp only [lam]; nlinarith [hu_ub s, h5, hε0]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hGt : (Real.exp (lam * t) * a4 t) ^ 2 ≤ (a4 0) ^ 2 := by
      simpa [G] using hG_sq_anti ht
    have hGabs : Real.exp (lam * t) * |a4 t| ≤ |a4 0| := by
      have := Real.sqrt_le_sqrt hGt
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at this
    calc |a4 t| = Real.exp (-lam * t) * (Real.exp (lam * t) * |a4 t|) := by
          rw [← mul_assoc, ← Real.exp_add, show -lam * t + lam * t = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (-lam * t) * |a4 0| := mul_le_mul_of_nonneg_left hGabs (Real.exp_pos _).le
  have hwg_le : |Real.exp (-t) * w.2.1.2| ≤ Real.exp (-lam * t) * |w.2.1.2| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hε_lt : ε < 1 / 100 := hε.2
    have h5 : ε ^ 5 ≤ 1 / 100 := by
      have h2 : ε ^ 2 ≤ 1 / 100 := by nlinarith
      have h4 : ε ^ 4 ≤ 1 / 100 := by nlinarith [sq_nonneg ε]
      nlinarith
    have hlam_le : lam ≤ 1 := by dsimp only [lam]; nlinarith [h5, hε0]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)
  -- Bound `|w.2.1.2|, |a4 0|, |a5 0|` by `2 * ‖P₁ (project x) w‖`
  have hP_proj : α₃_clm (P₁ ε (project x) w) = w.2.1.2 ∧
      α₄_clm (project x) (P₁ ε (project x) w) = a4 0 ∧
      α₅_clm (2 * ε) ε (project x) (P₁ ε (project x) w) = a5 0 := by
    rcases hx with ⟨⟨θ, s⟩, hpx⟩
    have hp := dual_pairings_zero hr0 le_rfl hε (θ, s)
    obtain ⟨h33, h34, h35, h43, h44, h45, h53, h54, h55⟩ := hp
    have hP_app : ∀ u, P₁ ε (project (ι_circle (2 * ε) ε (θ, s))) u =
        α₃_clm u • e₃ + α₄_clm (project (ι_circle (2 * ε) ε (θ, s))) u • e₄ +
        α₅_clm (2 * ε) ε (project (ι_circle (2 * ε) ε (θ, s))) u •
          e₅ (2 * ε) ε (project (ι_circle (2 * ε) ε (θ, s))) := fun _ => rfl
    change project (ι_circle (2 * ε) ε (θ, s)) = project x at hpx
    rw [← hpx, ha4_0, ha5_0, ← hpx]
    refine ⟨?_, ?_, ?_⟩
    · rw [hP_app, map_add, map_add, map_smul, map_smul, map_smul, h33, h34, h35]; simp [α₃_clm]
    · rw [hP_app, map_add, map_add, map_smul, map_smul, map_smul, h43, h44, h45]; simp
    · rw [hP_app, map_add, map_add, map_smul, map_smul, map_smul, h53, h54, h55]; simp
  have h3_le : |w.2.1.2| ≤ ‖P₁ ε (project x) w‖ := by
    rw [← hP_proj.1]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h4_le : |a4 0| ≤ 2 * ‖P₁ ε (project x) w‖ := by
    rw [← hP_proj.2.1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hbound_α4 _ hx) (norm_nonneg _))
  have h5_le : |a5 0| ≤ 2 * ‖P₁ ε (project x) w‖ := by
    rw [← hP_proj.2.2]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hbound_α5 _ hx) (norm_nonneg _))
  have hnorm_P_t : ‖P₁ ε (project (γ t)) (W t)‖ ≤
      |Real.exp (-t) * w.2.1.2| + |a4 t| + |a5 t| := by
    have hd := hW_dual t
    change ‖(α₃_clm (W t)) • e₃ + (α₄_clm (project (γ t)) (W t)) • e₄ +
      (α₅_clm (2 * ε) ε (project (γ t)) (W t)) • e₅ (2 * ε) ε (project (γ t))‖ ≤ _
    rw [hd.1, hd.2.1, hd.2.2]
    have he3 : ‖e₃‖ ≤ 1 := by simp [e₃, Prod.norm_def]
    have he4 : ‖e₄‖ ≤ 1 := by simp [e₄, Prod.norm_def]
    have he5 : ‖e₅ (2 * ε) ε (project (γ t))‖ ≤ 1 := hbound_e5 _ (hγ_mem t)
    calc ‖(Real.exp (-t) * w.2.1.2) • e₃ + a4 t • e₄ + a5 t • e₅ (2 * ε) ε (project (γ t))‖
        ≤ ‖(Real.exp (-t) * w.2.1.2) • e₃ + a4 t • e₄‖ + ‖a5 t • e₅ (2 * ε) ε (project (γ t))‖ :=
            norm_add_le _ _
      _ ≤ (‖(Real.exp (-t) * w.2.1.2) • e₃‖ + ‖a4 t • e₄‖) + ‖a5 t • e₅ (2 * ε) ε (project (γ t))‖ := by
            gcongr; exact norm_add_le _ _
      _ = |Real.exp (-t) * w.2.1.2| * ‖e₃‖ + |a4 t| * ‖e₄‖ + |a5 t| * ‖e₅ (2 * ε) ε (project (γ t))‖ := by
            simp [norm_smul]
      _ ≤ |Real.exp (-t) * w.2.1.2| * 1 + |a4 t| * 1 + |a5 t| * 1 :=
            add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left he3 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left he4 (abs_nonneg _)))
              (mul_le_mul_of_nonneg_left he5 (abs_nonneg _))
      _ = _ := by ring
  calc ‖P₁ ε (project (γ t)) (W t)‖
      ≤ |Real.exp (-t) * w.2.1.2| + |a4 t| + |a5 t| := hnorm_P_t
    _ ≤ Real.exp (-lam * t) * |w.2.1.2| + Real.exp (-lam * t) * |a4 0| +
          Real.exp (-lam * t) * (|a5 0| + Real.sqrt κ * |a4 0|) :=
          add_le_add (add_le_add hwg_le ha4_le) ha5_le
    _ = Real.exp (-lam * t) * (|w.2.1.2| + |a4 0| + (|a5 0| + Real.sqrt κ * |a4 0|)) := by ring
    _ ≤ Real.exp (-lam * t) * (10 * (1 + Real.sqrt κ) * ‖P₁ ε (project x) w‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hs_nn : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg κ
          have hn_nn : 0 ≤ ‖P₁ ε (project x) w‖ := norm_nonneg _
          have hmul4 : Real.sqrt κ * |a4 0| ≤ Real.sqrt κ * (2 * ‖P₁ ε (project x) w‖) :=
            mul_le_mul_of_nonneg_left h4_le hs_nn
          nlinarith [mul_nonneg hs_nn hn_nn]
    _ = C * Real.exp (-lam * t) * ‖P₁ ε (project x) w‖ := by dsimp only [C]; ring

lemma normalTorus_K₂_F {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) :
    normalTorus (speed F_witness ε) (K₂ ε) true := by
  have hε0 : 0 < ε := hε.1
  have hr2 : ε ≤ 2 * ε := by linarith
  have hinv := invariant_K_circle_F (r := ε) (Or.inl rfl) hε
  have hemb := embedding_K_circle (r := ε) hε0 hr2 hε
  have hspl := splitting_K₂ hε
  -- Uniform bound on `cPer ε` (continuous `2π`-periodic function!)
  obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((cPer_continuous hε).continuousOn (s := Icc 0 (2 * Real.pi)))
  set B : ℝ := max Mc 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hcPer_le : ∀ φ, |cPer ε φ| ≤ B := fun φ => by
    have h2pi : 0 < 2 * Real.pi := by positivity
    set k : ℤ := ⌊φ / (2 * Real.pi)⌋
    set ψ : ℝ := φ - (k : ℝ) * (2 * Real.pi)
    have hψ : ψ ∈ Icc 0 (2 * Real.pi) :=
      ⟨by have := Int.floor_le (φ / (2 * Real.pi))
          have := mul_le_mul_of_nonneg_right this h2pi.le
          rw [div_mul_cancel₀ _ h2pi.ne'] at this; linarith,
       by have := Int.lt_floor_add_one (φ / (2 * Real.pi))
          have := mul_le_mul_of_nonneg_right this.le h2pi.le
          rw [div_mul_cancel₀ _ h2pi.ne'] at this; linarith⟩
    have heq : cPer ε φ = cPer ε ψ := by
      have : φ = ψ + (k : ℝ) * (2 * Real.pi) := by ring
      rw [this]; simpa using (cPer_periodic hε).int_mul k ψ
    rw [heq]
    exact (by simpa [Real.norm_eq_abs] using hMc ψ hψ : |cPer ε ψ| ≤ Mc).trans (le_max_left _ _)
  have hbound_cOf : ∀ y ∈ K₂ ε, |cOf ε y| ≤ B := by
    rintro _ ⟨⟨θ, s⟩, rfl⟩
    have := cOf_on_circle hε (φ := 2 * Real.pi * s) (θ := θ) (m := 0)
    simp only [Int.cast_zero, add_zero] at this
    change |cOf ε (project (θ, ((uCirc ε ε (2 * Real.pi * s), 0),
      (-uCirc ε ε (2 * Real.pi * s) ^ 2 / 2, zCirc ε ε (2 * Real.pi * s)))))| ≤ B
    rw [this]; exact hcPer_le _
  have hbound_e5 : ∀ y ∈ K₂ ε, ‖e₅ ε ε y‖ ≤ 1 := by
    rintro _ ⟨⟨θ, s⟩, rfl⟩
    rw [Function.comp_apply]
    have hc := coords_on_circle hε0 hr2 hε (φ := 2 * Real.pi * s) (θ := θ) (m := 0)
    simp only [Int.cast_zero, add_zero] at hc
    have hu := (uCirc_bounds (2 * Real.pi * s) hε0 hr2 hε.2).2.2.2
    have h1 : |Real.cos (2 * Real.pi * s)| ≤ 1 := Real.abs_cos_le_one _
    have h2 : |Real.sin (2 * Real.pi * s)| ≤ 1 := Real.abs_sin_le_one _
    have h3 : |-uCirc ε ε (2 * Real.pi * s) * Real.cos (2 * Real.pi * s)| ≤ 1 := by
      rw [abs_mul, abs_neg]; nlinarith [abs_nonneg (uCirc ε ε (2 * Real.pi * s))]
    change max |(0 : ℝ)| (max (max |cosOf ε ε (project (ι_circle ε ε (θ, s)))| |(0 : ℝ)|)
      (max |-uOf (project (ι_circle ε ε (θ, s))) * cosOf ε ε (project (ι_circle ε ε (θ, s)))|
           |sinOf ε ε (project (ι_circle ε ε (θ, s)))|)) ≤ 1
    dsimp only [ι_circle]
    rw [hc.1, hc.2.1, hc.2.2]
    exact max_le (by norm_num) (max_le (max_le h1 (by norm_num)) (max_le h3 h2))
  have hbound_α4 : ∀ y ∈ K₂ ε, ‖α₄_clm y‖ ≤ 2 := by
    rintro _ ⟨⟨θ, s⟩, rfl⟩
    rw [Function.comp_apply]
    have hc := coords_on_circle hε0 hr2 hε (φ := 2 * Real.pi * s) (θ := θ) (m := 0)
    simp only [Int.cast_zero, add_zero] at hc
    have hu := (uCirc_bounds (2 * Real.pi * s) hε0 hr2 hε.2).2.2.2
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    change |w.2.2.1 + uOf (project (ι_circle ε ε (θ, s))) * w.2.1.1| ≤ 2 * ‖w‖
    have h1 : |w.2.2.1| ≤ ‖w‖ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : |w.2.1.1| ≤ ‖w‖ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hu' : |uCirc ε ε (2 * Real.pi * s)| ≤ 1 := by linarith
    dsimp only [ι_circle]
    rw [hc.1]
    calc |w.2.2.1 + uCirc ε ε (2 * Real.pi * s) * w.2.1.1|
        ≤ |w.2.2.1| + |uCirc ε ε (2 * Real.pi * s)| * |w.2.1.1| := by
            have := abs_add_le w.2.2.1 (uCirc ε ε (2 * Real.pi * s) * w.2.1.1)
            rwa [abs_mul] at this
      _ ≤ ‖w‖ + 1 * ‖w‖ := add_le_add h1 (mul_le_mul hu' h2 (abs_nonneg _) (by norm_num))
      _ = 2 * ‖w‖ := by ring
  have hbound_α5 : ∀ y ∈ K₂ ε, ‖α₅_clm ε ε y‖ ≤ 2 := by
    rintro _ ⟨⟨θ, s⟩, rfl⟩
    rw [Function.comp_apply]
    have hc := coords_on_circle hε0 hr2 hε (φ := 2 * Real.pi * s) (θ := θ) (m := 0)
    simp only [Int.cast_zero, add_zero] at hc
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    change |cosOf ε ε (project (ι_circle ε ε (θ, s))) * w.2.1.1 +
      sinOf ε ε (project (ι_circle ε ε (θ, s))) * w.2.2.2| ≤ 2 * ‖w‖
    have h1 : |w.2.1.1| ≤ ‖w‖ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have h2 : |w.2.2.2| ≤ ‖w‖ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hcc : |Real.cos (2 * Real.pi * s)| ≤ 1 := Real.abs_cos_le_one _
    have hss : |Real.sin (2 * Real.pi * s)| ≤ 1 := Real.abs_sin_le_one _
    dsimp only [ι_circle]
    rw [hc.2.1, hc.2.2]
    calc |Real.cos (2 * Real.pi * s) * w.2.1.1 + Real.sin (2 * Real.pi * s) * w.2.2.2|
        ≤ |Real.cos (2 * Real.pi * s)| * |w.2.1.1| + |Real.sin (2 * Real.pi * s)| * |w.2.2.2| := by
            have := abs_add_le (Real.cos (2 * Real.pi * s) * w.2.1.1) (Real.sin (2 * Real.pi * s) * w.2.2.2)
            rwa [abs_mul, abs_mul] at this
      _ ≤ 1 * ‖w‖ + 1 * ‖w‖ := add_le_add (mul_le_mul hcc h1 (abs_nonneg _) (by norm_num))
            (mul_le_mul hss h2 (abs_nonneg _) (by norm_num))
      _ = 2 * ‖w‖ := by ring
  refine ⟨hinv, ι_circle ε ε, P₂ ε, Q₂ ε, hemb, continuousOn_P₂ hε, continuousOn_Q₂ hε, hspl, ?_⟩
  set lam : ℝ := 18 * ε ^ 6
  set C : ℝ := 3 * (1 + B)
  have hlam_pos : 0 < lam := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨C, lam, hC_pos, hlam_pos, fun x hx w => ?_⟩
  obtain ⟨φ, m, a4, a5, W, hγ0, hφ_ode, hγ_sol, hγ_mem, hW0, hW_ode, hW_dual,
    ha4_d, ha5_d, ha4_0, ha5_0⟩ := exists_circle_variational (r := ε) (Or.inl rfl) hε hx w
  let γ : ℝ → Lift := fun t =>
    (x.1 + t, ((uCirc ε ε (φ t) + (m : ℝ), 0),
      (-uCirc ε ε (φ t) ^ 2 / 2, zCirc ε ε (φ t))))
  -- Decoupled unstable coordinate `a5'(t) = a5(t) - cPer ε (φ t) * a4(t)`!
  let a5' : ℝ → ℝ := fun t => a5 t - cPer ε (φ t) * a4 t
  have ha5'_d : ∀ t, HasDerivAt a5' (6 * ε ^ 5 * zCirc ε ε (φ t) * a5' t) t := by
    intro t
    have hc_d := (cPer_hasDerivAt hε (φ t)).comp t (hφ_ode t)
    refine ((ha5_d t).sub (hc_d.mul (ha4_d t))).congr_deriv ?_
    have hz_ne : zCirc ε ε (φ t) ≠ 0 := by
      have := (zCirc_bounds (φ t) hε0 hr2 hε.2).1; linarith
    have h1 : (aCoeff ε (φ t) * cPer ε (φ t) + bCoeff ε (φ t)) * (ε * zCirc ε ε (φ t)) =
        (6 * ε ^ 5 * zCirc ε ε (φ t) - uCirc ε ε (φ t)) * cPer ε (φ t) + Real.cos (φ t) := by
      unfold aCoeff bCoeff; field_simp [hε0.ne', hz_ne]
    calc 2 * ε * ε ^ 2 * (5 * ε ^ 2 - 2 * ε ^ 2) * zCirc ε ε (φ t) * a5 t + Real.cos (φ t) * a4 t -
          ((aCoeff ε (φ t) * cPer ε (φ t) + bCoeff ε (φ t)) * (ε * zCirc ε ε (φ t)) * a4 t +
            cPer ε (φ t) * (uCirc ε ε (φ t) * a4 t))
        = 2 * ε * ε ^ 2 * (5 * ε ^ 2 - 2 * ε ^ 2) * zCirc ε ε (φ t) * a5 t + Real.cos (φ t) * a4 t -
          (((6 * ε ^ 5 * zCirc ε ε (φ t) - uCirc ε ε (φ t)) * cPer ε (φ t) + Real.cos (φ t)) * a4 t +
            cPer ε (φ t) * (uCirc ε ε (φ t) * a4 t)) := by rw [h1]
      _ = 6 * ε ^ 5 * zCirc ε ε (φ t) * (a5 t - cPer ε (φ t) * a4 t) := by ring
  have ha5'_dual : ∀ t, α₅' ε (project (γ t)) (W t) = a5' t := fun t => by
    have hd := hW_dual t
    have hc := cOf_on_circle hε (φ := φ t) (θ := x.1 + t) (m := m)
    change α₅_clm ε ε (project (γ t)) (W t) - cOf ε (project (γ t)) * α₄_clm (project (γ t)) (W t) =
      a5 t - cPer ε (φ t) * a4 t
    rw [hd.2.1, hd.2.2, show cOf ε (project (γ t)) = cPer ε (φ t) from hc]
  have ha5'_0 : a5' 0 = α₅' ε (project x) w := by
    rw [← ha5'_dual 0, show γ 0 = x from hγ0, hW0]
  -- Closed-form exponential solutions (hence trivial kernel invariance & decay!)
  have hφ_c : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ_ode t).continuousAt
  have ha4_exp : ∀ t, a4 t = Real.exp (∫ s in (0 : ℝ)..t, uCirc ε ε (φ s)) * a4 0 :=
    ode_1D_exp a4 (fun s => uCirc ε ε (φ s))
      (continuous_const.add (continuous_const.mul (Real.continuous_cos.comp hφ_c))) ha4_d
  have ha5'_exp : ∀ t, a5' t = Real.exp (∫ s in (0 : ℝ)..t, 6 * ε ^ 5 * zCirc ε ε (φ s)) * a5' 0 :=
    ode_1D_exp a5' (fun s => 6 * ε ^ 5 * zCirc ε ε (φ s))
      (continuous_const.mul (continuous_const.add (continuous_const.mul (Real.continuous_sin.comp hφ_c))))
      ha5'_d
  -- Kernel invariance of `P₂` and `Q₂`
  have hP2_zero_iff : ∀ y ∈ K₂ ε, ∀ v : Lift,
      P₂ ε y v = 0 ↔ α₃_clm v = 0 ∧ α₄_clm y v = 0 := by
    rintro _ ⟨⟨θ, s⟩, rfl⟩ v
    rw [Function.comp_apply]
    have hp := dual_pairings_zero hε0 hr2 hε (θ, s)
    obtain ⟨h33, h34, h35, h43, h44, h45, _, _, _⟩ := hp
    have hP_app : ∀ u, P₂ ε (project (ι_circle ε ε (θ, s))) u =
        α₃_clm u • e₃ + α₄_clm (project (ι_circle ε ε (θ, s))) u •
          (e₄ + cOf ε (project (ι_circle ε ε (θ, s))) • e₅ ε ε (project (ι_circle ε ε (θ, s)))) :=
      fun _ => rfl
    constructor
    · intro h0
      have h3 : α₃_clm (P₂ ε (project (ι_circle ε ε (θ, s))) v) = 0 := by rw [h0, map_zero]
      have h4 : α₄_clm (project (ι_circle ε ε (θ, s)))
          (P₂ ε (project (ι_circle ε ε (θ, s))) v) = 0 := by rw [h0, map_zero]
      rw [hP_app, map_add, map_smul, map_smul, map_add, map_smul, h33, h34, h35] at h3
      rw [hP_app, map_add, map_smul, map_smul, map_add, map_smul, h43, h44, h45] at h4
      exact ⟨by simpa using h3, by simpa using h4⟩
    · rintro ⟨h3, h4⟩; rw [hP_app, h3, h4]; simp
  have hQ2_zero_iff : ∀ y ∈ K₂ ε, ∀ v : Lift,
      Q₂ ε y v = 0 ↔ α₅' ε y v = 0 := by
    rintro _ ⟨⟨θ, s⟩, rfl⟩ v
    rw [Function.comp_apply]
    have hp := dual_pairings_zero hε0 hr2 hε (θ, s)
    obtain ⟨_, _, _, _, _, h45, _, _, h55⟩ := hp
    have hQ_app : ∀ u, Q₂ ε (project (ι_circle ε ε (θ, s))) u =
        α₅' ε (project (ι_circle ε ε (θ, s))) u • e₅ ε ε (project (ι_circle ε ε (θ, s))) :=
      fun _ => rfl
    have h5'5 : α₅' ε (project (ι_circle ε ε (θ, s))) (e₅ ε ε (project (ι_circle ε ε (θ, s)))) = 1 := by
      change α₅_clm ε ε _ (e₅ ε ε _) - cOf ε _ * α₄_clm _ (e₅ ε ε _) = 1
      rw [h55, h45]; ring
    constructor
    · intro h0
      have h5 : α₅' ε (project (ι_circle ε ε (θ, s)))
          (Q₂ ε (project (ι_circle ε ε (θ, s))) v) = 0 := by rw [h0, map_zero]
      rw [hQ_app, map_smul, h5'5] at h5; simpa using h5
    · intro h5; rw [hQ_app, h5]; simp
  have hker : ∀ t, (P₂ ε (project (γ t)) (W t) = 0 ↔ P₂ ε (project x) w = 0) ∧
      (Q₂ ε (project (γ t)) (W t) = 0 ↔ Q₂ ε (project x) w = 0) := by
    intro t
    rw [hP2_zero_iff _ (hγ_mem t), hP2_zero_iff _ hx,
        hQ2_zero_iff _ (hγ_mem t), hQ2_zero_iff _ hx,
        (hW_dual t).1, (hW_dual t).2.1, ha5'_dual t,
        ha4_exp t, ha5'_exp t, ← ha4_0, ← ha5'_0]
    simp [α₃_clm, (Real.exp_pos _).ne']
  refine ⟨γ, W, hγ0, hγ_sol, hW0, hW_ode, hker, fun t ht => ?_⟩
  have hε_lt : ε < 1 / 100 := hε.2
  have hlam_le_2e : lam ≤ 2 * ε := by
    have h2 : ε ^ 2 ≤ 1 / 100 := by nlinarith
    have h4 : ε ^ 4 ≤ 1 / 100 := by nlinarith [sq_nonneg ε]
    have h5 : ε ^ 5 ≤ 1 / 100 := by nlinarith
    dsimp only [lam]; nlinarith
  have hlam_le_1 : lam ≤ 1 := by linarith
  -- Forward decay of `wg` and `a4`
  have hwg_le : |Real.exp (-t) * w.2.1.2| ≤ Real.exp (-lam * t) * |w.2.1.2| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)
  have ha4_le : |a4 t| ≤ Real.exp (-lam * t) * |a4 0| := by
    rw [ha4_exp t, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have hcont_u : Continuous (fun s => uCirc ε ε (φ s)) :=
      continuous_const.add (continuous_const.mul (Real.continuous_cos.comp hφ_c))
    have hle_int : (∫ s in (0 : ℝ)..t, uCirc ε ε (φ s)) ≤ ∫ _ in (0 : ℝ)..t, -lam :=
      intervalIntegral.integral_mono_on ht (hcont_u.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) fun s _ => by
          have := (uCirc_bounds (φ s) hε0 hr2 hε.2).2.1
          change uCirc ε ε (φ s) ≤ -lam
          linarith
    simpa [sub_zero, mul_comm] using hle_int
  -- Backward decay of `a5'`
  have ha5'_le : |a5' (-t)| ≤ Real.exp (-lam * t) * |a5' 0| := by
    rw [ha5'_exp (-t), abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have hcont_l : Continuous (fun s => 6 * ε ^ 5 * zCirc ε ε (φ s)) :=
      continuous_const.mul (continuous_const.add (continuous_const.mul (Real.continuous_sin.comp hφ_c)))
    have hge_int : (∫ _ in (-t)..(0 : ℝ), lam) ≤ ∫ s in (-t)..(0 : ℝ), 6 * ε ^ 5 * zCirc ε ε (φ s) :=
      intervalIntegral.integral_mono_on (show -t ≤ 0 by linarith)
        (continuous_const.intervalIntegrable (-t) 0) (hcont_l.intervalIntegrable (-t) 0) fun s _ => by
          have h3 : 3 * ε ≤ zCirc ε ε (φ s) := by
            unfold zCirc; nlinarith [Real.neg_one_le_sin (φ s)]
          change 18 * ε ^ 6 ≤ 6 * ε ^ 5 * zCirc ε ε (φ s)
          nlinarith [pow_pos hε0 5, h3]
    rw [intervalIntegral.integral_symm (-t) 0]
    simp only [intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul] at hge_int
    linarith
  -- Bound `|w.2.1.2|, |a4 0|` by `‖P₂ x w‖` and `|a5' 0|` by `‖Q₂ x w‖`
  have hPQ_proj :
      α₃_clm (P₂ ε (project x) w) = w.2.1.2 ∧
      α₄_clm (project x) (P₂ ε (project x) w) = a4 0 ∧
      α₅' ε (project x) (Q₂ ε (project x) w) = a5' 0 := by
    rcases hx with ⟨⟨θ, s⟩, hpx⟩
    have hp := dual_pairings_zero hε0 hr2 hε (θ, s)
    obtain ⟨h33, h34, h35, h43, h44, h45, _, _, h55⟩ := hp
    change project (ι_circle ε ε (θ, s)) = project x at hpx
    rw [← hpx, ha4_0, ha5'_0, ← hpx]
    have hP_app : ∀ u, P₂ ε (project (ι_circle ε ε (θ, s))) u =
        α₃_clm u • e₃ + α₄_clm (project (ι_circle ε ε (θ, s))) u •
          (e₄ + cOf ε (project (ι_circle ε ε (θ, s))) • e₅ ε ε (project (ι_circle ε ε (θ, s)))) :=
      fun _ => rfl
    have hQ_app : ∀ u, Q₂ ε (project (ι_circle ε ε (θ, s))) u =
        α₅' ε (project (ι_circle ε ε (θ, s))) u • e₅ ε ε (project (ι_circle ε ε (θ, s))) :=
      fun _ => rfl
    have h5'5 : α₅' ε (project (ι_circle ε ε (θ, s))) (e₅ ε ε (project (ι_circle ε ε (θ, s)))) = 1 := by
      change α₅_clm ε ε _ (e₅ ε ε _) - cOf ε _ * α₄_clm _ (e₅ ε ε _) = 1
      rw [h55, h45]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hP_app, map_add, map_smul, map_smul, map_add, map_smul, h33, h34, h35]; simp [α₃_clm]
    · rw [hP_app, map_add, map_smul, map_smul, map_add, map_smul, h43, h44, h45]; simp
    · rw [hQ_app, map_smul, h5'5]; simp
  have h3_le : |w.2.1.2| ≤ ‖P₂ ε (project x) w‖ := by
    rw [← hPQ_proj.1]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h4_le : |a4 0| ≤ 2 * ‖P₂ ε (project x) w‖ := by
    rw [← hPQ_proj.2.1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hbound_α4 _ hx) (norm_nonneg _))
  have h5'_le : |a5' 0| ≤ (2 + 2 * B) * ‖Q₂ ε (project x) w‖ := by
    rw [← hPQ_proj.2.2]
    have hα5'_norm : ‖α₅' ε (project x)‖ ≤ 2 + 2 * B :=
      calc ‖α₅_clm ε ε (project x) - cOf ε (project x) • α₄_clm (project x)‖
          ≤ ‖α₅_clm ε ε (project x)‖ + |cOf ε (project x)| * ‖α₄_clm (project x)‖ := by
              have := norm_sub_le (α₅_clm ε ε (project x)) (cOf ε (project x) • α₄_clm (project x))
              rwa [norm_smul, Real.norm_eq_abs] at this
        _ ≤ 2 + B * 2 := add_le_add (hbound_α5 _ hx)
              (mul_le_mul (hbound_cOf _ hx) (hbound_α4 _ hx) (norm_nonneg _) hB_nn)
        _ = 2 + 2 * B := by ring
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hα5'_norm (norm_nonneg _))
  constructor
  · have he3 : ‖e₃‖ ≤ 1 := by simp [e₃, Prod.norm_def]
    have he4' : ‖e₄' ε (project (γ t))‖ ≤ 1 + B := by
      calc ‖e₄ + cOf ε (project (γ t)) • e₅ ε ε (project (γ t))‖
          ≤ ‖e₄‖ + |cOf ε (project (γ t))| * ‖e₅ ε ε (project (γ t))‖ := by
              have := norm_add_le e₄ (cOf ε (project (γ t)) • e₅ ε ε (project (γ t)))
              rwa [norm_smul, Real.norm_eq_abs] at this
        _ ≤ 1 + B * 1 := add_le_add (by simp [e₄, Prod.norm_def])
              (mul_le_mul (hbound_cOf _ (hγ_mem t)) (hbound_e5 _ (hγ_mem t)) (norm_nonneg _) hB_nn)
        _ = 1 + B := by ring
    have hnorm_P : ‖P₂ ε (project (γ t)) (W t)‖ ≤
        |Real.exp (-t) * w.2.1.2| + |a4 t| * (1 + B) := by
      change ‖(α₃_clm (W t)) • e₃ + (α₄_clm (project (γ t)) (W t)) • e₄' ε (project (γ t))‖ ≤ _
      rw [(hW_dual t).1, (hW_dual t).2.1]
      calc ‖(Real.exp (-t) * w.2.1.2) • e₃ + a4 t • e₄' ε (project (γ t))‖
          ≤ ‖(Real.exp (-t) * w.2.1.2) • e₃‖ + ‖a4 t • e₄' ε (project (γ t))‖ := norm_add_le _ _
        _ = |Real.exp (-t) * w.2.1.2| * ‖e₃‖ + |a4 t| * ‖e₄' ε (project (γ t))‖ := by
              simp [norm_smul]
        _ ≤ |Real.exp (-t) * w.2.1.2| * 1 + |a4 t| * (1 + B) := by gcongr
        _ = _ := by ring
    calc ‖P₂ ε (project (γ t)) (W t)‖
        ≤ Real.exp (-lam * t) * (|w.2.1.2| + |a4 0| * (1 + B)) := by nlinarith [hwg_le, ha4_le, hB_nn]
      _ ≤ Real.exp (-lam * t) * (3 * (1 + B) * ‖P₂ ε (project x) w‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            nlinarith [h3_le, h4_le, hB_nn, norm_nonneg (P₂ ε (project x) w)]
      _ = C * Real.exp (-lam * t) * ‖P₂ ε (project x) w‖ := by dsimp only [C]; ring
  · have hnorm_Q : ‖Q₂ ε (project (γ (-t))) (W (-t))‖ ≤ |a5' (-t)| := by
      change ‖(α₅' ε (project (γ (-t))) (W (-t))) • e₅ ε ε (project (γ (-t)))‖ ≤ _
      rw [ha5'_dual (-t), norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hbound_e5 _ (hγ_mem (-t)))
    calc ‖Q₂ ε (project (γ (-t))) (W (-t))‖
        ≤ Real.exp (-lam * t) * |a5' 0| := hnorm_Q.trans ha5'_le
      _ ≤ Real.exp (-lam * t) * (3 * (1 + B) * ‖Q₂ ε (project x) w‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            nlinarith [h5'_le, hB_nn, norm_nonneg (Q₂ ε (project x) w)]
      _ = C * Real.exp (-lam * t) * ‖Q₂ ε (project x) w‖ := by dsimp only [C]; ring

/-! ### Transfer of `normalTorus` from `F_witness` to `G_witness` and `common_K1_K2` -/

lemma normalTorus_K_circle_G {r ε : ℝ} {saddle : Bool} (hr : r = ε ∨ r = 2 * ε)
    (hε : ε ∈ Ioo 0 ε₀Val) (hF : normalTorus (speed F_witness ε) (K_circle r ε) saddle) :
    normalTorus (speed G_witness ε) (K_circle r ε) saddle := by
  obtain ⟨_, ι, P, Q, hemb, hPc, hQc, hspl, C, lam, hC, hlam, hrates⟩ := hF
  refine ⟨invariant_K_circle_G hr hε, ι, P, Q, hemb, hPc, hQc, hspl, C, lam, hC, hlam,
    fun x hx w => ?_⟩
  obtain ⟨γ, W, hγ0, hγ_sol, hW0, hW_ode, hker, hdecay⟩ := hrates x hx w
  -- Wait: we need `project (γ t) ∈ K_circle r ε` to transfer `speed G =ᶠ speed F`.
  -- Reconstruct via `exists_circle_traj`? Even simpler: `hγ_sol` is unique!
  have hmem_t : ∀ t, project (γ t) ∈ K_circle r ε := by
    obtain ⟨φ, m, h0, _, hsol', hmem'⟩ := exists_circle_traj hr hε hx
    obtain ⟨K, hK⟩ := speedSecF_global_lipschitz ε
    have hLip : LipschitzWith K (speed F_witness ε) := by
      refine LipschitzWith.of_dist_le_mul (α := Lift) (β := Lift) (K := K) fun a b => ?_
      have h1 : dist a.2 b.2 ≤ dist a b := le_max_right _ _
      change max (dist (1 : ℝ) 1) (dist (speedSecF ε a.2) (speedSecF ε b.2)) ≤ (K : ℝ) * dist a b
      rw [dist_self, max_eq_right dist_nonneg]
      exact (hK.dist_le_mul a.2 b.2).trans (mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg K))
    have huniq := (exists_unique_global_solution hLip x)
    have heq : γ = fun t => (x.1 + t, ((uCirc r ε (φ t) + (m : ℝ), 0),
        (-uCirc r ε (φ t) ^ 2 / 2, zCirc r ε (φ t)))) :=
      huniq.unique ⟨hγ0, hγ_sol⟩ ⟨h0, hsol'⟩
    intro t; rw [heq]; exact hmem' t
  refine ⟨γ, W, hγ0, fun t => ?_, hW0, fun t => ?_, hker, hdecay⟩
  · have hev := speed_G_eventuallyEq_F_on_K_circle hr hε (hmem_t t)
    rw [hev.eq_of_nhds]; exact hγ_sol t
  · have hev := speed_G_eventuallyEq_F_on_K_circle hr hε (hmem_t t)
    rw [hev.fderiv_eq]; exact hW_ode t

lemma common_K1_K2 {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) :
    common (speed F_witness ε) (speed G_witness ε) (K₁ ε) (K₂ ε) := by
  have h1F := normalTorus_K₁_F hε
  have h2F := normalTorus_K₂_F hε
  exact ⟨K1_ne_K2 hε, h1F,
    normalTorus_K_circle_G (r := 2 * ε) (Or.inr rfl) hε h1F,
    h2F,
    normalTorus_K_circle_G (r := ε) (Or.inl rfl) hε h2F⟩

end Canard11.Proof
