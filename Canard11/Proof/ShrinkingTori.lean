module

public import Canard11.Proof.PassageAndGlobal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Shrinking invariant tori `K₁ ε` and `K₂ ε` — geometry, embedding, invariance, and basis

For `ε ∈ (0, ε₀Val)` and `r ∈ {2 * ε, ε}`, the circles
`(u, g, y, z) = (-4ε + r cos φ, 0, -u²/2, 4ε + r sin φ)`
sweep out two exact invariant two-tori `K₁ ε` (`r = 2ε`, attracting) and
`K₂ ε` (`r = ε`, saddle) in BOTH `F_witness` and `G_witness`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff NNReal

namespace Canard11.Proof

/-! ### Circle coordinates and torus sets -/

def uCirc (r ε φ : ℝ) : ℝ := -4 * ε + r * Real.cos φ
def zCirc (r ε φ : ℝ) : ℝ := 4 * ε + r * Real.sin φ

def ι_circle (r ε : ℝ) (p : Plane) : Lift :=
  let u := uCirc r ε (2 * Real.pi * p.2)
  let z := zCirc r ε (2 * Real.pi * p.2)
  (p.1, ((u, 0), (-u ^ 2 / 2, z)))

def K_circle (r ε : ℝ) : Set Space :=
  Set.range (project ∘ ι_circle r ε)

def K₁ (ε : ℝ) : Set Space := K_circle (2 * ε) ε
def K₂ (ε : ℝ) : Set Space := K_circle ε ε

/-! ### Basic geometric bounds on `K_circle r ε` for `0 < r ≤ 2 * ε` -/

lemma uCirc_bounds {r ε : ℝ} (φ : ℝ) (hr0 : 0 < r) (hr2 : r ≤ 2 * ε) (hε : ε < ε₀Val) :
    -6 * ε ≤ uCirc r ε φ ∧ uCirc r ε φ ≤ -2 * ε ∧ |uCirc r ε φ| ≤ 6 * ε ∧
    |uCirc r ε φ| < 1 / 16 := by
  have hc1 : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
  have hc2 : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hlo : -6 * ε ≤ uCirc r ε φ := by unfold uCirc; nlinarith
  have hhi : uCirc r ε φ ≤ -2 * ε := by unfold uCirc; nlinarith
  have habs : |uCirc r ε φ| ≤ 6 * ε := abs_le.mpr ⟨by linarith, by
    have hε0 : 0 < ε := by linarith
    linarith⟩
  have hlt : |uCirc r ε φ| < 1 / 16 := by unfold ε₀Val at hε; linarith
  exact ⟨hlo, hhi, habs, hlt⟩

lemma zCirc_bounds {r ε : ℝ} (φ : ℝ) (hr0 : 0 < r) (hr2 : r ≤ 2 * ε) (hε : ε < ε₀Val) :
    2 * ε ≤ zCirc r ε φ ∧ zCirc r ε φ ≤ 6 * ε ∧ |zCirc r ε φ| ≤ 6 * ε ∧
    |zCirc r ε φ| < 1 / 16 := by
  have hs1 : -1 ≤ Real.sin φ := Real.neg_one_le_sin φ
  have hs2 : Real.sin φ ≤ 1 := Real.sin_le_one φ
  have hlo : 2 * ε ≤ zCirc r ε φ := by unfold zCirc; nlinarith
  have hhi : zCirc r ε φ ≤ 6 * ε := by unfold zCirc; nlinarith
  have hε0 : 0 < ε := by linarith
  have habs : |zCirc r ε φ| ≤ 6 * ε := abs_le.mpr ⟨by linarith, hhi⟩
  have hlt : |zCirc r ε φ| < 1 / 16 := by unfold ε₀Val at hε; linarith
  exact ⟨hlo, hhi, habs, hlt⟩

lemma yCirc_abs_lt {r ε : ℝ} (φ : ℝ) (hr0 : 0 < r) (hr2 : r ≤ 2 * ε) (hε : ε < ε₀Val) :
    |-uCirc r ε φ ^ 2 / 2| < 1 / 4 := by
  have hu := (uCirc_bounds φ hr0 hr2 hε).2.2.2
  rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [abs_le.mp hu.le]

lemma rSq_circ (r ε φ : ℝ) : rSq (uCirc r ε φ) (zCirc r ε φ) ε = r ^ 2 := by
  unfold rSq uCirc zCirc
  have hsc := Real.cos_sq_add_sin_sq φ
  nlinarith

lemma pPoly_circ_eq_zero {r ε φ : ℝ} (hr : r = ε ∨ r = 2 * ε) :
    pPoly (uCirc r ε φ) (zCirc r ε φ) ε = 0 := by
  unfold pPoly
  rw [rSq_circ]
  rcases hr with rfl | rfl <;> ring

lemma Uglob_circ {r ε φ : ℝ} (hr : r = ε ∨ r = 2 * ε) (hε0 : 0 < ε) (hε1 : ε < ε₀Val) :
    Uglob (uCirc r ε φ) (zCirc r ε φ) ε = -r * Real.sin φ * zCirc r ε φ := by
  have hr0 : 0 < r := by rcases hr with rfl | rfl <;> linarith
  have hr2 : r ≤ 2 * ε := by rcases hr with rfl | rfl <;> linarith
  have hu := (uCirc_bounds φ hr0 hr2 hε1).2.2.2
  rw [Uglob, chi_eq_one_of_mem (by linarith), uLoc_eq_of_abs_lt_half (by linarith),
    uPoly, pPoly_circ_eq_zero hr]
  unfold zCirc; ring

lemma Zglob_circ {r ε φ : ℝ} (hr : r = ε ∨ r = 2 * ε) (hε0 : 0 < ε) (hε1 : ε < ε₀Val) :
    Zglob (uCirc r ε φ) (zCirc r ε φ) ε = r * Real.cos φ * zCirc r ε φ := by
  have hr0 : 0 < r := by rcases hr with rfl | rfl <;> linarith
  have hr2 : r ≤ 2 * ε := by rcases hr with rfl | rfl <;> linarith
  have hu := (uCirc_bounds φ hr0 hr2 hε1).2.2.2
  rw [Zglob, chi_eq_one_of_mem (by linarith), uLoc_eq_of_abs_lt_half (by linarith),
    zPoly, pPoly_circ_eq_zero hr]
  unfold uCirc; ring

/-! ### Distinctness of `K₁ ε`, `K₂ ε`, `T_global` -/

lemma K1_ne_K2 {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) : K₁ ε ≠ K₂ ε := by
  intro heq
  have hmem1 : project (ι_circle (2 * ε) ε (0, 1 / 4)) ∈ K₁ ε := ⟨(0, 1 / 4), rfl⟩
  rw [heq] at hmem1
  rcases hmem1 with ⟨⟨θ, s⟩, hs⟩
  have hz_eq := ((project_eq_iff _ _).mp hs).2.2.2
  have hz : zCirc ε ε (2 * Real.pi * s) = zCirc (2 * ε) ε (2 * Real.pi * (1 / 4)) :=
    congrArg Prod.snd hz_eq
  have hhi := (zCirc_bounds (2 * Real.pi * s) hε.1 (by linarith [hε.1]) hε.2).2.1
  have hsin : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  unfold zCirc at hhi hz
  have h1 : Real.sin (2 * Real.pi * s) ≤ 1 := Real.sin_le_one _
  nlinarith [hε.1]

lemma T_global_ne_K_circle {r ε : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2 * ε)
    (hε : ε ∈ Ioo 0 ε₀Val) : T_global ≠ K_circle r ε := by
  intro heq
  have hmem : project (ι_circle r ε (0, 0)) ∈ K_circle r ε := ⟨(0, 0), rfl⟩
  rw [← heq] at hmem
  rcases hmem with ⟨⟨θ, u⟩, hu⟩
  have hz_eq := congrArg Prod.snd ((project_eq_iff _ _).mp hu).2.2.2
  have hz0 : zCirc r ε (2 * Real.pi * 0) = 0 := hz_eq.symm
  have hlo := (zCirc_bounds (2 * Real.pi * 0) hr0 hr2 hε.2).1
  linarith [hε.1]

/-! ### `shrinks K₁ cycle_set` and `shrinks K₂ cycle_set` -/

lemma dist_coe_unitAddCircle_zero_le (u : ℝ) :
    dist (u : UnitAddCircle) (0 : UnitAddCircle) ≤ |u| := by
  rw [dist_zero_right]
  have h : ‖(u : UnitAddCircle)‖ ≤ ‖u‖ := QuotientAddGroup.norm_mk_le_norm
  simpa [Real.norm_eq_abs] using h

lemma shrinks_K_circle (k : ℝ) (hk0 : 0 < k) (hk2 : k ≤ 2) :
    shrinks (fun ε => K_circle (k * ε) ε) cycle_set := by
  intro rad hrad
  refine ⟨min ε₀Val (rad / 7), lt_min ε₀Val_pos (by linarith), fun ε hε => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < ε₀Val := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεr : ε < rad / 7 := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hr0 : 0 < k * ε := mul_pos hk0 hε0
  have hr2 : k * ε ≤ 2 * ε := mul_le_mul_of_nonneg_right hk2 hε0.le
  have hcycle_pt : ∀ θ : ℝ, ((θ : UnitAddCircle), (0 : UnitAddCircle), (0 : ℝ), (0, 0)) ∈ cycle_set := by
    intro θ
    set s : ℝ := θ - (⌊θ⌋ : ℝ)
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le θ), by linarith [Int.lt_floor_add_one θ]⟩
    refine ⟨s, hs, ?_⟩
    have htr : trajF 0 0 0 s = (s, ((0, 0), (0, 0))) := by
      have h0 := flowSec_zero_on_layer 0 0 s
      rw [pFun_zero] at h0
      exact Prod.ext (zero_add s) h0
    change project (trajF 0 0 0 s) = _
    rw [htr]
    apply (project_eq_iff (s, ((0, 0), (0, 0))) (θ, ((0, 0), (0, 0)))).mpr
    exact ⟨⟨-⌊θ⌋, by change s = θ + ((-⌊θ⌋ : ℤ) : ℝ); dsimp only [s]; push_cast; ring⟩, ⟨0, by simp⟩, rfl, rfl⟩
  have hdist_le : ∀ θ φ : ℝ,
      dist (project (ι_circle (k * ε) ε (θ, φ)))
           ((θ : UnitAddCircle), (0 : UnitAddCircle), (0 : ℝ), (0, 0)) < rad := by
    intro θ φ
    have hu := (uCirc_bounds (2 * Real.pi * φ) hr0 hr2 hε1).2.2.1
    have hu_lt := (uCirc_bounds (2 * Real.pi * φ) hr0 hr2 hε1).2.2.2
    have hz := (zCirc_bounds (2 * Real.pi * φ) hr0 hr2 hε1).2.2.1
    have hy : |-uCirc (k * ε) ε (2 * Real.pi * φ) ^ 2 / 2| ≤ 6 * ε := by
      rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_le.mp hu, abs_le.mp hu_lt.le]
    have hdu : dist ((uCirc (k * ε) ε (2 * Real.pi * φ) : ℝ) : UnitAddCircle) (0 : UnitAddCircle) ≤ 6 * ε :=
      (dist_coe_unitAddCircle_zero_le _).trans hu
    change max (dist (θ : UnitAddCircle) (θ : UnitAddCircle))
      (max (dist ((uCirc (k * ε) ε (2 * Real.pi * φ) : ℝ) : UnitAddCircle) 0)
        (max (dist (0 : ℝ) 0)
          (max (dist (-uCirc (k * ε) ε (2 * Real.pi * φ) ^ 2 / 2) 0)
               (dist (zCirc (k * ε) ε (2 * Real.pi * φ)) 0)))) < rad
    rw [dist_self, dist_self, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    refine max_lt hrad (max_lt (by linarith) (max_lt hrad (max_lt (by linarith) (by linarith))))
  constructor
  · rintro _ ⟨⟨θ, φ⟩, rfl⟩
    exact ⟨((θ : UnitAddCircle), (0 : UnitAddCircle), (0 : ℝ), (0, 0)), hcycle_pt θ, hdist_le θ φ⟩
  · rintro _ ⟨s, _, rfl⟩
    have htr : trajF 0 0 0 s = (s, ((0, 0), (0, 0))) := by
      have h0 := flowSec_zero_on_layer 0 0 s
      rw [pFun_zero] at h0
      exact Prod.ext (zero_add s) h0
    refine ⟨project (ι_circle (k * ε) ε (s, 0)), ⟨(s, 0), rfl⟩, ?_⟩
    change dist (project (ι_circle (k * ε) ε (s, 0))) (project (trajF 0 0 0 s)) < rad
    rw [htr]
    exact hdist_le s 0

lemma shrinks_K1 : shrinks K₁ cycle_set := shrinks_K_circle 2 (by norm_num) le_rfl
lemma shrinks_K2 : shrinks K₂ cycle_set := by
  have := shrinks_K_circle 1 (by norm_num) (by norm_num)
  have heq : (fun ε => K_circle (1 * ε) ε) = K₂ := funext fun ε => by simp [K₂]
  rwa [heq] at this

/-! ### `embedding (ι_circle r ε) (K_circle r ε)` -/

lemma embedding_K_circle {r ε : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2 * ε) (hε : ε ∈ Ioo 0 ε₀Val) :
    embedding (ι_circle r ε) (K_circle r ε) := by
  have hsm_u : ContDiff ℝ 1 (fun p : Plane => uCirc r ε (2 * Real.pi * p.2)) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)))
  have hsm_z : ContDiff ℝ 1 (fun p : Plane => zCirc r ε (2 * Real.pi * p.2)) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)))
  have hsm : ContDiff ℝ 1 (ι_circle r ε) :=
    contDiff_fst.prodMk
      ((hsm_u.prodMk contDiff_const).prodMk (((hsm_u.pow 2).neg.div_const 2).prodMk hsm_z))
  refine ⟨rfl, hsm, ?_, ?_⟩
  · intro p v₁ v₂ hv
    have hdiff : DifferentiableAt ℝ (ι_circle r ε) p := hsm.differentiable (by norm_num) p
    set φ : ℝ := 2 * Real.pi * p.2
    have hda : HasDerivAt (fun a => ι_circle r ε (a, p.2)) (1, ((0, 0), (0, 0))) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (((uCirc r ε φ, 0), (-uCirc r ε φ ^ 2 / 2, zCirc r ε φ)) : Section))
    have hfa : fderiv ℝ (ι_circle r ε) p (1, 0) = (1, ((0, 0), (0, 0))) :=
      (hdiff.hasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => (a, p.2)) p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).unique hda
    have hdu : HasDerivAt (fun s => uCirc r ε (2 * Real.pi * s))
        (-(2 * Real.pi * r * Real.sin φ)) p.2 := by
      have h1 : HasDerivAt (fun s => Real.cos (2 * Real.pi * s))
          (-Real.sin φ * (2 * Real.pi)) p.2 :=
        (Real.hasDerivAt_cos φ).comp p.2 (((hasDerivAt_id p.2).const_mul (2 * Real.pi)).congr_deriv (by ring))
      exact ((h1.const_mul r).const_add (-4 * ε)).congr_deriv (by ring)
    have hdz : HasDerivAt (fun s => zCirc r ε (2 * Real.pi * s))
        (2 * Real.pi * r * Real.cos φ) p.2 := by
      have h1 : HasDerivAt (fun s => Real.sin (2 * Real.pi * s))
          (Real.cos φ * (2 * Real.pi)) p.2 :=
        (Real.hasDerivAt_sin φ).comp p.2 (((hasDerivAt_id p.2).const_mul (2 * Real.pi)).congr_deriv (by ring))
      exact ((h1.const_mul r).const_add (4 * ε)).congr_deriv (by ring)
    have hdy : HasDerivAt (fun s => -(uCirc r ε (2 * Real.pi * s)) ^ 2 / 2)
        (2 * Real.pi * r * uCirc r ε φ * Real.sin φ) p.2 :=
      (((hdu.pow 2).neg).div_const 2).congr_deriv (by ring)
    have hdb : HasDerivAt (fun s => ι_circle r ε (p.1, s))
        (0, ((-(2 * Real.pi * r * Real.sin φ), 0),
          (2 * Real.pi * r * uCirc r ε φ * Real.sin φ, 2 * Real.pi * r * Real.cos φ))) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk ((hdu.prodMk (hasDerivAt_const p.2 0)).prodMk (hdy.prodMk hdz))
    have hfb : fderiv ℝ (ι_circle r ε) p (0, 1) =
        (0, ((-(2 * Real.pi * r * Real.sin φ), 0),
          (2 * Real.pi * r * uCirc r ε φ * Real.sin φ, 2 * Real.pi * r * Real.cos φ))) :=
      (hdiff.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (p.1, s)) p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).unique hdb
    have hsub : fderiv ℝ (ι_circle r ε) p (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    have hdecomp : v₁ - v₂ = (v₁.1 - v₂.1) • (1, 0) + (v₁.2 - v₂.2) • (0, 1) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, hfa, hfb] at hsub
    have h1 : v₁.1 - v₂.1 = 0 := by
      have := congrArg (fun a : Lift => a.1) hsub; simpa using this
    have hs : (v₁.2 - v₂.2) * (-(2 * Real.pi * r * Real.sin φ)) = 0 := by
      have := congrArg (fun a : Lift => a.2.1.1) hsub; simpa using this
    have hc : (v₁.2 - v₂.2) * (2 * Real.pi * r * Real.cos φ) = 0 := by
      have := congrArg (fun a : Lift => a.2.2.2) hsub; simpa using this
    have hsq : ((v₁.2 - v₂.2) * (2 * Real.pi * r)) ^ 2 = 0 := by
      have h1' : ((v₁.2 - v₂.2) * (2 * Real.pi * r * Real.sin φ)) ^ 2 = 0 := by
        rw [show (v₁.2 - v₂.2) * (2 * Real.pi * r * Real.sin φ) =
          -((v₁.2 - v₂.2) * (-(2 * Real.pi * r * Real.sin φ))) by ring, hs, neg_zero, zero_pow (by norm_num)]
      have h2' : ((v₁.2 - v₂.2) * (2 * Real.pi * r * Real.cos φ)) ^ 2 = 0 := by
        rw [hc, zero_pow (by norm_num)]
      have hsc := Real.sin_sq_add_cos_sq φ
      calc ((v₁.2 - v₂.2) * (2 * Real.pi * r)) ^ 2
          = ((v₁.2 - v₂.2) * (2 * Real.pi * r * Real.sin φ)) ^ 2 +
            ((v₁.2 - v₂.2) * (2 * Real.pi * r * Real.cos φ)) ^ 2 := by
              nlinarith [hsc]
        _ = 0 := by rw [h1', h2', add_zero]
    have hmul0 : (v₁.2 - v₂.2) * (2 * Real.pi * r) = 0 := sq_eq_zero_iff.mp hsq
    have hpos : 0 < 2 * Real.pi * r := by positivity
    have h2 : v₁.2 - v₂.2 = 0 := (mul_eq_zero.mp hmul0).resolve_right hpos.ne'
    ext <;> linarith
  · intro p q
    rw [project_eq_iff]
    constructor
    · rintro ⟨⟨k, hk⟩, ⟨m, hm⟩, _, hyz⟩
      have hu1 := (uCirc_bounds (2 * Real.pi * p.2) hr0 hr2 hε.2).2.2.2
      have hu2 := (uCirc_bounds (2 * Real.pi * q.2) hr0 hr2 hε.2).2.2.2
      have hm_eq : uCirc r ε (2 * Real.pi * p.2) = uCirc r ε (2 * Real.pi * q.2) + (m : ℝ) := hm
      have hm0 : m = 0 := by
        have hlt : |(m : ℝ)| < 1 := by
          have : (m : ℝ) = uCirc r ε (2 * Real.pi * p.2) - uCirc r ε (2 * Real.pi * q.2) := by
            linarith
          rw [this]
          linarith [abs_sub (uCirc r ε (2 * Real.pi * p.2)) (uCirc r ε (2 * Real.pi * q.2))]
        have hlt_int : |m| < 1 := by exact_mod_cast hlt
        exact Int.abs_lt_one_iff.mp hlt_int
      rw [hm0, Int.cast_zero, add_zero] at hm_eq
      have hcos : Real.cos (2 * Real.pi * q.2) = Real.cos (2 * Real.pi * p.2) := by
        unfold uCirc at hm_eq; nlinarith
      have hsin : Real.sin (2 * Real.pi * q.2) = Real.sin (2 * Real.pi * p.2) := by
        have hz : zCirc r ε (2 * Real.pi * p.2) = zCirc r ε (2 * Real.pi * q.2) :=
          congrArg Prod.snd hyz
        unfold zCirc at hz; nlinarith
      have hexp : Complex.exp ((2 * Real.pi * q.2 : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * p.2 : ℝ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
      obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have hreal : 2 * Real.pi * q.2 = 2 * Real.pi * p.2 + (j : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hj
        simpa [mul_assoc] using this
      have hj_eq : q.2 = p.2 + (j : ℝ) := by
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        exact mul_left_cancel₀ hpi (by linarith)
      exact ⟨⟨-k, by change p.1 = q.1 + (k : ℝ) at hk; push_cast; linarith⟩, ⟨j, hj_eq⟩⟩
    · rintro ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
      have hu_eq : uCirc r ε (2 * Real.pi * q.2) = uCirc r ε (2 * Real.pi * p.2) := by
        unfold uCirc
        rw [hj, show 2 * Real.pi * (p.2 + (j : ℝ)) = 2 * Real.pi * p.2 + (j : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi]
      have hz_eq : zCirc r ε (2 * Real.pi * q.2) = zCirc r ε (2 * Real.pi * p.2) := by
        unfold zCirc
        rw [hj, show 2 * Real.pi * (p.2 + (j : ℝ)) = 2 * Real.pi * p.2 + (j : ℝ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi]
      refine ⟨⟨-k, by change p.1 = q.1 + ((-k : ℤ) : ℝ); push_cast; linarith⟩,
        ⟨0, by change uCirc r ε (2 * Real.pi * p.2) = uCirc r ε (2 * Real.pi * q.2) + ((0 : ℤ) : ℝ); rw [hu_eq, Int.cast_zero, add_zero]⟩,
        rfl, by simp [ι_circle, hu_eq, hz_eq]⟩

/-! ### Phase ODE on the circle and invariance of `K_circle r ε` -/

/-- The 1D periodic angular ODE `φ̇ = ε * (4ε + r sin φ)` on the circle. -/
def angVel (r ε φ : ℝ) : ℝ := ε * zCirc r ε φ

lemma angVel_lipschitz {r ε : ℝ} (hr0 : 0 < r) (hε0 : 0 < ε) :
    LipschitzWith ⟨ε * r, mul_nonneg hε0.le hr0.le⟩ (angVel r ε) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [angVel, zCirc, Real.dist_eq]
  have hsin : |Real.sin a - Real.sin b| ≤ |a - b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul a b
  calc |ε * (4 * ε + r * Real.sin a) - ε * (4 * ε + r * Real.sin b)|
      = ε * r * |Real.sin a - Real.sin b| := by
          rw [show ε * (4 * ε + r * Real.sin a) - ε * (4 * ε + r * Real.sin b) =
            ε * r * (Real.sin a - Real.sin b) by ring, abs_mul, abs_of_pos (mul_pos hε0 hr0)]
    _ ≤ ε * r * |a - b| := mul_le_mul_of_nonneg_left hsin (mul_nonneg hε0.le hr0.le)

lemma exists_angTraj {r ε : ℝ} (hr0 : 0 < r) (hε0 : 0 < ε) (φ₀ : ℝ) :
    ∃ φ : ℝ → ℝ, φ 0 = φ₀ ∧ ∀ t, HasDerivAt φ (ε * zCirc r ε (φ t)) t := by
  obtain ⟨φ, ⟨h0, hode⟩, _⟩ := exists_unique_global_solution (angVel_lipschitz hr0 hε0) φ₀
  exact ⟨φ, h0, hode⟩

/-- Given any `x : Lift` with `project x ∈ K_circle r ε`, construct the exact lifted
trajectory `γ` and angle curve `φ` with `γ 0 = x`. -/
lemma exists_circle_traj {r ε : ℝ} (hr : r = ε ∨ r = 2 * ε) (hε : ε ∈ Ioo 0 ε₀Val)
    {x : Lift} (hx : project x ∈ K_circle r ε) :
    ∃ (φ : ℝ → ℝ) (m : ℤ),
      let γ : ℝ → Lift := fun t =>
        (x.1 + t, ((uCirc r ε (φ t) + (m : ℝ), 0),
          (-uCirc r ε (φ t) ^ 2 / 2, zCirc r ε (φ t))))
      γ 0 = x ∧ (∀ t, HasDerivAt φ (ε * zCirc r ε (φ t)) t) ∧
      solution (speed F_witness ε) γ ∧ ∀ t, project (γ t) ∈ K_circle r ε := by
  have hr0 : 0 < r := by rcases hr with rfl | rfl <;> linarith [hε.1]
  have hr2 : r ≤ 2 * ε := by rcases hr with rfl | rfl <;> linarith [hε.1]
  rcases hx with ⟨⟨θ₀, s₀⟩, hproj⟩
  rcases (project_eq_iff (ι_circle r ε (θ₀, s₀)) x).mp hproj with ⟨_, ⟨k, hk⟩, hg, hyz⟩
  obtain ⟨φ, hφ0, hφ_ode⟩ := exists_angTraj hr0 hε.1 (2 * Real.pi * s₀)
  refine ⟨φ, -k, ?_, hφ_ode, ?_, ?_⟩
  · -- γ 0 = x
    have hu0 : uCirc r ε (φ 0) + ((-k : ℤ) : ℝ) = x.2.1.1 := by
      rw [hφ0]; change uCirc r ε (2 * Real.pi * s₀) = x.2.1.1 + (k : ℝ) at hk
      push_cast; linarith
    have hy0 : -uCirc r ε (φ 0) ^ 2 / 2 = x.2.2.1 := by
      rw [hφ0]; exact congrArg Prod.fst hyz
    have hz0 : zCirc r ε (φ 0) = x.2.2.2 := by
      rw [hφ0]; exact congrArg Prod.snd hyz
    exact Prod.ext (add_zero x.1) (Prod.ext (Prod.ext hu0 hg) (Prod.ext hy0 hz0))
  · -- solution (speed F_witness ε) γ
    intro t
    have hdu : HasDerivAt (fun s => uCirc r ε (φ s) + ((-k : ℤ) : ℝ))
        (-ε * r * Real.sin (φ t) * zCirc r ε (φ t)) t := by
      have h1 : HasDerivAt (fun s => Real.cos (φ s))
          (-Real.sin (φ t) * (ε * zCirc r ε (φ t))) t :=
        (Real.hasDerivAt_cos (φ t)).comp t (hφ_ode t)
      exact (((h1.const_mul r).const_add (-4 * ε)).add_const _).congr_deriv (by ring)
    have hdy : HasDerivAt (fun s => -uCirc r ε (φ s) ^ 2 / 2)
        (ε * uCirc r ε (φ t) * r * Real.sin (φ t) * zCirc r ε (φ t)) t := by
      have h1 : HasDerivAt (fun s => uCirc r ε (φ s))
          (-ε * r * Real.sin (φ t) * zCirc r ε (φ t)) t := by
        simpa using hdu.sub_const ((-k : ℤ) : ℝ)
      exact (((h1.pow 2).neg).div_const 2).congr_deriv (by ring)
    have hdz : HasDerivAt (fun s => zCirc r ε (φ s))
        (ε * r * Real.cos (φ t) * zCirc r ε (φ t)) t := by
      have h1 : HasDerivAt (fun s => Real.sin (φ s))
          (Real.cos (φ t) * (ε * zCirc r ε (φ t))) t :=
        (Real.hasDerivAt_sin (φ t)).comp t (hφ_ode t)
      exact ((h1.const_mul r).const_add (4 * ε)).congr_deriv (by ring)
    have hfull := (((hasDerivAt_id t).const_add x.1).prodMk
      ((hdu.prodMk (hasDerivAt_const t (0 : ℝ))).prodMk (hdy.prodMk hdz)))
    refine hfull.congr_deriv ?_
    have hu_lt := (uCirc_bounds (φ t) hr0 hr2 hε.2).2.2.2
    have hy_lt := yCirc_abs_lt (φ t) hr0 hr2 hε.2
    have hz_lt := (zCirc_bounds (φ t) hr0 hr2 hε.2).2.2.2
    have he : eta (-uCirc r ε (φ t) ^ 2 / 2) (zCirc r ε (φ t)) = 1 :=
      eta_eq_one hy_lt.le (by linarith)
    have hp_eq : pFun (uCirc r ε (φ t) + ((-k : ℤ) : ℝ)) = -uCirc r ε (φ t) ^ 2 / 2 := by
      rw [periodic_int_add pFun_periodic (-k), pFun_eq_on_local (by linarith)]
    have hpd_eq : pDeriv (uCirc r ε (φ t) + ((-k : ℤ) : ℝ)) = -uCirc r ε (φ t) := by
      rw [periodic_int_add pDeriv_periodic (-k), pDeriv_eq_on_local (by linarith)]
    have hU_eq : Uglob (uCirc r ε (φ t) + ((-k : ℤ) : ℝ)) (zCirc r ε (φ t)) ε =
        -r * Real.sin (φ t) * zCirc r ε (φ t) := by
      rw [periodic_int_add (Uglob_periodic _ ε) (-k), Uglob_circ hr hε.1 hε.2]
    have hZ_eq : Zglob (uCirc r ε (φ t) + ((-k : ℤ) : ℝ)) (zCirc r ε (φ t)) ε =
        r * Real.cos (φ t) * zCirc r ε (φ t) := by
      rw [periodic_int_add (Zglob_periodic _ ε) (-k), Zglob_circ hr hε.1 hε.2]
    simp only [speed, F_witness, fieldSecF, Yval, he, hp_eq, hpd_eq, hU_eq, hZ_eq,
      Prod.smul_mk, smul_eq_mul, one_mul, sub_self, zero_add, neg_zero]
    refine Prod.ext (by ring) (Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (by ring) (by ring)))
  · intro t
    refine ⟨(x.1 + t, φ t / (2 * Real.pi)), ?_⟩
    apply (project_eq_iff _ _).mpr
    have h2pi : 2 * Real.pi * (φ t / (2 * Real.pi)) = φ t :=
      mul_div_cancel₀ _ (by positivity)
    simp only [ι_circle, h2pi]
    exact ⟨⟨0, by simp⟩, ⟨k, by push_cast; ring⟩, trivial, trivial⟩

lemma invariant_K_circle_F {r ε : ℝ} (hr : r = ε ∨ r = 2 * ε) (hε : ε ∈ Ioo 0 ε₀Val) :
    invariant (speed F_witness ε) (K_circle r ε) := by
  intro x hx
  obtain ⟨φ, m, h0, _, hsol, hmem⟩ := exists_circle_traj hr hε hx
  exact ⟨_, h0, hsol, hmem⟩

/-- Near every point whose projection lies in `K_circle r ε`, `speed G_witness ε`
and `speed F_witness ε` are identically equal (since `|uLoc u| < 1/16 < 1/4`, so `psi u = 0`). -/
lemma speed_G_eventuallyEq_F_on_K_circle {r ε : ℝ} (hr : r = ε ∨ r = 2 * ε)
    (hε : ε ∈ Ioo 0 ε₀Val) {x : Lift} (hx : project x ∈ K_circle r ε) :
    speed G_witness ε =ᶠ[𝓝 x] speed F_witness ε := by
  have hr0 : 0 < r := by rcases hr with rfl | rfl <;> linarith [hε.1]
  have hr2 : r ≤ 2 * ε := by rcases hr with rfl | rfl <;> linarith [hε.1]
  rcases hx with ⟨⟨θ₀, s₀⟩, hproj⟩
  rcases (project_eq_iff _ _).mp hproj with ⟨_, ⟨k, hk⟩, _, _⟩
  have hu_lt : |uLoc x.2.1.1| < 1 / 4 := by
    have h : x.2.1.1 = uCirc r ε (2 * Real.pi * s₀) + ((-k : ℤ) : ℝ) := by
      change uCirc r ε (2 * Real.pi * s₀) = x.2.1.1 + (k : ℝ) at hk; push_cast; linarith
    rw [h, periodic_int_add uLoc_periodic (-k)]
    have hb := (uCirc_bounds (2 * Real.pi * s₀) hr0 hr2 hε.2).2.2.2
    rw [uLoc_eq_of_abs_lt_half (by linarith)]; linarith
  have hopen : ∀ᶠ y : Lift in 𝓝 x, |y.2.1.1 - x.2.1.1| < 1 / 8 :=
    (isOpen_lt ((continuous_fst.comp (continuous_fst.comp continuous_snd)).sub continuous_const).abs
      continuous_const).mem_nhds (by simp)
  refine hopen.mono fun y hy => ?_
  have hy_loc : |uLoc y.2.1.1| ≤ 1 / 4 := by
    have h1 : x.2.1.1 = uCirc r ε (2 * Real.pi * s₀) + ((-k : ℤ) : ℝ) := by
      change uCirc r ε (2 * Real.pi * s₀) = x.2.1.1 + (k : ℝ) at hk; push_cast; linarith
    have hdiff : |y.2.1.1 - ((-k : ℤ) : ℝ)| < 1 / 2 := by
      have hu_b := (uCirc_bounds (2 * Real.pi * s₀) hr0 hr2 hε.2).2.2.2
      rw [show y.2.1.1 - ((-k : ℤ) : ℝ) = (y.2.1.1 - x.2.1.1) + uCirc r ε (2 * Real.pi * s₀) by linarith]
      linarith [abs_add_le (y.2.1.1 - x.2.1.1) (uCirc r ε (2 * Real.pi * s₀))]
    rw [uLoc_eq_sub_int_of_abs_lt_half hdiff]
    have hu_b := (uCirc_bounds (2 * Real.pi * s₀) hr0 hr2 hε.2).2.2.2
    rw [show y.2.1.1 - ((-k : ℤ) : ℝ) = (y.2.1.1 - x.2.1.1) + uCirc r ε (2 * Real.pi * s₀) by linarith]
    linarith [abs_add_le (y.2.1.1 - x.2.1.1) (uCirc r ε (2 * Real.pi * s₀))]
  have hpsi0 : psi y.2.1.1 = 0 := by
    have : y.2.1.1 = uLoc y.2.1.1 + (round y.2.1.1 : ℝ) := by simp [uLoc]
    rw [this, periodic_int_add psi_periodic (round y.2.1.1)]
    exact psi_eq_zero_of_local hy_loc
  simp [speed, G_witness, hpsi0]

lemma invariant_K_circle_G {r ε : ℝ} (hr : r = ε ∨ r = 2 * ε) (hε : ε ∈ Ioo 0 ε₀Val) :
    invariant (speed G_witness ε) (K_circle r ε) := by
  intro x hx
  obtain ⟨γ, h0, hsol, hmem⟩ := invariant_K_circle_F hr hε x hx
  refine ⟨γ, h0, fun t => ?_, hmem⟩
  have heq := (speed_G_eventuallyEq_F_on_K_circle hr hε (hmem t)).eq_of_nhds
  rw [heq]; exact hsol t

/-! ### Explicit `fderiv (speed F_witness ε)` along `K_circle r ε` -/

lemma fderiv_speed_F_on_circle {r ε φ : ℝ} {θ : ℝ} {m : ℤ}
    (hr : r = ε ∨ r = 2 * ε) (hε : ε ∈ Ioo 0 ε₀Val) (w : Lift) :
    let u := uCirc r ε φ
    let z := zCirc r ε φ
    let σ := 5 * ε ^ 2 - 2 * r ^ 2
    let pt : Lift := (θ, ((u + (m : ℝ), 0), (-u ^ 2 / 2, z)))
    let α₄ := w.2.2.1 + u * w.2.1.1
    let α₅ := Real.cos φ * w.2.1.1 + Real.sin φ * w.2.2.2
    let dU := -(z + r * Real.sin φ) * w.2.2.2 + 2 * r ^ 2 * σ * z * Real.cos φ * α₅
    let dZ := r * Real.cos φ * w.2.2.2 + z * w.2.1.1 + 2 * r ^ 2 * σ * z * Real.sin φ * α₅
    fderiv ℝ (speed F_witness ε) pt w =
      (0, ((α₄ + ε * dU, -w.2.1.2),
           (-ε * u * dU + ε * z * r * Real.sin φ * w.2.1.1, ε * dZ))) := by
  intro u z σ pt α₄ α₅ dU dZ
  have hr0 : 0 < r := by rcases hr with rfl | rfl <;> linarith [hε.1]
  have hr2 : r ≤ 2 * ε := by rcases hr with rfl | rfl <;> linarith [hε.1]
  have hu_lt := (uCirc_bounds φ hr0 hr2 hε.2).2.2.2
  have hy_lt := yCirc_abs_lt φ hr0 hr2 hε.2
  have hz_lt := (zCirc_bounds φ hr0 hr2 hε.2).2.2.2
  -- Define a polynomial local model matching `speed F_witness ε` on a neighborhood of `pt`
  let loc : Lift → Lift := fun q =>
    let u' := q.2.1.1 - (m : ℝ)
    let g' := q.2.1.2
    let y' := q.2.2.1
    let z' := q.2.2.2
    let P' := pPoly u' z' ε
    let U' := -z' * (z' - 4 * ε) + z' * (u' + 4 * ε) * P' + P' ^ 2
    let Z' := z' * (u' + 4 * ε) + z' * (z' - 4 * ε) * P'
    (1, ((y' + u' ^ 2 / 2 + ε * U', -g'), (-ε * u' * U', ε * Z')))
  have hagree : speed F_witness ε =ᶠ[𝓝 pt] loc := by
    have hopen : ∀ᶠ q : Lift in 𝓝 pt,
        |q.2.1.1 - (m : ℝ)| < 1 / 8 ∧ |q.2.2.1| < 1 / 4 ∧ |q.2.2.2| < 1 / 4 := by
      have h1 : IsOpen {q : Lift | |q.2.1.1 - (m : ℝ)| < 1 / 8} :=
        isOpen_lt ((continuous_fst.comp (continuous_fst.comp continuous_snd)).sub continuous_const).abs
          continuous_const
      have h2 : IsOpen {q : Lift | |q.2.2.1| < 1 / 4} :=
        isOpen_lt (continuous_fst.comp (continuous_snd.comp continuous_snd)).abs continuous_const
      have h3 : IsOpen {q : Lift | |q.2.2.2| < 1 / 4} :=
        isOpen_lt (continuous_snd.comp (continuous_snd.comp continuous_snd)).abs continuous_const
      exact (h1.inter (h2.inter h3)).mem_nhds
        ⟨by simp [pt, u]; linarith, by simpa [pt, u] using hy_lt, by simp [pt, z]; linarith⟩
    refine hopen.mono fun q ⟨hqu, hqy, hqz⟩ => ?_
    have he : eta q.2.2.1 q.2.2.2 = 1 := eta_eq_one hqy.le hqz.le
    have hloc_u : uLoc q.2.1.1 = q.2.1.1 - (m : ℝ) := uLoc_eq_sub_int_of_abs_lt_half (by linarith)
    have hchi : chi q.2.1.1 = 1 := by
      rw [show q.2.1.1 = (q.2.1.1 - (m : ℝ)) + (m : ℝ) by ring, periodic_int_add chi_periodic m]
      exact chi_eq_one_of_mem hqu.le
    have hp : pFun q.2.1.1 = -(q.2.1.1 - (m : ℝ)) ^ 2 / 2 := by
      have h1 := periodic_int_add pFun_periodic m (q.2.1.1 - (m : ℝ))
      have h2 := pFun_eq_on_local (u := q.2.1.1 - (m : ℝ)) hqu.le
      calc pFun q.2.1.1 = pFun ((q.2.1.1 - (m : ℝ)) + (m : ℝ)) := by ring_nf
        _ = pFun (q.2.1.1 - (m : ℝ)) := h1
        _ = -(q.2.1.1 - (m : ℝ)) ^ 2 / 2 := h2
    have hpd : pDeriv q.2.1.1 = -(q.2.1.1 - (m : ℝ)) := by
      have h1 := periodic_int_add pDeriv_periodic m (q.2.1.1 - (m : ℝ))
      have h2 := pDeriv_eq_on_local (u := q.2.1.1 - (m : ℝ)) hqu
      calc pDeriv q.2.1.1 = pDeriv ((q.2.1.1 - (m : ℝ)) + (m : ℝ)) := by ring_nf
        _ = pDeriv (q.2.1.1 - (m : ℝ)) := h1
        _ = -(q.2.1.1 - (m : ℝ)) := h2
    simp only [speed, F_witness, fieldSecF, Yval, Uglob, Zglob, uPoly, zPoly,
      he, hchi, hloc_u, hp, hpd, loc, Prod.smul_mk, smul_eq_mul, one_mul, sub_self]
    refine Prod.ext (by ring) (Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (by ring) (by ring)))
  rw [hagree.fderiv_eq]
  -- Differentiate `loc` explicitly at `pt` using `HasFDerivAt`!
  let du : Lift →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ ℝ Section))
  let dg : Lift →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ ℝ Section))
  let dy : Lift →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ ℝ Section))
  let dz : Lift →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ ℝ Section))
  have hdu : HasFDerivAt (fun q : Lift => q.2.1.1 - (m : ℝ)) du pt :=
    du.hasFDerivAt.sub_const _
  have hdg : HasFDerivAt (fun q : Lift => q.2.1.2) dg pt := dg.hasFDerivAt
  have hdy : HasFDerivAt (fun q : Lift => q.2.2.1) dy pt := dy.hasFDerivAt
  have hdz : HasFDerivAt (fun q : Lift => q.2.2.2) dz pt := dz.hasFDerivAt
  have hr_fd : HasFDerivAt (fun q : Lift => rSq (q.2.1.1 - (m : ℝ)) q.2.2.2 ε)
      ((2 * (u + 4 * ε)) • du + (2 * (z - 4 * ε)) • dz) pt := by
    have h1 := ((hdu.add_const (4 * ε)).pow 2).add ((hdz.sub_const (4 * ε)).pow 2)
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, smul_apply, smul_eq_mul, pt, u, z, du, dz, pow_one,
      add_sub_cancel_right]
    ring
  have hP_fd : HasFDerivAt (fun q : Lift => pPoly (q.2.1.1 - (m : ℝ)) q.2.2.2 ε)
      (σ • ((2 * (u + 4 * ε)) • du + (2 * (z - 4 * ε)) • dz)) pt := by
    have h1 := (hr_fd.sub_const (ε ^ 2)).mul ((hasFDerivAt_const (4 * ε ^ 2) pt).sub hr_fd)
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    have hrv : rSq (pt.2.1.1 - (m : ℝ)) pt.2.2.2 ε = r ^ 2 := by
      simpa [pt, u, z] using rSq_circ r ε φ
    change (rSq (pt.2.1.1 - (m : ℝ)) pt.2.2.2 ε - ε ^ 2) *
        (0 - ((2 * (u + 4 * ε)) * du v + (2 * (z - 4 * ε)) * dz v)) +
      (4 * ε ^ 2 - rSq (pt.2.1.1 - (m : ℝ)) pt.2.2.2 ε) *
        ((2 * (u + 4 * ε)) * du v + (2 * (z - 4 * ε)) * dz v) = _
    rw [hrv]; simp [σ]; ring
  have hP0 : pPoly (pt.2.1.1 - (m : ℝ)) pt.2.2.2 ε = 0 := by
    simpa [pt, u, z] using pPoly_circ_eq_zero hr
  have hU_fd : HasFDerivAt
      (fun q : Lift => -q.2.2.2 * (q.2.2.2 - 4 * ε) +
        q.2.2.2 * ((q.2.1.1 - (m : ℝ)) + 4 * ε) * pPoly (q.2.1.1 - (m : ℝ)) q.2.2.2 ε +
        (pPoly (q.2.1.1 - (m : ℝ)) q.2.2.2 ε) ^ 2)
      ((-(z + (z - 4 * ε))) • dz +
        (z * (u + 4 * ε)) • (σ • ((2 * (u + 4 * ε)) • du + (2 * (z - 4 * ε)) • dz))) pt := by
    have h1 := ((hdz.neg.mul (hdz.sub_const (4 * ε))).add
      ((hdz.mul (hdu.add_const (4 * ε))).mul hP_fd)).add (hP_fd.pow 2)
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, smul_eq_mul,
      hP0, zero_mul, add_zero]
    simp [pt, u, z]; ring
  have hZ_fd : HasFDerivAt
      (fun q : Lift => q.2.2.2 * ((q.2.1.1 - (m : ℝ)) + 4 * ε) +
        q.2.2.2 * (q.2.2.2 - 4 * ε) * pPoly (q.2.1.1 - (m : ℝ)) q.2.2.2 ε)
      ((u + 4 * ε) • dz + z • du +
        (z * (z - 4 * ε)) • (σ • ((2 * (u + 4 * ε)) • du + (2 * (z - 4 * ε)) • dz))) pt := by
    have h1 := (hdz.mul (hdu.add_const (4 * ε))).add
      ((hdz.mul (hdz.sub_const (4 * ε))).mul hP_fd)
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hP0, zero_mul, add_zero]
    simp [pt, u, z]; ring
  have hdu2 : HasFDerivAt (fun q : Lift => (q.2.1.1 - (m : ℝ)) ^ 2 / 2)
      (((1 / 2 : ℝ) • ((2 • (pt.2.1.1 - (m : ℝ)) ^ 1) • du))) pt :=
    ((hdu.pow 2).const_mul (1 / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun q : Lift => by ring)
  have hloc_fd' := (hasFDerivAt_const (1 : ℝ) pt).prodMk
    ((((hdy.add hdu2).add (hU_fd.const_mul ε)).prodMk hdg.neg).prodMk
      (((hdu.const_mul (-ε)).mul hU_fd).prodMk (hZ_fd.const_mul ε)))
  have hloc_eval : fderiv ℝ loc pt w = _ :=
    congrArg (fun L : Lift →L[ℝ] Lift => L w) hloc_fd'.fderiv
  rw [hloc_eval]
  have hU0 : -pt.2.2.2 * (pt.2.2.2 - 4 * ε) +
      pt.2.2.2 * ((pt.2.1.1 - (m : ℝ)) + 4 * ε) * pPoly (pt.2.1.1 - (m : ℝ)) pt.2.2.2 ε +
      (pPoly (pt.2.1.1 - (m : ℝ)) pt.2.2.2 ε) ^ 2 = -z * r * Real.sin φ := by
    rw [hP0]; simp [pt, u, z, zCirc]; ring
  have hdU_eval :
      ((-(z + (z - 4 * ε))) • dz +
        (z * (u + 4 * ε)) • (σ • ((2 * (u + 4 * ε)) • du + (2 * (z - 4 * ε)) • dz))) w = dU := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      dU, α₅, du, dz, u, z, uCirc, zCirc]
    change -(4 * ε + r * Real.sin φ + (4 * ε + r * Real.sin φ - 4 * ε)) * w.2.2.2 +
      (4 * ε + r * Real.sin φ) * (-4 * ε + r * Real.cos φ + 4 * ε) *
        (σ * (2 * (-4 * ε + r * Real.cos φ + 4 * ε) * w.2.1.1 +
              2 * (4 * ε + r * Real.sin φ - 4 * ε) * w.2.2.2)) = _
    ring
  have hdZ_eval :
      ((u + 4 * ε) • dz + z • du +
        (z * (z - 4 * ε)) • (σ • ((2 * (u + 4 * ε)) • du + (2 * (z - 4 * ε)) • dz))) w = dZ := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      dZ, α₅, du, dz, u, z, uCirc, zCirc]
    change (-4 * ε + r * Real.cos φ + 4 * ε) * w.2.2.2 + (4 * ε + r * Real.sin φ) * w.2.1.1 +
      (4 * ε + r * Real.sin φ) * (4 * ε + r * Real.sin φ - 4 * ε) *
        (σ * (2 * (-4 * ε + r * Real.cos φ + 4 * ε) * w.2.1.1 +
              2 * (4 * ε + r * Real.sin φ - 4 * ε) * w.2.2.2)) = _
    ring
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.zero_apply, smul_eq_mul, hU0, hdU_eval, hdZ_eval]
  ext
  · rfl
  · simp [pt, u, α₄, du, dy]; ring
  · simp [dg]
  · simp [pt, u, du]; ring
  · rfl

/-! ### Continuous coordinate recovery on `K_circle r ε` and periodic decoupling `c_per` -/

/-- Globally continuous `1`-periodic function equal to `u` whenever `|u| ≤ 1/4`. -/
def uRecRaw (u : ℝ) : ℝ := Real.arcsin (Real.sin (2 * Real.pi * u)) / (2 * Real.pi)

lemma uRecRaw_periodic : Function.Periodic uRecRaw 1 := by
  intro u
  simp only [uRecRaw, show 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

lemma uRecRaw_continuous : Continuous uRecRaw :=
  (Real.continuous_arcsin.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const _

lemma uRecRaw_eq_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 4) : uRecRaw u = u := by
  have hu' := abs_le.mp hu
  rw [uRecRaw, Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
  exact mul_div_cancel_left₀ u (by positivity)

/-- Descended continuous coordinate recovery `UnitAddCircle → ℝ`. -/
def uRec : UnitAddCircle → ℝ :=
  Quotient.lift uRecRaw fun a b h => by
    have hmem : -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      have : (a : UnitAddCircle) = (b : UnitAddCircle) := Quotient.sound h
      exact QuotientAddGroup.eq.mp this
    rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨k, hk⟩
    have hb : b = a + (k : ℝ) := by simp only [zsmul_eq_mul, mul_one] at hk; linarith
    rw [hb, periodic_int_add uRecRaw_periodic k]

lemma uRec_continuous : Continuous uRec :=
  uRecRaw_continuous.quotient_lift _

lemma uRec_coe_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 4) : uRec (u : UnitAddCircle) = u :=
  uRecRaw_eq_of_abs_le hu

lemma uRec_coe_add_int {u : ℝ} {m : ℤ} (hu : |u| ≤ 1 / 4) :
    uRec ((u + (m : ℝ) : ℝ) : UnitAddCircle) = u := by
  change uRecRaw (u + (m : ℝ)) = u
  rw [periodic_int_add uRecRaw_periodic m, uRecRaw_eq_of_abs_le hu]

/-- Recovered `(u, cos φ, sin φ)` functions on `Space`. -/
def uOf (x : Space) : ℝ := uRec x.2.1
def cosOf (r ε : ℝ) (x : Space) : ℝ := (uOf x + 4 * ε) / r
def sinOf (r ε : ℝ) (x : Space) : ℝ := (x.2.2.2.2 - 4 * ε) / r

lemma uOf_continuous : Continuous uOf :=
  uRec_continuous.comp (continuous_fst.comp continuous_snd)

lemma cosOf_continuous (r ε : ℝ) : Continuous (cosOf r ε) :=
  (uOf_continuous.add continuous_const).div_const r

lemma sinOf_continuous (r ε : ℝ) : Continuous (sinOf r ε) :=
  ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).sub
    continuous_const).div_const r

lemma coords_on_circle {r ε φ θ : ℝ} {m : ℤ}
    (hr0 : 0 < r) (hr2 : r ≤ 2 * ε) (hε : ε ∈ Ioo 0 ε₀Val) :
    let x := project (θ, ((uCirc r ε φ + (m : ℝ), 0), (-uCirc r ε φ ^ 2 / 2, zCirc r ε φ)))
    uOf x = uCirc r ε φ ∧ cosOf r ε x = Real.cos φ ∧ sinOf r ε x = Real.sin φ := by
  have hu_lt := (uCirc_bounds φ hr0 hr2 hε.2).2.2.2
  have hu : uOf (project (θ, ((uCirc r ε φ + (m : ℝ), 0), (-uCirc r ε φ ^ 2 / 2, zCirc r ε φ)))) =
      uCirc r ε φ :=
    uRec_coe_add_int (by linarith)
  refine ⟨hu, ?_, ?_⟩
  · unfold cosOf; rw [hu, uCirc]; field_simp [hr0.ne']; ring
  · unfold sinOf; change (zCirc r ε φ - 4 * ε) / r = Real.sin φ; unfold zCirc; field_simp [hr0.ne']; ring

/-! ### Moving normal basis vectors and dual functionals -/

def e₃ : Lift := (0, ((0, 1), (0, 0)))
def e₄ : Lift := (0, ((0, 0), (1, 0)))
def e₅ (r ε : ℝ) (x : Space) : Lift :=
  (0, ((cosOf r ε x, 0), (-uOf x * cosOf r ε x, sinOf r ε x)))

def α₃_clm : Lift →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ ℝ Section))

def α₄_clm (x : Space) : Lift →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ ℝ Section))) +
  uOf x • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ ℝ Section)))

def α₅_clm (r ε : ℝ) (x : Space) : Lift →L[ℝ] ℝ :=
  cosOf r ε x • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ ℝ Section))) +
  sinOf r ε x • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ Plane Plane).comp (ContinuousLinearMap.snd ℝ ℝ Section)))

lemma e₅_continuous (r ε : ℝ) : Continuous (e₅ r ε) :=
  continuous_const.prodMk
    (((cosOf_continuous r ε).prodMk continuous_const).prodMk
      ((uOf_continuous.neg.mul (cosOf_continuous r ε)).prodMk (sinOf_continuous r ε)))

lemma α₄_clm_continuous : Continuous α₄_clm :=
  continuous_const.add (uOf_continuous.smul continuous_const)

lemma α₅_clm_continuous (r ε : ℝ) : Continuous (α₅_clm r ε) :=
  ((cosOf_continuous r ε).smul continuous_const).add ((sinOf_continuous r ε).smul continuous_const)

/-! ### `2π`-periodic decoupling function `c_per` for the saddle torus `K₂ ε` -/

def aCoeff (ε φ : ℝ) : ℝ := (6 * ε ^ 5 * zCirc ε ε φ - uCirc ε ε φ) / (ε * zCirc ε ε φ)
def bCoeff (ε φ : ℝ) : ℝ := Real.cos φ / (ε * zCirc ε ε φ)
def AInt (ε φ : ℝ) : ℝ := ∫ ψ in (0 : ℝ)..φ, aCoeff ε ψ

lemma aCoeff_periodic (ε : ℝ) : Function.Periodic (aCoeff ε) (2 * Real.pi) := by
  intro φ; simp [aCoeff, zCirc, uCirc, Real.sin_add_two_pi, Real.cos_add_two_pi]

lemma bCoeff_periodic (ε : ℝ) : Function.Periodic (bCoeff ε) (2 * Real.pi) := by
  intro φ; simp [bCoeff, zCirc, Real.sin_add_two_pi, Real.cos_add_two_pi]

lemma aCoeff_continuous {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) : Continuous (aCoeff ε) := by
  refine ((continuous_const.mul (continuous_const.add (continuous_const.mul Real.continuous_sin))).sub
    (continuous_const.add (continuous_const.mul Real.continuous_cos))).div
    (continuous_const.mul (continuous_const.add (continuous_const.mul Real.continuous_sin))) fun φ => ?_
  have hz := (zCirc_bounds φ hε.1 (by linarith [hε.1]) hε.2).1
  exact mul_ne_zero hε.1.ne' (by linarith [hε.1])

lemma bCoeff_continuous {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) : Continuous (bCoeff ε) := by
  refine Real.continuous_cos.div
    (continuous_const.mul (continuous_const.add (continuous_const.mul Real.continuous_sin))) fun φ => ?_
  have hz := (zCirc_bounds φ hε.1 (by linarith [hε.1]) hε.2).1
  exact mul_ne_zero hε.1.ne' (by linarith [hε.1])

lemma aCoeff_pos {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) (φ : ℝ) : 0 < aCoeff ε φ := by
  have hu := (uCirc_bounds φ hε.1 (by linarith [hε.1]) hε.2).2.1
  have hz := (zCirc_bounds φ hε.1 (by linarith [hε.1]) hε.2).1
  exact div_pos (by nlinarith [hε.1, pow_pos hε.1 5]) (mul_pos hε.1 (by linarith [hε.1]))

lemma AInt_hasDerivAt {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) (φ : ℝ) :
    HasDerivAt (AInt ε) (aCoeff ε φ) φ :=
  intervalIntegral.integral_hasDerivAt_right
    ((aCoeff_continuous hε).intervalIntegrable 0 φ)
    ((aCoeff_continuous hε).stronglyMeasurableAtFilter _ _)
    (aCoeff_continuous hε).continuousAt

lemma AInt_two_pi_pos {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) : 0 < AInt ε (2 * Real.pi) := by
  have hdiff : Differentiable ℝ (AInt ε) := fun φ => (AInt_hasDerivAt hε φ).differentiableAt
  have hmono : StrictMono (AInt ε) :=
    strictMono_of_deriv_pos fun φ => by rw [(AInt_hasDerivAt hε φ).deriv]; exact aCoeff_pos hε φ
  have h0 : AInt ε 0 = 0 := by simp [AInt]
  rw [← h0]; exact hmono (by positivity)

lemma AInt_add_two_pi {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) (φ : ℝ) :
    AInt ε (φ + 2 * Real.pi) = AInt ε φ + AInt ε (2 * Real.pi) := by
  unfold AInt
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    ((aCoeff_continuous hε).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    ((aCoeff_continuous hε).intervalIntegrable (μ := MeasureTheory.volume) (2 * Real.pi) (φ + 2 * Real.pi))
  have h2 : ∫ ψ in (2 * Real.pi)..(φ + 2 * Real.pi), aCoeff ε ψ = ∫ ψ in (0 : ℝ)..φ, aCoeff ε ψ := by
    have hcomp := intervalIntegral.integral_comp_add_right (aCoeff ε) (2 * Real.pi) (a := 0) (b := φ)
    rw [zero_add] at hcomp
    rw [← hcomp]
    congr 1; funext ψ; exact aCoeff_periodic ε ψ
  linarith

def c0Val (ε : ℝ) : ℝ :=
  (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.exp (-AInt ε ψ) * bCoeff ε ψ) /
    (Real.exp (-AInt ε (2 * Real.pi)) - 1)

def cPer (ε φ : ℝ) : ℝ :=
  Real.exp (AInt ε φ) * (c0Val ε + ∫ ψ in (0 : ℝ)..φ, Real.exp (-AInt ε ψ) * bCoeff ε ψ)

lemma cPer_hasDerivAt {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) (φ : ℝ) :
    HasDerivAt (cPer ε) (aCoeff ε φ * cPer ε φ + bCoeff ε φ) φ := by
  have hcont_int : Continuous (fun ψ => Real.exp (-AInt ε ψ) * bCoeff ε ψ) :=
    (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun ψ =>
      (AInt_hasDerivAt hε ψ).continuousAt).neg).mul (bCoeff_continuous hε)
  have hI := intervalIntegral.integral_hasDerivAt_right
    (hcont_int.intervalIntegrable 0 φ) (hcont_int.stronglyMeasurableAtFilter _ _) hcont_int.continuousAt
  have hE := (Real.hasDerivAt_exp (AInt ε φ)).comp φ (AInt_hasDerivAt hε φ)
  refine (hE.mul (hI.const_add (c0Val ε))).congr_deriv ?_
  have hexp_cancel : Real.exp (AInt ε φ) * Real.exp (-AInt ε φ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  dsimp only [cPer]
  calc Real.exp (AInt ε φ) * aCoeff ε φ *
          (c0Val ε + ∫ ψ in (0 : ℝ)..φ, Real.exp (-AInt ε ψ) * bCoeff ε ψ) +
        Real.exp (AInt ε φ) * (Real.exp (-AInt ε φ) * bCoeff ε φ)
      = aCoeff ε φ * (Real.exp (AInt ε φ) *
          (c0Val ε + ∫ ψ in (0 : ℝ)..φ, Real.exp (-AInt ε ψ) * bCoeff ε ψ)) +
        (Real.exp (AInt ε φ) * Real.exp (-AInt ε φ)) * bCoeff ε φ := by ring
    _ = _ := by rw [hexp_cancel, one_mul]

lemma cPer_continuous {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) : Continuous (cPer ε) :=
  continuous_iff_continuousAt.mpr fun φ => (cPer_hasDerivAt hε φ).continuousAt

lemma cPer_periodic {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) :
    Function.Periodic (cPer ε) (2 * Real.pi) := by
  set I2 : ℝ := ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.exp (-AInt ε ψ) * bCoeff ε ψ
  set E2 : ℝ := Real.exp (-AInt ε (2 * Real.pi))
  have hne : E2 - 1 ≠ 0 := by
    have hlt : E2 < 1 := Real.exp_lt_one_iff.mpr (by linarith [AInt_two_pi_pos hε])
    linarith
  have hcont_int : Continuous (fun ψ => Real.exp (-AInt ε ψ) * bCoeff ε ψ) :=
    (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun ψ =>
      (AInt_hasDerivAt hε ψ).continuousAt).neg).mul (bCoeff_continuous hε)
  intro φ
  have hshift : ∫ ψ in (2 * Real.pi)..(φ + 2 * Real.pi), Real.exp (-AInt ε ψ) * bCoeff ε ψ =
      E2 * ∫ ψ in (0 : ℝ)..φ, Real.exp (-AInt ε ψ) * bCoeff ε ψ := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun ψ => Real.exp (-AInt ε ψ) * bCoeff ε ψ) (2 * Real.pi) (a := 0) (b := φ)
    rw [zero_add] at hcomp
    rw [← hcomp]
    have hfun : (fun ψ => Real.exp (-AInt ε (ψ + 2 * Real.pi)) * bCoeff ε (ψ + 2 * Real.pi)) =
        fun ψ => E2 * (Real.exp (-AInt ε ψ) * bCoeff ε ψ) := by
      funext ψ
      rw [AInt_add_two_pi hε ψ, bCoeff_periodic ε ψ, neg_add, Real.exp_add]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hsplit : ∫ ψ in (0 : ℝ)..(φ + 2 * Real.pi), Real.exp (-AInt ε ψ) * bCoeff ε ψ =
      I2 + E2 * ∫ ψ in (0 : ℝ)..φ, Real.exp (-AInt ε ψ) * bCoeff ε ψ := by
    rw [← hshift]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont_int.intervalIntegrable 0 (2 * Real.pi))
      (hcont_int.intervalIntegrable (2 * Real.pi) (φ + 2 * Real.pi))).symm
  have hc0 : c0Val ε + I2 = E2 * c0Val ε := by
    have : c0Val ε = I2 / (E2 - 1) := rfl
    rw [this]; field_simp [hne]; ring
  have hEA : Real.exp (AInt ε (φ + 2 * Real.pi)) * E2 = Real.exp (AInt ε φ) := by
    rw [AInt_add_two_pi hε φ, Real.exp_add, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  unfold cPer
  rw [hsplit, show c0Val ε + (I2 + E2 * ∫ ψ in (0 : ℝ)..φ, Real.exp (-AInt ε ψ) * bCoeff ε ψ) =
      (c0Val ε + I2) + E2 * ∫ ψ in (0 : ℝ)..φ, Real.exp (-AInt ε ψ) * bCoeff ε ψ by ring,
    hc0, ← mul_add, ← mul_assoc, hEA]

/-- Descended continuous function `cOf ε` on `K₂ ε` via `Complex.arg`. -/
def cOf (ε : ℝ) (x : Space) : ℝ :=
  cPer ε (Complex.arg (⟨cosOf ε ε x, sinOf ε ε x⟩ : ℂ))

lemma cPer_arg_exp_eq {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) (φ : ℝ) :
    cPer ε (Complex.arg (⟨Real.cos φ, Real.sin φ⟩ : ℂ)) = cPer ε φ := by
  have hz_eq : (⟨Real.cos φ, Real.sin φ⟩ : ℂ) = Complex.exp ((φ : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I]; apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp : Complex.exp ((Complex.arg (⟨Real.cos φ, Real.sin φ⟩ : ℂ) : ℝ) * Complex.I) =
      Complex.exp ((φ : ℝ) * Complex.I) := by
    have hnorm : ‖(⟨Real.cos φ, Real.sin φ⟩ : ℂ)‖ = 1 := by
      rw [hz_eq, Complex.norm_exp_ofReal_mul_I]
    have hmul := Complex.norm_mul_exp_arg_mul_I (⟨Real.cos φ, Real.sin φ⟩ : ℂ)
    rw [hnorm, Complex.ofReal_one, one_mul] at hmul
    exact hmul.trans hz_eq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hreal : Complex.arg (⟨Real.cos φ, Real.sin φ⟩ : ℂ) = φ + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk; simpa [mul_assoc] using this
  rw [hreal]
  simpa using (cPer_periodic hε).int_mul k φ

lemma cOf_continuousOn {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀Val) : ContinuousOn (cOf ε) (K₂ ε) := by
  intro x hx
  let g : Space → ℂ := fun y => ⟨cosOf ε ε y, sinOf ε ε y⟩
  have hg_cont : Continuous g := by
    have heq : g = fun y => (cosOf ε ε y : ℂ) + (sinOf ε ε y : ℂ) * Complex.I :=
      funext fun y => by apply Complex.ext <;> simp [g]
    rw [heq]
    exact (Complex.continuous_ofReal.comp (cosOf_continuous ε ε)).add
      ((Complex.continuous_ofReal.comp (sinOf_continuous ε ε)).mul continuous_const)
  have hgx_norm : ‖g x‖ = 1 := by
    rcases hx with ⟨⟨θ, s⟩, rfl⟩
    have hc := coords_on_circle hε.1 (by linarith [hε.1]) hε (φ := 2 * Real.pi * s) (θ := θ) (m := 0)
    have hgx_eq : g ((project ∘ ι_circle ε ε) (θ, s)) = ⟨Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)⟩ := by
      simp only [Function.comp_apply, g, ι_circle]
      simpa using congrArg₂ (fun a b : ℝ => (⟨a, b⟩ : ℂ)) hc.2.1 hc.2.2
    rw [hgx_eq]
    have harg_eq : (⟨Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)⟩ : ℂ) =
        Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      have hc : Complex.cos ((2 * Real.pi * s : ℝ) : ℂ) = Complex.cos (2 * (Real.pi : ℂ) * (s : ℂ)) := by
        push_cast; rfl
      have hs : Complex.sin ((2 * Real.pi * s : ℝ) : ℂ) = Complex.sin (2 * (Real.pi : ℂ) * (s : ℂ)) := by
        push_cast; rfl
      apply Complex.ext
      · simp [← hc, ← hs, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      · simp [← hc, ← hs, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [harg_eq]
    exact Complex.norm_exp_ofReal_mul_I _
  by_cases hslit : g x ∈ Complex.slitPlane
  · have hca : ContinuousAt (cOf ε) x :=
      (cPer_continuous hε).continuousAt.comp ((Complex.continuousAt_arg hslit).comp hg_cont.continuousAt)
    exact hca.continuousWithinAt
  · have hneg_slit : -g x ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hslit ⊢
      push Not at hslit
      have him0 : (g x).im = 0 := hslit.2
      have hre_neg : (g x).re < 0 := by
        refine lt_of_le_of_ne hslit.1 fun h0 => ?_
        have hzero : g x = 0 := Complex.ext h0 him0
        rw [hzero, norm_zero] at hgx_norm
        norm_num at hgx_norm
      left; simp [hre_neg]
    have hca_neg : ContinuousAt (fun y => cPer ε (Complex.arg (-g y) + Real.pi)) x := by
      have h1 : ContinuousAt (fun y => -g y) x := hg_cont.neg.continuousAt
      have h2 : ContinuousAt (fun y => Complex.arg (-g y)) x :=
        ContinuousAt.comp (g := Complex.arg) (f := fun y => -g y)
          (Complex.continuousAt_arg hneg_slit) h1
      exact (cPer_continuous hε).continuousAt.comp (h2.add continuousAt_const)
    have heq_ev : (cOf ε) =ᶠ[𝓝 x] (fun y => cPer ε (Complex.arg (-g y) + Real.pi)) := by
      have hne : ∀ᶠ y in 𝓝 x, g y ≠ 0 :=
        hg_cont.continuousAt.eventually_ne (by intro h0; rw [h0, norm_zero] at hgx_norm; norm_num at hgx_norm)
      refine hne.mono fun y hy => ?_
      have hgy_pos : 0 < ‖g y‖ := norm_pos_iff.mpr hy
      have hexp1 : Complex.exp ((Complex.arg (g y) : ℝ) * Complex.I) = g y / ‖g y‖ := by
        have hmul := Complex.norm_mul_exp_arg_mul_I (g y)
        exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hgy_pos.ne') (by rw [mul_comm]; exact hmul)
      have hexp2 : Complex.exp (((Complex.arg (-g y) + Real.pi : ℝ)) * Complex.I) = g y / ‖g y‖ := by
        have hneg : Complex.exp ((Complex.arg (-g y) : ℝ) * Complex.I) = -g y / ‖g y‖ := by
          have hmul := Complex.norm_mul_exp_arg_mul_I (-g y)
          rw [norm_neg] at hmul
          exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hgy_pos.ne') (by rw [mul_comm]; exact hmul)
        rw [show ((Complex.arg (-g y) + Real.pi : ℝ) : ℂ) * Complex.I =
          (Complex.arg (-g y) : ℝ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, hneg]
        ring
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp1.trans hexp2.symm)
      have hreal : Complex.arg (g y) = (Complex.arg (-g y) + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hk; simpa [mul_assoc] using this
      show cPer ε (Complex.arg (g y)) = cPer ε (Complex.arg (-g y) + Real.pi)
      rw [hreal]
      simpa using (cPer_periodic hε).int_mul k (Complex.arg (-g y) + Real.pi)
    exact (hca_neg.congr heq_ev.symm).continuousWithinAt

lemma cOf_on_circle {ε φ θ : ℝ} {m : ℤ} (hε : ε ∈ Ioo 0 ε₀Val) :
    cOf ε (project (θ, ((uCirc ε ε φ + (m : ℝ), 0), (-uCirc ε ε φ ^ 2 / 2, zCirc ε ε φ)))) =
      cPer ε φ := by
  have hc := coords_on_circle hε.1 (by linarith [hε.1]) hε (φ := φ) (θ := θ) (m := m)
  unfold cOf
  rw [hc.2.1, hc.2.2]
  exact cPer_arg_exp_eq hε φ

end Canard11.Proof
