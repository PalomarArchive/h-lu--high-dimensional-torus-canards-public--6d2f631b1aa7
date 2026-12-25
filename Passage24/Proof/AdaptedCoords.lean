module

public import Passage24.Statement
public import Passage24.Proof.LocalCentre
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Adapted centre-slice coordinates (Lemma 2.2 Step 2 of Haibo Lu)

Constructs the parametric `C^m` adapted chart `(x, y, z)`, exact slice return map,
normal-form expansion (2.6), drift formula (2.7), and origin data `G_c(0) = 0`,
`e ≠ 0`, `tr = G_{c,x}(0)`, `det = e * v` from `LocalCentre.exists_centre_manifold`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Passage24.Proof

/-- Quotient rule for `HasFDerivAt` on real-valued functions. -/
lemma hasFDerivAt_div_real {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {f' g' : X →L[ℝ] ℝ} {x : X}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      ((1 / g x) • f' - (f x / (g x) ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x := by
    have hd := (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
    exact hd.congr_fderiv (ContinuousLinearMap.ext fun v => by
      change (-(g x ^ 2)⁻¹) * g' v = -(g x ^ 2)⁻¹ * g' v; rfl)
  have hmul := hf.mul hinv
  refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun y => div_eq_mul_inv _ _)
    |>.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change f x * (-(g x ^ 2)⁻¹ * g' v) + (g x)⁻¹ * f' v =
    (1 / g x) * f' v - (f x / g x ^ 2) * g' v
  ring

/-! ### 1. Finite-order Hadamard division along the last real coordinate -/

/-- Hadamard quotient along the last real coordinate. -/
def hadamardDiv {X F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : X × ℝ → F) (p : X × ℝ) : F :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ f (p.1, s * p.2) (0, 1)

lemma hadamardDiv_contDiffOn {X F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {f : X × ℝ → F} {U : Set X} {a : ℝ}
    (hU : IsOpen U) (_ha : 0 < a)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (U ×ˢ Ioo (-a) a)) :
    ContDiffOn ℝ (m : ℕ) (hadamardDiv f) (U ×ˢ Ioo (-a) a) := by
  have hopen : IsOpen (U ×ˢ Ioo (-a) a) := hU.prod isOpen_Ioo
  have hF : ContDiffOn ℝ (m : ℕ)
      (Function.uncurry fun (p : X × ℝ) (s : ℝ) => fderiv ℝ f (p.1, s * p.2) (0, 1))
      ((U ×ˢ Ioo (-a) a) ×ˢ uIcc (0 : ℝ) 1) := by
    intro q hq
    rw [uIcc_of_le zero_le_one] at hq
    have hmem : (q.1.1, q.2 * q.1.2) ∈ U ×ˢ Ioo (-a) a := by
      refine ⟨hq.1.1, ?_⟩
      have habs : |q.1.2| < a := abs_lt.mpr hq.1.2
      have hmul : |q.2 * q.1.2| < a := by
        rw [abs_mul, abs_of_nonneg hq.2.1]
        exact (mul_le_mul_of_nonneg_right hq.2.2 (abs_nonneg _)).trans_lt (by simpa using habs)
      exact abs_lt.mp hmul
    have hfat : ContDiffAt ℝ (m + 1 : ℕ) f (q.1.1, q.2 * q.1.2) :=
      hf.contDiffAt (hopen.mem_nhds hmem)
    have hfd : ContDiffAt ℝ (m : ℕ) (fderiv ℝ f) (q.1.1, q.2 * q.1.2) :=
      hfat.fderiv_right (by norm_cast)
    have harg : ContDiffAt ℝ (m : ℕ) (fun w : (X × ℝ) × ℝ => (w.1.1, w.2 * w.1.2)) q :=
      contDiffAt_fst.fst.prodMk (contDiffAt_snd.mul contDiffAt_fst.snd)
    exact ((hfd.comp q harg).clm_apply contDiffAt_const).contDiffWithinAt
  exact hF.parametric_intervalIntegral (n := (m : ℕ∞)) hopen

lemma hadamardDiv_contDiffAt {X F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {f : X × ℝ → F} {x₀ : X}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f (x₀, 0)) :
    ContDiffAt ℝ (m : ℕ) (hadamardDiv f) (x₀, 0) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hf.eventually (by simp : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ ∞)))
  let U : Set X := Metric.ball x₀ (r / 2)
  have hU : IsOpen U := Metric.isOpen_ball
  have hsub : U ×ˢ Ioo (-(r / 2)) (r / 2) ⊆ Metric.ball (x₀, (0 : ℝ)) r := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ((Metric.mem_ball.mp hp.1).trans (half_lt_self hr)) ?_
    rw [Real.dist_eq, sub_zero]
    exact (abs_lt.mpr hp.2).trans (half_lt_self hr)
  have hfon : ContDiffOn ℝ (m + 1 : ℕ) f (U ×ˢ Ioo (-(r / 2)) (r / 2)) := fun p hp =>
    (hball (hsub hp)).contDiffWithinAt
  have hq := hadamardDiv_contDiffOn hU (half_pos hr) hfon
  exact hq.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds
    ⟨Metric.mem_ball_self (half_pos hr), neg_lt_zero.mpr (half_pos hr), half_pos hr⟩)

lemma hadamardDiv_mul {X F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X × ℝ → F} {U : Set X} {a : ℝ}
    (hU : IsOpen U) (_ha : 0 < a)
    (hf : ContDiffOn ℝ 1 f (U ×ˢ Ioo (-a) a))
    (hz : ∀ x ∈ U, f (x, 0) = 0)
    {p : X × ℝ} (hp : p ∈ U ×ˢ Ioo (-a) a) :
    f p = p.2 • hadamardDiv f p := by
  have hopen : IsOpen (U ×ˢ Ioo (-a) a) := hU.prod isOpen_Ioo
  have hmem : ∀ s ∈ uIcc (0 : ℝ) 1, (p.1, s * p.2) ∈ U ×ˢ Ioo (-a) a := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    refine ⟨hp.1, abs_lt.mp ?_⟩
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans_lt (by simpa using abs_lt.mpr hp.2)
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => f (p.1, t * p.2)) (p.2 • fderiv ℝ f (p.1, s * p.2) (0, 1)) s := by
    intro s hs
    have hfat := hf.contDiffAt (hopen.mem_nhds (hmem s hs))
    have hinner : HasDerivAt (fun t : ℝ => (p.1, t * p.2)) ((0 : X), p.2) s := by
      have h1 : HasDerivAt (fun _ : ℝ => p.1) 0 s := hasDerivAt_const s p.1
      have h2 : HasDerivAt (fun t : ℝ => t * p.2) p.2 s := by simpa using (hasDerivAt_id' s).mul_const p.2
      exact (HasFDerivAt.hasDerivAt (HasFDerivAt.prodMk h1.hasFDerivAt h2.hasFDerivAt)).congr_deriv
        (Prod.ext (by simp) (by simp))
    have hcomp := (hfat.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hinner
    have heq : fderiv ℝ f (p.1, s * p.2) (0, p.2) = p.2 • fderiv ℝ f (p.1, s * p.2) (0, 1) := by
      rw [show ((0 : X), p.2) = p.2 • ((0 : X), (1 : ℝ)) from Prod.ext (smul_zero p.2).symm (mul_one p.2).symm,
        map_smul]
    rwa [heq] at hcomp
  have hcont : ContinuousOn (fun s : ℝ => p.2 • fderiv ℝ f (p.1, s * p.2) (0, 1)) (uIcc 0 1) := by
    intro s hs
    have hfat := hf.contDiffAt (hopen.mem_nhds (hmem s hs))
    have hfd := (hfat.fderiv_right (m := (0 : ℕ)) (by simp)).continuousAt
    have harg : ContinuousAt (fun t : ℝ => (p.1, t * p.2)) s :=
      continuousAt_const.prodMk (continuousAt_id.mul continuousAt_const)
    have h1 : ContinuousAt (fun t : ℝ => fderiv ℝ f (p.1, t * p.2)) s :=
      ContinuousAt.comp (g := fderiv ℝ f) hfd harg
    exact (continuousAt_const.smul (h1.clm_apply continuousAt_const)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (a := 0) (b := 1))
  rw [intervalIntegral.integral_smul] at hftc
  rw [hadamardDiv]
  simpa [hz p.1 hp.1] using hftc.symm

lemma hadamardDiv_zero {X F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : X × ℝ → F) (x : X) :
    hadamardDiv f (x, 0) = fderiv ℝ f (x, 0) (0, 1) := by
  simp [hadamardDiv]

/-! ### 2. Smoothness and positivity of `Passage24.b` -/

lemma b_eq_integral (x : ℝ) : b x = ∫ s in (0 : ℝ)..1, Real.exp (s * x) := by
  by_cases hx : x = 0
  · subst hx; simp [b]
  · simp only [b, hx, ↓reduceIte]
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Real.exp (t * x) / x) (Real.exp (s * x)) s := fun s _ => by
      have h1 : HasDerivAt (fun t : ℝ => t * x) x s := by simpa using (hasDerivAt_id' s).mul_const x
      have h2 := (Real.hasDerivAt_exp (s * x)).comp s h1
      simpa [mul_div_cancel_right₀ _ hx] using h2.div_const x
    have hcont : Continuous (fun s : ℝ => Real.exp (s * x)) :=
      Real.continuous_exp.comp (continuous_id.mul continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
    simpa [sub_div] using hftc.symm

lemma b_contDiff : ContDiff ℝ ∞ b := by
  have heq : b = fun x => ∫ s in (0 : ℝ)..1, Real.exp (s * x) := funext b_eq_integral
  rw [heq]
  exact (ContDiff.parametric_intervalIntegral (n := (⊤ : ℕ∞))
    (Real.contDiff_exp.comp (contDiff_snd.mul contDiff_fst))).of_le (by simp)

lemma b_zero : b 0 = 1 := by simp [b]

lemma b_pos (x : ℝ) : 0 < b x := by
  rw [b_eq_integral]
  have hcont : Continuous (fun s : ℝ => Real.exp (s * x)) :=
    Real.continuous_exp.comp (continuous_id.mul continuous_const)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable 0 1)
    (fun s _ => Real.exp_pos _) zero_lt_one

lemma mul_b (x : ℝ) : x * b x = Real.exp x - 1 := by
  by_cases hx : x = 0
  · subst hx; simp [b]
  · simp [b, hx, mul_div_cancel₀]

/-! ### 3. Parametric local inverse theorem -/

/-- Parametric `C^k` inverse function theorem: if `F : P × X → X` is `C^k` at `(p₀, x₀)`
and `x ↦ F (p₀, x)` has invertible derivative at `x₀`, then there is a local `C^k`
inverse `G : P × X → X` satisfying `F (p, G (p, y)) = y` and `G (p, F (p, x)) = x`. -/
lemma parametric_localInverse {P X : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {m : ℕ} (hm : 1 ≤ m) {F : P × X → X} {p₀ : P} {x₀ : X}
    (hF : ContDiffAt ℝ (m : ℕ) F (p₀, x₀))
    (hinv : Function.Bijective (fderiv ℝ (fun x => F (p₀, x)) x₀)) :
    let y₀ : X := F (p₀, x₀)
    ∃ (G : P × X → X) (δ_p δ_x δ_y : ℝ),
      0 < δ_p ∧ 0 < δ_x ∧ 0 < δ_y ∧
      ContDiffOn ℝ (m : ℕ) G (Metric.ball p₀ δ_p ×ˢ Metric.ball y₀ δ_y) ∧
      G (p₀, y₀) = x₀ ∧
      (∀ p ∈ Metric.ball p₀ δ_p, ∀ y ∈ Metric.ball y₀ δ_y,
        G (p, y) ∈ Metric.ball x₀ δ_x ∧ F (p, G (p, y)) = y) ∧
      (∀ p ∈ Metric.ball p₀ δ_p, ∀ x ∈ Metric.ball x₀ δ_x,
        F (p, x) ∈ Metric.ball y₀ δ_y → G (p, F (p, x)) = x) := by
  intro y₀
  let Φ : P × X → P × X := fun q => (q.1, F q)
  have hΦ_cd : ContDiffAt ℝ (m : ℕ) Φ (p₀, x₀) := contDiffAt_fst.prodMk hF
  have hm0 : ((m : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  let D_x : X →L[ℝ] X := fderiv ℝ (fun x => F (p₀, x)) x₀
  let D_p : P →L[ℝ] X := (fderiv ℝ F (p₀, x₀)).comp (ContinuousLinearMap.inl ℝ P X)
  have hDx_eq : D_x = (fderiv ℝ F (p₀, x₀)).comp (ContinuousLinearMap.inr ℝ P X) := by
    have hdF := (hF.differentiableAt hm0).hasFDerivAt
    exact (hdF.comp x₀ ((hasFDerivAt_const p₀ x₀).prodMk (hasFDerivAt_id x₀))).fderiv
  have hΦ_fd : HasFDerivAt Φ
      ((ContinuousLinearMap.fst ℝ P X).prod (fderiv ℝ F (p₀, x₀))) (p₀, x₀) :=
    (ContinuousLinearMap.fst ℝ P X).hasFDerivAt.prodMk (hF.differentiableAt hm0).hasFDerivAt
  let A_lin : P × X →L[ℝ] P × X := (ContinuousLinearMap.fst ℝ P X).prod (fderiv ℝ F (p₀, x₀))
  have hA_bij : Function.Bijective A_lin := by
    constructor
    · intro a b hab
      have hpair : (a.1, fderiv ℝ F (p₀, x₀) a) = (b.1, fderiv ℝ F (p₀, x₀) b) := hab
      have h1 : a.1 = b.1 := (Prod.mk.inj hpair).1
      have h2 : fderiv ℝ F (p₀, x₀) (a - b) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (Prod.mk.inj hpair).2
      have hsub_eq : a - b = (0, a.2 - b.2) := Prod.ext (sub_eq_zero.mpr h1) rfl
      rw [hsub_eq] at h2
      have hDx0 : D_x (a.2 - b.2) = 0 := by rw [hDx_eq]; exact h2
      have h2' : a.2 - b.2 = 0 := hinv.1 (by rwa [map_zero])
      exact Prod.ext h1 (sub_eq_zero.mp h2')
    · intro c
      obtain ⟨x, hx⟩ := hinv.2 (c.2 - D_p c.1)
      refine ⟨(c.1, x), Prod.ext rfl ?_⟩
      change fderiv ℝ F (p₀, x₀) (c.1, x) = c.2
      have hsp : (c.1, x) = (c.1, (0 : X)) + ((0 : P), x) :=
        Prod.ext (add_zero c.1).symm (zero_add x).symm
      rw [hsp, map_add]
      change D_p c.1 + ((fderiv ℝ F (p₀, x₀)).comp (ContinuousLinearMap.inr ℝ P X)) x = c.2
      rw [← hDx_eq, hx, add_sub_cancel]
  let A_eq : (P × X) ≃L[ℝ] (P × X) :=
    (LinearEquiv.ofBijective A_lin.toLinearMap hA_bij).toContinuousLinearEquiv
  have hΦ_hfd : HasFDerivAt Φ (A_eq : P × X →L[ℝ] P × X) (p₀, x₀) := hΦ_fd
  let Ψ := hΦ_cd.toOpenPartialHomeomorph Φ hΦ_hfd hm0
  have hΨ_mem : (p₀, x₀) ∈ Ψ.source := hΦ_cd.mem_toOpenPartialHomeomorph_source hΦ_hfd hm0
  have hΨ_tmem : (p₀, y₀) ∈ Ψ.target := by
    have := Ψ.map_source hΨ_mem
    simpa [Ψ, ContDiffAt.toOpenPartialHomeomorph_coe] using this
  have hΨ_symm_cd : ContDiffAt ℝ (m : ℕ) Ψ.symm (p₀, y₀) := by
    have h := hΦ_cd.to_localInverse hΦ_hfd hm0
    have heq_pt : Φ (p₀, x₀) = (p₀, y₀) := rfl
    rw [heq_pt] at h
    exact h
  have hΨ_symm_0 : Ψ.symm (p₀, y₀) = (p₀, x₀) := by
    have := Ψ.left_inv hΨ_mem
    simpa [Ψ, ContDiffAt.toOpenPartialHomeomorph_coe] using this
  let G : P × X → X := fun q => (Ψ.symm q).2
  have hG_cd : ContDiffAt ℝ (m : ℕ) G (p₀, y₀) := contDiffAt_snd.comp (p₀, y₀) hΨ_symm_cd
  have hG_0 : G (p₀, y₀) = x₀ := congrArg Prod.snd hΨ_symm_0
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (Ψ.open_target.mem_nhds hΨ_tmem)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (hG_cd.eventually (by simp))
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.eventually_nhds_iff.mp (Ψ.open_source.mem_nhds hΨ_mem)
  obtain ⟨r₄, hr₄, hball₄⟩ := Metric.eventually_nhds_iff.mp
    (hG_cd.continuousAt.eventually (by
      have hb : Metric.ball (G (p₀, y₀)) (r₃ / 2) ∈ 𝓝 (G (p₀, y₀)) :=
        Metric.ball_mem_nhds _ (half_pos hr₃)
      exact Filter.mem_of_superset hb fun z hz => by
        change z ∈ Metric.ball x₀ (r₃ / 2); rwa [← hG_0]))
  set δ_x : ℝ := r₃ / 2
  set r_all : ℝ := min (min r₁ r₂) (min r₃ r₄)
  set δ_p : ℝ := r_all / 2
  set δ_y : ℝ := r_all / 2
  have hr_all_pos : 0 < r_all := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
  have hδx_pos : 0 < δ_x := half_pos hr₃
  have hδp_pos : 0 < δ_p := half_pos hr_all_pos
  have hmem_r : ∀ {p y}, p ∈ Metric.ball p₀ δ_p → y ∈ Metric.ball y₀ δ_y →
      dist (p, y) (p₀, y₀) < r_all := fun hp hy => by
    rw [Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.mp hp).trans (half_lt_self hr_all_pos))
      ((Metric.mem_ball.mp hy).trans (half_lt_self hr_all_pos))
  refine ⟨G, δ_p, δ_x, δ_y, hδp_pos, hδx_pos, hδp_pos, ?_, hG_0, ?_, ?_⟩
  · intro q hq
    have hlt := hmem_r hq.1 hq.2
    exact (hball₂ (hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).contDiffWithinAt
  · intro p hp y hy
    have hlt := hmem_r hp hy
    have htgt : (p, y) ∈ Ψ.target :=
      hball₁ (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hGx : G (p, y) ∈ Metric.ball x₀ δ_x :=
      hball₄ (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hright : Φ (Ψ.symm (p, y)) = (p, y) := Ψ.right_inv htgt
    have hfst : (Ψ.symm (p, y)).1 = p := congrArg Prod.fst hright
    have hsnd : F (Ψ.symm (p, y)) = y := congrArg Prod.snd hright
    refine ⟨hGx, ?_⟩
    have hpair : Ψ.symm (p, y) = (p, G (p, y)) := Prod.ext hfst rfl
    rwa [hpair] at hsnd
  · intro p hp x hx _hFx
    have hlt_src : dist (p, x) (p₀, x₀) < r₃ := by
      rw [Prod.dist_eq]
      exact max_lt
        (((Metric.mem_ball.mp hp).trans (half_lt_self hr_all_pos)).trans_le
          ((min_le_right _ _).trans (min_le_left _ _)))
        ((Metric.mem_ball.mp hx).trans (half_lt_self hr₃))
    have hsrc : (p, x) ∈ Ψ.source := hball₃ hlt_src
    have hleft : Ψ.symm (Φ (p, x)) = (p, x) := Ψ.left_inv hsrc
    exact congrArg Prod.snd hleft

/-! ### 4. 2×2 trace/determinant helpers and `strong` roots -/

lemma plane_tr_det_conj (A : Plane →L[ℝ] Plane) (M : Plane ≃L[ℝ] Plane) :
    let B : Plane →L[ℝ] Plane := M.symm.toContinuousLinearMap.comp (A.comp M.toContinuousLinearMap)
    (B (1, 0)).1 + (B (0, 1)).2 = (A (1, 0)).1 + (A (0, 1)).2 ∧
    (B (1, 0)).1 * (B (0, 1)).2 - (B (0, 1)).1 * (B (1, 0)).2 =
      (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 := by
  intro B
  set a11 := (A (1, 0)).1; set a12 := (A (0, 1)).1
  set a21 := (A (1, 0)).2; set a22 := (A (0, 1)).2
  set m11 := (M (1, 0)).1; set m12 := (M (0, 1)).1
  set m21 := (M (1, 0)).2; set m22 := (M (0, 1)).2
  set n11 := (M.symm (1, 0)).1; set n12 := (M.symm (0, 1)).1
  set n21 := (M.symm (1, 0)).2; set n22 := (M.symm (0, 1)).2
  have hlin : ∀ (T : Plane →L[ℝ] Plane) (v : Plane),
      T v = ((T (1, 0)).1 * v.1 + (T (0, 1)).1 * v.2, (T (1, 0)).2 * v.1 + (T (0, 1)).2 * v.2) := by
    intro T v
    have hsp : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hsp, map_add, map_smul, map_smul]
    ext <;> simp [mul_comm]
  have hB1 : B (1, 0) = (n11 * (a11 * m11 + a12 * m21) + n12 * (a21 * m11 + a22 * m21),
                         n21 * (a11 * m11 + a12 * m21) + n22 * (a21 * m11 + a22 * m21)) := by
    change M.symm.toContinuousLinearMap (A (M.toContinuousLinearMap (1, 0))) = _
    rw [hlin A (M.toContinuousLinearMap (1, 0)), hlin M.symm.toContinuousLinearMap _]
    exact Prod.ext (by rfl) (by rfl)
  have hB2 : B (0, 1) = (n11 * (a11 * m12 + a12 * m22) + n12 * (a21 * m12 + a22 * m22),
                         n21 * (a11 * m12 + a12 * m22) + n22 * (a21 * m12 + a22 * m22)) := by
    change M.symm.toContinuousLinearMap (A (M.toContinuousLinearMap (0, 1))) = _
    rw [hlin A (M.toContinuousLinearMap (0, 1)), hlin M.symm.toContinuousLinearMap _]
    exact Prod.ext (by rfl) (by rfl)
  have hNM10 : M.symm.toContinuousLinearMap (M.toContinuousLinearMap (1, 0)) = (1, 0) := M.symm_apply_apply (1, 0)
  have hNM01 : M.symm.toContinuousLinearMap (M.toContinuousLinearMap (0, 1)) = (0, 1) := M.symm_apply_apply (0, 1)
  rw [hlin M.symm.toContinuousLinearMap (M.toContinuousLinearMap (1, 0))] at hNM10
  rw [hlin M.symm.toContinuousLinearMap (M.toContinuousLinearMap (0, 1))] at hNM01
  have hI11 : n11 * m11 + n12 * m21 = 1 := congrArg Prod.fst hNM10
  have hI21 : n21 * m11 + n22 * m21 = 0 := congrArg Prod.snd hNM10
  have hI12 : n11 * m12 + n12 * m22 = 0 := congrArg Prod.fst hNM01
  have hI22 : n21 * m12 + n22 * m22 = 1 := congrArg Prod.snd hNM01
  have hdetNM : (n11 * n22 - n12 * n21) * (m11 * m22 - m12 * m21) = 1 := by
    calc (n11 * n22 - n12 * n21) * (m11 * m22 - m12 * m21)
        = (n11 * m11 + n12 * m21) * (n21 * m12 + n22 * m22) -
          (n11 * m12 + n12 * m22) * (n21 * m11 + n22 * m21) := by ring
      _ = 1 * 1 - 0 * 0 := by rw [hI11, hI22, hI12, hI21]
      _ = 1 := by ring
  have hMN11 : m11 * n11 + m12 * n21 = 1 := by
    have h := congrArg Prod.fst (M.apply_symm_apply (1, 0))
    change (M.toContinuousLinearMap (M.symm.toContinuousLinearMap (1, 0))).1 = 1 at h
    rw [hlin M.toContinuousLinearMap (M.symm.toContinuousLinearMap (1, 0))] at h; exact h
  have hMN21 : m21 * n11 + m22 * n21 = 0 := by
    have h := congrArg Prod.snd (M.apply_symm_apply (1, 0))
    change (M.toContinuousLinearMap (M.symm.toContinuousLinearMap (1, 0))).2 = 0 at h
    rw [hlin M.toContinuousLinearMap (M.symm.toContinuousLinearMap (1, 0))] at h; exact h
  have hMN12 : m11 * n12 + m12 * n22 = 0 := by
    have h := congrArg Prod.fst (M.apply_symm_apply (0, 1))
    change (M.toContinuousLinearMap (M.symm.toContinuousLinearMap (0, 1))).1 = 0 at h
    rw [hlin M.toContinuousLinearMap (M.symm.toContinuousLinearMap (0, 1))] at h; exact h
  have hMN22 : m21 * n12 + m22 * n22 = 1 := by
    have h := congrArg Prod.snd (M.apply_symm_apply (0, 1))
    change (M.toContinuousLinearMap (M.symm.toContinuousLinearMap (0, 1))).2 = 1 at h
    rw [hlin M.toContinuousLinearMap (M.symm.toContinuousLinearMap (0, 1))] at h; exact h
  rw [hB1, hB2]
  constructor
  · calc (n11 * (a11 * m11 + a12 * m21) + n12 * (a21 * m11 + a22 * m21)) +
         (n21 * (a11 * m12 + a12 * m22) + n22 * (a21 * m12 + a22 * m22))
        = a11 * (m11 * n11 + m12 * n21) + a12 * (m21 * n11 + m22 * n21) +
          a21 * (m11 * n12 + m12 * n22) + a22 * (m21 * n12 + m22 * n22) := by ring
      _ = a11 * 1 + a12 * 0 + a21 * 0 + a22 * 1 := by rw [hMN11, hMN21, hMN12, hMN22]
      _ = a11 + a22 := by ring
  · calc (n11 * (a11 * m11 + a12 * m21) + n12 * (a21 * m11 + a22 * m21)) *
         (n21 * (a11 * m12 + a12 * m22) + n22 * (a21 * m12 + a22 * m22)) -
         (n11 * (a11 * m12 + a12 * m22) + n12 * (a21 * m12 + a22 * m22)) *
         (n21 * (a11 * m11 + a12 * m21) + n22 * (a21 * m11 + a22 * m21))
        = ((n11 * n22 - n12 * n21) * (m11 * m22 - m12 * m21)) * (a11 * a22 - a12 * a21) := by ring
      _ = 1 * (a11 * a22 - a12 * a21) := by rw [hdetNM]
      _ = a11 * a22 - a12 * a21 := one_mul _

lemma strong_roots_eq {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) {μ : Λ} {k l k' l' : ℝ}
    (h1 : strong d μ k l) (h2 : strong d μ k' l') :
    k = k' ∧ l = l' := by
  have hsum : k + l = k' + l' := h1.2.2.2.1.trans h2.2.2.2.1.symm
  have hprod : k * l = k' * l' := h1.2.2.2.2.1.trans h2.2.2.2.2.1.symm
  have hfac : (k - k') * (k - l') = 0 := by
    calc (k - k') * (k - l') = k ^ 2 - (k' + l') * k + k' * l' := by ring
      _ = k ^ 2 - (k + l) * k + k * l := by rw [← hsum, ← hprod]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfac with hk | hl
  · exact ⟨sub_eq_zero.mp hk, by linarith only [hsum, hk]⟩
  · have hkl' : k = l' := sub_eq_zero.mp hl
    have hlk' : l = k' := by linarith only [hsum, hkl']
    linarith only [h1.2.2.2.2.2.2, h2.2.2.2.2.2.2, hkl', hlk']

lemma tr_det_continuousAt {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) (μ₀ : Λ) (hsf : simpleFold d μ₀) :
    ContinuousAt (tr d) μ₀ ∧ ContinuousAt (det d) μ₀ := by
  have hdrift_cd : ContDiffAt ℝ ∞ (Function.uncurry d.drift) (μ₀, (0 : Plane)) :=
    hsf.1.2.self_of_nhds.2.2.2.1
  have hJ_cont : ContinuousAt (J d) μ₀ := by
    have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry d.drift)) (μ₀, (0 : Plane)) :=
      hdrift_cd.fderiv_right (by simp)
    have harg_c : ContinuousAt (fun μ : Λ => (μ, (0 : Plane))) μ₀ :=
      continuousAt_id.prodMk continuousAt_const
    have hfd_c : ContinuousAt (fun μ => (fderiv ℝ (Function.uncurry d.drift) (μ, (0 : Plane))).comp
        (ContinuousLinearMap.inr ℝ Λ Plane)) μ₀ :=
      (ContinuousAt.comp (f := fun μ : Λ => (μ, (0 : Plane))) (g := fderiv ℝ (Function.uncurry d.drift))
        hfd_cd.continuousAt harg_c).clm_comp continuousAt_const
    have hdrift_ev : ∀ᶠ μ in 𝓝 μ₀, ContDiffAt ℝ ∞ (Function.uncurry d.drift) (μ, (0 : Plane)) :=
      ((continuous_id.prodMk continuous_const).tendsto μ₀).eventually
        (hsf.1.2.mono fun _ hp => hp.2.2.2.1)
    refine hfd_c.congr (hdrift_ev.mono fun μ hμ => ?_)
    have hid : HasFDerivAt (fun p : Plane => p) (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
      hasFDerivAt_id (0 : Plane)
    have h1 := ((hμ.differentiableAt (by simp)).hasFDerivAt.comp (0 : Plane)
      ((hasFDerivAt_const μ (0 : Plane)).prodMk hid))
    exact h1.fderiv.symm
  have h10 : ContinuousAt (fun μ => J d μ (1, 0)) μ₀ := hJ_cont.clm_apply continuousAt_const
  have h01 : ContinuousAt (fun μ => J d μ (0, 1)) μ₀ := hJ_cont.clm_apply continuousAt_const
  exact ⟨(continuousAt_fst.comp h10).add (continuousAt_snd.comp h01),
    ((continuousAt_fst.comp h10).mul (continuousAt_snd.comp h01)).sub
      ((continuousAt_fst.comp h01).mul (continuousAt_snd.comp h10))⟩

/-! ### 5. Stage 1: Layer defining function `t` and normal displacement vector `v` -/

private lemma exists_layer_defining_fn {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) (μ₀ : Λ) (hsf : simpleFold d μ₀)
    {r : ℕ} (hr : 6 ≤ r)
    {r_μ ε_ext r_box r_col r_w : ℝ}
    {embed₀ : Λ → ℝ → Three → E} {step₀ : Λ → ℝ → Three → Three}
    {q_surf : Λ → Plane → Three}
    (hr_μ : 0 < r_μ) (hr_box : 0 < r_box) (hr_w : 0 < r_w)
    (hembed_cd : ContDiff ℝ r (fun p : Λ × ℝ × Three => embed₀ p.1 p.2.1 p.2.2))
    (hstep_cd : ContDiff ℝ r (fun p : Λ × ℝ × Three => step₀ p.1 p.2.1 p.2.2))
    (hqsurf_0 : q_surf μ₀ 0 = 0)
    (hqsurf_d0 : fderiv ℝ (q_surf μ₀) 0 =
      LinearMap.toContinuousLinearMap
        { toFun := fun p : Plane => (p.1, p.2, (0 : ℝ))
          map_add' := fun _ _ => by ext <;> simp
          map_smul' := fun _ _ => by ext <;> simp })
    (hemb : ∀ μ ∈ Metric.ball μ₀ r_μ, ∀ ε ∈ Ioo (-ε_ext) ε_ext,
      Topology.IsEmbedding (embed₀ μ ε) ∧ ∀ q : Three, Function.Injective (fderiv ℝ (embed₀ μ ε) q))
    (hinv : ∀ μ ∈ Metric.ball μ₀ r_μ, ∀ ε ∈ Ico 0 ε_ext,
      (∀ q ∈ Metric.ball (0 : Three) r_col, embed₀ μ ε q ∈ (d.tube μ ε).region) ∧
      (∀ q ∈ Metric.ball (0 : Three) r_box,
        step₀ μ ε q ∈ Metric.ball (0 : Three) r_col ∧
        (d.tube μ ε).P (embed₀ μ ε q) = embed₀ μ ε (step₀ μ ε q) ∧
        ∃ t γ, flight (d.tube μ ε) (embed₀ μ ε q) t γ))
    (hε_ext : 0 < ε_ext)
    (hsurf : ∀ μ ∈ Metric.ball μ₀ r_μ, ∀ w ∈ Metric.ball (0 : Plane) r_w,
      q_surf μ w ∈ Metric.ball (0 : Three) r_box ∧
      ContDiffAt ℝ ∞ (Function.uncurry q_surf) (μ, w) ∧
      embed₀ μ 0 (q_surf μ w) = d.surface μ w ∧
      step₀ μ 0 (q_surf μ w) = q_surf μ w ∧
      spectral d μ w ∧
      Set.range (fderiv ℝ (embed₀ μ 0) (q_surf μ w)) = Set.range (d.proj μ w)) :
    ∃ (δ_μ δ_p δ_t : ℝ) (w_of : Λ × Plane → Plane) (h_S : Λ × Plane → ℝ)
      (v : Λ × Plane → Three),
      0 < δ_μ ∧ δ_μ ≤ r_μ ∧ 0 < δ_p ∧ 0 < δ_t ∧
      ContDiffOn ℝ (r : ℕ) w_of (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p) ∧
      ContDiffOn ℝ (r : ℕ) h_S (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p) ∧
      ContDiffOn ℝ (r - 1 : ℕ) v (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p) ∧
      w_of (μ₀, 0) = 0 ∧ h_S (μ₀, 0) = 0 ∧
      fderiv ℝ (fun p => h_S (μ₀, p)) 0 = 0 ∧
      Function.Bijective (fderiv ℝ (fun p => w_of (μ₀, p)) 0) ∧
      (∀ μ ∈ Metric.ball μ₀ δ_μ,
        let p0 : Plane := ((q_surf μ 0).1, (q_surf μ 0).2.1)
        p0 ∈ Metric.ball (0 : Plane) δ_p ∧ w_of (μ, p0) = 0) ∧
      (∀ μ ∈ Metric.ball μ₀ δ_μ, ∀ p ∈ Metric.ball (0 : Plane) δ_p,
        let s : Three := (p.1, p.2, h_S (μ, p))
        let w : Plane := w_of (μ, p)
        w ∈ Metric.ball (0 : Plane) r_w ∧
        q_surf μ w = s ∧
        s ∈ Metric.ball (0 : Three) r_box ∧
        (∀ t ∈ Ioo (-δ_t) δ_t, (p.1, p.2, h_S (μ, p) + t) ∈ Metric.ball (0 : Three) r_box) ∧
        ContDiffAt ℝ ∞ (Function.uncurry d.ν) (μ, w) ∧
        0 < d.ν μ w ∧
        embed₀ μ 0 s = d.surface μ w ∧
        step₀ μ 0 s = s ∧
        spectral d μ w ∧
        Set.range (fderiv ℝ (embed₀ μ 0) s) = Set.range (d.proj μ w) ∧
        v (μ, p) = fderiv ℝ (step₀ μ 0) s (0, 0, 1) - (0, 0, 1) ∧
        (v (μ, p)).2.2 - fderiv ℝ (fun p' => h_S (μ, p')) p ((v (μ, p)).1, (v (μ, p)).2.1) =
          d.ν μ w - 1) ∧
      fderiv ℝ (fun p => Real.log (d.ν μ₀ (w_of (μ₀, p)))) 0 ((v (μ₀, 0)).1, (v (μ₀, 0)).2.1) ≠ 0 := by
  let proj12 : Three →L[ℝ] Plane :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let F_p : Λ × Plane → Plane := fun q => proj12 (q_surf q.1 q.2)
  have hqs_cd0 : ContDiffAt ℝ ∞ (Function.uncurry q_surf) (μ₀, 0) :=
    (hsurf μ₀ (Metric.mem_ball_self hr_μ) 0 (Metric.mem_ball_self hr_w)).2.1
  have hFp_cd : ContDiffAt ℝ (r : ℕ) F_p (μ₀, 0) :=
    (proj12.contDiff.contDiffAt.comp (μ₀, 0) hqs_cd0).of_le (by simp)
  have hFp_0 : F_p (μ₀, 0) = 0 := by simp [F_p, hqsurf_0, proj12]
  have hFp_dw0 : fderiv ℝ (fun w => F_p (μ₀, w)) 0 = ContinuousLinearMap.id ℝ Plane := by
    have hid : HasFDerivAt (fun w : Plane => w) (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
      hasFDerivAt_id (0 : Plane)
    have hqs_d : DifferentiableAt ℝ (q_surf μ₀) 0 :=
      (hqs_cd0.differentiableAt (by simp)).comp 0 ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid).differentiableAt
    have hfd := (proj12.hasFDerivAt.comp 0 hqs_d.hasFDerivAt).fderiv
    change fderiv ℝ (proj12 ∘ q_surf μ₀) 0 = _
    rw [hfd, hqsurf_d0]
    apply ContinuousLinearMap.ext; intro p; rfl
  obtain ⟨w_of, δ_μ₁, δ_w₁, δ_p₁, hδμ₁, hδw₁, hδp₁, hw_cd, hw_0, hw_right, hw_left⟩ :=
    parametric_localInverse (m := r) (by omega) hFp_cd (by rw [hFp_dw0]; exact Function.bijective_id)
  rw [hFp_0] at hw_cd hw_0 hw_right hw_left
  -- `fderiv ℝ (fun p => w_of (μ₀, p)) 0 = id`
  have hw_d0 : fderiv ℝ (fun p => w_of (μ₀, p)) 0 = ContinuousLinearMap.id ℝ Plane := by
    have hid : HasFDerivAt (fun p : Plane => p) (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
      hasFDerivAt_id (0 : Plane)
    have hmem0 : (μ₀, (0 : Plane)) ∈ Metric.ball μ₀ δ_μ₁ ×ˢ Metric.ball (0 : Plane) δ_p₁ :=
      ⟨Metric.mem_ball_self hδμ₁, Metric.mem_ball_self hδp₁⟩
    have h1 : DifferentiableAt ℝ (fun p => w_of (μ₀, p)) 0 := by
      have hcd := hw_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem0)
      exact (HasFDerivAt.comp (g := w_of) 0 (hcd.differentiableAt (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt
        ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid)).differentiableAt
    have h2 : HasFDerivAt (fun w => F_p (μ₀, w)) (ContinuousLinearMap.id ℝ Plane) (w_of (μ₀, 0)) := by
      rw [hw_0, ← hFp_dw0]
      exact (HasFDerivAt.comp (g := F_p) 0 ((hFp_cd.differentiableAt (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt)
        ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid)).differentiableAt.hasFDerivAt
    have hcomp : fderiv ℝ ((fun w => F_p (μ₀, w)) ∘ fun p => w_of (μ₀, p)) 0 =
        (ContinuousLinearMap.id ℝ Plane).comp (fderiv ℝ (fun p => w_of (μ₀, p)) 0) :=
      (h2.comp 0 h1.hasFDerivAt).fderiv
    have heq : (fun p => F_p (μ₀, w_of (μ₀, p))) =ᶠ[𝓝 0] fun p => p :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδp₁) fun p hp =>
        (hw_right μ₀ (Metric.mem_ball_self hδμ₁) p hp).2
    rw [show fderiv ℝ ((fun w => F_p (μ₀, w)) ∘ fun p => w_of (μ₀, p)) 0 =
        fderiv ℝ (fun p => p) 0 from heq.fderiv_eq, fderiv_fun_id] at hcomp
    simpa [ContinuousLinearMap.id_comp] using hcomp.symm
  -- Define `h_S(μ, p) = (q_surf μ (w_of (μ, p))).2.2`
  let h_S : Λ × Plane → ℝ := fun q => (q_surf q.1 (w_of q)).2.2
  have hlayer := hsf.1.2
  have hP_ev : ∀ᶠ q : Λ × Plane in 𝓝 (μ₀, 0),
      ContDiffAt ℝ ∞ (d.tube q.1 0).P (d.surface q.1 q.2) := by
    have hsurf_c : ContinuousAt (fun q : Λ × Plane => (q.1, (0 : ℝ), d.surface q.1 q.2)) (μ₀, 0) :=
      continuousAt_fst.prodMk (continuousAt_const.prodMk hlayer.self_of_nhds.1.continuousAt)
    have ht : Tendsto (fun q : Λ × Plane => (q.1, (0 : ℝ), d.surface q.1 q.2))
        (𝓝 (μ₀, 0)) (𝓝[{w : Λ × ℝ × E | 0 ≤ w.2.1}] (μ₀, 0, d.surface μ₀ 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsurf_c
        (Eventually.of_forall fun _ => by change (0 : ℝ) ≤ 0; exact le_rfl)
    exact (ht.eventually hsf.1.1.2.2.2.1).mono fun q hq => by
      have hcd_s : ContDiffAt ℝ ∞ (fun y : E => (q.1, (0 : ℝ), y)) (d.surface q.1 q.2) :=
        contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
      have hcomp := hq.2.1.comp (s := Set.univ) (d.surface q.1 q.2) hcd_s.contDiffWithinAt
        (fun _ _ => by change (0 : ℝ) ≤ 0; exact le_rfl)
      exact hcomp.contDiffAt univ_mem
  have hqsurf_ev : ∀ᶠ q : Λ × Plane in 𝓝 (μ₀, 0),
      ContDiffAt ℝ ∞ (Function.uncurry q_surf) q ∧
      ContDiffAt ℝ ∞ (Function.uncurry d.ν) q ∧
      0 < d.ν q.1 q.2 ∧
      ContDiffAt ℝ ∞ (d.tube q.1 0).P (d.surface q.1 q.2) ∧
      ContDiffAt ℝ ∞ (Function.uncurry d.surface) q := by
    have hmem_b : Metric.ball μ₀ r_μ ×ˢ Metric.ball (0 : Plane) r_w ∈ 𝓝 (μ₀, (0 : Plane)) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds μ₀ hr_μ) (Metric.ball_mem_nhds (0 : Plane) hr_w)
    filter_upwards [hlayer, hP_ev, hmem_b] with q hq hPq hqb
    exact ⟨(hsurf q.1 hqb.1 q.2 hqb.2).2.1, hq.2.1, (hsurf q.1 hqb.1 q.2 hqb.2).2.2.2.2.1.2.1, hPq, hq.1⟩
  obtain ⟨r_q, hr_q, hball_q⟩ := Metric.eventually_nhds_iff.mp hqsurf_ev
  set δ_μ₂ : ℝ := min δ_μ₁ (min r_μ (r_q / 2))
  set δ_w₂ : ℝ := min (min r_w δ_w₁) (r_q / 2)
  have hδμ₂ : 0 < δ_μ₂ := lt_min hδμ₁ (lt_min hr_μ (half_pos hr_q))
  have hδw₂ : 0 < δ_w₂ := lt_min (lt_min hr_w hδw₁) (half_pos hr_q)
  have hw_cont : ContinuousAt w_of (μ₀, 0) :=
    (hw_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hδμ₁, Metric.mem_ball_self hδp₁⟩)).continuousAt
  obtain ⟨r_p₂, hr_p₂, hball_p₂⟩ := Metric.eventually_nhds_iff.mp
    (hw_cont.eventually (by
      have hb : Metric.ball (w_of (μ₀, 0)) δ_w₂ ∈ 𝓝 (w_of (μ₀, 0)) := Metric.ball_mem_nhds _ hδw₂
      exact Filter.mem_of_superset hb fun z hz => by
        change z ∈ Metric.ball (0 : Plane) δ_w₂; rwa [← hw_0]))
  set δ_μ : ℝ := min δ_μ₂ (r_p₂ / 2)
  set δ_p : ℝ := min δ_p₁ (r_p₂ / 2)
  have hδμ : 0 < δ_μ := lt_min hδμ₂ (half_pos hr_p₂)
  have hδp : 0 < δ_p := lt_min hδp₁ (half_pos hr_p₂)
  have hw_in_w2 : ∀ μ ∈ Metric.ball μ₀ δ_μ, ∀ p ∈ Metric.ball (0 : Plane) δ_p,
      w_of (μ, p) ∈ Metric.ball (0 : Plane) δ_w₂ := fun μ hμ p hp =>
    hball_p₂ (by
      rw [Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hμ).trans_le (min_le_right _ _)|>.trans (half_lt_self hr_p₂))
        ((Metric.mem_ball.mp hp).trans_le (min_le_right _ _)|>.trans (half_lt_self hr_p₂)))
  have hq_pair_in : ∀ μ ∈ Metric.ball μ₀ δ_μ, ∀ p ∈ Metric.ball (0 : Plane) δ_p,
      dist (μ, w_of (μ, p)) (μ₀, 0) < r_q := fun μ hμ p hp => by
    rw [Prod.dist_eq]
    have hw2 := Metric.mem_ball.mp (hw_in_w2 μ hμ p hp)
    exact max_lt
      (((Metric.mem_ball.mp hμ).trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans
        (half_lt_self hr_q))
      ((hw2.trans_le (min_le_right _ _)).trans (half_lt_self hr_q))
  have hhS_cd : ContDiffOn ℝ (r : ℕ) h_S (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p) := by
    intro q hq
    have hq_cd := (hball_q (hq_pair_in q.1 hq.1 q.2 hq.2)).1.of_le (by simp : ((r : ℕ) : WithTop ℕ∞) ≤ ∞)
    have hw_at := hw_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq.1,
       Metric.ball_subset_ball (min_le_left _ _) hq.2⟩)
    exact (contDiffAt_snd.snd.comp q (hq_cd.comp q (contDiffAt_fst.prodMk hw_at))).contDiffWithinAt
  have hhS_0 : h_S (μ₀, 0) = 0 := by simp [h_S, hw_0, hqsurf_0]
  have hqs_eq_s : ∀ μ ∈ Metric.ball μ₀ δ_μ, ∀ p ∈ Metric.ball (0 : Plane) δ_p,
      q_surf μ (w_of (μ, p)) = (p.1, p.2, h_S (μ, p)) := fun μ hμ p hp => by
    have hright : proj12 (q_surf μ (w_of (μ, p))) = p :=
      (hw_right μ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hμ)
        p (Metric.ball_subset_ball (min_le_left _ _) hp)).2
    exact Prod.ext (congrArg (fun x : Plane => x.1) hright)
      (Prod.ext (congrArg (fun x : Plane => x.2) hright) rfl)
  have hhS_d0 : fderiv ℝ (fun p => h_S (μ₀, p)) 0 = 0 := by
    have hid : HasFDerivAt (fun p : Plane => p) (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
      hasFDerivAt_id (0 : Plane)
    have hqs_d : HasFDerivAt (q_surf μ₀) (fderiv ℝ (q_surf μ₀) 0) 0 :=
      (HasFDerivAt.comp (g := Function.uncurry q_surf) 0 (hqs_cd0.differentiableAt (by simp)).hasFDerivAt
        ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid)).differentiableAt.hasFDerivAt
    have hmem0 : (μ₀, (0 : Plane)) ∈ Metric.ball μ₀ δ_μ₁ ×ˢ Metric.ball (0 : Plane) δ_p₁ :=
      ⟨Metric.mem_ball_self hδμ₁, Metric.mem_ball_self hδp₁⟩
    have hw_at := (hw_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem0)).differentiableAt
      (by exact_mod_cast (by omega : r ≠ 0))
    have hw_d : HasFDerivAt (fun p => w_of (μ₀, p)) _ 0 :=
      HasFDerivAt.comp (g := w_of) 0 hw_at.hasFDerivAt ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid)
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp 0
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp 0
        ((show HasFDerivAt (q_surf μ₀) (fderiv ℝ (q_surf μ₀) 0) (w_of (μ₀, 0)) by
          rw [hw_0]; exact hqs_d).comp 0 hw_d))
    rw [show fderiv ℝ (fun p => h_S (μ₀, p)) 0 = _ from hcomp.fderiv, hqsurf_d0]
    apply ContinuousLinearMap.ext; intro p; rfl
  -- Choose `δ_t > 0` so `(p.1, p.2, h_S (μ, p) + t) ∈ ball 0 r_box`
  have hhS_c : ContinuousAt h_S (μ₀, 0) :=
    (hhS_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hδμ, Metric.mem_ball_self hδp⟩)).continuousAt
  obtain ⟨r_b, hr_b, hball_b⟩ := Metric.eventually_nhds_iff.mp
    (hhS_c.abs.eventually (gt_mem_nhds (by
      change |h_S (μ₀, 0)| < r_box / 2
      rw [hhS_0, abs_zero]; exact half_pos hr_box)))
  set δ_μ' : ℝ := min δ_μ (r_b / 2)
  set δ_p' : ℝ := min (min δ_p (r_b / 2)) (r_box / 2)
  set δ_t : ℝ := r_box / 4
  have hδμ' : 0 < δ_μ' := lt_min hδμ (half_pos hr_b)
  have hδp' : 0 < δ_p' := lt_min (lt_min hδp (half_pos hr_b)) (half_pos hr_box)
  have hδt : 0 < δ_t := div_pos hr_box (by norm_num)
  -- Define `F_t` and Hadamard quotient `V`
  let F_t : (Λ × Plane) × ℝ → Three := fun q =>
    step₀ q.1.1 0 (q.1.2.1, q.1.2.2, h_S q.1 + q.2) - (q.1.2.1, q.1.2.2, h_S q.1 + q.2)
  have hFt_cd : ContDiffOn ℝ (r : ℕ) F_t
      ((Metric.ball μ₀ δ_μ' ×ˢ Metric.ball 0 δ_p') ×ˢ Ioo (-δ_t) δ_t) := by
    intro q hq
    have hhS_at := hhS_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1.1,
       Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq.1.2⟩)
    have harg : ContDiffAt ℝ (r : ℕ)
        (fun w : (Λ × Plane) × ℝ => (w.1.2.1, w.1.2.2, h_S w.1 + w.2)) q :=
      contDiffAt_fst.snd.fst.prodMk (contDiffAt_fst.snd.snd.prodMk
        ((hhS_at.comp q contDiffAt_fst).add contDiffAt_snd))
    have hst : ContDiffAt ℝ (r : ℕ) (fun w : (Λ × Plane) × ℝ =>
        step₀ w.1.1 0 (w.1.2.1, w.1.2.2, h_S w.1 + w.2)) q :=
      (hstep_cd.contDiffAt.comp q (contDiffAt_fst.fst.prodMk (contDiffAt_const.prodMk harg)))
    exact (hst.sub harg).contDiffWithinAt
  have hV_cd : ContDiffOn ℝ (r - 1 : ℕ) (hadamardDiv F_t)
      ((Metric.ball μ₀ δ_μ' ×ˢ Metric.ball 0 δ_p') ×ˢ Ioo (-δ_t) δ_t) := by
    have hF' : ContDiffOn ℝ ((r - 1 : ℕ) + 1 : ℕ) F_t
        ((Metric.ball μ₀ δ_μ' ×ˢ Metric.ball 0 δ_p') ×ˢ Ioo (-δ_t) δ_t) := by
      have : ((r - 1 : ℕ) + 1 : ℕ) = r := by omega
      rwa [this]
    exact hadamardDiv_contDiffOn (Metric.isOpen_ball.prod Metric.isOpen_ball) hδt hF'
  let v : Λ × Plane → Three := fun q => hadamardDiv F_t (q, 0)
  have hv_cd : ContDiffOn ℝ (r - 1 : ℕ) v (Metric.ball μ₀ δ_μ' ×ˢ Metric.ball 0 δ_p') := by
    intro q hq
    have hmem : (q, (0 : ℝ)) ∈ (Metric.ball μ₀ δ_μ' ×ˢ Metric.ball (0 : Plane) δ_p') ×ˢ Ioo (-δ_t) δ_t :=
      ⟨hq, neg_lt_zero.mpr hδt, hδt⟩
    have hV_at := hV_cd.contDiffAt (((Metric.isOpen_ball.prod Metric.isOpen_ball).prod isOpen_Ioo).mem_nhds hmem)
    exact (hV_at.comp q (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have hv_eq : ∀ μ ∈ Metric.ball μ₀ δ_μ', ∀ p ∈ Metric.ball (0 : Plane) δ_p',
      v (μ, p) = fderiv ℝ (step₀ μ 0) (p.1, p.2, h_S (μ, p)) (0, 0, 1) - (0, 0, 1) := by
    intro μ hμ p hp
    change hadamardDiv F_t ((μ, p), 0) = _
    rw [hadamardDiv_zero]
    have hst_d : HasFDerivAt (step₀ μ 0) (fderiv ℝ (step₀ μ 0) (p.1, p.2, h_S (μ, p)))
        (p.1, p.2, h_S (μ, p)) := by
      have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) (p.1, p.2, h_S (μ, p)) :=
        hasFDerivAt_id _
      have harg := (hasFDerivAt_const μ (p.1, p.2, h_S (μ, p))).prodMk
        ((hasFDerivAt_const (0 : ℝ) (p.1, p.2, h_S (μ, p))).prodMk hid)
      have hd := (hstep_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0))
        (μ, 0, (p.1, p.2, h_S (μ, p)))).hasFDerivAt
      exact (HasFDerivAt.comp (g := fun w : Λ × ℝ × Three => step₀ w.1 w.2.1 w.2.2)
        (p.1, p.2, h_S (μ, p)) hd harg).differentiableAt.hasFDerivAt
    have hin : HasFDerivAt (fun t : ℝ => (p.1, p.2, h_S (μ, p) + t))
        ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) 0 :=
      (hasFDerivAt_const p.1 0).prodMk
        ((hasFDerivAt_const p.2 0).prodMk
          ((hasFDerivAt_const (h_S (μ, p)) 0).add (hasFDerivAt_id 0) |>.congr_fderiv (zero_add _)))
    have hst_at : HasFDerivAt (step₀ μ 0) (fderiv ℝ (step₀ μ 0) (p.1, p.2, h_S (μ, p)))
        (p.1, p.2, h_S (μ, p) + 0) := by rwa [add_zero]
    have hline : HasFDerivAt (fun t : ℝ => F_t ((μ, p), t))
        ((fderiv ℝ (step₀ μ 0) (p.1, p.2, h_S (μ, p))).comp
          ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) -
          ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)))) 0 :=
      (HasFDerivAt.comp (g := step₀ μ 0) (0 : ℝ) hst_at hin).sub hin
    have hmem : ((μ, p), (0 : ℝ)) ∈ (Metric.ball μ₀ δ_μ' ×ˢ Metric.ball (0 : Plane) δ_p') ×ˢ Ioo (-δ_t) δ_t :=
      ⟨⟨hμ, hp⟩, neg_lt_zero.mpr hδt, hδt⟩
    have hFt_at := (hFt_cd.contDiffAt (((Metric.isOpen_ball.prod Metric.isOpen_ball).prod isOpen_Ioo).mem_nhds hmem)).differentiableAt
      (by exact_mod_cast (by omega : r ≠ 0))
    have hchain := HasFDerivAt.comp (g := F_t) (0 : ℝ) hFt_at.hasFDerivAt
      ((hasFDerivAt_const (μ, p) (0 : ℝ)).prodMk (hasFDerivAt_id 0))
    have hclm := congrArg (fun T : ℝ →L[ℝ] Three => T 1) (hchain.unique hline)
    exact hclm
  have hp0_mem_ev : ∀ᶠ μ in 𝓝 μ₀,
      ((q_surf μ 0).1, (q_surf μ 0).2.1) ∈ Metric.ball (0 : Plane) δ_p' := by
    have harg_c : ContinuousAt (fun μ : Λ => (μ, (0 : Plane))) μ₀ :=
      continuousAt_id.prodMk continuousAt_const
    have hc : ContinuousAt (fun μ => proj12 (q_surf μ 0)) μ₀ :=
      proj12.continuous.continuousAt.comp
        (ContinuousAt.comp (f := fun μ : Λ => (μ, (0 : Plane))) (g := Function.uncurry q_surf)
          hqs_cd0.continuousAt harg_c)
    exact hc.eventually (by
      have hb : Metric.ball (proj12 (q_surf μ₀ 0)) δ_p' ∈ 𝓝 (proj12 (q_surf μ₀ 0)) :=
        Metric.ball_mem_nhds _ hδp'
      exact Filter.mem_of_superset hb fun z hz => by
        change z ∈ Metric.ball (0 : Plane) δ_p'; rwa [hqsurf_0, map_zero] at hz)
  obtain ⟨r_p0, hr_p0, hball_p0⟩ := Metric.eventually_nhds_iff.mp hp0_mem_ev
  set δ_μ'' : ℝ := min δ_μ' r_p0
  have hδμ'' : 0 < δ_μ'' := lt_min hδμ' hr_p0
  have hδp'_le_p1 : δ_p' ≤ δ_p₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨δ_μ'', δ_p', δ_t, w_of, h_S, v, hδμ'',
    (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
    hδp', hδt,
    hw_cd.mono (Set.prod_mono
      (Metric.ball_subset_ball ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
      (Metric.ball_subset_ball hδp'_le_p1)),
    hhS_cd.mono (Set.prod_mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))),
    hv_cd.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) subset_rfl),
    hw_0, hhS_0, hhS_d0, by rw [hw_d0]; exact Function.bijective_id,
    fun μ hμ => by
      have hp0 : ((q_surf μ 0).1, (q_surf μ 0).2.1) ∈ Metric.ball (0 : Plane) δ_p' :=
        hball_p0 ((Metric.mem_ball.mp hμ).trans_le (min_le_right _ _))
      refine ⟨hp0, ?_⟩
      have hμ1 : μ ∈ Metric.ball μ₀ δ_μ₁ :=
        Metric.ball_subset_ball ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) hμ
      exact hw_left μ hμ1 0 (Metric.mem_ball_self hδw₁) (Metric.ball_subset_ball hδp'_le_p1 hp0), ?_, ?_⟩
  · intro μ hμ_in p hp
    have hμ : μ ∈ Metric.ball μ₀ δ_μ' := Metric.ball_subset_ball (min_le_left _ _) hμ_in
    have hμ0 : μ ∈ Metric.ball μ₀ δ_μ := Metric.ball_subset_ball (min_le_left _ _) hμ
    have hp0 : p ∈ Metric.ball (0 : Plane) δ_p := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp
    have hμr : μ ∈ Metric.ball μ₀ r_μ :=
      Metric.ball_subset_ball ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hμ0
    have hwr : w_of (μ, p) ∈ Metric.ball (0 : Plane) r_w :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) (hw_in_w2 μ hμ0 p hp0)
    have hqeq : q_surf μ (w_of (μ, p)) = (p.1, p.2, h_S (μ, p)) := hqs_eq_s μ hμ0 p hp0
    obtain ⟨hqs_box, _, hemb_s, hst_s, hsp_s, hrg_s⟩ := hsurf μ hμr (w_of (μ, p)) hwr
    rw [hqeq] at hqs_box hemb_s hst_s hrg_s
    have hν_cd : ContDiffAt ℝ ∞ (Function.uncurry d.ν) (μ, w_of (μ, p)) :=
      (hball_q (hq_pair_in μ hμ0 p hp0)).2.1
    have ht_box : ∀ t ∈ Ioo (-δ_t) δ_t, (p.1, p.2, h_S (μ, p) + t) ∈ Metric.ball (0 : Three) r_box := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def]
      have hp_n : ‖p‖ < r_box / 2 := by
        rw [← dist_zero_right]; exact (Metric.mem_ball.mp hp).trans_le (min_le_right _ _)
      have hh_n : |h_S (μ, p)| < r_box / 2 := hball_b (by
        rw [Prod.dist_eq]
        exact max_lt
          ((Metric.mem_ball.mp hμ).trans_le (min_le_right _ _) |>.trans (half_lt_self hr_b))
          ((Metric.mem_ball.mp hp).trans_le ((min_le_left _ _).trans (min_le_right _ _)) |>.trans (half_lt_self hr_b)))
      have ht_n : |t| < r_box / 4 := abs_lt.mpr ht
      have h1 : ‖p.1‖ < r_box := (norm_fst_le p).trans_lt (hp_n.trans (half_lt_self hr_box))
      have h2 : ‖p.2‖ < r_box := (norm_snd_le p).trans_lt (hp_n.trans (half_lt_self hr_box))
      have h3 : ‖h_S (μ, p) + t‖ < r_box := by
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans_lt (by linarith only [hh_n, ht_n, hr_box])
      exact max_lt h1 (max_lt h2 h3)
    have hdt_v : (v (μ, p)).2.2 - fderiv ℝ (fun p' => h_S (μ, p')) p ((v (μ, p)).1, (v (μ, p)).2.1) =
        d.ν μ (w_of (μ, p)) - 1 := by
      set s : Three := (p.1, p.2, h_S (μ, p))
      set w : Plane := w_of (μ, p)
      set P_w : Three →L[ℝ] E := fderiv ℝ (embed₀ μ 0) s
      set L_s : Three →L[ℝ] Three := fderiv ℝ (step₀ μ 0) s
      set L : E →L[ℝ] E := lin d μ w
      set D_w : Plane →L[ℝ] E := fderiv ℝ (d.surface μ) w
      set ν : ℝ := d.ν μ w
      set Dh : Plane →L[ℝ] ℝ := fderiv ℝ (fun p' => h_S (μ, p')) p
      set Dw_of : Plane →L[ℝ] Plane := fderiv ℝ (fun p' => w_of (μ, p')) p
      have hPinj : Function.Injective P_w := (hemb μ hμr 0 ⟨neg_lt_zero.mpr hε_ext, hε_ext⟩).2 s
      have hP_s : ContDiffAt ℝ ∞ (d.tube μ 0).P (d.surface μ w) :=
        (hball_q (hq_pair_in μ hμ0 p hp0)).2.2.2.1
      have hcomm : L.comp P_w = P_w.comp L_s := by
        have hev : (fun q => (d.tube μ 0).P (embed₀ μ 0 q)) =ᶠ[𝓝 s] (fun q => embed₀ μ 0 (step₀ μ 0 q)) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hqs_box) fun q hq =>
            ((hinv μ hμr 0 ⟨le_rfl, hε_ext⟩).2 q hq).2.1
        have hst_d : HasFDerivAt (step₀ μ 0) L_s s := by
          have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) s := hasFDerivAt_id s
          have harg := (hasFDerivAt_const μ s).prodMk ((hasFDerivAt_const (0 : ℝ) s).prodMk hid)
          exact ((hstep_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (μ, 0, s)).hasFDerivAt.comp
            s harg).differentiableAt.hasFDerivAt
        have he_d : HasFDerivAt (embed₀ μ 0) P_w s := by
          have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) s := hasFDerivAt_id s
          have harg := (hasFDerivAt_const μ s).prodMk ((hasFDerivAt_const (0 : ℝ) s).prodMk hid)
          exact ((hembed_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (μ, 0, s)).hasFDerivAt.comp
            s harg).differentiableAt.hasFDerivAt
        have he_d' : HasFDerivAt (embed₀ μ 0) P_w (step₀ μ 0 s) := by rwa [hst_s]
        have hL_d : HasFDerivAt (d.tube μ 0).P L (embed₀ μ 0 s) := by
          rw [hemb_s]; exact (hP_s.differentiableAt (by simp)).hasFDerivAt
        have hL := (hL_d.comp s he_d).fderiv
        have hR := (he_d'.comp s hst_d).fderiv
        exact hL.symm.trans (hev.fderiv_eq.trans hR)
      -- Derivative of `s_surf (μ, p') = (p'.1, p'.2, h_S (μ, p'))` satisfies `P_w ∘ D_s = D_w ∘ Dw_of`
      let D_s : Plane →L[ℝ] Three := (ContinuousLinearMap.id ℝ Plane).prod Dh |> fun T =>
        (ContinuousLinearMap.fst ℝ ℝ ℝ |>.comp (ContinuousLinearMap.fst ℝ Plane ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ |>.comp (ContinuousLinearMap.fst ℝ Plane ℝ)).prod
            (ContinuousLinearMap.snd ℝ Plane ℝ)) |>.comp T
      have hDs_val : ∀ u : Plane, D_s u = (u.1, u.2, Dh u) := fun _ => rfl
      have hopen_dp1 : IsOpen (Metric.ball μ₀ δ_μ₁ ×ˢ Metric.ball (0 : Plane) δ_p₁) :=
        Metric.isOpen_ball.prod Metric.isOpen_ball
      have hopen_dp : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_p) :=
        Metric.isOpen_ball.prod Metric.isOpen_ball
      have hDw_of_surj : Function.Surjective Dw_of := by
        have hF_d : DifferentiableAt ℝ (fun w' => F_p (μ, w')) w := by
          have hq_cd := (hball_q (hq_pair_in μ hμ0 p hp0)).1
          have hid : HasFDerivAt (fun w' : Plane => w') (ContinuousLinearMap.id ℝ Plane) w := hasFDerivAt_id w
          have harg := (hasFDerivAt_const μ w).prodMk hid
          exact (proj12.hasFDerivAt.comp w ((hq_cd.differentiableAt (by simp)).hasFDerivAt.comp w harg)).differentiableAt
        have hw_d : DifferentiableAt ℝ (fun p' => w_of (μ, p')) p := by
          have hμ_1 : μ ∈ Metric.ball μ₀ δ_μ₁ :=
            Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hμ0
          have hp_1 : p ∈ Metric.ball (0 : Plane) δ_p₁ :=
            Metric.ball_subset_ball (min_le_left _ _) hp0
          have hcd := hw_cd.contDiffAt (x := (μ, p)) (hopen_dp1.mem_nhds ⟨hμ_1, hp_1⟩)
          have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) p := hasFDerivAt_id p
          exact ((hcd.differentiableAt (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt.comp p
            ((hasFDerivAt_const μ p).prodMk hid)).differentiableAt
        have heq_id : ((fun w' => F_p (μ, w')) ∘ fun p' => w_of (μ, p')) =ᶠ[𝓝 p] fun p' => p' :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp0) fun p' hp' =>
            (hw_right μ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hμ0)
              p' (Metric.ball_subset_ball (min_le_left _ _) hp')).2
        have hcomp_id : (fderiv ℝ (fun w' => F_p (μ, w')) w).comp Dw_of = ContinuousLinearMap.id ℝ Plane := by
          have hc := (hF_d.hasFDerivAt.comp p hw_d.hasFDerivAt).fderiv
          rw [heq_id.fderiv_eq, fderiv_fun_id] at hc
          exact hc.symm
        have hinj : Function.Injective Dw_of := fun a b hab => by
          have := congrArg (fderiv ℝ (fun w' => F_p (μ, w')) w) hab
          change ((fderiv ℝ (fun w' => F_p (μ, w')) w).comp Dw_of) a =
            ((fderiv ℝ (fun w' => F_p (μ, w')) w).comp Dw_of) b at this
          simpa [hcomp_id] using this
        exact LinearMap.injective_iff_surjective.mp hinj
      have hPwDs : P_w.comp D_s = D_w.comp Dw_of := by
        have hev_s : (embed₀ μ 0 ∘ fun p' : Plane => (p'.1, p'.2, h_S (μ, p'))) =ᶠ[𝓝 p]
            (d.surface μ ∘ fun p' : Plane => w_of (μ, p')) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp0) fun p' hp' => by
            have hμ0' : μ ∈ Metric.ball μ₀ r_μ := hμr
            have hwr' : w_of (μ, p') ∈ Metric.ball (0 : Plane) r_w :=
              Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) (hw_in_w2 μ hμ0 p' hp')
            change embed₀ μ 0 (p'.1, p'.2, h_S (μ, p')) = d.surface μ (w_of (μ, p'))
            rw [← hqs_eq_s μ hμ0 p' hp']
            exact (hsurf μ hμ0' (w_of (μ, p')) hwr').2.2.1
        have hμ_0 : μ ∈ Metric.ball μ₀ δ_μ₂ := Metric.ball_subset_ball (min_le_left _ _) hμ0
        have hp_0 : p ∈ Metric.ball (0 : Plane) δ_p₁ := Metric.ball_subset_ball (min_le_left _ _) hp0
        have hs_d : HasFDerivAt (fun p' : Plane => (p'.1, p'.2, h_S (μ, p'))) D_s p := by
          have hDh : HasFDerivAt (fun p' => h_S (μ, p')) Dh p := by
            have hcd := hhS_cd.contDiffAt (x := (μ, p)) (hopen_dp.mem_nhds ⟨hμ0, hp0⟩)
            have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) p := hasFDerivAt_id p
            exact ((hcd.differentiableAt (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt.comp p
              ((hasFDerivAt_const μ p).prodMk hid)).differentiableAt.hasFDerivAt
          exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk hDh)).congr_fderiv
            (ContinuousLinearMap.ext fun _ => rfl)
        have he_d : HasFDerivAt (embed₀ μ 0) P_w s := by
          have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) s := hasFDerivAt_id s
          have harg := (hasFDerivAt_const μ s).prodMk ((hasFDerivAt_const (0 : ℝ) s).prodMk hid)
          exact ((hembed_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (μ, 0, s)).hasFDerivAt.comp
            s harg).differentiableAt.hasFDerivAt
        have hw_d : HasFDerivAt (fun p' => w_of (μ, p')) Dw_of p := by
          have hμ_1 : μ ∈ Metric.ball μ₀ δ_μ₁ :=
            Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hμ0
          have hp_1 : p ∈ Metric.ball (0 : Plane) δ_p₁ :=
            Metric.ball_subset_ball (min_le_left _ _) hp0
          have hcd := hw_cd.contDiffAt (x := (μ, p)) (hopen_dp1.mem_nhds ⟨hμ_1, hp_1⟩)
          have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) p := hasFDerivAt_id p
          exact ((hcd.differentiableAt (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt.comp p
            ((hasFDerivAt_const μ p).prodMk hid)).differentiableAt.hasFDerivAt
        have hD_d : HasFDerivAt (d.surface μ) D_w w := by
          have hsurf_cd : ContDiffAt ℝ ∞ (Function.uncurry d.surface) (μ, w) :=
            (hball_q (hq_pair_in μ hμ0 p hp0)).2.2.2.2
          have hid : HasFDerivAt (fun w' : Plane => w') (ContinuousLinearMap.id ℝ Plane) w := hasFDerivAt_id w
          exact ((hsurf_cd.differentiableAt (by simp)).hasFDerivAt.comp w
            ((hasFDerivAt_const μ w).prodMk hid)).differentiableAt.hasFDerivAt
        exact (he_d.comp p hs_d).fderiv.symm.trans (hev_s.fderiv_eq.trans (hD_d.comp p hw_d).fderiv)
      have hrange_eq : ∀ y : E, y ∈ Set.range D_w ↔ ∃ u : Plane, y = P_w (D_s u) := by
        intro y; constructor
        · rintro ⟨q, rfl⟩
          obtain ⟨u, rfl⟩ := hDw_of_surj q
          exact ⟨u, (congrArg (fun T : Plane →L[ℝ] E => T u) hPwDs).symm⟩
        · rintro ⟨u, rfl⟩
          exact ⟨Dw_of u, (congrArg (fun T : Plane →L[ℝ] E => T u) hPwDs).symm⟩
      -- Use `spectral` decomposition of `range proj`
      have hproj_idem := hsp_s.2.2.2.1
      obtain ⟨_, _, hLD, _, _, ⟨z, hz_not, hLz_mem, hproj_iff⟩, _⟩ := hsp_s
      let e₃ : Three := (0, 0, 1)
      have hPe₃_mem : d.proj μ w (P_w e₃) = P_w e₃ := by
        have : P_w e₃ ∈ Set.range (d.proj μ w) := by rw [← hrg_s]; exact ⟨e₃, rfl⟩
        obtain ⟨x, hx⟩ := this
        rw [← hx, (hproj_idem x).1]
      obtain ⟨q', c, hq'c⟩ := (hproj_iff (P_w e₃)).mp hPe₃_mem
      have hc_ne : c ≠ 0 := by
        intro hc0; subst hc0
        rw [zero_smul, add_zero] at hq'c
        obtain ⟨u', hu'⟩ := (hrange_eq (P_w e₃)).mp ⟨q', hq'c.symm⟩
        have he3 : e₃ = D_s u' := hPinj hu'
        have := congrArg (fun t : Three => t.2.2 - Dh (t.1, t.2.1)) he3
        have hDh0 : Dh (0, 0) = 0 := map_zero Dh
        change 1 - Dh (0, 0) = Dh u' - Dh u' at this
        rw [hDh0, sub_zero, sub_self] at this
        exact one_ne_zero this
      have hP_w : P_w (L_s e₃ - ν • e₃) ∈ Set.range D_w := by
        have h1 : P_w (L_s e₃ - ν • e₃) = L (P_w e₃) - ν • P_w e₃ := by
          have hcomm_e3 : P_w (L_s e₃) = L (P_w e₃) :=
            (congrArg (fun T : Three →L[ℝ] E => T e₃) hcomm).symm
          rw [map_sub, map_smul, hcomm_e3]
        rw [h1, hq'c, map_add, map_smul, hLD q', smul_add]
        have heq : D_w q' + c • L z - (ν • D_w q' + ν • (c • z)) =
            (1 - ν) • D_w q' + c • (L z - ν • z) := by
          rw [smul_sub, sub_smul, one_smul, smul_comm ν c z]; abel
        rw [heq]
        obtain ⟨u1, hu1⟩ := hLz_mem
        exact ⟨(1 - ν) • q' + c • u1, by rw [map_add, map_smul, map_smul, hu1]⟩
      obtain ⟨u, hu⟩ := (hrange_eq _).mp hP_w
      have hLs_eq : L_s e₃ - ν • e₃ = D_s u := hPinj hu
      have hv_eq_s : v (μ, p) - (ν - 1) • e₃ = D_s u := by
        rw [hv_eq μ hμ p hp]
        rw [show L_s e₃ - e₃ - (ν - 1) • e₃ = L_s e₃ - ν • e₃ by rw [sub_smul, one_smul]; abel]
        exact hLs_eq
      have := congrArg (fun t : Three => t.2.2 - Dh (t.1, t.2.1)) hv_eq_s
      have hL : (v (μ, p) - (ν - 1) • e₃).2.2 -
          Dh ((v (μ, p) - (ν - 1) • e₃).1, (v (μ, p) - (ν - 1) • e₃).2.1) =
          (v (μ, p)).2.2 - Dh ((v (μ, p)).1, (v (μ, p)).2.1) - (ν - 1) := by
        simp only [e₃, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          mul_zero, mul_one, sub_zero]
        ring
      have hR : (D_s u).2.2 - Dh ((D_s u).1, (D_s u).2.1) = 0 := by simp [hDs_val]
      rw [hL, hR] at this
      exact sub_eq_zero.mp this
    exact ⟨hwr, hqeq, hqs_box, ht_box, hν_cd, hsp_s.2.1, hemb_s, hst_s, hsp_s, hrg_s, hv_eq μ hμ p hp, hdt_v⟩
  · -- `dx_ext (μ₀, 0) (v_p (μ₀, 0)) ≠ 0`
    obtain ⟨_, hν0, _, p_f, z_f, hzf_eq, hdx_ne⟩ := hsf
    have hsp0 := (hsurf μ₀ (Metric.mem_ball_self hr_μ) 0 (Metric.mem_ball_self hr_w)).2.2.2.2.1
    have hsp0_ex := hsp0.2.2.2.2.2.1
    obtain ⟨_, _, hLD0, hpc0, hhyp0, ⟨_, _, _, hproj_iff0⟩, _⟩ := hsp0
    set D₀ := fderiv ℝ (d.surface μ₀) 0
    set L₀ := lin d μ₀ 0
    set proj₀ := d.proj μ₀ 0
    set P₀ := fderiv ℝ (embed₀ μ₀ 0) 0
    set L_s0 := fderiv ℝ (step₀ μ₀ 0) 0
    have hPinj0 : Function.Injective P₀ := (hemb μ₀ (Metric.mem_ball_self hr_μ) 0 ⟨neg_lt_zero.mpr hε_ext, hε_ext⟩).2 0
    have hrg0 : Set.range P₀ = Set.range proj₀ := by
      have h := (hsurf μ₀ (Metric.mem_ball_self hr_μ) 0 (Metric.mem_ball_self hr_w)).2.2.2.2.2
      rwa [hqsurf_0] at h
    have hzf_proj : proj₀ z_f = z_f := by
      have hker : proj₀ (z_f - proj₀ z_f) = 0 := by rw [map_sub, (hpc0 z_f).1, sub_self]
      have hfix : L₀ (z_f - proj₀ z_f) = z_f - proj₀ z_f := by
        have hpDp : proj₀ (D₀ p_f) = D₀ p_f := by
          obtain ⟨z0, _, _, hp0⟩ := hsp0_ex
          exact (hp0 (D₀ p_f)).mpr ⟨p_f, 0, by simp⟩
        have hsub0 : (L₀ - ContinuousLinearMap.id ℝ E) (z_f - proj₀ z_f) = 0 := by
          change L₀ (z_f - proj₀ z_f) - (z_f - proj₀ z_f) = 0
          calc L₀ (z_f - proj₀ z_f) - (z_f - proj₀ z_f)
              = (L₀ z_f - z_f) - (L₀ (proj₀ z_f) - proj₀ z_f) := by rw [map_sub]; abel
            _ = (L₀ z_f - z_f) - proj₀ (L₀ z_f - z_f) := by rw [map_sub, (hpc0 z_f).2]
            _ = D₀ p_f - proj₀ (D₀ p_f) := by rw [hzf_eq]
            _ = 0 := by rw [hpDp, sub_self]
        exact sub_eq_zero.mp hsub0
      have h := (hhyp0 1 0 (z_f - proj₀ z_f) 0 (by norm_num) hker (map_zero _)
        (by simpa using hfix) (by simp)).1
      exact (sub_eq_zero.mp h).symm
    obtain ⟨q_f, hqf⟩ := (show z_f ∈ Set.range P₀ by rw [hrg0]; exact ⟨z_f, hzf_proj⟩)
    -- At `(μ₀, 0)`, `P₀ (u.1, u.2, 0) = D₀ u` and `L₀ ∘ P₀ = P₀ ∘ L_s0`
    have hopen_dp : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_p) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hopen_dp1 : IsOpen (Metric.ball μ₀ δ_μ₁ ×ˢ Metric.ball (0 : Plane) δ_p₁) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hP0_tan : ∀ u : Plane, P₀ (u.1, u.2, 0) = D₀ u := by
      have hev_s : (embed₀ μ₀ 0 ∘ fun p' : Plane => (p'.1, p'.2, h_S (μ₀, p'))) =ᶠ[𝓝 0]
          (d.surface μ₀ ∘ fun p' : Plane => w_of (μ₀, p')) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδp') fun p' hp' => by
          have hp0 : p' ∈ Metric.ball (0 : Plane) δ_p :=
            Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp'
          have hμ0 : μ₀ ∈ Metric.ball μ₀ δ_μ := Metric.mem_ball_self hδμ
          have hμr : μ₀ ∈ Metric.ball μ₀ r_μ := Metric.mem_ball_self hr_μ
          have hwr : w_of (μ₀, p') ∈ Metric.ball (0 : Plane) r_w :=
            Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) (hw_in_w2 μ₀ hμ0 p' hp0)
          dsimp only [Function.comp_apply]
          rw [← hqs_eq_s μ₀ hμ0 p' hp0]
          exact (hsurf μ₀ hμr (w_of (μ₀, p')) hwr).2.2.1
      have hcd_hS0 := hhS_cd.contDiffAt (x := (μ₀, 0)) (hopen_dp.mem_nhds
        ⟨Metric.mem_ball_self hδμ, (Metric.mem_ball_self hδp : (0 : Plane) ∈ Metric.ball 0 δ_p)⟩)
      have hs_d : HasFDerivAt (fun p' : Plane => (p'.1, p'.2, h_S (μ₀, p')))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Plane →L[ℝ] ℝ))) 0 := by
        have hDh : HasFDerivAt (fun p' : Plane => h_S (μ₀, p')) (0 : Plane →L[ℝ] ℝ) 0 := by
          rw [← hhS_d0]
          have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
            hasFDerivAt_id (0 : Plane)
          exact ((hcd_hS0.differentiableAt (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt.comp 0
            ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid)).differentiableAt.hasFDerivAt
        exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk hDh)
      have he_d : HasFDerivAt (embed₀ μ₀ 0) P₀ 0 := by
        have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) (0 : Three) :=
          hasFDerivAt_id (0 : Three)
        have harg := (hasFDerivAt_const μ₀ (0 : Three)).prodMk ((hasFDerivAt_const (0 : ℝ) (0 : Three)).prodMk hid)
        exact ((hembed_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (μ₀, 0, 0)).hasFDerivAt.comp
          (0 : Three) harg).differentiableAt.hasFDerivAt
      have hD_d : HasFDerivAt (d.surface μ₀) D₀ 0 := by
        have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
          hasFDerivAt_id (0 : Plane)
        exact ((hlayer.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp (0 : Plane)
          ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid)).differentiableAt.hasFDerivAt
      have hw_d : HasFDerivAt (fun p' : Plane => w_of (μ₀, p')) (ContinuousLinearMap.id ℝ Plane) 0 := by
        rw [← hw_d0]
        have hcd := hw_cd.contDiffAt (x := (μ₀, 0)) (hopen_dp1.mem_nhds
          ⟨Metric.mem_ball_self hδμ₁, (Metric.mem_ball_self hδp₁ : (0 : Plane) ∈ Metric.ball 0 δ_p₁)⟩)
        have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
          hasFDerivAt_id (0 : Plane)
        exact ((hcd.differentiableAt (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt.comp (0 : Plane)
          ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid)).differentiableAt.hasFDerivAt
      have heq_f := (show HasFDerivAt (embed₀ μ₀ 0) P₀ (0, 0, h_S (μ₀, 0)) by rwa [hhS_0]).comp 0 hs_d
      have hcomp_R := (show HasFDerivAt (d.surface μ₀) D₀ (w_of (μ₀, 0)) by rwa [hw_0]).comp 0 hw_d
      have hclm := heq_f.fderiv.symm.trans (hev_s.fderiv_eq.trans hcomp_R.fderiv)
      intro u
      exact congrArg (fun T : Plane →L[ℝ] E => T u) hclm
    have hcomm0 : L₀.comp P₀ = P₀.comp L_s0 := by
      have hP0_s : ContDiffAt ℝ ∞ (d.tube μ₀ 0).P (d.surface μ₀ 0) :=
        (hball_q (show dist (μ₀, (0 : Plane)) (μ₀, (0 : Plane)) < r_q by simpa using hr_q)).2.2.2.1
      have h0_box : (0 : Three) ∈ Metric.ball (0 : Three) r_box := Metric.mem_ball_self hr_box
      have hev : ((d.tube μ₀ 0).P ∘ embed₀ μ₀ 0) =ᶠ[𝓝 0] (embed₀ μ₀ 0 ∘ step₀ μ₀ 0) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0_box) fun q hq =>
          ((hinv μ₀ (Metric.mem_ball_self hr_μ) 0 ⟨le_rfl, hε_ext⟩).2 q hq).2.1
      have hst_d : HasFDerivAt (step₀ μ₀ 0) L_s0 0 := by
        have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) (0 : Three) :=
          hasFDerivAt_id (0 : Three)
        have harg := (hasFDerivAt_const μ₀ (0 : Three)).prodMk ((hasFDerivAt_const (0 : ℝ) (0 : Three)).prodMk hid)
        exact ((hstep_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (μ₀, 0, 0)).hasFDerivAt.comp
          (0 : Three) harg).differentiableAt.hasFDerivAt
      have he_d : HasFDerivAt (embed₀ μ₀ 0) P₀ 0 := by
        have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) (0 : Three) :=
          hasFDerivAt_id (0 : Three)
        have harg := (hasFDerivAt_const μ₀ (0 : Three)).prodMk ((hasFDerivAt_const (0 : ℝ) (0 : Three)).prodMk hid)
        exact ((hembed_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (μ₀, 0, 0)).hasFDerivAt.comp
          (0 : Three) harg).differentiableAt.hasFDerivAt
      have hst_0 : step₀ μ₀ 0 0 = 0 := by
        have h := (hsurf μ₀ (Metric.mem_ball_self hr_μ) 0 (Metric.mem_ball_self hr_w)).2.2.2.1
        rwa [hqsurf_0] at h
      have he_0 : embed₀ μ₀ 0 0 = d.surface μ₀ 0 := by
        have h := (hsurf μ₀ (Metric.mem_ball_self hr_μ) 0 (Metric.mem_ball_self hr_w)).2.2.1
        rwa [hqsurf_0] at h
      have hL_d : HasFDerivAt (d.tube μ₀ 0).P L₀ (embed₀ μ₀ 0 0) := by
        rw [he_0]; exact (hP0_s.differentiableAt (by simp)).hasFDerivAt
      have he_d' : HasFDerivAt (embed₀ μ₀ 0) P₀ (step₀ μ₀ 0 0) := by rwa [hst_0]
      exact (hL_d.comp 0 he_d).fderiv.symm.trans (hev.fderiv_eq.trans (he_d'.comp 0 hst_d).fderiv)
    have hLs0_tan : ∀ u : Plane, L_s0 (u.1, u.2, 0) = (u.1, u.2, 0) := fun u =>
      hPinj0 (by
        have h1 : P₀ (L_s0 (u.1, u.2, 0)) = L₀ (P₀ (u.1, u.2, 0)) :=
          (congrArg (fun T : Three →L[ℝ] E => T (u.1, u.2, 0)) hcomm0).symm
        rw [h1, hP0_tan u, hLD0 u])
    have hv0_eq : v (μ₀, 0) = L_s0 (0, 0, 1) - (0, 0, 1) := by
      have h := hv_eq μ₀ (Metric.mem_ball_self hδμ') 0 (Metric.mem_ball_self hδp')
      rwa [hhS_0] at h
    have hpf_eq : (p_f.1, p_f.2, (0 : ℝ)) = q_f.2.2 • v (μ₀, 0) := by
      apply hPinj0
      have hsp_qf : q_f = (q_f.1, q_f.2.1, 0) + q_f.2.2 • (0, 0, 1) := by ext <;> simp
      have hcomm_qf : P₀ (L_s0 q_f) = L₀ (P₀ q_f) :=
        (congrArg (fun T : Three →L[ℝ] E => T q_f) hcomm0).symm
      calc P₀ (p_f.1, p_f.2, 0) = D₀ p_f := hP0_tan p_f
        _ = L₀ z_f - z_f := hzf_eq.symm
        _ = L₀ (P₀ q_f) - P₀ q_f := by rw [hqf]
        _ = P₀ (L_s0 q_f - q_f) := by rw [map_sub, hcomm_qf]
        _ = P₀ (q_f.2.2 • (L_s0 (0, 0, 1) - (0, 0, 1))) := by
            congr 1
            conv_lhs => rw [hsp_qf, map_add, map_smul, hLs0_tan (q_f.1, q_f.2.1)]
            rw [smul_sub]; abel
        _ = P₀ (q_f.2.2 • v (μ₀, 0)) := by rw [hv0_eq]
    have hdx_eq : fderiv ℝ (fun p => Real.log (d.ν μ₀ (w_of (μ₀, p)))) 0 = dx d μ₀ := by
      have hlog_d : DifferentiableAt ℝ (fun w => Real.log (d.ν μ₀ w)) 0 := by
        have hν0_pos : d.ν μ₀ 0 ≠ 0 := by rw [hν0]; exact one_ne_zero
        have hid : HasFDerivAt (fun w : Plane => w) (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
          hasFDerivAt_id (0 : Plane)
        exact ((hlayer.self_of_nhds.2.1.differentiableAt (by simp)).comp (0 : Plane)
          ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid).differentiableAt).log hν0_pos
      have hw_d : HasFDerivAt (fun p : Plane => w_of (μ₀, p)) (ContinuousLinearMap.id ℝ Plane) 0 := by
        rw [← hw_d0]
        have hcd := hw_cd.contDiffAt (x := (μ₀, 0)) (hopen_dp1.mem_nhds
          ⟨Metric.mem_ball_self hδμ₁, (Metric.mem_ball_self hδp₁ : (0 : Plane) ∈ Metric.ball 0 δ_p₁)⟩)
        have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
          hasFDerivAt_id (0 : Plane)
        exact ((hcd.differentiableAt (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt.comp (0 : Plane)
          ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid)).differentiableAt.hasFDerivAt
      have hcomp := (show HasFDerivAt (fun w => Real.log (d.ν μ₀ w)) (dx d μ₀) (w_of (μ₀, 0)) by
        rw [hw_0]; exact hlog_d.hasFDerivAt).comp 0 hw_d
      have hfd : fderiv ℝ ((fun w => Real.log (d.ν μ₀ w)) ∘ fun p => w_of (μ₀, p)) 0 = dx d μ₀ := by
        simpa [ContinuousLinearMap.comp_id] using hcomp.fderiv
      exact hfd
    rw [hdx_eq]
    intro h0
    apply hdx_ne
    have hpf_smul : p_f = q_f.2.2 • ((v (μ₀, 0)).1, (v (μ₀, 0)).2.1) :=
      Prod.ext (congrArg (fun t : Three => t.1) hpf_eq) (congrArg (fun t : Three => t.2.1) hpf_eq)
    rw [hpf_smul, map_smul, h0, smul_zero]

/-! ### 6. Stage 2: Adapted coordinates `(x, y, z)` on the centre slice -/

private lemma exists_surface_chart {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) (μ₀ : Λ) (hν0 : d.ν μ₀ 0 = 1) {r : ℕ} (hr : 6 ≤ r)
    {r_μ _ε_ext r_box _r_col r_w : ℝ} (hr_w : 0 < r_w)
    {embed₀ : Λ → ℝ → Three → E} {step₀ : Λ → ℝ → Three → Three}
    {q_surf : Λ → Plane → Three}
    (hqs_cd : ∀ μ ∈ Metric.ball μ₀ r_μ, ∀ w ∈ Metric.ball (0 : Plane) r_w,
      ContDiffAt ℝ ∞ (Function.uncurry q_surf) (μ, w))
    (hqs_0 : q_surf μ₀ 0 = 0)
    {δ_μ δ_p δ_t : ℝ} {w_of : Λ × Plane → Plane} {h_S : Λ × Plane → ℝ}
    {v : Λ × Plane → Three}
    (hδμ : 0 < δ_μ) (hδμ_le : δ_μ ≤ r_μ) (hδp : 0 < δ_p) (_hδt : 0 < δ_t)
    (hw_cd : ContDiffOn ℝ (r : ℕ) w_of (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p))
    (_hhS_cd : ContDiffOn ℝ (r : ℕ) h_S (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p))
    (hv_cd : ContDiffOn ℝ (r - 1 : ℕ) v (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p))
    (hw_0 : w_of (μ₀, 0) = 0) (_hhS_0 : h_S (μ₀, 0) = 0)
    (hw_zero : ∀ μ ∈ Metric.ball μ₀ δ_μ,
      let p0 : Plane := ((q_surf μ 0).1, (q_surf μ 0).2.1)
      p0 ∈ Metric.ball (0 : Plane) δ_p ∧ w_of (μ, p0) = 0)
    (hdata : ∀ μ ∈ Metric.ball μ₀ δ_μ, ∀ p ∈ Metric.ball (0 : Plane) δ_p,
      let s : Three := (p.1, p.2, h_S (μ, p))
      let w : Plane := w_of (μ, p)
      w ∈ Metric.ball (0 : Plane) r_w ∧
      q_surf μ w = s ∧
      s ∈ Metric.ball (0 : Three) r_box ∧
      (∀ t ∈ Ioo (-δ_t) δ_t, (p.1, p.2, h_S (μ, p) + t) ∈ Metric.ball (0 : Three) r_box) ∧
      ContDiffAt ℝ ∞ (Function.uncurry d.ν) (μ, w) ∧
      0 < d.ν μ w ∧
      embed₀ μ 0 s = d.surface μ w ∧
      step₀ μ 0 s = s ∧
      spectral d μ w ∧
      Set.range (fderiv ℝ (embed₀ μ 0) s) = Set.range (d.proj μ w) ∧
      v (μ, p) = fderiv ℝ (step₀ μ 0) s (0, 0, 1) - (0, 0, 1) ∧
      (v (μ, p)).2.2 - fderiv ℝ (fun p' => h_S (μ, p')) p ((v (μ, p)).1, (v (μ, p)).2.1) =
        d.ν μ w - 1)
    (hdx_v0 : fderiv ℝ (fun p => Real.log (d.ν μ₀ (w_of (μ₀, p)))) 0 ((v (μ₀, 0)).1, (v (μ₀, 0)).2.1) ≠ 0) :
    ∃ (δ_μ' δ_p' δ_u' : ℝ) (Θ p_of : Λ × Plane → Plane) (q_z a_x : Λ × Plane → ℝ),
      0 < δ_μ' ∧ δ_μ' ≤ δ_μ ∧ 0 < δ_p' ∧ δ_p' ≤ δ_p ∧ 0 < δ_u' ∧
      ContDiffOn ℝ (r - 1 : ℕ) Θ (Metric.ball μ₀ δ_μ' ×ˢ Metric.ball 0 δ_p') ∧
      ContDiffOn ℝ (r - 1 : ℕ) p_of (Metric.ball μ₀ δ_μ' ×ˢ Metric.ball 0 δ_u') ∧
      ContDiffOn ℝ (r - 3 : ℕ) q_z (Metric.ball μ₀ δ_μ' ×ˢ Metric.ball 0 δ_u') ∧
      ContDiffOn ℝ (r - 1 : ℕ) a_x (Metric.ball μ₀ δ_μ' ×ˢ Metric.ball 0 δ_u') ∧
      Θ (μ₀, 0) = 0 ∧ p_of (μ₀, 0) = 0 ∧ a_x (μ₀, 0) ≠ 0 ∧
      Function.Bijective (fderiv ℝ (fun p => Θ (μ₀, p)) 0) ∧
      (∀ μ ∈ Metric.ball μ₀ δ_μ', ∀ u ∈ Metric.ball (0 : Plane) δ_u',
        p_of (μ, u) ∈ Metric.ball (0 : Plane) δ_p' ∧
        Θ (μ, p_of (μ, u)) = u ∧
        a_x (μ, u) ≠ 0 ∧
        Real.log (d.ν μ (w_of (μ, p_of (μ, u)))) = u.1 ∧
        fderiv ℝ (fun p' => (Θ (μ, p')).1) (p_of (μ, u)) ((v (μ, p_of (μ, u))).1, (v (μ, p_of (μ, u))).2.1) =
          a_x (μ, u) ∧
        fderiv ℝ (fun p' => (Θ (μ, p')).2) (p_of (μ, u)) ((v (μ, p_of (μ, u))).1, (v (μ, p_of (μ, u))).2.1) =
          u.1 * q_z (μ, u)) ∧
      (∀ μ ∈ Metric.ball μ₀ δ_μ', ∀ p ∈ Metric.ball (0 : Plane) δ_p',
        Θ (μ, p) ∈ Metric.ball (0 : Plane) δ_u' → p_of (μ, Θ (μ, p)) = p) ∧
      (∀ μ ∈ Metric.ball μ₀ δ_μ', d.ν μ 0 = 1 →
        p_of (μ, 0) = ((q_surf μ 0).1, (q_surf μ 0).2.1)) := by
  -- Helper linear projection `Three → Plane` picking `(x, y)`
  let proj12 : Three →L[ℝ] Plane :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let v_p : Λ × Plane → Plane := fun q => ((v q).1, (v q).2.1)
  let x_ext : Λ × Plane → ℝ := fun q => Real.log (d.ν q.1 (w_of q))
  have hvp_cd : ContDiffOn ℝ (r - 1 : ℕ) v_p (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p) :=
    fun q hq => ((hv_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hq)).fst.prodMk
      (hv_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hq)).snd.fst).contDiffWithinAt
  have hx_cd : ContDiffOn ℝ (r : ℕ) x_ext (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p) := by
    intro q hq
    have hdat := hdata q.1 hq.1 q.2 hq.2
    have hw_at := hw_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hq)
    have hν_at := hdat.2.2.2.2.1.of_le (by simp : ((r : ℕ) : WithTop ℕ∞) ≤ ∞)
    have hcomp : ContDiffAt ℝ (r : ℕ) (fun w : Λ × Plane => d.ν w.1 (w_of w)) q :=
      hν_at.comp (g := Function.uncurry d.ν) q (contDiffAt_fst.prodMk hw_at)
    exact (hcomp.log hdat.2.2.2.2.2.1.ne').contDiffWithinAt
  have hopen_dp : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_p) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hx_at0 : ContDiffAt ℝ (r : ℕ) x_ext (μ₀, 0) :=
    hx_cd.contDiffAt (hopen_dp.mem_nhds ⟨Metric.mem_ball_self hδμ, Metric.mem_ball_self hδp⟩)
  -- `dx_v(μ, p) = D_p x_ext(μ, p) (v_p(μ, p))`
  let dx_p : Λ × Plane → (Plane →L[ℝ] ℝ) :=
    fun q => (fderiv ℝ x_ext q).comp (ContinuousLinearMap.inr ℝ Λ Plane)
  let dx_v : Λ × Plane → ℝ := fun q => dx_p q (v_p q)
  have hdxp_cd : ContDiffOn ℝ (r - 1 : ℕ) dx_p (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p) := by
    intro q hq
    have hfat := hx_cd.contDiffAt (hopen_dp.mem_nhds hq)
    have hfd : ContDiffAt ℝ (r - 1 : ℕ) (fderiv ℝ x_ext) q :=
      hfat.fderiv_right (by exact_mod_cast (by omega : r - 1 + 1 ≤ r))
    exact (((ContinuousLinearMap.compL ℝ Plane (Λ × Plane) ℝ).flip
      (ContinuousLinearMap.inr ℝ Λ Plane)).contDiff.contDiffAt.comp q hfd).contDiffWithinAt
  have hdxv_cd : ContDiffOn ℝ (r - 1 : ℕ) dx_v (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p) :=
    fun q hq => ((hdxp_cd.contDiffAt (hopen_dp.mem_nhds hq)).clm_apply
      (hvp_cd.contDiffAt (hopen_dp.mem_nhds hq))).contDiffWithinAt
  have hdxp_eq : ∀ q ∈ Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_p,
      dx_p q = fderiv ℝ (fun p' => x_ext (q.1, p')) q.2 := fun q hq => by
    have hd := ((hx_cd.contDiffAt (hopen_dp.mem_nhds hq)).differentiableAt
      (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt
    have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) q.2 := hasFDerivAt_id q.2
    exact (hd.comp q.2 ((hasFDerivAt_const q.1 q.2).prodMk hid)).fderiv.symm
  -- Build linear functional `ℓ : Plane →L[ℝ] ℝ` with `ℓ v₀ = 0` and `ℓ u₀ = 1`
  let v₀ : Plane := v_p (μ₀, 0)
  let lam₀ : Plane →L[ℝ] ℝ := fderiv ℝ (fun p => x_ext (μ₀, p)) 0
  let c₀ : ℝ := lam₀ v₀
  have hc₀_ne : c₀ ≠ 0 := hdx_v0
  have hdxv_0 : dx_v (μ₀, 0) = c₀ := by
    change dx_p (μ₀, 0) v₀ = lam₀ v₀
    rw [hdxp_eq (μ₀, 0) ⟨Metric.mem_ball_self hδμ, Metric.mem_ball_self hδp⟩]
  let u₀ : Plane := (-lam₀ (0, 1), lam₀ (1, 0))
  have hlam_u₀ : lam₀ u₀ = 0 := by
    have hsp : u₀ = (-lam₀ (0, 1)) • ((1 : ℝ), (0 : ℝ)) + (lam₀ (1, 0)) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [u₀]
    rw [hsp, map_add, map_smul, map_smul]; simp only [smul_eq_mul]; ring
  let ℓ : Plane →L[ℝ] ℝ :=
    (v₀.1 / c₀) • ContinuousLinearMap.snd ℝ ℝ ℝ - (v₀.2 / c₀) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hℓ_v₀ : ℓ v₀ = 0 := by
    change (v₀.1 / c₀) * v₀.2 - (v₀.2 / c₀) * v₀.1 = 0; ring
  have hℓ_u₀ : ℓ u₀ = 1 := by
    have hlam_v₀ : v₀.1 * lam₀ (1, 0) + v₀.2 * lam₀ (0, 1) = c₀ := by
      have hsp : v₀ = v₀.1 • ((1 : ℝ), (0 : ℝ)) + v₀.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have h := congrArg lam₀ hsp
      rw [map_add, map_smul, map_smul] at h
      simp only [smul_eq_mul] at h
      exact h.symm
    change (v₀.1 / c₀) * lam₀ (1, 0) - (v₀.2 / c₀) * (-lam₀ (0, 1)) = 1
    rw [show (v₀.1 / c₀) * lam₀ (1, 0) - (v₀.2 / c₀) * (-lam₀ (0, 1)) =
      (v₀.1 * lam₀ (1, 0) + v₀.2 * lam₀ (0, 1)) / c₀ by ring, hlam_v₀, div_self hc₀_ne]
  -- Centring offset `p₀_μ(μ) = proj12 (q_surf μ 0)` so `χ μ 0 = 0` when `d.ν μ 0 = 1`
  let p₀_μ : Λ → Plane := fun μ => proj12 (q_surf μ 0)
  have hp₀_0 : p₀_μ μ₀ = 0 := by simp [p₀_μ, hqs_0, proj12]
  have hdxv_c : ContinuousAt dx_v (μ₀, 0) :=
    (hdxv_cd.contDiffAt (hopen_dp.mem_nhds ⟨Metric.mem_ball_self hδμ, Metric.mem_ball_self hδp⟩)).continuousAt
  obtain ⟨r_dx, hr_dx, hball_dx⟩ := Metric.eventually_nhds_iff.mp
    (hdxv_c.eventually (by
      have hne : {x : ℝ | x ≠ 0} ∈ 𝓝 c₀ := isOpen_ne.mem_nhds hc₀_ne
      rwa [← hdxv_0] at hne))
  -- Define `z_s(μ, p)` and `Θ(μ, p) = (x_ext(μ, p), z_s(μ, p))`
  let z_s : Λ × Plane → ℝ := fun q => ℓ (q.2 - p₀_μ q.1) - x_ext q * (ℓ (v_p q) / dx_v q)
  let Θ : Λ × Plane → Plane := fun q => (x_ext q, z_s q)
  set δ_μ1 : ℝ := min δ_μ (r_dx / 2)
  set δ_p1 : ℝ := min δ_p (r_dx / 2)
  have hδμ1 : 0 < δ_μ1 := lt_min hδμ (half_pos hr_dx)
  have hδp1 : 0 < δ_p1 := lt_min hδp (half_pos hr_dx)
  have hdxv_ne : ∀ q ∈ Metric.ball μ₀ δ_μ1 ×ˢ Metric.ball (0 : Plane) δ_p1, dx_v q ≠ 0 := fun q hq =>
    hball_dx (by
      rw [Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hq.1).trans_le (min_le_right _ _) |>.trans (half_lt_self hr_dx))
        ((Metric.mem_ball.mp hq.2).trans_le (min_le_right _ _) |>.trans (half_lt_self hr_dx)))
  have hp₀_cd : ∀ μ ∈ Metric.ball μ₀ δ_μ1, ContDiffAt ℝ ∞ p₀_μ μ := fun μ hμ =>
    proj12.contDiff.contDiffAt.comp μ
      ((hqs_cd μ (Metric.ball_subset_ball ((min_le_left _ _).trans hδμ_le) hμ) 0 (Metric.mem_ball_self hr_w)).comp μ
        (contDiffAt_id.prodMk contDiffAt_const))
  have hzs_cd : ContDiffOn ℝ (r - 1 : ℕ) z_s (Metric.ball μ₀ δ_μ1 ×ˢ Metric.ball 0 δ_p1) := by
    intro q hq
    have hq_dp : q ∈ Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_p :=
      ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1, Metric.ball_subset_ball (min_le_left _ _) hq.2⟩
    have hx_at := (hx_cd.contDiffAt (hopen_dp.mem_nhds hq_dp)).of_le
      (by exact_mod_cast (by omega : r - 1 ≤ r) : ((r - 1 : ℕ) : WithTop ℕ∞) ≤ ((r : ℕ) : WithTop ℕ∞))
    have hvp_at := hvp_cd.contDiffAt (hopen_dp.mem_nhds hq_dp)
    have hdxv_at := hdxv_cd.contDiffAt (hopen_dp.mem_nhds hq_dp)
    have hp₀_at := ((hp₀_cd q.1 hq.1).of_le (by simp : ((r - 1 : ℕ) : WithTop ℕ∞) ≤ ∞)).comp q contDiffAt_fst
    exact ((ℓ.contDiff.contDiffAt.comp q (contDiffAt_snd.sub hp₀_at)).sub
      (hx_at.mul ((ℓ.contDiff.contDiffAt.comp q hvp_at).div hdxv_at (hdxv_ne q hq)))).contDiffWithinAt
  have hΘ_cd : ContDiffOn ℝ (r - 1 : ℕ) Θ (Metric.ball μ₀ δ_μ1 ×ˢ Metric.ball 0 δ_p1) :=
    fun q hq => (((hx_cd.contDiffAt (hopen_dp.mem_nhds
      ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1,
       Metric.ball_subset_ball (min_le_left _ _) hq.2⟩)).of_le
        (by exact_mod_cast (by omega : r - 1 ≤ r) : ((r - 1 : ℕ) : WithTop ℕ∞) ≤ ((r : ℕ) : WithTop ℕ∞))).prodMk
      (hzs_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hq))).contDiffWithinAt
  have hΘ_0 : Θ (μ₀, 0) = 0 := by
    have hx0 : x_ext (μ₀, 0) = 0 := by
      change Real.log (d.ν μ₀ (w_of (μ₀, 0))) = 0
      rw [hw_0, hν0, Real.log_one]
    refine Prod.ext hx0 ?_
    change ℓ (0 - p₀_μ μ₀) - x_ext (μ₀, 0) * (ℓ (v_p (μ₀, 0)) / dx_v (μ₀, 0)) = 0
    rw [hp₀_0, sub_self, map_zero, hx0, zero_mul, sub_zero]
  -- Derivative of `Θ (μ₀, ·)` at `0` equals `(lam₀, ℓ)`, which is bijective
  have hΘ_d0 : fderiv ℝ (fun p => Θ (μ₀, p)) 0 = lam₀.prod ℓ := by
    have hopen1 : IsOpen (Metric.ball μ₀ δ_μ1 ×ˢ Metric.ball (0 : Plane) δ_p1) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hmem0 : (μ₀, (0 : Plane)) ∈ Metric.ball μ₀ δ_μ1 ×ˢ Metric.ball (0 : Plane) δ_p1 :=
      ⟨Metric.mem_ball_self hδμ1, Metric.mem_ball_self hδp1⟩
    have hmem_dp : (μ₀, (0 : Plane)) ∈ Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_p :=
      ⟨Metric.mem_ball_self hδμ, Metric.mem_ball_self hδp⟩
    have hx_d : HasFDerivAt (fun p => x_ext (μ₀, p)) lam₀ 0 := by
      have hid : HasFDerivAt (fun p : Plane => p) (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
        hasFDerivAt_id (0 : Plane)
      exact ((hx_cd.contDiffAt (hopen_dp.mem_nhds hmem_dp)).differentiableAt
        (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt.comp 0
        ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid) |>.differentiableAt.hasFDerivAt
    have hq_d : HasFDerivAt (fun p => ℓ (v_p (μ₀, p)) / dx_v (μ₀, p))
        ((1 / dx_v (μ₀, 0)) • (ℓ.comp (fderiv ℝ (fun p => v_p (μ₀, p)) 0)) -
         (ℓ (v_p (μ₀, 0)) / (dx_v (μ₀, 0)) ^ 2) • fderiv ℝ (fun p => dx_v (μ₀, p)) 0) 0 := by
      have hvp_d : DifferentiableAt ℝ (fun p => v_p (μ₀, p)) 0 := by
        have hid : HasFDerivAt (fun p : Plane => p) (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
          hasFDerivAt_id (0 : Plane)
        exact ((hvp_cd.contDiffAt (hopen_dp.mem_nhds hmem_dp)).differentiableAt
          (by exact_mod_cast (by omega : r - 1 ≠ 0))).hasFDerivAt.comp 0
          ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid) |>.differentiableAt
      have hdxv_d : DifferentiableAt ℝ (fun p => dx_v (μ₀, p)) 0 := by
        have hid : HasFDerivAt (fun p : Plane => p) (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
          hasFDerivAt_id (0 : Plane)
        exact ((hdxv_cd.contDiffAt (hopen_dp.mem_nhds hmem_dp)).differentiableAt
          (by exact_mod_cast (by omega : r - 1 ≠ 0))).hasFDerivAt.comp 0
          ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid) |>.differentiableAt
      exact hasFDerivAt_div_real (ℓ.hasFDerivAt.comp 0 hvp_d.hasFDerivAt)
        hdxv_d.hasFDerivAt (by rw [hdxv_0]; exact hc₀_ne)
    have hx0 : x_ext (μ₀, 0) = 0 := congrArg Prod.fst hΘ_0
    have hzs_d : HasFDerivAt (fun p => z_s (μ₀, p)) ℓ 0 := by
      have h1 : HasFDerivAt (fun p => ℓ (p - p₀_μ μ₀)) ℓ 0 :=
        (ℓ.hasFDerivAt.comp 0 ((hasFDerivAt_id (0 : Plane)).sub (hasFDerivAt_const (p₀_μ μ₀) 0))).congr_fderiv
          (ContinuousLinearMap.ext fun v => by simp)
      have h2 := hx_d.mul hq_d
      refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
      change ℓ p - (x_ext (μ₀, 0) * _ + (ℓ (v_p (μ₀, 0)) / dx_v (μ₀, 0)) * lam₀ p) = ℓ p
      rw [hx0, zero_mul, zero_add, hℓ_v₀, zero_div, zero_mul, sub_zero]
    exact (hx_d.prodMk hzs_d).fderiv
  have hΘ_bij0 : Function.Bijective (fderiv ℝ (fun p => Θ (μ₀, p)) 0) := by
    rw [hΘ_d0]
    have hsurj : Function.Surjective (lam₀.prod ℓ) := fun ⟨a, b⟩ => by
      refine ⟨(a / c₀) • v₀ + b • u₀, Prod.ext ?_ ?_⟩
      · change lam₀ ((a / c₀) • v₀ + b • u₀) = a
        rw [map_add, map_smul, map_smul, hlam_u₀, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
        exact div_mul_cancel₀ a hc₀_ne
      · change ℓ ((a / c₀) • v₀ + b • u₀) = b
        rw [map_add, map_smul, map_smul, hℓ_v₀, hℓ_u₀, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one]
    exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  -- Invert `Θ` parametrically via `parametric_localInverse`
  have hΘ_at0 : ContDiffAt ℝ (r - 1 : ℕ) Θ (μ₀, 0) :=
    hΘ_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hδμ1, Metric.mem_ball_self hδp1⟩)
  obtain ⟨p_of, δ_μ2, δ_p2, δ_u2, hδμ2, hδp2, hδu2, hp_cd, hp_0, hp_right, hp_left⟩ :=
    parametric_localInverse (m := r - 1) (by omega) hΘ_at0 hΘ_bij0
  rw [hΘ_0] at hp_cd hp_0 hp_right hp_left
  set δ_μ3 : ℝ := min δ_μ1 δ_μ2
  set δ_p3 : ℝ := min δ_p1 δ_p2
  have hδμ3 : 0 < δ_μ3 := lt_min hδμ1 hδμ2
  have hδp3 : 0 < δ_p3 := lt_min hδp1 hδp2
  -- Shrink `δ_μ3, δ_u2` so `p_of (μ, u) ∈ ball 0 δ_p3` and `p₀_μ μ ∈ ball 0 δ_p3`
  have hp_cont : ContinuousAt p_of (μ₀, 0) :=
    (hp_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hδμ2, Metric.mem_ball_self hδu2⟩)).continuousAt
  obtain ⟨r_p3, hr_p3, hball_p3⟩ := Metric.eventually_nhds_iff.mp
    (hp_cont.eventually (by
      have hb : Metric.ball (p_of (μ₀, 0)) δ_p3 ∈ 𝓝 (p_of (μ₀, 0)) := Metric.ball_mem_nhds _ hδp3
      exact hb))
  have hp₀_cont : ContinuousAt p₀_μ μ₀ := (hp₀_cd μ₀ (Metric.mem_ball_self hδμ1)).continuousAt
  obtain ⟨r_p0, hr_p0, hball_p0⟩ := Metric.eventually_nhds_iff.mp
    (hp₀_cont.eventually (by
      have hb : Metric.ball (p₀_μ μ₀) δ_p3 ∈ 𝓝 (p₀_μ μ₀) := Metric.ball_mem_nhds _ hδp3
      exact hb))
  set δ_μ' : ℝ := min δ_μ3 (min (r_p3 / 2) r_p0)
  set δ_u' : ℝ := min δ_u2 (r_p3 / 2)
  have hδμ' : 0 < δ_μ' := lt_min hδμ3 (lt_min (half_pos hr_p3) hr_p0)
  have hδu' : 0 < δ_u' := lt_min hδu2 (half_pos hr_p3)
  have hp_in_p3 : ∀ μ ∈ Metric.ball μ₀ δ_μ', ∀ u ∈ Metric.ball (0 : Plane) δ_u',
      p_of (μ, u) ∈ Metric.ball (0 : Plane) δ_p3 := fun μ hμ u hu => by
    have hlt : dist (μ, u) (μ₀, (0 : Plane)) < r_p3 := by
      rw [Prod.dist_eq]
      exact max_lt
        (((Metric.mem_ball.mp hμ).trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans (half_lt_self hr_p3))
        (((Metric.mem_ball.mp hu).trans_le (min_le_right _ _)).trans (half_lt_self hr_p3))
    have h := Metric.mem_ball.mp (hball_p3 hlt)
    rwa [hp_0] at h
  -- Define `a_x(μ, u) = dx_v(μ, p_of(μ, u))` (`C^{r-1}`) and `dz_v(μ, u) = D_p z_s(μ, p_of(μ, u))(v_p)` (`C^{r-2}`)
  let a_x : Λ × Plane → ℝ := fun q => dx_v (q.1, p_of q)
  have hax_cd : ContDiffOn ℝ (r - 1 : ℕ) a_x (Metric.ball μ₀ δ_μ' ×ˢ Metric.ball 0 δ_u') := fun q hq => by
    have hμ1 : q.1 ∈ Metric.ball μ₀ δ_μ :=
      Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)) hq.1
    have hp1 : p_of q ∈ Metric.ball (0 : Plane) δ_p :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) (hp_in_p3 q.1 hq.1 q.2 hq.2)
    have hdx_at : ContDiffAt ℝ (r - 1 : ℕ) dx_v (q.1, p_of q) :=
      hdxv_cd.contDiffAt (hopen_dp.mem_nhds ⟨hμ1, hp1⟩)
    have hopen_du2 : IsOpen (Metric.ball μ₀ δ_μ2 ×ˢ Metric.ball (0 : Plane) δ_u2) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hp_at := hp_cd.contDiffAt (hopen_du2.mem_nhds
      ⟨Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hq.1,
       Metric.ball_subset_ball (min_le_left _ _) hq.2⟩)
    exact (hdx_at.comp q (contDiffAt_fst.prodMk hp_at)).contDiffWithinAt
  let dz_p : Λ × Plane → (Plane →L[ℝ] ℝ) :=
    fun q => (fderiv ℝ z_s q).comp (ContinuousLinearMap.inr ℝ Λ Plane)
  let dz_v : Λ × Plane → ℝ := fun q => dz_p (q.1, p_of q) (v_p (q.1, p_of q))
  have hdzv_cd : ContDiffOn ℝ (r - 2 : ℕ) dz_v (Metric.ball μ₀ δ_μ' ×ˢ Metric.ball 0 δ_u') := fun q hq => by
    have hμ1 : q.1 ∈ Metric.ball μ₀ δ_μ1 :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq.1
    have hp1 : p_of q ∈ Metric.ball (0 : Plane) δ_p1 :=
      Metric.ball_subset_ball (min_le_left _ _) (hp_in_p3 q.1 hq.1 q.2 hq.2)
    have hμ0 : q.1 ∈ Metric.ball μ₀ δ_μ := Metric.ball_subset_ball (min_le_left _ _) hμ1
    have hp0 : p_of q ∈ Metric.ball (0 : Plane) δ_p := Metric.ball_subset_ball (min_le_left _ _) hp1
    have hopen1 : IsOpen (Metric.ball μ₀ δ_μ1 ×ˢ Metric.ball (0 : Plane) δ_p1) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hopen_du2 : IsOpen (Metric.ball μ₀ δ_μ2 ×ˢ Metric.ball (0 : Plane) δ_u2) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hzs_at : ContDiffAt ℝ (r - 1 : ℕ) z_s (q.1, p_of q) :=
      hzs_cd.contDiffAt (hopen1.mem_nhds ⟨hμ1, hp1⟩)
    have hfd_zs : ContDiffAt ℝ (r - 2 : ℕ) (fderiv ℝ z_s) (q.1, p_of q) :=
      hzs_at.fderiv_right (m := ((r - 2 : ℕ) : WithTop ℕ∞))
        (by exact_mod_cast (by omega : r - 2 + 1 ≤ r - 1))
    have hdzp_at : ContDiffAt ℝ (r - 2 : ℕ) dz_p (q.1, p_of q) :=
      ((ContinuousLinearMap.compL ℝ Plane (Λ × Plane) ℝ).flip (ContinuousLinearMap.inr ℝ Λ Plane)).contDiff.contDiffAt.comp
        (q.1, p_of q) hfd_zs
    have hvp_at : ContDiffAt ℝ (r - 2 : ℕ) v_p (q.1, p_of q) :=
      (hvp_cd.contDiffAt (x := (q.1, p_of q)) (hopen_dp.mem_nhds ⟨hμ0, hp0⟩)).of_le
        (by exact_mod_cast (by omega : r - 2 ≤ r - 1) :
          ((r - 2 : ℕ) : WithTop ℕ∞) ≤ ((r - 1 : ℕ) : WithTop ℕ∞))
    have hp_at : ContDiffAt ℝ (r - 2 : ℕ) p_of q :=
      (hp_cd.contDiffAt (hopen_du2.mem_nhds
        ⟨Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hq.1,
         Metric.ball_subset_ball (min_le_left _ _) hq.2⟩)).of_le
        (by exact_mod_cast (by omega : r - 2 ≤ r - 1) :
          ((r - 2 : ℕ) : WithTop ℕ∞) ≤ ((r - 1 : ℕ) : WithTop ℕ∞))
    exact ((hdzp_at.comp q (contDiffAt_fst.prodMk hp_at)).clm_apply
      (hvp_at.comp q (contDiffAt_fst.prodMk hp_at))).contDiffWithinAt
  have hdzp_eq : ∀ q ∈ Metric.ball μ₀ δ_μ1 ×ˢ Metric.ball (0 : Plane) δ_p1,
      dz_p q = fderiv ℝ (fun p' => z_s (q.1, p')) q.2 := fun q hq => by
    have hd := ((hzs_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hq)).differentiableAt
      (by exact_mod_cast (by omega : r - 1 ≠ 0))).hasFDerivAt
    have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) q.2 := hasFDerivAt_id q.2
    exact (hd.comp q.2 ((hasFDerivAt_const q.1 q.2).prodMk hid)).fderiv.symm
  -- `dz_v (μ, (0, z₀)) = 0` because `x_ext (μ, p_of (μ, (0, z₀))) = 0`
  have hdzv_zero : ∀ μ ∈ Metric.ball μ₀ δ_μ', ∀ z₀ : ℝ, |z₀| < δ_u' →
      dz_v (μ, (0, z₀)) = 0 := fun μ hμ z₀ hz₀ => by
    have hu_mem : ((0 : ℝ), z₀) ∈ Metric.ball (0 : Plane) δ_u' := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      exact max_lt (by simpa using hδu') (by rwa [Real.norm_eq_abs])
    set p := p_of (μ, (0, z₀))
    have hp3 := hp_in_p3 μ hμ (0, z₀) hu_mem
    have hμ1 : μ ∈ Metric.ball μ₀ δ_μ1 := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hμ
    have hp1 : p ∈ Metric.ball (0 : Plane) δ_p1 := Metric.ball_subset_ball (min_le_left _ _) hp3
    have hμ0 : μ ∈ Metric.ball μ₀ δ_μ := Metric.ball_subset_ball (min_le_left _ _) hμ1
    have hp0 : p ∈ Metric.ball (0 : Plane) δ_p := Metric.ball_subset_ball (min_le_left _ _) hp1
    have hright : Θ (μ, p) = (0, z₀) :=
      (hp_right μ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hμ)
        (0, z₀) (Metric.ball_subset_ball (min_le_left _ _) hu_mem)).2
    have hx_0 : x_ext (μ, p) = 0 := congrArg Prod.fst hright
    change dz_p (μ, p) (v_p (μ, p)) = 0
    rw [hdzp_eq (μ, p) ⟨hμ1, hp1⟩]
    have hx_d : HasFDerivAt (fun p' => x_ext (μ, p')) (dx_p (μ, p)) p := by
      rw [hdxp_eq (μ, p) ⟨hμ0, hp0⟩]
      have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) p := hasFDerivAt_id p
      exact ((hx_cd.contDiffAt (hopen_dp.mem_nhds ⟨hμ0, hp0⟩)).differentiableAt
        (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt.comp p
        ((hasFDerivAt_const μ p).prodMk hid) |>.differentiableAt.hasFDerivAt
    have hvp_d : DifferentiableAt ℝ (fun p' => v_p (μ, p')) p := by
      have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) p := hasFDerivAt_id p
      exact ((hvp_cd.contDiffAt (hopen_dp.mem_nhds ⟨hμ0, hp0⟩)).differentiableAt
        (by exact_mod_cast (by omega : r - 1 ≠ 0))).hasFDerivAt.comp p
        ((hasFDerivAt_const μ p).prodMk hid) |>.differentiableAt
    have hdxv_d : DifferentiableAt ℝ (fun p' => dx_v (μ, p')) p := by
      have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) p := hasFDerivAt_id p
      exact ((hdxv_cd.contDiffAt (hopen_dp.mem_nhds ⟨hμ0, hp0⟩)).differentiableAt
        (by exact_mod_cast (by omega : r - 1 ≠ 0))).hasFDerivAt.comp p
        ((hasFDerivAt_const μ p).prodMk hid) |>.differentiableAt
    have h1 : HasFDerivAt (fun p' => ℓ (p' - p₀_μ μ)) ℓ p :=
      (ℓ.hasFDerivAt.comp p ((hasFDerivAt_id p).sub (hasFDerivAt_const (p₀_μ μ) p))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp)
    have hq_d := hasFDerivAt_div_real (ℓ.hasFDerivAt.comp p hvp_d.hasFDerivAt)
      hdxv_d.hasFDerivAt (hdxv_ne (μ, p) ⟨hμ1, hp1⟩)
    have hzs_fd : fderiv ℝ (fun p' => z_s (μ, p')) p = _ := (h1.sub (hx_d.mul hq_d)).fderiv
    change (fderiv ℝ (fun p' => z_s (μ, p')) p) (v_p (μ, p)) = 0
    rw [hzs_fd]
    change ℓ (v_p (μ, p)) - (x_ext (μ, p) * _ + (ℓ (v_p (μ, p)) / dx_v (μ, p)) * dx_p (μ, p) (v_p (μ, p))) = 0
    rw [hx_0, zero_mul, zero_add]
    change ℓ (v_p (μ, p)) - ℓ (v_p (μ, p)) / dx_v (μ, p) * dx_v (μ, p) = 0
    rw [div_mul_cancel₀ _ (hdxv_ne (μ, p) ⟨hμ1, hp1⟩), sub_self]
  -- Hadamard-divide `dz_v` by `u.1` via coordinate swap `((μ, z₀), x)`
  let dz_swap : (Λ × ℝ) × ℝ → ℝ := fun w => dz_v (w.1.1, (w.2, w.1.2))
  let q_z : Λ × Plane → ℝ := fun q => hadamardDiv dz_swap ((q.1, q.2.2), q.2.1)
  have hU_open : IsOpen (Metric.ball μ₀ δ_μ' ×ˢ Ioo (-δ_u') δ_u') :=
    Metric.isOpen_ball.prod isOpen_Ioo
  have hdz_swap_cd : ContDiffOn ℝ (r - 2 : ℕ) dz_swap
      ((Metric.ball μ₀ δ_μ' ×ˢ Ioo (-δ_u') δ_u') ×ˢ Ioo (-δ_u') δ_u') := fun w hw => by
    have hmem : (w.1.1, (w.2, w.1.2)) ∈ Metric.ball μ₀ δ_μ' ×ˢ Metric.ball (0 : Plane) δ_u' :=
      ⟨hw.1.1, by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_lt (abs_lt.mpr hw.2) (abs_lt.mpr hw.1.2)⟩
    have hat := hdzv_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem)
    exact (hat.comp w (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))).contDiffWithinAt
  have hqz_swap_cd : ContDiffOn ℝ (r - 3 : ℕ) (hadamardDiv dz_swap)
      ((Metric.ball μ₀ δ_μ' ×ˢ Ioo (-δ_u') δ_u') ×ˢ Ioo (-δ_u') δ_u') := by
    have h' : ContDiffOn ℝ ((r - 3 : ℕ) + 1 : ℕ) dz_swap
        ((Metric.ball μ₀ δ_μ' ×ˢ Ioo (-δ_u') δ_u') ×ˢ Ioo (-δ_u') δ_u') := by
      have : ((r - 3 : ℕ) + 1 : ℕ) = r - 2 := by omega
      rwa [this]
    exact hadamardDiv_contDiffOn hU_open hδu' h'
  have hqz_cd : ContDiffOn ℝ (r - 3 : ℕ) q_z (Metric.ball μ₀ δ_μ' ×ˢ Metric.ball 0 δ_u') := fun q hq => by
    have hq_norm := Metric.mem_ball.mp hq.2
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hq_norm
    have hmem : ((q.1, q.2.2), q.2.1) ∈ (Metric.ball μ₀ δ_μ' ×ˢ Ioo (-δ_u') δ_u') ×ˢ Ioo (-δ_u') δ_u' :=
      ⟨⟨hq.1, abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hq_norm)⟩,
       abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hq_norm)⟩
    have hat := hqz_swap_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds hmem)
    exact (hat.comp q ((contDiffAt_fst.prodMk contDiffAt_snd.snd).prodMk contDiffAt_snd.fst)).contDiffWithinAt
  have hqz_eq : ∀ μ ∈ Metric.ball μ₀ δ_μ', ∀ u ∈ Metric.ball (0 : Plane) δ_u',
      dz_v (μ, u) = u.1 * q_z (μ, u) := fun μ hμ u hu => by
    have hu_norm := Metric.mem_ball.mp hu
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hu_norm
    have hmem : ((μ, u.2), u.1) ∈ (Metric.ball μ₀ δ_μ' ×ˢ Ioo (-δ_u') δ_u') ×ˢ Ioo (-δ_u') δ_u' :=
      ⟨⟨hμ, abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hu_norm)⟩,
       abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hu_norm)⟩
    have h1 := hadamardDiv_mul hU_open hδu'
      (hdz_swap_cd.of_le (by exact_mod_cast (by omega : 1 ≤ r - 2)))
      (fun x hx => hdzv_zero x.1 hx.1 x.2 (abs_lt.mpr hx.2)) hmem
    simpa [dz_swap, q_z, smul_eq_mul] using h1
  refine ⟨δ_μ', δ_p3, δ_u', Θ, p_of, q_z, a_x,
    hδμ', ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _),
    hδp3, (min_le_left _ _).trans (min_le_left _ _), hδu',
    hΘ_cd.mono (Set.prod_mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
      (Metric.ball_subset_ball (min_le_left _ _))),
    hp_cd.mono (Set.prod_mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))
      (Metric.ball_subset_ball (min_le_left _ _))),
    hqz_cd, hax_cd, hΘ_0, hp_0, by change dx_v (μ₀, p_of (μ₀, 0)) ≠ 0; rw [hp_0, hdxv_0]; exact hc₀_ne,
    hΘ_bij0, ?_, ?_, ?_⟩
  · intro μ hμ u hu
    have hp3 := hp_in_p3 μ hμ u hu
    have hμ1 : μ ∈ Metric.ball μ₀ δ_μ1 := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hμ
    have hp1 : p_of (μ, u) ∈ Metric.ball (0 : Plane) δ_p1 := Metric.ball_subset_ball (min_le_left _ _) hp3
    have hμ0 : μ ∈ Metric.ball μ₀ δ_μ := Metric.ball_subset_ball (min_le_left _ _) hμ1
    have hp0 : p_of (μ, u) ∈ Metric.ball (0 : Plane) δ_p := Metric.ball_subset_ball (min_le_left _ _) hp1
    have hright := (hp_right μ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hμ)
      u (Metric.ball_subset_ball (min_le_left _ _) hu)).2
    refine ⟨hp3, hright, hdxv_ne (μ, p_of (μ, u)) ⟨hμ1, hp1⟩, congrArg Prod.fst hright, ?_, ?_⟩
    · change fderiv ℝ (fun p' => x_ext (μ, p')) (p_of (μ, u)) (v_p (μ, p_of (μ, u))) = dx_v (μ, p_of (μ, u))
      rw [← hdxp_eq (μ, p_of (μ, u)) ⟨hμ0, hp0⟩]
    · change fderiv ℝ (fun p' => z_s (μ, p')) (p_of (μ, u)) (v_p (μ, p_of (μ, u))) = u.1 * q_z (μ, u)
      rw [← hdzp_eq (μ, p_of (μ, u)) ⟨hμ1, hp1⟩]
      exact hqz_eq μ hμ u hu
  · intro μ hμ p hp hΘp
    exact hp_left μ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hμ)
      p (Metric.ball_subset_ball (min_le_right _ _) hp) (Metric.ball_subset_ball (min_le_left _ _) hΘp)
  · intro μ hμ hνμ
    have hμ0 : μ ∈ Metric.ball μ₀ δ_μ :=
      Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)) hμ
    obtain ⟨_, hw0⟩ := hw_zero μ hμ0
    have hp0_3 : p₀_μ μ ∈ Metric.ball (0 : Plane) δ_p3 := by
      have h := Metric.mem_ball.mp (hball_p0 ((Metric.mem_ball.mp hμ).trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      rwa [hp₀_0] at h
    have hΘ_p0 : Θ (μ, p₀_μ μ) = 0 := by
      have hw0' : w_of (μ, p₀_μ μ) = 0 := hw0
      have hx0 : x_ext (μ, p₀_μ μ) = 0 := by
        change Real.log (d.ν μ (w_of (μ, p₀_μ μ))) = 0
        rw [hw0', hνμ, Real.log_one]
      refine Prod.ext hx0 ?_
      change ℓ (p₀_μ μ - p₀_μ μ) - x_ext (μ, p₀_μ μ) * (ℓ (v_p (μ, p₀_μ μ)) / dx_v (μ, p₀_μ μ)) = 0
      rw [sub_self, map_zero, hx0, zero_mul, sub_zero]
    have := hp_left μ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hμ)
      (p₀_μ μ) (Metric.ball_subset_ball (min_le_right _ _) hp0_3)
      (by rw [hΘ_p0]; exact Metric.mem_ball_self hδu2)
    rwa [hΘ_p0] at this

/-! ### 7. Stage 2b: Full adapted slice diffeomorphism `Ψ` and its inverse -/

private lemma exists_slice_chart {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) (μ₀ : Λ) {r : ℕ} (hr : 6 ≤ r)
    {r_μ ε_ext r_box r_col r_w : ℝ}
    {embed₀ : Λ → ℝ → Three → E} {step₀ : Λ → ℝ → Three → Three}
    {q_surf : Λ → Plane → Three}
    (hε_ext : 0 < ε_ext) (hr_box : 0 < r_box) (hr_col : r_box < r_col)
    (hqs_cd : ∀ μ ∈ Metric.ball μ₀ r_μ, ∀ w ∈ Metric.ball (0 : Plane) r_w,
      ContDiffAt ℝ ∞ (Function.uncurry q_surf) (μ, w))
    (hembed_cd : ContDiff ℝ r (fun p : Λ × ℝ × Three => embed₀ p.1 p.2.1 p.2.2))
    (hstep_cd : ContDiff ℝ r (fun p : Λ × ℝ × Three => step₀ p.1 p.2.1 p.2.2))
    (hemb : ∀ μ ∈ Metric.ball μ₀ r_μ, ∀ ε ∈ Ioo (-ε_ext) ε_ext,
      Topology.IsEmbedding (embed₀ μ ε) ∧ ∀ q : Three, Function.Injective (fderiv ℝ (embed₀ μ ε) q))
    (hinv : ∀ μ ∈ Metric.ball μ₀ r_μ, ∀ ε ∈ Ico 0 ε_ext,
      (∀ q ∈ Metric.ball (0 : Three) r_col, embed₀ μ ε q ∈ (d.tube μ ε).region) ∧
      (∀ q ∈ Metric.ball (0 : Three) r_box,
        step₀ μ ε q ∈ Metric.ball (0 : Three) r_col ∧
        (d.tube μ ε).P (embed₀ μ ε q) = embed₀ μ ε (step₀ μ ε q) ∧
        ∃ t γ, flight (d.tube μ ε) (embed₀ μ ε q) t γ))
    {δ_μ δ_p δ_t δ_u : ℝ} {w_of Θ p_of : Λ × Plane → Plane}
    {h_S q_z a_x : Λ × Plane → ℝ} {v : Λ × Plane → Three}
    (hδμ : 0 < δ_μ) (hδμ_le : δ_μ ≤ r_μ) (hδp : 0 < δ_p) (_hδt : 0 < δ_t) (hδu : 0 < δ_u)
    (hw_cd : ContDiffOn ℝ (r : ℕ) w_of (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p))
    (hhS_cd : ContDiffOn ℝ (r : ℕ) h_S (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p))
    (hΘ_cd : ContDiffOn ℝ (r - 1 : ℕ) Θ (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_p))
    (hp_cd : ContDiffOn ℝ (r - 1 : ℕ) p_of (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_u))
    (hqz_cd : ContDiffOn ℝ (r - 3 : ℕ) q_z (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_u))
    (hax_cd : ContDiffOn ℝ (r - 1 : ℕ) a_x (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_u))
    (_hw_0 : w_of (μ₀, 0) = 0) (hhS_0 : h_S (μ₀, 0) = 0)
    (hhS_d0 : fderiv ℝ (fun p => h_S (μ₀, p)) 0 = 0)
    (hΘ_0 : Θ (μ₀, 0) = 0) (hp_0 : p_of (μ₀, 0) = 0)
    (hax_0 : a_x (μ₀, 0) ≠ 0)
    (hΘ_bij0 : Function.Bijective (fderiv ℝ (fun p => Θ (μ₀, p)) 0))
    (hw_zero : ∀ μ ∈ Metric.ball μ₀ δ_μ,
      let p0 : Plane := ((q_surf μ 0).1, (q_surf μ 0).2.1)
      p0 ∈ Metric.ball (0 : Plane) δ_p ∧ w_of (μ, p0) = 0)
    (hp_zero : ∀ μ ∈ Metric.ball μ₀ δ_μ, d.ν μ 0 = 1 →
      p_of (μ, 0) = ((q_surf μ 0).1, (q_surf μ 0).2.1))
    (hdata : ∀ μ ∈ Metric.ball μ₀ δ_μ, ∀ p ∈ Metric.ball (0 : Plane) δ_p,
      let s : Three := (p.1, p.2, h_S (μ, p))
      let w : Plane := w_of (μ, p)
      w ∈ Metric.ball (0 : Plane) r_w ∧
      q_surf μ w = s ∧
      s ∈ Metric.ball (0 : Three) r_box ∧
      (∀ t ∈ Ioo (-δ_t) δ_t, (p.1, p.2, h_S (μ, p) + t) ∈ Metric.ball (0 : Three) r_box) ∧
      ContDiffAt ℝ ∞ (Function.uncurry d.ν) (μ, w) ∧
      0 < d.ν μ w ∧
      embed₀ μ 0 s = d.surface μ w ∧
      step₀ μ 0 s = s ∧
      spectral d μ w ∧
      Set.range (fderiv ℝ (embed₀ μ 0) s) = Set.range (d.proj μ w) ∧
      v (μ, p) = fderiv ℝ (step₀ μ 0) s (0, 0, 1) - (0, 0, 1) ∧
      (v (μ, p)).2.2 - fderiv ℝ (fun p' => h_S (μ, p')) p ((v (μ, p)).1, (v (μ, p)).2.1) =
        d.ν μ w - 1)
    (hsurf_d : ∀ μ ∈ Metric.ball μ₀ δ_μ, ∀ u ∈ Metric.ball (0 : Plane) δ_u,
      p_of (μ, u) ∈ Metric.ball (0 : Plane) δ_p ∧
      Θ (μ, p_of (μ, u)) = u ∧
      a_x (μ, u) ≠ 0 ∧
      Real.log (d.ν μ (w_of (μ, p_of (μ, u)))) = u.1 ∧
      fderiv ℝ (fun p' => (Θ (μ, p')).1) (p_of (μ, u)) ((v (μ, p_of (μ, u))).1, (v (μ, p_of (μ, u))).2.1) =
        a_x (μ, u) ∧
      fderiv ℝ (fun p' => (Θ (μ, p')).2) (p_of (μ, u)) ((v (μ, p_of (μ, u))).1, (v (μ, p_of (μ, u))).2.1) =
        u.1 * q_z (μ, u))
    (_hp_left : ∀ μ ∈ Metric.ball μ₀ δ_μ, ∀ p ∈ Metric.ball (0 : Plane) δ_p,
      Θ (μ, p) ∈ Metric.ball (0 : Plane) δ_u → p_of (μ, Θ (μ, p)) = p) :
    ∃ (δ_μ' ε_ext' r_box' r_col' δ_u' : ℝ)
      (embed : Λ → ℝ → Three → E)
      (step : Λ → ℝ → Three → Three)
      (χ : Λ → Plane → Plane),
      0 < δ_μ' ∧ δ_μ' ≤ r_μ ∧ 0 < ε_ext' ∧ ε_ext' ≤ ε_ext ∧
      0 < r_box' ∧ r_box' < r_col' ∧ r_col' < δ_u' ∧
      ContDiffOn ℝ (r - 3 : ℕ) (fun p : Λ × ℝ × Three => embed p.1 p.2.1 p.2.2)
        (Metric.ball μ₀ δ_μ' ×ˢ (Ioo (-ε_ext') ε_ext' ×ˢ Metric.ball 0 r_col')) ∧
      ContDiffOn ℝ (r - 3 : ℕ) (fun p : Λ × ℝ × Three => step p.1 p.2.1 p.2.2)
        (Metric.ball μ₀ δ_μ' ×ˢ (Ioo (-ε_ext') ε_ext' ×ˢ Metric.ball 0 r_box')) ∧
      ContDiffOn ℝ (r - 1 : ℕ) (fun p : Λ × Plane => χ p.1 p.2)
        (Metric.ball μ₀ δ_μ' ×ˢ Metric.ball 0 δ_u') ∧
      (∀ μ ∈ Metric.ball μ₀ δ_μ',
        (d.ν μ 0 = 1 → χ μ 0 = 0) ∧
        (∀ ε ∈ Ico 0 ε_ext',
          exactSlice (d.tube μ ε) ⟨Metric.ball 0 r_box', Metric.ball 0 r_col', embed μ, step μ⟩ ε) ∧
        (∀ u ∈ Metric.ball (0 : Plane) δ_u',
          ContDiffAt ℝ (r - 1 : ℕ) (χ μ) u ∧
          Function.Bijective (fderiv ℝ (χ μ) u) ∧
          ContDiffAt ℝ ∞ (Function.uncurry d.ν) (μ, χ μ u) ∧
          spectral d μ (χ μ u) ∧
          embed μ 0 (layer u) = d.surface μ (χ μ u) ∧
          step μ 0 (layer u) = layer u ∧
          Real.log (d.ν μ (χ μ u)) = u.1 ∧
          Set.range (fderiv ℝ (embed μ 0) (layer u)) = Set.range (d.proj μ (χ μ u)) ∧
          fderiv ℝ (step μ 0) (layer u) (0, 1, 0) - (0, 1, 0) = (b u.1, 0, 0))) := by
  let proj12 : Three →L[ℝ] Plane :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let Ψ : Λ × Three → Three := fun q =>
    let p : Plane := proj12 q.2
    let u : Plane := Θ (q.1, p)
    let t : ℝ := q.2.2.2 - h_S (q.1, p)
    (u.1, t * (a_x (q.1, u) / b u.1) - u.1 ^ 2 / 2, u.2 - t * (q_z (q.1, u) / b u.1))
  let χ : Λ → Plane → Plane := fun μ u => w_of (μ, p_of (μ, u))
  -- Neighborhood of `(μ₀, 0)` where `Ψ` is `C^{r-3}`
  have hΘ_c0 : ContinuousAt Θ (μ₀, 0) :=
    (hΘ_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hδμ, Metric.mem_ball_self hδp⟩)).continuousAt
  obtain ⟨r_Θu, hr_Θu, hball_Θu⟩ := Metric.eventually_nhds_iff.mp
    (hΘ_c0.eventually (by
      have hb : Metric.ball (Θ (μ₀, 0)) δ_u ∈ 𝓝 (Θ (μ₀, 0)) := Metric.ball_mem_nhds _ hδu
      exact hb))
  set δ_μ1 : ℝ := min δ_μ (r_Θu / 2)
  set δ_q1 : ℝ := min (min δ_p (r_Θu / 2)) (r_box / 2)
  have hδμ1 : 0 < δ_μ1 := lt_min hδμ (half_pos hr_Θu)
  have hδq1 : 0 < δ_q1 := lt_min (lt_min hδp (half_pos hr_Θu)) (half_pos hr_box)
  have hΘ_in_u : ∀ μ ∈ Metric.ball μ₀ δ_μ1, ∀ p ∈ Metric.ball (0 : Plane) δ_q1,
      Θ (μ, p) ∈ Metric.ball (0 : Plane) δ_u := fun μ hμ p hp => by
    have hlt : dist (μ, p) (μ₀, (0 : Plane)) < r_Θu := by
      rw [Prod.dist_eq]
      exact max_lt
        (((Metric.mem_ball.mp hμ).trans_le (min_le_right _ _)).trans (half_lt_self hr_Θu))
        (((Metric.mem_ball.mp hp).trans_le ((min_le_left _ _).trans (min_le_right _ _))).trans (half_lt_self hr_Θu))
    have h := Metric.mem_ball.mp (hball_Θu hlt)
    rwa [hΘ_0] at h
  have hΨ_cd : ContDiffOn ℝ (r - 3 : ℕ) Ψ (Metric.ball μ₀ δ_μ1 ×ˢ Metric.ball 0 δ_q1) := by
    intro q hq
    have hμ0 : q.1 ∈ Metric.ball μ₀ δ_μ := Metric.ball_subset_ball (min_le_left _ _) hq.1
    have hp_n : proj12 q.2 ∈ Metric.ball (0 : Plane) δ_q1 := by
      have h := Metric.mem_ball.mp hq.2
      rw [Metric.mem_ball, dist_zero_right] at *
      exact (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))).trans_lt h
    have hp0 : proj12 q.2 ∈ Metric.ball (0 : Plane) δ_p :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp_n
    have hu0 : Θ (q.1, proj12 q.2) ∈ Metric.ball (0 : Plane) δ_u := hΘ_in_u q.1 hq.1 (proj12 q.2) hp_n
    have hopen_dp : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_p) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hopen_du : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hu_at : ContDiffAt ℝ (r - 3 : ℕ) (fun w : Λ × Three => Θ (w.1, proj12 w.2)) q :=
      ((hΘ_cd.contDiffAt (hopen_dp.mem_nhds ⟨hμ0, hp0⟩)).of_le
        (by exact_mod_cast (by omega : r - 3 ≤ r - 1))).comp q
        (contDiffAt_fst.prodMk (proj12.contDiff.contDiffAt.comp q contDiffAt_snd))
    have ht_at : ContDiffAt ℝ (r - 3 : ℕ) (fun w : Λ × Three => w.2.2.2 - h_S (w.1, proj12 w.2)) q :=
      contDiffAt_snd.snd.snd.sub
        (((hhS_cd.contDiffAt (hopen_dp.mem_nhds ⟨hμ0, hp0⟩)).of_le
          (by exact_mod_cast (by omega : r - 3 ≤ r))).comp q
          (contDiffAt_fst.prodMk (proj12.contDiff.contDiffAt.comp q contDiffAt_snd)))
    have hax_at : ContDiffAt ℝ (r - 3 : ℕ) (fun w : Λ × Three => a_x (w.1, Θ (w.1, proj12 w.2))) q :=
      ((hax_cd.contDiffAt (hopen_du.mem_nhds ⟨hμ0, hu0⟩)).of_le
        (by exact_mod_cast (by omega : r - 3 ≤ r - 1))).comp q (contDiffAt_fst.prodMk hu_at)
    have hqz_at : ContDiffAt ℝ (r - 3 : ℕ) (fun w : Λ × Three => q_z (w.1, Θ (w.1, proj12 w.2))) q :=
      (hqz_cd.contDiffAt (hopen_du.mem_nhds ⟨hμ0, hu0⟩)).comp q (contDiffAt_fst.prodMk hu_at)
    have hb_at : ContDiffAt ℝ (r - 3 : ℕ) (fun w : Λ × Three => b (Θ (w.1, proj12 w.2)).1) q :=
      ((b_contDiff.of_le (by simp : ((r - 3 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt).comp q hu_at.fst
    have hb_ne : b (Θ (q.1, proj12 q.2)).1 ≠ 0 := (b_pos _).ne'
    have hsq : ContDiffAt ℝ (r - 3 : ℕ) (fun w : Λ × Three => (Θ (w.1, proj12 w.2)).1 ^ 2 / 2) q :=
      (hu_at.fst.pow 2).div_const 2
    exact (hu_at.fst.prodMk ((ht_at.mul (hax_at.div hb_at hb_ne)).sub hsq |>.prodMk
      (hu_at.snd.sub (ht_at.mul (hqz_at.div hb_at hb_ne))))).contDiffWithinAt
  have hΨ_0 : Ψ (μ₀, 0) = 0 := by
    have hp0 : proj12 (0 : Three) = 0 := map_zero proj12
    change ((Θ (μ₀, proj12 0)).1, (0 - h_S (μ₀, proj12 0)) * (a_x (μ₀, Θ (μ₀, proj12 0)) / b (Θ (μ₀, proj12 0)).1) -
      (Θ (μ₀, proj12 0)).1 ^ 2 / 2,
      (Θ (μ₀, proj12 0)).2 - (0 - h_S (μ₀, proj12 0)) * (q_z (μ₀, Θ (μ₀, proj12 0)) / b (Θ (μ₀, proj12 0)).1)) = 0
    rw [hp0, hΘ_0, hhS_0]
    norm_num
  -- Derivative of `Ψ (μ₀, ·)` at `0` is bijective
  have hΨ_bij0 : Function.Bijective (fderiv ℝ (fun q => Ψ (μ₀, q)) 0) := by
    set DΘ := fderiv ℝ (fun p => Θ (μ₀, p)) 0
    have hopen_dp : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_p) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hopen_du : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hu_d : HasFDerivAt (fun q : Three => Θ (μ₀, proj12 q)) (DΘ.comp proj12) 0 := by
      have hid : HasFDerivAt (fun p : Plane => p) (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
        hasFDerivAt_id (0 : Plane)
      have h1 : HasFDerivAt (fun p => Θ (μ₀, p)) DΘ (proj12 0) := by
        rw [map_zero]
        exact ((hΘ_cd.contDiffAt (hopen_dp.mem_nhds ⟨Metric.mem_ball_self hδμ, Metric.mem_ball_self hδp⟩)).differentiableAt
          (by exact_mod_cast (by omega : r - 1 ≠ 0))).hasFDerivAt.comp 0
          ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid) |>.differentiableAt.hasFDerivAt
      exact h1.comp 0 proj12.hasFDerivAt
    have ht_d : HasFDerivAt (fun q : Three => q.2.2 - h_S (μ₀, proj12 q))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 := by
      have hid : HasFDerivAt (fun p : Plane => p) (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
        hasFDerivAt_id (0 : Plane)
      have h1 : HasFDerivAt (fun p => h_S (μ₀, p)) (0 : Plane →L[ℝ] ℝ) (proj12 0) := by
        rw [map_zero, ← hhS_d0]
        have hmem_dp0 : (μ₀, (0 : Plane)) ∈ Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_p :=
          ⟨Metric.mem_ball_self hδμ, Metric.mem_ball_self hδp⟩
        exact ((hhS_cd.contDiffAt (hopen_dp.mem_nhds hmem_dp0)).differentiableAt
          (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt.comp 0
          ((hasFDerivAt_const μ₀ (0 : Plane)).prodMk hid) |>.differentiableAt.hasFDerivAt
      exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.sub
        (h1.comp 0 proj12.hasFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun dq => by
          change dq.2.2 - 0 = dq.2.2; exact sub_zero _)
    have hax_d : DifferentiableAt ℝ (fun q : Three => a_x (μ₀, Θ (μ₀, proj12 q)) / b (Θ (μ₀, proj12 q)).1) 0 := by
      have hmem_du0 : (μ₀, (0 : Plane)) ∈ Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u :=
        ⟨Metric.mem_ball_self hδμ, Metric.mem_ball_self hδu⟩
      have hax_at := (hax_cd.contDiffAt (hopen_du.mem_nhds hmem_du0)).differentiableAt
        (by exact_mod_cast (by omega : r - 1 ≠ 0))
      have hb_at := ((b_contDiff.differentiable (by simp)) (0 : ℝ))
      have hu_at : DifferentiableAt ℝ (fun q : Three => (μ₀, Θ (μ₀, proj12 q))) 0 :=
        (differentiableAt_const μ₀).prodMk hu_d.differentiableAt
      have hnum : DifferentiableAt ℝ (fun q : Three => a_x (μ₀, Θ (μ₀, proj12 q))) 0 := by
        have h' : HasFDerivAt a_x (fderiv ℝ a_x (μ₀, 0)) (μ₀, Θ (μ₀, proj12 0)) := by
          have hp0 : proj12 (0 : Three) = 0 := map_zero proj12
          rw [hp0, hΘ_0]; exact hax_at.hasFDerivAt
        exact (h'.comp 0 hu_at.hasFDerivAt).differentiableAt
      have hden : DifferentiableAt ℝ (fun q : Three => b (Θ (μ₀, proj12 q)).1) 0 := by
        have h' : HasFDerivAt b (fderiv ℝ b 0) (Θ (μ₀, proj12 0)).1 := by
          rw [map_zero, hΘ_0]; exact hb_at.hasFDerivAt
        exact (h'.comp 0 ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0 hu_d)).differentiableAt
      exact (hasFDerivAt_div_real hnum.hasFDerivAt hden.hasFDerivAt (b_pos _).ne').differentiableAt
    have hqz_d : DifferentiableAt ℝ (fun q : Three => q_z (μ₀, Θ (μ₀, proj12 q)) / b (Θ (μ₀, proj12 q)).1) 0 := by
      have hmem_du0 : (μ₀, (0 : Plane)) ∈ Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u :=
        ⟨Metric.mem_ball_self hδμ, Metric.mem_ball_self hδu⟩
      have hqz_at := (hqz_cd.contDiffAt (hopen_du.mem_nhds hmem_du0)).differentiableAt
        (by exact_mod_cast (by omega : r - 3 ≠ 0))
      have hb_at := ((b_contDiff.differentiable (by simp)) (0 : ℝ))
      have hu_at : DifferentiableAt ℝ (fun q : Three => (μ₀, Θ (μ₀, proj12 q))) 0 :=
        (differentiableAt_const μ₀).prodMk hu_d.differentiableAt
      have hnum : DifferentiableAt ℝ (fun q : Three => q_z (μ₀, Θ (μ₀, proj12 q))) 0 := by
        have h' : HasFDerivAt q_z (fderiv ℝ q_z (μ₀, 0)) (μ₀, Θ (μ₀, proj12 0)) := by
          rw [map_zero, hΘ_0]; exact hqz_at.hasFDerivAt
        exact (h'.comp 0 hu_at.hasFDerivAt).differentiableAt
      have hden : DifferentiableAt ℝ (fun q : Three => b (Θ (μ₀, proj12 q)).1) 0 := by
        have h' : HasFDerivAt b (fderiv ℝ b 0) (Θ (μ₀, proj12 0)).1 := by
          rw [map_zero, hΘ_0]; exact hb_at.hasFDerivAt
        exact (h'.comp 0 ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0 hu_d)).differentiableAt
      exact (hasFDerivAt_div_real hnum.hasFDerivAt hden.hasFDerivAt (b_pos _).ne').differentiableAt
    have h_mul1 : HasFDerivAt
        (fun q : Three => (q.2.2 - h_S (μ₀, proj12 q)) * (a_x (μ₀, Θ (μ₀, proj12 q)) / b (Θ (μ₀, proj12 q)).1))
        (a_x (μ₀, 0) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) 0 :=
      (ht_d.mul hax_d.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun dq => by
        have hp0 : proj12 (0 : Three) = 0 := map_zero proj12
        change (0 - h_S (μ₀, proj12 0)) * _ + (a_x (μ₀, Θ (μ₀, proj12 0)) / b (Θ (μ₀, proj12 0)).1) * dq.2.2 =
          a_x (μ₀, 0) * dq.2.2
        rw [hp0, hΘ_0, hhS_0]
        change (0 - 0) * _ + (a_x (μ₀, 0) / b 0) * dq.2.2 = a_x (μ₀, 0) * dq.2.2
        rw [b_zero, sub_self, zero_mul, zero_add, div_one])
    have h_mul2 : HasFDerivAt
        (fun q : Three => (q.2.2 - h_S (μ₀, proj12 q)) * (q_z (μ₀, Θ (μ₀, proj12 q)) / b (Θ (μ₀, proj12 q)).1))
        (q_z (μ₀, 0) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) 0 :=
      (ht_d.mul hqz_d.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun dq => by
        have hp0 : proj12 (0 : Three) = 0 := map_zero proj12
        change (0 - h_S (μ₀, proj12 0)) * _ + (q_z (μ₀, Θ (μ₀, proj12 0)) / b (Θ (μ₀, proj12 0)).1) * dq.2.2 =
          q_z (μ₀, 0) * dq.2.2
        rw [hp0, hΘ_0, hhS_0]
        change (0 - 0) * _ + (q_z (μ₀, 0) / b 0) * dq.2.2 = q_z (μ₀, 0) * dq.2.2
        rw [b_zero, sub_self, zero_mul, zero_add, div_one])
    have hsq_d : HasFDerivAt (fun q : Three => (Θ (μ₀, proj12 q)).1 ^ 2 / 2) (0 : Three →L[ℝ] ℝ) 0 := by
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0 hu_d)
      refine (((h1.pow 2).mul_const (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun q => div_eq_mul_one_div _ _)).congr_fderiv
        (ContinuousLinearMap.ext fun dq => by
          have h0 : (Θ (μ₀, proj12 0)).1 = 0 := by rw [map_zero proj12, hΘ_0]; rfl
          change (1 / 2 : ℝ) * (2 • (Θ (μ₀, proj12 0)).1 ^ (2 - 1) * _) = (0 : Three →L[ℝ] ℝ) dq
          rw [h0, zero_apply]; norm_num)
    have hfd := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0 hu_d).prodMk
      ((h_mul1.sub hsq_d).prodMk (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp 0 hu_d).sub h_mul2))).fderiv
    have hsurj : Function.Surjective (fderiv ℝ (fun q => Ψ (μ₀, q)) 0) := fun ⟨a, yc, c⟩ => by
      set dt := yc / a_x (μ₀, 0)
      obtain ⟨dp, hdp⟩ := hΘ_bij0.2 (a, c + q_z (μ₀, 0) * dt)
      refine ⟨(dp.1, dp.2, dt), ?_⟩
      rw [show fderiv ℝ (fun q => Ψ (μ₀, q)) 0 = _ from hfd]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (DΘ dp).1 = a; rw [hdp]
      · change a_x (μ₀, 0) * dt - 0 = yc; rw [sub_zero]; exact mul_div_cancel₀ yc hax_0
      · change (DΘ dp).2 - q_z (μ₀, 0) * dt = c; rw [hdp]; ring
    exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  -- Invert `Ψ` parametrically via `parametric_localInverse`
  have hΨ_at0 : ContDiffAt ℝ (r - 3 : ℕ) Ψ (μ₀, 0) :=
    hΨ_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hδμ1, Metric.mem_ball_self hδq1⟩)
  obtain ⟨Ψ_inv, δ_μ2, δ_q2, δ_n2, hδμ2, hδq2, hδn2, hΨi_cd, hΨi_0, hΨi_right, hΨi_left⟩ :=
    parametric_localInverse (m := r - 3) (by omega) hΨ_at0 hΨ_bij0
  rw [hΨ_0] at hΨi_cd hΨi_0 hΨi_right hΨi_left
  -- Define `embed` and `step`
  let embed : Λ → ℝ → Three → E := fun μ ε q => embed₀ μ ε (Ψ_inv (μ, q))
  let step : Λ → ℝ → Three → Three := fun μ ε q => Ψ (μ, step₀ μ ε (Ψ_inv (μ, q)))
  -- Shrink radii cleanly using `ContinuousAt`
  set δ_μ3 : ℝ := min δ_μ1 δ_μ2
  set δ_q3 : ℝ := min δ_q1 δ_q2
  have hδμ3 : 0 < δ_μ3 := lt_min hδμ1 hδμ2
  have hδq3 : 0 < δ_q3 := lt_min hδq1 hδq2
  have hΨi_c0 : ContinuousAt Ψ_inv (μ₀, 0) :=
    (hΨi_cd.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
      ⟨Metric.mem_ball_self hδμ2, Metric.mem_ball_self hδn2⟩)).continuousAt
  obtain ⟨r_col_src, hr_col_src, hball_col_src⟩ := Metric.eventually_nhds_iff.mp
    (hΨi_c0.eventually (Metric.ball_mem_nhds (Ψ_inv (μ₀, 0)) (lt_min hδq3 (lt_min hr_box (hr_box.trans hr_col)))))
  have hst_c0 : ContinuousAt (fun p : Λ × ℝ × Three => step₀ p.1 p.2.1 (Ψ_inv (p.1, p.2.2))) (μ₀, 0, 0) :=
    hstep_cd.continuous.continuousAt.comp
      (continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk
        (hΨi_c0.comp_of_eq (continuousAt_fst.prodMk continuousAt_snd.snd) rfl)))
  have hst_0 : step₀ μ₀ 0 (Ψ_inv (μ₀, 0)) = 0 := by
    rw [hΨi_0]
    have h := (hdata μ₀ (Metric.mem_ball_self hδμ) 0 (Metric.mem_ball_self hδp)).2.2.2.2.2.2.2.1
    rw [hhS_0] at h
    exact h
  obtain ⟨r_st_src, hr_st_src, hball_st_src⟩ := Metric.eventually_nhds_iff.mp
    (hst_c0.eventually (by
      have hb : Metric.ball (step₀ μ₀ 0 (Ψ_inv (μ₀, 0))) δ_q3 ∈ 𝓝 (step₀ μ₀ 0 (Ψ_inv (μ₀, 0))) :=
        Metric.ball_mem_nhds _ hδq3
      exact hb))
  set r_col' : ℝ := min δ_n2 (r_col_src / 2) / 2
  have hr_col' : 0 < r_col' := half_pos (lt_min hδn2 (half_pos hr_col_src))
  have hstep_c0 : ContinuousAt (fun p : Λ × ℝ × Three => step p.1 p.2.1 p.2.2) (μ₀, 0, 0) := by
    have hopen_Ψ1 : IsOpen (Metric.ball μ₀ δ_μ1 ×ˢ Metric.ball (0 : Three) δ_q1) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hΨc : ContinuousAt Ψ (μ₀, 0) :=
      (hΨ_cd.contDiffAt (x := (μ₀, 0)) (hopen_Ψ1.mem_nhds
        ⟨Metric.mem_ball_self hδμ1, Metric.mem_ball_self hδq1⟩)).continuousAt
    exact hΨc.comp_of_eq (continuousAt_fst.prodMk hst_c0) (Prod.ext rfl hst_0)
  -- Also ensure `u ∈ ball 0 δ_u' → (p_of (μ, u), h_S (μ, p_of (μ, u))) ∈ ball 0 δ_q3`
  have hs_c0 : ContinuousAt (fun q : Λ × Plane => ((p_of q).1, (p_of q).2, h_S (q.1, p_of q))) (μ₀, 0) := by
    have hopen_du : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hopen_dp : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_p) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hpc := (hp_cd.contDiffAt (x := (μ₀, 0)) (hopen_du.mem_nhds
      ⟨Metric.mem_ball_self hδμ, Metric.mem_ball_self hδu⟩)).continuousAt
    have hhc := (hhS_cd.contDiffAt (x := (μ₀, 0)) (hopen_dp.mem_nhds
      ⟨Metric.mem_ball_self hδμ, Metric.mem_ball_self hδp⟩)).continuousAt
    exact hpc.fst.prodMk (hpc.snd.prodMk (hhc.comp_of_eq (continuousAt_fst.prodMk hpc) (Prod.ext rfl hp_0)))
  obtain ⟨r_lay, hr_lay, hball_lay⟩ := Metric.eventually_nhds_iff.mp
    (hs_c0.eventually (Metric.ball_mem_nhds _ hδq3))
  set δ_u' : ℝ := min (min δ_u (r_lay / 2)) (min δ_n2 1)
  have hδu' : 0 < δ_u' := lt_min (lt_min hδu (half_pos hr_lay)) (lt_min hδn2 zero_lt_one)
  set r_col' : ℝ := min (min δ_n2 (r_col_src / 2)) (δ_u' / 2) / 2
  have hr_col' : 0 < r_col' := half_pos (lt_min (lt_min hδn2 (half_pos hr_col_src)) (half_pos hδu'))
  obtain ⟨r_bx_raw, hr_bx_raw, hball_bx_raw⟩ := Metric.eventually_nhds_iff.mp
    (hstep_c0.eventually (Metric.ball_mem_nhds (step μ₀ 0 0) hr_col'))
  set r_box' : ℝ := min (r_col' / 2) (min (r_st_src / 2) (r_bx_raw / 2))
  set ε_ext' : ℝ := min ε_ext (min (r_st_src / 2) (r_bx_raw / 2))
  set δ_μ' : ℝ := min δ_μ3 (min (min (r_col_src / 2) (r_lay / 2)) (min (r_st_src / 2) (r_bx_raw / 2)))
  have hδμ' : 0 < δ_μ' := lt_min hδμ3 (lt_min (lt_min (half_pos hr_col_src) (half_pos hr_lay))
    (lt_min (half_pos hr_st_src) (half_pos hr_bx_raw)))
  have hε_ext' : 0 < ε_ext' := lt_min hε_ext (lt_min (half_pos hr_st_src) (half_pos hr_bx_raw))
  have hr_box' : 0 < r_box' := lt_min (half_pos hr_col') (lt_min (half_pos hr_st_src) (half_pos hr_bx_raw))
  have hr_box_lt_col' : r_box' < r_col' := (min_le_left _ _).trans_lt (half_lt_self hr_col')
  have hr_col_lt_u' : r_col' < δ_u' :=
    (half_lt_self (lt_min (lt_min hδn2 (half_pos hr_col_src)) (half_pos hδu'))).trans_le
      ((min_le_right _ _).trans (half_le_self hδu'.le))
  -- Also ensure `step₀ μ ε (Ψ_inv (μ, q)) ∈ ball 0 δ_q3` and `Ψ_inv` maps into `ball 0 (min δ_q3 (min r_box r_col))`
  have hΨi_in : ∀ μ ∈ Metric.ball μ₀ δ_μ', ∀ q ∈ Metric.ball (0 : Three) r_col',
      Ψ_inv (μ, q) ∈ Metric.ball (0 : Three) (min δ_q3 (min r_box r_col)) := fun μ hμ q hq => by
    have hlt : dist (μ, q) (μ₀, (0 : Three)) < r_col_src := by
      rw [Prod.dist_eq]
      exact max_lt
        (((Metric.mem_ball.mp hμ).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))).trans
          (half_lt_self hr_col_src))
        (((Metric.mem_ball.mp hq).trans_le ((half_le_self (lt_min (lt_min hδn2 (half_pos hr_col_src)) (half_pos hδu')).le).trans
          ((min_le_left _ _).trans (min_le_right _ _)))).trans (half_lt_self hr_col_src))
    have h := Metric.mem_ball.mp (hball_col_src hlt)
    rwa [hΨi_0] at h
  have hst_in_q3 : ∀ μ ∈ Metric.ball μ₀ δ_μ', ∀ ε ∈ Ioo (-ε_ext') ε_ext',
      ∀ q ∈ Metric.ball (0 : Three) r_box',
      step₀ μ ε (Ψ_inv (μ, q)) ∈ Metric.ball (0 : Three) δ_q3 := fun μ hμ ε hε q hq => by
    have hlt : dist (μ, ε, q) (μ₀, (0 : ℝ), (0 : Three)) < r_st_src := by
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_lt
        (((Metric.mem_ball.mp hμ).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).trans
          (half_lt_self hr_st_src))
        (max_lt ?_ (((Metric.mem_ball.mp hq).trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans
          (half_lt_self hr_st_src)))
      rw [Real.dist_eq, sub_zero]
      exact ((abs_lt.mpr hε).trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans (half_lt_self hr_st_src)
    have h := Metric.mem_ball.mp (hball_st_src hlt)
    rwa [hst_0] at h
  have hstep_in_col' : ∀ μ ∈ Metric.ball μ₀ δ_μ', ∀ ε ∈ Ioo (-ε_ext') ε_ext',
      ∀ q ∈ Metric.ball (0 : Three) r_box',
      step μ ε q ∈ Metric.ball (0 : Three) r_col' := fun μ hμ ε hε q hq => by
    have hlt : dist (μ, ε, q) (μ₀, (0 : ℝ), (0 : Three)) < r_bx_raw := by
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_lt
        (((Metric.mem_ball.mp hμ).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans
          (half_lt_self hr_bx_raw))
        (max_lt ?_ (((Metric.mem_ball.mp hq).trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans
          (half_lt_self hr_bx_raw)))
      rw [Real.dist_eq, sub_zero]
      exact ((abs_lt.mpr hε).trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans (half_lt_self hr_bx_raw)
    have h := Metric.mem_ball.mp (hball_bx_raw hlt)
    have hs0 : step μ₀ 0 0 = 0 := by simp [step, hst_0, hΨ_0]
    rwa [hs0] at h
  have hopen_Ψi : IsOpen (Metric.ball μ₀ δ_μ2 ×ˢ Metric.ball (0 : Three) δ_n2) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hopen_Ψ : IsOpen (Metric.ball μ₀ δ_μ1 ×ˢ Metric.ball (0 : Three) δ_q1) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hopen_dp : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_p) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hopen_du : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hμ'_in1 : ∀ {μ}, μ ∈ Metric.ball μ₀ δ_μ' → μ ∈ Metric.ball μ₀ δ_μ1 := fun h =>
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) h
  have hμ'_in2 : ∀ {μ}, μ ∈ Metric.ball μ₀ δ_μ' → μ ∈ Metric.ball μ₀ δ_μ2 := fun h =>
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) h
  have hμ'_in0 : ∀ {μ}, μ ∈ Metric.ball μ₀ δ_μ' → μ ∈ Metric.ball μ₀ δ_μ :=
    fun h => Metric.ball_subset_ball (min_le_left _ _) (hμ'_in1 h)
  have hcol'_inn2 : ∀ {q}, q ∈ Metric.ball (0 : Three) r_col' → q ∈ Metric.ball (0 : Three) δ_n2 := fun h =>
    Metric.ball_subset_ball ((half_le_self (lt_min (lt_min hδn2 (half_pos hr_col_src)) (half_pos hδu')).le).trans
      ((min_le_left _ _).trans (min_le_left _ _))) h
  have hembed_on : ContDiffOn ℝ (r - 3 : ℕ) (fun p : Λ × ℝ × Three => embed p.1 p.2.1 p.2.2)
      (Metric.ball μ₀ δ_μ' ×ˢ (Ioo (-ε_ext') ε_ext' ×ˢ Metric.ball 0 r_col')) := fun p hp => by
    have hΨi_at := hΨi_cd.contDiffAt (x := (p.1, p.2.2)) (hopen_Ψi.mem_nhds ⟨hμ'_in2 hp.1, hcol'_inn2 hp.2.2⟩)
    have h0_at : ContDiffAt ℝ (r - 3 : ℕ) (fun p : Λ × ℝ × Three => embed₀ p.1 p.2.1 p.2.2)
        (p.1, p.2.1, Ψ_inv (p.1, p.2.2)) :=
      (hembed_cd.of_le (by exact_mod_cast (by omega : r - 3 ≤ r) :
        ((r - 3 : ℕ) : WithTop ℕ∞) ≤ (r : ℕ))).contDiffAt
    exact (h0_at.comp p (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
      (hΨi_at.comp p (contDiffAt_fst.prodMk contDiffAt_snd.snd))))).contDiffWithinAt
  have hstep_on : ContDiffOn ℝ (r - 3 : ℕ) (fun p : Λ × ℝ × Three => step p.1 p.2.1 p.2.2)
      (Metric.ball μ₀ δ_μ' ×ˢ (Ioo (-ε_ext') ε_ext' ×ˢ Metric.ball 0 r_box')) := fun p hp => by
    have hΨi_at := hΨi_cd.contDiffAt (x := (p.1, p.2.2)) (hopen_Ψi.mem_nhds
      ⟨hμ'_in2 hp.1, hcol'_inn2 (Metric.ball_subset_ball hr_box_lt_col'.le hp.2.2)⟩)
    have hst_at := ((hstep_cd.of_le (by exact_mod_cast (by omega : r - 3 ≤ r))).contDiffAt).comp p
      (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
        (hΨi_at.comp p (contDiffAt_fst.prodMk contDiffAt_snd.snd))))
    have hst_mem : step₀ p.1 p.2.1 (Ψ_inv (p.1, p.2.2)) ∈ Metric.ball (0 : Three) δ_q1 :=
      Metric.ball_subset_ball (min_le_left _ _) (hst_in_q3 p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2)
    have hΨ_at := hΨ_cd.contDiffAt (x := (p.1, step₀ p.1 p.2.1 (Ψ_inv (p.1, p.2.2))))
      (hopen_Ψ.mem_nhds ⟨hμ'_in1 hp.1, hst_mem⟩)
    exact (hΨ_at.comp p (contDiffAt_fst.prodMk hst_at)).contDiffWithinAt
  have hχ_on : ContDiffOn ℝ (r - 1 : ℕ) (fun p : Λ × Plane => χ p.1 p.2)
      (Metric.ball μ₀ δ_μ' ×ˢ Metric.ball 0 δ_u') := fun q hq => by
    have hμ0 := hμ'_in0 hq.1
    have hu0 : q.2 ∈ Metric.ball (0 : Plane) δ_u :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq.2
    have hp0 := (hsurf_d q.1 hμ0 q.2 hu0).1
    have hp_at := hp_cd.contDiffAt (x := q) (hopen_du.mem_nhds ⟨hμ0, hu0⟩)
    have hw_at : ContDiffAt ℝ (r - 1 : ℕ) w_of (q.1, p_of q) :=
      (hw_cd.contDiffAt (x := (q.1, p_of q)) (hopen_dp.mem_nhds ⟨hμ0, hp0⟩)).of_le
        (by exact_mod_cast (by omega : r - 1 ≤ r) :
          ((r - 1 : ℕ) : WithTop ℕ∞) ≤ ((r : ℕ) : WithTop ℕ∞))
    exact (hw_at.comp q (contDiffAt_fst.prodMk hp_at)).contDiffWithinAt
  refine ⟨δ_μ', ε_ext', r_box', r_col', δ_u', embed, step, χ,
    hδμ', (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans hδμ_le)),
    hε_ext', min_le_left _ _, hr_box', hr_box_lt_col', hr_col_lt_u',
    hembed_on, hstep_on, hχ_on, ?_⟩
  intro μ hμ
  have hμ0 := hμ'_in0 hμ
  have hμ1 := hμ'_in1 hμ
  have hμ2 := hμ'_in2 hμ
  have hμr : μ ∈ Metric.ball μ₀ r_μ := hδμ_le |> fun hle => Metric.ball_subset_ball hle hμ0
  refine ⟨?_, ?_, ?_⟩
  · -- `d.ν μ 0 = 1 → χ μ 0 = 0`
    intro hνμ
    change w_of (μ, p_of (μ, 0)) = 0
    rw [hp_zero μ hμ0 hνμ]
    exact (hw_zero μ hμ0).2
  · -- `exactSlice`
    intro ε hε
    have hε_ioo : ε ∈ Ioo (-ε_ext') ε_ext' := ⟨by linarith only [hε.1, hε.2], hε.2⟩
    have hε_orig : ε ∈ Ioo (-ε_ext) ε_ext :=
      ⟨by linarith only [hε.1, hε.2, min_le_left ε_ext (min (r_st_src / 2) (r_bx_raw / 2))],
       hε.2.trans_le (min_le_left _ _)⟩
    have hε_ico : ε ∈ Ico 0 ε_ext := ⟨hε.1, hε_orig.2⟩
    have hΨi_left_on : ∀ q ∈ Metric.ball (0 : Three) r_col', Ψ (μ, Ψ_inv (μ, q)) = q := fun q hq =>
      (hΨi_right μ hμ2 q (hcol'_inn2 hq)).2
    have hhe := hemb μ hμr ε hε_orig
    have h_emb_sub : Topology.IsEmbedding (fun q : Metric.ball (0 : Three) r_col' => embed μ ε q) := by
      have hΨi_emb : Topology.IsEmbedding (fun q : Metric.ball (0 : Three) r_col' => Ψ_inv (μ, q)) := by
        let U_s : Set Three := Metric.ball 0 r_col'
        let V_t : Set Three := Metric.ball 0 (min δ_q3 (min r_box r_col))
        have hcont_fwd : Continuous (fun q : U_s => (⟨Ψ_inv (μ, q.1), hΨi_in μ hμ q.1 q.2⟩ : V_t)) :=
          (continuous_iff_continuousAt.mpr fun q =>
            (hΨi_cd.contDiffAt (x := (μ, q.1)) (hopen_Ψi.mem_nhds ⟨hμ2, hcol'_inn2 q.2⟩)).continuousAt.comp
              (g := Ψ_inv) (f := fun q : U_s => (μ, q.1))
              (continuous_const.prodMk continuous_subtype_val).continuousAt).subtype_mk _
        have hcont_bwd : Continuous (fun x : V_t => Ψ (μ, x.1)) :=
          continuous_iff_continuousAt.mpr fun x =>
            (hΨ_cd.contDiffAt (x := (μ, x.1)) (hopen_Ψ.mem_nhds
              ⟨hμ1, Metric.ball_subset_ball (min_le_left _ _) (Metric.ball_subset_ball (min_le_left _ _) x.2)⟩)).continuousAt.comp
              (g := Ψ) (f := fun x : V_t => (μ, x.1))
              (continuous_const.prodMk continuous_subtype_val).continuousAt
        have hsub_emb : Topology.IsEmbedding (fun q : U_s => (⟨Ψ_inv (μ, q.1), hΨi_in μ hμ q.1 q.2⟩ : V_t)) :=
          Topology.IsEmbedding.of_comp hcont_fwd hcont_bwd (by
            have heq : (fun x : V_t => Ψ (μ, x.1)) ∘
                (fun q : U_s => (⟨Ψ_inv (μ, q.1), hΨi_in μ hμ q.1 q.2⟩ : V_t)) = Subtype.val :=
              funext fun q => hΨi_left_on q.1 q.2
            rw [heq]; exact Topology.IsEmbedding.subtypeVal)
        exact Topology.IsEmbedding.subtypeVal.comp hsub_emb
      exact hhe.1.comp hΨi_emb
    refine ⟨⟨r_box', hr_box', rfl⟩, Metric.isOpen_ball, Metric.ball_subset_ball hr_box_lt_col'.le,
      h_emb_sub, ?_, ?_⟩
    · intro q hq
      have hΨi_m := hΨi_in μ hμ q hq
      have hcol_m : Ψ_inv (μ, q) ∈ Metric.ball (0 : Three) r_col :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hΨi_m
      have hreg : embed μ ε q ∈ (d.tube μ ε).region := (hinv μ hμr ε hε_ico).1 _ hcol_m
      have hcd_at := hembed_on.contDiffAt (x := (μ, ε, q))
        ((Metric.isOpen_ball.prod (isOpen_Ioo.prod Metric.isOpen_ball)).mem_nhds ⟨hμ, hε_ioo, hq⟩)
      have hcd_q : ContDiffAt ℝ 1 (embed μ ε) q :=
        (hcd_at.of_le (by exact_mod_cast (by omega : 1 ≤ r - 3) :
          (1 : WithTop ℕ∞) ≤ ((r - 3 : ℕ) : WithTop ℕ∞))).comp
          (g := fun p : Λ × ℝ × Three => embed p.1 p.2.1 p.2.2) q
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
      have hinj_q : Function.Injective (fderiv ℝ (embed μ ε) q) := by
        have hΨi_d : DifferentiableAt ℝ (fun x => Ψ_inv (μ, x)) q := by
          have hat := hΨi_cd.contDiffAt (x := (μ, q)) (hopen_Ψi.mem_nhds ⟨hμ2, hcol'_inn2 hq⟩)
          have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) q := hasFDerivAt_id q
          exact ((hat.differentiableAt (by exact_mod_cast (by omega : r - 3 ≠ 0))).hasFDerivAt.comp q
            ((hasFDerivAt_const μ q).prodMk hid)).differentiableAt
        have hΨ_d : DifferentiableAt ℝ (fun x => Ψ (μ, x)) (Ψ_inv (μ, q)) := by
          have hat := hΨ_cd.contDiffAt (x := (μ, Ψ_inv (μ, q))) (hopen_Ψ.mem_nhds
            ⟨hμ1, Metric.ball_subset_ball (min_le_left _ _) (Metric.ball_subset_ball (min_le_left _ _) hΨi_m)⟩)
          have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) (Ψ_inv (μ, q)) :=
            hasFDerivAt_id _
          exact ((hat.differentiableAt (by exact_mod_cast (by omega : r - 3 ≠ 0))).hasFDerivAt.comp _
            ((hasFDerivAt_const μ _).prodMk hid)).differentiableAt
        have heq_id : ((fun x => Ψ (μ, x)) ∘ fun x => Ψ_inv (μ, x)) =ᶠ[𝓝 q] fun x => x :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) hΨi_left_on
        have hΨi_inj : Function.Injective (fderiv ℝ (fun x => Ψ_inv (μ, x)) q) := fun a b hab => by
          have hc := (hΨ_d.hasFDerivAt.comp q hΨi_d.hasFDerivAt).fderiv
          rw [heq_id.fderiv_eq, fderiv_fun_id] at hc
          have := congrArg (fderiv ℝ (fun x => Ψ (μ, x)) (Ψ_inv (μ, q))) hab
          change ((fderiv ℝ (fun x => Ψ (μ, x)) (Ψ_inv (μ, q))).comp (fderiv ℝ (fun x => Ψ_inv (μ, x)) q)) a =
            ((fderiv ℝ (fun x => Ψ (μ, x)) (Ψ_inv (μ, q))).comp (fderiv ℝ (fun x => Ψ_inv (μ, x)) q)) b at this
          rwa [← hc] at this
        have he0_d : DifferentiableAt ℝ (embed₀ μ ε) (Ψ_inv (μ, q)) := by
          have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) (Ψ_inv (μ, q)) :=
            hasFDerivAt_id _
          have hfd := (hembed_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (μ, ε, Ψ_inv (μ, q))).hasFDerivAt
          have harg : HasFDerivAt (fun x : Three => (μ, ε, x))
              ((0 : Three →L[ℝ] Λ).prod ((0 : Three →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Three))) (Ψ_inv (μ, q)) :=
            (hasFDerivAt_const μ (Ψ_inv (μ, q))).prodMk ((hasFDerivAt_const ε (Ψ_inv (μ, q))).prodMk hid)
          exact (hfd.comp (Ψ_inv (μ, q)) harg).differentiableAt
        have hc := (he0_d.hasFDerivAt.comp q hΨi_d.hasFDerivAt).fderiv
        change fderiv ℝ (embed μ ε) q = _ at hc
        rw [hc]
        exact (hhe.2 (Ψ_inv (μ, q))).comp hΨi_inj
      exact ⟨hreg, hcd_q, hinj_q⟩
    · intro q hq
      have hq_col := Metric.ball_subset_ball hr_box_lt_col'.le hq
      have hΨi_m := hΨi_in μ hμ q hq_col
      have hbx_m : Ψ_inv (μ, q) ∈ Metric.ball (0 : Three) r_box :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hΨi_m
      have hcd_at := hstep_on.contDiffAt (x := (μ, ε, q))
        ((Metric.isOpen_ball.prod (isOpen_Ioo.prod Metric.isOpen_ball)).mem_nhds ⟨hμ, hε_ioo, hq⟩)
      have hcd_q : ContDiffAt ℝ 1 (step μ ε) q :=
        ((hcd_at.of_le (by exact_mod_cast (by omega : 1 ≤ r - 3))).comp q
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)))
      have hst_col' := hstep_in_col' μ hμ ε hε_ioo q hq
      have hst_q3 := hst_in_q3 μ hμ ε hε_ioo q hq
      have hΨ_inv_st : Ψ_inv (μ, step μ ε q) = step₀ μ ε (Ψ_inv (μ, q)) :=
        hΨi_left μ hμ2 _ (Metric.ball_subset_ball (min_le_right _ _) hst_q3) (hcol'_inn2 hst_col')
      obtain ⟨_, hP_eq, hfl⟩ := (hinv μ hμr ε hε_ico).2 _ hbx_m
      refine ⟨hcd_q, hst_col', ?_, hfl⟩
      change (d.tube μ ε).P (embed₀ μ ε (Ψ_inv (μ, q))) = embed₀ μ ε (Ψ_inv (μ, step μ ε q))
      rw [hΨ_inv_st, hP_eq]
  · -- Layer properties for `u ∈ ball 0 δ_u'`
    intro u hu
    have hu0 : u ∈ Metric.ball (0 : Plane) δ_u :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hu
    obtain ⟨hp0, hΘp, hax_ne, hlog_ν, hdx_v_eq, hdz_v_eq⟩ := hsurf_d μ hμ0 u hu0
    set p := p_of (μ, u)
    set s : Three := (p.1, p.2, h_S (μ, p))
    set w : Plane := χ μ u
    obtain ⟨_, _, _, _, hν_cd, hν_pos, hemb_s, hst_s, hsp_s, hrg_s, hv_eq, hdt_v⟩ := hdata μ hμ0 p hp0
    have hs_q3 : s ∈ Metric.ball (0 : Three) δ_q3 := by
      have hlt : dist (μ, u) (μ₀, (0 : Plane)) < r_lay := by
        rw [Prod.dist_eq]
        exact max_lt
          (((Metric.mem_ball.mp hμ).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))).trans
            (half_lt_self hr_lay))
          (((Metric.mem_ball.mp hu).trans_le ((min_le_left _ _).trans (min_le_right _ _))).trans (half_lt_self hr_lay))
      have h := Metric.mem_ball.mp (hball_lay hlt)
      change dist s ((p_of (μ₀, 0)).1, (p_of (μ₀, 0)).2, h_S (μ₀, p_of (μ₀, 0))) < δ_q3 at h
      rw [hp_0, hhS_0] at h
      exact h
    have hΨ_s : Ψ (μ, s) = layer u := by
      change ((Θ (μ, p)).1, (h_S (μ, p) - h_S (μ, p)) * _ - (Θ (μ, p)).1 ^ 2 / 2,
        (Θ (μ, p)).2 - (h_S (μ, p) - h_S (μ, p)) * _) = (u.1, -u.1 ^ 2 / 2, u.2)
      rw [hΘp, sub_self, zero_mul, zero_mul, zero_sub, sub_zero, neg_div]
    have hlay_n2 : layer u ∈ Metric.ball (0 : Three) δ_n2 := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def]
      have hu_n2 : ‖u‖ < δ_n2 := by
        rw [← dist_zero_right]
        exact (Metric.mem_ball.mp hu).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hu_1 : |u.1| < 1 := (norm_fst_le u).trans_lt (by
        rw [← dist_zero_right]
        exact (Metric.mem_ball.mp hu).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hu1 : ‖u.1‖ < δ_n2 := (norm_fst_le u).trans_lt hu_n2
      have hu2 : ‖u.2‖ < δ_n2 := (norm_snd_le u).trans_lt hu_n2
      have hy_b : ‖-u.1 ^ 2 / 2‖ < δ_n2 := by
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hsq : |u.1| ^ 2 ≤ |u.1| := by nlinarith only [abs_nonneg u.1, hu_1]
        have : |u.1| ^ 2 / 2 ≤ |u.1| := by linarith only [hsq, abs_nonneg u.1]
        exact this.trans_lt (by simpa [Real.norm_eq_abs] using hu1)
      exact max_lt hu1 (max_lt hy_b hu2)
    have hΨi_lay : Ψ_inv (μ, layer u) = s := by
      have h := hΨi_left μ hμ2 s (Metric.ball_subset_ball (min_le_right _ _) hs_q3) (by rwa [hΨ_s])
      rwa [hΨ_s] at h
    have hχ_cd : ContDiffAt ℝ (r - 1 : ℕ) (χ μ) u :=
      (hχ_on.contDiffAt (x := (μ, u)) ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hμ, hu⟩)).comp u
        (contDiffAt_const.prodMk contDiffAt_id)
    have hΘ_p_d : DifferentiableAt ℝ (fun p' => Θ (μ, p')) p := by
      have hat := hΘ_cd.contDiffAt (x := (μ, p)) (hopen_dp.mem_nhds ⟨hμ0, hp0⟩)
      have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) p := hasFDerivAt_id p
      exact ((hat.differentiableAt (by exact_mod_cast (by omega : r - 1 ≠ 0))).hasFDerivAt.comp p
        ((hasFDerivAt_const μ p).prodMk hid)).differentiableAt
    have hp_u_d : DifferentiableAt ℝ (fun u' => p_of (μ, u')) u := by
      have hat := hp_cd.contDiffAt (x := (μ, u)) (hopen_du.mem_nhds ⟨hμ0, hu0⟩)
      have hid : HasFDerivAt (fun u' : Plane => u') (ContinuousLinearMap.id ℝ Plane) u := hasFDerivAt_id u
      exact ((hat.differentiableAt (by exact_mod_cast (by omega : r - 1 ≠ 0))).hasFDerivAt.comp u
        ((hasFDerivAt_const μ u).prodMk hid)).differentiableAt
    have hΘ_bij_p : Function.Bijective (fderiv ℝ (fun p' => Θ (μ, p')) p) := by
      have heq_id : ((fun p' => Θ (μ, p')) ∘ fun u' => p_of (μ, u')) =ᶠ[𝓝 u] fun u' => u' :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu0) fun u' hu' =>
          (hsurf_d μ hμ0 u' hu').2.1
      have hc := (hΘ_p_d.hasFDerivAt.comp u hp_u_d.hasFDerivAt).fderiv
      rw [heq_id.fderiv_eq, fderiv_fun_id] at hc
      have hsurj : Function.Surjective (fderiv ℝ (fun p' => Θ (μ, p')) p) := fun y =>
        ⟨fderiv ℝ (fun u' => p_of (μ, u')) u y, by
          change ((fderiv ℝ (fun p' => Θ (μ, p')) p).comp (fderiv ℝ (fun u' => p_of (μ, u')) u)) y = y
          rw [← hc]; rfl⟩
      exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    have hp_bij_u : Function.Bijective (fderiv ℝ (fun u' => p_of (μ, u')) u) := by
      have heq_id : ((fun p' => Θ (μ, p')) ∘ fun u' => p_of (μ, u')) =ᶠ[𝓝 u] fun u' => u' :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu0) fun u' hu' =>
          (hsurf_d μ hμ0 u' hu').2.1
      have hc := (hΘ_p_d.hasFDerivAt.comp u hp_u_d.hasFDerivAt).fderiv
      rw [heq_id.fderiv_eq, fderiv_fun_id] at hc
      have hinj : Function.Injective (fderiv ℝ (fun u' => p_of (μ, u')) u) := fun a b hab => by
        have := congrArg (fderiv ℝ (fun p' => Θ (μ, p')) p) hab
        change ((fderiv ℝ (fun p' => Θ (μ, p')) p).comp (fderiv ℝ (fun u' => p_of (μ, u')) u)) a =
          ((fderiv ℝ (fun p' => Θ (μ, p')) p).comp (fderiv ℝ (fun u' => p_of (μ, u')) u)) b at this
        rwa [← hc] at this
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hχ_bij : Function.Bijective (fderiv ℝ (χ μ) u) := by
      have hw_p_d : DifferentiableAt ℝ (fun p' => w_of (μ, p')) p := by
        have hat := hw_cd.contDiffAt (x := (μ, p)) (hopen_dp.mem_nhds ⟨hμ0, hp0⟩)
        have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) p := hasFDerivAt_id p
        exact ((hat.differentiableAt (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt.comp p
          ((hasFDerivAt_const μ p).prodMk hid)).differentiableAt
      have hbij_w : Function.Bijective (fderiv ℝ (fun p' => w_of (μ, p')) p) := by
        have hqs_at := hqs_cd μ hμr w (hdata μ hμ0 p hp0).1
        have hF_d : DifferentiableAt ℝ (fun w' => proj12 (q_surf μ w')) w := by
          have hid : HasFDerivAt (fun w' : Plane => w') (ContinuousLinearMap.id ℝ Plane) w := hasFDerivAt_id w
          exact (proj12.hasFDerivAt.comp w ((hqs_at.differentiableAt (by simp)).hasFDerivAt.comp w
            ((hasFDerivAt_const μ w).prodMk hid))).differentiableAt
        have heq_id : ((fun w' => proj12 (q_surf μ w')) ∘ fun p' => w_of (μ, p')) =ᶠ[𝓝 p] fun p' => p' :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp0) fun p' hp' => by
            have hq := (hdata μ hμ0 p' hp').2.1
            change proj12 (q_surf μ (w_of (μ, p'))) = p'
            rw [hq]; rfl
        have hc := (hF_d.hasFDerivAt.comp p hw_p_d.hasFDerivAt).fderiv
        rw [heq_id.fderiv_eq, fderiv_fun_id] at hc
        have hinj : Function.Injective (fderiv ℝ (fun p' => w_of (μ, p')) p) := fun a b hab => by
          have := congrArg (fderiv ℝ (fun w' => proj12 (q_surf μ w')) w) hab
          change ((fderiv ℝ (fun w' => proj12 (q_surf μ w')) w).comp
            (fderiv ℝ (fun p' => w_of (μ, p')) p)) a =
            ((fderiv ℝ (fun w' => proj12 (q_surf μ w')) w).comp
            (fderiv ℝ (fun p' => w_of (μ, p')) p)) b at this
          rwa [← hc] at this
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      have hc := (hw_p_d.hasFDerivAt.comp u hp_u_d.hasFDerivAt).fderiv
      change fderiv ℝ (χ μ) u = _ at hc
      rw [hc]
      exact hbij_w.comp hp_bij_u
    have hem_lay : embed μ 0 (layer u) = d.surface μ w := by
      change embed₀ μ 0 (Ψ_inv (μ, layer u)) = d.surface μ w
      rw [hΨi_lay, hemb_s]
    have hst_lay : step μ 0 (layer u) = layer u := by
      change Ψ (μ, step₀ μ 0 (Ψ_inv (μ, layer u))) = layer u
      rw [hΨi_lay, hst_s, hΨ_s]
    have hΨi_d_lay : HasFDerivAt (fun q => Ψ_inv (μ, q)) (fderiv ℝ (fun q => Ψ_inv (μ, q)) (layer u)) (layer u) := by
      have hat := hΨi_cd.contDiffAt (x := (μ, layer u)) (hopen_Ψi.mem_nhds ⟨hμ2, hlay_n2⟩)
      have hid : HasFDerivAt (fun q : Three => q) (ContinuousLinearMap.id ℝ Three) (layer u) := hasFDerivAt_id _
      exact ((hat.differentiableAt (by exact_mod_cast (by omega : r - 3 ≠ 0))).hasFDerivAt.comp _
        ((hasFDerivAt_const μ _).prodMk hid)).differentiableAt.hasFDerivAt
    have hΨ_d_s : HasFDerivAt (fun q => Ψ (μ, q)) (fderiv ℝ (fun q => Ψ (μ, q)) s) s := by
      have hat := hΨ_cd.contDiffAt (x := (μ, s)) (hopen_Ψ.mem_nhds
        ⟨hμ1, Metric.ball_subset_ball (min_le_left _ _) hs_q3⟩)
      have hid : HasFDerivAt (fun q : Three => q) (ContinuousLinearMap.id ℝ Three) s := hasFDerivAt_id s
      exact ((hat.differentiableAt (by exact_mod_cast (by omega : r - 3 ≠ 0))).hasFDerivAt.comp s
        ((hasFDerivAt_const μ s).prodMk hid)).differentiableAt.hasFDerivAt
    have hΨ_bij_s : Function.Bijective (fderiv ℝ (fun q => Ψ (μ, q)) s) := by
      have heq_id : ((fun q => Ψ (μ, q)) ∘ fun q => Ψ_inv (μ, q)) =ᶠ[𝓝 (layer u)] fun q => q :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hlay_n2) fun q hq =>
          (hΨi_right μ hμ2 q hq).2
      have hΨ_d' : HasFDerivAt (fun q => Ψ (μ, q)) (fderiv ℝ (fun q => Ψ (μ, q)) s) (Ψ_inv (μ, layer u)) := by
        rwa [hΨi_lay]
      have hc := (hΨ_d'.comp (layer u) hΨi_d_lay).fderiv
      rw [heq_id.fderiv_eq, fderiv_fun_id] at hc
      have hsurj : Function.Surjective (fderiv ℝ (fun q => Ψ (μ, q)) s) := fun y =>
        ⟨fderiv ℝ (fun q => Ψ_inv (μ, q)) (layer u) y, by
          change ((fderiv ℝ (fun q => Ψ (μ, q)) s).comp (fderiv ℝ (fun q => Ψ_inv (μ, q)) (layer u))) y = y
          rw [← hc]; rfl⟩
      exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    have hrg_lay : Set.range (fderiv ℝ (embed μ 0) (layer u)) = Set.range (d.proj μ w) := by
      have he0_d : HasFDerivAt (embed₀ μ 0) (fderiv ℝ (embed₀ μ 0) s) (Ψ_inv (μ, layer u)) := by
        rw [hΨi_lay]
        have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) s := hasFDerivAt_id s
        exact ((hembed_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (μ, 0, s)).hasFDerivAt.comp s
          ((hasFDerivAt_const μ s).prodMk ((hasFDerivAt_const (0 : ℝ) s).prodMk hid))).differentiableAt.hasFDerivAt
      have hc := (he0_d.comp (layer u) hΨi_d_lay).fderiv
      change fderiv ℝ (embed μ 0) (layer u) = _ at hc
      rw [hc]
      have hΨi_surj : Function.Surjective (fderiv ℝ (fun q => Ψ_inv (μ, q)) (layer u)) := by
        have heq_id : ((fun q => Ψ (μ, q)) ∘ fun q => Ψ_inv (μ, q)) =ᶠ[𝓝 (layer u)] fun q => q :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hlay_n2) fun q hq =>
            (hΨi_right μ hμ2 q hq).2
        have hΨ_d' : HasFDerivAt (fun q => Ψ (μ, q)) (fderiv ℝ (fun q => Ψ (μ, q)) s) (Ψ_inv (μ, layer u)) := by
          rwa [hΨi_lay]
        have hc2 := (hΨ_d'.comp (layer u) hΨi_d_lay).fderiv
        rw [heq_id.fderiv_eq, fderiv_fun_id] at hc2
        have hinj : Function.Injective (fderiv ℝ (fun q => Ψ_inv (μ, q)) (layer u)) := fun a b hab => by
          have := congrArg (fderiv ℝ (fun q => Ψ (μ, q)) s) hab
          change ((fderiv ℝ (fun q => Ψ (μ, q)) s).comp (fderiv ℝ (fun q => Ψ_inv (μ, q)) (layer u))) a =
            ((fderiv ℝ (fun q => Ψ (μ, q)) s).comp (fderiv ℝ (fun q => Ψ_inv (μ, q)) (layer u))) b at this
          rwa [← hc2] at this
        exact LinearMap.injective_iff_surjective.mp hinj
      rw [ContinuousLinearMap.coe_comp, Set.range_comp, hΨi_surj.range_eq, Set.image_univ, hrg_s]
    have hstep_dy : fderiv ℝ (step μ 0) (layer u) (0, 1, 0) - (0, 1, 0) = (b u.1, 0, 0) := by
      set DΨ := fderiv ℝ (fun q => Ψ (μ, q)) s
      set DΨi := fderiv ℝ (fun q => Ψ_inv (μ, q)) (layer u)
      set L_s := fderiv ℝ (step₀ μ 0) s
      set DΘ := fderiv ℝ (fun p' => Θ (μ, p')) p
      set Dh := fderiv ℝ (fun p' => h_S (μ, p')) p
      have hΨ_d' : HasFDerivAt (fun q => Ψ (μ, q)) DΨ (Ψ_inv (μ, layer u)) := by rwa [hΨi_lay]
      have hcomp_id : DΨ.comp DΨi = ContinuousLinearMap.id ℝ Three := by
        have heq : ((fun q => Ψ (μ, q)) ∘ fun q => Ψ_inv (μ, q)) =ᶠ[𝓝 (layer u)] fun q => q :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hlay_n2) fun q hq =>
            (hΨi_right μ hμ2 q hq).2
        have hc := (hΨ_d'.comp (layer u) hΨi_d_lay).fderiv
        rw [heq.fderiv_eq, fderiv_fun_id] at hc
        exact hc.symm
      have hst0_d : HasFDerivAt (step₀ μ 0) L_s (Ψ_inv (μ, layer u)) := by
        rw [hΨi_lay]
        have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) s := hasFDerivAt_id s
        exact ((hstep_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (μ, 0, s)).hasFDerivAt.comp s
          ((hasFDerivAt_const μ s).prodMk ((hasFDerivAt_const (0 : ℝ) s).prodMk hid))).differentiableAt.hasFDerivAt
      have hstep_fd : fderiv ℝ (step μ 0) (layer u) = DΨ.comp (L_s.comp DΨi) := by
        have hΨ_d'' : HasFDerivAt (fun q => Ψ (μ, q)) DΨ (step₀ μ 0 (Ψ_inv (μ, layer u))) := by
          rw [hΨi_lay, hst_s]; exact hΨ_d_s
        exact (hΨ_d''.comp (layer u) (hst0_d.comp (layer u) hΨi_d_lay)).fderiv
      -- `DΨ` on vertical direction `e₃ = (0, 0, 1)`
      have hDΨ_e3 : DΨ (0, 0, 1) = (0, a_x (μ, u) / b u.1, -(q_z (μ, u) / b u.1)) := by
        have hline : HasDerivAt (fun τ : ℝ => Ψ (μ, (p.1, p.2, h_S (μ, p) + τ)))
            (0, a_x (μ, u) / b u.1, -(q_z (μ, u) / b u.1)) 0 := by
          have h1 : ∀ τ : ℝ, Ψ (μ, (p.1, p.2, h_S (μ, p) + τ)) =
              (u.1, τ * (a_x (μ, u) / b u.1) - u.1 ^ 2 / 2, u.2 - τ * (q_z (μ, u) / b u.1)) := fun τ => by
            change ((Θ (μ, p)).1, (h_S (μ, p) + τ - h_S (μ, p)) * (a_x (μ, Θ (μ, p)) / b (Θ (μ, p)).1) -
              (Θ (μ, p)).1 ^ 2 / 2, (Θ (μ, p)).2 - (h_S (μ, p) + τ - h_S (μ, p)) * (q_z (μ, Θ (μ, p)) / b (Θ (μ, p)).1)) = _
            rw [hΘp, add_sub_cancel_left]
          have heq_f : (fun τ : ℝ => Ψ (μ, (p.1, p.2, h_S (μ, p) + τ))) =
              fun τ => (u.1, τ * (a_x (μ, u) / b u.1) - u.1 ^ 2 / 2, u.2 - τ * (q_z (μ, u) / b u.1)) :=
            funext h1
          rw [heq_f]
          have hd1 : HasDerivAt (fun _ : ℝ => u.1) 0 0 := hasDerivAt_const 0 u.1
          have hd2 : HasDerivAt (fun τ : ℝ => τ * (a_x (μ, u) / b u.1) - u.1 ^ 2 / 2) (a_x (μ, u) / b u.1) 0 := by
            have h := ((hasDerivAt_id' 0).mul_const (a_x (μ, u) / b u.1)).sub_const (u.1 ^ 2 / 2)
            rwa [one_mul] at h
          have hd3 : HasDerivAt (fun τ : ℝ => u.2 - τ * (q_z (μ, u) / b u.1)) (-(q_z (μ, u) / b u.1)) 0 := by
            have h := (((hasDerivAt_id' 0).mul_const (q_z (μ, u) / b u.1)).neg.const_add u.2).congr_of_eventuallyEq
              (Eventually.of_forall fun τ => (sub_eq_add_neg u.2 _))
            rwa [one_mul] at h
          exact (HasFDerivAt.hasDerivAt (hd1.hasFDerivAt.prodMk (hd2.hasFDerivAt.prodMk hd3.hasFDerivAt))).congr_deriv
            (by ext <;> simp)
        have hin1 : HasDerivAt (fun _ : ℝ => p.1) 0 0 := hasDerivAt_const 0 p.1
        have hin2 : HasDerivAt (fun _ : ℝ => p.2) 0 0 := hasDerivAt_const 0 p.2
        have hin3 : HasDerivAt (fun τ : ℝ => h_S (μ, p) + τ) 1 0 :=
          (hasDerivAt_id' 0).const_add (h_S (μ, p))
        have hin : HasDerivAt (fun τ : ℝ => (p.1, p.2, h_S (μ, p) + τ)) (0, 0, 1) 0 :=
          (HasFDerivAt.hasDerivAt (hin1.hasFDerivAt.prodMk (hin2.hasFDerivAt.prodMk hin3.hasFDerivAt))).congr_deriv
            (by ext <;> simp)
        have hΨ_d_s' : HasFDerivAt (fun q => Ψ (μ, q)) DΨ (p.1, p.2, h_S (μ, p) + 0) := by
          simpa [add_zero] using hΨ_d_s
        change HasDerivAt ((fun q => Ψ (μ, q)) ∘ fun τ : ℝ => (p.1, p.2, h_S (μ, p) + τ)) _ 0 at hline
        exact (hΨ_d_s'.comp_hasDerivAt 0 hin).unique hline
      -- `DΨ` and `L_s` on tangent vectors `(dp.1, dp.2, Dh dp)`
      have hhS_p_d : HasFDerivAt (fun p' => h_S (μ, p')) Dh p := by
        have hat := hhS_cd.contDiffAt (x := (μ, p)) (hopen_dp.mem_nhds ⟨hμ0, hp0⟩)
        have hid : HasFDerivAt (fun p' : Plane => p') (ContinuousLinearMap.id ℝ Plane) p := hasFDerivAt_id p
        exact ((hat.differentiableAt (by exact_mod_cast (by omega : r ≠ 0))).hasFDerivAt.comp p
          ((hasFDerivAt_const μ p).prodMk hid)).differentiableAt.hasFDerivAt
      have hDΨ_tan : ∀ dp : Plane, DΨ (dp.1, dp.2, Dh dp) = ((DΘ dp).1, -u.1 * (DΘ dp).1, (DΘ dp).2) := fun dp => by
        have hline : HasFDerivAt (fun p' : Plane => Ψ (μ, (p'.1, p'.2, h_S (μ, p'))))
            (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp DΘ).prod
              ((((-u.1) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp DΘ)).prod
                ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp DΘ))) p := by
          have heq_f : (fun p' : Plane => Ψ (μ, (p'.1, p'.2, h_S (μ, p')))) =ᶠ[𝓝 p]
              fun p' => ((Θ (μ, p')).1, -(Θ (μ, p')).1 ^ 2 / 2, (Θ (μ, p')).2) :=
            Eventually.of_forall fun p' => by
              change ((Θ (μ, p')).1, (h_S (μ, p') - h_S (μ, p')) * _ - (Θ (μ, p')).1 ^ 2 / 2,
                (Θ (μ, p')).2 - (h_S (μ, p') - h_S (μ, p')) * _) = _
              rw [sub_self, zero_mul, zero_mul, zero_sub, sub_zero]
              exact Prod.ext rfl (Prod.ext (neg_div _ _).symm rfl)
          have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hΘ_p_d.hasFDerivAt)
          have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hΘ_p_d.hasFDerivAt)
          have hmid : HasFDerivAt (fun p' : Plane => -(Θ (μ, p')).1 ^ 2 / 2)
              ((-u.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp DΘ)) p :=
            (((h1.pow 2).neg.mul_const (1 / 2 : ℝ)).congr_of_eventuallyEq
              (Eventually.of_forall fun p' => div_eq_mul_one_div _ _)).congr_fderiv
              (ContinuousLinearMap.ext fun v => by
                simp only [smul_apply, neg_apply,
                  ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
                  Function.comp_apply, smul_eq_mul, hΘp]
                ring)
          exact (h1.prodMk (hmid.prodMk h2)).congr_of_eventuallyEq heq_f
        have hs_d : HasFDerivAt (fun p' : Plane => (p'.1, p'.2, h_S (μ, p')))
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod Dh)) p :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk hhS_p_d)
        change HasFDerivAt ((fun q => Ψ (μ, q)) ∘ fun p' : Plane => (p'.1, p'.2, h_S (μ, p'))) _ p at hline
        exact congrArg (fun T : Plane →L[ℝ] Three => T dp) ((hΨ_d_s.comp p hs_d).unique hline)
      have hLs_tan : ∀ dp : Plane, L_s (dp.1, dp.2, Dh dp) = (dp.1, dp.2, Dh dp) := fun dp => by
        have heq_f : (step₀ μ 0 ∘ fun p' : Plane => (p'.1, p'.2, h_S (μ, p'))) =ᶠ[𝓝 p]
            fun p' => (p'.1, p'.2, h_S (μ, p')) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp0) fun p' hp' =>
            (hdata μ hμ0 p' hp').2.2.2.2.2.2.2.1
        have hs_d : HasFDerivAt (fun p' : Plane => (p'.1, p'.2, h_S (μ, p')))
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod Dh)) p :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk hhS_p_d)
        have hst_d' : HasFDerivAt (step₀ μ 0) L_s (p.1, p.2, h_S (μ, p)) := by
          have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) s := hasFDerivAt_id s
          exact ((hstep_cd.differentiable (by exact_mod_cast (by omega : r ≠ 0)) (μ, 0, s)).hasFDerivAt.comp s
            ((hasFDerivAt_const μ s).prodMk ((hasFDerivAt_const (0 : ℝ) s).prodMk hid))).differentiableAt.hasFDerivAt
        exact congrArg (fun T : Plane →L[ℝ] Three => T dp) (((hst_d'.comp p hs_d).congr_of_eventuallyEq heq_f.symm).unique hs_d)
      -- Compute `DΨi (0, 1, 0)` and `DΨ (v (μ, p))`
      obtain ⟨dp₀, hdp₀⟩ := hΘ_bij_p.2 (0, q_z (μ, u) / b u.1)
      have hDΨ_comb : DΨ ((0, 0, 1) + (dp₀.1, dp₀.2, Dh dp₀)) = (a_x (μ, u) / b u.1) • (0, 1, 0) := by
        rw [map_add, hDΨ_e3, hDΨ_tan dp₀, hdp₀]
        ext <;> simp
      have hDΨi_e2 : DΨi (0, 1, 0) = (b u.1 / a_x (μ, u)) • ((0, 0, 1) + (dp₀.1, dp₀.2, Dh dp₀)) := by
        apply hΨ_bij_s.1
        have hL : DΨ (DΨi (0, 1, 0)) = (0, 1, 0) := by
          change (DΨ.comp DΨi) (0, 1, 0) = (0, 1, 0); rw [hcomp_id]; rfl
        rw [hL, map_smul, hDΨ_comb, smul_smul,
          show b u.1 / a_x (μ, u) * (a_x (μ, u) / b u.1) = 1 by field_simp [hax_ne, (b_pos u.1).ne'],
          one_smul]
      have hDΨ_v : DΨ (v (μ, p)) = (a_x (μ, u), 0, 0) := by
        set vp : Plane := ((v (μ, p)).1, (v (μ, p)).2.1)
        set dt_v : ℝ := (v (μ, p)).2.2 - Dh vp
        have hsp_v : v (μ, p) = (vp.1, vp.2, Dh vp) + dt_v • (0, 0, 1) := by
          refine Prod.ext (by simp [vp]) (Prod.ext (by simp [vp]) (by simp [dt_v]))
        have hDΘ_vp : DΘ vp = (a_x (μ, u), u.1 * q_z (μ, u)) := by
          have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hΘ_p_d.hasFDerivAt).fderiv
          have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hΘ_p_d.hasFDerivAt).fderiv
          refine Prod.ext ?_ ?_
          · have := congrArg (fun T : Plane →L[ℝ] ℝ => T vp) h1; exact this.symm.trans hdx_v_eq
          · have := congrArg (fun T : Plane →L[ℝ] ℝ => T vp) h2; exact this.symm.trans hdz_v_eq
        have hdt_eq : dt_v = u.1 * b u.1 := by
          rw [show dt_v = d.ν μ (w_of (μ, p)) - 1 from hdt_v, mul_b u.1, ← hlog_ν, Real.exp_log hν_pos]
        rw [hsp_v, map_add, map_smul, hDΨ_tan vp, hDΨ_e3, hDΘ_vp, hdt_eq]
        refine Prod.ext (by simp) (Prod.ext ?_ ?_)
        · change -u.1 * a_x (μ, u) + u.1 * b u.1 * (a_x (μ, u) / b u.1) = 0
          rw [mul_assoc, mul_div_cancel₀ _ (b_pos u.1).ne']; ring
        · change u.1 * q_z (μ, u) + u.1 * b u.1 * -(q_z (μ, u) / b u.1) = 0
          rw [mul_neg, mul_assoc, mul_div_cancel₀ _ (b_pos u.1).ne']; ring
      have hL_e2 : DΨ (L_s (DΨi (0, 1, 0)) - DΨi (0, 1, 0)) = (b u.1, 0, 0) := by
        rw [hDΨi_e2, map_smul, map_add, hLs_tan dp₀, ← smul_sub,
          show (L_s (0, 0, 1) + (dp₀.1, dp₀.2, Dh dp₀)) - ((0, 0, 1) + (dp₀.1, dp₀.2, Dh dp₀)) =
            L_s (0, 0, 1) - (0, 0, 1) by abel,
          ← hv_eq, map_smul, hDΨ_v]
        refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
        change b u.1 / a_x (μ, u) * a_x (μ, u) = b u.1
        exact div_mul_cancel₀ _ hax_ne
      rw [hstep_fd]
      change DΨ (L_s (DΨi (0, 1, 0))) - (0, 1, 0) = (b u.1, 0, 0)
      have hDΨ_DΨi : DΨ (DΨi (0, 1, 0)) = (0, 1, 0) := by
        change (DΨ.comp DΨi) (0, 1, 0) = (0, 1, 0); rw [hcomp_id]; rfl
      rw [show DΨ (L_s (DΨi (0, 1, 0))) - (0, 1, 0) = DΨ (L_s (DΨi (0, 1, 0))) - DΨ (DΨi (0, 1, 0)) by
        rw [hDΨ_DΨi], ← map_sub]
      exact hL_e2
    exact ⟨hχ_cd, hχ_bij, hν_cd, hsp_s, hem_lay, hst_lay, hlog_ν, hrg_lay, hstep_dy⟩

/-! ### 8. Stage 3: Normal-form expansion (2.6) via Hadamard division -/

private lemma exists_step_expansion {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {μ₀ : Λ} {r : ℕ} (hr : 6 ≤ r)
    {δ_μ ε_ext r_box δ_u : ℝ}
    (_hδμ : 0 < δ_μ) (hε_ext : 0 < ε_ext) (hr_box : 0 < r_box) (hδu : 0 < δ_u)
    {step : Λ → ℝ → Three → Three}
    (hstep_cd : ContDiffOn ℝ (r - 3 : ℕ) (fun p : Λ × ℝ × Three => step p.1 p.2.1 p.2.2)
      (Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε_ext) ε_ext ×ˢ Metric.ball 0 r_box)))
    (hlay_step : ∀ μ ∈ Metric.ball μ₀ δ_μ, ∀ u ∈ Metric.ball (0 : Plane) δ_u,
      layer u ∈ Metric.ball (0 : Three) r_box ∧
      step μ 0 (layer u) = layer u ∧
      fderiv ℝ (step μ 0) (layer u) (0, 1, 0) - (0, 1, 0) = (b u.1, 0, 0)) :
    ∃ (r_box' : ℝ) (quadratic : Λ → Three → Three) (coeff : Λ → ℝ → Three → Three),
      0 < r_box' ∧ r_box' ≤ r_box ∧
      (∀ u : Plane, layer u ∈ Metric.ball (0 : Three) r_box' → u ∈ Metric.ball (0 : Plane) δ_u) ∧
      ContDiffOn ℝ (r - 5 : ℕ) (fun p : Λ × Three => quadratic p.1 p.2)
        (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 r_box') ∧
      ContDiffOn ℝ (r - 4 : ℕ) (fun p : Λ × ℝ × Three => coeff p.1 p.2.1 p.2.2)
        (Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε_ext) ε_ext ×ˢ Metric.ball 0 r_box')) ∧
      ∀ μ ∈ Metric.ball μ₀ δ_μ, ∀ ε ∈ Ioo (-ε_ext) ε_ext, ∀ q ∈ Metric.ball (0 : Three) r_box',
        step μ ε q - q = (b q.1 * ζ q, 0, 0) + (ζ q) ^ 2 • quadratic μ q + ε • coeff μ ε q := by
  -- Coordinate change `Φ_ζ ((x, z), ζ_v) = (x, ζ_v - x²/2, z)` so `ζ (Φ_ζ) = ζ_v`
  let Φ_ζ : Plane × ℝ → Three := fun w => (w.1.1, w.2 - w.1.1 ^ 2 / 2, w.1.2)
  have hΦζ_cd : ContDiff ℝ ∞ Φ_ζ :=
    contDiff_fst.fst.prodMk ((contDiff_snd.sub ((contDiff_fst.fst.pow 2).div_const 2)).prodMk contDiff_fst.snd)
  -- Pick `δ_u1, δ_ζ1` so `Φ_ζ (u, ζ_v) ∈ ball 0 r_box`
  set δ_u1 : ℝ := min δ_u (min (r_box / 2) 1)
  set δ_ζ1 : ℝ := min (r_box / 4) (1 / 4)
  have hδu1 : 0 < δ_u1 := lt_min hδu (lt_min (half_pos hr_box) zero_lt_one)
  have hδζ1 : 0 < δ_ζ1 := lt_min (by linarith only [hr_box]) (by norm_num)
  have hΦζ_in : ∀ u ∈ Metric.ball (0 : Plane) δ_u1, ∀ ζ_v ∈ Ioo (-δ_ζ1) δ_ζ1,
      Φ_ζ (u, ζ_v) ∈ Metric.ball (0 : Three) r_box := fun u hu ζ_v hζ => by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def]
    have hu_n : ‖u‖ < δ_u1 := by rwa [← dist_zero_right]
    have hu1 : |u.1| < min (r_box / 2) 1 :=
      (norm_fst_le u).trans_lt (hu_n.trans_le (min_le_right _ _))
    have hu2 : |u.2| < r_box / 2 :=
      (norm_snd_le u).trans_lt (hu_n.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hζ_a : |ζ_v| < r_box / 4 := (abs_lt.mpr hζ).trans_le (min_le_left _ _)
    have hsq : u.1 ^ 2 / 2 < r_box / 4 := by
      have h1 : |u.1| < r_box / 2 := hu1.trans_le (min_le_left _ _)
      have h2 : |u.1| < 1 := hu1.trans_le (min_le_right _ _)
      have hmul : |u.1| * |u.1| < r_box / 2 := by nlinarith only [abs_nonneg u.1, h1, h2]
      have : u.1 ^ 2 = |u.1| * |u.1| := by rw [← sq, sq_abs]
      linarith only [hmul, this]
    refine max_lt (by simpa [Real.norm_eq_abs] using (hu1.trans_le (min_le_left _ _)).trans (half_lt_self hr_box))
      (max_lt ?_ (by simpa [Real.norm_eq_abs] using hu2.trans (half_lt_self hr_box)))
    rw [Real.norm_eq_abs]
    have htri := abs_sub ζ_v (u.1 ^ 2 / 2)
    have hpos_sq : |u.1 ^ 2 / 2| = u.1 ^ 2 / 2 := abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2))
    rw [hpos_sq] at htri
    linarith only [htri, hζ_a, hsq, hr_box]
  have hopen_U1 : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u1) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hopen_S : IsOpen (Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε_ext) ε_ext ×ˢ Metric.ball (0 : Three) r_box)) :=
    Metric.isOpen_ball.prod (isOpen_Ioo.prod Metric.isOpen_ball)
  -- Remainder at `ε = 0`: `R₀((μ, u), ζ_v) = step μ 0 (Φ_ζ (u, ζ_v)) - Φ_ζ (u, ζ_v) - ζ_v • (b u.1, 0, 0)`
  let R₀ : (Λ × Plane) × ℝ → Three := fun w =>
    step w.1.1 0 (Φ_ζ (w.1.2, w.2)) - Φ_ζ (w.1.2, w.2) - (w.2 * b w.1.2.1, 0, 0)
  have hR₀_cd : ContDiffOn ℝ (r - 3 : ℕ) R₀
      ((Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_u1) ×ˢ Ioo (-δ_ζ1) δ_ζ1) := fun w hw => by
    have hmem : (w.1.1, (0 : ℝ), Φ_ζ (w.1.2, w.2)) ∈
        Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε_ext) ε_ext ×ˢ Metric.ball (0 : Three) r_box) :=
      ⟨hw.1.1, ⟨neg_lt_zero.mpr hε_ext, hε_ext⟩, hΦζ_in w.1.2 hw.1.2 w.2 hw.2⟩
    have hst_at := hstep_cd.contDiffAt (x := (w.1.1, (0 : ℝ), Φ_ζ (w.1.2, w.2))) (hopen_S.mem_nhds hmem)
    have hφ_at : ContDiffAt ℝ (r - 3 : ℕ) (fun z : (Λ × Plane) × ℝ => Φ_ζ (z.1.2, z.2)) w :=
      (hΦζ_cd.of_le (by simp : ((r - 3 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp w
        (contDiffAt_fst.snd.prodMk contDiffAt_snd)
    have hlin_at : ContDiffAt ℝ (r - 3 : ℕ) (fun z : (Λ × Plane) × ℝ => (z.2 * b z.1.2.1, (0 : ℝ), (0 : ℝ))) w :=
      (contDiffAt_snd.mul ((b_contDiff.of_le (by simp : ((r - 3 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp
        w contDiffAt_fst.snd.fst)).prodMk (contDiffAt_const.prodMk contDiffAt_const)
    exact (((hst_at.comp w (contDiffAt_fst.fst.prodMk (contDiffAt_const.prodMk hφ_at))).sub hφ_at).sub
      hlin_at).contDiffWithinAt
  have hR₀_zero : ∀ p ∈ Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u1, R₀ (p, 0) = 0 := fun p hp => by
    have hu : p.2 ∈ Metric.ball (0 : Plane) δ_u := Metric.ball_subset_ball (min_le_left _ _) hp.2
    have hφ0 : Φ_ζ (p.2, 0) = layer p.2 := by
      change (p.2.1, 0 - p.2.1 ^ 2 / 2, p.2.2) = (p.2.1, -p.2.1 ^ 2 / 2, p.2.2)
      rw [zero_sub, neg_div]
    change step p.1 0 (Φ_ζ (p.2, 0)) - Φ_ζ (p.2, 0) - (0 * b p.2.1, 0, 0) = 0
    rw [hφ0, (hlay_step p.1 hp.1 p.2 hu).2.1, sub_self, zero_mul]
    simp
  let Q₁ : (Λ × Plane) × ℝ → Three := hadamardDiv R₀
  have hQ₁_cd : ContDiffOn ℝ (r - 4 : ℕ) Q₁
      ((Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_u1) ×ˢ Ioo (-δ_ζ1) δ_ζ1) := by
    have hcast : ((r - 4 : ℕ) + 1 : ℕ) = r - 3 := by omega
    exact hadamardDiv_contDiffOn hopen_U1 hδζ1 (by rwa [hcast])
  have hQ₁_mul : ∀ w ∈ (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u1) ×ˢ Ioo (-δ_ζ1) δ_ζ1,
      R₀ w = w.2 • Q₁ w := fun w hw =>
    hadamardDiv_mul hopen_U1 hδζ1
      (hR₀_cd.of_le (by exact_mod_cast (by omega : 1 ≤ r - 3))) hR₀_zero hw
  have hQ₁_zero : ∀ p ∈ Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u1, Q₁ (p, 0) = 0 := fun p hp => by
    have hu : p.2 ∈ Metric.ball (0 : Plane) δ_u := Metric.ball_subset_ball (min_le_left _ _) hp.2
    obtain ⟨hlay_b, _, hdy⟩ := hlay_step p.1 hp.1 p.2 hu
    have hst_d : HasFDerivAt (step p.1 0) (fderiv ℝ (step p.1 0) (layer p.2)) (layer p.2) := by
      have hmem : (p.1, (0 : ℝ), layer p.2) ∈
          Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε_ext) ε_ext ×ˢ Metric.ball (0 : Three) r_box) :=
        ⟨hp.1, ⟨neg_lt_zero.mpr hε_ext, hε_ext⟩, hlay_b⟩
      have hat := (hstep_cd.contDiffAt (x := (p.1, (0 : ℝ), layer p.2)) (hopen_S.mem_nhds hmem)).differentiableAt
        (by exact_mod_cast (by omega : r - 3 ≠ 0))
      have hid : HasFDerivAt (fun x : Three => x) (ContinuousLinearMap.id ℝ Three) (layer p.2) := hasFDerivAt_id _
      have harg : HasFDerivAt (fun x : Three => (p.1, (0 : ℝ), x)) _ (layer p.2) :=
        (hasFDerivAt_const p.1 _).prodMk ((hasFDerivAt_const (0 : ℝ) _).prodMk hid)
      exact (hat.hasFDerivAt.comp (layer p.2) harg).differentiableAt.hasFDerivAt
    have hline_R : HasDerivAt (fun τ : ℝ => R₀ (p, τ)) 0 0 := by
      have hφ_eq : ∀ τ : ℝ, Φ_ζ (p.2, τ) = layer p.2 + τ • (0, 1, 0) := fun τ => by
        refine Prod.ext (by simp [Φ_ζ, layer]) (Prod.ext (by change τ - p.2.1 ^ 2 / 2 = -p.2.1 ^ 2 / 2 + τ * 1; ring)
          (by simp [Φ_ζ, layer]))
      have hφ_d : HasDerivAt (fun τ : ℝ => Φ_ζ (p.2, τ)) (0, 1, 0) 0 := by
        rw [funext hφ_eq]
        exact (((hasDerivAt_id' 0).smul_const ((0 : ℝ), (1 : ℝ), (0 : ℝ))).const_add (layer p.2)).congr_deriv
          (by simp)
      have hst_line : HasDerivAt (fun τ : ℝ => step p.1 0 (Φ_ζ (p.2, τ)))
          (fderiv ℝ (step p.1 0) (layer p.2) (0, 1, 0)) 0 := by
        have hst_d' : HasFDerivAt (step p.1 0) (fderiv ℝ (step p.1 0) (layer p.2)) (Φ_ζ (p.2, 0)) := by
          rw [hφ_eq 0, zero_smul, add_zero]; exact hst_d
        exact hst_d'.comp_hasDerivAt 0 hφ_d
      have hlin_d : HasDerivAt (fun τ : ℝ => (τ * b p.2.1, (0 : ℝ), (0 : ℝ))) (b p.2.1, 0, 0) 0 := by
        have h1 : HasDerivAt (fun τ : ℝ => τ * b p.2.1) (b p.2.1) 0 := by
          have := (hasDerivAt_id' 0).mul_const (b p.2.1); rwa [one_mul] at this
        have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
        exact (HasFDerivAt.hasDerivAt (h1.hasFDerivAt.prodMk (h2.hasFDerivAt.prodMk h2.hasFDerivAt))).congr_deriv
          (by ext <;> simp)
      exact ((hst_line.sub hφ_d).sub hlin_d).congr_deriv (by rw [hdy, sub_self])
    have hR₀_d : HasDerivAt (fun τ : ℝ => R₀ (p, τ)) (fderiv ℝ R₀ (p, 0) (0, 1)) 0 := by
      have hmem : (p, (0 : ℝ)) ∈ (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u1) ×ˢ Ioo (-δ_ζ1) δ_ζ1 :=
        ⟨hp, neg_lt_zero.mpr hδζ1, hδζ1⟩
      have hd := ((hR₀_cd.contDiffAt (x := (p, 0)) ((hopen_U1.prod isOpen_Ioo).mem_nhds hmem)).differentiableAt
        (by exact_mod_cast (by omega : r - 3 ≠ 0))).hasFDerivAt
      have h1 : HasDerivAt (fun _ : ℝ => p) 0 0 := hasDerivAt_const 0 p
      have h2 : HasDerivAt (fun τ : ℝ => τ) 1 0 := hasDerivAt_id' 0
      have hin : HasDerivAt (fun τ : ℝ => (p, τ)) (0, 1) 0 :=
        (HasFDerivAt.hasDerivAt (h1.hasFDerivAt.prodMk h2.hasFDerivAt)).congr_deriv (by ext <;> simp)
      exact hd.comp_hasDerivAt 0 hin
    rw [show Q₁ (p, 0) = hadamardDiv R₀ (p, 0) from rfl, hadamardDiv_zero]
    exact hR₀_d.unique hline_R
  let Q₂ : (Λ × Plane) × ℝ → Three := hadamardDiv Q₁
  have hQ₂_cd : ContDiffOn ℝ (r - 5 : ℕ) Q₂
      ((Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 δ_u1) ×ˢ Ioo (-δ_ζ1) δ_ζ1) := by
    have hcast : ((r - 5 : ℕ) + 1 : ℕ) = r - 4 := by omega
    exact hadamardDiv_contDiffOn hopen_U1 hδζ1 (by rwa [hcast])
  have hQ₂_mul : ∀ w ∈ (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u1) ×ˢ Ioo (-δ_ζ1) δ_ζ1,
      Q₁ w = w.2 • Q₂ w := fun w hw =>
    hadamardDiv_mul hopen_U1 hδζ1
      (hQ₁_cd.of_le (by exact_mod_cast (by omega : 1 ≤ r - 4))) hQ₁_zero hw
  -- Choose `r_box'` so `q ∈ ball 0 r_box'` gives `base q ∈ ball 0 δ_u1` and `ζ q ∈ Ioo (-δ_ζ1) δ_ζ1`
  set r_box' : ℝ := min (min r_box δ_u1) (min (δ_ζ1 / 2) 1)
  have hr_box' : 0 < r_box' := lt_min (lt_min hr_box hδu1) (lt_min (half_pos hδζ1) zero_lt_one)
  have hbox'_le : r_box' ≤ r_box := (min_le_left _ _).trans (min_le_left _ _)
  have hq_base : ∀ q ∈ Metric.ball (0 : Three) r_box', base q ∈ Metric.ball (0 : Plane) δ_u1 := fun q hq => by
    have hqn : ‖q‖ < r_box' := by rwa [← dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt ((norm_fst_le q).trans_lt (hqn.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
      (((norm_snd_le q.2).trans (norm_snd_le q)).trans_lt (hqn.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  have hq_ζ : ∀ q ∈ Metric.ball (0 : Three) r_box', ζ q ∈ Ioo (-δ_ζ1) δ_ζ1 := fun q hq => by
    have hqn : ‖q‖ < r_box' := by rwa [← dist_zero_right]
    have h1 : |q.1| < min (δ_ζ1 / 2) 1 :=
      (norm_fst_le q).trans_lt (hqn.trans_le (min_le_right _ _))
    have h2 : |q.2.1| < δ_ζ1 / 2 :=
      ((norm_fst_le q.2).trans (norm_snd_le q)).trans_lt (hqn.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hsq : q.1 ^ 2 / 2 < δ_ζ1 / 2 := by
      have ha := h1.trans_le (min_le_left _ _)
      have hb := h1.trans_le (min_le_right _ _)
      have : q.1 ^ 2 = |q.1| * |q.1| := by rw [← sq, sq_abs]
      nlinarith only [abs_nonneg q.1, ha, hb, this]
    refine abs_lt.mp ?_
    have htri := abs_add_le q.2.1 (q.1 ^ 2 / 2)
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2))] at htri
    change |q.2.1 + q.1 ^ 2 / 2| < δ_ζ1
    linarith only [htri, h2, hsq]
  -- Define `quadratic` and `coeff`
  let quadratic : Λ → Three → Three := fun μ q => Q₂ ((μ, base q), ζ q)
  let R_ε : (Λ × Three) × ℝ → Three := fun w =>
    (step w.1.1 w.2 w.1.2 - w.1.2) - (step w.1.1 0 w.1.2 - w.1.2)
  let coeff : Λ → ℝ → Three → Three := fun μ ε q => hadamardDiv R_ε ((μ, q), ε)
  have hζ_cd : ContDiff ℝ ∞ ζ :=
    contDiff_snd.fst.add ((contDiff_fst.pow 2).div_const 2)
  have hbase_cd : ContDiff ℝ ∞ base := contDiff_fst.prodMk contDiff_snd.snd
  have hquad_cd : ContDiffOn ℝ (r - 5 : ℕ) (fun p : Λ × Three => quadratic p.1 p.2)
      (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 r_box') := fun p hp => by
    have hmem : ((p.1, base p.2), ζ p.2) ∈
        (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u1) ×ˢ Ioo (-δ_ζ1) δ_ζ1 :=
      ⟨⟨hp.1, hq_base p.2 hp.2⟩, hq_ζ p.2 hp.2⟩
    have hat := hQ₂_cd.contDiffAt (x := ((p.1, base p.2), ζ p.2)) ((hopen_U1.prod isOpen_Ioo).mem_nhds hmem)
    have harg : ContDiffAt ℝ (r - 5 : ℕ) (fun w : Λ × Three => ((w.1, base w.2), ζ w.2)) p :=
      (contDiffAt_fst.prodMk ((hbase_cd.of_le (by simp : ((r - 5 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp
        p contDiffAt_snd)).prodMk
        ((hζ_cd.of_le (by simp : ((r - 5 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp p contDiffAt_snd)
    exact (hat.comp p harg).contDiffWithinAt
  have hopen_U2 : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Three) r_box') :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hRε_cd : ContDiffOn ℝ (r - 3 : ℕ) R_ε
      ((Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 r_box') ×ˢ Ioo (-ε_ext) ε_ext) := fun w hw => by
    have hmem1 : (w.1.1, w.2, w.1.2) ∈
        Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε_ext) ε_ext ×ˢ Metric.ball (0 : Three) r_box) :=
      ⟨hw.1.1, hw.2, Metric.ball_subset_ball hbox'_le hw.1.2⟩
    have hmem0 : (w.1.1, (0 : ℝ), w.1.2) ∈
        Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε_ext) ε_ext ×ˢ Metric.ball (0 : Three) r_box) :=
      ⟨hw.1.1, ⟨neg_lt_zero.mpr hε_ext, hε_ext⟩, Metric.ball_subset_ball hbox'_le hw.1.2⟩
    have h1 := hstep_cd.contDiffAt (x := (w.1.1, w.2, w.1.2)) (hopen_S.mem_nhds hmem1)
    have h0 := hstep_cd.contDiffAt (x := (w.1.1, (0 : ℝ), w.1.2)) (hopen_S.mem_nhds hmem0)
    exact (((h1.comp w (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))).sub
      contDiffAt_fst.snd).sub
      ((h0.comp w (contDiffAt_fst.fst.prodMk (contDiffAt_const.prodMk contDiffAt_fst.snd))).sub
        contDiffAt_fst.snd)).contDiffWithinAt
  have hcoeff_swap : ContDiffOn ℝ (r - 4 : ℕ) (hadamardDiv R_ε)
      ((Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 r_box') ×ˢ Ioo (-ε_ext) ε_ext) := by
    have hcast : ((r - 4 : ℕ) + 1 : ℕ) = r - 3 := by omega
    exact hadamardDiv_contDiffOn hopen_U2 hε_ext (by rwa [hcast])
  have hcoeff_cd : ContDiffOn ℝ (r - 4 : ℕ) (fun p : Λ × ℝ × Three => coeff p.1 p.2.1 p.2.2)
      (Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε_ext) ε_ext ×ˢ Metric.ball 0 r_box')) := fun p hp => by
    have hmem : ((p.1, p.2.2), p.2.1) ∈
        (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Three) r_box') ×ˢ Ioo (-ε_ext) ε_ext :=
      ⟨⟨hp.1, hp.2.2⟩, hp.2.1⟩
    have hat := hcoeff_swap.contDiffAt (x := ((p.1, p.2.2), p.2.1)) ((hopen_U2.prod isOpen_Ioo).mem_nhds hmem)
    exact (hat.comp p ((contDiffAt_fst.prodMk contDiffAt_snd.snd).prodMk contDiffAt_snd.fst)).contDiffWithinAt
  have hlay_u : ∀ u : Plane, layer u ∈ Metric.ball (0 : Three) r_box' → u ∈ Metric.ball (0 : Plane) δ_u :=
    fun u hu => Metric.ball_subset_ball (min_le_left _ _) (hq_base (layer u) hu)
  refine ⟨r_box', quadratic, coeff, hr_box', hbox'_le, hlay_u, hquad_cd, hcoeff_cd, ?_⟩
  intro μ hμ ε hε q hq
  have hmem_ζ : ((μ, base q), ζ q) ∈
      (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Plane) δ_u1) ×ˢ Ioo (-δ_ζ1) δ_ζ1 :=
    ⟨⟨hμ, hq_base q hq⟩, hq_ζ q hq⟩
  have hφ_q : Φ_ζ (base q, ζ q) = q := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change q.2.1 + q.1 ^ 2 / 2 - q.1 ^ 2 / 2 = q.2.1; ring
  have h0_exp : step μ 0 q - q = (b q.1 * ζ q, 0, 0) + (ζ q) ^ 2 • quadratic μ q := by
    have h1 := hQ₁_mul ((μ, base q), ζ q) hmem_ζ
    have h2 := hQ₂_mul ((μ, base q), ζ q) hmem_ζ
    rw [h2, smul_smul, ← sq] at h1
    have hR : R₀ ((μ, base q), ζ q) = step μ 0 q - q - (b q.1 * ζ q, 0, 0) := by
      change step μ 0 (Φ_ζ (base q, ζ q)) - Φ_ζ (base q, ζ q) - (ζ q * b q.1, 0, 0) = _
      rw [hφ_q, mul_comm (ζ q) (b q.1)]
    rw [hR] at h1
    exact eq_add_of_sub_eq' h1
  have hε_exp : (step μ ε q - q) - (step μ 0 q - q) = ε • coeff μ ε q := by
    have hmem_ε : ((μ, q), ε) ∈
        (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Three) r_box') ×ˢ Ioo (-ε_ext) ε_ext :=
      ⟨⟨hμ, hq⟩, hε⟩
    exact hadamardDiv_mul hopen_U2 hε_ext
      (hRε_cd.of_le (by exact_mod_cast (by omega : 1 ≤ r - 3)))
      (fun p _ => by change (step p.1 0 p.2 - p.2) - (step p.1 0 p.2 - p.2) = 0; exact sub_self _)
      hmem_ε
  have : step μ ε q - q = (step μ 0 q - q) + ε • coeff μ ε q := eq_add_of_sub_eq' hε_exp
  rw [this, h0_exp]

/-! ### 9. Stage 4: Drift formula (2.7), origin data, and public `exists_adapted_family` -/

private lemma spectral_nilpotent {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) {μ : Λ} {w : Plane} (hsp : spectral d μ w)
    {y : E} (hy : y ∈ Set.range (d.proj μ w)) :
    let L := lin d μ w
    let ν := d.ν μ w
    L (L y - y) - ν • (L y - y) = 0 := by
  intro L ν
  obtain ⟨_, _, hLD, hpc, _, ⟨z, _, hLz_mem, hproj_iff⟩, _⟩ := hsp
  have hproj_y : d.proj μ w y = y := by obtain ⟨x, rfl⟩ := hy; exact (hpc x).1
  obtain ⟨p, a, rfl⟩ := (hproj_iff y).mp hproj_y
  have hsub : L (fderiv ℝ (d.surface μ) w p + a • z) - (fderiv ℝ (d.surface μ) w p + a • z) =
      a • (L z - z) := by
    rw [map_add, map_smul, hLD p, smul_sub]; abel
  rw [hsub, map_smul, smul_comm ν a, ← smul_sub]
  have hLz' : L z - ν • z ∈ Set.range (fderiv ℝ (d.surface μ) w) := hLz_mem
  obtain ⟨q, hq⟩ := hLz'
  have h0 : L (L z - z) - ν • (L z - z) = 0 := by
    have : L (L z - z) - ν • (L z - z) = L (L z - ν • z) - (L z - ν • z) := by
      rw [map_sub, map_sub, map_smul, smul_sub]; abel
    rw [this, ← hq, hLD q, sub_self]
  rw [h0, smul_zero]

private lemma drift_formula_2_7 {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) {μ : Λ} {ε₁ r_box r_col : ℝ}
    {embed : ℝ → Three → E} {step : ℝ → Three → Three}
    {χ : Plane → Plane} {quadratic : Three → Three} {coeff : ℝ → Three → Three}
    (hε₁ : 0 < ε₁)
    (hembed_cd : ContDiffOn ℝ 2 (fun p : ℝ × Three => embed p.1 p.2) (Ioo (-ε₁) ε₁ ×ˢ Metric.ball 0 r_col))
    (hstep_cd : ContDiffOn ℝ 2 (fun p : ℝ × Three => step p.1 p.2) (Ioo (-ε₁) ε₁ ×ˢ Metric.ball 0 r_box))
    (hP_cd : ∀ u : Plane, layer u ∈ Metric.ball (0 : Three) r_box →
      ContDiffWithinAt ℝ ∞ (fun p : ℝ × E => (d.tube μ p.1).P p.2) {p | 0 ≤ p.1} (0, d.surface μ (χ u)))
    (hinv : ∀ ε ∈ Ico 0 ε₁, ∀ q ∈ Metric.ball (0 : Three) r_box,
      step ε q ∈ Metric.ball (0 : Three) r_col ∧
      (d.tube μ ε).P (embed ε q) = embed ε (step ε q))
    {u : Plane} (hu : layer u ∈ Metric.ball (0 : Three) r_box)
    (hχ_d : DifferentiableAt ℝ χ u)
    (hsurf_d : DifferentiableAt ℝ (d.surface μ) (χ u))
    (hsp : spectral d μ (χ u))
    (hem_lay : ∀ᶠ u' in 𝓝 u, embed 0 (layer u') = d.surface μ (χ u'))
    (hst_lay : step 0 (layer u) = layer u)
    (hlog_ν : Real.log (d.ν μ (χ u)) = u.1)
    (hrg_lay : Set.range (fderiv ℝ (embed 0) (layer u)) = Set.range (d.proj μ (χ u)))
    (hstep_dy : fderiv ℝ (step 0) (layer u) (0, 1, 0) - (0, 1, 0) = (b u.1, 0, 0))
    (hstep_exp : ∀ ε ∈ Ioo (-ε₁) ε₁, ∀ q ∈ Metric.ball (0 : Three) r_box,
      step ε q - q = (b q.1 * ζ q, 0, 0) + (ζ q) ^ 2 • quadratic q + ε • coeff ε q)
    (hlay_fix : ∀ᶠ u' in 𝓝 u, step 0 (layer u') = layer u')
    (hcoeff_c : ContinuousAt (fun ε : ℝ => coeff ε (layer u)) 0) :
    d.drift μ (χ u) = fderiv ℝ χ u (b u.1 * (coeff 0 (layer u)).2.1, -b u.1 * u.1 * (coeff 0 (layer u)).2.2) := by
  set w := χ u
  set P_u := fderiv ℝ (embed 0) (layer u)
  set L_s := fderiv ℝ (step 0) (layer u)
  set L := lin d μ w
  set D_w := fderiv ℝ (d.surface μ) w
  set proj := d.proj μ w
  set ν := d.ν μ w
  set Dχ := fderiv ℝ χ u
  have hopen_col : IsOpen (Ioo (-ε₁) ε₁ ×ˢ Metric.ball (0 : Three) r_col) := isOpen_Ioo.prod Metric.isOpen_ball
  have hopen_box : IsOpen (Ioo (-ε₁) ε₁ ×ˢ Metric.ball (0 : Three) r_box) := isOpen_Ioo.prod Metric.isOpen_ball
  have hbox_le_col : layer u ∈ Metric.ball (0 : Three) r_col := by
    have := (hinv 0 ⟨le_rfl, hε₁⟩ (layer u) hu).1; rwa [hst_lay] at this
  have hmem_col : ((0 : ℝ), layer u) ∈ Ioo (-ε₁) ε₁ ×ˢ Metric.ball (0 : Three) r_col :=
    ⟨⟨neg_lt_zero.mpr hε₁, hε₁⟩, hbox_le_col⟩
  have hem_d_full : HasFDerivAt (fun p : ℝ × Three => embed p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Three => embed p.1 p.2) (0, layer u)) (0, layer u) :=
    ((hembed_cd.contDiffAt (x := (0, layer u)) (hopen_col.mem_nhds hmem_col)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hem_d0 : HasFDerivAt (embed 0) P_u (layer u) := by
    have hid : HasFDerivAt (fun q : Three => q) (ContinuousLinearMap.id ℝ Three) (layer u) := hasFDerivAt_id _
    exact (hem_d_full.comp (layer u) ((hasFDerivAt_const (0 : ℝ) _).prodMk hid)).differentiableAt.hasFDerivAt
  have hst_d0 : HasFDerivAt (step 0) L_s (layer u) := by
    have hmem_box : ((0 : ℝ), layer u) ∈ Ioo (-ε₁) ε₁ ×ˢ Metric.ball (0 : Three) r_box :=
      ⟨⟨neg_lt_zero.mpr hε₁, hε₁⟩, hu⟩
    have hd := ((hstep_cd.contDiffAt (x := (0, layer u)) (hopen_box.mem_nhds hmem_box)).differentiableAt
      (by norm_num)).hasFDerivAt
    have hid : HasFDerivAt (fun q : Three => q) (ContinuousLinearMap.id ℝ Three) (layer u) := hasFDerivAt_id _
    exact (hd.comp (layer u) ((hasFDerivAt_const (0 : ℝ) _).prodMk hid)).differentiableAt.hasFDerivAt
  -- Step A: `P_u (coeff 0 (layer u)) = variation d μ w + (L - I) (∂_ε embed (0, layer u))`
  set e_ε : E := fderiv ℝ (fun p : ℝ × Three => embed p.1 p.2) (0, layer u) (1, 0)
  have h_ε_step : HasDerivAt (fun ε : ℝ => step ε (layer u)) (coeff 0 (layer u)) 0 := by
    have hζ0 : ζ (layer u) = 0 := by change -u.1 ^ 2 / 2 + u.1 ^ 2 / 2 = 0; ring
    have hev : (fun ε : ℝ => step ε (layer u)) =ᶠ[𝓝 0] fun ε => layer u + ε • coeff ε (layer u) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₁, hε₁⟩) fun ε hε => by
        have h := hstep_exp ε hε (layer u) hu
        rw [hζ0, show (b (layer u).1 * 0, (0 : ℝ), (0 : ℝ)) = 0 by simp, zero_add,
          zero_pow (by norm_num : 2 ≠ 0), zero_smul, zero_add] at h
        have h2 := eq_add_of_sub_eq' h
        exact h2
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope : (slope (fun ε : ℝ => layer u + ε • coeff ε (layer u)) 0) =ᶠ[𝓝[≠] 0]
        fun ε => coeff ε (layer u) :=
      eventually_nhdsWithin_of_forall fun ε hε => by
        simp [slope_def_module, smul_smul, inv_mul_cancel₀ hε]
    have heq_s : slope (fun ε : ℝ => step ε (layer u)) 0 =ᶠ[𝓝[≠] 0] fun ε => coeff ε (layer u) := by
      have hev' : (fun ε : ℝ => step ε (layer u)) =ᶠ[𝓝[≠] 0] fun ε => layer u + ε • coeff ε (layer u) :=
        hev.filter_mono nhdsWithin_le_nhds
      filter_upwards [hev', self_mem_nhdsWithin] with ε h1 hne
      rw [slope_def_module, h1, hst_lay, show layer u + ε • coeff ε (layer u) - layer u = ε • coeff ε (layer u) by abel,
        sub_zero, smul_smul, inv_mul_cancel₀ hne, one_smul]
    exact (hcoeff_c.tendsto.mono_left nhdsWithin_le_nhds).congr' heq_s.symm
  have hem_ε_deriv : HasDerivWithinAt (fun ε : ℝ => embed ε (layer u)) e_ε (Ici 0) 0 := by
    have h1 : HasDerivAt (fun _ : ℝ => layer u) 0 0 := hasDerivAt_const 0 (layer u)
    have h2 : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id' 0
    have hin : HasDerivAt (fun ε : ℝ => (ε, layer u)) (1, 0) 0 :=
      (HasFDerivAt.hasDerivAt (h2.hasFDerivAt.prodMk h1.hasFDerivAt)).congr_deriv (by ext <;> simp)
    exact (hem_d_full.comp_hasDerivAt 0 hin).hasDerivWithinAt
  have hLHS_d : HasDerivWithinAt (fun ε : ℝ => embed ε (step ε (layer u)))
      (e_ε + P_u (coeff 0 (layer u))) (Ici 0) 0 := by
    have hpair : HasDerivAt (fun ε : ℝ => (ε, step ε (layer u))) (1, coeff 0 (layer u)) 0 :=
      (HasFDerivAt.hasDerivAt ((hasDerivAt_id' (0 : ℝ)).hasFDerivAt.prodMk h_ε_step.hasFDerivAt)).congr_deriv
        (by ext <;> simp)
    have hfd' : HasFDerivAt (fun p : ℝ × Three => embed p.1 p.2)
        (fderiv ℝ (fun p : ℝ × Three => embed p.1 p.2) (0, step 0 (layer u))) (0, step 0 (layer u)) := by
      rw [hst_lay]; exact hem_d_full
    have hcomp := (hfd'.comp_hasDerivAt 0 hpair).hasDerivWithinAt (s := Ici 0)
    have hsplit : fderiv ℝ (fun p : ℝ × Three => embed p.1 p.2) (0, layer u) (1, coeff 0 (layer u)) =
        e_ε + P_u (coeff 0 (layer u)) := by
      have hsp : ((1 : ℝ), coeff 0 (layer u)) = ((1 : ℝ), (0 : Three)) + ((0 : ℝ), coeff 0 (layer u)) := by
        ext <;> simp
      rw [hsp, map_add]
      congr 1
      have hline : HasDerivAt (fun τ : ℝ => embed 0 (layer u + τ • coeff 0 (layer u)))
          (fderiv ℝ (fun p : ℝ × Three => embed p.1 p.2) (0, layer u) (0, coeff 0 (layer u))) 0 := by
        have hin : HasDerivAt (fun τ : ℝ => ((0 : ℝ), layer u + τ • coeff 0 (layer u)))
            (0, coeff 0 (layer u)) 0 := by
          have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
          have h2 : HasDerivAt (fun τ : ℝ => layer u + τ • coeff 0 (layer u)) (coeff 0 (layer u)) 0 := by
            have := ((hasDerivAt_id' (0 : ℝ)).smul_const (coeff 0 (layer u))).const_add (layer u)
            rwa [one_smul] at this
          exact (HasFDerivAt.hasDerivAt (h1.hasFDerivAt.prodMk h2.hasFDerivAt)).congr_deriv (by ext <;> simp)
        exact (show HasFDerivAt (fun p : ℝ × Three => embed p.1 p.2)
          (fderiv ℝ (fun p : ℝ × Three => embed p.1 p.2) (0, layer u))
          ((0 : ℝ), layer u + (0 : ℝ) • coeff 0 (layer u)) by simpa using hem_d_full).comp_hasDerivAt 0 hin
      have hline2 : HasDerivAt (fun τ : ℝ => embed 0 (layer u + τ • coeff 0 (layer u)))
          (P_u (coeff 0 (layer u))) 0 := by
        have h2 : HasDerivAt (fun τ : ℝ => layer u + τ • coeff 0 (layer u)) (coeff 0 (layer u)) 0 := by
          have := ((hasDerivAt_id' (0 : ℝ)).smul_const (coeff 0 (layer u))).const_add (layer u)
          rwa [one_smul] at this
        exact (show HasFDerivAt (embed 0) P_u (layer u + (0 : ℝ) • coeff 0 (layer u)) by
          simpa using hem_d0).comp_hasDerivAt 0 h2
      exact hline.unique hline2
    change HasDerivWithinAt ((fun p : ℝ × Three => embed p.1 p.2) ∘ fun ε => (ε, step ε (layer u)))
      (e_ε + P_u (coeff 0 (layer u))) (Ici 0) 0
    simpa [hst_lay, hsplit] using hcomp
  have hRHS_d : HasDerivWithinAt (fun ε : ℝ => (d.tube μ ε).P (embed ε (layer u)))
      (variation d μ w + L e_ε) (Ici 0) 0 := by
    have hem0 : embed 0 (layer u) = d.surface μ w := hem_lay.self_of_nhds
    have hP_d : HasFDerivWithinAt (fun p : ℝ × E => (d.tube μ p.1).P p.2)
        (fderivWithin ℝ (fun p : ℝ × E => (d.tube μ p.1).P p.2) {p | 0 ≤ p.1} (0, d.surface μ w))
        {p | 0 ≤ p.1} (0, d.surface μ w) :=
      ((hP_cd u hu).differentiableWithinAt (by simp)).hasFDerivWithinAt
    set DP := fderivWithin ℝ (fun p : ℝ × E => (d.tube μ p.1).P p.2) {p | 0 ≤ p.1} (0, d.surface μ w)
    have hvar : DP (1, 0) = variation d μ w := by
      have hin : HasDerivWithinAt (fun ε : ℝ => (ε, d.surface μ w)) (1, 0) (Ici 0) 0 := by
        have h1 : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id' 0
        have h2 : HasDerivAt (fun _ : ℝ => d.surface μ w) 0 0 := hasDerivAt_const 0 _
        exact ((HasFDerivAt.hasDerivAt (h1.hasFDerivAt.prodMk h2.hasFDerivAt)).congr_deriv
          (by ext <;> simp)).hasDerivWithinAt
      have hcomp := hP_d.comp_hasDerivWithinAt 0 hin (fun ε hε => hε)
      have huniq : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
      exact hcomp.derivWithin huniq |>.symm
    have hlin : DP (0, e_ε) = L e_ε := by
      have hin : HasDerivWithinAt (fun τ : ℝ => ((0 : ℝ), d.surface μ w + τ • e_ε)) (0, e_ε) (Ici 0) 0 := by
        have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
        have h2 : HasDerivAt (fun τ : ℝ => d.surface μ w + τ • e_ε) e_ε 0 := by
          have := ((hasDerivAt_id' (0 : ℝ)).smul_const e_ε).const_add (d.surface μ w)
          rwa [one_smul] at this
        exact ((HasFDerivAt.hasDerivAt (h1.hasFDerivAt.prodMk h2.hasFDerivAt)).congr_deriv
          (by ext <;> simp)).hasDerivWithinAt
      have hP_d'' : HasFDerivWithinAt (fun p : ℝ × E => (d.tube μ p.1).P p.2) DP
          {p | 0 ≤ p.1} (0, d.surface μ w + (0 : ℝ) • e_ε) := by simpa using hP_d
      have hcomp1 := hP_d''.comp_hasDerivWithinAt 0 hin (fun _ _ => by change (0 : ℝ) ≤ 0; exact le_rfl)
      have hP0_d : HasFDerivAt (d.tube μ 0).P L (d.surface μ w) := by
        have hcd0 : ContDiffAt ℝ ∞ (d.tube μ 0).P (d.surface μ w) :=
          ((hP_cd u hu).comp (s := univ) (d.surface μ w)
            (contDiffAt_const.prodMk contDiffAt_id).contDiffWithinAt
            (fun _ _ => by change (0 : ℝ) ≤ 0; exact le_rfl)).contDiffAt univ_mem
        exact (hcd0.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun τ : ℝ => d.surface μ w + τ • e_ε) e_ε 0 := by
        have := ((hasDerivAt_id' (0 : ℝ)).smul_const e_ε).const_add (d.surface μ w)
        rwa [one_smul] at this
      have hcomp2 := ((show HasFDerivAt (d.tube μ 0).P L (d.surface μ w + (0 : ℝ) • e_ε) by
        simpa using hP0_d).comp_hasDerivAt 0 h2).hasDerivWithinAt (s := Ici 0)
      exact (hcomp1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hcomp2.derivWithin (uniqueDiffWithinAt_Ici 0))
    have hpair : HasDerivWithinAt (fun ε : ℝ => (ε, embed ε (layer u))) (1, e_ε) (Ici 0) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id' (0 : ℝ)
      have h2 : HasDerivAt (fun ε : ℝ => embed ε (layer u)) e_ε 0 := by
        have hc1 : HasDerivAt (fun _ : ℝ => layer u) 0 0 := hasDerivAt_const 0 (layer u)
        have hin : HasDerivAt (fun ε : ℝ => (ε, layer u)) (1, 0) 0 :=
          (HasFDerivAt.hasDerivAt (h1.hasFDerivAt.prodMk hc1.hasFDerivAt)).congr_deriv (by ext <;> simp)
        exact hem_d_full.comp_hasDerivAt 0 hin
      exact ((HasFDerivAt.hasDerivAt (h1.hasFDerivAt.prodMk h2.hasFDerivAt)).congr_deriv
        (show ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ e_ε)) 1 = (1, e_ε) by
          exact Prod.ext (by simp) (by simp))).hasDerivWithinAt
    have hP_d' : HasFDerivWithinAt (fun p : ℝ × E => (d.tube μ p.1).P p.2) DP
        {p | 0 ≤ p.1} (0, embed 0 (layer u)) := by rwa [hem0]
    have hcomp := hP_d'.comp_hasDerivWithinAt 0 hpair (fun ε hε => hε)
    have hsp : ((1 : ℝ), e_ε) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), e_ε) := by ext <;> simp
    have hval : DP (1, e_ε) = variation d μ w + L e_ε := by rw [hsp, map_add, hvar, hlin]
    exact hcomp.congr_deriv hval
  have hvar_eq : e_ε + P_u (coeff 0 (layer u)) = variation d μ w + L e_ε := by
    have heq : (fun ε : ℝ => embed ε (step ε (layer u))) =ᶠ[𝓝[Ici 0] 0]
        fun ε => (d.tube μ ε).P (embed ε (layer u)) :=
      Filter.eventually_of_mem (inter_mem_nhdsWithin (Ici 0) (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₁, hε₁⟩))
        fun ε hε => ((hinv ε ⟨hε.1, hε.2.2⟩ (layer u) hu).2).symm
    have hLHS' : HasDerivWithinAt (fun ε : ℝ => (d.tube μ ε).P (embed ε (layer u)))
        (e_ε + P_u (coeff 0 (layer u))) (Ici 0) 0 :=
      hLHS_d.congr_of_eventuallyEq heq.symm (hinv 0 ⟨le_rfl, hε₁⟩ (layer u) hu).2
    exact (hLHS'.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hRHS_d.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hcoeff_vec : P_u (coeff 0 (layer u)) = variation d μ w + (L e_ε - e_ε) := by
    have h := eq_sub_of_add_eq' hvar_eq
    rw [h]; abel
  -- Step B: apply `(L - ν I) ∘ proj`; `(L - ν I)(L - I) = 0` on `range proj` cancels `e_ε`!
  have hPc_mem : P_u (coeff 0 (layer u)) ∈ Set.range proj := by rw [← hrg_lay]; exact ⟨_, rfl⟩
  have hproj_Pc : proj (P_u (coeff 0 (layer u))) = P_u (coeff 0 (layer u)) := by
    obtain ⟨x, hx⟩ := hPc_mem; rw [← hx, (hsp.2.2.2.1 x).1]
  have hLHS_cancel : L (P_u (coeff 0 (layer u))) - ν • P_u (coeff 0 (layer u)) = D_w (d.drift μ w) := by
    rw [hsp.2.2.2.2.2.2, ← hproj_Pc, hcoeff_vec, map_add, map_sub,
      (hsp.2.2.2.1 e_ε).2,
      show L (proj e_ε) - proj e_ε = L (proj e_ε) - proj e_ε from rfl]
    have hnil := spectral_nilpotent d hsp ⟨e_ε, rfl⟩
    rw [map_add, smul_add]
    have : L (proj (variation d μ w)) + L (L (proj e_ε) - proj e_ε) -
        (ν • proj (variation d μ w) + ν • (L (proj e_ε) - proj e_ε)) =
        (L (proj (variation d μ w)) - ν • proj (variation d μ w)) +
        (L (L (proj e_ε) - proj e_ε) - ν • (L (proj e_ε) - proj e_ε)) := by abel
    rw [this, hnil, add_zero]
  -- Step C: compute `L (P_u c) - ν • P_u c = P_u (L_s c - ν • c)` in the adapted frame
  have hcomm : L.comp P_u = P_u.comp L_s := by
    have hev : ((d.tube μ 0).P ∘ embed 0) =ᶠ[𝓝 (layer u)] (embed 0 ∘ step 0) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun q hq =>
        (hinv 0 ⟨le_rfl, hε₁⟩ q hq).2
    have hP0_d : HasFDerivAt (d.tube μ 0).P L (embed 0 (layer u)) := by
      rw [hem_lay.self_of_nhds]
      have hcd0 : ContDiffAt ℝ ∞ (d.tube μ 0).P (d.surface μ w) :=
        ((hP_cd u hu).comp (s := univ) (d.surface μ w)
          (contDiffAt_const.prodMk contDiffAt_id).contDiffWithinAt
          (fun _ _ => by change (0 : ℝ) ≤ 0; exact le_rfl)).contDiffAt univ_mem
      exact (hcd0.differentiableAt (by simp)).hasFDerivAt
    have hem_d' : HasFDerivAt (embed 0) P_u (step 0 (layer u)) := by rwa [hst_lay]
    exact (hP0_d.comp (layer u) hem_d0).fderiv.symm.trans (hev.fderiv_eq.trans (hem_d'.comp (layer u) hst_d0).fderiv)
  have hPu_tan : ∀ q : Plane, P_u (q.1, -u.1 * q.1, q.2) = D_w (Dχ q) := fun q => by
    have hlay_d : HasFDerivAt layer
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (((-u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) u := by
      have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := u)
      have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := u)
      have hmid : HasFDerivAt (fun u' : Plane => -u'.1 ^ 2 / 2)
          ((-u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
        (((h1.pow 2).neg.mul_const (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun u' => div_eq_mul_one_div _ _)).congr_fderiv
          (ContinuousLinearMap.ext fun v => by
            simp only [smul_apply, neg_apply, smul_eq_mul, ContinuousLinearMap.coe_fst']; ring)
      exact h1.prodMk (hmid.prodMk h2)
    have hev : (embed 0 ∘ layer) =ᶠ[𝓝 u] (d.surface μ ∘ χ) := hem_lay
    have hclm := (hem_d0.comp u hlay_d).fderiv.symm.trans
      (hev.fderiv_eq.trans (hsurf_d.hasFDerivAt.comp u hχ_d.hasFDerivAt).fderiv)
    exact congrArg (fun T : Plane →L[ℝ] E => T q) hclm
  have hLs_tan : ∀ q : Plane, L_s (q.1, -u.1 * q.1, q.2) = (q.1, -u.1 * q.1, q.2) := fun q => by
    have hlay_d : HasFDerivAt layer
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (((-u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) u := by
      have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := u)
      have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := u)
      have hmid : HasFDerivAt (fun u' : Plane => -u'.1 ^ 2 / 2)
          ((-u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
        (((h1.pow 2).neg.mul_const (1 / 2 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun u' => div_eq_mul_one_div _ _)).congr_fderiv
          (ContinuousLinearMap.ext fun v => by
            simp only [smul_apply, neg_apply, smul_eq_mul, ContinuousLinearMap.coe_fst']; ring)
      exact h1.prodMk (hmid.prodMk h2)
    have hev : (step 0 ∘ layer) =ᶠ[𝓝 u] layer := hlay_fix
    have hclm := ((hst_d0.comp u hlay_d).congr_of_eventuallyEq hev.symm).unique hlay_d
    exact congrArg (fun T : Plane →L[ℝ] Three => T q) hclm
  set c := coeff 0 (layer u)
  have hν_eq : ν = 1 + u.1 * b u.1 := by
    rw [mul_b u.1, ← hlog_ν, Real.exp_log hsp.2.1]; ring
  have hLs_sub : L_s c - ν • c =
      (b u.1 * c.2.1) • ((1 : ℝ), -u.1, (0 : ℝ)) + (-b u.1 * u.1 * c.2.2) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    have hsp_c : c = c.1 • ((1 : ℝ), -u.1, (0 : ℝ)) + (c.2.1 + u.1 * c.1) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        c.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
      change c.2.1 = c.1 * -u.1 + (c.2.1 + u.1 * c.1) * 1 + c.2.2 * 0; ring
    have hLs_ex : L_s (1, -u.1, 0) = (1, -u.1, 0) := by simpa using hLs_tan (1, 0)
    have hLs_ez : L_s (0, 0, 1) = (0, 0, 1) := by simpa using hLs_tan (0, 1)
    have hLs_ey : L_s (0, 1, 0) = (b u.1, 1, 0) := by
      have h := eq_add_of_sub_eq' hstep_dy
      rw [h]; ext <;> norm_num
    rw [hsp_c, map_add, map_add, map_smul, map_smul, map_smul, hLs_ex, hLs_ey, hLs_ez, hν_eq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hRHS_eq : L (P_u c) - ν • P_u c = D_w (Dχ (b u.1 * c.2.1, -b u.1 * u.1 * c.2.2)) := by
    have hcomm_c : L (P_u c) = P_u (L_s c) := congrArg (fun T : Three →L[ℝ] E => T c) hcomm
    rw [hcomm_c, ← map_smul, ← map_sub, hLs_sub, map_add, map_smul, map_smul]
    have h1 : P_u (1, -u.1, 0) = D_w (Dχ (1, 0)) := by simpa using hPu_tan (1, 0)
    have h2 : P_u (0, 0, 1) = D_w (Dχ (0, 1)) := by simpa using hPu_tan (0, 1)
    rw [h1, h2, ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 2; ext <;> simp
  exact hsp.1 (hLHS_cancel.symm.trans hRHS_eq)

/-- Origin data `(G_c(0) = 0, e ≠ 0, tr = G_{c,x}(0), det = e * v)` from `(2.7)` and `strong`. -/
private lemma origin_data_of_onLayer {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) {μ : Λ} {a : Adapted E} {k l : ℝ}
    (hstr : strong d μ k l) (hol : onLayer d μ a)
    (hbox_open : IsOpen a.s.box)
    (h0_box : (0 : Three) ∈ a.s.box)
    (hval_cd : ContDiffAt ℝ 1 (values a) 0) :
    (values a 0).2.1 = 0 ∧ e a ≠ 0 ∧
    tr d μ = fderiv ℝ (fun p => (values a p).2.1) 0 (1, 0) ∧
    det d μ = e a * v a := by
  have hlayer0 : layer 0 ∈ a.s.box := by
    rwa [show layer 0 = 0 from Prod.ext rfl (Prod.ext (by change -(0 : ℝ) ^ 2 / 2 = 0; norm_num) rfl)]
  obtain ⟨hχ0, hon⟩ := hol
  obtain ⟨hχ_cd, hχ_bij, _, _, _, _, _⟩ := hon 0 hlayer0
  have hlay_cont : Continuous layer :=
    continuous_fst.prodMk (((continuous_fst.pow 2).neg.div_const 2).prodMk continuous_snd)
  have hlay_ev : ∀ᶠ u : Plane in 𝓝 0, layer u ∈ a.s.box :=
    hlay_cont.continuousAt.eventually (hbox_open.mem_nhds hlayer0)
  have hdrift_eq : (fun u => d.drift μ (a.χ u)) =ᶠ[𝓝 (0 : Plane)]
      fun u => fderiv ℝ a.χ u (b u.1 * (values a u).2.1, -b u.1 * u.1 * (values a u).2.2) :=
    hlay_ev.mono fun u hu => (hon u hu).2.2.2.2.2.2
  have hG0 : (values a 0).2.1 = 0 := by
    have h0 := hdrift_eq.self_of_nhds
    dsimp only at h0
    rw [hχ0, hstr.2.1, show (0 : Plane).1 = 0 from rfl, b_zero, one_mul, mul_zero, zero_mul] at h0
    have hzero : ((values a 0).2.1, (0 : ℝ)) = 0 := hχ_bij.1 (by rw [map_zero]; exact h0.symm)
    exact congrArg Prod.fst hzero
  set M₀ : Plane →L[ℝ] Plane := fderiv ℝ a.χ 0
  let M_eq : Plane ≃L[ℝ] Plane := (LinearEquiv.ofBijective M₀.toLinearMap hχ_bij).toContinuousLinearEquiv
  set G_d : Plane →L[ℝ] ℝ := fderiv ℝ (fun p => (values a p).2.1) 0
  have hGd_hfd : HasFDerivAt (fun p => (values a p).2.1) G_d 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp 0
        (hval_cd.differentiableAt (by norm_num)).hasFDerivAt)).differentiableAt.hasFDerivAt
  have hF_d : HasFDerivAt (fun u : Plane => (b u.1 * (values a u).2.1, -b u.1 * u.1 * (values a u).2.2))
      ((G_d).prod ((-v a) • ContinuousLinearMap.fst ℝ ℝ ℝ)) 0 := by
    have hb_d : DifferentiableAt ℝ (fun u : Plane => b u.1) 0 :=
      (b_contDiff.differentiable (by simp) 0).comp (g := b) (0 : Plane)
        (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt
    have hH_d : DifferentiableAt ℝ (fun u : Plane => (values a u).2.2) 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp 0
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp 0
          (hval_cd.differentiableAt (by norm_num)).hasFDerivAt)).differentiableAt
    have h1 : HasFDerivAt (fun u : Plane => b u.1 * (values a u).2.1) G_d 0 :=
      (hb_d.hasFDerivAt.mul hGd_hfd).congr_fderiv (ContinuousLinearMap.ext fun p => by
        change b (0 : Plane).1 * G_d p + (values a 0).2.1 * _ = G_d p
        rw [show (0 : Plane).1 = 0 from rfl, b_zero, hG0, one_mul, zero_mul, add_zero])
    have h2a : HasFDerivAt (fun u : Plane => -b u.1 * u.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
      (hb_d.hasFDerivAt.neg.mul (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun p => by
          change (-b (0 : Plane).1) * p.1 + (0 : Plane).1 * _ = -p.1
          rw [show (0 : Plane).1 = 0 from rfl, b_zero, zero_mul, add_zero, neg_one_mul])
    have h2 : HasFDerivAt (fun u : Plane => -b u.1 * u.1 * (values a u).2.2)
        ((-v a) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
      (h2a.mul hH_d.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun p => by
        change (-b (0 : Plane).1 * (0 : Plane).1) * _ + (values a 0).2.2 * (-p.1) = -v a * p.1
        rw [show (0 : Plane).1 = 0 from rfl, mul_zero, zero_mul, zero_add]
        change v a * -p.1 = -v a * p.1; ring)
    exact h1.prodMk h2
  have hRHS_d : HasFDerivAt (fun u : Plane => fderiv ℝ a.χ u (b u.1 * (values a u).2.1, -b u.1 * u.1 * (values a u).2.2))
      (M₀.comp (G_d.prod ((-v a) • ContinuousLinearMap.fst ℝ ℝ ℝ))) 0 := by
    have hDχ_d : DifferentiableAt ℝ (fderiv ℝ a.χ) 0 :=
      (hχ_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
    exact (hDχ_d.hasFDerivAt.clm_apply hF_d).congr_fderiv (ContinuousLinearMap.ext fun p => by
      change M₀ _ + (fderiv ℝ (fderiv ℝ a.χ) 0 p) (b 0 * (values a 0).2.1, -b 0 * 0 * (values a 0).2.2) = _
      rw [hG0, mul_zero, mul_zero, zero_mul, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, add_zero]; rfl)
  have hLHS_d : HasFDerivAt (fun u : Plane => d.drift μ (a.χ u)) ((J d μ).comp M₀) 0 := by
    have hdrift_d : DifferentiableAt ℝ (d.drift μ) 0 := by
      have hcd := hstr.1.1.2.self_of_nhds.2.2.2.1
      have hid : HasFDerivAt (fun w : Plane => w) (ContinuousLinearMap.id ℝ Plane) (0 : Plane) := hasFDerivAt_id _
      exact ((hcd.differentiableAt (by simp)).hasFDerivAt.comp (0 : Plane)
        ((hasFDerivAt_const μ _).prodMk hid)).differentiableAt
    have hdrift_d' : HasFDerivAt (d.drift μ) (J d μ) (a.χ 0) := by rw [hχ0]; exact hdrift_d.hasFDerivAt
    exact hdrift_d'.comp 0 (hχ_cd.differentiableAt (by norm_num)).hasFDerivAt
  have hconj_eq : (J d μ).comp M₀ = M₀.comp (G_d.prod ((-v a) • ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
    (hLHS_d.congr_of_eventuallyEq hdrift_eq.symm).unique hRHS_d
  have hB_eq : M_eq.symm.toContinuousLinearMap.comp ((J d μ).comp M_eq.toContinuousLinearMap) =
      G_d.prod ((-v a) • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    refine ContinuousLinearMap.ext fun p => ?_
    have := congrArg (fun T : Plane →L[ℝ] Plane => T p) hconj_eq
    change M_eq.symm (((J d μ).comp M₀) p) = _
    rw [this]; exact M_eq.symm_apply_apply _
  obtain ⟨htr, hdet⟩ := plane_tr_det_conj (J d μ) M_eq
  rw [hB_eq] at htr hdet
  have htr' : tr d μ = G_d (1, 0) := by
    change (J d μ (1, 0)).1 + (J d μ (0, 1)).2 = G_d (1, 0)
    rw [← htr]; simp
  have hdet' : det d μ = e a * v a := by
    change (J d μ (1, 0)).1 * (J d μ (0, 1)).2 - (J d μ (0, 1)).1 * (J d μ (1, 0)).2 = e a * v a
    rw [← hdet]; simp [e, G_d]
  have he_ne : e a ≠ 0 := by
    obtain ⟨p, hdxp, hJp⟩ := hstr.2.2.1
    set q := M_eq.symm p
    have hq_eq : M₀ q = p := M_eq.apply_symm_apply p
    have hdx_eq : fderiv ℝ (fun u => Real.log (d.ν μ (a.χ u))) 0 = ContinuousLinearMap.fst ℝ ℝ ℝ := by
      have hev : (fun u => Real.log (d.ν μ (a.χ u))) =ᶠ[𝓝 (0 : Plane)] fun u => u.1 :=
        hlay_ev.mono fun u hu => (hon u hu).2.2.2.2.1
      rw [hev.fderiv_eq]; exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv
    have hq1 : q.1 = 0 := by
      have hlog_d : HasFDerivAt (fun w => Real.log (d.ν μ w)) (dx d μ) (a.χ 0) := by
        rw [hχ0]
        have hν0_ne : d.ν μ 0 ≠ 0 := by rw [hstr.1.2.1]; exact one_ne_zero
        have hid : HasFDerivAt (fun w : Plane => w) (ContinuousLinearMap.id ℝ Plane) (0 : Plane) := hasFDerivAt_id _
        exact ((hstr.1.1.2.self_of_nhds.2.1.differentiableAt (by simp)).comp (0 : Plane)
          ((hasFDerivAt_const μ _).prodMk hid).differentiableAt |>.log hν0_ne).hasFDerivAt
      have hclm := (hlog_d.comp 0 (hχ_cd.differentiableAt (by norm_num)).hasFDerivAt).fderiv
      change fderiv ℝ (fun u => Real.log (d.ν μ (a.χ u))) 0 = _ at hclm
      rw [hdx_eq] at hclm
      have := congrArg (fun T : Plane →L[ℝ] ℝ => T q) hclm
      change q.1 = dx d μ (M₀ q) at this
      rw [hq_eq, hdxp] at this
      exact this
    intro he0
    apply hJp
    have hq_pair : q = q.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp [hq1]) (by simp)
    have := congrArg (fun T : Plane →L[ℝ] Plane => T q) hconj_eq
    change J d μ (M₀ q) = M₀ ((G_d.prod ((-v a) • ContinuousLinearMap.fst ℝ ℝ ℝ)) q) at this
    rw [hq_eq] at this
    rw [this, hq_pair, map_smul]
    have h0' : (G_d.prod ((-v a) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 1) = 0 :=
      Prod.ext (by simpa [e, G_d] using he0) (by simp)
    rw [h0', smul_zero, map_zero]
  exact ⟨hG0, he_ne, htr', hdet'⟩

/-- Public Lemma 2.2 packaging: given a simple fold at `μ₀`, construct a parametric
`C^m` family of adapted slices `(x, y, z)` on a small ball `B(μ₀, δ_μ)`. -/
theorem exists_adapted_family {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) (μ₀ : Λ) (hsf : simpleFold d μ₀) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (δ_μ ε₁ r_box r_col : ℝ) (a : Λ → Adapted E),
      0 < δ_μ ∧ 0 < ε₁ ∧ 0 < r_box ∧ r_box < r_col ∧
      ContDiffOn ℝ (m : ℕ) (fun p : Λ × ℝ × Three => (a p.1).s.embed p.2.1 p.2.2)
        (Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε₁) ε₁ ×ˢ Metric.ball 0 r_col)) ∧
      ContDiffOn ℝ (m : ℕ) (fun p : Λ × ℝ × Three => (a p.1).s.step p.2.1 p.2.2)
        (Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε₁) ε₁ ×ˢ Metric.ball 0 r_box)) ∧
      ContDiffOn ℝ (m : ℕ) (fun p : Λ × Three => (a p.1).quadratic p.2)
        (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 r_box) ∧
      ContDiffOn ℝ (m : ℕ) (fun p : Λ × ℝ × Three => (a p.1).coeff p.2.1 p.2.2)
        (Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε₁) ε₁ ×ˢ Metric.ball 0 r_box)) ∧
      ContDiffOn ℝ (m : ℕ) (fun p : Λ × Plane => (a p.1).χ p.2)
        (Metric.ball μ₀ δ_μ ×ˢ Metric.ball 0 r_box) ∧
      ContinuousOn (fun μ => offset (a μ)) (Metric.ball μ₀ δ_μ) ∧
      ContinuousOn (fun μ => v (a μ)) (Metric.ball μ₀ δ_μ) ∧
      ContinuousOn (fun μ => e (a μ)) (Metric.ball μ₀ δ_μ) ∧
      ∀ μ ∈ Metric.ball μ₀ δ_μ,
        (a μ).s.box = Metric.ball 0 r_box ∧
        (a μ).s.collar = Metric.ball 0 r_col ∧
        (∀ ε ∈ Ico 0 ε₁, exactSlice (d.tube μ ε) (a μ).s ε ∧
          ∀ q ∈ Metric.ball (0 : Three) r_box,
            (a μ).s.step ε q - q = (b q.1 * ζ q, 0, 0) + (ζ q) ^ 2 • (a μ).quadratic q +
              ε • (a μ).coeff ε q) ∧
        (∀ u : Plane, layer u ∈ Metric.ball (0 : Three) r_box →
          let w := (a μ).χ u
          let G := (values (a μ) u).2.1
          let H := (values (a μ) u).2.2
          ContDiffAt ℝ 2 (a μ).χ u ∧ Function.Bijective (fderiv ℝ (a μ).χ u) ∧
          spectral d μ w ∧ (a μ).s.embed 0 (layer u) = d.surface μ w ∧
          Real.log (d.ν μ w) = u.1 ∧
          Set.range (fderiv ℝ ((a μ).s.embed 0) (layer u)) = Set.range (d.proj μ w) ∧
          d.drift μ w = fderiv ℝ (a μ).χ u (b u.1 * G, -b u.1 * u.1 * H)) ∧
        (d.ν μ 0 = 1 → onLayer d μ (a μ)) ∧
        (∀ k l, strong d μ k l → adapted d μ (a μ) ε₁) := by
  set r : ℕ := m + 6
  have hr : 6 ≤ r := by omega
  -- Stage 0: centre manifold of class `C^{m+6}`
  obtain ⟨r_μ0, ε_ext0, r_box0, r_col0, r_w0, embed₀, step₀, q_surf,
      hrμ0, hε0, hrbox0, hrcol0, hrw0, hembed0_cd, hstep0_cd, _, _, hqs0, hqsd0,
      hemb0, hinv0, hsurf0⟩ := exists_centre_manifold d μ₀ hsf r (by omega)
  -- Stage 1: layer defining function `h_S` and transverse vector `v`
  obtain ⟨δ_μ1, δ_p1, δ_t1, w_of, h_S, v_vec,
      hδμ1, hδμ1_le, hδp1, hδt1, hw_cd, hhS_cd, hv_cd, hw0, hhS0, hhSd0, _, hw_zero, hdata1, hdx_v0⟩ :=
    exists_layer_defining_fn d μ₀ hsf hr hrμ0 hrbox0 hrw0 hembed0_cd hstep0_cd hqs0 hqsd0
      hemb0 hinv0 hε0 hsurf0
  -- Stage 2a: surface coordinates `Θ, p_of`
  obtain ⟨δ_μ2, δ_p2, δ_u2, Θ, p_of, q_z, a_x,
      hδμ2, hδμ2_le, hδp2, hδp2_le, hδu2, hΘ_cd, hp_cd, hqz_cd, hax_cd, hΘ0, hp0, hax0,
      hΘ_bij0, hsurf_d2, hp_left2, hp_zero2⟩ :=
    exists_surface_chart d μ₀ hsf.2.1 hr (_ε_ext := ε_ext0) (_r_col := r_col0) hrw0
      (fun μ hμ w hw => (hsurf0 μ hμ w hw).2.1) hqs0
      hδμ1 hδμ1_le hδp1 hδt1 hw_cd hhS_cd hv_cd hw0 hhS0 hw_zero hdata1 hdx_v0
  -- Restrict Stage 1 data to `ball μ₀ δ_μ2' × ball 0 δ_p2` so `p0(μ) ∈ ball 0 δ_p2`
  have hp0_cont : ContinuousAt (fun μ : Λ => ((q_surf μ 0).1, (q_surf μ 0).2.1)) μ₀ := by
    have hq_at := (hsurf0 μ₀ (Metric.mem_ball_self hrμ0) 0 (Metric.mem_ball_self hrw0)).2.1
    have h1 : ContinuousAt (fun μ : Λ => q_surf μ 0) μ₀ :=
      hq_at.continuousAt.comp (g := Function.uncurry q_surf) (f := fun μ : Λ => (μ, (0 : Plane)))
        (continuousAt_id.prodMk continuousAt_const)
    exact h1.fst.prodMk h1.snd.fst
  obtain ⟨r_p0, hr_p0, hball_p0⟩ := Metric.eventually_nhds_iff.mp
    (hp0_cont.eventually (by
      have hb : Metric.ball (((q_surf μ₀ 0).1, (q_surf μ₀ 0).2.1) : Plane) δ_p2 ∈
          𝓝 (((q_surf μ₀ 0).1, (q_surf μ₀ 0).2.1) : Plane) := Metric.ball_mem_nhds _ hδp2
      exact hb))
  set δ_μ2' : ℝ := min δ_μ2 r_p0
  have hδμ2' : 0 < δ_μ2' := lt_min hδμ2 hr_p0
  have hw_cd2 : ContDiffOn ℝ (r : ℕ) w_of (Metric.ball μ₀ δ_μ2' ×ˢ Metric.ball 0 δ_p2) :=
    hw_cd.mono (Set.prod_mono (Metric.ball_subset_ball ((min_le_left _ _).trans hδμ2_le))
      (Metric.ball_subset_ball hδp2_le))
  have hhS_cd2 : ContDiffOn ℝ (r : ℕ) h_S (Metric.ball μ₀ δ_μ2' ×ˢ Metric.ball 0 δ_p2) :=
    hhS_cd.mono (Set.prod_mono (Metric.ball_subset_ball ((min_le_left _ _).trans hδμ2_le))
      (Metric.ball_subset_ball hδp2_le))
  have hw_zero2 : ∀ μ ∈ Metric.ball μ₀ δ_μ2',
      let p0 : Plane := ((q_surf μ 0).1, (q_surf μ 0).2.1)
      p0 ∈ Metric.ball (0 : Plane) δ_p2 ∧ w_of (μ, p0) = 0 := fun μ hμ => by
    have h1 : μ ∈ Metric.ball μ₀ δ_μ1 :=
      Metric.ball_subset_ball ((min_le_left _ _).trans hδμ2_le) hμ
    have hmem : ((q_surf μ 0).1, (q_surf μ 0).2.1) ∈ Metric.ball (0 : Plane) δ_p2 := by
      have h := Metric.mem_ball.mp (hball_p0 ((Metric.mem_ball.mp hμ).trans_le (min_le_right _ _)))
      rw [hqs0] at h
      exact h
    exact ⟨hmem, (hw_zero μ h1).2⟩
  -- Stage 2b: full slice diffeomorphism `Ψ`
  obtain ⟨δ_μ3, ε_ext3, r_box3, r_col3, δ_u3, embed, step, χ,
      hδμ3, hδμ3_le, hε3, hε3_le, hrbox3, hrcol3, hru3, hembed3_cd, hstep3_cd, hχ3_cd, hslice3⟩ :=
    exists_slice_chart d μ₀ hr hε0 hrbox0 hrcol0
      (fun μ hμ w hw => (hsurf0 μ hμ w hw).2.1)
      hembed0_cd hstep0_cd hemb0 hinv0
      hδμ2' (((min_le_left _ _).trans hδμ2_le).trans hδμ1_le) hδp2 hδt1 hδu2
      hw_cd2 hhS_cd2
      (hΘ_cd.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) subset_rfl))
      (hp_cd.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) subset_rfl))
      (hqz_cd.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) subset_rfl))
      (hax_cd.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) subset_rfl))
      hw0 hhS0 hhSd0 hΘ0 hp0 hax0 hΘ_bij0
      hw_zero2 (fun μ hμ hνμ => hp_zero2 μ (Metric.ball_subset_ball (min_le_left _ _) hμ) hνμ)
      (fun μ hμ p hp => hdata1 μ (Metric.ball_subset_ball ((min_le_left _ _).trans hδμ2_le) hμ)
        p (Metric.ball_subset_ball hδp2_le hp))
      (fun μ hμ u hu => hsurf_d2 μ (Metric.ball_subset_ball (min_le_left _ _) hμ) u hu)
      (fun μ hμ p hp hΘp => hp_left2 μ (Metric.ball_subset_ball (min_le_left _ _) hμ) p hp hΘp)
  -- Stage 3: normal-form expansion `(2.6)`
  have hδu3_pos : 0 < δ_u3 := hrbox3.trans (hrcol3.trans hru3)
  set δ_u3_s : ℝ := min δ_u3 (min (r_box3 / 2) 1)
  have hδu3_s : 0 < δ_u3_s := lt_min hδu3_pos (lt_min (half_pos hrbox3) zero_lt_one)
  obtain ⟨r_box', quadratic, coeff, hrbox', hrbox'_le, hlay_u, hquad_cd, hcoeff_cd, hexp⟩ :=
    exists_step_expansion hr hδμ3 hε3 hrbox3 hδu3_s hstep3_cd
      (fun μ hμ u hu => by
        have hu3 : u ∈ Metric.ball (0 : Plane) δ_u3 := Metric.ball_subset_ball (min_le_left _ _) hu
        obtain ⟨_, _, _, _, _, hst_l, _, _, hdy⟩ := (hslice3 μ hμ).2.2 u hu3
        have hlay_in : layer u ∈ Metric.ball (0 : Three) r_box3 := by
          rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def]
          have hun : ‖u‖ < min (r_box3 / 2) 1 := by
            rw [← dist_zero_right]; exact (Metric.mem_ball.mp hu).trans_le (min_le_right _ _)
          have h1 : |u.1| < r_box3 / 2 := (norm_fst_le u).trans_lt (hun.trans_le (min_le_left _ _))
          have h1' : |u.1| < 1 := (norm_fst_le u).trans_lt (hun.trans_le (min_le_right _ _))
          have h2 : |u.2| < r_box3 / 2 := (norm_snd_le u).trans_lt (hun.trans_le (min_le_left _ _))
          have hsq : |(-u.1 ^ 2 / 2)| < r_box3 := by
            rw [abs_div, abs_neg, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have : |u.1| ^ 2 ≤ |u.1| := by nlinarith only [abs_nonneg u.1, h1']
            linarith only [this, h1, hrbox3]
          refine max_lt ?_ (max_lt ?_ ?_)
          · change |u.1| < r_box3; exact h1.trans (half_lt_self hrbox3)
          · change |-u.1 ^ 2 / 2| < r_box3; exact hsq
          · change |u.2| < r_box3; exact h2.trans (half_lt_self hrbox3)
        exact ⟨hlay_in, hst_l, hdy⟩)
  -- Shrink `δ_μ, r_box` so `(μ, χ μ u)` lies in the `flowData`/`layerFamily` smoothness neighborhood
  have hχ0_0 : χ μ₀ 0 = 0 := (hslice3 μ₀ (Metric.mem_ball_self hδμ3)).1 hsf.2.1
  have hopen_χ : IsOpen (Metric.ball μ₀ δ_μ3 ×ˢ Metric.ball (0 : Plane) δ_u3) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hχ_c0 : ContinuousAt (fun q : Λ × Plane => (q.1, χ q.1 q.2)) (μ₀, 0) :=
    continuousAt_fst.prodMk
      (hχ3_cd.contDiffAt (x := (μ₀, 0)) (hopen_χ.mem_nhds ⟨Metric.mem_ball_self hδμ3, Metric.mem_ball_self hδu3_pos⟩)).continuousAt
  have hsurf_ev : ∀ᶠ q : Λ × Plane in 𝓝 (μ₀, 0),
      ContDiffAt ℝ ∞ (Function.uncurry d.surface) (q.1, χ q.1 q.2) ∧
      ContDiffWithinAt ℝ ∞ (fun p : ℝ × E => (d.tube q.1 p.1).P p.2) {p | 0 ≤ p.1}
        (0, d.surface q.1 (χ q.1 q.2)) := by
    have hP_ev : ∀ᶠ w : Λ × Plane in 𝓝 (μ₀, 0),
        ContDiffAt ℝ ∞ (Function.uncurry d.surface) w ∧
        ContDiffWithinAt ℝ ∞ (fun p : ℝ × E => (d.tube w.1 p.1).P p.2) {p | 0 ≤ p.1}
          (0, d.surface w.1 w.2) := by
      have hsc : ContinuousAt (fun w : Λ × Plane => (w.1, (0 : ℝ), d.surface w.1 w.2)) (μ₀, 0) :=
        continuousAt_fst.prodMk (continuousAt_const.prodMk hsf.1.2.self_of_nhds.1.continuousAt)
      have ht : Tendsto (fun w : Λ × Plane => (w.1, (0 : ℝ), d.surface w.1 w.2))
          (𝓝 (μ₀, 0)) (𝓝[{p : Λ × ℝ × E | 0 ≤ p.2.1}] (μ₀, 0, d.surface μ₀ 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsc
          (Eventually.of_forall fun _ => by change (0 : ℝ) ≤ 0; exact le_rfl)
      filter_upwards [hsf.1.2, ht.eventually hsf.1.1.2.2.2.1] with w hw hPw
      have hinc : ContDiffWithinAt ℝ ∞ (fun p : ℝ × E => (w.1, p.1, p.2)) {p | 0 ≤ p.1} (0, d.surface w.1 w.2) :=
        (contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_snd)).contDiffWithinAt
      exact ⟨hw.1, hPw.2.1.comp (0, d.surface w.1 w.2) hinc (fun _ hp => hp)⟩
    have hχ_tend : Tendsto (fun q : Λ × Plane => (q.1, χ q.1 q.2)) (𝓝 (μ₀, 0)) (𝓝 (μ₀, 0)) := by
      have h := hχ_c0.tendsto
      rw [show ((μ₀, (0 : Plane)).1, χ (μ₀, (0 : Plane)).1 (μ₀, (0 : Plane)).2) = (μ₀, 0) by
        change (μ₀, χ μ₀ 0) = (μ₀, 0); rw [hχ0_0]] at h
      exact h
    exact hχ_tend.eventually hP_ev
  obtain ⟨r_sm, hr_sm, hball_sm⟩ := Metric.eventually_nhds_iff.mp hsurf_ev
  set δ_μ : ℝ := min δ_μ3 (r_sm / 2)
  set r_box : ℝ := min (min r_box' (r_sm / 2)) (min δ_u3 (1 / 2))
  have hδμ : 0 < δ_μ := lt_min hδμ3 (half_pos hr_sm)
  have hrbox : 0 < r_box := lt_min (lt_min hrbox' (half_pos hr_sm)) (lt_min hδu3_pos (by norm_num))
  have hbox_le_rbox' : r_box ≤ r_box' := (min_le_left _ _).trans (min_le_left _ _)
  have hbox_le_rsm : r_box ≤ r_sm / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hbox_le_du3 : r_box ≤ δ_u3 := (min_le_right _ _).trans (min_le_left _ _)
  have hrbox_lt_col : r_box < r_col3 := (hbox_le_rbox'.trans hrbox'_le).trans_lt hrcol3
  have hδμ_le3 : δ_μ ≤ δ_μ3 := min_le_left _ _
  have hopen_m_col : IsOpen (Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε_ext3) ε_ext3 ×ˢ Metric.ball (0 : Three) r_col3)) :=
    Metric.isOpen_ball.prod (isOpen_Ioo.prod Metric.isOpen_ball)
  have hopen_m_box : IsOpen (Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε_ext3) ε_ext3 ×ˢ Metric.ball (0 : Three) r_box)) :=
    Metric.isOpen_ball.prod (isOpen_Ioo.prod Metric.isOpen_ball)
  have hopen_m_p : IsOpen (Metric.ball μ₀ δ_μ ×ˢ Metric.ball (0 : Three) r_box) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  let a : Λ → Adapted E := fun μ =>
    ⟨⟨Metric.ball 0 r_box, Metric.ball 0 r_col3, embed μ, step μ⟩, χ μ, quadratic μ, coeff μ⟩
  have hcast_em : ((m : ℕ) : WithTop ℕ∞) ≤ ((r - 3 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : m ≤ r - 3)
  have hcast_q : ((m : ℕ) : WithTop ℕ∞) ≤ ((r - 5 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : m ≤ r - 5)
  have hcast_c : ((m : ℕ) : WithTop ℕ∞) ≤ ((r - 4 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : m ≤ r - 4)
  have hcast_χ : ((m : ℕ) : WithTop ℕ∞) ≤ ((r - 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : m ≤ r - 1)
  have hcoeff_m : ContDiffOn ℝ (m : ℕ) (fun p : Λ × ℝ × Three => coeff p.1 p.2.1 p.2.2)
      (Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε_ext3) ε_ext3 ×ˢ Metric.ball 0 r_box)) :=
    (hcoeff_cd.mono (Set.prod_mono (Metric.ball_subset_ball hδμ_le3)
      (Set.prod_mono subset_rfl (Metric.ball_subset_ball hbox_le_rbox')))).of_le hcast_c
  have hlay_in_box : ∀ u : Plane, layer u ∈ Metric.ball (0 : Three) r_box →
      u ∈ Metric.ball (0 : Plane) δ_u3 ∧ dist u 0 < r_sm / 2 := fun u hu => by
    have hu' : layer u ∈ Metric.ball (0 : Three) r_box' := Metric.ball_subset_ball hbox_le_rbox' hu
    have hu3 : u ∈ Metric.ball (0 : Plane) δ_u3 := Metric.ball_subset_ball (min_le_left _ _) (hlay_u u hu')
    have hun : dist u 0 < r_sm / 2 := by
      have hn : ‖layer u‖ < r_sm / 2 := by
        rw [← dist_zero_right]; exact (Metric.mem_ball.mp hu).trans_le hbox_le_rsm
      rw [dist_zero_right, Prod.norm_def]
      have h1 : ‖u.1‖ < r_sm / 2 := (norm_fst_le (layer u)).trans_lt hn
      have h2 : ‖u.2‖ < r_sm / 2 := ((norm_snd_le (layer u).2).trans (norm_snd_le (layer u))).trans_lt hn
      exact max_lt h1 h2
    exact ⟨hu3, hun⟩
  have hlay_cont_all : ContDiff ℝ ∞ (fun p : Λ × Plane => (p.1, (0 : ℝ), layer p.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk
      (contDiff_snd.fst.prodMk (((contDiff_snd.fst.pow 2).neg.div_const 2).prodMk contDiff_snd.snd)))
  have hval_at0 : ∀ μ ∈ Metric.ball μ₀ δ_μ,
      ContDiffAt ℝ (m : ℕ) (fun p : Λ × Plane => values (a p.1) p.2) (μ, 0) := fun μ hμ => by
    have hmem_0 : (μ, (0 : ℝ), layer 0) ∈
        Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε_ext3) ε_ext3 ×ˢ Metric.ball (0 : Three) r_box) :=
      ⟨hμ, ⟨neg_lt_zero.mpr hε3, hε3⟩, by
        rw [show layer 0 = 0 from Prod.ext rfl (Prod.ext (by change -(0 : ℝ) ^ 2 / 2 = 0; norm_num) rfl)]
        exact Metric.mem_ball_self hrbox⟩
    exact (hcoeff_m.contDiffAt (x := (μ, 0, layer 0)) (hopen_m_box.mem_nhds hmem_0)).comp (μ, (0 : Plane))
      ((hlay_cont_all.of_le (by simp : ((m : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt)
  have hval_off_c : ContinuousOn (fun μ => offset (a μ)) (Metric.ball μ₀ δ_μ) := fun μ hμ =>
    ((hval_at0 μ hμ).fst.continuousAt.comp
      (g := fun p : Λ × Plane => (values (a p.1) p.2).1)
      (f := fun μ' : Λ => (μ', (0 : Plane)))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hval_v_c : ContinuousOn (fun μ => v (a μ)) (Metric.ball μ₀ δ_μ) := fun μ hμ =>
    ((hval_at0 μ hμ).snd.snd.continuousAt.comp
      (g := fun p : Λ × Plane => (values (a p.1) p.2).2.2)
      (f := fun μ' : Λ => (μ', (0 : Plane)))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hval_e_c : ContinuousOn (fun μ => e (a μ)) (Metric.ball μ₀ δ_μ) := fun μ hμ => by
    have hG_at : ContDiffAt ℝ (m : ℕ) (fun p : Λ × Plane => (values (a p.1) p.2).2.1) (μ, 0) :=
      (hval_at0 μ hμ).snd.fst
    have hfd_at : ContDiffAt ℝ (m - 1 : ℕ)
        (fderiv ℝ (fun p : Λ × Plane => (values (a p.1) p.2).2.1)) (μ, 0) :=
      hG_at.fderiv_right (m := ((m - 1 : ℕ) : WithTop ℕ∞))
        (by exact_mod_cast (by omega : m - 1 + 1 ≤ m))
    have he_eq : ∀ᶠ μ' : Λ in 𝓝 μ,
        e (a μ') = fderiv ℝ (fun p : Λ × Plane => (values (a p.1) p.2).2.1) (μ', 0) (0, (0, 1)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hμ] with μ' hμ'
      have hd := ((hval_at0 μ' hμ').snd.fst.differentiableAt (by exact_mod_cast (by omega : m ≠ 0))).hasFDerivAt
      have hin : HasFDerivAt (fun p : Plane => (μ', p)) (ContinuousLinearMap.inr ℝ Λ Plane) (0 : Plane) :=
        (hasFDerivAt_const μ' (0 : Plane)).prodMk (hasFDerivAt_id (0 : Plane))
      have hc := (hd.comp (0 : Plane) hin).fderiv
      change fderiv ℝ (fun p : Plane => (values (a μ') p).2.1) 0 (0, 1) = _
      exact congrArg (fun T : Plane →L[ℝ] ℝ => T (0, 1)) hc
    have hcont_rhs : ContinuousAt
        (fun μ' : Λ => fderiv ℝ (fun p : Λ × Plane => (values (a p.1) p.2).2.1) (μ', 0) (0, (0, 1))) μ :=
      ((hfd_at.continuousAt.comp
        (g := fderiv ℝ (fun p : Λ × Plane => (values (a p.1) p.2).2.1))
        (f := fun μ' : Λ => (μ', (0 : Plane)))
        (continuousAt_id.prodMk continuousAt_const)).clm_apply continuousAt_const)
    exact (hcont_rhs.congr (Filter.EventuallyEq.symm he_eq)).continuousWithinAt
  refine ⟨δ_μ, ε_ext3, r_box, r_col3, a, hδμ, hε3, hrbox, hrbox_lt_col,
    (hembed3_cd.mono (Set.prod_mono (Metric.ball_subset_ball hδμ_le3) subset_rfl)).of_le hcast_em,
    (hstep3_cd.mono (Set.prod_mono (Metric.ball_subset_ball hδμ_le3)
      (Set.prod_mono subset_rfl (Metric.ball_subset_ball (hbox_le_rbox'.trans hrbox'_le))))).of_le hcast_em,
    (hquad_cd.mono (Set.prod_mono (Metric.ball_subset_ball hδμ_le3)
      (Metric.ball_subset_ball hbox_le_rbox'))).of_le hcast_q,
    hcoeff_m,
    (hχ3_cd.mono (Set.prod_mono (Metric.ball_subset_ball hδμ_le3)
      (Metric.ball_subset_ball hbox_le_du3))).of_le hcast_χ,
    hval_off_c, hval_v_c, hval_e_c, ?_⟩
  · intro μ hμ
    have hμ3 : μ ∈ Metric.ball μ₀ δ_μ3 := Metric.ball_subset_ball hδμ_le3 hμ
    have hdrift_all : ∀ u : Plane, layer u ∈ Metric.ball (0 : Three) r_box →
        let w := (a μ).χ u
        let G := (values (a μ) u).2.1
        let H := (values (a μ) u).2.2
        ContDiffAt ℝ 2 (a μ).χ u ∧ Function.Bijective (fderiv ℝ (a μ).χ u) ∧
        spectral d μ w ∧ (a μ).s.embed 0 (layer u) = d.surface μ w ∧
        Real.log (d.ν μ w) = u.1 ∧
        Set.range (fderiv ℝ ((a μ).s.embed 0) (layer u)) = Set.range (d.proj μ w) ∧
        d.drift μ w = fderiv ℝ (a μ).χ u (b u.1 * G, -b u.1 * u.1 * H) := fun u hu => by
      obtain ⟨hu3, hun⟩ := hlay_in_box u hu
      obtain ⟨hχ_cd, hχ_bij, _, hsp, hem_l, hst_l, hlog_ν, hrg_l, hdy⟩ := (hslice3 μ hμ3).2.2 u hu3
      have hsm_u : dist (μ, u) (μ₀, (0 : Plane)) < r_sm := by
        rw [Prod.dist_eq]
        exact max_lt (((Metric.mem_ball.mp hμ).trans_le (min_le_right _ _)).trans (half_lt_self hr_sm))
          (hun.trans (half_lt_self hr_sm))
      obtain ⟨hsurf_at, hP_at⟩ := hball_sm hsm_u
      have hlay_cont : Continuous layer :=
        continuous_fst.prodMk (((continuous_fst.pow 2).neg.div_const 2).prodMk continuous_snd)
      have hlay_ev : ∀ᶠ u' : Plane in 𝓝 u, layer u' ∈ Metric.ball (0 : Three) r_box :=
        hlay_cont.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hu)
      have hsurf_d : DifferentiableAt ℝ (d.surface μ) (χ μ u) := by
        have hid : HasFDerivAt (fun w : Plane => w) (ContinuousLinearMap.id ℝ Plane) (χ μ u) := hasFDerivAt_id _
        exact ((hsurf_at.differentiableAt (by simp)).hasFDerivAt.comp (χ μ u)
          ((hasFDerivAt_const μ _).prodMk hid)).differentiableAt
      have hem_ev : ∀ᶠ u' in 𝓝 u, embed μ 0 (layer u') = d.surface μ (χ μ u') :=
        hlay_ev.mono fun u' hu' => ((hslice3 μ hμ3).2.2 u' (hlay_in_box u' hu').1).2.2.2.2.1
      have hfix_ev : ∀ᶠ u' in 𝓝 u, step μ 0 (layer u') = layer u' :=
        hlay_ev.mono fun u' hu' => ((hslice3 μ hμ3).2.2 u' (hlay_in_box u' hu').1).2.2.2.2.2.1
      have hcoeff_c : ContinuousAt (fun ε : ℝ => coeff μ ε (layer u)) 0 :=
        (hcoeff_m.contDiffAt (x := (μ, 0, layer u)) (hopen_m_box.mem_nhds
          ⟨hμ, ⟨neg_lt_zero.mpr hε3, hε3⟩, hu⟩)).continuousAt.comp
          (g := fun p : Λ × ℝ × Three => coeff p.1 p.2.1 p.2.2) (f := fun ε : ℝ => (μ, ε, layer u))
          (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const))
      have hdrift := drift_formula_2_7 d hε3
        (fun p hp => (hembed3_cd.contDiffAt (x := (μ, p.1, p.2))
          ((Metric.isOpen_ball.prod (isOpen_Ioo.prod Metric.isOpen_ball)).mem_nhds ⟨hμ3, hp.1, hp.2⟩)).of_le
            (by exact_mod_cast (by omega : 2 ≤ r - 3)) |>.comp p
              (contDiffAt_const.prodMk contDiffAt_id) |>.contDiffWithinAt)
        (fun p hp => (hstep3_cd.contDiffAt (x := (μ, p.1, p.2))
          ((Metric.isOpen_ball.prod (isOpen_Ioo.prod Metric.isOpen_ball)).mem_nhds
            ⟨hμ3, hp.1, Metric.ball_subset_ball (hbox_le_rbox'.trans hrbox'_le) hp.2⟩)).of_le
            (by exact_mod_cast (by omega : 2 ≤ r - 3)) |>.comp p
              (contDiffAt_const.prodMk contDiffAt_id) |>.contDiffWithinAt)
        (fun u' hu' => by
          have hsm_u' : dist (μ, u') (μ₀, (0 : Plane)) < r_sm := by
            rw [Prod.dist_eq]
            exact max_lt ((Metric.mem_ball.mp hμ).trans_le (min_le_right _ _) |>.trans (half_lt_self hr_sm))
              ((hlay_in_box u' hu').2.trans (half_lt_self hr_sm))
          exact (hball_sm hsm_u').2)
        (fun ε hε q hq => by
          obtain ⟨_, _, _, _, _, hst⟩ := (hslice3 μ hμ3).2.1 ε hε
          obtain ⟨_, hcol, hP, _⟩ := hst q (Metric.ball_subset_ball (hbox_le_rbox'.trans hrbox'_le) hq)
          exact ⟨hcol, hP⟩)
        hu (hχ_cd.differentiableAt (by exact_mod_cast (by omega : r - 1 ≠ 0))) hsurf_d hsp
        hem_ev hst_l hlog_ν hrg_l hdy
        (fun ε hε q hq => hexp μ hμ3 ε hε q (Metric.ball_subset_ball hbox_le_rbox' hq))
        hfix_ev hcoeff_c
      exact ⟨hχ_cd.of_le (by exact_mod_cast (by omega : 2 ≤ r - 1)), hχ_bij, hsp, hem_l, hlog_ν, hrg_l, hdrift⟩
    refine ⟨rfl, rfl, ?_, hdrift_all, fun hνμ => ⟨(hslice3 μ hμ3).1 hνμ, hdrift_all⟩, ?_⟩
    · intro ε hε
      obtain ⟨hbx, hcol, hsub, hemb_s, hreg_s, hst_s⟩ := (hslice3 μ hμ3).2.1 ε hε
      refine ⟨⟨⟨r_box, hrbox, rfl⟩, hcol, Metric.ball_subset_ball hrbox_lt_col.le, hemb_s, hreg_s,
        fun q hq => hst_s q (Metric.ball_subset_ball (hbox_le_rbox'.trans hrbox'_le) hq)⟩, ?_⟩
      intro q hq
      have hε_ioo : ε ∈ Ioo (-ε_ext3) ε_ext3 := ⟨by linarith only [hε.1, hε.2], hε.2⟩
      exact hexp μ hμ3 ε hε_ioo q (Metric.ball_subset_ball hbox_le_rbox' hq)
    · intro k l hstr
      have hol : onLayer d μ (a μ) := ⟨(hslice3 μ hμ3).1 hstr.1.2.1, hdrift_all⟩
      have hval0 : ContDiffAt ℝ 1 (values (a μ)) 0 := by
        have hlay_c : ContDiffAt ℝ 1 layer 0 :=
          (contDiff_fst.prodMk (((contDiff_fst.pow 2).neg.div_const 2).prodMk contDiff_snd)).contDiffAt
        have h0_mem : (μ, (0 : ℝ), layer 0) ∈
            Metric.ball μ₀ δ_μ ×ˢ (Ioo (-ε_ext3) ε_ext3 ×ˢ Metric.ball (0 : Three) r_box) :=
          ⟨hμ, ⟨neg_lt_zero.mpr hε3, hε3⟩, by
            rw [show layer 0 = 0 from Prod.ext rfl (Prod.ext (by change -(0 : ℝ) ^ 2 / 2 = 0; norm_num) rfl)]
            exact Metric.mem_ball_self hrbox⟩
        exact ((hcoeff_m.contDiffAt (x := (μ, 0, layer 0)) (hopen_m_box.mem_nhds h0_mem)).of_le
          (by exact_mod_cast (by omega : 1 ≤ m) : (1 : WithTop ℕ∞) ≤ (m : ℕ))).comp
          (g := fun p : Λ × ℝ × Three => coeff p.1 p.2.1 p.2.2) (0 : Plane)
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk hlay_c))
      obtain ⟨hG0, he_ne, htr, hdet⟩ := origin_data_of_onLayer d hstr hol Metric.isOpen_ball
        (Metric.mem_ball_self hrbox) hval0
      refine ⟨hol, hG0, he_ne, htr, hdet, ?_⟩
      intro ε hε
      have hε_ioo : ε ∈ Ioo (-ε_ext3) ε_ext3 := ⟨by linarith only [hε.1, hε.2], hε.2⟩
      obtain ⟨hbx, hcol, hsub, hemb_s, hreg_s, hst_s⟩ := (hslice3 μ hμ3).2.1 ε hε
      refine ⟨⟨⟨r_box, hrbox, rfl⟩, hcol, Metric.ball_subset_ball hrbox_lt_col.le, hemb_s, hreg_s,
        fun q hq => hst_s q (Metric.ball_subset_ball (hbox_le_rbox'.trans hrbox'_le) hq)⟩, ?_⟩
      intro q hq
      have hq_col : q ∈ Metric.ball (0 : Three) r_col3 := Metric.ball_subset_ball hrbox_lt_col.le hq
      have h2_em : ContDiffAt ℝ 2 (Function.uncurry (a μ).s.embed) (ε, q) :=
        ((hembed3_cd.contDiffAt (x := (μ, ε, q))
          ((Metric.isOpen_ball.prod (isOpen_Ioo.prod Metric.isOpen_ball)).mem_nhds ⟨hμ3, hε_ioo, hq_col⟩)).of_le
            (by exact_mod_cast (by omega : 2 ≤ r - 3))).comp (ε, q)
              (contDiffAt_const.prodMk contDiffAt_id)
      have h2_c : ContDiffAt ℝ 2 (Function.uncurry (a μ).coeff) (ε, q) :=
        ((hcoeff_cd.contDiffAt (x := (μ, ε, q))
          ((Metric.isOpen_ball.prod (isOpen_Ioo.prod Metric.isOpen_ball)).mem_nhds
            ⟨hμ3, hε_ioo, Metric.ball_subset_ball hbox_le_rbox' hq⟩)).of_le
            (by exact_mod_cast (by omega : 2 ≤ r - 4))).comp (ε, q)
              (contDiffAt_const.prodMk contDiffAt_id)
      have h2_q : ContDiffAt ℝ 2 (a μ).quadratic q :=
        ((hquad_cd.contDiffAt (x := (μ, q))
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
            ⟨hμ3, Metric.ball_subset_ball hbox_le_rbox' hq⟩)).of_le
            (by exact_mod_cast (by omega : 2 ≤ r - 5))).comp q
              (contDiffAt_const.prodMk contDiffAt_id)
      exact ⟨h2_em, h2_c, h2_q, hexp μ hμ3 ε hε_ioo q (Metric.ball_subset_ball hbox_le_rbox' hq)⟩

end Passage24.Proof
