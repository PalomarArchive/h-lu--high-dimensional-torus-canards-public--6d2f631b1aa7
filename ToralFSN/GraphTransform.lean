module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Mixed hyperbolic invariant graph transform on the circle (Lemma 6.1)

Formalizes Lemma 6.1 (`lem:graph`) of `paper/circles.tex`:
for a smooth map `(θ, u) ↦ (θ + θ₀ + f₁(θ, u), D₀ u + g₁(θ, u))` on `‖u‖ ≤ 1`
(maximum norm on `Normal := ℝ × ℝ`), `2π`-periodic in `θ`, where `D₀ = diag(d₁, d₂)`
has entries in `[1/2, 2]` with each coordinate marked stable (`dᵢ ≤ 1 - ν`) or
unstable (`dᵢ⁻¹ ≤ 1 - ν`), `0 < ν < 1/2`, and `C³` perturbation size `b ≤ c₀ ν`
(`c₀ = 1/100`), there exists a unique `2π`-periodic `C²` invariant graph `h_*`
with `‖h_*‖_∞ ≤ 1`, `‖h_*'‖_∞ ≤ 1`, orientation-preserving `C²` internal circle
map `Θ_{h_*}`, continuous dependence on the map, full-orbit uniqueness inside the
box, and normal hyperbolicity (contracting/expanding bundles matching `D_s, D_u`).
-/

@[expose] public section

open Filter Set Function BoundedContinuousFunction
open scoped Topology

namespace ToralFSN

/-! ### Section 1: Normal space, `BoxMap`, and the closed Lipschitz space `PerLip` -/

/-- Two normal coordinates equipped with the maximum norm `‖(u₁, u₂)‖ = max |u₁| |u₂|`. -/
abbrev Normal := ℝ × ℝ

/-- Absolute constant `c₀` in Lemma 6.1. -/
noncomputable def graphC0 : ℝ := 1 / 100

/-- A smooth perturbation of a diagonal hyperbolic bundle map over the circle. -/
structure BoxMap where
  θ₀ : ℝ
  d₁ : ℝ
  d₂ : ℝ
  isStable₁ : Bool
  isStable₂ : Bool
  ν : ℝ
  b : ℝ
  f₁ : ℝ × Normal → ℝ
  g₁ : ℝ × Normal → Normal
  hν_pos : 0 < ν
  hν_lt : ν < 1 / 2
  hb_nonneg : 0 ≤ b
  hb_le : b ≤ graphC0 * ν
  hd₁_lo : 1 / 2 ≤ d₁
  hd₁_hi : d₁ ≤ 2
  hd₂_lo : 1 / 2 ≤ d₂
  hd₂_hi : d₂ ≤ 2
  hstab₁ : if isStable₁ then d₁ ≤ 1 - ν else d₁⁻¹ ≤ 1 - ν
  hstab₂ : if isStable₂ then d₂ ≤ 1 - ν else d₂⁻¹ ≤ 1 - ν
  hf₁_per : ∀ θ u, f₁ (θ + 2 * Real.pi, u) = f₁ (θ, u)
  hg₁_per : ∀ θ u, g₁ (θ + 2 * Real.pi, u) = g₁ (θ, u)
  hf₁_smooth : ContDiff ℝ 3 f₁
  hg₁_smooth : ContDiff ℝ 3 g₁
  hf₁_bd : ∀ k : ℕ, k ≤ 3 → ∀ p : ℝ × Normal, ‖p.2‖ ≤ 1 →
    ‖iteratedFDeriv ℝ k f₁ p‖ ≤ b
  hg₁_bd : ∀ k : ℕ, k ≤ 3 → ∀ p : ℝ × Normal, ‖p.2‖ ≤ 1 →
    ‖iteratedFDeriv ℝ k g₁ p‖ ≤ b

namespace BoxMap

/-- One iterate of the map `(θ, u) ↦ (θ + θ₀ + f₁(θ, u), D₀ u + g₁(θ, u))`. -/
def step (M : BoxMap) (p : ℝ × Normal) : ℝ × Normal :=
  (p.1 + M.θ₀ + M.f₁ p, (M.d₁ * p.2.1 + (M.g₁ p).1, M.d₂ * p.2.2 + (M.g₁ p).2))

/-- Number of contracting normal directions (`0`, `1`, or `2`). -/
def stableDim (M : BoxMap) : ℕ :=
  (if M.isStable₁ then 1 else 0) + (if M.isStable₂ then 1 else 0)

/-- Number of expanding normal directions (`2 - stableDim`). -/
def unstableDim (M : BoxMap) : ℕ :=
  (if M.isStable₁ then 0 else 1) + (if M.isStable₂ then 0 else 1)

theorem stableDim_add_unstableDim (M : BoxMap) : M.stableDim + M.unstableDim = 2 := by
  unfold stableDim unstableDim
  cases M.isStable₁ <;> cases M.isStable₂ <;> rfl

theorem b_lt_inv200 (M : BoxMap) : M.b < 1 / 200 := by
  have := M.hb_le; have := M.hν_lt; unfold graphC0 at *; linarith

theorem b_le_ν_div100 (M : BoxMap) : M.b ≤ M.ν / 100 := by
  have := M.hb_le; unfold graphC0 at *; linarith

theorem d₁_pos (M : BoxMap) : 0 < M.d₁ := lt_of_lt_of_le (by norm_num) M.hd₁_lo
theorem d₂_pos (M : BoxMap) : 0 < M.d₂ := lt_of_lt_of_le (by norm_num) M.hd₂_lo

private theorem f₁_val_bd (M : BoxMap) (p : ℝ × Normal) (hu : ‖p.2‖ ≤ 1) :
    |M.f₁ p| ≤ M.b := by
  simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using M.hf₁_bd 0 (by omega) p hu

private theorem g₁_val_bd (M : BoxMap) (p : ℝ × Normal) (hu : ‖p.2‖ ≤ 1) :
    ‖M.g₁ p‖ ≤ M.b := by
  simpa [norm_iteratedFDeriv_zero] using M.hg₁_bd 0 (by omega) p hu

private theorem f₁_fderiv_bd (M : BoxMap) (p : ℝ × Normal) (hu : ‖p.2‖ ≤ 1) :
    ‖fderiv ℝ M.f₁ p‖ ≤ M.b := by
  simpa [norm_iteratedFDeriv_one] using M.hf₁_bd 1 (by omega) p hu

private theorem g₁_fderiv_bd (M : BoxMap) (p : ℝ × Normal) (hu : ‖p.2‖ ≤ 1) :
    ‖fderiv ℝ M.g₁ p‖ ≤ M.b := by
  simpa [norm_iteratedFDeriv_one] using M.hg₁_bd 1 (by omega) p hu

private theorem box_convex : Convex ℝ {p : ℝ × Normal | ‖p.2‖ ≤ 1} := by
  intro p hp q hq a b ha hb hab
  show ‖(a • p + b • q).2‖ ≤ 1
  simp only [Prod.snd_add, Prod.smul_snd]
  calc
    ‖a • p.2 + b • q.2‖ ≤ ‖a • p.2‖ + ‖b • q.2‖ := norm_add_le _ _
    _ = a * ‖p.2‖ + b * ‖q.2‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add
        (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    _ = 1 := by linarith

theorem f₁_lip (M : BoxMap) {p q : ℝ × Normal} (hp : ‖p.2‖ ≤ 1) (hq : ‖q.2‖ ≤ 1) :
    |M.f₁ p - M.f₁ q| ≤ M.b * ‖p - q‖ := by
  have h := box_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun r _ => (M.hf₁_smooth.differentiable (by norm_num)) r)
    (fun r hr => M.f₁_fderiv_bd r hr) hq hp
  simpa [Real.norm_eq_abs] using h

theorem g₁_lip (M : BoxMap) {p q : ℝ × Normal} (hp : ‖p.2‖ ≤ 1) (hq : ‖q.2‖ ≤ 1) :
    ‖M.g₁ p - M.g₁ q‖ ≤ M.b * ‖p - q‖ :=
  box_convex.norm_image_sub_le_of_norm_fderiv_le
    (fun r _ => (M.hg₁_smooth.differentiable (by norm_num)) r)
    (fun r hr => M.g₁_fderiv_bd r hr) hq hp

end BoxMap

/-- Closed space of `2π`-periodic functions `h : ℝ → Normal` with `‖h‖_∞ ≤ 1`
and Lipschitz constant at most `1`. -/
def PerLip : Set (ℝ →ᵇ Normal) :=
  {h | (∀ θ, h (θ + 2 * Real.pi) = h θ) ∧
       (∀ θ, ‖h θ‖ ≤ 1) ∧
       (∀ θ₁ θ₂, ‖h θ₁ - h θ₂‖ ≤ |θ₁ - θ₂|)}

theorem zero_mem_PerLip : (0 : ℝ →ᵇ Normal) ∈ PerLip := by
  refine ⟨fun _ => rfl, fun _ => by simp, fun θ₁ θ₂ => by simp⟩

private theorem bcf_continuous_eval {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    (x : α) : Continuous (fun f : α →ᵇ β => f x) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
    simpa using BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x).continuous

theorem PerLip_isClosed : IsClosed PerLip := by
  have h1 : IsClosed {h : ℝ →ᵇ Normal | ∀ θ, h (θ + 2 * Real.pi) = h θ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun θ =>
      isClosed_eq (bcf_continuous_eval (θ + 2 * Real.pi)) (bcf_continuous_eval θ)
  have h2 : IsClosed {h : ℝ →ᵇ Normal | ∀ θ, ‖h θ‖ ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun θ =>
      isClosed_le (continuous_norm.comp (bcf_continuous_eval θ)) continuous_const
  have h3 : IsClosed {h : ℝ →ᵇ Normal | ∀ θ₁ θ₂, ‖h θ₁ - h θ₂‖ ≤ |θ₁ - θ₂|} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun θ₁ => isClosed_iInter fun θ₂ =>
      isClosed_le (continuous_norm.comp ((bcf_continuous_eval θ₁).sub (bcf_continuous_eval θ₂)))
        continuous_const
  exact h1.inter (h2.inter h3)

theorem PerLip_isComplete : IsComplete PerLip :=
  PerLip_isClosed.isComplete

theorem per_sub_two_pi {α : Type*} {f : ℝ → α} (hper : ∀ θ, f (θ + 2 * Real.pi) = f θ) (θ : ℝ) :
    f (θ - 2 * Real.pi) = f θ := by
  have := hper (θ - 2 * Real.pi)
  simpa [sub_add_cancel] using this.symm

/-! ### Section 2: Circle map `Θ_h`, its inverse `Θ_h⁻¹`, and comparison bounds -/

/-- The circle map `Θ_h(θ) = θ + θ₀ + f₁(θ, h θ)` induced by a graph `h`. -/
def BoxMap.theta (M : BoxMap) (h : ℝ → Normal) (θ : ℝ) : ℝ :=
  θ + M.θ₀ + M.f₁ (θ, h θ)

/-- The perturbed normal term `g_h(θ) = g₁(θ, h θ)`. -/
def BoxMap.gh (M : BoxMap) (h : ℝ → Normal) (θ : ℝ) : Normal :=
  M.g₁ (θ, h θ)

theorem BoxMap.theta_add_two_pi (M : BoxMap) {h : ℝ → Normal}
    (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ) (θ : ℝ) :
    M.theta h (θ + 2 * Real.pi) = M.theta h θ + 2 * Real.pi := by
  unfold BoxMap.theta
  rw [hper, M.hf₁_per]
  ring

theorem BoxMap.theta_bilip (M : BoxMap) {h : ℝ → Normal}
    (hbd : ∀ θ, ‖h θ‖ ≤ 1) (hlip : ∀ θ₁ θ₂, ‖h θ₁ - h θ₂‖ ≤ |θ₁ - θ₂|) (θ₁ θ₂ : ℝ) :
    (1 - M.b) * |θ₁ - θ₂| ≤ |M.theta h θ₁ - M.theta h θ₂| ∧
    |M.theta h θ₁ - M.theta h θ₂| ≤ (1 + M.b) * |θ₁ - θ₂| := by
  have hdiff : ‖((θ₁, h θ₁) : ℝ × Normal) - (θ₂, h θ₂)‖ = |θ₁ - θ₂| := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_eq_left (hlip θ₁ θ₂)
  have hf : |M.f₁ (θ₁, h θ₁) - M.f₁ (θ₂, h θ₂)| ≤ M.b * |θ₁ - θ₂| := by
    have hlip_f := M.f₁_lip (p := (θ₁, h θ₁)) (q := (θ₂, h θ₂)) (hbd θ₁) (hbd θ₂)
    rwa [hdiff] at hlip_f
  have hsub : M.theta h θ₁ - M.theta h θ₂ = (θ₁ - θ₂) + (M.f₁ (θ₁, h θ₁) - M.f₁ (θ₂, h θ₂)) := by
    unfold BoxMap.theta; ring
  constructor
  · have htri : |θ₁ - θ₂| ≤ |M.theta h θ₁ - M.theta h θ₂| +
        |M.f₁ (θ₁, h θ₁) - M.f₁ (θ₂, h θ₂)| := by
      have : θ₁ - θ₂ = (M.theta h θ₁ - M.theta h θ₂) - (M.f₁ (θ₁, h θ₁) - M.f₁ (θ₂, h θ₂)) := by
        linarith
      rw [this]; exact abs_sub _ _
    linarith
  · rw [hsub]
    calc
      |(θ₁ - θ₂) + (M.f₁ (θ₁, h θ₁) - M.f₁ (θ₂, h θ₂))|
          ≤ |θ₁ - θ₂| + |M.f₁ (θ₁, h θ₁) - M.f₁ (θ₂, h θ₂)| := abs_add_le _ _
      _ ≤ |θ₁ - θ₂| + M.b * |θ₁ - θ₂| := by linarith
      _ = (1 + M.b) * |θ₁ - θ₂| := by ring

theorem BoxMap.theta_strictMono (M : BoxMap) {h : ℝ → Normal}
    (hbd : ∀ θ, ‖h θ‖ ≤ 1) (hlip : ∀ θ₁ θ₂, ‖h θ₁ - h θ₂‖ ≤ |θ₁ - θ₂|) :
    StrictMono (M.theta h) := by
  intro θ₁ θ₂ hlt
  have hb := (M.theta_bilip hbd hlip θ₁ θ₂).1
  have hpos : 0 < 1 - M.b := by linarith [M.b_lt_inv200]
  have habs : 0 < |M.theta h θ₁ - M.theta h θ₂| :=
    lt_of_lt_of_le (mul_pos hpos (abs_pos.mpr (sub_ne_zero.mpr hlt.ne))) hb
  have hne : M.theta h θ₁ ≠ M.theta h θ₂ := sub_ne_zero.mp (abs_pos.mp habs)
  have hf := M.f₁_lip (p := (θ₁, h θ₁)) (q := (θ₂, h θ₂)) (hbd θ₁) (hbd θ₂)
  have hdiff : ‖((θ₁, h θ₁) : ℝ × Normal) - (θ₂, h θ₂)‖ = |θ₁ - θ₂| := by
    rw [Prod.norm_def, Real.norm_eq_abs]; exact max_eq_left (hlip θ₁ θ₂)
  rw [hdiff, abs_of_neg (sub_neg.mpr hlt)] at hf
  have hle : M.f₁ (θ₁, h θ₁) - M.f₁ (θ₂, h θ₂) ≤ M.b * (θ₂ - θ₁) := by
    have := (abs_le.mp hf).2; linarith
  have hsub : M.theta h θ₁ - M.theta h θ₂ = (θ₁ - θ₂) + (M.f₁ (θ₁, h θ₁) - M.f₁ (θ₂, h θ₂)) := by
    unfold BoxMap.theta; ring
  have hneg : M.theta h θ₁ - M.theta h θ₂ < 0 := by nlinarith [M.b_lt_inv200]
  linarith

theorem BoxMap.theta_bijective (M : BoxMap) {h : ℝ → Normal}
    (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ)
    (hbd : ∀ θ, ‖h θ‖ ≤ 1) (hlip : ∀ θ₁ θ₂, ‖h θ₁ - h θ₂‖ ≤ |θ₁ - θ₂|) :
    Bijective (M.theta h) := by
  have hsm := M.theta_strictMono hbd hlip
  refine ⟨hsm.injective, ?_⟩
  have hcont : Continuous (M.theta h) := by
    refine Metric.continuous_iff.mpr fun θ ε hε => ?_
    refine ⟨ε / (1 + M.b), div_pos hε (by linarith [M.hb_nonneg]), fun θ' hθ' => ?_⟩
    have hbd' := (M.theta_bilip hbd hlip θ' θ).2
    rw [Real.dist_eq] at hθ' ⊢
    have hmul : (1 + M.b) * |θ' - θ| < ε := by
      have := (lt_div_iff₀' (show 0 < 1 + M.b by linarith [M.hb_nonneg])).mp hθ'
      linarith
    linarith
  have htop : Tendsto (M.theta h) atTop atTop :=
    tendsto_atTop_mono (fun θ => by
      have := (abs_le.mp (M.f₁_val_bd (θ, h θ) (hbd θ))).1
      change θ + (M.θ₀ - M.b) ≤ θ + M.θ₀ + M.f₁ (θ, h θ); linarith)
      (tendsto_id.atTop_add tendsto_const_nhds)
  have hbot : Tendsto (M.theta h) atBot atBot :=
    tendsto_atBot_mono (fun θ => by
      have := (abs_le.mp (M.f₁_val_bd (θ, h θ) (hbd θ))).2
      change θ + M.θ₀ + M.f₁ (θ, h θ) ≤ θ + (M.θ₀ + M.b); linarith)
      (tendsto_id.atBot_add tendsto_const_nhds)
  exact hcont.surjective htop hbot

/-- Inverse of `Θ_h` for `h ∈ PerLip`. -/
noncomputable def BoxMap.thetaInv (M : BoxMap) (h : ℝ →ᵇ Normal) (hh : h ∈ PerLip) : ℝ → ℝ :=
  (Equiv.ofBijective (M.theta h) (M.theta_bijective hh.1 hh.2.1 hh.2.2)).symm

theorem BoxMap.theta_thetaInv (M : BoxMap) (h : ℝ →ᵇ Normal) (hh : h ∈ PerLip) (s : ℝ) :
    M.theta h (M.thetaInv h hh s) = s :=
  (Equiv.ofBijective (M.theta h) (M.theta_bijective hh.1 hh.2.1 hh.2.2)).apply_symm_apply s

theorem BoxMap.thetaInv_theta (M : BoxMap) (h : ℝ →ᵇ Normal) (hh : h ∈ PerLip) (θ : ℝ) :
    M.thetaInv h hh (M.theta h θ) = θ :=
  (Equiv.ofBijective (M.theta h) (M.theta_bijective hh.1 hh.2.1 hh.2.2)).symm_apply_apply θ

theorem BoxMap.thetaInv_add_two_pi (M : BoxMap) (h : ℝ →ᵇ Normal) (hh : h ∈ PerLip) (s : ℝ) :
    M.thetaInv h hh (s + 2 * Real.pi) = M.thetaInv h hh s + 2 * Real.pi := by
  apply (M.theta_bijective hh.1 hh.2.1 hh.2.2).1
  rw [M.theta_thetaInv, M.theta_add_two_pi hh.1, M.theta_thetaInv]

theorem BoxMap.thetaInv_lip (M : BoxMap) (h : ℝ →ᵇ Normal) (hh : h ∈ PerLip) (s₁ s₂ : ℝ) :
    |M.thetaInv h hh s₁ - M.thetaInv h hh s₂| ≤ (1 + 2 * M.b) * |s₁ - s₂| := by
  have h1 := (M.theta_bilip hh.2.1 hh.2.2 (M.thetaInv h hh s₁) (M.thetaInv h hh s₂)).1
  rw [M.theta_thetaInv, M.theta_thetaInv] at h1
  have hb := M.b_lt_inv200
  have hinv : (1 - M.b) * (1 + 2 * M.b) ≥ 1 := by nlinarith [M.hb_nonneg]
  nlinarith [abs_nonneg (s₁ - s₂), abs_nonneg (M.thetaInv h hh s₁ - M.thetaInv h hh s₂)]

theorem BoxMap.thetaInv_diff_le (M : BoxMap) {h k : ℝ →ᵇ Normal} (hh : h ∈ PerLip) (hk : k ∈ PerLip)
    (s : ℝ) : |M.thetaInv h hh s - M.thetaInv k hk s| ≤ 2 * M.b * ‖h - k‖ := by
  let t₁ := M.thetaInv h hh s
  let t₂ := M.thetaInv k hk s
  have h1 := (M.theta_bilip hh.2.1 hh.2.2 t₁ t₂).1
  have hth_eq : M.theta h t₁ = M.theta k t₂ := by
    change M.theta h (M.thetaInv h hh s) = M.theta k (M.thetaInv k hk s)
    rw [M.theta_thetaInv, M.theta_thetaInv]
  have hdif : |M.theta h t₁ - M.theta h t₂| ≤ M.b * ‖h - k‖ := by
    rw [hth_eq]
    have : M.theta k t₂ - M.theta h t₂ = M.f₁ (t₂, k t₂) - M.f₁ (t₂, h t₂) := by
      unfold BoxMap.theta; ring
    rw [this]
    have hf := M.f₁_lip (p := (t₂, k t₂)) (q := (t₂, h t₂)) (hk.2.1 t₂) (hh.2.1 t₂)
    have hnorm : ‖((t₂, k t₂) : ℝ × Normal) - (t₂, h t₂)‖ ≤ ‖h - k‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
      exact max_le (norm_nonneg _) (by
        have := BoundedContinuousFunction.norm_coe_le_norm (h - k) t₂
        simpa [norm_sub_rev] using this)
    exact le_trans hf (mul_le_mul_of_nonneg_left hnorm M.hb_nonneg)
  have hb := M.b_lt_inv200
  nlinarith [M.hb_nonneg, norm_nonneg (h - k), abs_nonneg (t₁ - t₂)]

theorem BoxMap.theta_diff_le (M : BoxMap) {h k : ℝ →ᵇ Normal} (hh : h ∈ PerLip) (hk : k ∈ PerLip)
    (θ : ℝ) : |M.theta h θ - M.theta k θ| ≤ M.b * ‖h - k‖ := by
  have : M.theta h θ - M.theta k θ = M.f₁ (θ, h θ) - M.f₁ (θ, k θ) := by
    unfold BoxMap.theta; ring
  rw [this]
  have hf := M.f₁_lip (p := (θ, h θ)) (q := (θ, k θ)) (hh.2.1 θ) (hk.2.1 θ)
  have hnorm : ‖((θ, h θ) : ℝ × Normal) - (θ, k θ)‖ ≤ ‖h - k‖ := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
    exact max_le (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm (h - k) θ)
  exact le_trans hf (mul_le_mul_of_nonneg_left hnorm M.hb_nonneg)

theorem BoxMap.gh_diff_le (M : BoxMap) {h k : ℝ →ᵇ Normal} (hh : h ∈ PerLip) (hk : k ∈ PerLip)
    (θ : ℝ) : ‖M.gh h θ - M.gh k θ‖ ≤ M.b * ‖h - k‖ := by
  have hg := M.g₁_lip (p := (θ, h θ)) (q := (θ, k θ)) (hh.2.1 θ) (hk.2.1 θ)
  have hnorm : ‖((θ, h θ) : ℝ × Normal) - (θ, k θ)‖ ≤ ‖h - k‖ := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
    exact max_le (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm (h - k) θ)
  exact le_trans hg (mul_le_mul_of_nonneg_left hnorm M.hb_nonneg)

theorem BoxMap.gh_lip (M : BoxMap) {h : ℝ →ᵇ Normal} (hh : h ∈ PerLip) (θ₁ θ₂ : ℝ) :
    ‖M.gh h θ₁ - M.gh h θ₂‖ ≤ M.b * |θ₁ - θ₂| := by
  have hdiff : ‖((θ₁, h θ₁) : ℝ × Normal) - (θ₂, h θ₂)‖ = |θ₁ - θ₂| := by
    rw [Prod.norm_def, Real.norm_eq_abs]; exact max_eq_left (hh.2.2 θ₁ θ₂)
  have hlip_g := M.g₁_lip (p := (θ₁, h θ₁)) (q := (θ₂, h θ₂)) (hh.2.1 θ₁) (hh.2.1 θ₂)
  rw [hdiff] at hlip_g; exact hlip_g

/-! ### Section 3: Graph transform operator `T`, contraction, and continuous dependence -/

/-- Coordinatewise graph transform on `PerLip`. -/
noncomputable def BoxMap.graphTransformFun (M : BoxMap) (h : ℝ →ᵇ Normal) (hh : h ∈ PerLip)
    (s : ℝ) : Normal :=
  let t := M.thetaInv h hh s
  let c₁ := if M.isStable₁ then
    M.d₁ * (h t).1 + (M.gh h t).1
  else
    M.d₁⁻¹ * ((h (M.theta h s)).1 - (M.gh h s).1)
  let c₂ := if M.isStable₂ then
    M.d₂ * (h t).2 + (M.gh h t).2
  else
    M.d₂⁻¹ * ((h (M.theta h s)).2 - (M.gh h s).2)
  (c₁, c₂)

private theorem coord_map_bounds {d : ℝ} (hd_pos : 0 < d) (isStab : Bool) {ν b : ℝ}
    (hν : 0 < ν) (hν2 : ν < 1 / 2) (hb0 : 0 ≤ b) (hb : b ≤ ν / 100)
    (hstab : if isStab then d ≤ 1 - ν else d⁻¹ ≤ 1 - ν)
    (h₁ : ℝ → ℝ) (θ ψ g : ℝ → ℝ)
    (hh_bd : ∀ s, |h₁ s| ≤ 1) (hh_lip : ∀ s₁ s₂, |h₁ s₁ - h₁ s₂| ≤ |s₁ - s₂|)
    (hg_bd : ∀ s, |g s| ≤ b) (hg_lip : ∀ s₁ s₂, |g s₁ - g s₂| ≤ b * |s₁ - s₂|)
    (hθ_lip : ∀ s₁ s₂, |θ s₁ - θ s₂| ≤ (1 + b) * |s₁ - s₂|)
    (hψ_lip : ∀ s₁ s₂, |ψ s₁ - ψ s₂| ≤ (1 + 2 * b) * |s₁ - s₂|) :
    let F : ℝ → ℝ := fun s =>
      if isStab then d * h₁ (ψ s) + g (ψ s) else d⁻¹ * (h₁ (θ s) - g s)
    (∀ s, |F s| ≤ 1) ∧ (∀ s₁ s₂, |F s₁ - F s₂| ≤ |s₁ - s₂|) := by
  intro F
  cases isStab with
  | true =>
    have hd_le : d ≤ 1 - ν := by simpa using hstab
    constructor
    · intro s
      show |d * h₁ (ψ s) + g (ψ s)| ≤ 1
      have h1 : |d * h₁ (ψ s) + g (ψ s)| ≤ d * |h₁ (ψ s)| + |g (ψ s)| := by
        calc _ ≤ |d * h₁ (ψ s)| + |g (ψ s)| := abs_add_le _ _
             _ = d * |h₁ (ψ s)| + |g (ψ s)| := by rw [abs_mul, abs_of_pos hd_pos]
      nlinarith [hh_bd (ψ s), hg_bd (ψ s)]
    · intro s₁ s₂
      show |(d * h₁ (ψ s₁) + g (ψ s₁)) - (d * h₁ (ψ s₂) + g (ψ s₂))| ≤ |s₁ - s₂|
      have heq : (d * h₁ (ψ s₁) + g (ψ s₁)) - (d * h₁ (ψ s₂) + g (ψ s₂)) =
          d * (h₁ (ψ s₁) - h₁ (ψ s₂)) + (g (ψ s₁) - g (ψ s₂)) := by ring
      have h1 : |(d * h₁ (ψ s₁) + g (ψ s₁)) - (d * h₁ (ψ s₂) + g (ψ s₂))| ≤
          d * |h₁ (ψ s₁) - h₁ (ψ s₂)| + |g (ψ s₁) - g (ψ s₂)| := by
        rw [heq]
        calc _ ≤ |d * (h₁ (ψ s₁) - h₁ (ψ s₂))| + |g (ψ s₁) - g (ψ s₂)| := abs_add_le _ _
             _ = d * |h₁ (ψ s₁) - h₁ (ψ s₂)| + |g (ψ s₁) - g (ψ s₂)| := by
                  rw [abs_mul, abs_of_pos hd_pos]
      have hstep : d * |h₁ (ψ s₁) - h₁ (ψ s₂)| + |g (ψ s₁) - g (ψ s₂)| ≤
          (1 - ν + b) * ((1 + 2 * b) * |s₁ - s₂|) := by
        have hp1 := hh_lip (ψ s₁) (ψ s₂)
        have hp2 := hg_lip (ψ s₁) (ψ s₂)
        have hp3 := hψ_lip s₁ s₂
        calc d * |h₁ (ψ s₁) - h₁ (ψ s₂)| + |g (ψ s₁) - g (ψ s₂)|
            ≤ (1 - ν) * |ψ s₁ - ψ s₂| + b * |ψ s₁ - ψ s₂| :=
              add_le_add (mul_le_mul hd_le hp1 (abs_nonneg _) (by linarith)) hp2
          _ = (1 - ν + b) * |ψ s₁ - ψ s₂| := by ring
          _ ≤ (1 - ν + b) * ((1 + 2 * b) * |s₁ - s₂|) :=
              mul_le_mul_of_nonneg_left hp3 (by linarith)
      have hfac : (1 - ν + b) * (1 + 2 * b) ≤ 1 := by nlinarith
      calc _ ≤ (1 - ν + b) * ((1 + 2 * b) * |s₁ - s₂|) := le_trans h1 hstep
           _ = ((1 - ν + b) * (1 + 2 * b)) * |s₁ - s₂| := by ring
           _ ≤ 1 * |s₁ - s₂| := mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
           _ = |s₁ - s₂| := one_mul _
  | false =>
    have hdi_le : d⁻¹ ≤ 1 - ν := by simpa using hstab
    have hdi_pos : 0 < d⁻¹ := inv_pos.mpr hd_pos
    constructor
    · intro s
      show |d⁻¹ * (h₁ (θ s) - g s)| ≤ 1
      rw [abs_mul, abs_of_pos hdi_pos]
      have hsub : |h₁ (θ s) - g s| ≤ 1 + b :=
        le_trans (abs_sub _ _) (by linarith [hh_bd (θ s), hg_bd s])
      nlinarith
    · intro s₁ s₂
      show |d⁻¹ * (h₁ (θ s₁) - g s₁) - d⁻¹ * (h₁ (θ s₂) - g s₂)| ≤ |s₁ - s₂|
      have heq : d⁻¹ * (h₁ (θ s₁) - g s₁) - d⁻¹ * (h₁ (θ s₂) - g s₂) =
          d⁻¹ * ((h₁ (θ s₁) - h₁ (θ s₂)) - (g s₁ - g s₂)) := by ring
      rw [heq, abs_mul, abs_of_pos hdi_pos]
      have hsub : |(h₁ (θ s₁) - h₁ (θ s₂)) - (g s₁ - g s₂)| ≤ (1 + 2 * b) * |s₁ - s₂| := by
        calc
          _ ≤ |h₁ (θ s₁) - h₁ (θ s₂)| + |g s₁ - g s₂| := abs_sub _ _
          _ ≤ |θ s₁ - θ s₂| + b * |s₁ - s₂| := add_le_add (hh_lip _ _) (hg_lip _ _)
          _ ≤ (1 + b) * |s₁ - s₂| + b * |s₁ - s₂| := by linarith [hθ_lip s₁ s₂]
          _ = (1 + 2 * b) * |s₁ - s₂| := by ring
      have hfac : d⁻¹ * (1 + 2 * b) ≤ 1 := by
        calc d⁻¹ * (1 + 2 * b) ≤ (1 - ν) * (1 + 2 * b) :=
              mul_le_mul_of_nonneg_right hdi_le (by linarith)
          _ ≤ 1 := by nlinarith
      calc d⁻¹ * |(h₁ (θ s₁) - h₁ (θ s₂)) - (g s₁ - g s₂)|
          ≤ d⁻¹ * ((1 + 2 * b) * |s₁ - s₂|) :=
            mul_le_mul_of_nonneg_left hsub hdi_pos.le
        _ = (d⁻¹ * (1 + 2 * b)) * |s₁ - s₂| := by ring
        _ ≤ 1 * |s₁ - s₂| := mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
        _ = |s₁ - s₂| := one_mul _

private theorem coord_map_contract {d : ℝ} (hd_pos : 0 < d) (isStab : Bool) {ν b : ℝ}
    (hν : 0 < ν) (hν2 : ν < 1 / 2) (hb0 : 0 ≤ b) (hb : b ≤ ν / 100)
    (hstab : if isStab then d ≤ 1 - ν else d⁻¹ ≤ 1 - ν)
    (h₁ k₁ : ℝ → ℝ) (θh θk ψh ψk gh gk : ℝ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hhk : ∀ s, |h₁ s - k₁ s| ≤ D)
    (hk_lip : ∀ s₁ s₂, |k₁ s₁ - k₁ s₂| ≤ |s₁ - s₂|)
    (hh_lip : ∀ s₁ s₂, |h₁ s₁ - h₁ s₂| ≤ |s₁ - s₂|)
    (hgk_lip : ∀ s₁ s₂, |gk s₁ - gk s₂| ≤ b * |s₁ - s₂|)
    (hθ_diff : ∀ s, |θh s - θk s| ≤ b * D)
    (hψ_diff : ∀ s, |ψh s - ψk s| ≤ 2 * b * D)
    (hg_diff : ∀ s, |gh s - gk s| ≤ b * D) (s : ℝ) :
    |(if isStab then d * h₁ (ψh s) + gh (ψh s) else d⁻¹ * (h₁ (θh s) - gh s)) -
     (if isStab then d * k₁ (ψk s) + gk (ψk s) else d⁻¹ * (k₁ (θk s) - gk s))|
      ≤ (1 - ν / 2) * D := by
  cases isStab with
  | true =>
    have hd_le : d ≤ 1 - ν := by simpa using hstab
    simp only [↓reduceIte]
    have heq : (d * h₁ (ψh s) + gh (ψh s)) - (d * k₁ (ψk s) + gk (ψk s)) =
        d * (h₁ (ψh s) - k₁ (ψh s)) + d * (k₁ (ψh s) - k₁ (ψk s)) +
        (gh (ψh s) - gk (ψh s)) + (gk (ψh s) - gk (ψk s)) := by ring
    rw [heq]
    have htri : |d * (h₁ (ψh s) - k₁ (ψh s)) + d * (k₁ (ψh s) - k₁ (ψk s)) +
        (gh (ψh s) - gk (ψh s)) + (gk (ψh s) - gk (ψk s))| ≤
        d * |h₁ (ψh s) - k₁ (ψh s)| + d * |k₁ (ψh s) - k₁ (ψk s)| +
        |gh (ψh s) - gk (ψh s)| + |gk (ψh s) - gk (ψk s)| := by
      have h1 := abs_add_le (d * (h₁ (ψh s) - k₁ (ψh s)) + d * (k₁ (ψh s) - k₁ (ψk s)) +
        (gh (ψh s) - gk (ψh s))) (gk (ψh s) - gk (ψk s))
      have h2 := abs_add_le (d * (h₁ (ψh s) - k₁ (ψh s)) + d * (k₁ (ψh s) - k₁ (ψk s)))
        (gh (ψh s) - gk (ψh s))
      have h3 := abs_add_le (d * (h₁ (ψh s) - k₁ (ψh s))) (d * (k₁ (ψh s) - k₁ (ψk s)))
      rw [abs_mul, abs_of_pos hd_pos] at h3
      rw [abs_mul, abs_of_pos hd_pos] at h3
      linarith
    have hb1 : |h₁ (ψh s) - k₁ (ψh s)| ≤ D := hhk _
    have hb2 : |k₁ (ψh s) - k₁ (ψk s)| ≤ 2 * b * D :=
      le_trans (hk_lip _ _) (hψ_diff s)
    have hb3 : |gh (ψh s) - gk (ψh s)| ≤ b * D := hg_diff _
    have hb4 : |gk (ψh s) - gk (ψk s)| ≤ b * (2 * b * D) :=
      le_trans (hgk_lip _ _) (mul_le_mul_of_nonneg_left (hψ_diff s) hb0)
    have hsum : d * |h₁ (ψh s) - k₁ (ψh s)| + d * |k₁ (ψh s) - k₁ (ψk s)| +
        |gh (ψh s) - gk (ψh s)| + |gk (ψh s) - gk (ψk s)| ≤
        ((1 - ν) * (1 + 2 * b) + b + 2 * b ^ 2) * D := by
      have t1 : d * |h₁ (ψh s) - k₁ (ψh s)| ≤ (1 - ν) * D :=
        mul_le_mul hd_le hb1 (abs_nonneg _) (by linarith)
      have t2 : d * |k₁ (ψh s) - k₁ (ψk s)| ≤ (1 - ν) * (2 * b * D) :=
        mul_le_mul hd_le hb2 (abs_nonneg _) (by linarith)
      linarith
    have hfac : (1 - ν) * (1 + 2 * b) + b + 2 * b ^ 2 ≤ 1 - ν / 2 := by nlinarith
    exact le_trans htri (le_trans hsum (mul_le_mul_of_nonneg_right hfac hD))
  | false =>
    have hdi_le : d⁻¹ ≤ 1 - ν := by simpa using hstab
    have hdi_pos : 0 < d⁻¹ := inv_pos.mpr hd_pos
    simp only [Bool.false_eq_true, ↓reduceIte]
    have heq : d⁻¹ * (h₁ (θh s) - gh s) - d⁻¹ * (k₁ (θk s) - gk s) =
        d⁻¹ * ((h₁ (θh s) - h₁ (θk s)) + (h₁ (θk s) - k₁ (θk s)) - (gh s - gk s)) := by ring
    rw [heq, abs_mul, abs_of_pos hdi_pos]
    have htri : |(h₁ (θh s) - h₁ (θk s)) + (h₁ (θk s) - k₁ (θk s)) - (gh s - gk s)| ≤
        |h₁ (θh s) - h₁ (θk s)| + |h₁ (θk s) - k₁ (θk s)| + |gh s - gk s| := by
      calc _ ≤ |(h₁ (θh s) - h₁ (θk s)) + (h₁ (θk s) - k₁ (θk s))| + |gh s - gk s| := abs_sub _ _
           _ ≤ _ := by linarith [abs_add_le (h₁ (θh s) - h₁ (θk s)) (h₁ (θk s) - k₁ (θk s))]
    have hb1 : |h₁ (θh s) - h₁ (θk s)| ≤ b * D := le_trans (hh_lip _ _) (hθ_diff s)
    have hb2 : |h₁ (θk s) - k₁ (θk s)| ≤ D := hhk _
    have hb3 : |gh s - gk s| ≤ b * D := hg_diff _
    have hfac : (1 - ν) * (1 + 2 * b) ≤ 1 - ν / 2 := by nlinarith
    calc d⁻¹ * |(h₁ (θh s) - h₁ (θk s)) + (h₁ (θk s) - k₁ (θk s)) - (gh s - gk s)|
        ≤ (1 - ν) * ((1 + 2 * b) * D) :=
          mul_le_mul hdi_le (by linarith) (abs_nonneg _) (by linarith)
      _ = ((1 - ν) * (1 + 2 * b)) * D := by ring
      _ ≤ (1 - ν / 2) * D := mul_le_mul_of_nonneg_right hfac hD

/-- Bundled graph transform `T : PerLip → PerLip` (extended by `0` outside `PerLip`). -/
noncomputable def BoxMap.graphOp (M : BoxMap) (h : ℝ →ᵇ Normal) : ℝ →ᵇ Normal := by
  classical
  exact if hh : h ∈ PerLip then
    BoundedContinuousFunction.mkOfBound
      { toFun := M.graphTransformFun h hh
        continuous_toFun := by
          have hlip : ∀ s₁ s₂, ‖M.graphTransformFun h hh s₁ - M.graphTransformFun h hh s₂‖ ≤
              |s₁ - s₂| := by
            intro s₁ s₂
            have hc1 := (coord_map_bounds M.d₁_pos M.isStable₁ M.hν_pos M.hν_lt M.hb_nonneg
              M.b_le_ν_div100 M.hstab₁ (fun s => (h s).1) (M.theta h) (M.thetaInv h hh)
              (fun s => (M.gh h s).1)
              (fun s => le_trans (le_max_left _ _) (hh.2.1 s))
              (fun a b => le_trans (le_max_left _ _) (hh.2.2 a b))
              (fun s => le_trans (le_max_left _ _) (M.g₁_val_bd (s, h s) (hh.2.1 s)))
              (fun a b => le_trans (le_max_left _ _) (M.gh_lip hh a b))
              (fun a b => (M.theta_bilip hh.2.1 hh.2.2 a b).2)
              (M.thetaInv_lip h hh)).2 s₁ s₂
            have hc2 := (coord_map_bounds M.d₂_pos M.isStable₂ M.hν_pos M.hν_lt M.hb_nonneg
              M.b_le_ν_div100 M.hstab₂ (fun s => (h s).2) (M.theta h) (M.thetaInv h hh)
              (fun s => (M.gh h s).2)
              (fun s => le_trans (le_max_right _ _) (hh.2.1 s))
              (fun a b => le_trans (le_max_right _ _) (hh.2.2 a b))
              (fun s => le_trans (le_max_right _ _) (M.g₁_val_bd (s, h s) (hh.2.1 s)))
              (fun a b => le_trans (le_max_right _ _) (M.gh_lip hh a b))
              (fun a b => (M.theta_bilip hh.2.1 hh.2.2 a b).2)
              (M.thetaInv_lip h hh)).2 s₁ s₂
            rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
            exact max_le hc1 hc2
          exact (LipschitzWith.of_dist_le_mul (K := 1) fun s₁ s₂ => by
            simpa [dist_eq_norm, Real.dist_eq] using hlip s₁ s₂).continuous }
      2 (fun s₁ s₂ => by
        have hbd : ∀ s, ‖M.graphTransformFun h hh s‖ ≤ 1 := by
          intro s
          have hc1 := (coord_map_bounds M.d₁_pos M.isStable₁ M.hν_pos M.hν_lt M.hb_nonneg
            M.b_le_ν_div100 M.hstab₁ (fun s => (h s).1) (M.theta h) (M.thetaInv h hh)
            (fun s => (M.gh h s).1)
            (fun s => le_trans (le_max_left _ _) (hh.2.1 s))
            (fun a b => le_trans (le_max_left _ _) (hh.2.2 a b))
            (fun s => le_trans (le_max_left _ _) (M.g₁_val_bd (s, h s) (hh.2.1 s)))
            (fun a b => le_trans (le_max_left _ _) (M.gh_lip hh a b))
            (fun a b => (M.theta_bilip hh.2.1 hh.2.2 a b).2)
            (M.thetaInv_lip h hh)).1 s
          have hc2 := (coord_map_bounds M.d₂_pos M.isStable₂ M.hν_pos M.hν_lt M.hb_nonneg
            M.b_le_ν_div100 M.hstab₂ (fun s => (h s).2) (M.theta h) (M.thetaInv h hh)
            (fun s => (M.gh h s).2)
            (fun s => le_trans (le_max_right _ _) (hh.2.1 s))
            (fun a b => le_trans (le_max_right _ _) (hh.2.2 a b))
            (fun s => le_trans (le_max_right _ _) (M.g₁_val_bd (s, h s) (hh.2.1 s)))
            (fun a b => le_trans (le_max_right _ _) (M.gh_lip hh a b))
            (fun a b => (M.theta_bilip hh.2.1 hh.2.2 a b).2)
            (M.thetaInv_lip h hh)).1 s
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_le hc1 hc2
        calc dist (M.graphTransformFun h hh s₁) (M.graphTransformFun h hh s₂)
            ≤ ‖M.graphTransformFun h hh s₁‖ + ‖M.graphTransformFun h hh s₂‖ := by
              rw [dist_eq_norm]; exact norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hbd s₁) (hbd s₂)
          _ = 2 := by norm_num)
  else 0

theorem BoxMap.graphOp_apply (M : BoxMap) {h : ℝ →ᵇ Normal} (hh : h ∈ PerLip) (s : ℝ) :
    M.graphOp h s = M.graphTransformFun h hh s := by
  classical
  simp [BoxMap.graphOp, hh]

theorem BoxMap.graphOp_mapsTo (M : BoxMap) : MapsTo M.graphOp PerLip PerLip := by
  intro h hh
  refine ⟨fun s => ?_, fun s => ?_, fun s₁ s₂ => ?_⟩
  · rw [M.graphOp_apply hh, M.graphOp_apply hh]
    unfold BoxMap.graphTransformFun
    have hth := M.theta_add_two_pi hh.1 s
    have hpsi := M.thetaInv_add_two_pi h hh s
    have hgh : ∀ t, M.gh h (t + 2 * Real.pi) = M.gh h t := fun t => by
      unfold BoxMap.gh; rw [hh.1, M.hg₁_per]
    ext <;> dsimp only
    · cases M.isStable₁ <;> simp [hpsi, hth, hh.1, hgh]
    · cases M.isStable₂ <;> simp [hpsi, hth, hh.1, hgh]
  · rw [M.graphOp_apply hh]
    have hc1 := (coord_map_bounds M.d₁_pos M.isStable₁ M.hν_pos M.hν_lt M.hb_nonneg
      M.b_le_ν_div100 M.hstab₁ (fun s => (h s).1) (M.theta h) (M.thetaInv h hh)
      (fun s => (M.gh h s).1)
      (fun s => le_trans (le_max_left _ _) (hh.2.1 s))
      (fun a b => le_trans (le_max_left _ _) (hh.2.2 a b))
      (fun s => le_trans (le_max_left _ _) (M.g₁_val_bd (s, h s) (hh.2.1 s)))
      (fun a b => le_trans (le_max_left _ _) (M.gh_lip hh a b))
      (fun a b => (M.theta_bilip hh.2.1 hh.2.2 a b).2)
      (M.thetaInv_lip h hh)).1 s
    have hc2 := (coord_map_bounds M.d₂_pos M.isStable₂ M.hν_pos M.hν_lt M.hb_nonneg
      M.b_le_ν_div100 M.hstab₂ (fun s => (h s).2) (M.theta h) (M.thetaInv h hh)
      (fun s => (M.gh h s).2)
      (fun s => le_trans (le_max_right _ _) (hh.2.1 s))
      (fun a b => le_trans (le_max_right _ _) (hh.2.2 a b))
      (fun s => le_trans (le_max_right _ _) (M.g₁_val_bd (s, h s) (hh.2.1 s)))
      (fun a b => le_trans (le_max_right _ _) (M.gh_lip hh a b))
      (fun a b => (M.theta_bilip hh.2.1 hh.2.2 a b).2)
      (M.thetaInv_lip h hh)).1 s
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hc1 hc2
  · rw [M.graphOp_apply hh, M.graphOp_apply hh]
    have hc1 := (coord_map_bounds M.d₁_pos M.isStable₁ M.hν_pos M.hν_lt M.hb_nonneg
      M.b_le_ν_div100 M.hstab₁ (fun s => (h s).1) (M.theta h) (M.thetaInv h hh)
      (fun s => (M.gh h s).1)
      (fun s => le_trans (le_max_left _ _) (hh.2.1 s))
      (fun a b => le_trans (le_max_left _ _) (hh.2.2 a b))
      (fun s => le_trans (le_max_left _ _) (M.g₁_val_bd (s, h s) (hh.2.1 s)))
      (fun a b => le_trans (le_max_left _ _) (M.gh_lip hh a b))
      (fun a b => (M.theta_bilip hh.2.1 hh.2.2 a b).2)
      (M.thetaInv_lip h hh)).2 s₁ s₂
    have hc2 := (coord_map_bounds M.d₂_pos M.isStable₂ M.hν_pos M.hν_lt M.hb_nonneg
      M.b_le_ν_div100 M.hstab₂ (fun s => (h s).2) (M.theta h) (M.thetaInv h hh)
      (fun s => (M.gh h s).2)
      (fun s => le_trans (le_max_right _ _) (hh.2.1 s))
      (fun a b => le_trans (le_max_right _ _) (hh.2.2 a b))
      (fun s => le_trans (le_max_right _ _) (M.g₁_val_bd (s, h s) (hh.2.1 s)))
      (fun a b => le_trans (le_max_right _ _) (M.gh_lip hh a b))
      (fun a b => (M.theta_bilip hh.2.1 hh.2.2 a b).2)
      (M.thetaInv_lip h hh)).2 s₁ s₂
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hc1 hc2

theorem BoxMap.graphOp_dist_le (M : BoxMap) {h k : ℝ →ᵇ Normal}
    (hh : h ∈ PerLip) (hk : k ∈ PerLip) :
    dist (M.graphOp h) (M.graphOp k) ≤ (1 - M.ν / 2) * dist h k := by
  have hK_nn : 0 ≤ (1 - M.ν / 2) * ‖h - k‖ :=
    mul_nonneg (by linarith [M.hν_lt]) (norm_nonneg _)
  rw [dist_eq_norm, dist_eq_norm, BoundedContinuousFunction.norm_le hK_nn]
  intro s
  rw [BoundedContinuousFunction.sub_apply, M.graphOp_apply hh, M.graphOp_apply hk]
  have hc1 := coord_map_contract M.d₁_pos M.isStable₁ M.hν_pos M.hν_lt M.hb_nonneg
    M.b_le_ν_div100 M.hstab₁ (fun t => (h t).1) (fun t => (k t).1)
    (M.theta h) (M.theta k) (M.thetaInv h hh) (M.thetaInv k hk)
    (fun t => (M.gh h t).1) (fun t => (M.gh k t).1) (norm_nonneg (h - k))
    (fun t => le_trans (le_max_left _ _) (BoundedContinuousFunction.norm_coe_le_norm (h - k) t))
    (fun a b => le_trans (le_max_left _ _) (hk.2.2 a b))
    (fun a b => le_trans (le_max_left _ _) (hh.2.2 a b))
    (fun a b => le_trans (le_max_left _ _) (M.gh_lip hk a b))
    (M.theta_diff_le hh hk)
    (M.thetaInv_diff_le hh hk)
    (fun t => le_trans (le_max_left _ _) (M.gh_diff_le hh hk t)) s
  have hc2 := coord_map_contract M.d₂_pos M.isStable₂ M.hν_pos M.hν_lt M.hb_nonneg
    M.b_le_ν_div100 M.hstab₂ (fun t => (h t).2) (fun t => (k t).2)
    (M.theta h) (M.theta k) (M.thetaInv h hh) (M.thetaInv k hk)
    (fun t => (M.gh h t).2) (fun t => (M.gh k t).2) (norm_nonneg (h - k))
    (fun t => le_trans (le_max_right _ _) (BoundedContinuousFunction.norm_coe_le_norm (h - k) t))
    (fun a b => le_trans (le_max_right _ _) (hk.2.2 a b))
    (fun a b => le_trans (le_max_right _ _) (hh.2.2 a b))
    (fun a b => le_trans (le_max_right _ _) (M.gh_lip hk a b))
    (M.theta_diff_le hh hk)
    (M.thetaInv_diff_le hh hk)
    (fun t => le_trans (le_max_right _ _) (M.gh_diff_le hh hk t)) s
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le hc1 hc2

/-- The contraction constant `1 - ν/2` on `PerLip`. -/
noncomputable def BoxMap.contractK (M : BoxMap) : NNReal :=
  ⟨1 - M.ν / 2, by linarith [M.hν_lt]⟩

theorem BoxMap.graphOp_contracting (M : BoxMap) :
    ContractingWith M.contractK (M.graphOp_mapsTo.restrict M.graphOp PerLip PerLip) := by
  refine ⟨?_, ?_⟩
  · change (1 - M.ν / 2 : ℝ) < 1; linarith [M.hν_pos]
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    exact M.graphOp_dist_le x.2 y.2

/-- Fixed point `h_*` in the closed subtype `PerLip`. -/
noncomputable def BoxMap.fixedGraphSub (M : BoxMap) : PerLip :=
  letI : CompleteSpace PerLip := PerLip_isComplete.completeSpace_coe
  letI : Nonempty PerLip := ⟨⟨0, zero_mem_PerLip⟩⟩
  M.graphOp_contracting.fixedPoint _

/-- Unique fixed point `h_* ∈ PerLip` of the graph transform. -/
noncomputable def BoxMap.fixedGraph (M : BoxMap) : ℝ →ᵇ Normal :=
  M.fixedGraphSub.1

theorem BoxMap.fixedGraph_mem (M : BoxMap) : M.fixedGraph ∈ PerLip :=
  M.fixedGraphSub.2

theorem BoxMap.fixedGraph_isFixedPt (M : BoxMap) :
    M.graphOp M.fixedGraph = M.fixedGraph := by
  letI : CompleteSpace PerLip := PerLip_isComplete.completeSpace_coe
  letI : Nonempty PerLip := ⟨⟨0, zero_mem_PerLip⟩⟩
  have hfp := M.graphOp_contracting.fixedPoint_isFixedPt
  exact congrArg Subtype.val hfp

theorem BoxMap.fixedGraph_unique (M : BoxMap) {h : ℝ →ᵇ Normal} (hh : h ∈ PerLip)
    (hfp : M.graphOp h = h) : h = M.fixedGraph := by
  letI : CompleteSpace PerLip := PerLip_isComplete.completeSpace_coe
  letI : Nonempty PerLip := ⟨⟨0, zero_mem_PerLip⟩⟩
  have hsub : IsFixedPt (M.graphOp_mapsTo.restrict M.graphOp PerLip PerLip) ⟨h, hh⟩ :=
    Subtype.ext hfp
  exact congrArg Subtype.val (M.graphOp_contracting.fixedPoint_unique hsub)

theorem BoxMap.tendsto_iterate_fixedGraph (M : BoxMap) :
    Tendsto (fun n : ℕ => (M.graphOp^[n]) 0) atTop (𝓝 M.fixedGraph) := by
  letI : CompleteSpace PerLip := PerLip_isComplete.completeSpace_coe
  letI : Nonempty PerLip := ⟨⟨0, zero_mem_PerLip⟩⟩
  have ht := M.graphOp_contracting.tendsto_iterate_fixedPoint ⟨0, zero_mem_PerLip⟩
  have hval := (continuous_subtype_val.tendsto M.fixedGraphSub).comp ht
  have heq : ∀ n : ℕ, ((M.graphOp_mapsTo.restrict M.graphOp PerLip PerLip)^[n]
      ⟨0, zero_mem_PerLip⟩).1 = (M.graphOp^[n]) 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change M.graphOp (((M.graphOp_mapsTo.restrict M.graphOp PerLip PerLip)^[n]
        ⟨0, zero_mem_PerLip⟩).1) = _
      rw [ih]
  exact hval.congr heq

theorem BoxMap.fixedGraph_invariant (M : BoxMap) (θ : ℝ) :
    M.step (θ, M.fixedGraph θ) =
      (M.theta M.fixedGraph θ, M.fixedGraph (M.theta M.fixedGraph θ)) := by
  have hh := M.fixedGraph_mem
  have hfp : ∀ s, M.graphTransformFun M.fixedGraph hh s = M.fixedGraph s := fun s => by
    rw [← M.graphOp_apply hh, M.fixedGraph_isFixedPt]
  unfold BoxMap.step
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · cases hst : M.isStable₁ with
    | true =>
      have := congrArg Prod.fst (hfp (M.theta M.fixedGraph θ))
      unfold BoxMap.graphTransformFun at this
      simp only [hst, ↓reduceIte, M.thetaInv_theta M.fixedGraph hh θ] at this
      exact this
    | false =>
      have := congrArg Prod.fst (hfp θ)
      unfold BoxMap.graphTransformFun at this
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at this
      have hd : M.d₁ ≠ 0 := M.d₁_pos.ne'
      have hmul := congrArg (M.d₁ * ·) this
      dsimp only [BoxMap.gh] at hmul ⊢
      field_simp [hd] at hmul
      linarith
  · cases hst : M.isStable₂ with
    | true =>
      have := congrArg Prod.snd (hfp (M.theta M.fixedGraph θ))
      unfold BoxMap.graphTransformFun at this
      simp only [hst, ↓reduceIte, M.thetaInv_theta M.fixedGraph hh θ] at this
      exact this
    | false =>
      have := congrArg Prod.snd (hfp θ)
      unfold BoxMap.graphTransformFun at this
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at this
      have hd : M.d₂ ≠ 0 := M.d₂_pos.ne'
      have hmul := congrArg (M.d₂ * ·) this
      dsimp only [BoxMap.gh] at hmul ⊢
      field_simp [hd] at hmul
      linarith

/-- Continuous dependence of the fixed graph on perturbations of `(θ₀, f₁, g₁)`. -/
theorem graphFixed_dist_le (M₁ M₂ : BoxMap)
    (hd₁ : M₁.d₁ = M₂.d₁) (hd₂ : M₁.d₂ = M₂.d₂)
    (hs₁ : M₁.isStable₁ = M₂.isStable₁) (hs₂ : M₁.isStable₂ = M₂.isStable₂)
    (hν : M₁.ν = M₂.ν)
    {η : ℝ} (hη : 0 ≤ η)
    (hθ : |M₁.θ₀ - M₂.θ₀| ≤ η)
    (hf : ∀ θ u, ‖u‖ ≤ 1 → |M₁.f₁ (θ, u) - M₂.f₁ (θ, u)| ≤ η)
    (hg : ∀ θ u, ‖u‖ ≤ 1 → ‖M₁.g₁ (θ, u) - M₂.g₁ (θ, u)‖ ≤ η) :
    dist M₁.fixedGraph M₂.fixedGraph ≤ 12 * η / M₁.ν := by
  have hh₂ : M₂.fixedGraph ∈ PerLip := M₂.fixedGraph_mem
  have hh₁ : M₁.fixedGraph ∈ PerLip := M₁.fixedGraph_mem
  have hθ_diff : ∀ t, |M₁.theta M₂.fixedGraph t - M₂.theta M₂.fixedGraph t| ≤ 2 * η := by
    intro t
    have : M₁.theta M₂.fixedGraph t - M₂.theta M₂.fixedGraph t =
        (M₁.θ₀ - M₂.θ₀) + (M₁.f₁ (t, M₂.fixedGraph t) - M₂.f₁ (t, M₂.fixedGraph t)) := by
      unfold BoxMap.theta; ring
    rw [this]
    calc _ ≤ |M₁.θ₀ - M₂.θ₀| + |M₁.f₁ (t, M₂.fixedGraph t) - M₂.f₁ (t, M₂.fixedGraph t)| :=
            abs_add_le _ _
         _ ≤ η + η := add_le_add hθ (hf t (M₂.fixedGraph t) (hh₂.2.1 t))
         _ = 2 * η := by ring
  have hpsi_diff : ∀ s, |M₁.thetaInv M₂.fixedGraph hh₂ s - M₂.thetaInv M₂.fixedGraph hh₂ s| ≤
      4 * η := by
    intro s
    let t₁ := M₁.thetaInv M₂.fixedGraph hh₂ s
    let t₂ := M₂.thetaInv M₂.fixedGraph hh₂ s
    have h1 := (M₁.theta_bilip hh₂.2.1 hh₂.2.2 t₁ t₂).1
    have hth_eq : M₁.theta M₂.fixedGraph t₁ = M₂.theta M₂.fixedGraph t₂ := by
      change M₁.theta M₂.fixedGraph (M₁.thetaInv M₂.fixedGraph hh₂ s) =
        M₂.theta M₂.fixedGraph (M₂.thetaInv M₂.fixedGraph hh₂ s)
      rw [M₁.theta_thetaInv, M₂.theta_thetaInv]
    rw [hth_eq] at h1
    have hd := hθ_diff t₂
    rw [abs_sub_comm] at hd
    have hb := M₁.b_lt_inv200
    nlinarith [abs_nonneg (t₁ - t₂)]
  have hstep_bd : dist (M₁.graphOp M₂.fixedGraph) (M₂.graphOp M₂.fixedGraph) ≤ 6 * η := by
    rw [dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
    intro s
    rw [BoundedContinuousFunction.sub_apply, M₁.graphOp_apply hh₂, M₂.graphOp_apply hh₂]
    have hcoord : ∀ (d : ℝ) (hd_pos : 0 < d) (isStab : Bool)
        (hstab : if isStab then d ≤ 1 - M₁.ν else d⁻¹ ≤ 1 - M₁.ν)
        (h₀ g₁ g₂ : ℝ → ℝ)
        (hh_lip : ∀ a b, |h₀ a - h₀ b| ≤ |a - b|)
        (hg₂_lip : ∀ a b, |g₂ a - g₂ b| ≤ M₂.b * |a - b|)
        (hg_d : ∀ t, |g₁ t - g₂ t| ≤ η),
        |(if isStab then d * h₀ (M₁.thetaInv M₂.fixedGraph hh₂ s) +
              g₁ (M₁.thetaInv M₂.fixedGraph hh₂ s)
          else d⁻¹ * (h₀ (M₁.theta M₂.fixedGraph s) - g₁ s)) -
         (if isStab then d * h₀ (M₂.thetaInv M₂.fixedGraph hh₂ s) +
              g₂ (M₂.thetaInv M₂.fixedGraph hh₂ s)
          else d⁻¹ * (h₀ (M₂.theta M₂.fixedGraph s) - g₂ s))| ≤ 6 * η := by
      intro d hd_pos isStab hstab h₀ g₁ g₂ hh_lip hg₂_lip hg_d
      cases isStab with
      | true =>
        have hd_le : d ≤ 1 - M₁.ν := by simpa using hstab
        simp only [↓reduceIte]
        set t₁ := M₁.thetaInv M₂.fixedGraph hh₂ s
        set t₂ := M₂.thetaInv M₂.fixedGraph hh₂ s
        have heq : (d * h₀ t₁ + g₁ t₁) - (d * h₀ t₂ + g₂ t₂) =
            d * (h₀ t₁ - h₀ t₂) + (g₁ t₁ - g₂ t₁) + (g₂ t₁ - g₂ t₂) := by ring
        rw [heq]
        have htri : |d * (h₀ t₁ - h₀ t₂) + (g₁ t₁ - g₂ t₁) + (g₂ t₁ - g₂ t₂)| ≤
            d * |h₀ t₁ - h₀ t₂| + |g₁ t₁ - g₂ t₁| + |g₂ t₁ - g₂ t₂| := by
          have h1 := abs_add_le (d * (h₀ t₁ - h₀ t₂) + (g₁ t₁ - g₂ t₁)) (g₂ t₁ - g₂ t₂)
          have h2 := abs_add_le (d * (h₀ t₁ - h₀ t₂)) (g₁ t₁ - g₂ t₁)
          rw [abs_mul, abs_of_pos hd_pos] at h2; linarith
        have h1 : |h₀ t₁ - h₀ t₂| ≤ 4 * η := le_trans (hh_lip t₁ t₂) (hpsi_diff s)
        have h2 : |g₁ t₁ - g₂ t₁| ≤ η := hg_d t₁
        have h3 : |g₂ t₁ - g₂ t₂| ≤ M₂.b * (4 * η) :=
          le_trans (hg₂_lip t₁ t₂) (mul_le_mul_of_nonneg_left (hpsi_diff s) M₂.hb_nonneg)
        have hν1 := M₁.hν_pos; have hb2 := M₂.b_lt_inv200
        nlinarith
      | false =>
        have hdi_le : d⁻¹ ≤ 1 - M₁.ν := by simpa using hstab
        have hdi_pos : 0 < d⁻¹ := inv_pos.mpr hd_pos
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : d⁻¹ * (h₀ (M₁.theta M₂.fixedGraph s) - g₁ s) -
            d⁻¹ * (h₀ (M₂.theta M₂.fixedGraph s) - g₂ s) =
            d⁻¹ * ((h₀ (M₁.theta M₂.fixedGraph s) - h₀ (M₂.theta M₂.fixedGraph s)) -
              (g₁ s - g₂ s)) := by ring
        rw [heq, abs_mul, abs_of_pos hdi_pos]
        have htri : |(h₀ (M₁.theta M₂.fixedGraph s) - h₀ (M₂.theta M₂.fixedGraph s)) -
            (g₁ s - g₂ s)| ≤ 2 * η + η := by
          calc _ ≤ |h₀ (M₁.theta M₂.fixedGraph s) - h₀ (M₂.theta M₂.fixedGraph s)| +
                  |g₁ s - g₂ s| := abs_sub _ _
               _ ≤ |M₁.theta M₂.fixedGraph s - M₂.theta M₂.fixedGraph s| + |g₁ s - g₂ s| :=
                  add_le_add (hh_lip _ _) le_rfl
               _ ≤ 2 * η + η := add_le_add (hθ_diff s) (hg_d s)
        have hν1 := M₁.hν_pos
        nlinarith
    have hc1 := hcoord M₁.d₁ M₁.d₁_pos M₁.isStable₁ M₁.hstab₁
      (fun t => (M₂.fixedGraph t).1) (fun t => (M₁.gh M₂.fixedGraph t).1)
      (fun t => (M₂.gh M₂.fixedGraph t).1)
      (fun a b => le_trans (le_max_left _ _) (hh₂.2.2 a b))
      (fun a b => le_trans (le_max_left _ _) (M₂.gh_lip hh₂ a b))
      (fun t => le_trans (le_max_left _ _) (hg t (M₂.fixedGraph t) (hh₂.2.1 t)))
    have hc2 := hcoord M₁.d₂ M₁.d₂_pos M₁.isStable₂ M₁.hstab₂
      (fun t => (M₂.fixedGraph t).2) (fun t => (M₁.gh M₂.fixedGraph t).2)
      (fun t => (M₂.gh M₂.fixedGraph t).2)
      (fun a b => le_trans (le_max_right _ _) (hh₂.2.2 a b))
      (fun a b => le_trans (le_max_right _ _) (M₂.gh_lip hh₂ a b))
      (fun t => le_trans (le_max_right _ _) (hg t (M₂.fixedGraph t) (hh₂.2.1 t)))
    unfold BoxMap.graphTransformFun
    simp only [hd₁, hd₂, hs₁, hs₂] at hc1 hc2 ⊢
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hc1 hc2
  have htri : dist M₁.fixedGraph M₂.fixedGraph ≤
      (1 - M₁.ν / 2) * dist M₁.fixedGraph M₂.fixedGraph + 6 * η := by
    calc
      dist M₁.fixedGraph M₂.fixedGraph
          = dist (M₁.graphOp M₁.fixedGraph) (M₂.graphOp M₂.fixedGraph) := by
            rw [M₁.fixedGraph_isFixedPt, M₂.fixedGraph_isFixedPt]
      _ ≤ dist (M₁.graphOp M₁.fixedGraph) (M₁.graphOp M₂.fixedGraph) +
            dist (M₁.graphOp M₂.fixedGraph) (M₂.graphOp M₂.fixedGraph) := dist_triangle _ _ _
      _ ≤ (1 - M₁.ν / 2) * dist M₁.fixedGraph M₂.fixedGraph + 6 * η :=
            add_le_add (M₁.graphOp_dist_le hh₁ hh₂) hstep_bd
  have hmul : (M₁.ν / 2) * dist M₁.fixedGraph M₂.fixedGraph ≤ 6 * η := by linarith
  have hν_pos : 0 < M₁.ν := M₁.hν_pos
  rw [le_div_iff₀ hν_pos]
  linarith

/-! ### Section 4: Preservation of `C³` bounds under the graph transform -/

/-- The `C³` subset of `PerLip` with derivative bounds `≤ 1` through order `3`. -/
def PerC3 (h : ℝ →ᵇ Normal) : Prop :=
  h ∈ PerLip ∧
  ContDiff ℝ 3 (h : ℝ → Normal) ∧
  (∀ θ, ‖deriv (h : ℝ → Normal) θ‖ ≤ 1) ∧
  (∀ θ, ‖deriv (deriv (h : ℝ → Normal)) θ‖ ≤ 1) ∧
  (∀ θ, ‖deriv (deriv (deriv (h : ℝ → Normal))) θ‖ ≤ 1)

theorem zero_mem_PerC3 : PerC3 (0 : ℝ →ᵇ Normal) := by
  refine ⟨zero_mem_PerLip, contDiff_const, ?_, ?_, ?_⟩ <;>
    intro θ <;> simp

private theorem contDiff3_fderiv_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × Normal → E} {b : ℝ}
    (_hF : ContDiff ℝ 3 F)
    (hbd : ∀ k : ℕ, k ≤ 3 → ∀ p : ℝ × Normal, ‖p.2‖ ≤ 1 → ‖iteratedFDeriv ℝ k F p‖ ≤ b)
    (p : ℝ × Normal) (hu : ‖p.2‖ ≤ 1) :
    letI := ContinuousLinearMap.toNormedAddCommGroup (E := ℝ × Normal) (F := E) (σ₁₂ := RingHom.id ℝ)
    letI : NormedSpace ℝ ((ℝ × Normal) →L[ℝ] E) := inferInstance
    letI : NormedAddCommGroup ((ℝ × Normal) →L[ℝ] ((ℝ × Normal) →L[ℝ] E)) := inferInstance
    letI : NormedSpace ℝ ((ℝ × Normal) →L[ℝ] ((ℝ × Normal) →L[ℝ] E)) := inferInstance
    ‖F p‖ ≤ b ∧
    ‖fderiv ℝ F p‖ ≤ b ∧
    ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ b ∧
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) p‖ ≤ b := by
  letI := ContinuousLinearMap.toNormedAddCommGroup (E := ℝ × Normal) (F := E) (σ₁₂ := RingHom.id ℝ)
  letI : NormedSpace ℝ ((ℝ × Normal) →L[ℝ] E) := inferInstance
  letI : NormedAddCommGroup ((ℝ × Normal) →L[ℝ] ((ℝ × Normal) →L[ℝ] E)) := inferInstance
  letI : NormedSpace ℝ ((ℝ × Normal) →L[ℝ] ((ℝ × Normal) →L[ℝ] E)) := inferInstance
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [norm_iteratedFDeriv_zero] using hbd 0 (by omega) p hu
  · simpa [norm_iteratedFDeriv_one] using hbd 1 (by omega) p hu
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hbd 2 (by omega) p hu
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hbd 3 (by omega) p hu

/-- Derivatives of orders 0, 1, 2, 3 of `θ ↦ F (θ, h θ)` for `h ∈ PerC3` and `F` bounded by `b`. -/
private theorem deriv_le3_comp_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × Normal → E} {b : ℝ} (hb0 : 0 ≤ b)
    (hF : ContDiff ℝ 3 F)
    (hbd : ∀ k : ℕ, k ≤ 3 → ∀ p : ℝ × Normal, ‖p.2‖ ≤ 1 → ‖iteratedFDeriv ℝ k F p‖ ≤ b)
    {h : ℝ →ᵇ Normal} (hh : PerC3 h) :
    let φ : ℝ → E := fun θ => F (θ, h θ)
    ContDiff ℝ 3 φ ∧
    (∀ θ, ‖φ θ‖ ≤ b) ∧
    (∀ θ, ‖deriv φ θ‖ ≤ b) ∧
    (∀ θ, ‖deriv (deriv φ) θ‖ ≤ 2 * b) ∧
    (∀ θ, ‖deriv (deriv (deriv φ)) θ‖ ≤ 5 * b) := by
  intro φ
  let γ : ℝ → ℝ × Normal := fun θ => (θ, h θ)
  let γ1 : ℝ → ℝ × Normal := fun θ => (1, deriv (h : ℝ → Normal) θ)
  let γ2 : ℝ → ℝ × Normal := fun θ => (0, deriv (deriv (h : ℝ → Normal)) θ)
  let γ3 : ℝ → ℝ × Normal := fun θ => (0, deriv (deriv (deriv (h : ℝ → Normal))) θ)
  have hγ_cd : ContDiff ℝ 3 γ := contDiff_id.prodMk hh.2.1
  have hφ_cd : ContDiff ℝ 3 φ := hF.comp hγ_cd
  have hh_d1 : ∀ θ, HasDerivAt (h : ℝ → Normal) (deriv (h : ℝ → Normal) θ) θ :=
    fun θ => (hh.2.1.differentiable (by norm_num) θ).hasDerivAt
  have hh_cd1 : ContDiff ℝ 2 (deriv (h : ℝ → Normal)) := hh.2.1.deriv' (n := 2)
  have hh_d2 : ∀ θ, HasDerivAt (deriv (h : ℝ → Normal))
      (deriv (deriv (h : ℝ → Normal)) θ) θ :=
    fun θ => (hh_cd1.differentiable (by norm_num) θ).hasDerivAt
  have hh_cd2 : ContDiff ℝ 1 (deriv (deriv (h : ℝ → Normal))) := hh_cd1.deriv' (n := 1)
  have hh_d3 : ∀ θ, HasDerivAt (deriv (deriv (h : ℝ → Normal)))
      (deriv (deriv (deriv (h : ℝ → Normal))) θ) θ :=
    fun θ => (hh_cd2.differentiable (by norm_num) θ).hasDerivAt
  have hγ_d1 : ∀ θ, HasDerivAt γ (γ1 θ) θ :=
    fun θ => (hasDerivAt_id θ).prodMk (hh_d1 θ)
  have hγ_d2 : ∀ θ, HasDerivAt γ1 (γ2 θ) θ :=
    fun θ => (hasDerivAt_const θ (1 : ℝ)).prodMk (hh_d2 θ)
  have hγ_d3 : ∀ θ, HasDerivAt γ2 (γ3 θ) θ :=
    fun θ => (hasDerivAt_const θ (0 : ℝ)).prodMk (hh_d3 θ)
  have hγ1_bd : ∀ θ, ‖γ1 θ‖ ≤ 1 := fun θ => by
    rw [Prod.norm_def, norm_one]; exact max_le le_rfl (hh.2.2.1 θ)
  have hγ2_bd : ∀ θ, ‖γ2 θ‖ ≤ 1 := fun θ => by
    rw [Prod.norm_def, norm_zero]; exact max_le zero_le_one (hh.2.2.2.1 θ)
  have hγ3_bd : ∀ θ, ‖γ3 θ‖ ≤ 1 := fun θ => by
    rw [Prod.norm_def, norm_zero]; exact max_le zero_le_one (hh.2.2.2.2 θ)
  letI := ContinuousLinearMap.toNormedAddCommGroup (E := ℝ × Normal) (F := E) (σ₁₂ := RingHom.id ℝ)
  letI : NormedSpace ℝ ((ℝ × Normal) →L[ℝ] E) := inferInstance
  letI : NormedAddCommGroup ((ℝ × Normal) →L[ℝ] ((ℝ × Normal) →L[ℝ] E)) := inferInstance
  letI : NormedSpace ℝ ((ℝ × Normal) →L[ℝ] ((ℝ × Normal) →L[ℝ] E)) := inferInstance
  let DF := fderiv ℝ F
  let D2F := fderiv ℝ DF
  let D3F := fderiv ℝ D2F
  have hDF_cd : ContDiff ℝ 2 DF := hF.fderiv_right (by norm_num)
  have hD2F_cd : ContDiff ℝ 1 D2F := hDF_cd.fderiv_right (by norm_num)
  have hφ1_eq : ∀ θ, deriv φ θ = DF (γ θ) (γ1 θ) := fun θ =>
    ((hF.differentiable (by norm_num) (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ_d1 θ)).deriv
  have hφ1_fun : deriv φ = fun θ => DF (γ θ) (γ1 θ) := funext hφ1_eq
  have hφ2_hasDeriv : ∀ θ, HasDerivAt (deriv φ)
      (D2F (γ θ) (γ1 θ) (γ1 θ) + DF (γ θ) (γ2 θ)) θ := by
    intro θ
    rw [hφ1_fun]
    have hL : HasDerivAt (fun t => DF (γ t)) (D2F (γ θ) (γ1 θ)) θ :=
      (hDF_cd.differentiable (by norm_num) (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ_d1 θ)
    exact hL.clm_apply (hγ_d2 θ)
  have hφ2_fun : deriv (deriv φ) = fun θ => D2F (γ θ) (γ1 θ) (γ1 θ) + DF (γ θ) (γ2 θ) :=
    funext fun θ => (hφ2_hasDeriv θ).deriv
  have hφ3_hasDeriv : ∀ θ, HasDerivAt (deriv (deriv φ))
      ((D3F (γ θ) (γ1 θ) (γ1 θ) + D2F (γ θ) (γ2 θ)) (γ1 θ) +
       D2F (γ θ) (γ1 θ) (γ2 θ) +
       (D2F (γ θ) (γ1 θ) (γ2 θ) + DF (γ θ) (γ3 θ))) θ := by
    intro θ
    rw [hφ2_fun]
    have hL2 : HasDerivAt (fun t => D2F (γ t)) (D3F (γ θ) (γ1 θ)) θ :=
      (hD2F_cd.differentiable (by norm_num) (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ_d1 θ)
    have hL2a : HasDerivAt (fun t => D2F (γ t) (γ1 t))
        (D3F (γ θ) (γ1 θ) (γ1 θ) + D2F (γ θ) (γ2 θ)) θ := hL2.clm_apply (hγ_d2 θ)
    have hT1 := hL2a.clm_apply (hγ_d2 θ)
    have hL1 : HasDerivAt (fun t => DF (γ t)) (D2F (γ θ) (γ1 θ)) θ :=
      (hDF_cd.differentiable (by norm_num) (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ_d1 θ)
    have hT2 := hL1.clm_apply (hγ_d3 θ)
    exact hT1.add hT2
  refine ⟨hφ_cd, fun θ => (contDiff3_fderiv_bounds hF hbd (γ θ) (hh.1.2.1 θ)).1,
    fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
  · have hb := contDiff3_fderiv_bounds hF hbd (γ θ) (hh.1.2.1 θ)
    rw [hφ1_eq]
    calc ‖DF (γ θ) (γ1 θ)‖ ≤ ‖DF (γ θ)‖ * ‖γ1 θ‖ := ContinuousLinearMap.le_opNorm _ _
         _ ≤ b * 1 := mul_le_mul hb.2.1 (hγ1_bd θ) (norm_nonneg _) hb0
         _ = b := mul_one b
  · have hb := contDiff3_fderiv_bounds hF hbd (γ θ) (hh.1.2.1 θ)
    rw [(hφ2_hasDeriv θ).deriv]
    have h1 : ‖D2F (γ θ) (γ1 θ) (γ1 θ)‖ ≤ b := by
      calc _ ≤ ‖D2F (γ θ) (γ1 θ)‖ * ‖γ1 θ‖ := ContinuousLinearMap.le_opNorm _ _
           _ ≤ (‖D2F (γ θ)‖ * ‖γ1 θ‖) * ‖γ1 θ‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
           _ ≤ (b * 1) * 1 := by gcongr; exact hb.2.2.1; exact hγ1_bd θ; exact hγ1_bd θ
           _ = b := by ring
    have h2 : ‖DF (γ θ) (γ2 θ)‖ ≤ b := by
      calc _ ≤ ‖DF (γ θ)‖ * ‖γ2 θ‖ := ContinuousLinearMap.le_opNorm _ _
           _ ≤ b * 1 := mul_le_mul hb.2.1 (hγ2_bd θ) (norm_nonneg _) hb0
           _ = b := mul_one b
    exact le_trans (norm_add_le _ _) (by linarith)
  · have hb := contDiff3_fderiv_bounds hF hbd (γ θ) (hh.1.2.1 θ)
    rw [(hφ3_hasDeriv θ).deriv]
    have h3 : ‖D3F (γ θ) (γ1 θ) (γ1 θ) (γ1 θ)‖ ≤ b := by
      calc _ ≤ ‖D3F (γ θ) (γ1 θ) (γ1 θ)‖ * ‖γ1 θ‖ := ContinuousLinearMap.le_opNorm _ _
           _ ≤ (‖D3F (γ θ) (γ1 θ)‖ * ‖γ1 θ‖) * ‖γ1 θ‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
           _ ≤ ((‖D3F (γ θ)‖ * ‖γ1 θ‖) * ‖γ1 θ‖) * ‖γ1 θ‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
           _ ≤ ((b * 1) * 1) * 1 := by
                gcongr; exact hb.2.2.2; exact hγ1_bd θ; exact hγ1_bd θ; exact hγ1_bd θ
           _ = b := by ring
    have h2a : ‖D2F (γ θ) (γ2 θ) (γ1 θ)‖ ≤ b := by
      calc _ ≤ ‖D2F (γ θ) (γ2 θ)‖ * ‖γ1 θ‖ := ContinuousLinearMap.le_opNorm _ _
           _ ≤ (‖D2F (γ θ)‖ * ‖γ2 θ‖) * ‖γ1 θ‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
           _ ≤ (b * 1) * 1 := by gcongr; exact hb.2.2.1; exact hγ2_bd θ; exact hγ1_bd θ
           _ = b := by ring
    have h2b : ‖D2F (γ θ) (γ1 θ) (γ2 θ)‖ ≤ b := by
      calc _ ≤ ‖D2F (γ θ) (γ1 θ)‖ * ‖γ2 θ‖ := ContinuousLinearMap.le_opNorm _ _
           _ ≤ (‖D2F (γ θ)‖ * ‖γ1 θ‖) * ‖γ2 θ‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
           _ ≤ (b * 1) * 1 := by gcongr; exact hb.2.2.1; exact hγ1_bd θ; exact hγ2_bd θ
           _ = b := by ring
    have h1 : ‖DF (γ θ) (γ3 θ)‖ ≤ b := by
      calc _ ≤ ‖DF (γ θ)‖ * ‖γ3 θ‖ := ContinuousLinearMap.le_opNorm _ _
           _ ≤ b * 1 := mul_le_mul hb.2.1 (hγ3_bd θ) (norm_nonneg _) hb0
           _ = b := mul_one b
    calc
      ‖(D3F (γ θ) (γ1 θ) (γ1 θ) + D2F (γ θ) (γ2 θ)) (γ1 θ) +
          D2F (γ θ) (γ1 θ) (γ2 θ) +
          (D2F (γ θ) (γ1 θ) (γ2 θ) + DF (γ θ) (γ3 θ))‖
          ≤ ‖D3F (γ θ) (γ1 θ) (γ1 θ) (γ1 θ) + D2F (γ θ) (γ2 θ) (γ1 θ)‖ +
              ‖D2F (γ θ) (γ1 θ) (γ2 θ)‖ +
              ‖D2F (γ θ) (γ1 θ) (γ2 θ) + DF (γ θ) (γ3 θ)‖ := by
            have := norm_add_le ((D3F (γ θ) (γ1 θ) (γ1 θ) + D2F (γ θ) (γ2 θ)) (γ1 θ) +
              D2F (γ θ) (γ1 θ) (γ2 θ)) (D2F (γ θ) (γ1 θ) (γ2 θ) + DF (γ θ) (γ3 θ))
            have h' := norm_add_le ((D3F (γ θ) (γ1 θ) (γ1 θ) + D2F (γ θ) (γ2 θ)) (γ1 θ))
              (D2F (γ θ) (γ1 θ) (γ2 θ))
            simp only [ContinuousLinearMap.add_apply] at this h' ⊢
            linarith
      _ ≤ (b + b) + b + (b + b) := by
            linarith [norm_add_le (D3F (γ θ) (γ1 θ) (γ1 θ) (γ1 θ)) (D2F (γ θ) (γ2 θ) (γ1 θ)),
                      norm_add_le (D2F (γ θ) (γ1 θ) (γ2 θ)) (DF (γ θ) (γ3 θ))]
      _ = 5 * b := by ring

/-- Scalar `C³` composition bounds for `u ∘ v`. -/
private theorem scalar_comp_deriv3_bounds {u v : ℝ → ℝ}
    {A0 A1 A2 A3 B1 B2 B3 : ℝ}
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (hu0 : ∀ t, |u t| ≤ A0) (hu1 : ∀ t, |deriv u t| ≤ A1)
    (hu2 : ∀ t, |deriv (deriv u) t| ≤ A2) (hu3 : ∀ t, |deriv (deriv (deriv u)) t| ≤ A3)
    (hv1 : ∀ s, |deriv v s| ≤ B1)
    (hv2 : ∀ s, |deriv (deriv v) s| ≤ B2) (hv3 : ∀ s, |deriv (deriv (deriv v)) s| ≤ B3) :
    ContDiff ℝ 3 (u ∘ v) ∧
    (∀ s, |(u ∘ v) s| ≤ A0) ∧
    (∀ s, |deriv (u ∘ v) s| ≤ A1 * B1) ∧
    (∀ s, |deriv (deriv (u ∘ v)) s| ≤ A2 * B1 ^ 2 + A1 * B2) ∧
    (∀ s, |deriv (deriv (deriv (u ∘ v))) s| ≤
      A3 * B1 ^ 3 + 3 * A2 * B1 * B2 + A1 * B3) := by
  have hu_cd1 : ContDiff ℝ 2 (deriv u) := hu.deriv' (n := 2)
  have hu_cd2 : ContDiff ℝ 1 (deriv (deriv u)) := hu_cd1.deriv' (n := 1)
  have hv_cd1 : ContDiff ℝ 2 (deriv v) := hv.deriv' (n := 2)
  have hv_cd2 : ContDiff ℝ 1 (deriv (deriv v)) := hv_cd1.deriv' (n := 1)
  have hd1 : ∀ s, HasDerivAt (u ∘ v) (deriv u (v s) * deriv v s) s := fun s =>
    (hu.differentiable (by norm_num) (v s)).hasDerivAt.comp s
      (hv.differentiable (by norm_num) s).hasDerivAt
  have hd1_eq : deriv (u ∘ v) = fun s => deriv u (v s) * deriv v s :=
    funext fun s => (hd1 s).deriv
  have hd2 : ∀ s, HasDerivAt (deriv (u ∘ v))
      (deriv (deriv u) (v s) * (deriv v s) ^ 2 + deriv u (v s) * deriv (deriv v) s) s := by
    intro s; rw [hd1_eq]
    have ha : HasDerivAt (fun t => deriv u (v t)) (deriv (deriv u) (v s) * deriv v s) s :=
      (hu_cd1.differentiable (by norm_num) (v s)).hasDerivAt.comp s
        (hv.differentiable (by norm_num) s).hasDerivAt
    have hb : HasDerivAt (deriv v) (deriv (deriv v) s) s :=
      (hv_cd1.differentiable (by norm_num) s).hasDerivAt
    convert ha.mul hb using 1; ring
  have hd2_eq : deriv (deriv (u ∘ v)) = fun s =>
      deriv (deriv u) (v s) * (deriv v s) ^ 2 + deriv u (v s) * deriv (deriv v) s :=
    funext fun s => (hd2 s).deriv
  have hd3 : ∀ s, HasDerivAt (deriv (deriv (u ∘ v)))
      (deriv (deriv (deriv u)) (v s) * (deriv v s) ^ 3 +
       3 * deriv (deriv u) (v s) * deriv v s * deriv (deriv v) s +
       deriv u (v s) * deriv (deriv (deriv v)) s) s := by
    intro s; rw [hd2_eq]
    have ha2 : HasDerivAt (fun t => deriv (deriv u) (v t))
        (deriv (deriv (deriv u)) (v s) * deriv v s) s :=
      (hu_cd2.differentiable (by norm_num) (v s)).hasDerivAt.comp s
        (hv.differentiable (by norm_num) s).hasDerivAt
    have hbv1 : HasDerivAt (fun t => (deriv v t) ^ 2)
        (2 * deriv v s * deriv (deriv v) s) s := by
      convert (hv_cd1.differentiable (by norm_num) s).hasDerivAt.pow 2 using 1; ring
    have ha1 : HasDerivAt (fun t => deriv u (v t)) (deriv (deriv u) (v s) * deriv v s) s :=
      (hu_cd1.differentiable (by norm_num) (v s)).hasDerivAt.comp s
        (hv.differentiable (by norm_num) s).hasDerivAt
    have hbv2 : HasDerivAt (deriv (deriv v)) (deriv (deriv (deriv v)) s) s :=
      (hv_cd2.differentiable (by norm_num) s).hasDerivAt
    convert (ha2.mul hbv1).add (ha1.mul hbv2) using 1; ring
  refine ⟨hu.comp hv, fun s => hu0 (v s), fun s => ?_, fun s => ?_, fun s => ?_⟩
  · rw [(hd1 s).deriv, abs_mul]
    exact mul_le_mul (hu1 _) (hv1 _) (abs_nonneg _) hA1
  · rw [(hd2 s).deriv]
    calc _ ≤ |deriv (deriv u) (v s)| * |deriv v s| ^ 2 +
            |deriv u (v s)| * |deriv (deriv v) s| := by
            have := abs_add_le (deriv (deriv u) (v s) * (deriv v s) ^ 2)
              (deriv u (v s) * deriv (deriv v) s)
            simpa only [abs_mul, abs_pow] using this
         _ ≤ A2 * B1 ^ 2 + A1 * B2 :=
            add_le_add
              (mul_le_mul (hu2 _) (pow_le_pow_left₀ (abs_nonneg _) (hv1 _) 2) (by positivity) hA2)
              (mul_le_mul (hu1 _) (hv2 _) (abs_nonneg _) hA1)
  · rw [(hd3 s).deriv]
    calc _ ≤ |deriv (deriv (deriv u)) (v s)| * |deriv v s| ^ 3 +
            3 * |deriv (deriv u) (v s)| * |deriv v s| * |deriv (deriv v) s| +
            |deriv u (v s)| * |deriv (deriv (deriv v)) s| := by
            have h1 := abs_add_le
              (deriv (deriv (deriv u)) (v s) * (deriv v s) ^ 3 +
               3 * deriv (deriv u) (v s) * deriv v s * deriv (deriv v) s)
              (deriv u (v s) * deriv (deriv (deriv v)) s)
            have h2 := abs_add_le
              (deriv (deriv (deriv u)) (v s) * (deriv v s) ^ 3)
              (3 * deriv (deriv u) (v s) * deriv v s * deriv (deriv v) s)
            simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1 h2 ⊢
            linarith
         _ ≤ A3 * B1 ^ 3 + 3 * A2 * B1 * B2 + A1 * B3 := by
            have t1 : |deriv (deriv (deriv u)) (v s)| * |deriv v s| ^ 3 ≤ A3 * B1 ^ 3 :=
              mul_le_mul (hu3 _) (pow_le_pow_left₀ (abs_nonneg _) (hv1 _) 3) (by positivity)
                (le_trans (abs_nonneg _) (hu3 (v s)))
            have t2 : 3 * |deriv (deriv u) (v s)| * |deriv v s| * |deriv (deriv v) s| ≤
                3 * A2 * B1 * B2 := by
              have ha : 3 * |deriv (deriv u) (v s)| ≤ 3 * A2 := by linarith [hu2 (v s)]
              have hb : 3 * |deriv (deriv u) (v s)| * |deriv v s| ≤ 3 * A2 * B1 :=
                mul_le_mul ha (hv1 _) (abs_nonneg _) (by positivity)
              exact mul_le_mul hb (hv2 _) (abs_nonneg _) (by positivity)
            have t3 : |deriv u (v s)| * |deriv (deriv (deriv v)) s| ≤ A1 * B3 :=
              mul_le_mul (hu1 _) (hv3 _) (abs_nonneg _) hA1
            linarith

/-- `C³` regularity and derivative bounds for `Θ_h` and `Θ_h⁻¹` when `h ∈ PerC3`. -/
private theorem BoxMap.thetaInv_C3_bounds (M : BoxMap) {h : ℝ →ᵇ Normal} (hh : PerC3 h) :
    let θ := M.theta h
    let ψ := M.thetaInv h hh.1
    ContDiff ℝ 3 θ ∧
    (∀ t, 1 - M.b ≤ deriv θ t ∧ deriv θ t ≤ 1 + M.b) ∧
    (∀ t, |deriv (deriv θ) t| ≤ 2 * M.b) ∧
    (∀ t, |deriv (deriv (deriv θ)) t| ≤ 5 * M.b) ∧
    ContDiff ℝ 3 ψ ∧
    (∀ s, |deriv ψ s| ≤ 1 + 2 * M.b) ∧
    (∀ s, |deriv (deriv ψ) s| ≤ 4 * M.b) ∧
    (∀ s, |deriv (deriv (deriv ψ)) s| ≤ 12 * M.b) := by
  intro θ ψ
  have hf := deriv_le3_comp_graph M.hb_nonneg M.hf₁_smooth M.hf₁_bd hh
  have hθ_cd : ContDiff ℝ 3 θ :=
    (contDiff_id.add contDiff_const).add hf.1
  have hθ_d1 : ∀ t, deriv θ t = 1 + deriv (fun x => M.f₁ (x, h x)) t := by
    intro t
    have h1 := ((hasDerivAt_id t).add_const M.θ₀).add
      (hf.1.differentiable (by norm_num) t).hasDerivAt
    exact h1.deriv
  have hθ_d2 : ∀ t, deriv (deriv θ) t = deriv (deriv (fun x => M.f₁ (x, h x))) t := by
    intro t
    rw [funext hθ_d1]
    exact ((hf.1.deriv' (n := 2)).differentiable (by norm_num) t).hasDerivAt.const_add 1 |>.deriv
  have hθ_d3 : ∀ t, deriv (deriv (deriv θ)) t =
      deriv (deriv (deriv (fun x => M.f₁ (x, h x)))) t := by
    intro t; rw [funext hθ_d2]
  have hθ1_bd : ∀ t, 1 - M.b ≤ deriv θ t ∧ deriv θ t ≤ 1 + M.b := fun t => by
    have := abs_le.mp (by simpa [Real.norm_eq_abs] using hf.2.2.1 t)
    rw [hθ_d1]; exact ⟨by linarith, by linarith⟩
  have hθ2_bd : ∀ t, |deriv (deriv θ) t| ≤ 2 * M.b := fun t => by
    rw [hθ_d2]; simpa [Real.norm_eq_abs] using hf.2.2.2.1 t
  have hθ3_bd : ∀ t, |deriv (deriv (deriv θ)) t| ≤ 5 * M.b := fun t => by
    rw [hθ_d3]; simpa [Real.norm_eq_abs] using hf.2.2.2.2 t
  have hθ1_pos : ∀ t, 0 < deriv θ t := fun t => by
    linarith [(hθ1_bd t).1, M.b_lt_inv200]
  have hψ_cont : Continuous ψ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨1 + 2 * M.b, by linarith [M.hb_nonneg]⟩)
      fun s₁ s₂ => by
        show |M.thetaInv h hh.1 s₁ - M.thetaInv h hh.1 s₂| ≤ (1 + 2 * M.b) * |s₁ - s₂|
        exact M.thetaInv_lip h hh.1 s₁ s₂).continuous
  have hψ_hasDeriv : ∀ s, HasDerivAt ψ (deriv θ (ψ s))⁻¹ s := fun s =>
    ((hθ_cd.differentiable (by norm_num) (ψ s)).hasDerivAt).of_local_left_inverse
      hψ_cont.continuousAt (hθ1_pos (ψ s)).ne'
      (Eventually.of_forall fun y => M.theta_thetaInv h hh.1 y)
  have hψ_d1_eq : deriv ψ = fun s => (deriv θ (ψ s))⁻¹ :=
    funext fun s => (hψ_hasDeriv s).deriv
  have hψ_diff : Differentiable ℝ ψ := fun s => (hψ_hasDeriv s).differentiableAt
  have hθ_cd1 : ContDiff ℝ 2 (deriv θ) := hθ_cd.deriv' (n := 2)
  have hθ_cd2 : ContDiff ℝ 1 (deriv (deriv θ)) := hθ_cd1.deriv' (n := 1)
  have hψ_cd1 : ContDiff ℝ 1 ψ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hψ_diff, ?_⟩
    rw [hψ_d1_eq]
    exact (hθ_cd1.continuous.comp hψ_cont).inv₀ fun s => (hθ1_pos (ψ s)).ne'
  have hψ_cd2 : ContDiff ℝ 2 ψ := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨hψ_diff, fun h => by simp at h, ?_⟩
    rw [hψ_d1_eq]
    exact ((hθ_cd1.of_le (by norm_num)).comp hψ_cd1).inv fun s => (hθ1_pos (ψ s)).ne'
  have hψ_cd3 : ContDiff ℝ 3 ψ := by
    rw [show (3 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨hψ_diff, fun h => by simp at h, ?_⟩
    rw [hψ_d1_eq]
    exact (hθ_cd1.comp hψ_cd2).inv fun s => (hθ1_pos (ψ s)).ne'
  have hψ_d2 : ∀ s, HasDerivAt (deriv ψ) (-(deriv (deriv θ) (ψ s)) / (deriv θ (ψ s)) ^ 3) s := by
    intro s; rw [hψ_d1_eq]
    have hcomp : HasDerivAt (fun x => deriv θ (ψ x))
        (deriv (deriv θ) (ψ s) * (deriv θ (ψ s))⁻¹) s :=
      (hθ_cd1.differentiable (by norm_num) (ψ s)).hasDerivAt.comp s (hψ_hasDeriv s)
    have hinv := hcomp.inv (hθ1_pos (ψ s)).ne'
    convert hinv using 1
    have hne : deriv θ (ψ s) ≠ 0 := (hθ1_pos (ψ s)).ne'
    field_simp [hne]
  have hψ_d2_eq : deriv (deriv ψ) =
      fun s => -(deriv (deriv θ) (ψ s)) / (deriv θ (ψ s)) ^ 3 :=
    funext fun s => (hψ_d2 s).deriv
  have hψ_d3 : ∀ s, HasDerivAt (deriv (deriv ψ))
      ((-(deriv (deriv (deriv θ)) (ψ s)) * deriv θ (ψ s) +
        3 * (deriv (deriv θ) (ψ s)) ^ 2) / (deriv θ (ψ s)) ^ 5) s := by
    intro s; rw [hψ_d2_eq]
    have hnum : HasDerivAt (fun x => -(deriv (deriv θ) (ψ x)))
        (-(deriv (deriv (deriv θ)) (ψ s) * (deriv θ (ψ s))⁻¹)) s :=
      ((hθ_cd2.differentiable (by norm_num) (ψ s)).hasDerivAt.comp s (hψ_hasDeriv s)).neg
    have hden : HasDerivAt (fun x => (deriv θ (ψ x)) ^ 3)
        (3 * (deriv θ (ψ s)) ^ 2 * (deriv (deriv θ) (ψ s) * (deriv θ (ψ s))⁻¹)) s := by
      have hcomp := (hθ_cd1.differentiable (by norm_num) (ψ s)).hasDerivAt.comp s (hψ_hasDeriv s)
      have hp3 : HasDerivAt (fun x => deriv θ (ψ x) * (deriv θ (ψ x) * deriv θ (ψ x)))
          ((deriv (deriv θ) (ψ s) * (deriv θ (ψ s))⁻¹) * (deriv θ (ψ s) * deriv θ (ψ s)) +
            deriv θ (ψ s) * ((deriv (deriv θ) (ψ s) * (deriv θ (ψ s))⁻¹) * deriv θ (ψ s) +
              deriv θ (ψ s) * (deriv (deriv θ) (ψ s) * (deriv θ (ψ s))⁻¹))) s :=
        hcomp.mul (hcomp.mul hcomp)
      have hfun3 : (fun x => deriv θ (ψ x) * (deriv θ (ψ x) * deriv θ (ψ x))) =
          fun x => (deriv θ (ψ x)) ^ 3 := funext fun x => by ring
      rw [hfun3] at hp3
      exact hp3.congr_deriv (by ring)
    have hne : deriv θ (ψ s) ≠ 0 := (hθ1_pos (ψ s)).ne'
    have hne3 : (deriv θ (ψ s)) ^ 3 ≠ 0 := pow_ne_zero 3 hne
    have hval : (-(deriv (deriv (deriv θ)) (ψ s) * (deriv θ (ψ s))⁻¹) * deriv θ (ψ s) ^ 3 -
        -(deriv (deriv θ) (ψ s)) * (3 * deriv θ (ψ s) ^ 2 * (deriv (deriv θ) (ψ s) *
          (deriv θ (ψ s))⁻¹))) / (deriv θ (ψ s) ^ 3) ^ 2 =
        (-(deriv (deriv (deriv θ)) (ψ s)) * deriv θ (ψ s) +
          3 * (deriv (deriv θ) (ψ s)) ^ 2) / (deriv θ (ψ s)) ^ 5 := by
      field_simp [hne, hne3]; ring
    rw [← hval]
    exact hnum.div hden hne3
  have hb := M.b_lt_inv200
  have hb0 := M.hb_nonneg
  refine ⟨hθ_cd, hθ1_bd, hθ2_bd, hθ3_bd, hψ_cd3, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · rw [(hψ_hasDeriv s).deriv, abs_of_pos (inv_pos.mpr (hθ1_pos (ψ s)))]
    rw [inv_le_iff_one_le_mul₀ (hθ1_pos (ψ s))]
    nlinarith [(hθ1_bd (ψ s)).1]
  · rw [(hψ_d2 s).deriv, abs_div, abs_neg, abs_pow, abs_of_pos (hθ1_pos (ψ s))]
    have hd_lo : (1 - M.b) ^ 3 ≤ (deriv θ (ψ s)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (hθ1_bd (ψ s)).1 3
    have hpow3 : 1 / 2 ≤ (1 - M.b) ^ 3 := by
      have h2 : 1 - 2 * M.b ≤ (1 - M.b) ^ 2 := by nlinarith
      nlinarith
    rw [div_le_iff₀ (pow_pos (hθ1_pos (ψ s)) 3)]
    have hnum := hθ2_bd (ψ s)
    nlinarith
  · rw [(hψ_d3 s).deriv, abs_div, abs_pow, abs_of_pos (hθ1_pos (ψ s))]
    have hd_lo : (1 - M.b) ^ 5 ≤ (deriv θ (ψ s)) ^ 5 :=
      pow_le_pow_left₀ (by linarith) (hθ1_bd (ψ s)).1 5
    rw [div_le_iff₀ (pow_pos (hθ1_pos (ψ s)) 5)]
    have hnum : |-(deriv (deriv (deriv θ)) (ψ s)) * deriv θ (ψ s) +
        3 * (deriv (deriv θ) (ψ s)) ^ 2| ≤ 5 * M.b * (1 + M.b) + 12 * M.b ^ 2 := by
      calc _ ≤ |-(deriv (deriv (deriv θ)) (ψ s)) * deriv θ (ψ s)| +
              |3 * (deriv (deriv θ) (ψ s)) ^ 2| := abs_add_le _ _
           _ = |deriv (deriv (deriv θ)) (ψ s)| * deriv θ (ψ s) +
              3 * |deriv (deriv θ) (ψ s)| ^ 2 := by
              rw [abs_mul, abs_neg, abs_of_pos (hθ1_pos _), abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
           _ ≤ 5 * M.b * (1 + M.b) + 3 * (2 * M.b) ^ 2 := by
              refine add_le_add
                (mul_le_mul (hθ3_bd _) (hθ1_bd _).2 (hθ1_pos _).le (by linarith))
                (by gcongr; exact hθ2_bd _)
           _ = 5 * M.b * (1 + M.b) + 12 * M.b ^ 2 := by ring
    have hpow5 : (1 - M.b) ^ 5 ≥ 9 / 10 := by
      have h2 : (1 - M.b) ^ 2 ≥ 98 / 100 := by nlinarith
      have h4 : (1 - M.b) ^ 4 ≥ 96 / 100 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg M.b]

private theorem scalar_coord_PerC3 {d : ℝ} (hd_pos : 0 < d) (isStab : Bool) {ν b : ℝ}
    (hν : 0 < ν) (hν2 : ν < 1 / 2) (hb0 : 0 ≤ b) (hb : b ≤ ν / 100)
    (hstab : if isStab then d ≤ 1 - ν else d⁻¹ ≤ 1 - ν)
    {u θ ψ g : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hθ : ContDiff ℝ 3 θ) (hψ : ContDiff ℝ 3 ψ) (hg : ContDiff ℝ 3 g)
    (hu0 : ∀ t, |u t| ≤ 1) (hu1 : ∀ t, |deriv u t| ≤ 1)
    (hu2 : ∀ t, |deriv (deriv u) t| ≤ 1) (hu3 : ∀ t, |deriv (deriv (deriv u)) t| ≤ 1)
    (hg0 : ∀ t, |g t| ≤ b) (hg1 : ∀ t, |deriv g t| ≤ b)
    (hg2 : ∀ t, |deriv (deriv g) t| ≤ 2 * b) (hg3 : ∀ t, |deriv (deriv (deriv g)) t| ≤ 5 * b)
    (hθ1 : ∀ t, |deriv θ t| ≤ 1 + b) (hθ2 : ∀ t, |deriv (deriv θ) t| ≤ 2 * b)
    (hθ3 : ∀ t, |deriv (deriv (deriv θ)) t| ≤ 5 * b)
    (hψ1 : ∀ s, |deriv ψ s| ≤ 1 + 2 * b) (hψ2 : ∀ s, |deriv (deriv ψ) s| ≤ 4 * b)
    (hψ3 : ∀ s, |deriv (deriv (deriv ψ)) s| ≤ 12 * b) :
    let F : ℝ → ℝ := fun s =>
      if isStab then d * u (ψ s) + g (ψ s) else d⁻¹ * (u (θ s) - g s)
    ContDiff ℝ 3 F ∧
    (∀ s, |deriv F s| ≤ 1) ∧
    (∀ s, |deriv (deriv F) s| ≤ 1) ∧
    (∀ s, |deriv (deriv (deriv F)) s| ≤ 1) := by
  intro F
  have hb_small : b < 1 / 200 := by linarith
  cases isStab with
  | true =>
    have hd_le : d ≤ 1 - ν := by simpa using hstab
    let A : ℝ → ℝ := fun t => d * u t + g t
    have hA_cd : ContDiff ℝ 3 A := (contDiff_const.mul hu).add hg
    have hA_d1 : ∀ t, deriv A t = d * deriv u t + deriv g t := fun t => by
      have h1 : HasDerivAt u (deriv u t) t := (hu.differentiable (by norm_num) t).hasDerivAt
      have h2 : HasDerivAt g (deriv g t) t := (hg.differentiable (by norm_num) t).hasDerivAt
      exact ((h1.const_mul d).add h2).deriv
    have hA_d2 : ∀ t, deriv (deriv A) t = d * deriv (deriv u) t + deriv (deriv g) t := by
      intro t; rw [funext hA_d1]
      have h1 : HasDerivAt (fun x => d * deriv u x) (d * deriv (deriv u) t) t :=
        ((hu.deriv' (n := 2)).differentiable (by norm_num) t).hasDerivAt.const_mul d
      have h2 : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
        ((hg.deriv' (n := 2)).differentiable (by norm_num) t).hasDerivAt
      exact (h1.add h2).deriv
    have hA_d3 : ∀ t, deriv (deriv (deriv A)) t =
        d * deriv (deriv (deriv u)) t + deriv (deriv (deriv g)) t := by
      intro t; rw [funext hA_d2]
      have h1 : HasDerivAt (fun x => d * deriv (deriv u) x) (d * deriv (deriv (deriv u)) t) t :=
        (((hu.deriv' (n := 2)).deriv' (n := 1)).differentiable (by norm_num) t).hasDerivAt.const_mul d
      have h2 : HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) t) t :=
        (((hg.deriv' (n := 2)).deriv' (n := 1)).differentiable (by norm_num) t).hasDerivAt
      exact (h1.add h2).deriv
    have hcomp := scalar_comp_deriv3_bounds
      (A0 := 1 - ν + b) (A1 := 1 - ν + b) (A2 := 1 - ν + 2 * b) (A3 := 1 - ν + 5 * b)
      (B1 := 1 + 2 * b) (B2 := 4 * b) (B3 := 12 * b)
      (by linarith) (by linarith) (by linarith) (by linarith)
      hA_cd hψ
      (fun t => by
        calc |d * u t + g t| ≤ d * |u t| + |g t| := by
              have := abs_add_le (d * u t) (g t); rwa [abs_mul, abs_of_pos hd_pos] at this
             _ ≤ 1 - ν + b := by nlinarith [hu0 t, hg0 t])
      (fun t => by
        rw [hA_d1]
        calc _ ≤ d * |deriv u t| + |deriv g t| := by
              have := abs_add_le (d * deriv u t) (deriv g t); rwa [abs_mul, abs_of_pos hd_pos] at this
             _ ≤ 1 - ν + b := by nlinarith [hu1 t, hg1 t])
      (fun t => by
        rw [hA_d2]
        calc _ ≤ d * |deriv (deriv u) t| + |deriv (deriv g) t| := by
              have := abs_add_le (d * deriv (deriv u) t) (deriv (deriv g) t)
              rwa [abs_mul, abs_of_pos hd_pos] at this
             _ ≤ 1 - ν + 2 * b := by nlinarith [hu2 t, hg2 t])
      (fun t => by
        rw [hA_d3]
        calc _ ≤ d * |deriv (deriv (deriv u)) t| + |deriv (deriv (deriv g)) t| := by
              have := abs_add_le (d * deriv (deriv (deriv u)) t) (deriv (deriv (deriv g)) t)
              rwa [abs_mul, abs_of_pos hd_pos] at this
             _ ≤ 1 - ν + 5 * b := by nlinarith [hu3 t, hg3 t])
      hψ1 hψ2 hψ3
    refine ⟨by simpa [F, Function.comp_def, A] using hcomp.1, fun s => ?_, fun s => ?_, fun s => ?_⟩
    · have := hcomp.2.2.1 s
      change |deriv (A ∘ ψ) s| ≤ 1
      nlinarith
    · have := hcomp.2.2.2.1 s
      change |deriv (deriv (A ∘ ψ)) s| ≤ 1
      nlinarith [sq_nonneg b]
    · have := hcomp.2.2.2.2 s
      change |deriv (deriv (deriv (A ∘ ψ))) s| ≤ 1
      nlinarith [sq_nonneg b, pow_nonneg hb0 3]
  | false =>
    have hdi_le : d⁻¹ ≤ 1 - ν := by simpa using hstab
    have hdi_pos : 0 < d⁻¹ := inv_pos.mpr hd_pos
    have hcomp := scalar_comp_deriv3_bounds
      (A0 := 1) (A1 := 1) (A2 := 1) (A3 := 1)
      (B1 := 1 + b) (B2 := 2 * b) (B3 := 5 * b)
      (by norm_num) (by norm_num) (by linarith) (by linarith)
      hu hθ hu0 hu1 hu2 hu3 hθ1 hθ2 hθ3
    have hF_eq : F = fun s => d⁻¹ * ((u ∘ θ) s - g s) := by ext s; simp [F]
    have hF_cd : ContDiff ℝ 3 F := by rw [hF_eq]; exact contDiff_const.mul (hcomp.1.sub hg)
    have hF_d1 : ∀ s, deriv F s = d⁻¹ * (deriv (u ∘ θ) s - deriv g s) := by
      intro s; rw [hF_eq]
      have h1 : HasDerivAt (u ∘ θ) (deriv (u ∘ θ) s) s :=
        (hcomp.1.differentiable (by norm_num) s).hasDerivAt
      have h2 : HasDerivAt g (deriv g s) s := (hg.differentiable (by norm_num) s).hasDerivAt
      exact ((h1.sub h2).const_mul d⁻¹).deriv
    have hF_d2 : ∀ s, deriv (deriv F) s =
        d⁻¹ * (deriv (deriv (u ∘ θ)) s - deriv (deriv g) s) := by
      intro s; rw [funext hF_d1]
      have h1 : HasDerivAt (deriv (u ∘ θ)) (deriv (deriv (u ∘ θ)) s) s :=
        ((hcomp.1.deriv' (n := 2)).differentiable (by norm_num) s).hasDerivAt
      have h2 : HasDerivAt (deriv g) (deriv (deriv g) s) s :=
        ((hg.deriv' (n := 2)).differentiable (by norm_num) s).hasDerivAt
      exact ((h1.sub h2).const_mul d⁻¹).deriv
    have hF_d3 : ∀ s, deriv (deriv (deriv F)) s =
        d⁻¹ * (deriv (deriv (deriv (u ∘ θ))) s - deriv (deriv (deriv g)) s) := by
      intro s; rw [funext hF_d2]
      have h1 : HasDerivAt (deriv (deriv (u ∘ θ))) (deriv (deriv (deriv (u ∘ θ))) s) s :=
        (((hcomp.1.deriv' (n := 2)).deriv' (n := 1)).differentiable (by norm_num) s).hasDerivAt
      have h2 : HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) s) s :=
        (((hg.deriv' (n := 2)).deriv' (n := 1)).differentiable (by norm_num) s).hasDerivAt
      exact ((h1.sub h2).const_mul d⁻¹).deriv
    refine ⟨hF_cd, fun s => ?_, fun s => ?_, fun s => ?_⟩
    · rw [hF_d1, abs_mul, abs_of_pos hdi_pos]
      have hsub := le_trans (abs_sub _ _) (add_le_add (hcomp.2.2.1 s) (hg1 s))
      nlinarith
    · rw [hF_d2, abs_mul, abs_of_pos hdi_pos]
      have hsub := le_trans (abs_sub _ _) (add_le_add (hcomp.2.2.2.1 s) (hg2 s))
      nlinarith [sq_nonneg b]
    · rw [hF_d3, abs_mul, abs_of_pos hdi_pos]
      have hsub := le_trans (abs_sub _ _) (add_le_add (hcomp.2.2.2.2 s) (hg3 s))
      nlinarith [sq_nonneg b, pow_nonneg hb0 3]

private theorem deriv_prod_eq {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : ℝ) : deriv (fun t => (f t, g t)) x = (deriv f x, deriv g x) :=
  ((hf x).hasDerivAt.prodMk (hg x).hasDerivAt).deriv

theorem BoxMap.graphOp_PerC3 (M : BoxMap) {h : ℝ →ᵇ Normal} (hh : PerC3 h) :
    PerC3 (M.graphOp h) := by
  have hmem := M.graphOp_mapsTo hh.1
  have hth := M.thetaInv_C3_bounds hh
  have hgh := deriv_le3_comp_graph M.hb_nonneg M.hg₁_smooth M.hg₁_bd hh
  have hθ1_abs : ∀ t, |deriv (M.theta h) t| ≤ 1 + M.b := fun t => by
    have ⟨hlo, hhi⟩ := hth.2.1 t
    rw [abs_le]; exact ⟨by linarith [M.b_lt_inv200], hhi⟩
  have hh1_cd : ContDiff ℝ 3 (fun t => (h t).1) := contDiff_fst.comp hh.2.1
  have hh2_cd : ContDiff ℝ 3 (fun t => (h t).2) := contDiff_snd.comp hh.2.1
  have hg1_cd : ContDiff ℝ 3 (fun t => (M.gh h t).1) := contDiff_fst.comp hgh.1
  have hg2_cd : ContDiff ℝ 3 (fun t => (M.gh h t).2) := contDiff_snd.comp hgh.1
  have hd_fst : ∀ {φ : ℝ → Normal}, ContDiff ℝ 3 φ →
      (∀ t, deriv (fun x => (φ x).1) t = (deriv φ t).1) ∧
      (∀ t, deriv (deriv (fun x => (φ x).1)) t = (deriv (deriv φ) t).1) ∧
      (∀ t, deriv (deriv (deriv (fun x => (φ x).1))) t = (deriv (deriv (deriv φ)) t).1) := by
    intro φ hφ
    have h1 : ∀ t, deriv (fun x => (φ x).1) t = (deriv φ t).1 := fun t =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hφ.differentiable (by norm_num) t).hasDerivAt).deriv
    have h2 : ∀ t, deriv (deriv (fun x => (φ x).1)) t = (deriv (deriv φ) t).1 := fun t => by
      rw [funext h1]
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        ((hφ.deriv' (n := 2)).differentiable (by norm_num) t).hasDerivAt).deriv
    have h3 : ∀ t, deriv (deriv (deriv (fun x => (φ x).1))) t =
        (deriv (deriv (deriv φ)) t).1 := fun t => by
      rw [funext h2]
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (((hφ.deriv' (n := 2)).deriv' (n := 1)).differentiable (by norm_num) t).hasDerivAt).deriv
    exact ⟨h1, h2, h3⟩
  have hd_snd : ∀ {φ : ℝ → Normal}, ContDiff ℝ 3 φ →
      (∀ t, deriv (fun x => (φ x).2) t = (deriv φ t).2) ∧
      (∀ t, deriv (deriv (fun x => (φ x).2)) t = (deriv (deriv φ) t).2) ∧
      (∀ t, deriv (deriv (deriv (fun x => (φ x).2))) t = (deriv (deriv (deriv φ)) t).2) := by
    intro φ hφ
    have h1 : ∀ t, deriv (fun x => (φ x).2) t = (deriv φ t).2 := fun t =>
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hφ.differentiable (by norm_num) t).hasDerivAt).deriv
    have h2 : ∀ t, deriv (deriv (fun x => (φ x).2)) t = (deriv (deriv φ) t).2 := fun t => by
      rw [funext h1]
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        ((hφ.deriv' (n := 2)).differentiable (by norm_num) t).hasDerivAt).deriv
    have h3 : ∀ t, deriv (deriv (deriv (fun x => (φ x).2))) t =
        (deriv (deriv (deriv φ)) t).2 := fun t => by
      rw [funext h2]
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (((hφ.deriv' (n := 2)).deriv' (n := 1)).differentiable (by norm_num) t).hasDerivAt).deriv
    exact ⟨h1, h2, h3⟩
  have ph1 := hd_fst hh.2.1; have ph2 := hd_snd hh.2.1
  have pg1 := hd_fst hgh.1; have pg2 := hd_snd hgh.1
  have hgh_cd1 : ContDiff ℝ 3 (fun t => (M.gh h t).1) := contDiff_fst.comp hgh.1
  have hgh_cd2 : ContDiff ℝ 3 (fun t => (M.gh h t).2) := contDiff_snd.comp hgh.1
  have hc1 := scalar_coord_PerC3 M.d₁_pos M.isStable₁ M.hν_pos M.hν_lt M.hb_nonneg
    M.b_le_ν_div100 M.hstab₁ hh1_cd hth.1 hth.2.2.2.2.1 hgh_cd1
    (fun t => le_trans (le_max_left _ _) (hh.1.2.1 t))
    (fun t => by rw [ph1.1]; exact le_trans (le_max_left _ _) (hh.2.2.1 t))
    (fun t => by rw [ph1.2.1]; exact le_trans (le_max_left _ _) (hh.2.2.2.1 t))
    (fun t => by rw [ph1.2.2]; exact le_trans (le_max_left _ _) (hh.2.2.2.2 t))
    (fun t => le_trans (le_max_left _ _) (hgh.2.1 t))
    (fun t => by change |deriv (fun x => (M.g₁ (x, h x)).1) t| ≤ M.b
                 rw [pg1.1]; exact le_trans (le_max_left _ _) (hgh.2.2.1 t))
    (fun t => by change |deriv (deriv (fun x => (M.g₁ (x, h x)).1)) t| ≤ 2 * M.b
                 rw [pg1.2.1]; exact le_trans (le_max_left _ _) (hgh.2.2.2.1 t))
    (fun t => by change |deriv (deriv (deriv (fun x => (M.g₁ (x, h x)).1))) t| ≤ 5 * M.b
                 rw [pg1.2.2]; exact le_trans (le_max_left _ _) (hgh.2.2.2.2 t))
    hθ1_abs hth.2.2.1 hth.2.2.2.1 hth.2.2.2.2.2.1 hth.2.2.2.2.2.2.1 hth.2.2.2.2.2.2.2
  have hc2 := scalar_coord_PerC3 M.d₂_pos M.isStable₂ M.hν_pos M.hν_lt M.hb_nonneg
    M.b_le_ν_div100 M.hstab₂ hh2_cd hth.1 hth.2.2.2.2.1 hgh_cd2
    (fun t => le_trans (le_max_right _ _) (hh.1.2.1 t))
    (fun t => by rw [ph2.1]; exact le_trans (le_max_right _ _) (hh.2.2.1 t))
    (fun t => by rw [ph2.2.1]; exact le_trans (le_max_right _ _) (hh.2.2.2.1 t))
    (fun t => by rw [ph2.2.2]; exact le_trans (le_max_right _ _) (hh.2.2.2.2 t))
    (fun t => le_trans (le_max_right _ _) (hgh.2.1 t))
    (fun t => by change |deriv (fun x => (M.g₁ (x, h x)).2) t| ≤ M.b
                 rw [pg2.1]; exact le_trans (le_max_right _ _) (hgh.2.2.1 t))
    (fun t => by change |deriv (deriv (fun x => (M.g₁ (x, h x)).2)) t| ≤ 2 * M.b
                 rw [pg2.2.1]; exact le_trans (le_max_right _ _) (hgh.2.2.2.1 t))
    (fun t => by change |deriv (deriv (deriv (fun x => (M.g₁ (x, h x)).2))) t| ≤ 5 * M.b
                 rw [pg2.2.2]; exact le_trans (le_max_right _ _) (hgh.2.2.2.2 t))
    hθ1_abs hth.2.2.1 hth.2.2.2.1 hth.2.2.2.2.2.1 hth.2.2.2.2.2.2.1 hth.2.2.2.2.2.2.2
  have hfun : (M.graphOp h : ℝ → Normal) = fun s =>
      ((if M.isStable₁ then M.d₁ * (h (M.thetaInv h hh.1 s)).1 + (M.gh h (M.thetaInv h hh.1 s)).1
        else M.d₁⁻¹ * ((h (M.theta h s)).1 - (M.gh h s).1)),
       (if M.isStable₂ then M.d₂ * (h (M.thetaInv h hh.1 s)).2 + (M.gh h (M.thetaInv h hh.1 s)).2
        else M.d₂⁻¹ * ((h (M.theta h s)).2 - (M.gh h s).2))) := by
    ext s <;> rw [M.graphOp_apply hh.1] <;> rfl
  refine ⟨hmem, ?_, ?_, ?_, ?_⟩
  · rw [hfun]; exact hc1.1.prodMk hc2.1
  · intro s
    rw [hfun, deriv_prod_eq (hc1.1.differentiable (by norm_num)) (hc2.1.differentiable (by norm_num))]
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (hc1.2.1 s) (hc2.2.1 s)
  · intro s
    rw [hfun, funext (deriv_prod_eq (hc1.1.differentiable (by norm_num))
      (hc2.1.differentiable (by norm_num))),
      deriv_prod_eq ((hc1.1.deriv' (n := 2)).differentiable (by norm_num))
        ((hc2.1.deriv' (n := 2)).differentiable (by norm_num))]
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (hc1.2.2.1 s) (hc2.2.2.1 s)
  · intro s
    rw [hfun, funext (deriv_prod_eq (hc1.1.differentiable (by norm_num))
      (hc2.1.differentiable (by norm_num))),
      funext (deriv_prod_eq ((hc1.1.deriv' (n := 2)).differentiable (by norm_num))
        ((hc2.1.deriv' (n := 2)).differentiable (by norm_num))),
      deriv_prod_eq (((hc1.1.deriv' (n := 2)).deriv' (n := 1)).differentiable (by norm_num))
        (((hc2.1.deriv' (n := 2)).deriv' (n := 1)).differentiable (by norm_num))]
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (hc1.2.2.2 s) (hc2.2.2.2 s)

theorem BoxMap.iter_PerC3 (M : BoxMap) : ∀ n : ℕ, PerC3 ((M.graphOp^[n]) 0)
  | 0 => zero_mem_PerC3
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact M.graphOp_PerC3 (M.iter_PerC3 n)

/-! ### Section 5: Arzelà–Ascoli upgrade to `C²` regularity -/

private theorem deriv_periodic {f : ℝ → Normal} (hf : Differentiable ℝ f)
    (hper : ∀ θ, f (θ + 2 * Real.pi) = f θ) (θ : ℝ) :
    deriv f (θ + 2 * Real.pi) = deriv f θ := by
  have h1 := (hf (θ + 2 * Real.pi)).hasDerivAt.scomp θ
    ((hasDerivAt_id θ).add_const (2 * Real.pi))
  have h2 : (f ∘ fun x : ℝ => id x + 2 * Real.pi) = f := funext hper
  rw [h2] at h1
  simpa using h1.unique (hf θ).hasDerivAt

private theorem tendstoUniformly_of_periodic_Icc {α : Type*} [PseudoMetricSpace α]
    {F : ℕ → ℝ → α} {G : ℝ → α}
    (hFp : ∀ n θ, F n (θ + 2 * Real.pi) = F n θ)
    (hGp : ∀ θ, G (θ + 2 * Real.pi) = G θ)
    (hIcc : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      dist (F n θ) (G θ) < ε) :
    TendstoUniformly F G atTop := by
  have hper_int : ∀ {f : ℝ → α}, (∀ θ, f (θ + 2 * Real.pi) = f θ) →
      ∀ (θ : ℝ) (k : ℤ), f (θ + (k : ℝ) * (2 * Real.pi)) = f θ := by
    intro f hf θ k
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have : θ + ((m : ℤ) + 1 : ℤ) * (2 * Real.pi) =
          (θ + (m : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [this, hf, ih]
    | pred m ih =>
      have : θ + (-(m : ℤ) - 1 : ℤ) * (2 * Real.pi) =
          (θ + (-(m : ℤ) : ℤ) * (2 * Real.pi)) - 2 * Real.pi := by push_cast; ring
      rw [this, per_sub_two_pi hf, ih]
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hIcc ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn θ => ?_⟩
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let t : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have ht_mem : t ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have h0 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have h1 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨by dsimp only [t]; nlinarith [(le_div_iff₀ h2pi).mp h0],
           by dsimp only [t]; nlinarith [(div_lt_iff₀ h2pi).mp h1]⟩
  have hθ_eq : θ = t + (k : ℝ) * (2 * Real.pi) := by dsimp only [t]; ring
  rw [hθ_eq, hper_int (hFp n) t k, hper_int hGp t k, dist_comm]
  exact hN n hn t ht_mem

private theorem limit_contDiff_two_of_C3_bounds {seq : ℕ → ℝ →ᵇ Normal} {hstar : ℝ →ᵇ Normal}
    (hC3 : ∀ n, PerC3 (seq n))
    (hlim : Tendsto seq atTop (𝓝 hstar)) :
    ContDiff ℝ 2 (hstar : ℝ → Normal) ∧
    (∀ θ, ‖deriv (hstar : ℝ → Normal) θ‖ ≤ 1) ∧
    (∀ θ, ‖deriv (deriv (hstar : ℝ → Normal)) θ‖ ≤ 1) := by
  let K := Set.Icc (0 : ℝ) (2 * Real.pi)
  let mkJet : ℕ → (K →ᵇ (Normal × Normal)) := fun n =>
    BoundedContinuousFunction.mkOfBound
      { toFun := fun t => (deriv (seq n : ℝ → Normal) t.1, deriv (deriv (seq n : ℝ → Normal)) t.1)
        continuous_toFun :=
          (((hC3 n).2.1.deriv' (n := 2)).continuous.comp continuous_subtype_val).prodMk
          ((((hC3 n).2.1.deriv' (n := 2)).deriv' (n := 1)).continuous.comp continuous_subtype_val) }
      2 (fun t₁ t₂ => by
        have h1 : ‖(deriv (seq n : ℝ → Normal) t₁.1, deriv (deriv (seq n : ℝ → Normal)) t₁.1)‖ ≤ 1 := by
          rw [Prod.norm_def]; exact max_le ((hC3 n).2.2.1 t₁.1) ((hC3 n).2.2.2.1 t₁.1)
        have h2 : ‖(deriv (seq n : ℝ → Normal) t₂.1, deriv (deriv (seq n : ℝ → Normal)) t₂.1)‖ ≤ 1 := by
          rw [Prod.norm_def]; exact max_le ((hC3 n).2.2.1 t₂.1) ((hC3 n).2.2.2.1 t₂.1)
        rw [dist_eq_norm]
        change ‖(deriv (seq n : ℝ → Normal) t₁.1, deriv (deriv (seq n : ℝ → Normal)) t₁.1) -
            (deriv (seq n : ℝ → Normal) t₂.1, deriv (deriv (seq n : ℝ → Normal)) t₂.1)‖ ≤ 2
        linarith [norm_sub_le
          (deriv (seq n : ℝ → Normal) t₁.1, deriv (deriv (seq n : ℝ → Normal)) t₁.1)
          (deriv (seq n : ℝ → Normal) t₂.1, deriv (deriv (seq n : ℝ → Normal)) t₂.1)])
  have hlip_jet : ∀ n (t₁ t₂ : K), dist (mkJet n t₁) (mkJet n t₂) ≤ dist t₁ t₂ := by
    intro n t₁ t₂
    have hcd1 : ContDiff ℝ 2 (deriv (seq n : ℝ → Normal)) := (hC3 n).2.1.deriv' (n := 2)
    have hcd2 : ContDiff ℝ 1 (deriv (deriv (seq n : ℝ → Normal))) := hcd1.deriv' (n := 1)
    have hb1 := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hcd1.differentiable (by norm_num) x)
      (fun x _ => (hC3 n).2.2.2.1 x) convex_univ (mem_univ t₂.1) (mem_univ t₁.1)
    have hb2 := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hcd2.differentiable (by norm_num) x)
      (fun x _ => (hC3 n).2.2.2.2 x) convex_univ (mem_univ t₂.1) (mem_univ t₁.1)
    change dist (deriv (seq n : ℝ → Normal) t₁.1, deriv (deriv (seq n : ℝ → Normal)) t₁.1)
        (deriv (seq n : ℝ → Normal) t₂.1, deriv (deriv (seq n : ℝ → Normal)) t₂.1) ≤ dist t₁.1 t₂.1
    rw [dist_eq_norm, Prod.norm_def, Real.dist_eq]
    exact max_le (by simpa [Real.norm_eq_abs] using hb1) (by simpa [Real.norm_eq_abs] using hb2)
  have hcompact : IsCompact (closure (range mkJet)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : Normal × Normal) 1)
      (isCompact_closedBall _ _) (range mkJet) ?_ ?_
    · intro f t hf
      obtain ⟨n, rfl⟩ := hf
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖(deriv (seq n : ℝ → Normal) t.1, deriv (deriv (seq n : ℝ → Normal)) t.1)‖ ≤ 1
      rw [Prod.norm_def]
      exact max_le ((hC3 n).2.2.1 t.1) ((hC3 n).2.2.2.1 t.1)
    · intro t
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds t hε) fun t' ht' f => ?_
      obtain ⟨n, hn⟩ := f.2
      rw [← hn]
      rw [dist_comm]
      exact lt_of_le_of_lt (hlip_jet n t' t) (Metric.mem_ball.mp ht')
  obtain ⟨g, -, φ, hφ_mono, hφ_lim⟩ :=
    hcompact.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  -- Periodically extend `g.1` and `g.2` from `[0, 2π]` to `ℝ`.
  let extPer : (K → ℝ) → ℝ → ℝ := fun _ x => x
  let g1 : ℝ → Normal := fun θ =>
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let t : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have ht : t ∈ K := by
      have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
      have h0 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have h1 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      exact ⟨by dsimp only [t]; nlinarith [(le_div_iff₀ h2pi).mp h0],
             by dsimp only [t]; nlinarith [(div_lt_iff₀ h2pi).mp h1]⟩
    (g ⟨t, ht⟩).1
  let g2 : ℝ → Normal := fun θ =>
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let t : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have ht : t ∈ K := by
      have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
      have h0 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have h1 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      exact ⟨by dsimp only [t]; nlinarith [(le_div_iff₀ h2pi).mp h0],
             by dsimp only [t]; nlinarith [(div_lt_iff₀ h2pi).mp h1]⟩
    (g ⟨t, ht⟩).2
  have hg_end : g ⟨2 * Real.pi, ⟨Real.two_pi_pos.le, le_rfl⟩⟩ =
      g ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩⟩ := by
    have hseq_end : ∀ n, mkJet n ⟨2 * Real.pi, ⟨Real.two_pi_pos.le, le_rfl⟩⟩ =
        mkJet n ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩⟩ := fun n => by
      have hp1 : ∀ θ, deriv (seq n : ℝ → Normal) (θ + 2 * Real.pi) =
          deriv (seq n : ℝ → Normal) θ :=
        deriv_periodic ((hC3 n).2.1.differentiable (by norm_num)) (hC3 n).1.1
      have hp2 : ∀ θ, deriv (deriv (seq n : ℝ → Normal)) (θ + 2 * Real.pi) =
          deriv (deriv (seq n : ℝ → Normal)) θ :=
        deriv_periodic (((hC3 n).2.1.deriv' (n := 2)).differentiable (by norm_num)) hp1
      simp only [mkJet, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      exact Prod.ext (by simpa using hp1 0) (by simpa using hp2 0)
    have ht1 := (bcf_continuous_eval
      (⟨2 * Real.pi, ⟨Real.two_pi_pos.le, le_rfl⟩⟩ : K)).tendsto g |>.comp hφ_lim
    have ht2 := (bcf_continuous_eval
      (⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩⟩ : K)).tendsto g |>.comp hφ_lim
    exact tendsto_nhds_unique ht1 (ht2.congr fun n => (hseq_end (φ n)).symm)
  have hg_per : ∀ (θ : ℝ),
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      let t : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      g1 (θ + 2 * Real.pi) = g1 θ ∧ g2 (θ + 2 * Real.pi) = g2 θ := by
    intro θ
    have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    have hfl : ⌊(θ + 2 * Real.pi) / (2 * Real.pi)⌋ = ⌊θ / (2 * Real.pi)⌋ + 1 := by
      have heq : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
        rw [add_div, div_self h2pi]
      rw [heq, Int.floor_add_one]
    have ht_eq : (θ + 2 * Real.pi) - (↑⌊(θ + 2 * Real.pi) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) =
        θ - (↑⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
      rw [hfl]; push_cast; ring
    have hsub : ∀ (p₁ : _ ∈ K) (p₂ : _ ∈ K),
        (⟨(θ + 2 * Real.pi) - (↑⌊(θ + 2 * Real.pi) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi), p₁⟩ : K) =
        ⟨θ - (↑⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi), p₂⟩ :=
      fun _ _ => Subtype.ext ht_eq
    exact ⟨congrArg (fun x => (g x).1) (hsub _ _), congrArg (fun x => (g x).2) (hsub _ _)⟩
  have hg1_match : ∀ t : K, g1 t.1 = (g t).1 := by
    intro t
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    by_cases he : t.1 = 2 * Real.pi
    · have hfl : ⌊t.1 / (2 * Real.pi)⌋ = 1 := by rw [he, div_self h2pi.ne']; simp
      have ht0 : t.1 - (↑⌊t.1 / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = 0 := by
        rw [hfl, he]; simp
      dsimp only [g1]
      have hsub : ∀ p, (⟨t.1 - (↑⌊t.1 / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi), p⟩ : K) =
          ⟨0, ⟨le_rfl, h2pi.le⟩⟩ := fun _ => Subtype.ext ht0
      have ht_end : t = ⟨2 * Real.pi, ⟨h2pi.le, le_rfl⟩⟩ := Subtype.ext he
      rw [hsub _, ht_end, hg_end]
    · have hlt : t.1 < 2 * Real.pi := lt_of_le_of_ne t.2.2 he
      have hfl : ⌊t.1 / (2 * Real.pi)⌋ = 0 := by
        exact Int.floor_eq_zero_iff.mpr
          ⟨div_nonneg t.2.1 h2pi.le, (div_lt_one h2pi).mpr hlt⟩
      have ht0 : t.1 - (↑⌊t.1 / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = t.1 := by
        rw [hfl]; simp
      dsimp only [g1]
      exact congrArg (fun x : K => (g x).1) (Subtype.ext ht0)
  have hg2_match : ∀ t : K, g2 t.1 = (g t).2 := by
    intro t
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    by_cases he : t.1 = 2 * Real.pi
    · have hfl : ⌊t.1 / (2 * Real.pi)⌋ = 1 := by rw [he, div_self h2pi.ne']; simp
      have ht0 : t.1 - (↑⌊t.1 / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = 0 := by
        rw [hfl, he]; simp
      dsimp only [g2]
      have hsub : ∀ p, (⟨t.1 - (↑⌊t.1 / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi), p⟩ : K) =
          ⟨0, ⟨le_rfl, h2pi.le⟩⟩ := fun _ => Subtype.ext ht0
      have ht_end : t = ⟨2 * Real.pi, ⟨h2pi.le, le_rfl⟩⟩ := Subtype.ext he
      rw [hsub _, ht_end, hg_end]
    · have hlt : t.1 < 2 * Real.pi := lt_of_le_of_ne t.2.2 he
      have hfl : ⌊t.1 / (2 * Real.pi)⌋ = 0 := by
        exact Int.floor_eq_zero_iff.mpr
          ⟨div_nonneg t.2.1 h2pi.le, (div_lt_one h2pi).mpr hlt⟩
      have ht0 : t.1 - (↑⌊t.1 / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) = t.1 := by
        rw [hfl]; simp
      dsimp only [g2]
      exact congrArg (fun x : K => (g x).2) (Subtype.ext ht0)
  have hunif1 : TendstoUniformly (fun n => deriv (seq (φ n) : ℝ → Normal)) g1 atTop := by
    refine tendstoUniformly_of_periodic_Icc
      (fun n θ => deriv_periodic ((hC3 (φ n)).2.1.differentiable (by norm_num)) (hC3 (φ n)).1.1 θ)
      (fun θ => (hg_per θ).1) (fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
    refine ⟨N, fun n hn θ hθ => ?_⟩
    rw [hg1_match ⟨θ, hθ⟩, dist_eq_norm]
    have hdist := lt_of_le_of_lt
      (BoundedContinuousFunction.dist_coe_le_dist (f := mkJet (φ n)) (g := g) ⟨θ, hθ⟩)
      (hN n hn)
    rw [dist_eq_norm] at hdist
    have hprod : ‖(deriv (seq (φ n) : ℝ → Normal) θ - (g ⟨θ, hθ⟩).1,
        deriv (deriv (seq (φ n) : ℝ → Normal)) θ - (g ⟨θ, hθ⟩).2)‖ < ε := hdist
    rw [Prod.norm_def] at hprod
    exact lt_of_le_of_lt (le_max_left _ _) hprod
  have hunif2 : TendstoUniformly (fun n => deriv (deriv (seq (φ n) : ℝ → Normal))) g2 atTop := by
    refine tendstoUniformly_of_periodic_Icc
      (fun n θ => deriv_periodic (((hC3 (φ n)).2.1.deriv' (n := 2)).differentiable (by norm_num))
        (deriv_periodic ((hC3 (φ n)).2.1.differentiable (by norm_num)) (hC3 (φ n)).1.1) θ)
      (fun θ => (hg_per θ).2) (fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
    refine ⟨N, fun n hn θ hθ => ?_⟩
    rw [hg2_match ⟨θ, hθ⟩, dist_eq_norm]
    have hdist := lt_of_le_of_lt
      (BoundedContinuousFunction.dist_coe_le_dist (f := mkJet (φ n)) (g := g) ⟨θ, hθ⟩)
      (hN n hn)
    rw [dist_eq_norm] at hdist
    have hprod : ‖(deriv (seq (φ n) : ℝ → Normal) θ - (g ⟨θ, hθ⟩).1,
        deriv (deriv (seq (φ n) : ℝ → Normal)) θ - (g ⟨θ, hθ⟩).2)‖ < ε := hdist
    rw [Prod.norm_def] at hprod
    exact lt_of_le_of_lt (le_max_right _ _) hprod
  have hpt0 : ∀ θ, Tendsto (fun n => (seq (φ n) : ℝ → Normal) θ) atTop (𝓝 (hstar θ)) :=
    fun θ => ((bcf_continuous_eval θ).tendsto hstar).comp
      (hlim.comp hφ_mono.tendsto_atTop)
  have hd_hstar : ∀ θ, HasDerivAt (hstar : ℝ → Normal) (g1 θ) θ := fun θ =>
    hasDerivAt_of_tendstoUniformly hunif1
      (Eventually.of_forall fun n x => ((hC3 (φ n)).2.1.differentiable (by norm_num) x).hasDerivAt)
      hpt0 θ
  have hd1_eq : deriv (hstar : ℝ → Normal) = g1 := funext fun θ => (hd_hstar θ).deriv
  have hpt1 : ∀ θ, Tendsto (fun n => deriv (seq (φ n) : ℝ → Normal) θ) atTop (𝓝 (g1 θ)) :=
    fun θ => hunif1.tendsto_at θ
  have hd_g1 : ∀ θ, HasDerivAt g1 (g2 θ) θ := fun θ =>
    hasDerivAt_of_tendstoUniformly hunif2
      (Eventually.of_forall fun n x =>
        (((hC3 (φ n)).2.1.deriv' (n := 2)).differentiable (by norm_num) x).hasDerivAt)
      hpt1 θ
  have hd2_eq : deriv (deriv (hstar : ℝ → Normal)) = g2 := by
    rw [hd1_eq]; exact funext fun θ => (hd_g1 θ).deriv
  have hg2_cont : Continuous g2 := hunif2.continuous
    (Filter.Eventually.of_forall fun n =>
      (((hC3 (φ n)).2.1.deriv' (n := 2)).deriv' (n := 1)).continuous).frequently
  have hcd2 : ContDiff ℝ 2 (hstar : ℝ → Normal) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun θ => (hd_hstar θ).differentiableAt, fun h => by simp at h, ?_⟩
    rw [hd1_eq, Nat.cast_one, contDiff_one_iff_deriv]
    refine ⟨fun θ => (hd_g1 θ).differentiableAt, ?_⟩
    rw [show deriv g1 = g2 from funext fun θ => (hd_g1 θ).deriv]
    exact hg2_cont
  have hg1_bd : ∀ θ, ‖g1 θ‖ ≤ 1 := fun θ =>
    le_of_tendsto' (continuous_norm.tendsto _ |>.comp (hpt1 θ)) fun n => (hC3 (φ n)).2.2.1 θ
  have hg2_bd : ∀ θ, ‖g2 θ‖ ≤ 1 := fun θ =>
    le_of_tendsto' (continuous_norm.tendsto _ |>.comp (hunif2.tendsto_at θ))
      fun n => (hC3 (φ n)).2.2.2.1 θ
  refine ⟨hcd2, fun θ => by rw [hd1_eq]; exact hg1_bd θ, fun θ => by rw [hd2_eq]; exact hg2_bd θ⟩

theorem BoxMap.fixedGraph_contDiff (M : BoxMap) :
    ContDiff ℝ 2 (M.fixedGraph : ℝ → Normal) ∧
    (∀ θ, ‖deriv (M.fixedGraph : ℝ → Normal) θ‖ ≤ 1) ∧
    (∀ θ, ‖deriv (deriv (M.fixedGraph : ℝ → Normal)) θ‖ ≤ 1) :=
  limit_contDiff_two_of_C3_bounds M.iter_PerC3 M.tendsto_iterate_fixedGraph

theorem BoxMap.theta_fixedGraph_contDiff (M : BoxMap) :
    ContDiff ℝ 2 (M.theta M.fixedGraph) ∧
    (∀ θ, 1 - M.b ≤ deriv (M.theta M.fixedGraph) θ) := by
  have hcd := M.fixedGraph_contDiff
  have hγ_cd : ContDiff ℝ 2 (fun θ : ℝ => (θ, M.fixedGraph θ)) := contDiff_id.prodMk hcd.1
  have hth_cd : ContDiff ℝ 2 (M.theta M.fixedGraph) :=
    (contDiff_id.add contDiff_const).add ((M.hf₁_smooth.of_le (by norm_num)).comp hγ_cd)
  refine ⟨hth_cd, fun θ => ?_⟩
  have hγ_d : HasDerivAt (fun t : ℝ => (t, M.fixedGraph t)) (1, deriv (M.fixedGraph : ℝ → Normal) θ) θ :=
    (hasDerivAt_id θ).prodMk (hcd.1.differentiable (by norm_num) θ).hasDerivAt
  have hf_d : HasDerivAt (fun t => M.f₁ (t, M.fixedGraph t))
      (fderiv ℝ M.f₁ (θ, M.fixedGraph θ) (1, deriv (M.fixedGraph : ℝ → Normal) θ)) θ :=
    (M.hf₁_smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt θ hγ_d
  have hth_d : deriv (M.theta M.fixedGraph) θ =
      1 + fderiv ℝ M.f₁ (θ, M.fixedGraph θ) (1, deriv (M.fixedGraph : ℝ → Normal) θ) :=
    (((hasDerivAt_id θ).add_const M.θ₀).add hf_d).deriv
  have hbd : |fderiv ℝ M.f₁ (θ, M.fixedGraph θ) (1, deriv (M.fixedGraph : ℝ → Normal) θ)| ≤ M.b := by
    have hnorm : ‖((1, deriv (M.fixedGraph : ℝ → Normal) θ) : ℝ × Normal)‖ ≤ 1 := by
      rw [Prod.norm_def, norm_one]; exact max_le le_rfl (hcd.2.1 θ)
    calc _ ≤ ‖fderiv ℝ M.f₁ (θ, M.fixedGraph θ)‖ *
              ‖((1, deriv (M.fixedGraph : ℝ → Normal) θ) : ℝ × Normal)‖ :=
            ContinuousLinearMap.le_opNorm _ _
         _ ≤ M.b * 1 := mul_le_mul (M.f₁_fderiv_bd _ (M.fixedGraph_mem.2.1 θ))
            hnorm (norm_nonneg _) M.hb_nonneg
         _ = M.b := mul_one M.b
  rw [hth_d]; linarith [(abs_le.mp hbd).1]

/-! ### Section 6: Full-orbit uniqueness inside the box `‖u‖ ≤ 1` -/

theorem BoxMap.box_orbit_unique (M : BoxMap) {p : ℤ → ℝ × Normal}
    (horbit : ∀ n : ℤ, p (n + 1) = M.step (p n))
    (hbox : ∀ n : ℤ, ‖(p n).2‖ ≤ 1) :
    ∀ n : ℤ, (p n).2 = M.fixedGraph (p n).1 := by
  let h := M.fixedGraph
  have hh : h ∈ PerLip := M.fixedGraph_mem
  let ξ : ℤ → Normal := fun n => (p n).2 - h (p n).1
  have hξ_bdd : BddAbove (range fun n => ‖ξ n‖) := ⟨2, by
    rintro _ ⟨n, rfl⟩
    calc ‖(p n).2 - h (p n).1‖
        ≤ ‖(p n).2‖ + ‖h (p n).1‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hbox n) (hh.2.1 _)
      _ = 2 := by norm_num⟩
  let S : ℝ := ⨆ n : ℤ, ‖ξ n‖
  have hS_ge : ∀ n : ℤ, ‖ξ n‖ ≤ S := fun n => le_ciSup hξ_bdd n
  have hS_nn : 0 ≤ S := le_trans (norm_nonneg (ξ 0)) (hS_ge 0)
  have hstep_err : ∀ n : ℤ, ‖(M.g₁ (p n) - M.gh h (p n).1)‖ ≤ M.b * ‖ξ n‖ ∧
      ‖h (M.theta h (p n).1) - h (p (n + 1)).1‖ ≤ M.b * ‖ξ n‖ := by
    intro n
    have hnorm_p : ‖p n - ((p n).1, h (p n).1)‖ ≤ ‖ξ n‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
      exact max_le (norm_nonneg _) le_rfl
    have hg_e : ‖M.g₁ (p n) - M.gh h (p n).1‖ ≤ M.b * ‖ξ n‖ :=
      le_trans (M.g₁_lip (hbox n) (hh.2.1 _)) (mul_le_mul_of_nonneg_left hnorm_p M.hb_nonneg)
    have hθ_eq : (p (n + 1)).1 - M.theta h (p n).1 =
        M.f₁ (p n) - M.f₁ ((p n).1, h (p n).1) := by
      rw [horbit n]; unfold BoxMap.step BoxMap.theta; ring
    have hθ_e : |M.theta h (p n).1 - (p (n + 1)).1| ≤ M.b * ‖ξ n‖ := by
      rw [abs_sub_comm, hθ_eq]
      exact le_trans (M.f₁_lip (hbox n) (hh.2.1 _)) (mul_le_mul_of_nonneg_left hnorm_p M.hb_nonneg)
    exact ⟨hg_e, le_trans (hh.2.2 _ _) hθ_e⟩
  have hcoord_le : ∀ (d : ℝ) (hd_pos : 0 < d) (isStab : Bool)
      (hstab : if isStab then d ≤ 1 - M.ν else d⁻¹ ≤ 1 - M.ν)
      (c : ℤ → ℝ) (e : ℤ → ℝ)
      (hc_bd : ∀ n, |c n| ≤ ‖ξ n‖)
      (he_bd : ∀ n, |e n| ≤ 2 * M.b * ‖ξ n‖)
      (hrel : ∀ n, c (n + 1) = d * c n + e n),
      ∀ n : ℤ, |c n| ≤ (1 - M.ν / 2) * S := by
    intro d hd_pos isStab hstab c e hc_bd he_bd hrel n
    have hb := M.b_le_ν_div100
    cases isStab with
    | true =>
      have hd_le : d ≤ 1 - M.ν := by simpa using hstab
      have hn1 := hrel (n - 1)
      have hsub_add : (n - 1) + 1 = n := by omega
      rw [hsub_add] at hn1
      rw [hn1]
      have htri : |d * c (n - 1) + e (n - 1)| ≤ d * |c (n - 1)| + |e (n - 1)| := by
        have := abs_add_le (d * c (n - 1)) (e (n - 1)); rwa [abs_mul, abs_of_pos hd_pos] at this
      have h1 : |c (n - 1)| ≤ S := le_trans (hc_bd _) (hS_ge _)
      have h2 : |e (n - 1)| ≤ 2 * M.b * S :=
        le_trans (he_bd _) (mul_le_mul_of_nonneg_left (hS_ge _) (by linarith [M.hb_nonneg]))
      have hd_mul : d * |c (n - 1)| ≤ (1 - M.ν) * S :=
        mul_le_mul hd_le h1 (abs_nonneg _) (by linarith [M.hν_lt])
      have hfac : 1 - M.ν + 2 * M.b ≤ 1 - M.ν / 2 := by linarith [M.hν_pos]
      linarith [mul_le_mul_of_nonneg_right hfac hS_nn]
    | false =>
      have hdi_le : d⁻¹ ≤ 1 - M.ν := by simpa using hstab
      have hdi_pos : 0 < d⁻¹ := inv_pos.mpr hd_pos
      have hn := hrel n
      have hce : c n = d⁻¹ * (c (n + 1) - e n) := by
        have : d ≠ 0 := hd_pos.ne'
        field_simp [this]; linarith
      rw [hce, abs_mul, abs_of_pos hdi_pos]
      have htri : |c (n + 1) - e n| ≤ |c (n + 1)| + |e n| := abs_sub _ _
      have h1 : |c (n + 1)| ≤ S := le_trans (hc_bd _) (hS_ge _)
      have h2 : |e n| ≤ 2 * M.b * S :=
        le_trans (he_bd _) (mul_le_mul_of_nonneg_left (hS_ge _) (by linarith [M.hb_nonneg]))
      have hfac : (1 - M.ν) * (1 + 2 * M.b) ≤ 1 - M.ν / 2 := by nlinarith [M.hν_lt, M.hν_pos]
      calc d⁻¹ * |c (n + 1) - e n|
          ≤ (1 - M.ν) * ((1 + 2 * M.b) * S) :=
            mul_le_mul hdi_le (by linarith) (abs_nonneg _) (by linarith [M.hν_lt])
        _ = ((1 - M.ν) * (1 + 2 * M.b)) * S := by ring
        _ ≤ (1 - M.ν / 2) * S := mul_le_mul_of_nonneg_right hfac hS_nn
  have hrel1 : ∀ n : ℤ, (ξ (n + 1)).1 =
      M.d₁ * (ξ n).1 +
        (((M.g₁ (p n) - M.gh h (p n).1).1) + (h (M.theta h (p n).1) - h (p (n + 1)).1).1) := by
    intro n
    have hinv := congrArg (fun q => q.2.1) (M.fixedGraph_invariant (p n).1)
    have hst := congrArg (fun q => q.2.1) (horbit n)
    change (p (n + 1)).2.1 - (h (p (n + 1)).1).1 =
      M.d₁ * ((p n).2.1 - (h (p n).1).1) +
        (((M.g₁ (p n)).1 - (M.g₁ ((p n).1, h (p n).1)).1) +
          ((h (M.theta h (p n).1)).1 - (h (p (n + 1)).1).1))
    simp only [BoxMap.step, BoxMap.gh] at hinv hst
    change M.d₁ * (h (p n).1).1 + (M.g₁ ((p n).1, h (p n).1)).1 = (h (M.theta h (p n).1)).1 at hinv
    linarith
  have hrel2 : ∀ n : ℤ, (ξ (n + 1)).2 =
      M.d₂ * (ξ n).2 +
        (((M.g₁ (p n) - M.gh h (p n).1).2) + (h (M.theta h (p n).1) - h (p (n + 1)).1).2) := by
    intro n
    have hinv := congrArg (fun q => q.2.2) (M.fixedGraph_invariant (p n).1)
    have hst := congrArg (fun q => q.2.2) (horbit n)
    change (p (n + 1)).2.2 - (h (p (n + 1)).1).2 =
      M.d₂ * ((p n).2.2 - (h (p n).1).2) +
        (((M.g₁ (p n)).2 - (M.g₁ ((p n).1, h (p n).1)).2) +
          ((h (M.theta h (p n).1)).2 - (h (p (n + 1)).1).2))
    simp only [BoxMap.step, BoxMap.gh] at hinv hst
    change M.d₂ * (h (p n).1).2 + (M.g₁ ((p n).1, h (p n).1)).2 = (h (M.theta h (p n).1)).2 at hinv
    linarith
  have hS_le : S ≤ (1 - M.ν / 2) * S := by
    refine ciSup_le fun n => ?_
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · exact hcoord_le M.d₁ M.d₁_pos M.isStable₁ M.hstab₁ (fun m => (ξ m).1)
        (fun m => (M.g₁ (p m) - M.gh h (p m).1).1 + (h (M.theta h (p m).1) - h (p (m + 1)).1).1)
        (fun m => le_max_left _ _)
        (fun m => by
          have ⟨he1, he2⟩ := hstep_err m
          have h1 : |(M.g₁ (p m) - M.gh h (p m).1).1| ≤ M.b * ‖ξ m‖ :=
            le_trans (le_max_left _ _) he1
          have h2 : |(h (M.theta h (p m).1) - h (p (m + 1)).1).1| ≤ M.b * ‖ξ m‖ :=
            le_trans (le_max_left _ _) he2
          exact le_trans (abs_add_le _ _) (by linarith))
        hrel1 n
    · exact hcoord_le M.d₂ M.d₂_pos M.isStable₂ M.hstab₂ (fun m => (ξ m).2)
        (fun m => (M.g₁ (p m) - M.gh h (p m).1).2 + (h (M.theta h (p m).1) - h (p (m + 1)).1).2)
        (fun m => le_max_right _ _)
        (fun m => by
          have ⟨he1, he2⟩ := hstep_err m
          have h1 : |(M.g₁ (p m) - M.gh h (p m).1).2| ≤ M.b * ‖ξ m‖ :=
            le_trans (le_max_right _ _) he1
          have h2 : |(h (M.theta h (p m).1) - h (p (m + 1)).1).2| ≤ M.b * ‖ξ m‖ :=
            le_trans (le_max_right _ _) he2
          exact le_trans (abs_add_le _ _) (by linarith))
        hrel2 n
  have hS0 : S = 0 := by nlinarith [M.hν_pos]
  intro n
  have hn0 : ‖ξ n‖ = 0 := le_antisymm (hS0 ▸ hS_ge n) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hn0)

/-! ### Section 7: Normal hyperbolicity along the invariant graph -/

/-- Normal derivative linear map `A(θ) : Normal →L[ℝ] Normal` in graph coordinates
`ξ = u - h_*(θ)` along the invariant graph `h_*`. -/
noncomputable def BoxMap.normalMat (M : BoxMap) (θ : ℝ) : Normal →L[ℝ] Normal :=
  let h := M.fixedGraph
  let diag : Normal →L[ℝ] Normal :=
    (M.d₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (M.d₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let inrN : Normal →L[ℝ] ℝ × Normal := ContinuousLinearMap.inr ℝ ℝ Normal
  let errG : Normal →L[ℝ] Normal := (fderiv ℝ M.g₁ (θ, h θ)).comp inrN
  let errF : Normal →L[ℝ] ℝ := (fderiv ℝ M.f₁ (θ, h θ)).comp inrN
  let dhd : Normal := deriv (h : ℝ → Normal) (M.theta h θ)
  diag + errG - errF.smulRight dhd

theorem BoxMap.normalMat_apply (M : BoxMap) (θ : ℝ) (v : Normal) :
    M.normalMat θ v =
      (M.d₁ * v.1, M.d₂ * v.2) +
      fderiv ℝ M.g₁ (θ, M.fixedGraph θ) (0, v) -
      (fderiv ℝ M.f₁ (θ, M.fixedGraph θ) (0, v)) • deriv (M.fixedGraph : ℝ → Normal)
        (M.theta M.fixedGraph θ) := by
  simp [BoxMap.normalMat]

theorem BoxMap.normalMat_err_bd (M : BoxMap) (θ : ℝ) (v : Normal) :
    ‖M.normalMat θ v - (M.d₁ * v.1, M.d₂ * v.2)‖ ≤ 2 * M.b * ‖v‖ := by
  have hh := M.fixedGraph_mem
  have hcd := M.fixedGraph_contDiff
  have hsub : M.normalMat θ v - (M.d₁ * v.1, M.d₂ * v.2) =
      fderiv ℝ M.g₁ (θ, M.fixedGraph θ) (0, v) -
      (fderiv ℝ M.f₁ (θ, M.fixedGraph θ) (0, v)) •
        deriv (M.fixedGraph : ℝ → Normal) (M.theta M.fixedGraph θ) := by
    rw [M.normalMat_apply]; abel
  rw [hsub]
  have hnv : ‖((0 : ℝ), v)‖ = ‖v‖ := by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)]
  have h1 : ‖fderiv ℝ M.g₁ (θ, M.fixedGraph θ) (0, v)‖ ≤ M.b * ‖v‖ := by
    calc _ ≤ ‖fderiv ℝ M.g₁ (θ, M.fixedGraph θ)‖ * ‖((0 : ℝ), v)‖ :=
            ContinuousLinearMap.le_opNorm _ _
         _ ≤ M.b * ‖v‖ := by
            rw [hnv]
            exact mul_le_mul_of_nonneg_right (M.g₁_fderiv_bd _ (hh.2.1 θ)) (norm_nonneg v)
  have h2 : |fderiv ℝ M.f₁ (θ, M.fixedGraph θ) (0, v)| ≤ M.b * ‖v‖ := by
    calc _ ≤ ‖fderiv ℝ M.f₁ (θ, M.fixedGraph θ)‖ * ‖((0 : ℝ), v)‖ :=
            ContinuousLinearMap.le_opNorm _ _
         _ ≤ M.b * ‖v‖ := by
            rw [hnv]
            exact mul_le_mul_of_nonneg_right (M.f₁_fderiv_bd _ (hh.2.1 θ)) (norm_nonneg v)
  have h3 : ‖(fderiv ℝ M.f₁ (θ, M.fixedGraph θ) (0, v)) •
      deriv (M.fixedGraph : ℝ → Normal) (M.theta M.fixedGraph θ)‖ ≤ M.b * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ (M.b * ‖v‖) * 1 := mul_le_mul h2 (hcd.2.1 _) (norm_nonneg _)
            (mul_nonneg M.hb_nonneg (norm_nonneg v))
         _ = M.b * ‖v‖ := mul_one _
  exact le_trans (norm_sub_le _ _) (by linarith)

theorem BoxMap.normalMat_hasFDerivAt (M : BoxMap) (θ : ℝ) :
    HasFDerivAt (fun u : Normal =>
      (M.step (θ, M.fixedGraph θ + u)).2 -
      M.fixedGraph ((M.step (θ, M.fixedGraph θ + u)).1)) (M.normalMat θ) 0 := by
  let h := M.fixedGraph
  have hcd := M.fixedGraph_contDiff
  have harg : HasFDerivAt (fun u : Normal => (θ, h θ + u))
      (ContinuousLinearMap.inr ℝ ℝ Normal) 0 :=
    (hasFDerivAt_const θ (0 : Normal)).prodMk ((hasFDerivAt_id (0 : Normal)).const_add (h θ))
  have h0 : (θ, h θ + (0 : Normal)) = (θ, h θ) := by simp
  have hf_d : HasFDerivAt (fun u : Normal => M.f₁ (θ, h θ + u))
      ((fderiv ℝ M.f₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal)) 0 := by
    have hf0 : HasFDerivAt M.f₁ (fderiv ℝ M.f₁ (θ, h θ)) (θ, h θ + (0 : Normal)) := by
      rw [h0]; exact (M.hf₁_smooth.differentiable (by norm_num) (θ, h θ)).hasFDerivAt
    exact hf0.comp 0 harg
  have hg_d : HasFDerivAt (fun u : Normal => M.g₁ (θ, h θ + u))
      ((fderiv ℝ M.g₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal)) 0 := by
    have hg0 : HasFDerivAt M.g₁ (fderiv ℝ M.g₁ (θ, h θ)) (θ, h θ + (0 : Normal)) := by
      rw [h0]; exact (M.hg₁_smooth.differentiable (by norm_num) (θ, h θ)).hasFDerivAt
    exact hg0.comp 0 harg
  have hstep1 : HasFDerivAt (fun u : Normal => (M.step (θ, h θ + u)).1)
      ((fderiv ℝ M.f₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal)) 0 := by
    have hfun : (fun u : Normal => (M.step (θ, h θ + u)).1) =
        fun u => (θ + M.θ₀) + M.f₁ (θ, h θ + u) := rfl
    rw [hfun]
    exact hf_d.const_add (θ + M.θ₀)
  have hstep2 : HasFDerivAt (fun u : Normal => (M.step (θ, h θ + u)).2)
      (((M.d₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (M.d₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        (fderiv ℝ M.g₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal)) 0 := by
    have hlin : HasFDerivAt (fun u : Normal => (M.d₁ * (h θ + u).1, M.d₂ * (h θ + u).2))
        ((M.d₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (M.d₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 := by
      have h1 : HasFDerivAt (fun u : Normal => M.d₁ * (h θ + u).1)
          (M.d₁ • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
        simpa [Prod.fst_add] using ((hasFDerivAt_const (h θ).1 0).add
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).const_mul M.d₁
      have h2 : HasFDerivAt (fun u : Normal => M.d₂ * (h θ + u).2)
          (M.d₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
        simpa [Prod.snd_add] using ((hasFDerivAt_const (h θ).2 0).add
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).const_mul M.d₂
      exact h1.prodMk h2
    exact hlin.add hg_d
  have hh_d : HasFDerivAt (fun u : Normal => h ((M.step (θ, h θ + u)).1))
      (((fderiv ℝ M.f₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal)).smulRight
        (deriv (h : ℝ → Normal) (M.theta h θ))) 0 := by
    have hh0 : (M.step (θ, h θ + 0)).1 = M.theta h θ := by
      simp [BoxMap.step, BoxMap.theta]
    have hd : HasDerivAt (h : ℝ → Normal) (deriv (h : ℝ → Normal) (M.theta h θ))
        ((M.step (θ, h θ + 0)).1) := by
      rw [hh0]; exact (hcd.1.differentiable (by norm_num) _).hasDerivAt
    have hc := hd.hasFDerivAt.comp 0 hstep1
    have hsm : (ContinuousLinearMap.toSpanSingleton ℝ (deriv (h : ℝ → Normal) (M.theta h θ))).comp
        ((fderiv ℝ M.f₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal)) =
        ((fderiv ℝ M.f₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal)).smulRight
          (deriv (h : ℝ → Normal) (M.theta h θ)) := by
      ext v <;> simp
    rw [hsm] at hc
    exact hc
  exact hstep2.sub hh_d

theorem BoxMap.normalMat_per (M : BoxMap) (θ : ℝ) :
    M.normalMat (θ + 2 * Real.pi) = M.normalMat θ := by
  let h := M.fixedGraph
  have hh := M.fixedGraph_mem
  have hcd := M.fixedGraph_contDiff
  have hfp_per : fderiv ℝ M.f₁ (θ + 2 * Real.pi, h θ) = fderiv ℝ M.f₁ (θ, h θ) := by
    have hshift : (M.f₁ ∘ fun p : ℝ × Normal => id p + (2 * Real.pi, 0)) = M.f₁ :=
      funext fun p => by simpa [Prod.add_def] using M.hf₁_per p.1 p.2
    have h1 := ((M.hf₁_smooth.differentiable (by norm_num)
      ((θ, h θ) + (2 * Real.pi, 0))).hasFDerivAt.comp (θ, h θ)
        ((hasFDerivAt_id _).add_const (2 * Real.pi, 0)))
    rw [hshift] at h1
    simpa [Prod.add_def] using h1.unique (M.hf₁_smooth.differentiable (by norm_num) (θ, h θ)).hasFDerivAt
  have hgp_per : fderiv ℝ M.g₁ (θ + 2 * Real.pi, h θ) = fderiv ℝ M.g₁ (θ, h θ) := by
    have hshift : (M.g₁ ∘ fun p : ℝ × Normal => id p + (2 * Real.pi, 0)) = M.g₁ :=
      funext fun p => by simpa [Prod.add_def] using M.hg₁_per p.1 p.2
    have h1 := ((M.hg₁_smooth.differentiable (by norm_num)
      ((θ, h θ) + (2 * Real.pi, 0))).hasFDerivAt.comp (θ, h θ)
        ((hasFDerivAt_id _).add_const (2 * Real.pi, 0)))
    rw [hshift] at h1
    simpa [Prod.add_def] using h1.unique (M.hg₁_smooth.differentiable (by norm_num) (θ, h θ)).hasFDerivAt
  have hdh_per := deriv_periodic (hcd.1.differentiable (by norm_num)) hh.1 (M.theta h θ)
  ext v <;> simp [BoxMap.normalMat_apply, h, hh.1, M.theta_add_two_pi hh.1, hfp_per, hgp_per, hdh_per]

theorem BoxMap.normalMat_continuous (M : BoxMap) : Continuous M.normalMat := by
  let h := M.fixedGraph
  have hcd := M.fixedGraph_contDiff
  have hγ : Continuous (fun θ : ℝ => (θ, h θ)) := continuous_id.prodMk h.continuous
  have hth : Continuous (M.theta h) :=
    (continuous_id.add continuous_const).add (M.hf₁_smooth.continuous.comp hγ)
  have hdg : Continuous (fun θ => (fderiv ℝ M.g₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal)) :=
    ((M.hg₁_smooth.continuous_fderiv (by norm_num)).comp hγ).clm_comp continuous_const
  have hdf : Continuous (fun θ => (fderiv ℝ M.f₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal)) :=
    ((M.hf₁_smooth.continuous_fderiv (by norm_num)).comp hγ).clm_comp continuous_const
  have hdh : Continuous (fun θ => deriv (h : ℝ → Normal) (M.theta h θ)) :=
    (hcd.1.continuous_deriv (by norm_num)).comp hth
  exact (continuous_const.add hdg).sub (ContinuousLinearMap.smulRightL ℝ Normal Normal
    |>.continuous.comp hdf |>.clm_apply hdh)

/-- Closed space of `2π`-periodic continuous scalar functions bounded by `1/2`. -/
private def SlopeSpace : Set (ℝ →ᵇ ℝ) :=
  {σ | (∀ θ, σ (θ + 2 * Real.pi) = σ θ) ∧ (∀ θ, |σ θ| ≤ 1 / 2)}

private theorem zero_mem_SlopeSpace : (0 : ℝ →ᵇ ℝ) ∈ SlopeSpace :=
  ⟨fun _ => rfl, fun _ => by simp⟩

private theorem SlopeSpace_isClosed : IsClosed SlopeSpace := by
  have h1 : IsClosed {σ : ℝ →ᵇ ℝ | ∀ θ, σ (θ + 2 * Real.pi) = σ θ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun θ =>
      isClosed_eq (bcf_continuous_eval (θ + 2 * Real.pi)) (bcf_continuous_eval θ)
  have h2 : IsClosed {σ : ℝ →ᵇ ℝ | ∀ θ, |σ θ| ≤ 1 / 2} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun θ =>
      isClosed_le (continuous_abs.comp (bcf_continuous_eval θ)) continuous_const
  exact h1.inter h2

private theorem mobius_bounds {d₁ d₂ ν b α β γ δ : ℝ}
    (hν : 0 < ν) (hν2 : ν < 1 / 2) (hb0 : 0 ≤ b) (hb : b ≤ ν / 100)
    (hd₁_lo : 1 / 2 ≤ d₁) (hd₁_hi : d₁ ≤ 1 - ν)
    (hd₂_lo : 1 / 2 ≤ d₂) (hd₂_hi : d₂ ≤ 2) (hd₂_inv : d₂⁻¹ ≤ 1 - ν)
    (hα : |α| ≤ d₁ + 2 * b) (hβ : |β| ≤ 2 * b)
    (hγ : |γ| ≤ 2 * b) (hδ_lo : d₂ - 2 * b ≤ δ) (hδ_hi : δ ≤ d₂ + 2 * b) :
    (∀ x : ℝ, |x| ≤ 1 / 2 → 1 + ν / 2 ≤ γ * x + δ) ∧
    (∀ x : ℝ, |x| ≤ 1 / 2 → |(α * x + β) / (γ * x + δ)| ≤ 1 / 2) ∧
    (∀ x y : ℝ, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
      |(α * x + β) / (γ * x + δ) - (α * y + β) / (γ * y + δ)| ≤ (1 - ν) * |x - y|) := by
  have hd₂_pos : 0 < d₂ := by linarith
  have h1d2 : 1 ≤ (1 - ν) * d₂ := by
    have := mul_le_mul_of_nonneg_right hd₂_inv hd₂_pos.le
    rwa [inv_mul_cancel₀ hd₂_pos.ne'] at this
  have hden_lo : ∀ x : ℝ, |x| ≤ 1 / 2 → d₂ - 3 * b ≤ γ * x + δ := by
    intro x hx
    have : |γ * x| ≤ b := by
      rw [abs_mul]; nlinarith [abs_nonneg γ, abs_nonneg x]
    linarith [(abs_le.mp this).1]
  have hden_ge : ∀ x : ℝ, |x| ≤ 1 / 2 → 1 + ν / 2 ≤ γ * x + δ := by
    intro x hx
    have h1 := hden_lo x hx
    nlinarith
  have hd1_d2 : d₁ ≤ (1 - ν) ^ 2 * d₂ := by nlinarith
  refine ⟨hden_ge, fun x hx => ?_, fun x y hx hy => ?_⟩
  · have hdp : 0 < γ * x + δ := by linarith [hden_ge x hx]
    rw [abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    have hnum : |α * x + β| ≤ (d₁ + 2 * b) / 2 + 2 * b := by
      calc _ ≤ |α * x| + |β| := abs_add_le _ _
           _ = |α| * |x| + |β| := by rw [abs_mul]
           _ ≤ (d₁ + 2 * b) * (1 / 2) + 2 * b := by nlinarith [abs_nonneg α, abs_nonneg x]
           _ = (d₁ + 2 * b) / 2 + 2 * b := by ring
    nlinarith [hden_ge x hx]
  · have hdx : 0 < γ * x + δ := by linarith [hden_ge x hx]
    have hdy : 0 < γ * y + δ := by linarith [hden_ge y hy]
    have hdiff : (α * x + β) / (γ * x + δ) - (α * y + β) / (γ * y + δ) =
        (α * δ - β * γ) * (x - y) / ((γ * x + δ) * (γ * y + δ)) := by
      have hdx' : x * γ + δ ≠ 0 := by linarith
      have hdy' : y * γ + δ ≠ 0 := by linarith
      field_simp [hdx.ne', hdy.ne', hdx', hdy']; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hdx hdy), div_le_iff₀ (mul_pos hdx hdy)]
    have hdet : |α * δ - β * γ| ≤ (d₁ + 2 * b) * (d₂ + 2 * b) + 4 * b ^ 2 := by
      have hδ_pos : 0 < δ := by linarith
      calc _ ≤ |α * δ| + |β * γ| := abs_sub _ _
           _ = |α| * δ + |β| * |γ| := by rw [abs_mul, abs_mul, abs_of_pos hδ_pos]
           _ ≤ (d₁ + 2 * b) * (d₂ + 2 * b) + (2 * b) * (2 * b) :=
              add_le_add
                (mul_le_mul hα hδ_hi hδ_pos.le (by linarith))
                (mul_le_mul hβ hγ (abs_nonneg γ) (by linarith))
           _ = (d₁ + 2 * b) * (d₂ + 2 * b) + 4 * b ^ 2 := by ring
    have hden_prod : (d₂ - 3 * b) ^ 2 ≤ (γ * x + δ) * (γ * y + δ) := by
      have hx' := hden_lo x hx; have hy' := hden_lo y hy
      have hpos' : 0 ≤ d₂ - 3 * b := by linarith
      nlinarith
    have hkey : (d₁ + 2 * b) * (d₂ + 2 * b) + 4 * b ^ 2 ≤ (1 - ν) * (d₂ - 3 * b) ^ 2 := by
      have h1 : (d₁ + 2 * b) * (d₂ + 2 * b) + 4 * b ^ 2 ≤
          (1 - ν) ^ 2 * d₂ ^ 2 + 4 * b * d₂ + 8 * b ^ 2 := by
        have hpos : 0 ≤ d₂ + 2 * b := by linarith
        have ha : (d₁ + 2 * b) * (d₂ + 2 * b) ≤ ((1 - ν) ^ 2 * d₂ + 2 * b) * (d₂ + 2 * b) :=
          mul_le_mul_of_nonneg_right (by linarith [hd1_d2]) hpos
        have h1mν_sq : (1 - ν) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ 1 - ν := by linarith
          have h1' : 1 - ν ≤ 1 := by linarith
          calc (1 - ν) ^ 2 = (1 - ν) * (1 - ν) := sq _
               _ ≤ 1 * 1 := mul_le_mul h1' h1' h0 zero_le_one
               _ = 1 := one_mul 1
        have hmid : 2 * b * d₂ * (1 + (1 - ν) ^ 2) ≤ 4 * b * d₂ := by
          have hbd_nn : 0 ≤ 2 * b * d₂ := by positivity
          calc 2 * b * d₂ * (1 + (1 - ν) ^ 2) ≤ 2 * b * d₂ * 2 :=
                mul_le_mul_of_nonneg_left (by linarith) hbd_nn
               _ = 4 * b * d₂ := by ring
        linarith [ha, hmid]
      have h2 : (1 - ν) * (d₂ - 3 * b) ^ 2 ≥ (1 - ν) * d₂ ^ 2 - 6 * b * d₂ := by
        have hbd_nn : 0 ≤ 6 * b * d₂ := by positivity
        have h6 : 6 * (1 - ν) * b * d₂ ≤ 6 * b * d₂ := by
          have : (1 - ν) * (6 * b * d₂) ≤ 1 * (6 * b * d₂) :=
            mul_le_mul_of_nonneg_right (by linarith) hbd_nn
          linarith
        have h9 : 0 ≤ 9 * (1 - ν) * b ^ 2 := mul_nonneg (by linarith) (sq_nonneg b)
        linarith [h6, h9]
      have hgap : (ν - ν ^ 2) * d₂ ^ 2 ≥ (ν / 4) * d₂ := by
        have hν2_le : ν ^ 2 ≤ ν / 2 := by
          have := mul_le_mul_of_nonneg_left hν2.le hν.le
          rw [← sq] at this; linarith
        have hν_sq : ν / 2 ≤ ν - ν ^ 2 := by linarith
        have hd2_sq : (1 / 2) * d₂ ≤ d₂ ^ 2 := by
          have := mul_le_mul_of_nonneg_right hd₂_lo hd₂_pos.le
          rwa [← sq] at this
        have hmul := mul_le_mul hν_sq hd2_sq (by positivity) (by linarith)
        linarith
      have hbd1 : 10 * b * d₂ ≤ (ν / 10) * d₂ :=
        mul_le_mul_of_nonneg_right (by linarith : 10 * b ≤ ν / 10) hd₂_pos.le
      have hbd2 : 8 * b ^ 2 ≤ (ν / 10) * d₂ := by
        have hb_hi : b ≤ 1 / 200 := by linarith
        have hb_sq : b ^ 2 ≤ (1 / 200) * (ν / 100) := by
          rw [sq]; exact mul_le_mul hb_hi hb hb0 (by norm_num)
        have h10 : (ν / 10) * (1 / 2) ≤ (ν / 10) * d₂ :=
          mul_le_mul_of_nonneg_left hd₂_lo (by positivity)
        linarith
      have halg : (1 - ν) * d₂ ^ 2 - (1 - ν) ^ 2 * d₂ ^ 2 = (ν - ν ^ 2) * d₂ ^ 2 := by ring
      have hνd : 0 < ν * d₂ := mul_pos hν hd₂_pos
      linarith
    have hmul := mul_le_mul_of_nonneg_right (le_trans hdet (le_trans hkey
      (mul_le_mul_of_nonneg_left hden_prod (by linarith)))) (abs_nonneg (x - y))
    linarith

/-- Existence of continuous `2π`-periodic invariant contracting and expanding line sections
for a `2 × 2` diagonally dominated matrix family over a circle homeomorphism `Θ`. -/
private theorem mixed_invariant_lines {d₁ d₂ ν b : ℝ}
    (hν : 0 < ν) (hν2 : ν < 1 / 2) (hb0 : 0 ≤ b) (hb : b ≤ ν / 100)
    (hd₁_lo : 1 / 2 ≤ d₁) (hd₁_hi : d₁ ≤ 1 - ν)
    (hd₂_lo : 1 / 2 ≤ d₂) (hd₂_hi : d₂ ≤ 2) (hd₂_inv : d₂⁻¹ ≤ 1 - ν)
    {Θ Ψ : ℝ → ℝ} (hΘ_cont : Continuous Θ) (hΨ_cont : Continuous Ψ)
    (hΘ_per : ∀ θ, Θ (θ + 2 * Real.pi) = Θ θ + 2 * Real.pi)
    (hΨ_per : ∀ s, Ψ (s + 2 * Real.pi) = Ψ s + 2 * Real.pi)
    (hΘΨ : ∀ s, Θ (Ψ s) = s) (hΨΘ : ∀ θ, Ψ (Θ θ) = θ)
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ → ℝ}
    (hc₁₁ : Continuous a₁₁) (hc₁₂ : Continuous a₁₂)
    (hc₂₁ : Continuous a₂₁) (hc₂₂ : Continuous a₂₂)
    (hp₁₁ : ∀ θ, a₁₁ (θ + 2 * Real.pi) = a₁₁ θ)
    (hp₁₂ : ∀ θ, a₁₂ (θ + 2 * Real.pi) = a₁₂ θ)
    (hp₂₁ : ∀ θ, a₂₁ (θ + 2 * Real.pi) = a₂₁ θ)
    (hp₂₂ : ∀ θ, a₂₂ (θ + 2 * Real.pi) = a₂₂ θ)
    (hb₁₁ : ∀ θ, |a₁₁ θ| ≤ d₁ + 2 * b)
    (hb₁₂ : ∀ θ, |a₁₂ θ| ≤ 2 * b)
    (hb₂₁ : ∀ θ, |a₂₁ θ| ≤ 2 * b)
    (hb₂₂ : ∀ θ, d₂ - 2 * b ≤ a₂₂ θ ∧ a₂₂ θ ≤ d₂ + 2 * b) :
    ∃ (σs σu : ℝ → ℝ),
      Continuous σs ∧ Continuous σu ∧
      (∀ θ, σs (θ + 2 * Real.pi) = σs θ) ∧
      (∀ θ, σu (θ + 2 * Real.pi) = σu θ) ∧
      (∀ θ, |σs θ| ≤ 1 / 2) ∧ (∀ θ, |σu θ| ≤ 1 / 2) ∧
      (∀ θ, ∃ μ : ℝ, |μ| ≤ 1 - ν / 2 ∧
        a₁₁ θ + a₁₂ θ * σs θ = μ ∧
        a₂₁ θ + a₂₂ θ * σs θ = μ * σs (Θ θ)) ∧
      (∀ θ, ∃ μ : ℝ, 1 + ν / 2 ≤ μ ∧
        a₁₁ θ * σu θ + a₁₂ θ = μ * σu (Θ θ) ∧
        a₂₁ θ * σu θ + a₂₂ θ = μ) := by
  letI : CompleteSpace SlopeSpace := SlopeSpace_isClosed.isComplete.completeSpace_coe
  letI : Nonempty SlopeSpace := ⟨⟨0, zero_mem_SlopeSpace⟩⟩
  let K : NNReal := ⟨1 - ν, by linarith⟩
  have hK_lt : K < 1 := by change (1 - ν : ℝ) < 1; linarith
  -- Construct unstable slope `σu` via `Φu σ s = (a₁₁(Ψ s) σ(Ψ s) + a₁₂(Ψ s)) / (a₂₁(Ψ s) σ(Ψ s) + a₂₂(Ψ s))`.
  have hm_u : ∀ θ, _ := fun θ => mobius_bounds hν hν2 hb0 hb hd₁_lo hd₁_hi hd₂_lo hd₂_hi hd₂_inv
    (hb₁₁ θ) (hb₁₂ θ) (hb₂₁ θ) (hb₂₂ θ).1 (hb₂₂ θ).2
  let Φu_fun : (σ : ℝ →ᵇ ℝ) → ℝ → ℝ := fun σ s =>
    (a₁₁ (Ψ s) * σ (Ψ s) + a₁₂ (Ψ s)) / (a₂₁ (Ψ s) * σ (Ψ s) + a₂₂ (Ψ s))
  let Φu : SlopeSpace → SlopeSpace := fun σ =>
    ⟨BoundedContinuousFunction.mkOfBound
      { toFun := Φu_fun σ.1
        continuous_toFun :=
          (((hc₁₁.comp hΨ_cont).mul (σ.1.continuous.comp hΨ_cont)).add
            (hc₁₂.comp hΨ_cont)).div
          (((hc₂₁.comp hΨ_cont).mul (σ.1.continuous.comp hΨ_cont)).add
            (hc₂₂.comp hΨ_cont))
          (fun s => by linarith [(hm_u (Ψ s)).1 (σ.1 (Ψ s)) (σ.2.2 (Ψ s))]) }
      1 (fun s₁ s₂ => by
        have h1 := (hm_u (Ψ s₁)).2.1 (σ.1 (Ψ s₁)) (σ.2.2 (Ψ s₁))
        have h2 := (hm_u (Ψ s₂)).2.1 (σ.1 (Ψ s₂)) (σ.2.2 (Ψ s₂))
        rw [Real.dist_eq]
        change |Φu_fun σ.1 s₁ - Φu_fun σ.1 s₂| ≤ 1
        linarith [abs_sub (Φu_fun σ.1 s₁) (Φu_fun σ.1 s₂)]),
     ⟨fun s => by
        simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, Φu_fun]
        rw [hΨ_per, hp₁₁, hp₁₂, hp₂₁, hp₂₂, σ.2.1],
      fun s => by
        simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, Φu_fun]
        exact (hm_u (Ψ s)).2.1 (σ.1 (Ψ s)) (σ.2.2 (Ψ s))⟩⟩
  have hΦu_contr : ContractingWith K Φu := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun σ τ => ?_⟩
    change dist (Φu σ).1 (Φu τ).1 ≤ (1 - ν) * dist σ.1 τ.1
    rw [dist_eq_norm, dist_eq_norm,
        BoundedContinuousFunction.norm_le (mul_nonneg (by linarith) (norm_nonneg _))]
    intro s
    rw [BoundedContinuousFunction.sub_apply]
    simp only [Φu, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, Φu_fun,
      Real.norm_eq_abs]
    have hstep := (hm_u (Ψ s)).2.2 (σ.1 (Ψ s)) (τ.1 (Ψ s)) (σ.2.2 (Ψ s)) (τ.2.2 (Ψ s))
    have hpt : |σ.1 (Ψ s) - τ.1 (Ψ s)| ≤ ‖σ.1 - τ.1‖ := by
      simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (σ.1 - τ.1) (Ψ s)
    exact le_trans hstep (mul_le_mul_of_nonneg_left hpt (by linarith))
  let σu_sub : SlopeSpace := hΦu_contr.fixedPoint Φu
  have hσu_fp := hΦu_contr.fixedPoint_isFixedPt
  -- Construct stable slope `σs` via `Φs σ θ = (a₁₁ θ σ(Θ θ) - a₂₁ θ) / (a₂₂ θ - a₁₂ θ σ(Θ θ))`.
  have hm_s : ∀ θ, _ := fun θ => mobius_bounds (α := a₁₁ θ) (β := -a₂₁ θ) (γ := -a₁₂ θ) (δ := a₂₂ θ)
    hν hν2 hb0 hb hd₁_lo hd₁_hi hd₂_lo hd₂_hi hd₂_inv
    (hb₁₁ θ) (by rw [abs_neg]; exact hb₂₁ θ) (by rw [abs_neg]; exact hb₁₂ θ)
    (hb₂₂ θ).1 (hb₂₂ θ).2
  let Φs_fun : (σ : ℝ →ᵇ ℝ) → ℝ → ℝ := fun σ θ =>
    (a₁₁ θ * σ (Θ θ) + (-a₂₁ θ)) / ((-a₁₂ θ) * σ (Θ θ) + a₂₂ θ)
  let Φs : SlopeSpace → SlopeSpace := fun σ =>
    ⟨BoundedContinuousFunction.mkOfBound
      { toFun := Φs_fun σ.1
        continuous_toFun :=
          ((hc₁₁.mul (σ.1.continuous.comp hΘ_cont)).add hc₂₁.neg).div
          ((hc₁₂.neg.mul (σ.1.continuous.comp hΘ_cont)).add hc₂₂)
          (fun θ => by linarith [(hm_s θ).1 (σ.1 (Θ θ)) (σ.2.2 (Θ θ))]) }
      1 (fun θ₁ θ₂ => by
        have h1 := (hm_s θ₁).2.1 (σ.1 (Θ θ₁)) (σ.2.2 (Θ θ₁))
        have h2 := (hm_s θ₂).2.1 (σ.1 (Θ θ₂)) (σ.2.2 (Θ θ₂))
        rw [Real.dist_eq]
        change |Φs_fun σ.1 θ₁ - Φs_fun σ.1 θ₂| ≤ 1
        linarith [abs_sub (Φs_fun σ.1 θ₁) (Φs_fun σ.1 θ₂)]),
     ⟨fun θ => by
        simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, Φs_fun]
        rw [hΘ_per, hp₁₁, hp₁₂, hp₂₁, hp₂₂, σ.2.1],
      fun θ => by
        simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, Φs_fun]
        exact (hm_s θ).2.1 (σ.1 (Θ θ)) (σ.2.2 (Θ θ))⟩⟩
  have hΦs_contr : ContractingWith K Φs := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun σ τ => ?_⟩
    change dist (Φs σ).1 (Φs τ).1 ≤ (1 - ν) * dist σ.1 τ.1
    rw [dist_eq_norm, dist_eq_norm,
        BoundedContinuousFunction.norm_le (mul_nonneg (by linarith) (norm_nonneg _))]
    intro θ
    rw [BoundedContinuousFunction.sub_apply]
    simp only [Φs, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, Φs_fun,
      Real.norm_eq_abs]
    have hstep := (hm_s θ).2.2 (σ.1 (Θ θ)) (τ.1 (Θ θ)) (σ.2.2 (Θ θ)) (τ.2.2 (Θ θ))
    have hpt : |σ.1 (Θ θ) - τ.1 (Θ θ)| ≤ ‖σ.1 - τ.1‖ := by
      simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (σ.1 - τ.1) (Θ θ)
    exact le_trans hstep (mul_le_mul_of_nonneg_left hpt (by linarith))
  let σs_sub : SlopeSpace := hΦs_contr.fixedPoint Φs
  have hσs_fp := hΦs_contr.fixedPoint_isFixedPt
  refine ⟨σs_sub.1, σu_sub.1, σs_sub.1.continuous, σu_sub.1.continuous,
    σs_sub.2.1, σu_sub.2.1, σs_sub.2.2, σu_sub.2.2, ?_, ?_⟩
  · intro θ
    refine ⟨a₁₁ θ + a₁₂ θ * σs_sub.1 θ, ?_, rfl, ?_⟩
    · have h1 := hb₁₁ θ; have h2 := hb₁₂ θ; have h3 := σs_sub.2.2 θ
      calc |a₁₁ θ + a₁₂ θ * σs_sub.1 θ|
          ≤ |a₁₁ θ| + |a₁₂ θ| * |σs_sub.1 θ| := by
            have := abs_add_le (a₁₁ θ) (a₁₂ θ * σs_sub.1 θ); rwa [abs_mul] at this
        _ ≤ (d₁ + 2 * b) + (2 * b) * (1 / 2) := by nlinarith [abs_nonneg (a₁₂ θ)]
        _ ≤ 1 - ν / 2 := by linarith
    · have hfp_eq : σs_sub.1 θ = Φs_fun σs_sub.1 θ := by
        have := congrArg (fun x : SlopeSpace => x.1 θ) hσs_fp
        simpa [Φs, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk] using this.symm
      have hden_pos : 0 < (-a₁₂ θ) * σs_sub.1 (Θ θ) + a₂₂ θ := by
        linarith [(hm_s θ).1 (σs_sub.1 (Θ θ)) (σs_sub.2.2 (Θ θ))]
      dsimp only [Φs_fun] at hfp_eq
      have hmul := (eq_div_iff hden_pos.ne').mp hfp_eq
      linarith
  · intro θ
    refine ⟨a₂₁ θ * σu_sub.1 θ + a₂₂ θ,
      (hm_u θ).1 (σu_sub.1 θ) (σu_sub.2.2 θ), ?_, rfl⟩
    have hfp_eq : σu_sub.1 (Θ θ) = Φu_fun σu_sub.1 (Θ θ) := by
      have := congrArg (fun x : SlopeSpace => x.1 (Θ θ)) hσu_fp
      simpa [Φu, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk] using this.symm
    dsimp only [Φu_fun] at hfp_eq
    rw [hΨΘ] at hfp_eq
    have hden_pos : 0 < a₂₁ θ * σu_sub.1 θ + a₂₂ θ := by
      linarith [(hm_u θ).1 (σu_sub.1 θ) (σu_sub.2.2 θ)]
    have hmul := (eq_div_iff hden_pos.ne').mp hfp_eq
    linarith

/-- Normal hyperbolicity statement matching Lemma 6.1 (`lem:graph`). -/
def BoxMap.NormalHyperbolicity (M : BoxMap) : Prop :=
  (M.stableDim = 2 →
    ∀ θ v, ‖M.normalMat θ v‖ ≤ (1 - M.ν / 2) * ‖v‖) ∧
  (M.stableDim = 0 →
    ∀ θ v, (1 + M.ν / 2) * ‖v‖ ≤ ‖M.normalMat θ v‖) ∧
  (M.stableDim = 1 →
    ∃ (vs vu : ℝ → Normal),
      Continuous vs ∧ Continuous vu ∧
      (∀ θ, vs (θ + 2 * Real.pi) = vs θ) ∧
      (∀ θ, vu (θ + 2 * Real.pi) = vu θ) ∧
      (∀ θ, 3 / 4 ≤ |(vs θ).1 * (vu θ).2 - (vs θ).2 * (vu θ).1|) ∧
      (∀ θ, ∃ μ : ℝ, |μ| ≤ 1 - M.ν / 2 ∧
        M.normalMat θ (vs θ) = μ • vs (M.theta M.fixedGraph θ)) ∧
      (∀ θ, ∃ μ : ℝ, 1 + M.ν / 2 ≤ μ ∧
        M.normalMat θ (vu θ) = μ • vu (M.theta M.fixedGraph θ)))

theorem BoxMap.normal_hyperbolicity (M : BoxMap) : M.NormalHyperbolicity := by
  have hb := M.b_le_ν_div100
  have hν := M.hν_pos; have hν2 := M.hν_lt
  refine ⟨?_, ?_, ?_⟩
  · -- Case `stableDim = 2` (both normal directions contract)
    intro hsd θ v
    have hs1 : M.isStable₁ = true := by
      unfold BoxMap.stableDim at hsd
      cases h1 : M.isStable₁ <;> cases h2 : M.isStable₂ <;> simp [h1, h2] at hsd ⊢
    have hs2 : M.isStable₂ = true := by
      unfold BoxMap.stableDim at hsd
      cases h1 : M.isStable₁ <;> cases h2 : M.isStable₂ <;> simp [h1, h2] at hsd ⊢
    have hd1 : M.d₁ ≤ 1 - M.ν := by simpa [hs1] using M.hstab₁
    have hd2 : M.d₂ ≤ 1 - M.ν := by simpa [hs2] using M.hstab₂
    have hdiag : ‖(M.d₁ * v.1, M.d₂ * v.2)‖ ≤ (1 - M.ν) * ‖v‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos M.d₁_pos, abs_of_pos M.d₂_pos]
      have hv1 : |v.1| ≤ ‖v‖ := le_max_left _ _
      have hv2 : |v.2| ≤ ‖v‖ := le_max_right _ _
      exact max_le
        (le_trans (mul_le_mul_of_nonneg_right hd1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hv1 (by linarith)))
        (le_trans (mul_le_mul_of_nonneg_right hd2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hv2 (by linarith)))
    have herr := M.normalMat_err_bd θ v
    calc ‖M.normalMat θ v‖
        = ‖(M.d₁ * v.1, M.d₂ * v.2) + (M.normalMat θ v - (M.d₁ * v.1, M.d₂ * v.2))‖ := by abel_nf
      _ ≤ ‖(M.d₁ * v.1, M.d₂ * v.2)‖ + ‖M.normalMat θ v - (M.d₁ * v.1, M.d₂ * v.2)‖ :=
          norm_add_le _ _
      _ ≤ (1 - M.ν) * ‖v‖ + 2 * M.b * ‖v‖ := add_le_add hdiag herr
      _ ≤ (1 - M.ν / 2) * ‖v‖ := by nlinarith [norm_nonneg v]
  · -- Case `stableDim = 0` (both normal directions expand)
    intro hsd θ v
    have hs1 : M.isStable₁ = false := by
      unfold BoxMap.stableDim at hsd
      cases h1 : M.isStable₁ <;> cases h2 : M.isStable₂ <;> simp [h1, h2] at hsd ⊢
    have hs2 : M.isStable₂ = false := by
      unfold BoxMap.stableDim at hsd
      cases h1 : M.isStable₁ <;> cases h2 : M.isStable₂ <;> simp [h1, h2] at hsd ⊢
    have hd1 : M.d₁⁻¹ ≤ 1 - M.ν := by simpa [hs1] using M.hstab₁
    have hd2 : M.d₂⁻¹ ≤ 1 - M.ν := by simpa [hs2] using M.hstab₂
    have h1d1 : 1 ≤ (1 - M.ν) * M.d₁ := by
      have := mul_le_mul_of_nonneg_right hd1 M.d₁_pos.le
      rwa [inv_mul_cancel₀ M.d₁_pos.ne'] at this
    have h1d2 : 1 ≤ (1 - M.ν) * M.d₂ := by
      have := mul_le_mul_of_nonneg_right hd2 M.d₂_pos.le
      rwa [inv_mul_cancel₀ M.d₂_pos.ne'] at this
    have hdiag : (1 + M.ν) * ‖v‖ ≤ ‖(M.d₁ * v.1, M.d₂ * v.2)‖ := by
      have hd1_ge : 1 + M.ν ≤ M.d₁ := by nlinarith
      have hd2_ge : 1 + M.ν ≤ M.d₂ := by nlinarith
      have hv_norm : ‖v‖ = max |v.1| |v.2| := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have hmv : ‖(M.d₁ * v.1, M.d₂ * v.2)‖ = max (M.d₁ * |v.1|) (M.d₂ * |v.2|) := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos M.d₁_pos, abs_of_pos M.d₂_pos]
      rw [hv_norm, hmv]
      rcases max_cases |v.1| |v.2| with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]
        exact le_trans (mul_le_mul_of_nonneg_right hd1_ge (abs_nonneg _)) (le_max_left _ _)
      · rw [hm]
        exact le_trans (mul_le_mul_of_nonneg_right hd2_ge (abs_nonneg _)) (le_max_right _ _)
    have herr := M.normalMat_err_bd θ v
    have htri : ‖(M.d₁ * v.1, M.d₂ * v.2)‖ ≤
        ‖M.normalMat θ v‖ + ‖M.normalMat θ v - (M.d₁ * v.1, M.d₂ * v.2)‖ := by
      have h1 := norm_sub_le (M.normalMat θ v) (M.normalMat θ v - (M.d₁ * v.1, M.d₂ * v.2))
      have heq : M.normalMat θ v - (M.normalMat θ v - (M.d₁ * v.1, M.d₂ * v.2)) =
          (M.d₁ * v.1, M.d₂ * v.2) := by abel
      rwa [heq] at h1
    nlinarith [norm_nonneg v]
  · -- Case `stableDim = 1` (mixed: one contracting, one expanding)
    intro hsd
    have hA_cont := M.normalMat_continuous
    have hA_per := M.normalMat_per
    let a11 : ℝ → ℝ := fun θ => (M.normalMat θ (1, 0)).1
    let a12 : ℝ → ℝ := fun θ => (M.normalMat θ (0, 1)).1
    let a21 : ℝ → ℝ := fun θ => (M.normalMat θ (1, 0)).2
    let a22 : ℝ → ℝ := fun θ => (M.normalMat θ (0, 1)).2
    have hdecomp : ∀ θ (v : Normal), M.normalMat θ v =
        (a11 θ * v.1 + a12 θ * v.2, a21 θ * v.1 + a22 θ * v.2) := by
      intro θ v
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
      ext <;> simp [a11, a12, a21, a22] <;> ring
    have ha11_bd : ∀ θ, |a11 θ - M.d₁| ≤ 2 * M.b := fun θ => by
      have he := M.normalMat_err_bd θ (1, 0)
      have hn : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hn, mul_one] at he
      exact le_trans (le_max_left _ _) (by simpa [a11, Prod.norm_def, Real.norm_eq_abs] using he)
    have ha21_bd : ∀ θ, |a21 θ| ≤ 2 * M.b := fun θ => by
      have he := M.normalMat_err_bd θ (1, 0)
      have hn : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hn, mul_one] at he
      exact le_trans (le_max_right _ _) (by simpa [a21, Prod.norm_def, Real.norm_eq_abs] using he)
    have ha12_bd : ∀ θ, |a12 θ| ≤ 2 * M.b := fun θ => by
      have he := M.normalMat_err_bd θ (0, 1)
      have hn : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hn, mul_one] at he
      exact le_trans (le_max_left _ _) (by simpa [a12, Prod.norm_def, Real.norm_eq_abs] using he)
    have ha22_bd : ∀ θ, |a22 θ - M.d₂| ≤ 2 * M.b := fun θ => by
      have he := M.normalMat_err_bd θ (0, 1)
      have hn : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [hn, mul_one] at he
      exact le_trans (le_max_right _ _) (by simpa [a22, Prod.norm_def, Real.norm_eq_abs] using he)
    have hh := M.fixedGraph_mem
    have hΘ_cont : Continuous (M.theta M.fixedGraph) := M.theta_fixedGraph_contDiff.1.continuous
    have hΨ_cont : Continuous (M.thetaInv M.fixedGraph hh) :=
      (LipschitzWith.of_dist_le_mul (K := ⟨1 + 2 * M.b, by linarith [M.hb_nonneg]⟩)
        fun s₁ s₂ => by
          show |M.thetaInv M.fixedGraph hh s₁ - M.thetaInv M.fixedGraph hh s₂| ≤
            (1 + 2 * M.b) * |s₁ - s₂|
          exact M.thetaInv_lip M.fixedGraph hh s₁ s₂).continuous
    have hc11 : Continuous a11 := continuous_fst.comp (hA_cont.clm_apply continuous_const)
    have hc12 : Continuous a12 := continuous_fst.comp (hA_cont.clm_apply continuous_const)
    have hc21 : Continuous a21 := continuous_snd.comp (hA_cont.clm_apply continuous_const)
    have hc22 : Continuous a22 := continuous_snd.comp (hA_cont.clm_apply continuous_const)
    have hp11 : ∀ θ, a11 (θ + 2 * Real.pi) = a11 θ := fun θ => by simp [a11, hA_per]
    have hp12 : ∀ θ, a12 (θ + 2 * Real.pi) = a12 θ := fun θ => by simp [a12, hA_per]
    have hp21 : ∀ θ, a21 (θ + 2 * Real.pi) = a21 θ := fun θ => by simp [a21, hA_per]
    have hp22 : ∀ θ, a22 (θ + 2 * Real.pi) = a22 θ := fun θ => by simp [a22, hA_per]
    have hcases : (M.isStable₁ = true ∧ M.isStable₂ = false) ∨
        (M.isStable₁ = false ∧ M.isStable₂ = true) := by
      unfold BoxMap.stableDim at hsd
      cases h1 : M.isStable₁ <;> cases h2 : M.isStable₂ <;> simp [h1, h2] at hsd ⊢
    rcases hcases with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
    · have hd1 : M.d₁ ≤ 1 - M.ν := by simpa [hs1] using M.hstab₁
      have hd2 : M.d₂⁻¹ ≤ 1 - M.ν := by simpa [hs2] using M.hstab₂
      obtain ⟨σs, σu, hcs, hcu, hps, hpu, hbs, hbu, hms, hmu⟩ :=
        mixed_invariant_lines hν hν2 M.hb_nonneg hb M.hd₁_lo hd1 M.hd₂_lo M.hd₂_hi hd2
          hΘ_cont hΨ_cont (M.theta_add_two_pi hh.1) (M.thetaInv_add_two_pi M.fixedGraph hh)
          (M.theta_thetaInv M.fixedGraph hh) (M.thetaInv_theta M.fixedGraph hh)
          hc11 hc12 hc21 hc22 hp11 hp12 hp21 hp22
          (fun θ => by
            have := abs_le.mp (ha11_bd θ); rw [abs_le]
            exact ⟨by linarith [M.hd₁_lo], by linarith⟩)
          ha12_bd ha21_bd
          (fun θ => by have := abs_le.mp (ha22_bd θ); exact ⟨by linarith, by linarith⟩)
      refine ⟨fun θ => (1, σs θ), fun θ => (σu θ, 1),
        continuous_const.prodMk hcs, hcu.prodMk continuous_const,
        fun θ => Prod.ext rfl (hps θ), fun θ => Prod.ext (hpu θ) rfl,
        fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
      · have hs' := hbs θ; have hu' := hbu θ
        have hprod : |σs θ * σu θ| ≤ 1 / 4 := by
          rw [abs_mul]; nlinarith [abs_nonneg (σs θ), abs_nonneg (σu θ)]
        have : 3 / 4 ≤ 1 - σs θ * σu θ := by linarith [(abs_le.mp hprod).2]
        exact le_trans this (by simpa using le_abs_self (1 - σs θ * σu θ))
      · obtain ⟨μ, hμ, h1, h2⟩ := hms θ
        exact ⟨μ, hμ, by rw [hdecomp]; ext <;> simp [h1, h2]⟩
      · obtain ⟨μ, hμ, h1, h2⟩ := hmu θ
        exact ⟨μ, hμ, by rw [hdecomp]; ext <;> simp [h1, h2]⟩
    · have hd1 : M.d₁⁻¹ ≤ 1 - M.ν := by simpa [hs1] using M.hstab₁
      have hd2 : M.d₂ ≤ 1 - M.ν := by simpa [hs2] using M.hstab₂
      obtain ⟨σs, σu, hcs, hcu, hps, hpu, hbs, hbu, hms, hmu⟩ :=
        mixed_invariant_lines hν hν2 M.hb_nonneg hb M.hd₂_lo hd2 M.hd₁_lo M.hd₁_hi hd1
          hΘ_cont hΨ_cont (M.theta_add_two_pi hh.1) (M.thetaInv_add_two_pi M.fixedGraph hh)
          (M.theta_thetaInv M.fixedGraph hh) (M.thetaInv_theta M.fixedGraph hh)
          hc22 hc21 hc12 hc11 hp22 hp21 hp12 hp11
          (fun θ => by
            have := abs_le.mp (ha22_bd θ); rw [abs_le]
            exact ⟨by linarith [M.hd₂_lo], by linarith⟩)
          ha21_bd ha12_bd
          (fun θ => by have := abs_le.mp (ha11_bd θ); exact ⟨by linarith, by linarith⟩)
      refine ⟨fun θ => (σs θ, 1), fun θ => (1, σu θ),
        hcs.prodMk continuous_const, continuous_const.prodMk hcu,
        fun θ => Prod.ext (hps θ) rfl, fun θ => Prod.ext rfl (hpu θ),
        fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
      · have hs' := hbs θ; have hu' := hbu θ
        have hprod : |σs θ * σu θ| ≤ 1 / 4 := by
          rw [abs_mul]; nlinarith [abs_nonneg (σs θ), abs_nonneg (σu θ)]
        have : 3 / 4 ≤ 1 - σs θ * σu θ := by linarith [(abs_le.mp hprod).2]
        have heq : |(σs θ, (1 : ℝ)).1 * ((1 : ℝ), σu θ).2 - (σs θ, (1 : ℝ)).2 * ((1 : ℝ), σu θ).1| =
            |1 - σs θ * σu θ| := by simp [abs_sub_comm]
        rw [heq]; exact le_trans this (le_abs_self _)
      · obtain ⟨μ, hμ, h1, h2⟩ := hms θ
        exact ⟨μ, hμ, by rw [hdecomp]; ext <;> simp <;> linarith⟩
      · obtain ⟨μ, hμ, h1, h2⟩ := hmu θ
        exact ⟨μ, hμ, by rw [hdecomp]; ext <;> simp <;> linarith⟩

/-! ### Section 8: Main theorem (Lemma 6.1) -/

/-- **Lemma 6.1** (`lem:graph` in `paper/circles.tex`). -/
theorem BoxMap.invariantGraph (M : BoxMap) :
    ∃ h : ℝ →ᵇ Normal,
      h ∈ PerLip ∧
      ContDiff ℝ 2 (h : ℝ → Normal) ∧
      (∀ θ, ‖deriv (h : ℝ → Normal) θ‖ ≤ 1) ∧
      (∀ θ, ‖deriv (deriv (h : ℝ → Normal)) θ‖ ≤ 1) ∧
      (∀ θ, M.step (θ, h θ) = (M.theta h θ, h (M.theta h θ))) ∧
      ContDiff ℝ 2 (M.theta h) ∧
      (∀ θ, 1 - M.b ≤ deriv (M.theta h) θ) ∧
      (∀ θ, M.theta h (θ + 2 * Real.pi) = M.theta h θ + 2 * Real.pi) ∧
      (∀ p : ℤ → ℝ × Normal,
        (∀ n : ℤ, p (n + 1) = M.step (p n)) →
        (∀ n : ℤ, ‖(p n).2‖ ≤ 1) →
        ∀ n : ℤ, (p n).2 = h (p n).1) ∧
      M.NormalHyperbolicity :=
  ⟨M.fixedGraph,
   M.fixedGraph_mem,
   M.fixedGraph_contDiff.1,
   M.fixedGraph_contDiff.2.1,
   M.fixedGraph_contDiff.2.2,
   M.fixedGraph_invariant,
   M.theta_fixedGraph_contDiff.1,
   M.theta_fixedGraph_contDiff.2,
   M.theta_add_two_pi M.fixedGraph_mem.1,
   fun _ horbit hbox => M.box_orbit_unique horbit hbox,
   M.normal_hyperbolicity⟩

end ToralFSN

