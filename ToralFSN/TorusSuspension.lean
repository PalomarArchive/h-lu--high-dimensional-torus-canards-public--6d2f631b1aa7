module

public import ToralFSN.WedgeCircles
public import ToralFSN.Tube
public import ToralFSN.RealCase
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Suspension of bifurcating invariant circles to two-tori (§6.3, eq. (2.14))

Suspends the `C²` invariant circles of `WedgeCircleData` along the 4D flow to
embedded `C²` invariant two-tori throughout wedge (2.14), proves that their
sections shrink to `u_*`, transfers normal hyperbolicity to the 4D variational
flow, and lifts periodic and Denjoy-dense orbits to the tori.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real
open scoped ContDiff BoundedContinuousFunction

namespace ToralFSN

/-! ### Section 1: Core geometric definitions -/

/-- A doubly `2π`-periodic `Cᵏ` immersion `ℝ × ℝ → State` injective modulo `(2π ℤ)²`. -/
structure EmbeddedTorusParam (k : ℕ∞ω) (F : ℝ × ℝ → State) : Prop where
  contDiff : ContDiff ℝ k F
  per₁ : ∀ θ s, F (θ + 2 * Real.pi, s) = F (θ, s)
  per₂ : ∀ θ s, F (θ, s + 2 * Real.pi) = F (θ, s)
  injMod : ∀ p₁ p₂ : ℝ × ℝ, F p₁ = F p₂ →
    ∃ m n : ℤ, p₁.1 - p₂.1 = (m : ℝ) * (2 * Real.pi) ∧ p₁.2 - p₂.2 = (n : ℝ) * (2 * Real.pi)
  immersion : ∀ p : ℝ × ℝ, Function.Injective (fderiv ℝ F p)

/-- A subset of `State` that is the image of an embedded `Cᵏ` two-torus. -/
def IsEmbeddedTorus (k : ℕ∞ω) (T : Set State) : Prop :=
  ∃ F : ℝ × ℝ → State, EmbeddedTorusParam k F ∧ range F = T

theorem EmbeddedTorusParam.of_le {k l : ℕ∞ω} {F : ℝ × ℝ → State}
    (hF : EmbeddedTorusParam k F) (hle : l ≤ k) : EmbeddedTorusParam l F :=
  ⟨hF.contDiff.of_le hle, hF.per₁, hF.per₂, hF.injMod, hF.immersion⟩

theorem IsEmbeddedTorus.of_le {k l : ℕ∞ω} {T : Set State}
    (hT : IsEmbeddedTorus k T) (hle : l ≤ k) : IsEmbeddedTorus l T :=
  let ⟨F, hF, hr⟩ := hT; ⟨F, hF.of_le hle, hr⟩

private theorem per_add_zsmul {α : Type*} {f : ℝ → α} {T : ℝ}
    (hp : ∀ x, f (x + T) = f x) (x : ℝ) (k : ℤ) : f (x + (k : ℝ) * T) = f x := by
  have hsub : ∀ y, f (y - T) = f y := fun y => by
    have := hp (y - T); rw [sub_add_cancel] at this; exact this.symm
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : x + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (x + ((n : ℤ) : ℝ) * T) + T := by push_cast; ring
    rw [h1, hp]; exact ih
  | pred n ih =>
    have h1 : x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T = (x + ((-(n : ℤ) : ℤ) : ℝ) * T) - T := by push_cast; ring
    rw [h1, hsub]; exact ih

theorem EmbeddedTorusParam.per_int {k : ℕ∞ω} {F : ℝ × ℝ → State}
    (hF : EmbeddedTorusParam k F) (θ s : ℝ) (m n : ℤ) :
    F (θ + (m : ℝ) * (2 * Real.pi), s + (n : ℝ) * (2 * Real.pi)) = F (θ, s) := by
  rw [per_add_zsmul (f := fun y => F (θ + (m : ℝ) * (2 * Real.pi), y))
        (fun y => hF.per₂ _ y) s n]
  exact per_add_zsmul (f := fun x => F (x, s)) (fun x => hF.per₁ x s) θ m

theorem EmbeddedTorusParam.isCompact_range {k : ℕ∞ω} {F : ℝ × ℝ → State}
    (hF : EmbeddedTorusParam k F) : IsCompact (range F) := by
  have h2pi := Real.two_pi_pos
  have heq : range F = F '' (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨θ, s⟩, rfl⟩
      let u := Int.fract (θ / (2 * Real.pi))
      let v := Int.fract (s / (2 * Real.pi))
      refine ⟨(u * (2 * Real.pi), v * (2 * Real.pi)),
        ⟨⟨mul_nonneg (Int.fract_nonneg _) h2pi.le,
          by nlinarith [Int.fract_lt_one (θ / (2 * Real.pi))]⟩,
         ⟨mul_nonneg (Int.fract_nonneg _) h2pi.le,
          by nlinarith [Int.fract_lt_one (s / (2 * Real.pi))]⟩⟩, ?_⟩
      have hθ : θ = u * (2 * Real.pi) + (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
        dsimp only [u]; rw [Int.fract]; field_simp [h2pi.ne']; ring
      have hs : s = v * (2 * Real.pi) + (⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
        dsimp only [v]; rw [Int.fract]; field_simp [h2pi.ne']; ring
      rw [hθ, hs, hF.per_int]
    · exact image_subset_range _ _
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image hF.contDiff.continuous

theorem EmbeddedTorusParam.nonempty_range {k : ℕ∞ω} {F : ℝ × ℝ → State}
    (_hF : EmbeddedTorusParam k F) : (range F).Nonempty := range_nonempty F

theorem IsEmbeddedTorus.isCompact {k : ℕ∞ω} {T : Set State}
    (hT : IsEmbeddedTorus k T) : IsCompact T :=
  let ⟨_, hF, hr⟩ := hT; hr ▸ hF.isCompact_range

theorem IsEmbeddedTorus.nonempty {k : ℕ∞ω} {T : Set State}
    (hT : IsEmbeddedTorus k T) : T.Nonempty :=
  let ⟨_, hF, hr⟩ := hT; hr ▸ hF.nonempty_range

/-- Parameter wedge (2.14): `0 < ε < ε₀`, `0 < |μ - μ_*(ε)| < c₀ ε`, `ρ L (μ - μ_*(ε)) < 0`. -/
def InWedge (crit : ℝ → ℝ) (cf : Coeff) (ε₀ c₀ : ℝ) (par : Params) : Prop :=
  0 < par.2 ∧ par.2 < ε₀ ∧
  0 < |par.1 - crit par.2| ∧ |par.1 - crit par.2| < c₀ * par.2 ∧
  cf.rho * cf.cubic * (par.1 - crit par.2) < 0

/-- Inverse of `scaledPar crit`: maps `(μ, ε)` to `(v, δ) = ((μ - μ_*(ε))/ε, √ε)`. -/
def unscalePar (crit : ℝ → ℝ) (par : Params) : CPar :=
  ((par.1 - crit par.2) / par.2, Real.sqrt par.2)

theorem scaledPar_unscalePar {crit : ℝ → ℝ} {par : Params} (hε : 0 < par.2) :
    scaledPar crit (unscalePar crit par).1 (unscalePar crit par).2 = par := by
  unfold scaledPar unscalePar
  ext
  · simp [Real.sq_sqrt hε.le, mul_div_cancel₀ _ hε.ne']
  · simp [Real.sq_sqrt hε.le]

theorem unscalePar_bounds {crit : ℝ → ℝ} {cf : Coeff} {ε₀ c₀ δ_s c_s : ℝ} {par : Params}
    (hw : InWedge crit cf ε₀ c₀ par) (hδ_s : 0 ≤ δ_s)
    (hε_le : ε₀ ≤ δ_s ^ 2) (hc_le : c₀ ≤ c_s) :
    let p := unscalePar crit par
    0 < p.2 ∧ p.2 ≤ δ_s ∧ 0 < |p.1| ∧ |p.1| ≤ c_s ∧ cf.rho * cf.cubic * p.1 < 0 := by
  obtain ⟨hεp, hεl, hvp, hvl, hsign⟩ := hw
  refine ⟨Real.sqrt_pos.mpr hεp, ?_, ?_, ?_, ?_⟩
  · exact (Real.sqrt_le_sqrt (hεl.le.trans hε_le)).trans_eq (Real.sqrt_sq hδ_s)
  · dsimp only [unscalePar]
    rw [abs_div, abs_of_pos hεp]
    exact div_pos hvp hεp
  · dsimp only [unscalePar]
    rw [abs_div, abs_of_pos hεp]
    exact ((div_le_iff₀ hεp).mpr (by linarith [hvl.le])).trans hc_le
  · dsimp only [unscalePar]
    rw [show cf.rho * cf.cubic * ((par.1 - crit par.2) / par.2) =
      (cf.rho * cf.cubic * (par.1 - crit par.2)) / par.2 by ring]
    exact div_neg_of_neg_of_pos hsign hεp

/-- Normal hyperbolicity of the suspended two-torus along the 4D variational return flow:
a continuous `2π`-periodic invariant splitting `ℝ⁴ = N(θ) ⊕ T(θ)` along the section trace
`chart.embed (par.1, γ θ)` into a 2D normal bundle `N` and the 2D torus tangent bundle `T`
(spanned by `∂_θ (chart.embed (par.1, γ θ))` and `sys.speed`), with two-sided tangent bounds
`(1 - ν / 4) ‖w‖ ≤ ‖B θ w‖ ≤ (1 + ν / 4) ‖w‖` strictly dominated by the normal contraction
`≤ 1 - ν / 2` (`stableDim` directions) and normal expansion `≥ 1 + ν / 2`
(`2 - stableDim` directions). -/
def TorusNormalHyperbolicity {sys : System} {cyc : Cycle sys} (chart : Chart)
    (ret : Return cyc chart) (par : Params) (γ : ℝ → Sect) (Θ : ℝ → ℝ) (stableDim : ℕ) : Prop :=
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

/-! ### Section 2: Variational ODE and linear-ODE uniqueness -/

private theorem linear_ode_unique_zero {a b t₀ : ℝ} {A : ℝ → State →L[ℝ] State} {v : ℝ → State}
    (hA : ContinuousOn A (Icc a b))
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (A t (v t)) t)
    (ht₀ : t₀ ∈ Icc a b) (hz : v t₀ = 0) :
    ∀ t ∈ Icc a b, v t = 0 := by
  have hcomp : IsCompact (Icc a b) := isCompact_Icc
  have hne : (Icc a b).Nonempty := ⟨t₀, ht₀⟩
  obtain ⟨tm, _, hmax⟩ := hcomp.exists_isMaxOn hne hA.norm
  let K : NNReal := ⟨max ‖A tm‖ 0, le_max_right _ _⟩
  have hLip : ∀ t ∈ Icc a b, LipschitzOnWith K (fun x : State => A t x) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul (K := K) fun x y => ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    calc ‖A t (x - y)‖ ≤ ‖A t‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖A tm‖ * ‖x - y‖ := mul_le_mul_of_nonneg_right (isMaxOn_iff.mp hmax t ht) (norm_nonneg _)
      _ ≤ (K : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hcont : ContinuousOn v (Icc a b) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  have hzero_d : ∀ (S : Set ℝ) (t : ℝ), HasDerivWithinAt (fun _ : ℝ => (0 : State)) (A t 0) S t :=
    fun S t => by simpa only [map_zero] using (hasDerivAt_const t (0 : State)).hasDerivWithinAt
  have hleft : EqOn v (fun _ => (0 : State)) (Icc a t₀) :=
    ODE_solution_unique_of_mem_Icc_left (fun t ht => hLip t ⟨ht.1.le, ht.2.trans ht₀.2⟩)
      (hcont.mono (Icc_subset_Icc_right ht₀.2))
      (fun t ht => (hv t ⟨ht.1.le, ht.2.trans ht₀.2⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _)
      continuousOn_const
      (fun t _ => hzero_d _ t)
      (fun _ _ => mem_univ _) hz
  have hright : EqOn v (fun _ => (0 : State)) (Icc t₀ b) :=
    ODE_solution_unique_of_mem_Icc_right (fun t ht => hLip t ⟨ht₀.1.trans ht.1, ht.2.le⟩)
      (hcont.mono (Icc_subset_Icc_left ht₀.1))
      (fun t ht => (hv t ⟨ht₀.1.trans ht.1, ht.2.le⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _)
      continuousOn_const
      (fun t _ => hzero_d _ t)
      (fun _ _ => mem_univ _) hz
  intro t ht
  rcases le_total t t₀ with hle | hge
  · exact hleft ⟨ht.1, hle⟩
  · exact hright ⟨hge, ht.2⟩

private theorem ret_path_variational_ode {sys : System} {cyc : Cycle sys} {chart : Chart}
    (ret : Return cyc chart) {pt : Input} (hseg : Segment cyc chart pt (ret.path pt))
    (hsmooth : ∀ t ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2),
      ContDiffAt ℝ ∞ (fun arg : Input × ℝ => ret.path arg.1 arg.2) (pt, t))
    (hstart : ∀ᶠ q in 𝓝 pt.2, ret.path (pt.1, q) 0 = chart.embed (pt.1.1, q))
    (hode : ∀ᶠ q in 𝓝 pt.2, ∀ t ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2),
      HasDerivAt (ret.path (pt.1, q)) (sys.speed (pt.1, ret.path (pt.1, q) t)) t)
    (w : Sect) :
    let V : ℝ → State := fun t => fderiv ℝ (fun q => ret.path (pt.1, q) t) pt.2 w
    V 0 = fderiv ℝ (fun q => chart.embed (pt.1.1, q)) pt.2 w ∧
    ∀ t ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2),
      HasDerivAt V (fderiv ℝ (fun st => sys.speed (pt.1, st)) (ret.path pt t) (V t)) t := by
  dsimp only
  have hwin_sub : Icc (-cyc.period / 4) (3 * cyc.period / 2) ⊆ cyc.window := by
    intro t ht; exact ⟨by linarith [cyc.positive, ht.1], by linarith [cyc.positive, ht.2]⟩
  refine ⟨?_, ?_⟩
  · rw [Filter.EventuallyEq.fderiv_eq hstart]
  intro t ht
  let g : Sect × ℝ → State := fun arg => ret.path (pt.1, arg.1) arg.2
  have hg_cd : ContDiffAt ℝ ∞ g (pt.2, t) :=
    (hsmooth t ht).comp (pt.2, t) ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
  have hsymm := (hg_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).isSymmSndFDerivAt
    (by simp [minSmoothness_of_isRCLikeNormedField]) ((0 : Sect), (1 : ℝ)) (w, (0 : ℝ))
  have hLHS : HasDerivAt (fun s => fderiv ℝ (fun q => ret.path (pt.1, q) s) pt.2 w)
      (fderiv ℝ (fderiv ℝ g) (pt.2, t) (0, 1) (w, 0)) t := by
    have hd_fg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (pt.2, t)) (pt.2, t) :=
      ((hg_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have hcurve : HasDerivAt (fun s : ℝ => (pt.2, s)) ((0 : Sect), (1 : ℝ)) t :=
      (hasDerivAt_const t pt.2).prodMk (hasDerivAt_id t)
    have hd_ev : HasDerivAt (fun s => fderiv ℝ g (pt.2, s) (w, 0))
        (fderiv ℝ (fderiv ℝ g) (pt.2, t) (0, 1) (w, 0)) t :=
      (ContinuousLinearMap.apply ℝ State (w, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
        (hd_fg.comp_hasDerivAt t hcurve)
    have heq_ev : (fun s => fderiv ℝ (fun q => ret.path (pt.1, q) s) pt.2 w) =ᶠ[𝓝 t]
        (fun s => fderiv ℝ g (pt.2, s) (w, 0)) := by
      have hopen : ∀ᶠ arg : Sect × ℝ in 𝓝 (pt.2, t), DifferentiableAt ℝ g arg :=
        ((hg_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
          fun arg harg => harg.differentiableAt (by simp)
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hopen] with s hs
      have hinl : HasFDerivAt (fun q : Sect => (q, s)) (ContinuousLinearMap.inl ℝ Sect ℝ) pt.2 :=
        (hasFDerivAt_id pt.2).prodMk (hasFDerivAt_const s pt.2)
      have hc : HasFDerivAt (fun q => g (q, s))
          ((fderiv ℝ g (pt.2, s)).comp (ContinuousLinearMap.inl ℝ Sect ℝ)) pt.2 :=
        HasFDerivAt.comp (g := g) (f := fun q : Sect => (q, s)) pt.2 hs.hasFDerivAt hinl
      rw [show (fun q => ret.path (pt.1, q) s) = fun q => g (q, s) from rfl, hc.fderiv]; rfl
    exact hd_ev.congr_of_eventuallyEq heq_ev
  have hRHS_eq : fderiv ℝ (fderiv ℝ g) (pt.2, t) (w, 0) (0, 1) =
      fderiv ℝ (fun st => sys.speed (pt.1, st)) (ret.path pt t)
        (fderiv ℝ (fun q => ret.path (pt.1, q) t) pt.2 w) := by
    have hd_fg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (pt.2, t)) (pt.2, t) :=
      ((hg_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have hq_curve : HasFDerivAt (fun q : Sect => (q, t)) (ContinuousLinearMap.inl ℝ Sect ℝ) pt.2 :=
      (hasFDerivAt_id pt.2).prodMk (hasFDerivAt_const t pt.2)
    have hL : HasFDerivAt (fun q : Sect => fderiv ℝ g (q, t) (0, 1))
        ((ContinuousLinearMap.apply ℝ State ((0 : Sect), (1 : ℝ))).comp
          ((fderiv ℝ (fderiv ℝ g) (pt.2, t)).comp (ContinuousLinearMap.inl ℝ Sect ℝ))) pt.2 :=
      (ContinuousLinearMap.apply ℝ State ((0 : Sect), (1 : ℝ))).hasFDerivAt.comp pt.2
        (hd_fg.comp pt.2 hq_curve)
    have hsp_cd : ContDiffAt ℝ ∞ (fun st => sys.speed (pt.1, st)) (ret.path pt t) :=
      sys.regular (hseg.inside t (hwin_sub ht)).1
    have hp_cd : DifferentiableAt ℝ (fun q => ret.path (pt.1, q) t) pt.2 :=
      ((hg_cd.comp pt.2 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp))
    have hR : HasFDerivAt (fun q : Sect => sys.speed (pt.1, ret.path (pt.1, q) t))
        ((fderiv ℝ (fun st => sys.speed (pt.1, st)) (ret.path pt t)).comp
          (fderiv ℝ (fun q => ret.path (pt.1, q) t) pt.2)) pt.2 :=
      HasFDerivAt.comp (g := fun st => sys.speed (pt.1, st)) (f := fun q => ret.path (pt.1, q) t)
        pt.2 (hsp_cd.differentiableAt (by simp)).hasFDerivAt hp_cd.hasFDerivAt
    have hfg_eq : (fun q : Sect => fderiv ℝ g (q, t) (0, 1)) =ᶠ[𝓝 pt.2]
        (fun q : Sect => sys.speed (pt.1, ret.path (pt.1, q) t)) := by
      have hg_diff : ∀ᶠ arg : Sect × ℝ in 𝓝 (pt.2, t), DifferentiableAt ℝ g arg :=
        ((hg_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
          fun arg harg => harg.differentiableAt (by simp)
      filter_upwards [hode,
        (continuous_id.prodMk continuous_const).continuousAt.eventually hg_diff] with q hq hdq
      have h1 : HasDerivAt (fun s : ℝ => g (q, s)) (fderiv ℝ g (q, t) (0, 1)) t :=
        hdq.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t q).prodMk (hasDerivAt_id t))
      exact h1.unique (hq t ht)
    have huniq := DFunLike.congr_fun ((hL.congr_of_eventuallyEq hfg_eq.symm).unique hR) w
    simpa using huniq
  rw [hsymm, hRHS_eq] at hLHS
  exact hLHS

private theorem ret_path_tangent_linIndep {sys : System} {cyc : Cycle sys} {chart : Chart}
    (ret : Return cyc chart) {pt : Input} (hseg : Segment cyc chart pt (ret.path pt))
    (hsmooth : ∀ t ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2),
      ContDiffAt ℝ ∞ (fun arg : Input × ℝ => ret.path arg.1 arg.2) (pt, t))
    (hstart : ∀ᶠ q in 𝓝 pt.2, ret.path (pt.1, q) 0 = chart.embed (pt.1.1, q))
    (hode : ∀ᶠ q in 𝓝 pt.2, ∀ t ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2),
      HasDerivAt (ret.path (pt.1, q)) (sys.speed (pt.1, ret.path (pt.1, q) t)) t)
    (hcut_cd : ContDiffAt ℝ ∞ chart.cut (ret.path pt 0))
    (hread_cd : ContDiffAt ℝ ∞ (fun st => chart.read (pt.1.1, st)) (ret.path pt 0))
    (hemb_cd : ContDiffAt ℝ ∞ (fun q => chart.embed (pt.1.1, q)) pt.2)
    (honCut : ∀ᶠ q in 𝓝 pt.2, chart.cut (chart.embed (pt.1.1, q)) = 0)
    (hleft : ∀ᶠ q in 𝓝 pt.2, chart.read (pt.1.1, chart.embed (pt.1.1, q)) = q)
    (htrans : fderiv ℝ chart.cut (ret.path pt 0) (sys.speed (pt.1, ret.path pt 0)) ≠ 0)
    {w : Sect} (hw : w ≠ 0) {t : ℝ} (ht : t ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2))
    {c₁ c₂ : ℝ}
    (hzero : c₁ • fderiv ℝ (fun q => ret.path (pt.1, q) t) pt.2 w +
      c₂ • sys.speed (pt.1, ret.path pt t) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hwin_sub : Icc (-cyc.period / 4) (3 * cyc.period / 2) ⊆ cyc.window := by
    intro s hs; exact ⟨by linarith [cyc.positive, hs.1], by linarith [cyc.positive, hs.2]⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2) :=
    ⟨by linarith [cyc.positive], by linarith [cyc.positive]⟩
  have ⟨hV0, hVode⟩ := ret_path_variational_ode ret hseg hsmooth hstart hode w
  let A : ℝ → State →L[ℝ] State := fun s => fderiv ℝ (fun st => sys.speed (pt.1, st)) (ret.path pt s)
  let V : ℝ → State := fun s => fderiv ℝ (fun q => ret.path (pt.1, q) s) pt.2 w
  let U : ℝ → State := fun s => c₁ • V s + c₂ • sys.speed (pt.1, ret.path pt s)
  have hA_cont : ContinuousOn A (Icc (-cyc.period / 4) (3 * cyc.period / 2)) := by
    intro s hs
    have hsp_s : ContDiffAt ℝ ∞ (fun st => sys.speed (pt.1, st)) (ret.path pt s) :=
      sys.regular (hseg.inside s (hwin_sub hs)).1
    have hp_s : ContinuousAt (ret.path pt) s := (hseg.moves s (hwin_sub hs)).continuousAt
    exact ((hsp_s.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt.comp_of_eq hp_s rfl).continuousWithinAt
  have hSode : ∀ s ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2),
      HasDerivAt (fun r => sys.speed (pt.1, ret.path pt r))
        (A s (sys.speed (pt.1, ret.path pt s))) s := by
    intro s hs
    have hsp_s : ContDiffAt ℝ ∞ (fun st => sys.speed (pt.1, st)) (ret.path pt s) :=
      sys.regular (hseg.inside s (hwin_sub hs)).1
    exact (hsp_s.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (hseg.moves s (hwin_sub hs))
  have hUode : ∀ s ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2),
      HasDerivAt U (A s (U s)) s := by
    intro s hs
    have h1 := ((hVode s hs).const_smul c₁).add ((hSode s hs).const_smul c₂)
    exact h1.congr_deriv (by
      change c₁ • A s (V s) + c₂ • A s (sys.speed (pt.1, ret.path pt s)) =
        A s (c₁ • V s + c₂ • sys.speed (pt.1, ret.path pt s))
      rw [map_add, map_smul, map_smul])
  have hU0 : U 0 = 0 := linear_ode_unique_zero hA_cont hUode ht hzero 0 h0_mem
  have hV0' : V 0 = fderiv ℝ (fun q => chart.embed (pt.1.1, q)) pt.2 w := hV0
  have hp0 : ret.path pt 0 = chart.embed (pt.1.1, pt.2) := hseg.start
  have hcut_comp : fderiv ℝ chart.cut (ret.path pt 0) (V 0) = 0 := by
    have hcd0 : HasFDerivAt chart.cut (fderiv ℝ chart.cut (ret.path pt 0)) (chart.embed (pt.1.1, pt.2)) := by
      rw [← hp0]; exact (hcut_cd.differentiableAt (by simp)).hasFDerivAt
    have hc := HasFDerivAt.comp (g := chart.cut) (f := fun q => chart.embed (pt.1.1, q))
      pt.2 hcd0 (hemb_cd.differentiableAt (by simp)).hasFDerivAt
    have hz : HasFDerivAt (fun q => chart.cut (chart.embed (pt.1.1, q))) (0 : Sect →L[ℝ] ℝ) pt.2 :=
      (hasFDerivAt_const (0 : ℝ) pt.2).congr_of_eventuallyEq honCut
    rw [hV0']; exact DFunLike.congr_fun (hc.unique hz) w
  have hc₂ : c₂ = 0 := by
    have h := congrArg (fderiv ℝ chart.cut (ret.path pt 0)) hU0
    change fderiv ℝ chart.cut (ret.path pt 0) (c₁ • V 0 + c₂ • sys.speed (pt.1, ret.path pt 0)) =
      fderiv ℝ chart.cut (ret.path pt 0) 0 at h
    rw [map_add, map_smul, map_smul, map_zero, hcut_comp, smul_zero, zero_add, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right htrans
  have hc₁ : c₁ = 0 := by
    have h1 : c₁ • V 0 = 0 := by simpa [U, hc₂] using hU0
    have hread_comp : fderiv ℝ (fun st => chart.read (pt.1.1, st)) (ret.path pt 0) (V 0) = w := by
      have hrd0 : HasFDerivAt (fun st => chart.read (pt.1.1, st))
          (fderiv ℝ (fun st => chart.read (pt.1.1, st)) (ret.path pt 0)) (chart.embed (pt.1.1, pt.2)) := by
        rw [← hp0]; exact (hread_cd.differentiableAt (by simp)).hasFDerivAt
      have hc := HasFDerivAt.comp (g := fun st => chart.read (pt.1.1, st))
        (f := fun q => chart.embed (pt.1.1, q)) pt.2 hrd0 (hemb_cd.differentiableAt (by simp)).hasFDerivAt
      have hid : HasFDerivAt (fun q => chart.read (pt.1.1, chart.embed (pt.1.1, q)))
          (ContinuousLinearMap.id ℝ Sect) pt.2 :=
        (hasFDerivAt_id pt.2).congr_of_eventuallyEq hleft
      rw [hV0']; exact DFunLike.congr_fun (hc.unique hid) w
    have h2 := congrArg (fderiv ℝ (fun st => chart.read (pt.1.1, st)) (ret.path pt 0)) h1
    rw [map_smul, hread_comp, map_zero] at h2
    exact (smul_eq_zero.mp h2).resolve_right hw
  exact ⟨hc₁, hc₂⟩

/-! ### Section 3: Uniform local return-map neighborhood and semigroup identity -/

private lemma monotone_deriv_nonneg {f : ℝ → ℝ} (hm : Monotone f) (x : ℝ) : 0 ≤ deriv f x := by
  by_cases hd : DifferentiableAt ℝ f x
  · have ht := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
    have hge : ∀ᶠ y in 𝓝[>] x, 0 ≤ slope f x y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hm hy.le)) (sub_pos.mpr hy).le
    exact ge_of_tendsto (ht.mono_left (nhdsWithin_mono x (fun _ h => ne_of_gt h))) hge
  · simp [deriv_zero_of_not_differentiableAt hd]

private lemma deriv_pos_strictMono {f : ℝ → ℝ}
    (hp : ∀ x, 0 < deriv f x) : StrictMono f :=
  strictMono_of_deriv_pos (fun x => hp x)

private lemma smooth_bijective_of_deriv_ge {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hd : Differentiable ℝ f) (hge : ∀ x, c ≤ deriv f x) : Function.Bijective f := by
  refine ⟨(deriv_pos_strictMono fun x => lt_of_lt_of_le hc (hge x)).injective, fun y => ?_⟩
  have hlo : f (min 0 ((y - f 0) / c)) ≤ y := by
    by_cases h : 0 ≤ (y - f 0) / c
    · rw [min_eq_left h]
      have : f 0 ≤ y := by have := (le_div_iff₀ hc).mp h; linarith
      exact this
    · push Not at h
      rw [min_eq_right h.le]
      have hmv := exists_deriv_eq_slope f h (hd.continuous.continuousOn) (hd.differentiableOn)
      obtain ⟨ξ, _, hξ⟩ := hmv
      have h1 : c ≤ (f 0 - f ((y - f 0) / c)) / (0 - (y - f 0) / c) := hξ ▸ hge ξ
      have hpos : 0 < 0 - (y - f 0) / c := by linarith
      have h2 := (le_div_iff₀ hpos).mp h1
      have h3 : c * (-(y - f 0) / c) = -(y - f 0) := by field_simp [hc.ne']
      linarith [show c * (0 - (y - f 0) / c) = c * (-(y - f 0) / c) by ring]
  have hhi : y ≤ f (max 0 ((y - f 0) / c)) := by
    by_cases h : (y - f 0) / c ≤ 0
    · rw [max_eq_left h]
      have : y ≤ f 0 := by have := (div_le_iff₀ hc).mp h; linarith
      exact this
    · push Not at h
      rw [max_eq_right h.le]
      have hmv := exists_deriv_eq_slope f h (hd.continuous.continuousOn) (hd.differentiableOn)
      obtain ⟨ξ, _, hξ⟩ := hmv
      have h1 : c ≤ (f ((y - f 0) / c) - f 0) / ((y - f 0) / c - 0) := hξ ▸ hge ξ
      have hpos : 0 < (y - f 0) / c - 0 := by linarith
      have h2 := (le_div_iff₀ hpos).mp h1
      have h3 : c * ((y - f 0) / c) = y - f 0 := by field_simp [hc.ne']
      linarith [show c * ((y - f 0) / c - 0) = c * ((y - f 0) / c) by ring]
  have hle : min 0 ((y - f 0) / c) ≤ max 0 ((y - f 0) / c) := le_trans (min_le_left _ _) (le_max_left _ _)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hd.continuous.continuousOn ⟨hlo, hhi⟩
  exact ⟨x, hx⟩

private structure LocalSuspEnv {sys : System} {cyc : Cycle sys} {chart : Chart}
    (ret : Return cyc chart) where
  region : Set State
  rad : ℝ
  r_env : ℝ
  r_par : ℝ
  htube : Tube cyc region
  hrad : 0 < rad
  hr_env : 0 < r_env
  hr_par : 0 < r_par
  hr_env_le_rad : r_env ≤ rad
  hseg : ∀ pt : Input, ‖pt‖ ≤ r_env → Segment cyc chart pt (ret.path pt)
  hfirst : ∀ pt : Input, ‖pt‖ ≤ r_env →
    FirstHit (ret.path pt) chart.cut (cyc.ref 0) ret.radius (ret.duration pt)
  hland : ∀ pt : Input, ‖pt‖ ≤ r_env →
    ret.path pt (ret.duration pt) = chart.exit pt.1 pt.2 ret.K
  hdur_bd : ∀ pt : Input, ‖pt‖ ≤ r_env →
    3 * cyc.period / 4 < ret.duration pt ∧ ret.duration pt < 5 * cyc.period / 4
  hsup_in : ∀ pt : Input, ‖pt‖ ≤ r_env → ret.support pt ⊆ region
  hpath_cd : ∀ pt : Input, ‖pt‖ ≤ r_env → ∀ t ∈ Icc (-cyc.period / 2) (7 * cyc.period / 4),
    ContDiffAt ℝ ∞ (fun arg : Input × ℝ => ret.path arg.1 arg.2) (pt, t)
  hdur_cd : ∀ pt : Input, ‖pt‖ ≤ r_env → ContDiffAt ℝ ∞ ret.duration pt
  hemb_cd : ∀ pt : Input, ‖pt‖ ≤ r_env → ContDiffAt ℝ ∞ (fun q => chart.embed (pt.1.1, q)) pt.2
  hcut_cd : ∀ pt : Input, ‖pt‖ ≤ r_env → ContDiffAt ℝ ∞ chart.cut (chart.embed (pt.1.1, pt.2))
  hread_cd : ∀ pt : Input, ‖pt‖ ≤ r_env →
    ContDiffAt ℝ ∞ (fun st => chart.read (pt.1.1, st)) (chart.embed (pt.1.1, pt.2))
  honCut_ev : ∀ pt : Input, ‖pt‖ ≤ r_env → ∀ᶠ q in 𝓝 pt.2, chart.cut (chart.embed (pt.1.1, q)) = 0
  hleft_ev : ∀ pt : Input, ‖pt‖ ≤ r_env →
    ∀ᶠ q in 𝓝 pt.2, chart.read (pt.1.1, chart.embed (pt.1.1, q)) = q
  htrans : ∀ pt : Input, ‖pt‖ ≤ r_env →
    fderiv ℝ chart.cut (chart.embed (pt.1.1, pt.2))
      (sys.speed (pt.1, chart.embed (pt.1.1, pt.2))) ≠ 0
  hpar_sec : ∀ par : Params, ‖par‖ ≤ r_par → ∀ q : Sect, ‖q‖ ≤ rad →
    chart.cut (chart.embed (par.1, q)) = 0 ∧
    chart.read (par.1, chart.embed (par.1, q)) = q ∧
    dist (chart.embed (par.1, q)) (cyc.ref 0) < ret.radius
  hstep_cd : ∀ pt : Input, ‖pt‖ ≤ r_env → ContDiffAt ℝ ∞ (step ret.K pt.1) pt.2
  hpar_trace : ∀ par : Params, ‖par‖ ≤ r_par →
    ∀ points ⊆ region, IsCompact points → points.Nonempty → Invariant sys par points →
      let hits := traceSet chart par rad points
      IsCompact hits ∧ hits.Nonempty ∧ step ret.K par '' hits = hits ∧
      Covers (sys := sys) chart par rad points

private theorem build_localSuspEnv {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart) :
    Nonempty (LocalSuspEnv ret) := by
  have sc := ret.coordinates
  have hdist0 : ∀ᶠ arg : ℝ × Sect in 𝓝 0, dist (chart.embed arg) (cyc.ref 0) < ret.radius := by
    have ht : Tendsto chart.embed (𝓝 0) (𝓝 (cyc.ref 0)) := by
      simpa only [sc.through] using sc.embed.atBase.continuousAt.tendsto
    exact ht.eventually (Metric.ball_mem_nhds _ ret.positive)
  obtain ⟨outer, houter, houter_ev⟩ := uniformBall (base := (0 : ℝ)) (V := Sect)
    (sc.onCut.and (sc.left.and hdist0))
  obtain ⟨region, rad, htube, hrad, hlt, htrace⟩ := ret.traceTube (hyp.matching ret).jet houter
  have hpar_sec_ev : ∀ᶠ par : Params in 𝓝 0, ∀ q : Sect, ‖q‖ ≤ rad →
      chart.cut (chart.embed (par.1, q)) = 0 ∧
      chart.read (par.1, chart.embed (par.1, q)) = q ∧
      dist (chart.embed (par.1, q)) (cyc.ref 0) < ret.radius := by
    filter_upwards [(continuous_fst.tendsto (0 : Params)).eventually houter_ev] with par hp q hq
    exact hp q (hq.trans hlt.le)
  have hwin_sub : Icc (-cyc.period / 2) (7 * cyc.period / 4) ⊆ cyc.window := by
    intro t ht; exact ⟨by linarith [cyc.positive, ht.1], by linarith [cyc.positive, ht.2]⟩
  have hpath_ev : ∀ᶠ pt : Input in 𝓝 0, ∀ t ∈ Icc (-cyc.period / 2) (7 * cyc.period / 4),
      ContDiffAt ℝ ∞ (fun arg : Input × ℝ => ret.path arg.1 arg.2) (pt, t) :=
    compactUniform isCompact_Icc fun t ht => ret.smoothPath t (hwin_sub ht)
  have hdur_bd_ev : ∀ᶠ pt : Input in 𝓝 0,
      3 * cyc.period / 4 < ret.duration pt ∧ ret.duration pt < 5 * cyc.period / 4 :=
    ret.nearTime.eventually (isOpen_Ioo.eventually_mem
      ⟨by linarith [cyc.positive], by linarith [cyc.positive]⟩)
  have hpair_ev : Tendsto (fun pt : Input => (pt.1.1, pt.2)) (𝓝 0) (𝓝 0) :=
    (continuous_fst.fst.prodMk continuous_snd).tendsto 0
  have hemb_ev : Tendsto (fun pt : Input => chart.embed (pt.1.1, pt.2)) (𝓝 0) (𝓝 (cyc.ref 0)) :=
    sc.nearLaunch
  have hcut_ev : ∀ᶠ pt : Input in 𝓝 0, ContDiffAt ℝ ∞ chart.cut (chart.embed (pt.1.1, pt.2)) :=
    hemb_ev.eventually sc.cut.1
  have hread_ev : ∀ᶠ pt : Input in 𝓝 0,
      ContDiffAt ℝ ∞ (fun st => chart.read (pt.1.1, st)) (chart.embed (pt.1.1, pt.2)) := by
    filter_upwards [(continuous_fst.fst.tendsto (0 : Input)).prodMk_nhds hemb_ev |>.eventually sc.smoothRead]
      with pt hp
    exact hp.comp (chart.embed (pt.1.1, pt.2)) (contDiffAt_const.prodMk contDiffAt_id)
  have hemb_cd_ev : ∀ᶠ pt : Input in 𝓝 0,
      ContDiffAt ℝ ∞ (fun q => chart.embed (pt.1.1, q)) pt.2 := by
    filter_upwards [hpair_ev.eventually sc.embed] with pt hp
    exact hp.comp pt.2 (contDiffAt_const.prodMk contDiffAt_id)
  have honCut_nhds : ∀ᶠ pt : Input in 𝓝 0,
      ∀ᶠ q in 𝓝 pt.2, chart.cut (chart.embed (pt.1.1, q)) = 0 := by
    filter_upwards [hpair_ev.eventually sc.onCut.eventually_nhds] with pt hp
    exact (continuous_const.prodMk continuous_id).continuousAt.eventually hp
  have hleft_nhds : ∀ᶠ pt : Input in 𝓝 0,
      ∀ᶠ q in 𝓝 pt.2, chart.read (pt.1.1, chart.embed (pt.1.1, q)) = q := by
    filter_upwards [hpair_ev.eventually sc.left.eventually_nhds] with pt hp
    exact (continuous_const.prodMk continuous_id).continuousAt.eventually hp
  have htrans_ev : ∀ᶠ pt : Input in 𝓝 0,
      fderiv ℝ chart.cut (chart.embed (pt.1.1, pt.2))
        (sys.speed (pt.1, chart.embed (pt.1.1, pt.2))) ≠ 0 := by
    have h0 : fderiv ℝ chart.cut (cyc.ref 0) (sys.speed (0, cyc.ref 0)) ≠ 0 := by
      have hd := ((sc.cut.1.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        (cyc.moves 0)).deriv
      exact hd.symm.trans_ne sc.cut.2.2
    have hdf_t : Tendsto (fun pt : Input => fderiv ℝ chart.cut (chart.embed (pt.1.1, pt.2))) (𝓝 0)
        (𝓝 (fderiv ℝ chart.cut (cyc.ref 0))) :=
      (sc.cut.1.atBase.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt.tendsto.comp hemb_ev
    have hsp_t : Tendsto (fun pt : Input => sys.speed (pt.1, chart.embed (pt.1.1, pt.2))) (𝓝 0)
        (𝓝 (sys.speed (0, cyc.ref 0))) :=
      (sys.smooth.contDiffAt (sys.opened.mem_nhds (cyc.inside 0))).continuousAt.tendsto.comp
        ((continuous_fst.tendsto (0 : Input)).prodMk_nhds hemb_ev)
    have hclm : Tendsto (fun pt : Input =>
        fderiv ℝ chart.cut (chart.embed (pt.1.1, pt.2)) (sys.speed (pt.1, chart.embed (pt.1.1, pt.2))))
        (𝓝 0) (𝓝 (fderiv ℝ chart.cut (cyc.ref 0) (sys.speed (0, cyc.ref 0)))) :=
      (isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
        (hdf_t.prodMk_nhds hsp_t))
    exact hclm.eventually_ne h0
  have hstep_ev : ∀ᶠ pt : Input in 𝓝 0, ContDiffAt ℝ ∞ (step ret.K pt.1) pt.2 := by
    filter_upwards [ret.smooth] with pt hp
    have hK := hp.comp pt.2 (contDiffAt_const.prodMk contDiffAt_id)
    exact (contDiffAt_id.fst.add hK.fst).prodMk
      ((contDiffAt_id.snd.fst.add (contDiffAt_const.mul hK.snd.fst)).prodMk
        (contDiffAt_id.snd.snd.add (contDiffAt_const.mul hK.snd.snd)))
  have hall_env : ∀ᶠ pt : Input in 𝓝 0,
      Segment cyc chart pt (ret.path pt) ∧
      FirstHit (ret.path pt) chart.cut (cyc.ref 0) ret.radius (ret.duration pt) ∧
      ret.path pt (ret.duration pt) = chart.exit pt.1 pt.2 ret.K ∧
      (3 * cyc.period / 4 < ret.duration pt ∧ ret.duration pt < 5 * cyc.period / 4) ∧
      ret.support pt ⊆ region ∧
      (∀ t ∈ Icc (-cyc.period / 2) (7 * cyc.period / 4),
        ContDiffAt ℝ ∞ (fun arg : Input × ℝ => ret.path arg.1 arg.2) (pt, t)) ∧
      ContDiffAt ℝ ∞ ret.duration pt ∧
      ContDiffAt ℝ ∞ (fun q => chart.embed (pt.1.1, q)) pt.2 ∧
      ContDiffAt ℝ ∞ chart.cut (chart.embed (pt.1.1, pt.2)) ∧
      ContDiffAt ℝ ∞ (fun st => chart.read (pt.1.1, st)) (chart.embed (pt.1.1, pt.2)) ∧
      (∀ᶠ q in 𝓝 pt.2, chart.cut (chart.embed (pt.1.1, q)) = 0) ∧
      (∀ᶠ q in 𝓝 pt.2, chart.read (pt.1.1, chart.embed (pt.1.1, q)) = q) ∧
      fderiv ℝ chart.cut (chart.embed (pt.1.1, pt.2))
        (sys.speed (pt.1, chart.embed (pt.1.1, pt.2))) ≠ 0 ∧
      ContDiffAt ℝ ∞ (step ret.K pt.1) pt.2 := by
    filter_upwards [ret.segments, ret.first, ret.land, hdur_bd_ev, ret.inside htube, hpath_ev,
      ret.timeGraph.smooth, hemb_cd_ev, hcut_ev, hread_ev, honCut_nhds, hleft_nhds, htrans_ev,
      hstep_ev] with pt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  obtain ⟨r1, hr1, hsub1⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall_env
  obtain ⟨r2, hr2, hsub2⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hpar_sec_ev.and htrace)
  let r_env := min r1 rad
  exact ⟨{
    region := region, rad := rad, r_env := r_env, r_par := r2,
    htube := htube, hrad := hrad, hr_env := lt_min hr1 hrad, hr_par := hr2,
    hr_env_le_rad := min_le_right _ _,
    hseg := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).1,
    hfirst := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).2.1,
    hland := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).2.2.1,
    hdur_bd := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).2.2.2.1,
    hsup_in := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).2.2.2.2.1,
    hpath_cd := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).2.2.2.2.2.1,
    hdur_cd := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).2.2.2.2.2.2.1,
    hemb_cd := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).2.2.2.2.2.2.2.1,
    hcut_cd := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).2.2.2.2.2.2.2.2.1,
    hread_cd := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).2.2.2.2.2.2.2.2.2.1,
    honCut_ev := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).2.2.2.2.2.2.2.2.2.2.1,
    hleft_ev := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).2.2.2.2.2.2.2.2.2.2.2.1,
    htrans := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).2.2.2.2.2.2.2.2.2.2.2.2.1,
    hstep_cd := fun pt hp => (hsub1 (mem_closedBall_zero_iff.mpr (hp.trans (min_le_left _ _)))).2.2.2.2.2.2.2.2.2.2.2.2.2,
    hpar_sec := fun par hp => (hsub2 (mem_closedBall_zero_iff.mpr hp)).1,
    hpar_trace := fun par hp => (hsub2 (mem_closedBall_zero_iff.mpr hp)).2 }⟩

private theorem LocalSuspEnv.semigroup {sys : System} {cyc : Cycle sys} {chart : Chart}
    {ret : Return cyc chart} (env : LocalSuspEnv ret) {par : Params} {q : Sect}
    (hq : ‖(par, q)‖ ≤ env.r_env) (hq' : ‖(par, step ret.K par q)‖ ≤ env.r_env)
    {s : ℝ} (hs : s ∈ Ioo (-cyc.period / 4) (cyc.period / 4)) :
    ret.path (par, q) (ret.duration (par, q) + s) = ret.path (par, step ret.K par q) s := by
  have hs1 := env.hseg (par, q) hq
  have hs2 := env.hseg (par, step ret.K par q) hq'
  have hdur := env.hdur_bd (par, q) hq
  have hwin1 : ∀ t ∈ Ioo (-cyc.period / 4) (cyc.period / 4),
      ret.duration (par, q) + t ∈ cyc.window := by
    intro t ht; exact ⟨by linarith [cyc.positive, hdur.1, ht.1], by linarith [cyc.positive, hdur.2, ht.2]⟩
  have hwin2 : Ioo (-cyc.period / 4) (cyc.period / 4) ⊆ cyc.window := by
    intro t ht; exact ⟨by linarith [cyc.positive, ht.1], by linarith [cyc.positive, ht.2]⟩
  have h0 : (0 : ℝ) ∈ Ioo (-cyc.period / 4) (cyc.period / 4) :=
    ⟨by linarith [cyc.positive], by linarith [cyc.positive]⟩
  have hleft : ∀ t ∈ Ioo (-cyc.period / 4) (cyc.period / 4),
      HasDerivAt (fun r => ret.path (par, q) (ret.duration (par, q) + r))
        (sys.speed (par, ret.path (par, q) (ret.duration (par, q) + t))) t := fun t ht =>
    (hs1.moves _ (hwin1 t ht)).comp_const_add (ret.duration (par, q)) t
  have hagree : EqOn (fun r => ret.path (par, q) (ret.duration (par, q) + r))
      (ret.path (par, step ret.K par q)) (Ioo (-cyc.period / 4) (cyc.period / 4)) :=
    trajectoryUnique isOpen_Ioo isPreconnected_Ioo h0
      (fun t ht => sys.regular (hs1.inside _ (hwin1 t ht)).1) hleft
      (fun t ht => hs2.moves t (hwin2 ht))
      (by simp [env.hland (par, q) hq, hs2.start, Chart.exit, Chart.launch])
  exact hagree hs

/-! ### Section 4: Smooth doubly `2π`-periodic suspension parametrization -/

private def suspChi1 (u : ℝ) : ℝ := Real.smoothTransition (4 * u - 1)
private def suspChi2 (u : ℝ) : ℝ := Real.smoothTransition (4 * u - 2)

private lemma suspChi1_contDiff : ContDiff ℝ ∞ suspChi1 :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma suspChi2_contDiff : ContDiff ℝ ∞ suspChi2 :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma suspChi1_zero {u : ℝ} (hu : u ≤ 1 / 4) : suspChi1 u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma suspChi1_one {u : ℝ} (hu : 1 / 2 ≤ u) : suspChi1 u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma suspChi2_zero {u : ℝ} (hu : u ≤ 1 / 2) : suspChi2 u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma suspChi2_one {u : ℝ} (hu : 3 / 4 ≤ u) : suspChi2 u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma suspChi2_pos {u : ℝ} (hu : 1 / 2 < u) : 0 < suspChi2 u :=
  Real.smoothTransition.pos_of_pos (by linarith)

private lemma suspChi1_deriv_zero {u : ℝ} (hu : 1 / 2 ≤ u) : deriv suspChi1 u = 0 := by
  rcases hu.lt_or_eq with hlt | rfl
  · have hev : suspChi1 =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hlt] with v hv; exact suspChi1_one hv.le
    exact (hev.hasDerivAt_iff.mpr (hasDerivAt_const u 1)).deriv
  · have hslope : Tendsto (slope suspChi1 (1 / 2)) (𝓝[>] (1 / 2)) (𝓝 (deriv suspChi1 (1 / 2))) :=
      (hasDerivAt_iff_tendsto_slope.mp
        (suspChi1_contDiff.differentiable (by simp) (1 / 2)).hasDerivAt).mono_left
          (nhdsWithin_mono _ fun _ h => ne_of_gt h)
    have hz : slope suspChi1 (1 / 2) =ᶠ[𝓝[>] (1 / 2)] 0 := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      have h1 : suspChi1 v = 1 := suspChi1_one (le_of_lt hv)
      have h2 : suspChi1 (1 / 2) = 1 := suspChi1_one le_rfl
      rw [slope_def_field, h1, h2, sub_self, zero_div]; rfl
    exact tendsto_nhds_unique hslope (tendsto_const_nhds.congr' hz.symm)

private lemma suspChi2_deriv_zero {u : ℝ} (hu : u ≤ 1 / 2) : deriv suspChi2 u = 0 := by
  rcases hu.lt_or_eq with hlt | rfl
  · have hev : suspChi2 =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with v hv; exact suspChi2_zero hv.le
    exact (hev.hasDerivAt_iff.mpr (hasDerivAt_const u 0)).deriv
  · have hslope : Tendsto (slope suspChi2 (1 / 2)) (𝓝[<] (1 / 2)) (𝓝 (deriv suspChi2 (1 / 2))) :=
      (hasDerivAt_iff_tendsto_slope.mp
        (suspChi2_contDiff.differentiable (by simp) (1 / 2)).hasDerivAt).mono_left
          (nhdsWithin_mono _ fun _ h => ne_of_lt h)
    have hz : slope suspChi2 (1 / 2) =ᶠ[𝓝[<] (1 / 2)] 0 := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      have h1 : suspChi2 v = 0 := suspChi2_zero (le_of_lt hv)
      have h2 : suspChi2 (1 / 2) = 0 := suspChi2_zero le_rfl
      rw [slope_def_field, h1, h2, sub_self, zero_div]; rfl
    exact tendsto_nhds_unique hslope (tendsto_const_nhds.congr' hz.symm)

private lemma suspChi2_deriv_nonneg (u : ℝ) : 0 ≤ deriv suspChi2 u :=
  monotone_deriv_nonneg (fun _ _ h => Real.smoothTransition.monotone (by linarith)) u

private def suspPsi (Θ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - suspChi1 q.2) * Θ q.1 + suspChi1 q.2 * q.1

private def suspTime (τ : ℝ → ℝ) (Tstar : ℝ) (q : ℝ × ℝ) : ℝ :=
  Tstar * q.2 + suspChi2 q.2 * (τ q.1 - Tstar)

private def suspLoc {sys : System} {cyc : Cycle sys} {chart : Chart}
    (ret : Return cyc chart) (par : Params) (γ : ℝ → Sect) (Θ : ℝ → ℝ) (q : ℝ × ℝ) : State :=
  ret.path (par, γ (suspPsi Θ q)) (suspTime (fun θ => ret.duration (par, γ θ)) (cyc.period / 4) q)

private def suspParam {sys : System} {cyc : Cycle sys} {chart : Chart}
    (ret : Return cyc chart) (par : Params) (γ : ℝ → Sect) (Θ : ℝ → ℝ) (q : ℝ × ℝ) : State :=
  suspLoc ret par γ Θ (q.1, Int.fract (q.2 / (2 * Real.pi)))

private lemma suspPsi_add_two_pi {Θ : ℝ → ℝ} (hΘ : ∀ θ, Θ (θ + 2 * Real.pi) = Θ θ + 2 * Real.pi)
    (θ u : ℝ) : suspPsi Θ (θ + 2 * Real.pi, u) = suspPsi Θ (θ, u) + 2 * Real.pi := by
  unfold suspPsi; rw [hΘ]; ring

private lemma suspPsi_deriv_theta {Θ : ℝ → ℝ} (hΘ : Differentiable ℝ Θ)
    (hge : ∀ θ, 1 / 2 ≤ deriv Θ θ) (θ u : ℝ) :
    1 / 2 ≤ deriv (fun x => suspPsi Θ (x, u)) θ := by
  have hd : HasDerivAt (fun x => suspPsi Θ (x, u))
      ((1 - suspChi1 u) * deriv Θ θ + suspChi1 u * 1) θ :=
    ((hΘ θ).hasDerivAt.const_mul (1 - suspChi1 u)).add ((hasDerivAt_id θ).const_mul (suspChi1 u))
  rw [hd.deriv]
  have h0 : 0 ≤ suspChi1 u := Real.smoothTransition.nonneg _
  have h1 : suspChi1 u ≤ 1 := Real.smoothTransition.le_one _
  nlinarith [hge θ]

private lemma suspTime_deriv_u {τ : ℝ → ℝ} {Tstar : ℝ} (hT : 0 < Tstar)
    (hτ : ∀ θ, Tstar < τ θ) (θ u : ℝ) :
    Tstar ≤ deriv (fun v => suspTime τ Tstar (θ, v)) u := by
  have hd : HasDerivAt (fun v => suspTime τ Tstar (θ, v))
      (Tstar * 1 + deriv suspChi2 u * (τ θ - Tstar)) u :=
    ((hasDerivAt_id u).const_mul Tstar).add
      (((suspChi2_contDiff.differentiable (by simp) u).hasDerivAt).mul_const (τ θ - Tstar))
  rw [mul_one] at hd
  rw [hd.deriv]
  have h1 := suspChi2_deriv_nonneg u
  have h2 : 0 < τ θ - Tstar := sub_pos.mpr (hτ θ)
  linarith [mul_nonneg h1 h2.le]

private lemma suspTime_bounds_Ico {τ : ℝ → ℝ} {Tstar : ℝ} (hT : 0 < Tstar)
    (hτ : ∀ θ, Tstar < τ θ) (θ : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ suspTime τ Tstar (θ, u) ∧ suspTime τ Tstar (θ, u) < τ θ := by
  unfold suspTime
  have hsub : 0 < τ θ - Tstar := sub_pos.mpr (hτ θ)
  constructor
  · exact add_nonneg (mul_nonneg hT.le hu0) (mul_nonneg (Real.smoothTransition.nonneg _) hsub.le)
  · have hc1 : suspChi2 u ≤ 1 := Real.smoothTransition.le_one _
    nlinarith

private lemma suspTime_bounds_seam {τ : ℝ → ℝ} {P : ℝ} (_hP : 0 < P)
    (hτ : ∀ θ, 3 * P / 4 < τ θ ∧ τ θ < 5 * P / 4) (θ : ℝ) {u : ℝ}
    (hu0 : -1 / 4 < u) (hu1 : u < 5 / 4) :
    suspTime τ (P / 4) (θ, u) ∈ Icc (-P / 2) (7 * P / 4) := by
  unfold suspTime
  have ⟨hlo, hhi⟩ := hτ θ
  have h0 : 0 ≤ suspChi2 u := Real.smoothTransition.nonneg _
  have h1 : suspChi2 u ≤ 1 := Real.smoothTransition.le_one _
  have hsub_pos : 0 < τ θ - P / 4 := by linarith
  have hsub_hi : τ θ - P / 4 < P := by linarith
  constructor
  · nlinarith
  · nlinarith

private lemma susp_env_bundle {sys : System} {cyc : Cycle sys} {chart : Chart}
    {ret : Return cyc chart} (env : LocalSuspEnv ret) {par : Params} {γ : ℝ → Sect} {Θ : ℝ → ℝ}
    (hγ_bd : ∀ θ, ‖(par, γ θ)‖ ≤ env.r_env)
    (hγ_inv : ∀ θ, step ret.K par (γ θ) = γ (Θ θ))
    (hγ_cd : ContDiff ℝ 2 γ) (hΘ_cd : ContDiff ℝ 2 Θ) :
    (∀ θ u, |u| < 1 / 8 → suspLoc ret par γ Θ (θ, u + 1) = suspLoc ret par γ Θ (θ, u)) ∧
    (∀ θ u, u ∈ Ioo (-1 / 4) (5 / 4) → ContDiffAt ℝ 2 (suspLoc ret par γ Θ) (θ, u)) ∧
    ContDiff ℝ 2 (suspParam ret par γ Θ) := by
  let τ : ℝ → ℝ := fun θ => ret.duration (par, γ θ)
  have hτ_bd : ∀ θ, 3 * cyc.period / 4 < τ θ ∧ τ θ < 5 * cyc.period / 4 :=
    fun θ => env.hdur_bd (par, γ θ) (hγ_bd θ)
  have hτ_cd : ContDiff ℝ 2 τ := by
    rw [contDiff_iff_contDiffAt]
    intro θ
    exact ((env.hdur_cd (par, γ θ) (hγ_bd θ)).of_le (by simp)).comp θ
      (contDiffAt_const.prodMk hγ_cd.contDiffAt)
  have hseam : ∀ θ u, |u| < 1 / 8 →
      suspLoc ret par γ Θ (θ, u + 1) = suspLoc ret par γ Θ (θ, u) := by
    intro θ u hu
    have ⟨hlo, hhi⟩ := abs_lt.mp hu
    have hc10 : suspChi1 u = 0 := suspChi1_zero (by linarith)
    have hc20 : suspChi2 u = 0 := suspChi2_zero (by linarith)
    have hc11 : suspChi1 (u + 1) = 1 := suspChi1_one (by linarith)
    have hc21 : suspChi2 (u + 1) = 1 := suspChi2_one (by linarith)
    unfold suspLoc suspPsi suspTime
    simp only [hc10, hc20, hc11, hc21, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
    have ht_eq : cyc.period / 4 * (u + 1) + (ret.duration (par, γ θ) - cyc.period / 4) =
        ret.duration (par, γ θ) + cyc.period / 4 * u := by ring
    rw [ht_eq, env.semigroup (hγ_bd θ) (by rw [hγ_inv]; exact hγ_bd (Θ θ))
      ⟨by nlinarith [cyc.positive], by nlinarith [cyc.positive]⟩, hγ_inv]
  have hloc_cd : ∀ θ u, u ∈ Ioo (-1 / 4) (5 / 4) →
      ContDiffAt ℝ 2 (suspLoc ret par γ Θ) (θ, u) := by
    intro θ u hu
    have hpsi : ContDiff ℝ 2 (suspPsi Θ) := by
      unfold suspPsi
      exact ((contDiff_const.sub (suspChi1_contDiff.of_le (by simp))).comp contDiff_snd).mul
          (hΘ_cd.comp contDiff_fst) |>.add
        (((suspChi1_contDiff.of_le (by simp)).comp contDiff_snd).mul contDiff_fst)
    have htime : ContDiff ℝ 2 (suspTime τ (cyc.period / 4)) := by
      unfold suspTime
      exact (contDiff_const.mul contDiff_snd).add
        (((suspChi2_contDiff.of_le (by simp)).comp contDiff_snd).mul
          ((hτ_cd.comp contDiff_fst).sub contDiff_const))
    have ht_mem := suspTime_bounds_seam cyc.positive hτ_bd θ hu.1 hu.2
    have hpath : ContDiffAt ℝ 2 (fun arg : Input × ℝ => ret.path arg.1 arg.2)
        ((par, γ (suspPsi Θ (θ, u))), suspTime τ (cyc.period / 4) (θ, u)) :=
      (env.hpath_cd (par, γ (suspPsi Θ (θ, u))) (hγ_bd _) _ ht_mem).of_le (by norm_num)
    exact ContDiffAt.comp (g := fun arg : Input × ℝ => ret.path arg.1 arg.2)
      (f := fun q : ℝ × ℝ => ((par, γ (suspPsi Θ q)), suspTime τ (cyc.period / 4) q))
      (θ, u) hpath
      ((contDiffAt_const.prodMk (hγ_cd.contDiffAt.comp (θ, u) hpsi.contDiffAt)).prodMk
        htime.contDiffAt)
  have hparam_cd : ContDiff ℝ 2 (suspParam ret par γ Θ) := by
    rw [contDiff_iff_contDiffAt]
    intro ⟨θ₀, s₀⟩
    let n : ℤ := ⌊s₀ / (2 * Real.pi)⌋
    let u₀ : ℝ := Int.fract (s₀ / (2 * Real.pi))
    have hu₀_ge : 0 ≤ u₀ := Int.fract_nonneg _
    have hu₀_lt : u₀ < 1 := Int.fract_lt_one _
    have heq_ev : suspParam ret par γ Θ =ᶠ[𝓝 (θ₀, s₀)]
        fun q => suspLoc ret par γ Θ (q.1, q.2 / (2 * Real.pi) - (n : ℝ)) := by
      by_cases hu0 : u₀ = 0
      · have hs0_eq : s₀ / (2 * Real.pi) = (n : ℝ) := by
          have := Int.fract_add_floor (s₀ / (2 * Real.pi))
          change u₀ + (n : ℝ) = s₀ / (2 * Real.pi) at this
          linarith
        have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (θ₀, s₀), |q.2 / (2 * Real.pi) - (n : ℝ)| < 1 / 8 := by
          have hc : ContinuousAt (fun q : ℝ × ℝ => q.2 / (2 * Real.pi) - (n : ℝ)) (θ₀, s₀) := by fun_prop
          have h0 : s₀ / (2 * Real.pi) - (n : ℝ) = 0 := by linarith
          have hmem : Metric.ball (0 : ℝ) (1 / 8) ∈ 𝓝 ((fun q : ℝ × ℝ => q.2 / (2 * Real.pi) - (n : ℝ)) (θ₀, s₀)) := by
            change Metric.ball (0 : ℝ) (1 / 8) ∈ 𝓝 (s₀ / (2 * Real.pi) - (n : ℝ))
            rw [h0]; exact Metric.ball_mem_nhds 0 (by norm_num)
          exact (hc.eventually hmem).mono fun q hq => by simpa [Metric.mem_ball, Real.dist_eq] using hq
        filter_upwards [hnear] with q hq
        have ⟨hlo, hhi⟩ := abs_lt.mp hq
        unfold suspParam
        by_cases hge : (n : ℝ) ≤ q.2 / (2 * Real.pi)
        · have hfl : ⌊q.2 / (2 * Real.pi)⌋ = n := Int.floor_eq_iff.mpr ⟨hge, by linarith⟩
          rw [show Int.fract (q.2 / (2 * Real.pi)) = q.2 / (2 * Real.pi) - (n : ℝ) by
            unfold Int.fract; rw [hfl]]
        · push Not at hge
          have hfl : ⌊q.2 / (2 * Real.pi)⌋ = n - 1 :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          have hf_eq : Int.fract (q.2 / (2 * Real.pi)) = (q.2 / (2 * Real.pi) - (n : ℝ)) + 1 := by
            rw [Int.fract, hfl]; push_cast; ring
          rw [hf_eq, hseam q.1 _ hq]
      · have hu0_pos : 0 < u₀ := lt_of_le_of_ne hu₀_ge (Ne.symm hu0)
        have hlo_s : (n : ℝ) < s₀ / (2 * Real.pi) := by
          have := Int.fract_add_floor (s₀ / (2 * Real.pi))
          change u₀ + (n : ℝ) = s₀ / (2 * Real.pi) at this; linarith
        have hhi_s : s₀ / (2 * Real.pi) < (n : ℝ) + 1 := by
          have := Int.fract_add_floor (s₀ / (2 * Real.pi))
          change u₀ + (n : ℝ) = s₀ / (2 * Real.pi) at this; linarith
        have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (θ₀, s₀),
            (n : ℝ) < q.2 / (2 * Real.pi) ∧ q.2 / (2 * Real.pi) < (n : ℝ) + 1 :=
          ((continuous_snd.div_const (2 * Real.pi)).continuousAt.eventually
            (isOpen_Ioo.mem_nhds ⟨hlo_s, hhi_s⟩))
        filter_upwards [hnear] with q hq
        have hfl : ⌊q.2 / (2 * Real.pi)⌋ = n := Int.floor_eq_iff.mpr ⟨hq.1.le, hq.2⟩
        unfold suspParam
        rw [show Int.fract (q.2 / (2 * Real.pi)) = q.2 / (2 * Real.pi) - (n : ℝ) by
          unfold Int.fract; rw [hfl]]
    have hloc := hloc_cd θ₀ u₀ ⟨by linarith, by linarith⟩
    have hshift : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (q.1, q.2 / (2 * Real.pi) - (n : ℝ))) (θ₀, s₀) := by
      fun_prop
    have hval : (θ₀, s₀ / (2 * Real.pi) - (n : ℝ)) = (θ₀, u₀) := by
      ext
      · rfl
      · change s₀ / (2 * Real.pi) - (⌊s₀ / (2 * Real.pi)⌋ : ℝ) = Int.fract (s₀ / (2 * Real.pi)); rfl
    have hcomp : ContDiffAt ℝ 2
        (fun q : ℝ × ℝ => suspLoc ret par γ Θ (q.1, q.2 / (2 * Real.pi) - (n : ℝ))) (θ₀, s₀) :=
      ContDiffAt.comp (g := suspLoc ret par γ Θ)
        (f := fun q : ℝ × ℝ => (q.1, q.2 / (2 * Real.pi) - (n : ℝ)))
        (θ₀, s₀) (by rwa [hval]) hshift
    exact hcomp.congr_of_eventuallyEq heq_ev
  exact ⟨hseam, hloc_cd, hparam_cd⟩

private lemma susp_injMod {sys : System} {cyc : Cycle sys} {chart : Chart}
    {ret : Return cyc chart} (env : LocalSuspEnv ret) {par : Params} {γ : ℝ → Sect} {Θ : ℝ → ℝ}
    (hγ_bd : ∀ θ, ‖(par, γ θ)‖ ≤ env.r_env)
    (hγ_per : ∀ θ, γ (θ + 2 * Real.pi) = γ θ)
    (hγ_inj : ∀ θ₁ θ₂, γ θ₁ = γ θ₂ → ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi))
    (hΘ_cd : ContDiff ℝ 2 Θ)
    (hΘ_per : ∀ θ, Θ (θ + 2 * Real.pi) = Θ θ + 2 * Real.pi)
    (hΘ_ge : ∀ θ, 1 / 2 ≤ deriv Θ θ)
    (hpar_sec : ∀ q : Sect, ‖q‖ ≤ env.rad →
      chart.cut (chart.embed (par.1, q)) = 0 ∧
      chart.read (par.1, chart.embed (par.1, q)) = q ∧
      dist (chart.embed (par.1, q)) (cyc.ref 0) < ret.radius) :
    ∀ p₁ p₂ : ℝ × ℝ, suspParam ret par γ Θ p₁ = suspParam ret par γ Θ p₂ →
      ∃ m n : ℤ, p₁.1 - p₂.1 = (m : ℝ) * (2 * Real.pi) ∧ p₁.2 - p₂.2 = (n : ℝ) * (2 * Real.pi) := by
  have hT_pos : 0 < cyc.period / 4 := by linarith [cyc.positive]
  let τ : ℝ → ℝ := fun θ => ret.duration (par, γ θ)
  have hτ_bd : ∀ θ, 3 * cyc.period / 4 < τ θ ∧ τ θ < 5 * cyc.period / 4 :=
    fun θ => env.hdur_bd (par, γ θ) (hγ_bd θ)
  have hτ_gt : ∀ θ, cyc.period / 4 < τ θ := fun θ => by linarith [(hτ_bd θ).1, cyc.positive]
  have hτ_per : ∀ θ, τ (θ + 2 * Real.pi) = τ θ := fun θ => by simp only [τ, hγ_per]
  have hq_rad : ∀ θ, ‖γ θ‖ ≤ env.rad := fun θ =>
    le_trans (show ‖γ θ‖ ≤ ‖(par, γ θ)‖ from le_max_right _ _) ((hγ_bd θ).trans env.hr_env_le_rad)
  have htime_same : ∀ {φ₁ φ₂ t₁ t₂ : ℝ},
      0 ≤ t₁ → t₁ < τ φ₁ → 0 ≤ t₂ → t₂ < τ φ₂ →
      ret.path (par, γ φ₁) t₁ = ret.path (par, γ φ₂) t₂ →
      t₁ = t₂ ∧ γ φ₁ = γ φ₂ := by
    have hle_case : ∀ {φ₁ φ₂ t₁ t₂ : ℝ},
        0 ≤ t₁ → t₁ ≤ t₂ → t₂ < τ φ₂ →
        ret.path (par, γ φ₁) t₁ = ret.path (par, γ φ₂) t₂ →
        t₁ = t₂ ∧ γ φ₁ = γ φ₂ := by
      intro φ₁ φ₂ t₁ t₂ ht1 h12 ht2 heq
      have hs1 := env.hseg (par, γ φ₁) (hγ_bd φ₁)
      have hs2 := env.hseg (par, γ φ₂) (hγ_bd φ₂)
      have hwin_sh : ∀ s ∈ Ioo (-cyc.period / 4) (t₁ + cyc.period / 4),
          s + (t₂ - t₁) ∈ cyc.window := fun s hs =>
        ⟨by linarith [cyc.positive, hs.1, h12], by linarith [cyc.positive, hs.2, ht2, (hτ_bd φ₂).2]⟩
      have hwin_lo : Ioo (-cyc.period / 4) (t₁ + cyc.period / 4) ⊆ cyc.window := fun s hs =>
        ⟨by linarith [cyc.positive, hs.1], by linarith [cyc.positive, hs.2, h12, ht2, (hτ_bd φ₂).2]⟩
      have hagree := trajectoryUnique isOpen_Ioo isPreconnected_Ioo
        (show t₁ ∈ Ioo (-cyc.period / 4) (t₁ + cyc.period / 4) from
          ⟨by linarith [cyc.positive, ht1], by linarith [cyc.positive]⟩)
        (fun s hs => sys.regular (hs1.inside s (hwin_lo hs)).1)
        (fun s hs => hs1.moves s (hwin_lo hs))
        (fun s hs => (hs2.moves (s + (t₂ - t₁)) (hwin_sh s hs)).comp_add_const s (t₂ - t₁))
        (by simpa using heq)
      have h0_eq : chart.embed (par.1, γ φ₁) = ret.path (par, γ φ₂) (t₂ - t₁) := by
        simpa [hs1.start, Chart.launch] using hagree
          (show (0 : ℝ) ∈ Ioo (-cyc.period / 4) (t₁ + cyc.period / 4) from
            ⟨by linarith [cyc.positive], by linarith [cyc.positive, ht1]⟩)
      have hsec1 := hpar_sec (γ φ₁) (hq_rad φ₁)
      have hsec2 := hpar_sec (γ φ₂) (hq_rad φ₂)
      have hcut_eq : chart.cut (ret.path (par, γ φ₂) (t₂ - t₁)) = 0 := by
        rw [← h0_eq]; exact hsec1.1
      have ht_eq : t₂ - t₁ = 0 := by
        by_contra hne
        have hpos : 0 < t₂ - t₁ := lt_of_le_of_ne (sub_nonneg.mpr h12) (Ne.symm hne)
        have hhit := (env.hfirst (par, γ φ₂) (hγ_bd φ₂)).2.2.2 (t₂ - t₁)
          ⟨hpos, by linarith⟩ hcut_eq
        rw [← h0_eq] at hhit
        exact not_lt_of_ge hhit hsec1.2.2
      refine ⟨by linarith, ?_⟩
      rw [ht_eq, hs2.start, Chart.launch] at h0_eq
      have hr := congrArg (fun st => chart.read (par.1, st)) h0_eq
      rwa [hsec1.2.1, hsec2.2.1] at hr
    intro φ₁ φ₂ t₁ t₂ ht1 ht1' ht2 ht2' heq
    rcases le_total t₁ t₂ with hle | hge
    · exact hle_case ht1 hle ht2' heq
    · obtain ⟨ht, hg⟩ := hle_case ht2 hge ht1' heq.symm
      exact ⟨ht.symm, hg.symm⟩
  intro ⟨θ₁, s₁⟩ ⟨θ₂, s₂⟩ heq
  let u₁ := Int.fract (s₁ / (2 * Real.pi))
  let u₂ := Int.fract (s₂ / (2 * Real.pi))
  have hu1_ge : 0 ≤ u₁ := Int.fract_nonneg _
  have hu1_lt : u₁ < 1 := Int.fract_lt_one _
  have hu2_ge : 0 ≤ u₂ := Int.fract_nonneg _
  have hu2_lt : u₂ < 1 := Int.fract_lt_one _
  have ⟨ht1_ge, ht1_lt⟩ := suspTime_bounds_Ico hT_pos hτ_gt θ₁ hu1_ge hu1_lt
  have ⟨ht2_ge, ht2_lt⟩ := suspTime_bounds_Ico hT_pos hτ_gt θ₂ hu2_ge hu2_lt
  have ht_lt_phi : ∀ θ u, 0 ≤ u → u < 1 →
      suspTime τ (cyc.period / 4) (θ, u) < τ (suspPsi Θ (θ, u)) := by
    intro θ u hu0 hu1
    by_cases hu : u ≤ 1 / 2
    · unfold suspTime; rw [suspChi2_zero hu, zero_mul, add_zero]
      have h1 : cyc.period / 4 * u ≤ cyc.period / 8 := by nlinarith [cyc.positive]
      linarith [(hτ_bd (suspPsi Θ (θ, u))).1, cyc.positive]
    · push Not at hu
      have hpsi : suspPsi Θ (θ, u) = θ := by unfold suspPsi; rw [suspChi1_one hu.le]; ring
      rw [hpsi]; exact (suspTime_bounds_Ico hT_pos hτ_gt θ hu0 hu1).2
  have ht1_lt' := ht_lt_phi θ₁ u₁ hu1_ge hu1_lt
  have ht2_lt' := ht_lt_phi θ₂ u₂ hu2_ge hu2_lt
  have hne : ret.path (par, γ (suspPsi Θ (θ₁, u₁))) (suspTime τ (cyc.period / 4) (θ₁, u₁)) =
      ret.path (par, γ (suspPsi Θ (θ₂, u₂))) (suspTime τ (cyc.period / 4) (θ₂, u₂)) := heq
  obtain ⟨ht_eq, hg_eq⟩ := htime_same ht1_ge ht1_lt' ht2_ge ht2_lt' hne
  obtain ⟨m, hm⟩ := hγ_inj _ _ hg_eq
  have hhalf_iff : ∀ θ u, (suspTime τ (cyc.period / 4) (θ, u) ≤ cyc.period / 4 / 2 ↔ u ≤ 1 / 2) := by
    intro θ u
    unfold suspTime
    constructor
    · intro hle; by_contra hgt; push Not at hgt
      have hcp := suspChi2_pos hgt
      have hsub : 0 < τ θ - cyc.period / 4 := sub_pos.mpr (hτ_gt θ)
      nlinarith
    · intro hle; rw [suspChi2_zero hle]; nlinarith
  have hcase : (u₁ ≤ 1 / 2 ∧ u₂ ≤ 1 / 2) ∨ (1 / 2 < u₁ ∧ 1 / 2 < u₂) := by
    by_cases h1 : u₁ ≤ 1 / 2
    · left; refine ⟨h1, (hhalf_iff θ₂ u₂).mp ?_⟩
      rw [← ht_eq]; exact (hhalf_iff θ₁ u₁).mpr h1
    · push Not at h1
      right; refine ⟨h1, ?_⟩
      by_contra h2; push Not at h2
      have hle2 := (hhalf_iff θ₂ u₂).mpr h2
      rw [← ht_eq] at hle2
      linarith [(hhalf_iff θ₁ u₁).mp hle2]
  have hmu : θ₁ - θ₂ = (m : ℝ) * (2 * Real.pi) ∧ u₁ = u₂ := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hu_eq : u₁ = u₂ := by
        unfold suspTime at ht_eq
        rw [suspChi2_zero h1, suspChi2_zero h2] at ht_eq
        nlinarith
      refine ⟨?_, hu_eq⟩
      have hsm : StrictMono (fun θ => suspPsi Θ (θ, u₁)) :=
        deriv_pos_strictMono
          (fun θ => lt_of_lt_of_le (by norm_num) (suspPsi_deriv_theta (hΘ_cd.differentiable (by simp)) hΘ_ge θ u₁))
      have hpsi_zsmul : ∀ (x : ℝ) (k : ℤ),
          suspPsi Θ (x + (k : ℝ) * (2 * Real.pi), u₁) = suspPsi Θ (x, u₁) + (k : ℝ) * (2 * Real.pi) := by
        intro x k
        have hsub : ∀ y, suspPsi Θ (y - 2 * Real.pi, u₁) = suspPsi Θ (y, u₁) - 2 * Real.pi := fun y => by
          have := suspPsi_add_two_pi hΘ_per (y - 2 * Real.pi) u₁
          rw [sub_add_cancel] at this; linarith
        induction k using Int.induction_on with
        | zero => simp
        | succ n ih =>
          have harg : x + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
              (x + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          rw [harg, suspPsi_add_two_pi hΘ_per, ih]; push_cast; ring
        | pred n ih =>
          have harg : x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) =
              (x + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) - 2 * Real.pi := by push_cast; ring
          rw [harg, hsub, ih]; push_cast; ring
      have hpsi_eq : suspPsi Θ (θ₁, u₁) = suspPsi Θ (θ₂ + (m : ℝ) * (2 * Real.pi), u₁) := by
        rw [hpsi_zsmul θ₂ m]
        have hm' : suspPsi Θ (θ₁, u₁) - suspPsi Θ (θ₂, u₁) = (m : ℝ) * (2 * Real.pi) := by
          have : suspPsi Θ (θ₁, u₁) - suspPsi Θ (θ₂, u₂) = (m : ℝ) * (2 * Real.pi) := hm
          rw [← hu_eq] at this; exact this
        linarith
      have hθ_eq := hsm.injective hpsi_eq
      linarith
    · have hpsi1 : suspPsi Θ (θ₁, u₁) = θ₁ := by unfold suspPsi; rw [suspChi1_one h1.le]; ring
      have hpsi2 : suspPsi Θ (θ₂, u₂) = θ₂ := by unfold suspPsi; rw [suspChi1_one h2.le]; ring
      rw [hpsi1, hpsi2] at hm
      refine ⟨hm, ?_⟩
      have hτ_eq : τ θ₁ = τ θ₂ := by
        have : θ₁ = θ₂ + (m : ℝ) * (2 * Real.pi) := by linarith
        rw [this]; exact per_add_zsmul hτ_per θ₂ m
      have hsm : StrictMono (fun u => suspTime τ (cyc.period / 4) (θ₁, u)) :=
        deriv_pos_strictMono
          (fun u => lt_of_lt_of_le hT_pos (suspTime_deriv_u hT_pos hτ_gt θ₁ u))
      have ht_eq' : suspTime τ (cyc.period / 4) (θ₁, u₁) = suspTime τ (cyc.period / 4) (θ₁, u₂) := by
        unfold suspTime at ht_eq ⊢; rw [← hτ_eq] at ht_eq; exact ht_eq
      exact hsm.injective ht_eq'
  refine ⟨m, ⌊s₁ / (2 * Real.pi)⌋ - ⌊s₂ / (2 * Real.pi)⌋, hmu.1, ?_⟩
  have h1 := Int.fract_add_floor (s₁ / (2 * Real.pi))
  have h2 := Int.fract_add_floor (s₂ / (2 * Real.pi))
  have h2pi := Real.two_pi_pos
  have hsub_s : s₁ / (2 * Real.pi) - s₂ / (2 * Real.pi) =
      (⌊s₁ / (2 * Real.pi)⌋ : ℝ) - (⌊s₂ / (2 * Real.pi)⌋ : ℝ) := by
    change u₁ + _ = _ at h1; change u₂ + _ = _ at h2; linarith [hmu.2]
  rw [Int.cast_sub]
  have := congrArg (· * (2 * Real.pi)) hsub_s
  field_simp [h2pi.ne'] at this ⊢; linarith

private lemma susp_immersion {sys : System} {cyc : Cycle sys} {chart : Chart}
    {ret : Return cyc chart} (env : LocalSuspEnv ret) {par : Params} {γ : ℝ → Sect} {Θ : ℝ → ℝ}
    (hγ_lt : ∀ θ, ‖(par, γ θ)‖ < env.r_env)
    (hγ_cd : ContDiff ℝ 2 γ) (hγ_dn : ∀ θ, deriv γ θ ≠ 0)
    (hΘ_cd : ContDiff ℝ 2 Θ) (hΘ_ge : ∀ θ, 1 / 2 ≤ deriv Θ θ)
    (hseam : ∀ θ u, |u| < 1 / 8 → suspLoc ret par γ Θ (θ, u + 1) = suspLoc ret par γ Θ (θ, u)) :
    ∀ p : ℝ × ℝ, Function.Injective (fderiv ℝ (suspParam ret par γ Θ) p) := by
  have hγ_bd : ∀ θ, ‖(par, γ θ)‖ ≤ env.r_env := fun θ => (hγ_lt θ).le
  intro ⟨θ₀, s₀⟩
  have h2pi := Real.two_pi_pos
  have hT_pos : 0 < cyc.period / 4 := by linarith [cyc.positive]
  let τ : ℝ → ℝ := fun θ => ret.duration (par, γ θ)
  have hτ_bd : ∀ θ, 3 * cyc.period / 4 < τ θ ∧ τ θ < 5 * cyc.period / 4 :=
    fun θ => env.hdur_bd (par, γ θ) (hγ_bd θ)
  have hτ_gt : ∀ θ, cyc.period / 4 < τ θ := fun θ => by linarith [(hτ_bd θ).1, cyc.positive]
  have hτ_cd : ContDiff ℝ 2 τ := by
    rw [contDiff_iff_contDiffAt]; intro θ
    exact ((env.hdur_cd (par, γ θ) (hγ_bd θ)).of_le (by simp)).comp θ
      (contDiffAt_const.prodMk hγ_cd.contDiffAt)
  let n : ℤ := ⌊s₀ / (2 * Real.pi)⌋
  let u₀ : ℝ := Int.fract (s₀ / (2 * Real.pi))
  have hu0_ge : 0 ≤ u₀ := Int.fract_nonneg _
  have hu0_lt : u₀ < 1 := Int.fract_lt_one _
  have heq_ev : suspParam ret par γ Θ =ᶠ[𝓝 (θ₀, s₀)]
      fun q => suspLoc ret par γ Θ (q.1, q.2 / (2 * Real.pi) - (n : ℝ)) := by
    by_cases hu0 : u₀ = 0
    · have hs0_eq : s₀ / (2 * Real.pi) = (n : ℝ) := by
        have := Int.fract_add_floor (s₀ / (2 * Real.pi))
        change u₀ + (n : ℝ) = s₀ / (2 * Real.pi) at this; linarith
      have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (θ₀, s₀), |q.2 / (2 * Real.pi) - (n : ℝ)| < 1 / 8 := by
        have hc : ContinuousAt (fun q : ℝ × ℝ => q.2 / (2 * Real.pi) - (n : ℝ)) (θ₀, s₀) := by fun_prop
        have hmem : Metric.ball (0 : ℝ) (1 / 8) ∈ 𝓝 ((fun q : ℝ × ℝ => q.2 / (2 * Real.pi) - (n : ℝ)) (θ₀, s₀)) := by
          change Metric.ball (0 : ℝ) (1 / 8) ∈ 𝓝 (s₀ / (2 * Real.pi) - (n : ℝ))
          rw [show s₀ / (2 * Real.pi) - (n : ℝ) = 0 by linarith]
          exact Metric.ball_mem_nhds 0 (by norm_num)
        exact (hc.eventually hmem).mono fun q hq => by simpa [Metric.mem_ball, Real.dist_eq] using hq
      filter_upwards [hnear] with q hq
      have ⟨hlo, hhi⟩ := abs_lt.mp hq
      unfold suspParam
      by_cases hge : (n : ℝ) ≤ q.2 / (2 * Real.pi)
      · have hfl : ⌊q.2 / (2 * Real.pi)⌋ = n := Int.floor_eq_iff.mpr ⟨hge, by linarith⟩
        change suspLoc ret par γ Θ (q.1, Int.fract (q.2 / (2 * Real.pi))) =
          suspLoc ret par γ Θ (q.1, q.2 / (2 * Real.pi) - (n : ℝ))
        rw [show Int.fract (q.2 / (2 * Real.pi)) = q.2 / (2 * Real.pi) - (n : ℝ) by
          unfold Int.fract; rw [hfl]]
      · push Not at hge
        have hfl : ⌊q.2 / (2 * Real.pi)⌋ = n - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hf_eq : Int.fract (q.2 / (2 * Real.pi)) = (q.2 / (2 * Real.pi) - (n : ℝ)) + 1 := by
          rw [Int.fract, hfl]; push_cast; ring
        rw [hf_eq, hseam q.1 _ hq]
    · have hu0_pos : 0 < u₀ := lt_of_le_of_ne hu0_ge (Ne.symm hu0)
      have hlo_s : (n : ℝ) < s₀ / (2 * Real.pi) := by
        have := Int.fract_add_floor (s₀ / (2 * Real.pi))
        change u₀ + (n : ℝ) = s₀ / (2 * Real.pi) at this; linarith
      have hhi_s : s₀ / (2 * Real.pi) < (n : ℝ) + 1 := by
        have := Int.fract_add_floor (s₀ / (2 * Real.pi))
        change u₀ + (n : ℝ) = s₀ / (2 * Real.pi) at this; linarith
      filter_upwards [(continuous_snd.div_const (2 * Real.pi)).continuousAt.eventually
        (isOpen_Ioo.mem_nhds ⟨hlo_s, hhi_s⟩)] with q hq
      have hfl : ⌊q.2 / (2 * Real.pi)⌋ = n := Int.floor_eq_iff.mpr ⟨hq.1.le, hq.2⟩
      unfold suspParam
      rw [show Int.fract (q.2 / (2 * Real.pi)) = q.2 / (2 * Real.pi) - (n : ℝ) by
        unfold Int.fract; rw [hfl]]
  rw [Filter.EventuallyEq.fderiv_eq heq_ev]
  have hu_eq : s₀ / (2 * Real.pi) - (n : ℝ) = u₀ := rfl
  let φ₀ : ℝ := suspPsi Θ (θ₀, u₀)
  let t₀ : ℝ := suspTime τ (cyc.period / 4) (θ₀, u₀)
  have ht0_mem : t₀ ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2) := by
    have ⟨hlo, hhi⟩ := suspTime_bounds_Ico hT_pos hτ_gt θ₀ hu0_ge hu0_lt
    exact ⟨by linarith [cyc.positive], by linarith [cyc.positive, (hτ_bd θ₀).2]⟩
  have hwin_sub : Icc (-cyc.period / 4) (3 * cyc.period / 2) ⊆ Icc (-cyc.period / 2) (7 * cyc.period / 4) :=
    fun t ht => ⟨by linarith [cyc.positive, ht.1], by linarith [cyc.positive, ht.2]⟩
  have hshift_d : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 / (2 * Real.pi) - (n : ℝ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((2 * Real.pi)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (θ₀, s₀) := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (θ₀, s₀))
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 / (2 * Real.pi) - (n : ℝ))
        ((2 * Real.pi)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (θ₀, s₀) := by
      simpa [div_eq_mul_inv, mul_comm] using
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (θ₀, s₀))).const_mul (2 * Real.pi)⁻¹).sub_const (n : ℝ)
    exact h1.prodMk h2
  let ψ_dθ : ℝ := (1 - suspChi1 u₀) * deriv Θ θ₀ + suspChi1 u₀
  let ψ_du : ℝ := deriv suspChi1 u₀ * (θ₀ - Θ θ₀)
  let t_dθ : ℝ := suspChi2 u₀ * deriv τ θ₀
  let t_du : ℝ := cyc.period / 4 + deriv suspChi2 u₀ * (τ θ₀ - cyc.period / 4)
  have hpsi_d : HasFDerivAt (suspPsi Θ)
      (ψ_dθ • ContinuousLinearMap.fst ℝ ℝ ℝ + ψ_du • ContinuousLinearMap.snd ℝ ℝ ℝ) (θ₀, u₀) := by
    have hθ := ((hΘ_cd.differentiable (by simp) θ₀).hasDerivAt).comp_hasFDerivAt (θ₀, u₀)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hc1 := ((suspChi1_contDiff.differentiable (by simp) u₀).hasDerivAt).comp_hasFDerivAt (θ₀, u₀)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h1 := ((hasFDerivAt_const (1 : ℝ) (θ₀, u₀)).sub hc1).mul hθ
    have h2 := hc1.mul (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    exact (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [ψ_dθ, ψ_du]; ring)
  have htime_d : HasFDerivAt (suspTime τ (cyc.period / 4))
      (t_dθ • ContinuousLinearMap.fst ℝ ℝ ℝ + t_du • ContinuousLinearMap.snd ℝ ℝ ℝ) (θ₀, u₀) := by
    have hτ := ((hτ_cd.differentiable (by simp) θ₀).hasDerivAt).comp_hasFDerivAt (θ₀, u₀)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hc2 := ((suspChi2_contDiff.differentiable (by simp) u₀).hasDerivAt).comp_hasFDerivAt (θ₀, u₀)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (θ₀, u₀))).const_mul (cyc.period / 4)
    have h2 := hc2.mul (hτ.sub_const (cyc.period / 4))
    exact (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [t_dθ, t_du]; ring)
  let Φ : Sect × ℝ → State := fun arg => ret.path (par, arg.1) arg.2
  have hΦ_cd : ContDiffAt ℝ ∞ Φ (γ φ₀, t₀) :=
    (env.hpath_cd (par, γ φ₀) (hγ_bd φ₀) t₀ (hwin_sub ht0_mem)).comp (γ φ₀, t₀)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
  have hΦ_d := (hΦ_cd.differentiableAt (by simp)).hasFDerivAt
  have hγ_fd : HasFDerivAt (fun q : ℝ × ℝ => γ (suspPsi Θ q))
      ((ψ_dθ • ContinuousLinearMap.fst ℝ ℝ ℝ + ψ_du • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv γ φ₀)) (θ₀, u₀) := by
    have hγd : HasFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ (deriv γ φ₀)) (suspPsi Θ (θ₀, u₀)) :=
      (hγ_cd.differentiable (by simp) φ₀).hasDerivAt.hasFDerivAt
    exact (hγd.comp (θ₀, u₀) hpsi_d).congr_fderiv
      (ContinuousLinearMap.ext fun (v : ℝ × ℝ) => by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          ContinuousLinearMap.smulRight_apply])
  let L_loc : (ℝ × ℝ) →L[ℝ] State :=
    (fderiv ℝ Φ (γ φ₀, t₀)).comp
      (((ψ_dθ • ContinuousLinearMap.fst ℝ ℝ ℝ + ψ_du • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv γ φ₀)).prod
        (t_dθ • ContinuousLinearMap.fst ℝ ℝ ℝ + t_du • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hloc_d : HasFDerivAt (suspLoc ret par γ Θ) L_loc (θ₀, u₀) :=
    HasFDerivAt.comp (g := Φ) (f := fun x : ℝ × ℝ => (γ (suspPsi Θ x), suspTime τ (cyc.period / 4) x))
      (θ₀, u₀) hΦ_d (hγ_fd.prodMk htime_d)
  have hloc_d' : HasFDerivAt (suspLoc ret par γ Θ) L_loc (θ₀, s₀ / (2 * Real.pi) - (n : ℝ)) := by
    rwa [hu_eq]
  have htot_d := hloc_d'.comp (θ₀, s₀) hshift_d
  rw [injective_iff_map_eq_zero]
  intro ⟨v₁, v₂⟩ hv
  have hf_eq : fderiv ℝ (fun q : ℝ × ℝ => suspLoc ret par γ Θ (q.1, q.2 / (2 * Real.pi) - (n : ℝ))) (θ₀, s₀) =
      L_loc.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 * Real.pi)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    htot_d.fderiv
  rw [hf_eq] at hv
  let a₁ := ψ_dθ * v₁ + ψ_du * (v₂ / (2 * Real.pi))
  let a₂ := t_dθ * v₁ + t_du * (v₂ / (2 * Real.pi))
  have hΦ_app : fderiv ℝ Φ (γ φ₀, t₀) (a₁ • deriv γ φ₀, a₂) =
      a₁ • fderiv ℝ (fun q => ret.path (par, q) t₀) (γ φ₀) (deriv γ φ₀) +
      a₂ • sys.speed (par, ret.path (par, γ φ₀) t₀) := by
    have hsplit : (a₁ • deriv γ φ₀, a₂) = a₁ • (deriv γ φ₀, (0 : ℝ)) + a₂ • ((0 : Sect), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul]
    have hq_d : HasFDerivAt (fun q => ret.path (par, q) t₀)
        ((fderiv ℝ Φ (γ φ₀, t₀)).comp (ContinuousLinearMap.inl ℝ Sect ℝ)) (γ φ₀) :=
      HasFDerivAt.comp (g := Φ) (f := fun q : Sect => (q, t₀)) (γ φ₀) hΦ_d
        ((hasFDerivAt_id (γ φ₀)).prodMk (hasFDerivAt_const t₀ (γ φ₀)))
    have ht_d : HasDerivAt (ret.path (par, γ φ₀)) (fderiv ℝ Φ (γ φ₀, t₀) (0, 1)) t₀ :=
      hΦ_d.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ (γ φ₀)).prodMk (hasDerivAt_id t₀))
    have ht_ode := (env.hseg (par, γ φ₀) (hγ_bd φ₀)).moves t₀ (by
      exact ⟨by linarith [cyc.positive, ht0_mem.1], by linarith [cyc.positive, ht0_mem.2]⟩)
    have h1 := DFunLike.congr_fun hq_d.fderiv (deriv γ φ₀)
    have h2 := ht_d.unique ht_ode
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h1
    rw [h1, h2]
  have hlin_zero : a₁ • fderiv ℝ (fun q => ret.path (par, q) t₀) (γ φ₀) (deriv γ φ₀) +
      a₂ • sys.speed (par, ret.path (par, γ φ₀) t₀) = 0 := by
    rw [← hΦ_app, ← hv]
    change fderiv ℝ Φ (γ φ₀, t₀) (a₁ • deriv γ φ₀, a₂) = L_loc (v₁, (2 * Real.pi)⁻¹ * v₂)
    dsimp only [L_loc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply, add_apply, smul_apply]
    congr 1
    apply Prod.ext
    · change (a₁ : ℝ) • deriv γ φ₀ = ((ψ_dθ * v₁ + ψ_du * ((2 * Real.pi)⁻¹ * v₂)) : ℝ) • deriv γ φ₀
      congr 1; simp only [a₁, div_eq_mul_inv]; ring
    · change a₂ = t_dθ * v₁ + t_du * ((2 * Real.pi)⁻¹ * v₂)
      simp only [a₂, div_eq_mul_inv]; ring
  have hnear_q : ∀ᶠ q in 𝓝 (γ φ₀), ‖(par, q)‖ ≤ env.r_env := by
    have hmem : (par, γ φ₀) ∈ Metric.ball (0 : Input) env.r_env := by
      rw [Metric.mem_ball, dist_zero_right]; exact hγ_lt φ₀
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds hmem)] with q hq
    exact (by simpa [Metric.mem_ball, dist_zero_right] using hq : ‖(par, q)‖ < env.r_env).le
  have hode_ev : ∀ᶠ q in 𝓝 (γ φ₀), ∀ t ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2),
      HasDerivAt (ret.path (par, q)) (sys.speed (par, ret.path (par, q) t)) t := by
    filter_upwards [hnear_q] with q hq t ht
    exact (env.hseg (par, q) hq).moves t
      ⟨by linarith [cyc.positive, ht.1], by linarith [cyc.positive, ht.2]⟩
  have hstart_ev : ∀ᶠ q in 𝓝 (γ φ₀), ret.path (par, q) 0 = chart.embed (par.1, q) := by
    filter_upwards [hnear_q] with q hq
    exact (env.hseg (par, q) hq).start
  have ⟨ha1, ha2⟩ := ret_path_tangent_linIndep ret (env.hseg (par, γ φ₀) (hγ_bd φ₀))
    (fun t ht => env.hpath_cd (par, γ φ₀) (hγ_bd φ₀) t (hwin_sub ht))
    hstart_ev hode_ev
    (by rw [(env.hseg (par, γ φ₀) (hγ_bd φ₀)).start]; exact env.hcut_cd (par, γ φ₀) (hγ_bd φ₀))
    (by rw [(env.hseg (par, γ φ₀) (hγ_bd φ₀)).start]; exact env.hread_cd (par, γ φ₀) (hγ_bd φ₀))
    (env.hemb_cd (par, γ φ₀) (hγ_bd φ₀))
    (env.honCut_ev (par, γ φ₀) (hγ_bd φ₀))
    (env.hleft_ev (par, γ φ₀) (hγ_bd φ₀))
    (by rw [(env.hseg (par, γ φ₀) (hγ_bd φ₀)).start]; exact env.htrans (par, γ φ₀) (hγ_bd φ₀))
    (hγ_dn φ₀) ht0_mem hlin_zero
  have hψ_dθ_pos : 1 / 2 ≤ ψ_dθ := by
    have h0 : 0 ≤ suspChi1 u₀ := Real.smoothTransition.nonneg _
    have h1 : suspChi1 u₀ ≤ 1 := Real.smoothTransition.le_one _
    dsimp only [ψ_dθ]; nlinarith [hΘ_ge φ₀, hΘ_ge θ₀]
  have ht_du_pos : cyc.period / 4 ≤ t_du := by
    dsimp only [t_du]
    linarith [mul_nonneg (suspChi2_deriv_nonneg u₀) (sub_pos.mpr (hτ_gt θ₀)).le]
  have hv12 : v₁ = 0 ∧ v₂ / (2 * Real.pi) = 0 := by
    by_cases hle : u₀ ≤ 1 / 2
    · have ht0' : t_dθ = 0 := by dsimp only [t_dθ]; rw [suspChi2_zero hle, zero_mul]
      have h2' : v₂ / (2 * Real.pi) = 0 := by
        dsimp only [a₂] at ha2; rw [ht0', zero_mul, zero_add] at ha2
        exact (mul_eq_zero.mp ha2).resolve_left (by linarith)
      have h1' : v₁ = 0 := by
        dsimp only [a₁] at ha1; rw [h2', mul_zero, add_zero] at ha1
        exact (mul_eq_zero.mp ha1).resolve_left (by linarith)
      exact ⟨h1', h2'⟩
    · push Not at hle
      have hψ0' : ψ_du = 0 := by dsimp only [ψ_du]; rw [suspChi1_deriv_zero hle.le, zero_mul]
      have h1' : v₁ = 0 := by
        dsimp only [a₁] at ha1; rw [hψ0', zero_mul, add_zero] at ha1
        exact (mul_eq_zero.mp ha1).resolve_left (by linarith)
      have h2' : v₂ / (2 * Real.pi) = 0 := by
        dsimp only [a₂] at ha2; rw [h1', mul_zero, zero_add] at ha2
        exact (mul_eq_zero.mp ha2).resolve_left (by linarith)
      exact ⟨h1', h2'⟩
  exact Prod.ext hv12.1 (by have := div_eq_zero_iff.mp hv12.2; exact this.resolve_right h2pi.ne')


/-! ### Section 5: Range, global orbits, invariance, section, periodic and dense orbits -/

private lemma susp_range {sys : System} {cyc : Cycle sys} {chart : Chart}
    {ret : Return cyc chart} (env : LocalSuspEnv ret) {par : Params} {γ : ℝ → Sect} {Θ : ℝ → ℝ}
    (hγ_bd : ∀ θ, ‖(par, γ θ)‖ ≤ env.r_env)
    (hγ_inv : ∀ θ, step ret.K par (γ θ) = γ (Θ θ))
    (hΘ_cd : ContDiff ℝ 2 Θ) (hΘ_ge : ∀ θ, 1 / 2 ≤ deriv Θ θ) :
    range (suspParam ret par γ Θ) = ⋃ θ : ℝ, ret.support (par, γ θ) := by
  have hT_pos : 0 < cyc.period / 4 := by linarith [cyc.positive]
  let τ : ℝ → ℝ := fun θ => ret.duration (par, γ θ)
  have hτ_bd : ∀ θ, 3 * cyc.period / 4 < τ θ ∧ τ θ < 5 * cyc.period / 4 :=
    fun θ => env.hdur_bd (par, γ θ) (hγ_bd θ)
  have hτ_gt : ∀ θ, cyc.period / 4 < τ θ := fun θ => by linarith [(hτ_bd θ).1, cyc.positive]
  apply Subset.antisymm
  · rintro _ ⟨⟨θ, s⟩, rfl⟩
    let u := Int.fract (s / (2 * Real.pi))
    have ht_b := suspTime_bounds_Ico hT_pos hτ_gt θ (Int.fract_nonneg (s / (2 * Real.pi)))
      (Int.fract_lt_one (s / (2 * Real.pi)))
    by_cases hu : u ≤ 1 / 2
    · have ht_half : suspTime τ (cyc.period / 4) (θ, u) ≤ cyc.period / 4 / 2 := by
        unfold suspTime; rw [suspChi2_zero hu]; nlinarith
      refine mem_iUnion.mpr ⟨suspPsi Θ (θ, u), suspTime τ (cyc.period / 4) (θ, u),
        ⟨ht_b.1, by linarith [(hτ_bd (suspPsi Θ (θ, u))).1, cyc.positive]⟩, rfl⟩
    · push Not at hu
      have hpsi : suspPsi Θ (θ, u) = θ := by unfold suspPsi; rw [suspChi1_one hu.le]; ring
      refine mem_iUnion.mpr ⟨θ, suspTime τ (cyc.period / 4) (θ, u), ⟨ht_b.1, ht_b.2.le⟩, ?_⟩
      unfold suspParam suspLoc; rw [hpsi]
  · intro state hstate
    obtain ⟨φ, t₀, ⟨ht0_ge, ht0_le⟩, rfl⟩ := mem_iUnion.mp hstate
    by_cases ht_end : t₀ = τ φ
    · refine ⟨(φ, 0), ?_⟩
      unfold suspParam suspLoc suspPsi suspTime
      simp only [zero_div, Int.fract_zero, suspChi1_zero (by norm_num : (0 : ℝ) ≤ 1 / 4),
        suspChi2_zero (by norm_num : (0 : ℝ) ≤ 1 / 2), sub_zero, one_mul, zero_mul, add_zero,
        mul_zero]
      rw [ht_end, env.hland (par, γ φ) (hγ_bd φ), Chart.exit, hγ_inv,
          (env.hseg (par, γ (Θ φ)) (hγ_bd (Θ φ))).start, Chart.launch]
    · have ht0_lt : t₀ < τ φ := lt_of_le_of_ne ht0_le ht_end
      by_cases ht_half : t₀ ≤ cyc.period / 4 / 2
      · let u := t₀ / (cyc.period / 4)
        have hu_ge : 0 ≤ u := div_nonneg ht0_ge hT_pos.le
        have hu_le : u ≤ 1 / 2 := (div_le_iff₀ hT_pos).mpr (by linarith)
        have hpsi_bij := smooth_bijective_of_deriv_ge (by norm_num)
          (((hΘ_cd.differentiable (by simp)).const_mul (1 - suspChi1 u)).add
            (differentiable_id.const_mul (suspChi1 u)))
          (fun θ => suspPsi_deriv_theta (hΘ_cd.differentiable (by simp)) hΘ_ge θ u)
        obtain ⟨θ, hθ⟩ := hpsi_bij.2 φ
        refine ⟨(θ, u * (2 * Real.pi)), ?_⟩
        unfold suspParam
        have hf : Int.fract (u * (2 * Real.pi) / (2 * Real.pi)) = u := by
          rw [mul_div_cancel_right₀ _ Real.two_pi_pos.ne', Int.fract_eq_self]
          exact ⟨hu_ge, by linarith⟩
        rw [hf]; unfold suspLoc
        change ret.path (par, γ (suspPsi Θ (θ, u))) (suspTime τ (cyc.period / 4) (θ, u)) = _
        have hθ' : suspPsi Θ (θ, u) = φ := hθ
        rw [hθ']
        congr 1; unfold suspTime; rw [suspChi2_zero hu_le]; simp [u, mul_div_cancel₀ _ hT_pos.ne']
      · push Not at ht_half
        have hcont : Continuous (fun u => suspTime τ (cyc.period / 4) (φ, u)) := by
          unfold suspTime
          exact (continuous_const.mul continuous_id).add
            (suspChi2_contDiff.continuous.mul (continuous_const : Continuous fun _ : ℝ => τ φ - cyc.period / 4))
        have hval_half : suspTime τ (cyc.period / 4) (φ, 1 / 2) = cyc.period / 4 / 2 := by
          unfold suspTime; rw [suspChi2_zero le_rfl]; ring
        have hval_one : suspTime τ (cyc.period / 4) (φ, 1) = τ φ := by
          unfold suspTime; rw [suspChi2_one (by norm_num : (3 : ℝ) / 4 ≤ 1)]; ring
        obtain ⟨u, ⟨hu_ge, hu_le⟩, hu_eq⟩ := intermediate_value_Icc
          (by norm_num : (1 : ℝ) / 2 ≤ 1) hcont.continuousOn
          (show t₀ ∈ Icc (suspTime τ (cyc.period / 4) (φ, 1 / 2)) (suspTime τ (cyc.period / 4) (φ, 1)) from
            ⟨by linarith [hval_half], by linarith [hval_one, ht0_lt]⟩)
        have hu_eq' : suspTime τ (cyc.period / 4) (φ, u) = t₀ := hu_eq
        have hu_lt : u < 1 := lt_of_le_of_ne hu_le (fun h => by
          rw [h, hval_one] at hu_eq'; exact ht_end hu_eq'.symm)
        refine ⟨(φ, u * (2 * Real.pi)), ?_⟩
        unfold suspParam
        have hf : Int.fract (u * (2 * Real.pi) / (2 * Real.pi)) = u := by
          rw [mul_div_cancel_right₀ _ Real.two_pi_pos.ne', Int.fract_eq_self]
          exact ⟨by linarith, hu_lt⟩
        rw [hf]; unfold suspLoc
        change ret.path (par, γ (suspPsi Θ (φ, u))) (suspTime τ (cyc.period / 4) (φ, u)) = _
        have hpsi : suspPsi Θ (φ, u) = φ := by unfold suspPsi; rw [suspChi1_one hu_ge]; ring
        rw [hpsi, hu_eq']

private lemma susp_global_orbit {sys : System} {cyc : Cycle sys} {chart : Chart}
    {ret : Return cyc chart} (env : LocalSuspEnv ret) {par : Params} {γ : ℝ → Sect} {Θ : ℝ → ℝ}
    (hγ_bd : ∀ θ, ‖(par, γ θ)‖ ≤ env.r_env)
    (hγ_inv : ∀ θ, step ret.K par (γ θ) = γ (Θ θ))
    (hΘ_cd : ContDiff ℝ 2 Θ) (hΘ_ge : ∀ θ, 1 / 2 ≤ deriv Θ θ) (θ₀ : ℝ) :
    ∃ (angleSeq : ℤ → ℝ) (hitTime : ℤ → ℝ) (orb : ℝ → State),
      angleSeq 0 = θ₀ ∧
      (∀ n : ℤ, angleSeq (n + 1) = Θ (angleSeq n)) ∧
      (∀ n : ℕ, γ (angleSeq n) = (step ret.K par)^[n] (γ θ₀)) ∧
      hitTime 0 = 0 ∧
      (∀ n : ℤ, hitTime (n + 1) = hitTime n + ret.duration (par, γ (angleSeq n))) ∧
      StrictMono hitTime ∧
      SolutionOf sys par orb ∧
      orb 0 = chart.embed (par.1, γ θ₀) ∧
      (∀ n : ℤ, ∀ s ∈ Icc 0 (ret.duration (par, γ (angleSeq n))),
        orb (hitTime n + s) = ret.path (par, γ (angleSeq n)) s) ∧
      (∀ n : ℤ, orb (hitTime n) = chart.embed (par.1, γ (angleSeq n))) ∧
      range orb ⊆ ⋃ θ : ℝ, ret.support (par, γ θ) := by
  let e : Equiv.Perm ℝ := Equiv.ofBijective Θ
    (smooth_bijective_of_deriv_ge (by norm_num) (hΘ_cd.differentiable (by simp)) hΘ_ge)
  let angleSeq : ℤ → ℝ := fun n => (e ^ n) θ₀
  have hang0 : angleSeq 0 = θ₀ := rfl
  have hang_step : ∀ n : ℤ, angleSeq (n + 1) = Θ (angleSeq n) := fun n => by
    change (e ^ (n + 1)) θ₀ = e ((e ^ n) θ₀)
    rw [add_comm, zpow_one_add]; rfl
  have hang_iter : ∀ n : ℕ, γ (angleSeq n) = (step ret.K par)^[n] (γ θ₀) := by
    intro n; induction n with
    | zero => simp [hang0]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih, hγ_inv]
      congr 1
      have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
      rw [this, hang_step]
  let τ : ℤ → ℝ := fun n => ret.duration (par, γ (angleSeq n))
  have hτ_bd : ∀ n : ℤ, 3 * cyc.period / 4 < τ n ∧ τ n < 5 * cyc.period / 4 :=
    fun n => env.hdur_bd (par, γ (angleSeq n)) (hγ_bd _)
  let hitTime : ℤ → ℝ := fun n =>
    match n with
    | Int.ofNat k => ∑ i ∈ Finset.range k, τ (i : ℤ)
    | Int.negSucc k => - ∑ i ∈ Finset.range (k + 1), τ (-((i + 1 : ℕ) : ℤ))
  have hh0 : hitTime 0 = 0 := by simp [hitTime]
  have hh_step : ∀ n : ℤ, hitTime (n + 1) = hitTime n + τ n := by
    intro n
    cases n with
    | ofNat k =>
      change ∑ i ∈ Finset.range (k + 1), τ (i : ℤ) = (∑ i ∈ Finset.range k, τ (i : ℤ)) + τ (k : ℤ)
      exact Finset.sum_range_succ _ k
    | negSucc k =>
      cases k with
      | zero =>
        change (0 : ℝ) = - (∑ i ∈ Finset.range 1, τ (-((i + 1 : ℕ) : ℤ))) + τ (-1)
        simp
      | succ k =>
        have h1 : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
        rw [h1]
        change -(∑ i ∈ Finset.range (k + 1), τ (-((i + 1 : ℕ) : ℤ))) =
          -(∑ i ∈ Finset.range (k + 2), τ (-((i + 1 : ℕ) : ℤ))) + τ (-(k + 2 : ℕ))
        rw [Finset.sum_range_succ (fun i => τ (-((i + 1 : ℕ) : ℤ))) (k + 1)]
        push_cast; ring
  have hh_mono : StrictMono hitTime := by
    refine strictMono_int_of_lt_succ fun n => ?_
    rw [hh_step]; linarith [(hτ_bd n).1, cyc.positive]
  have hh_unbdd : ∀ t : ℝ, ∃ n : ℤ, hitTime n ≤ t ∧ t < hitTime (n + 1) := by
    intro t
    have hstep_ge : 0 < 3 * cyc.period / 4 := by linarith [cyc.positive]
    have hpos : ∀ k : ℕ, (k : ℝ) * (3 * cyc.period / 4) ≤ hitTime k := by
      intro k; induction k with
      | zero => simp [hh0]
      | succ k ih =>
        have hst := hh_step (k : ℤ)
        rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl, hst]
        push_cast; linarith [(hτ_bd k).1]
    have hneg : ∀ k : ℕ, hitTime (-(k : ℤ)) ≤ -((k : ℝ) * (3 * cyc.period / 4)) := by
      intro k; induction k with
      | zero => simp [hh0]
      | succ k ih =>
        have hst := hh_step (-((k + 1 : ℕ) : ℤ))
        have hidx_eq : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
        rw [hidx_eq] at hst
        have hτ1 : 3 * cyc.period / 4 < τ (-((k + 1 : ℕ) : ℤ)) := (hτ_bd (-((k + 1 : ℕ) : ℤ))).1
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hcast]; linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (|t| / (3 * cyc.period / 4))
    have hK_mul : |t| < (K : ℝ) * (3 * cyc.period / 4) := (div_lt_iff₀ hstep_ge).mp hK
    have hlo : hitTime (-(K : ℤ)) ≤ t := by linarith [hneg K, neg_abs_le t]
    have hhi : t < hitTime (K : ℤ) := by linarith [hpos K, le_abs_self t]
    have hfind : ∃ m : ℕ, t < hitTime (-(K : ℤ) + (m : ℤ)) := ⟨2 * K, by
      have : -(K : ℤ) + ((2 * K : ℕ) : ℤ) = (K : ℤ) := by omega
      rwa [this]⟩
    let m := Nat.find hfind
    have hm_spec : t < hitTime (-(K : ℤ) + (m : ℤ)) := Nat.find_spec hfind
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_spec; simp at hm_spec; linarith
    refine ⟨-(K : ℤ) + ((m - 1 : ℕ) : ℤ), ?_, ?_⟩
    · have := Nat.find_min hfind (show m - 1 < m by omega); linarith
    · have heq_idx : -(K : ℤ) + ((m - 1 : ℕ) : ℤ) + 1 = -(K : ℤ) + (m : ℤ) := by omega
      rwa [heq_idx]
  have hh_uniq : ∀ t : ℝ, ∀ n₁ n₂ : ℤ,
      hitTime n₁ ≤ t → t < hitTime (n₁ + 1) →
      hitTime n₂ ≤ t → t < hitTime (n₂ + 1) → n₁ = n₂ := by
    intro t n₁ n₂ h1l h1r h2l h2r
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hh_mono.monotone (show n₁ + 1 ≤ n₂ by omega); linarith
    · have := hh_mono.monotone (show n₂ + 1 ≤ n₁ by omega); linarith
  let idx : ℝ → ℤ := fun t => Classical.choose (hh_unbdd t)
  have hidx_spec : ∀ t, hitTime (idx t) ≤ t ∧ t < hitTime (idx t + 1) :=
    fun t => Classical.choose_spec (hh_unbdd t)
  have hidx_eq : ∀ t n, hitTime n ≤ t → t < hitTime (n + 1) → idx t = n :=
    fun t n hl hr => hh_uniq t _ _ (hidx_spec t).1 (hidx_spec t).2 hl hr
  let orb : ℝ → State := fun t => ret.path (par, γ (angleSeq (idx t))) (t - hitTime (idx t))
  have horb_on : ∀ n : ℤ, ∀ s ∈ Icc 0 (τ n), orb (hitTime n + s) = ret.path (par, γ (angleSeq n)) s := by
    intro n s ⟨hs0, hs1⟩
    rcases hs1.lt_or_eq with hlt | rfl
    · have hi : idx (hitTime n + s) = n :=
        hidx_eq _ n (by linarith) (by rw [hh_step]; linarith)
      simp only [orb, hi]; ring_nf
    · have hi : idx (hitTime n + τ n) = n + 1 :=
        hidx_eq _ (n + 1) (by rw [hh_step]) (by rw [hh_step, hh_step]; linarith [(hτ_bd (n + 1)).1, cyc.positive])
      change ret.path (par, γ (angleSeq (idx (hitTime n + τ n))))
        (hitTime n + τ n - hitTime (idx (hitTime n + τ n))) = ret.path (par, γ (angleSeq n)) (τ n)
      rw [hi, ← hh_step n, sub_self,
          (env.hseg (par, γ (angleSeq (n + 1))) (hγ_bd _)).start,
          env.hland (par, γ (angleSeq n)) (hγ_bd _)]
      simp [Chart.exit, Chart.launch, hγ_inv, hang_step]
  have horb_sol : SolutionOf sys par orb := by
    intro t
    let n := idx t
    have ⟨htl, htr⟩ := hidx_spec t
    have hwin_n : ∀ s ∈ Ioo (-cyc.period / 4) (τ n + cyc.period / 4), s ∈ cyc.window :=
      fun s hs => ⟨by linarith [cyc.positive, hs.1], by linarith [cyc.positive, hs.2, (hτ_bd n).2]⟩
    have hseg_n := env.hseg (par, γ (angleSeq n)) (hγ_bd _)
    by_cases hlt : hitTime n < t
    · have hev : orb =ᶠ[𝓝 t] fun r => ret.path (par, γ (angleSeq n)) (r - hitTime n) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hlt, htr⟩] with r hr
        have hi : idx r = n := hidx_eq r n hr.1.le hr.2
        simp only [orb, hi]
      have hs_mem : t - hitTime n ∈ cyc.window :=
        hwin_n _ ⟨by linarith [cyc.positive], by rw [hh_step] at htr; linarith [cyc.positive]⟩
      refine ⟨?_, ?_⟩
      · change (par, ret.path (par, γ (angleSeq (idx t))) (t - hitTime (idx t))) ∈ sys.dom
        exact (hseg_n.inside _ hs_mem).1
      · have hd := (hseg_n.moves _ hs_mem).comp_sub_const t (hitTime n)
        exact hd.congr_of_eventuallyEq hev
    · have ht_eq : t = hitTime n := le_antisymm (not_lt.mp hlt) htl
      have hev : orb =ᶠ[𝓝 t] fun r => ret.path (par, γ (angleSeq n)) (r - hitTime n) := by
        rw [ht_eq]
        have hopen : Ioo (hitTime n - cyc.period / 4) (hitTime (n + 1)) ∈ 𝓝 (hitTime n) :=
          isOpen_Ioo.mem_nhds ⟨by linarith [cyc.positive], by rw [hh_step]; linarith [(hτ_bd n).1, cyc.positive]⟩
        filter_upwards [hopen] with r hr
        by_cases hge : hitTime n ≤ r
        · have hi : idx r = n := hidx_eq r n hge hr.2
          simp only [orb, hi]
        · push Not at hge
          have hlo : hitTime (n - 1) ≤ r := by
            have := hh_step (n - 1); simp only [sub_add_cancel] at this
            linarith [(hτ_bd (n - 1)).1, hr.1]
          have hi : idx r = n - 1 := hidx_eq r (n - 1) hlo (by simpa using hge)
          simp only [orb, hi]
          have hst : hitTime n = hitTime (n - 1) + τ (n - 1) := by
            have := hh_step (n - 1); rwa [sub_add_cancel] at this
          have hsm := env.semigroup (hγ_bd (angleSeq (n - 1)))
            (by rw [hγ_inv, ← hang_step]; exact hγ_bd _)
            (s := r - hitTime n) ⟨by linarith [hr.1], by linarith [cyc.positive]⟩
          have hang_n : Θ (angleSeq (n - 1)) = angleSeq n := by
            have := hang_step (n - 1); rw [sub_add_cancel] at this; exact this.symm
          rw [hγ_inv, hang_n] at hsm
          have htime_eq : ret.duration (par, γ (angleSeq (n - 1))) + (r - hitTime n) =
              r - hitTime (n - 1) := by dsimp only [τ] at hst; linarith
          rwa [htime_eq] at hsm
      have hsub_t : t - hitTime n = 0 := by linarith
      refine ⟨?_, ?_⟩
      · have hi : idx t = n := rfl
        change (par, ret.path (par, γ (angleSeq n)) (t - hitTime n)) ∈ sys.dom
        rw [hsub_t]; exact (hseg_n.inside 0 cyc.zero_mem).1
      · have hd : HasDerivAt (fun r => ret.path (par, γ (angleSeq n)) (r - hitTime n))
            (sys.speed (par, ret.path (par, γ (angleSeq n)) (t - hitTime n))) t :=
          (hseg_n.moves _ (by rw [hsub_t]; exact cyc.zero_mem)).comp_sub_const t (hitTime n)
        exact (hd.congr_of_eventuallyEq hev).congr_deriv (by
          simp only [orb, n])
  refine ⟨angleSeq, hitTime, orb, hang0, hang_step, hang_iter, hh0, hh_step, hh_mono, horb_sol, ?_, horb_on, ?_, ?_⟩
  · have h := horb_on 0 0 ⟨le_rfl, by linarith [(hτ_bd 0).1, cyc.positive]⟩
    rw [hh0, add_zero, (env.hseg (par, γ (angleSeq 0)) (hγ_bd _)).start, hang0] at h
    exact h
  · intro n
    have h := horb_on n 0 ⟨le_rfl, by linarith [(hτ_bd n).1, cyc.positive]⟩
    rw [add_zero, (env.hseg (par, γ (angleSeq n)) (hγ_bd _)).start] at h
    exact h
  · rintro _ ⟨t, rfl⟩
    let n := idx t
    have ⟨htl, htr⟩ := hidx_spec t
    refine mem_iUnion.mpr ⟨angleSeq n, t - hitTime n, ⟨by linarith, ?_⟩, rfl⟩
    rw [hh_step] at htr; linarith

private lemma susp_traceSet {sys : System} {cyc : Cycle sys} {chart : Chart}
    {ret : Return cyc chart} (env : LocalSuspEnv ret) {par : Params} {γ : ℝ → Sect} {Θ : ℝ → ℝ}
    (hγ_bd : ∀ θ, ‖(par, γ θ)‖ ≤ env.r_env)
    (hγ_inv : ∀ θ, step ret.K par (γ θ) = γ (Θ θ))
    (hpar_sec : ∀ q : Sect, ‖q‖ ≤ env.rad →
      chart.cut (chart.embed (par.1, q)) = 0 ∧
      chart.read (par.1, chart.embed (par.1, q)) = q ∧
      dist (chart.embed (par.1, q)) (cyc.ref 0) < ret.radius) :
    traceSet chart par env.rad (⋃ θ : ℝ, ret.support (par, γ θ)) = range γ := by
  have hq_rad : ∀ θ, ‖γ θ‖ ≤ env.rad := fun θ =>
    le_trans (show ‖γ θ‖ ≤ ‖(par, γ θ)‖ from le_max_right _ _) ((hγ_bd θ).trans env.hr_env_le_rad)
  apply Subset.antisymm
  · rintro q ⟨hq_ball, hq_in⟩
    have hqr : ‖q‖ ≤ env.rad := mem_closedBall_zero_iff.mp hq_ball
    obtain ⟨φ, t₀, ⟨ht0, ht1⟩, heq⟩ := mem_iUnion.mp hq_in
    have hsec_q := hpar_sec q hqr
    have hcut_eq : chart.cut (ret.path (par, γ φ) t₀) = 0 := by rw [heq]; exact hsec_q.1
    have hfirst := env.hfirst (par, γ φ) (hγ_bd φ)
    rcases ht0.eq_or_lt with rfl | hpos
    · rw [(env.hseg (par, γ φ) (hγ_bd φ)).start, Chart.launch] at heq
      have hr := congrArg (fun st => chart.read (par.1, st)) heq
      rw [(hpar_sec (γ φ) (hq_rad φ)).2.1, hsec_q.2.1] at hr
      exact ⟨φ, hr⟩
    · rcases ht1.eq_or_lt with rfl | hlt
      · rw [env.hland (par, γ φ) (hγ_bd φ), Chart.exit, hγ_inv] at heq
        have hr := congrArg (fun st => chart.read (par.1, st)) heq
        rw [(hpar_sec (γ (Θ φ)) (hq_rad (Θ φ))).2.1, hsec_q.2.1] at hr
        exact ⟨Θ φ, hr⟩
      · exfalso
        have hge := hfirst.2.2.2 t₀ ⟨hpos, hlt⟩ hcut_eq
        rw [heq] at hge
        exact not_lt_of_ge hge hsec_q.2.2
  · rintro _ ⟨θ, rfl⟩
    refine ⟨mem_closedBall_zero_iff.mpr (hq_rad θ), mem_iUnion.mpr ⟨θ, 0,
      ⟨le_rfl, (env.hfirst (par, γ θ) (hγ_bd θ)).1.le⟩, ?_⟩⟩
    exact (env.hseg (par, γ θ) (hγ_bd θ)).start

/-! ### Section 6: Normal hyperbolicity, `WedgeTorusData`, and `SimpleII.wedgeTori` -/

private theorem boxMap_fixedGraph_norm_le (M : BoxMap) :
    ∀ θ, ‖M.fixedGraph θ‖ ≤ 1 / 100 := by
  let h := M.fixedGraph
  have hh := M.fixedGraph_mem
  have hb := M.b_le_ν_div100
  have hν := M.hν_pos
  have hν2 := M.hν_lt
  have hΘ_bij := smooth_bijective_of_deriv_ge (by linarith [M.b_lt_inv200])
    (M.theta_fixedGraph_contDiff.1.differentiable (by simp)) M.theta_fixedGraph_contDiff.2
  have hcoord : ∀ (d : ℝ) (hd_pos : 0 < d) (isStab : Bool)
      (hstab : if isStab then d ≤ 1 - M.ν else d⁻¹ ≤ 1 - M.ν)
      (c : ℝ → ℝ) (e : ℝ → ℝ)
      (hc_bd : ∀ θ, |c θ| ≤ 1) (he_bd : ∀ θ, |e θ| ≤ M.b)
      (hrel : ∀ θ, c (M.theta M.fixedGraph θ) = d * c θ + e θ),
      ∀ θ, |c θ| ≤ 1 / 100 := by
    intro d hd_pos isStab hstab c e hc_bd he_bd hrel
    have hbdd : BddAbove (range fun θ => |c θ|) := ⟨1, by rintro _ ⟨θ, rfl⟩; exact hc_bd θ⟩
    let S := ⨆ θ, |c θ|
    have hS_ge : ∀ θ, |c θ| ≤ S := fun θ => le_ciSup hbdd θ
    have hS_nn : 0 ≤ S := le_trans (abs_nonneg (c 0)) (hS_ge 0)
    have hS_le : S ≤ (1 - M.ν) * S + M.ν / 100 := by
      refine ciSup_le fun φ => ?_
      cases isStab with
      | true =>
        have hd_le : d ≤ 1 - M.ν := by simpa using hstab
        obtain ⟨θ, rfl⟩ := hΘ_bij.2 φ
        rw [hrel θ]
        calc |d * c θ + e θ| ≤ d * |c θ| + |e θ| := by
              have := abs_add_le (d * c θ) (e θ); rwa [abs_mul, abs_of_pos hd_pos] at this
          _ ≤ (1 - M.ν) * S + M.ν / 100 :=
              add_le_add (mul_le_mul hd_le (hS_ge θ) (abs_nonneg _) (by linarith)) (le_trans (he_bd θ) hb)
      | false =>
        have hdi_le : d⁻¹ ≤ 1 - M.ν := by simpa using hstab
        have hce : c φ = d⁻¹ * (c (M.theta M.fixedGraph φ) - e φ) := by
          have := hrel φ; field_simp [hd_pos.ne']; linarith
        rw [hce, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
        calc d⁻¹ * |c (M.theta M.fixedGraph φ) - e φ|
            ≤ (1 - M.ν) * (|c (M.theta M.fixedGraph φ)| + |e φ|) :=
              mul_le_mul hdi_le (abs_sub _ _) (abs_nonneg _) (by linarith)
          _ ≤ (1 - M.ν) * (S + M.ν / 100) :=
              mul_le_mul_of_nonneg_left (add_le_add (hS_ge _) (le_trans (he_bd _) hb)) (by linarith)
          _ ≤ (1 - M.ν) * S + M.ν / 100 := by nlinarith
    have hS_bd : S ≤ 1 / 100 := by nlinarith
    exact fun θ => le_trans (hS_ge θ) hS_bd
  intro θ
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · exact hcoord M.d₁ M.d₁_pos M.isStable₁ M.hstab₁ (fun x => (h x).1) (fun x => (M.g₁ (x, h x)).1)
      (fun x => le_trans (le_max_left _ _) (by simpa [Prod.norm_def] using hh.2.1 x))
      (fun x => le_trans (le_max_left _ _) (by
        simpa [Prod.norm_def, norm_iteratedFDeriv_zero] using M.hg₁_bd 0 (by omega) (x, h x) (hh.2.1 x)))
      (fun x => by
        have := congrArg (fun q => q.2.1) (M.fixedGraph_invariant x)
        simp only [BoxMap.step] at this; linarith) θ
  · exact hcoord M.d₂ M.d₂_pos M.isStable₂ M.hstab₂ (fun x => (h x).2) (fun x => (M.g₁ (x, h x)).2)
      (fun x => le_trans (le_max_right _ _) (by simpa [Prod.norm_def] using hh.2.1 x))
      (fun x => le_trans (le_max_right _ _) (by
        simpa [Prod.norm_def, norm_iteratedFDeriv_zero] using M.hg₁_bd 0 (by omega) (x, h x) (hh.2.1 x)))
      (fun x => by
        have := congrArg (fun q => q.2.2) (M.fixedGraph_invariant x)
        simp only [BoxMap.step] at this; linarith) θ

private lemma susp_periodic_and_dense {sys : System} {cyc : Cycle sys} {chart : Chart}
    {ret : Return cyc chart} (env : LocalSuspEnv ret) {par : Params} {γ : ℝ → Sect} {Θ : ℝ → ℝ}
    (hγ_bd : ∀ θ, ‖(par, γ θ)‖ ≤ env.r_env)
    (hγ_inv : ∀ θ, step ret.K par (γ θ) = γ (Θ θ))
    (hΘ_cd : ContDiff ℝ 2 Θ) (hΘ_ge : ∀ θ, 1 / 2 ≤ deriv Θ θ)
    (hpar_sec : ∀ q : Sect, ‖q‖ ≤ env.rad →
      chart.cut (chart.embed (par.1, q)) = 0 ∧
      chart.read (par.1, chart.embed (par.1, q)) = q ∧
      dist (chart.embed (par.1, q)) (cyc.ref 0) < ret.radius) :
    (∀ n : ℕ, 0 < n → ∀ θ₀ : ℝ, (step ret.K par)^[n] (γ θ₀) = γ θ₀ →
      ∃ state ∈ ⋃ θ : ℝ, ret.support (par, γ θ), ∃ T > 0, ∃ sup : Set State,
        sup ⊆ (⋃ θ : ℝ, ret.support (par, γ θ)) ∧ PeriodicAt sys par state T sup) ∧
    ((∀ θ₀ θ₁ ε_s : ℝ, 0 < ε_s → ∃ n : ℕ, dist ((step ret.K par)^[n] (γ θ₀)) (γ θ₁) < ε_s) →
      ∀ state ∈ ⋃ θ : ℝ, ret.support (par, γ θ), ∀ orb : ℝ → State,
        SolutionOf sys par orb → orb 0 = state →
        (⋃ θ : ℝ, ret.support (par, γ θ)) ⊆ closure (range orb)) := by
  have hq_rad : ∀ θ, ‖γ θ‖ ≤ env.rad := fun θ =>
    le_trans (show ‖γ θ‖ ≤ ‖(par, γ θ)‖ from le_max_right _ _) ((hγ_bd θ).trans env.hr_env_le_rad)
  refine ⟨?_, ?_⟩
  · intro n hn θ₀ hper
    obtain ⟨angleSeq, hitTime, orb, hang0, hang_step, hang_iter, hh0, hh_step, hh_mono,
      horb_sol, horb0, horb_on, horb_hit, horb_sub⟩ :=
      susp_global_orbit env hγ_bd hγ_inv hΘ_cd hΘ_ge θ₀
    have hex : ∃ m : ℕ, 0 < m ∧ (step ret.K par)^[m] (γ θ₀) = γ θ₀ := ⟨n, hn, hper⟩
    classical
    let m := Nat.find hex
    have ⟨hm_pos, hm_per⟩ := Nat.find_spec hex
    have hgm : γ (angleSeq m) = γ θ₀ := by rw [hang_iter m, hm_per]
    have hang_per : ∀ k : ℤ, γ (angleSeq (k + (m : ℤ))) = γ (angleSeq k) := by
      intro k
      have hstep : ∀ j : ℤ, γ (angleSeq (j + 1)) = step ret.K par (γ (angleSeq j)) :=
        fun j => by rw [hang_step, hγ_inv]
      have h_inj_γ : ∀ a b : ℤ, γ (angleSeq (a + 1)) = γ (angleSeq (b + 1)) →
          γ (angleSeq a) = γ (angleSeq b) := by
        intro a b heq
        have : ∀ a b : ℤ, γ (angleSeq (a + 1)) = γ (angleSeq (b + 1)) →
            γ (angleSeq a) = γ (angleSeq b) := fun a b heq => by
          have hstep_inj : ∀ θ₁ θ₂ : ℝ, step ret.K par (γ θ₁) = step ret.K par (γ θ₂) → γ θ₁ = γ θ₂ := by
            intro θ₁ θ₂ hst
            have h1l := env.hland (par, γ θ₁) (hγ_bd θ₁)
            have h2l := env.hland (par, γ θ₂) (hγ_bd θ₂)
            have hτ_eq : ret.path (par, γ θ₁) (ret.duration (par, γ θ₁)) =
                ret.path (par, γ θ₂) (ret.duration (par, γ θ₂)) := by
              rw [h1l, h2l, Chart.exit, Chart.exit, hst]
            have hmax : ∀ {a b : ℝ},
                ret.duration (par, γ a) ≤ ret.duration (par, γ b) →
                ret.path (par, γ a) (ret.duration (par, γ a)) =
                  ret.path (par, γ b) (ret.duration (par, γ b)) →
                γ a = γ b := by
              intro a b hle heq'
              have hsa := env.hseg (par, γ a) (hγ_bd a)
              have hsb := env.hseg (par, γ b) (hγ_bd b)
              have hda := env.hdur_bd (par, γ a) (hγ_bd a)
              have hdb := env.hdur_bd (par, γ b) (hγ_bd b)
              have hlo : Ioo (-cyc.period / 4) (ret.duration (par, γ a) + cyc.period / 4) ⊆ cyc.window :=
                fun s hs => ⟨by linarith [cyc.positive, hs.1], by linarith [cyc.positive, hs.2, hda.2]⟩
              have hsh : ∀ s ∈ Ioo (-cyc.period / 4) (ret.duration (par, γ a) + cyc.period / 4),
                  s + (ret.duration (par, γ b) - ret.duration (par, γ a)) ∈ cyc.window :=
                fun s hs => ⟨by linarith [cyc.positive, hs.1, hle], by linarith [cyc.positive, hs.2, hdb.2]⟩
              have hagree := trajectoryUnique isOpen_Ioo isPreconnected_Ioo
                (show ret.duration (par, γ a) ∈ Ioo (-cyc.period / 4) (ret.duration (par, γ a) + cyc.period / 4) from
                  ⟨by linarith [cyc.positive, hda.1], by linarith [cyc.positive]⟩)
                (fun s hs => sys.regular (hsa.inside s (hlo hs)).1)
                (fun s hs => hsa.moves s (hlo hs))
                (fun s hs => (hsb.moves _ (hsh s hs)).comp_add_const s _)
                (by simpa using heq')
              have h0 := hagree (show (0 : ℝ) ∈ Ioo (-cyc.period / 4) (ret.duration (par, γ a) + cyc.period / 4) from
                ⟨by linarith [cyc.positive], by linarith [cyc.positive, hda.1]⟩)
              simp only [hsa.start, Chart.launch, zero_add] at h0
              have hsec_a := hpar_sec (γ a) (hq_rad a)
              have hsec_b := hpar_sec (γ b) (hq_rad b)
              have hdiff0 : ret.duration (par, γ b) - ret.duration (par, γ a) = 0 := by
                by_contra hne
                have hpos : 0 < ret.duration (par, γ b) - ret.duration (par, γ a) :=
                  lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm hne)
                have hge := (env.hfirst (par, γ b) (hγ_bd b)).2.2.2 _ ⟨hpos, by linarith [hda.1]⟩
                  (by rw [← h0]; exact hsec_a.1)
                rw [← h0] at hge
                exact not_lt_of_ge hge hsec_a.2.2
              rw [hdiff0, hsb.start, Chart.launch] at h0
              have hr := congrArg (fun st => chart.read (par.1, st)) h0
              rwa [hsec_a.2.1, hsec_b.2.1] at hr
            rcases le_total (ret.duration (par, γ θ₁)) (ret.duration (par, γ θ₂)) with hle | hge
            · exact hmax hle hτ_eq
            · exact (hmax hge hτ_eq.symm).symm
          rw [hstep, hstep] at heq; exact hstep_inj _ _ heq
        exact this a b heq
      induction k using Int.induction_on with
      | zero => simpa [hang0] using hgm
      | succ j ih =>
        rw [show (j : ℤ) + 1 + (m : ℤ) = ((j : ℤ) + (m : ℤ)) + 1 by ring, hstep, hstep, ih]
      | pred j ih =>
        apply h_inj_γ
        rw [show -(j : ℤ) - 1 + (m : ℤ) + 1 = -(j : ℤ) + (m : ℤ) by ring, sub_add_cancel]
        exact ih
    have hT_pos : 0 < hitTime m := by
      rw [← hh0]; exact hh_mono (by exact_mod_cast hm_pos)
    have hshift_eq : orb (hitTime m) = orb 0 := by
      rw [horb_hit m, horb0, hgm]
    have hper_orb : Function.Periodic orb (hitTime m) := fun t => by
      have h := (horb_sol.shift (hitTime m)).unique horb_sol (start := 0) (by simpa using hshift_eq)
      exact congrFun h t
    have hmin_orb : ∀ t ∈ Ioo 0 (hitTime m), orb t ≠ orb 0 := by
      intro t ⟨ht0, htm⟩ heq
      have hsec0 := hpar_sec (γ θ₀) (hq_rad θ₀)
      obtain ⟨k, hk0, hkm⟩ : ∃ k : ℕ, k < m ∧ hitTime k ≤ t ∧ t < hitTime (k + 1) := by
        have hfind : ∃ j : ℕ, t < hitTime j := ⟨m, htm⟩
        let j := Nat.find hfind
        have hj_spec : t < hitTime j := Nat.find_spec hfind
        have hj_pos : 0 < j := by
          by_contra h0; push Not at h0; have : j = 0 := by omega
          rw [this, show ((0 : ℕ) : ℤ) = 0 from rfl, hh0] at hj_spec; linarith
        refine ⟨j - 1, ?_, ?_, ?_⟩
        · have hj_le : j ≤ m := Nat.find_min' hfind htm; omega
        · have := Nat.find_min hfind (show j - 1 < j by omega); linarith
        · rwa [show ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) by omega]
      let s := t - hitTime k
      have hs0 : 0 ≤ s := by linarith
      have hs1 : s < ret.duration (par, γ (angleSeq k)) := by
        have := hh_step k; linarith
      have hon := horb_on k s ⟨hs0, hs1.le⟩
      rw [show hitTime k + s = t by ring, heq, horb0] at hon
      rcases hs0.eq_or_lt with hs_z | hs_p
      · rw [← hs_z, (env.hseg (par, γ (angleSeq k)) (hγ_bd _)).start, Chart.launch] at hon
        have hr := congrArg (fun st => chart.read (par.1, st)) hon
        rw [(hpar_sec (γ (angleSeq k)) (hq_rad _)).2.1, hsec0.2.1] at hr
        have hk_pos : 0 < k := by
          by_contra h0; push Not at h0
          have hk0' : k = 0 := by omega
          have hs_eq : s = t := by dsimp only [s]; rw [hk0']; simp [hh0]
          linarith [hs_z, hs_eq]
        have := Nat.find_min hex hk0
        exact this ⟨hk_pos, by rw [← hang_iter k, hr]⟩
      · have hge := (env.hfirst (par, γ (angleSeq k)) (hγ_bd _)).2.2.2 s ⟨hs_p, hs1⟩
          (by rw [← hon]; exact hsec0.1)
        rw [← hon] at hge
        exact not_lt_of_ge hge hsec0.2.2
    refine ⟨chart.embed (par.1, γ θ₀),
      mem_iUnion.mpr ⟨θ₀, 0, ⟨le_rfl, (env.hfirst (par, γ θ₀) (hγ_bd θ₀)).1.le⟩,
        (env.hseg (par, γ θ₀) (hγ_bd θ₀)).start⟩,
      hitTime m, hT_pos, range orb, horb_sub,
      ⟨hT_pos, orb, horb_sol, horb0, hper_orb, rfl, by rwa [horb0] at hmin_orb⟩⟩
  · intro hdense state hstate orb horb_sol horb0
    obtain ⟨φ₀, t₀, ⟨ht0_ge, ht0_le⟩, hst_eq⟩ := mem_iUnion.mp hstate
    obtain ⟨angleSeq, hitTime, gorb, hang0, hang_step, hang_iter, hh0, hh_step, hh_mono,
      hgorb_sol, hgorb0, hgorb_on, hgorb_hit, hgorb_sub⟩ :=
      susp_global_orbit env hγ_bd hγ_inv hΘ_cd hΘ_ge φ₀
    have horb_eq : orb = fun t => gorb (t + t₀) := by
      apply horb_sol.unique (hgorb_sol.shift t₀) (start := 0)
      rw [horb0, zero_add, show gorb t₀ = gorb (hitTime 0 + t₀) by simp [hh0],
          hgorb_on 0 t₀ ⟨ht0_ge, by simpa [hang0] using ht0_le⟩, hang0, hst_eq]
    intro target htarget
    obtain ⟨φ₁, t₁, ⟨ht1_ge, ht1_le⟩, rfl⟩ := mem_iUnion.mp htarget
    rw [Metric.mem_closure_iff]
    intro ε_r hε_r
    have ht1_mem : t₁ ∈ Icc (-cyc.period / 2) (7 * cyc.period / 4) := by
      have hdb := env.hdur_bd (par, γ φ₁) (hγ_bd φ₁)
      exact ⟨by linarith [cyc.positive], by linarith [cyc.positive]⟩
    have hcont_q : ContinuousAt (fun q : Sect => ret.path (par, q) t₁) (γ φ₁) :=
      ContinuousAt.comp (g := fun arg : Input × ℝ => ret.path arg.1 arg.2)
        (f := fun q : Sect => ((par, q), t₁))
        (env.hpath_cd (par, γ φ₁) (hγ_bd φ₁) t₁ ht1_mem).continuousAt
        ((continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const)
    obtain ⟨σ, hσ, hq_close⟩ := Metric.continuousAt_iff.mp hcont_q ε_r hε_r
    obtain ⟨n, hn_close⟩ := hdense φ₀ φ₁ σ hσ
    let tn := hitTime (n : ℤ) + t₁ - t₀
    refine ⟨orb tn, mem_range_self tn, ?_⟩
    rw [horb_eq]
    dsimp only
    have ht_eq : tn + t₀ = hitTime (n : ℤ) + t₁ := by dsimp only [tn]; ring
    rw [ht_eq]
    have hwin1 : t₁ ∈ cyc.window :=
      ⟨by linarith [cyc.positive, ht1_mem.1], by linarith [cyc.positive, ht1_mem.2]⟩
    have hseg_n := env.hseg (par, γ (angleSeq n)) (hγ_bd _)
    have hg_eq : gorb (hitTime (n : ℤ) + t₁) = ret.path (par, γ (angleSeq n)) t₁ := by
      have hagree := trajectoryUnique isOpen_Ioo isPreconnected_Ioo
        (show (0 : ℝ) ∈ Ioo (-cyc.period / 4) (7 * cyc.period / 4) from
          ⟨by linarith [cyc.positive], by linarith [cyc.positive]⟩)
        (fun s hs => sys.regular (hseg_n.inside s
          ⟨by linarith [cyc.positive, hs.1], by linarith [cyc.positive, hs.2]⟩).1)
        (fun s hs => hseg_n.moves s
          ⟨by linarith [cyc.positive, hs.1], by linarith [cyc.positive, hs.2]⟩)
        (fun s _ => (hgorb_sol.shift (hitTime (n : ℤ)) s).2)
        (by simp [hseg_n.start, Chart.launch, hgorb_hit])
      have hdb := env.hdur_bd (par, γ φ₁) (hγ_bd φ₁)
      have ht1_mem_oo : t₁ ∈ Ioo (-cyc.period / 4) (7 * cyc.period / 4) :=
        ⟨by linarith [cyc.positive, ht1_ge], by linarith [cyc.positive, ht1_le, hdb.2]⟩
      exact by simpa [add_comm] using (hagree ht1_mem_oo).symm
    rw [hg_eq, dist_comm]
    exact hq_close (by simpa [hang_iter n] using hn_close)

/-! ### Helpers for invariant dominated splitting via Banach fixed point -/

private def perContSet (E : Type*) [NormedAddCommGroup E] : Set (ℝ →ᵇ E) :=
  {f | ∀ θ, f (θ + 2 * Real.pi) = f θ}

private theorem isClosed_perContSet (E : Type*) [NormedAddCommGroup E] :
    IsClosed (perContSet E) := by
  have : perContSet E = ⋂ θ : ℝ, {f : ℝ →ᵇ E | f (θ + 2 * Real.pi) = f θ} := by
    ext f; simp [perContSet]
  rw [this]
  have hev : ∀ x : ℝ, Continuous (fun f : ℝ →ᵇ E => f x) := fun x =>
    (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
      simpa [NNReal.coe_one, one_mul] using BoundedContinuousFunction.dist_coe_le_dist x).continuous
  exact isClosed_iInter fun θ => isClosed_eq (hev (θ + 2 * Real.pi)) (hev θ)

private theorem perCont_bound {E : Type*} [NormedAddCommGroup E] (f : ℝ → E)
    (hc : Continuous f) (hp : ∀ θ, f (θ + 2 * Real.pi) = f θ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ, ‖f θ‖ ≤ M := by
  have h2pi := Real.two_pi_pos
  have hne : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, h2pi.le⟩
  obtain ⟨θm, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc.norm.continuousOn
  refine ⟨‖f θm‖, norm_nonneg _, fun θ => ?_⟩
  let u := Int.fract (θ / (2 * Real.pi)) * (2 * Real.pi)
  have hu_mem : u ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨mul_nonneg (Int.fract_nonneg _) h2pi.le,
     by nlinarith [Int.fract_lt_one (θ / (2 * Real.pi))]⟩
  have hθ : θ = u + (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
    dsimp only [u]; rw [Int.fract]; field_simp [h2pi.ne']; ring
  rw [hθ, per_add_zsmul hp]
  exact isMaxOn_iff.mp hmax u hu_mem

private def perCont_mk {E : Type*} [NormedAddCommGroup E] (f : ℝ → E)
    (hc : Continuous f) (hp : ∀ θ, f (θ + 2 * Real.pi) = f θ) :
    {g : ℝ →ᵇ E // g ∈ perContSet E} :=
  let h := perCont_bound f hc hp
  let M := h.choose
  let hM := h.choose_spec
  ⟨BoundedContinuousFunction.mkOfBound ⟨f, hc⟩ (2 * M) fun x y => by
    rw [dist_eq_norm]
    calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM.2 x) (hM.2 y)
      _ = 2 * M := by ring,
   fun θ => by
    simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
    exact hp θ⟩

private theorem invert_expanding_mat (A : ℝ → Normal →L[ℝ] Normal)
    (hAc : Continuous A) (hAp : ∀ θ, A (θ + 2 * Real.pi) = A θ)
    {c : ℝ} (hc : 0 < c) (hexp : ∀ θ v, c * ‖v‖ ≤ ‖A θ v‖) :
    ∃ A_inv : ℝ → Normal →L[ℝ] Normal,
      Continuous A_inv ∧ (∀ θ, A_inv (θ + 2 * Real.pi) = A_inv θ) ∧
      (∀ θ u, A θ (A_inv θ u) = u) ∧ (∀ θ v, A_inv θ (A θ v) = v) ∧
      (∀ θ u, ‖A_inv θ u‖ ≤ c⁻¹ * ‖u‖) := by
  let a11 : ℝ → ℝ := fun θ => (A θ (1, 0)).1
  let a12 : ℝ → ℝ := fun θ => (A θ (0, 1)).1
  let a21 : ℝ → ℝ := fun θ => (A θ (1, 0)).2
  let a22 : ℝ → ℝ := fun θ => (A θ (0, 1)).2
  let det : ℝ → ℝ := fun θ => a11 θ * a22 θ - a12 θ * a21 θ
  have hmat : ∀ θ (v : Normal), A θ v =
      (a11 θ * v.1 + a12 θ * v.2, a21 θ * v.1 + a22 θ * v.2) := fun θ v => by
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    ext <;> simp [a11, a12, a21, a22] <;> ring
  have hdet_ne : ∀ θ, det θ ≠ 0 := fun θ hd => by
    have hker : ∀ v : Normal, A θ v = 0 → v = 0 := fun v hv => by
      have h0 := hexp θ v
      rw [hv, norm_zero] at h0
      exact norm_le_zero_iff.mp (by nlinarith)
    by_cases h1 : a11 θ = 0 ∧ a21 θ = 0
    · exact one_ne_zero (congrArg Prod.fst (hker (1, 0) (by rw [hmat]; simp [h1.1, h1.2])))
    · have hv : A θ (-(a12 θ), a11 θ) = 0 := by
        rw [hmat]; refine Prod.ext ?_ ?_
        · change a11 θ * -(a12 θ) + a12 θ * a11 θ = 0; ring
        · change a21 θ * -(a12 θ) + a22 θ * a11 θ = 0
          dsimp only [det] at hd; linear_combination hd
      have h2 := hker (-(a12 θ), a11 θ) hv
      have ha12 : a12 θ = 0 := by simpa using congrArg Prod.fst h2
      have ha11 : a11 θ = 0 := by simpa using congrArg Prod.snd h2
      have ha21_ne : a21 θ ≠ 0 := fun h => h1 ⟨ha11, h⟩
      have hv2 : A θ (-(a22 θ), a21 θ) = 0 := by
        rw [hmat]; ext
        · simp [ha11, ha12]
        · simp [ha11, ha12]; ring
      exact ha21_ne (by simpa using congrArg Prod.snd (hker (-(a22 θ), a21 θ) hv2))
  let A_inv : ℝ → Normal →L[ℝ] Normal := fun θ =>
    (det θ)⁻¹ • (((a22 θ) • ContinuousLinearMap.fst ℝ ℝ ℝ - (a12 θ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-(a21 θ)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (a11 θ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hc11 : Continuous a11 := continuous_fst.comp (hAc.clm_apply continuous_const)
  have hc12 : Continuous a12 := continuous_fst.comp (hAc.clm_apply continuous_const)
  have hc21 : Continuous a21 := continuous_snd.comp (hAc.clm_apply continuous_const)
  have hc22 : Continuous a22 := continuous_snd.comp (hAc.clm_apply continuous_const)
  have hcdet : Continuous det := (hc11.mul hc22).sub (hc12.mul hc21)
  have hprod_cont : ∀ {f g : ℝ → Normal →L[ℝ] ℝ}, Continuous f → Continuous g →
      Continuous (fun θ => (f θ).prod (g θ)) := fun {f g} hf hg => by
    have : (fun θ => (f θ).prod (g θ)) = fun θ =>
        (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (f θ) + (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (g θ) := by
      funext θ; ext v <;> simp
    rw [this]; exact (continuous_const.clm_comp hf).add (continuous_const.clm_comp hg)
  have hinv_cont : Continuous A_inv :=
    (hcdet.inv₀ hdet_ne).smul
      (hprod_cont ((hc22.smul continuous_const).sub (hc12.smul continuous_const))
        ((hc21.neg.smul continuous_const).add (hc11.smul continuous_const)))
  have hinv_per : ∀ θ, A_inv (θ + 2 * Real.pi) = A_inv θ := fun θ => by
    simp only [A_inv, det, a11, a12, a21, a22, hAp]
  have hright : ∀ θ u, A θ (A_inv θ u) = u := fun θ u => by
    rw [hmat]; have hd := hdet_ne θ
    ext <;> simp only [A_inv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hd] <;> dsimp only [det] <;> ring
  have hleft : ∀ θ v, A_inv θ (A θ v) = v := fun θ v => by
    rw [hmat]; have hd := hdet_ne θ
    ext <;> simp only [A_inv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hd] <;> dsimp only [det] <;> ring
  have hbd : ∀ θ u, ‖A_inv θ u‖ ≤ c⁻¹ * ‖u‖ := fun θ u => by
    have h := hexp θ (A_inv θ u)
    rw [hright] at h
    exact (le_inv_mul_iff₀ hc).mpr h
  exact ⟨A_inv, hinv_cont, hinv_per, hright, hleft, hbd⟩

private theorem solve_cohom_stable
    {A B B_inv C : ℝ → Normal →L[ℝ] Normal} {Θ : ℝ → ℝ} {ν : ℝ}
    (hν : 0 < ν) (hν2 : ν < 1 / 2)
    (hΘc : Continuous Θ) (hΘp : ∀ θ, Θ (θ + 2 * Real.pi) = Θ θ + 2 * Real.pi)
    (hAc : Continuous A) (hAp : ∀ θ, A (θ + 2 * Real.pi) = A θ)
    (hBc : Continuous B) (hBp : ∀ θ, B (θ + 2 * Real.pi) = B θ)
    (hBic : Continuous B_inv) (hBip : ∀ θ, B_inv (θ + 2 * Real.pi) = B_inv θ)
    (hCc : Continuous C) (hCp : ∀ θ, C (θ + 2 * Real.pi) = C θ)
    (hBBi : ∀ θ w, B θ (B_inv θ w) = w)
    (hA_bd : ∀ θ v, ‖A θ v‖ ≤ (1 - ν / 2) * ‖v‖)
    (hBi_bd : ∀ θ w, ‖B_inv θ w‖ ≤ (1 - ν / 4)⁻¹ * ‖w‖) :
    ∃ L : ℝ → Normal →L[ℝ] Normal,
      Continuous L ∧ (∀ θ, L (θ + 2 * Real.pi) = L θ) ∧
      (∀ θ v, B θ (L θ v) + C θ v = L (Θ θ) (A θ v)) := by
  letI : CompleteSpace {g : ℝ →ᵇ (Normal →L[ℝ] Normal) // g ∈ perContSet (Normal →L[ℝ] Normal)} :=
    (isClosed_perContSet (Normal →L[ℝ] Normal)).completeSpace_coe
  letI : Nonempty {g : ℝ →ᵇ (Normal →L[ℝ] Normal) // g ∈ perContSet (Normal →L[ℝ] Normal)} :=
    ⟨⟨0, fun _ => rfl⟩⟩
  let op : (ℝ →ᵇ (Normal →L[ℝ] Normal)) → ℝ → (Normal →L[ℝ] Normal) :=
    fun L θ => (B_inv θ).comp ((L (Θ θ)).comp (A θ) - C θ)
  let T : {g : ℝ →ᵇ (Normal →L[ℝ] Normal) // g ∈ perContSet (Normal →L[ℝ] Normal)} →
      {g : ℝ →ᵇ (Normal →L[ℝ] Normal) // g ∈ perContSet (Normal →L[ℝ] Normal)} :=
    fun L => perCont_mk (op L.1)
      (hBic.clm_comp (((L.1.continuous.comp hΘc).clm_comp hAc).sub hCc))
      (fun θ => by simp only [op, hBip, hΘp, hAp, hCp]; rw [L.2 (Θ θ)])
  let K : NNReal := ⟨(1 - ν / 2) / (1 - ν / 4), div_nonneg (by linarith) (by linarith)⟩
  have hK_lt : K < 1 := by
    change (1 - ν / 2) / (1 - ν / 4) < 1
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hT_contr : ContractingWith K T := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun L₁ L₂ => ?_⟩
    change dist (T L₁).1 (T L₂).1 ≤ ((1 - ν / 2) / (1 - ν / 4)) * dist L₁.1 L₂.1
    refine (BoundedContinuousFunction.dist_le (mul_nonneg K.2 dist_nonneg)).mpr fun θ => ?_
    change dist ((B_inv θ).comp ((L₁.1 (Θ θ)).comp (A θ) - C θ))
                ((B_inv θ).comp ((L₂.1 (Θ θ)).comp (A θ) - C θ)) ≤ _
    rw [dist_eq_norm]
    have hdiff : (B_inv θ).comp ((L₁.1 (Θ θ)).comp (A θ) - C θ) -
        (B_inv θ).comp ((L₂.1 (Θ θ)).comp (A θ) - C θ) =
        (B_inv θ).comp ((L₁.1 (Θ θ) - L₂.1 (Θ θ)).comp (A θ)) := by
      apply ContinuousLinearMap.ext; intro v
      simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      rw [sub_sub_sub_cancel_right]
    rw [hdiff]
    have hA_op : ‖A θ‖ ≤ 1 - ν / 2 := ContinuousLinearMap.opNorm_le_bound _ (by linarith) (hA_bd θ)
    have hBi_op : ‖B_inv θ‖ ≤ (1 - ν / 4)⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (by linarith)) (hBi_bd θ)
    have hpt : ‖L₁.1 (Θ θ) - L₂.1 (Θ θ)‖ ≤ dist L₁.1 L₂.1 := by
      rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (Θ θ)
    calc ‖(B_inv θ).comp ((L₁.1 (Θ θ) - L₂.1 (Θ θ)).comp (A θ))‖
        ≤ ‖B_inv θ‖ * ‖(L₁.1 (Θ θ) - L₂.1 (Θ θ)).comp (A θ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖B_inv θ‖ * (‖L₁.1 (Θ θ) - L₂.1 (Θ θ)‖ * ‖A θ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 - ν / 4)⁻¹ * (dist L₁.1 L₂.1 * (1 - ν / 2)) :=
          mul_le_mul hBi_op (mul_le_mul hpt hA_op (norm_nonneg _) dist_nonneg)
            (by positivity) (inv_nonneg.mpr (by linarith))
      _ = ((1 - ν / 2) / (1 - ν / 4)) * dist L₁.1 L₂.1 := by ring
  obtain ⟨L, hfp, _, _⟩ := hT_contr.exists_fixedPoint ⟨0, fun _ => rfl⟩ (edist_ne_top _ _)
  refine ⟨L.1, L.1.continuous, L.2, fun θ v => ?_⟩
  have heq : L.1 θ = (B_inv θ).comp ((L.1 (Θ θ)).comp (A θ) - C θ) := by
    have := congrArg (fun x => x.1 θ) hfp
    simpa [T, perCont_mk, op] using this.symm
  have h1 := congrArg (fun M : Normal →L[ℝ] Normal => B θ (M v)) heq
  simp only [ContinuousLinearMap.comp_apply, sub_apply, hBBi] at h1
  rw [h1]; abel

private theorem solve_cohom_unstable
    {A A_inv B C : ℝ → Normal →L[ℝ] Normal} {Θ Ψ : ℝ → ℝ} {ν : ℝ}
    (hν : 0 < ν) (hν2 : ν < 1 / 2)
    (hΨc : Continuous Ψ) (hΨp : ∀ φ, Ψ (φ + 2 * Real.pi) = Ψ φ + 2 * Real.pi)
    (hΨΘ : ∀ θ, Ψ (Θ θ) = θ)
    (hBc : Continuous B) (hBp : ∀ θ, B (θ + 2 * Real.pi) = B θ)
    (hAic : Continuous A_inv) (hAip : ∀ θ, A_inv (θ + 2 * Real.pi) = A_inv θ)
    (hCc : Continuous C) (hCp : ∀ θ, C (θ + 2 * Real.pi) = C θ)
    (hAiA : ∀ θ v, A_inv θ (A θ v) = v)
    (hB_bd : ∀ θ w, ‖B θ w‖ ≤ (1 + ν / 4) * ‖w‖)
    (hAi_bd : ∀ θ u, ‖A_inv θ u‖ ≤ (1 + ν / 2)⁻¹ * ‖u‖) :
    ∃ L : ℝ → Normal →L[ℝ] Normal,
      Continuous L ∧ (∀ θ, L (θ + 2 * Real.pi) = L θ) ∧
      (∀ θ v, B θ (L θ v) + C θ v = L (Θ θ) (A θ v)) := by
  letI : CompleteSpace {g : ℝ →ᵇ (Normal →L[ℝ] Normal) // g ∈ perContSet (Normal →L[ℝ] Normal)} :=
    (isClosed_perContSet (Normal →L[ℝ] Normal)).completeSpace_coe
  letI : Nonempty {g : ℝ →ᵇ (Normal →L[ℝ] Normal) // g ∈ perContSet (Normal →L[ℝ] Normal)} :=
    ⟨⟨0, fun _ => rfl⟩⟩
  let op : (ℝ →ᵇ (Normal →L[ℝ] Normal)) → ℝ → (Normal →L[ℝ] Normal) :=
    fun L φ => ((B (Ψ φ)).comp (L (Ψ φ)) + C (Ψ φ)).comp (A_inv (Ψ φ))
  let T : {g : ℝ →ᵇ (Normal →L[ℝ] Normal) // g ∈ perContSet (Normal →L[ℝ] Normal)} →
      {g : ℝ →ᵇ (Normal →L[ℝ] Normal) // g ∈ perContSet (Normal →L[ℝ] Normal)} :=
    fun L => perCont_mk (op L.1)
      ((((hBc.comp hΨc).clm_comp (L.1.continuous.comp hΨc)).add (hCc.comp hΨc)).clm_comp (hAic.comp hΨc))
      (fun φ => by simp only [op, hΨp, hBp, hCp, hAip]; rw [L.2 (Ψ φ)])
  let K : NNReal := ⟨(1 + ν / 4) / (1 + ν / 2), div_nonneg (by linarith) (by linarith)⟩
  have hK_lt : K < 1 := by
    change (1 + ν / 4) / (1 + ν / 2) < 1
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hT_contr : ContractingWith K T := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun L₁ L₂ => ?_⟩
    change dist (T L₁).1 (T L₂).1 ≤ ((1 + ν / 4) / (1 + ν / 2)) * dist L₁.1 L₂.1
    refine (BoundedContinuousFunction.dist_le (mul_nonneg K.2 dist_nonneg)).mpr fun φ => ?_
    change dist (((B (Ψ φ)).comp (L₁.1 (Ψ φ)) + C (Ψ φ)).comp (A_inv (Ψ φ)))
                (((B (Ψ φ)).comp (L₂.1 (Ψ φ)) + C (Ψ φ)).comp (A_inv (Ψ φ))) ≤ _
    rw [dist_eq_norm]
    have hdiff : ((B (Ψ φ)).comp (L₁.1 (Ψ φ)) + C (Ψ φ)).comp (A_inv (Ψ φ)) -
        ((B (Ψ φ)).comp (L₂.1 (Ψ φ)) + C (Ψ φ)).comp (A_inv (Ψ φ)) =
        ((B (Ψ φ)).comp (L₁.1 (Ψ φ) - L₂.1 (Ψ φ))).comp (A_inv (Ψ φ)) := by
      apply ContinuousLinearMap.ext; intro v
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
      rw [add_sub_add_right_eq_sub]
    rw [hdiff]
    have hB_op : ‖B (Ψ φ)‖ ≤ 1 + ν / 4 :=
      ContinuousLinearMap.opNorm_le_bound _ (by linarith) (hB_bd (Ψ φ))
    have hAi_op : ‖A_inv (Ψ φ)‖ ≤ (1 + ν / 2)⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (by linarith)) (hAi_bd (Ψ φ))
    have hpt : ‖L₁.1 (Ψ φ) - L₂.1 (Ψ φ)‖ ≤ dist L₁.1 L₂.1 := by
      rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (Ψ φ)
    calc ‖((B (Ψ φ)).comp (L₁.1 (Ψ φ) - L₂.1 (Ψ φ))).comp (A_inv (Ψ φ))‖
        ≤ ‖(B (Ψ φ)).comp (L₁.1 (Ψ φ) - L₂.1 (Ψ φ))‖ * ‖A_inv (Ψ φ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖B (Ψ φ)‖ * ‖L₁.1 (Ψ φ) - L₂.1 (Ψ φ)‖) * ‖A_inv (Ψ φ)‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ((1 + ν / 4) * dist L₁.1 L₂.1) * (1 + ν / 2)⁻¹ :=
          mul_le_mul (mul_le_mul hB_op hpt (norm_nonneg _) (by linarith)) hAi_op
            (norm_nonneg _) (by positivity)
      _ = ((1 + ν / 4) / (1 + ν / 2)) * dist L₁.1 L₂.1 := by ring
  obtain ⟨L, hfp, _, _⟩ := hT_contr.exists_fixedPoint ⟨0, fun _ => rfl⟩ (edist_ne_top _ _)
  refine ⟨L.1, L.1.continuous, L.2, fun θ v => ?_⟩
  have heq : L.1 (Θ θ) = ((B θ).comp (L.1 θ) + C θ).comp (A_inv θ) := by
    have := congrArg (fun x => x.1 (Θ θ)) hfp
    simpa [T, perCont_mk, op, hΨΘ] using this.symm
  have h1 := congrArg (fun M : Normal →L[ℝ] Normal => M (A θ v)) heq
  simp only [ContinuousLinearMap.comp_apply, add_apply, hAiA] at h1
  exact h1.symm

private theorem solve_cohom_mixed
    {A B B_inv C : ℝ → Normal →L[ℝ] Normal} {Θ Ψ : ℝ → ℝ} {ν : ℝ}
    {vs vu : ℝ → Normal}
    (hν : 0 < ν) (hν2 : ν < 1 / 2)
    (hΘc : Continuous Θ) (hΘp : ∀ θ, Θ (θ + 2 * Real.pi) = Θ θ + 2 * Real.pi)
    (hΨc : Continuous Ψ) (hΨp : ∀ φ, Ψ (φ + 2 * Real.pi) = Ψ φ + 2 * Real.pi)
    (hΨΘ : ∀ θ, Ψ (Θ θ) = θ)
    (hAc : Continuous A) (hAp : ∀ θ, A (θ + 2 * Real.pi) = A θ)
    (hBc : Continuous B) (hBp : ∀ θ, B (θ + 2 * Real.pi) = B θ)
    (hBic : Continuous B_inv) (hBip : ∀ θ, B_inv (θ + 2 * Real.pi) = B_inv θ)
    (hCc : Continuous C) (hCp : ∀ θ, C (θ + 2 * Real.pi) = C θ)
    (hBBi : ∀ θ w, B θ (B_inv θ w) = w)
    (hB_bd : ∀ θ w, ‖B θ w‖ ≤ (1 + ν / 4) * ‖w‖)
    (hBi_bd : ∀ θ w, ‖B_inv θ w‖ ≤ (1 - ν / 4)⁻¹ * ‖w‖)
    (hvs_c : Continuous vs) (hvu_c : Continuous vu)
    (hvs_p : ∀ θ, vs (θ + 2 * Real.pi) = vs θ) (hvu_p : ∀ θ, vu (θ + 2 * Real.pi) = vu θ)
    (hdet_ge : ∀ θ, 3 / 4 ≤ |(vs θ).1 * (vu θ).2 - (vs θ).2 * (vu θ).1|)
    (hms : ∀ θ, ∃ μ : ℝ, |μ| ≤ 1 - ν / 2 ∧ A θ (vs θ) = μ • vs (Θ θ))
    (hmu : ∀ θ, ∃ μ : ℝ, 1 + ν / 2 ≤ μ ∧ A θ (vu θ) = μ • vu (Θ θ)) :
    ∃ L : ℝ → Normal →L[ℝ] Normal,
      Continuous L ∧ (∀ θ, L (θ + 2 * Real.pi) = L θ) ∧
      (∀ θ v, B θ (L θ v) + C θ v = L (Θ θ) (A θ v)) := by
  let dot2 : Normal → Normal → ℝ := fun u v => u.1 * v.1 + u.2 * v.2
  have hvs_ne : ∀ θ, vs θ ≠ 0 := fun θ h => by
    have := hdet_ge θ; rw [h] at this; norm_num at this
  have hvu_ne : ∀ θ, vu θ ≠ 0 := fun θ h => by
    have := hdet_ge θ; rw [h] at this; norm_num at this
  have hdot_pos : ∀ v : Normal, v ≠ 0 → 0 < dot2 v v := fun v hv => by
    by_contra h; push Not at h
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hv (Prod.ext h1 h2)
  let μs : ℝ → ℝ := fun θ => dot2 (A θ (vs θ)) (vs (Θ θ)) / dot2 (vs (Θ θ)) (vs (Θ θ))
  let μu : ℝ → ℝ := fun θ => dot2 (A θ (vu θ)) (vu (Θ θ)) / dot2 (vu (Θ θ)) (vu (Θ θ))
  have hμs_eq : ∀ θ, A θ (vs θ) = μs θ • vs (Θ θ) ∧ |μs θ| ≤ 1 - ν / 2 := fun θ => by
    obtain ⟨μ, hμ, he⟩ := hms θ
    have hd_pos := hdot_pos (vs (Θ θ)) (hvs_ne (Θ θ))
    have hμ_val : μs θ = μ := by
      dsimp only [μs]; rw [he]
      have hsm : dot2 (μ • vs (Θ θ)) (vs (Θ θ)) = μ * dot2 (vs (Θ θ)) (vs (Θ θ)) := by
        simp only [dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hsm, mul_div_cancel_right₀ _ hd_pos.ne']
    rw [hμ_val]; exact ⟨he, hμ⟩
  have hμu_eq : ∀ θ, A θ (vu θ) = μu θ • vu (Θ θ) ∧ 1 + ν / 2 ≤ μu θ := fun θ => by
    obtain ⟨μ, hμ, he⟩ := hmu θ
    have hd_pos := hdot_pos (vu (Θ θ)) (hvu_ne (Θ θ))
    have hμ_val : μu θ = μ := by
      dsimp only [μu]; rw [he]
      have hsm : dot2 (μ • vu (Θ θ)) (vu (Θ θ)) = μ * dot2 (vu (Θ θ)) (vu (Θ θ)) := by
        simp only [dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hsm, mul_div_cancel_right₀ _ hd_pos.ne']
    rw [hμ_val]; exact ⟨he, hμ⟩
  have hμs_c : Continuous μs := by
    have hAv := hAc.clm_apply hvs_c
    have hvΘ := hvs_c.comp hΘc
    exact ((hAv.fst.mul hvΘ.fst).add (hAv.snd.mul hvΘ.snd)).div
      ((hvΘ.fst.mul hvΘ.fst).add (hvΘ.snd.mul hvΘ.snd))
      (fun θ => (hdot_pos _ (hvs_ne (Θ θ))).ne')
  have hμu_c : Continuous μu := by
    have hAv := hAc.clm_apply hvu_c
    have hvΘ := hvu_c.comp hΘc
    exact ((hAv.fst.mul hvΘ.fst).add (hAv.snd.mul hvΘ.snd)).div
      ((hvΘ.fst.mul hvΘ.fst).add (hvΘ.snd.mul hvΘ.snd))
      (fun θ => (hdot_pos _ (hvu_ne (Θ θ))).ne')
  have hμs_p : ∀ θ, μs (θ + 2 * Real.pi) = μs θ := fun θ => by
    simp only [μs, hAp, hvs_p, hΘp]
  have hμu_p : ∀ θ, μu (θ + 2 * Real.pi) = μu θ := fun θ => by
    simp only [μu, hAp, hvu_p, hΘp]
  letI : CompleteSpace {g : ℝ →ᵇ Normal // g ∈ perContSet Normal} :=
    (isClosed_perContSet Normal).completeSpace_coe
  letI : Nonempty {g : ℝ →ᵇ Normal // g ∈ perContSet Normal} :=
    ⟨⟨0, fun _ => rfl⟩⟩
  -- Solve `B θ (ls θ) + C θ (vs θ) = μs θ • ls (Θ θ)`
  let ops : (ℝ →ᵇ Normal) → ℝ → Normal := fun l θ => B_inv θ (μs θ • l (Θ θ) - C θ (vs θ))
  let Ts : {g : ℝ →ᵇ Normal // g ∈ perContSet Normal} → {g : ℝ →ᵇ Normal // g ∈ perContSet Normal} :=
    fun l => perCont_mk (ops l.1)
      (hBic.clm_apply ((hμs_c.smul (l.1.continuous.comp hΘc)).sub (hCc.clm_apply hvs_c)))
      (fun θ => by simp only [ops, hBip, hμs_p, hΘp, hCp, hvs_p]; rw [l.2 (Θ θ)])
  let Ks : NNReal := ⟨(1 - ν / 2) / (1 - ν / 4), div_nonneg (by linarith) (by linarith)⟩
  have hKs_lt : Ks < 1 := by
    change (1 - ν / 2) / (1 - ν / 4) < 1; exact (div_lt_one (by linarith)).mpr (by linarith)
  have hTs_contr : ContractingWith Ks Ts := by
    refine ⟨hKs_lt, LipschitzWith.of_dist_le_mul fun l₁ l₂ => ?_⟩
    change dist (Ts l₁).1 (Ts l₂).1 ≤ ((1 - ν / 2) / (1 - ν / 4)) * dist l₁.1 l₂.1
    refine (BoundedContinuousFunction.dist_le (mul_nonneg Ks.2 dist_nonneg)).mpr fun θ => ?_
    change dist (B_inv θ (μs θ • l₁.1 (Θ θ) - C θ (vs θ)))
                (B_inv θ (μs θ • l₂.1 (Θ θ) - C θ (vs θ))) ≤ _
    rw [dist_eq_norm, ← map_sub]
    have hsub : (μs θ • l₁.1 (Θ θ) - C θ (vs θ)) - (μs θ • l₂.1 (Θ θ) - C θ (vs θ)) =
        μs θ • (l₁.1 (Θ θ) - l₂.1 (Θ θ)) := by rw [smul_sub]; abel
    rw [hsub]
    have hpt : ‖l₁.1 (Θ θ) - l₂.1 (Θ θ)‖ ≤ dist l₁.1 l₂.1 := by
      rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (Θ θ)
    calc ‖B_inv θ (μs θ • (l₁.1 (Θ θ) - l₂.1 (Θ θ)))‖
        ≤ (1 - ν / 4)⁻¹ * ‖μs θ • (l₁.1 (Θ θ) - l₂.1 (Θ θ))‖ := hBi_bd θ _
      _ = (1 - ν / 4)⁻¹ * (|μs θ| * ‖l₁.1 (Θ θ) - l₂.1 (Θ θ)‖) := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (1 - ν / 4)⁻¹ * ((1 - ν / 2) * dist l₁.1 l₂.1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hμs_eq θ).2 hpt (norm_nonneg _) (by linarith))
            (inv_nonneg.mpr (by linarith))
      _ = ((1 - ν / 2) / (1 - ν / 4)) * dist l₁.1 l₂.1 := by ring
  obtain ⟨ls, hls_fp, _, _⟩ := hTs_contr.exists_fixedPoint ⟨0, fun _ => rfl⟩ (edist_ne_top _ _)
  have hls_eq : ∀ θ, B θ (ls.1 θ) + C θ (vs θ) = μs θ • ls.1 (Θ θ) := fun θ => by
    have h := congrArg (fun x => x.1 θ) hls_fp
    have he : ls.1 θ = B_inv θ (μs θ • ls.1 (Θ θ) - C θ (vs θ)) := by
      change (Ts ls).1 θ = ls.1 θ at h
      exact h.symm
    have h1 := congrArg (B θ) he
    rw [hBBi] at h1
    rw [h1]; abel
  -- Solve `B θ (lu θ) + C θ (vu θ) = μu θ • lu (Θ θ)`
  let opu : (ℝ →ᵇ Normal) → ℝ → Normal := fun l φ => (μu (Ψ φ))⁻¹ • (B (Ψ φ) (l (Ψ φ)) + C (Ψ φ) (vu (Ψ φ)))
  let Tu : {g : ℝ →ᵇ Normal // g ∈ perContSet Normal} → {g : ℝ →ᵇ Normal // g ∈ perContSet Normal} :=
    fun l => perCont_mk (opu l.1)
      (((hμu_c.comp hΨc).inv₀ (fun φ => by
        change μu (Ψ φ) ≠ 0; have := (hμu_eq (Ψ φ)).2; linarith)).smul
        (((hBc.comp hΨc).clm_apply (l.1.continuous.comp hΨc)).add
          ((hCc.comp hΨc).clm_apply (hvu_c.comp hΨc))))
      (fun φ => by simp only [opu, hΨp, hμu_p, hBp, hCp, hvu_p]; rw [l.2 (Ψ φ)])
  let Ku : NNReal := ⟨(1 + ν / 4) / (1 + ν / 2), div_nonneg (by linarith) (by linarith)⟩
  have hKu_lt : Ku < 1 := by
    change (1 + ν / 4) / (1 + ν / 2) < 1; exact (div_lt_one (by linarith)).mpr (by linarith)
  have hTu_contr : ContractingWith Ku Tu := by
    refine ⟨hKu_lt, LipschitzWith.of_dist_le_mul fun l₁ l₂ => ?_⟩
    change dist (Tu l₁).1 (Tu l₂).1 ≤ ((1 + ν / 4) / (1 + ν / 2)) * dist l₁.1 l₂.1
    refine (BoundedContinuousFunction.dist_le (mul_nonneg Ku.2 dist_nonneg)).mpr fun φ => ?_
    change dist ((μu (Ψ φ))⁻¹ • (B (Ψ φ) (l₁.1 (Ψ φ)) + C (Ψ φ) (vu (Ψ φ))))
                ((μu (Ψ φ))⁻¹ • (B (Ψ φ) (l₂.1 (Ψ φ)) + C (Ψ φ) (vu (Ψ φ)))) ≤ _
    rw [dist_eq_norm, ← smul_sub,
      show (B (Ψ φ) (l₁.1 (Ψ φ)) + C (Ψ φ) (vu (Ψ φ))) -
        (B (Ψ φ) (l₂.1 (Ψ φ)) + C (Ψ φ) (vu (Ψ φ))) = B (Ψ φ) (l₁.1 (Ψ φ) - l₂.1 (Ψ φ)) by
        rw [map_sub]; abel]
    have hμpos : 0 < μu (Ψ φ) := by linarith [(hμu_eq (Ψ φ)).2]
    have hinv_le : (μu (Ψ φ))⁻¹ ≤ (1 + ν / 2)⁻¹ :=
      (inv_le_inv₀ hμpos (by linarith)).mpr (hμu_eq (Ψ φ)).2
    have hpt : ‖l₁.1 (Ψ φ) - l₂.1 (Ψ φ)‖ ≤ dist l₁.1 l₂.1 := by
      rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist (Ψ φ)
    calc ‖(μu (Ψ φ))⁻¹ • B (Ψ φ) (l₁.1 (Ψ φ) - l₂.1 (Ψ φ))‖
        = (μu (Ψ φ))⁻¹ * ‖B (Ψ φ) (l₁.1 (Ψ φ) - l₂.1 (Ψ φ))‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμpos)]
      _ ≤ (1 + ν / 2)⁻¹ * ((1 + ν / 4) * dist l₁.1 l₂.1) :=
          mul_le_mul hinv_le
            (le_trans (hB_bd (Ψ φ) _) (mul_le_mul_of_nonneg_left hpt (by linarith)))
            (norm_nonneg _) (inv_nonneg.mpr (by linarith))
      _ = ((1 + ν / 4) / (1 + ν / 2)) * dist l₁.1 l₂.1 := by ring
  obtain ⟨lu, hlu_fp, _, _⟩ := hTu_contr.exists_fixedPoint ⟨0, fun _ => rfl⟩ (edist_ne_top _ _)
  have hlu_eq : ∀ θ, B θ (lu.1 θ) + C θ (vu θ) = μu θ • lu.1 (Θ θ) := fun θ => by
    have h := congrArg (fun x => x.1 (Θ θ)) hlu_fp
    have he : lu.1 (Θ θ) = (μu θ)⁻¹ • (B θ (lu.1 θ) + C θ (vu θ)) := by
      change (Tu lu).1 (Θ θ) = lu.1 (Θ θ) at h
      simpa [Tu, perCont_mk, opu, hΨΘ] using h.symm
    have hμne : μu θ ≠ 0 := by linarith [(hμu_eq θ).2]
    rw [he, smul_smul, mul_inv_cancel₀ hμne, one_smul]
  -- Assemble `L θ` in the basis `(vs θ, vu θ)` via 2×2 Cramer's rule
  let det2 : ℝ → ℝ := fun θ => (vs θ).1 * (vu θ).2 - (vs θ).2 * (vu θ).1
  have hdet2_ne : ∀ θ, det2 θ ≠ 0 := fun θ hd => by
    have := hdet_ge θ; change 3 / 4 ≤ |det2 θ| at this; rw [hd, abs_zero] at this; norm_num at this
  let α : ℝ → Normal →L[ℝ] ℝ := fun θ =>
    (det2 θ)⁻¹ • ((vu θ).2 • ContinuousLinearMap.fst ℝ ℝ ℝ - (vu θ).1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let β : ℝ → Normal →L[ℝ] ℝ := fun θ =>
    (det2 θ)⁻¹ • ((-(vs θ).2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (vs θ).1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L : ℝ → Normal →L[ℝ] Normal := fun θ => (α θ).smulRight (ls.1 θ) + (β θ).smulRight (lu.1 θ)
  have hcdet2 : Continuous det2 := (hvs_c.fst.mul hvu_c.snd).sub (hvs_c.snd.mul hvu_c.fst)
  have hαc : Continuous α :=
    (hcdet2.inv₀ hdet2_ne).smul
      ((hvu_c.snd.smul continuous_const).sub (hvu_c.fst.smul continuous_const))
  have hβc : Continuous β :=
    (hcdet2.inv₀ hdet2_ne).smul
      ((hvs_c.snd.neg.smul continuous_const).add (hvs_c.fst.smul continuous_const))
  have hLc : Continuous L := by
    have hsm : ∀ (f : ℝ → Normal →L[ℝ] ℝ) (v : ℝ → Normal), Continuous f → Continuous v →
        Continuous (fun θ => (f θ).smulRight (v θ)) := fun f v hf hv => by
      have : (fun θ => (f θ).smulRight (v θ)) = fun θ =>
          (ContinuousLinearMap.smulRightL ℝ Normal Normal).flip (v θ) (f θ) := by
        funext θ; apply ContinuousLinearMap.ext; intro w; rfl
      rw [this]
      exact (((ContinuousLinearMap.smulRightL ℝ Normal Normal).flip).continuous.comp hv).clm_apply hf
    exact (hsm α ls.1 hαc ls.1.continuous).add (hsm β lu.1 hβc lu.1.continuous)
  have hLp : ∀ θ, L (θ + 2 * Real.pi) = L θ := fun θ => by
    simp only [L, α, β, det2, hvs_p, hvu_p]; rw [ls.2 θ, lu.2 θ]
  have hdecomp : ∀ θ (v : Normal), v = α θ v • vs θ + β θ v • vu θ := fun θ v => by
    have hd := hdet2_ne θ
    ext <;> simp only [α, β, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hd] <;> dsimp only [det2] <;> ring
  have hL_vs : ∀ θ, L θ (vs θ) = ls.1 θ := fun θ => by
    have hd := hdet2_ne θ
    have hα1 : α θ (vs θ) = 1 := by
      simp only [α, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [hd]; dsimp only [det2]; ring
    have hβ0 : β θ (vs θ) = 0 := by
      simp only [β, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [hd]; ring
    simp [L, hα1, hβ0]
  have hL_vu : ∀ θ, L θ (vu θ) = lu.1 θ := fun θ => by
    have hd := hdet2_ne θ
    have hα0 : α θ (vu θ) = 0 := by
      simp only [α, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [hd]; ring
    have hβ1 : β θ (vu θ) = 1 := by
      simp only [β, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp [hd]; dsimp only [det2]; ring
    simp [L, hα0, hβ1]
  refine ⟨L, hLc, hLp, fun θ v => ?_⟩
  conv_lhs => rw [hdecomp θ v]
  conv_rhs => rw [hdecomp θ v]
  simp only [map_add, map_smul, hL_vs, hL_vu, (hμs_eq θ).1, (hμu_eq θ).1]
  calc α θ v • B θ (ls.1 θ) + β θ v • B θ (lu.1 θ) + (α θ v • C θ (vs θ) + β θ v • C θ (vu θ))
      = α θ v • (B θ (ls.1 θ) + C θ (vs θ)) + β θ v • (B θ (lu.1 θ) + C θ (vu θ)) := by
        simp only [smul_add]; abel
    _ = α θ v • (μs θ • ls.1 (Θ θ)) + β θ v • (μu θ • lu.1 (Θ θ)) := by
        rw [hls_eq, hlu_eq]

private theorem susp_normalHyperbolicity {sys : System} {cyc : Cycle sys} {chart : Chart}
    {raw : Raw} {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect}
    {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc}
    (wc : WedgeCircleData hyp ret red hc lyap)
    (env : LocalSuspEnv ret)
    {p : CPar} (hδp : 0 < p.2) (hδl : p.2 ≤ wc.δ₀) (hvp : 0 < |p.1|) (hvl : |p.1| ≤ wc.c₀)
    (hsign : cf.rho * cf.cubic * p.1 < 0)
    (hγ_lt : ∀ θ, ‖(scaledPar crit p.1 p.2, wc.γ p θ)‖ < env.r_env) :
    TorusNormalHyperbolicity chart ret (scaledPar crit p.1 p.2) (wc.γ p) (wc.Θ p)
      (wc.box p hδp hδl hvp hvl hsign).stableDim := by
  let par := scaledPar crit p.1 p.2
  let M := wc.box p hδp hδl hvp hvl hsign
  let h := M.fixedGraph
  let γ := wc.γ p
  let Θ := wc.Θ p
  have hγ_bd : ∀ θ, ‖(par, γ θ)‖ ≤ env.r_env := fun θ => (hγ_lt θ).le
  have hh_norm : ∀ θ, ‖h θ‖ ≤ 1 / 100 := boxMap_fixedGraph_norm_le M
  have hh_cd : ContDiff ℝ 2 (h : ℝ → Normal) := M.fixedGraph_contDiff.1
  have hγ_cd : ContDiff ℝ 2 γ := wc.γ_contDiff p hδp hδl hvp hvl hsign
  have hγ_per : ∀ θ, γ (θ + 2 * Real.pi) = γ θ := wc.γ_per p hδp hδl hvp hvl hsign
  have hΘ_per : ∀ θ, Θ (θ + 2 * Real.pi) = Θ θ + 2 * Real.pi := wc.Θ_per p hδp hδl hvp hvl hsign
  have hγ_eq : ∀ θ, γ θ = wc.chartMap p (θ, h θ) := wc.γ_eq_chart p hδp hδl hvp hvl hsign
  have hΘ_eq : ∀ θ, Θ θ = M.theta h θ := wc.Θ_eq_box p hδp hδl hvp hvl hsign
  have hγ_inv : ∀ θ, step ret.K par (γ θ) = γ (Θ θ) := wc.γ_inv p hδp hδl hvp hvl hsign
  let E : ℝ → Sect →L[ℝ] State := fun θ => fderiv ℝ (fun q => chart.embed (par.1, q)) (γ θ)
  let N : ℝ → Normal →L[ℝ] State := fun θ =>
    (E θ).comp ((fderiv ℝ (wc.chartMap p) (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal))
  have hE_per : ∀ θ, E (θ + 2 * Real.pi) = E θ := fun θ => by dsimp only [E]; rw [hγ_per]
  have hE_cont : Continuous E := by
    rw [continuous_iff_continuousAt]; intro θ
    exact ((env.hemb_cd (par, γ θ) (hγ_bd θ)).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt.comp_of_eq
      hγ_cd.continuous.continuousAt rfl
  have hcm_cd : ∀ θ, ContDiffAt ℝ 3 (wc.chartMap p) (θ, h θ) :=
    fun θ => wc.chartMap_contDiff p hδp hδl hvp hvl hsign θ (h θ) (M.fixedGraph_mem.2.1 θ)
  have hN_cont : Continuous N := by
    rw [continuous_iff_continuousAt]; intro θ
    have hf1 : ContinuousAt (fun x => fderiv ℝ (wc.chartMap p) (x, h x)) θ :=
      ((hcm_cd θ).fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).continuousAt.comp_of_eq
        (continuousAt_id.prodMk hh_cd.continuous.continuousAt) rfl
    exact hE_cont.continuousAt.clm_comp (hf1.clm_comp continuousAt_const)
  have hN_per : ∀ θ, N (θ + 2 * Real.pi) = N θ := by
    intro θ
    have hshift : (wc.chartMap p ∘ fun q : ℝ × Normal => q + (2 * Real.pi, 0)) = wc.chartMap p :=
      funext fun q => by simpa [Prod.add_def] using wc.chartMap_per p q.1 q.2
    have hpt : (θ, h θ) + (2 * Real.pi, 0) = (θ + 2 * Real.pi, h (θ + 2 * Real.pi)) := by
      have hp : h (θ + 2 * Real.pi) = h θ := M.fixedGraph_mem.1 θ
      exact Prod.ext rfl (by change h θ + 0 = h (θ + 2 * Real.pi); rw [add_zero, hp])
    have hfd_per : fderiv ℝ (wc.chartMap p) (θ + 2 * Real.pi, h (θ + 2 * Real.pi)) =
        fderiv ℝ (wc.chartMap p) (θ, h θ) := by
      have hd1' : HasFDerivAt (wc.chartMap p ∘ fun q : ℝ × Normal => q + (2 * Real.pi, 0))
          (fderiv ℝ (wc.chartMap p) (θ + 2 * Real.pi, h (θ + 2 * Real.pi))) (θ, h θ) := by
        have hcomp : HasFDerivAt (wc.chartMap p)
            (fderiv ℝ (wc.chartMap p) (θ + 2 * Real.pi, h (θ + 2 * Real.pi)))
            ((θ, h θ) + (2 * Real.pi, 0)) := by
          rw [hpt]; exact ((hcm_cd (θ + 2 * Real.pi)).differentiableAt (by norm_num)).hasFDerivAt
        simpa using hcomp.comp (θ, h θ) ((hasFDerivAt_id (θ, h θ)).add_const (2 * Real.pi, 0))
      rw [hshift] at hd1'
      exact hd1'.unique ((hcm_cd θ).differentiableAt (by norm_num)).hasFDerivAt
    dsimp only [N]; rw [hE_per, hfd_per]
  have hderiv_γ : ∀ θ, deriv γ θ =
      fderiv ℝ (wc.chartMap p) (θ, h θ) (1, deriv (h : ℝ → Normal) θ) := by
    intro θ
    have hd := ((hcm_cd θ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_id θ).prodMk ((hh_cd.differentiable (by simp) θ).hasDerivAt))
    have heq : γ = fun x => wc.chartMap p (x, h x) := funext hγ_eq
    rw [heq]; exact hd.deriv
  have hN_trans : ∀ (θ : ℝ) (v : Normal) (c₁ c₂ : ℝ),
      N θ v + c₁ • E θ (deriv γ θ) + c₂ • sys.speed (par, chart.embed (par.1, γ θ)) = 0 →
      v = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    intro θ v c₁ c₂ hzero
    have hcut_E : ∀ w : Sect, fderiv ℝ chart.cut (chart.embed (par.1, γ θ)) (E θ w) = 0 := by
      intro w
      have hc := ((env.hcut_cd (par, γ θ) (hγ_bd θ)).differentiableAt (by simp)).hasFDerivAt.comp (γ θ)
        ((env.hemb_cd (par, γ θ) (hγ_bd θ)).differentiableAt (by simp)).hasFDerivAt
      have hz : HasFDerivAt (fun q => chart.cut (chart.embed (par.1, q))) (0 : Sect →L[ℝ] ℝ) (γ θ) :=
        (hasFDerivAt_const (0 : ℝ) (γ θ)).congr_of_eventuallyEq (env.honCut_ev (par, γ θ) (hγ_bd θ))
      exact DFunLike.congr_fun (hc.unique hz) w
    have hc2 : c₂ = 0 := by
      have hh := congrArg (fderiv ℝ chart.cut (chart.embed (par.1, γ θ))) hzero
      simp only [N, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, map_add, map_smul,
        map_zero, hcut_E, zero_add, smul_eq_mul, mul_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_right (env.htrans (par, γ θ) (hγ_bd θ))
    have hread_E : ∀ w : Sect,
        fderiv ℝ (fun st => chart.read (par.1, st)) (chart.embed (par.1, γ θ)) (E θ w) = w := by
      intro w
      have hc := ((env.hread_cd (par, γ θ) (hγ_bd θ)).differentiableAt (by simp)).hasFDerivAt.comp (γ θ)
        ((env.hemb_cd (par, γ θ) (hγ_bd θ)).differentiableAt (by simp)).hasFDerivAt
      have hid : HasFDerivAt (fun q => chart.read (par.1, chart.embed (par.1, q)))
          (ContinuousLinearMap.id ℝ Sect) (γ θ) :=
        (hasFDerivAt_id (γ θ)).congr_of_eventuallyEq (env.hleft_ev (par, γ θ) (hγ_bd θ))
      exact DFunLike.congr_fun (hc.unique hid) w
    have hsec0 : fderiv ℝ (wc.chartMap p) (θ, h θ) (0, v) + c₁ • deriv γ θ = 0 := by
      have hh := congrArg (fderiv ℝ (fun st => chart.read (par.1, st)) (chart.embed (par.1, γ θ))) hzero
      simp only [hc2, zero_smul, add_zero, N, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, map_add, map_smul, map_zero, hread_E] at hh
      exact hh
    rw [hderiv_γ θ, ← map_smul, ← map_add] at hsec0
    obtain ⟨e, he⟩ := wc.chartMap_derivEquiv p hδp hδl hvp hvl hsign θ
    have heq0 : e (((0 : ℝ), v) + c₁ • ((1 : ℝ), deriv (h : ℝ → Normal) θ)) = 0 := by
      change (e : (ℝ × Normal) →L[ℝ] Sect) _ = 0; rw [he]; exact hsec0
    have hpair0 : ((0 : ℝ), v) + c₁ • ((1 : ℝ), deriv (h : ℝ → Normal) θ) = 0 :=
      e.injective (by simpa using heq0)
    have hc1 : c₁ = 0 := by
      have := congrArg Prod.fst hpair0
      simpa [Prod.smul_mk] using this
    have hv0 : v = 0 := by
      have := congrArg Prod.snd hpair0
      simpa [hc1, Prod.smul_mk] using this
    exact ⟨hv0, hc1, hc2⟩
  have hcm_conj_d : ∀ θ v,
      fderiv ℝ (step ret.K par) (γ θ) (fderiv ℝ (wc.chartMap p) (θ, h θ) (0, v)) =
        fderiv ℝ (wc.chartMap p) (Θ θ, h (Θ θ)) (0, M.normalMat θ v) +
        (fderiv ℝ M.f₁ (θ, h θ) (0, v)) • deriv γ (Θ θ) := by
    intro θ v
    have hu_lt : ‖h θ‖ < 1 := lt_of_le_of_lt (hh_norm θ) (by norm_num)
    have hnext_lt : ‖(M.step (θ, h θ)).2‖ < 3 / 2 := by
      rw [M.fixedGraph_invariant θ]
      exact lt_of_le_of_lt (hh_norm _) (by norm_num)
    have hstep_cont : Continuous (M.step : ℝ × Normal → ℝ × Normal) := by
      unfold BoxMap.step
      exact ((continuous_fst.add continuous_const).add M.hf₁_smooth.continuous).prodMk
        (((continuous_const.mul continuous_snd.fst).add M.hg₁_smooth.continuous.fst).prodMk
          ((continuous_const.mul continuous_snd.snd).add M.hg₁_smooth.continuous.snd))
    have hev_conj : (fun q => step ret.K par (wc.chartMap p q)) =ᶠ[𝓝 (θ, h θ)]
        (fun q => wc.chartMap p (M.step q)) := by
      have h1 : ∀ᶠ q : ℝ × Normal in 𝓝 (θ, h θ), ‖q.2‖ ≤ 1 :=
        (continuous_norm.comp continuous_snd).continuousAt.eventually
          (gt_mem_nhds hu_lt) |>.mono fun _ hx => hx.le
      have h2 : ∀ᶠ q : ℝ × Normal in 𝓝 (θ, h θ), ‖(M.step q).2‖ ≤ 3 / 2 :=
        (continuous_norm.comp (continuous_snd.comp hstep_cont)).continuousAt.eventually
          (gt_mem_nhds hnext_lt) |>.mono fun _ hx => hx.le
      filter_upwards [h1, h2] with q hq1 hq2
      exact wc.chartMap_conj p hδp hδl hvp hvl hsign q.1 q.2 hq1 hq2
    have hL : HasFDerivAt (fun q => step ret.K par (wc.chartMap p q))
        ((fderiv ℝ (step ret.K par) (γ θ)).comp (fderiv ℝ (wc.chartMap p) (θ, h θ))) (θ, h θ) := by
      have hs : HasFDerivAt (step ret.K par) (fderiv ℝ (step ret.K par) (γ θ)) (wc.chartMap p (θ, h θ)) := by
        rw [← hγ_eq θ]; exact ((env.hstep_cd (par, γ θ) (hγ_bd θ)).differentiableAt (by simp)).hasFDerivAt
      exact hs.comp (θ, h θ) ((hcm_cd θ).differentiableAt (by norm_num)).hasFDerivAt
    have hM_d : HasFDerivAt (fun u : Normal => M.step (θ, h θ + u))
        (((fderiv ℝ M.f₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal)).prod
          (((M.d₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (M.d₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
            (fderiv ℝ M.g₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal))) 0 := by
      have harg : HasFDerivAt (fun u : Normal => (θ, h θ + u)) (ContinuousLinearMap.inr ℝ ℝ Normal) 0 :=
        (hasFDerivAt_const θ 0).prodMk ((hasFDerivAt_id 0).const_add (h θ))
      have hf0 : HasFDerivAt M.f₁ (fderiv ℝ M.f₁ (θ, h θ)) (θ, h θ + (0 : Normal)) := by
        rw [add_zero]; exact (M.hf₁_smooth.differentiable (by norm_num) (θ, h θ)).hasFDerivAt
      have hg0 : HasFDerivAt M.g₁ (fderiv ℝ M.g₁ (θ, h θ)) (θ, h θ + (0 : Normal)) := by
        rw [add_zero]; exact (M.hg₁_smooth.differentiable (by norm_num) (θ, h θ)).hasFDerivAt
      have hf := hf0.comp 0 harg
      have hg := hg0.comp 0 harg
      have hlin1 : HasFDerivAt (fun u : Normal => M.d₁ * (h θ + u).1)
          (M.d₁ • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
        have h1 : HasFDerivAt (fun u : Normal => (h θ).1 + u.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_add (h θ).1
        exact h1.const_mul M.d₁
      have hlin2 : HasFDerivAt (fun u : Normal => M.d₂ * (h θ + u).2)
          (M.d₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
        have h2 : HasFDerivAt (fun u : Normal => (h θ).2 + u.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_add (h θ).2
        exact h2.const_mul M.d₂
      exact (hf.const_add (θ + M.θ₀)).prodMk ((hlin1.prodMk hlin2).add hg)
    have hdir_L : HasDerivAt (fun t : ℝ => step ret.K par (wc.chartMap p (θ, h θ + t • v)))
        (fderiv ℝ (step ret.K par) (γ θ) (fderiv ℝ (wc.chartMap p) (θ, h θ) (0, v))) 0 := by
      have hc : HasDerivAt (fun t : ℝ => (θ, h θ + t • v)) (0, v) (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) θ).prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (h θ))
      have hL0 : HasFDerivAt (fun q => step ret.K par (wc.chartMap p q))
          ((fderiv ℝ (step ret.K par) (γ θ)).comp (fderiv ℝ (wc.chartMap p) (θ, h θ)))
          (θ, h θ + (0 : ℝ) • v) := by simpa using hL
      exact hL0.comp_hasDerivAt (0 : ℝ) hc
    have hdir_R : HasDerivAt (fun t : ℝ => wc.chartMap p (M.step (θ, h θ + t • v)))
        (fderiv ℝ (wc.chartMap p) (Θ θ, h (Θ θ))
          (fderiv ℝ M.f₁ (θ, h θ) (0, v),
           (M.d₁ * v.1, M.d₂ * v.2) + fderiv ℝ M.g₁ (θ, h θ) (0, v))) 0 := by
      have hm_inv : M.step (θ, h θ + (0 : ℝ) • v) = (Θ θ, h (Θ θ)) := by
        rw [zero_smul, add_zero, M.fixedGraph_invariant θ, ← hΘ_eq θ]
      have hcurve : HasDerivAt (fun t : ℝ => M.step (θ, h θ + t • v))
          (fderiv ℝ M.f₁ (θ, h θ) (0, v),
           (M.d₁ * v.1, M.d₂ * v.2) + fderiv ℝ M.g₁ (θ, h θ) (0, v)) (0 : ℝ) := by
        have hlin_c : HasDerivAt (fun t : ℝ => t • v) v (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
        have hM_d0 : HasFDerivAt (fun u : Normal => M.step (θ, h θ + u))
            (((fderiv ℝ M.f₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal)).prod
              (((M.d₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (M.d₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
                (fderiv ℝ M.g₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal))) ((0 : ℝ) • v) := by
          simpa using hM_d
        have hcomp := hM_d0.comp_hasDerivAt (0 : ℝ) hlin_c
        exact hcomp.congr_deriv (by simp)
      have hcm0 : HasFDerivAt (wc.chartMap p) (fderiv ℝ (wc.chartMap p) (Θ θ, h (Θ θ)))
          (M.step (θ, h θ + (0 : ℝ) • v)) := by
        rw [hm_inv]; exact ((hcm_cd (Θ θ)).differentiableAt (by norm_num)).hasFDerivAt
      exact hcm0.comp_hasDerivAt (0 : ℝ) hcurve
    have hcurve_ev : (fun t : ℝ => wc.chartMap p (M.step (θ, h θ + t • v))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => step ret.K par (wc.chartMap p (θ, h θ + t • v))) := by
      have hcont_c : ContinuousAt (fun t : ℝ => (θ, h θ + t • v)) 0 := by fun_prop
      have hev0 : ∀ᶠ q : ℝ × Normal in 𝓝 ((fun t : ℝ => (θ, h θ + t • v)) 0),
          wc.chartMap p (M.step q) = step ret.K par (wc.chartMap p q) := by
        change ∀ᶠ q : ℝ × Normal in 𝓝 (θ, h θ + (0 : ℝ) • v), _
        rw [zero_smul, add_zero]
        exact hev_conj.symm
      exact hcont_c.eventually hev0
    have huniq := (hdir_L.congr_of_eventuallyEq hcurve_ev).unique hdir_R
    have hsplit : (fderiv ℝ M.f₁ (θ, h θ) (0, v),
          (M.d₁ * v.1, M.d₂ * v.2) + fderiv ℝ M.g₁ (θ, h θ) (0, v)) =
        (0, M.normalMat θ v) + (fderiv ℝ M.f₁ (θ, h θ) (0, v)) • (1, deriv (h : ℝ → Normal) (Θ θ)) := by
      rw [M.normalMat_apply, ← hΘ_eq θ]; ext <;> simp <;> ring
    rw [huniq, hsplit, map_add, map_smul, ← hderiv_γ (Θ θ)]
  have hflow_cocycle : ∀ θ v, ∃ V : ℝ → State,
      V 0 = N θ v ∧
      (∀ t ∈ Icc 0 (ret.duration (par, γ θ)),
        HasDerivAt V (fderiv ℝ (fun st => sys.speed (par, st)) (ret.path (par, γ θ) t) (V t)) t) ∧
      V (ret.duration (par, γ θ)) =
        N (Θ θ) (M.normalMat θ v) +
        (fderiv ℝ M.f₁ (θ, h θ) (0, v)) • E (Θ θ) (deriv γ (Θ θ)) +
        (-(fderiv ℝ (fun q => ret.duration (par, q)) (γ θ)
          (fderiv ℝ (wc.chartMap p) (θ, h θ) (0, v)))) •
          sys.speed (par, chart.embed (par.1, γ (Θ θ))) := by
    intro θ v
    let w := fderiv ℝ (wc.chartMap p) (θ, h θ) (0, v)
    let V : ℝ → State := fun t => fderiv ℝ (fun q => ret.path (par, q) t) (γ θ) w
    have hnear_q : ∀ᶠ q in 𝓝 (γ θ), ‖(par, q)‖ ≤ env.r_env := by
      have hmem : (par, γ θ) ∈ Metric.ball (0 : Input) env.r_env := by
        rw [Metric.mem_ball, dist_zero_right]; exact hγ_lt θ
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
        (Metric.isOpen_ball.mem_nhds hmem)] with q hq
      exact (by simpa [Metric.mem_ball, dist_zero_right] using hq : ‖(par, q)‖ < env.r_env).le
    have hstart_ev : ∀ᶠ q in 𝓝 (γ θ), ret.path (par, q) 0 = chart.embed (par.1, q) :=
      hnear_q.mono fun q hq => (env.hseg (par, q) hq).start
    have hode_ev : ∀ᶠ q in 𝓝 (γ θ), ∀ t ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2),
        HasDerivAt (ret.path (par, q)) (sys.speed (par, ret.path (par, q) t)) t :=
      hnear_q.mono fun q hq t ht => (env.hseg (par, q) hq).moves t
        ⟨by linarith [cyc.positive, ht.1], by linarith [cyc.positive, ht.2]⟩
    have hwin_sub : Icc (-cyc.period / 4) (3 * cyc.period / 2) ⊆ Icc (-cyc.period / 2) (7 * cyc.period / 4) :=
      fun t ht => ⟨by linarith [cyc.positive, ht.1], by linarith [cyc.positive, ht.2]⟩
    have ⟨hV0, hVode⟩ := ret_path_variational_ode ret (env.hseg (par, γ θ) (hγ_bd θ))
      (fun t ht => env.hpath_cd (par, γ θ) (hγ_bd θ) t (hwin_sub ht)) hstart_ev hode_ev w
    let τθ := ret.duration (par, γ θ)
    have hdur_θ := env.hdur_bd (par, γ θ) (hγ_bd θ)
    have hτ_mem : τθ ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2) :=
      ⟨by linarith [cyc.positive], by linarith [cyc.positive]⟩
    have hland_ev : (fun q => ret.path (par, q) (ret.duration (par, q))) =ᶠ[𝓝 (γ θ)]
        (fun q => chart.embed (par.1, step ret.K par q)) :=
      hnear_q.mono fun q hq => env.hland (par, q) hq
    let Φ : Sect × ℝ → State := fun arg => ret.path (par, arg.1) arg.2
    have hΦ_d := (((env.hpath_cd (par, γ θ) (hγ_bd θ) τθ (hwin_sub hτ_mem)).comp (γ θ, τθ)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)).differentiableAt (by simp)).hasFDerivAt
    have hdur_d := ((env.hdur_cd (par, γ θ) (hγ_bd θ)).comp (γ θ)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp) |>.hasFDerivAt
    have hL := (hΦ_d.comp (γ θ) ((hasFDerivAt_id (γ θ)).prodMk hdur_d)).congr_of_eventuallyEq hland_ev.symm
    have hR : HasFDerivAt (fun q => chart.embed (par.1, step ret.K par q))
        ((E (Θ θ)).comp (fderiv ℝ (step ret.K par) (γ θ))) (γ θ) := by
      have hemb0 : HasFDerivAt (fun q => chart.embed (par.1, q)) (E (Θ θ)) (step ret.K par (γ θ)) := by
        rw [hγ_inv θ]; exact ((env.hemb_cd (par, γ (Θ θ)) (hγ_bd _)).differentiableAt (by simp)).hasFDerivAt
      exact hemb0.comp (γ θ) ((env.hstep_cd (par, γ θ) (hγ_bd θ)).differentiableAt (by simp)).hasFDerivAt
    have heq_fderiv := DFunLike.congr_fun (hL.unique hR) w
    have hq_d : HasFDerivAt (fun q => ret.path (par, q) τθ)
        ((fderiv ℝ Φ (γ θ, τθ)).comp (ContinuousLinearMap.inl ℝ Sect ℝ)) (γ θ) :=
      HasFDerivAt.comp (g := Φ) (f := fun q : Sect => (q, τθ)) (γ θ) hΦ_d
        ((hasFDerivAt_id (γ θ)).prodMk (hasFDerivAt_const τθ (γ θ)))
    have ht_d : HasDerivAt (ret.path (par, γ θ)) (fderiv ℝ Φ (γ θ, τθ) (0, 1)) τθ :=
      hΦ_d.comp_hasDerivAt τθ ((hasDerivAt_const τθ (γ θ)).prodMk (hasDerivAt_id τθ))
    have ht_ode := (env.hseg (par, γ θ) (hγ_bd θ)).moves τθ
      ⟨by linarith [cyc.positive, hdur_θ.1], by linarith [cyc.positive, hdur_θ.2]⟩
    have hsp_eq : fderiv ℝ Φ (γ θ, τθ) (0, 1) = sys.speed (par, chart.embed (par.1, γ (Θ θ))) := by
      rw [ht_d.unique ht_ode, show ret.path (par, γ θ) τθ = chart.embed (par.1, γ (Θ θ)) by
        rw [env.hland (par, γ θ) (hγ_bd θ), Chart.exit, hγ_inv]]
    have hLHS_exp : fderiv ℝ Φ (γ θ, τθ) (w, fderiv ℝ (fun q => ret.duration (par, q)) (γ θ) w) =
        V τθ + (fderiv ℝ (fun q => ret.duration (par, q)) (γ θ) w) •
          sys.speed (par, chart.embed (par.1, γ (Θ θ))) := by
      have hspl : (w, fderiv ℝ (fun q => ret.duration (par, q)) (γ θ) w) =
          (w, (0 : ℝ)) + (fderiv ℝ (fun q => ret.duration (par, q)) (γ θ) w) • ((0 : Sect), (1 : ℝ)) := by
        ext <;> simp
      rw [hspl, map_add, map_smul, hsp_eq]
      have h1 := DFunLike.congr_fun hq_d.fderiv w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h1
      rw [← h1]
    have hRHS_exp : E (Θ θ) (fderiv ℝ (step ret.K par) (γ θ) w) =
        N (Θ θ) (M.normalMat θ v) + (fderiv ℝ M.f₁ (θ, h θ) (0, v)) • E (Θ θ) (deriv γ (Θ θ)) := by
      rw [hcm_conj_d θ v, map_add, map_smul]; rfl
    have hcomb : V τθ + (fderiv ℝ (fun q => ret.duration (par, q)) (γ θ) w) •
        sys.speed (par, chart.embed (par.1, γ (Θ θ))) =
        N (Θ θ) (M.normalMat θ v) + (fderiv ℝ M.f₁ (θ, h θ) (0, v)) • E (Θ θ) (deriv γ (Θ θ)) := by
      rw [← hLHS_exp, ← hRHS_exp]; exact heq_fderiv
    refine ⟨V, hV0,
      fun t ht => hVode t ⟨by linarith [cyc.positive, ht.1], by linarith [cyc.positive, ht.2]⟩, ?_⟩
    rw [neg_smul, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq hcomb
  -- Build the 2D torus tangent frame `T_frame(θ) (a, b) = a • T_circ θ + (b * s_f) • T_flow θ`
  let T_circ : ℝ → State := fun θ => E θ (deriv γ θ)
  let T_flow : ℝ → State := fun θ => sys.speed (par, chart.embed (par.1, γ θ))
  let κ : ℝ → ℝ := fun θ => deriv (fun φ => ret.duration (par, γ φ)) θ
  have hΘ_cd : ContDiff ℝ 2 Θ := by
    have : Θ = M.theta h := funext hΘ_eq
    rw [this]; exact M.theta_fixedGraph_contDiff.1
  have hΘ_per : ∀ θ, Θ (θ + 2 * Real.pi) = Θ θ + 2 * Real.pi :=
    wc.Θ_per p hδp hδl hvp hvl hsign
  have hΘ'_cont : Continuous (deriv Θ) := hΘ_cd.continuous_deriv (by norm_num)
  have hΘ'_per : ∀ θ, deriv Θ (θ + 2 * Real.pi) = deriv Θ θ := fun θ => by
    have h1 : HasDerivAt (fun x => Θ (x + 2 * Real.pi)) (deriv Θ (θ + 2 * Real.pi) * 1) θ :=
      (hΘ_cd.differentiable (by norm_num) (θ + 2 * Real.pi)).hasDerivAt.comp θ
        ((hasDerivAt_id θ).add_const (2 * Real.pi))
    rw [mul_one] at h1
    have h2 : HasDerivAt (fun x => Θ x + 2 * Real.pi) (deriv Θ θ) θ :=
      (hΘ_cd.differentiable (by norm_num) θ).hasDerivAt.add_const (2 * Real.pi)
    have heq : (fun x => Θ (x + 2 * Real.pi)) = fun x => Θ x + 2 * Real.pi := funext hΘ_per
    rw [heq] at h1
    exact h1.unique h2
  have hΘ'_bd : ∀ θ, |deriv Θ θ - 1| ≤ M.b := fun θ => by
    have hγ_d : HasDerivAt (fun t : ℝ => (t, h t)) (1, deriv (h : ℝ → Normal) θ) θ :=
      (hasDerivAt_id θ).prodMk (hh_cd.differentiable (by norm_num) θ).hasDerivAt
    have hf_d : HasDerivAt (fun t => M.f₁ (t, h t))
        (fderiv ℝ M.f₁ (θ, h θ) (1, deriv (h : ℝ → Normal) θ)) θ :=
      (M.hf₁_smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt θ hγ_d
    have hth_d : deriv Θ θ = 1 + fderiv ℝ M.f₁ (θ, h θ) (1, deriv (h : ℝ → Normal) θ) := by
      have : Θ = M.theta h := funext hΘ_eq
      rw [this]; exact (((hasDerivAt_id θ).add_const M.θ₀).add hf_d).deriv
    have hnorm : ‖((1, deriv (h : ℝ → Normal) θ) : ℝ × Normal)‖ ≤ 1 := by
      rw [Prod.norm_def, norm_one]; exact max_le le_rfl (M.fixedGraph_contDiff.2.1 θ)
    have hfb : ‖fderiv ℝ M.f₁ (θ, h θ)‖ ≤ M.b := by
      simpa [norm_iteratedFDeriv_one] using M.hf₁_bd 1 (by omega) (θ, h θ) (M.fixedGraph_mem.2.1 θ)
    rw [hth_d, add_sub_cancel_left]
    calc |fderiv ℝ M.f₁ (θ, h θ) (1, deriv (h : ℝ → Normal) θ)|
        = ‖fderiv ℝ M.f₁ (θ, h θ) (1, deriv (h : ℝ → Normal) θ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ M.f₁ (θ, h θ)‖ * ‖((1, deriv (h : ℝ → Normal) θ) : ℝ × Normal)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M.b * 1 := mul_le_mul hfb hnorm (norm_nonneg _) M.hb_nonneg
      _ = M.b := mul_one M.b
  have hκ_eq : ∀ θ, κ θ = fderiv ℝ (fun q => ret.duration (par, q)) (γ θ) (deriv γ θ) := fun θ => by
    have hd1 := ((env.hdur_cd (par, γ θ) (hγ_bd θ)).comp (γ θ)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp) |>.hasFDerivAt
    exact (hd1.comp_hasDerivAt θ (hγ_cd.differentiable (by norm_num) θ).hasDerivAt).deriv
  have hκ_cont : Continuous κ := by
    have : κ = fun θ => fderiv ℝ (fun q => ret.duration (par, q)) (γ θ) (deriv γ θ) := funext hκ_eq
    rw [this, continuous_iff_continuousAt]; intro θ
    have hf1 : ContinuousAt (fun x => fderiv ℝ (fun q => ret.duration (par, q)) (γ x)) θ :=
      (((env.hdur_cd (par, γ θ) (hγ_bd θ)).comp (γ θ)
        (contDiffAt_const.prodMk contDiffAt_id)).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt.comp_of_eq
        hγ_cd.continuous.continuousAt rfl
    exact hf1.clm_apply (hγ_cd.continuous_deriv (by norm_num)).continuousAt
  have hκ_per : ∀ θ, κ (θ + 2 * Real.pi) = κ θ := fun θ => by
    have h1 : (fun φ => ret.duration (par, γ φ)) ∘ (fun φ => φ + 2 * Real.pi) =
        fun φ => ret.duration (par, γ φ) := funext fun φ => by simp [hγ_per]
    have hd : HasDerivAt (fun φ => ret.duration (par, γ φ)) (κ (θ + 2 * Real.pi)) (θ + 2 * Real.pi) :=
      (((env.hdur_cd (par, γ (θ + 2 * Real.pi)) (hγ_bd _)).comp (γ (θ + 2 * Real.pi))
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          (θ + 2 * Real.pi) (hγ_cd.differentiable (by norm_num) _).hasDerivAt |>.differentiableAt.hasDerivAt
    have hd_s : HasDerivAt ((fun φ => ret.duration (par, γ φ)) ∘ (fun φ => φ + 2 * Real.pi))
        (κ (θ + 2 * Real.pi)) θ := by
      simpa using hd.comp θ ((hasDerivAt_id θ).add_const (2 * Real.pi))
    rw [h1] at hd_s
    have hd_0 : HasDerivAt (fun φ => ret.duration (par, γ φ)) (κ θ) θ :=
      (((env.hdur_cd (par, γ θ) (hγ_bd θ)).comp (γ θ)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          θ (hγ_cd.differentiable (by norm_num) θ).hasDerivAt |>.differentiableAt.hasDerivAt
    exact hd_s.unique hd_0
  obtain ⟨K_τ, hKτ_nn, hKτ_bd⟩ := perCont_bound κ hκ_cont hκ_per
  let s_f : ℝ := 1 + 16 * K_τ / M.ν
  have hs_f_pos : 0 < s_f := by positivity [M.hν_pos]
  have hκ_div_bd : ∀ θ, |κ θ / s_f| ≤ M.ν / 16 := fun θ => by
    rw [abs_div, abs_of_pos hs_f_pos, div_le_iff₀ hs_f_pos]
    have h1 : |κ θ| ≤ K_τ := by simpa [Real.norm_eq_abs] using hKτ_bd θ
    have h2 : M.ν / 16 * s_f = M.ν / 16 + K_τ := by
      dsimp only [s_f]; field_simp [M.hν_pos.ne']
    linarith [M.hν_pos]
  let B : ℝ → Normal →L[ℝ] Normal := fun θ =>
    (deriv Θ θ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - (κ θ / s_f) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  let B_inv : ℝ → Normal →L[ℝ] Normal := fun θ =>
    ((deriv Θ θ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ + ((κ θ / s_f) * (deriv Θ θ)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hΘ'_pos : ∀ θ, 1 - M.ν / 100 ≤ deriv Θ θ ∧ deriv Θ θ ≤ 1 + M.ν / 100 := fun θ => by
    have h := abs_le.mp (hΘ'_bd θ); have hb := M.b_le_ν_div100
    exact ⟨by linarith, by linarith⟩
  have hΘ'_ne : ∀ θ, deriv Θ θ ≠ 0 := fun θ => by linarith [(hΘ'_pos θ).1, M.hν_lt]
  have hprod_cont : ∀ {f g : ℝ → Normal →L[ℝ] ℝ}, Continuous f → Continuous g →
      Continuous (fun θ => (f θ).prod (g θ)) := fun {f g} hf hg => by
    have : (fun θ => (f θ).prod (g θ)) = fun θ =>
        (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (f θ) + (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (g θ) := by
      funext θ; ext v <;> simp
    rw [this]; exact (continuous_const.clm_comp hf).add (continuous_const.clm_comp hg)
  have hB_cont : Continuous B :=
    hprod_cont (hΘ'_cont.smul continuous_const)
      (continuous_const.sub ((hκ_cont.div_const s_f).smul continuous_const))
  have hB_per : ∀ θ, B (θ + 2 * Real.pi) = B θ := fun θ => by
    simp only [B, hΘ'_per, hκ_per]
  have hBi_cont : Continuous B_inv :=
    hprod_cont ((hΘ'_cont.inv₀ hΘ'_ne).smul continuous_const)
      (continuous_const.add (((hκ_cont.div_const s_f).mul (hΘ'_cont.inv₀ hΘ'_ne)).smul continuous_const))
  have hBi_per : ∀ θ, B_inv (θ + 2 * Real.pi) = B_inv θ := fun θ => by
    simp only [B_inv, hΘ'_per, hκ_per]
  have hBBi : ∀ θ w, B θ (B_inv θ w) = w := fun θ w => by
    have hne := hΘ'_ne θ
    ext <;> simp only [B, B_inv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] <;>
      field_simp [hne] <;> ring
  have hB_bd : ∀ θ w, (1 - M.ν / 4) * ‖w‖ ≤ ‖B θ w‖ ∧ ‖B θ w‖ ≤ (1 + M.ν / 4) * ‖w‖ := fun θ w => by
    have hθ_lo := (hΘ'_pos θ).1; have hθ_hi := (hΘ'_pos θ).2
    have hθ_p : 0 < deriv Θ θ := by linarith [M.hν_lt]
    have hνp := M.hν_pos; have hν2 := M.hν_lt
    have hw_norm : ‖w‖ = max |w.1| |w.2| := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hBw_norm : ‖B θ w‖ = max (deriv Θ θ * |w.1|) |w.2 - (κ θ / s_f) * w.1| := by
      simp only [B, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_pos hθ_p]
    rw [hw_norm, hBw_norm]
    have hterm : |(κ θ / s_f) * w.1| ≤ M.ν / 16 * |w.1| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hκ_div_bd θ) (abs_nonneg _)
    have h2_hi : |w.2 - (κ θ / s_f) * w.1| ≤ |w.2| + M.ν / 16 * |w.1| := by
      have := abs_sub w.2 ((κ θ / s_f) * w.1); linarith
    have h2_lo : |w.2| - M.ν / 16 * |w.1| ≤ |w.2 - (κ θ / s_f) * w.1| := by
      have := abs_sub_abs_le_abs_sub w.2 ((κ θ / s_f) * w.1); linarith
    constructor
    · rcases le_total |w.1| |w.2| with hle | hle
      · rw [max_eq_right hle]
        exact le_trans (by nlinarith [abs_nonneg w.1, abs_nonneg w.2]) (le_max_right _ _)
      · rw [max_eq_left hle]
        exact le_trans (by nlinarith [abs_nonneg w.1]) (le_max_left _ _)
    · exact max_le
        (by nlinarith [le_max_left |w.1| |w.2|, abs_nonneg w.1])
        (by nlinarith [le_max_left |w.1| |w.2|, le_max_right |w.1| |w.2|, abs_nonneg w.1, abs_nonneg w.2])
  have hBi_bd : ∀ θ w, ‖B_inv θ w‖ ≤ (1 - M.ν / 4)⁻¹ * ‖w‖ := fun θ w => by
    have h := (hB_bd θ (B_inv θ w)).1
    rw [hBBi] at h
    exact (le_inv_mul_iff₀ (by linarith [M.hν_lt])).mpr h
  -- Exact variational transport of `T_frame`
  let T_frame : ℝ → Normal → State := fun θ w => w.1 • T_circ θ + (w.2 * s_f) • T_flow θ
  have hT_flow_ode : ∀ θ,
      let V : ℝ → State := fun t => sys.speed (par, ret.path (par, γ θ) t)
      V 0 = T_flow θ ∧
      (∀ t ∈ Icc 0 (ret.duration (par, γ θ)),
        HasDerivAt V (fderiv ℝ (fun st => sys.speed (par, st)) (ret.path (par, γ θ) t) (V t)) t) ∧
      V (ret.duration (par, γ θ)) = T_flow (Θ θ) := fun θ => by
    have hseg := env.hseg (par, γ θ) (hγ_bd θ)
    have hdur := env.hdur_bd (par, γ θ) (hγ_bd θ)
    refine ⟨by change sys.speed (par, ret.path (par, γ θ) 0) = _; rw [hseg.start]; rfl, ?_, ?_⟩
    · intro t ht
      have ht_win : t ∈ cyc.window := ⟨by linarith [cyc.positive, ht.1], by linarith [cyc.positive, ht.2, hdur.2]⟩
      have hmem : (par, ret.path (par, γ θ) t) ∈ sys.dom := (hseg.inside t ht_win).1
      have hsp_cd : ContDiffAt ℝ ∞ (fun st : State => sys.speed (par, st)) (ret.path (par, γ θ) t) := by
        have hdom_cd : ContDiffAt ℝ ∞ sys.speed (par, ret.path (par, γ θ) t) :=
          (sys.smoothFast.contDiffAt (sys.opened.mem_nhds hmem)).prodMk
            (contDiffAt_fst.snd.smul (sys.smoothSlow.contDiffAt (sys.opened.mem_nhds hmem)))
        exact hdom_cd.comp (ret.path (par, γ θ) t) (contDiffAt_const.prodMk contDiffAt_id)
      exact (hsp_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hseg.moves t ht_win)
    · change sys.speed (par, ret.path (par, γ θ) (ret.duration (par, γ θ))) = _
      rw [env.hland (par, γ θ) (hγ_bd θ), Chart.exit, hγ_inv θ]
  have hT_circ_ode : ∀ θ,
      ∃ V : ℝ → State,
        V 0 = T_circ θ ∧
        (∀ t ∈ Icc 0 (ret.duration (par, γ θ)),
          HasDerivAt V (fderiv ℝ (fun st => sys.speed (par, st)) (ret.path (par, γ θ) t) (V t)) t) ∧
        V (ret.duration (par, γ θ)) = deriv Θ θ • T_circ (Θ θ) - κ θ • T_flow (Θ θ) := fun θ => by
    let w := deriv γ θ
    let V : ℝ → State := fun t => fderiv ℝ (fun q => ret.path (par, q) t) (γ θ) w
    have hnear_q : ∀ᶠ q in 𝓝 (γ θ), ‖(par, q)‖ ≤ env.r_env := by
      have hmem : (par, γ θ) ∈ Metric.ball (0 : Input) env.r_env := by
        rw [Metric.mem_ball, dist_zero_right]; exact hγ_lt θ
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
        (Metric.isOpen_ball.mem_nhds hmem)] with q hq
      exact (by simpa [Metric.mem_ball, dist_zero_right] using hq : ‖(par, q)‖ < env.r_env).le
    have hstart_ev : ∀ᶠ q in 𝓝 (γ θ), ret.path (par, q) 0 = chart.embed (par.1, q) :=
      hnear_q.mono fun q hq => (env.hseg (par, q) hq).start
    have hode_ev : ∀ᶠ q in 𝓝 (γ θ), ∀ t ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2),
        HasDerivAt (ret.path (par, q)) (sys.speed (par, ret.path (par, q) t)) t :=
      hnear_q.mono fun q hq t ht => (env.hseg (par, q) hq).moves t
        ⟨by linarith [cyc.positive, ht.1], by linarith [cyc.positive, ht.2]⟩
    have hwin_sub : Icc (-cyc.period / 4) (3 * cyc.period / 2) ⊆ Icc (-cyc.period / 2) (7 * cyc.period / 4) :=
      fun t ht => ⟨by linarith [cyc.positive, ht.1], by linarith [cyc.positive, ht.2]⟩
    obtain ⟨hV0, hVode⟩ := ret_path_variational_ode ret (env.hseg (par, γ θ) (hγ_bd θ))
      (fun t ht => env.hpath_cd (par, γ θ) (hγ_bd θ) t (hwin_sub ht)) hstart_ev hode_ev w
    let τθ := ret.duration (par, γ θ)
    have hdur_θ := env.hdur_bd (par, γ θ) (hγ_bd θ)
    have hτ_mem : τθ ∈ Icc (-cyc.period / 4) (3 * cyc.period / 2) :=
      ⟨by linarith [cyc.positive], by linarith [cyc.positive]⟩
    have hland_ev : (fun q => ret.path (par, q) (ret.duration (par, q))) =ᶠ[𝓝 (γ θ)]
        (fun q => chart.embed (par.1, step ret.K par q)) :=
      hnear_q.mono fun q hq => env.hland (par, q) hq
    let Φ : Sect × ℝ → State := fun arg => ret.path (par, arg.1) arg.2
    have hΦ_d := (((env.hpath_cd (par, γ θ) (hγ_bd θ) τθ (hwin_sub hτ_mem)).comp (γ θ, τθ)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)).differentiableAt (by simp)).hasFDerivAt
    have hdur_d := ((env.hdur_cd (par, γ θ) (hγ_bd θ)).comp (γ θ)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp) |>.hasFDerivAt
    have hL := (hΦ_d.comp (γ θ) ((hasFDerivAt_id (γ θ)).prodMk hdur_d)).congr_of_eventuallyEq hland_ev.symm
    have hR : HasFDerivAt (fun q => chart.embed (par.1, step ret.K par q))
        ((E (Θ θ)).comp (fderiv ℝ (step ret.K par) (γ θ))) (γ θ) := by
      have hemb0 : HasFDerivAt (fun q => chart.embed (par.1, q)) (E (Θ θ)) (step ret.K par (γ θ)) := by
        rw [hγ_inv θ]; exact ((env.hemb_cd (par, γ (Θ θ)) (hγ_bd _)).differentiableAt (by simp)).hasFDerivAt
      exact hemb0.comp (γ θ) ((env.hstep_cd (par, γ θ) (hγ_bd θ)).differentiableAt (by simp)).hasFDerivAt
    have heq_fderiv : fderiv ℝ Φ (γ θ, τθ) (w, fderiv ℝ (fun q => ret.duration (par, q)) (γ θ) w) =
        E (Θ θ) (fderiv ℝ (step ret.K par) (γ θ) w) :=
      DFunLike.congr_fun (hL.unique hR) w
    have hq_d : HasFDerivAt (fun q => ret.path (par, q) τθ)
        ((fderiv ℝ Φ (γ θ, τθ)).comp (ContinuousLinearMap.inl ℝ Sect ℝ)) (γ θ) :=
      HasFDerivAt.comp (g := Φ) (f := fun q : Sect => (q, τθ)) (γ θ) hΦ_d
        ((hasFDerivAt_id (γ θ)).prodMk (hasFDerivAt_const τθ (γ θ)))
    have ht_d : HasDerivAt (ret.path (par, γ θ)) (fderiv ℝ Φ (γ θ, τθ) (0, 1)) τθ :=
      hΦ_d.comp_hasDerivAt τθ ((hasDerivAt_const τθ (γ θ)).prodMk (hasDerivAt_id τθ))
    have ht_ode := (env.hseg (par, γ θ) (hγ_bd θ)).moves τθ
      ⟨by linarith [cyc.positive, hdur_θ.1], by linarith [cyc.positive, hdur_θ.2]⟩
    have hsp_eq : fderiv ℝ Φ (γ θ, τθ) (0, 1) = T_flow (Θ θ) := by
      have h1 := ht_d.unique ht_ode
      rw [h1]; dsimp only [T_flow]
      rw [show ret.path (par, γ θ) τθ = chart.embed (par.1, γ (Θ θ)) by
        rw [env.hland (par, γ θ) (hγ_bd θ), Chart.exit, hγ_inv]]
    have hLHS_exp : fderiv ℝ Φ (γ θ, τθ) (w, fderiv ℝ (fun q => ret.duration (par, q)) (γ θ) w) =
        V τθ + κ θ • T_flow (Θ θ) := by
      have hspl : (w, fderiv ℝ (fun q => ret.duration (par, q)) (γ θ) w) =
          (w, (0 : ℝ)) + (κ θ) • ((0 : Sect), (1 : ℝ)) := by
        rw [hκ_eq θ]; exact Prod.ext (by simp) (by simp [w])
      rw [hspl, map_add, map_smul, hsp_eq]
      have h1 := DFunLike.congr_fun hq_d.fderiv w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h1
      exact congrArg (· + κ θ • T_flow (Θ θ)) h1.symm
    have hstep_γ : fderiv ℝ (step ret.K par) (γ θ) w = deriv Θ θ • deriv γ (Θ θ) := by
      have h1 : HasDerivAt (fun φ => step ret.K par (γ φ))
          (fderiv ℝ (step ret.K par) (γ θ) w) θ :=
        ((env.hstep_cd (par, γ θ) (hγ_bd θ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          θ (hγ_cd.differentiable (by norm_num) θ).hasDerivAt
      have h2 : HasDerivAt (fun φ => γ (Θ φ)) (deriv Θ θ • deriv γ (Θ θ)) θ :=
        ((hγ_cd.differentiable (by norm_num) (Θ θ)).hasDerivAt).scomp θ
          (hΘ_cd.differentiable (by norm_num) θ).hasDerivAt
      have heq_f : (fun φ => step ret.K par (γ φ)) = fun φ => γ (Θ φ) := funext hγ_inv
      rw [heq_f] at h1
      exact h1.unique h2
    refine ⟨V, hV0,
      fun t ht => hVode t ⟨by linarith [cyc.positive, ht.1], by linarith [cyc.positive, ht.2]⟩, ?_⟩
    have hcomb : V τθ + κ θ • T_flow (Θ θ) = deriv Θ θ • T_circ (Θ θ) := by
      rw [← hLHS_exp, heq_fderiv, hstep_γ, map_smul]
    exact eq_sub_of_add_eq hcomb
  have hT_ode : ∀ θ w, ∃ V : ℝ → State,
      V 0 = T_frame θ w ∧
      (∀ t ∈ Icc 0 (ret.duration (par, γ θ)),
        HasDerivAt V (fderiv ℝ (fun st => sys.speed (par, st)) (ret.path (par, γ θ) t) (V t)) t) ∧
      V (ret.duration (par, γ θ)) = T_frame (Θ θ) (B θ w) := fun θ w => by
    obtain ⟨Vc, hVc0, hVc_ode, hVc_end⟩ := hT_circ_ode θ
    let Vf : ℝ → State := fun t => sys.speed (par, ret.path (par, γ θ) t)
    obtain ⟨hVf0, hVf_ode, hVf_end⟩ := hT_flow_ode θ
    dsimp only at hVf0 hVf_end
    let V : ℝ → State := fun t => w.1 • Vc t + (w.2 * s_f) • Vf t
    refine ⟨V, by dsimp only [V, Vf, T_frame]; rw [hVc0, hVf0], fun t ht => ?_, ?_⟩
    · have h1 := ((hVc_ode t ht).const_smul w.1).add ((hVf_ode t ht).const_smul (w.2 * s_f))
      exact h1.congr_deriv (by dsimp only [V, Vf]; simp only [map_add, map_smul])
    · dsimp only [V, Vf]
      rw [hVc_end, hVf_end]
      simp only [T_frame, B, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, smul_sub, smul_smul]
      have hcoef : (w.2 - κ θ / s_f * w.1) * s_f = w.2 * s_f - w.1 * κ θ := by
        field_simp [hs_f_pos.ne']
      rw [hcoef, sub_smul, mul_comm w.1 (deriv Θ θ)]; abel
  -- Build continuous `2π`-periodic tangent remainder `C : ℝ → Normal →L[ℝ] Normal`
  let c1_clm : ℝ → Normal →L[ℝ] ℝ := fun θ =>
    (fderiv ℝ M.f₁ (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal)
  let c2_clm : ℝ → Normal →L[ℝ] ℝ := fun θ =>
    -((fderiv ℝ (fun q => ret.duration (par, q)) (γ θ)).comp
      ((fderiv ℝ (wc.chartMap p) (θ, h θ)).comp (ContinuousLinearMap.inr ℝ ℝ Normal)))
  let C : ℝ → Normal →L[ℝ] Normal := fun θ => (c1_clm θ).prod (s_f⁻¹ • c2_clm θ)
  have hc1_cont : Continuous c1_clm := by
    rw [continuous_iff_continuousAt]; intro θ
    have hf1 : ContinuousAt (fun x => fderiv ℝ M.f₁ (x, h x)) θ :=
      ((M.hf₁_smooth.contDiffAt.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).continuousAt.comp_of_eq
        (continuousAt_id.prodMk hh_cd.continuous.continuousAt) rfl)
    exact hf1.clm_comp continuousAt_const
  have hc1_per : ∀ θ, c1_clm (θ + 2 * Real.pi) = c1_clm θ := fun θ => by
    have hshift : (M.f₁ ∘ fun q : ℝ × Normal => q + (2 * Real.pi, 0)) = M.f₁ :=
      funext fun q => by simpa [Prod.add_def] using M.hf₁_per q.1 q.2
    have hpt : (θ, h θ) + (2 * Real.pi, 0) = (θ + 2 * Real.pi, h (θ + 2 * Real.pi)) := by
      have hp : h (θ + 2 * Real.pi) = h θ := M.fixedGraph_mem.1 θ
      exact Prod.ext rfl (by change h θ + 0 = h (θ + 2 * Real.pi); rw [add_zero, hp])
    have hfd_per : fderiv ℝ M.f₁ (θ + 2 * Real.pi, h (θ + 2 * Real.pi)) = fderiv ℝ M.f₁ (θ, h θ) := by
      have hd1' : HasFDerivAt (M.f₁ ∘ fun q : ℝ × Normal => q + (2 * Real.pi, 0))
          (fderiv ℝ M.f₁ (θ + 2 * Real.pi, h (θ + 2 * Real.pi))) (θ, h θ) := by
        have hcomp : HasFDerivAt M.f₁
            (fderiv ℝ M.f₁ (θ + 2 * Real.pi, h (θ + 2 * Real.pi)))
            ((θ, h θ) + (2 * Real.pi, 0)) := by
          rw [hpt]; exact (M.hf₁_smooth.differentiable (by norm_num) _).hasFDerivAt
        simpa using hcomp.comp (θ, h θ) ((hasFDerivAt_id (θ, h θ)).add_const (2 * Real.pi, 0))
      rw [hshift] at hd1'
      exact hd1'.unique (M.hf₁_smooth.differentiable (by norm_num) _).hasFDerivAt
    dsimp only [c1_clm]; rw [hfd_per]
  have hc2_cont : Continuous c2_clm := by
    rw [continuous_iff_continuousAt]; intro θ
    have hdd : ContinuousAt (fun x => fderiv ℝ (fun q => ret.duration (par, q)) (γ x)) θ :=
      (((env.hdur_cd (par, γ θ) (hγ_bd θ)).comp (γ θ)
        (contDiffAt_const.prodMk contDiffAt_id)).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt.comp_of_eq
        hγ_cd.continuous.continuousAt rfl
    have hcm : ContinuousAt (fun x => fderiv ℝ (wc.chartMap p) (x, h x)) θ :=
      ((hcm_cd θ).fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).continuousAt.comp_of_eq
        (continuousAt_id.prodMk hh_cd.continuous.continuousAt) rfl
    exact (hdd.clm_comp (hcm.clm_comp continuousAt_const)).neg
  have hc2_per : ∀ θ, c2_clm (θ + 2 * Real.pi) = c2_clm θ := fun θ => by
    have hshift : (wc.chartMap p ∘ fun q : ℝ × Normal => q + (2 * Real.pi, 0)) = wc.chartMap p :=
      funext fun q => by simpa [Prod.add_def] using wc.chartMap_per p q.1 q.2
    have hpt : (θ, h θ) + (2 * Real.pi, 0) = (θ + 2 * Real.pi, h (θ + 2 * Real.pi)) := by
      have hp : h (θ + 2 * Real.pi) = h θ := M.fixedGraph_mem.1 θ
      exact Prod.ext rfl (by change h θ + 0 = h (θ + 2 * Real.pi); rw [add_zero, hp])
    have hfd_per : fderiv ℝ (wc.chartMap p) (θ + 2 * Real.pi, h (θ + 2 * Real.pi)) =
        fderiv ℝ (wc.chartMap p) (θ, h θ) := by
      have hd1' : HasFDerivAt (wc.chartMap p ∘ fun q : ℝ × Normal => q + (2 * Real.pi, 0))
          (fderiv ℝ (wc.chartMap p) (θ + 2 * Real.pi, h (θ + 2 * Real.pi))) (θ, h θ) := by
        have hcomp : HasFDerivAt (wc.chartMap p)
            (fderiv ℝ (wc.chartMap p) (θ + 2 * Real.pi, h (θ + 2 * Real.pi)))
            ((θ, h θ) + (2 * Real.pi, 0)) := by
          rw [hpt]; exact ((hcm_cd (θ + 2 * Real.pi)).differentiableAt (by norm_num)).hasFDerivAt
        simpa using hcomp.comp (θ, h θ) ((hasFDerivAt_id (θ, h θ)).add_const (2 * Real.pi, 0))
      rw [hshift] at hd1'
      exact hd1'.unique ((hcm_cd θ).differentiableAt (by norm_num)).hasFDerivAt
    dsimp only [c2_clm]; rw [hγ_per, hfd_per]
  have hC_cont : Continuous C := hprod_cont hc1_cont ((continuous_const (y := s_f⁻¹)).smul hc2_cont)
  have hC_per : ∀ θ, C (θ + 2 * Real.pi) = C θ := fun θ => by
    simp only [C, hc1_per, hc2_per]
  -- Solve the cohomological equation `B θ (L θ v) + C θ v = L (Θ θ) (M.normalMat θ v)`
  have hnh := wc.box_nh p hδp hδl hvp hvl hsign
  let Ψ : ℝ → ℝ := M.thetaInv h M.fixedGraph_mem
  have hΨ_cont : Continuous Ψ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨1 + 2 * M.b, by linarith [M.hb_nonneg]⟩)
      fun s₁ s₂ => by
        show |M.thetaInv h M.fixedGraph_mem s₁ - M.thetaInv h M.fixedGraph_mem s₂| ≤
          (1 + 2 * M.b) * |s₁ - s₂|
        exact M.thetaInv_lip h M.fixedGraph_mem s₁ s₂).continuous
  have hΨ_per : ∀ φ, Ψ (φ + 2 * Real.pi) = Ψ φ + 2 * Real.pi :=
    M.thetaInv_add_two_pi h M.fixedGraph_mem
  have hΨΘ : ∀ θ, Ψ (Θ θ) = θ := fun θ => by
    rw [hΘ_eq θ]; exact M.thetaInv_theta h M.fixedGraph_mem θ
  have hL_ex : ∃ L : ℝ → Normal →L[ℝ] Normal,
      Continuous L ∧ (∀ θ, L (θ + 2 * Real.pi) = L θ) ∧
      (∀ θ v, B θ (L θ v) + C θ v = L (Θ θ) (M.normalMat θ v)) := by
    have hsd_cases : M.stableDim = 2 ∨ M.stableDim = 0 ∨ M.stableDim = 1 := by
      unfold BoxMap.stableDim; cases M.isStable₁ <;> cases M.isStable₂ <;> simp
    rcases hsd_cases with h2 | h0 | h1
    · exact solve_cohom_stable M.hν_pos M.hν_lt hΘ_cd.continuous hΘ_per
        M.normalMat_continuous M.normalMat_per hB_cont hB_per hBi_cont hBi_per
        hC_cont hC_per hBBi (hnh.1 h2) hBi_bd
    · obtain ⟨A_inv, hAic, hAip, _, hAiA, hAi_bd⟩ :=
        invert_expanding_mat M.normalMat M.normalMat_continuous M.normalMat_per
          (by linarith [M.hν_pos]) (hnh.2.1 h0)
      exact solve_cohom_unstable M.hν_pos M.hν_lt hΨ_cont hΨ_per hΨΘ
        hB_cont hB_per hAic hAip hC_cont hC_per hAiA (fun θ w => (hB_bd θ w).2) hAi_bd
    · obtain ⟨vs, vu, hcs, hcu, hps, hpu, hdet, hms, hmu⟩ := hnh.2.2 h1
      exact solve_cohom_mixed M.hν_pos M.hν_lt hΘ_cd.continuous hΘ_per hΨ_cont hΨ_per hΨΘ
        M.normalMat_continuous M.normalMat_per hB_cont hB_per hBi_cont hBi_per
        hC_cont hC_per hBBi (fun θ w => (hB_bd θ w).2) hBi_bd
        hcs hcu hps hpu hdet (fun θ => by rw [hΘ_eq θ]; exact hms θ)
        (fun θ => by rw [hΘ_eq θ]; exact hmu θ)
  obtain ⟨L, hL_cont, hL_per, hL_eq⟩ := hL_ex
  -- Graph-corrected invariant normal bundle `N' θ = N θ + T_clm θ ∘ L θ`
  let T_clm : ℝ → Normal →L[ℝ] State := fun θ =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (T_circ θ) +
    (s_f • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (T_flow θ)
  have hT_circ_cont : Continuous T_circ :=
    hE_cont.clm_apply (hγ_cd.continuous_deriv (by norm_num))
  have hT_flow_cont : Continuous T_flow := by
    rw [continuous_iff_continuousAt]; intro θ
    have hmem : (par, chart.embed (par.1, γ θ)) ∈ sys.dom := by
      have := (env.hseg (par, γ θ) (hγ_bd θ)).inside 0 ⟨by linarith [cyc.positive], by linarith [cyc.positive]⟩
      rw [(env.hseg (par, γ θ) (hγ_bd θ)).start] at this; exact this.1
    have hsp_c : ContinuousAt (fun st : State => sys.speed (par, st)) (chart.embed (par.1, γ θ)) :=
      ((sys.smoothFast.contDiffAt (sys.opened.mem_nhds hmem)).prodMk
        (contDiffAt_fst.snd.smul (sys.smoothSlow.contDiffAt (sys.opened.mem_nhds hmem)))).continuousAt.comp_of_eq
        (continuousAt_const.prodMk continuousAt_id) rfl
    have hemb_c : ContinuousAt (fun x => chart.embed (par.1, γ x)) θ :=
      (env.hemb_cd (par, γ θ) (hγ_bd θ)).continuousAt.comp_of_eq hγ_cd.continuous.continuousAt rfl
    exact hsp_c.comp_of_eq hemb_c rfl
  have hT_clm_cont : Continuous T_clm :=
    ((ContinuousLinearMap.smulRightL ℝ Normal State (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp hT_circ_cont).add
      ((ContinuousLinearMap.smulRightL ℝ Normal State (s_f • ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp hT_flow_cont)
  have hT_clm_per : ∀ θ, T_clm (θ + 2 * Real.pi) = T_clm θ := fun θ => by
    have hdc : deriv γ (θ + 2 * Real.pi) = deriv γ θ := by
      have h1 : HasDerivAt (fun x => γ (x + 2 * Real.pi)) (deriv γ (θ + 2 * Real.pi)) θ :=
        (((hγ_cd.differentiable (by norm_num) (θ + 2 * Real.pi)).hasDerivAt).scomp θ
          ((hasDerivAt_id θ).add_const (2 * Real.pi))).congr_deriv (one_smul _ _)
      have he : (fun x => γ (x + 2 * Real.pi)) = γ := funext hγ_per
      rw [he] at h1
      exact h1.unique (hγ_cd.differentiable (by norm_num) θ).hasDerivAt
    simp only [T_clm, T_circ, T_flow, hE_per, hdc, hγ_per]
  have hT_clm_apply : ∀ θ w, T_clm θ w = T_frame θ w := fun θ w => by
    simp only [T_clm, T_frame, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_comm s_f w.2]
  let N' : ℝ → Normal →L[ℝ] State := fun θ => N θ + (T_clm θ).comp (L θ)
  have hN'_cont : Continuous N' := hN_cont.add (hT_clm_cont.clm_comp hL_cont)
  have hN'_per : ∀ θ, N' (θ + 2 * Real.pi) = N' θ := fun θ => by
    simp only [N', hN_per, hT_clm_per, hL_per]
  have hN'_trans : ∀ (θ : ℝ) (v w : Normal), N' θ v + T_frame θ w = 0 → v = 0 ∧ w = 0 := by
    intro θ v w hz
    have hre : N θ v + (L θ v + w).1 • T_circ θ + ((L θ v + w).2 * s_f) • T_flow θ = 0 := by
      have : N' θ v + T_frame θ w =
          N θ v + (L θ v + w).1 • T_circ θ + ((L θ v + w).2 * s_f) • T_flow θ := by
        simp only [N', add_apply, ContinuousLinearMap.comp_apply,
          hT_clm_apply, T_frame, Prod.fst_add, Prod.snd_add, add_mul, add_smul]
        abel
      rwa [← this]
    obtain ⟨hv0, h1, h2⟩ := hN_trans θ v (L θ v + w).1 ((L θ v + w).2 * s_f) hre
    have hLv0 : L θ v = 0 := by rw [hv0, map_zero]
    rw [hLv0, zero_add] at h1 h2
    exact ⟨hv0, Prod.ext h1 ((mul_eq_zero.mp h2).resolve_right hs_f_pos.ne')⟩
  have hN'_ode : ∀ θ v, ∃ V : ℝ → State,
      V 0 = N' θ v ∧
      (∀ t ∈ Icc 0 (ret.duration (par, γ θ)),
        HasDerivAt V (fderiv ℝ (fun st => sys.speed (par, st)) (ret.path (par, γ θ) t) (V t)) t) ∧
      V (ret.duration (par, γ θ)) = N' (Θ θ) (M.normalMat θ v) := by
    intro θ v
    obtain ⟨Vn, hVn0, hVn_ode, hVn_end⟩ := hflow_cocycle θ v
    obtain ⟨Vt, hVt0, hVt_ode, hVt_end⟩ := hT_ode θ (L θ v)
    let V : ℝ → State := fun t => Vn t + Vt t
    refine ⟨V, ?_, ?_, ?_⟩
    · simp only [V, hVn0, hVt0, N', add_apply, ContinuousLinearMap.comp_apply, hT_clm_apply]
    · intro t ht
      exact ((hVn_ode t ht).add (hVt_ode t ht)).congr_deriv (map_add _ _ _).symm
    · have hC_eq :
          (fderiv ℝ M.f₁ (θ, h θ) (0, v)) • T_circ (Θ θ) +
          (-(fderiv ℝ (fun q => ret.duration (par, q)) (γ θ)
            (fderiv ℝ (wc.chartMap p) (θ, h θ) (0, v)))) • T_flow (Θ θ) =
          T_frame (Θ θ) (C θ v) := by
        have hinv : s_f⁻¹ *
            (-(fderiv ℝ (fun q => ret.duration (par, q)) (γ θ)
              (fderiv ℝ (wc.chartMap p) (θ, h θ) (0, v)))) * s_f =
            -(fderiv ℝ (fun q => ret.duration (par, q)) (γ θ)
              (fderiv ℝ (wc.chartMap p) (θ, h θ) (0, v))) := by
          field_simp [hs_f_pos.ne']
        simp only [T_frame, C, c1_clm, c2_clm, ContinuousLinearMap.prod_apply,
          smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inr_apply, smul_eq_mul, hinv]
      have hVn_end' : Vn (ret.duration (par, γ θ)) =
          N (Θ θ) (M.normalMat θ v) + T_frame (Θ θ) (C θ v) := by
        rw [hVn_end, add_assoc, hC_eq]
      dsimp only [V]
      rw [hVn_end', hVt_end]
      simp only [N', add_apply, ContinuousLinearMap.comp_apply, hT_clm_apply]
      have hT_add : T_frame (Θ θ) (C θ v) + T_frame (Θ θ) (B θ (L θ v)) =
          T_frame (Θ θ) (B θ (L θ v) + C θ v) := by
        rw [← hT_clm_apply, ← hT_clm_apply, ← hT_clm_apply, ← map_add, add_comm]
      rw [add_assoc, hT_add, hL_eq θ v]
  refine ⟨N', M.normalMat, B, s_f, M.ν, 3 * cyc.period / 4, 5 * cyc.period / 4,
    hs_f_pos, M.hν_pos, M.hν_lt, by linarith [cyc.positive],
    fun θ => ⟨(env.hdur_bd (par, γ θ) (hγ_bd θ)).1.le, (env.hdur_bd (par, γ θ) (hγ_bd θ)).2.le⟩,
    hN'_cont, hN'_per, M.normalMat_continuous, M.normalMat_per, hB_cont, hB_per,
    ⟨hN'_trans, hT_ode, hN'_ode⟩, hB_bd, hnh.1, hnh.2.1, fun hsd => by
      obtain ⟨vs, vu, hcs, hcu, hps, hpu, hdet, hms, hmu⟩ := hnh.2.2 hsd
      exact ⟨vs, vu, hcs, hcu, hps, hpu, hdet,
        fun θ => by change ∃ μ, _ ∧ _ = μ • vs (Θ θ); rw [hΘ_eq θ]; exact hms θ,
        fun θ => by change ∃ μ, _ ∧ _ = μ • vu (Θ θ); rw [hΘ_eq θ]; exact hmu θ⟩⟩

/-- Bifurcating embedded `C²` invariant two-tori throughout wedge (2.14),
with shrinking section, 4D flow normal hyperbolicity, and nearby periodic
and dense orbits. -/
structure WedgeTorusData {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (lyap : LyapunovData hyp ret red hc) where
  wc : WedgeCircleData hyp ret red hc lyap
  region : Set State
  rad : ℝ
  r_par : ℝ
  htube : Tube cyc region
  hrad : 0 < rad
  hr_par : 0 < r_par
  htrace : ∀ par : Params, ‖par‖ ≤ r_par →
    ∀ points ⊆ region, IsCompact points → points.Nonempty → Invariant sys par points →
      let hits := traceSet chart par rad points
      IsCompact hits ∧ hits.Nonempty ∧ step ret.K par '' hits = hits ∧
      Covers (sys := sys) chart par rad points
  hpar_sec : ∀ par : Params, ‖par‖ ≤ r_par → ∀ q : Sect, ‖q‖ ≤ rad →
    chart.cut (chart.embed (par.1, q)) = 0 ∧
    chart.read (par.1, chart.embed (par.1, q)) = q ∧
    dist (chart.embed (par.1, q)) (cyc.ref 0) < ret.radius
  ε₀ : ℝ
  c₀ : ℝ
  hε₀ : 0 < ε₀
  hc₀ : 0 < c₀
  torusParam : Params → ℝ × ℝ → State
  torus : Params → Set State
  torus_def : ∀ par, torus par = range (torusParam par)
  torus_embedded : ∀ par, InWedge crit cf ε₀ c₀ par → EmbeddedTorusParam 2 (torusParam par)
  torus_invariant : ∀ par, InWedge crit cf ε₀ c₀ par → Invariant sys par (torus par)
  torus_in_tube : ∀ par, InWedge crit cf ε₀ c₀ par → torus par ⊆ region
  torus_section : ∀ par, InWedge crit cf ε₀ c₀ par →
    traceSet chart par rad (torus par) = range (wc.γ (unscalePar crit par))
  torus_shrink : ∀ par, InWedge crit cf ε₀ c₀ par → ∀ q ∈ traceSet chart par rad (torus par),
    |(q - branch par).1| ≤ wc.C_sh * Real.sqrt |par.1 - crit par.2| ∧
    ‖(q - branch par).2‖ ≤ wc.C_sh * Real.sqrt par.2 * Real.sqrt |par.1 - crit par.2|
  torus_nh : ∀ par, InWedge crit cf ε₀ c₀ par →
    TorusNormalHyperbolicity chart ret par (wc.γ (unscalePar crit par)) (wc.Θ (unscalePar crit par))
      ((if cf.cubic < 0 then 1 else 0) + (if cf.β < 0 then 1 else 0))
  torus_periodic_near : ∀ ε η : ℝ, 0 < ε → ε < ε₀ → 0 < η →
    ∃ μ : ℝ, InWedge crit cf ε₀ c₀ (μ, ε) ∧ |μ - crit ε| < η ∧
      ∃ state ∈ torus (μ, ε), ∃ T > 0, ∃ sup : Set State,
        sup ⊆ torus (μ, ε) ∧ PeriodicAt sys (μ, ε) state T sup
  torus_dense_near : ∀ ε η : ℝ, 0 < ε → ε < ε₀ → 0 < η →
    ∃ μ : ℝ, InWedge crit cf ε₀ c₀ (μ, ε) ∧ |μ - crit ε| < η ∧
      ∀ state ∈ torus (μ, ε), ∀ orb : ℝ → State,
        SolutionOf sys (μ, ε) orb → orb 0 = state → torus (μ, ε) ⊆ closure (range orb)

/-- **§6.3 / Theorem 2.2 eq. (2.14)**: Throughout the nondegenerate wedge (`a > 0`, `L ≠ 0`),
the original 4D flow has a bifurcating embedded `C²` invariant two-torus in a fixed flow tube,
whose section shrinks to `u_*`, with normal hyperbolicity counts matching `(L, β)`, and with
both periodic and dense orbits occurring arbitrarily close to `μ_*(ε)` on the wedge side. -/
theorem SimpleII.wedgeTori {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (ha : 0 < cf.a) (hL : cf.cubic ≠ 0) :
    Nonempty (WedgeTorusData hyp ret red hc lyap) := by
  obtain ⟨wc⟩ := SimpleII.wedgeCircles lyap ha hL
  obtain ⟨env⟩ := build_localSuspEnv hyp ret
  have hbr_zero : branch 0 = 0 := red.graph.initial
  have hbr_cont : ContinuousAt branch 0 := red.graph.smooth.atBase.continuousAt
  have hsc_cont : ContinuousAt (fun p : CPar => scaledPar crit p.1 p.2) 0 := by
    unfold scaledPar
    have hcr : ContinuousAt crit 0 := hc.smooth.atBase.continuousAt
    exact ((hcr.comp_of_eq (continuous_snd.pow 2).continuousAt (by simp)).add
      (((continuous_snd.pow 2).mul continuous_fst).continuousAt)).prodMk
      (continuous_snd.pow 2).continuousAt
  have hbr_sc_near : ∀ᶠ p : CPar in 𝓝 0,
      ‖scaledPar crit p.1 p.2‖ < min (env.r_env / 2) env.r_par ∧
      ‖branch (scaledPar crit p.1 p.2)‖ < env.r_env / 4 := by
    have ht : Tendsto (fun p : CPar => scaledPar crit p.1 p.2) (𝓝 0) (𝓝 0) := by
      have h0 : scaledPar crit (0 : CPar).1 (0 : CPar).2 = 0 := by unfold scaledPar; simp [hc.initial]
      exact (hsc_cont.tendsto.trans (by rw [h0]))
    have hr1 : 0 < min (env.r_env / 2) env.r_par := lt_min (by linarith [env.hr_env]) env.hr_par
    have hr2 : 0 < env.r_env / 4 := by linarith [env.hr_env]
    have h1 : ∀ᶠ p : CPar in 𝓝 0, ‖scaledPar crit p.1 p.2‖ < min (env.r_env / 2) env.r_par :=
      (ht.eventually (Metric.ball_mem_nhds (0 : Params) hr1)).mono fun _ h => by
        simpa [Metric.mem_ball, dist_zero_right] using h
    have h2 : ∀ᶠ p : CPar in 𝓝 0, ‖branch (scaledPar crit p.1 p.2)‖ < env.r_env / 4 := by
      have hb : Tendsto branch (𝓝 0) (𝓝 0) := by
        have h := hbr_cont.tendsto; rwa [hbr_zero] at h
      exact (ht.eventually (hb.eventually (Metric.ball_mem_nhds (0 : Sect) hr2))).mono fun _ h => by
        simpa [Metric.mem_ball, dist_zero_right] using h
    exact h1.and h2
  obtain ⟨r_b, hr_b, hsub_b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hbr_sc_near
  let c₀ : ℝ := min wc.c₀ (min r_b ((env.r_env / (4 * wc.C_sh * (r_b + 1))) ^ 2))
  let δ₀ : ℝ := min wc.δ₀ (min r_b (min (1 : ℝ) (env.r_env / (4 * wc.C_sh * (Real.sqrt c₀ + 1)))))
  have hre : 0 < env.r_env := env.hr_env
  have hcsh : 0 < wc.C_sh := wc.hC_sh
  have hc₀ : 0 < c₀ := lt_min wc.hc₀ (lt_min hr_b (by positivity))
  have hδ₀ : 0 < δ₀ := lt_min wc.hδ₀ (lt_min hr_b (lt_min one_pos (by positivity)))
  let ε₀ : ℝ := δ₀ ^ 2
  have hε₀ : 0 < ε₀ := sq_pos_of_pos hδ₀
  have hbd_all : ∀ par : Params, InWedge crit cf ε₀ c₀ par →
      let p := unscalePar crit par
      0 < p.2 ∧ p.2 ≤ wc.δ₀ ∧ 0 < |p.1| ∧ |p.1| ≤ wc.c₀ ∧ cf.rho * cf.cubic * p.1 < 0 ∧
      ‖par‖ < env.r_par ∧ (∀ θ, ‖(par, wc.γ p θ)‖ < env.r_env) := by
    intro par hw
    have hp := unscalePar_bounds hw hδ₀.le le_rfl le_rfl
    let p := unscalePar crit par
    have hp_rb : p ∈ Metric.closedBall (0 : CPar) r_b := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hp.1]
      exact max_le (hp.2.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (hp.2.1.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have ⟨hsc_bd, hbr_bd⟩ := hsub_b hp_rb
    have hsc_eq : scaledPar crit p.1 p.2 = par := scaledPar_unscalePar hw.1
    rw [hsc_eq] at hsc_bd hbr_bd
    have hpar_env : ‖par‖ < env.r_env / 2 := lt_of_lt_of_le hsc_bd (min_le_left _ _)
    have hpar_par : ‖par‖ < env.r_par := lt_of_lt_of_le hsc_bd (min_le_right _ _)
    have hδ_le_wc : p.2 ≤ wc.δ₀ := hp.2.1.trans (min_le_left _ _)
    have hv_le_wc : |p.1| ≤ wc.c₀ := hp.2.2.2.1.trans (min_le_left _ _)
    refine ⟨hp.1, hδ_le_wc, hp.2.2.1, hv_le_wc, hp.2.2.2.2, hpar_par, fun θ => ?_⟩
    have hsh := wc.γ_shrink p hp.1 hδ_le_wc hp.2.2.1 hv_le_wc hp.2.2.2.2 θ
    rw [hsc_eq] at hsh
    have hp2_le1 : p.2 ≤ 1 := hp.2.1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hdiff_bd : ‖wc.γ p θ - branch par‖ ≤ wc.C_sh * p.2 * Real.sqrt |p.1| := by
      rw [Prod.norm_def, Real.norm_eq_abs]
      refine max_le hsh.1 (le_trans hsh.2 ?_)
      have : p.2 ^ 2 ≤ p.2 := by nlinarith [hp.1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this wc.hC_sh.le) (Real.sqrt_nonneg _)
    have hprod_lt : wc.C_sh * p.2 * Real.sqrt |p.1| < env.r_env / 4 := by
      have hp2_bd : p.2 ≤ env.r_env / (4 * wc.C_sh * (Real.sqrt c₀ + 1)) :=
        hp.2.1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hsq_le : Real.sqrt |p.1| ≤ Real.sqrt c₀ := Real.sqrt_le_sqrt hp.2.2.2.1
      have hdenom : 0 < 4 * wc.C_sh * (Real.sqrt c₀ + 1) := by positivity
      calc wc.C_sh * p.2 * Real.sqrt |p.1|
          ≤ wc.C_sh * (env.r_env / (4 * wc.C_sh * (Real.sqrt c₀ + 1))) * Real.sqrt c₀ := by
            have := mul_le_mul_of_nonneg_left hp2_bd wc.hC_sh.le
            exact mul_le_mul this hsq_le (Real.sqrt_nonneg _) (by positivity)
        _ = (env.r_env / 4) * (Real.sqrt c₀ / (Real.sqrt c₀ + 1)) := by
            field_simp [wc.hC_sh.ne', (show Real.sqrt c₀ + 1 ≠ 0 by positivity)]
        _ < (env.r_env / 4) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by positivity)).mpr (by linarith)) (by linarith [env.hr_env])
        _ = env.r_env / 4 := mul_one _
    have hγ_norm : ‖wc.γ p θ‖ < env.r_env := by
      have htri : ‖wc.γ p θ‖ ≤ ‖branch par‖ + ‖wc.γ p θ - branch par‖ := by
        simpa [sub_eq_add_neg, add_comm] using norm_add_le (branch par) (wc.γ p θ - branch par)
      linarith
    rw [Prod.norm_def]
    exact max_lt (by linarith [env.hr_env]) hγ_norm
  let tParam : Params → ℝ × ℝ → State := fun par =>
    suspParam ret par (wc.γ (unscalePar crit par)) (wc.Θ (unscalePar crit par))
  exact ⟨{
    wc := wc, region := env.region, rad := env.rad, r_par := env.r_par,
    htube := env.htube, hrad := env.hrad, hr_par := env.hr_par,
    htrace := env.hpar_trace, hpar_sec := env.hpar_sec,
    ε₀ := ε₀, c₀ := c₀, hε₀ := hε₀, hc₀ := hc₀,
    torusParam := tParam, torus := fun par => range (tParam par), torus_def := fun _ => rfl,
    torus_embedded := fun par hw => by
      obtain ⟨hδp, hδl, hvp, hvl, hsign, hpar_p, hγ_lt⟩ := hbd_all par hw
      let p := unscalePar crit par
      have hγ_inv : ∀ θ, step ret.K par (wc.γ p θ) = wc.γ p (wc.Θ p θ) := fun θ => by
        have := wc.γ_inv p hδp hδl hvp hvl hsign θ
        rwa [scaledPar_unscalePar hw.1] at this
      have hγ_cd := wc.γ_contDiff p hδp hδl hvp hvl hsign
      have hΘ_cd := wc.Θ_contDiff p hδp hδl hvp hvl hsign
      have ⟨hseam, _, hcd⟩ := susp_env_bundle env (fun θ => (hγ_lt θ).le) hγ_inv hγ_cd hΘ_cd
      exact {
        contDiff := hcd,
        per₁ := fun θ s => by
          unfold tParam suspParam suspLoc
          have hψ_per := suspPsi_add_two_pi (wc.Θ_per p hδp hδl hvp hvl hsign) θ (Int.fract (s / (2 * Real.pi)))
          have hγ_p := wc.γ_per p hδp hδl hvp hvl hsign
          have ht_per : suspTime (fun θ' => ret.duration (par, wc.γ p θ')) (cyc.period / 4)
              (θ + 2 * Real.pi, Int.fract (s / (2 * Real.pi))) =
            suspTime (fun θ' => ret.duration (par, wc.γ p θ')) (cyc.period / 4)
              (θ, Int.fract (s / (2 * Real.pi))) := by
            unfold suspTime; simp only [hγ_p]
          change ret.path (par, wc.γ p (suspPsi (wc.Θ p) (θ + 2 * Real.pi, Int.fract (s / (2 * Real.pi)))))
              (suspTime (fun θ' => ret.duration (par, wc.γ p θ')) (cyc.period / 4)
                (θ + 2 * Real.pi, Int.fract (s / (2 * Real.pi)))) =
            ret.path (par, wc.γ p (suspPsi (wc.Θ p) (θ, Int.fract (s / (2 * Real.pi)))))
              (suspTime (fun θ' => ret.duration (par, wc.γ p θ')) (cyc.period / 4)
                (θ, Int.fract (s / (2 * Real.pi))))
          rw [hψ_per, hγ_p, ht_per]
        per₂ := fun θ s => by
          unfold tParam suspParam
          have : (s + 2 * Real.pi) / (2 * Real.pi) = s / (2 * Real.pi) + 1 := by
            field_simp [Real.two_pi_pos.ne']
          rw [this, Int.fract_add_one]
        injMod := susp_injMod env (fun θ => (hγ_lt θ).le)
          (wc.γ_per p hδp hδl hvp hvl hsign) (wc.γ_inj p hδp hδl hvp hvl hsign)
          hΘ_cd (wc.Θ_per p hδp hδl hvp hvl hsign) (wc.Θ_deriv_ge p hδp hδl hvp hvl hsign)
          (env.hpar_sec par hpar_p.le)
        immersion := susp_immersion env hγ_lt hγ_cd (wc.γ_deriv_ne p hδp hδl hvp hvl hsign)
          hΘ_cd (wc.Θ_deriv_ge p hδp hδl hvp hvl hsign) hseam }
    torus_invariant := fun par hw => by
      obtain ⟨hδp, hδl, hvp, hvl, hsign, _, hγ_lt⟩ := hbd_all par hw
      let p := unscalePar crit par
      have hγ_inv : ∀ θ, step ret.K par (wc.γ p θ) = wc.γ p (wc.Θ p θ) := fun θ => by
        have := wc.γ_inv p hδp hδl hvp hvl hsign θ
        rwa [scaledPar_unscalePar hw.1] at this
      have hrg := susp_range env (fun θ => (hγ_lt θ).le) hγ_inv
        (wc.Θ_contDiff p hδp hδl hvp hvl hsign) (wc.Θ_deriv_ge p hδp hδl hvp hvl hsign)
      change Invariant sys par (range (suspParam ret par (wc.γ p) (wc.Θ p)))
      rw [hrg]
      intro state hstate
      obtain ⟨φ, t₀, ⟨ht0_ge, ht0_le⟩, hst_eq⟩ := mem_iUnion.mp hstate
      obtain ⟨_, hitTime, orb, hang0, _, _, hh0, _, _, horb_sol, _, horb_on, _, horb_sub⟩ :=
        susp_global_orbit env (fun θ => (hγ_lt θ).le) hγ_inv
          (wc.Θ_contDiff p hδp hδl hvp hvl hsign) (wc.Θ_deriv_ge p hδp hδl hvp hvl hsign) φ
      refine ⟨fun t => orb (t + t₀), horb_sol.shift t₀, ?_, ?_⟩
      · change orb (0 + t₀) = state
        rw [zero_add, show orb t₀ = orb (hitTime 0 + t₀) by simp [hh0],
            horb_on 0 t₀ ⟨ht0_ge, by simpa [hang0] using ht0_le⟩, hang0, hst_eq]
      · rintro _ ⟨t, rfl⟩; exact horb_sub (mem_range_self _)
    torus_in_tube := fun par hw => by
      obtain ⟨hδp, hδl, hvp, hvl, hsign, _, hγ_lt⟩ := hbd_all par hw
      let p := unscalePar crit par
      have hγ_inv : ∀ θ, step ret.K par (wc.γ p θ) = wc.γ p (wc.Θ p θ) := fun θ => by
        have := wc.γ_inv p hδp hδl hvp hvl hsign θ
        rwa [scaledPar_unscalePar hw.1] at this
      have hrg := susp_range env (fun θ => (hγ_lt θ).le) hγ_inv
        (wc.Θ_contDiff p hδp hδl hvp hvl hsign) (wc.Θ_deriv_ge p hδp hδl hvp hvl hsign)
      change range (suspParam ret par (wc.γ p) (wc.Θ p)) ⊆ env.region
      rw [hrg]
      exact iUnion_subset fun θ => env.hsup_in (par, wc.γ p θ) (hγ_lt θ).le
    torus_section := fun par hw => by
      obtain ⟨hδp, hδl, hvp, hvl, hsign, hpar_p, hγ_lt⟩ := hbd_all par hw
      let p := unscalePar crit par
      have hγ_inv : ∀ θ, step ret.K par (wc.γ p θ) = wc.γ p (wc.Θ p θ) := fun θ => by
        have := wc.γ_inv p hδp hδl hvp hvl hsign θ
        rwa [scaledPar_unscalePar hw.1] at this
      have hrg := susp_range env (fun θ => (hγ_lt θ).le) hγ_inv
        (wc.Θ_contDiff p hδp hδl hvp hvl hsign) (wc.Θ_deriv_ge p hδp hδl hvp hvl hsign)
      change traceSet chart par env.rad (range (suspParam ret par (wc.γ p) (wc.Θ p))) = range (wc.γ p)
      rw [hrg]
      exact susp_traceSet env (fun θ => (hγ_lt θ).le) hγ_inv (env.hpar_sec par hpar_p.le)
    torus_shrink := fun par hw q hq => by
      obtain ⟨hδp, hδl, hvp, hvl, hsign, hpar_p, hγ_lt⟩ := hbd_all par hw
      let p := unscalePar crit par
      have hγ_inv : ∀ θ, step ret.K par (wc.γ p θ) = wc.γ p (wc.Θ p θ) := fun θ => by
        have := wc.γ_inv p hδp hδl hvp hvl hsign θ
        rwa [scaledPar_unscalePar hw.1] at this
      have hrg := susp_range env (fun θ => (hγ_lt θ).le) hγ_inv
        (wc.Θ_contDiff p hδp hδl hvp hvl hsign) (wc.Θ_deriv_ge p hδp hδl hvp hvl hsign)
      change q ∈ traceSet chart par env.rad (range (suspParam ret par (wc.γ p) (wc.Θ p))) at hq
      rw [hrg, susp_traceSet env (fun θ => (hγ_lt θ).le) hγ_inv (env.hpar_sec par hpar_p.le)] at hq
      obtain ⟨θ, rfl⟩ := hq
      have hsh := wc.γ_shrink p hδp hδl hvp hvl hsign θ
      rw [scaledPar_unscalePar hw.1] at hsh
      have hprod1 : p.2 * Real.sqrt |p.1| = Real.sqrt |par.1 - crit par.2| := by
        dsimp only [p, unscalePar]
        rw [abs_div, abs_of_pos hw.1, Real.sqrt_div (abs_nonneg _),
            mul_div_cancel₀ _ (Real.sqrt_pos.mpr hw.1).ne']
      have hprod2 : p.2 ^ 2 * Real.sqrt |p.1| = Real.sqrt par.2 * Real.sqrt |par.1 - crit par.2| := by
        rw [sq, mul_assoc, hprod1]; rfl
      exact ⟨by
        have h1 := hsh.1; rwa [mul_assoc, hprod1] at h1,
        by
        have h2 := hsh.2; rwa [mul_assoc, hprod2, ← mul_assoc] at h2⟩
    torus_nh := fun par hw => by
      obtain ⟨hδp, hδl, hvp, hvl, hsign, _, hγ_lt⟩ := hbd_all par hw
      let p := unscalePar crit par
      have hnh := susp_normalHyperbolicity wc env hδp hδl hvp hvl hsign
        (by simpa [scaledPar_unscalePar hw.1] using hγ_lt)
      rwa [wc.box_stableDim p hδp hδl hvp hvl hsign, scaledPar_unscalePar hw.1] at hnh
    torus_periodic_near := fun ε η hεp hεl hηp => by
      let δ := Real.sqrt ε
      have hδp : 0 < δ := Real.sqrt_pos.mpr hεp
      have hδl : δ ≤ wc.δ₀ :=
        ((Real.sqrt_le_sqrt hεl.le).trans_eq (Real.sqrt_sq hδ₀.le)).trans (min_le_left _ _)
      let η_v := min (c₀ / 2) (η / (2 * ε))
      have hη_vp : 0 < η_v := lt_min (half_pos hc₀) (div_pos hηp (by linarith))
      have hη_vl : η_v ≤ wc.c₀ := (min_le_left _ _).trans (by
        have : c₀ ≤ wc.c₀ := min_le_left _ _; linarith [hc₀])
      obtain ⟨v, hvp, hvl, hsign, n, hn, θ₀, hper⟩ := wc.exists_periodic_near δ η_v hδp hδl hη_vp hη_vl
      let μ := crit ε + ε * v
      have hw : InWedge crit cf ε₀ c₀ (μ, ε) := by
        refine ⟨hεp, hεl, ?_, ?_, ?_⟩
        · simp only [μ, add_sub_cancel_left, abs_mul, abs_of_pos hεp]; exact mul_pos hεp hvp
        · simp only [μ, add_sub_cancel_left, abs_mul, abs_of_pos hεp]
          have : |v| < c₀ := lt_of_le_of_lt (hvl.trans (min_le_left _ _)) (by linarith)
          nlinarith
        · simp only [μ, add_sub_cancel_left]
          have : cf.rho * cf.cubic * (ε * v) = ε * (cf.rho * cf.cubic * v) := by ring
          rw [this]; exact mul_neg_of_pos_of_neg hεp hsign
      have hclose : |μ - crit ε| < η := by
        simp only [μ, add_sub_cancel_left, abs_mul, abs_of_pos hεp]
        have hv_lt : |v| < η / ε := lt_of_le_of_lt (hvl.trans (min_le_right _ _))
          (by have : 0 < η / ε := div_pos hηp hεp; rw [show η / (2 * ε) = (η / ε) / 2 by ring]; linarith)
        exact (lt_div_iff₀' hεp).mp hv_lt
      obtain ⟨hδp', hδl', hvp', hvl', hsign', hpar_p, hγ_lt⟩ := hbd_all (μ, ε) hw
      have hp_eq : unscalePar crit (μ, ε) = (v, δ) := by
        unfold unscalePar; ext <;> simp [μ, δ, mul_div_cancel_left₀ _ hεp.ne']
      have hsc_eq : scaledPar crit v δ = (μ, ε) := by
        unfold scaledPar; simp [μ, δ, Real.sq_sqrt hεp.le]
      rw [hp_eq] at hγ_lt
      have hγ_inv : ∀ θ, step ret.K (μ, ε) (wc.γ (v, δ) θ) = wc.γ (v, δ) (wc.Θ (v, δ) θ) := fun θ => by
        have := wc.γ_inv (v, δ) hδp hδl hvp (by rwa [hp_eq] at hvl') hsign θ
        rwa [hsc_eq] at this
      have hper' : (step ret.K (μ, ε))^[n] (wc.γ (v, δ) θ₀) = wc.γ (v, δ) θ₀ := by rwa [hsc_eq] at hper
      have hrg := susp_range env (fun θ => (hγ_lt θ).le) hγ_inv
        (wc.Θ_contDiff (v, δ) hδp hδl hvp (by rwa [hp_eq] at hvl') hsign)
        (wc.Θ_deriv_ge (v, δ) hδp hδl hvp (by rwa [hp_eq] at hvl') hsign)
      obtain ⟨state, hst, T, hT, sup, hsub, hP⟩ := (susp_periodic_and_dense env (fun θ => (hγ_lt θ).le) hγ_inv
        (wc.Θ_contDiff (v, δ) hδp hδl hvp (by rwa [hp_eq] at hvl') hsign)
        (wc.Θ_deriv_ge (v, δ) hδp hδl hvp (by rwa [hp_eq] at hvl') hsign)
        (env.hpar_sec (μ, ε) hpar_p.le)).1 n hn θ₀ hper'
      refine ⟨μ, hw, hclose, state, ?_, T, hT, sup, ?_, hP⟩
      · change state ∈ range (suspParam ret (μ, ε) (wc.γ (unscalePar crit (μ, ε))) (wc.Θ (unscalePar crit (μ, ε))))
        rw [hp_eq, hrg]; exact hst
      · change sup ⊆ range (suspParam ret (μ, ε) (wc.γ (unscalePar crit (μ, ε))) (wc.Θ (unscalePar crit (μ, ε))))
        rw [hp_eq, hrg]; exact hsub
    torus_dense_near := fun ε η hεp hεl hηp => by
      let δ := Real.sqrt ε
      have hδp : 0 < δ := Real.sqrt_pos.mpr hεp
      have hδl : δ ≤ wc.δ₀ :=
        ((Real.sqrt_le_sqrt hεl.le).trans_eq (Real.sqrt_sq hδ₀.le)).trans (min_le_left _ _)
      let η_v := min (c₀ / 2) (η / (2 * ε))
      have hη_vp : 0 < η_v := lt_min (half_pos hc₀) (div_pos hηp (by linarith))
      have hη_vl : η_v ≤ wc.c₀ := (min_le_left _ _).trans (by
        have : c₀ ≤ wc.c₀ := min_le_left _ _; linarith [hc₀])
      obtain ⟨v, hvp, hvl, hsign, hdense⟩ := wc.exists_dense_near δ η_v hδp hδl hη_vp hη_vl
      let μ := crit ε + ε * v
      have hw : InWedge crit cf ε₀ c₀ (μ, ε) := by
        refine ⟨hεp, hεl, ?_, ?_, ?_⟩
        · simp only [μ, add_sub_cancel_left, abs_mul, abs_of_pos hεp]; exact mul_pos hεp hvp
        · simp only [μ, add_sub_cancel_left, abs_mul, abs_of_pos hεp]
          have : |v| < c₀ := lt_of_le_of_lt (hvl.trans (min_le_left _ _)) (by linarith)
          nlinarith
        · simp only [μ, add_sub_cancel_left]
          have : cf.rho * cf.cubic * (ε * v) = ε * (cf.rho * cf.cubic * v) := by ring
          rw [this]; exact mul_neg_of_pos_of_neg hεp hsign
      have hclose : |μ - crit ε| < η := by
        simp only [μ, add_sub_cancel_left, abs_mul, abs_of_pos hεp]
        have hv_lt : |v| < η / ε := lt_of_le_of_lt (hvl.trans (min_le_right _ _))
          (by have : 0 < η / ε := div_pos hηp hεp; rw [show η / (2 * ε) = (η / ε) / 2 by ring]; linarith)
        exact (lt_div_iff₀' hεp).mp hv_lt
      obtain ⟨hδp', hδl', hvp', hvl', hsign', hpar_p, hγ_lt⟩ := hbd_all (μ, ε) hw
      have hp_eq : unscalePar crit (μ, ε) = (v, δ) := by
        unfold unscalePar; ext <;> simp [μ, δ, mul_div_cancel_left₀ _ hεp.ne']
      have hsc_eq : scaledPar crit v δ = (μ, ε) := by
        unfold scaledPar; simp [μ, δ, Real.sq_sqrt hεp.le]
      rw [hp_eq] at hγ_lt
      have hγ_inv : ∀ θ, step ret.K (μ, ε) (wc.γ (v, δ) θ) = wc.γ (v, δ) (wc.Θ (v, δ) θ) := fun θ => by
        have := wc.γ_inv (v, δ) hδp hδl hvp (by rwa [hp_eq] at hvl') hsign θ
        rwa [hsc_eq] at this
      have hdense' : ∀ θ₀ θ₁ ε_s : ℝ, 0 < ε_s →
          ∃ n : ℕ, dist ((step ret.K (μ, ε))^[n] (wc.γ (v, δ) θ₀)) (wc.γ (v, δ) θ₁) < ε_s := by
        simpa only [hsc_eq] using hdense
      have hrg := susp_range env (fun θ => (hγ_lt θ).le) hγ_inv
        (wc.Θ_contDiff (v, δ) hδp hδl hvp (by rwa [hp_eq] at hvl') hsign)
        (wc.Θ_deriv_ge (v, δ) hδp hδl hvp (by rwa [hp_eq] at hvl') hsign)
      refine ⟨μ, hw, hclose, fun state hst orb horb_sol horb0 => ?_⟩
      change state ∈ range (suspParam ret (μ, ε) (wc.γ (unscalePar crit (μ, ε))) (wc.Θ (unscalePar crit (μ, ε)))) at hst
      change range (suspParam ret (μ, ε) (wc.γ (unscalePar crit (μ, ε))) (wc.Θ (unscalePar crit (μ, ε)))) ⊆ closure (range orb)
      rw [hp_eq, hrg] at hst ⊢
      exact (susp_periodic_and_dense env (fun θ => (hγ_lt θ).le) hγ_inv
        (wc.Θ_contDiff (v, δ) hδp hδl hvp (by rwa [hp_eq] at hvl') hsign)
        (wc.Θ_deriv_ge (v, δ) hδp hδl hvp (by rwa [hp_eq] at hvl') hsign)
        (env.hpar_sec (μ, ε) hpar_p.le)).2 hdense' state hst orb horb_sol horb0 }⟩

end ToralFSN
