module

public import ToralFSN.PalomarStatement
public import ToralFSN.MainTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bridge from internal `ToralFSN` proofs to `ToralFSN.Palomar`

Proves the three Palomar Comparator targets (`fastCycle_div_integral`,
`canonical_normalization`, `theorem_2_2`) directly from the existing verified
modules without modifying any existing proof file. Also proves
`theorem_2_2_from_cycle_bridge` connecting `ToralFSN.CycleSimpleII`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter Topology Asymptotics
open scoped ContDiff ComplexConjugate Polynomial

namespace ToralFSN.PalomarBridge

/-! ### Field-for-field conversions between `ToralFSN.Palomar` and `ToralFSN` -/

def toIntSys (s : Palomar.System) : ToralFSN.System :=
  ⟨s.dom, s.fast, s.slow, s.opened, s.smoothFast, s.smoothSlow⟩

def toIntCycle {s : Palomar.System} (c : Palomar.Cycle s) : ToralFSN.Cycle (toIntSys s) :=
  ⟨c.orbit, c.period, c.positive, c.periodic, c.first, c.inside, c.motion⟩

private def toIntChart (c : Palomar.Chart) : ToralFSN.Chart :=
  ⟨c.test, c.fast, c.slow, c.embed⟩

private def ofIntChart (c : ToralFSN.Chart) : Palomar.Chart :=
  ⟨c.test, c.fast, c.slow, c.embed⟩

private def toIntRaw (r : Palomar.Raw) : ToralFSN.Raw :=
  ⟨r.coord, r.fromCoord, r.slowInverse, r.disp, r.integral⟩

private def ofIntRaw (r : ToralFSN.Raw) : Palomar.Raw :=
  ⟨r.coord, r.fromCoord, r.slowInverse, r.disp, r.integral⟩

private def toIntCoeff (cf : Palomar.Coeff) : ToralFSN.Coeff :=
  ⟨cf.a, cf.e, cf.β, cf.p, cf.q, cf.γ, cf.η⟩

private def ofIntCoeff (cf : ToralFSN.Coeff) : Palomar.Coeff :=
  ⟨cf.a, cf.e, cf.β, cf.p, cf.q, cf.γ, cf.η⟩

private lemma toIntSectionChart {s : Palomar.System} {c : Palomar.Cycle s} {ch : Palomar.Chart}
    (h : Palomar.SectionChart c ch) : ToralFSN.SectionChart (toIntCycle c) (toIntChart ch) :=
  ⟨h.through, h.cut, h.slow, h.fast, h.embed, h.onCut, h.left, h.right⟩

private lemma ofIntSectionChart {s : Palomar.System} {c : Palomar.Cycle s} {ch : ToralFSN.Chart}
    (h : ToralFSN.SectionChart (toIntCycle c) ch) : Palomar.SectionChart c (ofIntChart ch) :=
  ⟨h.through, h.cut, h.slow, h.fast, h.embed, h.onCut, h.left, h.right⟩

private lemma toIntFastData {s : Palomar.System} {c : Palomar.Cycle s}
    {ch : Palomar.Chart} {r : Palomar.Raw} (h : Palomar.FastData c ch r) :
    ToralFSN.FastData (toIntCycle c) (toIntChart ch) (toIntRaw r) :=
  ⟨toIntSectionChart h.coordinates, h.origin, h.regular, h.inverse,
    h.recovers, h.slowBack, h.smooth, h.observed⟩

private lemma ofIntFastData {s : Palomar.System} {c : Palomar.Cycle s}
    {ch : ToralFSN.Chart} {r : ToralFSN.Raw}
    (h : ToralFSN.FastData (toIntCycle c) ch r) :
    Palomar.FastData c (ofIntChart ch) (ofIntRaw r) :=
  ⟨ofIntSectionChart h.coordinates, h.origin, h.regular, h.inverse,
    h.recovers, h.slowBack, h.smooth, h.observed⟩

private lemma toIntCanonicalFold {s : Palomar.System} {c : Palomar.Cycle s}
    {ch : Palomar.Chart} {r : Palomar.Raw} (h : Palomar.CanonicalFold c ch r) :
    ToralFSN.CanonicalFold (toIntCycle c) (toIntChart ch) (toIntRaw r) :=
  ⟨toIntFastData h.data, h.smoothInt, h.disp0, h.dr0, h.drr0, h.transSlow, h.balanced⟩

private lemma toIntSimpleII {s : Palomar.System} {c : Palomar.Cycle s}
    {ch : Palomar.Chart} {r : Palomar.Raw} {m : Palomar.Sect → ℝ} {cf : Palomar.Coeff}
    (h : Palomar.SimpleII c ch r m cf) :
    ToralFSN.SimpleII (toIntCycle c) (toIntChart ch) (toIntRaw r) m (toIntCoeff cf) :=
  ⟨toIntFastData h.data, h.fold, h.balanced, h.smooth, h.rim, h.bend,
    h.onSheet, h.linear, h.quadratic, h.simple⟩

private def ofIntLocalReturn {s : Palomar.System} {c : Palomar.Cycle s} {ch : Palomar.Chart}
    (ret : ToralFSN.Return (toIntCycle c) (toIntChart ch)) : Palomar.LocalReturn c ch where
  K := ret.K
  path := ret.path
  duration := ret.duration
  radius := ret.radius
  positive := ret.positive
  reference := ret.reference.mono (toIntCycle c).window_mem
  smoothPath := fun t ht => ret.smoothPath t ((toIntCycle c).window_mem ht)
  solves := by
    filter_upwards [ret.segments] with pt hseg
    refine ⟨hseg.start, fun t ht => ?_⟩
    have hw := (toIntCycle c).window_mem ht
    exact ⟨(hseg.inside t hw).1, hseg.moves t hw⟩
  timeZero := ret.timeGraph.initial
  smoothDuration := ret.timeGraph.smooth
  firstHit := ret.first
  smoothK := ret.smooth
  lands := ret.land

private def toIntEigData {F : ToralFSN.Sect → ToralFSN.Sect} {u₀ : ToralFSN.Sect} {lam : ℂ}
    (ed : Palomar.CriticalEigData F u₀ lam) : ToralFSN.CriticalEigData F u₀ lam :=
  ⟨ed.q, ed.dual, ed.h11, ed.h20, ed.eigR, ed.norm1, ed.dual_eig, ed.dual_norm, ed.eq_h11, ed.eq_h20⟩

private def ofIntEigData {F : ToralFSN.Sect → ToralFSN.Sect} {u₀ : ToralFSN.Sect} {lam : ℂ}
    (ed : ToralFSN.CriticalEigData F u₀ lam) : Palomar.CriticalEigData F u₀ lam :=
  ⟨ed.q, ed.dual, ed.h11, ed.h20, ed.eigR, ed.norm1, ed.dual_eig, ed.dual_norm, ed.eq_h11, ed.eq_h20⟩

/-! ### Eigenvalue splitting near criticality -/

private lemma upper_split_near_crit {K : ToralFSN.Input → ToralFSN.Sect}
    {m : ToralFSN.Sect → ℝ} {cf : ToralFSN.Coeff}
    {branch : ToralFSN.Params → ToralFSN.Sect} {rate : ToralFSN.Params → ℝ}
    {crit : ℝ → ℝ} (red : ToralFSN.Reduction K m cf branch rate)
    (hc : ToralFSN.Critical (ToralFSN.logPair K branch rate) crit) (ha : 0 < cf.a) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ᶠ μ in 𝓝 (crit eps),
      0 < (ToralFSN.upper K branch rate (μ, eps)).im ∧
      ToralFSN.split (ToralFSN.spectrumPoly K branch (μ, eps))
        ((1 + eps * rate (μ, eps) : ℝ) : ℂ)
        (ToralFSN.upper K branch rate (μ, eps))
        (conj (ToralFSN.upper K branch rate (μ, eps))) := by
  have h1 : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∀ᶠ μ in 𝓝 (crit eps), ToralFSN.discr K branch rate (μ, eps) < 0 := by
    have hneg := (red.negativeDiscr ha hc).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hsm := (hc.near.eventually red.smoothDiscr).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    filter_upwards [eventually_mem_nhdsWithin, hneg, hsm] with eps he hd hcd
    have ht : Tendsto (fun μ : ℝ => (μ, eps)) (𝓝 (crit eps)) (𝓝 (ToralFSN.curve crit eps)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (ht.eventually (hcd.continuousAt.eventually_lt continuousAt_const (hd he)))
  have h2 : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ᶠ μ in 𝓝 (crit eps),
      ∀ val : ℂ, (ToralFSN.spectrumPoly K branch (μ, eps)).eval val =
        (val - (ToralFSN.lambda3 rate (μ, eps) : ℂ)) *
          ((val - 1) ^ 2 - (ToralFSN.sumAt K branch rate (μ, eps) : ℂ) * (val - 1) +
            (ToralFSN.prodAt K branch rate (μ, eps) : ℂ)) := by
    filter_upwards [(hc.near.eventually red.characteristic.eventually_nhds).filter_mono
      nhdsWithin_le_nhds] with eps hch
    have ht : Tendsto (fun μ : ℝ => (μ, eps)) (𝓝 (crit eps)) (𝓝 (ToralFSN.curve crit eps)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact ht.eventually hch
  filter_upwards [h1, h2] with eps hde hce
  filter_upwards [hde, hce] with μ hd hch
  exact ⟨ToralFSN.upperPositive hd, ToralFSN.conjugateSplit hch hd⟩

/-! ### Existence and uniqueness of `CriticalEigData` along the critical curve -/

private lemma diag_eigData_unique {F : ToralFSN.Sect → ToralFSN.Sect} {u₀ : ToralFSN.Sect}
    {lam : ℂ} {μ₃ : ℝ}
    (P : ToralFSN.CState ≃L[ℝ] ToralFSN.Sect)
    (hconj : ∀ u : ToralFSN.CState, fderiv ℝ F u₀ (P u) = P (lam * u.1, μ₃ * u.2))
    (hlam_norm : ‖lam‖ = 1) (hlam_im : lam.im ≠ 0) (hlam3 : lam ^ 3 ≠ 1) (hμ3 : |μ₃| ≠ 1)
    (hq1 : (let q_raw : ToralFSN.SectC :=
      (1 / 2 : ℂ) • (ToralFSN.ofRealSect (P (1, 0)) -
        Complex.I • ToralFSN.ofRealSect (P (Complex.I, 0))); q_raw.1) ≠ 0) :
    Nonempty (ToralFSN.CriticalEigData F u₀ lam) ∧
    ∀ ed₁ ed₂ : ToralFSN.CriticalEigData F u₀ lam,
      ToralFSN.firstLyapunovVal F u₀ lam ed₁ = ToralFSN.firstLyapunovVal F u₀ lam ed₂ := by
  let A := fderiv ℝ F u₀
  let u₁ := ToralFSN.ofRealSect (P (1, 0))
  let u₂ := ToralFSN.ofRealSect (P (Complex.I, 0))
  let u₃ := ToralFSN.ofRealSect (P (0, 1))
  let q_raw : ToralFSN.SectC := (1 / 2 : ℂ) • (u₁ - Complex.I • u₂)
  let q_bar : ToralFSN.SectC := ToralFSN.conjSect q_raw
  have hre_of : ∀ x : ToralFSN.Sect, ToralFSN.reSect (ToralFSN.ofRealSect x) = x :=
    fun x => by ext <;> simp [ToralFSN.reSect, ToralFSN.ofRealSect]
  have him_of : ∀ x : ToralFSN.Sect, ToralFSN.imSect (ToralFSN.ofRealSect x) = 0 :=
    fun x => by ext <;> simp [ToralFSN.imSect, ToralFSN.ofRealSect]
  have hsc_ext : ∀ {u v : ToralFSN.SectC}, u.1 = v.1 → u.2.1 = v.2.1 → u.2.2 = v.2.2 → u = v :=
    fun h1 h2 h3 => Prod.ext h1 (Prod.ext h2 h3)
  have hPinv : ∀ v : ToralFSN.SectC, ∃ c₁ c₂ c₃ : ℂ, v = c₁ • q_raw + c₂ • q_bar + c₃ • u₃ := by
    intro v
    let a := P.symm (ToralFSN.reSect v)
    let b := P.symm (ToralFSN.imSect v)
    let α : ℂ := a.1.re + Complex.I * b.1.re
    let β : ℂ := a.1.im + Complex.I * b.1.im
    let c₃ : ℂ := a.2 + Complex.I * b.2
    refine ⟨α + Complex.I * β, α - Complex.I * β, c₃, ?_⟩
    have hexp : ∀ u : ToralFSN.CState, ToralFSN.ofRealSect (P u) =
        (u.1.re : ℂ) • u₁ + (u.1.im : ℂ) • u₂ + (u.2 : ℂ) • u₃ := by
      intro u
      have hu : u = u.1.re • ((1 : ℂ), (0 : ℝ)) + u.1.im • (Complex.I, (0 : ℝ)) +
          u.2 • ((0 : ℂ), (1 : ℝ)) := by
        apply Prod.ext
        · apply Complex.ext <;> simp
        · simp
      conv_lhs => rw [hu, map_add, map_add, map_smul, map_smul, map_smul]
      simp [u₁, u₂, u₃]
    rw [ToralFSN.ofRealSect_eq_re_im v,
      show ToralFSN.reSect v = P a from (P.apply_symm_apply _).symm,
      show ToralFSN.imSect v = P b from (P.apply_symm_apply _).symm, hexp a, hexp b]
    dsimp only [q_raw, q_bar, α, β, c₃]
    have hqb : ToralFSN.conjSect ((1 / 2 : ℂ) • (u₁ - Complex.I • u₂)) =
        (1 / 2 : ℂ) • (u₁ + Complex.I • u₂) := by
      apply hsc_ext <;> apply Complex.ext <;>
        simp [u₁, u₂, ToralFSN.ofRealSect, ToralFSN.conjSect]
    rw [hqb]
    apply hsc_ext <;> apply Complex.ext <;> simp [u₁, u₂, u₃, ToralFSN.ofRealSect] <;> ring
  have hAu1 : ToralFSN.ext1 A u₁ = (lam.re : ℂ) • u₁ + (lam.im : ℂ) • u₂ := by
    change ToralFSN.ext1 A (ToralFSN.ofRealSect (P (1, 0))) = _
    rw [ToralFSN.ext1_ofReal, hconj (1, 0)]
    have h1 : (lam * 1, μ₃ * (0 : ℝ)) =
        lam.re • ((1 : ℂ), (0 : ℝ)) + lam.im • (Complex.I, (0 : ℝ)) := by
      apply Prod.ext
      · apply Complex.ext <;> simp
      · simp
    rw [h1, map_add, map_smul, map_smul]; simp [u₁, u₂]
  have hAu2 : ToralFSN.ext1 A u₂ = -(lam.im : ℂ) • u₁ + (lam.re : ℂ) • u₂ := by
    change ToralFSN.ext1 A (ToralFSN.ofRealSect (P (Complex.I, 0))) = _
    rw [ToralFSN.ext1_ofReal, hconj (Complex.I, 0)]
    have h1 : (lam * Complex.I, μ₃ * (0 : ℝ)) =
        (-lam.im) • ((1 : ℂ), (0 : ℝ)) + lam.re • (Complex.I, (0 : ℝ)) := by
      apply Prod.ext
      · apply Complex.ext <;> simp
      · simp
    rw [h1, map_add, map_smul, map_smul]; simp [u₁, u₂]
  have hAu3 : ToralFSN.ext1 A u₃ = (μ₃ : ℂ) • u₃ := by
    change ToralFSN.ext1 A (ToralFSN.ofRealSect (P (0, 1))) = _
    rw [ToralFSN.ext1_ofReal, hconj (0, 1)]
    have h1 : (lam * 0, μ₃ * (1 : ℝ)) = μ₃ • ((0 : ℂ), (1 : ℝ)) := by ext <;> simp
    rw [h1, map_smul]; simp [u₃]
  have hAq : ToralFSN.ext1 A q_raw = lam • q_raw := by
    dsimp only [q_raw]
    rw [ToralFSN.ext1_smul, ToralFSN.ext1_sub, ToralFSN.ext1_smul, hAu1, hAu2]
    apply hsc_ext <;> apply Complex.ext <;>
      simp [u₁, u₂, ToralFSN.ofRealSect, Complex.mul_re, Complex.mul_im] <;> ring
  have hAqb : ToralFSN.ext1 A q_bar = conj lam • q_bar := by
    dsimp only [q_bar]; rw [ToralFSN.ext1_conj, hAq, ToralFSN.conjSect_smul]
  let L₁ : ToralFSN.SectC →ₗ[ℂ] ℂ :=
    { toFun := fun v => (P.symm (ToralFSN.reSect v)).1 + Complex.I * (P.symm (ToralFSN.imSect v)).1
      map_add' := fun u v => by
        have hr : ToralFSN.reSect (u + v) = ToralFSN.reSect u + ToralFSN.reSect v := by
          ext <;> simp [ToralFSN.reSect]
        have hi : ToralFSN.imSect (u + v) = ToralFSN.imSect u + ToralFSN.imSect v := by
          ext <;> simp [ToralFSN.imSect]
        simp only [hr, hi, map_add, Prod.fst_add]; ring
      map_smul' := fun c v => by
        have hr : ToralFSN.reSect (c • v) = c.re • ToralFSN.reSect v - c.im • ToralFSN.imSect v := by
          apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [ToralFSN.reSect, Complex.mul_re]
        have hi : ToralFSN.imSect (c • v) = c.re • ToralFSN.imSect v + c.im • ToralFSN.reSect v := by
          apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [ToralFSN.imSect, Complex.mul_im]
        simp only [hr, hi, map_sub, map_add, map_smul, Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
          Complex.real_smul, RingHom.id_apply, smul_eq_mul]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring }
  let L₂ : ToralFSN.SectC →ₗ[ℂ] ℂ :=
    { toFun := fun v => conj (L₁ (ToralFSN.conjSect v))
      map_add' := fun u v => by simp [map_add]
      map_smul' := fun c v => by simp [map_smul] }
  let L₃ : ToralFSN.SectC →ₗ[ℂ] ℂ :=
    { toFun := fun v => ((P.symm (ToralFSN.reSect v)).2 : ℂ) +
        Complex.I * ((P.symm (ToralFSN.imSect v)).2 : ℂ)
      map_add' := fun u v => by
        have hr : ToralFSN.reSect (u + v) = ToralFSN.reSect u + ToralFSN.reSect v := by
          ext <;> simp [ToralFSN.reSect]
        have hi : ToralFSN.imSect (u + v) = ToralFSN.imSect u + ToralFSN.imSect v := by
          ext <;> simp [ToralFSN.imSect]
        simp only [hr, hi, map_add, Prod.snd_add, Complex.ofReal_add]; ring
      map_smul' := fun c v => by
        have hr : ToralFSN.reSect (c • v) = c.re • ToralFSN.reSect v - c.im • ToralFSN.imSect v := by
          apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [ToralFSN.reSect, Complex.mul_re]
        have hi : ToralFSN.imSect (c • v) = c.re • ToralFSN.imSect v + c.im • ToralFSN.reSect v := by
          apply Prod.ext <;> [skip; apply Prod.ext] <;> simp [ToralFSN.imSect, Complex.mul_im]
        simp only [hr, hi, map_sub, map_add, map_smul, Prod.snd_sub, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, RingHom.id_apply]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] }
  have hL_basis :
      L₁ q_raw = 1 ∧ L₁ q_bar = 0 ∧ L₁ u₃ = 0 ∧
      L₂ q_raw = 0 ∧ L₂ q_bar = 1 ∧ L₂ u₃ = 0 ∧
      L₃ q_raw = 0 ∧ L₃ q_bar = 0 ∧ L₃ u₃ = 1 := by
    have hL1u1 : L₁ u₁ = 1 := by simp [L₁, u₁, hre_of, him_of, P.symm_apply_apply]
    have hL1u2 : L₁ u₂ = Complex.I := by simp [L₁, u₂, hre_of, him_of, P.symm_apply_apply]
    have hL1u3 : L₁ u₃ = 0 := by simp [L₁, u₃, hre_of, him_of, P.symm_apply_apply]
    have hL3u1 : L₃ u₁ = 0 := by simp [L₃, u₁, hre_of, him_of, P.symm_apply_apply]
    have hL3u2 : L₃ u₂ = 0 := by simp [L₃, u₂, hre_of, him_of, P.symm_apply_apply]
    have hL3u3 : L₃ u₃ = 1 := by simp [L₃, u₃, hre_of, him_of, P.symm_apply_apply]
    have hqb_eq : ToralFSN.conjSect ((1 / 2 : ℂ) • (u₁ - Complex.I • u₂)) =
        (1 / 2 : ℂ) • (u₁ + Complex.I • u₂) := by
      apply hsc_ext <;> apply Complex.ext <;>
        simp [u₁, u₂, ToralFSN.ofRealSect, ToralFSN.conjSect]
    have h1q : L₁ q_raw = 1 := by
      dsimp only [q_raw]; rw [map_smul, map_sub, map_smul, hL1u1, hL1u2]
      simp only [smul_eq_mul, Complex.I_mul_I]; ring
    have h1qb : L₁ q_bar = 0 := by
      dsimp only [q_bar, q_raw]; rw [hqb_eq, map_smul, map_add, map_smul, hL1u1, hL1u2]
      simp only [smul_eq_mul, Complex.I_mul_I]; ring
    have h3q : L₃ q_raw = 0 := by
      dsimp only [q_raw]; rw [map_smul, map_sub, map_smul, hL3u1, hL3u2]; simp
    have h3qb : L₃ q_bar = 0 := by
      dsimp only [q_bar, q_raw]; rw [hqb_eq, map_smul, map_add, map_smul, hL3u1, hL3u2]; simp
    refine ⟨h1q, h1qb, hL1u3, ?_, ?_, ?_, h3q, h3qb, hL3u3⟩
    · show conj (L₁ (ToralFSN.conjSect q_raw)) = 0
      simp [show ToralFSN.conjSect q_raw = q_bar from rfl, h1qb]
    · show conj (L₁ (ToralFSN.conjSect q_bar)) = 1; simp [q_bar, h1q]
    · show conj (L₁ (ToralFSN.conjSect u₃)) = 0
      rw [show ToralFSN.conjSect u₃ = u₃ from ToralFSN.conjSect_ofReal _, hL1u3, map_zero]
  have hL_eig : ∀ v : ToralFSN.SectC,
      L₁ (ToralFSN.ext1 A v) = lam * L₁ v ∧
      L₂ (ToralFSN.ext1 A v) = conj lam * L₂ v ∧
      L₃ (ToralFSN.ext1 A v) = (μ₃ : ℂ) * L₃ v := by
    intro v
    obtain ⟨c₁, c₂, c₃, rfl⟩ := hPinv v
    simp only [ToralFSN.ext1_add, ToralFSN.ext1_smul, hAq, hAqb, hAu3, map_add, map_smul,
      smul_eq_mul, hL_basis.1, hL_basis.2.1, hL_basis.2.2.1, hL_basis.2.2.2.1,
      hL_basis.2.2.2.2.1, hL_basis.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.1,
      hL_basis.2.2.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.2.2]
    exact ⟨by ring, by ring, by ring⟩
  have hL_zero : ∀ v : ToralFSN.SectC, L₁ v = 0 → L₂ v = 0 → L₃ v = 0 → v = 0 := by
    intro v h1 h2 h3
    obtain ⟨c₁, c₂, c₃, rfl⟩ := hPinv v
    simp only [map_add, map_smul, smul_eq_mul, hL_basis.1, hL_basis.2.1, hL_basis.2.2.1,
      hL_basis.2.2.2.1, hL_basis.2.2.2.2.1, hL_basis.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.1,
      hL_basis.2.2.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.2.2] at h1 h2 h3
    simp [show c₁ = 0 by simpa using h1, show c₂ = 0 by simpa using h2,
      show c₃ = 0 by simpa using h3]
  have hlam_ne1 : lam ≠ 1 := fun h => hlam_im (by simp [h])
  have hconj_ne1 : conj lam ≠ 1 := fun h => hlam_im (by simpa using congrArg Complex.im h)
  have hμ3_ne1 : (μ₃ : ℂ) ≠ 1 := fun h =>
    hμ3 (by have := congrArg Complex.re h; simp at this; simp [this])
  have hlam2_ne_lam : lam ^ 2 ≠ lam := fun h => by
    have hnz : lam ≠ 0 := fun hz => by rw [hz, norm_zero] at hlam_norm; norm_num at hlam_norm
    exact hlam_ne1 (mul_left_cancel₀ hnz (by rw [← sq, h, mul_one]))
  have hlam2_ne_conj : lam ^ 2 ≠ conj lam := fun h => by
    have hmul : lam * conj lam = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm]; norm_num
    exact hlam3 (by calc lam ^ 3 = lam * lam ^ 2 := by ring
      _ = lam * conj lam := by rw [h]
      _ = 1 := hmul)
  have hlam2_ne_μ3 : lam ^ 2 ≠ (μ₃ : ℂ) := fun h => by
    have := congrArg (fun z : ℂ => ‖z‖) h
    rw [norm_pow, hlam_norm, one_pow, Complex.norm_real, Real.norm_eq_abs] at this
    exact hμ3 this.symm
  have hsolve : ∀ (s : ℂ) (rhs : ToralFSN.SectC), s ≠ lam → s ≠ conj lam → s ≠ (μ₃ : ℂ) →
      ∃! x : ToralFSN.SectC, s • x - ToralFSN.ext1 A x = rhs := by
    intro s rhs h1 h2 h3
    have hsol : ∃ x : ToralFSN.SectC, s • x - ToralFSN.ext1 A x = rhs := by
      refine ⟨(L₁ rhs / (s - lam)) • q_raw + (L₂ rhs / (s - conj lam)) • q_bar +
        (L₃ rhs / (s - (μ₃ : ℂ))) • u₃, ?_⟩
      obtain ⟨r₁, r₂, r₃, hr⟩ := hPinv rhs
      rw [hr]
      simp only [map_add, map_smul, smul_eq_mul, hL_basis.1, hL_basis.2.1, hL_basis.2.2.1,
        hL_basis.2.2.2.1, hL_basis.2.2.2.2.1, hL_basis.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.1,
        hL_basis.2.2.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.2.2, mul_one, mul_zero, add_zero, zero_add,
        smul_add, smul_smul, ToralFSN.ext1_add, ToralFSN.ext1_smul, hAq, hAqb, hAu3]
      have hs1 : s * (r₁ / (s - lam)) - r₁ / (s - lam) * lam = r₁ := by field_simp [sub_ne_zero.mpr h1]
      have hs2 : s * (r₂ / (s - conj lam)) - r₂ / (s - conj lam) * conj lam = r₂ := by
        field_simp [sub_ne_zero.mpr h2]
      have hs3 : s * (r₃ / (s - (μ₃ : ℂ))) - r₃ / (s - (μ₃ : ℂ)) * (μ₃ : ℂ) = r₃ := by
        field_simp [sub_ne_zero.mpr h3]
      calc _ = (s * (r₁ / (s - lam)) - r₁ / (s - lam) * lam) • q_raw +
               (s * (r₂ / (s - conj lam)) - r₂ / (s - conj lam) * conj lam) • q_bar +
               (s * (r₃ / (s - (μ₃ : ℂ))) - r₃ / (s - (μ₃ : ℂ)) * (μ₃ : ℂ)) • u₃ := by
                 simp only [sub_smul, mul_smul]; abel
        _ = r₁ • q_raw + r₂ • q_bar + r₃ • u₃ := by rw [hs1, hs2, hs3]
    obtain ⟨x, hx⟩ := hsol
    refine ⟨x, hx, fun y hy => ?_⟩
    have hdiff : s • (y - x) - ToralFSN.ext1 A (y - x) = 0 := by
      rw [smul_sub, ToralFSN.ext1_sub, sub_sub_sub_comm, hx, hy, sub_self]
    have hd1 : (s - lam) * L₁ (y - x) = 0 := by
      have h := congrArg L₁ hdiff
      simp only [map_sub, map_smul, map_zero, smul_eq_mul, (hL_eig _).1] at h
      rw [sub_mul, map_sub]; exact h
    have hd2 : (s - conj lam) * L₂ (y - x) = 0 := by
      have h := congrArg L₂ hdiff
      simp only [map_sub, map_smul, map_zero, smul_eq_mul, (hL_eig _).2.1] at h
      rw [sub_mul, map_sub]; exact h
    have hd3 : (s - (μ₃ : ℂ)) * L₃ (y - x) = 0 := by
      have h := congrArg L₃ hdiff
      simp only [map_sub, map_smul, map_zero, smul_eq_mul, (hL_eig _).2.2] at h
      rw [sub_mul, map_sub]; exact h
    exact sub_eq_zero.mp (hL_zero _
      ((mul_eq_zero.mp hd1).resolve_left (sub_ne_zero.mpr h1))
      ((mul_eq_zero.mp hd2).resolve_left (sub_ne_zero.mpr h2))
      ((mul_eq_zero.mp hd3).resolve_left (sub_ne_zero.mpr h3)))
  let s₀ : ℂ := q_raw.1
  let q₀ : ToralFSN.SectC := s₀⁻¹ • q_raw
  let p₀ : ToralFSN.SectC →ₗ[ℂ] ℂ := s₀ • L₁
  have hq0_eig : ToralFSN.ext1 A q₀ = lam • q₀ := by
    dsimp only [q₀]; rw [ToralFSN.ext1_smul, hAq, smul_comm]
  have hq0_n1 : q₀.1 = 1 := by change s₀⁻¹ * s₀ = 1; exact inv_mul_cancel₀ hq1
  have hp0_eig : ∀ v, p₀ (ToralFSN.ext1 A v) = lam * p₀ v := fun v => by
    dsimp only [p₀]; simp only [LinearMap.smul_apply, smul_eq_mul, (hL_eig v).1]; ring
  have hp0_n : p₀ q₀ = 1 := by
    change s₀ * L₁ (s₀⁻¹ • q_raw) = 1
    rw [map_smul, smul_eq_mul, hL_basis.1, mul_one, mul_inv_cancel₀ hq1]
  obtain ⟨h11₀, hh11₀, h11_u⟩ := hsolve 1
    (ToralFSN.ext2 (ToralFSN.second F u₀) q₀ (ToralFSN.conjSect q₀))
    hlam_ne1.symm hconj_ne1.symm hμ3_ne1.symm
  obtain ⟨h20₀, hh20₀, h20_u⟩ := hsolve (lam ^ 2)
    (ToralFSN.ext2 (ToralFSN.second F u₀) q₀ q₀)
    hlam2_ne_lam hlam2_ne_conj hlam2_ne_μ3
  let ed : ToralFSN.CriticalEigData F u₀ lam :=
    ⟨q₀, p₀, h11₀, h20₀, hq0_eig, hq0_n1, hp0_eig, hp0_n, by simpa using hh11₀, hh20₀⟩
  have huniq : ∀ ed' : ToralFSN.CriticalEigData F u₀ lam,
      ToralFSN.firstLyapunovVal F u₀ lam ed' = ToralFSN.firstLyapunovVal F u₀ lam ed := fun ed' => by
    have hne_conj : lam ≠ conj lam := fun h => hlam_im (by
      have := congrArg Complex.im h; simp at this; linarith)
    have hne_μ3 : lam ≠ (μ₃ : ℂ) := fun h => hlam_im (by simp [h])
    have hq'_eq : ed'.q = ed.q := by
      have h2 : (lam - conj lam) * L₂ ed'.q = 0 := by
        have := congrArg L₂ ed'.eigR
        rw [(hL_eig _).2.1, map_smul, smul_eq_mul] at this; linear_combination -this
      have h3 : (lam - (μ₃ : ℂ)) * L₃ ed'.q = 0 := by
        have := congrArg L₃ ed'.eigR
        rw [(hL_eig _).2.2, map_smul, smul_eq_mul] at this; linear_combination -this
      have hl2 : L₂ ed'.q = 0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne_conj)
      have hl3 : L₃ ed'.q = 0 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne_μ3)
      obtain ⟨c₁, c₂, c₃, hdec⟩ := hPinv ed'.q
      simp only [hdec, map_add, map_smul, smul_eq_mul,
        hL_basis.2.2.2.1, hL_basis.2.2.2.2.1, hL_basis.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.1,
        hL_basis.2.2.2.2.2.2.2.1, hL_basis.2.2.2.2.2.2.2.2] at hl2 hl3
      have hq_sc : ed'.q = (c₁ * s₀) • ed.q := by
        rw [hdec, show c₂ = 0 by simpa using hl2, show c₃ = 0 by simpa using hl3]
        simp [ed, q₀, smul_smul, mul_assoc, mul_inv_cancel₀ (show s₀ ≠ 0 from hq1)]
      have hcs : c₁ * s₀ = 1 := by
        have := congrArg Prod.fst hq_sc
        rw [ed'.norm1, Prod.smul_fst, smul_eq_mul, ed.norm1, mul_one] at this; exact this.symm
      rw [hq_sc, hcs, one_smul]
    have hp'_eq : ed'.dual = ed.dual := by
      have hd_qb : ed'.dual q_bar = 0 := by
        have := ed'.dual_eig q_bar; rw [hAqb, map_smul, smul_eq_mul] at this
        exact (mul_eq_zero.mp (by linear_combination this :
          (conj lam - lam) * ed'.dual q_bar = 0)).resolve_left (sub_ne_zero.mpr hne_conj.symm)
      have hd_u3 : ed'.dual u₃ = 0 := by
        have := ed'.dual_eig u₃; rw [hAu3, map_smul, smul_eq_mul] at this
        exact (mul_eq_zero.mp (by linear_combination this :
          ((μ₃ : ℂ) - lam) * ed'.dual u₃ = 0)).resolve_left (sub_ne_zero.mpr hne_μ3.symm)
      have hd_qr : ed'.dual q_raw = s₀ := by
        have h1 : ed'.dual q₀ = 1 := by
          change ed'.dual ed.q = 1; rw [← hq'_eq]; exact ed'.dual_norm
        dsimp only [q₀] at h1; rw [map_smul, smul_eq_mul] at h1
        calc ed'.dual q_raw = s₀ * (s₀⁻¹ * ed'.dual q_raw) := by
              field_simp [show s₀ ≠ 0 from hq1]
          _ = s₀ := by rw [h1, mul_one]
      apply LinearMap.ext; intro v
      obtain ⟨c₁, c₂, c₃, rfl⟩ := hPinv v
      simp only [map_add, map_smul, smul_eq_mul, hd_qr, hd_qb, hd_u3, ed, p₀,
        LinearMap.smul_apply, hL_basis.1, hL_basis.2.1, hL_basis.2.2.1]
      ring
    have hh11'_eq : ed'.h11 = ed.h11 := h11_u ed'.h11 (by simpa [hq'_eq] using ed'.eq_h11)
    have hh20'_eq : ed'.h20 = ed.h20 := h20_u ed'.h20 (by simpa [hq'_eq] using ed'.eq_h20)
    unfold ToralFSN.firstLyapunovVal
    rw [hq'_eq, hp'_eq, hh11'_eq, hh20'_eq]
  exact ⟨⟨ed⟩, fun ed₁ ed₂ => (huniq ed₁).trans (huniq ed₂).symm⟩

private lemma eigData_at_critical {sys : ToralFSN.System} {cyc : ToralFSN.Cycle sys}
    {chart : ToralFSN.Chart} {raw : ToralFSN.Raw} {m : ToralFSN.Sect → ℝ} {cf : ToralFSN.Coeff}
    {branch : ToralFSN.Params → ToralFSN.Sect} {rate : ToralFSN.Params → ℝ} {crit : ℝ → ℝ}
    {hyp : ToralFSN.SimpleII cyc chart raw m cf} {ret : ToralFSN.Return cyc chart}
    {red : ToralFSN.Reduction ret.K m cf branch rate}
    {hc : ToralFSN.Critical (ToralFSN.logPair ret.K branch rate) crit}
    (lyap : ToralFSN.LyapunovData hyp ret red hc) (ha : 0 < cf.a) :
    ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      let par := ToralFSN.curve crit eps
      Nonempty (ToralFSN.CriticalEigData (ToralFSN.step ret.K par) (branch par)
        (ToralFSN.upper ret.K branch rate par)) ∧
      ∀ ed : ToralFSN.CriticalEigData (ToralFSN.step ret.K par) (branch par)
          (ToralFSN.upper ret.K branch rate par),
        ToralFSN.firstLyapunovVal (ToralFSN.step ret.K par) (branch par)
          (ToralFSN.upper ret.K branch rate par) ed =
        ToralFSN.firstLyapunov (ToralFSN.step ret.K par) (branch par)
          (ToralFSN.upper ret.K branch rate par) := by
  let nf := lyap.nf
  have hβ_ne : cf.β ≠ 0 := fun h => hyp.simple.1 (by simp [h])
  have hsqrt_t : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht_cp : Tendsto (fun δ : ℝ => ((0 : ℝ), δ)) (𝓝 0) (𝓝 (0 : ToralFSN.CPar)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  have ht_st : Tendsto (fun δ : ℝ => ((0 : ToralFSN.CState), ((0 : ℝ), δ))) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0
  -- Continuity of the leading x-component derivative at δ = 0
  let X1 : ToralFSN.CState × ℝ → ℝ := fun q => (ToralFSN.fromW cf.a (nf.fromNF (q.1, (0, q.2))).1).1
  have hX1_sm : ToralFSN.SmoothNear X1 (0, 0) := by
    have hfp : ToralFSN.SmoothNear (fun q : ToralFSN.CState × ℝ => (nf.fromNF (q.1, (0, q.2))).1) (0, 0) := by
      have ht : Tendsto (fun q : ToralFSN.CState × ℝ => (q.1, ((0 : ℝ), q.2))) (𝓝 (0, 0)) (𝓝 (0, 0)) :=
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).tendsto (0, 0)
      filter_upwards [ht.eventually nf.smoothFrom] with q hq
      exact (hq.comp q (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).fst
    have h0 : (nf.fromNF ((0 : ToralFSN.CState), ((0 : ℝ), (0 : ℝ)))).1 = 0 := by
      have := nf.fixesZero.self_of_nhds.2.1; exact congrArg Prod.fst this
    have hfw : ToralFSN.SmoothNear (fun w : ℂ => (ToralFSN.fromW cf.a w).1)
        (nf.fromNF ((0 : ToralFSN.CState), ((0 : ℝ), (0 : ℝ)))).1 := by
      rw [h0]; exact (ToralFSN.fromW_smooth ha).mono fun _ hp => hp.fst
    exact SmoothNear.comp (fn := fun q : ToralFSN.CState × ℝ => (nf.fromNF (q.1, (0, q.2))).1)
      (base := ((0 : ToralFSN.CState), (0 : ℝ))) hfw hfp
  let κ : ℝ → ℂ := fun δ => (1 / 2 : ℂ) *
    ((fderiv ℝ (fun u : ToralFSN.CState => X1 (u, δ)) 0 (1, 0) : ℂ) -
     Complex.I * (fderiv ℝ (fun u : ToralFSN.CState => X1 (u, δ)) 0 (Complex.I, 0) : ℂ))
  have hκ_c : ContinuousAt κ 0 := by
    have hd_sm : ToralFSN.SmoothNear (fun δ : ℝ => fderiv ℝ X1 (0, δ)) 0 := by
      have harg : Tendsto (fun δ : ℝ => ((0 : ToralFSN.CState), δ)) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_const.prodMk continuous_id).tendsto 0
      filter_upwards [harg.eventually hX1_sm.derivative] with δ hδ
      exact hδ.comp δ (contDiffAt_const.prodMk contDiffAt_id)
    have hκ_eq : ∀ᶠ δ : ℝ in 𝓝 0, κ δ = (1 / 2 : ℂ) *
        ((fderiv ℝ X1 (0, δ) ((1, 0), 0) : ℂ) -
         Complex.I * (fderiv ℝ X1 (0, δ) ((Complex.I, 0), 0) : ℂ)) := by
      have harg : Tendsto (fun δ : ℝ => ((0 : ToralFSN.CState), δ)) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_const.prodMk continuous_id).tendsto 0
      filter_upwards [harg.eventually hX1_sm] with δ hδ
      have hcomp : ∀ v : ToralFSN.CState,
          fderiv ℝ (fun u : ToralFSN.CState => X1 (u, δ)) 0 v = fderiv ℝ X1 (0, δ) (v, 0) :=
        fun v => DFunLike.congr_fun
          (HasFDerivAt.comp (g := X1) (f := fun u : ToralFSN.CState => (u, δ)) (0 : ToralFSN.CState)
            (hδ.differentiableAt (by simp)).hasFDerivAt
            ((hasFDerivAt_id (0 : ToralFSN.CState)).prodMk
              (hasFDerivAt_const δ (0 : ToralFSN.CState)))).fderiv v
      simp only [κ, hcomp]
    have hc_rhs : ContinuousAt (fun δ : ℝ => (1 / 2 : ℂ) *
        ((fderiv ℝ X1 (0, δ) ((1, 0), 0) : ℂ) -
         Complex.I * (fderiv ℝ X1 (0, δ) ((Complex.I, 0), 0) : ℂ))) 0 := by
      have hc1 : ContinuousAt (fun δ : ℝ => fderiv ℝ X1 (0, δ) ((1, 0), 0)) 0 :=
        (hd_sm.atBase.clm_apply contDiffAt_const).continuousAt
      have hc2 : ContinuousAt (fun δ : ℝ => fderiv ℝ X1 (0, δ) ((Complex.I, 0), 0)) 0 :=
        (hd_sm.atBase.clm_apply contDiffAt_const).continuousAt
      exact continuousAt_const.mul
        ((Complex.continuous_ofReal.continuousAt.comp hc1).sub
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hc2)))
    exact hc_rhs.congr (hκ_eq.mono fun _ h => h.symm)
  have hκ0_ne : κ 0 ≠ 0 := by
    intro h0
    have hre : fderiv ℝ (fun u : ToralFSN.CState => X1 (u, 0)) 0 (1, 0) = 0 := by
      have := congrArg Complex.re h0; simp [κ] at this; exact this
    have him : fderiv ℝ (fun u : ToralFSN.CState => X1 (u, 0)) 0 (Complex.I, 0) = 0 := by
      have := congrArg Complex.im h0; simp [κ] at this; exact this
    have hX1_0 : (fun u : ToralFSN.CState => X1 (u, 0)) =ᶠ[𝓝 (0 : ToralFSN.CState)]
        fun u => (ToralFSN.fromW cf.a u.1).1 := by
      have ht : Tendsto (fun u : ToralFSN.CState => (u, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_id.prodMk continuous_const).tendsto 0
      filter_upwards [ht.eventually nf.deltaZero] with u hu
      simp only [X1, hu.2.1]
    have hd_fw : ∀ v : ℂ, fderiv ℝ (fun w : ℂ => (ToralFSN.fromW cf.a w).1) 0 v =
        fderiv ℝ (fun u : ToralFSN.CState => X1 (u, 0)) 0 (v, 0) := fun v => by
      have hcomp := (((ToralFSN.fromW_smooth ha).atBase.fst.differentiableAt (by simp)).hasFDerivAt.comp
        (0 : ToralFSN.CState) (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt).congr_of_eventuallyEq
          hX1_0
      exact (DFunLike.congr_fun hcomp.fderiv (v, 0)).symm
    have hfw1 : fderiv ℝ (fun w : ℂ => (ToralFSN.fromW cf.a w).1) 0 1 = 0 := by
      rw [hd_fw 1, hre]
    have hfwi : fderiv ℝ (fun w : ℂ => (ToralFSN.fromW cf.a w).1) 0 Complex.I = 0 := by
      rw [hd_fw Complex.I, him]
    have hall : ∀ v : ℂ, fderiv ℝ (fun w : ℂ => (ToralFSN.fromW cf.a w).1) 0 v = 0 := fun v => by
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
      rw [hv, map_add, map_smul, map_smul, hfw1, hfwi, smul_zero, smul_zero, add_zero]
    have hinv : ∀ x : ℝ × ℝ, fderiv ℝ (ToralFSN.fromW cf.a) 0 (fderiv ℝ (ToralFSN.wChart cf.a) 0 x) = x :=
      fun x => by
        have hfw_d' : HasFDerivAt (ToralFSN.fromW cf.a) (fderiv ℝ (ToralFSN.fromW cf.a) 0)
            (ToralFSN.wChart cf.a 0) := by
          rw [show ToralFSN.wChart cf.a 0 = 0 from ToralFSN.wChart_zero cf.a]
          exact ((ToralFSN.fromW_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
        exact DFunLike.congr_fun ((hfw_d'.comp (0 : ℝ × ℝ)
          ((ToralFSN.wChart_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt).unique
          ((hasFDerivAt_id (0 : ℝ × ℝ)).congr_of_eventuallyEq (ToralFSN.fromW_wChart ha))) x
    have hfst_eq : (1 : ℝ) = (fderiv ℝ (ToralFSN.fromW cf.a) 0
        (fderiv ℝ (ToralFSN.wChart cf.a) 0 (1, 0))).1 := by rw [hinv (1, 0)]
    have hzero : (fderiv ℝ (ToralFSN.fromW cf.a) 0
        (fderiv ℝ (ToralFSN.wChart cf.a) 0 (1, 0))).1 = 0 := by
      have hc := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (0 : ℂ)
        ((ToralFSN.fromW_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
      exact (DFunLike.congr_fun hc.fderiv _).symm.trans (hall _)
    linarith
  have hκ_ne : ∀ᶠ δ : ℝ in 𝓝 0, κ δ ≠ 0 := hκ_c.eventually_ne hκ0_ne
  have hA_near1 : ∀ᶠ δ : ℝ in 𝓝 0,
      3 * (nf.A ((0, 0), (0, δ))).re ^ 2 > (nf.A ((0, 0), (0, δ))).im ^ 2 := by
    have hAc : ContinuousAt (fun δ : ℝ => nf.A ((0, 0), (0, δ))) 0 :=
      ContinuousAt.comp (g := nf.A) (f := fun δ : ℝ => (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), δ)))
        nf.contDiffA.self_of_nhds.continuousAt (by fun_prop)
    have h1 : nf.A ((0, 0), (0, (0 : ℝ))) = 1 := nf.A_init ((0, 0), 0)
    exact ((Complex.continuous_im.continuousAt.comp hAc).pow 2).eventually_lt
      (continuousAt_const.mul ((Complex.continuous_re.continuousAt.comp hAc).pow 2)) (by simp [h1])
  have hμ3_ne : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ),
      |ToralFSN.lambda3 rate (ToralFSN.curve crit eps)| ≠ 1 := by
    obtain ⟨C, _, hC⟩ := (red.weakExpansion hc).exists_pos
    have hsm : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), C * eps < |cf.β| :=
      ((by fun_prop : ContinuousAt (fun eps : ℝ => C * eps) 0).eventually
        (by simpa using gt_mem_nhds (abs_pos.mpr hβ_ne))).filter_mono nhdsWithin_le_nhds
    have hsm2 : ∀ᶠ eps : ℝ in 𝓝[>] (0 : ℝ), (|cf.β| + C * eps) * eps < 1 :=
      ((by fun_prop : ContinuousAt (fun eps : ℝ => (|cf.β| + C * eps) * eps) 0).eventually
        (by simpa using gt_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds
    filter_upwards [eventually_mem_nhdsWithin, hC.bound.filter_mono nhdsWithin_le_nhds, hsm, hsm2]
      with eps hpos hbd hlt hlt1
    have hbd' : |ToralFSN.lambda3 rate (ToralFSN.curve crit eps) - (1 + cf.β * eps)| ≤ C * eps ^ 2 := by
      simpa only [Real.norm_eq_abs, abs_of_pos hpos, abs_of_nonneg (sq_nonneg eps)] using hbd
    have hne0 : ToralFSN.lambda3 rate (ToralFSN.curve crit eps) - 1 ≠ 0 := fun hz => by
      have h1 : |cf.β| * eps ≤ C * eps ^ 2 := by
        rw [show ToralFSN.lambda3 rate (ToralFSN.curve crit eps) - (1 + cf.β * eps) =
            (ToralFSN.lambda3 rate (ToralFSN.curve crit eps) - 1) - cf.β * eps by ring,
          hz, zero_sub, abs_neg, abs_mul, abs_of_pos hpos] at hbd'
        exact hbd'
      have h2 : |cf.β| ≤ C * eps := le_of_mul_le_mul_right (by nlinarith) hpos
      linarith
    have hpos_l : 0 < ToralFSN.lambda3 rate (ToralFSN.curve crit eps) := by
      have htri := abs_add_le
        (ToralFSN.lambda3 rate (ToralFSN.curve crit eps) - (1 + cf.β * eps)) (cf.β * eps)
      rw [show ToralFSN.lambda3 rate (ToralFSN.curve crit eps) - (1 + cf.β * eps) + cf.β * eps =
        ToralFSN.lambda3 rate (ToralFSN.curve crit eps) - 1 by ring, abs_mul, abs_of_pos hpos] at htri
      have habs : |ToralFSN.lambda3 rate (ToralFSN.curve crit eps) - 1| < 1 :=
        lt_of_le_of_lt (by nlinarith) hlt1
      linarith [(abs_lt.mp habs).1]
    rw [abs_of_pos hpos_l]; exact fun h => hne0 (sub_eq_zero.mpr h)
  filter_upwards [
    eventually_mem_nhdsWithin,
    hsqrt_t.eventually (ht_st.eventually nf.smoothQ),
    hsqrt_t.eventually (ht_st.eventually nf.smoothFrom),
    hsqrt_t.eventually (ht_st.eventually nf.smoothTo),
    hsqrt_t.eventually (ht_st.eventually nf.smoothToSect),
    hsqrt_t.eventually (ht_st.eventually nf.conjugacy.eventually_nhds),
    hsqrt_t.eventually (ht_st.eventually nf.toSectConj.eventually_nhds),
    hsqrt_t.eventually (ht_cp.eventually nf.fixesZero),
    hsqrt_t.eventually (ht_cp.eventually nf.linearQ),
    hsqrt_t.eventually (ht_cp.eventually nf.specWeak),
    hsqrt_t.eventually (ht_cp.eventually nf.specUpper),
    hsqrt_t.eventually (((continuous_const.prodMk continuous_id).tendsto 0).eventually hX1_sm.eventually_nhds),
    hsqrt_t.eventually hκ_ne,
    hsqrt_t.eventually hA_near1,
    (hc.near.eventually (red.graph.nearPlace.eventually red.layer.smooth)).filter_mono nhdsWithin_le_nhds,
    (hc.near.eventually red.graph.solves).filter_mono nhdsWithin_le_nhds,
    (hc.near.eventually red.unitIff).filter_mono nhdsWithin_le_nhds,
    hc.solves.filter_mono nhdsWithin_le_nhds,
    (red.negativeDiscr ha hc).filter_mono nhdsWithin_le_nhds,
    hμ3_ne]
    with eps heps hQp hfp htp hSp hcj htc hfz hlinQ hsw hsup hX1d hκne hA1 hKsm hbrs hunit hcs hdisc hμ3ne
  let δ := Real.sqrt eps
  have hδ : 0 < δ := Real.sqrt_pos.mpr heps
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hδ_sq : δ ^ 2 = eps := Real.sq_sqrt heps.le
  let p : ToralFSN.CPar := (0, δ)
  let par : ToralFSN.Params := ToralFSN.curve crit eps
  have hpar_eq : ToralFSN.scaledPar crit 0 δ = par := by
    simp [ToralFSN.scaledPar, par, ToralFSN.curve, hδ_sq]
  let F : ToralFSN.Sect → ToralFSN.Sect := ToralFSN.step ret.K par
  let u₀ : ToralFSN.Sect := branch par
  let lam : ℂ := ToralFSN.upper ret.K branch rate par
  let μ₃ : ℝ := ToralFSN.lambda3 rate par
  have hlam_eq : nf.A ((0, 0), p) = lam := by
    dsimp only [p, lam]; rw [hsup hδ, show ToralFSN.scaledPar crit 0 δ = par from hpar_eq]
  have hμ3_eq : 1 + δ ^ 2 * deriv (fun Z => nf.B1 ((0, Z), p)) 0 = μ₃ := by
    dsimp only [p, μ₃]; rw [hsw, show ToralFSN.scaledPar crit 0 δ = par from hpar_eq]
  have hF_sm : ContDiffAt ℝ 4 F u₀ := by
    have hKc : ContDiffAt ℝ 4 (fun x : ToralFSN.Sect => ret.K (par, x)) u₀ :=
      (hKsm.of_le (by simp)).comp u₀ (contDiffAt_const.prodMk contDiffAt_id)
    exact (contDiffAt_fst.add hKc.fst).prodMk
      ((contDiffAt_snd.fst.add (hKc.snd.fst.const_smul par.2)).prodMk
       (contDiffAt_snd.snd.add (hKc.snd.snd.const_smul par.2)))
  let Pp : ToralFSN.CState →L[ℝ] ToralFSN.Sect := fderiv ℝ (fun u : ToralFSN.CState => nf.toSect (u, p)) 0
  let Qp : ToralFSN.Sect →L[ℝ] ToralFSN.CState := (fderiv ℝ (fun u : ToralFSN.CState => nf.toNF (u, p)) 0).comp
    (((fderiv ℝ (ToralFSN.wChart cf.a) 0).comp
      ((δ⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
       ((δ ^ 2)⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))).prod
     ((δ ^ 2)⁻¹ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
  have hto_d : HasFDerivAt (fun u : ToralFSN.CState => nf.toNF (u, p))
      (fderiv ℝ (fun u : ToralFSN.CState => nf.toNF (u, p)) 0) 0 :=
    ((htp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
  have hfr_d : HasFDerivAt (fun u : ToralFSN.CState => nf.fromNF (u, p))
      (fderiv ℝ (fun u : ToralFSN.CState => nf.fromNF (u, p)) 0) 0 :=
    ((hfp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
  have hPp_eq : ∀ w : ToralFSN.CState, Pp w =
      let df := fderiv ℝ (fun u => nf.fromNF (u, p)) 0 w
      let dw := fderiv ℝ (ToralFSN.fromW cf.a) 0 df.1
      (δ * dw.1, δ ^ 2 * dw.2, δ ^ 2 * df.2) := fun w => by
    have hfw_0 : HasFDerivAt (ToralFSN.fromW cf.a) (fderiv ℝ (ToralFSN.fromW cf.a) 0)
        (nf.fromNF (0, p)).1 := by
      rw [hfz.2.1]; exact ((ToralFSN.fromW_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
    have hfr1 := (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp (0 : ToralFSN.CState) hfr_d
    have hfw_d := HasFDerivAt.comp (g := ToralFSN.fromW cf.a)
      (f := fun u : ToralFSN.CState => (nf.fromNF (u, p)).1) (0 : ToralFSN.CState) hfw_0 hfr1
    have htot : HasFDerivAt (fun u : ToralFSN.CState => nf.toSect (u, p)) _ 0 :=
      (((hfw_d.fst.const_mul δ).prodMk
        ((hfw_d.snd.const_mul (δ ^ 2)).prodMk (hfr_d.snd.const_mul (δ ^ 2)))).const_add
        (branch par)).congr_of_eventuallyEq (Eventually.of_forall fun u => by
          dsimp only; rw [nf.toSectDef (u, p)]; simp [p, hpar_eq])
    exact DFunLike.congr_fun htot.fderiv w
  have hPp_Qp : ∀ v : ToralFSN.Sect, Pp (Qp v) = v := fun v => by
    have hinv_nf : ∀ w : ToralFSN.CState,
        fderiv ℝ (fun u => nf.fromNF (u, p)) 0 (fderiv ℝ (fun u => nf.toNF (u, p)) 0 w) = w := fun w => by
      have hev : ((fun u => nf.fromNF (u, p)) ∘ fun u => nf.toNF (u, p)) =ᶠ[𝓝 (0 : ToralFSN.CState)] id :=
        (((continuous_id.prodMk continuous_const).tendsto 0).eventually hcj).mono fun x hx => hx.2.1
      have hfr_d' : HasFDerivAt (fun u => nf.fromNF (u, p))
          (fderiv ℝ (fun u => nf.fromNF (u, p)) 0) (nf.toNF (0, p)) := by
        rw [hfz.2.2.1]; exact hfr_d
      exact DFunLike.congr_fun ((hfr_d'.comp (0 : ToralFSN.CState) hto_d).unique
        ((hasFDerivAt_id (0 : ToralFSN.CState)).congr_of_eventuallyEq hev)) w
    have hinv_fw : ∀ x : ℝ × ℝ,
        fderiv ℝ (ToralFSN.fromW cf.a) 0 (fderiv ℝ (ToralFSN.wChart cf.a) 0 x) = x := fun x => by
      have hfw_d' : HasFDerivAt (ToralFSN.fromW cf.a) (fderiv ℝ (ToralFSN.fromW cf.a) 0)
          (ToralFSN.wChart cf.a 0) := by
        rw [show ToralFSN.wChart cf.a 0 = 0 from ToralFSN.wChart_zero cf.a]
        exact ((ToralFSN.fromW_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
      exact DFunLike.congr_fun ((hfw_d'.comp (0 : ℝ × ℝ)
        ((ToralFSN.wChart_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt).unique
        ((hasFDerivAt_id (0 : ℝ × ℝ)).congr_of_eventuallyEq (ToralFSN.fromW_wChart ha))) x
    rw [hPp_eq]; simp only [Qp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      hinv_nf, hinv_fw]
    apply Prod.ext
    · field_simp [hδ_ne]
    · apply Prod.ext <;> field_simp [hδ_ne]
  have hQp_Pp : ∀ u : ToralFSN.CState, Qp (Pp u) = u := fun u => by
    have hinv_nf' : ∀ w : ToralFSN.CState,
        fderiv ℝ (fun u => nf.toNF (u, p)) 0 (fderiv ℝ (fun u => nf.fromNF (u, p)) 0 w) = w := fun w => by
      have hev : ((fun u => nf.toNF (u, p)) ∘ fun u => nf.fromNF (u, p)) =ᶠ[𝓝 (0 : ToralFSN.CState)] id :=
        (((continuous_id.prodMk continuous_const).tendsto 0).eventually hcj).mono fun x hx => hx.1
      have hto_d' : HasFDerivAt (fun u => nf.toNF (u, p))
          (fderiv ℝ (fun u => nf.toNF (u, p)) 0) (nf.fromNF (0, p)) := by
        rw [hfz.2.1]; exact hto_d
      exact DFunLike.congr_fun ((hto_d'.comp (0 : ToralFSN.CState) hfr_d).unique
        ((hasFDerivAt_id (0 : ToralFSN.CState)).congr_of_eventuallyEq hev)) w
    have hinv_wc : ∀ w : ℂ,
        fderiv ℝ (ToralFSN.wChart cf.a) 0 (fderiv ℝ (ToralFSN.fromW cf.a) 0 w) = w := fun w => by
      have hwc_d' : HasFDerivAt (ToralFSN.wChart cf.a) (fderiv ℝ (ToralFSN.wChart cf.a) 0)
          (ToralFSN.fromW cf.a 0) := by
        rw [ToralFSN.fromW_zero ha]
        exact ((ToralFSN.wChart_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
      exact DFunLike.congr_fun ((hwc_d'.comp (0 : ℂ)
        ((ToralFSN.fromW_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt).unique
        ((hasFDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (ToralFSN.wChart_fromW ha))) w
    rw [hPp_eq u]
    simp only [Qp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [inv_mul_cancel_left₀ hδ_ne, inv_mul_cancel_left₀ (pow_ne_zero 2 hδ_ne),
      inv_mul_cancel_left₀ (pow_ne_zero 2 hδ_ne), hinv_wc, hinv_nf']
  let P_δ : ToralFSN.CState ≃L[ℝ] ToralFSN.Sect :=
    { toLinearEquiv :=
        { toFun := Pp, invFun := Qp, left_inv := hQp_Pp, right_inv := hPp_Qp
          map_add' := Pp.map_add, map_smul' := Pp.map_smul }
      continuous_toFun := Pp.continuous
      continuous_invFun := Qp.continuous }
  have hconj_lin : ∀ u : ToralFSN.CState, fderiv ℝ F u₀ (P_δ u) = P_δ (lam * u.1, μ₃ * u.2) := fun u => by
    have hQ_d : HasFDerivAt (fun x : ToralFSN.CState => nf.Q (x, p))
        (fderiv ℝ (fun x : ToralFSN.CState => nf.Q (x, p)) 0) 0 :=
      ((hQp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
    have hS_d : HasFDerivAt (fun x : ToralFSN.CState => nf.toSect (x, p)) Pp 0 :=
      ((hSp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
    have hF_d : HasFDerivAt F (fderiv ℝ F u₀) u₀ := (hF_sm.differentiableAt (by norm_num)).hasFDerivAt
    have hto0 : nf.toSect (0, p) = u₀ := by dsimp only [p, u₀]; rw [hfz.2.2.2.2, hpar_eq]
    have hev : (fun x : ToralFSN.CState => nf.toSect (nf.Q (x, p), p)) =ᶠ[𝓝 (0 : ToralFSN.CState)]
        fun x => F (nf.toSect (x, p)) :=
      (((continuous_id.prodMk continuous_const).tendsto 0).eventually htc).mono fun x hx => by
        have hx' : nf.toSect (nf.Q (x, p), p) =
            ToralFSN.step ret.K (ToralFSN.scaledPar crit 0 δ) (nf.toSect (x, p)) := hx hδ_ne
        dsimp only [F]
        rwa [hpar_eq] at hx'
    have h1 := HasFDerivAt.comp (g := fun x : ToralFSN.CState => nf.toSect (x, p))
      (f := fun x : ToralFSN.CState => nf.Q (x, p)) (0 : ToralFSN.CState) (by rw [hfz.1]; exact hS_d) hQ_d
    have h2 := (HasFDerivAt.comp (g := F) (f := fun x : ToralFSN.CState => nf.toSect (x, p)) (0 : ToralFSN.CState)
      (by rw [hto0]; exact hF_d) hS_d).congr_of_eventuallyEq hev
    have heq := DFunLike.congr_fun (h1.unique h2) u
    change Pp (fderiv ℝ (fun x => nf.Q (x, p)) 0 u) = fderiv ℝ F u₀ (Pp u) at heq
    rw [hlinQ u, hlam_eq, hμ3_eq] at heq
    exact heq.symm
  have hlam_norm : ‖lam‖ = 1 := by
    have hsq := (ToralFSN.upperNorm (hdisc heps)).trans (hunit.mp hcs)
    change ‖lam‖ ^ 2 = 1 at hsq
    nlinarith [norm_nonneg lam]
  have hlam_im : lam.im ≠ 0 := (ToralFSN.upperPositive (hdisc heps)).ne'
  have hlam3 : lam ^ 3 ≠ 1 := fun h3 => by
    have him3 : (lam ^ 3).im = lam.im * (3 * lam.re ^ 2 - lam.im ^ 2) := by
      simp [pow_three, Complex.mul_im, Complex.mul_re]; ring
    rw [h3, Complex.one_im] at him3
    rw [hlam_eq] at hA1
    exact hlam_im ((mul_eq_zero.mp him3.symm).resolve_right (by linarith : 3 * lam.re ^ 2 - lam.im ^ 2 ≠ 0))
  have hq_raw_1 : ((1 / 2 : ℂ) • (ToralFSN.ofRealSect (P_δ (1, 0)) -
      Complex.I • ToralFSN.ofRealSect (P_δ (Complex.I, 0)))).1 = (δ : ℂ) * κ δ := by
    have hP1 : ∀ u : ToralFSN.CState,
        (P_δ u).1 = δ * fderiv ℝ (fun x : ToralFSN.CState => X1 (x, δ)) 0 u := fun u => by
      have h1 : HasFDerivAt (fun x : ToralFSN.CState => (nf.toSect (x, p)).1)
          ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp Pp) 0 :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp (0 : ToralFSN.CState)
          (((hSp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt)
      have h2 : HasFDerivAt (fun x : ToralFSN.CState => (branch par).1 + δ * X1 (x, δ))
          (δ • fderiv ℝ (fun x : ToralFSN.CState => X1 (x, δ)) 0) 0 := by
        have hdX := ((hX1d.self_of_nhds.comp (0 : ToralFSN.CState)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
        exact (hdX.const_mul δ).const_add (branch par).1
      have heq : (fun x : ToralFSN.CState => (nf.toSect (x, p)).1) =ᶠ[𝓝 (0 : ToralFSN.CState)]
          fun x => (branch par).1 + δ * X1 (x, δ) :=
        Eventually.of_forall fun x => by dsimp only; rw [nf.toSectDef (x, p)]; simp [p, hpar_eq, X1]
      exact DFunLike.congr_fun ((h1.congr_of_eventuallyEq heq.symm).unique h2) u
    simp only [Prod.smul_fst, Prod.fst_sub, ToralFSN.ofRealSect, smul_eq_mul, hP1, κ]
    push_cast; ring
  have hq1_ne : ((1 / 2 : ℂ) • (ToralFSN.ofRealSect (P_δ (1, 0)) -
      Complex.I • ToralFSN.ofRealSect (P_δ (Complex.I, 0)))).1 ≠ 0 := by
    rw [hq_raw_1]; exact mul_ne_zero (by exact_mod_cast hδ_ne) hκne
  obtain ⟨hne, huniq⟩ := diag_eigData_unique P_δ hconj_lin hlam_norm hlam_im hlam3 hμ3ne hq1_ne
  refine ⟨hne, fun ed => ?_⟩
  unfold ToralFSN.firstLyapunov
  rw [dite_eq_left hne]
  exact huniq ed (Classical.choice hne)

end ToralFSN.PalomarBridge

/-! ### The three Palomar Comparator target theorems -/

namespace ToralFSN.Palomar

open ToralFSN.PalomarBridge

theorem fastCycle_div_integral {sys : System} {μ : ℝ} {s : Plane} {T r₀ : ℝ}
    {Γ : ℝ → Plane} {test coord : Plane → ℝ} {fromCoord : ℝ → Plane} {D : ℝ → ℝ}
    (hT : 0 < T) (hpath : fastPath sys μ (Γ 0, s) T Γ) (hclose : Γ T = Γ 0)
    (hfrom0 : fromCoord r₀ = Γ 0) (htest_cd : SmoothNear test (Γ 0))
    (hcoord_cd : SmoothNear coord (Γ 0)) (hfrom_cd : SmoothNear fromCoord r₀)
    (hD_cd : SmoothNear D r₀) (hD0 : D r₀ = 0)
    (htest_from : ∀ᶠ r in 𝓝 r₀, test (fromCoord r) = 0)
    (hcoord_from : ∀ᶠ r in 𝓝 r₀, coord (fromCoord r) = r)
    (hrec : ∀ᶠ X in 𝓝 (Γ 0), test X = 0 → fromCoord (coord X) = X)
    (htrans : fderiv ℝ test (Γ 0) (sys.fast ((μ, 0), Γ 0, s)) ≠ 0)
    (hobs : ∀ᶠ q : ℝ × ℝ in 𝓝 (r₀, T), ∀ p : ℝ → Plane,
      fastPath sys μ (fromCoord q.1, s) q.2 p → test (p q.2) = 0 →
        coord (p q.2) = q.1 + D q.1) :
    1 + deriv D r₀ = Real.exp (∫ t in (0 : ℝ)..T, fastDiv sys μ s (Γ t)) ∧
    Real.log (1 + deriv D r₀) = ∫ t in (0 : ℝ)..T, fastDiv sys μ s (Γ t) :=
  ToralFSN.fastCycle_div_integral (sys := toIntSys sys) hT hpath hclose hfrom0 htest_cd
    hcoord_cd hfrom_cd hD_cd hD0 htest_from hcoord_from hrec htrans hobs

theorem canonical_normalization {sys : System} (cyc : Cycle sys) :
    (∃ raw₀ : Raw,
      raw₀.coord = canonCoord (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0)) ∧
      raw₀.fromCoord = canonFromCoord (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0)) ∧
      raw₀.slowInverse = Prod.snd ∧ SmoothNear raw₀.integral 0 ∧
      FastData cyc (canonChart (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0))) raw₀ ∧
      ObservedAllReturns cyc (canonChart (cyc.orbit 0) (sys.fast (0, cyc.orbit 0, 0))) raw₀) ∧
    (∀ {chart₀ : Chart} {raw₀ : Raw}, CanonicalFold cyc chart₀ raw₀ →
      ∃ (chart_b : Chart) (raw_b : Raw) (m_b : Sect → ℝ),
        FastData cyc chart_b raw_b ∧ SmoothNear raw_b.integral 0 ∧
        chart_b.test = chart₀.test ∧ raw_b.coord = raw₀.coord ∧
        raw_b.fromCoord = raw₀.fromCoord ∧ raw_b.disp = raw₀.disp ∧
        raw_b.integral = raw₀.integral ∧ SmoothNear m_b 0 ∧
        (∀ᶠ args in 𝓝 (0 : Plane), m_b (0, args) = 0 ∧ fderiv ℝ m_b (0, args) (axis 1) = 0) ∧
        HasDerivAt (deriv (fun xx => m_b (axis xx))) (-1) 0 ∧
        (∀ᶠ args in 𝓝 (0 : Sect),
          let pt := raw_b.point chart_b (sheet m_b args)
          raw_b.disp pt = 0 ∧ Real.log (1 + raw_b.dr pt) = args.1) ∧
        (ObservedAllReturns cyc chart₀ raw₀ → ObservedAllReturns cyc chart_b raw_b) ∧
        ((fderiv ℝ (raw_b.drift chart_b m_b) 0 (axis 1)).1 ≠ 0 →
          ∃ (chart_n : Chart) (raw_n : Raw) (m_n : Sect → ℝ) (cf : Coeff),
            FastData cyc chart_n raw_n ∧
            (raw_n.disp 0 = 0 ∧ raw_n.dr 0 = 0 ∧ fderiv ℝ raw_n.dr 0 (0, 1) ≠ 0 ∧
              ∃ vec : Plane, fderiv ℝ raw_n.disp 0 ((0, vec), 0) ≠ 0) ∧
            raw_n.integral 0 = 0 ∧ SmoothNear m_n 0 ∧
            (∀ᶠ args in 𝓝 (0 : Plane), m_n (0, args) = 0 ∧ fderiv ℝ m_n (0, args) (axis 1) = 0) ∧
            HasDerivAt (deriv (fun xx => m_n (axis xx))) (-1) 0 ∧
            (∀ᶠ args in 𝓝 (0 : Sect),
              let pt := raw_n.point chart_n (sheet m_n args)
              raw_n.disp pt = 0 ∧ Real.log (1 + raw_n.dr pt) = args.1) ∧
            (∀ vec, fderiv ℝ (raw_n.drift chart_n m_n) 0 vec = driftLinear cf vec) ∧
            HasDerivAt (deriv (fun xx => raw_n.drift chart_n m_n (axis xx)))
              (2 * cf.γ, 2 * cf.η) 0 ∧
            (let c : ℝ := (fderiv ℝ (raw_b.drift chart_b m_b) 0 (axis 1)).2 /
               (fderiv ℝ (raw_b.drift chart_b m_b) 0 (axis 1)).1
             chart_n.test = chart_b.test ∧
             chart_n.fast = chart_b.fast ∧
             (∀ ms : ℝ × Plane, chart_n.slow ms =
               ((chart_b.slow ms).1, (chart_b.slow ms).2 - c * (chart_b.slow ms).1)) ∧
             (∀ arg : ℝ × Sect, chart_n.embed arg =
               chart_b.embed (arg.1, (arg.2.1, (arg.2.2.1, arg.2.2.2 + c * arg.2.2.1)))) ∧
             raw_n.coord = raw_b.coord ∧
             raw_n.fromCoord = raw_b.fromCoord ∧
             (∀ arg : ℝ × Plane, raw_n.slowInverse arg =
               raw_b.slowInverse (arg.1, (arg.2.1, arg.2.2 + c * arg.2.1))) ∧
             raw_n.disp = raw_b.disp ∧
             raw_n.integral = raw_b.integral ∧
             (∀ᶠ args in 𝓝 (0 : Sect),
               m_n args = m_b (args.1, (args.2.1 + c * m_n args, args.2.2))) ∧
             (ObservedAllReturns cyc chart_b raw_b → ObservedAllReturns cyc chart_n raw_n)) ∧
            (cf.simple → SimpleII cyc chart_n raw_n m_n cf))) := by
  constructor
  · obtain ⟨raw₀, hc, hf, hs, hi, hfd, hall⟩ := ToralFSN.Cycle.exists_canonFastData (toIntCycle cyc)
    exact ⟨ofIntRaw raw₀, hc, hf, hs, hi, ofIntFastData hfd, hall⟩
  · intro chart₀ raw₀ hfold
    have hfold_int := toIntCanonicalFold hfold
    obtain ⟨cb, rb, mb, hfd_b, hi_b, ht_b, hc_b, hfc_b, hd_b, hbi_b, hm_b, hr_b, hbd_b, hsh_b, hall_b⟩ :=
      ToralFSN.normalized_of_fold hfold_int
    refine ⟨ofIntChart cb, ofIntRaw rb, mb, ofIntFastData hfd_b, hi_b, ht_b, hc_b, hfc_b,
      hd_b, hbi_b, hm_b, hr_b, hbd_b, hsh_b, hall_b, fun hUx => ?_⟩
    have hfold_b : ToralFSN.CanonicalFold (toIntCycle cyc) cb rb :=
      ⟨hfd_b, hi_b,
        by rw [hd_b]; exact hfold_int.disp0,
        by change fderiv ℝ rb.disp 0 (0, 1) = 0; rw [hd_b]; exact hfold_int.dr0,
        by change fderiv ℝ (fun a => fderiv ℝ rb.disp a (0, 1)) 0 (0, 1) ≠ 0
           rw [hd_b]; exact hfold_int.drr0,
        by rw [hd_b]; exact hfold_int.transSlow,
        by rw [hbi_b]; exact hfold_int.balanced⟩
    obtain ⟨cn, rn, mn, cf, hfd_n, hfn, hbal_n, hm_n, hr_n, hbd_n, hsh_n, hlin_n, hq_n, hshear⟩ :=
      ToralFSN.shear_normalized hfold_b hm_b hr_b hbd_b hsh_b hUx
    exact ⟨ofIntChart cn, ofIntRaw rn, mn, ofIntCoeff cf, ofIntFastData hfd_n, hfn, hbal_n,
      hm_n, hr_n, hbd_n, hsh_n, hlin_n, hq_n, hshear,
      fun hsimple => ⟨ofIntFastData hfd_n, hfn, hbal_n, hm_n, hr_n, hbd_n, hsh_n, hlin_n, hq_n, hsimple⟩⟩

theorem theorem_2_2 {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} (hyp : SimpleII cyc chart raw m cf) :
    ∃ (ret : LocalReturn cyc chart) (branch : Params → Sect),
      BranchConclusion cyc chart raw m cf ret branch ∧
      (cf.a < 0 → RealSignConclusion cyc ret branch) ∧
      (0 < cf.a → OscillatoryConclusion cyc chart cf ret branch) := by
  let hyp_int := toIntSimpleII hyp
  obtain ⟨t22⟩ := ToralFSN.theorem_2_2 hyp_int
  let ret := ofIntLocalReturn t22.ret
  let branch := t22.branch
  refine ⟨ret, branch, ?_, ?_, ?_⟩
  · -- BranchConclusion
    exact ⟨t22.divIntegral, t22.continuation.zero, t22.continuation.smooth,
      t22.continuation.nearby, t22.continuation.fixed, t22.continuation.periodic,
      t22.continuation.xError, t22.continuation.zError, t22.smoothS⟩
  · -- RealSignConclusion
    intro ha
    exact t22.realCase ha
  · -- OscillatoryConclusion
    intro ha
    obtain ⟨rate, crit, red, hc, hosc, ⟨lyap⟩, _⟩ := t22.oscillatoryCase ha
    let lam : Params → ℂ := ToralFSN.upper t22.ret.K branch rate
    let ℓ : ℝ → ℝ := fun eps =>
      ToralFSN.firstLyapunov (ToralFSN.step t22.ret.K (ToralFSN.curve crit eps))
        (branch (ToralFSN.curve crit eps)) (lam (ToralFSN.curve crit eps))
    refine ⟨rate, crit, lam, ℓ, hosc.smoothWeak, hosc.weak, hosc.distinguished,
      hosc.smoothCritical, hc.initial, hosc.unique, hosc.shift, hosc.orbitError,
      hosc.periodError, upper_split_near_crit red hc ha, hosc.pair, hosc.angle,
      hosc.third, ?_, hosc.speed, ?_, lyap.asymptotic, ?_⟩
    · filter_upwards [hosc.transverse] with eps htr
      exact ⟨_, htr.1, htr.2⟩
    · filter_upwards [eigData_at_critical lyap ha] with eps ⟨⟨ed⟩, huniq⟩
      exact ⟨⟨ofIntEigData ed⟩, fun ed' => huniq (toIntEigData ed')⟩
    · intro hL
      obtain ⟨wt⟩ := ToralFSN.SimpleII.wedgeTori lyap ha hL
      obtain ⟨lc⟩ := ToralFSN.SimpleII.localCount wt ha hL
      let ε₀ : ℝ := min lc.ε₁ (wt.wc.δ₀ ^ 2)
      let c₀ : ℝ := min lc.c₁ wt.wc.c₀
      have hε₀ : 0 < ε₀ := lt_min lc.hε₁ (sq_pos_of_pos wt.wc.hδ₀)
      have hc₀ : 0 < c₀ := lt_min lc.hc₁ wt.wc.hc₀
      have hε₀_lc : ε₀ ≤ lc.ε₁ := min_le_left _ _
      have hc₀_lc : c₀ ≤ lc.c₁ := min_le_left _ _
      have hε₀_wt : ε₀ ≤ wt.ε₀ := hε₀_lc.trans lc.hε₁_le
      have hc₀_wt : c₀ ≤ wt.c₀ := hc₀_lc.trans lc.hc₁_le
      have hw_lc : ∀ par : Params, InWedge crit cf ε₀ c₀ par →
          ToralFSN.InWedge crit (toIntCoeff cf) lc.ε₁ lc.c₁ par := fun par hw =>
        ⟨hw.1, hw.2.1.trans_le hε₀_lc, hw.2.2.1,
          hw.2.2.2.1.trans_le (mul_le_mul_of_nonneg_right hc₀_lc hw.1.le), hw.2.2.2.2⟩
      have hw_wt : ∀ par : Params, InWedge crit cf ε₀ c₀ par →
          ToralFSN.InWedge crit (toIntCoeff cf) wt.ε₀ wt.c₀ par := fun par hw =>
        ⟨hw.1, hw.2.1.trans_le hε₀_wt, hw.2.2.1,
          hw.2.2.2.1.trans_le (mul_le_mul_of_nonneg_right hc₀_wt hw.1.le), hw.2.2.2.2⟩
      let γ : Params → ℝ → Sect := fun par => wt.wc.γ (ToralFSN.unscalePar crit par)
      let Θ : Params → ℝ → ℝ := fun par => wt.wc.Θ (ToralFSN.unscalePar crit par)
      refine ⟨wt.region, wt.rad, ε₀, c₀, lc.r₀, wt.wc.C_sh,
        wt.torusParam, wt.torus, γ, Θ,
        wt.htube, wt.hrad, hε₀, hc₀, lc.hr₀, wt.wc.hC_sh, wt.torus_def, ?_, ?_, ?_, ?_⟩
      · intro par hw
        have hwl := hw_lc par hw
        have hww := hw_wt par hw
        have hpb := ToralFSN.unscalePar_bounds (δ_s := wt.wc.δ₀) (c_s := wt.wc.c₀)
          (show ToralFSN.InWedge crit (toIntCoeff cf) ε₀ c₀ par from hw)
          wt.wc.hδ₀.le (min_le_right _ _) (min_le_right _ _)
        let p := ToralFSN.unscalePar crit par
        have hsc : ToralFSN.scaledPar crit p.1 p.2 = par := ToralFSN.scaledPar_unscalePar hw.1
        have hemb := wt.torus_embedded par hww
        have hnh := wt.torus_nh par hww
        refine ⟨⟨hemb.contDiff, hemb.per₁, hemb.per₂, hemb.injMod, hemb.immersion⟩,
          wt.torus_invariant par hww,
          wt.torus_in_tube par hww,
          wt.wc.γ_contDiff p hpb.1 hpb.2.1 hpb.2.2.1 hpb.2.2.2.1 hpb.2.2.2.2,
          fun θ => ⟨wt.wc.γ_per p hpb.1 hpb.2.1 hpb.2.2.1 hpb.2.2.2.1 hpb.2.2.2.2 θ,
            by
              have hinv := wt.wc.γ_inv p hpb.1 hpb.2.1 hpb.2.2.1 hpb.2.2.2.1 hpb.2.2.2.2 θ
              rw [hsc] at hinv
              exact hinv⟩,
          wt.torus_section par hww,
          wt.torus_shrink par hww,
          hnh,
          lc.torus_in_box par hwl,
          fun T hT_emb hT_inv hT_sub hT_box => ?_⟩
        obtain ⟨F, hF, hFr⟩ := hT_emb
        exact lc.unique_in_wedge par hwl T
          ⟨F, ⟨hF.contDiff, hF.per₁, hF.per₂, hF.injMod, hF.immersion⟩, hFr⟩
          hT_inv hT_sub hT_box
      · intro ε η hε hεlt hη
        obtain ⟨μ, hww, hμlt, hper⟩ := wt.torus_periodic_near ε (min η (c₀ * ε))
          hε (hεlt.trans_le hε₀_wt) (lt_min hη (mul_pos hc₀ hε))
        exact ⟨μ, ⟨hε, hεlt, hww.2.2.1, hμlt.trans_le (min_le_right _ _), hww.2.2.2.2⟩,
          hμlt.trans_le (min_le_left _ _), hper⟩
      · intro ε η hε hεlt hη
        obtain ⟨μ, hww, hμlt, hdense⟩ := wt.torus_dense_near ε (min η (c₀ * ε))
          hε (hεlt.trans_le hε₀_wt) (lt_min hη (mul_pos hc₀ hε))
        exact ⟨μ, ⟨hε, hεlt, hww.2.2.1, hμlt.trans_le (min_le_right _ _), hww.2.2.2.2⟩,
          hμlt.trans_le (min_le_left _ _), hdense⟩
      · intro par hεp hεl hμl hnw T hT_emb hT_inv hT_sub hT_box
        obtain ⟨F, hF, hFr⟩ := hT_emb
        exact lc.none_outside_wedge par hεp (hεl.trans_le hε₀_lc)
          (hμl.trans_le (mul_le_mul_of_nonneg_right hc₀_lc hεp.le)) hnw T
          ⟨F, ⟨hF.contDiff, hF.per₁, hF.per₂, hF.injMod, hF.immersion⟩, hFr⟩
          hT_inv hT_sub hT_box

/-- Connects `ToralFSN.CycleSimpleII` / `ToralFSN.theorem_2_2_from_cycle` directly to
the Palomar statement `ToralFSN.Palomar.theorem_2_2`. -/
theorem theorem_2_2_from_cycle_bridge {sys : System} {cyc : Cycle sys}
    (h : ToralFSN.CycleSimpleII (toIntCycle cyc)) :
    ∃ (chart : Chart) (raw : Raw) (m : Sect → ℝ) (cf : Coeff),
      SimpleII cyc chart raw m cf ∧
      ∃ (ret : LocalReturn cyc chart) (branch : Params → Sect),
        BranchConclusion cyc chart raw m cf ret branch ∧
        (cf.a < 0 → RealSignConclusion cyc ret branch) ∧
        (0 < cf.a → OscillatoryConclusion cyc chart cf ret branch) := by
  obtain ⟨ch, r, m, hyp, _⟩ := ToralFSN.theorem_2_2_from_cycle h
  have hyp_p : SimpleII cyc (ofIntChart ch) (ofIntRaw r) m (ofIntCoeff h.coeff) :=
    ⟨ofIntFastData hyp.data, hyp.fold, hyp.balanced, hyp.smooth, hyp.rim,
      hyp.bend, hyp.onSheet, hyp.linear, hyp.quadratic, hyp.simple⟩
  exact ⟨ofIntChart ch, ofIntRaw r, m, ofIntCoeff h.coeff, hyp_p, theorem_2_2 hyp_p⟩

end ToralFSN.Palomar
