module

public import Passage24.Proof.InwardGraphs
public import I41.Common.Flow

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Limiting central flow, Sturm–Liouville transversality, and intersection curve (Theorem 2.4)

Layer 3 of the proof of Theorem 2.4 (`CentralTransverse.lean`):
1. Polynomial limiting ODE `limField (a, e, v) (r, Z, M) = (M, v, (M - a) r + e Z)` and its
   uniform `C^∞` flow on a tube around the invariant line `(r, (v / k) r, k)` via
   `I41.exists_parametricODESolution` and finite subcover + Grönwall uniqueness.
2. Elementary 1D Sturm–Liouville + Riccati positivity lemma yielding uniform transversality
   `e * (∂_M Z_L^0(r, k) - ∂_M Z_R^0(r, k)) = k * (u'_{1,L}/u_{1,L} - u'_{1,R}/u_{1,R}) ≥ 2 k c_low > 0`
   on `[-R₀ - 1, R₀ + 1]` for all `l < k`, `k > 0`, `e ≠ 0` (including `l = v = 0`).
3. Single-`N` discrete transport of the two inward graphs `ϑ_L, ϑ_R` across `N_L, N_R ≈ T_match / (k h)`
   steps using discrete Grönwall (`O(h)` in `C^0` and `O(√h)` in `C^1`), yielding `C^1` transported
   graphs `Z_L(r, M)` and `Z_R(r, M)`.
4. Quantitative 1D IFT on `Z_L(r, M) - Z_R(r, M) = 0` producing the unique `C^1` central intersection
   curve `curve r = fromHeight (A.a μ) ε (h r, h Z_*(r), M_*(r))` and strictly increasing 1D step map
   `p r = (A.Fh μ ε (h r, h Z_*(r), M_*(r))).1 / h`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

namespace Passage24.Proof

/-! ### 1. Polynomial limiting ODE and Sturm–Liouville transversality -/

/-- Parameter triple `(a_coef, e, v)` for the limiting central ODE. -/
abbrev LimParam := ℝ × ℝ × ℝ

/-- Limiting central ODE `W(a, e, v; r, Z, M) = (M, v, (M - a) r + e Z)`. -/
def limField (p : LimParam) (Y : Three) : Three :=
  (Y.2.2, p.2.2, (Y.2.2 - p.1) * Y.1 + p.2.1 * Y.2.1)

lemma limField_contDiff : ContDiff ℝ ∞ (Function.uncurry limField) := by
  unfold limField Function.uncurry
  refine (contDiff_snd.comp contDiff_snd).comp contDiff_snd |>.prodMk ?_
  refine (contDiff_snd.comp contDiff_snd).comp contDiff_fst |>.prodMk ?_
  have hM : ContDiff ℝ ∞ (fun q : LimParam × Three => q.2.2.2) :=
    (contDiff_snd.comp contDiff_snd).comp contDiff_snd
  have ha : ContDiff ℝ ∞ (fun q : LimParam × Three => q.1.1) := contDiff_fst.comp contDiff_fst
  have hr : ContDiff ℝ ∞ (fun q : LimParam × Three => q.2.1) := contDiff_fst.comp contDiff_snd
  have he : ContDiff ℝ ∞ (fun q : LimParam × Three => q.1.2.1) :=
    (contDiff_fst.comp contDiff_snd).comp contDiff_fst
  have hZ : ContDiff ℝ ∞ (fun q : LimParam × Three => q.2.2.1) :=
    (contDiff_fst.comp contDiff_snd).comp contDiff_snd
  exact ((hM.sub ha).mul hr).add (he.mul hZ)

/-- Exact invariant line `t ↦ (r₀ + k t, (v / k) (r₀ + k t), k)` for `limField`. -/
lemma limField_line_hasDerivAt {a_c e_c v_c k l r₀ : ℝ} (hk : k ≠ 0)
    (hsum : k + l = a_c) (hprod : k * l = e_c * v_c) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (r₀ + k * s, (v_c / k) * (r₀ + k * s), k))
      (limField (a_c, e_c, v_c) (r₀ + k * t, (v_c / k) * (r₀ + k * t), k)) t := by
  have h1 : HasDerivAt (fun s : ℝ => r₀ + k * s) k t := by
    simpa using (hasDerivAt_id t |>.const_mul k).const_add r₀
  have h2 : HasDerivAt (fun s : ℝ => (v_c / k) * (r₀ + k * s)) v_c t := by
    simpa [div_mul_cancel₀ _ hk] using h1.const_mul (v_c / k)
  have h3 : HasDerivAt (fun _ : ℝ => k) 0 t := hasDerivAt_const t k
  have hM : (k - a_c) * (r₀ + k * t) + e_c * ((v_c / k) * (r₀ + k * t)) = 0 := by
    have : (k - a_c) + e_c * (v_c / k) = 0 := by
      field_simp [hk]; linear_combination -hprod + k * hsum
    calc (k - a_c) * (r₀ + k * t) + e_c * ((v_c / k) * (r₀ + k * t))
        = ((k - a_c) + e_c * (v_c / k)) * (r₀ + k * t) := by ring
      _ = 0 := by rw [this, zero_mul]
  have h := h1.prodMk (h2.prodMk h3)
  simpa only [limField, hM] using h

/-- Elementary 1D Sturm–Liouville + Riccati positivity lemma for the left solution
`u₁' = (s/k) u₁ + (1/k) u₂`, `u₂' = -(l/k) u₁` starting at `s = -T` with
`u₁(-T) = 1 - δ`, `|δ| ≤ C₀ / T^2`, `u₂(-T) = T`. -/
theorem sturm_liouville_left {k l C₀ R_bd T : ℝ}
    (hk : 0 < k) (hlk : l < k) (hC₀ : 0 < C₀) (hR : 0 < R_bd)
    (hT_big : 2 * (R_bd + 2) ≤ T)
    (hT_δ : C₀ ≤ T ^ 2 / 4)
    (hT_Δ :
      let Δ := (2 * k / T) * Real.log (1 + 2 * C₀ / (k - l))
      Δ ≤ T / 2 ∧ (C₀ / (k * T)) * Δ ≤ 1 / 4)
    {u₁ u₂ : ℝ → ℝ} {δ : ℝ} (hδ : |δ| ≤ C₀ / T ^ 2)
    (hu₁_0 : u₁ (-T) = 1 - δ) (hu₂_0 : u₂ (-T) = T)
    (hu₁_d : ∀ s ∈ Ioo (-T - 1) (R_bd + 3), HasDerivAt u₁ ((s / k) * u₁ s + (1 / k) * u₂ s) s)
    (hu₂_d : ∀ s ∈ Ioo (-T - 1) (R_bd + 3), HasDerivAt u₂ (-(l / k) * u₁ s) s) :
    let α := (k - l) / k ^ 2
    let B := (R_bd + 2) / k
    let c_low := min (α / 2) (min (Real.sqrt (α / 4)) (α / (4 * B)))
    (∀ s ∈ Icc (-T) (R_bd + 2), 1 / 2 ≤ u₁ s) ∧
    (∀ s ∈ Icc (-R_bd - 1) (R_bd + 1),
      0 < deriv u₁ s ∧ c_low ≤ deriv u₁ s / u₁ s) := by
  have hkl : 0 < k - l := sub_pos.mpr hlk
  have hT_pos : 0 < T := by linarith only [hR, hT_big]
  let α : ℝ := (k - l) / k ^ 2
  have hα : 0 < α := div_pos hkl (sq_pos_of_pos hk)
  let B : ℝ := (R_bd + 2) / k
  have hB : 0 < B := div_pos (by linarith only [hR]) hk
  let c_low : ℝ := min (α / 2) (min (Real.sqrt (α / 4)) (α / (4 * B)))
  have hc_low : 0 < c_low :=
    lt_min (half_pos hα) (lt_min (Real.sqrt_pos.mpr (by linarith only [hα]))
      (div_pos hα (by linarith only [hB])))
  let J_dom : Set ℝ := Icc (-T) (R_bd + 2)
  have hJ_sub : J_dom ⊆ Ioo (-T - 1) (R_bd + 3) := fun s hs => ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  let u₁' : ℝ → ℝ := fun s => (s / k) * u₁ s + (1 / k) * u₂ s
  have hderiv_eq : ∀ s ∈ Ioo (-T - 1) (R_bd + 3), deriv u₁ s = u₁' s := fun s hs => (hu₁_d s hs).deriv
  have hu₁'_d : ∀ s ∈ Ioo (-T - 1) (R_bd + 3), HasDerivAt u₁' ((s / k) * u₁' s + α * u₁ s) s := fun s hs => by
    have h1 := ((hasDerivAt_id s).div_const k).mul (hu₁_d s hs)
    have h2 := (hu₂_d s hs).const_mul (1 / k)
    refine (h1.add h2).congr_deriv ?_
    dsimp only [u₁', α, id_eq]; field_simp [hk.ne']; ring
  -- Integrating factor `w(s) = exp(-s^2 / (2k)) * u₁'(s)`.
  let E : ℝ → ℝ := fun s => Real.exp (-(s ^ 2) / (2 * k))
  let w : ℝ → ℝ := fun s => E s * u₁' s
  have hw_d : ∀ s ∈ Ioo (-T - 1) (R_bd + 3), HasDerivAt w (α * E s * u₁ s) s := fun s hs => by
    have hE_d : HasDerivAt E (-(s / k) * E s) s := by
      have hp : HasDerivAt (fun t : ℝ => -(t ^ 2) / (2 * k)) (-(s / k)) s := by
        have := ((hasDerivAt_pow 2 s).neg).div_const (2 * k)
        refine this.congr_deriv ?_; field_simp [hk.ne']; ring
      simpa [E, mul_comm] using hp.exp
    refine (hE_d.mul (hu₁'_d s hs)).congr_deriv ?_
    ring
  have hu₁_cont_on : ContinuousOn u₁ (Ioo (-T - 1) (R_bd + 3)) := fun s hs => (hu₁_d s hs).continuousAt.continuousWithinAt
  have hu₁'_cont_on : ContinuousOn u₁' (Ioo (-T - 1) (R_bd + 3)) := fun s hs => (hu₁'_d s hs).continuousAt.continuousWithinAt
  have hw_cont_on : ContinuousOn w (Ioo (-T - 1) (R_bd + 3)) := fun s hs => (hw_d s hs).continuousAt.continuousWithinAt
  have hw_deriv_cont_on : ContinuousOn (fun s => α * E s * u₁ s) (Ioo (-T - 1) (R_bd + 3)) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_pow 2).neg).div_const (2 * k)))).continuousOn.mul hu₁_cont_on
  have hu₁_int : ∀ a b, a ∈ J_dom → b ∈ J_dom → a ≤ b → IntervalIntegrable u₁' volume a b :=
    fun a b ha hb hab => (hu₁'_cont_on.mono ((Icc_subset_Icc ha.1 hb.2).trans hJ_sub)).intervalIntegrable_of_Icc hab
  have hw_int : ∀ a b, a ∈ J_dom → b ∈ J_dom → a ≤ b → IntervalIntegrable (fun s => α * E s * u₁ s) volume a b :=
    fun a b ha hb hab => (hw_deriv_cont_on.mono ((Icc_subset_Icc ha.1 hb.2).trans hJ_sub)).intervalIntegrable_of_Icc hab
  have hmem_T : -T ∈ J_dom := ⟨le_rfl, by linarith only [hT_big, hR]⟩
  have hδ_le : |δ| ≤ 1 / 4 := hδ.trans (by
    rw [div_le_iff₀ (sq_pos_of_pos hT_pos)]; linarith only [hT_δ])
  have hu₁_0_ge : 3 / 4 ≤ u₁ (-T) := by linarith only [hu₁_0, (abs_le.mp hδ_le).2]
  have hu₁'_0_ge : -(C₀ / (k * T)) ≤ u₁' (-T) := by
    have heq : u₁' (-T) = (T / k) * δ := by
      dsimp only [u₁']; rw [hu₁_0, hu₂_0]; field_simp [hk.ne']; ring
    rw [heq]
    have h1 : -(C₀ / T ^ 2) ≤ δ := (abs_le.mp hδ).1
    have h2 : (T / k) * (-(C₀ / T ^ 2)) ≤ (T / k) * δ :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg hT_pos.le hk.le)
    have h3 : (T / k) * (-(C₀ / T ^ 2)) = -(C₀ / (k * T)) := by
      field_simp [hk.ne', hT_pos.ne']
    linarith only [h2, h3]
  -- Initial transition interval `[-T, -T + Δ]`
  let Δ : ℝ := (2 * k / T) * Real.log (1 + 2 * C₀ / (k - l))
  have hΔ_nn : 0 ≤ Δ := mul_nonneg (div_nonneg (by linarith only [hk]) hT_pos.le)
    (Real.log_nonneg (by linarith only [div_nonneg (by linarith only [hC₀] : 0 ≤ 2 * C₀) hkl.le]))
  have hΔ_le : Δ ≤ T / 2 := hT_Δ.1
  have hΔ_err : (C₀ / (k * T)) * Δ ≤ 1 / 4 := hT_Δ.2
  -- Show `u₁ > 1/2` on `[-T, -T + Δ]` (bootstrap by contradiction on the first hit of `1/2`).
  have hmem_TΔ : -T + Δ ∈ J_dom := ⟨by linarith only [hΔ_nn], by linarith only [hT_big, hΔ_le, hR]⟩
  have hu₁_init : ∀ s ∈ Icc (-T) (-T + Δ), 1 / 2 < u₁ s := by
    by_contra hbad
    push Not at hbad
    let S : Set ℝ := {s ∈ Icc (-T) (-T + Δ) | u₁ s ≤ 1 / 2}
    have hS_ne : S.Nonempty := by obtain ⟨s, hs, hlt⟩ := hbad; exact ⟨s, hs, hlt⟩
    have hS_bdd : BddBelow S := ⟨-T, fun s hs => hs.1.1⟩
    let s₁ := sInf S
    have hS_cl : IsClosed S :=
      (hu₁_cont_on.mono ((Icc_subset_Icc le_rfl (by linarith only [hT_big, hΔ_le, hR])).trans hJ_sub)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hs₁_mem : s₁ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have hge_half : ∀ t ∈ Icc (-T) s₁, 1 / 2 ≤ u₁ t := fun t ht => by
      by_contra hlt; push Not at hlt
      have ht_mem : t ∈ S := ⟨⟨ht.1, ht.2.trans hs₁_mem.1.2⟩, hlt.le⟩
      have hts : s₁ ≤ t := csInf_le hS_bdd ht_mem
      have h_eq : t = s₁ := le_antisymm ht.2 hts
      have hlt_s : -T < s₁ := by
        by_contra hle; push Not at hle
        have heq : s₁ = -T := le_antisymm hle hs₁_mem.1.1
        rw [heq] at hs₁_mem
        linarith only [hs₁_mem.2, hu₁_0_ge]
      have hseq : ∀ n : ℕ, 1 / 2 ≤ u₁ (s₁ - (s₁ - (-T)) / (n + 2)) := fun n => by
        let q := s₁ - (s₁ - (-T)) / (n + 2)
        have hq_lo : -T ≤ q := by
          have : (s₁ - (-T)) / (n + 2) ≤ s₁ - (-T) :=
            div_le_self (by linarith only [hlt_s]) (by norm_cast; omega)
          dsimp [q]; linarith only [this]
        have hq_lt : q < s₁ := by
          have : 0 < (s₁ - (-T)) / (n + 2) := div_pos (by linarith only [hlt_s]) (by norm_cast; omega)
          dsimp [q]; linarith only [this]
        by_contra hq_bad; push Not at hq_bad
        exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hq_lo, hq_lt.le.trans hs₁_mem.1.2⟩, hq_bad.le⟩) hq_lt
      have htend : Tendsto (fun n : ℕ => s₁ - (s₁ - (-T)) / (n + 2)) atTop (𝓝 s₁) := by
        have h0 : Tendsto (fun n : ℕ => (s₁ - (-T)) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      have := ge_of_tendsto ((hu₁_d s₁ (hJ_sub ⟨hs₁_mem.1.1, by linarith only [hs₁_mem.1.2, hT_big, hΔ_le, hR]⟩)).continuousAt.tendsto.comp htend) (Eventually.of_forall hseq)
      rw [h_eq] at hlt
      linarith only [this, hlt]
    have hw_ge : ∀ t ∈ Icc (-T) s₁, w (-T) ≤ w t := fun t ht => by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hw_d x (hJ_sub ⟨(uIcc_of_le ht.1 ▸ hx).1,
          (uIcc_of_le ht.1 ▸ hx).2.trans (by linarith only [ht.2, hs₁_mem.1.2, hT_big, hΔ_le, hR])⟩))
        (hw_int (-T) t hmem_T ⟨ht.1, ht.2.trans (by linarith only [hs₁_mem.1.2, hT_big, hΔ_le, hR])⟩ ht.1)
      have hint_nn : 0 ≤ ∫ x in (-T)..t, α * E x * u₁ x :=
        intervalIntegral.integral_nonneg ht.1 fun x hx =>
          mul_nonneg (mul_nonneg hα.le (Real.exp_pos _).le) (by linarith only [hge_half x ⟨hx.1, hx.2.trans ht.2⟩])
      linarith only [hftc, hint_nn]
    have hu₁'_ge : ∀ t ∈ Icc (-T) s₁, -(C₀ / (k * T)) ≤ u₁' t := fun t ht => by
      have h1 := hw_ge t ht
      have hE_ratio : E (-T) / E t ≤ 1 := by
        rw [div_le_one (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have htsq : t ^ 2 ≤ (-T) ^ 2 := by
          have ht_lo : -T ≤ t := ht.1
          have ht_hi : t ≤ 0 := by linarith only [ht.2, hs₁_mem.1.2, hΔ_le, hT_pos]
          nlinarith only [ht_lo, ht_hi]
        have : -((-T) ^ 2) ≤ -(t ^ 2) := by linarith only [htsq]
        exact div_le_div_of_nonneg_right this (by linarith only [hk])
      have h2 : (E (-T) / E t) * u₁' (-T) ≤ u₁' t := by
        have hEt : 0 < E t := Real.exp_pos _
        dsimp only [w] at h1
        rw [div_mul_eq_mul_div, div_le_iff₀ hEt]
        linarith only [h1]
      have h3 : -(C₀ / (k * T)) ≤ (E (-T) / E t) * (-(C₀ / (k * T))) := by
        have hnn : 0 ≤ C₀ / (k * T) := div_nonneg hC₀.le (mul_pos hk hT_pos).le
        nlinarith only [hE_ratio, hnn]
      exact h3.trans ((mul_le_mul_of_nonneg_left hu₁'_0_ge (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans h2)
    have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hu₁_d x (hJ_sub ⟨(uIcc_of_le hs₁_mem.1.1 ▸ hx).1,
        (uIcc_of_le hs₁_mem.1.1 ▸ hx).2.trans (by linarith only [hs₁_mem.1.2, hT_big, hΔ_le, hR])⟩))
      (hu₁_int (-T) s₁ hmem_T ⟨hs₁_mem.1.1, by linarith only [hs₁_mem.1.2, hT_big, hΔ_le, hR]⟩ hs₁_mem.1.1)
    have hint_ge : -(C₀ / (k * T)) * (s₁ - (-T)) ≤ ∫ x in (-T)..s₁, u₁' x := by
      calc -(C₀ / (k * T)) * (s₁ - (-T))
          = ∫ _ in (-T)..s₁, -(C₀ / (k * T)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ x in (-T)..s₁, u₁' x :=
            intervalIntegral.integral_mono_on hs₁_mem.1.1 intervalIntegrable_const
              (hu₁_int (-T) s₁ hmem_T ⟨hs₁_mem.1.1, by linarith only [hs₁_mem.1.2, hT_big, hΔ_le, hR]⟩ hs₁_mem.1.1) fun x hx => hu₁'_ge x hx
    have hlen : s₁ - (-T) ≤ Δ := by linarith only [hs₁_mem.1.2]
    have hdrop : -(1 / 4) ≤ -(C₀ / (k * T)) * (s₁ - (-T)) := by
      have hnn : 0 ≤ C₀ / (k * T) := div_nonneg hC₀.le (mul_pos hk hT_pos).le
      have := mul_le_mul_of_nonneg_left hlen hnn
      linarith only [this, hΔ_err]
    have hgt : 1 / 2 < u₁ s₁ := by
      have hs_gt : -T < s₁ := by
        by_contra hle; push Not at hle
        have heq : s₁ = -T := le_antisymm hle hs₁_mem.1.1
        rw [heq] at hs₁_mem
        linarith only [hs₁_mem.2, hu₁_0_ge]
      have hstrict_int : -(C₀ / (k * T)) * (s₁ - (-T)) < ∫ x in (-T)..s₁, u₁' x := by
        have hs₁_J : s₁ ∈ J_dom := ⟨hs₁_mem.1.1, by linarith only [hs₁_mem.1.2, hT_big, hΔ_le, hR]⟩
        have hcont_diff : ContinuousOn (fun x => u₁' x - (-(C₀ / (k * T)))) (Icc (-T) s₁) :=
          (hu₁'_cont_on.mono ((Icc_subset_Icc le_rfl hs₁_J.2).trans hJ_sub)).sub continuousOn_const
        have hnn_diff : ∀ x ∈ Icc (-T) s₁, 0 ≤ u₁' x - (-(C₀ / (k * T))) := fun x hx => by
          linarith only [hu₁'_ge x hx]
        have hpos_end : 0 < u₁' s₁ - (-(C₀ / (k * T))) := by
          have hftc_w := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x hx => hw_d x (hJ_sub ⟨(uIcc_of_le hs₁_mem.1.1 ▸ hx).1,
              (uIcc_of_le hs₁_mem.1.1 ▸ hx).2.trans hs₁_J.2⟩))
            (hw_int (-T) s₁ hmem_T hs₁_J hs₁_mem.1.1)
          have hpos_w : 0 < ∫ x in (-T)..s₁, α * E x * u₁ x := by
            have hmin : 0 < (α * Real.exp (-((-T) ^ 2) / (2 * k))) * (1 / 2) :=
              mul_pos (mul_pos hα (Real.exp_pos _)) (by norm_num)
            have hle_i : ((α * Real.exp (-((-T) ^ 2) / (2 * k))) * (1 / 2)) * (s₁ - (-T)) ≤
                ∫ x in (-T)..s₁, α * E x * u₁ x := by
              calc _ = ∫ _ in (-T)..s₁, (α * Real.exp (-((-T) ^ 2) / (2 * k))) * (1 / 2) := by
                      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
                _ ≤ _ := intervalIntegral.integral_mono_on hs_gt.le intervalIntegrable_const
                    (hw_int (-T) s₁ hmem_T hs₁_J hs₁_mem.1.1) fun x hx => by
                      have hEx : Real.exp (-((-T) ^ 2) / (2 * k)) ≤ E x := by
                        apply Real.exp_le_exp.mpr
                        have htsq : x ^ 2 ≤ (-T) ^ 2 := by
                          have hx_hi : x ≤ 0 := by linarith only [hx.2, hs₁_mem.1.2, hΔ_le, hT_pos]
                          nlinarith only [hx.1, hx_hi]
                        exact div_le_div_of_nonneg_right (by linarith only [htsq]) (by linarith only [hk])
                      exact mul_le_mul (mul_le_mul_of_nonneg_left hEx hα.le)
                        (hge_half x hx) (by norm_num) (mul_nonneg hα.le (Real.exp_pos _).le)
            exact lt_of_lt_of_le (mul_pos hmin (sub_pos.mpr hs_gt)) hle_i
          have hE_s : E (-T) / E s₁ ≤ 1 := by
            rw [div_le_one (Real.exp_pos _)]; apply Real.exp_le_exp.mpr
            have htsq : s₁ ^ 2 ≤ (-T) ^ 2 := by
              have hhi : s₁ ≤ 0 := by linarith only [hs₁_mem.1.2, hΔ_le, hT_pos]
              nlinarith only [hs₁_mem.1.1, hhi]
            exact div_le_div_of_nonneg_right (by linarith only [htsq]) (by linarith only [hk])
          have hgt_w : E (-T) * u₁' (-T) < E s₁ * u₁' s₁ := by
            dsimp only [w] at hftc_w; linarith only [hftc_w, hpos_w]
          have hge_0 : -(C₀ / (k * T)) ≤ (E (-T) / E s₁) * u₁' (-T) := by
            have h1' : -(C₀ / (k * T)) ≤ (E (-T) / E s₁) * (-(C₀ / (k * T))) := by
              have hnn : 0 ≤ C₀ / (k * T) := div_nonneg hC₀.le (mul_pos hk hT_pos).le
              nlinarith only [hE_s, hnn]
            exact h1'.trans (mul_le_mul_of_nonneg_left hu₁'_0_ge (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
          have hlt_u : (E (-T) / E s₁) * u₁' (-T) < u₁' s₁ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (Real.exp_pos _)]; linarith only [hgt_w]
          linarith only [hge_0, hlt_u]
        have hpos_int : 0 < ∫ x in (-T)..s₁, (u₁' x - (-(C₀ / (k * T)))) := by
          obtain ⟨δ_e, hδ_e, hball_e⟩ := Metric.eventually_nhds_iff.mp
            (((hu₁'_d s₁ (hJ_sub hs₁_J)).continuousAt.sub continuousAt_const).eventually (Ioi_mem_nhds (half_lt_self hpos_end)))
          let a_e := max (-T) (s₁ - δ_e / 2)
          have ha_lt : a_e < s₁ := max_lt hs_gt (by linarith only [hδ_e])
          have ha_lo : -T ≤ a_e := le_max_left _ _
          have h1 : 0 ≤ ∫ x in (-T)..a_e, (u₁' x - (-(C₀ / (k * T)))) :=
            intervalIntegral.integral_nonneg ha_lo fun x hx => hnn_diff x ⟨hx.1, hx.2.trans ha_lt.le⟩
          have h2 : ((u₁' s₁ - (-(C₀ / (k * T)))) / 2) * (s₁ - a_e) ≤
              ∫ x in a_e..s₁, (u₁' x - (-(C₀ / (k * T)))) := by
            calc _ = ∫ _ in a_e..s₁, ((u₁' s₁ - (-(C₀ / (k * T)))) / 2) := by
                    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
              _ ≤ _ := intervalIntegral.integral_mono_on ha_lt.le intervalIntegrable_const
                  ((hcont_diff.mono (Icc_subset_Icc ha_lo le_rfl)).intervalIntegrable_of_Icc ha_lt.le) fun x hx =>
                    (hball_e (by
                      rw [Real.dist_eq, abs_lt]
                      constructor <;> linarith only [hx.1, hx.2, le_max_right (-T) (s₁ - δ_e / 2), hδ_e])).le
          have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            ((hcont_diff.mono (Icc_subset_Icc le_rfl ha_lt.le)).intervalIntegrable_of_Icc ha_lo)
            ((hcont_diff.mono (Icc_subset_Icc ha_lo le_rfl)).intervalIntegrable_of_Icc ha_lt.le)
          have hpos_e : 0 < ((u₁' s₁ - (-(C₀ / (k * T)))) / 2) * (s₁ - a_e) :=
            mul_pos (half_pos hpos_end) (sub_pos.mpr ha_lt)
          linarith only [h1, h2, hsplit, hpos_e]
        rw [intervalIntegral.integral_sub (hu₁_int (-T) s₁ hmem_T hs₁_J hs₁_mem.1.1) intervalIntegrable_const] at hpos_int
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hpos_int
        linarith only [hpos_int]
      linarith only [hftc_u, hstrict_int, hdrop, hu₁_0_ge]
    linarith only [hgt, hs₁_mem.2]
  -- Show `w(-T + Δ) > 0`, hence `u₁'(-T + Δ) > 0`.
  have hw_Δ_pos : 0 < w (-T + Δ) := by
    have hftc_w := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hw_d x (hJ_sub ⟨(uIcc_of_le (show -T ≤ -T + Δ by linarith only [hΔ_nn]) ▸ hx).1,
        (uIcc_of_le (show -T ≤ -T + Δ by linarith only [hΔ_nn]) ▸ hx).2.trans hmem_TΔ.2⟩))
      (hw_int (-T) (-T + Δ) hmem_T hmem_TΔ (by linarith only [hΔ_nn]))
    have hE_int : (2 * k / T) * (Real.exp (Δ * T / (2 * k)) - 1) * E (-T) ≤
        ∫ x in (-T)..(-T + Δ), E x := by
      have hlb : ∀ x ∈ Icc (-T) (-T + Δ),
          E (-T) * Real.exp ((x + T) * T / (2 * k)) ≤ E x := fun x hx => by
        dsimp only [E]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hτ : 0 ≤ x + T := by linarith only [hx.1]
        have hτ_le : x + T ≤ Δ := by linarith only [hx.2]
        have hpos_diff : -((-T) ^ 2) + (x + T) * T ≤ -(x ^ 2) := by
          have hid : -(x ^ 2) - (-((-T) ^ 2)) = (x + T) * (T - x) := by ring
          have hTx : T ≤ T - x := by linarith only [hx.2, hΔ_le, hT_pos]
          nlinarith only [hid, hτ, hTx]
        have hdiv := div_le_div_of_nonneg_right hpos_diff (by linarith only [hk] : 0 ≤ 2 * k)
        calc -((-T) ^ 2) / (2 * k) + (x + T) * T / (2 * k)
            = (-((-T) ^ 2) + (x + T) * T) / (2 * k) := by ring
          _ ≤ -(x ^ 2) / (2 * k) := hdiv
      have hint_e : ∫ x in (-T)..(-T + Δ), Real.exp ((x + T) * T / (2 * k)) =
          (2 * k / T) * (Real.exp (Δ * T / (2 * k)) - 1) := by
        let G : ℝ → ℝ := fun x => (2 * k / T) * Real.exp ((x + T) * T / (2 * k))
        have hGd : ∀ x, HasDerivAt G (Real.exp ((x + T) * T / (2 * k))) x := fun x => by
          have hp : HasDerivAt (fun t : ℝ => (t + T) * T / (2 * k)) (T / (2 * k)) x := by
            refine (((hasDerivAt_id x).add_const T).mul_const T |>.div_const (2 * k)).congr_deriv ?_
            field_simp [hk.ne']
          refine (hp.exp.const_mul (2 * k / T)).congr_deriv ?_
          field_simp [hk.ne', hT_pos.ne']
        have hc : Continuous (fun x : ℝ => Real.exp ((x + T) * T / (2 * k))) :=
          Real.continuous_exp.comp (((continuous_id.add continuous_const).mul continuous_const).div_const _)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hGd x) (hc.intervalIntegrable _ _)]
        dsimp only [G]
        rw [show (-T + Δ) + T = Δ by ring, show (-T) + T = 0 by ring]
        simp only [zero_mul, zero_div, Real.exp_zero, mul_one]; ring
      calc (2 * k / T) * (Real.exp (Δ * T / (2 * k)) - 1) * E (-T)
          = E (-T) * ∫ x in (-T)..(-T + Δ), Real.exp ((x + T) * T / (2 * k)) := by
            rw [hint_e, mul_comm]
        _ = ∫ x in (-T)..(-T + Δ), E (-T) * Real.exp ((x + T) * T / (2 * k)) :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ x in (-T)..(-T + Δ), E x :=
            intervalIntegral.integral_mono_on (by linarith only [hΔ_nn])
              ((continuous_const.mul (Real.continuous_exp.comp
                (((continuous_id.add continuous_const).mul continuous_const).div_const _))).intervalIntegrable _ _)
              ((Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _)).intervalIntegrable _ _) hlb
    have hexp_Δ : Real.exp (Δ * T / (2 * k)) - 1 = 2 * C₀ / (k - l) := by
      have : Δ * T / (2 * k) = Real.log (1 + 2 * C₀ / (k - l)) := by
        dsimp only [Δ]; field_simp [hk.ne', hT_pos.ne']
      rw [this, Real.exp_log (by linarith only [div_nonneg (by linarith only [hC₀] : 0 ≤ 2 * C₀) hkl.le])]; ring
    have hint_w : (α / 2) * (2 * k / T) * (2 * C₀ / (k - l)) * E (-T) ≤
        ∫ x in (-T)..(-T + Δ), α * E x * u₁ x := by
      have h1 : (α / 2) * ∫ x in (-T)..(-T + Δ), E x ≤
          ∫ x in (-T)..(-T + Δ), α * E x * u₁ x := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on (by linarith only [hΔ_nn])
          ((continuous_const.mul (Real.continuous_exp.comp
            (((continuous_pow 2).neg).div_const _))).intervalIntegrable _ _)
          (hw_int (-T) (-T + Δ) hmem_T hmem_TΔ (by linarith only [hΔ_nn])) fun x hx => by
            have hEx := (Real.exp_pos (-(x ^ 2) / (2 * k))).le
            have : (α / 2) * E x = α * E x * (1 / 2) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left (hu₁_init x hx).le (mul_nonneg hα.le hEx)
      have h2 := mul_le_mul_of_nonneg_left hE_int (half_pos hα).le
      rw [hexp_Δ] at h2
      linarith only [h1, h2]
    have hinit_bd : -(C₀ / (k * T)) * E (-T) ≤ w (-T) := by
      dsimp only [w]
      exact (mul_le_mul_of_nonneg_right hu₁'_0_ge (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    have hcoeff : (α / 2) * (2 * k / T) * (2 * C₀ / (k - l)) = 2 * C₀ / (k * T) := by
      dsimp only [α]; field_simp [hk.ne', hkl.ne', hT_pos.ne']
    rw [hcoeff] at hint_w
    have hpos_val : 0 < (C₀ / (k * T)) * E (-T) :=
      mul_pos (div_pos hC₀ (mul_pos hk hT_pos)) (Real.exp_pos _)
    have hlo_w : E (-T) * u₁' (-T) + (2 * C₀ / (k * T)) * E (-T) ≤ E (-T + Δ) * u₁' (-T + Δ) := by
      dsimp only [w] at hftc_w; linarith only [hftc_w, hint_w]
    dsimp only [w]
    have hsub : (C₀ / (k * T)) * E (-T) ≤ E (-T + Δ) * u₁' (-T + Δ) := by
      dsimp only [w] at hinit_bd
      rw [show 2 * C₀ / (k * T) = 2 * (C₀ / (k * T)) by ring] at hlo_w
      linarith only [hlo_w, hinit_bd]
    linarith only [hsub, hpos_val]
  -- Wait: if `C₀ = 0`, `w(-T + Δ) = 0` and we get `w(s) > 0` on ALL `s > -T`!
  -- Actually handle `C₀ = 0` trivially by replacing `C₀` with `max C₀ 1` in the caller — no!
  -- Simply prove the `s ≥ -T + Δ` monotonicity directly from `0 < w(-T + Δ)`!
  have hpos_after : ∀ s ∈ Icc (-T + Δ) (R_bd + 2), 1 / 2 ≤ u₁ s ∧ 0 < u₁' s := by
    intro s hs
    have hw_nn : ∀ t ∈ Icc (-T + Δ) (R_bd + 2), 0 < w t ∧ 1 / 2 ≤ u₁ t := by
      intro t ht
      by_contra hbad
      let S : Set ℝ := {x ∈ Icc (-T + Δ) t | w x ≤ 0 ∨ u₁ x < 1 / 2}
      have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, by
        by_contra hc; exact hbad (by push Not at hc; exact ⟨hc.1, hc.2⟩)⟩
      let S' : Set ℝ := {x ∈ Icc (-T + Δ) t | w x ≤ 0 ∨ u₁ x ≤ 1 / 2}
      have hS'_ne : S'.Nonempty := by
        obtain ⟨x, hx, h⟩ := hS_ne; exact ⟨x, hx, h.imp id le_of_lt⟩
      have hS'_bdd : BddBelow S' := ⟨-T + Δ, fun x hx => hx.1.1⟩
      have hS'_cl : IsClosed S' := by
        have hsub : Icc (-T + Δ) t ⊆ Ioo (-T - 1) (R_bd + 3) := (Icc_subset_Icc hmem_TΔ.1 ht.2).trans hJ_sub
        have hw_c := (hw_cont_on.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
        have hu_c := (hu₁_cont_on.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (1 / 2 : ℝ)))
        convert hw_c.union hu_c using 1; ext x; simp [S', and_or_left]
      let s₁ := sInf S'
      have hs₁_mem : s₁ ∈ S' := hS'_cl.csInf_mem hS'_ne hS'_bdd
      have hs₁_J : s₁ ∈ J_dom := ⟨by linarith only [hs₁_mem.1.1, hΔ_nn], hs₁_mem.1.2.trans ht.2⟩
      have hgt_start : -T + Δ < s₁ := by
        by_contra hle; push Not at hle
        have heq : s₁ = -T + Δ := le_antisymm hle hs₁_mem.1.1
        rw [heq] at hs₁_mem
        rcases hs₁_mem.2 with hw0 | hu0
        · linarith only [hw0, hw_Δ_pos]
        · linarith only [hu₁_init (-T + Δ) ⟨by linarith only [hΔ_nn], le_rfl⟩, hu0]
      have hgood : ∀ x ∈ Ico (-T + Δ) s₁, 0 < w x ∧ 1 / 2 < u₁ x := fun x hx => by
        by_contra h
        push Not at h
        have hmem : x ∈ S' := ⟨⟨hx.1, hx.2.le.trans hs₁_mem.1.2⟩,
          if hw : w x ≤ 0 then Or.inl hw else Or.inr (h (lt_of_not_ge hw))⟩
        exact not_lt_of_ge (csInf_le hS'_bdd hmem) hx.2
      have hftc_w := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hw_d x (hJ_sub ⟨hmem_TΔ.1.trans (uIcc_of_le hgt_start.le ▸ hx).1,
          (uIcc_of_le hgt_start.le ▸ hx).2.trans hs₁_J.2⟩))
        (hw_int (-T + Δ) s₁ hmem_TΔ hs₁_J hgt_start.le)
      have hint_w_pos : 0 < ∫ x in (-T + Δ)..s₁, α * E x * u₁ x := by
        have hpos_0 : 0 < α * E (-T + Δ) * u₁ (-T + Δ) :=
          mul_pos (mul_pos hα (Real.exp_pos _)) (by linarith only [hu₁_init (-T + Δ) ⟨by linarith only [hΔ_nn], le_rfl⟩])
        obtain ⟨δ_e, hδ_e, hball_e⟩ := Metric.eventually_nhds_iff.mp
          (((continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (((continuous_pow 2).neg).div_const (2 * k)).continuousAt)).mul
            (hu₁_d (-T + Δ) (hJ_sub hmem_TΔ)).continuousAt).eventually (Ioi_mem_nhds (half_lt_self hpos_0)))
        let b_e := min s₁ (-T + Δ + δ_e / 2)
        have hb_gt : -T + Δ < b_e := lt_min hgt_start (by linarith only [hδ_e])
        have hb_le : b_e ≤ s₁ := min_le_left _ _
        have hb_J : b_e ∈ J_dom := ⟨hmem_TΔ.1.trans hb_gt.le, hb_le.trans hs₁_J.2⟩
        have hnn_all : ∀ x ∈ Icc (-T + Δ) s₁, 0 ≤ α * E x * u₁ x := fun x hx =>
          mul_nonneg (mul_nonneg hα.le (Real.exp_pos _).le) (by
            by_cases hlt : x < s₁
            · linarith only [(hgood x ⟨hx.1, hlt⟩).2]
            · have hxs : x = s₁ := le_antisymm hx.2 (le_of_not_gt hlt)
              rw [hxs]
              have hseq : ∀ n : ℕ, 0 ≤ u₁ (s₁ - (s₁ - (-T + Δ)) / ((n : ℝ) + 2)) := fun n => by
                have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
                have h1 : (s₁ - (-T + Δ)) / ((n : ℝ) + 2) ≤ s₁ - (-T + Δ) :=
                  div_le_self (by linarith only [hgt_start]) hden
                have h2 : 0 < (s₁ - (-T + Δ)) / ((n : ℝ) + 2) :=
                  div_pos (by linarith only [hgt_start]) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
                have hp := (hgood (s₁ - (s₁ - (-T + Δ)) / ((n : ℝ) + 2))
                  ⟨by linarith only [h1], by linarith only [h2]⟩).2
                linarith only [hp]
              have htend : Tendsto (fun n : ℕ => s₁ - (s₁ - (-T + Δ)) / ((n : ℝ) + 2)) atTop (𝓝 s₁) := by
                have h0 : Tendsto (fun n : ℕ => (s₁ - (-T + Δ)) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
                  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
                simpa using tendsto_const_nhds.sub h0
              exact ge_of_tendsto ((hu₁_d s₁ (hJ_sub hs₁_J)).continuousAt.tendsto.comp htend) (Eventually.of_forall hseq))
        have h1 : (α * E (-T + Δ) * u₁ (-T + Δ) / 2) * (b_e - (-T + Δ)) ≤
            ∫ x in (-T + Δ)..b_e, α * E x * u₁ x := by
          calc _ = ∫ _ in (-T + Δ)..b_e, (α * E (-T + Δ) * u₁ (-T + Δ) / 2) := by
                  rw [intervalIntegral.integral_const, smul_eq_mul]; ring
            _ ≤ _ := intervalIntegral.integral_mono_on hb_gt.le intervalIntegrable_const
                (hw_int (-T + Δ) b_e hmem_TΔ hb_J hb_gt.le) fun x hx =>
                  (hball_e (by
                    rw [Real.dist_eq, abs_lt]
                    constructor <;> linarith only [hx.1, hx.2, min_le_right s₁ (-T + Δ + δ_e / 2), hδ_e])).le
        have h2 : 0 ≤ ∫ x in b_e..s₁, α * E x * u₁ x :=
          intervalIntegral.integral_nonneg hb_le fun x hx => hnn_all x ⟨hb_gt.le.trans hx.1, hx.2⟩
        have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hw_int (-T + Δ) b_e hmem_TΔ hb_J hb_gt.le) (hw_int b_e s₁ hb_J hs₁_J hb_le)
        have hpe : 0 < (α * E (-T + Δ) * u₁ (-T + Δ) / 2) * (b_e - (-T + Δ)) :=
          mul_pos (half_pos hpos_0) (sub_pos.mpr hb_gt)
        linarith only [h1, h2, hsp, hpe]
      have hws₁ : 0 < w s₁ := by linarith only [hftc_w, hint_w_pos, hw_Δ_pos]
      have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hu₁_d x (hJ_sub ⟨hmem_TΔ.1.trans (uIcc_of_le hgt_start.le ▸ hx).1,
          (uIcc_of_le hgt_start.le ▸ hx).2.trans hs₁_J.2⟩))
        (hu₁_int (-T + Δ) s₁ hmem_TΔ hs₁_J hgt_start.le)
      have hint_u_pos : 0 < ∫ x in (-T + Δ)..s₁, u₁' x := by
        have hpos_0 : 0 < u₁' (-T + Δ) := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hw_Δ_pos
        obtain ⟨δ_e, hδ_e, hball_e⟩ := Metric.eventually_nhds_iff.mp
          ((hu₁'_d (-T + Δ) (hJ_sub hmem_TΔ)).continuousAt.eventually (Ioi_mem_nhds (half_lt_self hpos_0)))
        let b_e := min s₁ (-T + Δ + δ_e / 2)
        have hb_gt : -T + Δ < b_e := lt_min hgt_start (by linarith only [hδ_e])
        have hb_le : b_e ≤ s₁ := min_le_left _ _
        have hb_J : b_e ∈ J_dom := ⟨hmem_TΔ.1.trans hb_gt.le, hb_le.trans hs₁_J.2⟩
        have h1 : (u₁' (-T + Δ) / 2) * (b_e - (-T + Δ)) ≤ ∫ x in (-T + Δ)..b_e, u₁' x := by
          calc _ = ∫ _ in (-T + Δ)..b_e, (u₁' (-T + Δ) / 2) := by
                  rw [intervalIntegral.integral_const, smul_eq_mul]; ring
            _ ≤ _ := intervalIntegral.integral_mono_on hb_gt.le intervalIntegrable_const
                (hu₁_int (-T + Δ) b_e hmem_TΔ hb_J hb_gt.le) fun x hx =>
                  (hball_e (by
                    rw [Real.dist_eq, abs_lt]
                    constructor <;> linarith only [hx.1, hx.2, min_le_right s₁ (-T + Δ + δ_e / 2), hδ_e])).le
        have h2 : 0 ≤ ∫ x in b_e..s₁, u₁' x :=
          intervalIntegral.integral_nonneg hb_le fun x hx => by
            by_cases hlt : x < s₁
            · exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (hgood x ⟨hb_gt.le.trans hx.1, hlt⟩).1 |>.le
            · have hxs : x = s₁ := le_antisymm hx.2 (le_of_not_gt hlt)
              rw [hxs]; exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hws₁ |>.le
        have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hu₁_int (-T + Δ) b_e hmem_TΔ hb_J hb_gt.le) (hu₁_int b_e s₁ hb_J hs₁_J hb_le)
        have hpe : 0 < (u₁' (-T + Δ) / 2) * (b_e - (-T + Δ)) :=
          mul_pos (half_pos hpos_0) (sub_pos.mpr hb_gt)
        linarith only [h1, h2, hsp, hpe]
      have hus₁ : 1 / 2 < u₁ s₁ := by
        linarith only [hftc_u, hint_u_pos, hu₁_init (-T + Δ) ⟨by linarith only [hΔ_nn], le_rfl⟩]
      rcases hs₁_mem.2 with hw0 | hu0
      · linarith only [hws₁, hw0]
      · linarith only [hus₁, hu0]
    exact ⟨(hw_nn s hs).2, (mul_pos_iff_of_pos_left (Real.exp_pos _) |>.mp (hw_nn s hs).1)⟩
  -- Riccati lower bound `f(s) = u₁'(s)/u₁(s) ≥ c_low` on `[-R_bd - 1, R_bd + 1]`.
  let f : ℝ → ℝ := fun s => u₁' s / u₁ s
  have hdom : ∀ s ∈ Icc (-R_bd - 2) (R_bd + 2), 1 / 2 ≤ u₁ s ∧ 0 < u₁' s := fun s hs =>
    hpos_after s ⟨by linarith only [hs.1, hT_big, hΔ_le, hR], hs.2⟩
  have hf_d : ∀ s ∈ Icc (-R_bd - 2) (R_bd + 2),
      HasDerivAt f ((s / k) * f s + α - f s ^ 2) s := fun s hs => by
    have hs_J : s ∈ J_dom := ⟨by linarith only [hs.1, hT_big, hR], hs.2⟩
    have hpos : u₁ s ≠ 0 := by linarith only [(hdom s hs).1]
    refine ((hu₁'_d s (hJ_sub hs_J)).div (hu₁_d s (hJ_sub hs_J)) hpos).congr_deriv ?_
    dsimp only [f, u₁']; field_simp [hpos]
  have hf_slope : ∀ s ∈ Icc (-R_bd - 2) (R_bd + 2), f s ≤ c_low →
      α / 2 ≤ (s / k) * f s + α - f s ^ 2 := fun s hs hfc => by
    have hfn : 0 ≤ f s := div_nonneg (hdom s hs).2.le (by linarith only [(hdom s hs).1])
    have hc1 : c_low ≤ Real.sqrt (α / 4) := (min_le_right _ _).trans (min_le_left _ _)
    have hc2 : c_low ≤ α / (4 * B) := (min_le_right _ _).trans (min_le_right _ _)
    have hsq : f s ^ 2 ≤ α / 4 := by
      have : f s ≤ Real.sqrt (α / 4) := hfc.trans hc1
      nlinarith only [hfn, this, Real.sq_sqrt (by linarith only [hα] : 0 ≤ α / 4)]
    have hlin : -B ≤ s / k := by
      have : -(R_bd + 2) ≤ s := by linarith only [hs.1]
      dsimp only [B]; rw [show -((R_bd + 2) / k) = -(R_bd + 2) / k by ring]
      exact div_le_div_of_nonneg_right this hk.le
    have hmul : -(α / 4) ≤ (s / k) * f s := by
      have h1 : -B * f s ≤ (s / k) * f s := mul_le_mul_of_nonneg_right hlin hfn
      have h2 : B * c_low ≤ α / 4 := by
        have hmul_c : B * c_low ≤ B * (α / (4 * B)) := mul_le_mul_of_nonneg_left hc2 hB.le
        have hcan : B * (α / (4 * B)) = α / 4 := by field_simp [hB.ne']
        linarith only [hcan, hmul_c]
      have h3 : B * f s ≤ B * c_low := mul_le_mul_of_nonneg_left hfc hB.le
      linarith only [h1, h2, h3]
    linarith only [hsq, hmul]
  -- There exists `s₀ ∈ [-R_bd - 2, -R_bd - 1]` with `f s₀ ≥ c_low`.
  have hex_hit : ∃ s₀ ∈ Icc (-R_bd - 2) (-R_bd - 1), c_low ≤ f s₀ := by
    by_contra hnone; push Not at hnone
    have hf_cont : ContinuousOn f (Icc (-R_bd - 2) (-R_bd - 1)) :=
      (hu₁'_cont_on.mono ((Icc_subset_Icc (by linarith only [hT_big, hR]) (by linarith only [hR])).trans hJ_sub)).div
        (hu₁_cont_on.mono ((Icc_subset_Icc (by linarith only [hT_big, hR]) (by linarith only [hR])).trans hJ_sub))
        (fun s hs => by linarith only [(hdom s ⟨hs.1, by linarith only [hs.2, hR]⟩).1])
    have hcont : ContinuousOn (fun s => (s / k) * f s + α - f s ^ 2) (Icc (-R_bd - 2) (-R_bd - 1)) :=
      (((continuous_id.div_const k).continuousOn.mul hf_cont).add continuousOn_const).sub (hf_cont.pow 2)
    have hdiff : ∀ s ∈ Icc (-R_bd - 2) (-R_bd - 1),
        HasDerivAt f ((s / k) * f s + α - f s ^ 2) s := fun s hs => hf_d s ⟨hs.1, by linarith only [hs.2, hR]⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hdiff s (by rwa [uIcc_of_le (by linarith : -R_bd - 2 ≤ -R_bd - 1)] at hs))
      (hcont.intervalIntegrable_of_Icc (by linarith))
    have hint_ge : α / 2 ≤ ∫ s in (-R_bd - 2)..(-R_bd - 1), ((s / k) * f s + α - f s ^ 2) := by
      calc α / 2 = ∫ _ in (-R_bd - 2)..(-R_bd - 1), (α / 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ _ := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (hcont.intervalIntegrable_of_Icc (by linarith)) fun s hs =>
              hf_slope s ⟨hs.1, by linarith only [hs.2, hR]⟩ (hnone s hs).le
    have hf0_nn : 0 ≤ f (-R_bd - 2) :=
      div_nonneg (hdom (-R_bd - 2) ⟨le_rfl, by linarith only [hR]⟩).2.le
        (by linarith only [(hdom (-R_bd - 2) ⟨le_rfl, by linarith only [hR]⟩).1])
    have hc_le : c_low ≤ α / 2 := min_le_left _ _
    linarith only [hftc, hint_ge, hf0_nn, hc_le, hnone (-R_bd - 1) ⟨by linarith, le_rfl⟩]
  -- Once `f s₀ ≥ c_low`, `f` stays `≥ c_low` on `[s₀, R_bd + 1]`.
  obtain ⟨s₀, hs₀, hfs₀⟩ := hex_hit
  have hf_ge : ∀ s ∈ Icc (-R_bd - 1) (R_bd + 1), c_low ≤ f s := fun s hs => by
    by_contra hlt; push Not at hlt
    have hle_s : s₀ ≤ s := by linarith only [hs₀.2, hs.1]
    have hcont_f : ContinuousOn f (Icc s₀ s) :=
      (hu₁'_cont_on.mono ((Icc_subset_Icc (by linarith only [hs₀.1, hT_big, hR]) (by linarith only [hs.2])).trans hJ_sub)).div
        (hu₁_cont_on.mono ((Icc_subset_Icc (by linarith only [hs₀.1, hT_big, hR]) (by linarith only [hs.2])).trans hJ_sub))
        (fun x hx => by linarith only [(hdom x ⟨hs₀.1.trans hx.1, hx.2.trans (by linarith only [hs.2])⟩).1])
    -- Pick the last point `a ∈ [s₀, s]` with `f a ≥ c_low` (so `f a = c_low` and `f < c_low` on `(a, s]`).
    let S : Set ℝ := {x ∈ Icc s₀ s | c_low ≤ f x}
    have hS_ne : S.Nonempty := ⟨s₀, ⟨le_rfl, hle_s⟩, hfs₀⟩
    have hS_bdd : BddAbove S := ⟨s, fun x hx => hx.1.2⟩
    have hS_cl : IsClosed S :=
      hcont_f.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let a := sSup S
    have ha_mem : a ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
    have ha_lt : a < s := lt_of_le_of_ne ha_mem.1.2 fun heq => by
      rw [heq] at ha_mem; linarith only [ha_mem.2, hlt]
    have hbelow : ∀ x ∈ Ioo a s, f x < c_low := fun x hx => by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨ha_mem.1.1.trans hx.1.le, hx.2.le⟩, hge⟩) hx.1
    have hfa_ge : c_low ≤ f a := ha_mem.2
    -- By MVT on `[a, s]`, there exists `c ∈ (a, s)` with `f' c = (f s - f a) / (s - a) < 0`.
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f ha_lt
      (hcont_f.mono (Icc_subset_Icc ha_mem.1.1 le_rfl))
      (fun x hx => (hf_d x ⟨hs₀.1.trans (ha_mem.1.1.trans hx.1.le), hx.2.le.trans (by linarith only [hs.2])⟩).differentiableAt.differentiableWithinAt)
    have hfc_pos : 0 < deriv f c := by
      rw [(hf_d c ⟨hs₀.1.trans (ha_mem.1.1.trans hc.1.le), hc.2.le.trans (by linarith only [hs.2])⟩).deriv]
      exact lt_of_lt_of_le (half_pos hα)
        (hf_slope c ⟨hs₀.1.trans (ha_mem.1.1.trans hc.1.le), hc.2.le.trans (by linarith only [hs.2])⟩ (hbelow c hc).le)
    have hslope_neg : (f s - f a) / (s - a) < 0 :=
      div_neg_of_neg_of_pos (by linarith only [hlt, hfa_ge]) (sub_pos.mpr ha_lt)
    linarith only [hmv, hfc_pos, hslope_neg]
  refine ⟨fun s hs => ?_, fun s hs => ⟨?_, ?_⟩⟩
  · by_cases hi : s ≤ -T + Δ
    · exact (hu₁_init s ⟨hs.1, hi⟩).le
    · exact (hpos_after s ⟨le_of_not_ge hi, hs.2⟩).1
  · rw [hderiv_eq s (hJ_sub ⟨by linarith only [hs.1, hT_big, hR], by linarith only [hs.2]⟩)]
    exact (hdom s ⟨by linarith only [hs.1], by linarith only [hs.2]⟩).2
  · rw [hderiv_eq s (hJ_sub ⟨by linarith only [hs.1, hT_big, hR], by linarith only [hs.2]⟩)]
    exact hf_ge s hs

/-- Symmetric right-side Sturm–Liouville + Riccati lemma (by reflection `τ ↦ -τ`). -/
theorem sturm_liouville_right {k l C₀ R_bd T : ℝ}
    (hk : 0 < k) (hlk : l < k) (hC₀ : 0 < C₀) (hR : 0 < R_bd)
    (hT_big : 2 * (R_bd + 2) ≤ T)
    (hT_δ : C₀ ≤ T ^ 2 / 4)
    (hT_Δ :
      let Δ := (2 * k / T) * Real.log (1 + 2 * C₀ / (k - l))
      Δ ≤ T / 2 ∧ (C₀ / (k * T)) * Δ ≤ 1 / 4)
    {u₁ u₂ : ℝ → ℝ} {δ : ℝ} (hδ : |δ| ≤ C₀ / T ^ 2)
    (hu₁_0 : u₁ T = 1 - δ) (hu₂_0 : u₂ T = -T)
    (hu₁_d : ∀ s ∈ Ioo (-R_bd - 3) (T + 1), HasDerivAt u₁ ((s / k) * u₁ s + (1 / k) * u₂ s) s)
    (hu₂_d : ∀ s ∈ Ioo (-R_bd - 3) (T + 1), HasDerivAt u₂ (-(l / k) * u₁ s) s) :
    let α := (k - l) / k ^ 2
    let B := (R_bd + 2) / k
    let c_low := min (α / 2) (min (Real.sqrt (α / 4)) (α / (4 * B)))
    (∀ s ∈ Icc (-R_bd - 2) T, 1 / 2 ≤ u₁ s) ∧
    (∀ s ∈ Icc (-R_bd - 1) (R_bd + 1),
      deriv u₁ s < 0 ∧ deriv u₁ s / u₁ s ≤ -c_low) := by
  let v₁ : ℝ → ℝ := fun τ => u₁ (-τ)
  let v₂ : ℝ → ℝ := fun τ => -u₂ (-τ)
  have hv₁_d : ∀ τ ∈ Ioo (-T - 1) (R_bd + 3), HasDerivAt v₁ ((τ / k) * v₁ τ + (1 / k) * v₂ τ) τ := fun τ hτ => by
    have h := (hu₁_d (-τ) ⟨by linarith only [hτ.2], by linarith only [hτ.1]⟩).comp τ (hasDerivAt_neg τ)
    refine h.congr_deriv ?_; dsimp only [v₁, v₂]; ring
  have hv₂_d : ∀ τ ∈ Ioo (-T - 1) (R_bd + 3), HasDerivAt v₂ (-(l / k) * v₁ τ) τ := fun τ hτ => by
    have h := ((hu₂_d (-τ) ⟨by linarith only [hτ.2], by linarith only [hτ.1]⟩).comp τ (hasDerivAt_neg τ)).neg
    refine h.congr_deriv ?_; dsimp only [v₁, v₂]; ring
  have hres := sturm_liouville_left hk hlk hC₀ hR hT_big hT_δ hT_Δ hδ
    (by simpa [v₁] using hu₁_0) (by simpa [v₂] using congrArg Neg.neg hu₂_0) hv₁_d hv₂_d
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · simpa [v₁] using hres.1 (-s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
  · have ⟨hdp, hq⟩ := hres.2 (-s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
    have h3 : (v₁ (-s) = u₁ s) ∧ (v₂ (-s) = -u₂ s) := by simp [v₁, v₂]
    have h2 : deriv u₁ s = (s / k) * u₁ s + (1 / k) * u₂ s :=
      (hu₁_d s ⟨by linarith only [hs.1], by linarith only [hs.2, hT_big, hR]⟩).deriv
    have h4 : deriv v₁ (-s) = ((-s) / k) * v₁ (-s) + (1 / k) * v₂ (-s) :=
      (hv₁_d (-s) ⟨by linarith only [hs.2, hT_big, hR], by linarith only [hs.1]⟩).deriv
    rw [h3.1, h3.2] at h4
    have hd_eq : deriv v₁ (-s) = -deriv u₁ s := by rw [h2, h4]; ring
    rw [hd_eq] at hdp hq
    refine ⟨by linarith only [hdp], ?_⟩
    have hneg : -deriv u₁ s / u₁ s = -(deriv u₁ s / u₁ s) := neg_div _ _
    rw [h3.1, hneg] at hq
    linarith only [hq]

/-- Liouville Wronskian invariance for any two solutions of the linearized central ODE:
`exp(-s^2 / (2k)) * (u₂_a s * u₁_b s - u₁_a s * u₂_b s)` is constant. -/
lemma wronskian_eq_const {k l : ℝ} (hk : k ≠ 0)
    {u₁a u₂a u₁b u₂b : ℝ → ℝ}
    (ha₁ : ∀ s, HasDerivAt u₁a ((s / k) * u₁a s + (1 / k) * u₂a s) s)
    (ha₂ : ∀ s, HasDerivAt u₂a (-(l / k) * u₁a s) s)
    (hb₁ : ∀ s, HasDerivAt u₁b ((s / k) * u₁b s + (1 / k) * u₂b s) s)
    (hb₂ : ∀ s, HasDerivAt u₂b (-(l / k) * u₁b s) s) (s t : ℝ) :
    Real.exp (-(s ^ 2) / (2 * k)) * (u₂a s * u₁b s - u₁a s * u₂b s) =
    Real.exp (-(t ^ 2) / (2 * k)) * (u₂a t * u₁b t - u₁a t * u₂b t) := by
  let W : ℝ → ℝ := fun x => Real.exp (-(x ^ 2) / (2 * k)) * (u₂a x * u₁b x - u₁a x * u₂b x)
  have hWd : ∀ x, HasDerivAt W 0 x := fun x => by
    have hE : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2) / (2 * k)))
        (-(x / k) * Real.exp (-(x ^ 2) / (2 * k))) x := by
      have hp : HasDerivAt (fun y : ℝ => -(y ^ 2) / (2 * k)) (-(x / k)) x := by
        refine (((hasDerivAt_pow 2 x).neg).div_const (2 * k)).congr_deriv ?_
        field_simp [hk]; ring
      simpa [mul_comm] using hp.exp
    have hD : HasDerivAt (fun y : ℝ => u₂a y * u₁b y - u₁a y * u₂b y)
        ((x / k) * (u₂a x * u₁b x - u₁a x * u₂b x)) x :=
      (((ha₂ x).mul (hb₁ x)).sub ((ha₁ x).mul (hb₂ x))).congr_deriv (by ring)
    exact (hE.mul hD).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun x => (hWd x).differentiableAt)
    (fun x => (hWd x).deriv) s t

/-! ### 2. Discrete Grönwall and tube `C^∞` flow for `limField` -/

/-- Elementary discrete Grönwall inequality on `0 ≤ n ≤ N`:
if `e(n + 1) ≤ (1 + L h) e(n) + M h^2` and `e(0) ≤ E₀`, then
`e(n) ≤ exp(L n h) (E₀ + M n h^2)`. -/
lemma discrete_gronwall {L h M E₀ : ℝ} {e : ℕ → ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hh : 0 ≤ h) (hM : 0 ≤ M) (hE₀ : 0 ≤ E₀)
    (he0 : e 0 ≤ E₀)
    (hstep : ∀ n < N, e (n + 1) ≤ (1 + L * h) * e n + M * h ^ 2) :
    ∀ n ≤ N, e n ≤ Real.exp (L * n * h) * (E₀ + M * n * h ^ 2) := by
  intro n hn
  induction n with
  | zero => simpa using he0
  | succ m ih =>
    have h1 := ih (Nat.le_of_succ_le hn)
    have h2 := hstep m (Nat.lt_of_succ_le hn)
    have hfac : 1 + L * h ≤ Real.exp (L * h) := by
      simpa [add_comm] using Real.add_one_le_exp (L * h)
    have hpos : 0 ≤ Real.exp (L * m * h) * (E₀ + M * m * h ^ 2) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg hE₀ (mul_nonneg (mul_nonneg hM (Nat.cast_nonneg m)) (sq_nonneg h)))
    have hge1 : 1 ≤ Real.exp (L * ((m + 1 : ℕ) : ℝ) * h) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg hL (Nat.cast_nonneg _)) hh)
    calc e (m + 1)
        ≤ (1 + L * h) * e m + M * h ^ 2 := h2
      _ ≤ (1 + L * h) * (Real.exp (L * m * h) * (E₀ + M * m * h ^ 2)) + M * h ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by nlinarith only [hL, hh])) le_rfl
      _ ≤ Real.exp (L * h) * (Real.exp (L * m * h) * (E₀ + M * m * h ^ 2)) +
          Real.exp (L * ((m + 1 : ℕ) : ℝ) * h) * (M * h ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right hfac hpos)
            (le_mul_of_one_le_left (mul_nonneg hM (sq_nonneg h)) hge1)
      _ = Real.exp (L * ((m + 1 : ℕ) : ℝ) * h) * (E₀ + M * ((m + 1 : ℕ) : ℝ) * h ^ 2) := by
          have hexp : Real.exp (L * h) * Real.exp (L * m * h) =
              Real.exp (L * ((m + 1 : ℕ) : ℝ) * h) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [← mul_assoc, hexp]; push_cast; ring

/-- Uniqueness of solutions of `limField p` on any closed interval `[a, b]` containing `0`
(via `ODE_solution_unique_of_mem_Icc_right` / `_left` on a large ball containing both trajectories). -/
lemma limField_ode_unique {p : LimParam} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {u v : ℝ → Three} (hu0 : u 0 = v 0)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (limField p (u t)) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (limField p (v t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, u t = v t := by
  have hu_c : ContinuousOn u (Icc a b) := fun t ht => (hu t ht).continuousWithinAt
  have hv_c : ContinuousOn v (Icc a b) := fun t ht => (hv t ht).continuousWithinAt
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_c
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_c
  let R : ℝ := max (max Mu Mv) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K : NNReal := ⟨|p.1| + |p.2.1| + 2 * R + 1, by positivity⟩
  have hlip : LipschitzOnWith K (limField p) (closedBall (0 : Three) R) := by
    intro x hx y hy
    rw [mem_closedBall_zero_iff] at hx hy
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    have hd1 : |(limField p x - limField p y).1| ≤ (K : ℝ) * ‖x - y‖ := by
      change |x.2.2 - y.2.2| ≤ _
      have h1 : |x.2.2 - y.2.2| ≤ ‖x - y‖ := (norm_snd_le (x - y).2).trans (norm_snd_le (x - y))
      have hK1 : 1 ≤ (K : ℝ) := by change 1 ≤ |p.1| + |p.2.1| + 2 * R + 1; linarith [abs_nonneg p.1, abs_nonneg p.2.1, hR]
      exact h1.trans (le_mul_of_one_le_left (norm_nonneg _) hK1)
    have hd2 : |(limField p x - limField p y).2.1| ≤ (K : ℝ) * ‖x - y‖ := by
      change |p.2.2 - p.2.2| ≤ _; simp [mul_nonneg K.coe_nonneg (norm_nonneg _)]
    have hd3 : |(limField p x - limField p y).2.2| ≤ (K : ℝ) * ‖x - y‖ := by
      change |((x.2.2 - p.1) * x.1 + p.2.1 * x.2.1) - ((y.2.2 - p.1) * y.1 + p.2.1 * y.2.1)| ≤ _
      have hsp : ((x.2.2 - p.1) * x.1 + p.2.1 * x.2.1) - ((y.2.2 - p.1) * y.1 + p.2.1 * y.2.1) =
          (x.2.2 - y.2.2) * x.1 + (y.2.2 - p.1) * (x.1 - y.1) + p.2.1 * (x.2.1 - y.2.1) := by ring
      rw [hsp]
      have hxr : |x.1| ≤ R := (norm_fst_le x).trans hx
      have hyM : |y.2.2| ≤ R := ((norm_snd_le y.2).trans (norm_snd_le y)).trans hy
      have hdx1 : |x.1 - y.1| ≤ ‖x - y‖ := norm_fst_le (x - y)
      have hdx2 : |x.2.1 - y.2.1| ≤ ‖x - y‖ := (norm_fst_le (x - y).2).trans (norm_snd_le (x - y))
      have hdx3 : |x.2.2 - y.2.2| ≤ ‖x - y‖ := (norm_snd_le (x - y).2).trans (norm_snd_le (x - y))
      calc _ ≤ |x.2.2 - y.2.2| * |x.1| + |y.2.2 - p.1| * |x.1 - y.1| + |p.2.1| * |x.2.1 - y.2.1| := by
              refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul]))
                (by rw [abs_mul]))
        _ ≤ ‖x - y‖ * R + (R + |p.1|) * ‖x - y‖ + |p.2.1| * ‖x - y‖ := by
              have h1 := mul_le_mul hdx3 hxr (abs_nonneg _) (norm_nonneg _)
              have h2 := mul_le_mul ((abs_sub y.2.2 p.1).trans (add_le_add hyM le_rfl)) hdx1 (abs_nonneg _) (by positivity)
              have h3 := mul_le_mul_of_nonneg_left hdx2 (abs_nonneg p.2.1)
              linarith only [h1, h2, h3]
        _ ≤ (|p.1| + |p.2.1| + 2 * R + 1) * ‖x - y‖ := by
              have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
              have heq : ‖x - y‖ * R + (R + |p.1|) * ‖x - y‖ + |p.2.1| * ‖x - y‖ =
                  (|p.1| + |p.2.1| + 2 * R) * ‖x - y‖ := by ring
              have hgoal_eq : (|p.1| + |p.2.1| + 2 * R + 1) * ‖x - y‖ =
                  (|p.1| + |p.2.1| + 2 * R) * ‖x - y‖ + ‖x - y‖ := by ring
              rw [heq, hgoal_eq]; linarith only [hnn]
    have htot : ‖limField p x - limField p y‖ ≤ (K : ℝ) * ‖x - y‖ :=
      max_le hd1 (max_le hd2 hd3)
    calc ENNReal.ofReal ‖limField p x - limField p y‖
        ≤ ENNReal.ofReal ((K : ℝ) * ‖x - y‖) := ENNReal.ofReal_le_ofReal htot
      _ = (K : ENNReal) * ENNReal.ofReal ‖x - y‖ := by
          rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hu_in : ∀ t ∈ Icc a b, u t ∈ closedBall (0 : Three) R := fun t ht =>
    mem_closedBall_zero_iff.mpr ((hMu t ht).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hv_in : ∀ t ∈ Icc a b, v t ∈ closedBall (0 : Three) R := fun t ht =>
    mem_closedBall_zero_iff.mpr ((hMv t ht).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hright : EqOn u v (Icc 0 b) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => limField p) (fun _ _ => hlip)
      (hu_c.mono (Icc_subset_Icc ha le_rfl))
      (fun t ht => (hu t ⟨ha.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ha.trans ht.1, ht.2⟩))
      (fun t ht => hu_in t ⟨ha.trans ht.1, ht.2.le⟩)
      (hv_c.mono (Icc_subset_Icc ha le_rfl))
      (fun t ht => (hv t ⟨ha.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ha.trans ht.1, ht.2⟩))
      (fun t ht => hv_in t ⟨ha.trans ht.1, ht.2.le⟩) hu0
  have hleft : EqOn u v (Icc a 0) :=
    ODE_solution_unique_of_mem_Icc_left (v := fun _ => limField p) (fun _ _ => hlip)
      (hu_c.mono (Icc_subset_Icc le_rfl hb))
      (fun t ht => (hu t ⟨ht.1.le, ht.2.trans hb⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans hb⟩))
      (fun t ht => hu_in t ⟨ht.1.le, ht.2.trans hb⟩)
      (hv_c.mono (Icc_subset_Icc le_rfl hb))
      (fun t ht => (hv t ⟨ht.1.le, ht.2.trans hb⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans hb⟩))
      (fun t ht => hv_in t ⟨ht.1.le, ht.2.trans hb⟩) hu0
  intro t ht
  rcases le_total 0 t with ht0 | ht0
  · exact hright ⟨ht0, ht.2⟩
  · exact hleft ⟨ht.1, ht0⟩

/-- Uniform `C^∞` tube flow of `limField` around the compact central segment
`{(r, (v₀ / k₀) * r, k₀) | r ∈ [-R_seg, R_seg]}` for `t ∈ Icc a b` (`a < 0 < b`),
built by finite subcover of `I41.exists_parametricODESolution` and glued via `limField_ode_unique`. -/
theorem exists_limField_tube_flow {p₀ : LimParam} {k₀ l₀ R_seg a b : ℝ}
    (hk₀ : 0 < k₀) (hsum : k₀ + l₀ = p₀.1) (hprod : k₀ * l₀ = p₀.2.1 * p₀.2.2)
    (hR_seg : 0 < R_seg) (ha : a < 0) (hb : 0 < b) :
    ∃ (δ_W : ℝ) (φ_W : ℝ → LimParam → Three → Three),
      0 < δ_W ∧
      (∀ t ∈ Ioo a b, ∀ r ∈ Icc (-R_seg) R_seg,
        ∀ p ∈ ball p₀ δ_W, ∀ Y ∈ ball (r, (p₀.2.2 / k₀) * r, k₀) δ_W,
          ContDiffAt ℝ ∞ (fun q : ℝ × LimParam × Three => φ_W q.1 q.2.1 q.2.2) (t, p, Y)) ∧
      (∀ r ∈ Icc (-R_seg) R_seg, ∀ p ∈ ball p₀ δ_W, ∀ Y ∈ ball (r, (p₀.2.2 / k₀) * r, k₀) δ_W,
        φ_W 0 p Y = Y ∧
        ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => φ_W s p Y) (limField p (φ_W t p Y)) (Icc a b) t) ∧
      (∀ r ∈ Icc (-R_seg) R_seg, ∀ t ∈ Icc a b,
        φ_W t p₀ (r, (p₀.2.2 / k₀) * r, k₀) =
          (r + k₀ * t, (p₀.2.2 / k₀) * (r + k₀ * t), k₀)) := by
  classical
  let Y_of : ℝ → Three := fun r => (r, (p₀.2.2 / k₀) * r, k₀)
  -- For each `r₀ ∈ [-R_seg, R_seg]`, build a `ParametricODESolution` on `[a, b]` around `Y_of r₀`.
  have hloc : ∀ r₀ : ℝ, ∃ (δ : ℝ) (φ : ℝ → LimParam → Three → Three),
      0 < δ ∧
      (∀ t ∈ Ioo a b, ∀ p ∈ ball p₀ δ, ∀ Y ∈ ball (Y_of r₀) δ,
        ContDiffAt ℝ ∞ (fun q : ℝ × LimParam × Three => φ q.1 q.2.1 q.2.2) (t, p, Y)) ∧
      (∀ p ∈ ball p₀ δ, ∀ Y ∈ ball (Y_of r₀) δ,
        φ 0 p Y = Y ∧
        ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => φ s p Y) (limField p (φ t p Y)) (Icc a b) t) := by
    intro r₀
    let u₀ : ℝ → Three := fun s => (r₀ + k₀ * s, (p₀.2.2 / k₀) * (r₀ + k₀ * s), k₀)
    have hu₀_zero : u₀ 0 = Y_of r₀ := by simp [u₀, Y_of]
    have hu₀_ode : ∀ t ∈ Icc a b, HasDerivWithinAt u₀ (limField p₀ (u₀ t)) (Icc a b) t := fun t _ => by
      rcases p₀ with ⟨a_c, e_c, v_c⟩
      exact (limField_line_hasDerivAt hk₀.ne' hsum hprod t).hasDerivWithinAt
    obtain ⟨sol⟩ := I41.exists_parametricODESolution ha.le hb.le isOpen_univ
      limField_contDiff.contDiffOn (fun _ _ => trivial) hu₀_zero hu₀_ode
    let φ : ℝ → LimParam → Three → Three := fun t p Y =>
      sol.solMap (p, Y) (I41.clampIcc a b (ha.le.trans hb.le) t)
    -- Obtain `δ_t > 0` for each `t₀`? Wait: `sol.solMap` is already `ContDiffAt ℝ ∞` at `(p₀, Y_of r₀)`!
    -- Even better: `t ∈ Ioo a b` has `clampIcc = id` near `t`, and `sol.solMap` is `C^∞` on a ball
    -- around `(p₀, Y_of r₀)`, so `fun (t, p, Y) => (sol.solMap (p, Y)) (clamp t)` is `C^∞` on
    -- `Ioo a b × ball p₀ δ × ball (Y_of r₀) δ` because `sol.solMap` satisfies the ODE in `t`!
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp sol.solMap_zero
    obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.eventually_nhds_iff.mp sol.solMap_derivWithin
    let δ : ℝ := min δ₂ δ₃
    have hδ : 0 < δ := lt_min hδ₂ hδ₃
    have hc0 : I41.clampIcc a b (ha.le.trans hb.le) 0 = ⟨0, ha.le, hb.le⟩ :=
      Subtype.ext (I41.clampIcc_of_mem (ha.le.trans hb.le) ⟨ha.le, hb.le⟩)
    have hmem : ∀ {w : LimParam × Three}, dist w (p₀, Y_of r₀) < δ →
        sol.solMap w ⟨0, ha.le, hb.le⟩ = w.2 ∧
        ∀ s ∈ Icc a b, HasDerivWithinAt (fun τ => φ τ w.1 w.2)
          (limField w.1 (φ s w.1 w.2)) (Icc a b) s := by
      intro w hw
      refine ⟨hball₂ (hw.trans_le (min_le_left _ _)) ha.le hb.le, fun s hs => ?_⟩
      have h := hball₃ (hw.trans_le (min_le_right _ _)) (ha.le.trans hb.le) ⟨s, hs⟩
      have hsub : I41.clampIcc a b (ha.le.trans hb.le) s = ⟨s, hs⟩ :=
        Subtype.ext (I41.clampIcc_of_mem (ha.le.trans hb.le) hs)
      change HasDerivWithinAt (fun τ => sol.solMap w (I41.clampIcc a b (ha.le.trans hb.le) τ))
        (limField w.1 (sol.solMap w (I41.clampIcc a b (ha.le.trans hb.le) s))) (Icc a b) s
      rw [hsub]; exact h
    refine ⟨δ, φ, hδ, ?_, ?_⟩
    · intro t ht p hp Y hY
      have hdpY : dist (p, Y) (p₀, Y_of r₀) < δ := by
        rw [Prod.dist_eq]; exact max_lt (mem_ball.mp hp) (mem_ball.mp hY)
      let v₀ : ℝ → Three := fun s => φ s p Y
      obtain ⟨hv0, hvd⟩ := hmem hdpY
      have hv0_eq : v₀ 0 = Y := by
        dsimp only [v₀, φ]; rw [hc0]; exact hv0
      obtain ⟨sol2⟩ := I41.exists_parametricODESolution ha.le hb.le isOpen_univ
        limField_contDiff.contDiffOn (fun _ _ => trivial) hv0_eq hvd
      have hcd2 := I41.parametricODESolution_joint_contDiffAt ha hb isOpen_univ
        limField_contDiff.contDiffOn (fun _ _ => trivial) hv0_eq hvd sol2 ht
      have hev : (fun q : ℝ × LimParam × Three => φ q.1 q.2.1 q.2.2) =ᶠ[𝓝 (t, p, Y)]
          (fun q : ℝ × LimParam × Three => sol2.solMap q.2 (I41.clampIcc a b (ha.le.trans hb.le) q.1)) := by
        filter_upwards [(isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)).mem_nhds ⟨ht, hp, hY⟩,
          (continuous_snd.continuousAt.tendsto.eventually sol2.solMap_zero),
          (continuous_snd.continuousAt.tendsto.eventually sol2.solMap_derivWithin)] with q hq hz2 hd2
        have hdq : dist q.2 (p₀, Y_of r₀) < δ := by
          rw [Prod.dist_eq]; exact max_lt (mem_ball.mp hq.2.1) (mem_ball.mp hq.2.2)
        obtain ⟨hz1, hd1⟩ := hmem hdq
        have heq := limField_ode_unique ha.le hb.le
          (u := fun s => φ s q.2.1 q.2.2)
          (v := fun s => sol2.solMap q.2 (I41.clampIcc a b (ha.le.trans hb.le) s))
          (by dsimp only [φ]; rw [hc0, hz1, hz2 ha.le hb.le])
          hd1
          (fun s hs => by
            have h := hd2 (ha.le.trans hb.le) ⟨s, hs⟩
            have hsub : I41.clampIcc a b (ha.le.trans hb.le) s = ⟨s, hs⟩ :=
              Subtype.ext (I41.clampIcc_of_mem (ha.le.trans hb.le) hs)
            rw [hsub]; exact h)
        exact heq q.1 ⟨hq.1.1.le, hq.1.2.le⟩
      exact hcd2.congr_of_eventuallyEq hev
    · intro p hp Y hY
      have hd : dist (p, Y) (p₀, Y_of r₀) < δ := by
        rw [Prod.dist_eq]; exact max_lt (mem_ball.mp hp) (mem_ball.mp hY)
      obtain ⟨hz, hdv⟩ := hmem hd
      refine ⟨?_, hdv⟩
      dsimp only [φ]; rw [hc0]; exact hz
  -- Extract a finite subcover of the compact segment `Icc (-R_seg) R_seg`.
  let δ_of : ℝ → ℝ := fun r => (hloc r).choose
  let φ_of : ℝ → ℝ → LimParam → Three → Three := fun r => (hloc r).choose_spec.choose
  have hspec : ∀ r, 0 < δ_of r ∧ _ := fun r => (hloc r).choose_spec.choose_spec
  have hY_cont : Continuous Y_of := continuous_id.prodMk ((continuous_const.mul continuous_id).prodMk continuous_const)
  have hcover : Icc (-R_seg) R_seg ⊆ ⋃ r ∈ Icc (-R_seg) R_seg, Y_of ⁻¹' ball (Y_of r) (δ_of r / 2) :=
    fun r hr => mem_biUnion hr (mem_ball_self (half_pos (hspec r).1))
  obtain ⟨S_set, hS_sub, hS_fin, hS_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun r _ => isOpen_ball.preimage hY_cont) hcover
  let S : Finset ℝ := hS_fin.toFinset
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hS_cov ⟨by linarith only [hR_seg], by linarith only [hR_seg]⟩
    simp only [mem_iUnion, mem_preimage, mem_ball] at this
    obtain ⟨r, hr, _⟩ := this
    have : r ∈ S := hS_fin.mem_toFinset.mpr hr
    simp [hemp] at this
  let δ_W : ℝ := S.inf' hS_ne (fun r => δ_of r / 2)
  have hδ_W : 0 < δ_W := (Finset.lt_inf'_iff hS_ne).mpr fun r _ => half_pos (hspec r).1
  -- Glue by `Classical.choose` on the open union.
  let φ_W : ℝ → LimParam → Three → Three := fun t p Y =>
    if h : ∃ r ∈ S, Y ∈ ball (Y_of r) (δ_of r) then φ_of h.choose t p Y else Y
  have hagree : ∀ r ∈ S, ∀ p ∈ ball p₀ δ_W, ∀ Y ∈ ball (Y_of r) (δ_of r),
      ∀ t ∈ Icc a b, φ_W t p Y = φ_of r t p Y := fun r hr p hp Y hY t ht => by
    have hex : ∃ r' ∈ S, Y ∈ ball (Y_of r') (δ_of r') := ⟨r, hr, hY⟩
    simp only [φ_W, hex, ↓reduceDIte]
    have hr' := hex.choose_spec.1
    have hY' := hex.choose_spec.2
    have hpr : p ∈ ball p₀ (δ_of r) := ball_subset_ball
      ((Finset.inf'_le (f := fun x => δ_of x / 2) hr).trans (half_le_self (hspec r).1.le)) hp
    have hpr' : p ∈ ball p₀ (δ_of hex.choose) := ball_subset_ball
      ((Finset.inf'_le (f := fun x => δ_of x / 2) hr').trans (half_le_self (hspec hex.choose).1.le)) hp
    have h1 := (hspec hex.choose).2.2 p hpr' Y hY'
    have h2 := (hspec r).2.2 p hpr Y hY
    exact limField_ode_unique ha.le hb.le (h1.1.trans h2.1.symm) h1.2 h2.2 t ht
  have hcover_r : ∀ r ∈ Icc (-R_seg) R_seg, ∃ r₀ ∈ S, ∀ Y ∈ ball (Y_of r) δ_W, Y ∈ ball (Y_of r₀) (δ_of r₀) :=
    fun r hr => by
      obtain ⟨r₀, hr₀, hmem⟩ := mem_iUnion₂.mp (hS_cov hr)
      have hr₀' : r₀ ∈ S := hS_fin.mem_toFinset.mpr hr₀
      refine ⟨r₀, hr₀', fun Y hY => ?_⟩
      have hd1 : dist (Y_of r) (Y_of r₀) < δ_of r₀ / 2 := mem_ball.mp hmem
      have hd2 : dist Y (Y_of r) < δ_of r₀ / 2 :=
        (mem_ball.mp hY).trans_le (Finset.inf'_le (f := fun x => δ_of x / 2) hr₀')
      exact mem_ball.mpr ((dist_triangle Y (Y_of r) (Y_of r₀)).trans_lt (by linarith only [hd1, hd2]))
  refine ⟨δ_W, φ_W, hδ_W, ?_, ?_, ?_⟩
  · intro t ht r hr p hp Y hY
    obtain ⟨r₀, hr₀, hball⟩ := hcover_r r hr
    have hY₀ : Y ∈ ball (Y_of r₀) (δ_of r₀) := hball Y hY
    have hpr₀ : p ∈ ball p₀ (δ_of r₀) := ball_subset_ball
      ((Finset.inf'_le (f := fun x => δ_of x / 2) hr₀).trans (half_le_self (hspec r₀).1.le)) hp
    have hev : (fun q : ℝ × LimParam × Three => φ_W q.1 q.2.1 q.2.2) =ᶠ[𝓝 (t, p, Y)]
        (fun q : ℝ × LimParam × Three => φ_of r₀ q.1 q.2.1 q.2.2) :=
      Filter.eventually_of_mem ((isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)).mem_nhds ⟨ht, hp, hY⟩)
        fun q hq => hagree r₀ hr₀ q.2.1 hq.2.1 q.2.2 (hball q.2.2 hq.2.2) q.1 ⟨hq.1.1.le, hq.1.2.le⟩
    exact ((hspec r₀).2.1 t ht p hpr₀ Y hY₀).congr_of_eventuallyEq hev
  · intro r hr p hp Y hY
    obtain ⟨r₀, hr₀, hball⟩ := hcover_r r hr
    have hY₀ : Y ∈ ball (Y_of r₀) (δ_of r₀) := hball Y hY
    have hpr₀ : p ∈ ball p₀ (δ_of r₀) := ball_subset_ball
      ((Finset.inf'_le (f := fun x => δ_of x / 2) hr₀).trans (half_le_self (hspec r₀).1.le)) hp
    have heq : EqOn (fun s => φ_W s p Y) (fun s => φ_of r₀ s p Y) (Icc a b) :=
      fun s hs => hagree r₀ hr₀ p hp Y hY₀ s hs
    have h0 := (hspec r₀).2.2 p hpr₀ Y hY₀
    refine ⟨(heq ⟨ha.le, hb.le⟩).trans h0.1, fun t ht => ?_⟩
    exact ((h0.2 t ht).congr heq (heq ht)).congr_deriv (congrArg (limField p) (heq ht).symm)
  · intro r hr t ht
    obtain ⟨r₀, hr₀, hball⟩ := hcover_r r hr
    have hY₀ : Y_of r ∈ ball (Y_of r₀) (δ_of r₀) := hball (Y_of r) (mem_ball_self hδ_W)
    have hp₀ : p₀ ∈ ball p₀ (δ_of r₀) := mem_ball_self (hspec r₀).1
    have hline : ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun τ => (r + k₀ * τ, (p₀.2.2 / k₀) * (r + k₀ * τ), k₀))
          (limField p₀ (r + k₀ * s, (p₀.2.2 / k₀) * (r + k₀ * s), k₀)) (Icc a b) s := fun s _ => by
      rcases p₀ with ⟨a_c, e_c, v_c⟩
      exact (limField_line_hasDerivAt hk₀.ne' hsum hprod s).hasDerivWithinAt
    have h1 := (hspec r₀).2.2 p₀ hp₀ (Y_of r) hY₀
    rw [hagree r₀ hr₀ p₀ (mem_ball_self hδ_W) (Y_of r) hY₀ t ht]
    exact limField_ode_unique ha.le hb.le (by simp [h1.1, Y_of]) h1.2 hline t ht

end Passage24.Proof
