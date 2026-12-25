module

public import Canard11.Proof.GlobalFlow

/-!
# Fold, folded orbit, centre slice, and regular patches for `Canard11.theorem_1_1`

We prove:
- Exact layer flow and closed-form derivative of `P_ret 0` along the layer surface.
- `fold (P_ret 0)`, `foldedOrbit F_witness`, `foldedOrbit G_witness`.
- `s_slice`, `p_patches`, `regular_s_slice`, `flowSec_box_to_collar`.
- `exactSlice_F`, `exactSlice_G`, `cycleSheet_P_ret_zero`, `centre_F`, `centre_G`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff NNReal

namespace Canard11.Proof

/-! ### Exact layer flow (`ε = 0`) and closed-form derivative on the layer -/

lemma flowSec_zero_on_layer (u z t : ℝ) :
    flowSec 0 t ((u, 0), (pFun u, z)) = ((u, 0), (pFun u, z)) := by
  have hconst : ∀ s, HasDerivAt (fun _ : ℝ => ((u, 0), (pFun u, z)))
      (speedSecF 0 ((u, 0), (pFun u, z))) s := by
    intro s
    have h0 : speedSecF 0 ((u, 0), (pFun u, z)) = 0 := by
      simp [speedSecF, fieldSecF, Yval]
    rw [h0]; exact hasDerivAt_const s _
  exact congrFun (flowSec_unique 0 hconst _ rfl).symm t

lemma P_ret_zero_on_layer (u z : ℝ) :
    P_ret 0 ((u, 0), (pFun u, z)) = ((u, 0), (pFun u, z)) :=
  flowSec_zero_on_layer u z 1

/-- Explicit solution for `u̇ = u^2 / 2` on `y = 0, g = 0, |u| < 1/16` at `ε = 0`. -/
lemma flowSec_zero_y_zero {u₀ : ℝ} (hu₀ : |u₀| < 1 / 16) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    flowSec 0 t ((u₀, 0), (0, 0)) = ((u₀ / (1 - t * u₀ / 2), 0), (0, 0)) := by
  let f : ℝ → ℝ := fun s => u₀ / (1 - s * u₀ / 2)
  have hden : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 < 1 - s * u₀ / 2 := by
    intro s hs
    have h1 : |s * u₀ / 2| < 1 / 32 := by
      rw [abs_div, abs_mul, abs_of_nonneg hs.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc s * |u₀| / 2 ≤ 1 * |u₀| / 2 := by gcongr; exact hs.2
        _ < 1 / 32 := by linarith
    linarith [(abs_lt.mp h1).2]
  have hf_bound : ∀ s ∈ Icc (0 : ℝ) 1, |f s| < 1 / 8 := by
    intro s hs
    have hd : 1 / 2 < 1 - s * u₀ / 2 := hden s hs
    have hpos : 0 < 1 - s * u₀ / 2 := by linarith
    rw [show f s = u₀ / (1 - s * u₀ / 2) from rfl, abs_div, abs_of_pos hpos]
    exact (div_lt_iff₀ hpos).mpr (by linarith)
  have hf_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f s ^ 2 / 2) s := by
    intro s hs
    have hd : 1 - s * u₀ / 2 ≠ 0 := by linarith [hden s hs]
    have hdenom : HasDerivAt (fun r => 1 - r * u₀ / 2) (-u₀ / 2) s := by
      have := (hasDerivAt_const s (1 : ℝ)).sub (((hasDerivAt_id s).mul_const u₀).div_const 2)
      refine this.congr_deriv ?_; ring
    have := (hasDerivAt_const s u₀).div hdenom hd
    convert this using 1
    simp only [f]; field_simp [hd]; ring
  have heq := eq_flowSec_on_Icc01 (ε := 0) (x := ((u₀, 0), (0, 0)))
    (f := fun s => ((f s, 0), (0, 0))) (by simp [f])
    (fun s hs => by
      have hp : pFun (f s) = -(f s) ^ 2 / 2 := pFun_eq_on_local (hf_bound s hs).le
      have he : eta 0 0 = 1 := eta_eq_one (by norm_num) (by norm_num)
      have hv : speedSecF 0 ((f s, 0), (0, 0)) = ((f s ^ 2 / 2, 0), (0, 0)) := by
        ext
        · simp [speedSecF, fieldSecF, Yval, hp, he]; ring
        · simp [speedSecF, fieldSecF]
        · simp [speedSecF, fieldSecF]
        · simp [speedSecF, fieldSecF]
      rw [hv]
      exact ((hf_deriv s hs).hasDerivWithinAt.prodMk (hasDerivWithinAt_const s _ 0)).prodMk
        ((hasDerivWithinAt_const s _ 0).prodMk (hasDerivWithinAt_const s _ 0)))
  exact (heq ht).symm

/-- Variational matrix of `speedSecF 0` at a point `((x, 0), (-x^2/2, z))` on the layer. -/
lemma fderiv_speedSecF_zero_on_layer {x z : ℝ} (hx : |x| < 1 / 8) (hz : |z| < 1 / 4) :
    ∀ w : Section, fderiv ℝ (speedSecF 0) ((x, 0), (-x ^ 2 / 2, z)) w =
      ((x * w.1.1 + w.2.1, -w.1.2), (0, 0)) := by
  intro w
  have hy : |-x ^ 2 / 2| < 1 / 4 := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg x), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq : x ^ 2 < (1 / 8 : ℝ) ^ 2 := by nlinarith [abs_lt.mp hx]
    linarith
  have hev : speedSecF 0 =ᶠ[𝓝 ((x, 0), (-x ^ 2 / 2, z))]
      fun q : Section => ((q.2.1 + q.1.1 ^ 2 / 2, -q.1.2), (0, 0)) := by
    have ho : ∀ᶠ q : Section in 𝓝 ((x, 0), (-x ^ 2 / 2, z)),
        |q.1.1| < 1 / 8 ∧ |q.2.1| < 1 / 4 ∧ |q.2.2| < 1 / 4 := by
      filter_upwards
        [(isOpen_lt continuous_fst.fst.abs continuous_const).mem_nhds hx,
         (isOpen_lt continuous_snd.fst.abs continuous_const).mem_nhds hy,
         (isOpen_lt continuous_snd.snd.abs continuous_const).mem_nhds hz] with q h1 h2 h3
      exact ⟨h1, h2, h3⟩
    exact ho.mono fun q hq => by
      ext
      · simp [speedSecF, fieldSecF, Yval, pFun_eq_on_local hq.1.le,
          eta_eq_one hq.2.1.le hq.2.2.le]; ring
      · simp [speedSecF, fieldSecF]
      · simp [speedSecF, fieldSecF]
      · simp [speedSecF, fieldSecF]
  let hu : Section →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane)
  let hg : Section →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane)
  let hy' : Section →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane)
  have h1 : HasFDerivAt (fun q : Section => q.2.1 + q.1.1 ^ 2 / 2)
      (hy' + x • hu) ((x, 0), (-x ^ 2 / 2, z)) := by
    have hsq : HasFDerivAt (fun q : Section => q.1.1 ^ 2 / 2) (x • hu)
        ((x, 0), (-x ^ 2 / 2, z)) := by
      have hpow : HasFDerivAt (fun q : Section => (hu q) ^ 2) ((2 * x) • hu)
          ((x, 0), (-x ^ 2 / 2, z)) := by
        have hp : HasFDerivAt (fun q : Section => hu q * hu q)
            (hu ((x, 0), (-x ^ 2 / 2, z)) • hu + hu ((x, 0), (-x ^ 2 / 2, z)) • hu)
            ((x, 0), (-x ^ 2 / 2, z)) :=
          hu.hasFDerivAt.mul hu.hasFDerivAt
        refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [pow_two])).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro v; change x * v.1.1 + x * v.1.1 = 2 * x * v.1.1; ring
      have hmul : HasFDerivAt (fun q : Section => (1 / 2 : ℝ) * (hu q) ^ 2)
          ((1 / 2 : ℝ) • ((2 * x) • hu)) ((x, 0), (-x ^ 2 / 2, z)) :=
        hpow.const_mul (1 / 2 : ℝ)
      refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun q => by
        change q.1.1 ^ 2 / 2 = 1 / 2 * q.1.1 ^ 2; ring)).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; change (1 / 2 : ℝ) * (2 * x * v.1.1) = x * v.1.1; ring
    exact hy'.hasFDerivAt.add hsq
  have h2 : HasFDerivAt (fun q : Section => -q.1.2) (-hg) ((x, 0), (-x ^ 2 / 2, z)) :=
    hg.hasFDerivAt.neg
  have hzero : (0 : Section →L[ℝ] Plane) = (0 : Section →L[ℝ] ℝ).prod (0 : Section →L[ℝ] ℝ) := rfl
  have hd : HasFDerivAt (fun q : Section => ((q.2.1 + q.1.1 ^ 2 / 2, -q.1.2), ((0 : ℝ), (0 : ℝ))))
      (((hy' + x • hu).prod (-hg)).prod (0 : Section →L[ℝ] Plane)) ((x, 0), (-x ^ 2 / 2, z)) :=
    (h1.prodMk h2).prodMk (hasFDerivAt_const ((0 : ℝ), (0 : ℝ)) _)
  rw [(hd.congr_of_eventuallyEq hev).fderiv]
  ext
  · change w.2.1 + x * w.1.1 = x * w.1.1 + w.2.1; ring
  · rfl
  · rfl
  · rfl

/-- Exact closed-form derivative of `P_ret 0` along the layer surface. -/
lemma fderiv_P_ret_zero_on_layer {x z : ℝ} (hx : |x| < 1 / 8) (hz : |z| < 1 / 4) :
    let b_x := if x = 0 then (1 : ℝ) else (Real.exp x - 1) / x
    ∀ w : Section, fderiv ℝ (P_ret 0) ((x, 0), (-x ^ 2 / 2, z)) w =
      ((Real.exp x * w.1.1 + b_x * w.2.1, Real.exp (-1) * w.1.2), w.2) := by
  intro b_x w
  set p₀ : Section := ((x, 0), (-x ^ 2 / 2, z))
  have hp₀_eq : pFun x = -x ^ 2 / 2 := pFun_eq_on_local hx.le
  obtain ⟨sol⟩ := I41.exists_parametricODESolution (a := (-1 : ℝ)) (b := (2 : ℝ))
    (by norm_num) (by norm_num) isOpen_univ (speedSecF_contDiff.contDiffOn)
    (lam₀ := (0 : ℝ)) (x₀ := p₀) (u₀ := fun _ => p₀)
    (fun _ _ => trivial) rfl
    (fun t _ => by
      dsimp only [Function.uncurry]
      have h0 : speedSecF 0 p₀ = 0 := by
        change speedSecF 0 ((x, 0), (-x ^ 2 / 2, z)) = 0
        rw [← hp₀_eq]; simp [speedSecF, fieldSecF, Yval]
      rw [h0]; exact (hasDerivAt_const t p₀).hasDerivWithinAt)
  have hagree : (fun q : Section => P_ret 0 q) =ᶠ[𝓝 p₀]
      fun q : Section => sol.solMap (0, q) ⟨1, by norm_num, by norm_num⟩ := by
    have htend : Tendsto (fun q : Section => ((0 : ℝ), q)) (𝓝 p₀) (𝓝 (0, p₀)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [htend.eventually sol.solMap_zero, htend.eventually sol.solMap_derivWithin]
      with q h0 hd
    have h0' : sol.solMap (0, q) ⟨0, by norm_num, by norm_num⟩ = q :=
      h0 (by norm_num) (by norm_num)
    have heq := eq_flowSec_on_Icc01 (ε := 0) (x := q)
      (f := fun t => sol.solMap (0, q) (I41.clampIcc (-1) 2 (by norm_num) t))
      (by rw [clampIcc_eq_mk (by norm_num) (by norm_num), h0'])
      (fun t ht => by
        have ht' : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h := hd (by norm_num) ⟨t, ht'⟩
        rw [clampIcc_eq_mk (by norm_num) ht']
        exact h.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have h1 := heq ⟨zero_le_one, le_rfl⟩
    dsimp only at h1
    rw [clampIcc_eq_mk (by norm_num) (by norm_num)] at h1
    exact h1.symm
  let W : ℝ → Section := fun t =>
    (fderiv ℝ (fun q => sol.solMap (0, q)) p₀ w) (I41.clampIcc (-1) 2 (by norm_num) t)
  let A : Section →L[ℝ] Section := fderiv ℝ (speedSecF 0) p₀
  have hA : ∀ u : Section, A u = ((x * u.1.1 + u.2.1, -u.1.2), (0, 0)) :=
    fderiv_speedSecF_zero_on_layer hx hz
  have hW_int : ∀ t ∈ Icc (-1 : ℝ) 2, W t = w + ∫ s in (0 : ℝ)..t, A (W s) := by
    intro t ht
    have hv := sol.variational_integral (by norm_num) (by norm_num) w ⟨t, ht⟩
    simpa [W, A, clampIcc_eq_mk (by norm_num) ht] using hv
  have hW_cont : Continuous (fun s => A (W s)) :=
    A.continuous.comp ((ContinuousMap.continuous _).comp (I41.continuous_clampIcc (-1) 2 (by norm_num)))
  have hW_ode : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt W (A (W t)) t := by
    intro t ht
    have hftc : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, A (W r)) (A (W t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hW_cont.intervalIntegrable 0 t)
        (hW_cont.stronglyMeasurableAtFilter _ _) hW_cont.continuousAt
    have hd : HasDerivAt (fun s => w + ∫ r in (0 : ℝ)..s, A (W r)) (A (W t)) t :=
      ((hasDerivAt_const t w).add hftc).congr_deriv (zero_add _)
    have hev : W =ᶠ[𝓝 t] fun s => w + ∫ r in (0 : ℝ)..s, A (W r) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => hW_int s (Ioo_subset_Icc_self hs)
    exact hd.congr_of_eventuallyEq hev
  let b_t : ℝ → ℝ := fun t => if x = 0 then t else (Real.exp (x * t) - 1) / x
  let W₀ : ℝ → Section := fun t =>
    ((Real.exp (x * t) * w.1.1 + b_t t * w.2.1, Real.exp (-t) * w.1.2), w.2)
  have hW₀_0 : W₀ 0 = w := by simp [W₀, b_t]
  have hW₀_ode : ∀ t, HasDerivAt W₀ (A (W₀ t)) t := by
    intro t
    have hbt : HasDerivAt b_t (x * b_t t + 1) t := by
      by_cases hx0 : x = 0
      · subst hx0
        have : b_t = id := funext fun s => by simp [b_t]
        rw [this]; simpa using hasDerivAt_id t
      · simp only [b_t, hx0, ↓reduceIte]
        have he : HasDerivAt (fun s : ℝ => Real.exp (x * s)) (x * Real.exp (x * t)) t :=
          (((hasDerivAt_id t).const_mul x).exp).congr_deriv (by
            change Real.exp (x * t) * (x * 1) = _; ring)
        have hd := (he.sub_const 1).div_const x
        exact hd.congr_deriv (by field_simp [hx0]; ring)
    have h1 : HasDerivAt (fun s => Real.exp (x * s) * w.1.1 + b_t s * w.2.1)
        (x * (Real.exp (x * t) * w.1.1 + b_t t * w.2.1) + w.2.1) t := by
      have he : HasDerivAt (fun s : ℝ => Real.exp (x * s) * w.1.1)
          (x * Real.exp (x * t) * w.1.1) t :=
        ((((hasDerivAt_id t).const_mul x).exp).mul_const w.1.1).congr_deriv (by
          change Real.exp (x * t) * (x * 1) * w.1.1 = _; ring)
      exact (he.add (hbt.mul_const w.2.1)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s => Real.exp (-s) * w.1.2) (-(Real.exp (-t) * w.1.2)) t := by
      have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t :=
        ((hasDerivAt_neg t).exp).congr_deriv (by ring)
      exact (he.mul_const w.1.2).congr_deriv (by ring)
    have hpair := (h1.prodMk h2).prodMk (hasDerivAt_const t w.2)
    refine hpair.congr_deriv ?_
    rw [hA]; rfl
  have hW_eq : EqOn W W₀ (Icc (-1) 2) :=
    ODE_solution_unique_of_mem_Icc (v := fun _ => A) (s := fun _ => univ)
      (t₀ := (0 : ℝ))
      (fun _ _ => A.lipschitzWith.lipschitzOnWith)
      (by norm_num : (0 : ℝ) ∈ Ioo (-1) 2)
      ((ContinuousMap.continuous _).comp (I41.continuous_clampIcc (-1) 2 (by norm_num))).continuousOn
      hW_ode (fun _ _ => trivial)
      (continuous_iff_continuousAt.mpr fun t => (hW₀_ode t).continuousAt).continuousOn
      (fun t _ => hW₀_ode t) (fun _ _ => trivial)
      (by rw [hW_int 0 (by norm_num)]; simp [hW₀_0])
  have hfd_eval : fderiv ℝ (P_ret 0) p₀ w = W 1 := by
    rw [hagree.fderiv_eq]
    have hdiff : DifferentiableAt ℝ (fun q => sol.solMap (0, q)) p₀ :=
      (sol.contDiff_solMap.differentiableAt (by simp)).comp p₀
        ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)
    have hcomp := ((I41.evalCLM (⟨1, by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 2)).hasFDerivAt.comp
      p₀ hdiff.hasFDerivAt).fderiv
    change fderiv ℝ ((I41.evalCLM (⟨1, by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 2)) ∘
      (fun q => sol.solMap (0, q))) p₀ w = W 1
    rw [hcomp]
    change (fderiv ℝ (fun q => sol.solMap (0, q)) p₀ w) ⟨1, by norm_num, by norm_num⟩ =
      (fderiv ℝ (fun q => sol.solMap (0, q)) p₀ w) (I41.clampIcc (-1) 2 (by norm_num) 1)
    rw [clampIcc_eq_mk (by norm_num : (-1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ∈ Icc (-1) 2)]
  rw [hfd_eval, hW_eq (by norm_num : (1 : ℝ) ∈ Icc (-1) 2)]
  simp [W₀, b_t, b_x]

/-! ### `fold (P_ret 0)`, `foldedOrbit`, `cycle_set` -/

/-- The common folded periodic orbit at `ε = 0, x = 0`. -/
def cycle_set : Set Space :=
  (project ∘ trajF 0 0 0) '' Icc (0 : ℝ) 1

lemma fast_P_ret_zero_fderiv_on_layer {x z : ℝ} (hx : |x| < 1 / 8) (hz : |z| < 1 / 4) :
    ∀ u : Plane, fderiv ℝ (fast (P_ret 0) (-x ^ 2 / 2, z)) (x, 0) u =
      (Real.exp x * u.1, Real.exp (-1) * u.2) := by
  intro u
  have hdiff : DifferentiableAt ℝ (P_ret 0) ((x, 0), (-x ^ 2 / 2, z)) :=
    (P_ret_contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have hcomp : HasFDerivAt (fun v : Plane => (P_ret 0 (v, (-x ^ 2 / 2, z))).1)
      ((ContinuousLinearMap.fst ℝ Plane Plane).comp
        ((fderiv ℝ (P_ret 0) ((x, 0), (-x ^ 2 / 2, z))).comp
          (ContinuousLinearMap.inl ℝ Plane Plane))) (x, 0) :=
    (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp (x, 0)
      (hdiff.hasFDerivAt.comp (x, 0)
        ((hasFDerivAt_id (x, 0)).prodMk (hasFDerivAt_const (-x ^ 2 / 2, z) (x, 0))))
  rw [show fast (P_ret 0) (-x ^ 2 / 2, z) = fun v => (P_ret 0 (v, (-x ^ 2 / 2, z))).1 from rfl,
    hcomp.fderiv]
  change (fderiv ℝ (P_ret 0) ((x, 0), (-x ^ 2 / 2, z)) (u, (0, 0))).1 = _
  rw [fderiv_P_ret_zero_on_layer hx hz]
  simp

lemma fold_P_ret_zero : fold (P_ret 0) := by
  have hP0 : P_ret 0 0 = 0 := by
    have := P_ret_zero_on_layer 0 0
    rw [pFun_zero] at this
    exact this
  have hPsm : ContDiffAt ℝ ∞ (P_ret 0) 0 :=
    (P_ret_contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hA : ∀ u : Plane, fderiv ℝ (fast (P_ret 0) 0) 0 u = (u.1, Real.exp (-1) * u.2) := by
    intro u
    have := fast_P_ret_zero_fderiv_on_layer (x := 0) (z := 0) (by norm_num) (by norm_num) u
    simp only [Real.exp_zero, one_mul, neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div] at this
    exact this
  refine ⟨hP0, hPsm, (1, 0), ContinuousLinearMap.fst ℝ ℝ ℝ, Real.exp (-1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; simp
  · intro u; rw [hA]; rfl
  · rfl
  · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  · intro u hu
    change u.1 = 0 at hu
    ext <;> simp [hA, hu]
  · refine ⟨(1, 0), ?_⟩
    have hdiff : DifferentiableAt ℝ (P_ret 0) 0 := hPsm.differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun S : Plane => (P_ret 0 (0, S)).1)
        ((ContinuousLinearMap.fst ℝ Plane Plane).comp
          ((fderiv ℝ (P_ret 0) 0).comp (ContinuousLinearMap.inr ℝ Plane Plane))) 0 :=
      (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp 0
        (hdiff.hasFDerivAt.comp 0
          ((hasFDerivAt_const (0 : Plane) (0 : Plane)).prodMk (hasFDerivAt_id 0)))
    rw [show (fun S => fast (P_ret 0) S 0) = fun S => (P_ret 0 (0, S)).1 from rfl, hcomp.fderiv]
    change (fderiv ℝ (P_ret 0) 0 ((0, 0), (1, 0))).1.1 ≠ 0
    have hL := fderiv_P_ret_zero_on_layer (x := 0) (z := 0) (by norm_num) (by norm_num) ((0, 0), (1, 0))
    simp only [Real.exp_zero, one_mul, ↓reduceIte, neg_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_div] at hL
    have hL' : fderiv ℝ (P_ret 0) 0 ((0, 0), (1, 0)) = ((1, 0), (1, 0)) := by
      change fderiv ℝ (P_ret 0) ((0, 0), (0, 0)) ((0, 0), (1, 0)) = ((1, 0), (1, 0))
      rw [hL]; simp
    rw [hL']; norm_num
  · let φ : ℝ → ℝ := fun u => (fderiv ℝ (fast (P_ret 0) 0) (u, 0) (1, 0)).1
    have hφ_eq : ∀ᶠ u : ℝ in 𝓝 0, φ u = 1 / (1 - u / 2) ^ 2 := by
      have ho : ∀ᶠ u : ℝ in 𝓝 0, |u| < 1 / 16 :=
        (isOpen_lt continuous_id.abs continuous_const).mem_nhds (by norm_num)
      refine ho.mono fun u hu => ?_
      have hloc : ∀ᶠ t : ℝ in 𝓝 u, (fast (P_ret 0) 0 (t, 0)).1 = t / (1 - t / 2) := by
        have ht : ∀ᶠ t : ℝ in 𝓝 u, |t| < 1 / 16 :=
          (isOpen_lt continuous_id.abs continuous_const).mem_nhds hu
        exact ht.mono fun t htm => by
          have := flowSec_zero_y_zero htm 1 ⟨zero_le_one, le_rfl⟩
          change (flowSec 0 1 ((t, 0), (0, 0))).1.1 = t / (1 - t / 2)
          rw [this]; simp
      have hder_rhs : HasDerivAt (fun t : ℝ => t / (1 - t / 2)) (1 / (1 - u / 2) ^ 2) u := by
        have hne : 1 - u / 2 ≠ 0 := by linarith [(abs_lt.mp hu).2]
        have hd1 := (hasDerivAt_id u).div
          ((hasDerivAt_const u 1).sub ((hasDerivAt_id u).div_const 2)) hne
        exact hd1.congr_deriv (by
          change (1 * (1 - u / 2) - u * (0 - 1 / 2)) / (1 - u / 2) ^ 2 = 1 / (1 - u / 2) ^ 2
          field_simp [hne]; ring)
      have hder_lhs : HasDerivAt (fun t : ℝ => (fast (P_ret 0) 0 (t, 0)).1) (φ u) u := by
        have hdiff_f : DifferentiableAt ℝ (fast (P_ret 0) 0) (u, 0) := by
          have hP' : DifferentiableAt ℝ (P_ret 0) ((u, 0), 0) :=
            (P_ret_contDiff.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)).differentiable
              (by simp) ((u, 0), 0)
          exact (ContinuousLinearMap.fst ℝ Plane Plane).differentiableAt.comp (u, 0)
            (hP'.comp (u, 0) (differentiableAt_id.prodMk (differentiableAt_const (0 : Plane))))
        have hline : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) u :=
          (hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : ℝ))
        have hc1 := hdiff_f.hasFDerivAt.comp_hasDerivAt u hline
        have hc2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u hc1
        exact hc2
      exact hder_lhs.unique (hder_rhs.congr_of_eventuallyEq hloc)
    have hφ_deriv : HasDerivAt φ 1 0 := by
      have hrhs : HasDerivAt (fun u : ℝ => 1 / (1 - u / 2) ^ 2) 1 0 := by
        have hd : HasDerivAt (fun u : ℝ => (1 - u / 2) ^ 2) (-1) 0 := by
          have h1 : HasDerivAt (fun u : ℝ => 1 - u / 2) (-1 / 2) 0 :=
            ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id 0).div_const 2)).congr_deriv (by ring)
          exact (h1.pow 2).congr_deriv (by norm_num)
        exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hd (by norm_num)).congr_deriv (by norm_num)
      exact hrhs.congr_of_eventuallyEq hφ_eq
    have hdiff_g : DifferentiableAt ℝ (fun u : Plane => fderiv ℝ (fast (P_ret 0) 0) u (1, 0)) 0 := by
      have hpair : ContDiffAt ℝ ∞ (fun u : Plane => (u, (0 : Plane))) 0 :=
        contDiffAt_id.prodMk contDiffAt_const
      have hfs : ContDiffAt ℝ ∞ (fast (P_ret 0) 0) 0 :=
        (ContinuousLinearMap.fst ℝ Plane Plane).contDiff.contDiffAt.comp 0
          (ContDiffAt.comp (0 : Plane) hPsm hpair)
      exact ((hfs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const (1, 0))
    have hline : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0 : ℝ))
    have hφ_lhs : HasDerivAt φ
        (ContinuousLinearMap.fst ℝ ℝ ℝ
          (fderiv ℝ (fun u : Plane => fderiv ℝ (fast (P_ret 0) 0) u (1, 0)) 0 (1, 0))) 0 := by
      have hg0 : HasDerivAt (fun t : ℝ => fderiv ℝ (fast (P_ret 0) 0) (t, 0) (1, 0))
          (fderiv ℝ (fun u : Plane => fderiv ℝ (fast (P_ret 0) 0) u (1, 0)) 0 (1, 0)) 0 :=
        hdiff_g.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ))) 0 hline
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hg0
    rw [hφ_lhs.unique hφ_deriv]
    exact one_ne_zero

lemma foldedOrbit_F : foldedOrbit F_witness D_open P_ret cycle_set := by
  have hfix0 : ∀ t, flowSec 0 t 0 = 0 := fun t => by
    have := flowSec_zero_on_layer 0 0 t
    rw [pFun_zero] at this
    exact this
  refine ⟨returns_F, fold_P_ret_zero, 1, trajF 0 0 0, ?_, ?_, rfl, ?_⟩
  · refine flight_F_of_in_D_open fun t _ => ?_
    rw [hfix0 t]; exact agree_F_G.2.1
  · intro u hu heq
    have hθ := ((project_eq_iff (trajF 0 0 0 u) (trajF 0 0 0 0)).mp heq).1
    rcases hθ with ⟨k, hk⟩
    simp only [trajF, zero_add] at hk
    have : (k : ℝ) = u := by linarith
    have hk0 : 0 < k := by exact_mod_cast this ▸ hu.1
    have hk1 : k < 1 := by exact_mod_cast this ▸ hu.2
    omega
  · have hzero : ∀ u : ℝ, (F_witness 0 (trajF 0 0 0 u)).2.2 = 0 := by
      intro u
      simp [trajF, hfix0 u, F_witness, fieldSecF, pDeriv_zero, Zglob, zPoly]
    simp [hzero]

lemma foldedOrbit_G : foldedOrbit G_witness D_open P_ret cycle_set := by
  have hfix0 : ∀ t, flowSec 0 t 0 = 0 := fun t => by
    have := flowSec_zero_on_layer 0 0 t
    rw [pFun_zero] at this
    exact this
  refine ⟨returns_G, fold_P_ret_zero, 1, trajF 0 0 0, ?_, ?_, rfl, ?_⟩
  · refine flight_G_of_in_D_open ⟨le_rfl, ε₀Val_pos⟩ fun t _ => ?_
    rw [hfix0 t]; exact agree_F_G.2.1
  · intro u hu heq
    have hθ := ((project_eq_iff (trajF 0 0 0 u) (trajF 0 0 0 0)).mp heq).1
    rcases hθ with ⟨k, hk⟩
    simp only [trajF, zero_add] at hk
    have : (k : ℝ) = u := by linarith
    have hk0 : 0 < k := by exact_mod_cast this ▸ hu.1
    have hk1 : k < 1 := by exact_mod_cast this ▸ hu.2
    omega
  · have hzero : ∀ u : ℝ, (G_witness 0 (trajF 0 0 0 u)).2.2 = 0 := by
      intro u
      simp [trajF, hfix0 u, G_witness, F_witness, fieldSecF, pDeriv_zero, Zglob, zPoly]
    simp [hzero]

/-! ### Exact flat centre slice `s_slice` and regular patches `p_patches` -/

/-- Exact `ε`-independent flat centre slice `g = 0`. -/
def s_slice : Slice Section where
  box := Metric.ball 0 (1 / 64)
  collar := Metric.ball 0 (1 / 16)
  embed _ q := ((q.1, 0), (q.2.1, q.2.2))
  step ε q :=
    let r := P_ret ε ((q.1, 0), (q.2.1, q.2.2))
    (r.1.1, r.2.1, r.2.2)

/-- Regular patches separated from the fold `x = 0` inside `s_slice.box`. -/
def p_patches : Patches where
  left := Ioo (-1 / 128 : ℝ) (-1 / 256) ×ˢ Ioo (-1 / 256 : ℝ) (1 / 256)
  right := Ioo (1 / 256 : ℝ) (1 / 128) ×ˢ Ioo (-1 / 256 : ℝ) (1 / 256)

lemma regular_s_slice : regular s_slice p_patches := by
  refine ⟨isOpen_Ioo.prod isOpen_Ioo, isOpen_Ioo.prod isOpen_Ioo, ?_, ?_, ?_, ?_⟩
  · have hc : closure p_patches.left =
        Icc (-1 / 128 : ℝ) (-1 / 256) ×ˢ Icc (-1 / 256 : ℝ) (1 / 256) := by
      rw [p_patches, closure_prod_eq,
        closure_Ioo (by norm_num : (-1 / 128 : ℝ) ≠ -1 / 256),
        closure_Ioo (by norm_num : (-1 / 256 : ℝ) ≠ 1 / 256)]
    rw [hc]; exact isCompact_Icc.prod isCompact_Icc
  · have hc : closure p_patches.right =
        Icc (1 / 256 : ℝ) (1 / 128) ×ˢ Icc (-1 / 256 : ℝ) (1 / 256) := by
      rw [p_patches, closure_prod_eq,
        closure_Ioo (by norm_num : (1 / 256 : ℝ) ≠ 1 / 128),
        closure_Ioo (by norm_num : (-1 / 256 : ℝ) ≠ 1 / 256)]
    rw [hc]; exact isCompact_Icc.prod isCompact_Icc
  · intro ⟨x, z⟩ hu
    have hc : closure p_patches.left =
        Icc (-1 / 128 : ℝ) (-1 / 256) ×ˢ Icc (-1 / 256 : ℝ) (1 / 256) := by
      rw [p_patches, closure_prod_eq,
        closure_Ioo (by norm_num : (-1 / 128 : ℝ) ≠ -1 / 256),
        closure_Ioo (by norm_num : (-1 / 256 : ℝ) ≠ 1 / 256)]
    rw [hc] at hu
    refine ⟨by linarith [hu.1.2], ?_⟩
    rw [s_slice, Metric.mem_ball, dist_zero_right]
    change max |x| (max |-x ^ 2 / 2| |z|) < 1 / 64
    refine max_lt (abs_lt.mpr ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩)
      (max_lt ?_ (abs_lt.mpr ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩))
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg x), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hu.1.1, hu.1.2]
  · intro ⟨x, z⟩ hu
    have hc : closure p_patches.right =
        Icc (1 / 256 : ℝ) (1 / 128) ×ˢ Icc (-1 / 256 : ℝ) (1 / 256) := by
      rw [p_patches, closure_prod_eq,
        closure_Ioo (by norm_num : (1 / 256 : ℝ) ≠ 1 / 128),
        closure_Ioo (by norm_num : (-1 / 256 : ℝ) ≠ 1 / 256)]
    rw [hc] at hu
    refine ⟨by linarith [hu.1.1], ?_⟩
    rw [s_slice, Metric.mem_ball, dist_zero_right]
    change max |x| (max |-x ^ 2 / 2| |z|) < 1 / 64
    refine max_lt (abs_lt.mpr ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩)
      (max_lt ?_ (abs_lt.mpr ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩))
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg x), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hu.1.1, hu.1.2]

/-- Crude polynomial bounds inside `|u| ≤ 1/16, |z| ≤ 1/32, 0 ≤ ε ≤ ε₀Val`. -/
lemma poly_bounds_in_collar {u z ε : ℝ} (hu : |u| ≤ 1 / 16) (hz : |z| ≤ 1 / 32)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ ε₀Val) :
    |Uglob u z ε| ≤ 1 / 16 ∧ |Zglob u z ε| ≤ 1 / 16 := by
  have hεv : ε ≤ 1 / 100 := hε1
  have hu' : |u + 4 * ε| ≤ 11 / 100 := by
    have htri := abs_add_le u (4 * ε)
    have h4 : |4 * ε| = 4 * ε := abs_of_nonneg (by linarith)
    linarith
  have hz' : |z - 4 * ε| ≤ 8 / 100 := by
    have htri := abs_sub z (4 * ε)
    have h4 : |4 * ε| = 4 * ε := abs_of_nonneg (by linarith)
    linarith
  have hr : rSq u z ε ≤ 2 / 100 := by
    unfold rSq
    have h1 : (u + 4 * ε) ^ 2 ≤ (11 / 100 : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hu' 2; rwa [sq_abs] at this
    have h2 : (z - 4 * ε) ^ 2 ≤ (8 / 100 : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hz' 2; rwa [sq_abs] at this
    linarith
  have hr_nn : 0 ≤ rSq u z ε := by unfold rSq; positivity
  have hP : |pPoly u z ε| ≤ 1 / 100 := by
    unfold pPoly
    rw [abs_mul]
    have h1 : |rSq u z ε - ε ^ 2| ≤ 2 / 100 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ε, hr, hr_nn]
    have h2 : |4 * ε ^ 2 - rSq u z ε| ≤ 2 / 100 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ε, hr, hr_nn]
    nlinarith [abs_nonneg (rSq u z ε - ε ^ 2), abs_nonneg (4 * ε ^ 2 - rSq u z ε)]
  have hchi : chi u = 1 := chi_eq_one_of_mem (by linarith)
  have huL : uLoc u = u := uLoc_eq_of_abs_lt_half (by linarith)
  constructor
  · rw [Uglob, hchi, huL, one_mul, sub_self, add_zero, uPoly]
    have h1 : |-z * (z - 4 * ε)| ≤ (1 / 32) * (8 / 100) := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul hz hz' (abs_nonneg _) (by norm_num)
    have h2 : |z * (u + 4 * ε) * pPoly u z ε| ≤ (1 / 32) * (11 / 100) * (1 / 100) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hz hu' (abs_nonneg _) (by norm_num)) hP (abs_nonneg _) (by norm_num)
    have h3 : |(pPoly u z ε) ^ 2| ≤ (1 / 100) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hP 2
    calc |-z * (z - 4 * ε) + z * (u + 4 * ε) * pPoly u z ε + pPoly u z ε ^ 2|
        ≤ |-z * (z - 4 * ε) + z * (u + 4 * ε) * pPoly u z ε| + |pPoly u z ε ^ 2| := abs_add_le _ _
      _ ≤ (|-z * (z - 4 * ε)| + |z * (u + 4 * ε) * pPoly u z ε|) + |pPoly u z ε ^ 2| := by
            gcongr; exact abs_add_le _ _
      _ ≤ 1 / 16 := by linarith
  · rw [Zglob, hchi, huL, one_mul, zPoly]
    have h1 : |z * (u + 4 * ε)| ≤ (1 / 32) * (11 / 100) := by
      rw [abs_mul]; exact mul_le_mul hz hu' (abs_nonneg _) (by norm_num)
    have h2 : |z * (z - 4 * ε) * pPoly u z ε| ≤ (1 / 32) * (8 / 100) * (1 / 100) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hz hz' (abs_nonneg _) (by norm_num)) hP (abs_nonneg _) (by norm_num)
    calc |z * (u + 4 * ε) + z * (z - 4 * ε) * pPoly u z ε|
        ≤ |z * (u + 4 * ε)| + |z * (z - 4 * ε) * pPoly u z ε| := abs_add_le _ _
      _ ≤ 1 / 16 := by linarith

/-- Every trajectory starting in `s_slice.box` stays in `s_slice.collar` (and `D_open`)
for all `t ∈ [0, 1]` and all `ε ∈ [0, ε₀Val)`. -/
lemma flowSec_box_to_collar {ε : ℝ} (hε : ε ∈ Ico 0 ε₀Val) {q : Three} (hq : q ∈ s_slice.box) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      let x := flowSec ε t (s_slice.embed ε q)
      x.1.2 = 0 ∧ |x.1.1| < 1 / 16 ∧ |x.2.1| < 1 / 32 ∧ |x.2.2| < 1 / 32 := by
  set x₀ : Section := s_slice.embed ε q
  have hg_zero : ∀ t, (flowSec ε t x₀).1.2 = 0 := fun t => by
    have := g_eq_exp_of_F (trajF_solution ε 0 x₀) t
    change (flowSec ε t x₀).1.2 = Real.exp (-t) * (flowSec ε 0 x₀).1.2 at this
    rw [this, flowSec_zero]; simp [x₀, s_slice]
  have hq_norm : max |q.1| (max |q.2.1| |q.2.2|) < 1 / 64 := by
    simpa [s_slice, Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hq
  have hq_u : |q.1| < 1 / 64 := lt_of_le_of_lt (le_max_left _ _) hq_norm
  have hq_y : |q.2.1| < 1 / 64 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hq_norm
  have hq_z : |q.2.2| < 1 / 64 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hq_norm
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 |
    1 / 16 ≤ |(flowSec ε t x₀).1.1| ∨
    1 / 32 ≤ |(flowSec ε t x₀).2.1| ∨
    1 / 32 ≤ |(flowSec ε t x₀).2.2|}
  have hS_empty : S = ∅ := by
    by_contra hne
    have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hc := flowSec_continuous ε x₀
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter
        ((isClosed_le continuous_const hc.fst.fst.abs).union
          ((isClosed_le continuous_const hc.snd.fst.abs).union
            (isClosed_le continuous_const hc.snd.snd.abs)))
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ ht => ht.1)
    obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
    have ht₁_pos : 0 < t₁ := by
      refine lt_of_le_of_ne ht₁_mem.1.1 fun h0 => ?_
      have hmem0 := ht₁_mem.2
      rw [← h0, flowSec_zero] at hmem0
      simp only [x₀, s_slice] at hmem0
      rcases hmem0 with h | h | h <;> linarith
    have hle_on : ∀ s ∈ Icc (0 : ℝ) t₁,
        |(flowSec ε s x₀).1.1| ≤ 1 / 16 ∧
        |(flowSec ε s x₀).2.1| ≤ 1 / 32 ∧
        |(flowSec ε s x₀).2.2| ≤ 1 / 32 := by
      intro s hs
      by_cases hst : s = t₁
      · have hlt_all : ∀ r ∈ Ico (0 : ℝ) t₁,
            |(flowSec ε r x₀).1.1| ≤ 1 / 16 ∧
            |(flowSec ε r x₀).2.1| ≤ 1 / 32 ∧
            |(flowSec ε r x₀).2.2| ≤ 1 / 32 := by
          intro r hr
          have hnot : r ∉ S := fun hS => not_le_of_gt hr.2 (ht₁_min hS)
          simp only [S, mem_ofPred_eq, not_and, not_or, not_le] at hnot
          have := hnot ⟨hr.1, hr.2.le.trans ht₁_mem.1.2⟩
          exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
        have h0t : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n + 1 : ℝ))) atTop (𝓝 0) := by
          have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
          rw [mul_zero] at h
          exact h.congr fun n => by
            field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
        have htend : Tendsto (fun n : ℕ => max 0 (t₁ - 1 / (2 * (n + 1 : ℝ)))) atTop (𝓝 t₁) := by
          have := (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := t₁)).sub h0t)
          simpa [max_eq_right ht₁_pos.le] using this
        have hmem_n : ∀ n : ℕ, max 0 (t₁ - 1 / (2 * (n + 1 : ℝ))) ∈ Ico (0 : ℝ) t₁ := fun n =>
          ⟨le_max_left _ _, max_lt ht₁_pos (by
            have : (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) := by positivity
            linarith)⟩
        rw [hst]
        refine ⟨le_of_tendsto ((hc.fst.fst.abs.continuousAt.tendsto).comp htend)
            (Eventually.of_forall fun n => (hlt_all _ (hmem_n n)).1),
          le_of_tendsto ((hc.snd.fst.abs.continuousAt.tendsto).comp htend)
            (Eventually.of_forall fun n => (hlt_all _ (hmem_n n)).2.1),
          le_of_tendsto ((hc.snd.snd.abs.continuousAt.tendsto).comp htend)
            (Eventually.of_forall fun n => (hlt_all _ (hmem_n n)).2.2)⟩
      · have hsr : s < t₁ := lt_of_le_of_ne hs.2 hst
        have hnot : s ∉ S := fun hS => not_le_of_gt hsr (ht₁_min hS)
        simp only [S, mem_ofPred_eq, not_and, not_or, not_le] at hnot
        have := hnot ⟨hs.1, hs.2.trans ht₁_mem.1.2⟩
        exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩
    have hdu : ∀ s ∈ Icc (0 : ℝ) t₁, ‖(speedSecF ε (flowSec ε s x₀)).1.1‖ ≤ 3 / 64 := by
      intro s hs
      obtain ⟨hu, hy, hz⟩ := hle_on s hs
      have hp := poly_bounds_in_collar hu hz hε.1 hε.2.le
      have he : eta (flowSec ε s x₀).2.1 (flowSec ε s x₀).2.2 = 1 :=
        eta_eq_one (by linarith) (by linarith)
      have hpf : pFun (flowSec ε s x₀).1.1 = -((flowSec ε s x₀).1.1) ^ 2 / 2 :=
        pFun_eq_on_local (by linarith)
      rw [Real.norm_eq_abs]
      change |eta (flowSec ε s x₀).2.1 (flowSec ε s x₀).2.2 *
        (Yval (flowSec ε s x₀).1.1 (flowSec ε s x₀).2.1 +
          ε * Uglob (flowSec ε s x₀).1.1 (flowSec ε s x₀).2.2 ε)| ≤ 3 / 64
      rw [he, one_mul, Yval, hpf]
      have hsq : (flowSec ε s x₀).1.1 ^ 2 / 2 ≤ 1 / 512 := by nlinarith [abs_le.mp hu]
      have hεU : |ε * Uglob (flowSec ε s x₀).1.1 (flowSec ε s x₀).2.2 ε| ≤ 1 / 1600 := by
        rw [abs_mul, abs_of_nonneg hε.1]
        have hε1 : ε ≤ 1 / 100 := hε.2.le
        calc ε * |Uglob (flowSec ε s x₀).1.1 (flowSec ε s x₀).2.2 ε|
            ≤ (1 / 100) * (1 / 16) := mul_le_mul hε1 hp.1 (abs_nonneg _) (by norm_num)
          _ = 1 / 1600 := by norm_num
      rw [abs_le]; constructor <;>
        linarith [abs_le.mp hy, abs_le.mp hεU, sq_nonneg (flowSec ε s x₀).1.1]
    have hdy : ∀ s ∈ Icc (0 : ℝ) t₁, ‖(speedSecF ε (flowSec ε s x₀)).2.1‖ ≤ 1 / 64 := by
      intro s hs
      obtain ⟨hu, hy, hz⟩ := hle_on s hs
      have hp := poly_bounds_in_collar hu hz hε.1 hε.2.le
      have he : eta (flowSec ε s x₀).2.1 (flowSec ε s x₀).2.2 = 1 :=
        eta_eq_one (by linarith) (by linarith)
      have hpd : pDeriv (flowSec ε s x₀).1.1 = -(flowSec ε s x₀).1.1 :=
        pDeriv_eq_on_local (by linarith)
      rw [Real.norm_eq_abs]
      change |ε * (eta (flowSec ε s x₀).2.1 (flowSec ε s x₀).2.2 *
        pDeriv (flowSec ε s x₀).1.1 * Uglob (flowSec ε s x₀).1.1 (flowSec ε s x₀).2.2 ε)| ≤ 1 / 64
      rw [he, hpd, one_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hε.1]
      have hε1 : ε ≤ 1 / 100 := hε.2.le
      calc ε * (|(flowSec ε s x₀).1.1| * |Uglob (flowSec ε s x₀).1.1 (flowSec ε s x₀).2.2 ε|)
          ≤ (1 / 100) * ((1 / 16) * (1 / 16)) :=
            mul_le_mul hε1 (mul_le_mul hu hp.1 (abs_nonneg _) (by norm_num))
              (by positivity) (by norm_num)
        _ ≤ 1 / 64 := by norm_num
    have hdz : ∀ s ∈ Icc (0 : ℝ) t₁, ‖(speedSecF ε (flowSec ε s x₀)).2.2‖ ≤ 1 / 64 := by
      intro s hs
      obtain ⟨hu, hy, hz⟩ := hle_on s hs
      have hp := poly_bounds_in_collar hu hz hε.1 hε.2.le
      have he : eta (flowSec ε s x₀).2.1 (flowSec ε s x₀).2.2 = 1 :=
        eta_eq_one (by linarith) (by linarith)
      rw [Real.norm_eq_abs]
      change |ε * (eta (flowSec ε s x₀).2.1 (flowSec ε s x₀).2.2 *
        Zglob (flowSec ε s x₀).1.1 (flowSec ε s x₀).2.2 ε)| ≤ 1 / 64
      rw [he, one_mul, abs_mul, abs_of_nonneg hε.1]
      have hε1 : ε ≤ 1 / 100 := hε.2.le
      calc ε * |Zglob (flowSec ε s x₀).1.1 (flowSec ε s x₀).2.2 ε|
          ≤ (1 / 100) * (1 / 16) := mul_le_mul hε1 hp.2 (abs_nonneg _) (by norm_num)
        _ ≤ 1 / 64 := by norm_num
    have hmvt_u := (convex_Icc (0 : ℝ) t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => (flowSec ε s x₀).1.1)
      (fun s _ => (hasDerivAt_fst_of_prod (hasDerivAt_fst_of_prod (flowSec_hasDerivAt ε x₀ s))).hasDerivWithinAt)
      hdu ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩
    have hmvt_y := (convex_Icc (0 : ℝ) t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => (flowSec ε s x₀).2.1)
      (fun s _ => (hasDerivAt_fst_of_prod (hasDerivAt_snd_of_prod (flowSec_hasDerivAt ε x₀ s))).hasDerivWithinAt)
      hdy ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩
    have hmvt_z := (convex_Icc (0 : ℝ) t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => (flowSec ε s x₀).2.2)
      (fun s _ => (hasDerivAt_snd_of_prod (hasDerivAt_snd_of_prod (flowSec_hasDerivAt ε x₀ s))).hasDerivWithinAt)
      hdz ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩
    simp only [flowSec_zero, Real.norm_eq_abs, sub_zero, abs_of_pos ht₁_pos] at hmvt_u hmvt_y hmvt_z
    change |(flowSec ε t₁ x₀).1.1 - q.1| ≤ 3 / 64 * t₁ at hmvt_u
    change |(flowSec ε t₁ x₀).2.1 - q.2.1| ≤ 1 / 64 * t₁ at hmvt_y
    change |(flowSec ε t₁ x₀).2.2 - q.2.2| ≤ 1 / 64 * t₁ at hmvt_z
    have hbu : |(flowSec ε t₁ x₀).1.1| < 1 / 16 := by
      have h1 := abs_add_le q.1 ((flowSec ε t₁ x₀).1.1 - q.1)
      rw [add_sub_cancel] at h1
      have : |(flowSec ε t₁ x₀).1.1 - q.1| ≤ 3 / 64 := by nlinarith [ht₁_mem.1.2]
      linarith
    have hby : |(flowSec ε t₁ x₀).2.1| < 1 / 32 := by
      have h1 := abs_add_le q.2.1 ((flowSec ε t₁ x₀).2.1 - q.2.1)
      rw [add_sub_cancel] at h1
      have : |(flowSec ε t₁ x₀).2.1 - q.2.1| ≤ 1 / 64 := by nlinarith [ht₁_mem.1.2]
      linarith
    have hbz : |(flowSec ε t₁ x₀).2.2| < 1 / 32 := by
      have h1 := abs_add_le q.2.2 ((flowSec ε t₁ x₀).2.2 - q.2.2)
      rw [add_sub_cancel] at h1
      have : |(flowSec ε t₁ x₀).2.2 - q.2.2| ≤ 1 / 64 := by nlinarith [ht₁_mem.1.2]
      linarith
    rcases ht₁_mem.2 with h | h | h <;> linarith
  intro t ht
  have hnot : t ∉ S := by rw [hS_empty]; exact notMem_empty t
  simp only [S, mem_ofPred_eq, not_and, not_or, not_le] at hnot
  have h := hnot ht
  exact ⟨hg_zero t, h.1, h.2.1, h.2.2⟩

lemma exactSlice_F {ε : ℝ} (hε : ε ∈ Ico 0 ε₀Val) :
    exactSlice (tube F_witness D_open P_ret ε) s_slice ε := by
  let embL : Three →L[ℝ] Section :=
    ((ContinuousLinearMap.fst ℝ ℝ Plane).prod 0).prod (ContinuousLinearMap.snd ℝ ℝ Plane)
  have hemb_eq : s_slice.embed ε = ⇑embL := by funext ⟨x, y, z⟩; rfl
  have hemb_inj : Function.Injective embL := by
    intro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ h
    have h1 : x1 = x2 := congrArg (fun a : Section => a.1.1) h
    have h2 : y1 = y2 := congrArg (fun a : Section => a.2.1) h
    have h3 : z1 = z2 := congrArg (fun a : Section => a.2.2) h
    ext <;> assumption
  refine ⟨⟨1 / 64, by norm_num, rfl⟩, Metric.isOpen_ball,
    Metric.ball_subset_ball (by norm_num), ?_, ?_, ?_⟩
  · have hnorm : ∀ q : Three, ‖embL q‖ = ‖q‖ := by
      intro ⟨x, y, z⟩
      simp only [embL, Prod.norm_def, Real.norm_eq_abs, ContinuousLinearMap.prod_apply,
        zero_apply, abs_zero]
      change max (max |x| 0) (max |y| |z|) = max |x| (max |y| |z|)
      rw [max_eq_left (abs_nonneg x)]
    have hiso : Isometry embL := AddMonoidHomClass.isometry_of_norm embL hnorm
    exact hiso.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  · intro q hq
    have hq_norm : max |q.1| (max |q.2.1| |q.2.2|) < 1 / 16 := by
      simpa [s_slice, Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hq
    have hq_u : |q.1| < 1 / 16 := lt_of_le_of_lt (le_max_left _ _) hq_norm
    have hq_y : |q.2.1| < 1 / 16 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hq_norm
    have hq_z : |q.2.2| < 1 / 16 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hq_norm
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨by change |q.1| < 1 / 8; linarith, by change |(0 : ℝ)| < 1 / 4; norm_num,
        by change |q.2.1| < 1 / 4; linarith, by change |q.2.2| < 1 / 4; linarith⟩
    · rw [hemb_eq]; exact embL.contDiff.contDiffAt.of_le (by exact_mod_cast le_top)
    · rw [hemb_eq, embL.fderiv]; exact hemb_inj
  · intro q hq
    have hstay := flowSec_box_to_collar hε hq
    have hP1 := hstay 1 ⟨zero_le_one, le_rfl⟩
    have hsm : ContDiffAt ℝ 1 (s_slice.step ε) q := by
      have hP : ContDiffAt ℝ 1 (P_ret ε) (s_slice.embed ε q) :=
        ((P_ret_contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffAt).of_le
          (by decide : (1 : ℕ∞ω) ≤ ∞)
      have hE : ContDiffAt ℝ 1 (s_slice.embed ε) q := by
        rw [hemb_eq]; exact embL.contDiff.contDiffAt.of_le
          (by decide : (1 : ℕ∞ω) ≤ ∞)
      exact (hP.comp q hE).fst.fst.prodMk (hP.comp q hE).snd
    have hmem_col : s_slice.step ε q ∈ s_slice.collar := by
      rw [s_slice, Metric.mem_ball, dist_zero_right]
      change max |(P_ret ε (s_slice.embed ε q)).1.1|
        (max |(P_ret ε (s_slice.embed ε q)).2.1| |(P_ret ε (s_slice.embed ε q)).2.2|) < 1 / 16
      have hP1' : (P_ret ε (s_slice.embed ε q)).1.2 = 0 ∧
          |(P_ret ε (s_slice.embed ε q)).1.1| < 1 / 16 ∧
          |(P_ret ε (s_slice.embed ε q)).2.1| < 1 / 32 ∧
          |(P_ret ε (s_slice.embed ε q)).2.2| < 1 / 32 := hP1
      exact max_lt hP1'.2.1 (max_lt (by linarith [hP1'.2.2.1]) (by linarith [hP1'.2.2.2]))
    have hcomm : (tube F_witness D_open P_ret ε).P (s_slice.embed ε q) =
        s_slice.embed ε (s_slice.step ε q) := by
      change P_ret ε (s_slice.embed ε q) =
        (((P_ret ε (s_slice.embed ε q)).1.1, 0), (P_ret ε (s_slice.embed ε q)).2)
      ext <;> simp [P_ret, hP1.1]
    have hfl : flight (tube F_witness D_open P_ret ε) (s_slice.embed ε q) 1
        (trajF ε 0 (s_slice.embed ε q)) := by
      refine flight_F_of_in_D_open fun t ht => ?_
      have ht' := hstay t ht
      refine ⟨by linarith [ht'.2.1], by simp [ht'.1],
        by linarith [ht'.2.2.1], by linarith [ht'.2.2.2]⟩
    exact ⟨hsm, hmem_col, hcomm, 1, trajF ε 0 (s_slice.embed ε q), hfl⟩

lemma exactSlice_G {ε : ℝ} (hε : ε ∈ Ico 0 ε₀Val) :
    exactSlice (tube G_witness D_open P_ret ε) s_slice ε := by
  have hF := exactSlice_F hε
  refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, fun q hq => ?_⟩
  obtain ⟨hsm, hmem, hcomm, _⟩ := hF.2.2.2.2.2 q hq
  have hstay := flowSec_box_to_collar hε hq
  have hfl : flight (tube G_witness D_open P_ret ε) (s_slice.embed ε q) 1
      (trajF ε 0 (s_slice.embed ε q)) := by
    refine flight_G_of_in_D_open hε fun t ht => ?_
    have ht' := hstay t ht
    refine ⟨by linarith [ht'.2.1], by simp [ht'.1],
      by linarith [ht'.2.2.1], by linarith [ht'.2.2.2]⟩
  exact ⟨hsm, hmem, hcomm, 1, trajF ε 0 (s_slice.embed ε q), hfl⟩

lemma cycleSheet_P_ret_zero : cycleSheet (P_ret 0) s_slice := by
  intro ⟨x, z⟩ hmem
  have hnorm : max |x| (max |-x ^ 2 / 2| |z|) < 1 / 64 := by
    have := hmem
    rw [s_slice, layer, Metric.mem_ball, dist_zero_right] at this
    exact this
  have hx : |x| < 1 / 8 := by linarith [le_max_left |x| (max |-x ^ 2 / 2| |z|)]
  have hz : |z| < 1 / 4 := by linarith [(le_max_right |-x ^ 2 / 2| |z|).trans (le_max_right |x| _)]
  have hfix : P_ret 0 ((x, 0), (-x ^ 2 / 2, z)) = ((x, 0), (-x ^ 2 / 2, z)) := by
    have := P_ret_zero_on_layer x z
    rwa [pFun_eq_on_local hx.le] at this
  have hsm : ContDiffAt ℝ ∞ (P_ret 0) ((x, 0), (-x ^ 2 / 2, z)) :=
    (P_ret_contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hA : ∀ u : Plane, fderiv ℝ (fast (P_ret 0) (-x ^ 2 / 2, z)) (x, 0) u =
      (Real.exp x * u.1, Real.exp (-1) * u.2) :=
    fast_P_ret_zero_fderiv_on_layer hx hz
  refine ⟨hfix, hsm, (1, 0), (0, 1), Real.exp (-1), by simp, by simp, ?_, ?_, ?_, ?_⟩
  · change fderiv ℝ (fast (P_ret 0) (-x ^ 2 / 2, z)) (x, 0) (1, 0) = _
    rw [hA]; simp
  · change fderiv ℝ (fast (P_ret 0) (-x ^ 2 / 2, z)) (x, 0) (0, 1) = _
    rw [hA]; simp
  · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  · intro heq
    have : (-1 : ℝ) = x := Real.exp_injective heq
    linarith [(abs_lt.mp hx).1]

lemma centre_F : centre F_witness D_open P_ret s_slice ε₀Val := by
  have hL : ∀ w : Section, fderiv ℝ (P_ret 0) 0 w = ((w.1.1 + w.2.1, Real.exp (-1) * w.1.2), w.2) := by
    intro w
    have := fderiv_P_ret_zero_on_layer (x := 0) (z := 0) (by norm_num) (by norm_num) w
    simp only [Real.exp_zero, one_mul, ↓reduceIte, neg_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_div] at this
    exact this
  let embL : Three →L[ℝ] Section :=
    ((ContinuousLinearMap.fst ℝ ℝ Plane).prod 0).prod (ContinuousLinearMap.snd ℝ ℝ Plane)
  refine ⟨rfl, cycleSheet_P_ret_zero, ?_, ?_⟩
  · intro w
    have hemb : fderiv ℝ (s_slice.embed 0) 0 = embL := by
      have : s_slice.embed 0 = ⇑embL := by funext ⟨x, y, z⟩; rfl
      rw [this, embL.fderiv]
    rw [hemb]
    have heq_range : w ∈ Set.range embL ↔ w.1.2 = 0 := by
      constructor
      · rintro ⟨⟨x, y, z⟩, rfl⟩; rfl
      · intro h; refine ⟨(w.1.1, w.2), ?_⟩; ext <;> simp [embL, h]
    rw [heq_range]
    have h1 : fderiv ℝ (P_ret 0) 0 w - w = ((w.2.1, (Real.exp (-1) - 1) * w.1.2), (0, 0)) := by
      rw [hL]; ext <;> simp; ring
    have h2 : fderiv ℝ (P_ret 0) 0 (fderiv ℝ (P_ret 0) 0 w - w) =
        ((w.2.1, Real.exp (-1) * ((Real.exp (-1) - 1) * w.1.2)), (0, 0)) := by
      rw [h1, hL]; simp
    rw [h2, h1]
    constructor
    · intro hg; ext <;> simp [hg]
    · intro heq
      have hsnd : Real.exp (-1) * ((Real.exp (-1) - 1) * w.1.2) = (Real.exp (-1) - 1) * w.1.2 :=
        congrArg (fun a : Section => a.1.2) heq
      have hne : Real.exp (-1) - 1 ≠ 0 := by
        linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
      have hmul : (Real.exp (-1) - 1) * ((Real.exp (-1) - 1) * w.1.2) = 0 := by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)).resolve_left hne
  · intro ε hε
    refine ⟨exactSlice_F hε, fun q _ => ?_⟩
    have hsm : ContDiff ℝ ∞ (Function.uncurry s_slice.embed) :=
      (contDiff_snd.fst.prodMk contDiff_const).prodMk contDiff_snd.snd
    exact (hsm.contDiffAt.of_le (by simp)).contDiffWithinAt

lemma centre_G : centre G_witness D_open P_ret s_slice ε₀Val := by
  refine ⟨centre_F.1, centre_F.2.1, centre_F.2.2.1, fun ε hε => ?_⟩
  exact ⟨exactSlice_G hε, (centre_F.2.2.2 ε hε).2⟩

end Canard11.Proof
