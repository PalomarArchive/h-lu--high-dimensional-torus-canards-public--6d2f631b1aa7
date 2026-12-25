module

public import Passage24.Statement
public import Passage24.Proof.InwardMap
public import Passage24.Proof.InwardGraphs
public import Passage24.Proof.CentralTransverse
public import Passage24.Proof.CentralCurve
public import Passage24.Proof.CentralData
public import Passage24.Proof.CentralPullback
public import Passage24.Proof.CentralPullbackBuild

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# `N = 2` trial graph, contractive outward trap, sheets, and `OutwardData` (Theorem 2.4)

Layer 4a of the proof of Theorem 2.4 (`OutwardContinuation.lean`):
1. Part A: `N = 2` polynomial trial graph `(χ_tr, ψ_tr)` with closed-form `(A1_tr, B2_tr, B0_tr)`,
   exact `O(ε(x² + ε))` / `O(|x|³ + |x|ε + ε²)` forward and backward defects, normal
   `M`-contraction on both sides, inward supersolution `E_σ(d, ξ) ≤ K₂ d²`, and the sharp
   central height estimate `|height (A.a μ) (h²) (curve 0) - A.k_loc μ| ≤ C_h0 * h²`.
2. Part B: Contractive outward ratio trap (`|u - u₀| ≤ r_trap`) on both sides (using
   `k - l > 0` for all `l < k`), fixed regular patches `p.left, p.right`, open windows
   `L.window, R.window`, `sheet`, `transverse`, `nearLine` uniqueness, full `central`,
   and the extended orbit grid `q_ext` for `Suspension.lean`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped ContDiff

namespace Passage24.Proof

/-! ### 1. Elementary 1D Taylor remainder lemmas -/

/-- If `f` is `C²` on `Icc a b` with `0 ∈ Icc a b`, `f 0 = 0`, `deriv f 0 = 0`, and
`|deriv (deriv f) t| ≤ M` on `Icc a b`, then `|f x| ≤ (M / 2) * x ^ 2` for `x ∈ Icc a b`. -/
lemma taylor1_rem2 {f : ℝ → ℝ} {a b M x : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b) (hx : x ∈ Icc a b) (hM : 0 ≤ M)
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hopen : ∃ U, IsOpen U ∧ Icc a b ⊆ U ∧ ContDiffOn ℝ 2 f U)
    (hf0 : f 0 = 0) (hf1 : deriv f 0 = 0)
    (hb2 : ∀ t ∈ Icc a b, |deriv (deriv f) t| ≤ M) :
    |f x| ≤ (M / 2) * x ^ 2 := by
  obtain ⟨U, hUo, hsub, hfU⟩ := hopen
  have hdf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t := fun t ht =>
    (hfU.contDiffAt (hUo.mem_nhds (hsub ht))).differentiableAt (by norm_num)
  have hdf1 : ∀ t ∈ Icc a b, DifferentiableAt ℝ (deriv f) t := fun t ht =>
    ((hfU.deriv_of_isOpen hUo (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffAt (hUo.mem_nhds (hsub ht))).differentiableAt (by norm_num)
  have hd1_bd : ∀ t ∈ Icc a b, |deriv f t| ≤ M * |t| := fun t ht => by
    have hm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv f) (f' := deriv (deriv f))
      (fun s hs => (hdf1 s hs).hasDerivAt.hasDerivWithinAt)
      (fun s hs => by simpa [Real.norm_eq_abs] using hb2 s hs)
      h0 ht
    simpa [Real.norm_eq_abs, hf1] using hm
  have haux : ∀ s ∈ Icc a b,
      (s ≥ 0 → |f s| ≤ (M / 2) * s ^ 2) ∧ (s ≤ 0 → |f s| ≤ (M / 2) * s ^ 2) := by
    intro s hs
    constructor
    · intro hsn
      have hhi : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt (fun u => (M / 2) * u ^ 2 - f u) (M * t - deriv f t) t :=
        fun t ht => ((hasDerivAt_pow 2 t).const_mul (M / 2) |>.congr_deriv (by ring)).sub
          (hdf t ⟨h0.1.trans ht.1, ht.2.trans hs.2⟩).hasDerivAt
      have hlo : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt (fun u => (M / 2) * u ^ 2 + f u) (M * t + deriv f t) t :=
        fun t ht => ((hasDerivAt_pow 2 t).const_mul (M / 2) |>.congr_deriv (by ring)).add
          (hdf t ⟨h0.1.trans ht.1, ht.2.trans hs.2⟩).hasDerivAt
      have h1 : 0 ≤ (M / 2) * s ^ 2 - f s := by
        have hm : MonotoneOn (fun u => (M / 2) * u ^ 2 - f u) (Icc 0 s) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
            (fun t ht => (hhi t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hhi t (interior_subset ht)).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              have hti := interior_subset ht
              rw [(hhi t hti).deriv]
              have hd := hd1_bd t ⟨h0.1.trans hti.1, hti.2.trans hs.2⟩
              rw [abs_of_nonneg hti.1] at hd
              linarith only [(abs_le.mp hd).2])
        simpa [hf0] using hm ⟨le_rfl, hsn⟩ ⟨hsn, le_rfl⟩ hsn
      have h2 : 0 ≤ (M / 2) * s ^ 2 + f s := by
        have hm : MonotoneOn (fun u => (M / 2) * u ^ 2 + f u) (Icc 0 s) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
            (fun t ht => (hlo t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hlo t (interior_subset ht)).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              have hti := interior_subset ht
              rw [(hlo t hti).deriv]
              have hd := hd1_bd t ⟨h0.1.trans hti.1, hti.2.trans hs.2⟩
              rw [abs_of_nonneg hti.1] at hd
              linarith only [(abs_le.mp hd).1])
        simpa [hf0] using hm ⟨le_rfl, hsn⟩ ⟨hsn, le_rfl⟩ hsn
      exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩
    · intro hsn
      have hhi : ∀ t ∈ Icc s (0 : ℝ), HasDerivAt (fun u => (M / 2) * u ^ 2 - f u) (M * t - deriv f t) t :=
        fun t ht => ((hasDerivAt_pow 2 t).const_mul (M / 2) |>.congr_deriv (by ring)).sub
          (hdf t ⟨hs.1.trans ht.1, ht.2.trans h0.2⟩).hasDerivAt
      have hlo : ∀ t ∈ Icc s (0 : ℝ), HasDerivAt (fun u => (M / 2) * u ^ 2 + f u) (M * t + deriv f t) t :=
        fun t ht => ((hasDerivAt_pow 2 t).const_mul (M / 2) |>.congr_deriv (by ring)).add
          (hdf t ⟨hs.1.trans ht.1, ht.2.trans h0.2⟩).hasDerivAt
      have h1 : 0 ≤ (M / 2) * s ^ 2 - f s := by
        have hm : AntitoneOn (fun u => (M / 2) * u ^ 2 - f u) (Icc s 0) :=
          antitoneOn_of_deriv_nonpos (convex_Icc s 0)
            (fun t ht => (hhi t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hhi t (interior_subset ht)).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              have hti := interior_subset ht
              rw [(hhi t hti).deriv]
              have hd := hd1_bd t ⟨hs.1.trans hti.1, hti.2.trans h0.2⟩
              rw [abs_of_nonpos hti.2] at hd
              linarith only [(abs_le.mp hd).1])
        simpa [hf0] using hm ⟨le_rfl, hsn⟩ ⟨hsn, le_rfl⟩ hsn
      have h2 : 0 ≤ (M / 2) * s ^ 2 + f s := by
        have hm : AntitoneOn (fun u => (M / 2) * u ^ 2 + f u) (Icc s 0) :=
          antitoneOn_of_deriv_nonpos (convex_Icc s 0)
            (fun t ht => (hlo t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hlo t (interior_subset ht)).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              have hti := interior_subset ht
              rw [(hlo t hti).deriv]
              have hd := hd1_bd t ⟨hs.1.trans hti.1, hti.2.trans h0.2⟩
              rw [abs_of_nonpos hti.2] at hd
              linarith only [(abs_le.mp hd).2])
        simpa [hf0] using hm ⟨le_rfl, hsn⟩ ⟨hsn, le_rfl⟩ hsn
      exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩
  rcases le_total 0 x with h | h
  · exact (haux x hx).1 h
  · exact (haux x hx).2 h

/-- Simpler `taylor1_rem2` taking `ContDiffOn ℝ 2 f U` directly on an open neighborhood `U`. -/
lemma taylor1_rem2_open {f : ℝ → ℝ} {U : Set ℝ} {a b M x : ℝ}
    (hUo : IsOpen U) (hsub : Icc a b ⊆ U) (h0 : (0 : ℝ) ∈ Icc a b) (hx : x ∈ Icc a b) (hM : 0 ≤ M)
    (hfU : ContDiffOn ℝ 2 f U) (hf0 : f 0 = 0) (hf1 : deriv f 0 = 0)
    (hb2 : ∀ t ∈ Icc a b, |deriv (deriv f) t| ≤ M) :
    |f x| ≤ (M / 2) * x ^ 2 :=
  taylor1_rem2 h0 hx hM (hfU.mono hsub) ⟨U, hUo, hsub, hfU⟩ hf0 hf1 hb2

/-- Joint smoothness of partial derivative in the second (`ℝ`) factor on an open set. -/
lemma contDiffOn_deriv_snd {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℕ} {f : P × ℝ → ℝ} {U : Set (P × ℝ)} (hUo : IsOpen U)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) :
    ContDiffOn ℝ (m : ℕ) (fun q : P × ℝ => deriv (fun x => f (q.1, x)) q.2) U := by
  have hfd : ContDiffOn ℝ (m : ℕ) (fun q : P × ℝ => fderiv ℝ f q (0, 1)) U :=
    (hf.fderiv_of_isOpen hUo (by norm_cast)).clm_apply contDiffOn_const
  refine hfd.congr fun q hq => ?_
  have hd := ((hf.contDiffAt (hUo.mem_nhds hq)).differentiableAt (by positivity)).hasFDerivAt
  have h1 := hd.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
  exact h1.deriv

/-- Joint smoothness of partial derivative in the middle (`ℝ`) factor on an open set. -/
lemma contDiffOn_deriv_mid {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℕ} {f : P × ℝ × ℝ → ℝ} {U : Set (P × ℝ × ℝ)} (hUo : IsOpen U)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) :
    ContDiffOn ℝ (m : ℕ) (fun q : P × ℝ × ℝ => deriv (fun ε => f (q.1, ε, q.2.2)) q.2.1) U := by
  let swap : (P × ℝ) × ℝ → P × ℝ × ℝ := fun r => (r.1.1, r.2, r.1.2)
  have hswap : ContDiff ℝ ∞ swap :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  let swap_inv : P × ℝ × ℝ → (P × ℝ) × ℝ := fun q => ((q.1, q.2.2), q.2.1)
  have hswap_inv : ContDiff ℝ ∞ swap_inv :=
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).prodMk (contDiff_fst.comp contDiff_snd)
  have hVo : IsOpen (swap ⁻¹' U) := hUo.preimage hswap.continuous
  have hg : ContDiffOn ℝ (m + 1 : ℕ) (f ∘ swap) (swap ⁻¹' U) :=
    hf.comp (hswap.of_le (by simp)).contDiffOn (fun _ h => h)
  have hdg := contDiffOn_deriv_snd hVo hg
  exact (hdg.comp (hswap_inv.of_le (by simp)).contDiffOn (fun q hq => by
    change (q.1, q.2.1, q.2.2) ∈ U; exact hq))

/-- Joint smoothness of partial derivative in the last (`ℝ`) factor of `P × ℝ × ℝ → ℝ`. -/
lemma contDiffOn_deriv_last {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℕ} {f : P × ℝ × ℝ → ℝ} {U : Set (P × ℝ × ℝ)} (hUo : IsOpen U)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) :
    ContDiffOn ℝ (m : ℕ) (fun q : P × ℝ × ℝ => deriv (fun x => f (q.1, q.2.1, x)) q.2.2) U := by
  let re : (P × ℝ) × ℝ → P × ℝ × ℝ := fun r => (r.1.1, r.1.2, r.2)
  have hre : ContDiff ℝ ∞ re :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  let re_inv : P × ℝ × ℝ → (P × ℝ) × ℝ := fun q => ((q.1, q.2.1), q.2.2)
  have hre_inv : ContDiff ℝ ∞ re_inv :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  have hVo : IsOpen (re ⁻¹' U) := hUo.preimage hre.continuous
  have hg : ContDiffOn ℝ (m + 1 : ℕ) (f ∘ re) (re ⁻¹' U) :=
    hf.comp (hre.of_le (by simp)).contDiffOn (fun _ h => h)
  exact (contDiffOn_deriv_snd hVo hg).comp (hre_inv.of_le (by simp)).contDiffOn (fun _ h => h)

/-! ### 2. Smooth 1D Taylor helpers (clean, zero-sorry version) -/

/-- General 1D Taylor bound at order `2` with arbitrary `f 0, f' 0`:
`|f x - f 0 - deriv f 0 * x| ≤ (M / 2) * x ^ 2`. -/
lemma taylor1_aff_rem2 {f : ℝ → ℝ} {U : Set ℝ} {a b M x : ℝ}
    (hUo : IsOpen U) (hsub : Icc a b ⊆ U) (h0 : (0 : ℝ) ∈ Icc a b) (hx : x ∈ Icc a b) (hM : 0 ≤ M)
    (hfU : ContDiffOn ℝ 2 f U)
    (hb2 : ∀ t ∈ Icc a b, |deriv (deriv f) t| ≤ M) :
    |f x - f 0 - deriv f 0 * x| ≤ (M / 2) * x ^ 2 := by
  let g : ℝ → ℝ := fun t => f t - f 0 - deriv f 0 * t
  have hgU : ContDiffOn ℝ 2 g U :=
    (hfU.sub contDiffOn_const).sub (contDiffOn_const.mul contDiffOn_id)
  have hdg : ∀ t ∈ U, deriv g t = deriv f t - deriv f 0 := fun t ht => by
    have hd := ((hfU.contDiffAt (hUo.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    exact (((hd.sub_const (f 0)).sub ((hasDerivAt_id' t).const_mul (deriv f 0))).congr_deriv (by ring)).deriv
  have hd2g : ∀ t ∈ U, deriv (deriv g) t = deriv (deriv f) t := fun t ht => by
    have hev : deriv g =ᶠ[𝓝 t] fun s => deriv f s - deriv f 0 :=
      Filter.eventually_of_mem (hUo.mem_nhds ht) hdg
    rw [hev.deriv_eq, deriv_sub_const]
  exact taylor1_rem2_open hUo hsub h0 hx hM hgU
    (by simp [g])
    (by rw [hdg 0 (hsub h0), sub_self])
    (fun t ht => by rw [hd2g t (hsub ht)]; exact hb2 t ht)

/-- General 1D Taylor bound at order `3` with arbitrary `f 0, f' 0, f'' 0`:
`|f x - f 0 - f' 0 * x - (f'' 0 / 2) * x ^ 2| ≤ (M / 6) * |x| ^ 3`. -/
lemma taylor1_quad_rem3 {f : ℝ → ℝ} {U : Set ℝ} {a b M x : ℝ}
    (hUo : IsOpen U) (hsub : Icc a b ⊆ U) (h0 : (0 : ℝ) ∈ Icc a b) (hx : x ∈ Icc a b) (hM : 0 ≤ M)
    (hfU : ContDiffOn ℝ 3 f U)
    (hb3 : ∀ t ∈ Icc a b, |deriv (deriv (deriv f)) t| ≤ M) :
    |f x - f 0 - deriv f 0 * x - (deriv (deriv f) 0 / 2) * x ^ 2| ≤ (M / 6) * |x| ^ 3 := by
  let g : ℝ → ℝ := fun t => f t - f 0 - deriv f 0 * t - (deriv (deriv f) 0 / 2) * t ^ 2
  have hgU : ContDiffOn ℝ 3 g U :=
    ((hfU.sub contDiffOn_const).sub (contDiffOn_const.mul contDiffOn_id)).sub
      (contDiffOn_const.mul (contDiffOn_id.pow 2))
  have hdg : ∀ t ∈ U, deriv g t = deriv f t - deriv f 0 - deriv (deriv f) 0 * t := fun t ht => by
    have hd := ((hfU.contDiffAt (hUo.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    have h1 := ((hd.sub_const (f 0)).sub ((hasDerivAt_id' t).const_mul (deriv f 0))).sub
      ((hasDerivAt_pow 2 t).const_mul (deriv (deriv f) 0 / 2))
    exact (h1.congr_deriv (by ring)).deriv
  have hd2g : ∀ t ∈ U, deriv (deriv g) t = deriv (deriv f) t - deriv (deriv f) 0 := fun t ht => by
    have hev : deriv g =ᶠ[𝓝 t] fun s => deriv f s - deriv f 0 - deriv (deriv f) 0 * s :=
      Filter.eventually_of_mem (hUo.mem_nhds ht) hdg
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
      (((hfU.deriv_of_isOpen hUo (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).contDiffAt (hUo.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    exact (((hd1.sub_const _).sub ((hasDerivAt_id' t).const_mul _)).congr_deriv (by ring)).deriv
  have hd3g : ∀ t ∈ U, deriv (deriv (deriv g)) t = deriv (deriv (deriv f)) t := fun t ht => by
    have hev : deriv (deriv g) =ᶠ[𝓝 t] fun s => deriv (deriv f) s - deriv (deriv f) 0 :=
      Filter.eventually_of_mem (hUo.mem_nhds ht) hd2g
    rw [hev.deriv_eq, deriv_sub_const]
  have hg1_bd : ∀ t ∈ Icc a b, |deriv g t| ≤ (M / 2) * t ^ 2 := fun t ht => by
    have h1 := taylor1_aff_rem2 hUo hsub h0 ht hM (hfU.deriv_of_isOpen hUo (by norm_num)) (fun s hs => hb3 s hs)
    rw [hdg t (hsub ht)]; exact h1
  have hdg_cont : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t := fun t ht =>
    (hgU.contDiffAt (hUo.mem_nhds (hsub ht))).differentiableAt (by norm_num)
  have hg0 : g 0 = 0 := by simp [g]
  rcases le_total 0 x with hxn | hxn
  · have hhi : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt (fun u => (M / 6) * u ^ 3 - g u) ((M / 2) * t ^ 2 - deriv g t) t :=
      fun t ht => ((hasDerivAt_pow 3 t).const_mul (M / 6) |>.congr_deriv (by ring)).sub
        (hdg_cont t ⟨h0.1.trans ht.1, ht.2.trans hx.2⟩).hasDerivAt
    have hlo : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt (fun u => (M / 6) * u ^ 3 + g u) ((M / 2) * t ^ 2 + deriv g t) t :=
      fun t ht => ((hasDerivAt_pow 3 t).const_mul (M / 6) |>.congr_deriv (by ring)).add
        (hdg_cont t ⟨h0.1.trans ht.1, ht.2.trans hx.2⟩).hasDerivAt
    have h1 : 0 ≤ (M / 6) * x ^ 3 - g x := by
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht => (hhi t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hhi t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hti := interior_subset ht
          rw [(hhi t hti).deriv]
          linarith only [(abs_le.mp (hg1_bd t ⟨h0.1.trans hti.1, hti.2.trans hx.2⟩)).2])
      have hm0 := hm ⟨le_rfl, hxn⟩ ⟨hxn, le_rfl⟩ hxn
      simp only [hg0, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hm0
      exact hm0
    have h2 : 0 ≤ (M / 6) * x ^ 3 + g x := by
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht => (hlo t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hlo t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hti := interior_subset ht
          rw [(hlo t hti).deriv]
          linarith only [(abs_le.mp (hg1_bd t ⟨h0.1.trans hti.1, hti.2.trans hx.2⟩)).1])
      have hm0 := hm ⟨le_rfl, hxn⟩ ⟨hxn, le_rfl⟩ hxn
      simp only [hg0, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hm0
      exact hm0
    rw [abs_of_nonneg hxn]
    change |g x| ≤ _
    exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩
  · have hhi : ∀ t ∈ Icc x (0 : ℝ), HasDerivAt (fun u => -(M / 6) * u ^ 3 - g u) (-(M / 2) * t ^ 2 - deriv g t) t :=
      fun t ht => ((hasDerivAt_pow 3 t).const_mul (-(M / 6)) |>.congr_deriv (by ring)).sub
        (hdg_cont t ⟨hx.1.trans ht.1, ht.2.trans h0.2⟩).hasDerivAt
    have hlo : ∀ t ∈ Icc x (0 : ℝ), HasDerivAt (fun u => -(M / 6) * u ^ 3 + g u) (-(M / 2) * t ^ 2 + deriv g t) t :=
      fun t ht => ((hasDerivAt_pow 3 t).const_mul (-(M / 6)) |>.congr_deriv (by ring)).add
        (hdg_cont t ⟨hx.1.trans ht.1, ht.2.trans h0.2⟩).hasDerivAt
    have h1 : 0 ≤ -(M / 6) * x ^ 3 - g x := by
      have hm := antitoneOn_of_deriv_nonpos (convex_Icc x 0)
        (fun t ht => (hhi t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hhi t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hti := interior_subset ht
          rw [(hhi t hti).deriv]
          linarith only [(abs_le.mp (hg1_bd t ⟨hx.1.trans hti.1, hti.2.trans h0.2⟩)).1])
      have hm0 := hm ⟨le_rfl, hxn⟩ ⟨hxn, le_rfl⟩ hxn
      simp only [hg0, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hm0
      exact hm0
    have h2 : 0 ≤ -(M / 6) * x ^ 3 + g x := by
      have hm := antitoneOn_of_deriv_nonpos (convex_Icc x 0)
        (fun t ht => (hlo t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hlo t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hti := interior_subset ht
          rw [(hlo t hti).deriv]
          linarith only [(abs_le.mp (hg1_bd t ⟨hx.1.trans hti.1, hti.2.trans h0.2⟩)).2])
      have hm0 := hm ⟨le_rfl, hxn⟩ ⟨hxn, le_rfl⟩ hxn
      simp only [hg0, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hm0
      exact hm0
    rw [abs_of_nonpos hxn, show (M / 6) * (-x) ^ 3 = -(M / 6) * x ^ 3 by ring]
    change |g x| ≤ _
    exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩

/-! ### 3. `C⁵` regularity of `k_loc, l_loc, u0` and `N = 2` trial polynomial -/

section TrialPoly

variable {Λ E : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d : Data Λ E} {μ₀ : Λ}

lemma k_loc_cd (A : AdaptedLocalData d μ₀) : ContDiffOn ℝ (5 : ℕ) A.k_loc (ball μ₀ A.δ_a) := by
  intro μ hμ
  have hdisc_eq : ∀ μ' ∈ ball μ₀ A.δ_a,
      A.aCoef μ' ^ 2 - 4 * e (A.a μ') * v (A.a μ') = (A.k_loc μ' - A.l_loc μ') ^ 2 := fun μ' hμ' => by
    have hp := A.kl_prod μ' hμ'
    dsimp only [AdaptedLocalData.aCoef]; nlinarith only [hp]
  have hdisc_pos : 0 < A.aCoef μ ^ 2 - 4 * e (A.a μ) * v (A.a μ) := by
    rw [hdisc_eq μ hμ]; exact sq_pos_of_pos (sub_pos.mpr (A.l_lt_k μ hμ))
  have ha := A.aCoef_cd.contDiffAt (isOpen_ball.mem_nhds hμ)
  have he := A.e_cd.contDiffAt (isOpen_ball.mem_nhds hμ)
  have hv := (A.v_cd.contDiffAt (isOpen_ball.mem_nhds hμ)).of_le (by norm_num : ((5 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))
  have hdisc_cd : ContDiffAt ℝ (5 : ℕ) (fun μ' => A.aCoef μ' ^ 2 - 4 * e (A.a μ') * v (A.a μ')) μ :=
    (ha.pow 2).sub ((contDiffAt_const.mul he).mul hv)
  have hsqrt_cd : ContDiffAt ℝ (5 : ℕ) (fun μ' => Real.sqrt (A.aCoef μ' ^ 2 - 4 * e (A.a μ') * v (A.a μ'))) μ :=
    ((Real.contDiffAt_sqrt hdisc_pos.ne').of_le (by simp : ((5 : ℕ) : WithTop ℕ∞) ≤ ∞)).comp μ hdisc_cd
  have hkl_cd := (ha.add hsqrt_cd).div_const 2
  refine (hkl_cd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hμ) fun μ' hμ' => ?_)).contDiffWithinAt
  dsimp only
  rw [hdisc_eq μ' hμ', Real.sqrt_sq (sub_pos.mpr (A.l_lt_k μ' hμ')).le]
  dsimp only [AdaptedLocalData.aCoef]; ring

lemma l_loc_cd (A : AdaptedLocalData d μ₀) : ContDiffOn ℝ (5 : ℕ) A.l_loc (ball μ₀ A.δ_a) := by
  have heq : ∀ μ, A.l_loc μ = A.aCoef μ - A.k_loc μ := fun μ => by
    dsimp only [AdaptedLocalData.aCoef]; ring
  exact (A.aCoef_cd.sub (k_loc_cd A)).congr fun μ _ => heq μ

lemma u0_cd (A : AdaptedLocalData d μ₀) : ContDiffOn ℝ (5 : ℕ) A.u0 (ball μ₀ A.δ_a) := fun μ hμ =>
  (((A.v_cd.contDiffAt (isOpen_ball.mem_nhds hμ)).of_le (by norm_num : ((5 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).div
    ((k_loc_cd A).contDiffAt (isOpen_ball.mem_nhds hμ)) (A.k_pos μ hμ).ne').contDiffWithinAt

/-- Coefficient `c₁` of `x` in `g(μ, 0, x, u₀ x, k) - u₀ p(μ, 0, x, u₀ x, k)`. -/
def c1_tr (A : AdaptedLocalData d μ₀) (μ : Λ) : ℝ :=
  deriv (fun x => A.gFwd μ 0 (x, A.u0 μ * x, A.k_loc μ) - A.u0 μ * A.pFwd μ 0 (x, A.u0 μ * x, A.k_loc μ)) 0

/-- Coefficient `q₂₀` of `x²` in `q(μ, 0, x, u₀ x, k)`. -/
def q20_tr (A : AdaptedLocalData d μ₀) (μ : Λ) : ℝ :=
  (1 / 2) * deriv (deriv (fun x => A.qFwd μ 0 (x, A.u0 μ * x, A.k_loc μ))) 0

/-- Coefficient `q₀₁` of `ε` in `q(μ, ε, 0, 0, k)`. -/
def q01_tr (A : AdaptedLocalData d μ₀) (μ : Λ) : ℝ :=
  deriv (fun ε => A.qFwd μ ε (0, 0, A.k_loc μ)) 0

/-- `N = 2` trial coefficients `(A₁, B₂, B₀)` with denominator `2 k - l = k + (k - l) > 0`. -/
def A1_tr (A : AdaptedLocalData d μ₀) (μ : Λ) : ℝ :=
  (-2 * A.k_loc μ * q20_tr A μ - e (A.a μ) * c1_tr A μ) / (2 * A.k_loc μ - A.l_loc μ)

def B2_tr (A : AdaptedLocalData d μ₀) (μ : Λ) : ℝ :=
  (-q20_tr A μ - A1_tr A μ) / e (A.a μ)

def B0_tr (A : AdaptedLocalData d μ₀) (μ : Λ) : ℝ :=
  (A.k_loc μ * A1_tr A μ - q01_tr A μ) / e (A.a μ)

/-- `N = 2` polynomial trial graph `χ_tr(μ, x, ε) = u₀ x + B₂ x² + B₀ ε`, `ψ_tr(μ, x) = k + A₁ x`. -/
def χ_tr (A : AdaptedLocalData d μ₀) (μ : Λ) (x ε : ℝ) : ℝ :=
  A.u0 μ * x + B2_tr A μ * x ^ 2 + B0_tr A μ * ε

def ψ_tr (A : AdaptedLocalData d μ₀) (μ : Λ) (x : ℝ) : ℝ :=
  A.k_loc μ + A1_tr A μ * x

lemma c1_tr_cd (A : AdaptedLocalData d μ₀) : ContDiffOn ℝ (4 : ℕ) (c1_tr A) (ball μ₀ A.δ_a) := by
  let U : Set (Λ × ℝ) := {q | q.1 ∈ ball μ₀ A.δ_a ∧ (q.1, (0 : ℝ), (q.2, A.u0 q.1 * q.2, A.k_loc q.1)) ∈ A.heightDom}
  have harg_cd : ContDiffOn ℝ (5 : ℕ) (fun q : Λ × ℝ => (q.1, (0 : ℝ), (q.2, A.u0 q.1 * q.2, A.k_loc q.1)))
      (ball μ₀ A.δ_a ×ˢ univ) := fun q hq => by
    have hu := ((u0_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).comp q contDiffAt_fst
    have hk := ((k_loc_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).comp q contDiffAt_fst
    exact (contDiffAt_fst.prodMk (contDiffAt_const.prodMk (contDiffAt_snd.prodMk ((hu.mul contDiffAt_snd).prodMk hk)))).contDiffWithinAt
  have hUo : IsOpen U := by
    have heq : U = (ball μ₀ A.δ_a ×ˢ univ) ∩ (fun q : Λ × ℝ => (q.1, (0 : ℝ), (q.2, A.u0 q.1 * q.2, A.k_loc q.1))) ⁻¹' A.heightDom := by
      ext q; simp [U]
    rw [heq]; exact harg_cd.continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ) A.isOpen_heightDom
  have hfn : ContDiffOn ℝ (5 : ℕ)
      (fun q : Λ × ℝ => A.gFwd q.1 0 (q.2, A.u0 q.1 * q.2, A.k_loc q.1) -
        A.u0 q.1 * A.pFwd q.1 0 (q.2, A.u0 q.1 * q.2, A.k_loc q.1)) U := fun q hq => by
    have hga := (A.gFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hq.2)).of_le (by norm_num : ((5 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))
    have hpa := (A.pFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hq.2)).of_le (by norm_num : ((5 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))
    have ha := harg_cd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hq.1, trivial⟩)
    have hu := ((u0_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).comp q contDiffAt_fst
    exact ((hga.comp q ha).sub (hu.mul (hpa.comp q ha))).contDiffWithinAt
  have hd := contDiffOn_deriv_snd (m := 4) hUo hfn
  intro μ hμ
  have h0 : (μ, (0 : ℝ)) ∈ U := ⟨hμ, hμ, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, by
    rw [show fromHeight (A.a μ) 0 (0, A.u0 μ * 0, A.k_loc μ) = 0 by simp [fromHeight]]
    exact mem_ball_self A.hr_box⟩
  exact ((hd.contDiffAt (hUo.mem_nhds h0)).comp μ (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt

lemma q20_tr_cd (A : AdaptedLocalData d μ₀) : ContDiffOn ℝ (3 : ℕ) (q20_tr A) (ball μ₀ A.δ_a) := by
  let U : Set (Λ × ℝ) := {q | q.1 ∈ ball μ₀ A.δ_a ∧ (q.1, (0 : ℝ), (q.2, A.u0 q.1 * q.2, A.k_loc q.1)) ∈ A.heightDom}
  have harg_cd : ContDiffOn ℝ (5 : ℕ) (fun q : Λ × ℝ => (q.1, (0 : ℝ), (q.2, A.u0 q.1 * q.2, A.k_loc q.1)))
      (ball μ₀ A.δ_a ×ˢ univ) := fun q hq => by
    have hu := ((u0_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).comp q contDiffAt_fst
    have hk := ((k_loc_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).comp q contDiffAt_fst
    exact (contDiffAt_fst.prodMk (contDiffAt_const.prodMk (contDiffAt_snd.prodMk ((hu.mul contDiffAt_snd).prodMk hk)))).contDiffWithinAt
  have hUo : IsOpen U := by
    have heq : U = (ball μ₀ A.δ_a ×ˢ univ) ∩ (fun q : Λ × ℝ => (q.1, (0 : ℝ), (q.2, A.u0 q.1 * q.2, A.k_loc q.1))) ⁻¹' A.heightDom := by
      ext q; simp [U]
    rw [heq]; exact harg_cd.continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ) A.isOpen_heightDom
  have hfn : ContDiffOn ℝ (5 : ℕ)
      (fun q : Λ × ℝ => A.qFwd q.1 0 (q.2, A.u0 q.1 * q.2, A.k_loc q.1)) U := fun q hq => by
    have hqa := (A.qFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hq.2)).of_le (by norm_num : ((5 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))
    have ha := harg_cd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hq.1, trivial⟩)
    exact (hqa.comp q ha).contDiffWithinAt
  have hd1 := contDiffOn_deriv_snd (m := 4) hUo hfn
  have hd2 := contDiffOn_deriv_snd (m := 3) hUo hd1
  intro μ hμ
  have h0 : (μ, (0 : ℝ)) ∈ U := ⟨hμ, hμ, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, by
    rw [show fromHeight (A.a μ) 0 (0, A.u0 μ * 0, A.k_loc μ) = 0 by simp [fromHeight]]
    exact mem_ball_self A.hr_box⟩
  exact (contDiffAt_const.mul ((hd2.contDiffAt (hUo.mem_nhds h0)).comp μ (contDiffAt_id.prodMk contDiffAt_const))).contDiffWithinAt

lemma q01_tr_cd (A : AdaptedLocalData d μ₀) : ContDiffOn ℝ (4 : ℕ) (q01_tr A) (ball μ₀ A.δ_a) := by
  let U : Set (Λ × ℝ) := {q | q.1 ∈ ball μ₀ A.δ_a ∧ (q.1, q.2, (0, 0, A.k_loc q.1)) ∈ A.heightDom}
  have harg_cd : ContDiffOn ℝ (5 : ℕ) (fun q : Λ × ℝ => (q.1, q.2, ((0 : ℝ), (0 : ℝ), A.k_loc q.1)))
      (ball μ₀ A.δ_a ×ˢ univ) := fun q hq => by
    have hk := ((k_loc_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).comp q contDiffAt_fst
    exact (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk hk)))).contDiffWithinAt
  have hUo : IsOpen U := by
    have heq : U = (ball μ₀ A.δ_a ×ˢ univ) ∩ (fun q : Λ × ℝ => (q.1, q.2, ((0 : ℝ), (0 : ℝ), A.k_loc q.1))) ⁻¹' A.heightDom := by
      ext q; simp [U]
    rw [heq]; exact harg_cd.continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ) A.isOpen_heightDom
  have hfn : ContDiffOn ℝ (5 : ℕ) (fun q : Λ × ℝ => A.qFwd q.1 q.2 (0, 0, A.k_loc q.1)) U := fun q hq => by
    have hqa := (A.qFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hq.2)).of_le (by norm_num : ((5 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))
    have ha := harg_cd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hq.1, trivial⟩)
    exact (hqa.comp q ha).contDiffWithinAt
  have hd := contDiffOn_deriv_snd (m := 4) hUo hfn
  intro μ hμ
  have h0 : (μ, (0 : ℝ)) ∈ U := ⟨hμ, hμ, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, by
    rw [show fromHeight (A.a μ) 0 (0, 0, A.k_loc μ) = 0 by simp [fromHeight]]
    exact mem_ball_self A.hr_box⟩
  exact ((hd.contDiffAt (hUo.mem_nhds h0)).comp μ (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt

lemma A1_tr_cd (A : AdaptedLocalData d μ₀) : ContDiffOn ℝ (3 : ℕ) (A1_tr A) (ball μ₀ A.δ_a) := fun μ hμ => by
  have hk := ((k_loc_cd A).contDiffAt (isOpen_ball.mem_nhds hμ)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))
  have hl := ((l_loc_cd A).contDiffAt (isOpen_ball.mem_nhds hμ)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))
  have he := (A.e_cd.contDiffAt (isOpen_ball.mem_nhds hμ)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))
  have hc1 := ((c1_tr_cd A).contDiffAt (isOpen_ball.mem_nhds hμ)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (4 : ℕ))
  have hq20 := (q20_tr_cd A).contDiffAt (isOpen_ball.mem_nhds hμ)
  have hden : 2 * A.k_loc μ - A.l_loc μ ≠ 0 := by linarith only [A.k_pos μ hμ, A.l_lt_k μ hμ]
  exact (((((contDiffAt_const.mul hk).mul hq20).sub (he.mul hc1)).div ((contDiffAt_const.mul hk).sub hl) hden)).contDiffWithinAt

lemma B2_tr_cd (A : AdaptedLocalData d μ₀) : ContDiffOn ℝ (3 : ℕ) (B2_tr A) (ball μ₀ A.δ_a) := fun μ hμ => by
  have he := (A.e_cd.contDiffAt (isOpen_ball.mem_nhds hμ)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))
  have hq20 := (q20_tr_cd A).contDiffAt (isOpen_ball.mem_nhds hμ)
  have hA1 := (A1_tr_cd A).contDiffAt (isOpen_ball.mem_nhds hμ)
  exact ((hq20.neg.sub hA1).div he (A.e_ne μ hμ)).contDiffWithinAt

lemma B0_tr_cd (A : AdaptedLocalData d μ₀) : ContDiffOn ℝ (3 : ℕ) (B0_tr A) (ball μ₀ A.δ_a) := fun μ hμ => by
  have hk := ((k_loc_cd A).contDiffAt (isOpen_ball.mem_nhds hμ)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))
  have he := (A.e_cd.contDiffAt (isOpen_ball.mem_nhds hμ)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))
  have hA1 := (A1_tr_cd A).contDiffAt (isOpen_ball.mem_nhds hμ)
  have hq01 := ((q01_tr_cd A).contDiffAt (isOpen_ball.mem_nhds hμ)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (4 : ℕ))
  exact (((hk.mul hA1).sub hq01).div he (A.e_ne μ hμ)).contDiffWithinAt

/-- Exact algebraic cancellation of the `N = 2` trial coefficients. -/
lemma trial_algebra (A : AdaptedLocalData d μ₀) {μ : Λ} (hμ : μ ∈ ball μ₀ A.δ_a) :
    c1_tr A μ - A.u0 μ * A1_tr A μ - 2 * A.k_loc μ * B2_tr A μ = 0 ∧
    q20_tr A μ + e (A.a μ) * B2_tr A μ + A1_tr A μ = 0 ∧
    q01_tr A μ + e (A.a μ) * B0_tr A μ - A.k_loc μ * A1_tr A μ = 0 := by
  have he := A.e_ne μ hμ
  have hden : 2 * A.k_loc μ - A.l_loc μ ≠ 0 := by linarith only [A.k_pos μ hμ, A.l_lt_k μ hμ]
  have heu := A.e_mul_u0 hμ
  have h2 : q20_tr A μ + e (A.a μ) * B2_tr A μ + A1_tr A μ = 0 := by
    dsimp only [B2_tr]; field_simp [he]; ring
  have h3 : q01_tr A μ + e (A.a μ) * B0_tr A μ - A.k_loc μ * A1_tr A μ = 0 := by
    dsimp only [B0_tr]; field_simp [he]; ring
  have h1 : c1_tr A μ - A.u0 μ * A1_tr A μ - 2 * A.k_loc μ * B2_tr A μ = 0 := by
    apply mul_left_cancel₀ he
    rw [mul_zero]
    have hA1 : (2 * A.k_loc μ - A.l_loc μ) * A1_tr A μ = -2 * A.k_loc μ * q20_tr A μ - e (A.a μ) * c1_tr A μ := by
      dsimp only [A1_tr]; field_simp [hden]
    have hB2 : e (A.a μ) * B2_tr A μ = -q20_tr A μ - A1_tr A μ := by
      dsimp only [B2_tr]; field_simp [he]
    calc e (A.a μ) * (c1_tr A μ - A.u0 μ * A1_tr A μ - 2 * A.k_loc μ * B2_tr A μ)
        = e (A.a μ) * c1_tr A μ - (e (A.a μ) * A.u0 μ) * A1_tr A μ - 2 * A.k_loc μ * (e (A.a μ) * B2_tr A μ) := by ring
      _ = e (A.a μ) * c1_tr A μ - A.l_loc μ * A1_tr A μ - 2 * A.k_loc μ * (-q20_tr A μ - A1_tr A μ) := by
            rw [heu, hB2]
      _ = e (A.a μ) * c1_tr A μ + 2 * A.k_loc μ * q20_tr A μ + (2 * A.k_loc μ - A.l_loc μ) * A1_tr A μ := by ring
      _ = 0 := by linarith only [hA1]
  exact ⟨h1, h2, h3⟩

/-- Packaged `N = 2` trial graph, forward/backward defects, and normal `M`-contraction. -/
structure TrialData (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData) where
  δ_tr : ℝ
  d_tr : ℝ
  ξ_tr : ℝ
  r_tr : ℝ
  C_tr : ℝ
  M_tr : ℝ
  hδ_tr : 0 < δ_tr
  hδ_le : δ_tr ≤ I.δ_inv
  hd_tr : 0 < d_tr
  hd_tr_le1 : d_tr ≤ 1
  hξ_tr : 0 < ξ_tr
  hξ_tr_le1 : ξ_tr ≤ 1
  hr_tr : 0 < r_tr
  hr_tr_le : r_tr ≤ I.r_h
  hC_tr : 0 < C_tr
  hM_tr : 0 < M_tr
  coeff_bd : ∀ μ ∈ ball μ₀ δ_tr,
    |A.u0 μ| ≤ M_tr ∧ |A1_tr A μ| ≤ M_tr ∧ |B2_tr A μ| ≤ M_tr ∧ |B0_tr A μ| ≤ M_tr ∧
    A.k_loc μ₀ / 2 ≤ A.k_loc μ ∧ A.k_loc μ ≤ 2 * A.k_loc μ₀
  in_hball : ∀ μ ∈ ball μ₀ δ_tr, ∀ ε ∈ Icc (0 : ℝ) (d_tr ^ 2), ∀ x ∈ Icc (-d_tr) d_tr,
    (x, χ_tr A μ x ε, ψ_tr A μ x) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_tr ∧
    (μ, ε, (x, χ_tr A μ x ε, ψ_tr A μ x)) ∈ A.heightDom
  fwd_p_bd : ∀ μ ∈ ball μ₀ δ_tr, ∀ ε ∈ Ioo (0 : ℝ) (d_tr ^ 2), ∀ x ∈ Icc (-d_tr) d_tr,
    A.k_loc μ / 2 ≤ A.pFwd μ ε (x, χ_tr A μ x ε, ψ_tr A μ x) ∧
    A.pFwd μ ε (x, χ_tr A μ x ε, ψ_tr A μ x) ≤ 2 * A.k_loc μ
  fwd_def : ∀ μ ∈ ball μ₀ δ_tr, ∀ ε ∈ Ioo (0 : ℝ) (d_tr ^ 2), ∀ x ∈ Icc (-d_tr) d_tr,
    let w := (x, χ_tr A μ x ε, ψ_tr A μ x)
    let w' := A.Fh μ ε w
    |w'.2.1 - χ_tr A μ w'.1 ε| ≤ C_tr * ε * (x ^ 2 + ε) ∧
    |w'.2.2 - ψ_tr A μ w'.1| ≤ C_tr * (|x| ^ 3 + |x| * ε + ε ^ 2)
  bwd_def : ∀ μ ∈ ball μ₀ δ_tr, ∀ d ∈ Ioc (0 : ℝ) (d_tr / 2), ∀ ξ ∈ Ioc (0 : ℝ) ξ_tr,
    let ε := d ^ 2 * ξ
    let w := (d, χ_tr A μ d ε, ψ_tr A μ d)
    let w' := I.Gh μ ε w
    |w'.2.1 - χ_tr A μ w'.1 ε| ≤ C_tr * d ^ 4 * ξ ∧
    |w'.2.2 - ψ_tr A μ w'.1| ≤ C_tr * d ^ 3 ∧
    d / 2 ≤ w'.1 ∧ w'.1 ≤ d ∧
    A.k_loc μ / 2 ≤ I.pInv μ ε w ∧ I.pInv μ ε w ≤ 2 * A.k_loc μ
  /-- Normal `M`-contraction on the left (`Fh`, `x = -d < 0`) and right (`Gh`, `x = +d > 0`). -/
  M_contr_L : ∀ μ ∈ ball μ₀ δ_tr, ∀ d ∈ Ioc (0 : ℝ) d_tr, ∀ ξ ∈ Ioc (0 : ℝ) ξ_tr,
    ∀ z M₁ M₂,
      (-d, z, M₁) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_tr →
      (-d, z, M₂) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_tr →
      |(A.Fh μ (d ^ 2 * ξ) (-d, z, M₁)).2.2 - (A.Fh μ (d ^ 2 * ξ) (-d, z, M₂)).2.2| ≤
        (1 - (3 / 4) * d) * |M₁ - M₂|
  M_contr_R : ∀ μ ∈ ball μ₀ δ_tr, ∀ d ∈ Ioc (0 : ℝ) (d_tr / 2), ∀ ξ ∈ Ioc (0 : ℝ) ξ_tr,
    ∀ z M₁ M₂,
      (d, z, M₁) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_tr →
      (d, z, M₂) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_tr →
      I.Gh μ (d ^ 2 * ξ) (d, z, M₁) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_tr →
      I.Gh μ (d ^ 2 * ξ) (d, z, M₂) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_tr →
      |(I.Gh μ (d ^ 2 * ξ) (d, z, M₁)).2.2 - (I.Gh μ (d ^ 2 * ξ) (d, z, M₂)).2.2| ≤
        (1 - (1 / 2) * d) * |M₁ - M₂|

private lemma differentiableAt_deriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (3 : ℕ) f x) : DifferentiableAt ℝ (deriv f) x := by
  have h1 : ContDiffAt ℝ (1 : ℕ) (fun t => fderiv ℝ f t 1) x :=
    ((hf.fderiv_right (m := (2 : ℕ)) (by norm_num)).of_le (by norm_num)).clm_apply contDiffAt_const
  exact (h1.differentiableAt (by norm_num)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => rfl)

private lemma values_contDiffAt (A : AdaptedLocalData d μ₀) {μ : Λ} (hμ : μ ∈ ball μ₀ A.δ_a) :
    ContDiffAt ℝ (3 : ℕ) (values (A.a μ)) 0 := by
  have hlay : ContDiffAt ℝ (6 : ℕ) layer 0 :=
    (contDiff_fst.prodMk (((contDiff_fst.pow 2).neg.div_const 2).prodMk contDiff_snd)).contDiffAt
  have h0 : layer (0 : Plane) = 0 := by
    refine Prod.ext rfl (Prod.ext ?_ rfl); change -((0 : ℝ) ^ 2) / 2 = 0; norm_num
  have hc := A.coeff_cd.contDiffAt ((isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)).mem_nhds
    (show (μ, (0 : ℝ), (0 : Three)) ∈ ball μ₀ A.δ_a ×ˢ (Ioo (-A.ε_a) A.ε_a ×ˢ ball (0 : Three) A.r_box) from
      ⟨hμ, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, mem_ball_self A.hr_box⟩))
  have hcat : ContDiffAt ℝ (6 : ℕ) (fun q : Λ × ℝ × Three => (A.a q.1).coeff q.2.1 q.2.2) (μ, 0, layer 0) :=
    h0.symm ▸ hc
  have harg : ContDiffAt ℝ (6 : ℕ) (fun p : Plane => (μ, (0 : ℝ), layer p)) 0 :=
    (contDiffAt_const (c := μ)).prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk hlay)
  exact (hcat.comp (g := fun q : Λ × ℝ × Three => (A.a q.1).coeff q.2.1 q.2.2) (0 : Plane) harg).of_le (by norm_num)

private lemma trial_D1_vanishing (A : AdaptedLocalData d μ₀) {μ : Λ} (hμ : μ ∈ ball μ₀ A.δ_a) :
    let D1 : ℝ → ℝ → ℝ := fun ε x =>
      let w := (x, χ_tr A μ x ε, ψ_tr A μ x)
      let p := A.pFwd μ ε w
      A.gFwd μ ε w - (A.u0 μ + 2 * B2_tr A μ * x) * p - B2_tr A μ * ε * p ^ 2
    D1 0 0 = 0 ∧ deriv (D1 0) 0 = 0 := by
  intro D1
  have hmem0 : (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ)) ∈ A.heightDom := by
    refine ⟨hμ, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, ?_⟩
    rw [show fromHeight (A.a μ) 0 (0, 0, A.k_loc μ) = 0 by simp [fromHeight]]
    exact mem_ball_self A.hr_box
  have hp_d : DifferentiableAt ℝ (fun w : Three => A.pFwd μ 0 w) (0, 0, A.k_loc μ) :=
    ((A.pFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hmem0)).comp
      (g := fun p : Λ × ℝ × Three => A.pFwd p.1 p.2.1 p.2.2) ((0 : ℝ), (0 : ℝ), A.k_loc μ)
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by norm_num)
  have hg_d : DifferentiableAt ℝ (fun w : Three => A.gFwd μ 0 w) (0, 0, A.k_loc μ) :=
    ((A.gFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hmem0)).comp
      (g := fun p : Λ × ℝ × Three => A.gFwd p.1 p.2.1 p.2.2) ((0 : ℝ), (0 : ℝ), A.k_loc μ)
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by norm_num)
  have hγM : HasDerivAt (fun M : ℝ => ((0 : ℝ), (0 : ℝ), M)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) (A.k_loc μ) :=
    (hasDerivAt_const (A.k_loc μ) (0 : ℝ)).prodMk ((hasDerivAt_const (A.k_loc μ) (0 : ℝ)).prodMk (hasDerivAt_id' (A.k_loc μ)))
  have hp_dM : fderiv ℝ (fun w : Three => A.pFwd μ 0 w) (0, 0, A.k_loc μ) (0, 0, 1) = 1 :=
    ((hp_d.hasFDerivAt.comp_hasDerivAt (A.k_loc μ) hγM).congr_of_eventuallyEq
      (Eventually.of_forall fun M => (A.pFwd_zero μ M).symm)).unique (hasDerivAt_id' (A.k_loc μ))
  have hg_dM : fderiv ℝ (fun w : Three => A.gFwd μ 0 w) (0, 0, A.k_loc μ) (0, 0, 1) = 0 :=
    ((hg_d.hasFDerivAt.comp_hasDerivAt (A.k_loc μ) hγM).congr_of_eventuallyEq
      (Eventually.of_forall fun M => (A.gFwd_zero μ M).symm)).unique (hasDerivAt_const (A.k_loc μ) (v (A.a μ)))
  have hD1_0 : D1 0 0 = 0 := by
    have hχ0 : χ_tr A μ 0 0 = 0 := by simp [χ_tr]
    have hψ0 : ψ_tr A μ 0 = A.k_loc μ := by simp [ψ_tr]
    dsimp only [D1]; rw [hχ0, hψ0, A.gFwd_zero μ (A.k_loc μ), A.pFwd_zero μ (A.k_loc μ)]; linarith only [A.u0_mul_k hμ]
  have hD1_1 : deriv (D1 0) 0 = 0 := by
    let w0 : ℝ → Three := fun x => (x, A.u0 μ * x, A.k_loc μ)
    let wt : ℝ → Three := fun x => (x, χ_tr A μ x 0, ψ_tr A μ x)
    have hw0_d : HasDerivAt w0 (1, A.u0 μ, 0) 0 :=
      (hasDerivAt_id' 0).prodMk ((((hasDerivAt_id' 0).const_mul (A.u0 μ)).congr_deriv (mul_one _)).prodMk (hasDerivAt_const 0 _))
    have hχd : HasDerivAt (fun x => χ_tr A μ x 0) (A.u0 μ) 0 :=
      ((((hasDerivAt_id' 0).const_mul (A.u0 μ)).add ((hasDerivAt_pow 2 0).const_mul (B2_tr A μ))).add_const
        (B0_tr A μ * 0)).congr_deriv (by ring)
    have hψd : HasDerivAt (fun x => ψ_tr A μ x) (A1_tr A μ) 0 :=
      (((hasDerivAt_id' 0).const_mul (A1_tr A μ)).const_add (A.k_loc μ)).congr_deriv (by ring)
    have hwt_d : HasDerivAt wt (1, A.u0 μ, A1_tr A μ) 0 := (hasDerivAt_id' 0).prodMk (hχd.prodMk hψd)
    have h0_eq : w0 0 = (0, 0, A.k_loc μ) := by simp [w0]
    have ht_eq : wt 0 = (0, 0, A.k_loc μ) := by simp [wt, χ_tr, ψ_tr]
    have hc1_eq : c1_tr A μ = fderiv ℝ (fun w => A.gFwd μ 0 w) (0, 0, A.k_loc μ) (1, A.u0 μ, 0) -
        A.u0 μ * fderiv ℝ (fun w => A.pFwd μ 0 w) (0, 0, A.k_loc μ) (1, A.u0 μ, 0) := by
      have h1 := ((h0_eq.symm ▸ hg_d.hasFDerivAt).comp_hasDerivAt 0 hw0_d).sub
        (((h0_eq.symm ▸ hp_d.hasFDerivAt).comp_hasDerivAt 0 hw0_d).const_mul (A.u0 μ))
      have hd := h1.deriv
      change deriv (fun x => A.gFwd μ 0 (w0 x) - A.u0 μ * A.pFwd μ 0 (w0 x)) 0 = _ at hd
      rw [h0_eq] at hd; exact hd
    have hsp : ((1 : ℝ), A.u0 μ, A1_tr A μ) = (1, A.u0 μ, 0) + A1_tr A μ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hgp_d : HasDerivAt (fun x => A.gFwd μ 0 (wt x) - A.u0 μ * A.pFwd μ 0 (wt x))
        (c1_tr A μ - A.u0 μ * A1_tr A μ) 0 := by
      have h1 := ((ht_eq.symm ▸ hg_d.hasFDerivAt).comp_hasDerivAt 0 hwt_d).sub
        (((ht_eq.symm ▸ hp_d.hasFDerivAt).comp_hasDerivAt 0 hwt_d).const_mul (A.u0 μ))
      refine h1.congr_deriv ?_
      rw [ht_eq, hsp, map_add, map_add, map_smul, map_smul, hg_dM, hp_dM, smul_eq_mul, smul_eq_mul]
      linarith only [hc1_eq]
    have hlin_d : HasDerivAt (fun x => 2 * B2_tr A μ * x * A.pFwd μ 0 (wt x)) (2 * B2_tr A μ * A.k_loc μ) 0 := by
      have h1 := ((hasDerivAt_id' 0).const_mul (2 * B2_tr A μ)).mul
        ((ht_eq.symm ▸ hp_d.hasFDerivAt).comp_hasDerivAt 0 hwt_d)
      refine h1.congr_deriv ?_
      change 2 * B2_tr A μ * 1 * A.pFwd μ 0 (wt 0) + _ = _
      rw [ht_eq, A.pFwd_zero μ (A.k_loc μ)]; ring
    have hd_all : HasDerivAt (D1 0) (c1_tr A μ - A.u0 μ * A1_tr A μ - 2 * B2_tr A μ * A.k_loc μ) 0 :=
      (hgp_d.sub hlin_d).congr_of_eventuallyEq (Eventually.of_forall fun x => by
        change D1 0 x = (A.gFwd μ 0 (wt x) - A.u0 μ * A.pFwd μ 0 (wt x)) - 2 * B2_tr A μ * x * A.pFwd μ 0 (wt x)
        dsimp only [D1, wt]; ring)
    rw [hd_all.deriv]; linarith only [(trial_algebra A hμ).1]
  exact ⟨hD1_0, hD1_1⟩

private lemma second_deriv_along_quad {G : Plane → ℝ} {u r : ℝ} (hG : ContDiffAt ℝ (3 : ℕ) G 0) :
    let φ : ℝ → ℝ := fun x => G (x, u * x + r * x ^ 2) - G (x, u * x)
    deriv φ 0 = 0 ∧ deriv (deriv φ) 0 = 2 * r * fderiv ℝ G 0 (0, 1) := by
  intro φ
  let γ1 : ℝ → Plane := fun t => (t, u * t + r * t ^ 2)
  let γ0 : ℝ → Plane := fun t => (t, u * t)
  have hγ1 : ∀ x : ℝ, HasDerivAt γ1 (1, u + 2 * r * x) x := fun x =>
    (hasDerivAt_id' x).prodMk ((((hasDerivAt_id' x).const_mul u).add ((hasDerivAt_pow 2 x).const_mul r)).congr_deriv (by ring))
  have hγ0 : ∀ x : ℝ, HasDerivAt γ0 (1, u) x := fun x =>
    (hasDerivAt_id' x).prodMk (((hasDerivAt_id' x).const_mul u).congr_deriv (mul_one _))
  have h01 : γ1 0 = (0 : Plane) := by simp [γ1]
  have h00 : γ0 0 = (0 : Plane) := by simp [γ0]
  have hG_nhd : ∀ᶠ p in 𝓝 (0 : Plane), DifferentiableAt ℝ G p :=
    (hG.eventually (by simp)).mono fun _ hp => hp.differentiableAt (by norm_num)
  have hG_ev : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ G (γ1 x) ∧ DifferentiableAt ℝ G (γ0 x) :=
    ((hγ1 0).continuousAt.tendsto.eventually (h01.symm ▸ hG_nhd)).and
      ((hγ0 0).continuousAt.tendsto.eventually (h00.symm ▸ hG_nhd))
  have hd_ev : deriv φ =ᶠ[𝓝 (0 : ℝ)] fun x =>
      fderiv ℝ G (γ1 x) (1, u + 2 * r * x) - fderiv ℝ G (γ0 x) (1, u) := by
    filter_upwards [hG_ev] with x hx
    exact ((hx.1.hasFDerivAt.comp_hasDerivAt x (hγ1 x)).sub (hx.2.hasFDerivAt.comp_hasDerivAt x (hγ0 x))).deriv
  have h1 : deriv φ 0 = 0 := by rw [hd_ev.self_of_nhds]; simp [h01, h00]
  let DG : Plane → Plane →L[ℝ] ℝ := fderiv ℝ G
  have hDG_d : DifferentiableAt ℝ DG 0 :=
    (hG.fderiv_right (m := (2 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
  have hDF1 : HasFDerivAt DG (fderiv ℝ DG 0) (γ1 0) := by rw [h01]; exact hDG_d.hasFDerivAt
  have hDF0 : HasFDerivAt DG (fderiv ℝ DG 0) (γ0 0) := by rw [h00]; exact hDG_d.hasFDerivAt
  have hv1 : HasDerivAt (fun x : ℝ => ((1 : ℝ), u + 2 * r * x)) (0, 2 * r) 0 :=
    (hasDerivAt_const 0 (1 : ℝ)).prodMk ((((hasDerivAt_id' 0).const_mul (2 * r)).congr_deriv (mul_one _)).const_add u)
  have ht1 := (hDF1.comp_hasDerivAt 0 (hγ1 0)).clm_apply hv1
  have ht2 := (hDF0.comp_hasDerivAt 0 (hγ0 0)).clm_apply (hasDerivAt_const (0 : ℝ) ((1 : ℝ), u))
  have h2 : deriv (deriv φ) 0 = 2 * r * DG 0 (0, 1) := by
    rw [hd_ev.deriv_eq]
    have hd := (ht1.sub ht2).deriv
    change deriv (fun x => fderiv ℝ G (γ1 x) (1, u + 2 * r * x) - fderiv ℝ G (γ0 x) (1, u)) 0 = _ at hd
    rw [hd]
    simp only [h01, h00, mul_zero, add_zero, Function.comp_apply, map_zero]
    have hsc : DG 0 ((0 : ℝ), 2 * r) = 2 * r * DG 0 (0, 1) := by
      have : ((0 : ℝ), 2 * r) = (2 * r) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [this, map_smul, smul_eq_mul]
    have h2 : DG 0 (0, 2 * r) + (fderiv ℝ DG 0 (1, u)) (1, u) - (0 + (fderiv ℝ DG 0 (1, u)) (1, u)) = 2 * r * DG 0 (0, 1) := by
      rw [zero_add, hsc]; ring
    linarith only [h2]
  exact ⟨h1, h2⟩

private lemma trial_D2_x_vanishing (A : AdaptedLocalData d μ₀) {μ : Λ} (hμ : μ ∈ ball μ₀ A.δ_a) :
    let D2 : ℝ → ℝ → ℝ := fun ε x =>
      let w := (x, χ_tr A μ x ε, ψ_tr A μ x)
      A.qFwd μ ε w - ε * A1_tr A μ * A.pFwd μ ε w
    D2 0 0 = 0 ∧ deriv (D2 0) 0 = 0 ∧ deriv (deriv (D2 0)) 0 = 0 := by
  intro D2
  have hmem0 : (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ)) ∈ A.heightDom := by
    refine ⟨hμ, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, ?_⟩
    rw [show fromHeight (A.a μ) 0 (0, 0, A.k_loc μ) = 0 by simp [fromHeight]]
    exact mem_ball_self A.hr_box
  have hD2_0 : D2 0 0 = 0 := by
    have hχ0 : χ_tr A μ 0 0 = 0 := by simp [χ_tr]
    have hψ0 : ψ_tr A μ 0 = A.k_loc μ := by simp [ψ_tr]
    dsimp only [D2]; rw [hχ0, hψ0, A.qFwd_zero μ hμ]; ring
  have hval_cd := values_contDiffAt A hμ
  let f0 : ℝ → ℝ := fun x => A.qFwd μ 0 (x, A.u0 μ * x, A.k_loc μ)
  let f1 : ℝ → ℝ := fun x => (values (A.a μ) (x, A.u0 μ * x + B2_tr A μ * x ^ 2)).2.1 - (values (A.a μ) (x, A.u0 μ * x)).2.1
  let f2 : ℝ → ℝ := fun x => x * ((values (A.a μ) (x, A.u0 μ * x + B2_tr A μ * x ^ 2)).1 - (values (A.a μ) (x, A.u0 μ * x)).1)
  let f3 : ℝ → ℝ := fun x => b x * A1_tr A μ * x ^ 2
  have heq : D2 0 = fun x => f0 x + f1 x + f2 x + f3 x := funext fun x => by
    have h1 := A.qFwd_zero_plane μ (x, A.u0 μ * x + B2_tr A μ * x ^ 2) (A.k_loc μ + A1_tr A μ * x)
    have h2 := A.qFwd_zero_plane μ (x, A.u0 μ * x) (A.k_loc μ)
    have hp_diff : A.pFwd μ 0 (x, A.u0 μ * x + B2_tr A μ * x ^ 2, A.k_loc μ + A1_tr A μ * x) -
        A.pFwd μ 0 (x, A.u0 μ * x, A.k_loc μ) =
        ((values (A.a μ) (x, A.u0 μ * x + B2_tr A μ * x ^ 2)).1 - (values (A.a μ) (x, A.u0 μ * x)).1) +
        b x * (A1_tr A μ * x) := by
      simp only [AdaptedLocalData.pFwd, zero_mul, add_zero, values, fromHeight, layer]; ring
    show A.qFwd μ 0 (x, χ_tr A μ x 0, ψ_tr A μ x) - 0 * A1_tr A μ * A.pFwd μ 0 (x, χ_tr A μ x 0, ψ_tr A μ x) =
      f0 x + f1 x + f2 x + f3 x
    rw [zero_mul, zero_mul, sub_zero]
    have hχ : χ_tr A μ x 0 = A.u0 μ * x + B2_tr A μ * x ^ 2 := by simp [χ_tr]
    have hψ : ψ_tr A μ x = A.k_loc μ + A1_tr A μ * x := rfl
    rw [hχ, hψ]
    change A.qFwd μ 0 (x, A.u0 μ * x + B2_tr A μ * x ^ 2, A.k_loc μ + A1_tr A μ * x) =
      A.qFwd μ 0 (x, A.u0 μ * x, A.k_loc μ) + f1 x + f2 x + f3 x
    rw [h1, h2]
    dsimp only [f1, f2, f3]
    linear_combination x * hp_diff
  have hf1_d : deriv f1 0 = 0 ∧ deriv (deriv f1) 0 = 2 * e (A.a μ) * B2_tr A μ := by
    have h := second_deriv_along_quad (u := A.u0 μ) (r := B2_tr A μ) hval_cd.snd.fst
    exact ⟨h.1, h.2.trans (by dsimp [e]; ring)⟩
  have hγ1_cd : ContDiffAt ℝ (3 : ℕ) (fun x : ℝ => (x, A.u0 μ * x + B2_tr A μ * x ^ 2)) 0 :=
    contDiffAt_id.prodMk ((contDiffAt_const.mul contDiffAt_id).add (contDiffAt_const.mul (contDiffAt_id.pow 2)))
  have hγ0_cd : ContDiffAt ℝ (3 : ℕ) (fun x : ℝ => (x, A.u0 μ * x)) 0 :=
    contDiffAt_id.prodMk (contDiffAt_const.mul contDiffAt_id)
  have h01 : ((0 : ℝ), A.u0 μ * 0 + B2_tr A μ * 0 ^ 2) = (0 : Plane) := by simp
  have h00 : ((0 : ℝ), A.u0 μ * 0) = (0 : Plane) := by simp
  have hf2_d : deriv f2 0 = 0 ∧ deriv (deriv f2) 0 = 0 := by
    let δf : ℝ → ℝ := fun x => (values (A.a μ) (x, A.u0 μ * x + B2_tr A μ * x ^ 2)).1 - (values (A.a μ) (x, A.u0 μ * x)).1
    have hδf_cd : ContDiffAt ℝ (3 : ℕ) δf 0 :=
      ((h01.symm ▸ hval_cd.fst).comp (g := fun p : Plane => (values (A.a μ) p).1) (f := fun x : ℝ => (x, A.u0 μ * x + B2_tr A μ * x ^ 2)) 0 hγ1_cd).sub
        ((h00.symm ▸ hval_cd.fst).comp (g := fun p : Plane => (values (A.a μ) p).1) (f := fun x : ℝ => (x, A.u0 μ * x)) 0 hγ0_cd)
    have hδf0 : δf 0 = 0 := by simp [δf]
    have hδf1 : deriv δf 0 = 0 := (second_deriv_along_quad (u := A.u0 μ) (r := B2_tr A μ) hval_cd.fst).1
    have hd_ev : deriv f2 =ᶠ[𝓝 (0 : ℝ)] fun x => δf x + x * deriv δf x := by
      filter_upwards [hδf_cd.eventually (by simp)] with x hx
      have h1 := (hasDerivAt_id' x).mul (hx.differentiableAt (by norm_num)).hasDerivAt
      exact (h1.congr_deriv (by ring)).deriv
    have h1 : deriv f2 0 = 0 := by rw [hd_ev.self_of_nhds]; dsimp only; rw [hδf0]; ring
    have h2 : deriv (deriv f2) 0 = 0 := by
      rw [hd_ev.deriv_eq]
      have hd1 := (hδf_cd.differentiableAt (by norm_num)).hasDerivAt
      have hd2 := (differentiableAt_deriv_of_contDiffAt hδf_cd).hasDerivAt
      have hd := (hd1.add ((hasDerivAt_id' 0).mul hd2)).deriv
      change deriv (fun x => δf x + x * deriv δf x) 0 = _ at hd
      rw [hd, hδf1]; ring
    exact ⟨h1, h2⟩
  have hf3_d : deriv f3 0 = 0 ∧ deriv (deriv f3) 0 = 2 * A1_tr A μ := by
    have hbd : ∀ x, HasDerivAt f3 (deriv b x * A1_tr A μ * x ^ 2 + b x * A1_tr A μ * (2 * x)) x := fun x =>
      (((b_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable (by simp) x).hasDerivAt.mul_const (A1_tr A μ)).mul
        (hasDerivAt_pow 2 x) |>.congr_deriv (by ring)
    have h1 : deriv f3 0 = 0 := by rw [(hbd 0).deriv]; ring
    have h2 : deriv (deriv f3) 0 = 2 * A1_tr A μ := by
      rw [show deriv f3 = _ from funext fun x => (hbd x).deriv]
      have hdb := ((contDiff_infty_iff_deriv.mp b_contDiff).2.differentiable (by simp) 0).hasDerivAt
      have hb0 := ((b_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable (by simp) 0).hasDerivAt
      have hsum := ((hdb.mul_const (A1_tr A μ)).mul (hasDerivAt_pow 2 0)).add
        ((hb0.mul_const (A1_tr A μ)).mul ((hasDerivAt_id' 0).const_mul 2))
      have hd := hsum.deriv
      change deriv (fun x => deriv b x * A1_tr A μ * x ^ 2 + b x * A1_tr A μ * (2 * x)) 0 = _ at hd
      rw [hd, b_zero]; ring
    exact ⟨h1, h2⟩
  have hq0_d1 : deriv f0 0 = 0 := by
    have hγ : HasDerivAt (fun x : ℝ => (x, A.u0 μ * x, A.k_loc μ)) (1, A.u0 μ, 0) 0 :=
      (hasDerivAt_id' 0).prodMk ((((hasDerivAt_id' 0).const_mul (A.u0 μ)).congr_deriv (mul_one _)).prodMk (hasDerivAt_const 0 _))
    have hq_d : HasFDerivAt (fun w : Three => A.qFwd μ 0 w)
        ((A.k_loc μ - A.aCoef μ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          e (A.a μ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        ((0 : ℝ), A.u0 μ * 0, A.k_loc μ) := by simpa only [mul_zero] using A.hasFDerivAt_qFwd_zero hμ (A.k_loc μ)
    have hd := (hq_d.comp_hasDerivAt 0 hγ).deriv
    change deriv f0 0 = _ at hd
    rw [hd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    have ha : A.aCoef μ = A.k_loc μ + A.l_loc μ := rfl
    linarith only [A.e_mul_u0 hμ, ha]
  have hf0_cd : ContDiffAt ℝ (3 : ℕ) f0 0 := by
    have hmem0' : (μ, (0 : ℝ), ((0 : ℝ), A.u0 μ * 0, A.k_loc μ)) ∈ A.heightDom := by simpa only [mul_zero] using hmem0
    have hq := (A.qFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hmem0')).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))
    have harg : ContDiffAt ℝ (3 : ℕ) (fun x : ℝ => (μ, (0 : ℝ), (x, A.u0 μ * x, A.k_loc μ))) 0 :=
      (contDiffAt_const (c := μ)).prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk
        (contDiffAt_id.prodMk ((contDiffAt_const.mul contDiffAt_id).prodMk contDiffAt_const)))
    exact hq.comp (g := fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2) (0 : ℝ) harg
  have hf1_cd : ContDiffAt ℝ (3 : ℕ) f1 0 :=
    ((h01.symm ▸ hval_cd.snd.fst).comp (g := fun p : Plane => (values (A.a μ) p).2.1) (f := fun x : ℝ => (x, A.u0 μ * x + B2_tr A μ * x ^ 2)) 0 hγ1_cd).sub
      ((h00.symm ▸ hval_cd.snd.fst).comp (g := fun p : Plane => (values (A.a μ) p).2.1) (f := fun x : ℝ => (x, A.u0 μ * x)) 0 hγ0_cd)
  have hf2_cd : ContDiffAt ℝ (3 : ℕ) f2 0 :=
    contDiffAt_id.mul (((h01.symm ▸ hval_cd.fst).comp (g := fun p : Plane => (values (A.a μ) p).1) (f := fun x : ℝ => (x, A.u0 μ * x + B2_tr A μ * x ^ 2)) 0 hγ1_cd).sub
      ((h00.symm ▸ hval_cd.fst).comp (g := fun p : Plane => (values (A.a μ) p).1) (f := fun x : ℝ => (x, A.u0 μ * x)) 0 hγ0_cd))
  have hf3_cd : ContDiffAt ℝ (3 : ℕ) f3 0 :=
    (((b_contDiff.of_le (by simp : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞)).contDiffAt.mul contDiffAt_const).mul (contDiffAt_id.pow 2))
  have h1_ev : deriv (D2 0) =ᶠ[𝓝 (0 : ℝ)] fun x => deriv f0 x + deriv f1 x + deriv f2 x + deriv f3 x := by
    rw [heq]
    filter_upwards [hf0_cd.eventually (by simp), hf1_cd.eventually (by simp), hf2_cd.eventually (by simp), hf3_cd.eventually (by simp)] with x h0 h1 h2 h3
    exact ((((h0.differentiableAt (by norm_num)).hasDerivAt.add (h1.differentiableAt (by norm_num)).hasDerivAt).add
      (h2.differentiableAt (by norm_num)).hasDerivAt).add (h3.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hD1 : deriv (D2 0) 0 = 0 := by rw [h1_ev.self_of_nhds]; dsimp only; rw [hq0_d1, hf1_d.1, hf2_d.1, hf3_d.1]; ring
  have hD2 : deriv (deriv (D2 0)) 0 = 0 := by
    rw [h1_ev.deriv_eq]
    have hd0 := (differentiableAt_deriv_of_contDiffAt hf0_cd).hasDerivAt
    have hd1 := (differentiableAt_deriv_of_contDiffAt hf1_cd).hasDerivAt
    have hd2 := (differentiableAt_deriv_of_contDiffAt hf2_cd).hasDerivAt
    have hd3 := (differentiableAt_deriv_of_contDiffAt hf3_cd).hasDerivAt
    have hd := (((hd0.add hd1).add hd2).add hd3).deriv
    change deriv (fun x => deriv f0 x + deriv f1 x + deriv f2 x + deriv f3 x) 0 = _ at hd
    rw [hd, hf1_d.2, hf2_d.2, hf3_d.2]
    have hq20 : deriv (deriv f0) 0 = 2 * q20_tr A μ := by dsimp [q20_tr, f0]; ring
    rw [hq20]; linarith only [(trial_algebra A hμ).2.1]
  exact ⟨hD2_0, hD1, hD2⟩

private lemma trial_D2_eps_vanishing (A : AdaptedLocalData d μ₀) {μ : Λ} (hμ : μ ∈ ball μ₀ A.δ_a) :
    let D2 : ℝ → ℝ → ℝ := fun ε x =>
      let w := (x, χ_tr A μ x ε, ψ_tr A μ x)
      A.qFwd μ ε w - ε * A1_tr A μ * A.pFwd μ ε w
    deriv (fun ε => D2 ε 0) 0 = 0 := by
  intro D2
  have hmem0 : (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ)) ∈ A.heightDom := by
    refine ⟨hμ, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, ?_⟩
    rw [show fromHeight (A.a μ) 0 (0, 0, A.k_loc μ) = 0 by simp [fromHeight]]
    exact mem_ball_self A.hr_box
  have hq_full := (A.qFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hmem0)).differentiableAt (by norm_num)
  let γ1 : ℝ → Λ × ℝ × Three := fun ε => (μ, ε, (0, B0_tr A μ * ε, A.k_loc μ))
  let γ0 : ℝ → Λ × ℝ × Three := fun ε => (μ, ε, (0, 0, A.k_loc μ))
  have hd1 : HasDerivAt γ1 (0, 1, (0, B0_tr A μ, 0)) 0 :=
    (hasDerivAt_const 0 μ).prodMk ((hasDerivAt_id' 0).prodMk
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk
        ((((hasDerivAt_id' 0).const_mul (B0_tr A μ)).congr_deriv (mul_one _)).prodMk (hasDerivAt_const 0 (A.k_loc μ)))))
  have hd0 : HasDerivAt γ0 (0, 1, (0, 0, 0)) 0 :=
    (hasDerivAt_const 0 μ).prodMk ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 ((0 : ℝ), (0 : ℝ), A.k_loc μ)))
  have hsp : ((0 : Λ), (1 : ℝ), ((0 : ℝ), B0_tr A μ, (0 : ℝ))) =
      (0, 1, (0, 0, 0)) + B0_tr A μ • (0, 0, (0, 1, 0)) := by ext <;> simp
  have hdz : fderiv ℝ (fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2)
      (μ, 0, (0, 0, A.k_loc μ)) (0, 0, (0, 1, 0)) = e (A.a μ) := by
    have hγz1 : HasDerivAt (fun z : ℝ => (μ, (0 : ℝ), ((0 : ℝ), z, A.k_loc μ))) (0, 0, (0, 1, 0)) 0 :=
      (hasDerivAt_const 0 μ).prodMk ((hasDerivAt_const 0 (0 : ℝ)).prodMk
        ((hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (A.k_loc μ)))))
    have hγz2 : HasDerivAt (fun z : ℝ => ((0 : ℝ), z, A.k_loc μ)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (A.k_loc μ)))
    have h1 := hq_full.hasFDerivAt.comp_hasDerivAt 0 hγz1
    have h2 := (A.hasFDerivAt_qFwd_zero hμ (A.k_loc μ)).comp_hasDerivAt 0 hγz2
    simpa using h1.unique h2
  have hq01_eq : q01_tr A μ = fderiv ℝ (fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2)
      (μ, 0, (0, 0, A.k_loc μ)) (0, 1, (0, 0, 0)) := by
    have hq_f : HasFDerivAt (fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2)
        (fderiv ℝ (fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2) (μ, 0, (0, 0, A.k_loc μ))) (γ0 0) :=
      hq_full.hasFDerivAt
    have hcomp : HasDerivAt (fun ε : ℝ => A.qFwd μ ε (0, 0, A.k_loc μ))
        (fderiv ℝ (fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2) (μ, 0, (0, 0, A.k_loc μ)) (0, 1, (0, 0, 0))) 0 :=
      hq_f.comp_hasDerivAt 0 hd0
    exact hcomp.deriv
  have hq_d1 : HasDerivAt (fun ε : ℝ => A.qFwd μ ε (0, B0_tr A μ * ε, A.k_loc μ))
      (q01_tr A μ + e (A.a μ) * B0_tr A μ) 0 := by
    have hq_f : HasFDerivAt (fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2)
        (fderiv ℝ (fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2) (μ, 0, (0, 0, A.k_loc μ))) (γ1 0) := by
      have h0 : γ1 0 = (μ, 0, (0, 0, A.k_loc μ)) := by simp [γ1]
      rw [h0]; exact hq_full.hasFDerivAt
    have hcomp : HasDerivAt (fun ε : ℝ => A.qFwd μ ε (0, B0_tr A μ * ε, A.k_loc μ))
        (fderiv ℝ (fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2) (μ, 0, (0, 0, A.k_loc μ)) (0, 1, (0, B0_tr A μ, 0))) 0 :=
      hq_f.comp_hasDerivAt 0 hd1
    refine hcomp.congr_deriv ?_
    rw [hsp, map_add, map_smul, hdz, smul_eq_mul, ← hq01_eq]; ring
  have hp_c : ContinuousAt (fun ε : ℝ => A.pFwd μ ε (0, B0_tr A μ * ε, A.k_loc μ)) 0 := by
    have h0 : (μ, (0 : ℝ), ((0 : ℝ), B0_tr A μ * 0, A.k_loc μ)) = (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ)) := by simp
    have hc1 : ContinuousAt (fun p : Λ × ℝ × Three => A.pFwd p.1 p.2.1 p.2.2)
        (μ, (0 : ℝ), ((0 : ℝ), B0_tr A μ * 0, A.k_loc μ)) := by
      rw [h0]; exact A.pFwd_cd.continuousOn.continuousAt (A.isOpen_heightDom.mem_nhds hmem0)
    exact hc1.comp (f := fun ε : ℝ => (μ, ε, ((0 : ℝ), B0_tr A μ * ε, A.k_loc μ)))
      (continuousAt_const.prodMk (continuousAt_id.prodMk
        (continuousAt_const.prodMk ((continuousAt_const.mul continuousAt_id).prodMk continuousAt_const))))
  have hp_d1 : HasDerivAt (fun ε : ℝ => ε * A1_tr A μ * A.pFwd μ ε (0, B0_tr A μ * ε, A.k_loc μ))
      (A1_tr A μ * A.k_loc μ) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto (fun ε : ℝ => A1_tr A μ * A.pFwd μ ε (0, B0_tr A μ * ε, A.k_loc μ)) (𝓝[≠] 0)
        (𝓝 (A1_tr A μ * A.k_loc μ)) := by
      simpa [A.pFwd_zero] using (hp_c.const_mul (A1_tr A μ)).mono_left nhdsWithin_le_nhds
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε hε => ?_)
    simp only [slope_def_field, zero_mul, sub_zero]
    have hne : ε ≠ 0 := hε; field_simp [hne]
  have hd_all : HasDerivAt (fun ε => D2 ε 0) (q01_tr A μ + e (A.a μ) * B0_tr A μ - A1_tr A μ * A.k_loc μ) 0 :=
    (hq_d1.sub hp_d1).congr_of_eventuallyEq (Eventually.of_forall fun ε => by simp [D2, χ_tr, ψ_tr])
  rw [hd_all.deriv]; linarith only [(trial_algebra A hμ).2.2]

/-! ### 4. Construction of `TrialData` (forward/backward defects & normal contraction) -/

/-- Exact `∂_M qFwd (μ, 0, (x, z, M)) = x * b x` on `A.heightDom`. -/
private lemma qFwd_zero_deriv_M (A : AdaptedLocalData d μ₀) {μ : Λ} (hμ : μ ∈ ball μ₀ A.δ_a)
    {x z M : ℝ} (hmem : (μ, (0 : ℝ), (x, z, M)) ∈ A.heightDom) :
    deriv (fun M' : ℝ => A.qFwd μ 0 (x, z, M')) M = x * b x := by
  have h1 : ∀ M' : ℝ, A.qFwd μ 0 (x, z, M') = (values (A.a μ) (x, z)).2.1 +
      x * ((values (A.a μ) (x, z)).1 + b x * (M' - offset (A.a μ))) := fun M' => by
    rw [A.qFwd_zero_plane μ (x, z) M']
    simp only [AdaptedLocalData.pFwd, zero_mul, add_zero, values, fromHeight, layer]; ring
  have hd : HasDerivAt (fun M' : ℝ => (values (A.a μ) (x, z)).2.1 +
      x * ((values (A.a μ) (x, z)).1 + b x * (M' - offset (A.a μ)))) (x * b x) M := by
    have hM := ((hasDerivAt_id' M).sub_const (offset (A.a μ))).const_mul (b x)
    exact (((hM.const_add _).const_mul x).const_add _).congr_deriv (by ring)
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall h1)).deriv

/-- Helper: uniform bound for a continuous function on a compact product
`closedBall μ₀ δ ×ˢ Icc (-ε) ε ×ˢ Icc (-d) d`. -/
private lemma exists_unif_bound_3 (μ₀ : Λ) {δ ε d : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hd : 0 < d) {f : Λ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (closedBall μ₀ δ ×ˢ (Icc (-ε) ε ×ˢ Icc (-d) d))) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∈ closedBall μ₀ δ, ∀ e ∈ Icc (-ε) ε, ∀ x ∈ Icc (-d) d,
      |f (μ, e, x)| ≤ M := by
  have hc : IsCompact (closedBall μ₀ δ ×ˢ (Icc (-ε) ε ×ˢ Icc (-d) d)) :=
    (isCompact_closedBall μ₀ δ).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun μ hμ e he x hx => ?_⟩
  have h : |f (μ, e, x)| ≤ M := by simpa [Real.norm_eq_abs] using hM (μ, e, x) ⟨hμ, he, hx⟩
  exact h.trans (le_max_left _ _)

/-- Helper: uniform bound for a continuous function on `closedBall μ₀ δ ×ˢ Icc (-ε) ε ×ˢ closedBall w₀ r`. -/
private lemma exists_unif_bound_box {F : Type} [NormedAddCommGroup F] (μ₀ : Λ) (w₀ : Three) {δ ε r : ℝ}
    {f : Λ × ℝ × Three → F}
    (hf : ContinuousOn f (closedBall μ₀ δ ×ˢ (Icc (-ε) ε ×ˢ closedBall w₀ r))) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∈ closedBall μ₀ δ, ∀ e ∈ Icc (-ε) ε, ∀ w ∈ closedBall w₀ r,
      ‖f (μ, e, w)‖ ≤ M := by
  have hc : IsCompact (closedBall μ₀ δ ×ˢ (Icc (-ε) ε ×ˢ closedBall w₀ r)) :=
    (isCompact_closedBall μ₀ δ).prod (isCompact_Icc.prod (isCompact_closedBall w₀ r))
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf
  exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun μ hμ e he w hw =>
    (hM (μ, e, w) ⟨hμ, he, hw⟩).trans (le_max_left _ _)⟩

/-- Opaque context structure packing the compact box, `C^k` bounds, and constants for `TrialData`. -/
private structure TrialCtx (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData) where
  s_hd : ℝ
  δ_k : ℝ
  δ₁ : ℝ
  ε₁ : ℝ
  r₁ : ℝ
  M_tr : ℝ
  d₂ : ℝ
  d_b : ℝ
  M_1x2 : ℝ
  M_1e1 : ℝ
  M_2x3 : ℝ
  M_2e2 : ℝ
  M_2x1e : ℝ
  M_2x2e : ℝ
  L_p : ℝ
  L_pI : ℝ
  L_gI : ℝ
  L_qI : ℝ
  L_qF : ℝ
  L_qM : ℝ
  M_pI : ℝ
  L_all : ℝ
  L_G : ℝ
  d_tr : ℝ
  M_D : ℝ
  C_fwd : ℝ
  ξ_tr : ℝ
  d_tr' : ℝ
  C_bwd : ℝ
  C_tr : ℝ
  w_tr : Λ × ℝ × ℝ → Three
  U_tr : Set (Λ × ℝ × ℝ)
  D1 : Λ × ℝ × ℝ → ℝ
  D2 : Λ × ℝ × ℝ → ℝ
  hs_hd : 0 < s_hd
  hδ_k : 0 < δ_k
  hδ₁ : 0 < δ₁
  hε₁ : 0 < ε₁
  hr₁ : 0 < r₁
  hM_tr : 0 < M_tr
  hd₂ : 0 < d₂
  hd₂_le1 : d₂ ≤ 1
  hd₂_sq_le_ε₁ : d₂ ^ 2 ≤ ε₁
  hd_r_eq : d₂ ≤ r₁ / (4 * (M_tr + 1))
  hδ₁_le_I : δ₁ ≤ I.δ_inv / 2
  hδ₁_le_k : δ₁ ≤ δ_k / 2
  hr₁_eq : r₁ = min (I.r_h / 2) (s_hd / 4)
  hδ_k_sub : ∀ ⦃y : Λ⦄, dist y μ₀ < δ_k →
    A.k_loc μ₀ / 2 ≤ A.k_loc y ∧ A.k_loc y ≤ 2 * A.k_loc μ₀ ∧
    |A.k_loc y - A.k_loc μ₀| < min (I.r_h / 8) (s_hd / 8)
  hbox_hd : ∀ μ ∈ closedBall μ₀ δ₁, ∀ ε ∈ Icc (-ε₁) ε₁,
    ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r₁,
      μ ∈ ball μ₀ I.δ_inv ∧ ε ∈ Ioo (-I.ε_inv) I.ε_inv ∧
      w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h ∧ (μ, ε, w) ∈ A.heightDom
  hc_sub_a : closedBall μ₀ δ₁ ⊆ ball μ₀ A.δ_a
  hcoeff_bd : ∀ μ ∈ closedBall μ₀ δ₁,
    |A.u0 μ| ≤ M_tr ∧ |A1_tr A μ| ≤ M_tr ∧ |B2_tr A μ| ≤ M_tr ∧ |B0_tr A μ| ≤ M_tr ∧
    A.k_loc μ₀ / 2 ≤ A.k_loc μ ∧ A.k_loc μ ≤ 2 * A.k_loc μ₀
  htr_in_box : ∀ μ ∈ closedBall μ₀ δ₁, ∀ ε ∈ Icc (-d₂ ^ 2) (d₂ ^ 2), ∀ x ∈ Icc (-d₂) d₂,
    (x, χ_tr A μ x ε, ψ_tr A μ x) ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r₁
  hw_tr_eq : ∀ q, w_tr q = (q.2.2, χ_tr A q.1 q.2.2 q.2.1, ψ_tr A q.1 q.2.2)
  hw_tr_cd : ContDiffOn ℝ (3 : ℕ) (fun q : Λ × ℝ × ℝ => (q.1, q.2.1, w_tr q)) (ball μ₀ A.δ_a ×ˢ univ)
  hU_tr_o : IsOpen U_tr
  hK_sub_U : closedBall μ₀ δ₁ ×ˢ (Icc (-d₂ ^ 2) (d₂ ^ 2) ×ˢ Icc (-d₂) d₂) ⊆ U_tr
  hU_tr_hd : ∀ q ∈ U_tr, q.1 ∈ ball μ₀ A.δ_a ∧ (q.1, q.2.1, w_tr q) ∈ A.heightDom
  hD1_eq : ∀ q, D1 q =
    let p := A.pFwd q.1 q.2.1 (w_tr q)
    A.gFwd q.1 q.2.1 (w_tr q) - (A.u0 q.1 + 2 * B2_tr A q.1 * q.2.2) * p - B2_tr A q.1 * q.2.1 * p ^ 2
  hD2_eq : ∀ q, D2 q = A.qFwd q.1 q.2.1 (w_tr q) - q.2.1 * A1_tr A q.1 * A.pFwd q.1 q.2.1 (w_tr q)
  hD1_cd : ContDiffOn ℝ (3 : ℕ) D1 U_tr
  hD2_cd : ContDiffOn ℝ (3 : ℕ) D2 U_tr
  hD2_x1 : ContDiffOn ℝ (2 : ℕ) (fun q => deriv (fun x => D2 (q.1, q.2.1, x)) q.2.2) U_tr
  hD2_x2 : ContDiffOn ℝ (1 : ℕ) (fun q => deriv (fun x => deriv (fun s => D2 (q.1, q.2.1, s)) x) q.2.2) U_tr
  hM_1x2 : 0 < M_1x2
  hM_1e1 : 0 < M_1e1
  hM_2x3 : 0 < M_2x3
  hM_2e2 : 0 < M_2e2
  hM_2x1e : 0 < M_2x1e
  hM_2x2e : 0 < M_2x2e
  hb_1x2 : ∀ μ ∈ closedBall μ₀ δ₁, ∀ e ∈ Icc (-d₂ ^ 2) (d₂ ^ 2), ∀ x ∈ Icc (-d₂) d₂,
    |deriv (fun x₁ => deriv (fun x₂ => D1 (μ, e, x₂)) x₁) x| ≤ M_1x2
  hb_1e1 : ∀ μ ∈ closedBall μ₀ δ₁, ∀ e ∈ Icc (-d₂ ^ 2) (d₂ ^ 2), ∀ x ∈ Icc (-d₂) d₂,
    |deriv (fun ε => D1 (μ, ε, x)) e| ≤ M_1e1
  hb_2x3 : ∀ μ ∈ closedBall μ₀ δ₁, ∀ e ∈ Icc (-d₂ ^ 2) (d₂ ^ 2), ∀ x ∈ Icc (-d₂) d₂,
    |deriv (fun x₁ => deriv (fun x₂ => deriv (fun x₃ => D2 (μ, e, x₃)) x₂) x₁) x| ≤ M_2x3
  hb_2e2 : ∀ μ ∈ closedBall μ₀ δ₁, ∀ e ∈ Icc (-d₂ ^ 2) (d₂ ^ 2), ∀ x ∈ Icc (-d₂) d₂,
    |deriv (fun ε₁ => deriv (fun ε₂ => D2 (μ, ε₂, x)) ε₁) e| ≤ M_2e2
  hb_2x1e : ∀ μ ∈ closedBall μ₀ δ₁, ∀ e ∈ Icc (-d₂ ^ 2) (d₂ ^ 2), ∀ x ∈ Icc (-d₂) d₂,
    |deriv (fun ε => deriv (fun x₁ => D2 (μ, ε, x₁)) x) e| ≤ M_2x1e
  hb_2x2e : ∀ μ ∈ closedBall μ₀ δ₁, ∀ e ∈ Icc (-d₂ ^ 2) (d₂ ^ 2), ∀ x ∈ Icc (-d₂) d₂,
    |deriv (fun ε => deriv (fun x₁ => deriv (fun x₂ => D2 (μ, ε, x₂)) x₁) x) e| ≤ M_2x2e
  hL_p : 0 < L_p
  hL_pI : 0 < L_pI
  hL_gI : 0 < L_gI
  hL_qI : 0 < L_qI
  hL_qF : 0 < L_qF
  hL_qM : 0 < L_qM
  hM_pI : 0 < M_pI
  hb_p : ∀ μ ∈ closedBall μ₀ δ₁, ∀ e ∈ Icc (-ε₁) ε₁, ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r₁,
    ‖fderiv ℝ (fun p : Λ × ℝ × Three => A.pFwd p.1 p.2.1 p.2.2) (μ, e, w)‖ ≤ L_p
  hb_pI : ∀ μ ∈ closedBall μ₀ δ₁, ∀ e ∈ Icc (-ε₁) ε₁, ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r₁,
    ‖fderiv ℝ (fun p : Λ × ℝ × Three => I.pInv p.1 p.2.1 p.2.2) (μ, e, w)‖ ≤ L_pI
  hb_gI : ∀ μ ∈ closedBall μ₀ δ₁, ∀ e ∈ Icc (-ε₁) ε₁, ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r₁,
    ‖fderiv ℝ (fun p : Λ × ℝ × Three => I.gInv p.1 p.2.1 p.2.2) (μ, e, w)‖ ≤ L_gI
  hb_qI : ∀ μ ∈ closedBall μ₀ δ₁, ∀ e ∈ Icc (-ε₁) ε₁, ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r₁,
    ‖fderiv ℝ (fun p : Λ × ℝ × Three => I.qInv p.1 p.2.1 p.2.2) (μ, e, w)‖ ≤ L_qI
  hb_qF : ∀ μ ∈ closedBall μ₀ δ₁, ∀ e ∈ Icc (-ε₁) ε₁, ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r₁,
    ‖fderiv ℝ (fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2) (μ, e, w)‖ ≤ L_qF
  hb_MpI : ∀ μ ∈ closedBall μ₀ δ₁, ∀ e ∈ Icc (-ε₁) ε₁, ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r₁,
    ‖I.pInv μ e w‖ ≤ M_pI
  hq_e_cd : ContDiffOn ℝ (1 : ℕ) (fun q : Λ × ℝ × Three =>
    deriv (fun M' : ℝ => A.qFwd q.1 q.2.1 (q.2.2.1, q.2.2.2.1, M')) q.2.2.2.2) A.heightDom
  hb_qM : ∀ μ ∈ closedBall μ₀ δ₁, ∀ e ∈ Icc (-ε₁) ε₁, ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r₁,
    ‖deriv (fun ε' : ℝ => deriv (fun M' : ℝ => A.qFwd μ ε' (w.1, w.2.1, M')) w.2.2) e‖ ≤ L_qM
  hd_b : 0 < d_b
  hb_close : ∀ x ∈ Icc (-d_b) d_b, |b x - 1| ≤ 1 / 16
  hL_all : 1 ≤ L_all
  hL_p_le : L_p ≤ L_all
  hL_pI_le : L_pI ≤ L_all
  hL_G_eq : L_G = 1 + L_pI + L_gI + L_qI
  hL_G : 1 ≤ L_G
  hd_tr : 0 < d_tr
  hd_tr_le_d₂ : d_tr ≤ d₂
  hd_tr_le_db : d_tr ≤ d_b
  hd_tr_le_q4 : d_tr ≤ 1 / 4
  hd_tr_le1 : d_tr ≤ 1
  hd_tr_L : d_tr * L_all * (3 * M_tr + 2) ≤ A.k_loc μ₀ / 16
  hM_D_pos : 0 < M_D
  hM_1x2_le : M_1x2 ≤ M_D
  hM_1e1_le : M_1e1 ≤ M_D
  hM_2x3_le : M_2x3 ≤ M_D
  hM_2e2_le : M_2e2 ≤ M_D
  hM_2x1e_le : M_2x1e ≤ M_D
  hM_2x2e_le : M_2x2e ≤ M_D
  hC_fwd_eq : C_fwd = 2 * M_D + 2 * M_tr * (16 * A.k_loc μ₀ ^ 2 + 1) + 1
  hC_fwd : 0 < C_fwd
  hξ_tr : 0 < ξ_tr
  hξ_tr_le1 : ξ_tr ≤ 1
  hξ_tr_k : 8 * A.k_loc μ₀ * ξ_tr ≤ 1 / 2
  hξ_tr_pI : M_pI * ξ_tr ≤ 1 / 8
  hξ_tr_qM : L_qM * ξ_tr ≤ 1 / 16
  hξ_tr_qF : L_qF * L_G * ξ_tr ≤ 1 / 16
  hd_tr' : 0 < d_tr'
  hd_tr'_le : d_tr' ≤ d_tr
  hd_tr'_C : 3 * C_fwd * d_tr' ^ 2 ≤ r₁ / 4
  hC_bwd_eq : C_bwd = (15 * M_tr * L_G + 4 * L_G + 4) * C_fwd + 1
  hC_tr_eq : C_tr = max C_fwd C_bwd
  hC_tr : 0 < C_tr

private abbrev TrialCtx.K_b {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I) :
    Set (Λ × ℝ × Three) :=
  closedBall μ₀ ctx.δ₁ ×ˢ (Icc (-ctx.ε₁) ctx.ε₁ ×ˢ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁)

private abbrev TrialCtx.U_I {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (_ctx : TrialCtx A I) :
    Set (Λ × ℝ × Three) :=
  ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h)

private lemma TrialCtx.hK_b_sub {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I) :
    ctx.K_b ⊆ A.heightDom := fun q hq => (ctx.hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).2.2.2

private lemma TrialCtx.hK_I_sub {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I) :
    ctx.K_b ⊆ ctx.U_I := fun q hq =>
  ⟨(ctx.hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).1,
   (ctx.hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).2.1,
   (ctx.hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).2.2.1⟩

private lemma TrialCtx.hU_I_o {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I) :
    IsOpen ctx.U_I := isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)

private lemma TrialCtx.hK_b_cv {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I) :
    Convex ℝ ctx.K_b := (convex_closedBall _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _))

private lemma TrialCtx.hk_r_bd {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I)
    {μ : Λ} (hμ : μ ∈ closedBall μ₀ ctx.δ₁) :
    |A.k_loc μ - A.k_loc μ₀| ≤ ctx.r₁ / 2 := by
  have hμk := ctx.hδ_k_sub (by
    have h1 : dist μ μ₀ ≤ ctx.δ₁ := mem_closedBall.mp hμ
    linarith only [h1, ctx.hδ₁_le_k, ctx.hδ_k])
  have hd_I : |A.k_loc μ - A.k_loc μ₀| ≤ I.r_h / 8 := hμk.2.2.le.trans (min_le_left _ _)
  have hd_s : |A.k_loc μ - A.k_loc μ₀| ≤ ctx.s_hd / 8 := hμk.2.2.le.trans (min_le_right _ _)
  rw [ctx.hr₁_eq]
  have hmin : min (I.r_h / 2) (ctx.s_hd / 4) / 2 = min (I.r_h / 4) (ctx.s_hd / 8) := by
    rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1 <;> ring
  rw [hmin]
  exact le_min (by linarith only [hd_I, I.hr_h]) hd_s

private lemma TrialCtx.hd_M_bd {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I) :
    ctx.d₂ * (ctx.M_tr + 1) ≤ ctx.r₁ / 4 := by
  have := (le_div_iff₀ (by linarith only [ctx.hM_tr] : 0 < 4 * (ctx.M_tr + 1))).mp ctx.hd_r_eq
  linarith only [this]

private lemma TrialCtx.sq_le_of_abs_le_one {x d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hx : |x| ≤ d) :
    x ^ 2 ≤ d := by
  calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    _ = |x| * |x| := sq _
    _ ≤ d * 1 := mul_le_mul hx (hx.trans hd1) (abs_nonneg _) hd
    _ = d := mul_one _

private lemma TrialCtx.hχ_small {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I)
    {μ : Λ} (hμ : μ ∈ closedBall μ₀ ctx.δ₁) {ε x : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (ctx.d_tr ^ 2)) (hx : x ∈ Icc (-ctx.d_tr) ctx.d_tr) :
    |χ_tr A μ x ε| ≤ ctx.d_tr * (3 * ctx.M_tr + 2) := by
  have hcb := ctx.hcoeff_bd μ hμ
  have hx_a : |x| ≤ ctx.d_tr := abs_le.mpr hx
  have hx2 : x ^ 2 ≤ ctx.d_tr := TrialCtx.sq_le_of_abs_le_one ctx.hd_tr.le ctx.hd_tr_le1 hx_a
  have hε_a : ε ≤ ctx.d_tr := hε.2.trans (by
    calc ctx.d_tr ^ 2 = ctx.d_tr * ctx.d_tr := sq _
      _ ≤ ctx.d_tr * 1 := mul_le_mul_of_nonneg_left ctx.hd_tr_le1 ctx.hd_tr.le
      _ = ctx.d_tr := mul_one _)
  dsimp only [χ_tr]
  have ha := abs_add_le (A.u0 μ * x + B2_tr A μ * x ^ 2) (B0_tr A μ * ε)
  have hb := abs_add_le (A.u0 μ * x) (B2_tr A μ * x ^ 2)
  rw [abs_mul (B0_tr A μ) ε, abs_of_nonneg hε.1] at ha
  rw [abs_mul (A.u0 μ) x, abs_mul (B2_tr A μ) (x ^ 2), abs_of_nonneg (sq_nonneg x)] at hb
  have h1 := mul_le_mul hcb.1 hx_a (abs_nonneg _) ctx.hM_tr.le
  have h2 := mul_le_mul hcb.2.2.1 hx2 (sq_nonneg x) ctx.hM_tr.le
  have h3 := mul_le_mul hcb.2.2.2.1 hε_a hε.1 ctx.hM_tr.le
  nlinarith only [ha, hb, h1, h2, h3, ctx.hd_tr]

private lemma TrialCtx.hp_bd {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I)
    {μ : Λ} (hμ : μ ∈ closedBall μ₀ ctx.δ₁) {ε x : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (ctx.d_tr ^ 2)) (hx : x ∈ Icc (-ctx.d_tr) ctx.d_tr) :
    A.k_loc μ / 2 ≤ A.pFwd μ ε (x, χ_tr A μ x ε, ψ_tr A μ x) ∧
    A.pFwd μ ε (x, χ_tr A μ x ε, ψ_tr A μ x) ≤ 2 * A.k_loc μ := by
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hcb := ctx.hcoeff_bd μ hμ
  have hε2 : ε ∈ Icc (-ctx.d₂ ^ 2) (ctx.d₂ ^ 2) :=
    ⟨by linarith only [hε.1, sq_nonneg ctx.d₂], hε.2.trans (pow_le_pow_left₀ ctx.hd_tr.le ctx.hd_tr_le_d₂ 2)⟩
  have hx2 : x ∈ Icc (-ctx.d₂) ctx.d₂ := ⟨by linarith only [hx.1, ctx.hd_tr_le_d₂], hx.2.trans ctx.hd_tr_le_d₂⟩
  have hw_in := ctx.htr_in_box μ hμ ε hε2 x hx2
  have h0_in : ((0 : ℝ), (0 : ℝ), A.k_loc μ) ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁ := by
    have := ctx.htr_in_box μ hμ 0 ⟨by linarith only [sq_nonneg ctx.d₂], sq_nonneg ctx.d₂⟩ 0
      ⟨by linarith only [ctx.hd₂], ctx.hd₂.le⟩
    simpa [χ_tr, ψ_tr] using this
  have hε_in : ε ∈ Icc (-ctx.ε₁) ctx.ε₁ :=
    ⟨by linarith only [hε.1, ctx.hε₁],
     (hε.2.trans (pow_le_pow_left₀ ctx.hd_tr.le ctx.hd_tr_le_d₂ 2)).trans ctx.hd₂_sq_le_ε₁⟩
  have h0e_in : (0 : ℝ) ∈ Icc (-ctx.ε₁) ctx.ε₁ := ⟨by linarith only [ctx.hε₁], ctx.hε₁.le⟩
  have hdiff := ctx.hK_b_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun q : Λ × ℝ × Three => A.pFwd q.1 q.2.1 q.2.2)
    (f' := fderiv ℝ (fun q : Λ × ℝ × Three => A.pFwd q.1 q.2.1 q.2.2))
    (fun q hq => ((A.pFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds (ctx.hK_b_sub hq))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    (fun q hq => ctx.hb_p q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
    (show (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ)) ∈ ctx.K_b from ⟨hμ, h0e_in, h0_in⟩)
    (show (μ, ε, (x, χ_tr A μ x ε, ψ_tr A μ x)) ∈ ctx.K_b from ⟨hμ, hε_in, hw_in⟩)
  rw [show A.pFwd μ 0 (0, 0, A.k_loc μ) = A.k_loc μ from A.pFwd_zero μ (A.k_loc μ), Real.norm_eq_abs] at hdiff
  have hx_a : |x| ≤ ctx.d_tr := abs_le.mpr hx
  have hε_a : ε ≤ ctx.d_tr := hε.2.trans (by
    calc ctx.d_tr ^ 2 = ctx.d_tr * ctx.d_tr := sq _
      _ ≤ ctx.d_tr * 1 := mul_le_mul_of_nonneg_left ctx.hd_tr_le1 ctx.hd_tr.le
      _ = ctx.d_tr := mul_one _)
  have hχ_a := ctx.hχ_small hμ hε hx
  have hψ_a : |ψ_tr A μ x - A.k_loc μ| ≤ ctx.d_tr * (3 * ctx.M_tr + 2) := by
    dsimp only [ψ_tr]; rw [show A.k_loc μ + A1_tr A μ * x - A.k_loc μ = A1_tr A μ * x by ring, abs_mul]
    exact (mul_le_mul hcb.2.1 hx_a (abs_nonneg _) ctx.hM_tr.le).trans (by nlinarith only [ctx.hd_tr, ctx.hM_tr])
  have hdn : ‖(μ, ε, (x, χ_tr A μ x ε, ψ_tr A μ x)) - (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ))‖ ≤
      ctx.d_tr * (3 * ctx.M_tr + 2) :=
    max_le (by simp; exact mul_nonneg ctx.hd_tr.le (by linarith only [ctx.hM_tr])) (max_le
      (by change |ε - 0| ≤ _; rw [sub_zero, abs_of_nonneg hε.1]; exact hε_a.trans (by nlinarith only [ctx.hd_tr, ctx.hM_tr]))
      (max_le (by change |x - 0| ≤ _; rw [sub_zero]; exact hx_a.trans (by nlinarith only [ctx.hd_tr, ctx.hM_tr]))
        (max_le (by change |χ_tr A μ x ε - 0| ≤ _; rw [sub_zero]; exact hχ_a) hψ_a)))
  have hbd_k : |A.pFwd μ ε (x, χ_tr A μ x ε, ψ_tr A μ x) - A.k_loc μ| ≤ A.k_loc μ₀ / 16 :=
    hdiff.trans ((mul_le_mul ctx.hL_p_le hdn (norm_nonneg _) (by linarith only [ctx.hL_all])).trans
      (by linarith only [ctx.hd_tr_L]))
  exact ⟨by linarith only [(abs_le.mp hbd_k).1, hcb.2.2.2.2.1, hk₀],
         by linarith only [(abs_le.mp hbd_k).2, hcb.2.2.2.2.1, hk₀]⟩

private lemma TrialCtx.hpI_bd {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I)
    {μ : Λ} (hμ : μ ∈ closedBall μ₀ ctx.δ₁) {ε x : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (ctx.d_tr ^ 2)) (hx : x ∈ Icc (-ctx.d_tr) ctx.d_tr) :
    A.k_loc μ / 2 ≤ I.pInv μ ε (x, χ_tr A μ x ε, ψ_tr A μ x) ∧
    I.pInv μ ε (x, χ_tr A μ x ε, ψ_tr A μ x) ≤ 2 * A.k_loc μ := by
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hcb := ctx.hcoeff_bd μ hμ
  have hε2 : ε ∈ Icc (-ctx.d₂ ^ 2) (ctx.d₂ ^ 2) :=
    ⟨by linarith only [hε.1, sq_nonneg ctx.d₂], hε.2.trans (pow_le_pow_left₀ ctx.hd_tr.le ctx.hd_tr_le_d₂ 2)⟩
  have hx2 : x ∈ Icc (-ctx.d₂) ctx.d₂ := ⟨by linarith only [hx.1, ctx.hd_tr_le_d₂], hx.2.trans ctx.hd_tr_le_d₂⟩
  have hw_in := ctx.htr_in_box μ hμ ε hε2 x hx2
  have h0_in : ((0 : ℝ), (0 : ℝ), A.k_loc μ) ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁ := by
    have := ctx.htr_in_box μ hμ 0 ⟨by linarith only [sq_nonneg ctx.d₂], sq_nonneg ctx.d₂⟩ 0
      ⟨by linarith only [ctx.hd₂], ctx.hd₂.le⟩
    simpa [χ_tr, ψ_tr] using this
  have hε_in : ε ∈ Icc (-ctx.ε₁) ctx.ε₁ :=
    ⟨by linarith only [hε.1, ctx.hε₁],
     (hε.2.trans (pow_le_pow_left₀ ctx.hd_tr.le ctx.hd_tr_le_d₂ 2)).trans ctx.hd₂_sq_le_ε₁⟩
  have h0e_in : (0 : ℝ) ∈ Icc (-ctx.ε₁) ctx.ε₁ := ⟨by linarith only [ctx.hε₁], ctx.hε₁.le⟩
  have hdiff := ctx.hK_b_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun q : Λ × ℝ × Three => I.pInv q.1 q.2.1 q.2.2)
    (f' := fderiv ℝ (fun q : Λ × ℝ × Three => I.pInv q.1 q.2.1 q.2.2))
    (fun q hq => ((I.pInv_cd.contDiffAt (ctx.hU_I_o.mem_nhds (ctx.hK_I_sub hq))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    (fun q hq => ctx.hb_pI q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
    (show (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ)) ∈ ctx.K_b from ⟨hμ, h0e_in, h0_in⟩)
    (show (μ, ε, (x, χ_tr A μ x ε, ψ_tr A μ x)) ∈ ctx.K_b from ⟨hμ, hε_in, hw_in⟩)
  have h0_I := ctx.hK_I_sub (show (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ)) ∈ ctx.K_b from ⟨hμ, h0e_in, h0_in⟩)
  have h0_eq : I.pInv μ 0 (0, 0, A.k_loc μ) = A.k_loc μ := I.pInv_zero μ h0_I.1 (A.k_loc μ) h0_I.2.2
  rw [h0_eq, Real.norm_eq_abs] at hdiff
  have hx_a : |x| ≤ ctx.d_tr := abs_le.mpr hx
  have hε_a : ε ≤ ctx.d_tr := hε.2.trans (by
    calc ctx.d_tr ^ 2 = ctx.d_tr * ctx.d_tr := sq _
      _ ≤ ctx.d_tr * 1 := mul_le_mul_of_nonneg_left ctx.hd_tr_le1 ctx.hd_tr.le
      _ = ctx.d_tr := mul_one _)
  have hχ_a := ctx.hχ_small hμ hε hx
  have hψ_a : |ψ_tr A μ x - A.k_loc μ| ≤ ctx.d_tr * (3 * ctx.M_tr + 2) := by
    dsimp only [ψ_tr]; rw [show A.k_loc μ + A1_tr A μ * x - A.k_loc μ = A1_tr A μ * x by ring, abs_mul]
    exact (mul_le_mul hcb.2.1 hx_a (abs_nonneg _) ctx.hM_tr.le).trans (by nlinarith only [ctx.hd_tr, ctx.hM_tr])
  have hdn : ‖(μ, ε, (x, χ_tr A μ x ε, ψ_tr A μ x)) - (μ, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ))‖ ≤
      ctx.d_tr * (3 * ctx.M_tr + 2) :=
    max_le (by simp; exact mul_nonneg ctx.hd_tr.le (by linarith only [ctx.hM_tr])) (max_le
      (by change |ε - 0| ≤ _; rw [sub_zero, abs_of_nonneg hε.1]; exact hε_a.trans (by nlinarith only [ctx.hd_tr, ctx.hM_tr]))
      (max_le (by change |x - 0| ≤ _; rw [sub_zero]; exact hx_a.trans (by nlinarith only [ctx.hd_tr, ctx.hM_tr]))
        (max_le (by change |χ_tr A μ x ε - 0| ≤ _; rw [sub_zero]; exact hχ_a) hψ_a)))
  have hbd_k : |I.pInv μ ε (x, χ_tr A μ x ε, ψ_tr A μ x) - A.k_loc μ| ≤ A.k_loc μ₀ / 16 :=
    hdiff.trans ((mul_le_mul ctx.hL_pI_le hdn (norm_nonneg _) (by linarith only [ctx.hL_all])).trans
      (by linarith only [ctx.hd_tr_L]))
  exact ⟨by linarith only [(abs_le.mp hbd_k).1, hcb.2.2.2.2.1, hk₀],
         by linarith only [(abs_le.mp hbd_k).2, hcb.2.2.2.2.1, hk₀]⟩

private lemma TrialCtx.hfwd_def {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I)
    {μ : Λ} (hμ : μ ∈ closedBall μ₀ ctx.δ₁) {ε x : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (ctx.d_tr ^ 2)) (hx : x ∈ Icc (-ctx.d_tr) ctx.d_tr) :
    let w := (x, χ_tr A μ x ε, ψ_tr A μ x)
    let w' := A.Fh μ ε w
    |w'.2.1 - χ_tr A μ w'.1 ε| ≤ ctx.C_fwd * ε * (x ^ 2 + ε) ∧
    |w'.2.2 - ψ_tr A μ w'.1| ≤ ctx.C_fwd * (|x| ^ 3 + |x| * ε + ε ^ 2) := by
  have hμa := ctx.hc_sub_a hμ
  have hε2 : ε ∈ Icc (-ctx.d₂ ^ 2) (ctx.d₂ ^ 2) :=
    ⟨by linarith only [hε.1, sq_nonneg ctx.d₂], hε.2.le.trans (pow_le_pow_left₀ ctx.hd_tr.le ctx.hd_tr_le_d₂ 2)⟩
  have hx2 : x ∈ Icc (-ctx.d₂) ctx.d₂ := ⟨by linarith only [hx.1, ctx.hd_tr_le_d₂], hx.2.trans ctx.hd_tr_le_d₂⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-ctx.d₂) ctx.d₂ := ⟨by linarith only [ctx.hd₂], ctx.hd₂.le⟩
  have h0e_mem : (0 : ℝ) ∈ Icc (-ctx.d₂ ^ 2) (ctx.d₂ ^ 2) := ⟨by linarith only [sq_nonneg ctx.d₂], sq_nonneg ctx.d₂⟩
  have hU_slice_x : ∀ e' ∈ Icc (-ctx.d₂ ^ 2) (ctx.d₂ ^ 2),
      IsOpen {t : ℝ | (μ, e', t) ∈ ctx.U_tr} ∧ Icc (-ctx.d₂) ctx.d₂ ⊆ {t | (μ, e', t) ∈ ctx.U_tr} :=
    fun e' he' => ⟨ctx.hU_tr_o.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id)),
      fun t ht => ctx.hK_sub_U ⟨hμ, he', ht⟩⟩
  have hU_slice_e : ∀ t ∈ Icc (-ctx.d₂) ctx.d₂,
      IsOpen {e' : ℝ | (μ, e', t) ∈ ctx.U_tr} ∧ Icc (-ctx.d₂ ^ 2) (ctx.d₂ ^ 2) ⊆ {e' | (μ, e', t) ∈ ctx.U_tr} :=
    fun t ht => ⟨ctx.hU_tr_o.preimage (continuous_const.prodMk (continuous_id.prodMk continuous_const)),
      fun e' he' => ctx.hK_sub_U ⟨hμ, he', ht⟩⟩
  have hD1_van : ctx.D1 (μ, 0, 0) = 0 ∧ deriv (fun t => ctx.D1 (μ, 0, t)) 0 = 0 := by
    have h := trial_D1_vanishing A hμa
    have heq : ∀ e' t, ctx.D1 (μ, e', t) =
        let w := (t, χ_tr A μ t e', ψ_tr A μ t)
        let p := A.pFwd μ e' w
        A.gFwd μ e' w - (A.u0 μ + 2 * B2_tr A μ * t) * p - B2_tr A μ * e' * p ^ 2 :=
      fun e' t => by rw [ctx.hD1_eq, ctx.hw_tr_eq]
    simpa only [heq] using h
  have hD2x_van : ctx.D2 (μ, 0, 0) = 0 ∧ deriv (fun t => ctx.D2 (μ, 0, t)) 0 = 0 ∧
      deriv (deriv (fun t => ctx.D2 (μ, 0, t))) 0 = 0 := by
    have h := trial_D2_x_vanishing A hμa
    have heq : ∀ e' t, ctx.D2 (μ, e', t) =
        let w := (t, χ_tr A μ t e', ψ_tr A μ t)
        A.qFwd μ e' w - e' * A1_tr A μ * A.pFwd μ e' w :=
      fun e' t => by rw [ctx.hD2_eq, ctx.hw_tr_eq]
    simpa only [heq] using h
  have hD2e_van : deriv (fun e' => ctx.D2 (μ, e', 0)) 0 = 0 := by
    have h := trial_D2_eps_vanishing A hμa
    have heq : ∀ e', ctx.D2 (μ, e', 0) =
        let w := ((0 : ℝ), χ_tr A μ 0 e', ψ_tr A μ 0)
        A.qFwd μ e' w - e' * A1_tr A μ * A.pFwd μ e' w :=
      fun e' => by rw [ctx.hD2_eq, ctx.hw_tr_eq]
    simpa only [heq] using h
  have hD1_bd : |ctx.D1 (μ, ε, x)| ≤ ctx.M_D * (x ^ 2 + ε) := by
    have htx : |ctx.D1 (μ, 0, x)| ≤ (ctx.M_1x2 / 2) * x ^ 2 := by
      obtain ⟨hUo, hsub⟩ := hU_slice_x 0 h0e_mem
      have hfU : ContDiffOn ℝ 2 (fun t => ctx.D1 (μ, 0, t)) {t | (μ, (0 : ℝ), t) ∈ ctx.U_tr} :=
        (ctx.hD1_cd.of_le (by norm_num)).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn (fun _ ht => ht)
      exact taylor1_rem2_open hUo hsub h0_mem hx2 ctx.hM_1x2.le hfU hD1_van.1 hD1_van.2
        (fun t ht => ctx.hb_1x2 μ hμ 0 h0e_mem t ht)
    have hte : |ctx.D1 (μ, ε, x) - ctx.D1 (μ, 0, x)| ≤ ctx.M_1e1 * ε := by
      have hm := (convex_Icc (-ctx.d₂ ^ 2) (ctx.d₂ ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun e' => ctx.D1 (μ, e', x)) (f' := fun e' => deriv (fun e'' => ctx.D1 (μ, e'', x)) e')
        (fun e' he' => (((ctx.hD1_cd.contDiffAt (ctx.hU_tr_o.mem_nhds (ctx.hK_sub_U ⟨hμ, he', hx2⟩))).comp e'
          (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt)
        (fun e' he' => by simpa [Real.norm_eq_abs] using ctx.hb_1e1 μ hμ e' he' x hx2)
        h0e_mem hε2
      simpa [Real.norm_eq_abs, abs_of_pos hε.1] using hm
    have htri := abs_add_le (ctx.D1 (μ, ε, x) - ctx.D1 (μ, 0, x)) (ctx.D1 (μ, 0, x))
    rw [sub_add_cancel] at htri
    nlinarith only [htri, htx, hte, ctx.hM_1x2_le, ctx.hM_1e1_le, ctx.hM_1x2, ctx.hM_1e1, sq_nonneg x, hε.1]
  have hD2_bd : |ctx.D2 (μ, ε, x)| ≤ 2 * ctx.M_D * (|x| ^ 3 + |x| * ε + ε ^ 2) := by
    obtain ⟨hUo, hsub⟩ := hU_slice_x ε hε2
    have hfU : ContDiffOn ℝ 3 (fun t => ctx.D2 (μ, ε, t)) {t | (μ, ε, t) ∈ ctx.U_tr} :=
      ctx.hD2_cd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn (fun _ ht => ht)
    have ht3 := taylor1_quad_rem3 hUo hsub h0_mem hx2 ctx.hM_2x3.le hfU (fun t ht => ctx.hb_2x3 μ hμ ε hε2 t ht)
    have h0_bd : |ctx.D2 (μ, ε, 0)| ≤ (ctx.M_2e2 / 2) * ε ^ 2 := by
      obtain ⟨hUe, hsube⟩ := hU_slice_e 0 h0_mem
      have hfUe : ContDiffOn ℝ 2 (fun e' => ctx.D2 (μ, e', 0)) {e' | (μ, e', (0 : ℝ)) ∈ ctx.U_tr} :=
        (ctx.hD2_cd.of_le (by norm_num)).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn (fun _ he => he)
      exact taylor1_rem2_open hUe hsube h0e_mem hε2 ctx.hM_2e2.le hfUe hD2x_van.1 hD2e_van
        (fun e' he' => ctx.hb_2e2 μ hμ e' he' 0 h0_mem)
    have h1_bd : |deriv (fun t => ctx.D2 (μ, ε, t)) 0| ≤ ctx.M_2x1e * ε := by
      have hm := (convex_Icc (-ctx.d₂ ^ 2) (ctx.d₂ ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun e' => deriv (fun t => ctx.D2 (μ, e', t)) 0)
        (f' := fun e' => deriv (fun e'' => deriv (fun t => ctx.D2 (μ, e'', t)) 0) e')
        (fun e' he' => (((ctx.hD2_x1.contDiffAt (ctx.hU_tr_o.mem_nhds (ctx.hK_sub_U ⟨hμ, he', h0_mem⟩))).comp e'
          (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt)
        (fun e' he' => by simpa [Real.norm_eq_abs] using ctx.hb_2x1e μ hμ e' he' 0 h0_mem)
        h0e_mem hε2
      rw [Real.norm_eq_abs, hD2x_van.2.1, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_pos hε.1] at hm
      exact hm
    have h2_bd : |deriv (deriv (fun t => ctx.D2 (μ, ε, t))) 0| ≤ ctx.M_2x2e * ε := by
      have hm := (convex_Icc (-ctx.d₂ ^ 2) (ctx.d₂ ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun e' => deriv (fun t => deriv (fun s => ctx.D2 (μ, e', s)) t) 0)
        (f' := fun e' => deriv (fun e'' => deriv (fun t => deriv (fun s => ctx.D2 (μ, e'', s)) t) 0) e')
        (fun e' he' => (((ctx.hD2_x2.contDiffAt (ctx.hU_tr_o.mem_nhds (ctx.hK_sub_U ⟨hμ, he', h0_mem⟩))).comp e'
          (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt)
        (fun e' he' => by simpa [Real.norm_eq_abs] using ctx.hb_2x2e μ hμ e' he' 0 h0_mem)
        h0e_mem hε2
      rw [Real.norm_eq_abs, hD2x_van.2.2, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_pos hε.1] at hm
      exact hm
    have hx2_le1 : x ^ 2 ≤ |x| := TrialCtx.sq_le_of_abs_le_one (abs_nonneg x)
      ((abs_le.mpr hx).trans ctx.hd_tr_le1) le_rfl
    have hsp : ctx.D2 (μ, ε, x) = (ctx.D2 (μ, ε, x) - ctx.D2 (μ, ε, 0) - deriv (fun t => ctx.D2 (μ, ε, t)) 0 * x -
        (deriv (deriv (fun t => ctx.D2 (μ, ε, t))) 0 / 2) * x ^ 2) +
        ctx.D2 (μ, ε, 0) + deriv (fun t => ctx.D2 (μ, ε, t)) 0 * x +
        (deriv (deriv (fun t => ctx.D2 (μ, ε, t))) 0 / 2) * x ^ 2 := by ring
    rw [hsp]
    have ha := abs_add_le (ctx.D2 (μ, ε, x) - ctx.D2 (μ, ε, 0) - deriv (fun t => ctx.D2 (μ, ε, t)) 0 * x -
        (deriv (deriv (fun t => ctx.D2 (μ, ε, t))) 0 / 2) * x ^ 2 + ctx.D2 (μ, ε, 0) +
        deriv (fun t => ctx.D2 (μ, ε, t)) 0 * x) ((deriv (deriv (fun t => ctx.D2 (μ, ε, t))) 0 / 2) * x ^ 2)
    have hb := abs_add_le (ctx.D2 (μ, ε, x) - ctx.D2 (μ, ε, 0) - deriv (fun t => ctx.D2 (μ, ε, t)) 0 * x -
        (deriv (deriv (fun t => ctx.D2 (μ, ε, t))) 0 / 2) * x ^ 2 + ctx.D2 (μ, ε, 0))
        (deriv (fun t => ctx.D2 (μ, ε, t)) 0 * x)
    have hc := abs_add_le (ctx.D2 (μ, ε, x) - ctx.D2 (μ, ε, 0) - deriv (fun t => ctx.D2 (μ, ε, t)) 0 * x -
        (deriv (deriv (fun t => ctx.D2 (μ, ε, t))) 0 / 2) * x ^ 2) (ctx.D2 (μ, ε, 0))
    have hha : |(deriv (deriv (fun t => ctx.D2 (μ, ε, t))) 0 / 2) * x ^ 2| =
        (|deriv (deriv (fun t => ctx.D2 (μ, ε, t))) 0| / 2) * x ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg x)]
    rw [hha] at ha
    rw [abs_mul] at hb
    have h1 : (ctx.M_2x3 / 6) * |x| ^ 3 ≤ ctx.M_D * |x| ^ 3 := by
      nlinarith only [ctx.hM_2x3_le, ctx.hM_2x3, pow_nonneg (abs_nonneg x) 3]
    have h2 : (ctx.M_2e2 / 2) * ε ^ 2 ≤ ctx.M_D * ε ^ 2 := by
      nlinarith only [ctx.hM_2e2_le, ctx.hM_2e2, sq_nonneg ε]
    have h3 : |deriv (fun t => ctx.D2 (μ, ε, t)) 0| * |x| ≤ ctx.M_D * (|x| * ε) := by
      calc |deriv (fun t => ctx.D2 (μ, ε, t)) 0| * |x|
          ≤ (ctx.M_2x1e * ε) * |x| := mul_le_mul_of_nonneg_right h1_bd (abs_nonneg x)
        _ ≤ (ctx.M_D * ε) * |x| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ctx.hM_2x1e_le hε.1.le) (abs_nonneg x)
        _ = ctx.M_D * (|x| * ε) := by ring
    have h4 : (|deriv (deriv (fun t => ctx.D2 (μ, ε, t))) 0| / 2) * x ^ 2 ≤ ctx.M_D * (|x| * ε) := by
      have hhalf : |deriv (deriv (fun t => ctx.D2 (μ, ε, t))) 0| / 2 ≤ ctx.M_D * ε := by
        nlinarith only [h2_bd, ctx.hM_2x2e_le, ctx.hM_2x2e, hε.1]
      calc (|deriv (deriv (fun t => ctx.D2 (μ, ε, t))) 0| / 2) * x ^ 2
          ≤ (ctx.M_D * ε) * |x| := mul_le_mul hhalf hx2_le1 (sq_nonneg x) (mul_nonneg ctx.hM_D_pos.le hε.1.le)
        _ = ctx.M_D * (|x| * ε) := by ring
    have hpx3 : 0 ≤ ctx.M_D * |x| ^ 3 := mul_nonneg ctx.hM_D_pos.le (pow_nonneg (abs_nonneg x) 3)
    have hpe2 : 0 ≤ ctx.M_D * ε ^ 2 := mul_nonneg ctx.hM_D_pos.le (sq_nonneg ε)
    linarith only [ha, hb, hc, ht3, h0_bd, h1, h2, h3, h4, hpx3, hpe2]
  have hz_eq : (A.Fh μ ε (x, χ_tr A μ x ε, ψ_tr A μ x)).2.1 - χ_tr A μ (A.Fh μ ε (x, χ_tr A μ x ε, ψ_tr A μ x)).1 ε =
      ε * ctx.D1 (μ, ε, x) := by
    rw [ctx.hD1_eq, ctx.hw_tr_eq]; simp only [AdaptedLocalData.Fh, χ_tr]; ring
  have hM_eq : (A.Fh μ ε (x, χ_tr A μ x ε, ψ_tr A μ x)).2.2 - ψ_tr A μ (A.Fh μ ε (x, χ_tr A μ x ε, ψ_tr A μ x)).1 =
      ctx.D2 (μ, ε, x) := by
    rw [ctx.hD2_eq, ctx.hw_tr_eq]; simp only [AdaptedLocalData.Fh, ψ_tr]; ring
  constructor
  · rw [hz_eq, abs_mul, abs_of_pos hε.1]
    have hC : ctx.M_D ≤ ctx.C_fwd := by
      rw [ctx.hC_fwd_eq]; nlinarith only [ctx.hM_D_pos, ctx.hM_tr, sq_nonneg (A.k_loc μ₀)]
    calc ε * |ctx.D1 (μ, ε, x)| ≤ ε * (ctx.M_D * (x ^ 2 + ε)) := mul_le_mul_of_nonneg_left hD1_bd hε.1.le
      _ ≤ ε * (ctx.C_fwd * (x ^ 2 + ε)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (add_nonneg (sq_nonneg x) hε.1.le)) hε.1.le
      _ = ctx.C_fwd * ε * (x ^ 2 + ε) := by ring
  · rw [hM_eq]
    have hC : 2 * ctx.M_D ≤ ctx.C_fwd := by
      rw [ctx.hC_fwd_eq]; nlinarith only [ctx.hM_D_pos, ctx.hM_tr, sq_nonneg (A.k_loc μ₀)]
    exact hD2_bd.trans (mul_le_mul_of_nonneg_right hC (by linarith only [pow_nonneg (abs_nonneg x) 3, mul_nonneg (abs_nonneg x) hε.1.le, sq_nonneg ε]))

private lemma TrialCtx.hq_M_bd {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I)
    {μ : Λ} (hμ : μ ∈ closedBall μ₀ ctx.δ₁) {ε x : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (ctx.d_tr ^ 2)) {z M₁ M₂ : ℝ}
    (h1 : (x, z, M₁) ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁)
    (h2 : (x, z, M₂) ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁) :
    |((M₁ + A.qFwd μ ε (x, z, M₁)) - (M₂ + A.qFwd μ ε (x, z, M₂))) - (1 + x * b x) * (M₁ - M₂)| ≤
      (ctx.L_qM * ε) * |M₁ - M₂| := by
  have hε1 : ε ∈ Icc (-ctx.ε₁) ctx.ε₁ :=
    ⟨by linarith only [hε.1, ctx.hε₁],
     (hε.2.trans (pow_le_pow_left₀ ctx.hd_tr.le ctx.hd_tr_le_d₂ 2)).trans ctx.hd₂_sq_le_ε₁⟩
  have h0e : (0 : ℝ) ∈ Icc (-ctx.ε₁) ctx.ε₁ := ⟨by linarith only [ctx.hε₁], ctx.hε₁.le⟩
  have hqM_diff : ∀ M', (x, z, M') ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁ →
      |deriv (fun M'' : ℝ => A.qFwd μ ε (x, z, M'')) M' - x * b x| ≤ ctx.L_qM * ε := fun M' hw => by
    have hm := (convex_Icc (-ctx.ε₁) ctx.ε₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun ε' : ℝ => deriv (fun M'' : ℝ => A.qFwd μ ε' (x, z, M'')) M')
      (f' := fun ε' : ℝ => deriv (fun ε'' : ℝ => deriv (fun M'' : ℝ => A.qFwd μ ε'' (x, z, M'')) M') ε')
      (fun ε' hε' => (((ctx.hq_e_cd.contDiffAt (A.isOpen_heightDom.mem_nhds (ctx.hK_b_sub ⟨hμ, hε', hw⟩))).comp
        (g := fun q : Λ × ℝ × Three => deriv (fun M'' : ℝ => A.qFwd q.1 q.2.1 (q.2.2.1, q.2.2.2.1, M'')) q.2.2.2.2) ε'
        ((contDiffAt_const (c := μ)).prodMk (contDiffAt_id.prodMk (contDiffAt_const (c := (x, z, M')))))).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt)
      (fun ε' hε' => by simpa [Real.norm_eq_abs] using ctx.hb_qM μ hμ ε' hε' (x, z, M') hw)
      h0e hε1
    have h0_eq := qFwd_zero_deriv_M A (ctx.hc_sub_a hμ) (ctx.hK_b_sub ⟨hμ, h0e, hw⟩)
    simpa [Real.norm_eq_abs, h0_eq, abs_of_nonneg hε.1] using hm
  have hmem_seg : ∀ t ∈ uIcc M₂ M₁, (x, z, t) ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁ := fun t ht => by
    have hcv := convex_closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁
    rcases le_total M₂ M₁ with hle | hle
    · rw [uIcc_of_le hle] at ht
      by_cases heq : M₁ = M₂
      · subst heq; rw [le_antisymm ht.2 ht.1]; exact h2
      · have hpos : 0 < M₁ - M₂ := sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm heq))
        have hx_c : ((x, z, t) : Three) = (1 - (t - M₂) / (M₁ - M₂)) • (x, z, M₂) + ((t - M₂) / (M₁ - M₂)) • (x, z, M₁) := by
          ext <;> (dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; field_simp [hpos.ne']; ring)
        rw [hx_c]; exact hcv h2 h1 (by rw [sub_nonneg, div_le_one hpos]; linarith only [ht.2]) (div_nonneg (by linarith only [ht.1]) hpos.le) (by ring)
    · rw [uIcc_of_ge hle] at ht
      by_cases heq : M₂ = M₁
      · subst heq; rw [le_antisymm ht.2 ht.1]; exact h1
      · have hpos : 0 < M₂ - M₁ := sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm heq))
        have hx_c : ((x, z, t) : Three) = (1 - (t - M₁) / (M₂ - M₁)) • (x, z, M₁) + ((t - M₁) / (M₂ - M₁)) • (x, z, M₂) := by
          ext <;> (dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; field_simp [hpos.ne']; ring)
        rw [hx_c]; exact hcv h1 h2 (by rw [sub_nonneg, div_le_one hpos]; linarith only [ht.2]) (div_nonneg (by linarith only [ht.1]) hpos.le) (by ring)
  let φ : ℝ → ℝ := fun M' => A.qFwd μ ε (x, z, M') - x * b x * M'
  have hm := (convex_uIcc M₂ M₁).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun M' => deriv (fun M'' => A.qFwd μ ε (x, z, M'')) M' - x * b x)
    (fun M' hM' => by
      have hhd := ((A.qFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds (ctx.hK_b_sub ⟨hμ, hε1, hmem_seg M' hM'⟩))).comp M'
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))))).differentiableAt (by norm_num)
      exact (hhd.hasDerivAt.sub (((hasDerivAt_id' M').const_mul (x * b x)).congr_deriv (mul_one _))).hasDerivWithinAt)
    (fun M' hM' => by simpa [Real.norm_eq_abs] using hqM_diff M' (hmem_seg M' hM'))
    left_mem_uIcc right_mem_uIcc
  have heq_φ : φ M₁ - φ M₂ = ((M₁ + A.qFwd μ ε (x, z, M₁)) - (M₂ + A.qFwd μ ε (x, z, M₂))) - (1 + x * b x) * (M₁ - M₂) := by
    dsimp only [φ]; ring
  simpa [Real.norm_eq_abs, heq_φ] using hm

private lemma TrialCtx.hwb_lt {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I)
    {μ : Λ} (hμ : μ ∈ closedBall μ₀ ctx.δ₁) {ε x : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (ctx.d_tr ^ 2)) (hx : x ∈ Icc (-ctx.d_tr) ctx.d_tr) :
    max |x| (max |χ_tr A μ x ε| |ψ_tr A μ x - A.k_loc μ₀|) ≤ 3 * ctx.r₁ / 4 := by
  have hd_r : ctx.d_tr ≤ ctx.r₁ / (4 * (ctx.M_tr + 1)) := ctx.hd_tr_le_d₂.trans ctx.hd_r_eq
  have hd_M : ctx.d_tr * (ctx.M_tr + 1) ≤ ctx.r₁ / 4 := by
    have := (le_div_iff₀ (by linarith only [ctx.hM_tr] : 0 < 4 * (ctx.M_tr + 1))).mp hd_r
    linarith only [this]
  have hcb := ctx.hcoeff_bd μ hμ
  have hx_a : |x| ≤ ctx.d_tr := abs_le.mpr hx
  have h1 : |x| ≤ 3 * ctx.r₁ / 4 := hx_a.trans (by nlinarith only [hd_M, ctx.hM_tr, ctx.hr₁])
  have h2 : |χ_tr A μ x ε| ≤ 3 * ctx.r₁ / 4 := by
    have hχ := ctx.hχ_small hμ hε hx
    nlinarith only [hχ, hd_M, ctx.hd_tr, ctx.hM_tr]
  have h3 : |ψ_tr A μ x - A.k_loc μ₀| ≤ 3 * ctx.r₁ / 4 := by
    dsimp only [ψ_tr]
    have hA : |A1_tr A μ * x| ≤ ctx.r₁ / 4 := by
      rw [abs_mul]
      have hm := mul_le_mul hcb.2.1 hx_a (abs_nonneg x) ctx.hM_tr.le
      nlinarith only [hm, hd_M, ctx.hd_tr, ctx.hM_tr]
    have hk_r := ctx.hk_r_bd hμ
    have htri := abs_add_le (A.k_loc μ - A.k_loc μ₀) (A1_tr A μ * x)
    rw [show A.k_loc μ + A1_tr A μ * x - A.k_loc μ₀ = (A.k_loc μ - A.k_loc μ₀) + A1_tr A μ * x by ring]
    linarith only [htri, hA, hk_r]
  exact max_le h1 (max_le h2 h3)

private lemma TrialCtx.hbwd_def {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I)
    {μ : Λ} (hμ : μ ∈ closedBall μ₀ ctx.δ₁) {d_v ξ : ℝ}
    (hd : d_v ∈ Ioc (0 : ℝ) (ctx.d_tr' / 2)) (hξ : ξ ∈ Ioc (0 : ℝ) ctx.ξ_tr) :
    let ε := d_v ^ 2 * ξ
    let w := (d_v, χ_tr A μ d_v ε, ψ_tr A μ d_v)
    let w' := I.Gh μ ε w
    |w'.2.1 - χ_tr A μ w'.1 ε| ≤ ctx.C_tr * d_v ^ 4 * ξ ∧
    |w'.2.2 - ψ_tr A μ w'.1| ≤ ctx.C_tr * d_v ^ 3 ∧
    d_v / 2 ≤ w'.1 ∧ w'.1 ≤ d_v ∧
    A.k_loc μ / 2 ≤ I.pInv μ ε w ∧ I.pInv μ ε w ≤ 2 * A.k_loc μ := by
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hcb := ctx.hcoeff_bd μ hμ
  let ε := d_v ^ 2 * ξ
  have hε_p : 0 < ε := mul_pos (sq_pos_of_pos hd.1) hξ.1
  have hd_le_tr : d_v ≤ ctx.d_tr / 2 := hd.2.trans (div_le_div_of_nonneg_right ctx.hd_tr'_le (by norm_num))
  have hd1 : d_v ≤ 1 := by linarith only [hd_le_tr, ctx.hd_tr_le1]
  have hξ1 : ξ ≤ 1 := hξ.2.trans ctx.hξ_tr_le1
  have hε_lt : ε < ctx.d_tr ^ 2 := by
    calc d_v ^ 2 * ξ ≤ (ctx.d_tr / 2) ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ hd.1.le hd_le_tr 2) hξ1 hξ.1.le (by positivity)
      _ < ctx.d_tr ^ 2 := by nlinarith only [ctx.hd_tr]
  have hε_in : ε ∈ Ioo (0 : ℝ) (ctx.d_tr ^ 2) := ⟨hε_p, hε_lt⟩
  have hd_in : d_v ∈ Icc (-ctx.d_tr) ctx.d_tr := ⟨by linarith only [hd.1, ctx.hd_tr], by linarith only [hd_le_tr, ctx.hd_tr]⟩
  have hshift_le : 4 * A.k_loc μ * ε ≤ d_v / 2 := by
    have h1 : 8 * A.k_loc μ₀ * (d_v * ξ) ≤ 1 / 2 := by
      calc 8 * A.k_loc μ₀ * (d_v * ξ) ≤ 8 * A.k_loc μ₀ * (1 * ctx.ξ_tr) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hd1 hξ.2 hξ.1.le zero_le_one) (by linarith only [hk₀])
        _ = 8 * A.k_loc μ₀ * ctx.ξ_tr := by ring
        _ ≤ 1 / 2 := ctx.hξ_tr_k
    calc 4 * A.k_loc μ * (d_v ^ 2 * ξ) ≤ 4 * (2 * A.k_loc μ₀) * (d_v ^ 2 * ξ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hcb.2.2.2.2.2]) hε_p.le
      _ = d_v * (8 * A.k_loc μ₀ * (d_v * ξ)) := by ring
      _ ≤ d_v * (1 / 2) := mul_le_mul_of_nonneg_left h1 hd.1.le
      _ = d_v / 2 := by ring
  let g_x : ℝ → ℝ := fun s => (A.Fh μ ε (s, χ_tr A μ s ε, ψ_tr A μ s)).1
  have hlo_in : d_v - 4 * A.k_loc μ * ε ∈ Icc (-ctx.d_tr) ctx.d_tr :=
    ⟨by linarith only [hshift_le, hd.1, ctx.hd_tr], by
      have hk_pos : 0 < A.k_loc μ := by linarith only [hcb.2.2.2.2.1, hk₀]
      nlinarith only [hε_p, hk_pos, hd_le_tr, ctx.hd_tr]⟩
  have hg_lo : g_x (d_v - 4 * A.k_loc μ * ε) ≤ d_v := by
    have hp := (ctx.hp_bd hμ ⟨hε_p.le, hε_lt.le⟩ hlo_in).2
    have hmul : ε * A.pFwd μ ε (d_v - 4 * A.k_loc μ * ε, χ_tr A μ (d_v - 4 * A.k_loc μ * ε) ε, ψ_tr A μ (d_v - 4 * A.k_loc μ * ε)) ≤ ε * (2 * A.k_loc μ) :=
      mul_le_mul_of_nonneg_left hp hε_p.le
    have hk_pos : 0 < A.k_loc μ := by linarith only [hcb.2.2.2.2.1, hk₀]
    change (d_v - 4 * A.k_loc μ * ε) + ε * A.pFwd μ ε _ ≤ d_v; nlinarith only [hmul, hε_p, hk_pos]
  have hg_hi : d_v ≤ g_x d_v := by
    have hp := (ctx.hp_bd hμ ⟨hε_p.le, hε_lt.le⟩ hd_in).1
    change d_v ≤ d_v + ε * A.pFwd μ ε _; nlinarith only [hp, hε_p, hcb.2.2.2.2.1, hk₀]
  have hg_cont : ContinuousOn g_x (Icc (d_v - 4 * A.k_loc μ * ε) d_v) := fun s hs => by
    have hs_tr : s ∈ Icc (-ctx.d_tr) ctx.d_tr := ⟨hlo_in.1.trans hs.1, hs.2.trans hd_in.2⟩
    have hq : (μ, ε, s) ∈ ctx.U_tr := ctx.hK_sub_U ⟨hμ,
      ⟨by linarith only [hε_p, sq_nonneg ctx.d₂], hε_lt.le.trans (pow_le_pow_left₀ ctx.hd_tr.le ctx.hd_tr_le_d₂ 2)⟩,
      ⟨by linarith only [hs_tr.1, ctx.hd_tr_le_d₂], hs_tr.2.trans ctx.hd_tr_le_d₂⟩⟩
    have hw : ContinuousAt (fun t : ℝ => (μ, ε, ctx.w_tr (μ, ε, t))) s :=
      (ctx.hw_tr_cd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        (show (μ, ε, s) ∈ ball μ₀ A.δ_a ×ˢ univ from ⟨ctx.hc_sub_a hμ, trivial⟩))).continuousAt.comp
        (f := fun t : ℝ => (μ, ε, t))
        ((continuousAt_const (y := μ)).prodMk ((continuousAt_const (y := ε)).prodMk continuousAt_id))
    have hp : ContinuousAt (fun t : ℝ => A.pFwd μ ε (ctx.w_tr (μ, ε, t))) s :=
      (A.pFwd_cd.continuousOn.continuousAt (A.isOpen_heightDom.mem_nhds (ctx.hU_tr_hd _ hq).2)).comp
        (f := fun t : ℝ => (μ, ε, ctx.w_tr (μ, ε, t))) hw
    have hg_eq : g_x = fun t : ℝ => t + ε * A.pFwd μ ε (ctx.w_tr (μ, ε, t)) :=
      funext fun t => by simp [g_x, AdaptedLocalData.Fh, ctx.hw_tr_eq]
    rw [hg_eq]; exact (continuousAt_id.add (continuousAt_const.mul hp)).continuousWithinAt
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc
    (by nlinarith only [hε_p, hcb.2.2.2.2.1, hk₀] : d_v - 4 * A.k_loc μ * ε ≤ d_v) hg_cont ⟨hg_lo, hg_hi⟩
  have hs_tr : s ∈ Icc (-ctx.d_tr) ctx.d_tr := ⟨hlo_in.1.trans hs_mem.1, hs_mem.2.trans hd_in.2⟩
  have hs_lo : d_v / 2 ≤ s := by linarith only [hs_mem.1, hshift_le]
  let ws := (s, χ_tr A μ s ε, ψ_tr A μ s)
  let Fs := A.Fh μ ε ws
  let w := (d_v, χ_tr A μ d_v ε, ψ_tr A μ d_v)
  let w' := I.Gh μ ε w
  have hε1 : ε ∈ Icc (-ctx.ε₁) ctx.ε₁ :=
    ⟨by linarith only [hε_p, ctx.hε₁],
     (hε_lt.le.trans (pow_le_pow_left₀ ctx.hd_tr.le ctx.hd_tr_le_d₂ 2)).trans ctx.hd₂_sq_le_ε₁⟩
  have hws_b : ws ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁ :=
    ctx.htr_in_box μ hμ ε ⟨by linarith only [hε_p, sq_nonneg ctx.d₂], hε_lt.le.trans (pow_le_pow_left₀ ctx.hd_tr.le ctx.hd_tr_le_d₂ 2)⟩
      s ⟨by linarith only [hs_tr.1, ctx.hd_tr_le_d₂], hs_tr.2.trans ctx.hd_tr_le_d₂⟩
  have hw_b : w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁ :=
    ctx.htr_in_box μ hμ ε ⟨by linarith only [hε_p, sq_nonneg ctx.d₂], hε_lt.le.trans (pow_le_pow_left₀ ctx.hd_tr.le ctx.hd_tr_le_d₂ 2)⟩
      d_v ⟨by linarith only [hd_in.1, ctx.hd_tr_le_d₂], hd_in.2.trans ctx.hd_tr_le_d₂⟩
  have hfs := ctx.hfwd_def hμ hε_in hs_tr
  have hs_sq_bd : s ^ 2 + ε ≤ 2 * d_v ^ 2 := by
    have : s ^ 2 ≤ d_v ^ 2 := pow_le_pow_left₀ (by linarith only [hs_lo, hd.1]) hs_mem.2 2
    nlinarith only [this, hd.1, hξ1, sq_nonneg d_v]
  have hs_3_bd : |s| ^ 3 + |s| * ε + ε ^ 2 ≤ 3 * d_v ^ 3 := by
    rw [abs_of_pos (by linarith only [hs_lo, hd.1])]
    have h1 : s ^ 3 ≤ d_v ^ 3 := pow_le_pow_left₀ (by linarith only [hs_lo, hd.1]) hs_mem.2 3
    have h2 : s * ε ≤ d_v ^ 3 := by
      calc s * (d_v ^ 2 * ξ) ≤ d_v * (d_v ^ 2 * 1) :=
            mul_le_mul hs_mem.2 (mul_le_mul_of_nonneg_left hξ1 (sq_nonneg d_v)) hε_p.le hd.1.le
        _ = d_v ^ 3 := by ring
    have h3 : ε ^ 2 ≤ d_v ^ 3 := by
      have hε_d : ε ≤ d_v ^ 2 := by
        calc d_v ^ 2 * ξ ≤ d_v ^ 2 * 1 := mul_le_mul_of_nonneg_left hξ1 (sq_nonneg d_v)
          _ = d_v ^ 2 := mul_one _
      calc ε ^ 2 ≤ (d_v ^ 2) ^ 2 := pow_le_pow_left₀ hε_p.le hε_d 2
        _ = d_v ^ 3 * d_v := by ring
        _ ≤ d_v ^ 3 * 1 := mul_le_mul_of_nonneg_left hd1 (pow_nonneg hd.1.le 3)
        _ = d_v ^ 3 := mul_one _
    linarith only [h1, h2, h3]
  have hFs_diff_z : |Fs.2.1 - w.2.1| ≤ 2 * ctx.C_fwd * d_v ^ 4 * ξ := by
    have h2 := hfs.1; rw [show Fs.1 = d_v from hs_eq] at h2
    calc |Fs.2.1 - χ_tr A μ d_v ε| ≤ ctx.C_fwd * ε * (2 * d_v ^ 2) :=
          h2.trans (mul_le_mul_of_nonneg_left hs_sq_bd (mul_nonneg ctx.hC_fwd.le hε_p.le))
      _ = 2 * ctx.C_fwd * d_v ^ 4 * ξ := by dsimp [ε]; ring
  have hFs_diff_M : |Fs.2.2 - w.2.2| ≤ 3 * ctx.C_fwd * d_v ^ 3 := by
    have h2 := hfs.2; rw [show Fs.1 = d_v from hs_eq] at h2
    exact h2.trans (by nlinarith only [hs_3_bd, ctx.hC_fwd])
  have hFs_in_K : Fs ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁ := by
    have hd_sq_le : d_v ^ 2 ≤ ctx.d_tr' ^ 2 := pow_le_pow_left₀ hd.1.le (by linarith only [hd.2, ctx.hd_tr']) 2
    have hdz_le : |Fs.2.1 - w.2.1| ≤ ctx.r₁ / 4 := by
      have hd4 : d_v ^ 4 * ξ ≤ ctx.d_tr' ^ 2 := by
        calc d_v ^ 4 * ξ = d_v ^ 2 * (d_v ^ 2 * ξ) := by ring
          _ ≤ ctx.d_tr' ^ 2 * (1 * 1) := mul_le_mul hd_sq_le
              (mul_le_mul (by nlinarith only [hd.1, hd1]) hξ1 hξ.1.le zero_le_one) hε_p.le (sq_nonneg _)
          _ = ctx.d_tr' ^ 2 := by ring
      calc |Fs.2.1 - w.2.1| ≤ 2 * ctx.C_fwd * ctx.d_tr' ^ 2 :=
            hFs_diff_z.trans (by have := mul_le_mul_of_nonneg_left hd4 (by linarith only [ctx.hC_fwd] : 0 ≤ 2 * ctx.C_fwd); linarith only [this])
        _ ≤ 3 * ctx.C_fwd * ctx.d_tr' ^ 2 := by nlinarith only [ctx.hC_fwd, sq_nonneg ctx.d_tr']
        _ ≤ ctx.r₁ / 4 := ctx.hd_tr'_C
    have hdM_le : |Fs.2.2 - w.2.2| ≤ ctx.r₁ / 4 := by
      have hd3 : d_v ^ 3 ≤ ctx.d_tr' ^ 2 := by
        calc d_v ^ 3 = d_v ^ 2 * d_v := by ring
          _ ≤ ctx.d_tr' ^ 2 * 1 := mul_le_mul hd_sq_le hd1 hd.1.le (sq_nonneg _)
          _ = ctx.d_tr' ^ 2 := mul_one _
      have := mul_le_mul_of_nonneg_left hd3 (by linarith only [ctx.hC_fwd] : 0 ≤ 3 * ctx.C_fwd)
      exact hFs_diff_M.trans (by linarith only [this, ctx.hd_tr'_C])
    have hwb_34 := ctx.hwb_lt hμ ⟨hε_p.le, hε_lt.le⟩ hd_in
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    refine max_le (by change |Fs.1 - 0| ≤ ctx.r₁; rw [sub_zero, show Fs.1 = d_v from hs_eq]; linarith only [(le_max_left _ _).trans hwb_34, ctx.hr₁])
      (max_le (by change |Fs.2.1 - 0| ≤ ctx.r₁; rw [sub_zero]; linarith only [abs_sub_abs_le_abs_sub Fs.2.1 w.2.1, hdz_le, ((le_max_left _ _).trans (le_max_right _ _)).trans hwb_34])
        (by change |Fs.2.2 - A.k_loc μ₀| ≤ ctx.r₁
            have h := abs_sub_abs_le_abs_sub (Fs.2.2 - A.k_loc μ₀) (w.2.2 - A.k_loc μ₀)
            rw [show (Fs.2.2 - A.k_loc μ₀) - (w.2.2 - A.k_loc μ₀) = Fs.2.2 - w.2.2 by ring] at h
            linarith only [h, hdM_le, ((le_max_right _ _).trans (le_max_right _ _)).trans hwb_34]))
  have hws_I := ctx.hK_I_sub (show (μ, ε, ws) ∈ ctx.K_b from ⟨hμ, hε1, hws_b⟩)
  have hFs_I := ctx.hK_I_sub (show (μ, ε, Fs) ∈ ctx.K_b from ⟨hμ, hε1, hFs_in_K⟩)
  have hGF := I.Gh_Fh μ hws_I.1 ε hws_I.2.1 ws hws_I.2.2 hFs_I.2.2
  have hlip_seg : ∀ (f : Λ × ℝ × Three → ℝ) (L : ℝ), 0 ≤ L →
      ContDiffOn ℝ (1 : ℕ) f ctx.U_I →
      (∀ q ∈ ctx.K_b, ‖fderiv ℝ f q‖ ≤ L) →
      |f (μ, ε, w) - f (μ, ε, Fs)| ≤ L * max |Fs.2.1 - w.2.1| |Fs.2.2 - w.2.2| := fun f L hL hf hb => by
    have hm := ctx.hK_b_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun q hq => ((hf.contDiffAt (ctx.hU_I_o.mem_nhds (ctx.hK_I_sub hq))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      hb (show (μ, ε, Fs) ∈ ctx.K_b from ⟨hμ, hε1, hFs_in_K⟩) (show (μ, ε, w) ∈ ctx.K_b from ⟨hμ, hε1, hw_b⟩)
    have hdn : ‖(μ, ε, w) - (μ, ε, Fs)‖ ≤ max |Fs.2.1 - w.2.1| |Fs.2.2 - w.2.2| :=
      max_le (by simp) (max_le (by simp)
        (max_le (by change |w.1 - Fs.1| ≤ _; rw [show Fs.1 = d_v from hs_eq, show w.1 = d_v from rfl, sub_self, abs_zero]; positivity)
          (max_le (by change |w.2.1 - Fs.2.1| ≤ _; rw [abs_sub_comm]; exact le_max_left _ _)
            (by change |w.2.2 - Fs.2.2| ≤ _; rw [abs_sub_comm]; exact le_max_right _ _))))
    simpa [Real.norm_eq_abs] using hm.trans (mul_le_mul_of_nonneg_left hdn hL)
  have hdpI := hlip_seg (fun q => I.pInv q.1 q.2.1 q.2.2) ctx.L_pI ctx.hL_pI.le (I.pInv_cd.of_le (by norm_num))
    (fun q hq => ctx.hb_pI q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
  have hdgI := hlip_seg (fun q => I.gInv q.1 q.2.1 q.2.2) ctx.L_gI ctx.hL_gI.le (I.gInv_cd.of_le (by norm_num))
    (fun q hq => ctx.hb_gI q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
  have hdqI := hlip_seg (fun q => I.qInv q.1 q.2.1 q.2.2) ctx.L_qI ctx.hL_qI.le (I.qInv_cd.of_le (by norm_num))
    (fun q hq => ctx.hb_qI q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
  have hmax_Fs : max |Fs.2.1 - w.2.1| |Fs.2.2 - w.2.2| ≤ 3 * ctx.C_fwd * d_v ^ 3 := by
    refine max_le (hFs_diff_z.trans ?_) hFs_diff_M
    have hd4 : d_v ^ 4 * ξ ≤ d_v ^ 3 := by
      calc d_v ^ 4 * ξ = d_v ^ 3 * (d_v * ξ) := by ring
        _ ≤ d_v ^ 3 * (1 * 1) := mul_le_mul_of_nonneg_left (mul_le_mul hd1 hξ1 hξ.1.le zero_le_one) (pow_nonneg hd.1.le 3)
        _ = d_v ^ 3 := by ring
    nlinarith only [hd4, ctx.hC_fwd, pow_nonneg hd.1.le 3]
  have hd1_diff : |w'.1 - s| ≤ ctx.L_pI * ε * (3 * ctx.C_fwd * d_v ^ 3) := by
    have heq : w'.1 - s = -ε * (I.pInv μ ε w - I.pInv μ ε Fs) := by
      have h1 := congrArg Prod.fst hGF; simp only [I.Gh_eq] at h1
      dsimp only [w']; rw [I.Gh_eq]; linarith only [h1, hs_eq]
    rw [heq, abs_mul, abs_neg, abs_of_pos hε_p]
    have hdpI' : |I.pInv μ ε w - I.pInv μ ε Fs| ≤ ctx.L_pI * (3 * ctx.C_fwd * d_v ^ 3) :=
      hdpI.trans (mul_le_mul_of_nonneg_left hmax_Fs ctx.hL_pI.le)
    calc ε * |I.pInv μ ε w - I.pInv μ ε Fs| ≤ ε * (ctx.L_pI * (3 * ctx.C_fwd * d_v ^ 3)) :=
          mul_le_mul_of_nonneg_left hdpI' hε_p.le
      _ = ctx.L_pI * ε * (3 * ctx.C_fwd * d_v ^ 3) := by ring
  have hdz_diff : |w'.2.1 - ws.2.1| ≤ |Fs.2.1 - w.2.1| + ctx.L_gI * ε * (3 * ctx.C_fwd * d_v ^ 3) := by
    have heq : w'.2.1 - ws.2.1 = (w.2.1 - Fs.2.1) - ε * (I.gInv μ ε w - I.gInv μ ε Fs) := by
      have h1 := congrArg (fun t : Three => t.2.1) hGF; simp only [I.Gh_eq] at h1
      dsimp only [w']; rw [I.Gh_eq]; linarith only [h1]
    rw [heq]; have ht := abs_sub (w.2.1 - Fs.2.1) (ε * (I.gInv μ ε w - I.gInv μ ε Fs))
    rw [abs_sub_comm w.2.1 Fs.2.1, abs_mul, abs_of_pos hε_p] at ht
    have hdgI' : |I.gInv μ ε w - I.gInv μ ε Fs| ≤ ctx.L_gI * (3 * ctx.C_fwd * d_v ^ 3) :=
      hdgI.trans (mul_le_mul_of_nonneg_left hmax_Fs ctx.hL_gI.le)
    have hmul := mul_le_mul_of_nonneg_left hdgI' hε_p.le
    linarith only [ht, hmul]
  have hdM_diff : |w'.2.2 - ws.2.2| ≤ |Fs.2.2 - w.2.2| + ctx.L_qI * (3 * ctx.C_fwd * d_v ^ 3) := by
    have heq : w'.2.2 - ws.2.2 = (w.2.2 - Fs.2.2) - (I.qInv μ ε w - I.qInv μ ε Fs) := by
      have h1 := congrArg (fun t : Three => t.2.2) hGF; simp only [I.Gh_eq] at h1
      dsimp only [w']; rw [I.Gh_eq]; linarith only [h1]
    rw [heq]; have ht := abs_sub (w.2.2 - Fs.2.2) (I.qInv μ ε w - I.qInv μ ε Fs)
    rw [abs_sub_comm w.2.2 Fs.2.2] at ht
    have hdqI' : |I.qInv μ ε w - I.qInv μ ε Fs| ≤ ctx.L_qI * (3 * ctx.C_fwd * d_v ^ 3) :=
      hdqI.trans (mul_le_mul_of_nonneg_left hmax_Fs ctx.hL_qI.le)
    linarith only [ht, hdqI']
  have hχ_lip : |χ_tr A μ w'.1 ε - χ_tr A μ s ε| ≤ (5 * ctx.M_tr) * |w'.1 - s| := by
    have heq : χ_tr A μ w'.1 ε - χ_tr A μ s ε = (A.u0 μ + B2_tr A μ * (w'.1 + s)) * (w'.1 - s) := by
      dsimp only [χ_tr]; ring
    rw [heq, abs_mul]
    have hw1_bd : |w'.1| ≤ 2 * ctx.d_tr := by
      have h1 := (ctx.hpI_bd hμ ⟨hε_p.le, hε_lt.le⟩ hd_in).2
      have heq1 : w'.1 = d_v - ε * I.pInv μ ε w := by dsimp only [w']; rw [I.Gh_eq]
      have hmul : ε * I.pInv μ ε w ≤ ε * (2 * A.k_loc μ) := mul_le_mul_of_nonneg_left h1 hε_p.le
      have hk_pos : 0 < A.k_loc μ := by linarith only [hcb.2.2.2.2.1, hk₀]
      have hp_pos : 0 ≤ I.pInv μ ε w := by linarith only [(ctx.hpI_bd hμ ⟨hε_p.le, hε_lt.le⟩ hd_in).1, hk_pos]
      rw [heq1, abs_le]; constructor <;> nlinarith only [hmul, hε_p, hshift_le, hd.1, hd_le_tr, hcb.2.2.2.2.2, hk₀, hp_pos]
    have hsum_bd : |w'.1 + s| ≤ 4 := by
      have hs_pos : 0 < s := by linarith only [hs_lo, hd.1]
      have h := abs_add_le w'.1 s
      rw [abs_of_pos hs_pos] at h
      linarith only [h, hw1_bd, hs_mem.2, hd_le_tr, ctx.hd_tr_le1]
    have hfac : |A.u0 μ + B2_tr A μ * (w'.1 + s)| ≤ 5 * ctx.M_tr := by
      have ha := abs_add_le (A.u0 μ) (B2_tr A μ * (w'.1 + s)); rw [abs_mul] at ha
      have hm := mul_le_mul hcb.2.2.1 hsum_bd (abs_nonneg _) ctx.hM_tr.le
      linarith only [ha, hcb.1, hm, ctx.hM_tr]
    exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  have hψ_lip : |ψ_tr A μ w'.1 - ψ_tr A μ s| ≤ ctx.M_tr * |w'.1 - s| := by
    rw [show ψ_tr A μ w'.1 - ψ_tr A μ s = A1_tr A μ * (w'.1 - s) by dsimp [ψ_tr]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hcb.2.1 (abs_nonneg _)
  have hC_bwd_le : ctx.C_bwd ≤ ctx.C_tr := by rw [ctx.hC_tr_eq]; exact le_max_right _ _
  have hpI := ctx.hpI_bd hμ ⟨hε_p.le, hε_lt.le⟩ hd_in
  refine ⟨?_, ?_, ?_, ?_, hpI.1, hpI.2⟩
  · have htri := abs_sub_le w'.2.1 ws.2.1 (χ_tr A μ w'.1 ε)
    rw [abs_sub_comm ws.2.1] at htri
    have h1 : |w'.2.1 - χ_tr A μ w'.1 ε| ≤ (2 * ctx.C_fwd + 3 * ctx.L_gI * ctx.C_fwd + 15 * ctx.M_tr * ctx.L_pI * ctx.C_fwd) * d_v ^ 4 * ξ := by
      have hd5 : d_v ^ 5 * ξ ≤ d_v ^ 4 * ξ := by
        calc d_v ^ 5 * ξ = (d_v ^ 4 * ξ) * d_v := by ring
          _ ≤ (d_v ^ 4 * ξ) * 1 := mul_le_mul_of_nonneg_left hd1 (mul_nonneg (pow_nonneg hd.1.le 4) hξ.1.le)
          _ = d_v ^ 4 * ξ := mul_one _
      calc _ ≤ |w'.2.1 - ws.2.1| + |χ_tr A μ w'.1 ε - χ_tr A μ s ε| := htri
        _ ≤ (2 * ctx.C_fwd * d_v ^ 4 * ξ + ctx.L_gI * (d_v ^ 2 * ξ) * (3 * ctx.C_fwd * d_v ^ 3)) +
            5 * ctx.M_tr * (ctx.L_pI * (d_v ^ 2 * ξ) * (3 * ctx.C_fwd * d_v ^ 3)) :=
            add_le_add (hdz_diff.trans (add_le_add hFs_diff_z le_rfl))
              (hχ_lip.trans (mul_le_mul_of_nonneg_left hd1_diff (by linarith only [ctx.hM_tr])))
        _ = 2 * ctx.C_fwd * d_v ^ 4 * ξ + (3 * ctx.L_gI * ctx.C_fwd + 15 * ctx.M_tr * ctx.L_pI * ctx.C_fwd) * (d_v ^ 5 * ξ) := by ring
        _ ≤ (2 * ctx.C_fwd + 3 * ctx.L_gI * ctx.C_fwd + 15 * ctx.M_tr * ctx.L_pI * ctx.C_fwd) * d_v ^ 4 * ξ := by
            have hcoef : 0 ≤ 3 * ctx.L_gI * ctx.C_fwd + 15 * ctx.M_tr * ctx.L_pI * ctx.C_fwd :=
              add_nonneg (mul_nonneg (mul_nonneg (by norm_num) ctx.hL_gI.le) ctx.hC_fwd.le)
                (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ctx.hM_tr.le) ctx.hL_pI.le) ctx.hC_fwd.le)
            have hm := mul_le_mul_of_nonneg_left hd5 hcoef
            linarith only [hm]
    have hc : 2 * ctx.C_fwd + 3 * ctx.L_gI * ctx.C_fwd + 15 * ctx.M_tr * ctx.L_pI * ctx.C_fwd ≤ ctx.C_bwd := by
      rw [ctx.hC_bwd_eq, ctx.hL_G_eq]
      have h1 : 3 * ctx.L_gI ≤ 4 * (1 + ctx.L_pI + ctx.L_gI + ctx.L_qI) := by
        linarith only [ctx.hL_pI, ctx.hL_gI, ctx.hL_qI]
      have h2 : 15 * ctx.M_tr * ctx.L_pI ≤ 15 * ctx.M_tr * (1 + ctx.L_pI + ctx.L_gI + ctx.L_qI) :=
        mul_le_mul_of_nonneg_left (by linarith only [ctx.hL_gI, ctx.hL_qI]) (by linarith only [ctx.hM_tr])
      have hsum : 2 + 3 * ctx.L_gI + 15 * ctx.M_tr * ctx.L_pI ≤
          15 * ctx.M_tr * (1 + ctx.L_pI + ctx.L_gI + ctx.L_qI) + 4 * (1 + ctx.L_pI + ctx.L_gI + ctx.L_qI) + 4 := by
        linarith only [h1, h2]
      have hmul := mul_le_mul_of_nonneg_right hsum ctx.hC_fwd.le
      linarith only [hmul]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc.trans hC_bwd_le) (pow_nonneg hd.1.le 4)) hξ.1.le)
  · have htri := abs_sub_le w'.2.2 ws.2.2 (ψ_tr A μ w'.1)
    rw [abs_sub_comm ws.2.2] at htri
    have h1 : |w'.2.2 - ψ_tr A μ w'.1| ≤ (3 * ctx.C_fwd + 3 * ctx.L_qI * ctx.C_fwd + 3 * ctx.M_tr * ctx.L_pI * ctx.C_fwd) * d_v ^ 3 := by
      have hd5 : d_v ^ 5 * ξ ≤ d_v ^ 3 := by
        calc d_v ^ 5 * ξ = d_v ^ 3 * (d_v ^ 2 * ξ) := by ring
          _ ≤ d_v ^ 3 * (1 * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul (by nlinarith only [hd.1, hd1]) hξ1 hξ.1.le zero_le_one) (pow_nonneg hd.1.le 3)
          _ = d_v ^ 3 := by ring
      calc _ ≤ |w'.2.2 - ws.2.2| + |ψ_tr A μ w'.1 - ψ_tr A μ s| := htri
        _ ≤ (3 * ctx.C_fwd * d_v ^ 3 + ctx.L_qI * (3 * ctx.C_fwd * d_v ^ 3)) +
            ctx.M_tr * (ctx.L_pI * (d_v ^ 2 * ξ) * (3 * ctx.C_fwd * d_v ^ 3)) :=
            add_le_add (hdM_diff.trans (add_le_add hFs_diff_M le_rfl))
              (hψ_lip.trans (mul_le_mul_of_nonneg_left hd1_diff ctx.hM_tr.le))
        _ = (3 * ctx.C_fwd + 3 * ctx.L_qI * ctx.C_fwd) * d_v ^ 3 + (3 * ctx.M_tr * ctx.L_pI * ctx.C_fwd) * (d_v ^ 5 * ξ) := by ring
        _ ≤ (3 * ctx.C_fwd + 3 * ctx.L_qI * ctx.C_fwd + 3 * ctx.M_tr * ctx.L_pI * ctx.C_fwd) * d_v ^ 3 := by
            have hcoef : 0 ≤ 3 * ctx.M_tr * ctx.L_pI * ctx.C_fwd :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ctx.hM_tr.le) ctx.hL_pI.le) ctx.hC_fwd.le
            have hm := mul_le_mul_of_nonneg_left hd5 hcoef
            linarith only [hm]
    have hc : 3 * ctx.C_fwd + 3 * ctx.L_qI * ctx.C_fwd + 3 * ctx.M_tr * ctx.L_pI * ctx.C_fwd ≤ ctx.C_bwd := by
      rw [ctx.hC_bwd_eq, ctx.hL_G_eq]
      have h1 : 3 * ctx.L_qI ≤ 4 * (1 + ctx.L_pI + ctx.L_gI + ctx.L_qI) := by
        linarith only [ctx.hL_pI, ctx.hL_gI, ctx.hL_qI]
      have h2 : 3 * ctx.M_tr * ctx.L_pI ≤ 15 * ctx.M_tr * (1 + ctx.L_pI + ctx.L_gI + ctx.L_qI) := by
        have hLp := mul_le_mul_of_nonneg_left (show ctx.L_pI ≤ 1 + ctx.L_pI + ctx.L_gI + ctx.L_qI by linarith only [ctx.hL_gI, ctx.hL_qI])
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) ctx.hM_tr.le)
        have h3 : 3 * ctx.M_tr * ctx.L_pI ≤ 15 * ctx.M_tr * ctx.L_pI := by
          have := mul_nonneg ctx.hM_tr.le ctx.hL_pI.le; linarith only [this]
        linarith only [hLp, h3]
      have hsum : 3 + 3 * ctx.L_qI + 3 * ctx.M_tr * ctx.L_pI ≤
          15 * ctx.M_tr * (1 + ctx.L_pI + ctx.L_gI + ctx.L_qI) + 4 * (1 + ctx.L_pI + ctx.L_gI + ctx.L_qI) + 4 := by
        linarith only [h1, h2]
      have hmul := mul_le_mul_of_nonneg_right hsum ctx.hC_fwd.le
      linarith only [hmul]
    exact h1.trans (mul_le_mul_of_nonneg_right (hc.trans hC_bwd_le) (pow_nonneg hd.1.le 3))
  · show d_v / 2 ≤ w'.1; dsimp only [w']; rw [I.Gh_eq]
    have hmul : ε * I.pInv μ ε w ≤ ε * (2 * A.k_loc μ) := mul_le_mul_of_nonneg_left hpI.2 hε_p.le
    have hk_pos : 0 < A.k_loc μ := by linarith only [hcb.2.2.2.2.1, hk₀]
    nlinarith only [hmul, hshift_le, hε_p, hk_pos]
  · show w'.1 ≤ d_v; dsimp only [w']; rw [I.Gh_eq]
    have hk_pos : 0 < A.k_loc μ := by linarith only [hcb.2.2.2.2.1, hk₀]
    have hmul : 0 ≤ ε * I.pInv μ ε w := mul_nonneg hε_p.le (by linarith only [hpI.1, hk_pos])
    linarith only [hmul]

private lemma TrialCtx.hM_contr_L {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I)
    {μ : Λ} (hμ : μ ∈ closedBall μ₀ ctx.δ₁) {d_v ξ : ℝ}
    (hd : d_v ∈ Ioc (0 : ℝ) ctx.d_tr') (hξ : ξ ∈ Ioc (0 : ℝ) ctx.ξ_tr)
    {z M₁ M₂ : ℝ}
    (h1 : (-d_v, z, M₁) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁)
    (h2 : (-d_v, z, M₂) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁) :
    |(A.Fh μ (d_v ^ 2 * ξ) (-d_v, z, M₁)).2.2 - (A.Fh μ (d_v ^ 2 * ξ) (-d_v, z, M₂)).2.2| ≤
      (1 - (3 / 4) * d_v) * |M₁ - M₂| := by
  let ε := d_v ^ 2 * ξ
  have hε_p : 0 < ε := mul_pos (sq_pos_of_pos hd.1) hξ.1
  have hd_le_tr : d_v ≤ ctx.d_tr := hd.2.trans ctx.hd_tr'_le
  have hε_le : ε ≤ ctx.d_tr ^ 2 := by
    calc d_v ^ 2 * ξ ≤ ctx.d_tr ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ hd.1.le hd_le_tr 2) (hξ.2.trans ctx.hξ_tr_le1) hξ.1.le (sq_nonneg _)
      _ = ctx.d_tr ^ 2 := mul_one _
  have hq := ctx.hq_M_bd hμ ⟨hε_p.le, hε_le⟩ (ball_subset_closedBall h1) (ball_subset_closedBall h2)
  have hbx := ctx.hb_close (-d_v) ⟨by linarith only [hd_le_tr, ctx.hd_tr_le_db], by linarith only [hd.1, ctx.hd_b]⟩
  have hM_eq : (A.Fh μ ε (-d_v, z, M₁)).2.2 - (A.Fh μ ε (-d_v, z, M₂)).2.2 =
      (M₁ + A.qFwd μ ε (-d_v, z, M₁)) - (M₂ + A.qFwd μ ε (-d_v, z, M₂)) := rfl
  rw [hM_eq]
  have htri := abs_add_le (((M₁ + A.qFwd μ ε (-d_v, z, M₁)) - (M₂ + A.qFwd μ ε (-d_v, z, M₂))) - (1 + (-d_v) * b (-d_v)) * (M₁ - M₂))
    ((1 + (-d_v) * b (-d_v)) * (M₁ - M₂))
  rw [sub_add_cancel, abs_mul] at htri
  have hb_lo : 15 / 16 ≤ b (-d_v) := by linarith only [(abs_le.mp hbx).1]
  have hb_hi : b (-d_v) ≤ 17 / 16 := by linarith only [(abs_le.mp hbx).2]
  have hpos_f : 0 ≤ 1 + (-d_v) * b (-d_v) := by nlinarith only [hb_hi, hd_le_tr, ctx.hd_tr_le_q4, hd.1]
  rw [abs_of_nonneg hpos_f] at htri
  have hε_d : ctx.L_qM * ε ≤ d_v / 16 := by
    calc ctx.L_qM * (d_v ^ 2 * ξ) = d_v * (d_v * (ctx.L_qM * ξ)) := by ring
      _ ≤ d_v * (1 * (1 / 16)) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hd_le_tr.trans ctx.hd_tr_le1) (by nlinarith only [hξ.2, ctx.hξ_tr_qM, ctx.hL_qM])
            (mul_nonneg ctx.hL_qM.le hξ.1.le) zero_le_one) hd.1.le
      _ = d_v / 16 := by ring
  have hcoef : 1 + (-d_v) * b (-d_v) + ctx.L_qM * ε ≤ 1 - (3 / 4) * d_v := by nlinarith only [hb_lo, hd.1, hε_d]
  exact htri.trans (by nlinarith only [hq, hcoef, abs_nonneg (M₁ - M₂)])

private lemma TrialCtx.hM_contr_R {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData} (ctx : TrialCtx A I)
    {μ : Λ} (hμ : μ ∈ closedBall μ₀ ctx.δ₁) {d_v ξ : ℝ}
    (hd : d_v ∈ Ioc (0 : ℝ) (ctx.d_tr' / 2)) (hξ : ξ ∈ Ioc (0 : ℝ) ctx.ξ_tr)
    {z M₁ M₂ : ℝ}
    (h1 : (d_v, z, M₁) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁)
    (h2 : (d_v, z, M₂) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁)
    (hG1 : I.Gh μ (d_v ^ 2 * ξ) (d_v, z, M₁) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁)
    (hG2 : I.Gh μ (d_v ^ 2 * ξ) (d_v, z, M₂) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁) :
    |(I.Gh μ (d_v ^ 2 * ξ) (d_v, z, M₁)).2.2 - (I.Gh μ (d_v ^ 2 * ξ) (d_v, z, M₂)).2.2| ≤
      (1 - (1 / 2) * d_v) * |M₁ - M₂| := by
  let ε := d_v ^ 2 * ξ
  have hε_p : 0 < ε := mul_pos (sq_pos_of_pos hd.1) hξ.1
  have hd_le_tr : d_v ≤ ctx.d_tr := by linarith only [hd.2, ctx.hd_tr'_le, ctx.hd_tr]
  have hε_le : ε ≤ ctx.d_tr ^ 2 := by
    calc d_v ^ 2 * ξ ≤ ctx.d_tr ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ hd.1.le hd_le_tr 2) (hξ.2.trans ctx.hξ_tr_le1) hξ.1.le (sq_nonneg _)
      _ = ctx.d_tr ^ 2 := mul_one _
  have hε1 : ε ∈ Icc (-ctx.ε₁) ctx.ε₁ :=
    ⟨by linarith only [hε_p, ctx.hε₁],
     (hε_le.trans (pow_le_pow_left₀ ctx.hd_tr.le ctx.hd_tr_le_d₂ 2)).trans ctx.hd₂_sq_le_ε₁⟩
  have h1I := ctx.hK_I_sub (show (μ, ε, (d_v, z, M₁)) ∈ ctx.K_b from ⟨hμ, hε1, ball_subset_closedBall h1⟩)
  have h2I := ctx.hK_I_sub (show (μ, ε, (d_v, z, M₂)) ∈ ctx.K_b from ⟨hμ, hε1, ball_subset_closedBall h2⟩)
  let w₁ := I.Gh μ ε (d_v, z, M₁)
  let w₂ := I.Gh μ ε (d_v, z, M₂)
  have hw1_b : w₁ ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁ := ball_subset_closedBall hG1
  have hw2_b : w₂ ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁ := ball_subset_closedBall hG2
  have hFG1 := (I.Fh_Gh μ h1I.1 ε h1I.2.1 (d_v, z, M₁) h1I.2.2).2
  have hFG2 := (I.Fh_Gh μ h2I.1 ε h2I.2.1 (d_v, z, M₂) h2I.2.2).2
  have hG_lip : ∀ (f : Λ × ℝ × Three → ℝ) (L : ℝ), 0 ≤ L →
      ContDiffOn ℝ (1 : ℕ) f ctx.U_I →
      (∀ q ∈ ctx.K_b, ‖fderiv ℝ f q‖ ≤ L) →
      |f (μ, ε, (d_v, z, M₁)) - f (μ, ε, (d_v, z, M₂))| ≤ L * |M₁ - M₂| := fun f L hL hf hb => by
    have hm := ctx.hK_b_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun q hq => ((hf.contDiffAt (ctx.hU_I_o.mem_nhds (ctx.hK_I_sub hq))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      hb (show (μ, ε, (d_v, z, M₂)) ∈ ctx.K_b from ⟨hμ, hε1, ball_subset_closedBall h2⟩)
      (show (μ, ε, (d_v, z, M₁)) ∈ ctx.K_b from ⟨hμ, hε1, ball_subset_closedBall h1⟩)
    have hdn : ‖(μ, ε, (d_v, z, M₁)) - (μ, ε, (d_v, z, M₂))‖ ≤ |M₁ - M₂| :=
      max_le (by simp) (max_le (by simp) (max_le (by simp) (max_le (by simp) (by simp))))
    simpa [Real.norm_eq_abs] using hm.trans (mul_le_mul_of_nonneg_left hdn hL)
  have hdx : |w₁.1 - w₂.1| ≤ ctx.L_G * ε * |M₁ - M₂| := by
    have h1 := hG_lip (fun q => I.pInv q.1 q.2.1 q.2.2) ctx.L_pI ctx.hL_pI.le (I.pInv_cd.of_le (by norm_num))
      (fun q hq => ctx.hb_pI q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
    have heq : w₁.1 - w₂.1 = -ε * (I.pInv μ ε (d_v, z, M₁) - I.pInv μ ε (d_v, z, M₂)) := by simp only [w₁, w₂, I.Gh_eq]; ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hε_p]
    have hL : ctx.L_pI ≤ ctx.L_G := by rw [ctx.hL_G_eq]; linarith only [ctx.hL_gI, ctx.hL_qI]
    exact (mul_le_mul_of_nonneg_left h1 hε_p.le).trans (by
      calc ε * (ctx.L_pI * |M₁ - M₂|) ≤ ε * (ctx.L_G * |M₁ - M₂|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (abs_nonneg _)) hε_p.le
        _ = ctx.L_G * ε * |M₁ - M₂| := by ring)
  have hdz : |w₁.2.1 - w₂.2.1| ≤ ctx.L_G * ε * |M₁ - M₂| := by
    have h1 := hG_lip (fun q => I.gInv q.1 q.2.1 q.2.2) ctx.L_gI ctx.hL_gI.le (I.gInv_cd.of_le (by norm_num))
      (fun q hq => ctx.hb_gI q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
    have heq : w₁.2.1 - w₂.2.1 = -ε * (I.gInv μ ε (d_v, z, M₁) - I.gInv μ ε (d_v, z, M₂)) := by simp only [w₁, w₂, I.Gh_eq]; ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hε_p]
    have hL : ctx.L_gI ≤ ctx.L_G := by rw [ctx.hL_G_eq]; linarith only [ctx.hL_pI, ctx.hL_qI]
    exact (mul_le_mul_of_nonneg_left h1 hε_p.le).trans (by
      calc ε * (ctx.L_gI * |M₁ - M₂|) ≤ ε * (ctx.L_G * |M₁ - M₂|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (abs_nonneg _)) hε_p.le
        _ = ctx.L_G * ε * |M₁ - M₂| := by ring)
  let wm : Three := (w₂.1, w₂.2.1, w₁.2.2)
  have hwm_b : wm ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁ := by
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq] at hw1_b hw2_b ⊢
    exact max_le ((le_max_left _ _).trans hw2_b) (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans hw2_b))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hw1_b)))
  have hq_base : |A.qFwd μ ε w₁ - A.qFwd μ ε wm| ≤ ctx.L_qF * (ctx.L_G * ε * |M₁ - M₂|) := by
    have hm := ctx.hK_b_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun q hq => ((A.qFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds (ctx.hK_b_sub hq))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun q hq => ctx.hb_qF q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
      (show (μ, ε, wm) ∈ ctx.K_b from ⟨hμ, hε1, hwm_b⟩) (show (μ, ε, w₁) ∈ ctx.K_b from ⟨hμ, hε1, hw1_b⟩)
    have hdn : ‖(μ, ε, w₁) - (μ, ε, wm)‖ ≤ ctx.L_G * ε * |M₁ - M₂| := by
      have hnn : 0 ≤ ctx.L_G * ε * |M₁ - M₂| :=
        mul_nonneg (mul_nonneg (by linarith only [ctx.hL_G]) hε_p.le) (abs_nonneg _)
      exact max_le (by simp; exact hnn) (max_le (by simp; exact hnn)
        (max_le hdx (max_le hdz (by change |w₁.2.2 - w₁.2.2| ≤ _; rw [sub_self, abs_zero]; exact hnn))))
    simpa [Real.norm_eq_abs] using hm.trans (mul_le_mul_of_nonneg_left hdn ctx.hL_qF.le)
  have hw2_x_ge : (7 / 8) * d_v ≤ w₂.1 ∧ w₂.1 ≤ ctx.d_tr := by
    have hpI_bd' : |I.pInv μ ε (d_v, z, M₂)| ≤ ctx.M_pI := by
      simpa [Real.norm_eq_abs] using ctx.hb_MpI μ hμ ε hε1 (d_v, z, M₂) (ball_subset_closedBall h2)
    have h1 : w₂.1 = d_v - ε * I.pInv μ ε (d_v, z, M₂) := by simp only [w₂, I.Gh_eq]
    have hsh : |ε * I.pInv μ ε (d_v, z, M₂)| ≤ d_v / 8 := by
      rw [abs_mul, abs_of_pos hε_p]
      calc d_v ^ 2 * ξ * |I.pInv μ ε (d_v, z, M₂)| =
            d_v * (d_v * (ctx.M_pI * ξ)) * (|I.pInv μ ε (d_v, z, M₂)| / ctx.M_pI) := by
              field_simp [ctx.hM_pI.ne']
        _ ≤ d_v * (1 * (1 / 8)) * 1 := by
            have hdiv : |I.pInv μ ε (d_v, z, M₂)| / ctx.M_pI ≤ 1 := (div_le_one ctx.hM_pI).mpr hpI_bd'
            have hprod : d_v * (ctx.M_pI * ξ) ≤ 1 / 8 := by
              calc d_v * (ctx.M_pI * ξ) ≤ 1 * (ctx.M_pI * ctx.ξ_tr) :=
                    mul_le_mul (hd_le_tr.trans ctx.hd_tr_le1) (mul_le_mul_of_nonneg_left hξ.2 ctx.hM_pI.le)
                      (mul_nonneg ctx.hM_pI.le hξ.1.le) zero_le_one
                _ ≤ 1 / 8 := by linarith only [ctx.hξ_tr_pI]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hprod]) hd.1.le) hdiv
              (div_nonneg (abs_nonneg _) ctx.hM_pI.le) (by linarith only [hd.1])
        _ = d_v / 8 := by ring
    rw [h1]
    exact ⟨by linarith only [(abs_le.mp hsh).2], by linarith only [(abs_le.mp hsh).1, hd.2, ctx.hd_tr'_le, ctx.hd_tr]⟩
  have hM_lo : (1 + (3 / 4) * d_v) * |w₁.2.2 - w₂.2.2| ≤ |(w₁.2.2 + A.qFwd μ ε wm) - (w₂.2.2 + A.qFwd μ ε w₂)| := by
    have hq := ctx.hq_M_bd hμ ⟨hε_p.le, hε_le⟩ hwm_b hw2_b
    have hbx := ctx.hb_close w₂.1 ⟨by linarith only [hw2_x_ge.1, hd.1, ctx.hd_b], hw2_x_ge.2.trans ctx.hd_tr_le_db⟩
    have hpos_f : 0 ≤ 1 + w₂.1 * b w₂.1 := by nlinarith only [(abs_le.mp hbx).1, hw2_x_ge.1, hd.1]
    have hrev := abs_sub_abs_le_abs_sub
      ((w₁.2.2 + A.qFwd μ ε wm) - (w₂.2.2 + A.qFwd μ ε w₂))
      (((w₁.2.2 + A.qFwd μ ε wm) - (w₂.2.2 + A.qFwd μ ε w₂)) - (1 + w₂.1 * b w₂.1) * (w₁.2.2 - w₂.2.2))
    rw [show ((w₁.2.2 + A.qFwd μ ε wm) - (w₂.2.2 + A.qFwd μ ε w₂)) -
        (((w₁.2.2 + A.qFwd μ ε wm) - (w₂.2.2 + A.qFwd μ ε w₂)) - (1 + w₂.1 * b w₂.1) * (w₁.2.2 - w₂.2.2)) =
        (1 + w₂.1 * b w₂.1) * (w₁.2.2 - w₂.2.2) by ring, abs_mul, abs_of_nonneg hpos_f] at hrev
    have hε_d : ctx.L_qM * ε ≤ d_v / 16 := by
      calc ctx.L_qM * (d_v ^ 2 * ξ) = d_v * (d_v * (ctx.L_qM * ξ)) := by ring
        _ ≤ d_v * (1 * (1 / 16)) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hd_le_tr.trans ctx.hd_tr_le1) (by nlinarith only [hξ.2, ctx.hξ_tr_qM, ctx.hL_qM])
              (mul_nonneg ctx.hL_qM.le hξ.1.le) zero_le_one) hd.1.le
        _ = d_v / 16 := by ring
    have hcoef : 1 + (3 / 4) * d_v ≤ 1 + w₂.1 * b w₂.1 - ctx.L_qM * ε := by
      have hb_lo : 15 / 16 ≤ b w₂.1 := by linarith only [(abs_le.mp hbx).1]
      nlinarith only [hb_lo, hw2_x_ge.1, hd.1, hε_d]
    have hrev' : (1 + w₂.1 * b w₂.1) * |w₁.2.2 - w₂.2.2| - ctx.L_qM * ε * |w₁.2.2 - w₂.2.2| ≤
        |(w₁.2.2 + A.qFwd μ ε wm) - (w₂.2.2 + A.qFwd μ ε w₂)| := by
      have := abs_sub_abs_le_abs_sub ((1 + w₂.1 * b w₂.1) * (w₁.2.2 - w₂.2.2))
        (-(((w₁.2.2 + A.qFwd μ ε wm) - (w₂.2.2 + A.qFwd μ ε w₂)) - (1 + w₂.1 * b w₂.1) * (w₁.2.2 - w₂.2.2)))
      rw [show (1 + w₂.1 * b w₂.1) * (w₁.2.2 - w₂.2.2) -
          -(((w₁.2.2 + A.qFwd μ ε wm) - (w₂.2.2 + A.qFwd μ ε w₂)) - (1 + w₂.1 * b w₂.1) * (w₁.2.2 - w₂.2.2)) =
          (w₁.2.2 + A.qFwd μ ε wm) - (w₂.2.2 + A.qFwd μ ε w₂) by ring,
          abs_neg, abs_mul, abs_of_nonneg hpos_f] at this
      linarith only [this, hq]
    nlinarith only [hrev', hcoef, abs_nonneg (w₁.2.2 - w₂.2.2)]
  have hM12_eq : M₁ - M₂ = (w₁.2.2 + A.qFwd μ ε wm) - (w₂.2.2 + A.qFwd μ ε w₂) + (A.qFwd μ ε w₁ - A.qFwd μ ε wm) := by
    have e1 : w₁.2.2 + A.qFwd μ ε w₁ = M₁ := congrArg (fun t : Three => t.2.2) hFG1
    have e2 : w₂.2.2 + A.qFwd μ ε w₂ = M₂ := congrArg (fun t : Three => t.2.2) hFG2
    linarith only [e1, e2]
  have htri : |(w₁.2.2 + A.qFwd μ ε wm) - (w₂.2.2 + A.qFwd μ ε w₂)| ≤ |M₁ - M₂| + ctx.L_qF * ctx.L_G * ε * |M₁ - M₂| := by
    have h := abs_sub (M₁ - M₂) (A.qFwd μ ε w₁ - A.qFwd μ ε wm)
    rw [show (M₁ - M₂) - (A.qFwd μ ε w₁ - A.qFwd μ ε wm) = (w₁.2.2 + A.qFwd μ ε wm) - (w₂.2.2 + A.qFwd μ ε w₂) by linarith only [hM12_eq]] at h
    linarith only [h, hq_base]
  have hε_qF : ctx.L_qF * ctx.L_G * ε ≤ d_v / 16 := by
    calc ctx.L_qF * ctx.L_G * (d_v ^ 2 * ξ) = d_v * (d_v * (ctx.L_qF * ctx.L_G * ξ)) := by ring
      _ ≤ d_v * (1 * (1 / 16)) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hd_le_tr.trans ctx.hd_tr_le1)
            (by have := mul_le_mul_of_nonneg_left hξ.2 (mul_nonneg ctx.hL_qF.le (by linarith only [ctx.hL_G])); linarith only [this, ctx.hξ_tr_qF])
            (mul_nonneg (mul_nonneg ctx.hL_qF.le (by linarith only [ctx.hL_G])) hξ.1.le) zero_le_one) hd.1.le
      _ = d_v / 16 := by ring
  have hmul_c : (1 + (3 / 4) * d_v) * (1 - (1 / 2) * d_v) ≥ 1 + d_v / 16 := by
    nlinarith only [hd.1, hd_le_tr, ctx.hd_tr_le_q4]
  have hcomb : (1 + (3 / 4) * d_v) * |w₁.2.2 - w₂.2.2| ≤ (1 + (3 / 4) * d_v) * ((1 - (1 / 2) * d_v) * |M₁ - M₂|) :=
    hM_lo.trans (htri.trans (by nlinarith only [hε_qF, hmul_c, abs_nonneg (M₁ - M₂)]))
  exact le_of_mul_le_mul_left hcomb (by linarith only [hd.1])

private theorem exists_trialCtx (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData) :
    Nonempty (TrialCtx A I) := by
  have hk₀ : 0 < A.k_loc μ₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hmem0 : (μ₀, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)) ∈ A.heightDom := by
    refine ⟨mem_ball_self A.hδ_a, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, ?_⟩
    rw [show fromHeight (A.a μ₀) 0 (0, 0, A.k_loc μ₀) = 0 by simp [fromHeight]]
    exact mem_ball_self A.hr_box
  obtain ⟨s_hd, hs_hd, hhd_sub⟩ := Metric.eventually_nhds_iff.mp (A.isOpen_heightDom.mem_nhds hmem0)
  have hμ_nhd : ∀ᶠ μ in 𝓝 μ₀,
      A.k_loc μ₀ / 2 ≤ A.k_loc μ ∧ A.k_loc μ ≤ 2 * A.k_loc μ₀ ∧
      |A.k_loc μ - A.k_loc μ₀| < min (I.r_h / 8) (s_hd / 8) := by
    have hc := A.k_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self A.hδ_a))
    have hlt := hc.eventually (Ioo_mem_nhds (by linarith only [hk₀] : A.k_loc μ₀ / 2 < A.k_loc μ₀)
      (by linarith only [hk₀] : A.k_loc μ₀ < 2 * A.k_loc μ₀))
    have hm : 0 < min (I.r_h / 8) (s_hd / 8) := lt_min (div_pos I.hr_h (by norm_num)) (div_pos hs_hd (by norm_num))
    have hd := hc.eventually (Ioo_mem_nhds (by linarith only [hm] : A.k_loc μ₀ - min (I.r_h / 8) (s_hd / 8) < A.k_loc μ₀)
      (by linarith only [hm] : A.k_loc μ₀ < A.k_loc μ₀ + min (I.r_h / 8) (s_hd / 8)))
    filter_upwards [hlt, hd] with μ h1 h2
    exact ⟨h1.1.le, h1.2.le, abs_lt.mpr ⟨by linarith only [h2.1], by linarith only [h2.2]⟩⟩
  obtain ⟨δ_k, hδ_k, hδ_k_sub⟩ := Metric.eventually_nhds_iff.mp hμ_nhd
  let δ₁ := min (min (I.δ_inv / 2) (δ_k / 2)) (s_hd / 4)
  let ε₁ := min (I.ε_inv / 2) (s_hd / 4)
  let r₁ := min (I.r_h / 2) (s_hd / 4)
  have hδ₁ : 0 < δ₁ := lt_min (lt_min (half_pos I.hδ_inv) (half_pos hδ_k)) (by positivity)
  have hε₁ : 0 < ε₁ := lt_min (half_pos I.hε_inv) (by positivity)
  have hr₁ : 0 < r₁ := lt_min (half_pos I.hr_h) (by positivity)
  have hbox_hd : ∀ μ ∈ closedBall μ₀ δ₁, ∀ ε ∈ Icc (-ε₁) ε₁,
      ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r₁,
        μ ∈ ball μ₀ I.δ_inv ∧ ε ∈ Ioo (-I.ε_inv) I.ε_inv ∧
        w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h ∧ (μ, ε, w) ∈ A.heightDom := fun μ hμ ε hε w hw => by
    have hμ_d : dist μ μ₀ ≤ δ₁ := mem_closedBall.mp hμ
    have hε_d : |ε| ≤ ε₁ := abs_le.mpr hε
    have hw_d : dist w ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ≤ r₁ := mem_closedBall.mp hw
    refine ⟨mem_ball.mpr (hμ_d.trans_lt (by linarith only [min_le_left (I.δ_inv / 2) (δ_k / 2), min_le_left (min (I.δ_inv / 2) (δ_k / 2)) (s_hd / 4), I.hδ_inv])),
      abs_lt.mp (hε_d.trans_lt (by linarith only [min_le_left (I.ε_inv / 2) (s_hd / 4), I.hε_inv])),
      mem_ball.mpr (hw_d.trans_lt (by linarith only [min_le_left (I.r_h / 2) (s_hd / 4), I.hr_h])),
      hhd_sub (by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero]
        exact max_lt (hμ_d.trans_lt (by linarith only [min_le_right (min (I.δ_inv / 2) (δ_k / 2)) (s_hd / 4), hs_hd]))
          (max_lt (hε_d.trans_lt (by linarith only [min_le_right (I.ε_inv / 2) (s_hd / 4), hs_hd]))
            (hw_d.trans_lt (by linarith only [min_le_right (I.r_h / 2) (s_hd / 4), hs_hd]))))⟩
  have hc_sub_a : closedBall μ₀ δ₁ ⊆ ball μ₀ A.δ_a := fun μ hμ =>
    ball_subset_ball I.hδ_le (hbox_hd μ hμ 0 ⟨by linarith only [hε₁], hε₁.le⟩ (0, 0, A.k_loc μ₀) (mem_closedBall_self hr₁.le)).1
  obtain ⟨M_u, hMu⟩ := (isCompact_closedBall μ₀ δ₁).exists_bound_of_continuousOn (((u0_cd A).continuousOn).mono hc_sub_a)
  obtain ⟨M_A1, hMA1⟩ := (isCompact_closedBall μ₀ δ₁).exists_bound_of_continuousOn (((A1_tr_cd A).continuousOn).mono hc_sub_a)
  obtain ⟨M_B2, hMB2⟩ := (isCompact_closedBall μ₀ δ₁).exists_bound_of_continuousOn (((B2_tr_cd A).continuousOn).mono hc_sub_a)
  obtain ⟨M_B0, hMB0⟩ := (isCompact_closedBall μ₀ δ₁).exists_bound_of_continuousOn (((B0_tr_cd A).continuousOn).mono hc_sub_a)
  let M_tr : ℝ := max (max (max M_u M_A1) (max M_B2 M_B0)) 1
  have hM_tr : 0 < M_tr := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcoeff_bd : ∀ μ ∈ closedBall μ₀ δ₁,
      |A.u0 μ| ≤ M_tr ∧ |A1_tr A μ| ≤ M_tr ∧ |B2_tr A μ| ≤ M_tr ∧ |B0_tr A μ| ≤ M_tr ∧
      A.k_loc μ₀ / 2 ≤ A.k_loc μ ∧ A.k_loc μ ≤ 2 * A.k_loc μ₀ := fun μ hμ => by
    have hμk := hδ_k_sub (by have := (mem_closedBall.mp hμ).trans ((min_le_left _ _).trans (min_le_right _ _)); linarith only [this, hδ_k])
    have hu : |A.u0 μ| ≤ M_u := by simpa [Real.norm_eq_abs] using hMu μ hμ
    have hA1 : |A1_tr A μ| ≤ M_A1 := by simpa [Real.norm_eq_abs] using hMA1 μ hμ
    have hB2 : |B2_tr A μ| ≤ M_B2 := by simpa [Real.norm_eq_abs] using hMB2 μ hμ
    have hB0 : |B0_tr A μ| ≤ M_B0 := by simpa [Real.norm_eq_abs] using hMB0 μ hμ
    exact ⟨hu.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
      hA1.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
      hB2.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))),
      hB0.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))),
      hμk.1, hμk.2.1⟩
  let d₂ : ℝ := min (min (1 : ℝ) (Real.sqrt ε₁)) (min (r₁ / (4 * (M_tr + 1))) (min (I.r_h / (16 * (M_tr + 1))) (s_hd / (16 * (M_tr + 1)))))
  have hd₂ : 0 < d₂ := lt_min (lt_min one_pos (Real.sqrt_pos.mpr hε₁))
    (lt_min (div_pos hr₁ (by positivity)) (lt_min (div_pos I.hr_h (by positivity)) (div_pos hs_hd (by positivity))))
  have hd₂_le1 : d₂ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hd₂_sq_le_ε₁ : d₂ ^ 2 ≤ ε₁ :=
    (pow_le_pow_left₀ hd₂.le ((min_le_left _ _).trans (min_le_right _ _)) 2).trans_eq (Real.sq_sqrt hε₁.le)
  have hd_r_eq : d₂ ≤ r₁ / (4 * (M_tr + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have htr_in_box : ∀ μ ∈ closedBall μ₀ δ₁, ∀ ε ∈ Icc (-d₂ ^ 2) (d₂ ^ 2), ∀ x ∈ Icc (-d₂) d₂,
      (x, χ_tr A μ x ε, ψ_tr A μ x) ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r₁ := fun μ hμ ε hε x hx => by
    have hcb := hcoeff_bd μ hμ
    have hμk := hδ_k_sub (by have := (mem_closedBall.mp hμ).trans ((min_le_left _ _).trans (min_le_right _ _)); linarith only [this, hδ_k])
    have hx_a : |x| ≤ d₂ := abs_le.mpr hx
    have hε_a : |ε| ≤ d₂ ^ 2 := abs_le.mpr hε
    have hd_M : d₂ * (M_tr + 1) ≤ r₁ / 4 := by
      have := (le_div_iff₀ (by linarith only [hM_tr] : 0 < 4 * (M_tr + 1))).mp hd_r_eq; linarith only [this]
    have h1 : |x| ≤ r₁ := hx_a.trans (by nlinarith only [hd_M, hM_tr, hr₁])
    have h2 : |χ_tr A μ x ε| ≤ r₁ := by
      dsimp only [χ_tr]
      have hx2 : x ^ 2 ≤ d₂ := TrialCtx.sq_le_of_abs_le_one hd₂.le hd₂_le1 hx_a
      have hε1 : |ε| ≤ d₂ := hε_a.trans (by nlinarith only [hd₂, hd₂_le1])
      have ha := abs_add_le (A.u0 μ * x + B2_tr A μ * x ^ 2) (B0_tr A μ * ε)
      have hb := abs_add_le (A.u0 μ * x) (B2_tr A μ * x ^ 2)
      rw [abs_mul (B0_tr A μ) ε] at ha
      rw [abs_mul (A.u0 μ) x, abs_mul (B2_tr A μ) (x ^ 2), abs_of_nonneg (sq_nonneg x)] at hb
      have m1 := mul_le_mul hcb.1 hx_a (abs_nonneg _) hM_tr.le
      have m2 := mul_le_mul hcb.2.2.1 hx2 (sq_nonneg x) hM_tr.le
      have m3 := mul_le_mul hcb.2.2.2.1 hε1 (abs_nonneg _) hM_tr.le
      nlinarith only [ha, hb, m1, m2, m3, hd₂, hM_tr, hd_M, hr₁]
    have h3 : |ψ_tr A μ x - A.k_loc μ₀| ≤ r₁ := by
      dsimp only [ψ_tr]
      have hA : |A1_tr A μ * x| ≤ r₁ / 4 := by
        rw [abs_mul]
        have hm := mul_le_mul hcb.2.1 hx_a (abs_nonneg x) hM_tr.le
        nlinarith only [hm, hd_M, hd₂, hM_tr]
      have hk_r : |A.k_loc μ - A.k_loc μ₀| ≤ r₁ / 2 := by
        have hd_I : |A.k_loc μ - A.k_loc μ₀| ≤ I.r_h / 8 := hμk.2.2.le.trans (min_le_left _ _)
        have hd_s : |A.k_loc μ - A.k_loc μ₀| ≤ s_hd / 8 := hμk.2.2.le.trans (min_le_right _ _)
        change |A.k_loc μ - A.k_loc μ₀| ≤ min (I.r_h / 2) (s_hd / 4) / 2
        have hmin : min (I.r_h / 2) (s_hd / 4) / 2 = min (I.r_h / 4) (s_hd / 8) := by
          rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]; congr 1 <;> ring
        rw [hmin]; exact le_min (by linarith only [hd_I, I.hr_h]) hd_s
      have htri := abs_add_le (A.k_loc μ - A.k_loc μ₀) (A1_tr A μ * x)
      rw [show A.k_loc μ + A1_tr A μ * x - A.k_loc μ₀ = (A.k_loc μ - A.k_loc μ₀) + A1_tr A μ * x by ring]
      linarith only [htri, hA, hk_r, hr₁]
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le (by change |x - 0| ≤ r₁; rw [sub_zero]; exact h1)
      (max_le (by change |χ_tr A μ x ε - 0| ≤ r₁; rw [sub_zero]; exact h2) h3)
  let w_tr : Λ × ℝ × ℝ → Three := fun q => (q.2.2, χ_tr A q.1 q.2.2 q.2.1, ψ_tr A q.1 q.2.2)
  let U_tr : Set (Λ × ℝ × ℝ) := {q | q.1 ∈ ball μ₀ A.δ_a ∧ (q.1, q.2.1, w_tr q) ∈ A.heightDom}
  have hw_tr_cd : ContDiffOn ℝ (3 : ℕ) (fun q : Λ × ℝ × ℝ => (q.1, q.2.1, w_tr q)) (ball μ₀ A.δ_a ×ˢ univ) := fun q hq => by
    have hu := (((u0_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))).comp q contDiffAt_fst
    have hk := (((k_loc_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))).comp q contDiffAt_fst
    have hA1 := ((A1_tr_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).comp q contDiffAt_fst
    have hB2 := ((B2_tr_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).comp q contDiffAt_fst
    have hB0 := ((B0_tr_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).comp q contDiffAt_fst
    have hχ := ((hu.mul contDiffAt_snd.snd).add (hB2.mul (contDiffAt_snd.snd.pow 2))).add (hB0.mul contDiffAt_snd.fst)
    have hψ := hk.add (hA1.mul contDiffAt_snd.snd)
    exact (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.prodMk (hχ.prodMk hψ)))).contDiffWithinAt
  have hU_tr_o : IsOpen U_tr := by
    have heq : U_tr = (ball μ₀ A.δ_a ×ˢ univ) ∩ (fun q : Λ × ℝ × ℝ => (q.1, q.2.1, w_tr q)) ⁻¹' A.heightDom := by
      ext q; simp [U_tr]
    rw [heq]; exact hw_tr_cd.continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ) A.isOpen_heightDom
  have hK_sub_U : closedBall μ₀ δ₁ ×ˢ (Icc (-d₂ ^ 2) (d₂ ^ 2) ×ˢ Icc (-d₂) d₂) ⊆ U_tr := fun q hq => by
    have hε' : q.2.1 ∈ Icc (-ε₁) ε₁ := ⟨by linarith only [hq.2.1.1, hd₂_sq_le_ε₁], hq.2.1.2.trans hd₂_sq_le_ε₁⟩
    exact ⟨hc_sub_a hq.1, (hbox_hd q.1 hq.1 q.2.1 hε' _ (htr_in_box q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)).2.2.2⟩
  let D1 : Λ × ℝ × ℝ → ℝ := fun q =>
    let p := A.pFwd q.1 q.2.1 (w_tr q)
    A.gFwd q.1 q.2.1 (w_tr q) - (A.u0 q.1 + 2 * B2_tr A q.1 * q.2.2) * p - B2_tr A q.1 * q.2.1 * p ^ 2
  let D2 : Λ × ℝ × ℝ → ℝ := fun q =>
    A.qFwd q.1 q.2.1 (w_tr q) - q.2.1 * A1_tr A q.1 * A.pFwd q.1 q.2.1 (w_tr q)
  have hD1_cd : ContDiffOn ℝ (3 : ℕ) D1 U_tr := fun q hq => by
    have hw := hw_tr_cd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hq.1, trivial⟩)
    have hpa := ((A.pFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hq.2)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).comp q hw
    have hga := ((A.gFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hq.2)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).comp q hw
    have hu := (((u0_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (5 : ℕ))).comp q contDiffAt_fst
    have hB2 := ((B2_tr_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).comp q contDiffAt_fst
    exact ((hga.sub ((hu.add ((contDiffAt_const.mul hB2).mul contDiffAt_snd.snd)).mul hpa)).sub
      ((hB2.mul contDiffAt_snd.fst).mul (hpa.pow 2))).contDiffWithinAt
  have hD2_cd : ContDiffOn ℝ (3 : ℕ) D2 U_tr := fun q hq => by
    have hw := hw_tr_cd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hq.1, trivial⟩)
    have hpa := ((A.pFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hq.2)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).comp q hw
    have hqa := ((A.qFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hq.2)).of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ))).comp q hw
    have hA1 := ((A1_tr_cd A).contDiffAt (isOpen_ball.mem_nhds hq.1)).comp q contDiffAt_fst
    exact (hqa.sub ((contDiffAt_snd.fst.mul hA1).mul hpa)).contDiffWithinAt
  have hD1_x1 := contDiffOn_deriv_last (m := 2) hU_tr_o hD1_cd
  have hD1_x2 := contDiffOn_deriv_last (m := 1) hU_tr_o hD1_x1
  have hD1_e1 := contDiffOn_deriv_mid (m := 2) hU_tr_o hD1_cd
  have hD2_x1 := contDiffOn_deriv_last (m := 2) hU_tr_o hD2_cd
  have hD2_x2 := contDiffOn_deriv_last (m := 1) hU_tr_o hD2_x1
  have hD2_x3 := contDiffOn_deriv_last (m := 0) hU_tr_o hD2_x2
  have hD2_e1 := contDiffOn_deriv_mid (m := 2) hU_tr_o hD2_cd
  have hD2_e2 := contDiffOn_deriv_mid (m := 1) hU_tr_o hD2_e1
  have hD2_x1_e1 := contDiffOn_deriv_mid (m := 1) hU_tr_o hD2_x1
  have hD2_x2_e1 := contDiffOn_deriv_mid (m := 0) hU_tr_o hD2_x2
  obtain ⟨M_1x2, hM_1x2, hb_1x2⟩ := exists_unif_bound_3 μ₀ hδ₁ (sq_pos_of_pos hd₂) hd₂ (hD1_x2.continuousOn.mono hK_sub_U)
  obtain ⟨M_1e1, hM_1e1, hb_1e1⟩ := exists_unif_bound_3 μ₀ hδ₁ (sq_pos_of_pos hd₂) hd₂ (hD1_e1.continuousOn.mono hK_sub_U)
  obtain ⟨M_2x3, hM_2x3, hb_2x3⟩ := exists_unif_bound_3 μ₀ hδ₁ (sq_pos_of_pos hd₂) hd₂ (hD2_x3.continuousOn.mono hK_sub_U)
  obtain ⟨M_2e2, hM_2e2, hb_2e2⟩ := exists_unif_bound_3 μ₀ hδ₁ (sq_pos_of_pos hd₂) hd₂ (hD2_e2.continuousOn.mono hK_sub_U)
  obtain ⟨M_2x1e, hM_2x1e, hb_2x1e⟩ := exists_unif_bound_3 μ₀ hδ₁ (sq_pos_of_pos hd₂) hd₂ (hD2_x1_e1.continuousOn.mono hK_sub_U)
  obtain ⟨M_2x2e, hM_2x2e, hb_2x2e⟩ := exists_unif_bound_3 μ₀ hδ₁ (sq_pos_of_pos hd₂) hd₂ (hD2_x2_e1.continuousOn.mono hK_sub_U)
  let K_b := closedBall μ₀ δ₁ ×ˢ (Icc (-ε₁) ε₁ ×ˢ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r₁)
  let U_I := ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h)
  have hK_b_sub : K_b ⊆ A.heightDom := fun q hq => (hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).2.2.2
  have hK_I_sub : K_b ⊆ U_I := fun q hq =>
    ⟨(hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).1,
     (hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).2.1,
     (hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).2.2.1⟩
  have hU_I_o : IsOpen U_I := isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
  obtain ⟨L_p, hL_p, hb_p⟩ := exists_unif_bound_box μ₀ ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)
    ((A.pFwd_cd.fderiv_of_isOpen A.isOpen_heightDom (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 6)).continuousOn.mono hK_b_sub)
  obtain ⟨L_pI, hL_pI, hb_pI⟩ := exists_unif_bound_box μ₀ ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)
    ((I.pInv_cd.fderiv_of_isOpen hU_I_o (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 5)).continuousOn.mono hK_I_sub)
  obtain ⟨L_gI, hL_gI, hb_gI⟩ := exists_unif_bound_box μ₀ ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)
    ((I.gInv_cd.fderiv_of_isOpen hU_I_o (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 5)).continuousOn.mono hK_I_sub)
  obtain ⟨L_qI, hL_qI, hb_qI⟩ := exists_unif_bound_box μ₀ ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)
    ((I.qInv_cd.fderiv_of_isOpen hU_I_o (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 6)).continuousOn.mono hK_I_sub)
  obtain ⟨L_qF, hL_qF, hb_qF⟩ := exists_unif_bound_box μ₀ ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)
    ((A.qFwd_cd.fderiv_of_isOpen A.isOpen_heightDom (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 6)).continuousOn.mono hK_b_sub)
  obtain ⟨M_pI, hM_pI, hb_MpI⟩ := exists_unif_bound_box μ₀ ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)
    (I.pInv_cd.continuousOn.mono hK_I_sub)
  have hq_e_cd : ContDiffOn ℝ (1 : ℕ) (fun q : Λ × ℝ × Three =>
      deriv (fun M' : ℝ => A.qFwd q.1 q.2.1 (q.2.2.1, q.2.2.2.1, M')) q.2.2.2.2) A.heightDom := by
    have hfd : ContDiffOn ℝ (1 : ℕ) (fun q : Λ × ℝ × Three => fderiv ℝ (fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2) q (0, 0, (0, 0, 1))) A.heightDom :=
      ((A.qFwd_cd.fderiv_of_isOpen A.isOpen_heightDom (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 6)).of_le (by norm_num)).clm_apply contDiffOn_const
    refine hfd.congr fun q hq => ?_
    have hd := (A.qFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hq)).differentiableAt (by norm_num)
    have hγ : HasDerivAt (fun M' : ℝ => (q.1, q.2.1, (q.2.2.1, q.2.2.2.1, M'))) ((0 : Λ), (0 : ℝ), ((0 : ℝ), (0 : ℝ), (1 : ℝ))) q.2.2.2.2 :=
      (hasDerivAt_const _ q.1).prodMk ((hasDerivAt_const _ q.2.1).prodMk
        ((hasDerivAt_const _ q.2.2.1).prodMk ((hasDerivAt_const _ q.2.2.2.1).prodMk (hasDerivAt_id' _))))
    exact (hd.hasFDerivAt.comp_hasDerivAt q.2.2.2.2 hγ).deriv
  have hq_e_mid : ContDiffOn ℝ (1 : ℕ) (fun q : Λ × ℝ × Three =>
      deriv (fun ε' : ℝ => deriv (fun M' : ℝ => A.qFwd q.1 ε' (q.2.2.1, q.2.2.2.1, M')) q.2.2.2.2) q.2.1) A.heightDom := by
    have hq_dM_cd : ContDiffOn ℝ (2 : ℕ) (fun q : Λ × ℝ × Three => fderiv ℝ (fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2) q (0, 0, (0, 0, 1))) A.heightDom :=
      ((A.qFwd_cd.fderiv_of_isOpen A.isOpen_heightDom (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 6)).of_le (by norm_num)).clm_apply contDiffOn_const
    have hfd := ((hq_dM_cd.fderiv_of_isOpen A.isOpen_heightDom (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      (contDiffOn_const (c := ((0 : Λ), (1 : ℝ), (0 : Three)))))
    refine hfd.congr fun q hq => ?_
    have hev : (fun ε' : ℝ => deriv (fun M' : ℝ => A.qFwd q.1 ε' (q.2.2.1, q.2.2.2.1, M')) q.2.2.2.2) =ᶠ[𝓝 q.2.1]
        fun ε' => fderiv ℝ (fun p : Λ × ℝ × Three => A.qFwd p.1 p.2.1 p.2.2) (q.1, ε', q.2.2) (0, 0, (0, 0, 1)) := by
      have hc : Continuous (fun ε' : ℝ => (q.1, ε', q.2.2)) := continuous_const.prodMk (continuous_id.prodMk continuous_const)
      filter_upwards [hc.continuousAt.tendsto.eventually (A.isOpen_heightDom.mem_nhds hq)] with ε' hε'
      have hε_mem : (q.1, ε', q.2.2) ∈ A.heightDom := hε'
      have hd := (A.qFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hε_mem)).differentiableAt (by norm_num)
      have hγ : HasDerivAt (fun M' : ℝ => (q.1, ε', (q.2.2.1, q.2.2.2.1, M'))) ((0 : Λ), (0 : ℝ), ((0 : ℝ), (0 : ℝ), (1 : ℝ))) q.2.2.2.2 :=
        (hasDerivAt_const _ q.1).prodMk ((hasDerivAt_const _ ε').prodMk
          ((hasDerivAt_const _ q.2.2.1).prodMk ((hasDerivAt_const _ q.2.2.2.1).prodMk (hasDerivAt_id' _))))
      exact (hd.hasFDerivAt.comp_hasDerivAt q.2.2.2.2 hγ).deriv
    rw [hev.deriv_eq]
    have hd := (hq_dM_cd.contDiffAt (A.isOpen_heightDom.mem_nhds hq)).differentiableAt (by norm_num)
    have hγ : HasDerivAt (fun ε' : ℝ => (q.1, ε', q.2.2)) ((0 : Λ), (1 : ℝ), (0 : Three)) q.2.1 :=
      (hasDerivAt_const _ q.1).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ q.2.2))
    exact (hd.hasFDerivAt.comp_hasDerivAt q.2.1 hγ).deriv
  obtain ⟨L_qM, hL_qM, hb_qM⟩ := exists_unif_bound_box μ₀ ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) (hq_e_mid.continuousOn.mono hK_b_sub)
  have hb_near1 : ∃ d_b : ℝ, 0 < d_b ∧ d_b ≤ 1 ∧ ∀ x ∈ Icc (-d_b) d_b, |b x - 1| ≤ 1 / 16 := by
    have hc := b_contDiff.continuous.continuousAt (x := (0 : ℝ))
    have hmem : ∀ᶠ x in 𝓝 (0 : ℝ), b x ∈ Ioo (1 - 1 / 16) (1 + 1 / 16) :=
      hc.eventually (by rw [b_zero]; exact Ioo_mem_nhds (by norm_num) (by norm_num))
    obtain ⟨d_b, hd_b, hsub⟩ := Metric.eventually_nhds_iff.mp hmem
    refine ⟨min (d_b / 2) 1, lt_min (half_pos hd_b) one_pos, min_le_right _ _, fun x hx => ?_⟩
    have h := hsub (by rw [Real.dist_eq, sub_zero]; exact (abs_le.mpr hx).trans_lt (by linarith only [min_le_left (d_b / 2) 1, hd_b]))
    exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  obtain ⟨d_b, hd_b, _, hb_close⟩ := hb_near1
  let L_all := max (max L_p L_pI) (max L_qM 1)
  have hL_all : 1 ≤ L_all := le_trans (le_max_right _ _) (le_max_right _ _)
  let L_G : ℝ := 1 + L_pI + L_gI + L_qI
  have hL_G : 1 ≤ L_G := by dsimp [L_G]; linarith only [hL_pI, hL_gI, hL_qI]
  let d_tr := min (min (min d₂ d_b) (1 / 4)) (min (A.k_loc μ₀ / (16 * L_all * (3 * M_tr + 2))) (1 / (16 * L_qM)))
  have hd_tr : 0 < d_tr := lt_min (lt_min (lt_min hd₂ hd_b) (by norm_num)) (lt_min (by positivity) (by positivity))
  have hd_tr_le_d₂ : d_tr ≤ d₂ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hd_tr_le_db : d_tr ≤ d_b := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hd_tr_le_q4 : d_tr ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hd_tr_le1 : d_tr ≤ 1 := by linarith only [hd_tr_le_q4]
  have hd_tr_L : d_tr * L_all * (3 * M_tr + 2) ≤ A.k_loc μ₀ / 16 := by
    have hd_tr_k : d_tr ≤ A.k_loc μ₀ / (16 * L_all * (3 * M_tr + 2)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 16 * L_all * (3 * M_tr + 2))).mp hd_tr_k
    linarith only [h2]
  let M_D : ℝ := max (max M_1x2 M_1e1) (max (max M_2x3 M_2e2) (max M_2x1e M_2x2e))
  let C_fwd : ℝ := 2 * M_D + 2 * M_tr * (16 * A.k_loc μ₀ ^ 2 + 1) + 1
  have hC_fwd : 0 < C_fwd := by
    have hMD : 0 < M_D := lt_of_lt_of_le hM_1x2 ((le_max_left _ _).trans (le_max_left _ _))
    positivity
  let ξ_tr : ℝ := min (min (1 : ℝ) (1 / (16 * A.k_loc μ₀ + 8 * M_pI + 1))) (min (1 / (16 * L_qM + 1)) (1 / (16 * L_qF * L_G + 1)))
  have hξ_tr : 0 < ξ_tr := lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hξ_tr_k : 8 * A.k_loc μ₀ * ξ_tr ≤ 1 / 2 := by
    have h1 : ξ_tr ≤ 1 / (16 * A.k_loc μ₀ + 8 * M_pI + 1) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 16 * A.k_loc μ₀ + 8 * M_pI + 1)).mp h1
    nlinarith only [h2, hξ_tr, hM_pI]
  have hξ_tr_pI : M_pI * ξ_tr ≤ 1 / 8 := by
    have h1 : ξ_tr ≤ 1 / (16 * A.k_loc μ₀ + 8 * M_pI + 1) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 16 * A.k_loc μ₀ + 8 * M_pI + 1)).mp h1
    nlinarith only [h2, hξ_tr, hk₀]
  have hξ_tr_qM : L_qM * ξ_tr ≤ 1 / 16 := by
    have h1 : ξ_tr ≤ 1 / (16 * L_qM + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 16 * L_qM + 1)).mp h1
    linarith only [h2, hξ_tr]
  have hξ_tr_qF : L_qF * L_G * ξ_tr ≤ 1 / 16 := by
    have h1 : ξ_tr ≤ 1 / (16 * L_qF * L_G + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 16 * L_qF * L_G + 1)).mp h1
    linarith only [h2, hξ_tr]
  let d_tr' : ℝ := min d_tr (min (r₁ / (4 * (3 * C_fwd + 1))) 1)
  have hd_tr' : 0 < d_tr' := lt_min hd_tr (lt_min (by positivity) one_pos)
  have hd_tr'_le : d_tr' ≤ d_tr := min_le_left _ _
  have hd_tr'_C : 3 * C_fwd * d_tr' ^ 2 ≤ r₁ / 4 := by
    have h1 : d_tr' ≤ r₁ / (4 * (3 * C_fwd + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : d_tr' ^ 2 ≤ d_tr' := by nlinarith only [hd_tr', hd_tr'_le, hd_tr_le1]
    have h3 := (le_div_iff₀ (by positivity : 0 < 4 * (3 * C_fwd + 1))).mp h1
    nlinarith only [h2, h3, hd_tr', hC_fwd]
  let C_bwd : ℝ := (15 * M_tr * L_G + 4 * L_G + 4) * C_fwd + 1
  let C_tr : ℝ := max C_fwd C_bwd
  exact ⟨{
    s_hd := s_hd, δ_k := δ_k, δ₁ := δ₁, ε₁ := ε₁, r₁ := r₁, M_tr := M_tr, d₂ := d₂, d_b := d_b
    M_1x2 := M_1x2, M_1e1 := M_1e1, M_2x3 := M_2x3, M_2e2 := M_2e2, M_2x1e := M_2x1e, M_2x2e := M_2x2e
    L_p := L_p, L_pI := L_pI, L_gI := L_gI, L_qI := L_qI, L_qF := L_qF, L_qM := L_qM, M_pI := M_pI
    L_all := L_all, L_G := L_G, d_tr := d_tr, M_D := M_D, C_fwd := C_fwd, ξ_tr := ξ_tr, d_tr' := d_tr'
    C_bwd := C_bwd, C_tr := C_tr, w_tr := w_tr, U_tr := U_tr, D1 := D1, D2 := D2
    hs_hd := hs_hd, hδ_k := hδ_k, hδ₁ := hδ₁, hε₁ := hε₁, hr₁ := hr₁, hM_tr := hM_tr, hd₂ := hd₂
    hd₂_le1 := hd₂_le1, hd₂_sq_le_ε₁ := hd₂_sq_le_ε₁, hd_r_eq := hd_r_eq
    hδ₁_le_I := (min_le_left _ _).trans (min_le_left _ _)
    hδ₁_le_k := (min_le_left _ _).trans (min_le_right _ _)
    hr₁_eq := rfl
    hδ_k_sub := hδ_k_sub, hbox_hd := hbox_hd, hc_sub_a := hc_sub_a, hcoeff_bd := hcoeff_bd
    htr_in_box := htr_in_box, hw_tr_eq := fun _ => rfl, hw_tr_cd := hw_tr_cd, hU_tr_o := hU_tr_o
    hK_sub_U := hK_sub_U, hU_tr_hd := fun _ hq => hq
    hD1_eq := fun _ => rfl, hD2_eq := fun _ => rfl, hD1_cd := hD1_cd, hD2_cd := hD2_cd
    hD2_x1 := hD2_x1, hD2_x2 := hD2_x2
    hM_1x2 := hM_1x2, hM_1e1 := hM_1e1, hM_2x3 := hM_2x3, hM_2e2 := hM_2e2, hM_2x1e := hM_2x1e, hM_2x2e := hM_2x2e
    hb_1x2 := hb_1x2, hb_1e1 := hb_1e1, hb_2x3 := hb_2x3, hb_2e2 := hb_2e2, hb_2x1e := hb_2x1e, hb_2x2e := hb_2x2e
    hL_p := hL_p, hL_pI := hL_pI, hL_gI := hL_gI, hL_qI := hL_qI, hL_qF := hL_qF, hL_qM := hL_qM, hM_pI := hM_pI
    hb_p := hb_p, hb_pI := hb_pI, hb_gI := hb_gI, hb_qI := hb_qI, hb_qF := hb_qF, hb_MpI := hb_MpI
    hq_e_cd := hq_e_cd, hb_qM := hb_qM, hd_b := hd_b, hb_close := hb_close
    hL_all := hL_all, hL_p_le := (le_max_left _ _).trans (le_max_left _ _)
    hL_pI_le := (le_max_right _ _).trans (le_max_left _ _)
    hL_G_eq := rfl, hL_G := hL_G
    hd_tr := hd_tr, hd_tr_le_d₂ := hd_tr_le_d₂, hd_tr_le_db := hd_tr_le_db
    hd_tr_le_q4 := hd_tr_le_q4, hd_tr_le1 := hd_tr_le1, hd_tr_L := hd_tr_L
    hM_D_pos := lt_of_lt_of_le hM_1x2 ((le_max_left _ _).trans (le_max_left _ _))
    hM_1x2_le := (le_max_left _ _).trans (le_max_left _ _)
    hM_1e1_le := (le_max_right _ _).trans (le_max_left _ _)
    hM_2x3_le := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    hM_2e2_le := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    hM_2x1e_le := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    hM_2x2e_le := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    hC_fwd_eq := rfl, hC_fwd := hC_fwd
    hξ_tr := hξ_tr, hξ_tr_le1 := (min_le_left _ _).trans (min_le_left _ _)
    hξ_tr_k := hξ_tr_k, hξ_tr_pI := hξ_tr_pI, hξ_tr_qM := hξ_tr_qM, hξ_tr_qF := hξ_tr_qF
    hd_tr' := hd_tr', hd_tr'_le := hd_tr'_le, hd_tr'_C := hd_tr'_C
    hC_bwd_eq := rfl, hC_tr_eq := rfl, hC_tr := lt_of_lt_of_le hC_fwd (le_max_left _ _)
  }⟩

/-- Existence of `TrialData A I` using 1D Taylor remainders + compactness on a small box. -/
theorem exists_trial_data (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData) :
    Nonempty (TrialData A I) := by
  obtain ⟨ctx⟩ := exists_trialCtx A I
  refine ⟨{
    δ_tr := ctx.δ₁, d_tr := ctx.d_tr', ξ_tr := ctx.ξ_tr, r_tr := ctx.r₁
    C_tr := ctx.C_tr, M_tr := ctx.M_tr
    hδ_tr := ctx.hδ₁, hδ_le := ctx.hδ₁_le_I.trans (by linarith only [I.hδ_inv])
    hd_tr := ctx.hd_tr', hd_tr_le1 := ctx.hd_tr'_le.trans ctx.hd_tr_le1
    hξ_tr := ctx.hξ_tr, hξ_tr_le1 := ctx.hξ_tr_le1
    hr_tr := ctx.hr₁, hr_tr_le := by rw [ctx.hr₁_eq]; exact (min_le_left _ _).trans (by linarith only [I.hr_h])
    hC_tr := ctx.hC_tr, hM_tr := ctx.hM_tr
    coeff_bd := fun μ hμ => ctx.hcoeff_bd μ (ball_subset_closedBall hμ)
    in_hball := fun μ hμ ε hε x hx => by
      have hμc := ball_subset_closedBall hμ
      have hε_tr : ε ∈ Icc (0 : ℝ) (ctx.d_tr ^ 2) := ⟨hε.1, hε.2.trans (pow_le_pow_left₀ ctx.hd_tr'.le ctx.hd_tr'_le 2)⟩
      have hx_tr : x ∈ Icc (-ctx.d_tr) ctx.d_tr := ⟨by linarith only [hx.1, ctx.hd_tr'_le], hx.2.trans ctx.hd_tr'_le⟩
      have hε2 : ε ∈ Icc (-ctx.d₂ ^ 2) (ctx.d₂ ^ 2) :=
        ⟨by linarith only [hε_tr.1, sq_nonneg ctx.d₂], hε_tr.2.trans (pow_le_pow_left₀ ctx.hd_tr.le ctx.hd_tr_le_d₂ 2)⟩
      have hx2 : x ∈ Icc (-ctx.d₂) ctx.d₂ := ⟨by linarith only [hx_tr.1, ctx.hd_tr_le_d₂], hx_tr.2.trans ctx.hd_tr_le_d₂⟩
      have hε1 : ε ∈ Icc (-ctx.ε₁) ctx.ε₁ :=
        ⟨by linarith only [hε_tr.1, ctx.hε₁],
         (hε_tr.2.trans (pow_le_pow_left₀ ctx.hd_tr.le ctx.hd_tr_le_d₂ 2)).trans ctx.hd₂_sq_le_ε₁⟩
      have h34 := ctx.hwb_lt hμc hε_tr hx_tr
      have hmem_b : (x, χ_tr A μ x ε, ψ_tr A μ x) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r₁ := by
        rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
        refine max_lt ?_ (max_lt ?_ ?_)
        · change |x - 0| < ctx.r₁; rw [sub_zero]; linarith only [(le_max_left _ _).trans h34, ctx.hr₁]
        · change |χ_tr A μ x ε - 0| < ctx.r₁; rw [sub_zero]; linarith only [((le_max_left _ _).trans (le_max_right _ _)).trans h34, ctx.hr₁]
        · change |ψ_tr A μ x - A.k_loc μ₀| < ctx.r₁; linarith only [((le_max_right _ _).trans (le_max_right _ _)).trans h34, ctx.hr₁]
      exact ⟨hmem_b, (ctx.hbox_hd μ hμc ε hε1 _ (ctx.htr_in_box μ hμc ε hε2 x hx2)).2.2.2⟩
    fwd_p_bd := fun μ hμ ε hε x hx =>
      ctx.hp_bd (ball_subset_closedBall hμ) ⟨hε.1.le, hε.2.le.trans (pow_le_pow_left₀ ctx.hd_tr'.le ctx.hd_tr'_le 2)⟩
        ⟨by linarith only [hx.1, ctx.hd_tr'_le], hx.2.trans ctx.hd_tr'_le⟩
    fwd_def := fun μ hμ ε hε x hx => by
      have h := ctx.hfwd_def (ball_subset_closedBall hμ)
        ⟨hε.1, hε.2.trans_le (pow_le_pow_left₀ ctx.hd_tr'.le ctx.hd_tr'_le 2)⟩
        ⟨by linarith only [hx.1, ctx.hd_tr'_le], hx.2.trans ctx.hd_tr'_le⟩
      have hle : ctx.C_fwd ≤ ctx.C_tr := by rw [ctx.hC_tr_eq]; exact le_max_left _ _
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hε.1.le) (add_nonneg (sq_nonneg x) hε.1.le)),
             h.2.trans (mul_le_mul_of_nonneg_right hle (by linarith only [pow_nonneg (abs_nonneg x) 3, mul_nonneg (abs_nonneg x) hε.1.le, sq_nonneg ε]))⟩
    bwd_def := fun μ hμ d_v hd ξ hξ => ctx.hbwd_def (ball_subset_closedBall hμ) hd hξ
    M_contr_L := fun μ hμ d_v hd ξ hξ z M₁ M₂ h1 h2 => ctx.hM_contr_L (ball_subset_closedBall hμ) hd hξ h1 h2
    M_contr_R := fun μ hμ d_v hd ξ hξ z M₁ M₂ h1 h2 hG1 hG2 => ctx.hM_contr_R (ball_subset_closedBall hμ) hd hξ h1 h2 hG1 hG2
  }⟩

/-! ### 5. Inward `O(d²)` supersolution on both exact sheets -/

/-- Rescaled trial ratio `u_P(μ, σ, d, ξ) = χ_tr(μ, σ d, d² ξ) / (σ d)` for `σ ∈ {-1, 1}`. -/
def u_P (A : AdaptedLocalData d μ₀) (μ : Λ) (σ d_v ξ : ℝ) : ℝ :=
  A.u0 μ + σ * (B2_tr A μ + B0_tr A μ * ξ) * d_v

/-- Exact left inward height `m_L(μ, d, ξ, u)` (`x = -d < 0`, `ε = d² ξ`). -/
def m_L (A : AdaptedLocalData d μ₀) {I : A.HeightInverseData} (G : InwardGraphData A I)
    (μ : Λ) (d_v ξ u : ℝ) : ℝ :=
  A.m0 μ u + G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u)

/-- Exact right inward height `m_R(μ, d, ξ, u)` (`x = +d > 0`, `ε = d² ξ`). -/
def m_R (A : AdaptedLocalData d μ₀) {I : A.HeightInverseData} (G : InwardGraphData A I)
    (μ : Λ) (d_v ξ u : ℝ) : ℝ :=
  A.m0 μ u + G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u)

/-- Left trial-vs-exact height defect at `x = -d`, `ε = d² ξ`. -/
def E_L (A : AdaptedLocalData d μ₀) {I : A.HeightInverseData} (G : InwardGraphData A I)
    (μ : Λ) (d_v ξ : ℝ) : ℝ :=
  |m_L A G μ d_v ξ (u_P A μ (-1) d_v ξ) - ψ_tr A μ (-d_v)|

/-- Right trial-vs-exact height defect at `x = +d`, `ε = d² ξ`. -/
def E_R (A : AdaptedLocalData d μ₀) {I : A.HeightInverseData} (G : InwardGraphData A I)
    (μ : Λ) (d_v ξ : ℝ) : ℝ :=
  |m_R A G μ d_v ξ (u_P A μ 1 d_v ξ) - ψ_tr A μ d_v|

lemma mul_u_P_eq_χ_tr (A : AdaptedLocalData d μ₀) (μ : Λ) {σ : ℝ} (hσ : σ ^ 2 = 1) (d_v ξ : ℝ) :
    (σ * d_v) * u_P A μ σ d_v ξ = χ_tr A μ (σ * d_v) (d_v ^ 2 * ξ) := by
  dsimp only [u_P, χ_tr]
  linear_combination B0_tr A μ * d_v ^ 2 * ξ * hσ

/-- Opaque context structure for the inward `O(d²)` supersolution theorem. -/
private structure SupCtx (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (T : TrialData A I) where
  δ₂ : ℝ
  r_s : ℝ
  ε_s : ℝ
  M_e : ℝ
  L_m : ℝ
  L_p : ℝ
  L_g : ℝ
  L_pI : ℝ
  L_gI : ℝ
  C_ϑ_max : ℝ
  C_m : ℝ
  C_m0 : ℝ
  C_e : ℝ
  d₂ : ℝ
  ξ₂ : ℝ
  K₂ : ℝ
  hδ₂ : 0 < δ₂
  hδ₂_g : δ₂ ≤ G.δ_g
  hδ₂_tr : δ₂ ≤ T.δ_tr
  hδ₂_I : δ₂ ≤ I.δ_inv
  hr_s : 0 < r_s
  hr_s_tr : r_s ≤ T.r_tr
  hε_s : 0 < ε_s
  hε_s_I : ε_s ≤ I.ε_inv
  hM_e : 0 < M_e
  hM_e_ge1 : 1 ≤ M_e
  hL_m : 0 < L_m
  hL_m_eq : L_m = M_e + 8 * G.γ
  hL_p : 0 < L_p
  hL_g : 0 < L_g
  hL_pI : 0 < L_pI
  hL_gI : 0 < L_gI
  hC_ϑ : 0 < C_ϑ_max
  hC_m : 0 < C_m
  hC_m_eq : C_m = G.K_sup + 2 * C_ϑ_max * T.M_tr + 2 * M_e * T.M_tr
  hC_m0 : 0 < C_m0
  hC_m0_eq : C_m0 = C_m + T.M_tr
  hC_e : 0 < C_e
  hC_e_eq : C_e = 3 * T.C_tr + 4 * L_m * T.C_tr + 1
  hd₂ : 0 < d₂
  hd₂_g : d₂ ≤ G.d₀
  hd₂_tr : d₂ ≤ T.d_tr / 2
  hd₂_le1 : d₂ ≤ 1
  hd₂_le_half : d₂ ≤ 1 / 2
  hd₂_sq_ε : d₂ ^ 2 ≤ ε_s
  hd₂_k : d₂ * (L_p + L_pI) * (3 * T.M_tr + C_m + 2) ≤ A.k_loc μ₀ / 16
  hd₂_r : d₂ * (2 * T.M_tr + C_m + 2) ≤ r_s / 4
  hd₂_ru : 2 * T.M_tr * d₂ ≤ G.r_u / 4
  hk_r : ∀ μ ∈ closedBall μ₀ δ₂, |A.k_loc μ - A.k_loc μ₀| ≤ r_s / 4
  hξ₂ : 0 < ξ₂
  hξ₂_L : ξ₂ ≤ G.ξ_L / 4
  hξ₂_R : ξ₂ ≤ G.ξ_R / 4
  hξ₂_tr : ξ₂ ≤ T.ξ_tr
  hξ₂_le1 : ξ₂ ≤ 1
  hξ₂_k : 8 * A.k_loc μ₀ * ξ₂ ≤ 1 / 16
  hξ₂_abs_L : (T.M_tr * L_p + 2 * L_m * (L_g + 5 * T.M_tr * L_p)) * ξ₂ ≤ 3 / 8
  hξ₂_abs_R : (T.M_tr * L_pI + 2 * L_m * (L_gI + 5 * T.M_tr * L_pI)) * ξ₂ ≤ 1 / 8
  hd₂_G : d₂ * (G.K_sup + (4 * C_ϑ_max + M_e) * (C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) + 4 * T.C_tr + 2 * T.M_tr + C_m + 2) ≤ r_s / 4
  hK₂ : 0 < K₂
  hK₂_e : 4 * C_e ≤ K₂
  hK₂_base : 4 * C_m0 / d₂ ≤ K₂
  hC_ϑ_L : G.E_L.C_ϑ ≤ C_ϑ_max
  hC_ϑ_R : G.E_R.C_ϑ ≤ C_ϑ_max
  he_bd : ∀ μ ∈ closedBall μ₀ δ₂, |e (A.a μ)| ≤ M_e
  hb_p : ∀ μ ∈ closedBall μ₀ δ₂, ∀ ε ∈ Icc (-ε_s) ε_s,
    ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_s,
      ‖fderiv ℝ (fun q : Λ × ℝ × Three => A.pFwd q.1 q.2.1 q.2.2) (μ, ε, w)‖ ≤ L_p
  hb_g : ∀ μ ∈ closedBall μ₀ δ₂, ∀ ε ∈ Icc (-ε_s) ε_s,
    ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_s,
      ‖fderiv ℝ (fun q : Λ × ℝ × Three => A.gFwd q.1 q.2.1 q.2.2) (μ, ε, w)‖ ≤ L_g
  hb_pI : ∀ μ ∈ closedBall μ₀ δ₂, ∀ ε ∈ Icc (-ε_s) ε_s,
    ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_s,
      ‖fderiv ℝ (fun q : Λ × ℝ × Three => I.pInv q.1 q.2.1 q.2.2) (μ, ε, w)‖ ≤ L_pI
  hb_gI : ∀ μ ∈ closedBall μ₀ δ₂, ∀ ε ∈ Icc (-ε_s) ε_s,
    ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_s,
      ‖fderiv ℝ (fun q : Λ × ℝ × Three => I.gInv q.1 q.2.1 q.2.2) (μ, ε, w)‖ ≤ L_gI
  hbox_hd : ∀ μ ∈ closedBall μ₀ δ₂, ∀ ε ∈ Icc (-ε_s) ε_s,
    ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_s,
      (μ, ε, w) ∈ A.heightDom ∧
      μ ∈ ball μ₀ I.δ_inv ∧ ε ∈ Ioo (-I.ε_inv) I.ε_inv ∧
      w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h

private abbrev SupCtx.K_s {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : SupCtx A I G T) :
    Set (Λ × ℝ × Three) :=
  closedBall μ₀ ctx.δ₂ ×ˢ (Icc (-ctx.ε_s) ctx.ε_s ×ˢ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_s)

private lemma SupCtx.hK_s_cv {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : SupCtx A I G T) :
    Convex ℝ ctx.K_s := (convex_closedBall _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _))

private lemma SupCtx.hδ_sub_a {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : SupCtx A I G T)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ₂) : μ ∈ ball μ₀ A.δ_a :=
  ball_subset_ball (ctx.hδ₂_I.trans I.hδ_le) hμ

private lemma SupCtx.uP_close {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : SupCtx A I G T)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ₂) {σ d_v ξ : ℝ} (hσ : |σ| = 1)
    (hd : d_v ∈ Ioc (0 : ℝ) ctx.d₂) (hξ : ξ ∈ Ioc (0 : ℝ) ctx.ξ₂) :
    |u_P A μ σ d_v ξ - A.u0 μ| ≤ 2 * T.M_tr * d_v ∧
    u_P A μ σ d_v ξ ∈ Icc (A.u0 μ - G.r_u / 2) (A.u0 μ + G.r_u / 2) := by
  have hcb := T.coeff_bd μ (ball_subset_ball ctx.hδ₂_tr hμ)
  have hξ1 : ξ ≤ 1 := hξ.2.trans ctx.hξ₂_le1
  have h1 : |u_P A μ σ d_v ξ - A.u0 μ| ≤ 2 * T.M_tr * d_v := by
    dsimp only [u_P]
    rw [show A.u0 μ + σ * (B2_tr A μ + B0_tr A μ * ξ) * d_v - A.u0 μ =
        σ * (B2_tr A μ + B0_tr A μ * ξ) * d_v by ring,
        abs_mul, abs_mul, hσ, one_mul, abs_of_pos hd.1]
    have ha := abs_add_le (B2_tr A μ) (B0_tr A μ * ξ)
    rw [abs_mul, abs_of_pos hξ.1] at ha
    have hm := mul_le_mul_of_nonneg_right hcb.2.2.2.1 hξ.1.le
    have hξM : T.M_tr * ξ ≤ T.M_tr := by
      calc T.M_tr * ξ ≤ T.M_tr * 1 := mul_le_mul_of_nonneg_left hξ1 T.hM_tr.le
        _ = T.M_tr := mul_one _
    exact mul_le_mul_of_nonneg_right (by linarith only [ha, hcb.2.2.1, hm, hξM]) hd.1.le
  have h2 : 2 * T.M_tr * d_v ≤ G.r_u / 4 := by
    have := mul_le_mul_of_nonneg_left hd.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) T.hM_tr.le)
    linarith only [this, ctx.hd₂_ru]
  have h3 := abs_le.mp h1
  exact ⟨h1, ⟨by linarith only [h3.1, h2, G.hr_u], by linarith only [h3.2, h2, G.hr_u]⟩⟩

private lemma SupCtx.m_apriori {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : SupCtx A I G T)
    (pos : Bool) {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ₂) {d_v ξ : ℝ}
    (hd : d_v ∈ Ioc (0 : ℝ) ctx.d₂) (hξ : ξ ∈ Ioc (0 : ℝ) ctx.ξ₂) :
    let σ := if pos then (1 : ℝ) else (-1 : ℝ)
    let u := u_P A μ σ d_v ξ
    let M := if pos then m_R A G μ d_v ξ u else m_L A G μ d_v ξ u
    let E := if pos then E_R A G μ d_v ξ else E_L A G μ d_v ξ
    |M - A.k_loc μ| ≤ ctx.C_m * d_v ∧
    E ≤ ctx.C_m0 * d_v ∧
    (σ * d_v, σ * d_v * u, M) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_s ∧
    (σ * d_v, σ * d_v * u, M) ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) T.r_tr := by
  have hσ_abs : |if pos then (1 : ℝ) else (-1 : ℝ)| = 1 := by cases pos <;> norm_num
  have hu_bd := ctx.uP_close hμ hσ_abs hd hξ
  have he_bd := ctx.he_bd μ (ball_subset_closedBall hμ)
  have hcb := T.coeff_bd μ (ball_subset_ball ctx.hδ₂_tr hμ)
  have hμg := ball_subset_ball ctx.hδ₂_g hμ
  have hϑ_bd : |if pos then G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u_P A μ 1 d_v ξ)
                      else G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u_P A μ (-1) d_v ξ)| ≤
      (G.K_sup + 2 * ctx.C_ϑ_max * T.M_tr) * d_v := by
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlam : Real.log d_v ≤ Real.log G.d₀ := Real.log_le_log hd.1 (hd.2.trans ctx.hd₂_g)
      have hE_in : ξ / G.ξ_L ∈ Ioc (0 : ℝ) 1 :=
        ⟨div_pos hξ.1 G.hξ_L, (div_le_one G.hξ_L).mpr (by linarith only [hξ.2, ctx.hξ₂_L, G.hξ_L])⟩
      have hsup := G.L_sup μ hμg (Real.log d_v, ξ / G.ξ_L, u_P A μ (-1) d_v ξ) hlam hE_in
      dsimp only at hsup
      rw [Real.exp_log hd.1, G.θbar_L_eq, G.hξ_L_eq] at hsup
      have hμE : μ ∈ ball μ₀ G.E_L.δ_m := ball_subset_ball G.hδ_L hμg
      have hθ0 := G.E_L.θbar_u0 μ hμE (ξ / G.ξ_L) ⟨hE_in.1.le, hE_in.2⟩
      have hθ_lip : |G.E_L.θbar G.E_L.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_L, u_P A μ (-1) d_v ξ) -
          G.E_L.θbar G.E_L.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_L, A.u0 μ)| ≤
          G.E_L.C_ϑ * G.E_L.ξ₀ * (ξ / G.ξ_L) * |u_P A μ (-1) d_v ξ - A.u0 μ| := by
        let φ : ℝ → ℝ := fun s => G.E_L.θbar G.E_L.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_L, s)
        have hcd := (G.E_L.θbar_cdb μ hμE).contDiff
        have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := φ) (f' := fun s => fderiv ℝ (G.E_L.θbar G.E_L.ξ₀ (A.v1ParamOf μ)) (ξ / G.ξ_L, s) (0, 1))
          (fun s _ => (((hcd.differentiable (by norm_num) (ξ / G.ξ_L, s)).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_const s (ξ / G.ξ_L)).prodMk (hasDerivAt_id' s)))).hasDerivWithinAt)
          (fun s _ => by
            simpa [Real.norm_eq_abs, abs_of_pos hE_in.1] using
              G.E_L.θbar_du_bd μ hμE (ξ / G.ξ_L, s))
          (mem_univ (A.u0 μ)) (mem_univ (u_P A μ (-1) d_v ξ))
        simpa [φ, Real.norm_eq_abs] using hm
      rw [hθ0, sub_zero] at hθ_lip
      have hξ_canc : G.E_L.ξ₀ * (ξ / G.ξ_L) = ξ := by
        rw [← G.hξ_L_eq]; field_simp [G.hξ_L.ne']
      rw [mul_assoc G.E_L.C_ϑ G.E_L.ξ₀ (ξ / G.ξ_L), hξ_canc] at hθ_lip
      have hθ_bd : |G.E_L.θbar G.E_L.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_L, u_P A μ (-1) d_v ξ)| ≤
          2 * ctx.C_ϑ_max * T.M_tr * d_v := by
        have h1 : G.E_L.C_ϑ * ξ ≤ ctx.C_ϑ_max := by
          calc G.E_L.C_ϑ * ξ ≤ ctx.C_ϑ_max * 1 :=
                mul_le_mul ctx.hC_ϑ_L (hξ.2.trans ctx.hξ₂_le1) hξ.1.le ctx.hC_ϑ.le
            _ = ctx.C_ϑ_max := mul_one _
        calc _ ≤ (G.E_L.C_ϑ * ξ) * |u_P A μ (-1) d_v ξ - A.u0 μ| := by linarith only [hθ_lip]
          _ ≤ ctx.C_ϑ_max * (2 * T.M_tr * d_v) := mul_le_mul h1 (by simpa using hu_bd.1) (abs_nonneg _) ctx.hC_ϑ.le
          _ = 2 * ctx.C_ϑ_max * T.M_tr * d_v := by ring
      have htri := abs_add_le
        (G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u_P A μ (-1) d_v ξ) -
          G.E_L.θbar G.E_L.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_L, u_P A μ (-1) d_v ξ))
        (G.E_L.θbar G.E_L.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_L, u_P A μ (-1) d_v ξ))
      rw [sub_add_cancel] at htri
      rw [G.hξ_L_eq] at hθ_bd htri ⊢
      have hsum : G.K_sup * d_v + 2 * ctx.C_ϑ_max * T.M_tr * d_v = (G.K_sup + 2 * ctx.C_ϑ_max * T.M_tr) * d_v := by ring
      linarith only [htri, hsup, hθ_bd, hsum]
    · simp only [↓reduceIte]
      have hlam : Real.log d_v ≤ Real.log G.d₀ := Real.log_le_log hd.1 (hd.2.trans ctx.hd₂_g)
      have hE_in : ξ / G.ξ_R ∈ Ioc (0 : ℝ) 1 :=
        ⟨div_pos hξ.1 G.hξ_R, (div_le_one G.hξ_R).mpr (by linarith only [hξ.2, ctx.hξ₂_R, G.hξ_R])⟩
      have hsup := G.R_sup μ hμg (Real.log d_v, ξ / G.ξ_R, u_P A μ 1 d_v ξ) hlam hE_in
      dsimp only at hsup
      rw [Real.exp_log hd.1, G.θbar_R_eq, G.hξ_R_eq] at hsup
      have hμE : μ ∈ ball μ₀ G.E_R.δ_m := ball_subset_ball G.hδ_R hμg
      have hθ0 := G.E_R.θbar_u0 μ hμE (ξ / G.ξ_R) ⟨hE_in.1.le, hE_in.2⟩
      have hθ_lip : |G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_R, u_P A μ 1 d_v ξ) -
          G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_R, A.u0 μ)| ≤
          G.E_R.C_ϑ * G.E_R.ξ₀ * (ξ / G.ξ_R) * |u_P A μ 1 d_v ξ - A.u0 μ| := by
        let φ : ℝ → ℝ := fun s => G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_R, s)
        have hcd := (G.E_R.θbar_cdb μ hμE).contDiff
        have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := φ) (f' := fun s => fderiv ℝ (G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ)) (ξ / G.ξ_R, s) (0, 1))
          (fun s _ => (((hcd.differentiable (by norm_num) (ξ / G.ξ_R, s)).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_const s (ξ / G.ξ_R)).prodMk (hasDerivAt_id' s)))).hasDerivWithinAt)
          (fun s _ => by
            simpa [Real.norm_eq_abs, abs_of_pos hE_in.1] using
              G.E_R.θbar_du_bd μ hμE (ξ / G.ξ_R, s))
          (mem_univ (A.u0 μ)) (mem_univ (u_P A μ 1 d_v ξ))
        simpa [φ, Real.norm_eq_abs] using hm
      rw [hθ0, sub_zero] at hθ_lip
      have hξ_canc : G.E_R.ξ₀ * (ξ / G.ξ_R) = ξ := by
        rw [← G.hξ_R_eq]; field_simp [G.hξ_R.ne']
      rw [mul_assoc G.E_R.C_ϑ G.E_R.ξ₀ (ξ / G.ξ_R), hξ_canc] at hθ_lip
      have hθ_bd : |G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_R, u_P A μ 1 d_v ξ)| ≤
          2 * ctx.C_ϑ_max * T.M_tr * d_v := by
        have h1 : G.E_R.C_ϑ * ξ ≤ ctx.C_ϑ_max := by
          calc G.E_R.C_ϑ * ξ ≤ ctx.C_ϑ_max * 1 :=
                mul_le_mul ctx.hC_ϑ_R (hξ.2.trans ctx.hξ₂_le1) hξ.1.le ctx.hC_ϑ.le
            _ = ctx.C_ϑ_max := mul_one _
        calc _ ≤ (G.E_R.C_ϑ * ξ) * |u_P A μ 1 d_v ξ - A.u0 μ| := by linarith only [hθ_lip]
          _ ≤ ctx.C_ϑ_max * (2 * T.M_tr * d_v) := mul_le_mul h1 (by simpa using hu_bd.1) (abs_nonneg _) ctx.hC_ϑ.le
          _ = 2 * ctx.C_ϑ_max * T.M_tr * d_v := by ring
      have htri := abs_add_le
        (G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u_P A μ 1 d_v ξ) -
          G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_R, u_P A μ 1 d_v ξ))
        (G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ / G.ξ_R, u_P A μ 1 d_v ξ))
      rw [sub_add_cancel] at htri
      rw [G.hξ_R_eq] at hθ_bd htri ⊢
      have hsum : G.K_sup * d_v + 2 * ctx.C_ϑ_max * T.M_tr * d_v = (G.K_sup + 2 * ctx.C_ϑ_max * T.M_tr) * d_v := by ring
      linarith only [htri, hsup, hθ_bd, hsum]
  have hM_bd : |((if pos then m_R A G μ d_v ξ (u_P A μ 1 d_v ξ)
                         else m_L A G μ d_v ξ (u_P A μ (-1) d_v ξ))) - A.k_loc μ| ≤ ctx.C_m * d_v := by
    have hm0_bd : ∀ σ : ℝ, |σ| = 1 → |A.m0 μ (u_P A μ σ d_v ξ) - A.k_loc μ| ≤ 2 * ctx.M_e * T.M_tr * d_v :=
      fun σ hσ => by
        dsimp only [AdaptedLocalData.m0]
        rw [show A.k_loc μ - e (A.a μ) * (u_P A μ σ d_v ξ - A.u0 μ) - A.k_loc μ =
            -(e (A.a μ) * (u_P A μ σ d_v ξ - A.u0 μ)) by ring, abs_neg, abs_mul]
        calc |e (A.a μ)| * |u_P A μ σ d_v ξ - A.u0 μ|
            ≤ ctx.M_e * (2 * T.M_tr * d_v) := mul_le_mul he_bd (ctx.uP_close hμ hσ hd hξ).1 (abs_nonneg _) ctx.hM_e.le
          _ = 2 * ctx.M_e * T.M_tr * d_v := by ring
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, m_L] at hϑ_bd ⊢
      have ht := abs_add_le (A.m0 μ (u_P A μ (-1) d_v ξ) - A.k_loc μ)
        (G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u_P A μ (-1) d_v ξ))
      rw [show A.m0 μ (u_P A μ (-1) d_v ξ) - A.k_loc μ + G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u_P A μ (-1) d_v ξ) =
          A.m0 μ (u_P A μ (-1) d_v ξ) + G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u_P A μ (-1) d_v ξ) - A.k_loc μ by ring] at ht
      have hm := hm0_bd (-1) (by norm_num)
      rw [ctx.hC_m_eq]; linarith only [ht, hm, hϑ_bd]
    · simp only [↓reduceIte, m_R] at hϑ_bd ⊢
      have ht := abs_add_le (A.m0 μ (u_P A μ 1 d_v ξ) - A.k_loc μ)
        (G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u_P A μ 1 d_v ξ))
      rw [show A.m0 μ (u_P A μ 1 d_v ξ) - A.k_loc μ + G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u_P A μ 1 d_v ξ) =
          A.m0 μ (u_P A μ 1 d_v ξ) + G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u_P A μ 1 d_v ξ) - A.k_loc μ by ring] at ht
      have hm := hm0_bd 1 (by norm_num)
      rw [ctx.hC_m_eq]; linarith only [ht, hm, hϑ_bd]
  have hψ_bd : |ψ_tr A μ ((if pos then (1 : ℝ) else (-1 : ℝ)) * d_v) - A.k_loc μ| ≤ T.M_tr * d_v := by
    dsimp only [ψ_tr]
    rw [show A.k_loc μ + A1_tr A μ * ((if pos then (1 : ℝ) else (-1 : ℝ)) * d_v) - A.k_loc μ =
        A1_tr A μ * ((if pos then (1 : ℝ) else (-1 : ℝ)) * d_v) by ring,
        abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hd.1]
    exact mul_le_mul_of_nonneg_right hcb.2.1 hd.1.le
  have hE_bd : (if pos then E_R A G μ d_v ξ else E_L A G μ d_v ξ) ≤ ctx.C_m0 * d_v := by
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, E_L, neg_one_mul] at hM_bd hψ_bd ⊢
      have ht := abs_sub_le (m_L A G μ d_v ξ (u_P A μ (-1) d_v ξ)) (A.k_loc μ) (ψ_tr A μ (-d_v))
      rw [abs_sub_comm (A.k_loc μ)] at ht
      have hsum : ctx.C_m * d_v + T.M_tr * d_v = (ctx.C_m + T.M_tr) * d_v := (add_mul _ _ _).symm
      rw [ctx.hC_m0_eq]; linarith only [ht, hM_bd, hψ_bd, hsum]
    · simp only [↓reduceIte, E_R, one_mul] at hM_bd hψ_bd ⊢
      have ht := abs_sub_le (m_R A G μ d_v ξ (u_P A μ 1 d_v ξ)) (A.k_loc μ) (ψ_tr A μ d_v)
      rw [abs_sub_comm (A.k_loc μ)] at ht
      have hsum : ctx.C_m * d_v + T.M_tr * d_v = (ctx.C_m + T.M_tr) * d_v := (add_mul _ _ _).symm
      rw [ctx.hC_m0_eq]; linarith only [ht, hM_bd, hψ_bd, hsum]
  have hmem_rs : ((if pos then (1 : ℝ) else (-1 : ℝ)) * d_v,
      (if pos then (1 : ℝ) else (-1 : ℝ)) * d_v * u_P A μ (if pos then (1 : ℝ) else (-1 : ℝ)) d_v ξ,
      if pos then m_R A G μ d_v ξ (u_P A μ 1 d_v ξ) else m_L A G μ d_v ξ (u_P A μ (-1) d_v ξ)) ∈
      ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_s := by
    have hd_M : d_v * (2 * T.M_tr + ctx.C_m + 2) ≤ ctx.r_s / 4 :=
      (mul_le_mul_of_nonneg_right hd.2 (by linarith only [T.hM_tr, ctx.hC_m])).trans ctx.hd₂_r
    have h1 : |(if pos then (1 : ℝ) else (-1 : ℝ)) * d_v| < ctx.r_s := by
      rw [abs_mul, hσ_abs, one_mul, abs_of_pos hd.1]
      nlinarith only [hd_M, hd.1, T.hM_tr, ctx.hC_m, ctx.hr_s]
    have h2 : |(if pos then (1 : ℝ) else (-1 : ℝ)) * d_v * u_P A μ (if pos then (1 : ℝ) else (-1 : ℝ)) d_v ξ| < ctx.r_s := by
      rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hd.1]
      have hu_a : |u_P A μ (if pos then (1 : ℝ) else (-1 : ℝ)) d_v ξ| ≤ 2 * T.M_tr := by
        have ht := abs_add_le (u_P A μ (if pos then (1 : ℝ) else (-1 : ℝ)) d_v ξ - A.u0 μ) (A.u0 μ)
        rw [sub_add_cancel] at ht
        have hd1 : d_v ≤ 1 := hd.2.trans ctx.hd₂_le1
        have h3' : 2 * T.M_tr * d_v ≤ T.M_tr := by
          have := mul_le_mul_of_nonneg_left (hd.2.trans ctx.hd₂_le_half) (by linarith only [T.hM_tr] : 0 ≤ 2 * T.M_tr)
          linarith only [this]
        have h2' : |u_P A μ (if pos then (1 : ℝ) else (-1 : ℝ)) d_v ξ| ≤ T.M_tr + 2 * T.M_tr * d_v := by
          linarith only [ht, hu_bd.1, hcb.1]
        linarith only [h2', h3']
      have hprod := mul_le_mul_of_nonneg_left hu_a hd.1.le
      nlinarith only [hprod, hd_M, hd.1, ctx.hC_m, ctx.hr_s]
    have h3 : |(if pos then m_R A G μ d_v ξ (u_P A μ 1 d_v ξ)
                      else m_L A G μ d_v ξ (u_P A μ (-1) d_v ξ)) - A.k_loc μ₀| < ctx.r_s := by
      have ht := abs_add_le
        ((if pos then m_R A G μ d_v ξ (u_P A μ 1 d_v ξ)
          else m_L A G μ d_v ξ (u_P A μ (-1) d_v ξ)) - A.k_loc μ)
        (A.k_loc μ - A.k_loc μ₀)
      rw [sub_add_sub_cancel] at ht
      have hkr := ctx.hk_r μ (ball_subset_closedBall hμ)
      nlinarith only [ht, hM_bd, hkr, hd_M, hd.1, T.hM_tr, ctx.hr_s]
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using h1)
      (max_lt (by simpa [Real.dist_eq] using h2) (by simpa [Real.dist_eq] using h3))
  cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] at hM_bd hE_bd hmem_rs ⊢ <;>
    exact ⟨hM_bd, hE_bd, hmem_rs, ball_subset_ball ctx.hr_s_tr hmem_rs⟩

private lemma SupCtx.m_lip_u {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : SupCtx A I G T)
    (pos : Bool) {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ₂) {d_v ξ : ℝ}
    (hd : 0 < d_v) (hξ : 0 < ξ) (u₁ u₂ : ℝ) :
    |(if pos then m_R A G μ d_v ξ u₁ else m_L A G μ d_v ξ u₁) -
     (if pos then m_R A G μ d_v ξ u₂ else m_L A G μ d_v ξ u₂)| ≤ ctx.L_m * |u₁ - u₂| := by
  have he := ctx.he_bd μ (ball_subset_closedBall hμ)
  have hm0 : |A.m0 μ u₁ - A.m0 μ u₂| ≤ ctx.M_e * |u₁ - u₂| := by
    rw [show A.m0 μ u₁ - A.m0 μ u₂ = -e (A.a μ) * (u₁ - u₂) by dsimp [AdaptedLocalData.m0]; ring,
        abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
  have hϑ : |if pos then G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₁) - G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₂)
                    else G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₁) - G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₂)| ≤
      8 * G.γ * |u₁ - u₂| := by
    have hμg := ball_subset_ball ctx.hδ₂_g hμ
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hE : 0 < ξ / G.ξ_L := div_pos hξ G.hξ_L
      have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u : ℝ => G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u))
        (f' := fun u : ℝ => fderiv ℝ (G.ϑ_L μ) (Real.log d_v, ξ / G.ξ_L, u) (0, 0, 1))
        (fun u _ => ((((G.L_cd μ hμg).contDiffAt ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds
          (show (Real.log d_v, ξ / G.ξ_L, u) ∈ univ ×ˢ (Ioi (0 : ℝ) ×ˢ univ) from ⟨trivial, hE, trivial⟩))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_const u (Real.log d_v)).prodMk ((hasDerivAt_const u (ξ / G.ξ_L)).prodMk (hasDerivAt_id' u)))).hasDerivWithinAt)
        (fun u _ => by
          have hb := G.L_b1 μ hμg (Real.log d_v, ξ / G.ξ_L, u) hE
          have hn : ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          exact ((fderiv ℝ (G.ϑ_L μ) _).le_opNorm _).trans (by rw [hn, mul_one]; exact hb))
        (mem_univ u₂) (mem_univ u₁)
      simpa [Real.norm_eq_abs] using hm
    · simp only [↓reduceIte]
      have hE : 0 < ξ / G.ξ_R := div_pos hξ G.hξ_R
      have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u : ℝ => G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u))
        (f' := fun u : ℝ => fderiv ℝ (G.ϑ_R μ) (Real.log d_v, ξ / G.ξ_R, u) (0, 0, 1))
        (fun u _ => ((((G.R_cd μ hμg).contDiffAt ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds
          (show (Real.log d_v, ξ / G.ξ_R, u) ∈ univ ×ˢ (Ioi (0 : ℝ) ×ˢ univ) from ⟨trivial, hE, trivial⟩))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_const u (Real.log d_v)).prodMk ((hasDerivAt_const u (ξ / G.ξ_R)).prodMk (hasDerivAt_id' u)))).hasDerivWithinAt)
        (fun u _ => by
          have hb := G.R_b1 μ hμg (Real.log d_v, ξ / G.ξ_R, u) hE
          have hn : ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          exact ((fderiv ℝ (G.ϑ_R μ) _).le_opNorm _).trans (by rw [hn, mul_one]; exact hb))
        (mem_univ u₂) (mem_univ u₁)
      simpa [Real.norm_eq_abs] using hm
  rw [ctx.hL_m_eq]
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte, m_L] at hϑ ⊢
    have ht := abs_add_le (A.m0 μ u₁ - A.m0 μ u₂)
      (G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₁) - G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₂))
    rw [show A.m0 μ u₁ - A.m0 μ u₂ + (G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₁) - G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₂)) =
        A.m0 μ u₁ + G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₁) - (A.m0 μ u₂ + G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₂)) by ring] at ht
    linarith only [ht, hm0, hϑ]
  · simp only [↓reduceIte, m_R] at hϑ ⊢
    have ht := abs_add_le (A.m0 μ u₁ - A.m0 μ u₂)
      (G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₁) - G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₂))
    rw [show A.m0 μ u₁ - A.m0 μ u₂ + (G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₁) - G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₂)) =
        A.m0 μ u₁ + G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₁) - (A.m0 μ u₂ + G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₂)) by ring] at ht
    linarith only [ht, hm0, hϑ]

private lemma SupCtx.pFwd_ex_bd {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : SupCtx A I G T)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ₂) {d_v ξ : ℝ}
    (hd : d_v ∈ Ioc (0 : ℝ) ctx.d₂) (hξ : ξ ∈ Ioc (0 : ℝ) ctx.ξ₂) :
    let ε := d_v ^ 2 * ξ
    let w := (-d_v, -d_v * u_P A μ (-1) d_v ξ, m_L A G μ d_v ξ (u_P A μ (-1) d_v ξ))
    A.k_loc μ / 4 ≤ A.pFwd μ ε w ∧ A.pFwd μ ε w ≤ 4 * A.k_loc μ := by
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hcb := T.coeff_bd μ (ball_subset_ball ctx.hδ₂_tr hμ)
  have hε_p : 0 < d_v ^ 2 * ξ := mul_pos (sq_pos_of_pos hd.1) hξ.1
  have hε_le : d_v ^ 2 * ξ ≤ ctx.ε_s :=
    (mul_le_of_le_one_right (sq_nonneg d_v) (hξ.2.trans ctx.hξ₂_le1)).trans
      ((pow_le_pow_left₀ hd.1.le hd.2 2).trans ctx.hd₂_sq_ε)
  have hε_in : d_v ^ 2 * ξ ∈ Icc (-ctx.ε_s) ctx.ε_s := ⟨by linarith only [hε_p, ctx.hε_s], hε_le⟩
  have hap := ctx.m_apriori false hμ hd hξ
  have hw_rs : (-d_v, -d_v * u_P A μ (-1) d_v ξ, m_L A G μ d_v ξ (u_P A μ (-1) d_v ξ)) ∈
      closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_s := by
    simpa using ball_subset_closedBall hap.2.2.1
  have htr_rs : (-d_v, χ_tr A μ (-d_v) (d_v ^ 2 * ξ), ψ_tr A μ (-d_v)) ∈
      closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_s := by
    have hd_r : d_v * (2 * T.M_tr + ctx.C_m + 2) ≤ ctx.r_s / 4 :=
      (mul_le_mul_of_nonneg_right hd.2 (by linarith only [T.hM_tr, ctx.hC_m])).trans ctx.hd₂_r
    have hx_a : |-d_v| ≤ ctx.r_s := by rw [abs_neg, abs_of_pos hd.1]; nlinarith only [hd_r, hd.1, T.hM_tr, ctx.hC_m, ctx.hr_s]
    have hz_a : |χ_tr A μ (-d_v) (d_v ^ 2 * ξ)| ≤ ctx.r_s := by
      have heq := (mul_u_P_eq_χ_tr A μ (σ := -1) (by norm_num) d_v ξ).symm
      rw [show -1 * d_v = -d_v by ring] at heq; rw [heq]
      have hmem := hap.2.2.1; rw [mem_ball, Prod.dist_eq, Prod.dist_eq] at hmem
      have hlt : |-d_v * u_P A μ (-1) d_v ξ| < ctx.r_s := by
        simpa [Real.dist_eq] using ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hmem
      exact (by simpa [neg_mul] using hlt.le)
    have hM_a : |ψ_tr A μ (-d_v) - A.k_loc μ₀| ≤ ctx.r_s := by
      have ht := abs_add_le (ψ_tr A μ (-d_v) - A.k_loc μ) (A.k_loc μ - A.k_loc μ₀)
      rw [sub_add_sub_cancel] at ht
      have hψ : |ψ_tr A μ (-d_v) - A.k_loc μ| ≤ T.M_tr * d_v := by
        dsimp only [ψ_tr]; rw [show A.k_loc μ + A1_tr A μ * (-d_v) - A.k_loc μ = -(A1_tr A μ * d_v) by ring, abs_neg, abs_mul, abs_of_pos hd.1]
        exact mul_le_mul_of_nonneg_right hcb.2.1 hd.1.le
      nlinarith only [ht, hψ, ctx.hk_r μ (ball_subset_closedBall hμ), hd_r, hd.1, ctx.hC_m, ctx.hr_s]
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le (by simpa [Real.dist_eq] using hx_a) (max_le (by simpa [Real.dist_eq] using hz_a) (by simpa [Real.dist_eq] using hM_a))
  have hdiff := ctx.hK_s_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun q : Λ × ℝ × Three => A.pFwd q.1 q.2.1 q.2.2)
    (f' := fderiv ℝ (fun q : Λ × ℝ × Three => A.pFwd q.1 q.2.1 q.2.2))
    (fun (q : Λ × ℝ × Three) (hq : q ∈ ctx.K_s) => ((A.pFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds (ctx.hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).1)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    (fun (q : Λ × ℝ × Three) (hq : q ∈ ctx.K_s) => ctx.hb_p q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
    (show (μ, d_v ^ 2 * ξ, (-d_v, χ_tr A μ (-d_v) (d_v ^ 2 * ξ), ψ_tr A μ (-d_v))) ∈ ctx.K_s from
      ⟨ball_subset_closedBall hμ, hε_in, htr_rs⟩)
    (show (μ, d_v ^ 2 * ξ, (-d_v, -d_v * u_P A μ (-1) d_v ξ, m_L A G μ d_v ξ (u_P A μ (-1) d_v ξ))) ∈ ctx.K_s from
      ⟨ball_subset_closedBall hμ, hε_in, hw_rs⟩)
  have hχ_eq : -d_v * u_P A μ (-1) d_v ξ = χ_tr A μ (-d_v) (d_v ^ 2 * ξ) := by
    have := mul_u_P_eq_χ_tr A μ (σ := -1) (by norm_num) d_v ξ; simpa using this
  have hdn : ‖(μ, d_v ^ 2 * ξ, (-d_v, -d_v * u_P A μ (-1) d_v ξ, m_L A G μ d_v ξ (u_P A μ (-1) d_v ξ))) -
      (μ, d_v ^ 2 * ξ, (-d_v, χ_tr A μ (-d_v) (d_v ^ 2 * ξ), ψ_tr A μ (-d_v)))‖ ≤ ctx.C_m0 * d_v := by
    have hnn : 0 ≤ ctx.C_m0 * d_v := mul_nonneg ctx.hC_m0.le hd.1.le
    refine max_le (by simp; exact hnn) (max_le (by simp; exact hnn)
      (max_le (by simp; exact hnn) (max_le (by change |-d_v * u_P A μ (-1) d_v ξ - χ_tr A μ (-d_v) (d_v ^ 2 * ξ)| ≤ _; rw [hχ_eq, sub_self, abs_zero]; exact hnn)
        (by simpa [E_L] using hap.2.1))))
  have hbd : |A.pFwd μ (d_v ^ 2 * ξ) (-d_v, -d_v * u_P A μ (-1) d_v ξ, m_L A G μ d_v ξ (u_P A μ (-1) d_v ξ)) -
      A.pFwd μ (d_v ^ 2 * ξ) (-d_v, χ_tr A μ (-d_v) (d_v ^ 2 * ξ), ψ_tr A μ (-d_v))| ≤ A.k_loc μ₀ / 16 := by
    have h1 : ctx.L_p * (ctx.C_m0 * d_v) ≤ d_v * (ctx.L_p + ctx.L_pI) * (3 * T.M_tr + ctx.C_m + 2) := by
      rw [ctx.hC_m0_eq]
      have hC : ctx.C_m + T.M_tr ≤ 3 * T.M_tr + ctx.C_m + 2 := by linarith only [T.hM_tr]
      have hL : ctx.L_p ≤ ctx.L_p + ctx.L_pI := by linarith only [ctx.hL_pI]
      have hm := mul_le_mul hL hC (by linarith only [ctx.hC_m, T.hM_tr]) (by linarith only [ctx.hL_p, ctx.hL_pI])
      have hmd := mul_le_mul_of_nonneg_left hm hd.1.le
      linarith only [hmd]
    have h2 : ‖A.pFwd μ (d_v ^ 2 * ξ) _ - A.pFwd μ (d_v ^ 2 * ξ) _‖ ≤ ctx.L_p * (ctx.C_m0 * d_v) :=
      hdiff.trans (mul_le_mul_of_nonneg_left hdn ctx.hL_p.le)
    rw [Real.norm_eq_abs] at h2
    exact h2.trans (h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd.2 (by linarith only [ctx.hL_p, ctx.hL_pI]))
      (by linarith only [T.hM_tr, ctx.hC_m])).trans ctx.hd₂_k))
  have hε_tr : d_v ^ 2 * ξ ∈ Ioo (0 : ℝ) (T.d_tr ^ 2) := by
    refine ⟨hε_p, ?_⟩
    calc d_v ^ 2 * ξ ≤ (T.d_tr / 2) ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ hd.1.le (hd.2.trans ctx.hd₂_tr) 2) (hξ.2.trans (ctx.hξ₂_tr.trans T.hξ_tr_le1)) hξ.1.le (by positivity)
      _ < T.d_tr ^ 2 := by nlinarith only [T.hd_tr]
  have hpt := T.fwd_p_bd μ (ball_subset_ball ctx.hδ₂_tr hμ) (d_v ^ 2 * ξ) hε_tr (-d_v)
    ⟨by linarith only [hd.2, ctx.hd₂_tr, T.hd_tr], by linarith only [hd.1, T.hd_tr]⟩
  exact ⟨by linarith only [(abs_le.mp hbd).1, hpt.1, hcb.2.2.2.2.1, hk₀],
         by linarith only [(abs_le.mp hbd).2, hpt.2, hcb.2.2.2.2.1, hk₀]⟩

private lemma SupCtx.pInv_ex_bd {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : SupCtx A I G T)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ₂) {d_v ξ : ℝ}
    (hd : d_v ∈ Ioc (0 : ℝ) ctx.d₂) (hξ : ξ ∈ Ioc (0 : ℝ) ctx.ξ₂) :
    let ε := d_v ^ 2 * ξ
    let w := (d_v, d_v * u_P A μ 1 d_v ξ, m_R A G μ d_v ξ (u_P A μ 1 d_v ξ))
    A.k_loc μ / 4 ≤ I.pInv μ ε w ∧ I.pInv μ ε w ≤ 4 * A.k_loc μ := by
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hcb := T.coeff_bd μ (ball_subset_ball ctx.hδ₂_tr hμ)
  have hε_p : 0 < d_v ^ 2 * ξ := mul_pos (sq_pos_of_pos hd.1) hξ.1
  have hε_le : d_v ^ 2 * ξ ≤ ctx.ε_s :=
    (mul_le_of_le_one_right (sq_nonneg d_v) (hξ.2.trans ctx.hξ₂_le1)).trans
      ((pow_le_pow_left₀ hd.1.le hd.2 2).trans ctx.hd₂_sq_ε)
  have hε_in : d_v ^ 2 * ξ ∈ Icc (-ctx.ε_s) ctx.ε_s := ⟨by linarith only [hε_p, ctx.hε_s], hε_le⟩
  have hap := ctx.m_apriori true hμ hd hξ
  have hw_rs : (d_v, d_v * u_P A μ 1 d_v ξ, m_R A G μ d_v ξ (u_P A μ 1 d_v ξ)) ∈
      closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_s := by
    simpa using ball_subset_closedBall hap.2.2.1
  have htr_rs : (d_v, χ_tr A μ d_v (d_v ^ 2 * ξ), ψ_tr A μ d_v) ∈
      closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_s := by
    have hd_r : d_v * (2 * T.M_tr + ctx.C_m + 2) ≤ ctx.r_s / 4 :=
      (mul_le_mul_of_nonneg_right hd.2 (by linarith only [T.hM_tr, ctx.hC_m])).trans ctx.hd₂_r
    have hx_a : |d_v| ≤ ctx.r_s := by rw [abs_of_pos hd.1]; nlinarith only [hd_r, hd.1, T.hM_tr, ctx.hC_m, ctx.hr_s]
    have hz_a : |χ_tr A μ d_v (d_v ^ 2 * ξ)| ≤ ctx.r_s := by
      have heq := (mul_u_P_eq_χ_tr A μ (σ := 1) (by norm_num) d_v ξ).symm
      rw [one_mul] at heq; rw [heq]
      have := hap.2.2.1; rw [mem_ball, Prod.dist_eq, Prod.dist_eq] at this
      exact le_of_lt (by simpa [Real.dist_eq] using ((le_max_left _ _).trans (le_max_right _ _)).trans_lt this)
    have hM_a : |ψ_tr A μ d_v - A.k_loc μ₀| ≤ ctx.r_s := by
      have ht := abs_add_le (ψ_tr A μ d_v - A.k_loc μ) (A.k_loc μ - A.k_loc μ₀)
      rw [sub_add_sub_cancel] at ht
      have hψ : |ψ_tr A μ d_v - A.k_loc μ| ≤ T.M_tr * d_v := by
        dsimp only [ψ_tr]; rw [show A.k_loc μ + A1_tr A μ * d_v - A.k_loc μ = A1_tr A μ * d_v by ring, abs_mul, abs_of_pos hd.1]
        exact mul_le_mul_of_nonneg_right hcb.2.1 hd.1.le
      nlinarith only [ht, hψ, ctx.hk_r μ (ball_subset_closedBall hμ), hd_r, hd.1, ctx.hC_m, ctx.hr_s]
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le (by simpa [Real.dist_eq] using hx_a) (max_le (by simpa [Real.dist_eq] using hz_a) (by simpa [Real.dist_eq] using hM_a))
  have hU_o : IsOpen (ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h)) :=
    isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
  have hdiff := ctx.hK_s_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun q : Λ × ℝ × Three => I.pInv q.1 q.2.1 q.2.2)
    (f' := fderiv ℝ (fun q : Λ × ℝ × Three => I.pInv q.1 q.2.1 q.2.2))
    (fun (q : Λ × ℝ × Three) (hq : q ∈ ctx.K_s) => ((I.pInv_cd.contDiffAt (hU_o.mem_nhds (by
      have h := ctx.hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2
      exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    (fun (q : Λ × ℝ × Three) (hq : q ∈ ctx.K_s) => ctx.hb_pI q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
    (show (μ, d_v ^ 2 * ξ, (d_v, χ_tr A μ d_v (d_v ^ 2 * ξ), ψ_tr A μ d_v)) ∈ ctx.K_s from
      ⟨ball_subset_closedBall hμ, hε_in, htr_rs⟩)
    (show (μ, d_v ^ 2 * ξ, (d_v, d_v * u_P A μ 1 d_v ξ, m_R A G μ d_v ξ (u_P A μ 1 d_v ξ))) ∈ ctx.K_s from
      ⟨ball_subset_closedBall hμ, hε_in, hw_rs⟩)
  have hχ_eq : d_v * u_P A μ 1 d_v ξ = χ_tr A μ d_v (d_v ^ 2 * ξ) := by
    have := mul_u_P_eq_χ_tr A μ (σ := 1) (by norm_num) d_v ξ; simpa using this
  have hdn : ‖(μ, d_v ^ 2 * ξ, (d_v, d_v * u_P A μ 1 d_v ξ, m_R A G μ d_v ξ (u_P A μ 1 d_v ξ))) -
      (μ, d_v ^ 2 * ξ, (d_v, χ_tr A μ d_v (d_v ^ 2 * ξ), ψ_tr A μ d_v))‖ ≤ ctx.C_m0 * d_v := by
    have hnn : 0 ≤ ctx.C_m0 * d_v := mul_nonneg ctx.hC_m0.le hd.1.le
    refine max_le (by simp; exact hnn) (max_le (by simp; exact hnn)
      (max_le (by simp; exact hnn) (max_le (by change |d_v * u_P A μ 1 d_v ξ - χ_tr A μ d_v (d_v ^ 2 * ξ)| ≤ _; rw [hχ_eq, sub_self, abs_zero]; exact hnn)
        (by simpa [E_R] using hap.2.1))))
  have hbd : |I.pInv μ (d_v ^ 2 * ξ) (d_v, d_v * u_P A μ 1 d_v ξ, m_R A G μ d_v ξ (u_P A μ 1 d_v ξ)) -
      I.pInv μ (d_v ^ 2 * ξ) (d_v, χ_tr A μ d_v (d_v ^ 2 * ξ), ψ_tr A μ d_v)| ≤ A.k_loc μ₀ / 16 := by
    have h1 : ctx.L_pI * (ctx.C_m0 * d_v) ≤ d_v * (ctx.L_p + ctx.L_pI) * (3 * T.M_tr + ctx.C_m + 2) := by
      rw [ctx.hC_m0_eq]
      have hC : ctx.C_m + T.M_tr ≤ 3 * T.M_tr + ctx.C_m + 2 := by linarith only [T.hM_tr]
      have hL : ctx.L_pI ≤ ctx.L_p + ctx.L_pI := by linarith only [ctx.hL_p]
      have hm := mul_le_mul hL hC (by linarith only [ctx.hC_m, T.hM_tr]) (by linarith only [ctx.hL_p, ctx.hL_pI])
      have hmd := mul_le_mul_of_nonneg_left hm hd.1.le
      linarith only [hmd]
    have h2 : ‖I.pInv μ (d_v ^ 2 * ξ) _ - I.pInv μ (d_v ^ 2 * ξ) _‖ ≤ ctx.L_pI * (ctx.C_m0 * d_v) :=
      hdiff.trans (mul_le_mul_of_nonneg_left hdn ctx.hL_pI.le)
    rw [Real.norm_eq_abs] at h2
    exact h2.trans (h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd.2 (by linarith only [ctx.hL_p, ctx.hL_pI]))
      (by linarith only [T.hM_tr, ctx.hC_m])).trans ctx.hd₂_k))
  have hpt := T.bwd_def μ (ball_subset_ball ctx.hδ₂_tr hμ) d_v ⟨hd.1, hd.2.trans ctx.hd₂_tr⟩ ξ
    ⟨hξ.1, hξ.2.trans ctx.hξ₂_tr⟩
  exact ⟨by linarith only [(abs_le.mp hbd).1, hpt.2.2.2.2.1, hcb.2.2.2.2.1, hk₀],
         by linarith only [(abs_le.mp hbd).2, hpt.2.2.2.2.2, hcb.2.2.2.2.1, hk₀]⟩

private lemma SupCtx.step_L {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : SupCtx A I G T)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ₂) {d_v ξ : ℝ}
    (hd : d_v ∈ Ioc (0 : ℝ) ctx.d₂) (hξ : ξ ∈ Ioc (0 : ℝ) ctx.ξ₂)
    (hE_le : E_L A G μ d_v ξ ≤ ctx.K₂ * d_v ^ 2) :
    let ε := d_v ^ 2 * ξ
    let w_ex := (-d_v, -d_v * u_P A μ (-1) d_v ξ, m_L A G μ d_v ξ (u_P A μ (-1) d_v ξ))
    let d' := -(A.Fh μ ε w_ex).1
    d' ∈ Ioc (0 : ℝ) d_v ∧
    d_v / 2 ≤ d' ∧
    E_L A G μ d' (ε / d' ^ 2) ≤ ctx.K₂ * d' ^ 2 := by
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hcb := T.coeff_bd μ (ball_subset_ball ctx.hδ₂_tr hμ)
  have hμg := ball_subset_ball ctx.hδ₂_g hμ
  have hμt := ball_subset_ball ctx.hδ₂_tr hμ
  let ε := d_v ^ 2 * ξ
  have hε_p : 0 < ε := mul_pos (sq_pos_of_pos hd.1) hξ.1
  have hε_tr : ε ∈ Ioo (0 : ℝ) (T.d_tr ^ 2) := by
    refine ⟨hε_p, ?_⟩
    calc d_v ^ 2 * ξ ≤ (T.d_tr / 2) ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ hd.1.le (hd.2.trans ctx.hd₂_tr) 2)
            (hξ.2.trans (ctx.hξ₂_tr.trans T.hξ_tr_le1)) hξ.1.le (by positivity)
      _ < T.d_tr ^ 2 := by nlinarith only [T.hd_tr]
  have hε_s : ε ∈ Icc (-ctx.ε_s) ctx.ε_s :=
    ⟨by linarith only [hε_p, ctx.hε_s],
     (mul_le_of_le_one_right (sq_nonneg d_v) (hξ.2.trans ctx.hξ₂_le1)).trans
       ((pow_le_pow_left₀ hd.1.le hd.2 2).trans ctx.hd₂_sq_ε)⟩
  let u := u_P A μ (-1) d_v ξ
  let y : Three := (Real.log d_v, ξ / G.ξ_L, u)
  let w_ex := (-d_v, -d_v * u, m_L A G μ d_v ξ u)
  let w_tr := (-d_v, χ_tr A μ (-d_v) ε, ψ_tr A μ (-d_v))
  have hχ_eq : -d_v * u = χ_tr A μ (-d_v) ε := by
    have := mul_u_P_eq_χ_tr A μ (σ := -1) (by norm_num) d_v ξ; simpa [u, ε] using this
  have hE_in : ξ / G.ξ_L ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hξ.1 G.hξ_L, (div_lt_one G.hξ_L).mpr (by linarith only [hξ.2, ctx.hξ₂_L, G.hξ_L])⟩
  have hu_in := (ctx.uP_close hμ (σ := -1) (by norm_num) hd hξ).2
  have hex := G.L_exact μ hμg y (Real.log_le_log hd.1 (hd.2.trans ctx.hd₂_g)) hE_in hu_in
  simp only [Real.exp_log hd.1, show ξ_L = G.ξ_L from rfl] at hex
  have hε_eq : d_v ^ 2 * (G.ξ_L * (ξ / G.ξ_L)) = ε := by dsimp [ε]; field_simp [G.hξ_L.ne']
  have hex_le : Real.exp (y + d_v • G.E_L.B μ y (G.ϑ_L μ y)).1 ≤ d_v := by
    have h := hex.2.1.2; dsimp only [y] at h; rw [Real.exp_log hd.1] at h; exact h
  have hex_E : (y + d_v • G.E_L.B μ y (G.ϑ_L μ y)).2.1 = ε / (G.ξ_L * (Real.exp (y + d_v • G.E_L.B μ y (G.ϑ_L μ y)).1) ^ 2) := by
    have h := hex.2.2.1; dsimp only [y] at h; rw [Real.exp_log hd.1, hε_eq] at h; exact h
  have hex_eq : A.Fh μ ε (-d_v, -d_v * u, m_L A G μ d_v ξ u) =
      (-Real.exp (y + d_v • G.E_L.B μ y (G.ϑ_L μ y)).1,
       -Real.exp (y + d_v • G.E_L.B μ y (G.ϑ_L μ y)).1 * (y + d_v • G.E_L.B μ y (G.ϑ_L μ y)).2.2,
       A.m0 μ (y + d_v • G.E_L.B μ y (G.ϑ_L μ y)).2.2 + G.ϑ_L μ (y + d_v • G.E_L.B μ y (G.ϑ_L μ y))) := by
    have h := hex.2.2.2.2; dsimp only [y] at h; rw [Real.exp_log hd.1, hε_eq] at h; exact h
  let y' := y + d_v • G.E_L.B μ y (G.ϑ_L μ y)
  let d' := Real.exp y'.1
  let ξ' := ε / d' ^ 2
  have hd'_eq : -(A.Fh μ ε w_ex).1 = d' := by
    have h1 := congrArg Prod.fst hex_eq; dsimp only [w_ex, y', d'] at h1 ⊢; linarith only [h1]
  have hd'_pos : 0 < d' := Real.exp_pos y'.1
  have hd'_le : d' ≤ d_v := hex_le
  have hp_ex := ctx.pFwd_ex_bd hμ hd hξ
  have hd'_lo : (1 - (1 / 16) * d_v) * d_v ≤ d' := by
    have h1 : d' = d_v - ε * A.pFwd μ ε w_ex := by
      rw [← hd'_eq]; dsimp only [AdaptedLocalData.Fh]; ring
    have h1' : ε * A.pFwd μ ε w_ex = (d_v * ξ * A.pFwd μ ε w_ex) * d_v := by dsimp [ε]; ring
    have h2' : d_v * ξ * A.pFwd μ ε w_ex ≤ 1 / 16 * d_v := by
      have hp8 : A.pFwd μ ε w_ex ≤ 8 * A.k_loc μ₀ := hp_ex.2.trans (by linarith only [hcb.2.2.2.2.2])
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp8 hξ.1.le) hd.1.le
      have hkξ : 8 * A.k_loc μ₀ * ξ ≤ 1 / 16 :=
        (mul_le_mul_of_nonneg_left hξ.2 (by linarith only [hk₀])).trans ctx.hξ₂_k
      nlinarith only [hmul, hkξ, hd.1]
    rw [h1]; nlinarith only [h1', h2', hd.1]
  have hd'_half : d_v / 2 ≤ d' := by
    have hd1 : d_v ≤ 1 := hd.2.trans ctx.hd₂_le1
    nlinarith only [hd'_lo, hd1, hd.1]
  have hd'_sq_lo : (1 - (1 / 8) * d_v) * d_v ^ 2 ≤ d' ^ 2 := by
    have h1 : ((1 - (1 / 16) * d_v) * d_v) ^ 2 ≤ d' ^ 2 :=
      pow_le_pow_left₀ (by nlinarith only [hd.1, hd.2, ctx.hd₂_le1]) hd'_lo 2
    nlinarith only [h1, sq_nonneg d_v]
  -- Difference bounds between `w_ex' = A.Fh μ ε w_ex` and `w_tr' = A.Fh μ ε w_tr`.
  have hap := ctx.m_apriori false hμ hd hξ
  have hw_ex_rs : w_ex ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_s := by
    simpa [w_ex, u] using ball_subset_closedBall hap.2.2.1
  have hw_tr_rs : w_tr ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_s := by
    have hd_r : d_v * (2 * T.M_tr + ctx.C_m + 2) ≤ ctx.r_s / 4 :=
      (mul_le_mul_of_nonneg_right hd.2 (by linarith only [T.hM_tr, ctx.hC_m])).trans ctx.hd₂_r
    have hx_a : |-d_v| ≤ ctx.r_s := by rw [abs_neg, abs_of_pos hd.1]; nlinarith only [hd_r, hd.1, T.hM_tr, ctx.hC_m, ctx.hr_s]
    have hz_a : |χ_tr A μ (-d_v) ε| ≤ ctx.r_s := by
      rw [← hχ_eq]
      have := hap.2.2.1; rw [mem_ball, Prod.dist_eq, Prod.dist_eq] at this
      exact le_of_lt (by simpa [Real.dist_eq] using ((le_max_left _ _).trans (le_max_right _ _)).trans_lt this)
    have hM_a : |ψ_tr A μ (-d_v) - A.k_loc μ₀| ≤ ctx.r_s := by
      have ht := abs_add_le (ψ_tr A μ (-d_v) - A.k_loc μ) (A.k_loc μ - A.k_loc μ₀)
      rw [sub_add_sub_cancel] at ht
      have hψ : |ψ_tr A μ (-d_v) - A.k_loc μ| ≤ T.M_tr * d_v := by
        dsimp only [ψ_tr]; rw [show A.k_loc μ + A1_tr A μ * (-d_v) - A.k_loc μ = -(A1_tr A μ * d_v) by ring, abs_neg, abs_mul, abs_of_pos hd.1]
        exact mul_le_mul_of_nonneg_right hcb.2.1 hd.1.le
      nlinarith only [ht, hψ, ctx.hk_r μ (ball_subset_closedBall hμ), hd_r, hd.1, ctx.hC_m, ctx.hr_s]
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le (by change |(-d_v) - 0| ≤ ctx.r_s; rw [sub_zero]; exact hx_a)
      (max_le (by change |χ_tr A μ (-d_v) ε - 0| ≤ ctx.r_s; rw [sub_zero]; exact hz_a) hM_a)
  have hdn_E : ‖(μ, ε, w_ex) - (μ, ε, w_tr)‖ ≤ E_L A G μ d_v ξ := by
    have hnn : 0 ≤ E_L A G μ d_v ξ := abs_nonneg _
    exact max_le (by simp; exact hnn) (max_le (by simp; exact hnn) (max_le (by simp [w_ex, w_tr]; exact hnn)
      (max_le (by change |-d_v * u - χ_tr A μ (-d_v) ε| ≤ _; rw [hχ_eq, sub_self, abs_zero]; exact hnn)
        (by simpa [w_ex, w_tr, E_L, u] using le_rfl))))
  have hdp_E : |A.pFwd μ ε w_ex - A.pFwd μ ε w_tr| ≤ ctx.L_p * E_L A G μ d_v ξ := by
    have hm := ctx.hK_s_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun q : Λ × ℝ × Three => A.pFwd q.1 q.2.1 q.2.2)
      (f' := fderiv ℝ (fun q : Λ × ℝ × Three => A.pFwd q.1 q.2.1 q.2.2))
      (fun (q : Λ × ℝ × Three) (hq : q ∈ ctx.K_s) => ((A.pFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds (ctx.hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).1)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun (q : Λ × ℝ × Three) (hq : q ∈ ctx.K_s) => ctx.hb_p q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
      (show (μ, ε, w_tr) ∈ ctx.K_s from ⟨ball_subset_closedBall hμ, hε_s, hw_tr_rs⟩)
      (show (μ, ε, w_ex) ∈ ctx.K_s from ⟨ball_subset_closedBall hμ, hε_s, hw_ex_rs⟩)
    simpa [Real.norm_eq_abs] using hm.trans (mul_le_mul_of_nonneg_left hdn_E ctx.hL_p.le)
  have hdg_E : |A.gFwd μ ε w_ex - A.gFwd μ ε w_tr| ≤ ctx.L_g * E_L A G μ d_v ξ := by
    have hm := ctx.hK_s_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun q : Λ × ℝ × Three => A.gFwd q.1 q.2.1 q.2.2)
      (f' := fderiv ℝ (fun q : Λ × ℝ × Three => A.gFwd q.1 q.2.1 q.2.2))
      (fun (q : Λ × ℝ × Three) (hq : q ∈ ctx.K_s) => ((A.gFwd_cd.contDiffAt (A.isOpen_heightDom.mem_nhds (ctx.hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).1)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun (q : Λ × ℝ × Three) (hq : q ∈ ctx.K_s) => ctx.hb_g q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
      (show (μ, ε, w_tr) ∈ ctx.K_s from ⟨ball_subset_closedBall hμ, hε_s, hw_tr_rs⟩)
      (show (μ, ε, w_ex) ∈ ctx.K_s from ⟨ball_subset_closedBall hμ, hε_s, hw_ex_rs⟩)
    simpa [Real.norm_eq_abs] using hm.trans (mul_le_mul_of_nonneg_left hdn_E ctx.hL_g.le)
  let w_ex' := A.Fh μ ε w_ex
  let w_tr' := A.Fh μ ε w_tr
  have hdx' : |w_ex'.1 - w_tr'.1| ≤ ctx.L_p * ε * E_L A G μ d_v ξ := by
    have : w_ex'.1 - w_tr'.1 = ε * (A.pFwd μ ε w_ex - A.pFwd μ ε w_tr) := by simp [w_ex', w_tr', AdaptedLocalData.Fh]; ring
    rw [this, abs_mul, abs_of_pos hε_p]
    have := mul_le_mul_of_nonneg_left hdp_E hε_p.le; linarith only [this]
  have hdz' : |w_ex'.2.1 - w_tr'.2.1| ≤ ctx.L_g * ε * E_L A G μ d_v ξ := by
    have : w_ex'.2.1 - w_tr'.2.1 = ε * (A.gFwd μ ε w_ex - A.gFwd μ ε w_tr) := by
      dsimp only [w_ex', w_tr', w_ex, w_tr, AdaptedLocalData.Fh]; rw [hχ_eq]; ring
    rw [this, abs_mul, abs_of_pos hε_p]
    have h1 := mul_le_mul_of_nonneg_left hdg_E hε_p.le
    calc ε * |A.gFwd μ ε w_ex - A.gFwd μ ε w_tr| ≤ ε * (ctx.L_g * E_L A G μ d_v ξ) := h1
      _ = ctx.L_g * ε * E_L A G μ d_v ξ := by ring
  have hfdef := T.fwd_def μ hμt ε hε_tr (-d_v) ⟨by linarith only [hd.2, ctx.hd₂_tr, T.hd_tr], by linarith only [hd.1, T.hd_tr]⟩
  have hχ_lip : |χ_tr A μ w_tr'.1 ε - χ_tr A μ w_ex'.1 ε| ≤ 5 * T.M_tr * |w_ex'.1 - w_tr'.1| := by
    rw [show χ_tr A μ w_tr'.1 ε - χ_tr A μ w_ex'.1 ε =
        (A.u0 μ + B2_tr A μ * (w_tr'.1 + w_ex'.1)) * (w_tr'.1 - w_ex'.1) by dsimp [χ_tr]; ring,
        abs_mul, abs_sub_comm w_tr'.1]
    have hw_ex1 : |w_ex'.1| ≤ 1 := by rw [← abs_neg w_ex'.1, show -w_ex'.1 = d' from hd'_eq, abs_of_pos hd'_pos]; exact hd'_le.trans (hd.2.trans ctx.hd₂_le1)
    have hw_tr1 : |w_tr'.1| ≤ 2 := by
      have hp := (T.fwd_p_bd μ hμt ε hε_tr (-d_v) ⟨by linarith only [hd.2, ctx.hd₂_tr, T.hd_tr], by linarith only [hd.1, T.hd_tr]⟩).2
      have h1 : w_tr'.1 = -d_v + ε * A.pFwd μ ε w_tr := by dsimp only [w_tr', AdaptedLocalData.Fh]
      have h2 : ε * A.pFwd μ ε w_tr ≤ 1 := by
        have hp8 : A.pFwd μ ε w_tr ≤ 8 * A.k_loc μ₀ := hp.trans (by linarith only [hcb.2.2.2.2.2, hk₀])
        have hm := mul_le_mul_of_nonneg_left hp8 hε_p.le
        have h3 : 8 * A.k_loc μ₀ * ξ ≤ 1 / 16 :=
          (mul_le_mul_of_nonneg_left hξ.2 (by linarith only [hk₀])).trans ctx.hξ₂_k
        have h4 : d_v ^ 2 ≤ 1 := by
          calc d_v ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hd.1.le (hd.2.trans ctx.hd₂_le1) 2
            _ = 1 := one_pow 2
        calc ε * A.pFwd μ ε w_tr ≤ d_v ^ 2 * (8 * A.k_loc μ₀ * ξ) := by linarith only [hm, show ε = d_v ^ 2 * ξ from rfl]
          _ ≤ 1 * (1 / 16) := mul_le_mul h4 h3 (mul_nonneg (by linarith only [hk₀]) hξ.1.le) zero_le_one
          _ ≤ 1 := by norm_num
      rw [h1, abs_le]; constructor <;> nlinarith only [h2, hd.1, hd.2, ctx.hd₂_le1, hε_p, hcb.2.2.2.2.1, hk₀,
        (T.fwd_p_bd μ hμt ε hε_tr (-d_v) ⟨by linarith only [hd.2, ctx.hd₂_tr, T.hd_tr], by linarith only [hd.1, T.hd_tr]⟩).1]
    have hfac : |A.u0 μ + B2_tr A μ * (w_tr'.1 + w_ex'.1)| ≤ 5 * T.M_tr := by
      have ha := abs_add_le (A.u0 μ) (B2_tr A μ * (w_tr'.1 + w_ex'.1)); rw [abs_mul] at ha
      have hsum : |w_tr'.1 + w_ex'.1| ≤ 4 := (abs_add_le _ _).trans (by linarith only [hw_ex1, hw_tr1])
      have hm := mul_le_mul hcb.2.2.1 hsum (abs_nonneg _) T.hM_tr.le
      linarith only [ha, hcb.1, hm, T.hM_tr]
    exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  have hd_sq_ε : (-d_v) ^ 2 + ε ≤ 2 * d_v ^ 2 := by
    rw [neg_sq]; have := mul_le_of_le_one_right (sq_nonneg d_v) (hξ.2.trans ctx.hξ₂_le1); linarith only [this]
  have hd_3_ε : |-d_v| ^ 3 + |-d_v| * ε + ε ^ 2 ≤ 3 * d_v ^ 3 := by
    rw [abs_neg, abs_of_pos hd.1]
    have hd1 : d_v ≤ 1 := hd.2.trans ctx.hd₂_le1
    have hξ1 : ξ ≤ 1 := hξ.2.trans ctx.hξ₂_le1
    have hε_d2 : ε ≤ d_v ^ 2 := mul_le_of_le_one_right (sq_nonneg d_v) hξ1
    have h2 : d_v * ε ≤ d_v ^ 3 := by nlinarith only [hε_d2, hd.1]
    have h3 : ε ^ 2 ≤ d_v ^ 3 := by
      calc ε ^ 2 ≤ (d_v ^ 2) ^ 2 := pow_le_pow_left₀ hε_p.le hε_d2 2
        _ = d_v ^ 3 * d_v := by ring
        _ ≤ d_v ^ 3 * 1 := mul_le_mul_of_nonneg_left hd1 (pow_nonneg hd.1.le 3)
        _ = d_v ^ 3 := mul_one _
    linarith only [h2, h3]
  have hdu' : |y'.2.2 - u_P A μ (-1) d' ξ'| ≤
      2 * (ctx.L_g + 5 * T.M_tr * ctx.L_p) * d_v * ξ * E_L A G μ d_v ξ + 4 * T.C_tr * d_v ^ 3 * ξ := by
    have hz_eq : w_ex'.2.1 = -d' * y'.2.2 := congrArg (fun t : Three => t.2.1) hex_eq
    have hχ' : χ_tr A μ (-d') ε = -d' * u_P A μ (-1) d' ξ' := by
      have := (mul_u_P_eq_χ_tr A μ (σ := -1) (by norm_num) d' ξ').symm
      rw [show d' ^ 2 * ξ' = ε by dsimp [ξ']; field_simp [hd'_pos.ne']] at this
      simpa using this
    have hw_ex1_eq : w_ex'.1 = -d' := by linarith only [hd'_eq]
    have hnum : d' * |y'.2.2 - u_P A μ (-1) d' ξ'| ≤
        (ctx.L_g + 5 * T.M_tr * ctx.L_p) * ε * E_L A G μ d_v ξ + 2 * T.C_tr * d_v ^ 4 * ξ := by
      have hsub_eq : w_ex'.2.1 - χ_tr A μ w_ex'.1 ε = -d' * (y'.2.2 - u_P A μ (-1) d' ξ') := by
        rw [hz_eq, hw_ex1_eq, hχ']; ring
      have habs : |w_ex'.2.1 - χ_tr A μ w_ex'.1 ε| = d' * |y'.2.2 - u_P A μ (-1) d' ξ'| := by
        rw [hsub_eq, abs_mul, abs_neg, abs_of_pos hd'_pos]
      rw [← habs]
      have ht1 := abs_sub_le w_ex'.2.1 w_tr'.2.1 (χ_tr A μ w_ex'.1 ε)
      have ht2 := abs_sub_le w_tr'.2.1 (χ_tr A μ w_tr'.1 ε) (χ_tr A μ w_ex'.1 ε)
      have hf1 : |w_tr'.2.1 - χ_tr A μ w_tr'.1 ε| ≤ 2 * T.C_tr * d_v ^ 4 * ξ := by
        have := hfdef.1.trans (mul_le_mul_of_nonneg_left hd_sq_ε (mul_nonneg T.hC_tr.le hε_p.le))
        calc _ ≤ T.C_tr * ε * (2 * d_v ^ 2) := this
          _ = 2 * T.C_tr * d_v ^ 4 * ξ := by dsimp [ε]; ring
      have hχ_bd : |χ_tr A μ w_tr'.1 ε - χ_tr A μ w_ex'.1 ε| ≤ 5 * T.M_tr * ctx.L_p * ε * E_L A G μ d_v ξ :=
        hχ_lip.trans (by
          have := mul_le_mul_of_nonneg_left hdx' (by linarith only [T.hM_tr] : 0 ≤ 5 * T.M_tr)
          linarith only [this])
      linarith only [ht1, ht2, hdz', hf1, hχ_bd]
    have hmul : (d_v / 2) * |y'.2.2 - u_P A μ (-1) d' ξ'| ≤
        d_v * ((ctx.L_g + 5 * T.M_tr * ctx.L_p) * d_v * ξ * E_L A G μ d_v ξ + 2 * T.C_tr * d_v ^ 3 * ξ) := by
      have h1 := (mul_le_mul_of_nonneg_right hd'_half (abs_nonneg _)).trans hnum
      linarith only [h1, show ε = d_v ^ 2 * ξ from rfl]
    have hdiv := le_of_mul_le_mul_left (show d_v * |y'.2.2 - u_P A μ (-1) d' ξ'| ≤
        d_v * (2 * (ctx.L_g + 5 * T.M_tr * ctx.L_p) * d_v * ξ * E_L A G μ d_v ξ + 4 * T.C_tr * d_v ^ 3 * ξ) by
          linarith only [hmul]) hd.1
    exact hdiv
  -- Normal `M`-contraction on the left.
  have hM_contr := T.M_contr_L μ hμt d_v ⟨hd.1, hd.2.trans (by linarith only [ctx.hd₂_tr, T.hd_tr])⟩ ξ
    ⟨hξ.1, hξ.2.trans ctx.hξ₂_tr⟩ (-d_v * u) (m_L A G μ d_v ξ u) (ψ_tr A μ (-d_v))
    (by simpa [w_ex, u] using hap.2.2.2)
    (by simpa [hχ_eq] using (T.in_hball μ hμt ε ⟨hε_p.le, hε_tr.2.le⟩ (-d_v)
      ⟨by linarith only [hd.2, ctx.hd₂_tr, T.hd_tr], by linarith only [hd.1, T.hd_tr]⟩).1)
  have hM_ex_eq : w_ex'.2.2 = m_L A G μ d' ξ' y'.2.2 := by
    have h1 := congrArg (fun t : Three => t.2.2) hex_eq
    have hE' : y'.2.1 = ξ' / G.ξ_L := by
      dsimp only [ξ', d']; rw [hex_E]; field_simp [G.hξ_L.ne', hd'_pos.ne']; rfl
    have hlam' : y'.1 = Real.log d' := (Real.log_exp y'.1).symm
    have hy'_eq : y' = (Real.log d', ξ' / G.ξ_L, y'.2.2) := Prod.ext hlam' (Prod.ext hE' rfl)
    dsimp only [w_ex', w_ex, m_L] at h1 ⊢
    rw [h1, ← hy'_eq]
  have hψ_diff : |ψ_tr A μ w_tr'.1 - ψ_tr A μ (-d')| ≤ T.M_tr * ctx.L_p * ε * E_L A G μ d_v ξ := by
    have heq : ψ_tr A μ w_tr'.1 - ψ_tr A μ (-d') = A1_tr A μ * (w_tr'.1 - w_ex'.1) := by
      dsimp only [ψ_tr]; rw [show -d' = w_ex'.1 by linarith only [hd'_eq]]; ring
    rw [heq, abs_mul, abs_sub_comm w_tr'.1]
    have h1 := mul_le_mul hcb.2.1 hdx' (abs_nonneg _) T.hM_tr.le
    linarith only [h1]
  have hE_step : E_L A G μ d' ξ' ≤ (1 - (3 / 8) * d_v) * E_L A G μ d_v ξ + ctx.C_e * d_v ^ 3 := by
    have hu_lip := ctx.m_lip_u false hμ hd'_pos (div_pos hε_p (sq_pos_of_pos hd'_pos))
      (u_P A μ (-1) d' ξ') y'.2.2
    rw [abs_sub_comm (u_P A μ (-1) d' ξ')] at hu_lip
    have ht1 : E_L A G μ d' ξ' ≤ |m_L A G μ d' ξ' (u_P A μ (-1) d' ξ') - m_L A G μ d' ξ' y'.2.2| +
        |w_ex'.2.2 - w_tr'.2.2| + |w_tr'.2.2 - ψ_tr A μ w_tr'.1| + |ψ_tr A μ w_tr'.1 - ψ_tr A μ (-d')| := by
      dsimp only [E_L]; rw [← hM_ex_eq]
      have a1 := abs_sub_le (m_L A G μ d' ξ' (u_P A μ (-1) d' ξ')) w_ex'.2.2 (ψ_tr A μ (-d'))
      have a2 := abs_sub_le w_ex'.2.2 w_tr'.2.2 (ψ_tr A μ (-d'))
      have a3 := abs_sub_le w_tr'.2.2 (ψ_tr A μ w_tr'.1) (ψ_tr A μ (-d'))
      linarith only [a1, a2, a3]
    have hM_def : |w_tr'.2.2 - ψ_tr A μ w_tr'.1| ≤ 3 * T.C_tr * d_v ^ 3 := by
      have := hfdef.2.trans (mul_le_mul_of_nonneg_left hd_3_ε T.hC_tr.le)
      linarith only [this]
    have hM_c : |w_ex'.2.2 - w_tr'.2.2| ≤ (1 - (3 / 4) * d_v) * E_L A G μ d_v ξ := by
      simpa [w_ex', w_tr', w_ex, w_tr, hχ_eq, E_L, u] using hM_contr
    have hu_term := hu_lip.trans (mul_le_mul_of_nonneg_left hdu' ctx.hL_m.le)
    have hξ1 : ξ ≤ 1 := hξ.2.trans ctx.hξ₂_le1
    have hd1 : d_v ≤ 1 := hd.2.trans ctx.hd₂_le1
    have hcoef_E : (T.M_tr * ctx.L_p * d_v + 2 * ctx.L_m * (ctx.L_g + 5 * T.M_tr * ctx.L_p)) * ξ ≤ 3 / 8 := by
      have h1 : T.M_tr * ctx.L_p * d_v ≤ T.M_tr * ctx.L_p := mul_le_of_le_one_right (mul_nonneg T.hM_tr.le ctx.hL_p.le) hd1
      have h2 := mul_le_mul_of_nonneg_right (show T.M_tr * ctx.L_p * d_v + 2 * ctx.L_m * (ctx.L_g + 5 * T.M_tr * ctx.L_p) ≤
          T.M_tr * ctx.L_p + 2 * ctx.L_m * (ctx.L_g + 5 * T.M_tr * ctx.L_p) by linarith only [h1]) hξ.1.le
      have h3 := mul_le_mul_of_nonneg_left hξ.2
        (add_nonneg (mul_nonneg T.hM_tr.le ctx.hL_p.le)
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ctx.hL_m.le)
            (add_nonneg ctx.hL_g.le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) T.hM_tr.le) ctx.hL_p.le))))
      linarith only [h2, h3, ctx.hξ₂_abs_L]
    have hcoef_C : 3 * T.C_tr + 4 * ctx.L_m * T.C_tr * ξ ≤ ctx.C_e := by
      rw [ctx.hC_e_eq]
      have := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ctx.hL_m.le) T.hC_tr.le) hξ1
      linarith only [this]
    have hE_mul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_E hd.1.le) (abs_nonneg (m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)))
    have hC_mul := mul_le_mul_of_nonneg_right hcoef_C (pow_nonneg hd.1.le 3)
    dsimp only [E_L] at ht1 hM_c hu_term hψ_diff ⊢
    dsimp only [ε] at hψ_diff
    have hsumE : ctx.L_m * (2 * (ctx.L_g + 5 * T.M_tr * ctx.L_p) * d_v * ξ * |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)| + 4 * T.C_tr * d_v ^ 3 * ξ) +
        (1 - (3 / 4) * d_v) * |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)| + 3 * T.C_tr * d_v ^ 3 +
        T.M_tr * ctx.L_p * (d_v ^ 2 * ξ) * |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)| =
        ((1 - (3 / 4) * d_v) + (T.M_tr * ctx.L_p * d_v + 2 * ctx.L_m * (ctx.L_g + 5 * T.M_tr * ctx.L_p)) * ξ * d_v) *
          |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)| + (3 * T.C_tr + 4 * ctx.L_m * T.C_tr * ξ) * d_v ^ 3 := by ring
    have hE_lin : ((1 - (3 / 4) * d_v) + (T.M_tr * ctx.L_p * d_v + 2 * ctx.L_m * (ctx.L_g + 5 * T.M_tr * ctx.L_p)) * ξ * d_v) *
        |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)| ≤ (1 - (3 / 8) * d_v) * |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)| := by
      have h1 := add_le_add (le_refl ((1 - (3 / 4) * d_v) * |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)|)) hE_mul
      rw [← add_mul] at h1
      have h2 : (1 - (3 / 4) * d_v + (3 / 8) * d_v) * |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)| =
          (1 - (3 / 8) * d_v) * |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)| := by ring
      linarith only [h1, h2]
    calc |m_L A G μ d' ξ' (u_P A μ (-1) d' ξ') - ψ_tr A μ (-d')|
        ≤ |m_L A G μ d' ξ' (u_P A μ (-1) d' ξ') - m_L A G μ d' ξ' y'.2.2| +
            |w_ex'.2.2 - w_tr'.2.2| + |w_tr'.2.2 - ψ_tr A μ w_tr'.1| + |ψ_tr A μ w_tr'.1 - ψ_tr A μ (-d')| := ht1
      _ ≤ ctx.L_m * (2 * (ctx.L_g + 5 * T.M_tr * ctx.L_p) * d_v * ξ * |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)| + 4 * T.C_tr * d_v ^ 3 * ξ) +
            (1 - (3 / 4) * d_v) * |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)| + 3 * T.C_tr * d_v ^ 3 +
            T.M_tr * ctx.L_p * (d_v ^ 2 * ξ) * |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)| :=
          add_le_add (add_le_add (add_le_add hu_term hM_c) hM_def) hψ_diff
      _ = ((1 - (3 / 4) * d_v) + (T.M_tr * ctx.L_p * d_v + 2 * ctx.L_m * (ctx.L_g + 5 * T.M_tr * ctx.L_p)) * ξ * d_v) *
            |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)| + (3 * T.C_tr + 4 * ctx.L_m * T.C_tr * ξ) * d_v ^ 3 := hsumE
      _ ≤ (1 - (3 / 8) * d_v) * |m_L A G μ d_v ξ u - ψ_tr A μ (-d_v)| + ctx.C_e * d_v ^ 3 :=
          add_le_add hE_lin hC_mul
  have hsuper : E_L A G μ d' ξ' ≤ ctx.K₂ * d' ^ 2 := by
    have hfac_nn : 0 ≤ 1 - (3 / 8) * d_v := by linarith only [hd.2, ctx.hd₂_le1]
    have h1 := hE_step.trans (add_le_add (mul_le_mul_of_nonneg_left hE_le hfac_nn) le_rfl)
    have h2 : ctx.C_e ≤ ctx.K₂ / 4 := by linarith only [ctx.hK₂_e]
    have h3 : ctx.C_e * d_v ^ 3 ≤ (1 / 4) * d_v * (ctx.K₂ * d_v ^ 2) := by
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hd.1.le 3)
      linarith only [this]
    have h4 : (1 - (1 / 8) * d_v) * (ctx.K₂ * d_v ^ 2) ≤ ctx.K₂ * d' ^ 2 := by
      have := mul_le_mul_of_nonneg_left hd'_sq_lo ctx.hK₂.le
      linarith only [this]
    linarith only [h1, h3, h4]
  dsimp only; rw [hd'_eq]
  exact ⟨⟨hd'_pos, hd'_le⟩, hd'_half, hsuper⟩

private lemma SupCtx.step_R {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} (ctx : SupCtx A I G T)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ₂) {d_v ξ : ℝ}
    (hd : d_v ∈ Ioc (0 : ℝ) ctx.d₂) (hξ : ξ ∈ Ioc (0 : ℝ) ctx.ξ₂)
    (hE_le : E_R A G μ d_v ξ ≤ ctx.K₂ * d_v ^ 2) :
    let ε := d_v ^ 2 * ξ
    let w_ex := (d_v, d_v * u_P A μ 1 d_v ξ, m_R A G μ d_v ξ (u_P A μ 1 d_v ξ))
    let d' := (I.Gh μ ε w_ex).1
    d' ∈ Ioc (0 : ℝ) d_v ∧
    d_v / 2 ≤ d' ∧
    E_R A G μ d' (ε / d' ^ 2) ≤ ctx.K₂ * d' ^ 2 := by
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hcb := T.coeff_bd μ (ball_subset_ball ctx.hδ₂_tr hμ)
  have hμg := ball_subset_ball ctx.hδ₂_g hμ
  have hμt := ball_subset_ball ctx.hδ₂_tr hμ
  let ε := d_v ^ 2 * ξ
  have hε_p : 0 < ε := mul_pos (sq_pos_of_pos hd.1) hξ.1
  have hε_s : ε ∈ Icc (-ctx.ε_s) ctx.ε_s :=
    ⟨by linarith only [hε_p, ctx.hε_s],
     (mul_le_of_le_one_right (sq_nonneg d_v) (hξ.2.trans ctx.hξ₂_le1)).trans
       ((pow_le_pow_left₀ hd.1.le hd.2 2).trans ctx.hd₂_sq_ε)⟩
  let u := u_P A μ 1 d_v ξ
  let y : Three := (Real.log d_v, ξ / G.ξ_R, u)
  let w_ex := (d_v, d_v * u, m_R A G μ d_v ξ u)
  let w_tr := (d_v, χ_tr A μ d_v ε, ψ_tr A μ d_v)
  have hχ_eq : d_v * u = χ_tr A μ d_v ε := by
    have := mul_u_P_eq_χ_tr A μ (σ := 1) (by norm_num) d_v ξ; simpa [u, ε] using this
  have hE_in : ξ / G.ξ_R ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hξ.1 G.hξ_R, (div_lt_one G.hξ_R).mpr (by linarith only [hξ.2, ctx.hξ₂_R, G.hξ_R])⟩
  have hu_in := (ctx.uP_close hμ (σ := 1) (by norm_num) hd hξ).2
  have hex := G.R_exact μ hμg y (Real.log_le_log hd.1 (hd.2.trans ctx.hd₂_g)) hE_in hu_in
  simp only [Real.exp_log hd.1, show ξ_R = G.ξ_R from rfl] at hex
  have hε_eq : d_v ^ 2 * (G.ξ_R * (ξ / G.ξ_R)) = ε := by dsimp [ε]; field_simp [G.hξ_R.ne']
  have hex_le : Real.exp (y + d_v • G.E_R.B μ y (G.ϑ_R μ y)).1 ≤ d_v := by
    have h := hex.2.1.2; dsimp only [y] at h; rw [Real.exp_log hd.1] at h; exact h
  have hex_E : (y + d_v • G.E_R.B μ y (G.ϑ_R μ y)).2.1 = ε / (G.ξ_R * (Real.exp (y + d_v • G.E_R.B μ y (G.ϑ_R μ y)).1) ^ 2) := by
    have h := hex.2.2.1; dsimp only [y] at h; rw [Real.exp_log hd.1, hε_eq] at h; exact h
  have hex_eq : I.Gh μ ε (d_v, d_v * u, m_R A G μ d_v ξ u) =
      (Real.exp (y + d_v • G.E_R.B μ y (G.ϑ_R μ y)).1,
       Real.exp (y + d_v • G.E_R.B μ y (G.ϑ_R μ y)).1 * (y + d_v • G.E_R.B μ y (G.ϑ_R μ y)).2.2,
       A.m0 μ (y + d_v • G.E_R.B μ y (G.ϑ_R μ y)).2.2 + G.ϑ_R μ (y + d_v • G.E_R.B μ y (G.ϑ_R μ y))) := by
    have h := hex.2.2.2.2; dsimp only [y] at h; rw [Real.exp_log hd.1, hε_eq] at h; exact h
  let y' := y + d_v • G.E_R.B μ y (G.ϑ_R μ y)
  let d' := Real.exp y'.1
  let ξ' := ε / d' ^ 2
  have hd'_eq : (I.Gh μ ε w_ex).1 = d' := congrArg Prod.fst hex_eq
  have hd'_pos : 0 < d' := Real.exp_pos y'.1
  have hd'_le : d' ≤ d_v := hex_le
  have hp_ex := ctx.pInv_ex_bd hμ hd hξ
  have hd'_lo : (1 - (1 / 16) * d_v) * d_v ≤ d' := by
    have h1 : d' = d_v - ε * I.pInv μ ε w_ex := by rw [← hd'_eq, I.Gh_eq]
    have h1' : ε * I.pInv μ ε w_ex = (d_v * ξ * I.pInv μ ε w_ex) * d_v := by dsimp [ε]; ring
    have h2' : d_v * ξ * I.pInv μ ε w_ex ≤ 1 / 16 * d_v := by
      have hp8 : I.pInv μ ε w_ex ≤ 8 * A.k_loc μ₀ := hp_ex.2.trans (by linarith only [hcb.2.2.2.2.2])
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp8 hξ.1.le) hd.1.le
      have hkξ : 8 * A.k_loc μ₀ * ξ ≤ 1 / 16 :=
        (mul_le_mul_of_nonneg_left hξ.2 (by linarith only [hk₀])).trans ctx.hξ₂_k
      nlinarith only [hmul, hkξ, hd.1]
    rw [h1]; nlinarith only [h1', h2', hd.1]
  have hd'_half : d_v / 2 ≤ d' := by
    have hd1 : d_v ≤ 1 := hd.2.trans ctx.hd₂_le1
    nlinarith only [hd'_lo, hd1, hd.1]
  have hd'_sq_lo : (1 - (1 / 8) * d_v) * d_v ^ 2 ≤ d' ^ 2 := by
    have h1 : ((1 - (1 / 16) * d_v) * d_v) ^ 2 ≤ d' ^ 2 :=
      pow_le_pow_left₀ (by nlinarith only [hd.1, hd.2, ctx.hd₂_le1]) hd'_lo 2
    nlinarith only [h1, sq_nonneg d_v]
  have hap := ctx.m_apriori true hμ hd hξ
  have hw_ex_rs : w_ex ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_s := by
    simpa [w_ex, u] using ball_subset_closedBall hap.2.2.1
  have hw_tr_rs : w_tr ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ctx.r_s := by
    have hd_r : d_v * (2 * T.M_tr + ctx.C_m + 2) ≤ ctx.r_s / 4 :=
      (mul_le_mul_of_nonneg_right hd.2 (by linarith only [T.hM_tr, ctx.hC_m])).trans ctx.hd₂_r
    have hx_a : |d_v| ≤ ctx.r_s := by rw [abs_of_pos hd.1]; nlinarith only [hd_r, hd.1, T.hM_tr, ctx.hC_m, ctx.hr_s]
    have hz_a : |χ_tr A μ d_v ε| ≤ ctx.r_s := by
      rw [← hχ_eq]
      have := hap.2.2.1; rw [mem_ball, Prod.dist_eq, Prod.dist_eq] at this
      exact le_of_lt (by simpa [Real.dist_eq] using ((le_max_left _ _).trans (le_max_right _ _)).trans_lt this)
    have hM_a : |ψ_tr A μ d_v - A.k_loc μ₀| ≤ ctx.r_s := by
      have ht := abs_add_le (ψ_tr A μ d_v - A.k_loc μ) (A.k_loc μ - A.k_loc μ₀)
      rw [sub_add_sub_cancel] at ht
      have hψ : |ψ_tr A μ d_v - A.k_loc μ| ≤ T.M_tr * d_v := by
        dsimp only [ψ_tr]; rw [show A.k_loc μ + A1_tr A μ * d_v - A.k_loc μ = A1_tr A μ * d_v by ring, abs_mul, abs_of_pos hd.1]
        exact mul_le_mul_of_nonneg_right hcb.2.1 hd.1.le
      nlinarith only [ht, hψ, ctx.hk_r μ (ball_subset_closedBall hμ), hd_r, hd.1, ctx.hC_m, ctx.hr_s]
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le (by simpa [Real.dist_eq] using hx_a) (max_le (by simpa [Real.dist_eq] using hz_a) (by simpa [Real.dist_eq] using hM_a))
  have hdn_E : ‖(μ, ε, w_ex) - (μ, ε, w_tr)‖ ≤ E_R A G μ d_v ξ := by
    have hnn : 0 ≤ E_R A G μ d_v ξ := abs_nonneg _
    exact max_le (by simp; exact hnn) (max_le (by simp; exact hnn) (max_le (by simp [w_ex, w_tr]; exact hnn)
      (max_le (by change |d_v * u - χ_tr A μ d_v ε| ≤ _; rw [hχ_eq, sub_self, abs_zero]; exact hnn)
        (by simpa [w_ex, w_tr, E_R, u] using le_rfl))))
  have hU_o : IsOpen (ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h)) :=
    isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
  have hdp_E : |I.pInv μ ε w_ex - I.pInv μ ε w_tr| ≤ ctx.L_pI * E_R A G μ d_v ξ := by
    have hm := ctx.hK_s_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun q : Λ × ℝ × Three => I.pInv q.1 q.2.1 q.2.2)
      (f' := fderiv ℝ (fun q : Λ × ℝ × Three => I.pInv q.1 q.2.1 q.2.2))
      (fun (q : Λ × ℝ × Three) (hq : q ∈ ctx.K_s) => ((I.pInv_cd.contDiffAt (hU_o.mem_nhds (by
        have h := ctx.hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2
        exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun (q : Λ × ℝ × Three) (hq : q ∈ ctx.K_s) => ctx.hb_pI q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
      (show (μ, ε, w_tr) ∈ ctx.K_s from ⟨ball_subset_closedBall hμ, hε_s, hw_tr_rs⟩)
      (show (μ, ε, w_ex) ∈ ctx.K_s from ⟨ball_subset_closedBall hμ, hε_s, hw_ex_rs⟩)
    simpa [Real.norm_eq_abs] using hm.trans (mul_le_mul_of_nonneg_left hdn_E ctx.hL_pI.le)
  have hdg_E : |I.gInv μ ε w_ex - I.gInv μ ε w_tr| ≤ ctx.L_gI * E_R A G μ d_v ξ := by
    have hm := ctx.hK_s_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun q : Λ × ℝ × Three => I.gInv q.1 q.2.1 q.2.2)
      (f' := fderiv ℝ (fun q : Λ × ℝ × Three => I.gInv q.1 q.2.1 q.2.2))
      (fun (q : Λ × ℝ × Three) (hq : q ∈ ctx.K_s) => ((I.gInv_cd.contDiffAt (hU_o.mem_nhds (by
        have h := ctx.hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2
        exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩))).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun (q : Λ × ℝ × Three) (hq : q ∈ ctx.K_s) => ctx.hb_gI q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
      (show (μ, ε, w_tr) ∈ ctx.K_s from ⟨ball_subset_closedBall hμ, hε_s, hw_tr_rs⟩)
      (show (μ, ε, w_ex) ∈ ctx.K_s from ⟨ball_subset_closedBall hμ, hε_s, hw_ex_rs⟩)
    simpa [Real.norm_eq_abs] using hm.trans (mul_le_mul_of_nonneg_left hdn_E ctx.hL_gI.le)
  let w_ex' := I.Gh μ ε w_ex
  let w_tr' := I.Gh μ ε w_tr
  have hdx' : |w_ex'.1 - w_tr'.1| ≤ ctx.L_pI * ε * E_R A G μ d_v ξ := by
    have : w_ex'.1 - w_tr'.1 = -ε * (I.pInv μ ε w_ex - I.pInv μ ε w_tr) := by simp [w_ex', w_tr', I.Gh_eq]; ring
    rw [this, abs_mul, abs_neg, abs_of_pos hε_p]
    have := mul_le_mul_of_nonneg_left hdp_E hε_p.le; linarith only [this]
  have hdz' : |w_ex'.2.1 - w_tr'.2.1| ≤ ctx.L_gI * ε * E_R A G μ d_v ξ := by
    have : w_ex'.2.1 - w_tr'.2.1 = -ε * (I.gInv μ ε w_ex - I.gInv μ ε w_tr) := by
      dsimp only [w_ex', w_tr', w_ex, w_tr]; rw [I.Gh_eq, I.Gh_eq, hχ_eq]; ring
    rw [this, abs_mul, abs_neg, abs_of_pos hε_p]
    have h1 := mul_le_mul_of_nonneg_left hdg_E hε_p.le
    calc ε * |I.gInv μ ε w_ex - I.gInv μ ε w_tr| ≤ ε * (ctx.L_gI * E_R A G μ d_v ξ) := h1
      _ = ctx.L_gI * ε * E_R A G μ d_v ξ := by ring
  have hbdef := T.bwd_def μ hμt d_v ⟨hd.1, hd.2.trans ctx.hd₂_tr⟩ ξ ⟨hξ.1, hξ.2.trans ctx.hξ₂_tr⟩
  have hχ_lip : |χ_tr A μ w_tr'.1 ε - χ_tr A μ w_ex'.1 ε| ≤ 5 * T.M_tr * |w_ex'.1 - w_tr'.1| := by
    rw [show χ_tr A μ w_tr'.1 ε - χ_tr A μ w_ex'.1 ε =
        (A.u0 μ + B2_tr A μ * (w_tr'.1 + w_ex'.1)) * (w_tr'.1 - w_ex'.1) by dsimp [χ_tr]; ring,
        abs_mul, abs_sub_comm w_tr'.1]
    have hw_ex1 : |w_ex'.1| ≤ 1 := by rw [show w_ex'.1 = d' from hd'_eq, abs_of_pos hd'_pos]; exact hd'_le.trans (hd.2.trans ctx.hd₂_le1)
    have hw_tr1 : |w_tr'.1| ≤ 1 := by
      rw [abs_le]; exact ⟨by linarith only [hbdef.2.2.1, hd.1], hbdef.2.2.2.1.trans (hd.2.trans ctx.hd₂_le1)⟩
    have hfac : |A.u0 μ + B2_tr A μ * (w_tr'.1 + w_ex'.1)| ≤ 5 * T.M_tr := by
      have ha := abs_add_le (A.u0 μ) (B2_tr A μ * (w_tr'.1 + w_ex'.1)); rw [abs_mul] at ha
      have hsum : |w_tr'.1 + w_ex'.1| ≤ 4 := (abs_add_le _ _).trans (by linarith only [hw_ex1, hw_tr1])
      have hm := mul_le_mul hcb.2.2.1 hsum (abs_nonneg _) T.hM_tr.le
      linarith only [ha, hcb.1, hm, T.hM_tr]
    exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  have hdu' : |y'.2.2 - u_P A μ 1 d' ξ'| ≤
      2 * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * d_v * ξ * E_R A G μ d_v ξ + 4 * T.C_tr * d_v ^ 3 * ξ := by
    have hz_eq : w_ex'.2.1 = d' * y'.2.2 := congrArg (fun t : Three => t.2.1) hex_eq
    have hχ' : χ_tr A μ d' ε = d' * u_P A μ 1 d' ξ' := by
      have := (mul_u_P_eq_χ_tr A μ (σ := 1) (by norm_num) d' ξ').symm
      rw [show d' ^ 2 * ξ' = ε by dsimp [ξ']; field_simp [hd'_pos.ne']] at this
      simpa using this
    have hnum : d' * |y'.2.2 - u_P A μ 1 d' ξ'| ≤
        (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * ε * E_R A G μ d_v ξ + 2 * T.C_tr * d_v ^ 4 * ξ := by
      have hsub_eq : w_ex'.2.1 - χ_tr A μ w_ex'.1 ε = d' * (y'.2.2 - u_P A μ 1 d' ξ') := by
        rw [hz_eq, show w_ex'.1 = d' from hd'_eq, hχ']; ring
      have habs : |w_ex'.2.1 - χ_tr A μ w_ex'.1 ε| = d' * |y'.2.2 - u_P A μ 1 d' ξ'| := by
        rw [hsub_eq, abs_mul, abs_of_pos hd'_pos]
      rw [← habs]
      have ht1 := abs_sub_le w_ex'.2.1 w_tr'.2.1 (χ_tr A μ w_ex'.1 ε)
      have ht2 := abs_sub_le w_tr'.2.1 (χ_tr A μ w_tr'.1 ε) (χ_tr A μ w_ex'.1 ε)
      have hf1 : |w_tr'.2.1 - χ_tr A μ w_tr'.1 ε| ≤ 2 * T.C_tr * d_v ^ 4 * ξ := by
        have := hbdef.1
        have hnn : 0 ≤ T.C_tr * d_v ^ 4 * ξ := mul_nonneg (mul_nonneg T.hC_tr.le (pow_nonneg hd.1.le 4)) hξ.1.le
        linarith only [this, hnn]
      have hχ_bd : |χ_tr A μ w_tr'.1 ε - χ_tr A μ w_ex'.1 ε| ≤ 5 * T.M_tr * ctx.L_pI * ε * E_R A G μ d_v ξ :=
        hχ_lip.trans (by
          have := mul_le_mul_of_nonneg_left hdx' (by linarith only [T.hM_tr] : 0 ≤ 5 * T.M_tr)
          linarith only [this])
      linarith only [ht1, ht2, hdz', hf1, hχ_bd]
    have hmul : (d_v / 2) * |y'.2.2 - u_P A μ 1 d' ξ'| ≤
        d_v * ((ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * d_v * ξ * E_R A G μ d_v ξ + 2 * T.C_tr * d_v ^ 3 * ξ) := by
      have h1 := (mul_le_mul_of_nonneg_right hd'_half (abs_nonneg _)).trans hnum
      linarith only [h1, show ε = d_v ^ 2 * ξ from rfl]
    exact le_of_mul_le_mul_left (show d_v * |y'.2.2 - u_P A μ 1 d' ξ'| ≤
      d_v * (2 * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * d_v * ξ * E_R A G μ d_v ξ + 4 * T.C_tr * d_v ^ 3 * ξ) by
        linarith only [hmul]) hd.1
  -- Show `w_ex', w_tr' ∈ ball (0,0,k₀) T.r_tr` for `T.M_contr_R`.
  have hM_ex_eq : w_ex'.2.2 = m_R A G μ d' ξ' y'.2.2 := by
    have h1 := congrArg (fun t : Three => t.2.2) hex_eq
    have hE' : y'.2.1 = ξ' / G.ξ_R := by
      dsimp only [ξ', d']; rw [hex_E]; field_simp [G.hξ_R.ne', hd'_pos.ne']; rfl
    have hy'_eq : y' = (Real.log d', ξ' / G.ξ_R, y'.2.2) := Prod.ext (Real.log_exp y'.1).symm (Prod.ext hE' rfl)
    dsimp only [w_ex', w_ex, m_R] at h1 ⊢
    rw [h1, ← hy'_eq]
  have hξ'_pos : 0 < ξ' := div_pos hε_p (sq_pos_of_pos hd'_pos)
  have hξ'_le : ξ' ≤ 4 * ξ := by
    have heq : ξ' = (d_v / d') ^ 2 * ξ := by dsimp [ξ', ε]; field_simp [hd'_pos.ne']
    rw [heq]
    have hrat : d_v / d' ≤ 2 := (div_le_iff₀ hd'_pos).mpr (by linarith only [hd'_half])
    have hsq : (d_v / d') ^ 2 ≤ 4 := by nlinarith only [hrat, div_nonneg hd.1.le hd'_pos.le]
    exact mul_le_mul_of_nonneg_right hsq hξ.1.le
  have hGex_in : w_ex' ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) T.r_tr := by
    have hξ1 : ξ ≤ 1 := hξ.2.trans ctx.hξ₂_le1
    have hd1 : d_v ≤ 1 := hd.2.trans ctx.hd₂_le1
    have hE'_in : ξ' / G.ξ_R ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos hξ'_pos G.hξ_R, (div_le_one G.hξ_R).mpr (by linarith only [hξ'_le, hξ.2, ctx.hξ₂_R, G.hξ_R])⟩
    have hsup' := G.R_sup μ hμg (Real.log d', ξ' / G.ξ_R, y'.2.2)
      (Real.log_le_log hd'_pos (hd'_le.trans (hd.2.trans ctx.hd₂_g))) hE'_in
    dsimp only at hsup'
    rw [Real.exp_log hd'_pos, G.θbar_R_eq, G.hξ_R_eq] at hsup'
    have hμE : μ ∈ ball μ₀ G.E_R.δ_m := ball_subset_ball G.hδ_R hμg
    have hθ0 := G.E_R.θbar_u0 μ hμE (ξ' / G.ξ_R) ⟨hE'_in.1.le, hE'_in.2⟩
    have hθ_lip : |G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ' / G.ξ_R, y'.2.2) -
        G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ' / G.ξ_R, A.u0 μ)| ≤
        ctx.C_ϑ_max * ξ' * |y'.2.2 - A.u0 μ| := by
      let φ : ℝ → ℝ := fun s => G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ' / G.ξ_R, s)
      have hcd := (G.E_R.θbar_cdb μ hμE).contDiff
      have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := fun s => fderiv ℝ (G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ)) (ξ' / G.ξ_R, s) (0, 1))
        (fun s _ => (((hcd.differentiable (by norm_num) (ξ' / G.ξ_R, s)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_const s (ξ' / G.ξ_R)).prodMk (hasDerivAt_id' s)))).hasDerivWithinAt)
        (fun s _ => by
          simpa [Real.norm_eq_abs, abs_of_pos hE'_in.1] using G.E_R.θbar_du_bd μ hμE (ξ' / G.ξ_R, s))
        (mem_univ (A.u0 μ)) (mem_univ y'.2.2)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
      have hξ_canc : G.E_R.ξ₀ * (ξ' / G.ξ_R) = ξ' := by rw [← G.hξ_R_eq]; field_simp [G.hξ_R.ne']
      calc _ ≤ G.E_R.C_ϑ * G.E_R.ξ₀ * (ξ' / G.ξ_R) * |y'.2.2 - A.u0 μ| := hm
        _ = (G.E_R.C_ϑ * ξ') * |y'.2.2 - A.u0 μ| := by rw [mul_assoc G.E_R.C_ϑ G.E_R.ξ₀ (ξ' / G.ξ_R), hξ_canc]
        _ ≤ (ctx.C_ϑ_max * ξ') * |y'.2.2 - A.u0 μ| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ctx.hC_ϑ_R hξ'_pos.le) (abs_nonneg _)
    rw [hθ0, sub_zero] at hθ_lip
    have hu_abs : |y'.2.2 - A.u0 μ| ≤ (ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) * d_v := by
      have hdu_c : |y'.2.2 - u_P A μ 1 d' ξ'| ≤ (ctx.C_m0 + 4 * T.C_tr) * d_v := by
        have hcoef : 2 * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * ξ ≤ 1 := by
          have hLm1 : 1 ≤ ctx.L_m := by rw [ctx.hL_m_eq]; linarith only [ctx.hM_e_ge1, G.hγ]
          have hnn_g : 0 ≤ ctx.L_gI + 5 * T.M_tr * ctx.L_pI :=
            add_nonneg ctx.hL_gI.le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) T.hM_tr.le) ctx.hL_pI.le)
          have h2 : 2 * ctx.L_m * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * ξ ≤ 1 / 8 := by
            have := mul_le_mul_of_nonneg_left hξ.2
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ctx.hL_m.le) hnn_g)
            linarith only [this, ctx.hξ₂_abs_R, mul_nonneg (mul_nonneg T.hM_tr.le ctx.hL_pI.le) ctx.hξ₂.le]
          have h1 : 2 * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * ξ ≤ 2 * ctx.L_m * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * ξ := by
            calc 2 * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * ξ
                = 2 * 1 * ((ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * ξ) := by ring
              _ ≤ 2 * ctx.L_m * ((ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * ξ) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hLm1]) (mul_nonneg hnn_g hξ.1.le)
              _ = 2 * ctx.L_m * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * ξ := by ring
          linarith only [h1, h2]
        have h1 : 2 * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * d_v * ξ * E_R A G μ d_v ξ ≤ ctx.C_m0 * d_v := by
          calc _ = (2 * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * ξ) * (d_v * E_R A G μ d_v ξ) := by ring
            _ ≤ 1 * (d_v * (ctx.C_m0 * d_v)) := mul_le_mul hcoef
                (mul_le_mul_of_nonneg_left hap.2.1 hd.1.le)
                (mul_nonneg hd.1.le (abs_nonneg _)) zero_le_one
            _ = (ctx.C_m0 * d_v) * d_v := by ring
            _ ≤ (ctx.C_m0 * d_v) * 1 := mul_le_mul_of_nonneg_left hd1 (mul_nonneg ctx.hC_m0.le hd.1.le)
            _ = ctx.C_m0 * d_v := mul_one _
        have h2 : 4 * T.C_tr * d_v ^ 3 * ξ ≤ 4 * T.C_tr * d_v := by
          calc _ = (4 * T.C_tr * d_v) * (d_v ^ 2 * ξ) := by ring
            _ ≤ (4 * T.C_tr * d_v) * (1 * 1) := mul_le_mul_of_nonneg_left
                (mul_le_mul (by nlinarith only [hd1, hd.1]) hξ1 hξ.1.le zero_le_one)
                (mul_nonneg (mul_nonneg (by norm_num) T.hC_tr.le) hd.1.le)
            _ = 4 * T.C_tr * d_v := by ring
        exact hdu'.trans (by linarith only [h1, h2])
      have huP' : |u_P A μ 1 d' ξ' - A.u0 μ| ≤ 8 * T.M_tr * d_v := by
        dsimp only [u_P]
        rw [show A.u0 μ + 1 * (B2_tr A μ + B0_tr A μ * ξ') * d' - A.u0 μ =
            (B2_tr A μ + B0_tr A μ * ξ') * d' by ring, abs_mul, abs_of_pos hd'_pos]
        have ha := abs_add_le (B2_tr A μ) (B0_tr A μ * ξ')
        rw [abs_mul, abs_of_pos hξ'_pos] at ha
        have hB : |B2_tr A μ| + |B0_tr A μ| * ξ' ≤ 5 * T.M_tr := by
          have := mul_le_mul hcb.2.2.2.1 (hξ'_le.trans (by linarith only [hξ1] : 4 * ξ ≤ 4)) hξ'_pos.le T.hM_tr.le
          linarith only [hcb.2.2.1, this]
        exact (mul_le_mul (ha.trans hB) hd'_le hd'_pos.le (by linarith only [T.hM_tr])).trans
          (by nlinarith only [T.hM_tr, hd.1])
      have ht := abs_add_le (y'.2.2 - u_P A μ 1 d' ξ') (u_P A μ 1 d' ξ' - A.u0 μ)
      rw [sub_add_sub_cancel] at ht
      linarith only [ht, hdu_c, huP', hd.1]
    have hK_bd : d_v * (G.K_sup + (4 * ctx.C_ϑ_max + ctx.M_e) * (ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) +
        4 * T.C_tr + 2 * T.M_tr + ctx.C_m + 2) ≤ ctx.r_s / 4 :=
      (mul_le_mul_of_nonneg_right hd.2 (by
        have := G.hK_sup; have := ctx.hC_ϑ; have := ctx.hM_e; have := ctx.hC_m0; have := T.hC_tr; have := T.hM_tr; have := ctx.hC_m
        linarith only [G.hK_sup, ctx.hC_ϑ, ctx.hM_e, ctx.hC_m0, T.hC_tr, T.hM_tr, ctx.hC_m,
          mul_nonneg (by linarith only [ctx.hC_ϑ, ctx.hM_e] : 0 ≤ 4 * ctx.C_ϑ_max + ctx.M_e)
            (by linarith only [ctx.hC_m0, T.hC_tr, T.hM_tr] : 0 ≤ ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1)])).trans ctx.hd₂_G
    have hC_pos : 0 ≤ ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1 := by linarith only [ctx.hC_m0, T.hC_tr, T.hM_tr]
    have hM_bd' : |w_ex'.2.2 - A.k_loc μ₀| < ctx.r_s := by
      have hm0 : |A.m0 μ y'.2.2 - A.k_loc μ| ≤ ctx.M_e * |y'.2.2 - A.u0 μ| := by
        rw [show A.m0 μ y'.2.2 - A.k_loc μ = -e (A.a μ) * (y'.2.2 - A.u0 μ) by dsimp [AdaptedLocalData.m0]; ring,
            abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_right (ctx.he_bd μ (ball_subset_closedBall hμ)) (abs_nonneg _)
      have hϑ' : |G.ϑ_R μ (Real.log d', ξ' / G.ξ_R, y'.2.2)| ≤ G.K_sup * d_v + 4 * ctx.C_ϑ_max * |y'.2.2 - A.u0 μ| := by
        have ht := abs_add_le
          (G.ϑ_R μ (Real.log d', ξ' / G.ξ_R, y'.2.2) - G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ' / G.ξ_R, y'.2.2))
          (G.E_R.θbar G.E_R.ξ₀ (A.v1ParamOf μ) (ξ' / G.ξ_R, y'.2.2))
        rw [sub_add_cancel] at ht
        rw [G.hξ_R_eq] at hθ_lip ht ⊢
        have h1 : G.K_sup * d' ≤ G.K_sup * d_v := mul_le_mul_of_nonneg_left hd'_le G.hK_sup.le
        have h2 : ctx.C_ϑ_max * ξ' ≤ 4 * ctx.C_ϑ_max := by
          have := mul_le_mul_of_nonneg_left (hξ'_le.trans (by linarith only [hξ1] : 4 * ξ ≤ 4)) ctx.hC_ϑ.le
          linarith only [this]
        have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (y'.2.2 - A.u0 μ))
        linarith only [ht, hsup', hθ_lip, h1, h3]
      have ht_all : |w_ex'.2.2 - A.k_loc μ| ≤ (G.K_sup + (4 * ctx.C_ϑ_max + ctx.M_e) * (ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1)) * d_v := by
        rw [hM_ex_eq]; dsimp only [m_R]
        have ht := abs_add_le (A.m0 μ y'.2.2 - A.k_loc μ) (G.ϑ_R μ (Real.log d', ξ' / G.ξ_R, y'.2.2))
        rw [show A.m0 μ y'.2.2 - A.k_loc μ + G.ϑ_R μ (Real.log d', ξ' / G.ξ_R, y'.2.2) =
            A.m0 μ y'.2.2 + G.ϑ_R μ (Real.log d', ξ' / G.ξ_R, y'.2.2) - A.k_loc μ by ring] at ht
        have hm := mul_le_mul_of_nonneg_left hu_abs (by linarith only [ctx.hC_ϑ, ctx.hM_e] : 0 ≤ 4 * ctx.C_ϑ_max + ctx.M_e)
        linarith only [ht, hm0, hϑ', hm]
      have ht0 := abs_add_le (w_ex'.2.2 - A.k_loc μ) (A.k_loc μ - A.k_loc μ₀)
      rw [sub_add_sub_cancel] at ht0
      have hkr := ctx.hk_r μ (ball_subset_closedBall hμ)
      have hle_b : d_v * (G.K_sup + (4 * ctx.C_ϑ_max + ctx.M_e) * (ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1)) ≤ ctx.r_s / 4 := by
        have hnn := mul_nonneg hd.1.le (by linarith only [T.hC_tr, T.hM_tr, ctx.hC_m] : 0 ≤ 4 * T.C_tr + 2 * T.M_tr + ctx.C_m + 2)
        have hsp : d_v * (G.K_sup + (4 * ctx.C_ϑ_max + ctx.M_e) * (ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) +
            4 * T.C_tr + 2 * T.M_tr + ctx.C_m + 2) =
            d_v * (G.K_sup + (4 * ctx.C_ϑ_max + ctx.M_e) * (ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1)) +
            d_v * (4 * T.C_tr + 2 * T.M_tr + ctx.C_m + 2) := by ring
        linarith only [hK_bd, hnn, hsp]
      linarith only [ht0, ht_all, hkr, hle_b, ctx.hr_s]
    have hx_ex' : |w_ex'.1| < ctx.r_s := by
      rw [show w_ex'.1 = d' from hd'_eq, abs_of_pos hd'_pos]
      have hle_b : d_v ≤ ctx.r_s / 4 := by
        have h1 : 1 ≤ G.K_sup + (4 * ctx.C_ϑ_max + ctx.M_e) * (ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) +
            4 * T.C_tr + 2 * T.M_tr + ctx.C_m + 2 := by
          have hm : 0 ≤ (4 * ctx.C_ϑ_max + ctx.M_e) * (ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) :=
            mul_nonneg (by linarith only [ctx.hC_ϑ, ctx.hM_e]) hC_pos
          linarith only [G.hK_sup, hm, T.hC_tr, T.hM_tr, ctx.hC_m]
        have := mul_le_mul_of_nonneg_left h1 hd.1.le
        linarith only [this, hK_bd]
      linarith only [hd'_le, hle_b, ctx.hr_s]
    have hz_ex' : |w_ex'.2.1| < ctx.r_s := by
      have hz_eq : w_ex'.2.1 = d' * y'.2.2 := congrArg (fun t : Three => t.2.1) hex_eq
      rw [hz_eq, abs_mul, abs_of_pos hd'_pos]
      have hy_a : |y'.2.2| ≤ T.M_tr + (ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) * d_v := by
        have ht := abs_add_le (y'.2.2 - A.u0 μ) (A.u0 μ); rw [sub_add_cancel] at ht
        linarith only [ht, hu_abs, hcb.1]
      have hd_r : d_v * (2 * T.M_tr + ctx.C_m + 2) ≤ ctx.r_s / 4 :=
        (mul_le_mul_of_nonneg_right hd.2 (by linarith only [T.hM_tr, ctx.hC_m])).trans ctx.hd₂_r
      have h1 : d' * |y'.2.2| ≤ d_v * T.M_tr + d_v * ((ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) * d_v) := by
        exact (mul_le_mul hd'_le hy_a (abs_nonneg _) hd.1.le).trans_eq (by ring)
      have h2 : d_v * ((ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) * d_v) ≤ ctx.r_s / 4 := by
        have hdd : d_v * d_v ≤ d_v := by nlinarith only [hd1, hd.1]
        have hm := mul_le_mul_of_nonneg_left hdd hC_pos
        have hme : 1 ≤ 4 * ctx.C_ϑ_max + ctx.M_e := by linarith only [ctx.hC_ϑ, ctx.hM_e_ge1]
        have hcoef_le : ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1 ≤
            G.K_sup + (4 * ctx.C_ϑ_max + ctx.M_e) * (ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) +
            4 * T.C_tr + 2 * T.M_tr + ctx.C_m + 2 := by
          have := mul_le_mul_of_nonneg_right hme hC_pos
          linarith only [this, G.hK_sup, T.hC_tr, T.hM_tr, ctx.hC_m]
        have hbm := mul_le_mul_of_nonneg_left hcoef_le hd.1.le
        have hmid : d_v * ((ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) * d_v) =
            (ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) * (d_v * d_v) := by ring
        linarith only [hmid, hm, hbm, hK_bd]
      have hMT_le : d_v * T.M_tr ≤ d_v * (2 * T.M_tr + ctx.C_m + 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [T.hM_tr, ctx.hC_m]) hd.1.le
      linarith only [h1, h2, hMT_le, hd_r, ctx.hr_s]
    exact ball_subset_ball ctx.hr_s_tr (by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
      exact max_lt (by simpa [Real.dist_eq] using hx_ex')
        (max_lt (by simpa [Real.dist_eq] using hz_ex') (by simpa [Real.dist_eq] using hM_bd')))
  have hGtr_in : w_tr' ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) T.r_tr := by
    have hd1 : d_v ≤ 1 := hd.2.trans ctx.hd₂_le1
    have hξ1 : ξ ≤ 1 := hξ.2.trans ctx.hξ₂_le1
    have hK_bd : d_v * (4 * T.C_tr + 2 * T.M_tr + ctx.C_m + 2) ≤ ctx.r_s / 4 :=
      (mul_le_mul_of_nonneg_right hd.2 (by linarith only [T.hC_tr, T.hM_tr, ctx.hC_m])).trans
        ((mul_le_mul_of_nonneg_left (by
          have := G.hK_sup; have := ctx.hC_ϑ; have := ctx.hM_e; have := ctx.hC_m0; have := T.hC_tr; have := T.hM_tr
          have h1 : 0 ≤ (4 * ctx.C_ϑ_max + ctx.M_e) * (ctx.C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) :=
            mul_nonneg (by linarith only [ctx.hC_ϑ, ctx.hM_e]) (by linarith only [ctx.hC_m0, T.hC_tr, T.hM_tr])
          linarith only [G.hK_sup, h1]) ctx.hd₂.le).trans ctx.hd₂_G)
    have hw_tr1 : |w_tr'.1| ≤ d_v := by
      rw [abs_of_pos (by linarith only [hbdef.2.2.1, hd.1])]; exact hbdef.2.2.2.1
    have hχ' : |χ_tr A μ w_tr'.1 ε| ≤ 3 * T.M_tr * d_v := by
      dsimp only [χ_tr]
      have ha := abs_add_le (A.u0 μ * w_tr'.1 + B2_tr A μ * w_tr'.1 ^ 2) (B0_tr A μ * ε)
      have hb := abs_add_le (A.u0 μ * w_tr'.1) (B2_tr A μ * w_tr'.1 ^ 2)
      rw [abs_mul (B0_tr A μ) ε, abs_of_pos hε_p] at ha
      rw [abs_mul (A.u0 μ) w_tr'.1, abs_mul (B2_tr A μ) (w_tr'.1 ^ 2), abs_of_nonneg (sq_nonneg w_tr'.1)] at hb
      have hw2 : w_tr'.1 ^ 2 ≤ d_v := TrialCtx.sq_le_of_abs_le_one hd.1.le hd1 hw_tr1
      have hε_d : ε ≤ d_v := by
        calc d_v ^ 2 * ξ ≤ d_v ^ 2 * 1 := mul_le_mul_of_nonneg_left hξ1 (sq_nonneg _)
          _ ≤ d_v := by nlinarith only [hd1, hd.1]
      have m1 := mul_le_mul hcb.1 hw_tr1 (abs_nonneg _) T.hM_tr.le
      have m2 := mul_le_mul hcb.2.2.1 hw2 (sq_nonneg _) T.hM_tr.le
      have m3 := mul_le_mul hcb.2.2.2.1 hε_d hε_p.le T.hM_tr.le
      linarith only [ha, hb, m1, m2, m3]
    have hψ' : |ψ_tr A μ w_tr'.1 - A.k_loc μ| ≤ T.M_tr * d_v := by
      dsimp only [ψ_tr]; rw [show A.k_loc μ + A1_tr A μ * w_tr'.1 - A.k_loc μ = A1_tr A μ * w_tr'.1 by ring, abs_mul]
      exact mul_le_mul hcb.2.1 hw_tr1 (abs_nonneg _) T.hM_tr.le
    have hx_lt : |w_tr'.1| < ctx.r_s := by
      have hnn := mul_nonneg hd.1.le (by linarith only [T.hC_tr, T.hM_tr, ctx.hC_m] : 0 ≤ 4 * T.C_tr + 2 * T.M_tr + ctx.C_m + 1)
      linarith only [hw_tr1, hK_bd, hnn, ctx.hr_s]
    have hz_lt : |w_tr'.2.1| < ctx.r_s := by
      have ht := abs_add_le (w_tr'.2.1 - χ_tr A μ w_tr'.1 ε) (χ_tr A μ w_tr'.1 ε)
      rw [sub_add_cancel] at ht
      have hdef : T.C_tr * d_v ^ 4 * ξ ≤ T.C_tr * d_v := by
        have hd3ξ : d_v ^ 3 * ξ ≤ 1 := by
          calc d_v ^ 3 * ξ ≤ 1 ^ 3 * 1 := mul_le_mul (pow_le_pow_left₀ hd.1.le hd1 3) hξ1 hξ.1.le (by norm_num)
            _ = 1 := by norm_num
        calc _ = (T.C_tr * d_v) * (d_v ^ 3 * ξ) := by ring
          _ ≤ (T.C_tr * d_v) * 1 := mul_le_mul_of_nonneg_left hd3ξ (mul_nonneg T.hC_tr.le hd.1.le)
          _ = T.C_tr * d_v := mul_one _
      have hnn := mul_nonneg hd.1.le (by linarith only [T.hC_tr, T.hM_tr, ctx.hC_m] : 0 ≤ 3 * T.C_tr + ctx.C_m + 2)
      -- Wait: `3 * T.M_tr * d_v` vs `2 * T.M_tr * d_v` in `hK_bd`! Bound with `1/4 + 1/4 < 1`.
      linarith only [ht, hbdef.1, hdef, hχ', hK_bd, hnn, ctx.hd₂_r, ctx.hr_s, mul_le_mul_of_nonneg_right hd.2 (by linarith only [T.hM_tr, ctx.hC_m] : 0 ≤ 2 * T.M_tr + ctx.C_m + 2)]
    have hM_lt : |w_tr'.2.2 - A.k_loc μ₀| < ctx.r_s := by
      have ht1 := abs_add_le (w_tr'.2.2 - ψ_tr A μ w_tr'.1) (ψ_tr A μ w_tr'.1 - A.k_loc μ)
      have ht2 := abs_add_le (w_tr'.2.2 - A.k_loc μ) (A.k_loc μ - A.k_loc μ₀)
      rw [sub_add_sub_cancel] at ht1 ht2
      have hdef : T.C_tr * d_v ^ 3 ≤ T.C_tr * d_v := by
        have hd2 : d_v ^ 2 ≤ 1 := by nlinarith only [hd1, hd.1]
        have := mul_le_mul_of_nonneg_left hd2 (mul_nonneg T.hC_tr.le hd.1.le)
        linarith only [this]
      have hnn := mul_nonneg hd.1.le (by linarith only [T.hC_tr, T.hM_tr, ctx.hC_m] : 0 ≤ 3 * T.C_tr + T.M_tr + ctx.C_m + 2)
      linarith only [ht1, ht2, hbdef.2, hdef, hψ', ctx.hk_r μ (ball_subset_closedBall hμ), hK_bd, hnn, ctx.hr_s]
    exact ball_subset_ball ctx.hr_s_tr (by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
      exact max_lt (by simpa [Real.dist_eq] using hx_lt)
        (max_lt (by simpa [Real.dist_eq] using hz_lt) (by simpa [Real.dist_eq] using hM_lt)))
  have hM_contr := T.M_contr_R μ hμt d_v ⟨hd.1, hd.2.trans ctx.hd₂_tr⟩ ξ ⟨hξ.1, hξ.2.trans ctx.hξ₂_tr⟩
    (d_v * u) (m_R A G μ d_v ξ u) (ψ_tr A μ d_v)
    (by simpa [w_ex, u] using hap.2.2.2)
    (by simpa [hχ_eq] using (T.in_hball μ hμt ε ⟨hε_p.le, (mul_le_of_le_one_right (sq_nonneg d_v) (hξ.2.trans (ctx.hξ₂_tr.trans T.hξ_tr_le1))).trans (pow_le_pow_left₀ hd.1.le (by linarith only [hd.2, ctx.hd₂_tr, T.hd_tr]) 2)⟩ d_v
      ⟨by linarith only [hd.1, T.hd_tr], by linarith only [hd.2, ctx.hd₂_tr, T.hd_tr]⟩).1)
    (by simpa [w_ex', w_ex, u] using hGex_in)
    (by simpa [w_tr', w_tr, hχ_eq] using hGtr_in)
  have hψ_diff : |ψ_tr A μ w_tr'.1 - ψ_tr A μ d'| ≤ T.M_tr * ctx.L_pI * ε * E_R A G μ d_v ξ := by
    have heq : ψ_tr A μ w_tr'.1 - ψ_tr A μ d' = A1_tr A μ * (w_tr'.1 - w_ex'.1) := by
      dsimp only [ψ_tr]; rw [show d' = w_ex'.1 from hd'_eq.symm]; ring
    rw [heq, abs_mul, abs_sub_comm w_tr'.1]
    have h1 := mul_le_mul hcb.2.1 hdx' (abs_nonneg _) T.hM_tr.le
    linarith only [h1]
  have hE_step : E_R A G μ d' ξ' ≤ (1 - (3 / 8) * d_v) * E_R A G μ d_v ξ + ctx.C_e * d_v ^ 3 := by
    have hu_lip := ctx.m_lip_u true hμ hd'_pos hξ'_pos (u_P A μ 1 d' ξ') y'.2.2
    rw [abs_sub_comm (u_P A μ 1 d' ξ')] at hu_lip
    have ht1 : E_R A G μ d' ξ' ≤ |m_R A G μ d' ξ' (u_P A μ 1 d' ξ') - m_R A G μ d' ξ' y'.2.2| +
        |w_ex'.2.2 - w_tr'.2.2| + |w_tr'.2.2 - ψ_tr A μ w_tr'.1| + |ψ_tr A μ w_tr'.1 - ψ_tr A μ d'| := by
      dsimp only [E_R]; rw [← hM_ex_eq]
      have a1 := abs_sub_le (m_R A G μ d' ξ' (u_P A μ 1 d' ξ')) w_ex'.2.2 (ψ_tr A μ d')
      have a2 := abs_sub_le w_ex'.2.2 w_tr'.2.2 (ψ_tr A μ d')
      have a3 := abs_sub_le w_tr'.2.2 (ψ_tr A μ w_tr'.1) (ψ_tr A μ d')
      linarith only [a1, a2, a3]
    have hM_def : |w_tr'.2.2 - ψ_tr A μ w_tr'.1| ≤ 3 * T.C_tr * d_v ^ 3 := by
      have hnn := mul_nonneg T.hC_tr.le (pow_nonneg hd.1.le 3)
      linarith only [hbdef.2, hnn]
    have hM_c : |w_ex'.2.2 - w_tr'.2.2| ≤ (1 - (1 / 2) * d_v) * E_R A G μ d_v ξ := by
      simpa [w_ex', w_tr', w_ex, w_tr, hχ_eq, E_R, u] using hM_contr
    have hu_term := hu_lip.trans (mul_le_mul_of_nonneg_left hdu' ctx.hL_m.le)
    have hξ1 : ξ ≤ 1 := hξ.2.trans ctx.hξ₂_le1
    have hd1 : d_v ≤ 1 := hd.2.trans ctx.hd₂_le1
    have hcoef_E : (T.M_tr * ctx.L_pI * d_v + 2 * ctx.L_m * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI)) * ξ ≤ 1 / 8 := by
      have h1 : T.M_tr * ctx.L_pI * d_v ≤ T.M_tr * ctx.L_pI := mul_le_of_le_one_right (mul_nonneg T.hM_tr.le ctx.hL_pI.le) hd1
      have h2 := mul_le_mul_of_nonneg_right (show T.M_tr * ctx.L_pI * d_v + 2 * ctx.L_m * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) ≤
          T.M_tr * ctx.L_pI + 2 * ctx.L_m * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) by linarith only [h1]) hξ.1.le
      have h3 := mul_le_mul_of_nonneg_left hξ.2
        (add_nonneg (mul_nonneg T.hM_tr.le ctx.hL_pI.le)
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ctx.hL_m.le)
            (add_nonneg ctx.hL_gI.le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) T.hM_tr.le) ctx.hL_pI.le))))
      linarith only [h2, h3, ctx.hξ₂_abs_R]
    have hcoef_C : 3 * T.C_tr + 4 * ctx.L_m * T.C_tr * ξ ≤ ctx.C_e := by
      rw [ctx.hC_e_eq]
      have := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ctx.hL_m.le) T.hC_tr.le) hξ1
      linarith only [this]
    have hE_mul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_E hd.1.le)
      (abs_nonneg (m_R A G μ d_v ξ u - ψ_tr A μ d_v))
    have hC_mul := mul_le_mul_of_nonneg_right hcoef_C (pow_nonneg hd.1.le 3)
    dsimp only [E_R] at ht1 hM_c hu_term hψ_diff ⊢
    dsimp only [ε] at hψ_diff
    have hsumE : ctx.L_m * (2 * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * d_v * ξ * |m_R A G μ d_v ξ u - ψ_tr A μ d_v| + 4 * T.C_tr * d_v ^ 3 * ξ) +
        (1 - (1 / 2) * d_v) * |m_R A G μ d_v ξ u - ψ_tr A μ d_v| + 3 * T.C_tr * d_v ^ 3 +
        T.M_tr * ctx.L_pI * (d_v ^ 2 * ξ) * |m_R A G μ d_v ξ u - ψ_tr A μ d_v| =
        ((1 - (1 / 2) * d_v) + (T.M_tr * ctx.L_pI * d_v + 2 * ctx.L_m * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI)) * ξ * d_v) *
          |m_R A G μ d_v ξ u - ψ_tr A μ d_v| + (3 * T.C_tr + 4 * ctx.L_m * T.C_tr * ξ) * d_v ^ 3 := by ring
    have hE_lin : ((1 - (1 / 2) * d_v) + (T.M_tr * ctx.L_pI * d_v + 2 * ctx.L_m * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI)) * ξ * d_v) *
        |m_R A G μ d_v ξ u - ψ_tr A μ d_v| ≤ (1 - (3 / 8) * d_v) * |m_R A G μ d_v ξ u - ψ_tr A μ d_v| := by
      have h1 := add_le_add (le_refl ((1 - (1 / 2) * d_v) * |m_R A G μ d_v ξ u - ψ_tr A μ d_v|)) hE_mul
      rw [← add_mul] at h1
      have h2 : (1 - (1 / 2) * d_v + (1 / 8) * d_v) * |m_R A G μ d_v ξ u - ψ_tr A μ d_v| =
          (1 - (3 / 8) * d_v) * |m_R A G μ d_v ξ u - ψ_tr A μ d_v| := by ring
      linarith only [h1, h2]
    calc |m_R A G μ d' ξ' (u_P A μ 1 d' ξ') - ψ_tr A μ d'|
        ≤ |m_R A G μ d' ξ' (u_P A μ 1 d' ξ') - m_R A G μ d' ξ' y'.2.2| +
            |w_ex'.2.2 - w_tr'.2.2| + |w_tr'.2.2 - ψ_tr A μ w_tr'.1| + |ψ_tr A μ w_tr'.1 - ψ_tr A μ d'| := ht1
      _ ≤ ctx.L_m * (2 * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI) * d_v * ξ * |m_R A G μ d_v ξ u - ψ_tr A μ d_v| + 4 * T.C_tr * d_v ^ 3 * ξ) +
            (1 - (1 / 2) * d_v) * |m_R A G μ d_v ξ u - ψ_tr A μ d_v| + 3 * T.C_tr * d_v ^ 3 +
            T.M_tr * ctx.L_pI * (d_v ^ 2 * ξ) * |m_R A G μ d_v ξ u - ψ_tr A μ d_v| :=
          add_le_add (add_le_add (add_le_add hu_term hM_c) hM_def) hψ_diff
      _ = ((1 - (1 / 2) * d_v) + (T.M_tr * ctx.L_pI * d_v + 2 * ctx.L_m * (ctx.L_gI + 5 * T.M_tr * ctx.L_pI)) * ξ * d_v) *
            |m_R A G μ d_v ξ u - ψ_tr A μ d_v| + (3 * T.C_tr + 4 * ctx.L_m * T.C_tr * ξ) * d_v ^ 3 := hsumE
      _ ≤ (1 - (3 / 8) * d_v) * |m_R A G μ d_v ξ u - ψ_tr A μ d_v| + ctx.C_e * d_v ^ 3 :=
          add_le_add hE_lin hC_mul
  have hsuper : E_R A G μ d' ξ' ≤ ctx.K₂ * d' ^ 2 := by
    have hfac_nn : 0 ≤ 1 - (3 / 8) * d_v := by linarith only [hd.2, ctx.hd₂_le1]
    have h1 := hE_step.trans (add_le_add (mul_le_mul_of_nonneg_left hE_le hfac_nn) le_rfl)
    have h2 : ctx.C_e ≤ ctx.K₂ / 4 := by linarith only [ctx.hK₂_e]
    have h3 : ctx.C_e * d_v ^ 3 ≤ (1 / 4) * d_v * (ctx.K₂ * d_v ^ 2) := by
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hd.1.le 3)
      linarith only [this]
    have h4 : (1 - (1 / 8) * d_v) * (ctx.K₂ * d_v ^ 2) ≤ ctx.K₂ * d' ^ 2 := by
      have := mul_le_mul_of_nonneg_left hd'_sq_lo ctx.hK₂.le
      linarith only [this]
    linarith only [h1, h3, h4]
  dsimp only; rw [hd'_eq]
  exact ⟨⟨hd'_pos, hd'_le⟩, hd'_half, hsuper⟩

private theorem exists_supCtx (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (T : TrialData A I) : Nonempty (SupCtx A I G T) := by
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hmem0 : (μ₀, (0 : ℝ), ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)) ∈ A.heightDom := by
    refine ⟨mem_ball_self A.hδ_a, ⟨neg_lt_zero.mpr A.hε_a, A.hε_a⟩, ?_⟩
    rw [show fromHeight (A.a μ₀) 0 (0, 0, A.k_loc μ₀) = 0 by simp [fromHeight]]
    exact mem_ball_self A.hr_box
  obtain ⟨s_hd, hs_hd, hhd_sub⟩ := Metric.eventually_nhds_iff.mp (A.isOpen_heightDom.mem_nhds hmem0)
  have hδ_min : 0 < min (min (G.δ_g / 2) (T.δ_tr / 2)) (min (I.δ_inv / 2) (s_hd / 4)) :=
    lt_min (lt_min (half_pos G.hδ_g) (half_pos T.hδ_tr)) (lt_min (half_pos I.hδ_inv) (by positivity))
  let r_s := min (T.r_tr / 2) (min (I.r_h / 2) (s_hd / 4))
  let ε_s := min (I.ε_inv / 2) (s_hd / 4)
  have hr_s : 0 < r_s := lt_min (half_pos T.hr_tr) (lt_min (half_pos I.hr_h) (by positivity))
  have hε_s : 0 < ε_s := lt_min (half_pos I.hε_inv) (by positivity)
  have hk_nhd : ∀ᶠ μ in 𝓝 μ₀, |A.k_loc μ - A.k_loc μ₀| < r_s / 4 := by
    have hc := A.k_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self A.hδ_a))
    have hlt := hc.eventually (Ioo_mem_nhds (by linarith only [hr_s] : A.k_loc μ₀ - r_s / 4 < A.k_loc μ₀)
      (by linarith only [hr_s] : A.k_loc μ₀ < A.k_loc μ₀ + r_s / 4))
    filter_upwards [hlt] with μ h1
    exact abs_lt.mpr ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
  obtain ⟨δ_k, hδ_k, hδ_k_sub⟩ := Metric.eventually_nhds_iff.mp hk_nhd
  let δ₂ := min (min (min (G.δ_g / 2) (T.δ_tr / 2)) (min (I.δ_inv / 2) (s_hd / 4))) (δ_k / 2)
  have hδ₂ : 0 < δ₂ := lt_min hδ_min (half_pos hδ_k)
  have hδ₂_g : δ₂ ≤ G.δ_g := (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith only [G.hδ_g])))
  have hδ₂_tr : δ₂ ≤ T.δ_tr := (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (by linarith only [T.hδ_tr])))
  have hδ₂_I : δ₂ ≤ I.δ_inv := (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith only [I.hδ_inv])))
  have hδ₂_s : δ₂ ≤ s_hd / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbox_hd : ∀ μ ∈ closedBall μ₀ δ₂, ∀ ε ∈ Icc (-ε_s) ε_s,
      ∀ w ∈ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_s,
        (μ, ε, w) ∈ A.heightDom ∧ μ ∈ ball μ₀ I.δ_inv ∧ ε ∈ Ioo (-I.ε_inv) I.ε_inv ∧
        w ∈ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h := fun μ hμ ε hε w hw => by
    have hμd : dist μ μ₀ ≤ δ₂ := mem_closedBall.mp hμ
    have hεd : |ε| ≤ ε_s := abs_le.mpr hε
    have hwd : dist w ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) ≤ r_s := mem_closedBall.mp hw
    refine ⟨hhd_sub (by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero]
      have hε_s_r : ε_s ≤ s_hd / 4 := min_le_right _ _
      have hr_s_r : r_s ≤ s_hd / 4 := (min_le_right (T.r_tr / 2) _).trans (min_le_right _ _)
      exact max_lt (hμd.trans_lt (by linarith only [hδ₂_s, hs_hd]))
        (max_lt (hεd.trans_lt (by linarith only [hε_s_r, hs_hd]))
          (hwd.trans_lt (by linarith only [hr_s_r, hs_hd])))),
      mem_ball.mpr (hμd.trans_lt (by
        have hδ_I : δ₂ ≤ I.δ_inv / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith only [hδ_I, I.hδ_inv])),
      abs_lt.mp (hεd.trans_lt (by
        have hε_I : ε_s ≤ I.ε_inv / 2 := min_le_left _ _
        linarith only [hε_I, I.hε_inv])),
      mem_ball.mpr (hwd.trans_lt (by
        have hr_I : r_s ≤ I.r_h / 2 := (min_le_right (T.r_tr / 2) _).trans (min_le_left _ _)
        linarith only [hr_I, I.hr_h]))⟩
  let K_s := closedBall μ₀ δ₂ ×ˢ (Icc (-ε_s) ε_s ×ˢ closedBall ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) r_s)
  have hK_hd : K_s ⊆ A.heightDom := fun q hq => (hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).1
  let U_I := ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h)
  have hU_I_o : IsOpen U_I := isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
  have hK_I : K_s ⊆ U_I := fun q hq =>
    let h := hbox_hd q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2; ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  obtain ⟨M_e_raw, hMe_raw⟩ := (isCompact_closedBall μ₀ δ₂).exists_bound_of_continuousOn
    (A.e_cd.continuousOn.mono (fun μ hμ => ball_subset_ball I.hδ_le (mem_ball.mpr ((mem_closedBall.mp hμ).trans_lt (by
      have hδ_I : δ₂ ≤ I.δ_inv / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith only [hδ_I, I.hδ_inv])))))
  let M_e := max M_e_raw 1
  have hM_e : 0 < M_e := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨L_p, hL_p, hb_p⟩ := exists_unif_bound_box μ₀ ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)
    ((A.pFwd_cd.fderiv_of_isOpen A.isOpen_heightDom (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 6)).continuousOn.mono hK_hd)
  obtain ⟨L_g, hL_g, hb_g⟩ := exists_unif_bound_box μ₀ ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)
    ((A.gFwd_cd.fderiv_of_isOpen A.isOpen_heightDom (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 6)).continuousOn.mono hK_hd)
  obtain ⟨L_pI, hL_pI, hb_pI⟩ := exists_unif_bound_box μ₀ ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)
    ((I.pInv_cd.fderiv_of_isOpen hU_I_o (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 5)).continuousOn.mono hK_I)
  obtain ⟨L_gI, hL_gI, hb_gI⟩ := exists_unif_bound_box μ₀ ((0 : ℝ), (0 : ℝ), A.k_loc μ₀)
    ((I.gInv_cd.fderiv_of_isOpen hU_I_o (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 5)).continuousOn.mono hK_I)
  let C_ϑ_max := max (max G.E_L.C_ϑ G.E_R.C_ϑ) 1
  have hC_ϑ : 0 < C_ϑ_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let L_m := M_e + 8 * G.γ
  have hL_m : 0 < L_m := by linarith only [hM_e, G.hγ]
  let C_m := G.K_sup + 2 * C_ϑ_max * T.M_tr + 2 * M_e * T.M_tr
  have hC_m : 0 < C_m := by have := G.hK_sup; have := T.hM_tr; positivity
  let C_m0 := C_m + T.M_tr
  let C_e := 3 * T.C_tr + 4 * L_m * T.C_tr + 1
  let B_big := G.K_sup + (4 * C_ϑ_max + M_e) * (C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) + 4 * T.C_tr + 2 * T.M_tr + C_m + 2
  have hB_big : 0 < B_big := by
    have := G.hK_sup; have := T.hC_tr; have := T.hM_tr; positivity
  let d₂ := min (min (min G.d₀ (T.d_tr / 2)) (min (1 / 2) (Real.sqrt ε_s)))
    (min (A.k_loc μ₀ / (16 * (L_p + L_pI) * (3 * T.M_tr + C_m + 2)))
      (min (r_s / (4 * B_big)) (G.r_u / (8 * T.M_tr))))
  have hd₂ : 0 < d₂ :=
    lt_min (lt_min (lt_min G.hd₀ (half_pos T.hd_tr)) (lt_min (by norm_num) (Real.sqrt_pos.mpr hε_s)))
      (lt_min (by have := T.hM_tr; positivity) (lt_min (div_pos hr_s (by positivity)) (by have := G.hr_u; have := T.hM_tr; positivity)))
  have hd₂_le_half : d₂ ≤ 1 / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hd₂_le1 : d₂ ≤ 1 := by linarith only [hd₂_le_half]
  have hd₂_sq_ε : d₂ ^ 2 ≤ ε_s :=
    (pow_le_pow_left₀ hd₂.le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)) 2).trans_eq (Real.sq_sqrt hε_s.le)
  have hd₂_G : d₂ * B_big ≤ r_s / 4 := by
    have h1 : d₂ ≤ r_s / (4 * B_big) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * B_big)).mp h1; linarith only [h2]
  have hd₂_r : d₂ * (2 * T.M_tr + C_m + 2) ≤ r_s / 4 := by
    have hle : 2 * T.M_tr + C_m + 2 ≤ B_big := by
      dsimp [B_big]
      have h1 : 0 ≤ (4 * C_ϑ_max + M_e) * (C_m0 + 4 * T.C_tr + 8 * T.M_tr + 1) :=
        mul_nonneg (by linarith only [hC_ϑ, hM_e]) (by dsimp [C_m0]; linarith only [hC_m, T.hM_tr, T.hC_tr])
      linarith only [G.hK_sup, T.hC_tr, h1]
    exact (mul_le_mul_of_nonneg_left hle hd₂.le).trans hd₂_G
  have hd₂_k : d₂ * (L_p + L_pI) * (3 * T.M_tr + C_m + 2) ≤ A.k_loc μ₀ / 16 := by
    have h1 : d₂ ≤ A.k_loc μ₀ / (16 * (L_p + L_pI) * (3 * T.M_tr + C_m + 2)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by have := T.hM_tr; positivity : 0 < 16 * (L_p + L_pI) * (3 * T.M_tr + C_m + 2))).mp h1
    linarith only [h2]
  have hd₂_ru : 2 * T.M_tr * d₂ ≤ G.r_u / 4 := by
    have h1 : d₂ ≤ G.r_u / (8 * T.M_tr) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by have := T.hM_tr; positivity : 0 < 8 * T.M_tr)).mp h1
    linarith only [h2]
  let A_L := T.M_tr * L_p + 2 * L_m * (L_g + 5 * T.M_tr * L_p) + 1
  let A_R := T.M_tr * L_pI + 2 * L_m * (L_gI + 5 * T.M_tr * L_pI) + 1
  have hAL : 0 < A_L := by have := T.hM_tr; positivity
  have hAR : 0 < A_R := by have := T.hM_tr; positivity
  let ξ₂ := min (min (min (G.ξ_L / 4) (G.ξ_R / 4)) (min T.ξ_tr 1))
    (min (1 / (128 * A.k_loc μ₀ + 1)) (min (3 / (8 * A_L)) (1 / (8 * A_R))))
  have hξ₂ : 0 < ξ₂ :=
    lt_min (lt_min (lt_min (by linarith only [G.hξ_L]) (by linarith only [G.hξ_R])) (lt_min T.hξ_tr one_pos))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hξ₂_k : 8 * A.k_loc μ₀ * ξ₂ ≤ 1 / 16 := by
    have h1 : ξ₂ ≤ 1 / (128 * A.k_loc μ₀ + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 128 * A.k_loc μ₀ + 1)).mp h1
    linarith only [h2, hξ₂]
  have hξ₂_abs_L : (T.M_tr * L_p + 2 * L_m * (L_g + 5 * T.M_tr * L_p)) * ξ₂ ≤ 3 / 8 := by
    have h1 : ξ₂ ≤ 3 / (8 * A_L) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 8 * A_L)).mp h1
    have h3 : (T.M_tr * L_p + 2 * L_m * (L_g + 5 * T.M_tr * L_p)) * ξ₂ ≤ A_L * ξ₂ :=
      mul_le_mul_of_nonneg_right (by dsimp [A_L]; linarith) hξ₂.le
    linarith only [h2, h3]
  have hξ₂_abs_R : (T.M_tr * L_pI + 2 * L_m * (L_gI + 5 * T.M_tr * L_pI)) * ξ₂ ≤ 1 / 8 := by
    have h1 : ξ₂ ≤ 1 / (8 * A_R) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 8 * A_R)).mp h1
    have h3 : (T.M_tr * L_pI + 2 * L_m * (L_gI + 5 * T.M_tr * L_pI)) * ξ₂ ≤ A_R * ξ₂ :=
      mul_le_mul_of_nonneg_right (by dsimp [A_R]; linarith) hξ₂.le
    linarith only [h2, h3]
  let K₂ := max (4 * C_e) (4 * C_m0 / d₂)
  have hK₂ : 0 < K₂ := lt_of_lt_of_le (by have := T.hC_tr; dsimp [C_e]; positivity) (le_max_left _ _)
  exact ⟨{
    δ₂ := δ₂, r_s := r_s, ε_s := ε_s, M_e := M_e, L_m := L_m
    L_p := L_p, L_g := L_g, L_pI := L_pI, L_gI := L_gI
    C_ϑ_max := C_ϑ_max, C_m := C_m, C_m0 := C_m0, C_e := C_e
    d₂ := d₂, ξ₂ := ξ₂, K₂ := K₂
    hδ₂ := hδ₂, hδ₂_g := hδ₂_g, hδ₂_tr := hδ₂_tr, hδ₂_I := hδ₂_I
    hr_s := hr_s, hr_s_tr := (min_le_left _ _).trans (by linarith only [T.hr_tr])
    hε_s := hε_s, hε_s_I := (min_le_left _ _).trans (by linarith only [I.hε_inv])
    hM_e := hM_e, hM_e_ge1 := le_max_right _ _, hL_m := hL_m, hL_m_eq := rfl
    hL_p := hL_p, hL_g := hL_g, hL_pI := hL_pI, hL_gI := hL_gI
    hC_ϑ := hC_ϑ, hC_m := hC_m, hC_m_eq := rfl
    hC_m0 := by have := T.hM_tr; dsimp [C_m0]; positivity, hC_m0_eq := rfl
    hC_e := by have := T.hC_tr; dsimp [C_e]; positivity, hC_e_eq := rfl
    hd₂ := hd₂
    hd₂_g := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    hd₂_tr := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    hd₂_le1 := hd₂_le1, hd₂_le_half := hd₂_le_half, hd₂_sq_ε := hd₂_sq_ε, hd₂_k := hd₂_k, hd₂_r := hd₂_r, hd₂_ru := hd₂_ru
    hd₂_G := hd₂_G
    hk_r := fun μ hμ => (hδ_k_sub (by have := (mem_closedBall.mp hμ).trans (min_le_right _ _); linarith only [this, hδ_k])).le
    hξ₂ := hξ₂
    hξ₂_L := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    hξ₂_R := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    hξ₂_tr := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    hξ₂_le1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    hξ₂_k := hξ₂_k, hξ₂_abs_L := hξ₂_abs_L, hξ₂_abs_R := hξ₂_abs_R
    hK₂ := hK₂, hK₂_e := le_max_left _ _, hK₂_base := le_max_right _ _
    hC_ϑ_L := (le_max_left _ _).trans (le_max_left _ _)
    hC_ϑ_R := (le_max_right _ _).trans (le_max_left _ _)
    he_bd := fun μ hμ => by
      have h : |e (A.a μ)| ≤ M_e_raw := by simpa [Real.norm_eq_abs] using hMe_raw μ hμ
      exact h.trans (le_max_left _ _)
    hb_p := hb_p, hb_g := hb_g, hb_pI := hb_pI, hb_gI := hb_gI, hbox_hd := hbox_hd
  }⟩

/-- Inward `O(d²)` supersolution on BOTH exact sheets via 1D IVT predecessor induction. -/
theorem exists_inward_supersolution (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (T : TrialData A I) :
    ∃ (δ₂ d₂ ξ₂ K₂ : ℝ),
      0 < δ₂ ∧ δ₂ ≤ min G.δ_g T.δ_tr ∧
      0 < d₂ ∧ d₂ ≤ min G.d₀ (T.d_tr / 2) ∧
      0 < ξ₂ ∧ ξ₂ ≤ min (min (G.ξ_L / 2) (G.ξ_R / 2)) T.ξ_tr ∧
      0 < K₂ ∧
      ∀ μ ∈ ball μ₀ δ₂, ∀ d_v ∈ Ioc (0 : ℝ) d₂, ∀ ξ ∈ Ioc (0 : ℝ) ξ₂,
        E_L A G μ d_v ξ ≤ K₂ * d_v ^ 2 ∧ E_R A G μ d_v ξ ≤ K₂ * d_v ^ 2 := by
  obtain ⟨ctx⟩ := exists_supCtx A I G T
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  refine ⟨ctx.δ₂, ctx.d₂, ctx.ξ₂, ctx.K₂, ctx.hδ₂, le_min ctx.hδ₂_g ctx.hδ₂_tr,
    ctx.hd₂, le_min ctx.hd₂_g ctx.hd₂_tr, ctx.hξ₂,
    le_min (le_min (ctx.hξ₂_L.trans (by linarith only [G.hξ_L])) (ctx.hξ₂_R.trans (by linarith only [G.hξ_R]))) ctx.hξ₂_tr,
    ctx.hK₂, fun μ hμ d₀ hdo ξ₀ hξo => ?_⟩
  have hμg := ball_subset_ball ctx.hδ₂_g hμ
  have hμt := ball_subset_ball ctx.hδ₂_tr hμ
  have hcb := T.coeff_bd μ hμt
  have hε_p : 0 < d₀ ^ 2 * ξ₀ := mul_pos (sq_pos_of_pos hdo.1) hξo.1
  let ε := d₀ ^ 2 * ξ₀
  let step_min := (A.k_loc μ₀ / 8) * ε
  have hstep_pos : 0 < step_min := mul_pos (by linarith only [hk₀]) hε_p
  -- Base case for any `d ∈ [d₂ / 2, d₂]` with `ε / d² ∈ (0, ξ₂]`.
  have hbase_L : ∀ d_v ∈ Ioc (0 : ℝ) ctx.d₂, ctx.d₂ / 2 ≤ d_v → ε / d_v ^ 2 ≤ ctx.ξ₂ →
      E_L A G μ d_v (ε / d_v ^ 2) ≤ ctx.K₂ * d_v ^ 2 := fun d_v hd hhalf hξ => by
    have hap := (ctx.m_apriori false hμ hd ⟨div_pos hε_p (sq_pos_of_pos hd.1), hξ⟩).2.1
    have h1 : ctx.C_m0 ≤ (ctx.K₂ / 2) * ctx.d₂ := by
      have := (div_le_iff₀ ctx.hd₂).mp ctx.hK₂_base; nlinarith only [this, ctx.hK₂, ctx.hd₂]
    have h2 : ctx.C_m0 ≤ ctx.K₂ * d_v := by nlinarith only [h1, hhalf, ctx.hK₂]
    exact hap.trans (by nlinarith only [h2, hd.1])
  have hbase_R : ∀ d_v ∈ Ioc (0 : ℝ) ctx.d₂, ctx.d₂ / 2 ≤ d_v → ε / d_v ^ 2 ≤ ctx.ξ₂ →
      E_R A G μ d_v (ε / d_v ^ 2) ≤ ctx.K₂ * d_v ^ 2 := fun d_v hd hhalf hξ => by
    have hap := (ctx.m_apriori true hμ hd ⟨div_pos hε_p (sq_pos_of_pos hd.1), hξ⟩).2.1
    have h1 : ctx.C_m0 ≤ (ctx.K₂ / 2) * ctx.d₂ := by
      have := (div_le_iff₀ ctx.hd₂).mp ctx.hK₂_base; nlinarith only [this, ctx.hK₂, ctx.hd₂]
    have h2 : ctx.C_m0 ≤ ctx.K₂ * d_v := by nlinarith only [h1, hhalf, ctx.hK₂]
    exact hap.trans (by nlinarith only [h2, hd.1])
  -- Helper: `8 * k₀ * ε ≤ d / 8` when `ε / d² ≤ ξ₂`.
  have hsh_le : ∀ d_v ∈ Ioc (0 : ℝ) ctx.d₂, ε / d_v ^ 2 ≤ ctx.ξ₂ →
      8 * A.k_loc μ₀ * ε ≤ d_v / 8 := fun d_v hd hξ => by
    have h1 : ε ≤ d_v ^ 2 * ctx.ξ₂ := (div_le_iff₀ (sq_pos_of_pos hd.1)).mp hξ |> fun h => by linarith only [h]
    have h2 : d_v ^ 2 ≤ d_v := by nlinarith only [hd.1, hd.2, ctx.hd₂_le1]
    have h3 : ε ≤ d_v * ctx.ξ₂ := h1.trans (mul_le_mul_of_nonneg_right h2 ctx.hξ₂.le)
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith only [hk₀] : 0 ≤ 8 * A.k_loc μ₀)
    have h5 := mul_le_mul_of_nonneg_left ctx.hξ₂_k hd.1.le
    linarith only [h4, h5, hd.1]
  -- Left `Nat` induction via 1D IVT predecessor.
  have hind_L : ∀ N : ℕ, ∀ d_v ∈ Ioc (0 : ℝ) ctx.d₂, ε / d_v ^ 2 ≤ ctx.ξ₂ →
      ctx.d₂ / 2 - d_v ≤ (N : ℝ) * step_min → E_L A G μ d_v (ε / d_v ^ 2) ≤ ctx.K₂ * d_v ^ 2 := by
    intro N; induction N with
    | zero =>
      intro d_v hd hξ hN; simp only [Nat.cast_zero, zero_mul] at hN
      exact hbase_L d_v hd (by linarith only [hN]) hξ
    | succ m ih =>
      intro d_v hd hξ hN
      by_cases hge : ctx.d₂ / 2 ≤ d_v
      · exact hbase_L d_v hd hge hξ
      · push_neg at hge
        let f_L : ℝ → ℝ := fun s =>
          -(A.Fh μ ε (-s, -s * u_P A μ (-1) s (ε / s ^ 2), m_L A G μ s (ε / s ^ 2) (u_P A μ (-1) s (ε / s ^ 2)))).1
        have hhi_le : d_v + 8 * A.k_loc μ₀ * ε ≤ ctx.d₂ := by
          have := hsh_le d_v hd hξ; linarith only [this, hge, hd.1]
        have hf_lo : f_L d_v ≤ d_v := by
          have hp := (ctx.pFwd_ex_bd hμ hd ⟨div_pos hε_p (sq_pos_of_pos hd.1), hξ⟩).1
          have hε_rw : d_v ^ 2 * (ε / d_v ^ 2) = ε := by field_simp [hd.1.ne']
          rw [hε_rw] at hp
          have hk_pos : 0 < A.k_loc μ := by linarith only [hcb.2.2.2.2.1, hk₀]
          change -(-d_v + ε * A.pFwd μ ε _) ≤ d_v; nlinarith only [hp, hε_p, hk_pos]
        have hf_hi : d_v ≤ f_L (d_v + 8 * A.k_loc μ₀ * ε) := by
          have hpos_sh : 0 < 8 * A.k_loc μ₀ * ε := mul_pos (mul_pos (by norm_num) hk₀) hε_p
          have hs_mem : d_v + 8 * A.k_loc μ₀ * ε ∈ Ioc (0 : ℝ) ctx.d₂ := ⟨by linarith only [hd.1, hpos_sh], hhi_le⟩
          have hs_ξ : ε / (d_v + 8 * A.k_loc μ₀ * ε) ^ 2 ≤ ctx.ξ₂ :=
            (div_le_div_of_nonneg_left hε_p.le (sq_pos_of_pos hd.1)
              (pow_le_pow_left₀ hd.1.le (by linarith only [hpos_sh]) 2)).trans hξ
          have hp := (ctx.pFwd_ex_bd hμ hs_mem ⟨div_pos hε_p (sq_pos_of_pos hs_mem.1), hs_ξ⟩).2
          have hε_rw : (d_v + 8 * A.k_loc μ₀ * ε) ^ 2 * (ε / (d_v + 8 * A.k_loc μ₀ * ε) ^ 2) = ε := by
            field_simp [hs_mem.1.ne']
          rw [hε_rw] at hp
          have hp' : A.pFwd μ ε _ ≤ 8 * A.k_loc μ₀ := hp.trans (by linarith only [hcb.2.2.2.2.2])
          change d_v ≤ -(-(d_v + 8 * A.k_loc μ₀ * ε) + ε * A.pFwd μ ε _)
          nlinarith only [hp', hε_p]
        have hf_cont : ContinuousOn f_L (Icc d_v (d_v + 8 * A.k_loc μ₀ * ε)) := fun s hs => by
          have hs_pos : 0 < s := lt_of_lt_of_le hd.1 hs.1
          have hs_mem : s ∈ Ioc (0 : ℝ) ctx.d₂ := ⟨hs_pos, hs.2.trans hhi_le⟩
          have hs_ξ : ε / s ^ 2 ≤ ctx.ξ₂ :=
            (div_le_div_of_nonneg_left hε_p.le (sq_pos_of_pos hd.1) (pow_le_pow_left₀ hd.1.le hs.1 2)).trans hξ
          have hξ_c : ContinuousAt (fun t : ℝ => ε / t ^ 2) s :=
            continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hs_pos.ne')
          have hu_c : ContinuousAt (fun t : ℝ => u_P A μ (-1) t (ε / t ^ 2)) s :=
            continuousAt_const.add ((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul hξ_c))).mul continuousAt_id)
          have hE_pos : 0 < (ε / s ^ 2) / G.ξ_L := div_pos (div_pos hε_p (sq_pos_of_pos hs_pos)) G.hξ_L
          have hϑ_c : ContinuousAt (fun t : ℝ => G.ϑ_L μ (Real.log t, (ε / t ^ 2) / G.ξ_L, u_P A μ (-1) t (ε / t ^ 2))) s :=
            ((G.L_cd μ hμg).continuousOn.continuousAt ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds
              (show (Real.log s, (ε / s ^ 2) / G.ξ_L, u_P A μ (-1) s (ε / s ^ 2)) ∈ univ ×ˢ (Ioi (0 : ℝ) ×ˢ univ) from
                ⟨trivial, hE_pos, trivial⟩))).comp
              (f := fun t : ℝ => (Real.log t, (ε / t ^ 2) / G.ξ_L, u_P A μ (-1) t (ε / t ^ 2)))
              ((Real.continuousAt_log hs_pos.ne').prodMk ((hξ_c.div_const G.ξ_L).prodMk hu_c))
          have hm_c : ContinuousAt (fun t : ℝ => m_L A G μ t (ε / t ^ 2) (u_P A μ (-1) t (ε / t ^ 2))) s :=
            (((A.m0_cd.continuousOn.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds
              (show (μ, u_P A μ (-1) s (ε / s ^ 2)) ∈ ball μ₀ A.δ_a ×ˢ univ from ⟨ctx.hδ_sub_a hμ, trivial⟩))).comp
              (f := fun t : ℝ => (μ, u_P A μ (-1) t (ε / t ^ 2)))
              ((continuousAt_const (y := μ)).prodMk hu_c))).add hϑ_c
          have hw_c : ContinuousAt (fun t : ℝ => (μ, ε, (-t, -t * u_P A μ (-1) t (ε / t ^ 2), m_L A G μ t (ε / t ^ 2) (u_P A μ (-1) t (ε / t ^ 2))))) s :=
            (continuousAt_const (y := μ)).prodMk ((continuousAt_const (y := ε)).prodMk
              (continuousAt_id.neg.prodMk ((continuousAt_id.neg.mul hu_c).prodMk hm_c)))
          have hap := ctx.m_apriori false hμ hs_mem ⟨div_pos hε_p (sq_pos_of_pos hs_pos), hs_ξ⟩
          have hε_rw : s ^ 2 * (ε / s ^ 2) = ε := by field_simp [hs_pos.ne']
          have hε_s : ε ∈ Icc (-ctx.ε_s) ctx.ε_s :=
            ⟨by linarith only [hε_p, ctx.hε_s],
             (hε_rw ▸ (mul_le_of_le_one_right (sq_nonneg s) (hs_ξ.trans ctx.hξ₂_le1))).trans
               ((pow_le_pow_left₀ hs_pos.le hs_mem.2 2).trans ctx.hd₂_sq_ε)⟩
          have hmem_hd : (μ, ε, (-s, -s * u_P A μ (-1) s (ε / s ^ 2), m_L A G μ s (ε / s ^ 2) (u_P A μ (-1) s (ε / s ^ 2)))) ∈ A.heightDom :=
            (ctx.hbox_hd μ (ball_subset_closedBall hμ) ε hε_s _ (by simpa using ball_subset_closedBall hap.2.2.1)).1
          have hp_c : ContinuousAt (fun t : ℝ => A.pFwd μ ε (-t, -t * u_P A μ (-1) t (ε / t ^ 2), m_L A G μ t (ε / t ^ 2) (u_P A μ (-1) t (ε / t ^ 2)))) s :=
            (A.pFwd_cd.continuousOn.continuousAt (A.isOpen_heightDom.mem_nhds hmem_hd)).comp
              (f := fun t : ℝ => (μ, ε, (-t, -t * u_P A μ (-1) t (ε / t ^ 2), m_L A G μ t (ε / t ^ 2) (u_P A μ (-1) t (ε / t ^ 2))))) hw_c
          exact ((continuousAt_id.neg.add (continuousAt_const.mul hp_c)).neg).continuousWithinAt
        obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc
          (by linarith only [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hk₀) hε_p] : d_v ≤ d_v + 8 * A.k_loc μ₀ * ε)
          hf_cont ⟨hf_lo, hf_hi⟩
        have hs_pos : 0 < s := lt_of_lt_of_le hd.1 hs_mem.1
        have hs_in : s ∈ Ioc (0 : ℝ) ctx.d₂ := ⟨hs_pos, hs_mem.2.trans hhi_le⟩
        have hs_ξ : ε / s ^ 2 ≤ ctx.ξ₂ :=
          (div_le_div_of_nonneg_left hε_p.le (sq_pos_of_pos hd.1) (pow_le_pow_left₀ hd.1.le hs_mem.1 2)).trans hξ
        have hs_inc : d_v + step_min ≤ s := by
          have hp := (ctx.pFwd_ex_bd hμ hs_in ⟨div_pos hε_p (sq_pos_of_pos hs_pos), hs_ξ⟩).1
          have hε_rw : s ^ 2 * (ε / s ^ 2) = ε := by field_simp [hs_pos.ne']
          rw [hε_rw] at hp
          have h1 : d_v = s - ε * A.pFwd μ ε (-s, -s * u_P A μ (-1) s (ε / s ^ 2), m_L A G μ s (ε / s ^ 2) (u_P A μ (-1) s (ε / s ^ 2))) := by
            have : f_L s = d_v := hs_eq; dsimp only [f_L, AdaptedLocalData.Fh] at this; linarith only [this]
          have hp' : A.k_loc μ₀ / 8 ≤ A.pFwd μ ε (-s, -s * u_P A μ (-1) s (ε / s ^ 2), m_L A G μ s (ε / s ^ 2) (u_P A μ (-1) s (ε / s ^ 2))) := by
            linarith only [hp, hcb.2.2.2.2.1]
          dsimp only [step_min]; nlinarith only [h1, hp', hε_p]
        have hih := ih s hs_in hs_ξ (by push_cast at hN; linarith only [hN, hs_inc])
        have hst := ctx.step_L hμ hs_in ⟨div_pos hε_p (sq_pos_of_pos hs_pos), hs_ξ⟩ hih
        have hε_rw : s ^ 2 * (d₀ ^ 2 * ξ₀ / s ^ 2) = ε := by dsimp only [ε]; field_simp [hs_pos.ne']
        have hst' := hst.2.2
        simp only [hε_rw] at hst'
        have hfd : -(A.Fh μ ε (-s, -s * u_P A μ (-1) s (ε / s ^ 2), m_L A G μ s (ε / s ^ 2) (u_P A μ (-1) s (ε / s ^ 2)))).1 = d_v := hs_eq
        rw [hfd] at hst'; exact hst'
  -- Right `Nat` induction via 1D IVT predecessor.
  have hind_R : ∀ N : ℕ, ∀ d_v ∈ Ioc (0 : ℝ) ctx.d₂, ε / d_v ^ 2 ≤ ctx.ξ₂ →
      ctx.d₂ / 2 - d_v ≤ (N : ℝ) * step_min → E_R A G μ d_v (ε / d_v ^ 2) ≤ ctx.K₂ * d_v ^ 2 := by
    intro N; induction N with
    | zero =>
      intro d_v hd hξ hN; simp only [Nat.cast_zero, zero_mul] at hN
      exact hbase_R d_v hd (by linarith only [hN]) hξ
    | succ m ih =>
      intro d_v hd hξ hN
      by_cases hge : ctx.d₂ / 2 ≤ d_v
      · exact hbase_R d_v hd hge hξ
      · push_neg at hge
        let f_R : ℝ → ℝ := fun s =>
          (I.Gh μ ε (s, s * u_P A μ 1 s (ε / s ^ 2), m_R A G μ s (ε / s ^ 2) (u_P A μ 1 s (ε / s ^ 2)))).1
        have hhi_le : d_v + 8 * A.k_loc μ₀ * ε ≤ ctx.d₂ := by
          have := hsh_le d_v hd hξ; linarith only [this, hge, hd.1]
        have hf_lo : f_R d_v ≤ d_v := by
          have hp := (ctx.pInv_ex_bd hμ hd ⟨div_pos hε_p (sq_pos_of_pos hd.1), hξ⟩).1
          have hε_rw : d_v ^ 2 * (ε / d_v ^ 2) = ε := by field_simp [hd.1.ne']
          rw [hε_rw] at hp
          have hk_pos : 0 < A.k_loc μ := by linarith only [hcb.2.2.2.2.1, hk₀]
          change (I.Gh μ ε _).1 ≤ d_v; rw [I.Gh_eq]; nlinarith only [hp, hε_p, hk_pos]
        have hf_hi : d_v ≤ f_R (d_v + 8 * A.k_loc μ₀ * ε) := by
          have hpos_sh : 0 < 8 * A.k_loc μ₀ * ε := mul_pos (mul_pos (by norm_num) hk₀) hε_p
          have hs_mem : d_v + 8 * A.k_loc μ₀ * ε ∈ Ioc (0 : ℝ) ctx.d₂ := ⟨by linarith only [hd.1, hpos_sh], hhi_le⟩
          have hs_ξ : ε / (d_v + 8 * A.k_loc μ₀ * ε) ^ 2 ≤ ctx.ξ₂ :=
            (div_le_div_of_nonneg_left hε_p.le (sq_pos_of_pos hd.1)
              (pow_le_pow_left₀ hd.1.le (by linarith only [hpos_sh]) 2)).trans hξ
          have hp := (ctx.pInv_ex_bd hμ hs_mem ⟨div_pos hε_p (sq_pos_of_pos hs_mem.1), hs_ξ⟩).2
          have hε_rw : (d_v + 8 * A.k_loc μ₀ * ε) ^ 2 * (ε / (d_v + 8 * A.k_loc μ₀ * ε) ^ 2) = ε := by
            field_simp [hs_mem.1.ne']
          rw [hε_rw] at hp
          have hp' : I.pInv μ ε _ ≤ 8 * A.k_loc μ₀ := hp.trans (by linarith only [hcb.2.2.2.2.2])
          change d_v ≤ (I.Gh μ ε _).1; rw [I.Gh_eq]; nlinarith only [hp', hε_p]
        have hf_cont : ContinuousOn f_R (Icc d_v (d_v + 8 * A.k_loc μ₀ * ε)) := fun s hs => by
          have hs_pos : 0 < s := lt_of_lt_of_le hd.1 hs.1
          have hs_mem : s ∈ Ioc (0 : ℝ) ctx.d₂ := ⟨hs_pos, hs.2.trans hhi_le⟩
          have hs_ξ : ε / s ^ 2 ≤ ctx.ξ₂ :=
            (div_le_div_of_nonneg_left hε_p.le (sq_pos_of_pos hd.1) (pow_le_pow_left₀ hd.1.le hs.1 2)).trans hξ
          have hξ_c : ContinuousAt (fun t : ℝ => ε / t ^ 2) s :=
            continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hs_pos.ne')
          have hu_c : ContinuousAt (fun t : ℝ => u_P A μ 1 t (ε / t ^ 2)) s :=
            continuousAt_const.add ((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul hξ_c))).mul continuousAt_id)
          have hE_pos : 0 < (ε / s ^ 2) / G.ξ_R := div_pos (div_pos hε_p (sq_pos_of_pos hs_pos)) G.hξ_R
          have hϑ_c : ContinuousAt (fun t : ℝ => G.ϑ_R μ (Real.log t, (ε / t ^ 2) / G.ξ_R, u_P A μ 1 t (ε / t ^ 2))) s :=
            ((G.R_cd μ hμg).continuousOn.continuousAt ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds
              (show (Real.log s, (ε / s ^ 2) / G.ξ_R, u_P A μ 1 s (ε / s ^ 2)) ∈ univ ×ˢ (Ioi (0 : ℝ) ×ˢ univ) from
                ⟨trivial, hE_pos, trivial⟩))).comp
              (f := fun t : ℝ => (Real.log t, (ε / t ^ 2) / G.ξ_R, u_P A μ 1 t (ε / t ^ 2)))
              ((Real.continuousAt_log hs_pos.ne').prodMk ((hξ_c.div_const G.ξ_R).prodMk hu_c))
          have hm_c : ContinuousAt (fun t : ℝ => m_R A G μ t (ε / t ^ 2) (u_P A μ 1 t (ε / t ^ 2))) s :=
            (((A.m0_cd.continuousOn.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds
              (show (μ, u_P A μ 1 s (ε / s ^ 2)) ∈ ball μ₀ A.δ_a ×ˢ univ from ⟨ctx.hδ_sub_a hμ, trivial⟩))).comp
              (f := fun t : ℝ => (μ, u_P A μ 1 t (ε / t ^ 2)))
              ((continuousAt_const (y := μ)).prodMk hu_c))).add hϑ_c
          have hw_c : ContinuousAt (fun t : ℝ => (μ, ε, (t, t * u_P A μ 1 t (ε / t ^ 2), m_R A G μ t (ε / t ^ 2) (u_P A μ 1 t (ε / t ^ 2))))) s :=
            (continuousAt_const (y := μ)).prodMk ((continuousAt_const (y := ε)).prodMk
              (continuousAt_id.prodMk ((continuousAt_id.mul hu_c).prodMk hm_c)))
          have hap := ctx.m_apriori true hμ hs_mem ⟨div_pos hε_p (sq_pos_of_pos hs_pos), hs_ξ⟩
          have hε_rw : s ^ 2 * (ε / s ^ 2) = ε := by field_simp [hs_pos.ne']
          have hε_s : ε ∈ Icc (-ctx.ε_s) ctx.ε_s :=
            ⟨by linarith only [hε_p, ctx.hε_s],
             (hε_rw ▸ (mul_le_of_le_one_right (sq_nonneg s) (hs_ξ.trans ctx.hξ₂_le1))).trans
               ((pow_le_pow_left₀ hs_pos.le hs_mem.2 2).trans ctx.hd₂_sq_ε)⟩
          have hmem := ctx.hbox_hd μ (ball_subset_closedBall hμ) ε hε_s _ (by simpa using ball_subset_closedBall hap.2.2.1)
          have hU_o : IsOpen (ball μ₀ I.δ_inv ×ˢ (Ioo (-I.ε_inv) I.ε_inv ×ˢ ball ((0 : ℝ), (0 : ℝ), A.k_loc μ₀) I.r_h)) :=
            isOpen_ball.prod (isOpen_Ioo.prod isOpen_ball)
          have hp_c : ContinuousAt (fun t : ℝ => I.pInv μ ε (t, t * u_P A μ 1 t (ε / t ^ 2), m_R A G μ t (ε / t ^ 2) (u_P A μ 1 t (ε / t ^ 2)))) s :=
            (I.pInv_cd.continuousOn.continuousAt (hU_o.mem_nhds (by
              exact ⟨hmem.2.1, hmem.2.2.1, by simpa using hmem.2.2.2⟩))).comp
              (f := fun t : ℝ => (μ, ε, (t, t * u_P A μ 1 t (ε / t ^ 2), m_R A G μ t (ε / t ^ 2) (u_P A μ 1 t (ε / t ^ 2))))) hw_c
          have hfeq : f_R = fun t => t - ε * I.pInv μ ε (t, t * u_P A μ 1 t (ε / t ^ 2), m_R A G μ t (ε / t ^ 2) (u_P A μ 1 t (ε / t ^ 2))) :=
            funext fun t => by simp [f_R, I.Gh_eq]
          rw [hfeq]; exact (continuousAt_id.sub (continuousAt_const.mul hp_c)).continuousWithinAt
        obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc
          (by linarith only [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hk₀) hε_p] : d_v ≤ d_v + 8 * A.k_loc μ₀ * ε)
          hf_cont ⟨hf_lo, hf_hi⟩
        have hs_pos : 0 < s := lt_of_lt_of_le hd.1 hs_mem.1
        have hs_in : s ∈ Ioc (0 : ℝ) ctx.d₂ := ⟨hs_pos, hs_mem.2.trans hhi_le⟩
        have hs_ξ : ε / s ^ 2 ≤ ctx.ξ₂ :=
          (div_le_div_of_nonneg_left hε_p.le (sq_pos_of_pos hd.1) (pow_le_pow_left₀ hd.1.le hs_mem.1 2)).trans hξ
        have hs_inc : d_v + step_min ≤ s := by
          have hp := (ctx.pInv_ex_bd hμ hs_in ⟨div_pos hε_p (sq_pos_of_pos hs_pos), hs_ξ⟩).1
          have hε_rw : s ^ 2 * (ε / s ^ 2) = ε := by field_simp [hs_pos.ne']
          rw [hε_rw] at hp
          have h1 : d_v = s - ε * I.pInv μ ε (s, s * u_P A μ 1 s (ε / s ^ 2), m_R A G μ s (ε / s ^ 2) (u_P A μ 1 s (ε / s ^ 2))) := by
            have : f_R s = d_v := hs_eq; dsimp only [f_R] at this; rw [I.Gh_eq] at this; linarith only [this]
          have hp' : A.k_loc μ₀ / 8 ≤ I.pInv μ ε (s, s * u_P A μ 1 s (ε / s ^ 2), m_R A G μ s (ε / s ^ 2) (u_P A μ 1 s (ε / s ^ 2))) := by
            linarith only [hp, hcb.2.2.2.2.1]
          dsimp only [step_min]; nlinarith only [h1, hp', hε_p]
        have hih := ih s hs_in hs_ξ (by push_cast at hN; linarith only [hN, hs_inc])
        have hst := ctx.step_R hμ hs_in ⟨div_pos hε_p (sq_pos_of_pos hs_pos), hs_ξ⟩ hih
        have hε_rw : s ^ 2 * (d₀ ^ 2 * ξ₀ / s ^ 2) = ε := by dsimp only [ε]; field_simp [hs_pos.ne']
        have hst' := hst.2.2
        simp only [hε_rw] at hst'
        have hfd : (I.Gh μ ε (s, s * u_P A μ 1 s (ε / s ^ 2), m_R A G μ s (ε / s ^ 2) (u_P A μ 1 s (ε / s ^ 2)))).1 = d_v := hs_eq
        rw [hfd] at hst'; exact hst'
  obtain ⟨N, hN⟩ := exists_nat_ge ((ctx.d₂ / 2 - d₀) / step_min)
  have hN' : ctx.d₂ / 2 - d₀ ≤ (N : ℝ) * step_min := (div_le_iff₀ hstep_pos).mp hN
  have hξ_eq : ε / d₀ ^ 2 = ξ₀ := by dsimp [ε]; field_simp [hdo.1.ne']
  exact ⟨by simpa [hξ_eq] using hind_L N d₀ hdo (hξ_eq.le.trans hξo.2) hN',
         by simpa [hξ_eq] using hind_R N d₀ hdo (hξ_eq.le.trans hξo.2) hN'⟩

end TrialPoly


/-! ### 6. Sharp `O(h²)` central height estimate `central_height_O_eps` -/

section CentralHeight

variable {Λ E : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d : Data Λ E} {μ₀ : Λ}

/-- Rescaled `N = 2` trial curve in central `(r, Z, M)` coordinates. -/
def Y_tr (A : AdaptedLocalData d μ₀) (μ : Λ) (h r : ℝ) : Three :=
  (r, χ_tr A μ (h * r) (h ^ 2) / h, ψ_tr A μ (h * r))

lemma scaleH_Y_tr (A : AdaptedLocalData d μ₀) (μ : Λ) {h : ℝ} (hh : h ≠ 0) (r : ℝ) :
    scaleH h (Y_tr A μ h r) = (h * r, χ_tr A μ (h * r) (h ^ 2), ψ_tr A μ (h * r)) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change h * (χ_tr A μ (h * r) (h ^ 2) / h) = χ_tr A μ (h * r) (h ^ 2)
  field_simp [hh]

lemma Y_tr_zero (A : AdaptedLocalData d μ₀) (μ : Λ) {h : ℝ} (hh : h ≠ 0) :
    Y_tr A μ h 0 = (0, B0_tr A μ * h, A.k_loc μ) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change χ_tr A μ (h * 0) (h ^ 2) / h = B0_tr A μ * h
    dsimp only [χ_tr]; field_simp [hh]; ring
  · change ψ_tr A μ (h * 0) = A.k_loc μ; simp [ψ_tr]

lemma Y_tr_snd_eq_uP (A : AdaptedLocalData d μ₀) (μ : Λ) {σ h d_v : ℝ}
    (hσ : σ ^ 2 = 1) (hh : h ≠ 0) (hd : d_v ≠ 0) :
    let r := σ * d_v / h
    (Y_tr A μ h r).2.1 / r = u_P A μ σ d_v (h ^ 2 / d_v ^ 2) := by
  intro r
  have h1 : (Y_tr A μ h r).2.1 = χ_tr A μ (σ * d_v) (d_v ^ 2 * (h ^ 2 / d_v ^ 2)) / h := by
    dsimp only [Y_tr, r]
    rw [show h * (σ * d_v / h) = σ * d_v by field_simp [hh],
        show d_v ^ 2 * (h ^ 2 / d_v ^ 2) = h ^ 2 by field_simp [hd]]
  rw [h1, ← mul_u_P_eq_χ_tr A μ hσ d_v (h ^ 2 / d_v ^ 2)]
  have hσ_ne : σ ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  dsimp only [r]; field_simp [hh, hd, hσ_ne]

private structure HeightCtx (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (T : TrialData A I) {R₀ : ℝ} (C : CentralData A I G R₀)
    (δ₂ d₂ ξ₂ K₂ : ℝ) where
  hR₀ : 0 < R₀
  hδ₂ : 0 < δ₂
  hd₂ : 0 < d₂
  hξ₂ : 0 < ξ₂
  hK₂ : 0 < K₂
  hT_cut : 1 / Real.sqrt ξ₂ + 1 ≤ C.T_cut
  δ_h : ℝ
  h_h : ℝ
  s_box : ℝ
  M_e : ℝ
  L_m : ℝ
  L_Y : ℝ
  T_hi : ℝ
  C_3 : ℝ
  C_orb : ℝ
  C_star : ℝ
  C_F : ℝ
  C_h0 : ℝ
  hδ_h : 0 < δ_h
  hδ_h_c : δ_h ≤ C.δ_c
  hδ_h_tr : δ_h ≤ T.δ_tr
  hδ_h_2 : δ_h ≤ δ₂
  hδ_h_S : δ_h ≤ C.S.δ_H
  hh_h : 0 < h_h
  hh_h_c : h_h ≤ C.h_c
  hh_h_S : h_h ≤ C.S.h_H / 2
  hh_h_1 : h_h ≤ 1
  hs_box : 0 < s_box
  hM_e : 0 < M_e
  hL_m : 0 < L_m
  hL_m_eq : L_m = M_e + 8 * G.γ
  hL_Y : 0 < L_Y
  hL_Y_eq : L_Y = T.M_tr * (2 * C.R_big + 2) + 1
  hT_hi : 0 < T_hi
  hT_hi_eq : T_hi = (C.T_match + 2) / A.k_loc μ₀
  hC_3 : 0 < C_3
  hC_3_eq : C_3 = T.C_tr * (C.R_big ^ 3 + C.R_big ^ 2 + C.R_big + 2)
  hC_orb : 0 < C_orb
  hC_orb_eq : C_orb = Real.exp ((1 + L_Y) * C.S.C_H * T_hi) * C_3 * T_hi
  hC_star : 0 < C_star
  hC_star_eq : C_star = Real.exp (C.S.C_H * T_hi) * (T.M_tr + C.C_lin)
  hC_F : 0 < C_F
  hC_F_eq : C_F = 4 * C_orb * (1 + L_m) + K₂ * C.R_big ^ 2
  hC_h0 : 0 < C_h0
  hC_h0_eq : C_h0 = 2 * C.C_inv * C_F
  hsmall_rb : T.M_tr * h_h ≤ C.r_b
  hsmall_d : h_h * C.R_big ≤ min (T.d_tr / 2) d₂
  hsmall_dt : h_h ≤ T.d_tr / 2
  hsmall_CH : C.S.C_H * h_h ≤ 1
  hsmall_Lp : 2 * L_Y * C.S.C_H * h_h ≤ 1 / 2
  hsmall_s1 : (1 + T.M_tr) * (C_star + C.C_end) * h_h ≤ s_box / 4
  hsmall_s5 : (1 + T.M_tr) * (C_star + C.C_end + 8 * C_orb + 1) * h_h +
    T.M_tr * (C.R_big ^ 2 + C.R_big + 1) * h_h ≤ s_box / 16
  hmargin : ∀ μ ∈ ball μ₀ δ_h, ∀ h ∈ Ioo 0 h_h, ∀ n ≤ C.N_step μ h,
    let k := A.k_loc μ
    let u₀ := A.u0 μ
    let t := (n : ℝ) * h
    |k * t| ≤ C.R_big - s_box ∧
    |u₀ * (k * t)| ≤ C.R_big - s_box ∧
    |k - A.k_loc μ₀| ≤ C.r_M - s_box
  he_bd : ∀ μ ∈ ball μ₀ δ_h, |e (A.a μ)| ≤ M_e
  hsup : ∀ μ ∈ ball μ₀ δ₂, ∀ d_v ∈ Ioc (0 : ℝ) d₂, ∀ ξ ∈ Ioc (0 : ℝ) ξ₂,
    E_L A G μ d_v ξ ≤ K₂ * d_v ^ 2 ∧ E_R A G μ d_v ξ ≤ K₂ * d_v ^ 2

private abbrev HeightCtx.K_b {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} {R₀ : ℝ} {C : CentralData A I G R₀}
    {δ₂ d₂ ξ₂ K₂ : ℝ} (_ctx : HeightCtx A I G T C δ₂ d₂ ξ₂ K₂) : Set Three :=
  Icc (-C.R_big) C.R_big ×ˢ (Icc (-C.R_big) C.R_big ×ˢ
    Icc (A.k_loc μ₀ - C.r_M) (A.k_loc μ₀ + C.r_M))

private lemma HeightCtx.mem_Kb_iff {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} {R₀ : ℝ} {C : CentralData A I G R₀}
    {δ₂ d₂ ξ₂ K₂ : ℝ} (ctx : HeightCtx A I G T C δ₂ d₂ ξ₂ K₂) (Y : Three) :
    Y ∈ ctx.K_b ↔ |Y.1| ≤ C.R_big ∧ |Y.2.1| ≤ C.R_big ∧ |Y.2.2 - A.k_loc μ₀| ≤ C.r_M := by
  simp only [HeightCtx.K_b, mem_prod, mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, ⟨by linarith only [h3.1], by linarith only [h3.2]⟩⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, ⟨by linarith only [h3.1], by linarith only [h3.2]⟩⟩

private lemma HeightCtx.hK_b_cv {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} {R₀ : ℝ} {C : CentralData A I G R₀}
    {δ₂ d₂ ξ₂ K₂ : ℝ} (ctx : HeightCtx A I G T C δ₂ d₂ ξ₂ K₂) : Convex ℝ ctx.K_b :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

private lemma HeightCtx.Φ_fwd_lip {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} {R₀ : ℝ} {C : CentralData A I G R₀}
    {δ₂ d₂ ξ₂ K₂ : ℝ} (ctx : HeightCtx A I G T C δ₂ d₂ ξ₂ K₂)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ_h) {h : ℝ} (hh : h ∈ Ioo 0 ctx.h_h)
    {Y₁ Y₂ : Three} (h1 : Y₁ ∈ ctx.K_b) (h2 : Y₂ ∈ ctx.K_b) :
    ‖C.Φ_fwd μ h Y₁ - C.Φ_fwd μ h Y₂‖ ≤ (1 + C.S.C_H * h) * ‖Y₁ - Y₂‖ ∧
    ‖C.S.H_fwd μ h Y₁ - C.S.H_fwd μ h Y₂‖ ≤ C.S.C_H * ‖Y₁ - Y₂‖ := by
  have hμS := ball_subset_ball ctx.hδ_h_S hμ
  have hhS : h ∈ Ioo (-C.S.h_H) C.S.h_H := ⟨by linarith only [hh.1, C.S.hh_H], by linarith only [hh.2, ctx.hh_h_S, C.S.hh_H]⟩
  have hhS2 : h ∈ Icc (-C.S.h_H / 2) (C.S.h_H / 2) := ⟨by linarith only [hh.1, C.S.hh_H], by linarith only [hh.2, ctx.hh_h_S]⟩
  have hH_lip : ‖C.S.H_fwd μ h Y₁ - C.S.H_fwd μ h Y₂‖ ≤ C.S.C_H * ‖Y₁ - Y₂‖ := by
    have hUo : IsOpen (ball μ₀ C.S.δ_H ×ˢ ((univ : Set Three) ×ˢ Ioo (-C.S.h_H) C.S.h_H)) :=
      isOpen_ball.prod (isOpen_univ.prod isOpen_Ioo)
    exact ctx.hK_b_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := C.S.H_fwd μ h) (f' := fderiv ℝ (C.S.H_fwd μ h))
      (fun Y _ => (((C.S.fwd_cd.contDiffAt (hUo.mem_nhds ⟨hμS, trivial, hhS⟩)).comp Y
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt
          (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun Y hY => by
        have hb := (ctx.mem_Kb_iff Y).mp hY
        exact C.S.fwd_b1 μ hμS h hhS2 Y hb.1 hb.2.1 hb.2.2)
      h2 h1
  have hΦ_eq : C.Φ_fwd μ h Y₁ - C.Φ_fwd μ h Y₂ = (Y₁ - Y₂) + h • (C.S.H_fwd μ h Y₁ - C.S.H_fwd μ h Y₂) := by
    rw [C.Φ_fwd_eq, C.Φ_fwd_eq, smul_sub]; abel
  have hΦ_lip : ‖C.Φ_fwd μ h Y₁ - C.Φ_fwd μ h Y₂‖ ≤ (1 + C.S.C_H * h) * ‖Y₁ - Y₂‖ := by
    rw [hΦ_eq]
    calc ‖(Y₁ - Y₂) + h • (C.S.H_fwd μ h Y₁ - C.S.H_fwd μ h Y₂)‖
        ≤ ‖Y₁ - Y₂‖ + ‖h • (C.S.H_fwd μ h Y₁ - C.S.H_fwd μ h Y₂)‖ := norm_add_le _ _
      _ = ‖Y₁ - Y₂‖ + h * ‖C.S.H_fwd μ h Y₁ - C.S.H_fwd μ h Y₂‖ := by rw [norm_smul, Real.norm_of_nonneg hh.1.le]
      _ ≤ ‖Y₁ - Y₂‖ + h * (C.S.C_H * ‖Y₁ - Y₂‖) := add_le_add_right (mul_le_mul_of_nonneg_left hH_lip hh.1.le) _
      _ = (1 + C.S.C_H * h) * ‖Y₁ - Y₂‖ := by ring
  exact ⟨hΦ_lip, hH_lip⟩

private lemma HeightCtx.Φ_inv_lip {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} {R₀ : ℝ} {C : CentralData A I G R₀}
    {δ₂ d₂ ξ₂ K₂ : ℝ} (ctx : HeightCtx A I G T C δ₂ d₂ ξ₂ K₂)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ_h) {h : ℝ} (hh : h ∈ Ioo 0 ctx.h_h)
    {Y₁ Y₂ : Three} (h1 : Y₁ ∈ ctx.K_b) (h2 : Y₂ ∈ ctx.K_b) :
    ‖C.Φ_inv μ h Y₁ - C.Φ_inv μ h Y₂‖ ≤ (1 + C.S.C_H * h) * ‖Y₁ - Y₂‖ ∧
    ‖C.S.H_inv μ h Y₁ - C.S.H_inv μ h Y₂‖ ≤ C.S.C_H * ‖Y₁ - Y₂‖ := by
  have hμS := ball_subset_ball ctx.hδ_h_S hμ
  have hhS : h ∈ Ioo (-C.S.h_H) C.S.h_H := ⟨by linarith only [hh.1, C.S.hh_H], by linarith only [hh.2, ctx.hh_h_S, C.S.hh_H]⟩
  have hhS2 : h ∈ Icc (-C.S.h_H / 2) (C.S.h_H / 2) := ⟨by linarith only [hh.1, C.S.hh_H], by linarith only [hh.2, ctx.hh_h_S]⟩
  have hH_lip : ‖C.S.H_inv μ h Y₁ - C.S.H_inv μ h Y₂‖ ≤ C.S.C_H * ‖Y₁ - Y₂‖ := by
    have hUo : IsOpen (ball μ₀ C.S.δ_H ×ˢ ((univ : Set Three) ×ˢ Ioo (-C.S.h_H) C.S.h_H)) :=
      isOpen_ball.prod (isOpen_univ.prod isOpen_Ioo)
    exact ctx.hK_b_cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := C.S.H_inv μ h) (f' := fderiv ℝ (C.S.H_inv μ h))
      (fun Y _ => (((C.S.inv_cd.contDiffAt (hUo.mem_nhds ⟨hμS, trivial, hhS⟩)).comp Y
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt
          (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun Y hY => by
        have hb := (ctx.mem_Kb_iff Y).mp hY
        exact C.S.inv_b1 μ hμS h hhS2 Y hb.1 hb.2.1 hb.2.2)
      h2 h1
  have hΦ_eq : C.Φ_inv μ h Y₁ - C.Φ_inv μ h Y₂ = (Y₁ - Y₂) - h • (C.S.H_inv μ h Y₁ - C.S.H_inv μ h Y₂) := by
    rw [C.Φ_inv_eq, C.Φ_inv_eq, smul_sub]; abel
  have hΦ_lip : ‖C.Φ_inv μ h Y₁ - C.Φ_inv μ h Y₂‖ ≤ (1 + C.S.C_H * h) * ‖Y₁ - Y₂‖ := by
    rw [hΦ_eq]
    calc ‖(Y₁ - Y₂) - h • (C.S.H_inv μ h Y₁ - C.S.H_inv μ h Y₂)‖
        ≤ ‖Y₁ - Y₂‖ + ‖h • (C.S.H_inv μ h Y₁ - C.S.H_inv μ h Y₂)‖ := norm_sub_le _ _
      _ = ‖Y₁ - Y₂‖ + h * ‖C.S.H_inv μ h Y₁ - C.S.H_inv μ h Y₂‖ := by rw [norm_smul, Real.norm_of_nonneg hh.1.le]
      _ ≤ ‖Y₁ - Y₂‖ + h * (C.S.C_H * ‖Y₁ - Y₂‖) := add_le_add_right (mul_le_mul_of_nonneg_left hH_lip hh.1.le) _
      _ = (1 + C.S.C_H * h) * ‖Y₁ - Y₂‖ := by ring
  exact ⟨hΦ_lip, hH_lip⟩

private lemma HeightCtx.Y_tr_lip {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} {R₀ : ℝ} {C : CentralData A I G R₀}
    {δ₂ d₂ ξ₂ K₂ : ℝ} (ctx : HeightCtx A I G T C δ₂ d₂ ξ₂ K₂)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ_h) {h : ℝ} (hh : h ∈ Ioo 0 ctx.h_h)
    {r₁ r₂ : ℝ} (hr₁ : |r₁| ≤ C.R_big) (hr₂ : |r₂| ≤ C.R_big) :
    ‖Y_tr A μ h r₁ - Y_tr A μ h r₂‖ ≤ ctx.L_Y * |r₁ - r₂| := by
  have hcb := T.coeff_bd μ (ball_subset_ball ctx.hδ_h_tr hμ)
  have hh1 : h ≤ 1 := hh.2.le.trans ctx.hh_h_1
  have h1 : |r₁ - r₂| ≤ ctx.L_Y * |r₁ - r₂| :=
    le_mul_of_one_le_left (abs_nonneg _) (by rw [ctx.hL_Y_eq]; nlinarith only [C.hR_big, T.hM_tr])
  have h2 : |(Y_tr A μ h r₁).2.1 - (Y_tr A μ h r₂).2.1| ≤ ctx.L_Y * |r₁ - r₂| := by
    have heq : (Y_tr A μ h r₁).2.1 - (Y_tr A μ h r₂).2.1 =
        (A.u0 μ + B2_tr A μ * h * (r₁ + r₂)) * (r₁ - r₂) := by
      dsimp only [Y_tr, χ_tr]; field_simp [hh.1.ne']; ring
    rw [heq, abs_mul]
    have hfac : |A.u0 μ + B2_tr A μ * h * (r₁ + r₂)| ≤ ctx.L_Y := by
      have ha := abs_add_le (A.u0 μ) (B2_tr A μ * h * (r₁ + r₂))
      rw [abs_mul, abs_mul, abs_of_pos hh.1] at ha
      have hs : |r₁ + r₂| ≤ 2 * C.R_big := (abs_add_le _ _).trans (by linarith only [hr₁, hr₂])
      have hm1 : |B2_tr A μ| * h ≤ T.M_tr := by
        calc |B2_tr A μ| * h ≤ T.M_tr * 1 := mul_le_mul hcb.2.2.1 hh1 hh.1.le T.hM_tr.le
          _ = T.M_tr := mul_one _
      have hm2 := mul_le_mul hm1 hs (abs_nonneg _) T.hM_tr.le
      rw [ctx.hL_Y_eq]; linarith only [ha, hcb.1, hm2, T.hM_tr, C.hR_big]
    exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  have h3 : |(Y_tr A μ h r₁).2.2 - (Y_tr A μ h r₂).2.2| ≤ ctx.L_Y * |r₁ - r₂| := by
    have heq : (Y_tr A μ h r₁).2.2 - (Y_tr A μ h r₂).2.2 = A1_tr A μ * h * (r₁ - r₂) := by
      dsimp only [Y_tr, ψ_tr]; ring
    rw [heq, abs_mul, abs_mul, abs_of_pos hh.1]
    have hm1 : |A1_tr A μ| * h ≤ ctx.L_Y := by
      have := mul_le_mul hcb.2.1 hh1 hh.1.le T.hM_tr.le
      rw [ctx.hL_Y_eq]; nlinarith only [this, C.hR_big, T.hM_tr]
    exact mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
  exact max_le (by simpa [Real.norm_eq_abs, Y_tr] using h1)
    (max_le (by simpa [Real.norm_eq_abs] using h2) (by simpa [Real.norm_eq_abs] using h3))

private lemma HeightCtx.Y_tr_close_line {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} {R₀ : ℝ} {C : CentralData A I G R₀}
    {δ₂ d₂ ξ₂ K₂ : ℝ} (ctx : HeightCtx A I G T C δ₂ d₂ ξ₂ K₂)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ_h) {h : ℝ} (hh : h ∈ Ioo 0 ctx.h_h)
    {r : ℝ} (hr : |r| ≤ C.R_big) :
    |(Y_tr A μ h r).2.1 - A.u0 μ * r| ≤ T.M_tr * (C.R_big ^ 2 + 1) * h ∧
    |(Y_tr A μ h r).2.2 - A.k_loc μ| ≤ T.M_tr * C.R_big * h := by
  have hcb := T.coeff_bd μ (ball_subset_ball ctx.hδ_h_tr hμ)
  constructor
  · have heq : (Y_tr A μ h r).2.1 - A.u0 μ * r = (B2_tr A μ * r ^ 2 + B0_tr A μ) * h := by
      dsimp only [Y_tr, χ_tr]; field_simp [hh.1.ne']; ring
    rw [heq, abs_mul, abs_of_pos hh.1]
    have ha := abs_add_le (B2_tr A μ * r ^ 2) (B0_tr A μ)
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)] at ha
    have hr2 : r ^ 2 ≤ C.R_big ^ 2 := by
      have : |r| ^ 2 ≤ C.R_big ^ 2 := pow_le_pow_left₀ (abs_nonneg r) hr 2
      rwa [sq_abs] at this
    have hm := mul_le_mul hcb.2.2.1 hr2 (sq_nonneg r) T.hM_tr.le
    exact mul_le_mul_of_nonneg_right (by linarith only [ha, hm, hcb.2.2.2.1]) hh.1.le
  · have heq : (Y_tr A μ h r).2.2 - A.k_loc μ = A1_tr A μ * r * h := by
      dsimp only [Y_tr, ψ_tr]; ring
    rw [heq, abs_mul, abs_mul, abs_of_pos hh.1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hcb.2.1 hr (abs_nonneg r) T.hM_tr.le) hh.1.le

private lemma HeightCtx.fwd_inv_cancel_mem {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} {R₀ : ℝ} {C : CentralData A I G R₀}
    {δ₂ d₂ ξ₂ K₂ : ℝ} (ctx : HeightCtx A I G T C δ₂ d₂ ξ₂ K₂)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ_h) {h : ℝ} (hh : h ∈ Ioo 0 ctx.h_h)
    {Y : Three} (hY : Y ∈ ctx.K_b) (hW : C.Φ_inv μ h Y ∈ ctx.K_b) :
    C.Φ_fwd μ h (C.Φ_inv μ h Y) = Y := by
  have hμS := ball_subset_ball ctx.hδ_h_S hμ
  have hμI := ball_subset_ball (ctx.hδ_h_S.trans C.S.hδ_le) hμ
  have hhS : h ∈ Ioo 0 C.S.h_H := ⟨hh.1, by linarith only [hh.2, ctx.hh_h_S, C.S.hh_H]⟩
  have hεI : h ^ 2 ∈ Ioo (-I.ε_inv) I.ε_inv :=
    ⟨by linarith only [sq_pos_of_pos hh.1, I.hε_inv],
     (pow_lt_pow_left₀ hh.2 hh.1.le (by norm_num)).trans_le
       ((pow_le_pow_left₀ ctx.hh_h.le ctx.hh_h_c 2).trans C.hh_sq)⟩
  have hbY := (ctx.mem_Kb_iff Y).mp hY
  have hbW := (ctx.mem_Kb_iff (C.Φ_inv μ h Y)).mp hW
  have hYh := (C.S.inv_eq μ hμS h hhS Y hbY.1 hbY.2.1 hbY.2.2).1
  have hG : I.Gh μ (h ^ 2) (scaleH h Y) = scaleH h (C.Φ_inv μ h Y) :=
    C.scale_step_inv μ (ball_subset_ball ctx.hδ_h_c hμ) h ⟨hh.1, hh.2.trans_le ctx.hh_h_c⟩ Y hbY.1 hbY.2.1 hbY.2.2
  have hF1 : A.Fh μ (h ^ 2) (scaleH h (C.Φ_inv μ h Y)) = scaleH h Y := by
    rw [← hG]; exact (I.Fh_Gh μ hμI (h ^ 2) hεI (scaleH h Y) hYh).2
  have hF2 : A.Fh μ (h ^ 2) (scaleH h (C.Φ_inv μ h Y)) = scaleH h (C.Φ_fwd μ h (C.Φ_inv μ h Y)) := by
    have := (C.S.fwd_eq μ hμS h hhS (C.Φ_inv μ h Y) hbW.1 hbW.2.1 hbW.2.2).2.2
    rw [← C.Φ_fwd_eq] at this; exact this
  have hsc : scaleH h (C.Φ_fwd μ h (C.Φ_inv μ h Y)) = scaleH h Y := hF2.symm.trans hF1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact mul_left_cancel₀ hh.1.ne' (by simpa [scaleH] using congrArg Prod.fst hsc)
  · exact mul_left_cancel₀ hh.1.ne' (by simpa [scaleH] using congrArg (fun t : Three => t.2.1) hsc)
  · simpa [scaleH] using congrArg (fun t : Three => t.2.2) hsc

private lemma HeightCtx.defect_fwd {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} {R₀ : ℝ} {C : CentralData A I G R₀}
    {δ₂ d₂ ξ₂ K₂ : ℝ} (ctx : HeightCtx A I G T C δ₂ d₂ ξ₂ K₂)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ_h) {h : ℝ} (hh : h ∈ Ioo 0 ctx.h_h)
    {r : ℝ} (hZr : Y_tr A μ h r ∈ ctx.K_b) :
    let U := C.Φ_fwd μ h (Y_tr A μ h r)
    ‖U - Y_tr A μ h U.1‖ ≤ ctx.C_3 * h ^ 3 := by
  intro U
  have hb := (ctx.mem_Kb_iff _).mp hZr
  have hμS := ball_subset_ball ctx.hδ_h_S hμ
  have hhS : h ∈ Ioo 0 C.S.h_H := ⟨hh.1, by linarith only [hh.2, ctx.hh_h_S, C.S.hh_H]⟩
  have hfeq := (C.S.fwd_eq μ hμS h hhS (Y_tr A μ h r) hb.1 hb.2.1 hb.2.2).2.2
  rw [← C.Φ_fwd_eq] at hfeq
  have hε_tr : h ^ 2 ∈ Ioo (0 : ℝ) (T.d_tr ^ 2) :=
    ⟨sq_pos_of_pos hh.1, pow_lt_pow_left₀ (by linarith only [hh.2, ctx.hsmall_dt, T.hd_tr]) hh.1.le (by norm_num)⟩
  have hx_tr : h * r ∈ Icc (-T.d_tr) T.d_tr := by
    have ha : |h * r| ≤ T.d_tr := by
      rw [abs_mul, abs_of_pos hh.1]
      calc h * |r| ≤ h * C.R_big := mul_le_mul_of_nonneg_left hb.1 hh.1.le
        _ ≤ ctx.h_h * C.R_big := mul_le_mul_of_nonneg_right hh.2.le C.hR_big.le
        _ ≤ T.d_tr / 2 := ctx.hsmall_d.trans (min_le_left _ _)
        _ ≤ T.d_tr := by linarith only [T.hd_tr]
    exact abs_le.mp ha
  have hdef := T.fwd_def μ (ball_subset_ball ctx.hδ_h_tr hμ) (h ^ 2) hε_tr (h * r) hx_tr
  dsimp only at hdef
  rw [← scaleH_Y_tr A μ hh.1.ne' r, hfeq] at hdef
  have hh1 : h ≤ 1 := hh.2.le.trans ctx.hh_h_1
  have hr_bd : |r| ≤ C.R_big := hb.1
  have h1 : |U.1 - (Y_tr A μ h U.1).1| ≤ ctx.C_3 * h ^ 3 := by
    change |U.1 - U.1| ≤ _; rw [sub_self, abs_zero]
    exact mul_nonneg ctx.hC_3.le (pow_nonneg hh.1.le 3)
  have h2 : |U.2.1 - (Y_tr A μ h U.1).2.1| ≤ ctx.C_3 * h ^ 3 := by
    have heq : U.2.1 - (Y_tr A μ h U.1).2.1 = (h * U.2.1 - χ_tr A μ (h * U.1) (h ^ 2)) / h := by
      dsimp only [Y_tr]; field_simp [hh.1.ne']
    rw [heq, abs_div, abs_of_pos hh.1]
    have hnum : |h * U.2.1 - χ_tr A μ (h * U.1) (h ^ 2)| ≤ T.C_tr * h ^ 2 * ((h * r) ^ 2 + h ^ 2) := hdef.1
    have hdiv : |h * U.2.1 - χ_tr A μ (h * U.1) (h ^ 2)| / h ≤ T.C_tr * (r ^ 2 + 1) * h ^ 3 := by
      rw [div_le_iff₀ hh.1]
      calc |h * U.2.1 - χ_tr A μ (h * U.1) (h ^ 2)|
          ≤ T.C_tr * h ^ 2 * ((h * r) ^ 2 + h ^ 2) := hnum
        _ = T.C_tr * (r ^ 2 + 1) * h ^ 3 * h := by ring
    have hr2 : r ^ 2 ≤ C.R_big ^ 2 := by
      have : |r| ^ 2 ≤ C.R_big ^ 2 := pow_le_pow_left₀ (abs_nonneg r) hr_bd 2; rwa [sq_abs] at this
    have hc : T.C_tr * (r ^ 2 + 1) ≤ ctx.C_3 := by
      rw [ctx.hC_3_eq]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hr2, C.hR_big]) T.hC_tr.le
    exact hdiv.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hh.1.le 3))
  have h3 : |U.2.2 - (Y_tr A μ h U.1).2.2| ≤ ctx.C_3 * h ^ 3 := by
    have hnum : |U.2.2 - ψ_tr A μ (h * U.1)| ≤ T.C_tr * (|h * r| ^ 3 + |h * r| * h ^ 2 + (h ^ 2) ^ 2) := hdef.2
    rw [abs_mul, abs_of_pos hh.1] at hnum
    have hr3 : |r| ^ 3 ≤ C.R_big ^ 3 := pow_le_pow_left₀ (abs_nonneg r) hr_bd 3
    have hpow : (h * |r|) ^ 3 + h * |r| * h ^ 2 + (h ^ 2) ^ 2 ≤ (C.R_big ^ 3 + C.R_big + 1) * h ^ 3 := by
      have h4 : (h ^ 2) ^ 2 ≤ h ^ 3 := by
        calc (h ^ 2) ^ 2 = h ^ 3 * h := by ring
          _ ≤ h ^ 3 * 1 := mul_le_mul_of_nonneg_left hh1 (pow_nonneg hh.1.le 3)
          _ = h ^ 3 := mul_one _
      have he : (h * |r|) ^ 3 + h * |r| * h ^ 2 = (|r| ^ 3 + |r|) * h ^ 3 := by ring
      have hle := mul_le_mul_of_nonneg_right (add_le_add hr3 hr_bd) (pow_nonneg hh.1.le 3)
      linarith only [he, hle, h4]
    have hc : T.C_tr * (C.R_big ^ 3 + C.R_big + 1) ≤ ctx.C_3 := by
      rw [ctx.hC_3_eq]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg C.R_big]) T.hC_tr.le
    calc |U.2.2 - (Y_tr A μ h U.1).2.2|
        ≤ T.C_tr * ((C.R_big ^ 3 + C.R_big + 1) * h ^ 3) := hnum.trans (mul_le_mul_of_nonneg_left hpow T.hC_tr.le)
      _ = T.C_tr * (C.R_big ^ 3 + C.R_big + 1) * h ^ 3 := by ring
      _ ≤ ctx.C_3 * h ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hh.1.le 3)
  exact max_le (by simpa [Real.norm_eq_abs] using h1)
    (max_le (by simpa [Real.norm_eq_abs] using h2) (by simpa [Real.norm_eq_abs] using h3))

private lemma HeightCtx.defect_inv {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} {R₀ : ℝ} {C : CentralData A I G R₀}
    {δ₂ d₂ ξ₂ K₂ : ℝ} (ctx : HeightCtx A I G T C δ₂ d₂ ξ₂ K₂)
    {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ_h) {h : ℝ} (hh : h ∈ Ioo 0 ctx.h_h)
    {r : ℝ} (hZr : Y_tr A μ h r ∈ ctx.K_b)
    (hW : C.Φ_inv μ h (Y_tr A μ h r) ∈ ctx.K_b)
    (hZtr : Y_tr A μ h (C.Φ_inv μ h (Y_tr A μ h r)).1 ∈ ctx.K_b)
    (hU : C.Φ_fwd μ h (Y_tr A μ h (C.Φ_inv μ h (Y_tr A μ h r)).1) ∈ ctx.K_b) :
    let W := C.Φ_inv μ h (Y_tr A μ h r)
    ‖W - Y_tr A μ h W.1‖ ≤ 4 * ctx.C_3 * h ^ 3 := by
  intro W
  let Z_r := Y_tr A μ h r
  let Z_tr := Y_tr A μ h W.1
  let U := C.Φ_fwd μ h Z_tr
  have hμS := ball_subset_ball ctx.hδ_h_S hμ
  have hμI := ball_subset_ball (ctx.hδ_h_S.trans C.S.hδ_le) hμ
  have hhS : h ∈ Ioo 0 C.S.h_H := ⟨hh.1, by linarith only [hh.2, ctx.hh_h_S, C.S.hh_H]⟩
  have hεI : h ^ 2 ∈ Ioo (-I.ε_inv) I.ε_inv :=
    ⟨by linarith only [sq_pos_of_pos hh.1, I.hε_inv],
     (pow_lt_pow_left₀ hh.2 hh.1.le (by norm_num)).trans_le
       ((pow_le_pow_left₀ ctx.hh_h.le ctx.hh_h_c 2).trans C.hh_sq)⟩
  have hbZ := (ctx.mem_Kb_iff Z_r).mp hZr
  have hbW := (ctx.mem_Kb_iff W).mp hW
  have hbZt := (ctx.mem_Kb_iff Z_tr).mp hZtr
  have hbU := (ctx.mem_Kb_iff U).mp hU
  -- `C.Φ_fwd μ h W = Z_r` directly via `fwd_inv_cancel_mem`.
  have hFW : C.Φ_fwd μ h W = Z_r := ctx.fwd_inv_cancel_mem hμ hh hZr hW
  -- `C.Φ_inv μ h U = Z_tr` via `I.Gh_Fh`.
  have hZt_h := (C.S.fwd_eq μ hμS h hhS Z_tr hbZt.1 hbZt.2.1 hbZt.2.2).1
  have hF_Zt : A.Fh μ (h ^ 2) (scaleH h Z_tr) = scaleH h U := by
    have h1 := (C.S.fwd_eq μ hμS h hhS Z_tr hbZt.1 hbZt.2.1 hbZt.2.2).2.2
    rw [← C.Φ_fwd_eq] at h1; exact h1
  have hinv_U : C.Φ_inv μ h U = Z_tr := by
    have h1 := C.scale_step_inv μ (ball_subset_ball ctx.hδ_h_c hμ) h ⟨hh.1, hh.2.trans_le ctx.hh_h_c⟩
      U hbU.1 hbU.2.1 hbU.2.2
    rw [← hF_Zt] at h1
    have h2 := I.Gh_Fh μ hμI (h ^ 2) hεI (scaleH h Z_tr) hZt_h (by
      rw [hF_Zt]; exact (C.S.fwd_eq μ hμS h hhS U hbU.1 hbU.2.1 hbU.2.2).1)
    rw [h2] at h1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact mul_left_cancel₀ hh.1.ne' (by simpa [scaleH] using congrArg Prod.fst h1.symm)
    · exact mul_left_cancel₀ hh.1.ne' (by simpa [scaleH] using congrArg (fun t : Three => t.2.1) h1.symm)
    · simpa [scaleH] using congrArg (fun t : Three => t.2.2) h1.symm
  -- `|U.1 - r| ≤ C.S.C_H * h * ‖W - Z_tr‖` directly from `C.Φ_fwd_eq` and `ctx.Φ_fwd_lip`!
  have hU1_r : |U.1 - r| ≤ C.S.C_H * h * ‖W - Z_tr‖ := by
    have hsub : U.1 - r = h * (C.S.H_fwd μ h Z_tr - C.S.H_fwd μ h W).1 := by
      have hr_eq : r = (C.Φ_fwd μ h W).1 := by rw [hFW]; rfl
      rw [hr_eq]; dsimp only [U]
      rw [C.Φ_fwd_eq, C.Φ_fwd_eq]
      change (Z_tr.1 + h * (C.S.H_fwd μ h Z_tr).1) - (W.1 + h * (C.S.H_fwd μ h W).1) =
        h * ((C.S.H_fwd μ h Z_tr).1 - (C.S.H_fwd μ h W).1)
      have h1 : Z_tr.1 = W.1 := rfl
      rw [h1]; ring
    rw [hsub, abs_mul, abs_of_pos hh.1]
    have hf1 : |(C.S.H_fwd μ h Z_tr - C.S.H_fwd μ h W).1| ≤ ‖C.S.H_fwd μ h Z_tr - C.S.H_fwd μ h W‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (C.S.H_fwd μ h Z_tr - C.S.H_fwd μ h W)
    have hlip := (ctx.Φ_fwd_lip hμ hh hZtr hW).2
    rw [norm_sub_rev Z_tr W] at hlip
    calc h * |(C.S.H_fwd μ h Z_tr - C.S.H_fwd μ h W).1|
        ≤ h * (C.S.C_H * ‖W - Z_tr‖) := mul_le_mul_of_nonneg_left (hf1.trans hlip) hh.1.le
      _ = C.S.C_H * h * ‖W - Z_tr‖ := by ring
  have hdef_U := ctx.defect_fwd hμ hh hZtr
  have hZr_U : ‖Z_r - U‖ ≤ ctx.L_Y * C.S.C_H * h * ‖W - Z_tr‖ + ctx.C_3 * h ^ 3 := by
    calc ‖Z_r - U‖
        ≤ ‖Z_r - Y_tr A μ h U.1‖ + ‖Y_tr A μ h U.1 - U‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ctx.L_Y * |U.1 - r| + ctx.C_3 * h ^ 3 := by
          refine add_le_add ?_ (by rwa [norm_sub_rev])
          have hyl := ctx.Y_tr_lip hμ hh hbZ.1 hbU.1
          change ‖Y_tr A μ h r - Y_tr A μ h U.1‖ ≤ ctx.L_Y * |r - U.1| at hyl
          rwa [abs_sub_comm r U.1] at hyl
      _ ≤ ctx.L_Y * (C.S.C_H * h * ‖W - Z_tr‖) + ctx.C_3 * h ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_left hU1_r ctx.hL_Y.le) le_rfl
      _ = ctx.L_Y * C.S.C_H * h * ‖W - Z_tr‖ + ctx.C_3 * h ^ 3 := by ring
  have hW_Zt : ‖W - Z_tr‖ ≤ (1 + C.S.C_H * h) * ‖Z_r - U‖ := by
    rw [← hinv_U]
    exact (ctx.Φ_inv_lip hμ hh hZr hU).1
  have hCH1 : 1 + C.S.C_H * h ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hh.2.le C.S.hC_H.le
    linarith only [this, ctx.hsmall_CH]
  have hcomb : ‖W - Z_tr‖ ≤ 2 * ctx.L_Y * C.S.C_H * h * ‖W - Z_tr‖ + 2 * ctx.C_3 * h ^ 3 := by
    have h1 := hW_Zt.trans (mul_le_mul_of_nonneg_right hCH1 (norm_nonneg _))
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hZr_U (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [h2]
  have hhalf : 2 * ctx.L_Y * C.S.C_H * h ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hh.2.le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ctx.hL_Y.le) C.S.hC_H.le)
    linarith only [this, ctx.hsmall_Lp]
  have hhm := mul_le_mul_of_nonneg_right hhalf (norm_nonneg (W - Z_tr))
  linarith only [hcomb, hhm]

private lemma HeightCtx.m_lip_u {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {T : TrialData A I} {R₀ : ℝ} {C : CentralData A I G R₀}
    {δ₂ d₂ ξ₂ K₂ : ℝ} (ctx : HeightCtx A I G T C δ₂ d₂ ξ₂ K₂)
    (pos : Bool) {μ : Λ} (hμ : μ ∈ ball μ₀ ctx.δ_h) {d_v ξ : ℝ}
    (hd : 0 < d_v) (hξ : 0 < ξ) (u₁ u₂ : ℝ) :
    |(if pos then m_R A G μ d_v ξ u₁ else m_L A G μ d_v ξ u₁) -
     (if pos then m_R A G μ d_v ξ u₂ else m_L A G μ d_v ξ u₂)| ≤ ctx.L_m * |u₁ - u₂| := by
  have he := ctx.he_bd μ hμ
  have hμg : μ ∈ ball μ₀ G.δ_g := ball_subset_ball (ctx.hδ_h_c.trans C.hδ_g) hμ
  have hm0 : |A.m0 μ u₁ - A.m0 μ u₂| ≤ ctx.M_e * |u₁ - u₂| := by
    rw [show A.m0 μ u₁ - A.m0 μ u₂ = -e (A.a μ) * (u₁ - u₂) by dsimp [AdaptedLocalData.m0]; ring,
        abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
  rw [ctx.hL_m_eq]
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte, m_L]
    have hE : 0 < ξ / G.ξ_L := div_pos hξ G.hξ_L
    have hϑ : |G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₁) - G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₂)| ≤ 8 * G.γ * |u₁ - u₂| := by
      have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u : ℝ => G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u))
        (f' := fun u : ℝ => fderiv ℝ (G.ϑ_L μ) (Real.log d_v, ξ / G.ξ_L, u) (0, 0, 1))
        (fun u _ => ((((G.L_cd μ hμg).contDiffAt ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds
          (show (Real.log d_v, ξ / G.ξ_L, u) ∈ univ ×ˢ (Ioi (0 : ℝ) ×ˢ univ) from ⟨trivial, hE, trivial⟩))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_const u (Real.log d_v)).prodMk ((hasDerivAt_const u (ξ / G.ξ_L)).prodMk (hasDerivAt_id' u)))).hasDerivWithinAt)
        (fun u _ => by
          have hb := G.L_b1 μ hμg (Real.log d_v, ξ / G.ξ_L, u) hE
          have hn : ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          exact ((fderiv ℝ (G.ϑ_L μ) _).le_opNorm _).trans (by rw [hn, mul_one]; exact hb))
        (mem_univ u₂) (mem_univ u₁)
      simpa [Real.norm_eq_abs] using hm
    have ht := abs_add_le (A.m0 μ u₁ - A.m0 μ u₂)
      (G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₁) - G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₂))
    rw [show A.m0 μ u₁ - A.m0 μ u₂ + (G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₁) - G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₂)) =
        A.m0 μ u₁ + G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₁) - (A.m0 μ u₂ + G.ϑ_L μ (Real.log d_v, ξ / G.ξ_L, u₂)) by ring] at ht
    linarith only [ht, hm0, hϑ]
  · simp only [↓reduceIte, m_R]
    have hE : 0 < ξ / G.ξ_R := div_pos hξ G.hξ_R
    have hϑ : |G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₁) - G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₂)| ≤ 8 * G.γ * |u₁ - u₂| := by
      have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u : ℝ => G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u))
        (f' := fun u : ℝ => fderiv ℝ (G.ϑ_R μ) (Real.log d_v, ξ / G.ξ_R, u) (0, 0, 1))
        (fun u _ => ((((G.R_cd μ hμg).contDiffAt ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds
          (show (Real.log d_v, ξ / G.ξ_R, u) ∈ univ ×ˢ (Ioi (0 : ℝ) ×ˢ univ) from ⟨trivial, hE, trivial⟩))).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_const u (Real.log d_v)).prodMk ((hasDerivAt_const u (ξ / G.ξ_R)).prodMk (hasDerivAt_id' u)))).hasDerivWithinAt)
        (fun u _ => by
          have hb := G.R_b1 μ hμg (Real.log d_v, ξ / G.ξ_R, u) hE
          have hn : ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          exact ((fderiv ℝ (G.ϑ_R μ) _).le_opNorm _).trans (by rw [hn, mul_one]; exact hb))
        (mem_univ u₂) (mem_univ u₁)
      simpa [Real.norm_eq_abs] using hm
    have ht := abs_add_le (A.m0 μ u₁ - A.m0 μ u₂)
      (G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₁) - G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₂))
    rw [show A.m0 μ u₁ - A.m0 μ u₂ + (G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₁) - G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₂)) =
        A.m0 μ u₁ + G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₁) - (A.m0 μ u₂ + G.ϑ_R μ (Real.log d_v, ξ / G.ξ_R, u₂)) by ring] at ht
    linarith only [ht, hm0, hϑ]

private lemma exists_heightCtx (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (T : TrialData A I) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (C : CentralData A I G R₀) {δ₂ d₂ ξ₂ K₂ : ℝ}
    (hδ₂ : 0 < δ₂) (hd₂ : 0 < d₂) (hξ₂ : 0 < ξ₂) (hK₂ : 0 < K₂)
    (hsup : ∀ μ ∈ ball μ₀ δ₂, ∀ d_v ∈ Ioc (0 : ℝ) d₂, ∀ ξ ∈ Ioc (0 : ℝ) ξ₂,
      E_L A G μ d_v ξ ≤ K₂ * d_v ^ 2 ∧ E_R A G μ d_v ξ ≤ K₂ * d_v ^ 2)
    (hT_cut : 1 / Real.sqrt ξ₂ + 1 ≤ C.T_cut) :
    Nonempty (HeightCtx A I G T C δ₂ d₂ ξ₂ K₂) := by
  have hk₀ := A.k_pos μ₀ (mem_ball_self A.hδ_a)
  have hδ0 : 0 < min (min C.δ_c T.δ_tr) (min δ₂ C.S.δ_H) :=
    lt_min (lt_min C.hδ_c T.hδ_tr) (lt_min hδ₂ C.S.hδ_H)
  let δ_raw := min (min C.δ_c T.δ_tr) (min δ₂ C.S.δ_H) / 2
  have hδ_raw : 0 < δ_raw := half_pos hδ0
  have hu0_c : ContinuousAt A.u0 μ₀ :=
    (A.v_cont.div A.k_cont (fun μ hμ => (A.k_pos μ hμ).ne')).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self A.hδ_a))
  obtain ⟨δ_u, hδ_u, hδ_u_bd⟩ := Metric.continuousAt_iff.mp hu0_c (C.r_b / (8 * C.R_big))
    (div_pos C.hr_b (by have := C.hR_big; positivity))
  let δ_h := min δ_raw (δ_u / 2)
  have hδ_h : 0 < δ_h := lt_min hδ_raw (half_pos hδ_u)
  have hδ_h_c : δ_h ≤ C.δ_c := (min_le_left _ _).trans (by
    dsimp only [δ_raw]
    have := ((min_le_left _ _).trans (min_le_left _ _) : min (min C.δ_c T.δ_tr) (min δ₂ C.S.δ_H) ≤ C.δ_c)
    linarith only [this, hδ0])
  have hδ_h_tr : δ_h ≤ T.δ_tr := (min_le_left _ _).trans (by
    dsimp only [δ_raw]
    have := ((min_le_left _ _).trans (min_le_right _ _) : min (min C.δ_c T.δ_tr) (min δ₂ C.S.δ_H) ≤ T.δ_tr)
    linarith only [this, hδ0])
  have hδ_h_2 : δ_h ≤ δ₂ := (min_le_left _ _).trans (by
    dsimp only [δ_raw]
    have := ((min_le_right _ _).trans (min_le_left _ _) : min (min C.δ_c T.δ_tr) (min δ₂ C.S.δ_H) ≤ δ₂)
    linarith only [this, hδ0])
  have hδ_h_S : δ_h ≤ C.S.δ_H := (min_le_left _ _).trans (by
    dsimp only [δ_raw]
    have := ((min_le_right _ _).trans (min_le_right _ _) : min (min C.δ_c T.δ_tr) (min δ₂ C.S.δ_H) ≤ C.S.δ_H)
    linarith only [this, hδ0])
  have hδ_lt_a : δ_h < A.δ_a :=
    ((min_le_left _ _).trans_lt (by
      dsimp only [δ_raw]
      have := ((min_le_right _ _).trans (min_le_right _ _) : min (min C.δ_c T.δ_tr) (min δ₂ C.S.δ_H) ≤ C.S.δ_H)
      linarith only [this, hδ0])).trans_le (C.S.hδ_le.trans I.hδ_le)
  obtain ⟨M_e_raw, hMe_bd⟩ := (isCompact_closedBall μ₀ δ_h).exists_bound_of_continuousOn
    (A.e_cont.mono (closedBall_subset_ball hδ_lt_a))
  let M_e := max M_e_raw 1
  have hM_e : 0 < M_e := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c_u := C.r_b / (8 * C.R_big)
  have hc_u : 0 < c_u := div_pos C.hr_b (by have := C.hR_big; positivity)
  let s_box := min (min (1 / 4) (C.r_b / 4)) (min (C.R_big / 4) (c_u / 4))
  have hs_box : 0 < s_box := lt_min (lt_min (by norm_num) (by linarith only [C.hr_b]))
    (lt_min (by linarith only [C.hR_big]) (by linarith only [hc_u]))
  let L_m := M_e + 8 * G.γ
  have hL_m : 0 < L_m := by linarith only [hM_e, G.hγ]
  let L_Y := T.M_tr * (2 * C.R_big + 2) + 1
  have hL_Y : 0 < L_Y := by have := T.hM_tr; have := C.hR_big; positivity
  let T_hi := (C.T_match + 2) / A.k_loc μ₀
  have hT_match_pos : 0 < C.T_match := by linarith only [C.hT_cut, C.hT_cut_pos, hR₀]
  have hT_hi : 0 < T_hi := div_pos (by linarith only [hT_match_pos]) hk₀
  let C_3 := T.C_tr * (C.R_big ^ 3 + C.R_big ^ 2 + C.R_big + 2)
  have hC_3 : 0 < C_3 := mul_pos T.hC_tr (by have := C.hR_big; positivity)
  let C_orb := Real.exp ((1 + L_Y) * C.S.C_H * T_hi) * C_3 * T_hi
  have hC_orb : 0 < C_orb := mul_pos (mul_pos (Real.exp_pos _) hC_3) hT_hi
  let C_star := Real.exp (C.S.C_H * T_hi) * (T.M_tr + C.C_lin)
  have hC_star : 0 < C_star := mul_pos (Real.exp_pos _) (add_pos T.hM_tr C.hC_lin)
  let C_F := 4 * C_orb * (1 + L_m) + K₂ * C.R_big ^ 2
  have hC_F : 0 < C_F := add_pos (mul_pos (by linarith only [hC_orb]) (by linarith only [hL_m]))
    (mul_pos hK₂ (sq_pos_of_pos C.hR_big))
  let C_h0 := 2 * C.C_inv * C_F
  have hC_h0 : 0 < C_h0 := mul_pos (by linarith only [C.hC_inv]) hC_F
  let D_s5 := (1 + T.M_tr) * (C_star + C.C_end + 8 * C_orb + 1) +
    T.M_tr * (C.R_big ^ 2 + C.R_big + 1) + 1
  have hD_s5 : 0 < D_s5 := by
    have := T.hM_tr; have := C.hC_end; have := C.hR_big; positivity
  let h_h := min (min (min C.h_c (C.S.h_H / 2)) 1)
    (min (min (C.r_b / T.M_tr) (min (T.d_tr / 2) d₂ / C.R_big))
      (min (min (1 / (C.S.C_H + 1)) (1 / (4 * L_Y * C.S.C_H + 1)))
        (min (s_box / (4 * ((1 + T.M_tr) * (C_star + C.C_end) + 1))) (s_box / (16 * D_s5)))))
  have hh_h : 0 < h_h := by
    have := C.hh_c; have := C.S.hh_H; have := C.hr_b; have := T.hM_tr; have := T.hd_tr
    have := C.hR_big; have := C.S.hC_H; have := C.hC_end
    refine lt_min (lt_min (lt_min C.hh_c (half_pos C.S.hh_H)) one_pos)
      (lt_min (lt_min (div_pos C.hr_b T.hM_tr) (div_pos (lt_min (half_pos T.hd_tr) hd₂) C.hR_big))
        (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))))
  have hh_h_c : h_h ≤ C.h_c := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hh_h_S : h_h ≤ C.S.h_H / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hh_h_1 : h_h ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hsmall_rb : T.M_tr * h_h ≤ C.r_b := by
    have h1 : h_h ≤ C.r_b / T.M_tr := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ T.hM_tr).mp h1; linarith only [h2]
  have hsmall_d : h_h * C.R_big ≤ min (T.d_tr / 2) d₂ := by
    have h1 : h_h ≤ min (T.d_tr / 2) d₂ / C.R_big := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    exact (le_div_iff₀ C.hR_big).mp h1
  have hsmall_dt : h_h ≤ T.d_tr / 2 := by
    have hR1 : 1 ≤ C.R_big := by
      have h0 := (C.iter_R_box μ₀ (mem_ball_self C.hδ_c) (C.h_c / 2) ⟨half_pos C.hh_c, half_lt_self C.hh_c⟩
        1 ⟨by linarith only [hR₀], by linarith only [hR₀]⟩ (A.u0 μ₀ * 1, A.k_loc μ₀)
        (mem_closedBall_self C.hr_b.le) 0 (Nat.zero_le _)).1
      simpa using h0
    have h3 : h_h * C.R_big ≤ T.d_tr / 2 := hsmall_d.trans (min_le_left _ _)
    nlinarith only [h3, hR1, hh_h]
  have hsmall_CH : C.S.C_H * h_h ≤ 1 := by
    have h1 : h_h ≤ 1 / (C.S.C_H + 1) := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by linarith only [C.S.hC_H] : 0 < C.S.C_H + 1)).mp h1
    linarith only [h2, hh_h]
  have hsmall_Lp : 2 * L_Y * C.S.C_H * h_h ≤ 1 / 2 := by
    have h1 : h_h ≤ 1 / (4 * L_Y * C.S.C_H + 1) := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by have := C.S.hC_H; positivity : 0 < 4 * L_Y * C.S.C_H + 1)).mp h1
    linarith only [h2, hh_h]
  have hsmall_s1 : (1 + T.M_tr) * (C_star + C.C_end) * h_h ≤ s_box / 4 := by
    have h1 : h_h ≤ s_box / (4 * ((1 + T.M_tr) * (C_star + C.C_end) + 1)) :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by have := T.hM_tr; have := C.hC_end; positivity :
        0 < 4 * ((1 + T.M_tr) * (C_star + C.C_end) + 1))).mp h1
    linarith only [h2, hh_h]
  have hsmall_s5 : (1 + T.M_tr) * (C_star + C.C_end + 8 * C_orb + 1) * h_h +
      T.M_tr * (C.R_big ^ 2 + C.R_big + 1) * h_h ≤ s_box / 16 := by
    have h1 : h_h ≤ s_box / (16 * D_s5) :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 16 * D_s5)).mp h1
    have h3 : (1 + T.M_tr) * (C_star + C.C_end + 8 * C_orb + 1) * h_h +
        T.M_tr * (C.R_big ^ 2 + C.R_big + 1) * h_h ≤ D_s5 * h_h := by
      have : (1 + T.M_tr) * (C_star + C.C_end + 8 * C_orb + 1) +
          T.M_tr * (C.R_big ^ 2 + C.R_big + 1) ≤ D_s5 := by dsimp [D_s5]; linarith
      calc _ = ((1 + T.M_tr) * (C_star + C.C_end + 8 * C_orb + 1) +
              T.M_tr * (C.R_big ^ 2 + C.R_big + 1)) * h_h := by ring
        _ ≤ D_s5 * h_h := mul_le_mul_of_nonneg_right this hh_h.le
    linarith only [h2, h3]
  have hmargin : ∀ μ ∈ ball μ₀ δ_h, ∀ h ∈ Ioo 0 h_h, ∀ n ≤ C.N_step μ h,
      let k := A.k_loc μ; let u₀ := A.u0 μ; let t := (n : ℝ) * h
      |k * t| ≤ C.R_big - s_box ∧ |u₀ * (k * t)| ≤ C.R_big - s_box ∧ |k - A.k_loc μ₀| ≤ C.r_M - s_box := by
    intro μ hμ h hh n hn k u₀ t
    have hμc := ball_subset_ball hδ_h_c hμ
    have hhc : h ∈ Ioo 0 C.h_c := ⟨hh.1, hh.2.trans_le hh_h_c⟩
    have hcb := T.coeff_bd μ (ball_subset_ball hδ_h_tr hμ)
    have hk_pos : 0 < k := by linarith only [hcb.2.2.2.2.1, hk₀]
    have ht_nn : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) hh.1.le
    have hM_m : |k - A.k_loc μ₀| ≤ C.r_M - s_box := by
      have hp := (C.iter_R_box μ hμc h hhc 0 ⟨by linarith only [hR₀], by linarith only [hR₀]⟩
        (A.u0 μ * 0, k + C.r_b) (by
          rw [mem_closedBall, Prod.dist_eq]
          exact max_le (by rw [dist_self]; exact C.hr_b.le)
            (by rw [Real.dist_eq]; dsimp only [k]; rw [show A.k_loc μ + C.r_b - A.k_loc μ = C.r_b by ring, abs_of_pos C.hr_b])) 0 (Nat.zero_le _)).2.2.1
      have hm := (C.iter_R_box μ hμc h hhc 0 ⟨by linarith only [hR₀], by linarith only [hR₀]⟩
        (A.u0 μ * 0, k - C.r_b) (by
          rw [mem_closedBall, Prod.dist_eq]
          exact max_le (by rw [dist_self]; exact C.hr_b.le)
            (by rw [Real.dist_eq]; dsimp only [k]; rw [show A.k_loc μ - C.r_b - A.k_loc μ = -C.r_b by ring, abs_neg, abs_of_pos C.hr_b])) 0 (Nat.zero_le _)).2.2.1
      have h1 : |k - A.k_loc μ₀| ≤ C.r_M - C.r_b := by
        change |k + C.r_b - A.k_loc μ₀| ≤ C.r_M at hp
        change |k - C.r_b - A.k_loc μ₀| ≤ C.r_M at hm
        rw [abs_le] at hp hm ⊢; exact ⟨by linarith only [hm.1], by linarith only [hp.2]⟩
      have hs : s_box ≤ C.r_b / 4 := (min_le_left _ _).trans (min_le_right _ _)
      linarith only [h1, hs, C.hr_b]
    have hCe_bd : C.C_end * h ≤ s_box / 4 := by
      have hle : C.C_end ≤ (1 + T.M_tr) * (C_star + C.C_end) := by
        have := mul_nonneg T.hM_tr.le (add_pos hC_star C.hC_end).le
        linarith only [hC_star, this]
      calc C.C_end * h ≤ (1 + T.M_tr) * (C_star + C.C_end) * h_h :=
            mul_le_mul hle hh.2.le hh.1.le (by have := T.hM_tr; have := C.hC_end; positivity)
        _ ≤ s_box / 4 := hsmall_s1
    have hx_m : |k * t| ≤ C.R_big - s_box := by
      have hbox := (C.iter_R_box μ hμc h hhc 1 ⟨by linarith only [hR₀], by linarith only [hR₀]⟩
        (C.Z_star μ h 1, C.M_star μ h 1) (C.ZM_mem μ hμc h hhc 1 ⟨by linarith only [hR₀], by linarith only [hR₀]⟩) n hn).1
      have hst := (C.star_iter_R_bd μ hμc h hhc 1 ⟨by linarith only [hR₀], by linarith only [hR₀]⟩ n hn).1
      have h1 : 1 + k * t ≤ C.R_big + C.C_end * h := by
        linarith only [(abs_le.mp hbox).2, (abs_le.mp hst).1, show (n : ℝ) * h = t from rfl]
      have hs : s_box ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
      rw [abs_of_nonneg (mul_nonneg hk_pos.le ht_nn)]
      linarith only [h1, hCe_bd, hs]
    have hz_m : |u₀ * (k * t)| ≤ C.R_big - s_box := by
      by_cases hu : |A.u0 μ₀| ≤ C.r_b / (4 * C.R_big)
      · have hdist : |u₀ - A.u0 μ₀| < C.r_b / (8 * C.R_big) := by
          have := hδ_u_bd ((mem_ball.mp hμ).trans_le ((min_le_right _ _).trans (by linarith only [hδ_u])))
          simpa [Real.dist_eq] using this
        have hu_bd : |u₀| ≤ C.r_b / (2 * C.R_big) := by
          have ht := abs_add_le (u₀ - A.u0 μ₀) (A.u0 μ₀); rw [sub_add_cancel] at ht
          have : C.r_b / (8 * C.R_big) + C.r_b / (4 * C.R_big) ≤ C.r_b / (2 * C.R_big) := by
            have := C.hr_b; have := C.hR_big; field_simp; linarith
          linarith only [ht, hdist, hu, this]
        have hrb_le : C.r_b ≤ C.R_big := by
          have h0 := (C.iter_R_box μ hμc h hhc 0 ⟨by linarith only [hR₀], by linarith only [hR₀]⟩
            (C.r_b, k) (by
              rw [mem_closedBall, Prod.dist_eq, mul_zero]
              exact max_le (by simp [Real.dist_eq, abs_of_pos C.hr_b])
                (by change dist k (A.k_loc μ) ≤ C.r_b; dsimp only [k]; rw [dist_self]; exact C.hr_b.le)) 0 (Nat.zero_le _)).2.1
          simpa [abs_of_pos C.hr_b] using h0
        have h1 : |u₀ * (k * t)| ≤ C.r_b / 2 := by
          rw [abs_mul]
          have hkt : |k * t| ≤ C.R_big := by linarith only [hx_m, hs_box]
          calc |u₀| * |k * t| ≤ (C.r_b / (2 * C.R_big)) * C.R_big := mul_le_mul hu_bd hkt (abs_nonneg _) (div_nonneg C.hr_b.le (by linarith only [C.hR_big]))
            _ = C.r_b / 2 := by field_simp [C.hR_big.ne']
        have hs : s_box ≤ C.R_big / 4 := (min_le_right _ _).trans (min_le_left _ _)
        linarith only [h1, hrb_le, hs, C.hR_big]
      · push_neg at hu
        have hdist : |u₀ - A.u0 μ₀| < C.r_b / (8 * C.R_big) := by
          have := hδ_u_bd ((mem_ball.mp hμ).trans_le ((min_le_right _ _).trans (by linarith only [hδ_u])))
          simpa [Real.dist_eq] using this
        have hu_lo : c_u ≤ |u₀| := by
          have ht := abs_sub_abs_le_abs_sub (A.u0 μ₀) u₀
          rw [abs_sub_comm] at ht
          have h2 : C.r_b / (4 * C.R_big) - C.r_b / (8 * C.R_big) = c_u := by dsimp [c_u]; field_simp; ring
          linarith only [ht, hdist, hu, h2]
        have hbox := (C.iter_R_box μ hμc h hhc 1 ⟨by linarith only [hR₀], by linarith only [hR₀]⟩
          (C.Z_star μ h 1, C.M_star μ h 1) (C.ZM_mem μ hμc h hhc 1 ⟨by linarith only [hR₀], by linarith only [hR₀]⟩) n hn).2.1
        have hst := C.star_iter_R_bd μ hμc h hhc 1 ⟨by linarith only [hR₀], by linarith only [hR₀]⟩ n hn
        set Y := (C.Φ_fwd μ h)^[n] (1, C.Z_star μ h 1, C.M_star μ h 1)
        have hY1 : |Y.1 - (1 + k * t)| ≤ C.C_end * h := by simpa [Y, t, mul_assoc] using hst.1
        have hY2 : |Y.2.1 - u₀ * Y.1| ≤ C.C_end * h := hst.2.1
        have htri : |u₀ * (1 + k * t)| ≤ |Y.2.1| + C.C_end * h + |u₀| * (C.C_end * h) := by
          have ha := abs_add_le (u₀ * (1 + k * t) - u₀ * Y.1) (u₀ * Y.1 - Y.2.1)
          have hb := abs_add_le (u₀ * (1 + k * t) - Y.2.1) Y.2.1
          rw [sub_add_cancel] at hb; rw [sub_add_sub_cancel] at ha
          have h1 : |u₀ * (1 + k * t) - u₀ * Y.1| = |u₀| * |Y.1 - (1 + k * t)| := by
            rw [← mul_sub, abs_mul, abs_sub_comm]
          rw [abs_sub_comm (u₀ * Y.1)] at ha
          have hm := mul_le_mul_of_nonneg_left hY1 (abs_nonneg u₀)
          linarith only [ha, hb, h1, hm, hY2]
        have heq_u : |u₀ * (1 + k * t)| = |u₀ * (k * t)| + |u₀| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + k * t),
              abs_of_nonneg (mul_nonneg hk_pos.le ht_nn)]; ring
        have hCe_half : C.C_end * h ≤ 1 / 2 := by
          have hs : s_box ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
          linarith only [hCe_bd, hs]
        have hs : s_box ≤ c_u / 4 := (min_le_right _ _).trans (min_le_right _ _)
        have hrem : c_u / 2 ≤ |u₀| * (1 - C.C_end * h) := by
          have : (1 / 2) * |u₀| ≤ (1 - C.C_end * h) * |u₀| :=
            mul_le_mul_of_nonneg_right (by linarith only [hCe_half]) (abs_nonneg u₀)
          linarith only [this, hu_lo]
        have h1 : |u₀| * (C.C_end * h) = |u₀| - |u₀| * (1 - C.C_end * h) := by ring
        calc |u₀ * (k * t)| = |u₀ * (1 + k * t)| - |u₀| := by linarith only [heq_u]
          _ ≤ |Y.2.1| + C.C_end * h - |u₀| * (1 - C.C_end * h) := by linarith only [htri, h1]
          _ ≤ C.R_big + s_box / 4 - c_u / 2 := by linarith only [hbox, hCe_bd, hrem]
          _ ≤ C.R_big - s_box := by linarith only [hs, hs_box]
    exact ⟨hx_m, hz_m, hM_m⟩
  exact ⟨{
    hR₀ := hR₀, hδ₂ := hδ₂, hd₂ := hd₂, hξ₂ := hξ₂, hK₂ := hK₂, hT_cut := hT_cut
    δ_h := δ_h, h_h := h_h, s_box := s_box, M_e := M_e, L_m := L_m
    L_Y := L_Y, T_hi := T_hi, C_3 := C_3, C_orb := C_orb, C_star := C_star, C_F := C_F, C_h0 := C_h0
    hδ_h := hδ_h, hδ_h_c := hδ_h_c, hδ_h_tr := hδ_h_tr, hδ_h_2 := hδ_h_2, hδ_h_S := hδ_h_S
    hh_h := hh_h, hh_h_c := hh_h_c, hh_h_S := hh_h_S, hh_h_1 := hh_h_1
    hs_box := hs_box, hM_e := hM_e, hL_m := hL_m, hL_m_eq := rfl
    hL_Y := hL_Y, hL_Y_eq := rfl, hT_hi := hT_hi, hT_hi_eq := rfl
    hC_3 := hC_3, hC_3_eq := rfl, hC_orb := hC_orb, hC_orb_eq := rfl
    hC_star := hC_star, hC_star_eq := rfl, hC_F := hC_F, hC_F_eq := rfl
    hC_h0 := hC_h0, hC_h0_eq := rfl
    hsmall_rb := hsmall_rb, hsmall_d := hsmall_d, hsmall_dt := hsmall_dt
    hsmall_CH := hsmall_CH, hsmall_Lp := hsmall_Lp
    hsmall_s1 := hsmall_s1, hsmall_s5 := hsmall_s5
    hmargin := hmargin
    he_bd := fun μ hμ => by
      have h : |e (A.a μ)| ≤ M_e_raw := by simpa [Real.norm_eq_abs] using hMe_bd μ (ball_subset_closedBall hμ)
      exact h.trans (le_max_left _ _)
    hsup := hsup
  }⟩

/-- Sharp `O(h²)` central height estimate:
`|C.M_star μ h 0 - A.k_loc μ| ≤ C_h0 * h ^ 2` uniformly over `μ ∈ ball μ₀ δ_h`, `h ∈ Ioo 0 h_h`. -/
theorem central_height_O_eps (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (T : TrialData A I) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (C : CentralData A I G R₀) {δ₂ d₂ ξ₂ K₂ : ℝ}
    (hδ₂ : 0 < δ₂) (hd₂ : 0 < d₂) (hξ₂ : 0 < ξ₂) (hK₂ : 0 < K₂)
    (hsup : ∀ μ ∈ ball μ₀ δ₂, ∀ d_v ∈ Ioc (0 : ℝ) d₂, ∀ ξ ∈ Ioc (0 : ℝ) ξ₂,
      E_L A G μ d_v ξ ≤ K₂ * d_v ^ 2 ∧ E_R A G μ d_v ξ ≤ K₂ * d_v ^ 2)
    (hT_cut : 1 / Real.sqrt ξ₂ + 1 ≤ C.T_cut) :
    ∃ (δ_h h_h C_h0 : ℝ),
      0 < δ_h ∧ δ_h ≤ min C.δ_c δ₂ ∧
      0 < h_h ∧ h_h ≤ C.h_c ∧
      0 < C_h0 ∧
      ∀ μ ∈ ball μ₀ δ_h, ∀ h ∈ Ioo 0 h_h,
        |C.M_star μ h 0 - A.k_loc μ| ≤ C_h0 * h ^ 2 := by
  obtain ⟨ctx⟩ := exists_heightCtx A I G T hR₀ C hδ₂ hd₂ hξ₂ hK₂ hsup hT_cut
  refine ⟨ctx.δ_h, ctx.h_h, ctx.C_h0, ctx.hδ_h, le_min ctx.hδ_h_c ctx.hδ_h_2,
    ctx.hh_h, ctx.hh_h_c, ctx.hC_h0, fun μ hμ h hh => ?_⟩
  have hμc := ball_subset_ball ctx.hδ_h_c hμ
  have hhc : h ∈ Ioo 0 C.h_c := ⟨hh.1, hh.2.trans_le ctx.hh_h_c⟩
  have hμt := ball_subset_ball ctx.hδ_h_tr hμ
  have hμ2 := ball_subset_ball ctx.hδ_h_2 hμ
  have hcb := T.coeff_bd μ hμt
  have h0_mem : (0 : ℝ) ∈ Icc (-R₀ - 2) (R₀ + 2) := ⟨by linarith only [hR₀], by linarith only [hR₀]⟩
  let Y₀ := Y_tr A μ h 0
  let ZM₀ : ℝ × ℝ := (B0_tr A μ * h, A.k_loc μ)
  have hZM₀_eq : Y₀ = (0, ZM₀.1, ZM₀.2) := Y_tr_zero A μ hh.1.ne'
  have hZM₀_in : ZM₀ ∈ closedBall (A.u0 μ * 0, A.k_loc μ) C.r_b := by
    rw [mem_closedBall, Prod.dist_eq, mul_zero]
    refine max_le ?_ (by change dist (A.k_loc μ) (A.k_loc μ) ≤ C.r_b; rw [dist_self]; exact C.hr_b.le)
    change |B0_tr A μ * h - 0| ≤ C.r_b
    rw [sub_zero, abs_mul, abs_of_pos hh.1]
    exact (mul_le_mul hcb.2.2.2.1 hh.2.le hh.1.le T.hM_tr.le).trans ctx.hsmall_rb
  let N := C.N_step μ h
  have hNh : (N : ℝ) * h ≤ ctx.T_hi := by rw [ctx.hT_hi_eq]; exact C.hN_step_hi μ hμc h hhc
  let Y_R : ℕ → Three := fun n => (C.Φ_fwd μ h)^[n] Y₀
  let Y_L : ℕ → Three := fun n => (C.Φ_inv μ h)^[n] Y₀
  let Ys_R : ℕ → Three := fun n => (C.Φ_fwd μ h)^[n] (0, C.Z_star μ h 0, C.M_star μ h 0)
  let Ys_L : ℕ → Three := fun n => (C.Φ_inv μ h)^[n] (0, C.Z_star μ h 0, C.M_star μ h 0)
  have hYR_Kb : ∀ n ≤ N, Y_R n ∈ ctx.K_b := fun n hn => by
    rw [ctx.mem_Kb_iff]; have hb := C.iter_R_box μ hμc h hhc 0 h0_mem ZM₀ hZM₀_in n hn
    simpa [Y_R, hZM₀_eq] using ⟨hb.1, hb.2.1, hb.2.2.1⟩
  have hYL_Kb : ∀ n ≤ N, Y_L n ∈ ctx.K_b := fun n hn => by
    rw [ctx.mem_Kb_iff]; have hb := C.iter_L_box μ hμc h hhc 0 h0_mem ZM₀ hZM₀_in n hn
    simpa [Y_L, hZM₀_eq] using ⟨hb.1, hb.2.1, hb.2.2.1⟩
  have hYsR_Kb : ∀ n ≤ N, Ys_R n ∈ ctx.K_b := fun n hn => by
    rw [ctx.mem_Kb_iff]
    have hb := C.iter_R_box μ hμc h hhc 0 h0_mem _ (C.ZM_mem μ hμc h hhc 0 h0_mem) n hn
    exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  have hYsL_Kb : ∀ n ≤ N, Ys_L n ∈ ctx.K_b := fun n hn => by
    rw [ctx.mem_Kb_iff]
    have hb := C.iter_L_box μ hμc h hhc 0 h0_mem _ (C.ZM_mem μ hμc h hhc 0 h0_mem) n hn
    exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  have h0_diff : ‖Y₀ - (0, C.Z_star μ h 0, C.M_star μ h 0)‖ ≤ (T.M_tr + C.C_lin) * h := by
    have hzm := C.ZM_bd μ hμc h hhc 0 h0_mem; rw [mul_zero, sub_zero] at hzm
    rw [hZM₀_eq]
    refine max_le (by simp [mul_nonneg (add_nonneg T.hM_tr.le C.hC_lin.le) hh.1.le]) (max_le ?_ ?_)
    · change |B0_tr A μ * h - C.Z_star μ h 0| ≤ _
      have ha := abs_sub (B0_tr A μ * h) (C.Z_star μ h 0); rw [abs_mul, abs_of_pos hh.1] at ha
      have hm := mul_le_mul_of_nonneg_right hcb.2.2.2.1 hh.1.le
      linarith only [ha, hm, hzm.1]
    · change |A.k_loc μ - C.M_star μ h 0| ≤ _
      rw [abs_sub_comm]; linarith only [hzm.2, mul_nonneg T.hM_tr.le hh.1.le]
  have hdist_R : ∀ n ≤ N, ‖Y_R n - Ys_R n‖ ≤ ctx.C_star * h := fun n hn => by
    have hg := discrete_gronwall (L := C.S.C_H) (h := h) (M := 0) (E₀ := (T.M_tr + C.C_lin) * h)
      (e := fun m => ‖Y_R m - Ys_R m‖) (N := N) C.S.hC_H.le hh.1.le le_rfl
      (mul_nonneg (add_nonneg T.hM_tr.le C.hC_lin.le) hh.1.le) h0_diff
      (fun m hm => by
        rw [zero_mul, add_zero]
        simpa [Y_R, Ys_R, Function.iterate_succ_apply'] using
          (ctx.Φ_fwd_lip hμ hh (hYR_Kb m hm.le) (hYsR_Kb m hm.le)).1) n hn
    rw [zero_mul, zero_mul, add_zero] at hg
    have hexp : Real.exp (C.S.C_H * (n : ℝ) * h) ≤ Real.exp (C.S.C_H * ctx.T_hi) :=
      Real.exp_le_exp.mpr (by
        have hnh : (n : ℝ) * h ≤ ctx.T_hi := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.1.le).trans hNh
        nlinarith only [hnh, C.S.hC_H])
    rw [ctx.hC_star_eq]
    calc ‖Y_R n - Ys_R n‖ ≤ Real.exp (C.S.C_H * (n : ℝ) * h) * ((T.M_tr + C.C_lin) * h) := hg
      _ ≤ Real.exp (C.S.C_H * ctx.T_hi) * ((T.M_tr + C.C_lin) * h) :=
          mul_le_mul_of_nonneg_right hexp (mul_nonneg (add_nonneg T.hM_tr.le C.hC_lin.le) hh.1.le)
      _ = Real.exp (C.S.C_H * ctx.T_hi) * (T.M_tr + C.C_lin) * h := by ring
  have hdist_L : ∀ n ≤ N, ‖Y_L n - Ys_L n‖ ≤ ctx.C_star * h := fun n hn => by
    have hg := discrete_gronwall (L := C.S.C_H) (h := h) (M := 0) (E₀ := (T.M_tr + C.C_lin) * h)
      (e := fun m => ‖Y_L m - Ys_L m‖) (N := N) C.S.hC_H.le hh.1.le le_rfl
      (mul_nonneg (add_nonneg T.hM_tr.le C.hC_lin.le) hh.1.le) h0_diff
      (fun m hm => by
        rw [zero_mul, add_zero]
        simpa [Y_L, Ys_L, Function.iterate_succ_apply'] using
          (ctx.Φ_inv_lip hμ hh (hYL_Kb m hm.le) (hYsL_Kb m hm.le)).1) n hn
    rw [zero_mul, zero_mul, add_zero] at hg
    have hexp : Real.exp (C.S.C_H * (n : ℝ) * h) ≤ Real.exp (C.S.C_H * ctx.T_hi) :=
      Real.exp_le_exp.mpr (by
        have hnh : (n : ℝ) * h ≤ ctx.T_hi := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.1.le).trans hNh
        nlinarith only [hnh, C.S.hC_H])
    rw [ctx.hC_star_eq]
    calc ‖Y_L n - Ys_L n‖ ≤ Real.exp (C.S.C_H * (n : ℝ) * h) * ((T.M_tr + C.C_lin) * h) := hg
      _ ≤ Real.exp (C.S.C_H * ctx.T_hi) * ((T.M_tr + C.C_lin) * h) :=
          mul_le_mul_of_nonneg_right hexp (mul_nonneg (add_nonneg T.hM_tr.le C.hC_lin.le) hh.1.le)
      _ = Real.exp (C.S.C_H * ctx.T_hi) * (T.M_tr + C.C_lin) * h := by ring
  -- Positivity shorthands in scope for `positivity`/`linarith`.
  have _hMT := T.hM_tr; have _hCH := C.S.hC_H; have _hCE := C.hC_end
  have _hC3 := ctx.hC_3; have _hCo := ctx.hC_orb; have _hCs := ctx.hC_star
  have _hLY := ctx.hL_Y; have _hTh := ctx.hT_hi; have _hhp := hh.1
  -- Helper: small `h` shorthand from `hsmall_s5`.
  have hh1 : h ≤ 1 := hh.2.le.trans ctx.hh_h_1
  have hs5 : (1 + T.M_tr) * (ctx.C_star + C.C_end + 8 * ctx.C_orb + 1) * h +
      T.M_tr * (C.R_big ^ 2 + C.R_big + 1) * h ≤ ctx.s_box / 16 := by
    have ha : 0 ≤ (1 + T.M_tr) * (ctx.C_star + C.C_end + 8 * ctx.C_orb + 1) := by positivity
    have hb : 0 ≤ T.M_tr * (C.R_big ^ 2 + C.R_big + 1) := by have := C.hR_big; positivity
    exact (add_le_add (mul_le_mul_of_nonneg_left hh.2.le ha) (mul_le_mul_of_nonneg_left hh.2.le hb)).trans ctx.hsmall_s5
  have hs_C : (1 + T.M_tr) * (ctx.C_star + C.C_end) * h ≤ ctx.s_box / 16 := by
    have h1 : (1 + T.M_tr) * (ctx.C_star + C.C_end) ≤ (1 + T.M_tr) * (ctx.C_star + C.C_end + 8 * ctx.C_orb + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [ctx.hC_orb]) (by linarith only [T.hM_tr])
    have h2 := mul_le_mul_of_nonneg_right h1 hh.1.le
    have hnn : 0 ≤ T.M_tr * (C.R_big ^ 2 + C.R_big + 1) * h := by have := C.hR_big; positivity
    linarith only [h2, hnn, hs5]
  have hs_orb : (1 + T.M_tr) * (8 * ctx.C_orb * h ^ 2) ≤ ctx.s_box / 16 := by
    have h2 : h ^ 2 ≤ h := by nlinarith only [hh.1, hh1]
    have h1 : (1 + T.M_tr) * (8 * ctx.C_orb * h ^ 2) ≤ (1 + T.M_tr) * (ctx.C_star + C.C_end + 8 * ctx.C_orb + 1) * h := by
      have hm := mul_le_mul_of_nonneg_left h2 (by linarith only [ctx.hC_orb] : 0 ≤ 8 * ctx.C_orb)
      have ha : 8 * ctx.C_orb * h ≤ (ctx.C_star + C.C_end + 8 * ctx.C_orb + 1) * h :=
        mul_le_mul_of_nonneg_right (by linarith only [ctx.hC_star, C.hC_end]) hh.1.le
      calc (1 + T.M_tr) * (8 * ctx.C_orb * h ^ 2)
          ≤ (1 + T.M_tr) * ((ctx.C_star + C.C_end + 8 * ctx.C_orb + 1) * h) :=
            mul_le_mul_of_nonneg_left (hm.trans ha) (by linarith only [T.hM_tr])
        _ = (1 + T.M_tr) * (ctx.C_star + C.C_end + 8 * ctx.C_orb + 1) * h := by ring
    have hnn : 0 ≤ T.M_tr * (C.R_big ^ 2 + C.R_big + 1) * h :=
      mul_nonneg (mul_nonneg T.hM_tr.le (by nlinarith only [C.hR_big])) hh.1.le
    linarith only [h1, hnn, hs5]
  have hs_tr : T.M_tr * (C.R_big ^ 2 + C.R_big + 1) * h ≤ ctx.s_box / 16 := by
    have hnn : 0 ≤ (1 + T.M_tr) * (ctx.C_star + C.C_end + 8 * ctx.C_orb + 1) * h := by
      have := T.hM_tr; have := ctx.hC_star; have := C.hC_end; have := ctx.hC_orb; positivity
    linarith only [hnn, hs5]
  -- Helper: closeness to limiting line `(σ * k * n * h, u₀ * (σ * k * n * h), k)` implies `K_b`.
  have hline_Kb : ∀ (σ : ℝ), |σ| = 1 → ∀ n ≤ N, ∀ Y : Three,
      |Y.1 - σ * (A.k_loc μ * ((n : ℝ) * h))| ≤ ctx.s_box →
      |Y.2.1 - A.u0 μ * (σ * (A.k_loc μ * ((n : ℝ) * h)))| ≤ ctx.s_box →
      |Y.2.2 - A.k_loc μ| ≤ ctx.s_box → Y ∈ ctx.K_b := by
    intro σ hσ n hn Y h1 h2 h3
    have hm := ctx.hmargin μ hμ h hh n hn
    rw [ctx.mem_Kb_iff]
    refine ⟨?_, ?_, ?_⟩
    · have ha := abs_add_le (Y.1 - σ * (A.k_loc μ * ((n : ℝ) * h))) (σ * (A.k_loc μ * ((n : ℝ) * h)))
      rw [sub_add_cancel, abs_mul, hσ, one_mul] at ha; linarith only [ha, h1, hm.1]
    · have ha := abs_add_le (Y.2.1 - A.u0 μ * (σ * (A.k_loc μ * ((n : ℝ) * h)))) (A.u0 μ * (σ * (A.k_loc μ * ((n : ℝ) * h))))
      rw [sub_add_cancel, show A.u0 μ * (σ * (A.k_loc μ * ((n : ℝ) * h))) = σ * (A.u0 μ * (A.k_loc μ * ((n : ℝ) * h))) by ring,
          abs_mul, hσ, one_mul] at ha
      have h2' : |Y.2.1 - σ * (A.u0 μ * (A.k_loc μ * ((n : ℝ) * h)))| ≤ ctx.s_box := by
        simpa [mul_left_comm, mul_comm] using h2
      linarith only [ha, h2', hm.2.1]
    · have ha := abs_add_le (Y.2.2 - A.k_loc μ) (A.k_loc μ - A.k_loc μ₀); rw [sub_add_sub_cancel] at ha
      linarith only [ha, h3, hm.2.2]
  -- Clean helper carrying the exact `s_box / 2` bound on `(1 + T.M_tr) * |r - σ k n h|`.
  have hYtr_near' : ∀ (σ : ℝ), |σ| = 1 → ∀ n ≤ N, ∀ r : ℝ,
      (1 + T.M_tr) * |r - σ * (A.k_loc μ * ((n : ℝ) * h))| ≤ ctx.s_box / 2 →
      Y_tr A μ h r ∈ ctx.K_b := by
    intro σ hσ n hn r hr
    have hr1 : |r - σ * (A.k_loc μ * ((n : ℝ) * h))| ≤ ctx.s_box / 2 :=
      (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [T.hM_tr])).trans hr
    have hr2 : |A.u0 μ * (r - σ * (A.k_loc μ * ((n : ℝ) * h)))| ≤ ctx.s_box / 2 := by
      rw [abs_mul]
      calc |A.u0 μ| * |r - σ * (A.k_loc μ * ((n : ℝ) * h))|
          ≤ (1 + T.M_tr) * |r - σ * (A.k_loc μ * ((n : ℝ) * h))| :=
            mul_le_mul_of_nonneg_right (by linarith only [hcb.1]) (abs_nonneg _)
        _ ≤ ctx.s_box / 2 := hr
    have hm := ctx.hmargin μ hμ h hh n hn
    have hr_bd : |r| ≤ C.R_big := by
      have ha := abs_add_le (r - σ * (A.k_loc μ * ((n : ℝ) * h))) (σ * (A.k_loc μ * ((n : ℝ) * h)))
      rw [sub_add_cancel, abs_mul, hσ, one_mul] at ha; linarith only [ha, hr1, hm.1, ctx.hs_box]
    have hcl := ctx.Y_tr_close_line hμ hh hr_bd
    have h1 : T.M_tr * (C.R_big ^ 2 + 1) * h ≤ ctx.s_box / 16 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [C.hR_big]) T.hM_tr.le) hh.1.le).trans hs_tr
    have h2 : T.M_tr * C.R_big * h ≤ ctx.s_box / 16 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg C.R_big]) T.hM_tr.le) hh.1.le).trans hs_tr
    refine hline_Kb σ hσ n hn (Y_tr A μ h r)
      (by change |r - σ * (A.k_loc μ * ((n : ℝ) * h))| ≤ ctx.s_box; linarith only [hr1, ctx.hs_box]) ?_
      (by linarith only [hcl.2, h2, ctx.hs_box])
    have ha := abs_add_le ((Y_tr A μ h r).2.1 - A.u0 μ * r) (A.u0 μ * (r - σ * (A.k_loc μ * ((n : ℝ) * h))))
    rw [show (Y_tr A μ h r).2.1 - A.u0 μ * r + A.u0 μ * (r - σ * (A.k_loc μ * ((n : ℝ) * h))) =
        (Y_tr A μ h r).2.1 - A.u0 μ * (σ * (A.k_loc μ * ((n : ℝ) * h))) by ring] at ha
    have hsum : T.M_tr * (C.R_big ^ 2 + 1) * h + ctx.s_box / 2 ≤ ctx.s_box := by linarith only [h1, ctx.hs_box]
    exact ha.trans ((add_le_add hcl.1 hr2).trans hsum)
  have hY_R_close : ∀ n ≤ N,
      |(Y_R n).1 - 1 * (A.k_loc μ * ((n : ℝ) * h))| ≤ (ctx.C_star + C.C_end) * h ∧
      |(Y_R n).2.1 - A.u0 μ * (1 * (A.k_loc μ * ((n : ℝ) * h)))| ≤ (1 + T.M_tr) * (ctx.C_star + C.C_end) * h ∧
      |(Y_R n).2.2 - A.k_loc μ| ≤ (ctx.C_star + C.C_end) * h := fun n hn => by
    have hst := C.star_iter_R_bd μ hμc h hhc 0 h0_mem n hn
    have hd := hdist_R n hn
    have h1 : |(Y_R n).1 - (Ys_R n).1| ≤ ctx.C_star * h :=
      (by simpa [Real.norm_eq_abs] using norm_fst_le (Y_R n - Ys_R n) : |(Y_R n).1 - (Ys_R n).1| ≤ _).trans hd
    have h2 : |(Y_R n).2.1 - (Ys_R n).2.1| ≤ ctx.C_star * h :=
      (by simpa [Real.norm_eq_abs] using (norm_fst_le (Y_R n - Ys_R n).2).trans (norm_snd_le (Y_R n - Ys_R n)) :
        |(Y_R n).2.1 - (Ys_R n).2.1| ≤ _).trans hd
    have h3 : |(Y_R n).2.2 - (Ys_R n).2.2| ≤ ctx.C_star * h :=
      (by simpa [Real.norm_eq_abs] using (norm_snd_le (Y_R n - Ys_R n).2).trans (norm_snd_le (Y_R n - Ys_R n)) :
        |(Y_R n).2.2 - (Ys_R n).2.2| ≤ _).trans hd
    have hx : |(Y_R n).1 - 1 * (A.k_loc μ * ((n : ℝ) * h))| ≤ (ctx.C_star + C.C_end) * h := by
      have ha := abs_add_le ((Y_R n).1 - (Ys_R n).1) ((Ys_R n).1 - (0 + A.k_loc μ * (n : ℝ) * h))
      rw [sub_add_sub_cancel, zero_add] at ha
      have hst1 : |(Ys_R n).1 - A.k_loc μ * (n : ℝ) * h| ≤ C.C_end * h := by simpa only [zero_add] using hst.1
      rw [one_mul, ← mul_assoc]; linarith only [ha, h1, hst1]
    have hx_s : |(Ys_R n).1 - 1 * (A.k_loc μ * ((n : ℝ) * h))| ≤ C.C_end * h := by
      have := hst.1; rw [zero_add, mul_assoc] at this; rwa [one_mul]
    have hz : |(Y_R n).2.1 - A.u0 μ * (1 * (A.k_loc μ * ((n : ℝ) * h)))| ≤ (1 + T.M_tr) * (ctx.C_star + C.C_end) * h := by
      have ha := abs_add_le ((Y_R n).2.1 - (Ys_R n).2.1) ((Ys_R n).2.1 - A.u0 μ * (Ys_R n).1)
      have hb := abs_add_le ((Y_R n).2.1 - A.u0 μ * (Ys_R n).1)
        (A.u0 μ * ((Ys_R n).1 - 1 * (A.k_loc μ * ((n : ℝ) * h))))
      rw [sub_add_sub_cancel] at ha
      rw [show (Y_R n).2.1 - A.u0 μ * (Ys_R n).1 + A.u0 μ * ((Ys_R n).1 - 1 * (A.k_loc μ * ((n : ℝ) * h))) =
          (Y_R n).2.1 - A.u0 μ * (1 * (A.k_loc μ * ((n : ℝ) * h))) by ring] at hb
      have hm : |A.u0 μ * ((Ys_R n).1 - 1 * (A.k_loc μ * ((n : ℝ) * h)))| ≤ T.M_tr * (C.C_end * h) := by
        rw [abs_mul]; exact mul_le_mul hcb.1 hx_s (abs_nonneg _) T.hM_tr.le
      have hnn := mul_nonneg T.hM_tr.le (mul_nonneg ctx.hC_star.le hh.1.le)
      linarith only [ha, hb, h2, hst.2.1, hm, hnn]
    have hM : |(Y_R n).2.2 - A.k_loc μ| ≤ (ctx.C_star + C.C_end) * h := by
      have ha := abs_add_le ((Y_R n).2.2 - (Ys_R n).2.2) ((Ys_R n).2.2 - A.k_loc μ)
      rw [sub_add_sub_cancel] at ha; linarith only [ha, h3, hst.2.2]
    exact ⟨hx, hz, hM⟩
  have hY_L_close : ∀ n ≤ N,
      |(Y_L n).1 - (-1) * (A.k_loc μ * ((n : ℝ) * h))| ≤ (ctx.C_star + C.C_end) * h ∧
      |(Y_L n).2.1 - A.u0 μ * ((-1) * (A.k_loc μ * ((n : ℝ) * h)))| ≤ (1 + T.M_tr) * (ctx.C_star + C.C_end) * h ∧
      |(Y_L n).2.2 - A.k_loc μ| ≤ (ctx.C_star + C.C_end) * h := fun n hn => by
    have hst := C.star_iter_L_bd μ hμc h hhc 0 h0_mem n hn
    have hd := hdist_L n hn
    have h1 : |(Y_L n).1 - (Ys_L n).1| ≤ ctx.C_star * h :=
      (by simpa [Real.norm_eq_abs] using norm_fst_le (Y_L n - Ys_L n) : |(Y_L n).1 - (Ys_L n).1| ≤ _).trans hd
    have h2 : |(Y_L n).2.1 - (Ys_L n).2.1| ≤ ctx.C_star * h :=
      (by simpa [Real.norm_eq_abs] using (norm_fst_le (Y_L n - Ys_L n).2).trans (norm_snd_le (Y_L n - Ys_L n)) :
        |(Y_L n).2.1 - (Ys_L n).2.1| ≤ _).trans hd
    have h3 : |(Y_L n).2.2 - (Ys_L n).2.2| ≤ ctx.C_star * h :=
      (by simpa [Real.norm_eq_abs] using (norm_snd_le (Y_L n - Ys_L n).2).trans (norm_snd_le (Y_L n - Ys_L n)) :
        |(Y_L n).2.2 - (Ys_L n).2.2| ≤ _).trans hd
    have hx : |(Y_L n).1 - (-1) * (A.k_loc μ * ((n : ℝ) * h))| ≤ (ctx.C_star + C.C_end) * h := by
      have ha := abs_add_le ((Y_L n).1 - (Ys_L n).1) ((Ys_L n).1 - (0 - A.k_loc μ * (n : ℝ) * h))
      rw [sub_add_sub_cancel, zero_sub] at ha
      have hst1 : |(Ys_L n).1 - -(A.k_loc μ * (n : ℝ) * h)| ≤ C.C_end * h := by simpa only [zero_sub] using hst.1
      rw [show (-1 : ℝ) * (A.k_loc μ * ((n : ℝ) * h)) = -(A.k_loc μ * (n : ℝ) * h) by ring]
      linarith only [ha, h1, hst1]
    have hx_s : |(Ys_L n).1 - (-1) * (A.k_loc μ * ((n : ℝ) * h))| ≤ C.C_end * h := by
      have := hst.1
      rwa [show 0 - A.k_loc μ * (n : ℝ) * h = (-1 : ℝ) * (A.k_loc μ * ((n : ℝ) * h)) by ring] at this
    have hz : |(Y_L n).2.1 - A.u0 μ * ((-1) * (A.k_loc μ * ((n : ℝ) * h)))| ≤ (1 + T.M_tr) * (ctx.C_star + C.C_end) * h := by
      have ha := abs_add_le ((Y_L n).2.1 - (Ys_L n).2.1) ((Ys_L n).2.1 - A.u0 μ * (Ys_L n).1)
      have hb := abs_add_le ((Y_L n).2.1 - A.u0 μ * (Ys_L n).1)
        (A.u0 μ * ((Ys_L n).1 - (-1) * (A.k_loc μ * ((n : ℝ) * h))))
      rw [sub_add_sub_cancel] at ha
      rw [show (Y_L n).2.1 - A.u0 μ * (Ys_L n).1 + A.u0 μ * ((Ys_L n).1 - (-1) * (A.k_loc μ * ((n : ℝ) * h))) =
          (Y_L n).2.1 - A.u0 μ * ((-1) * (A.k_loc μ * ((n : ℝ) * h))) by ring] at hb
      have hm : |A.u0 μ * ((Ys_L n).1 - (-1) * (A.k_loc μ * ((n : ℝ) * h)))| ≤ T.M_tr * (C.C_end * h) := by
        rw [abs_mul]; exact mul_le_mul hcb.1 hx_s (abs_nonneg _) T.hM_tr.le
      have hnn := mul_nonneg T.hM_tr.le (mul_nonneg ctx.hC_star.le hh.1.le)
      linarith only [ha, hb, h2, hst.2.1, hm, hnn]
    have hM : |(Y_L n).2.2 - A.k_loc μ| ≤ (ctx.C_star + C.C_end) * h := by
      have ha := abs_add_le ((Y_L n).2.2 - (Ys_L n).2.2) ((Ys_L n).2.2 - A.k_loc μ)
      rw [sub_add_sub_cancel] at ha; linarith only [ha, h3, hst.2.2]
    exact ⟨hx, hz, hM⟩
  -- Forward induction: `‖Y_R n - Y_tr A μ h (Y_R n).1‖ ≤ C_orb * h ^ 2`.
  have hstep_fac : 1 + C.S.C_H * h ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hh.2.le C.S.hC_H.le, ctx.hsmall_CH]
  have heR_ind : ∀ n ≤ N, ‖Y_R n - Y_tr A μ h (Y_R n).1‖ ≤ ctx.C_orb * h ^ 2 := by
    have hG_rec : ∀ n ≤ N, ‖Y_R n - Y_tr A μ h (Y_R n).1‖ ≤
        Real.exp ((1 + ctx.L_Y) * C.S.C_H * (n : ℝ) * h) * (ctx.C_3 * h * (n : ℝ) * h ^ 2) := by
      intro n hn; induction n with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul]
        change ‖Y_tr A μ h 0 - Y_tr A μ h 0‖ ≤ 0; simp
      | succ m ih =>
        have hih_raw := ih (Nat.le_of_succ_le hn)
        have hih : ‖Y_R m - Y_tr A μ h (Y_R m).1‖ ≤ ctx.C_orb * h ^ 2 := by
          have hnh : (m : ℝ) * h ≤ ctx.T_hi :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_succ_le hn)) hh.1.le).trans hNh
          have hexp : Real.exp ((1 + ctx.L_Y) * C.S.C_H * (m : ℝ) * h) ≤ Real.exp ((1 + ctx.L_Y) * C.S.C_H * ctx.T_hi) :=
            Real.exp_le_exp.mpr (by
              rw [mul_assoc ((1 + ctx.L_Y) * C.S.C_H)]
              exact mul_le_mul_of_nonneg_left hnh (mul_nonneg (by linarith only [ctx.hL_Y]) C.S.hC_H.le))
          have hm : ctx.C_3 * h * (m : ℝ) * h ^ 2 ≤ ctx.C_3 * ctx.T_hi * h ^ 2 := by
            calc ctx.C_3 * h * (m : ℝ) * h ^ 2 = ctx.C_3 * ((m : ℝ) * h) * h ^ 2 := by ring
              _ ≤ ctx.C_3 * ctx.T_hi * h ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnh ctx.hC_3.le) (sq_nonneg h)
          rw [ctx.hC_orb_eq]
          exact hih_raw.trans ((mul_le_mul hexp hm (by positivity) (Real.exp_pos _).le).trans_eq (by ring))
        have hc_m := hY_R_close m (Nat.le_of_succ_le hn)
        have hZm_Kb : Y_tr A μ h (Y_R m).1 ∈ ctx.K_b :=
          hYtr_near' 1 (by norm_num) m (Nat.le_of_succ_le hn) (Y_R m).1
            (by
              have h1 := mul_le_mul_of_nonneg_left hc_m.1 (by linarith only [T.hM_tr] : 0 ≤ 1 + T.M_tr)
              linarith only [h1, hs_C, ctx.hs_box])
        let Z_m := Y_tr A μ h (Y_R m).1
        let U_m := C.Φ_fwd μ h Z_m
        have hfl := ctx.Φ_fwd_lip hμ hh (hYR_Kb m (Nat.le_of_succ_le hn)) hZm_Kb
        have hdef := ctx.defect_fwd hμ hh hZm_Kb
        have hstep1 : ‖Y_R (m + 1) - U_m‖ ≤ (1 + C.S.C_H * h) * ‖Y_R m - Z_m‖ := by
          simpa [Y_R, U_m, Function.iterate_succ_apply'] using hfl.1
        have hUm_YR : ‖Y_R (m + 1) - U_m‖ ≤ 2 * ctx.C_orb * h ^ 2 := by
          calc ‖Y_R (m + 1) - U_m‖ ≤ (1 + C.S.C_H * h) * (ctx.C_orb * h ^ 2) :=
                hstep1.trans (mul_le_mul_of_nonneg_left hih (by positivity))
            _ ≤ 2 * (ctx.C_orb * h ^ 2) := mul_le_mul_of_nonneg_right hstep_fac (by positivity)
            _ = 2 * ctx.C_orb * h ^ 2 := by ring
        have hc_m1 := hY_R_close (m + 1) hn
        have hUm_Kb : U_m ∈ ctx.K_b := by
          have hs_o : 2 * ctx.C_orb * h ^ 2 ≤ ctx.s_box / 16 := by
            have h1 : 2 * ctx.C_orb * h ^ 2 ≤ 8 * ctx.C_orb * h ^ 2 := by
              have : 0 ≤ ctx.C_orb * h ^ 2 := mul_nonneg ctx.hC_orb.le (sq_nonneg h)
              linarith only [this]
            have h2 : 8 * ctx.C_orb * h ^ 2 ≤ (1 + T.M_tr) * (8 * ctx.C_orb * h ^ 2) :=
              le_mul_of_one_le_left (mul_nonneg (by linarith only [ctx.hC_orb]) (sq_nonneg h))
                (by linarith only [T.hM_tr] : (1 : ℝ) ≤ 1 + T.M_tr)
            linarith only [h1, h2, hs_orb]
          have hsc : (ctx.C_star + C.C_end) * h ≤ ctx.s_box / 16 := by
            have h1 : (ctx.C_star + C.C_end) * h ≤ (1 + T.M_tr) * ((ctx.C_star + C.C_end) * h) :=
              le_mul_of_one_le_left (mul_nonneg (add_nonneg ctx.hC_star.le C.hC_end.le) hh.1.le)
                (by linarith only [T.hM_tr] : (1 : ℝ) ≤ 1 + T.M_tr)
            rw [← mul_assoc] at h1; exact h1.trans hs_C
          refine hline_Kb 1 (by norm_num) (m + 1) hn U_m ?_ ?_ ?_
          · have ha := abs_add_le (U_m.1 - (Y_R (m + 1)).1) ((Y_R (m + 1)).1 - 1 * (A.k_loc μ * (((m + 1 : ℕ) : ℝ) * h)))
            rw [sub_add_sub_cancel] at ha
            have h1 : |U_m.1 - (Y_R (m + 1)).1| ≤ 2 * ctx.C_orb * h ^ 2 := by
              rw [abs_sub_comm]
              exact (by simpa [Real.norm_eq_abs] using norm_fst_le (Y_R (m + 1) - U_m) : |(Y_R (m + 1)).1 - U_m.1| ≤ _).trans hUm_YR
            linarith only [ha, h1, hc_m1.1, hs_o, hsc, ctx.hs_box]
          · have ha := abs_add_le (U_m.2.1 - (Y_R (m + 1)).2.1) ((Y_R (m + 1)).2.1 - A.u0 μ * (1 * (A.k_loc μ * (((m + 1 : ℕ) : ℝ) * h))))
            rw [sub_add_sub_cancel] at ha
            have h1 : |U_m.2.1 - (Y_R (m + 1)).2.1| ≤ 2 * ctx.C_orb * h ^ 2 := by
              rw [abs_sub_comm]
              exact (by simpa [Real.norm_eq_abs] using (norm_fst_le (Y_R (m + 1) - U_m).2).trans (norm_snd_le (Y_R (m + 1) - U_m)) :
                |(Y_R (m + 1)).2.1 - U_m.2.1| ≤ _).trans hUm_YR
            linarith only [ha, h1, hc_m1.2.1, hs_o, hs_C, ctx.hs_box]
          · have ha := abs_add_le (U_m.2.2 - (Y_R (m + 1)).2.2) ((Y_R (m + 1)).2.2 - A.k_loc μ)
            rw [sub_add_sub_cancel] at ha
            have h1 : |U_m.2.2 - (Y_R (m + 1)).2.2| ≤ 2 * ctx.C_orb * h ^ 2 := by
              rw [abs_sub_comm]
              exact (by simpa [Real.norm_eq_abs] using (norm_snd_le (Y_R (m + 1) - U_m).2).trans (norm_snd_le (Y_R (m + 1) - U_m)) :
                |(Y_R (m + 1)).2.2 - U_m.2.2| ≤ _).trans hUm_YR
            linarith only [ha, h1, hc_m1.2.2, hs_o, hsc, ctx.hs_box]
        have hd1 : |(Y_R (m + 1)).1 - U_m.1| ≤ C.S.C_H * h * ‖Y_R m - Z_m‖ := by
          have heq : (Y_R (m + 1)).1 - U_m.1 = h * (C.S.H_fwd μ h (Y_R m) - C.S.H_fwd μ h Z_m).1 := by
            have hY1 : Y_R (m + 1) = C.Φ_fwd μ h (Y_R m) := by dsimp [Y_R]; exact Function.iterate_succ_apply' _ _ _
            rw [hY1]; dsimp only [U_m]
            rw [C.Φ_fwd_eq, C.Φ_fwd_eq]
            change ((Y_R m).1 + h * (C.S.H_fwd μ h (Y_R m)).1) - ((Y_R m).1 + h * (C.S.H_fwd μ h Z_m).1) =
              h * ((C.S.H_fwd μ h (Y_R m)).1 - (C.S.H_fwd μ h Z_m).1)
            ring
          rw [heq, abs_mul, abs_of_pos hh.1]
          have hf1 : |(C.S.H_fwd μ h (Y_R m) - C.S.H_fwd μ h Z_m).1| ≤ ‖C.S.H_fwd μ h (Y_R m) - C.S.H_fwd μ h Z_m‖ := by
            simpa [Real.norm_eq_abs] using norm_fst_le (C.S.H_fwd μ h (Y_R m) - C.S.H_fwd μ h Z_m)
          calc h * |(C.S.H_fwd μ h (Y_R m) - C.S.H_fwd μ h Z_m).1|
              ≤ h * (C.S.C_H * ‖Y_R m - Z_m‖) := mul_le_mul_of_nonneg_left (hf1.trans hfl.2) hh.1.le
            _ = C.S.C_H * h * ‖Y_R m - Z_m‖ := by ring
        have hyl := ctx.Y_tr_lip hμ hh ((ctx.mem_Kb_iff U_m).mp hUm_Kb).1 ((ctx.mem_Kb_iff _).mp (hYR_Kb (m + 1) hn)).1
        have htri : ‖Y_R (m + 1) - Y_tr A μ h (Y_R (m + 1)).1‖ ≤
            ‖Y_R (m + 1) - U_m‖ + ‖U_m - Y_tr A μ h U_m.1‖ + ‖Y_tr A μ h U_m.1 - Y_tr A μ h (Y_R (m + 1)).1‖ :=
          (norm_sub_le_norm_sub_add_norm_sub _ (Y_tr A μ h U_m.1) _).trans
            (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ U_m _) _)
        have hterm3 : ‖Y_tr A μ h U_m.1 - Y_tr A μ h (Y_R (m + 1)).1‖ ≤ ctx.L_Y * C.S.C_H * h * ‖Y_R m - Z_m‖ := by
          calc _ ≤ ctx.L_Y * |U_m.1 - (Y_R (m + 1)).1| := hyl
            _ ≤ ctx.L_Y * (C.S.C_H * h * ‖Y_R m - Z_m‖) := by rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left hd1 ctx.hL_Y.le
            _ = ctx.L_Y * C.S.C_H * h * ‖Y_R m - Z_m‖ := by ring
        have hstep : ‖Y_R (m + 1) - Y_tr A μ h (Y_R (m + 1)).1‖ ≤
            (1 + (1 + ctx.L_Y) * C.S.C_H * h) * ‖Y_R m - Z_m‖ + ctx.C_3 * h * h ^ 2 := by
          have hrhs : ctx.C_3 * h * h ^ 2 = ctx.C_3 * h ^ 3 := by ring
          linarith only [htri, hstep1, hdef, hterm3, hrhs]
        have hfac : 1 + (1 + ctx.L_Y) * C.S.C_H * h ≤ Real.exp ((1 + ctx.L_Y) * C.S.C_H * h) := by
          simpa [add_comm] using Real.add_one_le_exp ((1 + ctx.L_Y) * C.S.C_H * h)
        have hge1 : 1 ≤ Real.exp ((1 + ctx.L_Y) * C.S.C_H * ((m + 1 : ℕ) : ℝ) * h) :=
          Real.one_le_exp (by have := ctx.hL_Y; have := C.S.hC_H; positivity)
        have hexp_eq : Real.exp ((1 + ctx.L_Y) * C.S.C_H * h) *
            Real.exp ((1 + ctx.L_Y) * C.S.C_H * (m : ℝ) * h) =
            Real.exp ((1 + ctx.L_Y) * C.S.C_H * ((m + 1 : ℕ) : ℝ) * h) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc ‖Y_R (m + 1) - Y_tr A μ h (Y_R (m + 1)).1‖
            ≤ (1 + (1 + ctx.L_Y) * C.S.C_H * h) *
                (Real.exp ((1 + ctx.L_Y) * C.S.C_H * (m : ℝ) * h) * (ctx.C_3 * h * (m : ℝ) * h ^ 2)) +
                ctx.C_3 * h * h ^ 2 :=
              hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hih_raw (by have := ctx.hL_Y; have := C.S.hC_H; positivity)) le_rfl)
          _ ≤ Real.exp ((1 + ctx.L_Y) * C.S.C_H * h) *
                (Real.exp ((1 + ctx.L_Y) * C.S.C_H * (m : ℝ) * h) * (ctx.C_3 * h * (m : ℝ) * h ^ 2)) +
                Real.exp ((1 + ctx.L_Y) * C.S.C_H * ((m + 1 : ℕ) : ℝ) * h) * (ctx.C_3 * h * h ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_right hfac (by positivity))
                (le_mul_of_one_le_left (by positivity) hge1)
          _ = Real.exp ((1 + ctx.L_Y) * C.S.C_H * ((m + 1 : ℕ) : ℝ) * h) *
                (ctx.C_3 * h * ((m + 1 : ℕ) : ℝ) * h ^ 2) := by
              rw [← mul_assoc, hexp_eq]; push_cast; ring
    intro n hn
    have hnh : (n : ℝ) * h ≤ ctx.T_hi := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.1.le).trans hNh
    have hexp : Real.exp ((1 + ctx.L_Y) * C.S.C_H * (n : ℝ) * h) ≤ Real.exp ((1 + ctx.L_Y) * C.S.C_H * ctx.T_hi) :=
      Real.exp_le_exp.mpr (by
        rw [mul_assoc ((1 + ctx.L_Y) * C.S.C_H)]
        exact mul_le_mul_of_nonneg_left hnh (mul_nonneg (by linarith only [ctx.hL_Y]) C.S.hC_H.le))
    have hm : ctx.C_3 * h * (n : ℝ) * h ^ 2 ≤ ctx.C_3 * ctx.T_hi * h ^ 2 := by
      calc ctx.C_3 * h * (n : ℝ) * h ^ 2 = ctx.C_3 * ((n : ℝ) * h) * h ^ 2 := by ring
        _ ≤ ctx.C_3 * ctx.T_hi * h ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnh ctx.hC_3.le) (sq_nonneg h)
    rw [ctx.hC_orb_eq]
    exact (hG_rec n hn).trans ((mul_le_mul hexp hm (by positivity) (Real.exp_pos _).le).trans_eq (by ring))
  -- Backward induction: `‖Y_L n - Y_tr A μ h (Y_L n).1‖ ≤ 4 * C_orb * h ^ 2`.
  have heL_ind : ∀ n ≤ N, ‖Y_L n - Y_tr A μ h (Y_L n).1‖ ≤ 4 * ctx.C_orb * h ^ 2 := by
    have hG_rec : ∀ n ≤ N, ‖Y_L n - Y_tr A μ h (Y_L n).1‖ ≤
        Real.exp ((1 + ctx.L_Y) * C.S.C_H * (n : ℝ) * h) * (4 * ctx.C_3 * h * (n : ℝ) * h ^ 2) := by
      intro n hn; induction n with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul]
        change ‖Y_tr A μ h 0 - Y_tr A μ h 0‖ ≤ 0; simp
      | succ m ih =>
        have hih_raw := ih (Nat.le_of_succ_le hn)
        have hih : ‖Y_L m - Y_tr A μ h (Y_L m).1‖ ≤ 4 * ctx.C_orb * h ^ 2 := by
          have hnh : (m : ℝ) * h ≤ ctx.T_hi :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_succ_le hn)) hh.1.le).trans hNh
          have hexp : Real.exp ((1 + ctx.L_Y) * C.S.C_H * (m : ℝ) * h) ≤ Real.exp ((1 + ctx.L_Y) * C.S.C_H * ctx.T_hi) :=
            Real.exp_le_exp.mpr (by
              rw [mul_assoc ((1 + ctx.L_Y) * C.S.C_H)]
              exact mul_le_mul_of_nonneg_left hnh (mul_nonneg (by linarith only [ctx.hL_Y]) C.S.hC_H.le))
          have hm : 4 * ctx.C_3 * h * (m : ℝ) * h ^ 2 ≤ 4 * ctx.C_3 * ctx.T_hi * h ^ 2 := by
            calc 4 * ctx.C_3 * h * (m : ℝ) * h ^ 2 = 4 * ctx.C_3 * ((m : ℝ) * h) * h ^ 2 := by ring
              _ ≤ 4 * ctx.C_3 * ctx.T_hi * h ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnh (by linarith only [ctx.hC_3])) (sq_nonneg h)
          rw [ctx.hC_orb_eq]
          exact hih_raw.trans ((mul_le_mul hexp hm (by positivity) (Real.exp_pos _).le).trans_eq (by ring))
        have hc_m := hY_L_close m (Nat.le_of_succ_le hn)
        have hc_m1 := hY_L_close (m + 1) hn
        have hZm_Kb : Y_tr A μ h (Y_L m).1 ∈ ctx.K_b :=
          hYtr_near' (-1) (by norm_num) m (Nat.le_of_succ_le hn) (Y_L m).1
            (by
              have h1 := mul_le_mul_of_nonneg_left hc_m.1 (by linarith only [T.hM_tr] : 0 ≤ 1 + T.M_tr)
              linarith only [h1, hs_C, ctx.hs_box])
        let Z_m := Y_tr A μ h (Y_L m).1
        let W_m := C.Φ_inv μ h Z_m
        have hfl := ctx.Φ_inv_lip hμ hh (hYL_Kb m (Nat.le_of_succ_le hn)) hZm_Kb
        have hstep1 : ‖Y_L (m + 1) - W_m‖ ≤ (1 + C.S.C_H * h) * ‖Y_L m - Z_m‖ := by
          simpa [Y_L, W_m, Function.iterate_succ_apply'] using hfl.1
        have hWm_YL : ‖Y_L (m + 1) - W_m‖ ≤ 8 * ctx.C_orb * h ^ 2 := by
          calc ‖Y_L (m + 1) - W_m‖ ≤ (1 + C.S.C_H * h) * (4 * ctx.C_orb * h ^ 2) :=
                hstep1.trans (mul_le_mul_of_nonneg_left hih (by positivity))
            _ ≤ 2 * (4 * ctx.C_orb * h ^ 2) := mul_le_mul_of_nonneg_right hstep_fac (by positivity)
            _ = 8 * ctx.C_orb * h ^ 2 := by ring
        have hWm_x_d : |W_m.1 - (-1) * (A.k_loc μ * (((m + 1 : ℕ) : ℝ) * h))| ≤ (ctx.C_star + C.C_end) * h + 8 * ctx.C_orb * h ^ 2 := by
          have ha := abs_add_le (W_m.1 - (Y_L (m + 1)).1) ((Y_L (m + 1)).1 - (-1) * (A.k_loc μ * (((m + 1 : ℕ) : ℝ) * h)))
          rw [sub_add_sub_cancel] at ha
          have h1 : |W_m.1 - (Y_L (m + 1)).1| ≤ 8 * ctx.C_orb * h ^ 2 := by
            rw [abs_sub_comm]
            exact (by simpa [Real.norm_eq_abs] using norm_fst_le (Y_L (m + 1) - W_m) : |(Y_L (m + 1)).1 - W_m.1| ≤ _).trans hWm_YL
          linarith only [ha, h1, hc_m1.1]
        have hs_o1 : 8 * ctx.C_orb * h ^ 2 ≤ ctx.s_box / 16 :=
          (le_mul_of_one_le_left (by positivity) (by linarith only [T.hM_tr])).trans hs_orb
        have hsc : (ctx.C_star + C.C_end) * h ≤ ctx.s_box / 16 := by
          have h1 : (ctx.C_star + C.C_end) * h ≤ (1 + T.M_tr) * ((ctx.C_star + C.C_end) * h) :=
            le_mul_of_one_le_left (mul_nonneg (add_nonneg ctx.hC_star.le C.hC_end.le) hh.1.le)
              (by linarith only [T.hM_tr] : (1 : ℝ) ≤ 1 + T.M_tr)
          rw [← mul_assoc] at h1; exact h1.trans hs_C
        have hWm_Kb : W_m ∈ ctx.K_b := by
          refine hline_Kb (-1) (by norm_num) (m + 1) hn W_m (by linarith only [hWm_x_d, hsc, hs_o1, ctx.hs_box]) ?_ ?_
          · have ha := abs_add_le (W_m.2.1 - (Y_L (m + 1)).2.1) ((Y_L (m + 1)).2.1 - A.u0 μ * ((-1) * (A.k_loc μ * (((m + 1 : ℕ) : ℝ) * h))))
            rw [sub_add_sub_cancel] at ha
            have h1 : |W_m.2.1 - (Y_L (m + 1)).2.1| ≤ 8 * ctx.C_orb * h ^ 2 := by
              rw [abs_sub_comm]
              exact (by simpa [Real.norm_eq_abs] using (norm_fst_le (Y_L (m + 1) - W_m).2).trans (norm_snd_le (Y_L (m + 1) - W_m)) :
                |(Y_L (m + 1)).2.1 - W_m.2.1| ≤ _).trans hWm_YL
            linarith only [ha, h1, hc_m1.2.1, hs_o1, hs_C, ctx.hs_box]
          · have ha := abs_add_le (W_m.2.2 - (Y_L (m + 1)).2.2) ((Y_L (m + 1)).2.2 - A.k_loc μ)
            rw [sub_add_sub_cancel] at ha
            have h1 : |W_m.2.2 - (Y_L (m + 1)).2.2| ≤ 8 * ctx.C_orb * h ^ 2 := by
              rw [abs_sub_comm]
              exact (by simpa [Real.norm_eq_abs] using (norm_snd_le (Y_L (m + 1) - W_m).2).trans (norm_snd_le (Y_L (m + 1) - W_m)) :
                |(Y_L (m + 1)).2.2 - W_m.2.2| ≤ _).trans hWm_YL
            linarith only [ha, h1, hc_m1.2.2, hs_o1, hsc, ctx.hs_box]
        let Z_tr := Y_tr A μ h W_m.1
        have hZtr_Kb : Z_tr ∈ ctx.K_b :=
          hYtr_near' (-1) (by norm_num) (m + 1) hn W_m.1 (by
            have hm1 := mul_le_mul_of_nonneg_left hWm_x_d (by linarith only [T.hM_tr] : 0 ≤ 1 + T.M_tr)
            linarith only [hm1, hs_C, hs_orb, ctx.hs_box])
        let U_m := C.Φ_fwd μ h Z_tr
        have hUm_Kb : U_m ∈ ctx.K_b := by
          have hfwd_L : C.Φ_fwd μ h (Y_L (m + 1)) = Y_L m := by
            simpa [Y_L, Function.iterate_succ_apply'] using
              ctx.fwd_inv_cancel_mem hμ hh (hYL_Kb m (Nat.le_of_succ_le hn))
                (by simpa [Y_L, Function.iterate_succ_apply'] using hYL_Kb (m + 1) hn)
          have hZtr_YL : ‖Z_tr - Y_L (m + 1)‖ ≤ ctx.s_box / 4 := by
            have hWm_bd := ((ctx.mem_Kb_iff W_m).mp hWm_Kb).1
            have hcl := ctx.Y_tr_close_line hμ hh hWm_bd
            have h1 : T.M_tr * (C.R_big ^ 2 + 1) * h ≤ ctx.s_box / 16 :=
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [C.hR_big]) T.hM_tr.le) hh.1.le).trans hs_tr
            have h2 : T.M_tr * C.R_big * h ≤ ctx.s_box / 16 :=
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg C.R_big]) T.hM_tr.le) hh.1.le).trans hs_tr
            refine max_le ?_ (max_le ?_ ?_)
            · change |W_m.1 - (Y_L (m + 1)).1| ≤ ctx.s_box / 4
              rw [abs_sub_comm]
              have := (by simpa [Real.norm_eq_abs] using norm_fst_le (Y_L (m + 1) - W_m) : |(Y_L (m + 1)).1 - W_m.1| ≤ _).trans hWm_YL
              linarith only [this, hs_o1, ctx.hs_box]
            · change |Z_tr.2.1 - (Y_L (m + 1)).2.1| ≤ ctx.s_box / 4
              have ha := abs_add_le (Z_tr.2.1 - A.u0 μ * W_m.1) (A.u0 μ * W_m.1 - A.u0 μ * ((-1) * (A.k_loc μ * (((m + 1 : ℕ) : ℝ) * h))))
              have hb := abs_add_le (Z_tr.2.1 - A.u0 μ * ((-1) * (A.k_loc μ * (((m + 1 : ℕ) : ℝ) * h))))
                (A.u0 μ * ((-1) * (A.k_loc μ * (((m + 1 : ℕ) : ℝ) * h))) - (Y_L (m + 1)).2.1)
              rw [sub_add_sub_cancel] at ha hb
              rw [abs_sub_comm (A.u0 μ * _)] at hb
              have hmid : |A.u0 μ * W_m.1 - A.u0 μ * ((-1) * (A.k_loc μ * (((m + 1 : ℕ) : ℝ) * h)))| ≤ ctx.s_box / 8 := by
                rw [← mul_sub, abs_mul]
                have h1' : |A.u0 μ| * |W_m.1 - (-1) * (A.k_loc μ * (((m + 1 : ℕ) : ℝ) * h))| ≤
                    (1 + T.M_tr) * ((ctx.C_star + C.C_end) * h + 8 * ctx.C_orb * h ^ 2) :=
                  mul_le_mul (by linarith only [hcb.1]) hWm_x_d (abs_nonneg _) (by linarith only [T.hM_tr])
                linarith only [h1', hs_C, hs_orb]
              linarith only [ha, hb, hcl.1, h1, hmid, hc_m1.2.1, hs_C]
            · change |Z_tr.2.2 - (Y_L (m + 1)).2.2| ≤ ctx.s_box / 4
              have ha := abs_add_le (Z_tr.2.2 - A.k_loc μ) (A.k_loc μ - (Y_L (m + 1)).2.2)
              rw [sub_add_sub_cancel] at ha; rw [abs_sub_comm (A.k_loc μ)] at ha
              linarith only [ha, hcl.2, h2, hc_m1.2.2, hsc, ctx.hs_box]
          have hUm_YLm : ‖U_m - Y_L m‖ ≤ ctx.s_box / 2 := by
            rw [← hfwd_L]
            exact (ctx.Φ_fwd_lip hμ hh hZtr_Kb (hYL_Kb (m + 1) hn)).1.trans
              ((mul_le_mul_of_nonneg_right hstep_fac (norm_nonneg _)).trans (by linarith only [hZtr_YL]))
          refine hline_Kb (-1) (by norm_num) m (Nat.le_of_succ_le hn) U_m ?_ ?_ ?_
          · have ha := abs_add_le (U_m.1 - (Y_L m).1) ((Y_L m).1 - (-1) * (A.k_loc μ * ((m : ℝ) * h)))
            rw [sub_add_sub_cancel] at ha
            have h1 := (by simpa [Real.norm_eq_abs] using norm_fst_le (U_m - Y_L m) : |U_m.1 - (Y_L m).1| ≤ _).trans hUm_YLm
            linarith only [ha, h1, hc_m.1, hsc, ctx.hs_box]
          · have ha := abs_add_le (U_m.2.1 - (Y_L m).2.1) ((Y_L m).2.1 - A.u0 μ * ((-1) * (A.k_loc μ * ((m : ℝ) * h))))
            rw [sub_add_sub_cancel] at ha
            have h1 := (by simpa [Real.norm_eq_abs] using (norm_fst_le (U_m - Y_L m).2).trans (norm_snd_le (U_m - Y_L m)) :
              |U_m.2.1 - (Y_L m).2.1| ≤ _).trans hUm_YLm
            linarith only [ha, h1, hc_m.2.1, hs_C, ctx.hs_box]
          · have ha := abs_add_le (U_m.2.2 - (Y_L m).2.2) ((Y_L m).2.2 - A.k_loc μ)
            rw [sub_add_sub_cancel] at ha
            have h1 := (by simpa [Real.norm_eq_abs] using (norm_snd_le (U_m - Y_L m).2).trans (norm_snd_le (U_m - Y_L m)) :
              |U_m.2.2 - (Y_L m).2.2| ≤ _).trans hUm_YLm
            linarith only [ha, h1, hc_m.2.2, hsc, ctx.hs_box]
        have hdef := ctx.defect_inv hμ hh hZm_Kb hWm_Kb hZtr_Kb hUm_Kb
        have hd1 : |(Y_L (m + 1)).1 - W_m.1| ≤ C.S.C_H * h * ‖Y_L m - Z_m‖ := by
          have heq : (Y_L (m + 1)).1 - W_m.1 = -h * (C.S.H_inv μ h (Y_L m) - C.S.H_inv μ h Z_m).1 := by
            have hY1 : Y_L (m + 1) = C.Φ_inv μ h (Y_L m) := by dsimp [Y_L]; exact Function.iterate_succ_apply' _ _ _
            rw [hY1]; dsimp only [W_m]
            rw [C.Φ_inv_eq, C.Φ_inv_eq]
            change ((Y_L m).1 - h * (C.S.H_inv μ h (Y_L m)).1) - ((Y_L m).1 - h * (C.S.H_inv μ h Z_m).1) =
              -h * ((C.S.H_inv μ h (Y_L m)).1 - (C.S.H_inv μ h Z_m).1)
            ring
          rw [heq, abs_mul, abs_neg, abs_of_pos hh.1]
          have hf1 : |(C.S.H_inv μ h (Y_L m) - C.S.H_inv μ h Z_m).1| ≤ ‖C.S.H_inv μ h (Y_L m) - C.S.H_inv μ h Z_m‖ := by
            simpa [Real.norm_eq_abs] using norm_fst_le (C.S.H_inv μ h (Y_L m) - C.S.H_inv μ h Z_m)
          calc h * |(C.S.H_inv μ h (Y_L m) - C.S.H_inv μ h Z_m).1|
              ≤ h * (C.S.C_H * ‖Y_L m - Z_m‖) := mul_le_mul_of_nonneg_left (hf1.trans hfl.2) hh.1.le
            _ = C.S.C_H * h * ‖Y_L m - Z_m‖ := by ring
        have hyl := ctx.Y_tr_lip hμ hh ((ctx.mem_Kb_iff W_m).mp hWm_Kb).1 ((ctx.mem_Kb_iff _).mp (hYL_Kb (m + 1) hn)).1
        have htri : ‖Y_L (m + 1) - Y_tr A μ h (Y_L (m + 1)).1‖ ≤
            ‖Y_L (m + 1) - W_m‖ + ‖W_m - Y_tr A μ h W_m.1‖ + ‖Y_tr A μ h W_m.1 - Y_tr A μ h (Y_L (m + 1)).1‖ :=
          (norm_sub_le_norm_sub_add_norm_sub _ (Y_tr A μ h W_m.1) _).trans
            (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ W_m _) _)
        have hterm3 : ‖Y_tr A μ h W_m.1 - Y_tr A μ h (Y_L (m + 1)).1‖ ≤ ctx.L_Y * C.S.C_H * h * ‖Y_L m - Z_m‖ := by
          calc _ ≤ ctx.L_Y * |W_m.1 - (Y_L (m + 1)).1| := hyl
            _ ≤ ctx.L_Y * (C.S.C_H * h * ‖Y_L m - Z_m‖) := by rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left hd1 ctx.hL_Y.le
            _ = ctx.L_Y * C.S.C_H * h * ‖Y_L m - Z_m‖ := by ring
        have hstep : ‖Y_L (m + 1) - Y_tr A μ h (Y_L (m + 1)).1‖ ≤
            (1 + (1 + ctx.L_Y) * C.S.C_H * h) * ‖Y_L m - Z_m‖ + 4 * ctx.C_3 * h * h ^ 2 := by
          have hrhs : 4 * ctx.C_3 * h * h ^ 2 = 4 * ctx.C_3 * h ^ 3 := by ring
          linarith only [htri, hstep1, hdef, hterm3, hrhs]
        have hfac : 1 + (1 + ctx.L_Y) * C.S.C_H * h ≤ Real.exp ((1 + ctx.L_Y) * C.S.C_H * h) := by
          simpa [add_comm] using Real.add_one_le_exp ((1 + ctx.L_Y) * C.S.C_H * h)
        have hge1 : 1 ≤ Real.exp ((1 + ctx.L_Y) * C.S.C_H * ((m + 1 : ℕ) : ℝ) * h) :=
          Real.one_le_exp (by have := ctx.hL_Y; have := C.S.hC_H; positivity)
        have hexp_eq : Real.exp ((1 + ctx.L_Y) * C.S.C_H * h) *
            Real.exp ((1 + ctx.L_Y) * C.S.C_H * (m : ℝ) * h) =
            Real.exp ((1 + ctx.L_Y) * C.S.C_H * ((m + 1 : ℕ) : ℝ) * h) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc ‖Y_L (m + 1) - Y_tr A μ h (Y_L (m + 1)).1‖
            ≤ (1 + (1 + ctx.L_Y) * C.S.C_H * h) *
                (Real.exp ((1 + ctx.L_Y) * C.S.C_H * (m : ℝ) * h) * (4 * ctx.C_3 * h * (m : ℝ) * h ^ 2)) +
                4 * ctx.C_3 * h * h ^ 2 :=
              hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hih_raw (by have := ctx.hL_Y; have := C.S.hC_H; positivity)) le_rfl)
          _ ≤ Real.exp ((1 + ctx.L_Y) * C.S.C_H * h) *
                (Real.exp ((1 + ctx.L_Y) * C.S.C_H * (m : ℝ) * h) * (4 * ctx.C_3 * h * (m : ℝ) * h ^ 2)) +
                Real.exp ((1 + ctx.L_Y) * C.S.C_H * ((m + 1 : ℕ) : ℝ) * h) * (4 * ctx.C_3 * h * h ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_right hfac (by positivity))
                (le_mul_of_one_le_left (by positivity) hge1)
          _ = Real.exp ((1 + ctx.L_Y) * C.S.C_H * ((m + 1 : ℕ) : ℝ) * h) *
                (4 * ctx.C_3 * h * ((m + 1 : ℕ) : ℝ) * h ^ 2) := by
              rw [← mul_assoc, hexp_eq]; push_cast; ring
    intro n hn
    have hnh : (n : ℝ) * h ≤ ctx.T_hi := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh.1.le).trans hNh
    have hexp : Real.exp ((1 + ctx.L_Y) * C.S.C_H * (n : ℝ) * h) ≤ Real.exp ((1 + ctx.L_Y) * C.S.C_H * ctx.T_hi) :=
      Real.exp_le_exp.mpr (by
        rw [mul_assoc ((1 + ctx.L_Y) * C.S.C_H)]
        exact mul_le_mul_of_nonneg_left hnh (mul_nonneg (by linarith only [ctx.hL_Y]) C.S.hC_H.le))
    have hm : 4 * ctx.C_3 * h * (n : ℝ) * h ^ 2 ≤ 4 * ctx.C_3 * ctx.T_hi * h ^ 2 := by
      calc 4 * ctx.C_3 * h * (n : ℝ) * h ^ 2 = 4 * ctx.C_3 * ((n : ℝ) * h) * h ^ 2 := by ring
        _ ≤ 4 * ctx.C_3 * ctx.T_hi * h ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnh (by linarith only [ctx.hC_3])) (sq_nonneg h)
    rw [ctx.hC_orb_eq]
    exact (hG_rec n hn).trans ((mul_le_mul hexp hm (by positivity) (Real.exp_pos _).le).trans_eq (by ring))
  -- Combine at `n = N` with `exists_inward_supersolution` and `C.stab`.
  have hFL_bd : |C.F_L μ h Y₀| ≤ ctx.C_F * h ^ 2 := by
    let W_L := Y_L N
    have hend := C.end_L μ hμc h hhc 0 h0_mem ZM₀ hZM₀_in
    have hW1_neg : W_L.1 ≤ -(1 / Real.sqrt ξ₂ + 2) := by
      have : C.Ψ_L μ h (0, ZM₀.1, ZM₀.2) = W_L := by rw [C.Ψ_L_eq, ← hZM₀_eq]
      rw [this] at hend; linarith only [hend.1, ctx.hT_cut]
    have hW1_le_m1 : W_L.1 ≤ -1 := by linarith only [hW1_neg, div_pos one_pos (Real.sqrt_pos.mpr ctx.hξ₂)]
    have hW1_abs_ge1 : 1 ≤ |W_L.1| := by rw [abs_of_neg (by linarith only [hW1_le_m1])]; linarith only [hW1_le_m1]
    have hW1_abs_le : |W_L.1| ≤ C.R_big := ((ctx.mem_Kb_iff W_L).mp (hYL_Kb N le_rfl)).1
    let d_L := -h * W_L.1
    let ξ_Lv := h ^ 2 / d_L ^ 2
    have hdL_pos : 0 < d_L := by dsimp [d_L]; nlinarith only [hh.1, hW1_le_m1]
    have hdL_le : d_L ≤ d₂ := by
      have h1 : d_L = h * |W_L.1| := by dsimp [d_L]; rw [abs_of_neg (by linarith only [hW1_le_m1])]; ring
      rw [h1]
      exact (mul_le_mul hh.2.le hW1_abs_le (abs_nonneg _) ctx.hh_h.le).trans (ctx.hsmall_d.trans (min_le_right _ _))
    have hξL_pos : 0 < ξ_Lv := div_pos (sq_pos_of_pos hh.1) (sq_pos_of_pos hdL_pos)
    have hξL_le : ξ_Lv ≤ ξ₂ := by
      have hsq_ge : 1 / ξ₂ ≤ W_L.1 ^ 2 := by
        have h1 : 1 / Real.sqrt ξ₂ ≤ -W_L.1 := by linarith only [hW1_neg]
        have h2 := pow_le_pow_left₀ (div_pos one_pos (Real.sqrt_pos.mpr ctx.hξ₂)).le h1 2
        rw [div_pow, one_pow, Real.sq_sqrt ctx.hξ₂.le, neg_sq] at h2; exact h2
      have hξ_eq : ξ_Lv = 1 / W_L.1 ^ 2 := by dsimp [ξ_Lv, d_L]; field_simp [hh.1.ne', (show W_L.1 ≠ 0 by linarith only [hW1_le_m1])]
      rw [hξ_eq, div_le_iff₀ (show 0 < W_L.1 ^ 2 by nlinarith only [hW1_le_m1])]
      have := (div_le_iff₀ ctx.hξ₂).mp hsq_ge; linarith only [this]
    have hEL := (ctx.hsup μ hμ2 d_L ⟨hdL_pos, hdL_le⟩ ξ_Lv ⟨hξL_pos, hξL_le⟩).1
    have he := heL_ind N le_rfl
    have hM_diff : |W_L.2.2 - ψ_tr A μ (-d_L)| ≤ 4 * ctx.C_orb * h ^ 2 := by
      rw [show -d_L = h * W_L.1 by dsimp [d_L]; ring]
      exact (by simpa [Real.norm_eq_abs, Y_tr] using (norm_snd_le (W_L - Y_tr A μ h W_L.1).2).trans (norm_snd_le (W_L - Y_tr A μ h W_L.1)) :
        |W_L.2.2 - (Y_tr A μ h W_L.1).2.2| ≤ _).trans he
    have hu_diff : |W_L.2.1 / W_L.1 - u_P A μ (-1) d_L ξ_Lv| ≤ 4 * ctx.C_orb * h ^ 2 := by
      have huP_eq := Y_tr_snd_eq_uP A μ (σ := -1) (by norm_num) hh.1.ne' hdL_pos.ne'
      rw [show (-1 : ℝ) * d_L / h = W_L.1 by dsimp [d_L]; field_simp [hh.1.ne']] at huP_eq
      rw [← huP_eq, ← sub_div, abs_div]
      calc |W_L.2.1 - (Y_tr A μ h W_L.1).2.1| / |W_L.1|
          ≤ |W_L.2.1 - (Y_tr A μ h W_L.1).2.1| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) one_pos hW1_abs_ge1
        _ = |W_L.2.1 - (Y_tr A μ h W_L.1).2.1| := div_one _
        _ ≤ 4 * ctx.C_orb * h ^ 2 :=
            (by simpa [Real.norm_eq_abs] using (norm_fst_le (W_L - Y_tr A μ h W_L.1).2).trans (norm_snd_le (W_L - Y_tr A μ h W_L.1)) :
              |W_L.2.1 - (Y_tr A μ h W_L.1).2.1| ≤ _).trans he
    have hFL_eq : C.F_L μ h Y₀ = W_L.2.2 - m_L A G μ d_L ξ_Lv (W_L.2.1 / W_L.1) := by
      rw [C.F_L_eq, C.mExact_L_eq, show C.Ψ_L μ h Y₀ = W_L by rw [C.Ψ_L_eq]]
      dsimp only [m_L, yCoord]
      have h1 : (-1 : ℝ) * h * W_L.1 = d_L := by dsimp [d_L]; ring
      have h2 : 1 / (G.ξ_L * W_L.1 ^ 2) = ξ_Lv / G.ξ_L := by
        dsimp [ξ_Lv, d_L]; field_simp [G.hξ_L.ne', hh.1.ne', (show W_L.1 ≠ 0 by linarith only [hW1_le_m1])]
      rw [h1, h2]
    have hmlip := ctx.m_lip_u false hμ hdL_pos hξL_pos (u_P A μ (-1) d_L ξ_Lv) (W_L.2.1 / W_L.1)
    simp only [Bool.false_eq_true, ↓reduceIte] at hmlip
    rw [abs_sub_comm (u_P A μ (-1) d_L ξ_Lv)] at hmlip
    have hdL_sq : d_L ^ 2 ≤ C.R_big ^ 2 * h ^ 2 := by
      have h1 : d_L ≤ C.R_big * h := by
        have : d_L = h * |W_L.1| := by dsimp [d_L]; rw [abs_of_neg (by linarith only [hW1_le_m1])]; ring
        rw [this]; nlinarith only [hW1_abs_le, hh.1]
      exact (pow_le_pow_left₀ hdL_pos.le h1 2).trans_eq (by ring)
    rw [hFL_eq, ctx.hC_F_eq]
    have ht1 := abs_sub_le W_L.2.2 (ψ_tr A μ (-d_L)) (m_L A G μ d_L ξ_Lv (W_L.2.1 / W_L.1))
    have ht2 := abs_sub_le (ψ_tr A μ (-d_L)) (m_L A G μ d_L ξ_Lv (u_P A μ (-1) d_L ξ_Lv)) (m_L A G μ d_L ξ_Lv (W_L.2.1 / W_L.1))
    have hmu := hmlip.trans (mul_le_mul_of_nonneg_left hu_diff ctx.hL_m.le)
    have hK := hEL.trans (mul_le_mul_of_nonneg_left hdL_sq ctx.hK₂.le)
    dsimp only [E_L] at hK
    have hK' : |ψ_tr A μ (-d_L) - m_L A G μ d_L ξ_Lv (u_P A μ (-1) d_L ξ_Lv)| ≤ K₂ * C.R_big ^ 2 * h ^ 2 := by
      rw [abs_sub_comm]; linarith only [hK]
    have hsum : 4 * ctx.C_orb * h ^ 2 + K₂ * C.R_big ^ 2 * h ^ 2 + ctx.L_m * (4 * ctx.C_orb * h ^ 2) =
        (4 * ctx.C_orb * (1 + ctx.L_m) + K₂ * C.R_big ^ 2) * h ^ 2 := by ring
    calc |W_L.2.2 - m_L A G μ d_L ξ_Lv (W_L.2.1 / W_L.1)|
        ≤ |W_L.2.2 - ψ_tr A μ (-d_L)| +
          (|ψ_tr A μ (-d_L) - m_L A G μ d_L ξ_Lv (u_P A μ (-1) d_L ξ_Lv)| +
           |m_L A G μ d_L ξ_Lv (u_P A μ (-1) d_L ξ_Lv) - m_L A G μ d_L ξ_Lv (W_L.2.1 / W_L.1)|) :=
          ht1.trans (add_le_add_right ht2 _)
      _ ≤ 4 * ctx.C_orb * h ^ 2 + (K₂ * C.R_big ^ 2 * h ^ 2 + ctx.L_m * (4 * ctx.C_orb * h ^ 2)) :=
          add_le_add hM_diff (add_le_add hK' hmu)
      _ = (4 * ctx.C_orb * (1 + ctx.L_m) + K₂ * C.R_big ^ 2) * h ^ 2 := by linarith only [hsum]
  have hFR_bd : |C.F_R μ h Y₀| ≤ ctx.C_F * h ^ 2 := by
    let W_R := Y_R N
    have hend := C.end_R μ hμc h hhc 0 h0_mem ZM₀ hZM₀_in
    have hW1_pos : 1 / Real.sqrt ξ₂ + 2 ≤ W_R.1 := by
      have : C.Ψ_R μ h (0, ZM₀.1, ZM₀.2) = W_R := by rw [C.Ψ_R_eq, ← hZM₀_eq]
      rw [this] at hend; linarith only [hend.1, ctx.hT_cut]
    have hW1_ge1 : 1 ≤ W_R.1 := by linarith only [hW1_pos, div_pos one_pos (Real.sqrt_pos.mpr ctx.hξ₂)]
    have hW1_abs_ge1 : 1 ≤ |W_R.1| := by rw [abs_of_pos (by linarith only [hW1_ge1])]; exact hW1_ge1
    have hW1_abs_le : |W_R.1| ≤ C.R_big := ((ctx.mem_Kb_iff W_R).mp (hYR_Kb N le_rfl)).1
    let d_R := h * W_R.1
    let ξ_Rv := h ^ 2 / d_R ^ 2
    have hdR_pos : 0 < d_R := mul_pos hh.1 (by linarith only [hW1_ge1])
    have hdR_le : d_R ≤ d₂ := by
      have h1 : d_R = h * |W_R.1| := by dsimp [d_R]; rw [abs_of_pos (by linarith only [hW1_ge1])]
      rw [h1]
      exact (mul_le_mul hh.2.le hW1_abs_le (abs_nonneg _) ctx.hh_h.le).trans (ctx.hsmall_d.trans (min_le_right _ _))
    have hξR_pos : 0 < ξ_Rv := div_pos (sq_pos_of_pos hh.1) (sq_pos_of_pos hdR_pos)
    have hξR_le : ξ_Rv ≤ ξ₂ := by
      have hsq_ge : 1 / ξ₂ ≤ W_R.1 ^ 2 := by
        have h1 : 1 / Real.sqrt ξ₂ ≤ W_R.1 := by linarith only [hW1_pos]
        have h2 := pow_le_pow_left₀ (div_pos one_pos (Real.sqrt_pos.mpr ctx.hξ₂)).le h1 2
        rw [div_pow, one_pow, Real.sq_sqrt ctx.hξ₂.le] at h2; exact h2
      have hξ_eq : ξ_Rv = 1 / W_R.1 ^ 2 := by dsimp [ξ_Rv, d_R]; field_simp [hh.1.ne', (show W_R.1 ≠ 0 by linarith only [hW1_ge1])]
      rw [hξ_eq, div_le_iff₀ (sq_pos_of_pos (by linarith only [hW1_ge1] : 0 < W_R.1))]
      have := (div_le_iff₀ ctx.hξ₂).mp hsq_ge; linarith only [this]
    have hER := (ctx.hsup μ hμ2 d_R ⟨hdR_pos, hdR_le⟩ ξ_Rv ⟨hξR_pos, hξR_le⟩).2
    have he : ‖W_R - Y_tr A μ h W_R.1‖ ≤ 4 * ctx.C_orb * h ^ 2 :=
      (heR_ind N le_rfl).trans (by nlinarith only [ctx.hC_orb, sq_nonneg h])
    have hM_diff : |W_R.2.2 - ψ_tr A μ d_R| ≤ 4 * ctx.C_orb * h ^ 2 :=
      (by simpa [Real.norm_eq_abs, Y_tr, d_R] using (norm_snd_le (W_R - Y_tr A μ h W_R.1).2).trans (norm_snd_le (W_R - Y_tr A μ h W_R.1)) :
        |W_R.2.2 - (Y_tr A μ h W_R.1).2.2| ≤ _).trans he
    have hu_diff : |W_R.2.1 / W_R.1 - u_P A μ 1 d_R ξ_Rv| ≤ 4 * ctx.C_orb * h ^ 2 := by
      have huP_eq := Y_tr_snd_eq_uP A μ (σ := 1) (by norm_num) hh.1.ne' hdR_pos.ne'
      rw [show (1 : ℝ) * d_R / h = W_R.1 by dsimp [d_R]; field_simp [hh.1.ne']] at huP_eq
      rw [← huP_eq, ← sub_div, abs_div]
      calc |W_R.2.1 - (Y_tr A μ h W_R.1).2.1| / |W_R.1|
          ≤ |W_R.2.1 - (Y_tr A μ h W_R.1).2.1| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) one_pos hW1_abs_ge1
        _ = |W_R.2.1 - (Y_tr A μ h W_R.1).2.1| := div_one _
        _ ≤ 4 * ctx.C_orb * h ^ 2 :=
            (by simpa [Real.norm_eq_abs] using (norm_fst_le (W_R - Y_tr A μ h W_R.1).2).trans (norm_snd_le (W_R - Y_tr A μ h W_R.1)) :
              |W_R.2.1 - (Y_tr A μ h W_R.1).2.1| ≤ _).trans he
    have hFR_eq : C.F_R μ h Y₀ = W_R.2.2 - m_R A G μ d_R ξ_Rv (W_R.2.1 / W_R.1) := by
      rw [C.F_R_eq, C.mExact_R_eq, show C.Ψ_R μ h Y₀ = W_R by rw [C.Ψ_R_eq]]
      dsimp only [m_R, yCoord]
      have h1 : (1 : ℝ) * h * W_R.1 = d_R := by dsimp [d_R]; ring
      have h2 : 1 / (G.ξ_R * W_R.1 ^ 2) = ξ_Rv / G.ξ_R := by
        dsimp [ξ_Rv, d_R]; field_simp [G.hξ_R.ne', hh.1.ne', (show W_R.1 ≠ 0 by linarith only [hW1_ge1])]
      rw [h1, h2]
    have hmlip := ctx.m_lip_u true hμ hdR_pos hξR_pos (u_P A μ 1 d_R ξ_Rv) (W_R.2.1 / W_R.1)
    simp only [↓reduceIte] at hmlip
    rw [abs_sub_comm (u_P A μ 1 d_R ξ_Rv)] at hmlip
    have hdR_sq : d_R ^ 2 ≤ C.R_big ^ 2 * h ^ 2 := by
      have h1 : d_R ≤ C.R_big * h := by
        have : d_R = h * |W_R.1| := by dsimp [d_R]; rw [abs_of_pos (by linarith only [hW1_ge1])]
        rw [this]; nlinarith only [hW1_abs_le, hh.1]
      exact (pow_le_pow_left₀ hdR_pos.le h1 2).trans_eq (by ring)
    rw [hFR_eq, ctx.hC_F_eq]
    have ht1 := abs_sub_le W_R.2.2 (ψ_tr A μ d_R) (m_R A G μ d_R ξ_Rv (W_R.2.1 / W_R.1))
    have ht2 := abs_sub_le (ψ_tr A μ d_R) (m_R A G μ d_R ξ_Rv (u_P A μ 1 d_R ξ_Rv)) (m_R A G μ d_R ξ_Rv (W_R.2.1 / W_R.1))
    have hmu := hmlip.trans (mul_le_mul_of_nonneg_left hu_diff ctx.hL_m.le)
    have hK := hER.trans (mul_le_mul_of_nonneg_left hdR_sq ctx.hK₂.le)
    dsimp only [E_R] at hK
    have hK' : |ψ_tr A μ d_R - m_R A G μ d_R ξ_Rv (u_P A μ 1 d_R ξ_Rv)| ≤ K₂ * C.R_big ^ 2 * h ^ 2 := by
      rw [abs_sub_comm]; linarith only [hK]
    have hsum : 4 * ctx.C_orb * h ^ 2 + K₂ * C.R_big ^ 2 * h ^ 2 + ctx.L_m * (4 * ctx.C_orb * h ^ 2) =
        (4 * ctx.C_orb * (1 + ctx.L_m) + K₂ * C.R_big ^ 2) * h ^ 2 := by ring
    calc |W_R.2.2 - m_R A G μ d_R ξ_Rv (W_R.2.1 / W_R.1)|
        ≤ |W_R.2.2 - ψ_tr A μ d_R| +
          (|ψ_tr A μ d_R - m_R A G μ d_R ξ_Rv (u_P A μ 1 d_R ξ_Rv)| +
           |m_R A G μ d_R ξ_Rv (u_P A μ 1 d_R ξ_Rv) - m_R A G μ d_R ξ_Rv (W_R.2.1 / W_R.1)|) :=
          ht1.trans (add_le_add_right ht2 _)
      _ ≤ 4 * ctx.C_orb * h ^ 2 + (K₂ * C.R_big ^ 2 * h ^ 2 + ctx.L_m * (4 * ctx.C_orb * h ^ 2)) :=
          add_le_add hM_diff (add_le_add hK' hmu)
      _ = (4 * ctx.C_orb * (1 + ctx.L_m) + K₂ * C.R_big ^ 2) * h ^ 2 := by linarith only [hsum]
  have hst := C.stab μ hμc h hhc 0 h0_mem ZM₀ hZM₀_in
  rw [← hZM₀_eq] at hst
  have hnorm_F : ‖(C.F_L μ h Y₀, C.F_R μ h Y₀)‖ ≤ ctx.C_F * h ^ 2 :=
    max_le (by simpa [Real.norm_eq_abs] using hFL_bd) (by simpa [Real.norm_eq_abs] using hFR_bd)
  have hM_le : |ZM₀.2 - C.M_star μ h 0| ≤ ‖ZM₀ - (C.Z_star μ h 0, C.M_star μ h 0)‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le (ZM₀ - (C.Z_star μ h 0, C.M_star μ h 0))
  rw [abs_sub_comm (C.M_star μ h 0), ctx.hC_h0_eq]
  exact hM_le.trans (hst.trans ((mul_le_mul_of_nonneg_left hnorm_F (by linarith only [C.hC_inv])).trans_eq (by ring)))

end CentralHeight

end Passage24.Proof
