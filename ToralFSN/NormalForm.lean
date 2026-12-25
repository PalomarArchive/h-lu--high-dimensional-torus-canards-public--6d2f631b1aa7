module

public import ToralFSN.AveragingStep
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics MeasureTheory Real
open scoped ContDiff ComplexConjugate
namespace ToralFSN

set_option linter.unusedSectionVars false

/-! ### Part 1: Reusable `δ⁶`-perturbation conjugacy lemma -/

/-- Conjugating `Q` by `H(u, p) = u + δ⁵ K(u, p)` changes `Q` only by `δ⁶ • Diff`. -/
lemma conj_diff_pow6 {Q K : CState × CPar → CState}
    (hQ : SmoothNear Q (0, 0))
    (hQ0 : ∀ᶠ p : CPar in 𝓝 0, Q (0, p) = 0)
    (hQd0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), Q (q.1, (q.2, 0)) = q.1)
    (hK : SmoothNear K (0, 0))
    (hK0 : ∀ᶠ p : CPar in 𝓝 0, K (0, p) = 0) :
    ∃ (Qnew Diff H Hinv : CState × CPar → CState),
      SmoothNear Qnew (0, 0) ∧
      SmoothNear Diff (0, 0) ∧
      SmoothNear H (0, 0) ∧
      SmoothNear Hinv (0, 0) ∧
      (∀ q : CState × CPar, H q = q.1 + q.2.2 ^ 5 • K q) ∧
      (∀ q : CState × CPar, Qnew q = Hinv (Q (H q, q.2), q.2)) ∧
      (∀ᶠ p : CPar in 𝓝 0, Qnew (0, p) = 0 ∧ H (0, p) = 0 ∧ Hinv (0, p) = 0) ∧
      (∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
        Qnew (q.1, (q.2, 0)) = q.1 ∧ H (q.1, (q.2, 0)) = q.1 ∧ Hinv (q.1, (q.2, 0)) = q.1) ∧
      (∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        Hinv (H q, q.2) = q.1 ∧ H (Hinv q, q.2) = q.1 ∧
        H (Qnew q, q.2) = Q (H q, q.2) ∧
        Qnew q - Q q = q.2.2 ^ 6 • Diff q) := by
  let H : CState × CPar → CState := fun q => q.1 + q.2.2 ^ 5 • K q
  have hH_sm : SmoothNear H (0, 0) := hK.mono fun _ h =>
    contDiffAt_fst.add ((contDiffAt_snd.snd.pow 5).smul h)
  obtain ⟨Hinv, hHinv_sm, hHinv0, hHinvd0, hHinv_pair⟩ :=
    inv_near_id_pow 5 (by omega) hK hK0
  let Qnew : CState × CPar → CState := fun q => Hinv (Q (H q, q.2), q.2)
  have hHQ_t : Tendsto (fun q : CState × CPar => (H q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [H] using (hH_sm.atBase.continuousAt.prodMk continuousAt_snd).tendsto
  have hQ_t : Tendsto (fun q : CState × CPar => (Q q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [hQ0.self_of_nhds] using (hQ.atBase.continuousAt.prodMk continuousAt_snd).tendsto
  have hQH_t : Tendsto (fun q : CState × CPar => (Q (H q, q.2), q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have h1 : Tendsto (fun q : CState × CPar => Q (H q, q.2)) (𝓝 (0, 0)) (𝓝 0) := by
      have h := hQ.atBase.continuousAt.tendsto.comp hHQ_t
      rwa [hQ0.self_of_nhds] at h
    exact h1.prodMk_nhds ((continuous_snd : Continuous fun q : CState × CPar => q.2).tendsto (0, 0))
  have hQnew_sm : SmoothNear Qnew (0, 0) := by
    filter_upwards [hH_sm, hHQ_t.eventually hQ, hQH_t.eventually hHinv_sm] with q h1 h2 h3
    exact h3.comp q ((h2.comp q (h1.prodMk contDiffAt_snd)).prodMk contDiffAt_snd)
  obtain ⟨Q1, hQ1_sm, hQ1_fac, _⟩ := smoothDiv_delta
    (hQ.mono fun _ h => h.sub contDiffAt_fst)
    (by filter_upwards [hQd0] with q hq; simp [hq])
  obtain ⟨G_Q1, hGQ1_sm, hGQ1_fac, _⟩ := smooth_secant_pow (m := 5) (by omega) hQ1_sm hK
  obtain ⟨G_K, hGK_sm, hGK_fac, _⟩ := smooth_secant_pow (m := 1) (by omega) hK hQ1_sm
  let G1 : CState × CPar → CState := fun q => G_Q1 q - G_K q
  have hG1_sm : SmoothNear G1 (0, 0) := by
    filter_upwards [hGQ1_sm, hGK_sm] with q h1 h2; exact h1.sub h2
  have hdiff_fac : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      Q (H q, q.2) - H (Q q, q.2) = q.2.2 ^ 6 • G1 q := by
    filter_upwards [hQ1_fac, hHQ_t.eventually hQ1_fac, hGQ1_fac, hGK_fac] with q h1 h2 h3 h4
    have hKQ : K (Q q, q.2) - K q = q.2.2 • G_K q := by
      have : Q q = q.1 + q.2.2 ^ 1 • Q1 q := by rw [pow_one]; exact eq_add_of_sub_eq' h1
      rw [this]; simpa [pow_one] using h4
    have heq : Q (H q, q.2) - H (Q q, q.2) =
        q.2.2 • (Q1 (H q, q.2) - Q1 q) - q.2.2 ^ 5 • (K (Q q, q.2) - K q) := by
      have hQH : Q (H q, q.2) = H q + q.2.2 • Q1 (H q, q.2) := eq_add_of_sub_eq' h2
      have hQq : Q q = q.1 + q.2.2 • Q1 q := eq_add_of_sub_eq' h1
      rw [hQH, hQq]; simp only [H, smul_sub]; abel
    rw [heq, show Q1 (H q, q.2) - Q1 q = q.2.2 ^ 5 • G_Q1 q from h3, hKQ, smul_smul, smul_smul,
      show q.2.2 * q.2.2 ^ 5 = q.2.2 ^ 6 by ring, show q.2.2 ^ 5 * q.2.2 = q.2.2 ^ 6 by ring,
      ← smul_sub]
  have hQH_sm : SmoothNear (fun q : CState × CPar => Q (H q, q.2)) (0, 0) := by
    filter_upwards [hH_sm, hHQ_t.eventually hQ] with q h1 h2
    exact h2.comp q (h1.prodMk contDiffAt_snd)
  have hHQ_map_sm : SmoothNear (fun q : CState × CPar => H (Q q, q.2)) (0, 0) := by
    filter_upwards [hQ, hQ_t.eventually hH_sm] with q h1 h2
    exact h2.comp q (h1.prodMk contDiffAt_snd)
  obtain ⟨Diff, hDiff_sm, hDiff_fac, _⟩ := secant_general_pow (m := 6) (by omega) hHinv_sm
    hQH_sm hHQ_map_sm hG1_sm
    (by simp [H, hQ0.self_of_nhds])
    (by simp [H, hQ0.self_of_nhds])
    hdiff_fac
  refine ⟨Qnew, Diff, H, Hinv, hQnew_sm, hDiff_sm, hH_sm, hHinv_sm,
    fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · filter_upwards [hQ0, hK0, hHinv0] with p hq hk hh
    exact ⟨by simp [Qnew, H, hk, hq, hh], by simp [H, hk], hh⟩
  · filter_upwards [hQd0, hHinvd0] with q hq hh
    exact ⟨by simp [Qnew, H, hq, hh], by simp [H], hh⟩
  · filter_upwards [hHinv_pair, hQH_t.eventually hHinv_pair, hQ_t.eventually hHinv_pair, hDiff_fac] with
      q h1 h2 h3 hd
    refine ⟨h1.1, h1.2, h2.2, ?_⟩
    change Hinv (Q (H q, q.2), q.2) - Q q = q.2.2 ^ 6 • Diff q
    rw [← h3.1]; exact hd

/-- Preserving `∂_δ Q = W_w a` under a `δ⁶`-perturbation `Qnew - Q = δ⁶ Diff`. -/
lemma derivDelta_of_diff_pow6 {a : ℝ} {Q Qnew Diff : CState × CPar → CState}
    (hQd1 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), HasDerivAt (fun δ : ℝ => Q (q.1, (q.2, δ))) (W_w a q.1) 0)
    (hDiff : SmoothNear Diff (0, 0))
    (hsub : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), Qnew q - Q q = q.2.2 ^ 6 • Diff q) :
    ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      HasDerivAt (fun δ : ℝ => Qnew (q.1, (q.2, δ))) (W_w a q.1) 0 := by
  have ht3 : Tendsto (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have hc : Continuous (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) := by fun_prop
    exact hc.tendsto _
  filter_upwards [hQd1, ht3.eventually hsub.eventually_nhds, ht3.eventually hDiff] with q hd hdif hm
  have hpow : HasDerivAt (fun δ : ℝ => δ ^ 6 • Diff (q.1, (q.2, δ))) 0 0 := by
    have hd1 : HasDerivAt (fun δ : ℝ => δ ^ 6) 0 0 := by simpa using hasDerivAt_pow 6 (0 : ℝ)
    have hd2 : HasDerivAt (fun δ : ℝ => Diff (q.1, (q.2, δ))) _ 0 :=
      ((hm.comp (0 : ℝ) (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)).hasDerivAt
    have hd12 := hd1.smul hd2
    change HasDerivAt (fun δ : ℝ => δ ^ 6 • Diff (q.1, (q.2, δ))) _ 0 at hd12
    simpa using hd12
  refine ((hd.add hpow).congr_of_eventuallyEq ?_).congr_deriv (by simp)
  have hslice : Tendsto (fun δ : ℝ => (q.1, (q.2, δ))) (𝓝 0) (𝓝 (q.1, (q.2, 0))) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0
  filter_upwards [hslice.eventually hdif] with δ hδ
  exact eq_add_of_sub_eq' hδ

/-! ### Part 2: Step 2a — Linear diagonalization -/

private lemma cont_rotConj {K : CState → CState} {u : CState}
    (hK : ∀ t : ℝ, ContinuousAt K (rotS_clm t u)) :
    Continuous (fun t : ℝ => rotS_clm (-t) (K (rotS_clm t u))) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hc1 : ContinuousAt (fun s : ℝ => K (rotS_clm s u)) t :=
    ContinuousAt.comp (g := K) (f := fun s : ℝ => rotS_clm s u) (hK t) (hasDerivAt_rotS u t).continuousAt
  exact ContinuousAt.comp (g := fun q : CState × ℝ => rotS_clm q.2 q.1)
    (f := fun s : ℝ => (K (rotS_clm s u), -s))
    (contDiffAt_rotS _ (-t)).continuousAt (hc1.prodMk continuousAt_neg)

private lemma contDiffAt_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → E → ℂ} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | @insert a s ha ih =>
    have hfun : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y :=
      funext fun y => Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma W_w_smooth {a : ℝ} (ha : 0 < a) : SmoothNear (W_w a) 0 := by
  have ht : Tendsto Prod.fst (𝓝 (0 : CState)) (𝓝 (0 : ℂ)) := continuous_fst.tendsto _
  filter_upwards [ht.eventually (omegaXi_smooth ha)] with u hω
  exact (hω.comp u contDiffAt_fst).smul (J_clm.contDiff.contDiffAt.comp u contDiffAt_id)

private def c11 (L : CState →L[ℝ] CState) : ℂ := ((L (1, 0)).1 - Complex.I * (L (Complex.I, 0)).1) / 2
private def c12 (L : CState →L[ℝ] CState) : ℂ := ((L (1, 0)).1 + Complex.I * (L (Complex.I, 0)).1) / 2
private def c13 (L : CState →L[ℝ] CState) : ℂ := (L (0, 1)).1
private def c21 (L : CState →L[ℝ] CState) : ℂ := ((L (1, 0)).2 : ℂ) - Complex.I * ((L (Complex.I, 0)).2 : ℂ)
private def c22 (L : CState →L[ℝ] CState) : ℝ := (L (0, 1)).2

private lemma clm_decomp (L : CState →L[ℝ] CState) (u : CState) :
    L u = (c11 L * u.1 + c12 L * conj u.1 + c13 L * (u.2 : ℂ), (c21 L * u.1).re + c22 L * u.2) := by
  have hu : u = u.1.re • ((1 : ℂ), (0 : ℝ)) + u.1.im • (Complex.I, (0 : ℝ)) + u.2 • ((0 : ℂ), (1 : ℝ)) := by
    apply Prod.ext
    · apply Complex.ext <;> simp
    · simp
  conv_lhs => rw [hu]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  apply Prod.ext
  · apply Complex.ext <;> simp [c11, c12, c13, Complex.mul_re, Complex.mul_im] <;> ring
  · simp [c21, c22, Complex.mul_re]; ring

private lemma c12_c13_c21_zero_of_equiv {L : CState →L[ℝ] CState}
    (heq : ∀ t : ℝ, ∀ u : CState, L (rotS_clm t u) = rotS_clm t (L u)) :
    c12 L = 0 ∧ c13 L = 0 ∧ c21 L = 0 := by
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hpi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I]
    simp
  have hc13 : c13 L = 0 := by
    have h := congrArg Prod.fst (heq Real.pi (0, 1))
    simp only [rotS_clm_apply, mul_zero, hpi, neg_one_mul] at h
    have : (2 : ℂ) * (L (0, 1)).1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hc21 : c21 L = 0 := by
    have h1 := congrArg Prod.snd (heq Real.pi (1, 0))
    have h2 := congrArg Prod.snd (heq Real.pi (Complex.I, 0))
    simp only [rotS_clm_apply, hpi, neg_one_mul] at h1 h2
    have h1' : (L (1, 0)).2 = 0 := by
      have : L (-(1 : ℂ), 0) = -L (1, 0) := by
        rw [show (-(1 : ℂ), (0 : ℝ)) = -((1 : ℂ), (0 : ℝ)) by ext <;> simp, map_neg]
      rw [this] at h1; simp at h1; linarith
    have h2' : (L (Complex.I, 0)).2 = 0 := by
      have : L (-Complex.I, 0) = -L (Complex.I, 0) := by
        rw [show (-Complex.I, (0 : ℝ)) = -(Complex.I, (0 : ℝ)) by ext <;> simp, map_neg]
      rw [this] at h2; simp at h2; linarith
    simp [c21, h1', h2']
  have hc12 : c12 L = 0 := by
    have h1 := congrArg Prod.fst (heq (Real.pi / 2) (1, 0))
    simp only [rotS_clm_apply, hpi2, mul_one] at h1
    rw [show c12 L = ((L (1, 0)).1 + Complex.I * (L (Complex.I, 0)).1) / 2 from rfl, h1]
    have : Complex.I * (Complex.I * (L (1, 0)).1) = -(L (1, 0)).1 := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [this]; ring
  exact ⟨hc12, hc13, hc21⟩

private lemma fderiv_slice_zero_smooth {Q : CState × CPar → CState}
    (hQ : SmoothNear Q (0, 0)) :
    SmoothNear (fun p : CPar => fderiv ℝ (fun u : CState => Q (u, p)) 0) 0 := by
  have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  have heq : ∀ᶠ p : CPar in 𝓝 0,
      fderiv ℝ (fun u : CState => Q (u, p)) 0 = (fderiv ℝ Q (0, p)).comp (ContinuousLinearMap.inl ℝ CState CPar) := by
    filter_upwards [ht.eventually hQ] with p hp
    exact ((hp.differentiableAt (by simp)).hasFDerivAt.comp (0 : CState)
      ((hasFDerivAt_id (0 : CState)).prodMk (hasFDerivAt_const p (0 : CState)))).fderiv
  have hbase : SmoothNear (fun p : CPar => (fderiv ℝ Q (0, p)).comp (ContinuousLinearMap.inl ℝ CState CPar)) 0 := by
    filter_upwards [ht.eventually hQ] with p hp
    exact ((hp.fderiv_right (by simp)).comp p (contDiffAt_const.prodMk contDiffAt_id)).clm_comp contDiffAt_const
  exact hbase.congr heq

private lemma projP_fderiv_zero_equiv {Q : CState × CPar → CState}
    (hQ : SmoothNear Q (0, 0)) :
    ∀ᶠ p : CPar in 𝓝 0, ∀ t : ℝ, ∀ u : CState,
      fderiv ℝ (fun x : CState => projPParam Q (x, p)) 0 (rotS_clm t u) =
        rotS_clm t (fderiv ℝ (fun x : CState => projPParam Q (x, p)) 0 u) := by
  have hP_sm := projPParam_smooth hQ
  have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  filter_upwards [ht.eventually hP_sm] with p hp t u
  let f : CState → CState := fun x => projPParam Q (x, p)
  have hf_d : DifferentiableAt ℝ f 0 := (hp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hf_rot : HasFDerivAt (fun x : CState => f (rotS_clm t x))
      ((fderiv ℝ f 0).comp (rotS_clm t)) 0 := by
    have h0 : rotS_clm t (0 : CState) = 0 := map_zero _
    have h := (h0 ▸ hf_d.hasFDerivAt).comp 0 (rotS_clm t).hasFDerivAt
    rwa [h0] at h
  have hrhs : HasFDerivAt (fun x : CState => rotS_clm t (f x))
      ((rotS_clm t).comp (fderiv ℝ f 0)) 0 :=
    (rotS_clm t).hasFDerivAt.comp 0 hf_d.hasFDerivAt
  have heq : (fun x : CState => f (rotS_clm t x)) = fun x => rotS_clm t (f x) :=
    funext fun x => projP_equiv (fun y => Q (y, p)) t x
  rw [heq] at hf_rot
  exact DFunLike.congr_fun (hf_rot.unique hrhs) u

private lemma projP_fderiv_zero_of_diag {Q : CState × CPar → CState}
    (hQ : SmoothNear Q (0, 0))
    (hQ0 : ∀ᶠ p : CPar in 𝓝 0, Q (0, p) = 0)
    (hdiag : ∀ᶠ p : CPar in 𝓝 0, ∀ u : CState,
      fderiv ℝ (fun x : CState => Q (x, p)) 0 u =
        (c11 (fderiv ℝ (fun x : CState => Q (x, p)) 0) * u.1,
         c22 (fderiv ℝ (fun x : CState => Q (x, p)) 0) * u.2)) :
    ∀ᶠ p : CPar in 𝓝 0,
      fderiv ℝ (fun x : CState => projPParam Q (x, p)) 0 = fderiv ℝ (fun x : CState => Q (x, p)) 0 := by
  have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  have hP_sm := projPParam_smooth hQ
  filter_upwards [ht.eventually hQ.eventually_nhds, ht.eventually hP_sm, hQ0, hdiag] with p hQp hPp hp0 hd
  let L := fderiv ℝ (fun x : CState => Q (x, p)) 0
  have hL_comm : ∀ t : ℝ, ∀ u : CState, rotS_clm (-t) (L (rotS_clm t u)) = L u := by
    intro t u
    rw [hd (rotS_clm t u), hd u]
    apply Prod.ext
    · simp only [rotS_clm_apply]
      rw [show Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) * (c11 L * (Complex.exp (Complex.I * (t : ℂ)) * u.1)) =
        (Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ))) * (c11 L * u.1) by ring,
        ← Complex.exp_add, show Complex.I * ((-t : ℝ) : ℂ) + Complex.I * (t : ℂ) = 0 by push_cast; ring,
        Complex.exp_zero, one_mul]
    · simp [rotS_clm_apply]
  have hf_d : HasFDerivAt (fun x : CState => Q (x, p)) L 0 :=
    ((hQp.self_of_nhds.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
  have hg_d : HasFDerivAt (fun x : CState => projPParam Q (x, p))
      (fderiv ℝ (fun x : CState => projPParam Q (x, p)) 0) 0 :=
    ((hPp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
  have hrem_o : (fun x : CState => Q (x, p) - L x) =o[𝓝 (0 : CState)] fun x => x := by
    simpa [hp0] using hf_d.isLittleO
  have hsub_o : (fun x : CState => projPParam Q (x, p) - L x) =o[𝓝 (0 : CState)] fun x => x := by
    rw [Asymptotics.isLittleO_iff] at hrem_o ⊢
    intro c hc
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hrem_o hc)
    obtain ⟨rQ, hrQ, hbQ⟩ := Metric.eventually_nhds_iff.mp
      (((continuous_id.prodMk continuous_const).tendsto 0).eventually hQp)
    filter_upwards [Metric.ball_mem_nhds (0 : CState) (lt_min hr hrQ)] with x hx
    have hx_r : dist x 0 < r := (Metric.mem_ball.mp hx).trans_le (min_le_left _ _)
    have hx_rQ : dist x 0 < rQ := (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
    have hcQ : Continuous (fun t : ℝ => rotS_clm (-t) (Q (rotS_clm t x, p))) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hrt : dist (rotS_clm t x) 0 < rQ := by rwa [dist_zero_right, rotS_clm_norm, ← dist_zero_right]
      have hc1 : ContinuousAt (fun s : ℝ => Q (rotS_clm s x, p)) t :=
        ContinuousAt.comp (g := fun y : CState => Q (y, p)) (f := fun s : ℝ => rotS_clm s x)
          ((hbQ hrt).comp (rotS_clm t x) (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
          (hasDerivAt_rotS x t).continuousAt
      exact ContinuousAt.comp (g := fun q : CState × ℝ => rotS_clm q.2 q.1)
        (f := fun s : ℝ => (Q (rotS_clm s x, p), -s))
        (contDiffAt_rotS _ (-t)).continuousAt (hc1.prodMk continuousAt_neg)
    have hdiff_eq : projPParam Q (x, p) - L x =
        (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
          rotS_clm (-t) (Q (rotS_clm t x, p) - L (rotS_clm t x)) := by
      have hcon : (fun t : ℝ => rotS_clm (-t) (Q (rotS_clm t x, p) - L (rotS_clm t x))) =
          fun t : ℝ => rotS_clm (-t) (Q (rotS_clm t x, p)) - L x := by
        funext t; rw [map_sub, hL_comm t x]
      rw [hcon, intervalIntegral.integral_sub (hcQ.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
        smul_sub, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne'), one_smul]
      rfl
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [Real.pi_pos]))]
    have hle : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖rotS_clm (-t) (Q (rotS_clm t x, p) - L (rotS_clm t x))‖ ≤ c * ‖x‖ := by
      intro t _
      have hrt : dist (rotS_clm t x) 0 < r := by rwa [dist_zero_right, rotS_clm_norm, ← dist_zero_right]
      have hbd := hb hrt
      rw [rotS_clm_norm] at hbd ⊢
      exact hbd
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
    simp only [sub_zero, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at hint
    calc (2 * Real.pi)⁻¹ * _
        ≤ (2 * Real.pi)⁻¹ * (c * ‖x‖ * (2 * Real.pi)) := by gcongr
      _ = c * ‖x‖ := by field_simp [Real.pi_pos.ne']
  have hP_d : HasFDerivAt (fun x : CState => projPParam Q (x, p)) L 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hz : projPParam Q (0, p) = 0 := projP_zero hp0
    simpa [hz] using hsub_o
  exact hg_d.unique hP_d

/-- Linear diagonalization result (Lemma 5.2, Step 2a). -/
structure LinearDiagMap (K : Input → Sect) (cf : Coeff) (branch : Params → Sect) (crit : ℝ → ℝ) where
  Q₂ : CState × CPar → CState
  E₂ : CState × CPar → CState
  D₂ : CState × CPar → CState
  fromLD : CState × CPar → CState
  toLD : CState × CPar → CState
  lam : CPar → ℂ
  lam3 : CPar → ℝ
  lam1 : CPar → ℂ
  lam31 : CPar → ℝ
  smoothQ : SmoothNear Q₂ (0, 0)
  smoothE : SmoothNear E₂ (0, 0)
  smoothD : SmoothNear D₂ (0, 0)
  smoothFrom : SmoothNear fromLD (0, 0)
  smoothTo : SmoothNear toLD (0, 0)
  smoothLam : SmoothNear lam 0
  smoothLam3 : SmoothNear lam3 0
  smoothLam1 : SmoothNear lam1 0
  smoothLam31 : SmoothNear lam31 0
  lamEq : ∀ᶠ p : CPar in 𝓝 0, lam p = 1 + (p.2 : ℂ) * lam1 p
  lam3Eq : ∀ᶠ p : CPar in 𝓝 0, lam3 p = 1 + p.2 * lam31 p
  lam1Init : ∀ᶠ v : ℝ in 𝓝 0, lam1 (v, 0) = Complex.I * (√cf.a : ℂ)
  lam31Init : ∀ᶠ v : ℝ in 𝓝 0, lam31 (v, 0) = 0
  fixesZero : ∀ᶠ p : CPar in 𝓝 0, Q₂ (0, p) = 0 ∧ fromLD (0, p) = 0 ∧ toLD (0, p) = 0
  deltaZero : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
    Q₂ (q.1, (q.2, 0)) = q.1 ∧ fromLD (q.1, (q.2, 0)) = q.1 ∧ toLD (q.1, (q.2, 0)) = q.1
  derivDelta : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
    HasDerivAt (fun δ : ℝ => Q₂ (q.1, (q.2, δ))) (W_w cf.a q.1) 0
  conjugacy : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    toLD (fromLD q, q.2) = q.1 ∧ fromLD (toLD q, q.2) = q.1 ∧
    fromLD (Q₂ q, q.2) = mapW K cf branch crit (fromLD q, q.2)
  equivRem : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    Q₂ q - projPParam Q₂ q = q.2.2 ^ 6 • E₂ q
  avgDiff : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    projPParam Q₂ q - projPParam (mapW K cf branch crit) q = q.2.2 ^ 3 • D₂ q
  linearPart : ∀ᶠ p : CPar in 𝓝 0, ∀ u : CState,
    fderiv ℝ (fun x => Q₂ (x, p)) 0 u = (lam p * u.1, lam3 p * u.2)
  remVanish1 : ∀ᶠ p : CPar in 𝓝 0,
    E₂ (0, p) = 0 ∧ fderiv ℝ (fun x => E₂ (x, p)) 0 = 0

theorem linearDiagStep {K : Input → Sect} {cf : Coeff} {branch : Params → Sect} {crit : ℝ → ℝ}
    (ha : 0 < cf.a) (avg : AveragedMap K cf branch crit) :
    Nonempty (LinearDiagMap K cf branch crit) := by
  have hQ1_sm := avg.smoothQ
  have hE1_sm := avg.smoothE
  let A : CPar → (CState →L[ℝ] CState) := fun p => fderiv ℝ (fun u : CState => avg.Q₁ (u, p)) 0
  let B : CPar → (CState →L[ℝ] CState) := fun p => fderiv ℝ (fun u : CState => avg.E₁ (u, p)) 0
  have hA_sm : SmoothNear A 0 := fderiv_slice_zero_smooth hQ1_sm
  have hB_sm : SmoothNear B 0 := fderiv_slice_zero_smooth hE1_sm
  have hE1_0 : ∀ᶠ p : CPar in 𝓝 0, avg.E₁ (0, p) = 0 := by
    have hne : ∀ᶠ p : CPar in 𝓝 0, p.2 ≠ 0 → avg.E₁ (0, p) = 0 := by
      have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_const.prodMk continuous_id).tendsto 0
      filter_upwards [ht.eventually avg.equivRem, avg.fixesZero] with p hr hfz hδ
      have hp0 : projPParam avg.Q₁ (0, p) = 0 := projP_zero hfz.1
      rw [hfz.1, hp0, sub_self] at hr
      exact (smul_eq_zero.mp hr.symm).resolve_left (pow_ne_zero 6 hδ)
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp
      (hne.and (((continuous_const.prodMk continuous_id).tendsto 0).eventually hE1_sm))
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun p hp => ?_⟩
    by_cases hδ : p.2 = 0
    · have hp0 : (p.1, (0 : ℝ)) = p := by cases p; simp at hδ; subst hδ; rfl
      have hc : ContinuousAt (fun δ : ℝ => avg.E₁ (0, (p.1, δ))) 0 :=
        ContinuousAt.comp (g := avg.E₁) (f := fun δ : ℝ => ((0 : CState), (p.1, δ)))
          (hp0.symm ▸ (hb hp).2.continuousAt) (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
      have hev : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ), avg.E₁ (0, (p.1, δ)) = 0 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hp))] with δ hne' hd
        have hm : dist (p.1, δ) 0 < r := by
          rw [Prod.dist_eq] at hp ⊢
          exact max_lt ((le_max_left _ _).trans_lt hp)
            ((Metric.mem_ball.mp hd).trans_le (sub_le_self r dist_nonneg))
        exact (hb hm).1 hne'
      have h0 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      rwa [hp0] at h0
    · exact (hb hp).1 hδ
  let e12 : CPar → ℂ := fun p => c12 (B p)
  let e13 : CPar → ℂ := fun p => c13 (B p)
  let e21 : CPar → ℂ := fun p => c21 (B p)
  have he12_sm : SmoothNear e12 0 := by
    filter_upwards [hB_sm] with p hp
    unfold e12 c12
    exact (((hp.clm_apply contDiffAt_const).fst).add
      (contDiffAt_const.mul ((hp.clm_apply contDiffAt_const).fst))).div_const 2
  have he13_sm : SmoothNear e13 0 := by
    filter_upwards [hB_sm] with p hp
    exact (hp.clm_apply contDiffAt_const).fst
  have he21_sm : SmoothNear e21 0 := by
    filter_upwards [hB_sm] with p hp
    unfold e21 c21
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p (hp.clm_apply contDiffAt_const).snd).sub
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p (hp.clm_apply contDiffAt_const).snd))
  have hAB : ∀ᶠ p : CPar in 𝓝 0,
      c12 (A p) = (p.2 : ℂ) ^ 6 * e12 p ∧
      c13 (A p) = (p.2 : ℂ) ^ 6 * e13 p ∧
      c21 (A p) = (p.2 : ℂ) ^ 6 * e21 p := by
    have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have hP_sm := projPParam_smooth hQ1_sm
    filter_upwards [ht.eventually hQ1_sm, ht.eventually hP_sm, ht.eventually hE1_sm,
      ht.eventually avg.equivRem.eventually_nhds, projP_fderiv_zero_equiv hQ1_sm] with p hQp hPp hEp hreq heq
    have hsub : A p - fderiv ℝ (fun u : CState => projPParam avg.Q₁ (u, p)) 0 = p.2 ^ 6 • B p := by
      have h1 : HasFDerivAt (fun u : CState => avg.Q₁ (u, p) - projPParam avg.Q₁ (u, p))
          (A p - fderiv ℝ (fun u : CState => projPParam avg.Q₁ (u, p)) 0) 0 :=
        ((hQp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt.sub
          ((hPp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun u : CState => p.2 ^ 6 • avg.E₁ (u, p)) (p.2 ^ 6 • B p) 0 :=
        ((hEp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt.const_smul (p.2 ^ 6)
      have hev : (fun u : CState => avg.Q₁ (u, p) - projPParam avg.Q₁ (u, p)) =ᶠ[𝓝 (0 : CState)]
          fun u => p.2 ^ 6 • avg.E₁ (u, p) :=
        ((continuous_id.prodMk continuous_const).tendsto 0).eventually hreq
      exact h1.unique (h2.congr_of_eventuallyEq hev)
    have hP0 := c12_c13_c21_zero_of_equiv heq
    have happ : ∀ u : CState, A p u = fderiv ℝ (fun x : CState => projPParam avg.Q₁ (x, p)) 0 u + p.2 ^ 6 • B p u := by
      intro u; have := DFunLike.congr_fun hsub u; simp only [sub_apply] at this; exact eq_add_of_sub_eq' this
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hP0.1; unfold c12 at h0
      rw [show c12 (A p) = ((A p (1, 0)).1 + Complex.I * (A p (Complex.I, 0)).1) / 2 from rfl,
        happ (1, 0), happ (Complex.I, 0)]
      simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul, Complex.ofReal_pow, e12, c12] at h0 ⊢
      linear_combination h0
    · have h0 := hP0.2.1; unfold c13 at h0
      rw [show c13 (A p) = (A p (0, 1)).1 from rfl, happ (0, 1)]
      simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul, Complex.ofReal_pow, e13, c13] at h0 ⊢
      linear_combination h0
    · have h0 := hP0.2.2; unfold c21 at h0
      rw [show c21 (A p) = ((A p (1, 0)).2 : ℂ) - Complex.I * ((A p (Complex.I, 0)).2 : ℂ) from rfl,
        happ (1, 0), happ (Complex.I, 0)]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_pow, e21, c21] at h0 ⊢
      linear_combination h0
  -- Factor c11(A p) = 1 + δ lam1 p, c22(A p) = 1 + δ lam31 p
  have hW_d : fderiv ℝ (W_w cf.a) 0 = (√cf.a) • J_clm := by
    have hω : HasFDerivAt (fun u : CState => omegaXi cf.a u.1) (fderiv ℝ (fun u : CState => omegaXi cf.a u.1) 0) 0 :=
      ((ContDiffAt.comp (g := omegaXi cf.a) (f := Prod.fst) (0 : CState)
        (omegaXi_smooth ha).atBase contDiffAt_fst).differentiableAt (by simp)).hasFDerivAt
    have hsm := hω.smul J_clm.hasFDerivAt
    change HasFDerivAt (W_w cf.a) _ 0 at hsm
    rw [hsm.fderiv]
    ext u <;> simp [omegaXi_zero ha, J_clm_apply]
  have hlam_fac : ∃ (lam1 : CPar → ℂ) (lam31 : CPar → ℝ),
      SmoothNear lam1 0 ∧ SmoothNear lam31 0 ∧
      (∀ᶠ p : CPar in 𝓝 0, c11 (A p) = 1 + (p.2 : ℂ) * lam1 p ∧ c22 (A p) = 1 + p.2 * lam31 p) ∧
      (∀ᶠ v : ℝ in 𝓝 0, lam1 (v, 0) = Complex.I * (√cf.a : ℂ) ∧ lam31 (v, 0) = 0) := by
    have hA_d0 : ∀ᶠ v : ℝ in 𝓝 0, A (v, 0) = ContinuousLinearMap.id ℝ CState := by
      have ht : Tendsto (fun v : ℝ => ((0 : CState), v)) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_const.prodMk continuous_id).tendsto 0
      filter_upwards [ht.eventually (avg.deltaZero.mono fun _ h => h.1).eventually_nhds] with v hv
      have hev : (fun u : CState => avg.Q₁ (u, (v, 0))) =ᶠ[𝓝 (0 : CState)] id :=
        ((continuous_id.prodMk continuous_const).tendsto 0).eventually hv
      exact (hasFDerivAt_id (0 : CState) |>.congr_of_eventuallyEq hev).fderiv
    have hA_d1 : ∀ᶠ v : ℝ in 𝓝 0,
        fderiv ℝ A (v, 0) (0, 1) = (√cf.a) • J_clm := by
      obtain ⟨Q1_1, hQ11_sm, hQ11_fac, hQ11_val⟩ := smoothDiv_delta
        (hQ1_sm.mono fun _ h => h.sub contDiffAt_fst)
        (by filter_upwards [avg.deltaZero] with q hq; simp [hq.1])
      have hQ11_d0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), Q1_1 (q.1, (q.2, 0)) = W_w cf.a q.1 := by
        filter_upwards [hQ11_val, avg.derivDelta,
          ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto (0, 0)).eventually hQ1_sm]
          with q hv hd hqsm
        rw [hv]
        have h1 : HasDerivAt (fun δ : ℝ => avg.Q₁ (q.1, (q.2, δ)) - q.1) (W_w cf.a q.1) 0 := by
          simpa using hd.sub_const q.1
        have h2 : HasDerivAt (fun δ : ℝ => avg.Q₁ (q.1, (q.2, δ)) - q.1)
            (fderiv ℝ (fun x : (CState × ℝ) × ℝ => avg.Q₁ (x.1.1, (x.1.2, x.2)) - x.1.1) ((q.1, q.2), 0) (0, 1)) 0 := by
          have hfd : DifferentiableAt ℝ (fun x : (CState × ℝ) × ℝ => avg.Q₁ (x.1.1, (x.1.2, x.2)) - x.1.1) ((q.1, q.2), 0) :=
            ((hqsm.comp ((q.1, q.2), 0) (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))).sub
              contDiffAt_fst.fst).differentiableAt (by simp)
          exact hfd.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 (q.1, q.2)).prodMk (hasDerivAt_id 0))
        exact h2.unique h1
      have ht_p : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_const.prodMk continuous_id).tendsto 0
      have hA_eq : ∀ᶠ p : CPar in 𝓝 0,
          A p = ContinuousLinearMap.id ℝ CState + p.2 • fderiv ℝ (fun u : CState => Q1_1 (u, p)) 0 := by
        filter_upwards [ht_p.eventually hQ1_sm, ht_p.eventually hQ11_sm, ht_p.eventually hQ11_fac.eventually_nhds]
          with p hQp h1p hfp
        have h1 : HasFDerivAt (fun u : CState => avg.Q₁ (u, p)) (A p) 0 :=
          ((hQp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
        have h2 : HasFDerivAt (fun u : CState => u + p.2 • Q1_1 (u, p))
            (ContinuousLinearMap.id ℝ CState + p.2 • fderiv ℝ (fun u : CState => Q1_1 (u, p)) 0) 0 :=
          (hasFDerivAt_id (0 : CState)).add
            (((h1p.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt.const_smul p.2)
        have hev : (fun u : CState => avg.Q₁ (u, p)) =ᶠ[𝓝 (0 : CState)] fun u => u + p.2 • Q1_1 (u, p) :=
          (((continuous_id.prodMk continuous_const).tendsto 0).eventually hfp).mono fun u hu => eq_add_of_sub_eq' hu
        exact h1.unique (h2.congr_of_eventuallyEq hev)
      have hB1_sm := fderiv_slice_zero_smooth hQ11_sm
      have ht_v : Tendsto (fun v : ℝ => (v, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
        (continuous_id.prodMk continuous_const).tendsto 0
      have ht_v3 : Tendsto (fun v : ℝ => ((0 : CState), v)) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_const.prodMk continuous_id).tendsto 0
      filter_upwards [ht_v.eventually hA_eq.eventually_nhds, ht_v.eventually hB1_sm,
        ht_v.eventually hA_sm, ht_v3.eventually hQ11_d0.eventually_nhds] with v hAe hBs hAs hd0
      have hd1 : HasDerivAt (fun δ : ℝ => A (v, δ)) (fderiv ℝ A (v, 0) (0, 1)) 0 :=
        (hAs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const 0 v).prodMk (hasDerivAt_id 0))
      have hd2 : HasDerivAt (fun δ : ℝ => ContinuousLinearMap.id ℝ CState + δ • fderiv ℝ (fun u => Q1_1 (u, (v, δ))) 0)
          (fderiv ℝ (fun u => Q1_1 (u, (v, 0))) 0) 0 := by
        have hb : HasDerivAt (fun δ : ℝ => fderiv ℝ (fun u => Q1_1 (u, (v, δ))) 0) _ 0 :=
          ((hBs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
            ((hasDerivAt_const 0 v).prodMk (hasDerivAt_id 0)))
        have hsm := (hasDerivAt_id (0 : ℝ)).smul hb
        change HasDerivAt (fun δ : ℝ => δ • fderiv ℝ (fun u => Q1_1 (u, (v, δ))) 0) _ 0 at hsm
        exact (hsm.const_add (ContinuousLinearMap.id ℝ CState)).congr_deriv (by simp)
      have hev_δ : (fun δ : ℝ => A (v, δ)) =ᶠ[𝓝 (0 : ℝ)]
          fun δ => ContinuousLinearMap.id ℝ CState + δ • fderiv ℝ (fun u => Q1_1 (u, (v, δ))) 0 :=
        ((continuous_const.prodMk continuous_id).tendsto 0).eventually hAe
      have hW_ev : (fun u : CState => Q1_1 (u, (v, 0))) =ᶠ[𝓝 (0 : CState)] W_w cf.a :=
        ((continuous_id.prodMk continuous_const).tendsto 0).eventually hd0
      rw [hd1.unique (hd2.congr_of_eventuallyEq hev_δ), hW_ev.fderiv_eq, hW_d]
    let f1 : CPar → ℂ := fun p => c11 (A p) - 1
    let f2 : CPar → ℝ := fun p => c22 (A p) - 1
    have hf1_sm : SmoothNear f1 0 := by
      filter_upwards [hA_sm] with p hp
      unfold f1 c11
      exact ((((hp.clm_apply contDiffAt_const).fst).sub
        (contDiffAt_const.mul ((hp.clm_apply contDiffAt_const).fst))).div_const 2).sub contDiffAt_const
    have hf2_sm : SmoothNear f2 0 := by
      filter_upwards [hA_sm] with p hp
      exact ((hp.clm_apply contDiffAt_const).snd).sub contDiffAt_const
    obtain ⟨h1_sm, h1_fac, h1_val⟩ := smoothDiv hf1_sm (hA_d0.mono fun v hv => by simp [f1, c11, hv])
    obtain ⟨h2_sm, h2_fac, h2_val⟩ := smoothDiv hf2_sm (hA_d0.mono fun v hv => by simp [f2, c22, hv])
    refine ⟨hadamardDiv f1, hadamardDiv f2, h1_sm, h2_sm, ?_, ?_⟩
    · filter_upwards [h1_fac, h2_fac] with p hp1 hp2
      refine ⟨?_, ?_⟩
      · have : c11 (A p) - 1 = (p.2 : ℂ) * hadamardDiv f1 p := by
          simpa [f1, Complex.real_smul] using hp1
        linear_combination this
      · have : c22 (A p) - 1 = p.2 * hadamardDiv f2 p := by simpa [f2, smul_eq_mul] using hp2
        linarith
    · have ht_v : Tendsto (fun v : ℝ => (v, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
        (continuous_id.prodMk continuous_const).tendsto 0
      filter_upwards [h1_val, h2_val, hA_d1, ht_v.eventually hA_sm, ht_v.eventually hf1_sm, ht_v.eventually hf2_sm]
        with v hv1 hv2 hd1 hAs hf1s hf2s
      have hAd : HasDerivAt (fun δ : ℝ => A (v, δ)) ((√cf.a) • J_clm) 0 := by
        have h := (hAs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const 0 v).prodMk (hasDerivAt_id 0))
        rwa [hd1] at h
      have hf1d : HasDerivAt (fun δ : ℝ => f1 (v, δ)) (Complex.I * (√cf.a : ℂ)) 0 := by
        have ha1 := (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0
          ((ContinuousLinearMap.apply ℝ CState ((1 : ℂ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 hAd)
        have ha2 := (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0
          ((ContinuousLinearMap.apply ℝ CState (Complex.I, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 hAd)
        exact (((ha1.sub (ha2.const_mul Complex.I)).div_const 2).sub_const 1).congr_deriv (by
          simp only [smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.apply_apply,
            J_clm_apply, Prod.smul_fst, Complex.real_smul, mul_one]
          rw [Complex.I_mul_I]; ring)
      have hf2d : HasDerivAt (fun δ : ℝ => f2 (v, δ)) 0 0 := by
        have ha := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0
          ((ContinuousLinearMap.apply ℝ CState ((0 : ℂ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 hAd)
        exact (ha.sub_const 1).congr_deriv (by simp [J_clm_apply])
      have hs1 : fderiv ℝ f1 (v, 0) (0, 1) = Complex.I * (√cf.a : ℂ) :=
        ((hf1s.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const 0 v).prodMk (hasDerivAt_id 0))).unique hf1d
      have hs2 : fderiv ℝ f2 (v, 0) (0, 1) = 0 :=
        ((hf2s.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const 0 v).prodMk (hasDerivAt_id 0))).unique hf2d
      exact ⟨hv1.trans hs1, hv2.trans hs2⟩
  obtain ⟨lam1, lam31, hlam1_sm, hlam31_sm, hlam_eq, hlam_init⟩ := hlam_fac
  -- 5-equation implicit function system for x = (m12, m13, m21, d1, d2)
  let X := ℂ × ℂ × ℂ × ℂ × ℝ
  let F : CPar × X → X := fun ⟨p, m12, m13, m21, d1, d2⟩ =>
    let δ := (p.2 : ℂ)
    (-d1 + δ ^ 5 * (e12 p * conj m12 + (e13 p / 2) * m21),
     m12 * (lam1 p - conj (lam1 p)) + e12 p + δ ^ 5 * ((e13 p / 2) * conj m21 - m12 * conj d1),
     m13 * (lam1 p - (lam31 p : ℂ)) + e13 p + δ ^ 5 * (e12 p * conj m13 - m13 * (d2 : ℂ)),
     m21 * ((lam31 p : ℂ) - lam1 p) + e21 p + δ ^ 5 * (conj (e21 p * m12) - m21 * d1),
     -d2 + p.2 ^ 5 * (e21 p * m13).re)
  have hsqa_ne : (√cf.a : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ha).ne'
  have hI_sqa_ne : Complex.I * (√cf.a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hsqa_ne
  let x₀ : X := (-e12 0 / (2 * Complex.I * (√cf.a : ℂ)),
                 -e13 0 / (Complex.I * (√cf.a : ℂ)),
                 e21 0 / (Complex.I * (√cf.a : ℂ)), 0, 0)
  have hF_sm : SmoothNear F (0, x₀) := by
    have hconj : ContDiff ℝ ∞ (fun z : ℂ => conj z) := Complex.conjCLE.contDiff
    have htp : Tendsto Prod.fst (𝓝 ((0 : CPar), x₀)) (𝓝 0) := continuous_fst.tendsto _
    filter_upwards [htp.eventually he12_sm, htp.eventually he13_sm, htp.eventually he21_sm,
      htp.eventually hlam1_sm, htp.eventually hlam31_sm] with ⟨p, x⟩ h12 h13 h21 hl1 hl31
    have hδc : ContDiffAt ℝ ∞ (fun q : CPar × X => (q.1.2 : ℂ)) (p, x) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (p, x) contDiffAt_fst.snd
    have hc12 := h12.comp (p, x) contDiffAt_fst
    have hc13 := h13.comp (p, x) contDiffAt_fst
    have hc21 := h21.comp (p, x) contDiffAt_fst
    have hcl1 := hl1.comp (p, x) contDiffAt_fst
    have hcl31 := hl31.comp (p, x) contDiffAt_fst
    have hcl31c : ContDiffAt ℝ ∞ (fun q : CPar × X => (lam31 q.1 : ℂ)) (p, x) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (p, x) hcl31
    have hsnd : ContDiffAt ℝ ∞ (fun q : CPar × X => q.2) (p, x) := contDiffAt_snd
    have hm12 := hsnd.fst
    have hm13 := hsnd.snd.fst
    have hm21 := hsnd.snd.snd.fst
    have hd1 := hsnd.snd.snd.snd.fst
    have hd2 := hsnd.snd.snd.snd.snd
    have hd2c : ContDiffAt ℝ ∞ (fun q : CPar × X => (q.2.2.2.2.2 : ℂ)) (p, x) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (p, x) hd2
    have hF1 := hd1.neg.add ((hδc.pow 5).mul ((hc12.mul (hconj.contDiffAt.comp _ hm12)).add ((hc13.div_const 2).mul hm21)))
    have hF2 := ((hm12.mul (hcl1.sub (hconj.contDiffAt.comp _ hcl1))).add hc12).add
      ((hδc.pow 5).mul (((hc13.div_const 2).mul (hconj.contDiffAt.comp _ hm21)).sub (hm12.mul (hconj.contDiffAt.comp _ hd1))))
    have hF3 := ((hm13.mul (hcl1.sub hcl31c)).add hc13).add
      ((hδc.pow 5).mul ((hc12.mul (hconj.contDiffAt.comp _ hm13)).sub (hm13.mul hd2c)))
    have hF4 := ((hm21.mul (hcl31c.sub hcl1)).add hc21).add
      ((hδc.pow 5).mul ((hconj.contDiffAt.comp _ (hc21.mul hm12)).sub (hm21.mul hd1)))
    have hF5 := hd2.neg.add ((contDiffAt_fst.snd.pow 5).mul (Complex.reCLM.contDiff.contDiffAt.comp _ (hc21.mul hm13)))
    exact hF1.prodMk (hF2.prodMk (hF3.prodMk (hF4.prodMk hF5)))
  have hl1_0 : lam1 0 = Complex.I * (√cf.a : ℂ) := (hlam_init.self_of_nhds).1
  have hl31_0 : lam31 0 = 0 := (hlam_init.self_of_nhds).2
  have hF0 : F (0, x₀) = 0 := by
    have hconj_l1 : conj (Complex.I * (√cf.a : ℂ)) = -(Complex.I * (√cf.a : ℂ)) := by
      simp [Complex.conj_ofReal]
    have hval : F (0, x₀) = (0, 0, 0, 0, 0) := by
      simp only [F, x₀, Prod.fst_zero, Prod.snd_zero, Complex.ofReal_zero, zero_pow (by norm_num : 5 ≠ 0),
        zero_mul, add_zero, neg_zero, hl1_0, hl31_0, hconj_l1, sub_neg_eq_add, sub_zero, zero_sub]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
      · have h2 : (2 : ℂ) * Complex.I * (√cf.a : ℂ) ≠ 0 := by
          rw [mul_assoc]; exact mul_ne_zero two_ne_zero hI_sqa_ne
        field_simp [h2]; ring
      · field_simp [hI_sqa_ne]; ring
      · field_simp [hI_sqa_ne]; ring
    exact hval
  have hF_inv : (fderiv ℝ F (0, x₀) ∘L ContinuousLinearMap.inr ℝ CPar X).IsInvertible := by
    let D : X →L[ℝ] X :=
      let p1 := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ × ℂ × ℝ)
      let p2 := (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ × ℝ))
      let p3 := (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℝ)).comp ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ × ℝ)))
      let p4 := (ContinuousLinearMap.fst ℝ ℂ ℝ).comp ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℝ)).comp ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ × ℝ))))
      let p5 := (ContinuousLinearMap.snd ℝ ℂ ℝ).comp ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℝ)).comp ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ × ℝ))))
      (-p4).prod (((((2 * Complex.I * (√cf.a : ℂ)) • ContinuousLinearMap.id ℝ ℂ).comp p1)).prod
        ((((Complex.I * (√cf.a : ℂ)) • ContinuousLinearMap.id ℝ ℂ).comp p2).prod
          ((((-(Complex.I * (√cf.a : ℂ))) • ContinuousLinearMap.id ℝ ℂ).comp p3).prod (-p5))))
    have hd_slice : HasFDerivAt (fun x : X => F (0, x)) D x₀ := by
      have hconj_l1 : conj (Complex.I * (√cf.a : ℂ)) = -(Complex.I * (√cf.a : ℂ)) := by
        simp [Complex.conj_ofReal]
      have hD_app : ∀ x : X, D x =
          (-x.2.2.2.1,
           (2 * Complex.I * (√cf.a : ℂ)) * x.1,
           (Complex.I * (√cf.a : ℂ)) * x.2.1,
           -(Complex.I * (√cf.a : ℂ)) * x.2.2.1,
           -x.2.2.2.2) := fun _ => rfl
      have hfx : (fun x : X => F (0, x)) = fun x => D x + (0, e12 0, e13 0, e21 0, 0) := by
        funext ⟨m12, m13, m21, d1, d2⟩
        rw [hD_app (m12, m13, m21, d1, d2)]
        change (F ((0 : CPar), (m12, m13, m21, d1, d2))) =
          (-d1, (2 * Complex.I * (√cf.a : ℂ)) * m12, (Complex.I * (√cf.a : ℂ)) * m13,
            -(Complex.I * (√cf.a : ℂ)) * m21, -d2) + ((0 : ℂ), e12 0, e13 0, e21 0, (0 : ℝ))
        dsimp only [F]
        simp only [Prod.fst_zero, Prod.snd_zero, Complex.ofReal_zero, zero_pow (by norm_num : 5 ≠ 0),
          zero_mul, add_zero, neg_zero, hl1_0, hl31_0, hconj_l1, sub_neg_eq_add, sub_zero, zero_sub,
          Prod.mk_add_mk]
        refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))
      rw [hfx]
      exact (D.hasFDerivAt.add (hasFDerivAt_const ((0 : ℂ), e12 0, e13 0, e21 0, (0 : ℝ)) x₀)).congr_fderiv (by simp)
    have hcomp : HasFDerivAt (fun x : X => F (0, x))
        (fderiv ℝ F (0, x₀) ∘L ContinuousLinearMap.inr ℝ CPar X) x₀ :=
      (hF_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp x₀
        ((hasFDerivAt_const (0 : CPar) x₀).prodMk (hasFDerivAt_id x₀))
    have heq := hcomp.unique hd_slice
    rw [heq]
    apply invertible_of_ker
    rintro ⟨dm12, dm13, dm21, dd1, dd2⟩ hv
    simp only [D, ContinuousLinearMap.prod_apply, neg_apply,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at hv
    have h1 : -dd1 = 0 := congrArg Prod.fst hv
    have h2 : (2 * Complex.I * (√cf.a : ℂ)) * dm12 = 0 := congrArg (fun x : X => x.2.1) hv
    have h3 : (Complex.I * (√cf.a : ℂ)) * dm13 = 0 := congrArg (fun x : X => x.2.2.1) hv
    have h4 : -(Complex.I * (√cf.a : ℂ)) * dm21 = 0 := congrArg (fun x : X => x.2.2.2.1) hv
    have h5 : -dd2 = 0 := congrArg (fun x : X => x.2.2.2.2) hv
    have h2_ne : (2 * Complex.I * (√cf.a : ℂ)) ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero two_ne_zero hI_sqa_ne
    have hd1_0 : dd1 = 0 := neg_eq_zero.mp h1
    have hd2_0 : dd2 = 0 := neg_eq_zero.mp h5
    have h2_0 : dm12 = 0 := (mul_eq_zero.mp h2).resolve_left h2_ne
    have h3_0 : dm13 = 0 := (mul_eq_zero.mp h3).resolve_left hI_sqa_ne
    have h4_0 : dm21 = 0 := (mul_eq_zero.mp h4).resolve_left (neg_ne_zero.mpr hI_sqa_ne)
    subst hd1_0; subst hd2_0; subst h2_0; subst h3_0; subst h4_0; rfl
  obtain ⟨sol, hsol⟩ := implicit_near hF_sm hF0 hF_inv
  let m12 : CPar → ℂ := fun p => (sol p).1
  let m13 : CPar → ℂ := fun p => (sol p).2.1
  let m21 : CPar → ℂ := fun p => (sol p).2.2.1
  let d1 : CPar → ℂ := fun p => (sol p).2.2.2.1
  let d2 : CPar → ℝ := fun p => (sol p).2.2.2.2
  let K_lin : CState × CPar → CState := fun q =>
    (m12 q.2 * conj q.1.1 + m13 q.2 * (q.1.2 : ℂ), (m21 q.2 * q.1.1).re)
  have hK_sm : SmoothNear K_lin (0, 0) := by
    have hconj : ContDiff ℝ ∞ (fun z : ℂ => conj z) := Complex.conjCLE.contDiff
    have ht : Tendsto Prod.snd (𝓝 ((0 : CState), (0 : CPar))) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [ht.eventually hsol.smooth] with q hq
    have hm12 := hq.fst.comp q contDiffAt_snd
    have hm13 := hq.snd.fst.comp q contDiffAt_snd
    have hm21 := hq.snd.snd.fst.comp q contDiffAt_snd
    exact ((hm12.mul (hconj.contDiffAt.comp q contDiffAt_fst.fst)).add
      (hm13.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q contDiffAt_fst.snd))).prodMk
      (Complex.reCLM.contDiff.contDiffAt.comp q (hm21.mul contDiffAt_fst.fst))
  have hK0 : ∀ᶠ p : CPar in 𝓝 0, K_lin (0, p) = 0 :=
    Eventually.of_forall fun p => by simp [K_lin]
  obtain ⟨Q₂, Diff, T, Tinv, hQ2_sm, hDiff_sm, hT_sm, hTinv_sm, hT_def, hQ2_def, hQ2_z, hQ2_d0, hQ2_c⟩ :=
    conj_diff_pow6 hQ1_sm (avg.fixesZero.mono fun _ h => h.1)
      (avg.deltaZero.mono fun _ h => h.1) hK_sm hK0
  let lam : CPar → ℂ := fun p => c11 (A p) + (p.2 : ℂ) ^ 6 * d1 p
  let lam3 : CPar → ℝ := fun p => c22 (A p) + p.2 ^ 6 * d2 p
  let lam1' : CPar → ℂ := fun p => lam1 p + (p.2 : ℂ) ^ 5 * d1 p
  let lam31' : CPar → ℝ := fun p => lam31 p + p.2 ^ 5 * d2 p
  have hlam_eq' : ∀ᶠ p : CPar in 𝓝 0, lam p = 1 + (p.2 : ℂ) * lam1' p := by
    filter_upwards [hlam_eq] with p hp; simp only [lam, lam1', hp.1]; ring
  have hlam3_eq' : ∀ᶠ p : CPar in 𝓝 0, lam3 p = 1 + p.2 * lam31' p := by
    filter_upwards [hlam_eq] with p hp; simp only [lam3, lam31', hp.2]; ring
  have hlam1'_sm : SmoothNear lam1' 0 := by
    filter_upwards [hlam1_sm, hsol.smooth] with p h1 h2
    exact h1.add (((Complex.ofRealCLM.contDiff.contDiffAt.comp p contDiffAt_snd).pow 5).mul h2.snd.snd.snd.fst)
  have hlam31'_sm : SmoothNear lam31' 0 := by
    filter_upwards [hlam31_sm, hsol.smooth] with p h1 h2
    exact h1.add ((contDiffAt_snd.pow 5).mul h2.snd.snd.snd.snd)
  have hlam_sm : SmoothNear lam 0 := by
    have hbase : SmoothNear (fun p : CPar => 1 + (p.2 : ℂ) * lam1' p) 0 := by
      filter_upwards [hlam1'_sm] with p hp
      exact contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp p contDiffAt_snd).mul hp)
    exact hbase.congr hlam_eq'
  have hlam3_sm : SmoothNear lam3 0 := by
    have hbase : SmoothNear (fun p : CPar => 1 + p.2 * lam31' p) 0 := by
      filter_upwards [hlam31'_sm] with p hp
      exact contDiffAt_const.add (contDiffAt_snd.mul hp)
    exact hbase.congr hlam3_eq'
  -- Exact matrix identity: A(p)(T(u, p)) = T((lam p * u.1, lam3 p * u.2), p)
  have hAT : ∀ᶠ p : CPar in 𝓝 0, ∀ u : CState,
      A p (T (u, p)) = T ((lam p * u.1, lam3 p * u.2), p) := by
    filter_upwards [hsol.solves, hAB, hlam_eq] with p hsp hab hl u
    have hF1 : -d1 p + (p.2 : ℂ) ^ 5 * (e12 p * conj (m12 p) + (e13 p / 2) * m21 p) = 0 := congrArg Prod.fst hsp
    have hF2 : m12 p * (lam1 p - conj (lam1 p)) + e12 p + (p.2 : ℂ) ^ 5 * ((e13 p / 2) * conj (m21 p) - m12 p * conj (d1 p)) = 0 :=
      congrArg (fun x : X => x.2.1) hsp
    have hF3 : m13 p * (lam1 p - (lam31 p : ℂ)) + e13 p + (p.2 : ℂ) ^ 5 * (e12 p * conj (m13 p) - m13 p * (d2 p : ℂ)) = 0 :=
      congrArg (fun x : X => x.2.2.1) hsp
    have hF4 : m21 p * ((lam31 p : ℂ) - lam1 p) + e21 p + (p.2 : ℂ) ^ 5 * (conj (e21 p * m12 p) - m21 p * d1 p) = 0 :=
      congrArg (fun x : X => x.2.2.2.1) hsp
    have hF5 : -d2 p + p.2 ^ 5 * (e21 p * m13 p).re = 0 := congrArg (fun x : X => x.2.2.2.2) hsp
    have hre_c : ∀ z : ℂ, ((z.re : ℝ) : ℂ) = (z + conj z) / 2 := fun z => by
      apply Complex.ext <;> simp <;> ring
    have hre_conj : ∀ x y : ℂ, (x * conj y).re = (conj x * y).re := fun x y => by
      simp [Complex.mul_re]
    have hT_eq : ∀ v : CState, T (v, p) =
        (v.1 + (p.2 : ℂ) ^ 5 * (m12 p * conj v.1 + m13 p * (v.2 : ℂ)),
         v.2 + p.2 ^ 5 * (m21 p * v.1).re) := fun v => by
      rw [hT_def (v, p)]
      apply Prod.ext <;> simp [K_lin, Complex.real_smul]; ring
    rw [clm_decomp (A p), hT_eq u, hT_eq (lam p * u.1, lam3 p * u.2)]
    apply Prod.ext
    · dsimp only
      rw [hab.1, hab.2.1]
      change c11 (A p) * (u.1 + (p.2 : ℂ) ^ 5 * (m12 p * conj u.1 + m13 p * (u.2 : ℂ))) +
        (p.2 : ℂ) ^ 6 * e12 p * conj (u.1 + (p.2 : ℂ) ^ 5 * (m12 p * conj u.1 + m13 p * (u.2 : ℂ))) +
        (p.2 : ℂ) ^ 6 * e13 p * ((u.2 + p.2 ^ 5 * (m21 p * u.1).re : ℝ) : ℂ) =
        lam p * u.1 + (p.2 : ℂ) ^ 5 * (m12 p * conj (lam p * u.1) + m13 p * ((lam3 p * u.2 : ℝ) : ℂ))
      have hre_c' : ∀ z : ℂ, ((z.re : ℝ) : ℂ) = (z + conj z) / 2 := hre_c
      simp only [lam, lam3, map_add, map_mul, map_pow, map_one, Complex.conj_ofReal, Complex.conj_conj,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, hre_c', hl.1, hl.2]
      push_cast
      linear_combination (p.2 : ℂ) ^ 6 * u.1 * hF1 + (p.2 : ℂ) ^ 6 * conj u.1 * hF2 +
        (p.2 : ℂ) ^ 6 * (u.2 : ℂ) * hF3
    · dsimp only
      rw [hab.2.2]
      set δ : ℝ := p.2
      have hlhs : ((δ : ℂ) ^ 6 * e21 p * (u.1 + (δ : ℂ) ^ 5 * (m12 p * conj u.1 + m13 p * (u.2 : ℂ)))).re =
          δ ^ 6 * (e21 p * u.1).re + δ ^ 11 * (conj (e21 p * m12 p) * u.1).re +
          δ ^ 11 * (e21 p * m13 p).re * u.2 := by
        rw [show (δ : ℂ) ^ 6 * e21 p * (u.1 + (δ : ℂ) ^ 5 * (m12 p * conj u.1 + m13 p * (u.2 : ℂ))) =
          ((δ ^ 6 : ℝ) : ℂ) * (e21 p * u.1) + ((δ ^ 11 : ℝ) : ℂ) * (e21 p * m12 p * conj u.1) +
          ((δ ^ 11 : ℝ) : ℂ) * ((e21 p * m13 p) * (u.2 : ℂ)) by push_cast; ring]
        rw [Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          Complex.re_ofReal_mul, hre_conj (e21 p * m12 p) u.1]
        have hu2 : ((e21 p * m13 p) * (u.2 : ℂ)).re = (e21 p * m13 p).re * u.2 := by
          rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
        rw [hu2]; ring
      have hrhs1 : (m21 p * (lam p * u.1)).re =
          (m21 p * u.1).re + δ * (m21 p * lam1 p * u.1).re + δ ^ 6 * (m21 p * d1 p * u.1).re := by
        rw [show m21 p * (lam p * u.1) = m21 p * u.1 + (δ : ℂ) * (m21 p * lam1 p * u.1) +
          ((δ ^ 6 : ℝ) : ℂ) * (m21 p * d1 p * u.1) by simp only [lam, hl.1]; push_cast; ring]
        simp only [Complex.add_re, Complex.re_ofReal_mul]
      have hreF4 : (m21 p * (lam31 p : ℂ) * u.1).re - (m21 p * lam1 p * u.1).re + (e21 p * u.1).re +
          δ ^ 5 * (conj (e21 p * m12 p) * u.1).re - δ ^ 5 * (m21 p * d1 p * u.1).re = 0 := by
        have h := congrArg (fun z : ℂ => (z * u.1).re) hF4
        rw [show (m21 p * ((lam31 p : ℂ) - lam1 p) + e21 p +
            (δ : ℂ) ^ 5 * (conj (e21 p * m12 p) - m21 p * d1 p)) * u.1 =
            m21 p * (lam31 p : ℂ) * u.1 - m21 p * lam1 p * u.1 + e21 p * u.1 +
            ((δ ^ 5 : ℝ) : ℂ) * (conj (e21 p * m12 p) * u.1) -
            ((δ ^ 5 : ℝ) : ℂ) * (m21 p * d1 p * u.1) by push_cast; ring] at h
        simpa only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, zero_mul, Complex.zero_re] using h
      have hreL3 : (m21 p * (lam31 p : ℂ) * u.1).re = lam31 p * (m21 p * u.1).re := by
        rw [show m21 p * (lam31 p : ℂ) * u.1 = ((lam31 p : ℝ) : ℂ) * (m21 p * u.1) by ring,
          Complex.re_ofReal_mul]
      rw [hreL3] at hreF4
      have hlam3_eq : lam3 p = 1 + δ * lam31 p + δ ^ 6 * d2 p := by simp [lam3, hl.2, δ]
      have hc22 : c22 (A p) = 1 + δ * lam31 p := hl.2
      rw [hlhs, hc22, hlam3_eq, hrhs1]
      linear_combination δ ^ 6 * hreF4 + δ ^ 6 * u.2 * hF5
  -- Compute D_u Q₂(0, p)(w, Z) = (lam p * w, lam3 p * Z)
  have hlin2 : ∀ᶠ p : CPar in 𝓝 0, ∀ u : CState,
      fderiv ℝ (fun x => Q₂ (x, p)) 0 u = (lam p * u.1, lam3 p * u.2) := by
    have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    filter_upwards [ht.eventually hQ1_sm, ht.eventually hT_sm, ht.eventually hTinv_sm,
      ht.eventually hQ2_c.eventually_nhds, hQ2_z, avg.fixesZero, hAT] with p hQ1p hTp hTip hcp hzp hfzp hATp u
    have hT_lin : ∀ v : CState, T (v, p) = fderiv ℝ (fun x => T (x, p)) 0 v := by
      intro v
      have hf_lin : HasFDerivAt (fun x : CState => T (x, p))
          (ContinuousLinearMap.id ℝ CState + (p.2 ^ 5 : ℝ) •
            (((m12 p • Complex.conjCLE.toContinuousLinearMap).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
              ((m13 p • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℂ ℝ))).prod
              ((Complex.reCLM.comp (m21 p • ContinuousLinearMap.id ℝ ℂ)).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)))) 0 := by
        have hid : HasFDerivAt (id : CState → CState) (ContinuousLinearMap.id ℝ CState) 0 := hasFDerivAt_id (0 : CState)
        have hf1 := ((m12 p • Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp 0 hid.fst).add
          ((m13 p • Complex.ofRealCLM).hasFDerivAt.comp 0 hid.snd)
        have hf2 := Complex.reCLM.hasFDerivAt.comp 0
          ((m21 p • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.comp 0 hid.fst)
        exact (hid.add ((hf1.prodMk hf2).const_smul (p.2 ^ 5 : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by dsimp only; rw [hT_def (x, p)]; simp [K_lin, Complex.real_smul])
      rw [hf_lin.fderiv, hT_def (v, p)]
      simp [K_lin, Complex.real_smul]
    have hTd : HasFDerivAt (fun x => T (x, p)) (fderiv ℝ (fun x => T (x, p)) 0) 0 :=
      ((hTp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
    have hTid : HasFDerivAt (fun x => Tinv (x, p)) (fderiv ℝ (fun x => Tinv (x, p)) 0) 0 :=
      ((hTip.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
    have hQ1d : HasFDerivAt (fun x => avg.Q₁ (x, p)) (A p) 0 :=
      ((hQ1p.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
    have hinv_id : ∀ v : CState, fderiv ℝ (fun x => Tinv (x, p)) 0 (T (v, p)) = v := by
      intro v
      have hev : (fun x : CState => Tinv (T (x, p), p)) =ᶠ[𝓝 (0 : CState)] id :=
        (((continuous_id.prodMk continuous_const).tendsto 0).eventually hcp).mono fun x hx => hx.1
      have hT0 : T (0, p) = 0 := hzp.2.1
      have hc := (hT0 ▸ hTid).comp 0 hTd
      have heq := hc.unique ((hasFDerivAt_id (0 : CState)).congr_of_eventuallyEq hev)
      have := DFunLike.congr_fun heq v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      rwa [← hT_lin v, hT0] at this
    have hQ2_eq : (fun x : CState => Q₂ (x, p)) =
        (fun x => Tinv (x, p)) ∘ (fun x => avg.Q₁ (x, p)) ∘ (fun x => T (x, p)) :=
      funext fun x => hQ2_def (x, p)
    have hQT0 : avg.Q₁ (T (0, p), p) = 0 := by rw [hzp.2.1, hfzp.1]
    have hQ2d := ((hQT0.symm ▸ hTid).comp 0 ((hzp.2.1.symm ▸ hQ1d).comp 0 hTd)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => congrFun hQ2_eq x)
    rw [hQ2d.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ← hT_lin u, hATp u, hQT0, hinv_id]
  let E₂ : CState × CPar → CState := fun q => avg.E₁ q + (Diff q - projPParam Diff q)
  let D₂ : CState × CPar → CState := fun q => avg.D₁ q + q.2.2 ^ 3 • projPParam Diff q
  have hE2_sm : SmoothNear E₂ (0, 0) := by
    filter_upwards [hE1_sm, hDiff_sm, projPParam_smooth hDiff_sm] with q h1 h2 h3
    exact h1.add (h2.sub h3)
  have hD2_sm : SmoothNear D₂ (0, 0) := by
    filter_upwards [avg.smoothD, projPParam_smooth hDiff_sm] with q h1 h2
    exact h1.add ((contDiffAt_snd.snd.pow 3).smul h2)
  have hPdiff : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      projPParam Q₂ q - projPParam avg.Q₁ q = q.2.2 ^ 6 • projPParam Diff q := by
    have hsub := hQ2_c.mono fun _ h => h.2.2.2
    filter_upwards [projPParam_sub hQ2_sm hQ1_sm, projPParam_congr hsub] with q h1 h2
    rw [← h1, h2, projPParam_smul_delta]
  have hequiv2 : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), Q₂ q - projPParam Q₂ q = q.2.2 ^ 6 • E₂ q := by
    filter_upwards [avg.equivRem, hQ2_c, hPdiff] with q hr hc hp
    have heq : Q₂ q - projPParam Q₂ q =
        (avg.Q₁ q - projPParam avg.Q₁ q) + (Q₂ q - avg.Q₁ q) - (projPParam Q₂ q - projPParam avg.Q₁ q) := by abel
    rw [heq, hr, hc.2.2.2, hp]; simp only [E₂, smul_add, smul_sub]; abel
  have havg2 : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      projPParam Q₂ q - projPParam (mapW K cf branch crit) q = q.2.2 ^ 3 • D₂ q := by
    filter_upwards [avg.avgDiff, hPdiff] with q ha' hp
    have : projPParam Q₂ q - projPParam (mapW K cf branch crit) q =
        (projPParam avg.Q₁ q - projPParam (mapW K cf branch crit) q) + (projPParam Q₂ q - projPParam avg.Q₁ q) := by abel
    rw [this, ha', hp]; simp only [D₂, smul_add, smul_smul]; congr 2; ring
  have hremV : ∀ᶠ p : CPar in 𝓝 0, E₂ (0, p) = 0 ∧ fderiv ℝ (fun x => E₂ (x, p)) 0 = 0 := by
    have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have hdiag_f : ∀ᶠ p : CPar in 𝓝 0, ∀ u : CState,
        fderiv ℝ (fun x => Q₂ (x, p)) 0 u =
          (c11 (fderiv ℝ (fun x => Q₂ (x, p)) 0) * u.1,
           c22 (fderiv ℝ (fun x => Q₂ (x, p)) 0) * u.2) := by
      filter_upwards [hlin2] with p hp u
      have h1 : c11 (fderiv ℝ (fun x => Q₂ (x, p)) 0) = lam p := by
        unfold c11; rw [hp (1, 0), hp (Complex.I, 0)]
        have : Complex.I * (lam p * Complex.I) = -lam p := by
          rw [← mul_assoc, mul_comm Complex.I (lam p), mul_assoc, Complex.I_mul_I]; ring
        simp only [mul_one, this]; ring
      have h2 : c22 (fderiv ℝ (fun x => Q₂ (x, p)) 0) = lam3 p := by unfold c22; rw [hp (0, 1)]; simp
      rw [h1, h2, hp u]
    have hP_d_eq := projP_fderiv_zero_of_diag hQ2_sm (hQ2_z.mono fun _ h => h.1) hdiag_f
    have hne : ∀ᶠ p : CPar in 𝓝 0, p.2 ≠ 0 → E₂ (0, p) = 0 ∧ fderiv ℝ (fun x => E₂ (x, p)) 0 = 0 := by
      filter_upwards [ht.eventually hQ2_sm, ht.eventually (projPParam_smooth hQ2_sm), ht.eventually hE2_sm,
        ht.eventually hequiv2.eventually_nhds, hQ2_z, hP_d_eq] with p hQp hPp hEp hreq hzp hPeq hδ
      have h0 : E₂ (0, p) = 0 := by
        have hreq0 := hreq.self_of_nhds
        have hp0 : projPParam Q₂ (0, p) = 0 := projP_zero hzp.1
        rw [hzp.1, hp0, sub_self] at hreq0
        exact (smul_eq_zero.mp hreq0.symm).resolve_left (pow_ne_zero 6 hδ)
      have hd0 : fderiv ℝ (fun x => E₂ (x, p)) 0 = 0 := by
        have h1 : HasFDerivAt (fun x => Q₂ (x, p) - projPParam Q₂ (x, p))
            (fderiv ℝ (fun x => Q₂ (x, p)) 0 - fderiv ℝ (fun x => projPParam Q₂ (x, p)) 0) 0 :=
          ((hQp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt.sub
            ((hPp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
        have h2 : HasFDerivAt (fun x => p.2 ^ 6 • E₂ (x, p)) (p.2 ^ 6 • fderiv ℝ (fun x => E₂ (x, p)) 0) 0 :=
          ((hEp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt.const_smul (p.2 ^ 6)
        have hev : (fun x => Q₂ (x, p) - projPParam Q₂ (x, p)) =ᶠ[𝓝 (0 : CState)] fun x => p.2 ^ 6 • E₂ (x, p) :=
          ((continuous_id.prodMk continuous_const).tendsto 0).eventually hreq
        have heq := h1.unique (h2.congr_of_eventuallyEq hev)
        rw [hPeq, sub_self] at heq
        exact (smul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero 6 hδ)
      exact ⟨h0, hd0⟩
    have hE2_d_sm := fderiv_slice_zero_smooth hE2_sm
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hne.and ((ht.eventually hE2_sm).and hE2_d_sm))
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun p hp => ?_⟩
    by_cases hδ : p.2 = 0
    · have hp0 : (p.1, (0 : ℝ)) = p := by cases p; simp at hδ; subst hδ; rfl
      have hev_ne : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ), dist (p.1, δ) 0 < r := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hp))] with δ hd
        rw [Prod.dist_eq] at hp ⊢
        exact max_lt ((le_max_left _ _).trans_lt hp)
          ((Metric.mem_ball.mp hd).trans_le (sub_le_self r dist_nonneg))
      have hc0 : ContinuousAt (fun δ : ℝ => E₂ (0, (p.1, δ))) 0 :=
        ContinuousAt.comp (g := E₂) (f := fun δ : ℝ => ((0 : CState), (p.1, δ)))
          (hp0.symm ▸ (hb hp).2.1.continuousAt) (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
      have hcd : ContinuousAt (fun δ : ℝ => fderiv ℝ (fun x => E₂ (x, (p.1, δ))) 0) 0 :=
        ContinuousAt.comp (g := fun q : CPar => fderiv ℝ (fun x => E₂ (x, q)) 0)
          (f := fun δ : ℝ => (p.1, δ)) (hp0.symm ▸ (hb hp).2.2.continuousAt) (continuousAt_const.prodMk continuousAt_id)
      have h0 := tendsto_nhds_unique (hc0.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin hev_ne) fun δ ⟨hne', hm⟩ => ((hb hm).1 hne').1.symm))
      have hd0 := tendsto_nhds_unique (hcd.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin hev_ne) fun δ ⟨hne', hm⟩ => ((hb hm).1 hne').2.symm))
      exact ⟨by rwa [hp0] at h0, by rwa [hp0] at hd0⟩
    · exact (hb hp).1 hδ
  let fromLD : CState × CPar → CState := fun q => avg.fromAvg (T q, q.2)
  let toLD : CState × CPar → CState := fun q => Tinv (avg.toAvg q, q.2)
  have htT : Tendsto (fun q : CState × CPar => (T q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have h1 : Tendsto T (𝓝 (0, 0)) (𝓝 0) := by
      have h := hT_sm.atBase.continuousAt.tendsto
      rwa [(hQ2_z.self_of_nhds).2.1] at h
    exact h1.prodMk_nhds (continuous_snd.tendsto (0, 0))
  have htA : Tendsto (fun q : CState × CPar => (avg.toAvg q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have h1 : Tendsto avg.toAvg (𝓝 (0, 0)) (𝓝 0) := by
      have h := avg.smoothTo.atBase.continuousAt.tendsto
      rwa [(avg.fixesZero.self_of_nhds).2.2] at h
    exact h1.prodMk_nhds (continuous_snd.tendsto (0, 0))
  refine ⟨⟨Q₂, E₂, D₂, fromLD, toLD, lam, lam3, lam1', lam31',
    hQ2_sm, hE2_sm, hD2_sm, ?_, ?_, hlam_sm, hlam3_sm, hlam1'_sm, hlam31'_sm,
    hlam_eq', hlam3_eq', hlam_init.mono fun v h => by dsimp only [lam1']; simp [h.1],
    hlam_init.mono fun v h => by dsimp only [lam31']; simp [h.2],
    ?_, ?_, derivDelta_of_diff_pow6 avg.derivDelta hDiff_sm (hQ2_c.mono fun _ h => h.2.2.2),
    ?_, hequiv2, havg2, hlin2, hremV⟩⟩
  · filter_upwards [hT_sm, htT.eventually avg.smoothFrom] with q h1 h2
    exact h2.comp q (h1.prodMk contDiffAt_snd)
  · filter_upwards [avg.smoothTo, htA.eventually hTinv_sm] with q h1 h2
    exact h2.comp q (h1.prodMk contDiffAt_snd)
  · filter_upwards [hQ2_z, avg.fixesZero] with p h1 h2
    exact ⟨h1.1, by simp [fromLD, h1.2.1, h2.2.1], by simp [toLD, h2.2.2, h1.2.2]⟩
  · filter_upwards [hQ2_d0, avg.deltaZero] with q h1 h2
    exact ⟨h1.1, by simp [fromLD, h1.2.1, h2.2.1], by simp [toLD, h2.2.2, h1.2.2]⟩
  · filter_upwards [hQ2_c, htT.eventually avg.conjugacy, avg.conjugacy, htA.eventually hQ2_c] with q c2 ca cb c2b
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [toLD, fromLD]; rw [ca.1, c2.1]
    · dsimp only [toLD, fromLD]; rw [c2b.2.1, cb.2.1]
    · dsimp only [fromLD]; rw [c2.2.2.1, ca.2.2]

/-! ### Part 3: Step 2b — Degree `d = 2..9` monomial normalization -/

private def basisState : Fin 3 → CState
  | 0 => (1, 0)
  | 1 => (Complex.I, 0)
  | 2 => (0, 1)

private def coordR (u : CState) : Fin 3 → ℝ
  | 0 => u.1.re
  | 1 => u.1.im
  | 2 => u.2

private def monomVal (u : CState) : Fin 3 → ℂ
  | 0 => u.1
  | 1 => conj u.1
  | 2 => (u.2 : ℂ)

private def slotCoeff : Fin 3 → Fin 3 → ℂ
  | 0, 0 => 1 / 2
  | 0, 1 => 1 / 2
  | 0, 2 => 0
  | 1, 0 => -Complex.I / 2
  | 1, 1 => Complex.I / 2
  | 1, 2 => 0
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 1

private lemma state_expand (u : CState) : u = ∑ j : Fin 3, coordR u j • basisState j := by
  rw [Fin.sum_univ_three]
  apply Prod.ext
  · apply Complex.ext <;> simp [coordR, basisState]
  · simp [coordR, basisState]

private lemma coordR_eq_monomVal (u : CState) (j : Fin 3) :
    (coordR u j : ℂ) = ∑ r : Fin 3, slotCoeff j r * monomVal u r := by
  rw [Fin.sum_univ_three]
  fin_cases j <;> (apply Complex.ext <;> simp [coordR, slotCoeff, monomVal] <;> ring)

private def coeffC {d : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin d => CState) ℂ)
    (σ : Fin d → Fin 3) : ℂ :=
  ∑ τ : Fin d → Fin 3, (∏ i : Fin d, slotCoeff (τ i) (σ i)) * M (fun i => basisState (τ i))

private lemma multilinear_diag_expand {d : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d => CState) ℂ) (u : CState) :
    M (fun _ => u) = ∑ σ : Fin d → Fin 3, (∏ i : Fin d, monomVal u (σ i)) * coeffC M σ := by
  have h1 : M (fun _ => u) = M (fun _ => ∑ j : Fin 3, coordR u j • basisState j) := by
    congr 1; funext _; exact state_expand u
  rw [h1, M.map_sum_finset (fun _ j => coordR u j • basisState j)]
  change ∑ τ : Fin d → Fin 3, M (fun i => coordR u (τ i) • basisState (τ i)) = _
  have h2 : ∑ τ : Fin d → Fin 3, M (fun i => coordR u (τ i) • basisState (τ i)) =
      ∑ τ : Fin d → Fin 3, (∏ i : Fin d, (coordR u (τ i) : ℂ)) * M (fun i => basisState (τ i)) := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [M.map_smul_univ (fun i => coordR u (τ i)) (fun i => basisState (τ i))]
    change (∏ i : Fin d, coordR u (τ i)) • M (fun i => basisState (τ i)) = _
    rw [Complex.real_smul, Complex.ofReal_prod]
  rw [h2]
  have h3 : ∀ τ : Fin d → Fin 3, (∏ i : Fin d, (coordR u (τ i) : ℂ)) =
      ∑ σ : Fin d → Fin 3, (∏ i : Fin d, monomVal u (σ i)) * (∏ i : Fin d, slotCoeff (τ i) (σ i)) := by
    intro τ
    calc ∏ i : Fin d, (coordR u (τ i) : ℂ)
        = ∏ i : Fin d, ∑ r : Fin 3, slotCoeff (τ i) r * monomVal u r :=
            Finset.prod_congr rfl fun i _ => coordR_eq_monomVal u (τ i)
      _ = ∑ σ : Fin d → Fin 3, ∏ i : Fin d, (slotCoeff (τ i) (σ i) * monomVal u (σ i)) :=
            Fintype.prod_sum _
      _ = ∑ σ : Fin d → Fin 3, (∏ i : Fin d, monomVal u (σ i)) * (∏ i : Fin d, slotCoeff (τ i) (σ i)) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.prod_mul_distrib, mul_comm]
  simp_rw [h3, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum]; rfl

private def cntP {d : ℕ} (σ : Fin d → Fin 3) : ℕ := (Finset.univ.filter fun i => σ i = 0).card
private def cntQ {d : ℕ} (σ : Fin d → Fin 3) : ℕ := (Finset.univ.filter fun i => σ i = 1).card
private def cntL {d : ℕ} (σ : Fin d → Fin 3) : ℕ := (Finset.univ.filter fun i => σ i = 2).card
private def rotWt {d : ℕ} (σ : Fin d → Fin 3) : ℤ := (cntP σ : ℤ) - (cntQ σ : ℤ)

private def diagEig {d : ℕ} (lam : ℂ) (lam3 : ℝ) (σ : Fin d → Fin 3) : ℂ :=
  lam ^ (cntP σ) * (conj lam) ^ (cntQ σ) * (lam3 : ℂ) ^ (cntL σ)

private lemma prod_fin3_split {d : ℕ} (f : Fin 3 → ℂ) (σ : Fin d → Fin 3) :
    ∏ i : Fin d, f (σ i) = f 0 ^ cntP σ * f 1 ^ cntQ σ * f 2 ^ cntL σ := by
  have hpart : (Finset.univ : Finset (Fin d)) =
      (Finset.univ.filter fun i => σ i = 0) ∪
      ((Finset.univ.filter fun i => σ i = 1) ∪ (Finset.univ.filter fun i => σ i = 2)) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    match σ i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
  conv_lhs => rw [hpart]
  rw [Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [Finset.mem_union, Finset.mem_filter, true_and] at h1 h2
      rcases h2 with h2 | h2 <;> simp [h1] at h2),
    Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [Finset.mem_filter, true_and] at h1 h2; simp [h1] at h2)]
  have hp0 : ∏ i ∈ Finset.univ.filter (fun i => σ i = 0), f (σ i) = f 0 ^ cntP σ := by
    calc ∏ i ∈ Finset.univ.filter (fun i => σ i = 0), f (σ i)
        = ∏ _i ∈ Finset.univ.filter (fun i => σ i = 0), f 0 :=
            Finset.prod_congr rfl fun i hi => congrArg f (Finset.mem_filter.mp hi).2
      _ = f 0 ^ cntP σ := Finset.prod_const _
  have hp1 : ∏ i ∈ Finset.univ.filter (fun i => σ i = 1), f (σ i) = f 1 ^ cntQ σ := by
    calc ∏ i ∈ Finset.univ.filter (fun i => σ i = 1), f (σ i)
        = ∏ _i ∈ Finset.univ.filter (fun i => σ i = 1), f 1 :=
            Finset.prod_congr rfl fun i hi => congrArg f (Finset.mem_filter.mp hi).2
      _ = f 1 ^ cntQ σ := Finset.prod_const _
  have hp2 : ∏ i ∈ Finset.univ.filter (fun i => σ i = 2), f (σ i) = f 2 ^ cntL σ := by
    calc ∏ i ∈ Finset.univ.filter (fun i => σ i = 2), f (σ i)
        = ∏ _i ∈ Finset.univ.filter (fun i => σ i = 2), f 2 :=
            Finset.prod_congr rfl fun i hi => congrArg f (Finset.mem_filter.mp hi).2
      _ = f 2 ^ cntL σ := Finset.prod_const _
  rw [hp0, hp1, hp2, ← mul_assoc]

private lemma monomProd_rot {d : ℕ} (t : ℝ) (u : CState) (σ : Fin d → Fin 3) :
    ∏ i : Fin d, monomVal (rotS_clm t u) (σ i) =
      Complex.exp (Complex.I * ((rotWt σ : ℤ) : ℂ) * t) * ∏ i : Fin d, monomVal u (σ i) := by
  rw [prod_fin3_split (monomVal (rotS_clm t u)) σ, prod_fin3_split (monomVal u) σ]
  have h0 : monomVal (rotS_clm t u) 0 = Complex.exp (Complex.I * t) * monomVal u 0 := by
    simp [monomVal, rotS_clm_apply]
  have h1 : monomVal (rotS_clm t u) 1 = Complex.exp (-(Complex.I * t)) * monomVal u 1 := by
    simp [monomVal, rotS_clm_apply, ← Complex.exp_conj, Complex.conj_ofReal]
  have h2 : monomVal (rotS_clm t u) 2 = monomVal u 2 := by simp [monomVal, rotS_clm_apply]
  rw [h0, h1, h2, mul_pow, mul_pow]
  have hexp : Complex.exp (Complex.I * (t : ℂ)) ^ cntP σ * Complex.exp (-(Complex.I * (t : ℂ))) ^ cntQ σ =
      Complex.exp (Complex.I * ((rotWt σ : ℤ) : ℂ) * t) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; simp only [rotWt]; push_cast; ring
  calc _ = (Complex.exp (Complex.I * (t : ℂ)) ^ cntP σ * Complex.exp (-(Complex.I * (t : ℂ))) ^ cntQ σ) *
        (monomVal u 0 ^ cntP σ * monomVal u 1 ^ cntQ σ * monomVal u 2 ^ cntL σ) := by ring
    _ = _ := by rw [hexp]

private lemma monomProd_diag {d : ℕ} (lam : ℂ) (lam3 : ℝ) (u : CState) (σ : Fin d → Fin 3) :
    ∏ i : Fin d, monomVal (lam * u.1, lam3 * u.2) (σ i) =
      diagEig lam lam3 σ * ∏ i : Fin d, monomVal u (σ i) := by
  rw [prod_fin3_split (monomVal (lam * u.1, lam3 * u.2)) σ, prod_fin3_split (monomVal u) σ]
  have h0 : monomVal (lam * u.1, lam3 * u.2) 0 = lam * monomVal u 0 := rfl
  have h1 : monomVal (lam * u.1, lam3 * u.2) 1 = conj lam * monomVal u 1 := by simp [monomVal]
  have h2 : monomVal (lam * u.1, lam3 * u.2) 2 = (lam3 : ℂ) * monomVal u 2 := by simp [monomVal]
  rw [h0, h1, h2, mul_pow, mul_pow, mul_pow]
  unfold diagEig; ring

private lemma monomProd_smul {d : ℕ} (s : ℝ) (u : CState) (σ : Fin d → Fin 3) :
    ∏ i : Fin d, monomVal (s • u) (σ i) = (s : ℂ) ^ d * ∏ i : Fin d, monomVal u (σ i) := by
  have heq : ∀ i : Fin d, monomVal (s • u) (σ i) = (s : ℂ) * monomVal u (σ i) := fun i => by
    match σ i with
    | 0 => simp [monomVal, Complex.real_smul]
    | 1 => simp [monomVal, Complex.real_smul, Complex.conj_ofReal]
    | 2 => simp [monomVal, Complex.real_smul]
  simp_rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

lemma integral_exp_int_mul_I (k : ℤ) :
    (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * t) =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ite_true]
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, Complex.real_smul]
    push_cast; field_simp [Real.pi_pos.ne']
  · simp only [hk, ite_false]
    have hne : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
    let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * (k : ℂ) * t) / (Complex.I * (k : ℂ))
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * t)) t := by
      intro t _
      have harg : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * Complex.ofRealCLM s) (Complex.I * (k : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul (Complex.I * (k : ℂ))
      have he : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (k : ℂ) * s))
          (Complex.exp (Complex.I * (k : ℂ) * t) * (Complex.I * (k : ℂ))) t :=
        (harg.cexp.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Complex.ofRealCLM_apply])).congr_deriv
          (by simp [Complex.ofRealCLM_apply])
      exact (he.div_const (Complex.I * (k : ℂ))).congr_deriv (mul_div_cancel_right₀ _ hne)
    have hc : Continuous (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * t)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    have hp : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp only [F, hp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, smul_zero]

private lemma iteratedFDeriv_slice_eq {d : ℕ} {E : CState × CPar → CState}
    (hE : SmoothNear E (0, 0)) :
    ∀ᶠ p : CPar in 𝓝 0,
      iteratedFDeriv ℝ d (fun x : CState => E (x, p)) 0 =
        (iteratedFDeriv ℝ d E (0, p)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℝ CState CPar) := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hE
  let emb : CState →L[ℝ] CState × CPar := ContinuousLinearMap.inl ℝ CState CPar
  let sSet : Set (CState × CPar) := Metric.ball (0, 0) r
  have hs_on : ContDiffOn ℝ (d : ℕ∞ω) E sSet :=
    fun z hz => ((hb (Metric.mem_ball.mp hz)).of_le (by simp)).contDiffWithinAt
  filter_upwards [Metric.ball_mem_nhds (0 : CPar) hr] with p hp
  have hsm_shift : ContDiffOn ℝ (d : ℕ∞ω)
      (fun z : CState × CPar => E ((0, p) + z)) ((fun z => (0, p) + z) ⁻¹' sSet) :=
    hs_on.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  let tSet := (fun z : CState × CPar => (0, p) + z) ⁻¹' sSet
  have ht_open : IsOpen tSet := Metric.isOpen_ball.preimage (continuous_const.add continuous_id)
  have hpre_open : IsOpen (emb ⁻¹' tSet) := ht_open.preimage emb.continuous
  have hx_mem : emb 0 ∈ tSet := by
    change (0, p) + emb 0 ∈ sSet
    rw [show (0, p) + emb 0 = (0, p) by ext <;> simp [emb]]
    exact Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt (by simpa using hr) (Metric.mem_ball.mp hp))
  have hfn : (fun x : CState => E (x, p)) = (fun z : CState × CPar => E ((0, p) + z)) ∘ emb := by
    funext x; simp [emb]
  rw [hfn, ← iteratedFDerivWithin_of_isOpen d hpre_open hx_mem,
    emb.iteratedFDerivWithin_comp_right hsm_shift ht_open.uniqueDiffOn hpre_open.uniqueDiffOn hx_mem le_rfl,
    iteratedFDerivWithin_of_isOpen d ht_open hx_mem,
    iteratedFDeriv_comp_add_left]
  rw [show (0, p) + emb 0 = (0, p) by ext <;> simp [emb]]

private lemma iteratedFDeriv_slice_basis_smooth {d : ℕ} {E : CState × CPar → CState}
    (hE : SmoothNear E (0, 0)) (τ : Fin d → Fin 3) :
    SmoothNear (fun p : CPar => iteratedFDeriv ℝ d (fun x : CState => E (x, p)) 0 (fun i => basisState (τ i))) 0 := by
  have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  have heq := iteratedFDeriv_slice_eq (d := d) hE
  have hbase : SmoothNear (fun p : CPar =>
      (iteratedFDeriv ℝ d E (0, p)) (fun i => (basisState (τ i), (0 : CPar)))) 0 := by
    filter_upwards [ht.eventually hE] with p hp
    have hit : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ d E) (0, p) :=
      contDiffAt_infty.mpr fun m => (hp.of_le (by simp : ((m + d : ℕ) : ℕ∞ω) ≤ ∞)).iteratedFDeriv_right le_rfl
    have hev_clm : ContDiffAt ℝ ∞ (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin d => CState × CPar) CState =>
        M (fun i => (basisState (τ i), (0 : CPar)))) (iteratedFDeriv ℝ d E (0, p)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => CState × CPar) CState
        (fun i => (basisState (τ i), (0 : CPar)))).contDiff.contDiffAt
    exact (hev_clm.comp (0, p) hit).comp p (contDiffAt_const.prodMk contDiffAt_id)
  refine hbase.congr (heq.mono fun p hp => ?_)
  dsimp only; rw [hp]; rfl

private lemma divQ_smooth {a : ℝ} (ha : 0 < a) {d : ℕ} {lam : CPar → ℂ} {lam3 : CPar → ℝ}
    {lam1 : CPar → ℂ} {lam31 : CPar → ℝ}
    (hlam_sm : SmoothNear lam 0) (hlam3_sm : SmoothNear lam3 0)
    (hlam_eq : ∀ᶠ p : CPar in 𝓝 0, lam p = 1 + (p.2 : ℂ) * lam1 p)
    (hlam3_eq : ∀ᶠ p : CPar in 𝓝 0, lam3 p = 1 + p.2 * lam31 p)
    (hlam1_init : ∀ᶠ v : ℝ in 𝓝 0, lam1 (v, 0) = Complex.I * (√a : ℂ))
    (hlam31_init : ∀ᶠ v : ℝ in 𝓝 0, lam31 (v, 0) = 0)
    (hlam1_sm : SmoothNear lam1 0) (hlam31_sm : SmoothNear lam31 0)
    (σ : Fin d → Fin 3) :
    (rotWt σ ≠ 1 → ∃ divQ1 : CPar → ℂ, SmoothNear divQ1 0 ∧
      (∀ᶠ p : CPar in 𝓝 0, diagEig (lam p) (lam3 p) σ - lam p = (p.2 : ℂ) * divQ1 p) ∧
      divQ1 0 ≠ 0) ∧
    (rotWt σ ≠ 0 → ∃ divQ2 : CPar → ℂ, SmoothNear divQ2 0 ∧
      (∀ᶠ p : CPar in 𝓝 0, diagEig (lam p) (lam3 p) σ - (lam3 p : ℂ) = (p.2 : ℂ) * divQ2 p) ∧
      divQ2 0 ≠ 0) := by
  have hconj : ContDiff ℝ ∞ (fun z : ℂ => conj z) := Complex.conjCLE.contDiff
  have hpow_d : ∀ (f : ℝ → ℂ) (v : ℂ) (n : ℕ), f 0 = 1 → HasDerivAt f v 0 →
      HasDerivAt (fun δ : ℝ => f δ ^ n) ((n : ℂ) * v) 0 := fun f v n h0 hd => by
    induction n with
    | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
    | succ n ih =>
      refine ((ih.mul hd).congr_of_eventuallyEq (Eventually.of_forall fun δ => by simp [pow_succ])).congr_deriv ?_
      simp [h0]; ring
  have hdiag_d : HasDerivAt (fun δ : ℝ => diagEig (lam (0, δ)) (lam3 (0, δ)) σ)
      (Complex.I * (√a : ℂ) * ((rotWt σ : ℤ) : ℂ)) 0 := by
    have hl0 : lam (0, 0) = 1 := by
      have h := hlam_eq.self_of_nhds; change lam (0, 0) = _ at h; simpa using h
    have hl30 : lam3 (0, 0) = 1 := by
      have h := hlam3_eq.self_of_nhds; change lam3 (0, 0) = _ at h; simpa using h
    have hld : HasDerivAt (fun δ : ℝ => lam (0, δ)) (Complex.I * (√a : ℂ)) 0 := by
      have h1 : HasDerivAt (fun δ : ℝ => (1 : ℂ) + (δ : ℂ) * lam1 (0, δ)) (Complex.I * (√a : ℂ)) 0 := by
        have hδ : HasDerivAt (fun δ : ℝ => (δ : ℂ)) 1 0 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).congr_deriv (by simp)
        have hl1 : HasDerivAt (fun δ : ℝ => lam1 (0, δ)) _ 0 :=
          ((hlam1_sm.atBase.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
        simpa [hlam1_init.self_of_nhds] using (hδ.mul hl1).const_add (1 : ℂ)
      exact h1.congr_of_eventuallyEq (((continuous_const.prodMk continuous_id).tendsto 0).eventually hlam_eq)
    have hld_c : HasDerivAt (fun δ : ℝ => conj (lam (0, δ))) (-(Complex.I * (√a : ℂ))) 0 := by
      have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hld
      exact h.congr_deriv (by simp [Complex.conj_ofReal])
    have hl3d : HasDerivAt (fun δ : ℝ => (lam3 (0, δ) : ℂ)) 0 0 := by
      have h1 : HasDerivAt (fun δ : ℝ => (1 : ℝ) + δ * lam31 (0, δ)) 0 0 := by
        have hl31 : HasDerivAt (fun δ : ℝ => lam31 (0, δ)) _ 0 :=
          ((hlam31_sm.atBase.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
        simpa [hlam31_init.self_of_nhds] using ((hasDerivAt_id 0).mul hl31).const_add (1 : ℝ)
      have h2 := h1.congr_of_eventuallyEq (((continuous_const.prodMk continuous_id).tendsto 0).eventually hlam3_eq)
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h2).congr_deriv (by simp)
    have hp1 := hpow_d (fun δ => lam (0, δ)) (Complex.I * (√a : ℂ)) (cntP σ) hl0 hld
    have hp2 := hpow_d (fun δ => conj (lam (0, δ))) (-(Complex.I * (√a : ℂ))) (cntQ σ) (by simp [hl0]) hld_c
    have hp3 := hpow_d (fun δ => (lam3 (0, δ) : ℂ)) 0 (cntL σ) (by simp [hl30]) hl3d
    refine ((hp1.mul hp2).mul hp3).congr_deriv ?_
    simp only [hl0, hl30, map_one, one_pow, Complex.ofReal_one, mul_one, zero_mul, add_zero, rotWt]
    push_cast; ring
  have hdiag_sm : SmoothNear (fun p : CPar => diagEig (lam p) (lam3 p) σ) 0 := by
    filter_upwards [hlam_sm, hlam3_sm] with p hl hl3
    exact ((hl.pow _).mul ((hconj.contDiffAt.comp p hl).pow _)).mul
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hl3).pow _)
  have hdiag_d0 : ∀ᶠ v : ℝ in 𝓝 0, diagEig (lam (v, 0)) (lam3 (v, 0)) σ = 1 := by
    have ht : Tendsto (fun v : ℝ => (v, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [ht.eventually hlam_eq, ht.eventually hlam3_eq] with v h1 h2
    simp [diagEig, h1, h2]
  have hld : HasDerivAt (fun δ : ℝ => lam (0, δ)) (Complex.I * (√a : ℂ)) 0 := by
    have hδ : HasDerivAt (fun δ : ℝ => (δ : ℂ)) 1 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).congr_deriv (by simp)
    have hl1 : HasDerivAt (fun δ : ℝ => lam1 (0, δ)) _ 0 :=
      ((hlam1_sm.atBase.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
    exact (by simpa [hlam1_init.self_of_nhds] using (hδ.mul hl1).const_add (1 : ℂ) :
      HasDerivAt (fun δ : ℝ => (1 : ℂ) + (δ : ℂ) * lam1 (0, δ)) (Complex.I * (√a : ℂ)) 0).congr_of_eventuallyEq
      (((continuous_const.prodMk continuous_id).tendsto 0).eventually hlam_eq)
  have hl3d : HasDerivAt (fun δ : ℝ => (lam3 (0, δ) : ℂ)) 0 0 := by
    have hl31 : HasDerivAt (fun δ : ℝ => lam31 (0, δ)) _ 0 :=
      ((hlam31_sm.atBase.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
    have h2 := (by simpa [hlam31_init.self_of_nhds] using ((hasDerivAt_id 0).mul hl31).const_add (1 : ℝ) :
      HasDerivAt (fun δ : ℝ => (1 : ℝ) + δ * lam31 (0, δ)) 0 0).congr_of_eventuallyEq
      (((continuous_const.prodMk continuous_id).tendsto 0).eventually hlam3_eq)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h2).congr_deriv (by simp)
  have hsqa : (√a : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ha).ne'
  constructor
  · intro hne
    let g1 : CPar → ℂ := fun p => diagEig (lam p) (lam3 p) σ - lam p
    have hg1_sm : SmoothNear g1 0 := by
      filter_upwards [hdiag_sm, hlam_sm] with p h1 h2; exact h1.sub h2
    have hg1_z : ∀ᶠ v : ℝ in 𝓝 0, g1 (v, 0) = 0 := by
      have ht : Tendsto (fun v : ℝ => (v, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
        (continuous_id.prodMk continuous_const).tendsto 0
      filter_upwards [hdiag_d0, ht.eventually hlam_eq] with v h1 h2
      simp only [g1]; rw [h1, h2]; simp
    obtain ⟨hq_sm, hq_fac, hq_val⟩ := smoothDiv hg1_sm hg1_z
    refine ⟨hadamardDiv g1, hq_sm, hq_fac.mono fun _ h => by simpa [g1, Complex.real_smul] using h, ?_⟩
    have hv := hq_val.self_of_nhds
    have hgd := ((hg1_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)))
    have hval : fderiv ℝ g1 (0, 0) (0, 1) = Complex.I * (√a : ℂ) * ((rotWt σ - 1 : ℤ) : ℂ) := by
      have := hgd.unique (hdiag_d.sub hld)
      push_cast; linear_combination this
    rw [show hadamardDiv g1 0 = hadamardDiv g1 ((0 : ℝ), (0 : ℝ)) from rfl, hv, hval]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero hsqa) (by exact_mod_cast sub_ne_zero.mpr hne)
  · intro hne
    let g2 : CPar → ℂ := fun p => diagEig (lam p) (lam3 p) σ - (lam3 p : ℂ)
    have hg2_sm : SmoothNear g2 0 := by
      filter_upwards [hdiag_sm, hlam3_sm] with p h1 h2
      exact h1.sub (Complex.ofRealCLM.contDiff.contDiffAt.comp p h2)
    have hg2_z : ∀ᶠ v : ℝ in 𝓝 0, g2 (v, 0) = 0 := by
      have ht : Tendsto (fun v : ℝ => (v, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
        (continuous_id.prodMk continuous_const).tendsto 0
      filter_upwards [hdiag_d0, ht.eventually hlam3_eq] with v h1 h2
      simp only [g2]; rw [h1, h2]; simp
    obtain ⟨hq_sm, hq_fac, hq_val⟩ := smoothDiv hg2_sm hg2_z
    refine ⟨hadamardDiv g2, hq_sm, hq_fac.mono fun _ h => by simpa [g2, Complex.real_smul] using h, ?_⟩
    have hv := hq_val.self_of_nhds
    have hgd := ((hg2_sm.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)))
    have hval : fderiv ℝ g2 (0, 0) (0, 1) = Complex.I * (√a : ℂ) * ((rotWt σ : ℤ) : ℂ) := by
      have := hgd.unique (hdiag_d.sub hl3d)
      linear_combination this
    rw [show hadamardDiv g2 0 = hadamardDiv g2 ((0 : ℝ), (0 : ℝ)) from rfl, hv, hval]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero hsqa) (by exact_mod_cast hne)

/-- Intermediate state of the degree-`d` polynomial normalization induction. -/
structure PolyNormState (K : Input → Sect) (cf : Coeff) (branch : Params → Sect)
    (crit : ℝ → ℝ) (d : ℕ) where
  Q : CState × CPar → CState
  E : CState × CPar → CState
  D : CState × CPar → CState
  fromNF : CState × CPar → CState
  toNF : CState × CPar → CState
  lam : CPar → ℂ
  lam3 : CPar → ℝ
  lam1 : CPar → ℂ
  lam31 : CPar → ℝ
  smoothQ : SmoothNear Q (0, 0)
  smoothE : SmoothNear E (0, 0)
  smoothD : SmoothNear D (0, 0)
  smoothFrom : SmoothNear fromNF (0, 0)
  smoothTo : SmoothNear toNF (0, 0)
  smoothLam : SmoothNear lam 0
  smoothLam3 : SmoothNear lam3 0
  smoothLam1 : SmoothNear lam1 0
  smoothLam31 : SmoothNear lam31 0
  lamEq : ∀ᶠ p : CPar in 𝓝 0, lam p = 1 + (p.2 : ℂ) * lam1 p
  lam3Eq : ∀ᶠ p : CPar in 𝓝 0, lam3 p = 1 + p.2 * lam31 p
  lam1Init : ∀ᶠ v : ℝ in 𝓝 0, lam1 (v, 0) = Complex.I * (√cf.a : ℂ)
  lam31Init : ∀ᶠ v : ℝ in 𝓝 0, lam31 (v, 0) = 0
  fixesZero : ∀ᶠ p : CPar in 𝓝 0, Q (0, p) = 0 ∧ fromNF (0, p) = 0 ∧ toNF (0, p) = 0
  deltaZero : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
    Q (q.1, (q.2, 0)) = q.1 ∧ fromNF (q.1, (q.2, 0)) = q.1 ∧ toNF (q.1, (q.2, 0)) = q.1
  derivDelta : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
    HasDerivAt (fun δ : ℝ => Q (q.1, (q.2, δ))) (W_w cf.a q.1) 0
  conjugacy : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    toNF (fromNF q, q.2) = q.1 ∧ fromNF (toNF q, q.2) = q.1 ∧
    fromNF (Q q, q.2) = mapW K cf branch crit (fromNF q, q.2)
  equivRem : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    Q q - projPParam Q q = q.2.2 ^ 6 • E q
  avgDiff : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    projPParam Q q - projPParam (mapW K cf branch crit) q = q.2.2 ^ 3 • D q
  linearPart : ∀ᶠ p : CPar in 𝓝 0, ∀ u : CState,
    fderiv ℝ (fun x => Q (x, p)) 0 u = (lam p * u.1, lam3 p * u.2)
  vanish : ∀ᶠ p : CPar in 𝓝 0, ∀ k < d, ∀ u : CState,
    iteratedFDeriv ℝ k (fun x => E (x, p)) 0 (fun _ => u) = 0

private def polyNormBase {K : Input → Sect} {cf : Coeff} {branch : Params → Sect} {crit : ℝ → ℝ}
    (ld : LinearDiagMap K cf branch crit) :
    PolyNormState K cf branch crit 2 :=
  ⟨ld.Q₂, ld.E₂, ld.D₂, ld.fromLD, ld.toLD, ld.lam, ld.lam3, ld.lam1, ld.lam31,
   ld.smoothQ, ld.smoothE, ld.smoothD, ld.smoothFrom, ld.smoothTo,
   ld.smoothLam, ld.smoothLam3, ld.smoothLam1, ld.smoothLam31,
   ld.lamEq, ld.lam3Eq, ld.lam1Init, ld.lam31Init, ld.fixesZero, ld.deltaZero,
   ld.derivDelta, ld.conjugacy, ld.equivRem, ld.avgDiff, ld.linearPart,
   ld.remVanish1.mono fun _ hp k hk u => by
     interval_cases k
     · simpa [iteratedFDeriv_zero_apply] using hp.1
     · simpa [iteratedFDeriv_one_apply, hp.2]⟩

private lemma projP_isBigO_pow {f : CState → CState} {m : ℕ}
    (hf : SmoothNear f 0) (hO : f =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ m) :
    projP f =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ m := by
  obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hf.and hC.bound)
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : CState) hr] with u hu
  unfold projP
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [Real.pi_pos]))]
  have hle : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖rotS_clm (-t) (f (rotS_clm t u))‖ ≤ C * ‖‖u‖ ^ m‖ := fun t _ => by
    have hm := rotS_mem_ball_state hu t
    rw [rotS_clm_norm]
    have hbd := (hball (Metric.mem_ball.mp hm)).2
    rwa [rotS_clm_norm] at hbd
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simp only [sub_zero, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at hint
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (C * ‖‖u‖ ^ m‖ * (2 * Real.pi)) := by gcongr
    _ = C * ‖‖u‖ ^ m‖ := by field_simp [Real.pi_pos.ne']

private lemma smooth_poly_homog_bound {K : CState → CState} {d : ℕ} (hd : 1 ≤ d)
    (hhom : ∀ s : ℝ, ∀ u : CState, K (s • u) = s ^ d • K u)
    (hK : SmoothNear K 0) :
    ∃ C > 0, ∀ᶠ u : CState in 𝓝 0, ‖K u‖ ≤ C * ‖u‖ ^ d := by
  have hcont : ContinuousAt K 0 := hK.atBase.continuousAt
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds (K 0) zero_lt_one))
  let C := max 1 ((2 / r) ^ d * (‖K 0‖ + 1))
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : CState) (half_pos hr)] with u hu
  by_cases h0 : u = 0
  · subst h0; have : K 0 = 0 := by simpa [zero_pow (by omega : d ≠ 0)] using hhom 0 0
    simp [this, zero_pow (by omega : d ≠ 0)]
  · have hup : 0 < ‖u‖ := norm_pos_iff.mpr h0
    let w : CState := (r / (2 * ‖u‖)) • u
    have hw_norm : ‖w‖ = r / 2 := by
      simp only [w, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r / (2 * ‖u‖))]
      field_simp [hup.ne']
    have hw_mem : dist w 0 < r := by rw [dist_zero_right, hw_norm]; linarith
    have hKw : ‖K w‖ ≤ ‖K 0‖ + 1 := by
      have := Metric.mem_ball.mp (hb hw_mem); rw [dist_eq_norm] at this
      linarith [norm_sub_norm_le (K w) (K 0)]
    have hu_eq : u = ((2 * ‖u‖) / r) • w := by
      simp only [w, smul_smul]; rw [show (2 * ‖u‖) / r * (r / (2 * ‖u‖)) = 1 by
        field_simp [hr.ne', hup.ne'], one_smul]
    conv_lhs => rw [hu_eq]
    rw [hhom, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow : ((2 * ‖u‖) / r) ^ d = (2 / r) ^ d * ‖u‖ ^ d := by
      rw [show (2 * ‖u‖) / r = (2 / r) * ‖u‖ by ring, mul_pow]
    rw [hpow]
    calc (2 / r) ^ d * ‖u‖ ^ d * ‖K w‖
        ≤ (2 / r) ^ d * ‖u‖ ^ d * (‖K 0‖ + 1) := by gcongr
      _ = ((2 / r) ^ d * (‖K 0‖ + 1)) * ‖u‖ ^ d := by ring
      _ ≤ C * ‖u‖ ^ d := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma smooth_poly_fderiv_bound {K : CState → CState} {d : ℕ} (hd : 2 ≤ d)
    (hhom : ∀ s : ℝ, ∀ u : CState, K (s • u) = s ^ d • K u)
    (hK : SmoothNear K 0) :
    ∃ C > 0, ∀ᶠ u : CState in 𝓝 0, ‖fderiv ℝ K u‖ ≤ C * ‖u‖ ^ (d - 1) := by
  obtain ⟨C0, hC0p, hC0⟩ := smooth_poly_homog_bound (by omega : 1 ≤ d) hhom hK
  let Kp : CState × ℝ → CState := fun q => K q.1
  have hKp_sm : SmoothNear Kp (0, 0) := by
    have ht : Tendsto Prod.fst (𝓝 ((0 : CState), (0 : ℝ))) (𝓝 0) := continuous_fst.tendsto _
    filter_upwards [ht.eventually hK] with q hq; exact hq.comp q contDiffAt_fst
  have hKp_bd : ∃ C > 0, ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), ‖Kp q‖ ≤ C * ‖q.1‖ ^ ((d - 1) + 1) :=
    ⟨C0, hC0p, (continuous_fst.tendsto ((0 : CState), (0 : ℝ))).eventually hC0 |>.mono fun q hq => by
      simpa [Kp, show d - 1 + 1 = d by omega] using hq⟩
  obtain ⟨C', hC'p, hC'⟩ := fderiv_bound_of_pow_bound (d := d - 1) (by omega) hKp_sm hKp_bd
  exact ⟨C', hC'p, ((continuous_id.prodMk continuous_const).tendsto (0 : CState)).eventually hC'⟩

private lemma intervalIntegrable_finset_sum_c {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ) (a b : ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, g i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) MeasureTheory.volume a b)
  | @insert x s hx ih =>
    have heq : (fun t => ∑ i ∈ insert x s, g i t) = fun t => g x t + ∑ i ∈ s, g i t :=
      funext fun t => Finset.sum_insert hx
    rw [heq]
    exact (hg x (Finset.mem_insert_self x s)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_c {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ) (a b : ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume a b) :
    ∫ t in a..b, ∑ i ∈ s, g i t = ∑ i ∈ s, ∫ t in a..b, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 : ∀ t, ∑ i ∈ insert x s, g i t = g x t + ∑ i ∈ s, g i t := fun t => Finset.sum_insert hx
    rw [show (fun t => ∑ i ∈ insert x s, g i t) = fun t => g x t + ∑ i ∈ s, g i t from funext h1]
    have hsum_int := intervalIntegrable_finset_sum_c s g a b (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add (hg x (Finset.mem_insert_self x s)) hsum_int,
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hx]

private lemma polyNorm_res1 {d : ℕ} {Pd : CState → CState} {c1 : (Fin d → Fin 3) → ℂ}
    (hPd_cont : Continuous Pd)
    (hPd1 : ∀ x : CState, (Pd x).1 = ∑ σ : Fin d → Fin 3, (∏ i : Fin d, monomVal x (σ i)) * c1 σ)
    {u : CState} (hp1 : (projP Pd u).1 = 0) :
    ∑ σ : Fin d → Fin 3, (if rotWt σ = 1 then (∏ i : Fin d, monomVal u (σ i)) * c1 σ else 0) = 0 := by
  have hrot_c : Continuous (fun t : ℝ => rotS_clm (-t) (Pd (rotS_clm t u))) :=
    cont_rotConj (fun _ => hPd_cont.continuousAt)
  have hproj : (projP Pd u).1 = (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(Complex.I * t)) * (Pd (rotS_clm t u)).1 := by
    unfold projP
    rw [Prod.smul_fst, show (∫ t in (0 : ℝ)..(2 * Real.pi), rotS_clm (-t) (Pd (rotS_clm t u))).1 =
        ∫ t in (0 : ℝ)..(2 * Real.pi), (rotS_clm (-t) (Pd (rotS_clm t u))).1 from
      ((ContinuousLinearMap.fst ℝ ℂ ℝ).intervalIntegral_comp_comm (hrot_c.intervalIntegrable _ _)).symm]
    congr 1; exact intervalIntegral.integral_congr fun t _ => by simp [rotS_clm_apply]
  rw [hproj] at hp1
  have heq_f : ∀ (t : ℝ),
      Complex.exp (-(Complex.I * (t : ℂ))) * (Pd (rotS_clm t u)).1 =
      ∑ σ : Fin d → Fin 3, Complex.exp (Complex.I * ((rotWt σ - 1 : ℤ) : ℂ) * t) *
        ((∏ i : Fin d, monomVal u (σ i)) * c1 σ) := fun t => by
    rw [hPd1 (rotS_clm t u), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [monomProd_rot]
    calc Complex.exp (-(Complex.I * (t : ℂ))) *
          (Complex.exp (Complex.I * (rotWt σ : ℂ) * (t : ℂ)) * (∏ i : Fin d, monomVal u (σ i)) * c1 σ)
        = (Complex.exp (-(Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (rotWt σ : ℂ) * (t : ℂ))) *
            ((∏ i : Fin d, monomVal u (σ i)) * c1 σ) := by ring
      _ = Complex.exp (Complex.I * ((rotWt σ - 1 : ℤ) : ℂ) * t) *
            ((∏ i : Fin d, monomVal u (σ i)) * c1 σ) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hEq : ∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(Complex.I * (t : ℂ))) * (Pd (rotS_clm t u)).1 =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
      ∑ σ : Fin d → Fin 3, Complex.exp (Complex.I * ((rotWt σ - 1 : ℤ) : ℂ) * t) *
        ((∏ i : Fin d, monomVal u (σ i)) * c1 σ) :=
    intervalIntegral.integral_congr fun t _ => heq_f t
  rw [hEq, integral_finset_sum_c _ _ _ _ (fun σ _ => (show Continuous _ by fun_prop).intervalIntegrable _ _),
    Finset.smul_sum] at hp1
  have hterm : ∀ σ : Fin d → Fin 3,
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((rotWt σ - 1 : ℤ) : ℂ) * t) * ((∏ i : Fin d, monomVal u (σ i)) * c1 σ) =
      if rotWt σ = 1 then (∏ i : Fin d, monomVal u (σ i)) * c1 σ else 0 := fun σ => by
    rw [intervalIntegral.integral_mul_const, ← smul_mul_assoc, integral_exp_int_mul_I (rotWt σ - 1)]
    by_cases h : rotWt σ = 1 <;> simp [h, sub_eq_zero]
  simp_rw [hterm] at hp1; exact hp1

private lemma polyNorm_res2 {d : ℕ} {Pd : CState → CState} {c2 : (Fin d → Fin 3) → ℂ}
    (hPd_cont : Continuous Pd)
    (hPd2 : ∀ x : CState, ((Pd x).2 : ℂ) = ∑ σ : Fin d → Fin 3, (∏ i : Fin d, monomVal x (σ i)) * c2 σ)
    {u : CState} (hp2 : ((projP Pd u).2 : ℂ) = 0) :
    ∑ σ : Fin d → Fin 3, (if rotWt σ = 0 then (∏ i : Fin d, monomVal u (σ i)) * c2 σ else 0) = 0 := by
  have hrot_c : Continuous (fun t : ℝ => rotS_clm (-t) (Pd (rotS_clm t u))) :=
    cont_rotConj (fun _ => hPd_cont.continuousAt)
  have hproj : ((projP Pd u).2 : ℂ) = (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
      ((Pd (rotS_clm t u)).2 : ℂ) := by
    unfold projP
    rw [Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul, ← Complex.real_smul,
      show ((∫ t in (0 : ℝ)..(2 * Real.pi), rotS_clm (-t) (Pd (rotS_clm t u))).2 : ℂ) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ((rotS_clm (-t) (Pd (rotS_clm t u))).2 : ℂ) from
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)).intervalIntegral_comp_comm
        (hrot_c.intervalIntegrable _ _)).symm]
    simp [rotS_clm_apply, Complex.real_smul]
  rw [hproj] at hp2
  have heq_f2 : ∀ (t : ℝ),
      ((Pd (rotS_clm t u)).2 : ℂ) =
      ∑ σ : Fin d → Fin 3, Complex.exp (Complex.I * ((rotWt σ : ℤ) : ℂ) * t) *
        ((∏ i : Fin d, monomVal u (σ i)) * c2 σ) := fun t => by
    rw [hPd2 (rotS_clm t u)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [monomProd_rot, mul_assoc]
  have hEq : ∫ t in (0 : ℝ)..(2 * Real.pi), ((Pd (rotS_clm t u)).2 : ℂ) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
      ∑ σ : Fin d → Fin 3, Complex.exp (Complex.I * ((rotWt σ : ℤ) : ℂ) * t) *
        ((∏ i : Fin d, monomVal u (σ i)) * c2 σ) :=
    intervalIntegral.integral_congr fun t _ => heq_f2 t
  rw [hEq, integral_finset_sum_c _ _ _ _ (fun σ _ => (show Continuous _ by fun_prop).intervalIntegrable _ _),
    Finset.smul_sum] at hp2
  have hterm : ∀ σ : Fin d → Fin 3,
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((rotWt σ : ℤ) : ℂ) * t) * ((∏ i : Fin d, monomVal u (σ i)) * c2 σ) =
      if rotWt σ = 0 then (∏ i : Fin d, monomVal u (σ i)) * c2 σ else 0 := fun σ => by
    rw [intervalIntegral.integral_mul_const, ← smul_mul_assoc, integral_exp_int_mul_I (rotWt σ)]
    by_cases h : rotWt σ = 0 <;> simp [h, one_mul, zero_mul]
  simp_rw [hterm] at hp2; exact hp2

private lemma polyNorm_remainderO {K : Input → Sect} {cf : Coeff} {branch : Params → Sect}
    {crit : ℝ → ℝ} {d : ℕ} (hd : 2 ≤ d)
    (st : PolyNormState K cf branch crit d)
    {Kpoly Qnew Diff H Hinv Enew : CState × CPar → CState}
    (hK_sm : SmoothNear Kpoly (0, 0))
    (hK_hom : ∀ s : ℝ, ∀ u : CState, ∀ p : CPar, Kpoly (s • u, p) = s ^ d • Kpoly (u, p))
    (hH_sm : SmoothNear H (0, 0))
    (hHinv_sm : SmoothNear Hinv (0, 0))
    (hEnew_sm : SmoothNear Enew (0, 0))
    (hH_def : ∀ q : CState × CPar, H q = q.1 + q.2.2 ^ 5 • Kpoly q)
    (hQnew_def : ∀ q : CState × CPar, Qnew q = Hinv (st.Q (H q, q.2), q.2))
    (hQnew_z : ∀ᶠ p : CPar in 𝓝 0, Qnew (0, p) = 0 ∧ H (0, p) = 0 ∧ Hinv (0, p) = 0)
    (hQnew_c : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      Hinv (H q, q.2) = q.1 ∧ H (Hinv q, q.2) = q.1 ∧
      H (Qnew q, q.2) = st.Q (H q, q.2) ∧ Qnew q - st.Q q = q.2.2 ^ 6 • Diff q)
    (hequiv_new : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), Qnew q - projPParam Qnew q = q.2.2 ^ 6 • Enew q)
    (hhom_id : ∀ᶠ p : CPar in 𝓝 0, ∀ u : CState,
      Kpoly ((st.lam p * u.1, st.lam3 p * u.2), p) -
        (st.lam p * (Kpoly (u, p)).1, st.lam3 p * (Kpoly (u, p)).2) =
      (p.2 : ℝ) • ((d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d (fun x => st.E (x, p)) 0 (fun _ => u))) :
    ∀ᶠ p : CPar in 𝓝 0, p.2 ≠ 0 → ∀ k ≤ d, ∀ u : CState,
      iteratedFDeriv ℝ k (fun x => Enew (x, p)) 0 (fun _ => u) = 0 := by
  have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  filter_upwards [ht.eventually st.smoothQ.eventually_nhds, ht.eventually st.smoothE.eventually_nhds,
    ht.eventually hK_sm.eventually_nhds, ht.eventually hH_sm.eventually_nhds,
    ht.eventually hHinv_sm.eventually_nhds, ht.eventually hEnew_sm.eventually_nhds,
    ht.eventually hQnew_c.eventually_nhds,
    ht.eventually st.equivRem.eventually_nhds, ht.eventually hequiv_new.eventually_nhds,
    st.fixesZero, hQnew_z, st.linearPart, hhom_id, st.vanish] with
    p hQp_nb hEp_nb hKp_nb hHp_nb hHip_nb hEnp_nb hcp heq_old heq_new hfzp hzp hlp hhi hvp hδ

  have hdp : ∀ q : CState × CPar, H q = q.1 + q.2.2 ^ 5 • Kpoly q := hH_def
  have hQp := hQp_nb.self_of_nhds
  have hEp := hEp_nb.self_of_nhds
  have hKp := hKp_nb.self_of_nhds
  have hHp := hHp_nb.self_of_nhds
  have hHip := hHip_nb.self_of_nhds
  have hEnp := hEnp_nb.self_of_nhds
  let Qp : CState → CState := fun x => st.Q (x, p)
  let Ep : CState → CState := fun x => st.E (x, p)
  let Kp : CState → CState := fun x => Kpoly (x, p)
  let Hp : CState → CState := fun x => H (x, p)
  let Hinvp : CState → CState := fun x => Hinv (x, p)
  let Qnp : CState → CState := fun x => Qnew (x, p)
  let Enp : CState → CState := fun x => Enew (x, p)
  let Dp : CState →L[ℝ] CState := fderiv ℝ Qp 0
  have hQp_sm : SmoothNear Qp 0 := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto 0).eventually hQp_nb] with x hx
    exact hx.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hEp_sm : SmoothNear Ep 0 := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto 0).eventually hEp_nb] with x hx
    exact hx.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hKp_sm : SmoothNear Kp 0 := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto 0).eventually hKp_nb] with x hx
    exact hx.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hHip_sm : SmoothNear Hinvp 0 := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto 0).eventually hHip_nb] with x hx
    exact hx.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hEnp_sm : SmoothNear Enp 0 := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto 0).eventually hEnp_nb] with x hx
    exact hx.comp x (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨CK, hCKp, hCK⟩ := smooth_poly_homog_bound (by omega : 1 ≤ d) (fun s x => hK_hom s x p) hKp_sm
  obtain ⟨CdK, hCdKp, hCdK⟩ := smooth_poly_fderiv_bound hd (fun s x => hK_hom s x p) hKp_sm
  have hKp_O : Kp =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ d :=
    IsBigO.of_bound CK (hCK.mono fun u hu => by rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) d)])
  -- 1. Qp(u) - Dp u = O(‖u‖²), hence Qp(u) = O(‖u‖)
  have hQp_quad : (fun u => Qp u - Dp u) =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ 2 := by
    have hc2 := (hQp_sm.atBase.continuousAt_iteratedFDeriv (by simp : ((2 : ℕ) : ℕ∞ω) ≤ ∞)).norm
    obtain ⟨M, hMp, hM⟩ : ∃ M > 0, ∀ᶠ x in 𝓝 (0 : CState), ‖iteratedFDeriv ℝ 2 Qp x‖ ≤ M :=
      ⟨‖iteratedFDeriv ℝ 2 Qp 0‖ + 1, by positivity,
        (hc2.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.mp (hQp_sm.and hM)
    refine IsBigO.of_bound M ?_
    filter_upwards [Metric.ball_mem_nhds (0 : CState) hρ] with u hu
    have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, dist (0 + τ • u) 0 < ρ := fun τ hτ => by
      rw [zero_add, dist_zero_right, norm_smul, Real.norm_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg u) hτ.2).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
    have ht_eq := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := Qp) (x := 0) (y := u)
      (fun τ hτ => (hb (hseg τ hτ)).1.of_le (by simp))
    simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply] at ht_eq
    have hq0 : Qp 0 = 0 := hfzp.1
    rw [hq0, zero_add] at ht_eq
    rw [show Qp u - Dp u = ∫ τ in (0 : ℝ)..1, (1 - τ) ^ 1 • iteratedFDeriv ℝ 2 Qp (τ • u) (fun _ => u) from
      (eq_sub_of_add_eq' ht_eq.symm).symm]
    have hle : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - τ) ^ 1 • iteratedFDeriv ℝ 2 Qp (τ • u) (fun _ => u)‖ ≤ M * ‖u‖ ^ 2 := fun τ hτ => by
      rw [Set.uIoc_of_le zero_le_one] at hτ
      have h1τ : (1 - τ) ^ 1 ≤ 1 := pow_le_one₀ (by linarith [hτ.2]) (by linarith [hτ.1.le])
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith [hτ.2]) 1)]
      have hml := (iteratedFDeriv ℝ 2 Qp (τ • u)).le_opNorm (fun _ => u)
      simp only [Finset.prod_const, Finset.card_fin] at hml
      calc (1 - τ) ^ 1 * ‖iteratedFDeriv ℝ 2 Qp (τ • u) (fun _ => u)‖
          ≤ 1 * (M * ‖u‖ ^ 2) := mul_le_mul h1τ (hml.trans (mul_le_mul_of_nonneg_right
              (hb (by simpa [zero_add] using hseg τ ⟨hτ.1.le, hτ.2⟩)).2 (by positivity))) (norm_nonneg _) zero_le_one
        _ = M * ‖u‖ ^ 2 := one_mul _
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) 2)]
    simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hle
  -- 2. Qp(Hp u) - Qp u - p.2^5 • Dp(Kp u) = O(‖u‖^{d+1})
  have hterm1 : (fun u => Qp (Hp u) - Qp u - p.2 ^ 5 • Dp (Kp u)) =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ (d + 1) := by
    have hDQp_lin : (fun x => fderiv ℝ Qp x - Dp) =O[𝓝 (0 : CState)] fun x => ‖x‖ := by
      have hd' := (hQp_sm.atBase.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
      simpa using hd'.isBigO_sub.norm_right
    obtain ⟨CQ, hCQp, hCQ⟩ := hDQp_lin.exists_pos
    obtain ⟨r1, hr1, hb1⟩ := Metric.eventually_nhds_iff.mp (hQp_sm.and hCQ.bound)
    have hHp_t : Tendsto Hp (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt Hp 0 := (hHp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
      have ht' := hc.tendsto; rwa [show Hp 0 = 0 from hzp.2.1] at ht'
    have hdu_ev : ∀ᶠ u in 𝓝 (0 : CState), ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        dist (u + (s * p.2 ^ 5) • Kp u) 0 < r1 ∧ ‖u + (s * p.2 ^ 5) • Kp u‖ ≤ 2 * ‖u‖ := by
      have hsmall : ∀ᶠ u in 𝓝 (0 : CState), ‖p.2 ^ 5 • Kp u‖ ≤ ‖u‖ := by
        filter_upwards [hCK, Metric.ball_mem_nhds (0 : CState) (lt_min one_pos (show 0 < (max 1 (|p.2| ^ 5 * CK))⁻¹ by positivity))] with u hu hball
        have hn1 : ‖u‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hball; exact (hball.trans_le (min_le_left _ _)).le
        have hnb : ‖u‖ ≤ (max 1 (|p.2| ^ 5 * CK))⁻¹ := by
          rw [Metric.mem_ball, dist_zero_right] at hball; exact (hball.trans_le (min_le_right _ _)).le
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
        calc |p.2| ^ 5 * ‖Kp u‖ ≤ |p.2| ^ 5 * (CK * ‖u‖ ^ d) := by gcongr
          _ = (|p.2| ^ 5 * CK) * ‖u‖ ^ (d - 1) * ‖u‖ := by
              rw [show ‖u‖ ^ d = ‖u‖ ^ (d - 1) * ‖u‖ by
                rw [← pow_succ, show d - 1 + 1 = d by omega]]; ring
          _ ≤ max 1 (|p.2| ^ 5 * CK) * ‖u‖ * ‖u‖ := by
              have h1 : ‖u‖ ^ (d - 1) ≤ ‖u‖ := by
                simpa using pow_le_pow_of_le_one (norm_nonneg u) hn1 (show 1 ≤ d - 1 by omega)
              have h2 : |p.2| ^ 5 * CK ≤ max 1 (|p.2| ^ 5 * CK) := le_max_right _ _
              gcongr
          _ ≤ max 1 (|p.2| ^ 5 * CK) * (max 1 (|p.2| ^ 5 * CK))⁻¹ * ‖u‖ := by gcongr
          _ = ‖u‖ := by rw [mul_inv_cancel₀ (by positivity), one_mul]
      filter_upwards [hsmall, Metric.ball_mem_nhds (0 : CState) (half_pos hr1)] with u hsm hu s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have h2 : ‖u + (s * p.2 ^ 5) • Kp u‖ ≤ 2 * ‖u‖ := by
        have hs_le : ‖(s * p.2 ^ 5) • Kp u‖ ≤ ‖p.2 ^ 5 • Kp u‖ := by
          rw [mul_smul, norm_smul, Real.norm_of_nonneg hs.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hs.2
        linarith [norm_add_le u ((s * p.2 ^ 5) • Kp u)]
      have hu_r : ‖u‖ < r1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      exact ⟨by rw [dist_zero_right]; linarith, h2⟩
    refine IsBigO.of_bound (2 * CQ * |p.2| ^ 5 * CK) ?_
    filter_upwards [hdu_ev, hCK] with u hdu hku
    have hHp_u : Hp u = u + p.2 ^ 5 • Kp u := hdp (u, p)
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => Qp (u + (τ * p.2 ^ 5) • Kp u) - (τ * p.2 ^ 5) • Dp (Kp u))
          (p.2 ^ 5 • (fderiv ℝ Qp (u + (s * p.2 ^ 5) • Kp u) (Kp u) - Dp (Kp u))) s := fun s hs => by
      have harg_d : HasDerivAt (fun τ : ℝ => u + (τ * p.2 ^ 5) • Kp u) (p.2 ^ 5 • Kp u) s :=
        (((hasDerivAt_id s).mul_const (p.2 ^ 5)).smul_const (Kp u)).const_add u |>.congr_deriv (by simp)
      have h1 := ((hb1 (hdu s hs).1).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s harg_d
      have h2 : HasDerivAt (fun τ : ℝ => (τ * p.2 ^ 5) • Dp (Kp u)) (p.2 ^ 5 • Dp (Kp u)) s :=
        (((hasDerivAt_id s).mul_const (p.2 ^ 5)).smul_const (Dp (Kp u))).congr_deriv (by simp)
      exact (h1.sub h2).congr_deriv (by simp [map_smul, smul_sub])
    have hc : ContinuousOn (fun s : ℝ =>
        p.2 ^ 5 • (fderiv ℝ Qp (u + (s * p.2 ^ 5) • Kp u) (Kp u) - Dp (Kp u))) (Set.uIcc 0 1) := by
      intro s hs
      have hfd := ((hb1 (hdu s hs).1).1.fderiv_right (m := 1) (by simp)).continuousAt
      have hc1 := (ContinuousAt.comp (g := fderiv ℝ Qp) (f := fun τ : ℝ => u + (τ * p.2 ^ 5) • Kp u)
        hfd (by fun_prop)).clm_apply (continuousAt_const (y := Kp u))
      exact ((hc1.sub continuousAt_const).const_smul (p.2 ^ 5)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have hsub_eq : Qp (Hp u) - Qp u - p.2 ^ 5 • Dp (Kp u) =
        ∫ s in (0 : ℝ)..1, p.2 ^ 5 • (fderiv ℝ Qp (u + (s * p.2 ^ 5) • Kp u) (Kp u) - Dp (Kp u)) := by
      rw [hHp_u, hftc]; simp; abel
    rw [hsub_eq, Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) (d + 1))]
    have hle : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖p.2 ^ 5 • (fderiv ℝ Qp (u + (s * p.2 ^ 5) • Kp u) (Kp u) - Dp (Kp u))‖ ≤
          2 * CQ * |p.2| ^ 5 * CK * ‖u‖ ^ (d + 1) := fun s hs => by
      have ⟨hdist, h2u⟩ := hdu s (Set.uIoc_subset_uIcc hs)
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      have hbd := (hb1 hdist).2
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hbd
      have hop := (fderiv ℝ Qp (u + (s * p.2 ^ 5) • Kp u) - Dp).le_opNorm (Kp u)
      calc |p.2| ^ 5 * ‖(fderiv ℝ Qp (u + (s * p.2 ^ 5) • Kp u) - Dp) (Kp u)‖
          ≤ |p.2| ^ 5 * (‖fderiv ℝ Qp (u + (s * p.2 ^ 5) • Kp u) - Dp‖ * ‖Kp u‖) := by gcongr
        _ ≤ |p.2| ^ 5 * ((CQ * (2 * ‖u‖)) * (CK * ‖u‖ ^ d)) := by
            have := hbd.trans (mul_le_mul_of_nonneg_left h2u hCQp.le); gcongr
        _ = 2 * CQ * |p.2| ^ 5 * CK * ‖u‖ ^ (d + 1) := by rw [pow_succ]; ring
    simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hle
  -- 3. Kp(Qp u) - Kp(Dp u) = O(‖u‖^{d+1})
  have hterm2 : (fun u => Kp (Qp u) - Kp (Dp u)) =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ (d + 1) := by
    obtain ⟨CM, hCMp, hCM⟩ := hQp_quad.exists_pos
    obtain ⟨r1, hr1, hb1⟩ := Metric.eventually_nhds_iff.mp (hKp_sm.and hCdK)
    have hQp_t : Tendsto Qp (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt Qp 0 := (hQp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
      have ht' := hc.tendsto; rwa [show Qp 0 = 0 from hfzp.1] at ht'
    have hDp_t : Tendsto Dp (𝓝 0) (𝓝 0) := by simpa using Dp.continuous.tendsto 0
    have hbd_seg : ∀ᶠ u in 𝓝 (0 : CState), ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        dist (Dp u + s • (Qp u - Dp u)) 0 < r1 ∧ ‖Dp u + s • (Qp u - Dp u)‖ ≤ (‖Dp‖ + 1) * ‖u‖ := by
      have hsmall : ∀ᶠ u in 𝓝 (0 : CState), ‖Qp u - Dp u‖ ≤ ‖u‖ := by
        filter_upwards [hCM.bound, Metric.ball_mem_nhds (0 : CState) (inv_pos.mpr hCMp)] with u hu hb
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) 2)] at hu
        have h1 : ‖u‖ ≤ CM⁻¹ := by rw [Metric.mem_ball, dist_zero_right] at hb; exact hb.le
        calc ‖Qp u - Dp u‖ ≤ CM * ‖u‖ ^ 2 := hu
          _ = CM * ‖u‖ * ‖u‖ := by ring
          _ ≤ CM * CM⁻¹ * ‖u‖ := by gcongr
          _ = ‖u‖ := by rw [mul_inv_cancel₀ hCMp.ne', one_mul]
      filter_upwards [hsmall, Metric.ball_mem_nhds (0 : CState)
        (div_pos hr1 (by positivity : 0 < ‖Dp‖ + 1))] with u hsm hb s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have h2 : ‖Dp u + s • (Qp u - Dp u)‖ ≤ (‖Dp‖ + 1) * ‖u‖ := by
        calc ‖Dp u + s • (Qp u - Dp u)‖ ≤ ‖Dp u‖ + ‖s • (Qp u - Dp u)‖ := norm_add_le _ _
          _ ≤ ‖Dp‖ * ‖u‖ + 1 * ‖u‖ := add_le_add (Dp.le_opNorm u) (by
              rw [norm_smul, Real.norm_of_nonneg hs.1]
              exact mul_le_mul hs.2 hsm (norm_nonneg _) zero_le_one)
          _ = (‖Dp‖ + 1) * ‖u‖ := by ring
      have hu_r : (‖Dp‖ + 1) * ‖u‖ < r1 := by
        have := Metric.mem_ball.mp hb; rw [dist_zero_right] at this
        rwa [lt_div_iff₀' (by positivity : 0 < ‖Dp‖ + 1)] at this
      exact ⟨by rw [dist_zero_right]; linarith, h2⟩
    refine IsBigO.of_bound (CdK * (‖Dp‖ + 1) ^ (d - 1) * CM) ?_
    filter_upwards [hbd_seg, hCM.bound] with u hseg hcm
    have hd_s : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => Kp (Dp u + τ • (Qp u - Dp u)))
          (fderiv ℝ Kp (Dp u + s • (Qp u - Dp u)) (Qp u - Dp u)) s := fun s hs =>
      HasFDerivAt.comp_hasDerivAt (l := Kp) (f := fun τ : ℝ => Dp u + τ • (Qp u - Dp u)) s
        ((hb1 (hseg s hs).1).1.differentiableAt (by simp)).hasFDerivAt
        (((hasDerivAt_id s).smul_const (Qp u - Dp u)).const_add (Dp u) |>.congr_deriv (one_smul _ _))
    have hc_s : ContinuousOn (fun s : ℝ =>
        fderiv ℝ Kp (Dp u + s • (Qp u - Dp u)) (Qp u - Dp u)) (Set.uIcc 0 1) := by
      intro s hs
      have hfd := ((hb1 (hseg s hs).1).1.fderiv_right (m := 1) (by simp)).continuousAt
      exact ((ContinuousAt.comp (g := fderiv ℝ Kp) (f := fun τ : ℝ => Dp u + τ • (Qp u - Dp u))
        hfd (by fun_prop)).clm_apply continuousAt_const).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_s hc_s.intervalIntegrable
    rw [show Kp (Qp u) - Kp (Dp u) = ∫ s in (0 : ℝ)..1,
        fderiv ℝ Kp (Dp u + s • (Qp u - Dp u)) (Qp u - Dp u) by simpa using hftc.symm,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) (d + 1))]
    have hle : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖fderiv ℝ Kp (Dp u + s • (Qp u - Dp u)) (Qp u - Dp u)‖ ≤
          CdK * (‖Dp‖ + 1) ^ (d - 1) * CM * ‖u‖ ^ (d + 1) := fun s hs => by
      have ⟨hdist, h2u⟩ := hseg s (Set.uIoc_subset_uIcc hs)
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) 2)] at hcm
      have hbd := (hb1 hdist).2
      calc ‖fderiv ℝ Kp (Dp u + s • (Qp u - Dp u)) (Qp u - Dp u)‖
          ≤ ‖fderiv ℝ Kp (Dp u + s • (Qp u - Dp u))‖ * ‖Qp u - Dp u‖ := (fderiv ℝ Kp _).le_opNorm _
        _ ≤ (CdK * ((‖Dp‖ + 1) * ‖u‖) ^ (d - 1)) * (CM * ‖u‖ ^ 2) := by
            have := hbd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2u (d - 1)) hCdKp.le)
            gcongr
        _ = CdK * (‖Dp‖ + 1) ^ (d - 1) * CM * ‖u‖ ^ (d + 1) := by
            rw [mul_pow, show d + 1 = (d - 1) + 2 by omega, pow_add]; ring
    simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hle
  -- 4. Qnp u - Qp u - p.2^5 • (Dp(Kp u) - Kp(Dp u)) = O(‖u‖^{d+1})
  have hdiff_H : (fun u => Qp (Hp u) - Hp (Qp u) - p.2 ^ 5 • (Dp (Kp u) - Kp (Dp u)))
      =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ (d + 1) := by
    refine (hterm1.sub (hterm2.const_smul_left (p.2 ^ 5))).congr' (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun _ => rfl)
    dsimp only [Pi.sub_apply, Pi.smul_apply]
    rw [show Hp (Qp u) = Qp u + p.2 ^ 5 • Kp (Qp u) from hdp (Qp u, p), smul_sub, smul_sub]; abel
  have hHinv_err : (fun u => (Qnp u - Qp u) - (Qp (Hp u) - Hp (Qp u)))
      =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ (d + 1) := by
    have hQnp_sm : SmoothNear Qnp 0 := by
      have ht' : Tendsto (fun x : CState => (x, p)) (𝓝 0) (𝓝 (0, p)) :=
        (continuous_id.prodMk continuous_const).tendsto 0
      have h1' : Tendsto Hp (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt Hp 0 := (hHp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
        have ht'' := hc.tendsto; rwa [show Hp 0 = 0 from hzp.2.1] at ht''
      have h2' : Tendsto (fun x => Qp (Hp x)) (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt Qp 0 := (hQp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
        have ht'' := hc.tendsto.comp h1'; rwa [show Qp 0 = 0 from hfzp.1] at ht''
      have hQH_t : Tendsto (fun x : CState => (Qp (Hp x), p)) (𝓝 0) (𝓝 (0, p)) :=
        h2'.prodMk_nhds tendsto_const_nhds
      filter_upwards [ht'.eventually hHp_nb, (h1'.prodMk_nhds tendsto_const_nhds).eventually hQp_nb,
        hQH_t.eventually hHip_nb] with x h1 h2 h3
      have hsm_c : ContDiffAt ℝ ∞ (fun y : CState => Hinvp (Qp (Hp y))) x :=
        (h3.comp x (((h2.comp (Hp x) (contDiffAt_id.prodMk contDiffAt_const)).comp x
          (h1.comp x (contDiffAt_id.prodMk contDiffAt_const))).prodMk contDiffAt_const))
      exact hsm_c.congr_of_eventuallyEq (Eventually.of_forall fun y => hQnew_def (y, p))
    have hQnp_t : Tendsto (fun u : CState => (Qnp u, p)) (𝓝 0) (𝓝 (0, p)) := by
      have h1' : Tendsto Qnp (𝓝 0) (𝓝 0) := by
        have ht'' := hQnp_sm.atBase.continuousAt.tendsto; rwa [show Qnp 0 = 0 from hzp.1] at ht''
      exact h1'.prodMk_nhds tendsto_const_nhds
    have hQ_t : Tendsto (fun u : CState => (Qp u, p)) (𝓝 0) (𝓝 (0, p)) := by
      have h1' : Tendsto Qp (𝓝 0) (𝓝 0) := by
        have ht'' := hQp_sm.atBase.continuousAt.tendsto; rwa [show Qp 0 = 0 from hfzp.1] at ht''
      exact h1'.prodMk_nhds tendsto_const_nhds
    have heq_id : ∀ᶠ u in 𝓝 (0 : CState),
        (Qnp u - Qp u) - (Qp (Hp u) - Hp (Qp u)) = -(p.2 ^ 5 • (Kp (Qnp u) - Kp (Qp u))) := by
      filter_upwards [((continuous_id.prodMk continuous_const).tendsto 0).eventually hcp] with u hcu
      have hA : Qp (Hp u) = Qnp u + p.2 ^ 5 • Kp (Qnp u) := hcu.2.2.1.symm.trans (hdp (Qnp u, p))
      have hB : Hp (Qp u) = Qp u + p.2 ^ 5 • Kp (Qp u) := hdp (Qp u, p)
      rw [hA, hB, smul_sub]; abel
    -- Bound ‖Qnp u‖ ≤ M0 ‖u‖, ‖Qp u‖ ≤ M0 ‖u‖, and ‖Qnp u - Qp u‖ ≤ M1 ‖u‖^2 (even simpler: M1 ‖u‖^d!)
    have hQnp_O : Qnp =O[𝓝 (0 : CState)] fun u => ‖u‖ := by
      have h := (hQnp_sm.atBase.differentiableAt (by simp)).isBigO_sub.norm_right
      simpa [show Qnp 0 = 0 from hzp.1] using h
    have hQp_O : Qp =O[𝓝 (0 : CState)] fun u => ‖u‖ := by
      have h := (hQp_sm.atBase.differentiableAt (by simp)).isBigO_sub.norm_right
      simpa [show Qp 0 = 0 from hfzp.1] using h
    -- From heq_id and ‖Kp(Qnp u) - Kp(Qp u)‖ ≤ CdK (M0 ‖u‖)^{d-1} ‖Qnp u - Qp u‖, absorb!
    have hKp_lip : ∃ C > 0, ∀ᶠ u in 𝓝 (0 : CState),
        ‖p.2 ^ 5 • (Kp (Qnp u) - Kp (Qp u))‖ ≤ (1 / 2 : ℝ) * ‖Qnp u - Qp u‖ := by
      obtain ⟨M0, hM0p, hM0⟩ := hQnp_O.exists_pos
      obtain ⟨M1, hM1p, hM1⟩ := hQp_O.exists_pos
      let M := max M0 M1
      obtain ⟨r1, hr1, hb1⟩ := Metric.eventually_nhds_iff.mp (hKp_sm.and hCdK)
      have hr_u : ∀ᶠ u in 𝓝 (0 : CState), M * ‖u‖ < r1 ∧
          |p.2| ^ 5 * (CdK * (M * ‖u‖) ^ (d - 1)) ≤ 1 / 2 := by
        have hc1 : Continuous (fun u : CState => M * ‖u‖) := by fun_prop
        have hc2 : Continuous (fun u : CState => |p.2| ^ 5 * (CdK * (M * ‖u‖) ^ (d - 1))) := by fun_prop
        exact (((hc1.tendsto 0).eventually (by simpa using gt_mem_nhds hr1)).and
          ((hc2.tendsto 0).eventually (by
            have hne : d - 1 ≠ 0 := by omega
            have h0 : |p.2| ^ 5 * (CdK * (M * ‖(0 : CState)‖) ^ (d - 1)) = 0 := by
              simp [zero_pow hne]
            rw [h0]; exact gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).mono fun _ h => ⟨h.1, le_of_lt h.2⟩
      refine ⟨1, one_pos, ?_⟩
      filter_upwards [hM0.bound, hM1.bound, hr_u] with u hu0 hu1 ⟨hru, hhalf⟩
      rw [norm_norm] at hu0 hu1
      have hn0 : ‖Qnp u‖ ≤ M * ‖u‖ := hu0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
      have hn1 : ‖Qp u‖ ≤ M * ‖u‖ := hu1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u))
      have hseg : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          dist (Qp u + s • (Qnp u - Qp u)) 0 < r1 ∧ ‖Qp u + s • (Qnp u - Qp u)‖ ≤ M * ‖u‖ := fun s hs => by
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hconv : Qp u + s • (Qnp u - Qp u) = (1 - s) • Qp u + s • Qnp u := by
          rw [sub_smul, one_smul, smul_sub]; abel
        have hle : ‖Qp u + s • (Qnp u - Qp u)‖ ≤ M * ‖u‖ := by
          rw [hconv]
          calc ‖(1 - s) • Qp u + s • Qnp u‖
              ≤ (1 - s) * ‖Qp u‖ + s * ‖Qnp u‖ := by
                simpa [norm_smul, Real.norm_of_nonneg (by linarith [hs.2] : 0 ≤ 1 - s),
                  Real.norm_of_nonneg hs.1] using norm_add_le ((1 - s) • Qp u) (s • Qnp u)
            _ ≤ (1 - s) * (M * ‖u‖) + s * (M * ‖u‖) :=
                add_le_add (mul_le_mul_of_nonneg_left hn1 (by linarith [hs.2]))
                  (mul_le_mul_of_nonneg_left hn0 hs.1)
            _ = M * ‖u‖ := by ring
        exact ⟨by rw [dist_zero_right]; linarith, hle⟩
      have hd_s : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun τ : ℝ => Kp (Qp u + τ • (Qnp u - Qp u)))
            (fderiv ℝ Kp (Qp u + s • (Qnp u - Qp u)) (Qnp u - Qp u)) s := fun s hs =>
        HasFDerivAt.comp_hasDerivAt (l := Kp) (f := fun τ : ℝ => Qp u + τ • (Qnp u - Qp u)) s
          ((hb1 (hseg s hs).1).1.differentiableAt (by simp)).hasFDerivAt
          (((hasDerivAt_id s).smul_const (Qnp u - Qp u)).const_add (Qp u) |>.congr_deriv (one_smul _ _))
      have hc_s : ContinuousOn (fun s : ℝ =>
          fderiv ℝ Kp (Qp u + s • (Qnp u - Qp u)) (Qnp u - Qp u)) (Set.uIcc 0 1) := by
        intro s hs
        have hfd := ((hb1 (hseg s hs).1).1.fderiv_right (m := 1) (by simp)).continuousAt
        exact ((ContinuousAt.comp (g := fderiv ℝ Kp) (f := fun τ : ℝ => Qp u + τ • (Qnp u - Qp u))
          hfd (by fun_prop)).clm_apply continuousAt_const).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_s hc_s.intervalIntegrable
      have hdiff_k : ‖Kp (Qnp u) - Kp (Qp u)‖ ≤ CdK * (M * ‖u‖) ^ (d - 1) * ‖Qnp u - Qp u‖ := by
        rw [show Kp (Qnp u) - Kp (Qp u) = ∫ s in (0 : ℝ)..1,
            fderiv ℝ Kp (Qp u + s • (Qnp u - Qp u)) (Qnp u - Qp u) by simpa using hftc.symm]
        have hle : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
            ‖fderiv ℝ Kp (Qp u + s • (Qnp u - Qp u)) (Qnp u - Qp u)‖ ≤
              CdK * (M * ‖u‖) ^ (d - 1) * ‖Qnp u - Qp u‖ := fun s hs => by
          have ⟨hdist, h2u⟩ := hseg s (Set.uIoc_subset_uIcc hs)
          calc ‖fderiv ℝ Kp (Qp u + s • (Qnp u - Qp u)) (Qnp u - Qp u)‖
              ≤ ‖fderiv ℝ Kp (Qp u + s • (Qnp u - Qp u))‖ * ‖Qnp u - Qp u‖ := (fderiv ℝ Kp _).le_opNorm _
            _ ≤ (CdK * (M * ‖u‖) ^ (d - 1)) * ‖Qnp u - Qp u‖ := by
                have hbd := (hb1 hdist).2
                have := hbd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2u (d - 1)) hCdKp.le)
                gcongr
        simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hle
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      calc |p.2| ^ 5 * ‖Kp (Qnp u) - Kp (Qp u)‖
          ≤ |p.2| ^ 5 * (CdK * (M * ‖u‖) ^ (d - 1) * ‖Qnp u - Qp u‖) := by gcongr
        _ = (|p.2| ^ 5 * (CdK * (M * ‖u‖) ^ (d - 1))) * ‖Qnp u - Qp u‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖Qnp u - Qp u‖ := by gcongr
    -- Also Qnp u - Qp u = O(‖u‖^d) by absorbing (1/2) ‖Qnp u - Qp u‖
    have hQ_K_d : (fun u => Qp (Hp u) - Hp (Qp u)) =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ d := by
      have hPd_O : (fun u => -(p.2 ^ 6 • ((d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d Ep 0 (fun _ => u))))
          =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ d := by
        refine IsBigO.of_bound (|p.2| ^ 6 * (d.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ d Ep 0‖)
          (Eventually.of_forall fun u => ?_)
        rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, abs_pow,
          Real.norm_of_nonneg (by positivity : 0 ≤ (d.factorial : ℝ)⁻¹),
          Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) d)]
        have hml := (iteratedFDeriv ℝ d Ep 0).le_opNorm (fun _ => u)
        simp only [Finset.prod_const, Finset.card_fin] at hml
        calc |p.2| ^ 6 * ((d.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ d Ep 0 (fun _ => u)‖)
            ≤ |p.2| ^ 6 * ((d.factorial : ℝ)⁻¹ * (‖iteratedFDeriv ℝ d Ep 0‖ * ‖u‖ ^ d)) := by gcongr
          _ = _ := by ring
      have hlin_O : (fun u => p.2 ^ 5 • (Dp (Kp u) - Kp (Dp u))) =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ d := by
        refine hPd_O.congr' (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun _ => rfl)
        dsimp only
        have h := hhi u
        rw [show (fun x => st.E (x, p)) = Ep from rfl] at h
        have hDp_eq : ∀ v : CState, Dp v = (st.lam p * v.1, st.lam3 p * v.2) := hlp
        rw [hDp_eq (Kp u), show Dp u = (st.lam p * u.1, st.lam3 p * u.2) from hDp_eq u]
        have hneg : (st.lam p * (Kp u).1, st.lam3 p * (Kp u).2) - Kp (st.lam p * u.1, st.lam3 p * u.2) =
            -(p.2 • ((d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d Ep 0 (fun _ => u))) := by
          rw [← h]; abel
        rw [hneg, smul_neg, smul_smul, smul_smul, smul_smul]; congr 1
      have hdp1_d : (fun u : CState => ‖u‖ ^ (d + 1)) =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ d :=
        IsBigO.of_bound 1 (by
          filter_upwards [Metric.ball_mem_nhds (0 : CState) one_pos] with u hu
          have h1 : ‖u‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hu; exact hu.le
          rw [one_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) (d + 1)),
            Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) d)]
          calc ‖u‖ ^ (d + 1) = ‖u‖ ^ d * ‖u‖ := by ring
            _ ≤ ‖u‖ ^ d * 1 := by gcongr
            _ = ‖u‖ ^ d := mul_one _)
      exact ((hdiff_H.trans hdp1_d).add hlin_O).congr (fun u => by abel) (fun _ => rfl)
    obtain ⟨_, _, hklip⟩ := hKp_lip
    obtain ⟨C_diff, hCdp, hCd⟩ := hQ_K_d.exists_pos
    have hQnp_sub_O : (fun u => Qnp u - Qp u) =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ d := by
      refine IsBigO.of_bound (2 * C_diff) ?_
      filter_upwards [heq_id, hklip, hCd.bound] with u heq hkl hcd
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) d)] at hcd ⊢
      have htri : ‖Qnp u - Qp u‖ ≤ ‖Qp (Hp u) - Hp (Qp u)‖ + ‖p.2 ^ 5 • (Kp (Qnp u) - Kp (Qp u))‖ := by
        have := norm_add_le (Qp (Hp u) - Hp (Qp u)) (-(p.2 ^ 5 • (Kp (Qnp u) - Kp (Qp u))))
        rw [norm_neg] at this
        rwa [show Qp (Hp u) - Hp (Qp u) + -(p.2 ^ 5 • (Kp (Qnp u) - Kp (Qp u))) = Qnp u - Qp u by
          have : Qnp u - Qp u = Qp (Hp u) - Hp (Qp u) - p.2 ^ 5 • (Kp (Qnp u) - Kp (Qp u)) := by
            rw [sub_eq_iff_eq_add.mp heq]; abel
          rw [this]; abel] at this
      linarith
    -- Now refine hKp_lip to O(‖u‖^{2d-1}) = O(‖u‖^{d+1})!
    obtain ⟨M0, hM0p, hM0⟩ := hQnp_O.exists_pos
    obtain ⟨M1, hM1p, hM1⟩ := hQp_O.exists_pos
    obtain ⟨C_sub, _, hCsub⟩ := hQnp_sub_O.exists_pos
    let M := max M0 M1
    obtain ⟨r1, hr1, hb1⟩ := Metric.eventually_nhds_iff.mp (hKp_sm.and hCdK)
    refine IsBigO.of_bound (|p.2| ^ 5 * CdK * M ^ (d - 1) * C_sub) ?_
    filter_upwards [heq_id, hM0.bound, hM1.bound, hCsub.bound,
      Metric.ball_mem_nhds (0 : CState) (lt_min one_pos (div_pos hr1 (by positivity : 0 < M)))]
      with u heq hu0 hu1 hsub hb
    have hn1_le : ‖u‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hb; exact (hb.trans_le (min_le_left _ _)).le
    have hru : M * ‖u‖ < r1 := by
      have := Metric.mem_ball.mp hb; rw [dist_zero_right] at this
      have := this.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀' (by positivity : 0 < M)] at this
    rw [norm_norm] at hu0 hu1
    have hn0 : ‖Qnp u‖ ≤ M * ‖u‖ := hu0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
    have hn1 : ‖Qp u‖ ≤ M * ‖u‖ := hu1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u))
    have hseg : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        dist (Qp u + s • (Qnp u - Qp u)) 0 < r1 ∧ ‖Qp u + s • (Qnp u - Qp u)‖ ≤ M * ‖u‖ := fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hconv : Qp u + s • (Qnp u - Qp u) = (1 - s) • Qp u + s • Qnp u := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hle : ‖Qp u + s • (Qnp u - Qp u)‖ ≤ M * ‖u‖ := by
        rw [hconv]
        calc ‖(1 - s) • Qp u + s • Qnp u‖
            ≤ (1 - s) * ‖Qp u‖ + s * ‖Qnp u‖ := by
              simpa [norm_smul, Real.norm_of_nonneg (by linarith [hs.2] : 0 ≤ 1 - s),
                Real.norm_of_nonneg hs.1] using norm_add_le ((1 - s) • Qp u) (s • Qnp u)
          _ ≤ (1 - s) * (M * ‖u‖) + s * (M * ‖u‖) :=
              add_le_add (mul_le_mul_of_nonneg_left hn1 (by linarith [hs.2]))
                (mul_le_mul_of_nonneg_left hn0 hs.1)
          _ = M * ‖u‖ := by ring
      exact ⟨by rw [dist_zero_right]; linarith, hle⟩
    have hd_s : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => Kp (Qp u + τ • (Qnp u - Qp u)))
          (fderiv ℝ Kp (Qp u + s • (Qnp u - Qp u)) (Qnp u - Qp u)) s := fun s hs =>
      HasFDerivAt.comp_hasDerivAt (l := Kp) (f := fun τ : ℝ => Qp u + τ • (Qnp u - Qp u)) s
        ((hb1 (hseg s hs).1).1.differentiableAt (by simp)).hasFDerivAt
        (((hasDerivAt_id s).smul_const (Qnp u - Qp u)).const_add (Qp u) |>.congr_deriv (one_smul _ _))
    have hc_s : ContinuousOn (fun s : ℝ =>
        fderiv ℝ Kp (Qp u + s • (Qnp u - Qp u)) (Qnp u - Qp u)) (Set.uIcc 0 1) := by
      intro s hs
      have hfd := ((hb1 (hseg s hs).1).1.fderiv_right (m := 1) (by simp)).continuousAt
      exact ((ContinuousAt.comp (g := fderiv ℝ Kp) (f := fun τ : ℝ => Qp u + τ • (Qnp u - Qp u))
        hfd (by fun_prop)).clm_apply continuousAt_const).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_s hc_s.intervalIntegrable
    have hdiff_k : ‖Kp (Qnp u) - Kp (Qp u)‖ ≤ CdK * (M * ‖u‖) ^ (d - 1) * ‖Qnp u - Qp u‖ := by
      rw [show Kp (Qnp u) - Kp (Qp u) = ∫ s in (0 : ℝ)..1,
          fderiv ℝ Kp (Qp u + s • (Qnp u - Qp u)) (Qnp u - Qp u) by simpa using hftc.symm]
      have hle : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
          ‖fderiv ℝ Kp (Qp u + s • (Qnp u - Qp u)) (Qnp u - Qp u)‖ ≤
            CdK * (M * ‖u‖) ^ (d - 1) * ‖Qnp u - Qp u‖ := fun s hs => by
        have ⟨hdist, h2u⟩ := hseg s (Set.uIoc_subset_uIcc hs)
        calc ‖fderiv ℝ Kp (Qp u + s • (Qnp u - Qp u)) (Qnp u - Qp u)‖
            ≤ ‖fderiv ℝ Kp (Qp u + s • (Qnp u - Qp u))‖ * ‖Qnp u - Qp u‖ := (fderiv ℝ Kp _).le_opNorm _
          _ ≤ (CdK * (M * ‖u‖) ^ (d - 1)) * ‖Qnp u - Qp u‖ := by
              have hbd := (hb1 hdist).2
              have := hbd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2u (d - 1)) hCdKp.le)
              gcongr
      simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hle
    rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_pow,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) (d + 1))]
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) d)] at hsub
    have hpow_le : ‖u‖ ^ (d - 1) * ‖u‖ ^ d ≤ ‖u‖ ^ (d + 1) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg u) hn1_le (by omega)
    have hbd_sub : ‖Kp (Qnp u) - Kp (Qp u)‖ ≤ CdK * (M * ‖u‖) ^ (d - 1) * (C_sub * ‖u‖ ^ d) :=
      hdiff_k.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
    calc |p.2| ^ 5 * ‖Kp (Qnp u) - Kp (Qp u)‖
        ≤ |p.2| ^ 5 * (CdK * (M * ‖u‖) ^ (d - 1) * (C_sub * ‖u‖ ^ d)) := by gcongr
      _ = |p.2| ^ 5 * CdK * M ^ (d - 1) * C_sub * (‖u‖ ^ (d - 1) * ‖u‖ ^ d) := by
          rw [mul_pow]; ring
      _ ≤ |p.2| ^ 5 * CdK * M ^ (d - 1) * C_sub * ‖u‖ ^ (d + 1) := by gcongr
  -- 5. Combine everything to get Ep(u) - P_d(u) = O(‖u‖^{d+1}) and Enp(u) = O(‖u‖^{d+1})
  have hEp_tay : (fun u => Ep u - (d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d Ep 0 (fun _ => u))
      =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ (d + 1) := by
    have hc := (hEp_sm.atBase.continuousAt_iteratedFDeriv (by simp : ((d + 1 : ℕ) : ℕ∞ω) ≤ ∞)).norm
    obtain ⟨M, hMp, hM⟩ : ∃ M > 0, ∀ᶠ x in 𝓝 (0 : CState), ‖iteratedFDeriv ℝ (d + 1) Ep x‖ ≤ M :=
      ⟨‖iteratedFDeriv ℝ (d + 1) Ep 0‖ + 1, by positivity,
        (hc.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.mp (hEp_sm.and hM)
    refine IsBigO.of_bound ((d.factorial : ℝ)⁻¹ * M) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : CState) hρ] with u hu
    have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, dist (0 + τ • u) 0 < ρ := fun τ hτ => by
      rw [zero_add, dist_zero_right, norm_smul, Real.norm_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg u) hτ.2).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu)
    have ht_eq := map_add_eq_sum_add_integral_iteratedFDeriv (n := d) (f := Ep) (x := 0) (y := u)
      (fun τ hτ => (hb (hseg τ hτ)).1.of_le (by simp))
    simp only [zero_add] at ht_eq
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
      rw [hvp j (Finset.mem_range.mp hj) u, smul_zero], zero_add] at ht_eq
    rw [show Ep u - (d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d Ep 0 (fun _ => u) =
        (d.factorial : ℝ)⁻¹ • ∫ τ in (0 : ℝ)..1, (1 - τ) ^ d • iteratedFDeriv ℝ (d + 1) Ep (τ • u) (fun _ => u) by
      exact (eq_sub_of_add_eq' ht_eq.symm).symm]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (d.factorial : ℝ)⁻¹),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg u) (d + 1))]
    have hle : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - τ) ^ d • iteratedFDeriv ℝ (d + 1) Ep (τ • u) (fun _ => u)‖ ≤ M * ‖u‖ ^ (d + 1) := fun τ hτ => by
      rw [Set.uIoc_of_le zero_le_one] at hτ
      have h1τ : (1 - τ) ^ d ≤ 1 := pow_le_one₀ (by linarith [hτ.2]) (by linarith [hτ.1.le])
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith [hτ.2]) d)]
      have hml := (iteratedFDeriv ℝ (d + 1) Ep (τ • u)).le_opNorm (fun _ => u)
      simp only [Finset.prod_const, Finset.card_fin] at hml
      calc (1 - τ) ^ d * ‖iteratedFDeriv ℝ (d + 1) Ep (τ • u) (fun _ => u)‖
          ≤ 1 * (M * ‖u‖ ^ (d + 1)) := mul_le_mul h1τ (hml.trans (mul_le_mul_of_nonneg_right
              (hb (by simpa [zero_add] using hseg τ ⟨hτ.1.le, hτ.2⟩)).2 (by positivity))) (norm_nonneg _) zero_le_one
        _ = M * ‖u‖ ^ (d + 1) := one_mul _
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
    simp only [sub_zero, abs_one, mul_one] at hint
    calc (d.factorial : ℝ)⁻¹ * _ ≤ (d.factorial : ℝ)⁻¹ * (M * ‖u‖ ^ (d + 1)) := by gcongr
      _ = _ := by ring
  have hQnp_diff_O : (fun u => Qnp u - Qp u + p.2 ^ 6 • ((d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d Ep 0 (fun _ => u)))
      =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ (d + 1) := by
    refine (hHinv_err.add hdiff_H).congr' (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun _ => rfl)
    dsimp only [Pi.add_apply]
    have h := hhi u
    have hDp_eq : ∀ v : CState, Dp v = (st.lam p * v.1, st.lam3 p * v.2) := hlp
    have hlin : p.2 ^ 5 • ((st.lam p * (Kp u).1, st.lam3 p * (Kp u).2) - Kp (st.lam p * u.1, st.lam3 p * u.2)) =
        -(p.2 ^ 6 • ((d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d Ep 0 (fun _ => u))) := by
      have : (st.lam p * (Kp u).1, st.lam3 p * (Kp u).2) - Kp (st.lam p * u.1, st.lam3 p * u.2) =
          -(p.2 • ((d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d Ep 0 (fun _ => u))) := by
        rw [← h]; abel
      rw [this, smul_neg, smul_smul, show p.2 ^ 5 * p.2 = p.2 ^ 6 by ring]
    rw [hDp_eq (Kp u), show Dp u = (st.lam p * u.1, st.lam3 p * u.2) from hDp_eq u, hlin]; abel
  have hQnp_rem_O : (fun u => Qnp u - projP Qnp u) =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ (d + 1) := by
    let G : CState → CState := fun u =>
      (Qnp u - Qp u + p.2 ^ 6 • ((d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d Ep 0 (fun _ => u))) +
        p.2 ^ 6 • (Ep u - (d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d Ep 0 (fun _ => u))
    have hQnp_sm' : SmoothNear Qnp 0 := by
      have ht' : Tendsto (fun x : CState => (x, p)) (𝓝 0) (𝓝 (0, p)) :=
        (continuous_id.prodMk continuous_const).tendsto 0
      have h1' : Tendsto Hp (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt Hp 0 := (hHp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
        have ht'' := hc.tendsto; rwa [show Hp 0 = 0 from hzp.2.1] at ht''
      have h2' : Tendsto (fun x => Qp (Hp x)) (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt Qp 0 := (hQp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
        have ht'' := hc.tendsto.comp h1'; rwa [show Qp 0 = 0 from hfzp.1] at ht''
      filter_upwards [ht'.eventually hHp_nb,
        (h1'.prodMk_nhds tendsto_const_nhds).eventually hQp_nb,
        (h2'.prodMk_nhds tendsto_const_nhds).eventually hHip_nb] with x h1 h2 h3
      have hsm_c : ContDiffAt ℝ ∞ (fun y : CState => Hinvp (Qp (Hp y))) x :=
        (h3.comp x (((h2.comp (Hp x) (contDiffAt_id.prodMk contDiffAt_const)).comp x
          (h1.comp x (contDiffAt_id.prodMk contDiffAt_const))).prodMk contDiffAt_const))
      exact hsm_c.congr_of_eventuallyEq (Eventually.of_forall fun y => hQnew_def (y, p))
    have hG_sm : SmoothNear G 0 := by
      have hP_sm : SmoothNear (fun u => (d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d Ep 0 (fun _ => u)) 0 := by
        have hcoord_sm : ∀ (j : Fin 3) (u : CState), ContDiffAt ℝ ∞ (fun x : CState => coordR x j) u := by
          intro j u; fin_cases j
          · exact Complex.reCLM.contDiff.contDiffAt.comp u contDiffAt_fst
          · exact Complex.imCLM.contDiff.contDiffAt.comp u contDiffAt_fst
          · exact contDiffAt_snd
        have hP_eq : (fun u : CState => (d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d Ep 0 (fun _ => u)) =
            fun u => (d.factorial : ℝ)⁻¹ • ∑ τ : Fin d → Fin 3, (∏ i : Fin d, coordR u (τ i)) •
              iteratedFDeriv ℝ d Ep 0 (fun i => basisState (τ i)) := by
          funext u; congr 1
          have h1 : iteratedFDeriv ℝ d Ep 0 (fun _ => u) =
              iteratedFDeriv ℝ d Ep 0 (fun _ => ∑ j : Fin 3, coordR u j • basisState j) := by
            congr 1; funext _; exact state_expand u
          rw [h1, (iteratedFDeriv ℝ d Ep 0).map_sum_finset]
          refine Finset.sum_congr rfl fun τ _ => ?_
          exact (iteratedFDeriv ℝ d Ep 0).map_smul_univ (fun i => coordR u (τ i)) (fun i => basisState (τ i))
        rw [hP_eq]
        exact Eventually.of_forall fun u => by
          have hsum : ContDiffAt ℝ ∞ (fun x : CState =>
              ∑ τ : Fin d → Fin 3, (∏ i : Fin d, coordR x (τ i)) •
                iteratedFDeriv ℝ d Ep 0 (fun i => basisState (τ i))) u :=
            ContDiffAt.sum (s := Finset.univ) fun (τ : Fin d → Fin 3) _ =>
              ContDiffAt.smul (f := fun x : CState => ∏ i : Fin d, coordR x (τ i))
                (g := fun _ : CState => iteratedFDeriv ℝ d Ep 0 (fun i => basisState (τ i)))
                (by
                  classical
                  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
                  | empty => exact contDiffAt_const
                  | @insert i s hi ih =>
                    have heq : (fun x : CState => ∏ j ∈ insert i s, coordR x (τ j)) =
                        fun x : CState => coordR x (τ i) * ∏ j ∈ s, coordR x (τ j) :=
                      funext fun x => Finset.prod_insert hi
                    rw [heq]; exact (hcoord_sm (τ i) u).mul ih) contDiffAt_const
          exact hsum.const_smul (d.factorial : ℝ)⁻¹
      filter_upwards [hQnp_sm', hQp_sm, hEp_sm, hP_sm] with u h1 h2 h3 h4
      exact ((h1.sub h2).add (h4.const_smul (p.2 ^ 6))).add ((h3.sub h4).const_smul (p.2 ^ 6))
    have hG_O : G =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ (d + 1) :=
      hQnp_diff_O.add (hEp_tay.const_smul_left (p.2 ^ 6))
    have hPG_O : projP G =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ (d + 1) :=
      projP_isBigO_pow hG_sm hG_O
    refine (hG_O.sub hPG_O).congr' ?_ (Eventually.of_forall fun _ => rfl)
    obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.mp
      (hQnp_sm'.and (hQp_sm.and (((continuous_id.prodMk continuous_const).tendsto 0).eventually heq_old)))
    filter_upwards [Metric.ball_mem_nhds (0 : CState) hr] with u hu
    have hG_eq2 : ∀ v : CState, G v = Qnp v - Qp v + p.2 ^ 6 • Ep v := fun v => by
      dsimp only [G]; simp only [smul_sub]; abel
    have hG_rot : ∀ t : ℝ, rotS_clm (-t) (G (rotS_clm t u)) =
        rotS_clm (-t) (Qnp (rotS_clm t u)) - rotS_clm (-t) (projP Qp (rotS_clm t u)) := fun t => by
      have hm : dist (rotS_clm t u) 0 < r := by rwa [dist_zero_right, rotS_clm_norm, ← dist_zero_right]
      have heq := (hrb hm).2.2
      change Qp (rotS_clm t u) - projP Qp (rotS_clm t u) = p.2 ^ 6 • Ep (rotS_clm t u) at heq
      rw [hG_eq2, show Qnp (rotS_clm t u) - Qp (rotS_clm t u) + p.2 ^ 6 • Ep (rotS_clm t u) =
        Qnp (rotS_clm t u) - projP Qp (rotS_clm t u) by rw [← heq]; abel, map_sub]
    have hPG : projP G u = projP Qnp u - projP Qp u := by
      unfold projP
      simp_rw [hG_rot, projP_equiv, rotS_clm_neg_comp]
      have hc1 : Continuous (fun t : ℝ => rotS_clm (-t) (Qnp (rotS_clm t u))) :=
        cont_rotConj fun t => (hrb (by rwa [dist_zero_right, rotS_clm_norm, ← dist_zero_right])).1.continuousAt
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne'), one_smul]
      rfl
    have hG_u : G u = Qnp u - projP Qp u := by
      have heq := (hrb (Metric.mem_ball.mp hu)).2.2
      change Qp u - projP Qp u = p.2 ^ 6 • Ep u at heq
      rw [hG_eq2, ← heq]; abel
    rw [hG_u, hPG]; abel
  have hEnp_O : Enp =O[𝓝 (0 : CState)] fun u => ‖u‖ ^ (d + 1) := by
    refine (hQnp_rem_O.const_smul_left (p.2 ^ 6)⁻¹).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto 0).eventually heq_new] with u hu
    have hu' : Qnp u - projP Qnp u = p.2 ^ 6 • Enp u := hu
    dsimp only [Pi.smul_apply]
    rw [hu', inv_smul_smul₀ (pow_ne_zero 6 hδ)]
  exact fun k hk u => diag_iteratedFDeriv_zero_of_isBigO hEnp_sm hEnp_O k hk u

private lemma polyNormStep {K : Input → Sect} {cf : Coeff} {branch : Params → Sect}
    {crit : ℝ → ℝ} {d : ℕ} (ha : 0 < cf.a) (hd : 2 ≤ d)
    (st : PolyNormState K cf branch crit d) :
    Nonempty (PolyNormState K cf branch crit (d + 1)) := by
  have hE_mean : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), projPParam st.E q = 0 := by
    have hPE_sm := projPParam_smooth st.smoothE
    have hne : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), q.2.2 ≠ 0 → projPParam st.E q = 0 := by
      filter_upwards [projPParam_sub_self st.smoothQ, projPParam_congr st.equivRem] with q h1 h2 hδ
      rw [projPParam_smul_delta] at h2
      exact (smul_eq_zero.mp (h2.symm.trans h1)).resolve_left (pow_ne_zero 6 hδ)
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hne.and hPE_sm)
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun q hq => ?_⟩
    by_cases hδ : q.2.2 = 0
    · have hq0 : (q.1, (q.2.1, (0 : ℝ))) = q := by
        cases q with | mk u p => cases p; simp at hδ; subst hδ; rfl
      have hc : ContinuousAt (fun δ : ℝ => projPParam st.E (q.1, (q.2.1, δ))) 0 :=
        ContinuousAt.comp (g := projPParam st.E) (f := fun δ : ℝ => (q.1, (q.2.1, δ)))
          (hq0.symm ▸ (hb hq).2.continuousAt) (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
      have hev : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ), projPParam st.E (q.1, (q.2.1, δ)) = 0 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hq))] with δ hne' hd'
        have hm : dist (q.1, (q.2.1, δ)) (0, 0) < r := by
          rw [Prod.dist_eq, Prod.dist_eq] at hq ⊢
          exact max_lt ((le_max_left _ _).trans_lt hq)
            (max_lt ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hq))
              ((Metric.mem_ball.mp hd').trans_le (sub_le_self r dist_nonneg)))
        exact (hb hm).1 hne'
      have h0 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      rwa [hq0] at h0
    · exact (hb hq).1 hδ
  -- Define degree-d homogeneous part P_d(u, p) and its monomial coefficients c1, c2
  let M1 (p : CPar) : ContinuousMultilinearMap ℝ (fun _ : Fin d => CState) ℂ :=
    (d.factorial : ℝ)⁻¹ • ((ContinuousLinearMap.fst ℝ ℂ ℝ).compContinuousMultilinearMap
      (iteratedFDeriv ℝ d (fun x => st.E (x, p)) 0))
  let M2 (p : CPar) : ContinuousMultilinearMap ℝ (fun _ : Fin d => CState) ℂ :=
    (d.factorial : ℝ)⁻¹ • ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)).compContinuousMultilinearMap
      (iteratedFDeriv ℝ d (fun x => st.E (x, p)) 0))
  let c1 (p : CPar) (σ : Fin d → Fin 3) : ℂ := coeffC (M1 p) σ
  let c2 (p : CPar) (σ : Fin d → Fin 3) : ℂ := coeffC (M2 p) σ
  have hc1_sm : ∀ σ : Fin d → Fin 3, SmoothNear (fun p => c1 p σ) 0 := fun σ => by
    have hterm : ∀ τ : Fin d → Fin 3, SmoothNear (fun p =>
        (∏ i : Fin d, slotCoeff (τ i) (σ i)) * M1 p (fun i => basisState (τ i))) 0 := fun τ => by
      filter_upwards [iteratedFDeriv_slice_basis_smooth st.smoothE τ] with p hp
      exact contDiffAt_const.mul (contDiffAt_const.smul hp.fst)
    filter_upwards [eventually_all.mpr hterm] with p hp
    exact ContDiffAt.sum fun τ _ => hp τ
  have hc2_sm : ∀ σ : Fin d → Fin 3, SmoothNear (fun p => c2 p σ) 0 := fun σ => by
    have hterm : ∀ τ : Fin d → Fin 3, SmoothNear (fun p =>
        (∏ i : Fin d, slotCoeff (τ i) (σ i)) * M2 p (fun i => basisState (τ i))) 0 := fun τ => by
      filter_upwards [iteratedFDeriv_slice_basis_smooth st.smoothE τ] with p hp
      exact contDiffAt_const.mul (contDiffAt_const.smul (Complex.ofRealCLM.contDiff.contDiffAt.comp p hp.snd))
    filter_upwards [eventually_all.mpr hterm] with p hp
    exact ContDiffAt.sum fun τ _ => hp τ
  -- Extract smooth divisors divQ1 (for rotWt ≠ 1) and divQ2 (for rotWt ≠ 0)
  have hdiv_all := fun σ : Fin d → Fin 3 => divQ_smooth ha st.smoothLam st.smoothLam3
    st.lamEq st.lam3Eq st.lam1Init st.lam31Init st.smoothLam1 st.smoothLam31 σ
  let divQ1 (σ : Fin d → Fin 3) : CPar → ℂ :=
    if h : rotWt σ ≠ 1 then Classical.choose ((hdiv_all σ).1 h) else fun _ => 1
  let divQ2 (σ : Fin d → Fin 3) : CPar → ℂ :=
    if h : rotWt σ ≠ 0 then Classical.choose ((hdiv_all σ).2 h) else fun _ => 1
  have hdiv1_sm : ∀ σ, SmoothNear (divQ1 σ) 0 := fun σ => by
    by_cases h : rotWt σ = 1
    · have : divQ1 σ = fun _ => 1 := funext fun _ => by simp [divQ1, h]
      rw [this]; exact Eventually.of_forall fun _ => contDiffAt_const
    · simpa [divQ1, h] using (Classical.choose_spec ((hdiv_all σ).1 h)).1
  have hdiv2_sm : ∀ σ, SmoothNear (divQ2 σ) 0 := fun σ => by
    by_cases h : rotWt σ = 0
    · have : divQ2 σ = fun _ => 1 := funext fun _ => by simp [divQ2, h]
      rw [this]; exact Eventually.of_forall fun _ => contDiffAt_const
    · simpa [divQ2, h] using (Classical.choose_spec ((hdiv_all σ).2 h)).1
  have hdiv1_eq : ∀ σ, rotWt σ ≠ 1 → ∀ᶠ p : CPar in 𝓝 0,
      diagEig (st.lam p) (st.lam3 p) σ - st.lam p = (p.2 : ℂ) * divQ1 σ p := fun σ h => by
    simpa [divQ1, h] using (Classical.choose_spec ((hdiv_all σ).1 h)).2.1
  have hdiv2_eq : ∀ σ, rotWt σ ≠ 0 → ∀ᶠ p : CPar in 𝓝 0,
      diagEig (st.lam p) (st.lam3 p) σ - (st.lam3 p : ℂ) = (p.2 : ℂ) * divQ2 σ p := fun σ h => by
    simpa [divQ2, h] using (Classical.choose_spec ((hdiv_all σ).2 h)).2.1
  have hdiv1_ne : ∀ σ, ∀ᶠ p : CPar in 𝓝 0, divQ1 σ p ≠ 0 := fun σ => by
    by_cases h : rotWt σ = 1
    · simp [divQ1, h]
    · have h0 := (Classical.choose_spec ((hdiv_all σ).1 h)).2.2
      have h0' : divQ1 σ 0 ≠ 0 := by simpa [divQ1, h] using h0
      exact (hdiv1_sm σ).atBase.continuousAt.eventually_ne h0'
  have hdiv2_ne : ∀ σ, ∀ᶠ p : CPar in 𝓝 0, divQ2 σ p ≠ 0 := fun σ => by
    by_cases h : rotWt σ = 0
    · simp [divQ2, h]
    · have h0 := (Classical.choose_spec ((hdiv_all σ).2 h)).2.2
      have h0' : divQ2 σ 0 ≠ 0 := by simpa [divQ2, h] using h0
      exact (hdiv2_sm σ).atBase.continuousAt.eventually_ne h0'
  -- Define polynomial conjugacy generator K (with non-resonant monomials only)
  let Kpoly : CState × CPar → CState := fun q =>
    (∑ σ : Fin d → Fin 3, if rotWt σ ≠ 1 then (∏ i : Fin d, monomVal q.1 (σ i)) * (c1 q.2 σ / divQ1 σ q.2) else 0,
     (∑ σ : Fin d → Fin 3, if rotWt σ ≠ 0 then (∏ i : Fin d, monomVal q.1 (σ i)) * (c2 q.2 σ / divQ2 σ q.2) else 0).re)
  have hK_sm : SmoothNear Kpoly (0, 0) := by
    have hconj : ContDiff ℝ ∞ (fun z : ℂ => conj z) := Complex.conjCLE.contDiff
    have hm_sm : ∀ (i : Fin 3) (q : CState × CPar), ContDiffAt ℝ ∞ (fun x : CState × CPar => monomVal x.1 i) q := by
      intro i q; fin_cases i
      · exact contDiffAt_fst.fst
      · exact hconj.contDiffAt.comp q contDiffAt_fst.fst
      · exact Complex.ofRealCLM.contDiff.contDiffAt.comp q contDiffAt_fst.snd
    have ht : Tendsto Prod.snd (𝓝 ((0 : CState), (0 : CPar))) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [ht.eventually (eventually_all.mpr hc1_sm),
      ht.eventually (eventually_all.mpr hc2_sm),
      ht.eventually (eventually_all.mpr hdiv1_sm),
      ht.eventually (eventually_all.mpr hdiv2_sm),
      ht.eventually (eventually_all.mpr hdiv1_ne),
      ht.eventually (eventually_all.mpr hdiv2_ne)] with q hc1s hc2s hd1s hd2s hd1n hd2n
    refine (ContDiffAt.sum fun σ _ => ?_).prodMk
      (Complex.reCLM.contDiff.contDiffAt.comp q (ContDiffAt.sum fun σ _ => ?_))
    · split_ifs
      · have hinv : ContDiffAt ℝ ∞ (fun x : CState × CPar => (divQ1 σ x.2)⁻¹) q :=
          ((contDiffAt_inv ℂ (hd1n σ)).restrict_scalars ℝ).comp q ((hd1s σ).comp q contDiffAt_snd)
        exact (contDiffAt_finset_prod fun i _ => hm_sm (σ i) q).mul
          ((((hc1s σ).comp q contDiffAt_snd).mul hinv).congr_of_eventuallyEq
            (Eventually.of_forall fun x => (div_eq_mul_inv _ _).symm))
      · exact contDiffAt_const
    · split_ifs
      · have hinv : ContDiffAt ℝ ∞ (fun x : CState × CPar => (divQ2 σ x.2)⁻¹) q :=
          ((contDiffAt_inv ℂ (hd2n σ)).restrict_scalars ℝ).comp q ((hd2s σ).comp q contDiffAt_snd)
        exact (contDiffAt_finset_prod fun i _ => hm_sm (σ i) q).mul
          ((((hc2s σ).comp q contDiffAt_snd).mul hinv).congr_of_eventuallyEq
            (Eventually.of_forall fun x => (div_eq_mul_inv _ _).symm))
      · exact contDiffAt_const
  have hK_hom : ∀ s : ℝ, ∀ u : CState, ∀ p : CPar, Kpoly (s • u, p) = s ^ d • Kpoly (u, p) := by
    intro s u p
    apply Prod.ext
    · simp only [Kpoly, Prod.smul_fst, Complex.real_smul, Complex.ofReal_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs
      · rw [monomProd_smul]; ring
      · simp
    · simp only [Kpoly, Prod.smul_snd, smul_eq_mul]
      have hs : ∑ σ : Fin d → Fin 3,
          (if rotWt σ ≠ 0 then (∏ i : Fin d, monomVal (s • u) (σ i)) * (c2 p σ / divQ2 σ p) else 0) =
          (s ^ d : ℝ) • ∑ σ : Fin d → Fin 3,
            (if rotWt σ ≠ 0 then (∏ i : Fin d, monomVal u (σ i)) * (c2 p σ / divQ2 σ p) else 0) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs
        · rw [monomProd_smul, Complex.real_smul]; push_cast; ring
        · simp
      rw [hs, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hK0 : ∀ᶠ p : CPar in 𝓝 0, Kpoly (0, p) = 0 :=
    Eventually.of_forall fun p => by
      simpa [zero_pow (by omega : d ≠ 0)] using hK_hom 0 0 p
  -- Apply conj_diff_pow6
  obtain ⟨Qnew, Diff, H, Hinv, hQnew_sm, hDiff_sm, hH_sm, hHinv_sm, hH_def, hQnew_def, hQnew_z, hQnew_d0, hQnew_c⟩ :=
    conj_diff_pow6 st.smoothQ (st.fixesZero.mono fun _ h => h.1)
      (st.deltaZero.mono fun _ h => h.1) hK_sm hK0
  let Enew : CState × CPar → CState := fun q => st.E q + (Diff q - projPParam Diff q)
  let Dnew : CState × CPar → CState := fun q => st.D q + q.2.2 ^ 3 • projPParam Diff q
  have hEnew_sm : SmoothNear Enew (0, 0) := by
    filter_upwards [st.smoothE, hDiff_sm, projPParam_smooth hDiff_sm] with q h1 h2 h3
    exact h1.add (h2.sub h3)
  have hDnew_sm : SmoothNear Dnew (0, 0) := by
    filter_upwards [st.smoothD, projPParam_smooth hDiff_sm] with q h1 h2
    exact h1.add ((contDiffAt_snd.snd.pow 3).smul h2)
  have hPdiff : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      projPParam Qnew q - projPParam st.Q q = q.2.2 ^ 6 • projPParam Diff q := by
    filter_upwards [projPParam_sub hQnew_sm st.smoothQ, projPParam_congr (hQnew_c.mono fun _ h => h.2.2.2)] with q h1 h2
    rw [← h1, h2, projPParam_smul_delta]
  have hequiv_new : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), Qnew q - projPParam Qnew q = q.2.2 ^ 6 • Enew q := by
    filter_upwards [st.equivRem, hQnew_c, hPdiff] with q hr hc hp
    have heq : Qnew q - projPParam Qnew q =
        (st.Q q - projPParam st.Q q) + (Qnew q - st.Q q) - (projPParam Qnew q - projPParam st.Q q) := by abel
    rw [heq, hr, hc.2.2.2, hp]; simp only [Enew, smul_add, smul_sub]; abel
  have havg_new : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      projPParam Qnew q - projPParam (mapW K cf branch crit) q = q.2.2 ^ 3 • Dnew q := by
    filter_upwards [st.avgDiff, hPdiff] with q ha' hp
    have : projPParam Qnew q - projPParam (mapW K cf branch crit) q =
        (projPParam st.Q q - projPParam (mapW K cf branch crit) q) + (projPParam Qnew q - projPParam st.Q q) := by abel
    rw [this, ha', hp]; simp only [Dnew, smul_add, smul_smul]; congr 2; ring
  -- Linear part is unchanged because D_u Kpoly(0, p) = 0 (d ≥ 2)
  have hlin_new : ∀ᶠ p : CPar in 𝓝 0, ∀ u : CState,
      fderiv ℝ (fun x => Qnew (x, p)) 0 u = (st.lam p * u.1, st.lam3 p * u.2) := by
    have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    filter_upwards [ht.eventually st.smoothQ, ht.eventually hK_sm.eventually_nhds, ht.eventually hH_sm, ht.eventually hHinv_sm,
      ht.eventually hQnew_c.eventually_nhds, hQnew_z, st.fixesZero, st.linearPart] with
      p hQp hKp hHp hHip hcp hzp hfzp hlp u
    have hK_d0 : fderiv ℝ (fun x => Kpoly (x, p)) 0 = 0 := by
      have hK_sl : SmoothNear (fun x => Kpoly (x, p)) 0 := by
        filter_upwards [((continuous_id.prodMk continuous_const).tendsto 0).eventually hKp] with x hx
        exact hx.comp x (contDiffAt_id.prodMk contDiffAt_const)
      obtain ⟨C, hCp, hC⟩ := smooth_poly_homog_bound (by omega : 1 ≤ d) (fun s x => hK_hom s x p) hK_sl
      have hbigO : (fun x => Kpoly (x, p)) =O[𝓝 (0 : CState)] fun x => ‖x‖ ^ (1 + 1) := by
        refine IsBigO.of_bound C ?_
        filter_upwards [hC, Metric.ball_mem_nhds (0 : CState) one_pos] with x hx hx1
        have hn1 : ‖x‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hx1; exact hx1.le
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 2)]
        exact hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg x) hn1 hd) hCp.le)
      apply ContinuousLinearMap.ext; intro v
      simpa [iteratedFDeriv_one_apply] using diag_iteratedFDeriv_zero_of_isBigO hK_sl hbigO 1 (by omega) v
    have hH_d0 : HasFDerivAt (fun x => H (x, p)) (ContinuousLinearMap.id ℝ CState) 0 := by
      have hKd := (((hKp.self_of_nhds.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt)
      have hKd0 : HasFDerivAt (fun x => Kpoly (x, p)) 0 0 := hK_d0 ▸ hKd
      have h1 := (hasFDerivAt_id (0 : CState)).add (hKd0.const_smul (p.2 ^ 5))
      rw [smul_zero, add_zero] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x => by simpa using hH_def (x, p))
    have hHinv_d0 : HasFDerivAt (fun x => Hinv (x, p)) (ContinuousLinearMap.id ℝ CState) 0 := by
      have hTid : HasFDerivAt (fun x => Hinv (x, p)) (fderiv ℝ (fun x => Hinv (x, p)) 0) 0 :=
        ((hHip.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
      have hev : (fun x => Hinv (H (x, p), p)) =ᶠ[𝓝 (0 : CState)] id :=
        (((continuous_id.prodMk continuous_const).tendsto 0).eventually hcp).mono fun x hx => hx.1
      have hH0 : H (0, p) = 0 := hzp.2.1
      have hc := (hH0.symm ▸ hTid).comp 0 hH_d0
      have heq := hc.unique ((hasFDerivAt_id (0 : CState)).congr_of_eventuallyEq hev)
      rw [ContinuousLinearMap.comp_id] at heq
      rw [hH0] at heq
      exact heq ▸ hTid
    have hQ_d0 := ((hQp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
    have hev : (fun x => Qnew (x, p)) =
        (fun x => Hinv (x, p)) ∘ (fun x => st.Q (x, p)) ∘ (fun x => H (x, p)) :=
      funext fun x => hQnew_def (x, p)
    have hQH0 : st.Q (H (0, p), p) = 0 := by rw [hzp.2.1, hfzp.1]
    have htot := ((hQH0.symm ▸ hHinv_d0).comp 0 ((hzp.2.1.symm ▸ hQ_d0).comp 0 hH_d0)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => congrFun hev x)
    rw [htot.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hzp.2.1]
    exact hlp u
  -- Core vanishing check: for p near 0, ∀ k < d + 1, ∀ u, D^k_u Enew(0, p) u^k = 0
  have hvan_new : ∀ᶠ p : CPar in 𝓝 0, ∀ k < d + 1, ∀ u : CState,
      iteratedFDeriv ℝ k (fun x => Enew (x, p)) 0 (fun _ => u) = 0 := by
    have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    -- First show projP (P_d(·, p)) = 0, so the homological identity holds without projection
    have hPd_mean : ∀ᶠ p : CPar in 𝓝 0, ∀ u : CState,
        projP (fun x => (d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d (fun y => st.E (y, p)) 0 (fun _ => x)) u = 0 := by
      filter_upwards [ht.eventually st.smoothE.eventually_nhds, ht.eventually hE_mean.eventually_nhds, st.vanish] with p hEp hEmp hvp u
      let fE : CState → CState := fun y => st.E (y, p)
      let Pd : CState → CState := fun x => (d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d fE 0 (fun _ => x)
      have hfE_sm : SmoothNear fE 0 := by
        filter_upwards [((continuous_id.prodMk continuous_const).tendsto 0).eventually hEp] with y hy
        exact hy.comp y (contDiffAt_id.prodMk contDiffAt_const)
      have hM : ∃ M > 0, ∀ᶠ x : CState in 𝓝 0, ‖iteratedFDeriv ℝ (d + 1) fE x‖ ≤ M := by
        have hc := (hfE_sm.atBase.continuousAt_iteratedFDeriv (by simp : ((d + 1 : ℕ) : ℕ∞ω) ≤ ∞)).norm
        exact ⟨‖iteratedFDeriv ℝ (d + 1) fE 0‖ + 1, by positivity,
          (hc.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
      obtain ⟨M, hMp, hMv⟩ := hM
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hfE_sm.and hMv)
      have hs_ev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
          ‖projP Pd u‖ ≤ (d.factorial : ℝ)⁻¹ * M * ‖u‖ ^ (d + 1) * s := by
        have hsu_t : Tendsto (fun s : ℝ => (s • u, p)) (𝓝 0) (𝓝 (0, p)) := by
          have hc : Continuous (fun s : ℝ => (s • u, p)) := by fun_prop
          simpa using hc.tendsto 0
        have hsu_r : ∀ᶠ s : ℝ in 𝓝 0, s * ‖u‖ < ρ := by
          have hc : Continuous (fun s : ℝ => s * ‖u‖) := by fun_prop
          exact (hc.tendsto 0).eventually (by simpa using gt_mem_nhds hρ)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hsu_t.eventually hEmp),
          nhdsWithin_le_nhds hsu_r] with s hs hmp hsr
        have hrot_bd : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
            ‖rotS_clm (-t) (fE (rotS_clm t (s • u)) - s ^ d • Pd (rotS_clm t u))‖ ≤
              (d.factorial : ℝ)⁻¹ * M * ‖u‖ ^ (d + 1) * s ^ (d + 1) := fun t _ => by
          rw [rotS_clm_norm]
          let v := rotS_clm t (s • u)
          have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, dist (0 + τ • v) 0 < ρ := fun τ hτ => by
            rw [zero_add, dist_zero_right, norm_smul, Real.norm_of_nonneg hτ.1]
            have hv : ‖v‖ = s * ‖u‖ := by
              simp [v, rotS_clm_norm, norm_smul, Real.norm_of_nonneg hs.le, Prod.norm_def, mul_max_of_nonneg _ _ hs.le]
            exact (mul_le_of_le_one_left (norm_nonneg v) hτ.2).trans_lt (hv ▸ hsr)
          have ht_eq := map_add_eq_sum_add_integral_iteratedFDeriv (n := d) (f := fE) (x := 0) (y := v)
            (fun τ hτ => (hball (hseg τ hτ)).1.of_le (by simp))
          rw [zero_add] at ht_eq
          have hsum_eq : ∑ j ∈ Finset.range (d + 1), (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j fE 0 (fun _ => v) =
              s ^ d • Pd (rotS_clm t u) := by
            rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
              rw [hvp j (Finset.mem_range.mp hj) v, smul_zero], zero_add]
            have hhom := (iteratedFDeriv ℝ d fE 0).map_smul_univ (fun _ => s) (fun _ => rotS_clm t u)
            simp only [Finset.prod_const, Finset.card_fin] at hhom
            have hv_eq : v = s • rotS_clm t u := by simp [v]
            rw [hv_eq, hhom, smul_comm]
          rw [hsum_eq] at ht_eq
          rw [show fE v - s ^ d • Pd (rotS_clm t u) =
            (d.factorial : ℝ)⁻¹ • ∫ τ in (0 : ℝ)..1, (1 - τ) ^ d • iteratedFDeriv ℝ (d + 1) fE (τ • v) (fun _ => v) by
              simp only [zero_add] at ht_eq; exact (eq_sub_of_add_eq' ht_eq.symm).symm]
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have hle : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
              ‖(1 - τ) ^ d • iteratedFDeriv ℝ (d + 1) fE (τ • v) (fun _ => v)‖ ≤ M * ‖u‖ ^ (d + 1) * s ^ (d + 1) := by
            intro τ hτ; rw [Set.uIoc_of_le zero_le_one] at hτ
            have h1τ : (1 - τ) ^ d ≤ 1 := pow_le_one₀ (by linarith [hτ.2]) (by linarith [hτ.1.le])
            rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith [hτ.2]) d)]
            have hml := (iteratedFDeriv ℝ (d + 1) fE (τ • v)).le_opNorm (fun _ => v)
            simp only [Finset.prod_const, Finset.card_fin] at hml
            have hv : ‖v‖ = s * ‖u‖ := by
              simp [v, rotS_clm_norm, norm_smul, Real.norm_of_nonneg hs.le, Prod.norm_def, mul_max_of_nonneg _ _ hs.le]
            have hbd := (hball (by simpa [zero_add] using hseg τ ⟨hτ.1.le, hτ.2⟩)).2
            calc (1 - τ) ^ d * ‖iteratedFDeriv ℝ (d + 1) fE (τ • v) (fun _ => v)‖
                ≤ 1 * (M * ‖v‖ ^ (d + 1)) := mul_le_mul h1τ (hml.trans (mul_le_mul_of_nonneg_right hbd (by positivity)))
                    (norm_nonneg _) zero_le_one
              _ = M * ‖u‖ ^ (d + 1) * s ^ (d + 1) := by rw [hv, mul_pow]; ring
          have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
          simp only [sub_zero, abs_one, mul_one] at hint
          calc (d.factorial : ℝ)⁻¹ * _ ≤ (d.factorial : ℝ)⁻¹ * (M * ‖u‖ ^ (d + 1) * s ^ (d + 1)) := by gcongr
            _ = _ := by ring
        have hc1 : Continuous (fun t : ℝ => rotS_clm (-t) (fE (rotS_clm t (s • u)))) :=
          cont_rotConj fun t => by
            have hm : dist (rotS_clm t (s • u)) 0 < ρ := by
              rwa [dist_zero_right, rotS_clm_norm, norm_smul, Real.norm_of_nonneg hs.le]
            exact (hball hm).1.continuousAt
        have hc2 : Continuous (fun t : ℝ => rotS_clm (-t) (s ^ d • Pd (rotS_clm t u))) := by
          refine cont_rotConj (K := fun x => s ^ d • Pd x) fun t => Continuous.continuousAt ?_
          have hpi : Continuous (fun x : CState => fun _ : Fin d => x) := continuous_pi fun _ => continuous_id
          have hm : Continuous (fun x : CState => iteratedFDeriv ℝ d fE 0 (fun _ => x)) :=
            (iteratedFDeriv ℝ d fE 0).cont.comp hpi
          exact (hm.const_smul (d.factorial : ℝ)⁻¹).const_smul (s ^ d)
        have hsub_eq : projP fE (s • u) - s ^ d • projP Pd u =
            (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
              rotS_clm (-t) (fE (rotS_clm t (s • u)) - s ^ d • Pd (rotS_clm t u)) := by
          have : projP (fun x => s ^ d • Pd x) u = s ^ d • projP Pd u := by
            unfold projP; simp_rw [map_smul, intervalIntegral.integral_smul]; rw [smul_comm]
          rw [← this]; unfold projP
          rw [← smul_sub, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
          congr 1; exact intervalIntegral.integral_congr fun t _ => by rw [map_sub]
        have hmp' : projP fE (s • u) = 0 := hmp
        rw [hmp', zero_sub] at hsub_eq
        have hn : s ^ d * ‖projP Pd u‖ ≤ (d.factorial : ℝ)⁻¹ * M * ‖u‖ ^ (d + 1) * s ^ (d + 1) := by
          have : ‖-(s ^ d • projP Pd u)‖ = s ^ d * ‖projP Pd u‖ := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg (pow_nonneg hs.le d)]
          rw [← this, hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [Real.pi_pos]))]
          have hint := intervalIntegral.norm_integral_le_of_norm_le_const hrot_bd
          simp only [sub_zero, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)] at hint
          calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * ((d.factorial : ℝ)⁻¹ * M * ‖u‖ ^ (d + 1) * s ^ (d + 1) * (2 * Real.pi)) := by gcongr
            _ = _ := by field_simp [Real.pi_pos.ne']
        have hmul : s ^ d * ‖projP Pd u‖ ≤ s ^ d * ((d.factorial : ℝ)⁻¹ * M * ‖u‖ ^ (d + 1) * s) := by
          exact hn.trans_eq (by ring)
        exact le_of_mul_le_mul_left hmul (pow_pos hs d)
      have ht0 : Tendsto (fun s : ℝ => (d.factorial : ℝ)⁻¹ * M * ‖u‖ ^ (d + 1) * s) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ => (d.factorial : ℝ)⁻¹ * M * ‖u‖ ^ (d + 1) * s) := by fun_prop
        have ht' : Tendsto (fun s : ℝ => (d.factorial : ℝ)⁻¹ * M * ‖u‖ ^ (d + 1) * s) (𝓝 0) (𝓝 0) := by
          simpa using hc.tendsto 0
        exact ht'.mono_left nhdsWithin_le_nhds
      exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds ht0 hs_ev)
    -- Homological identity: Kpoly(D_p u) - D_p(Kpoly u) = δ • P_d(u, p)
    have hhom_id : ∀ᶠ p : CPar in 𝓝 0, ∀ u : CState,
        Kpoly ((st.lam p * u.1, st.lam3 p * u.2), p) -
          (st.lam p * (Kpoly (u, p)).1, st.lam3 p * (Kpoly (u, p)).2) =
        (p.2 : ℝ) • ((d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d (fun x => st.E (x, p)) 0 (fun _ => u)) := by
      have hd1_all : ∀ᶠ p : CPar in 𝓝 0, ∀ σ : Fin d → Fin 3,
          rotWt σ ≠ 1 → diagEig (st.lam p) (st.lam3 p) σ - st.lam p = (p.2 : ℂ) * divQ1 σ p :=
        eventually_all.mpr fun σ => by
          by_cases h : rotWt σ ≠ 1
          · exact (hdiv1_eq σ h).mono fun _ hp _ => hp
          · exact Eventually.of_forall fun _ h' => absurd h' h
      have hd2_all : ∀ᶠ p : CPar in 𝓝 0, ∀ σ : Fin d → Fin 3,
          rotWt σ ≠ 0 → diagEig (st.lam p) (st.lam3 p) σ - (st.lam3 p : ℂ) = (p.2 : ℂ) * divQ2 σ p :=
        eventually_all.mpr fun σ => by
          by_cases h : rotWt σ ≠ 0
          · exact (hdiv2_eq σ h).mono fun _ hp _ => hp
          · exact Eventually.of_forall fun _ h' => absurd h' h
      filter_upwards [hPd_mean, hd1_all, hd2_all,
        eventually_all.mpr hdiv1_ne, eventually_all.mpr hdiv2_ne] with p hpm hd1 hd2 hn1 hn2 u
      let Pd : CState → CState := fun x => (d.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ d (fun y => st.E (y, p)) 0 (fun _ => x)
      have hPd_cont : Continuous Pd := by
        have hpi : Continuous (fun x : CState => fun _ : Fin d => x) := continuous_pi fun _ => continuous_id
        exact ((iteratedFDeriv ℝ d (fun y => st.E (y, p)) 0).cont.comp hpi).const_smul (d.factorial : ℝ)⁻¹
      have hPd1 : ∀ x : CState, (Pd x).1 = ∑ σ : Fin d → Fin 3, (∏ i : Fin d, monomVal x (σ i)) * c1 p σ :=
        fun x => by simpa [Pd, M1, c1, Complex.real_smul] using multilinear_diag_expand (M1 p) x
      have hPd2 : ∀ x : CState, ((Pd x).2 : ℂ) = ∑ σ : Fin d → Fin 3, (∏ i : Fin d, monomVal x (σ i)) * c2 p σ :=
        fun x => by simpa [Pd, M2, c2, Complex.real_smul] using multilinear_diag_expand (M2 p) x
      have hres1 : ∑ σ : Fin d → Fin 3, (if rotWt σ = 1 then (∏ i : Fin d, monomVal u (σ i)) * c1 p σ else 0) = 0 :=
        polyNorm_res1 hPd_cont hPd1 (congrArg Prod.fst (hpm u))
      have hres2 : ∑ σ : Fin d → Fin 3, (if rotWt σ = 0 then (∏ i : Fin d, monomVal u (σ i)) * c2 p σ else 0) = 0 :=
        polyNorm_res2 hPd_cont hPd2 (congrArg (fun z : CState => (z.2 : ℂ)) (hpm u))
      apply Prod.ext
      · simp only [Kpoly, Prod.fst_sub, Prod.smul_fst, Complex.real_smul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hsum_eq : ∑ σ : Fin d → Fin 3,
            ((if rotWt σ ≠ 1 then (∏ i : Fin d, monomVal (st.lam p * u.1, st.lam3 p * u.2) (σ i)) * (c1 p σ / divQ1 σ p) else 0) -
             st.lam p * (if rotWt σ ≠ 1 then (∏ i : Fin d, monomVal u (σ i)) * (c1 p σ / divQ1 σ p) else 0)) =
            (p.2 : ℂ) * ∑ σ : Fin d → Fin 3, (if rotWt σ ≠ 1 then (∏ i : Fin d, monomVal u (σ i)) * c1 p σ else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases h : rotWt σ ≠ 1
          · simp only [h, ne_eq, not_false_eq_true, ite_true, monomProd_diag]
            have hq : (diagEig (st.lam p) (st.lam3 p) σ - st.lam p) / divQ1 σ p = (p.2 : ℂ) := by
              rw [hd1 σ h, mul_div_cancel_right₀ _ (hn1 σ)]
            calc diagEig (st.lam p) (st.lam3 p) σ * (∏ i, monomVal u (σ i)) * (c1 p σ / divQ1 σ p) -
                  st.lam p * ((∏ i, monomVal u (σ i)) * (c1 p σ / divQ1 σ p))
                = ((diagEig (st.lam p) (st.lam3 p) σ - st.lam p) / divQ1 σ p) *
                  ((∏ i, monomVal u (σ i)) * c1 p σ) := by ring
              _ = _ := by rw [hq]
          · simp [h]
        rw [hsum_eq]
        have hsplit : ∑ σ : Fin d → Fin 3, (if rotWt σ ≠ 1 then (∏ i : Fin d, monomVal u (σ i)) * c1 p σ else 0) +
            ∑ σ : Fin d → Fin 3, (if rotWt σ = 1 then (∏ i : Fin d, monomVal u (σ i)) * c1 p σ else 0) = (Pd u).1 := by
          rw [← Finset.sum_add_distrib, hPd1 u]
          refine Finset.sum_congr rfl fun σ _ => by by_cases h : rotWt σ = 1 <;> simp [h]
        rw [hres1, add_zero] at hsplit; rw [hsplit]
        dsimp only [Pd]; simp [Complex.real_smul]
      · simp only [Kpoly, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
        have hsum_c : (∑ σ : Fin d → Fin 3,
            if rotWt σ ≠ 0 then (∏ i : Fin d, monomVal (st.lam p * u.1, st.lam3 p * u.2) (σ i)) * (c2 p σ / divQ2 σ p) else 0) -
            (st.lam3 p : ℂ) * (∑ σ : Fin d → Fin 3,
              if rotWt σ ≠ 0 then (∏ i : Fin d, monomVal u (σ i)) * (c2 p σ / divQ2 σ p) else 0) =
            (p.2 : ℂ) * ((Pd u).2 : ℂ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          have h1 : ∑ σ : Fin d → Fin 3,
              ((if rotWt σ ≠ 0 then (∏ i, monomVal (st.lam p * u.1, st.lam3 p * u.2) (σ i)) * (c2 p σ / divQ2 σ p) else 0) -
               (st.lam3 p : ℂ) * (if rotWt σ ≠ 0 then (∏ i, monomVal u (σ i)) * (c2 p σ / divQ2 σ p) else 0)) =
              (p.2 : ℂ) * ∑ σ : Fin d → Fin 3, (if rotWt σ ≠ 0 then (∏ i, monomVal u (σ i)) * c2 p σ else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            by_cases h : rotWt σ ≠ 0
            · simp only [h, ne_eq, not_false_eq_true, ite_true, monomProd_diag]
              have hq : (diagEig (st.lam p) (st.lam3 p) σ - (st.lam3 p : ℂ)) / divQ2 σ p = (p.2 : ℂ) := by
                rw [hd2 σ h, mul_div_cancel_right₀ _ (hn2 σ)]
              calc diagEig (st.lam p) (st.lam3 p) σ * (∏ i, monomVal u (σ i)) * (c2 p σ / divQ2 σ p) -
                    (st.lam3 p : ℂ) * ((∏ i, monomVal u (σ i)) * (c2 p σ / divQ2 σ p))
                  = ((diagEig (st.lam p) (st.lam3 p) σ - (st.lam3 p : ℂ)) / divQ2 σ p) *
                    ((∏ i, monomVal u (σ i)) * c2 p σ) := by ring
                _ = _ := by rw [hq]
            · simp [h]
          rw [h1]
          have hsplit : ∑ σ : Fin d → Fin 3, (if rotWt σ ≠ 0 then (∏ i, monomVal u (σ i)) * c2 p σ else 0) +
              ∑ σ : Fin d → Fin 3, (if rotWt σ = 0 then (∏ i, monomVal u (σ i)) * c2 p σ else 0) = ((Pd u).2 : ℂ) := by
            rw [← Finset.sum_add_distrib, hPd2 u]
            refine Finset.sum_congr rfl fun σ _ => by by_cases h : rotWt σ = 0 <;> simp [h]
          rw [hres2, add_zero] at hsplit; rw [hsplit]
        have hre := congrArg Complex.re hsum_c
        simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hre
        exact hre
    -- For p near 0 with p.2 ≠ 0, show Enew(·, p) = O(‖u‖^{d+1}) and cancel p.2^6
    have hne := polyNorm_remainderO hd st hK_sm hK_hom hH_sm hHinv_sm hEnew_sm hH_def hQnew_def hQnew_z hQnew_c hequiv_new hhom_id
    -- Extend from p.2 ≠ 0 to all p near 0 by continuity of iteratedFDeriv
    have hbasis_sm : ∀ k ≤ d, ∀ τ : Fin k → Fin 3,
        SmoothNear (fun p : CPar => iteratedFDeriv ℝ k (fun x => Enew (x, p)) 0 (fun i => basisState (τ i))) 0 :=
      fun k _ τ => iteratedFDeriv_slice_basis_smooth hEnew_sm τ
    have hcont_all : ∀ᶠ p : CPar in 𝓝 0, ∀ k ≤ d, ∀ u : CState,
        ContinuousAt (fun δ : ℝ => iteratedFDeriv ℝ k (fun x => Enew (x, (p.1, δ))) 0 (fun _ => u)) p.2 := by
      -- Express iteratedFDeriv on (fun _ => u) as finite sum over τ using multilinear_diag_expand!
      have hslice_all := eventually_all.mpr fun k : Fin (d + 1) =>
        eventually_all.mpr fun τ : Fin k.val → Fin 3 =>
          iteratedFDeriv_slice_basis_smooth hEnew_sm τ
      filter_upwards [hslice_all] with p hp k hk u
      have hexp : ∀ q : CPar, iteratedFDeriv ℝ k (fun x => Enew (x, q)) 0 (fun _ => u) =
          ∑ τ : Fin k → Fin 3, (∏ i : Fin k, coordR u (τ i)) •
            iteratedFDeriv ℝ k (fun x => Enew (x, q)) 0 (fun i => basisState (τ i)) := fun q => by
        have h1 : iteratedFDeriv ℝ k (fun x => Enew (x, q)) 0 (fun _ => u) =
            iteratedFDeriv ℝ k (fun x => Enew (x, q)) 0 (fun _ => ∑ j : Fin 3, coordR u j • basisState j) := by
          congr 1; funext _; exact state_expand u
        rw [h1, (iteratedFDeriv ℝ k (fun x => Enew (x, q)) 0).map_sum_finset]
        refine Finset.sum_congr rfl fun τ _ =>
          (iteratedFDeriv ℝ k (fun x => Enew (x, q)) 0).map_smul_univ (fun i => coordR u (τ i)) (fun i => basisState (τ i))
      simp_rw [hexp]
      have hterm_c : ∀ τ : Fin k → Fin 3, ContinuousAt (fun δ : ℝ =>
          (∏ i : Fin k, coordR u (τ i)) •
            iteratedFDeriv ℝ k (fun x => Enew (x, (p.1, δ))) 0 (fun i => basisState (τ i))) p.2 := fun τ =>
        ContinuousAt.smul (f := fun _ : ℝ => ∏ i : Fin k, coordR u (τ i)) continuousAt_const
          (ContinuousAt.comp
            (g := fun q : CPar => iteratedFDeriv ℝ k (fun x => Enew (x, q)) 0 (fun i => basisState (τ i)))
            (f := fun δ : ℝ => (p.1, δ)) ((hp ⟨k, by omega⟩ τ).continuousAt)
            (continuousAt_const.prodMk continuousAt_id))
      let F : (Fin k → Fin 3) → ℝ → CState := fun τ δ =>
        (∏ i : Fin k, coordR u (τ i)) •
          iteratedFDeriv ℝ k (fun x => Enew (x, (p.1, δ))) 0 (fun i => basisState (τ i))
      change ContinuousAt (fun δ : ℝ => ∑ τ ∈ (Finset.univ : Finset (Fin k → Fin 3)), F τ δ) p.2
      exact (by
        classical
        induction (Finset.univ : Finset (Fin k → Fin 3)) using Finset.induction_on with
        | empty => exact continuousAt_const
        | @insert a s ha ih =>
          have heq : (fun δ : ℝ => ∑ τ ∈ insert a s, F τ δ) = fun δ : ℝ => F a δ + ∑ τ ∈ s, F τ δ :=
            funext fun δ => Finset.sum_insert ha
          rw [heq]
          exact (hterm_c a).add ih)
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hne.and hcont_all)
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun p hp k hk u => ?_⟩
    have hkd : k ≤ d := by omega
    by_cases hδ : p.2 = 0
    · have hp0 : (p.1, (0 : ℝ)) = p := by cases p; simp at hδ; subst hδ; rfl
      have hct : ContinuousAt (fun δ : ℝ => iteratedFDeriv ℝ k (fun x => Enew (x, (p.1, δ))) 0 (fun _ => u)) 0 := by
        simpa [hδ] using (hb hp).2 k hkd u
      have hev : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ),
          iteratedFDeriv ℝ k (fun x => Enew (x, (p.1, δ))) 0 (fun _ => u) = 0 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hp))] with δ hne' hd'
        have hm : dist (p.1, δ) 0 < r := by
          rw [Prod.dist_eq] at hp ⊢
          exact max_lt ((le_max_left _ _).trans_lt hp)
            ((Metric.mem_ball.mp hd').trans_le (sub_le_self r dist_nonneg))
        exact (hb hm).1 hne' k hkd u
      have h0 := tendsto_nhds_unique (hct.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      rwa [hp0] at h0
    · exact (hb hp).1 hδ k hkd u
  let fromNF : CState × CPar → CState := fun q => st.fromNF (H q, q.2)
  let toNF : CState × CPar → CState := fun q => Hinv (st.toNF q, q.2)
  have htH : Tendsto (fun q : CState × CPar => (H q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [(hQnew_z.self_of_nhds).2.1] using (hH_sm.atBase.continuousAt.prodMk continuousAt_snd).tendsto
  have htTo : Tendsto (fun q : CState × CPar => (st.toNF q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [(st.fixesZero.self_of_nhds).2.2] using (st.smoothTo.atBase.continuousAt.prodMk continuousAt_snd).tendsto
  refine ⟨⟨Qnew, Enew, Dnew, fromNF, toNF, st.lam, st.lam3, st.lam1, st.lam31,
    hQnew_sm, hEnew_sm, hDnew_sm, ?_, ?_, st.smoothLam, st.smoothLam3, st.smoothLam1, st.smoothLam31,
    st.lamEq, st.lam3Eq, st.lam1Init, st.lam31Init, ?_, ?_,
    derivDelta_of_diff_pow6 st.derivDelta hDiff_sm (hQnew_c.mono fun _ h => h.2.2.2),
    ?_, hequiv_new, havg_new, hlin_new, hvan_new⟩⟩
  · filter_upwards [hH_sm, htH.eventually st.smoothFrom] with q h1 h2
    exact h2.comp q (h1.prodMk contDiffAt_snd)
  · filter_upwards [st.smoothTo, htTo.eventually hHinv_sm] with q h1 h2
    exact h2.comp q (h1.prodMk contDiffAt_snd)
  · filter_upwards [hQnew_z, st.fixesZero] with p h1 h2
    exact ⟨h1.1, by simp [fromNF, h1.2.1, h2.2.1], by simp [toNF, h2.2.2, h1.2.2]⟩
  · filter_upwards [hQnew_d0, st.deltaZero] with q h1 h2
    exact ⟨h1.1, by simp [fromNF, h1.2.1, h2.2.1], by simp [toNF, h2.2.2, h1.2.2]⟩
  · filter_upwards [hQnew_c, htH.eventually st.conjugacy, st.conjugacy, htTo.eventually hQnew_c] with q cn cs ct cb
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [toNF, fromNF]; rw [cs.1, cn.1]
    · dsimp only [toNF, fromNF]; rw [cb.2.1, ct.2.1]
    · dsimp only [fromNF]; rw [cn.2.2.1, cs.2.2]

private lemma polyNorm_iter {K : Input → Sect} {cf : Coeff} {branch : Params → Sect}
    {crit : ℝ → ℝ} (ha : 0 < cf.a) (ld : LinearDiagMap K cf branch crit) :
    Nonempty (PolyNormState K cf branch crit 10) := by
  have h2 := polyNormBase ld
  obtain ⟨h3⟩ := polyNormStep ha (by omega : 2 ≤ 2) h2
  obtain ⟨h4⟩ := polyNormStep ha (by omega : 2 ≤ 3) h3
  obtain ⟨h5⟩ := polyNormStep ha (by omega : 2 ≤ 4) h4
  obtain ⟨h6⟩ := polyNormStep ha (by omega : 2 ≤ 5) h5
  obtain ⟨h7⟩ := polyNormStep ha (by omega : 2 ≤ 6) h6
  obtain ⟨h8⟩ := polyNormStep ha (by omega : 2 ≤ 7) h7
  obtain ⟨h9⟩ := polyNormStep ha (by omega : 2 ≤ 8) h8
  exact polyNormStep ha (by omega : 2 ≤ 9) h9

/-! ### Part 4: `C⁶` extraction, eq. (5.11), spectral identification, and `SimpleII.normalForm` -/

/-- Full Lemma 5.2 normal form data in `(w, Z)` coordinates. -/
structure NormalFormData {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit) where
  Q : CState × CPar → CState
  rem : CState × CPar → CState
  fromNF : CState × CPar → CState
  toNF : CState × CPar → CState
  A : (ℝ × ℝ) × CPar → ℂ
  C1 : (ℝ × ℝ) × CPar → ℝ
  B1 : (ℝ × ℝ) × CPar → ℝ
  toSect : CState × CPar → Sect
  fromSect : Sect × CPar → CState
  smoothQ : SmoothNear Q (0, 0)
  smoothRem : SmoothNear rem (0, 0)
  smoothFrom : SmoothNear fromNF (0, 0)
  smoothTo : SmoothNear toNF (0, 0)
  smoothToSect : SmoothNear toSect (0, 0)
  contDiffA : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0), ContDiffAt ℝ 6 A q
  contDiffC1 : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0), ContDiffAt ℝ 6 C1 q
  contDiffB1 : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0), ContDiffAt ℝ 6 B1 q
  fixesZero : ∀ᶠ p : CPar in 𝓝 0, Q (0, p) = 0 ∧ fromNF (0, p) = 0 ∧ toNF (0, p) = 0 ∧
    B1 ((0, 0), p) = 0 ∧ toSect (0, p) = branch (scaledPar crit p.1 p.2)
  deltaZero : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
    Q (q.1, (q.2, 0)) = q.1 ∧ fromNF (q.1, (q.2, 0)) = q.1 ∧ toNF (q.1, (q.2, 0)) = q.1
  nfForm : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    Q q = (q.1.1 * A ((‖q.1.1‖ ^ 2, q.1.2), q.2),
           q.1.2 + q.2.2 ^ 2 * B1 ((‖q.1.1‖ ^ 2, q.1.2), q.2)) + q.2.2 ^ 6 • rem q
  normSqA : ∀ q : (ℝ × ℝ) × CPar, ‖A q‖ ^ 2 = 1 + q.2.2 ^ 2 * C1 q
  A_init : ∀ q : (ℝ × ℝ) × ℝ, A (q.1, (q.2, (0 : ℝ))) = 1
  A_expand : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0),
    HasDerivAt (fun δ : ℝ => A (q.1, (q.2.1, δ))) (Complex.I * (omegaSq cf.a q.1.1 : ℂ)) 0
  avgI : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
    ‖q.1.1‖ ^ 2 * C1 ((‖q.1.1‖ ^ 2, q.1.2), (q.2, 0)) =
      rotAvg (fun z =>
        let p := fromW cf.a z
        let n := fieldN ret.K cf q.2 (p.1, p.2, q.1.2)
        fderiv ℝ (fun x : ℝ × ℝ => firstInt cf.a x.1 x.2) p (n.1, n.2.1)) q.1.1
  avgZ : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
    B1 ((‖q.1.1‖ ^ 2, q.1.2), (q.2, 0)) =
      rotAvg (fun z => (fieldN ret.K cf q.2 ((fromW cf.a z).1, (fromW cf.a z).2, q.1.2)).2.2) q.1.1
  remBound0 : ∃ C0 > 0, ∀ᶠ q : CState × CPar in 𝓝 (0, 0), ‖rem q‖ ≤ C0 * ‖q.1‖ ^ 10
  remBound1 : ∃ C1' > 0, ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    ‖iteratedFDeriv ℝ 1 (fun u => rem (u, q.2)) q.1‖ ≤ C1' * ‖q.1‖ ^ 9
  remBound2 : ∃ C2 > 0, ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    ‖iteratedFDeriv ℝ 2 (fun u => rem (u, q.2)) q.1‖ ≤ C2 * ‖q.1‖ ^ 8
  remBound3 : ∃ C3 > 0, ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    ‖iteratedFDeriv ℝ 3 (fun u => rem (u, q.2)) q.1‖ ≤ C3 * ‖q.1‖ ^ 7
  conjugacy : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    toNF (fromNF q, q.2) = q.1 ∧ fromNF (toNF q, q.2) = q.1 ∧
    fromNF (Q q, q.2) = mapW ret.K cf branch crit (fromNF q, q.2)
  toSectConj : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), q.2.2 ≠ 0 →
    toSect (Q q, q.2) = step ret.K (scaledPar crit q.2.1 q.2.2) (toSect q)
  toSectDef : ∀ q : CState × CPar,
    toSect q = branch (scaledPar crit q.2.1 q.2.2) +
      (q.2.2 * (fromW cf.a (fromNF q).1).1, q.2.2 ^ 2 * (fromW cf.a (fromNF q).1).2, q.2.2 ^ 2 * (fromNF q).2)
  linearQ : ∀ᶠ p : CPar in 𝓝 0, ∀ u : CState,
    fderiv ℝ (fun x => Q (x, p)) 0 u =
      (A ((0, 0), p) * u.1, (1 + p.2 ^ 2 * deriv (fun Z => B1 ((0, Z), p)) 0) * u.2)
  specWeak : ∀ᶠ p : CPar in 𝓝 0,
    1 + p.2 ^ 2 * deriv (fun Z => B1 ((0, Z), p)) 0 = lambda3 rate (scaledPar crit p.1 p.2)
  specMod : ∀ᶠ p : CPar in 𝓝 0,
    ‖A ((0, 0), p)‖ ^ 2 = modulusSq ret.K branch rate (scaledPar crit p.1 p.2)
  specUpper : ∀ᶠ p : CPar in 𝓝 0, 0 < p.2 →
    A ((0, 0), p) = upper ret.K branch rate (scaledPar crit p.1 p.2)
  specLower : ∀ᶠ p : CPar in 𝓝 0, p.2 < 0 →
    A ((0, 0), p) = conj (upper ret.K branch rate (scaledPar crit p.1 p.2))

private lemma contDiffAt_deriv_of_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : ContDiffAt ℝ ∞ f t) : ContDiffAt ℝ ∞ (deriv f) t := by
  have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => fderiv ℝ f s 1) t :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

private lemma hasFDerivAt_normSq_fst_zero :
    HasFDerivAt (fun x : CState => ‖x.1‖ ^ 2) (0 : CState →L[ℝ] ℝ) (0 : CState) := by
  have hr : HasFDerivAt (fun x : CState => x.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (0 : CState) :=
    Complex.reCLM.hasFDerivAt.comp (0 : CState) (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt
  have hi : HasFDerivAt (fun x : CState => x.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (0 : CState) :=
    Complex.imCLM.hasFDerivAt.comp (0 : CState) (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt
  have hsq : HasFDerivAt (fun x : CState => x.1.re ^ 2 + x.1.im ^ 2) (0 : CState →L[ℝ] ℝ) (0 : CState) :=
    ((hr.pow 2).add (hi.pow 2)).congr_fderiv (by apply ContinuousLinearMap.ext; intro v; simp [pow_one])
  exact hsq.congr_of_eventuallyEq (Eventually.of_forall fun x => by
    dsimp only; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring)

private lemma second_delta_div {f : CState × CPar → CState} {g : CState → CState}
    (hf : SmoothNear f (0, 0))
    (hd0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), f (q.1, (q.2, 0)) = q.1)
    (hd1 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), HasDerivAt (fun δ : ℝ => f (q.1, (q.2, δ))) (g q.1) 0) :
    ∃ R : CState × CPar → CState, SmoothNear R (0, 0) ∧
      (∀ᶠ q : CState × CPar in 𝓝 (0, 0), f q = q.1 + q.2.2 • g q.1 + q.2.2 ^ 2 • R q) ∧
      (∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
        HasDerivAt (deriv (fun δ : ℝ => f (q.1, (q.2, δ)))) ((2 : ℝ) • R (q.1, (q.2, 0))) 0) := by
  have hg_sm : SmoothNear (fun q : CState × CPar => g q.1) (0, 0) := by
    obtain ⟨R1, hR1_sm, _, hR1_v⟩ := smoothDiv_delta
      (hf.mono fun _ h => h.sub contDiffAt_fst)
      (hd0.mono fun _ h => by simp [h])
    have hg_eq : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), g q.1 = R1 (q.1, (q.2, 0)) := by
      filter_upwards [hR1_v, hd1,
        ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto (0, 0)).eventually hf]
        with q hv hd hqsm
      rw [hv]
      have h1 : HasDerivAt (fun δ : ℝ => f (q.1, (q.2, δ)) - q.1) (g q.1) 0 := by
        simpa using hd.sub_const q.1
      have h2 : HasDerivAt (fun δ : ℝ => f (q.1, (q.2, δ)) - q.1)
          (fderiv ℝ (fun x : (CState × ℝ) × ℝ => f (x.1.1, (x.1.2, x.2)) - x.1.1) ((q.1, q.2), 0) (0, 1)) 0 := by
        have hfd : DifferentiableAt ℝ (fun x : (CState × ℝ) × ℝ => f (x.1.1, (x.1.2, x.2)) - x.1.1) ((q.1, q.2), 0) :=
          ((hqsm.comp ((q.1, q.2), 0) (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))).sub
            contDiffAt_fst.fst).differentiableAt (by simp)
        exact hfd.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 (q.1, q.2)).prodMk (hasDerivAt_id 0))
      exact h1.unique h2
    have hgu : ∀ᶠ u : CState in 𝓝 0, g u = R1 (u, (0, 0)) :=
      ((continuous_id.prodMk continuous_const).tendsto 0).eventually hg_eq
    have ht : Tendsto (fun q : CState × CPar => (q.1, ((0 : ℝ), (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have hc : Continuous (fun q : CState × CPar => (q.1, ((0 : ℝ), (0 : ℝ)))) := by fun_prop
      exact hc.tendsto _
    filter_upwards [ht.eventually hR1_sm, (continuous_fst.tendsto ((0 : CState), (0 : CPar))).eventually hgu.eventually_nhds]
      with q h1 h2
    exact (h1.comp q (contDiffAt_fst.prodMk contDiffAt_const)).congr_of_eventuallyEq
      ((continuous_fst.tendsto q).eventually h2)
  let h : CState × CPar → CState := fun q => f q - q.1 - q.2.2 • g q.1
  have hh_sm : SmoothNear h (0, 0) := by
    filter_upwards [hf, hg_sm] with q h1 h2
    exact (h1.sub contDiffAt_fst).sub (contDiffAt_snd.snd.smul h2)
  obtain ⟨h1, hh1_sm, hh1_fac, hh1_val⟩ := smoothDiv_delta hh_sm
    (hd0.mono fun _ hq => by simp [h, hq])
  have hh1_d0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), h1 (q.1, (q.2, 0)) = 0 := by
    filter_upwards [hh1_val, hd1,
      ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto (0, 0)).eventually hh_sm]
      with q hv hd hsm
    rw [hv]
    have h0 : HasDerivAt (fun δ : ℝ => h (q.1, (q.2, δ))) 0 0 := by
      have ha : HasDerivAt (fun δ : ℝ => f (q.1, (q.2, δ)) - q.1) (g q.1) 0 :=
        (hd.sub_const q.1).congr_deriv (by simp)
      have hb : HasDerivAt (fun δ : ℝ => δ • g q.1) (g q.1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (g q.1)
      exact (ha.sub hb).congr_deriv (by simp)
    have h2 : HasDerivAt (fun δ : ℝ => h (q.1, (q.2, δ)))
        (fderiv ℝ (fun x : (CState × ℝ) × ℝ => h (x.1.1, (x.1.2, x.2))) ((q.1, q.2), 0) (0, 1)) 0 :=
      ((hsm.comp ((q.1, q.2), 0) (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const 0 (q.1, q.2)).prodMk (hasDerivAt_id 0))
    exact h2.unique h0
  obtain ⟨R, hR_sm, hR_fac, _⟩ := smoothDiv_delta hh1_sm hh1_d0
  have hfac : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), f q = q.1 + q.2.2 • g q.1 + q.2.2 ^ 2 • R q := by
    filter_upwards [hh1_fac, hR_fac] with q h1q h2q
    have : h q = q.2.2 ^ 2 • R q := by rw [h1q, h2q, smul_smul, ← pow_two]
    dsimp only [h] at this
    rw [← this]; abel
  refine ⟨R, hR_sm, hfac, ?_⟩
  have ht3 : Tendsto (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    have hc : Continuous (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) := by fun_prop
    exact hc.tendsto _
  filter_upwards [ht3.eventually hfac.eventually_nhds, ht3.eventually hR_sm.eventually_nhds] with q hf_q hR_q
  have hR_sl : ∀ᶠ δ : ℝ in 𝓝 0, ContDiffAt ℝ ∞ (fun t : ℝ => R (q.1, (q.2, t))) δ := by
    have ht : Tendsto (fun δ : ℝ => (q.1, (q.2, δ))) (𝓝 0) (𝓝 (q.1, (q.2, 0))) :=
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0
    filter_upwards [ht.eventually hR_q] with δ hδ
    exact hδ.comp δ (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  have hf_sl : (fun t : ℝ => f (q.1, (q.2, t))) =ᶠ[𝓝 0]
      fun t : ℝ => q.1 + t • g q.1 + t ^ 2 • R (q.1, (q.2, t)) :=
    ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0).eventually hf_q
  have hd_ev : ∀ᶠ t : ℝ in 𝓝 0, deriv (fun s : ℝ => f (q.1, (q.2, s))) t =
      g q.1 + (2 * t) • R (q.1, (q.2, t)) + t ^ 2 • deriv (fun s : ℝ => R (q.1, (q.2, s))) t := by
    filter_upwards [hf_sl.eventually_nhds, hR_sl] with t hft hRt
    have hd1 : HasDerivAt (fun s : ℝ => q.1 + s • g q.1 + s ^ 2 • R (q.1, (q.2, s)))
        (g q.1 + ((2 * t) • R (q.1, (q.2, t)) + t ^ 2 • deriv (fun s : ℝ => R (q.1, (q.2, s))) t)) t := by
      have ha1 : HasDerivAt (fun s : ℝ => q.1 + s • g q.1) (g q.1) t := by
        simpa using ((hasDerivAt_id t).smul_const (g q.1)).const_add q.1
      have ha2 : HasDerivAt (fun s : ℝ => s ^ 2 • R (q.1, (q.2, s)))
          ((2 * t) • R (q.1, (q.2, t)) + t ^ 2 • deriv (fun s : ℝ => R (q.1, (q.2, s))) t) t := by
        have h := (hasDerivAt_pow 2 t).smul (hRt.differentiableAt (by simp)).hasDerivAt
        exact h.congr_deriv (by simp [pow_one]; abel)
      exact ha1.add ha2
    exact (hd1.congr_of_eventuallyEq hft).deriv.trans (by abel)
  have h1 : HasDerivAt (fun t : ℝ => (2 * t) • R (q.1, (q.2, t))) ((2 : ℝ) • R (q.1, (q.2, 0))) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).smul (hR_sl.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    exact h.congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 • deriv (fun s : ℝ => R (q.1, (q.2, s))) t) 0 0 := by
    have hds : DifferentiableAt ℝ (deriv (fun s : ℝ => R (q.1, (q.2, s)))) 0 :=
      (contDiffAt_deriv_of_infty hR_sl.self_of_nhds).differentiableAt (by simp)
    have h := (hasDerivAt_pow 2 (0 : ℝ)).smul hds.hasDerivAt
    exact h.congr_deriv (by simp)
  refine (((hasDerivAt_const 0 (g q.1)).add h1).add h2).congr_of_eventuallyEq hd_ev |>.congr_deriv ?_
  simp

private lemma charpoly_diag_block (lam : ℂ) (μ₃ : ℝ) (val : ℂ) :
    (((!![lam.re, -lam.im, 0; lam.im, lam.re, 0; 0, 0, μ₃] : Matrix (Fin 3) (Fin 3) ℝ)).charpoly.map
      Complex.ofRealHom).eval val = (val - μ₃) * (val - lam) * (val - conj lam) := by
  have hmap : (((!![lam.re, -lam.im, 0; lam.im, lam.re, 0; 0, 0, μ₃] : Matrix (Fin 3) (Fin 3) ℝ)).charpoly.map
      Complex.ofRealHom) =
      (!![(lam.re : ℂ), -(lam.im : ℂ), 0; (lam.im : ℂ), (lam.re : ℂ), 0; 0, 0, (μ₃ : ℂ)] : Matrix (Fin 3) (Fin 3) ℂ).charpoly := by
    have := (Matrix.charpoly_map (!![lam.re, -lam.im, 0; lam.im, lam.re, 0; 0, 0, μ₃] :
      Matrix (Fin 3) (Fin 3) ℝ) Complex.ofRealHom).symm
    refine this.trans ?_
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmap, Matrix.eval_charpoly, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private structure NFEquivPart (K : Input → Sect) (cf : Coeff) (branch : Params → Sect)
    (crit : ℝ → ℝ) (st : PolyNormState K cf branch crit 10) where
  R1_2 : CState × CPar → CState
  M2 : CState × CPar → CState
  A2 : (ℝ × ℝ) × CPar → ℂ
  A : (ℝ × ℝ) × CPar → ℂ
  C1 : (ℝ × ℝ) × CPar → ℝ
  B1 : (ℝ × ℝ) × CPar → ℝ
  smoothR12 : SmoothNear R1_2 (0, 0)
  smoothM2 : SmoothNear M2 (0, 0)
  contDiffA2 : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0), ContDiffAt ℝ 6 A2 q
  contDiffA : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0), ContDiffAt ℝ 6 A q
  contDiffC1 : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0), ContDiffAt ℝ 6 C1 q
  contDiffB1 : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0), ContDiffAt ℝ 6 B1 q
  A_def : ∀ q : (ℝ × ℝ) × CPar, A q =
    1 + (q.2.2 : ℂ) * Complex.I * (omegaSq cf.a q.1.1 : ℂ) + (q.2.2 : ℂ) ^ 2 * A2 q
  C1_def : ∀ q : (ℝ × ℝ) × CPar, C1 q =
    (omegaSq cf.a q.1.1) ^ 2 + 2 * (A2 q).re + 2 * q.2.2 * omegaSq cf.a q.1.1 * (A2 q).im +
      q.2.2 ^ 2 * ((A2 q).re ^ 2 + (A2 q).im ^ 2)
  normSqA : ∀ q : (ℝ × ℝ) × CPar, ‖A q‖ ^ 2 = 1 + q.2.2 ^ 2 * C1 q
  nfForm : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    st.Q q = (q.1.1 * A ((‖q.1.1‖ ^ 2, q.1.2), q.2),
              q.1.2 + q.2.2 ^ 2 * B1 ((‖q.1.1‖ ^ 2, q.1.2), q.2)) + q.2.2 ^ 6 • st.E q
  B1_zero : ∀ᶠ p : CPar in 𝓝 0, B1 ((0, 0), p) = 0
  A2_eq : ∀ᶠ q : ℂ × (ℝ × CPar) in 𝓝 (0, (0, 0)),
    q.1 * A2 ((‖q.1‖ ^ 2, q.2.1), q.2.2) = (R1_2 ((q.1, q.2.1), q.2.2)).1
  B1_eq : ∀ᶠ q : ℂ × (ℝ × CPar) in 𝓝 (0, (0, 0)),
    B1 ((‖q.1‖ ^ 2, q.2.1), q.2.2) = (R1_2 ((q.1, q.2.1), q.2.2)).2
  R12_M2 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), R1_2 (q.1, (q.2, 0)) = projPParam M2 (q.1, (q.2, 0))
  M2_fac : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
    mapW K cf branch crit q = q.1 + q.2.2 • W_w cf.a q.1 + q.2.2 ^ 2 • M2 q
  M2_d2 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
    HasDerivAt (deriv (fun δ : ℝ => mapW K cf branch crit (q.1, (q.2, δ)))) ((2 : ℝ) • M2 (q.1, (q.2, 0))) 0
  A_expand : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0),
    HasDerivAt (fun δ : ℝ => A (q.1, (q.2.1, δ))) (Complex.I * (omegaSq cf.a q.1.1 : ℂ)) 0
  smoothW0 : SmoothNear (mapW K cf branch crit) (0, 0)

private lemma normalForm_equivPart {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (ha : 0 < cf.a) (st : PolyNormState ret.K cf branch crit 10) :
    Nonempty (NFEquivPart ret.K cf branch crit st) := by
  let Q := st.Q
  let rem := st.E
  let Q_eq := projPParam Q
  have hQ_eq_sm : SmoothNear Q_eq (0, 0) := projPParam_smooth st.smoothQ
  have hQ_eq_d0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), Q_eq (q.1, (q.2, 0)) = q.1 := by
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (st.deltaZero.mono fun _ h => h.1)
    filter_upwards [Metric.ball_mem_nhds ((0 : CState), (0 : ℝ)) hr] with q hq
    have h1 := projP_of_equiv (K := fun x => Q (x, (q.2, 0))) (u := q.1) fun t => by
      have hrt : dist (rotS_clm t q.1, q.2) (0, 0) < r := by
        rw [Prod.dist_eq, dist_zero_right, rotS_clm_norm]
        have := Metric.mem_ball.mp hq; rwa [Prod.dist_eq, dist_zero_right] at this
      dsimp only [Q]
      rw [hb hrt, hb (Metric.mem_ball.mp hq)]
    exact h1.trans (hb (Metric.mem_ball.mp hq))
  have hQ_eq_d1 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      HasDerivAt (fun δ : ℝ => Q_eq (q.1, (q.2, δ))) (W_w cf.a q.1) 0 := by
    have ht3 : Tendsto (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have hc' : Continuous (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) := by fun_prop
      exact hc'.tendsto _
    obtain ⟨Q1, hQ1_sm, hQ1_fac, hQ1_val⟩ := smoothDiv_delta
      (st.smoothQ.mono fun _ h => h.sub contDiffAt_fst)
      (st.deltaZero.mono fun _ h => by simp [h.1])
    have hQ1_d0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), Q1 (q.1, (q.2, 0)) = W_w cf.a q.1 := by
      filter_upwards [hQ1_val, st.derivDelta, ht3.eventually st.smoothQ] with q hv hd hqsm
      rw [hv]
      have h1 : HasDerivAt (fun δ : ℝ => Q (q.1, (q.2, δ)) - q.1) (W_w cf.a q.1) 0 := by
        simpa using hd.sub_const q.1
      have h2 : HasDerivAt (fun δ : ℝ => Q (q.1, (q.2, δ)) - q.1)
          (fderiv ℝ (fun x : (CState × ℝ) × ℝ => Q (x.1.1, (x.1.2, x.2)) - x.1.1) ((q.1, q.2), 0) (0, 1)) 0 :=
        (((hqsm.comp ((q.1, q.2), 0) (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))).sub
          contDiffAt_fst.fst).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const 0 (q.1, q.2)).prodMk (hasDerivAt_id 0))
      exact h2.unique h1
    have hPQ : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), Q_eq q = q.1 + q.2.2 • projPParam Q1 q := by
      have hid_sm : SmoothNear (fun q : CState × CPar => q.1) (0, 0) :=
        Eventually.of_forall fun _ => contDiffAt_fst
      filter_upwards [projPParam_congr (hQ1_fac.mono fun _ h => eq_add_of_sub_eq' h),
        projPParam_add hid_sm (hQ1_sm.mono fun _ h => contDiffAt_snd.snd.smul h)] with q h1 h2
      rw [show Q_eq q = projPParam Q q from rfl, h1]
      change projPParam (fun z => z.1 + ((fun x : CState × CPar => x.2.2) • Q1) z) q = _
      rw [h2, show projPParam (fun z : CState × CPar => z.1) q = q.1 from projP_of_equiv fun _ => rfl]
      congr 1
      have h1 := projPParam_smul_delta (k := 1) Q1 q
      simp only [pow_one] at h1
      exact h1
    have hPQ1_sm := projPParam_smooth hQ1_sm
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hQ1_d0
    filter_upwards [ht3.eventually hPQ.eventually_nhds, ht3.eventually hPQ1_sm,
      Metric.ball_mem_nhds ((0 : CState), (0 : ℝ)) hr] with q hpq h1s hq
    have hW_eq : projPParam Q1 (q.1, (q.2, 0)) = W_w cf.a q.1 := by
      have heq_r : ∀ t : ℝ, Q1 (rotS_clm t q.1, (q.2, 0)) = rotS_clm t (Q1 (q.1, (q.2, 0))) := fun t => by
        have hrt : dist (rotS_clm t q.1, q.2) (0, 0) < r := by
          rw [Prod.dist_eq, dist_zero_right, rotS_clm_norm]
          have := Metric.mem_ball.mp hq; rwa [Prod.dist_eq, dist_zero_right] at this
        rw [hb hrt, hb (Metric.mem_ball.mp hq)]
        unfold W_w; rw [show (rotS_clm t q.1).1 = Complex.exp (Complex.I * t) * q.1.1 from rfl,
          omegaXi_rotInv, map_smul, rotS_clm_comm_J]
      exact (projP_of_equiv heq_r).trans (hb (Metric.mem_ball.mp hq))
    have hd_sl : HasDerivAt (fun δ : ℝ => projPParam Q1 (q.1, (q.2, δ))) _ 0 :=
      ((h1s.comp 0 (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)).hasDerivAt
    have hlin := ((hasDerivAt_id 0).smul hd_sl).const_add q.1
    refine (hlin.congr_of_eventuallyEq
      (((continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0).eventually hpq)).congr_deriv ?_
    simp [hW_eq]
  -- Extract R1_2 from Q_eq = id + δ W_w + δ² R1_2 and M2 from mapW = id + δ W_w + δ² M2
  obtain ⟨R1_2, hR12_sm, hR12_fac, _⟩ := second_delta_div hQ_eq_sm hQ_eq_d0 hQ_eq_d1
  have hsq0 : scaledQ ret.K branch crit ((0, 0), 0) = 0 := (scaledQ_jet hyp ret red hc 0 0).1
  have hW0_sm : SmoothNear (mapW ret.K cf branch crit) (0, 0) :=
    mapW_smooth ha red.layer.smooth red.layer.zero red.graph.smooth red.graph.initial hc.smooth hc.initial hsq0
  have hW0_d0 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), mapW ret.K cf branch crit (q.1, (q.2, 0)) = q.1 :=
    mapW_delta_zero ha red.graph.initial hc.initial red.layer.zero (Eventually.of_forall fun q => by
      have h1 := congrArg Prod.fst (scaledQ_jet hyp ret red hc ((fromW cf.a q.1.1).1, (fromW cf.a q.1.1).2, q.1.2) q.2).1
      dsimp only [scaledQ] at h1; linarith)
  have hW0_d1 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      HasDerivAt (fun δ : ℝ => mapW ret.K cf branch crit (q.1, (q.2, δ))) (W_w cf.a q.1) 0 :=
    mapW_deriv_delta hyp ret red hc ha
  obtain ⟨M2, hM2_sm, hM2_fac, hM2_d2⟩ := second_delta_div hW0_sm hW0_d0 hW0_d1
  -- Prove R1_2 is rotation-equivariant near (0, 0)
  have hR12_eq : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), ∀ t : ℝ,
      R1_2 (rotS_clm t q.1, q.2) = rotS_clm t (R1_2 q) := by
    have hW_eq : ∀ (u : CState) (t : ℝ), W_w cf.a (rotS_clm t u) = rotS_clm t (W_w cf.a u) := fun u t => by
      unfold W_w; rw [show (rotS_clm t u).1 = Complex.exp (Complex.I * t) * u.1 from rfl,
        omegaXi_rotInv, map_smul, rotS_clm_comm_J]
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hR12_fac.and hR12_sm)
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun q hq t => ?_⟩
    by_cases hδ : q.2.2 = 0
    · have hq0 : (q.1, (q.2.1, (0 : ℝ))) = q := by
        cases q with | mk u p => cases p; simp at hδ; subst hδ; rfl
      have hrt : dist (rotS_clm t q.1, q.2) (0, 0) < r := by
        rw [Prod.dist_eq, dist_zero_right, rotS_clm_norm]
        rwa [Prod.dist_eq, dist_zero_right] at hq
      have hcl : ContinuousAt (fun δ : ℝ => R1_2 (rotS_clm t q.1, (q.2.1, δ))) 0 :=
        ContinuousAt.comp (g := R1_2) (f := fun δ : ℝ => (rotS_clm t q.1, (q.2.1, δ)))
          (hq0.symm ▸ (hb hrt).2.continuousAt) (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
      have hcr : ContinuousAt (fun δ : ℝ => rotS_clm t (R1_2 (q.1, (q.2.1, δ)))) 0 :=
        (rotS_clm t).continuous.continuousAt.comp
          (ContinuousAt.comp (g := R1_2) (f := fun δ : ℝ => (q.1, (q.2.1, δ)))
            (hq0.symm ▸ (hb hq).2.continuousAt) (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)))
      have hev : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ),
          R1_2 (rotS_clm t q.1, (q.2.1, δ)) = rotS_clm t (R1_2 (q.1, (q.2.1, δ))) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hq))] with δ hne hd
        have hm1 : dist (q.1, (q.2.1, δ)) (0, 0) < r := by
          rw [Prod.dist_eq, Prod.dist_eq] at hq ⊢
          exact max_lt ((le_max_left _ _).trans_lt hq)
            (max_lt ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hq))
              ((Metric.mem_ball.mp hd).trans_le (sub_le_self r dist_nonneg)))
        have hm2 : dist (rotS_clm t q.1, (q.2.1, δ)) (0, 0) < r := by
          rw [Prod.dist_eq, dist_zero_right, rotS_clm_norm]
          rwa [Prod.dist_eq, dist_zero_right] at hm1
        have h1 := (hb hm1).1
        have h2 := (hb hm2).1
        have heq_p : Q_eq (rotS_clm t q.1, (q.2.1, δ)) = rotS_clm t (Q_eq (q.1, (q.2.1, δ))) :=
          projP_equiv (fun y => Q (y, (q.2.1, δ))) t q.1
        rw [h2, h1, hW_eq, map_add, map_add, map_smul, map_smul] at heq_p
        exact (smul_right_inj (pow_ne_zero 2 hne)).mp (add_left_cancel heq_p)
      have h0 := tendsto_nhds_unique (hcl.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcr.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h => h.symm))
      have hp0 : (q.2.1, (0 : ℝ)) = q.2 := by cases q with | mk u p => cases p; simp at hδ; subst hδ; rfl
      simpa [hp0] using h0
    · have hrt : dist (rotS_clm t q.1, q.2) (0, 0) < r := by
        rw [Prod.dist_eq, dist_zero_right, rotS_clm_norm]
        rwa [Prod.dist_eq, dist_zero_right] at hq
      have h1 := (hb hq).1; have h2 := (hb hrt).1
      have heq_p : Q_eq (rotS_clm t q.1, q.2) = rotS_clm t (Q_eq q) :=
        projP_equiv (fun y => Q (y, q.2)) t q.1
      rw [h2, h1, hW_eq, map_add, map_add, map_smul, map_smul] at heq_p
      exact (smul_right_inj (pow_ne_zero 2 hδ)).mp (add_left_cancel heq_p)
  -- Apply rotEquiv_square_contDiff 6 and rotInv_square_contDiff 6 on C^∞ R1_2
  let f1 : ℂ × (ℝ × CPar) → ℂ := fun q => (R1_2 ((q.1, q.2.1), q.2.2)).1
  let f2 : ℂ × (ℝ × CPar) → ℝ := fun q => (R1_2 ((q.1, q.2.1), q.2.2)).2
  have hre_t : Tendsto (fun q : ℂ × (ℝ × CPar) => ((q.1, q.2.1), q.2.2)) (𝓝 (0, (0, 0))) (𝓝 (0, 0)) := by
    have hc : Continuous (fun q : ℂ × (ℝ × CPar) => ((q.1, q.2.1), q.2.2)) := by fun_prop
    exact hc.tendsto _
  have hf1_sm : SmoothNear f1 (0, (0, 0)) := by
    filter_upwards [hre_t.eventually hR12_sm] with q hq
    exact (hq.comp q ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)).fst
  have hf2_sm : SmoothNear f2 (0, (0, 0)) := by
    filter_upwards [hre_t.eventually hR12_sm] with q hq
    exact (hq.comp q ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)).snd
  have hf1_eq : ∀ᶠ q : ℂ × (ℝ × CPar) in 𝓝 (0, (0, 0)), ∀ t : ℝ,
      f1 (Complex.exp (Complex.I * t) * q.1, q.2) = Complex.exp (Complex.I * t) * f1 q :=
    (hre_t.eventually hR12_eq).mono fun q hq t => by
      simpa [f1, rotS_clm_apply] using congrArg Prod.fst (hq t)
  have hf2_eq : ∀ᶠ q : ℂ × (ℝ × CPar) in 𝓝 (0, (0, 0)), ∀ t : ℝ,
      f2 (Complex.exp (Complex.I * t) * q.1, q.2) = f2 q :=
    (hre_t.eventually hR12_eq).mono fun q hq t => by
      simpa [f2, rotS_clm_apply] using congrArg Prod.snd (hq t)
  obtain ⟨A2_raw, hA2_cd, hA2_eq⟩ := rotEquiv_square_contDiff 6 hf1_sm hf1_eq
  obtain ⟨B1_raw, hB1_cd, hB1_eq⟩ := rotInv_square_contDiff 6 hf2_sm hf2_eq
  let A2 : (ℝ × ℝ) × CPar → ℂ := fun q => A2_raw ((q.1.2, q.2), q.1.1)
  let B1 : (ℝ × ℝ) × CPar → ℝ := fun q => B1_raw ((q.1.2, q.2), q.1.1)
  let A : (ℝ × ℝ) × CPar → ℂ := fun q =>
    1 + (q.2.2 : ℂ) * Complex.I * (omegaSq cf.a q.1.1 : ℂ) + (q.2.2 : ℂ) ^ 2 * A2 q
  let C1 : (ℝ × ℝ) × CPar → ℝ := fun q =>
    (omegaSq cf.a q.1.1) ^ 2 + 2 * (A2 q).re + 2 * q.2.2 * omegaSq cf.a q.1.1 * (A2 q).im +
      q.2.2 ^ 2 * ((A2 q).re ^ 2 + (A2 q).im ^ 2)
  have hswap_t : Tendsto (fun q : (ℝ × ℝ) × CPar => ((q.1.2, q.2), q.1.1)) (𝓝 ((0, 0), 0)) (𝓝 ((0, 0), 0)) := by
    have hc : Continuous (fun q : (ℝ × ℝ) × CPar => ((q.1.2, q.2), q.1.1)) := by fun_prop
    exact hc.tendsto _
  have hA2_cd' : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0), ContDiffAt ℝ 6 A2 q := by
    filter_upwards [hswap_t.eventually hA2_cd] with q hq
    exact hq.comp q ((contDiffAt_fst.snd.prodMk contDiffAt_snd).prodMk contDiffAt_fst.fst)
  have hB1_cd' : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0), ContDiffAt ℝ 6 B1 q := by
    filter_upwards [hswap_t.eventually hB1_cd] with q hq
    exact hq.comp q ((contDiffAt_fst.snd.prodMk contDiffAt_snd).prodMk contDiffAt_fst.fst)
  have hω_cd : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0), ContDiffAt ℝ 6 (fun x : (ℝ × ℝ) × CPar => omegaSq cf.a x.1.1) q := by
    have ht : Tendsto (fun q : (ℝ × ℝ) × CPar => q.1.1) (𝓝 ((0, 0), 0)) (𝓝 0) :=
      continuous_fst.fst.tendsto _
    filter_upwards [ht.eventually (omegaSq_contDiff ha)] with q hq
    exact hq.comp q contDiffAt_fst.fst
  have hA_cd : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0), ContDiffAt ℝ 6 A q := by
    filter_upwards [hA2_cd', hω_cd] with q ha2 hω
    have hδc := (Complex.ofRealCLM.contDiff.contDiffAt (n := 6)).comp q contDiffAt_snd.snd
    have hωc := (Complex.ofRealCLM.contDiff.contDiffAt (n := 6)).comp q hω
    exact (contDiffAt_const.add ((hδc.mul contDiffAt_const).mul hωc)).add ((hδc.pow 2).mul ha2)
  have hC1_cd : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0), ContDiffAt ℝ 6 C1 q := by
    filter_upwards [hA2_cd', hω_cd] with q ha2 hω
    have hre := (Complex.reCLM.contDiff.contDiffAt (n := 6)).comp q ha2
    have him := (Complex.imCLM.contDiff.contDiffAt (n := 6)).comp q ha2
    exact (((hω.pow 2).add (contDiffAt_const.mul hre)).add
      (((contDiffAt_const.mul contDiffAt_snd.snd).mul hω).mul him)).add
      ((contDiffAt_snd.snd.pow 2).mul ((hre.pow 2).add (him.pow 2)))
  have hnormSqA : ∀ q : (ℝ × ℝ) × CPar, ‖A q‖ ^ 2 = 1 + q.2.2 ^ 2 * C1 q := fun q => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [A, C1, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      pow_two]
    ring
  have hQ_eq_nf : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      Q_eq q = (q.1.1 * A ((‖q.1.1‖ ^ 2, q.1.2), q.2),
                q.1.2 + q.2.2 ^ 2 * B1 ((‖q.1.1‖ ^ 2, q.1.2), q.2)) := by
    have ht_inv : Tendsto (fun q : CState × CPar => (q.1.1, (q.1.2, q.2))) (𝓝 (0, 0)) (𝓝 (0, (0, 0))) := by
      have hc : Continuous (fun q : CState × CPar => (q.1.1, (q.1.2, q.2))) := by fun_prop
      exact hc.tendsto _
    have ht_w : Tendsto (fun q : CState × CPar => q.1.1) (𝓝 (0, 0)) (𝓝 0) :=
      continuous_fst.fst.tendsto _
    filter_upwards [hR12_fac, ht_inv.eventually hA2_eq, ht_inv.eventually hB1_eq,
      ht_w.eventually (omegaSq_eq ha)] with q hfac ha2 hb1 hω
    rw [hfac]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, W_w, J_clm_apply, Complex.real_smul, Complex.ofReal_pow]
      change q.1.1 + (q.2.2 : ℂ) * ((omegaXi cf.a q.1.1 : ℂ) * (Complex.I * q.1.1)) +
        (q.2.2 : ℂ) ^ 2 * f1 (q.1.1, (q.1.2, q.2)) = q.1.1 * A ((‖q.1.1‖ ^ 2, q.1.2), q.2)
      rw [← ha2, ← hω]; simp only [A, A2]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, W_w, J_clm_apply, smul_eq_mul, mul_zero, add_zero]
      change q.1.2 + q.2.2 ^ 2 * f2 (q.1.1, (q.1.2, q.2)) = q.1.2 + q.2.2 ^ 2 * B1 ((‖q.1.1‖ ^ 2, q.1.2), q.2)
      rw [← hb1]
  have hnfForm : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      Q q = (q.1.1 * A ((‖q.1.1‖ ^ 2, q.1.2), q.2),
             q.1.2 + q.2.2 ^ 2 * B1 ((‖q.1.1‖ ^ 2, q.1.2), q.2)) + q.2.2 ^ 6 • rem q := by
    filter_upwards [st.equivRem, hQ_eq_nf] with q hr hnf
    rw [← hnf]; exact eq_add_of_sub_eq' hr
  -- B1((0, 0), p) = 0
  have hB1_0 : ∀ᶠ p : CPar in 𝓝 0, B1 ((0, 0), p) = 0 := by
    have hne : ∀ᶠ p : CPar in 𝓝 0, p.2 ≠ 0 → B1 ((0, 0), p) = 0 := by
      have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
        (continuous_const.prodMk continuous_id).tendsto 0
      filter_upwards [ht.eventually hQ_eq_nf, st.fixesZero] with p hnf hfz hδ
      have hp0 : Q_eq (0, p) = 0 := projP_zero hfz.1
      rw [hp0] at hnf
      have h2 := congrArg Prod.snd hnf
      simp only [Prod.snd_zero, Prod.fst_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero 2 hδ)
    have ht : Tendsto (fun p : CPar => (((0 : ℝ), (0 : ℝ)), p)) (𝓝 0) (𝓝 ((0, 0), 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hne.and (ht.eventually hB1_cd'))
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun p hp => ?_⟩
    by_cases hδ : p.2 = 0
    · have hp0 : (p.1, (0 : ℝ)) = p := by cases p; simp at hδ; subst hδ; rfl
      have hc' : ContinuousAt (fun δ : ℝ => B1 ((0, 0), (p.1, δ))) 0 :=
        ((hp0.symm ▸ (hb hp).2).comp 0 (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).continuousAt
      have hev : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ), B1 ((0, 0), (p.1, δ)) = 0 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hp))] with δ hne' hd'
        have hm : dist (p.1, δ) 0 < r := by
          rw [Prod.dist_eq] at hp ⊢
          exact max_lt ((le_max_left _ _).trans_lt hp)
            ((Metric.mem_ball.mp hd').trans_le (sub_le_self r dist_nonneg))
        exact (hb hm).1 hne'
      have h0 := tendsto_nhds_unique (hc'.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      rwa [hp0] at h0
    · exact (hb hp).1 hδ
  -- Eq. (5.11): average identities at δ = 0
  have hR12_M2 : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0), R1_2 (q.1, (q.2, 0)) = projPParam M2 (q.1, (q.2, 0)) := by
    have hPM2_eq : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        projPParam (mapW ret.K cf branch crit) q = q.1 + q.2.2 • W_w cf.a q.1 + q.2.2 ^ 2 • projPParam M2 q := by
      have hid_sm : SmoothNear (fun q : CState × CPar => q.1) (0, 0) :=
        Eventually.of_forall fun _ => contDiffAt_fst
      have hW_sm' : SmoothNear (fun q : CState × CPar => q.2.2 • W_w cf.a q.1) (0, 0) :=
        ((continuous_fst.tendsto ((0 : CState), (0 : CPar))).eventually (W_w_smooth ha)).mono fun q h =>
          contDiffAt_snd.snd.smul (h.comp q contDiffAt_fst)
      have hW_eq : ∀ (u : CState) (t : ℝ), W_w cf.a (rotS_clm t u) = rotS_clm t (W_w cf.a u) := fun u t => by
        unfold W_w; rw [show (rotS_clm t u).1 = Complex.exp (Complex.I * t) * u.1 from rfl,
          omegaXi_rotInv, map_smul, rotS_clm_comm_J]
      filter_upwards [projPParam_congr hM2_fac,
        projPParam_add (show SmoothNear (fun q : CState × CPar => q.1 + q.2.2 • W_w cf.a q.1) (0, 0) by
          filter_upwards [hid_sm, hW_sm'] with q h1 h2; exact h1.add h2)
          (hM2_sm.mono fun _ h => (contDiffAt_snd.snd.pow 2).smul h),
        projPParam_add hid_sm hW_sm'] with q h1 h2 h3
      rw [h1]
      change projPParam ((fun z : CState × CPar => z.1 + z.2.2 • W_w cf.a z.1) +
        (fun z : CState × CPar => z.2.2 ^ 2 • M2 z)) q = _
      have h2' : projPParam ((fun z : CState × CPar => z.1 + z.2.2 • W_w cf.a z.1) +
        (fun z : CState × CPar => z.2.2 ^ 2 • M2 z)) q =
        projPParam (fun z : CState × CPar => z.1 + z.2.2 • W_w cf.a z.1) q +
        projPParam (fun z : CState × CPar => z.2.2 ^ 2 • M2 z) q := h2
      rw [h2']
      change projPParam ((fun z : CState × CPar => z.1) +
        (fun z : CState × CPar => z.2.2 • W_w cf.a z.1)) q +
        projPParam (fun z : CState × CPar => z.2.2 ^ 2 • M2 z) q = _
      have h3' : projPParam ((fun z : CState × CPar => z.1) +
        (fun z : CState × CPar => z.2.2 • W_w cf.a z.1)) q =
        projPParam (fun z : CState × CPar => z.1) q +
        projPParam (fun z : CState × CPar => z.2.2 • W_w cf.a z.1) q := h3
      rw [h3', show projPParam (fun z : CState × CPar => z.1) q = q.1 from projP_of_equiv fun _ => rfl,
        show projPParam (fun z : CState × CPar => z.2.2 • W_w cf.a z.1) q = q.2.2 • W_w cf.a q.1 by
          have := projPParam_smul_delta (k := 1) (fun z : CState × CPar => W_w cf.a z.1) q
          simpa [pow_one, projPParam, projP_of_equiv (hW_eq q.1)] using this,
        projPParam_smul_delta]
    have hdiff_d : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        R1_2 q - projPParam M2 q = q.2.2 • st.D q ∨ q.2.2 = 0 := by
      filter_upwards [hR12_fac, hPM2_eq, st.avgDiff] with q h1 h2 h3
      by_cases hδ : q.2.2 = 0
      · exact Or.inr hδ
      · left
        have heq : q.2.2 ^ 2 • (R1_2 q - projPParam M2 q) = q.2.2 ^ 2 • (q.2.2 • st.D q) := by
          dsimp only [Q_eq] at h1
          rw [smul_smul, show q.2.2 ^ 2 * q.2.2 = q.2.2 ^ 3 by ring, ← h3, h1, h2, smul_sub]; abel
        exact (smul_right_inj (pow_ne_zero 2 hδ)).mp heq
    have ht3 : Tendsto (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have hc : Continuous (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) := by fun_prop
      exact hc.tendsto _
    filter_upwards [ht3.eventually hdiff_d.eventually_nhds, ht3.eventually hR12_sm,
      ht3.eventually (projPParam_smooth hM2_sm), ht3.eventually st.smoothD] with q hd hR hM hD
    have hcl : ContinuousAt (fun δ : ℝ => R1_2 (q.1, (q.2, δ)) - projPParam M2 (q.1, (q.2, δ))) 0 :=
      (ContinuousAt.comp (g := R1_2) (f := fun δ : ℝ => (q.1, (q.2, δ))) hR.continuousAt
          (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))).sub
        (ContinuousAt.comp (g := projPParam M2) (f := fun δ : ℝ => (q.1, (q.2, δ))) hM.continuousAt
          (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)))
    have hcr : ContinuousAt (fun δ : ℝ => δ • st.D (q.1, (q.2, δ))) 0 :=
      continuousAt_id.smul (ContinuousAt.comp (g := st.D) (f := fun δ : ℝ => (q.1, (q.2, δ))) hD.continuousAt
        (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)))
    have hev : ∀ᶠ δ : ℝ in 𝓝[≠] (0 : ℝ),
        R1_2 (q.1, (q.2, δ)) - projPParam M2 (q.1, (q.2, δ)) = δ • st.D (q.1, (q.2, δ)) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (((continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0).eventually hd)]
        with δ hne hor
      exact hor.resolve_right hne
    have h0 := tendsto_nhds_unique (hcl.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcr.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h => h.symm))
    exact sub_eq_zero.mp (by simpa using h0)
  have hA_expand : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0),
      HasDerivAt (fun δ : ℝ => A (q.1, (q.2.1, δ))) (Complex.I * (omegaSq cf.a q.1.1 : ℂ)) 0 := by
    have ht : Tendsto (fun q : (ℝ × ℝ) × CPar => (q.1, (q.2.1, (0 : ℝ)))) (𝓝 ((0, 0), 0)) (𝓝 ((0, 0), 0)) := by
      have hc : Continuous (fun q : (ℝ × ℝ) × CPar => (q.1, (q.2.1, (0 : ℝ)))) := by fun_prop
      exact hc.tendsto _
    filter_upwards [ht.eventually hA2_cd'] with q ha2
    have hδc : HasDerivAt (fun δ : ℝ => (δ : ℂ)) 1 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).congr_deriv (by simp)
    have ha2d : HasDerivAt (fun δ : ℝ => A2 (q.1, (q.2.1, δ))) _ 0 :=
      (ha2.comp 0 (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by norm_num)
        |>.hasDerivAt
    have htot := ((hasDerivAt_const 0 (1 : ℂ)).add (hδc.mul_const (Complex.I * (omegaSq cf.a q.1.1 : ℂ)))).add
      ((hδc.pow 2).mul ha2d)
    exact (htot.congr_of_eventuallyEq (Eventually.of_forall fun δ => by simp [A]; ring)).congr_deriv (by simp [mul_assoc])
  exact ⟨⟨R1_2, M2, A2, A, C1, B1, hR12_sm, hM2_sm, hA2_cd', hA_cd, hC1_cd, hB1_cd',
    fun _ => rfl, fun _ => rfl, hnormSqA, hnfForm, hB1_0, hA2_eq, hB1_eq, hR12_M2,
    hM2_fac, hM2_d2, hA_expand, hW0_sm⟩⟩

private lemma normalForm_avgIdentities {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (ha : 0 < cf.a) (st : PolyNormState ret.K cf branch crit 10)
    (ep : NFEquivPart ret.K cf branch crit st) :
    (∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      ‖q.1.1‖ ^ 2 * ep.C1 ((‖q.1.1‖ ^ 2, q.1.2), (q.2, 0)) =
        rotAvg (fun z =>
          let p := fromW cf.a z
          let n := fieldN ret.K cf q.2 (p.1, p.2, q.1.2)
          fderiv ℝ (fun x : ℝ × ℝ => firstInt cf.a x.1 x.2) p (n.1, n.2.1)) q.1.1) ∧
    (∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      ep.B1 ((‖q.1.1‖ ^ 2, q.1.2), (q.2, 0)) =
        rotAvg (fun z => (fieldN ret.K cf q.2 ((fromW cf.a z).1, (fromW cf.a z).2, q.1.2)).2.2) q.1.1) := by
  let R1_2 := ep.R1_2; let M2 := ep.M2; let A2 := ep.A2; let C1 := ep.C1; let B1 := ep.B1
  have hM2_sm := ep.smoothM2; have hM2_fac := ep.M2_fac; have hM2_d2 := ep.M2_d2
  have hW0_sm := ep.smoothW0; have hA2_eq := ep.A2_eq; have hB1_eq := ep.B1_eq; have hR12_M2 := ep.R12_M2
  have hM2_I_Z : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      let p := fromW cf.a q.1.1
      let n := fieldN ret.K cf q.2 (p.1, p.2, q.1.2)
      ‖q.1.1‖ ^ 2 * omegaXi cf.a q.1.1 ^ 2 + 2 * (conj q.1.1 * (M2 (q.1, (q.2, 0))).1).re =
        fderiv ℝ (fun x : ℝ × ℝ => firstInt cf.a x.1 x.2) p (n.1, n.2.1) ∧
      (M2 (q.1, (q.2, 0))).2 = n.2.2 := by
    have ht3 : Tendsto (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have hc : Continuous (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) := by fun_prop
      exact hc.tendsto _
    filter_upwards [hM2_d2, ht3.eventually hM2_fac.eventually_nhds, ht3.eventually hM2_sm.eventually_nhds,
      ht3.eventually hW0_sm.eventually_nhds,
      (continuous_fst.fst.tendsto ((0 : CState), (0 : ℝ))).eventually (omegaXi_smooth ha)] with q hd2 hfac hMsm hWsm hω
    constructor
    · have h1 := mapW_second_normSq hyp ret red hc ha q.1 q.2
      have hf_sl : (fun δ : ℝ => mapW ret.K cf branch crit (q.1, (q.2, δ))) =ᶠ[𝓝 0]
          fun δ : ℝ => q.1 + δ • W_w cf.a q.1 + δ ^ 2 • M2 (q.1, (q.2, δ)) :=
        ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0).eventually hfac
      have hM_sl : ∀ᶠ δ : ℝ in 𝓝 0, ContDiffAt ℝ ∞ (fun t : ℝ => M2 (q.1, (q.2, t))) δ := by
        have ht : Tendsto (fun δ : ℝ => (q.1, (q.2, δ))) (𝓝 0) (𝓝 (q.1, (q.2, 0))) :=
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0
        filter_upwards [ht.eventually hMsm] with δ hδ
        exact hδ.comp δ (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
      let f1 : ℝ → ℂ := fun δ => (mapW ret.K cf branch crit (q.1, (q.2, δ))).1
      let m1 : ℝ → ℂ := fun δ => (M2 (q.1, (q.2, δ))).1
      have hm1_sm : ∀ᶠ δ : ℝ in 𝓝 0, ContDiffAt ℝ ∞ m1 δ := hM_sl.mono fun _ h => h.fst
      have hf1_eq : f1 =ᶠ[𝓝 0] fun δ => q.1.1 + (δ : ℂ) * (W_w cf.a q.1).1 + (δ : ℂ) ^ 2 * m1 δ :=
        hf_sl.mono fun δ hδ => by simpa [f1, m1, Complex.real_smul] using congrArg Prod.fst hδ
      have hnsq_d1 : ∀ᶠ δ : ℝ in 𝓝 0, deriv (fun t => ‖f1 t‖ ^ 2) δ =
          2 * (conj (f1 δ) * deriv f1 δ).re := by
        filter_upwards [hf1_eq.eventually_nhds, hm1_sm] with δ hfe hme
        have hd_f : HasDerivAt f1 (deriv f1 δ) δ := by
          have := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt δ (hasDerivAt_id δ)).mul_const (W_w cf.a q.1).1).const_add q.1.1 |>.add
            (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt δ (hasDerivAt_id δ)).pow 2).mul (hme.differentiableAt (by simp)).hasDerivAt)
          have hd' := this.congr_of_eventuallyEq hfe
          exact hd'.deriv ▸ hd'
        have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt δ hd_f)
        have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt δ hd_f)
        have hsq : HasDerivAt (fun t => (f1 t).re ^ 2 + (f1 t).im ^ 2)
            (2 * (f1 δ).re * (deriv f1 δ).re + 2 * (f1 δ).im * (deriv f1 δ).im) δ := by
          have := (hre.pow 2).add (him.pow 2)
          exact this.congr_deriv (by simp [pow_one])
        have heq_n : (fun t => ‖f1 t‖ ^ 2) = fun t => (f1 t).re ^ 2 + (f1 t).im ^ 2 := funext fun t => by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [heq_n, hsq.deriv]; simp [Complex.mul_re]; ring
      have hdf1_0 : HasDerivAt f1 (W_w cf.a q.1).1 0 := by
        have hδ : HasDerivAt (fun δ : ℝ => (δ : ℂ)) 1 0 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).congr_deriv (by simp)
        have := ((hδ.mul_const (W_w cf.a q.1).1).const_add q.1.1).add
          ((hδ.pow 2).mul (hm1_sm.self_of_nhds.differentiableAt (by simp)).hasDerivAt)
        simpa using this.congr_of_eventuallyEq hf1_eq
      have hddf1_0 : HasDerivAt (deriv f1) ((2 : ℂ) * m1 0) 0 := by
        have hd_ev : ∀ᶠ δ : ℝ in 𝓝 0, deriv f1 δ = (W_w cf.a q.1).1 + (2 : ℂ) * (δ : ℂ) * m1 δ + (δ : ℂ) ^ 2 * deriv m1 δ := by
          filter_upwards [hf1_eq.eventually_nhds, hm1_sm] with δ hfe hme
          have hδ : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 δ :=
            (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt δ (hasDerivAt_id δ)).congr_deriv (by simp)
          have htot := ((hδ.mul_const (W_w cf.a q.1).1).const_add q.1.1).add
            ((hδ.pow 2).mul (hme.differentiableAt (by simp)).hasDerivAt)
          exact (htot.congr_of_eventuallyEq hfe).deriv.trans (by simp [pow_one]; ring)
        have hδ : HasDerivAt (fun δ : ℝ => (δ : ℂ)) 1 0 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).congr_deriv (by simp)
        have hm1d := (hm1_sm.self_of_nhds.differentiableAt (by simp)).hasDerivAt
        have hdm1d := ((contDiffAt_deriv_of_infty hm1_sm.self_of_nhds).differentiableAt (by simp)).hasDerivAt
        have ht := (((hasDerivAt_const 0 (W_w cf.a q.1).1).add ((hδ.const_mul (2 : ℂ)).mul hm1d)).add
          ((hδ.pow 2).mul hdm1d)).congr_of_eventuallyEq hd_ev
        simpa using ht
      have hconj_d : HasDerivAt (fun δ : ℝ => conj (f1 δ)) (conj (W_w cf.a q.1).1) 0 :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hdf1_0
      -- Simplify: derive δ ↦ 2 * (conj (f1 δ) * deriv f1 δ).re directly
      have hd2_mine : HasDerivAt (deriv (fun t => ‖f1 t‖ ^ 2))
          (2 * (‖(W_w cf.a q.1).1‖ ^ 2 + 2 * (conj q.1.1 * m1 0).re)) 0 := by
        have hdm : HasDerivAt (fun δ : ℝ => deriv f1 δ) ((2 : ℂ) * m1 0) 0 := hddf1_0
        have hcd : HasDerivAt (fun δ : ℝ => conj (f1 δ) * deriv f1 δ)
            (conj (W_w cf.a q.1).1 * (W_w cf.a q.1).1 + conj (f1 0) * ((2 : ℂ) * m1 0)) 0 := by
          have := hconj_d.mul hdm
          rw [hdf1_0.deriv] at this
          exact this
        have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hcd).const_mul 2
        refine (hre.congr_of_eventuallyEq hnsq_d1).congr_deriv ?_
        have hf10 : f1 0 = q.1.1 := by simpa using hf1_eq.self_of_nhds
        rw [hf10, show conj (W_w cf.a q.1).1 * (W_w cf.a q.1).1 = ((‖(W_w cf.a q.1).1‖ ^ 2 : ℝ) : ℂ) by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
        simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.re_ofNat, Complex.im_ofNat,
          Complex.conj_re, Complex.conj_im]
        ring
      have heq_d2 := hd2_mine.unique h1
      have hWn : ‖(W_w cf.a q.1).1‖ ^ 2 = ‖q.1.1‖ ^ 2 * omegaXi cf.a q.1.1 ^ 2 := by
        simp only [W_w, J_clm_apply, Prod.smul_fst, Complex.real_smul, norm_mul,
          Complex.norm_real, Complex.norm_I, one_mul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      rw [hWn] at heq_d2
      dsimp only [m1] at heq_d2
      linarith
    · have h1 := mapW_second_Z hyp ret red hc q.1 q.2
      have h2 := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd2
      have hev : (fun δ : ℝ => (deriv (fun t : ℝ => mapW ret.K cf branch crit (q.1, (q.2, t))) δ).2) =ᶠ[𝓝 0]
          deriv (fun t : ℝ => (mapW ret.K cf branch crit (q.1, (q.2, t))).2) := by
        have ht : Tendsto (fun δ : ℝ => (q.1, (q.2, δ))) (𝓝 0) (𝓝 (q.1, (q.2, 0))) :=
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto 0
        filter_upwards [ht.eventually hWsm] with δ hδ
        have hdw := (hδ.comp δ (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)
        exact ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt δ hdw.hasDerivAt).deriv.symm
      have heq := (h2.congr_of_eventuallyEq hev.symm).unique h1
      simp only [ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul] at heq
      linarith
  have havgI : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      ‖q.1.1‖ ^ 2 * C1 ((‖q.1.1‖ ^ 2, q.1.2), (q.2, 0)) =
        rotAvg (fun z =>
          let p := fromW cf.a z
          let n := fieldN ret.K cf q.2 (p.1, p.2, q.1.2)
          fderiv ℝ (fun x : ℝ × ℝ => firstInt cf.a x.1 x.2) p (n.1, n.2.1)) q.1.1 := by
    have ht_inv : Tendsto (fun q : CState × ℝ => (q.1.1, (q.1.2, (q.2, (0 : ℝ))))) (𝓝 (0, 0)) (𝓝 (0, (0, 0))) := by
      have hc : Continuous (fun q : CState × ℝ => (q.1.1, (q.1.2, (q.2, (0 : ℝ))))) := by fun_prop
      exact hc.tendsto _
    have ht_w : Tendsto (fun q : CState × ℝ => q.1.1) (𝓝 (0, 0)) (𝓝 0) :=
      continuous_fst.fst.tendsto _
    have ht3 : Tendsto (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have hc : Continuous (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) := by fun_prop
      exact hc.tendsto _
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hM2_I_Z.and (ht3.eventually hM2_sm))
    filter_upwards [ht_inv.eventually hA2_eq, ht_w.eventually (omegaSq_eq ha), hR12_M2,
      Metric.ball_mem_nhds ((0 : CState), (0 : ℝ)) hr] with q ha2 hω hrm hq
    have hC1_eq : ‖q.1.1‖ ^ 2 * C1 ((‖q.1.1‖ ^ 2, q.1.2), (q.2, 0)) =
        ‖q.1.1‖ ^ 2 * omegaXi cf.a q.1.1 ^ 2 + 2 * (conj q.1.1 * (R1_2 (q.1, (q.2, 0))).1).re := by
      simp only [C1, ep.C1_def, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero, hω]
      have hf1v : q.1.1 * A2 ((‖q.1.1‖ ^ 2, q.1.2), (q.2, 0)) = (R1_2 (q.1, (q.2, 0))).1 := ha2
      rw [← hf1v, ← mul_assoc, mul_comm (conj q.1.1) q.1.1, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.re_ofReal_mul]
      ring
    rw [hC1_eq, congrArg Prod.fst hrm]
    have hL : ∀ (z : ℂ), (conj q.1.1 * (projPParam M2 ((q.1.1, q.1.2), (q.2, 0))).1).re =
        (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (conj (Complex.exp (Complex.I * t) * q.1.1) * (M2 ((Complex.exp (Complex.I * t) * q.1.1, q.1.2), (q.2, 0))).1).re := fun _ => by
      let L : CState →L[ℝ] ℝ := Complex.reCLM.comp ((conj q.1.1 • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℝ))
      have hc : Continuous (fun t : ℝ => rotS_clm (-t) (M2 (rotS_clm t q.1, (q.2, 0)))) :=
        cont_rotConj (K := fun z => M2 (z, (q.2, 0))) fun t => by
          have hm : dist (rotS_clm t q.1, q.2) (0, 0) < r := by
            rw [Prod.dist_eq, dist_zero_right, rotS_clm_norm]
            have := Metric.mem_ball.mp hq; rwa [Prod.dist_eq, dist_zero_right] at this
          exact ((hb hm).2.comp (rotS_clm t q.1) (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
      change L (projPParam M2 (q.1, (q.2, 0))) = _
      unfold projPParam projP
      dsimp only
      rw [map_smul, smul_eq_mul, ← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
      congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [L, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, rotS_clm_apply]
      have : conj (Complex.exp (Complex.I * (t : ℂ)) * q.1.1) = Complex.exp (-(Complex.I * t)) * conj q.1.1 := by
        rw [map_mul, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
      rw [this]; congr 1; rw [show Complex.exp (Complex.I * ↑(-t)) = Complex.exp (-(Complex.I * ↑t)) by congr 1; push_cast; ring]; ring
    have hconst_avg : ‖q.1.1‖ ^ 2 * omegaXi cf.a q.1.1 ^ 2 =
        (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖Complex.exp (Complex.I * t) * q.1.1‖ ^ 2 * omegaXi cf.a (Complex.exp (Complex.I * t) * q.1.1) ^ 2 := by
      have heq : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ)) * q.1.1‖ ^ 2 *
          omegaXi cf.a (Complex.exp (Complex.I * (t : ℂ)) * q.1.1) ^ 2 =
          ‖q.1.1‖ ^ 2 * omegaXi cf.a q.1.1 ^ 2 := fun t => by
        have hnm : ‖Complex.exp (Complex.I * (t : ℂ)) * q.1.1‖ = ‖q.1.1‖ := by
          rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
        rw [hnm, omegaXi_rotInv]
      simp_rw [heq]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [Real.pi_pos.ne']
    rw [hconst_avg, hL q.1.1]
    unfold rotAvg; rw [smul_eq_mul, mul_left_comm 2, ← mul_add]
    have hcon_c : Continuous (fun t : ℝ =>
        ‖Complex.exp (Complex.I * t) * q.1.1‖ ^ 2 * omegaXi cf.a (Complex.exp (Complex.I * t) * q.1.1) ^ 2) := by
      have : (fun t : ℝ => ‖Complex.exp (Complex.I * (t : ℂ)) * q.1.1‖ ^ 2 *
          omegaXi cf.a (Complex.exp (Complex.I * (t : ℂ)) * q.1.1) ^ 2) = fun _ => ‖q.1.1‖ ^ 2 * omegaXi cf.a q.1.1 ^ 2 :=
        funext fun t => by
          have hnm : ‖Complex.exp (Complex.I * (t : ℂ)) * q.1.1‖ = ‖q.1.1‖ := by
            rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]
          rw [hnm, omegaXi_rotInv]
      rw [this]; exact continuous_const
    have hcon_m : Continuous (fun t : ℝ =>
        2 * (conj (Complex.exp (Complex.I * t) * q.1.1) * (M2 ((Complex.exp (Complex.I * t) * q.1.1, q.1.2), (q.2, 0))).1).re) := by
      refine continuous_const.mul (Complex.continuous_re.comp (Continuous.mul ?_ ?_))
      · fun_prop
      · refine continuous_iff_continuousAt.mpr fun t => ?_
        have hm : dist (rotS_clm t q.1, q.2) (0, 0) < r := by
          rw [Prod.dist_eq, dist_zero_right, rotS_clm_norm]
          have := Metric.mem_ball.mp hq; rwa [Prod.dist_eq, dist_zero_right] at this
        exact ContinuousAt.comp (g := fun z : CState => (M2 (z, (q.2, 0))).1) (f := fun s : ℝ => rotS_clm s q.1)
          ((hb hm).2.comp (rotS_clm t q.1) (contDiffAt_id.prodMk contDiffAt_const)).fst.continuousAt
          (hasDerivAt_rotS q.1 t).continuousAt
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hcon_c.intervalIntegrable _ _) (hcon_m.intervalIntegrable _ _)]
    congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
    have hm : dist (rotS_clm t q.1, q.2) (0, 0) < r := by
      rw [Prod.dist_eq, dist_zero_right, rotS_clm_norm]
      have := Metric.mem_ball.mp hq; rwa [Prod.dist_eq, dist_zero_right] at this
    exact (hb hm).1.1
  have havgZ : ∀ᶠ q : CState × ℝ in 𝓝 (0, 0),
      B1 ((‖q.1.1‖ ^ 2, q.1.2), (q.2, 0)) =
        rotAvg (fun z => (fieldN ret.K cf q.2 ((fromW cf.a z).1, (fromW cf.a z).2, q.1.2)).2.2) q.1.1 := by
    have ht_inv : Tendsto (fun q : CState × ℝ => (q.1.1, (q.1.2, (q.2, (0 : ℝ))))) (𝓝 (0, 0)) (𝓝 (0, (0, 0))) := by
      have hc : Continuous (fun q : CState × ℝ => (q.1.1, (q.1.2, (q.2, (0 : ℝ))))) := by fun_prop
      exact hc.tendsto _
    have ht3 : Tendsto (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have hc : Continuous (fun q : CState × ℝ => (q.1, (q.2, (0 : ℝ)))) := by fun_prop
      exact hc.tendsto _
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hM2_I_Z.and (ht3.eventually hM2_sm))
    filter_upwards [ht_inv.eventually hB1_eq, hR12_M2,
      Metric.ball_mem_nhds ((0 : CState), (0 : ℝ)) hr] with q hb1 hrm hq
    have hf2v : B1 ((‖q.1.1‖ ^ 2, q.1.2), (q.2, 0)) = (R1_2 (q.1, (q.2, 0))).2 := hb1
    rw [hf2v, congrArg Prod.snd hrm]
    have hc : Continuous (fun t : ℝ => rotS_clm (-t) (M2 (rotS_clm t q.1, (q.2, 0)))) :=
      cont_rotConj (K := fun z => M2 (z, (q.2, 0))) fun t => by
        have hm : dist (rotS_clm t q.1, q.2) (0, 0) < r := by
          rw [Prod.dist_eq, dist_zero_right, rotS_clm_norm]
          have := Metric.mem_ball.mp hq; rwa [Prod.dist_eq, dist_zero_right] at this
        exact ((hb hm).2.comp (rotS_clm t q.1) (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
    change (ContinuousLinearMap.snd ℝ ℂ ℝ) (projPParam M2 (q.1, (q.2, 0))) = _
    unfold projPParam projP rotAvg
    dsimp only
    rw [map_smul, ← (ContinuousLinearMap.snd ℝ ℂ ℝ).intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
    have hm : dist (rotS_clm t q.1, q.2) (0, 0) < r := by
      rw [Prod.dist_eq, dist_zero_right, rotS_clm_norm]
      have := Metric.mem_ball.mp hq; rwa [Prod.dist_eq, dist_zero_right] at this
    exact (hb hm).1.2
  exact ⟨havgI, havgZ⟩

private lemma normalForm_remBounds {K : Input → Sect} {cf : Coeff} {branch : Params → Sect} {crit : ℝ → ℝ}
    (st : PolyNormState K cf branch crit 10) :
    (∃ C0 > 0, ∀ᶠ q : CState × CPar in 𝓝 (0, 0), ‖st.E q‖ ≤ C0 * ‖q.1‖ ^ 10) ∧
    (∃ C1' > 0, ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      ‖iteratedFDeriv ℝ 1 (fun u => st.E (u, q.2)) q.1‖ ≤ C1' * ‖q.1‖ ^ 9) ∧
    (∃ C2 > 0, ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      ‖iteratedFDeriv ℝ 2 (fun u => st.E (u, q.2)) q.1‖ ≤ C2 * ‖q.1‖ ^ 8) ∧
    (∃ C3 > 0, ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      ‖iteratedFDeriv ℝ 3 (fun u => st.E (u, q.2)) q.1‖ ≤ C3 * ‖q.1‖ ^ 7) := by
  let rem := st.E
  -- Remainder bounds for j = 0, 1, 2, 3 via TaylorIntegral (n = 9) + iteratedFDeriv_bounds_le3
  have hrem0 : ∃ C0 > 0, ∀ᶠ q : CState × CPar in 𝓝 (0, 0), ‖rem q‖ ≤ C0 * ‖q.1‖ ^ 10 := by
    have hc10 := (st.smoothE.atBase.continuousAt_iteratedFDeriv (by simp : ((10 : ℕ) : ℕ∞ω) ≤ ∞)).norm
    obtain ⟨M, hMp, hMv⟩ : ∃ M > 0, ∀ᶠ q : CState × CPar in 𝓝 (0, 0), ‖iteratedFDeriv ℝ 10 rem q‖ ≤ M :=
      ⟨‖iteratedFDeriv ℝ 10 rem (0, 0)‖ + 1, by positivity,
        (hc10.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.mp (st.smoothE.and (hMv.and
      ((continuous_snd.tendsto ((0 : CState), (0 : CPar))).eventually st.vanish)))
    refine ⟨((9 : ℕ).factorial : ℝ)⁻¹ * M, by positivity, ?_⟩
    filter_upwards [Metric.ball_mem_nhds ((0 : CState), (0 : CPar)) hρ] with q hq
    have hq_dist := Metric.mem_ball.mp hq
    have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, dist (τ • q.1, q.2) (0, 0) < ρ := fun τ hτ => by
      rw [Prod.dist_eq] at hq_dist ⊢
      refine max_lt ?_ (le_max_right _ _ |>.trans_lt hq_dist)
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg q.1) hτ.2).trans_lt
        (by simpa [dist_zero_right] using (le_max_left _ _).trans_lt hq_dist)
    have ht_eq := map_add_eq_sum_add_integral_iteratedFDeriv (n := 9) (f := fun x : CState => rem (x, q.2))
      (x := 0) (y := q.1) (fun τ hτ =>
        ((hb (by simpa [zero_add] using hseg τ hτ)).1.comp (0 + τ • q.1)
          (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp))
    simp only [zero_add] at ht_eq
    rw [Finset.sum_eq_zero fun k hk => by
      rw [(hb hq_dist).2.2 k (Finset.mem_range.mp hk) q.1, smul_zero], zero_add] at ht_eq
    rw [ht_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hle : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - τ) ^ 9 • iteratedFDeriv ℝ 10 (fun x => rem (x, q.2)) (τ • q.1) (fun _ => q.1)‖ ≤ M * ‖q.1‖ ^ 10 := by
      intro τ hτ; rw [Set.uIoc_of_le zero_le_one] at hτ
      have h1τ : (1 - τ) ^ 9 ≤ 1 := pow_le_one₀ (by linarith [hτ.2]) (by linarith [hτ.1.le])
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith [hτ.2]) 9)]
      have hml := (iteratedFDeriv ℝ 10 (fun x => rem (x, q.2)) (τ • q.1)).le_opNorm (fun _ => q.1)
      simp only [Finset.prod_const, Finset.card_fin] at hml
      have hclm : ‖iteratedFDeriv ℝ 10 (fun x => rem (x, q.2)) (τ • q.1)‖ ≤ ‖iteratedFDeriv ℝ 10 rem (τ • q.1, q.2)‖ := by
        let emb : CState →L[ℝ] CState × CPar := ContinuousLinearMap.inl ℝ CState CPar
        have hemb_norm : ‖emb‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [emb, Prod.norm_def]
        let sSet : Set (CState × CPar) := Metric.ball (0, 0) ρ
        have hs_on : ContDiffOn ℝ (10 : ℕ∞ω) rem sSet :=
          fun z hz => ((hb (Metric.mem_ball.mp hz)).1.of_le (by simp)).contDiffWithinAt
        have hsm_shift : ContDiffOn ℝ (10 : ℕ∞ω)
            (fun z : CState × CPar => rem ((0, q.2) + z)) ((fun z => (0, q.2) + z) ⁻¹' sSet) :=
          hs_on.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
        let tSet := (fun z : CState × CPar => (0, q.2) + z) ⁻¹' sSet
        have ht_open : IsOpen tSet := Metric.isOpen_ball.preimage (continuous_const.add continuous_id)
        have hpre_open : IsOpen (emb ⁻¹' tSet) := ht_open.preimage emb.continuous
        have hx_mem : emb (τ • q.1) ∈ tSet := by
          change (0, q.2) + emb (τ • q.1) ∈ sSet
          rw [show (0, q.2) + emb (τ • q.1) = (τ • q.1, q.2) by ext <;> simp [emb]]
          exact Metric.mem_ball.mpr (hseg τ ⟨hτ.1.le, hτ.2⟩)
        have hfn : (fun x : CState => rem (x, q.2)) = (fun z : CState × CPar => rem ((0, q.2) + z)) ∘ emb := by
          funext x; simp [emb]
        rw [hfn, ← iteratedFDerivWithin_of_isOpen 10 hpre_open hx_mem,
          emb.iteratedFDerivWithin_comp_right hsm_shift ht_open.uniqueDiffOn hpre_open.uniqueDiffOn hx_mem le_rfl,
          iteratedFDerivWithin_of_isOpen 10 ht_open hx_mem, iteratedFDeriv_comp_add_left,
          show (0, q.2) + emb (τ • q.1) = (τ • q.1, q.2) by ext <;> simp [emb]]
        exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          (by simp only [Finset.prod_const, Finset.card_fin]
              exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hemb_norm))
      calc (1 - τ) ^ 9 * ‖iteratedFDeriv ℝ 10 (fun x => rem (x, q.2)) (τ • q.1) (fun _ => q.1)‖
          ≤ 1 * (M * ‖q.1‖ ^ 10) := mul_le_mul h1τ (hml.trans (mul_le_mul_of_nonneg_right
              (hclm.trans (hb (hseg τ ⟨hτ.1.le, hτ.2⟩)).2.1) (by positivity))) (norm_nonneg _) zero_le_one
        _ = M * ‖q.1‖ ^ 10 := one_mul _
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
    simp only [sub_zero, abs_one, mul_one] at hint
    calc ((9 : ℕ).factorial : ℝ)⁻¹ * _ ≤ ((9 : ℕ).factorial : ℝ)⁻¹ * (M * ‖q.1‖ ^ 10) := by gcongr
      _ = _ := by ring
  obtain ⟨hb0, hb1, hb2, hb3⟩ := iteratedFDeriv_bounds_le3 (d := 9) (by omega) st.smoothE hrem0
  exact ⟨hb0, hb1, hb2, hb3⟩

private lemma normalForm_spectral {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (ha : 0 < cf.a) (st : PolyNormState ret.K cf branch crit 10)
    (ep : NFEquivPart ret.K cf branch crit st)
    (toSect : CState × CPar → Sect)
    (htoSect_def : ∀ q : CState × CPar, toSect q =
      branch (scaledPar crit q.2.1 q.2.2) +
        (q.2.2 * (fromW cf.a (st.fromNF q).1).1, q.2.2 ^ 2 * (fromW cf.a (st.fromNF q).1).2,
         q.2.2 ^ 2 * (st.fromNF q).2))
    (htoSect_sm : SmoothNear toSect (0, 0))
    (htoSect_conj : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), q.2.2 ≠ 0 →
      toSect (st.Q q, q.2) = step ret.K (scaledPar crit q.2.1 q.2.2) (toSect q)) :
    (∀ᶠ p : CPar in 𝓝 0, ∀ u : CState,
      fderiv ℝ (fun x => st.Q (x, p)) 0 u =
        (ep.A ((0, 0), p) * u.1, (1 + p.2 ^ 2 * deriv (fun Z => ep.B1 ((0, Z), p)) 0) * u.2)) ∧
    (∀ᶠ p : CPar in 𝓝 0,
      1 + p.2 ^ 2 * deriv (fun Z => ep.B1 ((0, Z), p)) 0 = lambda3 rate (scaledPar crit p.1 p.2)) ∧
    (∀ᶠ p : CPar in 𝓝 0,
      ‖ep.A ((0, 0), p)‖ ^ 2 = modulusSq ret.K branch rate (scaledPar crit p.1 p.2)) ∧
    (∀ᶠ p : CPar in 𝓝 0, 0 < p.2 →
      ep.A ((0, 0), p) = upper ret.K branch rate (scaledPar crit p.1 p.2)) ∧
    (∀ᶠ p : CPar in 𝓝 0, p.2 < 0 →
      ep.A ((0, 0), p) = conj (upper ret.K branch rate (scaledPar crit p.1 p.2))) := by
  let Q := st.Q; let rem := st.E; let A2 := ep.A2; let A := ep.A; let C1 := ep.C1; let B1 := ep.B1
  have hnfForm := ep.nfForm; have hA_cd := ep.contDiffA; have hA2_cd' := ep.contDiffA2
  have hC1_cd := ep.contDiffC1; have hB1_cd' := ep.contDiffB1; have hnormSqA := ep.normSqA
  have hsc_t0 : Tendsto (fun p : CPar => scaledPar crit p.1 p.2) (𝓝 0) (𝓝 0) := by
    have h := (scaledPar_smooth hc.smooth 0).atBase.continuousAt.tendsto
    rw [show scaledPar crit 0 0 = 0 from scaledPar_zero hc.initial 0] at h
    exact h
  -- Linear part of Q in terms of A((0, 0), p) and B1((0, Z), p)
  have hlinQ : ∀ᶠ p : CPar in 𝓝 0, ∀ u : CState,
      fderiv ℝ (fun x => Q (x, p)) 0 u =
        (A ((0, 0), p) * u.1, (1 + p.2 ^ 2 * deriv (fun Z => B1 ((0, Z), p)) 0) * u.2) := by
    have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have htp : Tendsto (fun p : CPar => (((0 : ℝ), (0 : ℝ)), p)) (𝓝 0) (𝓝 ((0, 0), 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    filter_upwards [ht.eventually st.smoothQ, ht.eventually hnfForm.eventually_nhds,
      ht.eventually st.smoothE, htp.eventually hA_cd, htp.eventually hB1_cd', st.vanish] with
      p hQp hnfp hEp hAp hBp hvp u
    have hQ_d := ((hQp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
    have hA_d : HasFDerivAt (fun x : CState => x.1 * A ((‖x.1‖ ^ 2, x.2), p))
        ((A ((0, 0), p) • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) 0 := by
      have harg : HasFDerivAt (fun x : CState => ((‖x.1‖ ^ 2, x.2), p))
          (((0 : CState →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℂ ℝ)).prod (0 : CState →L[ℝ] CPar)) 0 :=
        (HasFDerivAt.prodMk hasFDerivAt_normSq_fst_zero (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt).prodMk
          (hasFDerivAt_const p 0)
      have hA_c := (show HasFDerivAt A (fderiv ℝ A ((0, 0), p)) ((‖(0 : CState).1‖ ^ 2, (0 : CState).2), p) by
        simpa using (hAp.differentiableAt (by norm_num)).hasFDerivAt).comp (0 : CState) harg
      have hmul := (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.mul hA_c
      refine hmul.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [mul_comm]
    have hB_d : HasFDerivAt (fun x : CState => x.2 + p.2 ^ 2 * B1 ((‖x.1‖ ^ 2, x.2), p))
        (((1 + p.2 ^ 2 * deriv (fun Z => B1 ((0, Z), p)) 0) • ContinuousLinearMap.id ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℂ ℝ)) 0 := by
      have harg : HasFDerivAt (fun x : CState => ((‖x.1‖ ^ 2, x.2), p))
          (((0 : CState →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℂ ℝ)).prod (0 : CState →L[ℝ] CPar)) 0 :=
        (HasFDerivAt.prodMk hasFDerivAt_normSq_fst_zero (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt).prodMk
          (hasFDerivAt_const p 0)
      have hB_c := (show HasFDerivAt B1 (fderiv ℝ B1 ((0, 0), p)) ((‖(0 : CState).1‖ ^ 2, (0 : CState).2), p) by
        simpa using (hBp.differentiableAt (by norm_num)).hasFDerivAt).comp (0 : CState) harg
      have hBZ : HasDerivAt (fun Z : ℝ => B1 ((0, Z), p)) (fderiv ℝ B1 ((0, 0), p) ((0, 1), 0)) 0 :=
        (hBp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
          (((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)).prodMk (hasDerivAt_const 0 p))
      refine ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.add (hB_c.const_mul (p.2 ^ 2))).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
        zero_apply, smul_eq_mul]
      rw [show (((0 : ℝ), v.2), (0 : CPar)) = v.2 • (((0 : ℝ), (1 : ℝ)), (0 : CPar)) by ext <;> simp, map_smul, smul_eq_mul, ← hBZ.deriv]
      ring
    have hr_d : HasFDerivAt (fun x : CState => p.2 ^ 6 • rem (x, p)) (0 : CState →L[ℝ] CState) 0 := by
      have hd := ((hEp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt.const_smul (p.2 ^ 6 : ℝ)
      have hz : fderiv ℝ (st.E ∘ fun x : CState => (id x, p)) 0 = 0 := by
        apply ContinuousLinearMap.ext; intro v
        simpa [iteratedFDeriv_one_apply, Function.comp_def] using hvp 1 (by omega) v
      rw [hz, smul_zero] at hd
      exact hd
    have hev : (fun x : CState => Q (x, p)) =ᶠ[𝓝 (0 : CState)]
        fun x => (x.1 * A ((‖x.1‖ ^ 2, x.2), p), x.2 + p.2 ^ 2 * B1 ((‖x.1‖ ^ 2, x.2), p)) + p.2 ^ 6 • rem (x, p) :=
      ((continuous_id.prodMk continuous_const).tendsto 0).eventually hnfp
    have htot := ((hA_d.prodMk hB_d).add hr_d).congr_of_eventuallyEq hev
    rw [show fderiv ℝ (fun x : CState => Q (x, p)) 0 = fderiv ℝ (st.Q ∘ fun x => (id x, p)) 0 from rfl,
      hQ_d.unique htot]
    simp [mul_comm]
  -- Spectral identification via 3 × 3 real charpoly equality
  have hchar_eq : ∀ᶠ p : CPar in 𝓝 0, p.2 ≠ 0 → ∀ val : ℂ,
      (val - ((1 + p.2 ^ 2 * deriv (fun Z => B1 ((0, Z), p)) 0 : ℝ) : ℂ)) *
        (val - A ((0, 0), p)) * (val - conj (A ((0, 0), p))) =
      (val - (lambda3 rate (scaledPar crit p.1 p.2) : ℂ)) *
        ((val - 1) ^ 2 - (sumAt ret.K branch rate (scaledPar crit p.1 p.2) : ℂ) * (val - 1) +
          (prodAt ret.K branch rate (scaledPar crit p.1 p.2) : ℂ)) := by
    have hpar_t : Tendsto (fun p : CPar => scaledPar crit p.1 p.2) (𝓝 0) (𝓝 0) := hsc_t0
    have ht : Tendsto (fun p : CPar => ((0 : CState), p)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have hfw_sm := fromW_smooth ha
    filter_upwards [ht.eventually st.smoothQ, ht.eventually htoSect_sm,
      ht.eventually htoSect_conj.eventually_nhds, ht.eventually st.smoothFrom,
      ht.eventually st.smoothTo, ht.eventually st.conjugacy.eventually_nhds,
      st.fixesZero, hlinQ, hpar_t.eventually red.characteristic,
      hpar_t.eventually (red.graph.nearPlace.eventually red.layer.smooth)] with
      p hQp hSp hcp hfp htp hcj hfzp hlQp hchar hKsm hδ
    let par := scaledPar crit p.1 p.2
    let lam := A ((0, 0), p)
    let μ₃ := 1 + p.2 ^ 2 * deriv (fun Z => B1 ((0, Z), p)) 0
    let M_Q : Matrix (Fin 3) (Fin 3) ℝ := !![lam.re, -lam.im, 0; lam.im, lam.re, 0; 0, 0, μ₃]
    let Pp := fderiv ℝ (fun u : CState => toSect (u, p)) 0
    let M_P : Matrix (Fin 3) (Fin 3) ℝ := mat (Pp (1, 0), Pp (Complex.I, 0), Pp (0, 1))
    -- Compute Pp inverse on Sect to prove M_P is invertible
    have hPp_inv : ∀ v : Sect, Pp (fderiv ℝ (fun u : CState => st.toNF (u, p)) 0
          (fderiv ℝ (wChart cf.a) 0 (v.1 / p.2, v.2.1 / p.2 ^ 2), v.2.2 / p.2 ^ 2)) = v := by
      intro v
      have hto_d := ((htp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
      have hfr_d := ((hfp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
      have hinv_nf : ∀ w : CState, fderiv ℝ (fun u => st.fromNF (u, p)) 0 (fderiv ℝ (fun u => st.toNF (u, p)) 0 w) = w := by
        intro w
        have hev : (fun u => st.fromNF (st.toNF (u, p), p)) =ᶠ[𝓝 (0 : CState)] id :=
          (((continuous_id.prodMk continuous_const).tendsto 0).eventually hcj).mono fun x hx => hx.2.1
        have hfr_d' : HasFDerivAt (fun u => st.fromNF (u, p)) (fderiv ℝ (fun u => st.fromNF (u, p)) 0) (st.toNF (0, p)) := by
          rw [hfzp.2.2]; exact hfr_d
        have hc := hfr_d'.comp 0 hto_d
        exact DFunLike.congr_fun (hc.unique ((hasFDerivAt_id (0 : CState)).congr_of_eventuallyEq hev)) w
      have hinv_fw : ∀ x : ℝ × ℝ, fderiv ℝ (fromW cf.a) 0 (fderiv ℝ (wChart cf.a) 0 x) = x := by
        have hfw_d' : HasFDerivAt (fromW cf.a) (fderiv ℝ (fromW cf.a) 0) (wChart cf.a 0) := by
          rw [show wChart cf.a 0 = 0 from wChart_zero cf.a]
          exact ((fromW_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
        have h1 := hfw_d'.comp (0 : ℝ × ℝ) ((wChart_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
        have hev : (fun y : ℝ × ℝ => fromW cf.a (wChart cf.a y)) =ᶠ[𝓝 (0 : ℝ × ℝ)] id := fromW_wChart ha
        exact fun x => DFunLike.congr_fun (h1.unique ((hasFDerivAt_id (0 : ℝ × ℝ)).congr_of_eventuallyEq hev)) x
      have hPp_eq : ∀ w : CState, Pp w =
          let df := fderiv ℝ (fun u => st.fromNF (u, p)) 0 w
          let dw := fderiv ℝ (fromW cf.a) 0 df.1
          (p.2 * dw.1, p.2 ^ 2 * dw.2, p.2 ^ 2 * df.2) := by
        intro w
        have hfw_0 : HasFDerivAt (fromW cf.a) (fderiv ℝ (fromW cf.a) 0) (st.fromNF (0, p)).1 := by
          rw [show (st.fromNF (0, p)).1 = 0 by rw [hfzp.2.1]; rfl]
          exact ((fromW_smooth ha).atBase.differentiableAt (by simp)).hasFDerivAt
        have hfr1 : HasFDerivAt (fun u : CState => (st.fromNF (u, p)).1)
            ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (fderiv ℝ (fun u => st.fromNF (u, p)) 0)) 0 :=
          (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp 0 hfr_d
        have hfw_d : HasFDerivAt (fun u : CState => fromW cf.a (st.fromNF (u, p)).1)
            ((fderiv ℝ (fromW cf.a) 0).comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (fderiv ℝ (fun u => st.fromNF (u, p)) 0))) 0 :=
          HasFDerivAt.comp (g := fromW cf.a) (f := fun u : CState => (st.fromNF (u, p)).1) 0 hfw_0 hfr1
        have hs1 := hfw_d.fst.const_mul p.2
        have hs2 := hfw_d.snd.const_mul (p.2 ^ 2)
        have hs3 := hfr_d.snd.const_mul (p.2 ^ 2)
        have htot : HasFDerivAt (fun u : CState => toSect (u, p)) _ 0 :=
          ((hs1.prodMk (hs2.prodMk hs3)).const_add (branch par)).congr_of_eventuallyEq
            (Eventually.of_forall fun u => htoSect_def (u, p))
        exact DFunLike.congr_fun (htot.fderiv) w
      rw [hPp_eq]
      simp only [hinv_nf, hinv_fw]
      apply Prod.ext
      · field_simp [hδ]
      · apply Prod.ext <;> field_simp [hδ]
    -- Show M_P * M_Q = jacobian * M_P and M_P is invertible
    have hconj_d : ∀ u : CState, Pp (fderiv ℝ (fun x => Q (x, p)) 0 u) = fderiv ℝ (step ret.K par) (branch par) (Pp u) := by
      intro u
      have hQ_d := ((hQp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
      have hS_d : HasFDerivAt (fun x : CState => toSect (x, p)) Pp 0 :=
        ((hSp.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
      have hstep_d : HasFDerivAt (step ret.K par) (fderiv ℝ (step ret.K par) (branch par)) (branch par) := by
        have hK_d : DifferentiableAt ℝ ret.K (par, branch par) := hKsm.differentiableAt (by simp)
        exact ((hasFDerivAt_id (branch par)).fst.add
          (hK_d.hasFDerivAt.comp (branch par) ((hasFDerivAt_const par (branch par)).prodMk (hasFDerivAt_id (branch par)))).fst).prodMk
          (((hasFDerivAt_id (branch par)).snd.fst.add ((hK_d.hasFDerivAt.comp (branch par)
            ((hasFDerivAt_const par (branch par)).prodMk (hasFDerivAt_id (branch par)))).snd.fst.const_smul par.2)).prodMk
           ((hasFDerivAt_id (branch par)).snd.snd.add ((hK_d.hasFDerivAt.comp (branch par)
            ((hasFDerivAt_const par (branch par)).prodMk (hasFDerivAt_id (branch par)))).snd.snd.const_smul par.2)))
          |>.differentiableAt.hasFDerivAt
      have hev : (fun x : CState => toSect (Q (x, p), p)) =ᶠ[𝓝 (0 : CState)]
          fun x => step ret.K par (toSect (x, p)) :=
        (((continuous_id.prodMk continuous_const).tendsto 0).eventually hcp).mono fun x hx => hx hδ
      have h1 := (hfzp.1 ▸ hS_d).comp 0 hQ_d
      have hto0 : toSect (0, p) = branch par := by simp [htoSect_def, par, hfzp.2.1, fromW_zero ha]
      have h2_raw : HasFDerivAt (fun x : CState => step ret.K par (toSect (x, p)))
          ((fderiv ℝ (step ret.K par) (branch par)).comp Pp) 0 :=
        HasFDerivAt.comp (g := step ret.K par) (f := fun x : CState => toSect (x, p)) 0
          (hto0.symm ▸ hstep_d) hS_d
      have h2 := h2_raw.congr_of_eventuallyEq hev
      exact DFunLike.congr_fun (h1.unique h2) u
    have hmulVec_eq : ∀ (v : Fin 3 → ℝ),
        let u : CState := (⟨v 0, v 1⟩, v 2)
        M_P.mulVec v = ![ (Pp u).1, (Pp u).2.1, (Pp u).2.2 ] := fun v => by
      have hu : (⟨v 0, v 1⟩, v 2) = v 0 • ((1 : ℂ), (0 : ℝ)) + v 1 • (Complex.I, (0 : ℝ)) + v 2 • ((0 : ℂ), (1 : ℝ)) := by
        apply Prod.ext
        · apply Complex.ext <;> simp
        · simp
      dsimp only
      rw [hu, map_add, map_add, map_smul, map_smul, map_smul]
      ext i; fin_cases i <;>
        simp [M_P, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    have hcomm_mat : M_P * M_Q = jacobian ret.K branch par * M_P := by
      have hcol : ∀ j : Fin 3, (M_P * M_Q).mulVec (Pi.single j 1) = (jacobian ret.K branch par * M_P).mulVec (Pi.single j 1) := by
        intro j
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        let b : Fin 3 → CState := ![ (1, 0), (Complex.I, 0), (0, 1) ]
        have hMQ_b : M_Q.mulVec (Pi.single j 1) =
            ![ (fderiv ℝ (fun x => Q (x, p)) 0 (b j)).1.re,
               (fderiv ℝ (fun x => Q (x, p)) 0 (b j)).1.im,
               (fderiv ℝ (fun x => Q (x, p)) 0 (b j)).2 ] := by
          rw [hlQp (b j)]
          ext i; fin_cases j <;> fin_cases i <;>
            simp [M_Q, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im] <;> ring
        rw [hMQ_b, hmulVec_eq, hmulVec_eq]
        have hJ_mul : ∀ w : Sect, (jacobian ret.K branch par).mulVec ![w.1, w.2.1, w.2.2] =
            ![(fderiv ℝ (step ret.K par) (branch par) w).1,
              (fderiv ℝ (step ret.K par) (branch par) w).2.1,
              (fderiv ℝ (step ret.K par) (branch par) w).2.2] := fun w => by
          have hw : w = w.1 • axis 1 + w.2.1 • vertical + w.2.2 • third := by
            ext <;> simp [axis, vertical, third]
          conv_rhs => rw [hw, map_add, map_add, map_smul, map_smul, map_smul]
          ext i; fin_cases i <;>
            simp [jacobian, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
        have hbj : (⟨(b j).1.re, (b j).1.im⟩, (b j).2) = b j := by ext <;> simp
        have hQbj : (⟨(fderiv ℝ (fun x => Q (x, p)) 0 (b j)).1.re,
                      (fderiv ℝ (fun x => Q (x, p)) 0 (b j)).1.im⟩,
                     (fderiv ℝ (fun x => Q (x, p)) 0 (b j)).2) = fderiv ℝ (fun x => Q (x, p)) 0 (b j) := by
          ext <;> simp
        have hpb : ((⟨(Pi.single j (1 : ℝ) : Fin 3 → ℝ) 0, (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 1⟩,
            (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 2) : CState) = b j := by
          fin_cases j <;> apply Prod.ext <;> simp [b, Complex.ext_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hQbj, hpb, hJ_mul, hconj_d (b j)]
      ext i j
      have := congrFun (hcol j) i
      simpa [Matrix.mulVec_single] using this
    have hMP_surj : Function.Surjective M_P.mulVec := fun y => by
      let v : Sect := (y 0, y 1, y 2)
      let u := fderiv ℝ (fun u : CState => st.toNF (u, p)) 0
        (fderiv ℝ (wChart cf.a) 0 (v.1 / p.2, v.2.1 / p.2 ^ 2), v.2.2 / p.2 ^ 2)
      refine ⟨![u.1.re, u.1.im, u.2], ?_⟩
      rw [hmulVec_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      rw [show (⟨u.1.re, u.1.im⟩, u.2) = u by ext <;> simp, hPp_inv v]
      ext i; fin_cases i <;> simp [v]
    have hMP_unit : IsUnit M_P.det := by
      have hinj : Function.Injective M_P.mulVecLin :=
        LinearMap.injective_iff_surjective.mpr (show Function.Surjective M_P.mulVecLin from hMP_surj)
      refine isUnit_iff_ne_zero.mpr fun hd => ?_
      obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      exact hv (hinj (by simpa using hmv))
    have hchar_mat : M_Q.charpoly = (jacobian ret.K branch par).charpoly := by
      have hsim : M_Q = M_P⁻¹ * (jacobian ret.K branch par * M_P) := by
        rw [← hcomm_mat, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M_P hMP_unit, Matrix.one_mul]
      rw [hsim, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv M_P hMP_unit, Matrix.mul_one]
    intro val
    rw [← charpoly_diag_block lam μ₃ val, hchar_mat]
    exact hchar val
  -- Deduce specWeak, specMod, specUpper, specLower
  have hspecWeak : ∀ᶠ p : CPar in 𝓝 0,
      1 + p.2 ^ 2 * deriv (fun Z => B1 ((0, Z), p)) 0 = lambda3 rate (scaledPar crit p.1 p.2) := by
    have hpar_t : Tendsto (fun p : CPar => scaledPar crit p.1 p.2) (𝓝 0) (𝓝 0) := hsc_t0
    let res : CPar → ℝ := fun p =>
      let μ₃ := 1 + p.2 ^ 2 * deriv (fun Z => B1 ((0, Z), p)) 0
      let par := scaledPar crit p.1 p.2
      (μ₃ - 1) ^ 2 - sumAt ret.K branch rate par * (μ₃ - 1) + prodAt ret.K branch rate par
    have hdiv_r : ∀ᶠ p : CPar in 𝓝 0, p.2 ≠ 0 →
        p.2 ^ 2 * (p.2 ^ 2 * (deriv (fun Z => B1 ((0, Z), p)) 0) ^ 2 -
          sumAt ret.K branch rate (scaledPar crit p.1 p.2) * deriv (fun Z => B1 ((0, Z), p)) 0 +
          coef ret.K branch rate (scaledPar crit p.1 p.2)) ≠ 0 →
        1 + p.2 ^ 2 * deriv (fun Z => B1 ((0, Z), p)) 0 = lambda3 rate (scaledPar crit p.1 p.2) := by
      filter_upwards [hchar_eq] with p hcp hδ hne
      have h0 := hcp hδ ((1 + p.2 ^ 2 * deriv (fun Z => B1 ((0, Z), p)) 0 : ℝ) : ℂ)
      simp only [sub_self, zero_mul] at h0
      have hfac : (((1 + p.2 ^ 2 * deriv (fun Z => B1 ((0, Z), p)) 0 : ℝ) : ℂ) - 1) ^ 2 -
          (sumAt ret.K branch rate (scaledPar crit p.1 p.2) : ℂ) *
            (((1 + p.2 ^ 2 * deriv (fun Z => B1 ((0, Z), p)) 0 : ℝ) : ℂ) - 1) +
          (prodAt ret.K branch rate (scaledPar crit p.1 p.2) : ℂ) =
          ((p.2 ^ 2 * (p.2 ^ 2 * (deriv (fun Z => B1 ((0, Z), p)) 0) ^ 2 -
            sumAt ret.K branch rate (scaledPar crit p.1 p.2) * deriv (fun Z => B1 ((0, Z), p)) 0 +
            coef ret.K branch rate (scaledPar crit p.1 p.2)) : ℝ) : ℂ) := by
        unfold prodAt scaledPar; push_cast; ring
      rw [hfac] at h0
      have h0' := (mul_eq_zero.mp h0.symm).resolve_right (by exact_mod_cast hne)
      exact_mod_cast sub_eq_zero.mp h0'
    have htp : Tendsto (fun p : CPar => (((0 : ℝ), (0 : ℝ)), p)) (𝓝 0) (𝓝 ((0, 0), 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have hBd_cont : ContinuousAt (fun p : CPar => deriv (fun Z => B1 ((0, Z), p)) 0) 0 := by
      have heq : ∀ᶠ p : CPar in 𝓝 0, deriv (fun Z => B1 ((0, Z), p)) 0 = fderiv ℝ B1 ((0, 0), p) ((0, 1), 0) :=
        (htp.eventually hB1_cd').mono fun p hp =>
          ((hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
            (((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)).prodMk (hasDerivAt_const 0 p))).deriv
      have hc' : ContinuousAt (fun p : CPar => fderiv ℝ B1 ((0, 0), p) ((0, 1), 0)) 0 :=
        (((htp.eventually hB1_cd').self_of_nhds.fderiv_right (m := 1) (by norm_num)).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const
      exact hc'.congr (Filter.EventuallyEq.symm heq)
    have hsc_c : ContinuousAt (fun p : CPar => scaledPar crit p.1 p.2) 0 :=
      (scaledPar_smooth hc.smooth 0).atBase.continuousAt
    have hsum_c : ContinuousAt (fun p : CPar => sumAt ret.K branch rate (scaledPar crit p.1 p.2)) 0 :=
      ContinuousAt.comp (g := sumAt ret.K branch rate) (f := fun p : CPar => scaledPar crit p.1 p.2)
        (by rw [show scaledPar crit (0 : CPar).1 (0 : CPar).2 = 0 from scaledPar_zero hc.initial 0]; exact red.smoothSum.atBase.continuousAt) hsc_c
    have hcoef_c : ContinuousAt (fun p : CPar => coef ret.K branch rate (scaledPar crit p.1 p.2)) 0 :=
      ContinuousAt.comp (g := coef ret.K branch rate) (f := fun p : CPar => scaledPar crit p.1 p.2)
        (by rw [show scaledPar crit (0 : CPar).1 (0 : CPar).2 = 0 from scaledPar_zero hc.initial 0]; exact red.smoothCoef.atBase.continuousAt) hsc_c
    have hnz : ∀ᶠ p : CPar in 𝓝 0,
        p.2 ^ 2 * (deriv (fun Z => B1 ((0, Z), p)) 0) ^ 2 -
          sumAt ret.K branch rate (scaledPar crit p.1 p.2) * deriv (fun Z => B1 ((0, Z), p)) 0 +
          coef ret.K branch rate (scaledPar crit p.1 p.2) ≠ 0 := by
      have hct : ContinuousAt (fun p : CPar =>
          p.2 ^ 2 * (deriv (fun Z => B1 ((0, Z), p)) 0) ^ 2 -
            sumAt ret.K branch rate (scaledPar crit p.1 p.2) * deriv (fun Z => B1 ((0, Z), p)) 0 +
            coef ret.K branch rate (scaledPar crit p.1 p.2)) 0 :=
        (((continuousAt_snd.pow 2).mul (hBd_cont.pow 2)).sub (hsum_c.mul hBd_cont)).add hcoef_c
      exact hct.eventually_ne (by simp [scaledPar_zero hc.initial, red.sumZero, red.coefZero, ha.ne'])
    filter_upwards [hdiv_r, hnz] with p hd hne
    by_cases hδ : p.2 = 0
    · simp [hδ, scaledPar_zero hc.initial, lambda3, weakValue]
    · exact hd hδ (mul_ne_zero (pow_ne_zero 2 hδ) hne)
  have hspecMod : ∀ᶠ p : CPar in 𝓝 0,
      ‖A ((0, 0), p)‖ ^ 2 = modulusSq ret.K branch rate (scaledPar crit p.1 p.2) := by
    have hpar_t : Tendsto (fun p : CPar => scaledPar crit p.1 p.2) (𝓝 0) (𝓝 0) := hsc_t0
    have htp : Tendsto (fun p : CPar => (((0 : ℝ), (0 : ℝ)), p)) (𝓝 0) (𝓝 ((0, 0), 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have hA_im : ∀ᶠ p : CPar in 𝓝 0, p.2 ≠ 0 → 0 < (A ((0, 0), p)).im ∨ (A ((0, 0), p)).im < 0 := by
      have hne_im : ∀ᶠ p : CPar in 𝓝 0,
          (A ((0, 0), p)).im = p.2 * (omegaSq cf.a 0 + p.2 * (A2 ((0, 0), p)).im) :=
        Eventually.of_forall fun p => by
          simp [A, ep.A_def, Complex.add_im, Complex.mul_im, pow_two]; ring
      have hpos_f : ∀ᶠ p : CPar in 𝓝 0, 0 < omegaSq cf.a 0 + p.2 * (A2 ((0, 0), p)).im := by
        have hct : ContinuousAt (fun p : CPar => omegaSq cf.a 0 + p.2 * (A2 ((0, 0), p)).im) 0 :=
          continuousAt_const.add (continuousAt_snd.mul (Complex.continuous_im.continuousAt.comp
            (((htp.eventually hA2_cd').self_of_nhds).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))))
        exact continuousAt_const.eventually_lt hct (by simp [omegaSq_zero ha, Real.sqrt_pos.mpr ha])
      filter_upwards [hne_im, hpos_f] with p heq hp hδ
      rw [heq]
      rcases lt_or_gt_of_ne hδ with hn | hp'
      · exact Or.inr (mul_neg_of_neg_of_pos hn hp)
      · exact Or.inl (mul_pos hp' hp)
    filter_upwards [hchar_eq, hspecWeak, hA_im, hpar_t.eventually red.characteristic] with p hcp hw him hch
    by_cases hδ : p.2 = 0
    · have hA1 : A ((0, 0), p) = 1 := by simp [A, ep.A_def, hδ]
      rw [hA1, norm_one, one_pow, show scaledPar crit p.1 p.2 = 0 by simp [hδ, scaledPar_zero hc.initial], red.modZero]
    · have hroot : (spectrumPoly ret.K branch (scaledPar crit p.1 p.2)).IsRoot (A ((0, 0), p)) := by
        rw [Polynomial.IsRoot.def, spectrumPoly, hch]
        have := hcp hδ (A ((0, 0), p))
        rw [hw] at this; simpa using this.symm
      rcases him hδ with hp | hn
      · exact nonrealProduct hch hp hroot
      · have hroot_c : (spectrumPoly ret.K branch (scaledPar crit p.1 p.2)).IsRoot (conj (A ((0, 0), p))) := by
          rw [Polynomial.IsRoot.def, spectrumPoly, hch]
          have := hcp hδ (conj (A ((0, 0), p)))
          rw [hw] at this; simpa using this.symm
        have hnp := nonrealProduct hch (by simp; linarith) hroot_c
        simpa [modulusSq, Complex.norm_conj] using hnp
  have hspecPair : ∀ᶠ p : CPar in 𝓝 0,
      (0 < p.2 → A ((0, 0), p) = upper ret.K branch rate (scaledPar crit p.1 p.2)) ∧
      (p.2 < 0 → A ((0, 0), p) = conj (upper ret.K branch rate (scaledPar crit p.1 p.2))) := by
    have hpar_t : Tendsto (fun p : CPar => scaledPar crit p.1 p.2) (𝓝 0) (𝓝 0) := hsc_t0
    have htp : Tendsto (fun p : CPar => (((0 : ℝ), (0 : ℝ)), p)) (𝓝 0) (𝓝 ((0, 0), 0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have hpos_f : ∀ᶠ p : CPar in 𝓝 0, 0 < omegaSq cf.a 0 + p.2 * (A2 ((0, 0), p)).im := by
      have hct : ContinuousAt (fun p : CPar => omegaSq cf.a 0 + p.2 * (A2 ((0, 0), p)).im) 0 :=
        continuousAt_const.add (continuousAt_snd.mul (Complex.continuous_im.continuousAt.comp
          (((htp.eventually hA2_cd').self_of_nhds).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))))
      exact continuousAt_const.eventually_lt hct (by simp [omegaSq_zero ha, Real.sqrt_pos.mpr ha])
    have hdisc_neg : ∀ᶠ p : CPar in 𝓝 0, p.2 ≠ 0 → discr ret.K branch rate (scaledPar crit p.1 p.2) < 0 := by
      have hsum_d : ∀ᶠ p : CPar in 𝓝 0, p.2 ≠ 0 →
          sumAt ret.K branch rate (scaledPar crit p.1 p.2) ^ 2 < 2 * p.2 ^ 2 * cf.a := by
        -- From hspecMod: sumAt = p.2^2 * (C1 - coef) → O(p.2^2), so sumAt^2 = O(p.2^4)
        have hC1_0 : ContinuousAt (fun p : CPar => C1 ((0, 0), p)) 0 :=
          ((htp.eventually hC1_cd).self_of_nhds).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
        have hsc_c : ContinuousAt (fun p : CPar => scaledPar crit p.1 p.2) 0 :=
          (scaledPar_smooth hc.smooth 0).atBase.continuousAt
        have hc_t : ContinuousAt (fun p : CPar => coef ret.K branch rate (scaledPar crit p.1 p.2)) 0 :=
          ContinuousAt.comp (g := coef ret.K branch rate) (f := fun p : CPar => scaledPar crit p.1 p.2)
            (by rw [show scaledPar crit (0 : CPar).1 (0 : CPar).2 = 0 from scaledPar_zero hc.initial 0]; exact red.smoothCoef.atBase.continuousAt) hsc_c
        have hsq_bd : ∀ᶠ p : CPar in 𝓝 0, |C1 ((0, 0), p) - coef ret.K branch rate (scaledPar crit p.1 p.2)| <
            |C1 ((0, 0), 0) - cf.a| + 1 := by
          have hsub_c : ContinuousAt (fun p : CPar => |C1 ((0, 0), p) - coef ret.K branch rate (scaledPar crit p.1 p.2)|) 0 :=
            (hC1_0.sub hc_t).abs
          exact hsub_c.eventually (by
            simpa [scaledPar_zero hc.initial, red.coefZero] using gt_mem_nhds (lt_add_one _))
        have hδ_sm : ∀ᶠ p : CPar in 𝓝 0, p.2 ^ 2 * (|C1 ((0, 0), 0) - cf.a| + 1) ^ 2 < 2 * cf.a := by
          have hct : ContinuousAt (fun p : CPar => p.2 ^ 2 * (|C1 ((0, 0), 0) - cf.a| + 1) ^ 2) 0 :=
            (continuousAt_snd.pow 2).mul continuousAt_const
          exact hct.eventually (by simpa using gt_mem_nhds (by linarith : (0 : ℝ) < 2 * cf.a))
        filter_upwards [hspecMod, hsq_bd, hδ_sm] with p hm hbd hsm hδ
        have hseq : sumAt ret.K branch rate (scaledPar crit p.1 p.2) =
            p.2 ^ 2 * (C1 ((0, 0), p) - coef ret.K branch rate (scaledPar crit p.1 p.2)) := by
          rw [hnormSqA] at hm; simp only [modulusSq, prodAt, scaledPar] at hm ⊢; linarith
        rw [hseq, mul_pow]
        have h1 : (C1 ((0, 0), p) - coef ret.K branch rate (scaledPar crit p.1 p.2)) ^ 2 ≤
            (|C1 ((0, 0), 0) - cf.a| + 1) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd.le 2
        calc (p.2 ^ 2) ^ 2 * (C1 ((0, 0), p) - coef ret.K branch rate (scaledPar crit p.1 p.2)) ^ 2
            ≤ p.2 ^ 4 * (|C1 ((0, 0), 0) - cf.a| + 1) ^ 2 :=
              mul_le_mul (le_of_eq (by ring)) h1 (sq_nonneg _) (by positivity)
          _ = p.2 ^ 2 * (p.2 ^ 2 * (|C1 ((0, 0), 0) - cf.a| + 1) ^ 2) := by ring
          _ < p.2 ^ 2 * (2 * cf.a) := mul_lt_mul_of_pos_left hsm (sq_pos_of_ne_zero hδ)
          _ = 2 * p.2 ^ 2 * cf.a := by ring
      have hc_gt : ∀ᶠ p : CPar in 𝓝 0, cf.a / 2 < coef ret.K branch rate (scaledPar crit p.1 p.2) := by
        have hsc_c : ContinuousAt (fun p : CPar => scaledPar crit p.1 p.2) 0 :=
          (scaledPar_smooth hc.smooth 0).atBase.continuousAt
        have hc_t : ContinuousAt (fun p : CPar => coef ret.K branch rate (scaledPar crit p.1 p.2)) 0 :=
          ContinuousAt.comp (g := coef ret.K branch rate) (f := fun p : CPar => scaledPar crit p.1 p.2)
            (by rw [show scaledPar crit (0 : CPar).1 (0 : CPar).2 = 0 from scaledPar_zero hc.initial 0]; exact red.smoothCoef.atBase.continuousAt) hsc_c
        exact continuousAt_const.eventually_lt hc_t (by simp [scaledPar_zero hc.initial, red.coefZero]; linarith)
      filter_upwards [hsum_d, hc_gt] with p hs hc' hδ
      unfold discr prodAt
      rw [show (scaledPar crit p.1 p.2).2 = p.2 ^ 2 from rfl]
      have hpos : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hδ
      have h2 := mul_lt_mul_of_pos_left hc' hpos
      linarith [hs hδ]
    filter_upwards [hchar_eq, hspecWeak, hpos_f, hdisc_neg, hpar_t.eventually red.characteristic] with p hcp hw hpf hd hch
    have him_eq : (A ((0, 0), p)).im = p.2 * (omegaSq cf.a 0 + p.2 * (A2 ((0, 0), p)).im) := by
      simp [A, ep.A_def, Complex.add_im, Complex.mul_im, pow_two]; ring
    constructor
    · intro hp
      have hsplit := conjugateSplit hch (hd hp.ne')
      have hroot : (spectrumPoly ret.K branch (scaledPar crit p.1 p.2)).IsRoot (A ((0, 0), p)) := by
        rw [Polynomial.IsRoot.def, spectrumPoly, hch]
        have := hcp hp.ne' (A ((0, 0), p))
        rw [hw] at this; simpa using this.symm
      rcases hsplit.roots.mp hroot with h1 | h2 | h3
      · have := congrArg Complex.im h1; rw [him_eq, Complex.ofReal_im] at this
        linarith [mul_pos hp hpf]
      · exact h2
      · have := congrArg Complex.im h3; rw [him_eq, Complex.conj_im] at this
        have hu := upperPositive (hd hp.ne')
        linarith [mul_pos hp hpf]
    · intro hn
      have hsplit := conjugateSplit hch (hd hn.ne)
      have hroot : (spectrumPoly ret.K branch (scaledPar crit p.1 p.2)).IsRoot (A ((0, 0), p)) := by
        rw [Polynomial.IsRoot.def, spectrumPoly, hch]
        have := hcp hn.ne (A ((0, 0), p))
        rw [hw] at this; simpa using this.symm
      rcases hsplit.roots.mp hroot with h1 | h2 | h3
      · have := congrArg Complex.im h1; rw [him_eq, Complex.ofReal_im] at this
        linarith [mul_neg_of_neg_of_pos hn hpf]
      · have := congrArg Complex.im h2; rw [him_eq] at this
        have hu := upperPositive (hd hn.ne)
        linarith [mul_neg_of_neg_of_pos hn hpf]
      · exact h3
  exact ⟨hlinQ, hspecWeak, hspecMod, hspecPair.mono fun _ h => h.1, hspecPair.mono fun _ h => h.2⟩

/-- Lemma 5.2 (at `C⁶` regularity for the equivariant coefficients `A, C₁, B₁`): full normal form through degree 9 with `C⁶` equivariant part, eq. (5.11), and spectral identification. -/
theorem SimpleII.normalForm {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (ha : 0 < cf.a) :
    Nonempty (NormalFormData hyp ret red hc) := by
  obtain ⟨avg⟩ := hyp.averagingStep ret red hc ha
  obtain ⟨ld⟩ := linearDiagStep ha avg
  obtain ⟨st⟩ := polyNorm_iter ha ld
  obtain ⟨ep⟩ := normalForm_equivPart hyp ret red hc ha st
  obtain ⟨havgI, havgZ⟩ := normalForm_avgIdentities hyp ret red hc ha st ep
  obtain ⟨hb0, hb1, hb2, hb3⟩ := normalForm_remBounds st
  let toSect : CState × CPar → Sect := fun q =>
    branch (scaledPar crit q.2.1 q.2.2) +
      (q.2.2 * (fromW cf.a (st.fromNF q).1).1, q.2.2 ^ 2 * (fromW cf.a (st.fromNF q).1).2,
       q.2.2 ^ 2 * (st.fromNF q).2)
  let fromSect : Sect × CPar → CState := fun q =>
    let d := q.1 - branch (scaledPar crit q.2.1 q.2.2)
    st.toNF ((wChart cf.a (d.1 / q.2.2, d.2.1 / q.2.2 ^ 2), d.2.2 / q.2.2 ^ 2), q.2)
  have htoSect_sm : SmoothNear toSect (0, 0) := by
    have hpar := scaledPar_smooth hc.smooth 0
    have hp_t : Tendsto (fun q : CState × CPar => q.2) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.tendsto _
    have hsc_t : Tendsto (fun q : CState × CPar => scaledPar crit q.2.1 q.2.2) (𝓝 (0, 0)) (𝓝 0) := by
      have h := hpar.atBase.continuousAt.tendsto.comp hp_t
      rw [show scaledPar crit 0 0 = 0 from scaledPar_zero hc.initial 0] at h
      exact h
    have hfw_t : Tendsto (fun q : CState × CPar => (st.fromNF q).1) (𝓝 (0, 0)) (𝓝 0) := by
      simpa [(st.fixesZero.self_of_nhds).2.1] using st.smoothFrom.atBase.continuousAt.fst.tendsto
    filter_upwards [hp_t.eventually hpar, hsc_t.eventually red.graph.smooth,
      st.smoothFrom, hfw_t.eventually (fromW_smooth ha)] with q hp hbr hfn hfw
    have hfwq := hfw.comp q hfn.fst
    exact (hbr.comp q (hp.comp q contDiffAt_snd)).add
      ((contDiffAt_snd.snd.mul hfwq.fst).prodMk
        (((contDiffAt_snd.snd.pow 2).mul hfwq.snd).prodMk
          ((contDiffAt_snd.snd.pow 2).mul hfn.snd)))
  have htoSect_conj : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), q.2.2 ≠ 0 →
      toSect (st.Q q, q.2) = step ret.K (scaledPar crit q.2.1 q.2.2) (toSect q) := by
    have hsq0 : scaledQ ret.K branch crit ((0, 0), 0) = 0 := (scaledQ_jet hyp ret red hc 0 0).1
    have hsq_c := scaledQ_conj red.layer.smooth red.layer.zero red.graph.smooth red.graph.initial
      hc.smooth hc.initial 0 0
    have hfw_t : Tendsto (fun q : CState × CPar => (st.fromNF q).1) (𝓝 (0, 0)) (𝓝 0) := by
      simpa [(st.fixesZero.self_of_nhds).2.1] using st.smoothFrom.atBase.continuousAt.fst.tendsto
    have hin_t : Tendsto (fun q : CState × CPar =>
        ((((fromW cf.a (st.fromNF q).1).1, (fromW cf.a (st.fromNF q).1).2, (st.fromNF q).2), q.2.1), q.2.2))
        (𝓝 (0, 0)) (𝓝 ((0, 0), 0)) := by
      have h1 := (fromW_smooth ha).atBase.continuousAt.tendsto.comp hfw_t
      rw [fromW_zero ha] at h1
      have h2 : Tendsto (fun q : CState × CPar => (st.fromNF q).2) (𝓝 (0, 0)) (𝓝 0) := by
        simpa [(st.fixesZero.self_of_nhds).2.1] using st.smoothFrom.atBase.continuousAt.snd.tendsto
      exact ((((continuous_fst.tendsto _).comp h1).prodMk_nhds
        (((continuous_snd.tendsto _).comp h1).prodMk_nhds h2)).prodMk_nhds
        (continuous_snd.fst.tendsto _)).prodMk_nhds (continuous_snd.snd.tendsto _)
    have hsq_sm := scaledQ_smooth red.layer.smooth red.layer.zero red.graph.smooth red.graph.initial
      hc.smooth hc.initial 0 0
    have hout_t : Tendsto (fun q : CState × CPar =>
        let out := scaledQ ret.K branch crit ((((fromW cf.a (st.fromNF q).1).1, (fromW cf.a (st.fromNF q).1).2, (st.fromNF q).2), q.2.1), q.2.2)
        (out.1, out.2.1)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      have h1 := hsq_sm.atBase.continuousAt.tendsto.comp hin_t
      rw [hsq0] at h1
      exact ((continuous_fst.tendsto (0 : Sect)).comp h1).prodMk_nhds
        (((continuous_fst.comp continuous_snd).tendsto (0 : Sect)).comp h1)
    filter_upwards [st.conjugacy, hin_t.eventually hsq_c, hout_t.eventually (fromW_wChart ha)] with q hc' hsc hfw hδ
    have h1 := congrArg (fun u : CState =>
      branch (scaledPar crit q.2.1 q.2.2) +
        (q.2.2 * (fromW cf.a u.1).1, q.2.2 ^ 2 * (fromW cf.a u.1).2, q.2.2 ^ 2 * u.2)) hc'.2.2
    dsimp only [toSect, mapW] at h1 ⊢
    rw [h1, hfw]; exact hsc hδ
  obtain ⟨hlinQ, hspecWeak, hspecMod, hspecUpper, hspecLower⟩ :=
    normalForm_spectral hyp ret red hc ha st ep toSect (fun _ => rfl) htoSect_sm htoSect_conj
  refine ⟨⟨st.Q, st.E, st.fromNF, st.toNF, ep.A, ep.C1, ep.B1, toSect, fromSect,
    st.smoothQ, st.smoothE, st.smoothFrom, st.smoothTo, htoSect_sm,
    ep.contDiffA, ep.contDiffC1, ep.contDiffB1, ?_, st.deltaZero, ep.nfForm, ep.normSqA,
    fun q => by simp [ep.A_def], ep.A_expand, havgI, havgZ, hb0, hb1, hb2, hb3,
    st.conjugacy, htoSect_conj, fun _ => rfl, hlinQ, hspecWeak, hspecMod, hspecUpper, hspecLower⟩⟩
  filter_upwards [st.fixesZero, ep.B1_zero] with p h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2, by simp [toSect, h1.2.1, fromW_zero ha]⟩

end ToralFSN
