module

public import Passage24.Proof.OutwardCurve
public import I41.Common.Flow

/-!
# Theorem 2.4, Step 5: Suspension, annulus embedding, and passage

Constructs the deck-group action `deckZ`, local ODE uniqueness on compact intervals,
a uniform flight-time lower bound `exists_flight_time_lb`, and the `C^1` embedded
suspension strip `exists_local_suspension` realizing both `passage` and `suspends`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff NNReal Classical

namespace Passage24.Proof

namespace Suspension

/-! ### 1. Deck action on the phase tube -/

/-- Lift deck transformation corresponding to `m : ℤ` phase turns. -/
def deckZ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Tube E) (m : ℤ) (p : ℝ × E) : ℝ × E :=
  (p.1 + (m : ℝ), if m % 2 = 0 then p.2 else T.seam p.2)

private lemma deckZ_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Tube E) (p : ℝ × E) : deckZ T 0 p = p := by
  simp [deckZ]

private lemma deckZ_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Tube E) (hseam : ∀ z, T.seam (T.seam z) = z) (m n : ℤ) (p : ℝ × E) :
    deckZ T m (deckZ T n p) = deckZ T (m + n) p := by
  ext
  · dsimp only [deckZ]; push_cast; ring
  · dsimp only [deckZ]
    have hmn : (m + n) % 2 = 0 ↔ (m % 2 = 0 ↔ n % 2 = 0) := by omega
    by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
    · simp [hm, hn, show (m + n) % 2 = 0 by omega]
    · simp [hm, hn, show (m + n) % 2 ≠ 0 by omega]
    · simp [hm, hn, show (m + n) % 2 ≠ 0 by omega]
    · simp [hm, hn, show (m + n) % 2 = 0 by omega, hseam]

private lemma deckZ_neg_deckZ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Tube E) (hseam : ∀ z, T.seam (T.seam z) = z) (m : ℤ) (p : ℝ × E) :
    deckZ T (-m) (deckZ T m p) = p := by
  rw [deckZ_add T hseam, neg_add_cancel, deckZ_zero]

private lemma deckZ_inj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Tube E) (hseam : ∀ z, T.seam (T.seam z) = z) (m : ℤ) :
    Function.Injective (deckZ T m) := fun _ _ h => by
  have := congrArg (deckZ T (-m)) h
  simpa only [deckZ_neg_deckZ T hseam] using this

private lemma samePoint_iff_deckZ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Tube E) (a b : ℝ × E) :
    samePoint T a b ↔ ∃ m : ℤ, b = deckZ T m a := by
  constructor
  · rintro ⟨m, h1, h2⟩; exact ⟨m, Prod.ext h1 h2⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, rfl, rfl⟩

private lemma deckZ_contDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Tube E) (m : ℤ) : ContDiff ℝ ∞ (deckZ T m) := by
  by_cases hm : m % 2 = 0
  · change ContDiff ℝ ∞ (fun p : ℝ × E => (p.1 + (m : ℝ), if m % 2 = 0 then p.2 else T.seam p.2))
    simp only [hm, ↓reduceIte]
    exact (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  · change ContDiff ℝ ∞ (fun p : ℝ × E => (p.1 + (m : ℝ), if m % 2 = 0 then p.2 else T.seam p.2))
    simp only [hm, ↓reduceIte]
    exact (contDiff_fst.add contDiff_const).prodMk (T.seam.contDiff.comp contDiff_snd)

private lemma deckZ_mem_region {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Tube E) (hreg : ∀ z ∈ T.region, T.seam z ∈ T.region) (m : ℤ) {p : ℝ × E}
    (hp : p.2 ∈ T.region) : (deckZ T m p).2 ∈ T.region := by
  dsimp only [deckZ]
  split_ifs
  · exact hp
  · exact hreg p.2 hp

private lemma deckZ_field {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Tube E) (hseam : ∀ z, T.seam (T.seam z) = z)
    (hreg : ∀ z ∈ T.region, T.seam z ∈ T.region)
    (hcov : ∀ θ z, z ∈ T.region → T.field (θ + 1, T.seam z) = ((T.field (θ, z)).1, T.seam (T.field (θ, z)).2))
    (m : ℤ) {p : ℝ × E} (hp : p.2 ∈ T.region) :
    T.field (deckZ T m p) =
      ((T.field p).1, if m % 2 = 0 then (T.field p).2 else T.seam (T.field p).2) := by
  have h1 : ∀ {q : ℝ × E}, q.2 ∈ T.region →
      T.field (deckZ T 1 q) = ((T.field q).1, T.seam (T.field q).2) := fun {q} hq => by
    simpa [deckZ] using hcov q.1 q.2 hq
  have hm1 : ∀ {q : ℝ × E}, q.2 ∈ T.region →
      T.field (deckZ T (-1) q) = ((T.field q).1, T.seam (T.field q).2) := fun {q} hq => by
    have hq' := hreg q.2 hq
    have hc := hcov (q.1 - 1) (T.seam q.2) hq'
    rw [sub_add_cancel, hseam] at hc
    have hfst := (congrArg Prod.fst hc).symm
    have hsnd := congrArg (fun e => T.seam e) (congrArg Prod.snd hc)
    simp only [hseam] at hsnd
    refine Prod.ext ?_ ?_
    · change (T.field (q.1 + ((-1 : ℤ) : ℝ), T.seam q.2)).1 = (T.field q).1
      rw [show q.1 + ((-1 : ℤ) : ℝ) = q.1 - 1 by push_cast; ring]; exact hfst
    · change (T.field (q.1 + ((-1 : ℤ) : ℝ), T.seam q.2)).2 = T.seam (T.field q).2
      rw [show q.1 + ((-1 : ℤ) : ℝ) = q.1 - 1 by push_cast; ring]; exact hsnd.symm
  have hpos : ∀ (n : ℕ), ∀ {q : ℝ × E}, q.2 ∈ T.region →
      T.field (deckZ T n q) =
        ((T.field q).1, if (n : ℤ) % 2 = 0 then (T.field q).2 else T.seam (T.field q).2) := by
    intro n; induction n with
    | zero => intro q _; simp [deckZ]
    | succ n ih =>
      intro q hq
      have heq : deckZ T (n + 1 : ℕ) q = deckZ T 1 (deckZ T n q) := by
        rw [deckZ_add T hseam]; push_cast; rw [add_comm]
      rw [heq, h1 (deckZ_mem_region T hreg n hq), ih hq]
      ext
      · rfl
      · by_cases hn : (n : ℤ) % 2 = 0
        · rw [if_pos hn, if_neg (by push_cast; omega : ((n + 1 : ℕ) : ℤ) % 2 ≠ 0)]
        · rw [if_neg hn, if_pos (by push_cast; omega : ((n + 1 : ℕ) : ℤ) % 2 = 0), hseam]
  have hneg : ∀ (n : ℕ), ∀ {q : ℝ × E}, q.2 ∈ T.region →
      T.field (deckZ T (-(n : ℤ)) q) =
        ((T.field q).1, if (-(n : ℤ)) % 2 = 0 then (T.field q).2 else T.seam (T.field q).2) := by
    intro n; induction n with
    | zero => intro q _; simp [deckZ]
    | succ n ih =>
      intro q hq
      have heq : deckZ T (-((n + 1 : ℕ) : ℤ)) q = deckZ T (-1) (deckZ T (-(n : ℤ)) q) := by
        rw [deckZ_add T hseam]; congr 1; push_cast; ring
      rw [heq, hm1 (deckZ_mem_region T hreg (-(n : ℤ)) hq), ih hq]
      ext
      · rfl
      · by_cases hn : (-(n : ℤ)) % 2 = 0
        · rw [if_pos hn, if_neg (by push_cast; omega : (-((n + 1 : ℕ) : ℤ)) % 2 ≠ 0)]
        · rw [if_neg hn, if_pos (by push_cast; omega : (-((n + 1 : ℕ) : ℤ)) % 2 = 0), hseam]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact hpos n hp
  · exact hneg n hp

private lemma deckZ_hasDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Tube E) (hseam : ∀ z, T.seam (T.seam z) = z)
    (hreg : ∀ z ∈ T.region, T.seam z ∈ T.region)
    (hcov : ∀ θ z, z ∈ T.region → T.field (θ + 1, T.seam z) = ((T.field (θ, z)).1, T.seam (T.field (θ, z)).2))
    (m : ℤ) {γ : ℝ → ℝ × E} {t : ℝ} (hγ : HasDerivAt γ (T.field (γ t)) t)
    (hmem : (γ t).2 ∈ T.region) :
    HasDerivAt (fun s => deckZ T m (γ s)) (T.field (deckZ T m (γ t))) t := by
  rw [deckZ_field T hseam hreg hcov m hmem]
  by_cases hm : m % 2 = 0
  · change HasDerivAt (fun s => ((γ s).1 + (m : ℝ), if m % 2 = 0 then (γ s).2 else T.seam (γ s).2)) _ t
    simp only [hm, ↓reduceIte]
    exact (hγ.fst.add_const (m : ℝ)).prodMk hγ.snd
  · change HasDerivAt (fun s => ((γ s).1 + (m : ℝ), if m % 2 = 0 then (γ s).2 else T.seam (γ s).2)) _ t
    simp only [hm, ↓reduceIte]
    exact (hγ.fst.add_const (m : ℝ)).prodMk (T.seam.hasFDerivAt.comp_hasDerivAt t hγ.snd)

private lemma deckZ_hasDerivWithinAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Tube E) (hseam : ∀ z, T.seam (T.seam z) = z)
    (hreg : ∀ z ∈ T.region, T.seam z ∈ T.region)
    (hcov : ∀ θ z, z ∈ T.region → T.field (θ + 1, T.seam z) = ((T.field (θ, z)).1, T.seam (T.field (θ, z)).2))
    (m : ℤ) {γ : ℝ → ℝ × E} {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ (T.field (γ t)) s t)
    (hmem : (γ t).2 ∈ T.region) :
    HasDerivWithinAt (fun u => deckZ T m (γ u)) (T.field (deckZ T m (γ t))) s t := by
  rw [deckZ_field T hseam hreg hcov m hmem]
  by_cases hm : m % 2 = 0
  · change HasDerivWithinAt (fun u => ((γ u).1 + (m : ℝ), if m % 2 = 0 then (γ u).2 else T.seam (γ u).2)) _ s t
    simp only [hm, ↓reduceIte]
    exact (hγ.fst.add_const (m : ℝ)).prodMk hγ.snd
  · change HasDerivWithinAt (fun u => ((γ u).1 + (m : ℝ), if m % 2 = 0 then (γ u).2 else T.seam (γ u).2)) _ s t
    simp only [hm, ↓reduceIte]
    exact (hγ.fst.add_const (m : ℝ)).prodMk (T.seam.hasFDerivAt.comp_hasDerivWithinAt t hγ.snd)

/-! ### 2. 1D `C^1` gluing and local ODE uniqueness -/

/-- If `f : ℝ → ℝ` is continuous at `0`, `C^1` on `(-r, 0)` and `(0, r)`, and `deriv f t → L`
as `t → 0` (`t ≠ 0`), then `f` is `C^1` at `0` with derivative `L`. -/
lemma contDiffAt_one_glue_zero_real {f : ℝ → ℝ} {r L : ℝ} (hr : 0 < r)
    (hcont : ContinuousAt f 0)
    (hcd_pos : ∀ t ∈ Ioo 0 r, ContDiffAt ℝ 1 f t)
    (hcd_neg : ∀ t ∈ Ioo (-r) 0, ContDiffAt ℝ 1 f t)
    (hlim : Tendsto (deriv f) (𝓝[≠] 0) (𝓝 L)) :
    HasDerivAt f L 0 ∧ ContDiffAt ℝ 1 f 0 := by
  have hderiv_at : HasDerivAt f L 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    have hlim' := (Metric.tendsto_nhdsWithin_nhds.mp hlim) (η / 2) (half_pos hη)
    obtain ⟨δ₁, hδ₁, hbd⟩ := hlim'
    set δ := min δ₁ r
    have hδ : 0 < δ := lt_min hδ₁ hr
    refine ⟨δ, hδ, fun t ht0 ht => ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at ht
    let g : ℝ → ℝ := fun x => f x - x * L
    have hgd : ∀ x ∈ Ioo (-δ) δ, x ≠ 0 → HasDerivAt g (deriv f x - L) x := fun x hx hx0 => by
      have hfd : DifferentiableAt ℝ f x := by
        rcases lt_or_gt_of_ne hx0 with hneg | hpos
        · exact (hcd_neg x ⟨by linarith only [hx.1, min_le_right δ₁ r], hneg⟩).differentiableAt (by norm_num)
        · exact (hcd_pos x ⟨hpos, by linarith only [hx.2, min_le_right δ₁ r]⟩).differentiableAt (by norm_num)
      exact hfd.hasDerivAt.sub (by simpa using (hasDerivAt_id' x).mul_const L)
    have hg_norm : ∀ x ∈ Ioo (-δ) δ, x ≠ 0 → ‖deriv f x - L‖ ≤ η / 2 := fun x hx hx0 => by
      have hxd : dist x 0 < δ₁ := by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact (abs_lt.mpr hx).trans_le (min_le_left δ₁ r)
      have := hbd hx0 hxd
      rw [dist_eq_norm] at this; exact this.le
    have hmvt : ‖g t - g 0‖ ≤ (η / 2) * |t| := by
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have h_sub : ∀ s ∈ Ioo t (0 : ℝ), ‖g s - g t‖ ≤ (η / 2) * (s - t) := fun s hs =>
          norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
            (f' := fun x => deriv f x - L) (C := η / 2) (a := t) (b := s)
            (fun x hx => (hgd x ⟨by linarith only [(abs_lt.mp ht).1, hx.1], by linarith only [hx.2, hs.2, hδ]⟩
              (by linarith only [hx.2, hs.2])).hasDerivWithinAt)
            (fun x hx => hg_norm x ⟨by linarith only [(abs_lt.mp ht).1, hx.1], by linarith only [hx.2, hs.2, hδ]⟩
              (by linarith only [hx.2, hs.2]))
            s ⟨hs.1.le, le_rfl⟩
        have hg0_cont : ContinuousAt g 0 := hcont.sub (continuous_id.mul continuous_const).continuousAt
        have htl : Tendsto (fun s => ‖g s - g t‖) (𝓝[<] 0) (𝓝 ‖g 0 - g t‖) :=
          ((hg0_cont.tendsto.mono_left nhdsWithin_le_nhds).sub_const (g t)).norm
        have htr : Tendsto (fun s => (η / 2) * (s - t)) (𝓝[<] 0) (𝓝 ((η / 2) * (0 - t))) :=
          ((tendsto_id.sub_const t).const_mul (η / 2)).mono_left nhdsWithin_le_nhds
        have hlim_le := le_of_tendsto_of_tendsto htl htr (Filter.eventually_of_mem (Ioo_mem_nhdsLT hneg) h_sub)
        rw [norm_sub_rev] at hlim_le; simpa [abs_of_neg hneg] using hlim_le
      · have h_sub : ∀ s ∈ Ioo (0 : ℝ) t, ‖g t - g s‖ ≤ (η / 2) * (t - s) := fun s hs =>
          norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
            (f' := fun x => deriv f x - L) (C := η / 2) (a := s) (b := t)
            (fun x hx => (hgd x ⟨by linarith only [hx.1, hs.1, hδ], by linarith only [hx.2, (abs_lt.mp ht).2]⟩
              (by linarith only [hx.1, hs.1])).hasDerivWithinAt)
            (fun x hx => hg_norm x ⟨by linarith only [hx.1, hs.1, hδ], by linarith only [hx.2, (abs_lt.mp ht).2]⟩
              (by linarith only [hx.1, hs.1]))
            t ⟨hs.2.le, le_rfl⟩
        have hg0_cont : ContinuousAt g 0 := hcont.sub (continuous_id.mul continuous_const).continuousAt
        have htl : Tendsto (fun s => ‖g t - g s‖) (𝓝[>] 0) (𝓝 ‖g t - g 0‖) :=
          (tendsto_const_nhds.sub (hg0_cont.tendsto.mono_left nhdsWithin_le_nhds)).norm
        have htr : Tendsto (fun s => (η / 2) * (t - s)) (𝓝[>] 0) (𝓝 ((η / 2) * (t - 0))) :=
          ((tendsto_const_nhds.sub tendsto_id).const_mul (η / 2)).mono_left nhdsWithin_le_nhds
        have hlim_le := le_of_tendsto_of_tendsto htl htr (Filter.eventually_of_mem (Ioo_mem_nhdsGT hpos) h_sub)
        simpa [abs_of_pos hpos] using hlim_le
    have hsc : t⁻¹ • (f (0 + t) - f 0) - L = t⁻¹ * (g t - g 0) := by
      rw [zero_add, smul_eq_mul]; dsimp only [g]
      rw [mul_sub, mul_sub, mul_sub, zero_mul, sub_zero, inv_mul_cancel_left₀ ht0]; ring
    rw [dist_eq_norm, hsc, Real.norm_eq_abs, abs_mul, abs_inv]
    rw [Real.norm_eq_abs] at hmvt
    calc |t|⁻¹ * |g t - g 0|
        ≤ |t|⁻¹ * ((η / 2) * |t|) := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg t))
      _ = η / 2 := by field_simp [abs_ne_zero.mpr ht0]
      _ < η := by linarith only [hη]
  have hderiv_cont : ContinuousAt (deriv f) 0 := by
    rw [continuousAt_iff_continuous_left'_right']
    have h : Tendsto (deriv f) (𝓝[≠] 0) (𝓝 (deriv f 0)) := by rwa [hderiv_at.deriv]
    exact ⟨h.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_lt hx),
           h.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)⟩
  have h1 : ContDiffAt ℝ 1 f 0 := contDiffAt_one_iff.mpr
    ⟨fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (deriv f t),
     Ioo (-r) r, isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr, hr⟩,
     fun t ht => by
       have hd_t : ContinuousAt (deriv f) t := by
         rcases lt_trichotomy t 0 with hneg | rfl | hpos
         · have hcd := ((hcd_neg t ⟨ht.1, hneg⟩).fderiv_right (m := 0) (by norm_num)).continuousAt
           exact ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.continuousAt.comp hcd).congr
             (Eventually.of_forall fun _ => by simp)
         · exact hderiv_cont
         · have hcd := ((hcd_pos t ⟨hpos, ht.2⟩).fderiv_right (m := 0) (by norm_num)).continuousAt
           exact ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.continuousAt.comp hcd).congr
             (Eventually.of_forall fun _ => by simp)
       have hsmul : ContinuousAt (fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (deriv f x)) t :=
         (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp hd_t
       exact hsmul.continuousWithinAt,
     fun t ht => by
       have hdt : DifferentiableAt ℝ f t := by
         rcases lt_trichotomy t 0 with hneg | rfl | hpos
         · exact (hcd_neg t ⟨ht.1, hneg⟩).differentiableAt (by norm_num)
         · exact hderiv_at.differentiableAt
         · exact (hcd_pos t ⟨hpos, ht.2⟩).differentiableAt (by norm_num)
       exact hdt.hasDerivAt.hasFDerivAt⟩
  exact ⟨hderiv_at, h1⟩

/-- Uniqueness of solutions to an autonomous `C^∞` ODE on a compact interval `[a, b]`. -/
lemma ode_unique_on_Icc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {V : F → F} {U : Set F} (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V U)
    {a b : ℝ} (hab : a ≤ b) {γ₁ γ₂ : ℝ → F}
    (h1_mem : ∀ t ∈ Icc a b, γ₁ t ∈ U) (h2_mem : ∀ t ∈ Icc a b, γ₂ t ∈ U)
    (h1_d : ∀ t ∈ Icc a b, HasDerivWithinAt γ₁ (V (γ₁ t)) (Icc a b) t)
    (h2_d : ∀ t ∈ Icc a b, HasDerivWithinAt γ₂ (V (γ₂ t)) (Icc a b) t)
    (heq0 : γ₁ a = γ₂ a) :
    ∀ t ∈ Icc a b, γ₁ t = γ₂ t := by
  let S : Set ℝ := {t ∈ Icc a b | ∀ u ∈ Icc a t, γ₁ u = γ₂ u}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, fun u hu => by
    have : u = a := le_antisymm hu.2 hu.1; subst this; exact heq0⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ ht => ht.1.2⟩
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ Icc a b :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, hab⟩, fun u hu => by have : u = a := le_antisymm hu.2 hu.1; subst this; exact heq0⟩,
     csSup_le hS_ne fun _ ht => ht.1.2⟩
  have h1_cont : ContinuousOn γ₁ (Icc a b) := fun t ht => (h1_d t ht).continuousWithinAt
  have h2_cont : ContinuousOn γ₂ (Icc a b) := fun t ht => (h2_d t ht).continuousWithinAt
  have h_eq_lt : ∀ u ∈ Ico a t₀, γ₁ u = γ₂ u := fun u hu => by
    obtain ⟨t, htS, hut⟩ := exists_lt_of_lt_csSup hS_ne hu.2
    exact htS.2 u ⟨hu.1, hut.le⟩
  have h_eq_t0 : γ₁ t₀ = γ₂ t₀ := by
    by_cases hta : t₀ = a
    · rw [hta]; exact heq0
    · have hlt : a < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm hta)
      have hnhd : 𝓝[<] t₀ ≤ 𝓝[Icc a b] t₀ :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hlt) fun x hx => ⟨hx.1.le, hx.2.le.trans ht₀_mem.2⟩))
      have hl1 : Tendsto γ₁ (𝓝[<] t₀) (𝓝 (γ₁ t₀)) := (h1_cont t₀ ht₀_mem).tendsto.mono_left hnhd
      have hl2 : Tendsto γ₂ (𝓝[<] t₀) (𝓝 (γ₂ t₀)) := (h2_cont t₀ ht₀_mem).tendsto.mono_left hnhd
      have hev : γ₁ =ᶠ[𝓝[<] t₀] γ₂ :=
        Filter.eventually_of_mem (Ioo_mem_nhdsLT hlt) fun u hu => h_eq_lt u ⟨hu.1.le, hu.2⟩
      exact tendsto_nhds_unique (hl1.congr' hev) hl2
  have h_eq_le : ∀ u ∈ Icc a t₀, γ₁ u = γ₂ u := fun u hu => by
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · exact h_eq_t0
    · exact h_eq_lt u ⟨hu.1, hlt⟩
  have ht0_eq_b : t₀ = b := by
    by_contra hne
    have hlt_b : t₀ < b := lt_of_le_of_ne ht₀_mem.2 hne
    have ⟨K', s, hs, hlip'⟩ := ((hV.contDiffAt (hU.mem_nhds (h1_mem t₀ ht₀_mem))).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    obtain ⟨ρ, hρ, hball_s⟩ := Metric.mem_nhds_iff.mp hs
    have h1_c : ContinuousWithinAt γ₁ (Icc t₀ b) t₀ := (h1_cont t₀ ht₀_mem).mono (Icc_subset_Icc_left ht₀_mem.1)
    have h2_c : ContinuousWithinAt γ₂ (Icc t₀ b) t₀ := (h2_cont t₀ ht₀_mem).mono (Icc_subset_Icc_left ht₀_mem.1)
    have h1_ev := h1_c.eventually (Metric.ball_mem_nhds (γ₁ t₀) hρ)
    have h2_ev := h2_c.eventually (by rw [← h_eq_t0]; exact Metric.ball_mem_nhds (γ₁ t₀) hρ)
    obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1_ev
      exact h1_ev
    obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2_ev
      exact h2_ev
    set η := min (b - t₀) (min (δ₁ / 2) (δ₂ / 2))
    have hη : 0 < η := lt_min (sub_pos.mpr hlt_b) (lt_min (half_pos hδ₁) (half_pos hδ₂))
    have ht_hi : t₀ + η ≤ b := by linarith only [min_le_left (b - t₀) (min (δ₁ / 2) (δ₂ / 2))]
    have h_in_ball1 : ∀ u ∈ Icc t₀ (t₀ + η), γ₁ u ∈ ball (γ₁ t₀) ρ := fun u hu =>
      hδ₁_bd (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith only [hu.2, (min_le_right (b - t₀) (min (δ₁ / 2) (δ₂ / 2))).trans (min_le_left (δ₁ / 2) (δ₂ / 2)), hδ₁])
        ⟨hu.1, hu.2.trans ht_hi⟩
    have h_in_ball2 : ∀ u ∈ Icc t₀ (t₀ + η), γ₂ u ∈ ball (γ₁ t₀) ρ := fun u hu =>
      hδ₂_bd (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith only [hu.2, (min_le_right (b - t₀) (min (δ₁ / 2) (δ₂ / 2))).trans (min_le_right (δ₁ / 2) (δ₂ / 2)), hδ₂])
        ⟨hu.1, hu.2.trans ht_hi⟩
    have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun _ y => V y)
      (s := fun _ => ball (γ₁ t₀) ρ) (K := K')
      (fun _ _ => hlip'.mono hball_s)
      (h1_cont.mono (Icc_subset_Icc ht₀_mem.1 ht_hi))
      (fun u hu => (h1_d u ⟨ht₀_mem.1.trans hu.1, hu.2.le.trans ht_hi⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀_mem.1.trans hu.1, lt_of_lt_of_le hu.2 ht_hi⟩))
      (fun u hu => h_in_ball1 u ⟨hu.1, hu.2.le⟩)
      (h2_cont.mono (Icc_subset_Icc ht₀_mem.1 ht_hi))
      (fun u hu => (h2_d u ⟨ht₀_mem.1.trans hu.1, hu.2.le.trans ht_hi⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀_mem.1.trans hu.1, lt_of_lt_of_le hu.2 ht_hi⟩))
      (fun u hu => h_in_ball2 u ⟨hu.1, hu.2.le⟩)
      h_eq_t0
    have hmem_S : t₀ + η ∈ S := ⟨⟨by linarith only [ht₀_mem.1, hη], ht_hi⟩, fun u hu => by
      by_cases hle : u ≤ t₀
      · exact h_eq_le u ⟨hu.1, hle⟩
      · exact huniq ⟨le_of_not_ge hle, hu.2⟩⟩
    exact absurd (le_csSup hS_bdd hmem_S) (by linarith only [hη])
  exact fun t ht => h_eq_le t (ht0_eq_b ▸ ht)

/-- Backward uniqueness of solutions to an autonomous `C^∞` ODE on `[a, b]`. -/
lemma ode_unique_on_Icc_right {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {V : F → F} {U : Set F} (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V U)
    {a b : ℝ} (hab : a ≤ b) {γ₁ γ₂ : ℝ → F}
    (h1_mem : ∀ t ∈ Icc a b, γ₁ t ∈ U) (h2_mem : ∀ t ∈ Icc a b, γ₂ t ∈ U)
    (h1_d : ∀ t ∈ Icc a b, HasDerivWithinAt γ₁ (V (γ₁ t)) (Icc a b) t)
    (h2_d : ∀ t ∈ Icc a b, HasDerivWithinAt γ₂ (V (γ₂ t)) (Icc a b) t)
    (heqb : γ₁ b = γ₂ b) :
    ∀ t ∈ Icc a b, γ₁ t = γ₂ t := by
  have hrev_mem : ∀ t ∈ Icc (0 : ℝ) (b - a), b - t ∈ Icc a b := fun t ht =>
    ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hrev_d : ∀ {γ : ℝ → F},
      (∀ t ∈ Icc a b, HasDerivWithinAt γ (V (γ t)) (Icc a b) t) →
      ∀ t ∈ Icc (0 : ℝ) (b - a),
        HasDerivWithinAt (fun u => γ (b - u)) (-V (γ (b - t))) (Icc 0 (b - a)) t := fun {γ} hd t ht => by
    have h1 := hd (b - t) (hrev_mem t ht)
    have hlin : HasDerivWithinAt (fun u : ℝ => b - u) (-1) (Icc 0 (b - a)) t :=
      ((hasDerivAt_const t b).sub (hasDerivAt_id' t)).hasDerivWithinAt.congr_deriv (by ring)
    have hmaps : MapsTo (fun u : ℝ => b - u) (Icc 0 (b - a)) (Icc a b) := fun u hu => hrev_mem u hu
    simpa only [Function.comp_def, neg_one_smul] using h1.scomp t hlin hmaps
  have h := ode_unique_on_Icc (V := fun y => -V y) hU hV.neg (sub_nonneg.mpr hab)
    (fun t ht => h1_mem _ (hrev_mem t ht)) (fun t ht => h2_mem _ (hrev_mem t ht))
    (hrev_d h1_d) (hrev_d h2_d) (by simpa using heqb)
  intro t ht
  have := h (b - t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  simpa using this

/-! ### 3. Uniform flight-time lower bound -/

/-- From `flowData d μ₀`, there is a uniform positive lower bound `τ_min > 0` on all flight
times starting near `d.surface μ₀ 0` for `(μ, ε)` close to `(μ₀, 0)` with `ε ≥ 0`. -/
lemma exists_flight_time_lb {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Data Λ E) (μ₀ : Λ) (hflow : flowData d μ₀) :
    ∃ (δ_f ε_f r_f τ_min : ℝ),
      0 < δ_f ∧ 0 < ε_f ∧ 0 < r_f ∧ 0 < τ_min ∧
      ∀ μ ∈ ball μ₀ δ_f, ∀ ε ∈ Ico 0 ε_f, ∀ x ∈ ball (d.surface μ₀ 0) (r_f / 2),
        ∀ t γ, flight (d.tube μ ε) x t γ → τ_min ≤ t := by
  let S_dom : Set (Λ × ℝ × ℝ × E) := {p | 0 ≤ p.2.1}
  let F_fld : Λ × ℝ × ℝ × E → ℝ × E := fun p => (d.tube p.1 p.2.1).field p.2.2
  have h0_mem : (μ₀, (0 : ℝ), d.surface μ₀ 0) ∈ {w : Λ × ℝ × E | w.2.2 ∈ (d.tube w.1 w.2.1).region} :=
    hflow.2.2.2.1.self_of_nhdsWithin (by simp : (μ₀, (0 : ℝ), d.surface μ₀ 0) ∈ {w : Λ × ℝ × E | 0 ≤ w.2.1}) |>.1
  have hpt : ∀ θ : Icc (0 : ℝ) 1,
      ∃ (δ θr εr rr M : ℝ), 0 < δ ∧ 0 < θr ∧ 0 < εr ∧ 0 < rr ∧ 0 < M ∧
        ∀ μ ∈ ball μ₀ δ, ∀ ε ∈ Ico 0 εr, ∀ θ' ∈ ball θ.1 θr, ∀ z ∈ ball (d.surface μ₀ 0) rr,
          ‖(d.tube μ ε).field (θ', z)‖ ≤ M := fun θ => by
    have hcw := (hflow.2.2.2.2 (μ₀, 0, d.surface μ₀ 0) h0_mem le_rfl θ.1).2.2.2
    have hcont := hcw.continuousWithinAt
    have hlt := hcont.eventually (Metric.ball_mem_nhds (F_fld (μ₀, 0, θ.1, d.surface μ₀ 0)) zero_lt_one)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
    obtain ⟨ρ, hρ, hρ_bd⟩ := hlt
    refine ⟨ρ, ρ, ρ, ρ, ‖F_fld (μ₀, 0, θ.1, d.surface μ₀ 0)‖ + 1, hρ, hρ, hρ, hρ, by positivity, ?_⟩
    intro μ hμ ε hε θ' hθ' z hz
    have hd : dist (μ, ε, θ', z) (μ₀, (0 : ℝ), θ.1, d.surface μ₀ 0) < ρ := by
      simp only [Prod.dist_eq, max_lt_iff]
      exact ⟨hμ, by simpa [Real.dist_eq, abs_of_nonneg hε.1] using hε.2, hθ', hz⟩
    have hb := hρ_bd hd hε.1
    rw [dist_eq_norm] at hb
    calc ‖(d.tube μ ε).field (θ', z)‖
        = ‖F_fld (μ, ε, θ', z)‖ := rfl
      _ ≤ ‖F_fld (μ, ε, θ', z) - F_fld (μ₀, 0, θ.1, d.surface μ₀ 0)‖ + ‖F_fld (μ₀, 0, θ.1, d.surface μ₀ 0)‖ := by
          rw [add_comm]; exact norm_le_insert' _ _
      _ ≤ ‖F_fld (μ₀, 0, θ.1, d.surface μ₀ 0)‖ + 1 := by linarith only [hb]
  choose δ_θ θr_θ εr_θ rr_θ M_θ hδ_θ hθr_θ hεr_θ hrr_θ hM_θ hbd_θ using hpt
  obtain ⟨t_set, _, ht_fin, hs_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (c := fun θ : Icc (0 : ℝ) 1 => ball θ.1 (θr_θ θ))
    (fun _ _ => isOpen_ball)
    (fun θ hθ => mem_iUnion₂.mpr ⟨⟨θ, hθ⟩, mem_univ _, mem_ball_self (hθr_θ ⟨θ, hθ⟩)⟩)
  let t_fin := ht_fin.toFinset
  have ht_ne : t_fin.Nonempty := by
    have := hs_cov (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    rcases mem_iUnion₂.mp this with ⟨θ, hθ, _⟩
    exact ⟨θ, ht_fin.mem_toFinset.mpr hθ⟩
  let δF := t_fin.inf' ht_ne δ_θ
  let εF := t_fin.inf' ht_ne εr_θ
  let rF := t_fin.inf' ht_ne rr_θ
  let MF := t_fin.sup' ht_ne M_θ
  have hδF : 0 < δF := (Finset.lt_inf'_iff ht_ne).mpr fun θ _ => hδ_θ θ
  have hεF : 0 < εF := (Finset.lt_inf'_iff ht_ne).mpr fun θ _ => hεr_θ θ
  have hrF : 0 < rF := (Finset.lt_inf'_iff ht_ne).mpr fun θ _ => hrr_θ θ
  have hMF : 0 < MF := by
    obtain ⟨θ, hθ⟩ := ht_ne
    exact (hM_θ θ).trans_le (Finset.le_sup' (f := M_θ) hθ)
  have hbd_all : ∀ μ ∈ ball μ₀ δF, ∀ ε ∈ Ico 0 εF, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (d.surface μ₀ 0) rF,
      ‖(d.tube μ ε).field (θ, z)‖ ≤ MF := fun μ hμ ε hε θ hθ z hz => by
    obtain ⟨θ₀, hθ₀, hθ_in⟩ := mem_iUnion₂.mp (hs_cov hθ)
    have hmem : θ₀ ∈ t_fin := ht_fin.mem_toFinset.mpr hθ₀
    have h1 := hbd_θ θ₀ μ
      (ball_subset_ball (Finset.inf'_le _ hmem) hμ)
      ε ⟨hε.1, hε.2.trans_le (Finset.inf'_le _ hmem)⟩
      θ hθ_in z (ball_subset_ball (Finset.inf'_le _ hmem) hz)
    exact h1.trans (Finset.le_sup' (f := M_θ) hmem)
  set τ_min := min (1 / MF) (rF / (2 * MF))
  have hτ_min : 0 < τ_min := lt_min (by positivity) (by positivity)
  refine ⟨δF, εF, rF, τ_min, hδF, hεF, hrF, hτ_min, ?_⟩
  intro μ hμ ε hε x hx time γ hfl
  have hγ_θ_in : ∀ s ∈ Icc 0 time, (γ s).1 ∈ Icc (0 : ℝ) 1 := fun s hs => by
    have hθ_d : ∀ u ∈ Icc 0 time, HasDerivAt (fun v => (γ v).1) ((d.tube μ ε).field (γ u)).1 u :=
      fun u hu => (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt u (hfl.2.2.2 u hu).2.2
    have hmono : StrictMonoOn (fun u => (γ u).1) (Icc 0 time) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 time)
        (fun u hu => (hθ_d u hu).continuousAt.continuousWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          rw [(hθ_d u ⟨hu.1.le, hu.2.le⟩).deriv]
          exact (hfl.2.2.2 u ⟨hu.1.le, hu.2.le⟩).2.1)
    have h0 : (γ 0).1 = 0 := congrArg Prod.fst hfl.2.1
    have h1 : (γ time).1 = 1 := congrArg Prod.fst hfl.2.2.1
    exact ⟨h0 ▸ hmono.monotoneOn ⟨le_rfl, hfl.1.le⟩ hs hs.1,
           h1 ▸ hmono.monotoneOn hs ⟨hfl.1.le, le_rfl⟩ hs.2⟩
  by_cases hall : ∀ s ∈ Icc 0 time, dist (γ s).2 x ≤ rF / 2
  · have hθ_d : ∀ u ∈ Icc 0 time, HasDerivAt (fun v => (γ v).1) ((d.tube μ ε).field (γ u)).1 u :=
      fun u hu => (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt u (hfl.2.2.2 u hu).2.2
    have hbound : ∀ s ∈ Ico 0 time, ‖deriv (fun u => (γ u).1) s‖ ≤ MF := fun s hs => by
      have hs_Icc : s ∈ Icc 0 time := ⟨hs.1, hs.2.le⟩
      rw [(hθ_d s hs_Icc).deriv]
      have hz_in : (γ s).2 ∈ ball (d.surface μ₀ 0) rF := by
        rw [mem_ball]
        calc dist (γ s).2 (d.surface μ₀ 0)
            ≤ dist (γ s).2 x + dist x (d.surface μ₀ 0) := dist_triangle _ _ _
          _ < rF / 2 + rF / 2 := add_lt_add_of_le_of_lt (hall s hs_Icc) hx
          _ = rF := by ring
      calc ‖((d.tube μ ε).field (γ s)).1‖
          ≤ ‖(d.tube μ ε).field (γ s)‖ := norm_fst_le _
        _ ≤ MF := hbd_all μ hμ ε hε (γ s).1 (hγ_θ_in s hs_Icc) (γ s).2 hz_in
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u => (γ u).1)
      (f' := fun u => deriv (fun v => (γ v).1) u) (C := MF) (a := 0) (b := time)
      (fun s hs => by
        have hd := hθ_d s ⟨hs.1, hs.2⟩
        rw [← hd.deriv] at hd; exact hd.hasDerivWithinAt)
      hbound time ⟨hfl.1.le, le_rfl⟩
    have h0 : (γ 0).1 = 0 := congrArg Prod.fst hfl.2.1
    have h1 : (γ time).1 = 1 := congrArg Prod.fst hfl.2.2.1
    rw [h0, h1, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_pos one_pos] at hmvt
    have hle : 1 / MF ≤ time := (div_le_iff₀ hMF).mpr (by linarith only [hmvt])
    exact (min_le_left _ _).trans hle
  · push Not at hall
    let B : Set ℝ := {s ∈ Icc 0 time | rF / 2 ≤ dist (γ s).2 x}
    have hB_ne : B.Nonempty := by
      obtain ⟨s, hs, hdist⟩ := hall; exact ⟨s, hs, hdist.le⟩
    have hγ2_d : ∀ s ∈ Icc 0 time, HasDerivAt (fun u => (γ u).2) ((d.tube μ ε).field (γ s)).2 s :=
      fun s hs => (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s (hfl.2.2.2 s hs).2.2
    have hB_closed : IsClosed B := by
      have hcont_d : ContinuousOn (fun s => dist (γ s).2 x) (Icc 0 time) :=
        continuous_dist.comp_continuousOn
          (ContinuousOn.prodMk (fun s hs => (hγ2_d s hs).continuousAt.continuousWithinAt) continuousOn_const)
      exact hcont_d.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set t₁ := sInf B
    have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem hB_ne ⟨0, fun _ hs => hs.1.1⟩
    have ht₁_pos : 0 < t₁ := by
      refine lt_of_le_of_ne ht₁_mem.1.1 ?_
      intro h0; have := ht₁_mem.2; rw [← h0, show (γ 0).2 = x from congrArg Prod.snd hfl.2.1, dist_self] at this
      linarith only [this, hrF]
    have hbound : ∀ s ∈ Ico 0 t₁, ‖((d.tube μ ε).field (γ s)).2‖ ≤ MF := fun s hs => by
      have hs_Icc : s ∈ Icc 0 time := ⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩
      have hd_lt : dist (γ s).2 x < rF / 2 := by
        by_contra hge; push Not at hge
        have : t₁ ≤ s := csInf_le (⟨0, fun _ hu => hu.1.1⟩ : BddBelow B) ⟨hs_Icc, hge⟩
        linarith only [this, hs.2]
      have hz_in : (γ s).2 ∈ ball (d.surface μ₀ 0) rF := by
        rw [mem_ball]
        calc dist (γ s).2 (d.surface μ₀ 0)
            ≤ dist (γ s).2 x + dist x (d.surface μ₀ 0) := dist_triangle _ _ _
          _ < rF / 2 + rF / 2 := add_lt_add hd_lt hx
          _ = rF := by ring
      calc ‖((d.tube μ ε).field (γ s)).2‖
          ≤ ‖(d.tube μ ε).field (γ s)‖ := norm_snd_le _
        _ ≤ MF := hbd_all μ hμ ε hε (γ s).1 (hγ_θ_in s hs_Icc) (γ s).2 hz_in
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u => (γ u).2)
      (f' := fun u => ((d.tube μ ε).field (γ u)).2) (C := MF) (a := 0) (b := t₁)
      (fun s hs => (hγ2_d s ⟨hs.1, hs.2.trans ht₁_mem.1.2⟩).hasDerivWithinAt)
      hbound t₁ ⟨ht₁_pos.le, le_rfl⟩
    rw [show (γ 0).2 = x from congrArg Prod.snd hfl.2.1, sub_zero, ← dist_eq_norm] at hmvt
    have hle : rF / (2 * MF) ≤ t₁ := by
      have : rF / 2 ≤ MF * t₁ := ht₁_mem.2.trans hmvt
      rw [div_le_iff₀ (by positivity : 0 < 2 * MF)]; linarith only [this]
    exact (min_le_right _ _).trans (hle.trans ht₁_mem.1.2)

/-! ### 4. Local `C^1` suspension of `γ_ext` -/

private def χBlend (s : ℝ) : ℝ := 3 * s ^ 2 - 2 * s ^ 3

private lemma χBlend_props :
    χBlend 0 = 0 ∧ χBlend 1 = 1 ∧ deriv χBlend 0 = 0 ∧ deriv χBlend 1 = 0 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, χBlend s ∈ Icc (0 : ℝ) 1) ∧ ContDiff ℝ ∞ χBlend := by
  have hd : ∀ s, HasDerivAt χBlend (6 * s - 6 * s ^ 2) s := fun s => by
    have h1 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (6 * s) s :=
      ((hasDerivAt_pow 2 s).const_mul 3).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (6 * s ^ 2) s :=
      ((hasDerivAt_pow 3 s).const_mul 2).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  refine ⟨by norm_num [χBlend], by norm_num [χBlend], by rw [(hd 0).deriv]; norm_num,
    by rw [(hd 1).deriv]; norm_num, fun s hs => ?_, by unfold χBlend; fun_prop⟩
  exact ⟨by dsimp [χBlend]; nlinarith only [hs.1, hs.2, sq_nonneg s],
         by dsimp [χBlend]; nlinarith only [hs.1, hs.2, sq_nonneg (1 - s)]⟩

private structure SuspCtx {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (R₀ : ℝ) (S : OutwardSheetData A I G R₀)
    (O : OutwardCurveData A I G R₀ S) (μ : Λ) (ε : ℝ) where
  hμ : μ ∈ ball μ₀ O.δ_cur
  hflow : flowData d μ
  hε : ε ∈ Ioo 0 O.ε_cur
  τ_min : ℝ
  hτ_min : 0 < τ_min
  hτ_lb : ∀ q ∈ (A.a μ).s.box, ∀ t γ, flight (d.tube μ ε) ((A.a μ).s.embed ε q) t γ → τ_min ≤ t

private def SuspCtx.T {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (_K : SuspCtx A I G R₀ S O μ ε) : Tube E := d.tube μ ε

private lemma SuspCtx.hseam {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) (z : E) : K.T.seam (K.T.seam z) = z := by
  dsimp only [SuspCtx.T]; rw [K.hflow.2.2.1 ε]; exact K.hflow.2.1 z

private lemma SuspCtx.hreg_open {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) : IsOpen K.T.region :=
  K.hflow.1.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))

private lemma SuspCtx.hU_open {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) : IsOpen ((univ : Set ℝ) ×ˢ K.T.region) :=
  isOpen_univ.prod K.hreg_open

private lemma SuspCtx.hseam_reg {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) (z : E) (hz : z ∈ K.T.region) : K.T.seam z ∈ K.T.region :=
  (K.hflow.2.2.2.2 (μ, ε, z) hz K.hε.1.le 0).1

private lemma SuspCtx.hcov {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) (θ : ℝ) (z : E) (hz : z ∈ K.T.region) :
    K.T.field (θ + 1, K.T.seam z) = ((K.T.field (θ, z)).1, K.T.seam (K.T.field (θ, z)).2) :=
  (K.hflow.2.2.2.2 (μ, ε, z) hz K.hε.1.le θ).2.1

private lemma SuspCtx.hfield_pos {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) (p : ℝ × E) (hp : p.2 ∈ K.T.region) :
    0 < (K.T.field p).1 :=
  (K.hflow.2.2.2.2 (μ, ε, p.2) hp K.hε.1.le p.1).2.2.1

private lemma SuspCtx.hfield_cd {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) : ContDiffOn ℝ ∞ K.T.field ((univ : Set ℝ) ×ˢ K.T.region) := by
  intro p hp
  have hcw := (K.hflow.2.2.2.2 (μ, ε, p.2) hp.2 K.hε.1.le p.1).2.2.2
  have hmem_nhds : {q : Λ × ℝ × ℝ × E | 0 ≤ q.2.1} ∈ 𝓝 (μ, ε, p.1, p.2) :=
    Filter.mem_of_superset
      ((isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨trivial, K.hε.1, trivial⟩)
      fun _ hq => hq.2.1.le
  have hc_at : ContDiffAt ℝ ∞ (fun q : Λ × ℝ × ℝ × E => (d.tube q.1 q.2.1).field q.2.2) (μ, ε, p.1, p.2) :=
    hcw.contDiffAt hmem_nhds
  exact (hc_at.comp p (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).contDiffWithinAt

private lemma SuspCtx.hexact {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) : exactSlice K.T (A.a μ).s ε :=
  (A.exp_spec μ (ball_subset_ball ((O.hδ_le.trans S.hδ_a)) K.hμ) ε
    ⟨K.hε.1.le, (K.hε.2.trans_le O.hε_le).trans_le S.hε_le_a⟩).1

private lemma SuspCtx.hM_ge {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) : 6 ≤ O.m_out μ ε := by
  have h1 := O.hN_in_pos μ K.hμ ε K.hε
  have h2 := (O.hband_gap μ K.hμ ε K.hε).1
  have h3 := (O.hband_gap μ K.hμ ε K.hε).2
  have hgap : 1 ≤ (O.m_out μ ε : ℝ) - (O.n_in μ ε : ℝ) - 3 := by
    by_contra hlt; push Not at hlt
    have : O.m_out μ ε ≤ O.n_in μ ε + 3 := by
      have hcast : (O.m_out μ ε : ℝ) < (O.n_in μ ε : ℝ) + 4 := by linarith only [hlt]
      have : O.m_out μ ε < O.n_in μ ε + 4 := by exact_mod_cast hcast
      omega
    have : (O.m_out μ ε : ℝ) - (O.n_in μ ε : ℝ) - 3 ≤ 0 := by
      have : (O.m_out μ ε : ℝ) ≤ (O.n_in μ ε : ℝ) + 3 := by exact_mod_cast this
      linarith only [this]
    have hneg : ((O.m_out μ ε : ℝ) - (O.n_in μ ε : ℝ) - 3) * ε ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg this K.hε.1.le
    linarith only [h3, O.hc_cnt, hneg]
  have : O.n_in μ ε + 4 ≤ O.m_out μ ε := by
    have : (O.n_in μ ε : ℝ) + 4 ≤ (O.m_out μ ε : ℝ) := by linarith only [hgap]
    exact_mod_cast this
  omega

private def SuspCtx.dom_v {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (_K : SuspCtx A I G R₀ S O μ ε) : Set ℝ :=
  Icc (-(O.m_out μ ε : ℝ) - 1) (O.m_out μ ε : ℝ)

private lemma SuspCtx.dom_v_box {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) {v : ℝ} (hv : v ∈ K.dom_v) :
    O.γ_ext μ ε v ∈ (A.a μ).s.box :=
  O.hγ_box μ K.hμ ε K.hε v ⟨hv.1, by linarith only [hv.2]⟩

private def SuspCtx.τ {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) (v : ℝ) : ℝ :=
  if hv : v ∈ K.dom_v then
    Classical.choose (K.hexact.2.2.2.2.2 (O.γ_ext μ ε v) (K.dom_v_box hv)).2.2.2
  else 0

private def SuspCtx.γF {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) (v : ℝ) : ℝ → ℝ × E :=
  if hv : v ∈ K.dom_v then
    Classical.choose (Classical.choose_spec (K.hexact.2.2.2.2.2 (O.γ_ext μ ε v) (K.dom_v_box hv)).2.2.2)
  else fun _ => (0, 0)

private lemma SuspCtx.flight_end {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) {v : ℝ} (hv : v ∈ K.dom_v) :
    flight K.T ((A.a μ).s.embed ε (O.γ_ext μ ε v)) (K.τ v) (K.γF v) ∧
    K.τ_min ≤ K.τ v ∧
    K.γF v (K.τ v) = deckZ K.T 1 (0, (A.a μ).s.embed ε (O.γ_ext μ ε (v + 1))) := by
  have hfl : flight K.T ((A.a μ).s.embed ε (O.γ_ext μ ε v)) (K.τ v) (K.γF v) := by
    dsimp only [SuspCtx.τ, SuspCtx.γF]; simp only [hv, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (K.hexact.2.2.2.2.2 (O.γ_ext μ ε v) (K.dom_v_box hv)).2.2.2)
  have hlb : K.τ_min ≤ K.τ v := K.hτ_lb _ (K.dom_v_box hv) _ _ hfl
  have hnext : K.γF v (K.τ v) = deckZ K.T 1 (0, (A.a μ).s.embed ε (O.γ_ext μ ε (v + 1))) := by
    rw [hfl.2.2.1, (K.hexact.2.2.2.2.2 _ (K.dom_v_box hv)).2.2.1, O.hγ_step μ K.hμ ε K.hε v hv]
    simp [deckZ]
  exact ⟨hfl, hlb, hnext⟩

private lemma SuspCtx.flight_strictMono {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) {v : ℝ} (hv : v ∈ K.dom_v) :
    StrictMonoOn (fun s => (K.γF v s).1) (Icc 0 (K.τ v)) := by
  have hfl := (K.flight_end hv).1
  have hθ_d : ∀ s ∈ Icc 0 (K.τ v), HasDerivAt (fun u => (K.γF v u).1) (K.T.field (K.γF v s)).1 s :=
    fun s hs => (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s (hfl.2.2.2 s hs).2.2
  exact strictMonoOn_of_deriv_pos (convex_Icc 0 (K.τ v))
    (fun s hs => (hθ_d s hs).continuousAt.continuousWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs
      rw [(hθ_d s ⟨hs.1.le, hs.2.le⟩).deriv]
      exact (hfl.2.2.2 s ⟨hs.1.le, hs.2.le⟩).2.1)

/-- Cumulative hitting time of `O_orb a` at integer turn `j`. -/
private def SuspCtx.Thit {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) (a : ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ j then ∑ i ∈ Finset.range j.toNat, K.τ (a + (i : ℝ))
  else -∑ i ∈ Finset.range (-j).toNat, K.τ (a - 1 - (i : ℝ))

private lemma SuspCtx.Thit_zero {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) (a : ℝ) : K.Thit a 0 = 0 := by
  simp [SuspCtx.Thit]

private lemma SuspCtx.Thit_succ {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) (a : ℝ) (j : ℤ) :
    K.Thit a (j + 1) = K.Thit a j + K.τ (a + (j : ℝ)) := by
  by_cases hj : 0 ≤ j
  · dsimp only [SuspCtx.Thit]
    rw [ite_eq_left (by omega : 0 ≤ j + 1), ite_eq_left hj,
        show (j + 1).toNat = j.toNat + 1 by omega, Finset.sum_range_succ]
    have hjn : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj
    rw [hjn]
  · push Not at hj
    dsimp only [SuspCtx.Thit]
    by_cases h1 : j = -1
    · subst h1; simp [show ((-1 : ℤ) + 1) = 0 by ring, sub_eq_add_neg]
    · rw [ite_eq_right (by omega : ¬(0 ≤ j + 1)), ite_eq_right (by omega : ¬(0 ≤ j)),
          show (-j).toNat = (-(j + 1)).toNat + 1 by omega, Finset.sum_range_succ]
      have heq : a - 1 - ((-(j + 1)).toNat : ℝ) = a + (j : ℝ) := by
        have hcast : ((-(j + 1)).toNat : ℤ) = -(j + 1) := Int.toNat_of_nonneg (by omega)
        have : ((-(j + 1)).toNat : ℝ) = -(j : ℝ) - 1 := by
          have := congrArg (Int.cast (R := ℝ)) hcast; push_cast at this; linarith only [this]
        linarith only [this]
      rw [heq]; ring

private lemma SuspCtx.Thit_shift {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) (a : ℝ) (j : ℤ) :
    K.Thit (a + 1) j = K.Thit a (j + 1) - K.τ a := by
  induction j using Int.induction_on with
  | zero =>
    rw [K.Thit_zero (a + 1), show (0 : ℤ) + 1 = 0 + 1 from rfl, K.Thit_succ a 0, K.Thit_zero a]; simp
  | succ n ih =>
    rw [K.Thit_succ (a + 1) n, ih, K.Thit_succ a (n + 1)]
    have heq : a + 1 + ((n : ℤ) : ℝ) = a + (((n : ℤ) + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [heq]; ring
  | pred n ih =>
    have h1 := K.Thit_succ (a + 1) (-(n : ℤ) - 1)
    have h2 := K.Thit_succ a (-(n : ℤ))
    rw [show (-(n : ℤ) - 1) + 1 = -(n : ℤ) by ring] at h1
    have heq : a + 1 + ((-(n : ℤ) - 1 : ℤ) : ℝ) = a + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [heq] at h1
    rw [show (-(n : ℤ) - 1) + 1 = -(n : ℤ) by ring]
    linarith only [h1, h2, ih]

private lemma SuspCtx.Thit_strictMono {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) {a : ℝ} {j₁ j₂ : ℤ}
    (hdom : ∀ j : ℤ, j₁ ≤ j → j < j₂ → a + (j : ℝ) ∈ K.dom_v) (hlt : j₁ < j₂) :
    K.Thit a j₁ + ((j₂ - j₁ : ℤ) : ℝ) * K.τ_min ≤ K.Thit a j₂ := by
  have hstep : ∀ (n : ℕ), (∀ i : ℕ, i < n → a + ((j₁ + (i : ℤ) : ℤ) : ℝ) ∈ K.dom_v) →
      K.Thit a j₁ + (n : ℝ) * K.τ_min ≤ K.Thit a (j₁ + (n : ℤ)) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro h
      have h1 := ih fun i hi => h i (by omega)
      have h2 := K.Thit_succ a (j₁ + (n : ℤ))
      have h3 := (K.flight_end (h n (by omega))).2.1
      rw [show j₁ + ((n + 1 : ℕ) : ℤ) = (j₁ + (n : ℤ)) + 1 by push_cast; ring, h2]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
      rw [hcast]; linarith only [h1, h3]
  have h := hstep (j₂ - j₁).toNat fun i hi => by
    exact hdom (j₁ + (i : ℤ)) (by omega) (by omega)
  have heq_r : ((j₂ - j₁).toNat : ℝ) = ((j₂ - j₁ : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j₂ - j₁)
  have heq_j : j₁ + ((j₂ - j₁).toNat : ℤ) = j₂ := by omega
  rwa [heq_r, heq_j] at h

/-- Glue adjacent flights on `j ∈ [-(m_out : ℤ), (m_out : ℤ) - 2]`. -/
private def SuspCtx.orb {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) (a σ : ℝ) : ℝ × E :=
  if h : ∃ j : ℤ, -(O.m_out μ ε : ℤ) ≤ j ∧ j ≤ (O.m_out μ ε : ℤ) - 3 ∧
      σ ∈ Ico (K.Thit a j) (K.Thit a (j + 1)) then
    let j := Classical.choose h
    deckZ K.T j (K.γF (a + (j : ℝ)) (σ - K.Thit a j))
  else
    deckZ K.T ((O.m_out μ ε : ℤ) - 2) (K.γF (a + ((O.m_out μ ε : ℤ) - 2 : ℝ)) (σ - K.Thit a ((O.m_out μ ε : ℤ) - 2)))

private lemma SuspCtx.orb_eq_on {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) {a σ : ℝ} {j : ℤ}
    (ha : a ∈ Icc (-1 / 4 : ℝ) (5 / 4))
    (hj_lo : -(O.m_out μ ε : ℤ) ≤ j) (hj_hi : j ≤ (O.m_out μ ε : ℤ) - 2)
    (hσ : σ ∈ Icc (K.Thit a j) (K.Thit a (j + 1))) :
    K.orb a σ = deckZ K.T j (K.γF (a + (j : ℝ)) (σ - K.Thit a j)) := by
  have hdom_all : ∀ i : ℤ, -(O.m_out μ ε : ℤ) ≤ i → i ≤ (O.m_out μ ε : ℤ) - 2 → a + (i : ℝ) ∈ K.dom_v := by
    intro i hi1 hi2
    have h1 : -(O.m_out μ ε : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have h2 : (i : ℝ) ≤ (O.m_out μ ε : ℝ) - 2 := by exact_mod_cast hi2
    exact ⟨by linarith only [ha.1, h1], by linarith only [ha.2, h2]⟩
  have hdisj : ∀ (σ' : ℝ) (j₁ j₂ : ℤ), -(O.m_out μ ε : ℤ) ≤ j₁ → j₁ ≤ (O.m_out μ ε : ℤ) - 2 →
      -(O.m_out μ ε : ℤ) ≤ j₂ → j₂ ≤ (O.m_out μ ε : ℤ) - 2 →
      σ' ∈ Ico (K.Thit a j₁) (K.Thit a (j₁ + 1)) → σ' ∈ Ico (K.Thit a j₂) (K.Thit a (j₂ + 1)) →
      j₁ = j₂ := by
    intro σ' j₁ j₂ hj1l hj1h hj2l hj2h h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · by_cases he : j₁ + 1 = j₂
      · subst he; linarith only [h1.2, h2.1]
      · have hm' := K.Thit_strictMono (a := a) (j₁ := j₁ + 1) (j₂ := j₂)
          (fun i hi1 hi2 => hdom_all i (by omega) (by omega)) (by omega)
        have : (0 : ℝ) < ((j₂ - (j₁ + 1) : ℤ) : ℝ) * K.τ_min :=
          mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < j₂ - (j₁ + 1))) K.hτ_min
        linarith only [hm', this, h1.2, h2.1]
    · by_cases he : j₂ + 1 = j₁
      · subst he; linarith only [h2.2, h1.1]
      · have hm' := K.Thit_strictMono (a := a) (j₁ := j₂ + 1) (j₂ := j₁)
          (fun i hi1 hi2 => hdom_all i (by omega) (by omega)) (by omega)
        have : (0 : ℝ) < ((j₁ - (j₂ + 1) : ℤ) : ℝ) * K.τ_min :=
          mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < j₁ - (j₂ + 1))) K.hτ_min
        linarith only [hm', this, h2.2, h1.1]
  by_cases hlt_end : σ < K.Thit a (j + 1)
  · by_cases hj2 : j ≤ (O.m_out μ ε : ℤ) - 3
    · have hex : ∃ i : ℤ, -(O.m_out μ ε : ℤ) ≤ i ∧ i ≤ (O.m_out μ ε : ℤ) - 3 ∧
          σ ∈ Ico (K.Thit a i) (K.Thit a (i + 1)) := ⟨j, hj_lo, hj2, hσ.1, hlt_end⟩
      dsimp only [SuspCtx.orb]; rw [dite_eq_left hex]
      have hspec := Classical.choose_spec hex
      have heq := hdisj σ (Classical.choose hex) j hspec.1 (by omega) hj_lo hj_hi hspec.2.2 ⟨hσ.1, hlt_end⟩
      rw [heq]
    · have hj_eq : j = (O.m_out μ ε : ℤ) - 2 := by omega
      have hnex : ¬∃ i : ℤ, -(O.m_out μ ε : ℤ) ≤ i ∧ i ≤ (O.m_out μ ε : ℤ) - 3 ∧
          σ ∈ Ico (K.Thit a i) (K.Thit a (i + 1)) := fun ⟨i, hil, hih, hi⟩ => by
        have := hdisj σ i j hil (by omega) hj_lo hj_hi hi ⟨hσ.1, hlt_end⟩; omega
      dsimp only [SuspCtx.orb]; rw [dite_eq_right hnex, hj_eq]; push_cast; rfl
  · have hσ_eq : σ = K.Thit a (j + 1) := le_antisymm hσ.2 (not_lt.mp hlt_end)
    rw [hσ_eq, show K.Thit a (j + 1) - K.Thit a j = K.τ (a + (j : ℝ)) by linarith only [K.Thit_succ a j]]
    rw [(K.flight_end (hdom_all j hj_lo hj_hi)).2.2]
    rw [deckZ_add K.T K.hseam]
    by_cases hj2 : j ≤ (O.m_out μ ε : ℤ) - 3
    · have hj1_dom := hdom_all (j + 1) (by omega) (by omega)
      have h0 := (K.flight_end hj1_dom).1.2.1
      have hnext_eq : deckZ K.T (j + 1) (0, (A.a μ).s.embed ε (O.γ_ext μ ε (a + (j : ℝ) + 1))) =
          deckZ K.T (j + 1) (K.γF (a + ((j + 1 : ℤ) : ℝ)) 0) := by
        rw [h0]; congr 3; push_cast; ring
      by_cases hj3 : j + 1 ≤ (O.m_out μ ε : ℤ) - 3
      · have hτ_pos := K.hτ_min.trans_le (K.flight_end hj1_dom).2.1
        have hlt_j1 : K.Thit a (j + 1) < K.Thit a (j + 1 + 1) := by
          have := K.Thit_succ a (j + 1); linarith only [this, hτ_pos]
        have hex : ∃ i : ℤ, -(O.m_out μ ε : ℤ) ≤ i ∧ i ≤ (O.m_out μ ε : ℤ) - 3 ∧
            K.Thit a (j + 1) ∈ Ico (K.Thit a i) (K.Thit a (i + 1)) :=
          ⟨j + 1, by omega, hj3, le_rfl, hlt_j1⟩
        dsimp only [SuspCtx.orb]; rw [dite_eq_left hex]
        have hspec := Classical.choose_spec hex
        have heq := hdisj (K.Thit a (j + 1)) (Classical.choose hex) (j + 1) hspec.1 (by omega) (by omega) (by omega) hspec.2.2
          ⟨le_rfl, hlt_j1⟩
        rw [heq, sub_self, ← hnext_eq]
      · have hj_eq : j + 1 = (O.m_out μ ε : ℤ) - 2 := by omega
        have hnex : ¬∃ i : ℤ, -(O.m_out μ ε : ℤ) ≤ i ∧ i ≤ (O.m_out μ ε : ℤ) - 3 ∧
            K.Thit a (j + 1) ∈ Ico (K.Thit a i) (K.Thit a (i + 1)) := fun ⟨i, hil, hih, hi⟩ => by
          have hτ_pos := K.hτ_min.trans_le (K.flight_end hj1_dom).2.1
          have hlt_j1 : K.Thit a (j + 1) < K.Thit a (j + 1 + 1) := by
            have := K.Thit_succ a (j + 1); linarith only [this, hτ_pos]
          have := hdisj (K.Thit a (j + 1)) i (j + 1) hil (by omega) (by omega) (by omega) hi
            ⟨le_rfl, hlt_j1⟩; omega
        dsimp only [SuspCtx.orb]; rw [dite_eq_right hnex, ← hj_eq, sub_self]
        have hcast : ((j + 1 : ℤ) : ℝ) = ((O.m_out μ ε : ℤ) : ℝ) - 2 := by exact_mod_cast hj_eq
        have ha_eq : a + (((O.m_out μ ε : ℤ) : ℝ) - 2) = a + ((j + 1 : ℤ) : ℝ) := by linarith only [hcast]
        rw [ha_eq, ← hnext_eq]
    · have hj_eq : j = (O.m_out μ ε : ℤ) - 2 := by omega
      have hnex : ¬∃ i : ℤ, -(O.m_out μ ε : ℤ) ≤ i ∧ i ≤ (O.m_out μ ε : ℤ) - 3 ∧
          K.Thit a (j + 1) ∈ Ico (K.Thit a i) (K.Thit a (i + 1)) := fun ⟨i, hil, hih, hi⟩ => by
        have hm := K.Thit_strictMono (a := a) (j₁ := i + 1) (j₂ := j + 1)
          (fun m hm1 hm2 => hdom_all m (by omega) (by omega)) (by omega)
        have hpos : (0 : ℝ) < ((j + 1 - (i + 1) : ℤ) : ℝ) * K.τ_min :=
          mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < j + 1 - (i + 1))) K.hτ_min
        linarith only [hm, hpos, hi.2]
      dsimp only [SuspCtx.orb]; rw [dite_eq_right hnex, ← hj_eq]
      have hcast : (j : ℝ) = ((O.m_out μ ε : ℤ) : ℝ) - 2 := by exact_mod_cast hj_eq
      have ha_eq : a + (((O.m_out μ ε : ℤ) : ℝ) - 2) = a + (j : ℝ) := by linarith only [hcast]
      rw [ha_eq, show K.Thit a (j + 1) - K.Thit a j = K.τ (a + (j : ℝ)) by linarith only [K.Thit_succ a j]]
      have hfe := (K.flight_end (hdom_all j hj_lo hj_hi)).2.2
      rw [hfe, deckZ_add K.T K.hseam]

private lemma SuspCtx.orb_in_U_and_deriv {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) {a : ℝ} (ha : a ∈ Icc (-1 / 4 : ℝ) (5 / 4)) :
    let σ_lo := K.Thit a (-(O.m_out μ ε : ℤ))
    let σ_hi := K.Thit a ((O.m_out μ ε : ℤ) - 1)
    ∀ σ ∈ Icc σ_lo σ_hi,
      (K.orb a σ).2 ∈ K.T.region ∧
      HasDerivWithinAt (K.orb a) (K.T.field (K.orb a σ)) (Icc σ_lo σ_hi) σ := by
  dsimp only
  set σ_lo := K.Thit a (-(O.m_out μ ε : ℤ))
  set σ_hi := K.Thit a ((O.m_out μ ε : ℤ) - 1)
  have hdom_all : ∀ i : ℤ, -(O.m_out μ ε : ℤ) ≤ i → i ≤ (O.m_out μ ε : ℤ) - 2 → a + (i : ℝ) ∈ K.dom_v := by
    intro i hi1 hi2
    have h1 : -(O.m_out μ ε : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have h2 : (i : ℝ) ≤ (O.m_out μ ε : ℝ) - 2 := by exact_mod_cast hi2
    exact ⟨by linarith only [ha.1, h1], by linarith only [ha.2, h2]⟩
  have hpart : ∀ σ ∈ Icc σ_lo σ_hi, ∃ j : ℤ, -(O.m_out μ ε : ℤ) ≤ j ∧ j ≤ (O.m_out μ ε : ℤ) - 2 ∧
      σ ∈ Icc (K.Thit a j) (K.Thit a (j + 1)) := by
    have hcov : ∀ (n : ℕ), ∀ σ ∈ Icc (K.Thit a (-(O.m_out μ ε : ℤ))) (K.Thit a (-(O.m_out μ ε : ℤ) + (n : ℤ))),
        1 ≤ n → n ≤ 2 * O.m_out μ ε - 1 →
        ∃ j : ℤ, -(O.m_out μ ε : ℤ) ≤ j ∧ j < -(O.m_out μ ε : ℤ) + (n : ℤ) ∧
          σ ∈ Icc (K.Thit a j) (K.Thit a (j + 1)) := by
      intro n; induction n with
      | zero => intro _ _ h; omega
      | succ n ih =>
        intro σ hσ _ hn
        by_cases h1 : n = 0
        · subst h1; exact ⟨-(O.m_out μ ε : ℤ), le_rfl, by omega, by simpa using hσ⟩
        · by_cases hle : σ ≤ K.Thit a (-(O.m_out μ ε : ℤ) + (n : ℤ))
          · obtain ⟨j, hj1, hj2, hjσ⟩ := ih σ ⟨hσ.1, hle⟩ (by omega) (by omega)
            exact ⟨j, hj1, by omega, hjσ⟩
          · refine ⟨-(O.m_out μ ε : ℤ) + (n : ℤ), by omega, by omega, le_of_not_ge hle, ?_⟩
            simpa only [show -(O.m_out μ ε : ℤ) + (n : ℤ) + 1 = -(O.m_out μ ε : ℤ) + ((n + 1 : ℕ) : ℤ) by push_cast; ring] using hσ.2
    intro σ hσ
    have hM := K.hM_ge
    obtain ⟨j, hj1, hj2, hjσ⟩ := hcov (2 * O.m_out μ ε - 1) σ
      ⟨hσ.1, by convert hσ.2 using 2; omega⟩
      (by omega) le_rfl
    exact ⟨j, hj1, by omega, hjσ⟩
  have hseg_d : ∀ j : ℤ, -(O.m_out μ ε : ℤ) ≤ j → j ≤ (O.m_out μ ε : ℤ) - 2 →
      ∀ σ ∈ Icc (K.Thit a j) (K.Thit a (j + 1)),
        (K.orb a σ).2 ∈ K.T.region ∧
        HasDerivWithinAt (K.orb a) (K.T.field (K.orb a σ)) (Icc (K.Thit a j) (K.Thit a (j + 1))) σ := by
    intro j hjl hjh σ hσ
    have hdom := hdom_all j hjl hjh
    have hfl := (K.flight_end hdom).1
    have hτ_eq : K.Thit a (j + 1) - K.Thit a j = K.τ (a + (j : ℝ)) := by linarith only [K.Thit_succ a j]
    have ht_in : σ - K.Thit a j ∈ Icc 0 (K.τ (a + (j : ℝ))) := ⟨sub_nonneg.mpr hσ.1, by linarith only [hσ.2, hτ_eq]⟩
    have heq_on := fun u hu => K.orb_eq_on ha hjl hjh (σ := u) hu
    have hmem : (K.orb a σ).2 ∈ K.T.region := by
      rw [heq_on σ hσ]; exact deckZ_mem_region K.T K.hseam_reg j (hfl.2.2.2 _ ht_in).1
    have hlin : HasDerivWithinAt (fun u : ℝ => u - K.Thit a j) 1 (Icc (K.Thit a j) (K.Thit a (j + 1))) σ :=
      ((hasDerivAt_id' σ).sub_const _).hasDerivWithinAt
    have hmaps : MapsTo (fun u : ℝ => u - K.Thit a j) (Icc (K.Thit a j) (K.Thit a (j + 1))) (Icc 0 (K.τ (a + (j : ℝ)))) :=
      fun u hu => ⟨sub_nonneg.mpr hu.1, by linarith only [hu.2, hτ_eq]⟩
    have hgd : HasDerivWithinAt (fun u => K.γF (a + (j : ℝ)) (u - K.Thit a j))
        (K.T.field (K.γF (a + (j : ℝ)) (σ - K.Thit a j))) (Icc (K.Thit a j) (K.Thit a (j + 1))) σ := by
      simpa only [Function.comp_def, one_smul] using (hfl.2.2.2 _ ht_in).2.2.hasDerivWithinAt.scomp σ hlin hmaps
    have hd_deck := deckZ_hasDerivWithinAt K.T K.hseam K.hseam_reg K.hcov j hgd (hfl.2.2.2 _ ht_in).1
    exact ⟨hmem, (hd_deck.congr (fun u hu => heq_on u hu) (heq_on σ hσ)).congr_deriv (by rw [← heq_on σ hσ])⟩
  intro σ hσ
  obtain ⟨j, hjl, hjh, hjσ⟩ := hpart σ hσ
  have hsd := hseg_d j hjl hjh σ hjσ
  refine ⟨hsd.1, ?_⟩
  by_cases hlo_eq : σ = K.Thit a j
  · subst hlo_eq
    by_cases hfirst : j = -(O.m_out μ ε : ℤ)
    · subst hfirst
      exact hsd.2.mono_of_mem_nhdsWithin (by
        have hτ_pos := K.hτ_min.trans_le (K.flight_end (hdom_all _ hjl hjh)).2.1
        have hmem_nhd : Icc (K.Thit a (-(O.m_out μ ε : ℤ))) (K.Thit a (-(O.m_out μ ε : ℤ) + 1)) ∈
            𝓝[Icc σ_lo σ_hi] (K.Thit a (-(O.m_out μ ε : ℤ))) := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Iio (K.Thit a (-(O.m_out μ ε : ℤ) + 1)), isOpen_Iio.mem_nhds (mem_Iio.mpr (by have := K.Thit_succ a (-(O.m_out μ ε : ℤ)); linarith only [this, hτ_pos])),
            fun u hu => ⟨hu.2.1, (mem_Iio.mp hu.1).le⟩⟩
        exact hmem_nhd)
    · have hprev := hseg_d (j - 1) (by omega) (by omega) (K.Thit a j)
        ⟨by have hτ_p := K.hτ_min.trans_le (K.flight_end (hdom_all (j - 1) (by omega) (by omega))).2.1
            have := K.Thit_succ a (j - 1); rw [show j - 1 + 1 = j by ring] at this; linarith only [this, hτ_p],
         by rw [show j - 1 + 1 = j by ring]⟩
      have hL : HasDerivWithinAt (K.orb a) (K.T.field (K.orb a (K.Thit a j))) (Iic (K.Thit a j)) (K.Thit a j) :=
        hprev.2.mono_of_mem_nhdsWithin (by
          have hτ_p := K.hτ_min.trans_le (K.flight_end (hdom_all (j - 1) (by omega) (by omega))).2.1
          have hts := K.Thit_succ a (j - 1); rw [show j - 1 + 1 = j by ring] at hts
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Ioi (K.Thit a (j - 1)), isOpen_Ioi.mem_nhds (mem_Ioi.mpr (by linarith only [hts, hτ_p])),
            fun u hu => ⟨(mem_Ioi.mp hu.1).le, by rw [show j - 1 + 1 = j by ring]; exact mem_Iic.mp hu.2⟩⟩)
      have hR : HasDerivWithinAt (K.orb a) (K.T.field (K.orb a (K.Thit a j))) (Ici (K.Thit a j)) (K.Thit a j) :=
        hsd.2.mono_of_mem_nhdsWithin (by
          have hτ_n := K.hτ_min.trans_le (K.flight_end (hdom_all j hjl hjh)).2.1
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Iio (K.Thit a (j + 1)), isOpen_Iio.mem_nhds (mem_Iio.mpr (by have := K.Thit_succ a j; linarith only [this, hτ_n])),
            fun u hu => ⟨mem_Ici.mp hu.2, (mem_Iio.mp hu.1).le⟩⟩)
      exact (hL.union hR |> fun h => by rw [Iic_union_Ici] at h; exact h.mono (subset_univ _))
  · by_cases hhi_eq : σ = K.Thit a (j + 1)
    · subst hhi_eq
      by_cases hlast : j = (O.m_out μ ε : ℤ) - 2
      · subst hlast
        exact hsd.2.mono_of_mem_nhdsWithin (by
          have hτ_p := K.hτ_min.trans_le (K.flight_end (hdom_all _ hjl hjh)).2.1
          have hts := K.Thit_succ a ((O.m_out μ ε : ℤ) - 2)
          rw [show (O.m_out μ ε : ℤ) - 2 + 1 = (O.m_out μ ε : ℤ) - 1 by ring] at hts ⊢
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Ioi (K.Thit a ((O.m_out μ ε : ℤ) - 2)), isOpen_Ioi.mem_nhds (mem_Ioi.mpr (by linarith only [hts, hτ_p])),
            fun u hu => ⟨(mem_Ioi.mp hu.1).le, hu.2.2⟩⟩)
      · have hnext := hseg_d (j + 1) (by omega) (by omega) (K.Thit a (j + 1))
          ⟨le_rfl, by have hτ_n := K.hτ_min.trans_le (K.flight_end (hdom_all (j + 1) (by omega) (by omega))).2.1
                      have := K.Thit_succ a (j + 1); linarith only [this, hτ_n]⟩
        have hL : HasDerivWithinAt (K.orb a) (K.T.field (K.orb a (K.Thit a (j + 1)))) (Iic (K.Thit a (j + 1))) (K.Thit a (j + 1)) :=
          hsd.2.mono_of_mem_nhdsWithin (by
            have hτ_p := K.hτ_min.trans_le (K.flight_end (hdom_all j hjl hjh)).2.1
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Ioi (K.Thit a j), isOpen_Ioi.mem_nhds (mem_Ioi.mpr (by have := K.Thit_succ a j; linarith only [this, hτ_p])),
              fun u hu => ⟨(mem_Ioi.mp hu.1).le, mem_Iic.mp hu.2⟩⟩)
        have hR : HasDerivWithinAt (K.orb a) (K.T.field (K.orb a (K.Thit a (j + 1)))) (Ici (K.Thit a (j + 1))) (K.Thit a (j + 1)) :=
          hnext.2.mono_of_mem_nhdsWithin (by
            have hτ_n := K.hτ_min.trans_le (K.flight_end (hdom_all (j + 1) (by omega) (by omega))).2.1
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            exact ⟨Iio (K.Thit a (j + 1 + 1)), isOpen_Iio.mem_nhds (mem_Iio.mpr (by have := K.Thit_succ a (j + 1); linarith only [this, hτ_n])),
              fun u hu => ⟨mem_Ici.mp hu.2, (mem_Iio.mp hu.1).le⟩⟩)
        exact (hL.union hR |> fun h => by rw [Iic_union_Ici] at h; exact h.mono (subset_univ _))
    · exact (hsd.2.hasDerivAt (Icc_mem_nhds (lt_of_le_of_ne hjσ.1 (Ne.symm hlo_eq))
        (lt_of_le_of_ne hjσ.2 hhi_eq))).hasDerivWithinAt

private lemma SuspCtx.orb_shift {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) {a σ : ℝ} (ha : a ∈ Icc (-1 / 4 : ℝ) (1 / 4))
    (hσ : σ ∈ Icc (K.Thit (a + 1) (-(O.m_out μ ε : ℤ))) (K.Thit (a + 1) ((O.m_out μ ε : ℤ) - 2))) :
    K.orb (a + 1) σ = deckZ K.T (-1) (K.orb a (σ + K.τ a)) := by
  have ha1 : a + 1 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  have ha0 : a ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨ha.1, by linarith only [ha.2]⟩
  have hcov : ∃ j : ℤ, -(O.m_out μ ε : ℤ) ≤ j ∧ j ≤ (O.m_out μ ε : ℤ) - 3 ∧
      σ ∈ Icc (K.Thit (a + 1) j) (K.Thit (a + 1) (j + 1)) := by
    have hstep : ∀ (n : ℕ), 1 ≤ n → n ≤ 2 * O.m_out μ ε - 2 →
        ∀ s ∈ Icc (K.Thit (a + 1) (-(O.m_out μ ε : ℤ))) (K.Thit (a + 1) (-(O.m_out μ ε : ℤ) + (n : ℤ))),
        ∃ j : ℤ, -(O.m_out μ ε : ℤ) ≤ j ∧ j < -(O.m_out μ ε : ℤ) + (n : ℤ) ∧
          s ∈ Icc (K.Thit (a + 1) j) (K.Thit (a + 1) (j + 1)) := by
      intro n; induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro _ hn s hs
        by_cases h1 : n = 0
        · subst h1; exact ⟨-(O.m_out μ ε : ℤ), le_rfl, by omega, by simpa using hs⟩
        · by_cases hle : s ≤ K.Thit (a + 1) (-(O.m_out μ ε : ℤ) + (n : ℤ))
          · obtain ⟨j, hj1, hj2, hjs⟩ := ih (by omega) (by omega) s ⟨hs.1, hle⟩
            exact ⟨j, hj1, by omega, hjs⟩
          · refine ⟨-(O.m_out μ ε : ℤ) + (n : ℤ), by omega, by omega, le_of_not_ge hle, ?_⟩
            simpa only [show -(O.m_out μ ε : ℤ) + (n : ℤ) + 1 = -(O.m_out μ ε : ℤ) + ((n + 1 : ℕ) : ℤ) by push_cast; ring] using hs.2
    have hM := K.hM_ge
    obtain ⟨j, hj1, hj2, hjσ⟩ := hstep (2 * O.m_out μ ε - 2) (by omega) le_rfl σ
      ⟨hσ.1, by convert hσ.2 using 2; omega⟩
    exact ⟨j, hj1, by omega, hjσ⟩
  obtain ⟨j, hjl, hjh, hjσ⟩ := hcov
  have h1 := K.orb_eq_on ha1 hjl (by omega) hjσ
  have hσ2 : σ + K.τ a ∈ Icc (K.Thit a (j + 1)) (K.Thit a (j + 1 + 1)) := by
    have hs1 := K.Thit_shift a j
    have hs2 := K.Thit_shift a (j + 1)
    exact ⟨by linarith only [hjσ.1, hs1], by linarith only [hjσ.2, hs2]⟩
  have h2 := K.orb_eq_on ha0 (by omega) (by omega) hσ2
  rw [h1, h2, deckZ_add K.T K.hseam]
  have harg : a + 1 + (j : ℝ) = a + ((j + 1 : ℤ) : ℝ) := by push_cast; ring
  have hsub : σ - K.Thit (a + 1) j = σ + K.τ a - K.Thit a (j + 1) := by linarith only [K.Thit_shift a j]
  rw [harg, hsub, show (-1 : ℤ) + (j + 1) = j by ring]

private lemma SuspCtx.τ_cd {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
    {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
    {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}
    (K : SuspCtx A I G R₀ S O μ ε) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (-(O.m_out μ ε : ℝ)) ((O.m_out μ ε : ℝ) - 1)) :
    ContDiffAt ℝ 1 K.τ v₀ := by
  have hv_dom : v₀ ∈ K.dom_v := ⟨by linarith only [hv₀.1], by linarith only [hv₀.2]⟩
  have hvm_dom : v₀ - 1 ∈ K.dom_v := ⟨by linarith only [hv₀.1], by linarith only [hv₀.2]⟩
  have hvp_dom : v₀ + 1 ∈ K.dom_v := ⟨by linarith only [hv₀.1], by linarith only [hv₀.2]⟩
  have hfl0 := K.flight_end hv_dom
  have hflm := K.flight_end hvm_dom
  have hflp := K.flight_end hvp_dom
  set a_t : ℝ := -K.τ (v₀ - 1) / 2
  set b_t : ℝ := K.τ v₀ + K.τ (v₀ + 1) / 2
  have ha_neg : a_t < 0 := by dsimp [a_t]; linarith only [K.hτ_min, hflm.2.1]
  have hb_gt : K.τ v₀ < b_t := by dsimp [b_t]; linarith only [K.hτ_min, hflp.2.1]
  -- Glue previous, current, and next flight around `v₀` on `[a_t, b_t]`
  let u₀ : ℝ → ℝ × E := fun t =>
    if t < 0 then deckZ K.T (-1) (K.γF (v₀ - 1) (t + K.τ (v₀ - 1)))
    else if t ≤ K.τ v₀ then K.γF v₀ t
    else deckZ K.T 1 (K.γF (v₀ + 1) (t - K.τ v₀))
  have hu₀_zero : u₀ 0 = (0, (A.a μ).s.embed ε (O.γ_ext μ ε v₀)) := by
    simp only [u₀, lt_irrefl, ↓reduceIte, hfl0.1.1.le, hfl0.1.2.1]
  have hu₀_match_L : deckZ K.T (-1) (K.γF (v₀ - 1) (K.τ (v₀ - 1))) = K.γF v₀ 0 := by
    rw [hflm.2.2, show v₀ - 1 + 1 = v₀ by ring, deckZ_neg_deckZ K.T K.hseam, hfl0.1.2.1]
  have hu₀_match_R : K.γF v₀ (K.τ v₀) = deckZ K.T 1 (K.γF (v₀ + 1) 0) := by
    rw [hfl0.2.2, hflp.1.2.1]
  have hu₀_mem : ∀ t ∈ Icc a_t b_t, ((0 : ℝ), u₀ t) ∈ (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ K.T.region) := fun t ht => by
    refine ⟨trivial, trivial, ?_⟩
    dsimp only [u₀]; split_ifs with h1 h2
    · exact deckZ_mem_region K.T K.hseam_reg (-1) (hflm.1.2.2.2 _ ⟨by dsimp [a_t] at ht; linarith only [ht.1, hflm.2.1, K.hτ_min], by linarith only [h1]⟩).1
    · exact (hfl0.1.2.2.2 _ ⟨not_lt.mp h1, h2⟩).1
    · exact deckZ_mem_region K.T K.hseam_reg 1 (hflp.1.2.2.2 _ ⟨by linarith only [h2], by dsimp [b_t] at ht; linarith only [ht.2, hflp.2.1, K.hτ_min]⟩).1
  have hu₀_ode : ∀ t ∈ Icc a_t b_t, HasDerivWithinAt u₀ (K.T.field (u₀ t)) (Icc a_t b_t) t := fun t ht => by
    have hd_L : ∀ s ∈ Icc a_t 0, HasDerivWithinAt u₀ (K.T.field (u₀ s)) (Icc a_t 0) s := fun s hs => by
      have hs_in : s + K.τ (v₀ - 1) ∈ Icc 0 (K.τ (v₀ - 1)) :=
        ⟨by dsimp [a_t] at hs; linarith only [hs.1, hflm.2.1, K.hτ_min], by linarith only [hs.2]⟩
      have hgd : HasDerivWithinAt (fun x => K.γF (v₀ - 1) (x + K.τ (v₀ - 1)))
          (K.T.field (K.γF (v₀ - 1) (s + K.τ (v₀ - 1)))) (Icc a_t 0) s := by
        have hmaps : MapsTo (fun x : ℝ => x + K.τ (v₀ - 1)) (Icc a_t 0) (Icc 0 (K.τ (v₀ - 1))) :=
          fun x hx => ⟨by dsimp [a_t] at hx; linarith only [hx.1, hflm.2.1, K.hτ_min], by linarith only [hx.2]⟩
        simpa only [Function.comp_def, one_smul] using
          (hflm.1.2.2.2 _ hs_in).2.2.hasDerivWithinAt.scomp s ((hasDerivAt_id' s).add_const _).hasDerivWithinAt hmaps
      have hdd := deckZ_hasDerivWithinAt K.T K.hseam K.hseam_reg K.hcov (-1) hgd (hflm.1.2.2.2 _ hs_in).1
      have heq_s : ∀ x ∈ Icc a_t 0, u₀ x = deckZ K.T (-1) (K.γF (v₀ - 1) (x + K.τ (v₀ - 1))) := fun x hx => by
        rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · simpa only [zero_add, hu₀_match_L] using (by simp [u₀, hfl0.1.1.le] : u₀ 0 = K.γF v₀ 0)
        · simp [u₀, hlt]
      exact (hdd.congr heq_s (heq_s s hs)).congr_deriv (by rw [← heq_s s hs])
    have hd_M : ∀ s ∈ Icc 0 (K.τ v₀), HasDerivWithinAt u₀ (K.T.field (u₀ s)) (Icc 0 (K.τ v₀)) s := fun s hs => by
      have heq_s : ∀ x ∈ Icc 0 (K.τ v₀), u₀ x = K.γF v₀ x := fun x hx => by simp [u₀, not_lt.mpr hx.1, hx.2]
      exact ((hfl0.1.2.2.2 s hs).2.2.hasDerivWithinAt.congr heq_s (heq_s s hs)).congr_deriv (by rw [← heq_s s hs])
    have hd_R : ∀ s ∈ Icc (K.τ v₀) b_t, HasDerivWithinAt u₀ (K.T.field (u₀ s)) (Icc (K.τ v₀) b_t) s := fun s hs => by
      have hs_in : s - K.τ v₀ ∈ Icc 0 (K.τ (v₀ + 1)) :=
        ⟨sub_nonneg.mpr hs.1, by dsimp [b_t] at hs; linarith only [hs.2, hflp.2.1, K.hτ_min]⟩
      have hgd : HasDerivWithinAt (fun x => K.γF (v₀ + 1) (x - K.τ v₀))
          (K.T.field (K.γF (v₀ + 1) (s - K.τ v₀))) (Icc (K.τ v₀) b_t) s := by
        have hmaps : MapsTo (fun x : ℝ => x - K.τ v₀) (Icc (K.τ v₀) b_t) (Icc 0 (K.τ (v₀ + 1))) :=
          fun x hx => ⟨sub_nonneg.mpr hx.1, by dsimp [b_t] at hx; linarith only [hx.2, hflp.2.1, K.hτ_min]⟩
        simpa only [Function.comp_def, one_smul] using
          (hflp.1.2.2.2 _ hs_in).2.2.hasDerivWithinAt.scomp s ((hasDerivAt_id' s).sub_const _).hasDerivWithinAt hmaps
      have hdd := deckZ_hasDerivWithinAt K.T K.hseam K.hseam_reg K.hcov 1 hgd (hflp.1.2.2.2 _ hs_in).1
      have heq_s : ∀ x ∈ Icc (K.τ v₀) b_t, u₀ x = deckZ K.T 1 (K.γF (v₀ + 1) (x - K.τ v₀)) := fun x hx => by
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · simpa only [sub_self, ← hu₀_match_R] using (by simp [u₀, not_lt.mpr hfl0.1.1.le] : u₀ (K.τ v₀) = K.γF v₀ (K.τ v₀))
        · simp [u₀, not_lt.mpr (hfl0.1.1.le.trans hgt.le), not_le_of_gt hgt]
      exact (hdd.congr heq_s (heq_s s hs)).congr_deriv (by rw [← heq_s s hs])
    by_cases h1 : t < 0
    · exact (hd_L t ⟨ht.1, h1.le⟩).mono_of_mem_nhdsWithin (by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Iio 0, isOpen_Iio.mem_nhds h1, fun x hx => ⟨hx.2.1, hx.1.le⟩⟩)
    · by_cases h2 : t = 0
      · subst h2
        have hL := (hd_L 0 ⟨ha_neg.le, le_rfl⟩).mono_of_mem_nhdsWithin (by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Ioi a_t, isOpen_Ioi.mem_nhds ha_neg, fun x hx => ⟨hx.1.le, mem_Iic.mp hx.2⟩⟩)
        have hR := (hd_M 0 ⟨le_rfl, hfl0.1.1.le⟩).mono_of_mem_nhdsWithin (by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Iio (K.τ v₀), isOpen_Iio.mem_nhds hfl0.1.1, fun x hx => ⟨mem_Ici.mp hx.2, hx.1.le⟩⟩)
        exact (hL.union hR |> fun h => by rw [Iic_union_Ici] at h; exact h.mono (subset_univ _))
      · by_cases h3 : t < K.τ v₀
        · exact ((hd_M t ⟨lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2) |>.le, h3.le⟩).hasDerivAt
            (Icc_mem_nhds (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)) h3)).hasDerivWithinAt
        · by_cases h4 : t = K.τ v₀
          · subst h4
            have hL := (hd_M (K.τ v₀) ⟨hfl0.1.1.le, le_rfl⟩).mono_of_mem_nhdsWithin (by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Ioi 0, isOpen_Ioi.mem_nhds hfl0.1.1, fun x hx => ⟨hx.1.le, mem_Iic.mp hx.2⟩⟩)
            have hR := (hd_R (K.τ v₀) ⟨le_rfl, hb_gt.le⟩).mono_of_mem_nhdsWithin (by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Iio b_t, isOpen_Iio.mem_nhds hb_gt, fun x hx => ⟨mem_Ici.mp hx.2, hx.1.le⟩⟩)
            exact (hL.union hR |> fun h => by rw [Iic_union_Ici] at h; exact h.mono (subset_univ _))
          · exact (hd_R t ⟨(not_lt.mp h3), ht.2⟩).mono_of_mem_nhdsWithin (by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Ioi (K.τ v₀), isOpen_Ioi.mem_nhds (lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)),
                fun x hx => ⟨hx.1.le, hx.2.2⟩⟩)
  have hf_cd : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × E) => K.T.field q.2) ((univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ K.T.region)) :=
    K.hfield_cd.comp contDiffOn_snd (fun _ hq => hq.2)
  obtain ⟨sol⟩ := I41.exists_parametricODESolution (a := a_t) (b := b_t) (Λ := ℝ) (E := ℝ × E)
    ha_neg.le (hfl0.1.1.le.trans hb_gt.le) (isOpen_univ.prod K.hU_open) hf_cd
    hu₀_mem hu₀_zero hu₀_ode
  have hjoint := I41.parametricODESolution_joint_contDiffAt ha_neg (hfl0.1.1.trans hb_gt)
    (isOpen_univ.prod K.hU_open) hf_cd hu₀_mem hu₀_zero hu₀_ode sol
    (t₀ := K.τ v₀) ⟨ha_neg.trans hfl0.1.1, hb_gt⟩
  -- Pull back along `v ↦ (0, s.embed ε (γ_ext v))`
  let x_of : ℝ → ℝ × E := fun v => (0, (A.a μ).s.embed ε (O.γ_ext μ ε v))
  have hx_cd : ContDiffAt ℝ 1 x_of v₀ :=
    contDiffAt_const.prodMk ((K.hexact.2.2.2.2.1 _ (K.hexact.2.2.1 (K.dom_v_box hv_dom))).2.1.comp v₀
      (O.hγ_cd μ K.hμ ε K.hε v₀ ⟨hv_dom.1, by linarith only [hv_dom.2]⟩).1)
  let Φθ : ℝ × ℝ → ℝ := fun q =>
    (sol.solMap (0, x_of q.1) (I41.clampIcc a_t b_t (ha_neg.le.trans (hfl0.1.1.le.trans hb_gt.le)) q.2)).1
  have hΦθ_cd : ContDiffAt ℝ 1 Φθ (v₀, K.τ v₀) := by
    let g_in : ℝ × ℝ → ℝ × ℝ × (ℝ × E) := fun q => (q.2, (0, x_of q.1))
    have hx_q : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => x_of q.1) (v₀, K.τ v₀) :=
      ContDiffAt.comp (g := x_of) (f := Prod.fst) (v₀, K.τ v₀) hx_cd contDiffAt_fst
    have hg_in : ContDiffAt ℝ 1 g_in (v₀, K.τ v₀) :=
      contDiffAt_snd.prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk hx_q)
    have hf_sol : ContDiffAt ℝ 1
        (fun x : ℝ × ℝ × (ℝ × E) => (sol.solMap x.2 (I41.clampIcc a_t b_t (ha_neg.le.trans (hfl0.1.1.le.trans hb_gt.le)) x.1)).1)
        (g_in (v₀, K.τ v₀)) :=
      (hjoint.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).fst
    exact hf_sol.comp (v₀, K.τ v₀) hg_in
  have hΦθ_val : Φθ (v₀, K.τ v₀) = 1 := by
    dsimp only [Φθ]
    rw [show I41.clampIcc a_t b_t (ha_neg.le.trans (hfl0.1.1.le.trans hb_gt.le)) (K.τ v₀) =
          ⟨K.τ v₀, ha_neg.le.trans hfl0.1.1.le, hb_gt.le⟩ from
          Subtype.ext (I41.clampIcc_of_mem _ ⟨ha_neg.le.trans hfl0.1.1.le, hb_gt.le⟩)]
    change ((sol.solMap (0, (0, (A.a μ).s.embed ε (O.γ_ext μ ε v₀)))) ⟨K.τ v₀, ha_neg.le.trans hfl0.1.1.le, hb_gt.le⟩).1 = 1
    rw [sol.solMap_self]
    change (u₀ (K.τ v₀)).1 = 1
    simp only [u₀, not_lt.mpr hfl0.1.1.le, le_refl, ↓reduceIte]
    exact congrArg Prod.fst hfl0.1.2.2.1
  have hΦθ_deriv : 0 < deriv (fun t => Φθ (v₀, t)) (K.τ v₀) := by
    have hev : (fun t => Φθ (v₀, t)) =ᶠ[𝓝 (K.τ v₀)] fun t => (u₀ t).1 := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ha_neg.trans hfl0.1.1, hb_gt⟩] with t ht
      dsimp only [Φθ]
      rw [show I41.clampIcc a_t b_t (ha_neg.le.trans (hfl0.1.1.le.trans hb_gt.le)) t =
            ⟨t, ht.1.le, ht.2.le⟩ from
            Subtype.ext (I41.clampIcc_of_mem _ ⟨ht.1.le, ht.2.le⟩)]
      change ((sol.solMap (0, (0, (A.a μ).s.embed ε (O.γ_ext μ ε v₀)))) ⟨t, ht.1.le, ht.2.le⟩).1 = (u₀ t).1
      rw [sol.solMap_self]
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hd := (hu₀_ode (K.τ v₀) ⟨ha_neg.le.trans hfl0.1.1.le, hb_gt.le⟩).hasDerivAt
      (Icc_mem_nhds (ha_neg.trans hfl0.1.1) hb_gt)
    have hfst := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt (K.τ v₀) hd
    change 0 < deriv (⇑(ContinuousLinearMap.fst ℝ ℝ E) ∘ u₀) (K.τ v₀)
    rw [hfst.deriv]
    exact K.hfield_pos (u₀ (K.τ v₀)) (hu₀_mem (K.τ v₀) ⟨ha_neg.le.trans hfl0.1.1.le, hb_gt.le⟩).2.2
  have hbij : Function.Bijective (fderiv ℝ (fun t : ℝ => Φθ (v₀, t)) (K.τ v₀)) := by
    have hne : deriv (fun t => Φθ (v₀, t)) (K.τ v₀) ≠ 0 := hΦθ_deriv.ne'
    have hsm : ∀ z : ℝ, fderiv ℝ (fun t => Φθ (v₀, t)) (K.τ v₀) z = z * deriv (fun t => Φθ (v₀, t)) (K.τ v₀) :=
      fun z => by
        conv_lhs => rw [show z = z • (1 : ℝ) by simp]
        rw [map_smul, smul_eq_mul, fderiv_apply_one_eq_deriv]
    constructor
    · intro x y hxy; rw [hsm x, hsm y] at hxy; exact mul_right_cancel₀ hne hxy
    · intro y; refine ⟨y / deriv (fun t => Φθ (v₀, t)) (K.τ v₀), ?_⟩
      rw [hsm]; exact div_mul_cancel₀ y hne
  obtain ⟨G_t, δ_v, δ_t, δ_y, hδ_v, hδ_t, hδ_y, hG_cd, hG0, hG_spec, hG_left⟩ :=
    parametric_localInverse (m := 1) le_rfl hΦθ_cd hbij
  -- Near `v₀`, `G_t (v, 1) = K.τ v` by ODE uniqueness and strict monotonicity of `θ`!
  let τ_loc : ℝ → ℝ := fun v => G_t (v, 1)
  have hτ_loc_cd : ContDiffAt ℝ 1 τ_loc v₀ :=
    (hG_cd.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self hδ_v, by rw [← hΦθ_val]; exact mem_ball_self hδ_y⟩)).comp v₀
      (contDiffAt_id.prodMk contDiffAt_const)
  have hev_sol_mem : ∀ᶠ v in 𝓝 v₀,
      (∀ t : Icc a_t b_t, (sol.solMap (0, x_of v) t).2 ∈ K.T.region) ∧
      sol.solMap (0, x_of v) ⟨0, ha_neg.le, hfl0.1.1.le.trans hb_gt.le⟩ = x_of v ∧
      (∀ t : Icc a_t b_t, HasDerivWithinAt (fun s => sol.solMap (0, x_of v) (I41.clampIcc a_t b_t (ha_neg.le.trans (hfl0.1.1.le.trans hb_gt.le)) s))
        (K.T.field (sol.solMap (0, x_of v) t)) (Icc a_t b_t) t) := by
    have hcont_p : ContinuousAt (fun v : ℝ => ((0 : ℝ), x_of v)) v₀ := continuousAt_const.prodMk hx_cd.continuousAt
    filter_upwards [hcont_p.eventually sol.solMap_mem,
      hcont_p.eventually sol.solMap_zero,
      hcont_p.eventually sol.solMap_derivWithin] with v hm hz hd
    exact ⟨fun t => (hm t).2.2, hz ha_neg.le (hfl0.1.1.le.trans hb_gt.le), hd (ha_neg.le.trans (hfl0.1.1.le.trans hb_gt.le))⟩
  have hτ_eq_ev : τ_loc =ᶠ[𝓝 v₀] K.τ := by
    have hdom_nhd : K.dom_v ∈ 𝓝 v₀ := Icc_mem_nhds (by linarith only [hv₀.1]) (by linarith only [hv₀.2])
    have hτ_in_nhd : ∀ᶠ v in 𝓝 v₀, τ_loc v ∈ Ioo (0 : ℝ) b_t :=
      hτ_loc_cd.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨by dsimp [τ_loc]; rw [← hΦθ_val, hG0]; exact hfl0.1.1,
        by dsimp [τ_loc]; rw [← hΦθ_val, hG0]; exact hb_gt⟩)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_v), hdom_nhd, hev_sol_mem, hτ_in_nhd] with v hv hvd ⟨hm, hz, hd⟩ ht_in
    let γ_s : ℝ → ℝ × E := fun s => sol.solMap (0, x_of v) (I41.clampIcc a_t b_t (ha_neg.le.trans (hfl0.1.1.le.trans hb_gt.le)) s)
    have hfl_v := (K.flight_end hvd).1
    have heq_on := ode_unique_on_Icc (V := K.T.field) K.hU_open K.hfield_cd
      (le_min ht_in.1.le hfl_v.1.le)
      (fun s hs => ⟨trivial, hm (I41.clampIcc a_t b_t (ha_neg.le.trans (hfl0.1.1.le.trans hb_gt.le)) s)⟩)
      (fun s hs => ⟨trivial, (hfl_v.2.2.2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).1⟩)
      (fun s hs => by
        have hs_ab : s ∈ Icc a_t b_t := ⟨ha_neg.le.trans hs.1, (hs.2.trans (min_le_left _ _)).trans ht_in.2.le⟩
        have h1 := hd ⟨s, hs_ab⟩
        rw [show (sol.solMap (0, x_of v)) ⟨s, hs_ab⟩ = γ_s s from by
          dsimp only [γ_s]; rw [show I41.clampIcc a_t b_t (ha_neg.le.trans (hfl0.1.1.le.trans hb_gt.le)) s = ⟨s, hs_ab⟩ from
            Subtype.ext (I41.clampIcc_of_mem _ hs_ab)]] at h1
        exact h1.mono (fun u hu => ⟨ha_neg.le.trans hu.1, (hu.2.trans (min_le_left _ _)).trans ht_in.2.le⟩))
      (fun s hs => (hfl_v.2.2.2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).2.2.hasDerivWithinAt)
      (by
        change sol.solMap (0, x_of v) (I41.clampIcc a_t b_t (ha_neg.le.trans (hfl0.1.1.le.trans hb_gt.le)) 0) = K.γF v 0
        rw [show I41.clampIcc a_t b_t (ha_neg.le.trans (hfl0.1.1.le.trans hb_gt.le)) 0 = ⟨0, ha_neg.le, hfl0.1.1.le.trans hb_gt.le⟩ from
          Subtype.ext (I41.clampIcc_of_mem _ ⟨ha_neg.le, hfl0.1.1.le.trans hb_gt.le⟩), hz, hfl_v.2.1])
    have hθ_τloc : (γ_s (τ_loc v)).1 = 1 :=
      (hG_spec v hv 1 (by rw [← hΦθ_val]; exact mem_ball_self hδ_y)).2
    have hθ_mono : StrictMonoOn (fun s => (γ_s s).1) (Icc 0 (τ_loc v)) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 (τ_loc v))
        (fun s hs => by
          have hs_ab : s ∈ Icc a_t b_t := ⟨ha_neg.le.trans hs.1, hs.2.trans ht_in.2.le⟩
          have h1 := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt s (hd ⟨s, hs_ab⟩)
          exact h1.continuousWithinAt.mono (fun u hu => ⟨ha_neg.le.trans hu.1, hu.2.trans ht_in.2.le⟩))
        (fun s hs => by
          rw [interior_Icc] at hs
          have hs_ab : s ∈ Icc a_t b_t := ⟨ha_neg.le.trans hs.1.le, hs.2.le.trans ht_in.2.le⟩
          have h1 := ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivWithinAt s (hd ⟨s, hs_ab⟩)).hasDerivAt
            (Icc_mem_nhds (ha_neg.trans hs.1) (lt_of_lt_of_le hs.2 ht_in.2.le))
          change 0 < deriv (⇑(ContinuousLinearMap.fst ℝ ℝ E) ∘ γ_s) s
          rw [h1.deriv]
          exact K.hfield_pos _ (hm ⟨s, hs_ab⟩))
    rcases lt_trichotomy (τ_loc v) (K.τ v) with hlt | heq | hgt
    · have hpt := heq_on (τ_loc v) ⟨ht_in.1.le, le_min le_rfl hlt.le⟩
      have h1 : (K.γF v (τ_loc v)).1 = 1 := by rw [← hpt, hθ_τloc]
      have h2 := K.flight_strictMono hvd ⟨ht_in.1.le, hlt.le⟩ ⟨hfl_v.1.le, le_rfl⟩ hlt
      dsimp only at h2
      rw [h1, show (K.γF v (K.τ v)).1 = 1 from congrArg Prod.fst hfl_v.2.2.1] at h2
      exact absurd h2 (lt_irrefl 1)
    · exact heq
    · have hpt := heq_on (K.τ v) ⟨hfl_v.1.le, le_min hgt.le le_rfl⟩
      have h1 : (γ_s (K.τ v)).1 = 1 := by
        change ((sol.solMap (0, x_of v)) (I41.clampIcc a_t b_t _ (K.τ v))).1 = 1
        rw [hpt]; exact congrArg Prod.fst hfl_v.2.2.1
      have h2 := hθ_mono ⟨hfl_v.1.le, hgt.le⟩ ⟨ht_in.1.le, le_rfl⟩ hgt
      dsimp only at h2
      rw [h1, hθ_τloc] at h2
      exact absurd h2 (lt_irrefl 1)
  exact hτ_loc_cd.congr_of_eventuallyEq hτ_eq_ev.symm


section SuspHelpers

variable {Λ E : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d : Data Λ E} {μ₀ : Λ} {A : AdaptedLocalData d μ₀} {I : A.HeightInverseData}
  {G : InwardGraphData A I} {R₀ : ℝ} {S : OutwardSheetData A I G R₀}
  {O : OutwardCurveData A I G R₀ S} {μ : Λ} {ε : ℝ}

private lemma SuspCtx.dom_iv (K : SuspCtx A I G R₀ S O μ ε)
    {a : ℝ} (ha : a ∈ Icc (-1 / 4 : ℝ) (5 / 4)) {i : ℤ}
    (hi1 : -(O.m_out μ ε : ℤ) ≤ i) (hi2 : i ≤ (O.m_out μ ε : ℤ) - 2) :
    a + (i : ℝ) ∈ K.dom_v := by
  change -(O.m_out μ ε : ℝ) - 1 ≤ a + (i : ℝ) ∧ a + (i : ℝ) ≤ (O.m_out μ ε : ℝ)
  have h1 : -(O.m_out μ ε : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have h2 : (i : ℝ) ≤ (O.m_out μ ε : ℝ) - 2 := by exact_mod_cast hi2
  exact ⟨by linarith only [ha.1, h1], by linarith only [ha.2, h2]⟩

private lemma SuspCtx.dom_i (K : SuspCtx A I G R₀ S O μ ε)
    {a : ℝ} (ha : a ∈ Icc (-1 / 4 : ℝ) (5 / 4)) {i : ℤ}
    (hi1 : -(O.m_out μ ε : ℤ) + 1 ≤ i) (hi2 : i ≤ (O.m_out μ ε : ℤ) - 3) :
    a + (i : ℝ) ∈ Ioo (-(O.m_out μ ε : ℝ)) ((O.m_out μ ε : ℝ) - 1) := by
  have h1 : -(O.m_out μ ε : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hi1
  have h2 : (i : ℝ) ≤ (O.m_out μ ε : ℝ) - 3 := by exact_mod_cast hi2
  exact ⟨by linarith only [ha.1, h1], by linarith only [ha.2, h2]⟩

private lemma SuspCtx.dom_mid (K : SuspCtx A I G R₀ S O μ ε)
    {a : ℝ} (ha : a ∈ Icc (-1 / 4 : ℝ) (5 / 4)) : a ∈ K.dom_v := by
  have hM : (6 : ℝ) ≤ (O.m_out μ ε : ℝ) := by exact_mod_cast K.hM_ge
  change -(O.m_out μ ε : ℝ) - 1 ≤ a ∧ a ≤ (O.m_out μ ε : ℝ)
  exact ⟨by linarith only [ha.1, hM], by linarith only [ha.2, hM]⟩

private lemma SuspCtx.buf_lo (K : SuspCtx A I G R₀ S O μ ε)
    {a : ℝ} (ha : a ∈ Icc (-1 / 4 : ℝ) (5 / 4)) :
    K.Thit a (-(O.m_out μ ε : ℤ)) < K.Thit a (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2 := by
  have hM := K.hM_ge
  have hdl : a + ((-(O.m_out μ ε : ℤ) : ℤ) : ℝ) ∈ K.dom_v := K.dom_iv ha le_rfl (by omega)
  have hts := K.Thit_succ a (-(O.m_out μ ε : ℤ))
  linarith only [hts, (K.flight_end hdl).2.1, K.hτ_min]

private lemma SuspCtx.buf_hi (K : SuspCtx A I G R₀ S O μ ε)
    {a : ℝ} (ha : a ∈ Icc (-1 / 4 : ℝ) (5 / 4)) :
    K.Thit a ((O.m_out μ ε : ℤ) - 2) + K.τ_min / 2 < K.Thit a ((O.m_out μ ε : ℤ) - 1) := by
  have hM := K.hM_ge
  have hdr : a + (((O.m_out μ ε : ℤ) - 2 : ℤ) : ℝ) ∈ K.dom_v := K.dom_iv ha (by omega) le_rfl
  have hts := K.Thit_succ a ((O.m_out μ ε : ℤ) - 2)
  rw [show (O.m_out μ ε : ℤ) - 2 + 1 = (O.m_out μ ε : ℤ) - 1 by ring] at hts
  linarith only [hts, (K.flight_end hdr).2.1, K.hτ_min]

private lemma SuspCtx.Thit_cd (K : SuspCtx A I G R₀ S O μ ε)
    {j : ℤ} (hj1 : -(O.m_out μ ε : ℤ) + 1 ≤ j) (hj2 : j ≤ (O.m_out μ ε : ℤ) - 2)
    {a : ℝ} (ha : a ∈ Icc (-1 / 4 : ℝ) (5 / 4)) :
    ContDiffAt ℝ 1 (fun x => K.Thit x j) a := by
  dsimp only [SuspCtx.Thit]
  split_ifs with h0
  · refine ContDiffAt.sum fun i hi => ?_
    have hi_lt : i < j.toNat := Finset.mem_range.mp hi
    exact ((K.τ_cd (K.dom_i ha (i := (i : ℤ)) (by omega) (by omega))).comp a
      (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)
  · refine (ContDiffAt.sum fun i hi => ?_).neg
    have hi_lt : i < (-j).toNat := Finset.mem_range.mp hi
    have heq_f : (fun x => K.τ (x - 1 - (i : ℝ))) = fun x => K.τ (x + ((-1 - (i : ℤ)) : ℝ)) :=
      funext fun x => by congr 1; push_cast; ring
    rw [heq_f]
    exact ((K.τ_cd (K.dom_i ha (i := -1 - (i : ℤ)) (by omega) (by omega))).comp a
      (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)

private lemma SuspCtx.orb_cd (K : SuspCtx A I G R₀ S O μ ε) {a₀ σ₀ : ℝ}
    (ha₀ : a₀ ∈ Ioo (-1 / 4 : ℝ) (5 / 4))
    (hσ₀ : σ₀ ∈ Ioo (K.Thit a₀ (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2)
      (K.Thit a₀ ((O.m_out μ ε : ℤ) - 2) + K.τ_min / 2)) :
    ContDiffAt ℝ 1 (Function.uncurry K.orb) (a₀, σ₀) := by
  set a_t := K.Thit a₀ (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2
  set b_t := K.Thit a₀ ((O.m_out μ ε : ℤ) - 2) + K.τ_min / 2
  have hM := K.hM_ge
  have ha₀_cc : a₀ ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨ha₀.1.le, ha₀.2.le⟩
  have ha_neg : a_t < 0 := by
    have hm := K.Thit_strictMono (a := a₀) (j₁ := -(O.m_out μ ε : ℤ) + 1) (j₂ := 0)
      (fun i hi1 hi2 => K.dom_iv ha₀_cc (by omega) (by omega)) (by omega)
    rw [K.Thit_zero] at hm
    have hpos : (0 : ℝ) < ((0 - (-(O.m_out μ ε : ℤ) + 1) : ℤ) : ℝ) * K.τ_min :=
      mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < 0 - (-(O.m_out μ ε : ℤ) + 1))) K.hτ_min
    dsimp only [a_t]; linarith only [hm, hpos, K.hτ_min]
  have hb_pos : 0 < b_t := by
    have hm := K.Thit_strictMono (a := a₀) (j₁ := 0) (j₂ := (O.m_out μ ε : ℤ) - 2)
      (fun i hi1 hi2 => K.dom_iv ha₀_cc (by omega) (by omega)) (by omega)
    rw [K.Thit_zero] at hm
    have hpos : (0 : ℝ) < (((O.m_out μ ε : ℤ) - 2 - 0 : ℤ) : ℝ) * K.τ_min :=
      mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < (O.m_out μ ε : ℤ) - 2 - 0)) K.hτ_min
    dsimp only [b_t]; linarith only [hm, hpos, K.hτ_min]
  have hab : a_t ≤ b_t := ha_neg.le.trans hb_pos.le
  have hsub0 : Icc a_t b_t ⊆ Icc (K.Thit a₀ (-(O.m_out μ ε : ℤ))) (K.Thit a₀ ((O.m_out μ ε : ℤ) - 1)) :=
    fun s hs => ⟨(K.buf_lo ha₀_cc).le.trans hs.1, hs.2.trans (K.buf_hi ha₀_cc).le⟩
  have hode0 := K.orb_in_U_and_deriv ha₀_cc
  have hdom0 : a₀ ∈ K.dom_v := K.dom_mid ha₀_cc
  have hu₀_zero : K.orb a₀ 0 = (0, (A.a μ).s.embed ε (O.γ_ext μ ε a₀)) := by
    have h1 := K.orb_eq_on ha₀_cc (j := 0) (by omega) (by omega)
      ⟨by rw [K.Thit_zero], by rw [K.Thit_succ, K.Thit_zero, zero_add, Int.cast_zero, add_zero]; exact (K.flight_end hdom0).1.1.le⟩
    rw [h1, K.Thit_zero, sub_zero, deckZ_zero, Int.cast_zero, add_zero, (K.flight_end hdom0).1.2.1]
  have hf_cd : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × E) => K.T.field q.2) ((univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ K.T.region)) :=
    K.hfield_cd.comp contDiffOn_snd (fun _ hq => hq.2)
  obtain ⟨sol⟩ := I41.exists_parametricODESolution (a := a_t) (b := b_t) (Λ := ℝ) (E := ℝ × E)
    (lam₀ := (0 : ℝ)) (x₀ := (0, (A.a μ).s.embed ε (O.γ_ext μ ε a₀)))
    ha_neg.le hb_pos.le (isOpen_univ.prod K.hU_open) hf_cd
    (fun t ht => ⟨trivial, trivial, (hode0 t (hsub0 ht)).1⟩) hu₀_zero (fun t ht => (hode0 t (hsub0 ht)).2.mono hsub0)
  have hjoint := I41.parametricODESolution_joint_contDiffAt
    (lam₀ := (0 : ℝ)) (x₀ := (0, (A.a μ).s.embed ε (O.γ_ext μ ε a₀)))
    ha_neg hb_pos (isOpen_univ.prod K.hU_open) hf_cd
    (fun t ht => ⟨trivial, trivial, (hode0 t (hsub0 ht)).1⟩) hu₀_zero (fun t ht => (hode0 t (hsub0 ht)).2.mono hsub0) sol hσ₀
  let x_of : ℝ → ℝ × E := fun a => (0, (A.a μ).s.embed ε (O.γ_ext μ ε a))
  have hx_cd : ContDiffAt ℝ 1 x_of a₀ :=
    contDiffAt_const.prodMk ((K.hexact.2.2.2.2.1 _ (K.hexact.2.2.1 (K.dom_v_box hdom0))).2.1.comp a₀
      (O.hγ_cd μ K.hμ ε K.hε a₀ ⟨hdom0.1, by linarith only [hdom0.2]⟩).1)
  let F_orb : Plane → ℝ × E := fun q =>
    sol.solMap (0, x_of q.1) (I41.clampIcc a_t b_t hab q.2)
  have hF_cd : ContDiffAt ℝ 1 F_orb (a₀, σ₀) := by
    let g_in : Plane → ℝ × ℝ × (ℝ × E) := fun q => (q.2, (0, x_of q.1))
    have hx_q : ContDiffAt ℝ 1 (fun q : Plane => x_of q.1) (a₀, σ₀) :=
      ContDiffAt.comp (g := x_of) (f := Prod.fst) (a₀, σ₀) hx_cd contDiffAt_fst
    have hg_in : ContDiffAt ℝ 1 g_in (a₀, σ₀) :=
      contDiffAt_snd.prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk hx_q)
    exact (hjoint.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (a₀, σ₀) hg_in
  have hlo_c : ContinuousAt (fun a => K.Thit a (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2) a₀ :=
    (K.Thit_cd le_rfl (by omega) ha₀_cc).continuousAt.sub continuousAt_const
  have hhi_c : ContinuousAt (fun a => K.Thit a ((O.m_out μ ε : ℤ) - 2) + K.τ_min / 2) a₀ :=
    (K.Thit_cd (by omega) le_rfl ha₀_cc).continuousAt.add continuousAt_const
  have hev_a : ∀ᶠ a in 𝓝 a₀,
      (∀ t : Icc a_t b_t, (sol.solMap (0, x_of a) t).2 ∈ K.T.region) ∧
      sol.solMap (0, x_of a) ⟨0, ha_neg.le, hb_pos.le⟩ = x_of a ∧
      (∀ t : Icc a_t b_t, HasDerivWithinAt (fun s => sol.solMap (0, x_of a) (I41.clampIcc a_t b_t hab s))
        (K.T.field (sol.solMap (0, x_of a) t)) (Icc a_t b_t) t) := by
    have hcont_p : ContinuousAt (fun a : ℝ => ((0 : ℝ), x_of a)) a₀ := continuousAt_const.prodMk hx_cd.continuousAt
    filter_upwards [hcont_p.eventually sol.solMap_mem,
      hcont_p.eventually sol.solMap_zero,
      hcont_p.eventually sol.solMap_derivWithin] with a hm hz hd
    exact ⟨fun t => (hm t).2.2, hz ha_neg.le hb_pos.le, hd hab⟩
  have heq_ev : F_orb =ᶠ[𝓝 (a₀, σ₀)] Function.uncurry K.orb := by
    have h1 : ∀ᶠ q : Plane in 𝓝 (a₀, σ₀), q.1 ∈ Ioo (-1 / 4 : ℝ) (5 / 4) :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ha₀)
    have h2 : ∀ᶠ q : Plane in 𝓝 (a₀, σ₀), max a_t (K.Thit q.1 (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2) < q.2 :=
      ((continuousAt_const.max (hlo_c.comp (f := Prod.fst) continuous_fst.continuousAt)).sub continuous_snd.continuousAt).eventually
        (isOpen_Iio.mem_nhds (mem_Iio.mpr (sub_neg.mpr (max_lt hσ₀.1 hσ₀.1)))) |>.mono fun _ h => sub_neg.mp h
    have h3 : ∀ᶠ q : Plane in 𝓝 (a₀, σ₀), q.2 < min b_t (K.Thit q.1 ((O.m_out μ ε : ℤ) - 2) + K.τ_min / 2) :=
      (continuous_snd.continuousAt.sub (continuousAt_const.min (hhi_c.comp (f := Prod.fst) continuous_fst.continuousAt))).eventually
        (isOpen_Iio.mem_nhds (mem_Iio.mpr (sub_neg.mpr (lt_min hσ₀.2 hσ₀.2)))) |>.mono fun _ h => sub_neg.mp h
    have h4 : ∀ᶠ q : Plane in 𝓝 (a₀, σ₀),
        (∀ t : Icc a_t b_t, (sol.solMap (0, x_of q.1) t).2 ∈ K.T.region) ∧
        sol.solMap (0, x_of q.1) ⟨0, ha_neg.le, hb_pos.le⟩ = x_of q.1 ∧
        (∀ t : Icc a_t b_t, HasDerivWithinAt (fun s => sol.solMap (0, x_of q.1) (I41.clampIcc a_t b_t hab s))
          (K.T.field (sol.solMap (0, x_of q.1) t)) (Icc a_t b_t) t) :=
      (continuous_fst.continuousAt (x := (a₀, σ₀))).eventually hev_a
    filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 ⟨hm, hz, hd⟩
    have hq1_cc : q.1 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨hq1.1.le, hq1.2.le⟩
    have hdom_q : q.1 ∈ K.dom_v := K.dom_mid hq1_cc
    have hq_ode := K.orb_in_U_and_deriv hq1_cc
    have hq_0 : K.orb q.1 0 = x_of q.1 := by
      have hh := K.orb_eq_on hq1_cc (j := 0) (by omega) (by omega)
        ⟨by rw [K.Thit_zero], by rw [K.Thit_succ, K.Thit_zero, zero_add, Int.cast_zero, add_zero]; exact (K.flight_end hdom_q).1.1.le⟩
      rw [hh, K.Thit_zero, sub_zero, deckZ_zero, Int.cast_zero, add_zero, (K.flight_end hdom_q).1.2.1]
    have h0_in_q : 0 ∈ Icc (K.Thit q.1 (-(O.m_out μ ε : ℤ))) (K.Thit q.1 ((O.m_out μ ε : ℤ) - 1)) := by
      have hm1 := K.Thit_strictMono (a := q.1) (j₁ := -(O.m_out μ ε : ℤ)) (j₂ := 0)
        (fun i hi1 hi2 => K.dom_iv hq1_cc (by omega) (by omega)) (by omega)
      have hm2 := K.Thit_strictMono (a := q.1) (j₁ := 0) (j₂ := (O.m_out μ ε : ℤ) - 1)
        (fun i hi1 hi2 => K.dom_iv hq1_cc (by omega) (by omega)) (by omega)
      rw [K.Thit_zero] at hm1 hm2
      have hp1 : (0 : ℝ) < ((0 - -(O.m_out μ ε : ℤ) : ℤ) : ℝ) * K.τ_min :=
        mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < 0 - -(O.m_out μ ε : ℤ))) K.hτ_min
      have hp2 : (0 : ℝ) < (((O.m_out μ ε : ℤ) - 1 - 0 : ℤ) : ℝ) * K.τ_min :=
        mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < (O.m_out μ ε : ℤ) - 1 - 0)) K.hτ_min
      exact ⟨by linarith only [hm1, hp1], by linarith only [hm2, hp2]⟩
    have hq_lo_le : K.Thit q.1 (-(O.m_out μ ε : ℤ)) ≤ K.Thit q.1 (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2 := (K.buf_lo hq1_cc).le
    have hq_hi_le : K.Thit q.1 ((O.m_out μ ε : ℤ) - 2) + K.τ_min / 2 ≤ K.Thit q.1 ((O.m_out μ ε : ℤ) - 1) := (K.buf_hi hq1_cc).le
    by_cases hpos : 0 ≤ q.2
    · have hb_le : q.2 ≤ min b_t (K.Thit q.1 ((O.m_out μ ε : ℤ) - 1)) :=
        le_min (hq3.le.trans (min_le_left _ _)) ((hq3.le.trans (min_le_right _ _)).trans hq_hi_le)
      exact ode_unique_on_Icc (V := K.T.field) K.hU_open K.hfield_cd hpos
        (fun s _ => ⟨trivial, hm (I41.clampIcc a_t b_t hab s)⟩)
        (fun s hs => ⟨trivial, (hq_ode s ⟨h0_in_q.1.trans hs.1, hs.2.trans (hb_le.trans (min_le_right _ _))⟩).1⟩)
        (fun s hs => by
          have hs_ab : s ∈ Icc a_t b_t := ⟨ha_neg.le.trans hs.1, hs.2.trans (hb_le.trans (min_le_left _ _))⟩
          have hh := hd ⟨s, hs_ab⟩
          rw [show (sol.solMap (0, x_of q.1)) ⟨s, hs_ab⟩ = F_orb (q.1, s) from by
            dsimp only [F_orb]; rw [show I41.clampIcc a_t b_t hab s = ⟨s, hs_ab⟩ from Subtype.ext (I41.clampIcc_of_mem _ hs_ab)]] at hh
          exact hh.mono fun u hu => ⟨ha_neg.le.trans hu.1, hu.2.trans (hb_le.trans (min_le_left _ _))⟩)
        (fun s hs => (hq_ode s ⟨h0_in_q.1.trans hs.1, hs.2.trans (hb_le.trans (min_le_right _ _))⟩).2.mono
          fun u hu => ⟨h0_in_q.1.trans hu.1, hu.2.trans (hb_le.trans (min_le_right _ _))⟩)
        (by
          dsimp only [F_orb]
          rw [show I41.clampIcc a_t b_t hab 0 = ⟨0, ha_neg.le, hb_pos.le⟩ from
            Subtype.ext (I41.clampIcc_of_mem _ ⟨ha_neg.le, hb_pos.le⟩), hz, hq_0])
        q.2 ⟨hpos, le_rfl⟩
    · have hneg : q.2 ≤ 0 := le_of_not_ge hpos
      have ha_le : max a_t (K.Thit q.1 (-(O.m_out μ ε : ℤ))) ≤ q.2 :=
        max_le ((le_max_left _ _).trans hq2.le) (hq_lo_le.trans ((le_max_right _ _).trans hq2.le))
      exact ode_unique_on_Icc_right (V := K.T.field) K.hU_open K.hfield_cd hneg
        (fun s _ => ⟨trivial, hm (I41.clampIcc a_t b_t hab s)⟩)
        (fun s hs => ⟨trivial, (hq_ode s ⟨(le_max_right _ _).trans (ha_le.trans hs.1), hs.2.trans h0_in_q.2⟩).1⟩)
        (fun s hs => by
          have hs_ab : s ∈ Icc a_t b_t := ⟨(le_max_left _ _).trans (ha_le.trans hs.1), hs.2.trans hb_pos.le⟩
          have hh := hd ⟨s, hs_ab⟩
          rw [show (sol.solMap (0, x_of q.1)) ⟨s, hs_ab⟩ = F_orb (q.1, s) from by
            dsimp only [F_orb]; rw [show I41.clampIcc a_t b_t hab s = ⟨s, hs_ab⟩ from Subtype.ext (I41.clampIcc_of_mem _ hs_ab)]] at hh
          exact hh.mono fun u hu => ⟨(le_max_left _ _).trans (ha_le.trans hu.1), hu.2.trans hb_pos.le⟩)
        (fun s hs => (hq_ode s ⟨(le_max_right _ _).trans (ha_le.trans hs.1), hs.2.trans h0_in_q.2⟩).2.mono
          fun u hu => ⟨(le_max_right _ _).trans (ha_le.trans hu.1), hu.2.trans h0_in_q.2⟩)
        (by
          dsimp only [F_orb]
          rw [show I41.clampIcc a_t b_t hab 0 = ⟨0, ha_neg.le, hb_pos.le⟩ from
            Subtype.ext (I41.clampIcc_of_mem _ ⟨ha_neg.le, hb_pos.le⟩), hz, hq_0])
        q.2 ⟨le_rfl, hneg⟩
  exact hF_cd.congr_of_eventuallyEq heq_ev.symm

/-! ### 5. Modular construction and verification of `K.strip` -/

private def SuspCtx.gJ (_K : SuspCtx A I G R₀ S O μ ε) (j : ℤ) (a : ℝ) : ℝ :=
  _K.Thit a j - χBlend a * _K.τ (a + (j - 1 : ℝ))

private def SuspCtx.gJ_ext (K : SuspCtx A I G R₀ S O μ ε) (j : ℤ) (a : ℝ) : ℝ :=
  if 0 ≤ a then K.gJ j a else K.gJ j (a + 1) + K.τ a

private def SuspCtx.jL (_K : SuspCtx A I G R₀ S O μ ε) : ℤ := -(O.m_out μ ε : ℤ) + 2
private def SuspCtx.jR (_K : SuspCtx A I G R₀ S O μ ε) : ℤ := (O.m_out μ ε : ℤ) - 2
private def SuspCtx.gL (K : SuspCtx A I G R₀ S O μ ε) (a : ℝ) : ℝ := K.gJ K.jL a
private def SuspCtx.gR (K : SuspCtx A I G R₀ S O μ ε) (a : ℝ) : ℝ := K.gJ K.jR a
private def SuspCtx.D (K : SuspCtx A I G R₀ S O μ ε) (a : ℝ) : ℝ := K.gR a - K.gL a
private def SuspCtx.gL_ext (K : SuspCtx A I G R₀ S O μ ε) (a : ℝ) : ℝ := K.gJ_ext K.jL a
private def SuspCtx.gR_ext (K : SuspCtx A I G R₀ S O μ ε) (a : ℝ) : ℝ := K.gJ_ext K.jR a

private def SuspCtx.strip (K : SuspCtx A I G R₀ S O μ ε) : Strip E := {
  duration := fun a => K.D (a - (⌊a⌋ : ℝ))
  path := fun q =>
    let m := ⌊q.1⌋
    let a0 := q.1 - (m : ℝ)
    deckZ K.T (-m) (K.orb a0 (K.gL a0 + q.2 * K.D a0))
}

private lemma SuspCtx.gJ_cd (K : SuspCtx A I G R₀ S O μ ε)
    {j : ℤ} (hj1 : -(O.m_out μ ε : ℤ) + 2 ≤ j) (hj2 : j ≤ (O.m_out μ ε : ℤ) - 2)
    {a : ℝ} (ha : a ∈ Icc (-1 / 4 : ℝ) (5 / 4)) :
    ContDiffAt ℝ 1 (K.gJ j) a := by
  have hχ := χBlend_props
  exact (K.Thit_cd (by omega) hj2 ha).sub
    ((hχ.2.2.2.2.2.of_le (by simp)).contDiffAt.mul
      ((K.τ_cd (K.dom_i ha (i := j - 1) (by omega) (by omega))).comp a
        (contDiffAt_id.add contDiffAt_const) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun x => by change K.τ (x + (j - 1 : ℝ)) = K.τ (x + ((j - 1 : ℤ) : ℝ)); congr 1; push_cast; ring)))

private lemma SuspCtx.gJ_match (K : SuspCtx A I G R₀ S O μ ε) (j : ℤ) :
    K.gJ j 1 + K.τ 0 = K.gJ j 0 := by
  have hχ := χBlend_props
  dsimp only [SuspCtx.gJ]
  rw [hχ.1, hχ.2.1, zero_mul, one_mul, sub_zero]
  have hs := K.Thit_shift 0 j; rw [zero_add] at hs
  have h1 := K.Thit_succ 0 j
  rw [show (1 : ℝ) + (j - 1 : ℝ) = (0 : ℝ) + (j : ℝ) by push_cast; ring]
  linarith only [hs, h1]

private lemma SuspCtx.gJ_deriv_match (K : SuspCtx A I G R₀ S O μ ε)
    {j : ℤ} (hj1 : -(O.m_out μ ε : ℤ) + 2 ≤ j) (hj2 : j ≤ (O.m_out μ ε : ℤ) - 2) :
    deriv (fun a => K.gJ j (a + 1) + K.τ a) 0 = deriv (K.gJ j) 0 := by
  have hχ := χBlend_props
  have h01 : (0 : ℝ) ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by norm_num, by norm_num⟩
  have hτ_dj : DifferentiableAt ℝ (fun a => K.τ (a + (j : ℝ))) 0 := by
    have h1 : -(O.m_out μ ε : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hj1
    have h2 : (j : ℝ) ≤ (O.m_out μ ε : ℝ) - 2 := by exact_mod_cast hj2
    exact ((K.τ_cd (v₀ := 0 + (j : ℝ)) ⟨by linarith only [h1], by linarith only [h2]⟩).differentiableAt (by norm_num)).comp 0
      (differentiableAt_id.add_const _)
  have hτ_dj1 : DifferentiableAt ℝ (fun a => K.τ (a + (j - 1 : ℝ))) 0 := by
    have h1 : -(O.m_out μ ε : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hj1
    have h2 : (j : ℝ) ≤ (O.m_out μ ε : ℝ) - 2 := by exact_mod_cast hj2
    exact ((K.τ_cd (v₀ := 0 + (j - 1 : ℝ)) ⟨by linarith only [h1], by linarith only [h2]⟩).differentiableAt (by norm_num)).comp 0
      (differentiableAt_id.add_const _)
  have hTh_d0 : DifferentiableAt ℝ (fun a => K.Thit a j) 0 :=
    (K.Thit_cd (by omega) hj2 h01).differentiableAt (by norm_num)
  have hprod_d0 : HasDerivAt (fun a => χBlend a * K.τ (a + (j - 1 : ℝ))) 0 0 := by
    have hdχ : HasDerivAt χBlend 0 0 := by
      have h := (hχ.2.2.2.2.2.differentiable (by simp) 0).hasDerivAt
      rwa [hχ.2.2.1] at h
    exact (hdχ.mul hτ_dj1.hasDerivAt).congr_deriv (by rw [hχ.1]; ring)
  have hprod_d1 : HasDerivAt (fun a => χBlend (a + 1) * K.τ (a + 1 + (j - 1 : ℝ))) (deriv (fun a => K.τ (a + (j : ℝ))) 0) 0 := by
    have hdχ : HasDerivAt (fun a => χBlend (a + 1)) 0 0 := by
      have h1 : HasDerivAt χBlend 0 1 := by
        have h := (hχ.2.2.2.2.2.differentiable (by simp) 1).hasDerivAt
        rwa [hχ.2.2.2.1] at h
      have hadd : HasDerivAt (fun a : ℝ => a + 1) 1 0 := (hasDerivAt_id' (0 : ℝ)).add_const (1 : ℝ)
      have h1' : HasDerivAt χBlend 0 (0 + 1) := by simpa only [zero_add] using h1
      have hc : HasDerivAt (fun a : ℝ => χBlend (a + 1)) (0 * 1) 0 :=
        (h1'.comp (0 : ℝ) hadd).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      exact hc.congr_deriv (by ring)
    have heq_f : (fun a => χBlend (a + 1) * K.τ (a + 1 + (j - 1 : ℝ))) =
        fun a => χBlend (a + 1) * K.τ (a + (j : ℝ)) :=
      funext fun a => by congr 2; push_cast; ring
    rw [heq_f]
    exact (hdχ.mul hτ_dj.hasDerivAt).congr_deriv (by simp [hχ.2.1])
  have h_eq_L : (fun a => K.gJ j (a + 1) + K.τ a) =
      fun a => K.Thit a j + K.τ (a + (j : ℝ)) - χBlend (a + 1) * K.τ (a + 1 + (j - 1 : ℝ)) :=
    funext fun a => by
      dsimp only [SuspCtx.gJ]
      have hs := K.Thit_shift a j
      have h1 := K.Thit_succ a j
      linarith only [hs, h1]
  rw [h_eq_L]
  have hd_L : HasDerivAt (fun a => K.Thit a j + K.τ (a + (j : ℝ)) - χBlend (a + 1) * K.τ (a + 1 + (j - 1 : ℝ)))
      (deriv (fun a => K.Thit a j) 0 + deriv (fun a => K.τ (a + (j : ℝ))) 0 - deriv (fun a => K.τ (a + (j : ℝ))) 0) 0 :=
    ((hTh_d0.hasDerivAt.add hτ_dj.hasDerivAt).sub hprod_d1).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hd_R : HasDerivAt (K.gJ j) (deriv (fun a => K.Thit a j) 0 - 0) 0 :=
    (hTh_d0.hasDerivAt.sub hprod_d0).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  rw [hd_L.deriv, hd_R.deriv]; ring

private lemma SuspCtx.gJ_ext_cd0 (K : SuspCtx A I G R₀ S O μ ε)
    {j : ℤ} (hj1 : -(O.m_out μ ε : ℤ) + 2 ≤ j) (hj2 : j ≤ (O.m_out μ ε : ℤ) - 2) :
    ContDiffAt ℝ 1 (K.gJ_ext j) 0 := by
  have hM : (6 : ℝ) ≤ (O.m_out μ ε : ℝ) := by exact_mod_cast K.hM_ge
  have hτ_cd0 : ContDiffAt ℝ 1 K.τ 0 := K.τ_cd ⟨by linarith only [hM], by linarith only [hM]⟩
  have hcont : ContinuousAt (K.gJ_ext j) 0 := by
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · have hl : Tendsto (fun a => K.gJ j (a + 1) + K.τ a) (𝓝[<] 0) (𝓝 (K.gJ_ext j 0)) := by
        rw [show K.gJ_ext j 0 = K.gJ j 1 + K.τ 0 by simp [SuspCtx.gJ_ext, K.gJ_match j]]
        have hc1 : ContinuousAt (fun a : ℝ => K.gJ j (a + 1)) 0 :=
          ContinuousAt.comp (g := K.gJ j) (f := fun a : ℝ => a + 1)
            (by simpa only [zero_add] using (K.gJ_cd hj1 hj2 ⟨by norm_num, by norm_num⟩).continuousAt)
            (continuous_id.add continuous_const).continuousAt
        have hc : Tendsto (fun a : ℝ => K.gJ j (a + 1) + K.τ a) (𝓝 0) (𝓝 (K.gJ j 1 + K.τ 0)) := by
          simpa only [zero_add] using hc1.tendsto.add hτ_cd0.continuousAt.tendsto
        exact hc.mono_left nhdsWithin_le_nhds
      exact hl.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 / 4 : ℝ) < 0)) fun a ha => by
        simp [SuspCtx.gJ_ext, not_le_of_gt ha.2])
    · have hr : Tendsto (K.gJ j) (𝓝[>] 0) (𝓝 (K.gJ_ext j 0)) := by
        simp only [SuspCtx.gJ_ext, le_refl, ↓reduceIte]
        exact (K.gJ_cd hj1 hj2 ⟨by norm_num, by norm_num⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact hr.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) fun a ha => by
        simp [SuspCtx.gJ_ext, ha.1.le])
  have hcd_p : ∀ t ∈ Ioo (0 : ℝ) (1 / 4), ContDiffAt ℝ 1 (K.gJ_ext j) t := fun t ht =>
    (K.gJ_cd hj1 hj2 ⟨by linarith only [ht.1], by linarith only [ht.2]⟩).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun a ha => by simp [SuspCtx.gJ_ext, ha.1.le])
  have hcd_n : ∀ t ∈ Ioo (-1 / 4 : ℝ) 0, ContDiffAt ℝ 1 (K.gJ_ext j) t := fun t ht =>
    (((K.gJ_cd hj1 hj2 (a := t + 1) ⟨by linarith only [ht.1], by linarith only [ht.2]⟩).comp t
      (contDiffAt_id.add contDiffAt_const)).add
      (K.τ_cd ⟨by linarith only [ht.1, hM], by linarith only [ht.2, hM]⟩)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun a ha => by simp [SuspCtx.gJ_ext, not_le_of_gt ha.2])
  have hlim : Tendsto (deriv (K.gJ_ext j)) (𝓝[≠] 0) (𝓝 (deriv (K.gJ j) 0)) := by
    rw [show 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 by rw [← nhdsWithin_union, Iio_union_Ioi], tendsto_sup]
    constructor
    · have hcd_L : ContDiffAt ℝ 1 (fun a => K.gJ j (a + 1) + K.τ a) 0 :=
        ((K.gJ_cd hj1 hj2 (a := 0 + 1) ⟨by norm_num, by norm_num⟩).comp (f := fun a : ℝ => a + 1) 0
          (contDiffAt_id.add contDiffAt_const)).add hτ_cd0
      have hdc : ContinuousAt (deriv (fun a => K.gJ j (a + 1) + K.τ a)) 0 := by
        have := (hcd_L.fderiv_right (m := 0) (by norm_num)).continuousAt
        exact ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.continuousAt.comp this).congr
          (Eventually.of_forall fun _ => by simp)
      have hl := hdc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
      rw [K.gJ_deriv_match hj1 hj2] at hl
      exact hl.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 / 4 : ℝ) < 0)) fun a ha =>
        (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ha) fun x hx => by
          simp [SuspCtx.gJ_ext, not_le_of_gt hx.2])).symm)
    · have hdc : ContinuousAt (deriv (K.gJ j)) 0 := by
        have := ((K.gJ_cd hj1 hj2 (a := (0 : ℝ)) ⟨by norm_num, by norm_num⟩).fderiv_right (m := 0) (by norm_num)).continuousAt
        exact ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.continuousAt.comp this).congr
          (Eventually.of_forall fun _ => by simp)
      exact (hdc.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) fun a ha =>
          (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ha) fun x hx => by
            simp [SuspCtx.gJ_ext, hx.1.le])).symm)
  exact (contDiffAt_one_glue_zero_real (by norm_num : (0 : ℝ) < 1 / 4) hcont hcd_p
    (fun t ht => hcd_n t ⟨by linarith only [ht.1], ht.2⟩) hlim).2

private lemma SuspCtx.gJ_range (K : SuspCtx A I G R₀ S O μ ε)
    {j : ℤ} (hj1 : -(O.m_out μ ε : ℤ) + 2 ≤ j) (hj2 : j ≤ (O.m_out μ ε : ℤ) - 2)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    K.gJ j a ∈ Icc (K.Thit a (j - 1)) (K.Thit a j) := by
  have ha_w : a ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  have hτp : 0 ≤ K.τ (a + (j - 1 : ℝ)) := by
    rw [show a + (j - 1 : ℝ) = a + ((j - 1 : ℤ) : ℝ) by push_cast; ring]
    exact K.hτ_min.le.trans (K.flight_end (K.dom_iv ha_w (by omega) (by omega))).2.1
  have hts := K.Thit_succ a (j - 1)
  rw [show j - 1 + 1 = j by ring] at hts
  have : K.τ (a + ((j - 1 : ℤ) : ℝ)) = K.τ (a + (j - 1 : ℝ)) := by congr 1; push_cast; ring
  rw [this] at hts
  have hχb := χBlend_props.2.2.2.2.1 a ha
  dsimp only [SuspCtx.gJ]
  exact ⟨by nlinarith only [hts, hχb.2, hτp], by nlinarith only [hχb.1, hτp]⟩

private lemma SuspCtx.gJ_one (K : SuspCtx A I G R₀ S O μ ε) (j : ℤ) :
    K.gJ j 1 = K.Thit 1 (j - 1) := by
  dsimp only [SuspCtx.gJ]; rw [χBlend_props.2.1, one_mul]
  have hts := K.Thit_succ 1 (j - 1); rw [show j - 1 + 1 = j by ring] at hts
  rw [show (1 : ℝ) + (j - 1 : ℝ) = (1 : ℝ) + ((j - 1 : ℤ) : ℝ) by push_cast; ring]
  linarith only [hts]

private lemma SuspCtx.D_pos (K : SuspCtx A I G R₀ S O μ ε) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 < K.D a := by
  have hM := K.hM_ge
  have ha_w : a ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  have hL := (K.gJ_range (j := K.jL) (by dsimp [SuspCtx.jL]; omega) (by dsimp [SuspCtx.jL]; omega) ha).2
  have hR := (K.gJ_range (j := K.jR) (by dsimp [SuspCtx.jR]; omega) (by dsimp [SuspCtx.jR]; omega) ha).1
  have hm := K.Thit_strictMono (a := a) (j₁ := K.jL) (j₂ := K.jR - 1)
    (fun i hi1 hi2 => K.dom_iv ha_w (by dsimp [SuspCtx.jL, SuspCtx.jR] at *; omega) (by dsimp [SuspCtx.jL, SuspCtx.jR] at *; omega))
    (by dsimp [SuspCtx.jL, SuspCtx.jR]; omega)
  have hpos : (0 : ℝ) < ((K.jR - 1 - K.jL : ℤ) : ℝ) * K.τ_min :=
    mul_pos (by exact_mod_cast (by dsimp [SuspCtx.jL, SuspCtx.jR]; omega : (0 : ℤ) < K.jR - 1 - K.jL)) K.hτ_min
  dsimp only [SuspCtx.D, SuspCtx.gL, SuspCtx.gR]; linarith only [hL, hR, hm, hpos]

private lemma SuspCtx.σ_in_buf (K : SuspCtx A I G R₀ S O μ ε)
    {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    K.gL a + t * K.D a ∈ Ioo (K.Thit a (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2)
      (K.Thit a ((O.m_out μ ε : ℤ) - 2) + K.τ_min / 2) := by
  have hM := K.hM_ge
  have hL := (K.gJ_range (j := K.jL) (by dsimp [SuspCtx.jL]; omega) (by dsimp [SuspCtx.jL]; omega) ha).1
  have hR := (K.gJ_range (j := K.jR) (by dsimp [SuspCtx.jR]; omega) (by dsimp [SuspCtx.jR]; omega) ha).2
  have hD := K.D_pos ha
  dsimp only [SuspCtx.gL, SuspCtx.gR, SuspCtx.D, SuspCtx.jL, SuspCtx.jR] at hL hR hD ⊢
  rw [show -(O.m_out μ ε : ℤ) + 2 - 1 = -(O.m_out μ ε : ℤ) + 1 by ring] at hL
  exact ⟨by nlinarith only [K.hτ_min, hL, ht.1, hD], by nlinarith only [K.hτ_min, hR, ht.2, hD]⟩

private lemma SuspCtx.strip_local_near (K : SuspCtx A I G R₀ S O μ ε) {q : Plane} (hq : q ∈ band) :
    let m : ℤ := ⌊q.1⌋
    let σ_n : Plane → ℝ := fun p => K.gL_ext (p.1 - (m : ℝ)) + p.2 * (K.gR_ext (p.1 - (m : ℝ)) - K.gL_ext (p.1 - (m : ℝ)))
    ContDiffAt ℝ 1 σ_n q ∧
    (K.strip.path =ᶠ[𝓝 q] fun p => deckZ K.T (-m) (K.orb (p.1 - (m : ℝ)) (σ_n p))) ∧
    ContDiffAt ℝ 1 K.strip.path q ∧
    (K.strip.path q).2 ∈ K.T.region ∧
    0 < (K.T.field (K.strip.path q)).1 ∧
    0 < K.strip.duration q.1 ∧
    HasDerivAt (fun t => K.strip.path (q.1, t)) (K.strip.duration q.1 • K.T.field (K.strip.path q)) q.2 := by
  intro m σ_n
  set a0 : ℝ := q.1 - (m : ℝ)
  have hM := K.hM_ge
  have ha0 : a0 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le q.1), by linarith only [Int.lt_floor_add_one q.1]⟩
  have ha0_cc : a0 ∈ Icc (0 : ℝ) 1 := ⟨ha0.1, ha0.2.le⟩
  have ha0_w : a0 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by linarith only [ha0.1], by linarith only [ha0.2]⟩
  have hD_q : 0 < K.strip.duration q.1 := K.D_pos ha0_cc
  have hσ_sub := K.σ_in_buf ha0_cc hq
  have hσ_wide : K.gL a0 + q.2 * K.D a0 ∈ Ioo (K.Thit a0 (-(O.m_out μ ε : ℤ))) (K.Thit a0 ((O.m_out μ ε : ℤ) - 1)) :=
    ⟨(K.buf_lo ha0_w).trans hσ_sub.1, hσ_sub.2.trans (K.buf_hi ha0_w)⟩
  have hg_ext_cd_at : ∀ (j : ℤ), -(O.m_out μ ε : ℤ) + 2 ≤ j → j ≤ (O.m_out μ ε : ℤ) - 2 →
      ContDiffAt ℝ 1 (fun x : ℝ => K.gJ_ext j (x - (m : ℝ))) q.1 := fun j hj1 hj2 => by
    by_cases h0 : 0 < a0
    · exact ((K.gJ_cd hj1 hj2 ha0_w).comp q.1 (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const)).mem_nhds h0)
          fun x hx => by simp [SuspCtx.gJ_ext, (show 0 < x - (m : ℝ) from hx).le])
    · have ha0_eq : a0 = 0 := le_antisymm (not_lt.mp h0) ha0.1
      have h1 := K.gJ_ext_cd0 hj1 hj2
      rw [show (0 : ℝ) = q.1 - (m : ℝ) from ha0_eq.symm] at h1
      exact ContDiffAt.comp (g := K.gJ_ext j) (f := fun x : ℝ => x - (m : ℝ)) q.1 h1
        (contDiffAt_id.sub contDiffAt_const)
  have hσ_cd_q : ContDiffAt ℝ 1 σ_n q := by
    have h1 := (hg_ext_cd_at K.jL (by dsimp [SuspCtx.jL]; omega) (by dsimp [SuspCtx.jL]; omega)).comp q contDiffAt_fst
    have h2 := (hg_ext_cd_at K.jR (by dsimp [SuspCtx.jR]; omega) (by dsimp [SuspCtx.jR]; omega)).comp q contDiffAt_fst
    exact h1.add (contDiffAt_snd.mul (h2.sub h1))
  have hpath_near : K.strip.path =ᶠ[𝓝 q] fun p => deckZ K.T (-m) (K.orb (p.1 - (m : ℝ)) (σ_n p)) := by
    by_cases h0 : 0 < a0
    · filter_upwards [(isOpen_lt continuous_const (continuous_fst.sub continuous_const)).mem_nhds h0,
        (isOpen_lt (continuous_fst.sub continuous_const) continuous_const).mem_nhds ha0.2] with p hp1 hp2
      have hfl : ⌊p.1⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith only [show (0 : ℝ) < p.1 - (m : ℝ) from hp1],
        by linarith only [show p.1 - (m : ℝ) < 1 from hp2]⟩
      dsimp only [SuspCtx.strip, σ_n, SuspCtx.gL_ext, SuspCtx.gR_ext, SuspCtx.gJ_ext, SuspCtx.D, SuspCtx.gL, SuspCtx.gR]
      simp [hfl, (show 0 < p.1 - (m : ℝ) from hp1).le]
    · have ha0_eq : a0 = 0 := le_antisymm (not_lt.mp h0) ha0.1
      have hσ_1_val : K.gL 1 + q.2 * (K.gR 1 - K.gL 1) ∈
          Ioo (K.Thit 1 (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2)
            (K.Thit 1 ((O.m_out μ ε : ℤ) - 3) + K.τ_min / 2) := by
        have hgL1 : K.gL 1 = K.Thit 1 (-(O.m_out μ ε : ℤ) + 1) := by
          dsimp only [SuspCtx.gL]; rw [K.gJ_one]; congr 1; dsimp [SuspCtx.jL]; ring
        have hgR1 : K.gR 1 = K.Thit 1 ((O.m_out μ ε : ℤ) - 3) := by
          dsimp only [SuspCtx.gR]; rw [K.gJ_one]; congr 1; dsimp [SuspCtx.jR]; ring
        have hD1 : 0 < K.gR 1 - K.gL 1 := K.D_pos ⟨zero_le_one, le_rfl⟩
        exact ⟨by nlinarith only [K.hτ_min, hgL1, hq.1, hD1], by nlinarith only [K.hτ_min, hgR1, hq.2, hD1]⟩
      let s_1 : Plane → ℝ := fun p => K.gL (p.1 - (m : ℝ) + 1) + p.2 * (K.gR (p.1 - (m : ℝ) + 1) - K.gL (p.1 - (m : ℝ) + 1))
      have h1_cc : (1 : ℝ) ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by norm_num, by norm_num⟩
      have hs1_c : ContinuousAt s_1 q := by
        have hgLc : ContinuousAt (fun p : Plane => K.gL (p.1 - (m : ℝ) + 1)) q := by
          have hc := (K.gJ_cd (j := K.jL) (by dsimp [SuspCtx.jL]; omega) (by dsimp [SuspCtx.jL]; omega) h1_cc).continuousAt
          rw [show (1 : ℝ) = q.1 - (m : ℝ) + 1 by linarith only [ha0_eq]] at hc
          exact hc.comp (f := fun p : Plane => p.1 - (m : ℝ) + 1) ((continuous_fst.sub continuous_const).add continuous_const).continuousAt
        have hgRc : ContinuousAt (fun p : Plane => K.gR (p.1 - (m : ℝ) + 1)) q := by
          have hc := (K.gJ_cd (j := K.jR) (by dsimp [SuspCtx.jR]; omega) (by dsimp [SuspCtx.jR]; omega) h1_cc).continuousAt
          rw [show (1 : ℝ) = q.1 - (m : ℝ) + 1 by linarith only [ha0_eq]] at hc
          exact hc.comp (f := fun p : Plane => p.1 - (m : ℝ) + 1) ((continuous_fst.sub continuous_const).add continuous_const).continuousAt
        exact hgLc.add (continuous_snd.continuousAt.mul (hgRc.sub hgLc))
      have hTh_lo_c : ContinuousAt (fun p : Plane => K.Thit (p.1 - (m : ℝ) + 1) (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2) q := by
        have hc := (K.Thit_cd (j := -(O.m_out μ ε : ℤ) + 1) le_rfl (by omega) h1_cc).continuousAt.sub (continuousAt_const (y := K.τ_min / 2))
        rw [show (1 : ℝ) = q.1 - (m : ℝ) + 1 by linarith only [ha0_eq]] at hc
        exact hc.comp (f := fun p : Plane => p.1 - (m : ℝ) + 1) ((continuous_fst.sub continuous_const).add continuous_const).continuousAt
      have hTh_hi_c : ContinuousAt (fun p : Plane => K.Thit (p.1 - (m : ℝ) + 1) ((O.m_out μ ε : ℤ) - 3) + K.τ_min / 2) q := by
        have hc := (K.Thit_cd (j := (O.m_out μ ε : ℤ) - 3) (by omega) (by omega) h1_cc).continuousAt.add (continuousAt_const (y := K.τ_min / 2))
        rw [show (1 : ℝ) = q.1 - (m : ℝ) + 1 by linarith only [ha0_eq]] at hc
        exact hc.comp (f := fun p : Plane => p.1 - (m : ℝ) + 1) ((continuous_fst.sub continuous_const).add continuous_const).continuousAt
      have hlo_ev : ∀ᶠ p : Plane in 𝓝 q, K.Thit (p.1 - (m : ℝ) + 1) (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2 < s_1 p :=
        ((hTh_lo_c.sub hs1_c).eventually (isOpen_Iio.mem_nhds (mem_Iio.mpr (show
          K.Thit (q.1 - (m : ℝ) + 1) (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2 - s_1 q < (0 : ℝ) by
            have hq1 : q.1 - (m : ℝ) + 1 = 1 := by linarith only [ha0_eq]
            dsimp [s_1]; rw [hq1]; linarith only [hσ_1_val.1])))).mono
          fun p h => by
            have h' : K.Thit (p.1 - (m : ℝ) + 1) (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2 - s_1 p < 0 := h
            linarith only [h']
      have hhi_ev : ∀ᶠ p : Plane in 𝓝 q, s_1 p < K.Thit (p.1 - (m : ℝ) + 1) ((O.m_out μ ε : ℤ) - 3) + K.τ_min / 2 :=
        ((hs1_c.sub hTh_hi_c).eventually (isOpen_Iio.mem_nhds (mem_Iio.mpr (show
          s_1 q - (K.Thit (q.1 - (m : ℝ) + 1) ((O.m_out μ ε : ℤ) - 3) + K.τ_min / 2) < (0 : ℝ) by
            have hq1 : q.1 - (m : ℝ) + 1 = 1 := by linarith only [ha0_eq]
            dsimp [s_1]; rw [hq1]; linarith only [hσ_1_val.2])))).mono
          fun p h => by
            have h' : s_1 p - (K.Thit (p.1 - (m : ℝ) + 1) ((O.m_out μ ε : ℤ) - 3) + K.τ_min / 2) < 0 := h
            linarith only [h']
      filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : Plane => (-1 / 4 : ℝ)) (continuous_fst.sub continuous_const)).mem_nhds
          (by change (-1 / 4 : ℝ) < a0; linarith only [ha0_eq]),
        (isOpen_lt (continuous_fst.sub continuous_const) continuous_const).mem_nhds
          (by change a0 < 1; linarith only [ha0_eq]),
        hlo_ev, hhi_ev] with p hp1 hp2 hlo_p hhi_p
      have hp1' : (-1 / 4 : ℝ) < p.1 - (m : ℝ) := hp1
      have hp2' : p.1 - (m : ℝ) < 1 := hp2
      by_cases hge : (m : ℝ) ≤ p.1
      · have hfl : ⌊p.1⌋ = m := Int.floor_eq_iff.mpr ⟨hge, by linarith only [hp2']⟩
        dsimp only [SuspCtx.strip, σ_n, SuspCtx.gL_ext, SuspCtx.gR_ext, SuspCtx.gJ_ext, SuspCtx.D, SuspCtx.gL, SuspCtx.gR]
        simp [hfl, sub_nonneg.mpr hge]
      · have hfl : ⌊p.1⌋ = m - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [hp1'], by push_cast; linarith only [hge]⟩
        have hsub_neg : ¬(0 ≤ p.1 - (m : ℝ)) := by linarith only [hge]
        have hpa_eq : p.1 - ((m - 1 : ℤ) : ℝ) = (p.1 - (m : ℝ)) + 1 := by push_cast; ring
        have hp1_w : (p.1 - (m : ℝ) + 1) ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by linarith only [hp1'], by linarith only [hge]⟩
        have hlo_w : K.Thit (p.1 - (m : ℝ) + 1) (-(O.m_out μ ε : ℤ)) ≤ s_1 p :=
          (K.buf_lo hp1_w).le.trans hlo_p.le
        have hhi_w : s_1 p ≤ K.Thit (p.1 - (m : ℝ) + 1) ((O.m_out μ ε : ℤ) - 2) := by
          have hdr := K.dom_iv hp1_w (i := (O.m_out μ ε : ℤ) - 3) (by omega) (by omega)
          have hts := K.Thit_succ (p.1 - (m : ℝ) + 1) ((O.m_out μ ε : ℤ) - 3)
          rw [show (O.m_out μ ε : ℤ) - 3 + 1 = (O.m_out μ ε : ℤ) - 2 by ring] at hts
          linarith only [hts, (K.flight_end hdr).2.1, K.hτ_min, hhi_p]
        have hσ_shift : s_1 p + K.τ (p.1 - (m : ℝ)) = σ_n p := by
          dsimp only [s_1, σ_n, SuspCtx.gL_ext, SuspCtx.gR_ext, SuspCtx.gJ_ext, SuspCtx.gL, SuspCtx.gR]
          simp only [hsub_neg, ↓reduceIte]; ring
        have hσ_s1 : K.gL (p.1 - (m : ℝ) + 1) + p.2 * K.D (p.1 - (m : ℝ) + 1) = s_1 p := rfl
        dsimp only [SuspCtx.strip]; rw [hfl, hpa_eq, hσ_s1, show (-(m - 1 : ℤ)) = -m + 1 by ring, ← deckZ_add K.T K.hseam]
        have hsh := K.orb_shift (a := p.1 - (m : ℝ)) ⟨by linarith only [hp1'], by linarith only [hge]⟩ ⟨hlo_w, hhi_w⟩
        rw [hsh]; congr 1
        rw [deckZ_add K.T K.hseam 1 (-1), show (1 : ℤ) + (-1 : ℤ) = 0 by ring, deckZ_zero, hσ_shift]
  have hσ_val : σ_n q = K.gL a0 + q.2 * K.D a0 := by
    simp [σ_n, SuspCtx.gL_ext, SuspCtx.gR_ext, SuspCtx.gJ_ext, SuspCtx.D, SuspCtx.gL, SuspCtx.gR,
      show (m : ℝ) ≤ q.1 from Int.floor_le q.1, a0]
  have horb_cd_q := K.orb_cd (a₀ := a0) (σ₀ := σ_n q)
    ⟨by linarith only [ha0.1], by linarith only [ha0.2]⟩ (by rw [hσ_val]; exact hσ_sub)
  have hpath_cd : ContDiffAt ℝ 1 K.strip.path q := by
    have hcomp : ContDiffAt ℝ 1 (Function.uncurry K.orb ∘ fun p : Plane => (p.1 - (m : ℝ), σ_n p)) q :=
      horb_cd_q.comp q ((contDiffAt_fst.sub contDiffAt_const).prodMk hσ_cd_q)
    have hdeck : ContDiffAt ℝ 1 (deckZ K.T (-m) ∘ (Function.uncurry K.orb ∘ fun p : Plane => (p.1 - (m : ℝ), σ_n p))) q :=
      ((deckZ_contDiff K.T (-m)).of_le (by simp)).contDiffAt.comp q hcomp
    exact hdeck.congr_of_eventuallyEq hpath_near
  have hode_q := K.orb_in_U_and_deriv ha0_w (K.gL a0 + q.2 * K.D a0) (Ioo_subset_Icc_self hσ_wide)
  have hreg_q : (K.strip.path q).2 ∈ K.T.region := deckZ_mem_region K.T K.hseam_reg (-m) hode_q.1
  have hpos_q : 0 < (K.T.field (K.strip.path q)).1 := K.hfield_pos _ hreg_q
  have hder_t : HasDerivAt (fun t => K.strip.path (q.1, t)) (K.strip.duration q.1 • K.T.field (K.strip.path q)) q.2 := by
    have hlin : HasDerivAt (fun t : ℝ => K.gL a0 + t * K.D a0) (K.D a0) q.2 :=
      ((hasDerivAt_const q.2 (K.gL a0)).add ((hasDerivAt_id' q.2).mul_const (K.D a0))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl) |>.congr_deriv (by ring)
    have h1 : HasDerivAt (K.orb a0) (K.T.field (K.orb a0 (K.gL a0 + q.2 * K.D a0))) (K.gL a0 + q.2 * K.D a0) :=
      hode_q.2.hasDerivAt (Icc_mem_nhds hσ_wide.1 hσ_wide.2)
    have hdk := deckZ_hasDerivAt K.T K.hseam K.hseam_reg K.hcov (-m) h1 hode_q.1
    exact (hdk.scomp q.2 hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  exact ⟨hσ_cd_q, hpath_near, hpath_cd, hreg_q, hpos_q, hD_q, hder_t⟩

private lemma SuspCtx.strip_fderiv_inj (K : SuspCtx A I G R₀ S O μ ε) {q : Plane} (hq : q ∈ band) :
    Function.Injective (fderiv ℝ K.strip.path q) := by
  let m : ℤ := ⌊q.1⌋
  let a0 : ℝ := q.1 - (m : ℝ)
  let σ_n : Plane → ℝ := fun p => K.gL_ext (p.1 - (m : ℝ)) + p.2 * (K.gR_ext (p.1 - (m : ℝ)) - K.gL_ext (p.1 - (m : ℝ)))
  set σ0 := K.gL a0 + q.2 * K.D a0
  have hM := K.hM_ge
  have ha0 : a0 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le q.1), by linarith only [Int.lt_floor_add_one q.1]⟩
  have ha0_cc : a0 ∈ Icc (0 : ℝ) 1 := ⟨ha0.1, ha0.2.le⟩
  have ha0_w : a0 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by linarith only [ha0.1], by linarith only [ha0.2]⟩
  have hdom0 : a0 ∈ K.dom_v := K.dom_mid ha0_w
  have hD_q : 0 < K.D a0 := K.D_pos ha0_cc
  have hσ_sub := K.σ_in_buf ha0_cc hq
  obtain ⟨hσ_cd_q, hpath_near, _, _, _, _, _⟩ := K.strip_local_near hq
  have hσ_val : σ_n q = σ0 := by
    simp [σ_n, σ0, SuspCtx.gL_ext, SuspCtx.gR_ext, SuspCtx.gJ_ext, SuspCtx.D, SuspCtx.gL, SuspCtx.gR,
      show (m : ℝ) ≤ q.1 from Int.floor_le q.1, a0]
  have horb_cd_q := K.orb_cd (a₀ := a0) (σ₀ := σ_n q)
    ⟨by linarith only [ha0.1], by linarith only [ha0.2]⟩ (by rw [hσ_val]; exact hσ_sub)
  set bL_a0 := K.Thit a0 (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2
  set bR_a0 := K.Thit a0 ((O.m_out μ ε : ℤ) - 2) + K.τ_min / 2
  have hσ_lo_0 : bL_a0 < 0 := by
    have hm := K.Thit_strictMono (a := a0) (j₁ := -(O.m_out μ ε : ℤ) + 1) (j₂ := 0)
      (fun i hi1 hi2 => K.dom_iv ha0_w (by omega) (by omega)) (by omega)
    rw [K.Thit_zero] at hm
    have hp : (0 : ℝ) < ((0 - (-(O.m_out μ ε : ℤ) + 1) : ℤ) : ℝ) * K.τ_min :=
      mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < 0 - (-(O.m_out μ ε : ℤ) + 1))) K.hτ_min
    dsimp only [bL_a0]; linarith only [hm, hp, K.hτ_min]
  have hσ_hi_0 : 0 < bR_a0 := by
    have hm := K.Thit_strictMono (a := a0) (j₁ := 0) (j₂ := (O.m_out μ ε : ℤ) - 2)
      (fun i hi1 hi2 => K.dom_iv ha0_w (by omega) (by omega)) (by omega)
    rw [K.Thit_zero] at hm
    have hp : (0 : ℝ) < (((O.m_out μ ε : ℤ) - 2 - 0 : ℤ) : ℝ) * K.τ_min :=
      mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < (O.m_out μ ε : ℤ) - 2 - 0)) K.hτ_min
    dsimp only [bR_a0]; linarith only [hm, hp, K.hτ_min]
  have hp_lo_buf := lt_min (sub_pos.mpr hσ_lo_0) (sub_pos.mpr hσ_sub.1)
  have hp_hi_buf := lt_min (sub_pos.mpr hσ_hi_0) (sub_pos.mpr hσ_sub.2)
  set lo := max bL_a0 (min 0 σ0 - min (0 - bL_a0) (σ0 - bL_a0) / 2)
  set hi := min bR_a0 (max 0 σ0 + min (bR_a0 - 0) (bR_a0 - σ0) / 2)
  have hlo_gt : bL_a0 < lo := lt_max_of_lt_right (by
    rcases le_total 0 σ0 with h | h <;>
      simp only [min_eq_left h, min_eq_right h]
    · have hm := min_le_left (0 - bL_a0) (σ0 - bL_a0); linarith only [hm, hp_lo_buf, hσ_lo_0]
    · have hm := min_le_right (0 - bL_a0) (σ0 - bL_a0); linarith only [hm, hp_lo_buf, hσ_sub.1])
  have hhi_lt : hi < bR_a0 := min_lt_of_right_lt (by
    rcases le_total 0 σ0 with h | h <;>
      simp only [max_eq_left h, max_eq_right h]
    · have hm := min_le_right (bR_a0 - 0) (bR_a0 - σ0); linarith only [hm, hp_hi_buf, hσ_sub.2]
    · have hm := min_le_left (bR_a0 - 0) (bR_a0 - σ0); linarith only [hm, hp_hi_buf, hσ_hi_0])
  have hlo0 : lo < 0 := max_lt hσ_lo_0 (by linarith only [min_le_left 0 σ0, hp_lo_buf])
  have hhi0 : 0 < hi := lt_min hσ_hi_0 (by linarith only [le_max_left 0 σ0, hp_hi_buf])
  have hloσ : lo < σ0 := max_lt hσ_sub.1 (by linarith only [min_le_right 0 σ0, hp_lo_buf])
  have hhiσ : σ0 < hi := lt_min hσ_sub.2 (by linarith only [le_max_right 0 σ0, hp_hi_buf])
  have hab_b : lo - σ0 ≤ hi - σ0 := by linarith only [hloσ, hhiσ]
  have hsub_Icc : Icc lo hi ⊆ Icc (K.Thit a0 (-(O.m_out μ ε : ℤ))) (K.Thit a0 ((O.m_out μ ε : ℤ) - 1)) :=
    fun s hs => ⟨(K.buf_lo ha0_w).le.trans (hlo_gt.le.trans hs.1), (hs.2.trans hhi_lt.le).trans (K.buf_hi ha0_w).le⟩
  let u_b : ℝ → ℝ × E := fun s => K.orb a0 (σ0 + s)
  have hub_ode : ∀ s ∈ Icc (lo - σ0) (hi - σ0),
      ((0 : ℝ), u_b s) ∈ (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ K.T.region) ∧
      HasDerivWithinAt u_b (K.T.field (u_b s)) (Icc (lo - σ0) (hi - σ0)) s := fun s hs => by
    have h1 := K.orb_in_U_and_deriv ha0_w (σ0 + s) (hsub_Icc ⟨by linarith only [hs.1], by linarith only [hs.2]⟩)
    refine ⟨⟨trivial, trivial, h1.1⟩, ?_⟩
    have hlin : HasDerivWithinAt (fun x : ℝ => σ0 + x) 1 (Icc (lo - σ0) (hi - σ0)) s :=
      ((hasDerivAt_const s σ0).add (hasDerivAt_id' s)).hasDerivWithinAt.congr_deriv (by ring)
    simpa only [Function.comp_def, one_smul] using
      (h1.2.mono fun u hu => hsub_Icc hu).scomp s hlin (fun x hx => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)
  have hf_cd : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × E) => K.T.field p.2) ((univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ K.T.region)) :=
    K.hfield_cd.comp contDiffOn_snd (fun _ hp => hp.2)
  obtain ⟨sol_b⟩ := I41.exists_parametricODESolution (a := lo - σ0) (b := hi - σ0) (Λ := ℝ) (E := ℝ × E)
    (lam₀ := (0 : ℝ)) (x₀ := K.orb a0 σ0)
    (by linarith only [hloσ]) (by linarith only [hhiσ]) (isOpen_univ.prod K.hU_open) hf_cd
    (fun s hs => (hub_ode s hs).1) (by simp [u_b]) (fun s hs => (hub_ode s hs).2)
  have hjb := I41.parametricODESolution_joint_contDiffAt (lam₀ := (0 : ℝ)) (x₀ := K.orb a0 σ0)
    (by linarith only [hloσ]) (by linarith only [hhiσ])
    (isOpen_univ.prod K.hU_open) hf_cd (fun s hs => (hub_ode s hs).1) (by simp [u_b]) (fun s hs => (hub_ode s hs).2)
    sol_b (t₀ := -σ0) ⟨by linarith only [hlo0], by linarith only [hhi0]⟩
  let Ψ_loc : Plane → ℝ × E := fun p => K.orb (p.1 - (m : ℝ)) (σ_n p)
  have hΨ_q : Ψ_loc q = K.orb a0 σ0 := by dsimp only [Ψ_loc]; rw [hσ_val]
  let G_comp : Plane → ℝ × E := fun p =>
    sol_b.solMap (0, Ψ_loc p) (I41.clampIcc (lo - σ0) (hi - σ0) hab_b (-σ_n p))
  have hΨ_cd : ContDiffAt ℝ 1 Ψ_loc q :=
    horb_cd_q.comp (g := Function.uncurry K.orb) (f := fun p : Plane => (p.1 - (m : ℝ), σ_n p))
      q ((contDiffAt_fst.sub contDiffAt_const).prodMk hσ_cd_q)
  have hG_comp_eq : G_comp =ᶠ[𝓝 q] fun p : Plane => (0, (A.a μ).s.embed ε (O.γ_ext μ ε (p.1 - (m : ℝ)))) := by
    have harg_cont : Tendsto (fun p : Plane => ((0 : ℝ), Ψ_loc p)) (𝓝 q) (𝓝 ((0 : ℝ), K.orb a0 σ0)) := by
      have hc : ContinuousAt (fun p : Plane => ((0 : ℝ), Ψ_loc p)) q := continuousAt_const.prodMk hΨ_cd.continuousAt
      simpa only [hΨ_q] using hc.tendsto
    have hTh_m_c : ContinuousAt (fun p : Plane => K.Thit (p.1 - (m : ℝ)) (-(O.m_out μ ε : ℤ) + 1) - K.τ_min / 2) q :=
      ((K.Thit_cd le_rfl (by omega) ha0_w).continuousAt.sub (continuousAt_const (y := K.τ_min / 2))).comp
        (f := fun p : Plane => p.1 - (m : ℝ)) (continuous_fst.sub continuous_const).continuousAt
    have hTh_p_c : ContinuousAt (fun p : Plane => K.Thit (p.1 - (m : ℝ)) ((O.m_out μ ε : ℤ) - 2) + K.τ_min / 2) q :=
      ((K.Thit_cd (by omega) le_rfl ha0_w).continuousAt.add (continuousAt_const (y := K.τ_min / 2))).comp
        (f := fun p : Plane => p.1 - (m : ℝ)) (continuous_fst.sub continuous_const).continuousAt
    have hsol_mem_ev : ∀ᶠ p : Plane in 𝓝 q, ∀ t : Icc (lo - σ0) (hi - σ0),
        ((0 : ℝ), (sol_b.solMap (0, Ψ_loc p) t)) ∈ (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ K.T.region) :=
      harg_cont.eventually sol_b.solMap_mem
    have hsol_zero_ev : ∀ᶠ p : Plane in 𝓝 q,
        lo - σ0 ≤ 0 → 0 ≤ hi - σ0 → sol_b.solMap (0, Ψ_loc p) ⟨0, by linarith only [hloσ], by linarith only [hhiσ]⟩ = Ψ_loc p :=
      (harg_cont.eventually sol_b.solMap_zero).mono fun _ h h1 h2 => h h1 h2
    have hsol_der_ev : ∀ᶠ p : Plane in 𝓝 q,
        ∀ t : Icc (lo - σ0) (hi - σ0),
          HasDerivWithinAt (fun s => sol_b.solMap (0, Ψ_loc p) (I41.clampIcc (lo - σ0) (hi - σ0) hab_b s))
            (K.T.field (sol_b.solMap (0, Ψ_loc p) t)) (Icc (lo - σ0) (hi - σ0)) t :=
      (harg_cont.eventually sol_b.solMap_derivWithin).mono fun _ h t => h hab_b t
    filter_upwards [hsol_mem_ev, hsol_zero_ev, hsol_der_ev,
      hσ_cd_q.continuousAt.eventually (isOpen_Ioo.mem_nhds
        (show σ_n q ∈ Ioo (max lo (σ0 - hi)) (min hi (σ0 - lo)) by
          rw [hσ_val]; exact ⟨max_lt hloσ (by linarith only [hhi0]), lt_min hhiσ (by linarith only [hlo0])⟩)),
      hTh_m_c.eventually (isOpen_Iio.mem_nhds hlo_gt),
      hTh_p_c.eventually (isOpen_Ioi.mem_nhds hhi_lt),
      (continuous_fst.sub continuous_const).continuousAt.eventually (isOpen_Ioo.mem_nhds
        ⟨by change (-1 / 4 : ℝ) < a0; linarith only [ha0.1], by change a0 < 5 / 4; linarith only [ha0.2]⟩)]
      with p hm hz hd hσp hThl hThh hap
    have hσp_lo : lo < σ_n p := lt_of_le_of_lt (le_max_left _ _) hσp.1
    have hσp_hi : σ_n p < hi := lt_of_lt_of_le hσp.2 (min_le_left _ _)
    have hσp_neg_lo : σ0 - hi < σ_n p := lt_of_le_of_lt (le_max_right _ _) hσp.1
    have hσp_neg_hi : σ_n p < σ0 - lo := lt_of_lt_of_le hσp.2 (min_le_right _ _)
    set a_p := p.1 - (m : ℝ)
    have hap_m : a_p ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨hap.1.le, hap.2.le⟩
    have hdom_p : a_p ∈ K.dom_v := K.dom_mid hap_m
    have h0_p : K.orb a_p 0 = (0, (A.a μ).s.embed ε (O.γ_ext μ ε a_p)) := by
      have hh := K.orb_eq_on hap_m (j := 0) (by omega) (by omega)
        ⟨by rw [K.Thit_zero], by rw [K.Thit_succ, K.Thit_zero, zero_add, Int.cast_zero, add_zero]; exact (K.flight_end hdom_p).1.1.le⟩
      rw [hh, K.Thit_zero, sub_zero, deckZ_zero, Int.cast_zero, add_zero, (K.flight_end hdom_p).1.2.1]
    have hσ_in_p : -σ_n p ∈ Icc (lo - σ0) (hi - σ0) := ⟨by linarith only [hσp_neg_hi], by linarith only [hσp_neg_lo]⟩
    have hp_ode := K.orb_in_U_and_deriv hap_m
    have hThl' : K.Thit a_p (-(O.m_out μ ε : ℤ)) < lo := (K.buf_lo hap_m).trans (mem_Iio.mp hThl)
    have hThh' : hi < K.Thit a_p ((O.m_out μ ε : ℤ) - 1) := (mem_Ioi.mp hThh).trans (K.buf_hi hap_m)
    have hmap_in : ∀ s ∈ Icc (min (0 : ℝ) (-σ_n p)) (max (0 : ℝ) (-σ_n p)),
        σ_n p + s ∈ Icc (K.Thit a_p (-(O.m_out μ ε : ℤ))) (K.Thit a_p ((O.m_out μ ε : ℤ) - 1)) ∧
        s ∈ Icc (lo - σ0) (hi - σ0) := fun s hs => by
      have hs_1 : min (σ_n p) 0 ≤ σ_n p + s := by
        rcases le_total 0 (σ_n p) with h | h
        · simp only [min_eq_right h]; have := hs.1; rw [min_eq_right (neg_nonpos.mpr h)] at this; linarith only [this]
        · simp only [min_eq_left h]; have := hs.1; rw [min_eq_left (neg_nonneg.mpr h)] at this; linarith only [this]
      have hs_2 : σ_n p + s ≤ max (σ_n p) 0 := by
        rcases le_total 0 (σ_n p) with h | h
        · simp only [max_eq_left h]; have := hs.2; rw [max_eq_left (neg_nonpos.mpr h)] at this; linarith only [this]
        · simp only [max_eq_right h]; have := hs.2; rw [max_eq_right (neg_nonneg.mpr h)] at this; linarith only [this]
      exact ⟨⟨(le_min (by linarith only [hThl', hσp_lo]) (by linarith only [hThl', hlo0])).trans hs_1,
              hs_2.trans (max_le (by linarith only [hThh', hσp_hi]) (by linarith only [hThh', hhi0]))⟩,
             ⟨(le_min (by linarith only [hloσ] : lo - σ0 ≤ 0) hσ_in_p.1).trans hs.1,
              hs.2.trans (max_le (by linarith only [hhiσ] : 0 ≤ hi - σ0) hσ_in_p.2)⟩⟩
    have hderiv_orb : ∀ s ∈ Icc (min (0 : ℝ) (-σ_n p)) (max (0 : ℝ) (-σ_n p)),
        HasDerivWithinAt (fun u => K.orb a_p (σ_n p + u)) (K.T.field (K.orb a_p (σ_n p + s)))
          (Icc (min (0 : ℝ) (-σ_n p)) (max (0 : ℝ) (-σ_n p))) s := fun s hs => by
      have h1 := (hp_ode (σ_n p + s) (hmap_in s hs).1).2
      have hlin : HasDerivWithinAt (fun u : ℝ => σ_n p + u) 1 (Icc (min (0 : ℝ) (-σ_n p)) (max (0 : ℝ) (-σ_n p))) s :=
        ((hasDerivAt_const s (σ_n p)).add (hasDerivAt_id' s)).hasDerivWithinAt.congr_deriv (by ring)
      simpa only [Function.comp_def, one_smul] using h1.scomp s hlin (fun u hu => (hmap_in u hu).1)
    have hderiv_sol : ∀ s ∈ Icc (min (0 : ℝ) (-σ_n p)) (max (0 : ℝ) (-σ_n p)),
        HasDerivWithinAt (fun u => sol_b.solMap (0, Ψ_loc p) (I41.clampIcc (lo - σ0) (hi - σ0) hab_b u))
          (K.T.field (sol_b.solMap (0, Ψ_loc p) (I41.clampIcc (lo - σ0) (hi - σ0) hab_b s)))
          (Icc (min (0 : ℝ) (-σ_n p)) (max (0 : ℝ) (-σ_n p))) s := fun s hs => by
      have hs_ab := (hmap_in s hs).2
      have h1 := hd ⟨s, hs_ab⟩
      rw [show (sol_b.solMap (0, Ψ_loc p)) ⟨s, hs_ab⟩ = sol_b.solMap (0, Ψ_loc p) (I41.clampIcc (lo - σ0) (hi - σ0) hab_b s) from by
        congr 1; exact (Subtype.ext (I41.clampIcc_of_mem _ hs_ab)).symm] at h1
      exact h1.mono fun u hu => (hmap_in u hu).2
    have heq0 : sol_b.solMap (0, Ψ_loc p) (I41.clampIcc (lo - σ0) (hi - σ0) hab_b 0) = K.orb a_p (σ_n p + 0) := by
      rw [show I41.clampIcc (lo - σ0) (hi - σ0) hab_b 0 = ⟨0, by linarith only [hloσ], by linarith only [hhiσ]⟩ from
        Subtype.ext (I41.clampIcc_of_mem _ ⟨by linarith only [hloσ], by linarith only [hhiσ]⟩),
        hz (by linarith only [hloσ]) (by linarith only [hhiσ]), add_zero]
    dsimp only [G_comp]; rw [← h0_p]
    by_cases hneg : -σ_n p ≤ 0
    · have := ode_unique_on_Icc_right (V := K.T.field) K.hU_open K.hfield_cd hneg
        (fun s _ => ⟨trivial, (hm _).2.2⟩)
        (fun s hs => ⟨trivial, (hp_ode _ (hmap_in s (by simpa [min_eq_right hneg, max_eq_left hneg] using hs)).1).1⟩)
        (fun s hs => by simpa [min_eq_right hneg, max_eq_left hneg] using hderiv_sol s (by simpa [min_eq_right hneg, max_eq_left hneg] using hs))
        (fun s hs => by simpa [min_eq_right hneg, max_eq_left hneg] using hderiv_orb s (by simpa [min_eq_right hneg, max_eq_left hneg] using hs))
        heq0 (-σ_n p) ⟨le_rfl, hneg⟩
      simpa [add_neg_cancel] using this
    · have hpos : 0 ≤ -σ_n p := le_of_not_ge hneg
      have := ode_unique_on_Icc (V := K.T.field) K.hU_open K.hfield_cd hpos
        (fun s _ => ⟨trivial, (hm _).2.2⟩)
        (fun s hs => ⟨trivial, (hp_ode _ (hmap_in s (by simpa [min_eq_left hpos, max_eq_right hpos] using hs)).1).1⟩)
        (fun s hs => by simpa [min_eq_left hpos, max_eq_right hpos] using hderiv_sol s (by simpa [min_eq_left hpos, max_eq_right hpos] using hs))
        (fun s hs => by simpa [min_eq_left hpos, max_eq_right hpos] using hderiv_orb s (by simpa [min_eq_left hpos, max_eq_right hpos] using hs))
        heq0 (-σ_n p) ⟨hpos, le_rfl⟩
      simpa [add_neg_cancel] using this
  have hA_fd : fderiv ℝ K.strip.path q = (fderiv ℝ (deckZ K.T (-m)) (Ψ_loc q)).comp (fderiv ℝ Ψ_loc q) := by
    have h1 := ((deckZ_contDiff K.T (-m)).contDiffAt (x := Ψ_loc q) |>.differentiableAt (by simp)).hasFDerivAt
    have h2 := (hΨ_cd.differentiableAt (by simp)).hasFDerivAt
    exact ((h1.comp q h2).congr_of_eventuallyEq hpath_near).fderiv
  have hdeck_inj : Function.Injective (fderiv ℝ (deckZ K.T (-m)) (Ψ_loc q)) := by
    intro u v huv
    have hinv := ((deckZ_contDiff K.T m).contDiffAt (x := deckZ K.T (-m) (Ψ_loc q)) |>.differentiableAt (by simp)).hasFDerivAt
    have hfwd := ((deckZ_contDiff K.T (-m)).contDiffAt (x := Ψ_loc q) |>.differentiableAt (by simp)).hasFDerivAt
    have hcomp_id := ((hinv.comp (Ψ_loc q) hfwd).congr_of_eventuallyEq
      (Eventually.of_forall fun z =>
        show id z = (deckZ K.T m ∘ deckZ K.T (-m)) z from
          (by simpa only [neg_neg] using deckZ_neg_deckZ K.T K.hseam (-m) z :
            deckZ K.T m (deckZ K.T (-m) z) = z).symm)).unique (hasFDerivAt_id (Ψ_loc q))
    have hu := congrArg (fun T => T u) hcomp_id
    have hv := congrArg (fun T => T v) hcomp_id
    change fderiv ℝ (deckZ K.T m) _ (fderiv ℝ (deckZ K.T (-m)) _ u) = u at hu
    change fderiv ℝ (deckZ K.T m) _ (fderiv ℝ (deckZ K.T (-m)) _ v) = v at hv
    rw [← hu, ← hv, huv]
  intro v₁ v₂ h12
  have hker : fderiv ℝ K.strip.path q (v₁ - v₂) = 0 := by rw [map_sub, h12, sub_self]
  set v : Plane := v₁ - v₂
  have hΨ_v : fderiv ℝ Ψ_loc q v = 0 := by
    rw [hA_fd] at hker; exact hdeck_inj (by simpa only [ContinuousLinearMap.comp_apply, map_zero] using hker)
  set dσ : ℝ := fderiv ℝ σ_n q v
  let H_b : ℝ × (ℝ × E) → ℝ × E := fun w => sol_b.solMap (0, w.2) (I41.clampIcc (lo - σ0) (hi - σ0) hab_b w.1)
  have hHb_cd : ContDiffAt ℝ 1 H_b (-σ0, Ψ_loc q) := by
    let g_in : ℝ × (ℝ × E) → ℝ × ℝ × (ℝ × E) := fun w => (w.1, (0, w.2))
    have hg_in : ContDiffAt ℝ 1 g_in (-σ0, Ψ_loc q) :=
      contDiffAt_fst.prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_snd)
    have hjb' : ContDiffAt ℝ 1 (fun q_1 : ℝ × ℝ × (ℝ × E) => sol_b.solMap q_1.2 (I41.clampIcc (lo - σ0) (hi - σ0) hab_b q_1.1))
        (g_in (-σ0, Ψ_loc q)) := by
      dsimp only [g_in]; rw [hΨ_q]; exact hjb.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    exact hjb'.comp (-σ0, Ψ_loc q) hg_in
  have hG_fd1 : fderiv ℝ G_comp q v = (-dσ) • K.T.field (0, (A.a μ).s.embed ε (O.γ_ext μ ε a0)) := by
    have hd_arg : HasFDerivAt (fun p : Plane => (-σ_n p, Ψ_loc p))
        ((-(fderiv ℝ σ_n q)).prod (fderiv ℝ Ψ_loc q)) q :=
      ((hσ_cd_q.differentiableAt (by simp)).hasFDerivAt.neg).prodMk (hΨ_cd.differentiableAt (by simp)).hasFDerivAt
    have hHb_d : HasFDerivAt H_b (fderiv ℝ H_b (-σ_n q, Ψ_loc q)) (-σ_n q, Ψ_loc q) := by
      rw [hσ_val]; exact (hHb_cd.differentiableAt (by simp)).hasFDerivAt
    have hd_G := hHb_d.comp q hd_arg
    have hval := congrArg (fun T : Plane →L[ℝ] ℝ × E => T v) hd_G.fderiv
    change fderiv ℝ G_comp q v = fderiv ℝ H_b (-σ_n q, Ψ_loc q) (-dσ, fderiv ℝ Ψ_loc q v) at hval
    rw [hval, hσ_val, hΨ_v]
    have hd_t : HasDerivAt (fun t : ℝ => H_b (t, Ψ_loc q)) (K.T.field (0, (A.a μ).s.embed ε (O.γ_ext μ ε a0))) (-σ0) := by
      have hev_t : (fun t : ℝ => H_b (t, Ψ_loc q)) =ᶠ[𝓝 (-σ0)] u_b := by
        filter_upwards [isOpen_Ioo.mem_nhds (show -σ0 ∈ Ioo (lo - σ0) (hi - σ0) from ⟨by linarith only [hlo0], by linarith only [hhi0]⟩)] with t ht
        dsimp only [H_b, Ψ_loc]; rw [hσ_val]
        rw [show I41.clampIcc (lo - σ0) (hi - σ0) hab_b t = ⟨t, ht.1.le, ht.2.le⟩ from
          Subtype.ext (I41.clampIcc_of_mem _ ⟨ht.1.le, ht.2.le⟩)]
        exact sol_b.solMap_self ⟨t, ht.1.le, ht.2.le⟩
      have hd0 := (hub_ode (-σ0) ⟨by linarith only [hlo0], by linarith only [hhi0]⟩).2.hasDerivAt
        (Icc_mem_nhds (by linarith only [hlo0]) (by linarith only [hhi0]))
      have h0_eq : u_b (-σ0) = (0, (A.a μ).s.embed ε (O.γ_ext μ ε a0)) := by
        dsimp only [u_b]; rw [add_neg_cancel]
        have hh := K.orb_eq_on ha0_w (j := 0) (by omega) (by omega)
          ⟨by rw [K.Thit_zero], by rw [K.Thit_succ, K.Thit_zero, zero_add, Int.cast_zero, add_zero]; exact (K.flight_end hdom0).1.1.le⟩
        rw [hh, K.Thit_zero, sub_zero, deckZ_zero, Int.cast_zero, add_zero, (K.flight_end hdom0).1.2.1]
      rw [h0_eq] at hd0; exact hd0.congr_of_eventuallyEq hev_t
    have hcomp_t : HasDerivAt (fun t : ℝ => H_b (t, Ψ_loc q)) (fderiv ℝ H_b (-σ0, Ψ_loc q) (1, 0)) (-σ0) :=
      ((hHb_cd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (-σ0)
        ((hasDerivAt_id' (-σ0)).prodMk (hasDerivAt_const (-σ0) (Ψ_loc q)))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    rw [show (-dσ, (0 : ℝ × E)) = (-dσ) • ((1 : ℝ), (0 : ℝ × E)) by simp, map_smul, hcomp_t.unique hd_t]
  have hG_fd2 : fderiv ℝ G_comp q v =
      (0, v.1 • fderiv ℝ ((A.a μ).s.embed ε) (O.γ_ext μ ε a0) (deriv (O.γ_ext μ ε) a0)) := by
    have hγ_d := (O.hγ_cd μ K.hμ ε K.hε a0 ⟨hdom0.1, by linarith only [hdom0.2]⟩).1.differentiableAt (by norm_num)
    have hemb_d := (K.hexact.2.2.2.2.1 _ (K.hexact.2.2.1 (K.dom_v_box hdom0))).2.1.differentiableAt (by norm_num)
    have h1 : HasFDerivAt (fun p : Plane => ((0 : ℝ), (A.a μ).s.embed ε (O.γ_ext μ ε (p.1 - (m : ℝ))))) _ q :=
      (hasFDerivAt_const (0 : ℝ) q).prodMk
        (hemb_d.hasFDerivAt.comp q ((hγ_d.hasDerivAt.hasFDerivAt).comp q
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub (hasFDerivAt_const (m : ℝ) q))))
    rw [(h1.congr_of_eventuallyEq hG_comp_eq).fderiv]
    simp [smul_eq_mul, fderiv_apply_one_eq_deriv, a0]
  have hboth := hG_fd1.symm.trans hG_fd2
  have hfst := congrArg Prod.fst hboth
  simp only [Prod.smul_fst, smul_eq_mul] at hfst
  have hpos0 := K.hfield_pos (0, (A.a μ).s.embed ε (O.γ_ext μ ε a0))
    (K.hexact.2.2.2.2.1 _ (K.hexact.2.2.1 (K.dom_v_box hdom0))).1
  have hdσ0 : dσ = 0 := by
    rcases mul_eq_zero.mp hfst with h | h
    · linarith only [h]
    · exact absurd h hpos0.ne'
  have hsnd := congrArg Prod.snd hboth
  rw [hdσ0, neg_zero, zero_smul, Prod.snd_zero] at hsnd
  have hv1_0 : v.1 = 0 := by
    by_contra hne
    have hzero : fderiv ℝ ((A.a μ).s.embed ε) (O.γ_ext μ ε a0) (deriv (O.γ_ext μ ε) a0) = 0 := by
      have := congrArg (v.1⁻¹ • ·) hsnd.symm
      simpa [smul_smul, inv_mul_cancel₀ hne] using this
    exact (O.hγ_cd μ K.hμ ε K.hε a0 ⟨hdom0.1, by linarith only [hdom0.2]⟩).2
      ((K.hexact.2.2.2.2.1 _ (K.hexact.2.2.1 (K.dom_v_box hdom0))).2.2 (by rwa [map_zero]))
  have hv2_0 : v.2 = 0 := by
    have hlin : HasDerivAt (fun t : ℝ => K.gL_ext (q.1 - (m : ℝ)) + t * (K.gR_ext (q.1 - (m : ℝ)) - K.gL_ext (q.1 - (m : ℝ))))
        (K.gR_ext (q.1 - (m : ℝ)) - K.gL_ext (q.1 - (m : ℝ))) q.2 :=
      ((hasDerivAt_const q.2 (K.gL_ext (q.1 - (m : ℝ)))).add
        ((hasDerivAt_id' q.2).mul_const (K.gR_ext (q.1 - (m : ℝ)) - K.gL_ext (q.1 - (m : ℝ))))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl) |>.congr_deriv (by ring)
    have hcomp_t : HasDerivAt (fun t : ℝ => σ_n (q.1, t)) (fderiv ℝ σ_n q (0, 1)) q.2 :=
      ((hσ_cd_q.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    have hd_σ := hcomp_t.unique hlin
    have : dσ = v.2 * K.D a0 := by
      dsimp only [dσ]
      rw [show v = v.2 • ((0 : ℝ), (1 : ℝ)) from Prod.ext (by simp [hv1_0]) (by simp),
          map_smul, hd_σ, smul_eq_mul]
      simp [SuspCtx.gL_ext, SuspCtx.gR_ext, SuspCtx.gJ_ext, SuspCtx.D, SuspCtx.gL, SuspCtx.gR, ha0.1, a0]
    rw [hdσ0] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hD_q.ne'
  exact sub_eq_zero.mp (Prod.ext hv1_0 hv2_0)

private lemma SuspCtx.strip_samePoint (K : SuspCtx A I G R₀ S O μ ε) :
    ∀ a ∈ band, ∀ b ∈ band, samePoint K.T (K.strip.path a) (K.strip.path b) ↔
      (∃ m : ℤ, b.1 = a.1 + m) ∧ a.2 = b.2 := by
  have hM := K.hM_ge
  have hθ_in_Ico : ∀ {v r : ℝ}, v ∈ K.dom_v → r ∈ Ico 0 (K.τ v) → (K.γF v r).1 ∈ Ico (0 : ℝ) 1 := by
    intro v r hv hr
    have hfl := (K.flight_end hv).1
    have hmono := K.flight_strictMono hv
    have h0 : (K.γF v 0).1 = 0 := congrArg Prod.fst hfl.2.1
    have h1 : (K.γF v (K.τ v)).1 = 1 := congrArg Prod.fst hfl.2.2.1
    exact ⟨h0 ▸ hmono.monotoneOn ⟨le_rfl, hfl.1.le⟩ ⟨hr.1, hr.2.le⟩ hr.1,
           h1 ▸ hmono ⟨hr.1, hr.2.le⟩ ⟨hfl.1.le, le_rfl⟩ hr.2⟩
  have hlocate : ∀ a ∈ band,
      let a0 := a.1 - (⌊a.1⌋ : ℝ)
      ∃ (j : ℤ) (r : ℝ), -(O.m_out μ ε : ℤ) + 1 ≤ j ∧ j ≤ (O.m_out μ ε : ℤ) - 2 ∧
        r ∈ Ico 0 (K.τ (a0 + (j : ℝ))) ∧
        K.gL a0 + a.2 * K.D a0 = K.Thit a0 j + r ∧
        K.strip.path a = deckZ K.T (j - ⌊a.1⌋) (K.γF (a0 + (j : ℝ)) r) := fun a ha => by
    dsimp only
    let a0 := a.1 - (⌊a.1⌋ : ℝ)
    have ha0 : a0 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le a.1), by linarith only [Int.lt_floor_add_one a.1]⟩
    have ha0_cc : a0 ∈ Icc (0 : ℝ) 1 := ⟨ha0.1, ha0.2.le⟩
    have ha0_w : a0 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by linarith only [ha0.1], by linarith only [ha0.2]⟩
    set σ := K.gL a0 + a.2 * K.D a0
    have hD_p := K.D_pos ha0_cc
    have hL := (K.gJ_range (j := K.jL) (by dsimp [SuspCtx.jL]; omega) (by dsimp [SuspCtx.jL]; omega) ha0_cc).1
    have hR := (K.gJ_range (j := K.jR) (by dsimp [SuspCtx.jR]; omega) (by dsimp [SuspCtx.jR]; omega) ha0_cc).2
    dsimp only [SuspCtx.gL, SuspCtx.gR, SuspCtx.D, SuspCtx.jL, SuspCtx.jR] at hL hR hD_p σ ⊢
    rw [show -(O.m_out μ ε : ℤ) + 2 - 1 = -(O.m_out μ ε : ℤ) + 1 by ring] at hL
    have hσ_b : σ ∈ Icc (K.Thit a0 (-(O.m_out μ ε : ℤ) + 1)) (K.Thit a0 ((O.m_out μ ε : ℤ) - 2)) := by
      have ha1 : (0 : ℝ) ≤ a.2 := ha.1
      have ha2 : a.2 ≤ (1 : ℝ) := ha.2
      change K.Thit a0 (-(O.m_out μ ε : ℤ) + 1) ≤ K.gJ (-(O.m_out μ ε : ℤ) + 2) a0 + a.2 * (K.gJ ((O.m_out μ ε : ℤ) - 2) a0 - K.gJ (-(O.m_out μ ε : ℤ) + 2) a0) ∧
             K.gJ (-(O.m_out μ ε : ℤ) + 2) a0 + a.2 * (K.gJ ((O.m_out μ ε : ℤ) - 2) a0 - K.gJ (-(O.m_out μ ε : ℤ) + 2) a0) ≤ K.Thit a0 ((O.m_out μ ε : ℤ) - 2)
      exact ⟨by nlinarith only [hL, ha1, hD_p], by nlinarith only [hR, ha2, hD_p]⟩
    have hex_j : ∃ j : ℤ, -(O.m_out μ ε : ℤ) + 1 ≤ j ∧ j ≤ (O.m_out μ ε : ℤ) - 2 ∧
        σ ∈ Ico (K.Thit a0 j) (K.Thit a0 (j + 1)) := by
      by_cases htop : σ = K.Thit a0 ((O.m_out μ ε : ℤ) - 2)
      · have hdom_t := K.dom_iv ha0_w (i := (O.m_out μ ε : ℤ) - 2) (by omega) le_rfl
        have hτ_t := K.hτ_min.trans_le (K.flight_end hdom_t).2.1
        exact ⟨(O.m_out μ ε : ℤ) - 2, by omega, le_rfl, htop.symm.le,
          by rw [htop, K.Thit_succ]; linarith only [hτ_t]⟩
      · have hlt : σ < K.Thit a0 ((O.m_out μ ε : ℤ) - 2) := lt_of_le_of_ne hσ_b.2 htop
        have hfind : ∀ (n : ℕ), n ≤ 2 * O.m_out μ ε - 3 →
            σ ∈ Ico (K.Thit a0 (-(O.m_out μ ε : ℤ) + 1)) (K.Thit a0 (-(O.m_out μ ε : ℤ) + 1 + (n : ℤ))) →
            ∃ j : ℤ, -(O.m_out μ ε : ℤ) + 1 ≤ j ∧ j < -(O.m_out μ ε : ℤ) + 1 + (n : ℤ) ∧
              σ ∈ Ico (K.Thit a0 j) (K.Thit a0 (j + 1)) := by
          intro n; induction n with
          | zero => intro _ h; simp at h
          | succ n ih =>
            intro hn h
            by_cases h1 : σ < K.Thit a0 (-(O.m_out μ ε : ℤ) + 1 + (n : ℤ))
            · obtain ⟨j, hj1, hj2, hjs⟩ := ih (by omega) ⟨h.1, h1⟩
              exact ⟨j, hj1, by omega, hjs⟩
            · refine ⟨-(O.m_out μ ε : ℤ) + 1 + (n : ℤ), by omega, by omega, le_of_not_gt h1, ?_⟩
              simpa only [show -(O.m_out μ ε : ℤ) + 1 + (n : ℤ) + 1 = -(O.m_out μ ε : ℤ) + 1 + ((n + 1 : ℕ) : ℤ) by push_cast; ring] using h.2
        obtain ⟨j, hj1, hj2, hjs⟩ := hfind (2 * O.m_out μ ε - 3) le_rfl
          ⟨hσ_b.1, by convert hlt using 2; omega⟩
        exact ⟨j, hj1, by omega, hjs⟩
    obtain ⟨j, hj1, hj2, hjσ⟩ := hex_j
    have hτ_eq := K.Thit_succ a0 j
    refine ⟨j, σ - K.Thit a0 j, hj1, hj2, ⟨sub_nonneg.mpr hjσ.1, by linarith only [hjσ.2, hτ_eq]⟩, by ring, ?_⟩
    dsimp only [SuspCtx.strip]
    rw [K.orb_eq_on ha0_w (by omega) hj2 ⟨hjσ.1, hjσ.2.le⟩,
        deckZ_add K.T K.hseam, show -⌊a.1⌋ + j = j - ⌊a.1⌋ by ring]
  intro a ha b hb
  constructor
  · intro hsp
    rw [samePoint_iff_deckZ] at hsp
    obtain ⟨k, hk⟩ := hsp
    obtain ⟨ja, ra, hja1, hja2, hra, hσa, hpa⟩ := hlocate a ha
    obtain ⟨jb, rb, hjb1, hjb2, hrb, hσb, hpb⟩ := hlocate b hb
    set a0 := a.1 - (⌊a.1⌋ : ℝ)
    set b0 := b.1 - (⌊b.1⌋ : ℝ)
    have ha0 : a0 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le a.1), by linarith only [Int.lt_floor_add_one a.1]⟩
    have hb0 : b0 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le b.1), by linarith only [Int.lt_floor_add_one b.1]⟩
    have hva := K.dom_iv (a := a0) ⟨by linarith only [ha0.1], by linarith only [ha0.2]⟩ (i := ja) (by omega) hja2
    have hvb := K.dom_iv (a := b0) ⟨by linarith only [hb0.1], by linarith only [hb0.2]⟩ (i := jb) (by omega) hjb2
    rw [hpa, hpb, deckZ_add K.T K.hseam] at hk
    have hθa := hθ_in_Ico hva hra
    have hθb := hθ_in_Ico hvb hrb
    have hfst := congrArg Prod.fst hk
    dsimp only [deckZ] at hfst
    have hint_eq : jb - ⌊b.1⌋ = k + (ja - ⌊a.1⌋) := by
      have h1 : ⌊(K.γF (b0 + (jb : ℝ)) rb).1 + ((jb - ⌊b.1⌋ : ℤ) : ℝ)⌋ = jb - ⌊b.1⌋ :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [hθb.1], by push_cast; linarith only [hθb.2]⟩
      have h2 : ⌊(K.γF (a0 + (ja : ℝ)) ra).1 + ((k + (ja - ⌊a.1⌋) : ℤ) : ℝ)⌋ = k + (ja - ⌊a.1⌋) :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [hθa.1], by push_cast; linarith only [hθa.2]⟩
      rw [← h1, hfst, h2]
    rw [hint_eq] at hk
    have hpt_eq := deckZ_inj K.T K.hseam (k + (ja - ⌊a.1⌋)) hk
    have hfla := (K.flight_end hva).1
    have hflb := (K.flight_end hvb).1
    have hmin_r : 0 ≤ min ra rb := le_min hra.1 hrb.1
    have hback := ode_unique_on_Icc_right (V := K.T.field) K.hU_open K.hfield_cd hmin_r
      (γ₁ := fun t => K.γF (b0 + (jb : ℝ)) (rb - min ra rb + t))
      (γ₂ := fun t => K.γF (a0 + (ja : ℝ)) (ra - min ra rb + t))
      (fun t ht => ⟨trivial, (hflb.2.2.2 _ ⟨by linarith only [ht.1, min_le_right ra rb], by linarith only [ht.2, hrb.2]⟩).1⟩)
      (fun t ht => ⟨trivial, (hfla.2.2.2 _ ⟨by linarith only [ht.1, min_le_left ra rb], by linarith only [ht.2, hra.2]⟩).1⟩)
      (fun t ht => by
        have hmaps : MapsTo (fun u : ℝ => rb - min ra rb + u) (Icc 0 (min ra rb)) (Icc 0 (K.τ (b0 + (jb : ℝ)))) :=
          fun u hu => ⟨by linarith only [hu.1, min_le_right ra rb], by linarith only [hu.2, hrb.2]⟩
        have hlin : HasDerivWithinAt (fun u : ℝ => rb - min ra rb + u) 1 (Icc 0 (min ra rb)) t :=
          ((hasDerivAt_const t (rb - min ra rb)).add (hasDerivAt_id' t)).hasDerivWithinAt.congr_deriv (by ring)
        have hgd := (hflb.2.2.2 _ (hmaps ht)).2.2.hasDerivWithinAt.scomp t hlin hmaps
        simpa only [Function.comp_def, one_smul] using hgd)
      (fun t ht => by
        have hmaps : MapsTo (fun u : ℝ => ra - min ra rb + u) (Icc 0 (min ra rb)) (Icc 0 (K.τ (a0 + (ja : ℝ)))) :=
          fun u hu => ⟨by linarith only [hu.1, min_le_left ra rb], by linarith only [hu.2, hra.2]⟩
        have hlin : HasDerivWithinAt (fun u : ℝ => ra - min ra rb + u) 1 (Icc 0 (min ra rb)) t :=
          ((hasDerivAt_const t (ra - min ra rb)).add (hasDerivAt_id' t)).hasDerivWithinAt.congr_deriv (by ring)
        have hgd := (hfla.2.2.2 _ (hmaps ht)).2.2.hasDerivWithinAt.scomp t hlin hmaps
        simpa only [Function.comp_def, one_smul] using hgd)
      (by simpa only [sub_add_cancel] using hpt_eq) 0 ⟨le_rfl, hmin_r⟩
    simp only [add_zero] at hback
    have h0a : (K.γF (a0 + (ja : ℝ)) 0).1 = 0 := congrArg Prod.fst hfla.2.1
    have h0b : (K.γF (b0 + (jb : ℝ)) 0).1 = 0 := congrArg Prod.fst hflb.2.1
    have hr_eq : ra = rb := by
      rcases lt_trichotomy ra rb with hlt | heq | hgt
      · have hb0_eq : (K.γF (b0 + (jb : ℝ)) (rb - ra)).1 = 0 := by
          have hh := congrArg Prod.fst hback; rw [min_eq_left hlt.le, sub_self, h0a] at hh; exact hh
        have hh := K.flight_strictMono hvb ⟨le_rfl, hflb.1.le⟩ ⟨by linarith only [hlt], by linarith only [hrb.2, hra.1]⟩ (sub_pos.mpr hlt)
        dsimp only at hh; rw [h0b, hb0_eq] at hh; exact absurd hh (lt_irrefl 0)
      · exact heq
      · have ha0_eq : (K.γF (a0 + (ja : ℝ)) (ra - rb)).1 = 0 := by
          have hh := congrArg Prod.fst hback; rw [min_eq_right hgt.le, sub_self, h0b] at hh; exact hh.symm
        have hh := K.flight_strictMono hva ⟨le_rfl, hfla.1.le⟩ ⟨by linarith only [hgt], by linarith only [hra.2, hrb.1]⟩ (sub_pos.mpr hgt)
        dsimp only at hh; rw [h0a, ha0_eq] at hh; exact absurd hh (lt_irrefl 0)
    rw [hr_eq, min_self, sub_self, hfla.2.1, hflb.2.1] at hback
    have hγ_eq : O.γ_ext μ ε (b0 + (jb : ℝ)) = O.γ_ext μ ε (a0 + (ja : ℝ)) :=
      congrArg Subtype.val (K.hexact.2.2.2.1.injective
        (a₁ := ⟨_, K.hexact.2.2.1 (K.dom_v_box hvb)⟩)
        (a₂ := ⟨_, K.hexact.2.2.1 (K.dom_v_box hva)⟩) (congrArg Prod.snd hback))
    have hv_eq : b0 + (jb : ℝ) = a0 + (ja : ℝ) :=
      O.hγ_inj μ K.hμ ε K.hε ⟨hvb.1, by linarith only [hvb.2]⟩ ⟨hva.1, by linarith only [hva.2]⟩ hγ_eq
    have hj_eq : jb = ja := by
      have h1 : ⌊b0 + (jb : ℝ)⌋ = jb := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [hb0.1], by push_cast; linarith only [hb0.2]⟩
      have h2 : ⌊a0 + (ja : ℝ)⌋ = ja := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ha0.1], by push_cast; linarith only [ha0.2]⟩
      rw [← h1, hv_eq, h2]
    have ha0_eq : a0 = b0 := by rw [hj_eq] at hv_eq; linarith only [hv_eq]
    refine ⟨⟨⌊b.1⌋ - ⌊a.1⌋, by dsimp only [a0, b0] at ha0_eq; push_cast; linarith only [ha0_eq]⟩, ?_⟩
    have hσ_eq : K.gL a0 + a.2 * K.D a0 = K.gL a0 + b.2 * K.D a0 := by
      rw [hσa, ha0_eq, ← hj_eq, hr_eq, ← hσb, ← ha0_eq]
    exact mul_right_cancel₀ (K.D_pos ⟨ha0.1, ha0.2.le⟩).ne' (add_left_cancel hσ_eq)
  · rintro ⟨⟨m, hm⟩, h2⟩
    rw [samePoint_iff_deckZ]
    refine ⟨-m, ?_⟩
    have hfl : ⌊b.1⌋ = ⌊a.1⌋ + m := by rw [hm]; exact Int.floor_add_intCast a.1 m
    have hab0 : b.1 - (⌊b.1⌋ : ℝ) = a.1 - (⌊a.1⌋ : ℝ) := by rw [hfl, hm]; push_cast; ring
    dsimp only [SuspCtx.strip]; rw [hab0, hfl, h2, deckZ_add K.T K.hseam]
    congr 1; ring

private lemma SuspCtx.strip_annulus (K : SuspCtx A I G R₀ S O μ ε) : annulus K.T K.strip :=
  ⟨fun q hq => by
    obtain ⟨_, _, hcd, hreg, hpos, hD, hder⟩ := K.strip_local_near hq
    exact ⟨hcd, K.strip_fderiv_inj hq, hreg, hpos, hD, hder⟩,
   K.strip_samePoint⟩

private lemma SuspCtx.strip_hit_at (K : SuspCtx A I G R₀ S O μ ε)
    (a : ℝ) {j : ℤ} (hj1 : -(O.m_out μ ε : ℤ) + 1 ≤ j) (hj2 : j ≤ (O.m_out μ ε : ℤ) - 2) :
    let a0 := a - (⌊a⌋ : ℝ)
    let t := (K.Thit a0 j - K.gL a0) / K.D a0
    hit K.strip a t ∧
    samePoint K.T (0, (A.a μ).s.embed ε (O.γ_ext μ ε (a0 + (j : ℝ)))) (K.strip.path (a, t)) := by
  intro a0 t
  have hM := K.hM_ge
  have ha0 : a0 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le a), by linarith only [Int.lt_floor_add_one a]⟩
  have hD_p := K.D_pos ⟨ha0.1, ha0.2.le⟩
  have ha0_w : a0 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by linarith only [ha0.1], by linarith only [ha0.2]⟩
  have hdom_j := K.dom_iv ha0_w (i := j) (by omega) hj2
  have harg : K.gL a0 + t * K.D a0 = K.Thit a0 j := by dsimp [t]; rw [div_mul_cancel₀ _ hD_p.ne', add_sub_cancel]
  have hpt : K.strip.path (a, t) = deckZ K.T (j - ⌊a⌋) (0, (A.a μ).s.embed ε (O.γ_ext μ ε (a0 + (j : ℝ)))) := by
    dsimp only [SuspCtx.strip]; rw [harg]
    rw [K.orb_eq_on ha0_w (by omega) hj2 ⟨le_rfl, by rw [K.Thit_succ]; linarith only [K.hτ_min, (K.flight_end hdom_j).2.1]⟩,
        sub_self, (K.flight_end hdom_j).1.2.1, deckZ_add K.T K.hseam]
    congr 1; ring
  exact ⟨⟨j - ⌊a⌋, by rw [hpt]; simp [deckZ]⟩, (samePoint_iff_deckZ K.T _ _).mpr ⟨j - ⌊a⌋, hpt⟩⟩

private lemma SuspCtx.strip_hit_classify (K : SuspCtx A I G R₀ S O μ ε)
    {a t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hh : hit K.strip a t) :
    let a0 := a - (⌊a⌋ : ℝ)
    ∃ j : ℤ, -(O.m_out μ ε : ℤ) + 1 ≤ j ∧ j ≤ (O.m_out μ ε : ℤ) - 2 ∧
      K.gL a0 + t * K.D a0 = K.Thit a0 j ∧
      samePoint K.T (0, (A.a μ).s.embed ε (O.γ_ext μ ε (a0 + (j : ℝ)))) (K.strip.path (a, t)) := by
  intro a0
  obtain ⟨m_h, hm_h⟩ := hh
  have hM := K.hM_ge
  have ha0 : a0 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le a), by linarith only [Int.lt_floor_add_one a]⟩
  have ha0_cc : a0 ∈ Icc (0 : ℝ) 1 := ⟨ha0.1, ha0.2.le⟩
  have ha0_w : a0 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by linarith only [ha0.1], by linarith only [ha0.2]⟩
  have hD_p := K.D_pos ha0_cc
  have hL := (K.gJ_range (j := K.jL) (by dsimp [SuspCtx.jL]; omega) (by dsimp [SuspCtx.jL]; omega) ha0_cc).1
  have hR := (K.gJ_range (j := K.jR) (by dsimp [SuspCtx.jR]; omega) (by dsimp [SuspCtx.jR]; omega) ha0_cc).2
  set σ := K.gL a0 + t * K.D a0
  have hσ_b : σ ∈ Icc (K.Thit a0 (-(O.m_out μ ε : ℤ) + 1)) (K.Thit a0 ((O.m_out μ ε : ℤ) - 2)) := by
    dsimp only [σ, SuspCtx.gL, SuspCtx.gR, SuspCtx.D, SuspCtx.jL, SuspCtx.jR] at hL hR hD_p ⊢
    rw [show -(O.m_out μ ε : ℤ) + 2 - 1 = -(O.m_out μ ε : ℤ) + 1 by ring] at hL
    exact ⟨by nlinarith only [hL, ht.1, hD_p], by nlinarith only [hR, ht.2, hD_p]⟩
  have hfind : ∃ j : ℤ, -(O.m_out μ ε : ℤ) + 1 ≤ j ∧ j ≤ (O.m_out μ ε : ℤ) - 2 ∧
      σ ∈ Icc (K.Thit a0 j) (K.Thit a0 (j + 1)) := by
    have hstep : ∀ (n : ℕ), 1 ≤ n → n ≤ 2 * O.m_out μ ε - 3 →
        ∀ s ∈ Icc (K.Thit a0 (-(O.m_out μ ε : ℤ) + 1)) (K.Thit a0 (-(O.m_out μ ε : ℤ) + 1 + (n : ℤ))),
        ∃ j : ℤ, -(O.m_out μ ε : ℤ) + 1 ≤ j ∧ j < -(O.m_out μ ε : ℤ) + 1 + (n : ℤ) ∧
          s ∈ Icc (K.Thit a0 j) (K.Thit a0 (j + 1)) := by
      intro n; induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro _ hn s hs
        by_cases h1 : n = 0
        · subst h1; exact ⟨-(O.m_out μ ε : ℤ) + 1, le_rfl, by omega, by simpa using hs⟩
        · by_cases hle : s ≤ K.Thit a0 (-(O.m_out μ ε : ℤ) + 1 + (n : ℤ))
          · obtain ⟨j, hj1, hj2, hjs⟩ := ih (by omega) (by omega) s ⟨hs.1, hle⟩
            exact ⟨j, hj1, by omega, hjs⟩
          · refine ⟨-(O.m_out μ ε : ℤ) + 1 + (n : ℤ), by omega, by omega, le_of_not_ge hle, ?_⟩
            simpa only [show -(O.m_out μ ε : ℤ) + 1 + (n : ℤ) + 1 = -(O.m_out μ ε : ℤ) + 1 + ((n + 1 : ℕ) : ℤ) by push_cast; ring] using hs.2
    obtain ⟨j, hj1, hj2, hjs⟩ := hstep (2 * O.m_out μ ε - 3) (by omega) le_rfl σ ⟨hσ_b.1, by convert hσ_b.2 using 2; omega⟩
    exact ⟨j, hj1, by omega, hjs⟩
  obtain ⟨j, hj1, hj2, hjσ⟩ := hfind
  have hdom_j := K.dom_iv ha0_w (i := j) (by omega) hj2
  have hpt : K.strip.path (a, t) = deckZ K.T (j - ⌊a⌋) (K.γF (a0 + (j : ℝ)) (σ - K.Thit a0 j)) := by
    dsimp only [SuspCtx.strip]
    rw [K.orb_eq_on ha0_w (by omega) hj2 hjσ, deckZ_add K.T K.hseam, show -⌊a⌋ + j = j - ⌊a⌋ by ring]
  have hfl := (K.flight_end hdom_j).1
  have hτ_eq := K.Thit_succ a0 j
  have hr_in : σ - K.Thit a0 j ∈ Icc 0 (K.τ (a0 + (j : ℝ))) := ⟨sub_nonneg.mpr hjσ.1, by linarith only [hjσ.2, hτ_eq]⟩
  have hθ_int : (K.γF (a0 + (j : ℝ)) (σ - K.Thit a0 j)).1 = ((m_h - (j - ⌊a⌋) : ℤ) : ℝ) := by
    have hh := congrArg Prod.fst hpt; rw [hm_h] at hh; dsimp only [deckZ] at hh; push_cast at hh ⊢; linarith only [hh]
  have hmono := K.flight_strictMono hdom_j
  have h0f : (K.γF (a0 + (j : ℝ)) 0).1 = 0 := congrArg Prod.fst hfl.2.1
  have h1f : (K.γF (a0 + (j : ℝ)) (K.τ (a0 + (j : ℝ)))).1 = 1 := congrArg Prod.fst hfl.2.2.1
  have hθ_lo : 0 ≤ (K.γF (a0 + (j : ℝ)) (σ - K.Thit a0 j)).1 := h0f ▸ hmono.monotoneOn ⟨le_rfl, hfl.1.le⟩ hr_in hr_in.1
  have hθ_hi : (K.γF (a0 + (j : ℝ)) (σ - K.Thit a0 j)).1 ≤ 1 := h1f ▸ hmono.monotoneOn hr_in ⟨hfl.1.le, le_rfl⟩ hr_in.2
  by_cases hθ0 : (K.γF (a0 + (j : ℝ)) (σ - K.Thit a0 j)).1 = 0
  · have hr0 : σ - K.Thit a0 j = 0 := by
      by_contra hne
      have hh := hmono ⟨le_rfl, hfl.1.le⟩ hr_in (lt_of_le_of_ne hr_in.1 (Ne.symm hne))
      dsimp only at hh; rw [h0f, hθ0] at hh; exact absurd hh (lt_irrefl 0)
    refine ⟨j, hj1, hj2, by linarith only [hr0], (samePoint_iff_deckZ K.T _ _).mpr ⟨j - ⌊a⌋, ?_⟩⟩
    rw [hpt, hr0, hfl.2.1]
  · have hθ1 : (K.γF (a0 + (j : ℝ)) (σ - K.Thit a0 j)).1 = 1 := by
      have h1 : 0 < ((m_h - (j - ⌊a⌋) : ℤ) : ℝ) := lt_of_le_of_ne (by linarith only [hθ_lo, hθ_int]) (by rw [← hθ_int]; exact Ne.symm hθ0)
      have h2 : ((m_h - (j - ⌊a⌋) : ℤ) : ℝ) ≤ 1 := by linarith only [hθ_hi, hθ_int]
      have : m_h - (j - ⌊a⌋) = 1 := by
        have : (0 : ℤ) < m_h - (j - ⌊a⌋) := by exact_mod_cast h1
        have : m_h - (j - ⌊a⌋) ≤ 1 := by exact_mod_cast h2
        omega
      rw [hθ_int, this]; norm_num
    have hr1 : σ - K.Thit a0 j = K.τ (a0 + (j : ℝ)) := by
      by_contra hne
      have hh := hmono hr_in ⟨hfl.1.le, le_rfl⟩ (lt_of_le_of_ne hr_in.2 hne)
      dsimp only at hh; rw [h1f, hθ1] at hh; exact absurd hh (lt_irrefl 1)
    have hσ_eq : σ = K.Thit a0 (j + 1) := by linarith only [hr1, hτ_eq]
    have hj1_le : j + 1 ≤ (O.m_out μ ε : ℤ) - 2 := by
      by_contra hgt; have hje : j = (O.m_out μ ε : ℤ) - 2 := by omega
      have h2 : K.Thit a0 (j + 1) = K.Thit a0 j + K.τ (a0 + (j : ℝ)) := K.Thit_succ a0 j
      rw [hje] at hσ_eq h2
      have hτp := K.hτ_min.trans_le (K.flight_end hdom_j).2.1
      rw [hje] at hτp
      linarith only [hσ_eq, hσ_b.2, h2, hτp]
    refine ⟨j + 1, by omega, hj1_le, hσ_eq, (samePoint_iff_deckZ K.T _ _).mpr ⟨j + 1 - ⌊a⌋, ?_⟩⟩
    rw [hpt, hr1, (K.flight_end hdom_j).2.2, deckZ_add K.T K.hseam]
    rw [show j - ⌊a⌋ + 1 = j + 1 - ⌊a⌋ by ring, show a0 + (j : ℝ) + 1 = a0 + ((j + 1 : ℤ) : ℝ) by push_cast; ring]

private lemma SuspCtx.M_sub_N (K : SuspCtx A I G R₀ S O μ ε) :
    (O.n_in μ ε : ℤ) + 4 ≤ (O.m_out μ ε : ℤ) := by
  have hgap := O.hband_gap μ K.hμ ε K.hε
  have hlt : (O.n_in μ ε : ℝ) + 4 ≤ (O.m_out μ ε : ℝ) := by
    by_contra hc; push Not at hc
    have h1 : O.m_out μ ε ≤ O.n_in μ ε + 3 := by
      have : O.m_out μ ε < O.n_in μ ε + 4 := by exact_mod_cast hc
      omega
    have h2 : (O.m_out μ ε : ℝ) - (O.n_in μ ε : ℝ) - 3 ≤ 0 := by
      have : (O.m_out μ ε : ℝ) ≤ (O.n_in μ ε : ℝ) + 3 := by exact_mod_cast h1
      linarith only [this]
    linarith only [hgap.2, O.hc_cnt, mul_nonpos_of_nonpos_of_nonneg h2 K.hε.1.le]
  exact_mod_cast hlt

private lemma SuspCtx.strip_follows_L (K : SuspCtx A I G R₀ S O μ ε) (a : ℝ) :
    let a0 := a - (⌊a⌋ : ℝ)
    let b := (K.Thit a0 (-(O.m_out μ ε : ℤ) + 2) - K.gL a0) / K.D a0
    let c := (K.Thit a0 (-(O.n_in μ ε : ℤ) - 1) - K.gL a0) / K.D a0
    0 ≤ b ∧ b < c ∧ follows K.T (A.a μ).s ε (O.c_cnt * K.τ_min) K.strip a b c (S.p μ).left (S.L μ ε) := by
  intro a0 b c
  have hM := K.hM_ge
  have hN2 := O.hN_in_pos μ K.hμ ε K.hε
  have hMN := K.M_sub_N
  have hgap := O.hband_gap μ K.hμ ε K.hε
  have ha0 : a0 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le a), by linarith only [Int.lt_floor_add_one a]⟩
  have ha0_cc : a0 ∈ Icc (0 : ℝ) 1 := ⟨ha0.1, ha0.2.le⟩
  have ha0_w : a0 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by linarith only [ha0.1], by linarith only [ha0.2]⟩
  have hD_p := K.D_pos ha0_cc
  have hL_hi := (K.gJ_range (j := K.jL) (by dsimp [SuspCtx.jL]; omega) (by dsimp [SuspCtx.jL]; omega) ha0_cc).2
  have hR_lo := (K.gJ_range (j := K.jR) (by dsimp [SuspCtx.jR]; omega) (by dsimp [SuspCtx.jR]; omega) ha0_cc).1
  dsimp only [SuspCtx.jL, SuspCtx.jR] at hL_hi hR_lo
  have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hL_hi) hD_p.le
  set j1 : ℤ := -(O.m_out μ ε : ℤ) + 2
  set j2 : ℤ := -(O.n_in μ ε : ℤ) - 1
  have htm := K.Thit_strictMono (a := a0) (j₁ := j1) (j₂ := j2)
    (fun i hi1 hi2 => K.dom_iv ha0_w (by omega) (by omega)) (by omega)
  have hdiff_j : ((j2 - j1 : ℤ) : ℝ) = (O.m_out μ ε : ℝ) - (O.n_in μ ε : ℝ) - 3 := by dsimp [j1, j2]; push_cast; ring
  rw [hdiff_j] at htm
  have hdiff_pos : 0 < (O.m_out μ ε : ℝ) - (O.n_in μ ε : ℝ) - 3 := by
    have : (1 : ℝ) ≤ (O.m_out μ ε : ℝ) - (O.n_in μ ε : ℝ) - 3 := by
      have : (O.n_in μ ε : ℝ) + 4 ≤ (O.m_out μ ε : ℝ) := by exact_mod_cast hMN
      linarith only [this]
    linarith only [this]
  have hbc : b < c := (div_lt_div_iff_of_pos_right hD_p).mpr (by linarith only [htm, mul_pos hdiff_pos K.hτ_min])
  have hc_le1 : c ≤ 1 := (div_le_one hD_p).mpr (by
    have hm := K.Thit_strictMono (a := a0) (j₁ := j2) (j₂ := (O.m_out μ ε : ℤ) - 3)
      (fun i hi1 hi2 => K.dom_iv ha0_w (by omega) (by omega)) (by omega)
    have hp : (0 : ℝ) < (((O.m_out μ ε : ℤ) - 3 - j2 : ℤ) : ℝ) * K.τ_min :=
      mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < (O.m_out μ ε : ℤ) - 3 - j2)) K.hτ_min
    have hR' : K.Thit a0 ((O.m_out μ ε : ℤ) - 3) ≤ K.gR a0 := by
      rw [show K.gR a0 = K.gJ ((O.m_out μ ε : ℤ) - 2) a0 from rfl]
      rw [show (O.m_out μ ε : ℤ) - 3 = (O.m_out μ ε : ℤ) - 2 - 1 by ring]
      exact hR_lo
    dsimp only [SuspCtx.D]
    linarith only [hm, hR', hp])
  have htime : O.c_cnt * K.τ_min ≤ ε * K.strip.duration a * (c - b) := by
    have hcb : K.strip.duration a * (c - b) = K.Thit a0 j2 - K.Thit a0 j1 := by
      change K.D a0 * ((K.Thit a0 j2 - K.gL a0) / K.D a0 - (K.Thit a0 j1 - K.gL a0) / K.D a0) = K.Thit a0 j2 - K.Thit a0 j1
      field_simp [hD_p.ne']; ring
    rw [mul_assoc, hcb]
    calc O.c_cnt * K.τ_min ≤ (((O.m_out μ ε : ℝ) - (O.n_in μ ε : ℝ) - 3) * ε) * K.τ_min :=
          mul_le_mul_of_nonneg_right hgap.2 K.hτ_min.le
      _ = ε * (((O.m_out μ ε : ℝ) - (O.n_in μ ε : ℝ) - 3) * K.τ_min) := by ring
      _ ≤ ε * (K.Thit a0 j2 - K.Thit a0 j1) := mul_le_mul_of_nonneg_left (by linarith only [htm]) K.hε.1.le
  refine ⟨hb0, hbc, (K.strip_hit_at a (j := j1) (by omega) (by omega)).1,
    (K.strip_hit_at a (j := j2) (by omega) (by omega)).1, htime, ?_⟩
  intro t ht hh
  obtain ⟨j, hj1, hj2, hσj, hsp⟩ := K.strip_hit_classify ⟨hb0.trans ht.1, ht.2.trans hc_le1⟩ hh
  have hTh_lo : K.Thit a0 j1 ≤ K.Thit a0 j := by
    have hh := (div_le_iff₀ hD_p).mp (show (K.Thit a0 j1 - K.gL a0) / K.D a0 ≤ t from ht.1); linarith only [hh, hσj]
  have hTh_hi : K.Thit a0 j ≤ K.Thit a0 j2 := by
    have hh := (le_div_iff₀ hD_p).mp (show t ≤ (K.Thit a0 j2 - K.gL a0) / K.D a0 from ht.2); linarith only [hh, hσj]
  have hjj1 : j1 ≤ j := by
    by_contra hlt; push Not at hlt
    have hm := K.Thit_strictMono (a := a0) (j₁ := j) (j₂ := j1) (fun i hi1 hi2 => K.dom_iv ha0_w (by omega) (by omega)) hlt
    have hp : (0 : ℝ) < ((j1 - j : ℤ) : ℝ) * K.τ_min := mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < j1 - j)) K.hτ_min
    linarith only [hm, hTh_lo, hp]
  have hjj2 : j ≤ j2 := by
    by_contra hgt; push Not at hgt
    have hm := K.Thit_strictMono (a := a0) (j₁ := j2) (j₂ := j) (fun i hi1 hi2 => K.dom_iv ha0_w (by omega) (by omega)) hgt
    have hp : (0 : ℝ) < ((j - j2 : ℤ) : ℝ) * K.τ_min := mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < j - j2)) K.hτ_min
    linarith only [hm, hTh_hi, hp]
  have hjj1_r : -(O.m_out μ ε : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hjj1
  have hjj2_r : (j : ℝ) ≤ -(O.n_in μ ε : ℝ) - 1 := by exact_mod_cast hjj2
  have hL := O.hγ_L μ K.hμ ε K.hε (a0 + (j : ℝ)) ⟨by linarith only [ha0.1, hjj1_r], by linarith only [ha0.2, hjj2_r]⟩
  exact ⟨base (O.γ_ext μ ε (a0 + (j : ℝ))), hL.1, by rwa [← hL.2]⟩

private lemma SuspCtx.strip_follows_R (K : SuspCtx A I G R₀ S O μ ε) (a : ℝ) :
    let a0 := a - (⌊a⌋ : ℝ)
    let d_t := (K.Thit a0 (O.n_in μ ε : ℤ) - K.gL a0) / K.D a0
    let e_t := (K.Thit a0 ((O.m_out μ ε : ℤ) - 3) - K.gL a0) / K.D a0
    d_t < e_t ∧ e_t ≤ 1 ∧ follows K.T (A.a μ).s ε (O.c_cnt * K.τ_min) K.strip a d_t e_t (S.p μ).right (S.R μ ε) := by
  intro a0 d_t e_t
  have hM := K.hM_ge
  have hN2 := O.hN_in_pos μ K.hμ ε K.hε
  have hMN := K.M_sub_N
  have hgap := O.hband_gap μ K.hμ ε K.hε
  have ha0 : a0 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le a), by linarith only [Int.lt_floor_add_one a]⟩
  have ha0_cc : a0 ∈ Icc (0 : ℝ) 1 := ⟨ha0.1, ha0.2.le⟩
  have ha0_w : a0 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by linarith only [ha0.1], by linarith only [ha0.2]⟩
  have hD_p := K.D_pos ha0_cc
  have hL_hi := (K.gJ_range (j := K.jL) (by dsimp [SuspCtx.jL]; omega) (by dsimp [SuspCtx.jL]; omega) ha0_cc).2
  have hR_lo := (K.gJ_range (j := K.jR) (by dsimp [SuspCtx.jR]; omega) (by dsimp [SuspCtx.jR]; omega) ha0_cc).1
  set j3 : ℤ := (O.n_in μ ε : ℤ)
  set j4 : ℤ := (O.m_out μ ε : ℤ) - 3
  have htm := K.Thit_strictMono (a := a0) (j₁ := j3) (j₂ := j4)
    (fun i hi1 hi2 => K.dom_iv ha0_w (by omega) (by omega)) (by omega)
  have hdiff_j : ((j4 - j3 : ℤ) : ℝ) = (O.m_out μ ε : ℝ) - (O.n_in μ ε : ℝ) - 3 := by dsimp [j3, j4]; push_cast; ring
  rw [hdiff_j] at htm
  have hdiff_pos : 0 < (O.m_out μ ε : ℝ) - (O.n_in μ ε : ℝ) - 3 := by
    have hmn_r : (O.n_in μ ε : ℝ) + 4 ≤ (O.m_out μ ε : ℝ) := by exact_mod_cast K.M_sub_N
    linarith only [hmn_r]
  have hde : d_t < e_t := (div_lt_div_iff_of_pos_right hD_p).mpr (by linarith only [htm, mul_pos hdiff_pos K.hτ_min])
  have he1 : e_t ≤ 1 := (div_le_one hD_p).mpr (by
    have hR' : K.Thit a0 ((O.m_out μ ε : ℤ) - 3) ≤ K.gR a0 := by
      rw [show K.gR a0 = K.gJ ((O.m_out μ ε : ℤ) - 2) a0 from rfl]
      rw [show (O.m_out μ ε : ℤ) - 3 = (O.m_out μ ε : ℤ) - 2 - 1 by ring]
      exact hR_lo
    dsimp only [SuspCtx.D]; linarith only [hR'])
  have hd0 : 0 ≤ d_t := div_nonneg (by
    have hm := K.Thit_strictMono (a := a0) (j₁ := -(O.m_out μ ε : ℤ) + 2) (j₂ := j3)
      (fun i hi1 hi2 => K.dom_iv ha0_w (by omega) (by omega)) (by omega)
    have hp : (0 : ℝ) < ((j3 - (-(O.m_out μ ε : ℤ) + 2) : ℤ) : ℝ) * K.τ_min :=
      mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < j3 - (-(O.m_out μ ε : ℤ) + 2))) K.hτ_min
    have hL' : K.gL a0 ≤ K.Thit a0 (-(O.m_out μ ε : ℤ) + 2) := hL_hi
    linarith only [hm, hL', hp]) hD_p.le
  have htime : O.c_cnt * K.τ_min ≤ ε * K.strip.duration a * (e_t - d_t) := by
    have hed : K.strip.duration a * (e_t - d_t) = K.Thit a0 j4 - K.Thit a0 j3 := by
      change K.D a0 * ((K.Thit a0 j4 - K.gL a0) / K.D a0 - (K.Thit a0 j3 - K.gL a0) / K.D a0) = K.Thit a0 j4 - K.Thit a0 j3
      field_simp [hD_p.ne']; ring
    rw [mul_assoc, hed]
    calc O.c_cnt * K.τ_min ≤ (((O.m_out μ ε : ℝ) - (O.n_in μ ε : ℝ) - 3) * ε) * K.τ_min :=
          mul_le_mul_of_nonneg_right hgap.2 K.hτ_min.le
      _ = ε * (((O.m_out μ ε : ℝ) - (O.n_in μ ε : ℝ) - 3) * K.τ_min) := by ring
      _ ≤ ε * (K.Thit a0 j4 - K.Thit a0 j3) := mul_le_mul_of_nonneg_left (by linarith only [htm]) K.hε.1.le
  refine ⟨hde, he1, (K.strip_hit_at a (j := j3) (by omega) (by omega)).1,
    (K.strip_hit_at a (j := j4) (by omega) (by omega)).1, htime, ?_⟩
  intro t ht hh
  obtain ⟨j, hj1, hj2, hσj, hsp⟩ := K.strip_hit_classify ⟨hd0.trans ht.1, ht.2.trans he1⟩ hh
  have hTh_lo : K.Thit a0 j3 ≤ K.Thit a0 j := by
    have hh := (div_le_iff₀ hD_p).mp (show (K.Thit a0 j3 - K.gL a0) / K.D a0 ≤ t from ht.1); linarith only [hh, hσj]
  have hTh_hi : K.Thit a0 j ≤ K.Thit a0 j4 := by
    have hh := (le_div_iff₀ hD_p).mp (show t ≤ (K.Thit a0 j4 - K.gL a0) / K.D a0 from ht.2); linarith only [hh, hσj]
  have hjj3 : j3 ≤ j := by
    by_contra hlt; push Not at hlt
    have hm := K.Thit_strictMono (a := a0) (j₁ := j) (j₂ := j3) (fun i hi1 hi2 => K.dom_iv ha0_w (by omega) (by omega)) hlt
    have hp : (0 : ℝ) < ((j3 - j : ℤ) : ℝ) * K.τ_min := mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < j3 - j)) K.hτ_min
    linarith only [hm, hTh_lo, hp]
  have hjj4 : j ≤ j4 := by
    by_contra hgt; push Not at hgt
    have hm := K.Thit_strictMono (a := a0) (j₁ := j4) (j₂ := j) (fun i hi1 hi2 => K.dom_iv ha0_w (by omega) (by omega)) hgt
    have hp : (0 : ℝ) < ((j - j4 : ℤ) : ℝ) * K.τ_min := mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < j - j4)) K.hτ_min
    linarith only [hm, hTh_hi, hp]
  have hjj3_r : (O.n_in μ ε : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjj3
  have hjj4_r : (j : ℝ) ≤ (O.m_out μ ε : ℝ) - 3 := by exact_mod_cast hjj4
  have hR := O.hγ_R μ K.hμ ε K.hε (a0 + (j : ℝ)) ⟨by linarith only [ha0.1, hjj3_r], by linarith only [ha0.2, hjj4_r]⟩
  exact ⟨base (O.γ_ext μ ε (a0 + (j : ℝ))), hR.1, by rwa [← hR.2]⟩

private lemma SuspCtx.strip_mid_order (K : SuspCtx A I G R₀ S O μ ε) (a : ℝ) {j : ℤ}
    (h1 : -(O.n_in μ ε : ℤ) - 1 < j) (h2 : j < (O.n_in μ ε : ℤ)) :
    let a0 := a - (⌊a⌋ : ℝ)
    let b := (K.Thit a0 (-(O.m_out μ ε : ℤ) + 2) - K.gL a0) / K.D a0
    let c := (K.Thit a0 (-(O.n_in μ ε : ℤ) - 1) - K.gL a0) / K.D a0
    let t := (K.Thit a0 j - K.gL a0) / K.D a0
    let d_t := (K.Thit a0 (O.n_in μ ε : ℤ) - K.gL a0) / K.D a0
    let e_t := (K.Thit a0 ((O.m_out μ ε : ℤ) - 3) - K.gL a0) / K.D a0
    0 ≤ b ∧ b < c ∧ c < t ∧ t < d_t ∧ d_t < e_t ∧ e_t ≤ 1 := by
  dsimp only
  have hM := K.hM_ge
  have hMN := K.M_sub_N
  let a0 := a - (⌊a⌋ : ℝ)
  have ha0 : a0 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le a), by linarith only [Int.lt_floor_add_one a]⟩
  have ha0_w : a0 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨by linarith only [ha0.1], by linarith only [ha0.2]⟩
  have hD_p := K.D_pos ⟨ha0.1, ha0.2.le⟩
  have hlt_j : ∀ i k : ℤ, -(O.m_out μ ε : ℤ) + 1 ≤ i → i < k → k ≤ (O.m_out μ ε : ℤ) - 2 →
      (K.Thit a0 i - K.gL a0) / K.D a0 < (K.Thit a0 k - K.gL a0) / K.D a0 := fun i k hi hik hk =>
    (div_lt_div_iff_of_pos_right hD_p).mpr (by
      have hm := K.Thit_strictMono (a := a0) (j₁ := i) (j₂ := k) (fun m hm1 hm2 => K.dom_iv ha0_w (by omega) (by omega)) hik
      have hp : (0 : ℝ) < ((k - i : ℤ) : ℝ) * K.τ_min := mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < k - i)) K.hτ_min
      linarith only [hm, hp])
  exact ⟨(K.strip_follows_L a).1, (K.strip_follows_L a).2.1,
    hlt_j _ j (by omega) h1 (by omega), hlt_j j _ (by omega) h2 (by omega),
    (K.strip_follows_R a).1, (K.strip_follows_R a).2.1⟩

end SuspHelpers

/-- Construct the `C^1` embedded suspension strip satisfying both `passage` and `suspends`. -/
theorem exists_local_suspension {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : Data Λ E} {μ₀ : Λ} (A : AdaptedLocalData d μ₀) (I : A.HeightInverseData)
    (G : InwardGraphData A I) (R₀ : ℝ) (S : OutwardSheetData A I G R₀)
    (O : OutwardCurveData A I G R₀ S)
    {μ : Λ} (hμ : μ ∈ ball μ₀ O.δ_cur) (hflow : flowData d μ)
    {ε : ℝ} (hε : ε ∈ Ioo 0 O.ε_cur)
    {τ_min : ℝ} (hτ_min : 0 < τ_min)
    (hτ_lb : ∀ q ∈ (A.a μ).s.box, ∀ t γ, flight (d.tube μ ε) ((A.a μ).s.embed ε q) t γ → τ_min ≤ t) :
    ∃ A_strip : Strip E,
      passage (d.tube μ ε) (A.a μ).s ε S.C_out (O.c_cnt * τ_min) (S.p μ) (S.L μ ε) (S.R μ ε) A_strip ∧
      suspends (d.tube μ ε) (A.a μ) (S.p μ) (S.L μ ε) (S.R μ ε) ε R₀ (O.c_cnt * τ_min) (S.C.curve μ (Real.sqrt ε)) A_strip := by
  let K : SuspCtx A I G R₀ S O μ ε := ⟨hμ, hflow, hε, τ_min, hτ_min, hτ_lb⟩
  have hN2 := O.hN_in_pos μ hμ ε hε
  have hMN := K.M_sub_N
  have hμo := ball_subset_ball O.hδ_le hμ
  have hεo : ε ∈ Ioo 0 S.ε_out := ⟨hε.1, hε.2.trans_le O.hε_le⟩
  refine ⟨K.strip, ?_, ?_⟩
  · refine ⟨S.hsheet_L μ hμo ε hεo, S.hsheet_R μ hμo ε hεo, K.strip_annulus, fun a => ?_⟩
    constructor
    · intro t ht hh
      obtain ⟨j, hj1, hj2, _, hsp⟩ := K.strip_hit_classify ht hh
      let a0 := a - (⌊a⌋ : ℝ)
      have ha0 : a0 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le a), by linarith only [Int.lt_floor_add_one a]⟩
      have hj1_r : -(O.m_out μ ε : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj1
      have hj2_r : (j : ℝ) ≤ (O.m_out μ ε : ℝ) - 2 := by exact_mod_cast hj2
      have hmem := O.hγ_inter μ hμ ε hε (a0 + (j : ℝ)) ⟨by linarith only [ha0.1, hj1_r], by linarith only [ha0.2, hj2_r]⟩
      exact ⟨O.γ_ext μ ε (a0 + (j : ℝ)), hmem, hsp⟩
    · have hm := K.strip_mid_order a (j := 0) (by omega) (by omega)
      exact ⟨_, _, _, _, hm.1, hm.2.1, hm.2.2.1.trans hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2,
        (K.strip_follows_L a).2.2, (K.strip_follows_R a).2.2⟩
  · constructor
    · intro r hr
      obtain ⟨s, hs, hcs⟩ := O.hγ_central_of_r μ hμ ε hε r (abs_le.mp hr)
      let j : ℤ := ⌊s⌋
      let a : ℝ := s - (j : ℝ)
      have ha : a ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le s), by linarith only [Int.lt_floor_add_one s]⟩
      have hj_lo : -(O.n_in μ ε : ℤ) - 1 < j := by
        have : -(O.n_in μ ε : ℝ) - 1 < (j : ℝ) := by linarith only [hs.1, Int.lt_floor_add_one s]
        exact_mod_cast this
      have hj_hi : j < (O.n_in μ ε : ℤ) := by
        have : (j : ℝ) < (O.n_in μ ε : ℝ) := by linarith only [hs.2, Int.floor_le s]
        exact_mod_cast this
      have hfl_a : ⌊a⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; exact ha.1, by push_cast; linarith only [ha.2]⟩
      have hord := K.strip_mid_order a hj_lo hj_hi
      have hhit := K.strip_hit_at a (j := j) (by omega) (by omega)
      refine ⟨a, _, _, _, _, _, hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2,
        (K.strip_follows_L a).2.2, (K.strip_follows_R a).2.2, hhit.1, ?_⟩
      dsimp only [SuspCtx.T] at hhit
      simpa only [show a - (⌊a⌋ : ℝ) = a by simp [hfl_a], show a + (j : ℝ) = s by dsimp [a]; ring, hcs] using hhit.2
    · intro x
      let a0 := x - (⌊x⌋ : ℝ)
      have ha0 : a0 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x), by linarith only [Int.lt_floor_add_one x]⟩
      obtain ⟨r, hr, hcr⟩ := O.hγ_central_of_s μ hμ ε hε a0 ⟨ha0.1, ha0.2.le⟩
      have hord := K.strip_mid_order x (j := 0) (by omega) (by omega)
      have hhit := K.strip_hit_at x (j := 0) (by omega) (by omega)
      refine ⟨r, abs_le.mpr hr, _, _, _, _, _, hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2,
        (K.strip_follows_L x).2.2, (K.strip_follows_R x).2.2, hhit.1, ?_⟩
      have hh2 := hhit.2
      dsimp only [SuspCtx.T] at hh2
      rw [Int.cast_zero, add_zero] at hh2
      rw [← hcr]
      exact hh2

end Suspension

end Passage24.Proof
