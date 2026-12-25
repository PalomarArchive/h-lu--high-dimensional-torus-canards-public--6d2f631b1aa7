module

public import ToralFSN.TorusSuspension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Local uniqueness and exact count of invariant two-tori (§6.4, eq. (2.15))

Formalizes the `L ≠ 0` specialization of Lemma 6.3 (`lem:extrema`, `paper/counts.tex`,
used on both sides of the narrow parameter band below) and the exact local count of
embedded invariant `C¹` two-tori inside a fixed small flow tube whose entire
section lies in box (2.15), on the narrow parameter band `0 < ε < ε₁`, `|μ - μ_*(ε)| < c₁ ε`:
- on the non-wedge side including the critical curve (`ρ L (μ - μ_*(ε)) ≥ 0`): none;
- inside wedge (2.14) (`0 < |μ - μ_*(ε)| < c₁ ε`, `ρ L (μ - μ_*(ε)) < 0`): exactly one,
  namely the bifurcating `C²` torus constructed in `TorusSuspension.lean`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace ToralFSN

/-! ### Section 1: Count box (2.15) and abstract orbit comparison -/

/-- Section count box (2.15): `|x - x_*| < r₀ √ε`, `|(y - y_*, z - z_*)| < r₀ ε`. -/
def CountBox (branch : Params → Sect) (r₀ : ℝ) (par : Params) : Set Sect :=
  {q : Sect | |(q - branch par).1| < r₀ * Real.sqrt par.2 ∧
    ‖(q - branch par).2‖ < r₀ * par.2}

/-- Abstract comparison lemma (`eq:comparison` in `paper/counts.tex`). -/
theorem orbit_comparison {A₀ B₀ : ℤ → ℝ} {σ₀ δ b₁ C₀ α₁ K M_A : ℝ}
    (hA_nn : ∀ n, 0 ≤ A₀ n) (hB_nn : ∀ n, 0 ≤ B₀ n) (hA_bd : ∀ n, A₀ n ≤ M_A)
    (hσ : σ₀ = 1 ∨ σ₀ = -1) (hδ : 0 < δ) (hb₁ : 0 < b₁) (hC₀ : 0 < C₀) (hα : 0 ≤ α₁)
    (hsmall : δ ^ 2 * b₁ ≤ 1) (hK : 1 + 4 * C₀ / b₁ ≤ K) (hKα : K * α₁ ≤ b₁ / 4)
    (hdA : ∀ n, δ ^ 2 * (b₁ * A₀ n - C₀ * B₀ n) ≤ σ₀ * (A₀ (n + 1) - A₀ n))
    (hdB : ∀ n, |B₀ (n + 1) - B₀ n| ≤ α₁ * δ ^ 2 * (A₀ n + B₀ n)) :
    ∀ n, A₀ n ≤ K * B₀ n := by
  have hK_ge1 : 1 ≤ K := by linarith [div_pos (by linarith : 0 < 4 * C₀) hb₁]
  have hK_pos : 0 < K := by linarith
  let D : ℤ → ℝ := fun n => A₀ n - K * B₀ n
  let q : ℝ := δ ^ 2 * b₁ / 2
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ 1 / 2 := by dsimp only [q]; linarith
  have hD_step : ∀ n, q * D n ≤ σ₀ * (D (n + 1) - D n) := by
    intro n
    have hB_abs := abs_le.mp (hdB n)
    have hσ_abs : |σ₀| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hB_term : -K * (α₁ * δ ^ 2 * (A₀ n + B₀ n)) ≤ -(σ₀ * (K * (B₀ (n + 1) - B₀ n))) := by
      have h1 : σ₀ * (B₀ (n + 1) - B₀ n) ≤ α₁ * δ ^ 2 * (A₀ n + B₀ n) := by
        have := abs_le.mp (by rw [abs_mul, hσ_abs, one_mul]; exact hdB n :
          |σ₀ * (B₀ (n + 1) - B₀ n)| ≤ α₁ * δ ^ 2 * (A₀ n + B₀ n))
        exact this.2
      nlinarith
    have hcoef_A : K * α₁ ≤ b₁ / 4 := hKα
    have hcoef_B : C₀ + K * α₁ ≤ K * b₁ / 2 := by
      have h1 : 4 * C₀ ≤ (K - 1) * b₁ := (div_le_iff₀ hb₁).mp (by linarith)
      nlinarith
    have hA_term := hdA n
    have hlin_D : σ₀ * (D (n + 1) - D n) =
        σ₀ * (A₀ (n + 1) - A₀ n) - σ₀ * (K * (B₀ (n + 1) - B₀ n)) := by
      dsimp only [D]; ring
    rw [hlin_D]
    dsimp only [D, q]
    have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
    have hAn := hA_nn n; have hBn := hB_nn n
    have hstepA : δ ^ 2 * (K * α₁) * A₀ n ≤ δ ^ 2 * (b₁ / 4) * A₀ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef_A hδ2) hAn
    have hstepB : δ ^ 2 * (C₀ + K * α₁) * B₀ n ≤ δ ^ 2 * (K * b₁ / 2) * B₀ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef_B hδ2) hBn
    have hrew_B : σ₀ * (K * (B₀ (n + 1) - B₀ n)) = K * (σ₀ * (B₀ (n + 1) - B₀ n)) := by ring
    have hB_le : σ₀ * (K * (B₀ (n + 1) - B₀ n)) ≤ K * (α₁ * δ ^ 2 * (A₀ n + B₀ n)) := by
      have h1 : σ₀ * (B₀ (n + 1) - B₀ n) ≤ α₁ * δ ^ 2 * (A₀ n + B₀ n) := by
        have := abs_le.mp (by rw [abs_mul, hσ_abs, one_mul]; exact hdB n :
          |σ₀ * (B₀ (n + 1) - B₀ n)| ≤ α₁ * δ ^ 2 * (A₀ n + B₀ n))
        exact this.2
      rw [hrew_B]; exact mul_le_mul_of_nonneg_left h1 hK_pos.le
    calc δ ^ 2 * b₁ / 2 * (A₀ n - K * B₀ n)
        = (δ ^ 2 * b₁ / 2) * A₀ n - (δ ^ 2 * K * b₁ / 2) * B₀ n := by ring
      _ ≤ δ ^ 2 * (b₁ - K * α₁) * A₀ n - δ ^ 2 * (C₀ + K * α₁) * B₀ n := by
          have h1 : (δ ^ 2 * b₁ / 2) * A₀ n ≤ δ ^ 2 * (b₁ - K * α₁) * A₀ n := by
            have : b₁ / 2 ≤ b₁ - K * α₁ := by linarith
            exact mul_le_mul_of_nonneg_right (by nlinarith) hAn
          have h2 : δ ^ 2 * (C₀ + K * α₁) * B₀ n ≤ (δ ^ 2 * K * b₁ / 2) * B₀ n := by
            nlinarith [hstepB]
          linarith
      _ = δ ^ 2 * (b₁ * A₀ n - C₀ * B₀ n) - K * (α₁ * δ ^ 2 * (A₀ n + B₀ n)) := by ring
      _ ≤ σ₀ * (A₀ (n + 1) - A₀ n) - σ₀ * (K * (B₀ (n + 1) - B₀ n)) := by
          linarith [hA_term, hB_le]
  intro n₀
  by_contra hgt; push Not at hgt
  have hD0_pos : 0 < D n₀ := sub_pos.mpr hgt
  have hD_bd : ∀ n, D n ≤ M_A := fun n => by
    dsimp only [D]; linarith [hA_bd n, mul_nonneg hK_pos.le (hB_nn n)]
  obtain ⟨N, hN⟩ := exists_nat_gt (M_A / (q * D n₀))
  have hN_mul : M_A < (N : ℝ) * q * D n₀ := by
    have := (div_lt_iff₀ (mul_pos hq_pos hD0_pos)).mp hN; linarith
  rcases hσ with rfl | rfl
  · have hind : ∀ k : ℕ, (1 + (k : ℝ) * q) * D n₀ ≤ D (n₀ + (k : ℤ)) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hs := hD_step (n₀ + (k : ℤ))
        have hidx : n₀ + (((k + 1 : ℕ) : ℤ)) = (n₀ + (k : ℤ)) + 1 := by omega
        rw [hidx]; push_cast
        have hk_nn : 0 ≤ (k : ℝ) * q := mul_nonneg (Nat.cast_nonneg k) hq_pos.le
        have hprev : 0 < D (n₀ + (k : ℤ)) := lt_of_lt_of_le (by nlinarith) ih
        have hstep1 : (1 + q) * D (n₀ + (k : ℤ)) ≤ D ((n₀ + (k : ℤ)) + 1) := by linarith
        calc (1 + ((k : ℝ) + 1) * q) * D n₀
            ≤ (1 + (k : ℝ) * q) * D n₀ + q * D n₀ := by linarith
          _ ≤ D (n₀ + (k : ℤ)) + q * D (n₀ + (k : ℤ)) := by
              have hle : D n₀ ≤ D (n₀ + (k : ℤ)) := le_trans (by nlinarith) ih
              nlinarith
          _ = (1 + q) * D (n₀ + (k : ℤ)) := by ring
          _ ≤ D ((n₀ + (k : ℤ)) + 1) := hstep1
    linarith [hind N, hD_bd (n₀ + (N : ℤ))]
  · have hind : ∀ k : ℕ, (1 + (k : ℝ) * q) * D n₀ ≤ D (n₀ - (k : ℤ)) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hs := hD_step (n₀ - ((k + 1 : ℕ) : ℤ))
        have hidx : n₀ - ((k + 1 : ℕ) : ℤ) + 1 = n₀ - (k : ℤ) := by omega
        rw [hidx] at hs
        have hrel : D (n₀ - (k : ℤ)) ≤ (1 - q) * D (n₀ - ((k + 1 : ℕ) : ℤ)) := by linarith
        have h1q_pos : 0 < 1 - q := by linarith
        have hk_nn : 0 ≤ (k : ℝ) * q := mul_nonneg (Nat.cast_nonneg k) hq_pos.le
        have hle_D0 : D n₀ ≤ D (n₀ - (k : ℤ)) := le_trans (by nlinarith) ih
        have hD_pos : 0 ≤ D (n₀ - ((k + 1 : ℕ) : ℤ)) := by
          have : 0 < D (n₀ - (k : ℤ)) := by linarith
          nlinarith
        have hmul : (1 + q) * D (n₀ - (k : ℤ)) ≤ D (n₀ - ((k + 1 : ℕ) : ℤ)) := by
          have := mul_le_mul_of_nonneg_left hrel (by linarith : 0 ≤ 1 + q)
          nlinarith [sq_nonneg q]
        push_cast
        calc (1 + ((k : ℝ) + 1) * q) * D n₀
            = (1 + (k : ℝ) * q) * D n₀ + q * D n₀ := by ring
          _ ≤ D (n₀ - (k : ℤ)) + q * D (n₀ - (k : ℤ)) := by nlinarith
          _ = (1 + q) * D (n₀ - (k : ℤ)) := by ring
          _ ≤ D (n₀ - ((k + 1 : ℕ) : ℤ)) := hmul
    linarith [hind N, hD_bd (n₀ - (N : ℤ))]

private lemma biinfinite_orbit_of_image_eq {α : Type*} {f : α → α} {H : Set α}
    (himg : f '' H = H) {x₀ : α} (hx₀ : x₀ ∈ H) :
    ∃ u : ℤ → α, u 0 = x₀ ∧ (∀ n : ℤ, u n ∈ H) ∧ (∀ n : ℤ, u (n + 1) = f (u n)) := by
  have hmaps : ∀ x ∈ H, f x ∈ H := fun x hx => himg ▸ ⟨x, hx, rfl⟩
  have hpre : ∀ x ∈ H, ∃ y ∈ H, f y = x := fun x hx => by
    have : x ∈ f '' H := himg.symm ▸ hx; exact this
  classical
  let back : α → α := fun x => if h : x ∈ H then Classical.choose (hpre x h) else x
  have hback_mem : ∀ x ∈ H, back x ∈ H := fun x hx => by
    dsimp only [back]; rw [dif_pos hx]; exact (Classical.choose_spec (hpre x hx)).1
  have hback_eq : ∀ x ∈ H, f (back x) = x := fun x hx => by
    dsimp only [back]; rw [dif_pos hx]; exact (Classical.choose_spec (hpre x hx)).2
  let u : ℤ → α := fun n =>
    match n with
    | Int.ofNat k => f^[k] x₀
    | Int.negSucc k => back^[k + 1] x₀
  have hfwd_mem : ∀ k : ℕ, f^[k] x₀ ∈ H := fun k => by
    induction k with
    | zero => exact hx₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih
  have hbwd_mem : ∀ k : ℕ, back^[k] x₀ ∈ H := fun k => by
    induction k with
    | zero => exact hx₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hback_mem _ ih
  refine ⟨u, rfl, fun n => ?_, fun n => ?_⟩
  · cases n with
    | ofNat k => exact hfwd_mem k
    | negSucc k => exact hbwd_mem (k + 1)
  · cases n with
    | ofNat k =>
      change f^[k + 1] x₀ = f (f^[k] x₀)
      exact Function.iterate_succ_apply' f k x₀
    | negSucc k =>
      cases k with
      | zero =>
        change x₀ = f (back x₀)
        exact (hback_eq x₀ hx₀).symm
      | succ k =>
        change back^[k + 1] x₀ = f (back^[k + 2] x₀)
        rw [Function.iterate_succ_apply' back (k + 1) x₀]
        exact (hback_eq _ (hbwd_mem (k + 1))).symm

private theorem covers_eq_of_same_traceSet {sys : System} {chart : Chart} {par : Params}
    {rad : ℝ} {T₁ T₂ : Set State}
    (hi1 : Invariant sys par T₁) (hi2 : Invariant sys par T₂)
    (hc1 : Covers (sys := sys) chart par rad T₁) (hc2 : Covers (sys := sys) chart par rad T₂)
    (heq : traceSet chart par rad T₁ = traceSet chart par rad T₂) : T₁ = T₂ := by
  have hsub : ∀ {A B : Set State}, Invariant sys par A → Invariant sys par B →
      Covers (sys := sys) chart par rad A →
      traceSet chart par rad A ⊆ traceSet chart par rad B → A ⊆ B := by
    intro A B hiA hiB hcA htr state hs
    obtain ⟨orbA, hsA, h0A, _⟩ := hiA state hs
    obtain ⟨t, q, hqA, hhit⟩ := hcA state hs orbA hsA h0A
    have hqB : q ∈ traceSet chart par rad B := htr hqA
    obtain ⟨orbB, hsB, h0B, hrangeB⟩ := hiB _ hqB.2
    have hrange := hsA.sameRange hsB (hhit.trans h0B.symm)
    have hmem : orbA 0 ∈ range orbB := hrange ▸ mem_range_self 0
    rw [h0A] at hmem
    exact hrangeB hmem
  exact Subset.antisymm (hsub hi1 hi2 hc1 heq.subset) (hsub hi2 hi1 hc2 heq.superset)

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

/-! ### Section 2: Local `C¹` geometry of embedded invariant two-tori -/

private def dot4 (x y : State) : ℝ :=
  x.1.1 * y.1.1 + x.1.2 * y.1.2 + x.2.1 * y.2.1 + x.2.2 * y.2.2

private lemma dot4_nonneg (x : State) : 0 ≤ dot4 x x := by
  unfold dot4
  nlinarith [sq_nonneg x.1.1, sq_nonneg x.1.2, sq_nonneg x.2.1, sq_nonneg x.2.2]

private lemma dot4_eq_zero_iff (x : State) : dot4 x x = 0 ↔ x = 0 := by
  constructor
  · intro h; unfold dot4 at h
    have h1 : x.1.1 = 0 := by nlinarith [sq_nonneg x.1.1, sq_nonneg x.1.2, sq_nonneg x.2.1, sq_nonneg x.2.2]
    have h2 : x.1.2 = 0 := by nlinarith [sq_nonneg x.1.1, sq_nonneg x.1.2, sq_nonneg x.2.1, sq_nonneg x.2.2]
    have h3 : x.2.1 = 0 := by nlinarith [sq_nonneg x.1.1, sq_nonneg x.1.2, sq_nonneg x.2.1, sq_nonneg x.2.2]
    have h4 : x.2.2 = 0 := by nlinarith [sq_nonneg x.1.1, sq_nonneg x.1.2, sq_nonneg x.2.1, sq_nonneg x.2.2]
    exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
  · rintro rfl; simp [dot4]

private def dot4CLM (v : State) : State →L[ℝ] ℝ :=
  (v.1.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.1.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ Plane Plane) +
  (v.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ Plane Plane)

private lemma dot4CLM_apply (v x : State) : dot4CLM v x = dot4 v x := by
  simp only [dot4CLM, add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, dot4,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ring

private lemma exists_leftInv_of_injective (L : ℝ × ℝ →L[ℝ] State) (hinj : Function.Injective L) :
    ∃ P : State →L[ℝ] ℝ × ℝ, P.comp L = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  let v₁ : State := L (1, 0)
  let v₂ : State := L (0, 1)
  have hv1_ne : v₁ ≠ 0 := fun h => by
    have := hinj (h.trans (map_zero L).symm); exact one_ne_zero (congrArg Prod.fst this)
  let g11 := dot4 v₁ v₁
  let g12 := dot4 v₁ v₂
  let g22 := dot4 v₂ v₂
  have hg11_pos : 0 < g11 := lt_of_le_of_ne (dot4_nonneg v₁) (fun h => hv1_ne ((dot4_eq_zero_iff v₁).mp h.symm))
  let D := g11 * g22 - g12 ^ 2
  have hD_pos : 0 < D := by
    by_contra hle; push Not at hle
    have hsq : dot4 (g12 • v₁ - g11 • v₂) (g12 • v₁ - g11 • v₂) = g11 * D := by
      dsimp only [D, g11, g12, g22, dot4]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
    have h0 : dot4 (g12 • v₁ - g11 • v₂) (g12 • v₁ - g11 • v₂) = 0 :=
      le_antisymm (by nlinarith [dot4_nonneg (g12 • v₁ - g11 • v₂)]) (dot4_nonneg _)
    have hlin : L (g12, -g11) = 0 := by
      have hvec := (dot4_eq_zero_iff _).mp h0
      have hspl : ((g12, -g11) : ℝ × ℝ) = g12 • (1, 0) - g11 • (0, 1) := by ext <;> simp
      rw [hspl, map_sub, map_smul, map_smul]; exact hvec
    have := hinj (hlin.trans (map_zero L).symm)
    have h2 : -g11 = 0 := congrArg Prod.snd this
    linarith
  let P : State →L[ℝ] ℝ × ℝ :=
    ((D⁻¹ * g22) • dot4CLM v₁ + (D⁻¹ * (-g12)) • dot4CLM v₂).prod
    ((D⁻¹ * (-g12)) • dot4CLM v₁ + (D⁻¹ * g11) • dot4CLM v₂)
  refine ⟨P, ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_⟩
  have hL_ab : L (a, b) = a • v₁ + b • v₂ := by
    have : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hL_ab]
  apply Prod.ext
  · change (D⁻¹ * g22) * dot4CLM v₁ (a • v₁ + b • v₂) +
      (D⁻¹ * (-g12)) * dot4CLM v₂ (a • v₁ + b • v₂) = a
    simp only [dot4CLM_apply]
    have h1 : dot4 v₁ (a • v₁ + b • v₂) = a * g11 + b * g12 := by
      dsimp only [g11, g12, dot4]; simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
    have h2 : dot4 v₂ (a • v₁ + b • v₂) = a * g12 + b * g22 := by
      dsimp only [g12, g22, dot4]; simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
    rw [h1, h2]; field_simp [hD_pos.ne']; dsimp only [D]; ring
  · change (D⁻¹ * (-g12)) * dot4CLM v₁ (a • v₁ + b • v₂) +
      (D⁻¹ * g11) * dot4CLM v₂ (a • v₁ + b • v₂) = b
    simp only [dot4CLM_apply]
    have h1 : dot4 v₁ (a • v₁ + b • v₂) = a * g11 + b * g12 := by
      dsimp only [g11, g12, dot4]; simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
    have h2 : dot4 v₂ (a • v₁ + b • v₂) = a * g12 + b * g22 := by
      dsimp only [g12, g22, dot4]; simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
    rw [h1, h2]; field_simp [hD_pos.ne']; dsimp only [D]; ring

private theorem torus_local_chart {F : ℝ × ℝ → State} (hF : EmbeddedTorusParam 1 F)
    (p₀ : ℝ × ℝ) {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 p₀) :
    ∃ (P : State →L[ℝ] ℝ × ℝ) (Ginv : ℝ × ℝ → ℝ × ℝ) (ρ : ℝ),
      0 < ρ ∧
      Ginv (P (F p₀)) = p₀ ∧
      ContDiffAt ℝ 1 Ginv (P (F p₀)) ∧
      (∀ᶠ x in 𝓝 p₀, Ginv (P (F x)) = x) ∧
      (∀ᶠ st in 𝓝 (F p₀), st ∈ range F → Ginv (P st) ∈ V ∧ F (Ginv (P st)) = st) ∧
      (∀ st ∈ range F, dist st (F p₀) < ρ → Ginv (P st) ∈ V ∧ F (Ginv (P st)) = st) := by
  obtain ⟨P, hPL⟩ := exists_leftInv_of_injective (fderiv ℝ F p₀) (hF.immersion p₀)
  let fn : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun q => P (F q.2) - q.1
  let y₀ := P (F p₀)
  have hfn_cd : ∀ᶠ q in 𝓝 (y₀, p₀), ContDiffAt ℝ 1 fn q :=
    Eventually.of_forall fun q => (P.contDiff.contDiffAt.comp q
      (hF.contDiff.contDiffAt.comp q contDiffAt_snd)).sub contDiffAt_fst
  have hfn_0 : fn (y₀, p₀) = 0 := sub_self y₀
  have hfn_inv : (fderiv ℝ fn (y₀, p₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)).IsInvertible := by
    have hd : HasFDerivAt (fun x : ℝ × ℝ => fn (y₀, x)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p₀ := by
      have h := (P.hasFDerivAt.comp p₀ (hF.contDiff.differentiable one_ne_zero p₀).hasFDerivAt).sub_const y₀
      rwa [hPL] at h
    have hcomp : HasFDerivAt (fun x : ℝ × ℝ => fn (y₀, x))
        (fderiv ℝ fn (y₀, p₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) p₀ :=
      ((hfn_cd.self_of_nhds).differentiableAt one_ne_zero).hasFDerivAt.comp p₀
        ((hasFDerivAt_const y₀ p₀).prodMk (hasFDerivAt_id p₀))
    rw [hcomp.unique hd]
    exact ⟨ContinuousLinearEquiv.refl ℝ (ℝ × ℝ), rfl⟩
  obtain ⟨Ginv, hG0, hGcd, hGsol, hGuniq⟩ := implicit_near_C 1 one_ne_zero hfn_cd hfn_0 hfn_inv
  have hGleft : ∀ᶠ x in 𝓝 p₀, Ginv (P (F x)) = x := by
    have ht : Tendsto (fun x => (P (F x), x)) (𝓝 p₀) (𝓝 (y₀, p₀)) :=
      ((P.continuous.comp hF.contDiff.continuous).continuousAt.prodMk continuousAt_id).tendsto
    exact (ht.eventually hGuniq).mono fun x hx => hx.mp (sub_self _)
  obtain ⟨U, hU_sub, hU_open, hp₀U⟩ := mem_nhds_iff.mp (Filter.inter_mem hV hGleft)
  have h2pi := Real.two_pi_pos
  -- Reduce to compact fundamental domain shifted around p₀: `K = [p₀.1 - π, p₀.1 + π] × [p₀.2 - π, p₀.2 + π]`
  let dom := Icc (p₀.1 - Real.pi) (p₀.1 + Real.pi) ×ˢ Icc (p₀.2 - Real.pi) (p₀.2 + Real.pi)
  let rest := dom \ U
  have hrest_comp : IsCompact rest := (isCompact_Icc.prod isCompact_Icc).diff hU_open
  have hnot_in : ∀ p ∈ rest, F p ≠ F p₀ := by
    intro p hp heq
    obtain ⟨m, n, hm, hn⟩ := hF.injMod p p₀ heq
    have hm_abs : |(m : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
      have h1 : |p.1 - p₀.1| ≤ Real.pi := abs_le.mpr ⟨by linarith [hp.1.1.1], by linarith [hp.1.1.2]⟩
      rwa [hm, abs_mul, abs_of_pos h2pi] at h1
    have hn_abs : |(n : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
      have h1 : |p.2 - p₀.2| ≤ Real.pi := abs_le.mpr ⟨by linarith [hp.1.2.1], by linarith [hp.1.2.2]⟩
      rwa [hn, abs_mul, abs_of_pos h2pi] at h1
    have hm0 : m = 0 := by
      have hlt : |(m : ℝ)| < 1 := by nlinarith
      have ⟨h1, h2⟩ := abs_lt.mp hlt
      have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    have hn0 : n = 0 := by
      have hlt : |(n : ℝ)| < 1 := by nlinarith
      have ⟨h1, h2⟩ := abs_lt.mp hlt
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (1 : ℤ) := by exact_mod_cast h2
      omega
    have hp_eq : p = p₀ := Prod.ext (by simp [hm0] at hm; linarith) (by simp [hn0] at hn; linarith)
    exact hp.2 (hp_eq ▸ hp₀U)
  have hρ_ex : ∃ ρ > 0, ∀ p ∈ dom, dist (F p) (F p₀) < ρ → p ∈ U := by
    by_cases hne : rest.Nonempty
    · have hcont : ContinuousOn (fun p => dist (F p) (F p₀)) rest :=
        (hF.contDiff.continuous.dist continuous_const).continuousOn
      obtain ⟨pm, hpm, hmin⟩ := hrest_comp.exists_isMinOn hne hcont
      refine ⟨dist (F pm) (F p₀), dist_pos.mpr (hnot_in pm hpm), fun p hp hlt => ?_⟩
      by_contra hnotU
      exact not_le_of_gt hlt (isMinOn_iff.mp hmin p ⟨hp, hnotU⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun p hp _ => ?_⟩
      by_contra hnotU
      exact Set.notMem_empty p (hne ▸ ⟨hp, hnotU⟩)
  obtain ⟨ρ, hρ, hdom_imp⟩ := hρ_ex
  have hglobal : ∀ st ∈ range F, dist st (F p₀) < ρ → Ginv (P st) ∈ V ∧ F (Ginv (P st)) = st := by
    rintro _ ⟨q, rfl⟩ hlt
    let m : ℤ := ⌊(q.1 - (p₀.1 - Real.pi)) / (2 * Real.pi)⌋
    let n : ℤ := ⌊(q.2 - (p₀.2 - Real.pi)) / (2 * Real.pi)⌋
    let q' : ℝ × ℝ := (q.1 - (m : ℝ) * (2 * Real.pi), q.2 - (n : ℝ) * (2 * Real.pi))
    have hq'_dom : q' ∈ dom := by
      have hm_le := Int.floor_le ((q.1 - (p₀.1 - Real.pi)) / (2 * Real.pi))
      have hm_gt := Int.lt_floor_add_one ((q.1 - (p₀.1 - Real.pi)) / (2 * Real.pi))
      have hn_le := Int.floor_le ((q.2 - (p₀.2 - Real.pi)) / (2 * Real.pi))
      have hn_gt := Int.lt_floor_add_one ((q.2 - (p₀.2 - Real.pi)) / (2 * Real.pi))
      have h1 := (le_div_iff₀ h2pi).mp hm_le
      have h2 := (div_lt_iff₀ h2pi).mp hm_gt
      have h3 := (le_div_iff₀ h2pi).mp hn_le
      have h4 := (div_lt_iff₀ h2pi).mp hn_gt
      exact ⟨⟨by dsimp only [q']; linarith, by dsimp only [q']; linarith⟩,
             ⟨by dsimp only [q']; linarith, by dsimp only [q']; linarith⟩⟩
    have hF_eq : F q' = F q := by
      have := hF.per_int q'.1 q'.2 m n
      simpa [q', sub_add_cancel] using this.symm
    have hq'_U : q' ∈ U := hdom_imp q' hq'_dom (by rwa [hF_eq])
    have ⟨hV_mem, hGl⟩ := hU_sub hq'_U
    have hpull_eq : Ginv (P (F q)) = q' := by rw [← hF_eq, hGl]
    exact ⟨by rwa [hpull_eq], by rw [hpull_eq, hF_eq]⟩
  exact ⟨P, Ginv, ρ, hρ, hG0, hGcd.self_of_nhds, hGleft,
    Filter.eventually_of_mem (Metric.ball_mem_nhds (F p₀) hρ) fun st hst hr => hglobal st hr hst,
    hglobal⟩

private theorem torus_section_curve {sys : System} {chart : Chart} {par : Params} {rad : ℝ}
    {F : ℝ × ℝ → State} (hF : EmbeddedTorusParam 1 F) (hinv : Invariant sys par (range F))
    {q₀ : Sect} (hq₀ : q₀ ∈ traceSet chart par rad (range F))
    {p₀ : ℝ × ℝ} (hp₀ : F p₀ = chart.embed (par.1, q₀))
    (hcut_cd : ContDiffAt ℝ 1 chart.cut (F p₀))
    (hread_cd : ContDiffAt ℝ 1 (fun st => chart.read (par.1, st)) (F p₀))
    (hemb_cd : ContDiffAt ℝ 1 (fun q => chart.embed (par.1, q)) q₀)
    (hleft_ev : ∀ᶠ q in 𝓝 q₀, chart.read (par.1, chart.embed (par.1, q)) = q)
    (hright_ev : ∀ᶠ st in 𝓝 (F p₀), chart.cut st = 0 → chart.embed (par.1, chart.read (par.1, st)) = st)
    (hcut_ev : ∀ᶠ q in 𝓝 q₀, chart.cut (chart.embed (par.1, q)) = 0)
    (htrans : fderiv ℝ chart.cut (F p₀) (sys.speed (par, F p₀)) ≠ 0) :
    ∃ (β : ℝ → Sect) (κ : Sect → ℝ),
      β 0 = q₀ ∧
      ContDiffAt ℝ 1 β 0 ∧
      deriv β 0 ≠ 0 ∧
      ContDiffAt ℝ 1 κ q₀ ∧
      κ q₀ = 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), chart.embed (par.1, β t) ∈ range F) ∧
      (∀ᶠ q in 𝓝 q₀, chart.embed (par.1, q) ∈ range F → q = β (κ q)) := by
  obtain ⟨P, Ginv, ρ, hρ, hG0, hGcd, hGleft, _, hglobal⟩ := torus_local_chart hF p₀ univ_mem
  -- Flow vector is tangent to F at p₀
  have hflow_tan : ∃ w : ℝ × ℝ, fderiv ℝ F p₀ w = sys.speed (par, F p₀) := by
    obtain ⟨orb, hsol, h0, hsub⟩ := hinv (F p₀) (mem_range_self p₀)
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, dist (orb t) (F p₀) < ρ := by
      have hc : ContinuousAt orb 0 := (hsol 0).2.continuousAt
      exact hc.tendsto.eventually (by rw [h0]; exact Metric.ball_mem_nhds _ hρ)
    have hcurve_eq : (fun t => F (Ginv (P (orb t)))) =ᶠ[𝓝 0] orb :=
      hnear.mono fun t ht => (hglobal (orb t) (hsub (mem_range_self t)) ht).2
    let γ_t : ℝ → ℝ × ℝ := fun t => Ginv (P (orb t))
    have hγ_d : HasDerivAt γ_t (fderiv ℝ Ginv (P (F p₀)) (P (sys.speed (par, F p₀)))) 0 := by
      have hG0_d : HasFDerivAt Ginv (fderiv ℝ Ginv (P (F p₀))) (P (orb 0)) := by
        rw [h0]; exact (hGcd.differentiableAt one_ne_zero).hasFDerivAt
      exact hG0_d.comp_hasDerivAt 0 (P.hasFDerivAt.comp_hasDerivAt 0 (by simpa [h0] using (hsol 0).2))
    have hF0_d : HasFDerivAt F (fderiv ℝ F p₀) (γ_t 0) := by
      dsimp only [γ_t]; rw [h0, hG0]; exact (hF.contDiff.differentiable one_ne_zero p₀).hasFDerivAt
    have hcomp := (hF0_d.comp_hasDerivAt 0 hγ_d).congr_of_eventuallyEq hcurve_eq.symm
    exact ⟨_, hcomp.unique (by simpa [h0] using (hsol 0).2)⟩
  obtain ⟨w_fl, hw_fl⟩ := hflow_tan
  let g : ℝ × ℝ → ℝ := fun p => chart.cut (F p)
  have hg_cd : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ 1 g p := by
    have hcut_ev_p : ∀ᶠ st in 𝓝 (F p₀), ContDiffAt ℝ 1 chart.cut st :=
      (hcut_cd.eventually (by simp))
    filter_upwards [hF.contDiff.continuous.continuousAt.eventually hcut_ev_p] with p hp
    exact hp.comp p hF.contDiff.contDiffAt
  have hg_0 : g p₀ = 0 := by dsimp only [g]; rw [hp₀]; exact hcut_ev.self_of_nhds
  have hg_ne : fderiv ℝ g p₀ w_fl ≠ 0 := by
    have hc := (hcut_cd.differentiableAt one_ne_zero).hasFDerivAt.comp p₀
      (hF.contDiff.differentiable one_ne_zero p₀).hasFDerivAt
    rw [show fderiv ℝ g p₀ w_fl = fderiv ℝ chart.cut (F p₀) (fderiv ℝ F p₀ w_fl) from
      DFunLike.congr_fun hc.fderiv w_fl, hw_fl]
    exact htrans
  have hpart_ne : fderiv ℝ g p₀ (0, 1) ≠ 0 ∨ fderiv ℝ g p₀ (1, 0) ≠ 0 := by
    by_contra h; push Not at h
    have : fderiv ℝ g p₀ w_fl = 0 := by
      have hs : w_fl = w_fl.1 • (1, 0) + w_fl.2 • (0, 1) := by ext <;> simp
      rw [hs, map_add, map_smul, map_smul, h.1, h.2, smul_zero, smul_zero, add_zero]
    exact hg_ne this
  have hex_α : ∃ (α : ℝ → ℝ × ℝ) (coord : ℝ × ℝ →L[ℝ] ℝ),
      α 0 = p₀ ∧ ContDiffAt ℝ 1 α 0 ∧ deriv α 0 ≠ 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), g (α t) = 0) ∧
      (∀ᶠ p in 𝓝 p₀, g p = 0 → p = α (coord (p - p₀))) := by
    rcases hpart_ne with h2 | h1
    · let fn : ℝ × ℝ → ℝ := fun q => g (p₀.1 + q.1, p₀.2 + q.2)
      have hfn_cd : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ContDiffAt ℝ 1 fn q := by
        have ht : Tendsto (fun q : ℝ × ℝ => (p₀.1 + q.1, p₀.2 + q.2)) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 p₀) := by
          have hc : Continuous (fun q : ℝ × ℝ => (p₀.1 + q.1, p₀.2 + q.2)) := by fun_prop
          have h := hc.tendsto (0, 0)
          have h0 : (p₀.1 + (0 : ℝ), p₀.2 + (0 : ℝ)) = p₀ := by ext <;> simp
          rwa [h0] at h
        exact (ht.eventually hg_cd).mono fun q hq =>
          ContDiffAt.comp (g := g) (f := fun r : ℝ × ℝ => (p₀.1 + r.1, p₀.2 + r.2)) q hq
            ((contDiffAt_const.add contDiffAt_fst).prodMk (contDiffAt_const.add contDiffAt_snd))
      have hfn_0 : fn (0, 0) = 0 := by simpa [fn] using hg_0
      have hd_y : fderiv ℝ fn (0, 0) (0, 1) = fderiv ℝ g p₀ (0, 1) := by
        have hlin_d : HasFDerivAt (fun q : ℝ × ℝ => (p₀.1 + q.1, p₀.2 + q.2))
            (ContinuousLinearMap.id ℝ (ℝ × ℝ)) ((0 : ℝ), (0 : ℝ)) := by
          have h1 := ((hasFDerivAt_const p₀.1 ((0 : ℝ), (0 : ℝ))).add
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
            ((hasFDerivAt_const p₀.2 ((0 : ℝ), (0 : ℝ))).add
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
          refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
        have hg_d : HasFDerivAt g (fderiv ℝ g p₀) (p₀.1 + (0 : ℝ), p₀.2 + (0 : ℝ)) := by
          have h0 : (p₀.1 + (0 : ℝ), p₀.2 + (0 : ℝ)) = p₀ := by ext <;> simp
          rw [h0]; exact (hg_cd.self_of_nhds.differentiableAt one_ne_zero).hasFDerivAt
        have hc := HasFDerivAt.comp (g := g) (f := fun q : ℝ × ℝ => (p₀.1 + q.1, p₀.2 + q.2))
          ((0 : ℝ), (0 : ℝ)) hg_d hlin_d
        exact DFunLike.congr_fun hc.fderiv ((0 : ℝ), (1 : ℝ))
      have hinv_y : (fderiv ℝ fn (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
        invertible_scalar (by change fderiv ℝ fn (0, 0) (0, 1) ≠ 0; rwa [hd_y])
      obtain ⟨φ, hφ0, hφcd, hφsol, hφuniq⟩ := implicit_near_C 1 one_ne_zero hfn_cd hfn_0 hinv_y
      let α : ℝ → ℝ × ℝ := fun t => (p₀.1 + t, p₀.2 + φ t)
      have hα_cd : ContDiffAt ℝ 1 α 0 :=
        (contDiffAt_const.add contDiffAt_id).prodMk (contDiffAt_const.add hφcd.self_of_nhds)
      refine ⟨α, ContinuousLinearMap.fst ℝ ℝ ℝ, by simp [α, hφ0], hα_cd, ?_,
        hφsol.mono fun t ht => ht, ?_⟩
      · intro hz
        have h1d : HasDerivAt (fun t : ℝ => (α t).1) 1 0 :=
          by simpa [α] using (hasDerivAt_id (0 : ℝ)).const_add p₀.1
        have h2d : HasDerivAt (fun t : ℝ => (α t).1) 0 0 := by
          have hd := (hα_cd.differentiableAt one_ne_zero).hasDerivAt
          rw [hz] at hd; exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
        exact one_ne_zero (h1d.unique h2d)
      · have ht : Tendsto (fun p : ℝ × ℝ => p - p₀) (𝓝 p₀) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
          have h : Tendsto (fun p : ℝ × ℝ => p - p₀) (𝓝 p₀) (𝓝 (p₀ - p₀)) :=
            (continuous_id.sub continuous_const).tendsto p₀
          rwa [sub_self] at h
        exact (ht.eventually hφuniq).mono fun p hp hgp => by
          have hfp : φ (p.1 - p₀.1) = p.2 - p₀.2 := hp.mp (by
            dsimp only [fn]; simpa [add_sub_cancel] using hgp)
          exact Prod.ext (by change p.1 = p₀.1 + (p.1 - p₀.1); linarith)
            (by change p.2 = p₀.2 + φ (p.1 - p₀.1); linarith)
    · let fn : ℝ × ℝ → ℝ := fun q => g (p₀.1 + q.2, p₀.2 + q.1)
      have hfn_cd : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ContDiffAt ℝ 1 fn q := by
        have ht : Tendsto (fun q : ℝ × ℝ => (p₀.1 + q.2, p₀.2 + q.1)) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 p₀) := by
          have hc : Continuous (fun q : ℝ × ℝ => (p₀.1 + q.2, p₀.2 + q.1)) := by fun_prop
          have h := hc.tendsto (0, 0)
          have h0 : (p₀.1 + (0 : ℝ), p₀.2 + (0 : ℝ)) = p₀ := by ext <;> simp
          rwa [h0] at h
        exact (ht.eventually hg_cd).mono fun q hq =>
          ContDiffAt.comp (g := g) (f := fun r : ℝ × ℝ => (p₀.1 + r.2, p₀.2 + r.1)) q hq
            ((contDiffAt_const.add contDiffAt_snd).prodMk (contDiffAt_const.add contDiffAt_fst))
      have hfn_0 : fn (0, 0) = 0 := by simpa [fn] using hg_0
      have hd_x : fderiv ℝ fn (0, 0) (0, 1) = fderiv ℝ g p₀ (1, 0) := by
        have hlin_d : HasFDerivAt (fun q : ℝ × ℝ => (p₀.1 + q.2, p₀.2 + q.1))
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) ((0 : ℝ), (0 : ℝ)) := by
          have h1 := ((hasFDerivAt_const p₀.1 ((0 : ℝ), (0 : ℝ))).add
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).prodMk
            ((hasFDerivAt_const p₀.2 ((0 : ℝ), (0 : ℝ))).add
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
          refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
        have hg_d : HasFDerivAt g (fderiv ℝ g p₀) (p₀.1 + (0 : ℝ), p₀.2 + (0 : ℝ)) := by
          have h0 : (p₀.1 + (0 : ℝ), p₀.2 + (0 : ℝ)) = p₀ := by ext <;> simp
          rw [h0]; exact (hg_cd.self_of_nhds.differentiableAt one_ne_zero).hasFDerivAt
        have hc := HasFDerivAt.comp (g := g) (f := fun q : ℝ × ℝ => (p₀.1 + q.2, p₀.2 + q.1))
          ((0 : ℝ), (0 : ℝ)) hg_d hlin_d
        exact DFunLike.congr_fun hc.fderiv ((0 : ℝ), (1 : ℝ))
      have hinv_x : (fderiv ℝ fn (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
        invertible_scalar (by change fderiv ℝ fn (0, 0) (0, 1) ≠ 0; rwa [hd_x])
      obtain ⟨φ, hφ0, hφcd, hφsol, hφuniq⟩ := implicit_near_C 1 one_ne_zero hfn_cd hfn_0 hinv_x
      let α : ℝ → ℝ × ℝ := fun t => (p₀.1 + φ t, p₀.2 + t)
      have hα_cd : ContDiffAt ℝ 1 α 0 :=
        (contDiffAt_const.add hφcd.self_of_nhds).prodMk (contDiffAt_const.add contDiffAt_id)
      refine ⟨α, ContinuousLinearMap.snd ℝ ℝ ℝ, by simp [α, hφ0], hα_cd, ?_,
        hφsol.mono fun t ht => ht, ?_⟩
      · intro hz
        have h1d : HasDerivAt (fun t : ℝ => (α t).2) 1 0 :=
          by simpa [α] using (hasDerivAt_id (0 : ℝ)).const_add p₀.2
        have h2d : HasDerivAt (fun t : ℝ => (α t).2) 0 0 := by
          have hd := (hα_cd.differentiableAt one_ne_zero).hasDerivAt
          rw [hz] at hd; exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
        exact one_ne_zero (h1d.unique h2d)
      · have ht : Tendsto (fun p : ℝ × ℝ => (p.2 - p₀.2, p.1 - p₀.1)) (𝓝 p₀) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
          have h : Tendsto (fun p : ℝ × ℝ => (p.2 - p₀.2, p.1 - p₀.1)) (𝓝 p₀)
              (𝓝 (p₀.2 - p₀.2, p₀.1 - p₀.1)) :=
            ((continuous_snd.sub continuous_const).prodMk (continuous_fst.sub continuous_const)).tendsto p₀
          rwa [sub_self, sub_self] at h
        exact (ht.eventually hφuniq).mono fun p hp hgp => by
          have hfp : φ (p.2 - p₀.2) = p.1 - p₀.1 := hp.mp (by
            dsimp only [fn]; simpa [add_sub_cancel] using hgp)
          exact Prod.ext (by change p.1 = p₀.1 + φ (p.2 - p₀.2); linarith)
            (by change p.2 = p₀.2 + (p.2 - p₀.2); linarith)
  obtain ⟨α, coord, hα0, hαcd, hαdn, hαcut, hαuniq⟩ := hex_α
  -- Also ensure `chart.embed (par.1, chart.read (par.1, st)) = st` near F p₀ on cut = 0!
  -- Actually we get `β t := chart.read (par.1, F (α t))` and use `hglobal` + `hαuniq`!
  let β : ℝ → Sect := fun t => chart.read (par.1, F (α t))
  let κ : Sect → ℝ := fun q => coord (Ginv (P (chart.embed (par.1, q))) - p₀)
  have hβ0 : β 0 = q₀ := by
    dsimp only [β]; rw [hα0, hp₀]; exact hleft_ev.self_of_nhds
  have hβ_cd : ContDiffAt ℝ 1 β 0 :=
    ContDiffAt.comp (g := fun st => chart.read (par.1, st)) (f := fun t => F (α t)) 0
      (by rw [hα0]; exact hread_cd) (hF.contDiff.contDiffAt.comp 0 hαcd)
  have hκ_cd : ContDiffAt ℝ 1 κ q₀ := by
    have hemb0 : Ginv (P (chart.embed (par.1, q₀))) = p₀ := by rw [← hp₀, hG0]
    have h1 : ContDiffAt ℝ 1 (fun q => P (chart.embed (par.1, q))) q₀ :=
      P.contDiff.contDiffAt.comp q₀ hemb_cd
    have h2 : ContDiffAt ℝ 1 (fun q => Ginv (P (chart.embed (par.1, q)))) q₀ :=
      (by rw [← hp₀]; exact hGcd : ContDiffAt ℝ 1 Ginv (P (chart.embed (par.1, q₀)))).comp q₀ h1
    exact coord.contDiff.contDiffAt.comp q₀ (h2.sub contDiffAt_const)
  have hβ_emb : (fun t => chart.embed (par.1, β t)) =ᶠ[𝓝 (0 : ℝ)] fun t => F (α t) := by
    have ht : Tendsto (fun t => F (α t)) (𝓝 0) (𝓝 (F p₀)) := by
      have hc : ContinuousAt (fun t => F (α t)) 0 :=
        hF.contDiff.continuous.continuousAt.comp hαcd.continuousAt
      have := hc.tendsto; rwa [hα0] at this
    filter_upwards [ht.eventually hright_ev, hαcut] with t hr hcut
    exact hr hcut
  have hβ_in : ∀ᶠ t in 𝓝 (0 : ℝ), chart.embed (par.1, β t) ∈ range F :=
    hβ_emb.mono fun t ht => by change (fun t => chart.embed (par.1, β t)) t ∈ range F; rw [ht]; exact mem_range_self _
  have hβ_dn : deriv β 0 ≠ 0 := by
    intro hzero
    have h1 : HasDerivAt (fun t => chart.embed (par.1, β t)) 0 0 := by
      have he0 : HasFDerivAt (fun q => chart.embed (par.1, q))
          (fderiv ℝ (fun q => chart.embed (par.1, q)) q₀) (β 0) := by
        rw [hβ0]; exact (hemb_cd.differentiableAt one_ne_zero).hasFDerivAt
      have h := he0.comp_hasDerivAt 0 (hβ_cd.differentiableAt one_ne_zero).hasDerivAt
      rw [hzero, map_zero] at h; exact h
    have h2 : HasDerivAt (fun t => F (α t)) (fderiv ℝ F p₀ (deriv α 0)) 0 := by
      have hF0 : HasFDerivAt F (fderiv ℝ F p₀) (α 0) := by
        rw [hα0]; exact (hF.contDiff.differentiable one_ne_zero p₀).hasFDerivAt
      exact hF0.comp_hasDerivAt 0 (hαcd.differentiableAt one_ne_zero).hasDerivAt
    have heq := (h1.congr_of_eventuallyEq hβ_emb.symm).unique h2
    exact hαdn (hF.immersion p₀ (heq.symm.trans (map_zero _).symm))
  have hβ_uniq : ∀ᶠ q in 𝓝 q₀, chart.embed (par.1, q) ∈ range F → q = β (κ q) := by
    have hemb_t : Tendsto (fun q => chart.embed (par.1, q)) (𝓝 q₀) (𝓝 (F p₀)) := by
      rw [hp₀]; exact (hemb_cd.continuousAt).tendsto
    have hG_t : Tendsto (fun q => Ginv (P (chart.embed (par.1, q)))) (𝓝 q₀) (𝓝 p₀) := by
      have hP0 : Tendsto (fun q => P (chart.embed (par.1, q))) (𝓝 q₀) (𝓝 (P (F p₀))) :=
        P.continuous.continuousAt.tendsto.comp hemb_t
      have hG := hGcd.continuousAt.tendsto.comp hP0
      rwa [hG0] at hG
    filter_upwards [hemb_t.eventually (Metric.ball_mem_nhds (F p₀) hρ),
      hG_t.eventually hαuniq, hcut_ev, hleft_ev] with q hq_ρ hq_α hq_cut hq_left hq_in
    obtain ⟨_, hFeq⟩ := hglobal (chart.embed (par.1, q)) hq_in hq_ρ
    have hgp : g (Ginv (P (chart.embed (par.1, q)))) = 0 := by
      dsimp only [g]; rw [hFeq]; exact hq_cut
    have hpeq := hq_α hgp
    dsimp only [β, κ]
    rw [← hpeq, hFeq, hq_left]
  have hκ0 : κ q₀ = 0 := by dsimp only [κ]; rw [← hp₀, hG0, sub_self, map_zero]
  exact ⟨β, κ, hβ0, hβ_cd, hβ_dn, hκ_cd, hκ0, hβ_in, hβ_uniq⟩

private theorem torus_no_fixed_point {sys : System} {cyc : Cycle sys} {chart : Chart}
    {raw : Raw} {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect}
    {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (nf : NormalFormData hyp ret red hc)
    {p : CPar} {rad : ℝ} {K₁ : ℝ} {F : ℝ × ℝ → State}
    (hF : EmbeddedTorusParam 1 F) (hinv : Invariant sys (scaledPar crit p.1 p.2) (range F))
    (hfix_in : branch (scaledPar crit p.1 p.2) ∈ traceSet chart (scaledPar crit p.1 p.2) rad (range F))
    (hβ_ex : ∃ (β : ℝ → Sect) (κ : Sect → ℝ),
      β 0 = branch (scaledPar crit p.1 p.2) ∧
      ContDiffAt ℝ 1 β 0 ∧ deriv β 0 ≠ 0 ∧ ContDiffAt ℝ 1 κ (branch (scaledPar crit p.1 p.2)) ∧
      κ (branch (scaledPar crit p.1 p.2)) = 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), chart.embed ((scaledPar crit p.1 p.2).1, β t) ∈ range F) ∧
      (∀ᶠ q in 𝓝 (branch (scaledPar crit p.1 p.2)),
        chart.embed ((scaledPar crit p.1 p.2).1, q) ∈ range F → q = β (κ q)))
    (hstep_in : ∀ᶠ q in 𝓝 (branch (scaledPar crit p.1 p.2)),
      chart.embed ((scaledPar crit p.1 p.2).1, q) ∈ range F →
      chart.embed ((scaledPar crit p.1 p.2).1, step ret.K (scaledPar crit p.1 p.2) q) ∈ range F)
    (hstep_cd : ContDiffAt ℝ 1 (step ret.K (scaledPar crit p.1 p.2)) (branch (scaledPar crit p.1 p.2)))
    (hstep_fix : step ret.K (scaledPar crit p.1 p.2) (branch (scaledPar crit p.1 p.2)) =
      branch (scaledPar crit p.1 p.2))
    (htoSect_0 : nf.toSect (0, p) = branch (scaledPar crit p.1 p.2))
    (htoSect_cd : ContDiffAt ℝ 1 (fun u => nf.toSect (u, p)) 0)
    (hinv_cd : ContDiffAt ℝ 1 (fun x =>
      let d := x - branch (scaledPar crit p.1 p.2)
      nf.toNF ((wChart cf.a (d.1 / p.2, d.2.1 / p.2 ^ 2), d.2.2 / p.2 ^ 2), p))
      (branch (scaledPar crit p.1 p.2)))
    (hinv_left : ∀ᶠ u in 𝓝 (0 : CState),
      (let x := nf.toSect (u, p)
       let d := x - branch (scaledPar crit p.1 p.2)
       nf.toNF ((wChart cf.a (d.1 / p.2, d.2.1 / p.2 ^ 2), d.2.2 / p.2 ^ 2), p)) = u)
    (hinv_right : ∀ᶠ x in 𝓝 (branch (scaledPar crit p.1 p.2)),
      nf.toSect (let d := x - branch (scaledPar crit p.1 p.2)
                 nf.toNF ((wChart cf.a (d.1 / p.2, d.2.1 / p.2 ^ 2), d.2.2 / p.2 ^ 2), p), p) = x)
    (hconj : ∀ᶠ u in 𝓝 (0 : CState),
      nf.toSect (nf.Q (u, p), p) = step ret.K (scaledPar crit p.1 p.2) (nf.toSect (u, p)))
    (hQ_cd : ContDiffAt ℝ 1 (fun u => nf.Q (u, p)) 0)
    (hQ_zero : nf.Q (0, p) = 0)
    (hQ_lin : ∀ u : CState, fderiv ℝ (fun x => nf.Q (x, p)) 0 u =
      (nf.A ((0, 0), p) * u.1,
       (1 + p.2 ^ 2 * deriv (fun Z => nf.B1 ((0, Z), p)) 0) * u.2))
    (hcone : ∀ᶠ q in 𝓝 (branch (scaledPar crit p.1 p.2)),
      chart.embed ((scaledPar crit p.1 p.2).1, q) ∈ range F →
      let u := let d := q - branch (scaledPar crit p.1 p.2)
               nf.toNF ((wChart cf.a (d.1 / p.2, d.2.1 / p.2 ^ 2), d.2.2 / p.2 ^ 2), p)
      |u.2| ≤ K₁ * ‖u.1‖ ^ 2)
    (hA_im : 0 < (nf.A ((0, 0), p)).im) : False := by
  let _ := hF; let _ := hinv; let _ := hfix_in
  let par := scaledPar crit p.1 p.2
  let q₀ := branch par
  let invS : Sect → CState := fun x =>
    let d := x - q₀
    nf.toNF ((wChart cf.a (d.1 / p.2, d.2.1 / p.2 ^ 2), d.2.2 / p.2 ^ 2), p)
  obtain ⟨β, κ, hβ0, hβcd, hβdn, hκcd, hκ0, hβin, hβuniq⟩ := hβ_ex
  have hinv0 : invS q₀ = 0 := by
    have h0 := hinv_left.self_of_nhds
    change invS (nf.toSect (0, p)) = 0 at h0
    rwa [htoSect_0] at h0
  let γnf : ℝ → CState := fun t => invS (β t)
  have hγ0 : γnf 0 = 0 := by dsimp only [γnf]; rw [hβ0, hinv0]
  have hγcd : ContDiffAt ℝ 1 γnf 0 :=
    ContDiffAt.comp (g := invS) (f := β) 0 (by rw [hβ0]; exact hinv_cd) hβcd
  have hγdn : deriv γnf 0 ≠ 0 := by
    intro hz
    have h1 : HasDerivAt (fun t => nf.toSect (γnf t, p)) 0 0 := by
      have ht0 : HasFDerivAt (fun u => nf.toSect (u, p)) (fderiv ℝ (fun u => nf.toSect (u, p)) 0) (γnf 0) := by
        rw [hγ0]; exact (htoSect_cd.differentiableAt one_ne_zero).hasFDerivAt
      have h := ht0.comp_hasDerivAt 0 (hγcd.differentiableAt one_ne_zero).hasDerivAt
      rw [hz, map_zero] at h; exact h
    have hβ_t : Tendsto β (𝓝 0) (𝓝 q₀) := by
      have := hβcd.continuousAt.tendsto; rwa [hβ0] at this
    have heq : (fun t => nf.toSect (γnf t, p)) =ᶠ[𝓝 0] β :=
      (hβ_t.eventually hinv_right).mono fun t ht => ht
    exact hβdn ((h1.congr_of_eventuallyEq heq.symm).deriv)
  have hZ_d0 : deriv (fun t => (γnf t).2) 0 = 0 := by
    have hβ_t : Tendsto β (𝓝 0) (𝓝 q₀) := by
      have := hβcd.continuousAt.tendsto; rwa [hβ0] at this
    have hbd : ∀ᶠ t : ℝ in 𝓝 0, |(γnf t).2| ≤ K₁ * ‖(γnf t).1‖ ^ 2 := by
      filter_upwards [hβ_t.eventually hcone, hβin] with t ht hin
      exact ht hin
    have hwc : HasDerivAt (fun t => (γnf t).1) (deriv (fun t => (γnf t).1) 0) 0 :=
      (hγcd.fst.differentiableAt one_ne_zero).hasDerivAt
    have hzc : HasDerivAt (fun t => (γnf t).2) (deriv (fun t => (γnf t).2) 0) 0 :=
      (hγcd.snd.differentiableAt one_ne_zero).hasDerivAt
    have hlim_z : Tendsto (fun t : ℝ => (γnf t).2 / t) (𝓝[≠] 0) (𝓝 (deriv (fun t => (γnf t).2) 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hzc).congr' (Eventually.of_forall fun t => by
        simp [slope_def_field, show (γnf 0).2 = 0 from congrArg Prod.snd hγ0])
    have hlim_w : Tendsto (fun t : ℝ => K₁ * ‖(γnf t).1‖ ^ 2 / |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hw : Tendsto (fun t : ℝ => ‖(γnf t).1‖ / |t|) (𝓝[≠] 0) (𝓝 ‖deriv (fun t => (γnf t).1) 0‖) :=
        (hasDerivAt_iff_tendsto_slope.mp hwc).norm.congr' (Eventually.of_forall fun t => by
          rw [slope_def_module, show (γnf 0).1 = 0 from congrArg Prod.fst hγ0, sub_zero,
            sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div])
      have hw0 : Tendsto (fun t : ℝ => K₁ * ‖(γnf t).1‖) (𝓝[≠] 0) (𝓝 0) := by
        have h : ContinuousAt (fun t : ℝ => K₁ * ‖(γnf t).1‖) 0 :=
          continuousAt_const.mul hwc.continuousAt.norm
        have ht : Tendsto (fun t : ℝ => K₁ * ‖(γnf t).1‖) (𝓝[≠] 0) (𝓝 (K₁ * ‖(γnf 0).1‖)) :=
          h.tendsto.mono_left nhdsWithin_le_nhds
        rwa [show (γnf 0).1 = 0 from congrArg Prod.fst hγ0, norm_zero, mul_zero] at ht
      have hprod := hw0.mul hw
      rw [zero_mul] at hprod
      exact hprod.congr' (Eventually.of_forall fun t => by ring)
    have hle_0 : |deriv (fun t => (γnf t).2) 0| ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_z.abs hlim_w
        ((hbd.filter_mono nhdsWithin_le_nhds).mono fun t ht => by
          dsimp only; rw [abs_div]; exact div_le_div_of_nonneg_right ht (abs_nonneg t))
    exact abs_eq_zero.mp (le_antisymm hle_0 (abs_nonneg _))
  have hw_dn : deriv (fun t => (γnf t).1) 0 ≠ 0 := by
    intro hw0; apply hγdn
    have hd := ((hγcd.fst.differentiableAt one_ne_zero).hasDerivAt.prodMk
      (hγcd.snd.differentiableAt one_ne_zero).hasDerivAt).deriv
    rw [hw0, hZ_d0] at hd; exact hd
  let s : ℝ → ℝ := fun t => κ (step ret.K par (β t))
  have hs_cd : ContDiffAt ℝ 1 s 0 := by
    have h1 : ContDiffAt ℝ 1 (fun t => step ret.K par (β t)) 0 :=
      ContDiffAt.comp (g := step ret.K par) (f := β) 0 (by rw [hβ0]; exact hstep_cd) hβcd
    have h2 : ContDiffAt ℝ 1 κ (step ret.K par (β 0)) := by rw [hβ0, hstep_fix]; exact hκcd
    exact ContDiffAt.comp (g := κ) (f := fun t => step ret.K par (β t)) 0 h2 h1
  have hs0 : s 0 = 0 := by dsimp only [s]; rw [hβ0, hstep_fix, hκ0]
  have hQ_ev : (fun t => nf.Q (γnf t, p)) =ᶠ[𝓝 (0 : ℝ)] fun t => γnf (s t) := by
    have hβ_t : Tendsto β (𝓝 0) (𝓝 q₀) := by
      have := hβcd.continuousAt.tendsto; rwa [hβ0] at this
    have hγ_t : Tendsto γnf (𝓝 0) (𝓝 0) := by
      have := hγcd.continuousAt.tendsto; rwa [hγ0] at this
    have hst_t : Tendsto (fun t => step ret.K par (β t)) (𝓝 0) (𝓝 q₀) := by
      have h := hstep_cd.continuousAt.tendsto.comp hβ_t; rwa [hstep_fix] at h
    have hQ_t : Tendsto (fun t => nf.Q (γnf t, p)) (𝓝 0) (𝓝 0) := by
      have h := hQ_cd.continuousAt.tendsto.comp hγ_t; rwa [hQ_zero] at h
    filter_upwards [hβ_t.eventually hstep_in, hβin, hst_t.eventually hβuniq,
      hQ_t.eventually hinv_left, hβ_t.eventually hinv_right,
      hγ_t.eventually hconj] with t hsin hbin huniq hl hr hc
    have hst_eq : step ret.K par (β t) = β (s t) := huniq (hsin hbin)
    have h1 : nf.toSect (nf.Q (γnf t, p), p) = step ret.K par (β t) := by rw [hc, hr]
    rw [hst_eq] at h1
    have h2 := congrArg invS h1
    change invS (nf.toSect (nf.Q (γnf t, p), p)) = invS (β (s t)) at h2
    exact hl.symm.trans h2
  have hL : HasDerivAt (fun t => nf.Q (γnf t, p))
      (fderiv ℝ (fun u => nf.Q (u, p)) 0 (deriv γnf 0)) 0 := by
    have hQ0 : HasFDerivAt (fun u => nf.Q (u, p)) (fderiv ℝ (fun u => nf.Q (u, p)) 0) (γnf 0) := by
      rw [hγ0]; exact (hQ_cd.differentiableAt one_ne_zero).hasFDerivAt
    exact hQ0.comp_hasDerivAt 0 (hγcd.differentiableAt one_ne_zero).hasDerivAt
  have hR : HasDerivAt (fun t => γnf (s t)) (deriv s 0 • deriv γnf 0) 0 := by
    have hγ0_d : HasDerivAt γnf (deriv γnf 0) (s 0) := by
      rw [hs0]; exact (hγcd.differentiableAt one_ne_zero).hasDerivAt
    exact hγ0_d.scomp 0 (hs_cd.differentiableAt one_ne_zero).hasDerivAt
  have heq_d := congrArg Prod.fst ((hL.congr_of_eventuallyEq hQ_ev.symm).unique hR)
  rw [hQ_lin] at heq_d
  have hdw : deriv (fun t => (γnf t).1) 0 = (deriv γnf 0).1 :=
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hγcd.differentiableAt one_ne_zero).hasDerivAt).deriv
  have heq_c : nf.A ((0, 0), p) * (deriv γnf 0).1 = ((deriv s 0 : ℝ) : ℂ) * (deriv γnf 0).1 := by
    simpa [Complex.real_smul] using heq_d
  have hA_real : nf.A ((0, 0), p) = ((deriv s 0 : ℝ) : ℂ) :=
    mul_right_cancel₀ (by rwa [← hdw]) heq_c
  have := congrArg Complex.im hA_real
  rw [Complex.ofReal_im] at this
  linarith

private theorem torus_section_open_in_circle {sys : System} {chart : Chart} {par : Params}
    {rad : ℝ} {F : ℝ × ℝ → State} {γ : ℝ → Sect}
    (hF : EmbeddedTorusParam 1 F) (hinv : Invariant sys par (range F))
    (hγ_cd : ContDiff ℝ 1 γ) (hγ_per : ∀ θ, γ (θ + 2 * Real.pi) = γ θ)
    (hγ_inj : ∀ θ₁ θ₂, γ θ₁ = γ θ₂ → ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi))
    (hγ_dn : ∀ θ, deriv γ θ ≠ 0)
    (hhits_sub : traceSet chart par rad (range F) ⊆ range γ)
    (hhits_ne : (traceSet chart par rad (range F)).Nonempty)
    (hhits_comp : IsCompact (traceSet chart par rad (range F)))
    (hγ_rad : ∀ θ, ‖γ θ‖ < rad)
    (hcut_cd : ∀ θ, ContDiffAt ℝ 1 chart.cut (chart.embed (par.1, γ θ)))
    (hread_cd : ∀ θ, ContDiffAt ℝ 1 (fun st => chart.read (par.1, st)) (chart.embed (par.1, γ θ)))
    (hemb_cd : ∀ θ, ContDiffAt ℝ 1 (fun q => chart.embed (par.1, q)) (γ θ))
    (hleft_ev : ∀ θ, ∀ᶠ q in 𝓝 (γ θ), chart.read (par.1, chart.embed (par.1, q)) = q)
    (hright_ev : ∀ θ, ∀ᶠ st in 𝓝 (chart.embed (par.1, γ θ)),
      chart.cut st = 0 → chart.embed (par.1, chart.read (par.1, st)) = st)
    (hcut_ev : ∀ θ, ∀ᶠ q in 𝓝 (γ θ), chart.cut (chart.embed (par.1, q)) = 0)
    (htrans : ∀ θ, fderiv ℝ chart.cut (chart.embed (par.1, γ θ))
      (sys.speed (par, chart.embed (par.1, γ θ))) ≠ 0) :
    traceSet chart par rad (range F) = range γ := by
  let hits := traceSet chart par rad (range F)
  let S : Set ℝ := γ ⁻¹' hits
  have hS_ne : S.Nonempty := by
    obtain ⟨q, hq⟩ := hhits_ne; obtain ⟨θ, rfl⟩ := hhits_sub hq; exact ⟨θ, hq⟩
  have hS_closed : IsClosed S := hhits_comp.isClosed.preimage hγ_cd.continuous
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro θ₀ hθ₀
    have hq₀ : γ θ₀ ∈ hits := hθ₀
    obtain ⟨p₀, hp₀⟩ := hq₀.2
    obtain ⟨β, _, hβ0, hβcd, hβdn, _, _, hβin, _⟩ :=
      torus_section_curve hF hinv hq₀ hp₀
        (by rw [hp₀]; exact hcut_cd θ₀) (by rw [hp₀]; exact hread_cd θ₀)
        (hemb_cd θ₀) (hleft_ev θ₀) (by rw [hp₀]; exact hright_ev θ₀)
        (hcut_ev θ₀) (by rw [hp₀]; exact htrans θ₀)
    have hcoord_ex : ∃ ℓ : Sect →L[ℝ] ℝ, ℓ (deriv γ θ₀) ≠ 0 := by
      have hd := hγ_dn θ₀
      by_cases h1 : (deriv γ θ₀).1 ≠ 0
      · exact ⟨ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ), h1⟩
      · by_cases h2 : (deriv γ θ₀).2.1 ≠ 0
        · exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)), h2⟩
        · push Not at h1 h2
          exact ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
            fun h3 => hd (Prod.ext h1 (Prod.ext h2 h3))⟩
    obtain ⟨ℓ, hℓ_ne⟩ := hcoord_ex
    let fn : ℝ × ℝ → ℝ := fun q => ℓ (γ (θ₀ + q.2)) - (ℓ (γ θ₀) + q.1)
    have hfn_cd : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ContDiffAt ℝ 1 fn q :=
      Eventually.of_forall fun q =>
        (ℓ.contDiff.contDiffAt.comp q (hγ_cd.contDiffAt.comp q (contDiffAt_const.add contDiffAt_snd))).sub
          (contDiffAt_const.add contDiffAt_fst)
    have hfn_inv : (fderiv ℝ fn (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
      have hd : HasDerivAt (fun y : ℝ => fn (0, y)) (ℓ (deriv γ θ₀)) 0 := by
        have h1 : HasDerivAt (fun y : ℝ => γ (θ₀ + y)) (deriv γ θ₀) 0 := by
          have hg0 : HasDerivAt γ (deriv γ θ₀) (θ₀ + id 0) := by
            simpa using (hγ_cd.differentiable one_ne_zero θ₀).hasDerivAt
          have hc := hg0.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ₀)
          simpa [Function.comp_def] using hc
        have h2 : HasDerivAt (fun y : ℝ => ℓ (γ (θ₀ + y)) - (ℓ (γ θ₀) + 0)) (ℓ (deriv γ θ₀)) 0 :=
          (ℓ.hasFDerivAt.comp_hasDerivAt 0 h1).sub_const _
        exact h2
      have hc : HasDerivAt (fun y : ℝ => fn (0, y)) (fderiv ℝ fn (0, 0) (0, 1)) 0 :=
        ((hfn_cd.self_of_nhds).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0))
      exact invertible_scalar (by change fderiv ℝ fn (0, 0) (0, 1) ≠ 0; rw [hc.unique hd]; exact hℓ_ne)
    obtain ⟨ψ, hψ0, hψcd, _, hψuniq⟩ := implicit_near_C 1 one_ne_zero hfn_cd (by simp [fn]) hfn_inv
    let θ_fn : ℝ → ℝ := fun t => θ₀ + ψ (ℓ (β t) - ℓ (γ θ₀))
    have hθ_0 : θ_fn 0 = θ₀ := by simp [θ_fn, hβ0, hψ0]
    have hθ_cd : ContDiffAt ℝ 1 θ_fn 0 := by
      have h1 : ContDiffAt ℝ 1 (fun t => ℓ (β t) - ℓ (γ θ₀)) 0 :=
        (ℓ.contDiff.contDiffAt.comp 0 hβcd).sub contDiffAt_const
      exact contDiffAt_const.add
        (ContDiffAt.comp (g := ψ) (f := fun t => ℓ (β t) - ℓ (γ θ₀)) 0
          (by simpa [hβ0] using hψcd.self_of_nhds) h1)
    -- Compactness + hγ_inj: points of range γ close to γ θ₀ have unique preimage close to θ₀!
    obtain ⟨η, hη, huniq_η⟩ := Metric.eventually_nhds_iff.mp
      (show ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), fn q = 0 ↔ ψ q.1 = q.2 from hψuniq)
    have hclose_pull : ∀ᶠ q in 𝓝 (γ θ₀), q ∈ range γ →
        ∃ θ : ℝ, |θ - θ₀| < η / 2 ∧ γ θ = q := by
      have h2pi := Real.two_pi_pos
      let dom := Icc (θ₀ - Real.pi) (θ₀ + Real.pi)
      let rest := dom \ Ioo (θ₀ - η / 2) (θ₀ + η / 2)
      have hrest_c : IsCompact rest := isCompact_Icc.diff isOpen_Ioo
      have hnot_in : ∀ θ ∈ rest, γ θ ≠ γ θ₀ := by
        intro θ hθ heq
        obtain ⟨k, hk⟩ := hγ_inj θ θ₀ heq
        have hk_abs : |(k : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
          have : |θ - θ₀| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1.1], by linarith [hθ.1.2]⟩
          rwa [hk, abs_mul, abs_of_pos h2pi] at this
        have hk0 : k = 0 := by
          have : |(k : ℝ)| < 1 := by nlinarith
          have ⟨h1, h2⟩ := abs_lt.mp this
          have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
          have h2' : k < (1 : ℤ) := by exact_mod_cast h2
          omega
        have hθe : θ = θ₀ := by simp [hk0] at hk; linarith
        exact hθ.2 ⟨by linarith, by linarith⟩
      obtain ⟨ρ, hρ, hdom⟩ : ∃ ρ > 0, ∀ θ ∈ dom, dist (γ θ) (γ θ₀) < ρ → |θ - θ₀| < η / 2 := by
        by_cases hne : rest.Nonempty
        · obtain ⟨tm, htm, hmin⟩ := hrest_c.exists_isMinOn hne
            ((hγ_cd.continuous.dist continuous_const).continuousOn)
          refine ⟨dist (γ tm) (γ θ₀), dist_pos.mpr (hnot_in tm htm), fun θ hθ hlt => ?_⟩
          by_contra hnot; push Not at hnot
          have hnr : θ ∈ rest := ⟨hθ, fun ⟨a, b⟩ => by
            have : |θ - θ₀| < η / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
            exact not_le_of_gt this hnot⟩
          exact not_le_of_gt hlt (isMinOn_iff.mp hmin θ hnr)
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          refine ⟨1, one_pos, fun θ hθ _ => ?_⟩
          by_contra hnot
          have hnr : θ ∈ rest := ⟨hθ, fun ⟨a, b⟩ => hnot (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
          exact Set.notMem_empty θ (hne ▸ hnr)
      filter_upwards [Metric.ball_mem_nhds (γ θ₀) hρ] with q hq hqin
      obtain ⟨θ, rfl⟩ := hqin
      let k : ℤ := ⌊(θ - (θ₀ - Real.pi)) / (2 * Real.pi)⌋
      let θ' := θ - (k : ℝ) * (2 * Real.pi)
      have hθ'_dom : θ' ∈ dom := by
        have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ - (θ₀ - Real.pi)) / (2 * Real.pi)))
        have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ - (θ₀ - Real.pi)) / (2 * Real.pi)))
        exact ⟨by dsimp only [θ']; linarith, by dsimp only [θ']; linarith⟩
      have hγ_eq : γ θ' = γ θ := by
        have := per_add_zsmul hγ_per θ' k
        simpa [θ', sub_add_cancel] using this.symm
      exact ⟨θ', hdom θ' hθ'_dom (by rwa [hγ_eq]), hγ_eq⟩
    have hθ_in : ∀ᶠ t in 𝓝 (0 : ℝ), β t = γ (θ_fn t) := by
      have hβ_t : Tendsto β (𝓝 0) (𝓝 (γ θ₀)) := by
        have := hβcd.continuousAt.tendsto; rwa [hβ0] at this
      have hβ_rad : ∀ᶠ t in 𝓝 (0 : ℝ), ‖β t‖ < rad :=
        (continuous_norm.continuousAt.tendsto.comp hβ_t).eventually (gt_mem_nhds (hγ_rad θ₀))
      have hℓ_near : ∀ᶠ t in 𝓝 (0 : ℝ), |ℓ (β t) - ℓ (γ θ₀)| < η := by
        have hc : ContinuousAt (fun t => ℓ (β t) - ℓ (γ θ₀)) 0 :=
          (ℓ.continuous.continuousAt.comp hβcd.continuousAt).sub continuousAt_const
        have ht0 : Tendsto (fun t => ℓ (β t) - ℓ (γ θ₀)) (𝓝 0) (𝓝 0) := by
          have := hc.tendsto; rwa [hβ0, sub_self] at this
        exact Filter.mem_of_superset (ht0.eventually (Metric.ball_mem_nhds 0 hη)) fun t ht => by
          simpa [Metric.mem_ball, Real.dist_eq] using ht
      filter_upwards [hβ_t.eventually hclose_pull, hβ_rad, hβin, hℓ_near] with t hcp hr hi hl
      obtain ⟨θ, hθ_dist, hγθ⟩ := hcp (hhits_sub ⟨mem_closedBall_zero_iff.mpr hr.le, hi⟩)
      have hdist_p : dist (ℓ (β t) - ℓ (γ θ₀), θ - θ₀) (0, 0) < η := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
        exact max_lt hl (by linarith)
      have hfn0 : fn (ℓ (β t) - ℓ (γ θ₀), θ - θ₀) = 0 := by
        dsimp only [fn]; rw [add_sub_cancel, hγθ]; ring
      have hψ_eq : ψ (ℓ (β t) - ℓ (γ θ₀)) = θ - θ₀ := (huniq_η hdist_p).mp hfn0
      have : θ_fn t = θ := by dsimp only [θ_fn]; linarith
      rw [this, hγθ]
    have hθ_dn : deriv θ_fn 0 ≠ 0 := by
      intro hz
      have h1 : HasDerivAt (fun t => γ (θ_fn t)) 0 0 := by
        have hγ0_d : HasDerivAt γ (deriv γ θ₀) (θ_fn 0) := by
          rw [hθ_0]; exact (hγ_cd.differentiable one_ne_zero θ₀).hasDerivAt
        have h := hγ0_d.scomp 0 (hθ_cd.differentiableAt one_ne_zero).hasDerivAt
        rw [hz, zero_smul] at h; exact h
      exact hβdn ((h1.congr_of_eventuallyEq hθ_in).deriv)
    have hβ_hits : ∀ᶠ t in 𝓝 (0 : ℝ), θ_fn t ∈ S := by
      have hβ_t : Tendsto β (𝓝 0) (𝓝 (γ θ₀)) := by
        have := hβcd.continuousAt.tendsto; rwa [hβ0] at this
      have hβ_rad : ∀ᶠ t in 𝓝 (0 : ℝ), ‖β t‖ < rad :=
        (continuous_norm.continuousAt.tendsto.comp hβ_t).eventually (gt_mem_nhds (hγ_rad θ₀))
      filter_upwards [hθ_in, hβ_rad, hβin] with t h1 h2 h3
      change γ (θ_fn t) ∈ hits
      rw [← h1]; exact ⟨mem_closedBall_zero_iff.mpr h2.le, h3⟩
    have hθ_cont_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt θ_fn t :=
      ((hθ_cd.eventually (by simp)).mono fun t ht => ht.continuousAt)
    obtain ⟨δ, hδ, hsub_δ⟩ := Metric.eventually_nhds_iff.mp (hβ_hits.and hθ_cont_ev)
    have hcont : ContinuousOn θ_fn (Icc (-δ / 2) (δ / 2)) := fun t ht =>
      (hsub_δ (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2])).2.continuousWithinAt
    have hdiff0 := (hθ_cd.differentiableAt one_ne_zero).hasDerivAt
    -- Find t₁, t₂ near 0 with θ_fn t₁ < θ₀ < θ_fn t₂ using deriv θ_fn 0 ≠ 0!
    have hex_lr : ∃ a ∈ Icc (-δ / 2) (δ / 2), ∃ b ∈ Icc (-δ / 2) (δ / 2), θ_fn a < θ₀ ∧ θ₀ < θ_fn b := by
      have hlim := hasDerivAt_iff_tendsto_slope.mp hdiff0
      have hball : ∀ᶠ t : ℝ in 𝓝[≠] 0, |slope θ_fn 0 t - deriv θ_fn 0| < |deriv θ_fn 0| / 2 :=
        (hlim.eventually (Metric.ball_mem_nhds _ (half_pos (abs_pos.mpr hθ_dn)))).mono
          fun t ht => by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hpos_t : ∃ r ∈ Ioc 0 (δ / 2), |slope θ_fn 0 r - deriv θ_fn 0| < |deriv θ_fn 0| / 2 := by
        have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, |slope θ_fn 0 t - deriv θ_fn 0| < |deriv θ_fn 0| / 2 :=
          hball.filter_mono (nhdsWithin_mono _ fun _ h => ne_of_gt h)
        have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ / 2 :=
          eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hδ))
        obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
        exact ⟨r, ⟨hr3, hr2.le⟩, hr1⟩
      obtain ⟨r, ⟨hr_p, hr_l⟩, hr_s⟩ := hpos_t
      have hneg_t : ∃ l ∈ Ico (-δ / 2) 0, |slope θ_fn 0 l - deriv θ_fn 0| < |deriv θ_fn 0| / 2 := by
        have h1 : ∀ᶠ t : ℝ in 𝓝[<] 0, |slope θ_fn 0 t - deriv θ_fn 0| < |deriv θ_fn 0| / 2 :=
          hball.filter_mono (nhdsWithin_mono _ fun _ h => ne_of_lt h)
        have h2 : ∀ᶠ t : ℝ in 𝓝[<] 0, -δ / 2 < t :=
          eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by linarith))
        obtain ⟨l, ⟨hl1, hl2⟩, hl3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
        exact ⟨l, ⟨hl2.le, hl3⟩, hl1⟩
      obtain ⟨l, ⟨hl_l, hl_n⟩, hl_s⟩ := hneg_t
      rcases lt_or_gt_of_ne hθ_dn with hd_neg | hd_pos
      · have hsl_r : slope θ_fn 0 r < 0 := by
          have := (abs_lt.mp hr_s).2; rw [abs_of_neg hd_neg] at this; linarith
        have hsl_l : slope θ_fn 0 l < 0 := by
          have := (abs_lt.mp hl_s).2; rw [abs_of_neg hd_neg] at this; linarith
        have hr_lt : θ_fn r < θ₀ := by
          rw [slope_def_field, hθ_0, sub_zero] at hsl_r
          linarith [(div_neg_iff.mp hsl_r).resolve_left (fun h => by linarith [h.2]) |>.1]
        have hl_gt : θ₀ < θ_fn l := by
          rw [slope_def_field, hθ_0, sub_zero] at hsl_l
          linarith [(div_neg_iff.mp hsl_l).resolve_right (fun h => by linarith [h.2]) |>.1]
        exact ⟨r, ⟨by linarith, hr_l⟩, l, ⟨hl_l, by linarith⟩, hr_lt, hl_gt⟩
      · have hsl_r : 0 < slope θ_fn 0 r := by
          have := (abs_lt.mp hr_s).1; rw [abs_of_pos hd_pos] at this; linarith
        have hsl_l : 0 < slope θ_fn 0 l := by
          have := (abs_lt.mp hl_s).1; rw [abs_of_pos hd_pos] at this; linarith
        have hr_gt : θ₀ < θ_fn r := by
          rw [slope_def_field, hθ_0, sub_zero] at hsl_r
          linarith [(div_pos_iff.mp hsl_r).resolve_right (fun h => by linarith [h.2]) |>.1]
        have hl_lt : θ_fn l < θ₀ := by
          rw [slope_def_field, hθ_0, sub_zero] at hsl_l
          linarith [(div_pos_iff.mp hsl_l).resolve_left (fun h => by linarith [h.2]) |>.1]
        exact ⟨l, ⟨hl_l, by linarith⟩, r, ⟨by linarith, hr_l⟩, hl_lt, hr_gt⟩
    obtain ⟨a, ha, b, hb, ha_lt, hb_gt⟩ := hex_lr
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨ha_lt, hb_gt⟩) fun θ hθ => ?_
    have hmem : ∃ t ∈ Icc (-δ / 2) (δ / 2), θ_fn t = θ := by
      rcases le_total a b with hab | hba
      · obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc hab
          (hcont.mono (Icc_subset_Icc ha.1 hb.2)) ⟨hθ.1.le, hθ.2.le⟩
        exact ⟨t, Icc_subset_Icc ha.1 hb.2 ht, hteq⟩
      · obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' hba
          (hcont.mono (Icc_subset_Icc hb.1 ha.2)) ⟨hθ.1.le, hθ.2.le⟩
        exact ⟨t, Icc_subset_Icc hb.1 ha.2 ht, hteq⟩
    obtain ⟨t, ht, hteq⟩ := hmem
    rw [← hteq]
    exact (hsub_δ (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2])).1
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  apply Subset.antisymm hhits_sub
  rintro _ ⟨θ, rfl⟩
  exact (hS_univ ▸ mem_univ θ : θ ∈ S)

/-! ### Section 3: Box (2.15) pullback and uniform normal-form estimates -/

private def invToSectOf {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (nf : NormalFormData hyp ret red hc) (p : CPar) (x : Sect) : CState :=
  let d := x - branch (scaledPar crit p.1 p.2)
  nf.toNF ((wChart cf.a (d.1 / p.2, d.2.1 / p.2 ^ 2), d.2.2 / p.2 ^ 2), p)

private lemma upper_im_pos_scaled {K : Params × Sect → Sect} {m : Sect → ℝ} {cf : Coeff}
    {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (red : Reduction K m cf branch rate) (hc : Critical (logPair K branch rate) crit)
    (ha : 0 < cf.a) :
    ∀ᶠ p : CPar in 𝓝 0, 0 < p.2 → 0 < (upper K branch rate (scaledPar crit p.1 p.2)).im := by
  have hsc_t : Tendsto (fun p : CPar => scaledPar crit p.1 p.2) (𝓝 0) (𝓝 0) := by
    have h0 : scaledPar crit (0 : CPar).1 (0 : CPar).2 = 0 := by unfold scaledPar; simp [hc.initial]
    have hcr : ContinuousAt crit 0 := hc.smooth.atBase.continuousAt
    have hsq : ContinuousAt (fun p : CPar => p.2 ^ 2) 0 := (continuous_snd.pow 2).continuousAt
    have hc' : ContinuousAt (fun p : CPar => scaledPar crit p.1 p.2) 0 := by
      unfold scaledPar
      exact ((hcr.comp_of_eq hsq (by simp)).add (hsq.mul continuousAt_fst)).prodMk hsq
    have := hc'.tendsto; rwa [h0] at this
  have hcoef_lo : ∀ᶠ p : CPar in 𝓝 0, cf.a / 2 < coef K branch rate (scaledPar crit p.1 p.2) :=
    hsc_t.eventually (continuousAt_const.eventually_lt red.smoothCoef.atBase.continuousAt
      (by rw [red.coefZero]; linarith))
  have hsq_c : Continuous (fun p : CPar => p.2 ^ 2) := continuous_snd.pow 2
  have hsq_t : Tendsto (fun p : CPar => p.2 ^ 2) (𝓝 0) (𝓝 0) := by
    have h := hsq_c.tendsto (0 : CPar); rwa [show ((0 : CPar).2) ^ 2 = 0 by simp] at h
  have hsum_lip : ∃ L > 0, ∀ᶠ p : CPar in 𝓝 0,
      |sumAt K branch rate (scaledPar crit p.1 p.2) - sumAt K branch rate (curve crit (p.2 ^ 2))| ≤
        L * (p.2 ^ 2 * |p.1|) := by
    have hd_cont : ContinuousAt (fun par : Params => ‖fderiv ℝ (sumAt K branch rate) par‖) 0 :=
      (red.smoothSum.atBase.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt.norm
    let L := ‖fderiv ℝ (sumAt K branch rate) 0‖ + 1
    have hL : 0 < L := by positivity
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hd_cont.eventually_lt continuousAt_const (by linarith : _ < L)).and red.smoothSum)
    have hcr_t : Tendsto (fun p : CPar => curve crit (p.2 ^ 2)) (𝓝 0) (𝓝 0) :=
      hc.near.comp hsq_t
    refine ⟨L, hL, ?_⟩
    filter_upwards [hsc_t.eventually (Metric.ball_mem_nhds 0 hρ),
      hcr_t.eventually (Metric.ball_mem_nhds 0 hρ)] with p hp1 hp2
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := sumAt K branch rate) (s := Metric.ball (0 : Params) ρ)
      (fun x hx => (hball hx).2.differentiableAt (by simp))
      (fun x hx => (hball hx).1.le)
      (convex_ball 0 ρ) hp2 hp1
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := sumAt K branch rate) (s := Metric.ball (0 : Params) ρ)
      (fun x hx => (hball hx).2.differentiableAt (by simp))
      (fun x hx => (hball hx).1.le)
      (convex_ball 0 ρ) hp2 hp1
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := sumAt K branch rate) (s := Metric.ball (0 : Params) ρ)
      (fun x hx => (hball hx).2.differentiableAt (by simp))
      (fun x hx => (hball hx).1.le)
      (convex_ball 0 ρ) hp2 hp1
    simpa [Real.norm_eq_abs, Prod.norm_def, scaledPar, curve,
      max_eq_left (mul_nonneg (sq_nonneg p.2) (abs_nonneg p.1))] using hmv
  obtain ⟨L, hL, hsum_ev⟩ := hsum_lip
  have hprod_hi : ∀ᶠ p : CPar in 𝓝 0, |prodAt K branch rate (curve crit (p.2 ^ 2))| ≤ 2 * cf.a * p.2 ^ 2 := by
    have hc_t : Tendsto (fun p : CPar => curve crit (p.2 ^ 2)) (𝓝 0) (𝓝 0) :=
      hc.near.comp hsq_t
    have hco_lo : ∀ᶠ par : Params in 𝓝 0, 0 < coef K branch rate par :=
      continuousAt_const.eventually_lt red.smoothCoef.atBase.continuousAt (by rw [red.coefZero]; exact ha)
    have hco_hi : ∀ᶠ par : Params in 𝓝 0, coef K branch rate par < 2 * cf.a :=
      red.smoothCoef.atBase.continuousAt.eventually_lt continuousAt_const (by rw [red.coefZero]; linarith)
    filter_upwards [hc_t.eventually hco_lo, hc_t.eventually hco_hi] with p h1 h2
    simp only [prodAt, curve, abs_mul, abs_of_nonneg (sq_nonneg p.2)] at h1 h2 ⊢
    rw [abs_of_pos h1]
    nlinarith [sq_nonneg p.2, h2]
  let C_s := 2 * cf.a + L
  have hCs_pos : 0 < C_s := by positivity
  have hsum_on_ev : ∀ᶠ p : CPar in 𝓝 0,
      sumAt K branch rate (curve crit (p.2 ^ 2)) = -prodAt K branch rate (curve crit (p.2 ^ 2)) :=
    hsq_t.eventually (red.onCritical hc)
  filter_upwards [hcoef_lo, hsum_ev, hprod_hi, hsum_on_ev,
    hsq_t.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * cf.a / C_s ^ 2 by positivity)),
    ((continuous_fst : Continuous fun p : CPar => p.1).tendsto (0 : CPar)).eventually
      (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with p hc_lo hs_ev hp_hi hsum_on hδ_sm hv_sm hδp
  have hv1 : |p.1| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hv_sm : |p.1| < 1).le
  have hsum_bd : |sumAt K branch rate (scaledPar crit p.1 p.2)| ≤ C_s * p.2 ^ 2 := by
    have hsum_le : |sumAt K branch rate (scaledPar crit p.1 p.2)| ≤
        |sumAt K branch rate (scaledPar crit p.1 p.2) - sumAt K branch rate (curve crit (p.2 ^ 2))| +
        |prodAt K branch rate (curve crit (p.2 ^ 2))| := by
      have htri1 := abs_sub_le (sumAt K branch rate (scaledPar crit p.1 p.2))
        (sumAt K branch rate (curve crit (p.2 ^ 2))) 0
      simp only [sub_zero] at htri1
      have habs : |sumAt K branch rate (curve crit (p.2 ^ 2))| =
          |prodAt K branch rate (curve crit (p.2 ^ 2))| := by rw [hsum_on, abs_neg]
      linarith only [htri1, habs]
    have h1 : |sumAt K branch rate (scaledPar crit p.1 p.2) - sumAt K branch rate (curve crit (p.2 ^ 2))| ≤
        L * p.2 ^ 2 := by
      calc |sumAt K branch rate (scaledPar crit p.1 p.2) - sumAt K branch rate (curve crit (p.2 ^ 2))|
          ≤ L * (p.2 ^ 2 * |p.1|) := hs_ev
        _ ≤ L * (p.2 ^ 2 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hv1 (sq_nonneg p.2)) hL.le
        _ = L * p.2 ^ 2 := by ring
    dsimp only [C_s]; linarith [hsum_le, h1, hp_hi]
  have hdiscr : sumAt K branch rate (scaledPar crit p.1 p.2) ^ 2 -
      4 * prodAt K branch rate (scaledPar crit p.1 p.2) < 0 := by
    have hsq : sumAt K branch rate (scaledPar crit p.1 p.2) ^ 2 ≤ C_s ^ 2 * (p.2 ^ 2) ^ 2 := by
      have := sq_le_sq' (by linarith [(abs_le.mp hsum_bd).1]) (abs_le.mp hsum_bd).2
      linarith
    have hpr : 2 * cf.a * p.2 ^ 2 < 4 * prodAt K branch rate (scaledPar crit p.1 p.2) := by
      have hc' : cf.a / 2 < coef K branch rate (scaledPar crit p.1 p.2) := hc_lo
      have hpos2 : 0 < p.2 ^ 2 := sq_pos_of_pos hδp
      have hmul := mul_lt_mul_of_pos_right hc' hpos2
      change 2 * cf.a * p.2 ^ 2 < 4 * (p.2 ^ 2 * coef K branch rate (scaledPar crit p.1 p.2))
      linarith
    have hδ2_pos : 0 < p.2 ^ 2 := sq_pos_of_pos hδp
    have hsmall' : C_s ^ 2 * p.2 ^ 2 < 2 * cf.a := by
      have := (lt_div_iff₀ (by positivity : 0 < C_s ^ 2)).mp hδ_sm; linarith
    nlinarith
  exact upperPositive hdiscr

/-- Uniform normal-form estimates used in Steps 1–3 of `lem:extrema` (`paper/counts.tex`). -/
private structure NFCountBounds {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) where
  ρ : ℝ
  C_ψ : ℝ
  L_C1 : ℝ
  C_rem : ℝ
  hρ : 0 < ρ
  hC_ψ : 0 < C_ψ
  hL_C1 : 0 < L_C1
  hC_rem : 0 < C_rem
  hnfForm : ∀ (u : CState) (p : CPar), ‖u‖ ≤ ρ → ‖p‖ ≤ ρ →
    lyap.nf.Q (u, p) =
      (u.1 * lyap.nf.A ((‖u.1‖ ^ 2, u.2), p),
       u.2 + p.2 ^ 2 * lyap.nf.B1 ((‖u.1‖ ^ 2, u.2), p)) + p.2 ^ 6 • lyap.nf.rem (u, p)
  hB1_fac : ∀ (I Z : ℝ) (p : CPar), |I| ≤ ρ → |Z| ≤ ρ → ‖p‖ ≤ ρ →
    |lyap.nf.B1 ((I, Z), p) - cf.β * (Z - lyap.ψ (I, p))| ≤ (|cf.β| / 8) * |Z - lyap.ψ (I, p)|
  hψ_zero : ∀ (p : CPar), ‖p‖ ≤ ρ → lyap.ψ (0, p) = 0
  hψ_lip : ∀ (I₁ I₂ : ℝ) (p : CPar), |I₁| ≤ ρ → |I₂| ≤ ρ → ‖p‖ ≤ ρ →
    |lyap.ψ (I₁, p) - lyap.ψ (I₂, p)| ≤ C_ψ * |I₁ - I₂|
  hC1_lipZ : ∀ (I Z : ℝ) (p : CPar), |I| ≤ ρ → |Z| ≤ ρ → ‖p‖ ≤ ρ →
    |lyap.nf.C1 ((I, Z), p) - lyap.Cstar (I, p)| ≤ L_C1 * |Z - lyap.ψ (I, p)|
  hC1_bd : ∀ (I Z : ℝ) (p : CPar), |I| ≤ ρ → |Z| ≤ ρ → ‖p‖ ≤ ρ →
    |lyap.nf.C1 ((I, Z), p)| ≤ L_C1 * (|p.1| + |I| + |Z|)
  hCs_lip : ∀ (I₁ I₂ : ℝ) (p : CPar), |I₁| ≤ ρ → |I₂| ≤ ρ → ‖p‖ ≤ ρ →
    |lyap.Cstar (I₁, p) - lyap.Cstar (I₂, p)| ≤ 3 * |cf.cubic| * |I₁ - I₂|
  hCs_mono : ∀ (I₁ I₂ : ℝ) (p : CPar), 0 ≤ I₁ → I₁ ≤ I₂ → I₂ ≤ ρ → ‖p‖ ≤ ρ →
    |cf.cubic| * (I₂ - I₁) ≤ (if 0 < cf.cubic then 1 else -1) * (lyap.Cstar (I₂, p) - lyap.Cstar (I₁, p))
  hCs_nonwedge : ∀ (I : ℝ) (p : CPar), 0 ≤ I → I ≤ ρ → ‖p‖ ≤ ρ →
    0 ≤ cf.rho * cf.cubic * p.1 → |cf.cubic| * I ≤ |lyap.Cstar (I, p)|
  hrem_bd : ∀ (u : CState) (p : CPar), ‖u‖ ≤ ρ → ‖p‖ ≤ ρ →
    ‖lyap.nf.rem (u, p)‖ ≤ C_rem * ((‖u.1‖ ^ 2) ^ 5 + |u.2| ^ 10)
  hA_im : ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ ρ → 0 < (lyap.nf.A ((0, 0), p)).im
  hQ_zero : ∀ (p : CPar), ‖p‖ ≤ ρ → lyap.nf.Q (0, p) = 0
  hQ_cd : ∀ (p : CPar), ‖p‖ ≤ ρ → ContDiffAt ℝ 1 (fun u => lyap.nf.Q (u, p)) 0
  hQ_lin : ∀ (p : CPar), ‖p‖ ≤ ρ → ∀ u : CState,
    fderiv ℝ (fun x => lyap.nf.Q (x, p)) 0 u =
      (lyap.nf.A ((0, 0), p) * u.1,
       (1 + p.2 ^ 2 * deriv (fun Z => lyap.nf.B1 ((0, Z), p)) 0) * u.2)
  htoSect_zero : ∀ (p : CPar), ‖p‖ ≤ ρ → lyap.nf.toSect (0, p) = branch (scaledPar crit p.1 p.2)
  htoSect_cd : ∀ (u : CState) (p : CPar), ‖u‖ ≤ ρ → ‖p‖ ≤ ρ →
    ContDiffAt ℝ 1 (fun x => lyap.nf.toSect (x, p)) u
  hinv_cd : ∀ (u : CState) (p : CPar), 0 < p.2 → ‖u‖ ≤ ρ → ‖p‖ ≤ ρ →
    ContDiffAt ℝ 1 (invToSectOf lyap.nf p) (lyap.nf.toSect (u, p))
  hinv_left : ∀ (u : CState) (p : CPar), 0 < p.2 → ‖u‖ ≤ ρ → ‖p‖ ≤ ρ →
    invToSectOf lyap.nf p (lyap.nf.toSect (u, p)) = u
  hinv_right : ∀ (u : CState) (p : CPar), 0 < p.2 → ‖u‖ ≤ ρ → ‖p‖ ≤ ρ →
    ∀ᶠ x in 𝓝 (lyap.nf.toSect (u, p)), lyap.nf.toSect (invToSectOf lyap.nf p x, p) = x
  hconj : ∀ (u : CState) (p : CPar), 0 < p.2 → ‖u‖ ≤ ρ → ‖p‖ ≤ ρ →
    lyap.nf.toSect (lyap.nf.Q (u, p), p) = step ret.K (scaledPar crit p.1 p.2) (lyap.nf.toSect (u, p))
  hrem_C1_bd : ∀ (u : CState) (p : CPar), ‖u‖ ≤ ρ → ‖p‖ ≤ ρ → ‖lyap.nf.rem (u, p)‖ ≤ C_rem * ‖u‖ ^ 10
  hCs_zero_bd : ∀ (p : CPar), ‖p‖ ≤ ρ → |lyap.Cstar (0, p)| ≤ L_C1 * |p.1|
  hCs_wedge_eq : ∀ (p : CPar), ‖p‖ ≤ ρ → ∀ s_star : ℝ, 0 ≤ s_star → s_star ≤ ρ →
    lyap.Cstar (s_star, p) = 0 →
    ∀ s : ℝ, 0 ≤ s → s ≤ ρ → |cf.cubic| * |s - s_star| ≤ |lyap.Cstar (s, p)|

private lemma deriv_B1_Z0 {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) :
    fderiv ℝ lyap.nf.B1 ((0, 0), 0) ((0, 1), 0) = cf.β := by
  have hd_ev : ∀ᶠ p : CPar in 𝓝 0, 0 < p.2 →
      deriv (fun Z => lyap.nf.B1 ((0, Z), p)) 0 = (lambda3 rate (scaledPar crit p.1 p.2) - 1) / p.2 ^ 2 := by
    filter_upwards [lyap.nf.specWeak] with p hp hδp; field_simp [hδp.ne']; linarith
  have ht_d : Tendsto (fun δ : ℝ => ((0 : ℝ), δ)) (𝓝[>] 0) (𝓝 (0 : CPar)) :=
    ((continuous_const.prodMk continuous_id : Continuous fun δ : ℝ => ((0 : ℝ), δ)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have ht_b1 : Tendsto (fun δ : ℝ => (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), δ))) (𝓝[>] 0) (𝓝 ((0, 0), (0 : CPar))) :=
    ((continuous_const.prodMk (continuous_const.prodMk continuous_id) :
      Continuous fun δ : ℝ => (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), δ))).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlimL : Tendsto (fun δ : ℝ => deriv (fun Z => lyap.nf.B1 ((0, Z), (0, δ))) 0)
      (𝓝[>] 0) (𝓝 (fderiv ℝ lyap.nf.B1 ((0, 0), 0) ((0, 1), 0))) := by
    have hB1_0 : ContDiffAt ℝ 6 lyap.nf.B1 ((0, 0), 0) := lyap.nf.contDiffB1.self_of_nhds
    have hf_cont : ContinuousAt (fderiv ℝ lyap.nf.B1) ((0, 0), 0) :=
      (hB1_0.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).continuousAt
    have hc1 : ContinuousAt (fun p : CPar => fderiv ℝ lyap.nf.B1 ((0, 0), p)) 0 :=
      hf_cont.comp_of_eq ((continuous_const.prodMk continuous_id :
        Continuous fun p : CPar => (((0 : ℝ), (0 : ℝ)), p)).continuousAt) rfl
    have hc : ContinuousAt (fun p : CPar => fderiv ℝ lyap.nf.B1 ((0, 0), p) ((0, 1), 0)) 0 :=
      hc1.clm_apply continuousAt_const
    refine (hc.tendsto.comp ht_d).congr' ?_
    filter_upwards [ht_b1.eventually lyap.nf.contDiffB1] with δ hδ
    have hcurve : HasDerivAt (fun Z : ℝ => (((0 : ℝ), Z), ((0 : ℝ), δ)))
        (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ))) 0 :=
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))).prodMk
        (hasDerivAt_const (0 : ℝ) ((0 : ℝ), δ))
    have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hδ.differentiableAt (by norm_num)).hasFDerivAt hcurve
    exact hd.deriv.symm
  have hlimR : Tendsto (fun δ : ℝ => (lambda3 rate (scaledPar crit 0 δ) - 1) / δ ^ 2)
      (𝓝[>] 0) (𝓝 cf.β) := by
    have hrate : Tendsto (fun δ : ℝ => rate (curve crit (δ ^ 2))) (𝓝[>] 0) (𝓝 cf.β) := by
      have hsq : Tendsto (fun δ : ℝ => δ ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have h := (continuous_pow 2 : Continuous fun δ : ℝ => δ ^ 2).tendsto 0
        rwa [show (0 : ℝ) ^ 2 = 0 by norm_num] at h
      have ht : Tendsto (fun δ : ℝ => curve crit (δ ^ 2)) (𝓝[>] 0) (𝓝 0) :=
        (hc.near.comp hsq).mono_left nhdsWithin_le_nhds
      have h := red.weak.smooth.atBase.continuousAt.tendsto.comp ht
      rwa [red.initial] at h
    refine hrate.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp [lambda3, weakValue, scaledPar, curve, mul_div_cancel_left₀ _ (sq_pos_of_pos hδ).ne']
  exact tendsto_nhds_unique hlimL (hlimR.congr' (by
    filter_upwards [ht_d.eventually hd_ev, self_mem_nhdsWithin] with δ hδ hδp
    exact (hδ hδp).symm))

private lemma nf_invToSect_props {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (nf : NormalFormData hyp ret red hc) (u : CState) (p : CPar) (hδp : 0 < p.2)
    (hg : ContDiffAt ℝ ∞ nf.toSect (u, p) ∧
      nf.toNF (nf.fromNF (u, p), p) = u ∧
      wChart cf.a (fromW cf.a (nf.fromNF (u, p)).1) = (nf.fromNF (u, p)).1 ∧
      (∀ᶠ y : CState in 𝓝 (nf.fromNF (u, p)),
        ContDiffAt ℝ ∞ nf.toNF (y, p) ∧
        nf.fromNF (nf.toNF (y, p), p) = y) ∧
      (∀ᶠ s : ℝ × ℝ in 𝓝 (fromW cf.a (nf.fromNF (u, p)).1),
        ContDiffAt ℝ ∞ (wChart cf.a) s ∧
        fromW cf.a (wChart cf.a s) = s)) :
    ContDiffAt ℝ 1 (invToSectOf nf p) (nf.toSect (u, p)) ∧
    invToSectOf nf p (nf.toSect (u, p)) = u ∧
    (∀ᶠ x in 𝓝 (nf.toSect (u, p)), nf.toSect (invToSectOf nf p x, p) = x) := by
  have hδne : p.2 ≠ 0 := hδp.ne'
  let sc : Sect → (ℝ × ℝ) × ℝ := fun x =>
    (((x - branch (scaledPar crit p.1 p.2)).1 / p.2,
      (x - branch (scaledPar crit p.1 p.2)).2.1 / p.2 ^ 2),
     (x - branch (scaledPar crit p.1 p.2)).2.2 / p.2 ^ 2)
  have hsc_cd : ContDiff ℝ ∞ sc := by fun_prop
  have hd : nf.toSect (u, p) - branch (scaledPar crit p.1 p.2) =
      (p.2 * (fromW cf.a (nf.fromNF (u, p)).1).1,
       p.2 ^ 2 * (fromW cf.a (nf.fromNF (u, p)).1).2,
       p.2 ^ 2 * (nf.fromNF (u, p)).2) := by rw [nf.toSectDef (u, p)]; abel
  have hsc_at : sc (nf.toSect (u, p)) =
      (fromW cf.a (nf.fromNF (u, p)).1, (nf.fromNF (u, p)).2) := by
    dsimp only [sc]; rw [hd]
    simp only [mul_div_cancel_left₀ _ hδne, mul_div_cancel_left₀ _ (pow_ne_zero 2 hδne)]
  refine ⟨?_, ?_, ?_⟩
  · have hw_cd : ContDiffAt ℝ ∞ (fun x : Sect => (wChart cf.a (sc x).1, (sc x).2))
        (nf.toSect (u, p)) := by
      have hw0 : ContDiffAt ℝ ∞ (wChart cf.a) (sc (nf.toSect (u, p))).1 := by
        rw [congrArg Prod.fst hsc_at]; exact hg.2.2.2.2.self_of_nhds.1
      exact (ContDiffAt.comp (g := wChart cf.a) (f := fun x : Sect => (sc x).1) _
        hw0 hsc_cd.fst.contDiffAt).prodMk hsc_cd.snd.contDiffAt
    have hval : (wChart cf.a (sc (nf.toSect (u, p))).1, (sc (nf.toSect (u, p))).2) =
        nf.fromNF (u, p) := by rw [hsc_at, hg.2.2.1]
    have hto_cd : ContDiffAt ℝ ∞ (fun y : CState => nf.toNF (y, p))
        (wChart cf.a (sc (nf.toSect (u, p))).1, (sc (nf.toSect (u, p))).2) := by
      rw [hval]
      exact hg.2.2.2.1.self_of_nhds.1.comp (nf.fromNF (u, p)) (contDiffAt_id.prodMk contDiffAt_const)
    exact (ContDiffAt.comp (g := fun y : CState => nf.toNF (y, p))
      (f := fun x : Sect => (wChart cf.a (sc x).1, (sc x).2)) _ hto_cd hw_cd).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)
  · unfold invToSectOf; rw [hd]
    simp only [mul_div_cancel_left₀ _ hδne, mul_div_cancel_left₀ _ (pow_ne_zero 2 hδne)]
    rw [hg.2.2.1, hg.2.1]
  · have ht_s : Tendsto (fun x : Sect => (sc x).1)
        (𝓝 (nf.toSect (u, p))) (𝓝 (fromW cf.a (nf.fromNF (u, p)).1)) := by
      have h := (continuous_fst.comp hsc_cd.continuous).tendsto (nf.toSect (u, p))
      have h1 : (sc (nf.toSect (u, p))).1 = fromW cf.a (nf.fromNF (u, p)).1 := congrArg Prod.fst hsc_at
      change Tendsto (Prod.fst ∘ sc) _ _; rwa [← h1]
    have ht_y : Tendsto (fun x : Sect => (wChart cf.a (sc x).1, (sc x).2))
        (𝓝 (nf.toSect (u, p))) (𝓝 (nf.fromNF (u, p))) := by
      have h1 := (hg.2.2.2.2.self_of_nhds.1.continuousAt.tendsto).comp ht_s
      rw [hg.2.2.1] at h1
      have h2 : Tendsto (fun x : Sect => (sc x).2)
          (𝓝 (nf.toSect (u, p))) (𝓝 (nf.fromNF (u, p)).2) := by
        have h := (continuous_snd.comp hsc_cd.continuous).tendsto (nf.toSect (u, p))
        have hs2 : (sc (nf.toSect (u, p))).2 = (nf.fromNF (u, p)).2 := congrArg Prod.snd hsc_at
        change Tendsto (Prod.snd ∘ sc) _ _; rwa [← hs2]
      exact h1.prodMk_nhds h2
    filter_upwards [ht_s.eventually hg.2.2.2.2, ht_y.eventually hg.2.2.2.1] with x hs hy
    rw [nf.toSectDef (invToSectOf nf p x, p)]
    have hfn : nf.fromNF (invToSectOf nf p x, p) = (wChart cf.a (sc x).1, (sc x).2) := hy.2
    rw [hfn, hs.2]
    apply Prod.ext
    · simp [sc, mul_div_cancel₀ _ hδne]
    · apply Prod.ext <;> simp [sc, mul_div_cancel₀ _ (pow_ne_zero 2 hδne)]

private lemma build_nfCountBounds {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (lyap : LyapunovData hyp ret red hc) (ha : 0 < cf.a) (hL : cf.cubic ≠ 0) :
    Nonempty (NFCountBounds lyap) := by
  have hβ_ne : cf.β ≠ 0 := fun h => hyp.simple.1 (by simp [h])
  have hβ_pos : 0 < |cf.β| := abs_pos.mpr hβ_ne
  have hL_pos : 0 < |cf.cubic| := abs_pos.mpr hL
  have hdB1_Z0 : fderiv ℝ lyap.nf.B1 ((0, 0), 0) ((0, 1), 0) = cf.β := deriv_B1_Z0 lyap
  -- Derivative of Cstar wrt I at 0 equals 2 * cf.cubic
  have hdCs_I0 : fderiv ℝ lyap.Cstar (0, 0) ((1 : ℝ), (0 : CPar)) = 2 * cf.cubic := by
    have hd := (lyap.contDiffCstar.self_of_nhds.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : CPar)))
    exact hd.unique lyap.CstarDeriv
  -- Derivative of ψ wrt I at 0 is bounded
  let C_ψ := |fderiv ℝ lyap.ψ (0, 0) ((1 : ℝ), (0 : CPar))| + 1
  have hCψ_pos : 0 < C_ψ := by positivity
  -- Derivative of C1 wrt (I, Z, v) at 0 is bounded
  let L_C1 := ‖fderiv ℝ lyap.nf.C1 ((0, 0), 0)‖ + 2 * (|cf.rho| + 1) + 2
  have hLC1_pos : 0 < L_C1 := by positivity
  obtain ⟨C0, hC0, hrem0⟩ := lyap.nf.remBound0
  -- Choose small ρ such that all derivative bounds and inverse/conjugacy hold on closedBall 0 ρ
  have hC1_sm := lyap.nf.contDiffC1
  have hB1_sm := lyap.nf.contDiffB1
  have hψ_sm := lyap.contDiffPsi
  have hCs_sm := lyap.contDiffCstar
  have hB1_ev : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0),
      |fderiv ℝ lyap.nf.B1 q ((0, 1), 0) - cf.β| < |cf.β| / 8 ∧ ContDiffAt ℝ 1 lyap.nf.B1 q := by
    have hc : ContinuousAt (fun q => fderiv ℝ lyap.nf.B1 q ((0, 1), 0)) ((0, 0), 0) :=
      (hB1_sm.self_of_nhds.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).continuousAt.clm_apply continuousAt_const
    exact ((hc.eventually (by dsimp only; rw [hdB1_Z0]; exact Metric.ball_mem_nhds cf.β (show 0 < |cf.β| / 8 by positivity))).mono
      fun _ h => by simpa [Metric.mem_ball, Real.dist_eq] using h).and
      (hB1_sm.mono fun _ h => h.of_le (by norm_num))
  have hCs_ev : ∀ᶠ q : ℝ × CPar in 𝓝 (0, 0),
      |fderiv ℝ lyap.Cstar q (1, 0) - 2 * cf.cubic| < |cf.cubic| ∧ ContDiffAt ℝ 1 lyap.Cstar q := by
    have hc : ContinuousAt (fun q => fderiv ℝ lyap.Cstar q (1, 0)) (0, 0) :=
      (hCs_sm.self_of_nhds.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).continuousAt.clm_apply continuousAt_const
    exact ((hc.eventually (by dsimp only; rw [hdCs_I0]; exact Metric.ball_mem_nhds (2 * cf.cubic) hL_pos)).mono
      fun _ h => by simpa [Metric.mem_ball, Real.dist_eq] using h).and
      (hCs_sm.mono fun _ h => h.of_le (by norm_num))
  have hψ_ev : ∀ᶠ q : ℝ × CPar in 𝓝 (0, 0),
      |fderiv ℝ lyap.ψ q (1, 0)| < C_ψ ∧ ContDiffAt ℝ 1 lyap.ψ q := by
    have hc : ContinuousAt (fun q => |fderiv ℝ lyap.ψ q (1, 0)|) (0, 0) :=
      ((hψ_sm.self_of_nhds.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).continuousAt.clm_apply
        continuousAt_const).abs
    exact (hc.eventually_lt continuousAt_const (by dsimp only [C_ψ]; linarith)).and
      (hψ_sm.mono fun _ h => h.of_le (by norm_num))
  have hC1_ev : ∀ᶠ q : (ℝ × ℝ) × CPar in 𝓝 ((0, 0), 0),
      ‖fderiv ℝ lyap.nf.C1 q‖ < L_C1 ∧ ContDiffAt ℝ 1 lyap.nf.C1 q := by
    have hc : ContinuousAt (fun q => ‖fderiv ℝ lyap.nf.C1 q‖) ((0, 0), 0) :=
      (hC1_sm.self_of_nhds.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).continuousAt.norm
    exact (hc.eventually_lt continuousAt_const (by dsimp only [L_C1]; linarith [abs_nonneg cf.rho])).and
      (hC1_sm.mono fun _ h => h.of_le (by norm_num))
  have hH_ev : ∀ᶠ p : CPar in 𝓝 0,
      lyap.Cstar (0, p) = p.1 * lyap.H (p.1, p.2 ^ 2) ∧
      |lyap.H (p.1, p.2 ^ 2) - cf.rho| < |cf.rho| / 2 := by
    have hρ_pos : 0 < |cf.rho| := abs_pos.mpr hyp.simple.2
    have hHt : Tendsto (fun p : CPar => (p.1, p.2 ^ 2)) (𝓝 0) (𝓝 (0, 0)) := by
      simpa using (continuous_fst.prodMk (continuous_snd.pow 2) : Continuous fun p : CPar => (p.1, p.2 ^ 2)).tendsto 0
    have hHb := hHt.eventually (lyap.smoothH.atBase.continuousAt.eventually
      (by rw [lyap.HZero]; exact Metric.ball_mem_nhds cf.rho (half_pos hρ_pos)))
    exact lyap.CstarParam.and (hHb.mono fun _ h => by simpa [Metric.mem_ball, Real.dist_eq] using h)
  have hA_im_ev : ∀ᶠ p : CPar in 𝓝 0, 0 < p.2 → 0 < (lyap.nf.A ((0, 0), p)).im := by
    filter_upwards [upper_im_pos_scaled red hc ha, lyap.nf.specUpper] with p hu hs hδp
    rw [hs hδp]; exact hu hδp
  have hrem_ev : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), ‖lyap.nf.rem q‖ ≤ C0 * ‖q.1‖ ^ 10 := hrem0
  have hQ_ev : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      lyap.nf.Q q = (q.1.1 * lyap.nf.A ((‖q.1.1‖ ^ 2, q.1.2), q.2),
        q.1.2 + q.2.2 ^ 2 * lyap.nf.B1 ((‖q.1.1‖ ^ 2, q.1.2), q.2)) + q.2.2 ^ 6 • lyap.nf.rem q :=
    lyap.nf.nfForm
  have hC1_00 : lyap.nf.C1 ((0, 0), 0) = 0 := by
    have := lyap.CstarParam.self_of_nhds; simp [lyap.CstarDef, lyap.psiZero.self_of_nhds] at this
    exact this
  -- Extract ball radii for all neighborhoods
  obtain ⟨ρ_B, hρ_B, hball_B⟩ := Metric.eventually_nhds_iff.mp hB1_ev
  obtain ⟨ρ_C, hρ_C, hball_C⟩ := Metric.eventually_nhds_iff.mp hC1_ev
  obtain ⟨ρ_Cs, hρ_Cs, hball_Cs⟩ := Metric.eventually_nhds_iff.mp hCs_ev
  obtain ⟨ρ_ψ, hρ_ψ, hball_ψ⟩ := Metric.eventually_nhds_iff.mp hψ_ev
  obtain ⟨ρ_ps, hρ_ps, hball_ps⟩ := Metric.eventually_nhds_iff.mp lyap.psiSolves
  obtain ⟨ρ_p, hρ_p, hball_p⟩ := Metric.eventually_nhds_iff.mp
    (hH_ev.and (hA_im_ev.and (lyap.psiZero.and (lyap.nf.fixesZero.and lyap.nf.linearQ))))
  have hf0 : lyap.nf.fromNF (0, 0) = 0 := (lyap.nf.fixesZero.self_of_nhds).2.1
  have hfn_t : Tendsto lyap.nf.fromNF (𝓝 (0, 0)) (𝓝 0) := by
    simpa [hf0] using lyap.nf.smoothFrom.atBase.continuousAt.tendsto
  have hfw_t : Tendsto (fun q : CState × CPar => (lyap.nf.fromNF q).1) (𝓝 (0, 0)) (𝓝 0) :=
    (continuous_fst.tendsto (0 : CState)).comp hfn_t
  have hfp_t : Tendsto (fun q : CState × CPar => (lyap.nf.fromNF q, q.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) :=
    hfn_t.prodMk_nhds (continuous_snd.tendsto _)
  have hgood_u : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
      ContDiffAt ℝ ∞ lyap.nf.toSect q ∧
      lyap.nf.toNF (lyap.nf.fromNF q, q.2) = q.1 ∧
      wChart cf.a (fromW cf.a (lyap.nf.fromNF q).1) = (lyap.nf.fromNF q).1 ∧
      (∀ᶠ y : CState in 𝓝 (lyap.nf.fromNF q),
        ContDiffAt ℝ ∞ lyap.nf.toNF (y, q.2) ∧
        lyap.nf.fromNF (lyap.nf.toNF (y, q.2), q.2) = y) ∧
      (∀ᶠ s : ℝ × ℝ in 𝓝 (fromW cf.a (lyap.nf.fromNF q).1),
        ContDiffAt ℝ ∞ (wChart cf.a) s ∧
        fromW cf.a (wChart cf.a s) = s) := by
    have ht1 : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        ∀ᶠ y : CState in 𝓝 (lyap.nf.fromNF q),
          ContDiffAt ℝ ∞ lyap.nf.toNF (y, q.2) ∧ lyap.nf.fromNF (lyap.nf.toNF (y, q.2), q.2) = y := by
      have hnb : ∀ᶠ r : CState × CPar in 𝓝 (0, 0),
          ContDiffAt ℝ ∞ lyap.nf.toNF r ∧ lyap.nf.fromNF (lyap.nf.toNF r, r.2) = r.1 :=
        lyap.nf.smoothTo.and (lyap.nf.conjugacy.mono fun _ h => h.2.1)
      filter_upwards [hfp_t.eventually hnb.eventually_nhds] with q hq
      exact ((continuous_id.prodMk continuous_const).tendsto (lyap.nf.fromNF q)).eventually hq
    have ht2 : ∀ᶠ q : CState × CPar in 𝓝 (0, 0),
        ∀ᶠ s : ℝ × ℝ in 𝓝 (fromW cf.a (lyap.nf.fromNF q).1),
          ContDiffAt ℝ ∞ (wChart cf.a) s ∧ fromW cf.a (wChart cf.a s) = s := by
      have hnb : ∀ᶠ s : ℝ × ℝ in 𝓝 (0, 0),
          ContDiffAt ℝ ∞ (wChart cf.a) s ∧ fromW cf.a (wChart cf.a s) = s :=
        (wChart_smooth ha).and (fromW_wChart ha)
      have hft : Tendsto (fun q : CState × CPar => fromW cf.a (lyap.nf.fromNF q).1)
          (𝓝 (0, 0)) (𝓝 (0 : ℝ × ℝ)) := by
        have h := (fromW_smooth ha).atBase.continuousAt.tendsto.comp hfw_t
        rw [fromW_zero ha] at h; exact h
      exact hft.eventually hnb.eventually_nhds
    filter_upwards [lyap.nf.smoothToSect, lyap.nf.conjugacy, hfw_t.eventually (wChart_fromW ha), ht1, ht2]
      with q hts hc hwf h1 h2
    exact ⟨hts, hc.1, hwf, h1, h2⟩
  obtain ⟨ρ_u, hρ_u, hball_u⟩ := Metric.eventually_nhds_iff.mp
    (hrem_ev.and (hQ_ev.and (lyap.nf.smoothQ.and (lyap.nf.toSectConj.and hgood_u))))
  let ρ_core : ℝ := min (min ρ_B ρ_C) (min ρ_Cs (min ρ_ψ (min ρ_ps (min ρ_p ρ_u)))) / 2
  have hρ_core_pos : 0 < ρ_core := by positivity
  obtain ⟨ρ, hρ_pos, hρ_B', hρ_C', hρ_Cs', hρ_ψ', hρ_ps', hρ_p', hρ_u', hρ_ψB, hρ_ψC⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ_B ∧ ρ < ρ_C ∧ ρ < ρ_Cs ∧ ρ < ρ_ψ ∧ ρ < ρ_ps ∧
        ρ < ρ_p ∧ ρ < ρ_u ∧ C_ψ * ρ < ρ_B ∧ C_ψ * ρ < ρ_C := by
    let r := min ρ_core (min ρ_B ρ_C / (2 * (C_ψ + 1)))
    have hr_pos : 0 < r := lt_min hρ_core_pos (by positivity)
    have hr_core : r ≤ ρ_core := min_le_left _ _
    have hr_half : ρ_core < min (min ρ_B ρ_C) (min ρ_Cs (min ρ_ψ (min ρ_ps (min ρ_p ρ_u)))) :=
      half_lt_self (by positivity)
    refine ⟨r, hr_pos,
      lt_of_le_of_lt hr_core (lt_of_lt_of_le hr_half ((min_le_left _ _).trans (min_le_left _ _))),
      lt_of_le_of_lt hr_core (lt_of_lt_of_le hr_half ((min_le_left _ _).trans (min_le_right _ _))),
      lt_of_le_of_lt hr_core (lt_of_lt_of_le hr_half ((min_le_right _ _).trans (min_le_left _ _))),
      lt_of_le_of_lt hr_core (lt_of_lt_of_le hr_half
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      lt_of_le_of_lt hr_core (lt_of_lt_of_le hr_half
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
      lt_of_le_of_lt hr_core (lt_of_lt_of_le hr_half
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))))),
      lt_of_le_of_lt hr_core (lt_of_lt_of_le hr_half
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))))),
      ?_, ?_⟩
    · have h1 : r ≤ ρ_B / (2 * (C_ψ + 1)) :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
      have h2 : r * (2 * (C_ψ + 1)) ≤ ρ_B := (le_div_iff₀ (by positivity : 0 < 2 * (C_ψ + 1))).mp h1
      have h3 : C_ψ * r < r * (2 * (C_ψ + 1)) := by
        have := mul_lt_mul_of_pos_right (show C_ψ < 2 * (C_ψ + 1) by linarith only [hCψ_pos]) hr_pos
        linarith only [this]
      linarith only [h2, h3]
    · have h1 : r ≤ ρ_C / (2 * (C_ψ + 1)) :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
      have h2 : r * (2 * (C_ψ + 1)) ≤ ρ_C := (le_div_iff₀ (by positivity : 0 < 2 * (C_ψ + 1))).mp h1
      have h3 : C_ψ * r < r * (2 * (C_ψ + 1)) := by
        have := mul_lt_mul_of_pos_right (show C_ψ < 2 * (C_ψ + 1) by linarith only [hCψ_pos]) hr_pos
        linarith only [this]
      linarith only [h2, h3]
  have hmem_u : ∀ (u : CState) (p : CPar), ‖u‖ ≤ ρ → ‖p‖ ≤ ρ → dist (u, p) (0, 0) < ρ_u :=
    fun u p hu hp => by
      change dist (u, p) (0 : CState × CPar) < ρ_u
      rw [dist_zero_right, Prod.norm_def]; exact lt_of_le_of_lt (max_le hu hp) hρ_u'
  have hmem_p : ∀ (p : CPar), ‖p‖ ≤ ρ → dist p 0 < ρ_p := fun p hp => by
    rw [dist_zero_right]; exact lt_of_le_of_lt hp hρ_p'
  have hψ_lip' : ∀ (I₁ I₂ : ℝ) (p : CPar), |I₁| ≤ ρ → |I₂| ≤ ρ → ‖p‖ ≤ ρ →
      |lyap.ψ (I₁, p) - lyap.ψ (I₂, p)| ≤ C_ψ * |I₁ - I₂| := by
    intro I₁ I₂ p hI₁ hI₂ hp
    have hmem : ∀ t ∈ Metric.closedBall (0 : ℝ) ρ, dist (t, p) (0, 0) < ρ_ψ := fun t ht => by
      change dist (t, p) (0 : ℝ × CPar) < ρ_ψ
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
      exact lt_of_le_of_lt (max_le (by simpa [Metric.mem_closedBall, dist_zero_right] using ht) hp) hρ_ψ'
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun t : ℝ => lyap.ψ (t, p)) (s := Metric.closedBall (0 : ℝ) ρ) (C := C_ψ)
      (fun t ht => ((hball_ψ (hmem t ht)).2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t p)) |>.differentiableAt)
      (fun t ht => by
        have hd := ((hball_ψ (hmem t ht)).2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
        have hdeq : deriv (fun x : ℝ => lyap.ψ (x, p)) t = fderiv ℝ lyap.ψ (t, p) (1, 0) := hd.deriv
        rw [hdeq, Real.norm_eq_abs]; exact (hball_ψ (hmem t ht)).1.le)
      (convex_closedBall 0 ρ)
      (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hI₂)
      (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hI₁)
    simpa [Real.norm_eq_abs] using hmv
  have hψ_bd' : ∀ (I : ℝ) (p : CPar), |I| ≤ ρ → ‖p‖ ≤ ρ → |lyap.ψ (I, p)| ≤ C_ψ * ρ := by
    intro I p hI hp
    have hz := (hball_p (hmem_p p hp)).2.2.1
    have h := hψ_lip' I 0 p hI (by simpa using hρ_pos.le) hp
    rw [hz, sub_zero, sub_zero] at h
    exact le_trans h (mul_le_mul_of_nonneg_left hI hCψ_pos.le)
  have hCs_mono' : ∀ (I₁ I₂ : ℝ) (p : CPar), 0 ≤ I₁ → I₁ ≤ I₂ → I₂ ≤ ρ → ‖p‖ ≤ ρ →
      |cf.cubic| * (I₂ - I₁) ≤ (if 0 < cf.cubic then 1 else -1) * (lyap.Cstar (I₂, p) - lyap.Cstar (I₁, p)) := by
    intro I₁ I₂ p h0 h12 h2 hp
    let sL : ℝ := if 0 < cf.cubic then 1 else -1
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · have hmem : ∀ t ∈ Icc I₁ I₂, dist (t, p) (0, 0) < ρ_Cs := fun t ht => by
        change dist (t, p) (0 : ℝ × CPar) < ρ_Cs
        rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg (h0.trans ht.1)]
        exact lt_of_le_of_lt (max_le (ht.2.trans h2) hp) hρ_Cs'
      have hd : ∀ t ∈ Icc I₁ I₂,
          HasDerivAt (fun x => sL * lyap.Cstar (x, p)) (sL * fderiv ℝ lyap.Cstar (t, p) (1, 0)) t :=
        fun t ht => (((hball_Cs (hmem t ht)).2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))).const_mul sL
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => sL * lyap.Cstar (x, p))
        (fun t => sL * fderiv ℝ lyap.Cstar (t, p) (1, 0)) hlt
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => hd t (Ioo_subset_Icc_self ht))
      have hderiv_lo : |cf.cubic| ≤ sL * fderiv ℝ lyap.Cstar (c, p) (1, 0) := by
        have hbd := abs_lt.mp (hball_Cs (hmem c (Ioo_subset_Icc_self hc))).1
        dsimp only [sL]; split_ifs with hpos
        · rw [abs_of_pos hpos] at hbd ⊢; linarith
        · have hneg : cf.cubic < 0 := lt_of_le_of_ne (not_lt.mp hpos) hL
          rw [abs_of_neg hneg] at hbd ⊢; linarith
      have hmul := (eq_div_iff (sub_pos.mpr hlt).ne').mp hslope
      calc |cf.cubic| * (I₂ - I₁)
          ≤ (sL * fderiv ℝ lyap.Cstar (c, p) (1, 0)) * (I₂ - I₁) :=
            mul_le_mul_of_nonneg_right hderiv_lo (sub_pos.mpr hlt).le
        _ = sL * (lyap.Cstar (I₂, p) - lyap.Cstar (I₁, p)) := by linarith
  refine ⟨{
    ρ := ρ, C_ψ := C_ψ, L_C1 := L_C1, C_rem := C0 + 1,
    hρ := hρ_pos, hC_ψ := hCψ_pos, hL_C1 := hLC1_pos, hC_rem := by positivity,
    hnfForm := fun u p hu hp => (hball_u (hmem_u u p hu hp)).2.1,
    hB1_fac := fun I Z p hI hZ hp => by
      have hψ_b := hψ_bd' I p hI hp
      have hψ_eq0 : lyap.nf.B1 ((I, lyap.ψ (I, p)), p) = 0 :=
        hball_ps (by
          change dist (I, p) (0 : ℝ × CPar) < ρ_ps
          rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs]; exact lt_of_le_of_lt (max_le hI hp) hρ_ps')
      let R_B : ℝ := max (C_ψ * ρ) ρ
      have hRB_lt : R_B < ρ_B := max_lt hρ_ψB hρ_B'
      have hmem : ∀ t ∈ Metric.closedBall (0 : ℝ) R_B, dist ((I, t), p) ((0, 0), 0) < ρ_B := fun t ht => by
        change dist ((I, t), p) (0 : (ℝ × ℝ) × CPar) < ρ_B
        rw [dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        have ht_le : |t| ≤ R_B := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht
        exact max_lt (max_lt (lt_of_le_of_lt hI hρ_B') (lt_of_le_of_lt ht_le hRB_lt)) (lt_of_le_of_lt hp hρ_B')
      let g : ℝ → ℝ := fun t => lyap.nf.B1 ((I, t), p) - cf.β * (t - lyap.ψ (I, p))
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Metric.closedBall (0 : ℝ) R_B)
        (C := |cf.β| / 8)
        (fun t ht => ((((hball_B (hmem t ht)).2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
          (((hasDerivAt_const t I).prodMk (hasDerivAt_id t)).prodMk (hasDerivAt_const t p))).sub
          (((hasDerivAt_id t).sub_const _).const_mul cf.β)).differentiableAt)
        (fun t ht => by
          have hd : HasDerivAt g (fderiv ℝ lyap.nf.B1 ((I, t), p) ((0, 1), 0) - cf.β * 1) t :=
            ((((hball_B (hmem t ht)).2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
              (((hasDerivAt_const t I).prodMk (hasDerivAt_id t)).prodMk (hasDerivAt_const t p))).sub
              (((hasDerivAt_id t).sub_const _).const_mul cf.β))
          rw [hd.deriv, mul_one, Real.norm_eq_abs]
          exact (hball_B (hmem t ht)).1.le)
        (convex_closedBall 0 R_B)
        (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hψ_b.trans (le_max_left _ _))
        (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hZ.trans (le_max_right _ _))
      simpa [g, hψ_eq0, Real.norm_eq_abs] using hmv,
    hψ_zero := fun p hp => (hball_p (hmem_p p hp)).2.2.1,
    hψ_lip := hψ_lip',
    hC1_lipZ := fun I Z p hI hZ hp => by
      have hψ_b := hψ_bd' I p hI hp
      let R_C : ℝ := max (C_ψ * ρ) ρ
      have hRC_lt : R_C < ρ_C := max_lt hρ_ψC hρ_C'
      have hmem : ∀ t ∈ Metric.closedBall (0 : ℝ) R_C, dist ((I, t), p) ((0, 0), 0) < ρ_C := fun t ht => by
        change dist ((I, t), p) (0 : (ℝ × ℝ) × CPar) < ρ_C
        rw [dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        have ht_le : |t| ≤ R_C := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ht
        exact max_lt (max_lt (lt_of_le_of_lt hI hρ_C') (lt_of_le_of_lt ht_le hRC_lt)) (lt_of_le_of_lt hp hρ_C')
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => lyap.nf.C1 ((I, t), p))
        (s := Metric.closedBall (0 : ℝ) R_C) (C := L_C1)
        (fun t ht => (((hball_C (hmem t ht)).2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
          (((hasDerivAt_const t I).prodMk (hasDerivAt_id t)).prodMk (hasDerivAt_const t p))).differentiableAt)
        (fun t ht => by
          have hd : HasDerivAt (fun x : ℝ => lyap.nf.C1 ((I, x), p))
              (fderiv ℝ lyap.nf.C1 ((I, t), p) ((0, 1), 0)) t :=
            ((hball_C (hmem t ht)).2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
              (((hasDerivAt_const t I).prodMk (hasDerivAt_id t)).prodMk (hasDerivAt_const t p))
          rw [hd.deriv]
          calc ‖fderiv ℝ lyap.nf.C1 ((I, t), p) ((0, 1), 0)‖
              ≤ ‖fderiv ℝ lyap.nf.C1 ((I, t), p)‖ * ‖(((0 : ℝ), (1 : ℝ)), (0 : CPar))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ lyap.nf.C1 ((I, t), p)‖ := by simp [Prod.norm_def]
            _ ≤ L_C1 := (hball_C (hmem t ht)).1.le)
        (convex_closedBall 0 R_C)
        (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hψ_b.trans (le_max_left _ _))
        (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hZ.trans (le_max_right _ _))
      simpa [lyap.CstarDef, Real.norm_eq_abs] using hmv,
    hC1_bd := fun I Z p hI hZ hp => by
      have hp2 : |p.2| ≤ ρ := (le_max_right |p.1| |p.2|).trans
        (by simpa [Prod.norm_def, Real.norm_eq_abs] using hp)
      have hp1 : |p.1| ≤ ρ := (le_max_left |p.1| |p.2|).trans
        (by simpa [Prod.norm_def, Real.norm_eq_abs] using hp)
      have hp0_norm : ‖((0 : ℝ), p.2)‖ ≤ ρ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero]; exact max_le hρ_pos.le hp2
      have hC1_0 : lyap.nf.C1 ((0, 0), (0, p.2)) = 0 := by
        have h1 := (hball_p (hmem_p (0, p.2) hp0_norm)).1.1
        have h2 := (hball_p (hmem_p (0, p.2) hp0_norm)).2.2.1
        simp only [lyap.CstarDef, h2, zero_mul] at h1
        exact h1
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := lyap.nf.C1)
        (s := Metric.ball (((0, 0), 0) : (ℝ × ℝ) × CPar) ρ_C) (C := L_C1)
        (fun q hq => (hball_C hq).2.differentiableAt one_ne_zero)
        (fun q hq => (hball_C hq).1.le)
        (convex_ball _ _)
        (show ((0, 0), (0, p.2)) ∈ Metric.ball (((0, 0), 0) : (ℝ × ℝ) × CPar) ρ_C by
          rw [Metric.mem_ball]; change dist (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), p.2)) (0 : (ℝ × ℝ) × CPar) < ρ_C
          have h0 : ‖(((0 : ℝ), (0 : ℝ)), ((0 : ℝ), p.2))‖ < ρ_C := by
            rw [Prod.norm_def]
            refine max_lt ?_ (lt_of_le_of_lt hp0_norm hρ_C')
            change ‖(0 : ℝ × ℝ)‖ < ρ_C; simpa using hρ_C
          rwa [dist_zero_right])
        (show ((I, Z), p) ∈ Metric.ball (((0, 0), 0) : (ℝ × ℝ) × CPar) ρ_C by
          rw [Metric.mem_ball]; change dist ((I, Z), p) (0 : (ℝ × ℝ) × CPar) < ρ_C
          rw [dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_lt (max_lt (lt_of_le_of_lt hI hρ_C') (lt_of_le_of_lt hZ hρ_C')) (lt_of_le_of_lt hp hρ_C'))
      rw [hC1_0, sub_zero, Real.norm_eq_abs] at hmv
      have hdiff : ‖((I, Z), p) - ((0, 0), (0, p.2))‖ ≤ |p.1| + |I| + |Z| := by
        rw [Prod.norm_def, Prod.norm_def]
        change max (max |I - 0| |Z - 0|) (max |p.1 - 0| |p.2 - p.2|) ≤ |p.1| + |I| + |Z|
        simp only [sub_zero, sub_self, abs_zero]
        exact max_le (max_le (by linarith [abs_nonneg p.1, abs_nonneg Z])
          (by linarith [abs_nonneg p.1, abs_nonneg I]))
          (max_le (by linarith [abs_nonneg I, abs_nonneg Z]) (by positivity))
      exact le_trans hmv (mul_le_mul_of_nonneg_left hdiff hLC1_pos.le),
    hCs_lip := fun I₁ I₂ p hI₁ hI₂ hp => by
      have hmem : ∀ t ∈ Metric.closedBall (0 : ℝ) ρ, dist (t, p) (0, 0) < ρ_Cs := fun t ht => by
        change dist (t, p) (0 : ℝ × CPar) < ρ_Cs
        rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
        exact lt_of_le_of_lt (max_le (by simpa [Metric.mem_closedBall, dist_zero_right] using ht) hp) hρ_Cs'
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t : ℝ => lyap.Cstar (t, p))
        (s := Metric.closedBall (0 : ℝ) ρ) (C := 3 * |cf.cubic|)
        (fun t ht => ((hball_Cs (hmem t ht)).2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t p)) |>.differentiableAt)
        (fun t ht => by
          have hd : HasDerivAt (fun x : ℝ => lyap.Cstar (x, p))
              (fderiv ℝ lyap.Cstar (t, p) (1, 0)) t :=
            ((hball_Cs (hmem t ht)).2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
              ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
          rw [hd.deriv, Real.norm_eq_abs]
          have h1 := abs_lt.mp (hball_Cs (hmem t ht)).1
          have h2 : |2 * cf.cubic| = 2 * |cf.cubic| := by rw [abs_mul]; norm_num
          rw [abs_le]; constructor <;> linarith [abs_le.mp (le_of_eq h2)])
        (convex_closedBall 0 ρ)
        (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hI₂)
        (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hI₁)
      simpa [Real.norm_eq_abs] using hmv,
    hCs_mono := hCs_mono',
    hCs_nonwedge := fun I p h0 hI hp hnw => by
      let sL : ℝ := if 0 < cf.cubic then 1 else -1
      have hH := (hball_p (hmem_p p hp)).1
      have hρ_ne : cf.rho ≠ 0 := hyp.simple.2
      have hρH_pos : 0 < cf.rho * lyap.H (p.1, p.2 ^ 2) := by
        have hbd := abs_lt.mp hH.2
        rcases lt_or_gt_of_ne hρ_ne with hn | hp'
        · rw [abs_of_neg hn] at hbd; nlinarith
        · rw [abs_of_pos hp'] at hbd; nlinarith
      have hCs0_nn : 0 ≤ sL * lyap.Cstar (0, p) := by
        rw [hH.1]
        have hsL_c : sL * cf.cubic = |cf.cubic| := by
          dsimp only [sL]; split_ifs with h
          · simp [abs_of_pos h]
          · simp [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hL)]
        have hrew : sL * (p.1 * lyap.H (p.1, p.2 ^ 2)) =
            ((cf.rho * cf.cubic * p.1) * (cf.rho * lyap.H (p.1, p.2 ^ 2))) / (cf.rho ^ 2 * |cf.cubic|) := by
          have hcs : sL * |cf.cubic| = cf.cubic := by
            dsimp only [sL]; split_ifs with h
            · simp [abs_of_pos h]
            · simp [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hL)]
          field_simp [hρ_ne, hL_pos.ne']
          linear_combination p.1 * lyap.H (p.1, p.2 ^ 2) * hcs
        rw [hrew]
        exact div_nonneg (mul_nonneg hnw hρH_pos.le) (by positivity)
      have hmono := hCs_mono' 0 I p le_rfl h0 hI hp
      have hsL_abs : |sL| = 1 := by dsimp only [sL]; split_ifs <;> norm_num
      have hge : |cf.cubic| * I ≤ sL * lyap.Cstar (I, p) := by linarith
      calc |cf.cubic| * I ≤ sL * lyap.Cstar (I, p) := hge
        _ ≤ |sL * lyap.Cstar (I, p)| := le_abs_self _
        _ = |lyap.Cstar (I, p)| := by rw [abs_mul, hsL_abs, one_mul],
    hrem_bd := fun u p hu hp => by
      have h0 := (hball_u (hmem_u u p hu hp)).1
      have hle : ‖u‖ ^ 10 ≤ (‖u.1‖ ^ 2) ^ 5 + |u.2| ^ 10 := by
        rw [Prod.norm_def, Real.norm_eq_abs]
        rcases le_total ‖u.1‖ |u.2| with h | h
        · rw [max_eq_right h]; linarith [show 0 ≤ (‖u.1‖ ^ 2) ^ 5 by positivity]
        · rw [max_eq_left h]
          have : ‖u.1‖ ^ 10 = (‖u.1‖ ^ 2) ^ 5 := by ring
          rw [this]; linarith [show 0 ≤ |u.2| ^ 10 by positivity]
      calc ‖lyap.nf.rem (u, p)‖ ≤ C0 * ‖u‖ ^ 10 := h0
        _ ≤ (C0 + 1) * ‖u‖ ^ 10 := by nlinarith [pow_nonneg (norm_nonneg u) 10]
        _ ≤ (C0 + 1) * ((‖u.1‖ ^ 2) ^ 5 + |u.2| ^ 10) := mul_le_mul_of_nonneg_left hle (by positivity),
    hA_im := fun p hδp hp => (hball_p (hmem_p p hp)).2.1 hδp,
    hQ_zero := fun p hp => (hball_p (hmem_p p hp)).2.2.2.1.1,
    hQ_cd := fun p hp =>
      (((hball_u (hmem_u 0 p (by simpa using hρ_pos.le) hp)).2.2.1).of_le
        (by simp : (1 : ℕ∞ω) ≤ ∞)).comp 0 (contDiffAt_id.prodMk contDiffAt_const),
    hQ_lin := fun p hp u => (hball_p (hmem_p p hp)).2.2.2.2 u,
    htoSect_zero := fun p hp => (hball_p (hmem_p p hp)).2.2.2.1.2.2.2.2,
    htoSect_cd := fun u p hu hp =>
      (((hball_u (hmem_u u p hu hp)).2.2.2.2.1).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp u
        (contDiffAt_id.prodMk contDiffAt_const),
    hinv_cd := fun u p hδp hu hp =>
      (nf_invToSect_props lyap.nf u p hδp (hball_u (hmem_u u p hu hp)).2.2.2.2).1,
    hinv_left := fun u p hδp hu hp =>
      (nf_invToSect_props lyap.nf u p hδp (hball_u (hmem_u u p hu hp)).2.2.2.2).2.1,
    hinv_right := fun u p hδp hu hp =>
      (nf_invToSect_props lyap.nf u p hδp (hball_u (hmem_u u p hu hp)).2.2.2.2).2.2,
    hconj := fun u p hδp hu hp => (hball_u (hmem_u u p hu hp)).2.2.2.1 hδp.ne',
    hrem_C1_bd := fun u p hu hp => by
      have h0 := (hball_u (hmem_u u p hu hp)).1
      nlinarith [pow_nonneg (norm_nonneg u) 10],
    hCs_zero_bd := fun p hp => by
      have hH := (hball_p (hmem_p p hp)).1
      rw [hH.1, abs_mul]
      have hHbd : |lyap.H (p.1, p.2 ^ 2)| ≤ 2 * |cf.rho| := by
        have := abs_lt.mp hH.2
        have h1 : |lyap.H (p.1, p.2 ^ 2) - cf.rho| ≤ |cf.rho| := by linarith
        linarith [abs_sub_abs_le_abs_sub (lyap.H (p.1, p.2 ^ 2)) cf.rho]
      have h2L : 2 * |cf.rho| ≤ L_C1 := by
        dsimp only [L_C1]; linarith [norm_nonneg (fderiv ℝ lyap.nf.C1 ((0, 0), 0))]
      calc |p.1| * |lyap.H (p.1, p.2 ^ 2)| ≤ |p.1| * (2 * |cf.rho|) :=
            mul_le_mul_of_nonneg_left hHbd (abs_nonneg _)
        _ ≤ |p.1| * L_C1 := mul_le_mul_of_nonneg_left h2L (abs_nonneg _)
        _ = L_C1 * |p.1| := mul_comm _ _,
    hCs_wedge_eq := fun p hp s_star hs0 hsρ hCs0 s h0 hρ' => by
      rcases le_total s s_star with hle | hge
      · have hm := hCs_mono' s s_star p h0 hle hsρ hp
        rw [hCs0, zero_sub, mul_neg] at hm
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have habs : |(if 0 < cf.cubic then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
        calc |cf.cubic| * (s_star - s) ≤ -((if 0 < cf.cubic then (1 : ℝ) else -1) * lyap.Cstar (s, p)) := hm
          _ ≤ |(if 0 < cf.cubic then (1 : ℝ) else -1) * lyap.Cstar (s, p)| := neg_le_abs _
          _ = |lyap.Cstar (s, p)| := by rw [abs_mul, habs, one_mul]
      · have hm := hCs_mono' s_star s p hs0 hge hρ' hp
        rw [hCs0, sub_zero] at hm
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        have habs : |(if 0 < cf.cubic then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
        calc |cf.cubic| * (s - s_star) ≤ (if 0 < cf.cubic then (1 : ℝ) else -1) * lyap.Cstar (s, p) := hm
          _ ≤ |(if 0 < cf.cubic then (1 : ℝ) else -1) * lyap.Cstar (s, p)| := le_abs_self _
          _ = |lyap.Cstar (s, p)| := by rw [abs_mul, habs, one_mul] }⟩

private lemma nf_Q_maps_into {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (nf : NormalFormData hyp ret red hc) {ρ_tgt : ℝ} (hρ_tgt : 0 < ρ_tgt) :
    ∃ ρ_Q > 0, ∀ (u : CState) (p : CPar), ‖u‖ ≤ ρ_Q → ‖p‖ ≤ ρ_Q → ‖nf.Q (u, p)‖ ≤ ρ_tgt := by
  have hQ0 : nf.Q (0, 0) = 0 := (nf.fixesZero.self_of_nhds).1
  have ht : ∀ᶠ q : CState × CPar in 𝓝 (0, 0), ‖nf.Q q‖ < ρ_tgt := by
    have hc' : ContinuousAt (fun q : CState × CPar => ‖nf.Q q‖) (0, 0) :=
      nf.smoothQ.atBase.continuousAt.norm
    exact hc'.eventually (by dsimp only; rw [hQ0, norm_zero]; exact gt_mem_nhds hρ_tgt)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨r / 2, half_pos hr, fun u p hu hp => (hball ?_).le⟩
  change dist (u, p) (0 : CState × CPar) < r
  rw [dist_zero_right, Prod.norm_def]
  exact lt_of_le_of_lt (max_le hu hp) (half_lt_self hr)

private lemma countBox_pullback {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    (ha : 0 < cf.a) (nf : NormalFormData hyp ret red hc) {ρ_tgt : ℝ} (hρ_tgt : 0 < ρ_tgt) :
    ∃ r₀ ρ_p : ℝ, 0 < r₀ ∧ 0 < ρ_p ∧
      ∀ (par : Params), 0 < par.2 → ‖unscalePar crit par‖ ≤ ρ_p →
        let p := unscalePar crit par
        ∀ x ∈ CountBox branch r₀ par,
          ‖invToSectOf nf p x‖ ≤ ρ_tgt ∧ nf.toSect (invToSectOf nf p x, p) = x := by
  let g : ((ℝ × ℝ) × ℝ) × CPar → CState := fun q => nf.toNF ((wChart cf.a q.1.1, q.1.2), q.2)
  have ht_y : Tendsto (fun q : ((ℝ × ℝ) × ℝ) × CPar => ((wChart cf.a q.1.1, q.1.2), q.2))
      (𝓝 0) (𝓝 (0, 0)) := by
    have h1 : Tendsto (fun q : ((ℝ × ℝ) × ℝ) × CPar => wChart cf.a q.1.1) (𝓝 0) (𝓝 0) := by
      have h := (wChart_smooth ha).atBase.continuousAt.tendsto.comp
        ((continuous_fst.fst : Continuous fun q : ((ℝ × ℝ) × ℝ) × CPar => q.1.1).tendsto 0)
      change Tendsto (fun q : ((ℝ × ℝ) × ℝ) × CPar => wChart cf.a q.1.1) (𝓝 0) (𝓝 (wChart cf.a 0)) at h
      rwa [show (0 : ℝ × ℝ) = (0, 0) from rfl, wChart_zero cf.a] at h
    exact (h1.prodMk_nhds ((continuous_fst.snd : Continuous fun q : ((ℝ × ℝ) × ℝ) × CPar => q.1.2).tendsto 0)).prodMk_nhds
      ((continuous_snd : Continuous fun q : ((ℝ × ℝ) × ℝ) × CPar => q.2).tendsto 0)
  have hgt : ∀ᶠ q : ((ℝ × ℝ) × ℝ) × CPar in 𝓝 0, ‖g q‖ < ρ_tgt := by
    have h1 : Tendsto g (𝓝 0) (𝓝 0) := by
      have h := nf.smoothTo.atBase.continuousAt.tendsto.comp ht_y
      have h0 : nf.toNF (0, 0) = 0 := (nf.fixesZero.self_of_nhds).2.2.1
      rw [h0] at h; exact h
    exact ((continuous_norm.tendsto 0).comp h1).eventually (by simpa using gt_mem_nhds hρ_tgt)
  have hfw : ∀ᶠ q : ((ℝ × ℝ) × ℝ) × CPar in 𝓝 0, fromW cf.a (wChart cf.a q.1.1) = q.1.1 :=
    ((continuous_fst.fst : Continuous fun q : ((ℝ × ℝ) × ℝ) × CPar => q.1.1).tendsto 0).eventually
      (fromW_wChart ha)
  have hconj : ∀ᶠ q : ((ℝ × ℝ) × ℝ) × CPar in 𝓝 0,
      nf.fromNF (g q, q.2) = (wChart cf.a q.1.1, q.1.2) :=
    (ht_y.eventually nf.conjugacy).mono fun _ h => h.2.1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hgt.and (hfw.and hconj))
  refine ⟨r / 2, r / 2, half_pos hr, half_pos hr, fun par hε hp x hx => ?_⟩
  let p := unscalePar crit par
  have hδp : 0 < p.2 := Real.sqrt_pos.mpr hε
  have hδne : p.2 ≠ 0 := hδp.ne'
  have hsc_eq : scaledPar crit p.1 p.2 = par := scaledPar_unscalePar hε
  let d := x - branch par
  let sz : (ℝ × ℝ) × ℝ := ((d.1 / p.2, d.2.1 / p.2 ^ 2), d.2.2 / p.2 ^ 2)
  have hsz_lt : ‖sz‖ < r / 2 := by
    have h1 : |d.1 / p.2| < r / 2 := by
      rw [abs_div, abs_of_pos hδp]
      exact (div_lt_iff₀ hδp).mpr hx.1
    have h2 : |d.2.1 / p.2 ^ 2| < r / 2 := by
      have hp2 : p.2 ^ 2 = par.2 := Real.sq_sqrt hε.le
      rw [hp2, abs_div, abs_of_pos hε]
      have hd2 : |d.2.1| < r / 2 * par.2 :=
        lt_of_le_of_lt (by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _) hx.2
      exact (div_lt_iff₀ hε).mpr hd2
    have h3 : |d.2.2 / p.2 ^ 2| < r / 2 := by
      have hp2 : p.2 ^ 2 = par.2 := Real.sq_sqrt hε.le
      rw [hp2, abs_div, abs_of_pos hε]
      have hd2 : |d.2.2| < r / 2 * par.2 :=
        lt_of_le_of_lt (by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _) hx.2
      exact (div_lt_iff₀ hε).mpr hd2
    rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (max_lt h1 h2) h3
  have hmem : dist (sz, p) (0 : ((ℝ × ℝ) × ℝ) × CPar) < r := by
    rw [dist_zero_right, Prod.norm_def]
    exact lt_of_le_of_lt (max_le hsz_lt.le hp) (half_lt_self hr)
  have ⟨hnorm, hfw_eq, hfn_eq⟩ := hball hmem
  have hinv_eq : invToSectOf nf p x = g (sz, p) := by
    unfold invToSectOf; dsimp only [g, sz, d]; rw [hsc_eq]
  refine ⟨hinv_eq ▸ hnorm.le, ?_⟩
  rw [hinv_eq, nf.toSectDef (g (sz, p), p), hsc_eq, hfn_eq, hfw_eq]
  dsimp only [sz, d]
  apply Prod.ext
  · simp [mul_div_cancel₀ _ hδne]
  · apply Prod.ext <;> simp [mul_div_cancel₀ _ (pow_ne_zero 2 hδne)]

private lemma section_local_props {sys : System} {cyc : Cycle sys} {chart : Chart}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ}
    (ret : Return cyc chart) (red : Reduction ret.K m cf branch rate) :
    ∃ r_sec > 0, ∀ (par : Params), ‖par‖ ≤ r_sec →
      step ret.K par (branch par) = branch par ∧
      ∀ (q : Sect), ‖q‖ ≤ r_sec →
        ContDiffAt ℝ 1 chart.cut (chart.embed (par.1, q)) ∧
        ContDiffAt ℝ 1 (fun st => chart.read (par.1, st)) (chart.embed (par.1, q)) ∧
        ContDiffAt ℝ 1 (fun q' => chart.embed (par.1, q')) q ∧
        (∀ᶠ q' in 𝓝 q, chart.read (par.1, chart.embed (par.1, q')) = q') ∧
        (∀ᶠ st in 𝓝 (chart.embed (par.1, q)),
          chart.cut st = 0 → chart.embed (par.1, chart.read (par.1, st)) = st) ∧
        (∀ᶠ q' in 𝓝 q, chart.cut (chart.embed (par.1, q')) = 0) ∧
        fderiv ℝ chart.cut (chart.embed (par.1, q)) (sys.speed (par, chart.embed (par.1, q))) ≠ 0 ∧
        ContDiffAt ℝ 1 (step ret.K par) q ∧
        (∀ states, Invariant sys par states →
          (chart.embed (par.1, q) ∈ states ↔ chart.embed (par.1, step ret.K par q) ∈ states)) := by
  have sc := ret.coordinates
  have ht_emb : Tendsto (fun pt : Input => chart.embed (pt.1.1, pt.2)) (𝓝 0) (𝓝 (cyc.ref 0)) :=
    sc.nearLaunch
  have ht_read : Tendsto (fun pt : Input => (pt.1.1, chart.embed (pt.1.1, pt.2)))
      (𝓝 0) (𝓝 ((0 : ℝ), cyc.ref 0)) :=
    ((continuous_fst.fst : Continuous fun pt : Input => pt.1.1).tendsto 0).prodMk_nhds ht_emb
  have ht_sys : Tendsto (fun pt : Input => (pt.1, chart.embed (pt.1.1, pt.2)))
      (𝓝 0) (𝓝 (0, cyc.ref 0)) :=
    ((continuous_fst : Continuous fun pt : Input => pt.1).tendsto 0).prodMk_nhds ht_emb
  have ht_arg : Tendsto (fun pt : Input => (pt.1.1, pt.2)) (𝓝 0) (𝓝 0) :=
    ((continuous_fst.fst : Continuous fun pt : Input => pt.1.1).prodMk continuous_snd).tendsto 0
  have hcut_0 : fderiv ℝ chart.cut (cyc.ref 0) (sys.speed (0, cyc.ref 0)) ≠ 0 := by
    have hd := (sc.cut.1.atBase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (cyc.moves 0)
    exact hd.deriv.symm.trans_ne sc.cut.2.2
  have htrans_ev : ∀ᶠ pt : Input in 𝓝 0,
      fderiv ℝ chart.cut (chart.embed (pt.1.1, pt.2))
        (sys.speed (pt.1, chart.embed (pt.1.1, pt.2))) ≠ 0 := by
    have hc_cut : ContinuousAt (fun pt : Input => fderiv ℝ chart.cut (chart.embed (pt.1.1, pt.2))) 0 :=
      (sc.cut.1.atBase.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt.comp_of_eq
        sc.smoothLaunch.atBase.continuousAt sc.through
    have hsp_cd : ContDiffAt ℝ ∞ sys.speed (0, cyc.ref 0) :=
      sys.smooth.contDiffAt (sys.opened.mem_nhds (cyc.inside 0))
    have hc_sp : ContinuousAt (fun pt : Input => sys.speed (pt.1, chart.embed (pt.1.1, pt.2))) 0 :=
      hsp_cd.continuousAt.comp_of_eq
        (continuousAt_fst.prodMk sc.smoothLaunch.atBase.continuousAt) (Prod.ext rfl sc.through)
    have hc_val : ContinuousAt (fun pt : Input =>
        fderiv ℝ chart.cut (chart.embed (pt.1.1, pt.2))
          (sys.speed (pt.1, chart.embed (pt.1.1, pt.2)))) 0 :=
      hc_cut.clm_apply hc_sp
    exact hc_val.eventually_ne (by change fderiv ℝ chart.cut (chart.launch 0) (sys.speed (0, chart.launch 0)) ≠ 0; rw [sc.launch_zero]; exact hcut_0)
  have hgood : ∀ᶠ pt : Input in 𝓝 0,
      ContDiffAt ℝ ∞ chart.cut (chart.embed (pt.1.1, pt.2)) ∧
      ContDiffAt ℝ ∞ chart.read (pt.1.1, chart.embed (pt.1.1, pt.2)) ∧
      ContDiffAt ℝ ∞ chart.embed (pt.1.1, pt.2) ∧
      (∀ᶠ q' in 𝓝 pt.2, chart.read (pt.1.1, chart.embed (pt.1.1, q')) = q') ∧
      (∀ᶠ st in 𝓝 (chart.embed (pt.1.1, pt.2)),
        chart.cut st = 0 → chart.embed (pt.1.1, chart.read (pt.1.1, st)) = st) ∧
      (∀ᶠ q' in 𝓝 pt.2, chart.cut (chart.embed (pt.1.1, q')) = 0) ∧
      fderiv ℝ chart.cut (chart.embed (pt.1.1, pt.2))
        (sys.speed (pt.1, chart.embed (pt.1.1, pt.2))) ≠ 0 ∧
      ContDiffAt ℝ ∞ ret.K pt ∧
      (∀ states, Invariant sys pt.1 states →
        (chart.launch pt ∈ states ↔ chart.exit pt.1 pt.2 ret.K ∈ states)) := by
    have hleft' : ∀ᶠ pt : Input in 𝓝 0,
        ∀ᶠ q' in 𝓝 pt.2, chart.read (pt.1.1, chart.embed (pt.1.1, q')) = q' :=
      (ht_arg.eventually sc.left.eventually_nhds).mono fun pt hpt =>
        ((continuous_const.prodMk continuous_id).tendsto pt.2).eventually hpt
    have hright' : ∀ᶠ pt : Input in 𝓝 0,
        ∀ᶠ st in 𝓝 (chart.embed (pt.1.1, pt.2)),
          chart.cut st = 0 → chart.embed (pt.1.1, chart.read (pt.1.1, st)) = st :=
      (ht_read.eventually sc.right.eventually_nhds).mono fun pt hpt =>
        ((continuous_const.prodMk continuous_id).tendsto (chart.embed (pt.1.1, pt.2))).eventually hpt
    have honcut' : ∀ᶠ pt : Input in 𝓝 0,
        ∀ᶠ q' in 𝓝 pt.2, chart.cut (chart.embed (pt.1.1, q')) = 0 :=
      (ht_arg.eventually sc.onCut.eventually_nhds).mono fun pt hpt =>
        ((continuous_const.prodMk continuous_id).tendsto pt.2).eventually hpt
    filter_upwards [ht_emb.eventually sc.cut.1, ht_read.eventually sc.smoothRead,
      ht_arg.eventually sc.embed, hleft', hright', honcut', htrans_ev,
      red.layer.smooth, ret.membership] with pt h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨r1, hr1, hb1⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨r2, hr2, hb2⟩ := Metric.eventually_nhds_iff.mp red.graph.solves
  let r_sec := min r1 r2 / 2
  have hr_sec_pos : 0 < r_sec := half_pos (lt_min hr1 hr2)
  refine ⟨r_sec, hr_sec_pos, fun par hpar => ⟨?_, fun q hq => ?_⟩⟩
  · have hK0 : ret.K (par, branch par) = 0 := hb2 (by
      change dist par (0 : Params) < r2
      rw [dist_zero_right]; exact lt_of_le_of_lt hpar
        (lt_of_lt_of_le (half_lt_self (lt_min hr1 hr2)) (min_le_right _ _)))
    unfold step; rw [hK0]; simp
  · have hg := hb1 (show dist (par, q) (0 : Input) < r1 by
      rw [dist_zero_right, Prod.norm_def]
      exact lt_of_le_of_lt (max_le hpar hq)
        (lt_of_lt_of_le (half_lt_self (lt_min hr1 hr2)) (min_le_left _ _)))
    refine ⟨hg.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞),
      (hg.2.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp _ (contDiffAt_const.prodMk contDiffAt_id),
      (hg.2.2.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp q (contDiffAt_const.prodMk contDiffAt_id),
      hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1, ?_, hg.2.2.2.2.2.2.2.2⟩
    have hKcd : ContDiffAt ℝ 1 (fun q' => ret.K (par, q')) q :=
      (hg.2.2.2.2.2.2.2.1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp q (contDiffAt_const.prodMk contDiffAt_id)
    have hstep_eq : step ret.K par = fun x : Sect =>
        (x.1 + (ret.K (par, x)).1,
         x.2.1 + par.2 * (ret.K (par, x)).2.1,
         x.2.2 + par.2 * (ret.K (par, x)).2.2) := by
      funext x; unfold step; rfl
    rw [hstep_eq]
    exact (contDiffAt_fst.add hKcd.fst).prodMk
      ((contDiffAt_snd.fst.add (contDiffAt_const.mul hKcd.snd.fst)).prodMk
       (contDiffAt_snd.snd.add (contDiffAt_const.mul hKcd.snd.snd)))

/-! ### Section 4: `Lemma lem:extrema` (Steps 1–3 of `paper/counts.tex`) -/

private theorem extrema_step1 {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc}
    (nb : NFCountBounds lyap) (hβ_ne : cf.β ≠ 0) :
    ∃ (K₁ ρ₁ : ℝ), 0 < K₁ ∧ 0 < ρ₁ ∧ ρ₁ ≤ nb.ρ ∧
      ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ ρ₁ →
      ∀ (H : Set CState), H ⊆ Metric.closedBall 0 ρ₁ →
        (fun u => lyap.nf.Q (u, p)) '' H = H →
        ∀ u ∈ H, |u.2| ≤ K₁ * ‖u.1‖ ^ 2 := by
  have hC_r : 0 < nb.C_rem := nb.hC_rem
  have hL_C : 0 < nb.L_C1 := nb.hL_C1
  have hC_p : 0 < nb.C_ψ := nb.hC_ψ
  have hρ_nb : 0 < nb.ρ := nb.hρ
  let b₁ : ℝ := |cf.β| / 2
  have hb₁ : 0 < b₁ := half_pos (abs_pos.mpr hβ_ne)
  let C₀ : ℝ := 2 * |cf.β| * nb.C_ψ + 1
  have hC₀ : 0 < C₀ := by positivity
  let K₁ : ℝ := 2 + 4 * C₀ / b₁
  have hK₁_pos : 0 < K₁ := by positivity
  let α₁ : ℝ := b₁ / (4 * K₁)
  have hα₁_pos : 0 < α₁ := by positivity
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_le, hρ₁_half, hρ₁_α, hρ₁_r, hρ₁_C, hρ₁_ψ, hρ₁_b1⟩ :
      ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ nb.ρ ∧ ρ₁ ≤ 1 / 2 ∧
        ρ₁ ≤ α₁ / (4 * (nb.L_C1 + nb.C_rem + 2)) ∧
        ρ₁ ≤ b₁ / (4 * nb.C_rem + 2) ∧
        ρ₁ ≤ 1 / (4 * (nb.L_C1 + nb.C_rem + 2)) ∧
        ρ₁ ≤ 1 / (4 * (nb.C_ψ + 1)) ∧
        ρ₁ ≤ 1 / (2 * b₁ + 2) := by
    refine ⟨min nb.ρ (min (1 / 2)
      (min (α₁ / (4 * (nb.L_C1 + nb.C_rem + 2)))
        (min (b₁ / (4 * nb.C_rem + 2))
          (min (1 / (4 * (nb.L_C1 + nb.C_rem + 2)))
            (min (1 / (4 * (nb.C_ψ + 1))) (1 / (2 * b₁ + 2))))))),
      lt_min hρ_nb (lt_min (by norm_num) (lt_min (by positivity)
        (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))),
      min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))⟩
  refine ⟨K₁, ρ₁, hK₁_pos, hρ₁_pos, hρ₁_le, fun p hδp hp H hH_sub hH_img u₀ hu₀ => ?_⟩
  obtain ⟨u, hu0, hu_mem, hu_step⟩ := biinfinite_orbit_of_image_eq hH_img hu₀
  let A₀ : ℤ → ℝ := fun n => |(u n).2|
  let B₀ : ℤ → ℝ := fun n => ‖(u n).1‖ ^ 2
  have hbd_u : ∀ n, ‖(u n).1‖ ≤ ρ₁ ∧ |(u n).2| ≤ ρ₁ := fun n => by
    have h := mem_closedBall_zero_iff.mp (hH_sub (hu_mem n))
    rw [Prod.norm_def, Real.norm_eq_abs] at h
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  have hI_le : ∀ n, B₀ n ≤ ρ₁ := fun n => by
    have h := (hbd_u n).1
    dsimp only [B₀]; nlinarith [norm_nonneg (u n).1]
  have hp_nb : ‖p‖ ≤ nb.ρ := hp.trans hρ₁_le
  have hδ_le : p.2 ≤ ρ₁ := by
    have := (le_max_right |p.1| |p.2|).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using hp)
    rwa [abs_of_pos hδp] at this
  have hv_le : |p.1| ≤ ρ₁ :=
    (le_max_left |p.1| |p.2|).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using hp)
  have hrem_n : ∀ n, ‖lyap.nf.rem (u n, p)‖ ≤ nb.C_rem * (B₀ n ^ 5 + A₀ n ^ 10) := fun n =>
    nb.hrem_bd (u n) p ((mem_closedBall_zero_iff.mp (hH_sub (hu_mem n))).trans hρ₁_le) hp_nb
  let σ₀ : ℝ := if 0 < cf.β then 1 else -1
  have hσ : σ₀ = 1 ∨ σ₀ = -1 := by dsimp only [σ₀]; split_ifs <;> simp
  have hσβ : σ₀ * cf.β = |cf.β| := by
    dsimp only [σ₀]; split_ifs with h
    · simp [abs_of_pos h]
    · simp [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hβ_ne)]
  have hstep_n : ∀ n,
      (u (n + 1)).1 = (u n).1 * lyap.nf.A ((B₀ n, (u n).2), p) + p.2 ^ 6 • (lyap.nf.rem (u n, p)).1 ∧
      (u (n + 1)).2 = (u n).2 + p.2 ^ 2 * lyap.nf.B1 ((B₀ n, (u n).2), p) + p.2 ^ 6 • (lyap.nf.rem (u n, p)).2 := by
    intro n
    have hnf := nb.hnfForm (u n) p ((mem_closedBall_zero_iff.mp (hH_sub (hu_mem n))).trans hρ₁_le) hp_nb
    rw [hu_step n, hnf]
    exact ⟨rfl, rfl⟩
  have hsmall_d : p.2 ^ 2 * b₁ ≤ 1 := by
    have h2 : p.2 ≤ 1 / 2 := hδ_le.trans hρ₁_half
    have h3 : p.2 * b₁ ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * b₁ + 2)).mp (hδ_le.trans hρ₁_b1); nlinarith
    nlinarith
  have hKα : K₁ * α₁ ≤ b₁ / 4 := by dsimp only [α₁]; field_simp [hK₁_pos.ne']; linarith
  have hres := orbit_comparison (A₀ := A₀) (B₀ := B₀) (σ₀ := σ₀) (δ := p.2) (b₁ := b₁) (C₀ := C₀)
    (α₁ := α₁) (K := K₁) (M_A := ρ₁)
    (fun _ => abs_nonneg _) (fun _ => sq_nonneg _) (fun n => (hbd_u n).2)
    hσ hδp hb₁ hC₀ hα₁_pos.le hsmall_d (by dsimp only [K₁]; linarith) hKα
    (fun n => ?_) (fun n => ?_) 0
  · simpa [A₀, B₀, hu0] using hres
  · -- Lower bound on σ₀ * (|Z_{n+1}| - |Z_n|)
    have hZeq := (hstep_n n).2
    have hB1 := nb.hB1_fac (B₀ n) (u n).2 p (by rw [abs_of_nonneg (sq_nonneg _)]; exact (hI_le n).trans hρ₁_le)
      ((hbd_u n).2.trans hρ₁_le) hp_nb
    have hψ0 := nb.hψ_zero p hp_nb
    have hψ_bd : |lyap.ψ (B₀ n, p)| ≤ nb.C_ψ * B₀ n := by
      have hlip := nb.hψ_lip (B₀ n) 0 p (by rw [abs_of_nonneg (sq_nonneg _)]; exact (hI_le n).trans hρ₁_le)
        (by simpa using nb.hρ.le) hp_nb
      rw [hψ0, sub_zero, sub_zero] at hlip
      have hB_nn : 0 ≤ B₀ n := sq_nonneg _
      rwa [abs_of_nonneg hB_nn] at hlip
    have hrem_z : |p.2 ^ 6 * (lyap.nf.rem (u n, p)).2| ≤ p.2 ^ 2 * (nb.C_rem * ρ₁ ^ 4 * (B₀ n + A₀ n)) := by
      have hr : |(lyap.nf.rem (u n, p)).2| ≤ nb.C_rem * (B₀ n ^ 5 + A₀ n ^ 10) :=
        le_trans (le_max_right _ _) (hrem_n n)
      have hδ4 : p.2 ^ 4 ≤ 1 := pow_le_one₀ hδp.le (by linarith [hδ_le, hρ₁_half])
      have hB5 : B₀ n ^ 5 ≤ ρ₁ ^ 4 * B₀ n := by
        have hI := hI_le n; have hInn : 0 ≤ B₀ n := sq_nonneg _
        have h4 : B₀ n ^ 4 ≤ ρ₁ ^ 4 := pow_le_pow_left₀ hInn hI 4
        calc B₀ n ^ 5 = B₀ n ^ 4 * B₀ n := by ring
          _ ≤ ρ₁ ^ 4 * B₀ n := mul_le_mul_of_nonneg_right h4 hInn
      have hA10 : A₀ n ^ 10 ≤ ρ₁ ^ 4 * A₀ n := by
        have hA := (hbd_u n).2; have hAnn : 0 ≤ A₀ n := abs_nonneg _
        have hA9 : A₀ n ^ 9 ≤ ρ₁ ^ 9 := pow_le_pow_left₀ hAnn hA 9
        have hρ9 : ρ₁ ^ 9 ≤ ρ₁ ^ 4 :=
          pow_le_pow_of_le_one hρ₁_pos.le (by linarith [hρ₁_half]) (by omega : 4 ≤ 9)
        calc A₀ n ^ 10 = A₀ n ^ 9 * A₀ n := by ring
          _ ≤ ρ₁ ^ 4 * A₀ n := mul_le_mul_of_nonneg_right (hA9.trans hρ9) hAnn
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p.2 ^ 6)]
      have h6 : p.2 ^ 6 = p.2 ^ 2 * p.2 ^ 4 := by ring
      rw [h6]
      calc p.2 ^ 2 * p.2 ^ 4 * |(lyap.nf.rem (u n, p)).2|
          ≤ p.2 ^ 2 * 1 * (nb.C_rem * (B₀ n ^ 5 + A₀ n ^ 10)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hδ4 (sq_nonneg p.2)) hr (abs_nonneg _) (by positivity)
        _ ≤ p.2 ^ 2 * (nb.C_rem * (ρ₁ ^ 4 * B₀ n + ρ₁ ^ 4 * A₀ n)) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add hB5 hA10) nb.hC_rem.le) (sq_nonneg p.2)
        _ = p.2 ^ 2 * (nb.C_rem * ρ₁ ^ 4 * (B₀ n + A₀ n)) := by ring
    -- Use `|Z + δ² β Z| = (1 + δ² β) |Z|` for small δ² |β| ≤ 1/2
    have hδβ_small : p.2 ^ 2 * |cf.β| ≤ 1 / 2 := by
      have h2b : |cf.β| = 2 * b₁ := by dsimp only [b₁]; ring
      rw [h2b]
      have h1 : p.2 * (2 * b₁ + 2) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2 * b₁ + 2)).mp (hδ_le.trans hρ₁_b1)
      have h2 : p.2 * (2 * b₁) ≤ 1 := by linarith [h1, hδp]
      have h3 : p.2 ≤ 1 / 2 := hδ_le.trans hρ₁_half
      calc p.2 ^ 2 * (2 * b₁) = p.2 * (p.2 * (2 * b₁)) := by ring
        _ ≤ (1 / 2) * 1 := mul_le_mul h3 h2 (by positivity) (by norm_num)
        _ = 1 / 2 := mul_one _
    have hlin_pos : 0 ≤ 1 + p.2 ^ 2 * cf.β := by linarith [(abs_le.mp (show |p.2 ^ 2 * cf.β| ≤ 1 / 2 by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact hδβ_small)).1]
    have herr_bd : |(u (n + 1)).2 - (1 + p.2 ^ 2 * cf.β) * (u n).2| ≤
        p.2 ^ 2 * ((|cf.β| / 8) * (A₀ n + nb.C_ψ * B₀ n) + |cf.β| * nb.C_ψ * B₀ n +
          nb.C_rem * ρ₁ ^ 4 * (B₀ n + A₀ n)) := by
      have hrew : (u (n + 1)).2 - (1 + p.2 ^ 2 * cf.β) * (u n).2 =
          p.2 ^ 2 * ((lyap.nf.B1 ((B₀ n, (u n).2), p) - cf.β * ((u n).2 - lyap.ψ (B₀ n, p))) -
            cf.β * lyap.ψ (B₀ n, p)) + p.2 ^ 6 * (lyap.nf.rem (u n, p)).2 := by
        rw [hZeq]; simp only [smul_eq_mul]; ring
      rw [hrew]
      have htri1 := abs_add_le
        (p.2 ^ 2 * ((lyap.nf.B1 ((B₀ n, (u n).2), p) - cf.β * ((u n).2 - lyap.ψ (B₀ n, p))) -
          cf.β * lyap.ψ (B₀ n, p)))
        (p.2 ^ 6 * (lyap.nf.rem (u n, p)).2)
      have htri2 := abs_sub (lyap.nf.B1 ((B₀ n, (u n).2), p) - cf.β * ((u n).2 - lyap.ψ (B₀ n, p)))
        (cf.β * lyap.ψ (B₀ n, p))
      have hdiff_bd : |(u n).2 - lyap.ψ (B₀ n, p)| ≤ A₀ n + nb.C_ψ * B₀ n :=
        le_trans (abs_sub _ _) (by linarith)
      rw [abs_mul, abs_of_nonneg (sq_nonneg p.2)] at htri1
      rw [abs_mul] at htri2
      have hB1' : |lyap.nf.B1 ((B₀ n, (u n).2), p) - cf.β * ((u n).2 - lyap.ψ (B₀ n, p))| ≤
          (|cf.β| / 8) * (A₀ n + nb.C_ψ * B₀ n) :=
        hB1.trans (mul_le_mul_of_nonneg_left hdiff_bd (by positivity))
      have hψ' : |cf.β| * |lyap.ψ (B₀ n, p)| ≤ |cf.β| * nb.C_ψ * B₀ n := by
        calc |cf.β| * |lyap.ψ (B₀ n, p)| ≤ |cf.β| * (nb.C_ψ * B₀ n) :=
              mul_le_mul_of_nonneg_left hψ_bd (abs_nonneg _)
          _ = |cf.β| * nb.C_ψ * B₀ n := by ring
      have hmid := mul_le_mul_of_nonneg_left (htri2.trans (add_le_add hB1' hψ')) (sq_nonneg p.2)
      linarith [htri1, hmid, hrem_z]
    have hrem_small : nb.C_rem * ρ₁ ^ 4 ≤ |cf.β| / 8 := by
      have hρ4 : ρ₁ ^ 4 ≤ ρ₁ := by
        simpa using pow_le_pow_of_le_one hρ₁_pos.le (by linarith [hρ₁_half] : ρ₁ ≤ 1) (by omega : 1 ≤ 4)
      have h1 : ρ₁ * (4 * nb.C_rem + 2) ≤ b₁ := (le_div_iff₀ (by positivity : 0 < 4 * nb.C_rem + 2)).mp hρ₁_r
      have hb_eq : |cf.β| / 8 = b₁ / 4 := by dsimp only [b₁]; ring
      have h2 : nb.C_rem * ρ₁ ^ 4 ≤ nb.C_rem * ρ₁ := mul_le_mul_of_nonneg_left hρ4 nb.hC_rem.le
      rw [hb_eq]; linarith [h1, h2, hρ₁_pos]
    have hmod_err : |A₀ (n + 1) - (1 + p.2 ^ 2 * cf.β) * A₀ n| ≤
        p.2 ^ 2 * ((|cf.β| / 4) * A₀ n + (2 * |cf.β| * nb.C_ψ + 1) * B₀ n) := by
      have h1 : |A₀ (n + 1) - (1 + p.2 ^ 2 * cf.β) * A₀ n| ≤
          |(u (n + 1)).2 - (1 + p.2 ^ 2 * cf.β) * (u n).2| := by
        have hab := abs_abs_sub_abs_le_abs_sub (u (n + 1)).2 ((1 + p.2 ^ 2 * cf.β) * (u n).2)
        rw [abs_mul, abs_of_nonneg hlin_pos] at hab; exact hab
      have h2 : (|cf.β| / 8) * (A₀ n + nb.C_ψ * B₀ n) + |cf.β| * nb.C_ψ * B₀ n +
          nb.C_rem * ρ₁ ^ 4 * (B₀ n + A₀ n) ≤
          (|cf.β| / 4) * A₀ n + (2 * |cf.β| * nb.C_ψ + 1) * B₀ n := by
        have hA : nb.C_rem * ρ₁ ^ 4 * A₀ n ≤ (|cf.β| / 8) * A₀ n :=
          mul_le_mul_of_nonneg_right hrem_small (abs_nonneg _)
        have hB1 : nb.C_rem * ρ₁ ^ 4 * B₀ n ≤ 1 * B₀ n := by
          have hρ_r1 : ρ₁ * (4 * nb.C_rem + 2) ≤ 1 := by
            have h' := (le_div_iff₀ (by positivity : 0 < 4 * (nb.L_C1 + nb.C_rem + 2))).mp hρ₁_C
            have hle : ρ₁ * (4 * nb.C_rem + 2) ≤ ρ₁ * (4 * (nb.L_C1 + nb.C_rem + 2)) :=
              mul_le_mul_of_nonneg_left (by linarith only [nb.hL_C1]) hρ₁_pos.le
            linarith only [h', hle]
          have hρ4' : ρ₁ ^ 4 ≤ ρ₁ := by
            simpa using pow_le_pow_of_le_one hρ₁_pos.le (by linarith only [hρ₁_half] : ρ₁ ≤ 1) (by omega : 1 ≤ 4)
          have h1' : nb.C_rem * ρ₁ ^ 4 ≤ 1 :=
            (mul_le_mul_of_nonneg_left hρ4' nb.hC_rem.le).trans (by linarith only [hρ_r1, hρ₁_pos, nb.hC_rem])
          exact mul_le_mul_of_nonneg_right h1' (sq_nonneg _)
        have hψ_nn : 0 ≤ |cf.β| * nb.C_ψ * B₀ n :=
          mul_nonneg (mul_nonneg (abs_nonneg cf.β) nb.hC_ψ.le) (sq_nonneg _)
        linarith only [hA, hB1, hψ_nn]
      exact (h1.trans herr_bd).trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg p.2))
    rcases hσ with hσ1 | hσ1
    · rw [hσ1, one_mul]
      have hβp : cf.β = |cf.β| := by rw [← hσβ, hσ1, one_mul]
      have hlo := (abs_le.mp hmod_err).1
      rw [hβp] at hlo; simp only [abs_abs] at hlo
      have hnn : 0 ≤ p.2 ^ 2 * |cf.β| * A₀ n := by positivity
      dsimp only [b₁, C₀]; ring_nf at hlo hnn ⊢; linarith only [hlo, hnn]
    · rw [hσ1]
      have hβn : cf.β = -|cf.β| := by have := hσβ; rw [hσ1] at this; linarith only [this]
      have hhi := (abs_le.mp hmod_err).2
      rw [hβn] at hhi; simp only [abs_neg, abs_abs] at hhi
      have hnn : 0 ≤ p.2 ^ 2 * |cf.β| * A₀ n := by positivity
      dsimp only [b₁, C₀]; ring_nf at hhi hnn ⊢; linarith only [hhi, hnn]
  · -- Upper bound on |B₀ (n + 1) - B₀ n|
    have hweq := (hstep_n n).1
    have hC1_bd := nb.hC1_bd (B₀ n) (u n).2 p
      (by rw [abs_of_nonneg (sq_nonneg _)]; exact (hI_le n).trans hρ₁_le)
      ((hbd_u n).2.trans hρ₁_le) hp_nb
    have hnormA : ‖lyap.nf.A ((B₀ n, (u n).2), p)‖ ^ 2 = 1 + p.2 ^ 2 * lyap.nf.C1 ((B₀ n, (u n).2), p) :=
      lyap.nf.normSqA _
    have hρ_α : ρ₁ ≤ α₁ / (4 * (nb.L_C1 + nb.C_rem + 2)) := hρ₁_α
    have hrem_w : ‖p.2 ^ 6 • (lyap.nf.rem (u n, p)).1‖ ≤
        p.2 ^ 2 * (nb.C_rem * ρ₁ ^ 4 * (B₀ n + A₀ n)) := by
      have hr : ‖(lyap.nf.rem (u n, p)).1‖ ≤ nb.C_rem * (B₀ n ^ 5 + A₀ n ^ 10) :=
        le_trans (le_max_left _ _) (hrem_n n)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ p.2 ^ 6)]
      have h6 : p.2 ^ 6 = p.2 ^ 2 * p.2 ^ 4 := by ring
      have hδ4 : p.2 ^ 4 ≤ 1 := pow_le_one₀ hδp.le (by linarith only [hδ_le, hρ₁_half])
      have hB5 : B₀ n ^ 5 ≤ ρ₁ ^ 4 * B₀ n := by
        have hI := hI_le n; have hInn : 0 ≤ B₀ n := sq_nonneg _
        calc B₀ n ^ 5 = B₀ n ^ 4 * B₀ n := by ring
          _ ≤ ρ₁ ^ 4 * B₀ n := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hInn hI 4) hInn
      have hA10 : A₀ n ^ 10 ≤ ρ₁ ^ 4 * A₀ n := by
        have hA := (hbd_u n).2; have hAnn : 0 ≤ A₀ n := abs_nonneg _
        have hA9 := pow_le_pow_left₀ hAnn hA 9
        have hρ9 := pow_le_pow_of_le_one hρ₁_pos.le (by linarith only [hρ₁_half] : ρ₁ ≤ 1) (by omega : 4 ≤ 9)
        calc A₀ n ^ 10 = A₀ n ^ 9 * A₀ n := by ring
          _ ≤ ρ₁ ^ 4 * A₀ n := mul_le_mul_of_nonneg_right (hA9.trans hρ9) hAnn
      rw [h6]
      calc p.2 ^ 2 * p.2 ^ 4 * ‖(lyap.nf.rem (u n, p)).1‖
          ≤ p.2 ^ 2 * 1 * (nb.C_rem * (B₀ n ^ 5 + A₀ n ^ 10)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hδ4 (sq_nonneg p.2)) hr (norm_nonneg _) (by positivity)
        _ ≤ p.2 ^ 2 * (nb.C_rem * (ρ₁ ^ 4 * B₀ n + ρ₁ ^ 4 * A₀ n)) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add hB5 hA10) nb.hC_rem.le) (sq_nonneg p.2)
        _ = p.2 ^ 2 * (nb.C_rem * ρ₁ ^ 4 * (B₀ n + A₀ n)) := by ring
    have hC1_sm : |lyap.nf.C1 ((B₀ n, (u n).2), p)| ≤ 3 * nb.L_C1 * ρ₁ := by
      rw [abs_of_nonneg (sq_nonneg ‖(u n).1‖ : 0 ≤ B₀ n)] at hC1_bd
      calc |lyap.nf.C1 ((B₀ n, (u n).2), p)|
          ≤ nb.L_C1 * (|p.1| + B₀ n + A₀ n) := hC1_bd
        _ ≤ nb.L_C1 * (ρ₁ + ρ₁ + ρ₁) := mul_le_mul_of_nonneg_left
            (by linarith only [hv_le, hI_le n, (hbd_u n).2]) nb.hL_C1.le
        _ = 3 * nb.L_C1 * ρ₁ := by ring
    have he_bd : ‖p.2 ^ 6 • (lyap.nf.rem (u n, p)).1‖ ≤
        p.2 ^ 2 * (nb.C_rem * ρ₁ ^ 4 * (B₀ n + A₀ n)) := hrem_w
    have hdiff_I : |B₀ (n + 1) - B₀ n| ≤
        p.2 ^ 2 * (3 * nb.L_C1 * ρ₁ * B₀ n + 4 * nb.C_rem * ρ₁ ^ 4 * (B₀ n + A₀ n)) := by
      set x := (u n).1 * lyap.nf.A ((B₀ n, (u n).2), p)
      set e := p.2 ^ 6 • (lyap.nf.rem (u n, p)).1
      have hx_sq : ‖x‖ ^ 2 - B₀ n = p.2 ^ 2 * B₀ n * lyap.nf.C1 ((B₀ n, (u n).2), p) := by
        dsimp only [x, B₀]; rw [norm_mul, mul_pow, hnormA]; ring
      have htri : |‖x + e‖ ^ 2 - B₀ n| ≤ |‖x‖ ^ 2 - B₀ n| + (2 * ‖x‖ * ‖e‖ + ‖e‖ ^ 2) := by
        have h1 : |‖x + e‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * ‖x‖ * ‖e‖ + ‖e‖ ^ 2 := by
          have hhi : ‖x + e‖ ≤ ‖x‖ + ‖e‖ := norm_add_le x e
          have hlo : ‖x‖ - ‖e‖ ≤ ‖x + e‖ := by
            have := norm_sub_le (x + e) e; rw [add_sub_cancel_right] at this; linarith only [this]
          have hup_sq : ‖x + e‖ ^ 2 ≤ (‖x‖ + ‖e‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hhi 2
          have hlo_sq : ‖x‖ ^ 2 - 2 * ‖x‖ * ‖e‖ ≤ ‖x + e‖ ^ 2 := by
            rcases le_total ‖x‖ ‖e‖ with h | h
            · have : ‖x‖ ^ 2 ≤ 2 * ‖x‖ * ‖e‖ := by
                have := mul_le_mul_of_nonneg_left h (norm_nonneg x)
                linarith only [this, mul_nonneg (norm_nonneg x) (norm_nonneg e)]
              linarith only [this, sq_nonneg ‖x + e‖]
            · have h' := pow_le_pow_left₀ (sub_nonneg.mpr h) hlo 2
              linarith only [h', sq_nonneg ‖e‖]
          exact abs_le.mpr ⟨by linarith only [hlo_sq, sq_nonneg ‖e‖], by linarith only [hup_sq]⟩
        linarith only [abs_sub_le (‖x + e‖ ^ 2) (‖x‖ ^ 2) (B₀ n), h1]
      have h1 : |‖x‖ ^ 2 - B₀ n| ≤ p.2 ^ 2 * (3 * nb.L_C1 * ρ₁ * B₀ n) := by
        rw [hx_sq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p.2), abs_of_nonneg (sq_nonneg _)]
        calc p.2 ^ 2 * B₀ n * |lyap.nf.C1 ((B₀ n, (u n).2), p)|
            ≤ p.2 ^ 2 * B₀ n * (3 * nb.L_C1 * ρ₁) := mul_le_mul_of_nonneg_left hC1_sm (by positivity)
          _ = p.2 ^ 2 * (3 * nb.L_C1 * ρ₁ * B₀ n) := by ring
      have hδ2_le1 : p.2 ^ 2 ≤ 1 := pow_le_one₀ hδp.le (by linarith only [hδ_le, hρ₁_half])
      have hρ_sum1 : ρ₁ * (4 * (nb.L_C1 + nb.C_rem + 2)) ≤ 1 :=
        (le_div_iff₀ (by positivity : 0 < 4 * (nb.L_C1 + nb.C_rem + 2))).mp hρ₁_C
      have hx_le : ‖x‖ ≤ 1 := by
        have hC1_le1 : 3 * nb.L_C1 * ρ₁ ≤ 1 := by
          have := mul_le_mul_of_nonneg_left (show 3 * nb.L_C1 ≤ 4 * (nb.L_C1 + nb.C_rem + 2) by
            linarith only [nb.hL_C1, nb.hC_rem]) hρ₁_pos.le
          linarith only [this, hρ_sum1]
        have hx2 : ‖x‖ ^ 2 ≤ 1 := by
          have hhi := (abs_le.mp h1).2
          have h2 : p.2 ^ 2 * (3 * nb.L_C1 * ρ₁ * B₀ n) ≤ 1 * (1 * ρ₁) :=
            mul_le_mul hδ2_le1 (mul_le_mul hC1_le1 (hI_le n) (sq_nonneg _) zero_le_one) (by positivity) zero_le_one
          linarith only [hhi, h2, hI_le n, hρ₁_half]
        have := (Real.sqrt_le_sqrt hx2).trans_eq Real.sqrt_one
        rwa [Real.sqrt_sq (norm_nonneg x)] at this
      have he_le : ‖e‖ ≤ 1 := by
        have hρ4 : ρ₁ ^ 4 ≤ ρ₁ := by
          simpa using pow_le_pow_of_le_one hρ₁_pos.le (by linarith only [hρ₁_half] : ρ₁ ≤ 1) (by omega : 1 ≤ 4)
        have hCr_le : nb.C_rem * ρ₁ ^ 4 ≤ 1 / 2 := by
          have h' : nb.C_rem * ρ₁ ≤ ρ₁ * (4 * (nb.L_C1 + nb.C_rem + 2)) / 4 := by
            have := mul_le_mul_of_nonneg_left (show 4 * nb.C_rem ≤ 4 * (nb.L_C1 + nb.C_rem + 2) by
              linarith only [nb.hL_C1, nb.hC_rem]) hρ₁_pos.le
            linarith only [this]
          have h'' : nb.C_rem * ρ₁ ^ 4 ≤ nb.C_rem * ρ₁ := mul_le_mul_of_nonneg_left hρ4 nb.hC_rem.le
          linarith only [h', h'', hρ_sum1]
        have hBA : B₀ n + A₀ n ≤ 1 := by linarith only [hI_le n, (hbd_u n).2, hρ₁_half]
        have h2 : nb.C_rem * ρ₁ ^ 4 * (B₀ n + A₀ n) ≤ (1 / 2) * 1 :=
          mul_le_mul hCr_le hBA (by positivity) (by norm_num)
        have h3 : p.2 ^ 2 * (nb.C_rem * ρ₁ ^ 4 * (B₀ n + A₀ n)) ≤ 1 * (1 / 2) :=
          mul_le_mul hδ2_le1 (by linarith only [h2]) (by positivity) zero_le_one
        linarith only [he_bd, h3]
      have he2 : ‖e‖ ^ 2 ≤ ‖e‖ := by rw [sq]; exact mul_le_of_le_one_left (norm_nonneg e) he_le
      have hxe : 2 * ‖x‖ * ‖e‖ ≤ 2 * ‖e‖ := by
        have := mul_le_mul_of_nonneg_right hx_le (norm_nonneg e); linarith only [this]
      have h3e : 2 * ‖x‖ * ‖e‖ + ‖e‖ ^ 2 ≤ 4 * ‖e‖ := by linarith only [hxe, he2, norm_nonneg e]
      have h4e : 4 * ‖e‖ ≤ p.2 ^ 2 * (4 * nb.C_rem * ρ₁ ^ 4 * (B₀ n + A₀ n)) := by
        have := mul_le_mul_of_nonneg_left he_bd (by norm_num : (0 : ℝ) ≤ 4)
        linarith only [this]
      rw [show B₀ (n + 1) = ‖x + e‖ ^ 2 by dsimp only [B₀]; rw [hweq]]
      linarith only [htri, h1, h3e, h4e]
    have hcoeff : 3 * nb.L_C1 * ρ₁ + 4 * nb.C_rem * ρ₁ ^ 4 ≤ α₁ := by
      have h1 : ρ₁ ^ 4 ≤ ρ₁ := by
        simpa using pow_le_pow_of_le_one hρ₁_pos.le (by linarith only [hρ₁_half] : ρ₁ ≤ 1) (by omega : 1 ≤ 4)
      have h2 : ρ₁ * (4 * (nb.L_C1 + nb.C_rem + 2)) ≤ α₁ :=
        (le_div_iff₀ (by positivity : 0 < 4 * (nb.L_C1 + nb.C_rem + 2))).mp hρ_α
      have h3 : 4 * nb.C_rem * ρ₁ ^ 4 ≤ 4 * nb.C_rem * ρ₁ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : 0 ≤ nb.L_C1 * ρ₁ := mul_nonneg nb.hL_C1.le hρ₁_pos.le
      ring_nf at h2 h3 h4 hρ₁_pos ⊢
      linarith only [h2, h3, h4, hρ₁_pos]
    calc |B₀ (n + 1) - B₀ n|
        ≤ p.2 ^ 2 * (3 * nb.L_C1 * ρ₁ * B₀ n + 4 * nb.C_rem * ρ₁ ^ 4 * (B₀ n + A₀ n)) := hdiff_I
      _ ≤ p.2 ^ 2 * ((3 * nb.L_C1 * ρ₁ + 4 * nb.C_rem * ρ₁ ^ 4) * (A₀ n + B₀ n)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg p.2)
          have hnn : 0 ≤ 3 * nb.L_C1 * ρ₁ * A₀ n := by positivity
          linarith only [hnn]
      _ ≤ p.2 ^ 2 * (α₁ * (A₀ n + B₀ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (sq_nonneg p.2)
      _ = α₁ * p.2 ^ 2 * (A₀ n + B₀ n) := by ring

private lemma extrema_step2_Idiff {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc}
    (nb : NFCountBounds lyap) {K₁ C_r1 C_Id ρ₂ : ℝ} {p : CPar} {v : CState}
    (hK₁ : 0 < K₁) (hρ₂_pos : 0 < ρ₂) (hρ₂_nb : ρ₂ ≤ nb.ρ) (hρ₂_half : ρ₂ ≤ 1 / 2)
    (hρ₂_C1 : ρ₂ ≤ 1 / (3 * nb.L_C1 + 2)) (hρ₂_Cr : ρ₂ ≤ 1 / (C_r1 + 2))
    (hCr1_eq : C_r1 = nb.C_rem * (1 + K₁ ^ 10)) (hCId_eq : C_Id = nb.L_C1 + 5 * C_r1 + 1)
    (hδp : 0 < p.2) (hp_nb : ‖p‖ ≤ nb.ρ) (hδ_le : p.2 ≤ ρ₂) (hv_le : |p.1| ≤ ρ₂)
    (hvn : ‖v‖ ≤ ρ₂) (hZ_bd : |v.2| ≤ K₁ * ‖v.1‖ ^ 2) :
    let I := ‖v.1‖ ^ 2
    let I' := ‖(lyap.nf.Q (v, p)).1‖ ^ 2
    |I' - I - p.2 ^ 2 * I * lyap.Cstar (I, p)| ≤
      C_Id * p.2 ^ 2 * (I * |v.2 - lyap.ψ (I, p)| + p.2 ^ 4 * I ^ 5 * Real.sqrt I) := by
  dsimp only
  have hL_C : 0 < nb.L_C1 := nb.hL_C1
  have hCr1_pos : 0 < C_r1 := by rw [hCr1_eq]; have := nb.hC_rem; positivity
  let I := ‖v.1‖ ^ 2
  have hI_nn : 0 ≤ I := sq_nonneg _
  have hwn : ‖v.1‖ ≤ ρ₂ := (le_max_left _ _).trans (by simpa [Prod.norm_def] using hvn)
  have hzn : |v.2| ≤ ρ₂ := (le_max_right _ _).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using hvn)
  have hI_le : I ≤ ρ₂ := by
    have h1 : ‖v.1‖ ≤ 1 := by linarith only [hwn, hρ₂_half]
    calc ‖v.1‖ ^ 2 = ‖v.1‖ * ‖v.1‖ := sq _
      _ ≤ 1 * ρ₂ := mul_le_mul h1 hwn (norm_nonneg _) zero_le_one
      _ = ρ₂ := one_mul _
  have hI1 : I ≤ 1 := by linarith only [hI_le, hρ₂_half]
  have hI_abs : |I| ≤ nb.ρ := by rw [abs_of_nonneg hI_nn]; exact hI_le.trans hρ₂_nb
  have hrem : ‖lyap.nf.rem (v, p)‖ ≤ C_r1 * I ^ 5 := by
    have h0 := nb.hrem_bd v p (hvn.trans hρ₂_nb) hp_nb
    have hZ10 : |v.2| ^ 10 ≤ K₁ ^ 10 * I ^ 5 := by
      have hI10 : I ^ 10 ≤ I ^ 5 := pow_le_pow_of_le_one hI_nn hI1 (by omega : 5 ≤ 10)
      calc |v.2| ^ 10 ≤ (K₁ * I) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) hZ_bd 10
        _ = K₁ ^ 10 * I ^ 10 := mul_pow K₁ I 10
        _ ≤ K₁ ^ 10 * I ^ 5 := mul_le_mul_of_nonneg_left hI10 (pow_nonneg hK₁.le 10)
    calc ‖lyap.nf.rem (v, p)‖ ≤ nb.C_rem * (I ^ 5 + |v.2| ^ 10) := h0
      _ ≤ nb.C_rem * (I ^ 5 + K₁ ^ 10 * I ^ 5) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hZ10 _) nb.hC_rem.le
      _ = C_r1 * I ^ 5 := by rw [hCr1_eq]; ring
  have hnf := nb.hnfForm v p (hvn.trans hρ₂_nb) hp_nb
  set x := v.1 * lyap.nf.A ((I, v.2), p)
  set e := p.2 ^ 6 • (lyap.nf.rem (v, p)).1
  have hweq : (lyap.nf.Q (v, p)).1 = x + e := by rw [hnf]; rfl
  have hnormA : ‖lyap.nf.A ((I, v.2), p)‖ ^ 2 = 1 + p.2 ^ 2 * lyap.nf.C1 ((I, v.2), p) :=
    lyap.nf.normSqA _
  have hx_sq : ‖x‖ ^ 2 - I - p.2 ^ 2 * I * lyap.Cstar (I, p) =
      p.2 ^ 2 * I * (lyap.nf.C1 ((I, v.2), p) - lyap.Cstar (I, p)) := by
    dsimp only [x, I]; rw [norm_mul, mul_pow, hnormA]; ring
  have hC1_lip := nb.hC1_lipZ I v.2 p hI_abs (hzn.trans hρ₂_nb) hp_nb
  have hC1_bd := nb.hC1_bd I v.2 p hI_abs (hzn.trans hρ₂_nb) hp_nb
  have hA2 : ‖lyap.nf.A ((I, v.2), p)‖ ^ 2 ≤ 2 := by
    have h1 : |lyap.nf.C1 ((I, v.2), p)| ≤ 3 * nb.L_C1 * ρ₂ := by
      rw [abs_of_nonneg hI_nn] at hC1_bd
      calc |lyap.nf.C1 ((I, v.2), p)| ≤ nb.L_C1 * (|p.1| + I + |v.2|) := hC1_bd
        _ ≤ nb.L_C1 * (ρ₂ + ρ₂ + ρ₂) := mul_le_mul_of_nonneg_left (by linarith only [hv_le, hI_le, hzn]) hL_C.le
        _ = 3 * nb.L_C1 * ρ₂ := by ring
    have h2 : ρ₂ * (3 * nb.L_C1 + 2) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 3 * nb.L_C1 + 2)).mp hρ₂_C1
    have hδ2 : p.2 ^ 2 ≤ 1 := pow_le_one₀ hδp.le (by linarith only [hδ_le, hρ₂_half])
    have h3 : p.2 ^ 2 * |lyap.nf.C1 ((I, v.2), p)| ≤ 1 :=
      (mul_le_mul hδ2 h1 (abs_nonneg _) zero_le_one).trans (by linarith only [h2, hρ₂_pos])
    have h4 := mul_le_mul_of_nonneg_left (le_abs_self (lyap.nf.C1 ((I, v.2), p))) (sq_nonneg p.2)
    linarith only [hnormA, h3, h4]
  have hx_le : ‖x‖ ≤ 2 * Real.sqrt I := by
    have hsq : ‖x‖ ^ 2 ≤ (2 * Real.sqrt I) ^ 2 := by
      dsimp only [x, I]; rw [norm_mul, mul_pow, mul_pow, Real.sq_sqrt hI_nn]
      have h1 := mul_le_mul_of_nonneg_left hA2 hI_nn
      linarith only [h1, hI_nn]
    have hsr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (by positivity)] at hsr
  have he_le : ‖e‖ ≤ p.2 ^ 6 * C_r1 * I ^ 5 := by
    have hr1 : ‖(lyap.nf.rem (v, p)).1‖ ≤ C_r1 * I ^ 5 := le_trans (le_max_left _ _) hrem
    dsimp only [e]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hδp.le 6)]
    have h1 := mul_le_mul_of_nonneg_left hr1 (pow_nonneg hδp.le 6)
    linarith only [h1]
  have he_le_sq : ‖e‖ ≤ Real.sqrt I := by
    have h1 : C_r1 * ρ₂ ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < C_r1 + 2)).mp hρ₂_Cr; linarith only [this, hρ₂_pos]
    have hδ6 : p.2 ^ 6 ≤ 1 := pow_le_one₀ hδp.le (by linarith only [hδ_le, hρ₂_half])
    have hI4 : I ^ 4 ≤ ρ₂ := by
      have h1' : I ^ 4 ≤ ρ₂ ^ 4 := pow_le_pow_left₀ hI_nn hI_le 4
      have h2' : ρ₂ ^ 4 ≤ ρ₂ := by
        simpa using pow_le_pow_of_le_one hρ₂_pos.le (by linarith only [hρ₂_half]) (by omega : 1 ≤ 4)
      exact h1'.trans h2'
    have hI_sq : I ≤ Real.sqrt I := by
      have hsq : I ^ 2 ≤ (Real.sqrt I) ^ 2 := by
        rw [Real.sq_sqrt hI_nn, sq]; exact mul_le_of_le_one_left hI_nn hI1
      have hsr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hI_nn, Real.sqrt_sq (Real.sqrt_nonneg I)] at hsr
    have hCrI : C_r1 * I ^ 4 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hI4 hCr1_pos.le).trans h1
    calc ‖e‖ ≤ p.2 ^ 6 * C_r1 * I ^ 5 := he_le
      _ = (p.2 ^ 6 * (C_r1 * I ^ 4)) * I := by ring
      _ ≤ (1 * 1) * Real.sqrt I :=
          mul_le_mul (mul_le_mul hδ6 hCrI (by positivity) zero_le_one) hI_sq hI_nn (by norm_num)
      _ = Real.sqrt I := by ring
  have herr_x : |‖x + e‖ ^ 2 - ‖x‖ ^ 2| ≤ 5 * C_r1 * p.2 ^ 6 * I ^ 5 * Real.sqrt I := by
    have h1 : |‖x + e‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * ‖x‖ * ‖e‖ + ‖e‖ ^ 2 := by
      have hhi : ‖x + e‖ ≤ ‖x‖ + ‖e‖ := norm_add_le x e
      have hlo : ‖x‖ - ‖e‖ ≤ ‖x + e‖ := by
        have := norm_sub_le (x + e) e; rw [add_sub_cancel_right] at this; linarith only [this]
      have hup_sq : ‖x + e‖ ^ 2 ≤ (‖x‖ + ‖e‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hhi 2
      have hlo_sq : ‖x‖ ^ 2 - 2 * ‖x‖ * ‖e‖ ≤ ‖x + e‖ ^ 2 := by
        rcases le_total ‖x‖ ‖e‖ with h | h
        · have : ‖x‖ ^ 2 ≤ 2 * ‖x‖ * ‖e‖ := by
            have := mul_le_mul_of_nonneg_left h (norm_nonneg x)
            linarith only [this, mul_nonneg (norm_nonneg x) (norm_nonneg e)]
          linarith only [this, sq_nonneg ‖x + e‖]
        · have h' := pow_le_pow_left₀ (sub_nonneg.mpr h) hlo 2
          linarith only [h', sq_nonneg ‖e‖]
      exact abs_le.mpr ⟨by linarith only [hlo_sq, sq_nonneg ‖e‖], by linarith only [hup_sq]⟩
    have hxe : 2 * ‖x‖ * ‖e‖ ≤ 4 * (p.2 ^ 6 * C_r1 * I ^ 5) * Real.sqrt I := by
      have h1' : 2 * ‖x‖ * ‖e‖ ≤ (4 * Real.sqrt I) * (p.2 ^ 6 * C_r1 * I ^ 5) :=
        mul_le_mul (by linarith only [hx_le]) he_le (norm_nonneg e) (by positivity)
      linarith only [h1']
    have he2 : ‖e‖ ^ 2 ≤ (p.2 ^ 6 * C_r1 * I ^ 5) * Real.sqrt I := by
      rw [sq]; exact mul_le_mul he_le he_le_sq (norm_nonneg e) (by positivity)
    linarith only [h1, hxe, he2]
  rw [hweq]
  have htri := abs_sub_le (‖x + e‖ ^ 2) (‖x‖ ^ 2) (I + p.2 ^ 2 * I * lyap.Cstar (I, p))
  have hrew1 : ‖x + e‖ ^ 2 - (I + p.2 ^ 2 * I * lyap.Cstar (I, p)) =
      ‖x + e‖ ^ 2 - I - p.2 ^ 2 * I * lyap.Cstar (I, p) := by ring
  have hrew2 : ‖x‖ ^ 2 - (I + p.2 ^ 2 * I * lyap.Cstar (I, p)) =
      ‖x‖ ^ 2 - I - p.2 ^ 2 * I * lyap.Cstar (I, p) := by ring
  rw [hrew1, hrew2, hx_sq] at htri
  have hC1_t : |p.2 ^ 2 * I * (lyap.nf.C1 ((I, v.2), p) - lyap.Cstar (I, p))| ≤
      nb.L_C1 * p.2 ^ 2 * I * |v.2 - lyap.ψ (I, p)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p.2), abs_of_nonneg hI_nn]
    have := mul_le_mul_of_nonneg_left hC1_lip (mul_nonneg (sq_nonneg p.2) hI_nn)
    linarith only [this]
  have h6 : p.2 ^ 6 = p.2 ^ 2 * p.2 ^ 4 := by ring
  rw [h6] at herr_x
  have hnn1 : 0 ≤ p.2 ^ 2 * (I * |v.2 - lyap.ψ (I, p)|) := by positivity
  have hnn2 : 0 ≤ p.2 ^ 2 * (p.2 ^ 4 * I ^ 5 * Real.sqrt I) := by positivity
  rw [hCId_eq]
  have h1 : nb.L_C1 * p.2 ^ 2 * I * |v.2 - lyap.ψ (I, p)| ≤
      (nb.L_C1 + 5 * C_r1 + 1) * p.2 ^ 2 * (I * |v.2 - lyap.ψ (I, p)|) := by
    have : nb.L_C1 ≤ nb.L_C1 + 5 * C_r1 + 1 := by linarith only [hCr1_pos]
    calc nb.L_C1 * p.2 ^ 2 * I * |v.2 - lyap.ψ (I, p)|
        = nb.L_C1 * (p.2 ^ 2 * (I * |v.2 - lyap.ψ (I, p)|)) := by ring
      _ ≤ (nb.L_C1 + 5 * C_r1 + 1) * (p.2 ^ 2 * (I * |v.2 - lyap.ψ (I, p)|)) :=
          mul_le_mul_of_nonneg_right this hnn1
      _ = (nb.L_C1 + 5 * C_r1 + 1) * p.2 ^ 2 * (I * |v.2 - lyap.ψ (I, p)|) := by ring
  have h2 : 5 * C_r1 * (p.2 ^ 2 * p.2 ^ 4) * I ^ 5 * Real.sqrt I ≤
      (nb.L_C1 + 5 * C_r1 + 1) * p.2 ^ 2 * (p.2 ^ 4 * I ^ 5 * Real.sqrt I) := by
    have : 5 * C_r1 ≤ nb.L_C1 + 5 * C_r1 + 1 := by linarith only [hL_C]
    calc 5 * C_r1 * (p.2 ^ 2 * p.2 ^ 4) * I ^ 5 * Real.sqrt I
        = (5 * C_r1) * (p.2 ^ 2 * (p.2 ^ 4 * I ^ 5 * Real.sqrt I)) := by ring
      _ ≤ (nb.L_C1 + 5 * C_r1 + 1) * (p.2 ^ 2 * (p.2 ^ 4 * I ^ 5 * Real.sqrt I)) :=
          mul_le_mul_of_nonneg_right this hnn2
      _ = (nb.L_C1 + 5 * C_r1 + 1) * p.2 ^ 2 * (p.2 ^ 4 * I ^ 5 * Real.sqrt I) := by ring
  have hsum := add_le_add (hC1_t.trans h1) (herr_x.trans h2)
  linarith only [htri, hsum]

private theorem extrema_step2 {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc}
    (nb : NFCountBounds lyap) (hβ_ne : cf.β ≠ 0) {K₁ ρ₁ : ℝ}
    (hK₁ : 0 < K₁) (hρ₁ : 0 < ρ₁) (hρ₁_le : ρ₁ ≤ nb.ρ)
    (hstep1 : ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ ρ₁ →
      ∀ (H : Set CState), H ⊆ Metric.closedBall 0 ρ₁ →
        (fun u => lyap.nf.Q (u, p)) '' H = H →
        ∀ u ∈ H, |u.2| ≤ K₁ * ‖u.1‖ ^ 2) :
    ∃ (K₂ C_Id ρ₂ : ℝ), 0 < K₂ ∧ 0 < C_Id ∧ 0 < ρ₂ ∧ ρ₂ ≤ ρ₁ ∧ ρ₂ ≤ 1 / 2 ∧
      ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ ρ₂ →
      ∀ (H : Set CState), H ⊆ Metric.closedBall 0 ρ₂ →
        (fun u => lyap.nf.Q (u, p)) '' H = H →
        ∀ u ∈ H,
          let I := ‖u.1‖ ^ 2
          let I' := ‖(lyap.nf.Q (u, p)).1‖ ^ 2
          |I' - I - p.2 ^ 2 * I * lyap.Cstar (I, p)| ≤
            C_Id * p.2 ^ 2 * (I * |u.2 - lyap.ψ (I, p)| + p.2 ^ 4 * I ^ 5 * Real.sqrt I) ∧
          |u.2 - lyap.ψ (I, p)| ≤ K₂ * (I * |lyap.Cstar (I, p)| + p.2 ^ 4 * I ^ 5) := by
  let C_r1 : ℝ := nb.C_rem * (1 + K₁ ^ 10)
  let C_Id : ℝ := nb.L_C1 + 5 * C_r1 + 1
  let b₁ : ℝ := |cf.β| / 2
  let C₀ : ℝ := C_r1 + nb.C_ψ * (C_Id + 1) + 1
  let K₂ : ℝ := 2 + 4 * C₀ / b₁
  let α₁ : ℝ := b₁ / (4 * K₂)
  let L_B : ℝ := nb.L_C1 + 6 * |cf.cubic| + 5
  have hC_r : 0 < nb.C_rem := nb.hC_rem
  have hL_C : 0 < nb.L_C1 := nb.hL_C1
  have hC_p : 0 < nb.C_ψ := nb.hC_ψ
  have hCr1_pos : 0 < C_r1 := by positivity
  have hCId_pos : 0 < C_Id := by positivity
  have hb₁_pos : 0 < b₁ := half_pos (abs_pos.mpr hβ_ne)
  have hC₀_pos : 0 < C₀ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  have hα₁_pos : 0 < α₁ := by positivity
  have hLB_pos : 0 < L_B := by positivity
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_le1, hρ₂_half, hρ₂_C1, hρ₂_Cr, hρ₂_α, hρ₂_ψ, hρ₂_b1, hρ₂_β⟩ :
      ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ ≤ ρ₁ ∧ ρ₂ ≤ 1 / 2 ∧
        ρ₂ ≤ 1 / (3 * nb.L_C1 + 2) ∧
        ρ₂ ≤ 1 / (C_r1 + 2) ∧
        ρ₂ ≤ α₁ / (L_B * (C_Id + 1) + 1) ∧
        ρ₂ ≤ b₁ / (4 * nb.C_ψ * C_Id + 2) ∧
        ρ₂ ≤ 1 / (b₁ + 1) ∧
        ρ₂ ≤ 1 / (2 * |cf.β| + 2) := by
    refine ⟨min ρ₁ (min (1 / 2)
      (min (1 / (3 * nb.L_C1 + 2))
        (min (1 / (C_r1 + 2))
          (min (α₁ / (L_B * (C_Id + 1) + 1))
            (min (b₁ / (4 * nb.C_ψ * C_Id + 2))
              (min (1 / (b₁ + 1)) (1 / (2 * |cf.β| + 2)))))))),
      lt_min hρ₁ (lt_min (by norm_num) (lt_min (by positivity)
        (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
          (lt_min (by positivity) (by positivity))))))),
      min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))⟩
  have hρ₂_nb : ρ₂ ≤ nb.ρ := hρ₂_le1.trans hρ₁_le
  refine ⟨K₂, C_Id, ρ₂, hK₂_pos, hCId_pos, hρ₂_pos, hρ₂_le1, hρ₂_half, fun p hδp hp H hH_sub hH_img u₀ hu₀ => ?_⟩
  have hp1 : ‖p‖ ≤ ρ₁ := hp.trans hρ₂_le1
  have hp_nb : ‖p‖ ≤ nb.ρ := hp.trans hρ₂_nb
  have hδ_le : p.2 ≤ ρ₂ := by
    have := (le_max_right |p.1| |p.2|).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using hp)
    rwa [abs_of_pos hδp] at this
  have hv_le : |p.1| ≤ ρ₂ :=
    (le_max_left |p.1| |p.2|).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using hp)
  have hH1 : H ⊆ Metric.closedBall 0 ρ₁ := hH_sub.trans (Metric.closedBall_subset_closedBall hρ₂_le1)
  have hIdiff : ∀ v ∈ H,
      let I := ‖v.1‖ ^ 2
      let I' := ‖(lyap.nf.Q (v, p)).1‖ ^ 2
      |I' - I - p.2 ^ 2 * I * lyap.Cstar (I, p)| ≤
        C_Id * p.2 ^ 2 * (I * |v.2 - lyap.ψ (I, p)| + p.2 ^ 4 * I ^ 5 * Real.sqrt I) :=
    fun v hv => extrema_step2_Idiff nb hK₁ hρ₂_pos hρ₂_nb hρ₂_half hρ₂_C1 hρ₂_Cr rfl rfl
      hδp hp_nb hδ_le hv_le (mem_closedBall_zero_iff.mp (hH_sub hv)) (hstep1 p hδp hp1 H hH1 hH_img v hv)
  refine ⟨hIdiff u₀ hu₀, ?_⟩
  obtain ⟨u, hu0, hu_mem, hu_step⟩ := biinfinite_orbit_of_image_eq hH_img hu₀
  let I : ℤ → ℝ := fun n => ‖(u n).1‖ ^ 2
  let A₀ : ℤ → ℝ := fun n => |(u n).2 - lyap.ψ (I n, p)|
  let B₀ : ℤ → ℝ := fun n => I n * |lyap.Cstar (I n, p)| + p.2 ^ 4 * (I n) ^ 5
  have hI_le : ∀ n, I n ≤ ρ₂ := fun n => by
    have h : ‖(u n).1‖ ≤ ρ₂ := (le_max_left _ _).trans (by simpa [Prod.norm_def] using mem_closedBall_zero_iff.mp (hH_sub (hu_mem n)))
    have h1 : ‖(u n).1‖ ≤ 1 := by linarith only [h, hρ₂_half]
    calc ‖(u n).1‖ ^ 2 = ‖(u n).1‖ * ‖(u n).1‖ := sq _
      _ ≤ 1 * ρ₂ := mul_le_mul h1 h (norm_nonneg _) zero_le_one
      _ = ρ₂ := one_mul _
  have hA_bd : ∀ n, A₀ n ≤ 1 + nb.C_ψ := fun n => by
    have hzn : |(u n).2| ≤ ρ₂ := (le_max_right _ _).trans
      (by simpa [Prod.norm_def, Real.norm_eq_abs] using mem_closedBall_zero_iff.mp (hH_sub (hu_mem n)))
    have hψ := nb.hψ_lip (I n) 0 p (by rw [abs_of_nonneg (sq_nonneg ‖(u n).1‖ : 0 ≤ I n)]; exact (hI_le n).trans hρ₂_nb)
      (by simpa using nb.hρ.le) hp_nb
    rw [nb.hψ_zero p hp_nb, sub_zero, sub_zero, abs_of_nonneg (sq_nonneg ‖(u n).1‖ : 0 ≤ I n)] at hψ
    have h1 := abs_sub (u n).2 (lyap.ψ (I n, p))
    have hI1 : I n ≤ 1 := by linarith only [hI_le n, hρ₂_half]
    have h2 : nb.C_ψ * I n ≤ nb.C_ψ := mul_le_of_le_one_right nb.hC_ψ.le hI1
    dsimp only [A₀]; linarith only [h1, hψ, h2, hzn, hρ₂_half]
  let σ₀ : ℝ := if 0 < cf.β then 1 else -1
  have hσ : σ₀ = 1 ∨ σ₀ = -1 := by dsimp only [σ₀]; split_ifs <;> simp
  have hσβ : σ₀ * cf.β = |cf.β| := by
    dsimp only [σ₀]; split_ifs with h
    · simp [abs_of_pos h]
    · simp [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hβ_ne)]
  have hsmall_d : p.2 ^ 2 * b₁ ≤ 1 := by
    have h1 : ρ₂ * (b₁ + 1) ≤ 1 := (le_div_iff₀ (by positivity : 0 < b₁ + 1)).mp hρ₂_b1
    have h2 : p.2 * b₁ ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hδ_le (by positivity : 0 ≤ b₁ + 1)
      linarith only [h1, this, hδp]
    calc p.2 ^ 2 * b₁ = p.2 * (p.2 * b₁) := by ring
      _ ≤ 1 * 1 := mul_le_mul (by linarith only [hδ_le, hρ₂_half]) h2 (by positivity) zero_le_one
      _ = 1 := one_mul _
  have hKα : K₂ * α₁ ≤ b₁ / 4 := by dsimp only [α₁]; field_simp [hK₂_pos.ne']; linarith only [hb₁_pos]
  have hres := orbit_comparison (A₀ := A₀) (B₀ := B₀) (σ₀ := σ₀) (δ := p.2) (b₁ := b₁) (C₀ := C₀)
    (α₁ := α₁) (K := K₂) (M_A := 1 + nb.C_ψ)
    (fun _ => abs_nonneg _) (fun _ => by positivity) hA_bd
    hσ hδp hb₁_pos hC₀_pos hα₁_pos.le hsmall_d (by dsimp only [K₂]; linarith only [show 0 < 4 * C₀ / b₁ by positivity]) hKα
    (fun n => ?_) (fun n => ?_) 0
  · simpa [A₀, B₀, I, hu0] using hres
  · -- Lower bound on σ₀ * (A₀ (n + 1) - A₀ n)
    have hvn : ‖u n‖ ≤ ρ₂ := mem_closedBall_zero_iff.mp (hH_sub (hu_mem n))
    have hzn : |(u n).2| ≤ ρ₂ := (le_max_right _ _).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using hvn)
    have hI_nn : 0 ≤ I n := sq_nonneg _
    have hI_abs : |I n| ≤ nb.ρ := by rw [abs_of_nonneg hI_nn]; exact (hI_le n).trans hρ₂_nb
    have hI_abs' : |I (n + 1)| ≤ nb.ρ := by rw [abs_of_nonneg (sq_nonneg _)]; exact (hI_le (n + 1)).trans hρ₂_nb
    have hId := hIdiff (u n) (hu_mem n)
    have hIn_eq : I (n + 1) = ‖(lyap.nf.Q (u n, p)).1‖ ^ 2 := by dsimp only [I]; rw [hu_step n]
    have hdI_bd : |I (n + 1) - I n| ≤ p.2 ^ 2 * (C_Id * ρ₂ * A₀ n + (C_Id + 1) * B₀ n) := by
      have hI1 : I n ≤ 1 := by linarith only [hI_le n, hρ₂_half]
      have hsqI : Real.sqrt (I n) ≤ 1 := by simpa using Real.sqrt_le_sqrt hI1
      have h1 : |I (n + 1) - I n| ≤ p.2 ^ 2 * I n * |lyap.Cstar (I n, p)| +
          |I (n + 1) - I n - p.2 ^ 2 * I n * lyap.Cstar (I n, p)| := by
        have := abs_sub_le (I (n + 1) - I n) (p.2 ^ 2 * I n * lyap.Cstar (I n, p)) 0
        simp only [sub_zero, abs_mul, abs_of_nonneg (sq_nonneg p.2), abs_of_nonneg hI_nn] at this
        linarith only [this]
      rw [hIn_eq] at h1 ⊢
      have h5s : p.2 ^ 4 * (I n) ^ 5 * Real.sqrt (I n) ≤ p.2 ^ 4 * (I n) ^ 5 :=
        mul_le_of_le_one_right (by positivity) hsqI
      have hIA : I n * A₀ n ≤ ρ₂ * A₀ n := mul_le_mul_of_nonneg_right (hI_le n) (abs_nonneg _)
      have hId' : |‖(lyap.nf.Q (u n, p)).1‖ ^ 2 - I n - p.2 ^ 2 * I n * lyap.Cstar (I n, p)| ≤
          p.2 ^ 2 * (C_Id * ρ₂ * A₀ n + C_Id * (p.2 ^ 4 * (I n) ^ 5)) := by
        have hsum : I n * A₀ n + p.2 ^ 4 * (I n) ^ 5 * Real.sqrt (I n) ≤
            ρ₂ * A₀ n + p.2 ^ 4 * (I n) ^ 5 := add_le_add hIA h5s
        calc |‖(lyap.nf.Q (u n, p)).1‖ ^ 2 - I n - p.2 ^ 2 * I n * lyap.Cstar (I n, p)|
            ≤ C_Id * p.2 ^ 2 * (I n * A₀ n + p.2 ^ 4 * (I n) ^ 5 * Real.sqrt (I n)) := hId
          _ ≤ C_Id * p.2 ^ 2 * (ρ₂ * A₀ n + p.2 ^ 4 * (I n) ^ 5) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = p.2 ^ 2 * (C_Id * ρ₂ * A₀ n + C_Id * (p.2 ^ 4 * (I n) ^ 5)) := by ring
      have hnn_B : 0 ≤ p.2 ^ 2 * (C_Id * (I n * |lyap.Cstar (I n, p)|) + p.2 ^ 4 * (I n) ^ 5) := by positivity
      calc |‖(lyap.nf.Q (u n, p)).1‖ ^ 2 - I n|
          ≤ p.2 ^ 2 * (I n * |lyap.Cstar (I n, p)|) +
            p.2 ^ 2 * (C_Id * ρ₂ * A₀ n + C_Id * (p.2 ^ 4 * (I n) ^ 5)) := by linarith only [h1, hId']
        _ ≤ p.2 ^ 2 * (I n * |lyap.Cstar (I n, p)|) +
            p.2 ^ 2 * (C_Id * ρ₂ * A₀ n + C_Id * (p.2 ^ 4 * (I n) ^ 5)) +
            p.2 ^ 2 * (C_Id * (I n * |lyap.Cstar (I n, p)|) + p.2 ^ 4 * (I n) ^ 5) := le_add_of_nonneg_right hnn_B
        _ = p.2 ^ 2 * (C_Id * ρ₂ * A₀ n + (C_Id + 1) * B₀ n) := by dsimp only [A₀, B₀]; ring
    have hψ_d : |lyap.ψ (I (n + 1), p) - lyap.ψ (I n, p)| ≤ nb.C_ψ * |I (n + 1) - I n| :=
      nb.hψ_lip (I (n + 1)) (I n) p hI_abs' hI_abs hp_nb
    have hB1 := nb.hB1_fac (I n) (u n).2 p hI_abs (hzn.trans hρ₂_nb) hp_nb
    have hZ_bd : |(u n).2| ≤ K₁ * I n := hstep1 p hδp hp1 H hH1 hH_img (u n) (hu_mem n)
    have hrem_z : |p.2 ^ 6 * (lyap.nf.rem (u n, p)).2| ≤ p.2 ^ 2 * (C_r1 * B₀ n) := by
      have h0 := nb.hrem_bd (u n) p (hvn.trans hρ₂_nb) hp_nb
      have hZ10 : |(u n).2| ^ 10 ≤ K₁ ^ 10 * (I n) ^ 5 := by
        calc |(u n).2| ^ 10 ≤ (K₁ * I n) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) hZ_bd 10
          _ = K₁ ^ 10 * (I n) ^ 10 := mul_pow _ _ _
          _ ≤ K₁ ^ 10 * (I n) ^ 5 := mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hI_nn (by linarith only [hI_le n, hρ₂_half]) (by omega : 5 ≤ 10))
              (pow_nonneg hK₁.le 10)
      have hr : |(lyap.nf.rem (u n, p)).2| ≤ C_r1 * (I n) ^ 5 := by
        calc |(lyap.nf.rem (u n, p)).2| ≤ ‖lyap.nf.rem (u n, p)‖ := le_max_right _ _
          _ ≤ nb.C_rem * ((I n) ^ 5 + |(u n).2| ^ 10) := h0
          _ ≤ nb.C_rem * ((I n) ^ 5 + K₁ ^ 10 * (I n) ^ 5) :=
              mul_le_mul_of_nonneg_left (add_le_add_right hZ10 _) nb.hC_rem.le
          _ = C_r1 * (I n) ^ 5 := by dsimp only [C_r1]; ring
      rw [abs_mul, abs_of_nonneg (pow_nonneg hδp.le 6)]
      have h6 : p.2 ^ 6 = p.2 ^ 2 * p.2 ^ 4 := by ring
      rw [h6]
      have h1 : p.2 ^ 2 * p.2 ^ 4 * |(lyap.nf.rem (u n, p)).2| ≤ p.2 ^ 2 * (C_r1 * (p.2 ^ 4 * (I n) ^ 5)) := by
        have := mul_le_mul_of_nonneg_left hr (mul_nonneg (sq_nonneg p.2) (pow_nonneg hδp.le 4))
        linarith only [this]
      have hnn : 0 ≤ p.2 ^ 2 * (C_r1 * (I n * |lyap.Cstar (I n, p)|)) := by positivity
      dsimp only [B₀]; linarith only [h1, hnn]
    have hZeq : (u (n + 1)).2 = (u n).2 + p.2 ^ 2 * lyap.nf.B1 ((I n, (u n).2), p) +
        p.2 ^ 6 * (lyap.nf.rem (u n, p)).2 := by
      rw [hu_step n, nb.hnfForm (u n) p (hvn.trans hρ₂_nb) hp_nb]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rfl
    set yn := (u n).2 - lyap.ψ (I n, p)
    set yn1 := (u (n + 1)).2 - lyap.ψ (I (n + 1), p)
    have hlin_pos : 0 ≤ 1 + p.2 ^ 2 * cf.β := by
      have h1 : ρ₂ * (2 * |cf.β| + 2) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2 * |cf.β| + 2)).mp hρ₂_β
      have h2 : p.2 * |cf.β| ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right hδ_le (by positivity : 0 ≤ 2 * |cf.β| + 2)
        linarith only [h1, this, hδp]
      have h3 : p.2 ^ 2 * |cf.β| ≤ 1 / 2 := by
        rw [sq, mul_assoc]; exact mul_le_of_le_one_left (by positivity) (by linarith only [hδ_le, hρ₂_half]) |>.trans h2
      have h4 := (abs_le.mp (show |p.2 ^ 2 * cf.β| ≤ 1 / 2 by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact h3)).1
      linarith only [h4]
    have hrew : yn1 - (1 + p.2 ^ 2 * cf.β) * yn =
        p.2 ^ 2 * (lyap.nf.B1 ((I n, (u n).2), p) - cf.β * yn) +
        p.2 ^ 6 * (lyap.nf.rem (u n, p)).2 - (lyap.ψ (I (n + 1), p) - lyap.ψ (I n, p)) := by
      dsimp only [yn, yn1]; rw [hZeq]; ring
    have hψ_sm : nb.C_ψ * C_Id * ρ₂ ≤ |cf.β| / 8 := by
      have h1 : ρ₂ * (4 * nb.C_ψ * C_Id + 2) ≤ b₁ :=
        (le_div_iff₀ (by positivity : 0 < 4 * nb.C_ψ * C_Id + 2)).mp hρ₂_ψ
      have h2 : |cf.β| / 8 = b₁ / 4 := by dsimp only [b₁]; ring
      rw [h2]; linarith only [h1, hρ₂_pos]
    have herr : |yn1 - (1 + p.2 ^ 2 * cf.β) * yn| ≤
        p.2 ^ 2 * ((|cf.β| / 4) * A₀ n + C₀ * B₀ n) := by
      rw [hrew]
      have ht1 := abs_sub (p.2 ^ 2 * (lyap.nf.B1 ((I n, (u n).2), p) - cf.β * yn) +
        p.2 ^ 6 * (lyap.nf.rem (u n, p)).2) (lyap.ψ (I (n + 1), p) - lyap.ψ (I n, p))
      have ht2 := abs_add_le (p.2 ^ 2 * (lyap.nf.B1 ((I n, (u n).2), p) - cf.β * yn))
        (p.2 ^ 6 * (lyap.nf.rem (u n, p)).2)
      rw [abs_mul, abs_of_nonneg (sq_nonneg p.2)] at ht2
      have hB1' := mul_le_mul_of_nonneg_left hB1 (sq_nonneg p.2)
      have hψ1 : |lyap.ψ (I (n + 1), p) - lyap.ψ (I n, p)| ≤
          p.2 ^ 2 * ((nb.C_ψ * C_Id * ρ₂) * A₀ n + nb.C_ψ * (C_Id + 1) * B₀ n) := by
        have := mul_le_mul_of_nonneg_left hdI_bd nb.hC_ψ.le
        linarith only [hψ_d, this]
      have hψ2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hψ_sm (abs_nonneg yn)) (sq_nonneg p.2)
      have hnnB : 0 ≤ p.2 ^ 2 * B₀ n := by positivity
      dsimp only [C₀, A₀] at hψ1 hψ2 hB1' ⊢
      linarith only [ht1, ht2, hB1', hrem_z, hψ1, hψ2, hnnB]
    have hmod : |A₀ (n + 1) - (1 + p.2 ^ 2 * cf.β) * A₀ n| ≤
        p.2 ^ 2 * ((|cf.β| / 4) * A₀ n + C₀ * B₀ n) := by
      have h1 : |A₀ (n + 1) - (1 + p.2 ^ 2 * cf.β) * A₀ n| ≤ |yn1 - (1 + p.2 ^ 2 * cf.β) * yn| :=
        calc |A₀ (n + 1) - (1 + p.2 ^ 2 * cf.β) * A₀ n|
            = abs (|yn1| - |(1 + p.2 ^ 2 * cf.β) * yn|) := by
                dsimp only [A₀]; rw [abs_mul, abs_of_nonneg hlin_pos]
          _ ≤ |yn1 - (1 + p.2 ^ 2 * cf.β) * yn| := abs_abs_sub_abs_le_abs_sub _ _
      exact h1.trans herr
    rcases hσ with hσ1 | hσ1
    · rw [hσ1, one_mul]
      have hβp : cf.β = |cf.β| := by rw [← hσβ, hσ1, one_mul]
      have hlo := (abs_le.mp hmod).1; rw [hβp] at hlo; simp only [abs_abs] at hlo
      have hnn : 0 ≤ p.2 ^ 2 * |cf.β| * A₀ n := by positivity
      dsimp only [b₁]; ring_nf at hlo hnn ⊢; linarith only [hlo, hnn]
    · rw [hσ1]
      have hβn : cf.β = -|cf.β| := by have := hσβ; rw [hσ1] at this; linarith only [this]
      have hhi := (abs_le.mp hmod).2; rw [hβn] at hhi; simp only [abs_neg, abs_abs] at hhi
      have hnn : 0 ≤ p.2 ^ 2 * |cf.β| * A₀ n := by positivity
      dsimp only [b₁]; ring_nf at hhi hnn ⊢; linarith only [hhi, hnn]
  · -- Upper bound on |B₀ (n + 1) - B₀ n|
    have hId := hIdiff (u n) (hu_mem n)
    have hIn_eq : I (n + 1) = ‖(lyap.nf.Q (u n, p)).1‖ ^ 2 := by dsimp only [I]; rw [hu_step n]
    have hI_nn : 0 ≤ I n := sq_nonneg _
    have hI_abs : |I n| ≤ nb.ρ := by rw [abs_of_nonneg hI_nn]; exact (hI_le n).trans hρ₂_nb
    have hI_abs' : |I (n + 1)| ≤ nb.ρ := by rw [abs_of_nonneg (sq_nonneg _)]; exact (hI_le (n + 1)).trans hρ₂_nb
    have hCs_lip := nb.hCs_lip (I (n + 1)) (I n) p hI_abs' hI_abs hp_nb
    have hCs0 := nb.hCs_zero_bd p hp_nb
    have hCs_bd' : |lyap.Cstar (I (n + 1), p)| ≤ (nb.L_C1 + 3 * |cf.cubic|) * ρ₂ := by
      have h0 := nb.hCs_lip (I (n + 1)) 0 p hI_abs' (by simpa using nb.hρ.le) hp_nb
      rw [sub_zero, abs_of_nonneg (sq_nonneg ‖(u (n + 1)).1‖ : 0 ≤ I (n + 1))] at h0
      have htri := abs_sub_le (lyap.Cstar (I (n + 1), p)) (lyap.Cstar (0, p)) 0
      simp only [sub_zero] at htri
      have h1 := mul_le_mul_of_nonneg_left (hI_le (n + 1)) (by positivity : 0 ≤ 3 * |cf.cubic|)
      have h2 := mul_le_mul_of_nonneg_left hv_le nb.hL_C1.le
      linarith only [htri, h0, hCs0, h1, h2]
    have hdB_I : |B₀ (n + 1) - B₀ n| ≤ L_B * ρ₂ * |I (n + 1) - I n| := by
      have h1 : abs (I (n + 1) * |lyap.Cstar (I (n + 1), p)| - I n * |lyap.Cstar (I n, p)|) ≤
          (nb.L_C1 + 6 * |cf.cubic|) * ρ₂ * |I (n + 1) - I n| := by
        have hrew : I (n + 1) * |lyap.Cstar (I (n + 1), p)| - I n * |lyap.Cstar (I n, p)| =
            (I (n + 1) - I n) * |lyap.Cstar (I (n + 1), p)| +
            I n * (|lyap.Cstar (I (n + 1), p)| - |lyap.Cstar (I n, p)|) := by ring
        rw [hrew]
        have htri := abs_add_le ((I (n + 1) - I n) * |lyap.Cstar (I (n + 1), p)|)
          (I n * (|lyap.Cstar (I (n + 1), p)| - |lyap.Cstar (I n, p)|))
        rw [abs_mul, abs_abs, abs_mul, abs_of_nonneg hI_nn] at htri
        have hdd : abs (|lyap.Cstar (I (n + 1), p)| - |lyap.Cstar (I n, p)|) ≤
            3 * |cf.cubic| * |I (n + 1) - I n| :=
          (abs_abs_sub_abs_le _ _).trans hCs_lip
        have ht1 := mul_le_mul_of_nonneg_left hCs_bd' (abs_nonneg (I (n + 1) - I n))
        have ht2 := mul_le_mul (hI_le n) hdd (abs_nonneg _) hρ₂_pos.le
        linarith only [htri, ht1, ht2]
      have h2 : |p.2 ^ 4 * (I (n + 1)) ^ 5 - p.2 ^ 4 * (I n) ^ 5| ≤ 5 * ρ₂ * |I (n + 1) - I n| := by
        set a := I (n + 1); set b := I n
        have hfac : a ^ 5 - b ^ 5 = (a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) := by ring
        have ha1 : 0 ≤ a := sq_nonneg _; have hb1 : 0 ≤ b := sq_nonneg _
        have ha_r : a ≤ ρ₂ := hI_le (n + 1); have hb_r : b ≤ ρ₂ := hI_le n
        have hsum_le : a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 ≤ 5 * ρ₂ ^ 4 := by
          have h4a : a ^ 4 ≤ ρ₂ ^ 4 := pow_le_pow_left₀ ha1 ha_r 4
          have h4b : b ^ 4 ≤ ρ₂ ^ 4 := pow_le_pow_left₀ hb1 hb_r 4
          have h31 : a ^ 3 * b ≤ ρ₂ ^ 4 := by
            calc a ^ 3 * b ≤ ρ₂ ^ 3 * ρ₂ := mul_le_mul (pow_le_pow_left₀ ha1 ha_r 3) hb_r hb1 (by positivity)
              _ = ρ₂ ^ 4 := by ring
          have h22 : a ^ 2 * b ^ 2 ≤ ρ₂ ^ 4 := by
            calc a ^ 2 * b ^ 2 ≤ ρ₂ ^ 2 * ρ₂ ^ 2 := mul_le_mul (pow_le_pow_left₀ ha1 ha_r 2) (pow_le_pow_left₀ hb1 hb_r 2) (by positivity) (by positivity)
              _ = ρ₂ ^ 4 := by ring
          have h13 : a * b ^ 3 ≤ ρ₂ ^ 4 := by
            calc a * b ^ 3 ≤ ρ₂ * ρ₂ ^ 3 := mul_le_mul ha_r (pow_le_pow_left₀ hb1 hb_r 3) (by positivity) hρ₂_pos.le
              _ = ρ₂ ^ 4 := by ring
          linarith only [h4a, h4b, h31, h22, h13]
        have hδ4 : p.2 ^ 4 ≤ 1 := pow_le_one₀ hδp.le (by linarith only [hδ_le, hρ₂_half])
        have hρ4 : ρ₂ ^ 4 ≤ ρ₂ := by
          simpa using pow_le_pow_of_le_one hρ₂_pos.le (by linarith only [hρ₂_half]) (by omega : 1 ≤ 4)
        rw [show p.2 ^ 4 * a ^ 5 - p.2 ^ 4 * b ^ 5 = p.2 ^ 4 * (a ^ 5 - b ^ 5) by ring, hfac,
          abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hδp.le 4),
          abs_of_nonneg (by positivity : 0 ≤ a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4)]
        calc p.2 ^ 4 * (|a - b| * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4))
            ≤ 1 * (|a - b| * (5 * ρ₂ ^ 4)) :=
              mul_le_mul hδ4 (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)) (by positivity) zero_le_one
          _ ≤ 5 * ρ₂ * |a - b| := by
              have := mul_le_mul_of_nonneg_right hρ4 (abs_nonneg (a - b)); linarith only [this]
      have htri := abs_add_le
        (I (n + 1) * |lyap.Cstar (I (n + 1), p)| - I n * |lyap.Cstar (I n, p)|)
        (p.2 ^ 4 * (I (n + 1)) ^ 5 - p.2 ^ 4 * (I n) ^ 5)
      dsimp only [B₀, L_B]
      have heq : I (n + 1) * |lyap.Cstar (I (n + 1), p)| + p.2 ^ 4 * (I (n + 1)) ^ 5 -
          (I n * |lyap.Cstar (I n, p)| + p.2 ^ 4 * (I n) ^ 5) =
          (I (n + 1) * |lyap.Cstar (I (n + 1), p)| - I n * |lyap.Cstar (I n, p)|) +
          (p.2 ^ 4 * (I (n + 1)) ^ 5 - p.2 ^ 4 * (I n) ^ 5) := by ring
      rw [heq]; linarith only [htri, h1, h2]
    have hI1 : I n ≤ 1 := by linarith only [hI_le n, hρ₂_half]
    have hsqI : Real.sqrt (I n) ≤ 1 := by simpa using Real.sqrt_le_sqrt hI1
    have hdI_bd : |I (n + 1) - I n| ≤ (C_Id + 1) * p.2 ^ 2 * (A₀ n + B₀ n) := by
      have h1 : |I (n + 1) - I n| ≤ p.2 ^ 2 * I n * |lyap.Cstar (I n, p)| +
          |I (n + 1) - I n - p.2 ^ 2 * I n * lyap.Cstar (I n, p)| := by
        have := abs_sub_le (I (n + 1) - I n) (p.2 ^ 2 * I n * lyap.Cstar (I n, p)) 0
        simp only [sub_zero, abs_mul, abs_of_nonneg (sq_nonneg p.2), abs_of_nonneg hI_nn] at this
        linarith only [this]
      rw [hIn_eq] at h1 ⊢
      have h5s : p.2 ^ 4 * (I n) ^ 5 * Real.sqrt (I n) ≤ p.2 ^ 4 * (I n) ^ 5 :=
        mul_le_of_le_one_right (by positivity) hsqI
      have hIA : I n * A₀ n ≤ A₀ n := mul_le_of_le_one_left (abs_nonneg _) hI1
      have hId' : |‖(lyap.nf.Q (u n, p)).1‖ ^ 2 - I n - p.2 ^ 2 * I n * lyap.Cstar (I n, p)| ≤
          C_Id * p.2 ^ 2 * (A₀ n + p.2 ^ 4 * (I n) ^ 5) :=
        hId.trans (mul_le_mul_of_nonneg_left (add_le_add hIA h5s) (by positivity))
      have hnn1 : 0 ≤ p.2 ^ 2 * A₀ n := by positivity
      have hnn2 : 0 ≤ C_Id * p.2 ^ 2 * (I n * |lyap.Cstar (I n, p)|) := by positivity
      have hnn3 : 0 ≤ p.2 ^ 2 * (p.2 ^ 4 * (I n) ^ 5) := by positivity
      dsimp only [A₀, B₀] at hId' hnn1 hnn2 hnn3 ⊢
      linarith only [h1, hId', hnn1, hnn2, hnn3]
    have hcoeff : L_B * ρ₂ * (C_Id + 1) ≤ α₁ := by
      have h1 : ρ₂ * (L_B * (C_Id + 1) + 1) ≤ α₁ :=
        (le_div_iff₀ (by positivity : 0 < L_B * (C_Id + 1) + 1)).mp hρ₂_α
      linarith only [h1, hρ₂_pos]
    calc |B₀ (n + 1) - B₀ n| ≤ L_B * ρ₂ * |I (n + 1) - I n| := hdB_I
      _ ≤ L_B * ρ₂ * ((C_Id + 1) * p.2 ^ 2 * (A₀ n + B₀ n)) :=
          mul_le_mul_of_nonneg_left hdI_bd (by positivity)
      _ = (L_B * ρ₂ * (C_Id + 1)) * (p.2 ^ 2 * (A₀ n + B₀ n)) := by ring
      _ ≤ α₁ * (p.2 ^ 2 * (A₀ n + B₀ n)) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = α₁ * p.2 ^ 2 * (A₀ n + B₀ n) := by ring

private lemma extrema_step3_incoming {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc}
    (nb : NFCountBounds lyap) {C_rel C_both D_sm ρ₂ ρ₃ s I_minus : ℝ} {p : CPar}
    (hCrel_pos : 0 < C_rel) (hCboth_eq : C_both = 32 * C_rel + 256 * |cf.cubic| * C_rel + 1)
    (hDsm_eq : D_sm = (nb.L_C1 + 3 * |cf.cubic|) * (1 + C_rel) + C_rel + 1)
    (hρ₃_pos : 0 < ρ₃) (hρ₃_le2 : ρ₃ ≤ ρ₂) (hρ₂_nb : ρ₂ ≤ nb.ρ) (hρ₃_one : ρ₃ ≤ 1)
    (hρ₃_D : ρ₃ ≤ 1 / (2 * D_sm)) (hρ₃_L : ρ₃ ≤ 1 / (96 * |cf.cubic| + 2))
    (hρ₃_C : ρ₃ ≤ 1 / (32 * C_rel + 2))
    (hδp : 0 < p.2) (hp_nb : ‖p‖ ≤ nb.ρ) (hδ_le : p.2 ≤ ρ₃) (hv_le : |p.1| ≤ ρ₃)
    (hs_pos : 0 < s) (hs_le : s ≤ ρ₃) (hIm_pos : 0 < I_minus) (hIm_le : I_minus ≤ ρ₃)
    (hCrel_Im : C_rel * I_minus ≤ 1 / 4)
    (hrm : |(s - I_minus) / (p.2 ^ 2 * I_minus) - lyap.Cstar (I_minus, p)| ≤
      C_rel * (I_minus * |lyap.Cstar (I_minus, p)| + p.2 ^ 4 * I_minus ^ 4 * Real.sqrt I_minus)) :
    |(s - I_minus) / (p.2 ^ 2 * I_minus) - lyap.Cstar (s, p)| ≤
      (1 / 4) * |lyap.Cstar (s, p)| + C_both * p.2 ^ 4 * s ^ 4 * Real.sqrt s := by
  have hL_C : 0 < nb.L_C1 := nb.hL_C1
  have hdiff_Im : |s - I_minus| ≤ p.2 ^ 2 * I_minus *
      ((1 + C_rel * I_minus) * |lyap.Cstar (I_minus, p)| + C_rel * p.2 ^ 4 * I_minus ^ 4 * Real.sqrt I_minus) := by
    have hden : 0 < p.2 ^ 2 * I_minus := mul_pos (sq_pos_of_pos hδp) hIm_pos
    have h1 : |(s - I_minus) / (p.2 ^ 2 * I_minus)| ≤
        |lyap.Cstar (I_minus, p)| +
        C_rel * (I_minus * |lyap.Cstar (I_minus, p)| + p.2 ^ 4 * I_minus ^ 4 * Real.sqrt I_minus) := by
      have := abs_sub_le ((s - I_minus) / (p.2 ^ 2 * I_minus)) (lyap.Cstar (I_minus, p)) 0
      simp only [sub_zero] at this; linarith only [this, hrm]
    rw [abs_div, abs_of_pos hden] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hden.le
    rw [mul_div_cancel₀ _ hden.ne'] at h2; linarith only [h2]
  have hCs_Im_bd : |lyap.Cstar (I_minus, p)| ≤ (nb.L_C1 + 3 * |cf.cubic|) * ρ₃ := by
    have h0 := nb.hCs_lip I_minus 0 p (by rw [abs_of_nonneg hIm_pos.le]; exact hIm_le.trans (hρ₃_le2.trans hρ₂_nb))
      (by simpa using nb.hρ.le) hp_nb
    rw [sub_zero, abs_of_nonneg hIm_pos.le] at h0
    have h1 := nb.hCs_zero_bd p hp_nb
    have htri := abs_sub_le (lyap.Cstar (I_minus, p)) (lyap.Cstar (0, p)) 0
    simp only [sub_zero] at htri
    have h2 := mul_le_mul_of_nonneg_left hIm_le (by positivity : 0 ≤ 3 * |cf.cubic|)
    have h3 := mul_le_mul_of_nonneg_left hv_le hL_C.le
    linarith only [htri, h0, h1, h2, h3]
  have hIm_cmp : I_minus ≤ 2 * s := by
    have hDsm_pos : 0 < D_sm := by rw [hDsm_eq]; positivity
    have h1 : |s - I_minus| ≤ (1 / 2) * I_minus := by
      have hδ2 : p.2 ^ 2 ≤ ρ₃ := by
        rw [sq]; exact (mul_le_of_le_one_left hδp.le (hδ_le.trans hρ₃_one)).trans hδ_le
      have hD1 : ρ₃ * D_sm ≤ 1 / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * D_sm)).mp hρ₃_D; linarith only [this]
      have hIm1 : I_minus ≤ 1 := hIm_le.trans hρ₃_one
      have hI4s : I_minus ^ 4 * Real.sqrt I_minus ≤ 1 :=
        mul_le_one₀ (pow_le_one₀ hIm_pos.le hIm1) (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hIm1)
      have hδ4 : p.2 ^ 4 ≤ 1 := pow_le_one₀ hδp.le (hδ_le.trans hρ₃_one)
      have hbr : (1 + C_rel * I_minus) * |lyap.Cstar (I_minus, p)| +
          C_rel * p.2 ^ 4 * I_minus ^ 4 * Real.sqrt I_minus ≤ D_sm := by
        have ht1 : (1 + C_rel * I_minus) * |lyap.Cstar (I_minus, p)| ≤
            (1 + C_rel) * (nb.L_C1 + 3 * |cf.cubic|) := by
          have hC1 : 1 + C_rel * I_minus ≤ 1 + C_rel := by
            linarith only [mul_le_of_le_one_right hCrel_pos.le hIm1]
          have hC2 : |lyap.Cstar (I_minus, p)| ≤ nb.L_C1 + 3 * |cf.cubic| :=
            hCs_Im_bd.trans (mul_le_of_le_one_right (by positivity) hρ₃_one)
          exact mul_le_mul hC1 hC2 (abs_nonneg _) (by positivity)
        have ht2 : C_rel * p.2 ^ 4 * I_minus ^ 4 * Real.sqrt I_minus ≤ C_rel := by
          calc C_rel * p.2 ^ 4 * I_minus ^ 4 * Real.sqrt I_minus
              = C_rel * (p.2 ^ 4 * (I_minus ^ 4 * Real.sqrt I_minus)) := by ring
            _ ≤ C_rel * (1 * 1) := mul_le_mul_of_nonneg_left
                (mul_le_mul hδ4 hI4s (by positivity) zero_le_one) hCrel_pos.le
            _ = C_rel := by ring
        rw [hDsm_eq]; linarith only [ht1, ht2]
      calc |s - I_minus| ≤ p.2 ^ 2 * I_minus * D_sm :=
            hdiff_Im.trans (mul_le_mul_of_nonneg_left hbr (by positivity))
        _ = (p.2 ^ 2 * D_sm) * I_minus := by ring
        _ ≤ (ρ₃ * D_sm) * I_minus := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hδ2 hDsm_pos.le) hIm_pos.le
        _ ≤ (1 / 2) * I_minus := mul_le_mul_of_nonneg_right hD1 hIm_pos.le
    linarith only [(abs_le.mp h1).1]
  have hI4s_cmp : I_minus ^ 4 * Real.sqrt I_minus ≤ 32 * s ^ 4 * Real.sqrt s := by
    have h4 : I_minus ^ 4 ≤ 16 * s ^ 4 := by
      calc I_minus ^ 4 ≤ (2 * s) ^ 4 := pow_le_pow_left₀ hIm_pos.le hIm_cmp 4
        _ = 16 * s ^ 4 := by ring
    have hsq : Real.sqrt I_minus ≤ 2 * Real.sqrt s := by
      have := Real.sqrt_le_sqrt (by linarith only [hIm_cmp, hs_pos] : I_minus ≤ 4 * s)
      rwa [show (4 : ℝ) * s = 2 ^ 2 * s by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
        Real.sqrt_sq (by norm_num)] at this
    calc I_minus ^ 4 * Real.sqrt I_minus
        ≤ (16 * s ^ 4) * (2 * Real.sqrt s) := mul_le_mul h4 hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 32 * s ^ 4 * Real.sqrt s := by ring
  have hCs_diff : |lyap.Cstar (I_minus, p) - lyap.Cstar (s, p)| ≤
      (1 / 8) * |lyap.Cstar (s, p)| + 192 * |cf.cubic| * C_rel * p.2 ^ 4 * s ^ 4 * Real.sqrt s := by
    have hlip := nb.hCs_lip I_minus s p
      (by rw [abs_of_nonneg hIm_pos.le]; exact hIm_le.trans (hρ₃_le2.trans hρ₂_nb))
      (by rw [abs_of_nonneg hs_pos.le]; exact hs_le.trans (hρ₃_le2.trans hρ₂_nb)) hp_nb
    rw [abs_sub_comm I_minus s] at hlip
    have hC_tri : |lyap.Cstar (I_minus, p)| ≤ |lyap.Cstar (s, p)| + |lyap.Cstar (I_minus, p) - lyap.Cstar (s, p)| := by
      have := abs_sub_le (lyap.Cstar (I_minus, p)) (lyap.Cstar (s, p)) 0
      simp only [sub_zero] at this; linarith only [this]
    have hδ2 : p.2 ^ 2 ≤ 1 := pow_le_one₀ hδp.le (hδ_le.trans hρ₃_one)
    have hδI : p.2 ^ 2 * I_minus ≤ 1 := mul_le_one₀ hδ2 hIm_pos.le (hIm_le.trans hρ₃_one)
    have h6_sm : 6 * |cf.cubic| * (p.2 ^ 2 * I_minus) ≤ 1 / 16 := by
      have h1 : ρ₃ * (96 * |cf.cubic| + 2) ≤ 1 :=
        (le_div_iff₀ (by positivity : 0 < 96 * |cf.cubic| + 2)).mp hρ₃_L
      have h2 : p.2 ^ 2 * I_minus ≤ ρ₃ :=
        (mul_le_of_le_one_left hIm_pos.le hδ2).trans hIm_le
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6 * |cf.cubic|)
      ring_nf at h1 h3 hρ₃_pos ⊢
      linarith only [h1, h3, hρ₃_pos]
    have hstep : |lyap.Cstar (I_minus, p) - lyap.Cstar (s, p)| ≤
        6 * |cf.cubic| * (p.2 ^ 2 * I_minus) * (|lyap.Cstar (s, p)| + |lyap.Cstar (I_minus, p) - lyap.Cstar (s, p)|) +
        3 * |cf.cubic| * (p.2 ^ 2 * I_minus) * (C_rel * p.2 ^ 4 * I_minus ^ 4 * Real.sqrt I_minus) := by
      have h1 : (1 + C_rel * I_minus) * |lyap.Cstar (I_minus, p)| ≤
          2 * (|lyap.Cstar (s, p)| + |lyap.Cstar (I_minus, p) - lyap.Cstar (s, p)|) :=
        mul_le_mul (by linarith only [hCrel_Im]) hC_tri (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left (hdiff_Im.trans (mul_le_mul_of_nonneg_left
        (add_le_add_left h1 _) (by positivity))) (by positivity : 0 ≤ 3 * |cf.cubic|)
      linarith only [hlip, h2]
    have hsub1 : (1 - 1 / 16) * |lyap.Cstar (I_minus, p) - lyap.Cstar (s, p)| ≤
        (1 / 16) * |lyap.Cstar (s, p)| + 96 * |cf.cubic| * C_rel * p.2 ^ 4 * s ^ 4 * Real.sqrt s := by
      have ht1 := mul_le_mul_of_nonneg_right h6_sm (add_nonneg (abs_nonneg (lyap.Cstar (s, p)))
        (abs_nonneg (lyap.Cstar (I_minus, p) - lyap.Cstar (s, p))))
      have ht2 : 3 * |cf.cubic| * (p.2 ^ 2 * I_minus) * (C_rel * p.2 ^ 4 * I_minus ^ 4 * Real.sqrt I_minus) ≤
          96 * |cf.cubic| * C_rel * p.2 ^ 4 * s ^ 4 * Real.sqrt s := by
        have ha : 3 * |cf.cubic| * (p.2 ^ 2 * I_minus) ≤ 3 * |cf.cubic| :=
          mul_le_of_le_one_right (by positivity) hδI
        have hb : C_rel * p.2 ^ 4 * (I_minus ^ 4 * Real.sqrt I_minus) ≤
            C_rel * p.2 ^ 4 * (32 * s ^ 4 * Real.sqrt s) :=
          mul_le_mul_of_nonneg_left hI4s_cmp (by positivity)
        calc 3 * |cf.cubic| * (p.2 ^ 2 * I_minus) * (C_rel * p.2 ^ 4 * I_minus ^ 4 * Real.sqrt I_minus)
            = (3 * |cf.cubic| * (p.2 ^ 2 * I_minus)) * (C_rel * p.2 ^ 4 * (I_minus ^ 4 * Real.sqrt I_minus)) := by ring
          _ ≤ (3 * |cf.cubic|) * (C_rel * p.2 ^ 4 * (32 * s ^ 4 * Real.sqrt s)) :=
              mul_le_mul ha hb (by positivity) (by positivity)
          _ = 96 * |cf.cubic| * C_rel * p.2 ^ 4 * s ^ 4 * Real.sqrt s := by ring
      linarith only [hstep, ht1, ht2]
    have hnn1 : 0 ≤ |lyap.Cstar (s, p)| := abs_nonneg _
    have hnn2 : 0 ≤ |cf.cubic| * C_rel * p.2 ^ 4 * s ^ 4 * Real.sqrt s := by positivity
    ring_nf at hsub1 hnn1 hnn2 ⊢
    linarith only [hsub1, hnn1, hnn2]
  have hC_Im_le : |lyap.Cstar (I_minus, p)| ≤ (9 / 8) * |lyap.Cstar (s, p)| +
      192 * |cf.cubic| * C_rel * p.2 ^ 4 * s ^ 4 * Real.sqrt s := by
    have := abs_sub_le (lyap.Cstar (I_minus, p)) (lyap.Cstar (s, p)) 0
    simp only [sub_zero] at this; linarith only [this, hCs_diff]
  have htri := abs_sub_le ((s - I_minus) / (p.2 ^ 2 * I_minus)) (lyap.Cstar (I_minus, p)) (lyap.Cstar (s, p))
  have hCrel_Im8 : C_rel * I_minus * (9 / 8) ≤ 1 / 8 := by
    have h1 : ρ₃ * (32 * C_rel + 2) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 32 * C_rel + 2)).mp hρ₃_C
    have h2 : C_rel * I_minus ≤ C_rel * ρ₃ := mul_le_mul_of_nonneg_left hIm_le hCrel_pos.le
    linarith only [h1, h2, hρ₃_pos]
  have h1 : C_rel * I_minus * |lyap.Cstar (I_minus, p)| ≤
      (1 / 8) * |lyap.Cstar (s, p)| + 48 * |cf.cubic| * C_rel * p.2 ^ 4 * s ^ 4 * Real.sqrt s := by
    have hm1 := mul_le_mul_of_nonneg_left hC_Im_le (mul_nonneg hCrel_pos.le hIm_pos.le)
    have hm2 := mul_le_mul_of_nonneg_right hCrel_Im8 (abs_nonneg (lyap.Cstar (s, p)))
    have hm3 := mul_le_mul_of_nonneg_right hCrel_Im
      (show 0 ≤ 192 * |cf.cubic| * C_rel * p.2 ^ 4 * s ^ 4 * Real.sqrt s by positivity)
    linarith only [hm1, hm2, hm3]
  have h2 : C_rel * (p.2 ^ 4 * (I_minus ^ 4 * Real.sqrt I_minus)) ≤
      32 * C_rel * p.2 ^ 4 * s ^ 4 * Real.sqrt s := by
    have hm := mul_le_mul_of_nonneg_left hI4s_cmp (mul_nonneg hCrel_pos.le (pow_nonneg hδp.le 4))
    linarith only [hm]
  have hnn_p : 0 ≤ p.2 ^ 4 * s ^ 4 * Real.sqrt s := by positivity
  have hnn_c : 0 ≤ |cf.cubic| * C_rel * (p.2 ^ 4 * s ^ 4 * Real.sqrt s) := by positivity
  calc |(s - I_minus) / (p.2 ^ 2 * I_minus) - lyap.Cstar (s, p)|
      ≤ |(s - I_minus) / (p.2 ^ 2 * I_minus) - lyap.Cstar (I_minus, p)| +
        |lyap.Cstar (I_minus, p) - lyap.Cstar (s, p)| := htri
    _ ≤ (C_rel * I_minus * |lyap.Cstar (I_minus, p)| +
         C_rel * (p.2 ^ 4 * (I_minus ^ 4 * Real.sqrt I_minus))) +
        |lyap.Cstar (I_minus, p) - lyap.Cstar (s, p)| := by linarith only [hrm]
    _ ≤ ((1 / 8) * |lyap.Cstar (s, p)| + 48 * |cf.cubic| * C_rel * p.2 ^ 4 * s ^ 4 * Real.sqrt s +
         32 * C_rel * p.2 ^ 4 * s ^ 4 * Real.sqrt s) +
        ((1 / 8) * |lyap.Cstar (s, p)| + 192 * |cf.cubic| * C_rel * p.2 ^ 4 * s ^ 4 * Real.sqrt s) := by
          linarith only [h1, h2, hCs_diff]
    _ = (1 / 4) * |lyap.Cstar (s, p)| +
        (32 * C_rel + 240 * |cf.cubic| * C_rel) * (p.2 ^ 4 * s ^ 4 * Real.sqrt s) := by ring
    _ ≤ (1 / 4) * |lyap.Cstar (s, p)| + C_both * p.2 ^ 4 * s ^ 4 * Real.sqrt s := by
        rw [hCboth_eq]; linarith only [hnn_p, hnn_c]

private theorem extrema_step3 {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc}
    (nb : NFCountBounds lyap) {K₁ K₂ C_Id ρ₂ : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hCId : 0 < C_Id)
    (hρ₂ : 0 < ρ₂) (hρ₂_nb : ρ₂ ≤ nb.ρ) (hρ₂_half : ρ₂ ≤ 1 / 2)
    (hstep1 : ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ ρ₂ →
      ∀ (H : Set CState), H ⊆ Metric.closedBall 0 ρ₂ →
        (fun u => lyap.nf.Q (u, p)) '' H = H →
        ∀ u ∈ H, |u.2| ≤ K₁ * ‖u.1‖ ^ 2)
    (hstep2 : ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ ρ₂ →
      ∀ (H : Set CState), H ⊆ Metric.closedBall 0 ρ₂ →
        (fun u => lyap.nf.Q (u, p)) '' H = H →
        ∀ u ∈ H,
          let I := ‖u.1‖ ^ 2
          let I' := ‖(lyap.nf.Q (u, p)).1‖ ^ 2
          |I' - I - p.2 ^ 2 * I * lyap.Cstar (I, p)| ≤
            C_Id * p.2 ^ 2 * (I * |u.2 - lyap.ψ (I, p)| + p.2 ^ 4 * I ^ 5 * Real.sqrt I) ∧
          |u.2 - lyap.ψ (I, p)| ≤ K₂ * (I * |lyap.Cstar (I, p)| + p.2 ^ 4 * I ^ 5)) :
    ∃ (C_ext ρ₃ : ℝ), 0 < C_ext ∧ 0 < ρ₃ ∧ ρ₃ ≤ ρ₂ ∧
      ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ ρ₃ →
      ∀ (H : Set CState), H ⊆ Metric.closedBall 0 ρ₃ →
        (fun u => lyap.nf.Q (u, p)) '' H = H →
        ∀ u ∈ H, 0 < ‖u.1‖ ^ 2 →
          ((∀ w ∈ H, ‖u.1‖ ^ 2 ≤ ‖w.1‖ ^ 2) ∨ (∀ w ∈ H, ‖w.1‖ ^ 2 ≤ ‖u.1‖ ^ 2)) →
          |lyap.Cstar (‖u.1‖ ^ 2, p)| ≤ C_ext * p.2 ^ 4 * (‖u.1‖ ^ 2) ^ 4 * Real.sqrt (‖u.1‖ ^ 2) := by
  have hL_C : 0 < nb.L_C1 := nb.hL_C1
  let C_rel : ℝ := C_Id * (K₂ + 1)
  have hCrel_pos : 0 < C_rel := by positivity
  let C_both : ℝ := 32 * C_rel + 256 * |cf.cubic| * C_rel + 1
  have hCboth_pos : 0 < C_both := by positivity
  let C_ext : ℝ := (4 / 3) * C_both
  let D_sm : ℝ := (nb.L_C1 + 3 * |cf.cubic|) * (1 + C_rel) + C_rel + 1
  obtain ⟨ρ₃, hρ₃_pos, hρ₃_le2, hρ₃_D, hρ₃_L, hρ₃_C⟩ :
      ∃ ρ₃ : ℝ, 0 < ρ₃ ∧ ρ₃ ≤ ρ₂ ∧
        ρ₃ ≤ 1 / (2 * D_sm) ∧
        ρ₃ ≤ 1 / (96 * |cf.cubic| + 2) ∧
        ρ₃ ≤ 1 / (32 * C_rel + 2) :=
    ⟨min ρ₂ (min (1 / (2 * D_sm)) (min (1 / (96 * |cf.cubic| + 2)) (1 / (32 * C_rel + 2)))),
     lt_min hρ₂ (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
     min_le_left _ _,
     (min_le_right _ _).trans (min_le_left _ _),
     (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
     (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hρ₃_one : ρ₃ ≤ 1 := by linarith [hρ₃_le2, hρ₂_half]
  refine ⟨C_ext, ρ₃, by positivity, hρ₃_pos, hρ₃_le2, fun p hδp hp H hH_sub hH_img u hu hs_pos hopt => ?_⟩
  have hp2 : ‖p‖ ≤ ρ₂ := hp.trans hρ₃_le2
  have hp_nb : ‖p‖ ≤ nb.ρ := hp2.trans hρ₂_nb
  have hH2 : H ⊆ Metric.closedBall 0 ρ₂ := hH_sub.trans (Metric.closedBall_subset_closedBall hρ₃_le2)
  have hδ_le : p.2 ≤ ρ₃ := by
    have := (le_max_right |p.1| |p.2|).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using hp)
    rwa [abs_of_pos hδp] at this
  have hv_le : |p.1| ≤ ρ₃ :=
    (le_max_left |p.1| |p.2|).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using hp)
  have hI_le : ∀ w ∈ H, ‖w.1‖ ^ 2 ≤ ρ₃ := fun w hw => by
    have hw_n : ‖w‖ ≤ ρ₃ := mem_closedBall_zero_iff.mp (hH_sub hw)
    have h : ‖w.1‖ ≤ ρ₃ := (le_max_left _ _).trans (by rw [← Prod.norm_def]; exact hw_n)
    nlinarith [norm_nonneg w.1, hρ₃_one]
  -- `eq:radialrelative`
  have hrel : ∀ w ∈ H, 0 < ‖w.1‖ ^ 2 →
      let I := ‖w.1‖ ^ 2
      let I' := ‖(lyap.nf.Q (w, p)).1‖ ^ 2
      |(I' - I) / (p.2 ^ 2 * I) - lyap.Cstar (I, p)| ≤
        C_rel * (I * |lyap.Cstar (I, p)| + p.2 ^ 4 * I ^ 4 * Real.sqrt I) := by
    intro w hw hIw
    dsimp only
    let I := ‖w.1‖ ^ 2
    let I' := ‖(lyap.nf.Q (w, p)).1‖ ^ 2
    have ⟨hId, hsl⟩ := hstep2 p hδp hp2 H hH2 hH_img w hw
    have hI1 : I ≤ 1 := by linarith [hI_le w hw, hρ₃_one]
    have hI_sq : I ≤ Real.sqrt I := by
      have : I ^ 2 ≤ (Real.sqrt I) ^ 2 := by rw [Real.sq_sqrt hIw.le]; nlinarith
      nlinarith [Real.sqrt_nonneg I]
    have hden : 0 < p.2 ^ 2 * I := mul_pos (sq_pos_of_pos hδp) hIw
    have hnum : |I' - I - p.2 ^ 2 * I * lyap.Cstar (I, p)| ≤
        p.2 ^ 2 * I * (C_rel * (I * |lyap.Cstar (I, p)| + p.2 ^ 4 * I ^ 4 * Real.sqrt I)) := by
      have hsub : I * |w.2 - lyap.ψ (I, p)| + p.2 ^ 4 * I ^ 5 * Real.sqrt I ≤
          (K₂ + 1) * I * (I * |lyap.Cstar (I, p)| + p.2 ^ 4 * I ^ 4 * Real.sqrt I) := by
        have h1 : I * |w.2 - lyap.ψ (I, p)| ≤ K₂ * I * (I * |lyap.Cstar (I, p)| + p.2 ^ 4 * I ^ 5) := by
          nlinarith [hsl, hIw]
        have h2 : I ^ 5 ≤ I ^ 4 * Real.sqrt I := by
          calc I ^ 5 = I ^ 4 * I := by ring
            _ ≤ I ^ 4 * Real.sqrt I := mul_le_mul_of_nonneg_left hI_sq (by positivity)
        have h3 : I ^ 5 * Real.sqrt I = I * (I ^ 4 * Real.sqrt I) := by ring
        calc I * |w.2 - lyap.ψ (I, p)| + p.2 ^ 4 * I ^ 5 * Real.sqrt I
            ≤ K₂ * I * (I * |lyap.Cstar (I, p)| + p.2 ^ 4 * I ^ 4 * Real.sqrt I) +
              I * (p.2 ^ 4 * I ^ 4 * Real.sqrt I) := by
              have h1' : K₂ * I * (I * |lyap.Cstar (I, p)| + p.2 ^ 4 * I ^ 5) ≤
                  K₂ * I * (I * |lyap.Cstar (I, p)| + p.2 ^ 4 * I ^ 4 * Real.sqrt I) := by
                have h2' : p.2 ^ 4 * I ^ 5 ≤ p.2 ^ 4 * I ^ 4 * Real.sqrt I := by
                  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ p.2 ^ 4 by positivity); linarith
                exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK₂.le hIw.le)
              have h3' : p.2 ^ 4 * I ^ 5 * Real.sqrt I = I * (p.2 ^ 4 * I ^ 4 * Real.sqrt I) := by ring
              linarith
          _ ≤ (K₂ + 1) * I * (I * |lyap.Cstar (I, p)| + p.2 ^ 4 * I ^ 4 * Real.sqrt I) := by
              have : 0 ≤ I * (I * |lyap.Cstar (I, p)|) := mul_nonneg hIw.le (mul_nonneg hIw.le (abs_nonneg _))
              linarith
      calc |I' - I - p.2 ^ 2 * I * lyap.Cstar (I, p)|
          ≤ C_Id * p.2 ^ 2 * (I * |w.2 - lyap.ψ (I, p)| + p.2 ^ 4 * I ^ 5 * Real.sqrt I) := hId
        _ ≤ C_Id * p.2 ^ 2 * ((K₂ + 1) * I * (I * |lyap.Cstar (I, p)| + p.2 ^ 4 * I ^ 4 * Real.sqrt I)) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = p.2 ^ 2 * I * (C_rel * (I * |lyap.Cstar (I, p)| + p.2 ^ 4 * I ^ 4 * Real.sqrt I)) := by
            dsimp only [C_rel]; ring
    have hdiv := div_le_div_of_nonneg_right hnum hden.le
    rw [mul_div_cancel_left₀ _ hden.ne'] at hdiv
    have hrew : (I' - I) / (p.2 ^ 2 * I) - lyap.Cstar (I, p) =
        (I' - I - p.2 ^ 2 * I * lyap.Cstar (I, p)) / (p.2 ^ 2 * I) := by
      have hδne : p.2 ≠ 0 := hδp.ne'
      have hIne : I ≠ 0 := hIw.ne'
      field_simp [hδne, hIne]
    rw [hrew, abs_div, abs_of_pos hden]
    exact hdiv
  let s := ‖u.1‖ ^ 2
  let I_plus := ‖(lyap.nf.Q (u, p)).1‖ ^ 2
  have hu_plus : lyap.nf.Q (u, p) ∈ H := hH_img ▸ ⟨u, hu, rfl⟩
  have hpre : u ∈ (fun w => lyap.nf.Q (w, p)) '' H := hH_img.symm ▸ hu
  obtain ⟨u_minus, hu_minus, hQ_minus⟩ := hpre
  let I_minus := ‖u_minus.1‖ ^ 2
  have hIm_pos : 0 < I_minus := by
    by_contra hle; push Not at hle
    have h0 : I_minus = 0 := le_antisymm hle (sq_nonneg _)
    have hw0 : u_minus.1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u_minus.1])
    have hz0 : u_minus.2 = 0 := by
      have := hstep1 p hδp hp2 H hH2 hH_img u_minus hu_minus
      rw [show ‖u_minus.1‖ ^ 2 = 0 from h0, mul_zero] at this
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    have hum0 : u_minus = 0 := Prod.ext hw0 hz0
    have hQ0 : lyap.nf.Q (0, p) = 0 := nb.hQ_zero p hp_nb
    have : u = 0 := by rw [← hQ_minus]; change lyap.nf.Q (u_minus, p) = 0; rw [hum0, hQ0]
    rw [this] at hs_pos; simp at hs_pos
  have hs_le : s ≤ ρ₃ := hI_le u hu
  have hIm_le : I_minus ≤ ρ₃ := hI_le u_minus hu_minus
  have hCrel_s : C_rel * s ≤ 1 / 4 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 32 * C_rel + 2)).mp hρ₃_C
    calc C_rel * s ≤ C_rel * ρ₃ := mul_le_mul_of_nonneg_left hs_le hCrel_pos.le
      _ ≤ 1 / 4 := by linarith
  have hCrel_Im : C_rel * I_minus ≤ 1 / 4 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 32 * C_rel + 2)).mp hρ₃_C
    calc C_rel * I_minus ≤ C_rel * ρ₃ := mul_le_mul_of_nonneg_left hIm_le hCrel_pos.le
      _ ≤ 1 / 4 := by linarith
  have hbound_plus : |(I_plus - s) / (p.2 ^ 2 * s) - lyap.Cstar (s, p)| ≤
      (1 / 4) * |lyap.Cstar (s, p)| + C_both * p.2 ^ 4 * s ^ 4 * Real.sqrt s := by
    have h := hrel u hu hs_pos
    have h1 : C_rel * s * |lyap.Cstar (s, p)| ≤ (1 / 4) * |lyap.Cstar (s, p)| :=
      mul_le_mul_of_nonneg_right hCrel_s (abs_nonneg _)
    have h2 : C_rel * (p.2 ^ 4 * s ^ 4 * Real.sqrt s) ≤ C_both * p.2 ^ 4 * s ^ 4 * Real.sqrt s := by
      have hcb : C_rel ≤ C_both := by dsimp only [C_both]; linarith [show 0 ≤ |cf.cubic| * C_rel by positivity]
      have := mul_le_mul_of_nonneg_right hcb (show 0 ≤ p.2 ^ 4 * s ^ 4 * Real.sqrt s by positivity)
      linarith
    linarith [h, h1, h2]
  have hbound_minus : |(s - I_minus) / (p.2 ^ 2 * I_minus) - lyap.Cstar (s, p)| ≤
      (1 / 4) * |lyap.Cstar (s, p)| + C_both * p.2 ^ 4 * s ^ 4 * Real.sqrt s := by
    have hrm := hrel u_minus hu_minus hIm_pos
    dsimp only at hrm
    have hQm_I : ‖(lyap.nf.Q (u_minus, p)).1‖ ^ 2 = s := by
      dsimp only [s]; rw [show lyap.nf.Q (u_minus, p) = u from hQ_minus]
    rw [hQm_I] at hrm
    exact extrema_step3_incoming nb hCrel_pos rfl rfl hρ₃_pos hρ₃_le2 hρ₂_nb hρ₃_one
      hρ₃_D hρ₃_L hρ₃_C hδp hp_nb hδ_le hv_le hs_pos hs_le hIm_pos hIm_le hCrel_Im hrm
  rcases hopt with hmin | hmax
  · have h1 : 0 ≤ (I_plus - s) / (p.2 ^ 2 * s) :=
      div_nonneg (sub_nonneg.mpr (hmin _ hu_plus)) (mul_pos (sq_pos_of_pos hδp) hs_pos).le
    have h2 : (s - I_minus) / (p.2 ^ 2 * I_minus) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmin _ hu_minus))
        (mul_pos (sq_pos_of_pos hδp) hIm_pos).le
    have hb1 := (abs_le.mp hbound_plus).2
    have hb2 := (abs_le.mp hbound_minus).1
    have hC_abs : |lyap.Cstar (s, p)| ≤ (1 / 4) * |lyap.Cstar (s, p)| + C_both * p.2 ^ 4 * s ^ 4 * Real.sqrt s :=
      abs_le.mpr ⟨by linarith only [h1, hb1], by linarith only [h2, hb2]⟩
    dsimp only [C_ext]; linarith only [hC_abs]
  · have h1 : (I_plus - s) / (p.2 ^ 2 * s) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax _ hu_plus))
        (mul_pos (sq_pos_of_pos hδp) hs_pos).le
    have h2 : 0 ≤ (s - I_minus) / (p.2 ^ 2 * I_minus) :=
      div_nonneg (sub_nonneg.mpr (hmax _ hu_minus)) (mul_pos (sq_pos_of_pos hδp) hIm_pos).le
    have hb1 := (abs_le.mp hbound_plus).1
    have hb2 := (abs_le.mp hbound_minus).2
    have hC_abs : |lyap.Cstar (s, p)| ≤ (1 / 4) * |lyap.Cstar (s, p)| + C_both * p.2 ^ 4 * s ^ 4 * Real.sqrt s :=
      abs_le.mpr ⟨by linarith only [h2, hb2], by linarith only [h1, hb1]⟩
    dsimp only [C_ext]; linarith only [hC_abs]

/-! ### Section 5: Exact local count on box (2.15) -/

/-- Exact local count of embedded `C¹` invariant two-tori in the fixed flow tube whose
entire section lies in count box (2.15), restricted to the narrow parameter band
`0 < ε < ε₁`, `|μ - μ_*(ε)| < c₁ ε`: exactly one when `ρ L (μ - μ_*(ε)) < 0` (wedge (2.14))
and none when `ρ L (μ - μ_*(ε)) ≥ 0` (including along the critical curve `μ = μ_*(ε)`). -/
structure LocalCountData {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    (red : Reduction ret.K m cf branch rate) (hc : Critical (logPair ret.K branch rate) crit)
    (lyap : LyapunovData hyp ret red hc)
    (wt : WedgeTorusData hyp ret red hc lyap) where
  r₀ : ℝ
  ε₁ : ℝ
  c₁ : ℝ
  hr₀ : 0 < r₀
  hε₁ : 0 < ε₁
  hc₁ : 0 < c₁
  hε₁_le : ε₁ ≤ wt.ε₀
  hc₁_le : c₁ ≤ wt.c₀
  torus_in_box : ∀ par, InWedge crit cf ε₁ c₁ par →
    traceSet chart par wt.rad (wt.torus par) ⊆ CountBox branch r₀ par
  unique_in_wedge : ∀ par, InWedge crit cf ε₁ c₁ par →
    ∀ T : Set State, IsEmbeddedTorus 1 T → Invariant sys par T → T ⊆ wt.region →
      traceSet chart par wt.rad T ⊆ CountBox branch r₀ par → T = wt.torus par
  none_outside_wedge : ∀ par, 0 < par.2 → par.2 < ε₁ → |par.1 - crit par.2| < c₁ * par.2 →
    0 ≤ cf.rho * cf.cubic * (par.1 - crit par.2) →
    ∀ T : Set State, IsEmbeddedTorus 1 T → Invariant sys par T → T ⊆ wt.region →
      traceSet chart par wt.rad T ⊆ CountBox branch r₀ par → False

theorem LocalCountData.existsUnique_in_wedge {sys : System} {cyc : Cycle sys} {chart : Chart}
    {raw : Raw} {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ}
    {crit : ℝ → ℝ} {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} {wt : WedgeTorusData hyp ret red hc lyap}
    (lc : LocalCountData hyp ret red hc lyap wt) {par : Params} (hw : InWedge crit cf lc.ε₁ lc.c₁ par) :
    ∃! T : Set State, IsEmbeddedTorus 1 T ∧ Invariant sys par T ∧ T ⊆ wt.region ∧
      traceSet chart par wt.rad T ⊆ CountBox branch lc.r₀ par := by
  have hw0 : InWedge crit cf wt.ε₀ wt.c₀ par :=
    ⟨hw.1, hw.2.1.trans_le lc.hε₁_le, hw.2.2.1,
     hw.2.2.2.1.trans_le (mul_le_mul_of_nonneg_right lc.hc₁_le hw.1.le), hw.2.2.2.2⟩
  refine ⟨wt.torus par, ⟨?_, wt.torus_invariant par hw0, wt.torus_in_tube par hw0,
    lc.torus_in_box par hw⟩, fun T hT => lc.unique_in_wedge par hw T hT.1 hT.2.1 hT.2.2.1 hT.2.2.2⟩
  rw [wt.torus_def par]
  exact ⟨wt.torusParam par, (wt.torus_embedded par hw0).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2), rfl⟩

/-- Pull back a candidate embedded `C¹` invariant two-torus whose section stays in `CountBox`,
excluding the fixed point and returning `lem:extrema` at both extrema of `I = ‖w‖²`. -/
private theorem candidate_torus_extrema {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc} (wt : WedgeTorusData hyp ret red hc lyap)
    (nb : NFCountBounds lyap) {K₁ ρ₁ ρ₃ ρ_Q r_sec r₀ C_ext : ℝ} {par : Params} {T : Set State}
    (hρ₃_le1 : ρ₃ ≤ ρ₁) (hρ₃_nb : ρ₃ ≤ nb.ρ)
    (hδp : 0 < (unscalePar crit par).2) (hεp : 0 < par.2)
    (hp_ρ3 : ‖unscalePar crit par‖ ≤ ρ₃)
    (hpar_wt : ‖par‖ ≤ wt.r_par) (_hpar_sec : ‖par‖ ≤ r_sec)
    (hbranch_sec : ‖branch par‖ < r_sec) (hbranch_rad : ‖branch par‖ < wt.rad)
    (hT_emb : IsEmbeddedTorus 1 T) (hT_inv : Invariant sys par T) (hT_sub : T ⊆ wt.region)
    (hT_box : traceSet chart par wt.rad T ⊆ CountBox branch r₀ par)
    (hsec_fix : step ret.K par (branch par) = branch par)
    (hsec_at : ∀ q : Sect, ‖q‖ ≤ r_sec →
      ContDiffAt ℝ 1 chart.cut (chart.embed (par.1, q)) ∧
      ContDiffAt ℝ 1 (fun st => chart.read (par.1, st)) (chart.embed (par.1, q)) ∧
      ContDiffAt ℝ 1 (fun q' => chart.embed (par.1, q')) q ∧
      (∀ᶠ q' in 𝓝 q, chart.read (par.1, chart.embed (par.1, q')) = q') ∧
      (∀ᶠ st in 𝓝 (chart.embed (par.1, q)),
        chart.cut st = 0 → chart.embed (par.1, chart.read (par.1, st)) = st) ∧
      (∀ᶠ q' in 𝓝 q, chart.cut (chart.embed (par.1, q')) = 0) ∧
      fderiv ℝ chart.cut (chart.embed (par.1, q)) (sys.speed (par, chart.embed (par.1, q))) ≠ 0 ∧
      ContDiffAt ℝ 1 (step ret.K par) q ∧
      (∀ states, Invariant sys par states →
        (chart.embed (par.1, q) ∈ states ↔ chart.embed (par.1, step ret.K par q) ∈ states)))
    (hpull : ∀ x ∈ CountBox branch r₀ par,
      ‖invToSectOf lyap.nf (unscalePar crit par) x‖ ≤ min ρ₃ (min ρ_Q nb.ρ) ∧
      lyap.nf.toSect (invToSectOf lyap.nf (unscalePar crit par) x, unscalePar crit par) = x)
    (hQ_maps : ∀ u : CState, ‖u‖ ≤ ρ_Q → ‖unscalePar crit par‖ ≤ ρ_Q → ‖lyap.nf.Q (u, unscalePar crit par)‖ ≤ nb.ρ)
    (hp_Q : ‖unscalePar crit par‖ ≤ ρ_Q)
    (hstep1 : ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ ρ₁ →
      ∀ (H : Set CState), H ⊆ Metric.closedBall 0 ρ₁ →
        (fun u => lyap.nf.Q (u, p)) '' H = H →
        ∀ u ∈ H, |u.2| ≤ K₁ * ‖u.1‖ ^ 2)
    (hstep3 : ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ ρ₃ →
      ∀ (H : Set CState), H ⊆ Metric.closedBall 0 ρ₃ →
        (fun u => lyap.nf.Q (u, p)) '' H = H →
        ∀ u ∈ H, 0 < ‖u.1‖ ^ 2 →
          ((∀ w ∈ H, ‖u.1‖ ^ 2 ≤ ‖w.1‖ ^ 2) ∨ (∀ w ∈ H, ‖w.1‖ ^ 2 ≤ ‖u.1‖ ^ 2)) →
          |lyap.Cstar (‖u.1‖ ^ 2, p)| ≤ C_ext * p.2 ^ 4 * (‖u.1‖ ^ 2) ^ 4 * Real.sqrt (‖u.1‖ ^ 2)) :
    let p := unscalePar crit par
    let hits := traceSet chart par wt.rad T
    let H := invToSectOf lyap.nf p '' hits
    IsCompact hits ∧ hits.Nonempty ∧ step ret.K par '' hits = hits ∧
    Covers (sys := sys) chart par wt.rad T ∧
    IsCompact H ∧ H.Nonempty ∧ H ⊆ Metric.closedBall 0 ρ₃ ∧
    (fun u => lyap.nf.Q (u, p)) '' H = H ∧
    (∀ u ∈ H, 0 < ‖u.1‖ ^ 2) ∧
    (∃ u_min ∈ H, ∃ u_max ∈ H,
      (∀ u ∈ H, ‖u_min.1‖ ^ 2 ≤ ‖u.1‖ ^ 2 ∧ ‖u.1‖ ^ 2 ≤ ‖u_max.1‖ ^ 2) ∧
      |lyap.Cstar (‖u_min.1‖ ^ 2, p)| ≤ C_ext * p.2 ^ 4 * (‖u_min.1‖ ^ 2) ^ 4 * Real.sqrt (‖u_min.1‖ ^ 2) ∧
      |lyap.Cstar (‖u_max.1‖ ^ 2, p)| ≤ C_ext * p.2 ^ 4 * (‖u_max.1‖ ^ 2) ^ 4 * Real.sqrt (‖u_max.1‖ ^ 2)) := by
  let p := unscalePar crit par
  have hsc_eq : scaledPar crit p.1 p.2 = par := scaledPar_unscalePar hεp
  have hp_nb : ‖p‖ ≤ nb.ρ := hp_ρ3.trans hρ₃_nb
  have hp_1 : ‖p‖ ≤ ρ₁ := hp_ρ3.trans hρ₃_le1
  have ⟨hhits_c, hhits_ne, hhits_img, hcov⟩ := wt.htrace par hpar_wt T hT_sub hT_emb.isCompact hT_emb.nonempty hT_inv
  let hits := traceSet chart par wt.rad T
  let H : Set CState := invToSectOf lyap.nf p '' hits
  have hH_sub_min : H ⊆ Metric.closedBall 0 (min ρ₃ (min ρ_Q nb.ρ)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hpull x (hT_box hx)).1
  have hH_sub : H ⊆ Metric.closedBall 0 ρ₃ :=
    hH_sub_min.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))
  have hH_ne : H.Nonempty := hhits_ne.image _
  have hH_cont : ContinuousOn (invToSectOf lyap.nf p) hits := fun x hx => by
    have ⟨hn, hts⟩ := hpull x (hT_box hx)
    have hcd := nb.hinv_cd (invToSectOf lyap.nf p x) p hδp
      (hn.trans ((min_le_right _ _).trans (min_le_right _ _))) hp_nb
    rw [hts] at hcd
    exact hcd.continuousAt.continuousWithinAt
  have hH_comp : IsCompact H := hhits_c.image_of_continuousOn hH_cont
  have hH_img : (fun u => lyap.nf.Q (u, p)) '' H = H := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      let u := invToSectOf lyap.nf p x
      have ⟨hu_m, hu_ts⟩ := hpull x (hT_box hx)
      have hu_nb : ‖u‖ ≤ nb.ρ := hu_m.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hu_Q : ‖u‖ ≤ ρ_Q := hu_m.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hconj := nb.hconj u p hδp hu_nb hp_nb
      rw [hu_ts, hsc_eq] at hconj
      have hQu_nb : ‖lyap.nf.Q (u, p)‖ ≤ nb.ρ := hQ_maps u hu_Q hp_Q
      have hinv := nb.hinv_left (lyap.nf.Q (u, p)) p hδp hQu_nb hp_nb
      rw [hconj] at hinv
      refine ⟨step ret.K par x, by change step ret.K par x ∈ traceSet chart par wt.rad T; rw [← hhits_img]; exact ⟨x, hx, rfl⟩, hinv⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hstep_y⟩ : x ∈ step ret.K par '' hits := by rwa [hhits_img]
      let v := invToSectOf lyap.nf p y
      have ⟨hv_m, hv_ts⟩ := hpull y (hT_box hy)
      have hv_nb : ‖v‖ ≤ nb.ρ := hv_m.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hv_Q : ‖v‖ ≤ ρ_Q := hv_m.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hconj := nb.hconj v p hδp hv_nb hp_nb
      rw [hv_ts, hsc_eq, hstep_y] at hconj
      have hQv_nb : ‖lyap.nf.Q (v, p)‖ ≤ nb.ρ := hQ_maps v hv_Q hp_Q
      have hinv := nb.hinv_left (lyap.nf.Q (v, p)) p hδp hQv_nb hp_nb
      rw [hconj] at hinv
      exact ⟨v, ⟨y, hy, rfl⟩, hinv.symm⟩
  have hH1 : H ⊆ Metric.closedBall 0 ρ₁ := hH_sub.trans (Metric.closedBall_subset_closedBall hρ₃_le1)
  have hcone_all : ∀ u ∈ H, |u.2| ≤ K₁ * ‖u.1‖ ^ 2 := hstep1 p hδp hp_1 H hH1 hH_img
  have hI_pos : ∀ u ∈ H, 0 < ‖u.1‖ ^ 2 := by
    intro u hu
    by_contra hle; push Not at hle
    have h0 : ‖u.1‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    have hw0 : u.1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u.1])
    have hz0 : u.2 = 0 := by
      have := hcone_all u hu; rw [h0, mul_zero] at this
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    have hu0 : u = 0 := Prod.ext hw0 hz0
    have h0H : (0 : CState) ∈ H := hu0 ▸ hu
    obtain ⟨q₀, hq₀_hit, hinv0⟩ := h0H
    have hq₀_eq : q₀ = branch par := by
      have h := (hpull q₀ (hT_box hq₀_hit)).2
      rw [hinv0, nb.htoSect_zero p hp_nb, hsc_eq] at h; exact h.symm
    have hfix_hit : branch par ∈ hits := hq₀_eq ▸ hq₀_hit
    obtain ⟨F, hF, hFr⟩ := hT_emb
    have hF_inv : Invariant sys par (range F) := hFr ▸ hT_inv
    have hfix_r : branch par ∈ traceSet chart par wt.rad (range F) := hFr ▸ hfix_hit
    obtain ⟨p₀, hp₀⟩ := hfix_r.2
    have hsb := hsec_at (branch par) hbranch_sec.le
    have hβ_ex := torus_section_curve hF hF_inv hfix_r hp₀
      (by rw [hp₀]; exact hsb.1) (by rw [hp₀]; exact hsb.2.1) hsb.2.2.1
      hsb.2.2.2.1 (by rw [hp₀]; exact hsb.2.2.2.2.1) hsb.2.2.2.2.2.1 (by rw [hp₀]; exact hsb.2.2.2.2.2.2.1)
    have h0_nb : ‖(0 : CState)‖ ≤ nb.ρ := by simpa using nb.hρ.le
    have hto0 : lyap.nf.toSect (0, p) = branch par := by rw [nb.htoSect_zero p hp_nb, hsc_eq]
    have hstep_in : ∀ᶠ q in 𝓝 (branch par),
        chart.embed (par.1, q) ∈ range F → chart.embed (par.1, step ret.K par q) ∈ range F := by
      have hq_r : ∀ᶠ q in 𝓝 (branch par), ‖q‖ ≤ r_sec :=
        ((continuous_norm.tendsto (branch par)).eventually (gt_mem_nhds hbranch_sec)).mono fun _ h => h.le
      filter_upwards [hq_r] with q hq hin
      exact ((hsec_at q hq).2.2.2.2.2.2.2.2 (range F) hF_inv).mp hin
    have hinv_left_ev : ∀ᶠ v in 𝓝 (0 : CState),
        invToSectOf lyap.nf p (lyap.nf.toSect (v, p)) = v :=
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 nb.hρ) fun v hv =>
        nb.hinv_left v p hδp (by simpa [Metric.mem_ball, dist_zero_right] using hv : ‖v‖ < nb.ρ).le hp_nb
    have hinv_right_ev : ∀ᶠ x in 𝓝 (branch par),
        lyap.nf.toSect (invToSectOf lyap.nf p x, p) = x := by
      rw [← hto0]; exact nb.hinv_right 0 p hδp h0_nb hp_nb
    have hconj_ev : ∀ᶠ v in 𝓝 (0 : CState),
        lyap.nf.toSect (lyap.nf.Q (v, p), p) = step ret.K par (lyap.nf.toSect (v, p)) :=
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 nb.hρ) fun v hv => by
        simpa [hsc_eq] using nb.hconj v p hδp
          (by simpa [Metric.mem_ball, dist_zero_right] using hv : ‖v‖ < nb.ρ).le hp_nb
    have hcone_ev : ∀ᶠ q in 𝓝 (branch par),
        chart.embed (par.1, q) ∈ range F →
        |(invToSectOf lyap.nf p q).2| ≤ K₁ * ‖(invToSectOf lyap.nf p q).1‖ ^ 2 := by
      have hbox_open : IsOpen (CountBox branch r₀ par) := by
        unfold CountBox
        exact (isOpen_lt (continuous_fst.comp (continuous_id.sub continuous_const)).abs continuous_const).inter
          (isOpen_lt (continuous_snd.comp (continuous_id.sub continuous_const)).norm continuous_const)
      have hbranch_in_box : branch par ∈ CountBox branch r₀ par := by
        have := hT_box hfix_hit; exact this
      have hrad_in : ∀ᶠ q in 𝓝 (branch par), ‖q‖ ≤ wt.rad :=
        ((continuous_norm.tendsto (branch par)).eventually (gt_mem_nhds hbranch_rad)).mono fun _ h => h.le
      filter_upwards [hbox_open.mem_nhds hbranch_in_box, hrad_in] with q hqb hqr hin
      exact hcone_all _ ⟨q, ⟨mem_closedBall_zero_iff.mpr hqr, hFr ▸ hin⟩, rfl⟩
    exact torus_no_fixed_point lyap.nf hF (hsc_eq.symm ▸ hF_inv) (by simpa [hsc_eq] using hfix_r)
      (by simpa [hsc_eq] using hβ_ex) (by simpa [hsc_eq] using hstep_in)
      (by simpa [hsc_eq] using hsb.2.2.2.2.2.2.2.1) (by simpa [hsc_eq] using hsec_fix)
      (by simpa [hsc_eq] using hto0) (nb.htoSect_cd 0 p h0_nb hp_nb)
      (by have h := nb.hinv_cd 0 p hδp h0_nb hp_nb; rw [nb.htoSect_zero p hp_nb] at h; exact h)
      (by simpa [invToSectOf, hsc_eq] using hinv_left_ev)
      (by simpa [invToSectOf, hsc_eq] using hinv_right_ev)
      (by simpa [hsc_eq] using hconj_ev)
      (nb.hQ_cd p hp_nb) (nb.hQ_zero p hp_nb) (nb.hQ_lin p hp_nb)
      (by simpa [invToSectOf, hsc_eq] using hcone_ev)
      (nb.hA_im p hδp hp_nb)
  have hI_cont : ContinuousOn (fun u : CState => ‖u.1‖ ^ 2) H :=
    ((continuous_fst.norm.pow 2)).continuousOn
  obtain ⟨u_min, hu_min, hmin⟩ := hH_comp.exists_isMinOn hH_ne hI_cont
  obtain ⟨u_max, hu_max, hmax⟩ := hH_comp.exists_isMaxOn hH_ne hI_cont
  exact ⟨hhits_c, hhits_ne, hhits_img, hcov, hH_comp, hH_ne, hH_sub, hH_img, hI_pos,
    u_min, hu_min, u_max, hu_max,
    fun u hu => ⟨isMinOn_iff.mp hmin u hu, isMaxOn_iff.mp hmax u hu⟩,
    hstep3 p hδp hp_ρ3 H hH_sub hH_img u_min hu_min (hI_pos u_min hu_min)
      (Or.inl fun w hw => isMinOn_iff.mp hmin w hw),
    hstep3 p hδp hp_ρ3 H hH_sub hH_img u_max hu_max (hI_pos u_max hu_max)
      (Or.inr fun w hw => isMaxOn_iff.mp hmax w hw)⟩

private lemma wedge_H_in_box {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc}
    (nb : NFCountBounds lyap) (wb : WedgeBase lyap)
    (hL_pos : 0 < |cf.cubic|) {K₂ C_Id C_ext C_box ρ₁ ρ₂ ρ₃ : ℝ}
    {par : Params} {H : Set CState}
    (hK₂ : 0 < K₂) (hCext : 0 < C_ext) (hCbox_pos : 0 < C_box)
    (hCbox_eq : C_box = (32 * C_ext / |cf.cubic|) * (1 + nb.C_ψ) + K₂ * (192 * C_ext + 32))
    (hρ₂_le1 : ρ₂ ≤ ρ₁) (hρ₁_nb : ρ₁ ≤ nb.ρ) (hρ₂_half : ρ₂ ≤ 1 / 2) (hρ₃_le2 : ρ₃ ≤ ρ₂)
    (hεp : 0 < par.2) (hδp : 0 < (unscalePar crit par).2)
    (hρ3' : ‖unscalePar crit par‖ ≤ ρ₃)
    (hδl_wb : (unscalePar crit par).2 ≤ wb.δ₁) (hvl_wb : |(unscalePar crit par).1| ≤ wb.c₁)
    (hsign : cf.rho * cf.cubic * (unscalePar crit par).1 < 0)
    (hs_pos : 0 < wb.sStar (unscalePar crit par))
    (hs_nb : wb.sStar (unscalePar crit par) ≤ nb.ρ)
    (hs_one : wb.sStar (unscalePar crit par) ≤ 1)
    (hCs_star : lyap.Cstar (wb.sStar (unscalePar crit par), unscalePar crit par) = 0)
    (hC_half : C_ext * par.2 ^ 2 ≤ |cf.cubic| / 2)
    (hε_box_sm : wb.cMinv * C_box * par.2 ≤ 1 / 2)
    (hH_sub : H ⊆ Metric.closedBall 0 ρ₃)
    (hH_img : (fun u => lyap.nf.Q (u, unscalePar crit par)) '' H = H)
    (hI_pos : ∀ u ∈ H, 0 < ‖u.1‖ ^ 2)
    (hstep2 : ∀ (p : CPar), 0 < p.2 → ‖p‖ ≤ ρ₂ →
      ∀ (H : Set CState), H ⊆ Metric.closedBall 0 ρ₂ →
        (fun u => lyap.nf.Q (u, p)) '' H = H →
        ∀ u ∈ H,
          let I := ‖u.1‖ ^ 2
          let I' := ‖(lyap.nf.Q (u, p)).1‖ ^ 2
          |I' - I - p.2 ^ 2 * I * lyap.Cstar (I, p)| ≤
            C_Id * p.2 ^ 2 * (I * |u.2 - lyap.ψ (I, p)| + p.2 ^ 4 * I ^ 5 * Real.sqrt I) ∧
          |u.2 - lyap.ψ (I, p)| ≤ K₂ * (I * |lyap.Cstar (I, p)| + p.2 ^ 4 * I ^ 5))
    {u_min u_max : CState} (hu_min : u_min ∈ H) (hu_max : u_max ∈ H)
    (hminmax : ∀ u ∈ H, ‖u_min.1‖ ^ 2 ≤ ‖u.1‖ ^ 2 ∧ ‖u.1‖ ^ 2 ≤ ‖u_max.1‖ ^ 2)
    (hext_min : |lyap.Cstar (‖u_min.1‖ ^ 2, unscalePar crit par)| ≤
      C_ext * (unscalePar crit par).2 ^ 4 * (‖u_min.1‖ ^ 2) ^ 4 * Real.sqrt (‖u_min.1‖ ^ 2))
    (hext_max : |lyap.Cstar (‖u_max.1‖ ^ 2, unscalePar crit par)| ≤
      C_ext * (unscalePar crit par).2 ^ 4 * (‖u_max.1‖ ^ 2) ^ 4 * Real.sqrt (‖u_max.1‖ ^ 2)) :
    let p := unscalePar crit par
    let s_star := wb.sStar p
    let Z_star := wb.ZStar p
    ∀ u ∈ H, ‖wb.M0inv p ((p.2 ^ 2 * s_star ^ 2)⁻¹ • (‖u.1‖ ^ 2 - s_star, u.2 - Z_star))‖ ≤ 1 / 2 := by
  let p := unscalePar crit par
  let s_star := wb.sStar p
  let Z_star := wb.ZStar p
  have hp_nb : ‖p‖ ≤ nb.ρ := hρ3'.trans (hρ₃_le2.trans (hρ₂_le1.trans hρ₁_nb))
  have hδ4_eq : p.2 ^ 4 = par.2 ^ 2 := by
    dsimp only [p, unscalePar]
    rw [show Real.sqrt par.2 ^ 4 = (Real.sqrt par.2 ^ 2) ^ 2 by ring, Real.sq_sqrt hεp.le]
  have hs_ρ3_of : ∀ u ∈ H, ‖u.1‖ ^ 2 ≤ ρ₃ := fun u hu => by
    have h : ‖u.1‖ ≤ ρ₃ := (le_max_left _ _).trans (by simpa [Prod.norm_def] using mem_closedBall_zero_iff.mp (hH_sub hu))
    have h1 : ‖u.1‖ ≤ 1 := by linarith only [h, hρ₃_le2, hρ₂_half]
    calc ‖u.1‖ ^ 2 = ‖u.1‖ * ‖u.1‖ := sq _
      _ ≤ 1 * ρ₃ := mul_le_mul h1 h (norm_nonneg _) zero_le_one
      _ = ρ₃ := one_mul _
  have hmax_le : ‖u_max.1‖ ^ 2 ≤ 2 * s_star := by
    let s := ‖u_max.1‖ ^ 2
    have hs0 : 0 < s := hI_pos u_max hu_max
    have hs_ρ3 : s ≤ ρ₃ := hs_ρ3_of u_max hu_max
    have hs1 : s ≤ 1 := by linarith only [hs_ρ3, hρ₃_le2, hρ₂_half]
    rcases le_or_gt s s_star with hle | hgt
    · linarith only [hle, hs_pos]
    · have hlo := nb.hCs_wedge_eq p hp_nb s_star hs_pos.le hs_nb hCs_star s hs0.le
        (hs_ρ3.trans (hρ₃_le2.trans (hρ₂_le1.trans hρ₁_nb)))
      rw [abs_of_pos (sub_pos.mpr hgt)] at hlo
      have hext := hext_max; rw [hδ4_eq] at hext
      have h3s : s ^ 3 * Real.sqrt s ≤ 1 :=
        mul_le_one₀ (pow_le_one₀ hs0.le hs1) (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hs1)
      have hbd : |cf.cubic| * (s - s_star) ≤ (|cf.cubic| / 2) * s :=
        calc |cf.cubic| * (s - s_star) ≤ |lyap.Cstar (s, p)| := hlo
          _ ≤ C_ext * par.2 ^ 2 * s ^ 4 * Real.sqrt s := hext
          _ = (C_ext * par.2 ^ 2) * (s ^ 3 * Real.sqrt s) * s := by ring
          _ ≤ (|cf.cubic| / 2) * 1 * s :=
              mul_le_mul_of_nonneg_right (mul_le_mul hC_half h3s (by positivity) (by positivity)) hs0.le
          _ = (|cf.cubic| / 2) * s := by ring
      have hneg : |cf.cubic| * (s - 2 * s_star) ≤ 0 := by linarith only [hbd]
      have : s - 2 * s_star ≤ 0 := nonpos_of_mul_nonpos_right hneg hL_pos
      linarith only [this]
  have hext_bd : ∀ u ∈ H,
      |lyap.Cstar (‖u.1‖ ^ 2, p)| ≤ C_ext * p.2 ^ 4 * (‖u.1‖ ^ 2) ^ 4 * Real.sqrt (‖u.1‖ ^ 2) →
      |‖u.1‖ ^ 2 - s_star| ≤ (32 * C_ext / |cf.cubic|) * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star := by
    intro u hu hext
    let s := ‖u.1‖ ^ 2
    have hs0 : 0 < s := hI_pos u hu
    have hs_ρ3 : s ≤ ρ₃ := hs_ρ3_of u hu
    have hs_2 : s ≤ 2 * s_star := (hminmax u hu).2.trans hmax_le
    have hlo := nb.hCs_wedge_eq p hp_nb s_star hs_pos.le hs_nb hCs_star s hs0.le
      (hs_ρ3.trans (hρ₃_le2.trans (hρ₂_le1.trans hρ₁_nb)))
    have h4s : s ^ 4 * Real.sqrt s ≤ 32 * s_star ^ 4 * Real.sqrt s_star := by
      have h4 : s ^ 4 ≤ 16 * s_star ^ 4 := by
        calc s ^ 4 ≤ (2 * s_star) ^ 4 := pow_le_pow_left₀ hs0.le hs_2 4
          _ = 16 * s_star ^ 4 := by ring
      have hsq : Real.sqrt s ≤ 2 * Real.sqrt s_star := by
        have h' := Real.sqrt_le_sqrt (by linarith only [hs_2, hs_pos] : s ≤ 4 * s_star)
        calc Real.sqrt s ≤ Real.sqrt (4 * s_star) := h'
          _ = Real.sqrt (2 ^ 2 * s_star) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
          _ = Real.sqrt (2 ^ 2) * Real.sqrt s_star := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) _
          _ = 2 * Real.sqrt s_star := by rw [Real.sqrt_sq (by norm_num)]
      calc s ^ 4 * Real.sqrt s ≤ (16 * s_star ^ 4) * (2 * Real.sqrt s_star) :=
            mul_le_mul h4 hsq (Real.sqrt_nonneg _) (by positivity)
        _ = 32 * s_star ^ 4 * Real.sqrt s_star := by ring
    have hmul : |cf.cubic| * |s - s_star| ≤
        32 * C_ext * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star := by
      have hm := mul_le_mul_of_nonneg_left h4s (show 0 ≤ C_ext * p.2 ^ 4 by positivity)
      linarith only [hlo, hext, hm]
    have hdiv : |s - s_star| ≤ 32 * C_ext * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star / |cf.cubic| :=
      (le_div_iff₀ hL_pos).mpr (by linarith only [hmul])
    have heq : 32 * C_ext * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star / |cf.cubic| =
        (32 * C_ext / |cf.cubic|) * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star := by ring
    rw [heq] at hdiv; exact hdiv
  have hmin_diff := hext_bd u_min hu_min hext_min
  have hmax_diff := hext_bd u_max hu_max hext_max
  dsimp only
  intro u hu
  let I := ‖u.1‖ ^ 2
  have hI_ρ3 : I ≤ ρ₃ := hs_ρ3_of u hu
  have hI_2 : I ≤ 2 * s_star := (hminmax u hu).2.trans hmax_le
  have hI_diff : |I - s_star| ≤ (32 * C_ext / |cf.cubic|) * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star := by
    have ⟨h1, h2⟩ := hminmax u hu
    rw [abs_le] at hmin_diff hmax_diff ⊢
    exact ⟨by linarith only [hmin_diff.1, h1], by linarith only [hmax_diff.2, h2]⟩
  have hCs_I : |lyap.Cstar (I, p)| ≤ 96 * C_ext * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star := by
    have hlip := nb.hCs_lip I s_star p
      (by rw [abs_of_nonneg (sq_nonneg _)]; exact hI_ρ3.trans (hρ₃_le2.trans (hρ₂_le1.trans hρ₁_nb)))
      (by rw [abs_of_nonneg hs_pos.le]; exact hs_nb) hp_nb
    rw [hCs_star, sub_zero] at hlip
    have heq : 3 * |cf.cubic| * ((32 * C_ext / |cf.cubic|) * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star) =
        96 * C_ext * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star := by
      field_simp [hL_pos.ne']; ring
    exact hlip.trans ((mul_le_mul_of_nonneg_left hI_diff (by positivity)).trans_eq heq)
  have hZ_sl := (hstep2 p hδp (hρ3'.trans hρ₃_le2) H
    (hH_sub.trans (Metric.closedBall_subset_closedBall hρ₃_le2)) hH_img u hu).2
  have hZ_diff : |u.2 - Z_star| ≤ C_box * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star := by
    have hψ_d := nb.hψ_lip I s_star p
      (by rw [abs_of_nonneg (sq_nonneg _)]; exact hI_ρ3.trans (hρ₃_le2.trans (hρ₂_le1.trans hρ₁_nb)))
      (by rw [abs_of_nonneg hs_pos.le]; exact hs_nb) hp_nb
    rw [← wb.hZ_eq p] at hψ_d
    have hI5 : I ^ 5 ≤ 32 * s_star ^ 4 * Real.sqrt s_star := by
      have h1 : I ^ 5 ≤ (2 * s_star) ^ 5 := pow_le_pow_left₀ (sq_nonneg _) hI_2 5
      have h2 : s_star ≤ Real.sqrt s_star := by
        have hsq : s_star ^ 2 ≤ (Real.sqrt s_star) ^ 2 := by
          rw [Real.sq_sqrt hs_pos.le, sq]; exact mul_le_of_le_one_left hs_pos.le hs_one
        have hsr := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq hs_pos.le, Real.sqrt_sq (Real.sqrt_nonneg _)] at hsr
      have h3 : (2 * s_star) ^ 5 = 32 * s_star ^ 4 * s_star := by ring
      rw [h3] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have htri := abs_sub_le u.2 (lyap.ψ (I, p)) Z_star
    have hψ_b := mul_le_mul_of_nonneg_left hI_diff nb.hC_ψ.le
    have hIC_b : I * |lyap.Cstar (I, p)| ≤ 192 * C_ext * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star := by
      have hI1 : I ≤ 2 := by linarith only [hI_2, hs_one]
      calc I * |lyap.Cstar (I, p)|
          ≤ 2 * (96 * C_ext * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star) :=
            mul_le_mul hI1 hCs_I (abs_nonneg _) (by norm_num)
        _ = 192 * C_ext * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star := by ring
    have hI5_b := mul_le_mul_of_nonneg_left hI5 (pow_nonneg hδp.le 4)
    have hK_b := mul_le_mul_of_nonneg_left (add_le_add hIC_b hI5_b) hK₂.le
    have hextra : 0 ≤ (32 * C_ext / |cf.cubic|) * (p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star) := by positivity
    rw [hCbox_eq]; linarith only [htri, hZ_sl, hψ_d, hψ_b, hK_b, hextra]
  have hden : 0 < p.2 ^ 2 * s_star ^ 2 := mul_pos (sq_pos_of_pos hδp) (sq_pos_of_pos hs_pos)
  have hnorm_in : ‖(p.2 ^ 2 * s_star ^ 2)⁻¹ • (I - s_star, u.2 - Z_star)‖ ≤
      C_box * p.2 ^ 2 * s_star ^ 2 * Real.sqrt s_star := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden), Prod.norm_def,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hI_le_b : |I - s_star| ≤ C_box * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star := by
      have h1 : 0 ≤ (32 * C_ext / |cf.cubic|) * nb.C_ψ * (p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star) := by
        have := nb.hC_ψ; positivity
      have h2 : 0 ≤ K₂ * (192 * C_ext + 32) * (p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star) := by positivity
      have h3 : (32 * C_ext / |cf.cubic|) * (p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star) ≤
          C_box * (p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star) := by
        rw [hCbox_eq]; linarith only [h1, h2]
      linarith only [hI_diff, h3]
    calc (p.2 ^ 2 * s_star ^ 2)⁻¹ * max |I - s_star| |u.2 - Z_star|
        ≤ (p.2 ^ 2 * s_star ^ 2)⁻¹ * (C_box * p.2 ^ 4 * s_star ^ 4 * Real.sqrt s_star) :=
          mul_le_mul_of_nonneg_left (max_le hI_le_b hZ_diff) (inv_nonneg.mpr hden.le)
      _ = C_box * p.2 ^ 2 * s_star ^ 2 * Real.sqrt s_star := by field_simp [hden.ne']
  have hM_bd := wb.hMinv_bd p hvl_wb (by rwa [abs_of_pos hδp])
  have hs2s : s_star ^ 2 * Real.sqrt s_star ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ hs_pos.le hs_one) (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hs_one)
  calc ‖wb.M0inv p ((p.2 ^ 2 * s_star ^ 2)⁻¹ • (I - s_star, u.2 - Z_star))‖
      ≤ ‖wb.M0inv p‖ * ‖(p.2 ^ 2 * s_star ^ 2)⁻¹ • (I - s_star, u.2 - Z_star)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ wb.cMinv * (C_box * p.2 ^ 2 * s_star ^ 2 * Real.sqrt s_star) :=
        mul_le_mul hM_bd hnorm_in (norm_nonneg _) wb.hcMinv.le
    _ = wb.cMinv * C_box * par.2 * (s_star ^ 2 * Real.sqrt s_star) := by
        rw [show p.2 ^ 2 = par.2 from Real.sq_sqrt hεp.le]; ring
    _ ≤ wb.cMinv * C_box * par.2 * 1 :=
        mul_le_mul_of_nonneg_left hs2s (mul_nonneg (mul_nonneg wb.hcMinv.le hCbox_pos.le) hεp.le)
    _ ≤ 1 / 2 := by linarith only [hε_box_sm]

private lemma wedge_torus_unique {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc}
    (wt : WedgeTorusData hyp ret red hc lyap)
    {r₀ r_sec ρ_box c₁ : ℝ} {par : Params} {T : Set State}
    (hr₀ : 0 < r₀)
    (hw : InWedge crit cf wt.ε₀ wt.c₀ par)
    (hδp : 0 < (unscalePar crit par).2)
    (hδl_wc : (unscalePar crit par).2 ≤ wt.wc.δ₀)
    (hδl_wb : (unscalePar crit par).2 ≤ wt.wc.wb.δ₁)
    (hδl_rs : (unscalePar crit par).2 ≤ wt.wc.r_s)
    (hvp : 0 < |(unscalePar crit par).1|)
    (hvl_wc : |(unscalePar crit par).1| ≤ wt.wc.c₀)
    (hvl_wb : |(unscalePar crit par).1| ≤ wt.wc.wb.c₁)
    (hsign : cf.rho * cf.cubic * (unscalePar crit par).1 < 0)
    (hρb : ‖unscalePar crit par‖ ≤ ρ_box)
    (hpar_wt : ‖par‖ ≤ wt.r_par)
    (hvl : |par.1 - crit par.2| < c₁ * par.2)
    (hc₁_sh : c₁ ≤ (r₀ / (wt.wc.C_sh + 1)) ^ 2 / 2)
    (hc₁_one : c₁ ≤ 1 / (wt.wc.wb.cHi + 1))
    (hc₁_rs : c₁ ≤ (wt.wc.r_s / 4) ^ 2 / (wt.wc.wb.cHi + 1))
    (hc₁_z : c₁ ≤ wt.wc.r_s / (2 * (wt.wc.wb.cZ + 1) * (wt.wc.wb.cHi + 1)))
    (hε_M_sm : par.2 * wt.wc.wb.sStar (unscalePar crit par) * (2 * wt.wc.wb.cM + 1) ≤ 1 / 2)
    (hs_pos : 0 < wt.wc.wb.sStar (unscalePar crit par))
    (hs_hi : wt.wc.wb.sStar (unscalePar crit par) ≤ wt.wc.wb.cHi * |(unscalePar crit par).1|)
    (hbox_norm : ∀ q ∈ CountBox branch r₀ par, ‖q‖ < min wt.rad r_sec)
    (hT_emb : IsEmbeddedTorus 1 T) (hT_inv : Invariant sys par T) (hT_sub : T ⊆ wt.region)
    (hT_box : traceSet chart par wt.rad T ⊆ CountBox branch r₀ par)
    (hsec : ∀ q : Sect, ‖q‖ ≤ r_sec →
      ContDiffAt ℝ 1 chart.cut (chart.embed (par.1, q)) ∧
      ContDiffAt ℝ 1 (fun st => chart.read (par.1, st)) (chart.embed (par.1, q)) ∧
      ContDiffAt ℝ 1 (fun q' => chart.embed (par.1, q')) q ∧
      (∀ᶠ q' in 𝓝 q, chart.read (par.1, chart.embed (par.1, q')) = q') ∧
      (∀ᶠ st in 𝓝 (chart.embed (par.1, q)),
        chart.cut st = 0 → chart.embed (par.1, chart.read (par.1, st)) = st) ∧
      (∀ᶠ q' in 𝓝 q, chart.cut (chart.embed (par.1, q')) = 0) ∧
      fderiv ℝ chart.cut (chart.embed (par.1, q)) (sys.speed (par, chart.embed (par.1, q))) ≠ 0 ∧
      ContDiffAt ℝ 1 (step ret.K par) q ∧
      (∀ states, Invariant sys par states →
        (chart.embed (par.1, q) ∈ states ↔ chart.embed (par.1, step ret.K par q) ∈ states)))
    (hpull_ts : ∀ x ∈ CountBox branch r₀ par,
      lyap.nf.toSect (invToSectOf lyap.nf (unscalePar crit par) x, unscalePar crit par) = x)
    (hhits_c : IsCompact (traceSet chart par wt.rad T))
    (hhits_ne : (traceSet chart par wt.rad T).Nonempty)
    (hhits_img : step ret.K par '' traceSet chart par wt.rad T = traceSet chart par wt.rad T)
    (hcov : Covers (sys := sys) chart par wt.rad T)
    (hI_pos : ∀ u ∈ invToSectOf lyap.nf (unscalePar crit par) '' traceSet chart par wt.rad T, 0 < ‖u.1‖ ^ 2)
    (hv_half : ∀ u ∈ invToSectOf lyap.nf (unscalePar crit par) '' traceSet chart par wt.rad T,
      ‖wt.wc.wb.M0inv (unscalePar crit par)
        (((unscalePar crit par).2 ^ 2 * (wt.wc.wb.sStar (unscalePar crit par)) ^ 2)⁻¹ •
          (‖u.1‖ ^ 2 - wt.wc.wb.sStar (unscalePar crit par),
           u.2 - wt.wc.wb.ZStar (unscalePar crit par)))‖ ≤ 1 / 2) :
    T = wt.torus par := by
  let wc := wt.wc
  let wb := wc.wb
  let p := unscalePar crit par
  let s_star := wb.sStar p
  let Z_star := wb.ZStar p
  let hits := traceSet chart par wt.rad T
  let H : Set CState := invToSectOf lyap.nf p '' hits
  have hsc_eq : scaledPar crit p.1 p.2 = par := scaledPar_unscalePar hw.1
  have hvl' : |p.1| < c₁ := by
    dsimp only [p, unscalePar]; rw [abs_div, abs_of_pos hw.1]
    exact (div_lt_iff₀ hw.1).mpr hvl
  have hp_rs : ‖p‖ ≤ wc.r_s := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδp]
    have hpos_d : 0 < 2 * (wb.cZ + 1) * (wb.cHi + 1) := by have := wb.hcZ; have := wb.hcHi; positivity
    have h1 : |p.1| * (2 * (wb.cZ + 1) * (wb.cHi + 1)) ≤ wc.r_s :=
      (le_div_iff₀ hpos_d).mp (hvl'.le.trans hc₁_z)
    have h2 : |p.1| ≤ wc.r_s := by
      have hge1 : 1 ≤ 2 * (wb.cZ + 1) * (wb.cHi + 1) := by
        have := mul_le_mul (show 1 ≤ wb.cZ + 1 by linarith only [wb.hcZ])
          (show 1 ≤ wb.cHi + 1 by linarith only [wb.hcHi]) zero_le_one (by linarith only [wb.hcZ])
        linarith only [this]
      exact (le_mul_of_one_le_right (abs_nonneg p.1) hge1).trans h1
    exact max_le h2 hδl_rs
  let vOf : CState → Normal := fun u =>
    wb.M0inv p ((p.2 ^ 2 * s_star ^ 2)⁻¹ • (‖u.1‖ ^ 2 - s_star, u.2 - Z_star))
  have hM_eq_chart : ∀ (u : CState), ‖vOf u‖ ≤ 1 / 2 →
      wc.chartMap p (Complex.arg u.1, vOf u) = lyap.nf.toSect (u, p) := fun u hv => by
    rw [wc.chartMap_eq p (Complex.arg u.1) (vOf u)]
    have hsq : squash2D (vOf u) = vOf u := squash2D_eq_self (by linarith only [hv])
    have hM_id := DFunLike.congr_fun (wb.hM_lr p hvl_wb (by rwa [abs_of_pos hδp])).2
      ((p.2 ^ 2 * s_star ^ 2)⁻¹ • (‖u.1‖ ^ 2 - s_star, u.2 - Z_star))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hM_id
    rw [hsq, show wb.M0 p (vOf u) = _ from hM_id]
    have hden : p.2 ^ 2 * s_star ^ 2 ≠ 0 := (mul_pos (sq_pos_of_pos hδp) (sq_pos_of_pos hs_pos)).ne'
    have h1 : s_star + p.2 ^ 2 * s_star ^ 2 * ((p.2 ^ 2 * s_star ^ 2)⁻¹ * (‖u.1‖ ^ 2 - s_star)) =
        ‖u.1‖ ^ 2 := by rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul]; ring
    have h2 : Z_star + p.2 ^ 2 * s_star ^ 2 * ((p.2 ^ 2 * s_star ^ 2)⁻¹ * (u.2 - Z_star)) =
        u.2 := by rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul]; ring
    have hpol : ((Real.sqrt (‖u.1‖ ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg u.1 : ℂ)) = u.1 := by
      rw [Real.sqrt_sq (norm_nonneg u.1), mul_comm Complex.I]
      exact Complex.norm_mul_exp_arg_mul_I u.1
    refine congrArg (fun x => lyap.nf.toSect (x, p)) ?_
    apply Prod.ext
    · change ((Real.sqrt (s_star + p.2 ^ 2 * s_star ^ 2 * ((p.2 ^ 2 * s_star ^ 2)⁻¹ * (‖u.1‖ ^ 2 - s_star))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Complex.arg u.1 : ℂ)) = u.1
      rw [h1]; exact hpol
    · change Z_star + p.2 ^ 2 * s_star ^ 2 * ((p.2 ^ 2 * s_star ^ 2)⁻¹ * (u.2 - Z_star)) = u.2
      exact h2
  have hΔ_bd : ∀ (v : Normal), ‖v‖ ≤ 3 / 2 →
      |p.2 ^ 2 * s_star ^ 2 * (wb.M0 p v).1| ≤ s_star / 2 ∧
      |p.2 ^ 2 * s_star ^ 2 * (wb.M0 p v).2| ≤ s_star / 2 := fun v hv => by
    have hMv : ‖wb.M0 p v‖ ≤ wb.cM * (3 / 2) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (wb.hM_bd p hvl_wb (by rwa [abs_of_pos hδp]))
        hv (norm_nonneg _) wb.hcM.le)
    have hsm' : par.2 * s_star * (wb.cM * (3 / 2)) ≤ 1 / 2 := by
      have h1 : wb.cM * (3 / 2) ≤ 2 * wb.cM + 1 := by linarith only [wb.hcM]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hw.1.le hs_pos.le)
      linarith only [h2, hε_M_sm]
    have h1 : |(wb.M0 p v).1| ≤ wb.cM * (3 / 2) := le_trans (le_max_left _ _) hMv
    have h2 : |(wb.M0 p v).2| ≤ wb.cM * (3 / 2) := le_trans (le_max_right _ _) hMv
    constructor
    · rw [abs_mul, abs_of_pos (mul_pos (sq_pos_of_pos hδp) (sq_pos_of_pos hs_pos)),
        show p.2 ^ 2 = par.2 from Real.sq_sqrt hw.1.le]
      calc par.2 * s_star ^ 2 * |(wb.M0 p v).1|
          = s_star * (par.2 * s_star * |(wb.M0 p v).1|) := by ring
        _ ≤ s_star * (par.2 * s_star * (wb.cM * (3 / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (mul_nonneg hw.1.le hs_pos.le)) hs_pos.le
        _ ≤ s_star * (1 / 2) := mul_le_mul_of_nonneg_left hsm' hs_pos.le
        _ = s_star / 2 := by ring
    · rw [abs_mul, abs_of_pos (mul_pos (sq_pos_of_pos hδp) (sq_pos_of_pos hs_pos)),
        show p.2 ^ 2 = par.2 from Real.sq_sqrt hw.1.le]
      have h3 : par.2 * s_star * (wb.cM * (3 / 2)) ≤ 1 / 2 := by
        have h1' := mul_le_mul_of_nonneg_left (show wb.cM * (3 / 2) ≤ 2 * wb.cM + 1 by linarith only [wb.hcM])
          (mul_nonneg hw.1.le hs_pos.le)
        linarith only [h1', hε_M_sm]
      calc par.2 * s_star ^ 2 * |(wb.M0 p v).2|
          = s_star * (par.2 * s_star * |(wb.M0 p v).2|) := by ring
        _ ≤ s_star * (par.2 * s_star * (wb.cM * (3 / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (mul_nonneg hw.1.le hs_pos.le)) hs_pos.le
        _ ≤ s_star * (1 / 2) := mul_le_mul_of_nonneg_left h3 hs_pos.le
        _ = s_star / 2 := by ring
  have htoNF_le : ∀ (θ : ℝ) (v : Normal), ‖v‖ ≤ 3 / 2 →
      ‖(((Real.sqrt (s_star + p.2 ^ 2 * s_star ^ 2 * (wb.M0 p (squash2D v)).1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ)),
        Z_star + p.2 ^ 2 * s_star ^ 2 * (wb.M0 p (squash2D v)).2)‖ ≤ wc.r_s := fun θ v hv => by
    rw [squash2D_eq_self hv]
    have ⟨hΔ1, hΔ2⟩ := hΔ_bd v hv
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1 : s_star + p.2 ^ 2 * s_star ^ 2 * (wb.M0 p v).1 ≤ 4 * s_star := by
        linarith only [(abs_le.mp hΔ1).2, hs_pos]
      have h2 : s_star ≤ (wc.r_s / 4) ^ 2 := by
        have hpos_d : 0 < wb.cHi + 1 := by linarith only [wb.hcHi]
        have ha := (le_div_iff₀ hpos_d).mp (hvl'.le.trans hc₁_rs)
        have hb : wb.cHi * |p.1| ≤ |p.1| * (wb.cHi + 1) := by
          have := mul_le_mul_of_nonneg_left (show wb.cHi ≤ wb.cHi + 1 by linarith) (abs_nonneg p.1)
          linarith only [this]
        linarith only [hs_hi, hb, ha]
      have h3 : Real.sqrt (s_star + p.2 ^ 2 * s_star ^ 2 * (wb.M0 p v).1) ≤ Real.sqrt (4 * (wc.r_s / 4) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith only [h1, h2])
      rw [show (4 : ℝ) * (wc.r_s / 4) ^ 2 = (wc.r_s / 2) ^ 2 by ring,
        Real.sqrt_sq (by linarith only [wc.hr_s])] at h3
      linarith only [h3, wc.hr_s]
    · rw [Real.norm_eq_abs]
      have hZ_b := wb.hZ_bd p hvl_wb (by rwa [abs_of_pos hδp]) hsign
      have htri := abs_add_le Z_star (p.2 ^ 2 * s_star ^ 2 * (wb.M0 p v).2)
      have hcs : (wb.cZ + 1) * s_star ≤ wc.r_s / 2 := by
        have hpos_d : 0 < 2 * (wb.cZ + 1) * (wb.cHi + 1) := by have := wb.hcZ; have := wb.hcHi; positivity
        have ha := (le_div_iff₀ hpos_d).mp (hvl'.le.trans hc₁_z)
        have hb : s_star ≤ (wb.cHi + 1) * |p.1| := by
          have := mul_le_mul_of_nonneg_right (show wb.cHi ≤ wb.cHi + 1 by linarith) (abs_nonneg p.1)
          linarith only [hs_hi, this]
        have hc' := mul_le_mul_of_nonneg_left hb (by linarith only [wb.hcZ] : 0 ≤ wb.cZ + 1)
        linarith only [hc', ha]
      have hZ1 : wb.cZ * s_star + s_star / 2 ≤ (wb.cZ + 1) * s_star := by linarith only [hs_pos]
      linarith only [htri, hZ_b, hΔ2, hZ1, hcs, wc.hr_s]
  let M := wc.box p hδp hδl_wc hvp hvl_wc hsign
  -- Step A: `hits ⊆ range (wc.γ p)` via bi-infinite orbit lift and `M.box_orbit_unique`
  have hhits_sub : hits ⊆ range (wc.γ p) := by
    intro q₀ hq₀
    obtain ⟨q_orb, hq0, hq_mem, hq_step⟩ := biinfinite_orbit_of_image_eq hhits_img hq₀
    let u_orb : ℤ → CState := fun n => invToSectOf lyap.nf p (q_orb n)
    have hu_H : ∀ n, u_orb n ∈ H := fun n => ⟨q_orb n, hq_mem n, rfl⟩
    have hu_ts : ∀ n, lyap.nf.toSect (u_orb n, p) = q_orb n := fun n =>
      hpull_ts (q_orb n) (hT_box (hq_mem n))
    have hv_bd : ∀ n, ‖vOf (u_orb n)‖ ≤ 1 / 2 := fun n => hv_half (u_orb n) (hu_H n)
    have hstep_match : ∀ (n : ℤ) (θ : ℝ),
        wc.chartMap p (θ, vOf (u_orb n)) = q_orb n →
        ∃ m : ℤ, M.step (θ, vOf (u_orb n)) =
          (Complex.arg (u_orb (n + 1)).1 + (m : ℝ) * (2 * Real.pi), vOf (u_orb (n + 1))) := by
      intro n θ hθ_eq
      have hnext_bd : ‖(M.step (θ, vOf (u_orb n))).2‖ ≤ 3 / 2 := by
        have hg_bd : ‖M.g₁ (θ, vOf (u_orb n))‖ ≤ M.b := by
          simpa [norm_iteratedFDeriv_zero] using M.hg₁_bd 0 (by omega) _ (by linarith only [hv_bd n])
        have hb_lt : M.b < 1 / 200 := M.b_lt_inv200
        have hv := hv_bd n
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hv hg_bd ⊢
        change max |M.d₁ * (vOf (u_orb n)).1 + (M.g₁ (θ, vOf (u_orb n))).1|
          |M.d₂ * (vOf (u_orb n)).2 + (M.g₁ (θ, vOf (u_orb n))).2| ≤ 3 / 2
        refine max_le ?_ ?_
        · have ht := abs_add_le (M.d₁ * (vOf (u_orb n)).1) (M.g₁ (θ, vOf (u_orb n))).1
          rw [abs_mul, abs_of_pos M.d₁_pos] at ht
          have h1 := mul_le_mul M.hd₁_hi ((le_max_left _ _).trans hv) (abs_nonneg _) (by norm_num)
          have h2 := (le_max_left _ _).trans hg_bd
          linarith only [ht, h1, h2, hb_lt]
        · have ht := abs_add_le (M.d₂ * (vOf (u_orb n)).2) (M.g₁ (θ, vOf (u_orb n))).2
          rw [abs_mul, abs_of_pos M.d₂_pos] at ht
          have h1 := mul_le_mul M.hd₂_hi ((le_max_right _ _).trans hv) (abs_nonneg _) (by norm_num)
          have h2 := (le_max_right _ _).trans hg_bd
          linarith only [ht, h1, h2, hb_lt]
      have hconj := wc.chartMap_conj p hδp hδl_wc hvp hvl_wc hsign θ (vOf (u_orb n))
        (by linarith only [hv_bd n]) hnext_bd
      rw [hsc_eq, hθ_eq, ← hq_step n, ← hu_ts (n + 1), ← hM_eq_chart _ (hv_bd (n + 1))] at hconj
      rw [wc.chartMap_eq, wc.chartMap_eq] at hconj
      have hinj := wc.toSect_inj p hδp hp_rs _ _ (htoNF_le _ _ hnext_bd)
        (htoNF_le _ _ (by linarith only [hv_bd (n + 1)])) hconj.symm
      have hZ_eq := congrArg Prod.snd hinj
      have hW_eq := congrArg Prod.fst hinj
      rw [squash2D_eq_self hnext_bd, squash2D_eq_self (by linarith only [hv_bd (n + 1)])] at hW_eq hZ_eq
      have hr_eq : s_star + p.2 ^ 2 * s_star ^ 2 * (wb.M0 p (M.step (θ, vOf (u_orb n))).2).1 =
          s_star + p.2 ^ 2 * s_star ^ 2 * (wb.M0 p (vOf (u_orb (n + 1)))).1 := by
        have h1 := congrArg (fun z : ℂ => ‖z‖ ^ 2) hW_eq
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs] at h1
        have hnn1 : 0 ≤ s_star + p.2 ^ 2 * s_star ^ 2 * (wb.M0 p (M.step (θ, vOf (u_orb n))).2).1 := by
          have := (abs_le.mp (hΔ_bd (M.step (θ, vOf (u_orb n))).2 hnext_bd).1).1; linarith only [this, hs_pos]
        have hnn2 : 0 ≤ s_star + p.2 ^ 2 * s_star ^ 2 * (wb.M0 p (vOf (u_orb (n + 1)))).1 := by
          have := (abs_le.mp (hΔ_bd (vOf (u_orb (n + 1))) (by linarith only [hv_bd (n + 1)])).1).1; linarith only [this, hs_pos]
        change (Real.sqrt _) ^ 2 = (Real.sqrt _) ^ 2 at h1
        rwa [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2] at h1
      have hden : p.2 ^ 2 * s_star ^ 2 ≠ 0 := (mul_pos (sq_pos_of_pos hδp) (sq_pos_of_pos hs_pos)).ne'
      have hMv_eq : wb.M0 p (M.step (θ, vOf (u_orb n))).2 = wb.M0 p (vOf (u_orb (n + 1))) :=
        Prod.ext (mul_left_cancel₀ hden (by linarith only [hr_eq])) (mul_left_cancel₀ hden (by linarith only [hZ_eq]))
      have hv_eq : (M.step (θ, vOf (u_orb n))).2 = vOf (u_orb (n + 1)) := by
        have := congrArg (wb.M0inv p) hMv_eq
        have hid := (wb.hM_lr p hvl_wb (by rwa [abs_of_pos hδp])).1
        have h1 := DFunLike.congr_fun hid (M.step (θ, vOf (u_orb n))).2
        have h2 := DFunLike.congr_fun hid (vOf (u_orb (n + 1)))
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [h1, h2] at this; exact this
      have hr_pos : 0 < Real.sqrt (s_star + p.2 ^ 2 * s_star ^ 2 * (wb.M0 p (vOf (u_orb (n + 1)))).1) := by
        have hI_pos' := hI_pos (u_orb (n + 1)) (hu_H (n + 1))
        have hM_id := DFunLike.congr_fun (wb.hM_lr p hvl_wb (by rwa [abs_of_pos hδp])).2
          ((p.2 ^ 2 * s_star ^ 2)⁻¹ • (‖(u_orb (n + 1)).1‖ ^ 2 - s_star, (u_orb (n + 1)).2 - Z_star))
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hM_id
        have heq_I : s_star + p.2 ^ 2 * s_star ^ 2 * (wb.M0 p (vOf (u_orb (n + 1)))).1 = ‖(u_orb (n + 1)).1‖ ^ 2 := by
          rw [show wb.M0 p (vOf (u_orb (n + 1))) = _ from hM_id]
          change s_star + p.2 ^ 2 * s_star ^ 2 * ((p.2 ^ 2 * s_star ^ 2)⁻¹ * (‖(u_orb (n + 1)).1‖ ^ 2 - s_star)) = ‖(u_orb (n + 1)).1‖ ^ 2
          rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul]; ring
        rw [heq_I]; exact Real.sqrt_pos.mpr hI_pos'
      rw [hr_eq] at hW_eq
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') hW_eq)
      have hθ_rel : (M.step (θ, vOf (u_orb n))).1 =
          Complex.arg (u_orb (n + 1)).1 + (m : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hm
        simp only [Complex.I_mul_im, Complex.ofReal_re, Complex.add_im, Complex.mul_im, Complex.mul_re,
          Complex.intCast_re, Complex.intCast_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero, sub_zero, one_mul, zero_add] at this
        linarith only [this]
      exact ⟨m, Prod.ext hθ_rel hv_eq⟩
    have hstep_shift : ∀ (θ : ℝ) (v : Normal) (k : ℤ),
        M.step (θ + (k : ℝ) * (2 * Real.pi), v) =
          ((M.step (θ, v)).1 + (k : ℝ) * (2 * Real.pi), (M.step (θ, v)).2) := fun θ v k => by
      have hf := per_add_zsmul (f := fun t => M.f₁ (t, v)) (fun t => M.hf₁_per t v) θ k
      have hg := per_add_zsmul (f := fun t => M.g₁ (t, v)) (fun t => M.hg₁_per t v) θ k
      unfold BoxMap.step; rw [hf, hg]; ext <;> simp <;> ring
    have hchart_shift : ∀ (θ : ℝ) (v : Normal) (k : ℤ),
        wc.chartMap p (θ + (k : ℝ) * (2 * Real.pi), v) = wc.chartMap p (θ, v) := fun θ v k =>
      per_add_zsmul (f := fun t => wc.chartMap p (t, v)) (fun t => wc.chartMap_per p t v) θ k
    classical
    let fwd : ℕ → ℝ × Normal := Nat.rec
      (Complex.arg (u_orb 0).1, vOf (u_orb 0)) (fun _ prev => M.step prev)
    have hfwd_v : ∀ k : ℕ, (fwd k).2 = vOf (u_orb (k : ℤ)) ∧
        wc.chartMap p (fwd k) = q_orb (k : ℤ) := fun k => by
      induction k with
      | zero => exact ⟨rfl, by change wc.chartMap p (Complex.arg (u_orb 0).1, vOf (u_orb 0)) = q_orb 0; rw [hM_eq_chart _ (hv_bd 0), hu_ts 0]⟩
      | succ k ih =>
        have hprev : wc.chartMap p ((fwd k).1, vOf (u_orb (k : ℤ))) = q_orb (k : ℤ) := by
          rw [← ih.1]; exact ih.2
        obtain ⟨m, hm⟩ := hstep_match (k : ℤ) (fwd k).1 hprev
        have heq : fwd (k + 1) = (Complex.arg (u_orb ((k : ℤ) + 1)).1 + (m : ℝ) * (2 * Real.pi),
            vOf (u_orb ((k : ℤ) + 1))) := by
          change M.step (fwd k) = _; rw [show fwd k = ((fwd k).1, vOf (u_orb (k : ℤ))) from Prod.ext rfl ih.1, hm]
        rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, heq]
        exact ⟨rfl, by rw [hchart_shift, hM_eq_chart _ (hv_bd _), hu_ts _]⟩
    have hbwd_step : ∀ (n : ℤ) (θ_next : ℝ),
        wc.chartMap p (θ_next, vOf (u_orb (n + 1))) = q_orb (n + 1) →
        ∃ θ : ℝ, M.step (θ, vOf (u_orb n)) = (θ_next, vOf (u_orb (n + 1))) ∧
          wc.chartMap p (θ, vOf (u_orb n)) = q_orb n := fun n θ_next hne => by
      have h0 : wc.chartMap p (Complex.arg (u_orb n).1, vOf (u_orb n)) = q_orb n := by
        rw [hM_eq_chart _ (hv_bd n), hu_ts n]
      obtain ⟨m, hm⟩ := hstep_match n (Complex.arg (u_orb n).1) h0
      have h1 : wc.chartMap p (Complex.arg (u_orb (n + 1)).1, vOf (u_orb (n + 1))) = q_orb (n + 1) := by
        rw [hM_eq_chart _ (hv_bd _), hu_ts _]
      have h_eq' : wc.chartMap p (θ_next, vOf (u_orb (n + 1))) =
          wc.chartMap p (Complex.arg (u_orb (n + 1)).1, vOf (u_orb (n + 1))) := hne.trans h1.symm
      rw [wc.chartMap_eq, wc.chartMap_eq] at h_eq'
      have hinj := wc.toSect_inj p hδp hp_rs _ _ (htoNF_le _ _ (by linarith only [hv_bd (n + 1)]))
        (htoNF_le _ _ (by linarith only [hv_bd (n + 1)])) h_eq'
      have hW := congrArg Prod.fst hinj
      have hr_pos : 0 < Real.sqrt (s_star + p.2 ^ 2 * s_star ^ 2 * (wb.M0 p (squash2D (vOf (u_orb (n + 1))))).1) := by
        rw [squash2D_eq_self (by linarith only [hv_bd (n + 1)])]
        have hM_id := DFunLike.congr_fun (wb.hM_lr p hvl_wb (by rwa [abs_of_pos hδp])).2
          ((p.2 ^ 2 * s_star ^ 2)⁻¹ • (‖(u_orb (n + 1)).1‖ ^ 2 - s_star, (u_orb (n + 1)).2 - Z_star))
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hM_id
        have hden : p.2 ^ 2 * s_star ^ 2 ≠ 0 := (mul_pos (sq_pos_of_pos hδp) (sq_pos_of_pos hs_pos)).ne'
        have heq_I : s_star + p.2 ^ 2 * s_star ^ 2 * (wb.M0 p (vOf (u_orb (n + 1)))).1 = ‖(u_orb (n + 1)).1‖ ^ 2 := by
          rw [show wb.M0 p (vOf (u_orb (n + 1))) = _ from hM_id]
          change s_star + p.2 ^ 2 * s_star ^ 2 * ((p.2 ^ 2 * s_star ^ 2)⁻¹ * (‖(u_orb (n + 1)).1‖ ^ 2 - s_star)) = ‖(u_orb (n + 1)).1‖ ^ 2
          rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul]; ring
        rw [heq_I]; exact Real.sqrt_pos.mpr (hI_pos _ (hu_H _))
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') hW)
      have hθ_rel : θ_next = Complex.arg (u_orb (n + 1)).1 + (k : ℝ) * (2 * Real.pi) := by
        have := congrArg Complex.im hk
        simp only [Complex.I_mul_im, Complex.ofReal_re, Complex.add_im, Complex.mul_im, Complex.mul_re,
          Complex.intCast_re, Complex.intCast_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero, sub_zero, one_mul, zero_add] at this
        linarith only [this]
      refine ⟨Complex.arg (u_orb n).1 + ((k - m : ℤ) : ℝ) * (2 * Real.pi), ?_, ?_⟩
      · rw [hstep_shift, hm]; apply Prod.ext
        · push_cast; linarith only [hθ_rel]
        · rfl
      · rw [hchart_shift, h0]
    let bwd : ℕ → ℝ := Nat.rec (Complex.arg (u_orb 0).1) fun k θ_k =>
      if h : ∃ θ : ℝ, M.step (θ, vOf (u_orb (-(k : ℤ) - 1))) = (θ_k, vOf (u_orb (-(k : ℤ)))) ∧
        wc.chartMap p (θ, vOf (u_orb (-(k : ℤ) - 1))) = q_orb (-(k : ℤ) - 1)
      then Classical.choose h else 0
    have hbwd_ok : ∀ k : ℕ, wc.chartMap p (bwd k, vOf (u_orb (-(k : ℤ)))) = q_orb (-(k : ℤ)) := fun k => by
      induction k with
      | zero => exact (hfwd_v 0).2
      | succ k ih =>
        have hex : ∃ θ : ℝ, M.step (θ, vOf (u_orb (-(k : ℤ) - 1))) = (bwd k, vOf (u_orb (-(k : ℤ)))) ∧
            wc.chartMap p (θ, vOf (u_orb (-(k : ℤ) - 1))) = q_orb (-(k : ℤ) - 1) := by
          have := hbwd_step (-(k : ℤ) - 1) (bwd k) (by simpa [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] using ih)
          simpa [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] using this
        change wc.chartMap p (if h : _ then Classical.choose h else 0, vOf (u_orb (-((k + 1 : ℕ) : ℤ)))) =
          q_orb (-((k + 1 : ℕ) : ℤ))
        rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega, dite_eq_left hex]
        exact (Classical.choose_spec hex).2
    have hbwd_rel : ∀ k : ℕ,
        M.step (bwd (k + 1), vOf (u_orb (-((k + 1 : ℕ) : ℤ)))) = (bwd k, vOf (u_orb (-(k : ℤ)))) := fun k => by
      have hex : ∃ θ : ℝ, M.step (θ, vOf (u_orb (-(k : ℤ) - 1))) = (bwd k, vOf (u_orb (-(k : ℤ)))) ∧
          wc.chartMap p (θ, vOf (u_orb (-(k : ℤ) - 1))) = q_orb (-(k : ℤ) - 1) := by
        have := hbwd_step (-(k : ℤ) - 1) (bwd k)
          (by simpa [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] using hbwd_ok k)
        simpa [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] using this
      change M.step (if h : _ then Classical.choose h else 0, vOf (u_orb (-((k + 1 : ℕ) : ℤ)))) =
        (bwd k, vOf (u_orb (-(k : ℤ))))
      rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega, dite_eq_left hex]
      exact (Classical.choose_spec hex).1
    let seq : ℤ → ℝ × Normal := fun n =>
      match n with
      | Int.ofNat k => fwd k
      | Int.negSucc k => (bwd (k + 1), vOf (u_orb (Int.negSucc k)))
    have hseq_orb : ∀ n : ℤ, seq (n + 1) = M.step (seq n) := fun n => by
      cases n with
      | ofNat k => rfl
      | negSucc k =>
        cases k with
        | zero => exact (hbwd_rel 0).symm
        | succ k => exact (hbwd_rel (k + 1)).symm
    have hseq_box : ∀ n : ℤ, ‖(seq n).2‖ ≤ 1 := fun n => by
      cases n with
      | ofNat k => rw [(hfwd_v k).1]; linarith only [hv_bd (k : ℤ)]
      | negSucc k => linarith only [hv_bd (Int.negSucc k)]
    have h0_graph := M.box_orbit_unique hseq_orb hseq_box 0
    refine ⟨(seq 0).1, ?_⟩
    rw [wc.γ_eq_chart p hδp hδl_wc hvp hvl_wc hsign (seq 0).1, ← h0_graph]
    exact (hfwd_v 0).2.trans hq0
  -- Step B: `hits = range (wc.γ p)` via `torus_section_open_in_circle`
  have hγ_box : ∀ θ : ℝ, wc.γ p θ ∈ CountBox branch r₀ par := fun θ => by
    have hsh := wc.γ_shrink p hδp hδl_wc hvp hvl_wc hsign θ
    rw [hsc_eq] at hsh
    have hCpos : 0 < wc.C_sh + 1 := by linarith only [wc.hC_sh]
    have hsq_lt : Real.sqrt |par.1 - crit par.2| < (r₀ / (wc.C_sh + 1)) * Real.sqrt par.2 := by
      have h1 : |par.1 - crit par.2| < (r₀ / (wc.C_sh + 1)) ^ 2 * par.2 :=
        hvl.trans_le (mul_le_mul_of_nonneg_right (by linarith only [hc₁_sh, show 0 < (r₀ / (wc.C_sh + 1)) ^ 2 by positivity]) hw.1.le)
      have h2 := Real.sqrt_lt_sqrt (abs_nonneg _) h1
      rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h2
    have hmul : wc.C_sh * (r₀ / (wc.C_sh + 1)) < r₀ := by
      have := mul_lt_mul_of_pos_right (show wc.C_sh < wc.C_sh + 1 by linarith) (div_pos hr₀ hCpos)
      have hcan : (wc.C_sh + 1) * (r₀ / (wc.C_sh + 1)) = r₀ := mul_div_cancel₀ r₀ hCpos.ne'
      linarith only [this, hcan]
    have hprod1 : wc.C_sh * p.2 * Real.sqrt |p.1| = wc.C_sh * Real.sqrt |par.1 - crit par.2| := by
      dsimp only [p, unscalePar]
      rw [abs_div, abs_of_pos hw.1, Real.sqrt_div (abs_nonneg _), mul_assoc,
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr hw.1).ne']
    have hprod2 : wc.C_sh * p.2 ^ 2 * Real.sqrt |p.1| = wc.C_sh * (Real.sqrt par.2 * Real.sqrt |par.1 - crit par.2|) := by
      have : wc.C_sh * p.2 ^ 2 * Real.sqrt |p.1| = p.2 * (wc.C_sh * p.2 * Real.sqrt |p.1|) := by ring
      rw [this, hprod1]; change Real.sqrt par.2 * (wc.C_sh * Real.sqrt |par.1 - crit par.2|) = _; ring
    have h1 : wc.C_sh * Real.sqrt |par.1 - crit par.2| < r₀ * Real.sqrt par.2 :=
      calc wc.C_sh * Real.sqrt |par.1 - crit par.2|
          < wc.C_sh * ((r₀ / (wc.C_sh + 1)) * Real.sqrt par.2) := mul_lt_mul_of_pos_left hsq_lt wc.hC_sh
        _ = (wc.C_sh * (r₀ / (wc.C_sh + 1))) * Real.sqrt par.2 := by ring
        _ < r₀ * Real.sqrt par.2 := mul_lt_mul_of_pos_right hmul (Real.sqrt_pos.mpr hw.1)
    have h2 : wc.C_sh * (Real.sqrt par.2 * Real.sqrt |par.1 - crit par.2|) < r₀ * par.2 := by
      calc wc.C_sh * (Real.sqrt par.2 * Real.sqrt |par.1 - crit par.2|)
          = Real.sqrt par.2 * (wc.C_sh * Real.sqrt |par.1 - crit par.2|) := by ring
        _ < Real.sqrt par.2 * (r₀ * Real.sqrt par.2) := mul_lt_mul_of_pos_left h1 (Real.sqrt_pos.mpr hw.1)
        _ = r₀ * (Real.sqrt par.2 * Real.sqrt par.2) := by ring
        _ = r₀ * par.2 := by rw [Real.mul_self_sqrt hw.1.le]
    exact ⟨by linarith only [hsh.1, hprod1, h1], by linarith only [hsh.2, hprod2, h2]⟩
  obtain ⟨F, hF, hFr⟩ := hT_emb
  have hhits_eq : hits = range (wc.γ p) := by
    rw [show hits = traceSet chart par wt.rad (range F) from hFr ▸ rfl]
    refine torus_section_open_in_circle hF (hFr ▸ hT_inv)
      ((wc.γ_contDiff p hδp hδl_wc hvp hvl_wc hsign).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
      (wc.γ_per p hδp hδl_wc hvp hvl_wc hsign)
      (wc.γ_inj p hδp hδl_wc hvp hvl_wc hsign)
      (wc.γ_deriv_ne p hδp hδl_wc hvp hvl_wc hsign)
      (hFr ▸ hhits_sub) (hFr ▸ hhits_ne) (hFr ▸ hhits_c)
      (fun θ => (hbox_norm _ (hγ_box θ)).trans_le (min_le_left _ _))
      (fun θ => (hsec _ ((hbox_norm _ (hγ_box θ)).le.trans (min_le_right _ _))).1)
      (fun θ => (hsec _ ((hbox_norm _ (hγ_box θ)).le.trans (min_le_right _ _))).2.1)
      (fun θ => (hsec _ ((hbox_norm _ (hγ_box θ)).le.trans (min_le_right _ _))).2.2.1)
      (fun θ => (hsec _ ((hbox_norm _ (hγ_box θ)).le.trans (min_le_right _ _))).2.2.2.1)
      (fun θ => (hsec _ ((hbox_norm _ (hγ_box θ)).le.trans (min_le_right _ _))).2.2.2.2.1)
      (fun θ => (hsec _ ((hbox_norm _ (hγ_box θ)).le.trans (min_le_right _ _))).2.2.2.2.2.1)
      (fun θ => (hsec _ ((hbox_norm _ (hγ_box θ)).le.trans (min_le_right _ _))).2.2.2.2.2.2.1)
  have hwt_tr := wt.htrace par hpar_wt (wt.torus par)
    (wt.torus_in_tube par hw) ((wt.torus_embedded par hw).isCompact_range |> fun h =>
      (wt.torus_def par).symm ▸ h)
    ((wt.torus_embedded par hw).nonempty_range |> fun h => (wt.torus_def par).symm ▸ h)
    (wt.torus_invariant par hw)
  exact covers_eq_of_same_traceSet hT_inv (wt.torus_invariant par hw) hcov hwt_tr.2.2.2
    (hhits_eq.trans (wt.torus_section par hw).symm)

/-- **§6.4 / Theorem 2.2 eq. (2.15)**: On a sufficiently small fixed scale `r₀`,
decreasing `c₁, ε₁` if necessary, throughout the narrow parameter band `0 < ε < ε₁`,
`|μ - μ_*(ε)| < c₁ ε`, there is exactly one embedded invariant `C¹` two-torus in the
flow tube with section in `CountBox branch r₀ par` when `ρ L (μ - μ_*(ε)) < 0`
(wedge (2.14)), and none when `ρ L (μ - μ_*(ε)) ≥ 0` (including `μ = μ_*(ε)`). -/
theorem SimpleII.localCount {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} {branch : Params → Sect} {rate : Params → ℝ} {crit : ℝ → ℝ}
    {hyp : SimpleII cyc chart raw m cf} {ret : Return cyc chart}
    {red : Reduction ret.K m cf branch rate} {hc : Critical (logPair ret.K branch rate) crit}
    {lyap : LyapunovData hyp ret red hc}
    (wt : WedgeTorusData hyp ret red hc lyap) (ha : 0 < cf.a) (hL : cf.cubic ≠ 0) :
    Nonempty (LocalCountData hyp ret red hc lyap wt) := by
  have hβ_ne : cf.β ≠ 0 := fun h => hyp.simple.1 (by simp [h])
  have hL_pos : 0 < |cf.cubic| := abs_pos.mpr hL
  let wc := wt.wc
  let wb := wc.wb
  obtain ⟨nb⟩ := build_nfCountBounds lyap ha hL
  obtain ⟨K₁, ρ₁, hK₁, hρ₁, hρ₁_nb, hstep1⟩ := extrema_step1 nb hβ_ne
  obtain ⟨K₂, C_Id, ρ₂, hK₂, hCId, hρ₂, hρ₂_le1, hρ₂_half, hstep2⟩ :=
    extrema_step2 nb hβ_ne hK₁ hρ₁ hρ₁_nb hstep1
  obtain ⟨C_ext, ρ₃, hCext, hρ₃, hρ₃_le2, hstep3⟩ :=
    extrema_step3 nb hK₁ hK₂ hCId hρ₂ (hρ₂_le1.trans hρ₁_nb) hρ₂_half
      (fun p hδp hp H hH hi => hstep1 p hδp (hp.trans hρ₂_le1) H
        (hH.trans (Metric.closedBall_subset_closedBall hρ₂_le1)) hi) hstep2
  obtain ⟨ρ_Q, hρ_Q, hQ_maps⟩ := nf_Q_maps_into lyap.nf nb.hρ
  obtain ⟨r_sec, hr_sec, hsec_props⟩ := section_local_props ret red
  obtain ⟨r₀, ρ_box, hr₀, hρ_box, hpull_box⟩ :=
    countBox_pullback ha lyap.nf (show 0 < min ρ₃ (min ρ_Q nb.ρ) from lt_min hρ₃ (lt_min hρ_Q nb.hρ))
  let C_box : ℝ := (32 * C_ext / |cf.cubic|) * (1 + nb.C_ψ) + K₂ * (192 * C_ext + 32)
  have hCψ_pos : 0 < nb.C_ψ := nb.hC_ψ
  have hCbox_pos : 0 < C_box := by positivity
  -- Choose `ε_par` so small that `‖par‖ ≤ min wt.r_par r_sec` and `‖branch par‖ ≤ min wt.rad r_sec / 2`
  have hbr_0 : branch 0 = 0 := red.graph.initial
  have hwt_r : 0 < wt.r_par := wt.hr_par
  have hwt_rad : 0 < wt.rad := wt.hrad
  have hbr_t : ∀ᶠ par : Params in 𝓝 0, ‖branch par‖ < min wt.rad r_sec / 2 :=
    red.graph.smooth.atBase.continuousAt.norm.eventually
      (by change ∀ᶠ y in 𝓝 ‖branch 0‖, y < min wt.rad r_sec / 2
          rw [hbr_0, norm_zero]; exact gt_mem_nhds (by positivity : 0 < min wt.rad r_sec / 2))
  obtain ⟨ρ_par, hρ_par, hball_par⟩ := Metric.eventually_nhds_iff.mp hbr_t
  let r_par := min (min wt.r_par r_sec) (ρ_par / 2)
  have hr_par : 0 < r_par := by positivity
  have hcr_t : ∀ᶠ ε : ℝ in 𝓝 0, |crit ε| < r_par / 2 :=
    hc.smooth.atBase.continuousAt.abs.eventually
      (by change ∀ᶠ y in 𝓝 |crit 0|, y < r_par / 2
          rw [hc.initial, abs_zero]; exact gt_mem_nhds (half_pos hr_par))
  obtain ⟨ρ_cr, hρ_cr, hball_cr⟩ := Metric.eventually_nhds_iff.mp hcr_t
  have hwc_δ : 0 < wc.δ₀ := wc.hδ₀
  have hwc_c : 0 < wc.c₀ := wc.hc₀
  have hwc_r : 0 < wc.r_s := wc.hr_s
  have hwc_sh : 0 < wc.C_sh := wc.hC_sh
  have hwb_δ : 0 < wb.δ₁ := wb.hδ₁
  have hwb_c : 0 < wb.c₁ := wb.hc₁
  have hwb_Hi : 0 < wb.cHi := wb.hcHi
  have hwb_Z : 0 < wb.cZ := wb.hcZ
  have hwb_M : 0 < wb.cM := wb.hcM
  have hwb_Mi : 0 < wb.cMinv := wb.hcMinv
  have hnb_ρ : 0 < nb.ρ := nb.hρ
  obtain ⟨c₁, hc₁, hc₁_wt, hc₁_box, hc₁_ρ3, hc₁_Q, hc₁_wc, hc₁_wb, hc₁_nb, hc₁_one, hc₁_rs, hc₁_sh, hc₁_z⟩ :
      ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ wt.c₀ ∧ c₁ ≤ ρ_box ∧ c₁ ≤ ρ₃ ∧ c₁ ≤ ρ_Q ∧ c₁ ≤ wc.c₀ ∧ c₁ ≤ wb.c₁ ∧
        c₁ ≤ nb.ρ / (wb.cHi + 1) ∧ c₁ ≤ 1 / (wb.cHi + 1) ∧
        c₁ ≤ (wc.r_s / 4) ^ 2 / (wb.cHi + 1) ∧
        c₁ ≤ (r₀ / (wc.C_sh + 1)) ^ 2 / 2 ∧
        c₁ ≤ wc.r_s / (2 * (wb.cZ + 1) * (wb.cHi + 1)) := by
    refine ⟨min wt.c₀ (min ρ_box (min ρ₃ (min ρ_Q (min wc.c₀ (min wb.c₁
      (min (nb.ρ / (wb.cHi + 1)) (min (1 / (wb.cHi + 1))
        (min ((wc.r_s / 4) ^ 2 / (wb.cHi + 1))
          (min ((r₀ / (wc.C_sh + 1)) ^ 2 / 2)
            (wc.r_s / (2 * (wb.cZ + 1) * (wb.cHi + 1)))))))))))),
      lt_min wt.hc₀ (lt_min hρ_box (lt_min hρ₃ (lt_min hρ_Q (lt_min hwc_c (lt_min hwb_c
        (lt_min (by positivity) (lt_min (by positivity)
          (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))))),
      by simp,
      by exact (min_le_right _ _).trans (min_le_left _ _),
      by exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      by exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      by exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      by exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
      by exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))),
      by exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))),
      by exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))),
      by exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))),
      by exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))))⟩
  obtain ⟨δ_lim, hδ_lim, hδ_box, hδ_ρ3, hδ_Q, hδ_wc, hδ_wb, hδ_rs⟩ :
      ∃ δ_lim : ℝ, 0 < δ_lim ∧ δ_lim ≤ ρ_box ∧ δ_lim ≤ ρ₃ ∧ δ_lim ≤ ρ_Q ∧
        δ_lim ≤ wc.δ₀ ∧ δ_lim ≤ wb.δ₁ ∧ δ_lim ≤ wc.r_s :=
    ⟨min ρ_box (min ρ₃ (min ρ_Q (min wc.δ₀ (min wb.δ₁ wc.r_s)))),
     lt_min hρ_box (lt_min hρ₃ (lt_min hρ_Q (lt_min hwc_δ (lt_min hwb_δ hwc_r)))),
     min_le_left _ _,
     (min_le_right _ _).trans (min_le_left _ _),
     (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
     (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
     (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
     (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))⟩
  obtain ⟨ε₁, hε₁, hε_wt, hε_δ, hε_cr, hε_rp, hε_r0, hε_L, hε_box, hε_M⟩ :
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ wt.ε₀ ∧ ε₁ ≤ δ_lim ^ 2 ∧ ε₁ ≤ ρ_cr ∧
        ε₁ ≤ r_par / (2 * (c₁ + 1)) ∧
        ε₁ ≤ (min wt.rad r_sec / (2 * (r₀ + 1))) ^ 2 ∧
        ε₁ ≤ |cf.cubic| / (2 * C_ext + 1) ∧
        ε₁ ≤ 1 / (2 * wb.cMinv * C_box + 2) ∧
        ε₁ ≤ 1 / (4 * wb.cHi * (2 * wb.cM + 1) + 2) :=
    ⟨min wt.ε₀ (min (δ_lim ^ 2) (min ρ_cr (min (r_par / (2 * (c₁ + 1)))
      (min ((min wt.rad r_sec / (2 * (r₀ + 1))) ^ 2)
        (min (|cf.cubic| / (2 * C_ext + 1))
          (min (1 / (2 * wb.cMinv * C_box + 2))
            (1 / (4 * wb.cHi * (2 * wb.cM + 1) + 2)))))))),
     lt_min wt.hε₀ (lt_min (by positivity) (lt_min hρ_cr (lt_min (by positivity)
       (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))),
     min_le_left _ _,
     (min_le_right _ _).trans (min_le_left _ _),
     (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
     (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
     (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
     (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
     (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))),
     (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))⟩
  -- Helper inequalities for any `par` with `0 < par.2 < ε₁` and `|par.1 - crit par.2| < c₁ * par.2`
  have hpar_ok : ∀ par : Params, 0 < par.2 → par.2 < ε₁ → |par.1 - crit par.2| < c₁ * par.2 →
      let p := unscalePar crit par
      0 < p.2 ∧ p.2 ≤ δ_lim ∧ |p.1| < c₁ ∧
      ‖p‖ ≤ ρ_box ∧ ‖p‖ ≤ ρ₃ ∧ ‖p‖ ≤ ρ_Q ∧
      ‖par‖ ≤ min wt.r_par r_sec ∧ ‖branch par‖ < min wt.rad r_sec / 2 ∧
      r₀ * Real.sqrt par.2 < min wt.rad r_sec / 2 ∧
      (∀ q ∈ CountBox branch r₀ par, ‖q‖ < min wt.rad r_sec) := by
    intro par hεp hεl hvl
    have hδp : 0 < (unscalePar crit par).2 := Real.sqrt_pos.mpr hεp
    have hδl : (unscalePar crit par).2 ≤ δ_lim := by
      have h1 : par.2 ≤ δ_lim ^ 2 := hεl.le.trans hε_δ
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hδ_lim.le)
    have hvl' : |(unscalePar crit par).1| < c₁ := by
      dsimp only [unscalePar]; rw [abs_div, abs_of_pos hεp]
      exact (div_lt_iff₀ hεp).mpr hvl
    have hρb : ‖unscalePar crit par‖ ≤ ρ_box := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδp]
      exact max_le (hvl'.le.trans hc₁_box) (hδl.trans hδ_box)
    have hρ3' : ‖unscalePar crit par‖ ≤ ρ₃ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδp]
      exact max_le (hvl'.le.trans hc₁_ρ3) (hδl.trans hδ_ρ3)
    have hρQ' : ‖unscalePar crit par‖ ≤ ρ_Q := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδp]
      exact max_le (hvl'.le.trans hc₁_Q) (hδl.trans hδ_Q)
    have hcr_bd : |crit par.2| < r_par / 2 := hball_cr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hεp]
      exact hεl.trans_le hε_cr)
    have hε_rpar : par.2 * (c₁ + 1) ≤ r_par / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * (c₁ + 1))).mp (hεl.le.trans hε_rp); linarith
    have hpar_rp : ‖par‖ < r_par := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hεp]
      refine max_lt ?_ ?_
      · have htri := abs_add_le (par.1 - crit par.2) (crit par.2)
        rw [sub_add_cancel] at htri
        have h1 : c₁ * par.2 ≤ r_par / 2 := by
          have := mul_le_mul_of_nonneg_left (show c₁ ≤ c₁ + 1 by linarith) hεp.le
          linarith [hε_rpar]
        linarith [htri, hvl, hcr_bd, h1]
      · have h1 : par.2 ≤ r_par / 2 := by
          have := mul_le_mul_of_nonneg_left (show 1 ≤ c₁ + 1 by linarith [hc₁]) hεp.le
          linarith [hε_rpar]
        linarith [hr_par, h1]
    have hpar_min : ‖par‖ ≤ min wt.r_par r_sec := hpar_rp.le.trans (min_le_left _ _)
    have hbr_bd : ‖branch par‖ < min wt.rad r_sec / 2 := hball_par (by
      rw [dist_zero_right]; exact lt_of_lt_of_le hpar_rp ((min_le_right _ _).trans (by linarith [hr_par])))
    have hr0_bd : r₀ * Real.sqrt par.2 < min wt.rad r_sec / 2 := by
      have h1 : par.2 ≤ (min wt.rad r_sec / (2 * (r₀ + 1))) ^ 2 := hεl.le.trans hε_r0
      have h2 := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
      have h3 := (le_div_iff₀ (by positivity : 0 < 2 * (r₀ + 1))).mp h2
      calc r₀ * Real.sqrt par.2
          < (r₀ + 1) * Real.sqrt par.2 := mul_lt_mul_of_pos_right (by linarith) (Real.sqrt_pos.mpr hεp)
        _ ≤ min wt.rad r_sec / 2 := by linarith [h3]
    have hbox_norm : ∀ q ∈ CountBox branch r₀ par, ‖q‖ < min wt.rad r_sec := fun q hq => by
      have hd_lt : ‖q - branch par‖ < r₀ * Real.sqrt par.2 := by
        rw [Prod.norm_def, Real.norm_eq_abs]
        have hε_le_sq : par.2 ≤ Real.sqrt par.2 := by
          have hδ1 : δ_lim ≤ 1 := by linarith only [hδ_ρ3, hρ₃_le2, hρ₂_half]
          have hε1 : par.2 ≤ 1 := (hεl.le.trans hε_δ).trans (pow_le_one₀ hδ_lim.le hδ1)
          have hsq_le : par.2 ^ 2 ≤ (Real.sqrt par.2) ^ 2 := by
            rw [Real.sq_sqrt hεp.le, sq]; exact mul_le_of_le_one_left hεp.le hε1
          have hsr := Real.sqrt_le_sqrt hsq_le
          rwa [Real.sqrt_sq hεp.le, Real.sqrt_sq (Real.sqrt_nonneg _)] at hsr
        exact max_lt hq.1 (hq.2.trans_le (mul_le_mul_of_nonneg_left hε_le_sq hr₀.le))
      have htri := norm_add_le (q - branch par) (branch par)
      rw [sub_add_cancel] at htri; linarith
    exact ⟨hδp, hδl, hvl', hρb, hρ3', hρQ', hpar_min, hbr_bd, hr0_bd, hbox_norm⟩
  -- Build `LocalCountData`
  refine ⟨{
    r₀ := r₀, ε₁ := ε₁, c₁ := c₁, hr₀ := hr₀, hε₁ := hε₁, hc₁ := hc₁,
    hε₁_le := hε_wt, hc₁_le := hc₁_wt,
    torus_in_box := fun par hw => by
      have hw0 : InWedge crit cf wt.ε₀ wt.c₀ par :=
        ⟨hw.1, hw.2.1.trans_le hε_wt, hw.2.2.1,
         hw.2.2.2.1.trans_le (mul_le_mul_of_nonneg_right hc₁_wt hw.1.le), hw.2.2.2.2⟩
      intro q hq
      have hsh := wt.torus_shrink par hw0 q hq
      have hsq_lt : Real.sqrt |par.1 - crit par.2| < (r₀ / (wc.C_sh + 1)) * Real.sqrt par.2 := by
        have h1 : |par.1 - crit par.2| < (r₀ / (wc.C_sh + 1)) ^ 2 * par.2 :=
          hw.2.2.2.1.trans_le (mul_le_mul_of_nonneg_right
            (by linarith only [hc₁_sh, show 0 < (r₀ / (wc.C_sh + 1)) ^ 2 by positivity]) hw.1.le)
        have h2 := Real.sqrt_lt_sqrt (abs_nonneg _) h1
        rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h2
      have hmul : wc.C_sh * (r₀ / (wc.C_sh + 1)) < r₀ := by
        have := mul_lt_mul_of_pos_right (show wc.C_sh < wc.C_sh + 1 by linarith)
          (show 0 < r₀ / (wc.C_sh + 1) by positivity)
        rwa [show (wc.C_sh + 1) * (r₀ / (wc.C_sh + 1)) = r₀ by field_simp [(by positivity : 0 < wc.C_sh + 1).ne']] at this
      have h1 : wc.C_sh * Real.sqrt |par.1 - crit par.2| < r₀ * Real.sqrt par.2 :=
        calc wc.C_sh * Real.sqrt |par.1 - crit par.2|
            < wc.C_sh * ((r₀ / (wc.C_sh + 1)) * Real.sqrt par.2) := mul_lt_mul_of_pos_left hsq_lt wc.hC_sh
          _ = (wc.C_sh * (r₀ / (wc.C_sh + 1))) * Real.sqrt par.2 := by ring
          _ < r₀ * Real.sqrt par.2 := mul_lt_mul_of_pos_right hmul (Real.sqrt_pos.mpr hw.1)
      have h2 : wc.C_sh * (Real.sqrt par.2 * Real.sqrt |par.1 - crit par.2|) < r₀ * par.2 := by
        calc wc.C_sh * (Real.sqrt par.2 * Real.sqrt |par.1 - crit par.2|)
            = Real.sqrt par.2 * (wc.C_sh * Real.sqrt |par.1 - crit par.2|) := by ring
          _ < Real.sqrt par.2 * (r₀ * Real.sqrt par.2) := mul_lt_mul_of_pos_left h1 (Real.sqrt_pos.mpr hw.1)
          _ = r₀ * (Real.sqrt par.2 * Real.sqrt par.2) := by ring
          _ = r₀ * par.2 := by rw [Real.mul_self_sqrt hw.1.le]
      exact ⟨by linarith only [hsh.1, h1], by linarith only [hsh.2, h2]⟩,
    none_outside_wedge := fun par hεp hεl hvl hnw T hT_emb hT_inv hT_sub hT_box => by
      obtain ⟨hδp, _, hvl', hρb, hρ3', hρQ', hpar_min, hbr_bd, _, _⟩ := hpar_ok par hεp hεl hvl
      have ⟨hfix, hsec⟩ := hsec_props par (hpar_min.trans (min_le_right _ _))
      have ⟨_, _, _, _, _, _, hH_sub, _, hI_pos, _, _, u_max, hu_max, _, _, hext_max⟩ :=
        candidate_torus_extrema wt nb (hρ₃_le2.trans hρ₂_le1) (hρ₃_le2.trans (hρ₂_le1.trans hρ₁_nb))
          hδp hεp hρ3' (hpar_min.trans (min_le_left _ _)) (hpar_min.trans (min_le_right _ _))
          (by linarith only [hbr_bd, min_le_right wt.rad r_sec, show 0 < min wt.rad r_sec by positivity])
          (by linarith only [hbr_bd, min_le_left wt.rad r_sec, show 0 < min wt.rad r_sec by positivity])
          hT_emb hT_inv hT_sub hT_box hfix hsec
          (fun x hx => hpull_box par hεp hρb x hx)
          (fun u hu hp => hQ_maps u (unscalePar crit par) hu hp) hρQ' hstep1 hstep3
      let p := unscalePar crit par
      let s := ‖u_max.1‖ ^ 2
      have hs_pos : 0 < s := hI_pos u_max hu_max
      have hs_le : s ≤ ρ₃ := by
        have h : ‖u_max.1‖ ≤ ρ₃ := (le_max_left _ _).trans
          (by simpa [Prod.norm_def] using mem_closedBall_zero_iff.mp (hH_sub hu_max))
        have h1 : ‖u_max.1‖ ≤ 1 := by linarith only [h, hρ₃_le2, hρ₂_half]
        calc ‖u_max.1‖ ^ 2 = ‖u_max.1‖ * ‖u_max.1‖ := sq _
          _ ≤ 1 * ρ₃ := mul_le_mul h1 h (norm_nonneg _) zero_le_one
          _ = ρ₃ := one_mul _
      have hs1 : s ≤ 1 := by linarith only [hs_le, hρ₃_le2, hρ₂_half]
      have hnw_p : 0 ≤ cf.rho * cf.cubic * p.1 := by
        dsimp only [p, unscalePar]
        rw [show cf.rho * cf.cubic * ((par.1 - crit par.2) / par.2) =
          (cf.rho * cf.cubic * (par.1 - crit par.2)) / par.2 by ring]
        exact div_nonneg hnw hεp.le
      have hCs_lo := nb.hCs_nonwedge s p hs_pos.le (hs_le.trans (hρ₃_le2.trans (hρ₂_le1.trans hρ₁_nb)))
        (hρ3'.trans (hρ₃_le2.trans (hρ₂_le1.trans hρ₁_nb))) hnw_p
      have hC_lt : C_ext * par.2 ^ 2 < |cf.cubic| := by
        have h1 := (le_div_iff₀ (by positivity : 0 < 2 * C_ext + 1)).mp (hεl.le.trans hε_L)
        have hδ1 : δ_lim ≤ 1 := by linarith only [hδ_ρ3, hρ₃_le2, hρ₂_half]
        have h2 : par.2 ^ 2 ≤ par.2 := by
          rw [sq]; exact mul_le_of_le_one_left hεp.le ((hεl.le.trans hε_δ).trans (pow_le_one₀ hδ_lim.le hδ1))
        have h3 := mul_le_mul_of_nonneg_left h2 hCext.le
        linarith only [h1, h3, hεp, hL_pos]
      have hδ4 : p.2 ^ 4 = par.2 ^ 2 := by
        dsimp only [p, unscalePar]; rw [show Real.sqrt par.2 ^ 4 = (Real.sqrt par.2 ^ 2) ^ 2 by ring,
          Real.sq_sqrt hεp.le]
      rw [hδ4] at hext_max
      have hs3 : s ^ 3 * Real.sqrt s ≤ 1 := by
        have hsr : Real.sqrt s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs1
        have hp3 : s ^ 3 ≤ 1 := pow_le_one₀ hs_pos.le hs1
        exact (mul_le_mul hp3 hsr (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hle_s : |cf.cubic| * s ≤ C_ext * par.2 ^ 2 * s :=
        calc |cf.cubic| * s ≤ |lyap.Cstar (s, p)| := hCs_lo
          _ ≤ C_ext * par.2 ^ 2 * s ^ 4 * Real.sqrt s := hext_max
          _ = (C_ext * par.2 ^ 2) * (s ^ 3 * Real.sqrt s) * s := by ring
          _ ≤ (C_ext * par.2 ^ 2) * 1 * s :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs3 (by positivity)) hs_pos.le
          _ = C_ext * par.2 ^ 2 * s := by ring
      have hlt_s := mul_lt_mul_of_pos_right hC_lt hs_pos
      linarith only [hle_s, hlt_s],
    unique_in_wedge := fun par hw T hT_emb hT_inv hT_sub hT_box => by
      have hw0 : InWedge crit cf wt.ε₀ wt.c₀ par :=
        ⟨hw.1, hw.2.1.trans_le hε_wt, hw.2.2.1,
         hw.2.2.2.1.trans_le (mul_le_mul_of_nonneg_right hc₁_wt hw.1.le), hw.2.2.2.2⟩
      obtain ⟨hδp, hδl_lim, hvl', hρb, hρ3', hρQ', hpar_min, hbr_bd, _, hbox_norm⟩ :=
        hpar_ok par hw.1 hw.2.1 hw.2.2.2.1
      have ⟨hfix, hsec⟩ := hsec_props par (hpar_min.trans (min_le_right _ _))
      let p := unscalePar crit par
      have hδl_wc : p.2 ≤ wc.δ₀ := hδl_lim.trans hδ_wc
      have hδl_wb : p.2 ≤ wb.δ₁ := hδl_lim.trans hδ_wb
      have hδl_rs : p.2 ≤ wc.r_s := hδl_lim.trans hδ_rs
      have hvp : 0 < |p.1| := by
        dsimp only [p, unscalePar]; rw [abs_div, abs_of_pos hw.1]; exact div_pos hw.2.2.1 hw.1
      have hvl_wc : |p.1| ≤ wc.c₀ := hvl'.le.trans hc₁_wc
      have hvl_wb : |p.1| ≤ wb.c₁ := hvl'.le.trans hc₁_wb
      have hsign : cf.rho * cf.cubic * p.1 < 0 := by
        dsimp only [p, unscalePar]
        rw [show cf.rho * cf.cubic * ((par.1 - crit par.2) / par.2) =
          (cf.rho * cf.cubic * (par.1 - crit par.2)) / par.2 by ring]
        exact div_neg_of_neg_of_pos hw.2.2.2.2 hw.1
      obtain ⟨hhits_c, hhits_ne, hhits_img, hcov, _, _, hH_sub, hH_img, hI_pos,
        u_min, hu_min, u_max, hu_max, hminmax, hext_min, hext_max⟩ :=
        candidate_torus_extrema wt nb (hρ₃_le2.trans hρ₂_le1) (hρ₃_le2.trans (hρ₂_le1.trans hρ₁_nb))
          hδp hw.1 hρ3' (hpar_min.trans (min_le_left _ _)) (hpar_min.trans (min_le_right _ _))
          (by linarith only [hbr_bd, min_le_right wt.rad r_sec, show 0 < min wt.rad r_sec by positivity])
          (by linarith only [hbr_bd, min_le_left wt.rad r_sec, show 0 < min wt.rad r_sec by positivity])
          hT_emb hT_inv hT_sub hT_box hfix hsec
          (fun x hx => hpull_box par hw.1 hρb x hx)
          (fun u hu hp => hQ_maps u (unscalePar crit par) hu hp) hρQ' hstep1 hstep3
      have hs_pos : 0 < wb.sStar p :=
        lt_of_lt_of_le (mul_pos wb.hcLo hvp) (wb.hs_lo p hvl_wb (by rwa [abs_of_pos hδp]) hsign)
      have hs_hi : wb.sStar p ≤ wb.cHi * |p.1| :=
        wb.hs_hi p hvl_wb (by rwa [abs_of_pos hδp]) hsign
      have hs_nb : wb.sStar p ≤ nb.ρ := by
        have ha := (le_div_iff₀ (by positivity : 0 < wb.cHi + 1)).mp (hvl'.le.trans hc₁_nb)
        have hb := mul_le_mul_of_nonneg_right (show wb.cHi ≤ wb.cHi + 1 by linarith) (abs_nonneg p.1)
        linarith only [hs_hi, hb, ha]
      have hs_one : wb.sStar p ≤ 1 := by
        have ha := (le_div_iff₀ (by positivity : 0 < wb.cHi + 1)).mp (hvl'.le.trans hc₁_one)
        have hb := mul_le_mul_of_nonneg_right (show wb.cHi ≤ wb.cHi + 1 by linarith) (abs_nonneg p.1)
        linarith only [hs_hi, hb, ha]
      have hCs_star : lyap.Cstar (wb.sStar p, p) = 0 := by
        rw [lyap.CstarDef, ← wb.hZ_eq p]; exact wb.hsolC p hvl_wb (by rwa [abs_of_pos hδp])
      have hC_half : C_ext * par.2 ^ 2 ≤ |cf.cubic| / 2 := by
        have h1 := (le_div_iff₀ (by positivity : 0 < 2 * C_ext + 1)).mp (hw.2.1.le.trans hε_L)
        have hδ1 : δ_lim ≤ 1 := by linarith only [hδ_ρ3, hρ₃_le2, hρ₂_half]
        have h2 : par.2 ^ 2 ≤ par.2 := by
          rw [sq]; exact mul_le_of_le_one_left hw.1.le ((hw.2.1.le.trans hε_δ).trans (pow_le_one₀ hδ_lim.le hδ1))
        have h3 := mul_le_mul_of_nonneg_left h2 hCext.le
        linarith only [h1, h3, hw.1]
      have hε_box_sm : wb.cMinv * C_box * par.2 ≤ 1 / 2 := by
        have h1 := (le_div_iff₀ (by positivity : 0 < 2 * wb.cMinv * C_box + 2)).mp (hw.2.1.le.trans hε_box)
        linarith only [h1, hw.1]
      have hε_M_sm : par.2 * wb.sStar p * (2 * wb.cM + 1) ≤ 1 / 2 := by
        have h1 := (le_div_iff₀ (by positivity : 0 < 4 * wb.cHi * (2 * wb.cM + 1) + 2)).mp (hw.2.1.le.trans hε_M)
        have hvl1 : |p.1| ≤ 1 := by
          have ha := (le_div_iff₀ (by positivity : 0 < wb.cHi + 1)).mp (hvl'.le.trans hc₁_one)
          have hb : |p.1| ≤ |p.1| * (wb.cHi + 1) :=
            le_mul_of_one_le_right (abs_nonneg p.1) (by linarith only [wb.hcHi])
          linarith only [hb, ha]
        have hs_c : wb.sStar p ≤ wb.cHi :=
          hs_hi.trans (mul_le_of_le_one_right wb.hcHi.le hvl1)
        have h2 : par.2 * wb.sStar p * (2 * wb.cM + 1) ≤ par.2 * wb.cHi * (2 * wb.cM + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_c hw.1.le) (by positivity)
        linarith only [h1, h2, hw.1]
      have hv_half := wedge_H_in_box nb wb hL_pos hK₂ hCext hCbox_pos rfl
        hρ₂_le1 hρ₁_nb hρ₂_half hρ₃_le2 hw.1 hδp hρ3' hδl_wb hvl_wb hsign
        hs_pos hs_nb hs_one hCs_star hC_half hε_box_sm hH_sub hH_img hI_pos hstep2
        hu_min hu_max hminmax hext_min hext_max
      exact wedge_torus_unique wt hr₀ hw0 hδp hδl_wc hδl_wb hδl_rs hvp hvl_wc hvl_wb hsign hρb
        (hpar_min.trans (min_le_left _ _)) hw.2.2.2.1 hc₁_sh hc₁_one hc₁_rs hc₁_z hε_M_sm
        hs_pos hs_hi hbox_norm hT_emb hT_inv hT_sub hT_box hsec
        (fun x hx => (hpull_box par hw.1 hρb x hx).2) hhits_c hhits_ne hhits_img hcov hI_pos hv_half }⟩

end ToralFSN
