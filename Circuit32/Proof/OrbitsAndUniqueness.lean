module

public import Circuit32.Proof.Regularity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Carriedness, global uniqueness, leg flight times, and itinerary confinement

Layer 3 of the proof of `Circuit32.theorem_3_2`:
1. `first_unique`, `H_star_carried`.
2. Global uniqueness `carried_unique`: for ANY (possibly discontinuous) `A : Graphs n S U`,
   `carried c A → A = H_star h3 hb`.
3. Unique `C¹`, `1`-periodic, uniformly positive leg flight time `τ_leg` on `H_star`.
4. Exact section intersection `suspension c H_star ∩ c.sectionSet i = trace c H_star i`
   via the `n`-step cyclic circuit and `firstHits.2`.
5. Complete itinerary confinement (`range γ ⊆ suspension c H_star`, `visits c H_star γ i`,
   and `range γ ∩ c.sectionSet i ⊆ trace c H_star i`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped Manifold

namespace Circuit32.Proof

variable {n : ℕ} [NeZero n] {S U M V : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [T2Space M] [ChartedSpace V M]
  {c : Circuit n S U M} {d : Mixed n S U} {b : Bounds}

lemma first_unique {i : Fin n} {x : M} {t₁ t₂ : ℝ}
    (h₁ : first c i x t₁) (h₂ : first c i x t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact absurd h₁.2.2.1 (h₂.2.2.2 t₁ ⟨h₁.1, hlt⟩)
  · exact heq
  · exact absurd h₂.2.2.1 (h₁.2.2.2 t₂ ⟨h₂.1, hgt⟩)

lemma fin_add_ofNat_mod (i : Fin n) (k : ℕ) :
    i + Fin.ofNat n (k + 1) = (i + Fin.ofNat n k) + 1 := by
  ext
  simp [Fin.val_add, Fin.val_ofNat, Nat.add_mod, add_assoc]

lemma fin_add_ofNat_n (i : Fin n) : i + Fin.ofNat n n = i := by
  ext
  simp [Fin.val_add, Fin.val_ofNat]

lemma fin_add_ofNat_zero (i : Fin n) : i + Fin.ofNat n 0 = i := by
  simp [Fin.ofNat]

lemma fin_int_step {i : ℤ → Fin n} (hi : ∀ j, i (j + 1) = i j + 1) (j : ℤ) (k : ℕ) :
    i (j + (k : ℤ)) = i j + Fin.ofNat n k := by
  induction k with
  | zero => simp [Fin.ofNat]
  | succ m ih =>
    rw [show j + ((m + 1 : ℕ) : ℤ) = (j + (m : ℤ)) + 1 by push_cast; ring, hi, ih,
        fin_add_ofNat_mod]

/-! ### `H_star` is carried, and global uniqueness over all discontinuous `A` -/

lemma H_star_carried (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) :
    carried c (H_star h3 hb) := by
  set Hs := H_star h3 hb
  set hHs := H_star_admissible h3 hb
  refine ⟨hHs.1, fun i => ⟨fun θ => ?_, fun φ => ?_⟩⟩
  · set φ := Θ_of h3 hb Hs hHs i θ
    set w : Point S U := (θ, (Hs i θ).1, (Hs (i + 1) φ).2)
    have hw : inside w := pair_norm_le_one hHs i θ φ
    obtain ⟨t, ht⟩ := h2.1 i w hw
    have hf_eq : d.f i w = φ := by dsimp only [w, Hs]; exact Θ_of_eq h3 hb hHs i θ
    have hab_eq : d.ab i w = ((Hs (i + 1) φ).1, (Hs i θ).2) := by
      have hst := (H_star_step h3 hb) i
      obtain ⟨Θ', _, hspec⟩ := hst
      have hΘeq : Θ' θ = φ := ((hspec θ).1 φ).mp (hf_eq.symm) |>.symm
      simpa [w, hΘeq] using (hspec θ).2
    rw [hf_eq, hab_eq] at ht
    exact ⟨φ, t, ht⟩
  · set θ := Θ_inv h3 hb Hs hHs i φ
    set w : Point S U := (θ, (Hs i θ).1, (Hs (i + 1) φ).2)
    have hΘ : Θ_of h3 hb Hs hHs i θ = φ := Θ_of_Θ_inv h3 hb hHs i φ
    have hw : inside w := pair_norm_le_one hHs i θ φ
    obtain ⟨t, ht⟩ := h2.1 i w hw
    have hf_eq : d.f i w = φ := by
      have h1 := Θ_of_eq h3 hb hHs i θ
      change d.f i (θ, (Hs i θ).1, (Hs (i + 1) (Θ_of h3 hb Hs hHs i θ)).2) =
        Θ_of h3 hb Hs hHs i θ at h1
      rwa [hΘ] at h1
    have hab_eq : d.ab i w = ((Hs (i + 1) φ).1, (Hs i θ).2) := by
      have hst := (H_star_step h3 hb) i
      obtain ⟨Θ', _, hspec⟩ := hst
      have hΘeq : Θ' θ = φ := ((hspec θ).1 φ).mp (hf_eq.symm) |>.symm
      simpa [w, hΘeq] using (hspec θ).2
    rw [hf_eq, hab_eq] at ht
    exact ⟨θ, t, ht⟩

/-- Single-leg contraction estimate against `H_star` for arbitrary endpoints `(θ, (s, u))`
and `(φ, (s', u'))` with `‖(s, u) - H_star i θ‖ ≤ Δ` and `‖(s', u') - H_star (i+1) φ‖ ≤ Δ`. -/
lemma leg_dist_H_star_le (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests)
    {i : Fin n} {x y : Point S U} {t Δ : ℝ}
    (hleg : leg c i x y t)
    (hxΔ : ‖x.2 - H_star h3 hb i x.1‖ ≤ Δ)
    (hyΔ : ‖y.2 - H_star h3 hb (i + 1) y.1‖ ≤ Δ) :
    ‖x.2.2 - (H_star h3 hb i x.1).2‖ ≤ b.q * Δ ∧
      ‖y.2.1 - (H_star h3 hb (i + 1) y.1).1‖ ≤ b.q * Δ := by
  set Hs := H_star h3 hb
  set hHs := H_star_admissible h3 hb
  have hcov := h2.2 i x y t hleg
  obtain ⟨k, hk⟩ := hcov.1
  have hab : d.ab i (x.1, x.2.1, y.2.2) = (y.2.1, x.2.2) := hcov.2
  -- Shift target angle `y.1` by `-k` to get exact fixed angle `φ' = d.f i w`
  set φ' : ℝ := d.f i (x.1, x.2.1, y.2.2)
  set φH : ℝ := Θ_of h3 hb Hs hHs i x.1
  have hφ_shift : y.1 = φ' + (k : ℝ) := hk
  have hHs_shift : Hs (i + 1) φ' = Hs (i + 1) y.1 := by
    rw [hφ_shift]; exact (admissible_per_int hHs (i + 1) φ' k).symm
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans hxΔ
  have hzA : ‖(x.2.1, y.2.2)‖ ≤ 1 :=
    max_le ((le_max_left _ _).trans hleg.1) ((le_max_right _ _).trans hleg.2.1)
  have hzH : ‖((Hs i x.1).1, (Hs (i + 1) φH).2)‖ ≤ 1 := pair_norm_le_one hHs i x.1 φH
  have hφ_diff : |φ' - φH| ≤ b.g * Δ := by
    have h1 : |φ' - φH| = |d.f i (x.1, x.2.1, y.2.2) -
        d.f i (x.1, (Hs i x.1).1, (Hs (i + 1) φH).2)| := by
      rw [Θ_of_eq h3 hb hHs i x.1]
    have h2 := f_z_lip h3 i x.1 hzA hzH
    have h3' : ‖(x.2.1, y.2.2) - ((Hs i x.1).1, (Hs (i + 1) φH).2)‖ ≤ Δ + b.p * |φ' - φH| := by
      refine max_le ?_ ?_
      · exact ((le_max_left _ _).trans hxΔ).trans
          (le_add_of_nonneg_right (mul_nonneg (bounds_p_pos hb).le (abs_nonneg _)))
      · calc ‖y.2.2 - (Hs (i + 1) φH).2‖
            ≤ ‖y.2.2 - (Hs (i + 1) y.1).2‖ + ‖(Hs (i + 1) φ').2 - (Hs (i + 1) φH).2‖ := by
              rw [show (Hs (i + 1) φ').2 = (Hs (i + 1) y.1).2 from congrArg Prod.snd hHs_shift]
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖y.2 - Hs (i + 1) y.1‖ + ‖(Hs (i + 1) φ').2 - (Hs (i + 1) φH).2‖ :=
              add_le_add_left (le_max_right ‖(y.2 - Hs (i + 1) y.1).1‖ _) _
          _ ≤ Δ + b.p * |φ' - φH| :=
              add_le_add hyΔ ((le_max_right _ _).trans (admissible_lip hHs (i + 1) φ' φH))
    have hineq : |φ' - φH| ≤ b.C * (Δ + b.p * |φ' - φH|) :=
      calc |φ' - φH|
          = |d.f i (x.1, x.2.1, y.2.2) -
              d.f i (x.1, (Hs i x.1).1, (Hs (i + 1) φH).2)| := h1
        _ ≤ b.C * ‖(x.2.1, y.2.2) - ((Hs i x.1).1, (Hs (i + 1) φH).2)‖ := h2
        _ ≤ b.C * (Δ + b.p * |φ' - φH|) := mul_le_mul_of_nonneg_left h3' (bounds_C_nonneg h3)
    unfold Bounds.g
    rw [div_mul_eq_mul_div, le_div_iff₀ (bounds_one_sub_Cp_pos hb)]
    linarith
  have hzd : ‖(x.2.1, y.2.2) - ((Hs i x.1).1, (Hs (i + 1) φH).2)‖ ≤ (1 + b.p * b.g) * Δ := by
    have hp := (bounds_p_pos hb).le
    have hg := bounds_g_nonneg h3 hb
    refine max_le ?_ ?_
    · exact ((le_max_left _ _).trans hxΔ).trans (by nlinarith [mul_nonneg hp hg])
    · calc ‖y.2.2 - (Hs (i + 1) φH).2‖
          ≤ ‖y.2.2 - (Hs (i + 1) y.1).2‖ + ‖(Hs (i + 1) φ').2 - (Hs (i + 1) φH).2‖ := by
            rw [show (Hs (i + 1) φ').2 = (Hs (i + 1) y.1).2 from congrArg Prod.snd hHs_shift]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖y.2 - Hs (i + 1) y.1‖ + ‖(Hs (i + 1) φ').2 - (Hs (i + 1) φH).2‖ :=
            add_le_add_left (le_max_right ‖(y.2 - Hs (i + 1) y.1).1‖ _) _
        _ ≤ Δ + b.p * |φ' - φH| :=
            add_le_add hyΔ ((le_max_right _ _).trans (admissible_lip hHs (i + 1) φ' φH))
        _ ≤ Δ + b.p * (b.g * Δ) := by gcongr
        _ = (1 + b.p * b.g) * Δ := by ring
  have habH : d.ab i (x.1, (Hs i x.1).1, (Hs (i + 1) φH).2) = ((Hs (i + 1) φH).1, (Hs i x.1).2) := by
    have hT := congrArg (fun F : Graphs n S U => F i x.1) (T_op_raw_H_star h3 hb)
    have hT' := congrArg (fun F : Graphs n S U => F (i + 1) φH) (T_op_raw_H_star h3 hb)
    apply Prod.ext
    · have h1 := congrArg Prod.fst hT'
      dsimp only [T_op_raw] at h1
      rw [show (i + 1) - 1 = i by simp,
          show Θ_inv h3 hb (H_star h3 hb) (H_star_admissible h3 hb) i φH = x.1 from
            Θ_inv_Θ_of h3 hb hHs i x.1] at h1
      exact h1
    · have h2' := congrArg Prod.snd hT
      dsimp only [T_op_raw] at h2'
      exact h2'
  have hab_diff : ‖(y.2.1, x.2.2) - ((Hs (i + 1) φH).1, (Hs i x.1).2)‖ ≤
      b.D * (1 + b.p * b.g) * Δ := by
    rw [← hab, ← habH]
    exact (ab_z_lip h3 i x.1 hzA hzH).trans
      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hzd (bounds_D_nonneg h3))
  have hD := bounds_D_nonneg h3
  have hp := (bounds_p_pos hb).le
  have hg := bounds_g_nonneg h3 hb
  constructor
  · calc ‖x.2.2 - (Hs i x.1).2‖
        ≤ b.D * (1 + b.p * b.g) * Δ := (le_max_right _ _).trans hab_diff
      _ ≤ b.q * Δ := by unfold Bounds.q; nlinarith [mul_nonneg hp hg]
  · rw [← hHs_shift]
    calc ‖y.2.1 - (Hs (i + 1) φ').1‖
        ≤ ‖y.2.1 - (Hs (i + 1) φH).1‖ + ‖(Hs (i + 1) φH).1 - (Hs (i + 1) φ').1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ b.D * (1 + b.p * b.g) * Δ + b.p * |φH - φ'| :=
          add_le_add ((le_max_left _ _).trans hab_diff)
            ((le_max_left _ _).trans (admissible_lip hHs (i + 1) φH φ'))
      _ ≤ b.D * (1 + b.p * b.g) * Δ + b.p * (b.g * Δ) := by
          rw [abs_sub_comm]; gcongr
      _ = b.q * Δ := by unfold Bounds.q; ring

/-- Global uniqueness: ANY (possibly discontinuous) graph family carried by `c` equals `H_star`. -/
theorem carried_unique (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests)
    {A : Graphs n S U} (hA : carried c A) : A = H_star h3 hb := by
  set Hs := H_star h3 hb
  set Δ : ℝ := supNorm (A - Hs)
  have hbdd : ∀ i θ, ‖(A - Hs) i θ‖ ≤ 2 := fun i θ =>
    (norm_sub_le _ _).trans (by linarith [(hA.1 i θ).2, (H_star_admissible h3 hb).1 i θ |>.2])
  have hpt : ∀ i θ, ‖A i θ - Hs i θ‖ ≤ Δ := fun i θ => norm_le_supNorm hbdd i θ
  have hΔ0 : 0 ≤ Δ := supNorm_nonneg hbdd
  have hstep : ∀ i θ, ‖A i θ - Hs i θ‖ ≤ b.q * Δ := by
    intro i θ
    refine max_le ?_ ?_
    · obtain ⟨ψ, t, hleg⟩ := (hA.2 (i - 1)).2 θ
      have h := (leg_dist_H_star_le h2 h3 hb hleg (hpt (i - 1) ψ)
        (by simpa [sub_add_cancel] using hpt i θ)).2
      simpa [sub_add_cancel] using h
    · obtain ⟨φ, t, hleg⟩ := (hA.2 i).1 θ
      exact (leg_dist_H_star_le h2 h3 hb hleg (hpt i θ) (hpt (i + 1) φ)).1
  have hle : Δ ≤ b.q * Δ := supNorm_le_of_forall hstep
  have hΔz : Δ = 0 := by
    have hq1 := bounds_q_lt_one hb
    nlinarith
  funext i θ
  have := hpt i θ
  rw [hΔz] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-! ### Unique `C¹`, `1`-periodic leg flight time `τ_leg` on `H_star` -/

/-- Unique flight time from `(θ, H_star i θ)` on section `i` to section `i + 1`. -/
def τ_leg (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) (i : Fin n) (θ : ℝ) : ℝ :=
  Classical.choose (show ∃ t, ∃ φ, leg c i (θ, H_star h3 hb i θ) (φ, H_star h3 hb (i + 1) φ) t from
    let ⟨φ, t, ht⟩ := (H_star_carried h2 h3 hb).2 i |>.1 θ; ⟨t, φ, ht⟩)

lemma τ_leg_spec (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) (i : Fin n) (θ : ℝ) :
    leg c i (θ, H_star h3 hb i θ)
      (Θ_of h3 hb (H_star h3 hb) (H_star_admissible h3 hb) i θ,
        H_star h3 hb (i + 1) (Θ_of h3 hb (H_star h3 hb) (H_star_admissible h3 hb) i θ))
      (τ_leg h2 h3 hb i θ) := by
  set Hs := H_star h3 hb
  set hHs := H_star_admissible h3 hb
  set φ := Θ_of h3 hb Hs hHs i θ
  set w : Point S U := (θ, (Hs i θ).1, (Hs (i + 1) φ).2)
  have hf_eq : d.f i w = φ := Θ_of_eq h3 hb hHs i θ
  have hab_eq : d.ab i w = ((Hs (i + 1) φ).1, (Hs i θ).2) := by
    obtain ⟨Θ', _, hspec⟩ := (H_star_step h3 hb) i
    have hΘeq : Θ' θ = φ := (((hspec θ).1 φ).mp hf_eq.symm).symm
    simpa [w, hΘeq] using (hspec θ).2
  have hex : ∃ t, leg c i (θ, Hs i θ) (φ, Hs (i + 1) φ) t := by
    obtain ⟨t, ht⟩ := h2.1 i w (pair_norm_le_one hHs i θ φ)
    rw [hf_eq, hab_eq] at ht; exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hex
  obtain ⟨_, hτ_ex⟩ := Classical.choose_spec
    (show ∃ s, ∃ ψ, leg c i (θ, H_star h3 hb i θ) (ψ, H_star h3 hb (i + 1) ψ) s from
      let ⟨ψ, s, hs⟩ := (H_star_carried h2 h3 hb).2 i |>.1 θ; ⟨s, ψ, hs⟩)
  have heq : τ_leg h2 h3 hb i θ = t := first_unique hτ_ex.2.2.1 ht.2.2.1
  rwa [heq]

lemma τ_leg_pos (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) (i : Fin n) (θ : ℝ) :
    0 < τ_leg h2 h3 hb i θ :=
  (τ_leg_spec h2 h3 hb i θ).2.2.1.1

lemma τ_leg_unique (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests)
    {i : Fin n} {θ : ℝ} {y : Point S U} {t : ℝ}
    (hleg : leg c i (θ, H_star h3 hb i θ) y t) : t = τ_leg h2 h3 hb i θ :=
  first_unique hleg.2.2.1 (τ_leg_spec h2 h3 hb i θ).2.2.1

lemma chart_add_one (hs : sections c V) (h3 : estimates d b) (hb : b.tests)
    (i : Fin n) (θ : ℝ) :
    c.chart i (θ + 1, H_star h3 hb i (θ + 1)) = c.chart i (θ, H_star h3 hb i θ) := by
  have hHs := H_star_admissible h3 hb
  have hin : inside (θ, H_star h3 hb i θ) := hHs.1 i θ |>.2
  have hin' : inside (θ + 1, H_star h3 hb i (θ + 1)) := hHs.1 i (θ + 1) |>.2
  exact ((hs i _ hin).1 _ hin').mpr ⟨⟨1, by simp⟩, (hHs.1 i θ).1.symm⟩ |>.symm

lemma τ_leg_add_one (hs : sections c V) (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests)
    (i : Fin n) (θ : ℝ) :
    τ_leg h2 h3 hb i (θ + 1) = τ_leg h2 h3 hb i θ := by
  have h1 := (τ_leg_spec h2 h3 hb i (θ + 1)).2.2.1
  have h2' := (τ_leg_spec h2 h3 hb i θ).2.2.1
  rw [chart_add_one hs h3 hb i θ] at h1
  exact first_unique h1 h2'

lemma τ_leg_contDiff (h1 : firstHits c) (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests)
    (i : Fin n) : ContDiff ℝ 1 (τ_leg h2 h3 hb i) := by
  rw [contDiff_iff_contDiffAt]
  intro θ₀
  obtain ⟨τ, hτ0, hτ_c1, hτ_ev⟩ := h1.1 i _ _ _ (τ_leg_spec h2 h3 hb i θ₀)
  have hg_c1 : ContDiff ℝ 1 (fun θ => (θ, H_star h3 hb i θ)) :=
    contDiff_id.prodMk (H_star_contDiff h3 hb i).1
  have hcomp_c1 : ContDiffAt ℝ 1 (fun θ => τ (θ, H_star h3 hb i θ)) θ₀ :=
    hτ_c1.comp θ₀ hg_c1.contDiffAt
  have hev : τ_leg h2 h3 hb i =ᶠ[𝓝 θ₀] (fun θ => τ (θ, H_star h3 hb i θ)) := by
    filter_upwards [hg_c1.continuous.continuousAt.eventually hτ_ev] with θ hθ
    exact first_unique (τ_leg_spec h2 h3 hb i θ).2.2.1 hθ
  exact hcomp_c1.congr_of_eventuallyEq hev

lemma τ_leg_exists_min (hs : sections c V) (h1 : firstHits c) (h2 : coverage c d)
    (h3 : estimates d b) (hb : b.tests) :
    ∃ δ₀ > 0, ∀ i θ, δ₀ ≤ τ_leg h2 h3 hb i θ := by
  have hper_int : ∀ i θ (k : ℤ), τ_leg h2 h3 hb i (θ + (k : ℝ)) = τ_leg h2 h3 hb i θ := by
    intro i θ k
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have ih' : τ_leg h2 h3 hb i (θ + (m : ℝ)) = τ_leg h2 h3 hb i θ := by simpa using ih
      push_cast
      rw [show θ + ((m : ℝ) + 1) = (θ + (m : ℝ)) + 1 by ring,
          τ_leg_add_one hs h2 h3 hb i, ih']
    | pred m ih =>
      have hstep := τ_leg_add_one hs h2 h3 hb i (θ + (-(m : ℝ) - 1))
      have ih' : τ_leg h2 h3 hb i (θ + -(m : ℝ)) = τ_leg h2 h3 hb i θ := by simpa using ih
      rw [show (θ + (-(m : ℝ) - 1)) + 1 = θ + -(m : ℝ) by ring] at hstep
      push_cast; exact hstep.symm.trans ih'
  have hi_min : ∀ i : Fin n, ∃ δ > 0, ∀ θ, δ ≤ τ_leg h2 h3 hb i θ := by
    intro i
    have hcont := (τ_leg_contDiff h1 h2 h3 hb i).continuous
    obtain ⟨θm, hθm_mem, hθm_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont.continuousOn
    refine ⟨τ_leg h2 h3 hb i θm, τ_leg_pos h2 h3 hb i θm, fun θ => ?_⟩
    set r : ℝ := θ - (⌊θ⌋ : ℝ)
    have hr_mem : r ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le θ), by linarith [Int.lt_floor_add_one θ]⟩
    have hper : τ_leg h2 h3 hb i r = τ_leg h2 h3 hb i θ := by
      simpa [r, sub_eq_add_neg] using hper_int i θ (-⌊θ⌋)
    rw [← hper]; exact hθm_min hr_mem
  choose δ hδ_pos hδ_le using hi_min
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  refine ⟨δ₀, ?_, fun i θ => (Finset.inf'_le δ (Finset.mem_univ i)).trans (hδ_le i θ)⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty δ
  change 0 < Finset.univ.inf' Finset.univ_nonempty δ
  rw [hi₀]; exact hδ_pos i₀

/-! ### Exact section intersection `suspension c H_star ∩ c.sectionSet i = trace c H_star i` -/

lemma flow_sum_legs (hf : isFlow c V) {i : Fin n} {x : ℕ → Point S U} {t : ℕ → ℝ} {k : ℕ}
    (hlegs : ∀ r < k, leg c (i + Fin.ofNat n r) (x r) (x (r + 1)) (t r)) :
    (∑ r ∈ Finset.range k, t r, c.chart i (x 0)) ∈ c.dom ∧
      c.flow (∑ r ∈ Finset.range k, t r) (c.chart i (x 0)) =
        c.chart (i + Fin.ofNat n k) (x k) := by
  induction k with
  | zero =>
    have h0 := hf.2.2.1 (c.chart i (x 0))
    simpa [Fin.ofNat] using ⟨h0.1, h0.2.1⟩
  | succ m ih =>
    obtain ⟨hdom_m, hflow_m⟩ := ih fun r hr => hlegs r (Nat.lt_succ_of_lt hr)
    have hlast := hlegs m (Nat.lt_succ_self m)
    have hdom_last : (t m, c.flow (∑ r ∈ Finset.range m, t r) (c.chart i (x 0))) ∈ c.dom := by
      rw [hflow_m]; exact hlast.2.2.1.2.1
    have hcoc := hf.2.2.2 (∑ r ∈ Finset.range m, t r) (c.chart i (x 0)) hdom_m (t m)
    have hdom_s : ((∑ r ∈ Finset.range (m + 1), t r), c.chart i (x 0)) ∈ c.dom := by
      rw [Finset.sum_range_succ]; exact hcoc.1.mp hdom_last
    refine ⟨hdom_s, ?_⟩
    rw [Finset.sum_range_succ, ← hcoc.2 (by rw [← Finset.sum_range_succ]; exact hdom_s),
        hflow_m, hlast.2.2.2.1, fin_add_ofNat_mod]

theorem suspension_inter_sectionSet (hf : isFlow c V) (hs : sections c V)
    (h1 : firstHits c) (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests) (i : Fin n) :
    suspension c (H_star h3 hb) ∩ c.sectionSet i = trace c (H_star h3 hb) i := by
  set Hs := H_star h3 hb
  set hHs := H_star_admissible h3 hb
  apply Subset.antisymm
  · rintro x ⟨⟨j, θ, φ, t, u, hleg, hu, rfl⟩, hx_sec⟩
    have hφ_eq : same (Θ_of h3 hb Hs hHs j θ) φ := by
      have hcov := h2.2 j (θ, Hs j θ) (φ, Hs (j + 1) φ) t hleg
      obtain ⟨k, hk⟩ := hcov.1
      dsimp only at hk
      set φ' : ℝ := d.f j (θ, (Hs j θ).1, (Hs (j + 1) φ).2)
      have hHs_k : Hs (j + 1) φ' = Hs (j + 1) φ := by
        rw [hk]; exact (admissible_per_int hHs (j + 1) φ' k).symm
      have hfix : φ' = Θ_of h3 hb Hs hHs j θ :=
        (Θ_of_spec h3 hb hHs j θ φ').mp (by
          change d.f j (θ, (Hs j θ).1, (Hs (j + 1) φ).2) =
            d.f j (θ, (Hs j θ).1, (Hs (j + 1) φ').2)
          rw [hHs_k])
      exact ⟨k, by rw [← hfix]; exact hk⟩
    have ht_eq : t = τ_leg h2 h3 hb j θ := τ_leg_unique h2 h3 hb hleg
    subst ht_eq
    -- Build an `n`-step circuit on `H_star` starting at `i` whose `m`-th point is `(θ, Hs j θ)`
    set m : ℕ := (j - i).val
    have hm_lt : m < n := (j - i).isLt
    have hm_idx : i + Fin.ofNat n m = j := by
      have hcast : Fin.ofNat n m = j - i := by
        ext; change m % n = (j - i).val; exact Nat.mod_eq_of_lt hm_lt
      rw [hcast, add_sub_cancel]
    -- Walk backward `m` steps from `θ` to `φ₀`
    let φ_back : ℕ → ℝ := Nat.rec θ fun r ψ =>
      Θ_inv h3 hb Hs hHs (i + Fin.ofNat n (m - 1 - r)) ψ
    let φ_seq : ℕ → ℝ := Nat.rec (φ_back m) fun k ψ =>
      Θ_of h3 hb Hs hHs (i + Fin.ofNat n k) ψ
    have hback_eq : ∀ k ≤ m, φ_seq (m - k) = φ_back k := by
      intro k hk
      induction hd : m - k generalizing k with
      | zero =>
        have hkm : k = m := by omega
        subst hkm; simp [φ_seq]
      | succ r ih =>
        have hk1 : k + 1 ≤ m := by omega
        have hr : m - (k + 1) = r := by omega
        have hstep := ih (k + 1) hk1 hr
        have hsub1 : m - 1 - k = r := by omega
        change Θ_of h3 hb Hs hHs (i + Fin.ofNat n r) (φ_seq r) = φ_back k
        rw [hstep]
        change Θ_of h3 hb Hs hHs (i + Fin.ofNat n r)
          (Θ_inv h3 hb Hs hHs (i + Fin.ofNat n (m - 1 - k)) (φ_back k)) = φ_back k
        rw [hsub1, Θ_of_Θ_inv]
    have hφ_m : φ_seq m = θ := by simpa [φ_back] using hback_eq 0 (Nat.zero_le m)
    let x_seq : ℕ → Point S U := fun k => (φ_seq k, Hs (i + Fin.ofNat n k) (φ_seq k))
    let t_seq : ℕ → ℝ := fun k => τ_leg h2 h3 hb (i + Fin.ofNat n k) (φ_seq k)
    have hlegs : ∀ k < n, leg c (i + Fin.ofNat n k) (x_seq k) (x_seq (k + 1)) (t_seq k) := by
      intro k _
      have hspec := τ_leg_spec h2 h3 hb (i + Fin.ofNat n k) (φ_seq k)
      change leg c (i + Fin.ofNat n k) (φ_seq k, Hs (i + Fin.ofNat n k) (φ_seq k))
        (Θ_of h3 hb Hs hHs (i + Fin.ofNat n k) (φ_seq k),
          Hs (i + Fin.ofNat n (k + 1)) (Θ_of h3 hb Hs hHs (i + Fin.ofNat n k) (φ_seq k)))
        (τ_leg h2 h3 hb (i + Fin.ofNat n k) (φ_seq k))
      rw [fin_add_ofNat_mod]
      exact hspec
    have hfirst_n : first c i (c.chart i (x_seq 0)) (∑ k ∈ Finset.range n, t_seq k) :=
      h1.2 i x_seq t_seq hlegs
    have hsum_m := flow_sum_legs hf (fun k hk => hlegs k (lt_trans hk hm_lt))
    have hsum_n := flow_sum_legs hf hlegs
    set S_m : ℝ := ∑ k ∈ Finset.range m, t_seq k
    set S_n : ℝ := ∑ k ∈ Finset.range n, t_seq k
    have hxm : c.chart (i + Fin.ofNat n m) (x_seq m) = c.chart j (θ, Hs j θ) := by
      dsimp only [x_seq]; rw [hm_idx, hφ_m]
    have htm : t_seq m = τ_leg h2 h3 hb j θ := by dsimp only [t_seq]; rw [hm_idx, hφ_m]
    have hS_m_nn : 0 ≤ S_m := Finset.sum_nonneg fun k _ => (τ_leg_pos h2 h3 hb _ _).le
    have hS_mp1_le : S_m + t_seq m ≤ S_n := by
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_of_lt hm_lt))
        fun k _ _ => (τ_leg_pos h2 h3 hb _ _).le
    have hdom_u : (u, c.flow S_m (c.chart i (x_seq 0))) ∈ c.dom := by
      rw [hsum_m.2, hxm]
      have h0 := (hf.2.2.1 (c.chart j (θ, Hs j θ))).1
      have ht_dom := hleg.2.2.1.2.1
      rw [show τ_leg h2 h3 hb j θ = _ from rfl] at *
      exact (hf.2.2.1 (c.chart j (θ, Hs j θ))).2.2.out h0 ht_dom hu
    have hflow_eq : c.flow (S_m + u) (c.chart i (x_seq 0)) = c.flow u (c.chart j (θ, Hs j θ)) := by
      have hcoc := hf.2.2.2 S_m (c.chart i (x_seq 0)) hsum_m.1 u
      rw [← hcoc.2 (hcoc.1.mp hdom_u), hsum_m.2, hxm]
    have hu_nn : 0 ≤ u := hu.1
    have hu_le : u ≤ t_seq m := by rw [htm]; exact hu.2
    by_cases hzero : S_m + u = 0
    · have hSm0 : S_m = 0 := by linarith
      have hu0 : u = 0 := by linarith
      have hm0 : m = 0 := by
        by_contra hne
        have hpos : 0 < S_m := Finset.sum_pos (fun k _ => τ_leg_pos h2 h3 hb _ _)
          ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hne)⟩
        linarith
      have hji : j = i := by rw [← hm_idx, hm0, fin_add_ofNat_zero]
      subst hji; subst hu0
      rw [(hf.2.2.1 _).2.1]
      exact ⟨θ, rfl⟩
    · by_cases hfull : S_m + u = S_n
      · have hum : u = t_seq m := by linarith
        rw [← hflow_eq, hfull, hsum_n.2, fin_add_ofNat_n]
        exact ⟨(x_seq n).1, by simp [x_seq, fin_add_ofNat_n]⟩
      · have hpos : 0 < S_m + u := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
        have hlt : S_m + u < S_n := lt_of_le_of_ne (by linarith) hfull
        exact absurd (hflow_eq.symm ▸ hx_sec) (hfirst_n.2.2.2 (S_m + u) ⟨hpos, hlt⟩)
  · rintro _ ⟨θ, rfl⟩
    obtain ⟨t, ht⟩ := h2.1 i (θ, (Hs i θ).1, (Hs (i + 1) (Θ_of h3 hb Hs hHs i θ)).2)
      (pair_norm_le_one hHs i θ _)
    refine ⟨?_, ?_⟩
    · obtain ⟨φ, t', hleg⟩ := (H_star_carried h2 h3 hb).2 i |>.1 θ
      exact ⟨i, θ, φ, t', 0, hleg, ⟨le_rfl, hleg.2.2.1.1.le⟩, (hf.2.2.1 _).2.1.symm⟩
    · exact (hs i (θ, Hs i θ) (hHs.1 i θ).2).2.1.self_of_nhds

/-! ### Complete itinerary confinement and `visits` -/

lemma itinerary_on_H_star (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests)
    {γ : ℝ → M} {i : ℤ → Fin n} {x : ℤ → Point S U} {t : ℤ → ℝ}
    (hit : ∀ j, γ (t j) = c.chart (i j) (x j) ∧ i (j + 1) = i j + 1 ∧
      leg c (i j) (x j) (x (j + 1)) (t (j + 1) - t j)) :
    ∀ j, (x j).2 = H_star h3 hb (i j) (x j).1 := by
  set Hs := H_star h3 hb
  set Δ : ℝ := ⨆ j : ℤ, ‖(x j).2 - Hs (i j) (x j).1‖
  have hbdd : ∀ j : ℤ, ‖(x j).2 - Hs (i j) (x j).1‖ ≤ 2 := fun j =>
    (norm_sub_le _ _).trans (by
      have hx1 : ‖(x j).2‖ ≤ 1 := (hit j).2.2.1
      have hH1 : ‖Hs (i j) (x j).1‖ ≤ 1 := ((H_star_admissible h3 hb).1 (i j) (x j).1).2
      linarith)
  have hbd_set : BddAbove (range fun j : ℤ => ‖(x j).2 - Hs (i j) (x j).1‖) :=
    ⟨2, by rintro _ ⟨j, rfl⟩; exact hbdd j⟩
  have hpt : ∀ j : ℤ, ‖(x j).2 - Hs (i j) (x j).1‖ ≤ Δ := fun j => le_ciSup hbd_set j
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans (hpt 0)
  have hstep : ∀ j : ℤ, ‖(x j).2 - Hs (i j) (x j).1‖ ≤ b.q * Δ := by
    intro j
    refine max_le ?_ ?_
    · have hprev := (hit (j - 1)).2
      have hidx : i (j - 1) + 1 = i j := by
        have := hprev.1; simpa [sub_add_cancel] using this.symm
      have h := (leg_dist_H_star_le h2 h3 hb hprev.2 (hpt (j - 1))
        (by simpa [sub_add_cancel, hidx] using hpt j)).2
      simpa [sub_add_cancel, hidx] using h
    · have hcur := (hit j).2
      exact (leg_dist_H_star_le h2 h3 hb hcur.2 (hpt j)
        (by simpa [hcur.1] using hpt (j + 1))).1
  have hle : Δ ≤ b.q * Δ := ciSup_le hstep
  have hΔz : Δ = 0 := by nlinarith [bounds_q_lt_one hb]
  intro j
  have := hpt j; rw [hΔz] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

theorem itinerary_properties (hf : isFlow c V) (hs : sections c V)
    (h1 : firstHits c) (h2 : coverage c d) (h3 : estimates d b) (hb : b.tests)
    {γ : ℝ → M} (hit : itinerary c γ) :
    Set.range γ ⊆ suspension c (H_star h3 hb) ∧
      ∀ k : Fin n, visits c (H_star h3 hb) γ k ∧
        Set.range γ ∩ c.sectionSet k ⊆ trace c (H_star h3 hb) k := by
  set Hs := H_star h3 hb
  obtain ⟨hcomp, i, x, t, hseq⟩ := hit
  have hxH : ∀ j, (x j).2 = Hs (i j) (x j).1 := itinerary_on_H_star h2 h3 hb hseq
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := τ_leg_exists_min hs h1 h2 h3 hb
  have hdt : ∀ j : ℤ, δ₀ ≤ t (j + 1) - t j := fun j => by
    have hleg := (hseq j).2.2
    have hx_eq : x j = ((x j).1, Hs (i j) (x j).1) := Prod.ext rfl (hxH j)
    rw [hx_eq] at hleg
    rw [τ_leg_unique h2 h3 hb hleg]
    exact hδ₀_le (i j) (x j).1
  have ht_mono : StrictMono t := by
    intro a b hab
    have : ∀ k : ℕ, t a + (k : ℝ) * δ₀ ≤ t (a + (k : ℤ)) := by
      intro k; induction k with
      | zero => simp
      | succ m ih =>
        have h := hdt (a + (m : ℤ))
        push_cast
        have hadd : a + ((m : ℤ) + 1) = (a + (m : ℤ)) + 1 := by ring
        rw [hadd]; linarith
    have hk_pos : (0 : ℤ) < b - a := by omega
    have hk_eq : b = a + ((b - a).toNat : ℤ) := by omega
    have hk_ge1 : (1 : ℝ) ≤ ((b - a).toNat : ℝ) := by exact_mod_cast (by omega : 1 ≤ (b - a).toNat)
    have h := this (b - a).toNat
    rw [← hk_eq] at h
    nlinarith
  have ht_top' : Tendsto t atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_const_nhds (x := t 0)).add_atTop
        (tendsto_intCast_atTop_atTop.atTop_mul_const hδ₀_pos))
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with j hj
    induction j using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have h := hdt (m : ℤ)
      have ih' := ih (by omega)
      push_cast at *; linarith
    | pred m _ => omega
  have ht_bot' : Tendsto t atBot atBot := by
    have hneg : Tendsto (fun j : ℤ => t 0 + (j : ℝ) * δ₀) atBot atBot := by
      have h1 : Tendsto (fun j : ℤ => -((-j : ℤ) : ℝ) * δ₀) atBot atBot := by
        have := (tendsto_intCast_atTop_atTop.atTop_mul_const hδ₀_pos).comp tendsto_neg_atBot_atTop
        simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp this
      exact ((tendsto_const_nhds (x := t 0)).add_atBot h1).congr fun j => by push_cast; ring
    refine tendsto_atBot_mono' atBot ?_ hneg
    filter_upwards [eventually_le_atBot (0 : ℤ)] with j hj
    induction j using Int.induction_on with
    | zero => simp
    | succ m _ => omega
    | pred m ih =>
      have h := hdt (-(m : ℤ) - 1)
      have ih' := ih (by omega)
      have hsub : (-(m : ℤ) - 1) + 1 = -(m : ℤ) := by ring
      rw [hsub] at h; push_cast at *; linarith
  -- Helper: every `s : ℝ` lies in `[t j, t (j+1))` for some `j : ℤ`
  have hcover : ∀ s : ℝ, ∃ j : ℤ, t j ≤ s ∧ s < t (j + 1) := by
    intro s
    obtain ⟨a, ha⟩ := (Filter.eventually_atBot.mp (ht_bot'.eventually (eventually_le_atBot s)))
    obtain ⟨b, hb'⟩ := (Filter.eventually_atTop.mp (ht_top'.eventually (eventually_gt_atTop s)))
    let P : ℕ → Prop := fun m => s < t (a + (m : ℤ))
    have hPex : ∃ m : ℕ, P m := by
      refine ⟨(max b a - a).toNat, ?_⟩
      change s < t (a + ((max b a - a).toNat : ℤ))
      have heq : a + ((max b a - a).toNat : ℤ) = max b a := by omega
      rw [heq]; exact hb' (max b a) (le_max_left _ _)
    classical
    let m₀ := Nat.find hPex
    have hm₀ : s < t (a + (m₀ : ℤ)) := Nat.find_spec hPex
    cases hm : m₀ with
    | zero =>
      rw [hm] at hm₀; simp at hm₀
      exact absurd (ha a le_rfl) hm₀.not_ge
    | succ m =>
      have hprev : t (a + (m : ℤ)) ≤ s :=
        not_lt.mp (Nat.find_min hPex (by rw [show Nat.find hPex = m₀ from rfl, hm]; omega))
      rw [hm] at hm₀
      exact ⟨a + (m : ℤ), hprev, by
        push_cast at hm₀
        rwa [show a + ((m : ℤ) + 1) = a + (m : ℤ) + 1 by ring] at hm₀⟩
  have hsub_susp : Set.range γ ⊆ suspension c Hs := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨j, hj_lo, hj_hi⟩ := hcover s
    have hx_j : x j = ((x j).1, Hs (i j) (x j).1) := Prod.ext rfl (hxH j)
    have hx_j1 : x (j + 1) = ((x (j + 1)).1, Hs (i j + 1) (x (j + 1)).1) := by
      rw [← (hseq j).2.1]; exact Prod.ext rfl (hxH (j + 1))
    have hleg := (hseq j).2.2
    rw [hx_j, hx_j1] at hleg
    refine ⟨i j, (x j).1, (x (j + 1)).1, t (j + 1) - t j, s - t j, hleg,
      ⟨by linarith, by linarith⟩, ?_⟩
    rw [← hx_j, ← (hseq j).1, ← (hcomp (t j) (s - t j)).2, show t j + (s - t j) = s by ring]
  refine ⟨hsub_susp, fun k => ?_⟩
  refine ⟨?_, ?_⟩
  · -- `visits c Hs γ k`
    set r0 : ℕ := (k - i 0).val
    set j₀ : ℤ := (r0 : ℤ)
    have hij₀ : i j₀ = k := by
      have := fin_int_step (fun j => (hseq j).2.1) 0 r0
      simp only [zero_add] at this
      have hcast : Fin.ofNat n r0 = k - i 0 := by
        ext; change r0 % n = (k - i 0).val; exact Nat.mod_eq_of_lt (k - i 0).isLt
      rw [this, hcast, add_sub_cancel]
    let s_seq : ℤ → ℝ := fun m => t (j₀ + m * (n : ℤ))
    have hs_idx : ∀ m : ℤ, i (j₀ + m * (n : ℤ)) = k := by
      intro m
      induction m using Int.induction_on with
      | zero => simpa using hij₀
      | succ p ih =>
        rw [show j₀ + ((p : ℤ) + 1) * (n : ℤ) = (j₀ + (p : ℤ) * (n : ℤ)) + (n : ℤ) by ring,
            fin_int_step (fun j => (hseq j).2.1), ih, fin_add_ofNat_n]
      | pred p ih =>
        have hstep := fin_int_step (fun j => (hseq j).2.1) (j₀ + (-(p : ℤ) - 1) * (n : ℤ)) n
        rw [show j₀ + (-(p : ℤ) - 1) * (n : ℤ) + (n : ℤ) = j₀ + (-(p : ℤ)) * (n : ℤ) by ring,
            ih, fin_add_ofNat_n] at hstep
        exact hstep.symm
    have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast NeZero.pos n
    have hs_mono : StrictMono s_seq := fun a b hab => ht_mono (by nlinarith)
    have hs_top : Tendsto s_seq atTop atTop :=
      ht_top'.comp (tendsto_atTop_mono' atTop
        ((eventually_ge_atTop (0 : ℤ)).mono fun m hm => by dsimp only [id]; nlinarith)
        ((tendsto_const_nhds (x := j₀)).add_atTop tendsto_id))
    have hs_bot : Tendsto s_seq atBot atBot :=
      ht_bot'.comp (tendsto_atBot_mono' atBot
        ((eventually_le_atBot (0 : ℤ)).mono fun m hm => by dsimp only [id]; nlinarith)
        ((tendsto_const_nhds (x := j₀)).add_atBot tendsto_id))
    have hs_first : ∀ m : ℤ, first c k (γ (s_seq m)) (s_seq (m + 1) - s_seq m) := by
      intro m
      set a : ℤ := j₀ + m * (n : ℤ)
      have ha : i a = k := hs_idx m
      have hleg_n : ∀ r < n, leg c (k + Fin.ofNat n r) (x (a + r)) (x (a + (r + 1)))
          (t (a + (r + 1)) - t (a + r)) := by
        intro r _
        have hr_idx : i (a + (r : ℤ)) = k + Fin.ofNat n r := by
          rw [fin_int_step (fun j => (hseq j).2.1), ha]
        have h := (hseq (a + (r : ℤ))).2.2
        simpa [hr_idx, show a + (r : ℤ) + 1 = a + ((r + 1 : ℕ) : ℤ) by push_cast; ring] using h
      have hfn := h1.2 k (fun r => x (a + r)) (fun r => t (a + (r + 1)) - t (a + r)) hleg_n
      have hsum : ∑ r ∈ Finset.range n, (t (a + ((r : ℤ) + 1)) - t (a + (r : ℤ))) =
          t (a + (n : ℤ)) - t a := by
        have := Finset.sum_range_sub (fun r : ℕ => t (a + (r : ℤ))) n
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using this
      rw [hsum, show a + (n : ℤ) = j₀ + (m + 1) * (n : ℤ) by dsimp [a]; ring] at hfn
      have hγa : γ (s_seq m) = c.chart k (x a) := by
        have := (hseq a).1; rwa [ha] at this
      rw [Nat.cast_zero, add_zero, ← hγa] at hfn
      exact hfn
    have hs_trace : ∀ m : ℤ, γ (s_seq m) ∈ trace c Hs k := fun m => by
      have ha : i (j₀ + m * (n : ℤ)) = k := hs_idx m
      refine ⟨(x (j₀ + m * (n : ℤ))).1, ?_⟩
      have h := (hseq (j₀ + m * (n : ℤ))).1
      rw [ha] at h
      rw [show γ (s_seq m) = c.chart k (x (j₀ + m * (n : ℤ))) from h]
      dsimp only; congr 1; exact Prod.ext rfl (by rw [hxH, ha])
    refine ⟨s_seq, hs_mono, hs_top, hs_bot, fun s => ⟨?_, ?_⟩,
      fun m => ⟨hs_trace m, hs_first m⟩⟩
    · intro hs_sec
      obtain ⟨a, ha⟩ := Filter.eventually_atBot.mp (hs_bot.eventually (eventually_le_atBot s))
      obtain ⟨b, hb'⟩ := Filter.eventually_atTop.mp (hs_top.eventually (eventually_gt_atTop s))
      let P : ℕ → Prop := fun m => s < s_seq (a + (m : ℤ))
      have hPex : ∃ m : ℕ, P m :=
        ⟨(max b a - a).toNat, by
          change s < s_seq (a + ((max b a - a).toNat : ℤ))
          rw [show a + ((max b a - a).toNat : ℤ) = max b a by omega]
          exact hb' (max b a) (le_max_left _ _)⟩
      classical
      let m₀ := Nat.find hPex
      have hm₀ : s < s_seq (a + (m₀ : ℤ)) := Nat.find_spec hPex
      cases hm : m₀ with
      | zero =>
        rw [hm] at hm₀; simp at hm₀
        exact absurd (ha a le_rfl) hm₀.not_ge
      | succ m =>
        have hprev : s_seq (a + (m : ℤ)) ≤ s :=
          not_lt.mp (Nat.find_min hPex (by rw [show Nat.find hPex = m₀ from rfl, hm]; omega))
        rw [hm] at hm₀
        by_cases heq : s = s_seq (a + (m : ℤ))
        · exact ⟨a + (m : ℤ), heq.symm⟩
        · have hlt : 0 < s - s_seq (a + (m : ℤ)) := sub_pos.mpr (lt_of_le_of_ne hprev (Ne.symm heq))
          have hhi : s - s_seq (a + (m : ℤ)) < s_seq (a + (m : ℤ) + 1) - s_seq (a + (m : ℤ)) := by
            push_cast at hm₀
            rw [show a + ((m : ℤ) + 1) = a + (m : ℤ) + 1 by ring] at hm₀; linarith
          have hmem : c.flow (s - s_seq (a + (m : ℤ))) (γ (s_seq (a + (m : ℤ)))) ∈ c.sectionSet k := by
            rw [← (hcomp (s_seq (a + (m : ℤ))) (s - s_seq (a + (m : ℤ)))).2,
                show s_seq (a + (m : ℤ)) + (s - s_seq (a + (m : ℤ))) = s by ring]
            exact hs_sec
          exact absurd hmem ((hs_first (a + (m : ℤ))).2.2.2 _ ⟨hlt, hhi⟩)
    · rintro ⟨m, rfl⟩
      obtain ⟨θ, hθ⟩ := hs_trace m
      rw [← hθ]
      exact (hs k (θ, Hs k θ) (H_star_admissible h3 hb |>.1 k θ).2).2.1.self_of_nhds
  · rw [← suspension_inter_sectionSet hf hs h1 h2 h3 hb k]
    exact inter_subset_inter_left _ hsub_susp

end Circuit32.Proof
