module

public import Canard11.Proof.Families
public import I41.Common.Flow
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Global flow and return map for `Canard11.theorem_1_1`

We prove global existence and uniqueness for any globally Lipschitz autonomous
vector field on a complete normed space, define `flowSec`, `trajF`, and `P_ret`,
and verify joint smoothness (`P_ret_contDiff`) and `returns` for both
`F_witness` and `G_witness`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff NNReal

namespace Canard11.Proof

/-! ### Global ODE existence and uniqueness for globally Lipschitz autonomous fields -/

lemma exists_local_Icc_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {w : E → E} {K : ℝ≥0} (hw : LipschitzWith K w) (x : E) :
    let δ : ℝ := 1 / (2 * ((K : ℝ) + 1))
    ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Icc (-δ) δ, HasDerivWithinAt γ (w (γ t)) (Icc (-δ) δ) t := by
  intro δ
  have hδ : 0 < δ := by positivity
  set L : ℝ := 2 * (‖w x‖ + 1)
  have hL : 0 < L := by positivity
  set a : ℝ := L * δ
  have ha : 0 ≤ a := by positivity
  have hpl : IsPicardLindelof (fun _ y => w y) (tmin := -δ) (tmax := δ)
      ⟨0, by linarith, hδ.le⟩ x ⟨a, ha⟩ 0 ⟨L, hL.le⟩ K := by
    refine ⟨fun _ _ => hw.lipschitzOnWith, fun _ _ => continuousOn_const, ?_, ?_⟩
    · intro _ _ y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      change ‖y - x‖ ≤ a at hy
      have h1 : ‖w y - w x‖ ≤ (K : ℝ) * ‖y - x‖ := by
        simpa [dist_eq_norm] using hw.dist_le_mul y x
      have h2 : ‖w y‖ ≤ ‖w x‖ + (K : ℝ) * a := by
        have htri := norm_add_le (w x) (w y - w x)
        rw [add_sub_cancel] at htri
        have hmul := mul_le_mul_of_nonneg_left hy (NNReal.coe_nonneg K)
        linarith
      have hKa : (K : ℝ) * a ≤ L / 2 := by
        have hKδ : (K : ℝ) * δ ≤ 1 / 2 := by
          simp only [δ]
          rw [mul_div_assoc', mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [NNReal.coe_nonneg K]
        calc (K : ℝ) * a = (K : ℝ) * δ * L := by simp [a]; ring
          _ ≤ (1 / 2) * L := mul_le_mul_of_nonneg_right hKδ hL.le
          _ = L / 2 := by ring
      change ‖w y‖ ≤ L
      linarith
    · change L * max (δ - 0) (0 - -δ) ≤ a - 0
      simp [a, max_self]
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self le_rfl)

/-- Forward gluing of `n + 1` steps of length `δ` for a globally Lipschitz autonomous field. -/
lemma exists_fwd_Icc_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {w : E → E} {K : ℝ≥0} (hw : LipschitzWith K w) (x₀ : E) (n : ℕ) :
    let δ : ℝ := 1 / (2 * ((K : ℝ) + 1))
    ∃ γ : ℝ → E, γ 0 = x₀ ∧
      ∀ t ∈ Icc 0 (((n + 1 : ℕ) : ℝ) * δ),
        HasDerivWithinAt γ (w (γ t)) (Icc 0 (((n + 1 : ℕ) : ℝ) * δ)) t := by
  intro δ
  have hδ : 0 < δ := by positivity
  induction n with
  | zero =>
    obtain ⟨γ, hγ0, hγ⟩ := exists_local_Icc_of_lipschitz hw x₀
    refine ⟨γ, hγ0, fun t ht => ?_⟩
    simp only [Nat.reduceAdd, Nat.cast_one, one_mul] at ht ⊢
    exact (hγ t ⟨by linarith [ht.1], ht.2⟩).mono fun s hs => ⟨by linarith [hs.1], hs.2⟩
  | succ n ih =>
    obtain ⟨γ₁, hγ₁0, hγ₁⟩ := ih
    set T₁ : ℝ := ((n + 1 : ℕ) : ℝ) * δ
    set T₂ : ℝ := ((n + 2 : ℕ) : ℝ) * δ
    obtain ⟨γ₂, hγ₂0, hγ₂⟩ := exists_local_Icc_of_lipschitz hw (γ₁ T₁)
    have hT₁_nn : 0 ≤ T₁ := by positivity
    have hT₂_eq : T₂ = T₁ + δ := by simp [T₁, T₂]; ring
    let γ : ℝ → E := fun t => if t ≤ T₁ then γ₁ t else γ₂ (t - T₁)
    have hγ₁_eq : ∀ t ∈ Icc 0 T₁, γ t = γ₁ t := fun t ht => by
      simp [γ, ht.2]
    have hγ₂_eq : ∀ t ∈ Icc T₁ T₂, γ t = γ₂ (t - T₁) := by
      intro t ht
      by_cases hle : t ≤ T₁
      · have heq : t = T₁ := le_antisymm hle ht.1
        subst heq; simp [γ, hγ₂0]
      · simp [γ, hle]
    refine ⟨γ, by rw [hγ₁_eq 0 ⟨le_rfl, hT₁_nn⟩, hγ₁0], ?_⟩
    intro t ht
    have hstep2 : ∀ s ∈ Icc T₁ T₂, HasDerivWithinAt (fun r => γ₂ (r - T₁))
        (w (γ₂ (s - T₁))) (Icc T₁ T₂) s := by
      intro s hs
      have hsub : s - T₁ ∈ Icc (-δ) δ := ⟨by linarith [hs.1], by linarith [hs.2, hT₂_eq]⟩
      have hlin : HasDerivWithinAt (fun r : ℝ => r - T₁) 1 (Icc T₁ T₂) s :=
        ((hasDerivAt_id s).sub_const T₁).hasDerivWithinAt
      have hmaps : MapsTo (fun r : ℝ => r - T₁) (Icc T₁ T₂) (Icc (-δ) δ) :=
        fun r hr => ⟨by linarith [hr.1], by linarith [hr.2, hT₂_eq]⟩
      have hcomp := HasDerivWithinAt.scomp s (hγ₂ (s - T₁) hsub) hlin hmaps
      rw [one_smul] at hcomp
      exact hcomp
    by_cases hlt : t < T₁
    · have h1 := (hγ₁ t ⟨ht.1, hlt.le⟩).congr hγ₁_eq (hγ₁_eq t ⟨ht.1, hlt.le⟩)
      rw [← hγ₁_eq t ⟨ht.1, hlt.le⟩] at h1
      have hmem : Icc 0 T₁ ∈ 𝓝[Icc 0 T₂] t :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Icc 0 T₂) (Iio_mem_nhds hlt))
          fun s hs => ⟨hs.1.1, hs.2.le⟩
      exact h1.mono_of_mem_nhdsWithin hmem
    · by_cases hgt : T₁ < t
      · have h2 := (hstep2 t ⟨hgt.le, ht.2⟩).congr hγ₂_eq (hγ₂_eq t ⟨hgt.le, ht.2⟩)
        rw [← hγ₂_eq t ⟨hgt.le, ht.2⟩] at h2
        have hmem : Icc T₁ T₂ ∈ 𝓝[Icc 0 T₂] t :=
          Filter.mem_of_superset (inter_mem_nhdsWithin (Icc 0 T₂) (Ioi_mem_nhds hgt))
            fun s hs => ⟨hs.2.le, hs.1.2⟩
        exact h2.mono_of_mem_nhdsWithin hmem
      · have heq : t = T₁ := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst heq
        have h1 := (hγ₁ T₁ ⟨hT₁_nn, le_rfl⟩).congr hγ₁_eq (hγ₁_eq T₁ ⟨hT₁_nn, le_rfl⟩)
        rw [← hγ₁_eq T₁ ⟨hT₁_nn, le_rfl⟩] at h1
        have h2 := (hstep2 T₁ ⟨le_rfl, by linarith [hT₂_eq]⟩).congr hγ₂_eq
          (hγ₂_eq T₁ ⟨le_rfl, by linarith [hT₂_eq]⟩)
        rw [sub_self, hγ₂0, ← hγ₁_eq T₁ ⟨hT₁_nn, le_rfl⟩] at h2
        rw [← Icc_union_Icc_eq_Icc hT₁_nn (by linarith [hT₂_eq] : T₁ ≤ T₂)]
        exact h1.union h2

lemma exists_solution_on_Icc_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (x₀ : E) (T : ℝ) (hT : 0 < T) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t ∈ Icc (-T) T, HasDerivWithinAt γ (v (γ t)) (Icc (-T) T) t := by
  set δ : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  have hT_le : T ≤ ((n + 1 : ℕ) : ℝ) * δ := by
    have : T < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    push_cast; linarith
  have hneg_lip : LipschitzWith K (fun y => -v y) := by
    intro a b; simpa [edist_neg_neg] using hv a b
  obtain ⟨γf, hγf0, hγf⟩ := exists_fwd_Icc_of_lipschitz hv x₀ n
  obtain ⟨γb, hγb0, hγb⟩ := exists_fwd_Icc_of_lipschitz hneg_lip x₀ n
  let γ : ℝ → E := fun t => if 0 ≤ t then γf t else γb (-t)
  have hγ_pos : ∀ t ∈ Icc 0 T, γ t = γf t := fun t ht => by simp [γ, ht.1]
  have hγ_neg : ∀ t ∈ Icc (-T) 0, γ t = γb (-t) := by
    intro t ht
    by_cases h0 : 0 ≤ t
    · have heq : t = 0 := le_antisymm ht.2 h0
      subst heq; simp [γ, hγf0, hγb0]
    · simp [γ, h0]
  refine ⟨γ, by simp [γ, hγf0], ?_⟩
  intro t ht
  have hf_sub : ∀ s ∈ Icc 0 T, HasDerivWithinAt γf (v (γf s)) (Icc 0 T) s := fun s hs =>
    (hγf s ⟨hs.1, hs.2.trans hT_le⟩).mono (Icc_subset_Icc_right hT_le)
  have hb_sub : ∀ s ∈ Icc (-T) 0, HasDerivWithinAt (fun r => γb (-r)) (v (γb (-s))) (Icc (-T) 0) s := by
    intro s hs
    have hmaps : MapsTo (fun r : ℝ => -r) (Icc (-T) 0) (Icc 0 (((n + 1 : ℕ) : ℝ) * δ)) :=
      fun r hr => ⟨by linarith [hr.2], by linarith [hr.1, hT_le]⟩
    have hcomp := HasDerivWithinAt.scomp s
      (hγb (-s) ⟨by linarith [hs.2], by linarith [hs.1, hT_le]⟩)
      (hasDerivAt_neg s).hasDerivWithinAt hmaps
    rw [neg_one_smul, neg_neg] at hcomp
    exact hcomp
  by_cases hlt : t < 0
  · have h1 := (hb_sub t ⟨ht.1, hlt.le⟩).congr hγ_neg (hγ_neg t ⟨ht.1, hlt.le⟩)
    rw [← hγ_neg t ⟨ht.1, hlt.le⟩] at h1
    have hmem : Icc (-T) 0 ∈ 𝓝[Icc (-T) T] t :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Icc (-T) T) (Iio_mem_nhds hlt))
        fun s hs => ⟨hs.1.1, hs.2.le⟩
    exact h1.mono_of_mem_nhdsWithin hmem
  · by_cases hgt : 0 < t
    · have h1 := (hf_sub t ⟨hgt.le, ht.2⟩).congr hγ_pos (hγ_pos t ⟨hgt.le, ht.2⟩)
      rw [← hγ_pos t ⟨hgt.le, ht.2⟩] at h1
      have hmem : Icc 0 T ∈ 𝓝[Icc (-T) T] t :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Icc (-T) T) (Ioi_mem_nhds hgt))
          fun s hs => ⟨hs.2.le, hs.1.2⟩
      exact h1.mono_of_mem_nhdsWithin hmem
    · have heq : t = 0 := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst heq
      have h1 := (hb_sub 0 ⟨by linarith, le_rfl⟩).congr hγ_neg (hγ_neg 0 ⟨by linarith, le_rfl⟩)
      rw [neg_zero, hγb0, show x₀ = γ 0 by simp [γ, hγf0]] at h1
      have h2 := (hf_sub 0 ⟨le_rfl, hT.le⟩).congr hγ_pos (hγ_pos 0 ⟨le_rfl, hT.le⟩)
      rw [hγf0, show x₀ = γ 0 by simp [γ, hγf0]] at h2
      rw [← Icc_union_Icc_eq_Icc (by linarith : -T ≤ 0) hT.le]
      exact h1.union h2

lemma exists_unique_global_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (x₀ : E) :
    ∃! γ : ℝ → E, γ 0 = x₀ ∧ ∀ t, HasDerivAt γ (v (γ t)) t := by
  have hmem : ∀ n : ℕ, ∃ γ : ℝ → E, γ 0 = x₀ ∧
      ∀ t ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ),
        HasDerivWithinAt γ (v (γ t)) (Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)) t :=
    fun n => exists_solution_on_Icc_of_lipschitz hv x₀ (n + 1 : ℝ) (by positivity)
  choose γn hγn0 hγn using hmem
  have hagree : ∀ (n m : ℕ), n ≤ m → ∀ t ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ),
      γn n t = γn m t := by
    intro n m hnm
    have hsub : Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) ⊆ Icc (-(m + 1 : ℝ)) (m + 1 : ℝ) :=
      Icc_subset_Icc (by have : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm; linarith)
        (by have : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm; linarith)
    exact ODE_solution_unique_of_mem_Icc (v := fun _ => v) (s := fun _ => univ)
      (t₀ := (0 : ℝ))
      (fun _ _ => hv.lipschitzOnWith)
      ⟨by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith,
       by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith⟩
      (fun t ht => (hγn n t ht).continuousWithinAt)
      (fun t ht => (hγn n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ => trivial)
      (fun t ht => ((hγn m t (hsub ht)).mono hsub).continuousWithinAt)
      (fun t ht => ((hγn m t (hsub (Ioo_subset_Icc_self ht))).mono hsub).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ => trivial)
      (by rw [hγn0 n, hγn0 m])
  let γ : ℝ → E := fun t => γn ⌈|t|⌉₊ t
  have hγ_eq : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) → γ t = γn n t := by
    intro n t ht
    set k := ⌈|t|⌉₊
    have htk : t ∈ Icc (-(k + 1 : ℝ)) (k + 1 : ℝ) := by
      have habs : |t| ≤ (k : ℝ) := Nat.le_ceil |t|
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    rcases le_total k n with hkn | hnk
    · exact hagree k n hkn t htk
    · exact (hagree n k hnk t ht).symm
  have hγ0 : γ 0 = x₀ := by
    rw [hγ_eq 0 0 (by simp)]
    exact hγn0 0
  have hγd : ∀ t, HasDerivAt γ (v (γ t)) t := by
    intro t
    set n := ⌈|t|⌉₊
    have hlt : |t| < (n + 1 : ℝ) := lt_of_le_of_lt (Nat.le_ceil |t|) (by linarith)
    have hmem_oo : t ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := abs_lt.mp hlt
    have hmem_cc : t ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) := Ioo_subset_Icc_self hmem_oo
    have hd := (hγn n t hmem_cc).hasDerivAt (Icc_mem_nhds hmem_oo.1 hmem_oo.2)
    have hev : γ =ᶠ[𝓝 t] γn n :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem_oo) fun s hs =>
        hγ_eq n s (Ioo_subset_Icc_self hs)
    rw [hγ_eq n t hmem_cc]
    exact hd.congr_of_eventuallyEq hev
  refine ⟨γ, ⟨hγ0, hγd⟩, ?_⟩
  rintro η ⟨hη0, hηd⟩
  exact ODE_solution_unique_univ (v := fun _ => v) (s := fun _ => univ)
    (fun _ => hv.lipschitzOnWith)
    (fun t => ⟨hηd t, trivial⟩)
    (fun t => ⟨hγd t, trivial⟩)
    (hη0.trans hγ0.symm)

/-! ### Global flow of `speedSecF ε` and time-1 return map `P_ret` -/

/-- Global flow `flowSec ε t x` of the physical 4D transverse field `speedSecF ε`. -/
def flowSec (ε : ℝ) (t : ℝ) (x : Section) : Section :=
  (exists_unique_global_solution (speedSecF_global_lipschitz ε).choose_spec x).choose t

lemma flowSec_zero (ε : ℝ) (x : Section) : flowSec ε 0 x = x :=
  (exists_unique_global_solution (speedSecF_global_lipschitz ε).choose_spec x).choose_spec.1.1

lemma flowSec_hasDerivAt (ε : ℝ) (x : Section) (t : ℝ) :
    HasDerivAt (fun s => flowSec ε s x) (speedSecF ε (flowSec ε t x)) t :=
  (exists_unique_global_solution (speedSecF_global_lipschitz ε).choose_spec x).choose_spec.1.2 t

lemma flowSec_continuous (ε : ℝ) (x : Section) : Continuous (fun t => flowSec ε t x) :=
  continuous_iff_continuousAt.mpr fun t => (flowSec_hasDerivAt ε x t).continuousAt

lemma flowSec_unique (ε : ℝ) {γ : ℝ → Section} (hγ : ∀ t, HasDerivAt γ (speedSecF ε (γ t)) t)
    (x : Section) (h0 : γ 0 = x) : γ = fun t => flowSec ε t x :=
  (exists_unique_global_solution (speedSecF_global_lipschitz ε).choose_spec x).choose_spec.2 γ ⟨h0, hγ⟩

lemma flowSec_add (ε : ℝ) (s t : ℝ) (x : Section) :
    flowSec ε (s + t) x = flowSec ε s (flowSec ε t x) := by
  have h1 : ∀ r, HasDerivAt (fun u => flowSec ε (u + t) x) (speedSecF ε (flowSec ε (r + t) x)) r := by
    intro r
    have hcomp := HasDerivAt.scomp r
      (flowSec_hasDerivAt ε x (r + t)) ((hasDerivAt_id r).add_const t)
    simpa [Function.comp_def, one_smul] using hcomp
  have h := flowSec_unique ε h1 (flowSec ε t x) (by simp)
  exact congrFun h s

/-- Global lift trajectory of `speed F_witness ε` starting at `(θ, x)`. -/
def trajF (ε : ℝ) (θ : ℝ) (x : Section) (t : ℝ) : Lift :=
  (θ + t, flowSec ε t x)

lemma trajF_zero (ε : ℝ) (θ : ℝ) (x : Section) : trajF ε θ x 0 = (θ, x) := by
  simp [trajF, flowSec_zero]

lemma trajF_solution (ε : ℝ) (θ : ℝ) (x : Section) :
    solution (speed F_witness ε) (trajF ε θ x) := by
  intro t
  have h1 : HasDerivAt (fun s => θ + s) 1 t := (hasDerivAt_id t).const_add θ
  exact h1.prodMk (flowSec_hasDerivAt ε x t)

/-- Time-1 Poincaré return map for both `F_witness` and `G_witness` on `D_open`. -/
def P_ret (ε : ℝ) (x : Section) : Section := flowSec ε 1 x

/-- Helper: `I41.clampIcc` as a subtype equality on `[a, b]`. -/
lemma clampIcc_eq_mk {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b) :
    I41.clampIcc a b hab t = ⟨t, ht⟩ := by
  ext
  exact I41.clampIcc_of_mem hab ht

/-- Helper: uniqueness on `Icc 0 1` from `HasDerivWithinAt ... (Icc 0 1)` and initial match at `0`. -/
lemma eq_flowSec_on_Icc01 {ε : ℝ} {x : Section} {f : ℝ → Section}
    (hf0 : f 0 = x)
    (hfd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (speedSecF ε (f t)) (Icc 0 1) t) :
    EqOn f (fun t => flowSec ε t x) (Icc 0 1) := by
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => speedSecF ε) (s := fun _ => univ)
    (fun _ _ => (speedSecF_global_lipschitz ε).choose_spec.lipschitzOnWith)
    (fun t ht => (hfd t ht).continuousWithinAt)
    (fun t ht => (hfd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2))
        fun s hs => ⟨ht.1.trans hs.1, hs.2.le⟩))
    (fun _ _ => trivial)
    (flowSec_continuous ε x).continuousOn
    (fun t _ => (flowSec_hasDerivAt ε x t).hasDerivWithinAt)
    (fun _ _ => trivial)
    (by rw [hf0, flowSec_zero])

lemma flowSec_joint_contDiffAt (ε₀ : ℝ) (x₀ : Section) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Section => flowSec p.1 1 p.2) (ε₀, x₀) := by
  obtain ⟨sol⟩ := I41.exists_parametricODESolution (a := (0 : ℝ)) (b := (1 : ℝ))
    le_rfl zero_le_one isOpen_univ (speedSecF_contDiff.contDiffOn)
    (lam₀ := ε₀) (x₀ := x₀) (u₀ := fun t => flowSec ε₀ t x₀)
    (fun _ _ => trivial) (flowSec_zero ε₀ x₀)
    (fun t _ => (flowSec_hasDerivAt ε₀ x₀ t).hasDerivWithinAt)
  have hagree : (fun p : ℝ × Section => flowSec p.1 1 p.2) =ᶠ[𝓝 (ε₀, x₀)]
      fun p : ℝ × Section => sol.solMap p ⟨1, zero_le_one, le_rfl⟩ := by
    filter_upwards [sol.solMap_zero, sol.solMap_derivWithin] with p h0 hd
    have h0' : sol.solMap p ⟨0, le_rfl, zero_le_one⟩ = p.2 := h0 le_rfl zero_le_one
    have heq := eq_flowSec_on_Icc01 (ε := p.1) (x := p.2)
      (f := fun t => sol.solMap p (I41.clampIcc 0 1 zero_le_one t))
      (by rw [clampIcc_eq_mk zero_le_one ⟨le_rfl, zero_le_one⟩, h0'])
      (fun t ht => by
        have h := hd zero_le_one ⟨t, ht⟩
        rw [clampIcc_eq_mk zero_le_one ht]
        exact h)
    have h1 := heq ⟨zero_le_one, le_rfl⟩
    dsimp only at h1
    rw [clampIcc_eq_mk zero_le_one ⟨zero_le_one, le_rfl⟩] at h1
    exact h1.symm
  have hsm : ContDiffAt ℝ ∞ (fun p : ℝ × Section => sol.solMap p ⟨1, zero_le_one, le_rfl⟩) (ε₀, x₀) :=
    ((I41.evalCLM (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)).contDiff.contDiffAt.comp (ε₀, x₀)
      (sol.contDiff_solMap.of_le (by simp)))
  exact hsm.congr_of_eventuallyEq hagree

lemma P_ret_contDiff : ContDiff ℝ ∞ (Function.uncurry P_ret) :=
  contDiff_iff_contDiffAt.mpr fun p => flowSec_joint_contDiffAt p.1 p.2

/-- Exact trajectory stays in `D_open` for all `t ∈ [0, 1]` when `(ε, x)` is near `(0, 0)`. -/
lemma trajF_stays_in_D_open :
    ∀ᶠ p : ℝ × Section in 𝓝 (0, 0), ∀ t ∈ Icc (0 : ℝ) 1, flowSec p.1 t p.2 ∈ D_open := by
  obtain ⟨sol⟩ := I41.exists_parametricODESolution (a := (0 : ℝ)) (b := (1 : ℝ))
    le_rfl zero_le_one isOpen_univ (speedSecF_contDiff.contDiffOn)
    (lam₀ := (0 : ℝ)) (x₀ := (0 : Section)) (u₀ := fun _ => (0 : Section))
    (fun _ _ => trivial) rfl
    (fun t _ => by
      dsimp only [Function.uncurry]
      have : speedSecF 0 0 = 0 := by
        simp [speedSecF, fieldSecF, Yval, pFun_zero, pDeriv_zero]
      rw [this]; exact (hasDerivAt_const t (0 : Section)).hasDerivWithinAt)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp agree_F_G.1 0 agree_F_G.2.1
  have hnear : ∀ᶠ p : ℝ × Section in 𝓝 (0, 0), ‖sol.solMap p - sol.solMap (0, 0)‖ < δ := by
    have := sol.contDiff_solMap.continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds (sol.solMap (0, 0)) hδ)
    exact this.mono fun p hp => by simpa [Metric.mem_ball, dist_eq_norm] using hp
  filter_upwards [hnear, sol.solMap_zero, sol.solMap_derivWithin] with p hnp h0 hd
  have h0' : sol.solMap p ⟨0, le_rfl, zero_le_one⟩ = p.2 := h0 le_rfl zero_le_one
  have heq := eq_flowSec_on_Icc01 (ε := p.1) (x := p.2)
    (f := fun t => sol.solMap p (I41.clampIcc 0 1 zero_le_one t))
    (by rw [clampIcc_eq_mk zero_le_one ⟨le_rfl, zero_le_one⟩, h0'])
    (fun t ht => by
      have h := hd zero_le_one ⟨t, ht⟩
      rw [clampIcc_eq_mk zero_le_one ht]
      exact h)
  intro t ht
  have h1 := heq ht
  dsimp only at h1
  rw [clampIcc_eq_mk zero_le_one ht] at h1
  rw [← h1]
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  have hsol0 : sol.solMap (0, 0) ⟨t, ht⟩ = 0 := sol.solMap_self ⟨t, ht⟩
  have hle : ‖sol.solMap p ⟨t, ht⟩ - sol.solMap (0, 0) ⟨t, ht⟩‖ ≤
      ‖sol.solMap p - sol.solMap (0, 0)‖ :=
    ContinuousMap.norm_coe_le_norm (sol.solMap p - sol.solMap (0, 0)) ⟨t, ht⟩
  rw [hsol0, sub_zero] at hle
  exact hle.trans_lt hnp

lemma flight_F_of_in_D_open {ε : ℝ} {x : Section}
    (hstay : ∀ t ∈ Icc (0 : ℝ) 1, flowSec ε t x ∈ D_open) :
    flight (tube F_witness D_open P_ret ε) x 1 (trajF ε 0 x) := by
  refine ⟨one_pos, by simp [trajF, flowSec_zero], by simp [trajF, tube, P_ret], ?_⟩
  intro t ht
  exact ⟨hstay t ht, by simp [tube, speed, F_witness], trajF_solution ε 0 x t⟩

lemma flight_G_of_in_D_open {ε : ℝ} (hε : ε ∈ Ico 0 ε₀Val) {x : Section}
    (hstay : ∀ t ∈ Icc (0 : ℝ) 1, flowSec ε t x ∈ D_open) :
    flight (tube G_witness D_open P_ret ε) x 1 (trajF ε 0 x) := by
  refine ⟨one_pos, by simp [trajF, flowSec_zero], by simp [trajF, tube, P_ret], ?_⟩
  intro t ht
  have hmem := hstay t ht
  have hfg : G_witness ε (trajF ε 0 x t) = F_witness ε (trajF ε 0 x t) :=
    (((agree_F_G.2.2 _ hmem).2 ε hε (trajF ε 0 x t).1).1).symm
  have hsp : speed G_witness ε (trajF ε 0 x t) = speed F_witness ε (trajF ε 0 x t) := by
    simp [speed, hfg]
  refine ⟨hmem, ?_, ?_⟩
  · dsimp only [tube]; rw [hsp]; simp [speed, F_witness]
  · dsimp only [tube]; rw [hsp]; exact trajF_solution ε 0 x t

lemma returns_F : returns F_witness D_open P_ret := by
  filter_upwards [nhdsWithin_le_nhds trajF_stays_in_D_open] with p hp
  exact ⟨(P_ret_contDiff.contDiffAt.of_le (by simp)).contDiffWithinAt, 1, trajF p.1 0 p.2,
    flight_F_of_in_D_open hp⟩

lemma returns_G : returns G_witness D_open P_ret := by
  have hεlt : ∀ᶠ p : ℝ × Section in 𝓝[{p : ℝ × Section | 0 ≤ p.1}] (0, 0), p.1 ∈ Ico 0 ε₀Val := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds ε₀Val_pos)]
      with p h0 h1
    exact ⟨h0, h1⟩
  filter_upwards [hεlt, nhdsWithin_le_nhds trajF_stays_in_D_open] with p hε hp
  exact ⟨(P_ret_contDiff.contDiffAt.of_le (by simp)).contDiffWithinAt, 1, trajF p.1 0 p.2,
    flight_G_of_in_D_open hε hp⟩

end Canard11.Proof
