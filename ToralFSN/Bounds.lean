module

public import ToralFSN.Hadamard
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff
namespace ToralFSN

set_option linter.unusedSectionVars false

variable {E F P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Uniform derivative bound via 1D Taylor expansion and Vandermonde inversion. -/
theorem fderiv_bound_of_pow_bound {d : ℕ} (hd : 1 ≤ d) {f : E × P → F}
    (hs : SmoothNear f (0, 0))
    (hb : ∃ C > 0, ∀ᶠ q : E × P in 𝓝 (0, 0), ‖f q‖ ≤ C * ‖q.1‖ ^ (d + 1)) :
    ∃ C' > 0, ∀ᶠ q : E × P in 𝓝 (0, 0),
      ‖fderiv ℝ (fun u => f (u, q.2)) q.1‖ ≤ C' * ‖q.1‖ ^ d := by
  obtain ⟨C, hCpos, hC⟩ := hb
  have hcont_rem : ContinuousAt (fun q : E × P => ‖iteratedFDeriv ℝ (d + 1) f q‖) (0, 0) :=
    (hs.atBase.continuousAt_iteratedFDeriv (by simp : ((d + 1 : ℕ) : ℕ∞ω) ≤ ∞)).norm
  have hM : ∃ M > 0, ∀ᶠ q : E × P in 𝓝 (0, 0), ‖iteratedFDeriv ℝ (d + 1) f q‖ ≤ M := by
    refine ⟨‖iteratedFDeriv ℝ (d + 1) f (0, 0)‖ + 1, by positivity, ?_⟩
    filter_upwards [hcont_rem.eventually (gt_mem_nhds (lt_add_one _))] with q hq
    exact hq.le
  obtain ⟨M, hMpos, hMev⟩ := hM
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hs.and (hC.and hMev))
  let nodes : Fin (d + 1) → ℝ := fun i => (i.val : ℝ) / ((d + 1 : ℕ) : ℝ)
  have hnodes_inj : Function.Injective nodes := by
    intro i j hij
    have hpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have heq : (i.val : ℝ) = (j.val : ℝ) := by
      have := congrArg (· * ((d + 1 : ℕ) : ℝ)) hij
      dsimp only [nodes] at this
      rwa [div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at this
    exact Fin.ext (by exact_mod_cast heq)
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.vandermonde nodes
  have hdet : IsUnit V.det := by
    rw [isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hnodes_inj
  let Vinv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := V⁻¹
  have hVinv : Vinv * V = 1 := Matrix.nonsing_inv_mul V hdet
  let row1 : Fin (d + 1) → ℝ := fun i => Vinv ⟨1, by omega⟩ i
  let K_v : ℝ := ∑ i : Fin (d + 1), |row1 i|
  let C₀ : ℝ := C * (2 : ℝ) ^ (d + 1) + (d.factorial : ℝ)⁻¹ * M
  refine ⟨max 1 (K_v * C₀), by positivity, Metric.eventually_nhds_iff.mpr ⟨ρ / 2, half_pos hρ, fun q hq => ?_⟩⟩
  have hq_norm : ‖q.1‖ < ρ / 2 := by
    have := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using hq)
    simpa [dist_zero_right] using this
  have hq2_norm : dist q.2 0 < ρ / 2 := (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using hq)
  by_cases hu : q.1 = 0
  · have hzero : fderiv ℝ (fun u => f (u, q.2)) 0 = 0 := by
      have hslice : SmoothNear (fun u : E => f (u, q.2)) 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : E) (half_pos hρ)] with u hu'
        have hm : dist (u, q.2) (0, 0) < ρ := by
          rw [Prod.dist_eq]
          exact max_lt ((Metric.mem_ball.mp hu').trans (half_lt_self hρ)) (hq2_norm.trans (half_lt_self hρ))
        exact (hball hm).1.comp u (contDiffAt_id.prodMk contDiffAt_const)
      have hbigO : (fun u : E => f (u, q.2)) =O[𝓝 (0 : E)] fun u => ‖u‖ ^ (d + 1) := by
        refine Asymptotics.IsBigO.of_bound C ?_
        filter_upwards [Metric.ball_mem_nhds (0 : E) (half_pos hρ)] with u hu'
        have hm : dist (u, q.2) (0, 0) < ρ := by
          rw [Prod.dist_eq]
          exact max_lt ((Metric.mem_ball.mp hu').trans (half_lt_self hρ)) (hq2_norm.trans (half_lt_self hρ))
        simpa [abs_of_nonneg (by positivity : 0 ≤ ‖u‖ ^ (d + 1))] using (hball hm).2.1
      have h1 := diag_iteratedFDeriv_zero_of_isBigO hslice hbigO 1 hd
      apply ContinuousLinearMap.ext; intro v
      simpa [iteratedFDeriv_one_apply] using h1 v
    simp [hu, hzero]
  · have hr_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hu
    let r := ‖q.1‖
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · let w : E := ‖v‖⁻¹ • v
      have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hstep_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, dist (q.1 + (s * r) • w, q.2) (0, 0) < ρ := by
        intro s hs'
        rw [Prod.dist_eq]
        refine max_lt ?_ (hq2_norm.trans (half_lt_self hρ))
        rw [dist_zero_right]
        have hnorm_sr : ‖(s * r) • w‖ ≤ r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs'.1 hr_pos.le), hw_norm, mul_one]
          exact mul_le_of_le_one_left hr_pos.le hs'.2
        calc ‖q.1 + (s * r) • w‖ ≤ ‖q.1‖ + ‖(s * r) • w‖ := norm_add_le _ _
          _ ≤ r + r := add_le_add_right hnorm_sr r
          _ < ρ / 2 + ρ / 2 := add_lt_add hq_norm hq_norm
          _ = ρ := add_halves ρ
      have hf_slice : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ContDiffAt ℝ ((d : ℕ∞ω) + 1) (fun u : E => f (u, q.2)) (q.1 + s • (r • w)) := by
        intro s hs'
        rw [smul_smul]
        have hm := hstep_mem s hs'
        exact ((hball hm).1.comp (q.1 + (s * r) • w) (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
      let poly : Fin (d + 1) → F := fun j =>
        (j.val.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j.val (fun u => f (u, q.2)) q.1 (fun _ => r • w)
      have hq_norm : ‖q.1‖ < ρ / 2 := by
        have := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using hq)
        simpa [dist_zero_right] using this
      have hP_bd : ∀ i : Fin (d + 1), ‖∑ j : Fin (d + 1), (nodes i ^ j.val) • poly j‖ ≤ C₀ * r ^ (d + 1) := by
        intro i
        have hsi_mem : nodes i ∈ Set.Icc (0 : ℝ) 1 := by
          have hpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
          exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
            (div_le_one hpos).mpr (by exact_mod_cast i.isLt.le)⟩
        have ht_eq := map_add_eq_sum_add_integral_iteratedFDeriv (n := d)
          (f := fun u : E => f (u, q.2)) (x := q.1) (y := (nodes i * r) • w) (fun t ht => by
            have hts : t * nodes i ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg ht.1 hsi_mem.1, (mul_le_mul ht.2 hsi_mem.2 hsi_mem.1 zero_le_one).trans (by norm_num)⟩
            simpa [smul_smul, mul_assoc] using hf_slice (t * nodes i) hts)
        have hsum_eq : ∑ j ∈ Finset.range (d + 1),
            (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j (fun u => f (u, q.2)) q.1
              (fun _ => (nodes i * r) • w) =
            ∑ j : Fin (d + 1), (nodes i ^ j.val) • poly j := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hhom : iteratedFDeriv ℝ j.val (fun u => f (u, q.2)) q.1 (fun _ => (nodes i * r) • w) =
              (nodes i ^ j.val) • iteratedFDeriv ℝ j.val (fun u => f (u, q.2)) q.1 (fun _ => r • w) := by
            have h1 := (iteratedFDeriv ℝ j.val (fun u => f (u, q.2)) q.1).map_smul_univ
              (fun _ => nodes i) (fun _ => r • w)
            simp only [Finset.prod_const, Finset.card_fin] at h1
            have hfn : (fun _ : Fin j.val => (nodes i * r) • w) =
                fun _ => nodes i • (r • w) := funext fun _ => mul_smul (nodes i) r w
            rw [hfn]; exact h1
          dsimp only [poly]
          rw [hhom, smul_smul, mul_comm, ← smul_smul]
        rw [hsum_eq] at ht_eq
        have hsub_eq : ∑ j : Fin (d + 1), (nodes i ^ j.val) • poly j =
            f (q.1 + (nodes i * r) • w, q.2) - (d.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
              (1 - t) ^ d • iteratedFDeriv ℝ (d + 1) (fun u => f (u, q.2))
                (q.1 + t • ((nodes i * r) • w)) (fun _ => (nodes i * r) • w) :=
          eq_sub_of_add_eq ht_eq.symm
        rw [hsub_eq]
        have hfb : ‖f (q.1 + (nodes i * r) • w, q.2)‖ ≤ C * (2 : ℝ) ^ (d + 1) * r ^ (d + 1) := by
          have hbd := (hball (hstep_mem (nodes i) hsi_mem)).2.1
          have hn_le : ‖q.1 + (nodes i * r) • w‖ ≤ 2 * r := by
            calc ‖q.1 + (nodes i * r) • w‖ ≤ ‖q.1‖ + ‖(nodes i * r) • w‖ := norm_add_le _ _
              _ = r + nodes i * r := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsi_mem.1 hr_pos.le),
                    hw_norm, mul_one]
              _ ≤ r + 1 * r := add_le_add_right (mul_le_mul_of_nonneg_right hsi_mem.2 hr_pos.le) r
              _ = 2 * r := by ring
          have hpow_le := pow_le_pow_left₀ (norm_nonneg _) hn_le (d + 1)
          rw [mul_pow] at hpow_le
          calc ‖f (q.1 + (nodes i * r) • w, q.2)‖
              ≤ C * ‖q.1 + (nodes i * r) • w‖ ^ (d + 1) := hbd
            _ ≤ C * ((2 : ℝ) ^ (d + 1) * r ^ (d + 1)) := mul_le_mul_of_nonneg_left hpow_le hCpos.le
            _ = C * (2 : ℝ) ^ (d + 1) * r ^ (d + 1) := by ring
        have hrem_pt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            ‖(1 - t) ^ d • iteratedFDeriv ℝ (d + 1) (fun u => f (u, q.2))
              (q.1 + t • ((nodes i * r) • w)) (fun _ => (nodes i * r) • w)‖ ≤ M * r ^ (d + 1) := by
          intro t ht
          rw [Set.uIcc_of_le zero_le_one] at ht
          have hts : t * nodes i ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg ht.1 hsi_mem.1, (mul_le_mul ht.2 hsi_mem.2 hsi_mem.1 zero_le_one).trans (by norm_num)⟩
          have hpt_bd : ‖iteratedFDeriv ℝ (d + 1) (fun u => f (u, q.2))
              (q.1 + t • ((nodes i * r) • w))‖ ≤ M := by
            have hclm : ‖iteratedFDeriv ℝ (d + 1) (fun u => f (u, q.2))
                (q.1 + (t * nodes i * r) • w)‖ ≤
                ‖iteratedFDeriv ℝ (d + 1) f (q.1 + (t * nodes i * r) • w, q.2)‖ := by
              have hdiff := (hball (hstep_mem (t * nodes i) hts)).1
              let emb : E →L[ℝ] E × P := ContinuousLinearMap.inl ℝ E P
              have hemb_norm : ‖emb‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [emb, Prod.norm_def]
              have hcomp : iteratedFDeriv ℝ (d + 1) (fun u => f (u, q.2)) (q.1 + (t * nodes i * r) • w) =
                  (iteratedFDeriv ℝ (d + 1) f (q.1 + (t * nodes i * r) • w, q.2)).compContinuousLinearMap
                    (fun _ => emb) := by
                let x₀ := q.1 + (t * nodes i * r) • w
                let sSet : Set (E × P) := Metric.ball (0, 0) ρ
                have hs_on : ContDiffOn ℝ ((d + 1 : ℕ) : ℕ∞ω) f sSet :=
                  fun z hz => ((hball (Metric.mem_ball.mp hz)).1.of_le (by simp)).contDiffWithinAt
                have hsm_shift : ContDiffOn ℝ ((d + 1 : ℕ) : ℕ∞ω)
                    (fun z : E × P => f ((0, q.2) + z)) ((fun z => (0, q.2) + z) ⁻¹' sSet) :=
                  hs_on.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
                let tSet := (fun z : E × P => (0, q.2) + z) ⁻¹' sSet
                have ht_open : IsOpen tSet := Metric.isOpen_ball.preimage (continuous_const.add continuous_id)
                have hpre_open : IsOpen (emb ⁻¹' tSet) := ht_open.preimage emb.continuous
                have hx_mem : emb x₀ ∈ tSet := by
                  change (0, q.2) + emb x₀ ∈ sSet
                  have harg : (0, q.2) + emb x₀ = (x₀, q.2) := by ext <;> simp [emb]
                  rw [harg]
                  exact Metric.mem_ball.mpr (hstep_mem (t * nodes i) hts)
                have h_eq1 : iteratedFDeriv ℝ (d + 1) (fun u : E => f (u, q.2)) x₀ =
                    iteratedFDerivWithin ℝ (d + 1) ((fun z : E × P => f ((0, q.2) + z)) ∘ emb)
                      (emb ⁻¹' tSet) x₀ := by
                  have hfn : (fun u : E => f (u, q.2)) = (fun z : E × P => f ((0, q.2) + z)) ∘ emb := by
                    funext u; simp [emb]
                  rw [hfn, iteratedFDerivWithin_of_isOpen (d + 1) hpre_open hx_mem]
                rw [h_eq1, emb.iteratedFDerivWithin_comp_right hsm_shift ht_open.uniqueDiffOn
                  hpre_open.uniqueDiffOn hx_mem le_rfl,
                  iteratedFDerivWithin_of_isOpen (d + 1) ht_open hx_mem,
                  iteratedFDeriv_comp_add_left]
                rw [show (0, q.2) + emb x₀ = (q.1 + (t * nodes i * r) • w, q.2) by
                  ext <;> simp [emb, x₀]]
              rw [hcomp]
              exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
                (by simp only [Finset.prod_const, Finset.card_fin]
                    exact mul_le_of_le_one_right (norm_nonneg _)
                      (pow_le_one₀ (norm_nonneg _) hemb_norm))
            rw [show t • ((nodes i * r) • w) = (t * nodes i * r) • w by rw [smul_smul]; congr 1; ring]
            exact hclm.trans (hball (hstep_mem (t * nodes i) hts)).2.2
          have hn_vec : ‖(nodes i * r) • w‖ ≤ r := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsi_mem.1 hr_pos.le), hw_norm, mul_one]
            exact mul_le_of_le_one_left hr_pos.le hsi_mem.2
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [ht.2]) _)]
          have h1d : (1 - t) ^ d ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
          have hml := (iteratedFDeriv ℝ (d + 1) (fun u => f (u, q.2))
            (q.1 + t • ((nodes i * r) • w))).le_opNorm (fun _ => (nodes i * r) • w)
          simp only [Finset.prod_const, Finset.card_fin] at hml
          have hpow_vec := pow_le_pow_left₀ (norm_nonneg _) hn_vec (d + 1)
          calc (1 - t) ^ d * ‖iteratedFDeriv ℝ (d + 1) (fun u => f (u, q.2))
                  (q.1 + t • ((nodes i * r) • w)) (fun _ => (nodes i * r) • w)‖
              ≤ 1 * (M * r ^ (d + 1)) := mul_le_mul h1d (hml.trans
                  (mul_le_mul hpt_bd hpow_vec (by positivity) hMpos.le)) (norm_nonneg _) zero_le_one
            _ = M * r ^ (d + 1) := one_mul _
        have hint_bd : ‖(d.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
            (1 - t) ^ d • iteratedFDeriv ℝ (d + 1) (fun u => f (u, q.2))
              (q.1 + t • ((nodes i * r) • w)) (fun _ => (nodes i * r) • w)‖ ≤
            (d.factorial : ℝ)⁻¹ * M * r ^ (d + 1) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hni := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * r ^ (d + 1))
            (fun t ht => hrem_pt t (Set.uIoc_subset_uIcc ht))
          simp only [sub_zero, abs_one, mul_one] at hni
          calc (d.factorial : ℝ)⁻¹ * _ ≤ (d.factorial : ℝ)⁻¹ * (M * r ^ (d + 1)) :=
                mul_le_mul_of_nonneg_left hni (by positivity)
            _ = _ := by ring
        exact (norm_sub_le _ _).trans ((add_le_add hfb hint_bd).trans_eq (by dsimp [C₀]; ring))
      have hpoly1 : poly ⟨1, by omega⟩ = ∑ i : Fin (d + 1),
          row1 i • ∑ j : Fin (d + 1), (nodes i ^ j.val) • poly j := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hentry : ∀ j : Fin (d + 1), ∑ i : Fin (d + 1), row1 i * nodes i ^ j.val =
            if j = ⟨1, by omega⟩ then (1 : ℝ) else 0 := by
          intro j
          have h := congrFun (congrFun hVinv ⟨1, by omega⟩) j
          simpa [Matrix.mul_apply, V, Matrix.vandermonde_apply, row1, Matrix.one_apply, eq_comm] using h
        symm
        calc ∑ j : Fin (d + 1), ∑ i : Fin (d + 1), (row1 i * nodes i ^ j.val) • poly j
            = ∑ j : Fin (d + 1), (∑ i : Fin (d + 1), row1 i * nodes i ^ j.val) • poly j := by
                refine Finset.sum_congr rfl fun j _ => (Finset.sum_smul).symm
          _ = ∑ j : Fin (d + 1), (if j = ⟨1, by omega⟩ then (1 : ℝ) else 0) • poly j := by
                refine Finset.sum_congr rfl fun j _ => by rw [hentry j]
          _ = poly ⟨1, by omega⟩ := by simp
      have hbd1 : ‖poly ⟨1, by omega⟩‖ ≤ K_v * C₀ * r ^ (d + 1) := by
        rw [hpoly1]
        calc ‖∑ i : Fin (d + 1), row1 i • ∑ j : Fin (d + 1), (nodes i ^ j.val) • poly j‖
            ≤ ∑ i : Fin (d + 1), ‖row1 i • ∑ j : Fin (d + 1), (nodes i ^ j.val) • poly j‖ :=
                norm_sum_le _ _
          _ ≤ ∑ i : Fin (d + 1), |row1 i| * (C₀ * r ^ (d + 1)) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (hP_bd i) (abs_nonneg _)
          _ = K_v * C₀ * r ^ (d + 1) := by rw [← Finset.sum_mul]; dsimp [K_v]; ring
      have hp1_eq : ‖poly ⟨1, by omega⟩‖ = r * ‖fderiv ℝ (fun u => f (u, q.2)) q.1 w‖ := by
        have hr_pos' : 0 < r := hr_pos
        simp only [poly, Fin.val_mk, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
          iteratedFDeriv_one_apply, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos']
      have hbd1' : r * ‖fderiv ℝ (fun u => f (u, q.2)) q.1 w‖ ≤ r * (K_v * C₀ * r ^ d) := by
        rw [← hp1_eq]; exact hbd1.trans_eq (by rw [pow_succ']; ring)
      have hw_bd : ‖fderiv ℝ (fun u => f (u, q.2)) q.1 w‖ ≤ K_v * C₀ * r ^ d :=
        le_of_mul_le_mul_left hbd1' hr_pos
      have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have hmax : K_v * C₀ * r ^ d ≤ max 1 (K_v * C₀) * r ^ d :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have h1 : ‖fderiv ℝ (fun u => f (u, q.2)) q.1 v‖ = ‖v‖ * ‖fderiv ℝ (fun u => f (u, q.2)) q.1 w‖ := by
        conv_lhs => rw [hv_eq]
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)]
      rw [h1]
      exact (mul_le_mul_of_nonneg_left (hw_bd.trans hmax) (norm_nonneg v)).trans_eq (by ring)

/-- One-step reduction for spatial derivative bounds. -/
private lemma fderiv_step_smooth_and_bound {d : ℕ} (hd : 1 ≤ d)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : E × P → G} (hs : SmoothNear f (0, 0))
    (hb : ∃ C > 0, ∀ᶠ q : E × P in 𝓝 (0, 0), ‖f q‖ ≤ C * ‖q.1‖ ^ (d + 1)) :
    SmoothNear (fun q : E × P => fderiv ℝ (fun u => f (u, q.2)) q.1) (0, 0) ∧
    (∃ C' > 0, ∀ᶠ q : E × P in 𝓝 (0, 0),
      ‖fderiv ℝ (fun u => f (u, q.2)) q.1‖ ≤ C' * ‖q.1‖ ^ d) := by
  refine ⟨?_, fderiv_bound_of_pow_bound hd hs hb⟩
  have hbase : SmoothNear (fun q : E × P => (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ E P)) (0, 0) :=
    hs.mono fun q hq => (hq.fderiv_right (by simp)).clm_comp contDiffAt_const
  have hdf_eq : ∀ᶠ q : E × P in 𝓝 (0, 0),
      fderiv ℝ (fun u => f (u, q.2)) q.1 = (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ E P) := by
    filter_upwards [hs] with q hq
    have harg : (0, q.2) + (ContinuousLinearMap.inl ℝ E P) q.1 = q := by ext <;> simp
    have hf_d : HasFDerivAt f (fderiv ℝ f q) ((0, q.2) + (ContinuousLinearMap.inl ℝ E P) q.1) := by
      rw [harg]; exact (hq.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hf_d.comp q.1
      ((hasFDerivAt_const (0, q.2) q.1).add (ContinuousLinearMap.inl ℝ E P).hasFDerivAt)
    have h2 : HasFDerivAt (fun u : E => f (u, q.2))
        ((fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ E P)) q.1 := by
      refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp)).congr_fderiv ?_
      simp
    exact h2.fderiv
  filter_upwards [hbase, hdf_eq.eventually_nhds] with q h1 h2
  exact h1.congr_of_eventuallyEq h2

/-- Iterated spatial derivative bounds of orders 0, 1, 2, 3 from a degree-`(d+1)` vanishing bound. -/
theorem iteratedFDeriv_bounds_le3 {d : ℕ} (hd : 3 ≤ d) {f : E × P → F}
    (hs : SmoothNear f (0, 0))
    (hb : ∃ C > 0, ∀ᶠ q : E × P in 𝓝 (0, 0), ‖f q‖ ≤ C * ‖q.1‖ ^ (d + 1)) :
    (∃ C0 > 0, ∀ᶠ q : E × P in 𝓝 (0, 0), ‖f q‖ ≤ C0 * ‖q.1‖ ^ (d + 1)) ∧
    (∃ C1 > 0, ∀ᶠ q : E × P in 𝓝 (0, 0),
      ‖iteratedFDeriv ℝ 1 (fun u => f (u, q.2)) q.1‖ ≤ C1 * ‖q.1‖ ^ d) ∧
    (∃ C2 > 0, ∀ᶠ q : E × P in 𝓝 (0, 0),
      ‖iteratedFDeriv ℝ 2 (fun u => f (u, q.2)) q.1‖ ≤ C2 * ‖q.1‖ ^ (d - 1)) ∧
    (∃ C3 > 0, ∀ᶠ q : E × P in 𝓝 (0, 0),
      ‖iteratedFDeriv ℝ 3 (fun u => f (u, q.2)) q.1‖ ≤ C3 * ‖q.1‖ ^ (d - 2)) := by
  obtain ⟨hs1, h1⟩ := fderiv_step_smooth_and_bound (by omega : 1 ≤ d) hs hb
  have hb1 : ∃ C > 0, ∀ᶠ q : E × P in 𝓝 (0, 0),
      ‖fderiv ℝ (fun u => f (u, q.2)) q.1‖ ≤ C * ‖q.1‖ ^ ((d - 1) + 1) := by
    obtain ⟨C, hCp, hC⟩ := h1
    exact ⟨C, hCp, hC.mono fun q hq => by simpa [show d - 1 + 1 = d by omega] using hq⟩
  obtain ⟨hs2, h2⟩ := fderiv_step_smooth_and_bound (by omega : 1 ≤ d - 1) hs1 hb1
  have hb2 : ∃ C > 0, ∀ᶠ q : E × P in 𝓝 (0, 0),
      ‖fderiv ℝ (fun u => fderiv ℝ (fun w => f (w, q.2)) u) q.1‖ ≤ C * ‖q.1‖ ^ ((d - 2) + 1) := by
    obtain ⟨C, hCp, hC⟩ := h2
    exact ⟨C, hCp, hC.mono fun q hq => by simpa [show d - 2 + 1 = d - 1 by omega] using hq⟩
  obtain ⟨_, h3⟩ := fderiv_step_smooth_and_bound (by omega : 1 ≤ d - 2) hs2 hb2
  refine ⟨hb, ?_, ?_, ?_⟩
  · obtain ⟨C, hCp, hC⟩ := h1
    exact ⟨C, hCp, hC.mono fun q hq => by rwa [norm_iteratedFDeriv_one]⟩
  · obtain ⟨C, hCp, hC⟩ := h2
    exact ⟨C, hCp, hC.mono fun q hq => by
      have : ‖iteratedFDeriv ℝ 2 (fun u => f (u, q.2)) q.1‖ =
          ‖fderiv ℝ (fun u => fderiv ℝ (fun w => f (w, q.2)) u) q.1‖ := by
        rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
      rw [this]; exact hq⟩
  · obtain ⟨C, hCp, hC⟩ := h3
    exact ⟨C, hCp, hC.mono fun q hq => by
      have e1 : ‖iteratedFDeriv ℝ 3 (fun u => f (u, q.2)) q.1‖ =
          ‖iteratedFDeriv ℝ 2 (fun u => fderiv ℝ (fun w => f (w, q.2)) u) q.1‖ :=
        (norm_iteratedFDeriv_fderiv (n := 2)).symm
      have e2 : ‖iteratedFDeriv ℝ 2 (fun u => fderiv ℝ (fun w => f (w, q.2)) u) q.1‖ =
          ‖iteratedFDeriv ℝ 1 (fun u => fderiv ℝ (fun v => fderiv ℝ (fun w => f (w, q.2)) v) u) q.1‖ :=
        (norm_iteratedFDeriv_fderiv (n := 1)).symm
      rw [e1, e2, norm_iteratedFDeriv_one]; exact hq⟩

end ToralFSN
