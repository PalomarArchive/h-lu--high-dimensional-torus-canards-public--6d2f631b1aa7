module

public import I41.Common.Flow

@[expose] public section

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
open Set Filter Topology
namespace I41

lemma periodicize_closed_curve
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {field : E → E} {u : ℝ → E} {T : ℝ}
    (hT : 0 < T)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt u (field (u t)) (Set.Icc 0 T) t)
    (hclose : u T = u 0) :
    ∃ γ : ℝ → E,
      (∀ t, HasDerivAt γ (field (γ t)) t) ∧
      (∀ t, γ (t + T) = γ t) ∧
      Set.range γ = u '' Set.Icc 0 T ∧
      γ 0 = u 0 := by
  let γ : ℝ → E := fun t => u (Int.fract (t / T) * T)
  have hTne : T ≠ 0 := ne_of_gt hT
  have harg_mem : ∀ t : ℝ, Int.fract (t / T) * T ∈ Set.Icc (0 : ℝ) T := by
    intro t
    constructor
    · exact mul_nonneg (Int.fract_nonneg _) hT.le
    · simpa only [mul_one, one_mul] using (mul_lt_mul_of_pos_right (Int.fract_lt_one (t / T)) hT).le
  have hγ_periodic : ∀ t : ℝ, γ (t + T) = γ t := by
    intro t
    dsimp [γ]
    congr 1
    have hdiv : (t + T) / T = t / T + 1 := by field_simp
    rw [hdiv, Int.fract_add_one]
  have hγ_range : Set.range γ = u '' Set.Icc 0 T := by
    apply Set.Subset.antisymm
    · rintro z ⟨t, rfl⟩
      exact ⟨Int.fract (t / T) * T, harg_mem t, rfl⟩
    · rintro z ⟨r, hr, rfl⟩
      by_cases hlt : r < T
      · refine ⟨r, ?_⟩
        dsimp [γ]
        have hfloor : ⌊r / T⌋ = (0 : ℤ) := by
          apply Int.floor_eq_on_Ico 0
          simpa only [Set.mem_Ico, Int.cast_zero, Int.cast_one, zero_add] using
            (show 0 ≤ r / T ∧ r / T < 1 from
              ⟨div_nonneg hr.1 hT.le, (div_lt_iff₀ hT).2 (by linarith)⟩)
        change u (Int.fract (r / T) * T) = u r
        rw [show Int.fract (r / T) = r / T - (⌊r / T⌋ : ℝ) by rfl, hfloor]
        congr 1
        field_simp
        simp
      · have hr_eq : r = T := le_antisymm hr.2 (not_lt.1 hlt)
        subst r
        refine ⟨0, ?_⟩
        dsimp [γ]
        simp [Int.fract, hclose]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (field (γ t)) t := by
    intro t
    by_cases hni : t / T ≠ (⌊t / T⌋ : ℝ)
    · let n : ℤ := ⌊t / T⌋
      have hnlo : (n : ℝ) < t / T := by
        dsimp [n]
        exact lt_of_le_of_ne (Int.floor_le _) (Ne.symm hni)
      have hnhi : t / T < (n : ℝ) + 1 := by
        dsimp [n]
        exact Int.lt_floor_add_one _
      have hmem : (fun r : ℝ => r / T) ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1) ∈ 𝓝 t := by
        apply (continuousAt_id.div continuousAt_const hTne).preimage_mem_nhds
        exact Ico_mem_nhds hnlo hnhi
      have harg_eq : Int.fract (t / T) * T = t - (n : ℝ) * T := by
        change (t / T - (n : ℝ)) * T = t - (n : ℝ) * T
        field_simp
      have hnonneg : 0 < t - (n : ℝ) * T := by
        apply sub_pos.mpr
        have h := (lt_div_iff₀ hT).1 hnlo
        simpa [n] using h
      have hltT : t - (n : ℝ) * T < T := by
        apply (sub_lt_iff_lt_add).2
        rw [add_comm]
        have h := (div_lt_iff₀ hT).1 hnhi
        change t < (n : ℝ) * T + T
        calc
          t < ((n : ℝ) + 1) * T := h
          _ = (n : ℝ) * T + T := by ring
      have harg_mem : t - (n : ℝ) * T ∈ Set.Icc (0 : ℝ) T := ⟨hnonneg.le, hltT.le⟩
      have harg_nhds : Set.Icc (0 : ℝ) T ∈ 𝓝 (t - (n : ℝ) * T) :=
        Icc_mem_nhds hnonneg hltT
      have hu_at : HasDerivAt u (field (u (t - (n : ℝ) * T))) (t - (n : ℝ) * T) :=
        (hu (t - (n : ℝ) * T) harg_mem).hasDerivAt harg_nhds
      have hinner : HasDerivAt (fun r : ℝ => r - (n : ℝ) * T) 1 t := by
        simpa only [id_eq] using (hasDerivAt_id t).sub_const ((n : ℝ) * T)
      have hbranch := hu_at.scomp t hinner
      have hevent : γ =ᶠ[𝓝 t] (fun r => u (r - (n : ℝ) * T)) := by
        filter_upwards [hmem] with r hr
        have hfloor : ⌊r / T⌋ = n := Int.floor_eq_on_Ico n _ hr
        change u (Int.fract (r / T) * T) = u (r - (n : ℝ) * T)
        rw [show Int.fract (r / T) = r / T - (⌊r / T⌋ : ℝ) by rfl, hfloor]
        congr 1
        field_simp
      have hbranch' : HasDerivAt (fun r => u (r - (n : ℝ) * T))
          (field (u (t - (n : ℝ) * T))) t := by
        simpa only [Function.comp_def, one_smul] using hbranch
      have hγ_t_eq : γ t = u (t - (n : ℝ) * T) := by
        dsimp [γ]
        rw [harg_eq]
      rw [hγ_t_eq]
      exact hbranch'.congr_of_eventuallyEq hevent
    · let n : ℤ := ⌊t / T⌋
      have hn_eq : t / T = (n : ℝ) := by
        dsimp [n] at hni ⊢
        exact not_not.mp hni
      have ht_eq : t = (n : ℝ) * T := (div_eq_iff hTne).1 hn_eq
      have hγ_t : γ t = u 0 := by
        dsimp [γ]
        rw [hn_eq]
        rw [show Int.fract (n : ℝ) = 0 by simp]
        simp
      have hleft_inner : HasDerivWithinAt
          (fun r : ℝ => r - ((n : ℝ) - 1) * T) 1 (Set.Icc (t - T / 2) t) t := by
        simpa only [id_eq] using (hasDerivWithinAt_id t (Set.Icc (t - T / 2) t)).sub_const (((n : ℝ) - 1) * T)
      have hleft_arg : t - ((n : ℝ) - 1) * T = T := by
        rw [← hn_eq]
        field_simp
        ring
      have hleft_maps : Set.MapsTo (fun r : ℝ => r - ((n : ℝ) - 1) * T)
          (Set.Icc (t - T / 2) t) (Set.Icc 0 T) := by
        intro r hr
        have hlow : (n : ℝ) - 1 ≤ r / T := by
          apply (le_div_iff₀ hT).2
          linarith [hr.1, ht_eq, hT]
        have hhigh : r / T ≤ (n : ℝ) := by
          apply (div_le_iff₀ hT).2
          linarith [hr.2, ht_eq]
        have hlo := (le_div_iff₀ hT).1 hlow
        have hhi := (div_le_iff₀ hT).1 hhigh
        change 0 ≤ r - ((n : ℝ) - 1) * T ∧ r - ((n : ℝ) - 1) * T ≤ T
        constructor <;> linarith
      have hleft_branch := (hu T ⟨by linarith [hT], le_rfl⟩).scomp_of_eq t hleft_inner hleft_maps hleft_arg.symm
      have hleft_branch' : HasDerivWithinAt
          (fun r => u (r - ((n : ℝ) - 1) * T)) (field (u T))
          (Set.Icc (t - T / 2) t) t := by
        simpa only [Function.comp_def, one_smul] using hleft_branch
      have hleft_deriv : HasDerivWithinAt γ (field (γ t))
          (Set.Icc (t - T / 2) t) t := by
        have hbase : field (γ t) = field (u T) := by rw [hγ_t, hclose]
        rw [hbase]
        refine hleft_branch'.congr_of_eventuallyEq_of_mem ?_ ⟨by linarith, le_rfl⟩
        filter_upwards [self_mem_nhdsWithin] with r hr
        by_cases hrt : r = t
        · subst hrt
          rw [hγ_t, hleft_arg, hclose]
        · have hrt' : r < t := lt_of_le_of_ne hr.2 hrt
          have hquot : r / T ∈ Set.Ico ((n : ℝ) - 1) (n : ℝ) := by
            constructor
            · apply (le_div_iff₀ hT).2
              linarith [hr.1, ht_eq, hT]
            · exact (div_lt_iff₀ hT).2 (by linarith [hrt', ht_eq])
          have hfloor : ⌊r / T⌋ = n - 1 := by
            apply Int.floor_eq_on_Ico (n - 1)
            simpa only [Int.cast_sub, Int.cast_one, sub_add_cancel] using hquot
          change u (Int.fract (r / T) * T) = u (r - ((n : ℝ) - 1) * T)
          rw [show Int.fract (r / T) = r / T - (⌊r / T⌋ : ℝ) by rfl, hfloor]
          congr 1
          field_simp
          norm_num [Int.cast_sub]
      have hright_inner : HasDerivWithinAt
          (fun r : ℝ => r - (n : ℝ) * T) 1 (Set.Icc t (t + T / 2)) t := by
        simpa only [id_eq] using (hasDerivWithinAt_id t (Set.Icc t (t + T / 2))).sub_const ((n : ℝ) * T)
      have hright_arg : t - (n : ℝ) * T = 0 := by
        rw [← hn_eq]
        field_simp
        ring
      have hright_maps : Set.MapsTo (fun r : ℝ => r - (n : ℝ) * T)
          (Set.Icc t (t + T / 2)) (Set.Icc 0 T) := by
        intro r hr
        have hlow : (n : ℝ) ≤ r / T := by
          apply (le_div_iff₀ hT).2
          linarith [hr.1, ht_eq]
        have hhigh : r / T ≤ (n : ℝ) + 1 := by
          apply (div_le_iff₀ hT).2
          linarith [hr.2, ht_eq, hT]
        have hlo := (le_div_iff₀ hT).1 hlow
        have hhi := (div_le_iff₀ hT).1 hhigh
        change 0 ≤ r - (n : ℝ) * T ∧ r - (n : ℝ) * T ≤ T
        constructor <;> linarith
      have hright_branch := (hu 0 ⟨le_rfl, by linarith [hT]⟩).scomp_of_eq t hright_inner hright_maps hright_arg.symm
      have hright_branch' : HasDerivWithinAt
          (fun r => u (r - (n : ℝ) * T)) (field (u 0))
          (Set.Icc t (t + T / 2)) t := by
        simpa only [Function.comp_def, one_smul] using hright_branch
      have hright_deriv : HasDerivWithinAt γ (field (γ t))
          (Set.Icc t (t + T / 2)) t := by
        have hbase : field (γ t) = field (u 0) := by rw [hγ_t]
        rw [hbase]
        refine hright_branch'.congr_of_eventuallyEq_of_mem ?_ ⟨le_rfl, by linarith⟩
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hquot : r / T ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
          constructor
          · apply (le_div_iff₀ hT).2
            linarith [hr.1, ht_eq]
          · apply (div_lt_iff₀ hT).2
            have hrt : r < t + T := by linarith [hr.2, hT]
            linarith [hrt, ht_eq]
        have hfloor : ⌊r / T⌋ = n := by
          apply Int.floor_eq_on_Ico n
          exact hquot
        change u (Int.fract (r / T) * T) = u (r - (n : ℝ) * T)
        rw [show Int.fract (r / T) = r / T - (⌊r / T⌋ : ℝ) by rfl, hfloor]
        congr 1
        field_simp
      have hunion_mem : Set.Icc (t - T / 2) t ∪ Set.Icc t (t + T / 2) ∈ 𝓝 t := by
        rw [show Set.Icc (t - T / 2) t ∪ Set.Icc t (t + T / 2) =
            Set.Icc (t - T / 2) (t + T / 2) by
          ext r
          simp only [Set.mem_union, Set.mem_Icc]
          constructor
          · intro h
            rcases h with h | h <;> constructor <;> linarith
          · intro h
            by_cases hrt : r ≤ t
            · exact Or.inl ⟨h.1, hrt⟩
            · exact Or.inr ⟨le_of_not_ge hrt, h.2⟩]
        exact Icc_mem_nhds (by linarith [hT]) (by linarith [hT])
      exact (hleft_deriv.union hright_deriv).hasDerivAt hunion_mem
  have hγ_zero : γ 0 = u 0 := by
    dsimp [γ]
    simp [Int.fract]
  exact ⟨γ, hγ_deriv, hγ_periodic, hγ_range, hγ_zero⟩

end I41
