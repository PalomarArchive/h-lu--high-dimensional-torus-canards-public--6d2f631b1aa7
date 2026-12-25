module

public import Canard11.Proof.Bump
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Witness families `F_witness` and `G_witness` for `Canard11.theorem_1_1`

We define the explicit decoupled globally Lipschitz 5D autonomous families
on `Lift = ℝ × (ℝ × ℝ) × (ℝ × ℝ)` with exact invariants `Y = 0`, `z = 0`, `g = 0`,
and verify `smooth`, `flat`, `agree`, and global boundedness/Lipschitz estimates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace Canard11.Proof

/-- Parameter upper bound. -/
def ε₀Val : ℝ := 1 / 100

lemma ε₀Val_pos : 0 < ε₀Val := by unfold ε₀Val; norm_num

/-- Vertical displacement from the layer surface `y = pFun u`. -/
def Yval (u y : ℝ) : ℝ := y - pFun u

/-- Local polynomial `P(u, z, ε) = (R^2 - ε^2)(4ε^2 - R^2)` around `(-4ε, 4ε)`. -/
def rSq (u z ε : ℝ) : ℝ := (u + 4 * ε) ^ 2 + (z - 4 * ε) ^ 2
def pPoly (u z ε : ℝ) : ℝ := (rSq u z ε - ε ^ 2) * (4 * ε ^ 2 - rSq u z ε)

/-- Polynomial slow velocities near `u = 0`. -/
def uPoly (u z ε : ℝ) : ℝ :=
  -z * (z - 4 * ε) + z * (u + 4 * ε) * pPoly u z ε + (pPoly u z ε) ^ 2

def zPoly (u z ε : ℝ) : ℝ :=
  z * (u + 4 * ε) + z * (z - 4 * ε) * pPoly u z ε

/-- Globalized `1`-periodic slow velocities. -/
def Uglob (u z ε : ℝ) : ℝ :=
  chi u * uPoly (uLoc u) z ε + (1 - chi u)

def Zglob (u z ε : ℝ) : ℝ :=
  chi u * zPoly (uLoc u) z ε

/-- Smooth `1`-periodic coefficient such that `Zglob u z ε = z * Zcoeff u z ε`. -/
def Zcoeff (u z ε : ℝ) : ℝ :=
  chi u * ((uLoc u + 4 * ε) + (z - 4 * ε) * pPoly (uLoc u) z ε)

lemma Zglob_eq_mul_Zcoeff (u z ε : ℝ) : Zglob u z ε = z * Zcoeff u z ε := by
  simp only [Zglob, Zcoeff, zPoly]; ring

/-- Reduced 4D transverse vector field for `F_witness` (independent of `θ`). -/
def fieldSecF (ε : ℝ) (x : Section) : Section :=
  let u := x.1.1
  let g := x.1.2
  let y := x.2.1
  let z := x.2.2
  let e := eta y z
  ((e * (Yval u y + ε * Uglob u z ε), -g),
   (e * pDeriv u * Uglob u z ε, e * Zglob u z ε))

/-- Physical 4D transverse vector field of `F_witness`. -/
def speedSecF (ε : ℝ) (x : Section) : Section :=
  let w := fieldSecF ε x
  (w.1, ε • w.2)

/-- Unscaled witness family `F_witness` (note `speed` multiplies the `.2.2` component by `ε`). -/
def F_witness : Family :=
  fun ε x => (1, fieldSecF ε x.2)

/-- Unscaled witness family `G_witness`, differing only by `flatGlue ε * psi u` in `ġ`. -/
def G_witness : Family :=
  fun ε x =>
    let w := F_witness ε x
    (w.1, (w.2.1.1, w.2.1.2 + flatGlue ε * psi x.2.1.1), w.2.2)

/-- Common agreement neighborhood of `(0, 0)` on the section `θ = 0`. -/
def D_open : Set Section :=
  {x | |x.1.1| < 1 / 8 ∧ |x.1.2| < 1 / 4 ∧ |x.2.1| < 1 / 4 ∧ |x.2.2| < 1 / 4}

/-! ### Periodicity and smoothness -/

lemma periodic_int_add {f : ℝ → ℝ} (hf : Function.Periodic f 1) (m : ℤ) (u : ℝ) :
    f (u + (m : ℝ)) = f u := by
  simpa using hf.int_mul m u

lemma Uglob_periodic (z ε : ℝ) : Function.Periodic (fun u => Uglob u z ε) 1 := by
  intro u; simp only [Uglob, chi_periodic u, uLoc_periodic u]

lemma Zglob_periodic (z ε : ℝ) : Function.Periodic (fun u => Zglob u z ε) 1 := by
  intro u; simp only [Zglob, chi_periodic u, uLoc_periodic u]

lemma Zcoeff_periodic (z ε : ℝ) : Function.Periodic (fun u => Zcoeff u z ε) 1 := by
  intro u; simp only [Zcoeff, chi_periodic u, uLoc_periodic u]

lemma Uglob_contDiff : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Uglob p.1 p.2.1 p.2.2) := by
  rw [contDiff_iff_contDiffAt]
  intro ⟨u, z, ε⟩
  by_cases h : |uLoc u| < 1 / 2
  · have hu : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => uLoc p.1) (u, z, ε) :=
      (uLoc_contDiffAt_of_abs_lt_half h).comp (u, z, ε) contDiffAt_fst
    have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => chi p.1) (u, z, ε) :=
      chi_contDiff.contDiffAt.comp (u, z, ε) contDiffAt_fst
    have hz : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) (u, z, ε) := contDiffAt_snd.fst
    have he : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) (u, z, ε) := contDiffAt_snd.snd
    have hr : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => rSq (uLoc p.1) p.2.1 p.2.2) (u, z, ε) :=
      ((hu.add (contDiffAt_const.mul he)).pow 2).add ((hz.sub (contDiffAt_const.mul he)).pow 2)
    have hP : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => pPoly (uLoc p.1) p.2.1 p.2.2) (u, z, ε) :=
      (hr.sub (he.pow 2)).mul ((contDiffAt_const.mul (he.pow 2)).sub hr)
    have huP : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => uPoly (uLoc p.1) p.2.1 p.2.2) (u, z, ε) :=
      ((hz.neg.mul (hz.sub (contDiffAt_const.mul he))).add
        ((hz.mul (hu.add (contDiffAt_const.mul he))).mul hP)).add (hP.pow 2)
    exact (hc.mul huP).add (contDiffAt_const.sub hc)
  · have hhalf : |uLoc u| = 1 / 2 := le_antisymm (uLoc_abs_le_half u) (le_of_not_gt h)
    have hopen : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (u, z, ε), 3 / 16 < |uLoc p.1| :=
      continuous_fst.continuousAt.tendsto.eventually
        (eventually_abs_uLoc_gt_of_eq_half hhalf (by norm_num))
    have heq : (fun p : ℝ × ℝ × ℝ => Uglob p.1 p.2.1 p.2.2) =ᶠ[𝓝 (u, z, ε)] fun _ => (1 : ℝ) :=
      hopen.mono fun p hp => by simp [Uglob, chi_eq_zero_of_abs_ge hp.le]
    exact contDiffAt_const.congr_of_eventuallyEq heq

lemma Zcoeff_contDiff : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Zcoeff p.1 p.2.1 p.2.2) := by
  rw [contDiff_iff_contDiffAt]
  intro ⟨u, z, ε⟩
  by_cases h : |uLoc u| < 1 / 2
  · have hu : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => uLoc p.1) (u, z, ε) :=
      (uLoc_contDiffAt_of_abs_lt_half h).comp (u, z, ε) contDiffAt_fst
    have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => chi p.1) (u, z, ε) :=
      chi_contDiff.contDiffAt.comp (u, z, ε) contDiffAt_fst
    have hz : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) (u, z, ε) := contDiffAt_snd.fst
    have he : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) (u, z, ε) := contDiffAt_snd.snd
    have hr : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => rSq (uLoc p.1) p.2.1 p.2.2) (u, z, ε) :=
      ((hu.add (contDiffAt_const.mul he)).pow 2).add ((hz.sub (contDiffAt_const.mul he)).pow 2)
    have hP : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => pPoly (uLoc p.1) p.2.1 p.2.2) (u, z, ε) :=
      (hr.sub (he.pow 2)).mul ((contDiffAt_const.mul (he.pow 2)).sub hr)
    exact hc.mul ((hu.add (contDiffAt_const.mul he)).add
      ((hz.sub (contDiffAt_const.mul he)).mul hP))
  · have hhalf : |uLoc u| = 1 / 2 := le_antisymm (uLoc_abs_le_half u) (le_of_not_gt h)
    have hopen : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (u, z, ε), 3 / 16 < |uLoc p.1| :=
      continuous_fst.continuousAt.tendsto.eventually
        (eventually_abs_uLoc_gt_of_eq_half hhalf (by norm_num))
    have heq : (fun p : ℝ × ℝ × ℝ => Zcoeff p.1 p.2.1 p.2.2) =ᶠ[𝓝 (u, z, ε)] fun _ => (0 : ℝ) :=
      hopen.mono fun p hp => by simp [Zcoeff, chi_eq_zero_of_abs_ge hp.le]
    exact contDiffAt_const.congr_of_eventuallyEq heq

lemma Zglob_contDiff : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Zglob p.1 p.2.1 p.2.2) := by
  have heq : (fun p : ℝ × ℝ × ℝ => Zglob p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ => p.2.1 * Zcoeff p.1 p.2.1 p.2.2 :=
    funext fun p => Zglob_eq_mul_Zcoeff p.1 p.2.1 p.2.2
  rw [heq]
  exact contDiff_snd.fst.mul Zcoeff_contDiff

lemma fieldSecF_contDiff : ContDiff ℝ ∞ (Function.uncurry fieldSecF) := by
  have hε : ContDiff ℝ ∞ (fun p : ℝ × Section => p.1) := contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : ℝ × Section => p.2.1.1) := contDiff_snd.fst.fst
  have hg : ContDiff ℝ ∞ (fun p : ℝ × Section => p.2.1.2) := contDiff_snd.fst.snd
  have hy : ContDiff ℝ ∞ (fun p : ℝ × Section => p.2.2.1) := contDiff_snd.snd.fst
  have hz : ContDiff ℝ ∞ (fun p : ℝ × Section => p.2.2.2) := contDiff_snd.snd.snd
  have he : ContDiff ℝ ∞ (fun p : ℝ × Section => eta p.2.2.1 p.2.2.2) :=
    eta_contDiff.comp (hy.prodMk hz)
  have hY : ContDiff ℝ ∞ (fun p : ℝ × Section => Yval p.2.1.1 p.2.2.1) :=
    hy.sub (pFun_contDiff.comp hu)
  have hU : ContDiff ℝ ∞ (fun p : ℝ × Section => Uglob p.2.1.1 p.2.2.2 p.1) :=
    Uglob_contDiff.comp (hu.prodMk (hz.prodMk hε))
  have hZ : ContDiff ℝ ∞ (fun p : ℝ × Section => Zglob p.2.1.1 p.2.2.2 p.1) :=
    Zglob_contDiff.comp (hu.prodMk (hz.prodMk hε))
  have hp' : ContDiff ℝ ∞ (fun p : ℝ × Section => pDeriv p.2.1.1) :=
    pDeriv_contDiff.comp hu
  exact ((he.mul (hY.add (hε.mul hU))).prodMk hg.neg).prodMk
    (((he.mul hp').mul hU).prodMk (he.mul hZ))

lemma speedSecF_contDiff : ContDiff ℝ ∞ (Function.uncurry speedSecF) :=
  fieldSecF_contDiff.fst.prodMk (contDiff_fst.smul fieldSecF_contDiff.snd)

lemma F_witness_contDiff : ContDiff ℝ ∞ (Function.uncurry F_witness) :=
  contDiff_const.prodMk (fieldSecF_contDiff.comp (contDiff_fst.prodMk contDiff_snd.snd))

lemma G_witness_contDiff : ContDiff ℝ ∞ (Function.uncurry G_witness) := by
  have hF := F_witness_contDiff
  have hpert : ContDiff ℝ ∞ (fun p : ℝ × Lift => flatGlue p.1 * psi p.2.2.1.1) :=
    (flatGlue_contDiff.comp contDiff_fst).mul (psi_contDiff.comp contDiff_snd.snd.fst.fst)
  exact hF.fst.prodMk ((hF.snd.fst.fst.prodMk (hF.snd.fst.snd.add hpert)).prodMk hF.snd.snd)

lemma coe_unitAddCircle_eq_iff (a b : ℝ) :
    (a : UnitAddCircle) = (b : UnitAddCircle) ↔ ∃ k : ℤ, a = b + (k : ℝ) := by
  constructor
  · intro h
    have hmem : -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.eq.mp h
    rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hk ⊢
    linarith
  · rintro ⟨k, rfl⟩
    rw [QuotientAddGroup.eq]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]; ring

lemma project_eq_iff (x y : Lift) :
    project x = project y ↔
      (∃ k : ℤ, x.1 = y.1 + (k : ℝ)) ∧ (∃ m : ℤ, x.2.1.1 = y.2.1.1 + (m : ℝ)) ∧
      x.2.1.2 = y.2.1.2 ∧ x.2.2 = y.2.2 := by
  simp only [project, Prod.mk.injEq, coe_unitAddCircle_eq_iff]

lemma F_witness_descends (ε : ℝ) (x y : Lift) (h : project x = project y) :
    F_witness ε x = F_witness ε y := by
  rcases (project_eq_iff x y).mp h with ⟨_, ⟨m, hm⟩, hg, hyz⟩
  simp only [F_witness, fieldSecF, Yval, hm, hg, hyz,
    periodic_int_add pFun_periodic m,
    periodic_int_add pDeriv_periodic m,
    periodic_int_add (Uglob_periodic y.2.2.2 ε) m,
    periodic_int_add (Zglob_periodic y.2.2.2 ε) m]

lemma G_witness_descends (ε : ℝ) (x y : Lift) (h : project x = project y) :
    G_witness ε x = G_witness ε y := by
  have hF := F_witness_descends ε x y h
  rcases (project_eq_iff x y).mp h with ⟨_, ⟨m, hm⟩, _, _⟩
  simp only [G_witness, hF, hm, periodic_int_add psi_periodic m]

lemma smooth_F_witness : smooth F_witness ε₀Val :=
  ⟨F_witness_contDiff.contDiffOn, fun ε _ x y h => F_witness_descends ε x y h⟩

lemma smooth_G_witness : smooth G_witness ε₀Val :=
  ⟨G_witness_contDiff.contDiffOn, fun ε _ x y h => G_witness_descends ε x y h⟩

lemma flat_F_G : flat F_witness G_witness := by
  intro x j
  set v : Lift := ((0 : ℝ), ((0 : ℝ), psi x.2.1.1), ((0 : ℝ), (0 : ℝ)))
  have heq : (fun ε => speed G_witness ε x) =
      fun ε => speed F_witness ε x + flatGlue ε • v := by
    funext ε
    ext <;> simp [speed, G_witness, F_witness, v]
  have hsm_F : ContDiff ℝ ∞ (fun ε => speed F_witness ε x) := by
    have hF : ContDiff ℝ ∞ (fun ε => F_witness ε x) :=
      F_witness_contDiff.comp (contDiff_id.prodMk (contDiff_const (c := x)))
    exact hF.fst.prodMk (hF.snd.fst.prodMk (contDiff_id.smul hF.snd.snd))
  have hsm_G : ContDiff ℝ ∞ (fun ε => speed G_witness ε x) := by
    have hG : ContDiff ℝ ∞ (fun ε => G_witness ε x) :=
      G_witness_contDiff.comp (contDiff_id.prodMk (contDiff_const (c := x)))
    exact hG.fst.prodMk (hG.snd.fst.prodMk (contDiff_id.smul hG.snd.snd))
  have hsm_p : ContDiff ℝ ∞ (fun ε : ℝ => flatGlue ε • v) :=
    ContDiff.smul flatGlue_contDiff contDiff_const
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
        (hsm_F.contDiffAt.of_le (by simp)) (by simp),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
        (hsm_G.contDiffAt.of_le (by simp)) (by simp)]
  have hadd : iteratedDeriv j (fun ε => speed G_witness ε x) 0 =
      iteratedDeriv j (fun ε => speed F_witness ε x) 0 +
      iteratedDeriv j (fun ε => flatGlue ε • v) 0 := by
    rw [heq]
    exact iteratedDeriv_add (hsm_F.contDiffAt.of_le (by simp))
      (hsm_p.contDiffAt.of_le (by simp))
  have hzero : iteratedDeriv j (fun ε => flatGlue ε • v) 0 = 0 := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
      (hsm_p.contDiffAt.of_le (by simp)) (by simp)]
    have hcongr : EqOn (fun ε => flatGlue ε • v) (fun _ => (0 : Lift)) (Iic 0) :=
      fun ε hε => by simp [flatGlue_eq_zero hε]
    rw [iteratedDerivWithin_congr hcongr (by simp),
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
          ((contDiff_const (c := (0 : Lift)) (n := (∞ : ℕ∞ω))).contDiffAt.of_le (by simp))
          (by simp)]
    cases j with
    | zero => simp
    | succ k => simp
  rw [hadd, hzero, add_zero]

lemma agree_F_G : agree F_witness G_witness ε₀Val D_open := by
  refine ⟨?_, ?_, ?_⟩
  · exact (isOpen_lt (continuous_fst.fst.abs) continuous_const).inter
      ((isOpen_lt (continuous_fst.snd.abs) continuous_const).inter
        ((isOpen_lt (continuous_snd.fst.abs) continuous_const).inter
          (isOpen_lt (continuous_snd.snd.abs) continuous_const)))
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  · intro x hx
    refine ⟨by linarith [hx.1], fun ε _ θ => ⟨?_, by simp [speed, F_witness]⟩⟩
    have hpsi : psi x.1.1 = 0 := psi_eq_zero_of_local (by linarith [hx.1])
    simp [G_witness, hpsi]

/-! ### Exact linear-ODE invariants (`Yval`, `z`, `g`) -/

/-- A scalar function satisfying `f'(t) = a(t) * f(t)` with continuous `a` vanishes
at one point iff it vanishes everywhere. -/
lemma linear_ode_zero_iff {f a : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hf : ∀ t, HasDerivAt f (a t * f t) t) (ha : Continuous a) :
    f t₀ = 0 ↔ f t₁ = 0 := by
  let A : ℝ → ℝ := fun t => ∫ s in t₀..t, a s
  have hA : ∀ t, HasDerivAt A (a t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable t₀ t)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  have hconst : ∀ t, HasDerivAt (fun s => Real.exp (-A s) * f s) 0 t := by
    intro t
    have h1 := ((hA t).neg).exp.mul (hf t)
    convert h1 using 1; ring
  have heq : Real.exp (-A t₁) * f t₁ = Real.exp (-A t₀) * f t₀ :=
    is_const_of_deriv_eq_zero (fun t => (hconst t).differentiableAt)
      (fun t => (hconst t).deriv) t₁ t₀
  simp only [A, intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] at heq
  constructor
  · intro h; rw [h] at heq; exact (mul_eq_zero.mp heq).resolve_left (Real.exp_pos _).ne'
  · intro h; rw [h, mul_zero] at heq; exact heq.symm

lemma hasDerivAt_fst_of_prod {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {f : ℝ → α × β} {v : α × β} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s => (f s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ α β).hasFDerivAt.comp_hasDerivAt t h

lemma hasDerivAt_snd_of_prod {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {f : ℝ → α × β} {v : α × β} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s => (f s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ α β).hasFDerivAt.comp_hasDerivAt t h

lemma Yval_hasDerivAt_of_F {ε : ℝ} {γ : ℝ → Lift} {t : ℝ}
    (hγ : HasDerivAt γ (speed F_witness ε (γ t)) t) :
    HasDerivAt (fun s => Yval (γ s).2.1.1 (γ s).2.2.1)
      (-(eta (γ t).2.2.1 (γ t).2.2.2 * pDeriv (γ t).2.1.1) *
        Yval (γ t).2.1.1 (γ t).2.2.1) t := by
  have hu := hasDerivAt_fst_of_prod (hasDerivAt_fst_of_prod (hasDerivAt_snd_of_prod hγ))
  have hy := hasDerivAt_fst_of_prod (hasDerivAt_snd_of_prod (hasDerivAt_snd_of_prod hγ))
  have hp : HasDerivAt (fun s => pFun (γ s).2.1.1)
      (pDeriv (γ t).2.1.1 * (speed F_witness ε (γ t)).2.1.1) t :=
    HasDerivAt.comp (h₂ := pFun) t (pFun_hasDerivAt (γ t).2.1.1) hu
  have hsub := hy.sub hp
  refine hsub.congr_deriv ?_
  change ε * (eta (γ t).2.2.1 (γ t).2.2.2 * pDeriv (γ t).2.1.1 * Uglob (γ t).2.1.1 (γ t).2.2.2 ε) -
      pDeriv (γ t).2.1.1 * (eta (γ t).2.2.1 (γ t).2.2.2 *
        (Yval (γ t).2.1.1 (γ t).2.2.1 + ε * Uglob (γ t).2.1.1 (γ t).2.2.2 ε)) = _
  ring

lemma Yval_hasDerivAt_of_G {ε : ℝ} {γ : ℝ → Lift} {t : ℝ}
    (hγ : HasDerivAt γ (speed G_witness ε (γ t)) t) :
    HasDerivAt (fun s => Yval (γ s).2.1.1 (γ s).2.2.1)
      (-(eta (γ t).2.2.1 (γ t).2.2.2 * pDeriv (γ t).2.1.1) *
        Yval (γ t).2.1.1 (γ t).2.2.1) t := by
  have hu := hasDerivAt_fst_of_prod (hasDerivAt_fst_of_prod (hasDerivAt_snd_of_prod hγ))
  have hy := hasDerivAt_fst_of_prod (hasDerivAt_snd_of_prod (hasDerivAt_snd_of_prod hγ))
  have hp : HasDerivAt (fun s => pFun (γ s).2.1.1)
      (pDeriv (γ t).2.1.1 * (speed G_witness ε (γ t)).2.1.1) t :=
    HasDerivAt.comp (h₂ := pFun) t (pFun_hasDerivAt (γ t).2.1.1) hu
  have hsub := hy.sub hp
  refine hsub.congr_deriv ?_
  change ε * (eta (γ t).2.2.1 (γ t).2.2.2 * pDeriv (γ t).2.1.1 * Uglob (γ t).2.1.1 (γ t).2.2.2 ε) -
      pDeriv (γ t).2.1.1 * (eta (γ t).2.2.1 (γ t).2.2.2 *
        (Yval (γ t).2.1.1 (γ t).2.2.1 + ε * Uglob (γ t).2.1.1 (γ t).2.2.2 ε)) = _
  ring

lemma g_eq_exp_of_F {ε : ℝ} {γ : ℝ → Lift} (hγ : solution (speed F_witness ε) γ) (t : ℝ) :
    (γ t).2.1.2 = Real.exp (-t) * (γ 0).2.1.2 := by
  have hd : ∀ s, HasDerivAt (fun r => Real.exp r * (γ r).2.1.2) 0 s := by
    intro s
    have hg := hasDerivAt_snd_of_prod (hasDerivAt_fst_of_prod (hasDerivAt_snd_of_prod (hγ s)))
    convert (Real.hasDerivAt_exp s).mul hg using 1
    simp only [speed, F_witness, fieldSecF]; ring
  have heq := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [Real.exp_zero, one_mul] at heq
  have : Real.exp (-t) * (Real.exp t * (γ t).2.1.2) = Real.exp (-t) * (γ 0).2.1.2 := by
    rw [heq]
  simpa [← mul_assoc, ← Real.exp_add] using this

lemma Yval_zero_iff_of_F {ε : ℝ} {γ : ℝ → Lift} (hγ : solution (speed F_witness ε) γ)
    (t₀ t₁ : ℝ) :
    Yval (γ t₀).2.1.1 (γ t₀).2.2.1 = 0 ↔ Yval (γ t₁).2.1.1 (γ t₁).2.2.1 = 0 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγ s).continuousAt
  have hcont : Continuous (fun s => -(eta (γ s).2.2.1 (γ s).2.2.2 * pDeriv (γ s).2.1.1)) :=
    ((eta_contDiff.continuous.comp (hγc.snd.snd.fst.prodMk hγc.snd.snd.snd)).mul
      (pDeriv_contDiff.continuous.comp hγc.snd.fst.fst)).neg
  exact linear_ode_zero_iff (fun s => Yval_hasDerivAt_of_F (hγ s)) hcont

lemma Yval_zero_iff_of_G {ε : ℝ} {γ : ℝ → Lift} (hγ : solution (speed G_witness ε) γ)
    (t₀ t₁ : ℝ) :
    Yval (γ t₀).2.1.1 (γ t₀).2.2.1 = 0 ↔ Yval (γ t₁).2.1.1 (γ t₁).2.2.1 = 0 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγ s).continuousAt
  have hcont : Continuous (fun s => -(eta (γ s).2.2.1 (γ s).2.2.2 * pDeriv (γ s).2.1.1)) :=
    ((eta_contDiff.continuous.comp (hγc.snd.snd.fst.prodMk hγc.snd.snd.snd)).mul
      (pDeriv_contDiff.continuous.comp hγc.snd.fst.fst)).neg
  exact linear_ode_zero_iff (fun s => Yval_hasDerivAt_of_G (hγ s)) hcont

lemma z_zero_iff_of_F {ε : ℝ} {γ : ℝ → Lift} (hγ : solution (speed F_witness ε) γ)
    (t₀ t₁ : ℝ) :
    (γ t₀).2.2.2 = 0 ↔ (γ t₁).2.2.2 = 0 := by
  let a : ℝ → ℝ := fun s =>
    ε * eta (γ s).2.2.1 (γ s).2.2.2 * Zcoeff (γ s).2.1.1 (γ s).2.2.2 ε
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγ s).continuousAt
  have ha : Continuous a :=
    (continuous_const.mul (eta_contDiff.continuous.comp (hγc.snd.snd.fst.prodMk hγc.snd.snd.snd))).mul
      (Zcoeff_contDiff.continuous.comp (hγc.snd.fst.fst.prodMk (hγc.snd.snd.snd.prodMk continuous_const)))
  have hz : ∀ s, HasDerivAt (fun r => (γ r).2.2.2) (a s * (γ s).2.2.2) s := by
    intro s
    have h := hasDerivAt_snd_of_prod (hasDerivAt_snd_of_prod (hasDerivAt_snd_of_prod (hγ s)))
    convert h using 1
    simp only [speed, F_witness, fieldSecF, Prod.smul_snd, smul_eq_mul, Zglob_eq_mul_Zcoeff, a]
    ring
  exact linear_ode_zero_iff hz ha

lemma z_zero_iff_of_G {ε : ℝ} {γ : ℝ → Lift} (hγ : solution (speed G_witness ε) γ)
    (t₀ t₁ : ℝ) :
    (γ t₀).2.2.2 = 0 ↔ (γ t₁).2.2.2 = 0 := by
  let a : ℝ → ℝ := fun s =>
    ε * eta (γ s).2.2.1 (γ s).2.2.2 * Zcoeff (γ s).2.1.1 (γ s).2.2.2 ε
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγ s).continuousAt
  have ha : Continuous a :=
    (continuous_const.mul (eta_contDiff.continuous.comp (hγc.snd.snd.fst.prodMk hγc.snd.snd.snd))).mul
      (Zcoeff_contDiff.continuous.comp (hγc.snd.fst.fst.prodMk (hγc.snd.snd.snd.prodMk continuous_const)))
  have hz : ∀ s, HasDerivAt (fun r => (γ r).2.2.2) (a s * (γ s).2.2.2) s := by
    intro s
    have h := hasDerivAt_snd_of_prod (hasDerivAt_snd_of_prod (hasDerivAt_snd_of_prod (hγ s)))
    convert h using 1
    simp only [speed, G_witness, F_witness, fieldSecF, Prod.smul_snd, smul_eq_mul, Zglob_eq_mul_Zcoeff, a]
    ring
  exact linear_ode_zero_iff hz ha

/-! ### Global Lipschitz bound for `speedSecF ε` -/

lemma speedSecF_shift_u_g (ε : ℝ) (m : ℤ) (g₀ : ℝ) (w : Section) :
    speedSecF ε w = speedSecF ε (w + ((-(m : ℝ), -g₀), (0, 0))) - ((0, g₀), (0, 0)) := by
  rcases w with ⟨⟨u, g⟩, ⟨y, z⟩⟩
  have hp1 := periodic_int_add pFun_periodic (-m) u
  have hp2 := periodic_int_add pDeriv_periodic (-m) u
  have hp3 := periodic_int_add (Uglob_periodic z ε) (-m) u
  have hp4 := periodic_int_add (Zglob_periodic z ε) (-m) u
  simp only [Int.cast_neg] at hp1 hp2 hp3 hp4
  ext
  · simp [speedSecF, fieldSecF, Yval, hp1, hp3]
  · simp [speedSecF, fieldSecF]
  · simp [speedSecF, fieldSecF, hp2, hp3]
  · simp [speedSecF, fieldSecF, hp4]

lemma speedSecF_global_lipschitz (ε : ℝ) :
    ∃ K : NNReal, LipschitzWith K (speedSecF ε) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hf_sm : ContDiff ℝ ∞ (speedSecF ε) :=
    speedSecF_contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hfderiv_cont : Continuous (fun x : Section => ‖fderiv ℝ (speedSecF ε) x‖) :=
    (hf_sm.fderiv_right (m := 1) (by simp)).continuous.norm
  let g_emb : ℝ × ℝ × ℝ → Section := fun p => ((p.1, 0), (p.2.1, p.2.2))
  have hcont_g : Continuous (fun p : ℝ × ℝ × ℝ => ‖fderiv ℝ (speedSecF ε) (g_emb p)‖) :=
    hfderiv_cont.comp (by fun_prop)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont_g.continuousOn
  set M : ℝ := max (max M₀ 1) 0
  have hbound : ∀ x : Section, ‖fderiv ℝ (speedSecF ε) x‖ ≤ M := by
    intro ⟨⟨u, g⟩, ⟨y, z⟩⟩
    by_cases hyz : |y| ≤ 1 ∧ |z| ≤ 1
    · set m : ℤ := ⌊u⌋
      set u0 : ℝ := u - (m : ℝ)
      have hu0 : u0 ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
      have hper : fderiv ℝ (speedSecF ε) ((u, g), (y, z)) =
          fderiv ℝ (speedSecF ε) ((u0, 0), (y, z)) := by
        have hcomp : speedSecF ε = fun w =>
            speedSecF ε (w + ((-(m : ℝ), -g), (0, 0))) - ((0, g), (0, 0)) :=
          funext (speedSecF_shift_u_g ε m g)
        have hpt : ((u, g), (y, z)) + ((-(m : ℝ), -g), (0, 0)) = ((u0, 0), (y, z)) := by
          ext <;> simp [u0, sub_eq_add_neg]
        have hd := (hf_sm.differentiable (by simp) ((u0, 0), (y, z))).hasFDerivAt
        have ht : HasFDerivAt (fun w : Section => w + ((-(m : ℝ), -g), (0, 0)))
            (ContinuousLinearMap.id ℝ Section) ((u, g), (y, z)) :=
          (hasFDerivAt_id _).add_const _
        have hfd1 : HasFDerivAt (fun w : Section =>
            speedSecF ε (w + ((-(m : ℝ), -g), (0, 0))) - ((0, g), (0, 0)))
            (fderiv ℝ (speedSecF ε) ((u0, 0), (y, z))) ((u, g), (y, z)) := by
          have := (hpt ▸ hd).comp ((u, g), (y, z)) ht
          simpa [u0, sub_eq_add_neg] using this.sub_const ((0, g), (0, 0))
        have hd0 := (hf_sm.differentiable (by simp) ((u, g), (y, z))).hasFDerivAt
        rw [← hcomp] at hfd1
        exact hd0.unique hfd1
      rw [hper]
      have hmem : (u0, y, z) ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
        ⟨hu0, abs_le.mp hyz.1, abs_le.mp hyz.2⟩
      have hb := hM₀ (u0, y, z) hmem
      simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hbig : 1 / 2 < |y| ∨ 1 / 2 < |z| := by
        by_contra h; push Not at h; exact hyz ⟨by linarith, by linarith⟩
      have hev : speedSecF ε =ᶠ[𝓝 ((u, g), (y, z))] fun w => ((0, -w.1.2), (0, 0)) := by
        rcases hbig with hy | hz
        · have ho : ∀ᶠ w : Section in 𝓝 ((u, g), (y, z)), 1 / 2 < |w.2.1| :=
            (isOpen_lt continuous_const continuous_snd.fst.abs).mem_nhds hy
          exact ho.mono fun w hw => by simp [speedSecF, fieldSecF, eta_eq_zero_of_y hw.le]
        · have ho : ∀ᶠ w : Section in 𝓝 ((u, g), (y, z)), 1 / 2 < |w.2.2| :=
            (isOpen_lt continuous_const continuous_snd.snd.abs).mem_nhds hz
          exact ho.mono fun w hw => by simp [speedSecF, fieldSecF, eta_eq_zero_of_z hw.le]
      let L : Section →L[ℝ] Section :=
        ((0 : Section →L[ℝ] ℝ).prod
          (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane)))).prod 0
      have hd : HasFDerivAt (fun w : Section => ((0, -w.1.2), (0, 0))) L ((u, g), (y, z)) := by
        have hLeq : (fun w : Section => ((0, -w.1.2), (0, 0))) = ⇑L := by
          funext w; rfl
        rw [hLeq]; exact L.hasFDerivAt
      have hfd : fderiv ℝ (speedSecF ε) ((u, g), (y, z)) = L :=
        (hd.congr_of_eventuallyEq hev).fderiv
      rw [hfd]
      have hLnorm : ‖L‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
        rw [one_mul]
        change max (max ‖(0 : ℝ)‖ ‖-w.1.2‖) (max ‖(0 : ℝ)‖ ‖(0 : ℝ)‖) ≤
          max (max ‖w.1.1‖ ‖w.1.2‖) (max ‖w.2.1‖ ‖w.2.2‖)
        simp only [norm_zero, norm_neg]
        exact max_le (max_le (le_trans (norm_nonneg w.1.1) ((le_max_left _ _).trans (le_max_left _ _)))
            ((le_max_right _ _).trans (le_max_left _ _)))
          (max_le (le_trans (norm_nonneg w.1.1) ((le_max_left _ _).trans (le_max_left _ _)))
            (le_trans (norm_nonneg w.1.1) ((le_max_left _ _).trans (le_max_left _ _))))
      exact hLnorm.trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨⟨M, le_max_right _ _⟩, ?_⟩
  exact lipschitzWith_of_nnNorm_fderiv_le (hf_sm.differentiable (by simp))
    (fun x => by exact_mod_cast hbound x)

/-! ### Uniform positive lower bound of `Uglob u 0 ε` for `ε ∈ (0, ε₀Val)` -/

lemma Uglob_zero_z_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, c ≤ Uglob u 0 ε := by
  have hr : ∀ u : ℝ, 16 * ε ^ 2 ≤ rSq (uLoc u) 0 ε := fun u => by
    simp only [rSq]; nlinarith [sq_nonneg (uLoc u + 4 * ε)]
  have hP : ∀ u : ℝ, 180 * ε ^ 4 ≤ |pPoly (uLoc u) 0 ε| := fun u => by
    have h := hr u
    rw [pPoly, abs_mul, abs_of_pos (by nlinarith [sq_pos_of_pos hε]),
      abs_of_neg (by nlinarith [sq_pos_of_pos hε])]
    nlinarith [sq_pos_of_pos hε]
  set m := min ((180 * ε ^ 4) ^ 2) 1
  refine ⟨m, lt_min (sq_pos_of_pos (by positivity)) one_pos, fun u => ?_⟩
  rw [Uglob, show uPoly (uLoc u) 0 ε = (pPoly (uLoc u) 0 ε) ^ 2 by simp [uPoly]]
  have hsq : (180 * ε ^ 4) ^ 2 ≤ (pPoly (uLoc u) 0 ε) ^ 2 := by
    have := hP u
    have hsq' : (180 * ε ^ 4) ^ 2 ≤ |pPoly (uLoc u) 0 ε| ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) this 2
    rwa [sq_abs] at hsq'
  have hch0 : 0 ≤ chi u := chi_nonneg u
  have hch1 : chi u ≤ 1 := chi_le_one u
  calc m = chi u * m + (1 - chi u) * m := by ring
    _ ≤ chi u * (pPoly (uLoc u) 0 ε) ^ 2 + (1 - chi u) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hsq) hch0)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith))
    _ = chi u * (pPoly (uLoc u) 0 ε) ^ 2 + (1 - chi u) := by ring

lemma Uglob_zero_z_pos {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 0 < Uglob u 0 ε := by
  obtain ⟨c, hc, hle⟩ := Uglob_zero_z_lower_bound hε
  exact lt_of_lt_of_le hc (hle u)

end Canard11.Proof
