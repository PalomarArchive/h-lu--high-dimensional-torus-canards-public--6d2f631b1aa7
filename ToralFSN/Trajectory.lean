module

public import ToralFSN.Expansion
public import I41.Common.PeriodicGlue
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ToralFSN

theorem compactUniform {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {base : X}
    {times : Set Y} (hc : IsCompact times) {pred : X → Y → Prop}
    (he : ∀ time ∈ times, ∀ᶠ pair in 𝓝 (base, time), pred pair.1 pair.2) :
    ∀ᶠ par in 𝓝 base, ∀ time ∈ times, pred par time := by
  let good := {pair : X × Y | pred pair.1 pair.2}
  have hs : ({base} : Set X) ×ˢ times ⊆ interior good := by
    rintro ⟨par, time⟩ ⟨rfl : par = base, ht⟩
    exact mem_interior_iff_mem_nhds.mpr (he time ht)
  obtain ⟨reg, win, ho, _, hr, hw, hsub⟩ := generalized_tube_lemma isCompact_singleton hc isOpen_interior hs
  filter_upwards [ho.eventually_mem (hr (mem_singleton base))] with par hp time ht
  exact interior_subset (hsub (show (par, time) ∈ reg ×ˢ win from ⟨hp, hw ht⟩))

variable {E Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- Equality on an open time interval requires regularity only along the first solution. -/
theorem trajectoryUnique {field : E → E} {left right : ℝ → E} {times : Set ℝ} {start : ℝ}
    (ho : IsOpen times) (hc : IsPreconnected times) (hi : start ∈ times)
    (hs : ∀ time ∈ times, ContDiffAt ℝ ∞ field (left time))
    (hl : ∀ time ∈ times, HasDerivAt left (field (left time)) time)
    (hr : ∀ time ∈ times, HasDerivAt right (field (right time)) time)
    (he : left start = right start) : EqOn left right times := by
  let good := {time ∈ times | left time = right time}
  have hop : IsOpen good := by
    rw [isOpen_iff_mem_nhds]
    intro time ht
    obtain ⟨htm, heq⟩ := ht
    obtain ⟨cost, ball, hb, hLip⟩ := ((hs time htm).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
    have hml := (hl time htm).continuousAt.preimage_mem_nhds hb
    have hmr := (hr time htm).continuousAt.preimage_mem_nhds (show ball ∈ 𝓝 (right time) by rwa [← heq])
    have hsame := ODE_solution_unique_of_eventually (v := fun _ => field) (s := fun _ => ball)
      (Eventually.of_forall fun _ => hLip)
      (((ho.eventually_mem htm).mono hl).and (show ∀ᶠ val in 𝓝 time, left val ∈ ball from hml))
      (((ho.eventually_mem htm).mono hr).and (show ∀ᶠ val in 𝓝 time, right val ∈ ball from hmr)) heq
    exact (ho.eventually_mem htm).and hsame
  have hsub : closure good ∩ times ⊆ good := by
    intro time ht
    refine ⟨ht.2, ?_⟩
    by_contra hn
    have hpair : ContinuousAt (fun val => (left val, right val)) time :=
      (hl time ht.2).continuousAt.prodMk_nhds (hr time ht.2).continuousAt
    have hne := hpair.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds
      (show (left time, right time) ∈ (diagonal E)ᶜ from hn))
    obtain ⟨val, hval, hyes⟩ := mem_closure_iff_nhds.mp ht.1 _ hne
    exact hval hyes.2
  exact fun _ ht => (hc.subset_of_closure_inter_subset hop ⟨start, hi, hi, he⟩ hsub ht).2

variable [CompleteSpace E] [CompleteSpace Λ]

def Tracks (field : Λ × E → E) (dom : Set (Λ × E)) (lo hi : ℝ) (point : Λ × E) (path : ℝ → E) : Prop :=
  path 0 = point.2 ∧ ∀ time ∈ Ioo lo hi, (point.1, path time) ∈ dom ∧
    HasDerivAt path (field (point.1, path time)) time

variable {lo hi : ℝ} {field : Λ × E → E} {dom : Set (Λ × E)}
  {base : Λ × E} {ref : ℝ → E}

def runAt (h : lo ≤ hi) (sol : I41.ParametricODESolution lo hi field dom base.1 base.2 ref)
    (point : Λ × E) (time : ℝ) : E := sol.solMap point (I41.clampIcc lo hi h time)

theorem tracksNear (hl : lo < 0) (hr : 0 < hi)
    (sol : I41.ParametricODESolution lo hi field dom base.1 base.2 ref) :
    ∀ᶠ point in 𝓝 base, Tracks field dom lo hi point (runAt (base := base) (hl.le.trans hr.le) sol point) := by
  have hab := hl.le.trans hr.le
  have hc {time : ℝ} (ht : time ∈ Icc lo hi) : I41.clampIcc lo hi hab time = ⟨time, ht⟩ :=
    Subtype.ext (I41.clampIcc_of_mem hab ht)
  filter_upwards [sol.solMap_zero, sol.solMap_mem, sol.solMap_derivWithin] with point hz hm hd
  constructor
  · unfold runAt; rw [hc ⟨hl.le, hr.le⟩]; exact hz hl.le hr.le
  intro time ht
  refine ⟨hm _, ?_⟩
  have ht' := (hd hab ⟨time, ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  unfold runAt
  rw [hc ⟨ht.1.le, ht.2.le⟩]; exact ht'

omit [CompleteSpace E] [CompleteSpace Λ] in
theorem trackUnique (hl : lo < 0) (hr : 0 < hi) (ho : IsOpen dom) (hs : ContDiffOn ℝ ∞ field dom)
    {point : Λ × E} {left right : ℝ → E} (hleft : Tracks field dom lo hi point left)
    (hright : Tracks field dom lo hi point right) : EqOn left right (Ioo lo hi) := by
  apply trajectoryUnique (field := fun pos => field (point.1, pos)) isOpen_Ioo isPreconnected_Ioo
    (show (0 : ℝ) ∈ Ioo lo hi from ⟨hl, hr⟩) _ (fun time ht => (hleft.2 time ht).2)
    (fun time ht => (hright.2 time ht).2) (hleft.1.trans hright.1.symm)
  intro time ht
  exact (hs.contDiffAt (ho.mem_nhds (hleft.2 time ht).1)).comp _ (contDiffAt_const.prodMk contDiffAt_id)

/-- A common neighborhood for all orders, obtained by solving again at each nearby initial state. -/
theorem trajectoryFamily (hl : lo < 0) (hr : 0 < hi) (ho : IsOpen dom) (hs : ContDiffOn ℝ ∞ field dom)
    (hm : ∀ time ∈ Icc lo hi, (base.1, ref time) ∈ dom) (hz : ref 0 = base.2)
    (hd : ∀ time ∈ Icc lo hi, HasDerivAt ref (field (base.1, ref time)) time) :
    ∃ run : Λ × E → ℝ → E,
      EqOn (run base) ref (Icc lo hi) ∧
      (∀ᶠ point in 𝓝 base, Tracks field dom lo hi point (run point)) ∧
      (∀ time ∈ Ioo lo hi, SmoothNear (fun arg : (Λ × E) × ℝ => run arg.1 arg.2) (base, time)) := by
  have hab := hl.le.trans hr.le
  obtain ⟨sol⟩ := I41.exists_parametricODESolution hl.le hr.le ho hs hm hz
    (fun time ht => (hd time ht).hasDerivWithinAt)
  let run := runAt (base := base) hab sol
  have htracks := tracksNear (base := base) hl hr sol
  refine ⟨run, ?_, htracks, ?_⟩
  · intro time ht
    exact (sol.solMap_self _).trans (congrArg ref (I41.clampIcc_of_mem hab ht))
  intro time ht
  have hall := sol.solMap_mem.and (sol.solMap_zero.and sol.solMap_derivWithin)
  filter_upwards [(continuous_fst.tendsto (base, time)).eventually hall,
    (continuous_fst.tendsto (base, time)).eventually htracks.eventually_nhds,
    (continuous_snd.tendsto (base, time)).eventually (isOpen_Ioo.eventually_mem ht)]
    with arg hp hnb htime
  have hc {val : ℝ} (hv : val ∈ Icc lo hi) : I41.clampIcc lo hi hab val = ⟨val, hv⟩ :=
    Subtype.ext (I41.clampIcc_of_mem hab hv)
  have hmem : ∀ val ∈ Icc lo hi, (arg.1.1, run arg.1 val) ∈ dom := fun _ _ => hp.1 _
  have hzero : run arg.1 0 = arg.1.2 := hnb.self_of_nhds.1
  have hder : ∀ val ∈ Icc lo hi,
      HasDerivWithinAt (run arg.1) (field (arg.1.1, run arg.1 val)) (Icc lo hi) val := by
    intro val hv
    unfold run runAt
    rw [hc hv]; exact hp.2.2 hab ⟨val, hv⟩
  obtain ⟨next⟩ := I41.exists_parametricODESolution hl.le hr.le ho hs hmem hzero hder
  have hdiff := I41.parametricODESolution_joint_contDiffAt hl hr ho hs hmem hzero hder next htime
  have hj := hdiff.comp arg (contDiffAt_snd.prodMk contDiffAt_fst)
  apply hj.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto arg).eventually hnb,
    (continuous_fst.tendsto arg).eventually (tracksNear (base := arg.1) hl hr next),
    (continuous_snd.tendsto arg).eventually (isOpen_Ioo.eventually_mem htime)] with other hleft hright hov
  exact trackUnique hl hr ho hs hleft hright hov

end ToralFSN
