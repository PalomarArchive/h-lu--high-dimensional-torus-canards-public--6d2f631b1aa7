module

public import ToralFSN.Tube
public import ToralFSN.Isolation
public import ToralFSN.Roots

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace ToralFSN

variable {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw} {m : Sect → ℝ} {cf : Coeff}
  {par : Params} {pt : State} {time : ℝ} {support : Set State}

theorem PeriodicAt.invariant (hp : PeriodicAt sys par pt time support) :
    IsCompact support ∧ support.Nonempty ∧ Invariant sys par support := by
  obtain ⟨hpos, orbit, hs, _, hper, rfl, _⟩ := hp
  refine ⟨?_, range_nonempty _, ?_⟩
  · rw [← hper.image_Icc hpos 0]
    exact isCompact_Icc.image (continuous_iff_continuousAt.mpr fun val => (hs val).2.continuousAt)
  rintro state ⟨base, rfl⟩
  exact ⟨_, hs.shift base, by simp, range_subset_iff.mpr fun val => mem_range_self _⟩

theorem SolutionOf.sameRange {left right : ℝ → State} (hl : SolutionOf sys par left)
    (hr : SolutionOf sys par right) {base : ℝ} (he : left base = right 0) : range left = range right := by
  have heq := (hl.shift base).unique hr (start := 0) (by simpa using he)
  rw [← heq]
  apply Subset.antisymm
  · rintro _ ⟨val, rfl⟩; exact ⟨val - base, by simp⟩
  · exact range_subset_iff.mpr fun val => mem_range_self _

theorem Covers.singleton {points : Set State} {rad : ℝ} {center : Sect}
    (hc : Covers (sys := sys) chart par rad points) (hi : Invariant sys par points)
    (he : traceSet chart par rad points = {center})
    (hp : PeriodicAt sys par (chart.embed (par.1, center)) time support) : points = support := by
  obtain ⟨_, orbit, hs, hz, _, rfl, _⟩ := hp
  apply Subset.antisymm
  · intro state hm
    obtain ⟨path, hpath, h0, _⟩ := hi state hm
    obtain ⟨val, arg, harg, hh⟩ := hc state hm path hpath h0
    rw [he, mem_singleton_iff] at harg
    subst arg
    rw [← hpath.sameRange hs (hh.trans hz.symm)]
    exact ⟨0, h0⟩
  · have hm : center ∈ traceSet chart par rad points := by rw [he]; exact mem_singleton _
    obtain ⟨path, hpath, h0, hin⟩ := hi _ hm.2
    rw [← hpath.unique hs (h0.trans hz.symm)]
    exact hin

/-- Section branch and its closed trajectories. Uniqueness refers to the joint parameter/section germ. -/
structure Continuation (ret : Return cyc chart) (cf : Coeff) (branch : Params → Sect) : Prop where
  zero : branch 0 = 0
  smooth : SmoothNear branch 0
  nearby : ∀ᶠ pair in 𝓝 (0 : Input), 0 < pair.1.2 →
    (step ret.K pair.1 pair.2 = pair.2 ↔ branch pair.1 = pair.2)
  fixed : ∀ᶠ par in 𝓝 (0 : Params), step ret.K par (branch par) = branch par
  periodic : ∀ᶠ par in 𝓝 (0 : Params), PeriodicAt sys par (chart.embed (par.1, branch par))
    (ret.duration (place branch par)) (ret.support (place branch par))
  xError : (fun μ => (branch (μ, 0)).1 - cf.rho * μ) =O[𝓝 (0 : ℝ)] fun μ => μ ^ 2
  zError : (fun μ => (branch (μ, 0)).2.2 - (-cf.q / cf.β) * μ) =O[𝓝 (0 : ℝ)] fun μ => μ ^ 2

theorem SimpleII.continued (hyp : SimpleII cyc chart raw m cf) (ret : Return cyc chart)
    {branch : Params → Sect} (hg : ZeroGraph ret.K 0 branch) : Continuation ret cf branch := by
  have hfix : ∀ᶠ par in 𝓝 (0 : Params), step ret.K par (branch par) = branch par := by
    filter_upwards [hg.solves] with par hp; simp [step, hp]
  have ho := (hyp.matching ret).ordinary hg
  refine ⟨hg.data, hg.smooth, ?_, hfix, ?_, ho.1, ho.2⟩
  · filter_upwards [hg.unique] with pair hp hpos
    exact (fixed_iff hpos.ne').trans hp
  · filter_upwards [hg.nearPlace.eventually ret.periodic, hfix] with par hp hf
    exact hp hf

theorem SimpleII.continuation (hyp : SimpleII cyc chart raw m cf) :
    ∃ (ret : Return cyc chart) (branch : Params → Sect), ZeroGraph ret.K 0 branch ∧ Continuation ret cf branch := by
  obtain ⟨ret⟩ := hyp.data.coordinates.returnExists
  obtain ⟨branch, hg, _⟩ := (hyp.matching ret).jet.branch
  exact ⟨ret, branch, hg, hyp.continued ret hg⟩

/-- The real-sign conclusion of Theorem 2.2, for one fixed open tube about the fast cycle. -/
theorem SimpleII.realCase (hyp : SimpleII cyc chart raw m cf) (ha : cf.a < 0) :
    ∃ (ret : Return cyc chart) (branch : Params → Sect) (region : Set State),
      Continuation ret cf branch ∧ Tube cyc region ∧ ∀ᶠ par in 𝓝 (0 : Params), 0 < par.2 →
        (∃ weak left right : ℝ, split (spectrumPoly ret.K branch par) weak left right) ∧
        (∀ points : Set State, (points ⊆ region ∧ IsCompact points ∧ points.Nonempty ∧ Invariant sys par points) ↔
          points = ret.support (place branch par)) := by
  obtain ⟨ret⟩ := hyp.data.coordinates.returnExists
  have lay := hyp.matching ret
  obtain ⟨branch, outer, hg, hr, hsection⟩ := lay.jet.realIsolation ha
  have hcont := hyp.continued ret hg
  obtain ⟨rate, red⟩ := lay.reduce hg
  obtain ⟨region, rad, ht, _, hlt, htrace⟩ := ret.traceTube lay.jet hr
  refine ⟨ret, branch, region, hcont, ht, ?_⟩
  filter_upwards [htrace, hsection, hcont.periodic, red.realMultipliers ha,
    hg.nearPlace.eventually (ret.inside ht)] with par htr hsec hper hreal hin heps
  obtain ⟨left, right, _, _, hsplit⟩ := hreal heps
  refine ⟨⟨lambda3 rate par, left, right, hsplit⟩, fun points => ⟨?_, ?_⟩⟩
  · rintro ⟨hsub, hc, hn, hi⟩
    obtain ⟨hcomp, hne, hstep, hcov⟩ := htr points hsub hc hn hi
    have hunique := ((hsec heps).2 _ hcomp hne
      (fun _ hm => (mem_closedBall_zero_iff.mp hm.1).trans_lt hlt)).mp hstep
    exact hcov.singleton hi hunique hper
  · rintro rfl; exact ⟨hin, hper.invariant⟩

end ToralFSN
