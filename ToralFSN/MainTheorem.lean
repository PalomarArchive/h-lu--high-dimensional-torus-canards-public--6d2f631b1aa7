module

public import ToralFSN.Normalization
public import ToralFSN.LocalCount

@[expose] public section
noncomputable section
open Set Filter Topology
namespace ToralFSN

/-- Unified statement of **Theorem 2.2** (`paper/cycles.tex`, lines 132–190) around one shared
local first return `ret` and one shared smooth fixed-point branch `branch`. -/
structure Theorem2_2 {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} (hyp : SimpleII cyc chart raw m cf) where
  ret : Return cyc chart
  branch : Params → Sect
  hg : ZeroGraph ret.K 0 branch
  /-- First equation of (2.2): logarithmic derivative of fast return equals integrated fast divergence. -/
  divIntegral : ∀ᶠ args in 𝓝 (0 : Sect),
    let st := surface m args
    args.1 = Real.log (1 + raw.dr (raw.point chart (sheet m args))) ∧
    args.1 = ∫ t in (0 : ℝ)..ret.duration st,
      fastDiv sys args.2.2 (chart.embed (sheet m args)).2 (ret.path st t).1
  /-- Local continuation branch, uniqueness for `ε > 0`, periodic orbits, and eq. (2.7). -/
  continuation : Continuation ret cf branch
  /-- Equation (2.10): `S(μ, ε) = log det DP_{μ, ε}(u_*(μ, ε))` is smooth near `(0, 0)`. -/
  smoothS : SmoothNear (detLog ret.K branch) 0
  /-- Real sign `a < 0`: three real multipliers and unique nonempty compact invariant set in a fixed tube. -/
  realCase : cf.a < 0 → ∃ region : Set State, Tube cyc region ∧
    ∀ᶠ par in 𝓝 (0 : Params), 0 < par.2 →
      (∃ weak left right : ℝ, split (spectrumPoly ret.K branch par) weak left right) ∧
      (∀ points : Set State,
        (points ⊆ region ∧ IsCompact points ∧ points.Nonempty ∧ Invariant sys par points) ↔
          points = ret.support (place branch par))
  /-- Oscillatory sign `a > 0`: eqs. (2.11)–(2.13), and for `L ≠ 0`, eqs. (2.14)–(2.15). -/
  oscillatoryCase : 0 < cf.a →
    ∃ (rate : Params → ℝ) (crit : ℝ → ℝ)
      (red : Reduction ret.K m cf branch rate)
      (hc : Critical (logPair ret.K branch rate) crit),
      Oscillatory ret cf branch rate crit ∧
      Nonempty (LyapunovData hyp ret red hc) ∧
      (cf.cubic ≠ 0 →
        ∃ (region : Set State) (rad ε₀ c₀ r₀ C_sh : ℝ)
          (torusParam : Params → ℝ × ℝ → State)
          (torus : Params → Set State)
          (γ : CPar → ℝ → Sect)
          (Θ : CPar → ℝ → ℝ),
          Tube cyc region ∧ 0 < rad ∧ 0 < ε₀ ∧ 0 < c₀ ∧ 0 < r₀ ∧ 0 < C_sh ∧
          (∀ par, torus par = range (torusParam par)) ∧
          (∀ par, InWedge crit cf ε₀ c₀ par →
            EmbeddedTorusParam 2 (torusParam par) ∧
            Invariant sys par (torus par) ∧
            torus par ⊆ region ∧
            traceSet chart par rad (torus par) = range (γ (unscalePar crit par)) ∧
            (∀ q ∈ traceSet chart par rad (torus par),
              |(q - branch par).1| ≤ C_sh * Real.sqrt |par.1 - crit par.2| ∧
              ‖(q - branch par).2‖ ≤ C_sh * Real.sqrt par.2 * Real.sqrt |par.1 - crit par.2|) ∧
            TorusNormalHyperbolicity chart ret par (γ (unscalePar crit par)) (Θ (unscalePar crit par))
              ((if cf.cubic < 0 then 1 else 0) + (if cf.β < 0 then 1 else 0))) ∧
          (∀ ε η : ℝ, 0 < ε → ε < ε₀ → 0 < η →
            ∃ μ : ℝ, InWedge crit cf ε₀ c₀ (μ, ε) ∧ |μ - crit ε| < η ∧
              ∃ state ∈ torus (μ, ε), ∃ T > 0, ∃ sup : Set State,
                sup ⊆ torus (μ, ε) ∧ PeriodicAt sys (μ, ε) state T sup) ∧
          (∀ ε η : ℝ, 0 < ε → ε < ε₀ → 0 < η →
            ∃ μ : ℝ, InWedge crit cf ε₀ c₀ (μ, ε) ∧ |μ - crit ε| < η ∧
              ∀ state ∈ torus (μ, ε), ∀ orb : ℝ → State,
                SolutionOf sys (μ, ε) orb → orb 0 = state → torus (μ, ε) ⊆ closure (range orb)) ∧
          (∀ par, InWedge crit cf ε₀ c₀ par →
            ∃! T : Set State, IsEmbeddedTorus 1 T ∧ Invariant sys par T ∧ T ⊆ region ∧
              traceSet chart par rad T ⊆ CountBox branch r₀ par) ∧
          (∀ par, 0 < par.2 → par.2 < ε₀ → |par.1 - crit par.2| < c₀ * par.2 →
            0 ≤ cf.rho * cf.cubic * (par.1 - crit par.2) →
            ∀ T : Set State, IsEmbeddedTorus 1 T → Invariant sys par T → T ⊆ region →
              traceSet chart par rad T ⊆ CountBox branch r₀ par → False))

/-- **Theorem 2.2** from normalized simple type II crossing data `SimpleII`. -/
theorem theorem_2_2 {sys : System} {cyc : Cycle sys} {chart : Chart} {raw : Raw}
    {m : Sect → ℝ} {cf : Coeff} (hyp : SimpleII cyc chart raw m cf) :
    Nonempty (Theorem2_2 hyp) := by
  obtain ⟨ret⟩ := hyp.data.coordinates.returnExists
  have lay := hyp.matching ret
  obtain ⟨branch, hg, _⟩ := lay.jet.branch
  have hcont := hyp.continued ret hg
  obtain ⟨rate, red⟩ := lay.reduce hg
  refine ⟨⟨ret, branch, hg, hyp.divIntegral ret, hcont, red.smoothS, ?_, ?_⟩⟩
  · intro ha
    obtain ⟨outer, houter, huni⟩ := Isolation.uniform lay.jet ha
    obtain ⟨region, rad, ht, _, hlt, htrace⟩ := ret.traceTube lay.jet houter
    have hcl : ∀ᶠ par in 𝓝 (0 : Params), ‖branch par‖ < outer :=
      hg.smooth.atBase.continuousAt.norm.eventually_lt continuousAt_const
        (by rw [show branch (0 : Params × Sect).1 = 0 from hg.initial, norm_zero]; exact houter)
    refine ⟨region, ht, ?_⟩
    filter_upwards [htrace, hcl, hg.solves, hcont.fixed, hcont.periodic,
      red.realMultipliers ha, huni, hg.nearPlace.eventually (ret.inside ht)] with
        par htr hb hz _ hper hreal hu hin heps
    obtain ⟨left, right, _, _, hsplit⟩ := hreal heps
    refine ⟨⟨lambda3 rate par, left, right, hsplit⟩, fun points => ⟨?_, ?_⟩⟩
    · rintro ⟨hsub, hc, hn, hi⟩
      obtain ⟨hcomp, hne, hstep, hcov⟩ := htr points hsub hc hn hi
      have hpts_lt : ∀ pt ∈ traceSet chart par rad points, ‖pt‖ < outer :=
        fun _ hm => (mem_closedBall_zero_iff.mp hm.1).trans_lt hlt
      have hunique := hu heps (branch par) hb hz _ hcomp hne hpts_lt hstep
      exact hcov.singleton hi hunique hper
    · rintro rfl; exact ⟨hin, hper.invariant⟩
  · intro ha
    obtain ⟨crit, hc⟩ := red.critical
    have hosc : Oscillatory ret cf branch rate crit :=
      ⟨hcont, red.weak.smooth, red.weakRoot, red.weakUnique,
       hc.smooth, red.pairIff ha hc, red.shift hc, ret.orbitError hg hc, ret.periodError hg hc,
       red.conjugates ha hc, red.angle ha hc, red.weakExpansion hc, red.transverse ha hc, red.speed ha hc⟩
    obtain ⟨lyap⟩ := hyp.lyapunov ret red hc ha
    refine ⟨rate, crit, red, hc, hosc, ⟨lyap⟩, ?_⟩
    intro hL
    obtain ⟨wt⟩ := SimpleII.wedgeTori lyap ha hL
    obtain ⟨lc⟩ := SimpleII.localCount wt ha hL
    have hw_to_0 : ∀ par : Params, InWedge crit cf lc.ε₁ lc.c₁ par → InWedge crit cf wt.ε₀ wt.c₀ par :=
      fun par hw =>
        ⟨hw.1, hw.2.1.trans_le lc.hε₁_le, hw.2.2.1,
         hw.2.2.2.1.trans_le (mul_le_mul_of_nonneg_right lc.hc₁_le hw.1.le), hw.2.2.2.2⟩
    refine ⟨wt.region, wt.rad, lc.ε₁, lc.c₁, lc.r₀, wt.wc.C_sh,
      wt.torusParam, wt.torus, wt.wc.γ, wt.wc.Θ,
      wt.htube, wt.hrad, lc.hε₁, lc.hc₁, lc.hr₀, wt.wc.hC_sh,
      wt.torus_def, ?_, ?_, ?_,
      fun par hw => lc.existsUnique_in_wedge hw,
      lc.none_outside_wedge⟩
    · intro par hw
      have hw0 := hw_to_0 par hw
      exact ⟨wt.torus_embedded par hw0, wt.torus_invariant par hw0, wt.torus_in_tube par hw0,
        wt.torus_section par hw0, wt.torus_shrink par hw0, wt.torus_nh par hw0⟩
    · intro ε η hε hεlt hη
      obtain ⟨μ, hw0, hμlt, hper⟩ := wt.torus_periodic_near ε (min η (lc.c₁ * ε))
        hε (hεlt.trans_le lc.hε₁_le) (lt_min hη (mul_pos lc.hc₁ hε))
      exact ⟨μ, ⟨hε, hεlt, hw0.2.2.1, hμlt.trans_le (min_le_right _ _), hw0.2.2.2.2⟩,
        hμlt.trans_le (min_le_left _ _), hper⟩
    · intro ε η hε hεlt hη
      obtain ⟨μ, hw0, hμlt, hdense⟩ := wt.torus_dense_near ε (min η (lc.c₁ * ε))
        hε (hεlt.trans_le lc.hε₁_le) (lt_min hη (mul_pos lc.hc₁ hε))
      exact ⟨μ, ⟨hε, hεlt, hw0.2.2.1, hμlt.trans_le (min_le_right _ _), hw0.2.2.2.2⟩,
        hμlt.trans_le (min_le_left _ _), hdense⟩

/-- **Theorem 2.2** starting purely from a reference fast cycle `cyc : Cycle sys` satisfying the
non-vacuous canonical simple type II crossing condition `CycleSimpleII cyc`. -/
theorem theorem_2_2_from_cycle {sys : System} {cyc : Cycle sys} (h : CycleSimpleII cyc) :
    ∃ (chart : Chart) (raw : Raw) (m : Sect → ℝ) (hyp : SimpleII cyc chart raw m h.coeff),
      Nonempty (Theorem2_2 hyp) := by
  obtain ⟨chart, raw, m, hyp⟩ := h.exists_simpleII
  exact ⟨chart, raw, m, hyp, theorem_2_2 hyp⟩

end ToralFSN
