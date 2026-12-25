module

public import ToralFSN.RealCase
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
namespace ToralFSN

theorem compactRate {fn : ℝ × ℝ → State} (hd : ∀ val ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ fn (0, val)) :
    ∃ cost : ℝ, 0 < cost ∧ ∀ᶠ eps in 𝓝 (0 : ℝ),
      ∀ val ∈ Icc (0 : ℝ) 1, dist (fn (eps, val)) (fn (0, val)) ≤ cost * |eps| := by
  let pred := fun arg : ℝ × ℝ => fun val : ℝ => arg.2 * dist (fn (arg.1, val)) (fn (0, val)) ≤ |arg.1|
  have he : ∀ val ∈ Icc (0 : ℝ) 1, ∀ᶠ arg in 𝓝 (((0 : ℝ), (0 : ℝ)), val), pred arg.1 arg.2 := by
    intro val hv
    obtain ⟨bound, win, hw, hLip⟩ := ((hd val hv).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
    let base := (((0 : ℝ), (0 : ℝ)), val)
    have ht : Tendsto (fun arg : Params × ℝ => (arg.1.1, arg.2)) (𝓝 base) (𝓝 (0, val)) :=
      (continuous_fst.fst.prodMk continuous_snd).tendsto _
    have h0 : Tendsto (fun arg : Params × ℝ => ((0 : ℝ), arg.2)) (𝓝 base) (𝓝 (0, val)) :=
      (continuous_const.prodMk continuous_snd).tendsto _
    have hcost : ∀ᶠ arg : Params × ℝ in 𝓝 base, arg.1.2 * bound < (1 : ℝ) :=
      ((continuous_fst.snd.mul continuous_const).continuousAt).eventually_lt continuousAt_const (by simp [base])
    filter_upwards [ht.eventually (eventually_mem_set.mpr hw), h0.eventually (eventually_mem_set.mpr hw), hcost]
      with arg hp hq hc
    have hl := hLip.dist_le_mul _ hp _ hq
    rw [Prod.dist_eq] at hl
    change dist (fn (arg.1.1, arg.2)) (fn (0, arg.2)) ≤ bound * max (dist arg.1.1 0) (dist arg.2 arg.2) at hl
    rw [dist_self, dist_zero_right, Real.norm_eq_abs, max_eq_left (abs_nonneg _)] at hl
    unfold pred
    rcases le_total arg.1.2 0 with hn | hn
    · exact (mul_nonpos_of_nonpos_of_nonneg hn dist_nonneg).trans (abs_nonneg _)
    apply (mul_le_mul_of_nonneg_left hl hn).trans
    rw [← mul_assoc]; exact mul_le_of_le_one_left (abs_nonneg _) hc.le
  obtain ⟨scale, hs, hu⟩ := positiveSection (base := (0 : ℝ))
    (pred := fun eps scale => ∀ val ∈ Icc (0 : ℝ) 1, pred (eps, scale) val)
    (compactUniform (pred := pred) isCompact_Icc he)
  refine ⟨scale⁻¹, inv_pos.mpr hs, ?_⟩
  filter_upwards [hu] with eps hp val hv
  rw [← div_eq_inv_mul, le_div_iff₀ hs, mul_comm]; exact hp val hv

variable {sys : System} {cyc : Cycle sys} {chart : Chart} {branch : Params → Sect}
  {fn : Params → ℝ} {crit : ℝ → ℝ}

def selected (branch : Params → Sect) (crit : ℝ → ℝ) (eps : ℝ) : Input := place branch (curve crit eps)

def periodAt (ret : Return cyc chart) (branch : Params → Sect) (crit : ℝ → ℝ) (eps : ℝ) : ℝ :=
  ret.duration (selected branch crit eps)

def turnAt (ret : Return cyc chart) (branch : Params → Sect) (crit : ℝ → ℝ) (arg : ℝ × ℝ) : State :=
  ret.path (selected branch crit arg.1) (arg.2 * periodAt ret branch crit arg.1)

namespace Return
variable (ret : Return cyc chart) (hg : ZeroGraph ret.K 0 branch) (hc : Critical fn crit)
include hg hc

theorem selectedZero : selected branch crit 0 = 0 := by rw [selected, hc.origin, hg.atPlace]

theorem periodZero : periodAt ret branch crit 0 = cyc.period := by
  rw [periodAt, ret.selectedZero hg hc, ret.time_zero]

theorem smoothPeriod : SmoothNear (periodAt ret branch crit) 0 := by
  have hs : SmoothNear ret.duration (selected branch crit 0) := by
    rw [ret.selectedZero hg hc]; exact ret.timeGraph.smooth
  exact SmoothNear.comp (fn := selected branch crit) hs (hc.onCurve hg.smoothPlace)

theorem periodError : (fun eps => periodAt ret branch crit eps - cyc.period) =O[𝓝 (0 : ℝ)] fun eps => eps := by
  simpa only [ret.periodZero hg hc] using linear_error ((ret.smoothPeriod hg hc).atBase.differentiableAt (by simp))

theorem orbitError : ∃ cost : ℝ, 0 < cost ∧ ∀ᶠ eps in 𝓝 (0 : ℝ), ∀ phase ∈ Icc (0 : ℝ) 1,
    dist (turnAt ret branch crit (eps, phase)) (cyc.ref (phase * cyc.period)) ≤ cost * |eps| := by
  have hwin (val : ℝ) (hv : val ∈ Icc (0 : ℝ) 1) : val * cyc.period ∈ cyc.window :=
    cyc.window_mem ⟨mul_nonneg hv.1 cyc.positive.le, (mul_le_of_le_one_left cyc.positive.le hv.2).trans
      (by linarith [cyc.positive])⟩
  have hs : ∀ val ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (turnAt ret branch crit) (0, val) := by
    intro val hv
    let pack := fun arg : ℝ × ℝ => (selected branch crit arg.1, arg.2 * periodAt ret branch crit arg.1)
    have hpack : ContDiffAt ℝ ∞ pack (0, val) := by
      have hsel : ContDiffAt ℝ ∞ (selected branch crit) 0 := (hc.onCurve hg.smoothPlace).atBase
      have hper := (ret.smoothPeriod hg hc).atBase
      exact (hsel.comp (0, val) contDiffAt_fst).prodMk (contDiffAt_snd.mul (hper.comp (0, val) contDiffAt_fst))
    have ht : pack (0, val) = (0, val * cyc.period) := by
      simp only [pack, ret.selectedZero hg hc, ret.periodZero hg hc]
    have hj := (ret.smoothPath _ (hwin val hv)).atBase
    rw [← ht] at hj
    exact hj.comp _ hpack
  obtain ⟨cost, hk, hem⟩ := compactRate hs
  refine ⟨cost, hk, ?_⟩
  filter_upwards [hem] with eps he phase hp
  have hz : turnAt ret branch crit (0, phase) = cyc.ref (phase * cyc.period) := by
    unfold turnAt
    rw [ret.selectedZero hg hc, ret.periodZero hg hc, ret.reference (hwin phase hp)]
  rw [← hz]; exact he phase hp

end Return
end ToralFSN
