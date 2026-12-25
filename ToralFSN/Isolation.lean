module

public import ToralFSN.Extrema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Filter Topology Set
open scoped ContDiff
namespace ToralFSN
namespace Isolation

variable {K : Params × Sect → Sect} {a d e j β cost width tol : ℝ}

structure Scales (a d e j β cost width tol : ℝ) : Prop where
  pos : 0 < tol
  small : 5 * tol < 1 / 2
  relative : 4 * tol < width
  narrow : width < 1
  drive : tol + |d| * (4 * tol) + |e| * width < -a / 4
  weak : tol + |j| * (4 * tol) < |β| * width
  second : cost * tol < -a / 4

private theorem thresholds (ha : a < 0) (hb : β ≠ 0) (d e j cost : ℝ) :
    ∃ width tol, Scales a d e j β cost width tol := by
  have nearby : ∀ᶠ val in 𝓝[>] (0 : ℝ), val < 1 ∧ |e| * val < -a / 4 := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact (gt_mem_nhds (by norm_num : (0 : ℝ) < 1) : ∀ᶠ val in 𝓝 (0 : ℝ), val < 1).and
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simp; linarith))
  have hpos : ∀ᶠ val in 𝓝[>] (0 : ℝ), 0 < val := self_mem_nhdsWithin
  obtain ⟨width, hwpos, hw, hd⟩ := (hpos.and nearby).exists
  have choose (coeff bound : ℝ) (hp : 0 < bound) :
      ∀ᶠ val in 𝓝[>] (0 : ℝ), coeff * val < bound :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simpa))
  have hab : 0 < -a / 4 := by linarith
  obtain ⟨tol, ht, h1, h2, h3, h4, h5⟩ := (hpos.and ((choose 5 (1/2) (by norm_num)).and
    ((choose 4 width hwpos).and ((choose (1 + 4 * |d|) (-a / 4 - |e| * width) (sub_pos.mpr hd)).and
    ((choose (1 + 4 * |j|) (|β| * width) (mul_pos (abs_pos.mpr hb) hwpos)).and
    (choose cost _ hab)))))).exists
  exact ⟨width, tol, ht, h1, h2, hw, by linarith only [h3], by linarith only [h4], h5⟩

private theorem components {vec : Sect} {bound : ℝ} :
    ‖vec‖ ≤ bound ↔ |vec.1| ≤ bound ∧ |vec.2.1| ≤ bound ∧ |vec.2.2| ≤ bound := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]

private theorem isolate (sc : Scales a d e j β cost width tol) (ha : a < 0) (hb : β ≠ 0)
    {par : Params} (he : 0 < par.2) (he' : par.2 * cost < tol ^ 2)
    (hweak : 0 ≤ 1 + par.2 * β) {base : Sect} (hz : K (par, base) = 0)
    {points : Set Sect} (hc : IsCompact points) (hne : points.Nonempty)
    (hf : MapsTo (step K par) points points) (hr : SurjOn (step K par) points points)
    (hdata : ∀ pt ∈ points, ∀ other ∈ insert base points,
      ‖K (par, pt) - K (par, other) - action a d e j β (pt - other)‖ ≤ tol * ‖pt - other‖ ∧
      ‖K (par, pt) - K (par, other)‖ ≤ cost * ‖pt - other‖)
    (hcost : 0 < cost) : points = {base} := by
  let xx := fun (pt : Sect) => pt.1 - base.1
  let yy := fun (pt : Sect) => pt.2.1 - base.2.1
  let zz := fun (pt : Sect) => pt.2.2 - base.2.2
  obtain ⟨peak, hpeak, hmax⟩ := hc.exists_isMaxOn hne
    (show ContinuousOn (fun pt => ‖pt - base‖) points by fun_prop)
  let size := ‖peak - base‖
  have bound : ∀ pt ∈ points, ‖pt - base‖ ≤ size := isMaxOn_iff.mp hmax
  rcases (norm_nonneg (peak - base)).eq_or_lt with heq | hm
  · have hall : ∀ pt ∈ points, pt = base := fun pt hp => sub_eq_zero.mp
      (norm_le_zero_iff.mp ((bound pt hp).trans heq.ge))
    exact eq_singleton_iff_unique_mem.mpr ⟨(hall peak hpeak) ▸ hpeak, hall⟩
  change 0 < size at hm
  have hxx : ∀ pt ∈ points, |xx pt| ≤ size := fun pt hp => (components.mp (bound pt hp)).1
  have estimates (pt) (hp : pt ∈ points) :
      |(K (par, pt)).1 - yy pt| ≤ tol * size ∧
      |(K (par, pt)).2.1 - (-a * xx pt + d * yy pt + e * zz pt)| ≤ tol * size ∧
      |(K (par, pt)).2.2 - (j * yy pt + β * zz pt)| ≤ tol * size := by
    have h := (hdata pt hp base (mem_insert _ _)).1
    rw [hz, sub_zero] at h
    exact components.mp (h.trans (mul_le_mul_of_nonneg_left (bound pt hp) sc.pos.le))
  have slow (pt) (hp : pt ∈ points) :
      |(K (par, pt)).2.1| ≤ cost * size ∧ |(K (par, pt)).2.2| ≤ cost * size := by
    have h := (hdata pt hp base (mem_insert _ _)).2
    rw [hz, sub_zero] at h
    exact (components.mp (h.trans (mul_le_mul_of_nonneg_left (bound pt hp) hcost.le))).2
  have dx (pt : Sect) : xx (step K par pt) - xx pt = (K (par, pt)).1 := by simp [xx, step]
  have dy (pt : Sect) : yy (step K par pt) - yy pt = par.2 * (K (par, pt)).2.1 := by simp [yy, step]
  have dz (pt : Sect) : zz (step K par pt) - zz pt = par.2 * (K (par, pt)).2.2 := by simp [zz, step]
  have bx : ContinuousOn xx points := by unfold xx; fun_prop
  have byy : ContinuousOn yy points := by unfold yy; fun_prop
  have bzz : ContinuousOn zz points := by unfold zz; fun_prop
  have hy : ∀ pt ∈ points, |yy pt| ≤ 4 * tol * size := by
    refine tilt hc hne hf bx byy sc.pos hxx ?_ ?_
    · intro pt hp
      rw [dx]
      exact (estimates pt hp).1
    · intro pt hp
      rw [dy, abs_mul, abs_of_pos he]
      calc
        _ ≤ par.2 * (cost * size) := mul_le_mul_of_nonneg_left (slow pt hp).1 he.le
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he'.le hm.le
  have hzz : ∀ pt ∈ points, |zz pt| ≤ width * size := by
    refine weakBound hc hne hf hr bzz he hb hweak ?_
    intro pt hp
    have hid : zz (step K par pt) - (1 + par.2 * β) * zz pt =
        par.2 * ((K (par, pt)).2.2 - β * zz pt) := by linarith only [dz pt]
    rw [hid, abs_mul, abs_of_pos he, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ he.le
    have hj : |j * yy pt| ≤ |j| * (4 * tol * size) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy pt hp) (abs_nonneg _)
    have hh := abs_le.mp (estimates pt hp).2.2
    have hsum := mul_lt_mul_of_pos_right sc.weak hm
    exact abs_le.mpr (by constructor <;> linarith only [hh.1, hh.2, (abs_le.mp hj).1, (abs_le.mp hj).2, hsum])
  have hpk : |xx peak| = size := by
    apply (hxx peak hpeak).eq_of_not_lt
    intro hlt
    have hy' := (hy peak hpeak).trans_lt (mul_lt_mul_of_pos_right (sc.relative.trans sc.narrow) hm)
    have hz' := (hzz peak hpeak).trans_lt (mul_lt_mul_of_pos_right sc.narrow hm)
    rw [one_mul] at hy' hz'
    have hlt' : ‖peak - base‖ < size := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt hlt (max_lt hy' hz')
    exact (lt_irrefl size) hlt'
  exfalso
  refine fastPeak (yy := yy) hpeak hf hr hxx hpk hm sc.small he (neg_pos.mpr ha) sc.second ?_ ?_ ?_
  · intro pt hp
    rw [dx]
    have hf' := abs_le.mp (estimates pt hp).1
    have hy' := abs_le.mp (hy pt hp)
    exact abs_le.mpr (by constructor <;> linarith only [hf'.1, hf'.2, hy'.1, hy'.2])
  · intro pt hp
    rw [dy, ← mul_sub, abs_mul, abs_of_pos he]
    apply mul_le_mul_of_nonneg_left _ he.le
    have hd := mul_le_mul_of_nonneg_left (hy pt hp) (abs_nonneg d)
    have het := mul_le_mul_of_nonneg_left (hzz pt hp) (abs_nonneg e)
    rw [← abs_mul] at hd het
    have hg := abs_le.mp (estimates pt hp).2.1
    have hsum := mul_lt_mul_of_pos_right sc.drive hm
    exact abs_le.mpr (by constructor <;> linarith only [hg.1, hg.2, hsum,
      (abs_le.mp hd).1, (abs_le.mp hd).2, (abs_le.mp het).1, (abs_le.mp het).2])
  · intro pt hp
    rw [dx, dx, dy]
    have h := (components.mp (hdata (step K par pt) (hf hp) pt (mem_insert_of_mem _ hp)).1).1
    have hchange : (step K par pt - pt).2.1 = par.2 * (K (par, pt)).2.1 := by simp [step]
    simp only [action, Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub] at h
    rw [show (step K par pt).2.1 - pt.2.1 = par.2 * (K (par, pt)).2.1 from hchange] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ sc.pos.le)
    have hnonneg := mul_nonneg (mul_nonneg he.le hcost.le) hm.le
    rw [components]
    simp only [step, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, abs_mul, abs_of_pos he]
    have hbound := slow pt hp
    have h1 := mul_le_mul_of_nonneg_left hbound.1 he.le
    have h2 := mul_le_mul_of_nonneg_left hbound.2 he.le
    exact ⟨le_add_of_nonneg_right hnonneg, by linarith only [h1, abs_nonneg (K (par, pt)).1],
      by linarith only [h2, abs_nonneg (K (par, pt)).1]⟩

theorem uniform {K : Params × Sect → Sect} {a d e j β : ℝ}
    (jet : SectionJet K a d e j β) (ha : a < 0) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ᶠ par in 𝓝 (0 : Params), 0 < par.2 →
      ∀ base : Sect, ‖base‖ < radius → K (par, base) = 0 →
        ∀ points : Set Sect, IsCompact points → points.Nonempty → (∀ pt ∈ points, ‖pt‖ < radius) →
          step K par '' points = points → points = {base} := by
  have hstrict := jet.smooth.atBase.hasStrictFDerivAt_fderiv (by simp)
  obtain ⟨cost, hcost, hlip⟩ := hstrict.isBigO_sub.exists_pos
  obtain ⟨width, tol, sc⟩ := thresholds ha jet.weak d e j cost
  obtain ⟨radius, hr, hbound⟩ := Metric.eventually_nhds_iff.mp
    ((hstrict.isLittleO.bound sc.pos).and hlip.bound)
  refine ⟨radius, hr, ?_⟩
  have hsmall : ∀ᶠ par in 𝓝 (0 : Params), ‖par‖ < radius :=
    continuousAt_id.norm.eventually_lt continuousAt_const (by simpa)
  have he : ∀ᶠ par in 𝓝 (0 : Params), par.2 * cost < tol ^ 2 :=
    (continuousAt_snd.mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa using sq_pos_of_pos sc.pos)
  have hb : ∀ᶠ par in 𝓝 (0 : Params), 0 < 1 + par.2 * β :=
    continuousAt_const.eventually_lt (continuousAt_const.add (continuousAt_snd.mul continuousAt_const))
      (by simp)
  filter_upwards [hsmall, he, hb] with par hp he' hb' heps base hbase hz points hc hne hpts hinv
  have hf : MapsTo (step K par) points points := mapsTo_iff_image_subset.mpr hinv.le
  refine isolate sc ha jet.weak heps he' hb'.le hz hc hne hf hinv.ge ?_ hcost
  intro pt hpt other hother
  have hoth : ‖other‖ < radius := by
    rcases mem_insert_iff.mp hother with rfl | hm
    · exact hbase
    · exact hpts _ hm
  have hdist : dist ((par, pt), (par, other)) ((0, 0), (0, 0)) < radius := by
    change dist ((par, pt), (par, other)) 0 < radius
    rw [dist_zero_right, Prod.norm_mk, Prod.norm_mk, Prod.norm_mk]
    exact max_lt (max_lt hp (hpts _ hpt)) (max_lt hp hoth)
  have hpair := hbound hdist
  change ‖K (par, pt) - K (par, other) - fderiv ℝ K 0 ((par, pt) - (par, other))‖ ≤
      tol * ‖(par, pt) - (par, other)‖ ∧
      ‖K (par, pt) - K (par, other)‖ ≤ cost * ‖(par, pt) - (par, other)‖ at hpair
  have same : (par, pt) - (par, other) = ((0 : Params), pt - other) := by simp
  rwa [same, jet.linear, Prod.norm_mk (0 : Params) (pt - other), norm_zero,
    max_eq_right (norm_nonneg _)] at hpair

end Isolation

theorem SectionJet.realIsolation {K : Params × Sect → Sect} {a d e j β : ℝ}
    (jet : SectionJet K a d e j β) (ha : a < 0) :
    ∃ branch radius, ZeroGraph K 0 branch ∧ 0 < radius ∧
      ∀ᶠ par in 𝓝 (0 : Params), 0 < par.2 →
        ‖branch par‖ < radius ∧
        ∀ points : Set Sect, IsCompact points → points.Nonempty → (∀ pt ∈ points, ‖pt‖ < radius) →
          (step K par '' points = points ↔ points = {branch par}) := by
  obtain ⟨branch, hg, hfix, _⟩ := jet.branch
  obtain ⟨radius, hr, huni⟩ := Isolation.uniform jet ha
  refine ⟨branch, radius, hg, hr, ?_⟩
  have hinit : branch 0 = 0 := hg.initial
  have hcl : ∀ᶠ par in 𝓝 (0 : Params), ‖branch par‖ < radius :=
    hg.smooth.atBase.continuousAt.norm.eventually_lt continuousAt_const (by simpa [hinit])
  filter_upwards [hcl, hg.solves, hfix, huni] with par hp hz hf hu heps
  refine ⟨hp, fun points hc hn hpts => ⟨hu heps _ hp hz points hc hn hpts, ?_⟩⟩
  rintro rfl
  rw [image_singleton, hf]

end ToralFSN
