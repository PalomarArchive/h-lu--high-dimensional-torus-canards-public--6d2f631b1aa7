module

public import ToralFSN.Section
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Set
namespace ToralFSN.Isolation

theorem chooseSign (val : ℝ) : ∃ sign : ℝ, |sign| = 1 ∧ sign * val = |val| := by
  rcases le_total 0 val with hn | hn
  · exact ⟨1, by simp, by simp [abs_of_nonneg hn]⟩
  · exact ⟨-1, by simp, by simp [abs_of_nonpos hn]⟩

theorem signed {sign val bound : ℝ} (hs : |sign| = 1) (hv : |val| ≤ bound) :
    -bound ≤ sign * val ∧ sign * val ≤ bound :=
  abs_le.mp (by simpa only [abs_mul, hs, one_mul] using hv : |sign * val| ≤ bound)

variable {Space : Type*} [TopologicalSpace Space] {points : Set Space}
  {next : Space → Space} {xx yy zz : Space → ℝ}

theorem tilt (hc : IsCompact points) (hne : points.Nonempty) (hf : MapsTo next points points)
    (hx : ContinuousOn xx points) (hy : ContinuousOn yy points)
    {size tol : ℝ} (hp : 0 < tol)
    (hsize : ∀ pt ∈ points, |xx pt| ≤ size)
    (hfast : ∀ pt ∈ points, |xx (next pt) - xx pt - yy pt| ≤ tol * size)
    (hslow : ∀ pt ∈ points, |yy (next pt) - yy pt| ≤ tol ^ 2 * size) :
    ∀ pt ∈ points, |yy pt| ≤ 4 * tol * size := by
  intro pt hpt
  obtain ⟨sign, hs, heq⟩ := chooseSign (yy pt)
  let test := fun val => sign * yy val + tol * (sign * xx val)
  have htest : ContinuousOn test points :=
    (continuousOn_const.mul hy).add (continuousOn_const.mul (continuousOn_const.mul hx))
  obtain ⟨peak, hm, hmax⟩ := hc.exists_isMaxOn hne htest
  have hstep := isMaxOn_iff.mp hmax (next peak) (hf hm)
  have hpt' := isMaxOn_iff.mp hmax pt hpt
  dsimp only [test] at hstep hpt'
  have hbound : sign * yy peak ≤ 2 * tol * size := by
    by_contra! hlarge
    have hd := (signed hs (hfast peak hm)).1
    have he := (signed hs (hslow peak hm)).1
    have hinc : tol * size < sign * xx (next peak) - sign * xx peak := by
      linarith only [hd, hlarge]
    linarith only [hstep, he, mul_lt_mul_of_pos_left hinc hp]
  have h1 := mul_le_mul_of_nonneg_left (signed hs (hsize peak hm)).2 hp.le
  have h2 := mul_le_mul_of_nonneg_left (signed hs (hsize pt hpt)).1 hp.le
  rw [← heq]
  linarith only [hpt', hbound, h1, h2]

theorem weakBound (hc : IsCompact points) (hne : points.Nonempty)
    (hf : MapsTo next points points) (hb : SurjOn next points points)
    (hz : ContinuousOn zz points) {eps β radius : ℝ} (he : 0 < eps)
    (hn : β ≠ 0) (hs : 0 ≤ 1 + eps * β)
    (hstep : ∀ pt ∈ points, |zz (next pt) - (1 + eps * β) * zz pt| ≤ eps * |β| * radius) :
    ∀ pt ∈ points, |zz pt| ≤ radius := by
  obtain ⟨peak, hpeak, hmax⟩ := hc.exists_isMaxOn hne hz.abs
  suffices |zz peak| ≤ radius from fun pt hp => (isMaxOn_iff.mp hmax pt hp).trans this
  have hmod (pt) (hp : pt ∈ points) :
      abs (|zz (next pt)| - (1 + eps * β) * |zz pt|) ≤ eps * |β| * radius := by
    simpa only [abs_mul, abs_of_nonneg hs] using
      (abs_abs_sub_abs_le _ _).trans (hstep pt hp)
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · obtain ⟨prev, hprev, eprev⟩ := hb hpeak
    have hmax' : |zz prev| ≤ |zz peak| := isMaxOn_iff.mp hmax prev hprev
    have hineq := (abs_le.mp (hmod prev hprev)).2
    rw [eprev, abs_of_neg hneg] at hineq
    apply le_of_mul_le_mul_left _ (mul_pos he (neg_pos.mpr hneg))
    linarith only [hineq, mul_le_mul_of_nonneg_left hmax' hs]
  · have hmax' : |zz (next peak)| ≤ |zz peak| := isMaxOn_iff.mp hmax _ (hf hpeak)
    have hineq := (abs_le.mp (hmod peak hpeak)).1
    rw [abs_of_pos hpos] at hineq
    apply le_of_mul_le_mul_left _ (mul_pos he hpos)
    linarith only [hmax', hineq]

omit [TopologicalSpace Space] in
theorem fastPeak {peak : Space} (hp : peak ∈ points) (hf : MapsTo next points points)
    (hb : SurjOn next points points) {size tol eps force cost : ℝ}
    (hsize : ∀ pt ∈ points, |xx pt| ≤ size) (hpeak : |xx peak| = size)
    (hm : 0 < size) (ht' : 5 * tol < 1 / 2)
    (he : 0 < eps) (ha : 0 < force) (hc : cost * tol < force / 4)
    (hsmall : ∀ pt ∈ points, |xx (next pt) - xx pt| ≤ 5 * tol * size)
    (hdrive : ∀ pt ∈ points, |yy (next pt) - yy pt - eps * (force * xx pt)| ≤
      eps * (force / 4 * size))
    (hsecond : ∀ pt ∈ points,
      |(xx (next (next pt)) - xx (next pt)) - (xx (next pt) - xx pt) -
        (yy (next pt) - yy pt)| ≤ tol * (|xx (next pt) - xx pt| + eps * cost * size)) : False := by
  obtain ⟨prev, hprev, hstep⟩ := hb hp
  obtain ⟨sign, hs, hsign⟩ := chooseSign (xx peak)
  rw [hpeak] at hsign
  have hpv := (signed hs (hsize prev hprev)).2
  have hn := (signed hs (hsize (next peak) (hf hp))).2
  have hdelta := hsmall prev hprev
  rw [hstep] at hdelta
  have hclose : size / 2 < sign * xx prev := by
    linarith only [hsign, (signed hs hdelta).2, mul_lt_mul_of_pos_right ht' hm]
  have hslope : |xx peak - xx prev| = sign * (xx peak - xx prev) := by
    have hnn : 0 ≤ sign * (xx peak - xx prev) := by linarith only [hsign, hpv]
    exact (show |xx peak - xx prev| = |sign * (xx peak - xx prev)| by rw [abs_mul, hs, one_mul]).trans
      (abs_of_nonneg hnn)
  have hfirst := (signed hs (hdrive prev hprev)).1
  have hlast := (signed hs (hsecond prev hprev)).1
  rw [hstep] at hfirst
  rw [hstep, hslope] at hlast
  have hinc : eps * (force / 4 * size) < sign * (yy peak - yy prev) := by
    linarith only [hfirst, mul_lt_mul_of_pos_left hclose (mul_pos he ha)]
  have hnonneg := mul_nonneg (show 0 ≤ 1 - tol by linarith only [ht'])
    (show 0 ≤ sign * (xx peak - xx prev) by linarith only [hsign, hpv])
  linarith only [hinc, hnonneg, hlast, hn, hsign, mul_lt_mul_of_pos_left hc (mul_pos he hm)]

end ToralFSN.Isolation
