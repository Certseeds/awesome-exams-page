module

public import awesome_exams.ma117.midterm.y2019_fall.p2_3.statement
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p2_3

open Filter Topology

public section

/-- 第 2-3 题证明：由极限保号性得二阶导两侧异号。 -/
theorem p2_3 : p2_3_stmt := by
  intro f _ _ _ hlim
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), (1 / 2 : ℝ) < deriv (deriv f) x / x :=
    hlim.eventually (eventually_gt_nhds (by norm_num))
  have hset : {x : ℝ | (1 / 2 : ℝ) < deriv (deriv f) x / x} ∈ 𝓝[≠] (0 : ℝ) := hev
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.mp hset
  refine ⟨r, hr, ?_, ?_⟩
  · intro x hx
    have hxball : x ∈ Metric.ball (0 : ℝ) r ∩ {0}ᶜ := by
      constructor
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hx.2]
        linarith [hx.1]
      · exact ne_of_lt hx.2
    have hgt : (1 / 2 : ℝ) < deriv (deriv f) x / x := hrsub hxball
    have hxne : x ≠ 0 := ne_of_lt hx.2
    have hxneg : x < 0 := hx.2
    have hmul := mul_lt_mul_of_neg_left hgt hxneg
    have hcancel : x * (deriv (deriv f) x / x) = deriv (deriv f) x := by
      field_simp
    rw [hcancel] at hmul
    nlinarith
  · intro x hx
    have hxball : x ∈ Metric.ball (0 : ℝ) r ∩ {0}ᶜ := by
      constructor
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
        exact hx.2
      · exact ne_of_gt hx.1
    have hgt : (1 / 2 : ℝ) < deriv (deriv f) x / x := hrsub hxball
    have hxne : x ≠ 0 := ne_of_gt hx.1
    have hxpos : 0 < x := hx.1
    have hmul := mul_lt_mul_of_pos_left hgt hxpos
    have hcancel : x * (deriv (deriv f) x / x) = deriv (deriv f) x := by
      field_simp
    rw [hcancel] at hmul
    nlinarith

end

end awesome_exams.ma117.midterm.y2019_fall.p2_3
