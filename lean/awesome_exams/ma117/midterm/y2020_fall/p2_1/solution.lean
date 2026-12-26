module

public import awesome_exams.ma117.midterm.y2020_fall.p2_1.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2020_fall.p2_1

open MeasureTheory

public section

theorem p2_1 : p2_1_stmt := by
  have hneg : (∫ x in (-Real.pi / 2)..(Real.pi / 2),
      (Real.sin (-x)) ^ 5 * (Real.cos (-x)) ^ 3)
      = ∫ x in (-Real.pi / 2)..(Real.pi / 2), (Real.sin x) ^ 5 * (Real.cos x) ^ 3 := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => (Real.sin x) ^ 5 * (Real.cos x) ^ 3)
      (a := -(Real.pi / 2)) (b := Real.pi / 2)
    simpa [neg_div] using h
  have hodd : ∀ x : ℝ, (Real.sin (-x)) ^ 5 * (Real.cos (-x)) ^ 3 =
      -((Real.sin x) ^ 5 * (Real.cos x) ^ 3) := by
    intro x
    rw [Real.sin_neg, Real.cos_neg]
    ring
  have h2 : (∫ x in (-Real.pi / 2)..(Real.pi / 2),
      (Real.sin (-x)) ^ 5 * (Real.cos (-x)) ^ 3)
      = - ∫ x in (-Real.pi / 2)..(Real.pi / 2), (Real.sin x) ^ 5 * (Real.cos x) ^ 3 := by
    simp_rw [hodd]
    exact intervalIntegral.integral_neg
  rw [hneg] at h2
  linarith

end

end awesome_exams.ma117.midterm.y2020_fall.p2_1
