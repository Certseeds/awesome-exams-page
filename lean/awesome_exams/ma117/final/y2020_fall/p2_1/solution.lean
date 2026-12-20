module

public import awesome_exams.ma117.final.y2020_fall.p2_1.statement

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Field.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2020_fall.p2_1

public section

private lemma deriv_sq_eq (a : ℝ) : deriv (fun x : ℝ => x ^ 2) a = 2 * a := by
  simp

theorem p2_1 : p2_1_stmt := by
  intro k
  constructor
  · rintro ⟨a, hk, h⟩
    rw [deriv_sq_eq] at hk
    subst hk
    have ha : a ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp ha with rfl | rfl <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨1, by rw [deriv_sq_eq]; norm_num, by norm_num⟩
    · exact ⟨-1, by rw [deriv_sq_eq]; norm_num, by norm_num⟩

end

end awesome_exams.ma117.final.y2020_fall.p2_1
