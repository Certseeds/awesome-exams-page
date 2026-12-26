module

public import awesome_exams.ma117.midterm.y2020_fall.p1_3.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2020_fall.p1_3

open MeasureTheory

public section

theorem p1_3 : p1_3_stmt := by
  have h1 : (∫ x in (0 : ℝ)..6, (x ^ 2 + 6)) = 108 := by
    rw [intervalIntegral.integral_add]
    · simp
      norm_num
    · exact (continuous_id.pow 2).intervalIntegrable 0 6
    · exact continuous_const.intervalIntegrable 0 6
  unfold p1_3_stmt
  rw [h1]
  norm_num

end

end awesome_exams.ma117.midterm.y2020_fall.p1_3
