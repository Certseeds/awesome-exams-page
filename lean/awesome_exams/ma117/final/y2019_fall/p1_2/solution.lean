module

public import awesome_exams.ma117.final.y2019_fall.p1_2.statement
set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p1_2

open MeasureTheory
open scoped Interval

public section

theorem p1_2 : p1_2_stmt := by
  intro a f hf
  rw [intervalIntegral.integral_comp_sub_left]
  simp

end

end awesome_exams.ma117.final.y2019_fall.p1_2
