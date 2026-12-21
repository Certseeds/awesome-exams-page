module

public import awesome_exams.ma127.final.y2019_spring.p1_2.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2019_spring.p1_2

public section

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt PlanePerpendicular normal1_2 normal2_2
  simp [Fin.sum_univ_three]
  norm_num

end

end awesome_exams.ma127.final.y2019_spring.p1_2
