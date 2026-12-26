module

public import awesome_exams.ma127.midterm.y2025_spring.p2_1.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p2_1

@[expose] public section

theorem p2_1 : p2_1_stmt := by
  ext i
  fin_cases i <;>
    simp [proj21, Fin.sum_univ_three] <;>
    norm_num

end

end awesome_exams.ma127.midterm.y2025_spring.p2_1
