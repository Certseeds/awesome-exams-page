module

public import awesome_exams.ma212.midterm.y2020_unknown.p3_1.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_1

@[expose] public section

theorem p3_1 : p3_1_stmt := by
  unfold p3_1_stmt
  rw [Fin.sum_univ_four]
  simp [levelCount31, passProb31]
  norm_num

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_1
