module

public import awesome_exams.ma127.midterm.y2019_spring.p6.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith.Frontend

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p6

@[expose] public section

set_option linter.flexible false in
theorem p6 : p6_stmt := by
  constructor
  · simp [pointP6, plane6]
    norm_num
  constructor
  · simp [pointQ6, plane6]
  constructor
  · simp [dot3, normal6, pointP6, pointQ6, Fin.sum_univ_three]
    norm_num
  constructor
  · simp [dot3, normal6, normalGiven6, Fin.sum_univ_three]
    norm_num
  · intro X
    simp [dot3, plane6, normal6, pointP6, Fin.sum_univ_three]
    constructor <;> intro h <;> linarith

end

end awesome_exams.ma127.midterm.y2019_spring.p6
