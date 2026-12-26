module

public import awesome_exams.ma103.midterm.y2020_unknown.p2_3.statement

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p2_3

open scoped Matrix

public section

set_option linter.dupNamespace false in
theorem p2_3 : p2_3_stmt := by
  intro a b c
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA, Matrix.mul_apply, Fin.sum_univ_three]
  ring

end

end awesome_exams.ma103.midterm.y2020_unknown.p2_3
