module

public import awesome_exams.ma103.midterm.y2020_unknown.p2_1.statement

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p2_1

open scoped Matrix

public section

set_option linter.dupNamespace false in
theorem p2_1 : p2_1_stmt := by
  intro n A B hA hB
  apply Matrix.inv_eq_right_inv
  rw [Matrix.fromBlocks_multiply]
  have hAi : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hBi : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  simp [Matrix.mul_nonsing_inv A hAi, Matrix.mul_nonsing_inv B hBi, Matrix.fromBlocks_one]

end

end awesome_exams.ma103.midterm.y2020_unknown.p2_1
