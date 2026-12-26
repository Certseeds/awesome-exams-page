module

public import awesome_exams.ma103.midterm.y2022_fall.p1_2.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2022_fall.p1_2

@[expose] public section

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt matB matC matD
  rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
  norm_num

end

end awesome_exams.ma103.midterm.y2022_fall.p1_2
