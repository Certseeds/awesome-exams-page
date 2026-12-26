module

public import awesome_exams.ma103.midterm.y2020_unknown.p5.statement

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p5

open scoped Matrix

public section

set_option linter.dupNamespace false in
theorem p5_1 : p5_1_stmt := by
  norm_num [eMat, Matrix.det_fin_three]

set_option linter.dupNamespace false in
theorem p5_2 : p5_2_stmt := by
  norm_num [fMat, Matrix.det_fin_two]

set_option linter.dupNamespace false in
theorem p5_3 : p5_3_stmt := by
  intro x
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
      fMat, matA, eMat, T] <;>
    ring

set_option linter.dupNamespace false in
theorem p5 : p5_stmt := ⟨p5_1, p5_2, p5_3⟩

end

end awesome_exams.ma103.midterm.y2020_unknown.p5
