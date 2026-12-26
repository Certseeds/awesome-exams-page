module

public import awesome_exams.ma103.midterm.y2024_spring.p2_2.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_spring.p2_2

open scoped Matrix

@[expose] public section

theorem p2_2 : p2_2_stmt := by
  have hdet : Matrix.det matB = 10 := by
    norm_num [matB, Matrix.det_fin_three]
  refine ⟨hdet, ?_⟩
  intro A hA
  have hunit : IsUnit (Matrix.det matB) := by
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det matB A hunit, hA]

end

end awesome_exams.ma103.midterm.y2024_spring.p2_2
