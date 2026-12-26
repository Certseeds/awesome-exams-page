module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p2_3

open scoped Matrix

@[expose] public section

/-- 矩阵 `A = [[1, -1, 1], [-1, 1, -1], [2, -2, 2]]`，满足 `A ^ 2 = 4 • A`。 -/
noncomputable def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, 1;
     -1, 1, -1;
     2, -2, 2]

end

end awesome_exams.ma103.midterm.y2024_spring.p2_3
