module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p2_2

open scoped Matrix

@[expose] public section

/-- 三阶矩阵 `B = [[1, 0, 2], [0, 2, 0], [-1, 0, 3]]`，行列式为 `10`。 -/
noncomputable def matB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 2;
     0, 2, 0;
     -1, 0, 3]

end

end awesome_exams.ma103.midterm.y2024_spring.p2_2
