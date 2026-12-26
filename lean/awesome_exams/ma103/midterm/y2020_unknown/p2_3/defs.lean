module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p2_3

open scoped Matrix

@[expose] public section

/-- 题目给定的含参单位下三角矩阵 `A = [[1, 0, 0], [a, 1, 0], [b, c, 1]]`。 -/
noncomputable def matA (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     a, 1, 0;
     b, c, 1]

end

end awesome_exams.ma103.midterm.y2020_unknown.p2_3
