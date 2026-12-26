module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p2_2

open scoped Matrix

@[expose] public section

/-- 题目给定的 `2 × 2` 实矩阵 `J = [[1, 0], [1, 1]]`。 -/
def matJ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0;
     1, 1]

end

end awesome_exams.ma103.midterm.y2022_fall.p2_2
