module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p2_5

open scoped Matrix

@[expose] public section

/-- 题目给定的 `3 × 2` 实矩阵 `A = [[1, 1], [1, 0], [0, -1]]`。 -/
def matA : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 1;
     1, 0;
     0, -1]

/-- 题目给定的三维实向量 `b = ![1, 2, 7]`。 -/
def vecB : Fin 3 → ℝ := ![1, 2, 7]

/-- 最小二乘解 `x̂ = ![4, -5]`。 -/
def xHat : Fin 2 → ℝ := ![4, -5]

end

end awesome_exams.ma103.midterm.y2020_unknown.p2_5
