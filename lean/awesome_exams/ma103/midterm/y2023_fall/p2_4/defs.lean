module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p2_4

open scoped Matrix

@[expose] public section

/-- 最小二乘问题的系数矩阵 `A`（对应方程 `x + 2y = 1`、`x - y = 2`、`y = -1`）。 -/
noncomputable def matA : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 2;
     1, -1;
     0, 1]

/-- 最小二乘问题的右端向量 `b = (1, 2, -1)`。 -/
noncomputable def vecB : Fin 3 → ℝ := ![1, 2, -1]

end

end awesome_exams.ma103.midterm.y2023_fall.p2_4
