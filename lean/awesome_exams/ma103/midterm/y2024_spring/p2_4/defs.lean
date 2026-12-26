module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p2_4

open scoped Matrix

@[expose] public section

/-- 方程组 `x = 2`、`y = 3`、`x + y = 6` 的系数矩阵与右端向量。 -/
noncomputable def matA : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0;
     0, 1;
     1, 1]

/-- 右端向量 `b = (2, 3, 6)ᵀ`。 -/
noncomputable def vecB : Fin 3 → ℝ := ![2, 3, 6]

end

end awesome_exams.ma103.midterm.y2024_spring.p2_4
