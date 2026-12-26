module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p1_3

open scoped Matrix

@[expose] public section

/-- 齐次线性方程组的系数矩阵：第 3 行第 3 列为 `5 - k`。 -/
noncomputable def matA (k : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 2, -4, 3;
     1, 3, -2, -2;
     1, 5, 5 - k, -12]

end

end awesome_exams.ma103.midterm.y2024_spring.p1_3
