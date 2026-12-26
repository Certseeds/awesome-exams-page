module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p2_1

open scoped Matrix

@[expose] public section

/-- 下三角矩阵 `A = [[1, 0, 0], [a, 1, 0], [b, 3, 2]]`。 -/
noncomputable def matA (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     a, 1, 0;
     b, 3, 2]

/-- 候选逆矩阵 `A⁻¹` 的显式表达式。 -/
noncomputable def matAinv (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     -a, 1, 0;
     (3 * a - b) / 2, -3 / 2, 1 / 2]

end

end awesome_exams.ma103.midterm.y2024_spring.p2_1
