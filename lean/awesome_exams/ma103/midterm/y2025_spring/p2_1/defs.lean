module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p2_1

open scoped Matrix

@[expose] public section

/-- 题目给定的上三角可逆矩阵 `A`。 -/
noncomputable def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 6, 4;
     0, 3, 2;
     0, 0, 2]

/-- `A` 的逆矩阵 `A⁻¹`。 -/
noncomputable def matAinv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -2, 0;
     0, 1 / 3, -1 / 3;
     0, 0, 1 / 2]

end

end awesome_exams.ma103.midterm.y2025_spring.p2_1
