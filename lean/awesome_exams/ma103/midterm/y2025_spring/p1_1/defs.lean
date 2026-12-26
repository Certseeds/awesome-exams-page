module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p1_1

open scoped Matrix

@[expose] public section

/-- 题目给定的 `4 × 3` 实矩阵 `P`（非方阵，满列秩，秩为 3）。 -/
noncomputable def matP : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1, 1, 1;
     0, 2, 2;
     0, 0, 3;
     1, 2, 3]

end

end awesome_exams.ma103.midterm.y2025_spring.p1_1
