module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p2_4

open scoped Matrix

@[expose] public section

/-- 题目给定的 `4 × 4` 实矩阵 `A`。 -/
noncomputable def matA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1;
     2, 2, 2, 4;
     1, 1, 2, 3;
     3, 3, 5, 8]

end

end awesome_exams.ma103.midterm.y2025_spring.p2_4
