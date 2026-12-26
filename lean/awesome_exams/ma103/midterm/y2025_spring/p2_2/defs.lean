module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p2_2

open scoped Matrix

@[expose] public section

/-- 题目给定的含参 `3 × 3` 实矩阵 `A(t) = [[1,2,-2],[4,t,3],[3,-1,1]]`。 -/
noncomputable def matA (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, -2;
     4, t, 3;
     3, -1, 1]

end

end awesome_exams.ma103.midterm.y2025_spring.p2_2
