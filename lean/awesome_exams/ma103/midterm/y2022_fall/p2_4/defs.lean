module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p2_4

open scoped Matrix

@[expose] public section

/-- 题目给定的矩阵 `A = [[2, 1], [3, 7]]`。 -/
def matA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 1;
     3, 7]

/-- Doolittle LU 分解中的单位下三角矩阵 `L = [[1, 0], [3/2, 1]]`。 -/
noncomputable def matL : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0;
     3 / 2, 1]

/-- Doolittle LU 分解中的上三角矩阵 `U = [[2, 1], [0, 11/2]]`。 -/
noncomputable def matU : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 1;
     0, 11 / 2]

end

end awesome_exams.ma103.midterm.y2022_fall.p2_4
