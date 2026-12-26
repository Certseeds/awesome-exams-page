module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p3

open scoped Matrix

@[expose] public section

/-- 题目给定的实矩阵 `A = !![3, 1, 1; 1, 3, 1; 1, 1, 3]`。 -/
def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, 1, 1;
     1, 3, 1;
     1, 1, 3]

/-- Doolittle 分解中的单位下三角矩阵 `L`（对角元均为 `1`，下三角为消元乘子）。 -/
noncomputable def matL : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     1 / 3, 1, 0;
     1 / 3, 1 / 4, 1]

/-- Doolittle 分解中的上三角矩阵 `U`。 -/
noncomputable def matU : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, 1, 1;
     0, 8 / 3, 2 / 3;
     0, 0, 5 / 2]

end

end awesome_exams.ma103.midterm.y2020_unknown.p3
