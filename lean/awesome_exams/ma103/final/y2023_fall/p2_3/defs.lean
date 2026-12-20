module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p2_3

open scoped Matrix

@[expose] public section

/-- 第 2-3 题给定的 $5 \times 5$ 矩阵 $A$。 -/
def matA : Matrix (Fin 5) (Fin 5) ℝ :=
  !![4, -2, 0, 0, 0;
     8, -4, 0, 0, 0;
     0, 0, 1, 1, 0;
     0, 0, 0, 1, 1;
     0, 0, 0, 0, 1]

/-- 第 2-3 题的答案矩阵 $A^{2024}$。 -/
def matA2024 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 1, 2024, 1012 * 2023;
     0, 0, 0, 1, 2024;
     0, 0, 0, 0, 1]

end

end awesome_exams.ma103.final.y2023_fall.p2_3
