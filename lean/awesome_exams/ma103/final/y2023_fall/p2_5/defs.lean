module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p2_5

open scoped Matrix

@[expose] public section

/-- 第 2-5 题方程组
$x_1 + 2x_2 - 2x_3 = 0$，$2x_1 - x_2 + ax_3 = 0$，$3x_1 + x_2 - x_3 = 0$ 的系数矩阵。 -/
def systemMatrix (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, -2; 2, -1, a; 3, 1, -1]

end

end awesome_exams.ma103.final.y2023_fall.p2_5
