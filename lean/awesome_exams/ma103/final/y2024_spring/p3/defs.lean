module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p3

open scoped Matrix

@[expose] public section

/-- 第 3 题给定的 $3 \times 3$ 实矩阵
$\begin{pmatrix} 4 & 2 & 2 \\ 2 & 4 & 2 \\ 2 & 2 & 4 \end{pmatrix}$。 -/
def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4, 2, 2; 2, 4, 2; 2, 2, 4]

/-- 全 $1$ 的 $3 \times 3$ 实矩阵 $J$。 -/
def matJ : Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ => 1

end

end awesome_exams.ma103.final.y2024_spring.p3
