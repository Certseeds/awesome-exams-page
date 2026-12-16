module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p1

@[expose] public section

/-- 第 1 题给定的系数矩阵
$A(a,b) = \begin{bmatrix} 1 & 0 & 1 \\ -1 & a & 1 \\ 2 & b & 1 \end{bmatrix}$，
其中 $a, b \in \mathbb{R}$ 为参数。 -/
def matA (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 1; -1, a, 1; 2, b, 1]

/-- 第 1 题给定的右端列向量 $B = (1, 1, 0)^{\mathsf T}$。 -/
def vecB : Fin 3 → ℝ := ![1, 1, 0]

end

end awesome_exams.ma107.midterm.y2025_fall.p1
