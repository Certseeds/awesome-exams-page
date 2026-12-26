module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p3

open scoped Matrix

@[expose] public section

/-!
# MA103 2025 春期中 第三大题：定义

矩阵 `A` 及其 Doolittle LU 分解中的单位下三角矩阵 `L` 与上三角矩阵 `U`。
-/

/-- 题给矩阵 `A`。 -/
def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4, -5, 6; 8, -6, 7; 12, -7, 12]

/-- LU 分解中的单位对角下三角矩阵 `L`。 -/
def matL : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 2, 1, 0; 3, 2, 1]

/-- LU 分解中的上三角矩阵 `U`。 -/
def matU : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4, -5, 6; 0, 4, -5; 0, 0, 4]

end

end awesome_exams.ma103.midterm.y2025_spring.p3
