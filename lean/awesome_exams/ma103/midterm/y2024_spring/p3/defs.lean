module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p3

@[expose] public section

/-!
# MA103 2024 春期中 第三大题：定义

对 `3×3` 矩阵 `matA` 求一组 Doolittle LU 分解（`L` 为单位下三角矩阵，`U` 为上三角矩阵）。
-/

/-- 原矩阵 `A`。 -/
def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -2, 3; 2, -5, 1; 1, -4, -7]

/-- 单位下三角矩阵 `L`（主对角线全为 1）。 -/
def matL : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 2, 1, 0; 1, 2, 1]

/-- 上三角矩阵 `U`。 -/
def matU : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -2, 3; 0, -1, -5; 0, 0, 0]

end

end awesome_exams.ma103.midterm.y2024_spring.p3
