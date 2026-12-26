module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p4

@[expose] public section

/-!
# MA103 2024 秋期中 第四大题：定义

`4×4` 实矩阵 `A`、右端向量 `b`、简化行阶梯形 `R` 及可逆行变换矩阵 `P`。
-/

/-- 题给矩阵 `A`。 -/
def matA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 2, 0; 1, 1, 3, 0; 1, 0, 2, 1; 3, 2, 8, 0]

/-- 方程 `A * x = b` 的右端向量 `b`。 -/
def vecB : Fin 4 → ℝ :=
  ![3, 3, 3, 9]

/-- `A` 的简化行阶梯形（主元位于第 1、2、4 列，秩为 3；
答案稿第二行 `(0,0,1,0)` 系误印，正确为 `(0,1,1,0)`）。 -/
def matR : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 2, 0; 0, 1, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]

/-- 可逆行变换矩阵 `P`（`det P = -1`），满足 `P * A = R`。 -/
def matP : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -2, 0, 1; 0, 3, 0, -1; 0, 2, 1, -1; 1, 2, 0, -1]

end

end awesome_exams.ma103.midterm.y2024_fall.p4
