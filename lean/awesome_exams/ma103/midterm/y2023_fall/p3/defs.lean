module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p3

@[expose] public section

/-!
# MA103 2023 秋期中 第三大题：定义

`4×5` 矩阵 `A` 的第 1、2、4 列已知，简化行阶梯形 `R` 已知，
其主元列恰为第 1、2、4 列，故由非主元列的列组合关系可唯一确定完整的 `A`。
-/

/-- 完整矩阵 `A`：第 3 列为 `(5,2,1,2)ᵀ`，第 5 列为 `(6,2,1,7)ᵀ`。 -/
def matA : Matrix (Fin 4) (Fin 5) ℝ :=
  !![1, 2, 5, 1, 6; 0, 1, 2, 1, 2; -1, 1, 1, 3, 1; 2, 0, 2, 1, 7]

/-- 题面给定的简化行阶梯形 `R`。 -/
def matR : Matrix (Fin 4) (Fin 5) ℝ :=
  !![1, 0, 1, 0, 3; 0, 1, 2, 0, 1; 0, 0, 0, 1, 1; 0, 0, 0, 0, 0]

end

end awesome_exams.ma103.midterm.y2023_fall.p3
