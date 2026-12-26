module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p4

@[expose] public section

/-!
# MA103 2024 春期中 第四大题：定义

`4×5` 矩阵 `matA` 与右端向量 `vecB`，以及四个基本子空间的基向量和方程 `Ax = b` 的特解。

注：参考答案中零空间基向量 `(0, -3/2, 1/2, 1, 0)` 的第二分量被误写为 `-3/12`，
此处按精确计算更正为 `-(3 / 2)`。
-/

/-- 题给 `4×5` 矩阵 `A`。 -/
def matA : Matrix (Fin 4) (Fin 5) ℝ :=
  !![0, 2, 4, 1, 6; 0, 1, 1, 1, 3; 0, 4, 10, 1, 2; 0, -1, -5, 1, 7]

/-- 题给右端向量 `b = (3, 2, -5, 10)ᵀ`。 -/
def vecB : Fin 4 → ℝ :=
  ![3, 2, -5, 10]

/-- `N(A)` 的第一个基向量 `(1, 0, 0, 0, 0)ᵀ`。 -/
def vN1 : Fin 5 → ℝ :=
  ![1, 0, 0, 0, 0]

/-- `N(A)` 的第二个基向量 `(0, -3/2, 1/2, 1, 0)ᵀ`（更正答案稿 `-3/12` 笔误）。 -/
noncomputable def vN2 : Fin 5 → ℝ :=
  ![0, -(3 / 2), 1 / 2, 1, 0]

/-- 非齐次方程 `Ax = b` 的一个特解 `x_p = (1, -5, 1, 3, 1)ᵀ`。 -/
def vecXp : Fin 5 → ℝ :=
  ![1, -5, 1, 3, 1]

end

end awesome_exams.ma103.midterm.y2024_spring.p4
