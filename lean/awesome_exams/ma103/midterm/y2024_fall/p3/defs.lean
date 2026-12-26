module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p3

@[expose] public section

/-!
# MA103 2024 秋期中 第三大题：定义

`3×3` 实矩阵 `A` 与矩阵方程的唯一解 `X₀`。
-/

/-- 题给矩阵 `A`。 -/
def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1, 0, -1; 0, 1, 0]

/-- 矩阵方程 `X - X*A² - A*X + A*X*A² = I` 的唯一解
`(1 - A)⁻¹ * (1 - A²)⁻¹`。 -/
def matX0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, 1, -2; 1, 1, -1; 2, 1, -1]

end

end awesome_exams.ma103.midterm.y2024_fall.p3
