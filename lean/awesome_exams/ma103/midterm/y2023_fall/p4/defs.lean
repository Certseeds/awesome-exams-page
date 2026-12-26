module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p4

@[expose] public section

/-!
# MA103 2023 秋期中 第四大题：定义

含参数 `a` 的矩阵方程 `A X = B`，其中 `A` 为 `3×3` 矩阵，
`B` 与未知矩阵 `X` 为 `3×2` 矩阵。
-/

/-- 系数矩阵 `A(a)`。 -/
def matA (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, -1; 2, a, 1; -1, 1, a]

/-- 右端矩阵 `B(a)`。 -/
def matB (a : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![2, 2; 1, a; -a - 1, -2]

/-- 当 `a ≠ -2` 且 `a ≠ 1` 时的唯一解 `X(a)`。 -/
noncomputable def Xunique (a : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 3 * a / (a + 2); 0, (a - 4) / (a + 2); -1, 0]

end

end awesome_exams.ma103.midterm.y2023_fall.p4
