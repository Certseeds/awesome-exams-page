module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p7

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春期中 第七大题：定义

`matM` 为给定的 `3×3` 矩阵 `A * B`（其中 `A` 为 `3×2`、`B` 为 `2×3` 实矩阵）。
该矩阵满足 `matM ^ 2 = 9 • matM` 且秩为 `2`。
-/

/-- 题给矩阵 `AB = M = !![8, 0, -4; -3/2, 9, -6; -2, 0, 1]`。 -/
noncomputable def matM : Matrix (Fin 3) (Fin 3) ℝ :=
  !![8, 0, -4; -(3 / 2), 9, -6; -2, 0, 1]

end

end awesome_exams.ma103.midterm.y2024_spring.p7
