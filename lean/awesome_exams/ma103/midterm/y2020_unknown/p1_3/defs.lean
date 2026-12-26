module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p1_3

open scoped Matrix

@[expose] public section

/-- 初等列变换矩阵 `P₁ = [[1,0,0],[1,1,0],[0,0,1]]`：右乘 `A * P₁` 将 `A` 的第 2 列加到第 1 列。 -/
noncomputable def P1 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, 1, 0; 0, 0, 1]

/-- 初等行交换矩阵 `P₂ = [[1,0,0],[0,0,1],[0,1,0]]`：左乘 `P₂ * B` 交换 `B` 的第 2、3 行。 -/
noncomputable def P2 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

end

end awesome_exams.ma103.midterm.y2020_unknown.p1_3
