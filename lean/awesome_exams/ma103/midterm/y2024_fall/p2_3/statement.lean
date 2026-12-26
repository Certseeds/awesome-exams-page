module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p2_3

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 秋期中 填空题 2-3

题面：求把 `R³` 中每个向量 `b` 投影到过原点、方向为 `v = (2, 3, 1)ᵀ` 的直线上的投影矩阵。
由投影公式 `P = (v * vᵀ) / (vᵀ * v)`，且 `vᵀ * v = 14`，得
`P = [[4/14, 6/14, 2/14], [6/14, 9/14, 3/14], [2/14, 3/14, 1/14]]`。
-/

/-- 投影矩阵 `P = (1/14) * v * vᵀ`，其中 `v = (2, 3, 1)ᵀ`。 -/
noncomputable def matP : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4 / 14, 6 / 14, 2 / 14;
     6 / 14, 9 / 14, 3 / 14;
     2 / 14, 3 / 14, 1 / 14]

/-- 2-3 题：`matP` 对任意 `b` 给出到方向 `(2, 3, 1)ᵀ` 直线上的正交投影。 -/
abbrev p2_3_stmt : Prop :=
  ∀ b : Fin 3 → ℝ,
    matP.mulVec b =
      ((2 * b 0 + 3 * b 1 + b 2) / 14) • (![2, 3, 1] : Fin 3 → ℝ)

end

end awesome_exams.ma103.midterm.y2024_fall.p2_3
