module

public import awesome_exams.ma103.midterm.y2024_spring.p1_3.defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p1_3

@[expose] public section

/-!
# MA103 2024 春期中 选择题 1-3

题面：当 `k` 取何值时，齐次线性方程组
`x₁ + 2x₂ - 4x₃ + 3x₄ = 0`
`x₁ + 3x₂ - 2x₃ - 2x₄ = 0`
`x₁ + 5x₂ + (5-k)x₃ - 12x₄ = 0`
恰好有两个自由变量？
- (A) `5`；(B) `4`；(C) `3`；(D) `2`。

正确选项为 (C)：`k = 3`。自由变量个数等于零空间（解空间）的维数，即
`Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (matA k)))`（亦等于 `4 - rank`）。
-/

/-- 1-3 题（正确选项 C）：零空间维数为 2（即两个自由变量）当且仅当 `k = 3`。 -/
abbrev p1_3_stmt : Prop :=
  ∀ k : ℝ,
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (matA k))) = 2 ↔ k = 3

end

end awesome_exams.ma103.midterm.y2024_spring.p1_3
