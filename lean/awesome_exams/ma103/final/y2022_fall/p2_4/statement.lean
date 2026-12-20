module

public import awesome_exams.ma103.final.y2022_fall.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p2_4

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 填空题 2-4

设 `A(x) = [[0, 0, 1], [x, 1, 2x - 3], [1, 0, 0]]`。其特征多项式为
`(λ - 1)² (λ + 1)`（与 `x` 无关）。特征值 `1` 的代数重数为 `2`，
`A(x) - I` 的秩为 `2`（当 `x ≠ 1`）或 `1`（当 `x = 1`），故
`A(x)` 可对角化当且仅当 `x = 1`。
-/

/-- 2-4 题：参数 `x ∈ ℝ` 使 `A(x)` 可对角化当且仅当 `x = 1`。 -/
abbrev p2_4_stmt : Prop :=
  ∀ x : ℝ, IsDiagonalizable3 (matA x) ↔ x = 1

end

end awesome_exams.ma103.final.y2022_fall.p2_4
