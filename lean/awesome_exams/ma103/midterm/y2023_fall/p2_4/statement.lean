module

public import awesome_exams.ma103.midterm.y2023_fall.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p2_4

open scoped Matrix

@[expose] public section

/-!
# MA103 2023 秋期中 填空题 2-4

求方程组 `x + 2y = 1`、`x - y = 2`、`y = -1` 的最小二乘解。
用残差平方和的全局最小性刻画最小二乘解。
-/

/-- 2-4 题：平方残差和全局最小的向量恰为 `![19/11, -5/11]`。 -/
abbrev p2_4_stmt : Prop :=
  ∀ x₀ : Fin 2 → ℝ,
    (∀ x : Fin 2 → ℝ,
      (∑ i : Fin 3, (Matrix.mulVec matA x₀ i - vecB i) ^ 2) ≤
        (∑ i : Fin 3, (Matrix.mulVec matA x i - vecB i) ^ 2)) ↔
      x₀ = ![19 / 11, -5 / 11]

end

end awesome_exams.ma103.midterm.y2023_fall.p2_4
