module

public import awesome_exams.ma103.midterm.y2024_spring.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p2_4

@[expose] public section

/-!
# MA103 2024 春期中 填空题 2-4

考虑方程组 `Ax = b`：`x = 2`、`y = 3`、`x + y = 6`，求其最小二乘解。
法方程为 `Aᵀ A x = Aᵀ b`，即 `[[2, 1], [1, 2]] [x, y]ᵀ = [8, 9]ᵀ`，
解得 `(x, y) = (7/3, 10/3)`。用残差平方和的全局最小性刻画最小二乘解。
-/

/-- 2-4 题：平方残差和全局最小的向量恰为 `![7/3, 10/3]`。 -/
abbrev p2_4_stmt : Prop :=
  ∀ x₀ : Fin 2 → ℝ,
    (∀ x : Fin 2 → ℝ,
      (∑ i : Fin 3, (Matrix.mulVec matA x₀ i - vecB i) ^ 2) ≤
        (∑ i : Fin 3, (Matrix.mulVec matA x i - vecB i) ^ 2)) ↔
      x₀ = ![7 / 3, 10 / 3]

end

end awesome_exams.ma103.midterm.y2024_spring.p2_4
