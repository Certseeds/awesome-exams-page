module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p1_3

@[expose] public section

/-!
# MA103 2023 秋期中 选择题 1-3

题面：已知 `α₁ = (1,4,1)ᵀ`, `α₂ = (2,1,-5)ᵀ`, `α₃ = (6,2,-16)ᵀ`,
`β = (2,t,3)ᵀ`，`β` 能写成 `α₁, α₂, α₃` 的线性组合当且仅当 `t` 为何值？

正确选项为 (D)：`t = 9`。
`α₁, α₂, α₃` 的秩为 `2`，线性方程组前、三两行决定
`c₁ = 2, c₂ = 3, c₃ = -1`（差一个自由参数但不改变第二行取值），
代回第二行得 `t = 4*c₁ + c₂ + 2*c₃ = 9`；当 `t = 9` 时
`(c₁, c₂, c₃) = (2, 3, -1)` 即为一组有效组合系数。
-/

/-- 1-3 题（正确选项 D）：`β` 是 `α₁, α₂, α₃` 的线性组合当且仅当 `t = 9`。 -/
abbrev p1_3_stmt : Prop :=
  ∀ t : ℝ,
    (∃ c1 c2 c3 : ℝ,
      c1 • (![1, 4, 1] : Fin 3 → ℝ) + c2 • (![2, 1, -5] : Fin 3 → ℝ) +
        c3 • (![6, 2, -16] : Fin 3 → ℝ) = ![2, t, 3]) ↔ t = 9

end

end awesome_exams.ma103.midterm.y2023_fall.p1_3
