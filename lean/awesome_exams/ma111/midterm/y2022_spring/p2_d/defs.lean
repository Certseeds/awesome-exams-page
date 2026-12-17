module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p2_d

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 2-D 题：定义

本题考察实数列 `{xₙ}`（`n ≥ 1`）在三阶常系数线性递推
`x_{n+3} = 3 * x_{n+2} - 3 * x_{n+1} + xₙ` 与初值
`x₁ = 0`、`x₂ = 1`、`x₃ = 4` 下的通项。

本文件抽取题面给定的条件为谓词 `IsSolution`：序列取 `x : ℕ → ℝ`，索引从 `1` 起
（`x 1`、`x 2`、`x 3` 为初值，`x 0` 不参与）。
-/

/-- 实数列 `x : ℕ → ℝ` 满足题面给出的初值与递推关系：
`x 1 = 0`、`x 2 = 1`、`x 3 = 4`，且对一切 `n ≥ 1` 有
`x (n + 3) = 3 * x (n + 2) - 3 * x (n + 1) + x n`。 -/
def IsSolution (x : ℕ → ℝ) : Prop :=
  x 1 = 0 ∧ x 2 = 1 ∧ x 3 = 4 ∧
    ∀ n : ℕ, 1 ≤ n → x (n + 3) = 3 * x (n + 2) - 3 * x (n + 1) + x n

end

end awesome_exams.ma111.midterm.y2022_spring.p2_d
