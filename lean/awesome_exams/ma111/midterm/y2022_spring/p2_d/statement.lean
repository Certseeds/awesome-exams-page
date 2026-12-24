module

public import awesome_exams.ma111.midterm.y2022_spring.p2_d.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p2_d

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 2-D 题

题面：数列 `{xₙ}`（`n ≥ 1`）满足
`x_{n+3} = 3 * x_{n+2} - 3 * x_{n+1} + xₙ`，其中 `x₁ = 0`、`x₂ = 1`、`x₃ = 4`，
求数列 `{xₙ}`（`n ≥ 1`，原稿末尾曾作 `n > 1`，经核对题面统一为 `n ≥ 1`）的通项公式。

参考答案：特征方程 `(λ - 1) ^ 3 = 0`，通项为二次多项式；代入初值得
`xₙ = (n - 1) ^ 2`（`n ≥ 1`；验算 `x₄ = 9` 等；三阶差分恒零）。

本文件断言：首先，显式通项 `fun n => ((n : ℝ) - 1) ^ 2` 满足 `IsSolution`（存在性 /
非空真）；其次，任何满足题面初值与递推关系的实数列 `x`（见 `defs.lean` 的 `IsSolution`），
对一切 `n ≥ 1` 都有 `x n = ((n : ℝ) - 1) ^ 2`（唯一性）。
-/

/-- 第 2 题 (2-D)（简答题）：实数列 `fun n => ((n : ℝ) - 1) ^ 2` 满足题面初值与递推关系，
且任何满足该初值（`x 1 = 0`、`x 2 = 1`、`x 3 = 4`）与递推
`x (n + 3) = 3 * x (n + 2) - 3 * x (n + 1) + x n`（`n ≥ 1`）的实数列 `x : ℕ → ℝ`，
对一切 `n ≥ 1` 均有 `x n = ((n : ℝ) - 1) ^ 2`。 -/
abbrev p2_d_stmt : Prop :=
  IsSolution (fun n => ((n : ℝ) - 1) ^ 2) ∧
    ∀ (x : ℕ → ℝ), IsSolution x → ∀ n : ℕ, 1 ≤ n → x n = ((n : ℝ) - 1) ^ 2

end

end awesome_exams.ma111.midterm.y2022_spring.p2_d
