module

public import awesome_exams.ma111.midterm.y2022_spring.p2_c.defs
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p2_c

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 2-C 题

题面：求二次型
`q(x₁, …, xₙ) = n * (∑ i, xᵢ ^ 2) - (∑ i, xᵢ) ^ 2`
的秩（也即其 Gram 矩阵的秩）。

参考答案：设 `G = n I - J`（`J` 为全 `1` 矩阵）。直接展开知 `G` 对称且对任意
`x : Fin n → ℝ` 有 `xᵀ G x = q(x)`，故 `G` 是二次型 `q` 的 Gram 矩阵；又
`G x = 0` 等价于对每个 `i` 有 `n * xᵢ = ∑ j, xⱼ`，故各分量相等，
`ker G = span {(1, …, 1)}`，从而 `rank G = n - 1`（实数域上的二次型，`n ≥ 1`；
`n = 1` 时 `q = 0` 为零型，秩为 `0`）。
本文件断言：对任意正整数 `n`，`gram n` 是实对称矩阵、满足
`dotProduct x ((gram n).mulVec x) = quadForm n x`（即 `gram n` 为 `quadForm n` 的
Gram 矩阵），且其秩为 `n - 1`。
-/

/-- 第 2 题 (2-C)（简答题）：对任意正整数 `n`，矩阵 `gram n = n I - J`（对角元 `n - 1`、
非对角元 `-1`）对称且表示实二次型 `quadForm n`（即 `xᵀ (gram n) x = quadForm n x`，
从而 `gram n` 是 `quadForm n` 的 Gram 矩阵），并且 `(gram n).rank = n - 1`。
`n = 1` 时 `gram 1` 为零矩阵，秩为 `0 = 1 - 1`。 -/
abbrev p2_c_stmt : Prop :=
  ∀ (n : ℕ), 0 < n →
    (gram n).IsSymm ∧
    (∀ x : Fin n → ℝ, dotProduct x ((gram n).mulVec x) = quadForm n x) ∧
    (gram n).rank = n - 1

end

end awesome_exams.ma111.midterm.y2022_spring.p2_c
