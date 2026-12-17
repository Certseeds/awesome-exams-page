module

public import awesome_exams.ma111.midterm.y2022_spring.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p4

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 4 题

题面：证明：任意 `n` 阶复数域上的可逆矩阵 `A` 都存在平方根，也即存在 `n` 阶矩阵 `B`
使得 `A = B ^ 2`。

本文件断言：对任意正整数 `n`（`0 < n`，对应“`n` 阶”矩阵的通常约定；`n = 0` 的退化情形
不纳入）及任意复 `n × n` 方阵 `A`，若 `A` 可逆（见 `defs.lean` 的 `IsInvertible`，即
`A.det ≠ 0`），则 `A` 有平方根（见 `defs.lean` 的 `HasSquareRoot`，即存在复方阵 `B`
使 `B ^ 2 = A`）。
-/

/-- 第 4 题（证明题）：任意 `n` 阶（`0 < n`）复数域上的可逆矩阵 `A` 都存在平方根，
即存在同阶复矩阵 `B` 使得 `B ^ 2 = A`。 -/
abbrev p4_stmt : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℂ,
    IsInvertible A → HasSquareRoot A

end

end awesome_exams.ma111.midterm.y2022_spring.p4
