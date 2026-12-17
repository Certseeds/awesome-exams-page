module

public import awesome_exams.ma111.midterm.y2022_spring.p1_d.defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p1_d

@[expose] public section

open Matrix

/-- 第 1 题 (1-D)（判断题，答案“错”）：

原题断言：两个 `n` 阶方阵合同当且仅当它们的秩相同。
该断言为假。本命题断言：对任意域 `K`，以下全称断言不成立——对任意 `n : ℕ`
及任意 `K` 上的 `n × n` 矩阵 `A`、`B`，`A` 与 `B` 合同（存在可逆矩阵 `P`
使 `B = Pᵀ * A * P`）当且仅当 `A.rank = B.rank`。

反例（对任意域 `K` 均成立，取 `n = 2`）：
`A = [[1, 0], [0, 0]]` 与 `B = [[0, 1], [0, 0]]` 的秩均为 `1`，但 `B` 不与 `A` 合同。
事实上若 `B = Pᵀ * A * P`，写 `P = [[a, b], [c, d]]`，则
`Pᵀ * A * P = [[a², ab], [ab, b²]]`；与 `B = [[0, 1], [0, 0]]` 比较得
`a² = b² = 0` 与 `ab = 1`。域中 `a² = b² = 0` 推出 `a = b = 0`，
从而 `ab = 0 ≠ 1`，矛盾（此论证未用到 `P` 可逆）。 -/
abbrev p1_d_stmt : Prop :=
  ∀ (K : Type*) [Field K], ¬ (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) K),
      AreCongruent A B ↔ A.rank = B.rank)

end

end awesome_exams.ma111.midterm.y2022_spring.p1_d
