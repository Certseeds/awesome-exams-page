module

public import awesome_exams.ma111.midterm.y2020_spring.p2_6.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_6

@[expose] public section

/-- 第 2 题 (2-6)（判断题，答案“错”）：

原题断言：设 `N ∈ M_n(ℂ)` 是幂零矩阵，则与 `N` 相合的矩阵也都是幂零矩阵。
该断言为假，本命题断言此全称断言不成立，即并非对任意 `n : ℕ`、任意幂零矩阵
`N : Matrix (Fin n) (Fin n) ℂ` 及与 `N` 相合的矩阵 `B`，`B` 都是幂零矩阵。

反例（`n = 2`）：`N = [[0, 1], [0, 0]]` 幂零（`N ^ 2 = 0`），
取可逆矩阵 `P = [[1, 2], [0, 1]]`（`P.det = 1`），
则 `B = Pᵀ * N * P = [[0, 1], [0, 2]]` 与 `N` 相合但不幂零
（例如 `tr B = 2 ≠ 0`，或 `B ^ 2 = 2 * B` 且 `B ≠ 0` 推出各正次幂非零）。 -/
abbrev p2_6_stmt : Prop :=
  ¬ (∀ (n : ℕ) (N B : Matrix (Fin n) (Fin n) ℂ),
      IsNilpotentMatrix N → AreCongruent N B → IsNilpotentMatrix B)

end

end awesome_exams.ma111.midterm.y2020_spring.p2_6
