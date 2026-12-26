module

public import awesome_exams.ma103.midterm.y2022_fall.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p2_4

open scoped Matrix

@[expose] public section

/-!
# MA103 2022 秋期中 填空题 2-4

矩阵 `A = [[2, 1], [3, 7]]` 的标准 Doolittle LU 分解为
`L = [[1, 0], [3/2, 1]]`，`U = [[2, 1], [0, 11/2]]`。
命题断言 `A = L * U`，且 `L` 对角元为 `1`、`L` 下三角外严格为零、
`U` 上三角外严格为零。
-/

/-- 2-4 题：`matL`、`matU` 构成 `matA` 的单位下三角-上三角 LU 分解。 -/
abbrev p2_4_stmt : Prop :=
  matA = matL * matU ∧
    (∀ i : Fin 2, matL i i = 1) ∧
    (∀ i j : Fin 2, j.val < i.val → matU i j = 0) ∧
    (∀ i j : Fin 2, i.val < j.val → matL i j = 0)

end

end awesome_exams.ma103.midterm.y2022_fall.p2_4
