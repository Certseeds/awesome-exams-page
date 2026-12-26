module

public import awesome_exams.ma103.midterm.y2022_fall.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p2_2

open scoped Matrix

@[expose] public section

/-!
# MA103 2022 秋期中 填空题 2-2

求所有与 `J = [[1, 0], [1, 1]]` 交换的 `2 × 2` 实矩阵。

所有这样的矩阵恰为对角元相等、右上角为 `0`、左下角任意的下三角矩阵
`[[a, 0], [b, a]]`。这里以集合相等的形式给出精确充要刻画。
-/

/-- 2-2 题：与 `J` 交换的矩阵集合等于参数族 `[[a, 0], [b, a]]`。 -/
abbrev p2_2_stmt : Prop :=
  {X : Matrix (Fin 2) (Fin 2) ℝ | X * matJ = matJ * X} =
    {X : Matrix (Fin 2) (Fin 2) ℝ | ∃ a b : ℝ, X = !![a, 0; b, a]}

end

end awesome_exams.ma103.midterm.y2022_fall.p2_2
