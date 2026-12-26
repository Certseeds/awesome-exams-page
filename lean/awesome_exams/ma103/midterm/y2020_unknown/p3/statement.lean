module

public import awesome_exams.ma103.midterm.y2020_unknown.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p3

open scoped Matrix

@[expose] public section

/-!
# MA103 2020 期中 第三大题（LU 分解）

求矩阵 `A = !![3, 1, 1; 1, 3, 1; 1, 1, 3]` 的 LU 分解（Doolittle 形式）。

标准分解为：
`L = !![1, 0, 0; 1/3, 1, 0; 1/3, 1/4, 1]`，
`U = !![3, 1, 1; 0, 8/3, 2/3; 0, 0, 5/2]`，
满足 `A = L * U`，且 `L` 为单位下三角矩阵、`U` 为上三角矩阵。
-/

/-- 第三大题命题：`matA = matL * matU`，且 `matL` 单位下三角、`matU` 上三角。 -/
abbrev p3_stmt : Prop :=
  matA = matL * matU ∧
    (∀ i : Fin 3, matL i i = 1) ∧
    (∀ i j : Fin 3, j.val < i.val → matU i j = 0) ∧
    (∀ i j : Fin 3, i.val < j.val → matL i j = 0)

end

end awesome_exams.ma103.midterm.y2020_unknown.p3
