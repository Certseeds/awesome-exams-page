module

public import awesome_exams.ma103.midterm.y2025_spring.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p3

@[expose] public section

/-!
# MA103 2025 春期中 第三大题

求矩阵 `A = !![4, -5, 6; 8, -6, 7; 12, -7, 12]` 的 LU 分解（`L` 为单位下三角矩阵，
`U` 为上三角矩阵，满足 `A = L * U`）。
-/

/-- 第三大题：`matL` 与 `matU` 构成 `matA` 的 Doolittle LU 分解。 -/
abbrev p3_stmt : Prop :=
  matA = matL * matU ∧
    (∀ i : Fin 3, matL i i = 1) ∧
    (∀ i j : Fin 3, j.val < i.val → matU i j = 0) ∧
    (∀ i j : Fin 3, i.val < j.val → matL i j = 0)

end

end awesome_exams.ma103.midterm.y2025_spring.p3
