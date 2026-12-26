module

public import awesome_exams.ma103.midterm.y2024_spring.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p3

@[expose] public section

/-!
# MA103 2024 春期中 第三大题

题面：设 `A = !![1, -2, 3; 2, -5, 1; 1, -4, -7]`，求 `A` 的一个 LU 分解。

取 Doolittle 分解：`L` 主对角线元素全为 1 的下三角矩阵，`U` 为上三角矩阵，满足 `A = L * U`。
-/

/-- `matL` 与 `matU` 构成 `matA` 的 Doolittle LU 分解。 -/
abbrev p3_stmt : Prop :=
  matA = matL * matU ∧
    (∀ i : Fin 3, matL i i = 1) ∧
    (∀ i j : Fin 3, j.val < i.val → matU i j = 0) ∧
    (∀ i j : Fin 3, i.val < j.val → matL i j = 0)

end

end awesome_exams.ma103.midterm.y2024_spring.p3
