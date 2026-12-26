module

public import awesome_exams.ma103.midterm.y2024_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p2_1

@[expose] public section

/-!
# MA103 2024 春期中 填空题 2-1

设 `A = [[1, 0, 0], [a, 1, 0], [b, 3, 2]]`（`a, b ∈ ℝ`），求 `A⁻¹`。
`det A = 2 ≠ 0`，故 `A` 总可逆，其逆矩阵为
`A⁻¹ = [[1, 0, 0], [-a, 1, 0], [(3*a - b)/2, -3/2, 1/2]]`。
用双向矩阵乘积均为单位矩阵刻画逆矩阵。
-/

/-- 2-1 题：`matAinv a b` 是 `matA a b` 的逆矩阵（左右乘积均为单位阵）。 -/
abbrev p2_1_stmt : Prop :=
  ∀ a b : ℝ, matA a b * matAinv a b = 1 ∧ matAinv a b * matA a b = 1

end

end awesome_exams.ma103.midterm.y2024_spring.p2_1
