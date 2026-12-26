module

public import awesome_exams.ma103.midterm.y2025_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p2_1

@[expose] public section

/-!
# MA103 2025 春期中 填空题 2-1

题面：求矩阵 `A = [[1,6,4],[0,3,2],[0,0,2]]` 的逆矩阵。

答案：`A⁻¹ = [[1, -2, 0], [0, 1/3, -1/3], [0, 0, 1/2]]`。
命题断言 `matAinv` 同时是 `matA` 的左逆与右逆。
-/

/-- 2-1 题：`matAinv` 是 `matA` 的逆矩阵（左右乘均为单位矩阵）。 -/
abbrev p2_1_stmt : Prop :=
  matA * matAinv = 1 ∧ matAinv * matA = 1

end

end awesome_exams.ma103.midterm.y2025_spring.p2_1
