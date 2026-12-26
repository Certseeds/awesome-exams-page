module

public import awesome_exams.ma103.midterm.y2025_spring.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p2_2

@[expose] public section

/-!
# MA103 2025 春期中 填空题 2-2

设 `A(t) = [[1, 2, -2], [4, t, 3], [3, -1, 1]]`，若存在非零矩阵 `B` 使得
`A(t) * B = 0`，求 `t` 的值。

答案为 `t = -3`（`det A(t) = 7 * (t + 3)`；当 `t = -3` 时零空间由 `(0, 1, 1)` 张成，
取其作为 `B` 的非零列即可构造非零矩阵 `B` 使 `A(t) * B = 0`）。
-/

/-- 2-2 题：存在非零矩阵 `B` 使 `matA t * B = 0` 当且仅当 `t = -3`。 -/
abbrev p2_2_stmt : Prop :=
  ∀ t : ℝ,
    (∃ B : Matrix (Fin 3) (Fin 3) ℝ, B ≠ 0 ∧ matA t * B = 0) ↔ t = -3

end

end awesome_exams.ma103.midterm.y2025_spring.p2_2
