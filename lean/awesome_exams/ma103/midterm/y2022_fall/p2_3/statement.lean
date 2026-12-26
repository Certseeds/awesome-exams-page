module

public import awesome_exams.ma103.midterm.y2022_fall.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p2_3

open scoped Matrix

@[expose] public section

/-!
# MA103 2022 秋期中 填空题 2-3

设 `A = [[1, 2, -2], [2, -1, λ], [3, 1, -1]]`，若对某个非零矩阵 `B` 有
`A B = 0`，求 `λ`。答案为 `λ = 1`（`det A = 5 * (λ - 1)`）。

命题给出充要刻画：存在非零方阵 `B` 使 `A(λ) * B = 0` 当且仅当 `λ = 1`。
-/

/-- 2-3 题：存在非零矩阵 `B` 使 `matA lam * B = 0` 当且仅当 `lam = 1`。 -/
abbrev p2_3_stmt : Prop :=
  ∀ lam : ℝ,
    (∃ B : Matrix (Fin 3) (Fin 3) ℝ, B ≠ 0 ∧ matA lam * B = 0) ↔ lam = 1

end

end awesome_exams.ma103.midterm.y2022_fall.p2_3
