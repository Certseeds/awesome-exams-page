module

public import awesome_exams.ma103.midterm.y2024_spring.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p2_3

@[expose] public section

/-!
# MA103 2024 春期中 填空题 2-3

设 `A = [[1, -1, 1], [-1, 1, -1], [2, -2, 2]]`，求 `A ^ 2024`。
直接计算得 `A ^ 2 = 4 • A`，归纳可得 `A ^ (k + 1) = (4 : ℝ) ^ k • A`，
因此 `A ^ 2024 = (4 : ℝ) ^ 2023 • A`。
-/

/-- 2-3 题：`matA ^ 2024 = 4 ^ 2023 • matA`。 -/
abbrev p2_3_stmt : Prop := matA ^ 2024 = (4 : ℝ) ^ 2023 • matA

end

end awesome_exams.ma103.midterm.y2024_spring.p2_3
