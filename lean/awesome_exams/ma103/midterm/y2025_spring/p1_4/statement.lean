module

public import awesome_exams.ma103.midterm.y2025_spring.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p1_4

open scoped Matrix

@[expose] public section

/-!
# MA103 2025 春期中 选择题 1-4

题面：计算 `E1 ^ 2024 * M0 * E2 ^ 2025`，其中
`E1 = [[1,0,0],[0,1,0],[1,0,1]]`，`E2 = [[0,1,0],[1,0,0],[0,0,1]]`，
`M0 = [[1,2,3],[4,5,6],[7,8,9]]`。

正确选项为 (A)：`[[2,1,3],[5,4,6],[4056,2031,6081]]`。
- `E1 ^ n = [[1,0,0],[0,1,0],[n,0,1]]`，左乘使第 3 行加上 `2024` 倍第 1 行，
  得到第 3 行 `(7 + 2024, 8 + 4048, 9 + 6072) = (2031, 4056, 6081)`；
- `E2` 为对换矩阵且 `2025` 为奇数，故 `E2 ^ 2025 = E2`，右乘交换前两列，
  第 3 行变为 `(4056, 2031, 6081)`。
-/

/-- 1-4 题（正确选项 A）：矩阵幂乘积等于给定的字面结果矩阵。 -/
abbrev p1_4_stmt : Prop :=
  matE1 ^ (2024 : ℕ) * matM0 * matE2 ^ (2025 : ℕ) =
    !![2, 1, 3;
       5, 4, 6;
       4056, 2031, 6081]

end

end awesome_exams.ma103.midterm.y2025_spring.p1_4
