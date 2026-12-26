module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p1_4

@[expose] public section

/-!
# MA103 2024 秋期中 选择题 1-4

题面：设 `A, B, C` 为 `n` 阶矩阵满足 `A * B * C = I`，其中 `I` 为 `n` 阶单位矩阵，
下列哪项等式成立？
- (A) `A * C * B = I`；
- (B) `C * B * A = I`；
- (C) `B * C * A = I`；
- (D) `B * A * C = I`。

正确选项为 (C)：由 `A * (B * C) = I` 知方阵 `A` 可逆且 `B * C = A⁻¹`，
故 `B * C * A = A⁻¹ * A = I`。

其余选项一般不成立：矩阵乘法不可交换，仅由 `A * B * C = I` 不能交换矩阵次序。
例如取 `n = 2` 的可逆矩阵 `A = !![1, 1; 0, 1]` 与 `C = !![1, 0; 1, 1]`，并令
`B = A⁻¹ * C⁻¹`（此时 `A * B * C = I` 且 `A` 与 `C` 不可交换），即可否定 (A)(B)(D)。
-/

/-- 1-4 题（正确选项 C）：`n` 阶方阵满足 `A * B * C = 1` 则 `B * C * A = 1`。 -/
abbrev p1_4_stmt : Prop :=
  ∀ (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℝ), A * B * C = 1 → B * C * A = 1

end

end awesome_exams.ma103.midterm.y2024_fall.p1_4
