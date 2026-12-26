module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p1_5

@[expose] public section

/-!
# MA103 2023 秋期中 选择题 1-5

题面：设 `A, B` 为 `n×n` 实矩阵，`A` 为非零矩阵且 `A * B = 0`，下列哪项正确？

正确选项为 (D)：`rank B < n`。
若 `rank B = n`，则 `B` 可逆，由 `A * B = 0` 右乘 `B⁻¹` 得 `A = 0`，
与 `A ≠ 0` 矛盾；而方阵秩不超过阶数 `n`，故 `rank B < n`。

其余选项错误的原因（记录在注释中，不写入命题）：
- (A) `B * A` 不一定为 `0`：取 `A = !![0, 1; 0, 0]`, `B = !![1, 0; 0, 0]`，
  则 `A * B = 0` 但 `B * A = B ≠ 0`；
- (B) `B` 不必为零矩阵：取上述非零 `B` 及非零 `A` 即满足 `A ≠ 0` 与 `A * B = 0`；
- (C) `(A + B) * (A - B) = A² - B²` 一般不成立：展开得
  `A² - A*B + B*A - B²`，还需 `B * A = 0`；例如
  `A = !![1, 0; 0, 0]`, `B = !![0, 0; 1, 0]` 满足 `A ≠ 0` 且 `A * B = 0`，
  但 `B * A = B ≠ 0`，使 `(A + B) * (A - B) ≠ A² - B²`。
-/

/-- 1-5 题（正确选项 D）：非零方阵 `A` 满足 `A * B = 0` 时，`B` 的秩严格小于阶数 `n`。 -/
abbrev p1_5_stmt : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (A B : Matrix (Fin n) (Fin n) ℝ),
      A ≠ 0 → A * B = 0 → Matrix.rank B < n

end

end awesome_exams.ma103.midterm.y2023_fall.p1_5
