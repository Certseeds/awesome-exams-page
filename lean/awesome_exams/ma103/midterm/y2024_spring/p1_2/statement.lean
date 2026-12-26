module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p1_2

@[expose] public section

/-!
# MA103 2024 春期中 选择题 1-2

题面：设 `A` 为 `m × n` 实矩阵，`b` 为 `m × 1` 实列向量，下列哪项陈述正确？
- (A) 若 `Ax = b` 无解，则 `Ax = 0` 只有零解；
- (B) 若 `Ax = 0` 有无穷多解，则 `Ax = b` 有无穷多解；
- (C) 若 `m < n`，则 `Ax = b` 与 `Ax = 0` 都有无穷多解；
- (D) 若 `rank A = n`，则 `Ax = 0` 只有零解。

正确选项为 (D)：`rank A = n` 等价于列向量组线性无关，
也等价于 `A.mulVec` 为单射，故零空间只有零向量。下面断言该命题。

其余选项错误的原因（记录在注释中，不写入命题）：
- (A) 反例：`A = !![1, 1; 1, 1]`、`b = (1, 0)ᵀ`：
  `Ax = b` 无解但 `Ax = 0` 有非零解；
- (B) 反例：同上，`Ax = 0` 有无穷多解但 `Ax = b` 无解；
- (C) 反例：`A = !![0, 0]`（`1 × 2`）、`b = (1)`：
  满足 `m < n` 但 `Ax = b` 无解。
-/

/-- 1-2 题（正确选项 D）：`rank A = n` 时齐次线性方程组 `Ax = 0` 只有零解。 -/
abbrev p1_2_stmt : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    Matrix.rank A = n → ∀ x : Fin n → ℝ, Matrix.mulVec A x = 0 → x = 0

end

end awesome_exams.ma103.midterm.y2024_spring.p1_2
