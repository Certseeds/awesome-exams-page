module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p1_1

open scoped Matrix

@[expose] public section

/-!
# 2020 线性代数 期中 选择题 1-(1)

题面：设 `A` 为 `m × n` 实矩阵，`b` 为 `R^m` 中的列向量，哪个陈述正确？

正确选项为 (A)：若 `A x = b` 有无穷多解，则 `A x = 0` 有非零解。
这里用解集 `S = {x : Fin n → ℝ | A *ᵥ x = b}` 为无穷集（`S.Infinite`）刻画“无穷多解”，
结论为存在非零向量 `v ≠ 0` 使得 `A *ᵥ v = 0`。

其余选项不必然成立（理由记录如下，不在命题中重复）：
- (B) `A x = 0` 只有零解仅说明 `A` 列满秩，但若 `b` 不在列空间（如 `m > n` 且 `b` 取列空间外向量）
  则 `A x = b` 无解，并非“有且仅有一个解”。例如 `m = 2, n = 1, A = !![1; 0], b = ![0, 1]`。
- (C) `rank A = n` 只保证至多一个解，不保证有解；同上例 `A` 的秩为 `1 = n`，但 `A x = b` 无解。
- (D) `m = n` 时，`A x = b` 相容并不要求 `A` 可逆：取 `A = 0, b = 0` 即无穷多解但 `A` 不可逆。
-/

/-- 1-(1) 题（正确选项 A）：对任意 `m × n` 实矩阵 `A` 与向量 `b`，
若 `A x = b` 的解集为无穷集，则齐次方程组 `A x = 0` 存在非零解。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
    ({x : Fin n → ℝ | Matrix.mulVec A x = b}).Infinite →
      ∃ v : Fin n → ℝ, v ≠ 0 ∧ Matrix.mulVec A v = 0

end

end awesome_exams.ma103.midterm.y2020_unknown.p1_1
