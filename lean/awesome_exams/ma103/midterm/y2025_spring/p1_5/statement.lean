module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p1_5

@[expose] public section

/-!
# MA103 2025 春期中 选择题 1-5

题面：设 `A` 是 `m × n` 实矩阵，`b ∈ ℝᵐ`，若非齐次线性方程组 `A x = b`
有无穷多解，下列哪项成立？
- (A) `m = n` 且 `A` 可逆（错：方阵不必）；
- (B) `rank A = m`（错：满行秩若可解只保证有解，解集为单点还是无穷取决于零空间维数）；
- (C) `rank A = n`（错：`rank A = n` 时 `mulVec A` 单射，解至多一个）；
- (D) `rank A < n`（**正确**）。

正确选项为 (D)：`A x = b` 的解集有无穷多个元素时，必有 `rank A < n`。
（由秩-零化度定理，`rank A = n` 蕴含 `mulVec A` 单射，解集至多含一个元素。）
-/

/-- 1-5 题（正确选项 D）：`A.mulVec x = b` 解集无限蕴含 `rank A < n`。 -/
abbrev p1_5_stmt : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
    Set.Infinite {x : Fin n → ℝ | A.mulVec x = b} → Matrix.rank A < n

end

end awesome_exams.ma103.midterm.y2025_spring.p1_5
