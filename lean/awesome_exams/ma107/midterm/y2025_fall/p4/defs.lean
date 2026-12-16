module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p4

@[expose] public section

/-!
# 2025 秋 高等代数 I 期中 第 4 题：基本概念

本题在任意域 `K` 上讨论同阶方阵 `A, B : Matrix (Fin n) (Fin n) K`。本文件抽取题面
中的基本概念：
- `IsNonzero A`：`A` 是非零方阵，即 `A ≠ 0`；
- `IsInvertible A`：`A` 可逆，即在方阵环 `Mₙ(K)` 中为可逆元（等价于存在双边逆矩阵）；
- `rank A`：`A` 的秩，即其列空间（等价地行空间）的维数，取 Mathlib 的 `Matrix.rank`。
-/

/-- 方阵 `A` 非零：`A` 不等于同阶零矩阵。 -/
def IsNonzero {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  A ≠ 0

/-- 方阵 `A` 可逆：`A` 在方阵环 `Mₙ(K)` 中为可逆元，即存在同阶方阵 `A'` 使得
`A * A' = 1` 且 `A' * A = 1`。 -/
def IsInvertible {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  IsUnit A

/-- 方阵 `A` 的秩：其列空间（等价地行空间）的维数。 -/
noncomputable def rank {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : ℕ :=
  Matrix.rank A

end

end awesome_exams.ma107.midterm.y2025_fall.p4
