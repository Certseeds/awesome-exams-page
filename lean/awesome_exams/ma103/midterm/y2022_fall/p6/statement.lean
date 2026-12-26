module

public import awesome_exams.ma103.midterm.y2022_fall.p6.defs
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p6

@[expose] public section

/-!
# 第六大题（秩 1 矩阵与分块矩阵的秩）

(A) 非零列向量 `u, v` 的外积 `A = u vᵀ` 的秩为 `1`。
(B) 分块矩阵 `M = [[uᵀ v, 0], [0, v uᵀ]]` 的秩只可能为 `1` 或 `2`，
且当 `n ≥ 2` 时两种秩均可由非零向量 `u, v` 取到：
`uᵀ v ≠ 0` 时秩为 `2`；`uᵀ v = 0` 时秩为 `1`。
-/

/-- 第六大题 (A)：非零列向量外积 `u vᵀ` 的秩等于 `1`。 -/
abbrev p6_1_stmt : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ), u ≠ 0 → v ≠ 0 →
    Matrix.rank (Matrix.vecMulVec u v) = 1

/-- 第六大题 (B)：当 `1 < n` 时，
`blockMat u v` 对非零 `u, v` 的秩只可能为 `1` 或 `2`，
且秩 `1` 与秩 `2` 都能被非零向量对取到。 -/
abbrev p6_2_stmt : Prop :=
  ∀ n : ℕ, 1 < n →
    (∀ u v : Fin n → ℝ, u ≠ 0 → v ≠ 0 →
      Matrix.rank (blockMat u v) = 1 ∨ Matrix.rank (blockMat u v) = 2) ∧
    (∃ u v : Fin n → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ Matrix.rank (blockMat u v) = 1) ∧
    (∃ u v : Fin n → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ Matrix.rank (blockMat u v) = 2)

end

end awesome_exams.ma103.midterm.y2022_fall.p6
