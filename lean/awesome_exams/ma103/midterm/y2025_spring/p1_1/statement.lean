module

public import awesome_exams.ma103.midterm.y2025_spring.p1_1.defs
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p1_1

@[expose] public section

/-!
# MA103 2025 春期中 选择题 1-1

题面：设 `P` 为 `4 × 3` 矩阵 `[[1,1,1],[0,2,2],[0,0,3],[1,2,3]]`，`A` 为 `3 × 4` 矩阵
且 `rank A = 2`，求 `rank (P * A)`。
选项（原卷 `(B)` 被 OCR 误识为 `(P)`）：(A) `1`；(B) `2`；(C) `3`；(D) `4`。

正确选项为 (B)：`rank (P * A) = 2`。
`P` 为 `4 × 3` 矩阵且满列秩（秩为 3），左乘满列秩矩阵不改变矩阵的秩，
故 `rank (P * A) = rank A = 2`。
-/

/-- 1-1 题（正确选项 B）：左乘满列秩的 `4 × 3` 矩阵 `P` 后秩不变，仍为 2。 -/
abbrev p1_1_stmt : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 4) ℝ, Matrix.rank A = 2 → Matrix.rank (matP * A) = 2

end

end awesome_exams.ma103.midterm.y2025_spring.p1_1
