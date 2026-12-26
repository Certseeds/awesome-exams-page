module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p6

@[expose] public section

/-!
# MA103 2023 秋期中 第六大题

题面：设 `A` 为 `m×n` 实矩阵，`B` 为 `m×p` 实矩阵，`C` 为 `q×p` 实矩阵，
证明分块矩阵 `M = [A B; 0 C]` 的秩满足 `rank M ≥ rank A + rank C`。

其中 `M` 用 `Matrix.fromBlocks A B 0 C` 表示，类型为
`Matrix (Fin m ⊕ Fin q) (Fin n ⊕ Fin p) ℝ`；命题对所有自然数 `m, n, p, q`
（包括含 `0` 的退化情形）成立。
-/

/-- 分块矩阵秩下界：`rank [A B; 0 C] ≥ rank A + rank C`。 -/
abbrev p6_stmt : Prop :=
  ∀ (m n p q : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) (C : Matrix (Fin q) (Fin p) ℝ),
    Matrix.rank (Matrix.fromBlocks A B (0 : Matrix (Fin q) (Fin n) ℝ) C) ≥
      Matrix.rank A + Matrix.rank C

end

end awesome_exams.ma103.midterm.y2023_fall.p6
