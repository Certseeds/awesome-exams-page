module

public import awesome_exams.ma103.midterm.y2023_fall.p2_3.defs
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p2_3

open scoped Matrix

@[expose] public section

/-!
# MA103 2023 秋期中 填空题 2-3

求参数 `a` 使矩阵 `A = matA a` 的秩小于 `4`。
-/

/-- 2-3 题：`rank(A) < 4` 当且仅当 `a = 1` 或 `a = -3`。 -/
abbrev p2_3_stmt : Prop :=
  ∀ a : ℝ, Matrix.rank (matA a) < 4 ↔ a = 1 ∨ a = -3

end

end awesome_exams.ma103.midterm.y2023_fall.p2_3
