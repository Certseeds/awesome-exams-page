module

public import awesome_exams.ma103.midterm.y2025_spring.p2_4.defs
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p2_4

@[expose] public section

/-!
# MA103 2025 春期中 填空题 2-4

题面：求矩阵 `A = [[1,1,1,1],[2,2,2,4],[1,1,2,3],[3,3,5,8]]` 的列空间 `C(A)` 的维数。

答案为 `3`。列空间 `C(A)` 的维数等于矩阵 `A` 的秩（`Matrix.rank matA`）。
-/

/-- 2-4 题：列空间维数（即矩阵的秩）等于 3。 -/
abbrev p2_4_stmt : Prop :=
  Matrix.rank matA = 3

end

end awesome_exams.ma103.midterm.y2025_spring.p2_4
