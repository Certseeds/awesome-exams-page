module

public import awesome_exams.ma103.midterm.y2024_spring.p2_2.defs
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p2_2

@[expose] public section

/-!
# MA103 2024 春期中 填空题 2-2

设 `A` 为秩 `2` 的 `4 × 3` 实矩阵，`B` 如下，求 `rank (A * B)`。
`B = [[1,0,2],[0,2,0],[-1,0,3]]` 的行列式 `det B = 10 ≠ 0`，可逆，
右乘可逆矩阵不改变秩，故答案为 `2`。
-/

/-- 2-2 题：`B` 可逆（`det B = 10`），`rank A = 2 → rank (A * B) = 2`。 -/
abbrev p2_2_stmt : Prop :=
  Matrix.det matB = 10 ∧
    ∀ A : Matrix (Fin 4) (Fin 3) ℝ, Matrix.rank A = 2 → Matrix.rank (A * matB) = 2

end

end awesome_exams.ma103.midterm.y2024_spring.p2_2
