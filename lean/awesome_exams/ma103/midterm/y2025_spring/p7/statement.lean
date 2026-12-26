module

public import awesome_exams.ma103.midterm.y2025_spring.p7.defs
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p7

@[expose] public section

/-!
# MA103 2025 春期中 第七大题

设 `A`、`B` 为 `5 × 6` 实矩阵，`rank A = 2`、`rank B = 3` 且 `rank (A + B) = 5`。
证明存在可逆矩阵 `P`（`5 × 5`）与 `Q`（`6 × 6`），使得 `P * A * Q` 与 `P * B * Q`
分别化为目标矩阵 `matJ1` 与 `matJ2`。
-/

/-- 存在行列式非零的 `P`、`Q` 使 `P * A * Q = matJ1` 且 `P * B * Q = matJ2`。 -/
abbrev p7_stmt : Prop :=
  ∀ (A B : Matrix (Fin 5) (Fin 6) ℝ),
    Matrix.rank A = 2 → Matrix.rank B = 3 → Matrix.rank (A + B) = 5 →
      ∃ (P : Matrix (Fin 5) (Fin 5) ℝ) (Q : Matrix (Fin 6) (Fin 6) ℝ),
        P.det ≠ 0 ∧ Q.det ≠ 0 ∧ P * A * Q = matJ1 ∧ P * B * Q = matJ2

end

end awesome_exams.ma103.midterm.y2025_spring.p7
