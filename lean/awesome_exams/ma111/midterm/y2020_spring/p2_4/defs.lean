module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_4

@[expose] public section

/-- 两个 `3 × 3` 复矩阵 `A`、`B` 在 `ℂ` 上相似：存在可逆矩阵 `P`（即 `P.det ≠ 0`），
使得 `A * P = P * B`；由于 `P` 可逆，该条件等价于 `P⁻¹ * A * P = B`，
即相似变换把 `A` 变为 `B`（方向为 `P⁻¹ A P = B`，而非 `P A P⁻¹ = B`）。 -/
def AreSimilar (A B : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ P : Matrix (Fin 3) (Fin 3) ℂ, P.det ≠ 0 ∧ A * P = P * B

end

end awesome_exams.ma111.midterm.y2020_spring.p2_4
