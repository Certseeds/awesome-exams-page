module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p2_1

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 秋期中 填空题 2-1

题面：设 `A = [[1, 1, 1], [0, 2, 1], [0, 0, 3]]`，求 `A⁻¹`。
`A` 为上三角矩阵且 `det A = 6 ≠ 0`，故可逆，其逆矩阵为
`A⁻¹ = [[1, -1/2, -1/6], [0, 1/2, -1/6], [0, 0, 1/3]]`。
-/

/-- 矩阵 `A = [[1, 1, 1], [0, 2, 1], [0, 0, 3]]`。 -/
noncomputable def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 1;
     0, 2, 1;
     0, 0, 3]

/-- 候选逆矩阵 `A⁻¹`。 -/
noncomputable def matAinv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1 / 2, -1 / 6;
     0, 1 / 2, -1 / 6;
     0, 0, 1 / 3]

/-- 2-1 题：`matAinv` 是 `matA` 的逆矩阵（左右乘积均为单位矩阵）。 -/
abbrev p2_1_stmt : Prop :=
  matA * matAinv = 1 ∧ matAinv * matA = 1

end

end awesome_exams.ma103.midterm.y2024_fall.p2_1
