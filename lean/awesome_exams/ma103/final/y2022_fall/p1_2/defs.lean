module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p1_2

open scoped Matrix

@[expose] public section

/-- `5 × 5` 实矩阵 `P` 是置换矩阵：所有元素为 `0` 或 `1`，且每行、每列恰有一个 `1`。 -/
def IsPermutationMatrix (P : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  (∀ i j, P i j = 0 ∨ P i j = 1) ∧
    (∀ i, ∃! j, P i j = 1) ∧
    (∀ j, ∃! i, P i j = 1)

/-- 实方阵 `Q` 是正交矩阵：`Qᵀ * Q = 1`。 -/
def IsOrthogonal (Q : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  Qᵀ * Q = 1

/-- `5 × 5` 实矩阵 `P` 可在实数域上对角化：存在可逆实矩阵 `Q` 与实对角矩阵
`diagonal d`，使得 `P * Q = Q * diagonal d`（等价于 `Q⁻¹ * P * Q = diagonal d`）。 -/
def IsDiagonalizableOverR (P : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  ∃ (Q : Matrix (Fin 5) (Fin 5) ℝ) (d : Fin 5 → ℝ),
    Q.det ≠ 0 ∧ P * Q = Q * Matrix.diagonal d

end

end awesome_exams.ma103.final.y2022_fall.p1_2
