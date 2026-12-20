module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p2_4

open scoped Matrix

@[expose] public section

/-- 第 2-4 题含参数 `x` 的 `3 × 3` 实矩阵
`A(x) = [[0, 0, 1], [x, 1, 2x - 3], [1, 0, 0]]`。 -/
def matA (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; x, 1, 2 * x - 3; 1, 0, 0]

/-- `3 × 3` 实矩阵 `M` 在 `ℝ` 上可对角化：存在可逆实矩阵 `S` 与实向量 `d`，
使 `M * S = S * diagonal d`（即 `S⁻¹ M S = diagonal d`）。 -/
def IsDiagonalizable3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ (S : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
    S.det ≠ 0 ∧ M * S = S * Matrix.diagonal d

end

end awesome_exams.ma103.final.y2022_fall.p2_4
