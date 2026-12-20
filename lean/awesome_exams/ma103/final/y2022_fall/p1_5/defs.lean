module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p1_5

open scoped Matrix

@[expose] public section

/-- 选项 (A) 的 `3 × 3` 矩阵。 -/
def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 1; 1, 1, 1; 1, 1, 1]

/-- 选项 (B) 的 `3 × 3` 矩阵。 -/
def matB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, 1; 2, 7, 1; 1, 1, 8]

/-- 选项 (C) 的 `3 × 3` 矩阵。 -/
def matC : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, -1, 2; -1, 3, -3; 2, -3, -4]

/-- 选项 (D) 的 `3 × 3` 矩阵。 -/
def matD : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 1; 0, 1, 0; 1, 0, 1]

/-- `3 × 3` 实矩阵 `M` 与单位矩阵相合：存在可逆实矩阵 `P`（`P.det ≠ 0`）使
`Pᵀ * M * P = 1`。 -/
def IsCongruentToIdentity (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ P : Matrix (Fin 3) (Fin 3) ℝ, P.det ≠ 0 ∧ Pᵀ * M * P = 1

end

end awesome_exams.ma103.final.y2022_fall.p1_5
