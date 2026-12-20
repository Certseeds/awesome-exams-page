module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p2_5

open scoped Matrix

@[expose] public section

/-- 与满足题设的 `4 × 4` 实对称矩阵相似的对角矩阵 `diag(-1, -1, -1, 0)`。 -/
def diagAns : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![(-1 : ℝ), -1, -1, 0]

/-- `4 × 4` 实矩阵 `A` 与 `B` 相似：存在可逆实矩阵 `S` 使 `A * S = S * B`
（即 `B = S⁻¹ A S`）。 -/
def IsSimilar4 (A B : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ S : Matrix (Fin 4) (Fin 4) ℝ, S.det ≠ 0 ∧ A * S = S * B

end

end awesome_exams.ma103.final.y2022_fall.p2_5
