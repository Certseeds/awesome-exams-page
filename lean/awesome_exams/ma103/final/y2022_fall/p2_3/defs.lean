module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p2_3

open scoped Matrix

@[expose] public section

/-- `3 × 3` 实矩阵 `A` 的特征值恰为 `-1, 0, 1`：等价于其特征多项式为
`X³ - X = (X + 1) X (X - 1)`。 -/
def HasEigenvaluesMinusOneZeroOne (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Matrix.charpoly A = Polynomial.X ^ 3 - Polynomial.X

end

end awesome_exams.ma103.final.y2022_fall.p2_3
