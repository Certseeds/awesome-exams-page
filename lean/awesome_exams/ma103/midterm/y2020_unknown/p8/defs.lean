module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p8

open scoped Matrix

@[expose] public section

/-- 第八大题公共前提：`3 × 3` 实矩阵 `A` 满足 `Matrix.rank A = 2` 且 `A ^ 3 = 0`。 -/
def rankTwoCubeZero (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Matrix.rank A = 2 ∧ A ^ 3 = 0

end

end awesome_exams.ma103.midterm.y2020_unknown.p8
